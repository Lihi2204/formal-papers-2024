module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Brüning, Anne Driemel, Alperen
   Ergür, Heiko Röglin, "On the number of iterations of the DBA algorithm", arXiv:2401.05841,
   https://arxiv.org/abs/2401.05841. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05841.Defs
public import Papers.arxiv_2401_05841.VattaniAutomaton

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Exact-Rational Geometry of Vattani's `k`-Means Gadgets (`arXiv:2401.05841`)

This module defines the exact rational coordinates, weights, and local centers of Andrea Vattani's
planar `k`-means gadgets (`main.tex:422-462`, Table 1), and verifies via kernel-decidable integer
arithmetic (`QInt`) all `7 × 81` local squared-distance gaps, local center coordinate bounds, and
local weighted-centroid identities needed by `VattaniGeometry.lean`.

## Main definitions

* `pt2`, `pt2Q`, `sqDistQ`: planar coordinates in `EuclideanSpace ℝ (Fin 2)` and exact `ℚ`
  squared distance.
* `GadgetPt`, `VattaniPt`: the point positions and integer weights of gadgets `G_0, ..., G_g`.
* `ceLocQ`, `caLocQ`, `leftCaLocQ`, `localOwner`, `localNextState`, `localCenterQ`: exact local
  centers and state transitions inside a single gadget.

## Main results

* `ceLocQ_caLocQ_bounds`: coordinate bounds on `ceLocQ` and `caLocQ` across all 9 states.
* `local_competitor_gap`: every local point strictly prefers its next-step local center by at
  least `2 * 10⁻⁶` in squared distance.
* `local_winner_le_maxWinSq`: explicit upper bounds on the winning local squared distance.
* `ceLocQ_weighted_sum`, `caLocQ_weighted_sum`, `leftCaLocQ_zero_weighted_sum`: local weighted
  centroid identities.
-/

public section

namespace Papers.arxiv_2401_05841

open scoped BigOperators

/-! ### Planar Points and Exact `ℤ`-Backed Rational Arithmetic -/

/-- Construct a point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

/-- First coordinate of `pt2 x y`. -/
@[simp]
theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := by
  unfold pt2; rfl

/-- Second coordinate of `pt2 x y`. -/
@[simp]
theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := by
  unfold pt2; rfl

/-- Pointwise addition on `pt2`. -/
theorem pt2_add (x₁ y₁ x₂ y₂ : ℝ) : pt2 x₁ y₁ + pt2 x₂ y₂ = pt2 (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> simp

/-- Pointwise subtraction on `pt2`. -/
theorem pt2_sub (x₁ y₁ x₂ y₂ : ℝ) : pt2 x₁ y₁ - pt2 x₂ y₂ = pt2 (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> simp

/-- Scalar multiplication on `pt2`. -/
theorem pt2_smul (c x y : ℝ) : c • pt2 x y = pt2 (c * x) (c * y) := by
  ext i; fin_cases i <;> simp

/-- Squared Euclidean distance between `pt2 x₁ y₁` and `pt2 x₂ y₂`. -/
theorem sqEuclidDist_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    sqEuclidDist (pt2 x₁ y₁) (pt2 x₂ y₂) = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [sqEuclidDist_eq_sum, Fin.sum_univ_two]
  simp

/-- Convert a rational pair `(x, y) : ℚ × ℚ` to a point in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def pt2Q (p : ℚ × ℚ) : EuclideanSpace ℝ (Fin 2) :=
  pt2 (p.1 : ℝ) (p.2 : ℝ)

@[simp]
theorem pt2Q_zero (p : ℚ × ℚ) : pt2Q p 0 = (p.1 : ℝ) := by
  unfold pt2Q; exact pt2_zero _ _

@[simp]
theorem pt2Q_one (p : ℚ × ℚ) : pt2Q p 1 = (p.2 : ℝ) := by
  unfold pt2Q; exact pt2_one _ _

/-- Exact rational squared distance in `ℚ × ℚ`. -/
@[expose]
def sqDistQ (p q : ℚ × ℚ) : ℚ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Coordinate expansion of `sqDistQ`. -/
theorem sqDistQ_eq (p q : ℚ × ℚ) : sqDistQ p q = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 :=
  rfl

/-- Translation and scaling invariance of `sqDistQ`. -/
theorem sqDistQ_scale_shift (a : ℚ × ℚ) (r : ℚ) (p q : ℚ × ℚ) :
    sqDistQ (a.1 + r * p.1, a.2 + r * p.2) (a.1 + r * q.1, a.2 + r * q.2) =
      r ^ 2 * sqDistQ p q := by
  unfold sqDistQ; ring

/-- Casting `sqDistQ` to `ℝ` equals `sqEuclidDist` on `pt2Q`. -/
theorem sqEuclidDist_pt2Q (p q : ℚ × ℚ) :
    sqEuclidDist (pt2Q p) (pt2Q q) = (sqDistQ p q : ℝ) := by
  rw [pt2Q, pt2Q, sqEuclidDist_pt2, sqDistQ]
  push_cast; rfl

/-- Kernel-reducible exact fraction `n / d` (`0 < d`) for fast `decide` checks over `ℤ`. -/
private structure QInt where
  n : ℤ
  d : ℕ
  hd : 0 < d

private def QInt.toRat (q : QInt) : ℚ := (q.n : ℚ) / (q.d : ℚ)

private def QInt.toRat2 (p : QInt × QInt) : ℚ × ℚ := (p.1.toRat, p.2.toRat)

private def QInt.reduce (n : ℤ) (d : ℕ) (hd : 0 < d) : QInt :=
  let g := Nat.gcd n.natAbs d
  ⟨n / (g : ℤ), d / g,
    Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hd)⟩

private theorem QInt.toRat_reduce (n : ℤ) (d : ℕ) (hd : 0 < d) :
    (QInt.reduce n d hd).toRat = (n : ℚ) / (d : ℚ) := by
  unfold QInt.reduce QInt.toRat
  dsimp only
  set g := Nat.gcd n.natAbs d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right _ _
  have hg_dvd_n : (g : ℤ) ∣ n := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hdn : ((d / g : ℕ) : ℚ) * (g : ℚ) = (d : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hg_dvd_d
  have hnn : ((n / (g : ℤ) : ℤ) : ℚ) * (g : ℚ) = (n : ℚ) := by
    exact_mod_cast Int.ediv_mul_cancel hg_dvd_n
  have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdg0 : ((d / g : ℕ) : ℚ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hdn; exact hd0 hdn.symm
  rw [div_eq_div_iff hdg0 hd0]
  calc ((n / (g : ℤ) : ℤ) : ℚ) * (d : ℚ)
      = ((n / (g : ℤ) : ℤ) : ℚ) * (((d / g : ℕ) : ℚ) * (g : ℚ)) := by rw [hdn]
    _ = (((n / (g : ℤ) : ℤ) : ℚ) * (g : ℚ)) * ((d / g : ℕ) : ℚ) := by ring
    _ = (n : ℚ) * ((d / g : ℕ) : ℚ) := by rw [hnn]

private def QInt.add (a b : QInt) : QInt :=
  QInt.reduce (a.n * (b.d : ℤ) + b.n * (a.d : ℤ)) (a.d * b.d) (Nat.mul_pos a.hd b.hd)

private def QInt.sub (a b : QInt) : QInt :=
  QInt.reduce (a.n * (b.d : ℤ) - b.n * (a.d : ℤ)) (a.d * b.d) (Nat.mul_pos a.hd b.hd)

private def QInt.mul (a b : QInt) : QInt :=
  QInt.reduce (a.n * b.n) (a.d * b.d) (Nat.mul_pos a.hd b.hd)

private def QInt.divNat (a : QInt) (k : ℕ) (hk : 0 < k) : QInt :=
  QInt.reduce a.n (a.d * k) (Nat.mul_pos a.hd hk)

private def QInt.divPos (a b : QInt) (hbn : 0 < b.n) : QInt :=
  QInt.reduce (a.n * (b.d : ℤ)) (a.d * b.n.toNat)
    (Nat.mul_pos a.hd (Int.pos_iff_toNat_pos.mp hbn))

private def QInt.le (a b : QInt) : Bool :=
  decide (a.n * (b.d : ℤ) ≤ b.n * (a.d : ℤ))

private theorem QInt.toRat_add (a b : QInt) : (a.add b).toRat = a.toRat + b.toRat := by
  rw [QInt.add, QInt.toRat_reduce, QInt.toRat, QInt.toRat]
  have ha : (a.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.hd.ne'
  have hb : (b.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.hd.ne'
  push_cast; field_simp

private theorem QInt.toRat_sub (a b : QInt) : (a.sub b).toRat = a.toRat - b.toRat := by
  rw [QInt.sub, QInt.toRat_reduce, QInt.toRat, QInt.toRat]
  have ha : (a.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.hd.ne'
  have hb : (b.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.hd.ne'
  push_cast; field_simp

private theorem QInt.toRat_mul (a b : QInt) : (a.mul b).toRat = a.toRat * b.toRat := by
  rw [QInt.mul, QInt.toRat_reduce, QInt.toRat, QInt.toRat]
  have ha : (a.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.hd.ne'
  have hb : (b.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.hd.ne'
  push_cast; field_simp

private theorem QInt.toRat_divNat (a : QInt) (k : ℕ) (hk : 0 < k) :
    (a.divNat k hk).toRat = a.toRat / (k : ℚ) := by
  rw [QInt.divNat, QInt.toRat_reduce, QInt.toRat]
  have ha : (a.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.hd.ne'
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  push_cast; field_simp

private theorem QInt.toRat_divPos (a b : QInt) (hbn : 0 < b.n) :
    (a.divPos b hbn).toRat = a.toRat / b.toRat := by
  rw [QInt.divPos, QInt.toRat_reduce, QInt.toRat, QInt.toRat]
  have ha : (a.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.hd.ne'
  have hb : (b.d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.hd.ne'
  have hbn0 : (b.n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hbn.ne'
  have hto : ((b.n.toNat : ℕ) : ℚ) = (b.n : ℚ) := by
    have : (b.n.toNat : ℤ) = b.n := Int.toNat_of_nonneg hbn.le
    exact_mod_cast this
  push_cast; rw [hto]; field_simp

private theorem QInt.toRat_le {a b : QInt} (h : a.le b = true) : a.toRat ≤ b.toRat := by
  unfold QInt.le at h
  have hZ : a.n * (b.d : ℤ) ≤ b.n * (a.d : ℤ) := of_decide_eq_true h
  have hQ : (a.n : ℚ) * (b.d : ℚ) ≤ (b.n : ℚ) * (a.d : ℚ) := by exact_mod_cast hZ
  have ha : (0 : ℚ) < a.d := Nat.cast_pos.mpr a.hd
  have hb : (0 : ℚ) < b.d := Nat.cast_pos.mpr b.hd
  exact (div_le_div_iff₀ ha hb).mpr hQ

private def QInt.sqDist (p q : QInt × QInt) : QInt :=
  let dx := p.1.sub q.1
  let dy := p.2.sub q.2
  (dx.mul dx).add (dy.mul dy)

private theorem QInt.toRat_sqDist (p q : QInt × QInt) :
    (QInt.sqDist p q).toRat = sqDistQ (QInt.toRat2 p) (QInt.toRat2 q) := by
  simp only [QInt.sqDist, QInt.toRat_add, QInt.toRat_mul, QInt.toRat_sub,
    sqDistQ, QInt.toRat2, sq]

/-! ### Exact Rational Vattani Parameters (`main.tex` Table 1) -/

private def vRfacZ : QInt := ⟨41, 40, by decide⟩
private def vyCZ : QInt := ⟨7022417, 10000000, by decide⟩
private def vyDZ : QInt := ⟨13573956, 10000000, by decide⟩
private def vRhoZ : QInt := ⟨4928544, 100000, by decide⟩
private def vEpsZ : QInt := ⟨1, 1000000, by decide⟩
private def vqOffZ : QInt := ⟨1, 100000, by decide⟩

/-- Exact rational parameters of the Vattani construction (`main.tex` Table 1). -/
@[expose] def vRfacQ : ℚ := 41 / 40
/-- Rational `y`-coordinate of `C_i` (`≈ 0.7022417`). -/
@[expose] def vyCQ : ℚ := 7022417 / 10000000
/-- Rational `y`-coordinate of `D_i` (`≈ 1.3573956`). -/
@[expose] def vyDQ : ℚ := 13573956 / 10000000
/-- Exact rational inter-gadget scaling ratio `r_i / r_{i-1} = 49.28544`. -/
@[expose] def vRhoQ : ℚ := 4928544 / 100000
/-- Exact rational perturbation parameter `ε = 10⁻⁶`. -/
@[expose] def vEpsQ : ℚ := 1 / 1000000
/-- Exact rational offset `10⁻⁵` of `Q_i` from `P_i`. -/
@[expose] def vqOffQ : ℚ := 1 / 100000

private theorem vParamsZ_toRat :
    vRfacZ.toRat = vRfacQ ∧ vyCZ.toRat = vyCQ ∧ vyDZ.toRat = vyDQ ∧
    vRhoZ.toRat = vRhoQ ∧ vEpsZ.toRat = vEpsQ ∧ vqOffZ.toRat = vqOffQ := by
  simp only [QInt.toRat, vRfacZ, vyCZ, vyDZ, vRhoZ, vEpsZ, vqOffZ,
    vRfacQ, vyCQ, vyDQ, vRhoQ, vEpsQ, vqOffQ]
  norm_num

/-- Local `y`-coordinate of `S_i = mean(A_i, B_i, C_i, D_i)`. -/
@[expose]
def vSLocYQ : ℚ :=
  (400 * (-1 / 2) + 400 * (1 / 2) + 1100 * vyCQ + 3100 * vyDQ) / 5000

private def vSLocYZ : QInt :=
  ((QInt.mul ⟨1100, 1, by decide⟩ vyCZ).add
    (QInt.mul ⟨3100, 1, by decide⟩ vyDZ)).divNat 5000 (by decide)

private theorem vSLocYZ_toRat : vSLocYZ.toRat = vSLocYQ := by
  rw [vSLocYZ, QInt.toRat_divNat, QInt.toRat_add, QInt.toRat_mul, QInt.toRat_mul]
  norm_num [QInt.toRat, vyCZ, vyDZ, vyCQ, vyDQ, vSLocYQ]

/-- Local coordinates of `S_i = (1, vSLocYQ)`. -/
@[expose] def vSLocQ : ℚ × ℚ := (1, vSLocYQ)

theorem vRhoQ_ne_zero : (vRhoQ : ℚ) ≠ 0 := by unfold vRhoQ; norm_num
theorem vqOffQ_val : vqOffQ = 1 / 100000 := rfl
theorem vSLocQ_fst : vSLocQ.1 = 1 := rfl
theorem vSLocQ_snd : vSLocQ.2 = vSLocYQ := rfl

/-- Exact rational scale factor `r_i = vRhoQ ^ i` for gadget `G_i` (`i = 0, 1, ..., g`). -/
@[expose] def vRadQ (i : ℕ) : ℚ := vRhoQ ^ i

@[simp] theorem vRadQ_zero : vRadQ 0 = 1 := by unfold vRadQ; exact pow_zero _
@[simp] theorem vRadQ_one : vRadQ 1 = vRhoQ := by unfold vRadQ; exact pow_one _

/-- Real scale factor `r_i` for gadget `G_i`. -/
@[expose] def vRad (i : ℕ) : ℝ := (vRadQ i : ℝ)

theorem vRad_eq_cast (i : ℕ) : vRad i = (vRadQ i : ℝ) := rfl
@[simp] theorem vRad_zero : vRad 0 = 1 := by unfold vRad; simp

/-- `vRad i` is strictly positive for all `i`. -/
theorem vRad_pos (i : ℕ) : 0 < vRad i := by
  unfold vRad vRadQ vRhoQ; positivity

/-- Recurrence `vRad (i + 1) = vRhoQ * vRad i`. -/
theorem vRad_succ (i : ℕ) : vRad (i + 1) = (vRhoQ : ℝ) * vRad i := by
  unfold vRad vRadQ; rw [pow_succ']; push_cast; rfl

/-- Anchor positions `S_i` in rational coordinates. -/
@[expose]
def vAnchorSQ : ℕ → ℚ × ℚ
  | 0 => (0, 0)
  | i + 1 =>
    let p := ((vAnchorSQ i).1 + (1 - vEpsQ) * vRfacQ * vRadQ (i + 1), (vAnchorSQ i).2)
    (p.1 + vRadQ (i + 1), p.2 + vSLocYQ * vRadQ (i + 1))

/-- Anchor position `P_{i+1}` (origin of gadget `G_{i+1}`, `i : ℕ`). -/
@[expose]
def vAnchorPQ (i : ℕ) : ℚ × ℚ :=
  ((vAnchorSQ i).1 + (1 - vEpsQ) * vRfacQ * vRadQ (i + 1), (vAnchorSQ i).2)

@[simp] theorem vAnchorSQ_zero : vAnchorSQ 0 = (0, 0) := rfl
theorem vAnchorSQ_succ (i : ℕ) :
    vAnchorSQ (i + 1) =
      ((vAnchorPQ i).1 + vRadQ (i + 1), (vAnchorPQ i).2 + vSLocYQ * vRadQ (i + 1)) := rfl
theorem vAnchorPQ_eq (i : ℕ) :
    vAnchorPQ i = ((vAnchorSQ i).1 + (1 - vEpsQ) * vRfacQ * vRadQ (i + 1), (vAnchorSQ i).2) := rfl
theorem vAnchorPQ_zero_eq : vAnchorPQ 0 = ((1 - vEpsQ) * vRfacQ * vRhoQ, 0) := by
  simp [vAnchorPQ, vAnchorSQ]

/-- Bounds `49 ≤ vRhoQ ≤ 49.3`. -/
theorem vRhoQ_bounds : (49 : ℚ) ≤ vRhoQ ∧ vRhoQ ≤ 493 / 10 := by
  unfold vRhoQ; norm_num

/-- Bounds `0 ≤ vSLocYQ ≤ 1`. -/
theorem vSLocYQ_bounds : (0 : ℚ) ≤ vSLocYQ ∧ vSLocYQ ≤ 1 := by
  unfold vSLocYQ vyCQ vyDQ; norm_num

/-- Bounds `1.0249 ≤ (1 - vEpsQ) * vRfacQ ≤ 1.026`. -/
theorem vStepFactor_bounds :
    (10249 / 10000 : ℚ) ≤ (1 - vEpsQ) * vRfacQ ∧ (1 - vEpsQ) * vRfacQ ≤ 1026 / 1000 := by
  unfold vEpsQ vRfacQ; norm_num

/-- Positivity of `vRadQ i`. -/
theorem vRadQ_pos (i : ℕ) : (0 : ℚ) < vRadQ i := by
  unfold vRadQ vRhoQ; positivity

/-- Recurrence `vRadQ (i + 1) = vRhoQ * vRadQ i`. -/
theorem vRadQ_succ (i : ℕ) : vRadQ (i + 1) = vRhoQ * vRadQ i := by
  unfold vRadQ; rw [pow_succ']

/-- Monotonicity of `vRadQ`. -/
theorem vRadQ_mono {i j : ℕ} (h : i ≤ j) : vRadQ i ≤ vRadQ j := by
  unfold vRadQ
  exact pow_le_pow_right₀ (by unfold vRhoQ; norm_num) h

/-- Monotonicity of `vRad`. -/
theorem vRad_mono {i j : ℕ} (h : i ≤ j) : vRad i ≤ vRad j := by
  unfold vRad; exact_mod_cast vRadQ_mono h

/-- Coordinate bounds on the anchor sequence `vAnchorSQ i`. -/
theorem vAnchorSQ_bounds (i : ℕ) :
    0 ≤ (vAnchorSQ i).1 ∧ (vAnchorSQ i).1 ≤ (21 / 10 : ℚ) * vRadQ i ∧
    0 ≤ (vAnchorSQ i).2 ∧ (vAnchorSQ i).2 ≤ (11 / 10 : ℚ) * vRadQ i := by
  induction i with
  | zero =>
    simp only [vAnchorSQ, vRadQ, pow_zero, mul_one, le_refl, true_and]
    norm_num
  | succ i ih =>
    rcases ih with ⟨hx0, hx1, hy0, hy1⟩
    have hr := vRadQ_pos i
    have hrho := vRhoQ_bounds
    have hsy := vSLocYQ_bounds
    have hsf := vStepFactor_bounds
    have hsucc := vRadQ_succ i
    have hr1 : 0 < vRadQ (i + 1) := vRadQ_pos (i + 1)
    have h49 : 49 * vRadQ i ≤ vRadQ (i + 1) := by rw [hsucc]; nlinarith
    simp only [vAnchorSQ]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Coordinate bounds on the gadget origin `vAnchorPQ i`. -/
theorem vAnchorPQ_bounds (i : ℕ) :
    (10249 / 10000 : ℚ) * vRadQ (i + 1) ≤ (vAnchorPQ i).1 ∧
    (vAnchorPQ i).1 ≤ (107 / 100 : ℚ) * vRadQ (i + 1) ∧
    0 ≤ (vAnchorPQ i).2 ∧ (vAnchorPQ i).2 ≤ (3 / 100 : ℚ) * vRadQ (i + 1) := by
  have hS := vAnchorSQ_bounds i
  have hr := vRadQ_pos i
  have hrho := vRhoQ_bounds
  have hsf := vStepFactor_bounds
  have hsucc := vRadQ_succ i
  have hr1 : 0 < vRadQ (i + 1) := vRadQ_pos (i + 1)
  have h49 : 49 * vRadQ i ≤ vRadQ (i + 1) := by rw [hsucc]; nlinarith
  simp only [vAnchorPQ]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-! ### Gadget Points and `VattaniPt g` -/

/-- The 7 distinct point types inside each gadget `G_i` (`i ≥ 1`). -/
inductive GadgetPt : Type
  | P | Q | A | B | C | D | E
  deriving DecidableEq, Repr

/-- Explicit enumeration of `GadgetPt`. -/
@[expose] def allGadgetPts : Finset GadgetPt := {.P, .Q, .A, .B, .C, .D, .E}

theorem allGadgetPts_eq : allGadgetPts = {.P, .Q, .A, .B, .C, .D, .E} := rfl

instance instFintypeGadgetPt : Fintype GadgetPt where
  elems := allGadgetPts
  complete pt := by cases pt <;> simp [allGadgetPts]

/-- Base integer weight of each point type in `G_i` (before scaling by `M`, `main.tex` Table 1). -/
@[expose]
def GadgetPt.weight : GadgetPt → ℕ
  | .P => 100
  | .Q => 1
  | .A => 400
  | .B => 400
  | .C => 1100
  | .D => 3100
  | .E => 27400

@[simp] theorem GadgetPt.weight_P : GadgetPt.P.weight = 100 := rfl
@[simp] theorem GadgetPt.weight_Q : GadgetPt.Q.weight = 1 := rfl
@[simp] theorem GadgetPt.weight_A : GadgetPt.A.weight = 400 := rfl
@[simp] theorem GadgetPt.weight_B : GadgetPt.B.weight = 400 := rfl
@[simp] theorem GadgetPt.weight_C : GadgetPt.C.weight = 1100 := rfl
@[simp] theorem GadgetPt.weight_D : GadgetPt.D.weight = 3100 := rfl
@[simp] theorem GadgetPt.weight_E : GadgetPt.E.weight = 27400 := rfl

private def GadgetPt.locPosZ : GadgetPt → QInt × QInt
  | .P => (⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩)
  | .Q => (vqOffZ, ⟨0, 1, by decide⟩)
  | .A => (⟨1, 1, by decide⟩, ⟨-1, 2, by decide⟩)
  | .B => (⟨1, 1, by decide⟩, ⟨1, 2, by decide⟩)
  | .C => (⟨1, 1, by decide⟩, vyCZ)
  | .D => (⟨1, 1, by decide⟩, vyDZ)
  | .E => (⟨0, 1, by decide⟩, ⟨1, 1, by decide⟩)

/-- Local rational coordinates of each point in gadget `G_i` relative to `P_i` at scale `1`. -/
@[expose]
def GadgetPt.locPosQ : GadgetPt → ℚ × ℚ
  | .P => (0, 0)
  | .Q => (vqOffQ, 0)
  | .A => (1, -1 / 2)
  | .B => (1, 1 / 2)
  | .C => (1, vyCQ)
  | .D => (1, vyDQ)
  | .E => (0, 1)

@[simp] theorem GadgetPt.locPosQ_P : GadgetPt.P.locPosQ = (0, 0) := rfl
@[simp] theorem GadgetPt.locPosQ_Q : GadgetPt.Q.locPosQ = (vqOffQ, 0) := rfl
@[simp] theorem GadgetPt.locPosQ_A : GadgetPt.A.locPosQ = (1, -1 / 2) := rfl
@[simp] theorem GadgetPt.locPosQ_B : GadgetPt.B.locPosQ = (1, 1 / 2) := rfl
@[simp] theorem GadgetPt.locPosQ_C : GadgetPt.C.locPosQ = (1, vyCQ) := rfl
@[simp] theorem GadgetPt.locPosQ_D : GadgetPt.D.locPosQ = (1, vyDQ) := rfl
@[simp] theorem GadgetPt.locPosQ_E : GadgetPt.E.locPosQ = (0, 1) := rfl

theorem GadgetPt.locPosQ_fst_bounds (pt : GadgetPt) :
    0 ≤ pt.locPosQ.1 ∧ pt.locPosQ.1 ≤ 1 := by
  cases pt <;> norm_num [GadgetPt.locPosQ, vqOffQ]

theorem GadgetPt.locPosQ_snd_bounds (pt : GadgetPt) :
    -1 / 2 ≤ pt.locPosQ.2 ∧ pt.locPosQ.2 ≤ 14 / 10 := by
  cases pt <;> norm_num [GadgetPt.locPosQ, vyCQ, vyDQ]

private theorem GadgetPt.toRat2_locPosZ (pt : GadgetPt) :
    QInt.toRat2 pt.locPosZ = pt.locPosQ := by
  cases pt <;>
    simp [GadgetPt.locPosZ, GadgetPt.locPosQ, QInt.toRat2, QInt.toRat,
      vqOffZ, vyCZ, vyDZ, vqOffQ, vyCQ, vyDQ]

/-- The weighted point set of the `g`-gadget Vattani `k`-means instance: `ptF` is `F` in
`G_0` (weight `5000`), and `gadget i pt` is `pt` in gadget `G_{i+1}`. -/
inductive VattaniPt (g : ℕ) : Type
  | ptF : VattaniPt g
  | gadget : Fin g → GadgetPt → VattaniPt g
  deriving DecidableEq

/-- Equivalence `VattaniPt g ≃ Unit ⊕ (Fin g × GadgetPt)` for `Fintype` and finite sums. -/
@[expose]
def vattaniPtEquiv (g : ℕ) : VattaniPt g ≃ Unit ⊕ (Fin g × GadgetPt) where
  toFun
    | .ptF => Sum.inl ()
    | .gadget i pt => Sum.inr (i, pt)
  invFun
    | Sum.inl () => .ptF
    | Sum.inr (i, pt) => .gadget i pt
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with ⟨⟩ | ⟨i, pt⟩ <;> rfl

instance instFintypeVattaniPt (g : ℕ) : Fintype (VattaniPt g) :=
  Fintype.ofEquiv _ (vattaniPtEquiv g).symm

/-- Integer weight of a point in `VattaniPt g`. -/
@[expose]
def VattaniPt.weight {g : ℕ} : VattaniPt g → ℕ
  | .ptF => 5000
  | .gadget _ pt => pt.weight

@[simp] theorem VattaniPt.weight_ptF {g : ℕ} : (VattaniPt.ptF (g := g)).weight = 5000 := rfl
@[simp] theorem VattaniPt.weight_gadget {g : ℕ} (i : Fin g) (pt : GadgetPt) :
    (VattaniPt.gadget i pt).weight = pt.weight := rfl

/-- Gadget index `0 ≤ i ≤ g` to which a point belongs (`0` for `F`, `i + 1` for `G_{i+1}`). -/
@[expose]
def VattaniPt.gadgetIdx {g : ℕ} : VattaniPt g → ℕ
  | .ptF => 0
  | .gadget i _ => i.val + 1

@[simp] theorem VattaniPt.gadgetIdx_ptF {g : ℕ} : (VattaniPt.ptF (g := g)).gadgetIdx = 0 := rfl
@[simp] theorem VattaniPt.gadgetIdx_gadget {g : ℕ} (i : Fin g) (pt : GadgetPt) :
    (VattaniPt.gadget i pt).gadgetIdx = i.val + 1 := rfl

/-- Exact rational coordinates of a point in `VattaniPt g`. -/
@[expose]
def VattaniPt.posQ {g : ℕ} : VattaniPt g → ℚ × ℚ
  | .ptF => (0, 0)
  | .gadget i pt =>
    let p := vAnchorPQ i.val
    let r := vRadQ (i.val + 1)
    let loc := pt.locPosQ
    (p.1 + r * loc.1, p.2 + r * loc.2)

@[simp] theorem VattaniPt.posQ_ptF {g : ℕ} : (VattaniPt.ptF (g := g)).posQ = (0, 0) := rfl
@[simp] theorem VattaniPt.posQ_gadget {g : ℕ} (i : Fin g) (pt : GadgetPt) :
    (VattaniPt.gadget i pt).posQ =
      ((vAnchorPQ i.val).1 + vRadQ (i.val + 1) * pt.locPosQ.1,
       (vAnchorPQ i.val).2 + vRadQ (i.val + 1) * pt.locPosQ.2) := rfl

/-- Euclidean position of a point in `VattaniPt g`. -/
@[expose]
noncomputable def VattaniPt.pos {g : ℕ} (p : VattaniPt g) : EuclideanSpace ℝ (Fin 2) :=
  pt2Q p.posQ

theorem VattaniPt.pos_eq_pt2Q {g : ℕ} (p : VattaniPt g) : p.pos = pt2Q p.posQ := rfl
@[simp] theorem VattaniPt.pos_zero {g : ℕ} (p : VattaniPt g) : p.pos 0 = (p.posQ.1 : ℝ) :=
  pt2Q_zero p.posQ
@[simp] theorem VattaniPt.pos_one {g : ℕ} (p : VattaniPt g) : p.pos 1 = (p.posQ.2 : ℝ) :=
  pt2Q_one p.posQ

/-! ### Exact Local Centroids and `ℤ`-Decidable Gap Verification -/

/-- Local rational weighted average of a list of `(point, weight)` pairs. -/
@[expose]
def meanQ (l : List ((ℚ × ℚ) × ℕ)) : ℚ × ℚ :=
  let W : ℚ := (l.map Prod.snd).sum
  let sx : ℚ := (l.map fun x ↦ x.1.1 * (x.2 : ℚ)).sum
  let sy : ℚ := (l.map fun x ↦ x.1.2 * (x.2 : ℚ)).sum
  (sx / W, sy / W)

private def meanZ (l : List ((QInt × QInt) × ℕ)) (hW : 0 < (l.map Prod.snd).sum) : QInt × QInt :=
  let W := (l.map Prod.snd).sum
  let sx := l.foldl (fun (acc : QInt) x ↦ acc.add (x.1.1.mul ⟨(x.2 : ℤ), 1, by decide⟩))
    ⟨0, 1, by decide⟩
  let sy := l.foldl (fun (acc : QInt) x ↦ acc.add (x.1.2.mul ⟨(x.2 : ℤ), 1, by decide⟩))
    ⟨0, 1, by decide⟩
  (sx.divNat W hW, sy.divNat W hW)

private theorem toRat_foldl_add (init : QInt) (l : List ((QInt × QInt) × ℕ)) :
    (l.foldl (fun (acc : QInt) x ↦ acc.add (x.1.1.mul ⟨(x.2 : ℤ), 1, by decide⟩)) init).toRat =
      init.toRat + (l.map fun x ↦ x.1.1.toRat * (x.2 : ℚ)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, QInt.toRat_add, QInt.toRat_mul]
    simp only [QInt.toRat, Nat.cast_one, div_one, Int.cast_natCast]
    ring

private theorem toRat_foldl_add_snd (init : QInt) (l : List ((QInt × QInt) × ℕ)) :
    (l.foldl (fun (acc : QInt) x ↦ acc.add (x.1.2.mul ⟨(x.2 : ℤ), 1, by decide⟩)) init).toRat =
      init.toRat + (l.map fun x ↦ x.1.2.toRat * (x.2 : ℚ)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, QInt.toRat_add, QInt.toRat_mul]
    simp only [QInt.toRat, Nat.cast_one, div_one, Int.cast_natCast]
    ring

private theorem meanZ_toRat2 (l : List ((QInt × QInt) × ℕ)) (hW : 0 < (l.map Prod.snd).sum) :
    QInt.toRat2 (meanZ l hW) = meanQ (l.map fun x ↦ (QInt.toRat2 x.1, x.2)) := by
  unfold meanZ meanQ QInt.toRat2
  dsimp only
  rw [QInt.toRat_divNat, QInt.toRat_divNat, toRat_foldl_add, toRat_foldl_add_snd]
  have h0 : (⟨0, 1, by decide⟩ : QInt).toRat = 0 := by simp [QInt.toRat]
  have hWcast : (((l.map Prod.snd).sum : ℕ) : ℚ) =
      ((l.map fun x ↦ (QInt.toRat2 x.1, x.2)).map Prod.snd).sum := by
    simp only [List.map_map, Function.comp_def, Nat.cast_list_sum]
  rw [h0, zero_add, zero_add, hWcast]
  simp only [List.map_map, Function.comp_def, QInt.toRat2]

/-- Local coordinates of `P_{i+1}` expressed in gadget `G_i`'s frame. -/
@[expose] def nextPLocQ : ℚ × ℚ := (vSLocQ.1 + (1 - vEpsQ) * vRfacQ * vRhoQ, vSLocQ.2)
/-- Local coordinates of `Q_{i+1}` expressed in gadget `G_i`'s frame. -/
@[expose] def nextQLocQ : ℚ × ℚ := (nextPLocQ.1 + vqOffQ * vRhoQ, nextPLocQ.2)

theorem vAnchorPQ_succ_eq_nextPLocQ (i : ℕ) :
    vAnchorPQ (i + 1) =
      ((vAnchorPQ i).1 + vRadQ (i + 1) * nextPLocQ.1,
       (vAnchorPQ i).2 + vRadQ (i + 1) * nextPLocQ.2) := by
  simp only [vAnchorPQ, vAnchorSQ, nextPLocQ, vSLocQ, vRadQ, pow_succ]
  ext <;> ring

theorem posQ_gadget_Q_succ_eq_nextQLocQ {g : ℕ} (i : Fin g) (h : i.val + 1 < g) :
    (VattaniPt.gadget ⟨i.val + 1, h⟩ .Q).posQ =
      ((vAnchorPQ i.val).1 + vRadQ (i.val + 1) * nextQLocQ.1,
       (vAnchorPQ i.val).2 + vRadQ (i.val + 1) * nextQLocQ.2) := by
  simp only [VattaniPt.posQ, vAnchorPQ_succ_eq_nextPLocQ, nextQLocQ, GadgetPt.locPosQ, vRadQ,
    pow_succ]
  ext <;> ring

private def nextPLocZ : QInt × QInt :=
  ((⟨1, 1, by decide⟩ : QInt).add
    (((⟨1, 1, by decide⟩ : QInt).sub vEpsZ).mul (vRfacZ.mul vRhoZ)), vSLocYZ)

private def nextQLocZ : QInt × QInt :=
  (nextPLocZ.1.add (vqOffZ.mul vRhoZ), nextPLocZ.2)

private theorem nextPLocZ_toRat2 : QInt.toRat2 nextPLocZ = nextPLocQ := by
  simp only [QInt.toRat2, nextPLocZ, nextPLocQ, vSLocQ, QInt.toRat_add, QInt.toRat_mul,
    QInt.toRat_sub, vSLocYZ_toRat, vParamsZ_toRat]
  have h1 : (⟨1, 1, by decide⟩ : QInt).toRat = 1 := by simp [QInt.toRat]
  rw [h1]; ext <;> ring

private theorem nextQLocZ_toRat2 : QInt.toRat2 nextQLocZ = nextQLocQ := by
  simp only [QInt.toRat2, nextQLocZ, nextQLocQ, QInt.toRat_add, QInt.toRat_mul, vParamsZ_toRat]
  have hP1 : nextPLocZ.1.toRat = nextPLocQ.1 := congrArg Prod.fst nextPLocZ_toRat2
  have hP2 : nextPLocZ.2.toRat = nextPLocQ.2 := congrArg Prod.snd nextPLocZ_toRat2
  rw [hP1, hP2]

private def ceListZ : GadgetState → List ((QInt × QInt) × ℕ)
  | .S0 => [(.P, 100), (.Q, 1), (.B, 400), (.C, 1100), (.D, 3100), (.E, 27400)].map
      fun (x : GadgetPt × ℕ) ↦ (x.1.locPosZ, x.2)
  | .S1 => [(.Q, 1), (.B, 400), (.C, 1100), (.D, 3100), (.E, 27400)].map
      fun (x : GadgetPt × ℕ) ↦ (x.1.locPosZ, x.2)
  | .S2 => [(.C, 1100), (.D, 3100), (.E, 27400)].map fun (x : GadgetPt × ℕ) ↦ (x.1.locPosZ, x.2)
  | .S3 | .S4 => [(.D, 3100), (.E, 27400)].map fun (x : GadgetPt × ℕ) ↦ (x.1.locPosZ, x.2)
  | .S5 => [(.E, 27400)].map fun (x : GadgetPt × ℕ) ↦ (x.1.locPosZ, x.2)
  | .S6 | .S7 | .S8 => [(.P, 100), (.Q, 1), (.E, 27400)].map
      fun (x : GadgetPt × ℕ) ↦ (x.1.locPosZ, x.2)

private def caListZ : GadgetState → List ((QInt × QInt) × ℕ)
  | .S0 | .S1 => [(GadgetPt.A.locPosZ, 400)]
  | .S2 => [(GadgetPt.A.locPosZ, 400), (GadgetPt.B.locPosZ, 400)]
  | .S3 => [(GadgetPt.P.locPosZ, 100), (GadgetPt.Q.locPosZ, 1),
      (GadgetPt.A.locPosZ, 400), (GadgetPt.B.locPosZ, 400), (GadgetPt.C.locPosZ, 1100)]
  | .S4 => [(GadgetPt.Q.locPosZ, 1), (GadgetPt.A.locPosZ, 400),
      (GadgetPt.B.locPosZ, 400), (GadgetPt.C.locPosZ, 1100)]
  | .S5 | .S6 => [(GadgetPt.A.locPosZ, 400), (GadgetPt.B.locPosZ, 400),
      (GadgetPt.C.locPosZ, 1100), (GadgetPt.D.locPosZ, 3100)]
  | .S7 => [(GadgetPt.A.locPosZ, 400), (GadgetPt.B.locPosZ, 400),
      (GadgetPt.C.locPosZ, 1100), (GadgetPt.D.locPosZ, 3100), (nextPLocZ, 100)]
  | .S8 => [(GadgetPt.A.locPosZ, 400), (GadgetPt.B.locPosZ, 400),
      (GadgetPt.C.locPosZ, 1100), (GadgetPt.D.locPosZ, 3100),
      (nextPLocZ, 100), (nextQLocZ, 1)]

private theorem ceListZ_sum_pos (s : GadgetState) : 0 < ((ceListZ s).map Prod.snd).sum := by
  cases s <;> decide

private theorem caListZ_sum_pos (s : GadgetState) : 0 < ((caListZ s).map Prod.snd).sum := by
  cases s <;> decide

private def ceLocZ (s : GadgetState) : QInt × QInt := meanZ (ceListZ s) (ceListZ_sum_pos s)
private def caLocZ (s : GadgetState) : QInt × QInt := meanZ (caListZ s) (caListZ_sum_pos s)

private def leftCaLocZ (sp : GadgetState) : QInt × QInt :=
  let c := caLocZ sp
  let s1 : QInt := ⟨1, 1, by decide⟩
  let step := (s1.sub vEpsZ).mul vRfacZ
  (((c.1.divPos vRhoZ (by decide)).sub (s1.divPos vRhoZ (by decide))).sub step,
   (c.2.divPos vRhoZ (by decide)).sub (vSLocYZ.divPos vRhoZ (by decide)))

/-- Exact local rational coordinates of the `e`-center `c_{2i+1}` of gadget `G_i` in each state. -/
def ceLocQ (s : GadgetState) : ℚ × ℚ :=
  meanQ ((ceListZ s).map fun x ↦ (QInt.toRat2 x.1, x.2))

/-- Exact local rational coordinates of the `a`-center `c_{2i+2}` of gadget `G_i` in each state. -/
def caLocQ (s : GadgetState) : ℚ × ℚ :=
  meanQ ((caListZ s).map fun x ↦ (QInt.toRat2 x.1, x.2))

/-- Position of the previous gadget's `a`-center `caLocQ sp` expressed in gadget `G_i`'s local
frame (identical to `G_0`'s center in `G_1`'s frame when `sp ∈ {S5, S7, S8}`). -/
@[expose]
def leftCaLocQ (sp : GadgetState) : ℚ × ℚ :=
  ((caLocQ sp).1 / vRhoQ - vSLocQ.1 / vRhoQ - (1 - vEpsQ) * vRfacQ,
    (caLocQ sp).2 / vRhoQ - vSLocQ.2 / vRhoQ)

theorem leftCaLocQ_frame_eq (sp : GadgetState) (i : ℕ) :
    ((vAnchorPQ (i + 1)).1 + vRadQ (i + 2) * (leftCaLocQ sp).1,
     (vAnchorPQ (i + 1)).2 + vRadQ (i + 2) * (leftCaLocQ sp).2) =
    ((vAnchorPQ i).1 + vRadQ (i + 1) * (caLocQ sp).1,
     (vAnchorPQ i).2 + vRadQ (i + 1) * (caLocQ sp).2) := by
  simp only [vAnchorPQ, vAnchorSQ, leftCaLocQ, vSLocQ, vRadQ, pow_succ]
  have hrho0 := vRhoQ_ne_zero
  ext <;> field_simp [hrho0] <;> ring

private theorem ceLocZ_toRat2 (s : GadgetState) : QInt.toRat2 (ceLocZ s) = ceLocQ s :=
  meanZ_toRat2 _ _

private theorem caLocZ_toRat2 (s : GadgetState) : QInt.toRat2 (caLocZ s) = caLocQ s :=
  meanZ_toRat2 _ _

private theorem leftCaLocZ_toRat2 (sp : GadgetState) :
    QInt.toRat2 (leftCaLocZ sp) = leftCaLocQ sp := by
  have hc1 : (caLocZ sp).1.toRat = (caLocQ sp).1 := congrArg Prod.fst (caLocZ_toRat2 sp)
  have hc2 : (caLocZ sp).2.toRat = (caLocQ sp).2 := congrArg Prod.snd (caLocZ_toRat2 sp)
  simp only [QInt.toRat2, leftCaLocZ, leftCaLocQ, vSLocQ, QInt.toRat_sub, QInt.toRat_mul,
    QInt.toRat_divPos, vSLocYZ_toRat, vParamsZ_toRat, hc1, hc2]
  have h1 : (⟨1, 1, by decide⟩ : QInt).toRat = 1 := by simp [QInt.toRat]
  rw [h1]

/-- Valid adjacent pair `(sp, si)` matching `IsValidConfig`. -/
@[expose]
def validAdjPair (sp si : GadgetState) : Bool :=
  (decide (sp = .S7) == (decide (si = .S1) || decide (si = .S4))) &&
  (decide (sp = .S8) == (decide (si = .S2) || decide (si = .S5))) &&
  (!decide (sp = .S6) || decide (si = .S6))

theorem validAdjPair_eq_true_iff (sp si : GadgetState) :
    validAdjPair sp si = true ↔
      ((sp = .S7 ↔ si = .S1 ∨ si = .S4) ∧
       (sp = .S8 ↔ si = .S2 ∨ si = .S5) ∧
       (sp = .S6 → si = .S6)) := by
  cases sp <;> cases si <;> decide

/-- Which of the three local centers (`0 = lc`, `1 = ce`, `2 = ca`) owns `pt` in state `s`. -/
@[expose]
def localOwner (s : GadgetState) (pt : GadgetPt) : Fin 3 :=
  match pt with
  | .P =>
    match s with
    | .S1 | .S2 | .S4 | .S5 => 0
    | .S3 => 2
    | .S0 | .S6 | .S7 | .S8 => 1
  | .Q =>
    match s with
    | .S2 | .S5 => 0
    | .S3 | .S4 => 2
    | .S0 | .S1 | .S6 | .S7 | .S8 => 1
  | .A => 2
  | .B =>
    match s with
    | .S0 | .S1 => 1
    | _ => 2
  | .C =>
    match s with
    | .S0 | .S1 | .S2 => 1
    | _ => 2
  | .D =>
    match s with
    | .S0 | .S1 | .S2 | .S3 | .S4 => 1
    | _ => 2
  | .E => 1

/-- Next state of gadget `G_i` (up to `S6/S7`, which agree on local owners of `G_i`) given left
neighbor state `sp` and current state `si`. -/
@[expose]
def localNextState (sp si : GadgetState) : GadgetState :=
  match si with
  | .S0 => if sp = .S5 then .S1 else .S0
  | .S1 => .S2
  | .S2 => .S3
  | .S3 => if sp = .S5 then .S4 else .S3
  | .S4 => .S5
  | .S5 => .S6
  | .S6 => .S6
  | .S7 => .S8
  | .S8 => .S0

/-- Evaluate the three local competitor centers (`0 = lc`, `1 = ce`, `2 = ca`) for `(sp, si)`. -/
@[expose]
def localCenterQ (sp si : GadgetState) : Fin 3 → ℚ × ℚ
  | 0 => leftCaLocQ sp
  | 1 => ceLocQ si
  | 2 => caLocQ si

@[simp] theorem localCenterQ_zero (sp si : GadgetState) :
    localCenterQ sp si 0 = leftCaLocQ sp := rfl
@[simp] theorem localCenterQ_one (sp si : GadgetState) :
    localCenterQ sp si 1 = ceLocQ si := rfl
@[simp] theorem localCenterQ_two (sp si : GadgetState) :
    localCenterQ sp si 2 = caLocQ si := rfl

theorem localOwner_P_eq_zero_iff (s : GadgetState) :
    localOwner s .P = 0 ↔ s = .S1 ∨ s = .S2 ∨ s = .S4 ∨ s = .S5 := by
  cases s <;> decide

theorem localOwner_Q_eq_zero_iff (s : GadgetState) :
    localOwner s .Q = 0 ↔ s = .S2 ∨ s = .S5 := by
  cases s <;> decide

theorem localOwner_ne_zero_of_ne_PQ (s : GadgetState) (pt : GadgetPt)
    (hP : pt ≠ .P) (hQ : pt ≠ .Q) : localOwner s pt ≠ 0 := by
  cases s <;> cases pt <;> simp_all [localOwner]

theorem localOwner_S7_eq_S6 (pt : GadgetPt) : localOwner .S7 pt = localOwner .S6 pt := by
  cases pt <;> decide

theorem localOwner_localNextState_eq (sPrev s : GadgetState) (pt : GadgetPt) :
    localOwner (localNextState sPrev s) pt =
      localOwner (match s with
        | .S0 => if sPrev = .S5 then .S1 else .S0
        | .S1 => .S2 | .S2 => .S3
        | .S3 => if sPrev = .S5 then .S4 else .S3
        | .S4 => .S5 | .S5 => .S6 | .S6 => .S6 | .S7 => .S8 | .S8 => .S0) pt := rfl

private def localCenterZ (sp si : GadgetState) : Fin 3 → QInt × QInt
  | 0 => leftCaLocZ sp
  | 1 => ceLocZ si
  | 2 => caLocZ si

private theorem localCenterZ_toRat2 (sp si : GadgetState) (c : Fin 3) :
    QInt.toRat2 (localCenterZ sp si c) = localCenterQ sp si c := by
  fin_cases c
  · exact leftCaLocZ_toRat2 sp
  · exact ceLocZ_toRat2 si
  · exact caLocZ_toRat2 si

/-- All 9 states as a list for compact finite decidability checks (`≤ 81` pairs per lemma). -/
def allGadgetStates : List GadgetState :=
  [.S0, .S1, .S2, .S3, .S4, .S5, .S6, .S7, .S8]

private theorem mem_allGadgetStates (s : GadgetState) : s ∈ allGadgetStates := by
  cases s <;> simp [allGadgetStates]

private def gapZ : QInt := ⟨2, 1000000, by decide⟩

/-- Upper bound on the winning local squared distance for each point type. -/
@[expose]
def maxWinSqQ : GadgetPt → ℚ
  | .P => 1051 / 1000
  | .Q => 1051 / 1000
  | .A => 324 / 100
  | .B => 125 / 100
  | .C => 109 / 100
  | .D => 114 / 100
  | .E => 22 / 1000

theorem maxWinSqQ_le (pt : GadgetPt) : maxWinSqQ pt ≤ 324 / 100 := by
  cases pt <;> norm_num [maxWinSqQ]

@[simp] theorem maxWinSqQ_P : maxWinSqQ .P = 1051 / 1000 := rfl
@[simp] theorem maxWinSqQ_Q : maxWinSqQ .Q = 1051 / 1000 := rfl

private def maxWinSqZ : GadgetPt → QInt
  | .P => ⟨1051, 1000, by decide⟩
  | .Q => ⟨1051, 1000, by decide⟩
  | .A => ⟨324, 100, by decide⟩
  | .B => ⟨125, 100, by decide⟩
  | .C => ⟨109, 100, by decide⟩
  | .D => ⟨114, 100, by decide⟩
  | .E => ⟨22, 1000, by decide⟩

private theorem maxWinSqZ_toRat (pt : GadgetPt) : (maxWinSqZ pt).toRat = maxWinSqQ pt := by
  cases pt <;> simp [maxWinSqZ, maxWinSqQ, QInt.toRat]

/-- Pure `ℤ`-arithmetic local gap checker across all `81` state pairs `(sp, si)`. -/
private def localGapOkZ (pt : GadgetPt) : Bool :=
  allGadgetStates.all fun sp ↦
    allGadgetStates.all fun si ↦
      if validAdjPair sp si then
        let w := localOwner (localNextState sp si) pt
        let dw := QInt.sqDist pt.locPosZ (localCenterZ sp si w)
        dw.le (maxWinSqZ pt) &&
        ([0, 1, 2] : List (Fin 3)).all fun c ↦
          if c == w then true
          else (dw.add gapZ).le (QInt.sqDist pt.locPosZ (localCenterZ sp si c))
      else true

private theorem localGapOkZ_P : localGapOkZ .P = true := by decide
private theorem localGapOkZ_Q : localGapOkZ .Q = true := by decide
private theorem localGapOkZ_A : localGapOkZ .A = true := by decide
private theorem localGapOkZ_B : localGapOkZ .B = true := by decide
private theorem localGapOkZ_C : localGapOkZ .C = true := by decide
private theorem localGapOkZ_D : localGapOkZ .D = true := by decide
private theorem localGapOkZ_E : localGapOkZ .E = true := by decide

private theorem localGapOkZ_all (pt : GadgetPt) : localGapOkZ pt = true := by
  cases pt
  · exact localGapOkZ_P
  · exact localGapOkZ_Q
  · exact localGapOkZ_A
  · exact localGapOkZ_B
  · exact localGapOkZ_C
  · exact localGapOkZ_D
  · exact localGapOkZ_E

private theorem localCenter_boundsZ :
    allGadgetStates.all (fun s ↦
      (⟨0, 1, by decide⟩ : QInt).le (ceLocZ s).1 &&
      (ceLocZ s).1.le ⟨15, 100, by decide⟩ &&
      (⟨99, 100, by decide⟩ : QInt).le (ceLocZ s).2 &&
      (ceLocZ s).2.le ⟨105, 100, by decide⟩ &&
      (⟨9, 10, by decide⟩ : QInt).le (caLocZ s).1 &&
      (caLocZ s).1.le ⟨201, 100, by decide⟩ &&
      (⟨-1, 2, by decide⟩ : QInt).le (caLocZ s).2 &&
      (caLocZ s).2.le ⟨1, 1, by decide⟩) = true := by
  decide

/-- Extract coordinate bounds for `ceLocQ s` and `caLocQ s`. -/
theorem ceLocQ_caLocQ_bounds (s : GadgetState) :
    0 ≤ (ceLocQ s).1 ∧ (ceLocQ s).1 ≤ 15 / 100 ∧
    99 / 100 ≤ (ceLocQ s).2 ∧ (ceLocQ s).2 ≤ 105 / 100 ∧
    9 / 10 ≤ (caLocQ s).1 ∧ (caLocQ s).1 ≤ 201 / 100 ∧
    -1 / 2 ≤ (caLocQ s).2 ∧ (caLocQ s).2 ≤ 1 := by
  have h := List.all_eq_true.mp localCenter_boundsZ s (mem_allGadgetStates s)
  simp only [Bool.and_eq_true] at h
  have hce1 : (ceLocZ s).1.toRat = (ceLocQ s).1 := congrArg Prod.fst (ceLocZ_toRat2 s)
  have hce2 : (ceLocZ s).2.toRat = (ceLocQ s).2 := congrArg Prod.snd (ceLocZ_toRat2 s)
  have hca1 : (caLocZ s).1.toRat = (caLocQ s).1 := congrArg Prod.fst (caLocZ_toRat2 s)
  have hca2 : (caLocZ s).2.toRat = (caLocQ s).2 := congrArg Prod.snd (caLocZ_toRat2 s)
  rw [← hce1, ← hce2, ← hca1, ← hca2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [QInt.toRat] using QInt.toRat_le h.1.1.1.1.1.1.1
  · simpa [QInt.toRat] using QInt.toRat_le h.1.1.1.1.1.1.2
  · simpa [QInt.toRat] using QInt.toRat_le h.1.1.1.1.1.2
  · simpa [QInt.toRat] using QInt.toRat_le h.1.1.1.1.2
  · simpa [QInt.toRat] using QInt.toRat_le h.1.1.1.2
  · simpa [QInt.toRat] using QInt.toRat_le h.1.1.2
  · simpa [QInt.toRat] using QInt.toRat_le h.1.2
  · simpa [QInt.toRat] using QInt.toRat_le h.2

/-- Every local point `pt` has its winning center beating both other local competitors by at least
`2 * 10⁻⁶` in squared distance. -/
theorem local_competitor_gap {sp si : GadgetState} (hv : validAdjPair sp si = true)
    (pt : GadgetPt) (c : Fin 3) (hc : c ≠ localOwner (localNextState sp si) pt) :
    sqDistQ pt.locPosQ (localCenterQ sp si (localOwner (localNextState sp si) pt)) +
      (2 / 1000000 : ℚ) ≤ sqDistQ pt.locPosQ (localCenterQ sp si c) := by
  have h1 := List.all_eq_true.mp (localGapOkZ_all pt) sp (mem_allGadgetStates sp)
  have h2 := List.all_eq_true.mp h1 si (mem_allGadgetStates si)
  simp only [hv, ↓reduceIte, Bool.and_eq_true] at h2
  have hmem : c ∈ ([0, 1, 2] : List (Fin 3)) := by fin_cases c <;> simp
  have h3 := List.all_eq_true.mp h2.2 c hmem
  have hne : (c == localOwner (localNextState sp si) pt) = false := beq_false_of_ne hc
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at h3
  have hle := QInt.toRat_le h3
  rw [QInt.toRat_add, QInt.toRat_sqDist, QInt.toRat_sqDist, pt.toRat2_locPosZ,
    localCenterZ_toRat2, localCenterZ_toRat2] at hle
  simpa [gapZ, QInt.toRat] using hle

/-- Every local point lies within `maxWinSqQ pt` squared distance of its winning local center. -/
theorem local_winner_le_maxWinSq {sp si : GadgetState} (hv : validAdjPair sp si = true)
    (pt : GadgetPt) :
    sqDistQ pt.locPosQ (localCenterQ sp si (localOwner (localNextState sp si) pt)) ≤
      maxWinSqQ pt := by
  have h1 := List.all_eq_true.mp (localGapOkZ_all pt) sp (mem_allGadgetStates sp)
  have h2 := List.all_eq_true.mp h1 si (mem_allGadgetStates si)
  simp only [hv, ↓reduceIte, Bool.and_eq_true] at h2
  have hle := QInt.toRat_le h2.1
  rwa [QInt.toRat_sqDist, pt.toRat2_locPosZ, localCenterZ_toRat2, maxWinSqZ_toRat] at hle

/-! ### Local Weighted-Centroid Identities and Base-Gadget Bounds -/

/-- Local weighted centroid identity for `ceLocQ s`. -/
theorem ceLocQ_weighted_sum (s : GadgetState) :
    (0 : ℚ) < (∑ pt ∈ allGadgetPts, if localOwner s pt = 1 then (pt.weight : ℚ) else 0) ∧
    (∑ pt ∈ allGadgetPts, if localOwner s pt = 1 then (pt.weight : ℚ) * pt.locPosQ.1 else 0) =
      (∑ pt ∈ allGadgetPts, if localOwner s pt = 1 then (pt.weight : ℚ) else 0) * (ceLocQ s).1 ∧
    (∑ pt ∈ allGadgetPts, if localOwner s pt = 1 then (pt.weight : ℚ) * pt.locPosQ.2 else 0) =
      (∑ pt ∈ allGadgetPts, if localOwner s pt = 1 then (pt.weight : ℚ) else 0) * (ceLocQ s).2 := by
  cases s <;>
    simp only [ceLocQ, ceListZ, meanQ, allGadgetPts, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Finset.sum_singleton, reduceCtorEq, or_self, not_false_eq_true,
      localOwner, GadgetPt.weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, GadgetPt.toRat2_locPosZ, Fin.isValue,
      ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide] <;>
    exact ⟨by norm_num, by ring_nf, by ring_nf⟩

/-- Local weighted centroid identity for `caLocQ s` (including `P_{i+1}, Q_{i+1}` for `S7, S8`). -/
theorem caLocQ_weighted_sum (s : GadgetState) :
    (0 : ℚ) < ((∑ pt ∈ allGadgetPts, if localOwner s pt = 2 then (pt.weight : ℚ) else 0) +
      (if s = .S7 ∨ s = .S8 then 100 else 0) + (if s = .S8 then 1 else 0)) ∧
    ((∑ pt ∈ allGadgetPts, if localOwner s pt = 2 then (pt.weight : ℚ) * pt.locPosQ.1 else 0) +
      (if s = .S7 ∨ s = .S8 then 100 * nextPLocQ.1 else 0) +
      (if s = .S8 then 1 * nextQLocQ.1 else 0)) =
      ((∑ pt ∈ allGadgetPts, if localOwner s pt = 2 then (pt.weight : ℚ) else 0) +
        (if s = .S7 ∨ s = .S8 then 100 else 0) + (if s = .S8 then 1 else 0)) * (caLocQ s).1 ∧
    ((∑ pt ∈ allGadgetPts, if localOwner s pt = 2 then (pt.weight : ℚ) * pt.locPosQ.2 else 0) +
      (if s = .S7 ∨ s = .S8 then 100 * nextPLocQ.2 else 0) +
      (if s = .S8 then 1 * nextQLocQ.2 else 0)) =
      ((∑ pt ∈ allGadgetPts, if localOwner s pt = 2 then (pt.weight : ℚ) else 0) +
        (if s = .S7 ∨ s = .S8 then 100 else 0) + (if s = .S8 then 1 else 0)) * (caLocQ s).2 := by
  cases s <;>
    simp only [caLocQ, caListZ, meanQ, allGadgetPts, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Finset.sum_singleton, reduceCtorEq, or_self, or_true, true_or,
      not_false_eq_true, localOwner, GadgetPt.weight, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, GadgetPt.toRat2_locPosZ, nextPLocZ_toRat2, nextQLocZ_toRat2,
      Fin.isValue, ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide] <;>
    exact ⟨by norm_num, by ring_nf, by ring_nf⟩

/-- Virtual state of `G_0` matching `prevGadgetState` at `i = 0`. -/
@[expose]
def zeroPrevState : GadgetState → GadgetState
  | .S1 | .S4 => .S7
  | .S2 | .S5 => .S8
  | _ => .S5

@[simp] theorem zeroPrevState_S0 : zeroPrevState .S0 = .S5 := rfl
@[simp] theorem zeroPrevState_S1 : zeroPrevState .S1 = .S7 := rfl
@[simp] theorem zeroPrevState_S2 : zeroPrevState .S2 = .S8 := rfl
@[simp] theorem zeroPrevState_S3 : zeroPrevState .S3 = .S5 := rfl
@[simp] theorem zeroPrevState_S4 : zeroPrevState .S4 = .S7 := rfl
@[simp] theorem zeroPrevState_S5 : zeroPrevState .S5 = .S8 := rfl
@[simp] theorem zeroPrevState_S6 : zeroPrevState .S6 = .S5 := rfl
@[simp] theorem zeroPrevState_S7 : zeroPrevState .S7 = .S5 := rfl
@[simp] theorem zeroPrevState_S8 : zeroPrevState .S8 = .S5 := rfl

theorem localNextState_zeroPrev_eq (s : GadgetState) (pt : GadgetPt) :
    localOwner (localNextState (zeroPrevState s) s) pt =
      localOwner (match s with
        | .S0 => .S1 | .S1 => .S2 | .S2 => .S3 | .S3 => .S4
        | .S4 => .S5 | .S5 => .S6 | .S6 => .S6 | .S7 => .S8 | .S8 => .S0) pt := by
  cases s <;> cases pt <;> decide

/-- Exact weighted-centroid identities and bounds for center `0` (`G_0` plus stolen `P_1, Q_1`). -/
theorem leftCaLocQ_zero_weighted_sum (s0 : GadgetState) :
    let c0 := ((vAnchorPQ 0).1 + vRadQ 1 * (leftCaLocQ (zeroPrevState s0)).1,
      (vAnchorPQ 0).2 + vRadQ 1 * (leftCaLocQ (zeroPrevState s0)).2)
    (∑ pt ∈ allGadgetPts, if localOwner s0 pt = 0 then
        (pt.weight : ℚ) * ((vAnchorPQ 0).1 + vRadQ 1 * pt.locPosQ.1) else 0) =
      (5000 + ∑ pt ∈ allGadgetPts, if localOwner s0 pt = 0 then (pt.weight : ℚ) else 0) * c0.1 ∧
    (∑ pt ∈ allGadgetPts, if localOwner s0 pt = 0 then
        (pt.weight : ℚ) * ((vAnchorPQ 0).2 + vRadQ 1 * pt.locPosQ.2) else 0) =
      (5000 + ∑ pt ∈ allGadgetPts, if localOwner s0 pt = 0 then (pt.weight : ℚ) else 0) * c0.2 ∧
    0 ≤ c0.1 ∧ c0.1 ≤ (3 / 100 : ℚ) * vRadQ 1 ∧ c0.2 = 0 := by
  cases s0 <;>
    simp only [zeroPrevState, vAnchorPQ, vAnchorSQ, vRadQ, pow_one, leftCaLocQ, vSLocQ, caLocQ,
      caListZ, meanQ, allGadgetPts, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, reduceCtorEq, or_self, not_false_eq_true, localOwner, GadgetPt.weight,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      GadgetPt.toRat2_locPosZ, nextPLocZ_toRat2, nextQLocZ_toRat2, nextPLocQ, nextQLocQ,
      GadgetPt.locPosQ, Fin.isValue, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide] <;>
    norm_num [vRfacQ, vyCQ, vyDQ, vRhoQ, vEpsQ, vqOffQ, vSLocYQ]

/-- Exact local lower bound `(1.0419 + pt.x)^2 ≥ maxWinSqQ pt + 2e-6` used for far-left centers. -/
theorem local_left_gap_sq (pt : GadgetPt) :
    maxWinSqQ pt + (2 / 1000000 : ℚ) ≤ (10419 / 10000 + pt.locPosQ.1) ^ 2 := by
  cases pt <;> norm_num [maxWinSqQ, GadgetPt.locPosQ, vqOffQ]

private theorem local_excess_S4_gapZ :
    (((QInt.sqDist GadgetPt.P.locPosZ (ceLocZ .S3)).sub
      (QInt.sqDist GadgetPt.P.locPosZ (leftCaLocZ .S5))).add
        ⟨1, 100000, by decide⟩).le
      ((QInt.sqDist GadgetPt.Q.locPosZ (ceLocZ .S3)).sub
        (QInt.sqDist GadgetPt.Q.locPosZ (caLocZ .S3))) = true := by
  decide

/-- Exact rational comparison for `S3 → S4` (`prev = S5`): stealing `P_i` from `lc(S5)` beats
stealing `Q_i` from `ca(S3)` by at least `10⁻⁵` in local squared-distance excess. -/
theorem local_excess_S4_gap :
    sqDistQ GadgetPt.P.locPosQ (ceLocQ .S3) - sqDistQ GadgetPt.P.locPosQ (leftCaLocQ .S5) +
      (1 / 100000 : ℚ) ≤
    sqDistQ GadgetPt.Q.locPosQ (ceLocQ .S3) - sqDistQ GadgetPt.Q.locPosQ (caLocQ .S3) := by
  have h := QInt.toRat_le local_excess_S4_gapZ
  rw [QInt.toRat_add, QInt.toRat_sub, QInt.toRat_sub, QInt.toRat_sqDist, QInt.toRat_sqDist,
    QInt.toRat_sqDist, QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, GadgetPt.toRat2_locPosZ,
    ceLocZ_toRat2, leftCaLocZ_toRat2, caLocZ_toRat2] at h
  simpa [QInt.toRat] using h

private theorem local_excess_S3_boundsZ :
    (QInt.sqDist GadgetPt.P.locPosZ (ceLocZ .S2)).le ⟨11, 10, by decide⟩ &&
    (⟨1, 1, by decide⟩ : QInt).le (QInt.sqDist GadgetPt.P.locPosZ (caLocZ .S2)) &&
    (QInt.sqDist GadgetPt.P.locPosZ (ceLocZ .S3)).le ⟨11, 10, by decide⟩ &&
    (⟨1, 1, by decide⟩ : QInt).le (QInt.sqDist GadgetPt.P.locPosZ (caLocZ .S3)) = true := by
  decide

/-- Exact rational squared-distance bounds for `P_i` in `S2 → S3` and `S3 → S3`. -/
theorem local_excess_S3_bounds (s : GadgetState) (hs : s = .S2 ∨ s = .S3) :
    sqDistQ GadgetPt.P.locPosQ (ceLocQ s) ≤ 11 / 10 ∧
    1 ≤ sqDistQ GadgetPt.P.locPosQ (caLocQ s) := by
  have h := local_excess_S3_boundsZ
  simp only [Bool.and_eq_true] at h
  rcases hs with rfl | rfl
  · constructor
    · have h1 := QInt.toRat_le h.1.1.1
      rw [QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, ceLocZ_toRat2] at h1
      simpa [QInt.toRat] using h1
    · have h2 := QInt.toRat_le h.1.1.2
      rw [QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, caLocZ_toRat2] at h2
      simpa [QInt.toRat] using h2
  · constructor
    · have h1 := QInt.toRat_le h.1.2
      rw [QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, ceLocZ_toRat2] at h1
      simpa [QInt.toRat] using h1
    · have h2 := QInt.toRat_le h.2
      rw [QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, caLocZ_toRat2] at h2
      simpa [QInt.toRat] using h2

private theorem local_S4_sqDist_le_twoZ :
    (QInt.sqDist GadgetPt.P.locPosZ (ceLocZ .S3)).le ⟨2, 1, by decide⟩ &&
    (QInt.sqDist GadgetPt.P.locPosZ (leftCaLocZ .S5)).le ⟨2, 1, by decide⟩ &&
    (QInt.sqDist GadgetPt.Q.locPosZ (ceLocZ .S3)).le ⟨2, 1, by decide⟩ &&
    (QInt.sqDist GadgetPt.Q.locPosZ (caLocZ .S3)).le ⟨2, 1, by decide⟩ = true := by
  decide

/-- Exact rational upper bound `sqDistQ pt c ≤ 2` for the 4 local pairs involved in `S3 → S4`. -/
theorem local_S4_sqDist_le_two :
    sqDistQ GadgetPt.P.locPosQ (ceLocQ .S3) ≤ 2 ∧
    sqDistQ GadgetPt.P.locPosQ (leftCaLocQ .S5) ≤ 2 ∧
    sqDistQ GadgetPt.Q.locPosQ (ceLocQ .S3) ≤ 2 ∧
    sqDistQ GadgetPt.Q.locPosQ (caLocQ .S3) ≤ 2 := by
  have h := local_S4_sqDist_le_twoZ
  simp only [Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := QInt.toRat_le h.1.1.1
    rw [QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, ceLocZ_toRat2] at h1
    simpa [QInt.toRat] using h1
  · have h2 := QInt.toRat_le h.1.1.2
    rw [QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, leftCaLocZ_toRat2] at h2
    simpa [QInt.toRat] using h2
  · have h3 := QInt.toRat_le h.1.2
    rw [QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, ceLocZ_toRat2] at h3
    simpa [QInt.toRat] using h3
  · have h4 := QInt.toRat_le h.2
    rw [QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, caLocZ_toRat2] at h4
    simpa [QInt.toRat] using h4

private theorem leftCaLocQ_S8_Q_le_fourZ :
    (QInt.sqDist GadgetPt.Q.locPosZ (leftCaLocZ .S8)).le ⟨4, 1, by decide⟩ = true := by
  decide

/-- Exact local squared-distance bound `sqDistQ Q (leftCaLocQ S8) ≤ 4`. -/
theorem leftCaLocQ_S8_Q_le_four :
    sqDistQ GadgetPt.Q.locPosQ (leftCaLocQ .S8) ≤ 4 := by
  have h := QInt.toRat_le leftCaLocQ_S8_Q_le_fourZ
  rw [QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, leftCaLocZ_toRat2] at h
  simpa [QInt.toRat] using h

private theorem local_excess_S25_gapZ :
    (((QInt.sqDist GadgetPt.Q.locPosZ (ceLocZ .S1)).sub
      (QInt.sqDist GadgetPt.Q.locPosZ (leftCaLocZ .S7))).add
        ⟨1, 2, by decide⟩).le
      ((QInt.sqDist GadgetPt.A.locPosZ (ceLocZ .S1)).sub
        (QInt.sqDist GadgetPt.A.locPosZ (caLocZ .S1))) &&
    (((QInt.sqDist GadgetPt.Q.locPosZ (ceLocZ .S4)).sub
      (QInt.sqDist GadgetPt.Q.locPosZ (leftCaLocZ .S7))).add
        ⟨1, 2, by decide⟩).le
      ((QInt.sqDist GadgetPt.A.locPosZ (ceLocZ .S4)).sub
        (QInt.sqDist GadgetPt.A.locPosZ (caLocZ .S4))) = true := by
  decide

/-- Exact rational comparison for `S1 → S2` and `S4 → S5` (`prev = S7`): stealing `Q_i` from
`lc(S7)` beats stealing `A_i` from `ca(s)` by at least `1 / 2` in local squared-distance excess. -/
theorem local_excess_S25_gap (s : GadgetState) (hs : s = .S1 ∨ s = .S4) :
    sqDistQ GadgetPt.Q.locPosQ (ceLocQ s) - sqDistQ GadgetPt.Q.locPosQ (leftCaLocQ .S7) +
      (1 / 2 : ℚ) ≤
    sqDistQ GadgetPt.A.locPosQ (ceLocQ s) - sqDistQ GadgetPt.A.locPosQ (caLocQ s) := by
  have h := local_excess_S25_gapZ
  simp only [Bool.and_eq_true] at h
  rcases hs with rfl | rfl
  · have h1 := QInt.toRat_le h.1
    rw [QInt.toRat_add, QInt.toRat_sub, QInt.toRat_sub, QInt.toRat_sqDist, QInt.toRat_sqDist,
      QInt.toRat_sqDist, QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, GadgetPt.toRat2_locPosZ,
      ceLocZ_toRat2, leftCaLocZ_toRat2, caLocZ_toRat2] at h1
    simpa [QInt.toRat] using h1
  · have h2 := QInt.toRat_le h.2
    rw [QInt.toRat_add, QInt.toRat_sub, QInt.toRat_sub, QInt.toRat_sqDist, QInt.toRat_sqDist,
      QInt.toRat_sqDist, QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, GadgetPt.toRat2_locPosZ,
      ceLocZ_toRat2, leftCaLocZ_toRat2, caLocZ_toRat2] at h2
    simpa [QInt.toRat] using h2

private theorem local_S25_sqDist_le_fourZ :
    (QInt.sqDist GadgetPt.Q.locPosZ (ceLocZ .S1)).le ⟨4, 1, by decide⟩ &&
    (QInt.sqDist GadgetPt.Q.locPosZ (leftCaLocZ .S7)).le ⟨4, 1, by decide⟩ &&
    (QInt.sqDist GadgetPt.A.locPosZ (ceLocZ .S1)).le ⟨4, 1, by decide⟩ &&
    (QInt.sqDist GadgetPt.A.locPosZ (caLocZ .S1)).le ⟨4, 1, by decide⟩ &&
    (QInt.sqDist GadgetPt.Q.locPosZ (ceLocZ .S4)).le ⟨4, 1, by decide⟩ &&
    (QInt.sqDist GadgetPt.A.locPosZ (ceLocZ .S4)).le ⟨4, 1, by decide⟩ &&
    (QInt.sqDist GadgetPt.A.locPosZ (caLocZ .S4)).le ⟨4, 1, by decide⟩ = true := by
  decide

/-- Exact rational upper bound `sqDistQ pt c ≤ 4` for the 4 local pairs involved in `S1 → S2` and
`S4 → S5`. -/
theorem local_S25_sqDist_le_four (s : GadgetState) (hs : s = .S1 ∨ s = .S4) :
    sqDistQ GadgetPt.Q.locPosQ (ceLocQ s) ≤ 4 ∧
    sqDistQ GadgetPt.Q.locPosQ (leftCaLocQ .S7) ≤ 4 ∧
    sqDistQ GadgetPt.A.locPosQ (ceLocQ s) ≤ 4 ∧
    sqDistQ GadgetPt.A.locPosQ (caLocQ s) ≤ 4 := by
  have h := local_S25_sqDist_le_fourZ
  simp only [Bool.and_eq_true] at h
  have hQlc : sqDistQ GadgetPt.Q.locPosQ (leftCaLocQ .S7) ≤ 4 := by
    have h1 := QInt.toRat_le h.1.1.1.1.1.2
    rw [QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, leftCaLocZ_toRat2] at h1
    simpa [QInt.toRat] using h1
  rcases hs with rfl | rfl
  · refine ⟨?_, hQlc, ?_, ?_⟩
    · have h1 := QInt.toRat_le h.1.1.1.1.1.1
      rw [QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, ceLocZ_toRat2] at h1
      simpa [QInt.toRat] using h1
    · have h1 := QInt.toRat_le h.1.1.1.1.2
      rw [QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, ceLocZ_toRat2] at h1
      simpa [QInt.toRat] using h1
    · have h1 := QInt.toRat_le h.1.1.1.2
      rw [QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, caLocZ_toRat2] at h1
      simpa [QInt.toRat] using h1
  · refine ⟨?_, hQlc, ?_, ?_⟩
    · have h1 := QInt.toRat_le h.1.1.2
      rw [QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, ceLocZ_toRat2] at h1
      simpa [QInt.toRat] using h1
    · have h1 := QInt.toRat_le h.1.2
      rw [QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, ceLocZ_toRat2] at h1
      simpa [QInt.toRat] using h1
    · have h1 := QInt.toRat_le h.2
      rw [QInt.toRat_sqDist, GadgetPt.toRat2_locPosZ, caLocZ_toRat2] at h1
      simpa [QInt.toRat] using h1

end Papers.arxiv_2401_05841
