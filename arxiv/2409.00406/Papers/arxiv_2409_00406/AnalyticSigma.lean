module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. E. Harrow, A. N. W. Hone, "Casting
   more light in the shadows: dual Somos-5 sequences", arXiv:2409.00406 (v1),
   https://arxiv.org/abs/2409.00406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00406.DualSomosBasic
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import PaperLib.Analysis.SpecialFunctions.WeierstrassSigma

import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Analytic Weierstrass Sigma Solutions of Somos-5

Complete formalization under standard Lean axioms of the forward Weierstrass sigma solution and
parameter equations in Section 3 (`S5shadows.tex:376–446`) of Harrow and Hone, *Casting more light
in the shadows: dual Somos-5 sequences* (`arXiv:2409.00406v1`).

## Main declarations

* `ringZPow`: bidirectional integer power in any commutative ring via `Ring.inverse`.
* `isSomos5_of_riemann_addition`: abstract verification of the Somos-5 recurrence over any
  `ℂ`-algebra `R` for a function satisfying Riemann's three-term addition relation.
* `sigmaMu`, `analyticSomos5Seq`, `sigmaAlpha`, `sigmaBeta`, `isSomos5_analyticSomos5Seq`: the
  Weierstrass sigma analytic formula for complex Somos-5 orbits and the forward direction of
  Theorem 3.1.
* `sigmaMu_eq_derivWeierstrassP_div`, `weierstrassG2_eq_of_invariant`,
  `weierstrassG3_eq_weierstrassP`, `sigmaAlpha_eq_weierstrassP`, `weierstrassP_eq_of_sigmaAlpha`,
  `sigmaBeta_add_sigmaAlpha_mul_eq_pow_four`: elliptic curve parameter equations.

## Source correspondence

* `S5shadows.tex` `\label{SomosSolutionTheorem}`, `\label{Bconstraint}`.

## Formalization Notes

* In `S5shadows.tex:398` (`\label{g23}`, `arXiv:2409.00406v1`), the formula for `g_2` is printed
  as `g_2 = 12 \tilde{\lambda} - 2 J`, omitting the square on `\tilde{\lambda}`; the exact
  relation proved in `weierstrassG2_eq_of_invariant` is `g_2 = 12 \tilde{\lambda}^2 - 2 J`
  (matching `J = 6 \wp(\kappa)^2 - g_2 / 2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_00406

open PeriodPair

/-! ### 1. Integer powers in commutative rings and abstract Riemann-addition Somos-5 orbits -/

/-- Bidirectional integer power `x ^ k` in any commutative ring `R` via `Ring.inverse`, agreeing
with native `zpow` over fields and with `Units` powers on `Rˣ`. -/
def ringZPow {R : Type*} [CommRing R] (x : R) (k : ℤ) : R :=
  if 0 ≤ k then x ^ k.toNat else Ring.inverse x ^ (-k).toNat

theorem ringZPow_def {R : Type*} [CommRing R] (x : R) (k : ℤ) :
    ringZPow x k = if 0 ≤ k then x ^ k.toNat else Ring.inverse x ^ (-k).toNat := by rfl

theorem ringZPow_of_nonneg {R : Type*} [CommRing R] (x : R) {k : ℤ} (hk : 0 ≤ k) :
    ringZPow x k = x ^ k.toNat := by simp [ringZPow_def, hk]

theorem ringZPow_of_neg {R : Type*} [CommRing R] (x : R) {k : ℤ} (hk : k < 0) :
    ringZPow x k = Ring.inverse x ^ (-k).toNat := by simp [ringZPow_def, not_le.mpr hk]

@[simp]
theorem ringZPow_zero {R : Type*} [CommRing R] (x : R) : ringZPow x 0 = 1 := by
  simp [ringZPow_of_nonneg]

@[simp]
theorem ringZPow_natCast {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    ringZPow x (m : ℤ) = x ^ m := by simp [ringZPow_of_nonneg]

@[simp]
theorem ringZPow_one {R : Type*} [CommRing R] (x : R) : ringZPow x 1 = x := by
  simp [ringZPow_of_nonneg]

@[simp]
theorem ringZPow_two {R : Type*} [CommRing R] (x : R) : ringZPow x 2 = x ^ 2 :=
  ringZPow_natCast x 2

@[simp]
theorem ringZPow_eq_zpow {K : Type*} [Field K] (x : K) (k : ℤ) :
    ringZPow x k = x ^ k := by
  rw [ringZPow_def]; split_ifs with hk
  · rw [← zpow_natCast, Int.toNat_of_nonneg hk]
  · rw [Ring.inverse_eq_inv, inv_pow, ← zpow_neg_coe_of_pos _ (by omega)]; congr 1; omega

/-- Agreement of `ringZPow` on a unit `u : Rˣ` with `Units` integer powers. -/
theorem ringZPow_eq_units_zpow {R : Type*} [CommRing R] (u : Rˣ) (k : ℤ) :
    ringZPow (u : R) k = ((u ^ k : Rˣ) : R) := by
  rw [ringZPow_def]; split_ifs with hk
  · rw [← Int.toNat_of_nonneg hk, zpow_natCast, Units.val_pow_eq_pow_val, Int.toNat_natCast]
  · set m : ℕ := (-k).toNat
    rw [Ring.inverse_unit u, show k = -(m : ℤ) by omega, zpow_neg, zpow_natCast,
      ← Units.val_pow_eq_pow_val, inv_pow]

/-- Multiplicative exponent law `ringZPow x (a + b) = ringZPow x a * ringZPow x b` for units. -/
theorem ringZPow_add {R : Type*} [CommRing R] {x : R} (hx : IsUnit x) (a b : ℤ) :
    ringZPow x (a + b) = ringZPow x a * ringZPow x b := by
  obtain ⟨u, rfl⟩ := hx; simp only [ringZPow_eq_units_zpow, zpow_add, Units.val_mul]

/-- Distributivity of `ringZPow` over multiplication of units. -/
theorem ringZPow_mul_base {R : Type*} [CommRing R] {x y : R}
    (hx : IsUnit x) (hy : IsUnit y) (k : ℤ) :
    ringZPow (x * y) k = ringZPow x k * ringZPow y k := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  rw [← Units.val_mul, ringZPow_eq_units_zpow, mul_zpow, Units.val_mul,
    ← ringZPow_eq_units_zpow, ← ringZPow_eq_units_zpow]

/-- Remainder and Euclidean quotient by `2` for even integers `2 * m`. -/
theorem ediv_emod_two_even (m : ℤ) :
    (2 * m) % 2 = 0 ∧ (2 * m) / 2 = m :=
  ⟨Int.mul_emod_right 2 m, Int.mul_ediv_cancel_left m (by norm_num)⟩

/-- Remainder and Euclidean quotient by `2` for odd integers `2 * m + 1`. -/
theorem ediv_emod_two_odd (m : ℤ) :
    (2 * m + 1) % 2 = 1 ∧ (2 * m + 1) / 2 = m := by
  rw [add_comm]
  exact ⟨by simp [Int.add_mul_emod_self_left],
    by simpa using Int.add_mul_ediv_left 1 m (by norm_num : (2 : ℤ) ≠ 0)⟩

/-- Core algebraic Somos-5 verification over any `ℂ`-algebra `R` for a function `σ : R → R`
satisfying Riemann's three-term addition relation. Used for both `ℂ` (Theorem 3.1) and
`DualNumber ℂ` (Proposition 3.2). -/
theorem isSomos5_of_riemann_addition {R : Type*} [CommRing R] [Algebra ℂ R]
    (σ : R → R)
    (hriem : ∀ u v w z : R,
      σ (u + v) * σ (u - v) * σ (w + z) * σ (w - z) -
        σ (u + w) * σ (u - w) * σ (v + z) * σ (v - z) +
        σ (u + z) * σ (u - z) * σ (v + w) * σ (v - w) = 0)
    (Aplus Aminus Bminus κ z₀ : R)
    (hB : IsUnit Bminus) (hσκ : IsUnit (σ κ)) (hσ2κ : IsUnit (σ (2 * κ))) :
    let μ : R := -Ring.inverse (σ κ ^ 4)
    let Bplus : R := σ κ ^ 4 * Bminus
    let α : R := σ (3 * κ) * Ring.inverse (σ κ ^ 9)
    let β : R := -σ (4 * κ) * Ring.inverse (σ (2 * κ) * σ κ ^ 12)
    let X : ℤ → R := fun n ↦
      (if n % 2 = 0 then Aplus else Aminus) *
        ringZPow (if n % 2 = 0 then Bplus else Bminus) (n / 2) *
        ringZPow μ ((n / 2) ^ 2) * σ ((n : R) * κ + z₀)
    IsSomos5 α β X := by
  intro μ Bplus α β X
  rw [isSomos5_iff]
  intro n
  have hs4 : IsUnit (σ κ ^ 4) := hσκ.pow 4
  have hμ : IsUnit μ := (hs4.ringInverse).neg
  have hμ_inv : σ κ ^ 4 * μ = -1 := by
    dsimp [μ]
    rw [mul_neg, Ring.mul_inverse_cancel _ hs4]
  have hμ_neg2 : ringZPow μ (-2) = σ κ ^ 8 := by
    apply (hμ.pow 2).mul_right_cancel
    have h1 : ringZPow μ (-2) * μ ^ 2 = 1 := by
      rw [← ringZPow_two μ, ← ringZPow_add hμ (-2) 2]
      simp
    have h2 : σ κ ^ 8 * μ ^ 2 = 1 := by
      calc σ κ ^ 8 * μ ^ 2 = (σ κ ^ 4 * μ) ^ 2 := by ring
        _ = 1 := by rw [hμ_inv]; ring
    exact h1.trans h2.symm
  have hμ_neg4 : ringZPow μ (-4) = σ κ ^ 16 := by
    have h4 : (-4 : ℤ) = -2 + -2 := by norm_num
    rw [h4, ringZPow_add hμ, hμ_neg2]
    ring
  set half : R := algebraMap ℂ R (1 / 2 : ℂ)
  have htwo_half : (2 : R) * half = 1 := by
    have h2 : (2 : R) = algebraMap ℂ R 2 := (map_ofNat (algebraMap ℂ R) 2).symm
    rw [h2, ← map_mul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, map_one]
  set u := z₀ + ((n : R) + 5 * half) * κ
  set v := 5 * half * κ
  set w := 3 * half * κ
  set z := half * κ
  have huv_p : u + v = ((n + 5 : ℤ) : R) * κ + z₀ := by
    push_cast; dsimp [u, v]; linear_combination (5 * κ) * htwo_half
  have huv_m : u - v = (n : R) * κ + z₀ := by dsimp [u, v]; ring
  have hwz_p : w + z = 2 * κ := by dsimp [w, z]; linear_combination (2 * κ) * htwo_half
  have hwz_m : w - z = κ := by dsimp [w, z]; linear_combination κ * htwo_half
  have huw_p : u + w = ((n + 4 : ℤ) : R) * κ + z₀ := by
    push_cast; dsimp [u, w]; linear_combination (4 * κ) * htwo_half
  have huw_m : u - w = ((n + 1 : ℤ) : R) * κ + z₀ := by
    push_cast; dsimp [u, w]; linear_combination κ * htwo_half
  have hvz_p : v + z = 3 * κ := by dsimp [v, z]; linear_combination (3 * κ) * htwo_half
  have hvz_m : v - z = 2 * κ := by dsimp [v, z]; linear_combination (2 * κ) * htwo_half
  have huz_p : u + z = ((n + 3 : ℤ) : R) * κ + z₀ := by
    push_cast; dsimp [u, z]; linear_combination (3 * κ) * htwo_half
  have huz_m : u - z = ((n + 2 : ℤ) : R) * κ + z₀ := by
    push_cast; dsimp [u, z]; linear_combination (2 * κ) * htwo_half
  have hvw_p : v + w = 4 * κ := by dsimp [v, w]; linear_combination (4 * κ) * htwo_half
  have hvw_m : v - w = κ := by dsimp [v, w]; linear_combination κ * htwo_half
  have hr := hriem u v w z
  rw [huv_p, huv_m, hwz_p, hwz_m, huw_p, huw_m, hvz_p, hvz_m, huz_p, huz_m, hvw_p, hvw_m] at hr
  have hs9 : σ κ ^ 9 * Ring.inverse (σ κ ^ 9) = 1 := Ring.mul_inverse_cancel _ (hσκ.pow 9)
  have hs12 : (σ (2 * κ) * σ κ ^ 12) * Ring.inverse (σ (2 * κ) * σ κ ^ 12) = 1 :=
    Ring.mul_inverse_cancel _ (hσ2κ.mul (hσκ.pow 12))
  set T : ℤ → R := fun k ↦ (if k % 2 = 0 then Aplus else Aminus) *
    ringZPow (if k % 2 = 0 then Bplus else Bminus) (k / 2) * ringZPow μ ((k / 2) ^ 2)
  have hpref : ∃ P₀ : R, T n * T (n + 5) = P₀ ∧
      T (n + 1) * T (n + 4) = P₀ * σ κ ^ 8 ∧ T (n + 2) * T (n + 3) = P₀ * σ κ ^ 12 := by
    dsimp only [T]
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by ring]
      obtain ⟨e0, d0⟩ := ediv_emod_two_even m
      obtain ⟨e1, d1⟩ := ediv_emod_two_odd m
      obtain ⟨e2, d2⟩ := ediv_emod_two_even (m + 1)
      obtain ⟨e3, d3⟩ := ediv_emod_two_odd (m + 1)
      obtain ⟨e4, d4⟩ := ediv_emod_two_even (m + 2)
      obtain ⟨e5, d5⟩ := ediv_emod_two_odd (m + 2)
      rw [show 2 * m + 2 = 2 * (m + 1) by ring, show 2 * m + 3 = 2 * (m + 1) + 1 by ring,
        show 2 * m + 4 = 2 * (m + 2) by ring, show 2 * m + 5 = 2 * (m + 2) + 1 by ring,
        e0, d0, e1, d1, e2, d2, e3, d3, e4, d4, e5, d5]
      simp only [↓reduceIte, one_ne_zero]
      refine ⟨Aplus * Aminus * (ringZPow (σ κ ^ 4) m * ringZPow Bminus (2 * m + 2)) *
        (ringZPow μ (m ^ 2) * ringZPow μ ((m + 2) ^ 2)), ?_, ?_, ?_⟩
      · rw [ringZPow_mul_base hs4 hB m, show 2 * m + 2 = m + (m + 2) by ring,
          ringZPow_add hB m (m + 2)]
        ring
      · rw [ringZPow_mul_base hs4 hB (m + 2), ringZPow_add hs4 m 2, ringZPow_two,
          show 2 * m + 2 = m + (m + 2) by ring, ringZPow_add hB m (m + 2)]
        ring
      · have hμ_split : ringZPow μ ((m + 1) ^ 2) * ringZPow μ ((m + 1) ^ 2) =
            ringZPow μ (m ^ 2) * ringZPow μ ((m + 2) ^ 2) * σ κ ^ 8 := by
          rw [← ringZPow_add hμ, ← ringZPow_add hμ, ← hμ_neg2, ← ringZPow_add hμ]
          congr 1; ring
        rw [ringZPow_mul_base hs4 hB (m + 1), ringZPow_add hs4 m 1, ringZPow_one,
          show 2 * m + 2 = (m + 1) + (m + 1) by ring, ringZPow_add hB (m + 1) (m + 1)]
        linear_combination Aplus * Aminus * ringZPow (σ κ ^ 4) m * σ κ ^ 4 *
          (ringZPow Bminus (m + 1) * ringZPow Bminus (m + 1)) * hμ_split
    · obtain ⟨e0, d0⟩ := ediv_emod_two_odd m
      obtain ⟨e1, d1⟩ := ediv_emod_two_even (m + 1)
      obtain ⟨e2, d2⟩ := ediv_emod_two_odd (m + 1)
      obtain ⟨e3, d3⟩ := ediv_emod_two_even (m + 2)
      obtain ⟨e4, d4⟩ := ediv_emod_two_odd (m + 2)
      obtain ⟨e5, d5⟩ := ediv_emod_two_even (m + 3)
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
        show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring,
        show 2 * m + 1 + 3 = 2 * (m + 2) by ring,
        show 2 * m + 1 + 4 = 2 * (m + 2) + 1 by ring,
        show 2 * m + 1 + 5 = 2 * (m + 3) by ring,
        e0, d0, e1, d1, e2, d2, e3, d3, e4, d4, e5, d5]
      simp only [↓reduceIte, one_ne_zero]
      set Q : R := Aplus * Aminus * (ringZPow (σ κ ^ 4) (m + 1) * ringZPow Bminus (2 * m + 3)) *
        (ringZPow μ (m ^ 2) * ringZPow μ ((m + 3) ^ 2))
      have hμ_split : ringZPow μ ((m + 1) ^ 2) * ringZPow μ ((m + 2) ^ 2) =
          ringZPow μ (m ^ 2) * ringZPow μ ((m + 3) ^ 2) * σ κ ^ 16 := by
        rw [← ringZPow_add hμ, ← ringZPow_add hμ, ← hμ_neg4, ← ringZPow_add hμ]
        congr 1; ring
      refine ⟨Q * σ κ ^ 8, ?_, ?_, ?_⟩
      · dsimp [Q]
        rw [ringZPow_mul_base hs4 hB (m + 3), show m + 3 = (m + 1) + 2 by ring,
          ringZPow_add hs4 (m + 1) 2, ringZPow_two,
          show 2 * m + 3 = m + (m + 1 + 2) by ring, ringZPow_add hB m (m + 1 + 2)]
        ring
      · dsimp [Q]
        rw [ringZPow_mul_base hs4 hB (m + 1), show 2 * m + 3 = (m + 1) + (m + 2) by ring,
          ringZPow_add hB (m + 1) (m + 2)]
        linear_combination Aplus * Aminus * ringZPow (σ κ ^ 4) (m + 1) *
          (ringZPow Bminus (m + 1) * ringZPow Bminus (m + 2)) * hμ_split
      · dsimp [Q]
        have hb2 : ringZPow (σ κ ^ 4 * Bminus) (m + 2) =
            ringZPow (σ κ ^ 4) (m + 1) * σ κ ^ 4 * ringZPow Bminus (m + 2) := by
          rw [ringZPow_mul_base hs4 hB (m + 2), show m + 2 = (m + 1) + 1 by ring,
            ringZPow_add hs4 (m + 1) 1, ringZPow_one]
        rw [hb2, show 2 * m + 3 = (m + 1) + (m + 2) by ring, ringZPow_add hB (m + 1) (m + 2)]
        linear_combination Aplus * Aminus * ringZPow (σ κ ^ 4) (m + 1) * σ κ ^ 4 *
          (ringZPow Bminus (m + 1) * ringZPow Bminus (m + 2)) * hμ_split
  obtain ⟨P₀, hP₀, hP₁, hP₂⟩ := hpref
  apply (hσ2κ.mul hσκ).mul_right_cancel
  have hX : ∀ k : ℤ, X k = T k * σ ((k : R) * κ + z₀) := fun _ ↦ rfl
  rw [hX n, hX (n + 5), hX (n + 1), hX (n + 4), hX (n + 2), hX (n + 3)]
  dsimp only [α, β]
  linear_combination
    (σ ((n + 5 : ℤ) * κ + z₀) * σ ((n : ℤ) * κ + z₀) * σ (2 * κ) * σ κ) * hP₀ -
    (σ ((n + 4 : ℤ) * κ + z₀) * σ ((n + 1 : ℤ) * κ + z₀) * σ (3 * κ) * σ (2 * κ)) *
      (σ κ * Ring.inverse (σ κ ^ 9) * hP₁ + P₀ * hs9) +
    (σ ((n + 3 : ℤ) * κ + z₀) * σ ((n + 2 : ℤ) * κ + z₀) * σ (4 * κ) * σ κ) *
      (σ (2 * κ) * Ring.inverse (σ (2 * κ) * σ κ ^ 12) * hP₂ + P₀ * hs12) +
    P₀ * hr

/-! ### 2. Complex Weierstrass sigma Somos-5 solution and parameter identities -/

/-- The parameter `\mu = -\sigma_L(\kappa)^{-4}` in the analytic Somos-5 formula. -/
def sigmaMu (L : PeriodPair) (κ : ℂ) : ℂ :=
  -(L.weierstrassSigma κ ^ 4)⁻¹

theorem sigmaMu_def (L : PeriodPair) (κ : ℂ) :
    sigmaMu L κ = -(L.weierstrassSigma κ ^ 4)⁻¹ := by rfl

@[simp, grind =]
theorem sigmaMu_apply (L : PeriodPair) (κ : ℂ) :
    sigmaMu L κ = -(L.weierstrassSigma κ ^ 4)⁻¹ := by rfl

theorem sigmaMu_eq_zpow (L : PeriodPair) (κ : ℂ) :
    sigmaMu L κ = -L.weierstrassSigma κ ^ (-4 : ℤ) := by
  rw [sigmaMu_apply, zpow_neg, zpow_ofNat]

/-- The explicit Weierstrass sigma sequence
`x_n = A_± B_±^{\lfloor n / 2 \rfloor} \mu^{\lfloor n / 2 \rfloor^2} \sigma_L(n \kappa + z_0)`
with `B_+ = \sigma_L(\kappa)^4 B_-`. -/
def analyticSomos5Seq (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ) (n : ℤ) : ℂ :=
  let μ : ℂ := -(L.weierstrassSigma κ ^ 4)⁻¹
  let Bplus : ℂ := L.weierstrassSigma κ ^ 4 * Bminus
  let A : ℂ := if n % 2 = 0 then Aplus else Aminus
  let B : ℂ := if n % 2 = 0 then Bplus else Bminus
  A * B ^ (n / 2) * μ ^ ((n / 2) ^ 2) * L.weierstrassSigma ((n : ℂ) * κ + z₀)

theorem analyticSomos5Seq_def (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ) (n : ℤ) :
    analyticSomos5Seq L Aplus Aminus Bminus κ z₀ n =
      (if n % 2 = 0 then Aplus else Aminus) *
        (if n % 2 = 0 then L.weierstrassSigma κ ^ 4 * Bminus else Bminus) ^ (n / 2) *
        (-(L.weierstrassSigma κ ^ 4)⁻¹) ^ ((n / 2) ^ 2) *
        L.weierstrassSigma ((n : ℂ) * κ + z₀) := by rfl

@[simp, grind =]
theorem analyticSomos5Seq_apply (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ) (n : ℤ) :
    analyticSomos5Seq L Aplus Aminus Bminus κ z₀ n =
      (if n % 2 = 0 then Aplus else Aminus) *
        (if n % 2 = 0 then L.weierstrassSigma κ ^ 4 * Bminus else Bminus) ^ (n / 2) *
        (-(L.weierstrassSigma κ ^ 4)⁻¹) ^ ((n / 2) ^ 2) *
        L.weierstrassSigma ((n : ℂ) * κ + z₀) := by rfl

/-- The Somos-5 parameter `\alpha = \sigma_L(3\kappa) / \sigma_L(\kappa)^9` (`S5shadows.tex:433`).
-/
def sigmaAlpha (L : PeriodPair) (κ : ℂ) : ℂ :=
  L.weierstrassSigma (3 * κ) / L.weierstrassSigma κ ^ 9

theorem sigmaAlpha_def (L : PeriodPair) (κ : ℂ) :
    sigmaAlpha L κ = L.weierstrassSigma (3 * κ) / L.weierstrassSigma κ ^ 9 := by rfl

@[simp, grind =]
theorem sigmaAlpha_apply (L : PeriodPair) (κ : ℂ) :
    sigmaAlpha L κ = L.weierstrassSigma (3 * κ) / L.weierstrassSigma κ ^ 9 := by rfl

/-- The Somos-5 parameter `\beta = -\sigma_L(4\kappa) / (\sigma_L(2\kappa) \sigma_L(\kappa)^{12})`
(`S5shadows.tex:433`). -/
def sigmaBeta (L : PeriodPair) (κ : ℂ) : ℂ :=
  -L.weierstrassSigma (4 * κ) / (L.weierstrassSigma (2 * κ) * L.weierstrassSigma κ ^ 12)

theorem sigmaBeta_def (L : PeriodPair) (κ : ℂ) :
    sigmaBeta L κ =
      -L.weierstrassSigma (4 * κ) / (L.weierstrassSigma (2 * κ) * L.weierstrassSigma κ ^ 12) := by
  rfl

@[simp, grind =]
theorem sigmaBeta_apply (L : PeriodPair) (κ : ℂ) :
    sigmaBeta L κ =
      -L.weierstrassSigma (4 * κ) / (L.weierstrassSigma (2 * κ) * L.weierstrassSigma κ ^ 12) := by
  rfl

/-- If `2 * κ ∉ L.lattice`, then `κ ∉ L.lattice`. -/
theorem notMem_lattice_of_two_mul_notMem {L : PeriodPair} {κ : ℂ}
    (h2κ : 2 * κ ∉ L.lattice) : κ ∉ L.lattice := fun hκ ↦
  h2κ (by rw [two_mul]; exact L.lattice.add_mem hκ hκ)

/-- **Forward direction of Theorem 3.1**: when `2 * κ ∉ L.lattice`
and `Bminus ≠ 0`, `analyticSomos5Seq L Aplus Aminus Bminus κ z₀` satisfies the Somos-5 recurrence
with coefficients `sigmaAlpha L κ` and `sigmaBeta L κ` for all `Aplus Aminus z₀ : ℂ`. -/
theorem isSomos5_analyticSomos5Seq (L : PeriodPair) {Aplus Aminus Bminus κ z₀ : ℂ}
    (hB : Bminus ≠ 0) (h2κ : 2 * κ ∉ L.lattice) :
    IsSomos5 (sigmaAlpha L κ) (sigmaBeta L κ)
      (analyticSomos5Seq L Aplus Aminus Bminus κ z₀) := by
  have hκ : κ ∉ L.lattice := notMem_lattice_of_two_mul_notMem h2κ
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff κ).mp hκ
  have hσ2κ : L.weierstrassSigma (2 * κ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2κ
  have hgen := isSomos5_of_riemann_addition L.weierstrassSigma L.weierstrassSigma_riemann_addition
    Aplus Aminus Bminus κ z₀ hB.isUnit hσκ.isUnit hσ2κ.isUnit
  rw [isSomos5_iff]; intro n
  have hn := isSomos5_iff.mp hgen n
  simp only [Ring.inverse_eq_inv, ← div_eq_mul_inv, ringZPow_eq_zpow] at hn
  simpa only [sigmaAlpha_apply, sigmaBeta_apply, analyticSomos5Seq_apply] using hn

/-- Quotient identity `\tilde{\mu} / \sigma_L(2\kappa) = \mu = -\sigma_L(\kappa)^{-4}`. -/
theorem sigmaMu_eq_derivWeierstrassP_div (L : PeriodPair) {κ : ℂ} (h2κ : 2 * κ ∉ L.lattice) :
    ℘'[L] κ / L.weierstrassSigma (2 * κ) = sigmaMu L κ := by
  have hκ : κ ∉ L.lattice := notMem_lattice_of_two_mul_notMem h2κ
  have hσ2κ : L.weierstrassSigma (2 * κ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2κ
  rw [L.derivWeierstrassP_eq_neg_weierstrassSigma_two_mul hκ, sigmaMu_apply]; field_simp [hσ2κ]

/-- Repaired first parameter equation `g_2 = 12 \tilde{\lambda}^2 - 2 J`. -/
theorem weierstrassG2_eq_of_invariant (L : PeriodPair) (κ : ℂ) :
    L.g₂ = 12 * (℘[L] κ) ^ 2 - 2 * (6 * (℘[L] κ) ^ 2 - L.g₂ / 2) := by ring

/-- Second parameter equation `g_3 = 4 \tilde{\lambda}^3 - g_2 \tilde{\lambda} - \tilde{\mu}^2`. -/
theorem weierstrassG3_eq_weierstrassP (L : PeriodPair) {κ : ℂ} (hκ : κ ∉ L.lattice) :
    L.g₃ = 4 * (℘[L] κ) ^ 3 - L.g₂ * (℘[L] κ) - (℘'[L] κ) ^ 2 := by
  have heq := L.equation_weierstrassP hκ
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  simp only [L.weierstrassCurve_a₁, L.weierstrassCurve_a₂, L.weierstrassCurve_a₃,
    L.weierstrassCurve_a₄, L.weierstrassCurve_a₆] at heq
  linear_combination 4 * heq

/-- Duplication formulas for `℘[L] (2 * κ)` and `℘'[L] (2 * κ)` in terms of `℘[L] κ`, `℘'[L] κ`,
and `J = 6 * (℘[L] κ) ^ 2 - L.g₂ / 2`. -/
theorem weierstrassP_two_mul_and_deriv (L : PeriodPair) {κ : ℂ}
    (h2κ : 2 * κ ∉ L.lattice) :
    let tla := ℘[L] κ
    let tmu := ℘'[L] κ
    let J := 6 * tla ^ 2 - L.g₂ / 2
    tmu ≠ 0 ∧
      ℘[L] (2 * κ) = J ^ 2 / (4 * tmu ^ 2) - 2 * tla ∧
      ℘'[L] (2 * κ) = -(J / tmu) * (℘[L] (2 * κ) - tla) - tmu := by
  intro tla tmu J
  have hκ : κ ∉ L.lattice := notMem_lattice_of_two_mul_notMem h2κ
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff κ).mp hκ
  have hσ2κ : L.weierstrassSigma (2 * κ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2κ
  have htmu : tmu ≠ 0 := by
    dsimp [tmu]; rw [L.derivWeierstrassP_eq_neg_weierstrassSigma_two_mul hκ]
    exact div_ne_zero (neg_ne_zero.mpr hσ2κ) (pow_ne_zero 4 hσκ)
  have hy_ne : tmu / 2 ≠ L.weierstrassCurve.toAffine.negY tla (tmu / 2) := by
    simp only [WeierstrassCurve.Affine.negY, L.weierstrassCurve_a₁, L.weierstrassCurve_a₃]
    exact fun h ↦ htmu (by linear_combination h)
  have hpt := L.weierstrassPoint_add κ κ
  rw [← two_mul, L.weierstrassPoint_of_notMem h2κ, L.weierstrassPoint_of_notMem hκ] at hpt
  change WeierstrassCurve.Affine.Point.some _ _ (L.nonsingular_weierstrassP h2κ) =
    WeierstrassCurve.Affine.Point.some tla (tmu / 2) (L.nonsingular_weierstrassP hκ) +
      WeierstrassCurve.Affine.Point.some tla (tmu / 2) (L.nonsingular_weierstrassP hκ) at hpt
  rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hy_ne,
    WeierstrassCurve.Affine.Point.some.injEq,
    WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne] at hpt
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
    L.weierstrassCurve_a₁, L.weierstrassCurve_a₂, L.weierstrassCurve_a₃,
    L.weierstrassCurve_a₄] at hpt
  obtain ⟨hx, hy⟩ := hpt
  refine ⟨htmu, by rw [hx]; dsimp [J]; field_simp [htmu]; ring, ?_⟩
  rw [show ℘'[L] (2 * κ) = 2 * (℘'[L] (2 * κ) / 2) by ring, hy, ← hx]
  dsimp [J]; field_simp [htmu]; ring

/-- Expression of `sigmaAlpha L κ` in terms of `tla = ℘[L] κ`, `tmu = ℘'[L] κ`, and
`J = 6 * tla ^ 2 - L.g₂ / 2`. -/
theorem sigmaAlpha_eq_weierstrassP (L : PeriodPair) {κ : ℂ} (h2κ : 2 * κ ∉ L.lattice) :
    let tla := ℘[L] κ
    let tmu := ℘'[L] κ
    let J := 6 * tla ^ 2 - L.g₂ / 2
    sigmaAlpha L κ = 3 * tla * tmu ^ 2 - J ^ 2 / 4 := by
  intro tla tmu J
  have hκ : κ ∉ L.lattice := notMem_lattice_of_two_mul_notMem h2κ
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff κ).mp hκ
  obtain ⟨htmu, hp2, _⟩ := weierstrassP_two_mul_and_deriv L h2κ
  have hsub := L.weierstrassP_sub_eq_weierstrassSigma h2κ hκ
  rw [show 2 * κ + κ = 3 * κ by ring, show 2 * κ - κ = κ by ring] at hsub
  have htmu_eq : L.weierstrassSigma (2 * κ) = -℘'[L] κ * L.weierstrassSigma κ ^ 4 := by
    have hd := L.derivWeierstrassP_eq_neg_weierstrassSigma_two_mul hκ
    field_simp [hσκ] at hd; linear_combination hd
  have hsub' : ℘[L] (2 * κ) - ℘[L] κ = -sigmaAlpha L κ / (℘'[L] κ) ^ 2 := by
    rw [hsub, htmu_eq, sigmaAlpha_apply]; field_simp [hσκ, htmu]
  rw [hp2] at hsub'
  dsimp only [tla, tmu, J] at htmu hsub' ⊢
  field_simp [htmu] at hsub' ⊢; linear_combination hsub'

/-- Rearranged form `\tilde{\lambda} = (J^2 / 4 + \alpha) / (3 \tilde{\mu}^2)`. -/
theorem weierstrassP_eq_of_sigmaAlpha (L : PeriodPair) {κ : ℂ} (h2κ : 2 * κ ∉ L.lattice) :
    let tla := ℘[L] κ
    let tmu := ℘'[L] κ
    let J := 6 * tla ^ 2 - L.g₂ / 2
    tla = (J ^ 2 / 4 + sigmaAlpha L κ) / (3 * tmu ^ 2) := by
  intro tla tmu J
  obtain ⟨htmu, _, _⟩ := weierstrassP_two_mul_and_deriv L h2κ
  have hα := sigmaAlpha_eq_weierstrassP L h2κ
  dsimp only [tla, tmu, J] at htmu hα ⊢
  rw [hα]; field_simp [htmu]; ring

/-- Parameter identity `\beta + \alpha J = \tilde{\mu}^4`. -/
theorem sigmaBeta_add_sigmaAlpha_mul_eq_pow_four (L : PeriodPair) {κ : ℂ}
    (h2κ : 2 * κ ∉ L.lattice) :
    let tla := ℘[L] κ
    let tmu := ℘'[L] κ
    let J := 6 * tla ^ 2 - L.g₂ / 2
    sigmaBeta L κ + sigmaAlpha L κ * J = tmu ^ 4 := by
  intro tla tmu J
  have hκ : κ ∉ L.lattice := notMem_lattice_of_two_mul_notMem h2κ
  have hσκ : L.weierstrassSigma κ ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff κ).mp hκ
  have hσ2κ : L.weierstrassSigma (2 * κ) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp h2κ
  obtain ⟨htmu, _, hdp2⟩ := weierstrassP_two_mul_and_deriv L h2κ
  have htmu_eq : L.weierstrassSigma (2 * κ) = -℘'[L] κ * L.weierstrassSigma κ ^ 4 := by
    have hd := L.derivWeierstrassP_eq_neg_weierstrassSigma_two_mul hκ
    field_simp [hσκ] at hd
    linear_combination hd
  have hsub := L.weierstrassP_sub_eq_weierstrassSigma h2κ hκ
  rw [show 2 * κ + κ = 3 * κ by ring, show 2 * κ - κ = κ by ring] at hsub
  have hsub' : ℘[L] (2 * κ) - ℘[L] κ = -sigmaAlpha L κ / (℘'[L] κ) ^ 2 := by
    rw [hsub, htmu_eq, sigmaAlpha_apply]
    field_simp [hσκ, htmu]
  have hd2 := L.derivWeierstrassP_eq_neg_weierstrassSigma_two_mul h2κ
  rw [show 2 * (2 * κ) = 4 * κ by ring] at hd2
  have hd2_beta : ℘'[L] (2 * κ) = -sigmaBeta L κ / (℘'[L] κ) ^ 3 := by
    rw [hd2, sigmaBeta_apply]
    have hpow4 : L.weierstrassSigma (2 * κ) ^ 4 =
        -(℘'[L] κ) ^ 3 * (L.weierstrassSigma (2 * κ) * L.weierstrassSigma κ ^ 12) := by
      calc L.weierstrassSigma (2 * κ) ^ 4
          = L.weierstrassSigma (2 * κ) * L.weierstrassSigma (2 * κ) ^ 3 := by ring
        _ = L.weierstrassSigma (2 * κ) * (-℘'[L] κ * L.weierstrassSigma κ ^ 4) ^ 3 := by
            rw [htmu_eq]
        _ = _ := by ring
    rw [hpow4]
    field_simp [htmu, hσ2κ, hσκ]
  dsimp only [tla, tmu, J] at htmu hdp2 ⊢
  rw [hd2_beta, hsub'] at hdp2
  field_simp [htmu] at hdp2
  linear_combination -hdp2 / 2

end Papers.arxiv_2409_00406

end
