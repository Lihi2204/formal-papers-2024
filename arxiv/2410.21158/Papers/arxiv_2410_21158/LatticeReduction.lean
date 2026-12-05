module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jinwoo Choi and Dohyeong Kim, "On a weak form of Ennola's conjecture about certain cubic number
fields", arXiv:2410.21158 (published in Research in Number Theory, 2025, DOI:
10.1007/s40993-025-00627-9), https://arxiv.org/abs/2410.21158. Original paper copyright (c)
2024-2025 Jinwoo Choi and Dohyeong Kim, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Gauss Reduction for the Eisenstein Form on Index-`p` Sublattices

This module formalizes, under standard Lean axioms, the elementary lattice-reduction machinery for
the Eisenstein binary quadratic form $Q(a, b) = a^2 + ab + b^2$ on index-$p$ sublattices of
$\mathbb{Z}^2$ used in proving the weak form of Ennola's conjecture for prime $p \geq 3$:
positivity and odd-parity properties of $Q$, the Lagrange identity for the associated bilinear
form, Gauss reduction to a nonzero vector with $1 \leq Q(w) \leq p$, existence of a short
primitive vector in the congruence sublattice $\Lambda = \{(a, b) \in \mathbb{Z}^2 : p \mid
ab_0 - ba_0\}$ with $b \geq 0$, the modular proportionality characterization of $\Lambda$, the
lower bound $Q(a, b) \geq 5$ away from the six special lines, and the explicit finite bounding
box `Ennola.shortPairsFinset p`.

## Main declarations

* `Ennola.eisensteinNorm`, `Ennola.eisensteinNorm_def`, `Ennola.four_mul_eisensteinNorm`,
  `Ennola.eisensteinNorm_nonneg`, `Ennola.eisensteinNorm_eq_zero_iff`,
  `Ennola.eisensteinNorm_pos_of_ne_zero`, `Ennola.eisensteinNorm_neg`,
  `Ennola.eisensteinNorm_comm`, `Ennola.eisensteinNorm_mul`,
  `Ennola.eisensteinNorm_odd_of_coprime`: basic arithmetic and parity properties of
  $Q(a, b) = a^2 + ab + b^2$.
* `Ennola.eisensteinBilin`, `Ennola.eisensteinBilin_def`, `Ennola.eisensteinBilin_comm`,
  `Ennola.eisensteinNorm_sub_smul`, `Ennola.eisensteinBilin_sub_smul`,
  `Ennola.eisenstein_lagrange_identity`, `Ennola.gauss_reduce_eisenstein`: bilinear form,
  Lagrange identity, and Gauss reduction on determinant-$p$ sublattices of $\mathbb{Z}^2$.
* `Ennola.exists_short_primitive_sublattice`, `Ennola.exists_mul_add_of_sublattice`,
  `Ennola.eisensteinNorm_ge_five_of_not_special`, `Ennola.eisensteinNorm_ge_five_and_odd`,
  `Ennola.shortPairsFinset`, `Ennola.shortPairsFinset_def`, `Ennola.mem_shortPairsFinset_iff`,
  `Ennola.mem_shortPairsFinset_of_eisensteinNorm_le`: short primitive sublattice vectors,
  modular proportionality, non-special norm lower bound, and finite bounding box.

## Source correspondence

* `ennola_conjecture.tex`, `\section{Introduction}` (Theorem 1,
  lines 70--74) and `\section{Louboutin's conjectures}` (Proposition 1 / Conjecture 2, lines
  132--163): lattice reduction producing a short primitive pair $(a, b)$ with $b \geq 0$ and
  $1 \leq a^2 + ab + b^2 \leq p$ on the index-$p$ exponent sublattice associated to a putative
  $p$-th power unit relation, reducing Theorem 1 to finitely many pairs in
  `Ennola.shortPairsFinset p`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_21158

namespace Ennola

/-! ### 1. Eisenstein Binary Quadratic Form -/

/-- The Eisenstein binary quadratic form `a ^ 2 + a * b + b ^ 2` on `ℤ × ℤ`. -/
def eisensteinNorm (a b : ℤ) : ℤ :=
  a ^ 2 + a * b + b ^ 2

/-- Definitional unfolding of `Ennola.eisensteinNorm`. -/
theorem eisensteinNorm_def (a b : ℤ) :
    eisensteinNorm a b = a ^ 2 + a * b + b ^ 2 := by
  rw [eisensteinNorm]

/-- Completing the square: `4 * eisensteinNorm a b = (2 * a + b) ^ 2 + 3 * b ^ 2`. -/
theorem four_mul_eisensteinNorm (a b : ℤ) :
    4 * eisensteinNorm a b = (2 * a + b) ^ 2 + 3 * b ^ 2 := by
  rw [eisensteinNorm_def]
  ring

/-- `Ennola.eisensteinNorm` is nonnegative on all integer pairs. -/
theorem eisensteinNorm_nonneg (a b : ℤ) : 0 ≤ eisensteinNorm a b := by
  have h := four_mul_eisensteinNorm a b
  nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]

/-- `Ennola.eisensteinNorm a b = 0` if and only if `a = 0` and `b = 0`. -/
@[simp]
theorem eisensteinNorm_eq_zero_iff (a b : ℤ) :
    eisensteinNorm a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h4 := four_mul_eisensteinNorm a b
    rw [h, mul_zero] at h4
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    subst hb
    exact ⟨by nlinarith [sq_nonneg a], rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [eisensteinNorm_def]
    ring

/-- Every nonzero integer pair has `Ennola.eisensteinNorm` at least `1`. -/
theorem eisensteinNorm_pos_of_ne_zero {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ eisensteinNorm a b := by
  have h0 : 0 ≤ eisensteinNorm a b := eisensteinNorm_nonneg a b
  have hne : eisensteinNorm a b ≠ 0 := by
    intro heq
    obtain ⟨ha, hb⟩ := (eisensteinNorm_eq_zero_iff a b).mp heq
    rcases h with h1 | h2
    · exact h1 ha
    · exact h2 hb
  omega

/-- Negating both arguments preserves `Ennola.eisensteinNorm`. -/
@[simp]
theorem eisensteinNorm_neg (a b : ℤ) :
    eisensteinNorm (-a) (-b) = eisensteinNorm a b := by
  rw [eisensteinNorm_def, eisensteinNorm_def]
  ring

/-- `Ennola.eisensteinNorm` is symmetric in its two arguments. -/
theorem eisensteinNorm_comm (a b : ℤ) :
    eisensteinNorm a b = eisensteinNorm b a := by
  rw [eisensteinNorm_def, eisensteinNorm_def]
  ring

/-- Scaling both arguments by `c : ℤ` multiplies `Ennola.eisensteinNorm` by `c ^ 2`. -/
theorem eisensteinNorm_mul (c a b : ℤ) :
    eisensteinNorm (c * a) (c * b) = c ^ 2 * eisensteinNorm a b := by
  rw [eisensteinNorm_def, eisensteinNorm_def]
  ring

/-- Evaluating `Ennola.eisensteinNorm` with first argument `0` gives `b ^ 2`. -/
@[simp]
theorem eisensteinNorm_zero_left (b : ℤ) : eisensteinNorm 0 b = b ^ 2 := by
  rw [eisensteinNorm_def]
  ring

/-- Evaluating `Ennola.eisensteinNorm` with second argument `0` gives `a ^ 2`. -/
@[simp]
theorem eisensteinNorm_zero_right (a : ℤ) : eisensteinNorm a 0 = a ^ 2 := by
  rw [eisensteinNorm_def]
  ring

/-- If `a` and `b` are coprime integers, then `Ennola.eisensteinNorm a b` is odd. -/
theorem eisensteinNorm_odd_of_coprime {a b : ℤ} (h : Int.gcd a b = 1) :
    Odd (eisensteinNorm a b) := by
  rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
    rcases Int.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
  · exfalso
    have h2a : 2 ∣ a.natAbs := by omega
    have h2b : 2 ∣ b.natAbs := by omega
    have h2g : 2 ∣ Int.gcd a b := Nat.dvd_gcd h2a h2b
    rw [h] at h2g
    omega
  · refine ⟨2 * k ^ 2 + 2 * k * m + k + 2 * m ^ 2 + 2 * m, ?_⟩
    rw [eisensteinNorm_def, hk, hm]
    ring
  · refine ⟨2 * k ^ 2 + 2 * k + 2 * k * m + m + 2 * m ^ 2, ?_⟩
    rw [eisensteinNorm_def, hk, hm]
    ring
  · refine ⟨2 * k ^ 2 + 3 * k + 2 * k * m + 3 * m + 2 * m ^ 2 + 1, ?_⟩
    rw [eisensteinNorm_def, hk, hm]
    ring

/-! ### 2. Bilinear Form, Lagrange Identity, and Gauss Reduction -/

/-- The polarization `2 u₁ v₁ + u₁ v₂ + u₂ v₁ + 2 u₂ v₂` of `Ennola.eisensteinNorm`. -/
def eisensteinBilin (u v : ℤ × ℤ) : ℤ :=
  2 * u.1 * v.1 + u.1 * v.2 + u.2 * v.1 + 2 * u.2 * v.2

/-- Definitional unfolding of `Ennola.eisensteinBilin`. -/
theorem eisensteinBilin_def (u v : ℤ × ℤ) :
    eisensteinBilin u v = 2 * u.1 * v.1 + u.1 * v.2 + u.2 * v.1 + 2 * u.2 * v.2 := by
  rw [eisensteinBilin]

/-- `Ennola.eisensteinBilin` is symmetric. -/
theorem eisensteinBilin_comm (u v : ℤ × ℤ) :
    eisensteinBilin u v = eisensteinBilin v u := by
  rw [eisensteinBilin_def, eisensteinBilin_def]
  ring

/-- Expansion of `Ennola.eisensteinNorm` under a shear step `v ↦ v - q • u`. -/
theorem eisensteinNorm_sub_smul (u v : ℤ × ℤ) (q : ℤ) :
    eisensteinNorm (v.1 - q * u.1) (v.2 - q * u.2) =
      eisensteinNorm v.1 v.2 - q * eisensteinBilin u v + q ^ 2 * eisensteinNorm u.1 u.2 := by
  rw [eisensteinNorm_def, eisensteinNorm_def, eisensteinNorm_def, eisensteinBilin_def]
  ring

/-- Transformation of `Ennola.eisensteinBilin` under a shear step `v ↦ v - q • u`. -/
theorem eisensteinBilin_sub_smul (u v : ℤ × ℤ) (q : ℤ) :
    eisensteinBilin u (v.1 - q * u.1, v.2 - q * u.2) =
      eisensteinBilin u v - 2 * q * eisensteinNorm u.1 u.2 := by
  rw [eisensteinBilin_def, eisensteinBilin_def, eisensteinNorm_def]
  ring

/-- Lagrange identity relating `Ennola.eisensteinNorm`, `Ennola.eisensteinBilin`, and the
determinant of two vectors in `ℤ × ℤ`. -/
theorem eisenstein_lagrange_identity (u v : ℤ × ℤ) :
    4 * eisensteinNorm u.1 u.2 * eisensteinNorm v.1 v.2 - eisensteinBilin u v ^ 2 =
      3 * (u.1 * v.2 - u.2 * v.1) ^ 2 := by
  rw [eisensteinNorm_def, eisensteinNorm_def, eisensteinBilin_def]
  ring

/-- Integer rounding step for Gauss reduction: for `0 < Q`, there exists `q : ℤ` with
`|B - 2 * q * Q| ≤ Q`. -/
private theorem exists_round_mul_two (B : ℤ) {Q : ℤ} (hQ : 0 < Q) :
    ∃ q : ℤ, |B - 2 * q * Q| ≤ Q := by
  refine ⟨(B + Q) / (2 * Q), ?_⟩
  have hdiv := Int.emod_add_mul_ediv (B + Q) (2 * Q)
  have hmod_lo : 0 ≤ (B + Q) % (2 * Q) := Int.emod_nonneg (B + Q) (by omega)
  have hmod_hi : (B + Q) % (2 * Q) < 2 * Q := Int.emod_lt_of_pos (B + Q) (by omega)
  have hdiff : B - 2 * ((B + Q) / (2 * Q)) * Q = (B + Q) % (2 * Q) - Q := by linarith
  rw [hdiff]
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- Gauss reduction for `Ennola.eisensteinNorm`: given any predicate `P : ℤ × ℤ → Prop` closed
under shear steps `(u, v, q) ↦ v - q • u` and two vectors `u, v` satisfying `P` with
`|det(u, v)| = p` (`1 ≤ p`), there exist `w, w'` satisfying `P` with `|det(w, w')| = p` and
`1 ≤ eisensteinNorm w.1 w.2 ≤ p`. -/
theorem gauss_reduce_eisenstein {P : ℤ × ℤ → Prop}
    (hsub : ∀ u v : ℤ × ℤ, ∀ q : ℤ, P u → P v → P (v.1 - q * u.1, v.2 - q * u.2))
    {p : ℕ} (hp : 1 ≤ p) {u v : ℤ × ℤ} (hu : P u) (hv : P v)
    (hdet : |u.1 * v.2 - u.2 * v.1| = (p : ℤ)) :
    ∃ w w' : ℤ × ℤ, P w ∧ P w' ∧ |w.1 * w'.2 - w.2 * w'.1| = (p : ℤ) ∧
      1 ≤ eisensteinNorm w.1 w.2 ∧ eisensteinNorm w.1 w.2 ≤ (p : ℤ) := by
  suffices hmain : ∀ n : ℕ, ∀ u v : ℤ × ℤ, P u → P v →
      |u.1 * v.2 - u.2 * v.1| = (p : ℤ) →
      min (eisensteinNorm u.1 u.2).toNat (eisensteinNorm v.1 v.2).toNat = n →
      ∃ w w' : ℤ × ℤ, P w ∧ P w' ∧ |w.1 * w'.2 - w.2 * w'.1| = (p : ℤ) ∧
        1 ≤ eisensteinNorm w.1 w.2 ∧ eisensteinNorm w.1 w.2 ≤ (p : ℤ) from
    hmain _ u v hu hv hdet rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v hu hv hdet hmin
    have hord : ∃ x y : ℤ × ℤ, P x ∧ P y ∧ |x.1 * y.2 - x.2 * y.1| = (p : ℤ) ∧
        eisensteinNorm x.1 x.2 ≤ eisensteinNorm y.1 y.2 ∧
        (eisensteinNorm x.1 x.2).toNat = n := by
      have hQu0 : 0 ≤ eisensteinNorm u.1 u.2 := eisensteinNorm_nonneg u.1 u.2
      have hQv0 : 0 ≤ eisensteinNorm v.1 v.2 := eisensteinNorm_nonneg v.1 v.2
      rcases le_or_gt (eisensteinNorm u.1 u.2) (eisensteinNorm v.1 v.2) with hle | hlt
      · refine ⟨u, v, hu, hv, hdet, hle, ?_⟩
        have hnat : (eisensteinNorm u.1 u.2).toNat ≤ (eisensteinNorm v.1 v.2).toNat := by omega
        omega
      · refine ⟨v, u, hv, hu, ?_, hlt.le, ?_⟩
        · rw [show v.1 * u.2 - v.2 * u.1 = -(u.1 * v.2 - u.2 * v.1) by ring, abs_neg]
          exact hdet
        · have hnat : (eisensteinNorm v.1 v.2).toNat ≤ (eisensteinNorm u.1 u.2).toNat := by omega
          omega
    obtain ⟨x, y, hPx, hPy, hdetxy, _, hQx_nat⟩ := hord
    have hx_ne : x.1 ≠ 0 ∨ x.2 ≠ 0 := by
      by_contra hx0
      push Not at hx0
      rcases hx0 with ⟨hx1, hx2⟩
      rw [hx1, hx2] at hdetxy
      simp only [zero_mul, sub_self, abs_zero] at hdetxy
      omega
    have hQx_pos : 1 ≤ eisensteinNorm x.1 x.2 := eisensteinNorm_pos_of_ne_zero hx_ne
    obtain ⟨q, hq⟩ :=
      exists_round_mul_two (eisensteinBilin x y) (by omega : 0 < eisensteinNorm x.1 x.2)
    let y' : ℤ × ℤ := (y.1 - q * x.1, y.2 - q * x.2)
    have hPy' : P y' := hsub x y q hPx hPy
    have hdet' : |x.1 * y'.2 - x.2 * y'.1| = (p : ℤ) := by
      rw [show x.1 * y'.2 - x.2 * y'.1 = x.1 * y.2 - x.2 * y.1 by simp only [y']; ring]
      exact hdetxy
    have hB' : |eisensteinBilin x y'| ≤ eisensteinNorm x.1 x.2 := by
      simpa only [y', eisensteinBilin_sub_smul] using hq
    by_cases hlt : eisensteinNorm y'.1 y'.2 < eisensteinNorm x.1 x.2
    · have hQy'0 : 0 ≤ eisensteinNorm y'.1 y'.2 := eisensteinNorm_nonneg y'.1 y'.2
      have hm_lt : min (eisensteinNorm y'.1 y'.2).toNat (eisensteinNorm x.1 x.2).toNat < n := by
        omega
      refine ih _ hm_lt y' x hPy' hPx ?_ rfl
      rw [show y'.1 * x.2 - y'.2 * x.1 = -(x.1 * y'.2 - x.2 * y'.1) by ring, abs_neg]
      exact hdet'
    · have hge : eisensteinNorm x.1 x.2 ≤ eisensteinNorm y'.1 y'.2 := le_of_not_gt hlt
      have hlag := eisenstein_lagrange_identity x y'
      have hB_sq : eisensteinBilin x y' ^ 2 ≤ eisensteinNorm x.1 x.2 ^ 2 := by
        have hba := abs_le.mp hB'
        nlinarith
      have hdet_sq : (x.1 * y'.2 - x.2 * y'.1) ^ 2 = (p : ℤ) ^ 2 := by
        rcases abs_cases (x.1 * y'.2 - x.2 * y'.1) with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith
      have hQx_sq : eisensteinNorm x.1 x.2 ^ 2 ≤ (p : ℤ) ^ 2 := by
        nlinarith
      have hQx_le : eisensteinNorm x.1 x.2 ≤ (p : ℤ) := by
        nlinarith [Int.natCast_nonneg p]
      exact ⟨x, y', hPx, hPy', hdet', hQx_pos, hQx_le⟩

/-! ### 3. Index-`p` Sublattice Short Primitive Vectors and Bounding Box -/

/-- For a prime `p` not dividing `x : ℤ`, every integer `y` is congruent modulo `p` to some
integer multiple `c * x`. -/
private theorem exists_mul_sub_dvd_of_not_dvd {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) : ∃ c : ℤ, (p : ℤ) ∣ c * x - y := by
  have hndvd_nat : ¬ p ∣ x.natAbs := fun h ↦ hx (Int.natCast_dvd.mpr h)
  have hcop : Nat.Coprime p x.natAbs := hp.coprime_iff_not_dvd.mpr hndvd_nat
  have hgcd : Int.gcd (p : ℤ) x = 1 := by
    simpa [Int.gcd] using hcop
  have hbez := Int.gcd_eq_gcd_ab (p : ℤ) x
  rw [hgcd, Nat.cast_one] at hbez
  refine ⟨y * Int.gcdB (p : ℤ) x, -(y * Int.gcdA (p : ℤ) x), ?_⟩
  linear_combination -y * hbez

/-- Every congruence sublattice `Λ = {(a, b) : p ∣ a * b₀ - b * a₀}` (for prime `p` and
`(a₀, b₀) ≢ (0, 0) (mod p)`) contains a coprime vector `(a, b)` with `0 ≤ b` and
`1 ≤ eisensteinNorm a b ≤ p`. -/
theorem exists_short_primitive_sublattice {p : ℕ} (hp : p.Prime) {a₀ b₀ : ℤ}
    (hndvd : ¬ ((p : ℤ) ∣ a₀ ∧ (p : ℤ) ∣ b₀)) :
    ∃ a b : ℤ, (p : ℤ) ∣ a * b₀ - b * a₀ ∧ Int.gcd a b = 1 ∧ 0 ≤ b ∧
      1 ≤ eisensteinNorm a b ∧ eisensteinNorm a b ≤ (p : ℤ) := by
  let Λ : ℤ × ℤ → Prop := fun w ↦ (p : ℤ) ∣ w.1 * b₀ - w.2 * a₀
  have hsub : ∀ u v : ℤ × ℤ, ∀ q : ℤ, Λ u → Λ v → Λ (v.1 - q * u.1, v.2 - q * u.2) := by
    intro u v q hu hv
    change (p : ℤ) ∣ (v.1 - q * u.1) * b₀ - (v.2 - q * u.2) * a₀
    rw [show (v.1 - q * u.1) * b₀ - (v.2 - q * u.2) * a₀ =
        (v.1 * b₀ - v.2 * a₀) - q * (u.1 * b₀ - u.2 * a₀) by ring]
    exact dvd_sub hv (dvd_mul_of_dvd_right hu q)
  have hbasis : ∃ u v : ℤ × ℤ, Λ u ∧ Λ v ∧ |u.1 * v.2 - u.2 * v.1| = (p : ℤ) := by
    rcases not_and_or.mp hndvd with hpa | hpb
    · obtain ⟨c, hc⟩ := exists_mul_sub_dvd_of_not_dvd hp (y := b₀) hpa
      refine ⟨(1, c), (0, (p : ℤ)), ?_, ?_, ?_⟩
      · change (p : ℤ) ∣ 1 * b₀ - c * a₀
        rw [show 1 * b₀ - c * a₀ = -(c * a₀ - b₀) by ring]
        exact dvd_neg.mpr hc
      · change (p : ℤ) ∣ 0 * b₀ - (p : ℤ) * a₀
        rw [show 0 * b₀ - (p : ℤ) * a₀ = (p : ℤ) * (-a₀) by ring]
        exact dvd_mul_right (p : ℤ) (-a₀)
      · simp [abs_of_nonneg (Int.natCast_nonneg p)]
    · obtain ⟨c, hc⟩ := exists_mul_sub_dvd_of_not_dvd hp (y := a₀) hpb
      refine ⟨(c, 1), ((p : ℤ), 0), ?_, ?_, ?_⟩
      · change (p : ℤ) ∣ c * b₀ - 1 * a₀
        simpa only [one_mul] using hc
      · change (p : ℤ) ∣ (p : ℤ) * b₀ - 0 * a₀
        rw [show (p : ℤ) * b₀ - 0 * a₀ = (p : ℤ) * b₀ by ring]
        exact dvd_mul_right (p : ℤ) b₀
      · simp [abs_of_nonneg (Int.natCast_nonneg p)]
  obtain ⟨u, v, hu, hv, hdet⟩ := hbasis
  obtain ⟨w, w', hPw, _, hdetw, hQlo, hQhi⟩ :=
    gauss_reduce_eisenstein hsub hp.one_le hu hv hdet
  have hgcd : Int.gcd w.1 w.2 = 1 := by
    set g : ℕ := Int.gcd w.1 w.2
    have hg_det : (g : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 :=
      dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left (a := w.1) (b := w.2)) w'.2)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right (a := w.1) (b := w.2)) w'.1)
    have hnat_det : (w.1 * w'.2 - w.2 * w'.1).natAbs = p := by
      have hcast : ((w.1 * w'.2 - w.2 * w'.1).natAbs : ℤ) = (p : ℤ) := by
        rw [Int.natCast_natAbs, hdetw]
      exact Int.ofNat.inj hcast
    have hgp : g ∣ p := by
      rw [← hnat_det]
      exact Int.natCast_dvd.mp hg_det
    rcases hp.eq_one_or_self_of_dvd g hgp with h1 | hpeq
    · exact h1
    · exfalso
      have hp1 : (p : ℤ) ∣ w.1 := hpeq ▸ Int.gcd_dvd_left (a := w.1) (b := w.2)
      have hp2 : (p : ℤ) ∣ w.2 := hpeq ▸ Int.gcd_dvd_right (a := w.1) (b := w.2)
      obtain ⟨r, hr⟩ := hp1
      obtain ⟨s, hs⟩ := hp2
      have hQmul : eisensteinNorm w.1 w.2 = (p : ℤ) ^ 2 * eisensteinNorm r s := by
        rw [hr, hs, eisensteinNorm_mul]
      have hQrs_pos : 1 ≤ eisensteinNorm r s := by
        have hQrs0 : 0 ≤ eisensteinNorm r s := eisensteinNorm_nonneg r s
        by_contra hle
        have hzero : eisensteinNorm r s = 0 := by omega
        rw [hzero, mul_zero] at hQmul
        omega
      have hp2_le : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      nlinarith
  rcases le_or_gt 0 w.2 with hw2 | hw2
  · exact ⟨w.1, w.2, hPw, hgcd, hw2, hQlo, hQhi⟩
  · refine ⟨-w.1, -w.2, ?_, ?_, by omega, ?_, ?_⟩
    · rw [show (-w.1) * b₀ - (-w.2) * a₀ = -(w.1 * b₀ - w.2 * a₀) by ring]
      exact dvd_neg.mpr hPw
    · simpa [Int.gcd] using hgcd
    · rwa [eisensteinNorm_neg]
    · rwa [eisensteinNorm_neg]

/-- Any `(a, b)` in the congruence sublattice `p ∣ a * b₀ - b * a₀` (with prime `p` and
`(a₀, b₀) ≢ (0, 0) (mod p)`) is congruent modulo `p` to an integer multiple `k • (a₀, b₀)`. -/
theorem exists_mul_add_of_sublattice {p : ℕ} (hp : p.Prime) {a₀ b₀ a b : ℤ}
    (hndvd : ¬ ((p : ℤ) ∣ a₀ ∧ (p : ℤ) ∣ b₀)) (hdiv : (p : ℤ) ∣ a * b₀ - b * a₀) :
    ∃ k x y : ℤ, a = k * a₀ + (p : ℤ) * x ∧ b = k * b₀ + (p : ℤ) * y := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases not_and_or.mp hndvd with hpa | hpb
  · obtain ⟨k, x, hx⟩ := exists_mul_sub_dvd_of_not_dvd hp (y := a) hpa
    have hba_dvd : (p : ℤ) ∣ (b - k * b₀) * a₀ := by
      have hid : (b - k * b₀) * a₀ = -(a * b₀ - b * a₀) + (k * a₀ - a) * (-b₀) := by ring
      rw [hid, hx]
      exact dvd_add (dvd_neg.mpr hdiv) (dvd_mul_of_dvd_left (dvd_mul_right (p : ℤ) x) (-b₀))
    have hb_dvd : (p : ℤ) ∣ b - k * b₀ := (hpZ.dvd_or_dvd hba_dvd).resolve_right hpa
    obtain ⟨y, hy⟩ := hb_dvd
    exact ⟨k, -x, y, by linarith, by linarith⟩
  · obtain ⟨k, y, hy⟩ := exists_mul_sub_dvd_of_not_dvd hp (y := b) hpb
    have hab_dvd : (p : ℤ) ∣ (a - k * a₀) * b₀ := by
      have hid : (a - k * a₀) * b₀ = (a * b₀ - b * a₀) + (k * b₀ - b) * (-a₀) := by ring
      rw [hid, hy]
      exact dvd_add hdiv (dvd_mul_of_dvd_left (dvd_mul_right (p : ℤ) y) (-a₀))
    have ha_dvd : (p : ℤ) ∣ a - k * a₀ := (hpZ.dvd_or_dvd hab_dvd).resolve_right hpb
    obtain ⟨x, hx⟩ := ha_dvd
    exact ⟨k, x, -y, by linarith, by linarith⟩

/-- A coprime integer pair `(a, b)` with `b ≥ 1` outside the six special lines (`a = 0`,
`a + b = 0`, `a = b`, `a = -2 * b`, `b = -2 * a`) satisfies `5 ≤ eisensteinNorm a b`. -/
theorem eisensteinNorm_ge_five_of_not_special {a b : ℤ} (hgcd : Int.gcd a b = 1)
    (hb : 1 ≤ b) (ha : a ≠ 0) (hc : a + b ≠ 0)
    (hne1 : a ≠ b) (hne2 : a ≠ -2 * b) (hne3 : b ≠ -2 * a) :
    5 ≤ eisensteinNorm a b := by
  by_contra hlt
  obtain ⟨k, hk⟩ := eisensteinNorm_odd_of_coprime hgcd
  have hle3 : eisensteinNorm a b ≤ 3 := by omega
  have hsq : (2 * a + b) ^ 2 + 3 * b ^ 2 ≤ 12 := by
    linarith [four_mul_eisensteinNorm a b]
  have hb2 : b ≤ 2 := by nlinarith [sq_nonneg (2 * a + b)]
  have hcases : b = 1 ∨ b = 2 := by omega
  rcases hcases with rfl | rfl
  · have h2a : (2 * a + 1) ^ 2 ≤ 9 := by linarith
    have ha_lo : -2 ≤ a := by nlinarith
    have ha_hi : a ≤ 1 := by nlinarith
    omega
  · have h2a : (2 * a + 2) ^ 2 ≤ 0 := by linarith
    have ha_eq : a = -1 := by nlinarith
    omega

/-- Combined lower bound and parity: a coprime non-special pair `(a, b)` with `b ≥ 1` has odd
`Ennola.eisensteinNorm a b ≥ 5`. -/
theorem eisensteinNorm_ge_five_and_odd {a b : ℤ} (hgcd : Int.gcd a b = 1)
    (hb : 1 ≤ b) (ha : a ≠ 0) (hc : a + b ≠ 0)
    (hne1 : a ≠ b) (hne2 : a ≠ -2 * b) (hne3 : b ≠ -2 * a) :
    5 ≤ eisensteinNorm a b ∧ Odd (eisensteinNorm a b) :=
  ⟨eisensteinNorm_ge_five_of_not_special hgcd hb ha hc hne1 hne2 hne3,
    eisensteinNorm_odd_of_coprime hgcd⟩

/-- The finite set of integer pairs `(a, b)` in `[-p, p] × [0, p]` satisfying
`1 ≤ eisensteinNorm a b ≤ p`. -/
def shortPairsFinset (p : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(p : ℤ)) (p : ℤ)) ×ˢ (Finset.Icc (0 : ℤ) (p : ℤ))).filter
    (fun ab ↦ 1 ≤ eisensteinNorm ab.1 ab.2 ∧ eisensteinNorm ab.1 ab.2 ≤ (p : ℤ))

/-- Definitional unfolding of `Ennola.shortPairsFinset`. -/
theorem shortPairsFinset_def (p : ℕ) :
    shortPairsFinset p =
      ((Finset.Icc (-(p : ℤ)) (p : ℤ)) ×ˢ (Finset.Icc (0 : ℤ) (p : ℤ))).filter
        (fun ab ↦ 1 ≤ eisensteinNorm ab.1 ab.2 ∧ eisensteinNorm ab.1 ab.2 ≤ (p : ℤ)) := by
  rw [shortPairsFinset]

/-- Membership characterization of `Ennola.shortPairsFinset p`: the coordinate bounds
`-(p : ℤ) ≤ ab.1 ≤ p` and `ab.2 ≤ p` follow automatically from `eisensteinNorm ab.1 ab.2 ≤ p`. -/
@[simp]
theorem mem_shortPairsFinset_iff {p : ℕ} {ab : ℤ × ℤ} :
    ab ∈ shortPairsFinset p ↔
      0 ≤ ab.2 ∧ 1 ≤ eisensteinNorm ab.1 ab.2 ∧ eisensteinNorm ab.1 ab.2 ≤ (p : ℤ) := by
  rw [shortPairsFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hb0, _⟩, hlo, hhi⟩
    exact ⟨hb0, hlo, hhi⟩
  · rintro ⟨hb0, hlo, hhi⟩
    have hp0 : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
    have h4a : 3 * ab.1 ^ 2 ≤ 4 * (p : ℤ) := by
      have h := four_mul_eisensteinNorm ab.2 ab.1
      rw [eisensteinNorm_comm] at h
      nlinarith [sq_nonneg (2 * ab.2 + ab.1)]
    have h4b : 3 * ab.2 ^ 2 ≤ 4 * (p : ℤ) := by
      have h := four_mul_eisensteinNorm ab.1 ab.2
      nlinarith [sq_nonneg (2 * ab.1 + ab.2)]
    have hstrict : 4 * (p : ℤ) < 3 * ((p : ℤ) + 1) ^ 2 := by nlinarith
    have ha_lo : -(p : ℤ) ≤ ab.1 := by
      have : -((p : ℤ) + 1) < ab.1 := by nlinarith
      omega
    have ha_hi : ab.1 ≤ (p : ℤ) := by
      have : ab.1 < (p : ℤ) + 1 := by nlinarith
      omega
    have hb_hi : ab.2 ≤ (p : ℤ) := by
      have : ab.2 < (p : ℤ) + 1 := by nlinarith
      omega
    exact ⟨⟨⟨ha_lo, ha_hi⟩, ⟨hb0, hb_hi⟩⟩, hlo, hhi⟩

/-- Any integer pair `(a, b)` with `0 ≤ b` and `1 ≤ eisensteinNorm a b ≤ p` belongs to
`Ennola.shortPairsFinset p`. -/
theorem mem_shortPairsFinset_of_eisensteinNorm_le {p : ℕ} {a b : ℤ}
    (hb : 0 ≤ b) (hlo : 1 ≤ eisensteinNorm a b) (hhi : eisensteinNorm a b ≤ (p : ℤ)) :
    (a, b) ∈ shortPairsFinset p :=
  mem_shortPairsFinset_iff.mpr ⟨hb, hlo, hhi⟩

end Ennola

end Papers.arxiv_2410_21158
