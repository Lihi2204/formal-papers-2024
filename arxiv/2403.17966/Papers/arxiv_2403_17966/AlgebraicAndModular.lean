module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Taghavi, "A review of Pythagorean
   triples from both classical and modern viewpoints", arXiv:2403.17966 (v1),
   https://arxiv.org/abs/2403.17966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17966.ClassicalAndGalois
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.Tactic

/-!
# Algebraic, Modular, and Group-Extension Aspects of Pythagorean Triples

This module formalizes the number-theoretic, algebraic, spinor-modular, and group-extension
constructions from Ali Taghavi's survey *A review of Pythagorean triples from both classical and
modern viewpoints* (`arXiv:2403.17966v1`). All results are proved under standard Lean axioms.

## Main Definitions and Theorems

* `hardy_ramanujan_1729`: the Hardy–Ramanujan taxicab identity `1729 = 1^3 + 12^3 = 9^3 + 10^3`.
* `even_mul_of_pythagoreanTriple`, `exists_int_area_of_pythagoreanTriple`, `IsHeronianTriple`,
  `heronian_of_adjoin_pythagoreanTriples`, and `carlson_heronian_decomposition`: integer areas of
  Pythagorean triangles and Carlson's decomposition of Heronian triangles.
* `eckertMul`, `brahmagupta_fibonacci_identity`, `eckertMul_pythagoreanTriple`,
  `wojtowiczTriple`, `wojtowiczAdd`, `wojtowiczMul`, and `wojtowicz_line96_counterexample`:
  Eckert's abelian group multiplication, the two-square identity, and Wojtowicz's ring structure
  (including a counterexample to the misprinted third coordinate in line 96 of the source).
* `fareyMediant` and `fareyMediant_fib`: Farey mediant relation for consecutive Fibonacci ratios.
* `spinorMatrix`, `spinorRankOne`, `sl2_act_spinorRankOne`,
  `taghavi_standard_pt_sl2_counterexample`, `IsSpinorStandardPT`,
  `sl2_preserves_isSpinorStandardPT`, and `gamma2_preserves_evenLegPrimitivePT`: spinor
  representation of Pythagorean triples, the `SL(2, ℤ)` congruence action, and the principal
  congruence subgroup `Γ(2)`.
* `PromislowGroup`, `promislow_exact_sequence`, `promislow_torsionFree`, `promislow_non_split`,
  and `pt_span_even_linear_form`: the non-split short exact sequence
  `1 → ℤ^3 → P → ℤ/2 × ℤ/2 → 1` and generation properties of Pythagorean triples inside `ℤ^3`.
-/

public section

namespace Papers.arxiv_2403_17966

open scoped Matrix

/-! ### 1. Taxicab Identity, Integer Areas, and Heronian Triangles -/

/-- The Hardy–Ramanujan taxicab identity `1729 = 1^3 + 12^3 = 9^3 + 10^3`. -/
theorem hardy_ramanujan_1729 :
    (1729 : ℕ) = 1 ^ 3 + 12 ^ 3 ∧ (1729 : ℕ) = 9 ^ 3 + 10 ^ 3 := by
  decide

/-- For any integer Pythagorean triple `(a, b, c)`, the product `a * b` is even. -/
theorem even_mul_of_pythagoreanTriple {a b c : ℤ} (h : PythagoreanTriple a b c) :
    2 ∣ a * b := by
  have hsq : a ^ 2 + b ^ 2 = c ^ 2 := (pythagoreanTriple_iff a b c).mp h
  have hab : a % 2 = 0 ∨ b % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one a with ha | ha
    · exact Or.inl ha
    · rcases Int.emod_two_eq_zero_or_one b with hb | hb
      · exact Or.inr hb
      · exfalso
        have ha2 : a ^ 2 % 4 = 1 := by
          have : a = 2 * (a / 2) + 1 := by omega
          rw [this]
          ring_nf
          omega
        have hb2 : b ^ 2 % 4 = 1 := by
          have : b = 2 * (b / 2) + 1 := by omega
          rw [this]
          ring_nf
          omega
        have hc2 : c ^ 2 % 4 = 0 ∨ c ^ 2 % 4 = 1 := by
          rcases Int.emod_two_eq_zero_or_one c with hc | hc
          · left
            have : c = 2 * (c / 2) := by omega
            rw [this]
            ring_nf
            omega
          · right
            have : c = 2 * (c / 2) + 1 := by omega
            rw [this]
            ring_nf
            omega
        omega
  rcases hab with ha | hb
  · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero ha) b
  · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hb) a

/-- Every right triangle with integer sides `(a, b, c)` has integer area `a * b / 2`. -/
theorem exists_int_area_of_pythagoreanTriple {a b c : ℤ} (h : PythagoreanTriple a b c) :
    ∃ area : ℤ, 2 * area = a * b := by
  obtain ⟨k, hk⟩ := even_mul_of_pythagoreanTriple h
  exact ⟨k, hk.symm⟩

/-- Explicit integer area formula `r * s * (r ^ 2 - s ^ 2)` for Euclid's triple. -/
theorem euclidTriple_area_eq (r s : ℤ) :
    (euclidTriple r s).1 * (euclidTriple r s).2.1 = 2 * (r * s * (r ^ 2 - s ^ 2)) := by
  simp only [euclidTriple_apply]
  ring

/-- A Heronian triple `(a, b, c)` consists of positive integer triangle side lengths whose area
`Δ` is a positive integer (`16 Δ² = 2a²b² + 2b²c² + 2c²a² - a⁴ - b⁴ - c⁴`). -/
def IsHeronianTriple (a b c : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a < b + c ∧ b < a + c ∧ c < a + b ∧
    ∃ area : ℤ, 0 < area ∧
      16 * area ^ 2 =
        2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - a ^ 4 - b ^ 4 - c ^ 4

/-- Pointwise characterization of `IsHeronianTriple`. -/
@[simp] theorem isHeronianTriple_iff (a b c : ℤ) :
    IsHeronianTriple a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ a < b + c ∧ b < a + c ∧ c < a + b ∧
        ∃ area : ℤ, 0 < area ∧
          16 * area ^ 2 =
            2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - a ^ 4 - b ^ 4 - c ^ 4 := by
  rw [IsHeronianTriple]

/-- Adjoining two positive integer Pythagorean triangles `(a₁, h, c₁)` and `(a₂, h, c₂)` along
their common leg `h` produces a Heronian triangle `(a₁ + a₂, c₁, c₂)`. -/
theorem heronian_of_adjoin_pythagoreanTriples {a₁ a₂ h c₁ c₂ : ℤ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hh : 0 < h) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hpt₁ : PythagoreanTriple a₁ h c₁) (hpt₂ : PythagoreanTriple a₂ h c₂) :
    IsHeronianTriple (a₁ + a₂) c₁ c₂ := by
  have hsq₁ : a₁ ^ 2 + h ^ 2 = c₁ ^ 2 := (pythagoreanTriple_iff a₁ h c₁).mp hpt₁
  have hsq₂ : a₂ ^ 2 + h ^ 2 = c₂ ^ 2 := (pythagoreanTriple_iff a₂ h c₂).mp hpt₂
  have hc₁_gt : a₁ < c₁ := by nlinarith [sq_pos_of_pos hh]
  have hc₂_gt : a₂ < c₂ := by nlinarith [sq_pos_of_pos hh]
  have htri1 : a₁ + a₂ < c₁ + c₂ := by linarith
  have htri2 : c₁ < (a₁ + a₂) + c₂ := by
    have h1 : c₁ ^ 2 < (a₁ + h) ^ 2 := by nlinarith [mul_pos ha₁ hh]
    have h2 : c₁ < a₁ + h := by nlinarith
    have h3 : h < c₂ := by nlinarith [sq_pos_of_pos ha₂]
    linarith
  have htri3 : c₂ < (a₁ + a₂) + c₁ := by
    have h1 : c₂ ^ 2 < (a₂ + h) ^ 2 := by nlinarith [mul_pos ha₂ hh]
    have h2 : c₂ < a₂ + h := by nlinarith
    have h3 : h < c₁ := by nlinarith [sq_pos_of_pos ha₁]
    linarith
  obtain ⟨k₁, hk₁⟩ := exists_int_area_of_pythagoreanTriple hpt₁
  obtain ⟨k₂, hk₂⟩ := exists_int_area_of_pythagoreanTriple hpt₂
  have hk₁_pos : 0 < k₁ := by nlinarith [mul_pos ha₁ hh]
  have hk₂_pos : 0 < k₂ := by nlinarith [mul_pos ha₂ hh]
  refine ⟨by linarith, hc₁, hc₂, htri1, htri2, htri3, k₁ + k₂, by linarith, ?_⟩
  have harea : 2 * (k₁ + k₂) = (a₁ + a₂) * h := by linarith
  calc 16 * (k₁ + k₂) ^ 2
      = 4 * (2 * (k₁ + k₂)) ^ 2 := by ring
    _ = 4 * ((a₁ + a₂) * h) ^ 2 := by rw [harea]
    _ = 2 * (a₁ + a₂) ^ 2 * (a₁ ^ 2 + h ^ 2) + 2 * (a₁ ^ 2 + h ^ 2) * (a₂ ^ 2 + h ^ 2) +
          2 * (a₂ ^ 2 + h ^ 2) * (a₁ + a₂) ^ 2 - (a₁ + a₂) ^ 4 -
          (a₁ ^ 2 + h ^ 2) ^ 2 - (a₂ ^ 2 + h ^ 2) ^ 2 := by ring
    _ = 2 * (a₁ + a₂) ^ 2 * c₁ ^ 2 + 2 * c₁ ^ 2 * c₂ ^ 2 + 2 * c₂ ^ 2 * (a₁ + a₂) ^ 2 -
          (a₁ + a₂) ^ 4 - c₁ ^ 4 - c₂ ^ 4 := by rw [hsq₁, hsq₂]; ring

/-- **Carlson's decomposition of Heronian triangles**: every Heronian triangle `(a, b, c)` with
longest side `c` (`a ≤ c`, `b ≤ c`) decomposes along its rational altitude `h = 2Δ / c` into two
positive rational right triangles `(p, h, a)` and `(q, h, b)` with `p + q = c`. -/
theorem carlson_heronian_decomposition {a b c : ℤ} (hher : IsHeronianTriple a b c)
    (hac : a ≤ c) (hbc : b ≤ c) :
    ∃ p q h : ℚ, 0 < p ∧ 0 < q ∧ 0 < h ∧
      p + q = (c : ℚ) ∧
      p ^ 2 + h ^ 2 = (a : ℚ) ^ 2 ∧
      q ^ 2 + h ^ 2 = (b : ℚ) ^ 2 := by
  obtain ⟨ha, hb, hc, habc, hbac, hcab, area, harea_pos, hheron⟩ := hher
  have hc_ne : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  have hc_pos : (0 : ℚ) < c := Int.cast_pos.mpr hc
  let p : ℚ := ((c : ℚ) ^ 2 + (a : ℚ) ^ 2 - (b : ℚ) ^ 2) / (2 * (c : ℚ))
  let q : ℚ := ((c : ℚ) ^ 2 + (b : ℚ) ^ 2 - (a : ℚ) ^ 2) / (2 * (c : ℚ))
  let h : ℚ := (2 * (area : ℚ)) / (c : ℚ)
  have hp_pos : 0 < p := by
    dsimp [p]
    refine div_pos ?_ (by positivity)
    have : (0 : ℤ) < c ^ 2 + a ^ 2 - b ^ 2 := by nlinarith
    exact_mod_cast this
  have hq_pos : 0 < q := by
    dsimp [q]
    refine div_pos ?_ (by positivity)
    have : (0 : ℤ) < c ^ 2 + b ^ 2 - a ^ 2 := by nlinarith
    exact_mod_cast this
  have hh_pos : 0 < h := by
    dsimp [h]
    exact div_pos (by positivity) hc_pos
  have hheron_q : 16 * (area : ℚ) ^ 2 =
      2 * (a : ℚ) ^ 2 * (b : ℚ) ^ 2 + 2 * (b : ℚ) ^ 2 * (c : ℚ) ^ 2 +
        2 * (c : ℚ) ^ 2 * (a : ℚ) ^ 2 - (a : ℚ) ^ 4 - (b : ℚ) ^ 4 - (c : ℚ) ^ 4 := by
    exact_mod_cast hheron
  refine ⟨p, q, h, hp_pos, hq_pos, hh_pos, ?_, ?_, ?_⟩
  · dsimp [p, q]
    field_simp [hc_ne]
    ring
  · dsimp [p, h]
    field_simp [hc_ne]
    linear_combination hheron_q
  · dsimp [q, h]
    field_simp [hc_ne]
    linear_combination hheron_q

/-! ### 2. Eckert Multiplication, Brahmagupta–Fibonacci Identity, and Wojtowicz Ring -/

/-- Eckert's multiplication `(x₁ x₂ - y₁ y₂, x₁ y₂ + x₂ y₁, z₁ z₂)` on triples. -/
def eckertMul (t₁ t₂ : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (t₁.1 * t₂.1 - t₁.2.1 * t₂.2.1, t₁.1 * t₂.2.1 + t₁.2.1 * t₂.1, t₁.2.2 * t₂.2.2)

/-- Definitional unfolding of `eckertMul`. -/
theorem eckertMul_def :
    eckertMul = fun t₁ t₂ : ℤ × ℤ × ℤ ↦
      (t₁.1 * t₂.1 - t₁.2.1 * t₂.2.1, t₁.1 * t₂.2.1 + t₁.2.1 * t₂.1, t₁.2.2 * t₂.2.2) := by
  funext t₁ t₂
  rw [eckertMul]

/-- Evaluation of `eckertMul`. -/
@[simp] theorem eckertMul_apply (t₁ t₂ : ℤ × ℤ × ℤ) :
    eckertMul t₁ t₂ =
      (t₁.1 * t₂.1 - t₁.2.1 * t₂.2.1, t₁.1 * t₂.2.1 + t₁.2.1 * t₂.1, t₁.2.2 * t₂.2.2) := by
  rw [eckertMul]

/-- The Brahmagupta–Fibonacci two-square identity
`(a² + b²)(c² + d²) = (ac - bd)² + (ad + bc)²`. -/
theorem brahmagupta_fibonacci_identity (a b c d : ℤ) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

/-- Eckert multiplication preserves Pythagorean triples. -/
theorem eckertMul_pythagoreanTriple {t₁ t₂ : ℤ × ℤ × ℤ}
    (h₁ : PythagoreanTriple t₁.1 t₁.2.1 t₁.2.2)
    (h₂ : PythagoreanTriple t₂.1 t₂.2.1 t₂.2.2) :
    PythagoreanTriple (eckertMul t₁ t₂).1 (eckertMul t₁ t₂).2.1 (eckertMul t₁ t₂).2.2 := by
  have hsq₁ : t₁.1 ^ 2 + t₁.2.1 ^ 2 = t₁.2.2 ^ 2 :=
    (pythagoreanTriple_iff t₁.1 t₁.2.1 t₁.2.2).mp h₁
  have hsq₂ : t₂.1 ^ 2 + t₂.2.1 ^ 2 = t₂.2.2 ^ 2 :=
    (pythagoreanTriple_iff t₂.1 t₂.2.1 t₂.2.2).mp h₂
  simp only [eckertMul_apply, pythagoreanTriple_iff]
  calc (t₁.1 * t₂.1 - t₁.2.1 * t₂.2.1) ^ 2 + (t₁.1 * t₂.2.1 + t₁.2.1 * t₂.1) ^ 2
      = (t₁.1 ^ 2 + t₁.2.1 ^ 2) * (t₂.1 ^ 2 + t₂.2.1 ^ 2) :=
        (brahmagupta_fibonacci_identity _ _ _ _).symm
    _ = t₁.2.2 ^ 2 * t₂.2.2 ^ 2 := by rw [hsq₁, hsq₂]
    _ = (t₁.2.2 * t₂.2.2) ^ 2 := by ring

/-- Associativity of Eckert multiplication. -/
theorem eckertMul_assoc (t₁ t₂ t₃ : ℤ × ℤ × ℤ) :
    eckertMul (eckertMul t₁ t₂) t₃ = eckertMul t₁ (eckertMul t₂ t₃) := by
  simp only [eckertMul_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- Commutativity of Eckert multiplication. -/
theorem eckertMul_comm (t₁ t₂ : ℤ × ℤ × ℤ) :
    eckertMul t₁ t₂ = eckertMul t₂ t₁ := by
  simp only [eckertMul_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- Wojtowicz's rational Pythagorean triple family
`T_n(a) = (a, (a² - n²) / (2n), (a² + n²) / (2n))`. -/
noncomputable def wojtowiczTriple (n a : ℚ) : ℚ × ℚ × ℚ :=
  (a, (a ^ 2 - n ^ 2) / (2 * n), (a ^ 2 + n ^ 2) / (2 * n))

/-- Definitional unfolding of `wojtowiczTriple`. -/
theorem wojtowiczTriple_def :
    wojtowiczTriple = fun n a : ℚ ↦ (a, (a ^ 2 - n ^ 2) / (2 * n), (a ^ 2 + n ^ 2) / (2 * n)) := by
  funext n a
  rw [wojtowiczTriple]

/-- Pointwise evaluation of `wojtowiczTriple`. -/
@[simp] theorem wojtowiczTriple_apply (n a : ℚ) :
    wojtowiczTriple n a = (a, (a ^ 2 - n ^ 2) / (2 * n), (a ^ 2 + n ^ 2) / (2 * n)) := by
  rw [wojtowiczTriple]

/-- Every Wojtowicz triple `T_n(a)` with `n ≠ 0` satisfies `x² + y² = z²`. -/
theorem wojtowiczTriple_pythagorean {n : ℚ} (hn : n ≠ 0) (a : ℚ) :
    (wojtowiczTriple n a).1 ^ 2 + (wojtowiczTriple n a).2.1 ^ 2 =
      (wojtowiczTriple n a).2.2 ^ 2 := by
  simp only [wojtowiczTriple_apply]
  field_simp [hn]
  ring

/-- Wojtowicz addition `A ⊕ B = T_n(a + b - n)` on the `n`-family of Pythagorean triples. -/
noncomputable def wojtowiczAdd (n : ℚ) (A B : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  wojtowiczTriple n (A.1 + B.1 - n)

/-- Pointwise evaluation of `wojtowiczAdd`. -/
@[simp] theorem wojtowiczAdd_apply (n : ℚ) (A B : ℚ × ℚ × ℚ) :
    wojtowiczAdd n A B = wojtowiczTriple n (A.1 + B.1 - n) := by
  rw [wojtowiczAdd]

/-- Wojtowicz multiplication `A ⊙ B = T_n((a - n)(b - n) + n)` (with corrected third-coordinate
numerator `((a - n)(b - n) + n)² + n²`). -/
noncomputable def wojtowiczMul (n : ℚ) (A B : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  wojtowiczTriple n ((A.1 - n) * (B.1 - n) + n)

/-- Pointwise evaluation of `wojtowiczMul`. -/
@[simp] theorem wojtowiczMul_apply (n : ℚ) (A B : ℚ × ℚ × ℚ) :
    wojtowiczMul n A B = wojtowiczTriple n ((A.1 - n) * (B.1 - n) + n) := by
  rw [wojtowiczMul]

/-- `wojtowiczTriple n` intertwines shifted addition `a + b - n` and multiplication
`(a - n)(b - n) + n` with standard `+` and `*` on `ℚ` via `a ↦ a - n`, endowing the Wojtowicz
family with a commutative ring structure. -/
theorem wojtowicz_ring_hom_properties (n a b c : ℚ) :
    wojtowiczAdd n (wojtowiczTriple n a) (wojtowiczTriple n b) =
      wojtowiczTriple n (a + b - n) ∧
    wojtowiczMul n (wojtowiczTriple n a) (wojtowiczTriple n b) =
      wojtowiczTriple n ((a - n) * (b - n) + n) ∧
    wojtowiczAdd n (wojtowiczAdd n (wojtowiczTriple n a) (wojtowiczTriple n b))
      (wojtowiczTriple n c) =
      wojtowiczAdd n (wojtowiczTriple n a)
        (wojtowiczAdd n (wojtowiczTriple n b) (wojtowiczTriple n c)) ∧
    wojtowiczMul n (wojtowiczTriple n a)
      (wojtowiczAdd n (wojtowiczTriple n b) (wojtowiczTriple n c)) =
      wojtowiczAdd n (wojtowiczMul n (wojtowiczTriple n a) (wojtowiczTriple n b))
        (wojtowiczMul n (wojtowiczTriple n a) (wojtowiczTriple n c)) ∧
    wojtowiczAdd n (wojtowiczTriple n a) (wojtowiczTriple n n) = wojtowiczTriple n a ∧
    wojtowiczMul n (wojtowiczTriple n a) (wojtowiczTriple n (n + 1)) = wojtowiczTriple n a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [wojtowiczAdd_apply, wojtowiczMul_apply, wojtowiczTriple_apply] <;>
    ring_nf

/-- Counterexample to the misprinted third coordinate `(((a - n)(b - n))² + n²) / (2n)` in
line 96 of `Pythagorean_triples_2024.tex`: for `n = 1, a = 2, b = 2`, the misprinted formula gives
`(2, 3/2, 1)`, which does not satisfy `x² + y² = z²`. -/
theorem wojtowicz_line96_counterexample :
    let n : ℚ := 1
    let a : ℚ := 2
    let b : ℚ := 2
    let misprinted : ℚ × ℚ × ℚ :=
      ((a - n) * (b - n) + n,
        (((a - n) * (b - n) + n) ^ 2 - n ^ 2) / (2 * n),
        (((a - n) * (b - n)) ^ 2 + n ^ 2) / (2 * n))
    misprinted = (2, 3 / 2, 1) ∧ misprinted.1 ^ 2 + misprinted.2.1 ^ 2 ≠ misprinted.2.2 ^ 2 := by
  dsimp only
  norm_num

/-! ### 3. Farey Mediant of Consecutive Fibonacci Ratios -/

/-- The Farey mediant `(p₁ + p₂) / (q₁ + q₂)` of two fractions `p₁ / q₁` and `p₂ / q₂`. -/
noncomputable def fareyMediant (p₁ q₁ p₂ q₂ : ℕ) : ℚ :=
  ((p₁ : ℚ) + (p₂ : ℚ)) / ((q₁ : ℚ) + (q₂ : ℚ))

/-- Pointwise evaluation of `fareyMediant`. -/
@[simp] theorem fareyMediant_apply (p₁ q₁ p₂ q₂ : ℕ) :
    fareyMediant p₁ q₁ p₂ q₂ = ((p₁ : ℚ) + (p₂ : ℚ)) / ((q₁ : ℚ) + (q₂ : ℚ)) := by
  rw [fareyMediant]

/-- The Farey mediant of consecutive Fibonacci ratios `F_n / F_{n + 1}` and
`F_{n + 1} / F_{n + 2}` equals `F_{n + 2} / F_{n + 3}`. -/
theorem fareyMediant_fib (n : ℕ) :
    fareyMediant (Nat.fib n) (Nat.fib (n + 1)) (Nat.fib (n + 1)) (Nat.fib (n + 2)) =
      (Nat.fib (n + 2) : ℚ) / (Nat.fib (n + 3) : ℚ) := by
  simp only [fareyMediant_apply]
  have hf2 : (Nat.fib (n + 2) : ℚ) = (Nat.fib n : ℚ) + (Nat.fib (n + 1) : ℚ) := by
    exact_mod_cast Nat.fib_add_two (n := n)
  have hf3 : (Nat.fib (n + 3) : ℚ) = (Nat.fib (n + 1) : ℚ) + (Nat.fib (n + 2) : ℚ) := by
    exact_mod_cast Nat.fib_add_two (n := n + 1)
  rw [hf3, hf2]

/-! ### 4. Spinor Representation and Modular Group Action -/

/-- Symmetric `2 × 2` spinor matrix `[[c + b, a], [a, c - b]]` attached to a triple `(a, b, c)`. -/
def spinorMatrix (a b c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => c + b
    | 0, 1 => a
    | 1, 0 => a
    | 1, 1 => c - b

/-- Pointwise evaluation of `spinorMatrix`. -/
@[simp] theorem spinorMatrix_apply (a b c : ℤ) (i j : Fin 2) :
    spinorMatrix a b c i j =
      match i, j with
      | 0, 0 => c + b
      | 0, 1 => a
      | 1, 0 => a
      | 1, 1 => c - b := by
  fin_cases i <;> fin_cases j <;> simp [spinorMatrix]

/-- The determinant of `spinorMatrix a b c` equals `c² - b² - a²`. -/
theorem spinorMatrix_det (a b c : ℤ) :
    (spinorMatrix a b c).det = c ^ 2 - b ^ 2 - a ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [spinorMatrix_apply]
  ring

/-- `det(spinorMatrix a b c) = 0` if and only if `(a, b, c)` is a Pythagorean triple. -/
theorem spinorMatrix_det_eq_zero_iff (a b c : ℤ) :
    (spinorMatrix a b c).det = 0 ↔ PythagoreanTriple a b c := by
  rw [spinorMatrix_det, pythagoreanTriple_iff]
  omega

/-- Rank-one spinor matrix `2 ψ ψᵀ` for a two-component integer spinor `ψ = [p, q]ᵀ`. -/
def spinorRankOne (p q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2 * p * p
    | 0, 1 => 2 * p * q
    | 1, 0 => 2 * q * p
    | 1, 1 => 2 * q * q

/-- Pointwise evaluation of `spinorRankOne`. -/
@[simp] theorem spinorRankOne_apply (p q : ℤ) (i j : Fin 2) :
    spinorRankOne p q i j =
      match i, j with
      | 0, 0 => 2 * p * p
      | 0, 1 => 2 * p * q
      | 1, 0 => 2 * q * p
      | 1, 1 => 2 * q * q := by
  fin_cases i <;> fin_cases j <;> simp [spinorRankOne]

/-- `spinorRankOne p q` equals `spinorMatrix (2pq) (p² - q²) (p² + q²)`. -/
theorem spinorRankOne_eq_spinorMatrix (p q : ℤ) :
    spinorRankOne p q = spinorMatrix (2 * p * q) (p ^ 2 - q ^ 2) (p ^ 2 + q ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Congruence action `A * (2 ψ ψᵀ) * Aᵀ = 2 (A ψ)(A ψ)ᵀ` of `A ∈ SL(2, ℤ)` on rank-one spinors. -/
theorem sl2_act_spinorRankOne (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (p q : ℤ) :
    A.1 * spinorRankOne p q * A.1ᵀ =
      spinorRankOne (A.1 0 0 * p + A.1 0 1 * q) (A.1 1 0 * p + A.1 1 1 * q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, spinorRankOne_apply] <;> ring

/-- `SL(2, ℤ)` preserves coprimality of integer spinors `[p, q]ᵀ`. -/
theorem sl2_preserves_spinor_primitivity (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {p q : ℤ} (hcop : Int.gcd p q = 1) :
    Int.gcd (A.1 0 0 * p + A.1 0 1 * q) (A.1 1 0 * p + A.1 1 1 * q) = 1 := by
  let p' : ℤ := A.1 0 0 * p + A.1 0 1 * q
  let q' : ℤ := A.1 1 0 * p + A.1 1 1 * q
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    have hd := A.2
    rw [Matrix.det_fin_two] at hd
    exact hd
  have hp_rec : p = A.1 1 1 * p' - A.1 0 1 * q' := by
    dsimp [p', q']
    linear_combination -p * hdet
  have hq_rec : q = -A.1 1 0 * p' + A.1 0 0 * q' := by
    dsimp [p', q']
    linear_combination -q * hdet
  let g : ℕ := Int.gcd p' q'
  have hgp' : (g : ℤ) ∣ p' := Int.gcd_dvd_left p' q'
  have hgq' : (g : ℤ) ∣ q' := Int.gcd_dvd_right p' q'
  have hgp : (g : ℤ) ∣ p := by
    rw [hp_rec]
    exact dvd_sub (dvd_mul_of_dvd_right hgp' _) (dvd_mul_of_dvd_right hgq' _)
  have hgq : (g : ℤ) ∣ q := by
    rw [hq_rec]
    exact dvd_add (dvd_mul_of_dvd_right hgp' _) (dvd_mul_of_dvd_right hgq' _)
  have hgdvd : g ∣ Int.gcd p q :=
    Nat.dvd_gcd (Int.ofNat_dvd_left.mp hgp) (Int.ofNat_dvd_left.mp hgq)
  rw [hcop] at hgdvd
  exact Nat.eq_one_of_dvd_one hgdvd

/-- Counterexample showing that Taghavi's line-109 definition of "standard triple" without the
parity restriction (`a` even when `gcd(a, b, c) = 1`) is not invariant under `SL(2, ℤ)`: for the
primitive triple `(3, 4, 5)` and `A = [[1, 1], [0, 1]] ∈ SL(2, ℤ)`, `A * spinorMatrix 3 4 5 * Aᵀ`
equals `[[16, 4], [4, 1]]`, which has no integer triple preimage (`2c' = 17`). -/
theorem taghavi_standard_pt_sl2_counterexample :
    ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      IsPrimitivePT 3 4 5 ∧
      ¬ ∃ a' b' c' : ℤ, A.1 * spinorMatrix 3 4 5 * A.1ᵀ = spinorMatrix a' b' c' := by
  let M : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
  have hM : M.det = 1 := by
    rw [Matrix.det_fin_two]
    decide
  refine ⟨⟨M, hM⟩, ?_, ?_⟩
  · rw [isPrimitivePT_iff, pythagoreanTriple_iff]
    decide
  · rintro ⟨a', b', c', heq⟩
    have h00 := congrFun (congrFun heq 0) 0
    have h11 := congrFun (congrFun heq 1) 1
    simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      spinorMatrix_apply, Matrix.of_apply] at h00 h11
    omega

/-- A spinor-standard Pythagorean triple `(a, b, c)` has `c > 0` and arises from a primitive
integer spinor `[p, q]ᵀ` (`gcd(p, q) = 1`) as `(2pq, p² - q², p² + q²)`. -/
def IsSpinorStandardPT (a b c : ℤ) : Prop :=
  0 < c ∧ ∃ p q : ℤ, Int.gcd p q = 1 ∧ (a, b, c) = (2 * p * q, p ^ 2 - q ^ 2, p ^ 2 + q ^ 2)

/-- Pointwise characterization of `IsSpinorStandardPT`. -/
@[simp] theorem isSpinorStandardPT_iff (a b c : ℤ) :
    IsSpinorStandardPT a b c ↔
      0 < c ∧ ∃ p q : ℤ,
        Int.gcd p q = 1 ∧ (a, b, c) = (2 * p * q, p ^ 2 - q ^ 2, p ^ 2 + q ^ 2) := by
  rw [IsSpinorStandardPT]

/-- `SL(2, ℤ)` preserves `IsSpinorStandardPT` via its action `A · X = A X Aᵀ` on spinor matrices. -/
theorem sl2_preserves_isSpinorStandardPT (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {a b c : ℤ} (h : IsSpinorStandardPT a b c) :
    ∃ a' b' c' : ℤ,
      A.1 * spinorMatrix a b c * A.1ᵀ = spinorMatrix a' b' c' ∧
      IsSpinorStandardPT a' b' c' := by
  obtain ⟨_, p, q, hcop, htriple⟩ := h
  obtain ⟨ha, hb, hc⟩ : a = 2 * p * q ∧ b = p ^ 2 - q ^ 2 ∧ c = p ^ 2 + q ^ 2 :=
    ⟨congrArg Prod.fst htriple, congrArg (Prod.fst ∘ Prod.snd) htriple,
      congrArg (Prod.snd ∘ Prod.snd) htriple⟩
  subst ha hb hc
  let p' : ℤ := A.1 0 0 * p + A.1 0 1 * q
  let q' : ℤ := A.1 1 0 * p + A.1 1 1 * q
  have hcop' : Int.gcd p' q' = 1 := sl2_preserves_spinor_primitivity A hcop
  have hpq_ne : p' ≠ 0 ∨ q' ≠ 0 := by
    by_contra h0
    push Not at h0
    simp [p', q', h0.1, h0.2] at hcop'
  have hc'_pos : 0 < p' ^ 2 + q' ^ 2 := by
    rcases hpq_ne with hp0 | hq0
    · linarith [sq_pos_of_ne_zero hp0, sq_nonneg q']
    · linarith [sq_pos_of_ne_zero hq0, sq_nonneg p']
  refine ⟨2 * p' * q', p' ^ 2 - q' ^ 2, p' ^ 2 + q' ^ 2, ?_, ⟨hc'_pos, p', q', hcop', rfl⟩⟩
  rw [← spinorRankOne_eq_spinorMatrix, sl2_act_spinorRankOne, spinorRankOne_eq_spinorMatrix]

/-- The principal congruence subgroup `Γ(2) = ker(SL(2, ℤ) → SL(2, ZMod 2))` preserves primitive
Pythagorean triples `(2pq, p² - q², p² + q²)` with even first leg (`p ≢ q (mod 2)`). -/
theorem gamma2_preserves_evenLegPrimitivePT
    {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hA : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) A = 1)
    {p q : ℤ} (hcop : Int.gcd p q = 1)
    (hpar : p % 2 = 0 ∧ q % 2 = 1 ∨ p % 2 = 1 ∧ q % 2 = 0) :
    ∃ p' q' : ℤ,
      A.1 * spinorMatrix (2 * p * q) (p ^ 2 - q ^ 2) (p ^ 2 + q ^ 2) * A.1ᵀ =
        spinorMatrix (2 * p' * q') (p' ^ 2 - q' ^ 2) (p' ^ 2 + q' ^ 2) ∧
      IsPrimitivePT (2 * p' * q') (p' ^ 2 - q' ^ 2) (p' ^ 2 + q' ^ 2) := by
  let p' : ℤ := A.1 0 0 * p + A.1 0 1 * q
  let q' : ℤ := A.1 1 0 * p + A.1 1 1 * q
  have h00 : (A.1 0 0 : ZMod 2) = 1 :=
    congrFun (congrFun (congrArg Subtype.val hA) 0) 0
  have h01 : (A.1 0 1 : ZMod 2) = 0 :=
    congrFun (congrFun (congrArg Subtype.val hA) 0) 1
  have h10 : (A.1 1 0 : ZMod 2) = 0 :=
    congrFun (congrFun (congrArg Subtype.val hA) 1) 0
  have h11 : (A.1 1 1 : ZMod 2) = 1 :=
    congrFun (congrFun (congrArg Subtype.val hA) 1) 1
  have hm00 : A.1 0 0 % 2 = 1 := by
    have hmod := (ZMod.intCast_eq_intCast_iff (A.1 0 0) 1 2).mp (by simpa using h00)
    rw [Int.ModEq] at hmod
    omega
  have hm01 : A.1 0 1 % 2 = 0 := by
    have hmod := (ZMod.intCast_eq_intCast_iff (A.1 0 1) 0 2).mp (by simpa using h01)
    rw [Int.ModEq] at hmod
    omega
  have hm10 : A.1 1 0 % 2 = 0 := by
    have hmod := (ZMod.intCast_eq_intCast_iff (A.1 1 0) 0 2).mp (by simpa using h10)
    rw [Int.ModEq] at hmod
    omega
  have hm11 : A.1 1 1 % 2 = 1 := by
    have hmod := (ZMod.intCast_eq_intCast_iff (A.1 1 1) 1 2).mp (by simpa using h11)
    rw [Int.ModEq] at hmod
    omega
  obtain ⟨k00, hk00⟩ : ∃ k : ℤ, A.1 0 0 = 2 * k + 1 := ⟨A.1 0 0 / 2, by omega⟩
  obtain ⟨k01, hk01⟩ : ∃ k : ℤ, A.1 0 1 = 2 * k := ⟨A.1 0 1 / 2, by omega⟩
  obtain ⟨k10, hk10⟩ : ∃ k : ℤ, A.1 1 0 = 2 * k := ⟨A.1 1 0 / 2, by omega⟩
  obtain ⟨k11, hk11⟩ : ∃ k : ℤ, A.1 1 1 = 2 * k + 1 := ⟨A.1 1 1 / 2, by omega⟩
  have hpar' : p' % 2 = 0 ∧ q' % 2 = 1 ∨ p' % 2 = 1 ∧ q' % 2 = 0 := by
    dsimp [p', q']
    rw [hk00, hk01, hk10, hk11]
    rcases hpar with ⟨hp0, hq1⟩ | ⟨hp1, hq0⟩
    · obtain ⟨kp, hkp⟩ : ∃ k : ℤ, p = 2 * k := ⟨p / 2, by omega⟩
      obtain ⟨kq, hkq⟩ : ∃ k : ℤ, q = 2 * k + 1 := ⟨q / 2, by omega⟩
      rw [hkp, hkq]
      left
      constructor <;> ring_nf <;> omega
    · obtain ⟨kp, hkp⟩ : ∃ k : ℤ, p = 2 * k + 1 := ⟨p / 2, by omega⟩
      obtain ⟨kq, hkq⟩ : ∃ k : ℤ, q = 2 * k := ⟨q / 2, by omega⟩
      rw [hkp, hkq]
      right
      constructor <;> ring_nf <;> omega
  have hcop' : Int.gcd p' q' = 1 := sl2_preserves_spinor_primitivity A hcop
  have hprim' : IsPrimitivePT (2 * p' * q') (p' ^ 2 - q' ^ 2) (p' ^ 2 + q' ^ 2) := by
    have h1 := euclidTriple_isPrimitivePT hcop' hpar'
    simp only [euclidTriple_apply, isPrimitivePT_iff] at h1 ⊢
    rw [Int.gcd_comm]
    refine ⟨?_, h1.2⟩
    rw [pythagoreanTriple_iff] at h1 ⊢
    linarith [h1.1]
  refine ⟨p', q', ?_, hprim'⟩
  rw [← spinorRankOne_eq_spinorMatrix, sl2_act_spinorRankOne, spinorRankOne_eq_spinorMatrix]

/-! ### 5. Promislow / Hantzsche–Wendt Group Extension and Pythagorean Span -/

/-- The Promislow / Hantzsche–Wendt group `P`, modeled on `ℤ³ × (ℤ/2 × ℤ/2)` as a non-split
extension `1 → ℤ³ → P → ℤ/2 × ℤ/2 → 1`. -/
@[ext]
structure PromislowGroup where
  /-- Translation vector in `ℤ³`. -/
  vec : Fin 3 → ℤ
  /-- Klein four-group quotient image in `ℤ/2 × ℤ/2`. -/
  quot : ZMod 2 × ZMod 2
  deriving DecidableEq

/-- Diagonal sign action of `ℤ/2 × ℤ/2` on `ℤ³`. -/
def promislowAct (ε : ZMod 2 × ZMod 2) (v : Fin 3 → ℤ) : Fin 3 → ℤ
  | 0 => if ε.2 = 0 then v 0 else -v 0
  | 1 => if ε.1 = 0 then v 1 else -v 1
  | 2 => if ε.1 + ε.2 = 0 then v 2 else -v 2

/-- Standard 2-cocycle `c : (ℤ/2 × ℤ/2)² → ℤ³` defining the non-split extension `P`. -/
def promislowCocycle (ε δ : ZMod 2 × ZMod 2) : Fin 3 → ℤ
  | 0 => if ε.1 = 1 ∧ ε.2 = 0 ∧ δ.1 = 1 then 1
         else if ε.1 = 0 ∧ ε.2 = 1 ∧ δ.1 = 1 then -1 else 0
  | 1 => if ε.2 = 1 ∧ δ.1 + δ.2 = 1 then (if ε.1 = 0 then 1 else -1) else 0
  | 2 => if ε.2 = 1 ∧ δ.1 = 1 then (if ε.1 = 0 then 1 else -1) else 0

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma promislowAct_zero (v : Fin 3 → ℤ) : promislowAct (0, 0) v = v := by
  ext i
  fin_cases i <;> simp [promislowAct]

private lemma promislowAct_add (ε δ : ZMod 2 × ZMod 2) (v : Fin 3 → ℤ) :
    promislowAct (ε + δ) v = promislowAct ε (promislowAct δ v) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one ε.1 with he1 | he1 <;>
    rcases zmod2_eq_zero_or_one ε.2 with he2 | he2 <;>
    rcases zmod2_eq_zero_or_one δ.1 with hd1 | hd1 <;>
    rcases zmod2_eq_zero_or_one δ.2 with hd2 | hd2 <;>
    ext i <;>
    fin_cases i <;>
    simp [promislowAct, he1, he2, hd1, hd2, h11, h10]

private lemma promislowAct_vec_add (ε : ZMod 2 × ZMod 2) (v w : Fin 3 → ℤ) :
    promislowAct ε (v + w) = promislowAct ε v + promislowAct ε w := by
  ext i
  fin_cases i <;> fin_cases ε <;> dsimp [promislowAct] <;> split_ifs <;> simp <;> ring

private lemma promislowCocycle_zero_left (δ : ZMod 2 × ZMod 2) :
    promislowCocycle (0, 0) δ = 0 := by
  ext i
  fin_cases i <;> fin_cases δ <;> decide

private lemma promislowCocycle_zero_right (ε : ZMod 2 × ZMod 2) :
    promislowCocycle ε (0, 0) = 0 := by
  ext i
  fin_cases i <;> fin_cases ε <;> decide

private lemma promislowCocycle_assoc (ε δ η : ZMod 2 × ZMod 2) :
    promislowCocycle ε δ + promislowCocycle (ε + δ) η =
      promislowAct ε (promislowCocycle δ η) + promislowCocycle ε (δ + η) := by
  ext i
  fin_cases i <;> fin_cases ε <;> fin_cases δ <;> fin_cases η <;> decide

/-- Group multiplication on `PromislowGroup`. -/
def promislowMul (g h : PromislowGroup) : PromislowGroup :=
  ⟨g.vec + promislowAct g.quot h.vec + promislowCocycle g.quot h.quot, g.quot + h.quot⟩

/-- Group inverse on `PromislowGroup`. -/
def promislowInv (g : PromislowGroup) : PromislowGroup :=
  ⟨promislowAct g.quot (-g.vec - promislowCocycle g.quot g.quot), g.quot⟩

instance instGroupPromislowGroup : Group PromislowGroup where
  mul := promislowMul
  one := ⟨0, (0, 0)⟩
  inv := promislowInv
  mul_assoc a b c := by
    change promislowMul (promislowMul a b) c = promislowMul a (promislowMul b c)
    apply PromislowGroup.ext
    · ext i
      dsimp [promislowMul]
      rw [promislowAct_add, promislowAct_vec_add, promislowAct_vec_add]
      have hcoc := congrFun (promislowCocycle_assoc a.quot b.quot c.quot) i
      simp only [Pi.add_apply] at hcoc ⊢
      linarith
    · exact add_assoc a.quot b.quot c.quot
  one_mul a := by
    change promislowMul ⟨0, (0, 0)⟩ a = a
    apply PromislowGroup.ext
    · dsimp [promislowMul]
      rw [promislowAct_zero, promislowCocycle_zero_left, zero_add, add_zero]
    · exact zero_add a.quot
  mul_one a := by
    change promislowMul a ⟨0, (0, 0)⟩ = a
    apply PromislowGroup.ext
    · ext i
      dsimp [promislowMul]
      rw [promislowCocycle_zero_right]
      rcases a with ⟨va, qa1, qa2⟩
      fin_cases i <;> fin_cases qa1 <;> fin_cases qa2 <;> simp [promislowAct]
    · exact add_zero a.quot
  inv_mul_cancel a := by
    change promislowMul (promislowInv a) a = ⟨0, (0, 0)⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hsub : -a.vec - promislowCocycle a.quot a.quot + a.vec =
        -promislowCocycle a.quot a.quot := by
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      ring
    apply PromislowGroup.ext
    · ext i
      dsimp [promislowMul, promislowInv]
      rw [← Pi.add_apply, ← promislowAct_vec_add, hsub]
      rcases zmod2_eq_zero_or_one a.quot.1 with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one a.quot.2 with h2 | h2 <;>
        fin_cases i <;>
        simp [promislowAct, promislowCocycle, h1, h2, h11]
    · dsimp [promislowMul, promislowInv]
      rcases zmod2_eq_zero_or_one a.quot.1 with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one a.quot.2 with h2 | h2 <;>
        ext <;> simp [h1, h2, h11]

/-- Canonical normal inclusion `Multiplicative (Fin 3 → ℤ) →* PromislowGroup`. -/
def promislowIncl : Multiplicative (Fin 3 → ℤ) →* PromislowGroup where
  toFun v := ⟨Multiplicative.toAdd v, (0, 0)⟩
  map_one' := rfl
  map_mul' v w := by
    apply PromislowGroup.ext
    · change Multiplicative.toAdd v + Multiplicative.toAdd w =
        Multiplicative.toAdd v + promislowAct (0, 0) (Multiplicative.toAdd w) +
          promislowCocycle (0, 0) (0, 0)
      rw [promislowAct_zero, promislowCocycle_zero_left, add_zero]
    · rfl

/-- Canonical quotient homomorphism `PromislowGroup →* Multiplicative (ℤ/2 × ℤ/2)`. -/
def promislowProj : PromislowGroup →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun g := Multiplicative.ofAdd g.quot
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Exactness of `1 → ℤ³ → PromislowGroup → ℤ/2 × ℤ/2 → 1`: `promislowIncl` is injective,
`promislowProj` is surjective, and `range promislowIncl = ker promislowProj`. -/
theorem promislow_exact_sequence :
    Function.Injective promislowIncl ∧
    Function.Surjective promislowProj ∧
    ∀ g : PromislowGroup, g ∈ MonoidHom.ker promislowProj ↔
      ∃ v : Fin 3 → ℤ, promislowIncl (Multiplicative.ofAdd v) = g := by
  refine ⟨fun v w h ↦ Multiplicative.toAdd.injective (congrArg PromislowGroup.vec h),
    fun ε ↦ ⟨⟨0, Multiplicative.toAdd ε⟩, rfl⟩, fun g ↦ ?_⟩
  rw [MonoidHom.mem_ker]
  refine ⟨fun hq ↦ ⟨g.vec, PromislowGroup.ext rfl (congrArg Multiplicative.toAdd hq).symm⟩, ?_⟩
  rintro ⟨v, rfl⟩
  rfl

/-- Every element of `PromislowGroup` outside `ℤ³` has a nontrivial square in `ℤ³`, and
`PromislowGroup` is torsion-free. -/
theorem promislow_torsionFree (g : PromislowGroup) (n : ℕ) (hn : 0 < n) (hgn : g ^ n = 1) :
    g = 1 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hsq_quot : (g ^ 2).quot = (0, 0) := by
    rw [sq]
    change g.quot + g.quot = (0, 0)
    rcases zmod2_eq_zero_or_one g.quot.1 with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one g.quot.2 with h2 | h2 <;>
      ext <;> simp [h1, h2, h11]
  have hsq_vec_ne : g.quot ≠ (0, 0) → (g ^ 2).vec ≠ 0 := by
    intro hne h0
    rw [sq] at h0
    have hvec := congrFun h0
    rcases zmod2_eq_zero_or_one g.quot.1 with hq1 | hq1 <;>
      rcases zmod2_eq_zero_or_one g.quot.2 with hq2 | hq2
    · exact hne (Prod.ext hq1 hq2)
    · have h1' := hvec 1
      change (promislowMul g g).vec 1 = 0 at h1'
      dsimp [promislowMul, promislowAct, promislowCocycle] at h1'
      simp only [hq1, hq2, ↓reduceIte, zero_add, and_self] at h1'
      omega
    · have h0' := hvec 0
      change (promislowMul g g).vec 0 = 0 at h0'
      dsimp [promislowMul, promislowAct, promislowCocycle] at h0'
      simp only [hq1, hq2, ↓reduceIte, and_self] at h0'
      omega
    · have h2' := hvec 2
      change (promislowMul g g).vec 2 = 0 at h2'
      dsimp [promislowMul, promislowAct, promislowCocycle] at h2'
      simp only [hq1, hq2, h11, one_ne_zero, ↓reduceIte, and_self] at h2'
      omega
  have hpow_incl : ∀ (w : Fin 3 → ℤ) (k : ℕ),
      (promislowIncl (Multiplicative.ofAdd w)) ^ k =
        promislowIncl (Multiplicative.ofAdd (k • w)) := by
    intro w k
    induction k with
    | zero =>
      rw [pow_zero, zero_smul]
      rfl
    | succ k ih =>
      rw [pow_succ, ih, ← map_mul, ← ofAdd_add, add_comm (k • w), succ_nsmul']
  have hq0 : g.quot = (0, 0) := by
    by_contra hne
    have h2_eq : g ^ 2 = promislowIncl (Multiplicative.ofAdd (g ^ 2).vec) :=
      PromislowGroup.ext rfl hsq_quot
    have h2n : (g ^ 2) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hgn, one_pow]
    rw [h2_eq, hpow_incl] at h2n
    have hnsmul : n • (g ^ 2).vec = 0 := congrArg PromislowGroup.vec h2n
    have hv0 : (g ^ 2).vec = 0 := by
      ext i
      have hi := congrFun hnsmul i
      simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    exact hsq_vec_ne hne hv0
  have hg_eq : g = promislowIncl (Multiplicative.ofAdd g.vec) := PromislowGroup.ext rfl hq0
  rw [hg_eq, hpow_incl] at hgn
  have hnsmul : n • g.vec = 0 := congrArg PromislowGroup.vec hgn
  have hv0 : g.vec = 0 := by
    ext i
    have hi := congrFun hnsmul i
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  rw [hg_eq, hv0]
  rfl

/-- The short exact sequence `1 → ℤ³ → PromislowGroup → ℤ/2 × ℤ/2 → 1` does not split. -/
theorem promislow_non_split :
    ¬ ∃ s : Multiplicative (ZMod 2 × ZMod 2) →* PromislowGroup,
      promislowProj.comp s = MonoidHom.id _ := by
  rintro ⟨s, hs⟩
  let g : PromislowGroup := s (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
  have hg2 : g ^ 2 = 1 := by
    dsimp [g]
    rw [← map_pow]
    have h2 : (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) ^ 2 = 1 := by
      rw [sq, ← ofAdd_add]
      change Multiplicative.ofAdd (((1 : ZMod 2) + 1, (0 : ZMod 2) + 0)) =
        Multiplicative.ofAdd (0, 0)
      congr 1
    rw [h2, map_one]
  have hg1 : g = 1 := promislow_torsionFree g 2 (by decide) hg2
  have hq : promislowProj g = Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) :=
    DFunLike.congr_fun hs (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
  rw [hg1, map_one] at hq
  have hfst : ((0 : ZMod 2), (0 : ZMod 2)).1 = ((1 : ZMod 2), (0 : ZMod 2)).1 :=
    congrArg Prod.fst (congrArg Multiplicative.toAdd hq)
  exact absurd hfst (by decide)

/-- Every Pythagorean triple `(a, b, c)` embeds into `PromislowGroup` via `promislowIncl`, and
satisfies `2 ∣ a + b - c`; hence the `ℤ`-span of all Pythagorean triples in `ℤ³` is contained in
the proper index-2 sublattice `{ v : Fin 3 → ℤ | 2 ∣ v 0 + v 1 - v 2 }` and does not generate all
of `ℤ³`. -/
theorem pt_span_even_linear_form :
    (∀ a b c : ℤ, PythagoreanTriple a b c → 2 ∣ a + b - c) ∧
    (∀ v ∈ AddSubgroup.closure
      { v : Fin 3 → ℤ | PythagoreanTriple (v 0) (v 1) (v 2) },
      2 ∣ v 0 + v 1 - v 2) ∧
    (fun i : Fin 3 ↦ match i with | 0 => (1 : ℤ) | 1 => 0 | 2 => 0) ∉
      AddSubgroup.closure { v : Fin 3 → ℤ | PythagoreanTriple (v 0) (v 1) (v 2) } := by
  have heven_sq : ∀ x : ℤ, x % 2 = 0 → x ^ 2 % 4 = 0 := by
    intro x hx
    have : x = 2 * (x / 2) := by omega
    rw [this]
    ring_nf
    omega
  have hodd_sq : ∀ x : ℤ, x % 2 = 1 → x ^ 2 % 4 = 1 := by
    intro x hx
    have : x = 2 * (x / 2) + 1 := by omega
    rw [this]
    ring_nf
    omega
  have hpt : ∀ a b c : ℤ, PythagoreanTriple a b c → 2 ∣ a + b - c := by
    intro a b c h
    have hsq : a ^ 2 + b ^ 2 = c ^ 2 := (pythagoreanTriple_iff a b c).mp h
    have hmod : (a + b - c) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
        rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
        rcases Int.emod_two_eq_zero_or_one c with hc | hc
      · omega
      · exfalso
        have := heven_sq a ha; have := heven_sq b hb; have := hodd_sq c hc; omega
      · exfalso
        have := heven_sq a ha; have := hodd_sq b hb; have := heven_sq c hc; omega
      · omega
      · exfalso
        have := hodd_sq a ha; have := heven_sq b hb; have := heven_sq c hc; omega
      · omega
      · omega
      · exfalso
        have := hodd_sq a ha; have := hodd_sq b hb; have := hodd_sq c hc; omega
    exact Int.dvd_of_emod_eq_zero hmod
  let H : AddSubgroup (Fin 3 → ℤ) :=
    { carrier := { v : Fin 3 → ℤ | 2 ∣ v 0 + v 1 - v 2 }
      zero_mem' := by simp
      add_mem' := by
        intro u v hu hv
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at hu hv ⊢
        have heq : u 0 + v 0 + (u 1 + v 1) - (u 2 + v 2) =
            (u 0 + u 1 - u 2) + (v 0 + v 1 - v 2) := by ring
        rw [heq]
        exact dvd_add hu hv
      neg_mem' := by
        intro u hu
        simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hu ⊢
        have heq : -u 0 + -u 1 - -u 2 = -(u 0 + u 1 - u 2) := by ring
        rw [heq]
        exact dvd_neg.mpr hu }
  have hle : AddSubgroup.closure { v : Fin 3 → ℤ | PythagoreanTriple (v 0) (v 1) (v 2) } ≤ H :=
    (AddSubgroup.closure_le H).mpr fun v hv ↦ hpt (v 0) (v 1) (v 2) hv
  refine ⟨hpt, fun v hv ↦ hle hv, fun hmem ↦ ?_⟩
  have hdvd : (2 : ℤ) ∣ 1 := by simpa [H] using hle hmem
  omega

end Papers.arxiv_2403_17966
