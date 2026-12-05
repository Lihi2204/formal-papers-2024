module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kálmán Liptai, László Németh, Tamás
   Szakács, László Szalay, "On certain Fibonacci representations", arXiv:2403.15053,
   https://arxiv.org/abs/2403.15053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small-Degree Polynomial Fibonacci Linear Combinations

This module formalizes the small-degree polynomial Fibonacci linear combination families of
Kálmán Liptai, László Németh, Tamás Szakács, and László Szalay (*On certain Fibonacci
representations*, `arXiv:2403.15053`), under standard Lean axioms.

For two consecutive Fibonacci numbers `F_n` and `F_{n-1}` (`Int.fib n` and `Int.fib (n - 1)`),
we characterize when sequences of the form
`w_n = P_0(n) F_n + P_1(n) F_{n-1}` with rational polynomials `P_0, P_1` of small degree take
integer values for all `n ∈ ℤ` (equivalently, for all `n ∈ ℕ`):

1. Linear-linear case (`deg P_0 = 1`, `deg P_1 = 1`): `seqLin`, its Binet representation,
   fourth-order characteristic polynomial `(x - α)^2 (x - β)^2 = (x^2 - x - 1)^2`, fourth-order
   constant-coefficient recurrence, exact integrality characterization (`theorem1`), and worked
   example (`example_section221`).
2. Quadratic-quadratic case (`deg P_0 = 2`, `deg P_1 = 2`): `seqQuad`, its Binet representation,
   sixth-order characteristic polynomial `(x - α)^3 (x - β)^3 = (x^2 - x - 1)^3`, sixth-order
   constant-coefficient recurrence, exact integrality characterization (`theorem2`), and worked
   example (`example_section222`).
3. Quadratic-linear case (`deg P_0 = 2`, `deg P_1 = 1`): `seqQuadLin`, its Binet representation,
   sixth-order constant-coefficient recurrence, exact integrality characterization (`theorem3`),
   and worked example (`example_section223`).

## Main declarations

- `Papers.arxiv_2403_15053.seqLin`, `seqLin_binet`, `seqLin_recurrence`, `theorem1`,
  `theorem1_nat`, `example_section221`
- `Papers.arxiv_2403_15053.seqQuad`, `seqQuad_binet`, `seqQuad_recurrence`, `theorem2`,
  `theorem2_nat`, `example_section222`
- `Papers.arxiv_2403_15053.seqQuadLin`, `seqQuadLin_binet`, `seqQuadLin_recurrence`, `theorem3`,
  `theorem3_nat`, `example_section223`
- `Papers.arxiv_2403_15053.charPoly_order4_roots`, `charPoly_order4_eq`,
  `charPoly_order6_roots`, `charPoly_order6_eq`

## Source correspondence

- Linear-linear family, Binet formula, order-4 recurrence, integrality characterization, and first
  example correspond to the `s = 2, j_1 = 0, j_2 = 1, d_1 = d_2 = 1` subsection of Section 2.2.
- Quadratic-quadratic family, Binet formula, order-6 recurrence, integrality characterization, and
  OEIS A129707 example correspond to the `s = 2, j_1 = 0, j_2 = 1, d_1 = d_2 = 2` subsection of
  Section 2.2.
- Quadratic-linear family, order-6 recurrence, integrality characterization, and non-OEIS example
  correspond to the `s = 2, j_1 = 0, j_2 = 1, d_1 = 2, d_2 = 1` subsection of Section 2.2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_15053

open Polynomial
open scoped goldenRatio

/-! ### Private Helpers for Integer Propagation and Fibonacci Identities -/

private lemma int_prop_neg_step (w : ℤ → ℚ) (k : ℕ)
    (hpos : ∀ j : ℕ, ∃ m : ℤ, w j = m)
    (ih : ∀ j < k + 1, ∃ m : ℤ, w (-j) = m)
    {i : ℤ} (hi : -(k : ℤ) ≤ i) : ∃ r : ℤ, w i = r := by
  rcases le_or_gt 0 i with hi0 | hi0
  · lift i to ℕ using hi0
    exact hpos i
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, i = -(j : ℤ) := ⟨(-i).toNat, by omega⟩
    subst hj
    exact ih j (by omega)

private lemma int_of_nat_and_neg (w : ℤ → ℚ)
    (hpos : ∀ k : ℕ, ∃ m : ℤ, w k = m)
    (hneg : ∀ k : ℕ, ∃ m : ℤ, w (-k) = m) :
    ∀ n : ℤ, ∃ m : ℤ, w n = m := by
  intro n
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    exact hpos n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -k := ⟨(-n).toNat, by omega⟩
    exact hneg k

private lemma int_prop_order4 (w : ℤ → ℚ) (c₁ c₂ c₃ c₄ : ℤ) (hc₄ : c₄ ^ 2 = 1)
    (hrec : ∀ n : ℤ, w n =
      c₁ * w (n - 1) + c₂ * w (n - 2) + c₃ * w (n - 3) + c₄ * w (n - 4))
    (hinit : ∃ m₀ m₁ m₂ m₃ : ℤ, w 0 = m₀ ∧ w 1 = m₁ ∧ w 2 = m₂ ∧ w 3 = m₃) :
    ∀ n : ℤ, ∃ m : ℤ, w n = m := by
  have hpos : ∀ k : ℕ, ∃ m : ℤ, w k = m := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases hinit with ⟨m₀, m₁, m₂, m₃, h0, h1, h2, h3⟩
      rcases k with _ | _ | _ | _ | k
      · exact ⟨m₀, h0⟩
      · exact ⟨m₁, h1⟩
      · exact ⟨m₂, h2⟩
      · exact ⟨m₃, h3⟩
      · obtain ⟨r₁, hr₁⟩ := ih (k + 3) (by omega)
        obtain ⟨r₂, hr₂⟩ := ih (k + 2) (by omega)
        obtain ⟨r₃, hr₃⟩ := ih (k + 1) (by omega)
        obtain ⟨r₄, hr₄⟩ := ih k (by omega)
        refine ⟨c₁ * r₁ + c₂ * r₂ + c₃ * r₃ + c₄ * r₄, ?_⟩
        have hk := hrec ((k : ℤ) + 4)
        rw [show (k : ℤ) + 4 - 1 = ((k + 3 : ℕ) : ℤ) from by omega,
          show (k : ℤ) + 4 - 2 = ((k + 2 : ℕ) : ℤ) from by omega,
          show (k : ℤ) + 4 - 3 = ((k + 1 : ℕ) : ℤ) from by omega,
          show (k : ℤ) + 4 - 4 = (k : ℤ) from by omega,
          hr₁, hr₂, hr₃, hr₄] at hk
        rw [show ((k + 4 : ℕ) : ℤ) = (k : ℤ) + 4 from by omega, hk]
        push_cast; ring
  have hneg : ∀ k : ℕ, ∃ m : ℤ, w (-k) = m := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | k
      · simpa using hpos 0
      · obtain ⟨r₀, hr₀⟩ := int_prop_neg_step w k hpos ih (i := 3 - k) (by omega)
        obtain ⟨r₁, hr₁⟩ := int_prop_neg_step w k hpos ih (i := 2 - k) (by omega)
        obtain ⟨r₂, hr₂⟩ := int_prop_neg_step w k hpos ih (i := 1 - k) (by omega)
        obtain ⟨r₃, hr₃⟩ := int_prop_neg_step w k hpos ih (i := -k) (by omega)
        refine ⟨c₄ * (r₀ - c₁ * r₁ - c₂ * r₂ - c₃ * r₃), ?_⟩
        have hk := hrec (3 - k)
        have s0 : (3 - (k : ℤ)) - 4 = -((k + 1 : ℕ) : ℤ) := by omega
        rw [show (3 - (k : ℤ)) - 1 = 2 - (k : ℤ) from by omega,
          show (3 - (k : ℤ)) - 2 = 1 - (k : ℤ) from by omega,
          show (3 - (k : ℤ)) - 3 = -(k : ℤ) from by omega] at hk
        have hc₄q : (c₄ : ℚ) ^ 2 = 1 := by exact_mod_cast hc₄
        calc
          w (-((k + 1 : ℕ) : ℤ)) = (c₄ : ℚ) ^ 2 * w ((3 - (k : ℤ)) - 4) := by
            rw [s0, hc₄q, one_mul]
          _ = (c₄ : ℚ) * (w (3 - k) - c₁ * w (2 - k) - c₂ * w (1 - k) - c₃ * w (-k)) := by
            rw [hk]; ring
          _ = ((c₄ * (r₀ - c₁ * r₁ - c₂ * r₂ - c₃ * r₃) : ℤ) : ℚ) := by
            rw [hr₀, hr₁, hr₂, hr₃]; push_cast; ring
  exact int_of_nat_and_neg w hpos hneg

private lemma int_prop_order6 (w : ℤ → ℚ) (c₁ c₂ c₃ c₄ c₅ c₆ : ℤ) (hc₆ : c₆ ^ 2 = 1)
    (hrec : ∀ n : ℤ, w n =
      c₁ * w (n - 1) + c₂ * w (n - 2) + c₃ * w (n - 3) +
      c₄ * w (n - 4) + c₅ * w (n - 5) + c₆ * w (n - 6))
    (hinit : ∃ m₀ m₁ m₂ m₃ m₄ m₅ : ℤ,
      w 0 = m₀ ∧ w 1 = m₁ ∧ w 2 = m₂ ∧ w 3 = m₃ ∧ w 4 = m₄ ∧ w 5 = m₅) :
    ∀ n : ℤ, ∃ m : ℤ, w n = m := by
  have hpos : ∀ k : ℕ, ∃ m : ℤ, w k = m := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases hinit with ⟨m₀, m₁, m₂, m₃, m₄, m₅, h0, h1, h2, h3, h4, h5⟩
      rcases k with _ | _ | _ | _ | _ | _ | k
      · exact ⟨m₀, h0⟩
      · exact ⟨m₁, h1⟩
      · exact ⟨m₂, h2⟩
      · exact ⟨m₃, h3⟩
      · exact ⟨m₄, h4⟩
      · exact ⟨m₅, h5⟩
      · obtain ⟨r₁, hr₁⟩ := ih (k + 5) (by omega)
        obtain ⟨r₂, hr₂⟩ := ih (k + 4) (by omega)
        obtain ⟨r₃, hr₃⟩ := ih (k + 3) (by omega)
        obtain ⟨r₄, hr₄⟩ := ih (k + 2) (by omega)
        obtain ⟨r₅, hr₅⟩ := ih (k + 1) (by omega)
        obtain ⟨r₆, hr₆⟩ := ih k (by omega)
        refine ⟨c₁ * r₁ + c₂ * r₂ + c₃ * r₃ + c₄ * r₄ + c₅ * r₅ + c₆ * r₆, ?_⟩
        have hk := hrec ((k : ℤ) + 6)
        rw [show (k : ℤ) + 6 - 1 = ((k + 5 : ℕ) : ℤ) from by omega,
          show (k : ℤ) + 6 - 2 = ((k + 4 : ℕ) : ℤ) from by omega,
          show (k : ℤ) + 6 - 3 = ((k + 3 : ℕ) : ℤ) from by omega,
          show (k : ℤ) + 6 - 4 = ((k + 2 : ℕ) : ℤ) from by omega,
          show (k : ℤ) + 6 - 5 = ((k + 1 : ℕ) : ℤ) from by omega,
          show (k : ℤ) + 6 - 6 = (k : ℤ) from by omega,
          hr₁, hr₂, hr₃, hr₄, hr₅, hr₆] at hk
        rw [show ((k + 6 : ℕ) : ℤ) = (k : ℤ) + 6 from by omega, hk]
        push_cast; ring
  have hneg : ∀ k : ℕ, ∃ m : ℤ, w (-k) = m := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | k
      · simpa using hpos 0
      · obtain ⟨r₀, hr₀⟩ := int_prop_neg_step w k hpos ih (i := 5 - k) (by omega)
        obtain ⟨r₁, hr₁⟩ := int_prop_neg_step w k hpos ih (i := 4 - k) (by omega)
        obtain ⟨r₂, hr₂⟩ := int_prop_neg_step w k hpos ih (i := 3 - k) (by omega)
        obtain ⟨r₃, hr₃⟩ := int_prop_neg_step w k hpos ih (i := 2 - k) (by omega)
        obtain ⟨r₄, hr₄⟩ := int_prop_neg_step w k hpos ih (i := 1 - k) (by omega)
        obtain ⟨r₅, hr₅⟩ := int_prop_neg_step w k hpos ih (i := -k) (by omega)
        refine ⟨c₆ * (r₀ - c₁ * r₁ - c₂ * r₂ - c₃ * r₃ - c₄ * r₄ - c₅ * r₅), ?_⟩
        have hk := hrec (5 - k)
        have s0 : (5 - (k : ℤ)) - 6 = -((k + 1 : ℕ) : ℤ) := by omega
        rw [show (5 - (k : ℤ)) - 1 = 4 - (k : ℤ) from by omega,
          show (5 - (k : ℤ)) - 2 = 3 - (k : ℤ) from by omega,
          show (5 - (k : ℤ)) - 3 = 2 - (k : ℤ) from by omega,
          show (5 - (k : ℤ)) - 4 = 1 - (k : ℤ) from by omega,
          show (5 - (k : ℤ)) - 5 = -(k : ℤ) from by omega] at hk
        have hc₆q : (c₆ : ℚ) ^ 2 = 1 := by exact_mod_cast hc₆
        calc
          w (-((k + 1 : ℕ) : ℤ)) = (c₆ : ℚ) ^ 2 * w ((5 - (k : ℤ)) - 6) := by
            rw [s0, hc₆q, one_mul]
          _ = (c₆ : ℚ) * (w (5 - k) - c₁ * w (4 - k) - c₂ * w (3 - k) -
                c₃ * w (2 - k) - c₄ * w (1 - k) - c₅ * w (-k)) := by
            rw [hk]; ring
          _ = ((c₆ * (r₀ - c₁ * r₁ - c₂ * r₂ - c₃ * r₃ - c₄ * r₄ - c₅ * r₅) : ℤ) : ℚ) := by
            rw [hr₀, hr₁, hr₂, hr₃, hr₄, hr₅]; push_cast; ring
  exact int_of_nat_and_neg w hpos hneg

private lemma binet_comb (P Q : ℝ) (n : ℤ) :
    P * (Int.fib n : ℝ) + Q * (Int.fib (n - 1) : ℝ) =
      ((P * φ + Q) / (φ * √5)) * φ ^ n - ((P * ψ + Q) / (ψ * √5)) * ψ ^ n := by
  rw [Real.coe_intFib_eq n, Real.coe_intFib_eq (n - 1),
    zpow_sub₀ Real.goldenRatio_ne_zero, zpow_sub₀ Real.goldenConj_ne_zero,
    zpow_one, zpow_one]
  have hphi : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hpsi : ψ ≠ 0 := Real.goldenConj_ne_zero
  have h5 : √5 ≠ 0 := by positivity
  set a := φ
  set b := ψ
  field_simp
  ring

private lemma charPoly_quad_roots : (X - C φ) * (X - C ψ) = X ^ 2 - X - 1 := by
  have hsum : C φ + C ψ = (1 : ℝ[X]) := by
    rw [← map_add, Real.goldenRatio_add_goldenConj, map_one]
  have hprod : C φ * C ψ = (-1 : ℝ[X]) := by
    rw [← map_mul, Real.goldenRatio_mul_goldenConj, map_neg, map_one]
  calc
    (X - C φ) * (X - C ψ) = X ^ 2 - (C φ + C ψ) * X + C φ * C ψ := by ring
    _ = X ^ 2 - X - 1 := by rw [hsum, hprod]; ring

private lemma fib_step (m k : ℤ) (hk : m + 2 = k) :
    Int.fib k = Int.fib m + Int.fib (m + 1) := by
  subst hk
  exact Int.fib_add_two m

private lemma fib_expand4 (n : ℤ) :
    Int.fib (n - 3) = Int.fib (n - 5) + Int.fib (n - 4) ∧
    Int.fib (n - 2) = Int.fib (n - 5) + 2 * Int.fib (n - 4) ∧
    Int.fib (n - 1) = 2 * Int.fib (n - 5) + 3 * Int.fib (n - 4) ∧
    Int.fib n = 3 * Int.fib (n - 5) + 5 * Int.fib (n - 4) := by
  have h3 := fib_step (n - 5) (n - 3) (by omega)
  have h2 := fib_step (n - 4) (n - 2) (by omega)
  have h1 := fib_step (n - 3) (n - 1) (by omega)
  have h0 := fib_step (n - 2) n (by omega)
  rw [show n - 5 + 1 = n - 4 from by omega] at h3
  rw [show n - 4 + 1 = n - 3 from by omega] at h2
  rw [show n - 3 + 1 = n - 2 from by omega] at h1
  rw [show n - 2 + 1 = n - 1 from by omega] at h0
  omega

private lemma fib_expand6 (n : ℤ) :
    Int.fib (n - 5) = Int.fib (n - 7) + Int.fib (n - 6) ∧
    Int.fib (n - 4) = Int.fib (n - 7) + 2 * Int.fib (n - 6) ∧
    Int.fib (n - 3) = 2 * Int.fib (n - 7) + 3 * Int.fib (n - 6) ∧
    Int.fib (n - 2) = 3 * Int.fib (n - 7) + 5 * Int.fib (n - 6) ∧
    Int.fib (n - 1) = 5 * Int.fib (n - 7) + 8 * Int.fib (n - 6) ∧
    Int.fib n = 8 * Int.fib (n - 7) + 13 * Int.fib (n - 6) := by
  obtain ⟨h5, h4, h3, h2⟩ := fib_expand4 (n - 2)
  rw [show n - 2 - 5 = n - 7 from by omega, show n - 2 - 4 = n - 6 from by omega,
    show n - 2 - 3 = n - 5 from by omega] at h5
  rw [show n - 2 - 5 = n - 7 from by omega, show n - 2 - 4 = n - 6 from by omega,
    show n - 2 - 2 = n - 4 from by omega] at h4
  rw [show n - 2 - 5 = n - 7 from by omega, show n - 2 - 4 = n - 6 from by omega,
    show n - 2 - 1 = n - 3 from by omega] at h3
  rw [show n - 2 - 5 = n - 7 from by omega, show n - 2 - 4 = n - 6 from by omega] at h2
  have h1 := fib_step (n - 3) (n - 1) (by omega)
  have h0 := fib_step (n - 2) n (by omega)
  rw [show n - 3 + 1 = n - 2 from by omega] at h1
  rw [show n - 2 + 1 = n - 1 from by omega] at h0
  omega

/-! ### Section 2.2.1: Linear Polynomial Coefficients -/

/-- The sequence `w_n = (a n + b) F_n + (c n + d) F_{n - 1}` with rational coefficients
`a, b, c, d : ℚ` and integer-indexed Fibonacci numbers `Int.fib`. -/
def seqLin (a b c d : ℚ) (n : ℤ) : ℚ :=
  (a * n + b) * Int.fib n + (c * n + d) * Int.fib (n - 1)

/-- Definitional unfolding lemma for `seqLin`. -/
theorem seqLin_def (a b c d : ℚ) (n : ℤ) :
    seqLin a b c d n = (a * n + b) * Int.fib n + (c * n + d) * Int.fib (n - 1) :=
  rfl

/-- Simp and grind normal form for `seqLin`. -/
@[simp, grind =]
theorem seqLin_apply (a b c d : ℚ) (n : ℤ) :
    seqLin a b c d n = (a * n + b) * Int.fib n + (c * n + d) * Int.fib (n - 1) :=
  rfl

/-- Binet-type exponential representation of `seqLin a b c d n` over `ℝ`. -/
theorem seqLin_binet (a b c d : ℚ) (n : ℤ) :
    (seqLin a b c d n : ℝ) =
      (((a * φ + c) * n + (b * φ + d)) / (φ * √5)) * φ ^ n -
        (((a * ψ + c) * n + (b * ψ + d)) / (ψ * √5)) * ψ ^ n := by
  simp only [seqLin_apply]
  push_cast
  rw [binet_comb ((a : ℝ) * n + b) ((c : ℝ) * n + d) n]
  ring

/-- Value of `seqLin a b c d` at `n = 0`. -/
theorem seqLin_zero (a b c d : ℚ) : seqLin a b c d 0 = d := by
  simp [seqLin_apply]

/-- Value of `seqLin a b c d` at `n = 1`. -/
theorem seqLin_one (a b c d : ℚ) : seqLin a b c d 1 = a + b := by
  simp [seqLin_apply]

/-- Value of `seqLin a b c d` at `n = 2`. -/
theorem seqLin_two (a b c d : ℚ) : seqLin a b c d 2 = 2 * a + b + 2 * c + d := by
  simp [seqLin_apply]
  ring

/-- Value of `seqLin a b c d` at `n = 3`. -/
theorem seqLin_three (a b c d : ℚ) : seqLin a b c d 3 = 6 * a + 2 * b + 3 * c + d := by
  simp only [seqLin_apply]
  norm_num [Int.fib]
  ring

/-- Factorization of `(X ^ 2 - X - 1) ^ 2` over `ℝ` in terms of `φ` and `ψ`. -/
theorem charPoly_order4_roots :
    (X - C φ) ^ 2 * (X - C ψ) ^ 2 = (X ^ 2 - X - 1) ^ 2 := by
  calc
    (X - C φ) ^ 2 * (X - C ψ) ^ 2 = ((X - C φ) * (X - C ψ)) ^ 2 := by ring
    _ = (X ^ 2 - X - 1) ^ 2 := by rw [charPoly_quad_roots]

/-- Expanded fourth-order characteristic polynomial `(X ^ 2 - X - 1) ^ 2` over `ℚ`. -/
theorem charPoly_order4_eq :
    (X ^ 2 - X - 1 : ℚ[X]) ^ 2 = X ^ 4 - 2 * X ^ 3 - X ^ 2 + 2 * X + 1 := by
  ring

private theorem charPoly_order4_real_eq :
    (X - C φ) ^ 2 * (X - C ψ) ^ 2 = X ^ 4 - 2 * X ^ 3 - X ^ 2 + 2 * X + 1 := by
  rw [charPoly_order4_roots]
  ring

/-- Fourth-order constant-coefficient linear recurrence satisfied by `seqLin a b c d`. -/
theorem seqLin_recurrence (a b c d : ℚ) (n : ℤ) :
    seqLin a b c d n =
      2 * seqLin a b c d (n - 1) + seqLin a b c d (n - 2) -
        2 * seqLin a b c d (n - 3) - seqLin a b c d (n - 4) := by
  obtain ⟨h3, h2, h1, h0⟩ := fib_expand4 n
  simp only [seqLin_apply]
  rw [show n - 1 - 1 = n - 2 from by omega,
    show n - 2 - 1 = n - 3 from by omega,
    show n - 3 - 1 = n - 4 from by omega,
    show n - 4 - 1 = n - 5 from by omega,
    h0, h1, h2, h3]
  push_cast
  ring

private lemma seqLin_init_iff (a b c d : ℚ) :
    (∃ m₀ m₁ m₂ m₃ : ℤ,
      seqLin a b c d 0 = m₀ ∧ seqLin a b c d 1 = m₁ ∧
      seqLin a b c d 2 = m₂ ∧ seqLin a b c d 3 = m₃) ↔
    (∃ d₀ : ℤ, d = d₀) ∧ ∃ z₁ z₂ z₃ : ℤ,
      a = (-z₁ - 3 * z₂ + 2 * z₃) / 5 ∧
      b = (6 * z₁ + 3 * z₂ - 2 * z₃) / 5 ∧
      c = (-2 * z₁ + 4 * z₂ - z₃) / 5 := by
  constructor
  · rintro ⟨m₀, m₁, m₂, m₃, h0, h1, h2, h3⟩
    rw [seqLin_zero] at h0
    rw [seqLin_one] at h1
    rw [seqLin_two] at h2
    rw [seqLin_three] at h3
    refine ⟨⟨m₀, h0⟩, m₁, m₂ - m₀, m₃ - m₀, ?_, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
  · rintro ⟨⟨d₀, rfl⟩, z₁, z₂, z₃, ha, hb, hc⟩
    refine ⟨d₀, z₁, z₂ + d₀, z₃ + d₀, ?_, ?_, ?_, ?_⟩
    · rw [seqLin_zero]
    · rw [seqLin_one, ha, hb]; ring
    · rw [seqLin_two, ha, hb, hc]; push_cast; ring
    · rw [seqLin_three, ha, hb, hc]; push_cast; ring

/-- Integrality characterization for `seqLin a b c d` over `ℤ`: the sequence takes integer
values for all `n : ℤ` if and only if `d ∈ ℤ` and `a, b, c` are given by the linear
parameterization in three integers `z₁, z₂, z₃`. -/
theorem theorem1 :
    ∀ a b c d : ℚ,
      (∀ n : ℤ, ∃ m : ℤ, seqLin a b c d n = m) ↔
      (∃ d₀ : ℤ, d = d₀) ∧ ∃ z₁ z₂ z₃ : ℤ,
        a = (-z₁ - 3 * z₂ + 2 * z₃) / 5 ∧
        b = (6 * z₁ + 3 * z₂ - 2 * z₃) / 5 ∧
        c = (-2 * z₁ + 4 * z₂ - z₃) / 5 := by
  intro a b c d
  rw [← seqLin_init_iff]
  constructor
  · intro h
    exact ⟨(h 0).choose, (h 1).choose, (h 2).choose, (h 3).choose,
      (h 0).choose_spec, (h 1).choose_spec, (h 2).choose_spec, (h 3).choose_spec⟩
  · intro hinit
    exact int_prop_order4 (seqLin a b c d) 2 1 (-2) (-1) (by decide)
      (fun n => by rw [seqLin_recurrence]; ring) hinit

/-- Integrality characterization for `seqLin a b c d` over `ℕ`. -/
theorem theorem1_nat :
    ∀ a b c d : ℚ,
      (∀ n : ℕ, ∃ m : ℤ, seqLin a b c d (n : ℤ) = m) ↔
      (∃ d₀ : ℤ, d = d₀) ∧ ∃ z₁ z₂ z₃ : ℤ,
        a = (-z₁ - 3 * z₂ + 2 * z₃) / 5 ∧
        b = (6 * z₁ + 3 * z₂ - 2 * z₃) / 5 ∧
        c = (-2 * z₁ + 4 * z₂ - z₃) / 5 := by
  intro a b c d
  constructor
  · intro h
    rw [← seqLin_init_iff]
    exact ⟨(h 0).choose, (h 1).choose, (h 2).choose, (h 3).choose,
      (h 0).choose_spec, (h 1).choose_spec, (h 2).choose_spec, (h 3).choose_spec⟩
  · intro h n
    exact (theorem1 a b c d).mpr h n

/-- Worked example for the linear-linear case (`d₀ = 0`, `z₁ = 1`, `z₂ = 1`, `z₃ = 3`),
yielding `w_n = ((2 n + 3) / 5) F_n - (n / 5) F_{n - 1}` (OEIS A010049). -/
theorem example_section221 :
    (2 / 5 : ℚ) ≠ 0 ∧ (-1 / 5 : ℚ) ≠ 0 ∧
      ∀ n : ℤ, ∃ m : ℤ, seqLin (2 / 5) (3 / 5) (-1 / 5) 0 n = m := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact (theorem1 (2 / 5) (3 / 5) (-1 / 5) 0).mpr
    ⟨⟨0, rfl⟩, 1, 1, 3, by norm_num, by norm_num, by norm_num⟩

/-! ### Section 2.2.2: Quadratic Polynomial Coefficients -/

/-- The sequence `w_n = (a n^2 + b n + c) F_n + (d n^2 + e n + f) F_{n - 1}` with rational
coefficients `a, b, c, d, e, f : ℚ`. -/
def seqQuad (a b c d e f : ℚ) (n : ℤ) : ℚ :=
  (a * n ^ 2 + b * n + c) * Int.fib n + (d * n ^ 2 + e * n + f) * Int.fib (n - 1)

/-- Definitional unfolding lemma for `seqQuad`. -/
theorem seqQuad_def (a b c d e f : ℚ) (n : ℤ) :
    seqQuad a b c d e f n =
      (a * n ^ 2 + b * n + c) * Int.fib n + (d * n ^ 2 + e * n + f) * Int.fib (n - 1) :=
  rfl

/-- Simp and grind normal form for `seqQuad`. -/
@[simp, grind =]
theorem seqQuad_apply (a b c d e f : ℚ) (n : ℤ) :
    seqQuad a b c d e f n =
      (a * n ^ 2 + b * n + c) * Int.fib n + (d * n ^ 2 + e * n + f) * Int.fib (n - 1) :=
  rfl

/-- Binet-type exponential representation of `seqQuad a b c d e f n` over `ℝ`. -/
theorem seqQuad_binet (a b c d e f : ℚ) (n : ℤ) :
    (seqQuad a b c d e f n : ℝ) =
      (((a * φ + d) * n ^ 2 + (b * φ + e) * n + (c * φ + f)) / (φ * √5)) * φ ^ n -
        (((a * ψ + d) * n ^ 2 + (b * ψ + e) * n + (c * ψ + f)) / (ψ * √5)) * ψ ^ n := by
  simp only [seqQuad_apply]
  push_cast
  rw [binet_comb ((a : ℝ) * n ^ 2 + b * n + c) ((d : ℝ) * n ^ 2 + e * n + f) n]
  ring

/-- Value of `seqQuad a b c d e f` at `n = 0`. -/
theorem seqQuad_zero (a b c d e f : ℚ) : seqQuad a b c d e f 0 = f := by
  simp [seqQuad_apply]

/-- Value of `seqQuad a b c d e f` at `n = 1`. -/
theorem seqQuad_one (a b c d e f : ℚ) : seqQuad a b c d e f 1 = a + b + c := by
  simp [seqQuad_apply]

/-- Value of `seqQuad a b c d e f` at `n = 2`. -/
theorem seqQuad_two (a b c d e f : ℚ) :
    seqQuad a b c d e f 2 = 4 * a + 2 * b + c + 4 * d + 2 * e + f := by
  simp [seqQuad_apply]
  ring

/-- Value of `seqQuad a b c d e f` at `n = 3`. -/
theorem seqQuad_three (a b c d e f : ℚ) :
    seqQuad a b c d e f 3 = 18 * a + 6 * b + 2 * c + 9 * d + 3 * e + f := by
  simp only [seqQuad_apply]
  norm_num [Int.fib]
  ring

/-- Value of `seqQuad a b c d e f` at `n = 4`. -/
theorem seqQuad_four (a b c d e f : ℚ) :
    seqQuad a b c d e f 4 = 48 * a + 12 * b + 3 * c + 32 * d + 8 * e + 2 * f := by
  simp only [seqQuad_apply]
  norm_num [Int.fib]
  ring

/-- Value of `seqQuad a b c d e f` at `n = 5`. -/
theorem seqQuad_five (a b c d e f : ℚ) :
    seqQuad a b c d e f 5 = 125 * a + 25 * b + 5 * c + 75 * d + 15 * e + 3 * f := by
  simp only [seqQuad_apply]
  norm_num [Int.fib]
  ring

/-- Factorization of `(X ^ 2 - X - 1) ^ 3` over `ℝ` in terms of `φ` and `ψ`. -/
theorem charPoly_order6_roots :
    (X - C φ) ^ 3 * (X - C ψ) ^ 3 = (X ^ 2 - X - 1) ^ 3 := by
  calc
    (X - C φ) ^ 3 * (X - C ψ) ^ 3 = ((X - C φ) * (X - C ψ)) ^ 3 := by ring
    _ = (X ^ 2 - X - 1) ^ 3 := by rw [charPoly_quad_roots]

/-- Expanded sixth-order characteristic polynomial `(X ^ 2 - X - 1) ^ 3` over `ℚ`. -/
theorem charPoly_order6_eq :
    (X ^ 2 - X - 1 : ℚ[X]) ^ 3 = X ^ 6 - 3 * X ^ 5 + 5 * X ^ 3 - 3 * X - 1 := by
  ring

/-- Expanded sixth-order characteristic polynomial `(X - C φ) ^ 3 * (X - C ψ) ^ 3` over `ℝ`. -/
private theorem charPoly_order6_real_eq :
    (X - C φ) ^ 3 * (X - C ψ) ^ 3 = X ^ 6 - 3 * X ^ 5 + 5 * X ^ 3 - 3 * X - 1 := by
  rw [charPoly_order6_roots]
  ring

/-- Sixth-order constant-coefficient linear recurrence satisfied by `seqQuad a b c d e f`. -/
theorem seqQuad_recurrence (a b c d e f : ℚ) (n : ℤ) :
    seqQuad a b c d e f n =
      3 * seqQuad a b c d e f (n - 1) - 5 * seqQuad a b c d e f (n - 3) +
        3 * seqQuad a b c d e f (n - 5) + seqQuad a b c d e f (n - 6) := by
  obtain ⟨h5, h4, h3, h2, h1, h0⟩ := fib_expand6 n
  simp only [seqQuad_apply]
  rw [show n - 1 - 1 = n - 2 from by omega,
    show n - 3 - 1 = n - 4 from by omega,
    show n - 5 - 1 = n - 6 from by omega,
    show n - 6 - 1 = n - 7 from by omega,
    h0, h1, h2, h3, h4, h5]
  push_cast
  ring

private lemma seqQuad_init_iff (a b c d e f : ℚ) :
    (∃ m₀ m₁ m₂ m₃ m₄ m₅ : ℤ,
      seqQuad a b c d e f 0 = m₀ ∧ seqQuad a b c d e f 1 = m₁ ∧
      seqQuad a b c d e f 2 = m₂ ∧ seqQuad a b c d e f 3 = m₃ ∧
      seqQuad a b c d e f 4 = m₄ ∧ seqQuad a b c d e f 5 = m₅) ↔
    (∃ f₀ : ℤ, f = f₀) ∧ ∃ z₁ z₂ z₃ z₄ z₅ : ℤ,
      a = (-z₁ + 3 * z₂ + z₃ - 3 * z₄ + z₅) / 10 ∧
      b = (-5 * z₁ - 75 * z₂ + 15 * z₃ + 45 * z₄ - 17 * z₅) / 50 ∧
      c = (30 * z₁ + 30 * z₂ - 10 * z₃ - 15 * z₄ + 6 * z₅) / 25 ∧
      d = (3 * z₁ - 4 * z₂ - 3 * z₃ + 4 * z₄ - z₅) / 10 ∧
      e = (-45 * z₁ + 80 * z₂ + 15 * z₃ - 40 * z₄ + 11 * z₅) / 50 := by
  constructor
  · rintro ⟨m₀, m₁, m₂, m₃, m₄, m₅, h0, h1, h2, h3, h4, h5⟩
    rw [seqQuad_zero] at h0
    rw [seqQuad_one] at h1
    rw [seqQuad_two] at h2
    rw [seqQuad_three] at h3
    rw [seqQuad_four] at h4
    rw [seqQuad_five] at h5
    refine ⟨⟨m₀, h0⟩, m₁, m₂ - m₀, m₃ - m₀, m₄ - 2 * m₀, m₅ - 3 * m₀,
      ?_, ?_, ?_, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
  · rintro ⟨⟨f₀, rfl⟩, z₁, z₂, z₃, z₄, z₅, ha, hb, hc, hd, he⟩
    refine ⟨f₀, z₁, z₂ + f₀, z₃ + f₀, z₄ + 2 * f₀, z₅ + 3 * f₀,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [seqQuad_zero]
    · rw [seqQuad_one, ha, hb, hc]; ring
    · rw [seqQuad_two, ha, hb, hc, hd, he]; push_cast; ring
    · rw [seqQuad_three, ha, hb, hc, hd, he]; push_cast; ring
    · rw [seqQuad_four, ha, hb, hc, hd, he]; push_cast; ring
    · rw [seqQuad_five, ha, hb, hc, hd, he]; push_cast; ring

/-- Integrality characterization for `seqQuad a b c d e f` over `ℤ`: the sequence takes
integer values for all `n : ℤ` if and only if `f ∈ ℤ` and `a, b, c, d, e` are given by the
linear parameterization in five integers `z₁, z₂, z₃, z₄, z₅`. -/
theorem theorem2 :
    ∀ a b c d e f : ℚ,
      (∀ n : ℤ, ∃ m : ℤ, seqQuad a b c d e f n = m) ↔
      (∃ f₀ : ℤ, f = f₀) ∧ ∃ z₁ z₂ z₃ z₄ z₅ : ℤ,
        a = (-z₁ + 3 * z₂ + z₃ - 3 * z₄ + z₅) / 10 ∧
        b = (-5 * z₁ - 75 * z₂ + 15 * z₃ + 45 * z₄ - 17 * z₅) / 50 ∧
        c = (30 * z₁ + 30 * z₂ - 10 * z₃ - 15 * z₄ + 6 * z₅) / 25 ∧
        d = (3 * z₁ - 4 * z₂ - 3 * z₃ + 4 * z₄ - z₅) / 10 ∧
        e = (-45 * z₁ + 80 * z₂ + 15 * z₃ - 40 * z₄ + 11 * z₅) / 50 := by
  intro a b c d e f
  rw [← seqQuad_init_iff]
  constructor
  · intro h
    exact ⟨(h 0).choose, (h 1).choose, (h 2).choose, (h 3).choose, (h 4).choose, (h 5).choose,
      (h 0).choose_spec, (h 1).choose_spec, (h 2).choose_spec,
      (h 3).choose_spec, (h 4).choose_spec, (h 5).choose_spec⟩
  · intro hinit
    exact int_prop_order6 (seqQuad a b c d e f) 3 0 (-5) 0 3 1 (by decide)
      (fun n => by rw [seqQuad_recurrence]; ring) hinit

/-- Integrality characterization for `seqQuad a b c d e f` over `ℕ`. -/
theorem theorem2_nat :
    ∀ a b c d e f : ℚ,
      (∀ n : ℕ, ∃ m : ℤ, seqQuad a b c d e f (n : ℤ) = m) ↔
      (∃ f₀ : ℤ, f = f₀) ∧ ∃ z₁ z₂ z₃ z₄ z₅ : ℤ,
        a = (-z₁ + 3 * z₂ + z₃ - 3 * z₄ + z₅) / 10 ∧
        b = (-5 * z₁ - 75 * z₂ + 15 * z₃ + 45 * z₄ - 17 * z₅) / 50 ∧
        c = (30 * z₁ + 30 * z₂ - 10 * z₃ - 15 * z₄ + 6 * z₅) / 25 ∧
        d = (3 * z₁ - 4 * z₂ - 3 * z₃ + 4 * z₄ - z₅) / 10 ∧
        e = (-45 * z₁ + 80 * z₂ + 15 * z₃ - 40 * z₄ + 11 * z₅) / 50 := by
  intro a b c d e f
  constructor
  · intro h
    rw [← seqQuad_init_iff]
    exact ⟨(h 0).choose, (h 1).choose, (h 2).choose, (h 3).choose, (h 4).choose, (h 5).choose,
      (h 0).choose_spec, (h 1).choose_spec, (h 2).choose_spec,
      (h 3).choose_spec, (h 4).choose_spec, (h 5).choose_spec⟩
  · intro h n
    exact (theorem2 a b c d e f).mpr h n

/-- Worked example for the quadratic-quadratic case (`f₀ = 0`, `z₁ = 0`, `z₂ = 1`, `z₃ = 4`,
`z₄ = 12`, `z₅ = 31`), yielding `w_n = ((5 n^2 - n - 4) / 25) F_n + ((5 n^2 + n) / 50) F_{n - 1}`
(OEIS A129707). -/
theorem example_section222 :
    (1 / 5 : ℚ) ≠ 0 ∧ (1 / 10 : ℚ) ≠ 0 ∧
      ∀ n : ℤ, ∃ m : ℤ, seqQuad (1 / 5) (-1 / 25) (-4 / 25) (1 / 10) (1 / 50) 0 n = m := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact (theorem2 (1 / 5) (-1 / 25) (-4 / 25) (1 / 10) (1 / 50) 0).mpr
    ⟨⟨0, rfl⟩, 0, 1, 4, 12, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Section 2.2.3: Quadratic-Linear Polynomial Coefficients -/

/-- The sequence `w_n = (a n^2 + b n + c) F_n + (d n + e) F_{n - 1}` with rational
coefficients `a, b, c, d, e : ℚ`. -/
def seqQuadLin (a b c d e : ℚ) (n : ℤ) : ℚ :=
  (a * n ^ 2 + b * n + c) * Int.fib n + (d * n + e) * Int.fib (n - 1)

/-- Definitional unfolding lemma for `seqQuadLin`. -/
theorem seqQuadLin_def (a b c d e : ℚ) (n : ℤ) :
    seqQuadLin a b c d e n =
      (a * n ^ 2 + b * n + c) * Int.fib n + (d * n + e) * Int.fib (n - 1) :=
  rfl

/-- Simp and grind normal form for `seqQuadLin`. -/
@[simp, grind =]
theorem seqQuadLin_apply (a b c d e : ℚ) (n : ℤ) :
    seqQuadLin a b c d e n =
      (a * n ^ 2 + b * n + c) * Int.fib n + (d * n + e) * Int.fib (n - 1) :=
  rfl

/-- Embedding of `seqQuadLin` into `seqQuad` with vanishing quadratic coefficient on `F_{n - 1}`. -/
theorem seqQuadLin_eq_seqQuad (a b c d e : ℚ) (n : ℤ) :
    seqQuadLin a b c d e n = seqQuad a b c 0 d e n := by
  simp [seqQuadLin_apply, seqQuad_apply]

/-- Binet-type exponential representation of `seqQuadLin a b c d e n` over `ℝ`. -/
theorem seqQuadLin_binet (a b c d e : ℚ) (n : ℤ) :
    (seqQuadLin a b c d e n : ℝ) =
      ((a * φ * n ^ 2 + (b * φ + d) * n + (c * φ + e)) / (φ * √5)) * φ ^ n -
        ((a * ψ * n ^ 2 + (b * ψ + d) * n + (c * ψ + e)) / (ψ * √5)) * ψ ^ n := by
  simp only [seqQuadLin_apply]
  push_cast
  rw [binet_comb ((a : ℝ) * n ^ 2 + b * n + c) ((d : ℝ) * n + e) n]
  ring

/-- Value of `seqQuadLin a b c d e` at `n = 0`. -/
theorem seqQuadLin_zero (a b c d e : ℚ) : seqQuadLin a b c d e 0 = e := by
  simp [seqQuadLin_apply]

/-- Value of `seqQuadLin a b c d e` at `n = 1`. -/
theorem seqQuadLin_one (a b c d e : ℚ) : seqQuadLin a b c d e 1 = a + b + c := by
  simp [seqQuadLin_apply]

/-- Value of `seqQuadLin a b c d e` at `n = 2`. -/
theorem seqQuadLin_two (a b c d e : ℚ) :
    seqQuadLin a b c d e 2 = 4 * a + 2 * b + c + 2 * d + e := by
  simp [seqQuadLin_apply]
  ring

/-- Value of `seqQuadLin a b c d e` at `n = 3`. -/
theorem seqQuadLin_three (a b c d e : ℚ) :
    seqQuadLin a b c d e 3 = 18 * a + 6 * b + 2 * c + 3 * d + e := by
  simp only [seqQuadLin_apply]
  norm_num [Int.fib]
  ring

/-- Value of `seqQuadLin a b c d e` at `n = 4`. -/
theorem seqQuadLin_four (a b c d e : ℚ) :
    seqQuadLin a b c d e 4 = 48 * a + 12 * b + 3 * c + 8 * d + 2 * e := by
  simp only [seqQuadLin_apply]
  norm_num [Int.fib]
  ring

/-- Sixth-order constant-coefficient linear recurrence satisfied by `seqQuadLin a b c d e`. -/
theorem seqQuadLin_recurrence (a b c d e : ℚ) (n : ℤ) :
    seqQuadLin a b c d e n =
      3 * seqQuadLin a b c d e (n - 1) - 5 * seqQuadLin a b c d e (n - 3) +
        3 * seqQuadLin a b c d e (n - 5) + seqQuadLin a b c d e (n - 6) := by
  simpa [seqQuadLin_eq_seqQuad] using seqQuad_recurrence a b c 0 d e n

private lemma seqQuadLin_init_iff (a b c d e : ℚ) :
    (∃ m₀ m₁ m₂ m₃ m₄ : ℤ,
      seqQuadLin a b c d e 0 = m₀ ∧ seqQuadLin a b c d e 1 = m₁ ∧
      seqQuadLin a b c d e 2 = m₂ ∧ seqQuadLin a b c d e 3 = m₃ ∧
      seqQuadLin a b c d e 4 = m₄) ↔
    (∃ e₀ : ℤ, e = e₀) ∧ ∃ z₁ z₂ z₃ z₄ : ℤ,
      a = (2 * z₁ - z₂ - 2 * z₃ + z₄) / 10 ∧
      b = (-56 * z₁ - 7 * z₂ + 66 * z₃ - 23 * z₄) / 50 ∧
      c = (48 * z₁ + 6 * z₂ - 28 * z₃ + 9 * z₄) / 25 ∧
      d = (-6 * z₁ + 18 * z₂ - 9 * z₃ + 2 * z₄) / 25 := by
  constructor
  · rintro ⟨m₀, m₁, m₂, m₃, m₄, h0, h1, h2, h3, h4⟩
    rw [seqQuadLin_zero] at h0
    rw [seqQuadLin_one] at h1
    rw [seqQuadLin_two] at h2
    rw [seqQuadLin_three] at h3
    rw [seqQuadLin_four] at h4
    refine ⟨⟨m₀, h0⟩, m₁, m₂ - m₀, m₃ - m₀, m₄ - 2 * m₀, ?_, ?_, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
    · push_cast; linarith
  · rintro ⟨⟨e₀, rfl⟩, z₁, z₂, z₃, z₄, ha, hb, hc, hd⟩
    refine ⟨e₀, z₁, z₂ + e₀, z₃ + e₀, z₄ + 2 * e₀, ?_, ?_, ?_, ?_, ?_⟩
    · rw [seqQuadLin_zero]
    · rw [seqQuadLin_one, ha, hb, hc]; ring
    · rw [seqQuadLin_two, ha, hb, hc, hd]; push_cast; ring
    · rw [seqQuadLin_three, ha, hb, hc, hd]; push_cast; ring
    · rw [seqQuadLin_four, ha, hb, hc, hd]; push_cast; ring

/-- Integrality characterization for `seqQuadLin a b c d e` over `ℤ`: the sequence takes
integer values for all `n : ℤ` if and only if `e ∈ ℤ` and `a, b, c, d` are given by the
linear parameterization in four integers `z₁, z₂, z₃, z₄`. -/
theorem theorem3 :
    ∀ a b c d e : ℚ,
      (∀ n : ℤ, ∃ m : ℤ, seqQuadLin a b c d e n = m) ↔
      (∃ e₀ : ℤ, e = e₀) ∧ ∃ z₁ z₂ z₃ z₄ : ℤ,
        a = (2 * z₁ - z₂ - 2 * z₃ + z₄) / 10 ∧
        b = (-56 * z₁ - 7 * z₂ + 66 * z₃ - 23 * z₄) / 50 ∧
        c = (48 * z₁ + 6 * z₂ - 28 * z₃ + 9 * z₄) / 25 ∧
        d = (-6 * z₁ + 18 * z₂ - 9 * z₃ + 2 * z₄) / 25 := by
  intro a b c d e
  constructor
  · intro h
    rw [← seqQuadLin_init_iff]
    exact ⟨(h 0).choose, (h 1).choose, (h 2).choose, (h 3).choose, (h 4).choose,
      (h 0).choose_spec, (h 1).choose_spec, (h 2).choose_spec,
      (h 3).choose_spec, (h 4).choose_spec⟩
  · intro h
    obtain ⟨m₀, m₁, m₂, m₃, m₄, h0, h1, h2, h3, h4⟩ := (seqQuadLin_init_iff a b c d e).mpr h
    obtain ⟨⟨e₀, rfl⟩, z₁, z₂, z₃, z₄, ha, hb, hc, hd⟩ := h
    have h5 : seqQuadLin a b c d e₀ 5 =
        ((3 * z₁ - 4 * z₂ - 3 * z₃ + 4 * z₄ + 3 * e₀ : ℤ) : ℚ) := by
      simp only [seqQuadLin_apply, ha, hb, hc, hd]
      norm_num [Int.fib]
      ring
    exact int_prop_order6 (seqQuadLin a b c d e₀) 3 0 (-5) 0 3 1 (by decide)
      (fun n => by rw [seqQuadLin_recurrence]; ring)
      ⟨m₀, m₁, m₂, m₃, m₄, 3 * z₁ - 4 * z₂ - 3 * z₃ + 4 * z₄ + 3 * e₀,
        h0, h1, h2, h3, h4, h5⟩

/-- Integrality characterization for `seqQuadLin a b c d e` over `ℕ`. -/
theorem theorem3_nat :
    ∀ a b c d e : ℚ,
      (∀ n : ℕ, ∃ m : ℤ, seqQuadLin a b c d e (n : ℤ) = m) ↔
      (∃ e₀ : ℤ, e = e₀) ∧ ∃ z₁ z₂ z₃ z₄ : ℤ,
        a = (2 * z₁ - z₂ - 2 * z₃ + z₄) / 10 ∧
        b = (-56 * z₁ - 7 * z₂ + 66 * z₃ - 23 * z₄) / 50 ∧
        c = (48 * z₁ + 6 * z₂ - 28 * z₃ + 9 * z₄) / 25 ∧
        d = (-6 * z₁ + 18 * z₂ - 9 * z₃ + 2 * z₄) / 25 := by
  intro a b c d e
  constructor
  · intro h
    rw [← seqQuadLin_init_iff]
    exact ⟨(h 0).choose, (h 1).choose, (h 2).choose, (h 3).choose, (h 4).choose,
      (h 0).choose_spec, (h 1).choose_spec, (h 2).choose_spec,
      (h 3).choose_spec, (h 4).choose_spec⟩
  · intro h n
    exact (theorem3 a b c d e).mpr h n

/-- Worked example for the quadratic-linear case (`e₀ = 1`, `z₁ = 1`, `z₂ = 1`, `z₃ = 1`,
`z₄ = 2`), yielding `w_n = ((5 n^2 - 43 n + 88) / 50) F_n + ((14 n + 50) / 50) F_{n - 1}` with
initial terms `(1, 1, 2, 2, 4, 7, 15, 32, 69, 146, 303)`. -/
theorem example_section223 :
    (1 / 10 : ℚ) ≠ 0 ∧ (7 / 25 : ℚ) ≠ 0 ∧
      (∀ n : ℤ, ∃ m : ℤ, seqQuadLin (1 / 10) (-43 / 50) (44 / 25) (7 / 25) 1 n = m) ∧
      seqQuadLin (1 / 10) (-43 / 50) (44 / 25) (7 / 25) 1 0 = 1 ∧
      seqQuadLin (1 / 10) (-43 / 50) (44 / 25) (7 / 25) 1 1 = 1 ∧
      seqQuadLin (1 / 10) (-43 / 50) (44 / 25) (7 / 25) 1 2 = 2 ∧
      seqQuadLin (1 / 10) (-43 / 50) (44 / 25) (7 / 25) 1 3 = 2 ∧
      seqQuadLin (1 / 10) (-43 / 50) (44 / 25) (7 / 25) 1 4 = 4 ∧
      seqQuadLin (1 / 10) (-43 / 50) (44 / 25) (7 / 25) 1 5 = 7 ∧
      seqQuadLin (1 / 10) (-43 / 50) (44 / 25) (7 / 25) 1 6 = 15 ∧
      seqQuadLin (1 / 10) (-43 / 50) (44 / 25) (7 / 25) 1 7 = 32 ∧
      seqQuadLin (1 / 10) (-43 / 50) (44 / 25) (7 / 25) 1 8 = 69 ∧
      seqQuadLin (1 / 10) (-43 / 50) (44 / 25) (7 / 25) 1 9 = 146 ∧
      seqQuadLin (1 / 10) (-43 / 50) (44 / 25) (7 / 25) 1 10 = 303 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (theorem3 (1 / 10) (-43 / 50) (44 / 25) (7 / 25) 1).mpr
      ⟨⟨1, rfl⟩, 1, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  all_goals norm_num [seqQuadLin_apply, Int.fib]

end Papers.arxiv_2403_15053
