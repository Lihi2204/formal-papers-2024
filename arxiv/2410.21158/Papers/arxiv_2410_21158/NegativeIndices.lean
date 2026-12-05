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

public import Papers.arxiv_2410_21158.PropositionOne
public import Papers.arxiv_2410_21158.PerturbationDegree

/-!
# Negative-Index Laurent Degree Bounds and Non-Power Criterion (`arXiv:2410.21158`)

Formalization under standard Lean axioms of the negative-index extension (`a < 0`, `1 ≤ b`,
`a + b ≠ 0`, `a ≠ -2 * b`, `b ≠ -2 * a`, odd `a^2 + a*b + b^2`) of Louboutin's polynomial
criterion and Proposition 1 for Jinwoo Choi and Dohyeong Kim, *On a weak form of Ennola's conjecture
about certain cubic number fields* (`arXiv:2410.21158`, *Research in Number Theory*, 2025, DOI
`10.1007/s40993-025-00627-9`).

For `a = -u` (`u ≥ 1`, `b ≥ 1`, `u ≠ b`), the exponents `{-a, -b, a + b} = {u, -b, b - u}` split
into Regime II (`b < u`, `d₁ = b`, `d₂ = u - b`) and Regime III (`u < b`, `d₁ = u`, `d₂ = b - u`).
Across the three parity classes, the unperturbed evaluation has exact degree `-negN a b = -(min d₁
d₂)^2`, weighted degree at most `negM a b`, and `negM a b + negN a b = a^2 + a*b + b^2`, yielding
exact perturbed degree `-negN a b` for every `m ≥ a^2 + a*b + b^2`.

## Main declarations

- `Ennola.negF`, `Ennola.negF_def`, `Ennola.negM`, `Ennola.negM_def`, `Ennola.negN`,
  `Ennola.negN_def`, `Ennola.negM_add_negN_eq`.
- `Ennola.negF_weightedDeg`, `Ennola.negG_degree_eq_of_ge`, `Ennola.not_isPow_of_neg_not_special`.

## Source correspondence

- `ennola_conjecture.tex`, `\section{Introduction}` (Theorem 1,
  lines 70--74) and `\section{Louboutin's conjectures}` (Proposition 1 / Conjecture 2, lines
  132--163): negative-`a` cases of Conjecture 2 and the non-power criterion used in Theorem 1.

## Formalization Notes

None. (Uses the repaired leading Laurent polynomial `Ennola.laurentR` from
`Papers.arxiv_2410_21158.NewtonPolynomials`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2410_21158

open MvPolynomial
open scoped LaurentPolynomial NumberField

namespace Ennola

/-! ### 1. Negative-Index Polynomials and Degree Parameters -/

section Definitions

private def regimeIIF (d₁ d₂ : ℕ) : MvPolynomial (Fin 2) ℤ :=
  if d₂ % 2 = 0 then
    -bind₁ ![X 1, X 0] (louboutinPoly d₁) - bind₁ ![X 1, X 0] (louboutinPoly d₂) +
      louboutinPoly (d₁ + d₂)
  else if d₁ % 2 = 1 then
    -bind₁ ![-X 1, -X 0] (louboutinPoly d₁) - bind₁ ![-X 1, -X 0] (louboutinPoly d₂) -
      bind₁ ![-X 0, -X 1] (louboutinPoly (d₁ + d₂))
  else
    -bind₁ ![-X 1, -X 0] (louboutinPoly d₁) - bind₁ ![-X 1, -X 0] (louboutinPoly d₂) +
      bind₁ ![-X 0, -X 1] (louboutinPoly (d₁ + d₂))

private def regimeIIIF (d₁ d₂ : ℕ) : MvPolynomial (Fin 2) ℤ :=
  if d₂ % 2 = 0 then
    -louboutinPoly d₁ - louboutinPoly d₂ + bind₁ ![X 1, X 0] (louboutinPoly (d₁ + d₂))
  else if d₁ % 2 = 1 then
    -bind₁ ![-X 0, -X 1] (louboutinPoly d₁) - bind₁ ![-X 0, -X 1] (louboutinPoly d₂) +
      bind₁ ![-X 1, -X 0] (louboutinPoly (d₁ + d₂))
  else
    bind₁ ![-X 0, -X 1] (louboutinPoly d₁) + bind₁ ![-X 0, -X 1] (louboutinPoly d₂) +
      bind₁ ![-X 1, -X 0] (louboutinPoly (d₁ + d₂))

/-- The negative-index bivariate integer polynomial `F_{a,b}(X, Y)` for `a < 0`, `b ≥ 1`,
`a + b ≠ 0`, splitting into Regime II (`b < (-a).toNat`, `d₁ = b`, `d₂ = u - b`) and Regime III
(`(-a).toNat < b`, `d₁ = u`, `d₂ = b - u`) across the three parity cases. -/
def negF (a : ℤ) (b : ℕ) : MvPolynomial (Fin 2) ℤ :=
  let u := (-a).toNat
  if b < u then
    if (u - b) % 2 = 0 then
      -bind₁ ![X 1, X 0] (louboutinPoly b) - bind₁ ![X 1, X 0] (louboutinPoly (u - b)) +
        louboutinPoly u
    else if b % 2 = 1 then
      -bind₁ ![-X 1, -X 0] (louboutinPoly b) - bind₁ ![-X 1, -X 0] (louboutinPoly (u - b)) -
        bind₁ ![-X 0, -X 1] (louboutinPoly u)
    else
      -bind₁ ![-X 1, -X 0] (louboutinPoly b) - bind₁ ![-X 1, -X 0] (louboutinPoly (u - b)) +
        bind₁ ![-X 0, -X 1] (louboutinPoly u)
  else
    if (b - u) % 2 = 0 then
      -louboutinPoly u - louboutinPoly (b - u) + bind₁ ![X 1, X 0] (louboutinPoly b)
    else if u % 2 = 1 then
      -bind₁ ![-X 0, -X 1] (louboutinPoly u) - bind₁ ![-X 0, -X 1] (louboutinPoly (b - u)) +
        bind₁ ![-X 1, -X 0] (louboutinPoly b)
    else
      bind₁ ![-X 0, -X 1] (louboutinPoly u) + bind₁ ![-X 0, -X 1] (louboutinPoly (b - u)) +
        bind₁ ![-X 1, -X 0] (louboutinPoly b)

/-- Definitional unfolding of `Ennola.negF`. -/
theorem negF_def (a : ℤ) (b : ℕ) :
    negF a b =
      let u := (-a).toNat
      if b < u then
        if (u - b) % 2 = 0 then
          -bind₁ ![X 1, X 0] (louboutinPoly b) - bind₁ ![X 1, X 0] (louboutinPoly (u - b)) +
            louboutinPoly u
        else if b % 2 = 1 then
          -bind₁ ![-X 1, -X 0] (louboutinPoly b) - bind₁ ![-X 1, -X 0] (louboutinPoly (u - b)) -
            bind₁ ![-X 0, -X 1] (louboutinPoly u)
        else
          -bind₁ ![-X 1, -X 0] (louboutinPoly b) - bind₁ ![-X 1, -X 0] (louboutinPoly (u - b)) +
            bind₁ ![-X 0, -X 1] (louboutinPoly u)
      else
        if (b - u) % 2 = 0 then
          -louboutinPoly u - louboutinPoly (b - u) + bind₁ ![X 1, X 0] (louboutinPoly b)
        else if u % 2 = 1 then
          -bind₁ ![-X 0, -X 1] (louboutinPoly u) - bind₁ ![-X 0, -X 1] (louboutinPoly (b - u)) +
            bind₁ ![-X 1, -X 0] (louboutinPoly b)
        else
          bind₁ ![-X 0, -X 1] (louboutinPoly u) + bind₁ ![-X 0, -X 1] (louboutinPoly (b - u)) +
            bind₁ ![-X 1, -X 0] (louboutinPoly b) := by
  rw [negF]

/-- Weighted-degree bound `M_{a,b}` for `Ennola.negF a b`: `u * max b (u - b)` when `b < u` and
`b * max u (b - u)` when `u ≤ b`, where `u = (-a).toNat`. -/
def negM (a : ℤ) (b : ℕ) : ℕ :=
  let u := (-a).toNat
  if b < u then u * max b (u - b) else b * max u (b - u)

/-- Definitional unfolding of `Ennola.negM`. -/
theorem negM_def (a : ℤ) (b : ℕ) :
    negM a b =
      let u := (-a).toNat
      if b < u then u * max b (u - b) else b * max u (b - u) := by
  rw [negM]

/-- Negative degree magnitude `N_{a,b}` of the Laurent polynomial associated to `Ennola.negF a b`:
`(min b (u - b))^2` when `b < u` and `(min u (b - u))^2` when `u ≤ b`, where `u = (-a).toNat`. -/
def negN (a : ℤ) (b : ℕ) : ℕ :=
  let u := (-a).toNat
  if b < u then (min b (u - b)) ^ 2 else (min u (b - u)) ^ 2

/-- Definitional unfolding of `Ennola.negN`. -/
theorem negN_def (a : ℤ) (b : ℕ) :
    negN a b =
      let u := (-a).toNat
      if b < u then (min b (u - b)) ^ 2 else (min u (b - u)) ^ 2 := by
  rw [negN]

private lemma negF_eq_regimeIIF {a : ℤ} {b : ℕ} (hbu : b < (-a).toNat) :
    negF a b = regimeIIF b ((-a).toNat - b) := by
  rw [negF_def, regimeIIF]; simp only [hbu, ↓reduceIte, Nat.add_sub_of_le hbu.le]

private lemma negF_eq_regimeIIIF {a : ℤ} {b : ℕ} (hub : (-a).toNat < b) :
    negF a b = regimeIIIF (-a).toNat (b - (-a).toNat) := by
  rw [negF_def, regimeIIIF]
  simp only [show ¬ (b < (-a).toNat) by omega, ↓reduceIte, Nat.add_sub_of_le hub.le]

/-- Identity `negM a b + negN a b = a^2 + a*b + b^2` for all `a < 0` and `b : ℕ`. -/
theorem negM_add_negN_eq {a : ℤ} {b : ℕ} (ha : a < 0) :
    (negM a b : ℤ) + (negN a b : ℤ) = a ^ 2 + a * (b : ℤ) + (b : ℤ) ^ 2 := by
  set u : ℕ := (-a).toNat
  have hau : a = -(u : ℤ) := by omega
  rw [negM_def, negN_def]
  change ((if b < u then u * max b (u - b) else b * max u (b - u) : ℕ) : ℤ) +
    ((if b < u then (min b (u - b)) ^ 2 else (min u (b - u)) ^ 2 : ℕ) : ℤ) = _
  rw [hau]
  by_cases hbu : b < u
  · simp only [hbu, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
    rcases le_total b (u - b) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, Nat.cast_sub hbu.le]; ring
    · rw [max_eq_left hle, min_eq_right hle, Nat.cast_sub hbu.le]; ring
  · have hub : u ≤ b := Nat.le_of_not_lt hbu
    simp only [hbu, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
    rcases le_total u (b - u) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle, Nat.cast_sub hub]; ring
    · rw [max_eq_left hle, min_eq_right hle, Nat.cast_sub hub]; ring

end Definitions

/-! ### 2. Weighted-Degree Bound for `negF` -/

section WeightedDeg

private lemma weightedDeg_neg' {F : MvPolynomial (Fin 2) ℤ} {dX dY M : ℤ}
    (hF : ∀ α ∈ F.support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M) :
    ∀ α ∈ (-F).support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M := fun α hα ↦
  hF α (mem_support_iff.mpr (by simpa [mem_support_iff] using hα))

private lemma weightedDeg_add' {F G : MvPolynomial (Fin 2) ℤ} {dX dY M : ℤ}
    (hF : ∀ α ∈ F.support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M)
    (hG : ∀ α ∈ G.support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M) :
    ∀ α ∈ (F + G).support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M := fun α hα ↦
  (Finset.mem_union.mp (support_add hα)).elim (hF α) (hG α)

private lemma weightedDeg_sub' {F G : MvPolynomial (Fin 2) ℤ} {dX dY M : ℤ}
    (hF : ∀ α ∈ F.support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M)
    (hG : ∀ α ∈ G.support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M) :
    ∀ α ∈ (F - G).support, (α 0 : ℤ) * dX + (α 1 : ℤ) * dY ≤ M := by
  rw [sub_eq_add_neg]; exact weightedDeg_add' hF (weightedDeg_neg' hG)

/-- Weighted-degree bound for `Ennola.negF a b` with weights `(maxExp a b, maxExp (-a) (-b))`,
bounded above by `Ennola.negM a b`. -/
theorem negF_weightedDeg {a : ℤ} {b : ℕ} (ha : a < 0) (hb : 1 ≤ b) (hab : a + (b : ℤ) ≠ 0) :
    ∀ α ∈ (negF a b).support,
      (α 0 : ℤ) * maxExp a b + (α 1 : ℤ) * maxExp (-a) (-(b : ℤ)) ≤ (negM a b : ℤ) := by
  set u : ℕ := (-a).toNat
  have hau : a = -(u : ℤ) := by omega
  by_cases hbu : b < u
  · set d₁ : ℕ := b; set d₂ : ℕ := u - b
    have hu_eq : d₁ + d₂ = u := Nat.add_sub_of_le hbu.le
    have hdX : maxExp a b = (u : ℤ) := by rw [maxExp_def, hau]; omega
    have hdY : maxExp (-a) (-(b : ℤ)) = ((max d₁ d₂ : ℕ) : ℤ) := by
      rw [maxExp_def, hau, Nat.cast_max]; omega
    have hM_eq : (negM a b : ℤ) = (u : ℤ) * ((max d₁ d₂ : ℕ) : ℤ) := by
      rw [negM_def]; simp only [show b < (-a).toNat from hbu, ↓reduceIte, Nat.cast_mul]; rfl
    have hP_le (k : ℕ) (hk : k ≤ max d₁ d₂) : ∀ α ∈ (louboutinPoly k).support,
        (α 0 : ℤ) * maxExp (-a) (-(b : ℤ)) + (α 1 : ℤ) * maxExp a b ≤ (negM a b : ℤ) :=
      fun α hα ↦ by
        have h := louboutinPoly_weightedDeg k (dX := maxExp (-a) (-(b : ℤ))) (dY := maxExp a b)
          (by rw [hdY]; omega) (by rw [hdX]; omega) (by rw [hdX, hdY, Nat.cast_max]; omega) α hα
        rw [hdX] at h ⊢; rw [hM_eq, mul_comm (u : ℤ)]
        exact h.trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hk) (Int.natCast_nonneg u))
    have hPu : ∀ α ∈ (louboutinPoly (d₁ + d₂)).support,
        (α 0 : ℤ) * maxExp a b + (α 1 : ℤ) * maxExp (-a) (-(b : ℤ)) ≤ (negM a b : ℤ) :=
      fun α hα ↦ (louboutinPoly_weightedDeg (d₁ + d₂) (dX := maxExp a b)
        (dY := maxExp (-a) (-(b : ℤ))) (by rw [hdX]; omega) (by rw [hdY]; omega)
        (by rw [hdX, hdY, Nat.cast_max]; omega) α hα).trans_eq (by rw [hdY, hM_eq, hu_eq])
    rw [negF_eq_regimeIIF hbu, regimeIIF]; split_ifs
    · exact weightedDeg_add' (weightedDeg_sub'
        (weightedDeg_neg' (bind₁_swap_weightedDeg (hP_le d₁ (le_max_left _ _))))
        (bind₁_swap_weightedDeg (hP_le d₂ (le_max_right _ _)))) hPu
    · exact weightedDeg_sub' (weightedDeg_sub'
        (weightedDeg_neg' (bind₁_neg_swap_weightedDeg (hP_le d₁ (le_max_left _ _))))
        (bind₁_neg_swap_weightedDeg (hP_le d₂ (le_max_right _ _)))) (bind₁_neg_weightedDeg hPu)
    · exact weightedDeg_add' (weightedDeg_sub'
        (weightedDeg_neg' (bind₁_neg_swap_weightedDeg (hP_le d₁ (le_max_left _ _))))
        (bind₁_neg_swap_weightedDeg (hP_le d₂ (le_max_right _ _)))) (bind₁_neg_weightedDeg hPu)
  · have hub : u < b := by omega
    set d₁ : ℕ := u; set d₂ : ℕ := b - u
    have hb_eq : d₁ + d₂ = b := Nat.add_sub_of_le hub.le
    have hdX : maxExp a b = ((max d₁ d₂ : ℕ) : ℤ) := by
      rw [maxExp_def, hau, Nat.cast_max]; omega
    have hdY : maxExp (-a) (-(b : ℤ)) = (b : ℤ) := by rw [maxExp_def, hau]; omega
    have hM_eq : (negM a b : ℤ) = (b : ℤ) * ((max d₁ d₂ : ℕ) : ℤ) := by
      rw [negM_def]; simp only [show ¬ (b < (-a).toNat) from hbu, ↓reduceIte, Nat.cast_mul]; rfl
    have hP_le (k : ℕ) (hk : k ≤ max d₁ d₂) : ∀ α ∈ (louboutinPoly k).support,
        (α 0 : ℤ) * maxExp a b + (α 1 : ℤ) * maxExp (-a) (-(b : ℤ)) ≤ (negM a b : ℤ) :=
      fun α hα ↦ by
        have h := louboutinPoly_weightedDeg k (dX := maxExp a b) (dY := maxExp (-a) (-(b : ℤ)))
          (by rw [hdX]; omega) (by rw [hdY]; omega) (by rw [hdX, hdY, Nat.cast_max]; omega) α hα
        rw [hdY] at h ⊢; rw [hM_eq, mul_comm (b : ℤ)]
        exact h.trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hk) (Int.natCast_nonneg b))
    have hPb : ∀ α ∈ (louboutinPoly (d₁ + d₂)).support,
        (α 0 : ℤ) * maxExp (-a) (-(b : ℤ)) + (α 1 : ℤ) * maxExp a b ≤ (negM a b : ℤ) :=
      fun α hα ↦ (louboutinPoly_weightedDeg (d₁ + d₂) (dX := maxExp (-a) (-(b : ℤ)))
        (dY := maxExp a b) (by rw [hdY]; omega) (by rw [hdX]; omega)
        (by rw [hdX, hdY, Nat.cast_max]; omega) α hα).trans_eq (by rw [hdX, hM_eq, hb_eq])
    rw [negF_eq_regimeIIIF hub, regimeIIIF]; split_ifs
    · exact weightedDeg_add' (weightedDeg_sub' (weightedDeg_neg' (hP_le d₁ (le_max_left _ _)))
        (hP_le d₂ (le_max_right _ _))) (bind₁_swap_weightedDeg hPb)
    · exact weightedDeg_add' (weightedDeg_sub'
        (weightedDeg_neg' (bind₁_neg_weightedDeg (hP_le d₁ (le_max_left _ _))))
        (bind₁_neg_weightedDeg (hP_le d₂ (le_max_right _ _)))) (bind₁_neg_swap_weightedDeg hPb)
    · exact weightedDeg_add' (weightedDeg_add'
        (bind₁_neg_weightedDeg (hP_le d₁ (le_max_left _ _)))
        (bind₁_neg_weightedDeg (hP_le d₂ (le_max_right _ _)))) (bind₁_neg_swap_weightedDeg hPb)

end WeightedDeg

/-! ### 3. Laurent Helpers and Unified Perturbation Degree Lemma -/

section UnifiedPerturbation

private lemma laurent_coeff_C_mul_T (r : ℚ) (n k : ℤ) :
    (LaurentPolynomial.C r * LaurentPolynomial.T n : ℚ[T;T⁻¹]).coeff k =
      if n = k then r else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma laurent_degree_C_mul_T_le (r : ℚ) (n d : ℤ) (h : n ≤ d) :
    (LaurentPolynomial.C r * LaurentPolynomial.T n : ℚ[T;T⁻¹]).degree ≤ (d : WithBot ℤ) :=
  laurent_degree_C_mul_le r ((LaurentPolynomial.degree_T n).le.trans (WithBot.coe_le_coe.mpr h))

private lemma laurent_coeff_add (f g : ℚ[T;T⁻¹]) (k : ℤ) :
    (f + g).coeff k = f.coeff k + g.coeff k := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private lemma laurent_coeff_C_mul' (r : ℚ) (f : ℚ[T;T⁻¹]) (k : ℤ) :
    (LaurentPolynomial.C r * f).coeff k = r * f.coeff k := by
  rw [← LaurentPolynomial.smul_eq_C_mul]; rfl

private lemma laurent_degree_three_terms_le (s₁ s₂ s₃ : ℚ) (e₁ e₂ e₃ d : ℤ)
    (h₁ : e₁ ≤ d) (h₂ : e₂ ≤ d) (h₃ : e₃ ≤ d) :
    (LaurentPolynomial.C s₁ * LaurentPolynomial.T e₁ +
      LaurentPolynomial.C s₂ * LaurentPolynomial.T e₂ +
      LaurentPolynomial.C s₃ * LaurentPolynomial.T e₃).degree ≤ (d : WithBot ℤ) :=
  laurent_degree_add_le
    (laurent_degree_add_le (laurent_degree_C_mul_T_le s₁ e₁ d h₁)
      (laurent_degree_C_mul_T_le s₂ e₂ d h₂))
    (laurent_degree_C_mul_T_le s₃ e₃ d h₃)

private lemma laurent_coeff_three_terms (s₁ s₂ s₃ : ℚ) (e₁ e₂ e₃ k : ℤ) :
    (LaurentPolynomial.C s₁ * LaurentPolynomial.T e₁ +
      LaurentPolynomial.C s₂ * LaurentPolynomial.T e₂ +
      LaurentPolynomial.C s₃ * LaurentPolynomial.T e₃).coeff k =
      (if e₁ = k then s₁ else 0) + (if e₂ = k then s₂ else 0) + (if e₃ = k then s₃ else 0) := by
  rw [laurent_coeff_add, laurent_coeff_add, laurent_coeff_C_mul_T, laurent_coeff_C_mul_T,
    laurent_coeff_C_mul_T]

private lemma aeval_bind₁_swap (p : MvPolynomial (Fin 2) ℤ) (x y : ℚ[T;T⁻¹]) :
    aeval ![x, y] (bind₁ ![(X 1 : MvPolynomial (Fin 2) ℤ), X 0] p) = aeval ![y, x] p := by
  rw [aeval_bind₁, show (fun i : Fin 2 ↦ aeval ![x, y] (![(X 1 : MvPolynomial (Fin 2) ℤ), X 0] i)) =
    ![y, x] by funext i; fin_cases i <;> simp]

private lemma aeval_bind₁_neg (p : MvPolynomial (Fin 2) ℤ) (x y : ℚ[T;T⁻¹]) :
    aeval ![x, y] (bind₁ ![(-X 0 : MvPolynomial (Fin 2) ℤ), -X 1] p) = aeval ![-x, -y] p := by
  rw [aeval_bind₁,
    show (fun i : Fin 2 ↦ aeval ![x, y] (![(-X 0 : MvPolynomial (Fin 2) ℤ), -X 1] i)) =
      ![-x, -y] by funext i; fin_cases i <;> simp]

private lemma aeval_bind₁_neg_swap (p : MvPolynomial (Fin 2) ℤ) (x y : ℚ[T;T⁻¹]) :
    aeval ![x, y] (bind₁ ![(-X 1 : MvPolynomial (Fin 2) ℤ), -X 0] p) = aeval ![-y, -x] p := by
  rw [aeval_bind₁,
    show (fun i : Fin 2 ↦ aeval ![x, y] (![(-X 1 : MvPolynomial (Fin 2) ℤ), -X 0] i)) =
      ![-y, -x] by funext i; fin_cases i <;> simp]

private lemma scale_C_mul_T (m : ℕ) (r : ℚ) (n : ℤ) :
    LaurentPolynomial.C ((m : ℚ)⁻¹) * LaurentPolynomial.T (-(m : ℤ)) *
        (LaurentPolynomial.C r * LaurentPolynomial.T n) =
      LaurentPolynomial.C (r / (m : ℚ)) * LaurentPolynomial.T (n - (m : ℤ)) := by
  calc LaurentPolynomial.C ((m : ℚ)⁻¹) * LaurentPolynomial.T (-(m : ℤ)) *
        (LaurentPolynomial.C r * LaurentPolynomial.T n)
      = (LaurentPolynomial.C ((m : ℚ)⁻¹) * LaurentPolynomial.C r) *
          (LaurentPolynomial.T (-(m : ℤ)) * LaurentPolynomial.T n) := by ring
    _ = LaurentPolynomial.C (r / (m : ℚ)) * LaurentPolynomial.T (n - (m : ℤ)) := by
        rw [← map_mul, ← LaurentPolynomial.T_add, mul_comm ((m : ℚ)⁻¹) r, ← div_eq_mul_inv,
          show -(m : ℤ) + n = n - (m : ℤ) by ring]

private lemma neg_one_zpow_neg_nat (d : ℕ) : (-1 : ℚ) ^ (-(d : ℤ)) = (-1 : ℚ) ^ d := by
  rw [zpow_neg, zpow_natCast]
  rcases Nat.even_or_odd d with he | ho
  · rw [he.neg_one_pow, inv_one]
  · rw [ho.neg_one_pow, inv_neg, inv_one]

/-- Unified exact-degree computation for all six negative-index subcases (Regimes II and III,
all three parity classes). Evaluates the unperturbed combination via
`aeval_louboutinPoly_three_terms` and extracts the first-order perturbation at degree `M - m` via
`aeval_louboutinPoly_perturbation_coeff`. -/
private lemma comb_degree_eq {A₀ B₀ δA δB : ℚ[T;T⁻¹]}
    {d₁ d₂ m : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hne : d₁ ≠ d₂)
    (hm : (d₁ : ℤ) ^ 2 + (d₁ : ℤ) * (d₂ : ℤ) + (d₂ : ℤ) ^ 2 ≤ (m : ℤ))
    (ε s_u s₁ s₂ c₁ c₂ c₃ : ℚ)
    (hs_u : s_u ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hprod : s_u * s₁ * s₂ = 1)
    (hA₀ : LaurentPolynomial.C ε * A₀ =
      LaurentPolynomial.C s_u * LaurentPolynomial.T ((d₁ + d₂ : ℕ) : ℤ) +
        LaurentPolynomial.C s₁ * LaurentPolynomial.T (-(d₁ : ℤ)) +
        LaurentPolynomial.C s₂ * LaurentPolynomial.T (-(d₂ : ℤ)))
    (hB₀ : LaurentPolynomial.C ε * B₀ =
      LaurentPolynomial.C s_u * LaurentPolynomial.T (-((d₁ + d₂ : ℕ) : ℤ)) +
        LaurentPolynomial.C s₁ * LaurentPolynomial.T (d₁ : ℤ) +
        LaurentPolynomial.C s₂ * LaurentPolynomial.T (d₂ : ℤ))
    (hδA : δA.degree ≤ ((((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ) : ℤ) : WithBot ℤ))
    (hδB : δB.degree ≤ ((((max d₁ d₂ : ℕ) : ℤ) - (m : ℤ) : ℤ) : WithBot ℤ))
    (hcan1 : c₁ * s_u ^ d₁ + c₃ * s₁ ^ (d₁ + d₂) = 0)
    (hcan2 : c₂ * s_u ^ d₂ + c₃ * s₂ ^ (d₁ + d₂) = 0)
    (hg0_1 : d₂ < d₁ → -c₂ * s₂ ^ d₂ ≠ 0) (hg0_2 : d₁ < d₂ → -c₁ * s₁ ^ d₁ ≠ 0)
    (hlc_1 : (m : ℤ) = (d₁ : ℤ) ^ 2 + (d₁ : ℤ) * (d₂ : ℤ) + (d₂ : ℤ) ^ 2 → d₂ < d₁ →
      -c₂ * s₂ ^ d₂ +
        (c₁ * (-(d₁ : ℚ) * s_u ^ (d₁ - 1) * (ε * δA.coeff (((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ)))) +
        c₃ * (-((d₁ + d₂ : ℕ) : ℚ) * s₁ ^ (d₁ + d₂ - 1) *
          (ε * δB.coeff ((d₁ : ℤ) - (m : ℤ))))) ≠ 0)
    (hlc_2 : (m : ℤ) = (d₁ : ℤ) ^ 2 + (d₁ : ℤ) * (d₂ : ℤ) + (d₂ : ℤ) ^ 2 → d₁ < d₂ →
      -c₁ * s₁ ^ d₁ +
        (c₂ * (-(d₂ : ℚ) * s_u ^ (d₂ - 1) * (ε * δA.coeff (((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ)))) +
        c₃ * (-((d₁ + d₂ : ℕ) : ℚ) * s₂ ^ (d₁ + d₂ - 1) *
          (ε * δB.coeff ((d₂ : ℤ) - (m : ℤ))))) ≠ 0) :
    (LaurentPolynomial.C c₁ *
        aeval ![LaurentPolynomial.C ε * (B₀ + δB), LaurentPolynomial.C ε * (A₀ + δA)]
          (louboutinPoly d₁) +
      LaurentPolynomial.C c₂ *
        aeval ![LaurentPolynomial.C ε * (B₀ + δB), LaurentPolynomial.C ε * (A₀ + δA)]
          (louboutinPoly d₂) +
      LaurentPolynomial.C c₃ *
        aeval ![LaurentPolynomial.C ε * (A₀ + δA), LaurentPolynomial.C ε * (B₀ + δB)]
          (louboutinPoly (d₁ + d₂))).degree =
      ((-(((min d₁ d₂ : ℕ) : ℤ) ^ 2) : ℤ) : WithBot ℤ) := by
  set A₀' := LaurentPolynomial.C ε * A₀; set B₀' := LaurentPolynomial.C ε * B₀
  set δA' := LaurentPolynomial.C ε * δA; set δB' := LaurentPolynomial.C ε * δB
  set M : ℤ := ((d₁ + d₂ : ℕ) : ℤ) * ((max d₁ d₂ : ℕ) : ℤ)
  set n₀ : ℤ := ((min d₁ d₂ : ℕ) : ℤ) ^ 2
  have hA₀'_deg : A₀'.degree ≤ (((d₁ + d₂ : ℕ) : ℤ) : WithBot ℤ) :=
    hA₀ ▸ laurent_degree_three_terms_le _ _ _ _ _ _ _ le_rfl (by omega) (by omega)
  have hB₀'_deg : B₀'.degree ≤ (((max d₁ d₂ : ℕ) : ℤ) : WithBot ℤ) :=
    hB₀ ▸ laurent_degree_three_terms_le _ _ _ _ _ _ _ (by omega)
      (by rw [Nat.cast_max]; omega) (by rw [Nat.cast_max]; omega)
  have hδA'_deg := laurent_degree_C_mul_le ε hδA
  have hδB'_deg := laurent_degree_C_mul_le ε hδB
  have hA₀'_c : A₀'.coeff ((d₁ + d₂ : ℕ) : ℤ) = s_u := by
    rw [show A₀' = _ from hA₀, laurent_coeff_three_terms]
    simp only [↓reduceIte, show -(d₁ : ℤ) ≠ ((d₁ + d₂ : ℕ) : ℤ) by omega,
      show -(d₂ : ℤ) ≠ ((d₁ + d₂ : ℕ) : ℤ) by omega, add_zero]
  have hB₀'_c1 : B₀'.coeff (d₁ : ℤ) = s₁ := by
    rw [show B₀' = _ from hB₀, laurent_coeff_three_terms]
    simp only [show -((d₁ + d₂ : ℕ) : ℤ) ≠ (d₁ : ℤ) by omega, ↓reduceIte,
      show (d₂ : ℤ) ≠ (d₁ : ℤ) by omega, zero_add, add_zero]
  have hB₀'_c2 : B₀'.coeff (d₂ : ℤ) = s₂ := by
    rw [show B₀' = _ from hB₀, laurent_coeff_three_terms]
    simp only [show -((d₁ + d₂ : ℕ) : ℤ) ≠ (d₂ : ℤ) by omega,
      show (d₁ : ℤ) ≠ (d₂ : ℤ) by omega, ↓reduceIte, zero_add]
  have hP_BA (k : ℕ) (hk : 1 ≤ k) :
      aeval ![B₀', A₀'] (louboutinPoly k) =
        -(LaurentPolynomial.C (s_u ^ k) * LaurentPolynomial.T ((k : ℤ) * ((d₁ + d₂ : ℕ) : ℤ)) +
          LaurentPolynomial.C (s₁ ^ k) * LaurentPolynomial.T (-(k : ℤ) * (d₁ : ℤ)) +
          LaurentPolynomial.C (s₂ ^ k) * LaurentPolynomial.T (-(k : ℤ) * (d₂ : ℤ))) := by
    have h := aeval_louboutinPoly_three_terms (e₁ := -((d₁ + d₂ : ℕ) : ℤ)) (e₂ := (d₁ : ℤ))
      (e₃ := (d₂ : ℤ)) (by push_cast; ring) hs_u hs₁ hs₂ hprod hk
    rw [neg_neg, ← hA₀, ← hB₀,
      show -(k : ℤ) * -((d₁ + d₂ : ℕ) : ℤ) = (k : ℤ) * ((d₁ + d₂ : ℕ) : ℤ) by ring] at h
    exact h
  have hP_AB :
      aeval ![A₀', B₀'] (louboutinPoly (d₁ + d₂)) =
        -(LaurentPolynomial.C (s_u ^ (d₁ + d₂)) *
            LaurentPolynomial.T (-(((d₁ + d₂ : ℕ) : ℤ) ^ 2)) +
          LaurentPolynomial.C (s₁ ^ (d₁ + d₂)) *
            LaurentPolynomial.T (((d₁ + d₂ : ℕ) : ℤ) * (d₁ : ℤ)) +
          LaurentPolynomial.C (s₂ ^ (d₁ + d₂)) *
            LaurentPolynomial.T (((d₁ + d₂ : ℕ) : ℤ) * (d₂ : ℤ))) := by
    have h := aeval_louboutinPoly_three_terms (e₁ := ((d₁ + d₂ : ℕ) : ℤ)) (e₂ := -(d₁ : ℤ))
      (e₃ := -(d₂ : ℤ)) (by push_cast; ring) hs_u hs₁ hs₂ hprod (d := d₁ + d₂) (by omega)
    rw [neg_neg, neg_neg, ← hA₀, ← hB₀,
      show -((d₁ + d₂ : ℕ) : ℤ) * ((d₁ + d₂ : ℕ) : ℤ) = -(((d₁ + d₂ : ℕ) : ℤ) ^ 2) by ring,
      show -((d₁ + d₂ : ℕ) : ℤ) * -(d₁ : ℤ) = ((d₁ + d₂ : ℕ) : ℤ) * (d₁ : ℤ) by ring,
      show -((d₁ + d₂ : ℕ) : ℤ) * -(d₂ : ℤ) = ((d₁ + d₂ : ℕ) : ℤ) * (d₂ : ℤ) by ring] at h
    exact h
  set G₀ := LaurentPolynomial.C c₁ * aeval ![B₀', A₀'] (louboutinPoly d₁) +
    LaurentPolynomial.C c₂ * aeval ![B₀', A₀'] (louboutinPoly d₂) +
    LaurentPolynomial.C c₃ * aeval ![A₀', B₀'] (louboutinPoly (d₁ + d₂))
  have hG₀ : G₀ =
      LaurentPolynomial.C (-c₁ * s₁ ^ d₁) * LaurentPolynomial.T (-((d₁ : ℤ) ^ 2)) +
      LaurentPolynomial.C (-c₂ * s₂ ^ d₂) * LaurentPolynomial.T (-((d₂ : ℤ) ^ 2)) +
      LaurentPolynomial.C (-c₃ * s_u ^ (d₁ + d₂)) *
        LaurentPolynomial.T (-(((d₁ + d₂ : ℕ) : ℤ) ^ 2)) +
      LaurentPolynomial.C (-(c₁ * s₂ ^ d₁ + c₂ * s₁ ^ d₂)) *
        LaurentPolynomial.T (-((d₁ : ℤ) * (d₂ : ℤ))) := by
    simp only [G₀, hP_BA d₁ hd₁, hP_BA d₂ hd₂, hP_AB]
    rw [show -(d₁ : ℤ) * (d₁ : ℤ) = -((d₁ : ℤ) ^ 2) by ring,
      show -(d₂ : ℤ) * (d₂ : ℤ) = -((d₂ : ℤ) ^ 2) by ring,
      show -(d₁ : ℤ) * (d₂ : ℤ) = -((d₁ : ℤ) * (d₂ : ℤ)) by ring,
      show -(d₂ : ℤ) * (d₁ : ℤ) = -((d₁ : ℤ) * (d₂ : ℤ)) by ring,
      show (d₁ : ℤ) * ((d₁ + d₂ : ℕ) : ℤ) = ((d₁ + d₂ : ℕ) : ℤ) * (d₁ : ℤ) by ring,
      show (d₂ : ℤ) * ((d₁ + d₂ : ℕ) : ℤ) = ((d₁ + d₂ : ℕ) : ℤ) * (d₂ : ℤ) by ring]
    have hc1 : LaurentPolynomial.C c₁ * LaurentPolynomial.C (s_u ^ d₁) +
        LaurentPolynomial.C c₃ * LaurentPolynomial.C (s₁ ^ (d₁ + d₂)) = 0 := by
      rw [← map_mul, ← map_mul, ← map_add, hcan1, map_zero]
    have hc2 : LaurentPolynomial.C c₂ * LaurentPolynomial.C (s_u ^ d₂) +
        LaurentPolynomial.C c₃ * LaurentPolynomial.C (s₂ ^ (d₁ + d₂)) = 0 := by
      rw [← map_mul, ← map_mul, ← map_add, hcan2, map_zero]
    simp only [map_neg, map_add, map_mul, neg_mul]
    linear_combination -LaurentPolynomial.T (((d₁ + d₂ : ℕ) : ℤ) * (d₁ : ℤ)) * hc1 -
      LaurentPolynomial.T (((d₁ + d₂ : ℕ) : ℤ) * (d₂ : ℤ)) * hc2
  have hG₀_deg : G₀.degree ≤ ((-n₀ : ℤ) : WithBot ℤ) := by
    rw [hG₀]
    refine laurent_degree_add_le (laurent_degree_three_terms_le _ _ _ _ _ _ _ ?_ ?_ ?_)
      (laurent_degree_C_mul_T_le _ _ _ ?_) <;>
      · rcases le_total d₁ d₂ with hle | hle
        · simp only [n₀, min_eq_left hle]; push_cast; nlinarith
        · simp only [n₀, min_eq_right hle]; push_cast; nlinarith
  have hG₀_c1 (h21 : d₂ < d₁) : G₀.coeff (-n₀) = -c₂ * s₂ ^ d₂ := by
    rw [hG₀, laurent_coeff_add, laurent_coeff_three_terms, laurent_coeff_C_mul_T]
    simp only [n₀, min_eq_right h21.le, show -((d₁ : ℤ) ^ 2) ≠ -((d₂ : ℤ) ^ 2) by nlinarith,
      show -(((d₁ + d₂ : ℕ) : ℤ) ^ 2) ≠ -((d₂ : ℤ) ^ 2) by push_cast; nlinarith,
      show -((d₁ : ℤ) * (d₂ : ℤ)) ≠ -((d₂ : ℤ) ^ 2) by nlinarith, ↓reduceIte, zero_add, add_zero]
  have hG₀_c2 (h12 : d₁ < d₂) : G₀.coeff (-n₀) = -c₁ * s₁ ^ d₁ := by
    rw [hG₀, laurent_coeff_add, laurent_coeff_three_terms, laurent_coeff_C_mul_T]
    simp only [n₀, min_eq_left h12.le, show -((d₂ : ℤ) ^ 2) ≠ -((d₁ : ℤ) ^ 2) by nlinarith,
      show -(((d₁ + d₂ : ℕ) : ℤ) ^ 2) ≠ -((d₁ : ℤ) ^ 2) by push_cast; nlinarith,
      show -((d₁ : ℤ) * (d₂ : ℤ)) ≠ -((d₁ : ℤ) ^ 2) by nlinarith, ↓reduceIte, add_zero]
  have hA_pos : (0 : ℤ) < ((d₁ + d₂ : ℕ) : ℤ) := by omega
  have hB_pos : (0 : ℤ) < ((max d₁ d₂ : ℕ) : ℤ) := by rw [Nat.cast_max]; omega
  have hBA : ((max d₁ d₂ : ℕ) : ℤ) < 2 * ((d₁ + d₂ : ℕ) : ℤ) := by rw [Nat.cast_max]; omega
  have hAB : ((d₁ + d₂ : ℕ) : ℤ) < 2 * ((max d₁ d₂ : ℕ) : ℤ) := by rw [Nat.cast_max]; omega
  have hm0 : (0 : ℤ) < (m : ℤ) := by nlinarith
  set D1 := aeval ![B₀' + δB', A₀' + δA'] (louboutinPoly d₁) - aeval ![B₀', A₀'] (louboutinPoly d₁)
  set D2 := aeval ![B₀' + δB', A₀' + δA'] (louboutinPoly d₂) - aeval ![B₀', A₀'] (louboutinPoly d₂)
  set D3 := aeval ![A₀' + δA', B₀' + δB'] (louboutinPoly (d₁ + d₂)) -
    aeval ![A₀', B₀'] (louboutinPoly (d₁ + d₂))
  have hD1_deg := aeval_louboutinPoly_sub_degree_le hA_pos hBA.le hm0.le
    hB₀'_deg hA₀'_deg hδB'_deg hδA'_deg d₁
  have hD2_deg := aeval_louboutinPoly_sub_degree_le hA_pos hBA.le hm0.le
    hB₀'_deg hA₀'_deg hδB'_deg hδA'_deg d₂
  have hD3_deg := aeval_louboutinPoly_sub_degree_le hB_pos hAB.le hm0.le
    hA₀'_deg hB₀'_deg hδA'_deg hδB'_deg (d₁ + d₂)
  set diff :=
    LaurentPolynomial.C c₁ * D1 + LaurentPolynomial.C c₂ * D2 + LaurentPolynomial.C c₃ * D3
  have hdiff_deg : diff.degree ≤ ((M - (m : ℤ) : ℤ) : WithBot ℤ) := by
    have h1 : (d₁ : ℤ) * ((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ) ≤ M - (m : ℤ) := by
      simp only [M]; nlinarith [Int.ofNat_le.mpr (le_max_left d₁ d₂)]
    have h2 : (d₂ : ℤ) * ((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ) ≤ M - (m : ℤ) := by
      simp only [M]; nlinarith [Int.ofNat_le.mpr (le_max_right d₁ d₂)]
    exact laurent_degree_add_le
      (laurent_degree_add_le
        (laurent_degree_C_mul_le c₁ (hD1_deg.trans (WithBot.coe_le_coe.mpr h1)))
        (laurent_degree_C_mul_le c₂ (hD2_deg.trans (WithBot.coe_le_coe.mpr h2))))
      (laurent_degree_C_mul_le c₃ hD3_deg)
  have hsum : M + n₀ = (d₁ : ℤ) ^ 2 + (d₁ : ℤ) * (d₂ : ℤ) + (d₂ : ℤ) ^ 2 := by
    rcases le_total d₁ d₂ with hle | hle
    · simp only [M, n₀, max_eq_right hle, min_eq_left hle]; push_cast; ring
    · simp only [M, n₀, max_eq_left hle, min_eq_right hle]; push_cast; ring
  have hG_split :
      LaurentPolynomial.C c₁ *
          aeval ![LaurentPolynomial.C ε * (B₀ + δB), LaurentPolynomial.C ε * (A₀ + δA)]
            (louboutinPoly d₁) +
        LaurentPolynomial.C c₂ *
          aeval ![LaurentPolynomial.C ε * (B₀ + δB), LaurentPolynomial.C ε * (A₀ + δA)]
            (louboutinPoly d₂) +
        LaurentPolynomial.C c₃ *
          aeval ![LaurentPolynomial.C ε * (A₀ + δA), LaurentPolynomial.C ε * (B₀ + δB)]
            (louboutinPoly (d₁ + d₂)) = G₀ + diff := by
    simp only [G₀, diff, D1, D2, D3, A₀', B₀', δA', δB', mul_add]; ring
  rw [hG_split]
  rcases eq_or_lt_of_le hm with hmeq | hmlt
  · have hM_eq : M - (m : ℤ) = -n₀ := by omega
    refine laurent_degree_eq_of_le_of_coeff_ne_zero
      (laurent_degree_add_le hG₀_deg (hM_eq ▸ hdiff_deg)) ?_
    rw [laurent_coeff_add, ← hM_eq]
    have hD3_c := aeval_louboutinPoly_perturbation_coeff hB_pos hAB hm0 hA₀'_deg hB₀'_deg
      hδA'_deg hδB'_deg (d := d₁ + d₂) (by omega)
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hmax : max d₁ d₂ = d₂ := max_eq_right h12.le
      have hM2 : M - (m : ℤ) = (d₂ : ℤ) * ((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ) := by
        simp only [M, hmax]; ring
      have hc1 : D1.coeff (M - (m : ℤ)) = 0 := laurent_coeff_eq_zero_of_degree_lt
        (hD1_deg.trans_lt (WithBot.coe_lt_coe.mpr (by rw [hM2]; nlinarith)))
      have hD2_c := aeval_louboutinPoly_perturbation_coeff hA_pos hBA hm0 hB₀'_deg hA₀'_deg
        hδB'_deg hδA'_deg hd₂
      rw [hM_eq, hG₀_c2 h12, ← hM_eq]
      simp only [diff, laurent_coeff_add, laurent_coeff_C_mul', hc1, mul_zero, zero_add]
      rw [hD3_c, hmax, hB₀'_c2, hM2, hD2_c, hA₀'_c, laurent_coeff_C_mul', laurent_coeff_C_mul']
      exact hlc_2 hmeq.symm h12
    · have hmax : max d₁ d₂ = d₁ := max_eq_left h21.le
      have hM1 : M - (m : ℤ) = (d₁ : ℤ) * ((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ) := by
        simp only [M, hmax]; ring
      have hc2 : D2.coeff (M - (m : ℤ)) = 0 := laurent_coeff_eq_zero_of_degree_lt
        (hD2_deg.trans_lt (WithBot.coe_lt_coe.mpr (by rw [hM1]; nlinarith)))
      have hD1_c := aeval_louboutinPoly_perturbation_coeff hA_pos hBA hm0 hB₀'_deg hA₀'_deg
        hδB'_deg hδA'_deg hd₁
      rw [hM_eq, hG₀_c1 h21, ← hM_eq]
      simp only [diff, laurent_coeff_add, laurent_coeff_C_mul', hc2, mul_zero, add_zero]
      rw [hD3_c, hmax, hB₀'_c1, hM1, hD1_c, hA₀'_c, laurent_coeff_C_mul', laurent_coeff_C_mul']
      exact hlc_1 hmeq.symm h21
  · have hG₀_ne : G₀.coeff (-n₀) ≠ 0 := by
      rcases lt_or_gt_of_ne hne with h12 | h21
      · rw [hG₀_c2 h12]; exact hg0_2 h12
      · rw [hG₀_c1 h21]; exact hg0_1 h21
    exact laurent_degree_add_eq_left_of_lt
      (laurent_degree_eq_of_le_of_coeff_ne_zero hG₀_deg hG₀_ne)
      (hdiff_deg.trans_lt (WithBot.coe_lt_coe.mpr (by omega)))

end UnifiedPerturbation

/-! ### 4. Regime II (`a < -b`, i.e., `b < u`) and Regime III (`-b < a < 0`, i.e., `u < b`) -/

section Regimes

private lemma aeval_regimeIIF (d₁ d₂ : ℕ) (x y : ℚ[T;T⁻¹]) :
    aeval ![x, y] (regimeIIF d₁ d₂) =
      let ε : ℚ := if d₂ % 2 = 0 then 1 else -1
      let c₃ : ℚ := if d₂ % 2 = 0 then 1 else if d₁ % 2 = 1 then -1 else 1
      LaurentPolynomial.C (-1) *
          aeval ![LaurentPolynomial.C ε * y, LaurentPolynomial.C ε * x] (louboutinPoly d₁) +
        LaurentPolynomial.C (-1) *
          aeval ![LaurentPolynomial.C ε * y, LaurentPolynomial.C ε * x] (louboutinPoly d₂) +
        LaurentPolynomial.C c₃ *
          aeval ![LaurentPolynomial.C ε * x, LaurentPolynomial.C ε * y]
            (louboutinPoly (d₁ + d₂)) := by
  dsimp only; rw [regimeIIF]; split_ifs <;>
    simp only [map_add, map_sub, map_neg, map_one, aeval_bind₁_swap, aeval_bind₁_neg_swap,
      aeval_bind₁_neg, one_mul, neg_mul] <;> ring

private lemma aeval_regimeIIIF (d₁ d₂ : ℕ) (x y : ℚ[T;T⁻¹]) :
    aeval ![x, y] (regimeIIIF d₁ d₂) =
      let ε : ℚ := if d₂ % 2 = 0 then 1 else -1
      let c₁ : ℚ := if d₂ % 2 = 0 then -1 else if d₁ % 2 = 1 then -1 else 1
      LaurentPolynomial.C c₁ *
          aeval ![LaurentPolynomial.C ε * x, LaurentPolynomial.C ε * y] (louboutinPoly d₁) +
        LaurentPolynomial.C c₁ *
          aeval ![LaurentPolynomial.C ε * x, LaurentPolynomial.C ε * y] (louboutinPoly d₂) +
        LaurentPolynomial.C 1 *
          aeval ![LaurentPolynomial.C ε * y, LaurentPolynomial.C ε * x]
            (louboutinPoly (d₁ + d₂)) := by
  dsimp only; rw [regimeIIIF]; split_ifs <;>
    simp only [map_add, map_sub, map_neg, map_one, aeval_bind₁_swap, aeval_bind₁_neg_swap,
      aeval_bind₁_neg, one_mul, neg_mul] <;> ring

private lemma negG_degree_regimeII {d₁ d₂ m : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hne : d₁ ≠ d₂)
    (hm : (d₁ : ℤ) ^ 2 + (d₁ : ℤ) * (d₂ : ℤ) + (d₂ : ℤ) ^ 2 ≤ (m : ℤ)) :
    (aeval ![laurentRm (-((d₁ + d₂ : ℕ) : ℤ)) (d₁ : ℤ) m,
        laurentRm ((d₁ + d₂ : ℕ) : ℤ) (-(d₁ : ℤ)) m] (regimeIIF d₁ d₂)).degree =
      ((-(((min d₁ d₂ : ℕ) : ℤ) ^ 2) : ℤ) : WithBot ℤ) := by
  set X₀ := laurentR (-((d₁ + d₂ : ℕ) : ℤ)) (d₁ : ℤ)
  set Y₀ := laurentR ((d₁ + d₂ : ℕ) : ℤ) (-(d₁ : ℤ))
  set δX := LaurentPolynomial.C ((m : ℚ)⁻¹) * LaurentPolynomial.T (-(m : ℤ)) *
    laurentE (-((d₁ + d₂ : ℕ) : ℤ)) (d₁ : ℤ)
  set δY := LaurentPolynomial.C ((m : ℚ)⁻¹) * LaurentPolynomial.T (-(m : ℤ)) *
    laurentE ((d₁ + d₂ : ℕ) : ℤ) (-(d₁ : ℤ))
  have hX₀ : X₀ = LaurentPolynomial.C 1 * LaurentPolynomial.T ((d₁ + d₂ : ℕ) : ℤ) +
      LaurentPolynomial.C ((-1 : ℚ) ^ d₂) * LaurentPolynomial.T (-(d₁ : ℤ)) +
      LaurentPolynomial.C 1 * LaurentPolynomial.T (-(d₂ : ℤ)) := by
    rw [show X₀ = _ from laurentR_def _ _,
      show -((d₁ + d₂ : ℕ) : ℤ) + (d₁ : ℤ) = -(d₂ : ℤ) by push_cast; ring,
      neg_neg, neg_one_zpow_neg_nat]; simp
  have hY₀ : Y₀ = LaurentPolynomial.C 1 * LaurentPolynomial.T (-((d₁ + d₂ : ℕ) : ℤ)) +
      LaurentPolynomial.C ((-1 : ℚ) ^ d₂) * LaurentPolynomial.T (d₁ : ℤ) +
      LaurentPolynomial.C 1 * LaurentPolynomial.T (d₂ : ℤ) := by
    rw [show Y₀ = _ from laurentR_def _ _,
      show ((d₁ + d₂ : ℕ) : ℤ) + (-(d₁ : ℤ)) = (d₂ : ℤ) by push_cast; ring,
      neg_neg, zpow_natCast]; simp
  have hδX : δX = LaurentPolynomial.C (((2 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ)) *
        LaurentPolynomial.T (((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ)) +
      LaurentPolynomial.C ((-1 : ℚ) ^ d₂ * (-((3 * d₁ + d₂ : ℕ) : ℚ)) / (m : ℚ)) *
        LaurentPolynomial.T (-(d₁ : ℤ) - (m : ℤ)) +
      LaurentPolynomial.C ((d₁ : ℚ) / (m : ℚ)) * LaurentPolynomial.T (-(d₂ : ℤ) - (m : ℤ)) := by
    dsimp only [δX]
    rw [laurentE_def,
      show -((d₁ + d₂ : ℕ) : ℤ) + (d₁ : ℤ) = -(d₂ : ℤ) by push_cast; ring,
      neg_neg, neg_one_zpow_neg_nat, mul_add, mul_add, scale_C_mul_T, scale_C_mul_T,
      scale_C_mul_T]
    simp only [Int.cast_neg, Int.cast_natCast]
    rw [show ((d₁ : ℚ) - -((d₁ + d₂ : ℕ) : ℚ)) = ((2 * d₁ + d₂ : ℕ) : ℚ) by push_cast; ring,
      show (-((d₁ + d₂ : ℕ) : ℚ) - 2 * (d₁ : ℚ)) = -((3 * d₁ + d₂ : ℕ) : ℚ) by push_cast; ring]
  have hδY : δY = LaurentPolynomial.C (-((2 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ)) *
        LaurentPolynomial.T (-((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ)) +
      LaurentPolynomial.C ((-1 : ℚ) ^ d₂ * ((3 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ)) *
        LaurentPolynomial.T ((d₁ : ℤ) - (m : ℤ)) +
      LaurentPolynomial.C (-(d₁ : ℚ) / (m : ℚ)) * LaurentPolynomial.T ((d₂ : ℤ) - (m : ℤ)) := by
    dsimp only [δY]
    rw [laurentE_def,
      show ((d₁ + d₂ : ℕ) : ℤ) + (-(d₁ : ℤ)) = (d₂ : ℤ) by push_cast; ring,
      neg_neg, zpow_natCast, mul_add, mul_add, scale_C_mul_T, scale_C_mul_T, scale_C_mul_T]
    simp only [Int.cast_neg, Int.cast_natCast]
    rw [show (-(d₁ : ℚ) - ((d₁ + d₂ : ℕ) : ℚ)) = -((2 * d₁ + d₂ : ℕ) : ℚ) by push_cast; ring,
      show (((d₁ + d₂ : ℕ) : ℚ) - 2 * -(d₁ : ℚ)) = ((3 * d₁ + d₂ : ℕ) : ℚ) by push_cast; ring]
  have hδX_deg : δX.degree ≤ ((((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ) : ℤ) : WithBot ℤ) :=
    hδX ▸ laurent_degree_three_terms_le _ _ _ _ _ _ _ le_rfl (by omega) (by omega)
  have hδY_deg : δY.degree ≤ ((((max d₁ d₂ : ℕ) : ℤ) - (m : ℤ) : ℤ) : WithBot ℤ) :=
    hδY ▸ laurent_degree_three_terms_le _ _ _ _ _ _ _ (by omega)
      (by rw [Nat.cast_max]; omega) (by rw [Nat.cast_max]; omega)
  have hδX_c : δX.coeff (((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ)) = ((2 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ) := by
    rw [hδX, laurent_coeff_three_terms]
    simp only [↓reduceIte, show -(d₁ : ℤ) - (m : ℤ) ≠ ((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ) by omega,
      show -(d₂ : ℤ) - (m : ℤ) ≠ ((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ) by omega, add_zero]
  have hδY_c1 : δY.coeff ((d₁ : ℤ) - (m : ℤ)) =
      (-1 : ℚ) ^ d₂ * ((3 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ) := by
    rw [hδY, laurent_coeff_three_terms]
    simp only [show -((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ) ≠ (d₁ : ℤ) - (m : ℤ) by omega, ↓reduceIte,
      show (d₂ : ℤ) - (m : ℤ) ≠ (d₁ : ℤ) - (m : ℤ) by omega, zero_add, add_zero]
  have hδY_c2 : δY.coeff ((d₂ : ℤ) - (m : ℤ)) = -(d₁ : ℚ) / (m : ℚ) := by
    rw [hδY, laurent_coeff_three_terms]
    simp only [show -((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ) ≠ (d₂ : ℤ) - (m : ℤ) by omega,
      show (d₁ : ℤ) - (m : ℤ) ≠ (d₂ : ℤ) - (m : ℤ) by omega, ↓reduceIte, zero_add]
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
  have hd₁q : (0 : ℚ) < (d₁ : ℚ) := Nat.cast_pos.mpr (by omega)
  have hd₂q : (0 : ℚ) < (d₂ : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [laurentRm_eq_add_laurentE, laurentRm_eq_add_laurentE]
  change (aeval ![X₀ + δX, Y₀ + δY] (regimeIIF d₁ d₂)).degree = _
  rw [aeval_regimeIIF]
  rcases Nat.even_or_odd d₂ with hd₂e | hd₂o
  · have hsgn2 : (-1 : ℚ) ^ d₂ = 1 := hd₂e.neg_one_pow
    simp only [Nat.even_iff.mp hd₂e, ↓reduceIte]
    refine comb_degree_eq hd₁ hd₂ hne hm 1 1 1 1 (-1) (-1) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [hX₀, hsgn2]) (by simp [hY₀, hsgn2]) hδX_deg hδY_deg (by simp) (by simp)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun hmeq _ ↦ ?_) (fun hmeq _ ↦ ?_)
    · have hm_val : (m : ℚ) = (d₁ : ℚ) ^ 2 + (d₁ : ℚ) * (d₂ : ℚ) + (d₂ : ℚ) ^ 2 := by
        exact_mod_cast hmeq
      rw [hδX_c, hδY_c1, hsgn2, show -(-1 : ℚ) * 1 ^ d₂ + (-1 * (-(d₁ : ℚ) * 1 ^ (d₁ - 1) *
          (1 * (((2 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ)))) + 1 * (-((d₁ + d₂ : ℕ) : ℚ) *
          1 ^ (d₁ + d₂ - 1) * (1 * (1 * ((3 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ))))) =
          -(2 * (d₁ : ℚ) * (d₂ : ℚ)) / (m : ℚ) by field_simp [hm0]; rw [hm_val]; push_cast; ring]
      exact div_ne_zero (by nlinarith) hm0
    · have hm_val : (m : ℚ) = (d₁ : ℚ) ^ 2 + (d₁ : ℚ) * (d₂ : ℚ) + (d₂ : ℚ) ^ 2 := by
        exact_mod_cast hmeq
      rw [hδX_c, hδY_c2, show -(-1 : ℚ) * 1 ^ d₁ + (-1 * (-(d₂ : ℚ) * 1 ^ (d₂ - 1) *
          (1 * (((2 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ)))) + 1 * (-((d₁ + d₂ : ℕ) : ℚ) *
          1 ^ (d₁ + d₂ - 1) * (1 * (-(d₁ : ℚ) / (m : ℚ))))) =
          2 * ((d₁ : ℚ) + (d₂ : ℚ)) ^ 2 / (m : ℚ) by field_simp [hm0]; rw [hm_val]; push_cast; ring]
      positivity
  · have hsgn2 : (-1 : ℚ) ^ d₂ = -1 := hd₂o.neg_one_pow
    have hA₀' : LaurentPolynomial.C (-1) * X₀ =
        LaurentPolynomial.C (-1) * LaurentPolynomial.T ((d₁ + d₂ : ℕ) : ℤ) +
          LaurentPolynomial.C 1 * LaurentPolynomial.T (-(d₁ : ℤ)) +
          LaurentPolynomial.C (-1) * LaurentPolynomial.T (-(d₂ : ℤ)) := by
      simp only [hX₀, hsgn2, map_neg, map_one]; ring
    have hB₀' : LaurentPolynomial.C (-1) * Y₀ =
        LaurentPolynomial.C (-1) * LaurentPolynomial.T (-((d₁ + d₂ : ℕ) : ℤ)) +
          LaurentPolynomial.C 1 * LaurentPolynomial.T (d₁ : ℤ) +
          LaurentPolynomial.C (-1) * LaurentPolynomial.T (d₂ : ℤ) := by
      simp only [hY₀, hsgn2, map_neg, map_one]; ring
    have hd₂_pred : (-1 : ℚ) ^ (d₂ - 1) = 1 :=
      (by obtain ⟨j, rfl⟩ := hd₂o; exact ⟨j, by omega⟩ : Even (d₂ - 1)).neg_one_pow
    simp only [show ¬ d₂ % 2 = 0 by have := Nat.odd_iff.mp hd₂o; omega, ↓reduceIte]
    rcases Nat.even_or_odd d₁ with hd₁e | hd₁o
    · have hsgn1 : (-1 : ℚ) ^ d₁ = 1 := hd₁e.neg_one_pow
      have hsu : (-1 : ℚ) ^ (d₁ + d₂) = -1 := (hd₁e.add_odd hd₂o).neg_one_pow
      have hd₁_pred : (-1 : ℚ) ^ (d₁ - 1) = -1 :=
        (by obtain ⟨k, rfl⟩ := hd₁e; exact ⟨k - 1, by omega⟩ : Odd (d₁ - 1)).neg_one_pow
      have hsu_pred : (-1 : ℚ) ^ (d₁ + d₂ - 1) = 1 :=
        (by obtain ⟨k, rfl⟩ := hd₁e; obtain ⟨j, rfl⟩ := hd₂o; exact ⟨k + j, by omega⟩ :
          Even (d₁ + d₂ - 1)).neg_one_pow
      simp only [show ¬ d₁ % 2 = 1 by have := Nat.even_iff.mp hd₁e; omega, ↓reduceIte]
      refine comb_degree_eq hd₁ hd₂ hne hm (-1) (-1) 1 (-1) (-1) (-1) 1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hA₀' hB₀' hδX_deg hδY_deg (by rw [hsgn1, one_pow]; norm_num) (by rw [hsgn2, hsu]; norm_num)
        (fun _ ↦ by rw [hsgn2]; norm_num) (fun _ ↦ by rw [one_pow]; norm_num)
        (fun hmeq _ ↦ ?_) (fun hmeq _ ↦ ?_)
      · have hm_val : (m : ℚ) = (d₁ : ℚ) ^ 2 + (d₁ : ℚ) * (d₂ : ℚ) + (d₂ : ℚ) ^ 2 := by
          exact_mod_cast hmeq
        rw [hδX_c, hδY_c1, hsgn2, hd₁_pred, one_pow, show -(-1 : ℚ) * (-1) + (-1 * (-(d₁ : ℚ) *
            (-1) * (-1 * (((2 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ)))) + 1 * (-((d₁ + d₂ : ℕ) : ℚ) * 1 *
            (-1 * (-1 * ((3 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ))))) =
            -(2 * ((d₁ : ℚ) + (d₂ : ℚ)) ^ 2) / (m : ℚ) by
          field_simp [hm0]; rw [hm_val]; push_cast; ring]
        exact div_ne_zero (by nlinarith) hm0
      · have hm_val : (m : ℚ) = (d₁ : ℚ) ^ 2 + (d₁ : ℚ) * (d₂ : ℚ) + (d₂ : ℚ) ^ 2 := by
          exact_mod_cast hmeq
        rw [hδX_c, hδY_c2, one_pow, hd₂_pred, hsu_pred, show -(-1 : ℚ) * 1 + (-1 * (-(d₂ : ℚ) * 1 *
            (-1 * (((2 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ)))) + 1 * (-((d₁ + d₂ : ℕ) : ℚ) * 1 *
            (-1 * (-(d₁ : ℚ) / (m : ℚ))))) =
            -(2 * (d₁ : ℚ) * (d₂ : ℚ)) / (m : ℚ) by field_simp [hm0]; rw [hm_val]; push_cast; ring]
        exact div_ne_zero (by nlinarith) hm0
    · have hsgn1 : (-1 : ℚ) ^ d₁ = -1 := hd₁o.neg_one_pow
      have hsu : (-1 : ℚ) ^ (d₁ + d₂) = 1 := (hd₁o.add_odd hd₂o).neg_one_pow
      have hd₁_pred : (-1 : ℚ) ^ (d₁ - 1) = 1 :=
        (by obtain ⟨k, rfl⟩ := hd₁o; exact ⟨k, by omega⟩ : Even (d₁ - 1)).neg_one_pow
      have hsu_pred : (-1 : ℚ) ^ (d₁ + d₂ - 1) = -1 :=
        (by obtain ⟨k, rfl⟩ := hd₁o; obtain ⟨j, rfl⟩ := hd₂o; exact ⟨k + j, by omega⟩ :
          Odd (d₁ + d₂ - 1)).neg_one_pow
      simp only [Nat.odd_iff.mp hd₁o, ↓reduceIte]
      refine comb_degree_eq hd₁ hd₂ hne hm (-1) (-1) 1 (-1) (-1) (-1) (-1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hA₀' hB₀' hδX_deg hδY_deg (by rw [hsgn1, one_pow]; norm_num) (by rw [hsgn2, hsu]; norm_num)
        (fun _ ↦ by rw [hsgn2]; norm_num) (fun _ ↦ by rw [one_pow]; norm_num)
        (fun hmeq _ ↦ ?_) (fun hmeq _ ↦ ?_)
      · have hm_val : (m : ℚ) = (d₁ : ℚ) ^ 2 + (d₁ : ℚ) * (d₂ : ℚ) + (d₂ : ℚ) ^ 2 := by
          exact_mod_cast hmeq
        rw [hδX_c, hδY_c1, hsgn2, hd₁_pred, one_pow, show -(-1 : ℚ) * (-1) + (-1 * (-(d₁ : ℚ) * 1 *
            (-1 * (((2 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ)))) + -1 * (-((d₁ + d₂ : ℕ) : ℚ) * 1 *
            (-1 * (-1 * ((3 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ))))) =
            2 * (d₁ : ℚ) * (d₂ : ℚ) / (m : ℚ) by field_simp [hm0]; rw [hm_val]; push_cast; ring]
        positivity
      · have hm_val : (m : ℚ) = (d₁ : ℚ) ^ 2 + (d₁ : ℚ) * (d₂ : ℚ) + (d₂ : ℚ) ^ 2 := by
          exact_mod_cast hmeq
        rw [hδX_c, hδY_c2, one_pow, hd₂_pred, hsu_pred, show -(-1 : ℚ) * 1 + (-1 * (-(d₂ : ℚ) * 1 *
            (-1 * (((2 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ)))) + -1 * (-((d₁ + d₂ : ℕ) : ℚ) * (-1) *
            (-1 * (-(d₁ : ℚ) / (m : ℚ))))) =
            -(2 * (d₁ : ℚ) * (d₂ : ℚ)) / (m : ℚ) by field_simp [hm0]; rw [hm_val]; push_cast; ring]
        exact div_ne_zero (by nlinarith) hm0

private lemma negG_degree_regimeIII {d₁ d₂ m : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hne : d₁ ≠ d₂)
    (hm : (d₁ : ℤ) ^ 2 + (d₁ : ℤ) * (d₂ : ℤ) + (d₂ : ℤ) ^ 2 ≤ (m : ℤ)) :
    (aeval ![laurentRm (-(d₁ : ℤ)) ((d₁ + d₂ : ℕ) : ℤ) m,
        laurentRm (d₁ : ℤ) (-((d₁ + d₂ : ℕ) : ℤ)) m] (regimeIIIF d₁ d₂)).degree =
      ((-(((min d₁ d₂ : ℕ) : ℤ) ^ 2) : ℤ) : WithBot ℤ) := by
  set X₀ := laurentR (-(d₁ : ℤ)) ((d₁ + d₂ : ℕ) : ℤ)
  set Y₀ := laurentR (d₁ : ℤ) (-((d₁ + d₂ : ℕ) : ℤ))
  set δX := LaurentPolynomial.C ((m : ℚ)⁻¹) * LaurentPolynomial.T (-(m : ℤ)) *
    laurentE (-(d₁ : ℤ)) ((d₁ + d₂ : ℕ) : ℤ)
  set δY := LaurentPolynomial.C ((m : ℚ)⁻¹) * LaurentPolynomial.T (-(m : ℤ)) *
    laurentE (d₁ : ℤ) (-((d₁ + d₂ : ℕ) : ℤ))
  have hX₀ : X₀ = LaurentPolynomial.C ((-1 : ℚ) ^ d₂) * LaurentPolynomial.T (-((d₁ + d₂ : ℕ) : ℤ)) +
      LaurentPolynomial.C 1 * LaurentPolynomial.T (d₁ : ℤ) +
      LaurentPolynomial.C 1 * LaurentPolynomial.T (d₂ : ℤ) := by
    rw [show X₀ = _ from laurentR_def _ _,
      show -(d₁ : ℤ) + ((d₁ + d₂ : ℕ) : ℤ) = (d₂ : ℤ) by push_cast; ring,
      neg_neg, zpow_natCast]; simp; ring
  have hY₀ : Y₀ = LaurentPolynomial.C ((-1 : ℚ) ^ d₂) * LaurentPolynomial.T ((d₁ + d₂ : ℕ) : ℤ) +
      LaurentPolynomial.C 1 * LaurentPolynomial.T (-(d₁ : ℤ)) +
      LaurentPolynomial.C 1 * LaurentPolynomial.T (-(d₂ : ℤ)) := by
    rw [show Y₀ = _ from laurentR_def _ _,
      show (d₁ : ℤ) + -((d₁ + d₂ : ℕ) : ℤ) = -(d₂ : ℤ) by push_cast; ring,
      neg_neg, neg_one_zpow_neg_nat]; simp; ring
  have hδX : δX = LaurentPolynomial.C (((2 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ)) *
        LaurentPolynomial.T ((d₁ : ℤ) - (m : ℤ)) +
      LaurentPolynomial.C ((-1 : ℚ) ^ d₂ * (-((3 * d₁ + 2 * d₂ : ℕ) : ℚ)) / (m : ℚ)) *
        LaurentPolynomial.T (-((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ)) +
      LaurentPolynomial.C (((d₁ + d₂ : ℕ) : ℚ) / (m : ℚ)) *
        LaurentPolynomial.T ((d₂ : ℤ) - (m : ℤ)) := by
    dsimp only [δX]
    rw [laurentE_def,
      show -(d₁ : ℤ) + ((d₁ + d₂ : ℕ) : ℤ) = (d₂ : ℤ) by push_cast; ring,
      neg_neg, zpow_natCast, mul_add, mul_add, scale_C_mul_T, scale_C_mul_T, scale_C_mul_T]
    simp only [Int.cast_neg, Int.cast_natCast]
    rw [show (((d₁ + d₂ : ℕ) : ℚ) - -(d₁ : ℚ)) = ((2 * d₁ + d₂ : ℕ) : ℚ) by push_cast; ring,
      show (-(d₁ : ℚ) - 2 * ((d₁ + d₂ : ℕ) : ℚ)) = -((3 * d₁ + 2 * d₂ : ℕ) : ℚ) by
        push_cast; ring]
  have hδY : δY = LaurentPolynomial.C (-((2 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ)) *
        LaurentPolynomial.T (-(d₁ : ℤ) - (m : ℤ)) +
      LaurentPolynomial.C ((-1 : ℚ) ^ d₂ * ((3 * d₁ + 2 * d₂ : ℕ) : ℚ) / (m : ℚ)) *
        LaurentPolynomial.T (((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ)) +
      LaurentPolynomial.C (-((d₁ + d₂ : ℕ) : ℚ) / (m : ℚ)) *
        LaurentPolynomial.T (-(d₂ : ℤ) - (m : ℤ)) := by
    dsimp only [δY]
    rw [laurentE_def,
      show (d₁ : ℤ) + -((d₁ + d₂ : ℕ) : ℤ) = -(d₂ : ℤ) by push_cast; ring,
      neg_neg, neg_one_zpow_neg_nat, mul_add, mul_add, scale_C_mul_T, scale_C_mul_T,
      scale_C_mul_T]
    simp only [Int.cast_neg, Int.cast_natCast]
    rw [show (-((d₁ + d₂ : ℕ) : ℚ) - (d₁ : ℚ)) = -((2 * d₁ + d₂ : ℕ) : ℚ) by push_cast; ring,
      show ((d₁ : ℚ) - 2 * -((d₁ + d₂ : ℕ) : ℚ)) = ((3 * d₁ + 2 * d₂ : ℕ) : ℚ) by
        push_cast; ring]
  have hδY_deg : δY.degree ≤ ((((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ) : ℤ) : WithBot ℤ) :=
    hδY ▸ laurent_degree_three_terms_le _ _ _ _ _ _ _ (by omega) le_rfl (by omega)
  have hδX_deg : δX.degree ≤ ((((max d₁ d₂ : ℕ) : ℤ) - (m : ℤ) : ℤ) : WithBot ℤ) :=
    hδX ▸ laurent_degree_three_terms_le _ _ _ _ _ _ _ (by rw [Nat.cast_max]; omega)
      (by omega) (by rw [Nat.cast_max]; omega)
  have hδY_c : δY.coeff (((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ)) =
      (-1 : ℚ) ^ d₂ * ((3 * d₁ + 2 * d₂ : ℕ) : ℚ) / (m : ℚ) := by
    rw [hδY, laurent_coeff_three_terms]
    simp only [show -(d₁ : ℤ) - (m : ℤ) ≠ ((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ) by omega, ↓reduceIte,
      show -(d₂ : ℤ) - (m : ℤ) ≠ ((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ) by omega, zero_add, add_zero]
  have hδX_c1 : δX.coeff ((d₁ : ℤ) - (m : ℤ)) = ((2 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ) := by
    rw [hδX, laurent_coeff_three_terms]
    simp only [↓reduceIte, show -((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ) ≠ (d₁ : ℤ) - (m : ℤ) by omega,
      show (d₂ : ℤ) - (m : ℤ) ≠ (d₁ : ℤ) - (m : ℤ) by omega, add_zero]
  have hδX_c2 : δX.coeff ((d₂ : ℤ) - (m : ℤ)) = ((d₁ + d₂ : ℕ) : ℚ) / (m : ℚ) := by
    rw [hδX, laurent_coeff_three_terms]
    simp only [show (d₁ : ℤ) - (m : ℤ) ≠ (d₂ : ℤ) - (m : ℤ) by omega,
      show -((d₁ + d₂ : ℕ) : ℤ) - (m : ℤ) ≠ (d₂ : ℤ) - (m : ℤ) by omega, ↓reduceIte, zero_add]
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
  have hd₁q : (0 : ℚ) < (d₁ : ℚ) := Nat.cast_pos.mpr (by omega)
  have hd₂q : (0 : ℚ) < (d₂ : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [laurentRm_eq_add_laurentE, laurentRm_eq_add_laurentE]
  change (aeval ![X₀ + δX, Y₀ + δY] (regimeIIIF d₁ d₂)).degree = _
  rw [aeval_regimeIIIF]
  rcases Nat.even_or_odd d₂ with hd₂e | hd₂o
  · have hsgn2 : (-1 : ℚ) ^ d₂ = 1 := hd₂e.neg_one_pow
    simp only [Nat.even_iff.mp hd₂e, ↓reduceIte]
    refine comb_degree_eq hd₁ hd₂ hne hm 1 1 1 1 (-1) (-1) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [hY₀, hsgn2]) (by simp [hX₀, hsgn2]) hδY_deg hδX_deg (by simp) (by simp)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun hmeq _ ↦ ?_) (fun hmeq _ ↦ ?_)
    · have hm_val : (m : ℚ) = (d₁ : ℚ) ^ 2 + (d₁ : ℚ) * (d₂ : ℚ) + (d₂ : ℚ) ^ 2 := by
        exact_mod_cast hmeq
      rw [hδY_c, hδX_c1, hsgn2, show -(-1 : ℚ) * 1 ^ d₂ + (-1 * (-(d₁ : ℚ) * 1 ^ (d₁ - 1) *
          (1 * (1 * ((3 * d₁ + 2 * d₂ : ℕ) : ℚ) / (m : ℚ)))) + 1 * (-((d₁ + d₂ : ℕ) : ℚ) *
          1 ^ (d₁ + d₂ - 1) * (1 * (((2 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ))))) =
          2 * (d₁ : ℚ) ^ 2 / (m : ℚ) by field_simp [hm0]; rw [hm_val]; push_cast; ring]
      positivity
    · have hm_val : (m : ℚ) = (d₁ : ℚ) ^ 2 + (d₁ : ℚ) * (d₂ : ℚ) + (d₂ : ℚ) ^ 2 := by
        exact_mod_cast hmeq
      rw [hδY_c, hδX_c2, hsgn2, show -(-1 : ℚ) * 1 ^ d₁ + (-1 * (-(d₂ : ℚ) * 1 ^ (d₂ - 1) *
          (1 * (1 * ((3 * d₁ + 2 * d₂ : ℕ) : ℚ) / (m : ℚ)))) + 1 * (-((d₁ + d₂ : ℕ) : ℚ) *
          1 ^ (d₁ + d₂ - 1) * (1 * (((d₁ + d₂ : ℕ) : ℚ) / (m : ℚ))))) =
          2 * (d₂ : ℚ) * ((d₁ : ℚ) + (d₂ : ℚ)) / (m : ℚ) by
        field_simp [hm0]; rw [hm_val]; push_cast; ring]
      positivity
  · have hsgn2 : (-1 : ℚ) ^ d₂ = -1 := hd₂o.neg_one_pow
    have hA₀' : LaurentPolynomial.C (-1) * Y₀ =
        LaurentPolynomial.C 1 * LaurentPolynomial.T ((d₁ + d₂ : ℕ) : ℤ) +
          LaurentPolynomial.C (-1) * LaurentPolynomial.T (-(d₁ : ℤ)) +
          LaurentPolynomial.C (-1) * LaurentPolynomial.T (-(d₂ : ℤ)) := by
      simp only [hY₀, hsgn2, map_neg, map_one]; ring
    have hB₀' : LaurentPolynomial.C (-1) * X₀ =
        LaurentPolynomial.C 1 * LaurentPolynomial.T (-((d₁ + d₂ : ℕ) : ℤ)) +
          LaurentPolynomial.C (-1) * LaurentPolynomial.T (d₁ : ℤ) +
          LaurentPolynomial.C (-1) * LaurentPolynomial.T (d₂ : ℤ) := by
      simp only [hX₀, hsgn2, map_neg, map_one]; ring
    simp only [show ¬ d₂ % 2 = 0 by have := Nat.odd_iff.mp hd₂o; omega, ↓reduceIte]
    rcases Nat.even_or_odd d₁ with hd₁e | hd₁o
    · have hsgn1 : (-1 : ℚ) ^ d₁ = 1 := hd₁e.neg_one_pow
      have hsb : (-1 : ℚ) ^ (d₁ + d₂) = -1 := (hd₁e.add_odd hd₂o).neg_one_pow
      have hsb_pred : (-1 : ℚ) ^ (d₁ + d₂ - 1) = 1 :=
        (by obtain ⟨k, rfl⟩ := hd₁e; obtain ⟨j, rfl⟩ := hd₂o; exact ⟨k + j, by omega⟩ :
          Even (d₁ + d₂ - 1)).neg_one_pow
      simp only [show ¬ d₁ % 2 = 1 by have := Nat.even_iff.mp hd₁e; omega, ↓reduceIte]
      refine comb_degree_eq hd₁ hd₂ hne hm (-1) 1 (-1) (-1) 1 1 1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hA₀' hB₀' hδY_deg hδX_deg (by rw [one_pow, hsb]; norm_num) (by rw [one_pow, hsb]; norm_num)
        (fun _ ↦ by rw [hsgn2]; norm_num) (fun _ ↦ by rw [hsgn1]; norm_num)
        (fun hmeq _ ↦ ?_) (fun hmeq _ ↦ ?_)
      · have hm_val : (m : ℚ) = (d₁ : ℚ) ^ 2 + (d₁ : ℚ) * (d₂ : ℚ) + (d₂ : ℚ) ^ 2 := by
          exact_mod_cast hmeq
        rw [hδY_c, hδX_c1, hsgn2, one_pow, hsb_pred, show -(1 : ℚ) * (-1) + (1 * (-(d₁ : ℚ) * 1 *
            (-1 * (-1 * ((3 * d₁ + 2 * d₂ : ℕ) : ℚ) / (m : ℚ)))) + 1 * (-((d₁ + d₂ : ℕ) : ℚ) * 1 *
            (-1 * (((2 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ))))) =
            2 * (d₂ : ℚ) * ((d₁ : ℚ) + (d₂ : ℚ)) / (m : ℚ) by
          field_simp [hm0]; rw [hm_val]; push_cast; ring]
        positivity
      · have hm_val : (m : ℚ) = (d₁ : ℚ) ^ 2 + (d₁ : ℚ) * (d₂ : ℚ) + (d₂ : ℚ) ^ 2 := by
          exact_mod_cast hmeq
        rw [hδY_c, hδX_c2, hsgn1, hsgn2, one_pow, hsb_pred,
          show -(1 : ℚ) * 1 + (1 * (-(d₂ : ℚ) * 1 *
            (-1 * (-1 * ((3 * d₁ + 2 * d₂ : ℕ) : ℚ) / (m : ℚ)))) + 1 * (-((d₁ + d₂ : ℕ) : ℚ) * 1 *
            (-1 * (((d₁ + d₂ : ℕ) : ℚ) / (m : ℚ))))) =
            -(2 * (d₂ : ℚ) * ((d₁ : ℚ) + (d₂ : ℚ))) / (m : ℚ) by
          field_simp [hm0]; rw [hm_val]; push_cast; ring]
        exact div_ne_zero (by nlinarith) hm0
    · have hsgn1 : (-1 : ℚ) ^ d₁ = -1 := hd₁o.neg_one_pow
      have hsb : (-1 : ℚ) ^ (d₁ + d₂) = 1 := (hd₁o.add_odd hd₂o).neg_one_pow
      have hsb_pred : (-1 : ℚ) ^ (d₁ + d₂ - 1) = -1 :=
        (by obtain ⟨k, rfl⟩ := hd₁o; obtain ⟨j, rfl⟩ := hd₂o; exact ⟨k + j, by omega⟩ :
          Odd (d₁ + d₂ - 1)).neg_one_pow
      simp only [Nat.odd_iff.mp hd₁o, ↓reduceIte]
      refine comb_degree_eq hd₁ hd₂ hne hm (-1) 1 (-1) (-1) (-1) (-1) 1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hA₀' hB₀' hδY_deg hδX_deg (by rw [one_pow, hsb]; norm_num) (by rw [one_pow, hsb]; norm_num)
        (fun _ ↦ by rw [hsgn2]; norm_num) (fun _ ↦ by rw [hsgn1]; norm_num)
        (fun hmeq _ ↦ ?_) (fun hmeq _ ↦ ?_)
      · have hm_val : (m : ℚ) = (d₁ : ℚ) ^ 2 + (d₁ : ℚ) * (d₂ : ℚ) + (d₂ : ℚ) ^ 2 := by
          exact_mod_cast hmeq
        rw [hδY_c, hδX_c1, hsgn2, one_pow, hsb_pred, show -(-1 : ℚ) * (-1) + (-1 * (-(d₁ : ℚ) * 1 *
            (-1 * (-1 * ((3 * d₁ + 2 * d₂ : ℕ) : ℚ) / (m : ℚ)))) + 1 * (-((d₁ + d₂ : ℕ) : ℚ) *
            (-1) * (-1 * (((2 * d₁ + d₂ : ℕ) : ℚ) / (m : ℚ))))) =
            -(2 * (d₂ : ℚ) * ((d₁ : ℚ) + (d₂ : ℚ))) / (m : ℚ) by
          field_simp [hm0]; rw [hm_val]; push_cast; ring]
        exact div_ne_zero (by nlinarith) hm0
      · have hm_val : (m : ℚ) = (d₁ : ℚ) ^ 2 + (d₁ : ℚ) * (d₂ : ℚ) + (d₂ : ℚ) ^ 2 := by
          exact_mod_cast hmeq
        rw [hδY_c, hδX_c2, hsgn1, hsgn2, one_pow, hsb_pred, show -(-1 : ℚ) * (-1) + (-1 *
            (-(d₂ : ℚ) * 1 * (-1 * (-1 * ((3 * d₁ + 2 * d₂ : ℕ) : ℚ) / (m : ℚ)))) + 1 *
            (-((d₁ + d₂ : ℕ) : ℚ) * (-1) * (-1 * (((d₁ + d₂ : ℕ) : ℚ) / (m : ℚ))))) =
            -(2 * (d₁ : ℚ) ^ 2) / (m : ℚ) by field_simp [hm0]; rw [hm_val]; push_cast; ring]
        exact div_ne_zero (by nlinarith) hm0

end Regimes

/-! ### 5. Combined Negative-Index Degree Bound and Non-Power Criterion -/

section MainResults

/-- Exact perturbed Laurent degree and Proposition 1 inequalities for all non-special negative-`a`
pairs `(a, b)` with `a < 0`, `1 ≤ b`, `a + b ≠ 0`, `a ≠ -2 * b`, `b ≠ -2 * a`, and any
`m ≥ a^2 + a*b + b^2`. -/
theorem negG_degree_eq_of_ge {a : ℤ} {b : ℕ} (ha : a < 0) (hb : 1 ≤ b) (hab : a + (b : ℤ) ≠ 0)
    (hne2 : a ≠ -2 * (b : ℤ)) (hne3 : (b : ℤ) ≠ -2 * a)
    {m : ℕ} (hm : a ^ 2 + a * (b : ℤ) + (b : ℤ) ^ 2 ≤ (m : ℤ)) :
    (aeval ![laurentRm a b m, laurentRm (-a) (-(b : ℤ)) m] (negF a b)).degree =
        ((-(negN a b : ℤ) : ℤ) : WithBot ℤ) ∧
      1 ≤ negN a b ∧
      (negM a b : ℤ) + (negN a b : ℤ) + 1 ≤ 2 * (m : ℤ) := by
  set u : ℕ := (-a).toNat
  have hau : a = -(u : ℤ) := by omega
  have hMN : (negM a b : ℤ) + (negN a b : ℤ) = a ^ 2 + a * (b : ℤ) + (b : ℤ) ^ 2 :=
    negM_add_negN_eq ha
  have hdeg_and_N :
      (aeval ![laurentRm a b m, laurentRm (-a) (-(b : ℤ)) m] (negF a b)).degree =
        ((-(negN a b : ℤ) : ℤ) : WithBot ℤ) ∧ 1 ≤ negN a b := by
    by_cases hbu : b < u
    · set d₁ : ℕ := b; set d₂ : ℕ := u - b
      have hu_eq : d₁ + d₂ = u := Nat.add_sub_of_le hbu.le
      have ha_eq : a = -((d₁ + d₂ : ℕ) : ℤ) := by rw [hau, hu_eq]
      have hm' : (d₁ : ℤ) ^ 2 + (d₁ : ℤ) * (d₂ : ℤ) + (d₂ : ℤ) ^ 2 ≤ (m : ℤ) := by
        have hq : a ^ 2 + a * (b : ℤ) + (b : ℤ) ^ 2 =
            (d₁ : ℤ) ^ 2 + (d₁ : ℤ) * (d₂ : ℤ) + (d₂ : ℤ) ^ 2 := by rw [ha_eq]; push_cast; ring
        linarith
      have hdeg := negG_degree_regimeII (d₁ := d₁) (d₂ := d₂) (m := m) hb (by omega) (by omega) hm'
      have hN_eq : negN a b = (min d₁ d₂) ^ 2 := by
        rw [negN_def]; simp only [show b < (-a).toNat from hbu, ↓reduceIte]; rfl
      refine ⟨?_, ?_⟩
      · rw [negF_eq_regimeIIF hbu, hN_eq, Nat.cast_pow]
        change (aeval ![laurentRm a (d₁ : ℤ) m, laurentRm (-a) (-(d₁ : ℤ)) m]
          (regimeIIF d₁ d₂)).degree = _
        rw [ha_eq, neg_neg]; exact hdeg
      · rw [hN_eq]; exact Nat.one_le_pow 2 (min d₁ d₂) (by omega)
    · have hub : u < b := by omega
      set d₁ : ℕ := u; set d₂ : ℕ := b - u
      have hb_eq : d₁ + d₂ = b := Nat.add_sub_of_le hub.le
      have ha_eq : a = -(d₁ : ℤ) := hau
      have hm' : (d₁ : ℤ) ^ 2 + (d₁ : ℤ) * (d₂ : ℤ) + (d₂ : ℤ) ^ 2 ≤ (m : ℤ) := by
        have hq : a ^ 2 + a * (b : ℤ) + (b : ℤ) ^ 2 =
            (d₁ : ℤ) ^ 2 + (d₁ : ℤ) * (d₂ : ℤ) + (d₂ : ℤ) ^ 2 := by
          rw [ha_eq, ← hb_eq]; push_cast; ring
        linarith
      have hdeg := negG_degree_regimeIII (d₁ := d₁) (d₂ := d₂) (m := m)
        (by omega) (by omega) (by omega) hm'
      have hN_eq : negN a b = (min d₁ d₂) ^ 2 := by
        rw [negN_def]; simp only [show ¬ (b < (-a).toNat) from hbu, ↓reduceIte]; rfl
      refine ⟨?_, ?_⟩
      · rw [negF_eq_regimeIIIF hub, hN_eq, Nat.cast_pow]
        change (aeval ![laurentRm a (b : ℤ) m, laurentRm (-a) (-(b : ℤ)) m]
          (regimeIIIF d₁ d₂)).degree = _
        rw [ha_eq, neg_neg, ← hb_eq]; exact hdeg
      · rw [hN_eq]; exact Nat.one_le_pow 2 (min d₁ d₂) (by omega)
  have hm_pos : 1 ≤ (m : ℤ) := by
    have : 1 ≤ a ^ 2 + a * (b : ℤ) + (b : ℤ) ^ 2 := by
      nlinarith [sq_nonneg (2 * a + (b : ℤ)), show (1 : ℤ) ≤ (b : ℤ) by omega]
    omega
  exact ⟨hdeg_and_N.1, hdeg_and_N.2, by omega⟩

/-- Negative-index non-power criterion: for every non-special pair `(a, b)` with `a < 0`, `1 ≤ b`,
`a + b ≠ 0`, `a ≠ -2 * b`, `b ≠ -2 * a`, and odd `m ≥ 3` satisfying `a^2 + a*b + b^2 ≤ m`, there
exists `L₀ ≥ 3` such that for all `l ≥ L₀`, in every cubic number field `K` containing a root `ε`
of `Ennola.ennolaPoly l`, the unit `(-1)^(a+b) * ε^a * (ε - 1)^b` is not an `m`-th power in
`(𝓞 K)ˣ`. -/
theorem not_isPow_of_neg_not_special {a : ℤ} {b : ℕ} (ha : a < 0) (hb : 1 ≤ b)
    (hab : a + (b : ℤ) ≠ 0) (hne2 : a ≠ -2 * (b : ℤ)) (hne3 : (b : ℤ) ≠ -2 * a)
    {m : ℕ} (hm3 : 3 ≤ m) (hm_odd : Odd m)
    (hm : a ^ 2 + a * (b : ℤ) + (b : ℤ) ^ 2 ≤ (m : ℤ)) :
    ∃ L₀ ≥ 3, ∀ (l : ℕ), L₀ ≤ l →
      ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        ∀ (ε : 𝓞 K) (hε : Polynomial.aeval (ε : K) (ennolaPoly l) = 0),
          ¬ ∃ η : (𝓞 K)ˣ,
            η ^ m = (-1 : (𝓞 K)ˣ) ^ (a + (b : ℤ)) * ennolaUnit ε hε ^ a *
              ennolaUnitSubOne ε hε ^ (b : ℤ) := by
  obtain ⟨hdeg, hN, hB⟩ := negG_degree_eq_of_ge ha hb hab hne2 hne3 hm
  exact not_isPow_unit_of_laurentDeg_weightedDeg a (b : ℤ) m hm3 hm_odd (negF a b) (negM a b : ℤ)
    (negF_weightedDeg ha hb hab) (negN a b) hN hdeg hB

end MainResults

end Ennola

end Papers.arxiv_2410_21158
