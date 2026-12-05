module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcolm Hoong Wai Chen, "Elementary
   characterization of the Galois groups of $x^{12}+ax^6+b$", arXiv:2410.00870,
   https://arxiv.org/abs/2410.00870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.GaloisGroups.SimpleResolvent.PairResultants

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Auxiliary Resolvent Polynomials and Algebraic Factorization Identities

We define the explicit auxiliary resolvent polynomials used to distinguish the Galois groups
`12T12` and `12T13` of irreducible dodecic trinomials `f(x) = x^{12} + a x^6 + b \in \mathbb{Q}[x]`
when `(G_4, G_6) = (4T3, 6T3)`, prove the exact algebraic and polynomial factorization identities
relating their coefficients, and specialize the pair-sum and pair-product bivariate resultant
square identities to `f(x)` (`n = 12`) and `S(x)` (`n = 6`).

## Main declarations

- `Papers.arxiv_2410_00870.ne_sub_sq_of_irreducible_quartic`,
  `Papers.arxiv_2410_00870.cavallo_cubic_root_cube_eq`: non-vanishing of `b` and `b - r^2`
  for a rational root `r` of `x^3 - 3bx + ab` when `x^4 + ax^2 + b` is irreducible, and the
  explicit cube-root expression for `b` in `\mathbb{Q}(\theta)`.
- `Papers.arxiv_2410_00870.resolventSexticCoeffA`,
  `Papers.arxiv_2410_00870.resolventSexticCoeffB`,
  `Papers.arxiv_2410_00870.resolventSexticRed`,
  `Papers.arxiv_2410_00870.resolventSexticRed_cavallo_d_eq`,
  `Papers.arxiv_2410_00870.isSquare_resolventSexticRed_d_iff`: the auxiliary sextic `S(x)` when
  `x^3 - 3bx + ab` has a rational root `r`, and equivalence of its Cavallo square invariant
  `3(4B - A^2)` with `-3b`.
- `Papers.arxiv_2410_00870.resolventDegree24`,
  `Papers.arxiv_2410_00870.resolventDegree12Factor`,
  `Papers.arxiv_2410_00870.resolventDegree24_eq_mul_of_cube_neg_three_sq`: the degree-`24`
  factor `S_1(x)` of the pair-sum resolvent of `f(x)` when `b = \beta^3`, and its splitting into
  `S_0(q) S_0(-q)` when `-3b = (3q)^2` (`\beta = -3q^2`).
- `Papers.arxiv_2410_00870.resolventSexticCube`,
  `Papers.arxiv_2410_00870.resolventSexticCubePairProdCubic`,
  `Papers.arxiv_2410_00870.resolventSexticCubePairProdFactor1`,
  `Papers.arxiv_2410_00870.resolventSexticCubePairProdFactor2`,
  `Papers.arxiv_2410_00870.resolventCubicSplitFactor`,
  `Papers.arxiv_2410_00870.four_sub_three_sq_ne_zero`,
  `Papers.arxiv_2410_00870.resolventSexticCubePairProdFactor2_eq_mul`: the auxiliary sextic
  `S(x)` when `b = \beta^3`, the cubic and sextic factors of its pair-product resolvent
  `\widetilde{R}(x)`, and the splitting of `\widetilde{R}_2(x)` into
  `\widetilde{R}_0(q) \widetilde{R}_0(-q)` when `3b(4b - a^2)` is a rational square.
- `Papers.arxiv_2410_00870.pairSum_galoisResolvent_sq_resultant_dodecic`,
  `Papers.arxiv_2410_00870.pairProd_galoisResolvent_sq_resultant_resolventSexticCube`:
  specializations of the pair-sum and pair-product resultant square identities at `n = 12` and
  `n = 6`.

## Source correspondence

Corresponds to `dodecics-v2.tex` (`arXiv:2410.00870v2`),
Propositions `\label{dodecic1}` and `\label{dodecic2}`, lines 376–463.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_00870

open Polynomial

section CubicRadical

/-- If `X^4 + a X^2 + b \in \mathbb{Q}[X]` is irreducible and `r \in \mathbb{Q}` satisfies
`r^3 - 3 b r + a b = 0`, then `b \neq 0` and `b - r^2 \neq 0`. -/
theorem ne_sub_sq_of_irreducible_quartic {a b r : ℚ}
    (hirr : Irreducible (X ^ 4 + C a * X ^ 2 + C b : ℚ[X]))
    (hr : r ^ 3 - 3 * b * r + a * b = 0) :
    b ≠ 0 ∧ b - r ^ 2 ≠ 0 := by
  have hb : b ≠ 0 := by
    intro hb0
    have hfac : (X ^ 4 + C a * X ^ 2 + C b : ℚ[X]) = X ^ 2 * (X ^ 2 + C a) := by
      rw [hb0, C_0, add_zero]; ring
    rw [hfac] at hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · have hdeg := natDegree_eq_zero_of_isUnit hu
      rw [natDegree_X_pow] at hdeg
      omega
    · have hdeg := natDegree_eq_zero_of_isUnit hu
      rw [natDegree_X_pow_add_C] at hdeg
      omega
  refine ⟨hb, fun hbr ↦ ?_⟩
  have hbeq : b = r ^ 2 := sub_eq_zero.mp hbr
  have hr2 : r ^ 2 ≠ 0 := hbeq ▸ hb
  have ha : a = 2 * r := by
    have hmul : r ^ 2 * (a - 2 * r) = 0 := by
      calc r ^ 2 * (a - 2 * r) = r ^ 3 - 3 * r ^ 2 * r + a * r ^ 2 := by ring
        _ = r ^ 3 - 3 * b * r + a * b := by rw [← hbeq]
        _ = 0 := hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr2)
  have hfac : (X ^ 4 + C a * X ^ 2 + C b : ℚ[X]) = (X ^ 2 + C r) * (X ^ 2 + C r) := by
    rw [ha, hbeq, C_mul, C_ofNat, C_pow]; ring
  rw [hfac] at hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · have hdeg := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_pow_add_C] at hdeg
    omega
  · have hdeg := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_pow_add_C] at hdeg
    omega

/-- When `r \in \mathbb{Q}` is a root of `x^3 - 3bx + ab = 0` with `b \neq 0` and `b - r^2 \neq 0`,
and `\theta` is a root of `x^{12} + a x^6 + b = 0` in a `\mathbb{Q}`-algebra field `K`, the element
`(r / (b - r^2)) \theta^{10} + ((-b^2 + 3br^2 - r^4) / (b(b - r^2))) \theta^4` has cube `b`. -/
theorem cavallo_cubic_root_cube_eq {K : Type*} [Field K] [Algebra ℚ K] {a b r : ℚ} {θ : K}
    (hb : b ≠ 0) (hbr : b - r ^ 2 ≠ 0) (hr : r ^ 3 - 3 * b * r + a * b = 0)
    (hθ : θ ^ 12 + algebraMap ℚ K a * θ ^ 6 + algebraMap ℚ K b = 0) :
    (algebraMap ℚ K (r / (b - r ^ 2)) * θ ^ 10 +
      algebraMap ℚ K ((-b ^ 2 + 3 * b * r ^ 2 - r ^ 4) / (b * (b - r ^ 2))) * θ ^ 4) ^ 3 =
        algebraMap ℚ K b := by
  have ha : a = (3 * b * r - r ^ 3) / b := by
    field_simp
    linear_combination hr
  let u : ℚ := r / (b - r ^ 2)
  let v : ℚ := (-b ^ 2 + 3 * b * r ^ 2 - r ^ 4) / (b * (b - r ^ 2))
  let c₁₂ : ℚ := 3 * u ^ 2 * v - a * u ^ 3
  let c₆ : ℚ := 3 * u * v ^ 2 - 3 * a * u ^ 2 * v + (a ^ 2 - b) * u ^ 3
  have hc₁₂ : c₁₂ + a * u ^ 3 = 3 * u ^ 2 * v := by dsimp [c₁₂]; ring
  have hc₆ : c₆ + a * c₁₂ + b * u ^ 3 = 3 * u * v ^ 2 := by dsimp [c₆, c₁₂]; ring
  have hc₀ : -1 + a * c₆ + b * c₁₂ = v ^ 3 := by
    dsimp [c₆, c₁₂, u, v]
    rw [ha]
    field_simp
    ring
  have hrem : -a + b * c₆ = 0 := by
    dsimp [c₆, u, v]
    rw [ha]
    field_simp
    ring
  have hpoly : (C u * X ^ 10 + C v * X ^ 4) ^ 3 - C b =
      (X ^ 12 + C a * X ^ 6 + C b) *
        (C (u ^ 3) * X ^ 18 + C c₁₂ * X ^ 12 + C c₆ * X ^ 6 - 1) := by
    have h₁ : C (c₁₂ + a * u ^ 3) = C (3 * u ^ 2 * v) := congrArg C hc₁₂
    have h₂ : C (c₆ + a * c₁₂ + b * u ^ 3) = C (3 * u * v ^ 2) := congrArg C hc₆
    have h₃ : C (-1 + a * c₆ + b * c₁₂) = C (v ^ 3) := congrArg C hc₀
    have h₄ : C (-a + b * c₆) = (0 : ℚ[X]) := by rw [hrem, C_0]
    simp only [map_add, map_mul, map_pow, map_one, map_neg, C_ofNat] at h₁ h₂ h₃ h₄ ⊢
    linear_combination
      -(X ^ 24 * h₁) - (X ^ 18 * h₂) - (X ^ 12 * h₃) - (X ^ 6 * h₄)
  have hev := congrArg (aeval θ) hpoly
  simp only [map_sub, map_add, map_mul, map_pow, map_one, aeval_C, aeval_X] at hev
  rw [hθ, zero_mul, sub_eq_zero] at hev
  exact hev

end CubicRadical

section Case1ResolventSextic

/-- The `X^3` coefficient `A = -2r(r^2 + 12b) / b` of the auxiliary resolvent sextic `S(x)`
when `r(x) = x^3 - 3bx + ab` has a rational root `r`. -/
@[expose] def resolventSexticCoeffA (b r : ℚ) : ℚ :=
  -2 * r * (r ^ 2 + 12 * b) / b

/-- Unfolding characterization of `resolventSexticCoeffA`. -/
theorem resolventSexticCoeffA_def (b r : ℚ) :
    resolventSexticCoeffA b r = -2 * r * (r ^ 2 + 12 * b) / b := rfl

/-- The constant coefficient `B = (r^2 - 4b)^3 / b^2` of the auxiliary resolvent sextic `S(x)`
when `r(x) = x^3 - 3bx + ab` has a rational root `r`. -/
@[expose] def resolventSexticCoeffB (b r : ℚ) : ℚ :=
  (r ^ 2 - 4 * b) ^ 3 / b ^ 2

/-- Unfolding characterization of `resolventSexticCoeffB`. -/
theorem resolventSexticCoeffB_def (b r : ℚ) :
    resolventSexticCoeffB b r = (r ^ 2 - 4 * b) ^ 3 / b ^ 2 := rfl

/-- The auxiliary resolvent sextic `S(x) = x^6 + A x^3 + B` arising when `r(x) = x^3 - 3bx + ab`
has a rational root `r`. -/
@[expose] noncomputable def resolventSexticRed (b r : ℚ) : ℚ[X] :=
  X ^ 6 + C (resolventSexticCoeffA b r) * X ^ 3 + C (resolventSexticCoeffB b r)

/-- Unfolding characterization of `resolventSexticRed`. -/
theorem resolventSexticRed_def (b r : ℚ) :
    resolventSexticRed b r =
      X ^ 6 + C (resolventSexticCoeffA b r) * X ^ 3 + C (resolventSexticCoeffB b r) := rfl

/-- `resolventSexticRed b r` is monic. -/
theorem monic_resolventSexticRed (b r : ℚ) : (resolventSexticRed b r).Monic := by
  rw [resolventSexticRed_def]
  monicity!

/-- `resolventSexticRed b r` has degree `6`. -/
theorem natDegree_resolventSexticRed (b r : ℚ) : (resolventSexticRed b r).natDegree = 6 := by
  rw [resolventSexticRed_def]
  compute_degree!

/-- For `S(x) = x^6 + A x^3 + B` in the reducible-`r(x)` branch (`b \neq 0`), Cavallo's square
invariant `3(4B - A^2)` equals `-3b (4(3r^2 + 4b) / b)^2`. -/
theorem resolventSexticRed_cavallo_d_eq {b r : ℚ} (hb : b ≠ 0) :
    3 * (4 * resolventSexticCoeffB b r - (resolventSexticCoeffA b r) ^ 2) =
      -3 * b * (4 * (3 * r ^ 2 + 4 * b) / b) ^ 2 := by
  rw [resolventSexticCoeffA_def, resolventSexticCoeffB_def]
  field_simp
  ring

/-- For `b \neq 0`, Cavallo's invariant `3(4B - A^2)` of `resolventSexticRed b r` is a rational
square if and only if `-3b` is a rational square. -/
theorem isSquare_resolventSexticRed_d_iff {b r : ℚ} (hb : b ≠ 0) :
    IsSquare (3 * (4 * resolventSexticCoeffB b r - (resolventSexticCoeffA b r) ^ 2)) ↔
      IsSquare (-3 * b) := by
  rw [resolventSexticRed_cavallo_d_eq hb]
  let k : ℚ := 4 * (3 * r ^ 2 + 4 * b) / b
  change IsSquare (-3 * b * k ^ 2) ↔ IsSquare (-3 * b)
  constructor
  · rintro ⟨c, hc⟩
    by_cases hk : k = 0
    · have hbr : 3 * r ^ 2 + 4 * b = 0 := by
        have hmul : 4 * (3 * r ^ 2 + 4 * b) = 0 := by
          have := congrArg (· * b) hk
          simpa [k, div_mul_cancel₀ _ hb] using this
        linarith
      exact ⟨3 * r / 2, by linarith⟩
    · refine ⟨c / k, ?_⟩
      field_simp
      linear_combination hc
  · rintro ⟨c, hc⟩
    exact ⟨c * k, by linear_combination k ^ 2 * hc⟩

end Case1ResolventSextic

section Case2aResolventDegree24

/-- The degree-`24` factor `S_1(x)` of the pair-sum resolvent of `x^{12} + a x^6 + b` when
`b = \beta^3`. -/
@[expose] noncomputable def resolventDegree24 (a b β : ℚ) : ℚ[X] :=
  X ^ 24 + C (18 * β) * X ^ 20 + C (4 * a) * X ^ 18 + C (267 * β ^ 2) * X ^ 16 +
    C (18 * a * β) * X ^ 14 + C (6 * a ^ 2 + 1018 * b) * X ^ 12 -
    C (762 * a * β ^ 2) * X ^ 10 + C (-18 * a ^ 2 * β + 3177 * b * β) * X ^ 8 +
    C (4 * a ^ 3 - 1042 * a * b) * X ^ 6 + C (267 * a ^ 2 * β ^ 2 + 228 * b * β ^ 2) * X ^ 4 +
    C (-18 * a ^ 3 * β + 72 * a * b * β) * X ^ 2 + C (a ^ 4 - 8 * a ^ 2 * b + 16 * b ^ 2)

/-- Unfolding characterization of `resolventDegree24`. -/
theorem resolventDegree24_def (a b β : ℚ) :
    resolventDegree24 a b β =
      X ^ 24 + C (18 * β) * X ^ 20 + C (4 * a) * X ^ 18 + C (267 * β ^ 2) * X ^ 16 +
        C (18 * a * β) * X ^ 14 + C (6 * a ^ 2 + 1018 * b) * X ^ 12 -
        C (762 * a * β ^ 2) * X ^ 10 + C (-18 * a ^ 2 * β + 3177 * b * β) * X ^ 8 +
        C (4 * a ^ 3 - 1042 * a * b) * X ^ 6 + C (267 * a ^ 2 * β ^ 2 + 228 * b * β ^ 2) * X ^ 4 +
        C (-18 * a ^ 3 * β + 72 * a * b * β) * X ^ 2 + C (a ^ 4 - 8 * a ^ 2 * b + 16 * b ^ 2) :=
  rfl

/-- `resolventDegree24 a b β` is monic. -/
theorem monic_resolventDegree24 (a b β : ℚ) : (resolventDegree24 a b β).Monic := by
  rw [resolventDegree24_def]
  monicity!

/-- `resolventDegree24 a b β` has degree `24`. -/
theorem natDegree_resolventDegree24 (a b β : ℚ) : (resolventDegree24 a b β).natDegree = 24 := by
  rw [resolventDegree24_def]
  compute_degree!

/-- The degree-`12` factor `S_0(t)` into which `S_1(x)` splits when `\beta = -3 t^2` and
`b = \beta^3`. -/
@[expose] noncomputable def resolventDegree12Factor (a t : ℚ) : ℚ[X] :=
  X ^ 12 + C (18 * t) * X ^ 10 + C (135 * t ^ 2) * X ^ 8 + C (2 * a + 486 * t ^ 3) * X ^ 6 +
    C (18 * a * t + 837 * t ^ 4) * X ^ 4 + C (27 * a * t ^ 2 + 486 * t ^ 5) * X ^ 2 +
    C (a ^ 2 + 108 * t ^ 6)

/-- Unfolding characterization of `resolventDegree12Factor`. -/
theorem resolventDegree12Factor_def (a t : ℚ) :
    resolventDegree12Factor a t =
      X ^ 12 + C (18 * t) * X ^ 10 + C (135 * t ^ 2) * X ^ 8 + C (2 * a + 486 * t ^ 3) * X ^ 6 +
        C (18 * a * t + 837 * t ^ 4) * X ^ 4 + C (27 * a * t ^ 2 + 486 * t ^ 5) * X ^ 2 +
        C (a ^ 2 + 108 * t ^ 6) :=
  rfl

/-- `resolventDegree12Factor a t` is monic. -/
theorem monic_resolventDegree12Factor (a t : ℚ) : (resolventDegree12Factor a t).Monic := by
  rw [resolventDegree12Factor_def]
  monicity!

/-- `resolventDegree12Factor a t` has degree `12`. -/
theorem natDegree_resolventDegree12Factor (a t : ℚ) :
    (resolventDegree12Factor a t).natDegree = 12 := by
  rw [resolventDegree12Factor_def]
  compute_degree!

/-- When `\beta = -3 q^2` and `b = \beta^3`, the degree-`24` polynomial `S_1(x)` factors as the
product `S_0(q) * S_0(-q)` of two degree-`12` polynomials. -/
theorem resolventDegree24_eq_mul_of_cube_neg_three_sq (a q : ℚ) :
    resolventDegree24 a ((-3 * q ^ 2) ^ 3) (-3 * q ^ 2) =
      resolventDegree12Factor a q * resolventDegree12Factor a (-q) := by
  rw [resolventDegree24_def, resolventDegree12Factor_def, resolventDegree12Factor_def]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  ring

end Case2aResolventDegree24

section Case2bResolventSexticCube

/-- The auxiliary resolvent sextic `S(x)` arising when `b = \beta^3` is a rational cube. -/
@[expose] noncomputable def resolventSexticCube (a b β : ℚ) : ℚ[X] :=
  X ^ 6 - C (18 * β) * X ^ 4 + C (2 * a) * X ^ 3 + C (57 * β ^ 2) * X ^ 2 +
    C (18 * a * β) * X + C (a ^ 2 - 4 * b)

/-- Unfolding characterization of `resolventSexticCube`. -/
theorem resolventSexticCube_def (a b β : ℚ) :
    resolventSexticCube a b β =
      X ^ 6 - C (18 * β) * X ^ 4 + C (2 * a) * X ^ 3 + C (57 * β ^ 2) * X ^ 2 +
        C (18 * a * β) * X + C (a ^ 2 - 4 * b) :=
  rfl

/-- `resolventSexticCube a b β` is monic. -/
theorem monic_resolventSexticCube (a b β : ℚ) : (resolventSexticCube a b β).Monic := by
  rw [resolventSexticCube_def]
  monicity!

/-- `resolventSexticCube a b β` has degree `6`. -/
theorem natDegree_resolventSexticCube (a b β : ℚ) :
    (resolventSexticCube a b β).natDegree = 6 := by
  rw [resolventSexticCube_def]
  compute_degree!

/-- The cubic factor `x^3 + 6\beta x^2 + 9\beta^2 x + 4b - a^2` of the pair-product resolvent
`\widetilde{R}(x)` of `resolventSexticCube a b β`. -/
@[expose] noncomputable def resolventSexticCubePairProdCubic (a b β : ℚ) : ℚ[X] :=
  X ^ 3 + C (6 * β) * X ^ 2 + C (9 * β ^ 2) * X + C (4 * b - a ^ 2)

/-- Unfolding characterization of `resolventSexticCubePairProdCubic`. -/
theorem resolventSexticCubePairProdCubic_def (a b β : ℚ) :
    resolventSexticCubePairProdCubic a b β =
      X ^ 3 + C (6 * β) * X ^ 2 + C (9 * β ^ 2) * X + C (4 * b - a ^ 2) :=
  rfl

/-- `resolventSexticCubePairProdCubic a b β` is monic. -/
theorem monic_resolventSexticCubePairProdCubic (a b β : ℚ) :
    (resolventSexticCubePairProdCubic a b β).Monic := by
  rw [resolventSexticCubePairProdCubic_def]
  monicity!

/-- `resolventSexticCubePairProdCubic a b β` has degree `3`. -/
theorem natDegree_resolventSexticCubePairProdCubic (a b β : ℚ) :
    (resolventSexticCubePairProdCubic a b β).natDegree = 3 := by
  rw [resolventSexticCubePairProdCubic_def]
  compute_degree!

/-- The first degree-`6` factor `\widetilde{R}_1(x)` of the pair-product resolvent
`\widetilde{R}(x)` of `resolventSexticCube a b β`. -/
@[expose] noncomputable def resolventSexticCubePairProdFactor1 (a b β : ℚ) : ℚ[X] :=
  X ^ 6 - C (18 * β) * X ^ 5 + C (105 * β ^ 2) * X ^ 4 + C (-2 * a ^ 2 - 224 * b) * X ^ 3 +
    C (-18 * a ^ 2 * β + 216 * b * β) * X ^ 2 + C (24 * a ^ 2 * β ^ 2 - 96 * b * β ^ 2) * X +
    C (a ^ 4 - 8 * a ^ 2 * b + 16 * b ^ 2)

/-- Unfolding characterization of `resolventSexticCubePairProdFactor1`. -/
theorem resolventSexticCubePairProdFactor1_def (a b β : ℚ) :
    resolventSexticCubePairProdFactor1 a b β =
      X ^ 6 - C (18 * β) * X ^ 5 + C (105 * β ^ 2) * X ^ 4 + C (-2 * a ^ 2 - 224 * b) * X ^ 3 +
        C (-18 * a ^ 2 * β + 216 * b * β) * X ^ 2 + C (24 * a ^ 2 * β ^ 2 - 96 * b * β ^ 2) * X +
        C (a ^ 4 - 8 * a ^ 2 * b + 16 * b ^ 2) :=
  rfl

/-- `resolventSexticCubePairProdFactor1 a b β` is monic. -/
theorem monic_resolventSexticCubePairProdFactor1 (a b β : ℚ) :
    (resolventSexticCubePairProdFactor1 a b β).Monic := by
  rw [resolventSexticCubePairProdFactor1_def]
  monicity!

/-- `resolventSexticCubePairProdFactor1 a b β` has degree `6`. -/
theorem natDegree_resolventSexticCubePairProdFactor1 (a b β : ℚ) :
    (resolventSexticCubePairProdFactor1 a b β).natDegree = 6 := by
  rw [resolventSexticCubePairProdFactor1_def]
  compute_degree!

/-- The second degree-`6` factor `\widetilde{R}_2(x)` of the pair-product resolvent
`\widetilde{R}(x)` of `resolventSexticCube a b β`. -/
@[expose] noncomputable def resolventSexticCubePairProdFactor2 (a b β : ℚ) : ℚ[X] :=
  X ^ 6 + C (30 * β) * X ^ 5 + C (297 * β ^ 2) * X ^ 4 + C (-2 * a ^ 2 + 1088 * b) * X ^ 3 +
    C (78 * a ^ 2 * β + 984 * b * β) * X ^ 2 + C (-72 * a ^ 2 * β ^ 2 + 288 * b * β ^ 2) * X +
    C (a ^ 4 - 8 * a ^ 2 * b + 16 * b ^ 2)

/-- Unfolding characterization of `resolventSexticCubePairProdFactor2`. -/
theorem resolventSexticCubePairProdFactor2_def (a b β : ℚ) :
    resolventSexticCubePairProdFactor2 a b β =
      X ^ 6 + C (30 * β) * X ^ 5 + C (297 * β ^ 2) * X ^ 4 + C (-2 * a ^ 2 + 1088 * b) * X ^ 3 +
        C (78 * a ^ 2 * β + 984 * b * β) * X ^ 2 + C (-72 * a ^ 2 * β ^ 2 + 288 * b * β ^ 2) * X +
        C (a ^ 4 - 8 * a ^ 2 * b + 16 * b ^ 2) :=
  rfl

/-- `resolventSexticCubePairProdFactor2 a b β` is monic. -/
theorem monic_resolventSexticCubePairProdFactor2 (a b β : ℚ) :
    (resolventSexticCubePairProdFactor2 a b β).Monic := by
  rw [resolventSexticCubePairProdFactor2_def]
  monicity!

/-- `resolventSexticCubePairProdFactor2 a b β` has degree `6`. -/
theorem natDegree_resolventSexticCubePairProdFactor2 (a b β : ℚ) :
    (resolventSexticCubePairProdFactor2 a b β).natDegree = 6 := by
  rw [resolventSexticCubePairProdFactor2_def]
  compute_degree!

/-- The cubic factor `\widetilde{R}_0(t)` into which `\widetilde{R}_2(x)` splits when
`3b(4b - a^2)` is a rational square. -/
@[expose] noncomputable def resolventCubicSplitFactor (u t : ℚ) : ℚ[X] :=
  X ^ 3 + C (15 * u ^ 2 / (4 - 3 * t ^ 2)) * X ^ 2 +
    C (18 * (t + 2) * u ^ 4 / (4 - 3 * t ^ 2) ^ 2) * X +
    C (3 * t ^ 2 * u ^ 6 / (4 - 3 * t ^ 2) ^ 3)

/-- Unfolding characterization of `resolventCubicSplitFactor`. -/
theorem resolventCubicSplitFactor_def (u t : ℚ) :
    resolventCubicSplitFactor u t =
      X ^ 3 + C (15 * u ^ 2 / (4 - 3 * t ^ 2)) * X ^ 2 +
        C (18 * (t + 2) * u ^ 4 / (4 - 3 * t ^ 2) ^ 2) * X +
        C (3 * t ^ 2 * u ^ 6 / (4 - 3 * t ^ 2) ^ 3) :=
  rfl

/-- `resolventCubicSplitFactor u t` is monic. -/
theorem monic_resolventCubicSplitFactor (u t : ℚ) : (resolventCubicSplitFactor u t).Monic := by
  rw [resolventCubicSplitFactor_def]
  monicity!

/-- `resolventCubicSplitFactor u t` has degree `3`. -/
theorem natDegree_resolventCubicSplitFactor (u t : ℚ) :
    (resolventCubicSplitFactor u t).natDegree = 3 := by
  rw [resolventCubicSplitFactor_def]
  compute_degree!

/-- For every rational number `q`, `4 - 3 q^2 \neq 0` (since `4/3` is not a rational square). -/
theorem four_sub_three_sq_ne_zero (q : ℚ) : 4 - 3 * q ^ 2 ≠ 0 := by
  intro h0
  have hq : 3 * q ^ 2 = 4 := by linarith
  have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have hzz : 3 * q.num ^ 2 = 4 * (q.den : ℤ) ^ 2 := by
    have hq' := congrArg (fun x : ℚ ↦ x * (q.den : ℚ) ^ 2) hq
    have hl : 3 * q ^ 2 * (q.den : ℚ) ^ 2 = 3 * (q * (q.den : ℚ)) ^ 2 := by ring
    rw [hl, hmul] at hq'
    exact_mod_cast hq'
  have hnn : 3 * q.num.natAbs ^ 2 = 4 * q.den ^ 2 := by
    have h1 := congrArg Int.natAbs hzz
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have h3den2 : 3 ∣ 4 * q.den ^ 2 := ⟨q.num.natAbs ^ 2, hnn.symm⟩
  have h3den : 3 ∣ q.den := by
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h3den2 with h34 | h3d2
    · omega
    · exact (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h3d2)
  obtain ⟨k, hk⟩ := h3den
  have h3num2 : 3 ∣ q.num.natAbs ^ 2 := ⟨4 * k ^ 2, by
    have hnn' : 3 * q.num.natAbs ^ 2 = 3 * (3 * (4 * k ^ 2)) := by
      rw [hnn, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) hnn'⟩
  have h3num : 3 ∣ q.num.natAbs := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) h3num2
  exact Nat.Prime.not_dvd_one (by decide : Nat.Prime 3)
    (q.reduced ▸ Nat.dvd_gcd h3num (hk ▸ dvd_mul_right 3 k))

/-- Under the parametrization `a = u^3 / (4 - 3q^2)`, `\beta = u^2 / (4 - 3q^2)`, and
`b = \beta^3`, the sextic factor `\widetilde{R}_2(x)` splits as the product
`\widetilde{R}_0(q) * \widetilde{R}_0(-q)` of two cubic polynomials. -/
theorem resolventSexticCubePairProdFactor2_eq_mul (u q : ℚ) :
    let d : ℚ := 4 - 3 * q ^ 2
    let a : ℚ := u ^ 3 / d
    let β : ℚ := u ^ 2 / d
    resolventSexticCubePairProdFactor2 a (β ^ 3) β =
      resolventCubicSplitFactor u q * resolventCubicSplitFactor u (-q) := by
  intro d a β
  have hd : d ≠ 0 := four_sub_three_sq_ne_zero q
  have hd' : 4 - 3 * (-q) ^ 2 ≠ 0 := four_sub_three_sq_ne_zero (-q)
  rw [resolventSexticCubePairProdFactor2_def, resolventCubicSplitFactor_def,
    resolventCubicSplitFactor_def]
  have hc5 : 30 * β = 15 * u ^ 2 / (4 - 3 * q ^ 2) + 15 * u ^ 2 / (4 - 3 * (-q) ^ 2) := by
    dsimp [β, d] at hd hd' ⊢; field_simp; ring
  have hc4 : 297 * β ^ 2 =
      18 * (q + 2) * u ^ 4 / (4 - 3 * q ^ 2) ^ 2 +
        15 * u ^ 2 / (4 - 3 * q ^ 2) * (15 * u ^ 2 / (4 - 3 * (-q) ^ 2)) +
        18 * (-q + 2) * u ^ 4 / (4 - 3 * (-q) ^ 2) ^ 2 := by
    dsimp [β, d] at hd hd' ⊢; field_simp; ring
  have hc3 : -2 * a ^ 2 + 1088 * β ^ 3 =
      3 * q ^ 2 * u ^ 6 / (4 - 3 * q ^ 2) ^ 3 +
        18 * (q + 2) * u ^ 4 / (4 - 3 * q ^ 2) ^ 2 * (15 * u ^ 2 / (4 - 3 * (-q) ^ 2)) +
        15 * u ^ 2 / (4 - 3 * q ^ 2) * (18 * (-q + 2) * u ^ 4 / (4 - 3 * (-q) ^ 2) ^ 2) +
        3 * (-q) ^ 2 * u ^ 6 / (4 - 3 * (-q) ^ 2) ^ 3 := by
    dsimp [a, β, d] at hd hd' ⊢; field_simp; ring
  have hc2 : 78 * a ^ 2 * β + 984 * β ^ 3 * β =
      3 * q ^ 2 * u ^ 6 / (4 - 3 * q ^ 2) ^ 3 * (15 * u ^ 2 / (4 - 3 * (-q) ^ 2)) +
        18 * (q + 2) * u ^ 4 / (4 - 3 * q ^ 2) ^ 2 *
          (18 * (-q + 2) * u ^ 4 / (4 - 3 * (-q) ^ 2) ^ 2) +
        15 * u ^ 2 / (4 - 3 * q ^ 2) * (3 * (-q) ^ 2 * u ^ 6 / (4 - 3 * (-q) ^ 2) ^ 3) := by
    dsimp [a, β, d] at hd hd' ⊢; field_simp; ring
  have hc1 : -72 * a ^ 2 * β ^ 2 + 288 * β ^ 3 * β ^ 2 =
      3 * q ^ 2 * u ^ 6 / (4 - 3 * q ^ 2) ^ 3 *
          (18 * (-q + 2) * u ^ 4 / (4 - 3 * (-q) ^ 2) ^ 2) +
        18 * (q + 2) * u ^ 4 / (4 - 3 * q ^ 2) ^ 2 *
          (3 * (-q) ^ 2 * u ^ 6 / (4 - 3 * (-q) ^ 2) ^ 3) := by
    dsimp [a, β, d] at hd hd' ⊢; field_simp; ring
  have hc0 : a ^ 4 - 8 * a ^ 2 * β ^ 3 + 16 * (β ^ 3) ^ 2 =
      3 * q ^ 2 * u ^ 6 / (4 - 3 * q ^ 2) ^ 3 *
        (3 * (-q) ^ 2 * u ^ 6 / (4 - 3 * (-q) ^ 2) ^ 3) := by
    dsimp [a, β, d] at hd hd' ⊢; field_simp; ring
  rw [hc5, hc4, hc3, hc2, hc1, hc0]
  simp only [map_add, map_mul]
  ring

end Case2bResolventSexticCube

section ResultantInstantiations

/-- Specialization of the pair-sum resultant square identity (`n = 12`) to the separable dodecic
trinomial `f(x) = x^{12} + a x^6 + b \in \mathbb{Q}[x]`. -/
theorem pairSum_galoisResolvent_sq_resultant_dodecic {a b : ℚ}
    (hsep : (X ^ 12 + C a * X ^ 6 + C b : ℚ[X]).Separable) :
    let f : ℚ[X] := X ^ 12 + C a * X ^ 6 + C b
    C ((2 : ℚ) ^ 12) * f.comp (C (2⁻¹ : ℚ) * X) *
        (f.galoisResolvent (pairSumInv ℚ 12 (by decide))) ^ 2 =
      (f.map C).resultant ((f.map C).comp (C X - X)) 12 12 := by
  intro f
  have hmon : f.Monic := by dsimp [f]; monicity!
  have hdeg : f.natDegree = 12 := by dsimp [f]; compute_degree!
  exact pairSum_galoisResolvent_sq_resultant (by rw [ringChar.eq_zero]; norm_num)
    hmon hsep (by decide : 2 ≤ 12) hdeg

/-- Specialization of the pair-product resultant square identity (`n = 6`) to `resolventSexticCube
a b β` whenever it is separable. -/
theorem pairProd_galoisResolvent_sq_resultant_resolventSexticCube {a b β : ℚ}
    (hsep : (resolventSexticCube a b β).Separable) :
    let S : ℚ[X] := resolventSexticCube a b β
    (S.map C).resultant (C X - X ^ 2) 6 2 *
        (S.galoisResolvent (pairProdInv ℚ 6 (by decide))) ^ 2 =
      (S.map C).resultant
        (∑ k ∈ Finset.range 7, C (C (S.coeff k) * X ^ k) * X ^ (6 - k)) 6 6 := by
  intro S
  exact pairProd_galoisResolvent_sq_resultant (monic_resolventSexticCube a b β) hsep
    (by decide : 2 ≤ 6) (natDegree_resolventSexticCube a b β)

end ResultantInstantiations

end Papers.arxiv_2410_00870

end
