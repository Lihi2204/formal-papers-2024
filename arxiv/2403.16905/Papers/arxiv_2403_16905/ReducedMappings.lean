module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Properties of some dynamical systems for three collapsing inelastic particles",
   arXiv:2403.16905, https://arxiv.org/abs/2403.16905, DOI:
   https://doi.org/10.1016/j.physd.2024.134477. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Leading-Order Two-Dimensional Collision Mappings and Relevant Domain

This module formalizes the leading-order two-dimensional one-collision and two-collision mappings,
the Appendix A.1 radical identities for the double iteration, the maximal forward-invariant domain
$\mathcal{D}$, and the relevant positivity domain (Proposition 3) from Section 3 and Appendix A.1 of
Théophile Dolmaire and Juan J. L. Velázquez, *Properties of some dynamical systems for three
collapsing inelastic particles* (`arXiv:2403.16905v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_16905.reducedAlpha`: angular restitution parameter
  `α = ((1 + r) / 2) (-cos θ̄)`.
* `Papers.arxiv_2403_16905.oneCollisionDenom`,
  `Papers.arxiv_2403_16905.oneCollisionMap`,
  `Papers.arxiv_2403_16905.IsOneCollisionWellDefined`: Definition 4 leading-order one-collision
  mapping `(φ₁, φ₂) ↦ (φ₁', φ₂')` and its domain predicate.
* `Papers.arxiv_2403_16905.twoCollisionMap`,
  `Papers.arxiv_2403_16905.IsTwoCollisionWellDefined`,
  `Papers.arxiv_2403_16905.twoCollisionDomain`: Definition 5 leading-order two-collision mapping
  `(φ₁, φ₂) ↦ (φ₁'', φ₂'')` and largest forward-invariant well-posedness domain `𝒟 ⊆ (ℝ₊)²`.
* `Papers.arxiv_2403_16905.twoCollisionRadicandNum`,
  `Papers.arxiv_2403_16905.twoCollisionR1`,
  `Papers.arxiv_2403_16905.one_sub_two_mul_a_oneCollisionMap_snd`,
  `Papers.arxiv_2403_16905.twoCollisionMap_fst_eq_R1`,
  `Papers.arxiv_2403_16905.twoCollisionMap_snd_eq_R1`: Appendix A.1 explicit algebraic expansion
  of `1 - 2 a φ₂'` and `R₁`-formulas for `φ₁''` and `φ₂''`.
* `Papers.arxiv_2403_16905.twoCollisionMap_relevant_domain_sharp`,
  `Papers.arxiv_2403_16905.twoCollisionMap_relevant_domain`: Proposition 3 necessary bounds on
  `(φ_{1,0}, φ_{2,0})` for strict positivity of the first and second iterates.

## Source correspondence

* Section 3.1 (`Article_formel.tex:580-602`), Definition 4: `reducedAlpha`, `oneCollisionDenom`,
  `oneCollisionMap`,
  `IsOneCollisionWellDefined`.
* Section 3.2 (`Article_formel.tex:628-703`) and Appendix A.1
  (`\label{APPENSS___CalcuDbIteExpre}`, `Article_formel.tex:1448-1465`), Definition 5 and equations
  `\label{EQUATSS4.1DbIteTerme1-2aP}`, `\label{SECT6EquatDefinPhi_2Secde}`: `twoCollisionMap`,
  `twoCollisionMap_fst_eq`, `twoCollisionMap_snd_eq`, `twoCollisionRadicandNum`, `twoCollisionR1`,
  `one_sub_two_mul_a_oneCollisionMap_snd`, `twoCollisionMap_fst_eq_R1`,
  `twoCollisionMap_snd_eq_R1`.
* Section 3.3 (`\label{SSSCT4.1.3PremiProprDbIte}`, `Article_formel.tex:710-756`), Proposition
  3: `erratum_prop3_nonstrict_boundary_counterexample`,
  `twoCollisionMap_relevant_domain_sharp`, `twoCollisionMap_relevant_domain`.
* Section 3.4 (`\label{SSSCT4.1.4NumerConjectuDCM}`, `Article_formel.tex:1020-1031`):
  `IsTwoCollisionWellDefined`, `twoCollisionDomain`, `twoCollisionDomain_mapsTo`,
  `subset_twoCollisionDomain_of_mapsTo`.

## Formalization Notes

* In Section 3.3 of `arXiv:2403.16905v1` (`Article_formel.tex:746-756`), Proposition 3 states
  that preserving non-negativity (`φ₁, φ₂ ≥ 0`) across
  the first and second iterates requires `φ_{2,0} ≤ 1/(2b) - α²(φ₁ + 1/T)² / (2b(α + 1/T - r)²)`.
  First, when boundary zeros `φ₁' = 0` (`1 - 2b φ₂ = 0`) are permitted under weak non-negativity,
  the symmetric boundary fixed point `p_up = (0, 1/(2b))` (studied in Proposition 5 of the same
  paper) has well-defined non-negative first and second iterates `(0, 1/(2b))` while violating this
  upper bound whenever `α > 0` (`erratum_prop3_nonstrict_boundary_counterexample`). Second, in the
  algebraic rearrangement on line 724, `r √(1 - 2b φ₂) ≤ α ((α + 1/T) √(1 - 2b φ₂) - φ₁ - 1/T)`
  gives coefficient `α(α + 1/T) - r` rather than `α + 1/T - r`. Requiring strict positivity
  `φ₁' > 0` and `φ₁'' > 0` (matching the physical domain of non-grazing infinitely colliding orbits
  on line 681), both the exact sharp inequality with denominator `(α(α + 1/T) - r)²` (which
  specializes at `φ₂ = 0` to `φ₁ < α - r/α`) and, since `0 < α < 1` implies
  `α(α + 1/T) - r ≤ α + 1/T - r`, the printed inequality hold
  (`twoCollisionMap_relevant_domain_sharp`, `twoCollisionMap_relevant_domain`).
-/

public section

namespace Papers.arxiv_2403_16905

/-! ### Angular parameter `α` and one-collision mapping -/

/-- Effective angular restitution parameter `α = ((1 + r) / 2) (-cos θ̄)` associated with
restitution coefficient `r` and limiting contact angle `θ̄`. -/
noncomputable def reducedAlpha (r θ : ℝ) : ℝ :=
  (1 + r) / 2 * (-Real.cos θ)

theorem reducedAlpha_def : reducedAlpha = fun r θ ↦ (1 + r) / 2 * (-Real.cos θ) := by rfl

theorem reducedAlpha_eq (r θ : ℝ) : reducedAlpha r θ = (1 + r) / 2 * (-Real.cos θ) := by rfl

@[simp, grind =]
theorem reducedAlpha_pi_div_two (r : ℝ) : reducedAlpha r (Real.pi / 2) = 0 := by
  simp [reducedAlpha]

/-- Nonnegativity of `reducedAlpha r θ` for `r > 0` and `θ ∈ [π / 2, π]`. -/
theorem reducedAlpha_nonneg {r θ : ℝ} (hr : 0 ≤ r)
    (hθ : θ ∈ Set.Icc (Real.pi / 2) Real.pi) : 0 ≤ reducedAlpha r θ := by
  rw [reducedAlpha_eq]
  have hcos : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1
    (by linarith [hθ.2, Real.pi_pos])
  have h1 : 0 ≤ (1 + r) / 2 := by linarith
  exact mul_nonneg h1 (neg_nonneg.mpr hcos)

/-- Strict positivity of `reducedAlpha r θ` for `r > -1` and `θ ∈ (π / 2, π]`. -/
theorem reducedAlpha_pos {r θ : ℝ} (hr : 0 < 1 + r)
    (hθ : θ ∈ Set.Ioc (Real.pi / 2) Real.pi) : 0 < reducedAlpha r θ := by
  rw [reducedAlpha_eq]
  have hcos : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1
    (by linarith [hθ.2, Real.pi_pos])
  exact mul_pos (half_pos hr) (neg_pos.mpr hcos)

/-- Strict upper bound `reducedAlpha r θ < 1` for `r ∈ (0, 1)` and any angle `θ`. -/
theorem reducedAlpha_lt_one {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (θ : ℝ) :
    reducedAlpha r θ < 1 := by
  rw [reducedAlpha_eq]
  have hcos : -Real.cos θ ≤ 1 := by linarith [Real.neg_one_le_cos θ]
  have h1 : 0 < (1 + r) / 2 := by linarith
  have hlt : (1 + r) / 2 < 1 := by linarith
  calc
    (1 + r) / 2 * (-Real.cos θ) ≤ (1 + r) / 2 * 1 := mul_le_mul_of_nonneg_left hcos h1.le
    _ < 1 := by linarith

/-- Denominator `(α + 1 / T) √(1 - 2 b φ₂) - φ₁ - 1 / T` of the leading-order one-collision
mapping, with `α = reducedAlpha r θ` and `T = b / a`. -/
noncomputable def oneCollisionDenom (r a b θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (reducedAlpha r θ + 1 / (b / a)) * Real.sqrt (1 - 2 * b * p.2) - p.1 - 1 / (b / a)

theorem oneCollisionDenom_def :
    oneCollisionDenom = fun r a b θ p ↦
      (reducedAlpha r θ + 1 / (b / a)) * Real.sqrt (1 - 2 * b * p.2) - p.1 - 1 / (b / a) := by
  rfl

theorem oneCollisionDenom_eq (r a b θ : ℝ) (p : ℝ × ℝ) :
    oneCollisionDenom r a b θ p =
      (reducedAlpha r θ + 1 / (b / a)) * Real.sqrt (1 - 2 * b * p.2) - p.1 - 1 / (b / a) := by
  rfl

@[simp, grind =]
theorem oneCollisionDenom_snd_zero (r a b θ x : ℝ) :
    oneCollisionDenom r a b θ (x, 0) = reducedAlpha r θ - x := by
  rw [oneCollisionDenom_eq]
  simp only [mul_zero, sub_zero, Real.sqrt_one, mul_one]
  ring

/-- Leading-order one-collision mapping `(φ₁, φ₂) ↦ (φ₁', φ₂')` describing a single `0`–`2`
collision in the nearly-linear inelastic collapse regime with limiting squared relative speeds `a`
and `b` (`T = b / a`) and limiting angle `θ`. -/
noncomputable def oneCollisionMap (r a b θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let α := reducedAlpha r θ
  let T := b / a
  let s := Real.sqrt (1 - 2 * b * p.2)
  let denom := (α + 1 / T) * s - p.1 - 1 / T
  (r * s / denom, (1 - s) / b * (p.1 + 1 / (2 * T) * (1 - s)) / denom ^ 2)

theorem oneCollisionMap_def :
    oneCollisionMap = fun r a b θ p ↦
      let α := reducedAlpha r θ
      let T := b / a
      let s := Real.sqrt (1 - 2 * b * p.2)
      let denom := (α + 1 / T) * s - p.1 - 1 / T
      (r * s / denom, (1 - s) / b * (p.1 + 1 / (2 * T) * (1 - s)) / denom ^ 2) := by
  rfl

theorem oneCollisionMap_fst (r a b θ : ℝ) (p : ℝ × ℝ) :
    (oneCollisionMap r a b θ p).1 =
      r * Real.sqrt (1 - 2 * b * p.2) / oneCollisionDenom r a b θ p := by rfl

theorem oneCollisionMap_snd (r a b θ : ℝ) (p : ℝ × ℝ) :
    (oneCollisionMap r a b θ p).2 =
      (1 - Real.sqrt (1 - 2 * b * p.2)) / b *
        (p.1 + 1 / (2 * (b / a)) * (1 - Real.sqrt (1 - 2 * b * p.2))) /
        (oneCollisionDenom r a b θ p) ^ 2 := by rfl

@[simp, grind =]
theorem oneCollisionMap_snd_zero (r a b θ x : ℝ) :
    oneCollisionMap r a b θ (x, 0) = (r / (reducedAlpha r θ - x), 0) := by
  ext <;> simp [oneCollisionMap_fst, oneCollisionMap_snd]

/-- Algebraic well-definedness of `oneCollisionMap r a b θ` at `p`: nonnegative radicand
`0 ≤ 1 - 2 b p.2` and nonzero denominator `oneCollisionDenom r a b θ p ≠ 0`. -/
def IsOneCollisionWellDefined (r a b θ : ℝ) (p : ℝ × ℝ) : Prop :=
  0 ≤ 1 - 2 * b * p.2 ∧ oneCollisionDenom r a b θ p ≠ 0

theorem isOneCollisionWellDefined_def (r a b θ : ℝ) (p : ℝ × ℝ) :
    IsOneCollisionWellDefined r a b θ p =
      (0 ≤ 1 - 2 * b * p.2 ∧ oneCollisionDenom r a b θ p ≠ 0) := by rfl

@[simp, grind =]
theorem isOneCollisionWellDefined_iff (r a b θ : ℝ) (p : ℝ × ℝ) :
    IsOneCollisionWellDefined r a b θ p ↔
      0 ≤ 1 - 2 * b * p.2 ∧ oneCollisionDenom r a b θ p ≠ 0 := by rfl

/-! ### Two-collision mapping and Appendix A.1 radical identities -/

/-- Leading-order two-collision mapping `(φ₁, φ₂) ↦ (φ₁'', φ₂'')` describing a consecutive pair of
collisions `0`–`2` followed by `0`–`1` (where `a` and `b` are exchanged). -/
noncomputable def twoCollisionMap (r a b θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  oneCollisionMap r b a θ (oneCollisionMap r a b θ p)

theorem twoCollisionMap_def :
    twoCollisionMap = fun r a b θ p ↦ oneCollisionMap r b a θ (oneCollisionMap r a b θ p) := by
  rfl

theorem twoCollisionMap_apply (r a b θ : ℝ) (p : ℝ × ℝ) :
    twoCollisionMap r a b θ p = oneCollisionMap r b a θ (oneCollisionMap r a b θ p) := by rfl

@[simp, grind =]
theorem twoCollisionMap_symm_eq_iterate (r b θ : ℝ) (p : ℝ × ℝ) :
    twoCollisionMap r b b θ p = (oneCollisionMap r b b θ)^[2] p := by rfl

/-- Explicit first-coordinate formula for `twoCollisionMap` matching Definition 5 in terms of
`T = b / a` and `(φ₁', φ₂') = oneCollisionMap r a b θ p`. -/
theorem twoCollisionMap_fst_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (r θ : ℝ) (p : ℝ × ℝ) :
    let α := reducedAlpha r θ
    let T := b / a
    let p' := oneCollisionMap r a b θ p
    (twoCollisionMap r a b θ p).1 =
      r * Real.sqrt (1 - 2 * a * p'.2) /
        ((α + T) * Real.sqrt (1 - 2 * a * p'.2) - p'.1 - T) := by
  have hT : 1 / (a / b) = b / a := by field_simp [ha, hb]
  simp only [twoCollisionMap_apply, oneCollisionMap_fst, oneCollisionDenom_eq, hT]

/-- Explicit second-coordinate formula for `twoCollisionMap` matching Definition 5 in terms of
`T = b / a` and `(φ₁', φ₂') = oneCollisionMap r a b θ p`. -/
theorem twoCollisionMap_snd_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (r θ : ℝ) (p : ℝ × ℝ) :
    let α := reducedAlpha r θ
    let T := b / a
    let p' := oneCollisionMap r a b θ p
    (twoCollisionMap r a b θ p).2 =
      (1 - Real.sqrt (1 - 2 * (b / T) * p'.2)) / (b / T) *
        (p'.1 + T / 2 * (1 - Real.sqrt (1 - 2 * (b / T) * p'.2))) /
        ((α + T) * Real.sqrt (1 - 2 * (b / T) * p'.2) - T - p'.1) ^ 2 := by
  have hT : 1 / (a / b) = b / a := by field_simp [ha, hb]
  have hbT : b / (b / a) = a := by field_simp [ha, hb]
  have h2T : 1 / (2 * (a / b)) = b / a / 2 := by field_simp [ha, hb]
  simp only [twoCollisionMap_apply, oneCollisionMap_snd, oneCollisionDenom_eq, hT, hbT, h2T]
  ring_nf

@[simp, grind =]
theorem twoCollisionMap_snd_zero_snd (r a b θ x : ℝ) :
    (twoCollisionMap r a b θ (x, 0)).2 = 0 := by
  simp [twoCollisionMap_apply]

/-- First coordinate of `twoCollisionMap` along the invariant line `φ₂ = 0`. -/
theorem twoCollisionMap_snd_zero_fst (r a b θ x : ℝ) :
    (twoCollisionMap r a b θ (x, 0)).1 =
      r / (reducedAlpha r θ - r / (reducedAlpha r θ - x)) := by
  simp [twoCollisionMap_apply]

/-- Rational normal form of `(twoCollisionMap r a b θ (x, 0)).1` whenever `reducedAlpha r θ ≠ x`. -/
theorem twoCollisionMap_snd_zero_fst_eq_div (r a b θ x : ℝ)
    (hx : reducedAlpha r θ - x ≠ 0) :
    (twoCollisionMap r a b θ (x, 0)).1 =
      r * (reducedAlpha r θ - x) /
        (reducedAlpha r θ * (reducedAlpha r θ - x) - r) := by
  rw [twoCollisionMap_snd_zero_fst]
  by_cases hden : reducedAlpha r θ * (reducedAlpha r θ - x) - r = 0
  · have hsub : reducedAlpha r θ - r / (reducedAlpha r θ - x) = 0 := by
      field_simp [hx]
      linarith
    simp [hden, hsub]
  · field_simp [hx, hden]

/-- Polynomial-radical numerator `α(α + 2/T)(1 - ζ) - 2α(φ₁ + 1/T)√(1 - ζ) + φ₁²` appearing in
Appendix A.1's simplification of `1 - 2 a φ₂'`, where `ζ = 2 b φ₂` and `T = b / a`. -/
noncomputable def twoCollisionRadicandNum (r a b θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  let α := reducedAlpha r θ
  let T := b / a
  let ζ := 2 * b * p.2
  α * (α + 2 / T) * (1 - ζ) - 2 * α * (p.1 + 1 / T) * Real.sqrt (1 - ζ) + p.1 ^ 2

theorem twoCollisionRadicandNum_def (r a b θ : ℝ) (p : ℝ × ℝ) :
    twoCollisionRadicandNum r a b θ p =
      reducedAlpha r θ * (reducedAlpha r θ + 2 / (b / a)) * (1 - 2 * b * p.2) -
        2 * reducedAlpha r θ * (p.1 + 1 / (b / a)) * Real.sqrt (1 - 2 * b * p.2) + p.1 ^ 2 := by
  rfl

/-- Square-root auxiliary quantity `R₁ = √(twoCollisionRadicandNum r a b θ p)` used to express the
explicit composite coordinates of `twoCollisionMap`. -/
noncomputable def twoCollisionR1 (r a b θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (twoCollisionRadicandNum r a b θ p)

theorem twoCollisionR1_def (r a b θ : ℝ) (p : ℝ × ℝ) :
    twoCollisionR1 r a b θ p = Real.sqrt (twoCollisionRadicandNum r a b θ p) := by rfl

/-- Appendix A.1 identity expressing `1 - 2 a φ₂'` as `denom⁻² * twoCollisionRadicandNum`. -/
theorem one_sub_two_mul_a_oneCollisionMap_snd {r a b θ : ℝ} {p : ℝ × ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hζ : 0 ≤ 1 - 2 * b * p.2)
    (hden : oneCollisionDenom r a b θ p ≠ 0) :
    1 - 2 * a * (oneCollisionMap r a b θ p).2 =
      (oneCollisionDenom r a b θ p)⁻¹ ^ 2 * twoCollisionRadicandNum r a b θ p := by
  rw [oneCollisionMap_snd, twoCollisionRadicandNum_def, oneCollisionDenom_eq]
  set s := Real.sqrt (1 - 2 * b * p.2)
  have hs2 : s ^ 2 = 1 - 2 * b * p.2 := Real.sq_sqrt hζ
  set T := b / a
  have hT : T ≠ 0 := div_ne_zero hb ha
  have hab : a / b = 1 / T := by
    dsimp only [T]
    field_simp [ha, hb]
  set D := (reducedAlpha r θ + 1 / T) * s - p.1 - 1 / T
  have hD_ne : D ≠ 0 := hden
  have h2a : 2 * a * ((1 - s) / b * (p.1 + 1 / (2 * T) * (1 - s)) / D ^ 2) =
      2 * (1 / T) * (1 - s) * (p.1 + 1 / (2 * T) * (1 - s)) / D ^ 2 := by
    calc
      2 * a * ((1 - s) / b * (p.1 + 1 / (2 * T) * (1 - s)) / D ^ 2)
          = 2 * (a / b) * (1 - s) * (p.1 + 1 / (2 * T) * (1 - s)) / D ^ 2 := by ring
      _ = 2 * (1 / T) * (1 - s) * (p.1 + 1 / (2 * T) * (1 - s)) / D ^ 2 := by rw [hab]
  rw [h2a, ← hs2]
  apply mul_left_cancel₀ (pow_ne_zero 2 hD_ne)
  have hLHS :
      D ^ 2 * (1 - 2 * (1 / T) * (1 - s) * (p.1 + 1 / (2 * T) * (1 - s)) / D ^ 2) =
        D ^ 2 - 2 * (1 / T) * (1 - s) * (p.1 + 1 / (2 * T) * (1 - s)) := by
    field_simp [hD_ne]
  have hRHS :
      D ^ 2 * (D⁻¹ ^ 2 *
          (reducedAlpha r θ * (reducedAlpha r θ + 2 / T) * s ^ 2 -
            2 * reducedAlpha r θ * (p.1 + 1 / T) * s + p.1 ^ 2)) =
        reducedAlpha r θ * (reducedAlpha r θ + 2 / T) * s ^ 2 -
          2 * reducedAlpha r θ * (p.1 + 1 / T) * s + p.1 ^ 2 := by
    field_simp [hD_ne]
  rw [hLHS, hRHS]
  dsimp only [D]
  field_simp [hT]
  ring

/-- Composite radical formula for `(twoCollisionMap r a b θ p).1` in terms of `twoCollisionR1` and
`|oneCollisionDenom r a b θ p|`. -/
theorem twoCollisionMap_fst_eq_R1 {r a b θ : ℝ} {p : ℝ × ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hζ : 0 ≤ 1 - 2 * b * p.2)
    (hden : oneCollisionDenom r a b θ p ≠ 0) :
    let α := reducedAlpha r θ
    let T := b / a
    let p' := oneCollisionMap r a b θ p
    let D := |oneCollisionDenom r a b θ p|
    let R₁ := twoCollisionR1 r a b θ p
    (twoCollisionMap r a b θ p).1 =
      r * R₁ / ((α + T) * R₁ - (T + p'.1) * D) := by
  intro α T p' D R₁
  have h12 := one_sub_two_mul_a_oneCollisionMap_snd ha hb hζ hden
  have hsqrt :
      Real.sqrt (1 - 2 * a * p'.2) = R₁ / D := by
    dsimp only [p', R₁, D]
    rw [h12, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_inv, twoCollisionR1_def]
    ring
  have hfst :
      (twoCollisionMap r a b θ p).1 =
        r * Real.sqrt (1 - 2 * a * p'.2) /
          ((α + T) * Real.sqrt (1 - 2 * a * p'.2) - p'.1 - T) :=
    twoCollisionMap_fst_eq ha hb r θ p
  rw [hfst, hsqrt]
  have hD_pos : 0 < D := abs_pos.mpr hden
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hden_eq :
      (α + T) * (R₁ / D) - p'.1 - T = ((α + T) * R₁ - (T + p'.1) * D) / D := by
    field_simp [hD_ne]
    ring
  rw [hden_eq]
  by_cases hdenom2 : (α + T) * R₁ - (T + p'.1) * D = 0
  · simp [hdenom2]
  · field_simp [hD_ne, hdenom2]

/-- Composite radical formula for `(twoCollisionMap r a b θ p).2` in terms of `twoCollisionR1` when
`0 < oneCollisionDenom r a b θ p`. -/
theorem twoCollisionMap_snd_eq_R1 {r a b θ : ℝ} {p : ℝ × ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hζ : 0 ≤ 1 - 2 * b * p.2)
    (hden : 0 < oneCollisionDenom r a b θ p) :
    let α := reducedAlpha r θ
    let T := b / a
    let p' := oneCollisionMap r a b θ p
    let D := oneCollisionDenom r a b θ p
    let R₁ := twoCollisionR1 r a b θ p
    (twoCollisionMap r a b θ p).2 =
      T / b * ((D - R₁) / ((α + T) * R₁ - (T + p'.1) * |D|) ^ 2) *
        (r * Real.sqrt (1 - 2 * b * p.2) + T / 2 * (D - R₁)) := by
  intro α T p' D R₁
  have hD_pos : 0 < D := hden
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have h12 := one_sub_two_mul_a_oneCollisionMap_snd ha hb hζ hden.ne'
  have hbT : b / T = a := by
    dsimp only [T]
    field_simp [ha, hb]
  have hsqrt :
      Real.sqrt (1 - 2 * (b / T) * p'.2) = R₁ / D := by
    rw [hbT]
    dsimp only [p', R₁, D]
    rw [h12, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_inv, abs_of_pos hden,
      twoCollisionR1_def]
    ring
  have hsnd :
      (twoCollisionMap r a b θ p).2 =
        (1 - Real.sqrt (1 - 2 * (b / T) * p'.2)) / (b / T) *
          (p'.1 + T / 2 * (1 - Real.sqrt (1 - 2 * (b / T) * p'.2))) /
          ((α + T) * Real.sqrt (1 - 2 * (b / T) * p'.2) - T - p'.1) ^ 2 :=
    twoCollisionMap_snd_eq ha hb r θ p
  rw [hsnd, hsqrt, hbT, abs_of_pos hD_pos]
  have hp1_mul : p'.1 * D = r * Real.sqrt (1 - 2 * b * p.2) := by
    dsimp only [p', D]
    rw [oneCollisionMap_fst]
    exact div_mul_cancel₀ _ hden.ne'
  have hden_eq :
      (α + T) * (R₁ / D) - T - p'.1 = ((α + T) * R₁ - (T + p'.1) * D) / D := by
    field_simp [hD_ne]
    ring
  have hnum_factor :
      p'.1 + T / 2 * (1 - R₁ / D) =
        (r * Real.sqrt (1 - 2 * b * p.2) + T / 2 * (D - R₁)) / D := by
    field_simp [hD_ne]
    linear_combination 2 * hp1_mul
  have h1sub : 1 - R₁ / D = (D - R₁) / D := by
    field_simp [hD_ne]
  rw [hden_eq, hnum_factor, h1sub]
  by_cases hdenom2 : (α + T) * R₁ - (T + p'.1) * D = 0
  · simp [hdenom2]
  · dsimp only [T] at hdenom2 ⊢
    field_simp [ha, hb, hD_ne, hdenom2]

/-! ### Domain of global well-posedness `𝒟` -/

/-- Well-definedness of one complete step of `twoCollisionMap`: both the first collision step from
`p` and the second collision step from `oneCollisionMap r a b θ p` have nonnegative radicands and
nonzero denominators. -/
def IsTwoCollisionWellDefined (r a b θ : ℝ) (p : ℝ × ℝ) : Prop :=
  IsOneCollisionWellDefined r a b θ p ∧
    IsOneCollisionWellDefined r b a θ (oneCollisionMap r a b θ p)

theorem isTwoCollisionWellDefined_def (r a b θ : ℝ) (p : ℝ × ℝ) :
    IsTwoCollisionWellDefined r a b θ p =
      (IsOneCollisionWellDefined r a b θ p ∧
        IsOneCollisionWellDefined r b a θ (oneCollisionMap r a b θ p)) := by rfl

@[simp, grind =]
theorem isTwoCollisionWellDefined_iff (r a b θ : ℝ) (p : ℝ × ℝ) :
    IsTwoCollisionWellDefined r a b θ p ↔
      IsOneCollisionWellDefined r a b θ p ∧
        IsOneCollisionWellDefined r b a θ (oneCollisionMap r a b θ p) := by rfl

/-- Domain `𝒟 ⊆ (ℝ₊)²` of global well-posedness of `twoCollisionMap`: the set of initial data in
the nonnegative quadrant whose entire forward orbit under `twoCollisionMap` remains in `(ℝ₊)²` and
satisfies `IsTwoCollisionWellDefined` at every step (with the intermediate one-collision state also
remaining in `(ℝ₊)²`). -/
def twoCollisionDomain (r a b θ : ℝ) : Set (ℝ × ℝ) :=
  {p | ∀ n : ℕ,
    let q := (twoCollisionMap r a b θ)^[n] p
    let q' := oneCollisionMap r a b θ q
    0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 0 ≤ q'.1 ∧ 0 ≤ q'.2 ∧ IsTwoCollisionWellDefined r a b θ q}

theorem twoCollisionDomain_def (r a b θ : ℝ) :
    twoCollisionDomain r a b θ =
      {p | ∀ n : ℕ,
        let q := (twoCollisionMap r a b θ)^[n] p
        let q' := oneCollisionMap r a b θ q
        0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 0 ≤ q'.1 ∧ 0 ≤ q'.2 ∧ IsTwoCollisionWellDefined r a b θ q} := by
  rfl

@[simp, grind =]
theorem mem_twoCollisionDomain_iff (r a b θ : ℝ) (p : ℝ × ℝ) :
    p ∈ twoCollisionDomain r a b θ ↔
      ∀ n : ℕ,
        let q := (twoCollisionMap r a b θ)^[n] p
        let q' := oneCollisionMap r a b θ q
        0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 0 ≤ q'.1 ∧ 0 ≤ q'.2 ∧ IsTwoCollisionWellDefined r a b θ q := by
  rfl

/-- Every point of `twoCollisionDomain` lies in the closed first quadrant `(ℝ₊)²`. -/
theorem twoCollisionDomain_subset_nonneg (r a b θ : ℝ) :
    twoCollisionDomain r a b θ ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  intro p hp
  rw [mem_twoCollisionDomain_iff] at hp
  obtain ⟨h1, h2, -⟩ := hp 0
  exact ⟨h1, h2⟩

/-- `twoCollisionDomain` is forward-invariant under `twoCollisionMap`. -/
theorem twoCollisionDomain_mapsTo (r a b θ : ℝ) :
    Set.MapsTo (twoCollisionMap r a b θ) (twoCollisionDomain r a b θ)
      (twoCollisionDomain r a b θ) := by
  intro p hp
  rw [mem_twoCollisionDomain_iff] at hp ⊢
  intro n
  simpa only [Function.iterate_succ_apply] using hp (n + 1)

/-- Maximality of `twoCollisionDomain`: it contains every subset `S` of admissible nonnegative
states that is forward-invariant under `twoCollisionMap`. -/
theorem subset_twoCollisionDomain_of_mapsTo {r a b θ : ℝ} {S : Set (ℝ × ℝ)}
    (hS_adm : ∀ p ∈ S,
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        0 ≤ (oneCollisionMap r a b θ p).1 ∧ 0 ≤ (oneCollisionMap r a b θ p).2 ∧
        IsTwoCollisionWellDefined r a b θ p)
    (hS_inv : Set.MapsTo (twoCollisionMap r a b θ) S S) :
    S ⊆ twoCollisionDomain r a b θ := by
  intro p hp
  rw [mem_twoCollisionDomain_iff]
  intro n
  have hmem : (twoCollisionMap r a b θ)^[n] p ∈ S := hS_inv.iterate n hp
  exact hS_adm _ hmem

/-! ### Proposition 3: relevant domain for the two-collision mapping -/

/-- Counterexample on genuine collapse parameters (`r = 1 / 25`, `a = b = 1`,
`θ = arccos (-4 / 5) ∈ [π / 2, π)`) showing that if weak non-negativity (`φ₁', φ₁'' ≥ 0`) is
allowed at grazing boundary zeros (`φ₁' = 0`), then the symmetric fixed point `p_up = (0, 1 / 2)`
is well-defined and preserves non-negativity across all iterates while violating the printed upper
bound of Proposition 3. -/
theorem erratum_prop3_nonstrict_boundary_counterexample :
    let r : ℝ := 1 / 25
    let a : ℝ := 1
    let b : ℝ := 1
    let θ : ℝ := Real.arccos (-4 / 5)
    let α := reducedAlpha r θ
    let T := b / a
    let p₀ : ℝ × ℝ := (0, 1 / (2 * b))
    r ∈ Set.Ioo 0 1 ∧
      0 < a ∧ 0 < b ∧
      θ ∈ Set.Ico (Real.pi / 2) Real.pi ∧
      0 ≤ p₀.1 ∧ 0 ≤ p₀.2 ∧
      IsTwoCollisionWellDefined r a b θ p₀ ∧
      0 ≤ (oneCollisionMap r a b θ p₀).1 ∧ 0 ≤ (oneCollisionMap r a b θ p₀).2 ∧
      0 ≤ (twoCollisionMap r a b θ p₀).1 ∧ 0 ≤ (twoCollisionMap r a b θ p₀).2 ∧
      1 / (2 * b) - α ^ 2 * (p₀.1 + 1 / T) ^ 2 / (2 * b * (α + 1 / T - r) ^ 2) < p₀.2 := by
  intro r a b θ α T p₀
  have hcos : Real.cos θ = -4 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hα : α = 13 / 25 * (4 / 5) := by
    dsimp only [α, r, θ]
    rw [reducedAlpha_eq, Real.cos_arccos (by norm_num) (by norm_num)]
    norm_num
  have hθ_ge : Real.pi / 2 ≤ θ := by
    dsimp only [θ]
    exact Real.pi_div_two_le_arccos.mpr (by norm_num)
  have hθ_lt : θ < Real.pi := by
    dsimp only [θ]
    exact Real.arccos_lt_pi.mpr (by norm_num)
  have hp' : oneCollisionMap r a b θ p₀ = p₀ := by
    ext <;> simp [p₀, a, b, r, oneCollisionMap_fst, oneCollisionMap_snd, oneCollisionDenom_eq]
  have hp'' : twoCollisionMap r a b θ p₀ = p₀ := by
    dsimp only [a, b] at hp' ⊢
    rw [twoCollisionMap_apply, hp', hp']
  refine ⟨by norm_num [r], by norm_num [a], by norm_num [b], ⟨hθ_ge, hθ_lt⟩,
    by norm_num [p₀], by norm_num [p₀, b], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isTwoCollisionWellDefined_iff]
    dsimp only [a, b] at hp' ⊢
    rw [hp']
    refine ⟨⟨by norm_num [p₀], ?_⟩, ⟨by norm_num [p₀], ?_⟩⟩ <;>
      · rw [oneCollisionDenom_eq]
        norm_num [p₀]
  · rw [hp']
  · rw [hp']; norm_num [p₀, b]
  · rw [hp'']
  · rw [hp'']; norm_num [p₀, b]
  · rw [hα]
    norm_num [p₀, a, b, r, T]

/-- Sharp form of Proposition 3: for `r ∈ (0, 1)`, `a, b > 0`, `θ ∈ [π / 2, π)`, and `p ∈ (ℝ₊)²`
with `IsTwoCollisionWellDefined r a b θ p`, strict positivity of the first coordinates of the first
and second iterates (`0 < φ₁'` and `0 < φ₁''`) implies `0 ≤ φ₁ < α`, `0 < α(α + 1/T) - r`, and the
exact quadratic upper bound `φ₂ < 1/(2b) - α²(φ₁ + 1/T)² / (2b (α(α + 1/T) - r)²)`. -/
theorem twoCollisionMap_relevant_domain_sharp {r a b θ : ℝ} {p : ℝ × ℝ}
    (hr : r ∈ Set.Ioo 0 1) (ha : 0 < a) (hb : 0 < b)
    (hθ : θ ∈ Set.Ico (Real.pi / 2) Real.pi)
    (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2)
    (hw : IsTwoCollisionWellDefined r a b θ p)
    (hφ₁' : 0 < (oneCollisionMap r a b θ p).1)
    (hφ₁'' : 0 < (twoCollisionMap r a b θ p).1) :
    let α := reducedAlpha r θ
    let T := b / a
    0 ≤ p.1 ∧ p.1 < α ∧
      0 < α * (α + 1 / T) - r ∧
      p.2 < 1 / (2 * b) - α ^ 2 * (p.1 + 1 / T) ^ 2 / (2 * b * (α * (α + 1 / T) - r) ^ 2) := by
  intro α T
  have hT : 0 < T := div_pos hb ha
  have hinvT : 0 < 1 / T := one_div_pos.mpr hT
  have hα_nonneg : 0 ≤ α := reducedAlpha_nonneg hr.1.le ⟨hθ.1, hθ.2.le⟩
  have hφ₁'_eq := hφ₁'
  rw [oneCollisionMap_fst] at hφ₁'_eq
  set s₁ := Real.sqrt (1 - 2 * b * p.2)
  set D₁ := oneCollisionDenom r a b θ p
  have hs₁_pos : 0 < s₁ := by
    by_contra! hs₀
    have hs_eq : s₁ = 0 := le_antisymm hs₀ (Real.sqrt_nonneg _)
    rw [hs_eq, mul_zero, zero_div] at hφ₁'_eq
    exact lt_irrefl 0 hφ₁'_eq
  have hD₁_pos : 0 < D₁ := by
    have hnum_pos : 0 < r * s₁ := mul_pos hr.1 hs₁_pos
    by_contra! hle
    have hnonpos : r * s₁ / D₁ ≤ 0 := div_nonpos_of_nonneg_of_nonpos hnum_pos.le hle
    linarith
  have hs₁_le_one : s₁ ≤ 1 := by
    calc
      s₁ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 := Real.sqrt_one
  have hD₁_le : D₁ ≤ α - p.1 := by
    dsimp only [D₁]
    rw [oneCollisionDenom_eq]
    have hcoeff : 0 ≤ α + 1 / T := add_nonneg hα_nonneg hinvT.le
    have hmul_le : (α + 1 / T) * s₁ ≤ (α + 1 / T) * 1 :=
      mul_le_mul_of_nonneg_left hs₁_le_one hcoeff
    dsimp only [α, T] at hmul_le ⊢
    linarith
  have hp₁_lt_α : p.1 < α := by linarith
  have hα_pos : 0 < α := lt_of_le_of_lt hp₁ hp₁_lt_α
  set p' := oneCollisionMap r a b θ p
  have hp'₂_nonneg : 0 ≤ p'.2 := by
    dsimp only [p']
    rw [oneCollisionMap_snd]
    have h1s : 0 ≤ 1 - s₁ := sub_nonneg.mpr hs₁_le_one
    have h2T : 0 ≤ 1 / (2 * (b / a)) := by positivity
    positivity
  have hφ₁''_eq : 0 < r * Real.sqrt (1 - 2 * a * p'.2) / oneCollisionDenom r b a θ p' := by
    simpa only [twoCollisionMap_apply, oneCollisionMap_fst] using hφ₁''
  set s₂ := Real.sqrt (1 - 2 * a * p'.2)
  set D₂ := oneCollisionDenom r b a θ p'
  have hs₂_pos : 0 < s₂ := by
    by_contra! hs₀
    have hs_eq : s₂ = 0 := le_antisymm hs₀ (Real.sqrt_nonneg _)
    rw [hs_eq, mul_zero, zero_div] at hφ₁''_eq
    exact lt_irrefl 0 hφ₁''_eq
  have hD₂_pos : 0 < D₂ := by
    have hnum_pos : 0 < r * s₂ := mul_pos hr.1 hs₂_pos
    by_contra! hle
    have hnonpos : r * s₂ / D₂ ≤ 0 := div_nonpos_of_nonneg_of_nonpos hnum_pos.le hle
    linarith
  have hs₂_le_one : s₂ ≤ 1 := by
    calc
      s₂ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 := Real.sqrt_one
  have hinvT' : 1 / (a / b) = T := by
    dsimp only [T]
    field_simp [ha.ne', hb.ne']
  have hD₂_le : D₂ ≤ α - p'.1 := by
    dsimp only [D₂]
    rw [oneCollisionDenom_eq, hinvT']
    have hcoeff : 0 ≤ α + T := add_nonneg hα_nonneg hT.le
    have hmul_le : (α + T) * s₂ ≤ (α + T) * 1 := mul_le_mul_of_nonneg_left hs₂_le_one hcoeff
    dsimp only [α] at hmul_le ⊢
    linarith
  have hp'₁_lt_α : p'.1 < α := by linarith
  have hlin : α * (p.1 + 1 / T) < (α * (α + 1 / T) - r) * s₁ := by
    have hp'₁_lt : r * s₁ / D₁ < α := hp'₁_lt_α
    rw [div_lt_iff₀ hD₁_pos] at hp'₁_lt
    have hD₁_def : D₁ = (α + 1 / T) * s₁ - p.1 - 1 / T := oneCollisionDenom_eq r a b θ p
    rw [hD₁_def] at hp'₁_lt
    linarith
  have hLHS_pos : 0 < α * (p.1 + 1 / T) := mul_pos hα_pos (by linarith)
  have hRHS_pos : 0 < (α * (α + 1 / T) - r) * s₁ := lt_trans hLHS_pos hlin
  have hcoeff_pos : 0 < α * (α + 1 / T) - r := by
    by_contra! hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hs₁_pos.le]
  have hsq_lt :
      α ^ 2 * (p.1 + 1 / T) ^ 2 < (α * (α + 1 / T) - r) ^ 2 * (1 - 2 * b * p.2) := by
    have hs₁_sq : s₁ ^ 2 = 1 - 2 * b * p.2 := Real.sq_sqrt hw.1.1
    have hmul_lt : (α * (p.1 + 1 / T)) ^ 2 < ((α * (α + 1 / T) - r) * s₁) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hLHS_pos, abs_of_pos hRHS_pos]; exact hlin)
    calc
      α ^ 2 * (p.1 + 1 / T) ^ 2 = (α * (p.1 + 1 / T)) ^ 2 := by ring
      _ < ((α * (α + 1 / T) - r) * s₁) ^ 2 := hmul_lt
      _ = (α * (α + 1 / T) - r) ^ 2 * s₁ ^ 2 := by ring
      _ = (α * (α + 1 / T) - r) ^ 2 * (1 - 2 * b * p.2) := by rw [hs₁_sq]
  have hp₂_lt :
      p.2 < 1 / (2 * b) - α ^ 2 * (p.1 + 1 / T) ^ 2 / (2 * b * (α * (α + 1 / T) - r) ^ 2) := by
    set C := α * (α + 1 / T) - r
    have hC_ne : C ≠ 0 := hcoeff_pos.ne'
    have hden_pos : 0 < 2 * b * C ^ 2 := by positivity
    rw [← sub_pos]
    have hdiff :
        1 / (2 * b) - α ^ 2 * (p.1 + 1 / T) ^ 2 / (2 * b * C ^ 2) - p.2 =
          (C ^ 2 * (1 - 2 * b * p.2) - α ^ 2 * (p.1 + 1 / T) ^ 2) / (2 * b * C ^ 2) := by
      field_simp [hb.ne', hC_ne]
      ring
    rw [hdiff]
    exact div_pos (sub_pos.mpr hsq_lt) hden_pos
  exact ⟨hp₁, hp₁_lt_α, hcoeff_pos, hp₂_lt⟩

/-- Proposition 3 with the paper's printed bound: under strict positivity `0 < φ₁'` and `0 < φ₁''`,
both `0 ≤ φ₁ ≤ α` and `φ₂ ≤ 1/(2b) - α²(φ₁ + 1/T)² / (2b (α + 1/T - r)²)` hold. -/
theorem twoCollisionMap_relevant_domain {r a b θ : ℝ} {p : ℝ × ℝ}
    (hr : r ∈ Set.Ioo 0 1) (ha : 0 < a) (hb : 0 < b)
    (hθ : θ ∈ Set.Ico (Real.pi / 2) Real.pi)
    (hp₁ : 0 ≤ p.1) (hp₂ : 0 ≤ p.2)
    (hw : IsTwoCollisionWellDefined r a b θ p)
    (hφ₁' : 0 < (oneCollisionMap r a b θ p).1)
    (hφ₁'' : 0 < (twoCollisionMap r a b θ p).1) :
    let α := reducedAlpha r θ
    let T := b / a
    (0 ≤ p.1 ∧ p.1 ≤ α) ∧
      p.2 ≤ 1 / (2 * b) - α ^ 2 * (p.1 + 1 / T) ^ 2 / (2 * b * (α + 1 / T - r) ^ 2) := by
  intro α T
  have hsharp :
      0 ≤ p.1 ∧ p.1 < α ∧
        0 < α * (α + 1 / T) - r ∧
        p.2 < 1 / (2 * b) - α ^ 2 * (p.1 + 1 / T) ^ 2 / (2 * b * (α * (α + 1 / T) - r) ^ 2) :=
    twoCollisionMap_relevant_domain_sharp hr ha hb hθ hp₁ hp₂ hw hφ₁' hφ₁''
  obtain ⟨h0, hlt_α, hsharp_pos, hp₂_lt⟩ := hsharp
  have hα_lt_one : α < 1 := reducedAlpha_lt_one hr.1 hr.2 θ
  have hα_pos : 0 < α := lt_of_le_of_lt hp₁ hlt_α
  have hT_pos : 0 < 1 / T := one_div_pos.mpr (div_pos hb ha)
  have hcoeff_lt : α * (α + 1 / T) - r < α + 1 / T - r := by
    have hpos : 0 < α + 1 / T := add_pos hα_pos hT_pos
    nlinarith
  have hweak_pos : 0 < α + 1 / T - r := lt_trans hsharp_pos hcoeff_lt
  have hsq_le : (α * (α + 1 / T) - r) ^ 2 ≤ (α + 1 / T - r) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos hsharp_pos, abs_of_pos hweak_pos]; exact hcoeff_lt.le)
  have hfrac_le :
      α ^ 2 * (p.1 + 1 / T) ^ 2 / (2 * b * (α + 1 / T - r) ^ 2) ≤
        α ^ 2 * (p.1 + 1 / T) ^ 2 / (2 * b * (α * (α + 1 / T) - r) ^ 2) := by
    have hnum_nonneg : 0 ≤ α ^ 2 * (p.1 + 1 / T) ^ 2 := by positivity
    have hden1_pos : 0 < 2 * b * (α * (α + 1 / T) - r) ^ 2 := by positivity
    have hden_le : 2 * b * (α * (α + 1 / T) - r) ^ 2 ≤ 2 * b * (α + 1 / T - r) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    exact div_le_div_of_nonneg_left hnum_nonneg hden1_pos hden_le
  exact ⟨⟨h0, hlt_α.le⟩, by linarith⟩

end Papers.arxiv_2403_16905
