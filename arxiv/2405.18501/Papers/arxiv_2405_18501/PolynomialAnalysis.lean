module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrii Arman, Andriy Bondarenko, Fedor
   Nazarov, Andriy Prymak, Danylo Radchenko, "Small volume bodies of constant width",
   arXiv:2405.18501 (v2), https://arxiv.org/abs/2405.18501 (DOI:
   https://doi.org/10.1093/imrn/rnaf020). Original paper copyright (c) 2024-2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polynomial Optimization Analysis for Small-Volume Bodies of Constant Width

This module formalizes the optimization constant `Real.optRadius` and the degree-6 polynomial
characterization `Real.constWidthOptPoly` from Arman, Bondarenko, Nazarov, Prymak, and Radchenko,
*Small volume bodies of constant width*.

## Main declarations

- `Real.optRadiusSet`: the feasible radius set
  `{r : ℝ | ∃ α > 0, ∃ β > 0, 2 * √(α ^ 2 + β ^ 2) ≤ α * (β + √2) ∧ r = √(α ^ 2 + β ^ 2)}`.
- `Real.optRadius`: the optimal scaling constant `s = sInf Real.optRadiusSet`.
- `Real.isLeast_optRadius`: attainment of the minimum `IsLeast Real.optRadiusSet Real.optRadius`.
- `Real.optRadius_lt_nine_fifths`, `Real.half_optRadius_lt_nine_tenths`: explicit rational upper
  bounds `Real.optRadius < 9 / 5` and `Real.optRadius / 2 < 9 / 10`.
- `Real.constWidthOptPoly`: the degree-6 polynomial `8 X^6 - 76 X^4 + 54 X^2 + 1`.
- `Real.isRoot_constWidthOptPoly_half_optRadius`: `Real.optRadius / 2` is a root of
  `Real.constWidthOptPoly`.
- `Real.existsUnique_root_constWidthOptPoly_Ioo`: `Real.optRadius / 2` is the unique root of
  `Real.constWidthOptPoly` in `Set.Ioo 0 1`.
- `Real.isLeast_pos_root_constWidthOptPoly`: `Real.optRadius / 2` is the least positive root of
  `Real.constWidthOptPoly`.

## Source correspondence

- `main.tex`, Eq. (6) (`lines 320–328`): definition of `s`, human-verifiable bound
  `s < 1.8` via `α = 3 / 2` and `β = (7 / 10) * √2`.
- `main.tex`, Claim 6 (`lines 359–389`): `x = s / 2` is the least positive
  root of `P(x) = 8 x^6 - 76 x^4 + 54 x^2 + 1 = 0` and its unique root on `(0, 1)`. (Note that
  the proof display Eq. (7) on `line 364` writes `√(α^2 + β^2) = 4 x^2` as a benign
  typographical slip for `α^2 + β^2 = 4 x^2` stated two lines earlier on `line 362`; the claim
  statement itself requires no modification.)
-/

@[expose] public section

namespace Papers.arxiv_2405_18501

namespace Real

/-! ### Feasible radius set and basic bounds -/

/-- The set of radii `√(α ^ 2 + β ^ 2)` of positive pairs `(α, β)` satisfying
`2 * √(α ^ 2 + β ^ 2) ≤ α * (β + √2)`. -/
def optRadiusSet : Set ℝ :=
  {r : ℝ | ∃ α > 0, ∃ β > 0, 2 * √(α ^ 2 + β ^ 2) ≤ α * (β + √2) ∧ r = √(α ^ 2 + β ^ 2)}

theorem optRadiusSet_def :
    optRadiusSet =
      {r : ℝ | ∃ α > 0, ∃ β > 0, 2 * √(α ^ 2 + β ^ 2) ≤ α * (β + √2) ∧ r = √(α ^ 2 + β ^ 2)} :=
  rfl

@[simp, grind =]
theorem mem_optRadiusSet {r : ℝ} :
    r ∈ optRadiusSet ↔
      ∃ α > 0, ∃ β > 0, 2 * √(α ^ 2 + β ^ 2) ≤ α * (β + √2) ∧ r = √(α ^ 2 + β ^ 2) :=
  Iff.rfl

/-- Every feasible radius in `optRadiusSet` is at least `2 - √2`. -/
theorem two_sub_sqrt_two_le_of_mem_optRadiusSet {r : ℝ} (hr : r ∈ optRadiusSet) :
    2 - √2 ≤ r := by
  rcases hr with ⟨α, hα, β, hβ, hineq, rfl⟩
  set R := √(α ^ 2 + β ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hα_le : α ≤ R := by
    rw [Real.le_sqrt hα.le (by positivity)]
    nlinarith [sq_nonneg β]
  have hβ_le : β ≤ R := by
    rw [Real.le_sqrt hβ.le (by positivity)]
    nlinarith [sq_nonneg α]
  have hmul : α * (β + √2) ≤ R * (R + √2) := by
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith

/-- The feasible radius set `optRadiusSet` is bounded below. -/
theorem bddBelow_optRadiusSet : BddBelow optRadiusSet :=
  ⟨2 - √2, fun _ hr ↦ two_sub_sqrt_two_le_of_mem_optRadiusSet hr⟩

/-- The explicit witness `α = 3 / 2`, `β = (7 / 10) * √2` yields `√(323 / 100) ∈ optRadiusSet`. -/
theorem sqrt_three_two_three_div_hundred_mem_optRadiusSet :
    √(323 / 100 : ℝ) ∈ optRadiusSet := by
  have hs2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by positivity)
  refine ⟨3 / 2, by positivity, (7 / 10) * √2, by positivity, ?_, ?_⟩
  · have hsum : (3 / 2 : ℝ) ^ 2 + ((7 / 10 : ℝ) * √2) ^ 2 = 323 / 100 := by
      linear_combination (49 / 100 : ℝ) * hs2
    rw [hsum]
    have h1 : 2 * √(323 / 100 : ℝ) ≤ 18 / 5 := by
      have hsq : √(323 / 100 : ℝ) ≤ 9 / 5 := (Real.sqrt_le_left (by positivity)).2 (by norm_num)
      linarith
    have h2 : (18 / 5 : ℝ) ≤ (3 / 2) * ((7 / 10) * √2 + √2) := by
      have h17 : (12 / 5 : ℝ) ≤ (17 / 10) * √2 := by
        rw [← sq_le_sq₀ (by positivity) (by positivity)]
        nlinarith [hs2]
      linarith
    linarith
  · congr 1
    linear_combination -(49 / 100 : ℝ) * hs2

/-- The feasible radius set `optRadiusSet` is nonempty. -/
theorem optRadiusSet_nonempty : optRadiusSet.Nonempty :=
  ⟨√(323 / 100 : ℝ), sqrt_three_two_three_div_hundred_mem_optRadiusSet⟩

/-- The optimal scaling constant `s = inf optRadiusSet`. -/
noncomputable def optRadius : ℝ :=
  sInf optRadiusSet

theorem optRadius_def : optRadius = sInf optRadiusSet :=
  rfl

/-- Any positive pair `(α, β)` satisfying `2 * √(α ^ 2 + β ^ 2) ≤ α * (β + √2)` bounds `optRadius`
from above. -/
theorem optRadius_le_of_ineq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hineq : 2 * √(α ^ 2 + β ^ 2) ≤ α * (β + √2)) :
    optRadius ≤ √(α ^ 2 + β ^ 2) :=
  csInf_le bddBelow_optRadiusSet ⟨α, hα, β, hβ, hineq, rfl⟩

/-! ### Degree-6 optimization polynomial and algebraic reduction -/

/-- The degree-6 polynomial `8 X^6 - 76 X^4 + 54 X^2 + 1` whose least positive root is
`optRadius / 2`. -/
noncomputable def constWidthOptPoly : Polynomial ℝ :=
  Polynomial.C 8 * Polynomial.X ^ 6 - Polynomial.C 76 * Polynomial.X ^ 4 +
    Polynomial.C 54 * Polynomial.X ^ 2 + 1

theorem constWidthOptPoly_def :
    constWidthOptPoly =
      Polynomial.C 8 * Polynomial.X ^ 6 - Polynomial.C 76 * Polynomial.X ^ 4 +
        Polynomial.C 54 * Polynomial.X ^ 2 + 1 :=
  rfl

@[simp, grind =]
theorem eval_constWidthOptPoly (x : ℝ) :
    constWidthOptPoly.eval x = 8 * x ^ 6 - 76 * x ^ 4 + 54 * x ^ 2 + 1 := by
  simp [constWidthOptPoly]

private lemma two_mul_mem_optRadiusSet_iff {x : ℝ} (hx : 0 < x) :
    2 * x ∈ optRadiusSet ↔
      ∃ β ∈ Set.Ioo (0 : ℝ) (2 * x), 16 * x ^ 2 ≤ (4 * x ^ 2 - β ^ 2) * (β + √2) ^ 2 := by
  constructor
  · rintro ⟨α, hα, β, hβ, hineq, hreq⟩
    have hsum : α ^ 2 + β ^ 2 = 4 * x ^ 2 := by
      have hsq : √(α ^ 2 + β ^ 2) = 2 * x := hreq.symm
      have h1 : (√(α ^ 2 + β ^ 2)) ^ 2 = (2 * x) ^ 2 := congrArg (· ^ 2) hsq
      rw [Real.sq_sqrt (by positivity)] at h1
      linarith
    have hβ_lt : β < 2 * x := by
      nlinarith [sq_pos_of_pos hα]
    refine ⟨β, ⟨hβ, hβ_lt⟩, ?_⟩
    have hineq' : 4 * x ≤ α * (β + √2) := by linarith
    have hsq : (4 * x) ^ 2 ≤ (α * (β + √2)) ^ 2 :=
       pow_le_pow_left₀ (by positivity) hineq' 2
    nlinarith
  · rintro ⟨β, ⟨hβ_pos, hβ_lt⟩, hsq⟩
    set α := √(4 * x ^ 2 - β ^ 2)
    have hdiff_pos : 0 < 4 * x ^ 2 - β ^ 2 := by nlinarith
    have hα_pos : 0 < α := Real.sqrt_pos.2 hdiff_pos
    have hα_sq : α ^ 2 = 4 * x ^ 2 - β ^ 2 := Real.sq_sqrt hdiff_pos.le
    have hrad : √(α ^ 2 + β ^ 2) = 2 * x := by
      have hsum : α ^ 2 + β ^ 2 = (2 * x) ^ 2 := by linarith
      rw [hsum, Real.sqrt_sq (by positivity)]
    refine ⟨α, hα_pos, β, hβ_pos, ?_, hrad.symm⟩
    rw [hrad]
    have hprod_nonneg : 0 ≤ α * (β + √2) := by positivity
    have hle_sq : (4 * x) ^ 2 ≤ (α * (β + √2)) ^ 2 := by nlinarith
    have h4x : 4 * x ≤ α * (β + √2) :=
      (sq_le_sq₀ (by positivity) hprod_nonneg).1 hle_sq
    linarith

private lemma crit_beta_props {x : ℝ} (hx : 0 < x) :
    0 < -1 / (2 * √2) + √(1 / 8 + 2 * x ^ 2) ∧
      -1 / (2 * √2) + √(1 / 8 + 2 * x ^ 2) < 2 * x ∧
      2 * (-1 / (2 * √2) + √(1 / 8 + 2 * x ^ 2)) ^ 2 +
        √2 * (-1 / (2 * √2) + √(1 / 8 + 2 * x ^ 2)) = 4 * x ^ 2 := by
  have hs2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by positivity)
  have h18 : (1 / (2 * √2)) ^ 2 = (1 / 8 : ℝ) := by
    field_simp
    nlinarith [hs2]
  have hb_pos : 0 < -1 / (2 * √2) + √(1 / 8 + 2 * x ^ 2) := by
    have hlt : 1 / (2 * √2) < √(1 / 8 + 2 * x ^ 2) := by
      rw [Real.lt_sqrt (by positivity)]
      nlinarith [h18, sq_pos_of_pos hx]
    have hneg : -1 / (2 * √2) = -(1 / (2 * √2)) := by ring
    linarith
  have hb_eq :
      2 * (-1 / (2 * √2) + √(1 / 8 + 2 * x ^ 2)) ^ 2 +
        √2 * (-1 / (2 * √2) + √(1 / 8 + 2 * x ^ 2)) = 4 * x ^ 2 := by
    set u := √(1 / 8 + 2 * x ^ 2)
    have hu2 : u ^ 2 = 1 / 8 + 2 * x ^ 2 := Real.sq_sqrt (by positivity)
    set b := -1 / (2 * √2) + u
    have hb_def : 2 * √2 * b = 2 * √2 * u - 1 := by
      dsimp only [b]
      field_simp
      ring
    have hcalc : 4 * (2 * b ^ 2 + √2 * b - 4 * x ^ 2) = 0 := by
      have hb_sq : (2 * √2 * b) ^ 2 + 2 * (2 * √2 * b) - 16 * x ^ 2 = 0 := by
        calc
          (2 * √2 * b) ^ 2 + 2 * (2 * √2 * b) - 16 * x ^ 2
              = (2 * √2 * u - 1) ^ 2 + 2 * (2 * √2 * u - 1) - 16 * x ^ 2 := by rw [hb_def]
          _ = 4 * (√2) ^ 2 * u ^ 2 - 1 - 16 * x ^ 2 := by ring
          _ = 4 * 2 * (1 / 8 + 2 * x ^ 2) - 1 - 16 * x ^ 2 := by rw [hs2, hu2]
          _ = 0 := by ring
      linear_combination hb_sq - (4 * b ^ 2) * hs2
    linarith
  have hb_lt : -1 / (2 * √2) + √(1 / 8 + 2 * x ^ 2) < 2 * x := by
    set b := -1 / (2 * √2) + √(1 / 8 + 2 * x ^ 2)
    nlinarith [sq_nonneg b, mul_pos hs_pos hb_pos]
  exact ⟨hb_pos, hb_lt, hb_eq⟩

private lemma two_mul_mem_optRadiusSet_iff_eval_nonpos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * x ∈ optRadiusSet ↔ constWidthOptPoly.eval x ≤ 0 := by
  rw [two_mul_mem_optRadiusSet_iff hx0, eval_constWidthOptPoly]
  obtain ⟨hb_pos, hb_lt, hb_eq⟩ := crit_beta_props hx0
  set s := (√2 : ℝ)
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  set u := √(1 / 8 + 2 * x ^ 2)
  have hu_pos : 0 < u := Real.sqrt_pos.2 (by positivity)
  have hu2 : u ^ 2 = 1 / 8 + 2 * x ^ 2 := Real.sq_sqrt (by positivity)
  set b := -1 / (2 * s) + u
  have hmax : ∀ t : ℝ, 0 ≤ t →
      (4 * x ^ 2 - t ^ 2) * (t + s) ^ 2 ≤ (4 * x ^ 2 - b ^ 2) * (b + s) ^ 2 := by
    intro t ht
    have hident :
        (4 * x ^ 2 - b ^ 2) * (b + s) ^ 2 - (4 * x ^ 2 - t ^ 2) * (t + s) ^ 2 =
          (t - b) ^ 2 * (t ^ 2 + 2 * (b + s) * t + b ^ 2 + 3 * s * b + s ^ 2) := by
      have h4x : 4 * x ^ 2 = 2 * b ^ 2 + s * b := hb_eq.symm
      rw [h4x]
      ring
    have hquad_pos : 0 ≤ t ^ 2 + 2 * (b + s) * t + b ^ 2 + 3 * s * b + s ^ 2 := by positivity
    have hdiff_nonneg :
        0 ≤ (t - b) ^ 2 * (t ^ 2 + 2 * (b + s) * t + b ^ 2 + 3 * s * b + s ^ 2) :=
      mul_nonneg (sq_nonneg _) hquad_pos
    linarith
  have hexists_iff :
      (∃ β ∈ Set.Ioo (0 : ℝ) (2 * x), 16 * x ^ 2 ≤ (4 * x ^ 2 - β ^ 2) * (β + s) ^ 2) ↔
        16 * x ^ 2 ≤ (4 * x ^ 2 - b ^ 2) * (b + s) ^ 2 := by
    constructor
    · rintro ⟨β, ⟨hβ0, -⟩, hβ⟩
      exact hβ.trans (hmax β hβ0.le)
    · intro hb_ineq
      exact ⟨b, ⟨hb_pos, hb_lt⟩, hb_ineq⟩
  rw [hexists_iff]
  have hb_def : s * b = s * u - 1 / 2 := by
    dsimp only [b]
    field_simp
    ring
  have hb_sq : b ^ 2 = 2 * x ^ 2 - (1 / 2) * s * b := by linarith [hb_eq]
  have hb_cu : b ^ 3 = 2 * x ^ 2 * b - (1 / 2) * s * b ^ 2 := by
    calc
      b ^ 3 = b * b ^ 2 := by ring
      _ = b * (2 * x ^ 2 - (1 / 2) * s * b) := by rw [hb_sq]
      _ = 2 * x ^ 2 * b - (1 / 2) * s * b ^ 2 := by ring
  have hval_scaled :
      (4 * x ^ 2 - b ^ 2) * (b + s) ^ 2 - 16 * x ^ 2 =
        u * s * (4 * x ^ 2 + 1 / 4) - (1 / 8 + 11 * x ^ 2 - 4 * x ^ 4) := by
    calc
      (4 * x ^ 2 - b ^ 2) * (b + s) ^ 2 - 16 * x ^ 2
          = 4 * x ^ 2 * b ^ 2 + 8 * x ^ 2 * s * b + 4 * x ^ 2 * s ^ 2 -
              b ^ 2 * b ^ 2 - 2 * s * b ^ 3 - s ^ 2 * b ^ 2 - 16 * x ^ 2 := by ring
      _ = 4 * x ^ 2 * b ^ 2 + 8 * x ^ 2 * s * b + 4 * x ^ 2 * 2 -
              (2 * x ^ 2 - (1 / 2) * s * b) ^ 2 -
              2 * s * (2 * x ^ 2 * b - (1 / 2) * s * b ^ 2) - 2 * b ^ 2 - 16 * x ^ 2 := by
            rw [hs2, hb_cu]
            have hb4 : b ^ 2 * b ^ 2 = (2 * x ^ 2 - (1 / 2) * s * b) ^ 2 := by
              rw [← pow_two (b ^ 2), hb_sq]
            rw [hb4]
      _ = 4 * x ^ 2 * b ^ 2 + 8 * x ^ 2 * s * b + 8 * x ^ 2 -
              (4 * x ^ 4 - 2 * x ^ 2 * s * b + (1 / 4) * s ^ 2 * b ^ 2) -
              (4 * x ^ 2 * s * b - s ^ 2 * b ^ 2) - 2 * b ^ 2 - 16 * x ^ 2 := by ring
      _ = (4 * x ^ 2 - 1 / 2) * b ^ 2 + 6 * x ^ 2 * s * b + 8 * x ^ 2 - 4 * x ^ 4 - 16 * x ^ 2 := by
            rw [hs2]
            ring
      _ = (4 * x ^ 2 - 1 / 2) * (2 * x ^ 2 - (1 / 2) * s * b) +
              6 * x ^ 2 * s * b - 8 * x ^ 2 - 4 * x ^ 4 := by
            rw [hb_sq]
            ring
      _ = (4 * x ^ 2 + 1 / 4) * (s * b) + 4 * x ^ 4 - 9 * x ^ 2 := by ring
      _ = (4 * x ^ 2 + 1 / 4) * (s * u - 1 / 2) + 4 * x ^ 4 - 9 * x ^ 2 := by rw [hb_def]
      _ = u * s * (4 * x ^ 2 + 1 / 4) - (1 / 8 + 11 * x ^ 2 - 4 * x ^ 4) := by ring
  set L := u * s * (4 * x ^ 2 + 1 / 4)
  set R := 1 / 8 + 11 * x ^ 2 - 4 * x ^ 4
  have hL_nonneg : 0 ≤ L := by positivity
  have hR_nonneg : 0 ≤ R := by
    dsimp only [R]
    have hx2_lt1 : x ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), mul_nonneg (sq_nonneg x) (sub_nonneg.2 hx2_lt1.le)]
  have hsq_diff : L ^ 2 - R ^ 2 = -2 * x ^ 2 * (8 * x ^ 6 - 76 * x ^ 4 + 54 * x ^ 2 + 1) := by
    dsimp only [L, R]
    calc
      (u * s * (4 * x ^ 2 + 1 / 4)) ^ 2 - (1 / 8 + 11 * x ^ 2 - 4 * x ^ 4) ^ 2
          = u ^ 2 * s ^ 2 * (4 * x ^ 2 + 1 / 4) ^ 2 - (1 / 8 + 11 * x ^ 2 - 4 * x ^ 4) ^ 2 := by
              ring
      _ = (1 / 8 + 2 * x ^ 2) * 2 * (4 * x ^ 2 + 1 / 4) ^ 2 -
            (1 / 8 + 11 * x ^ 2 - 4 * x ^ 4) ^ 2 := by rw [hu2, hs2]
      _ = -2 * x ^ 2 * (8 * x ^ 6 - 76 * x ^ 4 + 54 * x ^ 2 + 1) := by ring
  have hx2_pos : 0 < 2 * x ^ 2 := by positivity
  constructor
  · intro hineq
    have hLR : R ≤ L := by linarith [hval_scaled]
    have hsq_le : R ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hR_nonneg hLR 2
    nlinarith [hsq_diff, hx2_pos]
  · intro hpoly
    have hsq_le : R ^ 2 ≤ L ^ 2 := by nlinarith [hsq_diff, hx2_pos]
    have hLR : R ≤ L := (sq_le_sq₀ hR_nonneg hL_nonneg).1 hsq_le
    linarith [hval_scaled]

/-! ### Cubic quotient analysis and uniqueness of the root on `(0, 1)` -/

private lemma exists_cubic_root_Ioo :
    ∃ y₀ ∈ Set.Ioo (0 : ℝ) (81 / 100), 8 * y₀ ^ 3 - 76 * y₀ ^ 2 + 54 * y₀ + 1 = 0 := by
  let Q : ℝ → ℝ := fun y ↦ 8 * y ^ 3 - 76 * y ^ 2 + 54 * y + 1
  have hcont : ContinuousOn Q (Set.Icc 0 (81 / 100)) := by fun_prop
  have hQ0 : Q 0 = 1 := by dsimp [Q]; norm_num
  have hQ81 : Q (81 / 100) < 0 := by dsimp [Q]; norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Icc (Q (81 / 100)) (Q 0) := ⟨hQ81.le, by linarith⟩
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 81 / 100) hcont h0_mem
  have hy₀_ne0 : y₀ ≠ 0 := by
    intro h
    rw [h, hQ0] at hy₀_eq
    norm_num at hy₀_eq
  have hy₀_ne81 : y₀ ≠ 81 / 100 := by
    intro h
    rw [h] at hy₀_eq
    linarith
  exact ⟨y₀, ⟨lt_of_le_of_ne hy₀_mem.1 hy₀_ne0.symm, lt_of_le_of_ne hy₀_mem.2 hy₀_ne81⟩, hy₀_eq⟩

private lemma cubic_quotient_neg {y₀ y : ℝ}
    (hy₀_pos : 0 < y₀) (hy₀_lt : y₀ < 1)
    (hy₀_root : 8 * y₀ ^ 3 - 76 * y₀ ^ 2 + 54 * y₀ + 1 = 0)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    8 * y ^ 3 - 76 * y ^ 2 + 54 * y + 1 =
      (y - y₀) * (y * (8 * y + 8 * y₀ - 76) - 1 / y₀) ∧
      y * (8 * y + 8 * y₀ - 76) - 1 / y₀ < 0 := by
  have hy₀_ne : y₀ ≠ 0 := hy₀_pos.ne'
  have hinv : y₀ * (1 / y₀) = 1 := mul_one_div_cancel hy₀_ne
  have hident :
      8 * y ^ 3 - 76 * y ^ 2 + 54 * y + 1 =
        (y - y₀) * (y * (8 * y + 8 * y₀ - 76) - 1 / y₀) := by
    calc
      8 * y ^ 3 - 76 * y ^ 2 + 54 * y + 1
          = (8 * y ^ 3 - 76 * y ^ 2 + 54 * y + 1) -
              (y / y₀) * (8 * y₀ ^ 3 - 76 * y₀ ^ 2 + 54 * y₀ + 1) := by
              rw [hy₀_root, mul_zero, sub_zero]
      _ = (y - y₀) * (y * (8 * y + 8 * y₀ - 76) - 1 / y₀) := by
            field_simp [hy₀_ne]
            ring
  have hlin_neg : 8 * y + 8 * y₀ - 76 ≤ -60 := by linarith
  have hterm_nonpos : y * (8 * y + 8 * y₀ - 76) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hy0 (by linarith)
  have hinv_pos : 0 < 1 / y₀ := one_div_pos.2 hy₀_pos
  exact ⟨hident, by linarith⟩

/-! ### Attainment and properties of `optRadius` -/

private lemma exists_optRadius_witness :
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) (9 / 10),
      constWidthOptPoly.IsRoot x₀ ∧ IsLeast optRadiusSet (2 * x₀) := by
  obtain ⟨y₀, ⟨hy₀_pos, hy₀_lt81⟩, hy₀_root⟩ := exists_cubic_root_Ioo
  have hy₀_lt1 : y₀ < 1 := by linarith
  set x₀ := √y₀
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.2 hy₀_pos
  have hx₀_sq : x₀ ^ 2 = y₀ := Real.sq_sqrt hy₀_pos.le
  have hx₀_lt9 : x₀ < 9 / 10 := by
    rw [Real.sqrt_lt hy₀_pos.le (by positivity)]
    linarith
  have hx₀_lt1 : x₀ < 1 := by linarith
  have hx₀_eval : constWidthOptPoly.eval x₀ = 0 := by
    rw [eval_constWidthOptPoly]
    calc
      8 * x₀ ^ 6 - 76 * x₀ ^ 4 + 54 * x₀ ^ 2 + 1
          = 8 * (x₀ ^ 2) ^ 3 - 76 * (x₀ ^ 2) ^ 2 + 54 * (x₀ ^ 2) + 1 := by ring
      _ = 8 * y₀ ^ 3 - 76 * y₀ ^ 2 + 54 * y₀ + 1 := by rw [hx₀_sq]
      _ = 0 := hy₀_root
  have hmem : 2 * x₀ ∈ optRadiusSet :=
    (two_mul_mem_optRadiusSet_iff_eval_nonpos hx₀_pos hx₀_lt1).2 hx₀_eval.le
  refine ⟨x₀, ⟨hx₀_pos, hx₀_lt9⟩, hx₀_eval, hmem, ?_⟩
  intro r hr
  by_cases hr2 : 2 ≤ r
  · linarith
  · push Not at hr2
    have hr_pos : 0 < r := by
      have hlow := two_sub_sqrt_two_le_of_mem_optRadiusSet hr
      have hs2_lt : √2 < 3 / 2 := Real.sqrt_two_lt_three_halves
      linarith
    have hx_pos : 0 < r / 2 := by positivity
    have hx_lt1 : r / 2 < 1 := by linarith
    have h2x_mem : 2 * (r / 2) ∈ optRadiusSet := by
      have h2x : 2 * (r / 2) = r := by ring
      rwa [h2x]
    have heval_nonpos : constWidthOptPoly.eval (r / 2) ≤ 0 :=
      (two_mul_mem_optRadiusSet_iff_eval_nonpos hx_pos hx_lt1).1 h2x_mem
    rw [eval_constWidthOptPoly] at heval_nonpos
    set x := r / 2
    set y := x ^ 2
    have hy0 : 0 ≤ y := sq_nonneg x
    have hy1 : y ≤ 1 := by dsimp only [y]; nlinarith [hx_pos, hx_lt1]
    have hy_cubic_nonpos : 8 * y ^ 3 - 76 * y ^ 2 + 54 * y + 1 ≤ 0 := by
      calc
        8 * y ^ 3 - 76 * y ^ 2 + 54 * y + 1
            = 8 * x ^ 6 - 76 * x ^ 4 + 54 * x ^ 2 + 1 := by dsimp only [y]; ring
        _ ≤ 0 := heval_nonpos
    obtain ⟨hident, hq_neg⟩ := cubic_quotient_neg hy₀_pos hy₀_lt1 hy₀_root hy0 hy1
    rw [hident] at hy_cubic_nonpos
    have hy_ge : y₀ ≤ y := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < (y - y₀) * (y * (8 * y + 8 * y₀ - 76) - 1 / y₀) :=
        mul_pos_of_neg_of_neg (sub_neg.2 hlt) hq_neg
      linarith
    have hx_ge : x₀ ≤ r / 2 := by
      have hsq_le : x₀ ^ 2 ≤ x ^ 2 := by rwa [hx₀_sq]
      exact (sq_le_sq₀ hx₀_pos.le hx_pos.le).1 hsq_le
    linarith

/-- The optimal scaling constant `optRadius` is the least element of `optRadiusSet`. -/
theorem isLeast_optRadius : IsLeast optRadiusSet optRadius := by
  obtain ⟨x₀, -, -, hleast⟩ := exists_optRadius_witness
  rwa [optRadius, hleast.csInf_eq]

/-- The optimal scaling constant `optRadius` belongs to `optRadiusSet`. -/
theorem optRadius_mem : optRadius ∈ optRadiusSet :=
  isLeast_optRadius.1

/-- The optimal scaling constant `optRadius` is at least `2 - √2`. -/
theorem two_sub_sqrt_two_le_optRadius : 2 - √2 ≤ optRadius :=
  two_sub_sqrt_two_le_of_mem_optRadiusSet optRadius_mem

/-- The optimal scaling constant `optRadius` is strictly positive. -/
theorem optRadius_pos : 0 < optRadius := by
  have hlow := two_sub_sqrt_two_le_optRadius
  have hs2_lt : √2 < 3 / 2 := Real.sqrt_two_lt_three_halves
  linarith

/-- The optimal scaling constant `optRadius` is strictly greater than `1`. -/
theorem one_lt_optRadius : 1 < optRadius := by
  by_contra hle
  push Not at hle
  have hpos : 0 < optRadius / 2 := by linarith [optRadius_pos]
  have hlt1 : optRadius / 2 < 1 := by linarith
  have h2x : 2 * (optRadius / 2) ∈ optRadiusSet := by
    have heq : 2 * (optRadius / 2) = optRadius := by ring
    rw [heq]
    exact optRadius_mem
  have heval : constWidthOptPoly.eval (optRadius / 2) ≤ 0 :=
    (two_mul_mem_optRadiusSet_iff_eval_nonpos hpos hlt1).1 h2x
  rw [eval_constWidthOptPoly] at heval
  have hx_le : optRadius / 2 ≤ 1 / 2 := by linarith
  set x := optRadius / 2
  have hx2_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
  have hx2_le : x ^ 2 ≤ 1 / 4 := by nlinarith [hpos, hx_le]
  have hval_pos : 0 < 8 * x ^ 6 - 76 * x ^ 4 + 54 * x ^ 2 + 1 := by
    nlinarith [sq_nonneg (x ^ 2), pow_nonneg hx2_nonneg 3]
  linarith

/-- The radius `1` does not belong to `optRadiusSet`. -/
theorem one_notMem_optRadiusSet : (1 : ℝ) ∉ optRadiusSet := by
  intro hmem
  have hle : optRadius ≤ 1 := isLeast_optRadius.2 hmem
  linarith [one_lt_optRadius]

/-- The optimal scaling constant `optRadius` is strictly less than `9 / 5`. -/
theorem optRadius_lt_nine_fifths : optRadius < 9 / 5 := by
  have hle : optRadius ≤ √(323 / 100 : ℝ) :=
    isLeast_optRadius.2 sqrt_three_two_three_div_hundred_mem_optRadiusSet
  have hlt : √(323 / 100 : ℝ) < 9 / 5 :=
    (Real.sqrt_lt (by positivity) (by positivity)).2 (by norm_num)
  exact hle.trans_lt hlt

/-- Half of `optRadius` is strictly less than `9 / 10`. -/
theorem half_optRadius_lt_nine_tenths : optRadius / 2 < 9 / 10 := by
  linarith [optRadius_lt_nine_fifths]

/-- Half of `optRadius` lies in the open unit interval `(0, 1)`. -/
theorem half_optRadius_mem_Ioo : optRadius / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by linarith [optRadius_pos], by linarith [half_optRadius_lt_nine_tenths]⟩

/-- Half of `optRadius` is a root of `constWidthOptPoly`. -/
theorem isRoot_constWidthOptPoly_half_optRadius :
    constWidthOptPoly.IsRoot (optRadius / 2) := by
  obtain ⟨x₀, -, hroot, hleast⟩ := exists_optRadius_witness
  have heq : optRadius = 2 * x₀ := isLeast_optRadius.unique hleast
  have hhalf : optRadius / 2 = x₀ := by linarith
  rwa [hhalf]

/-- On `(0, 1)`, `constWidthOptPoly` vanishes solely at `optRadius / 2`. -/
theorem root_constWidthOptPoly_Ioo_iff {x : ℝ} :
    (x ∈ Set.Ioo (0 : ℝ) 1 ∧ constWidthOptPoly.IsRoot x) ↔ x = optRadius / 2 := by
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hroot⟩
    obtain ⟨hx₀_pos, hx₀_lt1⟩ := half_optRadius_mem_Ioo
    set x₀ := optRadius / 2
    have hx₀_root : constWidthOptPoly.IsRoot x₀ := isRoot_constWidthOptPoly_half_optRadius
    rw [Polynomial.IsRoot.def, eval_constWidthOptPoly] at hroot hx₀_root
    set y₀ := x₀ ^ 2
    have hy₀_pos : 0 < y₀ := sq_pos_of_pos hx₀_pos
    have hy₀_lt1 : y₀ < 1 := by dsimp only [y₀]; nlinarith [hx₀_pos, hx₀_lt1]
    have hy₀_cubic : 8 * y₀ ^ 3 - 76 * y₀ ^ 2 + 54 * y₀ + 1 = 0 := by
      calc
        8 * y₀ ^ 3 - 76 * y₀ ^ 2 + 54 * y₀ + 1
            = 8 * x₀ ^ 6 - 76 * x₀ ^ 4 + 54 * x₀ ^ 2 + 1 := by dsimp only [y₀]; ring
        _ = 0 := hx₀_root
    set y := x ^ 2
    have hy0 : 0 ≤ y := sq_nonneg x
    have hy1 : y ≤ 1 := by dsimp only [y]; nlinarith [hx0, hx1]
    have hy_cubic : 8 * y ^ 3 - 76 * y ^ 2 + 54 * y + 1 = 0 := by
      calc
        8 * y ^ 3 - 76 * y ^ 2 + 54 * y + 1
            = 8 * x ^ 6 - 76 * x ^ 4 + 54 * x ^ 2 + 1 := by dsimp only [y]; ring
        _ = 0 := hroot
    obtain ⟨hident, hq_neg⟩ := cubic_quotient_neg hy₀_pos hy₀_lt1 hy₀_cubic hy0 hy1
    rw [hident] at hy_cubic
    have hy_eq : y = y₀ :=
      sub_eq_zero.1 ((mul_eq_zero.1 hy_cubic).resolve_right hq_neg.ne)
    exact (sq_eq_sq₀ hx0.le hx₀_pos.le).1 hy_eq
  · rintro rfl
    exact ⟨half_optRadius_mem_Ioo, isRoot_constWidthOptPoly_half_optRadius⟩

/-- `constWidthOptPoly` has a unique root in the open interval `(0, 1)`. -/
theorem existsUnique_root_constWidthOptPoly_Ioo :
    ∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 ∧ constWidthOptPoly.IsRoot x :=
  ⟨optRadius / 2, ⟨half_optRadius_mem_Ioo, isRoot_constWidthOptPoly_half_optRadius⟩,
    fun _ hx ↦ root_constWidthOptPoly_Ioo_iff.1 hx⟩

/-- `optRadius / 2` is the least positive root of `constWidthOptPoly`. -/
theorem isLeast_pos_root_constWidthOptPoly :
    IsLeast {x : ℝ | 0 < x ∧ constWidthOptPoly.IsRoot x} (optRadius / 2) := by
  refine ⟨⟨half_optRadius_mem_Ioo.1, isRoot_constWidthOptPoly_half_optRadius⟩, ?_⟩
  rintro x ⟨hx_pos, hroot⟩
  by_cases hx1 : x < 1
  · have hxeq : x = optRadius / 2 := root_constWidthOptPoly_Ioo_iff.1 ⟨⟨hx_pos, hx1⟩, hroot⟩
    exact hxeq.ge
  · push Not at hx1
    exact half_optRadius_mem_Ioo.2.le.trans hx1

end Real

end Papers.arxiv_2405_18501
