module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berry Schoenmakers, "Amortized Analysis of
   Leftist Heaps", arXiv:2411.11051, https://arxiv.org/abs/2411.11051, DOI:
   https://doi.org/10.1007/978-3-031-75783-9_3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2411_11051.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amortized Analysis of Weight-Biased Leftist Heaps

This module formalizes Section 4 and the Section 7 Sleator–Tarjan
potential remark of Berry Schoenmakers, *Amortized Analysis of Leftist Heaps* (`arXiv:2411.11051`):

- The Kaldewaij–Schoenmakers bases `α = φ ^ (2φ - 1)` and `β = φ ^ (φ + 2)` and the elementary
  inequality `log_β(β n / (m + n)) ≤ log_α((m + n) / m)` for `m, n > 0`.
- The potential `Φ` (`wbPotential`) with `φ(t, u) = max (log_β(β |u| / (|t| + |u|))) 0`,
  Eq. (2), Eq. (3), and the bounds
  `A[meld](x, y) ≤ log_φ |x ⋈ y|` and `A[delmin](x) ≤ log_φ |x|`.
- The zero-singleton variant `wbZeroPotential` (`φ'(⟨⟩, ⟨⟩) = 0`), establishing Theorem 1
  verbatim with `A[single](a) = 0`, `A[meld](x, y) ≤ log_φ(|x| + |y|)`, and
  `A[delmin](x) ≤ log_φ |x|`, plus the witness `wbPotential_single_pos` showing that the unmodified
  `Φ` has `Φ(⟨a⟩) = 1 - log_β 2 > 0`.
- The convex-combination trade-off (`0 ≤ λ ≤ 1`) with the Section 3 rank potential, and the
  vanishing of the Sleator–Tarjan potential on weight-biased trees.
-/

public section

namespace Papers.arxiv_2411_11051

universe u

/-! ## Bases `α = φ ^ (2φ - 1)` and `β = φ ^ (φ + 2)` and logarithmic identities -/

/-- The base `α = φ ^ (2φ - 1) ≈ 2.933` from Section 4 (following Kaldewaij–Schoenmakers). -/
noncomputable def alphaBase : ℝ :=
  Real.goldenRatio ^ (2 * Real.goldenRatio - 1)

/-- The base `β = φ ^ (φ + 2) ≈ 5.703` from Section 4 (following Kaldewaij–Schoenmakers). -/
noncomputable def betaBase : ℝ :=
  Real.goldenRatio ^ (Real.goldenRatio + 2)

/-- `1 < α`. -/
theorem one_lt_alphaBase : 1 < alphaBase := by
  have hφ : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  unfold alphaBase
  exact Real.one_lt_rpow hφ (by linarith)

/-- `0 < α`. -/
theorem alphaBase_pos : 0 < alphaBase := lt_trans zero_lt_one one_lt_alphaBase

/-- `1 < β`. -/
theorem one_lt_betaBase : 1 < betaBase := by
  have hφ : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  unfold betaBase
  exact Real.one_lt_rpow hφ (by linarith)

/-- `0 < β`. -/
theorem betaBase_pos : 0 < betaBase := lt_trans zero_lt_one one_lt_betaBase

/-- `Real.log alphaBase = (2 * φ - 1) * Real.log φ`. -/
theorem log_alphaBase :
    Real.log alphaBase = (2 * Real.goldenRatio - 1) * Real.log Real.goldenRatio := by
  unfold alphaBase
  rw [Real.log_rpow Real.goldenRatio_pos]

/-- `Real.log betaBase = (φ + 2) * Real.log φ`. -/
theorem log_betaBase :
    Real.log betaBase = (Real.goldenRatio + 2) * Real.log Real.goldenRatio := by
  unfold betaBase
  rw [Real.log_rpow Real.goldenRatio_pos]

/-- `2 < β`. -/
theorem two_lt_betaBase : (2 : ℝ) < betaBase := by
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hpow : Real.goldenRatio ^ (2 : ℝ) < betaBase := by
    unfold betaBase
    exact Real.rpow_lt_rpow_of_exponent_lt hφ1 (by linarith)
  have h2 : Real.goldenRatio ^ (2 : ℝ) = Real.goldenRatio + 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hsq]
  rw [h2] at hpow
  linarith

/-- Section 4 identity: `log_α φ + 2 log_β φ = 1`. -/
theorem logb_alpha_goldenRatio_add_two_logb_beta :
    Real.logb alphaBase Real.goldenRatio + 2 * Real.logb betaBase Real.goldenRatio = 1 := by
  have hφ : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hlogφ : Real.log Real.goldenRatio ≠ 0 := ne_of_gt (Real.log_pos hφ)
  have h1 : 2 * Real.goldenRatio - 1 ≠ 0 := by linarith
  have h2 : Real.goldenRatio + 2 ≠ 0 := by linarith
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [Real.logb, log_alphaBase, log_betaBase]
  field_simp [hlogφ, h1, h2]
  nlinarith [h5]

/-- Change-of-base identity combining `log_α x` and `2 log_β x` into `log_φ x`. -/
theorem logb_alpha_add_two_logb_beta (x : ℝ) :
    Real.logb alphaBase x + 2 * Real.logb betaBase x = Real.logb Real.goldenRatio x := by
  have hφ : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hlogφ : Real.log Real.goldenRatio ≠ 0 := ne_of_gt (Real.log_pos hφ)
  have h1 : 2 * Real.goldenRatio - 1 ≠ 0 := by linarith
  have h2 : Real.goldenRatio + 2 ≠ 0 := by linarith
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [Real.logb, log_alphaBase, log_betaBase]
  field_simp [hlogφ, h1, h2]
  have hcoeff :
      (1 + Real.sqrt 5 + 2 ^ 2 + 2 ^ 2 * (1 + Real.sqrt 5 - 1)) =
        (1 + Real.sqrt 5 - 1) * (1 + Real.sqrt 5 + 2 ^ 2) := by
    nlinarith [h5]
  linear_combination Real.log x * hcoeff

/-- Elementary bound `β < 8` (used to absorb the singleton adjustment in Theorem 1). -/
theorem betaBase_lt_eight : betaBase < 8 := by
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hpow : betaBase < Real.goldenRatio ^ (4 : ℝ) := by
    unfold betaBase
    exact Real.rpow_lt_rpow_of_exponent_lt hφ1 (by linarith)
  have h4 : Real.goldenRatio ^ (4 : ℝ) = 3 * Real.goldenRatio + 2 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc Real.goldenRatio ^ 4 = (Real.goldenRatio ^ 2) ^ 2 := by ring
      _ = (Real.goldenRatio + 1) ^ 2 := by rw [hsq]
      _ = Real.goldenRatio ^ 2 + 2 * Real.goldenRatio + 1 := by ring
      _ = 3 * Real.goldenRatio + 2 := by rw [hsq]; ring
  rw [h4] at hpow
  linarith

/-- Elementary bound `1 < 3 * log_β 2`. -/
theorem one_lt_three_mul_logb_beta_two : 1 < 3 * Real.logb betaBase 2 := by
  have hβ1 : 1 < betaBase := one_lt_betaBase
  have hβ8 : betaBase < (2 : ℝ) ^ (3 : ℕ) := by
    have := betaBase_lt_eight
    norm_num at this ⊢
    exact this
  have hlog : Real.logb betaBase betaBase < Real.logb betaBase ((2 : ℝ) ^ (3 : ℕ)) :=
    Real.logb_lt_logb hβ1 betaBase_pos hβ8
  rw [Real.logb_self_eq_one hβ1, Real.logb_pow] at hlog
  simpa using hlog

/-- Elementary bound `1 ≤ log_α 2 + log_β 2` (needed for the singleton base case of Theorem 1). -/
theorem one_le_logb_alpha_two_add_logb_beta_two :
    1 ≤ Real.logb alphaBase 2 + Real.logb betaBase 2 := by
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_lt : Real.sqrt 5 < 2.24 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt5_gt : (2.2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hφ_lt : Real.goldenRatio < 1.62 := by
    rw [Real.goldenRatio]; linarith
  have hφ_gt : (1.6 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]; linarith
  have hφ10 : Real.goldenRatio ^ (10 : ℕ) = 55 * Real.goldenRatio + 34 := by
    have h3 : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
      calc Real.goldenRatio ^ 3 = Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
        _ = Real.goldenRatio * (Real.goldenRatio + 1) := by rw [hsq]
        _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
        _ = 2 * Real.goldenRatio + 1 := by rw [hsq]; ring
    have h5p : Real.goldenRatio ^ 5 = 5 * Real.goldenRatio + 3 := by
      calc Real.goldenRatio ^ 5 = Real.goldenRatio ^ 2 * Real.goldenRatio ^ 3 := by ring
        _ = (Real.goldenRatio + 1) * (2 * Real.goldenRatio + 1) := by rw [hsq, h3]
        _ = 2 * Real.goldenRatio ^ 2 + 3 * Real.goldenRatio + 1 := by ring
        _ = 5 * Real.goldenRatio + 3 := by rw [hsq]; ring
    calc Real.goldenRatio ^ 10 = (Real.goldenRatio ^ 5) ^ 2 := by ring
      _ = (5 * Real.goldenRatio + 3) ^ 2 := by rw [h5p]
      _ = 25 * Real.goldenRatio ^ 2 + 30 * Real.goldenRatio + 9 := by ring
      _ = 55 * Real.goldenRatio + 34 := by rw [hsq]; ring
  have hpow : Real.goldenRatio ^ (10 : ℕ) < (2 : ℝ) ^ (7 : ℕ) := by
    rw [hφ10]; norm_num; linarith
  have hlog : Real.log (Real.goldenRatio ^ (10 : ℕ)) < Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
    Real.log_lt_log (pow_pos hφpos 10) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := Real.log_pos hφ1
  have h1 : 2 * Real.goldenRatio - 1 ≠ 0 := by linarith
  have h2 : Real.goldenRatio + 2 ≠ 0 := by linarith
  have hratio : Real.logb alphaBase 2 + Real.logb betaBase 2 =
      ((Real.goldenRatio + 1) / (Real.goldenRatio + 2)) *
        (Real.log 2 / Real.log Real.goldenRatio) := by
    simp only [Real.logb, log_alphaBase, log_betaBase]
    field_simp [h1, h2, ne_of_gt hlogφ_pos]
    ring_nf
    rw [h5]
    ring
  rw [hratio]
  have hfrac1 : (7 : ℝ) / 10 ≤ (Real.goldenRatio + 1) / (Real.goldenRatio + 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hfrac2 : (10 : ℝ) / 7 ≤ Real.log 2 / Real.log Real.goldenRatio := by
    rw [div_le_div_iff₀ (by norm_num) hlogφ_pos]
    linarith
  have hmul := mul_le_mul hfrac1 hfrac2 (by norm_num) (by positivity)
  linarith

/-- The Kaldewaij–Schoenmakers logarithmic inequality (Section 4):
`log_β (β n / (m + n)) ≤ log_α ((m + n) / m)` for all positive `m, n`. -/
theorem ks_log_ineq {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    Real.logb betaBase (betaBase * n / (m + n)) ≤ Real.logb alphaBase ((m + n) / m) := by
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos hφ1
  have hmn : 0 < m + n := add_pos hm hn
  let t : ℝ := n / (m + n)
  have ht : 0 < t := div_pos hn hmn
  have h1t_eq : 1 - t = m / (m + n) := by
    simp only [t]; field_simp [ne_of_gt hmn]; ring
  have h1t : 0 < 1 - t := by
    rw [h1t_eq]; exact div_pos hm hmn
  -- Apply `log x ≤ x - 1` to `φ^2 * t` and `φ * (1 - t)`.
  have hle1 : Real.log (Real.goldenRatio ^ 2 * t) ≤ Real.goldenRatio ^ 2 * t - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos (pow_pos hφpos 2) ht)
  have hle2 : Real.log (Real.goldenRatio * (1 - t)) ≤ Real.goldenRatio * (1 - t) - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos hφpos h1t)
  have hcomb : Real.log (Real.goldenRatio ^ 2 * t) +
      Real.goldenRatio * Real.log (Real.goldenRatio * (1 - t)) ≤ 0 := by
    have hmul : Real.goldenRatio * Real.log (Real.goldenRatio * (1 - t)) ≤
        Real.goldenRatio * (Real.goldenRatio * (1 - t) - 1) :=
      mul_le_mul_of_nonneg_left hle2 (le_of_lt hφpos)
    nlinarith [hle1, hmul, hsq]
  have hlog1 : Real.log (Real.goldenRatio ^ 2 * t) =
      2 * Real.log Real.goldenRatio + Real.log t := by
    rw [Real.log_mul (ne_of_gt (pow_pos hφpos 2)) (ne_of_gt ht), Real.log_pow]
    norm_num
  have hlog2 : Real.log (Real.goldenRatio * (1 - t)) =
      Real.log Real.goldenRatio + Real.log (1 - t) := by
    rw [Real.log_mul (ne_of_gt hφpos) (ne_of_gt h1t)]
  rw [hlog1, hlog2] at hcomb
  have hkey : (Real.goldenRatio + 2) * Real.log Real.goldenRatio +
      Real.log t + Real.goldenRatio * Real.log (1 - t) ≤ 0 := by
    linarith
  have hd2 : 0 < (Real.goldenRatio + 2) * Real.log Real.goldenRatio :=
    mul_pos (by linarith) hlogφ
  have hlhs : Real.logb betaBase (betaBase * n / (m + n)) =
      1 + Real.log t / ((Real.goldenRatio + 2) * Real.log Real.goldenRatio) := by
    have harg : betaBase * n / (m + n) = betaBase * t := by
      simp only [t]; ring
    rw [harg, Real.logb, Real.log_mul (ne_of_gt betaBase_pos) (ne_of_gt ht), log_betaBase]
    field_simp [ne_of_gt hd2]
  have hrhs : Real.logb alphaBase ((m + n) / m) =
      -(Real.log (1 - t) / ((2 * Real.goldenRatio - 1) * Real.log Real.goldenRatio)) := by
    have harg : (m + n) / m = (1 - t)⁻¹ := by
      rw [h1t_eq, inv_div]
    rw [harg, Real.logb, Real.log_inv, log_alphaBase, neg_div]
  rw [hlhs, hrhs]
  have hdiv :
      ((Real.goldenRatio + 2) * Real.log Real.goldenRatio +
        Real.log t + Real.goldenRatio * Real.log (1 - t)) /
        ((Real.goldenRatio + 2) * Real.log Real.goldenRatio) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hkey (le_of_lt hd2)
  have hrewrite :
      1 + Real.log t / ((Real.goldenRatio + 2) * Real.log Real.goldenRatio) +
        Real.log (1 - t) / ((2 * Real.goldenRatio - 1) * Real.log Real.goldenRatio) =
      ((Real.goldenRatio + 2) * Real.log Real.goldenRatio +
        Real.log t + Real.goldenRatio * Real.log (1 - t)) /
        ((Real.goldenRatio + 2) * Real.log Real.goldenRatio) := by
    have hne1 : 2 * Real.goldenRatio - 1 ≠ 0 := by linarith
    have hne2 : Real.goldenRatio + 2 ≠ 0 := by linarith
    have hne3 : Real.log Real.goldenRatio ≠ 0 := ne_of_gt hlogφ
    field_simp [hne1, hne2, hne3]
    ring_nf
    rw [h5]
    ring
  linarith

/-! ## Potential function `Φ` of Section 4 and Equations (2)–(3) -/

/-- The node potential `φ(t, u) = max (log_β (β |u| / (|t| + |u|))) 0` of Section 4. -/
noncomputable def wbPairPot {α : Type u} (t u : BinaryTree α) : ℝ :=
  max (Real.logb betaBase (betaBase * (u.numLeaves : ℝ) /
    ((t.numLeaves : ℝ) + (u.numLeaves : ℝ)))) 0

/-- `0 ≤ φ(t, u)` (Section 4). -/
theorem wbPairPot_nonneg {α : Type u} (t u : BinaryTree α) : 0 ≤ wbPairPot t u :=
  le_max_right _ _

/-- `φ(t, u) ≤ 1` (Section 4). -/
theorem wbPairPot_le_one {α : Type u} (t u : BinaryTree α) : wbPairPot t u ≤ 1 := by
  unfold wbPairPot
  refine max_le ?_ zero_le_one
  have ht : (0 : ℝ) < t.numLeaves := by exact_mod_cast t.numLeaves_pos
  have hu : (0 : ℝ) < u.numLeaves := by exact_mod_cast u.numLeaves_pos
  have hpos : 0 < betaBase * (u.numLeaves : ℝ) / ((t.numLeaves : ℝ) + (u.numLeaves : ℝ)) :=
    div_pos (mul_pos betaBase_pos hu) (add_pos ht hu)
  have hle : betaBase * (u.numLeaves : ℝ) / ((t.numLeaves : ℝ) + (u.numLeaves : ℝ)) ≤ betaBase := by
    rw [div_le_iff₀ (add_pos ht hu)]
    nlinarith [betaBase_pos]
  calc Real.logb betaBase (betaBase * (u.numLeaves : ℝ) / ((t.numLeaves : ℝ) + (u.numLeaves : ℝ)))
      ≤ Real.logb betaBase betaBase := Real.logb_le_logb_of_le one_lt_betaBase hpos hle
    _ = 1 := Real.logb_self_eq_one one_lt_betaBase

/-- Equation (2): if `|t| ≤ |u|`, then `φ(u, t) ≤ φ(t, u)`. -/
theorem wbPairPot_swap_le {α : Type u} {t u : BinaryTree α} (h : t.numLeaves ≤ u.numLeaves) :
    wbPairPot u t ≤ wbPairPot t u := by
  unfold wbPairPot
  refine max_le_max_right 0 ?_
  have ht : (0 : ℝ) < t.numLeaves := by exact_mod_cast t.numLeaves_pos
  have hu : (0 : ℝ) < u.numLeaves := by exact_mod_cast u.numLeaves_pos
  have hpos : 0 < betaBase * (t.numLeaves : ℝ) / ((u.numLeaves : ℝ) + (t.numLeaves : ℝ)) :=
    div_pos (mul_pos betaBase_pos ht) (add_pos hu ht)
  have hle : (t.numLeaves : ℝ) ≤ (u.numLeaves : ℝ) := by exact_mod_cast h
  refine Real.logb_le_logb_of_le one_lt_betaBase hpos ?_
  rw [add_comm (u.numLeaves : ℝ) (t.numLeaves : ℝ)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle (le_of_lt betaBase_pos)) (le_of_lt (add_pos ht hu))

/-- Lower bound from the definition of `φ`: `log_β |u| + 1 - φ(t, u) ≤ log_β (|t| + |u|)`. -/
private theorem logb_beta_add_one_sub_wbPairPot {α : Type u} (t u : BinaryTree α) :
    Real.logb betaBase (u.numLeaves : ℝ) + 1 - wbPairPot t u ≤
      Real.logb betaBase ((t.numLeaves : ℝ) + (u.numLeaves : ℝ)) := by
  have ht : (0 : ℝ) < t.numLeaves := by exact_mod_cast t.numLeaves_pos
  have hu : (0 : ℝ) < u.numLeaves := by exact_mod_cast u.numLeaves_pos
  have htu : (0 : ℝ) < (t.numLeaves : ℝ) + (u.numLeaves : ℝ) := add_pos ht hu
  have hge : Real.logb betaBase (betaBase * (u.numLeaves : ℝ) /
      ((t.numLeaves : ℝ) + (u.numLeaves : ℝ))) ≤ wbPairPot t u := le_max_left _ _
  have hsplit : Real.logb betaBase (betaBase * (u.numLeaves : ℝ) /
      ((t.numLeaves : ℝ) + (u.numLeaves : ℝ))) =
      1 + Real.logb betaBase (u.numLeaves : ℝ) -
        Real.logb betaBase ((t.numLeaves : ℝ) + (u.numLeaves : ℝ)) := by
    rw [Real.logb_div (ne_of_gt (mul_pos betaBase_pos hu)) (ne_of_gt htu),
      Real.logb_mul (ne_of_gt betaBase_pos) (ne_of_gt hu),
      Real.logb_self_eq_one one_lt_betaBase]
  linarith

/-- Consequence of `ks_log_ineq`: `log_α |m| + φ(m, n) ≤ log_α (|m| + |n|)`. -/
private theorem logb_alpha_add_wbPairPot_le {α : Type u} (m n : BinaryTree α) :
    Real.logb alphaBase (m.numLeaves : ℝ) + wbPairPot m n ≤
      Real.logb alphaBase ((m.numLeaves : ℝ) + (n.numLeaves : ℝ)) := by
  have hm : (0 : ℝ) < m.numLeaves := by exact_mod_cast m.numLeaves_pos
  have hn : (0 : ℝ) < n.numLeaves := by exact_mod_cast n.numLeaves_pos
  have hmn : (0 : ℝ) < (m.numLeaves : ℝ) + (n.numLeaves : ℝ) := add_pos hm hn
  unfold wbPairPot
  rcases max_cases
    (Real.logb betaBase (betaBase * (n.numLeaves : ℝ) / ((m.numLeaves : ℝ) + (n.numLeaves : ℝ))))
    (0 : ℝ) with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax]
    have hks := ks_log_ineq hm hn
    have hdiv : Real.logb alphaBase (((m.numLeaves : ℝ) + (n.numLeaves : ℝ)) / (m.numLeaves : ℝ)) =
        Real.logb alphaBase ((m.numLeaves : ℝ) + (n.numLeaves : ℝ)) -
          Real.logb alphaBase (m.numLeaves : ℝ) :=
      Real.logb_div (ne_of_gt hmn) (ne_of_gt hm)
    linarith
  · rw [hmax, add_zero]
    exact Real.logb_le_logb_of_le one_lt_alphaBase hm (by linarith)

/-- The potential function `Φ` of Section 4: `Φ⟨⟩ = 0`, `Φ⟨t, a, u⟩ = Φ(t) + φ(t, u) + Φ(u)`. -/
noncomputable def wbPotential {α : Type u} : BinaryTree α → ℝ
  | .nil => 0
  | .node _ t u => wbPotential t + wbPairPot t u + wbPotential u

@[simp] theorem wbPotential_nil {α : Type u} : wbPotential (.nil : BinaryTree α) = 0 := by
  rw [wbPotential]

@[simp] theorem wbPotential_node {α : Type u} (a : α) (t u : BinaryTree α) :
    wbPotential (.node a t u) = wbPotential t + wbPairPot t u + wbPotential u := by
  rw [wbPotential]

/-- `Φ(x) ≥ 0` for all binary trees `x`. -/
theorem wbPotential_nonneg {α : Type u} (x : BinaryTree α) : 0 ≤ wbPotential x := by
  induction x with
  | nil => simp
  | node a t u iht ihu =>
    simp only [wbPotential_node]
    linarith [wbPairPot_nonneg t u]

/-- Value of `φ(⟨⟩, ⟨⟩) = 1 - log_β 2`. -/
theorem wbPairPot_nil_nil {α : Type u} :
    wbPairPot (.nil : BinaryTree α) .nil = 1 - Real.logb betaBase 2 := by
  have h1 : Real.logb betaBase (betaBase / 2) = 1 - Real.logb betaBase 2 := by
    rw [Real.logb_div (ne_of_gt betaBase_pos) (by norm_num), Real.logb_self_eq_one one_lt_betaBase]
  have hpos : 0 ≤ Real.logb betaBase (betaBase / 2) :=
    Real.logb_nonneg one_lt_betaBase (by linarith [two_lt_betaBase])
  simp only [wbPairPot, BinaryTree.numLeaves, Nat.cast_one, mul_one]
  norm_num
  rw [max_eq_left hpos, h1]

/-- Value of `Φ` on a singleton: `Φ(⟨a⟩) = 1 - log_β 2`. -/
theorem wbPotential_single {α : Type u} (a : α) :
    wbPotential (single a) = 1 - Real.logb betaBase 2 := by
  rw [single_eq_node, wbPotential_node, wbPotential_nil, wbPairPot_nil_nil, zero_add, add_zero]

/-- For the unmodified Section 4 potential `Φ`, `Φ(⟨a⟩) > 0` (so `A[single](a) = 1 - log_β 2 > 0`).
See `wbZeroPotential` and `theorem_weightBiased_amortized_bounds` for the zero-singleton potential
witnessing Theorem 1 with `A[single](a) = 0`. -/
theorem wbPotential_single_pos {α : Type u} (a : α) : 0 < wbPotential (single a) := by
  rw [wbPotential_single]
  have hlt : Real.logb betaBase 2 < 1 := by
    calc Real.logb betaBase 2 < Real.logb betaBase betaBase :=
          Real.logb_lt_logb one_lt_betaBase (by norm_num) two_lt_betaBase
      _ = 1 := Real.logb_self_eq_one one_lt_betaBase
  linarith

/-- Key balancing step for `wbPotential`: `Φ(bal .weightBiased a t m) ≤ Φ(t) + Φ(m) + φ(m, t)`. -/
private theorem wbPotential_bal_weightBiased_le {α : Type u} (a : α) (t m : BinaryTree α) :
    wbPotential (bal .weightBiased a t m) ≤ wbPotential t + wbPotential m + wbPairPot m t := by
  by_cases h : m.numNodes < t.numNodes
  · rw [bal_weightBiased_of_gt a h, wbPotential_node]
    have hle : m.numLeaves ≤ t.numLeaves := by
      simp only [BinaryTree.numLeaves_eq_numNodes_succ]; omega
    linarith [wbPairPot_swap_le hle]
  · rw [bal_weightBiased_of_le a (not_lt.mp h), wbPotential_node]
    linarith

private theorem wb_step_algebra {α : Type u} (t u y m : BinaryTree α) :
    Real.logb alphaBase (m.numLeaves : ℝ) + wbPairPot m t +
      Real.logb betaBase (u.numLeaves : ℝ) + 1 - wbPairPot t u +
      Real.logb betaBase (y.numLeaves : ℝ) ≤
    Real.logb alphaBase ((t.numLeaves : ℝ) + (m.numLeaves : ℝ)) +
      Real.logb betaBase ((t.numLeaves : ℝ) + (u.numLeaves : ℝ)) +
      Real.logb betaBase (y.numLeaves : ℝ) := by
  have h1 := logb_beta_add_one_sub_wbPairPot t u
  have h2 := logb_alpha_add_wbPairPot_le m t
  rw [add_comm (m.numLeaves : ℝ) (t.numLeaves : ℝ)] at h2
  linarith

/-- Equation (3): for all binary trees `x` and `y`,
`A[⋈](x, y) ≤ log_α |x ⋈ y| + log_β |x| + log_β |y|`. -/
theorem amortizedMeld_wbPotential_le_ind {α : Type u} [LinearOrder α] (x y : BinaryTree α) :
    amortizedMeld wbPotential .weightBiased x y ≤
      Real.logb alphaBase ((meld .weightBiased x y).numLeaves : ℝ) +
      Real.logb betaBase (x.numLeaves : ℝ) +
      Real.logb betaBase (y.numLeaves : ℝ) := by
  fun_induction meld .weightBiased x y with
  | case1 =>
    simp
  | case2 a t u ih =>
    set m := meld .weightBiased u .nil
    have hbal := wbPotential_bal_weightBiased_le a t m
    have hstep := wb_step_algebra t u (.nil : BinaryTree α) m
    have hmeld : meld .weightBiased (.node a t u) .nil = bal .weightBiased a t m :=
      meld_node_left .weightBiased a t u .nil le_top
    have hA : amortizedMeld wbPotential .weightBiased (.node a t u) .nil ≤
        amortizedMeld wbPotential .weightBiased u .nil + 1 - wbPairPot t u + wbPairPot m t := by
      simp only [amortizedMeld_eq, rank_node, rank_nil, Nat.cast_add,
        Nat.cast_one, wbPotential_node, wbPotential_nil, hmeld]
      linarith
    have hlv : (bal .weightBiased a t m).numLeaves = t.numLeaves + m.numLeaves :=
      numLeaves_bal .weightBiased a t m
    rw [hlv]
    simp only [BinaryTree.numLeaves, Nat.cast_add] at hstep ih ⊢
    linarith [hA, ih, hstep]
  | case3 b t' u' ih =>
    set m := meld .weightBiased .nil u'
    have hbal := wbPotential_bal_weightBiased_le b t' m
    have hstep := wb_step_algebra t' u' (.nil : BinaryTree α) m
    have hmeld : meld .weightBiased .nil (.node b t' u') = bal .weightBiased b t' m :=
      meld_node_right .weightBiased .nil b t' u' (by simp)
    have hA : amortizedMeld wbPotential .weightBiased .nil (.node b t' u') ≤
        amortizedMeld wbPotential .weightBiased .nil u' + 1 - wbPairPot t' u' + wbPairPot m t' := by
      simp only [amortizedMeld_eq, rank_node, rank_nil, Nat.cast_add,
        Nat.cast_one, wbPotential_node, wbPotential_nil, hmeld]
      linarith
    have hlv : (bal .weightBiased b t' m).numLeaves = t'.numLeaves + m.numLeaves :=
      numLeaves_bal .weightBiased b t' m
    rw [hlv]
    simp only [BinaryTree.numLeaves, Nat.cast_add] at hstep ih ⊢
    linarith [hA, ih, hstep]
  | case4 a t u b t' u' hab ih =>
    set y := BinaryTree.node b t' u'
    set m := meld .weightBiased u y
    have hbal := wbPotential_bal_weightBiased_le a t m
    have hstep := wb_step_algebra t u y m
    have hmeld : meld .weightBiased (.node a t u) y = bal .weightBiased a t m :=
      meld_node_left .weightBiased a t u y (WithTop.coe_le_coe.mpr hab)
    have hA : amortizedMeld wbPotential .weightBiased (.node a t u) y ≤
        amortizedMeld wbPotential .weightBiased u y + 1 - wbPairPot t u + wbPairPot m t := by
      simp only [amortizedMeld_eq, rank_node, Nat.cast_add, Nat.cast_one,
        wbPotential_node, hmeld]
      linarith
    have hlv : (bal .weightBiased a t m).numLeaves = t.numLeaves + m.numLeaves :=
      numLeaves_bal .weightBiased a t m
    rw [hlv]
    simp only [BinaryTree.numLeaves, Nat.cast_add]
    linarith [hA, ih, hstep]
  | case5 a t u b t' u' hab ih =>
    set x := BinaryTree.node a t u
    set m := meld .weightBiased x u'
    have hbal := wbPotential_bal_weightBiased_le b t' m
    have hstep := wb_step_algebra t' u' x m
    have hmeld : meld .weightBiased x (.node b t' u') = bal .weightBiased b t' m :=
      meld_node_right .weightBiased x b t' u' (fun h => hab (WithTop.coe_le_coe.mp h))
    have hA : amortizedMeld wbPotential .weightBiased x (.node b t' u') ≤
        amortizedMeld wbPotential .weightBiased x u' + 1 - wbPairPot t' u' + wbPairPot m t' := by
      simp only [amortizedMeld_eq, rank_node, Nat.cast_add, Nat.cast_one,
        wbPotential_node, hmeld]
      linarith
    have hlv : (bal .weightBiased b t' m).numLeaves = t'.numLeaves + m.numLeaves :=
      numLeaves_bal .weightBiased b t' m
    rw [hlv]
    simp only [BinaryTree.numLeaves, Nat.cast_add]
    linarith [hA, ih, hstep]

/-- Section 4 `meld` bound for `wbPotential`: `A[⋈](x, y) ≤ log_φ |x ⋈ y|`. -/
theorem amortizedMeld_wbPotential_le_logb_goldenRatio {α : Type u} [LinearOrder α]
    (x y : BinaryTree α) :
    amortizedMeld wbPotential .weightBiased x y ≤
      Real.logb Real.goldenRatio ((meld .weightBiased x y).numLeaves : ℝ) := by
  have h1 := amortizedMeld_wbPotential_le_ind x y
  have hx : Real.logb betaBase (x.numLeaves : ℝ) ≤
      Real.logb betaBase ((meld .weightBiased x y).numLeaves : ℝ) :=
    Real.logb_le_logb_of_le one_lt_betaBase (by exact_mod_cast x.numLeaves_pos)
      (by exact_mod_cast numLeaves_le_numLeaves_meld_left .weightBiased x y)
  have hy : Real.logb betaBase (y.numLeaves : ℝ) ≤
      Real.logb betaBase ((meld .weightBiased x y).numLeaves : ℝ) :=
    Real.logb_le_logb_of_le one_lt_betaBase (by exact_mod_cast y.numLeaves_pos)
      (by exact_mod_cast numLeaves_le_numLeaves_meld_right .weightBiased x y)
  have hcomb := logb_alpha_add_two_logb_beta ((meld .weightBiased x y).numLeaves : ℝ)
  linarith

/-- Section 4 `delmin` bound for `wbPotential`: `A[delmin](x) ≤ log_φ |x|`. -/
theorem amortizedDelmin_wbPotential_le_logb_goldenRatio {α : Type u} [LinearOrder α]
    (x : BinaryTree α) :
    amortizedDelmin wbPotential .weightBiased x ≤
      Real.logb Real.goldenRatio (x.numLeaves : ℝ) := by
  cases x with
  | nil => simp
  | node a t u =>
    have h1 := amortizedMeld_wbPotential_le_logb_goldenRatio t u
    have hφ : 0 ≤ wbPairPot t u := wbPairPot_nonneg t u
    have hlv : (meld .weightBiased t u).numLeaves ≤ (BinaryTree.node a t u).numLeaves := by
      have := numLeaves_meld_add_one .weightBiased t u
      simp only [BinaryTree.numLeaves]; omega
    have hlog : Real.logb Real.goldenRatio ((meld .weightBiased t u).numLeaves : ℝ) ≤
        Real.logb Real.goldenRatio ((BinaryTree.node a t u).numLeaves : ℝ) :=
      Real.logb_le_logb_of_le Real.one_lt_goldenRatio
        (by exact_mod_cast (meld .weightBiased t u).numLeaves_pos) (by exact_mod_cast hlv)
    rw [amortizedDelmin_node, wbPotential_node]
    rw [amortizedMeld_eq] at h1
    linarith

/-! ## Zero-singleton potential and Theorem 1 -/

/-- Modified node potential `φ'` matching `wbPairPot` on every non-singleton node and vanishing on
`(.nil, .nil)` so that `single a` has potential and amortized cost `0`. -/
noncomputable def wbZeroPairPot {α : Type u} : BinaryTree α → BinaryTree α → ℝ
  | .nil, .nil => 0
  | t, u => wbPairPot t u

/-- `0 ≤ φ'(t, u)`. -/
theorem wbZeroPairPot_nonneg {α : Type u} (t u : BinaryTree α) : 0 ≤ wbZeroPairPot t u := by
  cases t <;> cases u <;> simp [wbZeroPairPot, wbPairPot_nonneg]

/-- `φ'(t, u) ≤ φ(t, u)`. -/
theorem wbZeroPairPot_le_wbPairPot {α : Type u} (t u : BinaryTree α) :
    wbZeroPairPot t u ≤ wbPairPot t u := by
  cases t <;> cases u <;> simp [wbZeroPairPot, wbPairPot_nonneg]

/-- `φ'(t, u) = φ(t, u)` whenever `t ≠ .nil ∨ u ≠ .nil`. -/
theorem wbZeroPairPot_eq_wbPairPot {α : Type u} {t u : BinaryTree α} (h : t ≠ .nil ∨ u ≠ .nil) :
    wbZeroPairPot t u = wbPairPot t u := by
  cases t <;> cases u
  · simp at h
  · rfl
  · rfl
  · rfl

/-- Zero-singleton potential `Φ'` witnessing Theorem 1 verbatim. -/
noncomputable def wbZeroPotential {α : Type u} : BinaryTree α → ℝ
  | .nil => 0
  | .node _ t u => wbZeroPotential t + wbZeroPairPot t u + wbZeroPotential u

@[simp] theorem wbZeroPotential_nil {α : Type u} : wbZeroPotential (.nil : BinaryTree α) = 0 := by
  rw [wbZeroPotential]

@[simp] theorem wbZeroPotential_node {α : Type u} (a : α) (t u : BinaryTree α) :
    wbZeroPotential (.node a t u) = wbZeroPotential t + wbZeroPairPot t u + wbZeroPotential u := by
  rw [wbZeroPotential]

@[simp] theorem wbZeroPotential_single {α : Type u} (a : α) :
    wbZeroPotential (single a) = 0 := by
  rw [single_eq_node, wbZeroPotential_node, wbZeroPotential_nil]
  simp [wbZeroPairPot]

/-- `Φ'(x) ≥ 0` for all binary trees `x`. -/
theorem wbZeroPotential_nonneg {α : Type u} (x : BinaryTree α) : 0 ≤ wbZeroPotential x := by
  induction x with
  | nil => simp
  | node a t u iht ihu =>
    simp only [wbZeroPotential_node]
    linarith [wbZeroPairPot_nonneg t u]

private theorem wbZeroPotential_bal_weightBiased_le {α : Type u} (a : α) (t m : BinaryTree α) :
    wbZeroPotential (bal .weightBiased a t m) ≤
      wbZeroPotential t + wbZeroPotential m + wbPairPot m t := by
  by_cases h : m.numNodes < t.numNodes
  · rw [bal_weightBiased_of_gt a h, wbZeroPotential_node]
    have hle : m.numLeaves ≤ t.numLeaves := by
      simp only [BinaryTree.numLeaves_eq_numNodes_succ]; omega
    linarith [wbZeroPairPot_le_wbPairPot t m, wbPairPot_swap_le hle]
  · rw [bal_weightBiased_of_le a (not_lt.mp h), wbZeroPotential_node]
    linarith [wbZeroPairPot_le_wbPairPot m t]

/-- When the right operand is `.nil`, `wbZeroPotential` satisfies Eq. (3) with zero excess. -/
private theorem amortizedMeld_wbZeroPotential_le_of_nil_right {α : Type u} [LinearOrder α]
    (x : BinaryTree α) :
    amortizedMeld wbZeroPotential .weightBiased x .nil ≤
      Real.logb alphaBase ((meld .weightBiased x .nil).numLeaves : ℝ) +
      Real.logb betaBase (x.numLeaves : ℝ) +
      Real.logb betaBase ((.nil : BinaryTree α).numLeaves : ℝ) := by
  induction x with
  | nil => simp
  | node a t u _ ihu =>
    by_cases htu : t = .nil ∧ u = .nil
    · rcases htu with ⟨rfl, rfl⟩
      have hm : meld .weightBiased (.node a .nil .nil) .nil = .node a .nil .nil :=
        meld_single_nil .weightBiased a
      simp only [amortizedMeld_eq, hm, rank_node, rank_nil, wbZeroPotential_node,
        wbZeroPotential_nil, wbZeroPairPot, BinaryTree.numLeaves, Nat.cast_one, Nat.cast_zero,
        Nat.cast_add, Real.logb_one, add_zero]
      norm_num
      exact one_le_logb_alpha_two_add_logb_beta_two
    · have hne : t ≠ .nil ∨ u ≠ .nil := not_and_or.mp htu
      set m := meld .weightBiased u .nil
      have hbal := wbZeroPotential_bal_weightBiased_le a t m
      have hstep := wb_step_algebra t u (.nil : BinaryTree α) m
      have hpair : wbZeroPairPot t u = wbPairPot t u := wbZeroPairPot_eq_wbPairPot hne
      have hmeld : meld .weightBiased (.node a t u) .nil = bal .weightBiased a t m :=
        meld_node_left .weightBiased a t u .nil le_top
      have hA : amortizedMeld wbZeroPotential .weightBiased (.node a t u) .nil ≤
          amortizedMeld wbZeroPotential .weightBiased u .nil + 1 - wbPairPot t u +
            wbPairPot m t := by
        simp only [amortizedMeld_eq, rank_node, rank_nil, Nat.cast_add,
          Nat.cast_one, wbZeroPotential_node, wbZeroPotential_nil, hpair, hmeld]
        linarith
      have hlv : (bal .weightBiased a t m).numLeaves = t.numLeaves + m.numLeaves :=
        numLeaves_bal .weightBiased a t m
      rw [hmeld, hlv]
      simp only [BinaryTree.numLeaves, Nat.cast_add] at hstep ihu ⊢
      linarith [hA, ihu, hstep]

private theorem amortizedMeld_wbZeroPotential_le_of_nil_left {α : Type u} [LinearOrder α]
    (y : BinaryTree α) :
    amortizedMeld wbZeroPotential .weightBiased .nil y ≤
      Real.logb alphaBase ((meld .weightBiased .nil y).numLeaves : ℝ) +
      Real.logb betaBase ((.nil : BinaryTree α).numLeaves : ℝ) +
      Real.logb betaBase (y.numLeaves : ℝ) := by
  induction y with
  | nil => simp
  | node b t' u' _ ihu' =>
    by_cases htu : t' = .nil ∧ u' = .nil
    · rcases htu with ⟨rfl, rfl⟩
      have hm : meld .weightBiased .nil (.node b .nil .nil) = .node b .nil .nil :=
        meld_nil_single .weightBiased b
      simp only [amortizedMeld_eq, hm, rank_node, rank_nil, wbZeroPotential_node,
        wbZeroPotential_nil, wbZeroPairPot, BinaryTree.numLeaves, Nat.cast_one, Nat.cast_zero,
        Nat.cast_add, Real.logb_one, add_zero]
      norm_num
      exact one_le_logb_alpha_two_add_logb_beta_two
    · have hne : t' ≠ .nil ∨ u' ≠ .nil := not_and_or.mp htu
      set m := meld .weightBiased .nil u'
      have hbal := wbZeroPotential_bal_weightBiased_le b t' m
      have hstep := wb_step_algebra t' u' (.nil : BinaryTree α) m
      have hpair : wbZeroPairPot t' u' = wbPairPot t' u' := wbZeroPairPot_eq_wbPairPot hne
      have hmeld : meld .weightBiased .nil (.node b t' u') = bal .weightBiased b t' m :=
        meld_node_right .weightBiased .nil b t' u' (by simp)
      have hA : amortizedMeld wbZeroPotential .weightBiased .nil (.node b t' u') ≤
          amortizedMeld wbZeroPotential .weightBiased .nil u' + 1 - wbPairPot t' u' +
            wbPairPot m t' := by
        simp only [amortizedMeld_eq, rank_node, rank_nil, Nat.cast_add,
          Nat.cast_one, wbZeroPotential_node, wbZeroPotential_nil, hpair, hmeld]
        linarith
      have hlv : (bal .weightBiased b t' m).numLeaves = t'.numLeaves + m.numLeaves :=
        numLeaves_bal .weightBiased b t' m
      rw [hmeld, hlv]
      simp only [BinaryTree.numLeaves, Nat.cast_add] at hstep ihu' ⊢
      linarith [hA, ihu', hstep]

/-- For arbitrary trees `x, y`, `wbZeroPotential` satisfies Eq. (3) up to at most one singleton
offset `1 - log_β 2`. -/
private theorem amortizedMeld_wbZeroPotential_le_ind {α : Type u} [LinearOrder α]
    (x y : BinaryTree α) :
    amortizedMeld wbZeroPotential .weightBiased x y ≤
      Real.logb alphaBase ((meld .weightBiased x y).numLeaves : ℝ) +
      Real.logb betaBase (x.numLeaves : ℝ) +
      Real.logb betaBase (y.numLeaves : ℝ) +
      (1 - Real.logb betaBase 2) := by
  have hc : wbPairPot (.nil : BinaryTree α) .nil = 1 - Real.logb betaBase 2 := wbPairPot_nil_nil
  have hc_nonneg : 0 ≤ 1 - Real.logb betaBase 2 := by
    rw [← hc]; exact wbPairPot_nonneg .nil .nil
  fun_induction meld .weightBiased x y with
  | case1 =>
    simp [hc_nonneg]
  | case2 a t u _ =>
    have h := amortizedMeld_wbZeroPotential_le_of_nil_right (.node a t u)
    have hmeld : meld .weightBiased (.node a t u) .nil =
        bal .weightBiased a t (meld .weightBiased u .nil) :=
      meld_node_left .weightBiased a t u .nil le_top
    rw [hmeld] at h
    linarith
  | case3 b t' u' _ =>
    have h := amortizedMeld_wbZeroPotential_le_of_nil_left (.node b t' u')
    have hmeld : meld .weightBiased .nil (.node b t' u') =
        bal .weightBiased b t' (meld .weightBiased .nil u') :=
      meld_node_right .weightBiased .nil b t' u' (by simp)
    rw [hmeld] at h
    linarith
  | case4 a t u b t' u' hab ih =>
    set y := BinaryTree.node b t' u'
    set m := meld .weightBiased u y
    have hbal := wbZeroPotential_bal_weightBiased_le a t m
    have hstep := wb_step_algebra t u y m
    have hmeld : meld .weightBiased (.node a t u) y = bal .weightBiased a t m :=
      meld_node_left .weightBiased a t u y (WithTop.coe_le_coe.mpr hab)
    have hlv : (bal .weightBiased a t m).numLeaves = t.numLeaves + m.numLeaves :=
      numLeaves_bal .weightBiased a t m
    by_cases htu : t = .nil ∧ u = .nil
    · rcases htu with ⟨rfl, rfl⟩
      have hnil := amortizedMeld_wbZeroPotential_le_of_nil_left y
      have hA : amortizedMeld wbZeroPotential .weightBiased (.node a .nil .nil) y ≤
          amortizedMeld wbZeroPotential .weightBiased .nil y + 1 -
            wbPairPot (.nil : BinaryTree α) .nil + wbPairPot m .nil +
            (1 - Real.logb betaBase 2) := by
        simp only [amortizedMeld_eq, rank_node, rank_nil, Nat.cast_add,
          Nat.cast_one, wbZeroPotential_node, wbZeroPotential_nil, wbZeroPairPot, hmeld]
        dsimp only [m] at hbal ⊢
        rw [wbZeroPotential_nil] at hbal
        linarith [hbal, hc]
      rw [hlv]
      simp only [BinaryTree.numLeaves, Nat.cast_add] at hstep hnil ⊢
      linarith [hA, hnil, hstep]
    · have hpair : wbZeroPairPot t u = wbPairPot t u :=
        wbZeroPairPot_eq_wbPairPot (not_and_or.mp htu)
      have hA : amortizedMeld wbZeroPotential .weightBiased (.node a t u) y ≤
          amortizedMeld wbZeroPotential .weightBiased u y + 1 - wbPairPot t u +
            wbPairPot m t := by
        simp only [amortizedMeld_eq, rank_node, Nat.cast_add, Nat.cast_one,
          wbZeroPotential_node, hpair, hmeld]
        linarith
      rw [hlv]
      simp only [BinaryTree.numLeaves, Nat.cast_add] at hstep ih ⊢
      linarith [hA, ih, hstep]
  | case5 a t u b t' u' hab ih =>
    set x := BinaryTree.node a t u
    set m := meld .weightBiased x u'
    have hbal := wbZeroPotential_bal_weightBiased_le b t' m
    have hstep := wb_step_algebra t' u' x m
    have hmeld : meld .weightBiased x (.node b t' u') = bal .weightBiased b t' m :=
      meld_node_right .weightBiased x b t' u' (fun h => hab (WithTop.coe_le_coe.mp h))
    have hlv : (bal .weightBiased b t' m).numLeaves = t'.numLeaves + m.numLeaves :=
      numLeaves_bal .weightBiased b t' m
    by_cases htu : t' = .nil ∧ u' = .nil
    · rcases htu with ⟨rfl, rfl⟩
      have hnil := amortizedMeld_wbZeroPotential_le_of_nil_right x
      have hA : amortizedMeld wbZeroPotential .weightBiased x (.node b .nil .nil) ≤
          amortizedMeld wbZeroPotential .weightBiased x .nil + 1 -
            wbPairPot (.nil : BinaryTree α) .nil + wbPairPot m .nil +
            (1 - Real.logb betaBase 2) := by
        simp only [amortizedMeld_eq, rank_node, rank_nil, Nat.cast_add,
          Nat.cast_one, wbZeroPotential_node, wbZeroPotential_nil, wbZeroPairPot, hmeld]
        dsimp only [m] at hbal ⊢
        rw [wbZeroPotential_nil] at hbal
        linarith [hbal, hc]
      rw [hlv]
      simp only [BinaryTree.numLeaves, Nat.cast_add] at hstep hnil ⊢
      linarith [hA, hnil, hstep]
    · have hpair : wbZeroPairPot t' u' = wbPairPot t' u' :=
        wbZeroPairPot_eq_wbPairPot (not_and_or.mp htu)
      have hA : amortizedMeld wbZeroPotential .weightBiased x (.node b t' u') ≤
          amortizedMeld wbZeroPotential .weightBiased x u' + 1 - wbPairPot t' u' +
            wbPairPot m t' := by
        simp only [amortizedMeld_eq, rank_node, Nat.cast_add, Nat.cast_one,
          wbZeroPotential_node, hpair, hmeld]
        linarith
      rw [hlv]
      simp only [BinaryTree.numLeaves, Nat.cast_add] at hstep ih ⊢
      linarith [hA, ih, hstep]

/-- For the zero-singleton potential `Φ'`, `A[meld](x, y) ≤ log_φ(|x| + |y|)`. -/
theorem amortizedMeld_wbZeroPotential_le {α : Type u} [LinearOrder α] (x y : BinaryTree α) :
    amortizedMeld wbZeroPotential .weightBiased x y ≤
      Real.logb Real.goldenRatio ((x.numLeaves : ℝ) + (y.numLeaves : ℝ)) := by
  have hind := amortizedMeld_wbZeroPotential_le_ind x y
  have hx : (0 : ℝ) < x.numLeaves := by exact_mod_cast x.numLeaves_pos
  have hy : (0 : ℝ) < y.numLeaves := by exact_mod_cast y.numLeaves_pos
  have hm : (0 : ℝ) < (meld .weightBiased x y).numLeaves := by
    exact_mod_cast (meld .weightBiased x y).numLeaves_pos
  have hmlt : ((meld .weightBiased x y).numLeaves : ℝ) ≤
      (x.numLeaves : ℝ) + (y.numLeaves : ℝ) := by
    exact_mod_cast le_of_lt (numLeaves_meld_lt_add .weightBiased x y)
  have hα : Real.logb alphaBase ((meld .weightBiased x y).numLeaves : ℝ) ≤
      Real.logb alphaBase ((x.numLeaves : ℝ) + (y.numLeaves : ℝ)) :=
    Real.logb_le_logb_of_le one_lt_alphaBase hm hmlt
  -- AM-GM: `|x| * |y| ≤ ((|x| + |y|) / 2)^2`, giving `- 2 * log_β 2`.
  have hamgm : (x.numLeaves : ℝ) * (y.numLeaves : ℝ) ≤
      (((x.numLeaves : ℝ) + (y.numLeaves : ℝ)) / 2) ^ 2 := by
    nlinarith [sq_nonneg ((x.numLeaves : ℝ) - (y.numLeaves : ℝ))]
  have hβ : Real.logb betaBase (x.numLeaves : ℝ) + Real.logb betaBase (y.numLeaves : ℝ) ≤
      2 * Real.logb betaBase ((x.numLeaves : ℝ) + (y.numLeaves : ℝ)) -
        2 * Real.logb betaBase 2 := by
    rw [← Real.logb_mul (ne_of_gt hx) (ne_of_gt hy)]
    have hlog := Real.logb_le_logb_of_le one_lt_betaBase (mul_pos hx hy) hamgm
    rw [Real.logb_pow, Real.logb_div (ne_of_gt (add_pos hx hy)) (by norm_num)] at hlog
    norm_num at hlog
    linarith
  have hcomb := logb_alpha_add_two_logb_beta ((x.numLeaves : ℝ) + (y.numLeaves : ℝ))
  have h3 := one_lt_three_mul_logb_beta_two
  linarith

/-- For the zero-singleton potential `Φ'`, `A[delmin](x) ≤ log_φ |x|`. -/
theorem amortizedDelmin_wbZeroPotential_le {α : Type u} [LinearOrder α] (x : BinaryTree α) :
    amortizedDelmin wbZeroPotential .weightBiased x ≤
      Real.logb Real.goldenRatio (x.numLeaves : ℝ) := by
  cases x with
  | nil => simp
  | node a t u =>
    have h1 := amortizedMeld_wbZeroPotential_le t u
    have hpair := wbZeroPairPot_nonneg t u
    rw [amortizedDelmin_node, wbZeroPotential_node]
    rw [amortizedMeld_eq] at h1
    simp only [BinaryTree.numLeaves, Nat.cast_add]
    linarith

/-- **Theorem 1** (`\label{ubs}`, Section 4): There exists a nonnegative potential function `Φ`
with `Φ(empty) = 0` such that for weight-biased leftist heaps, `empty`, `isempty`, `single`, and
`min` have amortized cost `0`, `meld x y` has amortized cost at most `log_φ(|x| + |y|)`, and
`delmin x` has amortized cost at most `log_φ |x|`. -/
theorem theorem_weightBiased_amortized_bounds {α : Type u} [LinearOrder α] :
    ∃ Φ : BinaryTree α → ℝ,
      Φ empty = 0 ∧
      (∀ x, 0 ≤ Φ x) ∧
      amortizedEmpty Φ = 0 ∧
      (∀ x, amortizedIsEmpty Φ x = 0) ∧
      (∀ a, amortizedSingle Φ a = 0) ∧
      (∀ x, amortizedMin Φ x = 0) ∧
      (∀ x y, amortizedMeld Φ .weightBiased x y ≤
        Real.logb Real.goldenRatio ((x.numLeaves : ℝ) + (y.numLeaves : ℝ))) ∧
      (∀ x, amortizedDelmin Φ .weightBiased x ≤
        Real.logb Real.goldenRatio (x.numLeaves : ℝ)) := by
  refine ⟨wbZeroPotential, wbZeroPotential_nil, wbZeroPotential_nonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [amortizedEmpty_eq, wbZeroPotential_nil]
  · intro x; simp
  · intro a; rw [amortizedSingle_eq, wbZeroPotential_single]
  · intro x; simp
  · exact amortizedMeld_wbZeroPotential_le
  · exact amortizedDelmin_wbZeroPotential_le

/-! ## Convex combination trade-off (Section 4) and Sleator–Tarjan remark (Section 7) -/

/-- Convex combination potential `Φ_λ(x) = λ †x + (1 - λ) Φ(x)` from the end of Section 4. -/
noncomputable def convexPotential {α : Type u} (lam : ℝ) (x : BinaryTree α) : ℝ :=
  lam * (rank x : ℝ) + (1 - lam) * wbPotential x

/-- Section 4 convex-combination `meld` bound: for `0 ≤ λ ≤ 1` and weight-biased trees `x, y`,
`A[meld](x, y) ≤ λ log_2 |x ⋈ y| + (1 - λ) log_φ |x ⋈ y|`. -/
theorem amortizedMeld_convexPotential_le {α : Type u} [LinearOrder α] {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {x y : BinaryTree α}
    (hx : IsWeightBiased x) (hy : IsWeightBiased y) :
    amortizedMeld (convexPotential lam) .weightBiased x y ≤
      lam * Real.logb 2 ((meld .weightBiased x y).numLeaves : ℝ) +
      (1 - lam) * Real.logb Real.goldenRatio ((meld .weightBiased x y).numLeaves : ℝ) := by
  have hr := amortizedMeld_rank_le_logb_two_weightBiased hx hy
  have hw := amortizedMeld_wbPotential_le_logb_goldenRatio x y
  have hsplit : amortizedMeld (convexPotential lam) .weightBiased x y =
      lam * amortizedMeld (fun t => (rank t : ℝ)) .weightBiased x y +
      (1 - lam) * amortizedMeld wbPotential .weightBiased x y :=
    amortizedMeld_affine_comb lam (fun t => (rank t : ℝ)) wbPotential .weightBiased x y
  rw [hsplit]
  exact add_le_add (mul_le_mul_of_nonneg_left hr h0)
    (mul_le_mul_of_nonneg_left hw (by linarith))

/-- Section 4 convex-combination `delmin` bound: for `0 ≤ λ ≤ 1` and weight-biased `x`,
`A[delmin](x) ≤ 2 λ log_2 |x| + (1 - λ) log_φ |x|`. -/
theorem amortizedDelmin_convexPotential_le {α : Type u} [LinearOrder α] {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {x : BinaryTree α} (hx : IsWeightBiased x) :
    amortizedDelmin (convexPotential lam) .weightBiased x ≤
      2 * lam * Real.logb 2 (x.numLeaves : ℝ) +
      (1 - lam) * Real.logb Real.goldenRatio (x.numLeaves : ℝ) := by
  have hr := amortizedDelmin_rank_le_two_mul_logb_two_weightBiased hx
  have hw := amortizedDelmin_wbPotential_le_logb_goldenRatio x
  have hsplit : amortizedDelmin (convexPotential lam) .weightBiased x =
      lam * amortizedDelmin (fun t => (rank t : ℝ)) .weightBiased x +
      (1 - lam) * amortizedDelmin wbPotential .weightBiased x :=
    amortizedDelmin_affine_comb lam (fun t => (rank t : ℝ)) wbPotential .weightBiased x
  rw [hsplit]
  have hmul1 : lam * amortizedDelmin (fun t => (rank t : ℝ)) .weightBiased x ≤
      2 * lam * Real.logb 2 (x.numLeaves : ℝ) := by
    have := mul_le_mul_of_nonneg_left hr h0
    linarith
  exact add_le_add hmul1 (mul_le_mul_of_nonneg_left hw (by linarith))

/-- The Sleator–Tarjan [ST86] heavy-node potential (`φ_ST(t, u) = 1` if `|t| < |u|`, else `0`),
mentioned in Section 7. -/
def stPotential {α : Type u} : BinaryTree α → ℕ
  | .nil => 0
  | .node _ t u => stPotential t + (if t.numLeaves < u.numLeaves then 1 else 0) + stPotential u

@[simp] theorem stPotential_nil {α : Type u} : stPotential (.nil : BinaryTree α) = 0 := by
  rw [stPotential]

@[simp] theorem stPotential_node {α : Type u} (a : α) (t u : BinaryTree α) :
    stPotential (.node a t u) =
      stPotential t + (if t.numLeaves < u.numLeaves then 1 else 0) + stPotential u := by
  rw [stPotential]

/-- Section 7 remark: the Sleator–Tarjan potential vanishes identically on every weight-biased
tree. -/
theorem stPotential_eq_zero_of_isWeightBiased {α : Type u} {x : BinaryTree α}
    (hx : IsWeightBiased x) : stPotential x = 0 := by
  induction x with
  | nil => rfl
  | node a t u iht ihu =>
    rcases isWeightBiased_node_iff.mp hx with ⟨hle, ht, hu⟩
    have hnot : ¬ t.numLeaves < u.numLeaves := by
      simp only [BinaryTree.numLeaves_eq_numNodes_succ]; omega
    simp [stPotential, iht ht, ihu hu, hnot]

end Papers.arxiv_2411_11051
