module

/- Source paper attribution (adapted work):
Title: On the unique solvability of the simultaneous Pell equations
  $x^2-a\, y^2 = 1$ and $z^2 - b\, x^2 = 1$.
Authors: Tobias Hilgart, Volker Ziegler
Source: arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1
Copyright: Copyright (c) 2024 the authors
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange
public import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
public import PaperLib.NumberTheory.Zsqrtd.PellUnitHeight

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.NumberTheory.Height.NumberField

/-!
# Auxiliary Results and Solution Predicates for Simultaneous Pell Equations

This module introduces the positive-integer solution predicates for the simultaneous Pell system
$x^2 - a y^2 = 1$, $z^2 - b x^2 = 1$, establishes the Section 1–2 bridges to `Pell.Solution₁` and
`Pell.pellX` / `Pell.pellY`, formalizes the Cipu–Mignotte / Yuan conjecture as a `Prop` predicate,
proves the Baker continued-fraction lower bound (`\label{lem:continuedfraction}`, repaired +
sharpness counterexample) and the Baker–Davenport / Odjoumani–Ziegler reduction lemma, and
provides a genuine counterexample showing that `\label{thm:matveev}` requires `B ≥ 1`.

## Main declarations

- `Papers.arxiv_2406_06191.IsSimultaneousSol`, `Papers.arxiv_2406_06191.AtMostOneSolution`,
  `Papers.arxiv_2406_06191.CipuMignotteYuanConjecture`,
  `Papers.arxiv_2406_06191.SimultaneousPellUniqueConjecture`:
  positive-integer solution predicates, uniqueness, and Cipu–Mignotte / Yuan conjecture.
- `Papers.arxiv_2406_06191.pellOneUnit`,
  `Papers.arxiv_2406_06191.exists_pos_pellOne_power`,
  `Papers.arxiv_2406_06191.two_mul_sqrt_lt_pellOneUnit`:
  power parameterization of positive Pell solutions via `Pell.pellX` / `Pell.pellY` and archimedean
  lower bounds on fundamental units.
- `Papers.arxiv_2406_06191.exists_not_continuedFractionLowerBound_at_eq`,
  `Papers.arxiv_2406_06191.one_div_add_two_mul_lt_abs_sub_mul_of_lt`,
  `Papers.arxiv_2406_06191.one_div_add_two_succ_mul_lt_abs_sub_mul_of_le`:
  Section 2 continued-fraction lower bound with counterexample at
  $q = q_\ell$ and sharp repairs for $1 \le q < q_\ell$ (and for $1 \le q \le q_\ell$ with
  $\ell \ge 1$ using $\max_{1 \le j \le \ell + 1} a_j$).
- `Papers.arxiv_2406_06191.bakerDavenportReduction`,
  `Papers.arxiv_2406_06191.exists_not_matveevLiteralBound`:
  Baker–Davenport / Odjoumani–Ziegler reduction lemma and counterexample
  to `\label{thm:matveev}` without $B \ge 1$.
-/

@[expose] public section

open Real GenContFract IntermediateField
open GenContFract (of)

namespace Papers.arxiv_2406_06191

/-! ### Solution Predicates and Bridges to `Pell.Solution₁` / `Pell.pellX` -/

/-- A triple of positive integers `(x, y, z) : ℕ × ℕ × ℕ` is a positive-integer solution to the
simultaneous Pell equations `x^2 - a * y^2 = 1` and `z^2 - b * x^2 = 1`. -/
def IsSimultaneousSol (a b x y z : ℕ) : Prop :=
  1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ (x : ℤ) ^ 2 - (a : ℤ) * (y : ℤ) ^ 2 = 1 ∧
    (z : ℤ) ^ 2 - (b : ℤ) * (x : ℤ) ^ 2 = 1

/-- Definitional formula for `IsSimultaneousSol`. -/
lemma isSimultaneousSol_def (a b x y z : ℕ) :
    IsSimultaneousSol a b x y z ↔
      1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ (x : ℤ) ^ 2 - (a : ℤ) * (y : ℤ) ^ 2 = 1 ∧
        (z : ℤ) ^ 2 - (b : ℤ) * (x : ℤ) ^ 2 = 1 :=
  Iff.rfl

/-- Unfolding characterization of `IsSimultaneousSol`. -/
@[simp, grind =]
lemma isSimultaneousSol_iff {a b x y z : ℕ} :
    IsSimultaneousSol a b x y z ↔
      1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ (x : ℤ) ^ 2 - (a : ℤ) * (y : ℤ) ^ 2 = 1 ∧
        (z : ℤ) ^ 2 - (b : ℤ) * (x : ℤ) ^ 2 = 1 :=
  Iff.rfl

/-- Decidability of `IsSimultaneousSol`. -/
instance instDecidableIsSimultaneousSol (a b x y z : ℕ) :
    Decidable (IsSimultaneousSol a b x y z) :=
  inferInstanceAs (Decidable (1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
    (x : ℤ) ^ 2 - (a : ℤ) * (y : ℤ) ^ 2 = 1 ∧
      (z : ℤ) ^ 2 - (b : ℤ) * (x : ℤ) ^ 2 = 1))

/-- Paper's concrete example at `a = 2, b = 24`: `(x, y, z) = (99, 70, 485)`. -/
lemma isSimultaneousSol_example_a2 :
    IsSimultaneousSol 2 24 99 70 485 := by decide

/-- Paper's concrete example at `a = 11, b = 24`: `(x, y, z) = (10, 3, 49)`. -/
lemma isSimultaneousSol_example_a11 :
    IsSimultaneousSol 11 24 10 3 49 := by decide

/-- Concrete intended-domain witness with `2 ≤ b < a` (`a = 4899, b = 2, (x, y, z) = (70, 1, 99)`).
-/
lemma exists_isSimultaneousSol_lt :
    ∃ a b x y z : ℕ, 2 ≤ b ∧ b < a ∧ IsSimultaneousSol a b x y z :=
  ⟨4899, 2, 70, 1, 99, by decide, by decide, by decide⟩

/-- The simultaneous Pell system `x^2 - a * y^2 = 1`, `z^2 - b * x^2 = 1` has at most one solution
`(x, y, z)` in positive integers. -/
def AtMostOneSolution (a b : ℕ) : Prop :=
  ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℕ,
    IsSimultaneousSol a b x₁ y₁ z₁ → IsSimultaneousSol a b x₂ y₂ z₂ →
      x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂

/-- Definitional formula for `AtMostOneSolution`. -/
lemma atMostOneSolution_def (a b : ℕ) :
    AtMostOneSolution a b ↔
      ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℕ,
        IsSimultaneousSol a b x₁ y₁ z₁ → IsSimultaneousSol a b x₂ y₂ z₂ →
          x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  Iff.rfl

/-- Unfolding characterization of `AtMostOneSolution`. -/
@[simp, grind =]
lemma atMostOneSolution_iff {a b : ℕ} :
    AtMostOneSolution a b ↔
      ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℕ,
        IsSimultaneousSol a b x₁ y₁ z₁ → IsSimultaneousSol a b x₂ y₂ z₂ →
          x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  Iff.rfl

/-- Bridge: for `a ≥ 1`, two positive solutions to `IsSimultaneousSol` with the
same `x`-coordinate must have the same `y` and `z`. -/
lemma eq_of_x_eq_of_isSimultaneousSol {a b x y₁ z₁ y₂ z₂ : ℕ} (ha : 1 ≤ a)
    (h₁ : IsSimultaneousSol a b x y₁ z₁) (h₂ : IsSimultaneousSol a b x y₂ z₂) :
    y₁ = y₂ ∧ z₁ = z₂ := by
  have hy_sq : (a : ℤ) * (y₁ : ℤ) ^ 2 = (a : ℤ) * (y₂ : ℤ) ^ 2 := by
    linarith [h₁.2.2.2.1, h₂.2.2.2.1]
  have hy_eq_sq : y₁ ^ 2 = y₂ ^ 2 := by
    have ha0 : (a : ℤ) ≠ 0 := by omega
    exact_mod_cast mul_left_cancel₀ ha0 hy_sq
  have hy_eq : y₁ = y₂ := by nlinarith
  have hz_eq_sq : z₁ ^ 2 = z₂ ^ 2 := by
    have hz : (z₁ : ℤ) ^ 2 = (z₂ : ℤ) ^ 2 := by linarith [h₁.2.2.2.2, h₂.2.2.2.2]
    exact_mod_cast hz
  have hz_eq : z₁ = z₂ := by nlinarith
  exact ⟨hy_eq, hz_eq⟩

/-- Nonsquareness of `d ≥ 1` admitting a positive solution `(u, v)` to `u^2 - d * v^2 = 1`. -/
lemma not_isSquare_of_pell_one {d u v : ℕ} (hd : 1 ≤ d) (_hu : 1 ≤ u) (hv : 1 ≤ v)
    (heq : (u : ℤ) ^ 2 - (d : ℤ) * (v : ℤ) ^ 2 = 1) : ¬ IsSquare (d : ℤ) := by
  rintro ⟨k, hk⟩
  have hk_sq : (d : ℤ) = k ^ 2 := by rw [hk, sq]
  have hid : ((u : ℤ) - k * (v : ℤ)) * ((u : ℤ) + k * (v : ℤ)) = 1 := by
    rw [hk_sq] at heq; linarith
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hid with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hkv : k * (v : ℤ) = 0 := by omega
    rcases mul_eq_zero.mp hkv with rfl | hv0
    · have : (d : ℤ) = 0 := by rw [hk_sq]; ring
      omega
    · omega
  · omega

/-- Fundamental unit greater than `1` for the positive Pell equation `u^2 - d * v^2 = 1`:
equals `Pell.fundUnit d` when `Pell.fundSign d = 1` and `(Pell.fundUnit d) ^ 2` when
`Pell.fundSign d = -1`. -/
noncomputable def pellOneUnit (d : ℤ) : ℝ :=
  if Pell.fundSign d = 1 then Pell.fundUnit d else Pell.fundUnit d ^ 2

/-- Definitional formula for `pellOneUnit`. -/
lemma pellOneUnit_def (d : ℤ) :
    pellOneUnit d = if Pell.fundSign d = 1 then Pell.fundUnit d else Pell.fundUnit d ^ 2 :=
  rfl

/-- For nonsquare `d ≥ 2`, `1 < pellOneUnit d`. -/
lemma one_lt_pellOneUnit {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) : 1 < pellOneUnit d := by
  rw [pellOneUnit_def]
  split_ifs with hs
  · exact Pell.one_lt_fundUnit hd hsq
  · exact one_lt_pow₀ (Pell.one_lt_fundUnit hd hsq) (by decide)

/-- Positivity of `pellOneUnit d` for nonsquare `d ≥ 2`. -/
lemma pellOneUnit_pos {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) : 0 < pellOneUnit d :=
  zero_lt_one.trans (one_lt_pellOneUnit hd hsq)

/-- Every positive integer solution `(u, v)` (`1 ≤ u, 1 ≤ v`) to `u^2 - d * v^2 = 1` (`d ≥ 2`)
satisfies `u + v √d = (pellOneUnit d) ^ m` and
`2 * u = (pellOneUnit d) ^ m + (pellOneUnit d) ^ (-m)` for some positive integer `m ≥ 1`. -/
lemma exists_pos_pellOne_power {d u v : ℤ} (hd : 2 ≤ d) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hsol : u ^ 2 - d * v ^ 2 = 1) :
    ∃ m : ℕ, 1 ≤ m ∧
      (u : ℝ) + (v : ℝ) * Real.sqrt d = (pellOneUnit d) ^ m ∧
      (u : ℝ) = ((pellOneUnit d) ^ m + (pellOneUnit d) ^ (-(m : ℤ))) / 2 := by
  have hsq : ¬ IsSquare d :=
    Pell.not_isSquare_of_pos_isSignedPellSolution hd hv (Or.inl hsol)
  obtain ⟨k, hk, rfl, rfl⟩ := (Pell.isSignedPellSolution_pos_iff_exists_pell hd hsq).mp
    ⟨hu, hv, Or.inl hsol⟩
  have hnorm : Pell.fundSign d ^ k = 1 := by
    rw [← Pell.pellX_sq_sub_mul_pellY_sq, hsol]
  have hadd : (Pell.pellX d k : ℝ) + (Pell.pellY d k : ℝ) * Real.sqrt d =
      Pell.fundUnit d ^ k :=
    Pell.pellX_add_pellY_mul_sqrt (by omega : 0 ≤ d) k
  have hconj : Pell.fundConj d ^ k = (Pell.fundUnit d) ^ (-(k : ℤ)) := by
    rw [Pell.fundConj_eq_fundSign_mul_inv hd hsq, mul_pow, inv_pow,
      show (Pell.fundUnit d ^ k)⁻¹ = (Pell.fundUnit d) ^ (-(k : ℤ)) by
        rw [zpow_neg, zpow_natCast]]
    have hnormR : (Pell.fundSign d : ℝ) ^ k = 1 := by exact_mod_cast hnorm
    rw [hnormR, one_mul]
  have hbinet : (Pell.pellX d k : ℝ) =
      (Pell.fundUnit d ^ k + Pell.fundUnit d ^ (-(k : ℤ))) / 2 := by
    rw [Pell.pellX_eq_half_add_pow (by omega : 0 ≤ d) k, hconj]
  rw [pellOneUnit_def]
  split_ifs with hs
  · exact ⟨k, hk, hadd, hbinet⟩
  · have hsign_neg : Pell.fundSign d = -1 :=
      (Pell.fundSign_eq_one_or_neg_one hd hsq).resolve_left hs
    have heven : Even k := by
      rw [hsign_neg] at hnorm
      exact (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)).mp hnorm
    obtain ⟨m, rfl⟩ := heven
    have hm1 : 1 ≤ m := by omega
    refine ⟨m, hm1, ?_, ?_⟩
    · rw [hadd, show m + m = 2 * m by omega, pow_mul]
    · rw [hbinet, show m + m = 2 * m by omega, pow_mul,
        show (-((2 * m : ℕ) : ℤ) : ℤ) = (2 : ℤ) * (-(m : ℤ)) by push_cast; ring,
        zpow_mul, show (Pell.fundUnit d : ℝ) ^ (2 : ℤ) = Pell.fundUnit d ^ 2 by norm_cast]

/-- Real fundamental unit lower bound `2 * √d < pellOneUnit d` for nonsquare `d ≥ 2`
(corresponding to Eq. `eq:fu_obviousbounds` in the paper). -/
lemma two_mul_sqrt_lt_pellOneUnit {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    2 * Real.sqrt d < pellOneUnit d := by
  have hd0 : (0 : ℝ) ≤ d := by exact_mod_cast (by omega : 0 ≤ d)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  rw [pellOneUnit_def]
  split_ifs with hs
  · have hsol : Pell.fundX d ^ 2 - d * Pell.fundY d ^ 2 = 1 := by
      rw [← Pell.fundSign_def, hs]
    have hx_nonneg : (0 : ℝ) ≤ Pell.fundX d := by
      have : (1 : ℤ) ≤ Pell.fundX d := Pell.one_le_fundX d
      exact_mod_cast (by omega : 0 ≤ Pell.fundX d)
    have hy_ge : (1 : ℝ) ≤ Pell.fundY d := by exact_mod_cast Pell.one_le_fundY hd hsq
    have hx_gt : (Pell.fundY d : ℝ) * Real.sqrt d < (Pell.fundX d : ℝ) := by
      have hsq_R : (Pell.fundX d : ℝ) ^ 2 = ((Pell.fundY d : ℝ) * Real.sqrt d) ^ 2 + 1 := by
        have h := congrArg (Int.cast (R := ℝ)) hsol
        push_cast at h
        nlinarith [Real.sq_sqrt hd0]
      nlinarith
    rw [Pell.fundUnit_def]
    nlinarith
  · have hsign_neg : Pell.fundSign d = -1 :=
      (Pell.fundSign_eq_one_or_neg_one hd hsq).resolve_left hs
    have hsol2 : Pell.pellX d 2 ^ 2 - d * Pell.pellY d 2 ^ 2 = 1 := by
      rw [Pell.pellX_sq_sub_mul_pellY_sq, hsign_neg]
      norm_num
    have hadd2 : Pell.fundUnit d ^ 2 =
        (Pell.pellX d 2 : ℝ) + (Pell.pellY d 2 : ℝ) * Real.sqrt d :=
      (Pell.pellX_add_pellY_mul_sqrt (by omega : 0 ≤ d) 2).symm
    have hx2_nonneg : (0 : ℝ) ≤ Pell.pellX d 2 := by
      have : (1 : ℤ) ≤ Pell.pellX d 2 := Pell.one_le_pellX (by omega) 2
      exact_mod_cast (by omega : 0 ≤ Pell.pellX d 2)
    have hy2_ge : (1 : ℝ) ≤ Pell.pellY d 2 :=
      by exact_mod_cast Pell.one_le_pellY hd hsq (by decide : 1 ≤ 2)
    have hx2_gt : (Pell.pellY d 2 : ℝ) * Real.sqrt d < (Pell.pellX d 2 : ℝ) := by
      have hsq_R : (Pell.pellX d 2 : ℝ) ^ 2 = ((Pell.pellY d 2 : ℝ) * Real.sqrt d) ^ 2 + 1 := by
        have h := congrArg (Int.cast (R := ℝ)) hsol2
        push_cast at h
        nlinarith [Real.sq_sqrt hd0]
      nlinarith
    rw [hadd2]
    nlinarith

/-- `pellOneUnit d` is integral over `ℤ` for all `d ≥ 0`. -/
lemma isIntegral_int_pellOneUnit {d : ℤ} (hd : 0 ≤ d) : IsIntegral ℤ (pellOneUnit d) := by
  rw [pellOneUnit_def]
  split_ifs
  · exact Pell.isIntegral_int_fundUnit hd
  · exact (Pell.isIntegral_int_fundUnit hd).pow 2

/-- Integer algebraic-number properties for `pellOneUnit d`: irrationality, quadratic degree `2`
over `ℚ`, integrality as a unit in `integralClosure ℤ ℝ`, and absolute logarithmic Weil height
`Real.log (pellOneUnit d) / 2` whenever `d ≥ 2` is nonsquare. -/
lemma pellOneUnit_quadratic_props {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    Irrational (pellOneUnit d) ∧
      Module.finrank ℚ ℚ⟮pellOneUnit d⟯ = 2 ∧
      IsUnit (⟨pellOneUnit d, isIntegral_int_pellOneUnit (by omega)⟩ : integralClosure ℤ ℝ) ∧
      NumberField.absLogHeight₁ (pellOneUnit d) = Real.log (pellOneUnit d) / 2 := by
  have hlt1 : 1 < pellOneUnit d := one_lt_pellOneUnit hd hsq
  by_cases hs : Pell.fundSign d = 1
  · have heq : pellOneUnit d = Pell.fundUnit d := by simp [pellOneUnit_def, hs]
    refine ⟨heq ▸ Pell.irrational_fundUnit hd hsq, heq ▸ Pell.finrank_adjoin_fundUnit hd hsq, ?_,
      heq ▸ Pell.absLogHeight₁_fundUnit hd hsq⟩
    have hunit := Pell.isUnit_integralClosure_fundUnit hd hsq
    have hsub : (⟨pellOneUnit d, isIntegral_int_pellOneUnit (by omega)⟩ : integralClosure ℤ ℝ) =
        ⟨Pell.fundUnit d, Pell.isIntegral_int_fundUnit (by omega)⟩ := Subtype.ext heq
    rw [hsub]
    exact hunit
  · have heq : pellOneUnit d = Pell.fundUnit d ^ 2 := by simp [pellOneUnit_def, hs]
    have hsign_neg : Pell.fundSign d = -1 :=
      (Pell.fundSign_eq_one_or_neg_one hd hsq).resolve_left hs
    have hadd2 : Pell.fundUnit d ^ 2 =
        (Pell.pellX d 2 : ℝ) + (Pell.pellY d 2 : ℝ) * Real.sqrt d :=
      (Pell.pellX_add_pellY_mul_sqrt (by omega : 0 ≤ d) 2).symm
    have hsub2 : (Pell.fundUnit d ^ 2)⁻¹ =
        (Pell.pellX d 2 : ℝ) - (Pell.pellY d 2 : ℝ) * Real.sqrt d := by
      have hconj2 : Pell.fundConj d ^ 2 = (Pell.fundUnit d ^ 2)⁻¹ := by
        rw [Pell.fundConj_eq_fundSign_mul_inv hd hsq, mul_pow]
        have : (Pell.fundSign d : ℝ) ^ 2 = 1 := by rw [hsign_neg]; norm_num
        rw [this, one_mul, inv_pow]
      rw [← hconj2]
      exact (Pell.pellX_sub_pellY_mul_sqrt (by omega : 0 ≤ d) 2).symm
    have hpoly : (Pell.fundUnit d ^ 2) ^ 2 -
        ((2 * Pell.pellX d 2 : ℤ) : ℝ) * (Pell.fundUnit d ^ 2) + ((1 : ℤ) : ℝ) = 0 := by
      have hp : Pell.fundUnit d ^ 2 * (Pell.fundUnit d ^ 2)⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero 2 (Pell.fundUnit_ne_zero hd hsq))
      have hsum : Pell.fundUnit d ^ 2 + (Pell.fundUnit d ^ 2)⁻¹ = 2 * (Pell.pellX d 2 : ℝ) := by
        rw [hsub2, hadd2]; ring
      push_cast
      linear_combination (Pell.fundUnit d ^ 2) * hsum - hp
    have hirr2 : Irrational (Pell.fundUnit d ^ 2) := by
      have hirr_d : Irrational (Real.sqrt d) :=
        (irrational_sqrt_intCast_iff_of_nonneg (by omega)).mpr hsq
      have hy_ge : 1 ≤ Pell.pellY d 2 := Pell.one_le_pellY hd hsq (by decide : 1 ≤ 2)
      have hy_ne : (Pell.pellY d 2 : ℚ) ≠ 0 := by exact_mod_cast (by omega : Pell.pellY d 2 ≠ 0)
      rw [hadd2]
      exact (hirr_d.ratCast_mul hy_ne).ratCast_add (Pell.pellX d 2 : ℚ)
    have hgt1 : 1 < Pell.fundUnit d ^ 2 := heq ▸ hlt1
    have hunit2 : IsUnit (⟨Pell.fundUnit d ^ 2,
        (Pell.isIntegral_int_fundUnit (by omega)).pow 2⟩ : integralClosure ℤ ℝ) :=
      Pell.isUnit_integralClosure_of_quadratic_unit (Or.inl rfl) hpoly
    have hsub : (⟨pellOneUnit d, isIntegral_int_pellOneUnit (by omega)⟩ : integralClosure ℤ ℝ) =
        ⟨Pell.fundUnit d ^ 2, (Pell.isIntegral_int_fundUnit (by omega)).pow 2⟩ :=
      Subtype.ext heq
    refine ⟨heq ▸ hirr2, heq ▸ Pell.finrank_adjoin_of_quadratic_unit hpoly hirr2, hsub ▸ hunit2, ?_⟩
    rw [heq]
    exact Pell.absLogHeight₁_of_quadratic_unit hgt1 (Or.inl rfl) hpoly hirr2

/-! ### Cipu–Mignotte / Yuan Conjecture (Section 1) -/

/-- The auxiliary sequence
`n(l, m) = ((m + √(m^2 - 1))^{2 l} - (m - √(m^2 - 1))^{2 l}) / (4 √(m^2 - 1))`
appearing in the Cipu–Mignotte–Yuan conjecture. -/
noncomputable def cmyParamN (l m : ℕ) : ℝ :=
  ((m + Real.sqrt ((m : ℝ) ^ 2 - 1)) ^ (2 * l) -
    (m - Real.sqrt ((m : ℝ) ^ 2 - 1)) ^ (2 * l)) /
      (4 * Real.sqrt ((m : ℝ) ^ 2 - 1))

/-- The auxiliary condition
`4 b(l, a) - 1 = ((√a + √(a - 1))^l - (√a - √(a - 1))^l) / (2 √(a - 1))`
in the Cipu–Mignotte–Yuan conjecture. -/
noncomputable def cmyParamFourBSubOne (l a : ℕ) : ℝ :=
  ((Real.sqrt a + Real.sqrt ((a : ℝ) - 1)) ^ l -
    (Real.sqrt a - Real.sqrt ((a : ℝ) - 1)) ^ l) /
      (2 * Real.sqrt ((a : ℝ) - 1))

/-- **Cipu–Mignotte / Yuan Conjecture** on simultaneous Pell equations
`a x^2 - b y^2 = 1`, `c y^2 - d z^2 = 1`: if the system has at least two solutions in positive
integers, then `(a, b, c, d)` (up to equivalence of the equations) is of the form
`(1, m^2 - 1, 1, n(l, m)^2 - 1)` or `(a, a - 1, b(l, a), b(l, a) - 1)` with `l ≡ 3 (mod 4)`
as formulated in Section 1 of the paper. -/
def CipuMignotteYuanConjecture : Prop :=
  ∀ a b c d : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d →
    (∃ x₁ y₁ z₁ x₂ y₂ z₂ : ℕ,
      1 ≤ x₁ ∧ 1 ≤ y₁ ∧ 1 ≤ z₁ ∧
      1 ≤ x₂ ∧ 1 ≤ y₂ ∧ 1 ≤ z₂ ∧
      (x₁, y₁, z₁) ≠ (x₂, y₂, z₂) ∧
      (a : ℤ) * x₁ ^ 2 - b * y₁ ^ 2 = 1 ∧ (c : ℤ) * y₁ ^ 2 - d * z₁ ^ 2 = 1 ∧
      (a : ℤ) * x₂ ^ 2 - b * y₂ ^ 2 = 1 ∧ (c : ℤ) * y₂ ^ 2 - d * z₂ ^ 2 = 1) →
    (∃ l m : ℕ, 1 ≤ l ∧ 2 ≤ m ∧ a = 1 ∧ b = m ^ 2 - 1 ∧
        ((d + 1 : ℤ) : ℝ) = (cmyParamN l m) ^ 2 ∧ c = 1) ∨
      (∃ l : ℕ, l % 4 = 3 ∧ 2 ≤ a ∧ b = a - 1 ∧ d + 1 = c ∧
        (4 * (c : ℝ) - 1) = cmyParamFourBSubOne l a)

/-- Specialization of the Cipu–Mignotte / Yuan conjecture to the system `x^2 - a y^2 = 1`,
`z^2 - b x^2 = 1` for `2 ≤ b < a` and `b ≠ m^2 - 1`. -/
def SimultaneousPellUniqueConjecture : Prop :=
  ∀ a b : ℕ, 2 ≤ b → b < a → ¬ (∃ m : ℕ, b = m ^ 2 - 1) → AtMostOneSolution a b

/-! ### Section 2: Continued Fraction Lower Bound -/

/-- **Counterexample to literal `\label{lem:continuedfraction}` at `q = q_ℓ`**:
Take `μ = (100 + √2⁻¹) / (101 + √2⁻¹) ∈ (99/100, 1)`, so `⌊μ⌋ = 0`, `μ⁻¹ = 1 + 1/(100 + √2⁻¹)`,
so `a₁ = 1`, `q₁ = 1`, and `A = max_{j=1..1} a_j = 1`. For `ℓ = 1`, `p = 1`, `q = 1 ≤ q₁ = 1`,
`|1 - 1 * μ| = 1 / (101 + √2⁻¹) < 1 / 101 < 1 / 3 = 1 / ((2 + A) q₁)`. -/
theorem exists_not_continuedFractionLowerBound_at_eq :
    ∃ (μ : ℝ) (ℓ : ℕ) (p : ℤ) (q : ℕ),
      Irrational μ ∧ 1 ≤ ℓ ∧ 1 ≤ q ∧ q ≤ (μ.convergent ℓ).den ∧
        ¬ (1 / ((2 + ((Finset.Ico 0 ℓ).sup fun j ↦ μ.partialQuotient j : ℕ) : ℝ) *
            ((μ.convergent ℓ).den : ℝ)) <
          |(p : ℝ) - (q : ℝ) * μ|) := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hr_lt1 : r < 1 := inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; norm_num)
  have hirr_r : Irrational r := irrational_sqrt_two.inv
  let μ : ℝ := (100 + r) / (101 + r)
  have h101_pos : 0 < 101 + r := by linarith
  have hμ_irr : Irrational μ := by
    have hrew : μ = 1 - 1 / (101 + r) := by
      dsimp [μ]; field_simp [h101_pos.ne']; ring
    rw [hrew]
    have hirr1 : Irrational (101 + r) := by
      simpa [add_comm] using hirr_r.add_natCast 101
    have hirr2 : Irrational (1 / (101 + r)) := by simpa using hirr1.inv
    have : 1 - 1 / (101 + r) = -((1 / (101 + r)) + ((-1 : ℤ) : ℝ)) := by ring
    rw [this]
    exact (hirr2.add_intCast (-1)).neg
  have hμ_pos : 0 < μ := div_pos (by linarith) h101_pos
  have hμ_lt1 : μ < 1 := (div_lt_one h101_pos).mpr (by linarith)
  have hfl0 : ⌊μ⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hfr0 : Int.fract μ = μ := by rw [Int.fract, hfl0]; simp
  have hinv_μ : μ⁻¹ = 1 + 1 / (100 + r) := by
    have h100_pos : 0 < 100 + r := by linarith
    dsimp [μ]; rw [inv_div]; field_simp [h100_pos.ne', h101_pos.ne']; ring
  have hfl1 : ⌊μ⁻¹⌋ = 1 := by
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · have : 0 < 1 / (100 + r) := div_pos one_pos (by linarith)
      norm_num; linarith [hinv_μ]
    · have : 1 / (100 + r) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      norm_num; linarith [hinv_μ]
  have hfr_ne : Int.fract μ ≠ 0 := by rw [hfr0]; exact hμ_pos.ne'
  have hs_head := of_s_head hfr_ne
  have hpq0 : μ.partialQuotient 0 = 1 := by
    have hhead : (of μ).partDens.get? 0 = some ((⌊μ⁻¹⌋ : ℤ) : ℝ) := by
      rw [partDen_eq_s_b hs_head, hfr0]
    rw [Real.partialQuotient_def, hhead, hfl1]
    simp
  have hden1 : (μ.convergent 1).den = 1 := by
    have h1 : ((μ.convergent 1).den : ℝ) = (⌊μ⁻¹⌋ : ℝ) := by
      rw [Real.den_convergent, first_den_eq hs_head, hfr0]
    rw [hfl1] at h1
    exact_mod_cast h1
  refine ⟨μ, 1, 1, 1, hμ_irr, le_rfl, le_rfl, by rw [hden1], ?_⟩
  have hsup : (Finset.Ico 0 1).sup (fun j ↦ μ.partialQuotient j) = 1 := by
    rw [show Finset.Ico 0 1 = {0} by decide, Finset.sup_singleton, hpq0]
  rw [hsup, hden1]
  have herr : |((1 : ℤ) : ℝ) - ((1 : ℕ) : ℝ) * μ| = 1 / (101 + r) := by
    have hsub : ((1 : ℤ) : ℝ) - ((1 : ℕ) : ℝ) * μ = 1 / (101 + r) := by
      dsimp [μ]; field_simp [h101_pos.ne']; ring
    rw [hsub, abs_of_pos (div_pos one_pos h101_pos)]
  rw [herr, not_lt]
  norm_num
  have h101_ge3 : (3 : ℝ) ≤ 101 + r := by linarith
  exact (inv_anti₀ (by norm_num) h101_ge3).trans (by norm_num)

/-- **Sharp continued-fraction lower bound (first repair, `1 ≤ q < q_ℓ`)**:
for any irrational `μ`, `ℓ ≥ 1`, integer `p : ℤ`, and `1 ≤ q < (μ.convergent ℓ).den`,
`1 / ((2 + A) * q_ℓ) < |p - q * μ|` where `A = max_{j=1..ℓ} a_j`. -/
theorem one_div_add_two_mul_lt_abs_sub_mul_of_lt {μ : ℝ} (hμ : Irrational μ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {p : ℤ} {q : ℕ} (hq1 : 1 ≤ q) (hq_lt : q < (μ.convergent ℓ).den) :
    1 / ((2 + ((Finset.Ico 0 ℓ).sup fun j ↦ μ.partialQuotient j : ℕ) : ℝ) *
      ((μ.convergent ℓ).den : ℝ)) < |(p : ℝ) - (q : ℝ) * μ| := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : ℓ ≠ 0)
  have hlag := Real.abs_den_convergent_mul_sub_num_lt_of_lt (k := k + 1)
    (hμ.not_of_terminatedAt (k + 1)) hq1 hq_lt p
  have hlow := Real.one_div_lt_abs_sub_convergent hμ k
  have hq0_pos : (0 : ℝ) < (μ.convergent k).den := by exact_mod_cast (μ.convergent k).pos
  have hqℓ_pos : (0 : ℝ) < (μ.convergent (k + 1)).den := by
    exact_mod_cast (μ.convergent (k + 1)).pos
  have hmul_low :
      1 / (((μ.convergent k).den : ℝ) + ((μ.convergent (k + 1)).den : ℝ)) <
        |((μ.convergent k).den : ℝ) * μ - ((μ.convergent k).num : ℝ)| := by
    have hmul_eq :
        ((μ.convergent k).den : ℝ) * |μ - (μ.convergent k : ℝ)| =
          |((μ.convergent k).den : ℝ) * μ - ((μ.convergent k).num : ℝ)| := by
      rw [← abs_of_pos hq0_pos, ← abs_mul, Rat.cast_def, mul_sub,
        mul_div_cancel₀ _ hq0_pos.ne', abs_of_pos hq0_pos]
    have hlt := mul_lt_mul_of_pos_left hlow hq0_pos
    have hdiv : ((μ.convergent k).den : ℝ) *
        (1 / (((μ.convergent k).den : ℝ) *
          (((μ.convergent k).den : ℝ) + ((μ.convergent (k + 1)).den : ℝ)))) =
        1 / (((μ.convergent k).den : ℝ) + ((μ.convergent (k + 1)).den : ℝ)) := by
      field_simp [hq0_pos.ne']
    rw [hmul_eq] at hlt
    rw [← hdiv]
    exact hlt
  have hden_le : ((μ.convergent k).den : ℝ) ≤ (μ.convergent (k + 1)).den := by
    exact_mod_cast Real.monotone_den_convergent μ k.le_succ
  have hA_nonneg : (0 : ℝ) ≤ ((Finset.Ico 0 (k + 1)).sup fun j ↦ μ.partialQuotient j : ℕ) :=
    Nat.cast_nonneg _
  have h2_le : ((μ.convergent k).den : ℝ) + ((μ.convergent (k + 1)).den : ℝ) ≤
      (2 + ((Finset.Ico 0 (k + 1)).sup fun j ↦ μ.partialQuotient j : ℕ) : ℝ) *
        ((μ.convergent (k + 1)).den : ℝ) := by
    nlinarith
  have hfrac_le :
      1 / ((2 + ((Finset.Ico 0 (k + 1)).sup fun j ↦ μ.partialQuotient j : ℕ) : ℝ) *
        ((μ.convergent (k + 1)).den : ℝ)) ≤
      1 / (((μ.convergent k).den : ℝ) + ((μ.convergent (k + 1)).den : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) h2_le
  have hlag_k : |((μ.convergent k).den : ℝ) * μ - ((μ.convergent k).num : ℝ)| ≤
      |(q : ℝ) * μ - (p : ℝ)| := by
    have hnot : ¬(of μ).TerminatedAt k := hμ.not_of_terminatedAt k
    by_cases hpq : (p, q) = ((μ.convergent k).num, (μ.convergent k).den)
    · injection hpq with hp_eq hq_eq
      rw [hp_eq, hq_eq]
    · exact Real.abs_den_convergent_mul_sub_num_le hnot hq1 hq_lt hpq
  rw [abs_sub_comm (p : ℝ)]
  exact hfrac_le.trans_lt (hmul_low.trans_le hlag_k)

/-- **Sharp continued-fraction lower bound (second repair, `1 ≤ ℓ`, `1 ≤ q ≤ q_ℓ` using
`a_{ℓ+1}`)**: when `ℓ ≥ 1` and `A' = max_{j=1..ℓ+1} a_j` (so `a_{ℓ+1} ≤ A'`), every rational
`p / q` with `1 ≤ q ≤ q_ℓ` satisfies `1 / ((2 + A') q_ℓ) < |p - q μ|`. -/
theorem one_div_add_two_succ_mul_lt_abs_sub_mul_of_le {μ : ℝ} (hμ : Irrational μ) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) {p : ℤ} {q : ℕ} (hq1 : 1 ≤ q) (hq_le : q ≤ (μ.convergent ℓ).den) :
    1 / ((2 + ((Finset.Ico 0 (ℓ + 1)).sup fun j ↦ μ.partialQuotient j : ℕ) : ℝ) *
      ((μ.convergent ℓ).den : ℝ)) < |(p : ℝ) - (q : ℝ) * μ| := by
  have hqℓ_pos : (0 : ℝ) < (μ.convergent ℓ).den := by exact_mod_cast (μ.convergent ℓ).pos
  have haℓ : μ.partialQuotient ℓ ≤ (Finset.Ico 0 (ℓ + 1)).sup fun j ↦ μ.partialQuotient j :=
    Finset.le_sup (Finset.mem_Ico.mpr ⟨Nat.zero_le ℓ, Nat.lt_succ_self ℓ⟩)
  have hA'_ge1 : 1 ≤ (Finset.Ico 0 (ℓ + 1)).sup fun j ↦ μ.partialQuotient j :=
    (hμ.one_le_partialQuotient ℓ).trans haℓ
  have hconv_err :
      1 / ((2 + ((Finset.Ico 0 (ℓ + 1)).sup fun j ↦ μ.partialQuotient j : ℕ) : ℝ) *
        ((μ.convergent ℓ).den : ℝ)) <
      |((μ.convergent ℓ).den : ℝ) * μ - ((μ.convergent ℓ).num : ℝ)| := by
    have hconv := hμ.one_div_partialQuotient_add_two_mul_sq_lt_abs_sub_convergent ℓ
    have hmul_lt := mul_lt_mul_of_pos_left hconv hqℓ_pos
    have hdiv : ((μ.convergent ℓ).den : ℝ) *
        (1 / (((μ.partialQuotient ℓ : ℝ) + 2) * ((μ.convergent ℓ).den : ℝ) ^ 2)) =
        1 / ((2 + (μ.partialQuotient ℓ : ℝ)) * ((μ.convergent ℓ).den : ℝ)) := by
      field_simp [hqℓ_pos.ne']; ring
    have hmul_eq : ((μ.convergent ℓ).den : ℝ) * |μ - (μ.convergent ℓ : ℝ)| =
        |((μ.convergent ℓ).den : ℝ) * μ - ((μ.convergent ℓ).num : ℝ)| := by
      rw [← abs_of_pos hqℓ_pos, ← abs_mul, Rat.cast_def, mul_sub,
        mul_div_cancel₀ _ hqℓ_pos.ne', abs_of_pos hqℓ_pos]
    rw [hdiv, hmul_eq] at hmul_lt
    have ha_le_R : (μ.partialQuotient ℓ : ℝ) ≤
        ((Finset.Ico 0 (ℓ + 1)).sup fun j ↦ μ.partialQuotient j : ℕ) := by
      exact_mod_cast haℓ
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hmul_lt
    nlinarith
  by_cases hpq : (p, q) = ((μ.convergent ℓ).num, (μ.convergent ℓ).den)
  · injection hpq with hp_eq hq_eq
    rw [hp_eq, hq_eq, abs_sub_comm]
    exact hconv_err
  · by_cases hq_eq : q = (μ.convergent ℓ).den
    · subst hq_eq
      have hp_ne : p ≠ (μ.convergent ℓ).num := fun h ↦ hpq (Prod.ext h rfl)
      rcases le_or_gt 2 (μ.convergent ℓ).den with h2 | h1
      · have hlag := Real.abs_den_convergent_mul_sub_num_lt_of_ne
          (hμ.not_of_terminatedAt ℓ) (Or.inl h2) hp_ne
        rw [abs_sub_comm (p : ℝ)]
        exact hconv_err.trans hlag
      · -- Case `q_ℓ = 1`: forced to be `ℓ = 1` and `a_1 = 1`, so `p_1 / q_1 = (⌊μ⌋ + 1) / 1` and
        -- `Int.fract μ > 1 / 2`, hence every `p ≠ p_1` has `|p - μ| ≥ 1 / 2 > 1 / (2 + A')`.
        have hq1_eq : (μ.convergent ℓ).den = 1 := by have := (μ.convergent ℓ).pos; omega
        have hℓ1 : ℓ = 1 := by
          by_contra hℓ_ne
          have hfib : Nat.fib (ℓ + 1) ≤ (μ.convergent ℓ).den :=
            Real.fib_succ_le_den_convergent hμ ℓ
          have hfib3 : 2 ≤ Nat.fib (ℓ + 1) :=
            (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega))
          omega
        subst hℓ1
        have hfr_pos : 0 < Int.fract μ :=
          (Int.fract_nonneg μ).lt_of_ne' (by intro h0; exact hμ.ne_int ⌊μ⌋ (sub_eq_zero.mp h0))
        have hfr_lt1 : Int.fract μ < 1 := Int.fract_lt_one μ
        have hs_head := of_s_head hfr_pos.ne'
        have hden1_eq : ((μ.convergent 1).den : ℝ) = (⌊(Int.fract μ)⁻¹⌋ : ℝ) := by
          rw [Real.den_convergent, first_den_eq hs_head]
        have hfl1 : ⌊(Int.fract μ)⁻¹⌋ = 1 := by
          rw [hq1_eq, Nat.cast_one] at hden1_eq; exact_mod_cast hden1_eq.symm
        have hnum1 : (μ.convergent 1).num = ⌊μ⌋ + 1 := by
          have h := Real.num_convergent μ 1
          rw [first_num_eq hs_head, of_h_eq_floor, hfl1] at h
          push_cast at h
          have h' : ((μ.convergent 1).num : ℝ) = ((⌊μ⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast h'
        have hinv_lt2 : (Int.fract μ)⁻¹ < 2 := by
          have := (Int.floor_eq_iff.mp hfl1).2; norm_num at this; exact this
        have hhalf_lt : 1 / 2 < Int.fract μ := by
          have := (inv_lt_comm₀ hfr_pos zero_lt_two).mp hinv_lt2; norm_num at this ⊢; exact this
        have hbest : 1 / 2 < |(p : ℝ) - μ| := by
          rw [hnum1] at hp_ne
          have hfl_lt : (p : ℤ) ≤ ⌊μ⌋ ∨ ⌊μ⌋ + 2 ≤ p := by omega
          rcases hfl_lt with hp_le | hp_ge
          · have h1 : (p : ℝ) ≤ ⌊μ⌋ := by exact_mod_cast hp_le
            have h2 : μ - ⌊μ⌋ = Int.fract μ := rfl
            rw [abs_of_nonpos (by linarith [Int.floor_le μ])]
            linarith
          · have h1 : (⌊μ⌋ : ℝ) + 2 ≤ p := by exact_mod_cast hp_ge
            have h2 : μ < ⌊μ⌋ + 1 := Int.lt_floor_add_one μ
            rw [abs_of_nonneg (by linarith)]
            linarith
        have hA'R : (1 : ℝ) ≤ ((Finset.Ico 0 2).sup fun j ↦ μ.partialQuotient j : ℕ) :=
          by exact_mod_cast hA'_ge1
        have hfrac_le : 1 / ((2 + ((Finset.Ico 0 2).sup fun j ↦ μ.partialQuotient j : ℕ) : ℝ) *
            ((1 : ℕ) : ℝ)) ≤ 1 / 2 := by
          rw [Nat.cast_one, mul_one]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith)
        rw [hq1_eq]
        simpa using hfrac_le.trans_lt hbest
    · have hq_lt : q < (μ.convergent ℓ).den := lt_of_le_of_ne hq_le hq_eq
      have hqt : q < (μ.convergent (ℓ + 1)).den :=
        hq_lt.trans_le (Real.monotone_den_convergent μ ℓ.le_succ)
      have hlag := Real.abs_den_convergent_mul_sub_num_le
        (hμ.not_of_terminatedAt ℓ) hq1 hqt hpq
      rw [abs_sub_comm (p : ℝ)]
      exact hconv_err.trans_le hlag

/-! ### Section 2: Baker–Davenport Reduction Lemma -/

/-- **Baker–Davenport / Odjoumani–Ziegler reduction lemma** (`\label{thm:reduction}` in
`main.tex`):
If `n : ℕ` and `x : ℤ` satisfy `|n μ + τ - x| < c₁ exp(-c₂ n)` with `c₁, c₂ > 0`, `n < N`,
`κ > 1`, and a convergent denominator `q` (in fact any integer `q ≥ 1`) satisfies
`distInt (q μ) < 1 / (2 κ N)` and `1 / κ < distInt (q τ)`, then `n ≤ log (2 κ q c₁) / c₂`. -/
theorem bakerDavenportReduction {μ τ c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {n N q : ℕ} {x : ℤ} {κ : ℝ} (hq : 1 ≤ q) (hn : (n : ℝ) < (N : ℝ)) (hκ : 1 < κ)
    (hdistμ : distInt ((q : ℝ) * μ) < 1 / (2 * κ * (N : ℝ)))
    (hdistτ : 1 / κ < distInt ((q : ℝ) * τ))
    (hineq : |(n : ℝ) * μ + τ - (x : ℝ)| < c₁ * Real.exp (-c₂ * (n : ℝ))) :
    (n : ℝ) ≤ Real.log (2 * κ * (q : ℝ) * c₁) / c₂ := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  have hN_pos : (0 : ℝ) < N := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨mμ, hmμ⟩ := Real.exists_int_distInt_eq ((q : ℝ) * μ)
  have htri : distInt ((q : ℝ) * τ) ≤
      |(n : ℝ) * ((q : ℝ) * μ - (mμ : ℝ))| + |(q : ℝ) * ((n : ℝ) * μ + τ - (x : ℝ))| := by
    have hdist_le := Real.distInt_le_abs_sub_int ((q : ℝ) * τ) ((q : ℤ) * x - (n : ℤ) * mμ)
    have hid : (q : ℝ) * τ - (((q : ℤ) * x - (n : ℤ) * mμ : ℤ) : ℝ) =
        (q : ℝ) * ((n : ℝ) * μ + τ - (x : ℝ)) - (n : ℝ) * ((q : ℝ) * μ - (mμ : ℝ)) := by
      push_cast; ring
    rw [hid] at hdist_le
    calc distInt ((q : ℝ) * τ)
        ≤ |(q : ℝ) * ((n : ℝ) * μ + τ - (x : ℝ)) - (n : ℝ) * ((q : ℝ) * μ - (mμ : ℝ))| :=
          hdist_le
      _ ≤ |(q : ℝ) * ((n : ℝ) * μ + τ - (x : ℝ))| + |(n : ℝ) * ((q : ℝ) * μ - (mμ : ℝ))| :=
          abs_sub _ _
      _ = |(n : ℝ) * ((q : ℝ) * μ - (mμ : ℝ))| + |(q : ℝ) * ((n : ℝ) * μ + τ - (x : ℝ))| :=
          add_comm _ _
  have h1 : |(n : ℝ) * ((q : ℝ) * μ - (mμ : ℝ))| < 1 / (2 * κ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), ← hmμ]
    calc (n : ℝ) * distInt ((q : ℝ) * μ)
        ≤ (N : ℝ) * distInt ((q : ℝ) * μ) :=
          mul_le_mul_of_nonneg_right hn.le (Real.distInt_nonneg _)
      _ < (N : ℝ) * (1 / (2 * κ * (N : ℝ))) := mul_lt_mul_of_pos_left hdistμ hN_pos
      _ = 1 / (2 * κ) := by field_simp [hN_pos.ne']
  have h2 : 1 / (2 * κ) < (q : ℝ) * (c₁ * Real.exp (-c₂ * (n : ℝ))) := by
    have hq_abs : |(q : ℝ) * ((n : ℝ) * μ + τ - (x : ℝ))| =
        (q : ℝ) * |(n : ℝ) * μ + τ - (x : ℝ)| := by
      rw [abs_mul, abs_of_pos hq_pos]
    have hq_lt := mul_lt_mul_of_pos_left hineq hq_pos
    rw [← hq_abs] at hq_lt
    have hlt : 1 / (2 * κ) < |(q : ℝ) * ((n : ℝ) * μ + τ - (x : ℝ))| := by
      have hsub : 1 / κ - 1 / (2 * κ) = 1 / (2 * κ) := by field_simp [hκ_pos.ne']; ring
      linarith [hdistτ, htri, h1, hsub]
    exact hlt.trans hq_lt
  have hexp : 1 / (2 * κ * (q : ℝ) * c₁) < Real.exp (-c₂ * (n : ℝ)) := by
    rw [div_lt_iff₀ (by positivity)]
    have h2_mul := mul_lt_mul_of_pos_right h2 (by positivity : (0 : ℝ) < 2 * κ)
    have hleft : (1 / (2 * κ)) * (2 * κ) = 1 := by field_simp [hκ_pos.ne']
    have hright : (q : ℝ) * (c₁ * Real.exp (-c₂ * (n : ℝ))) * (2 * κ) =
        Real.exp (-c₂ * (n : ℝ)) * (2 * κ * (q : ℝ) * c₁) := by ring
    linarith [h2_mul, hleft, hright]
  have hlog := Real.log_lt_log (by positivity) hexp
  rw [Real.log_exp, Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub] at hlog
  rw [le_div_iff₀ hc₂]
  linarith

/-! ### Section 2: Missing `B ≥ 1` Hypothesis in `\label{thm:matveev}` -/

private lemma coe_bot_ofNat (n : ℕ) :
    ((n : (⊥ : IntermediateField ℚ ℝ)) : ℝ) = n :=
  map_natCast (⊥ : IntermediateField ℚ ℝ).val n

private lemma padicValRat_distinct_prime_eq_zero {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≠ q) : padicValRat p (q : ℚ) = 0 := by
  have hf : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬ p ∣ q := fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero]

private lemma z_linear_indep_log_primes {p₀ p₁ p₂ : ℕ}
    (hp₀ : Nat.Prime p₀) (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂)
    {c : Fin 3 → ℤ}
    (hsum : (c 0 : ℝ) * Real.log p₀ + (c 1 : ℝ) * Real.log p₁ + (c 2 : ℝ) * Real.log p₂ = 0) :
    c = 0 := by
  have hpR : ∀ p : ℕ, Nat.Prime p → (0 : ℝ) < p := fun p hp ↦ by exact_mod_cast hp.pos
  have hexp : (p₀ : ℝ) ^ (c 0) * (p₁ : ℝ) ^ (c 1) * (p₂ : ℝ) ^ (c 2) = 1 := by
    have h1 := congrArg Real.exp hsum
    rw [Real.exp_add, Real.exp_add, Real.exp_zero,
      mul_comm (c 0 : ℝ), Real.exp_mul, Real.exp_log (hpR p₀ hp₀), Real.rpow_intCast,
      mul_comm (c 1 : ℝ), Real.exp_mul, Real.exp_log (hpR p₁ hp₁), Real.rpow_intCast,
      mul_comm (c 2 : ℝ), Real.exp_mul, Real.exp_log (hpR p₂ hp₂), Real.rpow_intCast] at h1
    exact h1
  have hx : ∀ (p q r : ℕ), Nat.Prime p → Nat.Prime q → Nat.Prime r →
      p ≠ q → p ≠ r → ∀ (a b d : ℤ),
      (p : ℝ) ^ a * (q : ℝ) ^ b * (r : ℝ) ^ d = 1 → a = 0 := by
    intro p q r hp hq hr hpq hpr a b d heq
    have hQ : (((p : ℚ) ^ a * (q : ℚ) ^ b * (r : ℚ) ^ d : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by
      push_cast; exact heq
    have hQ' : (p : ℚ) ^ a * (q : ℚ) ^ b * (r : ℚ) ^ d = 1 := Rat.cast_injective hQ
    have hf : Fact p.Prime := ⟨hp⟩
    have hval := congrArg (padicValRat p) hQ'
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
    have hne0 : (p : ℚ) ^ a ≠ 0 := zpow_ne_zero _ hp0
    have hne1 : (q : ℚ) ^ b ≠ 0 := zpow_ne_zero _ hq0
    have hne2 : (r : ℚ) ^ d ≠ 0 := zpow_ne_zero _ hr0
    have hz0 : padicValRat p ((p : ℚ) ^ a) = a := by
      rw [padicValRat.zpow (p := p), padicValRat.of_nat, Nat.multiplicity_self hp.one_lt]
      simp
    have hz1 : padicValRat p ((q : ℚ) ^ b) = 0 := by
      rw [padicValRat.zpow (p := p), padicValRat_distinct_prime_eq_zero hp hq hpq, mul_zero]
    have hz2 : padicValRat p ((r : ℚ) ^ d) = 0 := by
      rw [padicValRat.zpow (p := p), padicValRat_distinct_prime_eq_zero hp hr hpr, mul_zero]
    rw [padicValRat.mul (mul_ne_zero hne0 hne1) hne2, padicValRat.mul hne0 hne1,
      hz0, hz1, hz2, padicValRat.one] at hval
    omega
  have hpadic : ∀ i : Fin 3, c i = 0 := by
    intro i
    fin_cases i
    · exact hx p₀ p₁ p₂ hp₀ hp₁ hp₂ h01 h02 _ _ _ hexp
    · exact hx p₁ p₀ p₂ hp₁ hp₀ hp₂ h01.symm h12 (c 1) (c 0) (c 2)
        (by rw [← hexp]; ring)
    · exact hx p₂ p₀ p₁ hp₂ hp₀ hp₁ h02.symm h12.symm (c 2) (c 0) (c 1)
        (by rw [← hexp]; ring)
  ext i
  exact hpadic i

/-- **Counterexample to literal `\label{thm:matveev}` without `B ≥ 1`**:
Over `E = ⊥ : IntermediateField ℚ ℝ` (`D = 1`), take `α = (3, 5, 2)`, `b = (0, 0, 1)`,
`A = (1000, 2, 1)`, and `B = 1 / 1000`. Then `1.5 e log(1.5 e) B < 1` makes the logarithmic factor
in the Matveev RHS negative while `-cMat < 0`, so the RHS is strictly positive, whereas
`log |log 2| < 0`. -/
theorem exists_not_matveevLiteralBound :
    ∃ (α : Fin 3 → (⊥ : IntermediateField ℚ ℝ)) (b : Fin 3 → ℤ) (A : Fin 3 → ℝ) (B : ℝ),
      (∀ i, 0 < (α i : ℝ)) ∧
      Function.Injective (fun i ↦ (α i : ℝ)) ∧
      (∀ c : Fin 3 → ℤ, (∑ i, (c i : ℝ) * Real.log (α i : ℝ)) = 0 → c = 0) ∧
      b 2 ≠ 0 ∧
      (∀ j, max ((Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ) : ℝ) *
        NumberField.absLogHeight₁ (α j : ℝ)) |Real.log (α j : ℝ)| ≤ A j) ∧
      (∀ j, |(b j : ℝ)| * (A j / A 0) ≤ B) ∧
      0 < B ∧
      ¬ (let D : ℝ := Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ)
        let cMat : ℝ := (45 * (16 : ℝ) ^ 5 / 4) * Real.exp 4 *
          (26.25 + Real.log (D ^ 2 * Real.log (Real.exp 1 * D)))
        let Λ : ℝ := ∑ i : Fin 3, (b i : ℝ) * Real.log (α i : ℝ)
        Real.log |Λ| > -cMat * D ^ 2 * A 0 * A 1 * A 2 *
          Real.log (1.5 * Real.exp 1 * D * Real.log (1.5 * Real.exp 1 * D) * B)) := by
  let α : Fin 3 → (⊥ : IntermediateField ℚ ℝ) := ![3, 5, 2]
  let b : Fin 3 → ℤ := ![0, 0, 1]
  let A : Fin 3 → ℝ := ![1000, 2, 1]
  let B : ℝ := 1 / 1000
  have hcoe0 : ((α 0 : (⊥ : IntermediateField ℚ ℝ)) : ℝ) = 3 := by
    change (((3 : ℕ) : (⊥ : IntermediateField ℚ ℝ)) : ℝ) = ((3 : ℕ) : ℝ)
    exact coe_bot_ofNat 3
  have hcoe1 : ((α 1 : (⊥ : IntermediateField ℚ ℝ)) : ℝ) = 5 := by
    change (((5 : ℕ) : (⊥ : IntermediateField ℚ ℝ)) : ℝ) = ((5 : ℕ) : ℝ)
    exact coe_bot_ofNat 5
  have hcoe2 : ((α 2 : (⊥ : IntermediateField ℚ ℝ)) : ℝ) = 2 := by
    change (((2 : ℕ) : (⊥ : IntermediateField ℚ ℝ)) : ℝ) = ((2 : ℕ) : ℝ)
    exact coe_bot_ofNat 2
  have hD : Module.finrank ℚ (⊥ : IntermediateField ℚ ℝ) = 1 :=
    IntermediateField.finrank_bot
  refine ⟨α, b, A, B, ?_, ?_, ?_, by decide, ?_, ?_, by norm_num [B], ?_⟩
  · intro i; fin_cases i
    · change 0 < (α 0 : ℝ); rw [hcoe0]; norm_num
    · change 0 < (α 1 : ℝ); rw [hcoe1]; norm_num
    · change 0 < (α 2 : ℝ); rw [hcoe2]; norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · change (α 0 : ℝ) = (α 1 : ℝ) at hij; rw [hcoe0, hcoe1] at hij; norm_num at hij
    · change (α 0 : ℝ) = (α 2 : ℝ) at hij; rw [hcoe0, hcoe2] at hij; norm_num at hij
    · change (α 1 : ℝ) = (α 0 : ℝ) at hij; rw [hcoe1, hcoe0] at hij; norm_num at hij
    · rfl
    · change (α 1 : ℝ) = (α 2 : ℝ) at hij; rw [hcoe1, hcoe2] at hij; norm_num at hij
    · change (α 2 : ℝ) = (α 0 : ℝ) at hij; rw [hcoe2, hcoe0] at hij; norm_num at hij
    · change (α 2 : ℝ) = (α 1 : ℝ) at hij; rw [hcoe2, hcoe1] at hij; norm_num at hij
    · rfl
  · intro c hc
    rw [Fin.sum_univ_three, hcoe0, hcoe1, hcoe2] at hc
    exact z_linear_indep_log_primes (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hc
  · intro j
    rw [hD, Nat.cast_one, one_mul]
    have hnat : ∀ (n : ℕ), (n : ℝ) - 1 ≤ 1000 → 1 ≤ n →
        NumberField.absLogHeight₁ (n : ℝ) ≤ (n : ℝ) - 1 := by
      intro n _ hn
      rw [NumberField.absLogHeight₁_natCast]
      exact Real.log_le_sub_one_of_pos (by exact_mod_cast hn)
    fin_cases j
    · change max (NumberField.absLogHeight₁ (α 0 : ℝ)) |Real.log (α 0 : ℝ)| ≤ 1000
      rw [hcoe0]
      have hlog3 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hht3 : NumberField.absLogHeight₁ (3 : ℝ) ≤ 2 := by
        have := hnat 3 (by norm_num) (by decide)
        norm_num at this; exact this
      exact max_le (hht3.trans (by norm_num)) (by rw [abs_of_nonneg hlog3_nn]; linarith)
    · change max (NumberField.absLogHeight₁ (α 1 : ℝ)) |Real.log (α 1 : ℝ)| ≤ 2
      rw [hcoe1]
      have hlog5 : Real.log 5 < 2 := by
        have he1 : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h5e : (5 : ℝ) < Real.exp 2 := by
          have : (2.5 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
          rw [← Real.exp_nat_mul] at this
          norm_num at this
          linarith
        have hlt := Real.log_lt_log (by norm_num) h5e
        rwa [Real.log_exp] at hlt
      have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      have hht5 : NumberField.absLogHeight₁ (5 : ℝ) ≤ 2 := by
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, NumberField.absLogHeight₁_natCast]
        norm_num; exact hlog5.le
      exact max_le hht5 (by rw [abs_of_nonneg hlog5_nn]; linarith)
    · change max (NumberField.absLogHeight₁ (α 2 : ℝ)) |Real.log (α 2 : ℝ)| ≤ 1
      rw [hcoe2]
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hht2 : NumberField.absLogHeight₁ (2 : ℝ) ≤ 1 := by
        have := hnat 2 (by norm_num) (by decide)
        norm_num at this; exact this
      exact max_le hht2 (by rwa [abs_of_nonneg hlog2_nn])
  · intro j
    fin_cases j
    · simp [b, A, B]
    · simp [b, A, B]
    · simp [b, A, B]
  · dsimp only
    rw [hD, Nat.cast_one]
    rw [Fin.sum_univ_three, hcoe0, hcoe1, hcoe2]
    have hb0 : b 0 = 0 := rfl
    have hb1 : b 1 = 0 := rfl
    have hb2 : b 2 = 1 := rfl
    rw [hb0, hb1, hb2]
    simp only [Int.cast_zero, zero_mul, add_zero, zero_add, Int.cast_one, one_mul, one_pow,
      mul_one]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt1 : Real.log 2 < 1 := by
      have hlt := Real.log_lt_log zero_lt_two
        (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)
      rwa [Real.log_exp] at hlt
    have hLHS_neg : Real.log |Real.log 2| < 0 := by
      rw [abs_of_pos hlog2_pos]
      exact Real.log_neg hlog2_pos hlog2_lt1
    have he_lt : Real.exp 1 < 2.8 := by linarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9]
    have hlog_15e_pos : 0 < Real.log (1.5 * Real.exp 1) :=
      Real.log_pos (by linarith [Real.exp_one_gt_d9])
    have hlog_15e_lt : Real.log (1.5 * Real.exp 1) < 2 := by
      have h15e : 1.5 * Real.exp 1 < Real.exp 2 := by
        have : (2.71 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
        rw [← Real.exp_nat_mul] at this
        norm_num at this
        linarith
      have h := Real.log_lt_log (by positivity) h15e
      rwa [Real.log_exp] at h
    have harg_lt1 : 1.5 * Real.exp 1 * Real.log (1.5 * Real.exp 1) * B < 1 := by
      have h1 : 1.5 * Real.exp 1 < 1.5 * 2.8 := by linarith
      have h2 : 1.5 * Real.exp 1 * Real.log (1.5 * Real.exp 1) < (1.5 * 2.8) * 2 :=
        mul_lt_mul h1 hlog_15e_lt.le hlog_15e_pos (by norm_num)
      have h3 : 1.5 * Real.exp 1 * Real.log (1.5 * Real.exp 1) * B < (1.5 * 2.8 * 2) * B :=
        mul_lt_mul_of_pos_right h2 (by norm_num [B])
      norm_num [B] at h3 ⊢
      linarith
    have harg_pos : 0 < 1.5 * Real.exp 1 * Real.log (1.5 * Real.exp 1) * B := by
      have hBpos : 0 < B := by norm_num [B]
      have hexp : 0 < Real.exp 1 := Real.exp_pos 1
      positivity
    have hlog_arg_neg :
        Real.log (1.5 * Real.exp 1 * Real.log (1.5 * Real.exp 1) * B) < 0 :=
      Real.log_neg harg_pos harg_lt1
    have hcMat_pos : 0 < (45 * (16 : ℝ) ^ 5 / 4) * Real.exp 4 *
        (26.25 + Real.log (Real.log (Real.exp 1))) := by
      rw [Real.log_exp, Real.log_one, add_zero]
      positivity
    have hAprod_pos : 0 < A 0 * A 1 * A 2 := by
      simp [A]
    have hRHS_pos : 0 < -((45 * (16 : ℝ) ^ 5 / 4) * Real.exp 4 *
        (26.25 + Real.log (Real.log (Real.exp 1)))) * A 0 * A 1 * A 2 *
        Real.log (1.5 * Real.exp 1 * Real.log (1.5 * Real.exp 1) * B) := by
      have : -((45 * (16 : ℝ) ^ 5 / 4) * Real.exp 4 *
          (26.25 + Real.log (Real.log (Real.exp 1)))) * A 0 * A 1 * A 2 *
          Real.log (1.5 * Real.exp 1 * Real.log (1.5 * Real.exp 1) * B) =
        ((45 * (16 : ℝ) ^ 5 / 4) * Real.exp 4 *
          (26.25 + Real.log (Real.log (Real.exp 1)))) * (A 0 * A 1 * A 2) *
          (-Real.log (1.5 * Real.exp 1 * Real.log (1.5 * Real.exp 1) * B)) := by ring
      rw [this]
      exact mul_pos (mul_pos hcMat_pos hAprod_pos) (neg_pos.mpr hlog_arg_neg)
    linarith

end Papers.arxiv_2406_06191
