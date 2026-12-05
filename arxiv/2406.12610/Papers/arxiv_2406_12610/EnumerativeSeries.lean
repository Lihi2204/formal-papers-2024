module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Cerbai, Anders Claesson, Bruce E.
   Sagan, "Modified difference ascent sequences and Fishburn structures", arXiv:2406.12610,
   https://arxiv.org/abs/2406.12610, DOI: https://doi.org/10.1016/j.disc.2025.114719. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12610.PatternAvoidance
public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Enumerative Generating Functions, Catalan Limit, and Pattern Transport

This module formalizes the enumerative generating functions, small-`d` radical formulas, Catalan
convergence, display-equation erratum verification, and Burge-transpose pattern transport from
Sections 8.1 and 8.2 of Giulio Cerbai, Anders Claesson, and Bruce E. Sagan, *Modified difference
ascent sequences and Fishburn structures*, `arXiv:2406.12610`
(`mda.tex`, lines 3130–3256), under standard Lean axioms.

## Main declarations

- `factor_distrib`, `ogf_dFishburn_avoids213`, `QSeriesAtNegOne_zero_eq`,
  `card_dFishburn_avoids213_zero_pos`, `QSeriesAtNegOne_one_quadratic`,
  `QSeriesAtNegOne_two_quadratic`, `card_dFishburn_avoids213_eq_catalan`,
  `tendsto_QSeriesAtNegOne_catalanSeries`: Proposition 8.4, Theorem 8.5,
  $d = 0, 1, 2$ series identities, and convergence to the Catalan generating function.
- `pBadSeries`, `qBadSeries`, `coeff_five_qBadSeries`, `coeff_five_QSeriesAtNegOne_one`,
  `card_dFishburn_avoids213_one_five`, `qBadSeries_ne_QSeriesAtNegOne_one`: verification of the
  source erratum at `mda.tex:3124` ($36 \ne 35$ at $d = 1, n = 5$).
- `dModAscentAvoidsEquiv`, `card_dModAscent_avoids_eq`, `dModAscentAvoids213Equiv`,
  `ogf_modDAscent_avoids112_213`: Theorem 8.6 and specialization to
  $B_{213} = \{112, 213\}$.

## Formalization Notes

In `mda.tex:3124` (`P_d(q,x) = 1 + x P_d(q,x)^2 + q x^{d+1} P_d(q,x)^{d-1}`), the exponent
`d - 1` on `P_d(q,x)` is a misprint for `d` (compare line 3112). At `d = 1, q = -1`, the
misprinted equation gives `[x^5] Q = 36` (`coeff_five_qBadSeries`), whereas
`#F_{1, 5}(213) = [x^5] Q_1(-1, x) = 35` (`coeff_five_QSeriesAtNegOne_one`).
-/

public section

namespace Papers.arxiv_2406_12610

open Combinatorics Function

/-! ### Enumerative generating functions, cases $d = 0, 1, 2$, and Catalan limit -/

/-- Re-export of Proposition 8.4 (`\label{factor_distrib}`, `mda.tex:3130-3139`). -/
theorem factor_distrib (d : ℕ) :
    PowerSeries.mk (fun n ↦ ∑ ρ : {p : DyckWord // p.semilength = n},
      (Polynomial.X : Polynomial ℚ) ^ dduCount d ρ.1) =
      PowerSeries.map (Polynomial.aeval (Polynomial.X - 1 : Polynomial ℚ)).toRingHom
        (QSeries d) :=
  dyck_dduFactor_distrib d

theorem card_dFishburn_avoids213_eq_dyck (d n : ℕ) :
    Fintype.card {π : Equiv.Perm (Fin n) //
      IsDFishburn d π ∧ π.AvoidsPattern PatternPerm.perm213} =
      Fintype.card {ρ : DyckWord // ρ.semilength = n ∧ ¬ dduFactor d <:+: ρ.toList} :=
  Fintype.card_congr (dFishburn213EquivDyckAvoid d n)

/-- Theorem 8.5 (`\label{Fd213}`, `mda.tex:3145-3151`): the ordinary generating function of
$213$-avoiding $d$-Fishburn permutations equals $Q_d(-1, x)$. -/
theorem ogf_dFishburn_avoids213 (d : ℕ) :
    PowerSeries.mk (fun n ↦ (Fintype.card {π : Equiv.Perm (Fin n) //
      IsDFishburn d π ∧ π.AvoidsPattern PatternPerm.perm213} : ℚ)) = QSeriesAtNegOne d := by
  ext n; rw [PowerSeries.coeff_mk, coeff_QSeriesAtNegOne, card_dFishburn_avoids213_eq_dyck]

private lemma isUnit_one_sub_series {g : PowerSeries ℚ}
    (hg : PowerSeries.constantCoeff g = 0) : IsUnit (1 - g) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hg]

private lemma constantCoeff_QSeriesAtNegOne (d : ℕ) :
    PowerSeries.constantCoeff (QSeriesAtNegOne d) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_QSeriesAtNegOne,
    ← card_dFishburn_avoids213_eq_dyck]
  have hcard : Fintype.card {π : Equiv.Perm (Fin 0) //
      IsDFishburn d π ∧ π.AvoidsPattern PatternPerm.perm213} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨1, isDFishburn_zero_len d 1,
      Equiv.Perm.avoidsPattern_zero 1 PatternPerm.perm213⟩,
      fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun i ↦ i.elim0)⟩
  rw [hcard]; norm_num

private lemma isUnit_QSeriesAtNegOne (d : ℕ) : IsUnit (QSeriesAtNegOne d) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_QSeriesAtNegOne]; exact isUnit_one

private lemma constantCoeff_inv_QSeriesAtNegOne (d : ℕ) :
    PowerSeries.constantCoeff (Ring.inverse (QSeriesAtNegOne d)) = 1 := by
  have h1 := congrArg PowerSeries.constantCoeff
    (Ring.mul_inverse_cancel _ (isUnit_QSeriesAtNegOne d))
  rwa [map_mul, constantCoeff_QSeriesAtNegOne, one_mul, map_one] at h1

private lemma X_ne_zero_rat : (PowerSeries.X : PowerSeries ℚ) ≠ 0 := fun h0 ↦ by
  have hc := congrArg (PowerSeries.coeff 1) h0; simp at hc

/-- Explicit functional identity `(1 - 2x) Q_0(-1, x) = 1 - x` (`mda.tex:3157`). -/
theorem one_sub_two_X_mul_QSeriesAtNegOne_zero :
    (1 - 2 * PowerSeries.X) * QSeriesAtNegOne 0 = 1 - PowerSeries.X := by
  let P0 := PSeriesAtNegOne 0; let Q0 := QSeriesAtNegOne 0
  have hP0 : P0 = 1 + PowerSeries.X * P0 ^ 2 - PowerSeries.X ^ 2 * P0 ^ 2 :=
    PSeriesAtNegOne_zero_eq
  have hmul : (1 - PowerSeries.X * P0) * Q0 = 1 :=
    one_sub_X_mul_PSeriesAtNegOne_zero_mul_QSeriesAtNegOne
  have hlin : (1 - PowerSeries.X) * (PowerSeries.X * P0) - PowerSeries.X = 0 := by
    have hfac : (PowerSeries.X * P0 - 1) *
        ((1 - PowerSeries.X) * (PowerSeries.X * P0) - PowerSeries.X) = 0 := by
      calc (PowerSeries.X * P0 - 1) *
            ((1 - PowerSeries.X) * (PowerSeries.X * P0) - PowerSeries.X)
          = PowerSeries.X *
              ((1 + PowerSeries.X * P0 ^ 2 - PowerSeries.X ^ 2 * P0 ^ 2) - P0) := by ring
        _ = 0 := by rw [← hP0, sub_self, mul_zero]
    have hne : PowerSeries.X * P0 - 1 ≠ 0 := fun h0 ↦ by
      have hcc := congrArg PowerSeries.constantCoeff h0; simp at hcc
    exact (mul_eq_zero.mp hfac).resolve_left hne
  calc (1 - 2 * PowerSeries.X) * Q0
      = (1 - PowerSeries.X) * Q0 - PowerSeries.X * Q0 := by ring
    _ = (1 - PowerSeries.X) * Q0 - ((1 - PowerSeries.X) * (PowerSeries.X * P0)) * Q0 := by
        rw [sub_eq_zero.mp hlin]
    _ = (1 - PowerSeries.X) * ((1 - PowerSeries.X * P0) * Q0) := by ring
    _ = 1 - PowerSeries.X := by rw [hmul, mul_one]

/-- Explicit closed form `Q_0(-1, x) = (1 - x) / (1 - 2x)` (`mda.tex:3157`). -/
theorem QSeriesAtNegOne_zero_eq :
    QSeriesAtNegOne 0 = (1 - PowerSeries.X) * Ring.inverse (1 - 2 * PowerSeries.X) := by
  have hu : IsUnit (1 - 2 * PowerSeries.X : PowerSeries ℚ) := isUnit_one_sub_series (by simp)
  calc QSeriesAtNegOne 0
      = Ring.inverse (1 - 2 * PowerSeries.X) * ((1 - 2 * PowerSeries.X) * QSeriesAtNegOne 0) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    _ = (1 - PowerSeries.X) * Ring.inverse (1 - 2 * PowerSeries.X) := by
        rw [one_sub_two_X_mul_QSeriesAtNegOne_zero, mul_comm]

theorem coeff_QSeriesAtNegOne_zero_pos {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (QSeriesAtNegOne 0) = (2 : ℚ) ^ (n - 1) := by
  have heq := one_sub_two_X_mul_QSeriesAtNegOne_zero
  have h0 : PowerSeries.coeff 0 (QSeriesAtNegOne 0) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact constantCoeff_QSeriesAtNegOne 0
  have hstep : ∀ k : ℕ, PowerSeries.coeff (k + 1) (QSeriesAtNegOne 0) -
      2 * PowerSeries.coeff k (QSeriesAtNegOne 0) = if k = 0 then -1 else 0 := fun k ↦ by
    have hc := congrArg (PowerSeries.coeff (k + 1)) heq
    rw [sub_mul, one_mul, mul_assoc, map_sub, map_sub,
      show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
      PowerSeries.coeff_X] at hc
    rcases k with _ | k'
    · simpa only [Nat.zero_add, ite_true, zero_sub] using hc
    · have hne : k' + 1 + 1 ≠ 1 := by omega
      simpa only [hne, ite_false, zero_sub, neg_zero, Nat.succ_ne_zero] using hc
  induction n with
  | zero => exact absurd hn (by decide)
  | succ k ih =>
    rcases k with _ | k'
    · have h1 := hstep 0; rw [h0] at h1; simp only [ite_true, mul_one] at h1
      rw [Nat.sub_self, pow_zero]; linarith
    · have hs := hstep (k' + 1)
      simp only [Nat.succ_ne_zero, ite_false, sub_eq_zero] at hs
      rw [hs, ih (Nat.succ_pos k'), show k' + 1 + 1 - 1 = (k' + 1 - 1) + 1 by omega, pow_succ']

/-- Explicit formula `#F_{0, n}(213) = 2^{n - 1}` for `n ≥ 1` (`mda.tex:3168-3169`). -/
theorem card_dFishburn_avoids213_zero_pos {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card {π : Equiv.Perm (Fin n) //
      IsDFishburn 0 π ∧ π.AvoidsPattern PatternPerm.perm213} = 2 ^ (n - 1) := by
  have h := congrArg (PowerSeries.coeff n) (ogf_dFishburn_avoids213 0)
  rw [PowerSeries.coeff_mk, coeff_QSeriesAtNegOne_zero_pos hn] at h
  exact Nat.cast_injective (R := ℚ) (by simpa using h)

private lemma one_sub_X_mul_Q_sub_one_eq {d : ℕ} (hd : 1 ≤ d) :
    (1 - PowerSeries.X) * QSeriesAtNegOne d - 1 =
      PowerSeries.X * PSeriesAtNegOne d * (QSeriesAtNegOne d - 1) := by
  let P := PSeriesAtNegOne d; let Q := QSeriesAtNegOne d
  let R := Ring.inverse (1 - PowerSeries.X * P)
  have hPR : (1 - PowerSeries.X * P) * R = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_sub_series (by simp))
  have hRQ : (1 - PowerSeries.X * R) * Q = 1 := one_sub_inner_mul_QSeriesAtNegOne_pos hd
  have hmul : (1 - PowerSeries.X * P - PowerSeries.X) * Q = 1 - PowerSeries.X * P := by
    calc (1 - PowerSeries.X * P - PowerSeries.X) * Q
        = ((1 - PowerSeries.X * P) - PowerSeries.X * ((1 - PowerSeries.X * P) * R)) * Q := by
          rw [hPR, mul_one]
      _ = (1 - PowerSeries.X * P) * ((1 - PowerSeries.X * R) * Q) := by ring
      _ = 1 - PowerSeries.X * P := by rw [hRQ, mul_one]
  calc (1 - PowerSeries.X) * Q - 1
      = (1 - PowerSeries.X * P - PowerSeries.X) * Q - (1 - PowerSeries.X * P) +
          PowerSeries.X * P * (Q - 1) := by ring
    _ = PowerSeries.X * P * (Q - 1) := by rw [hmul, sub_self, zero_add]

private lemma radical_sq_of_quadratic (A B Q : PowerSeries ℚ) (hQ : IsUnit Q)
    (hq : A * Q ^ 2 - B * Q + (1 - PowerSeries.X) = 0) :
    (2 * (1 - PowerSeries.X) * Ring.inverse Q - B) ^ 2 =
      B ^ 2 - 4 * (1 - PowerSeries.X) * A := by
  have hQ_inv : Q * Ring.inverse Q = 1 := Ring.mul_inverse_cancel _ hQ
  have hmul : Q ^ 2 * ((2 * (1 - PowerSeries.X) * Ring.inverse Q - B) ^ 2 -
      (B ^ 2 - 4 * (1 - PowerSeries.X) * A)) = 0 := by
    calc Q ^ 2 * ((2 * (1 - PowerSeries.X) * Ring.inverse Q - B) ^ 2 -
          (B ^ 2 - 4 * (1 - PowerSeries.X) * A))
        = (2 * (1 - PowerSeries.X) * (Q * Ring.inverse Q) - B * Q) ^ 2 -
            (B ^ 2 - 4 * (1 - PowerSeries.X) * A) * Q ^ 2 := by ring
      _ = (2 * (1 - PowerSeries.X) - B * Q) ^ 2 -
            (B ^ 2 - 4 * (1 - PowerSeries.X) * A) * Q ^ 2 := by rw [hQ_inv, mul_one]
      _ = 4 * (1 - PowerSeries.X) * (A * Q ^ 2 - B * Q + (1 - PowerSeries.X)) := by ring
      _ = 0 := by rw [hq, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hQ.pow 2).ne_zero)

/-- Quadratic equation satisfied by `Q_1(-1, x)` (`mda.tex:3158`):
`x^2 Q_1^2 - (1 - 2x + x^2) Q_1 + (1 - x) = 0`. -/
theorem QSeriesAtNegOne_one_quadratic :
    PowerSeries.X ^ 2 * QSeriesAtNegOne 1 ^ 2 -
      (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2) * QSeriesAtNegOne 1 +
      (1 - PowerSeries.X) = 0 := by
  let P1 := PSeriesAtNegOne 1; let Q1 := QSeriesAtNegOne 1
  let A1 := (1 - PowerSeries.X) * Q1 - 1
  have hP1 : P1 = 1 + PowerSeries.X * P1 ^ 2 - PowerSeries.X ^ 2 * P1 := by
    simpa using PSeriesAtNegOne_pos_eq (d := 1) (le_refl 1)
  have hA1 : PowerSeries.X * P1 * (Q1 - 1) = A1 := (one_sub_X_mul_Q_sub_one_eq (le_refl 1)).symm
  have hX : PowerSeries.X *
      (PowerSeries.X ^ 2 * Q1 ^ 2 - (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2) * Q1 +
        (1 - PowerSeries.X)) = 0 := by
    calc PowerSeries.X * (PowerSeries.X ^ 2 * Q1 ^ 2 -
          (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2) * Q1 + (1 - PowerSeries.X))
        = -((Q1 - 1) * A1 - (PowerSeries.X * (Q1 - 1) ^ 2 + A1 ^ 2 -
            PowerSeries.X ^ 2 * (Q1 - 1) * A1)) := by dsimp [A1]; ring
      _ = -((Q1 - 1) * (PowerSeries.X * P1 * (Q1 - 1)) -
            (PowerSeries.X * (Q1 - 1) ^ 2 + (PowerSeries.X * P1 * (Q1 - 1)) ^ 2 -
              PowerSeries.X ^ 2 * (Q1 - 1) * (PowerSeries.X * P1 * (Q1 - 1)))) := by rw [hA1]
      _ = -(PowerSeries.X * (Q1 - 1) ^ 2 *
            (P1 - (1 + PowerSeries.X * P1 ^ 2 - PowerSeries.X ^ 2 * P1))) := by ring
      _ = 0 := by rw [← hP1, sub_self, mul_zero, neg_zero]
  exact (mul_eq_zero.mp hX).resolve_left X_ne_zero_rat

/-- Algebraic radical identity for `Q_1(-1, x)` (`mda.tex:3158`):
`Q_1(-1, x) = 2(1 - x) / (1 - 2x + x^2 + sqrt(1 - 4x + 2x^2 + x^4))`. -/
theorem QSeriesAtNegOne_one_radical_sq :
    (2 * (1 - PowerSeries.X) * Ring.inverse (QSeriesAtNegOne 1) -
      (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2)) ^ 2 =
      1 - 4 * PowerSeries.X + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 := by
  rw [radical_sq_of_quadratic _ _ _ (isUnit_QSeriesAtNegOne 1) QSeriesAtNegOne_one_quadratic]
  ring

theorem constantCoeff_QSeriesAtNegOne_one_radical :
    PowerSeries.constantCoeff (2 * (1 - PowerSeries.X) * Ring.inverse (QSeriesAtNegOne 1) -
      (1 - 2 * PowerSeries.X + PowerSeries.X ^ 2)) = 1 := by
  simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_one, constantCoeff_inv_QSeriesAtNegOne 1]
  norm_num

/-- Quadratic equation satisfied by `Q_2(-1, x)` (`mda.tex:3159`):
`(2x^2 - x^3) Q_2^2 - (1 - 2x + 2x^2) Q_2 + (1 - x) = 0`. -/
theorem QSeriesAtNegOne_two_quadratic :
    (2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * QSeriesAtNegOne 2 ^ 2 -
      (1 - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * QSeriesAtNegOne 2 +
      (1 - PowerSeries.X) = 0 := by
  let P2 := PSeriesAtNegOne 2; let Q2 := QSeriesAtNegOne 2
  let A2 := (1 - PowerSeries.X) * Q2 - 1
  have hP2 : P2 = 1 + PowerSeries.X * P2 ^ 2 - PowerSeries.X ^ 3 * P2 ^ 2 := by
    simpa using PSeriesAtNegOne_pos_eq (d := 2) (by decide)
  have hA2 : PowerSeries.X * P2 * (Q2 - 1) = A2 := (one_sub_X_mul_Q_sub_one_eq (by decide)).symm
  have hX : PowerSeries.X *
      ((2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * Q2 ^ 2 -
        (1 - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * Q2 + (1 - PowerSeries.X)) = 0 := by
    calc PowerSeries.X * ((2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * Q2 ^ 2 -
          (1 - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * Q2 + (1 - PowerSeries.X))
        = -((Q2 - 1) * A2 - (PowerSeries.X * (Q2 - 1) ^ 2 +
            (1 - PowerSeries.X ^ 2) * A2 ^ 2)) := by dsimp [A2]; ring
      _ = -((Q2 - 1) * (PowerSeries.X * P2 * (Q2 - 1)) -
            (PowerSeries.X * (Q2 - 1) ^ 2 +
              (1 - PowerSeries.X ^ 2) * (PowerSeries.X * P2 * (Q2 - 1)) ^ 2)) := by rw [hA2]
      _ = -(PowerSeries.X * (Q2 - 1) ^ 2 *
            (P2 - (1 + PowerSeries.X * P2 ^ 2 - PowerSeries.X ^ 3 * P2 ^ 2))) := by ring
      _ = 0 := by rw [← hP2, sub_self, mul_zero, neg_zero]
  exact (mul_eq_zero.mp hX).resolve_left X_ne_zero_rat

/-- Algebraic radical identity for `Q_2(-1, x)` (`mda.tex:3159`):
`Q_2(-1, x) = 2(1 - x) / (1 - 2x + 2x^2 + sqrt(1 - 4x + 4x^3))`. -/
theorem QSeriesAtNegOne_two_radical_sq :
    (2 * (1 - PowerSeries.X) * Ring.inverse (QSeriesAtNegOne 2) -
      (1 - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 2)) ^ 2 =
      1 - 4 * PowerSeries.X + 4 * PowerSeries.X ^ 3 := by
  rw [radical_sq_of_quadratic _ _ _ (isUnit_QSeriesAtNegOne 2) QSeriesAtNegOne_two_quadratic]
  ring

theorem constantCoeff_QSeriesAtNegOne_two_radical :
    PowerSeries.constantCoeff (2 * (1 - PowerSeries.X) * Ring.inverse (QSeriesAtNegOne 2) -
      (1 - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 2)) = 1 := by
  simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_one, constantCoeff_inv_QSeriesAtNegOne 2]
  norm_num

/-- Catalan stabilization (`mda.tex:3161-3167`): `#F_{d, n}(213) = C_n` for `n ≤ d + 2`. -/
theorem card_dFishburn_avoids213_eq_catalan {d n : ℕ} (hn : n ≤ d + 2) :
    Fintype.card {π : Equiv.Perm (Fin n) //
      IsDFishburn d π ∧ π.AvoidsPattern PatternPerm.perm213} = catalan n := by
  rw [card_dFishburn_avoids213_eq_dyck]
  have hcard : Fintype.card {ρ : DyckWord // ρ.semilength = n ∧ ¬ dduFactor d <:+: ρ.toList} =
      Fintype.card {ρ : DyckWord // ρ.semilength = n} :=
    Fintype.card_congr
      { toFun := fun ⟨ρ, h1, _⟩ ↦ ⟨ρ, h1⟩
        invFun := fun ⟨ρ, h1⟩ ↦ ⟨ρ, h1, (dduCount_eq_zero_iff d ρ).mp
          (dduCount_eq_zero_of_semilength_le (h1.le.trans hn))⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hcard, DyckWord.card_dyckWord_semilength_eq_catalan]

theorem coeff_QSeriesAtNegOne_eq_catalan {d n : ℕ} (hn : n ≤ d + 2) :
    PowerSeries.coeff n (QSeriesAtNegOne d) = (catalan n : ℚ) := by
  rw [← ogf_dFishburn_avoids213, PowerSeries.coeff_mk, card_dFishburn_avoids213_eq_catalan hn]

section
open scoped PowerSeries.WithPiTopology

/-- Convergence of `{Q_d(-1, x)}_{d ≥ 0}` to the Catalan series (`mda.tex:3163-3167`). -/
theorem tendsto_QSeriesAtNegOne_catalanSeries :
    Filter.Tendsto QSeriesAtNegOne Filter.atTop
      (nhds (PowerSeries.catalanSeries.map (Nat.castRingHom ℚ))) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  refine tendsto_atTop_of_eventually_const (i₀ := n) fun d (hd : n ≤ d) ↦ ?_
  rw [coeff_QSeriesAtNegOne_eq_catalan (hd.trans (Nat.le_add_right d 2)), PowerSeries.coeff_map,
    PowerSeries.catalanSeries_coeff]; rfl

end

/-! ### Source erratum at `mda.tex:3124` (`d = 1`, `n = 5`: `36 ≠ 35`) -/

private def pBadCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 => (∑ k : Fin (n + 1), pBadCoeff k.val * pBadCoeff (n - k.val)) -
      if n + 1 = 2 then 1 else 0
termination_by n => n
decreasing_by
  · exact k.isLt
  · omega

/-- Misprinted auxiliary series `P_bad` from `mda.tex:3124` at `d = 1, q = -1`. -/
noncomputable def pBadSeries : PowerSeries ℚ := PowerSeries.mk pBadCoeff

/-- Functional equation `P_bad = 1 + x P_bad^2 - x^2` matching `mda.tex:3124` at `d = 1, q = -1`.
-/
theorem pBadSeries_eq :
    pBadSeries = 1 + PowerSeries.X * pBadSeries ^ 2 - PowerSeries.X ^ 2 := by
  ext n; rcases n with _ | m
  · simp only [pBadSeries, PowerSeries.coeff_mk, map_sub, map_add, PowerSeries.coeff_one,
      ite_true, PowerSeries.coeff_zero_X_mul, add_zero, PowerSeries.coeff_X_pow]
    rw [pBadCoeff]; simp
  · rw [pBadSeries, PowerSeries.coeff_mk, pBadCoeff, map_sub, map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), zero_add,
      PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        PowerSeries.coeff a (PowerSeries.mk pBadCoeff) *
          PowerSeries.coeff b (PowerSeries.mk pBadCoeff)) m,
      Fin.sum_univ_eq_sum_range (fun k ↦ pBadCoeff k * pBadCoeff (m - k)) (m + 1)]
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]

/-- Misprinted `Q`-series corresponding to `pBadSeries` (`mda.tex:3124-3125`) at `d = 1, q = -1`.
-/
noncomputable def qBadSeries : PowerSeries ℚ :=
  Ring.inverse (1 - PowerSeries.X * Ring.inverse (1 - PowerSeries.X * pBadSeries))

theorem qBadSeries_def :
    qBadSeries =
      Ring.inverse (1 - PowerSeries.X * Ring.inverse (1 - PowerSeries.X * pBadSeries)) := by rfl

private lemma coeff_inv_one_sub_X_mul_zero {g h : PowerSeries ℚ}
    (hh : (1 - PowerSeries.X * g) * h = 1) : PowerSeries.coeff 0 h = 1 := by
  have hc := congrArg (PowerSeries.coeff 0) hh
  simpa only [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero,
    PowerSeries.coeff_one, ite_true] using hc

private lemma coeff_inv_one_sub_X_mul_succ {g h : PowerSeries ℚ}
    (hh : (1 - PowerSeries.X * g) * h = 1) (n : ℕ) :
    PowerSeries.coeff (n + 1) h =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i g * PowerSeries.coeff (n - i) h := by
  have hc := congrArg (PowerSeries.coeff (n + 1)) hh
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero n)), sub_eq_zero] at hc
  rw [hc, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a g * PowerSeries.coeff b h) n]

private lemma coeff_five_inv_chain {P R Q : PowerSeries ℚ}
    (hR : (1 - PowerSeries.X * P) * R = 1) (hQ : (1 - PowerSeries.X * R) * Q = 1)
    {p0 p1 p2 p3 : ℚ} (hp0 : PowerSeries.coeff 0 P = p0) (hp1 : PowerSeries.coeff 1 P = p1)
    (hp2 : PowerSeries.coeff 2 P = p2) (hp3 : PowerSeries.coeff 3 P = p3) :
    PowerSeries.coeff 5 Q =
      let r2 := p0 * p0 + p1
      let r3 := p0 * r2 + p1 * p0 + p2
      let r4 := p0 * r3 + p1 * r2 + p2 * p0 + p3
      let q2 := 1 + p0
      let q3 := q2 + p0 + r2
      let q4 := q3 + p0 * q2 + r2 + r3
      q4 + p0 * q3 + r2 * q2 + r3 + r4 := by
  have hr0 := coeff_inv_one_sub_X_mul_zero hR
  have hr1 : PowerSeries.coeff 1 R = p0 := by
    rw [coeff_inv_one_sub_X_mul_succ hR, Finset.sum_range_one, hp0, hr0, mul_one]
  have hr2 : PowerSeries.coeff 2 R = p0 * p0 + p1 := by
    rw [coeff_inv_one_sub_X_mul_succ hR, Finset.sum_range_succ, Finset.sum_range_one,
      hp0, hp1, hr0, hr1]; ring
  have hr3 : PowerSeries.coeff 3 R = p0 * (p0 * p0 + p1) + p1 * p0 + p2 := by
    rw [coeff_inv_one_sub_X_mul_succ hR, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hp0, hp1, hp2, hr0, hr1, hr2]; ring
  have hr4 : PowerSeries.coeff 4 R =
      p0 * (p0 * (p0 * p0 + p1) + p1 * p0 + p2) + p1 * (p0 * p0 + p1) + p2 * p0 + p3 := by
    rw [coeff_inv_one_sub_X_mul_succ hR, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hp0, hp1, hp2, hp3, hr0, hr1, hr2, hr3]; ring
  have hq0 := coeff_inv_one_sub_X_mul_zero hQ
  have hq1 : PowerSeries.coeff 1 Q = 1 := by
    rw [coeff_inv_one_sub_X_mul_succ hQ, Finset.sum_range_one, hr0, hq0, mul_one]
  have hq2 : PowerSeries.coeff 2 Q = 1 + p0 := by
    rw [coeff_inv_one_sub_X_mul_succ hQ, Finset.sum_range_succ, Finset.sum_range_one,
      hr0, hr1, hq0, hq1]; ring
  have hq3 : PowerSeries.coeff 3 Q = (1 + p0) + p0 + (p0 * p0 + p1) := by
    rw [coeff_inv_one_sub_X_mul_succ hQ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hr0, hr1, hr2, hq0, hq1, hq2]; ring
  have hq4 : PowerSeries.coeff 4 Q =
      ((1 + p0) + p0 + (p0 * p0 + p1)) + p0 * (1 + p0) + (p0 * p0 + p1) +
        (p0 * (p0 * p0 + p1) + p1 * p0 + p2) := by
    rw [coeff_inv_one_sub_X_mul_succ hQ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hr0, hr1, hr2, hr3, hq0, hq1, hq2, hq3]; ring
  rw [coeff_inv_one_sub_X_mul_succ hQ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hr0, hr1, hr2, hr3, hr4, hq0, hq1, hq2, hq3, hq4]; dsimp only; ring

/-- At `x^5`, the misprinted equation at `mda.tex:3124` (`d = 1, q = -1`) gives `36`. -/
theorem coeff_five_qBadSeries : PowerSeries.coeff 5 qBadSeries = 36 := by
  let R := Ring.inverse (1 - PowerSeries.X * pBadSeries)
  have hR : (1 - PowerSeries.X * pBadSeries) * R = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_sub_series (by simp))
  have hQ : (1 - PowerSeries.X * R) * qBadSeries = 1 := by
    simpa [qBadSeries, R] using Ring.mul_inverse_cancel _ (isUnit_one_sub_series (by simp))
  have hb0 : PowerSeries.coeff 0 pBadSeries = 1 := by
    rw [pBadSeries, PowerSeries.coeff_mk, pBadCoeff]
  have hb1 : PowerSeries.coeff 1 pBadSeries = 1 := by
    rw [pBadSeries, PowerSeries.coeff_mk, pBadCoeff, Fin.sum_univ_one]; simp [pBadCoeff]
  have hb2 : PowerSeries.coeff 2 pBadSeries = 1 := by
    rw [pBadSeries, PowerSeries.coeff_mk, pBadCoeff, Fin.sum_univ_two]; simp [pBadCoeff]
  have hb3 : PowerSeries.coeff 3 pBadSeries = 3 := by
    rw [pBadSeries, PowerSeries.coeff_mk, pBadCoeff, Fin.sum_univ_three]
    dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have h0 : pBadCoeff 0 = 1 := by rw [pBadCoeff]
    have h1 : pBadCoeff 1 = 1 := by simp [pBadCoeff]
    have h2 : pBadCoeff 2 = 1 := by simp [pBadCoeff]
    rw [show (2 - 0 : ℕ) = 2 from rfl, show (2 - 1 : ℕ) = 1 from rfl,
      show (2 - 2 : ℕ) = 0 from rfl, h0, h1, h2]
    norm_num
  rw [coeff_five_inv_chain hR hQ hb0 hb1 hb2 hb3]; norm_num

/-- Correct `x^5`-coefficient of `Q_1(-1, x)` is `35` (matching Table 1 at `d = 1, n = 5`). -/
theorem coeff_five_QSeriesAtNegOne_one : PowerSeries.coeff 5 (QSeriesAtNegOne 1) = 35 := by
  let P1 := PSeriesAtNegOne 1; let Q1 := QSeriesAtNegOne 1
  let R1 := Ring.inverse (1 - PowerSeries.X * P1)
  have hR : (1 - PowerSeries.X * P1) * R1 = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_sub_series (by simp))
  have hQ : (1 - PowerSeries.X * R1) * Q1 = 1 :=
    one_sub_inner_mul_QSeriesAtNegOne_pos (d := 1) (le_refl 1)
  have hP1 : P1 = 1 + PowerSeries.X * P1 ^ 2 - PowerSeries.X ^ 2 * P1 := by
    simpa using PSeriesAtNegOne_pos_eq (d := 1) (le_refl 1)
  have hp0 : PowerSeries.coeff 0 P1 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact constantCoeff_PSeriesAtNegOne 1
  have hp_succ : ∀ n : ℕ, PowerSeries.coeff (n + 1) P1 =
      (∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i P1 * PowerSeries.coeff (n - i) P1) -
        if n = 0 then 0 else PowerSeries.coeff (n - 1) P1 := fun n ↦ by
    have hc := congrArg (PowerSeries.coeff (n + 1)) hP1
    rw [map_sub, map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero n)), zero_add,
      PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        PowerSeries.coeff a P1 * PowerSeries.coeff b P1) n] at hc
    rcases n with _ | m
    · simpa [pow_two, mul_assoc] using hc
    · rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at hc
      simpa using hc
  have hp1 : PowerSeries.coeff 1 P1 = 1 := by
    rw [hp_succ 0, Finset.sum_range_one, hp0]; norm_num
  have hp2 : PowerSeries.coeff 2 P1 = 1 := by
    rw [hp_succ 1, Finset.sum_range_succ, Finset.sum_range_one, hp0, hp1]; norm_num
  have hp3 : PowerSeries.coeff 3 P1 = 2 := by
    rw [hp_succ 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hp0, hp1, hp2]; norm_num
  change PowerSeries.coeff 5 Q1 = 35
  rw [coeff_five_inv_chain hR hQ hp0 hp1 hp2 hp3]; norm_num

theorem card_dFishburn_avoids213_one_five :
    Fintype.card {π : Equiv.Perm (Fin 5) //
      IsDFishburn 1 π ∧ π.AvoidsPattern PatternPerm.perm213} = 35 := by
  have h := congrArg (PowerSeries.coeff 5) (ogf_dFishburn_avoids213 1)
  rw [PowerSeries.coeff_mk, coeff_five_QSeriesAtNegOne_one] at h
  exact Nat.cast_injective (R := ℚ) (by simpa using h)

theorem qBadSeries_ne_QSeriesAtNegOne_one : qBadSeries ≠ QSeriesAtNegOne 1 := by
  intro heq; have hc := congrArg (PowerSeries.coeff 5) heq
  rw [coeff_five_qBadSeries, coeff_five_QSeriesAtNegOne_one] at hc; norm_num at hc

/-! ### Pattern transport between $\hat{\mathcal{A}}_d$ and $\mathcal{F}_d$ (`mda.tex:3228-52`) -/

/-- Theorem 8.6 (`\label{transport-thm}`, `mda.tex:3228-3241`): the Burge transpose induces a
size-preserving bijection $\hat{\mathcal{A}}_{d, n}(B_\tau) \simeq \mathcal{F}_{d, n}(\tau)$ for
every $d, n \ge 0$ and classical pattern $\tau$. -/
noncomputable def dModAscentAvoidsEquiv (d n : ℕ) (τ : PatternPerm) :
    {γ : ModDAscentSeq d n // γ.1.AvoidsSet (Combinatorics.CayleyPerm.fishburnBasis τ)} ≃
      {π : Equiv.Perm (Fin n) // IsDFishburn d π ∧ π.AvoidsPattern τ} :=
  let S : Set (Combinatorics.CayleyPerm n) := {γ | IsModDAscentSeq d γ}
  have hS : Combinatorics.CayleyPerm.burgeTranspose '' S =
      {π : Equiv.Perm (Fin n) | IsDFishburn d π} := by
    rw [← imgDFishburn_def, imgDFishburn_eq_isDFishburn]
  let e1 : {γ : ModDAscentSeq d n //
      γ.1.AvoidsSet (Combinatorics.CayleyPerm.fishburnBasis τ)} ≃
      {α : Combinatorics.CayleyPerm n //
        α ∈ S ∧ α.AvoidsSet (Combinatorics.CayleyPerm.fishburnBasis τ)} :=
    { toFun := fun γ ↦ ⟨γ.1.1, γ.1.2, γ.2⟩
      invFun := fun α ↦ ⟨⟨α.1, α.2.1⟩, α.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  (e1.trans (Combinatorics.CayleyPerm.burgeTransposeAvoidsEquiv S
    (burgeTranspose_injective_modDAscentSeq d n) τ)).trans
    (Equiv.subtypeEquivRight fun π ↦ by rw [hS]; rfl)

@[simp, grind =] theorem coe_dModAscentAvoidsEquiv_apply (d n : ℕ) (τ : PatternPerm)
    (γ : {γ : ModDAscentSeq d n // γ.1.AvoidsSet (Combinatorics.CayleyPerm.fishburnBasis τ)}) :
    (dModAscentAvoidsEquiv d n τ γ : Equiv.Perm (Fin n)) = γ.1.1.burgeTranspose := by
  dsimp only [dModAscentAvoidsEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply]
  exact Combinatorics.CayleyPerm.val_burgeTransposeAvoidsEquiv_apply _ _ τ _

theorem card_dModAscent_avoids_eq (d n : ℕ) (τ : PatternPerm)
    [Fintype {γ : ModDAscentSeq d n //
      γ.1.AvoidsSet (Combinatorics.CayleyPerm.fishburnBasis τ)}] :
    Fintype.card {γ : ModDAscentSeq d n //
      γ.1.AvoidsSet (Combinatorics.CayleyPerm.fishburnBasis τ)} =
      Fintype.card {π : Equiv.Perm (Fin n) // IsDFishburn d π ∧ π.AvoidsPattern τ} :=
  Fintype.card_congr (dModAscentAvoidsEquiv d n τ)

theorem card_dModAscent_avoidsFinset_eq (d n : ℕ) (τ : PatternPerm) :
    Fintype.card {γ : ModDAscentSeq d n //
      ∀ p ∈ Combinatorics.CayleyPerm.fishburnBasisFinset τ, γ.1.Avoids p} =
      Fintype.card {π : Equiv.Perm (Fin n) // IsDFishburn d π ∧ π.AvoidsPattern τ} := by
  let e : {γ : ModDAscentSeq d n //
      ∀ p ∈ Combinatorics.CayleyPerm.fishburnBasisFinset τ, γ.1.Avoids p} ≃
      {γ : ModDAscentSeq d n // γ.1.AvoidsSet (Combinatorics.CayleyPerm.fishburnBasis τ)} :=
    Equiv.subtypeEquivRight fun γ ↦ by
      rw [Combinatorics.CayleyPerm.avoidsSet_iff]
      simp only [Combinatorics.CayleyPerm.mem_fishburnBasisFinset_iff]
  exact Fintype.card_congr (e.trans (dModAscentAvoidsEquiv d n τ))

/-- Specialization of `dModAscentAvoidsEquiv` to `τ = 213` via `B_{213} = {112, 213}`. -/
noncomputable def dModAscentAvoids213Equiv (d n : ℕ) :
    {γ : ModDAscentSeq d n //
      γ.1.Avoids Combinatorics.CayleyPerm.Pattern.pat112 ∧
      γ.1.Avoids Combinatorics.CayleyPerm.Pattern.pat213} ≃
      {π : Equiv.Perm (Fin n) //
        IsDFishburn d π ∧ π.AvoidsPattern PatternPerm.perm213} :=
  (Equiv.subtypeEquivRight fun γ ↦ by
    rw [Combinatorics.CayleyPerm.avoidsSet_iff,
      Combinatorics.CayleyPerm.fishburnBasis_perm213]
    simp).symm.trans (dModAscentAvoidsEquiv d n PatternPerm.perm213)

@[simp, grind =] theorem coe_dModAscentAvoids213Equiv_apply (d n : ℕ)
    (γ : {γ : ModDAscentSeq d n //
      γ.1.Avoids Combinatorics.CayleyPerm.Pattern.pat112 ∧
      γ.1.Avoids Combinatorics.CayleyPerm.Pattern.pat213}) :
    (dModAscentAvoids213Equiv d n γ : Equiv.Perm (Fin n)) = γ.1.1.burgeTranspose := by
  dsimp only [dModAscentAvoids213Equiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact coe_dModAscentAvoidsEquiv_apply d n PatternPerm.perm213 _

/-- Corollary (`mda.tex:3246-3252`): the ordinary generating function of `{112, 213}`-avoiding
modified $d$-ascent sequences equals `Q_d(-1, x)`. -/
theorem ogf_modDAscent_avoids112_213 (d : ℕ) :
    PowerSeries.mk (fun n ↦ (Fintype.card {γ : ModDAscentSeq d n //
      γ.1.Avoids Combinatorics.CayleyPerm.Pattern.pat112 ∧
      γ.1.Avoids Combinatorics.CayleyPerm.Pattern.pat213} : ℚ)) = QSeriesAtNegOne d := by
  rw [← ogf_dFishburn_avoids213 d]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    Fintype.card_congr (dModAscentAvoids213Equiv d n)]

end Papers.arxiv_2406_12610
