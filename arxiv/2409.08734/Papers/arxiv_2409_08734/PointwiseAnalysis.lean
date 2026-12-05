module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Wolf, Stefan Kindermann, Elena
   Resmerita, Luminita Vese, "Applications of multiscale hierarchical decomposition to blind
   deconvolution", arXiv:2409.08734, https://arxiv.org/abs/2409.08734. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08734.PointwiseCore

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise Complex Variational Analysis: Iterate Sequences, Symmetry, and Quintic Roots

This module continues `Papers/arxiv_2409_08734/PointwiseCore.lean`, formalizing in Lean with
standard axioms the iterative pointwise properties, conjugation symmetry, half-plane Hermitian
extension, unit-phase gauge invariance, and degree-5 critical polynomial characterization of
Wolf, Kindermann, Resmerita, and Vese, *Applications of multiscale hierarchical decomposition to
blind deconvolution* (`arXiv:2409.08734v1`, Section 3).

## Main declarations

* `pStarSeq`, `qStarSeq`, `pCumSeq`, `qCumSeq`: measurable pointwise iterate sequences and
  inductive invariants (`pointwiseIter_properties`, Theorem 3.5).
* `pointwiseObj_conj`, `isPointwiseMin_conj_iff`, `lexHalfPlane`, `hermitianExtendU`,
  `hermitianExtendK`, `isPointwiseMin_hermitianExtend`, `pointwiseObj_unit_phase`,
  `pointwiseObj_phase_psi`: conjugation symmetry (Lemma 3.6), half-plane Hermitian extension, and
  unit-phase gauge invariance.
* `repairedNextU`, `printedNextU`, `repairedQuintic`, `repairedQuinticPoly`, `printedQuintic`:
  repaired update formula and degree-$5$ critical polynomial characterization (eqs. (3.13)–(3.15)),
  with counterexamples for the printed formulas.

## Source correspondence

* Non-negative kernel increment selection (Section 3, Theorem 3.5):
  `pStarSeq`, `qStarSeq`, `pCumSeq`, `qCumSeq`, `measurable_pointwiseSeqs`,
  `pointwiseIter_properties`.
* Conjugation symmetry, real-valued extension, and $\psi$-phase remark (Section 3, Lemma 3.6,
  proof of Lemma 3.7, and Remark after eq. (3.15)): `pointwiseObj_conj`,
  `isPointwiseMin_conj_iff`, `hermitianExtendU`, `hermitianExtendK`,
  `isPointwiseMin_hermitianExtend`, `pointwiseObj_unit_phase`, `pointwiseObj_phase_psi`.
* Direct quintic polynomial root characterization (Section 3, eqs. (3.13)–(3.15)):
  `repairedNextU`, `repairedQuintic`, `repairedQuinticPoly`,
  `firstOrderOpt_iff_repairedQuintic_eq_zero`, `repairedQuintic_selectIncrementQ_eq_zero`,
  `pointwiseObj_selectIncrement_le_roots`.

## Formalization Notes

* In Lemma 3.7(ii) (`arXiv:2409.08734v1`, Section 3, p. 10), the statement writes
  $\mathrm{sgn}(\hat u_{n+1}) = \mathrm{sgn}(\hat f)$ (while its proof checks
  $\mathrm{sgn}(\hat U_n(x)) = \mathrm{sgn}(\hat f(x))$). Whenever $0 < |z| \le \sqrt{a_0 b_0}$,
  the optimal increment vanishes so $\mathrm{sgn}(p_n^*) = 0 \ne \mathrm{sgn}(z)$; see
  `burgerScherzerU_sgn_counterexample` in `PointwiseCore.lean`.
* In eq. (3.13) (`arXiv:2409.08734v1`, Section 3, p. 9), $\lambda_{n+1}\Delta^s$ is printed in
  place of $a_{n+1} = \lambda_{n+1}\Delta^r$; see `repairedNextU_eq_pOptimal_add` and
  `printedNextU_counterexample`.
* In eqs. (3.14)–(3.15) (`arXiv:2409.08734v1`, Section 3, p. 10), $a_n$ appears in the cubic and
  quadratic $(q + q_n)$ terms where $a_{n+1}$ is required; see
  `firstOrderOpt_iff_repairedQuintic_eq_zero` and `printedQuintic_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_08734

open MeasureTheory Set Filter Polynomial
open scoped ComplexConjugate

private def pointwiseCumIter (a b : ℕ → ℝ) (z : ℂ) : ℕ → ℂ × ℝ
  | 0 => (burgerScherzerU (a 0) (b 0) 1 z,
      Real.sqrt (posPart (Real.sqrt (a 0 / b 0) * ‖z‖ - a 0)))
  | n + 1 =>
      let pq := pointwiseCumIter a b z n
      let dq := selectIncrementQ (a (n + 1)) (b (n + 1)) pq.1 pq.2 z
      let dp := selectIncrementP (a (n + 1)) (b (n + 1)) pq.1 pq.2 z
      (dp + pq.1, dq + pq.2)

/-- Cumulative image Fourier iterate sequence $p_n = \sum_{i=0}^n p_i^*$. -/
def pCumSeq (a b : ℕ → ℝ) (z : ℂ) (n : ℕ) : ℂ := (pointwiseCumIter a b z n).1

/-- Cumulative real kernel Fourier iterate sequence $q_n = \sum_{i=0}^n q_i^*$. -/
def qCumSeq (a b : ℕ → ℝ) (z : ℂ) (n : ℕ) : ℝ := (pointwiseCumIter a b z n).2

/-- Pointwise image Fourier increment sequence $p_n^*$. -/
def pStarSeq (a b : ℕ → ℝ) (z : ℂ) : ℕ → ℂ
  | 0 => burgerScherzerU (a 0) (b 0) 1 z
  | n + 1 => selectIncrementP (a (n + 1)) (b (n + 1)) (pCumSeq a b z n) (qCumSeq a b z n) z

/-- Pointwise non-negative real kernel Fourier increment sequence $q_n^*$. -/
def qStarSeq (a b : ℕ → ℝ) (z : ℂ) : ℕ → ℝ
  | 0 => Real.sqrt (posPart (Real.sqrt (a 0 / b 0) * ‖z‖ - a 0))
  | n + 1 => selectIncrementQ (a (n + 1)) (b (n + 1)) (pCumSeq a b z n) (qCumSeq a b z n) z

@[simp, grind =]
theorem pCumSeq_zero (a b : ℕ → ℝ) (z : ℂ) : pCumSeq a b z 0 = pStarSeq a b z 0 := by rfl

@[simp, grind =]
theorem qCumSeq_zero (a b : ℕ → ℝ) (z : ℂ) : qCumSeq a b z 0 = qStarSeq a b z 0 := by rfl

@[simp, grind =]
theorem pCumSeq_succ (a b : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    pCumSeq a b z (n + 1) = pStarSeq a b z (n + 1) + pCumSeq a b z n := by rfl

@[simp, grind =]
theorem qCumSeq_succ (a b : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    qCumSeq a b z (n + 1) = qStarSeq a b z (n + 1) + qCumSeq a b z n := by rfl

theorem pCumSeq_eq_sum (a b : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    pCumSeq a b z n = ∑ i ∈ Finset.range (n + 1), pStarSeq a b z i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pCumSeq_succ, ih, add_comm]

theorem qCumSeq_eq_sum (a b : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    qCumSeq a b z n = ∑ i ∈ Finset.range (n + 1), qStarSeq a b z i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, qCumSeq_succ, ih, add_comm]

theorem qStarSeq_zero_coe (a b : ℕ → ℝ) (z : ℂ) :
    (qStarSeq a b z 0 : ℂ) = burgerScherzerK (a 0) (b 0) 1 z :=
  (burgerScherzerK_one_eq_ofReal (a 0) (b 0) z).symm

@[simp, grind =]
theorem pStarSeq_at_zero (a b : ℕ → ℝ) (n : ℕ) : pStarSeq a b 0 n = 0 := by
  have hpCum0 : ∀ k, pCumSeq a b 0 k = 0 := by
    intro k
    induction k with
    | zero => simp [pCumSeq, pointwiseCumIter, burgerScherzerU_def]
    | succ k ih => rw [pCumSeq_succ, ih, add_zero, pStarSeq, ih, selectIncrementP_zero_zero]
  cases n with
  | zero => simp [pStarSeq, burgerScherzerU_def]
  | succ n => rw [pStarSeq, hpCum0 n, selectIncrementP_zero_zero]

@[simp, grind =]
theorem pCumSeq_at_zero (a b : ℕ → ℝ) (n : ℕ) : pCumSeq a b 0 n = 0 := by
  rw [pCumSeq_eq_sum]; exact Finset.sum_eq_zero fun i _ => pStarSeq_at_zero a b i

@[simp, grind =]
theorem qStarSeq_at_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (n : ℕ) : qStarSeq a b 0 n = 0 := by
  cases n with
  | zero =>
    rw [qStarSeq, posPart_of_nonpos (by simp [(ha 0).le]), Real.sqrt_zero]
  | succ n =>
    rw [qStarSeq, pCumSeq_at_zero, selectIncrementQ_zero_zero]

@[simp, grind =]
theorem qCumSeq_at_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (n : ℕ) : qCumSeq a b 0 n = 0 := by
  rw [qCumSeq_eq_sum]; exact Finset.sum_eq_zero fun i _ => qStarSeq_at_zero a b ha i

theorem pCumSeq_conj_and_qCumSeq_conj (a b : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    pCumSeq a b (star z) n = star (pCumSeq a b z n) ∧
      qCumSeq a b (star z) n = qCumSeq a b z n := by
  induction n with
  | zero =>
    rw [pCumSeq_zero, qCumSeq_zero, pCumSeq_zero, qCumSeq_zero, pStarSeq, pStarSeq, qStarSeq,
      qStarSeq, burgerScherzerU_def, burgerScherzerU_def, star_one, one_mul, complexSgn_conj]
    simp
  | succ n ih =>
    rcases ih with ⟨ihp, ihq⟩
    rw [pCumSeq_succ, qCumSeq_succ, pCumSeq_succ, qCumSeq_succ, pStarSeq, pStarSeq, qStarSeq,
      qStarSeq, ihp, ihq, selectIncrementP_conj, selectIncrementQ_conj]
    simp

@[grind =]
theorem pCumSeq_conj (a b : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    pCumSeq a b (star z) n = star (pCumSeq a b z n) := (pCumSeq_conj_and_qCumSeq_conj a b z n).1

@[grind =]
theorem qCumSeq_conj (a b : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    qCumSeq a b (star z) n = qCumSeq a b z n := (pCumSeq_conj_and_qCumSeq_conj a b z n).2

@[grind =]
theorem pStarSeq_conj (a b : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    pStarSeq a b (star z) n = star (pStarSeq a b z n) := by
  cases n with
  | zero =>
    rw [pStarSeq, pStarSeq, burgerScherzerU_def, burgerScherzerU_def, star_one, one_mul,
      complexSgn_conj]
    simp
  | succ n => rw [pStarSeq, pStarSeq, pCumSeq_conj, qCumSeq_conj, selectIncrementP_conj]

@[grind =]
theorem qStarSeq_conj (a b : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    qStarSeq a b (star z) n = qStarSeq a b z n := by
  cases n with
  | zero => simp [qStarSeq]
  | succ n => rw [qStarSeq, qStarSeq, pCumSeq_conj, qCumSeq_conj, selectIncrementQ_conj]

/-- Joint Borel measurability of the $n$-th pointwise iterate sequences. -/
theorem measurable_pointwiseSeqs {X : Type*} [MeasurableSpace X] {a b : ℕ → X → ℝ} {z : X → ℂ}
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n)) (hz : Measurable z) (n : ℕ) :
    Measurable (fun x => pCumSeq (a · x) (b · x) (z x) n) ∧
      Measurable (fun x => qCumSeq (a · x) (b · x) (z x) n) ∧
      Measurable (fun x => pStarSeq (a · x) (b · x) (z x) n) ∧
      Measurable (fun x => qStarSeq (a · x) (b · x) (z x) n) := by
  induction n with
  | zero =>
    have mnorm : Measurable (fun x => ‖z x‖) := continuous_norm.measurable.comp hz
    have msq_u : Measurable (fun x =>
        Real.sqrt (posPart (Real.sqrt (b 0 x / a 0 x) * ‖z x‖ - b 0 x))) :=
      Real.continuous_sqrt.measurable.comp <| measurable_posPart.comp <|
        ((Real.continuous_sqrt.measurable.comp ((hb 0).div (ha 0))).mul mnorm).sub (hb 0)
    have mp0 : Measurable (fun x => burgerScherzerU (a 0 x) (b 0 x) 1 (z x)) := by
      simp only [burgerScherzerU_def]
      exact (measurable_complexSgn.comp (measurable_const.mul hz)).mul
        (Complex.continuous_ofReal.measurable.comp msq_u)
    have mq0 : Measurable (fun x =>
        Real.sqrt (posPart (Real.sqrt (a 0 x / b 0 x) * ‖z x‖ - a 0 x))) :=
      Real.continuous_sqrt.measurable.comp <| measurable_posPart.comp <|
        ((Real.continuous_sqrt.measurable.comp ((ha 0).div (hb 0))).mul mnorm).sub (ha 0)
    exact ⟨mp0, mq0, mp0, mq0⟩
  | succ n ih =>
    rcases ih with ⟨mpCum, mqCum, _, _⟩
    have mtuple : Measurable (fun x : X =>
        (a (n + 1) x, (b (n + 1) x, (pCumSeq (a · x) (b · x) (z x) n,
          (qCumSeq (a · x) (b · x) (z x) n, z x))))) :=
      (ha (n + 1)).prodMk ((hb (n + 1)).prodMk (mpCum.prodMk (mqCum.prodMk hz)))
    have mpStar := measurable_selectIncrementP.comp mtuple
    have mqStar := measurable_selectIncrementQ.comp mtuple
    exact ⟨mpStar.add mpCum, mqStar.add mqCum, mpStar, mqStar⟩

private theorem pOptimal_nonneg_coeff_and_bound {a b cPrev qPrev qStar normZ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hcPrev : 0 ≤ cPrev) (hqPrev : 0 ≤ qPrev) (hqStar : 0 ≤ qStar)
    (hnormZ : 0 ≤ normZ)
    (hopt : let qNext := qStar + qPrev
      let cNext := (a * cPrev + normZ * qNext) / (qNext ^ 2 + a)
      cNext * (cNext * qNext - normZ) + b * qStar = 0) :
    normZ * ((a * cPrev + normZ * (qStar + qPrev)) / ((qStar + qPrev) ^ 2 + a)) *
        (qStar + qPrev) ≤ normZ ^ 2 ∧
      0 ≤ ((qStar + qPrev) * (normZ - cPrev * (qStar + qPrev))) / ((qStar + qPrev) ^ 2 + a) := by
  dsimp only at hopt
  set qNext : ℝ := qStar + qPrev
  set den : ℝ := qNext ^ 2 + a
  set cNext : ℝ := (a * cPrev + normZ * qNext) / den
  have hden_pos : 0 < den := by positivity
  have hqNext_nonneg : 0 ≤ qNext := add_nonneg hqStar hqPrev
  have hcNext_nonneg : 0 ≤ cNext := div_nonneg (by positivity) hden_pos.le
  have hcNext_den : cNext * den = a * cPrev + normZ * qNext := div_mul_cancel₀ _ hden_pos.ne'
  have hprodNext : normZ * cNext * qNext ≤ normZ ^ 2 := by
    by_cases hc0 : cNext = 0
    · simp [hc0, sq_nonneg normZ]
    · have hcNext_pos : 0 < cNext := lt_of_le_of_ne hcNext_nonneg (Ne.symm hc0)
      have hnonpos : cNext * (cNext * qNext - normZ) ≤ 0 := by
        have hbq : 0 ≤ b * qStar := mul_nonneg hb.le hqStar
        linarith
      have hle : cNext * qNext ≤ normZ := by
        have hdiv : cNext * qNext - normZ ≤ 0 :=
          (mul_nonpos_iff.mp hnonpos).elim
            (fun h => h.2) (fun h => absurd h.1 (not_le_of_gt hcNext_pos))
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hle hnormZ]
  have hdiff_nonneg : 0 ≤ qNext * (normZ - cPrev * qNext) / den := by
    refine div_nonneg (mul_nonneg hqNext_nonneg ?_) hden_pos.le
    by_cases hc0 : cNext = 0
    · have hsum0 : a * cPrev + normZ * qNext = 0 := by rw [← hcNext_den, hc0, zero_mul]
      have hac0 : a * cPrev = 0 := by
        have h1 : 0 ≤ a * cPrev := mul_nonneg ha.le hcPrev
        have h2 : 0 ≤ normZ * qNext := mul_nonneg hnormZ hqNext_nonneg
        linarith
      have hcPrev0 : cPrev = 0 := (mul_eq_zero.mp hac0).resolve_left ha.ne'
      simp [hcPrev0, hnormZ]
    · have hcNext_pos : 0 < cNext := lt_of_le_of_ne hcNext_nonneg (Ne.symm hc0)
      have hrel : cNext * qNext - normZ = a * (cPrev * qNext - normZ) / den := by
        have hnum : (a * cPrev + normZ * qNext) * qNext - normZ * den =
            a * (cPrev * qNext - normZ) := by dsimp [den]; ring
        calc cNext * qNext - normZ
            = (cNext * den * qNext - normZ * den) / den := by field_simp [hden_pos.ne']
          _ = ((a * cPrev + normZ * qNext) * qNext - normZ * den) / den := by rw [hcNext_den]
          _ = a * (cPrev * qNext - normZ) / den := by rw [hnum]
      rw [hrel] at hopt
      have hscaled : a * cNext * (cPrev * qNext - normZ) + b * qStar * den = 0 := by
        have hmul := congrArg (· * den) hopt
        simp only [zero_mul, add_mul] at hmul
        have h1 : cNext * (a * (cPrev * qNext - normZ) / den) * den =
            a * cNext * (cPrev * qNext - normZ) := by field_simp [hden_pos.ne']
        rwa [h1] at hmul
      have hnonpos : a * cNext * (cPrev * qNext - normZ) ≤ 0 := by
        have hbq : 0 ≤ b * qStar * den := mul_nonneg (mul_nonneg hb.le hqStar) hden_pos.le
        linarith
      have hle : cPrev * qNext - normZ ≤ 0 :=
        (mul_nonpos_iff.mp hnonpos).elim
          (fun h => h.2) (fun h => absurd h.1 (not_le_of_gt (mul_pos ha hcNext_pos)))
      linarith
  exact ⟨hprodNext, hdiff_nonneg⟩

/-- Main inductive characterization of the canonical pointwise iterate sequence (Theorem 3.5). -/
theorem pointwiseIter_properties {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (z : ℂ) (n : ℕ) :
    (if n = 0 then
        IsPointwiseMin (a 0) (b 0) 0 0 z (pStarSeq a b z 0) (qStarSeq a b z 0 : ℂ)
      else
        IsPointwiseMin (a n) (b n) (pCumSeq a b z (n - 1)) (qCumSeq a b z (n - 1) : ℂ) z
          (pStarSeq a b z n) (qStarSeq a b z n : ℂ)) ∧
      0 ≤ qStarSeq a b z n ∧
      0 ≤ qCumSeq a b z n ∧
      star z * pCumSeq a b z n = z * star (pCumSeq a b z n) ∧
      (star z * pCumSeq a b z n).im = 0 ∧
      0 ≤ (star z * pCumSeq a b z n).re ∧
      (star z * pCumSeq a b z n * (qCumSeq a b z n : ℂ)).im = 0 ∧
      (star z * pCumSeq a b z n * (qCumSeq a b z n : ℂ)).re ≤ ‖z‖ ^ 2 ∧
      (∃ c : ℝ, 0 ≤ c ∧ pCumSeq a b z n = (c : ℂ) * complexSgn z) ∧
      (∃ d : ℝ, 0 ≤ d ∧ pStarSeq a b z n = (d : ℂ) * complexSgn z) := by
  induction n with
  | zero =>
    have hmin0 : IsPointwiseMin (a 0) (b 0) 0 0 z (pStarSeq a b z 0) (qStarSeq a b z 0 : ℂ) := by
      rw [pStarSeq, qStarSeq_zero_coe]
      exact isPointwiseMin_burgerScherzer (ha 0) (hb 0) one_ne_zero z
    have hq0 : 0 ≤ qStarSeq a b z 0 := Real.sqrt_nonneg _
    have him0 : (star z * pCumSeq a b z 0).im = 0 := star_mul_burgerScherzerU_one_im (a 0) (b 0) z
    have hre0 : 0 ≤ (star z * pCumSeq a b z 0).re :=
      star_mul_burgerScherzerU_one_re_nonneg (a 0) (b 0) z
    have hsymm0 : star z * pCumSeq a b z 0 = z * star (pCumSeq a b z 0) := by
      apply Complex.ext
      · simp [Complex.mul_re]
      · simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im] at him0 ⊢
        linarith
    obtain ⟨him_prod0, hre_prod0⟩ := star_mul_burgerScherzerU_mul_K_one (ha 0) (hb 0) z
    rw [← qStarSeq_zero_coe] at him_prod0 hre_prod0
    have hphase0 : ∃ c : ℝ, 0 ≤ c ∧ pCumSeq a b z 0 = (c : ℂ) * complexSgn z := by
      have hsgn0 : complexSgn (pCumSeq a b z 0) =
          if Real.sqrt (a 0 * b 0) < ‖z‖ then complexSgn z else 0 :=
        complexSgn_burgerScherzerU_one (ha 0) (hb 0) z
      by_cases hlt : Real.sqrt (a 0 * b 0) < ‖z‖
      · refine ⟨‖pCumSeq a b z 0‖, norm_nonneg _, ?_⟩
        calc pCumSeq a b z 0
            = (‖pCumSeq a b z 0‖ : ℂ) * complexSgn (pCumSeq a b z 0) :=
                (norm_mul_complexSgn _).symm
          _ = (‖pCumSeq a b z 0‖ : ℂ) * complexSgn z := by rw [hsgn0, ite_eq_left hlt]
      · refine ⟨0, le_rfl, ?_⟩
        calc pCumSeq a b z 0
            = (‖pCumSeq a b z 0‖ : ℂ) * complexSgn (pCumSeq a b z 0) :=
                (norm_mul_complexSgn _).symm
          _ = (0 : ℂ) * complexSgn z := by rw [hsgn0, ite_eq_right hlt]; simp
    exact ⟨by simp [hmin0], hq0, hq0, hsymm0, him0, hre0, him_prod0, hre_prod0, hphase0, hphase0⟩
  | succ n ih =>
    rcases ih with ⟨_, _, hqCum_n, _, him_n, hre_n, _, hprod_n, ⟨c_n, hc_n, hpCum_n⟩, _⟩
    have hz0_n : z = 0 → pCumSeq a b z n = 0 := fun hz0 => by simp [hz0]
    have hprod_n' : (star z * pCumSeq a b z n).re * qCumSeq a b z n ≤ ‖z‖ ^ 2 := by
      have heq : (star z * pCumSeq a b z n * (qCumSeq a b z n : ℂ)).re =
          (star z * pCumSeq a b z n).re * qCumSeq a b z n := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      linarith
    have hmin_succ : IsPointwiseMin (a (n + 1)) (b (n + 1))
        (pCumSeq a b z n) (qCumSeq a b z n : ℂ) z
        (pStarSeq a b z (n + 1)) (qStarSeq a b z (n + 1) : ℂ) :=
      isPointwiseMin_selectIncrement (ha (n + 1)) (hb (n + 1)) hqCum_n hz0_n him_n hre_n hprod_n'
    have hqStar_succ : 0 ≤ qStarSeq a b z (n + 1) := selectIncrementQ_nonneg _ _ _ _ _
    have hqCum_succ : 0 ≤ qCumSeq a b z (n + 1) := add_nonneg hqStar_succ hqCum_n
    set qStar := qStarSeq a b z (n + 1)
    set qNext := qCumSeq a b z (n + 1)
    set den := qNext ^ 2 + a (n + 1)
    have hden_pos : 0 < den := add_pos_of_nonneg_of_pos (sq_nonneg _) (ha (n + 1))
    have hopt_succ := firstOrderOpt_of_isPointwiseMin hmin_succ
    have hpStar_eq : pStarSeq a b z (n + 1) =
        pOptimal (a (n + 1)) (pCumSeq a b z n) (qCumSeq a b z n : ℂ) z (qStar : ℂ) :=
      (firstOrderOptP_iff_eq_pOptimal (ha (n + 1)) _ _ _ _ _).mp hopt_succ.1
    set c_eff : ℝ := if z = 0 then 0 else c_n
    have hc_eff_nonneg : 0 ≤ c_eff := by
      by_cases hz : z = 0 <;> simp [c_eff, hz, hc_n]
    have hpCum_eff : pCumSeq a b z n = (c_eff : ℂ) * complexSgn z := by
      by_cases hz : z = 0 <;> simp [c_eff, hz, hpCum_n]
    have hqNext_eq : qNext = qStar + qCumSeq a b z n := qCumSeq_succ a b z n
    have hnorm_qNext : ‖(qNext : ℂ)‖ ^ 2 + a (n + 1) = den := by
      simp [den, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hqNext_coe : (qStar : ℂ) + (qCumSeq a b z n : ℂ) = (qNext : ℂ) := by
      push_cast [hqNext_eq]; rfl
    have hz_mul_qNext : z * star (qNext : ℂ) = ((‖z‖ * qNext : ℝ) : ℂ) * complexSgn z := by
      calc z * star (qNext : ℂ)
          = ((‖z‖ : ℂ) * complexSgn z) * (qNext : ℂ) := by
              rw [norm_mul_complexSgn z, Complex.star_def, Complex.conj_ofReal]
        _ = ((‖z‖ * qNext : ℝ) : ℂ) * complexSgn z := by push_cast; ring
    have hpCum_succ_formula : pCumSeq a b z (n + 1) =
        (((a (n + 1) * c_eff + ‖z‖ * qNext) / den : ℝ) : ℂ) * complexSgn z := by
      rw [pCumSeq_succ, hpStar_eq, pOptimal_add_prev, hqNext_coe, hnorm_qNext, hpCum_eff,
        hz_mul_qNext]
      push_cast; ring
    have hpStar_succ_formula : pStarSeq a b z (n + 1) =
        (((qNext * (‖z‖ - c_eff * qNext)) / den : ℝ) : ℂ) * complexSgn z := by
      rw [hpStar_eq, pOptimal_def, hqNext_coe, hnorm_qNext, hpCum_eff, hz_mul_qNext]
      have hden_c : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
      calc (((a (n + 1) : ℂ) * ((c_eff : ℂ) * complexSgn z) +
              ((‖z‖ * qNext : ℝ) : ℂ) * complexSgn z) / (den : ℂ) -
            (c_eff : ℂ) * complexSgn z)
          = (((a (n + 1) : ℂ) * (c_eff : ℂ) + ((‖z‖ * qNext : ℝ) : ℂ) -
                (c_eff : ℂ) * (den : ℂ)) / (den : ℂ)) * complexSgn z := by
              field_simp [hden_c]
        _ = (((qNext * (‖z‖ - c_eff * qNext)) / den : ℝ) : ℂ) * complexSgn z := by
              push_cast [den]; ring
    set cNext : ℝ := (a (n + 1) * c_eff + ‖z‖ * qNext) / den
    have hcNext_nonneg : 0 ≤ cNext :=
      div_nonneg (add_nonneg (mul_nonneg (ha (n + 1)).le hc_eff_nonneg)
        (mul_nonneg (norm_nonneg z) hqCum_succ)) hden_pos.le
    have hstar_pCum_succ : star z * pCumSeq a b z (n + 1) = ((‖z‖ * cNext : ℝ) : ℂ) := by
      rw [hpCum_succ_formula, mul_comm (cNext : ℂ) (complexSgn z), ← mul_assoc,
        star_mul_complexSgn]
      push_cast; ring
    have him_succ : (star z * pCumSeq a b z (n + 1)).im = 0 := by
      rw [hstar_pCum_succ]; exact Complex.ofReal_im _
    have hre_succ : 0 ≤ (star z * pCumSeq a b z (n + 1)).re := by
      rw [hstar_pCum_succ, Complex.ofReal_re]; positivity
    have hsymm_succ : star z * pCumSeq a b z (n + 1) = z * star (pCumSeq a b z (n + 1)) := by
      apply Complex.ext
      · simp [Complex.mul_re]; ring
      · simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im] at him_succ ⊢
        linarith
    have him_prod_succ :
        (star z * pCumSeq a b z (n + 1) * (qCumSeq a b z (n + 1) : ℂ)).im = 0 := by
      rw [hstar_pCum_succ, ← Complex.ofReal_mul]; exact Complex.ofReal_im _
    have hoptQ := hopt_succ.2
    have hopt_real : cNext * (cNext * qNext - ‖z‖) + b (n + 1) * qStar = 0 := by
      by_cases hz : z = 0
      · have hq0 : qStar = 0 := by
          simp [hz, qStar, qStarSeq, pCumSeq_at_zero, selectIncrementQ_zero_zero]
        simp [hz, c_eff, cNext, hq0]
      · have hadd_eq : pStarSeq a b z (n + 1) + pCumSeq a b z n = pCumSeq a b z (n + 1) :=
          (pCumSeq_succ a b z n).symm
        rw [hadd_eq, hqNext_coe, hpCum_succ_formula] at hoptQ
        have hsz : star (complexSgn z) * z = (‖z‖ : ℂ) := by
          calc star (complexSgn z) * z
              = star (complexSgn z) * ((‖z‖ : ℂ) * complexSgn z) := by
                  rw [norm_mul_complexSgn z]
            _ = (‖z‖ : ℂ) * (star (complexSgn z) * complexSgn z) := by ring
            _ = (‖z‖ : ℂ) := by rw [star_complexSgn_mul_self hz, mul_one]
        have h1 :
            star ((cNext : ℂ) * complexSgn z) * ((cNext : ℂ) * complexSgn z * (qNext : ℂ) - z) +
              (b (n + 1) : ℂ) * (qStar : ℂ) =
              ((cNext ^ 2 * qNext - cNext * ‖z‖ + b (n + 1) * qStar : ℝ) : ℂ) := by
          simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
          have hsc : (starRingEnd ℂ) (complexSgn z) * complexSgn z = 1 :=
            star_complexSgn_mul_self hz
          have hsz' : (starRingEnd ℂ) (complexSgn z) * z = (‖z‖ : ℂ) := hsz
          calc (starRingEnd ℂ) (complexSgn z) * (cNext : ℂ) *
                ((cNext : ℂ) * complexSgn z * (qNext : ℂ) - z) +
              (b (n + 1) : ℂ) * (qStar : ℂ)
              = (cNext : ℂ) ^ 2 * (qNext : ℂ) * ((starRingEnd ℂ) (complexSgn z) * complexSgn z) -
                  (cNext : ℂ) * ((starRingEnd ℂ) (complexSgn z) * z) +
                  (b (n + 1) : ℂ) * (qStar : ℂ) := by ring
            _ = _ := by rw [hsc, hsz', mul_one]; push_cast; ring
        rw [h1, Complex.ofReal_eq_zero] at hoptQ
        linear_combination hoptQ
    obtain ⟨hprod_real, hd_nonneg⟩ := pOptimal_nonneg_coeff_and_bound (ha (n + 1)) (hb (n + 1))
      hc_eff_nonneg hqCum_n hqStar_succ (norm_nonneg z) (by
        have hopt_sub :
            let qNext' := qStar + qCumSeq a b z n
            let cNext' := (a (n + 1) * c_eff + ‖z‖ * qNext') / (qNext' ^ 2 + a (n + 1))
            cNext' * (cNext' * qNext' - ‖z‖) + b (n + 1) * qStar = 0 := by
          simpa [qNext, cNext, den, hqNext_eq] using hopt_real
        exact hopt_sub)
    have hre_prod_succ :
        (star z * pCumSeq a b z (n + 1) * (qCumSeq a b z (n + 1) : ℂ)).re ≤ ‖z‖ ^ 2 := by
      rw [hstar_pCum_succ, ← Complex.ofReal_mul, Complex.ofReal_re]
      simpa [cNext, qNext, den, hqNext_eq] using hprod_real
    have hd_nonneg' : 0 ≤ (qNext * (‖z‖ - c_eff * qNext)) / den := by
      simpa [qNext, den, hqNext_eq] using hd_nonneg
    refine ⟨by simp [hmin_succ], hqStar_succ, hqCum_succ, hsymm_succ, him_succ, hre_succ,
      him_prod_succ, hre_prod_succ, ⟨cNext, hcNext_nonneg, hpCum_succ_formula⟩,
      ⟨(qNext * (‖z‖ - c_eff * qNext)) / den, hd_nonneg', hpStar_succ_formula⟩⟩

/-! ### 4. Pointwise conjugation symmetry, half-plane extension, and phase-$\psi$ invariance -/

/-- Conjugation symmetry of `pointwiseObj`. -/
theorem pointwiseObj_conj (a b : ℝ) (pPrev qPrev z p q : ℂ) :
    pointwiseObj a b (star pPrev) (star qPrev) (star z) (star p) (star q) =
      pointwiseObj a b pPrev qPrev z p q := by
  have hres : (star p + star pPrev) * (star q + star qPrev) - star z =
      star ((p + pPrev) * (q + qPrev) - z) := by simp
  rw [pointwiseObj_def, pointwiseObj_def, hres, norm_star, norm_star, norm_star]

/-- Conjugation invariance of `IsPointwiseMin`. -/
theorem isPointwiseMin_conj_iff (a b : ℝ) (pPrev qPrev z pStar qStar : ℂ) :
    IsPointwiseMin a b (star pPrev) (star qPrev) (star z) (star pStar) (star qStar) ↔
      IsPointwiseMin a b pPrev qPrev z pStar qStar := by
  rw [isPointwiseMin_def, isPointwiseMin_def]
  constructor
  · intro h p q
    have h' := h (star p) (star q)
    rwa [pointwiseObj_conj, pointwiseObj_conj] at h'
  · intro h p q
    have h' := h (star p) (star q)
    rw [← pointwiseObj_conj a b pPrev qPrev z pStar qStar,
      ← pointwiseObj_conj a b pPrev qPrev z (star p) (star q), star_star, star_star] at h'
    exact h'

/-- Lexicographic non-negative half-plane $H_+ \subset \mathbb{R}^2$. -/
def lexHalfPlane : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∨ (x 0 = 0 ∧ 0 ≤ x 1)}

theorem measurableSet_lexHalfPlane : MeasurableSet lexHalfPlane :=
  (isOpen_lt continuous_const (continuous_apply 0)).measurableSet.union
    ((isClosed_eq (continuous_apply 0) continuous_const).measurableSet.inter
      (isClosed_le continuous_const (continuous_apply 1)).measurableSet)

/-- Hermitian-conjugate extension of an image Fourier function from `lexHalfPlane` to
$\mathbb{R}^2$. -/
def hermitianExtendU (u : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  by classical exact if x ∈ lexHalfPlane then u x else star (u (-x))

/-- Hermitian-conjugate extension of a kernel Fourier function from `lexHalfPlane` to
$\mathbb{R}^2$. -/
def hermitianExtendK (k : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) : ℂ :=
  by classical exact if x ∈ lexHalfPlane then k x else star (k (-x))

private theorem neg_mem_lexHalfPlane_iff {x : Fin 2 → ℝ} (hx0 : x ≠ 0) :
    (-x) ∉ lexHalfPlane ↔ x ∈ lexHalfPlane := by
  simp only [lexHalfPlane, Set.mem_ofPred_eq, Pi.neg_apply, not_or, not_lt, not_and]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_or_eq_of_le h1 with hneg | heq
    · exact Or.inl (by linarith)
    · have hx1_pos : ¬ (0 ≤ -x 1) := h2 (by linarith)
      exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (hx_pos | ⟨hx_eq, hx_ge⟩)
    · exact ⟨by linarith, fun h => by linarith⟩
    · have hx1_pos : 0 < x 1 := by
        rcases lt_or_eq_of_le hx_ge with hpos | heq
        · exact hpos
        · exfalso; apply hx0; ext i; fin_cases i <;> [exact hx_eq; exact heq.symm]
      exact ⟨by linarith, fun _ => by linarith⟩

theorem hermitianExtendU_hermitian (u : (Fin 2 → ℝ) → ℂ) (hzero : (u 0).im = 0) (x : Fin 2 → ℝ) :
    hermitianExtendU u (-x) = star (hermitianExtendU u x) := by
  classical
  by_cases hx0 : x = 0
  · subst hx0
    have h0 : (0 : Fin 2 → ℝ) ∈ lexHalfPlane := Or.inr ⟨rfl, le_rfl⟩
    simp only [hermitianExtendU, neg_zero, h0, ↓reduceIte]
    exact Complex.ext rfl (by simp [hzero])
  · by_cases hx : x ∈ lexHalfPlane
    · have hnx : (-x) ∉ lexHalfPlane := (neg_mem_lexHalfPlane_iff hx0).mpr hx
      simp [hermitianExtendU, hx, hnx]
    · have hnx : (-x) ∈ lexHalfPlane := by
        by_contra h
        exact hx ((neg_mem_lexHalfPlane_iff hx0).mp h)
      simp [hermitianExtendU, hx, hnx]

theorem measurable_hermitianExtendU {u : (Fin 2 → ℝ) → ℂ} (hu : Measurable u) :
    Measurable (hermitianExtendU u) := by
  classical
  exact Measurable.ite measurableSet_lexHalfPlane hu
    (continuous_star.measurable.comp (hu.comp measurable_neg))

theorem isPointwiseMin_hermitianExtend {a b : (Fin 2 → ℝ) → ℝ}
    (ha_even : ∀ x, a (-x) = a x) (hb_even : ∀ x, b (-x) = b x)
    {pPrev qPrev z u k : (Fin 2 → ℝ) → ℂ}
    (hp_herm : ∀ x, pPrev (-x) = star (pPrev x))
    (hq_herm : ∀ x, qPrev (-x) = star (qPrev x))
    (hz_herm : ∀ x, z (-x) = star (z x))
    (hmin : ∀ x ∈ lexHalfPlane,
      IsPointwiseMin (a x) (b x) (pPrev x) (qPrev x) (z x) (u x) (k x))
    (x : Fin 2 → ℝ) :
    IsPointwiseMin (a x) (b x) (pPrev x) (qPrev x) (z x)
      (hermitianExtendU u x) (hermitianExtendK k x) := by
  classical
  by_cases hx : x ∈ lexHalfPlane
  · simpa [hermitianExtendU, hermitianExtendK, hx] using hmin x hx
  · have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ Or.inr ⟨rfl, le_rfl⟩)
    have hnx : (-x) ∈ lexHalfPlane := by
      by_contra h; exact hx ((neg_mem_lexHalfPlane_iff hx0).mp h)
    have hu_eq : hermitianExtendU u x = star (u (-x)) := by simp [hermitianExtendU, hx]
    have hk_eq : hermitianExtendK k x = star (k (-x)) := by simp [hermitianExtendK, hx]
    rw [hu_eq, hk_eq]
    have hmin_neg := hmin (-x) hnx
    rw [← isPointwiseMin_conj_iff] at hmin_neg
    have hpe : star (pPrev (-x)) = pPrev x := by rw [hp_herm x, star_star]
    have hqe : star (qPrev (-x)) = qPrev x := by rw [hq_herm x, star_star]
    have hze : star (z (-x)) = z x := by rw [hz_herm x, star_star]
    simpa only [ha_even x, hb_even x, hpe, hqe, hze] using hmin_neg

/-- Unit-modulus gauge invariance of `pointwiseObj`. -/
theorem pointwiseObj_unit_phase (a b : ℝ) (pPrev qPrev z p q ω : ℂ) (hω : ‖ω‖ = 1) :
    pointwiseObj a b (star ω * pPrev) (ω * qPrev) z (star ω * p) (ω * q) =
      pointwiseObj a b pPrev qPrev z p q := by
  have hω_mul : star ω * ω = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hω]; norm_num
  have hprod : (star ω * p + star ω * pPrev) * (ω * q + ω * qPrev) =
      (p + pPrev) * (q + qPrev) := by
    calc (star ω * p + star ω * pPrev) * (ω * q + ω * qPrev)
        = (star ω * ω) * ((p + pPrev) * (q + qPrev)) := by ring
      _ = (p + pPrev) * (q + qPrev) := by rw [hω_mul, one_mul]
  rw [pointwiseObj_def, pointwiseObj_def, hprod, norm_mul, norm_mul, norm_star, hω,
    one_mul, one_mul]

/-- Specialization of unit-phase gauge invariance to the Burger–Scherzer phase factor
$\psi \ne 0$. -/
theorem pointwiseObj_phase_psi (a b : ℝ) (pPrev qPrev p q : ℝ) {ψ : ℂ} (hψ : ψ ≠ 0) (z : ℂ) :
    pointwiseObj a b
        (complexSgn (star ψ * z) * (pPrev : ℂ)) (complexSgn ψ * (qPrev : ℂ)) z
        (complexSgn (star ψ * z) * (p : ℂ)) (complexSgn ψ * (q : ℂ)) =
      pointwiseObj a b
        (complexSgn z * (pPrev : ℂ)) (qPrev : ℂ) z
        (complexSgn z * (p : ℂ)) (q : ℂ) := by
  set ω : ℂ := complexSgn ψ
  have hω : ‖ω‖ = 1 := norm_complexSgn_of_ne_zero hψ
  have hsgn_eq : complexSgn (star ψ * z) = star ω * complexSgn z := by
    rw [complexSgn_mul, complexSgn_conj]
  have h := pointwiseObj_unit_phase a b (complexSgn z * (pPrev : ℂ)) (qPrev : ℂ) z
    (complexSgn z * (p : ℂ)) (q : ℂ) ω hω
  have h1 : star ω * (complexSgn z * (pPrev : ℂ)) = complexSgn (star ψ * z) * (pPrev : ℂ) := by
    rw [hsgn_eq, mul_assoc]
  have h2 : star ω * (complexSgn z * (p : ℂ)) = complexSgn (star ψ * z) * (p : ℂ) := by
    rw [hsgn_eq, mul_assoc]
  rwa [h1, h2] at h

/-! ### 5. Repaired update formula, quintic polynomial optimality, and errata counterexamples -/

/-- Repaired pointwise cumulative image update formula using weight
$a_{n+1} = \lambda_{n+1}\Delta^r$ (fixing the $\lambda_{n+1}\Delta^s$ exponent typo in printed
eq. (3.13)). -/
def repairedNextU (lam r Delta : ℝ) (pPrev qNext z : ℂ) : ℂ :=
  (((lam * Delta ^ r : ℝ) : ℂ) * pPrev + z * star qNext) /
    ((‖qNext‖ ^ 2 + lam * Delta ^ r : ℝ) : ℂ)

/-- Printed eq. (3.13) cumulative image update formula using $\lambda_{n+1}\Delta^s$. -/
def printedNextU (lam s Delta : ℝ) (pPrev qNext z : ℂ) : ℂ :=
  (((lam * Delta ^ s : ℝ) : ℂ) * pPrev + z * star qNext) /
    ((‖qNext‖ ^ 2 + lam * Delta ^ s : ℝ) : ℂ)

theorem repairedNextU_eq_pOptimal_add (lam r Delta : ℝ) (pPrev qPrev z q : ℂ) :
    repairedNextU lam r Delta pPrev (q + qPrev) z =
      pOptimal (lam * Delta ^ r) pPrev qPrev z q + pPrev := by
  rw [repairedNextU, pOptimal_add_prev]

/-- Concrete counterexample showing `printedNextU` fails eq. (3.9) at a global minimizer. -/
theorem printedNextU_counterexample :
    ∃ (lam mu r s Delta : ℝ) (z : ℂ),
      0 < lam ∧ 0 < mu ∧ 1 < Delta ∧ r ≠ s ∧
        let a := lam * Delta ^ r
        let b := mu * Delta ^ s
        let qStar := selectIncrementQ a b 0 0 z
        let pPrinted := printedNextU lam s Delta 0 (qStar : ℂ) z
        star (qStar : ℂ) * (pPrinted * (qStar : ℂ) - z) + (a : ℂ) * pPrinted ≠ 0 := by
  refine ⟨1, 1, 1, 0, 4, 10, one_pos, one_pos, by norm_num, one_ne_zero, ?_⟩
  dsimp only
  have ha : (1 : ℝ) * (4 : ℝ) ^ (1 : ℝ) = 4 := by norm_num
  have hb : (1 : ℝ) * (4 : ℝ) ^ (0 : ℝ) = 1 := by norm_num
  rw [ha, hb]
  have hq4 : selectIncrementQ 4 1 0 0 10 = 4 := by
    have hmin4 : ∀ s : ℝ, 0 ≤ s →
        reducedPointwiseObj 4 1 0 0 10 (4 : ℂ) ≤ reducedPointwiseObj 4 1 0 0 10 (s : ℂ) := by
      intro s _
      simp only [reducedPointwiseObj_def, Complex.ofReal_zero, add_zero, zero_mul, zero_sub,
        norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_ofNat]
      have hd : 0 < s ^ 2 + 4 := by positivity
      have hdiff : 4 / (s ^ 2 + 4) * 10 ^ 2 + 1 * s ^ 2 -
          (4 / ((4 : ℝ) ^ 2 + 4) * 10 ^ 2 + 1 * (4 : ℝ) ^ 2) =
          (s ^ 2 - 16) ^ 2 / (s ^ 2 + 4) := by field_simp [hd.ne']; ring
      have hsq : 0 ≤ (s ^ 2 - 16) ^ 2 / (s ^ 2 + 4) := div_nonneg (sq_nonneg _) hd.le
      linarith
    have hle4 := selectIncrementQ_le_of_isMin (by norm_num) one_pos (by norm_num) hmin4
    have hge4 : 4 ≤ selectIncrementQ 4 1 0 0 10 := by
      set q := selectIncrementQ 4 1 0 0 10
      have hq_min := reducedPointwiseObj_selectIncrementQ_le (a := 4) (b := 1) (pPrev := 0)
        (qPrev := 0) (z := 10) (by norm_num) (by norm_num) (s := 4) (by norm_num)
      simp only [reducedPointwiseObj_def, Complex.ofReal_zero, add_zero, zero_mul, zero_sub,
        norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hq_min
      have h10 : ‖(10 : ℂ)‖ = 10 := by norm_num
      rw [h10] at hq_min
      have hd : 0 < q ^ 2 + 4 := by positivity
      have hq_nonneg := selectIncrementQ_nonneg 4 1 0 0 10
      have hdiff : 4 / (q ^ 2 + 4) * 10 ^ 2 + 1 * q ^ 2 -
          (4 / ((4 : ℝ) ^ 2 + 4) * 10 ^ 2 + 1 * (4 : ℝ) ^ 2) =
          (q ^ 2 - 16) ^ 2 / (q ^ 2 + 4) := by field_simp [hd.ne']; ring
      have hle0 : (q ^ 2 - 16) ^ 2 / (q ^ 2 + 4) ≤ 0 := by linarith
      have hnum : (q ^ 2 - 16) ^ 2 ≤ 0 := (div_nonpos_iff.mp hle0).elim
        (fun h => absurd h.2 hd.not_ge) (fun h => h.1)
      have hq2 : q ^ 2 = 16 := by nlinarith [sq_nonneg (q ^ 2 - 16)]
      nlinarith
    exact le_antisymm hle4 hge4
  rw [hq4]
  simp only [printedNextU]
  norm_num

/-- Repaired real quintic polynomial expression (with $a_{n+1}$ throughout) in $s = q + q_n$. -/
def repairedQuintic (a b qPrev normP2 normZ2 reZP q : ℝ) : ℝ :=
  let s := q + qPrev
  b * s ^ 5 - b * qPrev * s ^ 4 + 2 * a * b * s ^ 3 +
    (a * reZP - 2 * a * b * qPrev) * s ^ 2 +
    (a ^ 2 * normP2 - a * normZ2 + a ^ 2 * b) * s -
    a ^ 2 * (reZP + b * qPrev)

/-- Repaired degree-$\le 5$ real polynomial $P(s)$ in $s = q + q_n$. -/
def repairedQuinticPoly (a b qPrev normP2 normZ2 reZP : ℝ) : ℝ[X] :=
  C b * X ^ 5 + C (-b * qPrev) * X ^ 4 + C (2 * a * b) * X ^ 3 +
    C (a * reZP - 2 * a * b * qPrev) * X ^ 2 +
    C (a ^ 2 * normP2 - a * normZ2 + a ^ 2 * b) * X +
    C (-a ^ 2 * (reZP + b * qPrev))

theorem eval_repairedQuinticPoly (a b qPrev normP2 normZ2 reZP q : ℝ) :
    (repairedQuinticPoly a b qPrev normP2 normZ2 reZP).eval (q + qPrev) =
      repairedQuintic a b qPrev normP2 normZ2 reZP q := by
  simp only [repairedQuinticPoly, repairedQuintic, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

theorem natDegree_repairedQuinticPoly_le (a b qPrev normP2 normZ2 reZP : ℝ) :
    (repairedQuinticPoly a b qPrev normP2 normZ2 reZP).natDegree ≤ 5 := by
  unfold repairedQuinticPoly; compute_degree!

theorem natDegree_repairedQuinticPoly_eq {a b : ℝ} (hb : b ≠ 0) (qPrev normP2 normZ2 reZP : ℝ) :
    (repairedQuinticPoly a b qPrev normP2 normZ2 reZP).natDegree = 5 := by
  unfold repairedQuinticPoly
  have h5 : (C b * X ^ 5 + C (-b * qPrev) * X ^ 4 + C (2 * a * b) * X ^ 3 +
      C (a * reZP - 2 * a * b * qPrev) * X ^ 2 +
      C (a ^ 2 * normP2 - a * normZ2 + a ^ 2 * b) * X +
      C (-a ^ 2 * (reZP + b * qPrev))).coeff 5 = b := by
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  exact le_antisymm (natDegree_repairedQuinticPoly_le a b qPrev normP2 normZ2 reZP)
    (le_natDegree_of_ne_zero (h5.symm ▸ hb))

theorem repairedQuintic_eq_cleared (a b qPrev normP2 normZ2 reZP q : ℝ) :
    repairedQuintic a b qPrev normP2 normZ2 reZP q =
      (a ^ 2 * normP2 + 2 * a * reZP * (q + qPrev) + normZ2 * (q + qPrev) ^ 2) * (q + qPrev) -
        (a * reZP + normZ2 * (q + qPrev)) * ((q + qPrev) ^ 2 + a) +
        b * q * ((q + qPrev) ^ 2 + a) ^ 2 := by
  simp only [repairedQuintic]; ring

/-- Printed eq. (3.15) quintic polynomial mixing $a_n$ into the degree-3 and degree-2 terms. -/
def printedQuintic (aPrev a b qPrev normP2 normZ2 reZP q : ℝ) : ℝ :=
  let s := q + qPrev
  b * s ^ 5 - b * qPrev * s ^ 4 + 2 * aPrev * b * s ^ 3 +
    (2 * a * reZP - aPrev * reZP - 2 * aPrev * b * qPrev) * s ^ 2 +
    (a ^ 2 * normP2 - a * normZ2 + a ^ 2 * b) * s -
    a ^ 2 * (reZP + b * qPrev)

private theorem cleared_optQ_eq_repairedQuintic (a b : ℝ) (pPrev z : ℂ) (qPrev : ℝ)
    (hzp : (z * star pPrev).im = 0) (q : ℝ) :
    let s : ℝ := q + qPrev
    let den : ℝ := s ^ 2 + a
    star ((a : ℂ) * pPrev + z * (s : ℂ)) *
          (((a : ℂ) * pPrev + z * (s : ℂ)) * (s : ℂ) - z * (den : ℂ)) +
        (b : ℂ) * (q : ℂ) * (den : ℂ) ^ 2 =
      ((repairedQuintic a b qPrev (‖pPrev‖ ^ 2) (‖z‖ ^ 2) (z * star pPrev).re q : ℝ) : ℂ) := by
  intro s den
  set reZP : ℝ := (z * star pPrev).re
  have hz_star_p : z * star pPrev = (reZP : ℂ) :=
    Complex.ext rfl (by simpa using hzp)
  have hp_star_z : star z * pPrev = (reZP : ℂ) := by
    have hst : star (z * star pPrev) = star z * pPrev := by simp [mul_comm]
    rw [← hst, hz_star_p, Complex.star_def, Complex.conj_ofReal]
  have hnorm_p : pPrev * star pPrev = ((‖pPrev‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
  have hnorm_z : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
  have hterm1 : star ((a : ℂ) * pPrev + z * (s : ℂ)) * ((a : ℂ) * pPrev + z * (s : ℂ)) =
      ((a ^ 2 * ‖pPrev‖ ^ 2 + 2 * a * reZP * s + ‖z‖ ^ 2 * s ^ 2 : ℝ) : ℂ) := by
    calc star ((a : ℂ) * pPrev + z * (s : ℂ)) * ((a : ℂ) * pPrev + z * (s : ℂ))
        = (a : ℂ) ^ 2 * (pPrev * star pPrev) +
            (a : ℂ) * (s : ℂ) * (z * star pPrev + star z * pPrev) +
            (z * star z) * (s : ℂ) ^ 2 := by
          simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
      _ = _ := by rw [hnorm_p, hnorm_z, hz_star_p, hp_star_z]; push_cast; ring
  have hterm2 : star ((a : ℂ) * pPrev + z * (s : ℂ)) * z =
      ((a * reZP + ‖z‖ ^ 2 * s : ℝ) : ℂ) := by
    calc star ((a : ℂ) * pPrev + z * (s : ℂ)) * z
        = (a : ℂ) * (z * star pPrev) + (z * star z) * (s : ℂ) := by
          simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
      _ = _ := by rw [hz_star_p, hnorm_z]; push_cast; ring
  rw [repairedQuintic_eq_cleared]
  calc star ((a : ℂ) * pPrev + z * (s : ℂ)) *
          (((a : ℂ) * pPrev + z * (s : ℂ)) * (s : ℂ) - z * (den : ℂ)) +
        (b : ℂ) * (q : ℂ) * (den : ℂ) ^ 2
      = (star ((a : ℂ) * pPrev + z * (s : ℂ)) * ((a : ℂ) * pPrev + z * (s : ℂ))) * (s : ℂ) -
          (star ((a : ℂ) * pPrev + z * (s : ℂ)) * z) * (den : ℂ) +
          (b : ℂ) * (q : ℂ) * (den : ℂ) ^ 2 := by ring
    _ = _ := by rw [hterm1, hterm2]; push_cast [s, den, reZP]; ring

/-- Equivalence of the coupled first-order optimality system with `p = pOptimal` and
`repairedQuintic ... q = 0`. -/
theorem firstOrderOpt_iff_repairedQuintic_eq_zero {a b : ℝ} (ha : 0 < a) (pPrev z : ℂ)
    (qPrev : ℝ) (hzp : (z * star pPrev).im = 0) (p : ℂ) (q : ℝ) :
    (star ((q : ℂ) + (qPrev : ℂ)) * ((p + pPrev) * ((q : ℂ) + (qPrev : ℂ)) - z) + (a : ℂ) * p = 0 ∧
      star (p + pPrev) * ((p + pPrev) * ((q : ℂ) + (qPrev : ℂ)) - z) + (b : ℂ) * (q : ℂ) = 0) ↔
      (p = pOptimal a pPrev (qPrev : ℂ) z (q : ℂ) ∧
        repairedQuintic a b qPrev (‖pPrev‖ ^ 2) (‖z‖ ^ 2) (z * star pPrev).re q = 0) := by
  rw [firstOrderOptP_iff_eq_pOptimal ha]
  refine ⟨fun ⟨hp, hq⟩ => ⟨hp, ?_⟩, fun ⟨hp, hquint⟩ => ⟨hp, ?_⟩⟩
  · subst hp
    set s : ℝ := q + qPrev
    set den : ℝ := s ^ 2 + a
    have hden_pos : 0 < den := by positivity
    have hden_c : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hs_coe : ((q : ℂ) + (qPrev : ℂ)) = (s : ℂ) := by push_cast [s]; rfl
    have hnorm_s : ‖(s : ℂ)‖ ^ 2 + a = den := by
      simp [den, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hp_add : pOptimal a pPrev (qPrev : ℂ) z (q : ℂ) + pPrev =
        ((a : ℂ) * pPrev + z * (s : ℂ)) / (den : ℂ) := by
      rw [pOptimal_add_prev, hs_coe, hnorm_s]; simp
    rw [hs_coe, hp_add] at hq
    have hmul := congrArg (· * (den : ℂ) ^ 2) hq
    simp only [zero_mul, add_mul, map_div₀, Complex.star_def, Complex.conj_ofReal] at hmul
    have h1 : (starRingEnd ℂ ((a : ℂ) * pPrev + z * (s : ℂ)) / (den : ℂ)) *
        (((a : ℂ) * pPrev + z * (s : ℂ)) / (den : ℂ) * (s : ℂ) - z) * (den : ℂ) ^ 2 =
        starRingEnd ℂ ((a : ℂ) * pPrev + z * (s : ℂ)) *
          (((a : ℂ) * pPrev + z * (s : ℂ)) * (s : ℂ) - z * (den : ℂ)) := by
      field_simp [hden_c]
    rw [h1] at hmul
    simp only [← Complex.star_def] at hmul
    rwa [cleared_optQ_eq_repairedQuintic a b pPrev z qPrev hzp q, Complex.ofReal_eq_zero] at hmul
  · subst hp
    set s : ℝ := q + qPrev
    set den : ℝ := s ^ 2 + a
    have hden_pos : 0 < den := by positivity
    have hden_c : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hs_coe : ((q : ℂ) + (qPrev : ℂ)) = (s : ℂ) := by push_cast [s]; rfl
    have hnorm_s : ‖(s : ℂ)‖ ^ 2 + a = den := by
      simp [den, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hp_add : pOptimal a pPrev (qPrev : ℂ) z (q : ℂ) + pPrev =
        ((a : ℂ) * pPrev + z * (s : ℂ)) / (den : ℂ) := by
      rw [pOptimal_add_prev, hs_coe, hnorm_s]; simp
    have hcleared : (star ((a : ℂ) * pPrev + z * (s : ℂ)) *
          (((a : ℂ) * pPrev + z * (s : ℂ)) * (s : ℂ) - z * (den : ℂ)) +
        (b : ℂ) * (q : ℂ) * (den : ℂ) ^ 2) / (den : ℂ) ^ 2 = 0 := by
      rw [cleared_optQ_eq_repairedQuintic a b pPrev z qPrev hzp q, hquint, Complex.ofReal_zero,
        zero_div]
    rw [hs_coe, hp_add, ← hcleared]
    simp only [map_div₀, Complex.star_def, Complex.conj_ofReal]
    field_simp [hden_c]

theorem repairedQuintic_selectIncrementQ_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {pPrev : ℂ} {qPrev : ℝ} {z : ℂ} (hqPrev : 0 ≤ qPrev) (hz0 : z = 0 → pPrev = 0)
    (him : (star z * pPrev).im = 0) (hre : 0 ≤ (star z * pPrev).re)
    (hbound : (star z * pPrev).re * qPrev ≤ ‖z‖ ^ 2) :
    repairedQuintic a b qPrev (‖pPrev‖ ^ 2) (‖z‖ ^ 2) (z * star pPrev).re
      (selectIncrementQ a b pPrev qPrev z) = 0 := by
  have hopt := firstOrderOpt_of_isPointwiseMin
    (isPointwiseMin_selectIncrement ha hb hqPrev hz0 him hre hbound)
  have hzp : (z * star pPrev).im = 0 := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im] at him ⊢
    linarith
  exact ((firstOrderOpt_iff_repairedQuintic_eq_zero ha pPrev z qPrev hzp _ _).mp hopt).2

theorem pointwiseObj_selectIncrement_le_roots {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {pPrev : ℂ} {qPrev : ℝ} {z : ℂ} (hqPrev : 0 ≤ qPrev) (hz0 : z = 0 → pPrev = 0)
    (him : (star z * pPrev).im = 0) (hre : 0 ≤ (star z * pPrev).re)
    (hbound : (star z * pPrev).re * qPrev ≤ ‖z‖ ^ 2) (r : ℝ)
    (_hroot : repairedQuintic a b qPrev (‖pPrev‖ ^ 2) (‖z‖ ^ 2) (z * star pPrev).re r = 0) :
    pointwiseObj a b pPrev (qPrev : ℂ) z (selectIncrementP a b pPrev qPrev z)
        (selectIncrementQ a b pPrev qPrev z : ℂ) ≤
      pointwiseObj a b pPrev (qPrev : ℂ) z (pOptimal a pPrev (qPrev : ℂ) z (r : ℂ)) (r : ℂ) :=
  (isPointwiseMin_def _ _ _ _ _ _ _).mp
    (isPointwiseMin_selectIncrement ha hb hqPrev hz0 him hre hbound) _ _

/-- Concrete step-1 counterexample showing the global minimizer $q_1^*$ is NOT a root of
`printedQuintic`. -/
theorem printedQuintic_counterexample :
    let a : ℕ → ℝ := fun n => if n = 0 then 4 else 1
    let b : ℕ → ℝ := fun n => if n = 0 then 1 else 1 / 4
    let z : ℂ := 1
    let p₀ := pCumSeq a b z 0
    let q₀ := qCumSeq a b z 0
    let q₁ := qStarSeq a b z 1
    (∀ n, 0 < a n) ∧ (∀ n, 0 < b n) ∧
      IsPointwiseMin (a 1) (b 1) p₀ (q₀ : ℂ) z (pStarSeq a b z 1) (q₁ : ℂ) ∧
      repairedQuintic (a 1) (b 1) q₀ (‖p₀‖ ^ 2) (‖z‖ ^ 2) (z * star p₀).re q₁ = 0 ∧
      printedQuintic (a 0) (a 1) (b 1) q₀ (‖p₀‖ ^ 2) (‖z‖ ^ 2) (z * star p₀).re q₁ ≠ 0 := by
  intro a b z p₀ q₀ q₁
  have ha : ∀ n, 0 < a n := by intro n; dsimp [a]; split_ifs <;> norm_num
  have hb : ∀ n, 0 < b n := by intro n; dsimp [b]; split_ifs <;> norm_num
  have ha0 : a 0 = 4 := rfl
  have hb0 : b 0 = 1 := rfl
  have hp0 : p₀ = 0 := by
    have hsgn0 : complexSgn (burgerScherzerU 4 1 1 1) = 0 := by
      have hnot : ¬ Real.sqrt (4 * 1) < ‖(1 : ℂ)‖ := by
        have h2 : Real.sqrt (4 * 1) = 2 := by
          rw [mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h2, norm_one]; norm_num
      rw [complexSgn_burgerScherzerU_one (by norm_num) one_pos, ite_eq_right hnot]
    have hu0 : burgerScherzerU 4 1 1 1 = 0 := by
      rw [← norm_mul_complexSgn (burgerScherzerU 4 1 1 1), hsgn0, mul_zero]
    change burgerScherzerU (a 0) (b 0) 1 1 = 0
    rw [ha0, hb0]; exact hu0
  have hq0 : q₀ = 0 := by
    have h2 : Real.sqrt (4 / 1) = 2 := by
      rw [div_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hle : Real.sqrt (4 / 1) * ‖(1 : ℂ)‖ - 4 ≤ 0 := by rw [h2, norm_one]; norm_num
    change Real.sqrt (posPart (Real.sqrt (a 0 / b 0) * ‖(1 : ℂ)‖ - a 0)) = 0
    rw [ha0, hb0, posPart_of_nonpos hle, Real.sqrt_zero]
  have hq1_val : q₁ = 1 := by
    have ha1 : a 1 = 1 := by simp [a]
    have hb1 : b 1 = 1 / 4 := by simp [b]
    have hred_ge : ∀ s : ℝ, 0 ≤ s →
        reducedPointwiseObj 1 (1 / 4) 0 0 1 (1 : ℂ) ≤
          reducedPointwiseObj 1 (1 / 4) 0 0 1 (s : ℂ) := by
      intro s _
      simp only [reducedPointwiseObj_def, Complex.ofReal_zero, add_zero, zero_mul, zero_sub,
        norm_neg, norm_one, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hd : 0 < s ^ 2 + 1 := by positivity
      have hdiff : 1 / (s ^ 2 + 1) + 1 / 4 * s ^ 2 - (1 / ((1 : ℝ) ^ 2 + 1) + 1 / 4 * (1 : ℝ) ^ 2) =
          (s ^ 2 - 1) ^ 2 / (4 * (s ^ 2 + 1)) := by field_simp [hd.ne']; ring
      have hsq : 0 ≤ (s ^ 2 - 1) ^ 2 / (4 * (s ^ 2 + 1)) := div_nonneg (sq_nonneg _) (by positivity)
      linarith
    have hle1 : q₁ ≤ 1 := by
      change selectIncrementQ (a 1) (b 1) p₀ q₀ 1 ≤ 1
      rw [hp0, hq0, ha1, hb1]
      exact selectIncrementQ_le_of_isMin one_pos (by norm_num) zero_le_one hred_ge
    have hge1 : 1 ≤ q₁ := by
      have hmin := reducedPointwiseObj_selectIncrementQ_le (a := 1) (b := 1 / 4) (pPrev := 0)
        (qPrev := 0) (z := 1) one_pos (by norm_num) one_pos.le
      have hq1_eq : selectIncrementQ 1 (1 / 4) 0 0 1 = q₁ := by
        change selectIncrementQ 1 (1 / 4) 0 0 1 = selectIncrementQ (a 1) (b 1) p₀ q₀ 1
        rw [hp0, hq0, ha1, hb1]
      rw [hq1_eq] at hmin
      simp only [reducedPointwiseObj_def, Complex.ofReal_zero, add_zero, zero_mul, zero_sub,
        norm_neg, norm_one, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hmin
      have hd : 0 < q₁ ^ 2 + 1 := by positivity
      have hdiff : 1 / (q₁ ^ 2 + 1) + 1 / 4 * q₁ ^ 2 -
          (1 / ((1 : ℝ) ^ 2 + 1) + 1 / 4 * (1 : ℝ) ^ 2) =
          (q₁ ^ 2 - 1) ^ 2 / (4 * (q₁ ^ 2 + 1)) := by field_simp [hd.ne']; ring
      have hle0 : (q₁ ^ 2 - 1) ^ 2 / (4 * (q₁ ^ 2 + 1)) ≤ 0 := by linarith
      have hnum : (q₁ ^ 2 - 1) ^ 2 ≤ 0 := (div_nonpos_iff.mp hle0).elim
        (fun h => absurd h.2 (not_le_of_gt (by positivity : 0 < 4 * (q₁ ^ 2 + 1)))) (fun h => h.1)
      have hq2 : q₁ ^ 2 = 1 := by nlinarith [sq_nonneg (q₁ ^ 2 - 1)]
      have hq1_nonneg : 0 ≤ q₁ := (pointwiseIter_properties ha hb z 1).2.1
      nlinarith
    exact le_antisymm hle1 hge1
  have hmin1 : IsPointwiseMin (a 1) (b 1) p₀ (q₀ : ℂ) z (pStarSeq a b z 1) (q₁ : ℂ) := by
    simpa [p₀, q₀, q₁] using (pointwiseIter_properties ha hb z 1).1
  have hrep : repairedQuintic (a 1) (b 1) q₀ (‖p₀‖ ^ 2) (‖z‖ ^ 2) (z * star p₀).re q₁ = 0 := by
    have hopt := firstOrderOpt_of_isPointwiseMin hmin1
    exact ((firstOrderOpt_iff_repairedQuintic_eq_zero (ha 1) p₀ z q₀ (by simp [hp0]) _ _).mp
      hopt).2
  have hprint :
      printedQuintic (a 0) (a 1) (b 1) q₀ (‖p₀‖ ^ 2) (‖z‖ ^ 2) (z * star p₀).re q₁ ≠ 0 := by
    rw [hp0, hq0, hq1_val]; dsimp [a, b, z, printedQuintic]; norm_num
  exact ⟨ha, hb, hmin1, hrep, hprint⟩

end Papers.arxiv_2409_08734
