module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Potechin and Aaron Zhang, "Bounds on
   the Total Coefficient Size of Nullstellensatz Proofs of the Pigeonhole Principle",
   lipics-icalp-2024-117, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2024.117. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2024_117.TotalCoeffSize

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Separation Between Total Coefficient Size and Proof Size

This module formalizes Remark 3 and Appendix A of *Bounds on the Total Coefficient Size of
Nullstellensatz Proofs of the Pigeonhole Principle* (`lipics-icalp-2024-117`,
`doi:10.4230/LIPIcs.ICALP.2024.117`), constructing a 6-variable Boolean axiom system
(`sepAxioms`) that admits a Nullstellensatz proof of total coefficient size at most `14`, while
every Nullstellensatz proof of infeasibility has monomial size at least `17`.
-/

public section

namespace Papers.lipics_icalp_2024_117

open MvPolynomial Cslib.Logic.PL

/-- Indicator polynomial on variables `x₄, x₅, x₆` (indices `3, 4, 5 : Fin 6`) for the subset
encoded by `mask : Fin 8`. -/
@[expose] noncomputable def tailIndicatorPoly (mask : Fin 8) :
    MvPolynomial (Literal (Fin 6)) ℝ :=
  (if mask.val / 1 % 2 = 1 then posVar 3 else negVar 3) *
  (if mask.val / 2 % 2 = 1 then posVar 4 else negVar 4) *
  (if mask.val / 4 % 2 = 1 then posVar 5 else negVar 5)

/-- The Boolean assignment `(x 3, x 4, x 5)` encoded as a mask in `Fin 8`. -/
private def tailMask (x : Fin 6 → Bool) : Fin 8 :=
  ⟨(x 3).toNat + 2 * (x 4).toNat + 4 * (x 5).toNat, by
    cases x 3 <;> cases x 4 <;> cases x 5 <;> decide⟩

private theorem eval_tailIndicatorPoly (mask : Fin 8) (x : Fin 6 → Bool) :
    eval (Literal.toPolyAssignment ℝ x) (tailIndicatorPoly mask) =
      if mask = tailMask x then 1 else 0 := by
  fin_cases mask <;> cases h3 : x 3 <;> cases h4 : x 4 <;> cases h5 : x 5 <;>
    simp [tailIndicatorPoly, tailMask, h3, h4, h5]

private theorem sum_eval_tailIndicatorPoly (x : Fin 6 → Bool) :
    ∑ mask : Fin 8, eval (Literal.toPolyAssignment ℝ x) (tailIndicatorPoly mask) = 1 := by
  simp [eval_tailIndicatorPoly]

/-- The 28-axiom 6-variable system of Appendix A:
- indices `0..7`: `x₁ · I(mask)` for `mask : Fin 8`;
- indices `8..15`: `x₂ · I(mask)` for `mask : Fin 8`;
- indices `16..23`: `x₃ · I(mask)` for `mask : Fin 8`;
- index `24`: `x₁ x₂ x₃`;
- indices `25..27`: `\bar{x}_1 \bar{x}_2`, `\bar{x}_1 \bar{x}_3`, `\bar{x}_2 \bar{x}_3`. -/
noncomputable def sepAxioms : Fin 28 → MvPolynomial (Literal (Fin 6)) ℝ := fun i ↦
  if h0 : i.val < 8 then
    posVar 0 * tailIndicatorPoly ⟨i.val, h0⟩
  else if h1 : i.val < 16 then
    posVar 1 * tailIndicatorPoly ⟨i.val - 8, by omega⟩
  else if h2 : i.val < 24 then
    posVar 2 * tailIndicatorPoly ⟨i.val - 16, by omega⟩
  else if i.val = 24 then
    posVar 0 * posVar 1 * posVar 2
  else if i.val = 25 then
    negVar 0 * negVar 1
  else if i.val = 26 then
    negVar 0 * negVar 2
  else
    negVar 1 * negVar 2

/-- Motivating 3-point observation of Appendix A: fractional coefficients `(1/2, 1/2, 1/2)` sum to
`3/2`, whereas any integer combination covering all three points has L¹ norm at least `2`. -/
theorem appendixA_three_point_separation :
    (∀ f : Fin 3 → Fin 3 → ℝ,
      f = (fun i j ↦ if i = j then 0 else 1) →
      (∑ i : Fin 3, (1 / 2 : ℝ) * f i 0 = 1 ∧
       ∑ i : Fin 3, (1 / 2 : ℝ) * f i 1 = 1 ∧
       ∑ i : Fin 3, (1 / 2 : ℝ) * f i 2 = 1 ∧
       ∑ _ : Fin 3, |(1 / 2 : ℝ)| = 3 / 2) ∧
      (∀ c : Fin 3 → ℤ,
        (∀ p : Fin 3, ∑ i : Fin 3, (c i : ℝ) * f i p = 1) →
        2 ≤ ∑ i : Fin 3, (c i).natAbs)) := by
  rintro f rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun c hc ↦ ?_⟩
  · simp [Fin.sum_univ_three]; norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · simp; norm_num
  · have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    simp only [Fin.sum_univ_three, Fin.isValue, ↓reduceIte, mul_zero, zero_add, mul_one,
      Fin.reduceEq, add_zero] at h0 h1 h2
    have h0' : c 1 + c 2 = 1 := by exact_mod_cast h0
    have h1' : c 0 + c 2 = 1 := by exact_mod_cast h1
    have h2' : c 0 + c 1 = 1 := by exact_mod_cast h2
    omega

/-- **Appendix A upper bound**: `sepAxioms` has a Nullstellensatz proof of total coefficient size
at most `14` (and exact coefficient sum `4 * (1/2) + 3 * 8 * (1/2) = 14`). -/
theorem appendixA_totalCoeffSize_le :
    ∃ P : NSProof (Fin 6) sepAxioms, P.totalCoeffSize ≤ 14 := by
  let c : Fin 28 → BoolMonomial (Fin 6) →₀ ℝ := fun i ↦
    if i.val = 24 then Finsupp.single BoolMonomial.one (-(1 / 2 : ℝ))
    else if i.val = 27 then Finsupp.single (BoolMonomial.ofPos 0) (1 / 2 : ℝ)
    else Finsupp.single BoolMonomial.one (1 / 2 : ℝ)
  let q : Fin 28 → MvPolynomial (Literal (Fin 6)) ℝ := fun i ↦ decompPoly (c i)
  have heval : ∀ x : Fin 6 → Bool,
      eval (Literal.toPolyAssignment ℝ x) (∑ i, sepAxioms i * q i) = 1 := by
    intro x
    rw [map_sum]
    have hsplit :
        ∑ i : Fin 28, eval (Literal.toPolyAssignment ℝ x) (sepAxioms i * q i) =
          (∑ m : Fin 8,
            eval (Literal.toPolyAssignment ℝ x)
              (sepAxioms ⟨m.val, by omega⟩ * q ⟨m.val, by omega⟩))
          + (∑ m : Fin 8,
            eval (Literal.toPolyAssignment ℝ x)
              (sepAxioms ⟨m.val + 8, by omega⟩ * q ⟨m.val + 8, by omega⟩))
          + (∑ m : Fin 8,
            eval (Literal.toPolyAssignment ℝ x)
              (sepAxioms ⟨m.val + 16, by omega⟩ * q ⟨m.val + 16, by omega⟩))
          + eval (Literal.toPolyAssignment ℝ x) (sepAxioms 24 * q 24)
          + eval (Literal.toPolyAssignment ℝ x) (sepAxioms 25 * q 25)
          + eval (Literal.toPolyAssignment ℝ x) (sepAxioms 26 * q 26)
          + eval (Literal.toPolyAssignment ℝ x) (sepAxioms 27 * q 27) := by
      let term : Fin 28 → ℝ :=
        fun i ↦ eval (Literal.toPolyAssignment ℝ x) (sepAxioms i * q i)
      change ∑ i : Fin 28, term i =
        (∑ m : Fin 8, term ⟨m.val, by omega⟩) +
        (∑ m : Fin 8, term ⟨m.val + 8, by omega⟩) +
        (∑ m : Fin 8, term ⟨m.val + 16, by omega⟩) +
        term 24 + term 25 + term 26 + term 27
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
      change term 0 + (term 1 + (term 2 + (term 3 + (term 4 + (term 5 + (term 6 + (term 7 +
        (term 8 + (term 9 + (term 10 + (term 11 + (term 12 + (term 13 + (term 14 + (term 15 +
        (term 16 + (term 17 + (term 18 + (term 19 + (term 20 + (term 21 + (term 22 + (term 23 +
        (term 24 + (term 25 + (term 26 + (term 27 + 0))))))))))))))))))))))))))) =
        (term 0 + (term 1 + (term 2 + (term 3 + (term 4 + (term 5 + (term 6 + (term 7 + 0)))))))) +
        (term 8 + (term 9 + (term 10 + (term 11 +
          (term 12 + (term 13 + (term 14 + (term 15 + 0)))))))) +
        (term 16 + (term 17 + (term 18 + (term 19 +
          (term 20 + (term 21 + (term 22 + (term 23 + 0)))))))) +
        term 24 + term 25 + term 26 + term 27
      ring
    rw [hsplit]
    have hs0 : ∑ m : Fin 8,
        eval (Literal.toPolyAssignment ℝ x) (sepAxioms ⟨m.val, by omega⟩ * q ⟨m.val, by omega⟩) =
        (1 / 2 : ℝ) * eval (Literal.toPolyAssignment ℝ x) (posVar 0) := by
      have hterm : ∀ m : Fin 8,
          eval (Literal.toPolyAssignment ℝ x)
            (sepAxioms ⟨m.val, by omega⟩ * q ⟨m.val, by omega⟩) =
          (1 / 2 : ℝ) * eval (Literal.toPolyAssignment ℝ x) (posVar 0) *
            eval (Literal.toPolyAssignment ℝ x) (tailIndicatorPoly m) := by
        intro m
        have hm : m.val < 8 := m.isLt
        have hm24 : m.val ≠ 24 := by omega
        have hm27 : m.val ≠ 27 := by omega
        simp only [sepAxioms, q, c, hm, ↓reduceDIte, hm24, hm27, ↓reduceIte, decompPoly_single,
          BoolMonomial.toPoly_one, mul_one, map_mul, eval_C]
        ring
      simp_rw [hterm, ← Finset.mul_sum, sum_eval_tailIndicatorPoly, mul_one]
    have hs1 : ∑ m : Fin 8,
        eval (Literal.toPolyAssignment ℝ x)
          (sepAxioms ⟨m.val + 8, by omega⟩ * q ⟨m.val + 8, by omega⟩) =
        (1 / 2 : ℝ) * eval (Literal.toPolyAssignment ℝ x) (posVar 1) := by
      have hterm : ∀ m : Fin 8,
          eval (Literal.toPolyAssignment ℝ x)
            (sepAxioms ⟨m.val + 8, by omega⟩ * q ⟨m.val + 8, by omega⟩) =
          (1 / 2 : ℝ) * eval (Literal.toPolyAssignment ℝ x) (posVar 1) *
            eval (Literal.toPolyAssignment ℝ x) (tailIndicatorPoly m) := by
        intro m
        have hnot0 : ¬ (m.val + 8 < 8) := by omega
        have hlt1 : m.val + 8 < 16 := by omega
        have hm24 : m.val + 8 ≠ 24 := by omega
        have hm27 : m.val + 8 ≠ 27 := by omega
        have hsub : (⟨m.val + 8 - 8, by omega⟩ : Fin 8) = m :=
          Fin.ext (show m.val + 8 - 8 = m.val by omega)
        simp only [sepAxioms, q, c, hnot0, hlt1, ↓reduceDIte, hm24, hm27, ↓reduceIte, hsub,
          decompPoly_single, BoolMonomial.toPoly_one, mul_one, map_mul, eval_C]
        ring
      simp_rw [hterm, ← Finset.mul_sum, sum_eval_tailIndicatorPoly, mul_one]
    have hs2 : ∑ m : Fin 8,
        eval (Literal.toPolyAssignment ℝ x)
          (sepAxioms ⟨m.val + 16, by omega⟩ * q ⟨m.val + 16, by omega⟩) =
        (1 / 2 : ℝ) * eval (Literal.toPolyAssignment ℝ x) (posVar 2) := by
      have hterm : ∀ m : Fin 8,
          eval (Literal.toPolyAssignment ℝ x)
            (sepAxioms ⟨m.val + 16, by omega⟩ * q ⟨m.val + 16, by omega⟩) =
          (1 / 2 : ℝ) * eval (Literal.toPolyAssignment ℝ x) (posVar 2) *
            eval (Literal.toPolyAssignment ℝ x) (tailIndicatorPoly m) := by
        intro m
        have hnot0 : ¬ (m.val + 16 < 8) := by omega
        have hnot1 : ¬ (m.val + 16 < 16) := by omega
        have hlt2 : m.val + 16 < 24 := by omega
        have hm24 : m.val + 16 ≠ 24 := by omega
        have hm27 : m.val + 16 ≠ 27 := by omega
        have hsub : (⟨m.val + 16 - 16, by omega⟩ : Fin 8) = m :=
          Fin.ext (show m.val + 16 - 16 = m.val by omega)
        simp only [sepAxioms, q, c, hnot0, hnot1, hlt2, ↓reduceDIte, hm24, hm27, ↓reduceIte, hsub,
          decompPoly_single, BoolMonomial.toPoly_one, mul_one, map_mul, eval_C]
        ring
      simp_rw [hterm, ← Finset.mul_sum, sum_eval_tailIndicatorPoly, mul_one]
    rw [hs0, hs1, hs2]
    have hq24 : q 24 = C (-(1 / 2 : ℝ)) * BoolMonomial.one.toPoly ℝ := by
      change decompPoly (Finsupp.single BoolMonomial.one (-(1 / 2 : ℝ))) = _
      exact decompPoly_single _ _
    have hq25 : q 25 = C (1 / 2 : ℝ) * BoolMonomial.one.toPoly ℝ := by
      change decompPoly (Finsupp.single BoolMonomial.one (1 / 2 : ℝ)) = _
      exact decompPoly_single _ _
    have hq26 : q 26 = C (1 / 2 : ℝ) * BoolMonomial.one.toPoly ℝ := by
      change decompPoly (Finsupp.single BoolMonomial.one (1 / 2 : ℝ)) = _
      exact decompPoly_single _ _
    have hq27 : q 27 = C (1 / 2 : ℝ) * (BoolMonomial.ofPos 0).toPoly ℝ := by
      change decompPoly (Finsupp.single (BoolMonomial.ofPos 0) (1 / 2 : ℝ)) = _
      exact decompPoly_single _ _
    rw [hq24, hq25, hq26, hq27]
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp [sepAxioms, h0, h1, h2] <;> norm_num
  obtain ⟨P, hPq⟩ := exists_nsProof_of_eval_eq_one q heval
  refine ⟨P, ?_⟩
  have hdec : ∀ i, IsMonomialDecomp (P.q i) (c i) := fun i x ↦ by rw [hPq]
  refine (P.totalCoeffSize_le_of_decomp c hdec).trans ?_
  have hcost : ∀ i : Fin 28, decompCost (c i) = 1 / 2 := fun i ↦ by
    simp only [c]
    split_ifs <;> rw [decompCost_single] <;> norm_num
  simp [hcost]
  norm_num

/-- **Appendix A lower bound**: every Nullstellensatz proof of `sepAxioms` has monomial size at
least `17`. -/
theorem appendixA_monomialSize_ge (P : NSProof (Fin 6) sepAxioms) :
    17 ≤ P.monomialSize := by
  classical
  refine P.le_monomialSize fun c hc ↦ ?_
  have hnonzero : ∀ (x : Fin 6 → Bool) (S : Finset (Fin 28)),
      (∀ i : Fin 28, i ∉ S → eval (Literal.toPolyAssignment ℝ x) (sepAxioms i) = 0) →
      1 ≤ ∑ i ∈ S, (c i).support.card := by
    intro x S hvan
    by_contra hzero
    have hcard0 : ∀ i ∈ S, (c i).support.card = 0 := by
      intro i hi
      have hle := Finset.single_le_sum (f := fun j ↦ (c j).support.card)
        (fun _ _ ↦ Nat.zero_le _) hi
      omega
    have hsum := P.eval_sum_eq_one x
    have h0 : ∑ i : Fin 28, eval (Literal.toPolyAssignment ℝ x) (sepAxioms i) *
        eval (Literal.toPolyAssignment ℝ x) (P.q i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i ∈ S
      · have hci : c i = 0 := Finsupp.support_eq_empty.1 (Finset.card_eq_zero.1 (hcard0 i hi))
        rw [hc i x, hci, decompPoly_zero, map_zero, mul_zero]
      · rw [hvan i hi, zero_mul]
    linarith
  have hmask : ∀ m : Fin 8,
      2 ≤ (c ⟨m.val, by omega⟩).support.card +
          (c ⟨m.val + 8, by omega⟩).support.card +
          (c ⟨m.val + 16, by omega⟩).support.card := by
    intro m
    have hpair : ∀ (a b : Fin 3), a ≠ b →
        1 ≤ (c ⟨m.val + 8 * a.val, by omega⟩).support.card +
            (c ⟨m.val + 8 * b.val, by omega⟩).support.card := by
      intro a b hab
      let x : Fin 6 → Bool := fun j ↦
        if j = 0 then decide (a = 0 ∨ b = 0)
        else if j = 1 then decide (a = 1 ∨ b = 1)
        else if j = 2 then decide (a = 2 ∨ b = 2)
        else if j = 3 then decide (m.val / 1 % 2 = 1)
        else if j = 4 then decide (m.val / 2 % 2 = 1)
        else decide (m.val / 4 % 2 = 1)
      have htm : tailMask x = m := by
        fin_cases m <;> simp [tailMask, x]
      have hne : (⟨m.val + 8 * a.val, by omega⟩ : Fin 28) ≠ ⟨m.val + 8 * b.val, by omega⟩ := by
        intro h
        have hv : m.val + 8 * a.val = m.val + 8 * b.val := congrArg Fin.val h
        exact hab (Fin.ext (by omega))
      let S : Finset (Fin 28) := {⟨m.val + 8 * a.val, by omega⟩, ⟨m.val + 8 * b.val, by omega⟩}
      have hS : 1 ≤ ∑ i ∈ S, (c i).support.card := by
        refine hnonzero x S fun i hi ↦ ?_
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        by_cases h0 : i.val < 8
        · simp only [sepAxioms, h0, ↓reduceDIte, map_mul, eval_tailIndicatorPoly, htm]
          by_cases hm : (⟨i.val, h0⟩ : Fin 8) = m
          · have ha0 : a ≠ 0 :=
              fun h ↦ hi.1 (Fin.ext (by subst h; simpa using congrArg Fin.val hm))
            have hb0 : b ≠ 0 :=
              fun h ↦ hi.2 (Fin.ext (by subst h; simpa using congrArg Fin.val hm))
            simp [x, ha0, hb0]
          · simp [hm]
        · by_cases h1 : i.val < 16
          · simp only [sepAxioms, h0, h1, ↓reduceDIte, map_mul, eval_tailIndicatorPoly, htm]
            by_cases hm : (⟨i.val - 8, by omega⟩ : Fin 8) = m
            · have hival : i.val = m.val + 8 := by
                have := congrArg Fin.val hm; dsimp at this; omega
              have ha1 : a ≠ 1 := fun h ↦ hi.1 (Fin.ext (by subst h; simpa using hival))
              have hb1 : b ≠ 1 := fun h ↦ hi.2 (Fin.ext (by subst h; simpa using hival))
              simp [x, ha1, hb1]
            · simp [hm]
          · by_cases h2 : i.val < 24
            · simp only [sepAxioms, h0, h1, h2, ↓reduceDIte, map_mul, eval_tailIndicatorPoly, htm]
              by_cases hm : (⟨i.val - 16, by omega⟩ : Fin 8) = m
              · have hival : i.val = m.val + 16 := by
                  have := congrArg Fin.val hm; dsimp at this; omega
                have ha2 : a ≠ 2 := fun h ↦ hi.1 (Fin.ext (by subst h; simpa using hival))
                have hb2 : b ≠ 2 := fun h ↦ hi.2 (Fin.ext (by subst h; simpa using hival))
                simp [x, ha2, hb2]
              · simp [hm]
            · fin_cases a <;> fin_cases b
              all_goals try exact (hab rfl).elim
              all_goals
                have hi24 : i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 := by omega
                rcases hi24 with hi' | hi' | hi' | hi' <;>
                  simp [sepAxioms, hi', x]
      rwa [Finset.sum_pair hne] at hS
    have h01 := hpair 0 1 (by decide)
    have h02 := hpair 0 2 (by decide)
    have h12 := hpair 1 2 (by decide)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, add_zero, mul_one,
      show 8 * 2 = 16 by rfl] at h01 h02 h12
    omega
  have hneg : 1 ≤ (c 25).support.card + (c 26).support.card + (c 27).support.card := by
    let S : Finset (Fin 28) := {25, 26, 27}
    have hS : 1 ≤ ∑ i ∈ S, (c i).support.card := by
      refine hnonzero (fun _ ↦ false) S fun i hi ↦ ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      by_cases h0 : i.val < 8
      · simp [sepAxioms, h0]
      · by_cases h1 : i.val < 16
        · simp [sepAxioms, h0, h1]
        · by_cases h2 : i.val < 24
          · simp [sepAxioms, h0, h1, h2]
          · have hi24 : i.val = 24 := by
              have hne25 : i.val ≠ 25 := fun h ↦ hi.1 (Fin.ext h)
              have hne26 : i.val ≠ 26 := fun h ↦ hi.2.1 (Fin.ext h)
              have hne27 : i.val ≠ 27 := fun h ↦ hi.2.2 (Fin.ext h)
              omega
            simp [sepAxioms, hi24]
    have hsumS : ∑ i ∈ S, (c i).support.card =
        (c 25).support.card + (c 26).support.card + (c 27).support.card := by
      simp [S, add_assoc]
    omega
  have htotal :
      ∑ i : Fin 28, (c i).support.card =
        (∑ m : Fin 8,
          ((c ⟨m.val, by omega⟩).support.card +
           (c ⟨m.val + 8, by omega⟩).support.card +
           (c ⟨m.val + 16, by omega⟩).support.card)) +
        (c 24).support.card +
        ((c 25).support.card + (c 26).support.card + (c 27).support.card) := by
    let t : Fin 28 → ℕ := fun i ↦ (c i).support.card
    change ∑ i : Fin 28, t i =
      (∑ m : Fin 8, (t ⟨m.val, by omega⟩ + t ⟨m.val + 8, by omega⟩ + t ⟨m.val + 16, by omega⟩)) +
      t 24 + (t 25 + t 26 + t 27)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
    change t 0 + (t 1 + (t 2 + (t 3 + (t 4 + (t 5 + (t 6 + (t 7 +
      (t 8 + (t 9 + (t 10 + (t 11 + (t 12 + (t 13 + (t 14 + (t 15 +
      (t 16 + (t 17 + (t 18 + (t 19 + (t 20 + (t 21 + (t 22 + (t 23 +
      (t 24 + (t 25 + (t 26 + (t 27 + 0))))))))))))))))))))))))))) =
      ((t 0 + t 8 + t 16) + ((t 1 + t 9 + t 17) + ((t 2 + t 10 + t 18) +
      ((t 3 + t 11 + t 19) + ((t 4 + t 12 + t 20) + ((t 5 + t 13 + t 21) +
      ((t 6 + t 14 + t 22) + ((t 7 + t 15 + t 23) + 0)))))))) +
      t 24 + (t 25 + t 26 + t 27)
    ring
  have hsum16 :
      16 ≤ ∑ m : Fin 8,
        ((c ⟨m.val, by omega⟩).support.card +
         (c ⟨m.val + 8, by omega⟩).support.card +
         (c ⟨m.val + 16, by omega⟩).support.card) := by
    calc
      16 = ∑ _ : Fin 8, (2 : ℕ) := by decide
      _ ≤ _ := Finset.sum_le_sum fun m _ ↦ hmask m
  omega

/-- **Remark 3 & Appendix A summary**: there exists a Boolean polynomial system admitting a
Nullstellensatz proof whose total coefficient size is strictly smaller than the monomial size of
every Nullstellensatz proof of the system (`14 < 17`). -/
theorem remark3_totalCoeffSize_lt_monomialSize :
    ∃ (P : NSProof (Fin 6) sepAxioms),
      P.totalCoeffSize ≤ 14 ∧
        ∀ Q : NSProof (Fin 6) sepAxioms, P.totalCoeffSize < Q.monomialSize := by
  obtain ⟨P, hP⟩ := appendixA_totalCoeffSize_le
  refine ⟨P, hP, fun Q ↦ ?_⟩
  have hQ : (17 : ℝ) ≤ (Q.monomialSize : ℝ) := by exact_mod_cast appendixA_monomialSize_ge Q
  linarith

end Papers.lipics_icalp_2024_117
