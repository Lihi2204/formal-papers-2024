module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Barnoff, Curtis Bright, Jeffrey
   Shallit, "Using finite automata to compute the base-$b$ representation of the golden ratio
   and other quadratic irrationals", arXiv:2405.02727 (v1), https://arxiv.org/abs/2405.02727,
   DOI: https://doi.org/10.1007/978-3-031-71112-1_3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02727.OstrowskiBeatty
public import PaperLib.Algebra.ContinuedFractions.PurePeriodic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Carry-Tracking and Modular Ostrowski Automata for Quadratic Irrationals

Constructs the finite-state carry-tracking DFAO (`exists_mulCarryDFAO`) and modular floor DFAO
(`exists_modFloorDFAO`) for any quadratic irrational `β : ℝ` over its bounded Ostrowski alphabet
`Fin (C + 1)`, supporting the general base-`b` quadratic-irrational and Section 4.2
`β`-synchronized automaton theorems for `arXiv:2405.02727v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_02727.exists_mulCarryDFAO`
* `Papers.arxiv_2405_02727.exists_modFloorDFAO`
-/

public section

namespace Papers.arxiv_2405_02727

open scoped BigOperators

/-! ### Part 1: Shifted Ostrowski Recurrences, 2-State Validity, Error Bounds, and Parity -/

private def shiftedSeq (d : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := fun j ↦ d (k + j)
private theorem shiftedSeq_zero (d : ℕ → ℕ) : shiftedSeq d 0 = d :=
  funext fun j ↦ by simp [shiftedSeq]

private def ostWordQ (d : ℕ → ℕ) (k : ℕ) (w : List ℕ) : ℕ := ostrowskiWordEval (shiftedSeq d k) w
private def ostWordP (d : ℕ → ℕ) (k : ℕ) (w : List ℕ) : ℕ :=
  ostrowskiNumEval (shiftedSeq d k) (ostrowskiWordDigit w) w.length
private def cfDenPred (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => GenContFract.cfDen b n

private theorem ostWordQ_zero (d : ℕ → ℕ) (w : List ℕ) :
    ostWordQ d 0 w = ostrowskiWordEval d w := by simp [ostWordQ, shiftedSeq_zero]

private theorem ostWordDigit_eq (w : List ℕ) (i : ℕ) :
    ostrowskiWordDigit w i = w.reverse.getD i 0 := rfl

private theorem ostWordDigit_append_zero (u : List ℕ) (a : ℕ) :
    ostrowskiWordDigit (u ++ [a]) 0 = a := by rw [ostWordDigit_eq]; simp

private theorem ostWordDigit_append_succ (u : List ℕ) (a i : ℕ) :
    ostrowskiWordDigit (u ++ [a]) (i + 1) = ostrowskiWordDigit u i := by
  rw [ostWordDigit_eq, ostWordDigit_eq]; simp

private theorem cfDen_succ_eq_shift (d : ℕ → ℕ) (k i : ℕ) :
    GenContFract.cfDen (fun j ↦ d (k + (j + 1))) (i + 1) =
      d (k + 1) * GenContFract.cfDen (fun j ↦ d (k + 1 + (j + 1))) i +
        GenContFract.cfNum (fun j ↦ d (k + 1 + (j + 1))) i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases i with _ | _ | n
    · simp
    · simp [GenContFract.cfDen_add_two]; ring
    · have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      rw [show n + 2 + 1 = (n + 1) + 2 by omega, GenContFract.cfDen_add_two,
        show n + 1 + 1 = n + 2 by omega, ih1, ih0, GenContFract.cfDen_add_two,
        GenContFract.cfNum_add_two]
      rw [show k + (n + 1 + 1 + 1) = k + 1 + (n + 1 + 1) by omega]; ring

private theorem ostWordQ_append_singleton (d : ℕ → ℕ) (k : ℕ) (u : List ℕ) (a : ℕ) :
    ostWordQ d k (u ++ [a]) = d (k + 1) * ostWordQ d (k + 1) u + ostWordP d (k + 1) u + a := by
  simp only [ostWordQ, ostWordP, ostrowskiWordEval_def, ostrowskiEval_def, ostrowskiNumEval_def,
    List.length_append, List.length_singleton, shiftedSeq, Fin.sum_univ_succ, Fin.val_zero,
    Fin.val_succ, ostWordDigit_append_zero, ostWordDigit_append_succ, GenContFract.cfDen_zero,
    mul_one]
  simp_rw [cfDen_succ_eq_shift d k, mul_add, ← mul_assoc]
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  have h1 : ∑ i : Fin u.length,
      ostrowskiWordDigit u i.val * d (k + 1) *
        GenContFract.cfDen (fun j ↦ d (k + 1 + (j + 1))) i.val =
      ∑ i : Fin u.length, d (k + 1) * (ostrowskiWordDigit u i.val *
        GenContFract.cfDen (fun j ↦ d (k + 1 + (j + 1))) i.val) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1]; ring

private theorem ostWordP_append_singleton (d : ℕ → ℕ) (k : ℕ) (u : List ℕ) (a : ℕ) :
    ostWordP d k (u ++ [a]) = ostWordQ d (k + 1) u := by
  simp only [ostWordP, ostWordQ, ostrowskiWordEval_def, ostrowskiEval_def, ostrowskiNumEval_def,
    List.length_append, List.length_singleton, shiftedSeq, Fin.sum_univ_succ, Fin.val_zero,
    Fin.val_succ, ostWordDigit_append_succ, GenContFract.cfNum_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [GenContFract.cfNum_succ_eq_cfDen_shift]
  congr 1; apply GenContFract.cfDen_congr; intro j _; congr 1; omega

private theorem cfDen_succ_eq_mul_add_pred (b : ℕ → ℕ) (n : ℕ) :
    GenContFract.cfDen b (n + 1) = GenContFract.cfDen b n * b n + cfDenPred b n := by
  rcases n with _ | m
  · simp [cfDenPred]
  · rw [GenContFract.cfDen_add_two, cfDenPred]; ring

private theorem ostWordQ_append (d : ℕ → ℕ) (k : ℕ) (u v : List ℕ) :
    ostWordQ d k (u ++ v) =
      GenContFract.cfDen (fun j ↦ d (k + (j + 1))) v.length * ostWordQ d (k + v.length) u +
        cfDenPred (fun j ↦ d (k + (j + 1))) v.length * ostWordP d (k + v.length) u +
        ostWordQ d k v := by
  induction v generalizing u with
  | nil => simp [ostWordQ, cfDenPred]
  | cons x t ih =>
    have happ : u ++ (x :: t) = (u ++ [x]) ++ t := by simp
    rw [happ, ih (u ++ [x]), ostWordQ_append_singleton, ostWordP_append_singleton]
    simp only [List.length_cons, ostWordQ, ostrowskiWordEval_cons, shiftedSeq]
    rw [cfDen_succ_eq_mul_add_pred, cfDenPred, show k + (t.length + 1) = k + t.length + 1 by omega]
    ring

private inductive OstStatus2 | strict | maxLast deriving DecidableEq

private instance instFintypeOstStatus2 : Fintype OstStatus2 where
  elems := {.strict, .maxLast}
  complete x := by cases x <;> decide

private def ostStep (dk1 : ℕ) : OstStatus2 → ℕ → Option OstStatus2
  | .strict, a => if a < dk1 then some .strict else if a = dk1 then some .maxLast else none
  | .maxLast, a => if a = 0 then some .strict else none

private def ValidStatus (d : ℕ → ℕ) (k : ℕ) : OstStatus2 → List ℕ → Prop
  | .strict, w => IsValidOstrowskiWord (shiftedSeq d k) w
  | .maxLast, w =>
    0 < w.length ∧ ostrowskiWordDigit w 0 = d (k + 1) ∧
      (∀ i < w.length, 1 ≤ i → ostrowskiWordDigit w i ≤ d (k + (i + 1))) ∧
      (∀ i < w.length, 1 ≤ i → ostrowskiWordDigit w i = d (k + (i + 1)) →
        ostrowskiWordDigit w (i - 1) = 0)

private theorem validStatus_zero_strict_iff (d : ℕ → ℕ) (w : List ℕ) :
    ValidStatus d 0 .strict w ↔ IsValidOstrowskiWord d w := by
  simp [ValidStatus, shiftedSeq_zero]

private theorem validStatus_append_of_ostStep {d : ℕ → ℕ} (hd : ∀ j ≥ 1, 1 ≤ d j)
    {k : ℕ} {st st' : OstStatus2} {u : List ℕ} {a : ℕ}
    (hu : ValidStatus d (k + 1) st u) (hstep : ostStep (d (k + 1)) st a = some st') :
    ValidStatus d k st' (u ++ [a]) := by
  cases st with
  | strict =>
    rw [ValidStatus, isValidOstrowskiWord_iff, isValidOstrowski_iff] at hu
    simp only [ostStep] at hstep
    split_ifs at hstep with hlt heq
    · cases hstep
      rw [ValidStatus, isValidOstrowskiWord_iff, isValidOstrowski_iff]
      refine ⟨fun _ ↦ by simpa [ostWordDigit_append_zero, shiftedSeq] using hlt,
        fun i hi h1 ↦ ?_, fun i hi h1 hmax ↦ ?_⟩
      · rcases i with _ | j; · omega
        rw [List.length_append, List.length_singleton] at hi
        rw [ostWordDigit_append_succ]
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have h0 := hu.1 (by omega)
          simp only [shiftedSeq] at h0 ⊢
          rw [show k + (0 + 1 + 1) = k + 1 + 1 by omega]; omega
        · have h0 := hu.2.1 j (by omega) hj; simp only [shiftedSeq] at h0 ⊢
          rwa [show k + (j + 1 + 1) = k + 1 + (j + 1) by omega]
      · rcases i with _ | j; · omega
        rw [List.length_append, List.length_singleton] at hi
        rw [ostWordDigit_append_succ] at hmax
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have h0 := hu.1 (by omega); simp only [shiftedSeq] at h0 hmax
          rw [show k + (0 + 1 + 1) = k + 1 + 1 by omega] at hmax; omega
        · have h0 := hu.2.2 j (by omega) hj (by
            simp only [shiftedSeq] at hmax ⊢
            rwa [show k + 1 + (j + 1) = k + (j + 1 + 1) by omega])
          have hj1 : j + 1 - 1 = (j - 1) + 1 := by omega
          rw [hj1, ostWordDigit_append_succ]; exact h0
    · cases hstep
      refine ⟨by simp, by simpa [ostWordDigit_append_zero] using heq,
        fun i hi h1 ↦ ?_, fun i hi h1 hmax ↦ ?_⟩
      · rcases i with _ | j; · omega
        rw [List.length_append, List.length_singleton] at hi
        rw [ostWordDigit_append_succ]
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have h0 := hu.1 (by omega); simp only [shiftedSeq] at h0
          rw [show k + (0 + 1 + 1) = k + 1 + 1 by omega]; omega
        · have h0 := hu.2.1 j (by omega) hj; simp only [shiftedSeq] at h0
          rwa [show k + (j + 1 + 1) = k + 1 + (j + 1) by omega]
      · rcases i with _ | j; · omega
        rw [List.length_append, List.length_singleton] at hi
        rw [ostWordDigit_append_succ] at hmax
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have h0 := hu.1 (by omega); simp only [shiftedSeq] at h0
          rw [show k + (0 + 1 + 1) = k + 1 + 1 by omega] at hmax; omega
        · have h0 := hu.2.2 j (by omega) hj (by
            simp only [shiftedSeq]; rwa [show k + 1 + (j + 1) = k + (j + 1 + 1) by omega])
          have hj1 : j + 1 - 1 = (j - 1) + 1 := by omega
          rw [hj1, ostWordDigit_append_succ]; exact h0
  | maxLast =>
    rcases hu with ⟨hlen, h0, hle, hrule⟩
    simp only [ostStep] at hstep
    split_ifs at hstep with ha0
    · cases hstep; subst ha0
      rw [ValidStatus, isValidOstrowskiWord_iff, isValidOstrowski_iff]
      refine ⟨fun _ ↦ by
          simpa [ostWordDigit_append_zero, shiftedSeq] using
            Nat.lt_of_lt_of_le Nat.zero_lt_one (hd (k + 1) (by omega)),
        fun i hi h1 ↦ ?_, fun i hi h1 hmax ↦ ?_⟩
      · rcases i with _ | j; · omega
        rw [List.length_append, List.length_singleton] at hi
        rw [ostWordDigit_append_succ]
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp only [shiftedSeq]
          rw [show k + (0 + 1 + 1) = k + 1 + 1 by omega]; omega
        · have h1' := hle j (by omega) hj; simp only [shiftedSeq]
          rwa [show k + (j + 1 + 1) = k + 1 + (j + 1) by omega]
      · rcases i with _ | j; · omega
        rw [List.length_append, List.length_singleton] at hi
        rw [ostWordDigit_append_succ] at hmax
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp [ostWordDigit_append_zero]
        · have h1' := hrule j (by omega) hj (by
            simp only [shiftedSeq] at hmax
            rwa [show k + 1 + (j + 1) = k + (j + 1 + 1) by omega])
          have hj1 : j + 1 - 1 = (j - 1) + 1 := by omega
          rw [hj1, ostWordDigit_append_succ]; exact h1'

private theorem exists_validStatus_of_append {d : ℕ → ℕ} (hd : ∀ j ≥ 1, 1 ≤ d j)
    {k : ℕ} {st' : OstStatus2} {u : List ℕ} {a : ℕ}
    (hw : ValidStatus d k st' (u ++ [a])) :
    ∃ st : OstStatus2, ValidStatus d (k + 1) st u ∧ ostStep (d (k + 1)) st a = some st' := by
  cases st' with
  | strict =>
    rw [ValidStatus, isValidOstrowskiWord_iff, isValidOstrowski_iff] at hw
    have ha_lt : a < d (k + 1) := by
      simpa [ostWordDigit_append_zero, shiftedSeq] using hw.1 (by simp)
    have hle_u : ∀ j < u.length, 1 ≤ j → ostrowskiWordDigit u j ≤ d (k + 1 + (j + 1)) := by
      intro j hj h1
      have := hw.2.1 (j + 1) (by simp; omega) (by omega)
      simpa [ostWordDigit_append_succ, shiftedSeq,
        show k + (j + 1 + 1) = k + 1 + (j + 1) by omega] using this
    have hrule_u : ∀ j < u.length, 1 ≤ j → ostrowskiWordDigit u j = d (k + 1 + (j + 1)) →
        ostrowskiWordDigit u (j - 1) = 0 := by
      intro j hj h1 hmax
      have := hw.2.2 (j + 1) (by simp; omega) (by omega) (by
        simp [ostWordDigit_append_succ, shiftedSeq,
          show k + (j + 1 + 1) = k + 1 + (j + 1) by omega, hmax])
      have hj1 : j + 1 - 1 = (j - 1) + 1 := by omega
      rwa [hj1, ostWordDigit_append_succ] at this
    by_cases hu0 : 0 < u.length ∧ ostrowskiWordDigit u 0 = d (k + 2)
    · have ha0 : a = 0 := by
        have := hw.2.2 1 (by simp; omega) (by omega)
          (by simpa [ostWordDigit_append_succ, shiftedSeq] using hu0.2)
        simpa [ostWordDigit_append_zero] using this
      exact ⟨.maxLast, ⟨hu0.1, hu0.2, hle_u, hrule_u⟩, by simp [ostStep, ha0]⟩
    · refine ⟨.strict, ?_, by simp [ostStep, ha_lt]⟩
      rw [ValidStatus, isValidOstrowskiWord_iff, isValidOstrowski_iff]
      refine ⟨fun hlen ↦ ?_, hle_u, hrule_u⟩
      have h0le : ostrowskiWordDigit u 0 ≤ d (k + 2) := by
        simpa [ostWordDigit_append_succ, shiftedSeq] using hw.2.1 1 (by simp; omega) (by omega)
      simp only [shiftedSeq]; rw [show k + 1 + 1 = k + 2 by omega]; omega
  | maxLast =>
    rcases hw with ⟨_, ha_eq, hle, hrule⟩
    have ha_eq' : a = d (k + 1) := by simpa [ostWordDigit_append_zero] using ha_eq
    have ha_pos : 1 ≤ a := by rw [ha_eq']; exact hd (k + 1) (by omega)
    refine ⟨.strict, ?_, by simp [ostStep, ha_eq']⟩
    rw [ValidStatus, isValidOstrowskiWord_iff, isValidOstrowski_iff]
    refine ⟨fun hlen ↦ ?_, fun j hj h1 ↦ ?_, fun j hj h1 hmax ↦ ?_⟩
    · have h0le : ostrowskiWordDigit u 0 ≤ d (k + 2) := by
        simpa [ostWordDigit_append_succ] using hle 1 (by simp; omega) (by omega)
      have hne : ostrowskiWordDigit u 0 ≠ d (k + 2) := by
        intro heq
        have h1 := hrule 1 (by simp; omega) (by omega)
          (by simpa [ostWordDigit_append_succ] using heq)
        rw [Nat.sub_self, ostWordDigit_append_zero] at h1; omega
      simp only [shiftedSeq]; rw [show k + 1 + 1 = k + 2 by omega]; omega
    · have := hle (j + 1) (by simp; omega) (by omega)
      simpa [ostWordDigit_append_succ, shiftedSeq,
        show k + (j + 1 + 1) = k + 1 + (j + 1) by omega] using this
    · have := hrule (j + 1) (by simp; omega) (by omega) (by
        simp [ostWordDigit_append_succ, shiftedSeq,
          show k + (j + 1 + 1) = k + 1 + (j + 1) by omega, hmax])
      have hj1 : j + 1 - 1 = (j - 1) + 1 := by omega
      rwa [hj1, ostWordDigit_append_succ] at this

private noncomputable def ostErr (β : ℝ) (k : ℕ) (w : List ℕ) : ℝ :=
  (ostWordQ (Dynamics.cfPartQuotNat β) k w : ℝ) * Int.fract (Dynamics.cfIter β k) -
    (ostWordP (Dynamics.cfPartQuotNat β) k w : ℝ)

private theorem fract_cfIter_pos {β : ℝ} (hβ : Irrational β) (k : ℕ) :
    0 < Int.fract (Dynamics.cfIter β k) := by
  have hirr := Dynamics.irrational_cfIter hβ k
  have hne : Int.fract (Dynamics.cfIter β k) ≠ 0 := by
    intro h; rw [Int.fract_eq_zero_iff] at h; rcases h with ⟨m, hm⟩; exact hirr ⟨m, hm⟩
  exact lt_of_le_of_ne (Int.fract_nonneg _) hne.symm

private theorem gauss_mul_eq_one {β : ℝ} (hβ : Irrational β) (k : ℕ) :
    Int.fract (Dynamics.cfIter β k) *
      ((Dynamics.cfPartQuotNat β (k + 1) : ℝ) + Int.fract (Dynamics.cfIter β (k + 1))) = 1 := by
  have hxpos := fract_cfIter_pos hβ k
  have h1 : (1 : ℤ) ≤ Dynamics.cfPartQuot β (k + 1) := Dynamics.one_le_cfPartQuot_succ hβ k
  have hcast : (Dynamics.cfPartQuotNat β (k + 1) : ℝ) = (⌊Dynamics.cfIter β (k + 1)⌋ : ℝ) := by
    rw [Dynamics.cfPartQuotNat_def, ← Dynamics.cfPartQuot_def]
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [hcast, Int.floor_add_fract, Dynamics.cfIter_succ, mul_inv_cancel₀ hxpos.ne']

private theorem ostErr_append_singleton {β : ℝ} (hβ : Irrational β) (k : ℕ) (u : List ℕ) (a : ℕ) :
    ostErr β k (u ++ [a]) =
      Int.fract (Dynamics.cfIter β k) * ((a : ℝ) - ostErr β (k + 1) u) := by
  have hgm := gauss_mul_eq_one hβ k
  simp only [ostErr, ostWordQ_append_singleton, ostWordP_append_singleton, Nat.cast_add,
    Nat.cast_mul]
  linear_combination (ostWordQ (Dynamics.cfPartQuotNat β) (k + 1) u : ℝ) * hgm

private theorem ostErr_bounds {β : ℝ} (hβ : Irrational β) :
    ∀ (w : List ℕ) (k : ℕ) (st : OstStatus2),
      ValidStatus (Dynamics.cfPartQuotNat β) k st w →
      match st with
      | .strict => -Int.fract (Dynamics.cfIter β k) < ostErr β k w ∧
          ostErr β k w < 1 - Int.fract (Dynamics.cfIter β k)
      | .maxLast => 0 < ostErr β k w ∧ ostErr β k w < 1 := by
  intro w; induction w using List.reverseRecOn with
  | nil =>
    intro k st hw
    cases st with
    | strict =>
      have h0 := fract_cfIter_pos hβ k; have h1 := Int.fract_lt_one (Dynamics.cfIter β k)
      simp only [ostErr, ostWordQ, ostWordP, ostrowskiWordEval_nil, List.length_nil,
        ostrowskiNumEval_zero, Nat.cast_zero, zero_mul, sub_zero]
      exact ⟨by linarith, by linarith⟩
    | maxLast => exact absurd hw.1 (by simp)
  | append_singleton u a ih =>
    intro k st' hw
    have hd : ∀ j ≥ 1, 1 ≤ Dynamics.cfPartQuotNat β j := fun j hj ↦ by
      rcases j with _ | n; · omega
      exact Dynamics.one_le_cfPartQuotNat_succ hβ n
    rcases exists_validStatus_of_append hd hw with ⟨st, hu, hstep⟩
    have hrec := ih (k + 1) st hu
    have hfk0 := fract_cfIter_pos hβ k
    have hfk1 := fract_cfIter_pos hβ (k + 1)
    have hgm := gauss_mul_eq_one hβ k
    rw [ostErr_append_singleton hβ k u a]
    cases st with
    | strict =>
      dsimp only at hrec
      simp only [ostStep] at hstep
      split_ifs at hstep with hlt heq
      · cases hstep; dsimp only
        have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        have hale : (a : ℝ) + 1 ≤ (Dynamics.cfPartQuotNat β (k + 1) : ℝ) := by
          exact_mod_cast (by omega : a + 1 ≤ Dynamics.cfPartQuotNat β (k + 1))
        constructor <;> nlinarith
      · cases hstep; dsimp only
        have hd1 : (1 : ℝ) ≤ (Dynamics.cfPartQuotNat β (k + 1) : ℝ) := by
          exact_mod_cast hd (k + 1) (by omega)
        have haeq : (a : ℝ) = (Dynamics.cfPartQuotNat β (k + 1) : ℝ) := by exact_mod_cast heq
        constructor <;> nlinarith
    | maxLast =>
      dsimp only at hrec
      simp only [ostStep] at hstep
      split_ifs at hstep with ha0
      · cases hstep; subst ha0; dsimp only
        have hfk0_lt1 := Int.fract_lt_one (Dynamics.cfIter β k)
        simp only [Nat.cast_zero, zero_sub]
        constructor <;> nlinarith

private theorem abs_ostErr_lt_one {β : ℝ} (hβ : Irrational β) {k : ℕ} {st : OstStatus2}
    {w : List ℕ} (hw : ValidStatus (Dynamics.cfPartQuotNat β) k st w) : |ostErr β k w| < 1 := by
  have hb := ostErr_bounds hβ w k st hw
  have h0 := fract_cfIter_pos hβ k
  have h1 := Int.fract_lt_one (Dynamics.cfIter β k)
  cases st with
  | strict => dsimp only at hb; rw [abs_lt]; constructor <;> linarith
  | maxLast => dsimp only at hb; rw [abs_lt]; constructor <;> linarith

private def parStep (p : Fin 3) (a : ℕ) : Fin 3 :=
  if a = 0 then (if p = 0 then 0 else if p = 1 then 2 else 1) else 1

private def parVal (w : List ℕ) : Fin 3 := w.foldl parStep 0
private def parOff (p : Fin 3) : ℤ := if p = 2 then 1 else 0

private theorem fin3_trichotomy (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private theorem parVal_append_singleton (u : List ℕ) (a : ℕ) :
    parVal (u ++ [a]) = parStep (parVal u) a := by simp [parVal]

private theorem ostErr_sign_of_parVal {β : ℝ} (hβ : Irrational β) :
    ∀ (w : List ℕ) (k : ℕ) (st : OstStatus2),
      ValidStatus (Dynamics.cfPartQuotNat β) k st w →
      (parVal w = 0 → ostErr β k w = 0) ∧
      (parVal w = 1 → 0 < ostErr β k w) ∧
      (parVal w = 2 → ostErr β k w < 0) := by
  intro w; induction w using List.reverseRecOn with
  | nil =>
    intro k _ _
    refine ⟨fun _ ↦ by simp [ostErr, ostWordQ, ostWordP], fun h ↦ by simp [parVal] at h,
      fun h ↦ by simp [parVal] at h⟩
  | append_singleton u a ih =>
    intro k st' hw
    have hd : ∀ j ≥ 1, 1 ≤ Dynamics.cfPartQuotNat β j := fun j hj ↦ by
      rcases j with _ | n; · omega
      exact Dynamics.one_le_cfPartQuotNat_succ hβ n
    rcases exists_validStatus_of_append hd hw with ⟨st, hu, _⟩
    have hrec := ih (k + 1) st hu
    have habs := (abs_lt.mp (abs_ostErr_lt_one hβ hu)).2
    have hfk0 := fract_cfIter_pos hβ k
    rw [parVal_append_singleton, ostErr_append_singleton hβ k u a]
    by_cases ha0 : a = 0
    · subst ha0
      rcases fin3_trichotomy (parVal u) with h0 | h1 | h2
      · simp only [parStep, h0, ↓reduceIte, Nat.cast_zero, zero_sub]
        exact ⟨fun _ ↦ by rw [hrec.1 h0, neg_zero, mul_zero],
          fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      · simp only [parStep, h1, ↓reduceIte, Nat.cast_zero, zero_sub]
        have hgt := hrec.2.1 h1
        exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ by nlinarith⟩
      · simp only [parStep, h2, ↓reduceIte, Nat.cast_zero, zero_sub]
        have hlt := hrec.2.2 h2
        exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by nlinarith, fun h ↦ absurd h (by decide)⟩
    · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
      simp only [parStep, ha0, ↓reduceIte]
      exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ by nlinarith, fun h ↦ absurd h (by decide)⟩

private theorem floor_ostWordQ_mul_fract {β : ℝ} (hβ : Irrational β) {w : List ℕ}
    (hw : IsValidOstrowskiWord (Dynamics.cfPartQuotNat β) w) :
    ⌊(ostWordQ (Dynamics.cfPartQuotNat β) 0 w : ℝ) * Int.fract β⌋ =
      (ostWordP (Dynamics.cfPartQuotNat β) 0 w : ℤ) - parOff (parVal w) := by
  have hw' : ValidStatus (Dynamics.cfPartQuotNat β) 0 .strict w :=
    (validStatus_zero_strict_iff _ _).mpr hw
  have hb := ostErr_bounds hβ w 0 .strict hw'
  have hs := ostErr_sign_of_parVal hβ w 0 .strict hw'
  have h1 := Int.fract_lt_one β
  have h0 : 0 < Int.fract β := by simpa [Dynamics.cfIter_zero] using fract_cfIter_pos hβ 0
  simp only [ostErr, Dynamics.cfIter_zero] at hb hs
  rw [Int.floor_eq_iff]
  rcases fin3_trichotomy (parVal w) with hp0 | hp1 | hp2
  · have heq := hs.1 hp0; rw [parOff, hp0]; simp only [show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    push_cast; constructor <;> linarith
  · have hgt := hs.2.1 hp1; rw [parOff, hp1]; simp only [show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    push_cast; constructor <;> linarith
  · have hlt := hs.2.2 hp2; rw [parOff, hp2]; simp only [↓reduceIte]
    push_cast; constructor <;> linarith

/-! ### Part 2: Finite-Set Fixed-Point Closure and Periodic Phase Indexing -/

private theorem finsetIterStep_fixed {T : Type*} [Fintype T]
    {f : Finset T → Finset T} (hmono : Monotone f) {S₀ : Finset T} (hsub : S₀ ⊆ f S₀) :
    f (f^[Fintype.card T] S₀) = f^[Fintype.card T] S₀ ∧
      ∀ k : ℕ, f^[k] S₀ ⊆ f^[Fintype.card T] S₀ := by
  classical
  have hstep : ∀ k, f^[k] S₀ ⊆ f^[k + 1] S₀ := by
    intro k; induction k with
    | zero => simpa using hsub
    | succ k ih => simpa only [Function.iterate_succ_apply'] using hmono ih
  have hchain : ∀ {a b}, a ≤ b → f^[a] S₀ ⊆ f^[b] S₀ := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => simp
    | succ d ih => exact Finset.Subset.trans ih (hstep (a + d))
  have hfix : f (f^[Fintype.card T] S₀) = f^[Fintype.card T] S₀ := by
    by_contra hne
    have hstrict : ∀ k ≤ Fintype.card T, (f^[k] S₀).card < (f^[k + 1] S₀).card := by
      intro k hk
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hstep k, fun heq ↦ hne ?_⟩
      have heq' : ∀ d, f^[k + d] S₀ = f^[k] S₀ := by
        intro d; induction d with
        | zero => rfl
        | succ d ih =>
          rw [show k + (d + 1) = (k + d) + 1 by omega, Function.iterate_succ_apply', ih,
            ← Function.iterate_succ_apply' (f := f) (n := k), ← heq]
      have h1 := heq' (Fintype.card T - k)
      have h2 := heq' (Fintype.card T - k + 1)
      rw [Nat.add_sub_of_le hk] at h1
      rw [show k + (Fintype.card T - k + 1) = Fintype.card T + 1 by omega,
        Function.iterate_succ_apply'] at h2
      exact h2.trans h1.symm
    have hcard : ∀ k ≤ Fintype.card T + 1, k ≤ (f^[k] S₀).card := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih => have hlt := hstrict k (by omega); have := ih (by omega); omega
    have hbig := hcard (Fintype.card T + 1) (le_refl _)
    have hle := Finset.card_le_univ (f^[Fintype.card T + 1] S₀)
    omega
  refine ⟨hfix, fun k ↦ ?_⟩
  by_cases hk : k ≤ Fintype.card T
  · exact hchain hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show Fintype.card T ≤ k by omega)
    rw [add_comm, Function.iterate_add_apply]
    have hconst : ∀ j, f^[j] (f^[Fintype.card T] S₀) = f^[Fintype.card T] S₀ := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, hfix]
    rw [hconst]

private def phaseOfNat (s m : ℕ) (hm : 0 < m) (k : ℕ) : Fin s ⊕ Fin m :=
  if h : k < s then Sum.inl ⟨k, h⟩ else Sum.inr ⟨(k - s) % m, Nat.mod_lt _ hm⟩

private theorem phaseOfNat_zero (s m : ℕ) (hs : 0 < s) (hm : 0 < m) :
    phaseOfNat s m hm 0 = Sum.inl ⟨0, hs⟩ := by simp [phaseOfNat, hs]

private def nextPhase (s m : ℕ) (hm : 0 < m) : Fin s ⊕ Fin m → Fin s ⊕ Fin m
  | Sum.inl ⟨j, _⟩ => if h : j + 1 < s then Sum.inl ⟨j + 1, h⟩ else Sum.inr ⟨0, hm⟩
  | Sum.inr ⟨r, _⟩ => Sum.inr ⟨(r + 1) % m, Nat.mod_lt _ hm⟩

private theorem nextPhase_phaseOfNat (s m : ℕ) (hm : 0 < m) (k : ℕ) :
    nextPhase s m hm (phaseOfNat s m hm k) = phaseOfNat s m hm (k + 1) := by
  simp only [phaseOfNat]
  by_cases h1 : k < s
  · simp only [h1, ↓reduceDIte, nextPhase]
    by_cases h2 : k + 1 < s
    · simp [h2]
    · have hk : k + 1 = s := by omega
      simp [hk]
  · have h2 : ¬ (k + 1 < s) := by omega
    simp only [h1, h2, ↓reduceDIte, nextPhase]
    congr 1; apply Fin.ext; dsimp only
    rw [show k + 1 - s = (k - s) + 1 by omega, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private def dPhase (d : ℕ → ℕ) (s : ℕ) {m : ℕ} : Fin s ⊕ Fin m → ℕ
  | Sum.inl ⟨j, _⟩ => d (j + 1)
  | Sum.inr ⟨r, _⟩ => d (s + r + 1)

private theorem dPhase_phaseOfNat {d : ℕ → ℕ} {s m : ℕ} (hm : 0 < m)
    (hper : ∀ n ≥ s, d (n + m + 1) = d (n + 1)) (k : ℕ) :
    dPhase d s (phaseOfNat s m hm k) = d (k + 1) := by
  simp only [phaseOfNat]
  split_ifs with h
  · rfl
  · simp only [dPhase]
    have hshift : ∀ q n, s ≤ n → d (n + q * m + 1) = d (n + 1) := by
      intro q; induction q with
      | zero => intro n _; simp
      | succ q ih =>
        intro n hn
        rw [show n + (q + 1) * m + 1 = (n + q * m) + m + 1 by ring, hper _ (by omega), ih n hn]
    have hdiv : s + (k - s) % m + ((k - s) / m) * m = k := by
      have := Nat.div_add_mod (k - s) m; rw [mul_comm] at this; omega
    rw [← hshift ((k - s) / m) (s + (k - s) % m) (by omega), hdiv]

private theorem exists_periodic_params {β : ℝ} (hβ : Real.IsQuadraticIrrational β) :
    ∃ s m : ℕ, 1 ≤ s ∧ 1 ≤ m ∧
      ∀ n ≥ s, Dynamics.cfPartQuotNat β (n + m + 1) = Dynamics.cfPartQuotNat β (n + 1) := by
  rcases hβ.exists_eventuallyPeriodic_cfDigit with ⟨s₀, m, hm, _, hper⟩
  refine ⟨s₀ + 1, m, by omega, hm, fun n hn ↦ ?_⟩
  rw [Dynamics.cfPartQuotNat_succ, Dynamics.cfPartQuotNat_succ, ← GenContFract.cfDigit_succ,
    ← GenContFract.cfDigit_succ]
  exact hper n (by omega)

/-! ### Part 3: The Carry-Tracking Multiplier Automaton (`exists_mulCarryDFAO`) -/

private abbrev CarryTuple (s m M : ℕ) :=
  (Fin s ⊕ Fin m) × Fin (4 * M + 1) × Fin (6 * M + 1) × OstStatus2 × OstStatus2 × Fin 3 × Fin 3

private def dVal (M : ℕ) (i : Fin (4 * M + 1)) : ℤ := (i.val : ℤ) - 2 * (M : ℤ)
private def nVal (M : ℕ) (i : Fin (6 * M + 1)) : ℤ := (i.val : ℤ) - 3 * (M : ℤ)

private def carryRel (d : ℕ → ℕ) (s m C M : ℕ) (hm : 0 < m)
    (t : CarryTuple s m M) (a : Fin (C + 1)) (t' : CarryTuple s m M) : Prop :=
  nextPhase s m hm t'.1 = t.1 ∧
  ∃ x : Fin (C + 1),
    dVal M t'.2.1 = (dPhase d s t'.1 : ℤ) * dVal M t.2.1 + nVal M t.2.2.1 +
      (M : ℤ) * (a.val : ℤ) - (x.val : ℤ) ∧
    nVal M t'.2.2.1 = dVal M t.2.1 ∧
    ostStep (dPhase d s t'.1) t.2.2.2.1 a.val = some t'.2.2.2.1 ∧
    ostStep (dPhase d s t'.1) t.2.2.2.2.1 x.val = some t'.2.2.2.2.1 ∧
    t'.2.2.2.2.2.1 = parStep t.2.2.2.2.2.1 a.val ∧
    t'.2.2.2.2.2.2 = parStep t.2.2.2.2.2.2 x.val

private noncomputable def carryStep (d : ℕ → ℕ) (s m C M : ℕ) (hm : 0 < m)
    (S : Finset (CarryTuple s m M)) (a : Fin (C + 1)) : Finset (CarryTuple s m M) := by
  classical
  exact Finset.univ.filter fun t' ↦ ∃ t ∈ S, carryRel d s m C M hm t a t'

private theorem carryStep_mono (d : ℕ → ℕ) (s m C M : ℕ) (hm : 0 < m) (a : Fin (C + 1)) :
    Monotone (fun S ↦ carryStep d s m C M hm S a) := by
  classical
  intro S₁ S₂ hS t' ht'
  simp only [carryStep, Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
  rcases ht' with ⟨t, ht, hrel⟩; exact ⟨t, hS ht, hrel⟩

private noncomputable def carryBaseStart (s m M : ℕ) : Finset (CarryTuple s m M) := by
  classical
  exact Finset.univ.image fun p : Fin s ⊕ Fin m ↦
    (p, ⟨2 * M, by omega⟩, ⟨3 * M, by omega⟩, .strict, .strict, 0, 0)

private theorem carryBaseStart_subset_step_zero {d : ℕ → ℕ} (hd : ∀ j ≥ 1, 1 ≤ d j)
    (s m C M : ℕ) (hm : 0 < m) :
    carryBaseStart s m M ⊆
      carryStep d s m C M hm (carryBaseStart s m M) ⟨0, Nat.zero_lt_succ C⟩ := by
  classical
  intro t' ht'
  simp only [carryBaseStart, Finset.mem_image, Finset.mem_univ, true_and] at ht'
  rcases ht' with ⟨p, rfl⟩
  simp only [carryStep, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpos : 0 < dPhase d s p := by
    cases p with | inl j => exact hd _ (by omega) | inr r => exact hd _ (by omega)
  refine ⟨(nextPhase s m hm p, ⟨2 * M, by omega⟩, ⟨3 * M, by omega⟩, .strict, .strict, 0, 0),
    Finset.mem_image.mpr ⟨nextPhase s m hm p, Finset.mem_univ _, rfl⟩, rfl,
    ⟨0, Nat.zero_lt_succ C⟩, by simp [dVal, nVal], by simp [dVal, nVal],
    by simp [ostStep, hpos], by simp [ostStep, hpos], rfl, rfl⟩

private theorem carry_sound_aux {d : ℕ → ℕ} (hd : ∀ j ≥ 1, 1 ≤ d j)
    {s m C M : ℕ} (hm : 0 < m) (hper : ∀ n ≥ s, d (n + m + 1) = d (n + 1)) :
    ∀ (w : List (Fin (C + 1))) (k : ℕ) (t : CarryTuple s m M),
      t ∈ w.foldl (carryStep d s m C M hm) (carryBaseStart s m M) →
      t.1 = phaseOfNat s m hm k →
      ∃ e : List ℕ, e.length = w.length ∧
        ValidStatus d k t.2.2.2.1 (w.map Fin.val) ∧
        ValidStatus d k t.2.2.2.2.1 e ∧
        dVal M t.2.1 = (M : ℤ) * (ostWordQ d k (w.map Fin.val) : ℤ) - (ostWordQ d k e : ℤ) ∧
        nVal M t.2.2.1 = (M : ℤ) * (ostWordP d k (w.map Fin.val) : ℤ) - (ostWordP d k e : ℤ) ∧
        t.2.2.2.2.2.1 = parVal (w.map Fin.val) ∧
        t.2.2.2.2.2.2 = parVal e := by
  intro w; induction w using List.reverseRecOn with
  | nil =>
    intro k t ht _
    classical
    simp only [List.foldl_nil, carryBaseStart, Finset.mem_image, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨p, rfl⟩
    exact ⟨[], rfl, isValidOstrowskiWord_nil _, isValidOstrowskiWord_nil _,
      by simp [dVal, ostWordQ], by simp [nVal, ostWordP], rfl, rfl⟩
  | append_singleton u a ih =>
    intro k t' ht' hph'
    classical
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at ht'
    simp only [carryStep, Finset.mem_filter, Finset.mem_univ, true_and] at ht'
    rcases ht' with ⟨t, ht, hnext, x, hdEq, hnEq, hstW, hstE, hparW, hparE⟩
    have hph : t.1 = phaseOfNat s m hm (k + 1) := by rw [← hnext, hph', nextPhase_phaseOfNat]
    rcases ih (k + 1) t ht hph with ⟨e, hlen, hVW, hVE, hdIH, hnIH, hpWIH, hpEIH⟩
    have hdp : dPhase d s t'.1 = d (k + 1) := by rw [hph', dPhase_phaseOfNat hm hper]
    rw [hdp] at hdEq hstW hstE
    refine ⟨e ++ [x.val], by simp [hlen], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [List.map_append] using validStatus_append_of_ostStep hd hVW hstW
    · exact validStatus_append_of_ostStep hd hVE hstE
    · simp only [List.map_append, List.map_singleton, ostWordQ_append_singleton]
      rw [hdEq, hdIH, hnIH]; push_cast; ring
    · simp only [List.map_append, List.map_singleton, ostWordP_append_singleton]
      rw [hnEq, hdIH]
    · simp [List.map_append, parVal_append_singleton, hparW, hpWIH]
    · simp [parVal_append_singleton, hparE, hpEIH]

private theorem carry_system_bounds {M : ℕ} (hM : 1 ≤ M) {Qr Qp βr : ℝ}
    (hQr : 0 < Qr) (hQp0 : 0 ≤ Qp) (hQp : Qp ≤ Qr) (hβ0 : 0 < βr) (hβ1 : βr < 1)
    {D N : ℤ} (hlin_lo : -(M : ℝ) * Qr < Qr * (D : ℝ) + Qp * (N : ℝ))
    (hlin_hi : Qr * (D : ℝ) + Qp * (N : ℝ) < Qr)
    (hε_lo : -((M : ℝ) + 1) < (D : ℝ) * βr - (N : ℝ))
    (hε_hi : (D : ℝ) * βr - (N : ℝ) < (M : ℝ) + 1) :
    -(2 * (M : ℤ)) ≤ D ∧ D ≤ 2 * (M : ℤ) ∧ -(3 * (M : ℤ)) ≤ N ∧ N ≤ 3 * (M : ℤ) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hD_id : (Qr + Qp * βr) * (D : ℝ) =
      (Qr * (D : ℝ) + Qp * (N : ℝ)) + Qp * ((D : ℝ) * βr - (N : ℝ)) := by ring
  have hQpε_hi : Qp * ((D : ℝ) * βr - (N : ℝ)) ≤ Qr * ((M : ℝ) + 1) :=
    le_trans (mul_le_mul_of_nonneg_left hε_hi.le hQp0)
      (mul_le_mul_of_nonneg_right hQp (by linarith))
  have hQpε_lo : -(Qr * ((M : ℝ) + 1)) ≤ Qp * ((D : ℝ) * βr - (N : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hε_lo.le hQp0
    have h2 : -(Qr * ((M : ℝ) + 1)) ≤ -(Qp * ((M : ℝ) + 1)) := by
      linarith [mul_le_mul_of_nonneg_right hQp (show (0 : ℝ) ≤ (M : ℝ) + 1 by linarith)]
    linarith
  have hQrM : Qr ≤ (M : ℝ) * Qr := by simpa using mul_le_mul_of_nonneg_right hM1 hQr.le
  have hD_hi : (D : ℝ) < 2 * (M : ℝ) + 1 := by
    by_cases hD0 : (0 : ℝ) ≤ (D : ℝ)
    · have h1 : Qr * (D : ℝ) ≤ (Qr + Qp * βr) * (D : ℝ) := by
        have : 0 ≤ Qp * βr * (D : ℝ) := mul_nonneg (mul_nonneg hQp0 hβ0.le) hD0
        linarith
      have h2 : Qr * (D : ℝ) < Qr * (2 * (M : ℝ) + 1) := by linarith
      exact lt_of_mul_lt_mul_left h2 hQr.le
    · linarith
  have hD_lo : -(2 * (M : ℝ) + 1) < (D : ℝ) := by
    by_cases hD0 : (D : ℝ) ≤ 0
    · have h1 : (Qr + Qp * βr) * (D : ℝ) ≤ Qr * (D : ℝ) := by
        have : Qp * βr * (D : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hQp0 hβ0.le) hD0
        linarith
      have h2 : Qr * (-(2 * (M : ℝ) + 1)) < Qr * (D : ℝ) := by linarith
      exact lt_of_mul_lt_mul_left h2 hQr.le
    · linarith
  have hD_le : D ≤ 2 * (M : ℤ) := by
    have : D < 2 * (M : ℤ) + 1 := by exact_mod_cast hD_hi
    omega
  have hD_ge : -(2 * (M : ℤ)) ≤ D := by
    have : -(2 * (M : ℤ) + 1) < D := by exact_mod_cast hD_lo
    omega
  have hDR_le : (D : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hD_le
  have hDR_ge : -(2 * (M : ℝ)) ≤ (D : ℝ) := by exact_mod_cast hD_ge
  have hDβ_le : (D : ℝ) * βr ≤ 2 * (M : ℝ) := by
    by_cases hD0 : (0 : ℝ) ≤ (D : ℝ)
    · exact le_trans (mul_le_mul_of_nonneg_left hβ1.le hD0) (by linarith)
    · have : (D : ℝ) * βr ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hD0) hβ0.le
      linarith
  have hDβ_ge : -(2 * (M : ℝ)) ≤ (D : ℝ) * βr := by
    by_cases hD0 : (0 : ℝ) ≤ (D : ℝ)
    · have : 0 ≤ (D : ℝ) * βr := mul_nonneg hD0 hβ0.le
      linarith
    · have h1 : -(2 * (M : ℝ)) * βr ≤ (D : ℝ) * βr := mul_le_mul_of_nonneg_right hDR_ge hβ0.le
      have h2 : -(2 * (M : ℝ)) ≤ -(2 * (M : ℝ)) * βr := by
        have := mul_le_mul_of_nonneg_left hβ1.le (show (0 : ℝ) ≤ 2 * (M : ℝ) by linarith)
        linarith
      linarith
  have hN_le : N ≤ 3 * (M : ℤ) := by
    have : N < 3 * (M : ℤ) + 1 := by exact_mod_cast (show (N : ℝ) < 3 * (M : ℝ) + 1 by linarith)
    omega
  have hN_ge : -(3 * (M : ℤ)) ≤ N := by
    have : -(3 * (M : ℤ) + 1) < N := by
      exact_mod_cast (show -(3 * (M : ℝ) + 1) < (N : ℝ) by linarith)
    omega
  exact ⟨hD_ge, hD_le, hN_ge, hN_le⟩

private theorem carry_bounds_at_prefix {β : ℝ} (hβ : Irrational β) {M : ℕ} (hM : 1 ≤ M)
    {u v e₁ e₂ : List ℕ} (hvlen : e₂.length = v.length)
    (hw : IsValidOstrowskiWord (Dynamics.cfPartQuotNat β) (u ++ v))
    (he : IsValidOstrowskiWord (Dynamics.cfPartQuotNat β) (e₁ ++ e₂))
    {stW stE : OstStatus2}
    (hu : ValidStatus (Dynamics.cfPartQuotNat β) v.length stW u)
    (he₁ : ValidStatus (Dynamics.cfPartQuotNat β) v.length stE e₁)
    (hbal : (M : ℤ) * (ostWordQ (Dynamics.cfPartQuotNat β) 0 (u ++ v) : ℤ) =
      (ostWordQ (Dynamics.cfPartQuotNat β) 0 (e₁ ++ e₂) : ℤ)) :
    -(2 * (M : ℤ)) ≤
        (M : ℤ) * (ostWordQ (Dynamics.cfPartQuotNat β) v.length u : ℤ) -
          (ostWordQ (Dynamics.cfPartQuotNat β) v.length e₁ : ℤ) ∧
      (M : ℤ) * (ostWordQ (Dynamics.cfPartQuotNat β) v.length u : ℤ) -
          (ostWordQ (Dynamics.cfPartQuotNat β) v.length e₁ : ℤ) ≤ 2 * (M : ℤ) ∧
      -(3 * (M : ℤ)) ≤
        (M : ℤ) * (ostWordP (Dynamics.cfPartQuotNat β) v.length u : ℤ) -
          (ostWordP (Dynamics.cfPartQuotNat β) v.length e₁ : ℤ) ∧
      (M : ℤ) * (ostWordP (Dynamics.cfPartQuotNat β) v.length u : ℤ) -
          (ostWordP (Dynamics.cfPartQuotNat β) v.length e₁ : ℤ) ≤ 3 * (M : ℤ) := by
  set d := Dynamics.cfPartQuotNat β
  set r := v.length
  set Qr := GenContFract.cfDen (fun j ↦ d (j + 1)) r
  set Qp := cfDenPred (fun j ↦ d (j + 1)) r
  set D : ℤ := (M : ℤ) * (ostWordQ d r u : ℤ) - (ostWordQ d r e₁ : ℤ)
  set N : ℤ := (M : ℤ) * (ostWordP d r u : ℤ) - (ostWordP d r e₁ : ℤ)
  have hd : ∀ j ≥ 1, 1 ≤ d j := fun j hj ↦ by
    rcases j with _ | n; · omega
    exact Dynamics.one_le_cfPartQuotNat_succ hβ n
  have hQr_pos : (0 : ℝ) < (Qr : ℝ) := by
    exact_mod_cast GenContFract.one_le_cfDen (fun j ↦ hd (j + 1) (by omega)) r
  have hQp_le : (Qp : ℝ) ≤ (Qr : ℝ) := by
    rcases r with _ | m
    · simp [Qp, Qr, cfDenPred]
    · exact_mod_cast cfDen_le_succ hd m
  have hv_valid : IsValidOstrowskiWord d v := by
    clear hbal hu he₁; induction u with
    | nil => simpa using hw
    | cons _ _ ih => exact ih hw.of_cons
  have he2_valid : IsValidOstrowskiWord d e₂ := by
    clear hbal hu he₁; induction e₁ with
    | nil => simpa using he
    | cons _ _ ih => exact ih he.of_cons
  have hv_lt : (ostWordQ d 0 v : ℝ) < (Qr : ℝ) := by
    rw [ostWordQ_zero]; exact_mod_cast ostrowskiWordEval_lt_cfDen hv_valid
  have he2_lt : (ostWordQ d 0 e₂ : ℝ) < (Qr : ℝ) := by
    rw [ostWordQ_zero]
    have := ostrowskiWordEval_lt_cfDen he2_valid; rw [hvlen] at this; exact_mod_cast this
  have hq1 := ostWordQ_append d 0 u v
  have hq2 := ostWordQ_append d 0 e₁ e₂
  simp only [Nat.zero_add] at hq1 hq2
  rw [hvlen] at hq2
  have hlin : (Qr : ℝ) * (D : ℝ) + (Qp : ℝ) * (N : ℝ) =
      (ostWordQ d 0 e₂ : ℝ) - (M : ℝ) * (ostWordQ d 0 v : ℝ) := by
    have hZ : (Qr : ℤ) * D + (Qp : ℤ) * N =
        (ostWordQ d 0 e₂ : ℤ) - (M : ℤ) * (ostWordQ d 0 v : ℤ) := by
      have hq1Z : (ostWordQ d 0 (u ++ v) : ℤ) =
          (Qr : ℤ) * (ostWordQ d r u : ℤ) + (Qp : ℤ) * (ostWordP d r u : ℤ) +
            (ostWordQ d 0 v : ℤ) := by exact_mod_cast hq1
      have hq2Z : (ostWordQ d 0 (e₁ ++ e₂) : ℤ) =
          (Qr : ℤ) * (ostWordQ d r e₁ : ℤ) + (Qp : ℤ) * (ostWordP d r e₁ : ℤ) +
            (ostWordQ d 0 e₂ : ℤ) := by exact_mod_cast hq2
      have hdiff : (Qr : ℤ) * D + (Qp : ℤ) * N -
          ((ostWordQ d 0 e₂ : ℤ) - (M : ℤ) * (ostWordQ d 0 v : ℤ)) =
          (M : ℤ) * (ostWordQ d 0 (u ++ v) : ℤ) - (ostWordQ d 0 (e₁ ++ e₂) : ℤ) := by
        rw [hq1Z, hq2Z]; dsimp only [D, N]; ring
      linarith
    exact_mod_cast hZ
  have herr_u := abs_lt.mp (abs_ostErr_lt_one hβ hu)
  have herr_e := abs_lt.mp (abs_ostErr_lt_one hβ he₁)
  set βr := Int.fract (Dynamics.cfIter β r)
  have herr_diff : (D : ℝ) * βr - (N : ℝ) = (M : ℝ) * ostErr β r u - ostErr β r e₁ := by
    simp only [D, N, ostErr]; push_cast; ring
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hε_lo : -((M : ℝ) + 1) < (D : ℝ) * βr - (N : ℝ) := by
    rw [herr_diff]
    have := mul_lt_mul_of_pos_left herr_u.1 hMpos; linarith
  have hε_hi : (D : ℝ) * βr - (N : ℝ) < (M : ℝ) + 1 := by
    rw [herr_diff]
    have := mul_lt_mul_of_pos_left herr_u.2 hMpos; linarith
  have hlin_lo : -(M : ℝ) * (Qr : ℝ) < (Qr : ℝ) * (D : ℝ) + (Qp : ℝ) * (N : ℝ) := by
    rw [hlin]
    have h1 := mul_lt_mul_of_pos_left hv_lt hMpos
    have h2 : (0 : ℝ) ≤ (ostWordQ d 0 e₂ : ℝ) := Nat.cast_nonneg _
    linarith
  have hlin_hi : (Qr : ℝ) * (D : ℝ) + (Qp : ℝ) * (N : ℝ) < (Qr : ℝ) := by
    rw [hlin]
    have h1 : (0 : ℝ) ≤ (M : ℝ) * (ostWordQ d 0 v : ℝ) := mul_nonneg hMpos.le (Nat.cast_nonneg _)
    linarith
  exact carry_system_bounds hM hQr_pos (Nat.cast_nonneg _) hQp_le (fract_cfIter_pos hβ r)
    (Int.fract_lt_one _) hlin_lo hlin_hi hε_lo hε_hi

private theorem carry_complete_aux {β : ℝ} (hβ : Irrational β) {s m C M : ℕ}
    (hm : 0 < m) (hM : 1 ≤ M)
    (hper : ∀ n ≥ s, Dynamics.cfPartQuotNat β (n + m + 1) = Dynamics.cfPartQuotNat β (n + 1))
    {w e : List (Fin (C + 1))}
    (hw : IsValidOstrowskiWord (Dynamics.cfPartQuotNat β) (w.map Fin.val))
    (he : IsValidOstrowskiWord (Dynamics.cfPartQuotNat β) (e.map Fin.val))
    (hbal : (M : ℤ) * (ostWordQ (Dynamics.cfPartQuotNat β) 0 (w.map Fin.val) : ℤ) =
      (ostWordQ (Dynamics.cfPartQuotNat β) 0 (e.map Fin.val) : ℤ)) :
    ∀ (u v : List (Fin (C + 1))) (e₁ e₂ : List (Fin (C + 1))),
      w = u ++ v → e = e₁ ++ e₂ → e₁.length = u.length → e₂.length = v.length →
      ∀ (stW stE : OstStatus2),
        ValidStatus (Dynamics.cfPartQuotNat β) v.length stW (u.map Fin.val) →
        ValidStatus (Dynamics.cfPartQuotNat β) v.length stE (e₁.map Fin.val) →
        ∃ t ∈ u.foldl (carryStep (Dynamics.cfPartQuotNat β) s m C M hm) (carryBaseStart s m M),
          t.1 = phaseOfNat s m hm v.length ∧
          dVal M t.2.1 =
            (M : ℤ) * (ostWordQ (Dynamics.cfPartQuotNat β) v.length (u.map Fin.val) : ℤ) -
              (ostWordQ (Dynamics.cfPartQuotNat β) v.length (e₁.map Fin.val) : ℤ) ∧
          nVal M t.2.2.1 =
            (M : ℤ) * (ostWordP (Dynamics.cfPartQuotNat β) v.length (u.map Fin.val) : ℤ) -
              (ostWordP (Dynamics.cfPartQuotNat β) v.length (e₁.map Fin.val) : ℤ) ∧
          t.2.2.2.1 = stW ∧ t.2.2.2.2.1 = stE ∧
          t.2.2.2.2.2.1 = parVal (u.map Fin.val) ∧ t.2.2.2.2.2.2 = parVal (e₁.map Fin.val) := by
  have hd : ∀ j ≥ 1, 1 ≤ Dynamics.cfPartQuotNat β j := fun j hj ↦ by
    rcases j with _ | n; · omega
    exact Dynamics.one_le_cfPartQuotNat_succ hβ n
  intro u; induction u using List.reverseRecOn with
  | nil =>
    intro v e₁ e₂ _ _ he1len _ stW stE hu he1
    cases e₁ with
    | cons _ _ => simp at he1len
    | nil =>
      cases stW with
      | maxLast => exact absurd hu.1 (by simp)
      | strict =>
        cases stE with
        | maxLast => exact absurd he1.1 (by simp)
        | strict =>
          classical
          refine ⟨(phaseOfNat s m hm v.length, ⟨2 * M, by omega⟩, ⟨3 * M, by omega⟩,
            .strict, .strict, 0, 0), ?_, rfl, by simp [dVal, ostWordQ], by simp [nVal, ostWordP],
            rfl, rfl, rfl, rfl⟩
          exact Finset.mem_image.mpr ⟨phaseOfNat s m hm v.length, Finset.mem_univ _, rfl⟩
  | append_singleton u₀ a ih =>
    intro v e₁ e₂ hwu hee he1len he2len stW' stE' hu' he1'
    rcases List.eq_nil_or_concat e₁ with rfl | ⟨e₀, x, rfl⟩
    · simp at he1len
    simp only [List.concat_eq_append] at hee he1len he1' ⊢
    have he0len : e₀.length = u₀.length := by simp at he1len; omega
    have hw_split : w = u₀ ++ (a :: v) := by rw [hwu]; simp
    have he_split : e = e₀ ++ (x :: e₂) := by rw [hee]; simp
    have hu'm : ValidStatus (Dynamics.cfPartQuotNat β) v.length stW' (u₀.map Fin.val ++ [a.val])
      := by
      simpa [List.map_append] using hu'
    have he1'm : ValidStatus (Dynamics.cfPartQuotNat β) v.length stE' (e₀.map Fin.val ++ [x.val])
      := by
      simpa [List.map_append] using he1'
    rcases exists_validStatus_of_append hd hu'm with ⟨stW, hu0, hstW⟩
    rcases exists_validStatus_of_append hd he1'm with ⟨stE, he0, hstE⟩
    rcases ih (a :: v) e₀ (x :: e₂) hw_split he_split he0len (by simp [he2len]) stW stE
        (by simpa using hu0) (by simpa using he0) with
      ⟨t, ht, hph, hdEq, hnEq, htW, htE, hparW, hparE⟩
    have hbnd := carry_bounds_at_prefix hβ hM (u := (u₀ ++ [a]).map Fin.val)
      (v := v.map Fin.val) (e₁ := (e₀ ++ [x]).map Fin.val) (e₂ := e₂.map Fin.val)
      (by simp [he2len]) (by rw [← List.map_append, ← hwu]; exact hw)
      (by rw [← List.map_append, ← hee]; exact he)
      (by simpa using hu') (by simpa using he1')
      (by rw [← List.map_append, ← hwu, ← List.map_append, ← hee]; exact hbal)
    simp only [List.length_map] at hbnd
    set D : ℤ := (M : ℤ) * (ostWordQ (Dynamics.cfPartQuotNat β) v.length
        ((u₀ ++ [a]).map Fin.val) : ℤ) -
      (ostWordQ (Dynamics.cfPartQuotNat β) v.length ((e₀ ++ [x]).map Fin.val) : ℤ)
    set N : ℤ := (M : ℤ) * (ostWordP (Dynamics.cfPartQuotNat β) v.length
        ((u₀ ++ [a]).map Fin.val) : ℤ) -
      (ostWordP (Dynamics.cfPartQuotNat β) v.length ((e₀ ++ [x]).map Fin.val) : ℤ)
    have hD_idx : (D + 2 * (M : ℤ)).toNat < 4 * M + 1 := by omega
    have hN_idx : (N + 3 * (M : ℤ)).toNat < 6 * M + 1 := by omega
    let t' : CarryTuple s m M := (phaseOfNat s m hm v.length, ⟨(D + 2 * M).toNat, hD_idx⟩,
      ⟨(N + 3 * M).toNat, hN_idx⟩, stW', stE', parVal ((u₀ ++ [a]).map Fin.val),
      parVal ((e₀ ++ [x]).map Fin.val))
    have hdVal' : dVal M t'.2.1 = D := by simp only [t', dVal]; omega
    have hnVal' : nVal M t'.2.2.1 = N := by simp only [t', nVal]; omega
    refine ⟨t', ?_, rfl, hdVal', hnVal', rfl, rfl, rfl, rfl⟩
    classical
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [carryStep, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨t, ht, ?_, x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [t', List.length_cons] at hph ⊢; rw [nextPhase_phaseOfNat, hph]
    · rw [hdVal', dPhase_phaseOfNat hm hper]
      simp only [D, List.map_append, List.map_singleton, ostWordQ_append_singleton]
      simp only [List.length_cons] at hdEq hnEq; rw [hdEq, hnEq]; push_cast; ring
    · rw [hnVal']
      simp only [N, List.map_append, List.map_singleton, ostWordP_append_singleton]
      simp only [List.length_cons] at hdEq; rw [hdEq]
    · rw [dPhase_phaseOfNat hm hper, htW]; exact hstW
    · rw [dPhase_phaseOfNat hm hper, htE]; exact hstE
    · simp [t', List.map_append, parVal_append_singleton, hparW]
    · simp [t', List.map_append, parVal_append_singleton, hparE]

/-- For any quadratic irrational `β`, partial-quotient bound `C`, and multiplier `M ≥ 1`, there
exists a finite-state DFAO over `Fin (C + 1)` with a leading-zero self-loop at `start` that
evaluates `⌊M * [w]_β * Int.fract β⌋₊ - M * ⌊[w]_β * Int.fract β⌋₊` on every valid Ostrowski
`β`-word `w`. -/
theorem exists_mulCarryDFAO {β : ℝ} (hβ : Real.IsQuadraticIrrational β)
    {C : ℕ} (hC : ∀ k ≥ 1, Dynamics.cfPartQuotNat β k ≤ C) {M : ℕ} (hM : 1 ≤ M) :
    ∃ (σ : Type) (_ : Fintype σ) (A : TauCeti.DFAO (Fin (C + 1)) σ (Fin M)),
      A.step A.start ⟨0, Nat.zero_lt_succ C⟩ = A.start ∧
      ∀ w : List (Fin (C + 1)), IsValidOstrowskiFinWord (Dynamics.cfPartQuotNat β) w →
        (A.output (A.eval w)).val =
          ⌊(M : ℝ) * (ostrowskiFinWordEval (Dynamics.cfPartQuotNat β) w : ℝ) * Int.fract β⌋₊ -
            M * ⌊(ostrowskiFinWordEval (Dynamics.cfPartQuotNat β) w : ℝ) * Int.fract β⌋₊ := by
  classical
  have hirr := hβ.irrational
  have hd : ∀ j ≥ 1, 1 ≤ Dynamics.cfPartQuotNat β j := fun j hj ↦ by
    rcases j with _ | n; · omega
    exact Dynamics.one_le_cfPartQuotNat_succ hirr n
  rcases exists_periodic_params hβ with ⟨s, m, hs, hm, hper⟩
  set d := Dynamics.cfPartQuotNat β
  set f : Finset (CarryTuple s m M) → Finset (CarryTuple s m M) :=
    fun S ↦ carryStep d s m C M hm S ⟨0, Nat.zero_lt_succ C⟩
  have hfix := finsetIterStep_fixed (carryStep_mono d s m C M hm ⟨0, Nat.zero_lt_succ C⟩)
    (carryBaseStart_subset_step_zero hd s m C M hm)
  set N0 := Fintype.card (CarryTuple s m M)
  set startSet := f^[N0] (carryBaseStart s m M)
  let isBal : CarryTuple s m M → Prop := fun t ↦
    t.1 = Sum.inl ⟨0, hs⟩ ∧ dVal M t.2.1 = 0 ∧ t.2.2.2.1 = .strict ∧ t.2.2.2.2.1 = .strict
  let digitOf : CarryTuple s m M → ℤ := fun t ↦
    -nVal M t.2.2.1 + (M : ℤ) * parOff t.2.2.2.2.2.1 - parOff t.2.2.2.2.2.2
  let A : TauCeti.DFAO (Fin (C + 1)) (Finset (CarryTuple s m M)) (Fin M) :=
    { step := carryStep d s m C M hm
      start := startSet
      output := fun S ↦
        if h : ∃ t ∈ S, isBal t ∧ 0 ≤ digitOf t ∧ digitOf t < (M : ℤ) then
          ⟨(digitOf h.choose).toNat, by have := h.choose_spec.2.2; omega⟩
        else ⟨0, hM⟩ }
  refine ⟨Finset (CarryTuple s m M), inferInstance, A, hfix.1, fun w hw ↦ ?_⟩
  have hw' : IsValidOstrowskiWord d (w.map Fin.val) := (isValidOstrowskiFinWord_iff d w).mp hw
  have heval_eq : A.eval w = w.foldl (carryStep d s m C M hm) startSet := dfao_eval_eq_foldl A w
  have hiter_rep : ∀ K, (List.replicate K (⟨0, Nat.zero_lt_succ C⟩ : Fin (C + 1))).foldl
      (carryStep d s m C M hm) (carryBaseStart s m M) = f^[K] (carryBaseStart s m M) := by
    intro K; induction K with
    | zero => rfl
    | succ K ih =>
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Function.iterate_succ_apply']
  have hfold_mono : ∀ (u : List (Fin (C + 1))) {S₁ S₂ : Finset (CarryTuple s m M)}, S₁ ⊆ S₂ →
      u.foldl (carryStep d s m C M hm) S₁ ⊆ u.foldl (carryStep d s m C M hm) S₂ := by
    intro u S₁ S₂ hS; induction u using List.reverseRecOn with
    | nil => exact hS
    | append_singleton u₀ a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact carryStep_mono d s m C M hm a ih
  set q := ostrowskiFinWordEval d w
  have htarget_lt : ⌊(M : ℝ) * (q : ℝ) * Int.fract β⌋₊ - M * ⌊(q : ℝ) * Int.fract β⌋₊ < M := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hlt : (M : ℝ) * (q : ℝ) * Int.fract β <
        ((M * (⌊(q : ℝ) * Int.fract β⌋₊ + 1) : ℕ) : ℝ) := by
      push_cast; rw [mul_assoc]
      exact mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) hMpos
    have hf : ⌊(M : ℝ) * (q : ℝ) * Int.fract β⌋₊ < M * ⌊(q : ℝ) * Int.fract β⌋₊ + M := by
      rw [show M * ⌊(q : ℝ) * Int.fract β⌋₊ + M = M * (⌊(q : ℝ) * Int.fract β⌋₊ + 1) by ring,
        Nat.floor_lt (mul_nonneg (mul_nonneg hMpos.le (Nat.cast_nonneg q)) (Int.fract_nonneg β))]
      exact hlt
    omega
  have htarget_Z : ((⌊(M : ℝ) * (q : ℝ) * Int.fract β⌋₊ -
      M * ⌊(q : ℝ) * Int.fract β⌋₊ : ℕ) : ℤ) =
      ⌊(M : ℝ) * (q : ℝ) * Int.fract β⌋ - (M : ℤ) * ⌊(q : ℝ) * Int.fract β⌋ := by
    have hq_nn : 0 ≤ (q : ℝ) * Int.fract β := mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)
    have hMq_nn : 0 ≤ (M : ℝ) * (q : ℝ) * Int.fract β :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg q)) (Int.fract_nonneg β)
    have hle : M * ⌊(q : ℝ) * Int.fract β⌋₊ ≤ ⌊(M : ℝ) * (q : ℝ) * Int.fract β⌋₊ := by
      rw [Nat.le_floor_iff hMq_nn]; push_cast; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.floor_le hq_nn) (Nat.cast_nonneg M)
    rw [Nat.cast_sub hle, Nat.cast_mul, Int.natCast_floor_eq_floor hMq_nn,
      Int.natCast_floor_eq_floor hq_nn]
  have hsound : ∀ t ∈ A.eval w, isBal t →
      digitOf t = ((⌊(M : ℝ) * (q : ℝ) * Int.fract β⌋₊ -
        M * ⌊(q : ℝ) * Int.fract β⌋₊ : ℕ) : ℤ) := by
    intro t ht hbal
    have ht' : t ∈ (List.replicate N0 (⟨0, Nat.zero_lt_succ C⟩ : Fin (C + 1)) ++ w).foldl
        (carryStep d s m C M hm) (carryBaseStart s m M) := by
      rw [List.foldl_append, hiter_rep N0]; exact heval_eq ▸ ht
    have hph0 : t.1 = phaseOfNat s m hm 0 := by rw [phaseOfNat_zero s m hs hm]; exact hbal.1
    rcases carry_sound_aux hd hm hper
        (List.replicate N0 (⟨0, Nat.zero_lt_succ C⟩ : Fin (C + 1)) ++ w) 0 t
        ht' hph0 with ⟨e, _, hVW, hVE, hdEq, hnEq, hparW, hparE⟩
    rw [hbal.2.2.1, validStatus_zero_strict_iff] at hVW
    rw [hbal.2.2.2, validStatus_zero_strict_iff] at hVE
    have hmap : (List.replicate N0 (⟨0, Nat.zero_lt_succ C⟩ : Fin (C + 1)) ++ w).map Fin.val =
        List.replicate N0 0 ++ w.map Fin.val := by simp
    rw [hmap] at hVW hdEq hnEq hparW
    have hqW : ostWordQ d 0 (List.replicate N0 0 ++ w.map Fin.val) = q := by
      rw [ostWordQ_zero, ostrowskiWordEval_replicate_zero_append]; rfl
    have hqE : ostWordQ d 0 e = M * q := by rw [hbal.2.1, hqW] at hdEq; omega
    have hfW := floor_ostWordQ_mul_fract hirr hVW
    have hfE := floor_ostWordQ_mul_fract hirr hVE
    rw [hqW] at hfW; rw [hqE, Nat.cast_mul] at hfE
    rw [htarget_Z, hfE, hfW]; simp only [digitOf, hnEq, hparW, hparE]; ring
  have hex : ∃ t ∈ A.eval w, isBal t ∧ 0 ≤ digitOf t ∧ digitOf t < (M : ℤ) := by
    set K := 2 * M
    set w' : List (Fin (C + 1)) := List.replicate K ⟨0, Nat.zero_lt_succ C⟩ ++ w
    have hw'_map : w'.map Fin.val = List.replicate K 0 ++ w.map Fin.val := by simp [w']
    have hw'_valid : IsValidOstrowskiWord d (w'.map Fin.val) := by
      rw [hw'_map]; clear hsound; induction K with
      | zero => simpa using hw'
      | succ k ih =>
        rw [List.replicate_succ,
          List.cons_append]; exact (isValidOstrowskiWord_zero_cons hd _).mpr ih
    have hq_lt : q < Dynamics.convDen β w.length := by
      rw [Dynamics.convDen_def]; simpa [q, List.length_map] using ostrowskiWordEval_lt_cfDen hw'
    have hMq_lt : M * q < GenContFract.cfDen (fun j ↦ d (j + 1)) (K + w.length) := by
      have h2m := PaperLib.Dynamics.two_pow_mul_convDen_le hirr w.length M
      have hMle : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
      rw [Dynamics.convDen_def] at h2m
      have h1 : M * q < M * Dynamics.convDen β w.length := Nat.mul_lt_mul_of_pos_left hq_lt hM
      rw [Dynamics.convDen_def] at h1
      have h2 : M * GenContFract.cfDen (fun j ↦ d (j + 1)) w.length ≤
          2 ^ M * GenContFract.cfDen (fun j ↦ d (j + 1)) w.length := Nat.mul_le_mul_right _ hMle
      rw [show K + w.length = w.length + 2 * M by omega]; exact lt_of_lt_of_le h1 (h2.trans h2m)
    rcases existsUnique_ostrowskiWord hd (K + w.length) hMq_lt with
      ⟨eN, ⟨heN_len, heN_valid, heN_eval⟩, _⟩
    have heN_le : ∀ x ∈ eN, x ≤ C := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
      have hidx : eN.length - 1 - j < eN.length := by omega
      have hdig : ostrowskiWordDigit eN (eN.length - 1 - j) = eN[j] := by
        rw [ostWordDigit_eq]
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa using hidx : eN.length - 1 - j < eN.reverse.length),
          Option.getD_some, List.getElem_reverse]
        congr 1; omega
      rw [← hdig]
      have hv := (isValidOstrowski_iff _ _ _).mp ((isValidOstrowskiWord_iff _ _).mp heN_valid)
      rcases Nat.eq_zero_or_pos (eN.length - 1 - j) with h0 | hpos
      · rw [h0]; exact le_trans (Nat.le_of_lt (hv.1 (by omega))) (hC 1 (by omega))
      · exact le_trans (hv.2.1 _ hidx hpos) (hC _ (by omega))
    let e : List (Fin (C + 1)) :=
      eN.map fun x ↦ if h : x ≤ C then ⟨x, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.zero_lt_succ C⟩
    have he_map : e.map Fin.val = eN := by
      simp only [e, List.map_map]
      have hmap_id : ∀ l : List ℕ, (∀ x ∈ l, x ≤ C) →
          l.map (Fin.val ∘ fun x ↦ if h : x ≤ C then ⟨x, Nat.lt_succ_of_le h⟩
            else ⟨0, Nat.zero_lt_succ C⟩) = l := by
        intro l hl; induction l with
        | nil => rfl
        | cons y ys ih =>
          have hy : y ≤ C := hl y (by simp)
          simp only [List.map_cons, Function.comp_apply, hy, ↓reduceDIte]
          exact congrArg (y :: ·) (ih fun z hz ↦ hl z (by simp [hz]))
      exact hmap_id eN heN_le
    have he_len : e.length = w'.length := by simp [e, w', heN_len]
    have hbal_eq : (M : ℤ) * (ostWordQ d 0 (w'.map Fin.val) : ℤ) =
        (ostWordQ d 0 (e.map Fin.val) : ℤ) := by
      rw [hw'_map, he_map, ostWordQ_zero, ostWordQ_zero, ostrowskiWordEval_replicate_zero_append,
        heN_eval]; push_cast; rfl
    rcases carry_complete_aux hirr hm hM hper hw'_valid (he_map ▸ heN_valid) hbal_eq
        w' [] e [] (by simp) (by simp) he_len rfl .strict .strict
        ((validStatus_zero_strict_iff d _).mpr hw'_valid)
        ((validStatus_zero_strict_iff d _).mpr (he_map ▸ heN_valid)) with
      ⟨t, ht, hph, hdEq, _, hstW, hstE, _, _⟩
    have ht_eval : t ∈ A.eval w := by
      rw [heval_eq]; apply hfold_mono w (hfix.2 K)
      rwa [← hiter_rep K, ← List.foldl_append]
    simp only [List.length_nil] at hph hdEq
    have ht_bal : isBal t :=
      ⟨by rwa [phaseOfNat_zero s m hs hm] at hph, by linarith, hstW, hstE⟩
    have hdig := hsound t ht_eval ht_bal
    exact ⟨t, ht_eval, ht_bal, by omega, by omega⟩
  simp only [A, hex, ↓reduceDIte]
  have hspec := hex.choose_spec
  have hdig := hsound hex.choose hspec.1 hspec.2.1
  omega

/-! ### Part 4: The Modular Floor Automaton (`exists_modFloorDFAO`) -/

private abbrev ModTuple (s m c : ℕ) :=
  (Fin s ⊕ Fin m) × Fin c × Fin c × OstStatus2 × Fin 3

private def modRel (d : ℕ → ℕ) (s m C c : ℕ) (hm : 0 < m) (hc : 0 < c)
    (t : ModTuple s m c) (a : Fin (C + 1)) (t' : ModTuple s m c) : Prop :=
  nextPhase s m hm t'.1 = t.1 ∧
  t'.2.1 = ⟨(dPhase d s t'.1 * t.2.1.val + t.2.2.1.val + a.val) % c, Nat.mod_lt _ hc⟩ ∧
  t'.2.2.1 = t.2.1 ∧
  ostStep (dPhase d s t'.1) t.2.2.2.1 a.val = some t'.2.2.2.1 ∧
  t'.2.2.2.2 = parStep t.2.2.2.2 a.val

private noncomputable def modStep (d : ℕ → ℕ) (s m C c : ℕ) (hm : 0 < m) (hc : 0 < c)
    (S : Finset (ModTuple s m c)) (a : Fin (C + 1)) : Finset (ModTuple s m c) := by
  classical
  exact Finset.univ.filter fun t' ↦ ∃ t ∈ S, modRel d s m C c hm hc t a t'

private theorem modStep_mono (d : ℕ → ℕ) (s m C c : ℕ) (hm : 0 < m) (hc : 0 < c)
    (a : Fin (C + 1)) : Monotone (fun S ↦ modStep d s m C c hm hc S a) := by
  classical
  intro S₁ S₂ hS t' ht'
  simp only [modStep, Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
  rcases ht' with ⟨t, ht, hrel⟩; exact ⟨t, hS ht, hrel⟩

private noncomputable def modBaseStart (s m c : ℕ) (hc : 0 < c) : Finset (ModTuple s m c) := by
  classical
  exact Finset.univ.image fun p : Fin s ⊕ Fin m ↦ (p, ⟨0, hc⟩, ⟨0, hc⟩, .strict, 0)

private theorem modBaseStart_subset_step_zero {d : ℕ → ℕ} (hd : ∀ j ≥ 1, 1 ≤ d j)
    (s m C c : ℕ) (hm : 0 < m) (hc : 0 < c) :
    modBaseStart s m c hc ⊆
      modStep d s m C c hm hc (modBaseStart s m c hc) ⟨0, Nat.zero_lt_succ C⟩ := by
  classical
  intro t' ht'
  simp only [modBaseStart, Finset.mem_image, Finset.mem_univ, true_and] at ht'
  rcases ht' with ⟨p, rfl⟩
  simp only [modStep, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpos : 0 < dPhase d s p := by
    cases p with | inl j => exact hd _ (by omega) | inr r => exact hd _ (by omega)
  exact ⟨(nextPhase s m hm p, ⟨0, hc⟩, ⟨0, hc⟩, .strict, 0),
    Finset.mem_image.mpr ⟨nextPhase s m hm p, Finset.mem_univ _, rfl⟩,
    rfl, by simp, rfl, by simp [ostStep, hpos], rfl⟩

private theorem mod_sound_aux {d : ℕ → ℕ} (hd : ∀ j ≥ 1, 1 ≤ d j)
    {s m C c : ℕ} (hm : 0 < m) (hc : 0 < c) (hper : ∀ n ≥ s, d (n + m + 1) = d (n + 1)) :
    ∀ (w : List (Fin (C + 1))) (k : ℕ) (t : ModTuple s m c),
      t ∈ w.foldl (modStep d s m C c hm hc) (modBaseStart s m c hc) →
      t.1 = phaseOfNat s m hm k →
      ValidStatus d k t.2.2.2.1 (w.map Fin.val) ∧
      t.2.1.val = ostWordQ d k (w.map Fin.val) % c ∧
      t.2.2.1.val = ostWordP d k (w.map Fin.val) % c ∧
      t.2.2.2.2 = parVal (w.map Fin.val) := by
  intro w; induction w using List.reverseRecOn with
  | nil =>
    intro k t ht _
    classical
    simp only [List.foldl_nil, modBaseStart, Finset.mem_image, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨p, rfl⟩
    exact ⟨isValidOstrowskiWord_nil _, by simp [ostWordQ], by simp [ostWordP], rfl⟩
  | append_singleton u a ih =>
    intro k t' ht' hph'
    classical
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at ht'
    simp only [modStep, Finset.mem_filter, Finset.mem_univ, true_and] at ht'
    rcases ht' with ⟨t, ht, hnext, hqEq, hpEq, hst, hpar⟩
    have hph : t.1 = phaseOfNat s m hm (k + 1) := by rw [← hnext, hph', nextPhase_phaseOfNat]
    rcases ih (k + 1) t ht hph with ⟨hV, hqIH, hpIH, hparIH⟩
    have hdp : dPhase d s t'.1 = d (k + 1) := by rw [hph', dPhase_phaseOfNat hm hper]
    have hqVal : t'.2.1.val = (d (k + 1) * t.2.1.val + t.2.2.1.val + a.val) % c := by
      simpa [hdp] using congrArg Fin.val hqEq
    rw [hdp] at hst
    refine ⟨by simpa [List.map_append] using validStatus_append_of_ostStep hd hV hst, ?_, ?_, ?_⟩
    · simp only [List.map_append, List.map_singleton, ostWordQ_append_singleton, hqVal, hqIH, hpIH]
      simp [Nat.add_mod, Nat.mul_mod]
    · simp only [List.map_append, List.map_singleton, ostWordP_append_singleton, hpEq, hqIH]
    · simp [List.map_append, parVal_append_singleton, hpar, hparIH]

private theorem mod_complete_aux {d : ℕ → ℕ} (hd : ∀ j ≥ 1, 1 ≤ d j)
    {s m C c : ℕ} (hm : 0 < m) (hc : 0 < c) (hper : ∀ n ≥ s, d (n + m + 1) = d (n + 1)) :
    ∀ (u : List (Fin (C + 1))) (k : ℕ) (st : OstStatus2),
      ValidStatus d k st (u.map Fin.val) →
      ∃ t ∈ u.foldl (modStep d s m C c hm hc) (modBaseStart s m c hc),
        t.1 = phaseOfNat s m hm k ∧ t.2.2.2.1 = st := by
  intro u; induction u using List.reverseRecOn with
  | nil =>
    intro k st hu
    cases st with
    | maxLast => exact absurd hu.1 (by simp)
    | strict =>
      classical
      exact ⟨(phaseOfNat s m hm k, ⟨0, hc⟩, ⟨0, hc⟩, .strict, 0),
        Finset.mem_image.mpr ⟨phaseOfNat s m hm k, Finset.mem_univ _, rfl⟩, rfl, rfl⟩
  | append_singleton u₀ a ih =>
    intro k st' hu'
    have hu'm : ValidStatus d k st' (u₀.map Fin.val ++ [a.val]) := by
      simpa [List.map_append] using hu'
    rcases exists_validStatus_of_append hd hu'm with ⟨st, hu0, hst⟩
    rcases ih (k + 1) st hu0 with ⟨t, ht, hph, hst_eq⟩
    let t' : ModTuple s m c :=
      (phaseOfNat s m hm k,
       ⟨(dPhase d s (phaseOfNat s m hm k) * t.2.1.val + t.2.2.1.val + a.val) % c, Nat.mod_lt _ hc⟩,
       t.2.1, st', parStep t.2.2.2.2 a.val)
    refine ⟨t', ?_, rfl, rfl⟩
    classical
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [modStep, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨t, ht, by rw [nextPhase_phaseOfNat, hph], rfl, rfl, ?_, rfl⟩
    rw [dPhase_phaseOfNat hm hper, hst_eq]; exact hst

/-- For any quadratic irrational `β`, alphabet bound `C`, and modulus `c ≥ 1`, there exists
a finite-state DFAO over `Fin (C + 1)` with a leading-zero self-loop at `start` that outputs
`([w]_β % c, ⌊[w]_β * Int.fract β⌋₊ % c)` on every valid Ostrowski `β`-word `w`. -/
theorem exists_modFloorDFAO {β : ℝ} (hβ : Real.IsQuadraticIrrational β) (C : ℕ)
    {c : ℕ} (hc : 1 ≤ c) :
    ∃ (σ : Type) (_ : Fintype σ) (A : TauCeti.DFAO (Fin (C + 1)) σ (Fin c × Fin c)),
      A.step A.start ⟨0, Nat.zero_lt_succ C⟩ = A.start ∧
      ∀ w : List (Fin (C + 1)), IsValidOstrowskiFinWord (Dynamics.cfPartQuotNat β) w →
        (A.output (A.eval w)).1.val = ostrowskiFinWordEval (Dynamics.cfPartQuotNat β) w % c ∧
        (A.output (A.eval w)).2.val =
          ⌊(ostrowskiFinWordEval (Dynamics.cfPartQuotNat β) w : ℝ) * Int.fract β⌋₊ % c := by
  classical
  have hirr := hβ.irrational
  have hd : ∀ j ≥ 1, 1 ≤ Dynamics.cfPartQuotNat β j := fun j hj ↦ by
    rcases j with _ | n; · omega
    exact Dynamics.one_le_cfPartQuotNat_succ hirr n
  rcases exists_periodic_params hβ with ⟨s, m, hs, hm, hper⟩
  set d := Dynamics.cfPartQuotNat β
  set f : Finset (ModTuple s m c) → Finset (ModTuple s m c) :=
    fun S ↦ modStep d s m C c hm hc S ⟨0, Nat.zero_lt_succ C⟩
  have hfix := finsetIterStep_fixed (modStep_mono d s m C c hm hc ⟨0, Nat.zero_lt_succ C⟩)
    (modBaseStart_subset_step_zero hd s m C c hm hc)
  set N0 := Fintype.card (ModTuple s m c)
  set startSet := f^[N0] (modBaseStart s m c hc)
  let isFin : ModTuple s m c → Prop := fun t ↦ t.1 = Sum.inl ⟨0, hs⟩ ∧ t.2.2.2.1 = .strict
  let outOf : ModTuple s m c → Fin c × Fin c := fun t ↦
    (t.2.1, ⟨(((t.2.2.1.val : ℤ) - parOff t.2.2.2.2) % (c : ℤ)).toNat, by
      have h1 : 0 ≤ ((t.2.2.1.val : ℤ) - parOff t.2.2.2.2) % (c : ℤ) :=
        Int.emod_nonneg _ (by omega)
      have h2 : ((t.2.2.1.val : ℤ) - parOff t.2.2.2.2) % (c : ℤ) < (c : ℤ) :=
        Int.emod_lt_of_pos _ (by omega)
      omega⟩)
  let A : TauCeti.DFAO (Fin (C + 1)) (Finset (ModTuple s m c)) (Fin c × Fin c) :=
    { step := modStep d s m C c hm hc
      start := startSet
      output := fun S ↦ if h : ∃ t ∈ S, isFin t then outOf h.choose else (⟨0, hc⟩, ⟨0, hc⟩) }
  refine ⟨Finset (ModTuple s m c), inferInstance, A, hfix.1, fun w hw ↦ ?_⟩
  have hw' : IsValidOstrowskiWord d (w.map Fin.val) := (isValidOstrowskiFinWord_iff d w).mp hw
  have heval_eq : A.eval w = w.foldl (modStep d s m C c hm hc) startSet := dfao_eval_eq_foldl A w
  have hiter_rep : ∀ K, (List.replicate K (⟨0, Nat.zero_lt_succ C⟩ : Fin (C + 1))).foldl
      (modStep d s m C c hm hc) (modBaseStart s m c hc) = f^[K] (modBaseStart s m c hc) := by
    intro K; induction K with
    | zero => rfl
    | succ K ih =>
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Function.iterate_succ_apply']
  have hfold_mono : ∀ (u : List (Fin (C + 1))) {S₁ S₂ : Finset (ModTuple s m c)}, S₁ ⊆ S₂ →
      u.foldl (modStep d s m C c hm hc) S₁ ⊆ u.foldl (modStep d s m C c hm hc) S₂ := by
    intro u S₁ S₂ hS; induction u using List.reverseRecOn with
    | nil => exact hS
    | append_singleton u₀ a ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact modStep_mono d s m C c hm hc a ih
  have hex : ∃ t ∈ A.eval w, isFin t := by
    rcases mod_complete_aux hd hm hc hper w 0 .strict
        ((validStatus_zero_strict_iff d _).mpr hw') with ⟨t, ht, hph, hst⟩
    refine ⟨t, ?_, by rwa [phaseOfNat_zero s m hs hm] at hph, hst⟩
    rw [heval_eq]; exact hfold_mono w (hfix.2 0) ht
  simp only [A, hex, ↓reduceDIte]
  have ⟨ht_mem, ht_fin⟩ := hex.choose_spec
  have ht_mem' : hex.choose ∈ (List.replicate N0 (⟨0, Nat.zero_lt_succ C⟩ : Fin (C + 1)) ++ w).foldl
      (modStep d s m C c hm hc) (modBaseStart s m c hc) := by
    rw [List.foldl_append, hiter_rep N0]; exact heval_eq ▸ ht_mem
  have hph0 : hex.choose.1 = phaseOfNat s m hm 0 := by
    rw [phaseOfNat_zero s m hs hm]; exact ht_fin.1
  rcases mod_sound_aux hd hm hc hper (List.replicate N0 (⟨0, Nat.zero_lt_succ C⟩ : Fin (C + 1)) ++
      w) 0 hex.choose ht_mem' hph0 with ⟨hV, hqEq, hpEq, hparEq⟩
  have hmap : (List.replicate N0 (⟨0, Nat.zero_lt_succ C⟩ : Fin (C + 1)) ++ w).map Fin.val =
      List.replicate N0 0 ++ w.map Fin.val := by simp
  rw [hmap] at hV hqEq hpEq hparEq
  rw [ht_fin.2, validStatus_zero_strict_iff] at hV
  have hqW : ostWordQ d 0 (List.replicate N0 0 ++ w.map Fin.val) = ostrowskiFinWordEval d w := by
    rw [ostWordQ_zero, ostrowskiWordEval_replicate_zero_append]; rfl
  have hf := floor_ostWordQ_mul_fract hirr hV
  rw [hqW] at hf hqEq
  have hf_nat : (⌊(ostrowskiFinWordEval d w : ℝ) * Int.fract β⌋₊ : ℤ) =
      (ostWordP d 0 (List.replicate N0 0 ++ w.map Fin.val) : ℤ) -
        parOff (parVal (List.replicate N0 0 ++ w.map Fin.val)) := by
    rw [Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)), hf]
  refine ⟨by dsimp only [outOf]; exact hqEq, ?_⟩
  dsimp only [outOf]
  have hmod : (((hex.choose.2.2.1.val : ℤ) - parOff hex.choose.2.2.2.2) % (c : ℤ)) =
      ((⌊(ostrowskiFinWordEval d w : ℝ) * Int.fract β⌋₊ % c : ℕ) : ℤ) := by
    rw [hpEq, hparEq, Int.natCast_emod, Int.natCast_emod, hf_nat, Int.sub_emod, Int.emod_emod,
      ← Int.sub_emod]
  rw [hmod, Int.toNat_natCast]

end Papers.arxiv_2405_02727
