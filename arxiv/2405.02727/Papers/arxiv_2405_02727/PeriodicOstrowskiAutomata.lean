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
public import Papers.arxiv_2405_02727.ZeckendorfDigits
import all Papers.arxiv_2405_02727.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Ostrowski Base DFAs and Base-2 Digit DFAOs (Figures 8 and 9)

Formalizes the purely periodic Ostrowski base DFAs, Beatty-shift identities, and base-`2` digit
DFAOs from Sections 4.4.2, 4.4.3, and 5.2 (Figures 8 and 9) of Aaron Barnoff, Curtis Bright, and
Jeffrey Shallit, *"Using finite automata to compute the base-`b` representation of the golden ratio
and other quadratic irrationals"* (`arXiv:2405.02727v1`), under standard Lean axioms.

## Main declarations

* **Part 1 (Section 4.4.2 & Figure 9, `β = (√3 - 1)/2 = [0, \overline{2, 1}]`, `α = √3 + 1`)**:
  `wal21OstBaseStep`, `wal21OstBaseDFA`, `wal21OstBaseDFA_accepts_iff`,
  `liveStateCount_wal21OstBaseDFA_accepts`, `wal21OstBaseDFA_card_le_of_accepts_eq`,
  `wal21Step`, `wal21Output`, `wal21DFAO`, `wal21BaseMap`, `wal21BaseRel`,
  `wal21DFAO_hasLeadingZeroLoop`, `wal21DFAO_compute_replicate_zero_append`, `wal21Word`,
  `isValidOstrowskiFinWord_wal21Word`, `isCanonicalOstrowskiWord_wal21Word`,
  `ostrowskiFinWordEval_wal21Word`, `pv1bn_identity`, `pv1an_identity`,
  `baseBDigit_sqrtThreeAddOne_eq`, `wal21DFAO_compute_of_isValidOstrowskiFinWord`,
  `wal21DFAO_computes_sqrtThreeSubOneDivTwo_base2`, `wal21DFAO_computes_sqrtThreeAddOne_base2`,
  `ostrowskiWordEval_wal21_powers_of_two`, `wal21DFAO_pow_two_digits`, `wal21DFAO_isMinimal`,
  `wal21DFAO_card_le`.
* **Part 2 (Section 4.4.3 & Figure 8, `β = (√17 - 3)/4 = [0, \overline{3, 1, 1}]`,
  `α = (√17 + 3)/2`)**:
  `cf0311OstBaseStep`, `cf0311OstBaseDFA`, `cf0311OstBaseDFA_accepts_iff`,
  `liveStateCount_cf0311OstBaseDFA_accepts`, `cf0311OstBaseDFA_card_le_of_accepts_eq`,
  `cf0311Step`, `cf0311Output`, `cf0311DFAO`, `cf0311BaseMap`, `cf0311BaseRel`,
  `cf0311DFAO_hasLeadingZeroLoop`, `cf0311DFAO_compute_replicate_zero_append`, `cf0311Word`,
  `isValidOstrowskiFinWord_cf0311Word`, `isCanonicalOstrowskiWord_cf0311Word`,
  `ostrowskiFinWordEval_cf0311Word`, `pv2bn_identity`, `pv2an_identity`,
  `baseBDigit_sqrt17AddThreeDivTwo_eq`, `cf0311DFAO_compute_of_isValidOstrowskiFinWord`,
  `cf0311DFAO_computes_cf0311_base2`, `cf0311DFAO_computes_sqrt17AddThreeDivTwo_base2`,
  `ostrowskiWordEval_cf0311_powers_of_two`, `cf0311DFAO_pow_two_digits`,
  `cf0311DFAO_isMinimal`, `cf0311DFAO_card_le`.
-/

public section

namespace Papers.arxiv_2405_02727

/-! ### Shared Periodic Ostrowski Helpers -/

private theorem ostrowskiWordDigit_eq (w : List ℕ) (i : ℕ) :
    ostrowskiWordDigit w i = w.reverse.getD i 0 := rfl

private theorem ostrowskiWordDigit_append_zero (w : List ℕ) (a : ℕ) :
    ostrowskiWordDigit (w ++ [a]) 0 = a := by simp [ostrowskiWordDigit_eq]

private theorem ostrowskiWordDigit_append_succ (w : List ℕ) (a i : ℕ) :
    ostrowskiWordDigit (w ++ [a]) (i + 1) = ostrowskiWordDigit w i := by
  simp [ostrowskiWordDigit_eq]

private def IsMaxOstrowskiWord (d : ℕ → ℕ) (w : List ℕ) : Prop :=
  0 < w.length ∧ ostrowskiWordDigit w 0 = d 1 ∧
    (∀ i < w.length, 1 ≤ i → ostrowskiWordDigit w i ≤ d (i + 1)) ∧
    (∀ i < w.length, 1 ≤ i → ostrowskiWordDigit w i = d (i + 1) →
      ostrowskiWordDigit w (i - 1) = 0)

private inductive OstStatus : Type
  | inv | strict | maxLast
  deriving DecidableEq

private def HasOstStatus (d : ℕ → ℕ) (w : List ℕ) : OstStatus → Prop
  | .strict => IsValidOstrowskiWord d w
  | .maxLast => IsMaxOstrowskiWord d w
  | .inv => ¬ IsValidOstrowskiWord d w ∧ ¬ IsMaxOstrowskiWord d w

private def ostStatusStep (d1 : ℕ) (prev : OstStatus) (a : ℕ) : OstStatus :=
  if a < d1 ∧ (prev = .strict ∨ (prev = .maxLast ∧ a = 0)) then .strict
  else if a = d1 ∧ prev = .strict then .maxLast
  else .inv

private theorem hasOstStatus_nil (d : ℕ → ℕ) : HasOstStatus d [] .strict :=
  isValidOstrowskiWord_nil d

private theorem not_valid_and_max {d : ℕ → ℕ} {w : List ℕ}
    (hv : IsValidOstrowskiWord d w) (hm : IsMaxOstrowskiWord d w) : False := by
  rw [isValidOstrowskiWord_iff, isValidOstrowski_iff] at hv
  have hlt := hv.1 hm.1; have heq := hm.2.1; omega

private theorem hasOstStatus_strict_iff {d : ℕ → ℕ} {w : List ℕ} {st : OstStatus}
    (hst : HasOstStatus d w st) : IsValidOstrowskiWord d w ↔ st = .strict := by
  cases st with
  | strict => simpa [HasOstStatus] using hst
  | maxLast => exact ⟨fun hv ↦ absurd hst (not_valid_and_max hv), fun h ↦ by cases h⟩
  | inv => exact ⟨fun hv ↦ absurd hv hst.1, fun h ↦ by cases h⟩

private theorem rules23_append_singleton_iff {d d' : ℕ → ℕ}
    (hshift : ∀ k ≥ 1, d' k = d (k + 1)) (w : List ℕ) (a : ℕ) :
    ((∀ i < (w ++ [a]).length, 1 ≤ i → ostrowskiWordDigit (w ++ [a]) i ≤ d (i + 1)) ∧
      (∀ i < (w ++ [a]).length, 1 ≤ i → ostrowskiWordDigit (w ++ [a]) i = d (i + 1) →
        ostrowskiWordDigit (w ++ [a]) (i - 1) = 0)) ↔
    (IsValidOstrowskiWord d' w ∨ (IsMaxOstrowskiWord d' w ∧ a = 0)) := by
  constructor
  · rintro ⟨h2, h3⟩
    by_cases hw0 : w.length = 0
    · exact Or.inl (by rw [List.eq_nil_of_length_eq_zero hw0]; exact isValidOstrowskiWord_nil d')
    · have hwpos : 0 < w.length := Nat.pos_of_ne_zero hw0
      have h0le : ostrowskiWordDigit w 0 ≤ d' 1 := by
        simpa [ostrowskiWordDigit_append_succ, hshift 1 (by omega)] using
          h2 1 (by simp; omega) (by omega)
      have hr2 : ∀ j < w.length, 1 ≤ j → ostrowskiWordDigit w j ≤ d' (j + 1) := fun j hj h1 ↦ by
        simpa [ostrowskiWordDigit_append_succ, hshift (j + 1) (by omega)] using
          h2 (j + 1) (by simp; omega) (by omega)
      have hr3 : ∀ j < w.length, 1 ≤ j → ostrowskiWordDigit w j = d' (j + 1) →
          ostrowskiWordDigit w (j - 1) = 0 := fun j hj h1 heq ↦ by
        have h := h3 (j + 1) (by simp; omega) (by omega)
          (by rwa [ostrowskiWordDigit_append_succ, ← hshift (j + 1) (by omega)])
        rwa [show j + 1 - 1 = (j - 1) + 1 by omega, ostrowskiWordDigit_append_succ] at h
      rcases lt_or_eq_of_le h0le with hlt | heq
      · left; rw [isValidOstrowskiWord_iff, isValidOstrowski_iff]; exact ⟨fun _ ↦ hlt, hr2, hr3⟩
      · refine Or.inr ⟨⟨hwpos, heq, hr2, hr3⟩, ?_⟩
        simpa [ostrowskiWordDigit_append_zero] using h3 1 (by simp; omega) (by omega)
          (by rwa [ostrowskiWordDigit_append_succ, ← hshift 1 (by omega)])
  · intro h
    refine ⟨fun i hi h1 ↦ ?_, fun i hi h1 heq ↦ ?_⟩
    · rcases i with _ | j; · omega
      rw [ostrowskiWordDigit_append_succ, ← hshift (j + 1) (by omega)]
      have hj : j < w.length := by simp at hi; omega
      rcases j with _ | m <;> rcases h with hv | ⟨hm, _⟩
      · rw [isValidOstrowskiWord_iff, isValidOstrowski_iff] at hv; exact Nat.le_of_lt (hv.1 hj)
      · exact le_of_eq hm.2.1
      · rw [isValidOstrowskiWord_iff, isValidOstrowski_iff] at hv; exact hv.2.1 _ hj (by omega)
      · exact hm.2.2.1 _ hj (by omega)
    · rcases i with _ | j; · omega
      rw [ostrowskiWordDigit_append_succ, ← hshift (j + 1) (by omega)] at heq
      have hj : j < w.length := by simp at hi; omega
      rcases j with _ | m <;> rcases h with hv | ⟨hm, ha0⟩
      · rw [isValidOstrowskiWord_iff, isValidOstrowski_iff] at hv
        exact absurd heq (ne_of_lt (hv.1 hj))
      · simpa [ostrowskiWordDigit_append_zero] using ha0
      · rw [show m + 1 + 1 - 1 = m + 1 by omega, ostrowskiWordDigit_append_succ]
        rw [isValidOstrowskiWord_iff, isValidOstrowski_iff] at hv
        simpa using hv.2.2 _ hj (by omega) heq
      · rw [show m + 1 + 1 - 1 = m + 1 by omega, ostrowskiWordDigit_append_succ]
        simpa using hm.2.2.2 _ hj (by omega) heq

private theorem hasOstStatus_append_singleton {d d' : ℕ → ℕ} (hd1 : 1 ≤ d 1)
    (hshift : ∀ k ≥ 1, d' k = d (k + 1)) {w : List ℕ} {st : OstStatus}
    (hst : HasOstStatus d' w st) (a : ℕ) :
    HasOstStatus d (w ++ [a]) (ostStatusStep (d 1) st a) := by
  have hr23 := rules23_append_singleton_iff hshift w a
  have hstV : IsValidOstrowskiWord d' w ↔ st = .strict := hasOstStatus_strict_iff hst
  have hstM : IsMaxOstrowskiWord d' w ↔ st = .maxLast := by
    cases st with
    | strict => exact ⟨fun hm ↦ absurd hm (not_valid_and_max hst), fun h ↦ by cases h⟩
    | maxLast => simpa [HasOstStatus] using hst
    | inv => exact ⟨fun hm ↦ absurd hm hst.2, fun h ↦ by cases h⟩
  have hvalid_iff : IsValidOstrowskiWord d (w ++ [a]) ↔
      a < d 1 ∧ (st = .strict ∨ (st = .maxLast ∧ a = 0)) := by
    rw [isValidOstrowskiWord_iff, isValidOstrowski_iff, hr23, hstV, hstM,
      ostrowskiWordDigit_append_zero]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 (by simp), h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ h1, h2⟩⟩
  have hmax_iff : IsMaxOstrowskiWord d (w ++ [a]) ↔ a = d 1 ∧ st = .strict := by
    constructor
    · rintro ⟨_, h0, h2, h3⟩; rw [ostrowskiWordDigit_append_zero] at h0
      rcases hr23.mp ⟨h2, h3⟩ with hv | ⟨_, ha0⟩
      · exact ⟨h0, hstV.mp hv⟩
      · omega
    · rintro ⟨rfl, rfl⟩
      have ⟨h2, h3⟩ := hr23.mpr (Or.inl (hstV.mpr rfl))
      exact ⟨by simp, ostrowskiWordDigit_append_zero w (d 1), h2, h3⟩
  unfold ostStatusStep
  by_cases hc1 : a < d 1 ∧ (st = .strict ∨ (st = .maxLast ∧ a = 0))
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc1 h]; exact hvalid_iff.mpr hc1
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc1]
    by_cases hc2 : a = d 1 ∧ st = .strict
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc2 h]; exact hmax_iff.mpr hc2
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc2]
      exact ⟨mt hvalid_iff.mp hc1, mt hmax_iff.mp hc2⟩

private noncomputable def ostrowskiBinetErr (d : ℕ → ℕ) (β : ℝ) (w : List ℕ) : ℝ :=
  (ostrowskiWordEval d w : ℝ) * β - (ostrowskiNumEval d (ostrowskiWordDigit w) w.length : ℝ)

private theorem ostrowskiBinetErr_nil (d : ℕ → ℕ) (β : ℝ) : ostrowskiBinetErr d β [] = 0 := by
  simp [ostrowskiBinetErr]

private theorem ostrowskiBinetErr_eq_sum (d : ℕ → ℕ) (β : ℝ) (w : List ℕ) :
    ostrowskiBinetErr d β w =
      ∑ i : Fin w.length, (ostrowskiWordDigit w i.val : ℝ) *
        (((GenContFract.cfDen (fun j ↦ d (j + 1)) i.val : ℕ) : ℝ) * β -
          ((GenContFract.cfNum (fun j ↦ d (j + 1)) i.val : ℕ) : ℝ)) := by
  simp only [ostrowskiBinetErr, ostrowskiWordEval_def, ostrowskiEval_def, ostrowskiNumEval_def,
    Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private theorem cfDen_mul_sub_cfNum_shift {d d' : ℕ → ℕ} {β β' : ℝ}
    (hshift : ∀ k ≥ 1, d' k = d (k + 1)) (hinv : β * ((d 1 : ℝ) + β') = 1) (k : ℕ) :
    ((GenContFract.cfDen (fun j ↦ d (j + 1)) (k + 1) : ℕ) : ℝ) * β -
        ((GenContFract.cfNum (fun j ↦ d (j + 1)) (k + 1) : ℕ) : ℝ) =
      -β * (((GenContFract.cfDen (fun j ↦ d' (j + 1)) k : ℕ) : ℝ) * β' -
        ((GenContFract.cfNum (fun j ↦ d' (j + 1)) k : ℕ) : ℝ)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | m
    · rw [show (0 : ℕ) + 1 = 1 by rfl, GenContFract.cfDen_one, GenContFract.cfNum_one,
        GenContFract.cfDen_zero, GenContFract.cfNum_zero]
      push_cast; linarith
    · rw [show (0 : ℕ) + 1 = 1 by rfl, show (1 : ℕ) + 1 = 0 + 2 by rfl,
        GenContFract.cfDen_add_two, GenContFract.cfNum_add_two, GenContFract.cfDen_one,
        GenContFract.cfNum_one, GenContFract.cfDen_zero, GenContFract.cfNum_zero,
        GenContFract.cfDen_one, GenContFract.cfNum_one, hshift 1 (by omega)]
      push_cast
      have h1 : (d 1 : ℝ) * β - 1 = -β * β' := by linarith
      calc
        ((d 2 : ℝ) * (d 1 : ℝ) + 1) * β - ((d 2 : ℝ) * 1 + 0)
            = (d 2 : ℝ) * ((d 1 : ℝ) * β - 1) + β := by ring
        _ = (d 2 : ℝ) * (-β * β') + β := by rw [h1]
        _ = -β * ((d 2 : ℝ) * β' - 1) := by ring
    · have ih0 := ih m (by omega); have ih1 := ih (m + 1) (by omega)
      have hd : d' (m + 2) = d (m + 3) := hshift (m + 2) (by omega)
      conv_lhs =>
        rw [show m + 2 + 1 = (m + 1) + 2 by omega, GenContFract.cfDen_add_two,
          GenContFract.cfNum_add_two]
      conv_rhs =>
        rw [GenContFract.cfDen_add_two, GenContFract.cfNum_add_two]
      push_cast
      rw [show m + 1 + 1 + 1 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega, hd]
      have hlin :
          ((d (m + 3) : ℝ) * ((GenContFract.cfDen (fun j ↦ d (j + 1)) (m + 2) : ℕ) : ℝ) +
              ((GenContFract.cfDen (fun j ↦ d (j + 1)) (m + 1) : ℕ) : ℝ)) * β -
            ((d (m + 3) : ℝ) * ((GenContFract.cfNum (fun j ↦ d (j + 1)) (m + 2) : ℕ) : ℝ) +
              ((GenContFract.cfNum (fun j ↦ d (j + 1)) (m + 1) : ℕ) : ℝ)) =
          (d (m + 3) : ℝ) * (((GenContFract.cfDen (fun j ↦ d (j + 1)) (m + 2) : ℕ) : ℝ) * β -
              ((GenContFract.cfNum (fun j ↦ d (j + 1)) (m + 2) : ℕ) : ℝ)) +
            (((GenContFract.cfDen (fun j ↦ d (j + 1)) (m + 1) : ℕ) : ℝ) * β -
              ((GenContFract.cfNum (fun j ↦ d (j + 1)) (m + 1) : ℕ) : ℝ)) := by ring
      rw [hlin, ih1, ih0]; ring

private theorem ostrowskiBinetErr_append_singleton {d d' : ℕ → ℕ} {β β' : ℝ}
    (hshift : ∀ k ≥ 1, d' k = d (k + 1)) (hinv : β * ((d 1 : ℝ) + β') = 1)
    (w : List ℕ) (a : ℕ) :
    ostrowskiBinetErr d β (w ++ [a]) = -β * ostrowskiBinetErr d' β' w + (a : ℝ) * β := by
  rw [ostrowskiBinetErr_eq_sum, ostrowskiBinetErr_eq_sum]
  have hlen : (w ++ [a]).length = w.length + 1 := by simp
  have hsum :
      (∑ i : Fin (w ++ [a]).length, (ostrowskiWordDigit (w ++ [a]) i.val : ℝ) *
        (((GenContFract.cfDen (fun j ↦ d (j + 1)) i.val : ℕ) : ℝ) * β -
          ((GenContFract.cfNum (fun j ↦ d (j + 1)) i.val : ℕ) : ℝ))) =
      ∑ i : Fin (w.length + 1), (ostrowskiWordDigit (w ++ [a]) i.val : ℝ) *
        (((GenContFract.cfDen (fun j ↦ d (j + 1)) i.val : ℕ) : ℝ) * β -
          ((GenContFract.cfNum (fun j ↦ d (j + 1)) i.val : ℕ) : ℝ)) :=
    Finset.sum_equiv (finCongr hlen) (by simp) fun _ _ ↦ rfl
  rw [hsum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ostrowskiWordDigit_append_zero, GenContFract.cfDen_zero,
    GenContFract.cfNum_zero, Nat.cast_one, Nat.cast_zero, one_mul, sub_zero,
    Fin.val_succ, ostrowskiWordDigit_append_succ]
  rw [Finset.mul_sum, add_comm]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cfDen_mul_sub_cfNum_shift hshift hinv j.val]; ring

private theorem cfDen_ge_add_one {d : ℕ → ℕ} (hd : ∀ i ≥ 1, 1 ≤ d i) (hd1 : 2 ≤ d 1) (k : ℕ) :
    k + 1 ≤ GenContFract.cfDen (fun j ↦ d (j + 1)) k := by
  induction k with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simpa using hd1
    | succ r =>
      rw [GenContFract.cfDen_add_two]
      have h1 : 1 ≤ d (r + 2) := hd (r + 2) (by omega)
      have h2 : 1 ≤ GenContFract.cfDen (fun j ↦ d (j + 1)) r :=
        GenContFract.one_le_cfDen (fun j ↦ hd (j + 1) (by omega)) r
      have h3 : GenContFract.cfDen (fun j ↦ d (j + 1)) (r + 1) ≤
          d (r + 2) * GenContFract.cfDen (fun j ↦ d (j + 1)) (r + 1) :=
        Nat.le_mul_of_pos_left _ h1
      have heq : r + 1 + 1 = r + 2 := by omega
      rw [heq]; omega

private theorem dropWhile_zero_valid {d : ℕ → ℕ} (hd : ∀ i ≥ 1, 1 ≤ d i) {w : List ℕ}
    (hw : IsValidOstrowskiWord d w) : IsValidOstrowskiWord d (w.dropWhile (· == 0)) := by
  induction w with
  | nil => exact hw
  | cons x t ih =>
    by_cases hx : x = 0
    · subst hx; simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte]
      exact ih ((isValidOstrowskiWord_zero_cons hd t).mp hw)
    · simp [hx, hw]

private theorem dropWhile_zero_eval (d : ℕ → ℕ) (w : List ℕ) :
    ostrowskiWordEval d (w.dropWhile (· == 0)) = ostrowskiWordEval d w := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    by_cases hx : x = 0
    · subst hx; simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte]
      rw [ih, ostrowskiWordEval_zero_cons]
    · simp [hx]

private theorem dropWhile_zero_head_ne (w : List ℕ) (h : w.dropWhile (· == 0) ≠ []) :
    (w.dropWhile (· == 0)).head h ≠ 0 := by
  induction w with
  | nil => simp at h
  | cons x t ih =>
    by_cases hx : x = 0
    · subst hx; simp only [List.dropWhile_cons, beq_self_eq_true, ↓reduceIte] at h ⊢; exact ih h
    · simp [hx]

private theorem validOstrowskiWord_digits_le {d : ℕ → ℕ} {c : ℕ} (hc : ∀ i ≥ 1, d i ≤ c)
    {w : List ℕ} (hw : IsValidOstrowskiWord d w) : ∀ x ∈ w, x < c + 1 := by
  rw [isValidOstrowskiWord_iff, isValidOstrowski_iff] at hw
  intro x hx
  rcases List.getElem_of_mem (List.mem_reverse.mpr hx) with ⟨i, hi, rfl⟩
  have hil : i < w.length := by simpa using hi
  have hdig : ostrowskiWordDigit w i = w.reverse[i] := by
    simp only [ostrowskiWordDigit_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some]
  rw [← hdig]
  rcases i with _ | m
  · have := hw.1 (by omega); have := hc 1 (by omega); omega
  · have h1 := hw.2.1 (m + 1) hil (by omega); have h2 := hc (m + 2) (by omega)
    exact Nat.lt_succ_of_le (le_trans h1 h2)

private theorem map_finOfNat_map_val {c : ℕ} {w : List ℕ} (h : ∀ x ∈ w, x < c + 1) :
    (w.map (Fin.ofNat (c + 1))).map Fin.val = w := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    have hx : x < c + 1 := h x (by simp)
    simp only [List.map_cons, Fin.val_ofNat, Nat.mod_eq_of_lt hx,
      ih fun y hy ↦ h y (by simp [hy])]

private theorem ostrowskiCanonWord_spec {d : ℕ → ℕ} {c : ℕ} (hd : ∀ i ≥ 1, 1 ≤ d i)
    (hd1 : 2 ≤ d 1) (hc : ∀ i ≥ 1, d i ≤ c) (n : ℕ) :
    let w : List (Fin (c + 1)) :=
      ((ostrowskiWordAux d n n).dropWhile (· == 0)).map (Fin.ofNat (c + 1))
    IsValidOstrowskiFinWord d w ∧
      IsCanonicalOstrowskiWord d (w.map Fin.val) ∧
      ostrowskiFinWordEval d w = n := by
  have hlt : n < GenContFract.cfDen (fun j ↦ d (j + 1)) n :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (cfDen_ge_add_one hd hd1 n)
  rcases existsUnique_ostrowskiWord hd n hlt with ⟨w0, ⟨hlen, hval, hev⟩, _⟩
  have haux : w0 = ostrowskiWordAux d n n := by
    have := eq_ostrowskiWordAux_of_isValidOstrowskiWord hd hval; rwa [hlen, hev] at this
  subst haux
  have hval' := dropWhile_zero_valid hd hval
  have hev' := (dropWhile_zero_eval d _).trans hev
  have hmap := map_finOfNat_map_val (c := c) (validOstrowskiWord_digits_le hc hval')
  refine ⟨?_, ?_, ?_⟩
  · rw [isValidOstrowskiFinWord_iff, hmap]; exact hval'
  · rw [isCanonicalOstrowskiWord_iff, hmap]; exact ⟨hval', dropWhile_zero_head_ne _⟩
  · rw [ostrowskiFinWordEval_eq, hmap]; exact hev'

private theorem all_zero_of_ostrowskiFinWordEval_eq_zero {d : ℕ → ℕ} (hd : ∀ i ≥ 1, 1 ≤ d i)
    {c : ℕ} {w : List (Fin (c + 1))} (h : ostrowskiFinWordEval d w = 0) :
    w = List.replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    rw [ostrowskiFinWordEval_eq, List.map_cons, ostrowskiWordEval_cons] at h
    have hq : 0 < GenContFract.cfDen (fun j ↦ d (j + 1)) (u.map Fin.val).length :=
      GenContFract.one_le_cfDen (fun j ↦ hd (j + 1) (by omega)) _
    have ha0 : a.val = 0 := by nlinarith
    have ha : a = 0 := Fin.ext ha0
    rw [ha, List.length_cons, List.replicate_succ]
    exact congrArg (0 :: ·) (ih (by rw [ostrowskiFinWordEval_eq]; omega))

private theorem partialDFA_eval_append_singleton {α σ : Type*}
    (M : PartialDFA α σ) (u : List α) (a : α) :
    M.eval (u ++ [a]) = (M.eval u).bind fun s ↦ M.step s a := by
  rw [M.eval_def, M.evalFrom_append, ← M.eval_def, M.evalFrom_cons, M.evalFrom_nil]

private theorem partialDFA_liveStateCount_eq {α : Type*} {n : ℕ}
    (M : PartialDFA α (Fin n)) (reach live : Fin n → List α)
    (dist : List (List α)) (isAcc : Option (Fin n) → Bool)
    (hisAcc : ∀ s, s ∈ M.toDFA.accept ↔ isAcc s = true)
    (hreach : ∀ q, M.eval (reach q) = some q)
    (hlive : ∀ q, isAcc (M.evalFrom (some q) (live q)) = true)
    (hdist : ∀ q₁ q₂ : Fin n, q₁ ≠ q₂ →
      ∃ u ∈ dist, isAcc (M.evalFrom (some q₁) u) ≠ isAcc (M.evalFrom (some q₂) u)) :
    liveStateCount M.accepts = n := by
  have hacc : M.toDFA.accepts = M.accepts := M.accepts_eq_toDFA_accepts.symm
  have hreg : M.accepts.IsRegular :=
    Language.isRegular_iff.mpr ⟨Option (Fin n), inferInstance, M.toDFA, hacc⟩
  have : Finite (LiveNerodeQuotient M.accepts) := finite_liveNerodeQuotient_of_isRegular hreg
  have hle : liveStateCount M.accepts ≤ n := by
    simpa using liveStateCount_le_of_partialDFA_accepts_eq hacc
  have hge : n ≤ liveStateCount M.accepts := by
    refine le_liveStateCount_of_distinguishable M.accepts reach
      (fun q₁ q₂ hne hcong ↦ ?_) (fun q ↦ ?_)
    · rcases hdist q₁ q₂ hne with ⟨u, _, hu⟩
      have hiff := M.accepts.nerodeCongruence_iff_forall.mp hcong u
      rw [← hacc, DFA.mem_accepts, DFA.mem_accepts, DFA.eval_append, DFA.eval_append,
        ← M.eval_eq_toDFA, ← M.eval_eq_toDFA, hreach q₁, hreach q₂,
        ← M.evalFrom_eq_toDFA, ← M.evalFrom_eq_toDFA, hisAcc, hisAcc] at hiff
      exact hu (Bool.eq_iff_iff.mpr hiff)
    · refine ⟨live q, ?_⟩
      rw [← hacc, DFA.mem_accepts, DFA.eval_append, ← M.eval_eq_toDFA, hreach q,
        ← M.evalFrom_eq_toDFA, hisAcc]
      exact hlive q
  omega

private theorem partialDFAO_eval_map_eq {α σ τ Δ : Type*} (M : PartialDFAO α σ Δ)
    (B : PartialDFA α τ) (f : σ → τ) (hstart : f M.start = B.start)
    (hstep : ∀ q a, (M.step q a).map f = B.step (f q) a) (w : List α) :
    (M.eval w).map f = B.eval w := by
  induction w using List.reverseRecOn with
  | nil => simp [PartialDFAO.eval_nil, PartialDFA.eval_nil, hstart]
  | append_singleton u a ih =>
    rw [PartialDFAO.eval_append_singleton, partialDFA_eval_append_singleton, ← ih]
    cases M.eval u with | none => rfl | some q => exact hstep q a

private theorem baseBDigit_two_eq_natFloor_sub {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    baseBDigit 2 β n =
      ⌊2 * ((2 ^ n : ℕ) : ℝ) * β⌋₊ - 2 * ⌊((2 ^ n : ℕ) : ℝ) * β⌋₊ := by
  have h1 : ((2 : ℕ) : ℝ) ^ (n + 1) * β = 2 * ((2 ^ n : ℕ) : ℝ) * β := by push_cast; ring
  have h2 : ((2 : ℕ) : ℝ) ^ n * β = ((2 ^ n : ℕ) : ℝ) * β := by push_cast; rfl
  have hle : 2 * ⌊((2 ^ n : ℕ) : ℝ) * β⌋₊ ≤ ⌊2 * ((2 ^ n : ℕ) : ℝ) * β⌋₊ := by
    refine Nat.le_floor ?_
    have hfl := Nat.floor_le (by positivity : 0 ≤ ((2 ^ n : ℕ) : ℝ) * β)
    push_cast at hfl ⊢; linarith
  rw [baseBDigit_def, baseBDigitInt_def, h1, h2,
    ← Int.natCast_floor_eq_floor (by positivity : 0 ≤ 2 * ((2 ^ n : ℕ) : ℝ) * β),
    ← Int.natCast_floor_eq_floor (by positivity : 0 ≤ ((2 ^ n : ℕ) : ℝ) * β)]
  omega

private theorem baseBDigit_two_mul (x : ℝ) (n : ℕ) :
    baseBDigit 2 (2 * x) n = baseBDigit 2 x (n + 1) := by
  simp only [baseBDigit_def, baseBDigitInt_def]
  rw [show ((2 : ℕ) : ℝ) ^ (n + 1) * (2 * x) = ((2 : ℕ) : ℝ) ^ (n + 1 + 1) * x by
      rw [pow_succ]; ring,
    show ((2 : ℕ) : ℝ) ^ n * (2 * x) = ((2 : ℕ) : ℝ) ^ (n + 1) * x by rw [pow_succ]; ring]

private theorem irrational_natCast_mul_of_pos {β : ℝ} (hβ : Irrational β) {m : ℕ} (hm : 0 < m) :
    Irrational ((m : ℝ) * β) := by
  simpa [Rat.cast_natCast] using hβ.ratCast_mul (show (m : ℚ) ≠ 0 by positivity)

private noncomputable def quadVal (D : ℕ) (den : ℝ) (p : ℤ × ℤ) : ℝ :=
  ((p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt (D : ℝ)) / den

private theorem quadVal_le_of_quadLeZ {D : ℕ} {den₁ den₂ : ℝ} {k₁ k₂ : ℤ}
    (hpos : 0 < den₁ ∧ (k₁ : ℝ) * den₁ = (k₂ : ℝ) * den₂ ∧ 0 < (k₁ : ℝ) ∧ 0 < (k₂ : ℝ))
    {p₁ p₂ : ℤ × ℤ} (h : quadLeZ D (k₁ * p₁.1) (k₁ * p₁.2) (k₂ * p₂.1) (k₂ * p₂.2) = true) :
    quadVal D den₁ p₁ ≤ quadVal D den₂ p₂ := by
  rcases hpos with ⟨hd₁, hden, hk₁, hk₂⟩
  have hle := quadLeZ_sound h; push_cast at hle
  rw [quadVal, quadVal]
  conv_lhs => rw [← mul_div_mul_left _ _ hk₁.ne']
  conv_rhs => rw [← mul_div_mul_left _ _ hk₂.ne']
  rw [← hden]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private def quadOutCheck (D n : ℕ) (s : ℤ) (lo hi : Fin n → ℤ × ℤ)
    (out : Fin n → Option (Fin 2)) (isAcc : Fin n → Bool) : Bool :=
  (List.finRange n).all fun q ↦ !isAcc q ||
    match out q with
    | none => false
    | some d =>
      let dZ : ℤ := (d.val : ℤ)
      (quadLeZ D (s * dZ) 0 (lo q).1 (lo q).2 && quadLeZ D (hi q).1 (hi q).2 (s * (dZ + 1)) 0) ||
      (quadLeZ D (s * (dZ - 2)) 0 (lo q).1 (lo q).2 &&
        quadLeZ D (hi q).1 (hi q).2 (s * (dZ - 1)) 0)

private theorem quad_output_bounds {D n : ℕ} {s : ℤ} {den : ℝ} (hs : den = 2 * (s : ℝ))
    (hden : 0 < den) {lo hi : Fin n → ℤ × ℤ} {out : Fin n → Option (Fin 2)}
    (isAcc : Fin n → Bool) (hchk : quadOutCheck D n s lo hi out isAcc = true)
    {q : Fin n} (hq : isAcc q = true) :
    ∃ d : Fin 2, out q = some d ∧
      (((d.val : ℝ) / 2 ≤ quadVal D den (lo q) ∧
          quadVal D den (hi q) ≤ ((d.val + 1 : ℕ) : ℝ) / 2) ∨
        ((d.val : ℝ) / 2 - 1 ≤ quadVal D den (lo q) ∧
          quadVal D den (hi q) ≤ ((d.val + 1 : ℕ) : ℝ) / 2 - 1)) := by
  have hq' := List.all_eq_true.mp hchk q (List.mem_finRange q)
  rw [hq] at hq'; simp only [Bool.not_true, Bool.false_or] at hq'
  cases ho : out q with
  | none => rw [ho] at hq'; exact (Bool.false_ne_true hq').elim
  | some d =>
    rw [ho] at hq'; simp only [Bool.or_eq_true, Bool.and_eq_true] at hq'
    refine ⟨d, rfl, ?_⟩
    rcases hq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; have h1' := quadLeZ_sound h1; have h2' := quadLeZ_sound h2
      simp only [quadVal, Int.cast_mul, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero,
        Int.cast_add, Int.cast_one, Nat.cast_add, Nat.cast_one] at h1' h2' ⊢
      have hspos : (0 : ℝ) < (s : ℝ) := by linarith
      rw [hs]; exact ⟨(div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith),
        (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)⟩
    · right; have h1' := quadLeZ_sound h1; have h2' := quadLeZ_sound h2
      simp only [quadVal, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_zero, zero_mul,
        add_zero, Int.cast_ofNat, Int.cast_one, Nat.cast_add, Nat.cast_one] at h1' h2' ⊢
      have hspos : (0 : ℝ) < (s : ℝ) := by linarith
      rw [hs, div_sub_one (by norm_num), div_sub_one (by norm_num)]
      exact ⟨(div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith),
        (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)⟩

private theorem partialDFAO_isMinimal_of_witnesses {α Δ : Type*} {n : ℕ}
    (M : PartialDFAO α (Fin n) Δ) (reach : Fin n → List α) (dist : List (List α))
    (hreach : ∀ q, M.eval (reach q) = some q) (hlive : ∀ q, M.output q ≠ none)
    (hdist : ∀ q₁ q₂ : Fin n, q₁ ≠ q₂ →
      ∃ u ∈ dist, (M.evalFrom (some q₁) u).bind M.output ≠
        (M.evalFrom (some q₂) u).bind M.output) : M.IsMinimal :=
  ⟨fun q ↦ ⟨reach q, hreach q⟩, fun q ↦ ⟨[], hlive q⟩,
    fun q₁ q₂ hne ↦ let ⟨u, _, hu⟩ := hdist q₁ q₂ hne; ⟨u, hu⟩⟩

private theorem dfao_compute_of_valid {c n m D : ℕ}
    {M : PartialDFAO (Fin (c + 1)) (Fin (n + 1)) (Fin 2)}
    {B : PartialDFA (Fin (c + 1)) (Fin m)} {bmap : Fin (n + 1) → Fin m}
    {d : ℕ → ℕ} {β : ℝ} {lo0 hi0 : Fin (n + 1) → ℤ × ℤ} {den : ℝ}
    (hd : ∀ i ≥ 1, 1 ≤ d i) (hβ_irr : Irrational β) (hβ0 : 0 ≤ β)
    (hloop : M.HasLeadingZeroLoop 0) (hstart0 : M.start = 0) (hout0 : M.output 0 = some 0)
    (hacc_iff : ∀ w, w ∈ B.accepts ↔ IsValidOstrowskiFinWord d w)
    (heval_map : ∀ w, (M.eval w).map bmap = B.eval w)
    (hinv : ∀ {w q}, M.eval w = some q →
      quadVal D den (lo0 q) ≤ ostrowskiBinetErr d β (w.map Fin.val) ∧
      ostrowskiBinetErr d β (w.map Fin.val) ≤ quadVal D den (hi0 q))
    (hout : ∀ {q : Fin (n + 1)}, bmap q ∈ B.accept →
      ∃ dig : Fin 2, M.output q = some dig ∧
        (((dig.val : ℝ) / 2 ≤ quadVal D den (lo0 q) ∧
            quadVal D den (hi0 q) ≤ ((dig.val + 1 : ℕ) : ℝ) / 2) ∨
          ((dig.val : ℝ) / 2 - 1 ≤ quadVal D den (lo0 q) ∧
            quadVal D den (hi0 q) ≤ ((dig.val + 1 : ℕ) : ℝ) / 2 - 1)))
    {w : List (Fin (c + 1))} (hw : IsValidOstrowskiFinWord d w) :
    Option.map Fin.val (M.compute w) =
      some (⌊2 * (ostrowskiFinWordEval d w : ℝ) * β⌋₊ -
          2 * ⌊(ostrowskiFinWordEval d w : ℝ) * β⌋₊) := by
  by_cases hm0 : ostrowskiFinWordEval d w = 0
  · have hrep := all_zero_of_ostrowskiFinWordEval_eq_zero hd hm0
    have heval : M.eval w = some 0 := by
      rw [hrep]; simpa [hstart0] using M.eval_replicate_zero_append hloop w.length []
    have hcomp : M.compute w = some 0 := by
      change (M.eval w).bind M.output = some 0; rw [heval]; exact hout0
    rw [hcomp, hm0]; simp
  · have hmem : w ∈ B.accepts := (hacc_iff w).mpr hw
    rw [PartialDFA.mem_accepts_iff] at hmem
    rcases hmem with ⟨s, hs_acc, hs_eval⟩
    rw [← heval_map w] at hs_eval
    cases hq : M.eval w with
    | none => rw [hq] at hs_eval; simp at hs_eval
    | some q =>
      rw [hq] at hs_eval
      have hbm : bmap q = s := Option.some.inj hs_eval
      rcases hout (hbm.symm ▸ hs_acc) with ⟨dig, hdig, hbranch⟩
      rcases hinv hq with ⟨hlo, hhi⟩
      have hcomp : M.compute w = some dig := by
        change (M.eval w).bind M.output = some dig; rw [hq]; exact hdig
      have hirr := irrational_natCast_mul_of_pos hβ_irr (Nat.pos_of_ne_zero hm0)
      have hx0 : 0 ≤ (ostrowskiFinWordEval d w : ℝ) * β := by positivity
      let numZ : ℤ := (ostrowskiNumEval d (ostrowskiWordDigit (w.map Fin.val))
        (w.map Fin.val).length : ℤ)
      have hcase :
          (((dig.val : ℝ) / (2 : ℕ) ≤ (ostrowskiFinWordEval d w : ℝ) * β - (numZ : ℝ) ∧
            (ostrowskiFinWordEval d w : ℝ) * β - (numZ : ℝ) ≤ ((dig.val + 1 : ℕ) : ℝ) / (2 : ℕ)) ∨
          ((dig.val : ℝ) / (2 : ℕ) - 1 ≤ (ostrowskiFinWordEval d w : ℝ) * β - (numZ : ℝ) ∧
            (ostrowskiFinWordEval d w : ℝ) * β - (numZ : ℝ) ≤
              ((dig.val + 1 : ℕ) : ℝ) / (2 : ℕ) - 1)) := by
        simp only [ostrowskiBinetErr, ostrowskiFinWordEval_eq, numZ, Int.cast_natCast,
          Nat.cast_ofNat] at hlo hhi ⊢
        rcases hbranch with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
        · exact Or.inl ⟨le_trans hb1 hlo, le_trans hhi hb2⟩
        · exact Or.inr ⟨le_trans hb1 hlo, le_trans hhi hb2⟩
      have hN := natFloor_mul_sub_mul_floor_eq_of_irrational hirr hx0 (n := numZ)
        (b := 2) (d := dig.val) (by omega) dig.isLt hcase
      rw [hcomp]; simp only [Option.map_some, Option.some.injEq]
      simpa [mul_assoc] using hN.symm

/-! ### Part 1: Figure 9 — Base DFA and DFAO for `(√3 - 1)/2 = [0, \overline{2, 1}]` -/

/-- Transition function for the 6-state Ostrowski base DFA `wal21OstBaseDFA` (`B0`–`B5`) for
`β = (√3 - 1)/2 = [0, \overline{2, 1}]`. -/
@[expose] def wal21OstBaseStep (s : Fin 6) (a : Fin 3) : Option (Fin 6) :=
  match s.val, a.val with
  | 0, 0 | 1, 0 => some 0 | 0, 1 => some 1 | 0, 2 | 4, 2 => some 2
  | 1, 1 | 5, 1 => some 3 | 2, 0 | 5, 0 => some 4 | 3, 0 | 4, 0 | 4, 1 => some 5
  | _, _ => none

/-- The 6-state Ostrowski base DFA (`B0`–`B5`) recognizing valid `[0, \overline{2, 1}]`-Ostrowski
words (`start := 0`, `accept := {0, 1, 5}`). -/
@[expose] def wal21OstBaseDFA : PartialDFA (Fin 3) (Fin 6) where
  step := wal21OstBaseStep
  start := 0
  accept := {0, 1, 5}

/-- Explicit characterization of the accepting states `{0, 1, 5}` of `wal21OstBaseDFA`. -/
@[simp] theorem mem_accept_wal21OstBaseDFA (s : Fin 6) :
    s ∈ wal21OstBaseDFA.accept ↔ s = 0 ∨ s = 1 ∨ s = 5 := by
  simp [wal21OstBaseDFA]

private def wal21ShiftPartialQuotients : ℕ → ℕ
  | 0 => 0 | n + 1 => if n % 2 = 0 then 1 else 2

private def wal21StateStatus : Option (Fin 6) → OstStatus × OstStatus
  | some 0 => (.strict, .strict) | some 1 => (.strict, .maxLast)
  | some 2 => (.maxLast, .inv) | some 3 => (.inv, .maxLast)
  | some 4 => (.inv, .strict) | some 5 => (.strict, .inv)
  | none => (.inv, .inv)

private theorem wal21StateStatus_step :
    ∀ (s : Option (Fin 6)) (a : Fin 3),
      wal21StateStatus (s.bind (fun q ↦ wal21OstBaseStep q a)) =
        (ostStatusStep 2 (wal21StateStatus s).2 a.val,
          ostStatusStep 1 (wal21StateStatus s).1 a.val) := by decide

private theorem wal21PQ_succ (n : ℕ) :
    sqrtThreeSubOneDivTwoPartialQuotients (n + 1) = if n % 2 = 0 then 2 else 1 := rfl

private theorem wal21Shift_of_d0 :
    ∀ k ≥ 1, wal21ShiftPartialQuotients k = sqrtThreeSubOneDivTwoPartialQuotients (k + 1) := by
  intro k hk; rcases k with _ | n; · omega
  simp only [wal21ShiftPartialQuotients, wal21PQ_succ]; split_ifs <;> omega

private theorem wal21Shift_of_d1 :
    ∀ k ≥ 1, sqrtThreeSubOneDivTwoPartialQuotients k = wal21ShiftPartialQuotients (k + 1) := by
  intro k hk; rcases k with _ | n; · omega
  simp only [wal21ShiftPartialQuotients, wal21PQ_succ]; split_ifs <;> omega

private theorem wal21OstBaseDFA_eval_status (w : List (Fin 3)) :
    HasOstStatus sqrtThreeSubOneDivTwoPartialQuotients (w.map Fin.val)
        (wal21StateStatus (wal21OstBaseDFA.eval w)).1 ∧
      HasOstStatus wal21ShiftPartialQuotients (w.map Fin.val)
        (wal21StateStatus (wal21OstBaseDFA.eval w)).2 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨hasOstStatus_nil _, hasOstStatus_nil _⟩
  | append_singleton u a ih =>
    rw [partialDFA_eval_append_singleton, List.map_append, List.map_singleton,
      show wal21OstBaseDFA.step = wal21OstBaseStep from rfl, wal21StateStatus_step]
    exact ⟨hasOstStatus_append_singleton (by decide) wal21Shift_of_d0 ih.2 a.val,
      hasOstStatus_append_singleton (by decide) wal21Shift_of_d1 ih.1 a.val⟩

/-- Exact language theorem for `wal21OstBaseDFA`: a word `w : List (Fin 3)` is accepted if and only
if it is a valid `[0, \overline{2, 1}]`-Ostrowski word. -/
theorem wal21OstBaseDFA_accepts_iff (w : List (Fin 3)) :
    w ∈ wal21OstBaseDFA.accepts ↔
      IsValidOstrowskiFinWord sqrtThreeSubOneDivTwoPartialQuotients w := by
  have hiff := hasOstStatus_strict_iff (wal21OstBaseDFA_eval_status w).1
  rw [isValidOstrowskiFinWord_iff, hiff, PartialDFA.mem_accepts_iff]
  cases h : wal21OstBaseDFA.eval w with
  | none => simp [wal21StateStatus]
  | some s =>
    simp only [Option.some.injEq]; fin_cases s <;> simp [wal21OstBaseDFA, wal21StateStatus]

private def wal21OstReach : Fin 6 → List (Fin 3) := ![[], [1], [2], [1, 1], [2, 0], [1, 1, 0]]
private def wal21OstLive : Fin 6 → List (Fin 3) := ![[], [], [0, 0], [0], [0], []]
private def wal21OstDist : List (List (Fin 3)) := [[], [0], [1]]
private def wal21OstIsAcc : Option (Fin 6) → Bool | some 0 | some 1 | some 5 => true | _ => false

private theorem wal21OstIsAcc_iff (s : Option (Fin 6)) :
    s ∈ wal21OstBaseDFA.toDFA.accept ↔ wal21OstIsAcc s = true := by
  cases s with
  | none => simp [wal21OstIsAcc]
  | some q => fin_cases q <;> simp [wal21OstIsAcc, wal21OstBaseDFA]

private theorem wal21OstIsAcc_some_iff (q : Fin 6) :
    q ∈ wal21OstBaseDFA.accept ↔ wal21OstIsAcc (some q) = true := by
  fin_cases q <;> simp [wal21OstIsAcc, wal21OstBaseDFA]

/-- The live Myhill–Nerode state count of `wal21OstBaseDFA.accepts` is `6`. -/
theorem liveStateCount_wal21OstBaseDFA_accepts :
    liveStateCount wal21OstBaseDFA.accepts = 6 :=
  partialDFA_liveStateCount_eq wal21OstBaseDFA wal21OstReach wal21OstLive wal21OstDist
    wal21OstIsAcc wal21OstIsAcc_iff (by decide) (by decide) (by decide)

/-- Every finite partial DFA recognizing `wal21OstBaseDFA.accepts` has at least `6` states. -/
theorem wal21OstBaseDFA_card_le_of_accepts_eq {τ : Type*} [Finite τ]
    (N : PartialDFA (Fin 3) τ)
    (hN : N.accepts = wal21OstBaseDFA.accepts) : 6 ≤ Nat.card τ := by
  have h := liveStateCount_le_of_partialDFA_accepts_eq
    (N.accepts_eq_toDFA_accepts.symm.trans hN)
  rwa [liveStateCount_wal21OstBaseDFA_accepts] at h

/-- Transition function for the 12-state DFAO `wal21DFAO` computing the base-`2` digits of
`β = (√3 - 1)/2 = [0, \overline{2, 1}]`. -/
@[expose] def wal21Step (q : Fin 12) (a : Fin 3) : Option (Fin 12) :=
  match q.val, a.val with
  | 0, 0 => some 0 | 0, 1 | 3, 1 | 6, 1 => some 1
  | 0, 2 | 3, 2 | 5, 2 | 6, 2 | 10, 2 | 11, 2 => some 2
  | 1, 0 | 6, 0 => some 3 | 1, 1 | 7, 1 | 8, 1 | 9, 1 => some 4
  | 2, 0 | 9, 0 => some 5 | 3, 0 => some 6 | 4, 0 | 10, 0 => some 7
  | 5, 0 | 10, 1 | 11, 0 | 11, 1 => some 8 | 5, 1 => some 9
  | 7, 0 => some 10 | 8, 0 => some 11
  | _, _ => none

/-- Output function for `wal21DFAO` (states `3`, `7`, `9` output `1`; all others output `0`). -/
@[expose] def wal21Output (q : Fin 12) : Option (Fin 2) :=
  if q.val = 3 ∨ q.val = 7 ∨ q.val = 9 then some 1 else some 0

/-- The 12-state partial DFAO computing the `n`-th base-`2` digit of
`β = (√3 - 1)/2 = [0, \overline{2, 1}]` on the `[0, \overline{2, 1}]`-Ostrowski representation
of `2^n`. -/
@[expose] def wal21DFAO : PartialDFAO (Fin 3) (Fin 12) (Fin 2) where
  step := wal21Step
  start := 0
  output := wal21Output

/-- Mapping each state of `wal21DFAO` to its base state in `wal21OstBaseDFA`. -/
@[expose] def wal21BaseMap : Fin 12 → Fin 6 := ![0, 1, 2, 0, 3, 4, 0, 5, 5, 5, 4, 4]

/-- State-base relation `b_{i, s}` between `wal21DFAO` and `wal21OstBaseDFA`. -/
@[expose] def wal21BaseRel (i : Fin 12) (s : Fin 6) : Prop := wal21BaseMap i = s

/-- Decidability of `wal21BaseRel`. -/
instance instDecidableRelWal21BaseRel : DecidableRel wal21BaseRel :=
  fun i s ↦ inferInstanceAs (Decidable (wal21BaseMap i = s))

/-- `wal21DFAO` has a start-state self-loop on digit `0`. -/
theorem wal21DFAO_hasLeadingZeroLoop : wal21DFAO.HasLeadingZeroLoop 0 := rfl

/-- Leading-zero invariance of `wal21DFAO.compute`. -/
theorem wal21DFAO_compute_replicate_zero_append (k : ℕ) (w : List (Fin 3)) :
    wal21DFAO.compute (List.replicate k 0 ++ w) = wal21DFAO.compute w :=
  wal21DFAO.compute_replicate_zero_append wal21DFAO_hasLeadingZeroLoop k w

private theorem wal21BaseMap_hom :
    ∀ (q : Fin 12) (a : Fin 3),
      (wal21Step q a).map wal21BaseMap = wal21OstBaseStep (wal21BaseMap q) a := by decide

private theorem wal21DFAO_eval_map_base (w : List (Fin 3)) :
    (wal21DFAO.eval w).map wal21BaseMap = wal21OstBaseDFA.eval w :=
  partialDFAO_eval_map_eq wal21DFAO wal21OstBaseDFA wal21BaseMap rfl wal21BaseMap_hom w

/-- Canonical `[0, \overline{2, 1}]`-Ostrowski word of `n : ℕ` over `Fin 3`. -/
@[expose] def wal21Word (n : ℕ) : List (Fin 3) :=
  ((ostrowskiWordAux sqrtThreeSubOneDivTwoPartialQuotients n n).dropWhile (· == 0)).map
    (Fin.ofNat 3)

private theorem sqrtThreeSubOneDivTwo_pos :
    ∀ i ≥ 1, 1 ≤ sqrtThreeSubOneDivTwoPartialQuotients i := by
  intro i hi; rcases i with _ | m; · omega
  simp only [wal21PQ_succ]; split_ifs <;> omega

private theorem sqrtThreeSubOneDivTwo_le_two :
    ∀ i ≥ 1, sqrtThreeSubOneDivTwoPartialQuotients i ≤ 2 := by
  intro i hi; rcases i with _ | m; · omega
  simp only [wal21PQ_succ]; split_ifs <;> omega

/-- `wal21Word n` is a valid `[0, \overline{2, 1}]`-Ostrowski word for every `n : ℕ`. -/
theorem isValidOstrowskiFinWord_wal21Word (n : ℕ) :
    IsValidOstrowskiFinWord sqrtThreeSubOneDivTwoPartialQuotients (wal21Word n) :=
  (ostrowskiCanonWord_spec sqrtThreeSubOneDivTwo_pos (by decide) sqrtThreeSubOneDivTwo_le_two n).1

/-- `wal21Word n` is canonical (valid and without leading zeros) for every `n : ℕ`. -/
theorem isCanonicalOstrowskiWord_wal21Word (n : ℕ) :
    IsCanonicalOstrowskiWord sqrtThreeSubOneDivTwoPartialQuotients ((wal21Word n).map Fin.val) :=
  (ostrowskiCanonWord_spec sqrtThreeSubOneDivTwo_pos (by decide) sqrtThreeSubOneDivTwo_le_two n).2.1

/-- `wal21Word n` evaluates to `n` under `[0, \overline{2, 1}]`-Ostrowski numeration. -/
theorem ostrowskiFinWordEval_wal21Word (n : ℕ) :
    ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients (wal21Word n) = n :=
  (ostrowskiCanonWord_spec sqrtThreeSubOneDivTwo_pos (by decide) sqrtThreeSubOneDivTwo_le_two n).2.2

/-- Walnut Beatty-shift identity `pv1bn` (Section 4.4.2): for `1 ≤ n`, appending `[0, 0]` to
`wal21Word (n - 1)` evaluates to `2 ⌊n (√3 - 1)/2⌋₊ + 3 (n - 1)`. -/
theorem pv1bn_identity {n : ℕ} (hn : 1 ≤ n) :
    ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients (wal21Word (n - 1) ++ [0, 0]) =
      2 * ⌊(n : ℝ) * ((Real.sqrt 3 - 1) / 2)⌋₊ + 3 * (n - 1) := by
  have h := repaired_line502_identity hn
    ((isValidOstrowskiFinWord_iff _ _).mp (isValidOstrowskiFinWord_wal21Word (n - 1)))
    (ostrowskiFinWordEval_wal21Word (n - 1))
  rw [ostrowskiFinWordEval_eq, List.map_append]
  simp only [List.map_cons, List.map_nil, Fin.val_zero]
  omega

/-- Walnut linear-Beatty identity `pv1an` (Section 4.4.2):
`⌊n (√3 + 1)⌋₊ = ⌊2 n (√3 - 1)/2⌋₊ + 2 n`. -/
theorem pv1an_identity (n : ℕ) :
    ⌊(n : ℝ) * (Real.sqrt 3 + 1)⌋₊ =
      ⌊(2 * n : ℝ) * ((Real.sqrt 3 - 1) / 2)⌋₊ + 2 * n := by
  have hβ0 : 0 ≤ (Real.sqrt 3 - 1) / 2 := by
    have : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
  have h := natFloor_mul_ratLinear_eq_div hβ0 2 2 (c := 1) (by omega) n
  have hrat : (((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * ((Real.sqrt 3 - 1) / 2)) / ((1 : ℕ) : ℝ) =
      Real.sqrt 3 + 1 := by push_cast; ring
  rw [hrat] at h
  simpa using h

/-- Shifted base-`2` digit identity relating `√3 + 1` and `(√3 - 1)/2` (Section 4.4.2):
`baseBDigit 2 (√3 + 1) n = baseBDigit 2 ((√3 - 1)/2) (n + 1)`. -/
theorem baseBDigit_sqrtThreeAddOne_eq (n : ℕ) :
    baseBDigit 2 (Real.sqrt 3 + 1) n = baseBDigit 2 ((Real.sqrt 3 - 1) / 2) (n + 1) := by
  rw [show Real.sqrt 3 + 1 = 2 * ((Real.sqrt 3 - 1) / 2) + ((2 : ℕ) : ℝ) by push_cast; ring,
    baseBDigit_add_nat, baseBDigit_two_mul]

/-! #### Exact `ℚ(√3)` Interval Invariant for `wal21DFAO` -/

private def wal21Lo0 : Fin 12 → ℤ × ℤ :=
  ![(0, 0), (4, -2), (3, -1), (1, -1), (5, -3), (2, -2),
    (0, 0), (1, -1), (0, 0), (1, 0), (19, -11), (1, -1)]
private def wal21Hi0 : Fin 12 → ℤ × ℤ :=
  ![(0, 0), (1, 0), (2, 0), (0, 0), (1, 0), (1, -1),
    (2, -1), (0, 0), (1, 0), (3, -1), (2, -1), (0, 0)]
private def wal21Lo1 : Fin 12 → ℤ × ℤ :=
  ![(0, 0), (3, -1), (1, 1), (1, -1), (4, -2), (2, -2),
    (0, 0), (1, -1), (0, 0), (2, 0), (0, 0), (1, -1)]
private def wal21Hi1 : Fin 12 → ℤ × ℤ :=
  ![(0, 0), (2, 0), (4, 0), (0, 0), (2, 0), (1, -1),
    (4, -2), (14, -8), (2, 0), (6, -2), (4, -2), (0, 0)]

private def wal21Aff (p : ℤ × ℤ) (a : Fin 3) : ℤ × ℤ :=
  (p.1 - 3 * p.2 - 2 * (a.val : ℤ), -p.1 + p.2 + 2 * (a.val : ℤ))

private theorem quadVal3Q4_wal21Aff (p : ℤ × ℤ) (a : Fin 3) :
    quadVal 3 4 (wal21Aff p a) =
      -((Real.sqrt 3 - 1) / 2) * quadVal 3 2 p + (a.val : ℝ) * ((Real.sqrt 3 - 1) / 2) := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [quadVal, wal21Aff, Nat.cast_ofNat]; push_cast
  calc
    ((p.1 : ℝ) - 3 * (p.2 : ℝ) - 2 * (a.val : ℝ) +
        (-(p.1 : ℝ) + (p.2 : ℝ) + 2 * (a.val : ℝ)) * Real.sqrt 3) / 4
        = -((Real.sqrt 3 - 1) / 2) * (((p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 3) / 2) +
            (a.val : ℝ) * ((Real.sqrt 3 - 1) / 2) +
            (p.2 : ℝ) * (Real.sqrt 3 * Real.sqrt 3 - 3) / 4 := by ring
    _ = -((Real.sqrt 3 - 1) / 2) * (((p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 3) / 2) +
            (a.val : ℝ) * ((Real.sqrt 3 - 1) / 2) := by rw [hsq]; ring

private theorem quadVal3_wal21Aff (p : ℤ × ℤ) (a : Fin 3) :
    quadVal 3 2 (wal21Aff p a) =
      -(Real.sqrt 3 - 1) * quadVal 3 2 p + (a.val : ℝ) * (Real.sqrt 3 - 1) := by
  have h := quadVal3Q4_wal21Aff p a; simp only [quadVal, Nat.cast_ofNat] at h ⊢; linarith

private def wal21TransCheck : Bool :=
  (List.finRange 12).all fun q ↦
    (List.finRange 3).all fun a ↦
      match wal21Step q a with
      | none => true
      | some q' =>
        let a0lo := wal21Aff (wal21Hi1 q) a; let a0hi := wal21Aff (wal21Lo1 q) a
        let a1lo := wal21Aff (wal21Hi0 q) a; let a1hi := wal21Aff (wal21Lo0 q) a
        quadLeZ 3 (2 * (wal21Lo0 q').1) (2 * (wal21Lo0 q').2) a0lo.1 a0lo.2 &&
        quadLeZ 3 a0hi.1 a0hi.2 (2 * (wal21Hi0 q').1) (2 * (wal21Hi0 q').2) &&
        quadLeZ 3 (wal21Lo1 q').1 (wal21Lo1 q').2 a1lo.1 a1lo.2 &&
        quadLeZ 3 a1hi.1 a1hi.2 (wal21Hi1 q').1 (wal21Hi1 q').2

private theorem wal21TransCheck_eq_true : wal21TransCheck = true := by decide

private theorem wal21_step_bounds {q q' : Fin 12} {a : Fin 3} (hs : wal21Step q a = some q') :
    quadVal 3 2 (wal21Lo0 q') ≤ quadVal 3 4 (wal21Aff (wal21Hi1 q) a) ∧
    quadVal 3 4 (wal21Aff (wal21Lo1 q) a) ≤ quadVal 3 2 (wal21Hi0 q') ∧
    quadVal 3 2 (wal21Lo1 q') ≤ quadVal 3 2 (wal21Aff (wal21Hi0 q) a) ∧
    quadVal 3 2 (wal21Aff (wal21Lo0 q) a) ≤ quadVal 3 2 (wal21Hi1 q') := by
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp wal21TransCheck_eq_true q (List.mem_finRange q)) a (List.mem_finRange a)
  rw [hs] at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩
  have qle := @quadVal_le_of_quadLeZ 3
  exact ⟨qle (k₁ := 2) (k₂ := 1) (by norm_num) (by simpa using c1),
    qle (k₁ := 1) (k₂ := 2) (by norm_num) (by simpa using c2),
    qle (k₁ := 1) (k₂ := 1) (by norm_num) (by simpa using c3),
    qle (k₁ := 1) (k₂ := 1) (by norm_num) (by simpa using c4)⟩

private theorem wal21_beta_inv :
    ((Real.sqrt 3 - 1) / 2) *
        ((sqrtThreeSubOneDivTwoPartialQuotients 1 : ℝ) + (Real.sqrt 3 - 1)) = 1 ∧
    (Real.sqrt 3 - 1) * ((wal21ShiftPartialQuotients 1 : ℝ) + (Real.sqrt 3 - 1) / 2) = 1 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hd0 : (sqrtThreeSubOneDivTwoPartialQuotients 1 : ℝ) = 2 := by rw [wal21PQ_succ 0]; norm_num
  have hd1 : (wal21ShiftPartialQuotients 1 : ℝ) = 1 := by simp [wal21ShiftPartialQuotients]
  rw [hd0, hd1]; exact ⟨by nlinarith, by nlinarith⟩

private theorem wal21DFAO_eval_invariant {w : List (Fin 3)} {q : Fin 12}
    (heval : wal21DFAO.eval w = some q) :
    quadVal 3 2 (wal21Lo0 q) ≤
        ostrowskiBinetErr sqrtThreeSubOneDivTwoPartialQuotients ((Real.sqrt 3 - 1) / 2)
          (w.map Fin.val) ∧
      ostrowskiBinetErr sqrtThreeSubOneDivTwoPartialQuotients ((Real.sqrt 3 - 1) / 2)
          (w.map Fin.val) ≤ quadVal 3 2 (wal21Hi0 q) ∧
      quadVal 3 2 (wal21Lo1 q) ≤
        ostrowskiBinetErr wal21ShiftPartialQuotients (Real.sqrt 3 - 1) (w.map Fin.val) ∧
      ostrowskiBinetErr wal21ShiftPartialQuotients (Real.sqrt 3 - 1) (w.map Fin.val) ≤
        quadVal 3 2 (wal21Hi1 q) := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    have hq0 : q = 0 := Option.some.inj heval.symm; subst hq0
    simp [quadVal, wal21Lo0, wal21Hi0, wal21Lo1, wal21Hi1, ostrowskiBinetErr_nil]
  | append_singleton u a ih =>
    rw [PartialDFAO.eval_append_singleton] at heval
    cases hu : wal21DFAO.eval u with
    | none => rw [hu] at heval; simp at heval
    | some qprev =>
      rw [hu] at heval
      rcases ih hu with ⟨hlo0, hhi0, hlo1, hhi1⟩
      rcases wal21_step_bounds heval with ⟨b1, b2, b3, b4⟩
      have hrt : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have hb0_neg : -((Real.sqrt 3 - 1) / 2) ≤ 0 := by linarith
      have hb1_neg : -(Real.sqrt 3 - 1) ≤ 0 := by linarith
      rw [List.map_append, List.map_singleton,
        ostrowskiBinetErr_append_singleton wal21Shift_of_d0 wal21_beta_inv.1,
        ostrowskiBinetErr_append_singleton wal21Shift_of_d1 wal21_beta_inv.2]
      exact ⟨by linarith [mul_le_mul_of_nonpos_left hhi1 hb0_neg,
          quadVal3Q4_wal21Aff (wal21Hi1 qprev) a],
        by linarith [mul_le_mul_of_nonpos_left hlo1 hb0_neg,
          quadVal3Q4_wal21Aff (wal21Lo1 qprev) a],
        by linarith [mul_le_mul_of_nonpos_left hhi0 hb1_neg,
          quadVal3_wal21Aff (wal21Hi0 qprev) a],
        by linarith [mul_le_mul_of_nonpos_left hlo0 hb1_neg,
          quadVal3_wal21Aff (wal21Lo0 qprev) a]⟩

private theorem wal21_output_bounds {q : Fin 12} (hacc : wal21BaseMap q ∈ wal21OstBaseDFA.accept) :
    ∃ d : Fin 2, wal21Output q = some d ∧
      (((d.val : ℝ) / 2 ≤ quadVal 3 2 (wal21Lo0 q) ∧
          quadVal 3 2 (wal21Hi0 q) ≤ ((d.val + 1 : ℕ) : ℝ) / 2) ∨
        ((d.val : ℝ) / 2 - 1 ≤ quadVal 3 2 (wal21Lo0 q) ∧
          quadVal 3 2 (wal21Hi0 q) ≤ ((d.val + 1 : ℕ) : ℝ) / 2 - 1)) :=
  quad_output_bounds (D := 3) (s := 1) (den := 2) (by norm_num) (by norm_num)
    (fun q ↦ wal21OstIsAcc (some (wal21BaseMap q))) (by decide)
    ((wal21OstIsAcc_some_iff (wal21BaseMap q)).mp hacc)

/-- Universal correctness of `wal21DFAO` on every valid `[0, \overline{2, 1}]`-Ostrowski word `w`:
`wal21DFAO.compute w` outputs `⌊2 * [w]_β * β⌋₊ - 2 * ⌊[w]_β * β⌋₊` for `β = (√3 - 1)/2`. -/
theorem wal21DFAO_compute_of_isValidOstrowskiFinWord {w : List (Fin 3)}
    (hw : IsValidOstrowskiFinWord sqrtThreeSubOneDivTwoPartialQuotients w) :
    Option.map Fin.val (wal21DFAO.compute w) =
      some (⌊2 * (ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients w : ℝ) *
            ((Real.sqrt 3 - 1) / 2)⌋₊ -
          2 * ⌊(ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients w : ℝ) *
            ((Real.sqrt 3 - 1) / 2)⌋₊) := by
  have hβ0 : 0 ≤ (Real.sqrt 3 - 1) / 2 := by
    have : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
  exact dfao_compute_of_valid (M := wal21DFAO) (B := wal21OstBaseDFA) (bmap := wal21BaseMap)
    (lo0 := wal21Lo0) (hi0 := wal21Hi0) (D := 3) (den := 2)
    sqrtThreeSubOneDivTwo_pos irrational_sqrtThreeSubOneDivTwo hβ0
    wal21DFAO_hasLeadingZeroLoop rfl rfl wal21OstBaseDFA_accepts_iff wal21DFAO_eval_map_base
    (fun h ↦ ⟨(wal21DFAO_eval_invariant h).1, (wal21DFAO_eval_invariant h).2.1⟩)
    wal21_output_bounds hw

/-- Universal base-`2` correctness of `wal21DFAO` on all powers of `2`: for every `n : ℕ`,
running `wal21DFAO` on `wal21Word (2 ^ n)` outputs the `n`-th base-`2` fractional digit of
`β = (√3 - 1)/2`. -/
theorem wal21DFAO_computes_sqrtThreeSubOneDivTwo_base2 (n : ℕ) :
    Option.map Fin.val (wal21DFAO.compute (wal21Word (2 ^ n))) =
      some (baseBDigit 2 ((Real.sqrt 3 - 1) / 2) n) := by
  have hβ0 : 0 ≤ (Real.sqrt 3 - 1) / 2 := by
    have : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
  rw [wal21DFAO_compute_of_isValidOstrowskiFinWord (isValidOstrowskiFinWord_wal21Word (2 ^ n)),
    ostrowskiFinWordEval_wal21Word, baseBDigit_two_eq_natFloor_sub hβ0 n]

/-- Universal base-`2` correctness of `wal21DFAO` for `√3 + 1` (Section 4.4.2): running
`wal21DFAO` on `wal21Word (2 ^ (n + 1))` outputs the `n`-th base-`2` fractional digit of
`√3 + 1`. -/
theorem wal21DFAO_computes_sqrtThreeAddOne_base2 (n : ℕ) :
    Option.map Fin.val (wal21DFAO.compute (wal21Word (2 ^ (n + 1)))) =
      some (baseBDigit 2 (Real.sqrt 3 + 1) n) := by
  rw [wal21DFAO_computes_sqrtThreeSubOneDivTwo_base2 (n + 1), baseBDigit_sqrtThreeAddOne_eq]

/-- Verification of the `[0, \overline{2, 1}]`-Ostrowski representations of the first five powers
of `2` (`1, 2, 4, 8, 16`) and their acceptance by `wal21OstBaseDFA`. -/
theorem ostrowskiWordEval_wal21_powers_of_two :
    List.map (ostrowskiWordEval sqrtThreeSubOneDivTwoPartialQuotients)
        [[1], [1, 0], [1, 0, 1], [1, 0, 0, 0], [1, 0, 1, 1, 0]] =
      [1, 2, 4, 8, 16] ∧
      ([1] : List (Fin 3)) ∈ wal21OstBaseDFA.accepts ∧
      ([1, 0] : List (Fin 3)) ∈ wal21OstBaseDFA.accepts ∧
      ([1, 0, 1] : List (Fin 3)) ∈ wal21OstBaseDFA.accepts ∧
      ([1, 0, 0, 0] : List (Fin 3)) ∈ wal21OstBaseDFA.accepts ∧
      ([1, 0, 1, 1, 0] : List (Fin 3)) ∈ wal21OstBaseDFA.accepts := by
  refine ⟨by decide, ⟨1, by simp [wal21OstBaseDFA], by decide⟩,
    ⟨0, by simp [wal21OstBaseDFA], by decide⟩, ⟨1, by simp [wal21OstBaseDFA], by decide⟩,
    ⟨0, by simp [wal21OstBaseDFA], by decide⟩, ⟨5, by simp [wal21OstBaseDFA], by decide⟩⟩

/-- Evaluation of `wal21DFAO` on the `[0, \overline{2, 1}]`-Ostrowski representations of
`2^0, …, 2^4`, outputting `[0, 1, 0, 1, 1]`. -/
theorem wal21DFAO_pow_two_digits :
    List.map wal21DFAO.compute [[1], [1, 0], [1, 0, 1], [1, 0, 0, 0], [1, 0, 1, 1, 0]] =
      [some 0, some 1, some 0, some 1, some 1] := by decide

private def wal21ReachWord : Fin 12 → List (Fin 3) :=
  ![[], [1], [2], [1, 0], [1, 1], [2, 0], [1, 0, 0], [1, 1, 0], [2, 0, 0], [2, 0, 1],
    [1, 1, 0, 0], [2, 0, 0, 0]]
private def wal21DistSuffixes : List (List (Fin 3)) := [[], [0], [1], [2], [0, 0], [0, 2]]

/-- `wal21DFAO` is Myhill–Nerode minimal: all `12` states are reachable, live, and pairwise
distinguishable. -/
theorem wal21DFAO_isMinimal : wal21DFAO.IsMinimal :=
  partialDFAO_isMinimal_of_witnesses wal21DFAO wal21ReachWord wal21DistSuffixes
    (by decide) (by decide) (by decide)

/-- Any partial DFAO computing the exact same partial function `List (Fin 3) → Option (Fin 2)` as
`wal21DFAO` has at least `12` states. -/
theorem wal21DFAO_card_le {τ : Type*} [Fintype τ] (N : PartialDFAO (Fin 3) τ (Fin 2))
    (heq : ∀ w, N.compute w = wal21DFAO.compute w) : 12 ≤ Fintype.card τ := by
  simpa using PartialDFAO.card_le_of_isMinimal wal21DFAO wal21DFAO_isMinimal N heq

/-! ### Part 2: Figure 8 — Base DFA and DFAO for `(√17 - 3)/4 = [0, \overline{3, 1, 1}]` -/

/-- Transition function for the 8-state Ostrowski base DFA `cf0311OstBaseDFA` for
`β = (√17 - 3)/4 = [0, \overline{3, 1, 1}]`. -/
@[expose] def cf0311OstBaseStep (s : Fin 8) (a : Fin 4) : Option (Fin 8) :=
  match s.val, a.val with
  | 0, 0 | 1, 0 => some 0 | 0, 1 => some 1
  | 0, 2 | 6, 0 | 6, 1 | 6, 2 | 7, 0 => some 2 | 0, 3 | 6, 3 => some 3
  | 1, 1 | 2, 1 => some 4 | 2, 0 | 3, 0 => some 5
  | 4, 0 | 5, 0 => some 6 | 5, 1 => some 7
  | _, _ => none

/-- The 8-state Ostrowski base DFA recognizing valid `[0, \overline{3, 1, 1}]`-Ostrowski words
(`start := 0`, `accept := {0, 1, 2}`). -/
@[expose] def cf0311OstBaseDFA : PartialDFA (Fin 4) (Fin 8) where
  step := cf0311OstBaseStep
  start := 0
  accept := {0, 1, 2}

/-- Explicit characterization of the accepting states `{0, 1, 2}` of `cf0311OstBaseDFA`. -/
@[simp] theorem mem_accept_cf0311OstBaseDFA (s : Fin 8) :
    s ∈ cf0311OstBaseDFA.accept ↔ s = 0 ∨ s = 1 ∨ s = 2 := by
  simp [cf0311OstBaseDFA]

private def cf0311Shift1PartialQuotients : ℕ → ℕ
  | 0 => 0 | n + 1 => if n % 3 = 2 then 3 else 1
private def cf0311Shift2PartialQuotients : ℕ → ℕ
  | 0 => 0 | n + 1 => if n % 3 = 1 then 3 else 1

private def cf0311StateStatus : Option (Fin 8) → OstStatus × OstStatus × OstStatus
  | some 0 => (.strict, .strict, .strict) | some 1 => (.strict, .maxLast, .maxLast)
  | some 2 => (.strict, .inv, .inv) | some 3 => (.maxLast, .inv, .inv)
  | some 4 => (.inv, .inv, .maxLast) | some 5 => (.inv, .inv, .strict)
  | some 6 => (.inv, .strict, .inv) | some 7 => (.inv, .maxLast, .inv)
  | none => (.inv, .inv, .inv)

private theorem cf0311StateStatus_step :
    ∀ (s : Option (Fin 8)) (a : Fin 4),
      cf0311StateStatus (s.bind (fun q ↦ cf0311OstBaseStep q a)) =
        (ostStatusStep 3 (cf0311StateStatus s).2.1 a.val,
          ostStatusStep 1 (cf0311StateStatus s).2.2 a.val,
          ostStatusStep 1 (cf0311StateStatus s).1 a.val) := by decide

private theorem cf0311PQ_succ (n : ℕ) :
    cf0311PartialQuotients (n + 1) = if n % 3 = 0 then 3 else 1 := rfl

private theorem cf0311Shift_01 :
    ∀ k ≥ 1, cf0311Shift1PartialQuotients k = cf0311PartialQuotients (k + 1) := by
  intro k hk; rcases k with _ | n; · omega
  simp only [cf0311Shift1PartialQuotients, cf0311PQ_succ]; split_ifs <;> omega

private theorem cf0311Shift_12 :
    ∀ k ≥ 1, cf0311Shift2PartialQuotients k = cf0311Shift1PartialQuotients (k + 1) := by
  intro k hk; rcases k with _ | n; · omega
  simp only [cf0311Shift2PartialQuotients, cf0311Shift1PartialQuotients]; split_ifs <;> omega

private theorem cf0311Shift_20 :
    ∀ k ≥ 1, cf0311PartialQuotients k = cf0311Shift2PartialQuotients (k + 1) := by
  intro k hk; rcases k with _ | n; · omega
  simp only [cf0311PQ_succ, cf0311Shift2PartialQuotients]; split_ifs <;> omega

private theorem cf0311OstBaseDFA_eval_status (w : List (Fin 4)) :
    HasOstStatus cf0311PartialQuotients (w.map Fin.val)
        (cf0311StateStatus (cf0311OstBaseDFA.eval w)).1 ∧
      HasOstStatus cf0311Shift1PartialQuotients (w.map Fin.val)
        (cf0311StateStatus (cf0311OstBaseDFA.eval w)).2.1 ∧
      HasOstStatus cf0311Shift2PartialQuotients (w.map Fin.val)
        (cf0311StateStatus (cf0311OstBaseDFA.eval w)).2.2 := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨hasOstStatus_nil _, hasOstStatus_nil _, hasOstStatus_nil _⟩
  | append_singleton u a ih =>
    rw [partialDFA_eval_append_singleton, List.map_append, List.map_singleton,
      show cf0311OstBaseDFA.step = cf0311OstBaseStep from rfl, cf0311StateStatus_step]
    exact ⟨hasOstStatus_append_singleton (by decide) cf0311Shift_01 ih.2.1 a.val,
      hasOstStatus_append_singleton (by decide) cf0311Shift_12 ih.2.2 a.val,
      hasOstStatus_append_singleton (by decide) cf0311Shift_20 ih.1 a.val⟩

/-- Exact language theorem for `cf0311OstBaseDFA`: a word `w : List (Fin 4)` is accepted if and
only if it is a valid `[0, \overline{3, 1, 1}]`-Ostrowski word. -/
theorem cf0311OstBaseDFA_accepts_iff (w : List (Fin 4)) :
    w ∈ cf0311OstBaseDFA.accepts ↔ IsValidOstrowskiFinWord cf0311PartialQuotients w := by
  have hiff := hasOstStatus_strict_iff (cf0311OstBaseDFA_eval_status w).1
  rw [isValidOstrowskiFinWord_iff, hiff, PartialDFA.mem_accepts_iff]
  cases h : cf0311OstBaseDFA.eval w with
  | none => simp [cf0311StateStatus]
  | some s =>
    simp only [Option.some.injEq]; fin_cases s <;> simp [cf0311OstBaseDFA, cf0311StateStatus]

private def cf0311OstReach : Fin 8 → List (Fin 4) :=
  ![[], [1], [2], [3], [1, 1], [2, 0], [1, 1, 0], [2, 0, 1]]
private def cf0311OstLive : Fin 8 → List (Fin 4) :=
  ![[], [], [], [0, 0, 0], [0, 0], [0, 0], [0], [0]]
private def cf0311OstDist : List (List (Fin 4)) := [[], [0], [1], [0, 0], [1, 0]]
private def cf0311OstIsAcc : Option (Fin 8) → Bool | some 0 | some 1 | some 2 => true | _ => false

private theorem cf0311OstIsAcc_iff (s : Option (Fin 8)) :
    s ∈ cf0311OstBaseDFA.toDFA.accept ↔ cf0311OstIsAcc s = true := by
  cases s with
  | none => simp [cf0311OstIsAcc]
  | some q => fin_cases q <;> simp [cf0311OstIsAcc, cf0311OstBaseDFA]

private theorem cf0311OstIsAcc_some_iff (q : Fin 8) :
    q ∈ cf0311OstBaseDFA.accept ↔ cf0311OstIsAcc (some q) = true := by
  fin_cases q <;> simp [cf0311OstIsAcc, cf0311OstBaseDFA]

/-- The live Myhill–Nerode state count of `cf0311OstBaseDFA.accepts` is `8`. -/
theorem liveStateCount_cf0311OstBaseDFA_accepts :
    liveStateCount cf0311OstBaseDFA.accepts = 8 :=
  partialDFA_liveStateCount_eq cf0311OstBaseDFA cf0311OstReach cf0311OstLive cf0311OstDist
    cf0311OstIsAcc cf0311OstIsAcc_iff (by decide) (by decide) (by decide)

/-- Every finite partial DFA recognizing `cf0311OstBaseDFA.accepts` has at least `8` states. -/
theorem cf0311OstBaseDFA_card_le_of_accepts_eq {τ : Type*} [Finite τ]
    (N : PartialDFA (Fin 4) τ)
    (hN : N.accepts = cf0311OstBaseDFA.accepts) : 8 ≤ Nat.card τ := by
  have h := liveStateCount_le_of_partialDFA_accepts_eq
    (N.accepts_eq_toDFA_accepts.symm.trans hN)
  rwa [liveStateCount_cf0311OstBaseDFA_accepts] at h

/-- Transition function for the 16-state DFAO `cf0311DFAO` computing the base-`2` digits of
`β = (√17 - 3)/4 = [0, \overline{3, 1, 1}]`. -/
@[expose] def cf0311Step (q : Fin 16) (a : Fin 4) : Option (Fin 16) :=
  match q.val, a.val with
  | 0, 0 => some 0 | 0, 1 | 4, 1 | 7, 1 => some 1
  | 0, 2 | 4, 2 | 7, 2 | 8, 2 | 15, 2 => some 2
  | 0, 3 | 4, 3 | 7, 3 | 8, 3 | 9, 3 | 15, 3 => some 3
  | 1, 0 | 7, 0 => some 4 | 1, 1 | 2, 1 | 11, 1 | 12, 1 => some 5
  | 2, 0 | 3, 0 => some 6 | 4, 0 => some 7 | 5, 0 | 14, 0 => some 8
  | 6, 0 => some 9 | 6, 1 | 13, 1 | 14, 1 => some 10
  | 8, 0 | 8, 1 | 9, 1 | 9, 2 | 15, 1 => some 11
  | 9, 0 | 10, 0 | 15, 0 => some 12 | 11, 0 => some 13
  | 12, 0 => some 14 | 13, 0 => some 15
  | _, _ => none

/-- Output function for `cf0311DFAO` (states `2`, `4`, `12` output `1`; all others output `0`). -/
@[expose] def cf0311Output (q : Fin 16) : Option (Fin 2) :=
  if q.val = 2 ∨ q.val = 4 ∨ q.val = 12 then some 1 else some 0

/-- The 16-state partial DFAO computing the `n`-th base-`2` digit of
`β = (√17 - 3)/4 = [0, \overline{3, 1, 1}]` on the `[0, \overline{3, 1, 1}]`-Ostrowski
representation of `2^n`. -/
@[expose] def cf0311DFAO : PartialDFAO (Fin 4) (Fin 16) (Fin 2) where
  step := cf0311Step
  start := 0
  output := cf0311Output

/-- Mapping each state of `cf0311DFAO` to its base state in `cf0311OstBaseDFA`. -/
@[expose] def cf0311BaseMap : Fin 16 → Fin 8 :=
  ![0, 1, 2, 3, 0, 4, 5, 0, 6, 6, 7, 2, 2, 5, 5, 6]

/-- State-base relation `b_{i, s}` between `cf0311DFAO` and `cf0311OstBaseDFA`. -/
@[expose] def cf0311BaseRel (i : Fin 16) (s : Fin 8) : Prop := cf0311BaseMap i = s

/-- Decidability of `cf0311BaseRel`. -/
instance instDecidableRelCf0311BaseRel : DecidableRel cf0311BaseRel :=
  fun i s ↦ inferInstanceAs (Decidable (cf0311BaseMap i = s))

/-- `cf0311DFAO` has a start-state self-loop on digit `0`. -/
theorem cf0311DFAO_hasLeadingZeroLoop : cf0311DFAO.HasLeadingZeroLoop 0 := rfl

/-- Leading-zero invariance of `cf0311DFAO.compute`. -/
theorem cf0311DFAO_compute_replicate_zero_append (k : ℕ) (w : List (Fin 4)) :
    cf0311DFAO.compute (List.replicate k 0 ++ w) = cf0311DFAO.compute w :=
  cf0311DFAO.compute_replicate_zero_append cf0311DFAO_hasLeadingZeroLoop k w

private theorem cf0311BaseMap_hom :
    ∀ (q : Fin 16) (a : Fin 4),
      (cf0311Step q a).map cf0311BaseMap = cf0311OstBaseStep (cf0311BaseMap q) a := by decide

private theorem cf0311DFAO_eval_map_base (w : List (Fin 4)) :
    (cf0311DFAO.eval w).map cf0311BaseMap = cf0311OstBaseDFA.eval w :=
  partialDFAO_eval_map_eq cf0311DFAO cf0311OstBaseDFA cf0311BaseMap rfl cf0311BaseMap_hom w

/-- Canonical `[0, \overline{3, 1, 1}]`-Ostrowski word of `n : ℕ` over `Fin 4`. -/
@[expose] def cf0311Word (n : ℕ) : List (Fin 4) :=
  ((ostrowskiWordAux cf0311PartialQuotients n n).dropWhile (· == 0)).map (Fin.ofNat 4)

private theorem cf0311_pos : ∀ i ≥ 1, 1 ≤ cf0311PartialQuotients i := by
  intro i hi; rcases i with _ | m; · omega
  simp only [cf0311PQ_succ]; split_ifs <;> omega

private theorem cf0311_le_three : ∀ i ≥ 1, cf0311PartialQuotients i ≤ 3 := by
  intro i hi; rcases i with _ | m; · omega
  simp only [cf0311PQ_succ]; split_ifs <;> omega

/-- `cf0311Word n` is a valid `[0, \overline{3, 1, 1}]`-Ostrowski word for every `n : ℕ`. -/
theorem isValidOstrowskiFinWord_cf0311Word (n : ℕ) :
    IsValidOstrowskiFinWord cf0311PartialQuotients (cf0311Word n) :=
  (ostrowskiCanonWord_spec cf0311_pos (by decide) cf0311_le_three n).1

/-- `cf0311Word n` is canonical (valid and without leading zeros) for every `n : ℕ`. -/
theorem isCanonicalOstrowskiWord_cf0311Word (n : ℕ) :
    IsCanonicalOstrowskiWord cf0311PartialQuotients ((cf0311Word n).map Fin.val) :=
  (ostrowskiCanonWord_spec cf0311_pos (by decide) cf0311_le_three n).2.1

/-- `cf0311Word n` evaluates to `n` under `[0, \overline{3, 1, 1}]`-Ostrowski numeration. -/
theorem ostrowskiFinWordEval_cf0311Word (n : ℕ) :
    ostrowskiFinWordEval cf0311PartialQuotients (cf0311Word n) = n :=
  (ostrowskiCanonWord_spec cf0311_pos (by decide) cf0311_le_three n).2.2

/-- Walnut Beatty-shift identity `pv2bn` (Section 4.4.3): for `1 ≤ n`, appending `[0, 0, 0]` to
`cf0311Word (n - 1)` evaluates to `4 ⌊n (√17 - 3)/4⌋₊ + 7 (n - 1)`. -/
theorem pv2bn_identity {n : ℕ} (hn : 1 ≤ n) :
    ostrowskiFinWordEval cf0311PartialQuotients (cf0311Word (n - 1) ++ [0, 0, 0]) =
      4 * ⌊(n : ℝ) * ((Real.sqrt 17 - 3) / 4)⌋₊ + 7 * (n - 1) := by
  have hper : ∀ k ≥ 1, cf0311PartialQuotients (k + 3) = cf0311PartialQuotients k := by
    rintro (_ | j) hk; · omega
    · simp only [cf0311PQ_succ, Nat.add_mod_right]
  have h := ostrowskiWordEval_beatty_shift (m := 3) (by omega) (by decide) hper
    isOstrowskiConvergentFor_cf0311
    ((isValidOstrowskiFinWord_iff _ _).mp (isValidOstrowskiFinWord_cf0311Word (n - 1))) hn
    (ostrowskiFinWordEval_cf0311Word (n - 1))
  rw [ostrowskiFinWordEval_eq, List.map_append]
  simp only [List.map_cons, List.map_nil, Fin.val_zero]
  simpa only [List.replicate_succ, List.replicate_zero,
    show GenContFract.cfDen (fun j ↦ cf0311PartialQuotients (j + 1)) 3 = 7 by decide,
    show GenContFract.cfDen (fun j ↦ cf0311PartialQuotients (j + 1)) 2 = 4 by decide,
    add_comm] using h

/-- Walnut linear-Beatty identity `pv2an` (Section 4.4.3):
`⌊n (√17 + 3)/2⌋₊ = ⌊2 n (√17 - 3)/4⌋₊ + 3 n`. -/
theorem pv2an_identity (n : ℕ) :
    ⌊(n : ℝ) * ((Real.sqrt 17 + 3) / 2)⌋₊ =
      ⌊(2 * n : ℝ) * ((Real.sqrt 17 - 3) / 4)⌋₊ + 3 * n := by
  have hβ0 : 0 ≤ (Real.sqrt 17 - 3) / 4 := by
    have : (4 : ℝ) < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
  have h := natFloor_mul_ratLinear_eq_div hβ0 3 2 (c := 1) (by omega) n
  have hrat : (((3 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * ((Real.sqrt 17 - 3) / 4)) / ((1 : ℕ) : ℝ) =
      (Real.sqrt 17 + 3) / 2 := by push_cast; ring
  rw [hrat] at h
  simpa using h

/-- Shifted base-`2` digit identity relating `(√17 + 3)/2` and `(√17 - 3)/4` (Section 4.4.3):
`baseBDigit 2 ((√17 + 3)/2) n = baseBDigit 2 ((√17 - 3)/4) (n + 1)`. -/
theorem baseBDigit_sqrt17AddThreeDivTwo_eq (n : ℕ) :
    baseBDigit 2 ((Real.sqrt 17 + 3) / 2) n = baseBDigit 2 ((Real.sqrt 17 - 3) / 4) (n + 1) := by
  rw [show (Real.sqrt 17 + 3) / 2 = 2 * ((Real.sqrt 17 - 3) / 4) + ((3 : ℕ) : ℝ) by
      push_cast; ring,
    baseBDigit_add_nat, baseBDigit_two_mul]

/-! #### Exact `ℚ(√17)` Interval Invariant for `cf0311DFAO` -/

private def cf0311Lo0 : Fin 16 → ℤ × ℤ :=
  ![(0, 0), (49, -11), (8, 0), (28, -4), (9, -3), (48, -12), (8, -4), (0, 0),
    (25, -7), (20, -4), (65, -15), (0, 0), (12, -4), (12, -4), (3216, -780), (309, -75)]
private def cf0311Hi0 : Fin 16 → ℤ × ℤ :=
  ![(0, 0), (11, -1), (28, -4), (16, 0), (0, 0), (24, -4), (12, -4), (23, -5),
    (39, -9), (27, -5), (15, -1), (8, 0), (0, 0), (396, -96), (36, -8), (20, -4)]
private def cf0311Lo1 : Fin 16 → ℤ × ℤ :=
  ![(0, 0), (24, -4), (16, 0), (-18, 10), (8, -4), (18, -6), (2, -6), (0, 0),
    (24, -8), (20, -4), (40, -8), (222, -54), (14, -6), (4, -4), (1410, -342), (0, 0)]
private def cf0311Hi1 : Fin 16 → ℤ × ℤ :=
  ![(0, 0), (12, 0), (46, -6), (22, 2), (0, 0), (22, -2), (4, -4), (36, -8),
    (0, 0), (40, -8), (16, 0), (16, 0), (1806, -438), (174, -42), (46, -10), (20, -4)]
private def cf0311Lo2 : Fin 16 → ℤ × ℤ :=
  ![(0, 0), (23, -3), (14, 2), (16, 4), (7, -3), (20, -4), (4, -4), (0, 0),
    (23, -7), (20, -4), (39, -7), (48, -12), (8, -4), (2, -2), (0, 0), (507, -123)]
private def cf0311Hi2 : Fin 16 → ℤ × ℤ :=
  ![(0, 0), (11, 1), (28, 0), (24, 4), (0, 0), (16, 0), (2, -2), (15, -3),
    (63, -15), (19, -3), (15, 1), (14, 2), (396, -96), (0, 0), (20, -4), (20, -4)]

private def cf0311Aff0 (p : ℤ × ℤ) (a : Fin 4) : ℤ × ℤ :=
  (3 * p.1 - 17 * p.2 - 48 * (a.val : ℤ), -p.1 + 3 * p.2 + 16 * (a.val : ℤ))
private def cf0311Aff2 (p : ℤ × ℤ) (a : Fin 4) : ℤ × ℤ :=
  (p.1 - 17 * p.2 - 16 * (a.val : ℤ), -p.1 + p.2 + 16 * (a.val : ℤ))

private theorem quadVal17Q64_cf0311Aff0 (p : ℤ × ℤ) (a : Fin 4) :
    quadVal 17 64 (cf0311Aff0 p a) =
      -((Real.sqrt 17 - 3) / 4) * quadVal 17 16 p + (a.val : ℝ) * ((Real.sqrt 17 - 3) / 4) := by
  have hsq : Real.sqrt 17 * Real.sqrt 17 = 17 := Real.mul_self_sqrt (by norm_num)
  simp only [quadVal, cf0311Aff0, Nat.cast_ofNat]; push_cast
  calc
    (3 * (p.1 : ℝ) - 17 * (p.2 : ℝ) - 48 * (a.val : ℝ) +
        (-(p.1 : ℝ) + 3 * (p.2 : ℝ) + 16 * (a.val : ℝ)) * Real.sqrt 17) / 64
        = -((Real.sqrt 17 - 3) / 4) * (((p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 17) / 16) +
            (a.val : ℝ) * ((Real.sqrt 17 - 3) / 4) +
            (p.2 : ℝ) * (Real.sqrt 17 * Real.sqrt 17 - 17) / 64 := by ring
    _ = -((Real.sqrt 17 - 3) / 4) * (((p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 17) / 16) +
            (a.val : ℝ) * ((Real.sqrt 17 - 3) / 4) := by rw [hsq]; ring

private theorem quadVal17Q32_cf0311Aff0 (p : ℤ × ℤ) (a : Fin 4) :
    quadVal 17 32 (cf0311Aff0 p a) =
      -((Real.sqrt 17 - 3) / 2) * quadVal 17 16 p + (a.val : ℝ) * ((Real.sqrt 17 - 3) / 2) := by
  have h := quadVal17Q64_cf0311Aff0 p a; simp only [quadVal, Nat.cast_ofNat] at h ⊢; linarith

private theorem quadVal17Q64_cf0311Aff2 (p : ℤ × ℤ) (a : Fin 4) :
    quadVal 17 64 (cf0311Aff2 p a) =
      -((Real.sqrt 17 - 1) / 4) * quadVal 17 16 p + (a.val : ℝ) * ((Real.sqrt 17 - 1) / 4) := by
  have hsq : Real.sqrt 17 * Real.sqrt 17 = 17 := Real.mul_self_sqrt (by norm_num)
  simp only [quadVal, cf0311Aff2, Nat.cast_ofNat]; push_cast
  calc
    ((p.1 : ℝ) - 17 * (p.2 : ℝ) - 16 * (a.val : ℝ) +
        (-(p.1 : ℝ) + (p.2 : ℝ) + 16 * (a.val : ℝ)) * Real.sqrt 17) / 64
        = -((Real.sqrt 17 - 1) / 4) * (((p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 17) / 16) +
            (a.val : ℝ) * ((Real.sqrt 17 - 1) / 4) +
            (p.2 : ℝ) * (Real.sqrt 17 * Real.sqrt 17 - 17) / 64 := by ring
    _ = -((Real.sqrt 17 - 1) / 4) * (((p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 17) / 16) +
            (a.val : ℝ) * ((Real.sqrt 17 - 1) / 4) := by rw [hsq]; ring

private def cf0311TransCheck : Bool :=
  (List.finRange 16).all fun q ↦
    (List.finRange 4).all fun a ↦
      match cf0311Step q a with
      | none => true
      | some q' =>
        let a0lo := cf0311Aff0 (cf0311Hi1 q) a; let a0hi := cf0311Aff0 (cf0311Lo1 q) a
        let a1lo := cf0311Aff0 (cf0311Hi2 q) a; let a1hi := cf0311Aff0 (cf0311Lo2 q) a
        let a2lo := cf0311Aff2 (cf0311Hi0 q) a; let a2hi := cf0311Aff2 (cf0311Lo0 q) a
        quadLeZ 17 (4 * (cf0311Lo0 q').1) (4 * (cf0311Lo0 q').2) a0lo.1 a0lo.2 &&
        quadLeZ 17 a0hi.1 a0hi.2 (4 * (cf0311Hi0 q').1) (4 * (cf0311Hi0 q').2) &&
        quadLeZ 17 (2 * (cf0311Lo1 q').1) (2 * (cf0311Lo1 q').2) a1lo.1 a1lo.2 &&
        quadLeZ 17 a1hi.1 a1hi.2 (2 * (cf0311Hi1 q').1) (2 * (cf0311Hi1 q').2) &&
        quadLeZ 17 (4 * (cf0311Lo2 q').1) (4 * (cf0311Lo2 q').2) a2lo.1 a2lo.2 &&
        quadLeZ 17 a2hi.1 a2hi.2 (4 * (cf0311Hi2 q').1) (4 * (cf0311Hi2 q').2)

private theorem cf0311TransCheck_eq_true : cf0311TransCheck = true := by decide

private theorem cf0311_step_bounds {q q' : Fin 16} {a : Fin 4} (hs : cf0311Step q a = some q') :
    quadVal 17 16 (cf0311Lo0 q') ≤ quadVal 17 64 (cf0311Aff0 (cf0311Hi1 q) a) ∧
    quadVal 17 64 (cf0311Aff0 (cf0311Lo1 q) a) ≤ quadVal 17 16 (cf0311Hi0 q') ∧
    quadVal 17 16 (cf0311Lo1 q') ≤ quadVal 17 32 (cf0311Aff0 (cf0311Hi2 q) a) ∧
    quadVal 17 32 (cf0311Aff0 (cf0311Lo2 q) a) ≤ quadVal 17 16 (cf0311Hi1 q') ∧
    quadVal 17 16 (cf0311Lo2 q') ≤ quadVal 17 64 (cf0311Aff2 (cf0311Hi0 q) a) ∧
    quadVal 17 64 (cf0311Aff2 (cf0311Lo0 q) a) ≤ quadVal 17 16 (cf0311Hi2 q') := by
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp cf0311TransCheck_eq_true q (List.mem_finRange q)) a (List.mem_finRange a)
  rw [hs] at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩
  have qle := @quadVal_le_of_quadLeZ 17
  exact ⟨qle (k₁ := 4) (k₂ := 1) (by norm_num) (by simpa using c1),
    qle (k₁ := 1) (k₂ := 4) (by norm_num) (by simpa using c2),
    qle (k₁ := 2) (k₂ := 1) (by norm_num) (by simpa using c3),
    qle (k₁ := 1) (k₂ := 2) (by norm_num) (by simpa using c4),
    qle (k₁ := 4) (k₂ := 1) (by norm_num) (by simpa using c5),
    qle (k₁ := 1) (k₂ := 4) (by norm_num) (by simpa using c6)⟩

private theorem cf0311_beta_inv :
    ((Real.sqrt 17 - 3) / 4) *
        ((cf0311PartialQuotients 1 : ℝ) + (Real.sqrt 17 - 3) / 2) = 1 ∧
    ((Real.sqrt 17 - 3) / 2) *
        ((cf0311Shift1PartialQuotients 1 : ℝ) + (Real.sqrt 17 - 1) / 4) = 1 ∧
    ((Real.sqrt 17 - 1) / 4) *
        ((cf0311Shift2PartialQuotients 1 : ℝ) + (Real.sqrt 17 - 3) / 4) = 1 := by
  have hsq : Real.sqrt 17 * Real.sqrt 17 = 17 := Real.mul_self_sqrt (by norm_num)
  have hd0 : (cf0311PartialQuotients 1 : ℝ) = 3 := by rw [cf0311PQ_succ 0]; norm_num
  have hd1 : (cf0311Shift1PartialQuotients 1 : ℝ) = 1 := by simp [cf0311Shift1PartialQuotients]
  have hd2 : (cf0311Shift2PartialQuotients 1 : ℝ) = 1 := by simp [cf0311Shift2PartialQuotients]
  rw [hd0, hd1, hd2]; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private theorem cf0311DFAO_eval_invariant {w : List (Fin 4)} {q : Fin 16}
    (heval : cf0311DFAO.eval w = some q) :
    quadVal 17 16 (cf0311Lo0 q) ≤
        ostrowskiBinetErr cf0311PartialQuotients ((Real.sqrt 17 - 3) / 4) (w.map Fin.val) ∧
      ostrowskiBinetErr cf0311PartialQuotients ((Real.sqrt 17 - 3) / 4) (w.map Fin.val) ≤
        quadVal 17 16 (cf0311Hi0 q) ∧
      quadVal 17 16 (cf0311Lo1 q) ≤
        ostrowskiBinetErr cf0311Shift1PartialQuotients ((Real.sqrt 17 - 3) / 2) (w.map Fin.val) ∧
      ostrowskiBinetErr cf0311Shift1PartialQuotients ((Real.sqrt 17 - 3) / 2) (w.map Fin.val) ≤
        quadVal 17 16 (cf0311Hi1 q) ∧
      quadVal 17 16 (cf0311Lo2 q) ≤
        ostrowskiBinetErr cf0311Shift2PartialQuotients ((Real.sqrt 17 - 1) / 4) (w.map Fin.val) ∧
      ostrowskiBinetErr cf0311Shift2PartialQuotients ((Real.sqrt 17 - 1) / 4) (w.map Fin.val) ≤
        quadVal 17 16 (cf0311Hi2 q) := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    have hq0 : q = 0 := Option.some.inj heval.symm; subst hq0
    simp [quadVal, cf0311Lo0, cf0311Hi0, cf0311Lo1, cf0311Hi1, cf0311Lo2, cf0311Hi2,
      ostrowskiBinetErr_nil]
  | append_singleton u a ih =>
    rw [PartialDFAO.eval_append_singleton] at heval
    cases hu : cf0311DFAO.eval u with
    | none => rw [hu] at heval; simp at heval
    | some qprev =>
      rw [hu] at heval
      rcases ih hu with ⟨hlo0, hhi0, hlo1, hhi1, hlo2, hhi2⟩
      rcases cf0311_step_bounds heval with ⟨b1, b2, b3, b4, b5, b6⟩
      have hrt : (4 : ℝ) < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have hb0_neg : -((Real.sqrt 17 - 3) / 4) ≤ 0 := by linarith
      have hb1_neg : -((Real.sqrt 17 - 3) / 2) ≤ 0 := by linarith
      have hb2_neg : -((Real.sqrt 17 - 1) / 4) ≤ 0 := by linarith
      rw [List.map_append, List.map_singleton,
        ostrowskiBinetErr_append_singleton cf0311Shift_01 cf0311_beta_inv.1,
        ostrowskiBinetErr_append_singleton cf0311Shift_12 cf0311_beta_inv.2.1,
        ostrowskiBinetErr_append_singleton cf0311Shift_20 cf0311_beta_inv.2.2]
      exact ⟨by linarith [mul_le_mul_of_nonpos_left hhi1 hb0_neg,
          quadVal17Q64_cf0311Aff0 (cf0311Hi1 qprev) a],
        by linarith [mul_le_mul_of_nonpos_left hlo1 hb0_neg,
          quadVal17Q64_cf0311Aff0 (cf0311Lo1 qprev) a],
        by linarith [mul_le_mul_of_nonpos_left hhi2 hb1_neg,
          quadVal17Q32_cf0311Aff0 (cf0311Hi2 qprev) a],
        by linarith [mul_le_mul_of_nonpos_left hlo2 hb1_neg,
          quadVal17Q32_cf0311Aff0 (cf0311Lo2 qprev) a],
        by linarith [mul_le_mul_of_nonpos_left hhi0 hb2_neg,
          quadVal17Q64_cf0311Aff2 (cf0311Hi0 qprev) a],
        by linarith [mul_le_mul_of_nonpos_left hlo0 hb2_neg,
          quadVal17Q64_cf0311Aff2 (cf0311Lo0 qprev) a]⟩

private theorem cf0311_output_bounds {q : Fin 16}
    (hacc : cf0311BaseMap q ∈ cf0311OstBaseDFA.accept) :
    ∃ d : Fin 2, cf0311Output q = some d ∧
      (((d.val : ℝ) / 2 ≤ quadVal 17 16 (cf0311Lo0 q) ∧
          quadVal 17 16 (cf0311Hi0 q) ≤ ((d.val + 1 : ℕ) : ℝ) / 2) ∨
        ((d.val : ℝ) / 2 - 1 ≤ quadVal 17 16 (cf0311Lo0 q) ∧
          quadVal 17 16 (cf0311Hi0 q) ≤ ((d.val + 1 : ℕ) : ℝ) / 2 - 1)) :=
  quad_output_bounds (D := 17) (s := 8) (den := 16) (by norm_num) (by norm_num)
    (fun q ↦ cf0311OstIsAcc (some (cf0311BaseMap q))) (by decide)
    ((cf0311OstIsAcc_some_iff (cf0311BaseMap q)).mp hacc)

/-- Universal correctness of `cf0311DFAO` on every valid `[0, \overline{3, 1, 1}]`-Ostrowski
word `w`: `cf0311DFAO.compute w` outputs `⌊2 * [w]_β * β⌋₊ - 2 * ⌊[w]_β * β⌋₊` for
`β = (√17 - 3)/4`. -/
theorem cf0311DFAO_compute_of_isValidOstrowskiFinWord {w : List (Fin 4)}
    (hw : IsValidOstrowskiFinWord cf0311PartialQuotients w) :
    Option.map Fin.val (cf0311DFAO.compute w) =
      some (⌊2 * (ostrowskiFinWordEval cf0311PartialQuotients w : ℝ) *
            ((Real.sqrt 17 - 3) / 4)⌋₊ -
          2 * ⌊(ostrowskiFinWordEval cf0311PartialQuotients w : ℝ) *
            ((Real.sqrt 17 - 3) / 4)⌋₊) := by
  have hβ0 : 0 ≤ (Real.sqrt 17 - 3) / 4 := by
    have : (4 : ℝ) < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
  exact dfao_compute_of_valid (M := cf0311DFAO) (B := cf0311OstBaseDFA) (bmap := cf0311BaseMap)
    (lo0 := cf0311Lo0) (hi0 := cf0311Hi0) (D := 17) (den := 16)
    cf0311_pos irrational_cf0311 hβ0
    cf0311DFAO_hasLeadingZeroLoop rfl rfl cf0311OstBaseDFA_accepts_iff cf0311DFAO_eval_map_base
    (fun h ↦ ⟨(cf0311DFAO_eval_invariant h).1, (cf0311DFAO_eval_invariant h).2.1⟩)
    cf0311_output_bounds hw

/-- Universal base-`2` correctness of `cf0311DFAO` on all powers of `2`: for every `n : ℕ`,
running `cf0311DFAO` on `cf0311Word (2 ^ n)` outputs the `n`-th base-`2` fractional digit of
`β = (√17 - 3)/4`. -/
theorem cf0311DFAO_computes_cf0311_base2 (n : ℕ) :
    Option.map Fin.val (cf0311DFAO.compute (cf0311Word (2 ^ n))) =
      some (baseBDigit 2 ((Real.sqrt 17 - 3) / 4) n) := by
  have hβ0 : 0 ≤ (Real.sqrt 17 - 3) / 4 := by
    have : (4 : ℝ) < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
  rw [cf0311DFAO_compute_of_isValidOstrowskiFinWord (isValidOstrowskiFinWord_cf0311Word (2 ^ n)),
    ostrowskiFinWordEval_cf0311Word, baseBDigit_two_eq_natFloor_sub hβ0 n]

/-- Universal base-`2` correctness of `cf0311DFAO` for `(√17 + 3)/2` (Section 4.4.3): running
`cf0311DFAO` on `cf0311Word (2 ^ (n + 1))` outputs the `n`-th base-`2` fractional digit of
`(√17 + 3)/2`. -/
theorem cf0311DFAO_computes_sqrt17AddThreeDivTwo_base2 (n : ℕ) :
    Option.map Fin.val (cf0311DFAO.compute (cf0311Word (2 ^ (n + 1)))) =
      some (baseBDigit 2 ((Real.sqrt 17 + 3) / 2) n) := by
  rw [cf0311DFAO_computes_cf0311_base2 (n + 1), baseBDigit_sqrt17AddThreeDivTwo_eq]

/-- Verification of the `[0, \overline{3, 1, 1}]`-Ostrowski representations of the first six powers
of `2` (`1, 2, 4, 8, 16, 32`). -/
theorem ostrowskiWordEval_cf0311_powers_of_two :
    List.map (ostrowskiWordEval cf0311PartialQuotients)
        [[1], [2], [1, 0, 0], [1, 0, 0, 1], [2, 0, 0, 2], [1, 0, 0, 0, 0, 0]] =
      [1, 2, 4, 8, 16, 32] := by decide

/-- Evaluation of `cf0311DFAO` on the `[0, \overline{3, 1, 1}]`-Ostrowski representations of
`2^0, …, 2^5`, outputting `[0, 1, 0, 0, 0, 1]`. -/
theorem cf0311DFAO_pow_two_digits :
    List.map cf0311DFAO.compute
        [[1], [2], [1, 0, 0], [1, 0, 0, 1], [2, 0, 0, 2], [1, 0, 0, 0, 0, 0]] =
      [some 0, some 1, some 0, some 0, some 0, some 1] := by decide

private def cf0311ReachWord : Fin 16 → List (Fin 4) :=
  ![[], [1], [2], [3], [1, 0], [1, 1], [2, 0], [1, 0, 0], [1, 1, 0], [2, 0, 0], [2, 0, 1],
    [1, 1, 0, 0], [2, 0, 0, 0], [1, 1, 0, 0, 0], [2, 0, 0, 0, 0], [1, 1, 0, 0, 0, 0]]
private def cf0311DistSuffixes : List (List (Fin 4)) :=
  [[], [0], [1], [2], [0, 0], [0, 2], [0, 0, 0]]

/-- `cf0311DFAO` is Myhill–Nerode minimal: all `16` states are reachable, live, and pairwise
distinguishable. -/
theorem cf0311DFAO_isMinimal : cf0311DFAO.IsMinimal :=
  partialDFAO_isMinimal_of_witnesses cf0311DFAO cf0311ReachWord cf0311DistSuffixes
    (by decide) (by decide) (by decide)

/-- Any partial DFAO computing the exact same partial function `List (Fin 4) → Option (Fin 2)` as
`cf0311DFAO` has at least `16` states. -/
theorem cf0311DFAO_card_le {τ : Type*} [Fintype τ] (N : PartialDFAO (Fin 4) τ (Fin 2))
    (heq : ∀ w, N.compute w = cf0311DFAO.compute w) : 16 ≤ Fintype.card τ := by
  simpa using PartialDFAO.card_le_of_isMinimal cf0311DFAO cf0311DFAO_isMinimal N heq

end Papers.arxiv_2405_02727
