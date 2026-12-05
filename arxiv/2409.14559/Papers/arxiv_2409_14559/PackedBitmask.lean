module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14559.PackedPrimitives
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith

/-!
# Periodic Bitmasks and AP Bit-Writing Primitives (`arXiv:2409.14559`)

This module formalizes the claim at `main.tex:113` of `arXiv:2409.14559`:
given a representation `Covers(T)` consisting of `O(log n)` dyadic arithmetic progressions (total
span `≤ 2 * n`), a fixed width-blind standard Word RAM program (`Program .standard r`,
`¬prog.ReadsWidth`) transforms `[n, w] ++ encodeArithProgs aps` into a 1-bit-per-entry packed
Boolean array of length `n` (`packedWords n 1 w` words) in `O(n / max 1 (Nat.log 2 n))` Word RAM
time under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2409_14559.apBitmaskProg`: `O(log count)` binary-doubling routine constructing
  the bitmask `∑_{i < count} 2^(i * step)` whenever `(count - 1) * step < w`.
* `Papers.arxiv_2409_14559.setAPBitsProg`: writes all bits of one arithmetic progression into
  the packed Boolean array at `outPtr` in `O(span / w + log n)` time.

## Main results

* `Papers.arxiv_2409_14559.realizes_apBitmaskProg`: `O(log count)` uniform certificate.
* `Papers.arxiv_2409_14559.setAPBitsProg_spec`, `realizes_setAPBitsProg`: correctness and
  `O(span / w + log n)` uniform certificate for writing one arithmetic progression.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Binary-Doubling Periodic Bitmask (`apBitmaskProg`) -/

/-- Pure reference bitmask `∑_{i < cnt} 2 ^ (i * d)`. -/
@[expose] def apMask (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => apMask d k + 2 ^ (k * d)

theorem apMask_lt {d cnt : ℕ} (hd : 0 < d) (hcnt : 0 < cnt) :
    apMask d cnt < 2 ^ ((cnt - 1) * d + 1) := by
  induction cnt with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [apMask]
    | succ k' =>
      have h1 := ih (by omega)
      have hle : k' * d + 1 ≤ (k' + 1) * d := by rw [Nat.add_one_mul]; omega
      have hpow : 2 ^ (k' * d + 1) ≤ 2 ^ ((k' + 1) * d) := Nat.pow_le_pow_right (by decide) hle
      have hpow2 : 2 ^ ((k' + 1) * d + 1) = 2 ^ ((k' + 1) * d) + 2 ^ ((k' + 1) * d) := by
        rw [Nat.pow_succ, Nat.mul_two]
      unfold apMask; simp only [Nat.add_sub_cancel] at h1 ⊢; omega

theorem apMask_testBit {d cnt r : ℕ} (hd : 0 < d) :
    (apMask d cnt).testBit r = decide (r % d = 0 ∧ r / d < cnt) := by
  have htb1 : ∀ m, (1 : ℕ).testBit m = decide (m = 0) := fun m ↦ by
    cases m with
    | zero => decide
    | succ k =>
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero k))]
  induction cnt with
  | zero => simp [apMask]
  | succ k ih =>
    unfold apMask
    by_cases hk0 : k = 0
    · subst hk0
      simp only [apMask, Nat.zero_add, Nat.zero_mul, Nat.pow_zero, htb1]
      by_cases hr : r = 0
      · subst hr; simp [Nat.zero_mod, Nat.zero_div]
      · have hnot : ¬ (r % d = 0 ∧ r / d < 1) := by
          rintro ⟨hm, hq⟩
          have := Nat.div_add_mod r d; rw [Nat.lt_one_iff.mp hq, Nat.mul_zero, hm] at this; omega
        rw [decide_eq_false hr, decide_eq_false hnot]
    · have hlt : apMask d k < 2 ^ (k * d) := by
        have h1 := apMask_lt hd (show 0 < k by omega)
        have hle : (k - 1) * d + 1 ≤ k * d := by
          have := Nat.le_mul_of_pos_left d (show 0 < k by omega)
          rw [Nat.sub_mul, Nat.one_mul]; omega
        exact h1.trans_le (Nat.pow_le_pow_right (by decide) hle)
      have hadd_bit : (apMask d k + 1 * 2 ^ (k * d)).testBit r =
          if r < k * d then (apMask d k).testBit r else (1 : ℕ).testBit (r - k * d) := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        split_ifs with hr
        · have hpow : 2 ^ (k * d) = 2 ^ r * 2 ^ (k * d - r) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hr.le]
          have h2 : 2 ∣ 2 ^ (k * d - r) := by
            simpa using Nat.pow_dvd_pow 2 (show 1 ≤ k * d - r by omega)
          obtain ⟨m, hm⟩ := h2
          rw [Nat.one_mul, hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos r), hm]
          simp
        · have hge : k * d ≤ r := Nat.le_of_not_lt hr
          have hpow : 2 ^ r = 2 ^ (k * d) * 2 ^ (r - k * d) := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hge]
          rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
            Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [show apMask d k + 2 ^ (k * d) = apMask d k + 1 * 2 ^ (k * d) by ring, hadd_bit, ih]
      split_ifs with hr
      · have hq_lt : r / d < k := (Nat.div_lt_iff_lt_mul hd).mpr hr
        simp [hq_lt, show r / d < k + 1 by omega]
      · rw [htb1]
        by_cases heq : r = k * d
        · subst heq
          simp [Nat.mul_mod_left, Nat.mul_div_cancel _ hd]
        · have hgt : k * d < r := by omega
          have hq_ge : k ≤ r / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
          have hnot : ¬ (r % d = 0 ∧ r / d < k + 1) := by
            rintro ⟨hm, hql⟩
            have hqeq : r / d = k := by omega
            have hdiv := Nat.div_add_mod r d
            rw [hqeq, hm, Nat.add_zero, Nat.mul_comm] at hdiv; omega
          rw [decide_eq_false (show r - k * d ≠ 0 by omega), decide_eq_false hnot]

theorem apMask_add {d a b : ℕ} (hd : 0 < d) :
    apMask d (a + b) = (apMask d a <<< (b * d)) ||| apMask d b := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_or, Nat.testBit_shiftLeft,
    apMask_testBit hd, apMask_testBit hd, apMask_testBit hd]
  by_cases hr : r < b * d
  · have hq : r / d < b := (Nat.div_lt_iff_lt_mul hd).mpr hr
    have hge : ¬ b * d ≤ r := by omega
    simp [hge, hq, show r / d < a + b by omega]
  · have hge : b * d ≤ r := Nat.le_of_not_lt hr
    have hq_ge : b ≤ r / d := (Nat.le_div_iff_mul_le hd).mpr hge
    have hsub_mod : (r - b * d) % d = r % d := by
      have h1 : (r - b * d) + b * d = r := Nat.sub_add_cancel hge
      conv_rhs => rw [← h1, Nat.add_mul_mod_self_right]
    have hsub_div : (r - b * d) / d = r / d - b := by
      have h1 : (r - b * d) + b * d = r := Nat.sub_add_cancel hge
      have h2 := Nat.add_mul_div_right (r - b * d) b hd
      rw [h1] at h2; omega
    simp only [ge_iff_le, hge, decide_true, Bool.true_and, hsub_mod, hsub_div]
    have hnot_b : ¬ r / d < b := by omega
    simp only [hnot_b, and_false, decide_false, Bool.or_false]
    by_cases hmod : r % d = 0
    · simp only [hmod, true_and]; congr 1; exact propext (Nat.sub_lt_iff_lt_add hq_ge).symm
    · simp [hmod]

/-- Binary-doubling step for `apBitmaskProg`: maintains `(acc, cur, rem, curSpan)`. -/
@[expose] def apBitmaskStep (p : Unit × ((ℕ × ℕ) × (ℕ × ℕ))) : Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) :=
  let (_, ((acc, cur), (rem, curSpan))) := p
  let acc' := if rem % 2 = 1 then (acc <<< curSpan) ||| cur else acc
  let rem' := rem / 2
  let cur' := if 0 < rem' then cur ||| (cur <<< curSpan) else cur
  let span' := if 0 < rem' then 2 * curSpan else curSpan
  pure ((acc', cur'), (rem', span'))

/-- `O(log cnt)` Word RAM program computing `apMask d cnt` (`∑_{i < cnt} 2 ^ (i * d)`). -/
@[expose] def apBitmaskProg (d : ℕ × ℕ) : Memory.Prog ℕ :=
  let (stp, cnt) := d
  do
    let res ← boundedWhile (fun (_ : Unit) (st : (ℕ × ℕ) × (ℕ × ℕ)) ↦ 0 < st.2.1)
      apBitmaskStep () cnt ((0, 1), (cnt, stp))
    pure res.1.1

private theorem apBitmaskLoop_spec (s : Memory.State) (d : ℕ) (hd : 0 < d) :
    ∀ steps done cnt k,
      cnt ≤ steps →
      let st0 := ((apMask d done, apMask d (2 ^ k)), (cnt, 2 ^ k * d))
      let p := boundedWhile (fun (_ : Unit) (st : (ℕ × ℕ) × (ℕ × ℕ)) ↦ 0 < st.2.1)
        apBitmaskStep () steps st0
      ((Memory.spec 0).clientResult s p).1.1 = apMask d (done + cnt * 2 ^ k) ∧
      (Memory.spec 0).clientState s p = s ∧
      memoryCost p s = 0 ∧
      whileWork (fun (_ : Unit) (st : (ℕ × ℕ) × (ℕ × ℕ)) ↦ 0 < st.2.1)
        apBitmaskStep (fun _ _ ↦ 0) () steps st0 s =
          if cnt = 0 then 0 else Nat.log 2 cnt + 1 := by
  have hcp : ∀ {α : Type} (y : α), (Memory.spec 0).clientState s (pure y) = s := fun _ ↦ rfl
  have hcr : ∀ {α : Type} (y : α), (Memory.spec 0).clientResult s (pure y) = y := fun _ ↦ rfl
  intro steps
  induction steps with
  | zero =>
    intro done cnt k hcnt
    have hc0 : cnt = 0 := by omega
    subst hc0
    simp only [boundedWhile, whileWork, memoryCost_pure, hcp, hcr, Nat.zero_mul, Nat.add_zero,
      ↓reduceIte, and_self]
  | succ steps ih =>
    intro done cnt k hcnt
    by_cases hc0 : cnt = 0
    · subst hc0
      simp only [boundedWhile, whileWork, memoryCost_pure, hcp, hcr, lt_self_iff_false,
        Nat.zero_mul, Nat.add_zero, ↓reduceIte, and_self]
    · have hcpos : 0 < cnt := by omega
      have hdiv_lt : cnt / 2 < cnt := Nat.div_lt_self hcpos (by decide)
      set done' := if cnt % 2 = 1 then done + 2 ^ k else done
      have hacc' : (if cnt % 2 = 1 then (apMask d done <<< (2 ^ k * d)) ||| apMask d (2 ^ k)
          else apMask d done) = apMask d done' := by
        dsimp only [done']; split_ifs
        · exact (apMask_add hd).symm
        · rfl
      have hcur' : (apMask d (2 ^ k) ||| (apMask d (2 ^ k) <<< (2 ^ k * d))) =
          apMask d (2 ^ (k + 1)) := by
        rw [Nat.or_comm, show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [Nat.pow_succ, Nat.mul_two]]
        exact (apMask_add hd).symm
      have hspan' : 2 * (2 ^ k * d) = 2 ^ (k + 1) * d := by
        rw [Nat.pow_succ]; ring
      have hdone_eq : done' + (cnt / 2) * 2 ^ (k + 1) = done + cnt * 2 ^ k := by
        dsimp only [done']
        have hdm := Nat.div_add_mod cnt 2
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        split_ifs with hodd
        · rw [hodd] at hdm; conv_rhs => rw [← hdm]
          ring
        · have hm0 : cnt % 2 = 0 := by omega
          rw [hm0, Nat.add_zero] at hdm; conv_rhs => rw [← hdm]
          ring
      by_cases hdiv0 : cnt / 2 = 0
      · have hcnt1 : cnt = 1 := by omega
        have hodd : cnt % 2 = 1 := by omega
        simp only [boundedWhile, hcpos, ↓reduceIte, apBitmaskStep,
          StateTransitionSpec.clientResult_bind,
          hcp, hcr, hdiv0, lt_self_iff_false, whileWork]
        have hsub := ih done' 0 k (Nat.zero_le _)
        have hstep_st : ((if cnt % 2 = 1 then (apMask d done <<< (2 ^ k * d)) ||| apMask d (2 ^ k)
              else apMask d done, apMask d (2 ^ k)), (0, 2 ^ k * d)) =
            ((apMask d done', apMask d (2 ^ k)), (0, 2 ^ k * d)) := by rw [hacc']
        rw [hstep_st]
        refine ⟨by rw [hsub.1]; simp [done', hcnt1], hsub.2.1, ?_, ?_⟩
        · rw [memoryCost_bind', memoryCost_pure, Nat.zero_add]
          exact hsub.2.2.1
        · rw [hsub.2.2.2]; simp [hcnt1]
      · have hdivpos : 0 < cnt / 2 := by omega
        have hsub := ih done' (cnt / 2) (k + 1) (by omega)
        simp only [boundedWhile, hcpos, ↓reduceIte, apBitmaskStep,
          StateTransitionSpec.clientResult_bind,
          hcp, hcr, hdivpos, whileWork]
        have hstep_st : ((if cnt % 2 = 1 then (apMask d done <<< (2 ^ k * d)) ||| apMask d (2 ^ k)
              else apMask d done,
              apMask d (2 ^ k) ||| (apMask d (2 ^ k) <<< (2 ^ k * d))),
              (cnt / 2, 2 * (2 ^ k * d))) =
            ((apMask d done', apMask d (2 ^ (k + 1))), (cnt / 2, 2 ^ (k + 1) * d)) := by
          rw [hacc', hcur', hspan']
        rw [hstep_st]
        refine ⟨by rw [hsub.1, hdone_eq], hsub.2.1, ?_, ?_⟩
        · rw [memoryCost_bind', memoryCost_pure, Nat.zero_add]
          exact hsub.2.2.1
        · rw [hsub.2.2.2]
          simp only [hc0, hdiv0, ↓reduceIte, Nat.zero_add]
          rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (show 2 ≤ cnt by omega)]

theorem clientResult_apBitmaskProg {step cnt : ℕ} (s : Memory.State) (hd : 0 < step) :
    (Memory.spec 0).clientResult s (apBitmaskProg (step, cnt)) = apMask step cnt := by
  unfold apBitmaskProg; dsimp only
  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  have h := (apBitmaskLoop_spec s step hd cnt 0 cnt 0 le_rfl).1
  simpa [apMask] using h

theorem clientState_apBitmaskProg {step cnt : ℕ} (s : Memory.State) (hd : 0 < step) :
    (Memory.spec 0).clientState s (apBitmaskProg (step, cnt)) = s := by
  unfold apBitmaskProg; dsimp only
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  simpa [apMask] using (apBitmaskLoop_spec s step hd cnt 0 cnt 0 le_rfl).2.1

theorem memoryCost_apBitmaskProg {step cnt : ℕ} (s : Memory.State) (hd : 0 < step) :
    memoryCost (apBitmaskProg (step, cnt)) s = 0 := by
  unfold apBitmaskProg; dsimp only
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  simpa [apMask] using (apBitmaskLoop_spec s step hd cnt 0 cnt 0 le_rfl).2.2.1

theorem validHistory_apBitmaskProg (w : ℕ) (d : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (apBitmaskProg d)) := by
  rcases d with ⟨step, cnt⟩
  unfold apBitmaskProg; dsimp only
  refine validHistory_bind_step
    (validHistory_boundedWhile_inv (fun _ ↦ True) _ _ _ (fun _ _ _ _ ↦ validHistory_pure w _ _)
      cnt ((0, 1), (cnt, step)) trivial)
    (validHistory_pure w _ _)

/-- Uniform `Realizes .exact` certificate for `apBitmaskProg` (`work = Nat.log 2 cnt + 1`). -/
theorem realizes_apBitmaskProg :
    Realizes .exact apBitmaskProg
      (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦
        let (stp, cnt) := d
        2 ≤ w ∧ 0 < stp ∧ 1 ≤ cnt ∧ (cnt - 1) * stp < w)
      (fun d _ ↦ Nat.log 2 d.2 + 1) := by
  unfold apBitmaskProg apBitmaskStep
  realize
  · exact Nat.one_lt_two_pow (by have := h.1; omega)
  · rcases d with ⟨step, cnt⟩
    rcases h with ⟨hw2, hstep, hcnt1, hspan⟩
    have h4 : 4 ≤ 2 ^ w :=
      le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
    apply whileSafe_of_measure (δ := Unit) (σ := (ℕ × ℕ) × (ℕ × ℕ))
      (guard := fun _ st ↦ 0 < st.2.1)
      (body := fun (_, ((acc, cur), (rem, curSpan))) ↦
        pure (((if rem % 2 = 1 then (acc <<< curSpan) ||| cur else acc,
          if 0 < rem / 2 then cur ||| (cur <<< curSpan) else cur),
          (rem / 2, if 0 < rem / 2 then 2 * curSpan else curSpan))))
      (I := fun (st : (ℕ × ℕ) × (ℕ × ℕ)) _ ↦
        ∃ done k, st = ((apMask step done, apMask step (2 ^ k)), (st.2.1, 2 ^ k * step)) ∧
          done + st.2.1 * 2 ^ k = cnt ∧
          (0 < st.2.1 → 2 ^ k * step < w ∨ st.2.1 = 1))
      (rank := fun (st : (ℕ × ℕ) × (ℕ × ℕ)) _ ↦ st.2.1)
    · intro st _ _ hr; omega
    · intro st s' hI hgd _
      obtain ⟨done, k, hst_eq, hsum, hsp_ok⟩ := hI
      have hrem_pos : 0 < st.2.1 := hgd
      have hdiv_lt : st.2.1 / 2 < st.2.1 := Nat.div_lt_self hrem_pos (by decide)
      have hfit_acc_shift : st.2.1 % 2 = 1 → Fits w (apMask step done <<< (2 ^ k * step)) := by
        intro hodd
        by_cases hd0 : done = 0
        · subst hd0; simp [apMask]
        · have hlt_m : apMask step done < 2 ^ ((done - 1) * step + 1) :=
            apMask_lt hstep (by omega)
          have hexp : (done - 1) * step + 1 + 2 ^ k * step ≤ w := by
            have h1 : done + 2 ^ k ≤ cnt := by
              have : 1 * 2 ^ k ≤ st.2.1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
              omega
            have : (done - 1 + 2 ^ k) * step ≤ (cnt - 1) * step :=
              Nat.mul_le_mul_right step (by omega)
            rw [Nat.add_mul] at this; omega
          unfold Fits; rw [Nat.shiftLeft_eq]
          calc apMask step done * 2 ^ (2 ^ k * step)
              < 2 ^ ((done - 1) * step + 1) * 2 ^ (2 ^ k * step) :=
                Nat.mul_lt_mul_of_pos_right hlt_m (Nat.two_pow_pos _)
            _ = 2 ^ ((done - 1) * step + 1 + 2 ^ k * step) := (Nat.pow_add 2 _ _).symm
            _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hexp
      have hfit_cur : Fits w (apMask step (2 ^ k)) := by
        have hlt_m := apMask_lt hstep (Nat.two_pow_pos k)
        have h1 : 2 ^ k ≤ cnt := by
          have : 1 * 2 ^ k ≤ st.2.1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
          omega
        have hexp : (2 ^ k - 1) * step + 1 ≤ w := by
          have := Nat.mul_le_mul_right step (show 2 ^ k - 1 ≤ cnt - 1 by omega); omega
        exact hlt_m.trans_le (Nat.pow_le_pow_right (by decide) hexp)
      have hfit_cur_shift : 0 < st.2.1 / 2 → Fits w (apMask step (2 ^ k) <<< (2 ^ k * step)) := by
        intro hdivp
        have h2k_le : 2 * 2 ^ k ≤ cnt := by
          have : 2 * 2 ^ k ≤ st.2.1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
          omega
        have hexp1 : (2 ^ k - 1) * step + 1 + 2 ^ k * step ≤ w := by
          have h1 : (2 ^ k - 1 + 2 ^ k) * step ≤ (cnt - 1) * step :=
            Nat.mul_le_mul_right step (by have := Nat.two_pow_pos k; omega)
          rw [Nat.add_mul] at h1; omega
        unfold Fits; rw [Nat.shiftLeft_eq]
        have hlt_m := apMask_lt hstep (Nat.two_pow_pos k)
        calc apMask step (2 ^ k) * 2 ^ (2 ^ k * step)
            < 2 ^ ((2 ^ k - 1) * step + 1) * 2 ^ (2 ^ k * step) :=
              Nat.mul_lt_mul_of_pos_right hlt_m (Nat.two_pow_pos _)
          _ = 2 ^ ((2 ^ k - 1) * step + 1 + 2 ^ k * step) := (Nat.pow_add 2 _ _).symm
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hexp1
      have hfit_2sp : 0 < st.2.1 / 2 → Fits w (2 * (2 ^ k * step)) := by
        intro hdivp
        have h2k_le : 2 * 2 ^ k ≤ cnt := by
          have : 2 * 2 ^ k ≤ st.2.1 * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
          omega
        have h1 : 2 ^ k * step ≤ (cnt - 1) * step :=
          Nat.mul_le_mul_right step (by have := Nat.two_pow_pos k; omega)
        have h2w : 2 * w ≤ 2 ^ w := by
          have hlin : ∀ m, 2 ≤ m → 2 * m ≤ 2 ^ m := by
            intro m hm; induction m with
            | zero => omega
            | succ m ihm =>
              by_cases h2' : m < 2
              · have : m = 1 := by omega
                subst this; decide
              · have := ihm (by omega); rw [Nat.pow_succ]; omega
          exact hlin w hw2
        unfold Fits; omega
      have hfit2 : Fits w 2 := by unfold Fits; omega
      have hfit1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [hst_eq]; dsimp only
        refine ⟨⟨by omega, hfit2⟩, hfit1, ?_⟩
        by_cases hodd : st.2.1 % 2 = 1 <;> by_cases hdivp : 0 < st.2.1 / 2
        · simp only [hodd, hdivp, ↓reduceIte]
          exact ⟨⟨by omega, hfit2⟩, ⟨by omega, hfit2⟩, by omega,
            Nat.or_lt_two_pow (hfit_acc_shift hodd) hfit_cur,
            Nat.or_lt_two_pow hfit_cur (hfit_cur_shift hdivp),
            hfit2, hfit_2sp hdivp, hfit2⟩
        · simp only [hodd, hdivp, ↓reduceIte]
          exact ⟨⟨by omega, hfit2⟩, ⟨by omega, hfit2⟩, by omega,
            Nat.or_lt_two_pow (hfit_acc_shift hodd) hfit_cur, hfit2⟩
        · simp only [hodd, hdivp, ↓reduceIte]
          exact ⟨⟨by omega, hfit2⟩, ⟨by omega, hfit2⟩, by omega,
            Nat.or_lt_two_pow hfit_cur (hfit_cur_shift hdivp),
            hfit2, hfit_2sp hdivp, hfit2⟩
        · simp only [hodd, hdivp, ↓reduceIte]
          exact ⟨⟨by omega, hfit2⟩, ⟨by omega, hfit2⟩, by omega, hfit2⟩
      · set done' := if st.2.1 % 2 = 1 then done + 2 ^ k else done
        have hacc' :
            (if st.2.1 % 2 = 1 then (apMask step done <<< (2 ^ k * step)) ||| apMask step (2 ^ k)
              else apMask step done) = apMask step done' := by
          dsimp only [done']; split_ifs
          · exact (apMask_add hstep).symm
          · rfl
        have hcur' : (apMask step (2 ^ k) ||| (apMask step (2 ^ k) <<< (2 ^ k * step))) =
            apMask step (2 ^ (k + 1)) := by
          rw [Nat.or_comm, show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [Nat.pow_succ, Nat.mul_two]]
          exact (apMask_add hstep).symm
        have hspan' : 2 * (2 ^ k * step) = 2 ^ (k + 1) * step := by rw [Nat.pow_succ]; ring
        have hdone_eq : done' + (st.2.1 / 2) * 2 ^ (k + 1) = cnt := by
          rw [← hsum]; dsimp only [done']
          have hdm := Nat.div_add_mod st.2.1 2
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hpow]
          split_ifs with hodd
          · rw [hodd] at hdm; conv_rhs => rw [← hdm]
            ring
          · have hm0 : st.2.1 % 2 = 0 := by omega
            rw [hm0, Nat.add_zero] at hdm; conv_rhs => rw [← hdm]
            ring
        rw [hst_eq]
        simp only [StateTransitionSpec.clientResult_pure]
        by_cases hdivp : 0 < st.2.1 / 2
        · refine ⟨done', k + 1, ?_, hdone_eq, fun _ ↦ ?_⟩
          · simp only [hdivp, ↓reduceIte, hacc', hcur', hspan']
          · by_cases h1 : st.2.1 / 2 = 1
            · exact Or.inr h1
            · left
              have hge2 : 2 ≤ st.2.1 / 2 := by omega
              have h2k1 : 2 ^ (k + 1) ≤ cnt - 1 := by
                have : 2 * 2 ^ (k + 1) ≤ cnt := by
                  have := Nat.mul_le_mul_right (2 ^ (k + 1)) hge2; omega
                have := Nat.two_pow_pos (k + 1); omega
              have : 2 ^ (k + 1) * step ≤ (cnt - 1) * step := Nat.mul_le_mul_right _ h2k1
              omega
        · have hdiv0 : st.2.1 / 2 = 0 := by omega
          refine ⟨done', k, ?_, by
            rw [hdiv0, Nat.zero_mul, Nat.add_zero] at hdone_eq ⊢; exact hdone_eq,
            fun h ↦ by omega⟩
          simp only [hdivp, ↓reduceIte, hacc']
      · simp only [StateTransitionSpec.clientResult_pure]; exact hdiv_lt
    · refine ⟨0, 0, by simp [apMask], by simp, fun _ ↦ ?_⟩
      by_cases hc1 : cnt = 1
      · exact Or.inr hc1
      · left; have : 1 * step ≤ (cnt - 1) * step := Nat.mul_le_mul_right _ (by omega); omega
    · exact le_rfl
  · rcases d with ⟨step, cnt⟩
    rcases h with ⟨_, hstep, hcnt1, _⟩
    dsimp only
    have hstep_eq : (fun p : Unit × ((ℕ × ℕ) × (ℕ × ℕ)) ↦
          pure ((if p.2.2.1 % 2 = 1 then p.2.1.1 <<< p.2.2.2 ||| p.2.1.2 else p.2.1.1,
            if 0 < p.2.2.1 / 2 then p.2.1.2 ||| p.2.1.2 <<< p.2.2.2 else p.2.1.2),
            (p.2.2.1 / 2, if 0 < p.2.2.1 / 2 then 2 * p.2.2.2 else p.2.2.2))) =
        apBitmaskStep := by
      funext ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl
    rw [hstep_eq]
    have hw := (apBitmaskLoop_spec s step hstep cnt 0 cnt 0 le_rfl).2.2.2
    simp only [apMask, Nat.zero_mul, Nat.pow_zero, Nat.zero_add, Nat.one_mul,
      show cnt ≠ 0 by omega, ↓reduceIte] at hw
    rw [hw]

/-! ## Writing One AP into the Packed Boolean Array (`setAPBitsProg`) -/

/-- Step for sparse APs (`w ≤ stp`): sets one bit at `a + i * stp`. -/
@[expose] def setSparseBitStep (p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ :=
  let (((outPtr, w), (a, stp)), i) := p
  do
    let pos := a + i * stp
    let q := pos / w
    let r := pos % w
    let old ← Memory.read (outPtr + q)
    Memory.write (outPtr + q) (old ||| (1 <<< r))
    pure (i + 1)

/-- Writes masked periodic bitmask `P` into word `outPtr + q` for `[firstPos, wordHi]`. -/
@[expose] def setDenseWordWriteProg
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) : Memory.Prog ℕ :=
  let (((outPtr, q), (w, qw)), ((firstPos, wordHi), P)) := d
  if firstPos ≤ wordHi then
    let off := firstPos - qw
    let keep := wordHi + 1 - firstPos
    let shifted :=
      if keep = w then P
      else (P &&& ((1 <<< keep) - 1)) <<< off
    do
      let old ← Memory.read (outPtr + q)
      Memory.write (outPtr + q) (old ||| shifted)
      pure (q + 1)
  else
    pure (q + 1)

/-- Step for dense APs (`1 ≤ stp < w`, `w ≤ last`): ORs the shifted repeating bitmask `P` into
word `q = qStart .. qEnd`. -/
@[expose] def setDenseWordStep
    (p : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) : Memory.Prog ℕ :=
  let ((((outPtr, w), (a, stp)), ((last, qEnd), (P, _))), q) := p
  let qw := q * w
  let iQ := if a < qw then (qw - a + stp - 1) / stp else 0
  let firstPos := a + iQ * stp
  let wordHi := if q = qEnd then last else qw + w - 1
  setDenseWordWriteProg (((outPtr, q), (w, qw)), ((firstPos, wordHi), P))

/-- Sparse-AP loop program: sets `count` bits at `a + i * stp`. -/
@[expose] def setSparseLoopProg (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog Unit :=
  let (((outPtr, w), (a, stp)), count) := d
  do
    let _ ← iterate setSparseBitStep ((outPtr, w), (a, stp)) count 0
    pure ()

/-- Dense-AP loop program: ORs repeating mask `P` across words `qStart .. qEnd`. -/
@[expose] def setDenseLoopProg
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) : Memory.Prog Unit :=
  let ((((outPtr, w), (a, stp)), ((last, qEnd), (P, z))), (numW, qStart)) := d
  do
    let _ ← iterate setDenseWordStep
      (((outPtr, w), (a, stp)), ((last, qEnd), (P, z))) numW qStart
    pure ()

/-- Sets all bits `{start - 1 + i * stp | i < count}` in the 1-bit packed array at `outPtr`. -/
@[expose] def setAPBitsProg (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog Unit :=
  let (((outPtr, w), (start, stp)), count) := d
  if count = 0 then
    pure ()
  else
    let a := start - 1
    if count = 1 then do
      let q := a / w
      let r := a % w
      let old ← Memory.read (outPtr + q)
      Memory.write (outPtr + q) (old ||| (1 <<< r))
    else if stp = 0 then do
      let q := a / w
      let r := a % w
      let old ← Memory.read (outPtr + q)
      Memory.write (outPtr + q) (old ||| (1 <<< r))
    else if w ≤ stp then
      setSparseLoopProg (((outPtr, w), (a, stp)), count)
    else
      let last := a + (count - 1) * stp
      if last < w then do
        let P ← apBitmaskProg (stp, count)
        let old ← Memory.read outPtr
        Memory.write outPtr (old ||| (P <<< a))
      else do
        let cntW := (w - 1) / stp + 1
        let P ← apBitmaskProg (stp, cntW)
        let qStart := a / w
        let qEnd := last / w
        setDenseLoopProg
          ((((outPtr, w), (a, stp)), ((last, qEnd), (P, 0))), (qEnd - qStart + 1, qStart))


/-! ## Correctness and Complexity of `setAPBitsProg` -/

/-- Exact 1-bit specialization of `BitPackedArray.readPacked`. -/
theorem readPacked_one_eq {base w pos : ℕ} (hw : 0 < w) (mem : ℕ → ℕ) :
    readPacked base 1 w mem pos = if (mem (base + pos / w)).testBit (pos % w) then 1 else 0 := by
  have hwo : wordOffset 1 w pos = pos / w := by
    rw [wordOffset_eq_mul_div hw, Nat.mul_one]
  have hbo : bitOffset 1 w pos = pos % w := by
    rw [bitOffset_eq_mul_mod, Nat.mul_one]
  have hblt : pos % w < w := Nat.mod_lt pos hw
  have hk0 : min 1 (w - pos % w) = 1 := by omega
  unfold readPacked readBitSlice
  rw [hwo, hbo, hk0]
  simp only [Nat.sub_self, Nat.pow_zero, Nat.and_zero, Nat.zero_shiftLeft, Nat.xor_zero,
    Nat.pow_one, show 2 - 1 = 1 by decide]
  rw [Nat.and_one_is_mod, Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (mem (base + pos / w) >>> (pos % w)) % 2 with
  | zero => simp
  | succ k =>
    have hlt : (mem (base + pos / w) >>> (pos % w)) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk0' : k = 0 := by omega
    subst hk0'; simp

private theorem mem_ap_toFinset_iff_zero {start count pos : ℕ} (h1 : 1 ≤ start) (hc : 0 < count) :
    pos + 1 ∈ (ArithProg.mk start 0 count).toFinset ↔ pos = start - 1 := by
  rw [ArithProg.mem_toFinset]
  constructor
  · rintro ⟨_, _, h⟩; dsimp only at h; omega
  · intro h; exact ⟨0, hc, by dsimp only; omega⟩

private theorem setSparseBit_spec {w n outPtr a step count : ℕ} {s : Memory.State}
    (hw : 0 < w) (_hstep : w ≤ step) (hc : 2 ≤ count)
    (hlast : a + (count - 1) * step < n)
    (hfront : outPtr + packedWords n 1 w ≤ s.frontier) (hwf : Memory.WellFormed w s) :
    let p := iterate setSparseBitStep ((outPtr, w), (a, step)) count 0
    let sEnd := (Memory.spec 0).clientState s p
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
    memoryCost p s ≤ 2 * count ∧
    sEnd.frontier = s.frontier ∧
    (∀ addr, addr < outPtr ∨ outPtr + packedWords n 1 w ≤ addr → sEnd.mem addr = s.mem addr) ∧
    ∀ pos < n, (sEnd.mem (outPtr + pos / w)).testBit (pos % w) =
      ((s.mem (outPtr + pos / w)).testBit (pos % w) ||
        decide (∃ i < count, pos = a + i * step)) := by
  have hg : ∀ rem i (sc : Memory.State), i + rem = count → sc.frontier = s.frontier →
      Memory.WellFormed w sc →
      (∀ addr, addr < outPtr ∨ outPtr + packedWords n 1 w ≤ addr → sc.mem addr = s.mem addr) →
      (∀ pos < n, (sc.mem (outPtr + pos / w)).testBit (pos % w) =
        ((s.mem (outPtr + pos / w)).testBit (pos % w) ||
          decide (∃ j < i, pos = a + j * step))) →
      let p := iterate setSparseBitStep ((outPtr, w), (a, step)) rem i
      let sEnd := (Memory.spec 0).clientState sc p
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc p) ∧
      memoryCost p sc ≤ 2 * rem ∧
      sEnd.frontier = s.frontier ∧
      (∀ addr, addr < outPtr ∨ outPtr + packedWords n 1 w ≤ addr → sEnd.mem addr = s.mem addr) ∧
      ∀ pos < n, (sEnd.mem (outPtr + pos / w)).testBit (pos % w) =
        ((s.mem (outPtr + pos / w)).testBit (pos % w) ||
          decide (∃ j < count, pos = a + j * step)) := by
    intro rem; induction rem with
    | zero =>
      intro i sc hi hfr _ hpre hbits
      have hic : i = count := by omega
      subst hic
      exact ⟨validHistory_pure w sc _, by simp [iterate, memoryCost_pure], hfr, hpre, hbits⟩
    | succ rem ih =>
      intro i sc hirem hfr hwf' hpre hbits
      set pos0 := a + i * step
      have hpos0_lt : pos0 < n := by
        have : i * step ≤ (count - 1) * step := Nat.mul_le_mul_right step (by omega)
        omega
      have hq_lt : pos0 / w < packedWords n 1 w := by
        have := wordOffset_lt_packedWords (N := n) (k := 1) (w := w) hw hpos0_lt
        rwa [wordOffset_eq_mul_div hw, Nat.mul_one] at this
      have hr_lt : pos0 % w < w := Nat.mod_lt _ hw
      have h1sh_lt : 1 <<< (pos0 % w) < 2 ^ w := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hr_lt
      have hor_lt : Fits w (sc.mem (outPtr + pos0 / w) ||| (1 <<< (pos0 % w))) :=
        Nat.or_lt_two_pow (hwf'.2 _) h1sh_lt
      have hq_lt' : (a + i * step) / w < packedWords n 1 w := hq_lt
      have hhv : (Memory.spec w).ValidHistory sc
          ((Memory.spec w).clientHistory sc (setSparseBitStep (((outPtr, w), (a, step)), i))) := by
        unfold setSparseBitStep; dsimp only
        exact validHistory_read_bind (by omega)
          (validHistory_write_bind (by omega) hor_lt (validHistory_pure w _ _))
      have hst : (Memory.spec 0).clientState sc (setSparseBitStep (((outPtr, w), (a, step)), i)) =
          ⟨Function.update sc.mem (outPtr + pos0 / w)
            (sc.mem (outPtr + pos0 / w) ||| (1 <<< (pos0 % w))), sc.frontier⟩ := by
        unfold setSparseBitStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
      have hres : (Memory.spec 0).clientResult sc
          (setSparseBitStep (((outPtr, w), (a, step)), i)) = i + 1 := by
        unfold setSparseBitStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      have hcost : memoryCost (setSparseBitStep (((outPtr, w), (a, step)), i)) sc = 2 := by
        unfold setSparseBitStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      set sNext : Memory.State :=
        ⟨Function.update sc.mem (outPtr + pos0 / w)
          (sc.mem (outPtr + pos0 / w) ||| (1 <<< (pos0 % w))), sc.frontier⟩
      have hwf_next : Memory.WellFormed w sNext := by
        refine ⟨hwf'.1, fun addr ↦ ?_⟩
        dsimp only [sNext]
        by_cases ha : addr = outPtr + pos0 / w
        · subst ha; rw [Function.update_self]; exact hor_lt
        · rw [Function.update_of_ne ha]; exact hwf'.2 addr
      have ih' := ih (i + 1) sNext (by omega) hfr hwf_next
        (fun addr haddr ↦ by
          dsimp only [sNext]
          have hne : addr ≠ outPtr + pos0 / w := by
            rcases haddr with h1 | h2
            · exact ne_of_lt (h1.trans_le (Nat.le_add_right _ _))
            · exact ne_of_gt ((Nat.add_lt_add_left hq_lt outPtr).trans_le h2)
          rw [Function.update_of_ne hne]; exact hpre addr haddr)
        (fun pos hpos ↦ by
          dsimp only [sNext]
          have hbit_eq : (Function.update sc.mem (outPtr + pos0 / w)
              (sc.mem (outPtr + pos0 / w) ||| (1 <<< (pos0 % w))) (outPtr + pos / w)).testBit
              (pos % w) =
              ((sc.mem (outPtr + pos / w)).testBit (pos % w) || decide (pos = pos0)) := by
            by_cases hqeq : pos / w = pos0 / w
            · rw [hqeq, Function.update_self, Nat.testBit_or, Nat.testBit_shiftLeft]
              by_cases hreq : pos % w = pos0 % w
              · have hpeq : pos = pos0 := by
                  have h1 := Nat.div_add_mod pos w; have h2 := Nat.div_add_mod pos0 w
                  rw [hqeq, hreq] at h1; omega
                simp [hpeq]
              · have hpne : pos ≠ pos0 := fun h ↦ hreq (by rw [h])
                by_cases hge : pos0 % w ≤ pos % w
                · have htb1 : (1 : ℕ).testBit (pos % w - pos0 % w) = false := by
                    rw [Bool.eq_false_iff]; intro h
                    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega
                  simp [hge, htb1, hpne]
                · simp [hge, hpne]
            · have hpne : pos ≠ pos0 := fun h ↦ hqeq (by rw [h])
              rw [Function.update_of_ne (by omega)]; simp [hpne]
          rw [hbit_eq, hbits pos hpos, Bool.or_assoc]
          exact congrArg (Bool.or _) (Bool.eq_iff_iff.mpr (by
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            constructor
            · rintro (⟨j, hj, rfl⟩ | rfl)
              · exact ⟨j, by omega, rfl⟩
              · exact ⟨i, by omega, rfl⟩
            · rintro ⟨j, hj, rfl⟩
              by_cases hji : j = i
              · exact Or.inr (by subst hji; rfl)
              · exact Or.inl ⟨j, by omega, rfl⟩)))
      rw [show iterate setSparseBitStep ((outPtr, w), (a, step)) (rem + 1) i =
            setSparseBitStep (((outPtr, w), (a, step)), i) >>=
              iterate setSparseBitStep ((outPtr, w), (a, step)) rem from rfl]
      exact ⟨validHistory_bind_step hhv (by rw [hst, hres]; exact ih'.1),
        by rw [memoryCost_bind', hcost, hst, hres]; have := ih'.2.1; omega,
        by rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.1,
        fun addr haddr ↦ by
          rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.2.1 addr haddr,
        fun pos hpos ↦ by
          rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.2.2 pos hpos⟩
  exact hg count 0 s (Nat.zero_add _) rfl hwf (fun _ _ ↦ rfl) (fun pos _ ↦ by simp)

private theorem setDenseWord_spec {w n outPtr a step count : ℕ} {s : Memory.State}
    (hw2 : 2 ≤ w) (hstep1 : 1 ≤ step) (hstepW : step < w) (hc : 2 ≤ count)
    (hlast : a + (count - 1) * step < n)
    (hfront : outPtr + packedWords n 1 w ≤ s.frontier) (hwf : Memory.WellFormed w s) :
    let last := a + (count - 1) * step
    let cntW := (w - 1) / step + 1
    let P := apMask step cntW
    let qStart := a / w
    let qEnd := last / w
    let p := iterate setDenseWordStep
      (((outPtr, w), (a, step)), ((last, qEnd), (P, 0))) (qEnd - qStart + 1) qStart
    let sEnd := (Memory.spec 0).clientState s p
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
    memoryCost p s ≤ 2 * (qEnd - qStart + 1) ∧
    sEnd.frontier = s.frontier ∧
    (∀ addr, addr < outPtr ∨ outPtr + packedWords n 1 w ≤ addr → sEnd.mem addr = s.mem addr) ∧
    ∀ pos < n, (sEnd.mem (outPtr + pos / w)).testBit (pos % w) =
      ((s.mem (outPtr + pos / w)).testBit (pos % w) ||
        decide (∃ i < count, pos = a + i * step)) := by
  set last := a + (count - 1) * step
  set cntW := (w - 1) / step + 1
  set P := apMask step cntW
  set qStart := a / w
  set qEnd := last / w
  have hw : 0 < w := by omega
  have hP_lt : P < 2 ^ w := by
    have hlt := apMask_lt hstep1 (Nat.succ_pos ((w - 1) / step))
    have hle : (cntW - 1) * step + 1 ≤ w := by
      have h1 : (w - 1) / step * step ≤ w - 1 := Nat.div_mul_le_self (w - 1) step
      have h2 : cntW - 1 = (w - 1) / step := Nat.add_sub_cancel _ 1
      rw [h2]; omega
    exact hlt.trans_le (Nat.pow_le_pow_right (by decide) hle)
  have hqSE : qStart ≤ qEnd := Nat.div_le_div_right (by omega)
  have hqEnd_lt : qEnd < packedWords n 1 w := by
    have := wordOffset_lt_packedWords (N := n) (k := 1) (w := w) hw hlast
    rwa [wordOffset_eq_mul_div hw, Nat.mul_one] at this
  have hword_bit : ∀ q (hq1 : qStart ≤ q) (hq2 : q ≤ qEnd) (r : ℕ) (hr : r < w),
      let qw := q * w
      let iQ := if a < qw then (qw - a + step - 1) / step else 0
      let firstPos := a + iQ * step
      let wordHi := if q = qEnd then last else qw + w - 1
      let maskW := if firstPos ≤ wordHi then
          let off := firstPos - qw
          let keep := wordHi + 1 - firstPos
          if keep = w then P else (P &&& ((1 <<< keep) - 1)) <<< off
        else 0
      maskW < 2 ^ w ∧
      maskW.testBit r = decide (∃ i < count, qw + r = a + i * step) := by
    intro q hq1 hq2 r hr
    set qw := q * w
    set iQ := if a < qw then (qw - a + step - 1) / step else 0
    set firstPos := a + iQ * step
    set wordHi := if q = qEnd then last else qw + w - 1
    have hhi_le : wordHi ≤ qw + w - 1 := by
      dsimp only [wordHi]; split_ifs with hqe
      · subst hqe; have := Nat.div_add_mod last w; have := Nat.mod_lt last hw
        have : qEnd * w = w * (last / w) := Nat.mul_comm _ _; omega
      · exact le_rfl
    have hhi_le_last : wordHi ≤ last := by
      dsimp only [wordHi]; split_ifs with hqe
      · exact le_rfl
      · have hlt_q : q + 1 ≤ qEnd := by omega
        have h1 : (q + 1) * w ≤ qEnd * w := Nat.mul_le_mul_right w hlt_q
        have h2 : qEnd * w ≤ last := by
          rw [Nat.mul_comm]; exact Nat.mul_div_le last w
        rw [Nat.add_one_mul] at h1; omega
    have hfp_ge : qw ≤ firstPos := by
      dsimp only [firstPos, iQ]; split_ifs with ha
      · have hdm := Nat.div_add_mod (qw - a + step - 1) step
        have hml := Nat.mod_lt (qw - a + step - 1) hstep1
        rw [Nat.mul_comm] at hdm; omega
      · omega
    have hfp_min' : ∀ i, qw ≤ a + i * step → iQ ≤ i := by
      intro i hi
      dsimp only [iQ]; split_ifs with ha
      · exact Nat.le_of_lt_succ
          ((Nat.div_lt_iff_lt_mul hstep1).mpr (by rw [Nat.add_one_mul]; omega))
      · exact Nat.zero_le _
    change (if firstPos ≤ wordHi then
        let off := firstPos - qw
        let keep := wordHi + 1 - firstPos
        if keep = w then P else (P &&& ((1 <<< keep) - 1)) <<< off
      else 0) < 2 ^ w ∧
      (if firstPos ≤ wordHi then
        let off := firstPos - qw
        let keep := wordHi + 1 - firstPos
        if keep = w then P else (P &&& ((1 <<< keep) - 1)) <<< off
      else 0).testBit r = decide (∃ i < count, qw + r = a + i * step)
    by_cases hfp_le : firstPos ≤ wordHi
    · simp only [hfp_le, ↓reduceIte]
      set off := firstPos - qw
      set keep := wordHi + 1 - firstPos
      have hoff_keep : off + keep ≤ w := by omega
      have hmask_lt : (if keep = w then P else (P &&& ((1 <<< keep) - 1)) <<< off) < 2 ^ w := by
        split_ifs with hkw
        · exact hP_lt
        · rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul]
          have h1 : P &&& (2 ^ keep - 1) < 2 ^ keep :=
            Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos keep) one_pos)
          calc (P &&& (2 ^ keep - 1)) * 2 ^ off
              < 2 ^ keep * 2 ^ off := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos off)
            _ = 2 ^ (keep + off) := (Nat.pow_add 2 keep off).symm
            _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
      refine ⟨hmask_lt, ?_⟩
      have hbit_lhs : (if keep = w then P else (P &&& ((1 <<< keep) - 1)) <<< off).testBit r =
          decide (off ≤ r ∧ r < off + keep ∧ (r - off) % step = 0) := by
        by_cases hkw : keep = w
        · have hoff0 : off = 0 := by omega
          simp only [hkw, ↓reduceIte, hoff0, Nat.zero_le, true_and, Nat.zero_add, hr, Nat.sub_zero]
          rw [apMask_testBit hstep1]
          have hdiv_lt : r / step < cntW := by
            have := Nat.div_le_div_right (c := step) (show r ≤ w - 1 by omega); omega
          simp [hdiv_lt]
        · rw [ite_eq_right (fun h ↦ absurd h hkw), Nat.testBit_shiftLeft, Nat.testBit_and,
            Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, apMask_testBit hstep1]
          by_cases hro : off ≤ r
          · by_cases hrk : r - off < keep
            · have hdiv_lt : (r - off) / step < cntW := by
                have := Nat.div_le_div_right (c := step) (show r - off ≤ w - 1 by omega); omega
              simp [hro, hrk, show r < off + keep by omega, hdiv_lt]
            · simp [hro, hrk, show ¬ r < off + keep by omega]
          · simp [hro]
      rw [hbit_lhs]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2, hmod⟩
        set d := (r - off) / step
        have hdm : step * d = r - off := by
          have := Nat.div_add_mod (r - off) step; dsimp only [d]; omega
        have heq_pos : qw + r = a + (iQ + d) * step := by
          rw [Nat.add_mul]; have : d * step = r - off := by rw [Nat.mul_comm]; exact hdm
          omega
        have hi_lt : iQ + d < count := by
          have hle_last : a + (iQ + d) * step ≤ a + (count - 1) * step := by omega
          have hmul_le : (iQ + d) * step ≤ (count - 1) * step := by omega
          have := Nat.le_of_mul_le_mul_right hmul_le hstep1
          omega
        exact ⟨iQ + d, hi_lt, heq_pos⟩
      · rintro ⟨i, hi, heq⟩
        have hiQ_le : iQ ≤ i := hfp_min' i (by omega)
        have hle_mul : iQ * step ≤ i * step := Nat.mul_le_mul_right step hiQ_le
        have hle_hi : qw + r ≤ wordHi := by
          dsimp only [wordHi]; split_ifs with hqe
          · have : i * step ≤ (count - 1) * step := Nat.mul_le_mul_right step (by omega); omega
          · omega
        have hdiff : r - off = (i - iQ) * step := by
          have : (i - iQ) * step + iQ * step = i * step := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hiQ_le]
          omega
        exact ⟨by omega, by omega, by rw [hdiff, Nat.mul_mod_left]⟩
    · simp only [hfp_le, ↓reduceIte, Nat.two_pow_pos, Nat.zero_testBit, true_and]
      symm; rw [decide_eq_false_iff_not]
      rintro ⟨i, hi, heq⟩
      have hiQ_le : iQ ≤ i := hfp_min' i (by omega)
      have h1 : firstPos ≤ a + i * step := by
        have := Nat.mul_le_mul_right step hiQ_le; omega
      have h2 : qw + r ≤ wordHi := by
        dsimp only [wordHi]; split_ifs with hqe
        · have : i * step ≤ (count - 1) * step := Nat.mul_le_mul_right step (by omega); omega
        · omega
      omega
  have hg : ∀ rem q (sc : Memory.State), qStart ≤ q → q + rem = qEnd + 1 →
      sc.frontier = s.frontier → Memory.WellFormed w sc →
      (∀ addr, addr < outPtr ∨ outPtr + packedWords n 1 w ≤ addr → sc.mem addr = s.mem addr) →
      (∀ pos < n, (sc.mem (outPtr + pos / w)).testBit (pos % w) =
        ((s.mem (outPtr + pos / w)).testBit (pos % w) ||
          decide (pos / w < q ∧ ∃ i < count, pos = a + i * step))) →
      let p := iterate setDenseWordStep
        (((outPtr, w), (a, step)), ((last, qEnd), (P, 0))) rem q
      let sEnd := (Memory.spec 0).clientState sc p
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc p) ∧
      memoryCost p sc ≤ 2 * rem ∧
      sEnd.frontier = s.frontier ∧
      (∀ addr, addr < outPtr ∨ outPtr + packedWords n 1 w ≤ addr → sEnd.mem addr = s.mem addr) ∧
      ∀ pos < n, (sEnd.mem (outPtr + pos / w)).testBit (pos % w) =
        ((s.mem (outPtr + pos / w)).testBit (pos % w) ||
          decide (∃ i < count, pos = a + i * step)) := by
    intro rem; induction rem with
    | zero =>
      intro q sc hq1 hq2 hfr _ hpre hbits
      refine ⟨validHistory_pure w sc _, by simp [iterate, memoryCost_pure],
        hfr, hpre, fun pos hpos ↦ ?_⟩
      rw [iterate, StateTransitionSpec.clientState_pure, hbits pos hpos]; congr 1
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      obtain ⟨i, hi, rfl⟩ := h
      have hle_l : a + i * step ≤ last := by
        have := Nat.mul_le_mul_right step (show i ≤ count - 1 by omega); omega
      have := Nat.div_le_div_right (c := w) hle_l; omega
    | succ rem ih =>
      intro q sc hq1 hq2 hfr hwf' hpre hbits
      set qw := q * w
      set iQ := if a < qw then (qw - a + step - 1) / step else 0
      set firstPos := a + iQ * step
      set wordHi := if q = qEnd then last else qw + w - 1
      set maskW := if firstPos ≤ wordHi then
          let off := firstPos - qw
          let keep := wordHi + 1 - firstPos
          if keep = w then P else (P &&& ((1 <<< keep) - 1)) <<< off
        else 0
      have hmw := hword_bit q hq1 (by omega) 0 hw
      have hmask_lt : maskW < 2 ^ w := hmw.1
      have hstep_fold :
          setDenseWordStep ((((outPtr, w), (a, step)), ((last, qEnd), (P, 0))), q) =
          (if firstPos ≤ wordHi then do
              let old ← Memory.read (outPtr + q)
              Memory.write (outPtr + q) (old ||| maskW)
              pure (q + 1)
            else pure (q + 1)) := by
        unfold setDenseWordStep setDenseWordWriteProg; dsimp only [qw, iQ, firstPos, wordHi, maskW]
        split_ifs <;> rfl
      have hhv : (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc
          (setDenseWordStep ((((outPtr, w), (a, step)), ((last, qEnd), (P, 0))), q))) := by
        rw [hstep_fold]
        by_cases hle : firstPos ≤ wordHi
        · simp only [hle, ↓reduceIte]
          have hor_lt : Fits w (sc.mem (outPtr + q) ||| maskW) :=
            Nat.or_lt_two_pow (hwf'.2 _) hmask_lt
          exact validHistory_read_bind (by omega)
            (validHistory_write_bind (by omega) hor_lt (validHistory_pure w _ _))
        · simp only [hle, ↓reduceIte]; exact validHistory_pure w _ _
      have hres : (Memory.spec 0).clientResult sc
          (setDenseWordStep ((((outPtr, w), (a, step)), ((last, qEnd), (P, 0))), q)) = q + 1 := by
        rw [hstep_fold]
        by_cases hle : firstPos ≤ wordHi
        · simp only [hle, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind,
            StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
        · simp only [hle, ↓reduceIte]; rw [StateTransitionSpec.clientResult_pure]
      have hcost : memoryCost
          (setDenseWordStep ((((outPtr, w), (a, step)), ((last, qEnd), (P, 0))), q)) sc ≤ 2 := by
        rw [hstep_fold]
        by_cases hle : firstPos ≤ wordHi
        · simp only [hle, ↓reduceIte]
          rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
            memoryCost_bind', memoryCost_write, memoryCost_pure]
        · simp only [hle, ↓reduceIte]; rw [memoryCost_pure]; omega
      set sNext : Memory.State :=
        ⟨Function.update sc.mem (outPtr + q) (sc.mem (outPtr + q) ||| maskW), sc.frontier⟩
      have hst : (Memory.spec 0).clientState sc
          (setDenseWordStep ((((outPtr, w), (a, step)), ((last, qEnd), (P, 0))), q)) = sNext := by
        rw [hstep_fold]
        by_cases hle : firstPos ≤ wordHi
        · simp only [hle, ↓reduceIte]
          rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
            StateTransitionSpec.clientState_bind, clientState_write,
            StateTransitionSpec.clientState_pure]
        · simp only [hle, ↓reduceIte]; rw [StateTransitionSpec.clientState_pure]
          have hm0 : maskW = 0 := by simp [maskW, hle]
          cases sc with | mk mem fr =>
          simp only [sNext, hm0, Nat.or_zero, Memory.State.mk.injEq, and_true]
          ext addr; by_cases ha : addr = outPtr + q
          · subst ha; rw [Function.update_self]
          · rw [Function.update_of_ne ha]
      have hwf_next : Memory.WellFormed w sNext := by
        refine ⟨hwf'.1, fun addr ↦ ?_⟩
        dsimp only [sNext]
        by_cases ha : addr = outPtr + q
        · subst ha; rw [Function.update_self]; exact Nat.or_lt_two_pow (hwf'.2 _) hmask_lt
        · rw [Function.update_of_ne ha]; exact hwf'.2 addr
      have ih' := ih (q + 1) sNext (by omega) (by omega) hfr hwf_next
        (fun addr haddr ↦ by
          dsimp only [sNext]; rw [Function.update_of_ne (by omega)]; exact hpre addr haddr)
        (fun pos hpos ↦ by
          dsimp only [sNext]
          by_cases hqp : pos / w = q
          · rw [hqp, Function.update_self, Nat.testBit_or, ← hqp, hbits pos hpos,
              (hword_bit q hq1 (by omega) (pos % w) (Nat.mod_lt _ hw)).2, Bool.or_assoc]
            have hpos_eq : qw + pos % w = pos := by
              have h1 := Nat.div_add_mod pos w
              have h2 : qw = w * (pos / w) := by dsimp only [qw]; rw [← hqp, Nat.mul_comm]
              omega
            rw [hpos_eq]
            congr 1; apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]
            constructor
            · rintro (⟨_, h⟩ | h) <;> exact ⟨by omega, h⟩
            · rintro ⟨_, h⟩; exact Or.inr h
          · rw [Function.update_of_ne (by omega), hbits pos hpos]
            congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            constructor
            · rintro ⟨hlt, h⟩; exact ⟨by omega, h⟩
            · rintro ⟨hlt, h⟩; exact ⟨by omega, h⟩)
      rw [show iterate setDenseWordStep
            (((outPtr, w), (a, step)), ((last, qEnd), (P, 0))) (rem + 1) q =
          setDenseWordStep ((((outPtr, w), (a, step)), ((last, qEnd), (P, 0))), q) >>=
            iterate setDenseWordStep
              (((outPtr, w), (a, step)), ((last, qEnd), (P, 0))) rem from rfl]
      exact ⟨validHistory_bind_step hhv (by rw [hst, hres]; exact ih'.1),
        by rw [memoryCost_bind', hst, hres]; have := ih'.2.1; omega,
        by rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.1,
        fun addr haddr ↦ by
          rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.2.1 addr haddr,
        fun pos hpos ↦ by
          rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.2.2 pos hpos⟩
  exact hg (qEnd - qStart + 1) qStart s le_rfl (by omega) rfl hwf (fun _ _ ↦ rfl) (fun pos _ ↦ by
    have hfalse : ¬ (pos / w < qStart ∧ ∃ i < count, pos = a + i * step) := by
      rintro ⟨hlt, i, _, rfl⟩
      have := Nat.div_le_div_right (c := w) (show a ≤ a + i * step by omega); omega
    simp [hfalse])

/-- Work bound expression for `setAPBitsProg`. -/
@[expose] def setAPBitsWork (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : ℕ :=
  let (((_, w), (start, stp)), count) := d
  if count = 0 ∨ count = 1 ∨ stp = 0 then 0
  else if w ≤ stp then count
  else
    let a := start - 1
    let last := a + (count - 1) * stp
    if last < w then Nat.log 2 count + 1
    else Nat.log 2 ((w - 1) / stp + 1) + 1 + (last / w - a / w + 1)

/-- Case-wise characterization of `setAPBitsWork` across degenerate, sparse, and dense regimes. -/
theorem setAPBitsWork_cases (outPtr w start stp count : ℕ) :
    (count ≤ 1 ∨ stp = 0 → setAPBitsWork (((outPtr, w), (start, stp)), count) = 0) ∧
    (2 ≤ count → 0 < stp → w ≤ stp →
      setAPBitsWork (((outPtr, w), (start, stp)), count) = count) ∧
    (2 ≤ count → 0 < stp → stp < w → start - 1 + (count - 1) * stp < w →
      setAPBitsWork (((outPtr, w), (start, stp)), count) = Nat.log 2 count + 1) ∧
    (2 ≤ count → 0 < stp → stp < w → w ≤ start - 1 + (count - 1) * stp →
      setAPBitsWork (((outPtr, w), (start, stp)), count) =
        Nat.log 2 ((w - 1) / stp + 1) + 1 +
          ((start - 1 + (count - 1) * stp) / w - (start - 1) / w + 1)) := by
  unfold setAPBitsWork; dsimp only; split_ifs <;>
    exact ⟨fun _ ↦ by omega, fun _ _ _ ↦ by omega, fun _ _ _ _ ↦ by omega, fun _ _ _ _ ↦ by omega⟩

private theorem setSingleBit_spec {w n outPtr a : ℕ} {s : Memory.State}
    (hw : 0 < w) (ha : a < n) (hfront : outPtr + packedWords n 1 w ≤ s.frontier)
    (hwf : Memory.WellFormed w s) :
    let p : Memory.Prog Unit := do
      let old ← Memory.read (outPtr + a / w)
      Memory.write (outPtr + a / w) (old ||| (1 <<< (a % w)))
    let s' := (Memory.spec 0).clientState s p
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
    memoryCost p s = 2 ∧
    s'.frontier = s.frontier ∧
    (∀ addr, addr < outPtr ∨ outPtr + packedWords n 1 w ≤ addr → s'.mem addr = s.mem addr) ∧
    ∀ pos < n, (s'.mem (outPtr + pos / w)).testBit (pos % w) =
      ((s.mem (outPtr + pos / w)).testBit (pos % w) || decide (pos = a)) := by
  have hq : a / w < packedWords n 1 w := by
    have := wordOffset_lt_packedWords (N := n) (k := 1) (w := w) hw ha
    rwa [wordOffset_eq_mul_div hw, Nat.mul_one] at this
  have h1sh : 1 <<< (a % w) < 2 ^ w := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hw)
  have hor : Fits w (s.mem (outPtr + a / w) ||| (1 <<< (a % w))) :=
    Nat.or_lt_two_pow (hwf.2 _) h1sh
  have hst : (Memory.spec 0).clientState s (do
        let old ← Memory.read (outPtr + a / w)
        Memory.write (outPtr + a / w) (old ||| (1 <<< (a % w)))) =
      ⟨Function.update s.mem (outPtr + a / w) (s.mem (outPtr + a / w) ||| (1 <<< (a % w))),
        s.frontier⟩ := by
    rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
      clientState_write]
  refine ⟨validHistory_read_bind (by omega)
      (validHistory_write (by omega) hor),
    by rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_write],
    by rw [hst],
    fun addr haddr ↦ by
      rw [hst]; dsimp only
      have hne : addr ≠ outPtr + a / w := by
        rcases haddr with h1 | h2
        · exact ne_of_lt (h1.trans_le (Nat.le_add_right _ _))
        · exact ne_of_gt ((Nat.add_lt_add_left hq outPtr).trans_le h2)
      exact Function.update_of_ne hne _ _,
    fun pos _ ↦ by
      rw [hst]; dsimp only
      by_cases hqeq : pos / w = a / w
      · rw [hqeq, Function.update_self, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hreq : pos % w = a % w
        · have hpeq : pos = a := by
            have h1 := Nat.div_add_mod pos w; have h2 := Nat.div_add_mod a w
            rw [hqeq, hreq] at h1; omega
          simp [hpeq]
        · have hpne : pos ≠ a := fun h ↦ hreq (by rw [h])
          by_cases hge : a % w ≤ pos % w
          · have htb1 : (1 : ℕ).testBit (pos % w - a % w) = false := by
              rw [Bool.eq_false_iff]; intro h
              rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega
            simp [hge, htb1, hpne]
          · simp [hge, hpne]
      · have hpne : pos ≠ a := fun h ↦ hqeq (by rw [h])
        rw [Function.update_of_ne (by omega)]; simp [hpne]⟩

/-- Full specification of `setAPBitsProg`: sets every bit `ℓ - 1` for `ℓ ∈ ap.toFinset` in `outPtr`
without altering other bits or memory outside `[outPtr, outPtr + packedWords n 1 w)`. -/
theorem setAPBitsProg_spec {w n outPtr start step count : ℕ} {s : Memory.State}
    (hw2 : 2 ≤ w) (hfront : outPtr + packedWords n 1 w ≤ s.frontier) (hwf : Memory.WellFormed w s)
    (hvalid : count ≠ 0 → 1 ≤ start ∧ (step = 0 → start ≤ n) ∧
      (step ≠ 0 → start + (count - 1) * step ≤ n)) :
    let d := (((outPtr, w), (start, step)), count)
    let s' := (Memory.spec 0).clientState s (setAPBitsProg d)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (setAPBitsProg d)) ∧
    memoryCost (setAPBitsProg d) s ≤ 2 * setAPBitsWork d + 2 ∧
    s'.frontier = s.frontier ∧
    (∀ addr, addr < outPtr ∨ outPtr + packedWords n 1 w ≤ addr → s'.mem addr = s.mem addr) ∧
    ∀ pos < n, (s'.mem (outPtr + pos / w)).testBit (pos % w) =
      ((s.mem (outPtr + pos / w)).testBit (pos % w) ||
        decide (pos + 1 ∈ (ArithProg.mk start step count).toFinset)) := by
  have hw : 0 < w := by omega
  unfold setAPBitsProg setSparseLoopProg setDenseLoopProg setAPBitsWork; dsimp only
  by_cases hc0 : count = 0
  · subst hc0
    simp only [↓reduceIte, true_or, memoryCost_pure, ArithProg.toFinset_empty,
      Finset.notMem_empty, decide_false, Bool.or_false]
    rw [StateTransitionSpec.clientState_pure]
    exact ⟨validHistory_pure w _ _, by omega, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · obtain ⟨hs1, hsp0, hspN⟩ := hvalid hc0
    set a := start - 1
    by_cases hc1 : count = 1
    · subst hc1
      have ha_lt : a < n := by
        by_cases h0 : step = 0
        · have := hsp0 h0; omega
        · have := hspN h0; simp at this; omega
      simp only [hc0, ↓reduceIte, true_or, or_true]
      have h1 := setSingleBit_spec hw ha_lt hfront hwf
      refine ⟨h1.1, by omega, h1.2.2.1, h1.2.2.2.1, fun pos hpos ↦ ?_⟩
      rw [h1.2.2.2.2 pos hpos]; congr 1
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, ArithProg.mem_toFinset]
      constructor
      · intro hp; exact ⟨0, by omega, by simp; omega⟩
      · rintro ⟨i, hi, heq⟩; have hi0 : i = 0 := by omega
        subst hi0; simp only [Nat.zero_mul, Nat.add_zero] at heq; omega
    · by_cases hs0 : step = 0
      · subst hs0
        have ha_lt : a < n := by have := hsp0 rfl; omega
        simp only [hc0, hc1, ↓reduceIte, or_true]
        have h1 := setSingleBit_spec hw ha_lt hfront hwf
        refine ⟨h1.1, by omega, h1.2.2.1, h1.2.2.2.1, fun pos hpos ↦ ?_⟩
        rw [h1.2.2.2.2 pos hpos]; congr 1
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, decide_eq_true_eq, mem_ap_toFinset_iff_zero hs1 (by omega)]
      · have hlast_lt : a + (count - 1) * step < n := by have := hspN hs0; omega
        have hmem_iff : ∀ pos, (∃ i < count, pos = a + i * step) ↔
            pos + 1 ∈ (ArithProg.mk start step count).toFinset := fun pos ↦ by
          rw [ArithProg.mem_toFinset]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, by dsimp only; omega⟩
          · rintro ⟨i, hi, heq⟩; exact ⟨i, hi, by dsimp only at heq; omega⟩
        by_cases hws : w ≤ step
        · simp only [hc0, hc1, hs0, hws, ↓reduceIte, or_self]
          have hsp := setSparseBit_spec hw hws (by omega) hlast_lt hfront hwf
          refine ⟨validHistory_bind_step hsp.1 (validHistory_pure w _ _),
            by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; have := hsp.2.1; omega,
            by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
               exact hsp.2.2.1,
            fun addr haddr ↦ by
              rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
              exact hsp.2.2.2.1 addr haddr,
            fun pos hpos ↦ by
              rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
              simpa only [hmem_iff pos] using hsp.2.2.2.2 pos hpos⟩
        · set last := a + (count - 1) * step
          by_cases hlw : last < w
          · simp only [hc0, hc1, hs0, hws, hlw, ↓reduceIte, or_self]
            have hP_res := clientResult_apBitmaskProg s (show 0 < step by omega) (cnt := count)
            have hP_st := clientState_apBitmaskProg s (show 0 < step by omega) (cnt := count)
            have hP_cost := memoryCost_apBitmaskProg s (show 0 < step by omega) (cnt := count)
            have hP_hv := validHistory_apBitmaskProg w (step, count) s
            have hPsh_lt : apMask step count <<< a < 2 ^ w := by
              rw [Nat.shiftLeft_eq]
              have h1 := apMask_lt (show 0 < step by omega) (show 0 < count by omega)
              calc apMask step count * 2 ^ a
                  < 2 ^ ((count - 1) * step + 1) * 2 ^ a :=
                    Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos a)
                _ = 2 ^ ((count - 1) * step + 1 + a) := (Nat.pow_add 2 _ _).symm
                _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
            have hor_lt : Fits w (s.mem outPtr ||| (apMask step count <<< a)) :=
              Nat.or_lt_two_pow (hwf.2 _) hPsh_lt
            have hst_all : (Memory.spec 0).clientState s (do
                  let P ← apBitmaskProg (step, count)
                  let old ← Memory.read outPtr
                  Memory.write outPtr (old ||| (P <<< a))) =
                ⟨Function.update s.mem outPtr (s.mem outPtr ||| (apMask step count <<< a)),
                  s.frontier⟩ := by
              rw [StateTransitionSpec.clientState_bind, hP_st, hP_res,
                StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
                clientState_write]
            have h0lt : 0 < packedWords n 1 w := by unfold packedWords; exact Nat.succ_pos _
            refine ⟨validHistory_bind_step hP_hv (by
                rw [hP_st, hP_res]
                exact validHistory_read_bind (by omega) (validHistory_write (by omega) hor_lt)),
              by rw [memoryCost_bind', hP_cost, hP_st, hP_res, memoryCost_bind', memoryCost_read,
                  clientState_read, clientResult_read, memoryCost_write]; omega,
              by rw [hst_all],
              fun addr haddr ↦ by
                rw [hst_all]; dsimp only; exact Function.update_of_ne (by omega) _ _,
              fun pos hpos ↦ by
                rw [hst_all]; dsimp only
                by_cases hpw : pos < w
                · have hdiv0 : pos / w = 0 := Nat.div_eq_of_lt hpw
                  have hmod : pos % w = pos := Nat.mod_eq_of_lt hpw
                  rw [hdiv0, Nat.add_zero, hmod, Function.update_self, Nat.testBit_or,
                    Nat.testBit_shiftLeft, apMask_testBit (show 0 < step by omega)]
                  congr 1; apply Bool.eq_iff_iff.mpr
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  rw [← hmem_iff pos]
                  constructor
                  · rintro ⟨ha_le, hmod0, hdiv_lt⟩
                    refine ⟨(pos - a) / step, hdiv_lt, ?_⟩
                    have hdm := Nat.div_add_mod (pos - a) step
                    rw [Nat.mul_comm] at hdm; omega
                  · rintro ⟨i, hi, rfl⟩
                    refine ⟨by omega, by simp [Nat.mul_mod_left], ?_⟩
                    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (show 0 < step by omega)]
                    exact hi
                · have hdiv_pos : 0 < pos / w := Nat.div_pos (by omega) hw
                  rw [Function.update_of_ne (by omega)]
                  have hnot : pos + 1 ∉ (ArithProg.mk start step count).toFinset := by
                    rw [← hmem_iff pos]; rintro ⟨i, hi, rfl⟩
                    have : i * step ≤ (count - 1) * step := Nat.mul_le_mul_right step (by omega)
                    omega
                  simp [hnot]⟩
          · simp only [hc0, hc1, hs0, hws, hlw, ↓reduceIte, or_self]
            have hP_res := clientResult_apBitmaskProg s (show 0 < step by omega)
              (cnt := (w - 1) / step + 1)
            have hP_st := clientState_apBitmaskProg s (show 0 < step by omega)
              (cnt := (w - 1) / step + 1)
            have hP_cost := memoryCost_apBitmaskProg s (show 0 < step by omega)
              (cnt := (w - 1) / step + 1)
            have hP_hv := validHistory_apBitmaskProg w (step, (w - 1) / step + 1) s
            have hdw := setDenseWord_spec hw2 (show 1 ≤ step by omega) (by omega) (by omega)
              hlast_lt hfront hwf
            refine ⟨validHistory_bind_step hP_hv (by
                rw [hP_st, hP_res]
                exact validHistory_bind_step hdw.1 (validHistory_pure w _ _)),
              by rw [memoryCost_bind', hP_cost, hP_st, hP_res, memoryCost_bind', memoryCost_pure,
                  Nat.add_zero]
                 have hc := hdw.2.1
                 dsimp only [last] at hc ⊢
                 omega,
              by rw [StateTransitionSpec.clientState_bind, hP_st, hP_res,
                  StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
                 exact hdw.2.2.1,
              fun addr haddr ↦ by
                rw [StateTransitionSpec.clientState_bind, hP_st, hP_res,
                  StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
                exact hdw.2.2.2.1 addr haddr,
              fun pos hpos ↦ by
                rw [StateTransitionSpec.clientState_bind, hP_st, hP_res,
                  StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
                simpa only [hmem_iff pos] using hdw.2.2.2.2 pos hpos⟩

/-- Uniform `Realizes .exact` certificate for `setSparseLoopProg` (`work = count`). -/
private theorem realizes_setSparseLoopProg :
    Realizes .exact setSparseLoopProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ ↦
        let (((outPtr, ww), (a, stp)), count) := d
        2 ≤ w ∧ ww = w ∧ 1 ≤ stp ∧ 2 ≤ count ∧
        Fits w (outPtr + (a + (count - 1) * stp) / w + 2) ∧
        Fits w (a + (count - 1) * stp + w + 2))
      (fun d _ ↦ d.2) := by
  unfold setSparseLoopProg setSparseBitStep
  realize
  · rcases d with ⟨⟨⟨outPtr, ww⟩, ⟨a, stp⟩⟩, count⟩
    rcases h with ⟨hw2, hw_eq, hstp, hc2, hfitOut, hfitLast⟩
    subst ww
    have hw : 0 < w := by omega
    apply iterationSafe_of_stepInv
      (I := fun rem (i : ℕ) s' ↦ i + rem = count ∧ Memory.WellFormed w s')
    · intro rem i s' ⟨hi, hwf'⟩
      have himul : i * stp ≤ (count - 1) * stp := Nat.mul_le_mul_right stp (by omega)
      have hqle : (a + i * stp) / w ≤ (a + (count - 1) * stp) / w :=
        Nat.div_le_div_right (by omega)
      have hc_le : count ≤ a + (count - 1) * stp + 1 := by
        have : count - 1 ≤ (count - 1) * stp := Nat.le_mul_of_pos_right _ (by omega); omega
      have hbit_lt : 1 <<< ((a + i * stp) % w) < 2 ^ w := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hw)
      have hor_lt : Fits w (s'.mem (outPtr + (a + i * stp) / w) ||| 1 <<< ((a + i * stp) % w)) :=
        Nat.or_lt_two_pow (hwf'.2 _) hbit_lt
      refine ⟨?_, ?_, ?_⟩
      · dsimp only
        repeat' first
          | apply And.intro
          | omega
          | exact hfitOut.of_le (by omega)
          | exact hfitLast.of_le (by omega)
      · simp only [StateTransitionSpec.clientResult_bind,
          StateTransitionSpec.clientResult_pure]; omega
      · rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
        refine ⟨hwf'.1, fun addr ↦ ?_⟩
        dsimp only
        by_cases ha : addr = outPtr + (a + i * stp) / w
        · subst ha; rw [Function.update_self]; exact hor_lt
        · rw [Function.update_of_ne ha]; exact hwf'.2 addr
    · exact ⟨Nat.zero_add _, hmem⟩

private theorem realizes_setDenseWordWriteProg :
    Realizes .exact setDenseWordWriteProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦
        let (((outPtr, q), (ww, qw)), ((firstPos, wordHi), P)) := d
        2 ≤ w ∧ ww = w ∧ qw ≤ firstPos ∧ wordHi ≤ qw + w - 1 ∧
        Fits w P ∧ Fits w (outPtr + q + 2) ∧ Fits w (wordHi + 2))
      (fun _ _ ↦ 0) := by
  unfold setDenseWordWriteProg
  realize
  all_goals
    rcases d with ⟨⟨⟨outPtr, q⟩, ⟨ww, qw⟩⟩, ⟨⟨firstPos, wordHi⟩, P⟩⟩
    rcases h with ⟨hw2, hw_eq, hfp, hhi, hfitP, hfitOut, hfitHi⟩
    subst ww
    dsimp only at *
    first
      | omega
      | exact hfitOut.of_le (by omega)
      | exact hfitHi.of_le (by omega)
      | exact Nat.or_lt_two_pow (hmem.2 _) hfitP
      | (rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow)
      | (rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega))
      | (apply Nat.or_lt_two_pow (hmem.2 _)
         rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul]
         have h1 : P &&& (2 ^ (wordHi + 1 - firstPos) - 1) < 2 ^ (wordHi + 1 - firstPos) :=
           Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
         exact (Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)).trans_le
           (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)))

/-- Uniform `Realizes .exact` certificate for one step `setDenseWordStep` (`O(1)` work). -/
private theorem realizes_setDenseWordStep :
    Realizes .exact setDenseWordStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p _ ↦
        let ((((outPtr, ww), (a, stp)), ((last, qEnd), (P, _))), q) := p
        2 ≤ w ∧ ww = w ∧ 1 ≤ stp ∧ stp < w ∧ a ≤ last ∧ qEnd = last / w ∧
        a / w ≤ q ∧ q ≤ qEnd ∧ Fits w P ∧
        Fits w (outPtr + last / w + 2) ∧ Fits w (last + w + 2))
      (fun _ _ ↦ 0) := by
  unfold setDenseWordStep
  realize [realizes_setDenseWordWriteProg]
  all_goals
    rcases d with ⟨⟨⟨⟨outPtr, ww⟩, ⟨a, stp⟩⟩, ⟨⟨last, qEnd⟩, ⟨P, _⟩⟩⟩, q⟩
    rcases h with ⟨hw2, hw_eq, hstp1, hstpW, hal, hqEnd, hq1, hq2, hfitP, hfitOut, hfitLast⟩
    subst ww; subst qEnd
    dsimp only at *
  all_goals
    have hw : 0 < w := by omega
    have hqw_le : q * w ≤ last :=
      (Nat.mul_le_mul_right w hq2).trans (by rw [Nat.mul_comm]; exact Nat.mul_div_le last w)
    have hfp_pos : a < q * w →
        q * w ≤ a + (q * w - a + stp - 1) / stp * stp ∧
        a + (q * w - a + stp - 1) / stp * stp ≤ q * w + stp := fun _ ↦ by
      have hdm := Nat.div_add_mod (q * w - a + stp - 1) stp
      have hml := Nat.mod_lt (q * w - a + stp - 1) (show 0 < stp by omega)
      rw [Nat.mul_comm stp] at hdm; omega
    have hhi_pos : q = last / w → last ≤ q * w + w - 1 := fun hqe ↦ by
      subst q; have hdm := Nat.div_add_mod last w; have hml := Nat.mod_lt last hw
      rw [Nat.mul_comm w] at hdm; omega
    try (have ⟨hfp1, hfp2⟩ := hfp_pos (by assumption))
    first
      | omega
      | exact hfitOut.of_le (by omega)
      | exact hfitLast.of_le (by omega)
      | (split_ifs with hq
         · exact (hfp_pos hq).1
         · omega)
      | (split_ifs with hq
         · exact hhi_pos hq
         · omega)
      | (split_ifs <;> exact hfitLast.of_le (by omega))

/-- Uniform `Realizes .exact` certificate for `setDenseLoopProg` (`work = numW`). -/
private theorem realizes_setDenseLoopProg :
    Realizes .exact setDenseLoopProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d _ ↦
        let ((((outPtr, ww), (a, stp)), ((last, qEnd), (P, _))), (numW, qStart)) := d
        2 ≤ w ∧ ww = w ∧ 1 ≤ stp ∧ stp < w ∧ a ≤ last ∧ qStart = a / w ∧ qEnd = last / w ∧
        numW = qEnd - qStart + 1 ∧ Fits w P ∧
        Fits w (outPtr + last / w + 2) ∧ Fits w (last + w + 2))
      (fun d _ ↦ d.2.1) := by
  unfold setDenseLoopProg
  realize [realizes_setDenseWordStep]
  · rcases d with ⟨⟨⟨⟨outPtr, ww⟩, ⟨a, stp⟩⟩, ⟨⟨last, qEnd⟩, ⟨P, z⟩⟩⟩, ⟨numW, qStart⟩⟩
    rcases h with ⟨hw2, hw_eq, hstp1, hstpW, hal, hqS, hqE, hnumW, hfitP, hfitOut, hfitLast⟩
    subst ww; subst qStart; subst qEnd; subst numW
    have hqSE : a / w ≤ last / w := Nat.div_le_div_right hal
    apply iterationSafe_of_stepInv (I := fun rem (q : ℕ) _ ↦ a / w ≤ q ∧ q + rem = last / w + 1)
    · intro rem q s' ⟨hq1, hq2⟩
      dsimp only
      refine ⟨⟨hw2, rfl, hstp1, hstpW, hal, rfl, hq1, by omega, hfitP, hfitOut, hfitLast⟩, ?_⟩
      have hres : (Memory.spec 0).clientResult s'
          (setDenseWordStep ((((outPtr, w), (a, stp)), ((last, last / w), (P, z))), q)) =
          q + 1 := by
        unfold setDenseWordStep setDenseWordWriteProg; dsimp only
        split_ifs <;>
          first
            | rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
                StateTransitionSpec.clientResult_pure]
            | rw [StateTransitionSpec.clientResult_pure]
      rw [hres]; omega
    · exact ⟨le_rfl, by dsimp only; omega⟩
  · rcases d with ⟨_, ⟨numW, _⟩⟩
    dsimp only; rw [iterationWork_zero]

/-- Uniform `Realizes .exact` certificate for `setAPBitsProg`. -/
theorem realizes_setAPBitsProg :
    Realizes .exact setAPBitsProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ ↦
        let (((outPtr, ww), (start, stp)), count) := d
        2 ≤ w ∧ ww = w ∧
        (count ≠ 0 → 1 ≤ start ∧
          (stp = 0 → Fits w (outPtr + (start - 1) / w + 2)) ∧
          (stp ≠ 0 → Fits w (outPtr + (start - 1 + (count - 1) * stp) / w + 2) ∧
            Fits w (start - 1 + (count - 1) * stp + w + 2))))
      (fun d _ ↦ setAPBitsWork d) := by
  unfold setAPBitsProg
  realize [realizes_apBitmaskProg, realizes_setSparseLoopProg, realizes_setDenseLoopProg]
  all_goals
    rcases d with ⟨⟨⟨outPtr, ww⟩, ⟨start, stp⟩⟩, count⟩
    rcases h with ⟨hw2, hw_eq, hvalid⟩
    subst ww
    dsimp only [setAPBitsWork] at *
  all_goals
    have hw : 0 < w := by omega
    have h2w : w < 2 ^ w := Nat.lt_two_pow_self
    first
      | exact Nat.succ_le_succ (Nat.zero_le _)
      | omega
      | exact Nat.one_lt_two_pow (by omega)
      | (apply Nat.or_lt_two_pow (hmem.2 _)
         rw [Nat.shiftLeft_eq, Nat.one_mul]
         exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hw))
      | (obtain ⟨hs1, hsp0, hspN⟩ := hvalid (by assumption)
         first
           | (have hfitA : Fits w (outPtr + (start - 1) / w + 2) := by
                by_cases h0 : stp = 0
                · exact hsp0 h0
                · have hdiv : (start - 1) / w ≤ (start - 1 + (count - 1) * stp) / w :=
                    Nat.div_le_div_right (Nat.le_add_right _ _)
                  exact (hspN h0).1.of_le (by omega)
              exact hfitA.of_le (by omega))
           | (obtain ⟨hfitOut, hfitLast⟩ := hspN (by assumption)
              have hdiv_w : (w - 1) / stp ≤ w - 1 := Nat.div_le_self _ _
              have hdiv_l : (start - 1 + (count - 1) * stp) / w ≤
                  start - 1 + (count - 1) * stp := Nat.div_le_self _ _
              have hcntW_span : ((w - 1) / stp + 1 - 1) * stp < w := by
                have h1 : (w - 1) / stp * stp ≤ w - 1 := Nat.div_mul_le_self (w - 1) stp
                rw [Nat.add_sub_cancel]; omega
              first
                | omega
                | exact hfitLast.of_le (by omega)
                | exact hfitLast.of_le
                    ((Nat.add_le_add_right ((Nat.sub_le _ _).trans hdiv_l) 1).trans (by omega))
                | exact Nat.div_le_div_right (by omega)
                | (rw [clientResult_apBitmaskProg (step := stp) s (by omega)]
                   exact Nat.lt_of_lt_of_le
                     (apMask_lt (show 0 < stp by omega) (Nat.succ_pos ((w - 1) / stp)))
                     (Nat.pow_le_pow_right (by decide)
                       (show ((w - 1) / stp + 1 - 1) * stp + 1 ≤ w by omega)))
                | (try rw [clientState_apBitmaskProg (step := stp) s (by omega)]
                   try apply Nat.or_lt_two_pow (hmem.2 _)
                   rw [clientResult_apBitmaskProg (step := stp) s (by omega), Nat.shiftLeft_eq]
                   have h1 := apMask_lt (show 0 < stp by omega) (show 0 < count by omega)
                   exact (Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)).trans_le
                     (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)))))
      | (by_cases h1 : count = 0 ∨ count = 1 ∨ stp = 0
         · rcases h1 with rfl | rfl | rfl <;> simp
         · simp only [not_or] at h1
           by_cases hws : w ≤ stp
           · simp [h1.1, h1.2.1, h1.2.2, hws, show ¬ stp < w by omega]
           · simp [h1.1, h1.2.1, h1.2.2, hws, show stp < w by omega])

end Papers.arxiv_2409_14559

end
