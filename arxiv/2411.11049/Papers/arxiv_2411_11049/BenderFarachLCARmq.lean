module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Petruschka, "Fault-Equivalent Lowest
   Common Ancestors", arXiv:2411.11049, https://arxiv.org/abs/2411.11049. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11049.BenderFarachLCAProg
import Papers.arxiv_2411_11049.BenderFarachLCADfs
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bender-Farach-Colton Four Russians RMQ Table Construction Proofs

Correctness and O(n) work/memory-cost proofs for Phases 3-5 of Bender-Farach-Colton (2000)
preprocessing. All declarations are internal helpers in Papers.arxiv_2411_11049.BfcInternal.
-/

namespace Papers.arxiv_2411_11049.BfcInternal

open SimpleGraph
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec

/-! ### Bitwise and Arithmetic Helpers -/

private lemma eq_of_lt_two_pow_of_bits_eq {k x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (hbits : ∀ t < k, (x >>> t) &&& 1 = (y >>> t) &&& 1) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < k
  · rw [Nat.testBit, Nat.testBit, Nat.and_comm 1, Nat.and_comm 1, hbits t ht]
  · have hpow : 2 ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hpow)]

private lemma add_bit_shiftLeft_spec {t acc bit : ℕ} (hacc : acc < 2 ^ t) (hbit : bit ≤ 1) :
    acc + (bit <<< t) < 2 ^ (t + 1) ∧
    (((acc + (bit <<< t)) >>> t) &&& 1 = bit) ∧
    (∀ s < t, ((acc + (bit <<< t)) >>> s) &&& 1 = (acc >>> s) &&& 1) := by
  have hshift : bit <<< t = bit * 2 ^ t := Nat.shiftLeft_eq bit t
  rw [hshift]
  have hpow_pos : 0 < 2 ^ t := Nat.two_pow_pos t
  have hpow_succ : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
  have hmul : bit * 2 ^ t ≤ 2 ^ t := by
    rcases (show bit = 0 ∨ bit = 1 by omega) with rfl | rfl <;> simp
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.add_mul_div_right _ _ hpow_pos,
      Nat.div_eq_of_lt hacc, Nat.zero_add]
    rcases (show bit = 0 ∨ bit = 1 by omega) with rfl | rfl <;> simp
  · intro s hs
    have hsplit : 2 ^ t = 2 ^ (t - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
    obtain ⟨q, hq⟩ : 2 ∣ 2 ^ (t - s) := dvd_pow_self 2 (by omega)
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
      Nat.and_one_is_mod]
    have hdiv : (acc + bit * 2 ^ t) / 2 ^ s = acc / 2 ^ s + bit * (2 * q) := by
      rw [hsplit, hq, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s)]
    rw [hdiv, show bit * (2 * q) = 2 * (bit * q) by ring, Nat.add_mul_mod_self_left]

/-! ### Phase 3: Four Russians Micro-Block Lookup Table -/

private lemma microJ_loop_spec {w b mask rowBase i : ℕ} (hb : 1 ≤ b) (hi : i < b)
    (hfit_row : Fits w (rowBase + b)) (hfit_2b : Fits w (2 * b)) :
    ∀ (rem d : ℕ) (st : MicroJState) (s : Memory.State),
      i + d + rem = b - 1 →
      rowBase + b ≤ s.frontier →
      st.j = i + d →
      b - d ≤ st.cur → st.cur ≤ b + d →
      st.cur + maskHeight b mask i = maskHeight b mask (i + d) + b →
      st.bestI = rmqMicroArgmin b mask i d →
      st.bestV + maskHeight b mask i = maskHeight b mask st.bestI + b →
      (∀ t, i ≤ t → t ≤ i + d → s.mem (rowBase + t) = rmqMicroArgmin b mask i (t - i)) →
      let p := iterate microJStep ⟨mask, rowBase⟩ rem st
      iterationSafe microJStep MicroJStepSafe w ⟨mask, rowBase⟩ rem st s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ rem ∧
      ((Memory.spec 0).clientState s p).frontier = s.frontier ∧
      (∀ x, x < rowBase + i + d + 1 ∨ rowBase + b ≤ x →
        ((Memory.spec 0).clientState s p).mem x = s.mem x) ∧
      (∀ t, i ≤ t → t < b →
        ((Memory.spec 0).clientState s p).mem (rowBase + t) = rmqMicroArgmin b mask i (t - i)) := by
  intro rem
  induction rem with
  | zero =>
    intro d st s hsum hfr _ _ _ _ _ _ hmem
    refine ⟨trivial, validHistory_pure w _ _, by rw [memoryCost_iterate_zero],
      rfl, fun _ _ ↦ rfl, fun t ht1 ht2 ↦ hmem t ht1 (by omega)⟩
  | succ m ih =>
    intro d st s hsum hfr hj hcur_lo hcur_hi hcur_mh hbi hbv_mh hmem
    have hcur_pos : 1 ≤ st.cur := by omega
    have hmh_pos : 1 ≤ maskHeight b mask (i + d) := by
      have := maskHeight_ge b mask (i + d) (by omega); omega
    have hsafe : MicroJStepSafe w (⟨mask, rowBase⟩, st) s :=
      microJStepSafe_mk hcur_pos (hfit_2b.of_le (by omega)) (hfit_2b.of_le (by omega))
        (hfit_2b.of_le (by omega)) (hfit_row.of_le (by dsimp only; omega))
    let bit := (mask >>> st.j) &&& 1
    let cur' := if bit = 1 then st.cur + 1 else st.cur - 1
    let bestV' := if cur' < st.bestV then cur' else st.bestV
    let bestI' := if cur' < st.bestV then st.j + 1 else st.bestI
    have hcur'_mh : cur' + maskHeight b mask i = maskHeight b mask (i + d + 1) + b := by
      simp only [cur', bit, hj, maskHeight_succ]
      split_ifs <;> omega
    have hbi'_eq : bestI' = rmqMicroArgmin b mask i (d + 1) := by
      rw [rmqMicroArgmin_succ]; dsimp only [bestI']
      rw [← hbi, hj]
      by_cases hlt : cur' < st.bestV
      · have hlt2 : maskHeight b mask (i + d + 1) < maskHeight b mask st.bestI := by omega
        simp [hlt, hlt2]
      · have hlt2 : ¬ maskHeight b mask (i + d + 1) < maskHeight b mask st.bestI := by omega
        simp [hlt, hlt2]
    have hbi'_lt : bestI' < b := by
      rw [hbi'_eq]
      have := (rmqMicroArgmin_bounds b mask i (d + 1)).2; omega
    have hbv'_mh : bestV' + maskHeight b mask i = maskHeight b mask bestI' + b := by
      dsimp only [bestV', bestI']
      split_ifs with hlt
      · rw [hj]; exact hcur'_mh
      · exact hbv_mh
    obtain ⟨hvh1, hst1_raw, hres1_raw, hmc1⟩ :=
      microJStep_exec (w := w) (a := ⟨mask, rowBase⟩) (st := st) (s := s)
        (by dsimp only; omega) (hfit_2b.of_le (by change bestI' ≤ 2 * b; omega))
    have hst1 : (Memory.spec 0).clientState s (microJStep (⟨mask, rowBase⟩, st)) =
        ⟨Function.update s.mem (rowBase + st.j + 1) bestI', s.frontier⟩ := hst1_raw
    have hres1 : (Memory.spec 0).clientResult s (microJStep (⟨mask, rowBase⟩, st)) =
        ⟨st.j + 1, cur', bestV', bestI'⟩ := hres1_raw
    set s1 := (Memory.spec 0).clientState s (microJStep (⟨mask, rowBase⟩, st))
    obtain ⟨his', hvh', hmc', hfr', hframe', hmem'⟩ :=
      ih (d + 1) ⟨st.j + 1, cur', bestV', bestI'⟩ s1 (by omega)
        (by rw [hst1]; exact hfr) (by dsimp only; omega)
        (by dsimp only [cur']; split_ifs <;> omega)
        (by dsimp only [cur']; split_ifs <;> omega)
        (by dsimp only; rw [show i + (d + 1) = i + d + 1 by omega]; exact hcur'_mh)
        hbi'_eq hbv'_mh
        (fun t ht1 ht2 ↦ by
          rw [hst1]; dsimp only
          by_cases htl : t = i + d + 1
          · subst htl
            rw [show rowBase + (i + d + 1) = rowBase + st.j + 1 by omega, Function.update_self,
              hbi'_eq]
            congr 1; omega
          · rw [Function.update_of_ne (by omega)]
            exact hmem t ht1 (by omega))
    refine ⟨⟨hsafe, by rw [hres1]; exact his'⟩,
      validHistory_bind_step hvh1 (by rw [hres1]; exact hvh'), ?_, ?_, ?_, ?_⟩
    · rw [memoryCost_iterate_succ, hres1]
      change memoryCost (microJStep (⟨mask, rowBase⟩, st)) s +
        memoryCost (iterate microJStep ⟨mask, rowBase⟩ m _) s1 ≤ m + 1
      omega
    · rw [clientState_iterate_succ, hres1, hfr', hst1]
    · intro x hx
      rw [clientState_iterate_succ, hres1, hframe' x (by omega), hst1]
      dsimp only
      rw [Function.update_of_ne (by omega)]
    · intro t ht1 ht2
      rw [clientState_iterate_succ, hres1]
      exact hmem' t ht1 ht2

private lemma microI_loop_spec {w b mask maskBase : ℕ} (hb : 1 ≤ b)
    (hfit_end : Fits w (maskBase + b * b)) (hfit_2b : Fits w (2 * b)) :
    ∀ (rem i : ℕ) (s : Memory.State),
      i + rem = b →
      maskBase + b * b ≤ s.frontier →
      (∀ r < i, ∀ c < b, r ≤ c → s.mem (maskBase + r * b + c) = rmqMicroArgmin b mask r (c - r)) →
      let p := iterate microIStep ⟨b, mask, maskBase⟩ rem i
      iterationSafe microIStep MicroIStepSafe w ⟨b, mask, maskBase⟩ rem i s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ rem * b ∧
      iterationWork microIStep MicroIStepWork ⟨b, mask, maskBase⟩ rem i s ≤ rem * b ∧
      ((Memory.spec 0).clientState s p).frontier = s.frontier ∧
      (∀ x, x < maskBase + i * b ∨ maskBase + b * b ≤ x →
        ((Memory.spec 0).clientState s p).mem x = s.mem x) ∧
      (∀ r < b, ∀ c < b, r ≤ c →
        ((Memory.spec 0).clientState s p).mem (maskBase + r * b + c) =
          rmqMicroArgmin b mask r (c - r)) := by
  intro rem
  induction rem with
  | zero =>
    intro i s hsum hfr hmem
    refine ⟨trivial, validHistory_pure w _ _, by rw [memoryCost_iterate_zero]; exact Nat.zero_le _,
      by simp [iterationWork], rfl, fun _ _ ↦ rfl,
      fun r hr c hc hrc ↦ hmem r (by omega) c hc hrc⟩
  | succ m ih =>
    intro i s hsum hfr hmem
    have hi_lt : i < b := by omega
    have hrow_end : maskBase + i * b + b ≤ maskBase + b * b := by
      have : (i + 1) * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
      linarith
    let rowBase := maskBase + i * b
    let s0 : Memory.State := ⟨Function.update s.mem (rowBase + i) i, s.frontier⟩
    obtain ⟨hj_safe, hj_vh, hj_mc, hj_fr, hj_frame, hj_mem⟩ :=
      microJ_loop_spec (w := w) (b := b) (mask := mask) (rowBase := rowBase) (i := i)
        hb hi_lt (hfit_end.of_le hrow_end) hfit_2b
        (b - 1 - i) 0 ⟨i, b, b, i⟩ s0 (by omega) (by dsimp only [s0]; omega)
        rfl (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; rw [Nat.add_zero, Nat.add_comm])
        (by rw [rmqMicroArgmin_zero]) (by dsimp only; omega)
        (fun t ht1 ht2 ↦ by
          have hti : t = i := by omega
          subst hti; dsimp only [s0]; rw [Function.update_self, Nat.sub_self, rmqMicroArgmin_zero])
    have hsafe1 : MicroIStepSafe w (⟨b, mask, maskBase⟩, i) s :=
      microIStepSafe_mk hb hi_lt (hfit_2b.of_le (by omega)) (hfit_end.of_le hrow_end)
        (hfit_2b.of_le (by omega)) hj_safe
    obtain ⟨hvh1, hst1, hres1, hmc1_eq⟩ :=
      microIStep_exec (w := w) (a := ⟨b, mask, maskBase⟩) (i := i) (s := s)
        (by dsimp only; omega) (hfit_2b.of_le (by omega)) hj_vh
    have hmc1 : memoryCost (microIStep (⟨b, mask, maskBase⟩, i)) s ≤ b := by
      rw [hmc1_eq]; dsimp only [s0, rowBase] at hj_mc ⊢; omega
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = (Memory.spec 0).clientState s
        (microIStep (⟨b, mask, maskBase⟩, i)) := ⟨_, rfl⟩
    have hfr1 : s1.frontier = s.frontier := by rw [hs1_eq, hst1, hj_fr]
    have hframe1 : ∀ x, x < maskBase + i * b ∨ maskBase + (i + 1) * b ≤ x → s1.mem x = s.mem x := by
      intro x hx
      rw [hs1_eq, hst1, hj_frame x (hx.elim
        (fun h ↦ Or.inl (by dsimp only [rowBase]; omega))
        (fun h ↦ Or.inr (by dsimp only [rowBase]; rw [Nat.succ_mul] at h; omega)))]
      dsimp only [s0, rowBase]
      rw [Function.update_of_ne (by
        rcases hx with h | h
        · omega
        · rw [Nat.succ_mul] at h; omega)]
    obtain ⟨his', hvh', hmc', hwk', hfr', hframe', hmem'⟩ :=
      ih (i + 1) s1 (by omega) (by rw [hfr1]; exact hfr) (fun r hr c hc hrc ↦ by
        by_cases hri : r = i
        · subst hri; rw [hs1_eq, hst1]; exact hj_mem c hrc hc
        · have hrlt : r < i := by omega
          have haddr_lt : maskBase + r * b + c < maskBase + i * b := by
            have hrb : (r + 1) * b ≤ i * b := Nat.mul_le_mul_right b (by omega)
            rw [Nat.succ_mul] at hrb; omega
          rw [hframe1 _ (Or.inl haddr_lt)]
          exact hmem r hrlt c hc hrc)
    refine ⟨⟨hsafe1, by rw [hres1, ← hs1_eq]; exact his'⟩,
      validHistory_bind_step hvh1 (by rw [hres1, ← hs1_eq]; exact hvh'), ?_, ?_, ?_, ?_, ?_⟩
    · rw [memoryCost_iterate_succ, hres1, ← hs1_eq]
      calc _ ≤ b + m * b := Nat.add_le_add hmc1 hmc'
        _ = (m + 1) * b := by ring
    · simp only [iterationWork, hres1, ← hs1_eq]
      rw [microIStepWork_eq]; dsimp only
      have hb_step : (b - 1 - i) + 1 ≤ b := by omega
      calc _ ≤ b + m * b := by omega
        _ = (m + 1) * b := by ring
    · rw [clientState_iterate_succ, hres1, ← hs1_eq, hfr', hfr1]
    · intro x hx
      rw [clientState_iterate_succ, hres1, ← hs1_eq,
        hframe' x (hx.elim (fun h ↦ Or.inl (by rw [Nat.succ_mul]; omega)) Or.inr)]
      exact hframe1 x (hx.elim Or.inl (fun h ↦ Or.inr (by
        have : (i + 1) * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
        omega)))
    · intro r hr c hc hrc
      rw [clientState_iterate_succ, hres1, ← hs1_eq]
      exact hmem' r hr c hc hrc

public theorem microMask_loop_spec {w b bMicro : ℕ} (hb : 1 ≤ b)
    (hfit_end : Fits w (bMicro + 2 ^ (b - 1) * (b * b))) (hfit_2b : Fits w (2 * b))
    (hfit_nm : Fits w (2 ^ (b - 1))) :
    ∀ (rem mask : ℕ) (s : Memory.State),
      mask + rem = 2 ^ (b - 1) →
      bMicro + 2 ^ (b - 1) * (b * b) ≤ s.frontier →
      (∀ m < mask, ∀ r < b, ∀ c < b, r ≤ c →
        s.mem (bMicro + m * (b * b) + r * b + c) = rmqMicroArgmin b m r (c - r)) →
      let p := iterate microMaskStep ⟨b, b * b, bMicro⟩ rem mask
      iterationSafe microMaskStep MicroMaskStepSafe w ⟨b, b * b, bMicro⟩ rem mask s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ rem * (b * b) ∧
      iterationWork microMaskStep MicroMaskStepWork ⟨b, b * b, bMicro⟩ rem mask s ≤
        rem * (b * b + 1) ∧
      ((Memory.spec 0).clientState s p).frontier = s.frontier ∧
      (∀ x, x < bMicro + mask * (b * b) ∨ bMicro + 2 ^ (b - 1) * (b * b) ≤ x →
        ((Memory.spec 0).clientState s p).mem x = s.mem x) ∧
      (∀ m < 2 ^ (b - 1), ∀ r < b, ∀ c < b, r ≤ c →
        ((Memory.spec 0).clientState s p).mem (bMicro + m * (b * b) + r * b + c) =
          rmqMicroArgmin b m r (c - r)) := by
  intro rem
  induction rem with
  | zero =>
    intro mask s hsum hfr hmem
    refine ⟨trivial, validHistory_pure w _ _, by rw [memoryCost_iterate_zero]; exact Nat.zero_le _,
      by simp [iterationWork], rfl, fun _ _ ↦ rfl,
      fun m hm r hr c hc hrc ↦ hmem m (by omega) r hr c hc hrc⟩
  | succ k ih =>
    intro mask s hsum hfr hmem
    have hmask_end : bMicro + mask * (b * b) + b * b ≤ bMicro + 2 ^ (b - 1) * (b * b) := by
      have : (mask + 1) * (b * b) ≤ 2 ^ (b - 1) * (b * b) := Nat.mul_le_mul_right _ (by omega)
      linarith
    obtain ⟨hi_safe, hi_vh, hi_mc, hi_wk, hi_fr, hi_frame, hi_mem⟩ :=
      microI_loop_spec (w := w) (b := b) (mask := mask) (maskBase := bMicro + mask * (b * b))
        hb (hfit_end.of_le hmask_end) hfit_2b b 0 s (by omega) (by omega)
        (fun r hr ↦ by omega)
    have hsafe1 : MicroMaskStepSafe w (⟨b, b * b, bMicro⟩, mask) s :=
      microMaskStepSafe_mk (hfit_2b.of_le (by omega)) (hfit_nm.of_le (by omega))
        (hfit_end.of_le (by nlinarith)) hi_safe
    obtain ⟨hvh1, hst1, hres1, hmc1_eq⟩ :=
      microMaskStep_exec (w := w) (a := ⟨b, b * b, bMicro⟩) (mask := mask) (s := s) hi_vh
    have hmc1 : memoryCost (microMaskStep (⟨b, b * b, bMicro⟩, mask)) s ≤ b * b := by
      rw [hmc1_eq]; exact hi_mc
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = (Memory.spec 0).clientState s
        (microMaskStep (⟨b, b * b, bMicro⟩, mask)) := ⟨_, rfl⟩
    have hfr1 : s1.frontier = s.frontier := by rw [hs1_eq, hst1, hi_fr]
    have hframe1 : ∀ x, x < bMicro + mask * (b * b) ∨ bMicro + (mask + 1) * (b * b) ≤ x →
        s1.mem x = s.mem x := by
      intro x hx
      rw [hs1_eq, hst1]
      exact hi_frame x (hx.elim (fun h ↦ Or.inl (by omega)) (fun h ↦ Or.inr (by nlinarith)))
    obtain ⟨his', hvh', hmc', hwk', hfr', hframe', hmem'⟩ :=
      ih (mask + 1) s1 (by omega) (by rw [hfr1]; exact hfr) (fun m hm r hr c hc hrc ↦ by
        by_cases hmm : m = mask
        · subst hmm; rw [hs1_eq, hst1]; exact hi_mem r hr c hc hrc
        · have hmlt : m < mask := by omega
          have haddr_lt : bMicro + m * (b * b) + r * b + c < bMicro + mask * (b * b) := by
            have h1 : (m + 1) * (b * b) ≤ mask * (b * b) := Nat.mul_le_mul_right _ (by omega)
            have h2 : (r + 1) * b ≤ b * b := Nat.mul_le_mul_right b (by omega)
            nlinarith
          rw [hframe1 _ (Or.inl haddr_lt)]
          exact hmem m hmlt r hr c hc hrc)
    refine ⟨⟨hsafe1, by rw [hres1, ← hs1_eq]; exact his'⟩,
      validHistory_bind_step hvh1 (by rw [hres1, ← hs1_eq]; exact hvh'), ?_, ?_, ?_, ?_, ?_⟩
    · rw [memoryCost_iterate_succ, hres1, ← hs1_eq]
      calc _ ≤ b * b + k * (b * b) := Nat.add_le_add hmc1 hmc'
        _ = (k + 1) * (b * b) := by ring
    · simp only [iterationWork, hres1, ← hs1_eq]
      rw [microMaskStepWork_eq]; dsimp only
      calc _ ≤ (b * b + 1) + k * (b * b + 1) := by omega
        _ = (k + 1) * (b * b + 1) := by ring
    · rw [clientState_iterate_succ, hres1, ← hs1_eq, hfr', hfr1]
    · intro x hx
      rw [clientState_iterate_succ, hres1, ← hs1_eq,
        hframe' x (hx.elim (fun h ↦ Or.inl (by rw [Nat.succ_mul]; omega)) Or.inr)]
      exact hframe1 x (hx.elim Or.inl (fun h ↦ Or.inr (by
        have : (mask + 1) * (b * b) ≤ 2 ^ (b - 1) * (b * b) := Nat.mul_le_mul_right _ (by omega)
        omega)))
    · intro m hm r hr c hc hrc
      rw [clientState_iterate_succ, hres1, ← hs1_eq]
      exact hmem' m hm r hr c hc hrc

/-! ### Phase 4: Block Masks and Row 0 of Sparse Table -/

private lemma blockBit_loop_spec (inst : TreeInstance) {w bEdepth p : ℕ} (s : Memory.State)
    (hp_blk : p * rmqBlockSize inst.eulerLen < inst.eulerLen)
    (hfit_ed : Fits w (bEdepth + inst.eulerLen + rmqBlockSize inst.eulerLen))
    (hfit_nm : Fits w (2 ^ (rmqBlockSize inst.eulerLen - 1)))
    (hfr : bEdepth + inst.eulerLen ≤ s.frontier)
    (hed : ∀ k : Fin inst.eulerLen, s.mem (bEdepth + k.val) = inst.edepth k) :
    let b := rmqBlockSize inst.eulerLen
    let a : BlockBitArgs := ⟨inst.eulerLen, bEdepth, p * b⟩
    ∀ (rem t acc : ℕ),
      t + rem = b - 1 →
      acc < 2 ^ t →
      (∀ r < t, (acc >>> r) &&& 1 = rmqBlockBit inst.edepth p r) →
      let prog := iterate blockBitStep a rem (t, acc)
      iterationSafe blockBitStep BlockBitStepSafe w a rem (t, acc) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s ≤ 2 * rem ∧
      (Memory.spec 0).clientState s prog = s ∧
      (Memory.spec 0).clientResult s prog = (b - 1, rmqBlockMask inst.edepth p) := by
  dsimp only
  set b := rmqBlockSize inst.eulerLen with hb_def
  have hb : 1 ≤ b := rmqBlockSize_pos inst.eulerLen
  have hE : 1 ≤ inst.eulerLen := inst.eulerLen_pos
  have hb_le : b ≤ inst.eulerLen := rmqBlockSize_le inst.eulerLen hE
  intro rem
  induction rem with
  | zero =>
    intro t acc hsum hacc_lt hbits
    have ht_eq : t = b - 1 := by omega
    subst ht_eq
    have hmask_eq : acc = rmqBlockMask inst.edepth p :=
      eq_of_lt_two_pow_of_bits_eq hacc_lt (rmqBlockMask_lt inst.edepth p) fun r hr ↦ by
        rw [hbits r hr, rmqBlockMask_bit inst.edepth p r hr]
    refine ⟨trivial, validHistory_pure w _ _, by rw [memoryCost_iterate_zero], rfl, ?_⟩
    rw [← hmask_eq]; rfl
  | succ m ih =>
    intro t acc hsum hacc_lt hbits
    have ht_lt : t < b - 1 := by omega
    have hpow_le : 2 ^ (t + 1) ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_t_pos : 0 < 2 ^ t := Nat.two_pow_pos t
    have hacc_add_le : acc + (1 <<< t) ≤ 2 ^ (b - 1) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      have : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
      omega
    have hsafe1 : BlockBitStepSafe w (⟨inst.eulerLen, bEdepth, p * b⟩, (t, acc)) s := by
      refine blockBitStepSafe_mk (hfit_ed.of_le (by omega))
        (hfit_ed.of_le (by dsimp only; omega)) (hfit_ed.of_le (by dsimp only; omega))
        (fun hlt ↦ ?_) (hfit_ed.of_le (by omega)) (hfit_nm.of_le hacc_add_le)
      dsimp only at hlt ⊢
      rw [hed ⟨p * b + t, by omega⟩, inst.edepth_eq]
      set u := inst.euler ⟨p * b + t, by omega⟩
      have hdep_le : inst.T.vertexLength inst.s u + 1 ≤ inst.eulerLen := by
        have := inst.hn; have := inst.vertexLength_lt_n u; rw [inst.eulerLen_eq]; omega
      exact hfit_ed.of_le (by omega)
    have hbit_spec := add_bit_shiftLeft_spec hacc_lt (rmqBlockBit_le_one inst.edepth p t)
    have hmc1 : memoryCost (blockBitStep (⟨inst.eulerLen, bEdepth, p * b⟩, (t, acc))) s ≤ 2 :=
      blockBitStep_cost_le _ t acc s
    have hstep_comb :
        (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s
            (blockBitStep (⟨inst.eulerLen, bEdepth, p * b⟩, (t, acc)))) ∧
        (Memory.spec 0).clientState s
          (blockBitStep (⟨inst.eulerLen, bEdepth, p * b⟩, (t, acc))) = s ∧
        (Memory.spec 0).clientResult s
          (blockBitStep (⟨inst.eulerLen, bEdepth, p * b⟩, (t, acc))) =
          (t + 1, acc + (rmqBlockBit inst.edepth p t <<< t)) := by
      rw [rmqBlockBit_eq]; simp only [← hb_def]
      by_cases hlt : p * b + t + 1 < inst.eulerLen
      · simp only [hlt, ↓reduceDIte]
        exact blockBitStep_lt_exec (w := w) (a := ⟨inst.eulerLen, bEdepth, p * b⟩)
          hlt (hed ⟨p * b + t, by omega⟩) (hed ⟨p * b + t + 1, hlt⟩)
          (by dsimp only; omega) (by dsimp only; omega)
      · simp only [hlt, ↓reduceDIte]
        exact blockBitStep_ge_exec (w := w) (a := ⟨inst.eulerLen, bEdepth, p * b⟩) hlt
    obtain ⟨hvh1, hstep_st, hstep_res⟩ := hstep_comb
    obtain ⟨his', hvh', hmc', hst', hres'⟩ :=
      ih (t + 1) (acc + (rmqBlockBit inst.edepth p t <<< t)) (by omega) hbit_spec.1
        (fun r hr ↦ by
          by_cases hrt : r = t
          · subst hrt; exact hbit_spec.2.1
          · rw [hbit_spec.2.2 r (by omega)]; exact hbits r (by omega))
    refine ⟨⟨hsafe1, by rw [hstep_res, hstep_st]; exact his'⟩,
      validHistory_bind_step hvh1 (by rw [hstep_res, hstep_st]; exact hvh'), ?_, ?_, ?_⟩
    · rw [memoryCost_iterate_succ, hstep_res, hstep_st]; omega
    · rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hst'
    · rw [clientResult_iterate_succ, hstep_res, hstep_st]; exact hres'

/-- Invariant asserting that row `j` of the sparse table stores valid argmin Euler indices for
every interval `[i, i + 2^j)` of blocks. -/
@[expose] public def SparseRowValid (inst : TreeInstance) (bSparse : ℕ) (m : ℕ → ℕ)
    (j : ℕ) : Prop :=
  let b := rmqBlockSize inst.eulerLen
  let B := rmqNumBlocks inst.eulerLen
  ∀ i, i + 2 ^ j ≤ B →
    ∃ hc : m (bSparse + j * B + i) < inst.eulerLen,
      i * b ≤ m (bSparse + j * B + i) ∧
      m (bSparse + j * B + i) < (i + 2 ^ j) * b ∧
      ∀ t : Fin inst.eulerLen, i * b ≤ t.val → t.val < (i + 2 ^ j) * b →
        inst.edepth ⟨m (bSparse + j * B + i), hc⟩ ≤ inst.edepth t

public theorem blockInit_loop_spec (inst : TreeInstance) {w bEdepth bMask bMicro bSparse : ℕ}
    (hdisj_ms : bMask + rmqNumBlocks inst.eulerLen ≤ bSparse)
    (hdisj_sm : bSparse + rmqNumBlocks inst.eulerLen ≤ bMicro)
    (hdisj_em : bEdepth + inst.eulerLen ≤ bMask)
    (hfit_ed : Fits w (bEdepth + inst.eulerLen + rmqBlockSize inst.eulerLen))
    (hfit_end : Fits w (bMicro + 2 ^ (rmqBlockSize inst.eulerLen - 1) *
      (rmqBlockSize inst.eulerLen * rmqBlockSize inst.eulerLen))) :
    let E := inst.eulerLen
    let b := rmqBlockSize E
    let B := rmqNumBlocks E
    let a : BlockInitArgs := ⟨E, b, b * b, bEdepth, bMask, bMicro, bSparse⟩
    ∀ (rem p : ℕ) (s : Memory.State),
      p + rem = B →
      bMicro + 2 ^ (b - 1) * (b * b) ≤ s.frontier →
      (∀ k : Fin E, s.mem (bEdepth + k.val) = inst.edepth k) →
      (∀ m < 2 ^ (b - 1), ∀ r < b, ∀ c < b, r ≤ c →
        s.mem (bMicro + m * (b * b) + r * b + c) = rmqMicroArgmin b m r (c - r)) →
      (∀ q < p, s.mem (bMask + q) = rmqBlockMask inst.edepth q) →
      (∀ q < p, ∃ hc : s.mem (bSparse + q) < E,
        q * b ≤ s.mem (bSparse + q) ∧ s.mem (bSparse + q) < (q + 1) * b ∧
        ∀ t : Fin E, q * b ≤ t.val → t.val < (q + 1) * b →
          inst.edepth ⟨s.mem (bSparse + q), hc⟩ ≤ inst.edepth t) →
      let prog := iterate blockInitStep a rem p
      iterationSafe blockInitStep BlockInitStepSafe w a rem p s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s ≤ rem * (2 * b + 1) ∧
      iterationWork blockInitStep BlockInitStepWork a rem p s ≤ rem * b ∧
      ((Memory.spec 0).clientState s prog).frontier = s.frontier ∧
      (∀ x, (x < bMask + p ∨ bMask + B ≤ x) → (x < bSparse + p ∨ bSparse + B ≤ x) →
        ((Memory.spec 0).clientState s prog).mem x = s.mem x) ∧
      (∀ q < B, ((Memory.spec 0).clientState s prog).mem (bMask + q) =
        rmqBlockMask inst.edepth q) ∧
      SparseRowValid inst bSparse ((Memory.spec 0).clientState s prog).mem 0 := by
  dsimp only
  set E := inst.eulerLen with hE_def
  set b := rmqBlockSize E with hb_def
  set B := rmqNumBlocks E with hB_def
  have hb : 1 ≤ b := rmqBlockSize_pos E
  have hE : 1 ≤ E := inst.eulerLen_pos
  have hB : 1 ≤ B := rmqNumBlocks_pos E hE
  have hb_le : b ≤ E := rmqBlockSize_le E hE
  have hB_le : B ≤ E := rmqNumBlocks_le E hE
  have hnm_le : 2 ^ (b - 1) ≤ 2 ^ (b - 1) * (b * b) :=
    Nat.le_mul_of_pos_right _ (by nlinarith)
  have hfit_nm : Fits w (2 ^ (b - 1)) := hfit_end.of_le (by omega)
  intro rem
  induction rem with
  | zero =>
    intro p s hsum _ _ _ hmasks hrow0
    refine ⟨trivial, validHistory_pure w _ _, by rw [memoryCost_iterate_zero]; exact Nat.zero_le _,
      by simp [iterationWork], rfl, fun _ _ _ ↦ rfl, fun q hq ↦ hmasks q (by omega),
      fun i hi ↦ ?_⟩
    simp only [Nat.pow_zero, Nat.zero_mul, Nat.add_zero, ← hE_def, ← hb_def, ← hB_def] at hi ⊢
    exact hrow0 i (by omega)
  | succ k ih =>
    intro p s hsum hfr hed hmicro hmasks hrow0
    have hp_lt_B : p < B := by omega
    have hpb_lt_E : p * b < E := by
      have hdiv : B * b ≤ E + b - 1 := Nat.div_mul_le_self (E + b - 1) b
      have hmul : (p + 1) * b ≤ B * b := Nat.mul_le_mul_right b (by omega)
      have hsum_le : p * b + b ≤ E + b - 1 := by rw [Nat.succ_mul] at hmul; omega
      omega
    obtain ⟨hbit_safe, hbit_vh, hbit_mc, hbit_st, hbit_res⟩ :=
      blockBit_loop_spec inst s (by simpa only [← hE_def, ← hb_def] using hpb_lt_E)
        hfit_ed hfit_nm (by omega) hed
        (b - 1) 0 0 (by simp only [← hE_def, ← hb_def]; omega) (by simp) (fun _ hr ↦ by omega)
    simp only [← hE_def, ← hb_def] at hbit_safe hbit_vh hbit_mc hbit_st hbit_res
    let mask := rmqBlockMask inst.edepth p
    have hmask_lt : mask < 2 ^ (b - 1) := rmqBlockMask_lt inst.edepth p
    set lastOff := if p * b + (b - 1) < E then b - 1 else E - 1 - p * b with hlast_def
    have hlast_lt_b : lastOff < b := by dsimp only [lastOff]; split_ifs <;> omega
    have hlast_lt_E : p * b + lastOff < E := by dsimp only [lastOff]; split_ifs <;> omega
    have hmicro_addr : bMicro + mask * (b * b) + lastOff < bMicro + 2 ^ (b - 1) * (b * b) := by
      have h1 : (mask + 1) * (b * b) ≤ 2 ^ (b - 1) * (b * b) := Nat.mul_le_mul_right _ (by omega)
      have h2 : lastOff < b * b := lt_of_lt_of_le hlast_lt_b (Nat.le_mul_self b)
      rw [Nat.succ_mul] at h1; omega
    have hoff_eq : s.mem (bMicro + mask * (b * b) + lastOff) = rmqMicroArgmin b mask 0 lastOff := by
      have h := hmicro mask hmask_lt 0 (by omega) lastOff hlast_lt_b (Nat.zero_le _)
      simpa using h
    have hoff_le : rmqMicroArgmin b mask 0 lastOff ≤ lastOff := by
      have := (rmqMicroArgmin_bounds b mask 0 lastOff).2; omega
    have hcand_lt_E : p * b + rmqMicroArgmin b mask 0 lastOff < E := by omega
    have hcand_lt_blk : p * b + rmqMicroArgmin b mask 0 lastOff < (p + 1) * b := by
      rw [Nat.succ_mul]; omega
    have hcand_min : ∀ t : Fin E, p * b ≤ t.val → t.val < (p + 1) * b →
        inst.edepth ⟨p * b + rmqMicroArgmin b mask 0 lastOff, hcand_lt_E⟩ ≤ inst.edepth t := by
      intro t ht1 ht2
      have ht_lt_add : t.val < p * b + b := by rw [Nat.succ_mul] at ht2; omega
      have hdt_lt_b : t.val - p * b < b := by omega
      have hdt_le : t.val - p * b ≤ lastOff := by
        dsimp only [lastOff]; split_ifs <;> have := t.isLt <;> omega
      have hteq : t = ⟨p * b + (t.val - p * b), by omega⟩ := Fin.ext (by dsimp only; omega)
      have hle_arr := (array_le_iff_maskHeight_le inst.isPmOneArray_edepth p
        (i := rmqMicroArgmin b mask 0 lastOff) (j := t.val - p * b)
        (by rw [← hE_def, ← hb_def]; omega) (by rw [← hE_def, ← hb_def]; omega)
        (by rw [← hE_def, ← hb_def]; omega) (by rw [← hE_def, ← hb_def]; omega)).mpr
        (by
          simp only [← hE_def, ← hb_def]
          exact rmqMicroArgmin_isMin b mask 0 lastOff (t.val - p * b) (Nat.zero_le _) (by omega))
      rw [hteq]
      simpa only [← hE_def, ← hb_def] using hle_arr
    have hmask_addr_lt : bMask + p < bMicro + 2 ^ (b - 1) * (b * b) := by omega
    have hsp_addr_lt : bSparse + p < bMicro + 2 ^ (b - 1) * (b * b) := by omega
    dsimp only [mask] at hmicro_addr
    have hsafe1 : BlockInitStepSafe w (⟨E, b, b * b, bEdepth, bMask, bMicro, bSparse⟩, p) s :=
      blockInitStepSafe_mk (a := ⟨E, b, b * b, bEdepth, bMask, bMicro, bSparse⟩) (p := p)
        hbit_res hlast_def.symm hoff_eq hb hpb_lt_E (hfit_end.of_le (by omega))
        (hfit_ed.of_le (by dsimp only; omega)) (hfit_ed.of_le (by dsimp only; omega))
        (hfit_end.of_le (by dsimp only; omega)) (hfit_end.of_le (by dsimp only; omega))
        (hfit_end.of_le (by dsimp only; omega)) (hfit_ed.of_le (by dsimp only; omega))
        (hfit_end.of_le (by omega)) (by dsimp only; omega) hbit_safe hbit_st
    obtain ⟨hvh1, hst1, hres1, hmc1_eq⟩ :=
      blockInitStep_exec (w := w) (a := ⟨E, b, b * b, bEdepth, bMask, bMicro, bSparse⟩) (p := p)
        hbit_vh hbit_st hbit_res hlast_def.symm hoff_eq (by dsimp only; omega)
        (by dsimp only; omega) (hfit_nm.of_le (by omega)) (by dsimp only; omega)
        (by dsimp only; omega) (hfit_ed.of_le (by dsimp only; omega))
    have hmc1 : memoryCost
        (blockInitStep (⟨E, b, b * b, bEdepth, bMask, bMicro, bSparse⟩, p)) s ≤ 2 * b + 1 := by
      rw [hmc1_eq]; dsimp only at *; omega
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = (Memory.spec 0).clientState s
        (blockInitStep (⟨E, b, b * b, bEdepth, bMask, bMicro, bSparse⟩, p)) := ⟨_, rfl⟩
    obtain ⟨his', hvh', hmc', hwk', hfr', hframe', hmasks', hsp'⟩ :=
      ih (p + 1) s1 (by omega) (by rw [hs1_eq, hst1]; exact hfr)
        (fun j ↦ by
          rw [hs1_eq, hst1]; dsimp only
          have := j.isLt
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hed j)
        (fun m hm r hr c hc hrc ↦ by
          rw [hs1_eq, hst1]; dsimp only
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hmicro m hm r hr c hc hrc)
        (fun q hq ↦ by
          rw [hs1_eq, hst1]; dsimp only
          rw [Function.update_of_ne (by omega)]
          by_cases hqp : q = p
          · subst hqp; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hmasks q (by omega))
        (fun q hq ↦ by
          rw [hs1_eq, hst1]; dsimp only
          by_cases hqp : q = p
          · subst hqp
            rw [Function.update_self]
            exact ⟨hcand_lt_E, by omega, hcand_lt_blk, hcand_min⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hrow0 q (by omega))
    refine ⟨⟨hsafe1, by rw [hres1, ← hs1_eq]; exact his'⟩,
      validHistory_bind_step hvh1 (by rw [hres1, ← hs1_eq]; exact hvh'), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [memoryCost_iterate_succ, hres1, ← hs1_eq]
      calc _ ≤ (2 * b + 1) + k * (2 * b + 1) := Nat.add_le_add hmc1 hmc'
        _ = (k + 1) * (2 * b + 1) := by ring
    · simp only [iterationWork]
      rw [hres1, ← hs1_eq, blockInitStepWork_eq]; dsimp only
      calc _ ≤ b + k * b := by omega
        _ = (k + 1) * b := by ring
    · rw [clientState_iterate_succ, hres1, ← hs1_eq, hfr', hs1_eq, hst1]
    · intro x hx1 hx2
      rw [clientState_iterate_succ, hres1, ← hs1_eq, hframe' x (by omega) (by omega), hs1_eq, hst1]
      dsimp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · intro q hq
      rw [clientState_iterate_succ, hres1, ← hs1_eq]
      exact hmasks' q hq
    · rw [clientState_iterate_succ, hres1, ← hs1_eq]
      exact hsp'

/-! ### Phase 5: Sparse Table over Block Minima -/

private lemma sparseCol_loop_spec (inst : TreeInstance) {w bSparse bEdepth j : ℕ}
    (hdisj : bEdepth + inst.eulerLen ≤ bSparse)
    (hfit_sp : Fits w (bSparse + (j + 2) * rmqNumBlocks inst.eulerLen))
    (hfit_ed : Fits w (bEdepth + inst.eulerLen))
    (hpow_le : 2 ^ (j + 1) ≤ rmqNumBlocks inst.eulerLen) :
    let B := rmqNumBlocks inst.eulerLen
    let half := 1 <<< j
    let prevRow := bSparse + j * B
    let curRow := bSparse + (j + 1) * B
    let a : SparseColArgs := ⟨half, prevRow, curRow, bEdepth⟩
    ∀ (rem i : ℕ) (s : Memory.State),
      i + rem = B + 1 - 2 ^ (j + 1) →
      bSparse + (j + 2) * B ≤ s.frontier →
      (∀ k : Fin inst.eulerLen, s.mem (bEdepth + k.val) = inst.edepth k) →
      SparseRowValid inst bSparse s.mem j →
      (∀ q < i, ∃ hc : s.mem (curRow + q) < inst.eulerLen,
        q * rmqBlockSize inst.eulerLen ≤ s.mem (curRow + q) ∧
        s.mem (curRow + q) < (q + 2 ^ (j + 1)) * rmqBlockSize inst.eulerLen ∧
        ∀ t : Fin inst.eulerLen, q * rmqBlockSize inst.eulerLen ≤ t.val →
          t.val < (q + 2 ^ (j + 1)) * rmqBlockSize inst.eulerLen →
          inst.edepth ⟨s.mem (curRow + q), hc⟩ ≤ inst.edepth t) →
      let prog := iterate sparseColStep a rem i
      iterationSafe sparseColStep SparseColStepSafe w a rem i s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s ≤ 5 * rem ∧
      ((Memory.spec 0).clientState s prog).frontier = s.frontier ∧
      (∀ x, x < curRow + i ∨ curRow + B ≤ x →
        ((Memory.spec 0).clientState s prog).mem x = s.mem x) ∧
      SparseRowValid inst bSparse ((Memory.spec 0).clientState s prog).mem (j + 1) := by
  dsimp only
  set E := inst.eulerLen with hE_def
  set b := rmqBlockSize E with hb_def
  set B := rmqNumBlocks E with hB_def
  have hE : 1 ≤ E := inst.eulerLen_pos
  have hB : 1 ≤ B := rmqNumBlocks_pos E hE
  have hhalf_eq : 1 <<< j = 2 ^ j := by simp [Nat.shiftLeft_eq]
  have hpow_pos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hpow_succ : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
  intro rem
  induction rem with
  | zero =>
    intro i s hsum _ _ _ hcur
    refine ⟨trivial, validHistory_pure w _ _, by rw [memoryCost_iterate_zero],
      rfl, fun _ _ ↦ rfl, fun q hq ↦ ?_⟩
    simp only [← hE_def, ← hb_def, ← hB_def] at hq ⊢
    exact hcur q (by omega)
  | succ m ih =>
    intro i s hsum hfr hed hprev hcur
    have hi_le : i + 2 ^ (j + 1) ≤ B := by omega
    have hi1 : i + 2 ^ j ≤ B := by omega
    have hi2 : (i + 2 ^ j) + 2 ^ j ≤ B := by omega
    obtain ⟨hc1, hc1_lo, hc1_hi, hc1_min⟩ := hprev i hi1
    obtain ⟨hc2, hc2_lo, hc2_hi, hc2_min⟩ := hprev (i + 2 ^ j) hi2
    simp only [← hE_def, ← hb_def, ← hB_def] at hc1 hc1_lo hc1_hi hc1_min hc2 hc2_lo hc2_hi hc2_min
    set c1 := s.mem (bSparse + j * B + i)
    set c2 := s.mem (bSparse + j * B + (i + 2 ^ j))
    have hc2_addr : bSparse + j * B + i + (1 <<< j) = bSparse + j * B + (i + 2 ^ j) := by
      rw [hhalf_eq]; omega
    have hprev_lt_cur : bSparse + j * B + (i + 2 ^ j) < bSparse + (j + 1) * B := by nlinarith
    have hcur_lt_end : bSparse + (j + 1) * B + i < bSparse + (j + 2) * B := by nlinarith
    have hsafe1 : SparseColStepSafe w
        (⟨1 <<< j, bSparse + j * B, bSparse + (j + 1) * B, bEdepth⟩, i) s :=
      sparseColStepSafe_mk (a := ⟨1 <<< j, bSparse + j * B, bSparse + (j + 1) * B, bEdepth⟩)
        (i := i) rfl (congrArg s.mem hc2_addr)
        (hfit_sp.of_le (by omega)) (hfit_sp.of_le (by dsimp only; rw [hc2_addr]; omega))
        (hfit_ed.of_le (by dsimp only; omega)) (hfit_ed.of_le (by dsimp only; omega))
        (hfit_sp.of_le (by dsimp only; omega)) (hfit_sp.of_le (by nlinarith))
    let d1 := inst.edepth ⟨c1, hc1⟩
    let d2 := inst.edepth ⟨c2, hc2⟩
    let best := if d1 ≤ d2 then c1 else c2
    have hbest_lt : best < E := by dsimp only [best]; split_ifs <;> assumption
    have hbest_lo : i * b ≤ best := by
      dsimp only [best]; split_ifs
      · exact hc1_lo
      · have : i * b ≤ (i + 2 ^ j) * b := Nat.mul_le_mul_right b (by omega)
        omega
    have hbest_hi : best < (i + 2 ^ (j + 1)) * b := by
      dsimp only [best]; split_ifs
      · have : (i + 2 ^ j) * b ≤ (i + 2 ^ (j + 1)) * b := Nat.mul_le_mul_right b (by omega)
        omega
      · rw [show i + 2 ^ (j + 1) = i + 2 ^ j + 2 ^ j by omega]; exact hc2_hi
    have hbest_min : ∀ t : Fin E, i * b ≤ t.val → t.val < (i + 2 ^ (j + 1)) * b →
        inst.edepth ⟨best, hbest_lt⟩ ≤ inst.edepth t := by
      intro t ht1 ht2
      by_cases hmid : t.val < (i + 2 ^ j) * b
      · have h1 : inst.edepth ⟨c1, hc1⟩ ≤ inst.edepth t := hc1_min t ht1 hmid
        dsimp only [best, d1, d2] at *
        split_ifs with hle <;> omega
      · have h2 : inst.edepth ⟨c2, hc2⟩ ≤ inst.edepth t := hc2_min t (by omega) (by
          rw [show i + 2 ^ j + 2 ^ j = i + 2 ^ (j + 1) by omega]; exact ht2)
        dsimp only [best, d1, d2] at *
        split_ifs with hle <;> omega
    obtain ⟨hvh1, hst1, hres1, hmc1⟩ :=
      sparseColStep_exec (w := w) (a := ⟨1 <<< j, bSparse + j * B, bSparse + (j + 1) * B, bEdepth⟩)
        (i := i) rfl (congrArg s.mem hc2_addr) (hed ⟨c1, hc1⟩) (hed ⟨c2, hc2⟩)
        (by dsimp only; omega) (by dsimp only; rw [hc2_addr]; omega)
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        (hfit_ed.of_le (by change best ≤ bEdepth + inst.eulerLen; omega))
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = (Memory.spec 0).clientState s
        (sparseColStep (⟨1 <<< j, bSparse + j * B, bSparse + (j + 1) * B, bEdepth⟩, i)) := ⟨_, rfl⟩
    obtain ⟨his', hvh', hmc', hfr', hframe', hrow'⟩ :=
      ih (i + 1) s1 (by omega) (by rw [hs1_eq, hst1]; exact hfr)
        (fun k ↦ by
          rw [hs1_eq, hst1]; dsimp only
          have := k.isLt
          rw [Function.update_of_ne (by nlinarith)]
          exact hed k)
        (fun q hq ↦ by
          rw [hs1_eq, hst1]; dsimp only
          have hq_lt : q < B := by simp only [← hE_def, ← hB_def] at hq; omega
          have hne_addr : bSparse + j * B + q ≠ bSparse + (j + 1) * B + i := by
            rw [Nat.succ_mul]; omega
          rw [Function.update_of_ne (by simpa only [← hE_def, ← hB_def] using hne_addr)]
          exact hprev q hq)
        (fun q hq ↦ by
          rw [hs1_eq, hst1]; dsimp only
          by_cases hqi : q = i
          · subst hqi; rw [Function.update_self]
            exact ⟨hbest_lt, hbest_lo, hbest_hi, hbest_min⟩
          · rw [Function.update_of_ne (by omega)]; exact hcur q (by omega))
    refine ⟨⟨hsafe1, by rw [hres1, ← hs1_eq]; exact his'⟩,
      validHistory_bind_step hvh1 (by rw [hres1, ← hs1_eq]; exact hvh'), ?_, ?_, ?_, ?_⟩
    · rw [memoryCost_iterate_succ, hres1, ← hs1_eq]
      omega
    · rw [clientState_iterate_succ, hres1, ← hs1_eq, hfr', hs1_eq, hst1]
    · intro x hx
      rw [clientState_iterate_succ, hres1, ← hs1_eq, hframe' x (by omega), hs1_eq, hst1]
      dsimp only
      rw [Function.update_of_ne (by omega)]
    · rw [clientState_iterate_succ, hres1, ← hs1_eq]
      exact hrow'

public theorem sparseRow_loop_spec (inst : TreeInstance) {w bSparse bEdepth : ℕ}
    (hdisj : bEdepth + inst.eulerLen ≤ bSparse)
    (hfit_sp : Fits w (bSparse + rmqNumBlocks inst.eulerLen *
      (Nat.log 2 (rmqNumBlocks inst.eulerLen) + 1)))
    (hfit_ed : Fits w (bEdepth + inst.eulerLen)) :
    let B := rmqNumBlocks inst.eulerLen
    let maxLog := Nat.log 2 B
    let a : SparseRowArgs := ⟨B, bSparse, bEdepth⟩
    ∀ (rem j : ℕ) (s : Memory.State),
      j + rem = maxLog →
      bSparse + B * (maxLog + 1) ≤ s.frontier →
      (∀ k : Fin inst.eulerLen, s.mem (bEdepth + k.val) = inst.edepth k) →
      (∀ r ≤ j, SparseRowValid inst bSparse s.mem r) →
      let prog := iterate sparseRowStep a rem j
      iterationSafe sparseRowStep SparseRowStepSafe w a rem j s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s ≤ 5 * (rem * B) ∧
      iterationWork sparseRowStep SparseRowStepWork a rem j s ≤ rem * (B + 1) ∧
      ((Memory.spec 0).clientState s prog).frontier = s.frontier ∧
      (∀ x, x < bSparse + (j + 1) * B ∨ bSparse + B * (maxLog + 1) ≤ x →
        ((Memory.spec 0).clientState s prog).mem x = s.mem x) ∧
      (∀ r ≤ maxLog, SparseRowValid inst bSparse ((Memory.spec 0).clientState s prog).mem r) := by
  dsimp only
  set E := inst.eulerLen with hE_def
  set B := rmqNumBlocks E with hB_def
  set maxLog := Nat.log 2 B with hml_def
  have hE : 1 ≤ E := inst.eulerLen_pos
  have hB : 1 ≤ B := rmqNumBlocks_pos E hE
  intro rem
  induction rem with
  | zero =>
    intro j s hsum _ _ hrows
    refine ⟨trivial, validHistory_pure w _ _, by rw [memoryCost_iterate_zero]; exact Nat.zero_le _,
      by simp [iterationWork], rfl, fun _ _ ↦ rfl, fun r hr ↦ hrows r (by omega)⟩
  | succ k ih =>
    intro j s hsum hfr hed hrows
    have hj_lt : j < maxLog := by omega
    have hpow_le : 2 ^ (j + 1) ≤ B :=
      (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.pow_log_le_self 2 (by omega))
    have hhalf_eq : 1 <<< j = 2 ^ j := by simp [Nat.shiftLeft_eq]
    have hpow_succ : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
    have hrow_end : bSparse + (j + 2) * B ≤ bSparse + B * (maxLog + 1) := by
      have : (j + 2) * B ≤ (maxLog + 1) * B := Nat.mul_le_mul_right B (by omega)
      rw [Nat.mul_comm B (maxLog + 1)]; omega
    obtain ⟨hc_safe, hc_vh, hc_mc, hc_fr, hc_frame, hc_row⟩ :=
      sparseCol_loop_spec inst hdisj
        (hfit_sp.of_le (by simpa only [← hE_def, ← hB_def] using hrow_end))
        hfit_ed (by simpa only [← hE_def, ← hB_def] using hpow_le)
        (B + 1 - 2 ^ (j + 1)) 0 s (by simp only [← hE_def, ← hB_def]; omega)
        (by simp only [← hE_def, ← hB_def]; omega) hed (hrows j le_rfl) (fun _ hq ↦ by omega)
    simp only [← hE_def, ← hB_def] at hc_safe hc_vh hc_mc hc_fr hc_frame hc_row
    have hspan_eq : (1 <<< j) + (1 <<< j) = 2 ^ (j + 1) := by rw [hhalf_eq, hpow_succ]
    have hB1_le : B + 1 ≤ bSparse + B * (maxLog + 1) := by
      have : 2 * B ≤ (maxLog + 1) * B := Nat.mul_le_mul_right B (by omega)
      rw [Nat.mul_comm B (maxLog + 1)]; omega
    have hj1_le : j + 1 ≤ B * (maxLog + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ hB)
    have hsafe1 : SparseRowStepSafe w (⟨B, bSparse, bEdepth⟩, j) s :=
      sparseRowStepSafe_mk (a := ⟨B, bSparse, bEdepth⟩) (j := j) hspan_eq (by dsimp only; omega)
        (hfit_sp.of_le (by omega)) (hfit_sp.of_le (by omega)) (hfit_sp.of_le hB1_le)
        (hfit_sp.of_le (by
          dsimp only
          have : (j + 1) * B ≤ (j + 2) * B := Nat.mul_le_mul_right B (by omega)
          omega)) hc_safe
    obtain ⟨hvh1, hst1, hres1, hmc1_eq⟩ :=
      sparseRowStep_exec (w := w) (a := ⟨B, bSparse, bEdepth⟩) (j := j) hspan_eq hc_vh
    have hmc1 : memoryCost (sparseRowStep (⟨B, bSparse, bEdepth⟩, j)) s ≤ 5 * B := by
      rw [hmc1_eq]; dsimp only
      have : 0 < 2 ^ (j + 1) := Nat.two_pow_pos (j + 1)
      omega
    obtain ⟨s1, hs1_eq⟩ : ∃ s1, s1 = (Memory.spec 0).clientState s
        (sparseRowStep (⟨B, bSparse, bEdepth⟩, j)) := ⟨_, rfl⟩
    have hfr1 : s1.frontier = s.frontier := by rw [hs1_eq, hst1, hc_fr]
    have hframe1 : ∀ x, x < bSparse + (j + 1) * B ∨ bSparse + (j + 2) * B ≤ x →
        s1.mem x = s.mem x := by
      intro x hx
      rw [hs1_eq, hst1]
      exact hc_frame x (hx.elim (fun h ↦ Or.inl (by omega))
        (fun h ↦ Or.inr (by rw [show j + 2 = (j + 1) + 1 by omega, Nat.succ_mul] at h; omega)))
    obtain ⟨his', hvh', hmc', hwk', hfr', hframe', hrows'⟩ :=
      ih (j + 1) s1 (by omega) (by rw [hfr1]; exact hfr)
        (fun idx ↦ by
          have := idx.isLt
          rw [hframe1 _ (Or.inl (by omega))]
          exact hed idx)
        (fun r hr ↦ by
          by_cases hrj : r = j + 1
          · subst hrj; rw [hs1_eq, hst1]; exact hc_row
          · intro q hq
            have hq_lt : q < B := by
              simp only [← hE_def, ← hB_def] at hq
              have := Nat.two_pow_pos r; omega
            have hr_le : r ≤ j := by omega
            have haddr_lt : bSparse + r * B + q < bSparse + (j + 1) * B := by
              have hrb : (r + 1) * B ≤ (j + 1) * B := Nat.mul_le_mul_right B (by omega)
              rw [Nat.succ_mul] at hrb; omega
            rw [hframe1 _ (Or.inl (by simpa only [← hE_def, ← hB_def] using haddr_lt))]
            exact hrows r hr_le q hq)
    refine ⟨⟨hsafe1, by rw [hres1, ← hs1_eq]; exact his'⟩,
      validHistory_bind_step hvh1 (by rw [hres1, ← hs1_eq]; exact hvh'), ?_, ?_, ?_, ?_, ?_⟩
    · rw [memoryCost_iterate_succ, hres1, ← hs1_eq]
      calc _ ≤ 5 * B + 5 * (k * B) := Nat.add_le_add hmc1 hmc'
        _ = 5 * ((k + 1) * B) := by ring
    · simp only [iterationWork, hres1, ← hs1_eq]
      rw [sparseRowStepWork_eq]; dsimp only; rw [hspan_eq]
      have : 0 < 2 ^ (j + 1) := Nat.two_pow_pos (j + 1)
      have hcnt_le : B + 1 - 2 ^ (j + 1) + 1 ≤ B + 1 := by omega
      calc _ ≤ (B + 1) + k * (B + 1) := by omega
        _ = (k + 1) * (B + 1) := by ring
    · rw [clientState_iterate_succ, hres1, ← hs1_eq, hfr', hfr1]
    · intro x hx
      rw [clientState_iterate_succ, hres1, ← hs1_eq,
        hframe' x (hx.elim (fun h ↦ Or.inl (by
          have : (j + 1) * B ≤ (j + 1 + 1) * B := Nat.mul_le_mul_right B (by omega)
          omega)) Or.inr)]
      exact hframe1 x (hx.elim Or.inl (fun h ↦ Or.inr (by omega)))
    · intro r hr
      rw [clientState_iterate_succ, hres1, ← hs1_eq]
      exact hrows' r hr

end Papers.arxiv_2411_11049.BfcInternal
