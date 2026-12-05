module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Emanuele Viola, "Resilient
   functions: Optimized, simplified, and generalized", arXiv:2406.19467,
   https://arxiv.org/abs/2406.19467. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19467.BalancingCircuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computable Prefix Threshold Finder for Read-Once Tribes

Provides the computable `O(N)` bit-by-bit prefix threshold finder `findTribesThreshold` and its
exact correctness theorem `findTribesThreshold_spec` for `paddedTribesCircuit`, enabling a fully
computable explicit circuit in Theorem 4 (`thm:match-kkl`).
-/

public section

namespace Papers.arxiv_2406_19467

open Finset
open Cslib.Circuits
open Cslib.Circuits.Boolean
open scoped BigOperators

/-! ### Computable `O(n)` Bit-by-Bit Prefix Threshold Finder for Read-Once Tribes & Theorem 4 -/

/-- Exact count of Boolean strings `y : Fin N → Bool` extending a fixed prefix of length `t ≤ N`
on which the padded read-once `OR_{v'}-AND_{w'}` Tribes circuit evaluates to `false`.
Here `doneFail : Bool` records whether an already-completed tribe evaluated to `true`, and
`curAllOnes : Bool` records whether the already-fixed bits of the current partial tribe are all
`true`. Computed in `O(1)` integer arithmetic! -/
@[expose] def countTribesZeroExt (v' w' N t : ℕ) (doneFail curAllOnes : Bool) : ℕ :=
  if doneFail then 0
  else if t ≥ v' * w' then 2 ^ (N - t)
  else
    let tribeIdx := t / w'
    let bitIdx := t % w'
    let remCur := w' - bitIdx
    let curWays := if curAllOnes then 2 ^ remCur - 1 else 2 ^ remCur
    let remFull := v' - 1 - tribeIdx
    curWays * (2 ^ w' - 1) ^ remFull * 2 ^ (N - v' * w')

/-- Advance the read-once Tribes state `(doneFail, curAllOnes)` by one bit `b` at position `t`. -/
def stepTribesState (v' w' t : ℕ) (doneFail curAllOnes b : Bool) : Bool × Bool :=
  if t < v' * w' then
    let nextAllOnes := curAllOnes && b
    if t % w' + 1 = w' then
      (doneFail || nextAllOnes, true)
    else
      (doneFail, nextAllOnes)
  else
    (doneFail, curAllOnes)

/-- Run `stepTribesState` on the first `t` bits of `y : Fin N → Bool`. -/
def tribesStateAt (v' w' N : ℕ) (y : Fin N → Bool) : (t : ℕ) → t ≤ N → Bool × Bool
  | 0, _ => (false, true)
  | t + 1, ht =>
    let st := tribesStateAt v' w' N y t (by omega)
    stepTribesState v' w' t st.1 st.2 (y ⟨t, ht⟩)

/-- At prefix length `0`, `tribesStateAt` returns the initial state `(false, true)`. -/
@[simp] theorem tribesStateAt_zero (v' w' N : ℕ) (y : Fin N → Bool) :
    tribesStateAt v' w' N y 0 (Nat.zero_le N) = (false, true) := by rfl

/-- Padded read-once `OR_{v'}-AND_{w'}` circuit on `N ≥ v' * w'` bits (uses the first `v' * w'`
bits as `v'` consecutive tribes of width `w'`). -/
@[expose] def paddedTribesCircuit (v' w' N : ℕ) (h : v' * w' ≤ N) :
    Circuit Unbounded.signature N 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.or v') (id : Fin v' → Fin v')).comp
    (Circuit.pi fun j : Fin v' =>
      Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.and w')
        fun k : Fin w' => ⟨j.val * w' + k.val, by
          have hj : j.val + 1 ≤ v' := j.isLt
          have hk : k.val < w' := k.isLt
          nlinarith⟩)

/-- Evaluation of `paddedTribesCircuit v' w' N h`. -/
@[simp] theorem eval_paddedTribesCircuit {v' w' N : ℕ} (h : v' * w' ≤ N) (y : Fin N → Bool) :
    (paddedTribesCircuit v' w' N h).eval Unbounded.interpretation y 0 =
      decide (∃ j : Fin v', ∀ k : Fin w', y ⟨j.val * w' + k.val, by
        have hj : j.val + 1 ≤ v' := j.isLt
        have hk : k.val < w' := k.isLt
        nlinarith⟩ = true) := by
  simp [paddedTribesCircuit, Unbounded.interpretation_or, Unbounded.interpretation_and]

/-- `paddedTribesCircuit` has `andOrCost`-depth at most `2`. -/
theorem depthWith_paddedTribesCircuit_le {v' w' N : ℕ} (h : v' * w' ≤ N) :
    (paddedTribesCircuit v' w' N h).depthWith Unbounded.andOrCost ≤ 2 := by
  have h1 := Circuit.depthWith_oneGate Unbounded.andOrCost (σ := Unbounded.signature)
    (Unbounded.Op.or v') (id : Fin v' → Fin v')
  have h2 : (Circuit.pi fun j : Fin v' =>
      Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.and w')
        fun k : Fin w' => (⟨j.val * w' + k.val, by
          have hj : j.val + 1 ≤ v' := j.isLt
          have hk : k.val < w' := k.isLt
          nlinarith⟩ : Fin N)).depthWith Unbounded.andOrCost ≤ 1 :=
    Circuit.depthWith_pi_le (σ := Unbounded.signature) Unbounded.andOrCost _ fun _ => by
      simp only [Circuit.depthWith_oneGate, Unbounded.andOrCost_and, le_rfl]
  have hcomp := Circuit.depthWith_comp_le Unbounded.andOrCost
    (Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.or v') (id : Fin v' → Fin v'))
    (Circuit.pi fun j : Fin v' =>
      Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.and w')
        fun k : Fin w' => (⟨j.val * w' + k.val, by
          have hj : j.val + 1 ≤ v' := j.isLt
          have hk : k.val < w' := k.isLt
          nlinarith⟩ : Fin N))
  simp only [Unbounded.andOrCost_or] at h1
  unfold paddedTribesCircuit
  omega

/-- Size of `paddedTribesCircuit` is `v' + 1`. -/
@[simp] theorem size_paddedTribesCircuit {v' w' N : ℕ} (h : v' * w' ≤ N) :
    (paddedTribesCircuit v' w' N h).size = v' + 1 := by
  simp [paddedTribesCircuit]

/-- Value of `countTribesZeroExt` at prefix length `0` with initial state `(false, true)`. -/
theorem countTribesZeroExt_zero_eq {v' w' N : ℕ} (hv' : 1 ≤ v') (hw' : 1 ≤ w') :
    countTribesZeroExt v' w' N 0 false true = (2 ^ w' - 1) ^ v' * 2 ^ (N - v' * w') := by
  have hvw_pos : 0 < v' * w' := Nat.mul_pos hv' hw'
  have hnotge : ¬(0 ≥ v' * w') := by omega
  simp only [countTribesZeroExt, Bool.false_eq_true, ↓reduceIte, hnotge, Nat.zero_div, Nat.zero_mod,
    Nat.sub_zero]
  rw [← pow_succ', show v' - 1 + 1 = v' by omega]

/-- Splitting identity for `countTribesZeroExt`: the total number of zero-completions equals the sum
over setting the next bit `t` to `false` and to `true`. -/
theorem countTribesZeroExt_split {v' w' N t : ℕ} (hw' : 1 ≤ w') (ht : t < N)
    (doneFail curAllOnes : Bool) :
    countTribesZeroExt v' w' N t doneFail curAllOnes =
      let s0 := stepTribesState v' w' t doneFail curAllOnes false
      let s1 := stepTribesState v' w' t doneFail curAllOnes true
      countTribesZeroExt v' w' N (t + 1) s0.1 s0.2 +
        countTribesZeroExt v' w' N (t + 1) s1.1 s1.2 := by
  cases doneFail
  · by_cases htvw : t < v' * w'
    · have hnotge : ¬(t ≥ v' * w') := by omega
      simp only [countTribesZeroExt, Bool.false_eq_true, ↓reduceIte, hnotge, stepTribesState,
        htvw, Bool.and_false, Bool.and_true, Bool.false_or]
      by_cases hlast : t % w' + 1 = w'
      · -- Last bit of tribe `t / w'`
        have hrem1 : w' - t % w' = 1 := by omega
        have ht1_mul : t + 1 = (t / w' + 1) * w' := by
          have h1 : t = (t / w') * w' + t % w' := by
            rw [mul_comm]; exact (Nat.div_add_mod t w').symm
          calc t + 1 = (t / w') * w' + (t % w' + 1) := by omega
            _ = (t / w') * w' + w' := by rw [hlast]
            _ = (t / w' + 1) * w' := by ring
        have hdiv_succ : (t + 1) / w' = t / w' + 1 := by
          rw [ht1_mul, Nat.mul_div_cancel _ (by omega)]
        have hmod_succ : (t + 1) % w' = 0 := by
          rw [ht1_mul, Nat.mul_mod_left]
        have htribe_lt : t / w' < v' := (Nat.div_lt_iff_lt_mul (by omega)).mpr htvw
        by_cases hfull_end : t + 1 ≥ v' * w'
        · have hle_mul : (t / w' + 1) * w' ≤ v' * w' := Nat.mul_le_mul_right w' htribe_lt
          have hmul : (t / w' + 1) * w' = v' * w' := by omega
          have h_eq : t / w' + 1 = v' := Nat.eq_of_mul_eq_mul_right (by omega : 0 < w') hmul
          have htribe_last : t / w' = v' - 1 := Nat.eq_sub_of_add_eq h_eq
          have hNt : N - (t + 1) = N - v' * w' := by rw [ht1_mul, hmul]
          simp only [hlast, ↓reduceIte, hfull_end, hrem1, htribe_last, Nat.sub_self, pow_zero,
            mul_one, hNt, pow_one]
          cases curAllOnes
          · simp only [Bool.false_eq_true, ↓reduceIte]; ring
          · simp
        · have hrem_sub : v' - 1 - t / w' = (v' - 1 - (t / w' + 1)) + 1 := by
            have hmul_lt : (t / w' + 1) * w' < v' * w' := by omega
            have : t / w' + 1 < v' := (Nat.mul_lt_mul_right (by omega : 0 < w')).mp hmul_lt
            omega
          simp only [hlast, ↓reduceIte, hfull_end, hdiv_succ, hmod_succ, hrem1, Nat.sub_zero,
            pow_one]
          rw [hrem_sub, pow_succ']
          cases curAllOnes
          · simp only [Bool.false_eq_true, ↓reduceIte]; ring
          · simp
      · -- Not the last bit of tribe `t / w'`
        have hnotend : ¬(t + 1 ≥ v' * w') := by
          have h1 : t = (t / w') * w' + t % w' := by
            rw [mul_comm]; exact (Nat.div_add_mod t w').symm
          have htribe_lt : t / w' < v' := (Nat.div_lt_iff_lt_mul (by omega)).mpr htvw
          have hmod_lt : t % w' + 1 < w' := by have := Nat.mod_lt t (by omega : 0 < w'); omega
          nlinarith
        have hdiv_eq : (t + 1) / w' = t / w' := by
          have h1 : t = (t / w') * w' + t % w' := by
            rw [mul_comm]; exact (Nat.div_add_mod t w').symm
          have hmod_lt : t % w' + 1 < w' := by have := Nat.mod_lt t (by omega : 0 < w'); omega
          have h2 : t + 1 = (t % w' + 1) + w' * (t / w') := by linarith
          rw [h2, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hmod_lt, zero_add]
        have hmod_eq : (t + 1) % w' = t % w' + 1 := by
          have h1 : t = (t / w') * w' + t % w' := by
            rw [mul_comm]; exact (Nat.div_add_mod t w').symm
          have hmod_lt : t % w' + 1 < w' := by have := Nat.mod_lt t (by omega : 0 < w'); omega
          have h2 : t + 1 = (t % w' + 1) + w' * (t / w') := by linarith
          rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod_lt]
        have hrem_ge : 1 ≤ w' - (t % w' + 1) := by
          have := Nat.mod_lt t (by omega : 0 < w'); omega
        have hrem_eq : w' - t % w' = (w' - (t % w' + 1)) + 1 := by omega
        simp only [hlast, ↓reduceIte, hnotend, hdiv_eq, hmod_eq, hrem_eq, pow_succ']
        have h2pos : 1 ≤ 2 ^ (w' - (t % w' + 1)) := Nat.one_le_pow _ 2 (by norm_num)
        cases curAllOnes
        · simp only [Bool.false_eq_true, ↓reduceIte]; ring
        · simp only [Bool.false_eq_true, ↓reduceIte]
          zify [h2pos, show 1 ≤ 2 * 2 ^ (w' - (t % w' + 1)) by omega]
          ring
    · -- Padding bit `t ≥ v' * w'`
      have hge1 : t ≥ v' * w' := by omega
      have hge2 : t + 1 ≥ v' * w' := by omega
      simp only [countTribesZeroExt, Bool.false_eq_true, ↓reduceIte, hge1, hge2, stepTribesState,
        htvw]
      have hsub : N - t = (N - (t + 1)) + 1 := by omega
      rw [hsub, pow_succ']; ring
  · -- `doneFail = true`: stays `true` in all branches, `0 = 0 + 0`
    by_cases htvw : t < v' * w' <;> by_cases hlast : t % w' + 1 = w' <;>
      simp [countTribesZeroExt, stepTribesState, htvw, hlast]

/-- Invariant of `tribesStateAt`: at step `t ≤ N`, `st.1 = true` iff some completed tribe
`j < t / w'` (and `j < v'`) is all-`true`, and when `t < v' * w'`, `st.2 = true` iff all fixed bits
`k < t % w'` of tribe `t / w'` are `true`. -/
private theorem tribesStateAt_spec {v' w' N : ℕ} (hw' : 1 ≤ w') (hvw : v' * w' ≤ N)
    (y : Fin N → Bool) (t : ℕ) (ht : t ≤ N) :
    let st := tribesStateAt v' w' N y t ht
    (st.1 = true ↔ ∃ j : Fin v', (j.val + 1) * w' ≤ t ∧
      ∀ k : Fin w', y ⟨j.val * w' + k.val, by have := j.isLt; have := k.isLt; nlinarith⟩ = true) ∧
    (∀ (htvw : t < v' * w'), st.2 = true ↔ ∀ k : Fin w', k.val < t % w' →
      y ⟨(t / w') * w' + k.val, by
        have : t / w' < v' := (Nat.div_lt_iff_lt_mul (by omega)).mpr htvw
        have := k.isLt; nlinarith⟩ = true) := by
  induction t with
  | zero =>
    simp only [tribesStateAt, Bool.false_eq_true, false_iff, not_exists, not_and, true_iff]
    refine ⟨fun j hj => ?_, fun _ k hk => by simp at hk⟩
    have : 1 ≤ (j.val + 1) * w' := Nat.mul_pos (Nat.succ_pos _) hw'
    omega
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    dsimp only [tribesStateAt, stepTribesState]
    by_cases htvw : t < v' * w'
    · simp only [htvw, ↓reduceIte]
      have ih2' := ih2 htvw
      by_cases hlast : t % w' + 1 = w'
      · simp only [hlast, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, true_iff]
        have ht1_mul : t + 1 = (t / w' + 1) * w' := by
          have h1 : t = (t / w') * w' + t % w' := by
            rw [mul_comm]; exact (Nat.div_add_mod t w').symm
          calc t + 1 = (t / w') * w' + (t % w' + 1) := by omega
            _ = (t / w') * w' + w' := by rw [hlast]
            _ = (t / w' + 1) * w' := by ring
        have hdiv_succ : (t + 1) / w' = t / w' + 1 := by
          rw [ht1_mul, Nat.mul_div_cancel _ (by omega)]
        have hmod_succ : (t + 1) % w' = 0 := by
          rw [ht1_mul, Nat.mul_mod_left]
        have htribe_lt : t / w' < v' := (Nat.div_lt_iff_lt_mul (by omega)).mpr htvw
        have ht_eq : (t / w') * w' + t % w' = t := by
          rw [mul_comm]; exact Nat.div_add_mod t w'
        constructor
        · constructor
          · rintro (hprev | ⟨hcur, hyt⟩)
            · obtain ⟨j, hjle, hjall⟩ := ih1.mp hprev
              exact ⟨j, by omega, hjall⟩
            · refine ⟨⟨t / w', htribe_lt⟩, ?_, ?_⟩
              · dsimp only; omega
              · intro k
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : k.val < t % w' + 1)) with
                  hklt | hkeq
                · exact ih2'.mp hcur k hklt
                · convert hyt using 2; ext; dsimp only; omega
          · rintro ⟨j, hjle, hjall⟩
            rcases Nat.lt_or_eq_of_le (show j.val ≤ t / w' by
              have : (j.val + 1) * w' ≤ (t / w' + 1) * w' := by omega
              have := Nat.le_of_mul_le_mul_right this (by omega : 0 < w')
              omega) with hjlt | hjeq
            · left
              refine ih1.mpr ⟨j, ?_, hjall⟩
              have : (j.val + 1) * w' ≤ (t / w') * w' := Nat.mul_le_mul_right w' (by omega)
              omega
            · right
              refine ⟨ih2'.mpr fun k hk => ?_, ?_⟩
              · convert hjall k using 2; ext; dsimp only; rw [hjeq]
              · convert hjall ⟨t % w', by omega⟩ using 2
                ext; dsimp only; rw [hjeq]; exact ht_eq.symm
        · intro _ k hk; rw [hmod_succ] at hk; omega
      · simp only [hlast, ↓reduceIte, Bool.and_eq_true]
        have hmod_lt : t % w' + 1 < w' := by have := Nat.mod_lt t (by omega : 0 < w'); omega
        have ht_eq : (t / w') * w' + t % w' = t := by
          rw [mul_comm]; exact Nat.div_add_mod t w'
        have hdiv_eq : (t + 1) / w' = t / w' := by
          have h2 : t + 1 = (t % w' + 1) + w' * (t / w') := by linarith
          rw [h2, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hmod_lt, zero_add]
        have hmod_eq : (t + 1) % w' = t % w' + 1 := by
          have h2 : t + 1 = (t % w' + 1) + w' * (t / w') := by linarith
          rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod_lt]
        constructor
        · rw [ih1]
          refine exists_congr fun j => and_congr_left fun _ => ?_
          constructor
          · intro h; omega
          · intro h
            have hle : j.val + 1 ≤ t / w' := by
              by_contra hgt
              have hge : t / w' + 1 ≤ j.val + 1 := by omega
              have : (t / w' + 1) * w' ≤ (j.val + 1) * w' := Nat.mul_le_mul_right w' hge
              nlinarith
            have : (j.val + 1) * w' ≤ (t / w') * w' := Nat.mul_le_mul_right w' hle
            omega
        · intro _
          rw [hmod_eq, ih2']
          constructor
          · rintro ⟨hprev, hyt⟩ k hk
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hklt | hkeq
            · convert hprev k hklt using 2; ext; dsimp only; rw [hdiv_eq]
            · convert hyt using 2; ext; dsimp only; rw [hdiv_eq]; omega
          · intro hall
            refine ⟨fun k hk => ?_, ?_⟩
            · convert hall k (by omega) using 2; ext; dsimp only; rw [hdiv_eq]
            · convert hall ⟨t % w', by omega⟩ (by dsimp only; omega) using 2
              ext; dsimp only; rw [hdiv_eq]; exact ht_eq.symm
    · simp only [htvw, ↓reduceIte]
      constructor
      · rw [ih1]
        refine exists_congr fun j => and_congr_left fun _ => ?_
        have hj : (j.val + 1) * w' ≤ v' * w' := Nat.mul_le_mul_right w' j.isLt
        omega
      · intro h; omega

/-- Exact prefix-extension count theorem: for any fixed prefix of length `t ≤ N` matching `p`,
the number of `y : Fin N → Bool` agreeing with `p` on `< t` and satisfying
`paddedTribesCircuit v' w' N h y = false` equals `countTribesZeroExt v' w' N t st.1 st.2`. -/
theorem card_tribesZero_prefix {v' w' N : ℕ} (hw' : 1 ≤ w') (hvw : v' * w' ≤ N)
    (p : Fin N → Bool) (t : ℕ) (ht : t ≤ N) :
    #(Finset.univ.filter fun y : Fin N → Bool =>
        (∀ i : Fin N, i.val < t → y i = p i) ∧
        (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false) =
      countTribesZeroExt v' w' N t (tribesStateAt v' w' N p t ht).1
        (tribesStateAt v' w' N p t ht).2 := by
  -- Backward induction on `d = N - t`
  suffices ∀ d : ℕ, ∀ t : ℕ, (ht : t ≤ N) → N - t = d → ∀ p : Fin N → Bool,
      #(Finset.univ.filter fun y : Fin N → Bool =>
          (∀ i : Fin N, i.val < t → y i = p i) ∧
          (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false) =
        countTribesZeroExt v' w' N t (tribesStateAt v' w' N p t ht).1
          (tribesStateAt v' w' N p t ht).2 by
    exact this (N - t) t ht rfl p
  intro d
  induction d with
  | zero =>
    intro t ht hNt p
    have htN : t = N := by omega
    subst t
    have hst := (tribesStateAt_spec hw' hvw p N le_rfl).1
    have hiff : ∀ y : Fin N → Bool,
        ((∀ i : Fin N, i.val < N → y i = p i) ∧
          (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false) ↔
        (y = p ∧ (tribesStateAt v' w' N p N le_rfl).1 = false) := by
      intro y
      have hy_eq : (∀ i : Fin N, i.val < N → y i = p i) ↔ y = p :=
        ⟨fun h => funext fun i => h i i.isLt, fun h i _ => congrFun h i⟩
      rw [hy_eq]
      refine and_congr_right fun h => ?_
      subst h
      simp only [eval_paddedTribesCircuit, Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
      rw [hst]
      refine not_congr (exists_congr fun j => ?_)
      have hj : (j.val + 1) * w' ≤ N := (Nat.mul_le_mul_right w' j.isLt).trans hvw
      simp [hj]
    have hfilt : (Finset.univ.filter fun y : Fin N → Bool =>
        (∀ i : Fin N, i.val < N → y i = p i) ∧
        (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false) =
        if (tribesStateAt v' w' N p N le_rfl).1 = false then {p} else ∅ := by
      ext y; simp only [mem_filter, mem_univ, true_and, hiff y]
      cases (tribesStateAt v' w' N p N le_rfl).1 <;> simp
    rw [hfilt]
    cases hfail : (tribesStateAt v' w' N p N le_rfl).1
    · simp [countTribesZeroExt, hvw]
    · simp [countTribesZeroExt]
  | succ d ih =>
    intro t ht hNt p
    have ht_lt : t < N := by omega
    let p0 : Fin N → Bool := Function.update p ⟨t, ht_lt⟩ false
    let p1 : Fin N → Bool := Function.update p ⟨t, ht_lt⟩ true
    have hst_agree : ∀ q : Fin N → Bool, (∀ i : Fin N, i.val < t → q i = p i) →
        tribesStateAt v' w' N q t ht = tribesStateAt v' w' N p t ht := by
      intro q hq
      clear ih hNt ht_lt p0 p1
      induction t with
      | zero => rfl
      | succ t' iht' =>
        simp only [tribesStateAt]
        rw [iht' (by omega) (fun i hi => hq i (by omega)), hq ⟨t', ht⟩ (by dsimp only; omega)]
    have hne_t : ∀ i : Fin N, i.val < t → i ≠ ⟨t, ht_lt⟩ := fun i hi h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hst0 : tribesStateAt v' w' N p0 (t + 1) (by omega) =
        stepTribesState v' w' t (tribesStateAt v' w' N p t ht).1
          (tribesStateAt v' w' N p t ht).2 false := by
      simp only [tribesStateAt]
      rw [hst_agree p0 (fun i hi => Function.update_of_ne (hne_t i hi) _ _)]
      simp [p0]
    have hst1 : tribesStateAt v' w' N p1 (t + 1) (by omega) =
        stepTribesState v' w' t (tribesStateAt v' w' N p t ht).1
          (tribesStateAt v' w' N p t ht).2 true := by
      simp only [tribesStateAt]
      rw [hst_agree p1 (fun i hi => Function.update_of_ne (hne_t i hi) _ _)]
      simp [p1]
    set S := Finset.univ.filter fun y : Fin N → Bool =>
      (∀ i : Fin N, i.val < t → y i = p i) ∧
      (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false
    set S0 := Finset.univ.filter fun y : Fin N → Bool =>
      (∀ i : Fin N, i.val < t + 1 → y i = p0 i) ∧
      (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false
    set S1 := Finset.univ.filter fun y : Fin N → Bool =>
      (∀ i : Fin N, i.val < t + 1 → y i = p1 i) ∧
      (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false
    have hunion : S = S0 ∪ S1 := by
      ext y
      simp only [S, S0, S1, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hpref, hzero⟩
        cases hy : y ⟨t, ht_lt⟩
        · left
          refine ⟨fun i hi => ?_, hzero⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
          · rw [hpref i hlt]
            exact (Function.update_of_ne (hne_t i hlt) _ _).symm
          · have hi_eq : i = ⟨t, ht_lt⟩ := Fin.ext heq
            subst hi_eq; simp [p0, hy]
        · right
          refine ⟨fun i hi => ?_, hzero⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
          · rw [hpref i hlt]
            exact (Function.update_of_ne (hne_t i hlt) _ _).symm
          · have hi_eq : i = ⟨t, ht_lt⟩ := Fin.ext heq
            subst hi_eq; simp [p1, hy]
      · rintro (⟨hpref, hzero⟩ | ⟨hpref, hzero⟩)
        · refine ⟨fun i hi => ?_, hzero⟩
          have h := hpref i (by omega)
          dsimp only [p0] at h
          rwa [Function.update_of_ne (hne_t i hi)] at h
        · refine ⟨fun i hi => ?_, hzero⟩
          have h := hpref i (by omega)
          dsimp only [p1] at h
          rwa [Function.update_of_ne (hne_t i hi)] at h
    have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun y h0 h1 => by
      have hp0 := (Finset.mem_filter.mp h0).2.1 ⟨t, ht_lt⟩ (by dsimp only; omega)
      have hp1 := (Finset.mem_filter.mp h1).2.1 ⟨t, ht_lt⟩ (by dsimp only; omega)
      simp only [p0, p1, Function.update_self] at hp0 hp1
      rw [hp0] at hp1; exact absurd hp1 (by decide)
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      ih (t + 1) (by omega) (by omega) p0, ih (t + 1) (by omega) (by omega) p1,
      hst0, hst1, countTribesZeroExt_split hw' ht_lt]

/-- Computable `O(N)` bit-by-bit prefix threshold finder for read-once Tribes: given `r` strictly
less than the total number of zero-inputs of `paddedTribesCircuit v' w' N hvw`, computes
`m < 2^N` in `N` steps such that `#{y | C₂(y) = 0 ∧ bitsToNat y < m} = r`. -/
@[expose] def findTribesThresholdAux (v' w' N : ℕ) : (t : ℕ) → Bool → Bool → ℕ → ℕ → ℕ
  | t, doneFail, curAllOnes, acc, rem =>
    if _ : t < N then
      let s0 := stepTribesState v' w' t doneFail curAllOnes false
      let c0 := countTribesZeroExt v' w' N (t + 1) s0.1 s0.2
      if rem < c0 then
        findTribesThresholdAux v' w' N (t + 1) s0.1 s0.2 (2 * acc) rem
      else
        let s1 := stepTribesState v' w' t doneFail curAllOnes true
        findTribesThresholdAux v' w' N (t + 1) s1.1 s1.2 (2 * acc + 1) (rem - c0)
    else
      acc
termination_by t _ _ _ _ => N - t

/-- Top-level computable `O(N)` threshold finder `findTribesThreshold v' w' N r`. -/
@[expose] def findTribesThreshold (v' w' N r : ℕ) : ℕ :=
  findTribesThresholdAux v' w' N 0 false true 0 r

/-- Exact correctness of `findTribesThreshold`: for every `r < (2^w' - 1)^v' * 2^(N - v'*w')`,
the returned `m = findTribesThreshold v' w' N r` satisfies `m < 2^N` and
`#{y | C₂(y) = 0 ∧ bitsToNat y < m} = r`. -/
theorem findTribesThreshold_spec {v' w' N r : ℕ} (hw' : 1 ≤ w') (hvw : v' * w' ≤ N)
    (hr : r < countTribesZeroExt v' w' N 0 false true) :
    findTribesThreshold v' w' N r < 2 ^ N ∧
      #(Finset.univ.filter fun y : Fin N → Bool =>
        (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false ∧
        bitsToNat y < findTribesThreshold v' w' N r) = r := by
  -- Prove the general prefix invariant by backward induction on `d = N - t`
  suffices hgen : ∀ d : ℕ, ∀ (t : ℕ) (ht : t ≤ N), N - t = d →
      ∀ (p : Fin N → Bool) (acc rem : ℕ),
        acc = (bitsToNat p) / 2 ^ (N - t) →
        rem < countTribesZeroExt v' w' N t (tribesStateAt v' w' N p t ht).1
          (tribesStateAt v' w' N p t ht).2 →
        let m := findTribesThresholdAux v' w' N t (tribesStateAt v' w' N p t ht).1
          (tribesStateAt v' w' N p t ht).2 acc rem
        acc * 2 ^ (N - t) ≤ m ∧ m < (acc + 1) * 2 ^ (N - t) ∧
          #(Finset.univ.filter fun y : Fin N → Bool =>
            (∀ i : Fin N, i.val < t → y i = p i) ∧
            (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false ∧
            bitsToNat y < m) = rem by
    have h0 := hgen N 0 (Nat.zero_le N) (Nat.sub_zero N) (fun _ => false) 0 r
      (by simp [bitsToNat_const_false]) (by simpa [tribesStateAt] using hr)
    refine ⟨by simpa [findTribesThreshold, tribesStateAt] using h0.2.1, ?_⟩
    have heq := h0.2.2
    simp only [findTribesThreshold, tribesStateAt, Nat.not_lt_zero, false_implies, implies_true,
      true_and] at heq ⊢
    exact heq
  intro d
  induction d with
  | zero =>
    intro t ht hNt p acc rem hacc hrem
    have htN : t = N := by omega
    subst t
    have hm : findTribesThresholdAux v' w' N N (tribesStateAt v' w' N p N le_rfl).1
        (tribesStateAt v' w' N p N le_rfl).2 acc rem = acc := by
      unfold findTribesThresholdAux; simp
    have hc_le1 : countTribesZeroExt v' w' N N (tribesStateAt v' w' N p N le_rfl).1
        (tribesStateAt v' w' N p N le_rfl).2 ≤ 1 := by
      unfold countTribesZeroExt; split_ifs <;> simp
    have hrem0 : rem = 0 := by omega
    rw [hm, hrem0, Nat.sub_self, pow_zero, mul_one, mul_one]
    refine ⟨le_rfl, Nat.lt_succ_self _, ?_⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ ⟨hpref, _, hlt⟩
    have hyp : y = p := funext fun i => hpref i i.isLt
    subst hyp
    rw [Nat.sub_self, pow_zero, Nat.div_one] at hacc
    omega
  | succ d ih =>
    intro t ht hNt p acc rem hacc hrem
    have ht_lt : t < N := by omega
    set st := tribesStateAt v' w' N p t ht
    let p0 : Fin N → Bool := Function.update p ⟨t, ht_lt⟩ false
    let p1 : Fin N → Bool := Function.update p ⟨t, ht_lt⟩ true
    have hst_agree : ∀ q : Fin N → Bool, (∀ i : Fin N, i.val < t → q i = p i) →
        tribesStateAt v' w' N q t ht = st := by
      intro q hq
      clear ih hNt ht_lt p0 p1 hacc hrem
      induction t with
      | zero => rfl
      | succ t' iht' =>
        simp only [st, tribesStateAt]
        rw [iht' (by omega) (fun i hi => hq i (by omega)), hq ⟨t', ht⟩ (by dsimp only; omega)]
    have hne_t : ∀ i : Fin N, i.val < t → i ≠ ⟨t, ht_lt⟩ := fun i hi h => by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hst0 : tribesStateAt v' w' N p0 (t + 1) (by omega) =
        stepTribesState v' w' t st.1 st.2 false := by
      simp only [tribesStateAt]
      rw [hst_agree p0 (fun i hi => Function.update_of_ne (hne_t i hi) _ _)]
      simp [p0]
    have hst1 : tribesStateAt v' w' N p1 (t + 1) (by omega) =
        stepTribesState v' w' t st.1 st.2 true := by
      simp only [tribesStateAt]
      rw [hst_agree p1 (fun i hi => Function.update_of_ne (hne_t i hi) _ _)]
      simp [p1]
    -- Prefix-division identity: for any `q : Fin N → Bool` agreeing with `p` on `< t`,
    -- `bitsToNat q / 2 ^ (N - (t + 1)) = 2 * acc + (q ⟨t, ht_lt⟩).toNat`.
    have hdiv_step : ∀ q : Fin N → Bool, (∀ i : Fin N, i.val < t → q i = p i) →
        bitsToNat q / 2 ^ (N - (t + 1)) = 2 * acc + (q ⟨t, ht_lt⟩).toNat := by
      intro q hq
      have hprefix_div : bitsToNat q / 2 ^ (N - t) = acc := by
        rw [hacc]
        have hsplit : ∀ z : Fin N → Bool,
            bitsToNat z =
              (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < t),
                (z i).toNat * 2 ^ (N - 1 - i.val)) +
              (∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬i.val < t),
                (z i).toNat * 2 ^ (N - 1 - i.val)) := fun z =>
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        have htail_lt : ∀ z : Fin N → Bool,
            (∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬i.val < t),
              (z i).toNat * 2 ^ (N - 1 - i.val)) < 2 ^ (N - t) := by
          intro z
          calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬i.val < t), 2 ^ (N - 1 - i.val) :=
                Finset.sum_le_sum fun i _ => by cases z i <;> simp
            _ = ∑ k ∈ Finset.range (N - t), 2 ^ k := by
                refine Finset.sum_nbij (fun i => N - 1 - i.val) ?_ ?_ ?_ ?_
                · intro i hi
                  simp only [mem_filter, mem_univ, true_and, mem_range] at hi ⊢; omega
                · intro i1 hi1 i2 hi2 h; dsimp only at h; ext; omega
                · intro k hk; simp only [Finset.mem_coe, mem_range] at hk
                  refine ⟨⟨N - 1 - k, by omega⟩,
                    by simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]; omega,
                    by dsimp only; omega⟩
                · intro _ _; rfl
            _ < 2 ^ (N - t) := by
                have hsum2 : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k + 1 = 2 ^ m := by
                  intro m; induction m with
                  | zero => simp
                  | succ m ihm => rw [Finset.sum_range_succ, pow_succ']; omega
                have := hsum2 (N - t)
                omega
        have hhead_mul : ∀ z : Fin N → Bool,
            ∃ H : ℕ, (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < t),
              (z i).toNat * 2 ^ (N - 1 - i.val)) = H * 2 ^ (N - t) := by
          intro z
          refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < t),
            (z i).toNat * 2 ^ (t - 1 - i.val), ?_⟩
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hilt : i.val < t := (Finset.mem_filter.mp hi).2
          rw [mul_assoc, ← pow_add, show (t - 1 - i.val) + (N - t) = N - 1 - i.val by omega]
        have hhead_eq :
            (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < t),
              (q i).toNat * 2 ^ (N - 1 - i.val)) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin N => i.val < t),
              (p i).toNat * 2 ^ (N - 1 - i.val)) :=
          Finset.sum_congr rfl fun i hi => by rw [hq i (Finset.mem_filter.mp hi).2]
        obtain ⟨H, hH⟩ := hhead_mul p
        rw [hsplit q, hhead_eq, hH, hsplit p, hH, mul_comm H (2 ^ (N - t)),
          Nat.mul_add_div (by positivity : 0 < 2 ^ (N - t)),
          Nat.mul_add_div (by positivity : 0 < 2 ^ (N - t)),
          Nat.div_eq_of_lt (htail_lt q), Nat.div_eq_of_lt (htail_lt p)]
      have hpow_step : 2 ^ (N - t) = 2 * 2 ^ (N - (t + 1)) := by
        rw [show N - t = (N - (t + 1)) + 1 by omega, pow_succ']
      have hbit_q : (bitsToNat q / 2 ^ (N - (t + 1))) % 2 = (q ⟨t, ht_lt⟩).toNat := by
        have htb := congrFun (natToBits_bitsToNat q) ⟨t, ht_lt⟩
        simp only [natToBits_apply, Nat.testBit, Nat.shiftRight_eq_div_pow] at htb
        rw [show N - 1 - t = N - (t + 1) by omega, Nat.and_comm, Nat.and_one_is_mod] at htb
        have hmod_lt : bitsToNat q / 2 ^ (N - (t + 1)) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        match h : bitsToNat q / 2 ^ (N - (t + 1)) % 2 with
        | 0 => rw [h] at htb; simp only [bne_self_eq_false] at htb; rw [← htb]; rfl
        | 1 => rw [h] at htb; simp only [show (1 != 0) = true from rfl] at htb; rw [← htb]; rfl
        | _ + 2 => omega
      have hdiv2 : (bitsToNat q / 2 ^ (N - (t + 1))) / 2 = acc := by
        rw [Nat.div_div_eq_div_mul, mul_comm, ← hpow_step, hprefix_div]
      have hdm := Nat.div_add_mod (bitsToNat q / 2 ^ (N - (t + 1))) 2
      rw [hdiv2, hbit_q] at hdm
      linarith
    have hacc0 : 2 * acc = bitsToNat p0 / 2 ^ (N - (t + 1)) := by
      have h := hdiv_step p0 (fun i hi => Function.update_of_ne (hne_t i hi) _ _)
      simpa [p0] using h.symm
    have hacc1 : 2 * acc + 1 = bitsToNat p1 / 2 ^ (N - (t + 1)) := by
      have h := hdiv_step p1 (fun i hi => Function.update_of_ne (hne_t i hi) _ _)
      simpa [p1] using h.symm
    have hpow_step : 2 ^ (N - t) = 2 * 2 ^ (N - (t + 1)) := by
      rw [show N - t = (N - (t + 1)) + 1 by omega, pow_succ']
    set c0 := countTribesZeroExt v' w' N (t + 1)
      (stepTribesState v' w' t st.1 st.2 false).1 (stepTribesState v' w' t st.1 st.2 false).2
    have hsplit_c := countTribesZeroExt_split (v' := v') hw' ht_lt st.1 st.2
    -- Unfold one step of `findTribesThresholdAux`
    have hunfold : findTribesThresholdAux v' w' N t st.1 st.2 acc rem =
        if rem < c0 then
          findTribesThresholdAux v' w' N (t + 1)
            (stepTribesState v' w' t st.1 st.2 false).1
            (stepTribesState v' w' t st.1 st.2 false).2 (2 * acc) rem
        else
          findTribesThresholdAux v' w' N (t + 1)
            (stepTribesState v' w' t st.1 st.2 true).1
            (stepTribesState v' w' t st.1 st.2 true).2 (2 * acc + 1) (rem - c0) := by
      conv_lhs => unfold findTribesThresholdAux
      simp only [ht_lt, ↓reduceDIte, c0]
    rw [hunfold]
    by_cases hrc : rem < c0
    · rw [ite_eq_left hrc]
      have hih := ih (t + 1) (by omega) (by omega) p0 (2 * acc) rem hacc0 (by rwa [hst0])
      rw [hst0] at hih
      obtain ⟨hmlo, hmhi, hmcard⟩ := hih
      refine ⟨by rw [hpow_step]; linarith, by rw [hpow_step]; linarith, ?_⟩
      -- Any `y` agreeing with `p` on `< t` and `bitsToNat y < m < (2 * acc + 1) * 2^(N-(t+1))`
      -- MUST have `y ⟨t, ht_lt⟩ = false`, so it agrees with `p0` on `< t + 1`!
      have hfilt_eq :
          (Finset.univ.filter fun y : Fin N → Bool =>
              (∀ i : Fin N, i.val < t → y i = p i) ∧
              (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false ∧
              bitsToNat y < findTribesThresholdAux v' w' N (t + 1)
                (stepTribesState v' w' t st.1 st.2 false).1
                (stepTribesState v' w' t st.1 st.2 false).2 (2 * acc) rem) =
            (Finset.univ.filter fun y : Fin N → Bool =>
              (∀ i : Fin N, i.val < t + 1 → y i = p0 i) ∧
              (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false ∧
              bitsToNat y < findTribesThresholdAux v' w' N (t + 1)
                (stepTribesState v' w' t st.1 st.2 false).1
                (stepTribesState v' w' t st.1 st.2 false).2 (2 * acc) rem) := by
        ext y
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hpref, hzero, hlt⟩
          refine ⟨fun i hi => ?_, hzero, hlt⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
          · rw [hpref i hilt]
            exact (Function.update_of_ne (hne_t i hilt) _ _).symm
          · have hi_eq : i = ⟨t, ht_lt⟩ := Fin.ext hieq
            subst hi_eq
            simp only [p0, Function.update_self]
            have hdy := hdiv_step y hpref
            have hlt_div : bitsToNat y / 2 ^ (N - (t + 1)) < 2 * acc + 1 :=
              (Nat.div_lt_iff_lt_mul (by positivity)).mpr (lt_trans hlt hmhi)
            cases hy : y ⟨t, ht_lt⟩
            · rfl
            · rw [hy, Bool.toNat_true] at hdy; omega
        · rintro ⟨hpref, hzero, hlt⟩
          refine ⟨fun i hi => ?_, hzero, hlt⟩
          have h := hpref i (by omega)
          dsimp only [p0] at h
          rwa [Function.update_of_ne (hne_t i hi)] at h
      rw [hfilt_eq, hmcard]
    · rw [ite_eq_right hrc]
      have hrem1 : rem - c0 < countTribesZeroExt v' w' N (t + 1)
          (tribesStateAt v' w' N p1 (t + 1) (by omega)).1
          (tribesStateAt v' w' N p1 (t + 1) (by omega)).2 := by
        rw [hst1]
        dsimp only at hsplit_c
        dsimp only [c0] at hrc ⊢
        omega
      have hih := ih (t + 1) (by omega) (by omega) p1 (2 * acc + 1) (rem - c0) hacc1 hrem1
      rw [hst1] at hih
      obtain ⟨hmlo, hmhi, hmcard⟩ := hih
      set m1 := findTribesThresholdAux v' w' N (t + 1)
        (stepTribesState v' w' t st.1 st.2 true).1
        (stepTribesState v' w' t st.1 st.2 true).2 (2 * acc + 1) (rem - c0)
      refine ⟨by rw [hpow_step]; linarith, by rw [hpow_step]; linarith, ?_⟩
      -- Split into `y_t = false` (ALL of them have `bitsToNat y < (2*acc+1)*2^(N-(t+1)) ≤ m1`,
      -- contributing `c0`!) and `y_t = true` (contributing `rem - c0` by `hmcard`!)
      set S0 := Finset.univ.filter fun y : Fin N → Bool =>
        (∀ i : Fin N, i.val < t + 1 → y i = p0 i) ∧
        (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false
      set S1 := Finset.univ.filter fun y : Fin N → Bool =>
        (∀ i : Fin N, i.val < t + 1 → y i = p1 i) ∧
        (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false ∧
        bitsToNat y < m1
      have hunion :
          (Finset.univ.filter fun y : Fin N → Bool =>
              (∀ i : Fin N, i.val < t → y i = p i) ∧
              (paddedTribesCircuit v' w' N hvw).eval Unbounded.interpretation y 0 = false ∧
              bitsToNat y < m1) = S0 ∪ S1 := by
        ext y
        simp only [S0, S1, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hpref, hzero, hlt⟩
          cases hy : y ⟨t, ht_lt⟩
          · left
            refine ⟨fun i hi => ?_, hzero⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
            · rw [hpref i hilt]
              exact (Function.update_of_ne (hne_t i hilt) _ _).symm
            · have hi_eq : i = ⟨t, ht_lt⟩ := Fin.ext hieq; subst hi_eq; simp [p0, hy]
          · right
            refine ⟨fun i hi => ?_, hzero, hlt⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hieq
            · rw [hpref i hilt]
              exact (Function.update_of_ne (hne_t i hilt) _ _).symm
            · have hi_eq : i = ⟨t, ht_lt⟩ := Fin.ext hieq; subst hi_eq; simp [p1, hy]
        · rintro (⟨hpref, hzero⟩ | ⟨hpref, hzero, hlt⟩)
          · have hpref_t : ∀ i : Fin N, i.val < t → y i = p i := fun i hi => by
              have h := hpref i (by omega)
              dsimp only [p0] at h
              rwa [Function.update_of_ne (hne_t i hi)] at h
            have hyt : y ⟨t, ht_lt⟩ = false := by
              have h := hpref ⟨t, ht_lt⟩ (by dsimp only; omega); simpa [p0] using h
            have hdy := hdiv_step y hpref_t
            rw [hyt, Bool.toNat_false, add_zero] at hdy
            have hylt : bitsToNat y < (2 * acc + 1) * 2 ^ (N - (t + 1)) := by
              have hdm := Nat.div_add_mod (bitsToNat y) (2 ^ (N - (t + 1)))
              have hmod := Nat.mod_lt (bitsToNat y) (by positivity : 0 < 2 ^ (N - (t + 1)))
              rw [hdy] at hdm
              nlinarith
            exact ⟨hpref_t, hzero, lt_of_lt_of_le hylt hmlo⟩
          · refine ⟨fun i hi => ?_, hzero, hlt⟩
            have h := hpref i (by omega)
            dsimp only [p1] at h
            rwa [Function.update_of_ne (hne_t i hi)] at h
      have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun y h0 h1 => by
        have hp0 := (Finset.mem_filter.mp h0).2.1 ⟨t, ht_lt⟩ (by dsimp only; omega)
        have hp1 := (Finset.mem_filter.mp h1).2.1 ⟨t, ht_lt⟩ (by dsimp only; omega)
        simp only [p0, p1, Function.update_self] at hp0 hp1
        rw [hp0] at hp1; exact absurd hp1 (by decide)
      have hS0_card : #S0 = c0 := by
        have := card_tribesZero_prefix hw' hvw p0 (t + 1) (by omega)
        rw [hst0] at this; exact this
      rw [hunion, Finset.card_union_of_disjoint hdisj, hS0_card, hmcard]
      omega

end Papers.arxiv_2406_19467
