module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.PolyMethodKernel
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Yates Zeta-Transform OV Solver on the Word RAM (`OVYates`)

This module implements an exact, zero-error, deterministic, width-blind Word-RAM solver for
Orthogonal Vectors in `O((d + 1) * 2^d + n * (d + 1))` steps via the in-place Yates subset-sum /
zeta transform over `{0, 1}^d`. For every `1 < c ≤ 1.95` and `d ≤ c log₂ n`, this gives a
worst-case `n ^ (1.96)` (hence `≤ n ^ (2 - ovSavingExp c / 4)`) exact solver for Theorem 1.3
(`OVWordRAM.lean`) regardless of `p ∈ (0, 1)`.

## Main definitions

* `vecMask`: bitmask encoding `∑ k : Fin d, if v k then 2^k else 0 < 2^d`.
* `yatesOVProg`: realized `Memory.Prog` implementing the `O((d + 1) * 2^d + n * (d + 1))` Yates
  zeta-transform OV solver.

## Main results

* `yatesOVProgram_spec`: standalone uniform, width-blind, rand-free `Program .standard R` solving
  OV with zero error on every `(X, Y : Fin n → Fin d → Bool)` in `O((d + 1) * 2^d + n * (d + 1))`
  instructions whenever `Fits W (4 * (n * d) + 4 * 2 ^ d + n * n + 4 * n + 4 * d + 64)`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped BigOperators

/-! ### 1. Bitmask Encoding and Submask Arithmetic -/

/-- Bitmask encoding `∑ k : Fin d, if v k then 2^k else 0` of a Boolean vector
`v : Fin d → Bool`. -/
def vecMask {d : ℕ} (v : Fin d → Bool) : ℕ :=
  ∑ k : Fin d, if v k then 2 ^ k.val else 0

/-- Bit `k` of a natural number `m` (`0` or `1`). -/
def bitAt (m k : ℕ) : ℕ :=
  (m / 2 ^ k) % 2

/-- Submask relation on coordinates `< b`, with exact bit agreement on `[b, d)`. -/
def SubmaskUpTo (d b a m : ℕ) : Prop :=
  (∀ k < b, bitAt a k ≤ bitAt m k) ∧ (∀ k, b ≤ k → k < d → bitAt a k = bitAt m k)

private theorem bitAt_add_pow_of_lt {a b k : ℕ} (hk : k < b) :
    bitAt (a + 2 ^ b) k = bitAt a k := by
  unfold bitAt
  have hpow : 2 ^ b = 2 ^ k * 2 ^ (b - k) := by rw [← pow_add]; congr 1; omega
  have h2 : 2 ∣ 2 ^ (b - k) := by
    have hpos : 1 ≤ b - k := by omega
    rw [← Nat.sub_add_cancel hpos, pow_succ]; exact dvd_mul_left 2 _
  obtain ⟨q, hq⟩ := h2
  rw [hpow, hq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mul_mod_self_left]

private theorem bitAt_of_lt_pow {a k : ℕ} (ha : a < 2 ^ k) : bitAt a k = 0 := by
  unfold bitAt; rw [Nat.div_eq_of_lt ha]

private theorem vecMask_lt {d : ℕ} (v : Fin d → Bool) : vecMask v < 2 ^ d := by
  unfold vecMask
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, pow_succ]
    have h1 := ih (fun k => v k.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last]
    cases v (Fin.last d) <;> simp <;> omega

private theorem bitAt_vecMask {d : ℕ} (v : Fin d → Bool) (k : Fin d) :
    bitAt (vecMask v) k.val = if v k then 1 else 0 := by
  unfold vecMask
  induction d with
  | zero => exact Fin.elim0 k
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlt := vecMask_lt (fun j : Fin d => v j.castSucc)
    unfold vecMask at hlt
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [Fin.val_last]
      cases hlast : v (Fin.last d)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact bitAt_of_lt_pow hlt
      · simp only [↓reduceIte]
        unfold bitAt
        rw [Nat.add_div_right _ (Nat.two_pow_pos d), Nat.div_eq_of_lt hlt]
    · simp only [Fin.val_castSucc]
      cases hlast : v (Fin.last d)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih (fun i => v i.castSucc) j
      · simp only [↓reduceIte, bitAt_add_pow_of_lt j.isLt]
        exact ih (fun i => v i.castSucc) j

private theorem eq_of_bitAt_eq {d a m : ℕ} (ha : a < 2 ^ d) (hm : m < 2 ^ d)
    (h : ∀ k < d, bitAt a k = bitAt m k) : a = m := by
  induction d generalizing a m with
  | zero => simp at ha hm; omega
  | succ d ih =>
    have h0 : a % 2 = m % 2 := by simpa [bitAt] using h 0 (Nat.succ_pos d)
    have hdiv : a / 2 = m / 2 := ih (by rw [pow_succ'] at ha; omega)
      (by rw [pow_succ'] at hm; omega) (fun k hk => by
        have hk' := h (k + 1) (by omega)
        unfold bitAt at hk' ⊢
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hk')
    omega

private theorem bitAt_complement {d m k : ℕ} (hm : m < 2 ^ d) (hk : k < d) :
    bitAt (2 ^ d - 1 - m) k = 1 - bitAt m k := by
  have hsum : (2 ^ d - 1 - m) + m = 2 ^ d - 1 := by omega
  have hmod : ∀ n a b, a + b = 2 ^ n - 1 → ∀ j < n, bitAt a j + bitAt b j = 1 := by
    intro n
    induction n with
    | zero => intro _ _ _ _ hj; omega
    | succ n ih =>
      intro a b hab j hj
      have h2n : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
        rw [pow_succ']; have := Nat.two_pow_pos n; omega
      have h0 : a % 2 + b % 2 = 1 := by omega
      have hdiv : a / 2 + b / 2 = 2 ^ n - 1 := by omega
      cases j with
      | zero => simpa [bitAt] using h0
      | succ j =>
        have hstep := ih (a / 2) (b / 2) hdiv j (by omega)
        unfold bitAt at hstep ⊢
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have := hmod d (2 ^ d - 1 - m) m hsum k hk
  omega

private theorem bitAt_sub_pow_self {m b : ℕ} (hb : bitAt m b = 1) :
    2 ^ b ≤ m ∧ bitAt (m - 2 ^ b) b = 0 ∧
    (∀ k, k ≠ b → bitAt (m - 2 ^ b) k = bitAt m k) := by
  have hge : 2 ^ b ≤ m := by
    by_contra hlt; push Not at hlt
    have := bitAt_of_lt_pow hlt; omega
  have hadd : (m - 2 ^ b) + 2 ^ b = m := Nat.sub_add_cancel hge
  refine ⟨hge, ?_, fun k hk => ?_⟩
  · unfold bitAt at hb ⊢
    have h1 : m / 2 ^ b = (m - 2 ^ b) / 2 ^ b + 1 := by
      conv_lhs => rw [← hadd]
      exact Nat.add_div_right _ (Nat.two_pow_pos b)
    omega
  · rcases lt_or_gt_of_ne hk with hlt | hgt
    · rw [← hadd, bitAt_add_pow_of_lt hlt, hadd]
    · unfold bitAt
      have hpow : 2 ^ k = 2 ^ b * 2 ^ (k - b) := by rw [← pow_add]; congr 1; omega
      have hge1 : 1 ≤ k - b := by omega
      have hdiv_eq : (m - 2 ^ b) / 2 ^ k = m / 2 ^ k := by
        have h1 : m / 2 ^ b = (m - 2 ^ b) / 2 ^ b + 1 := by
          conv_lhs => rw [← hadd]; exact Nat.add_div_right _ (Nat.two_pow_pos b)
        have h2 : (m - 2 ^ b) / 2 ^ b % 2 = 0 := by unfold bitAt at hb; omega
        have h3 : m / 2 ^ k = (m / 2 ^ b) / 2 ^ (k - b) := by rw [hpow, Nat.div_div_eq_div_mul]
        have h4 : (m - 2 ^ b) / 2 ^ k = ((m - 2 ^ b) / 2 ^ b) / 2 ^ (k - b) := by
          rw [hpow, Nat.div_div_eq_div_mul]
        rw [h3, h4, h1]
        have h2d : 2 ∣ 2 ^ (k - b) := by
          rw [← Nat.sub_add_cancel hge1, pow_succ]; exact dvd_mul_left 2 _
        obtain ⟨q, hq⟩ := h2d
        have hq_pos : 0 < q := by have := Nat.two_pow_pos (k - b); omega
        set x := (m - 2 ^ b) / 2 ^ b
        have hx : x % (2 * q) < 2 * q - 1 := by
          have hlt2q := Nat.mod_lt x (show 0 < 2 * q by omega)
          have heven : (x % (2 * q)) % 2 = 0 := by
            have hmod : x % (2 * q) % 2 = x % 2 := Nat.mod_mod_of_dvd x (dvd_mul_right 2 q)
            omega
          omega
        rw [hq]
        have hda : (x + 1) / (2 * q) = x / (2 * q) := by
          have hdecomp : x = 2 * q * (x / (2 * q)) + x % (2 * q) := (Nat.div_add_mod x (2 * q)).symm
          have hdecomp1 : x + 1 = (x % (2 * q) + 1) + (2 * q) * (x / (2 * q)) := by omega
          rw [hdecomp1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),
            Nat.zero_add]
        exact hda.symm
      rw [hdiv_eq]

private theorem submaskUpTo_step {d b a m : ℕ} (hb : b < d) (hbit : bitAt m b = 1) :
    SubmaskUpTo d (b + 1) a m ↔ SubmaskUpTo d b a m ∨ SubmaskUpTo d b a (m - 2 ^ b) := by
  obtain ⟨_, hb0, hother⟩ := bitAt_sub_pow_self hbit
  constructor
  · intro ⟨hlo, hhi⟩
    by_cases hab : bitAt a b = 1
    · left
      refine ⟨fun k hk => hlo k (by omega), fun k hk1 hk2 => ?_⟩
      rcases eq_or_lt_of_le hk1 with rfl | hgt
      · omega
      · exact hhi k (by omega) hk2
    · right
      have hab0 : bitAt a b = 0 := by unfold bitAt at hab ⊢; omega
      refine ⟨fun k hk => by rw [hother k (by omega)]; exact hlo k (by omega), fun k hk1 hk2 => ?_⟩
      rcases eq_or_lt_of_le hk1 with rfl | hgt
      · omega
      · rw [hother k (by omega)]; exact hhi k (by omega) hk2
  · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
    · refine ⟨fun k hk => ?_, fun k hk1 hk2 => hhi k (by omega) hk2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact hlo k hlt
      · rw [hhi k le_rfl hb]
    · refine ⟨fun k hk => ?_, fun k hk1 hk2 => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · have := hlo k hlt; rwa [hother k (by omega)] at this
        · have := hhi k le_rfl hb; omega
      · have := hhi k (by omega) hk2; rwa [hother k (by omega)] at this

private theorem bitInnerProd_eq_zero_iff_submask {d : ℕ} (u v : Fin d → Bool) :
    bitInnerProd u v = 0 ↔ SubmaskUpTo d d (vecMask u) (2 ^ d - 1 - vecMask v) := by
  rw [bitInnerProd_eq_zero_iff]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk1 hk2 => by omega⟩
    rw [bitAt_complement (vecMask_lt v) hk, bitAt_vecMask u ⟨k, hk⟩, bitAt_vecMask v ⟨k, hk⟩]
    rcases h ⟨k, hk⟩ with hu | hv
    · simp [hu]
    · cases u ⟨k, hk⟩ <;> simp [hv]
  · intro ⟨hlo, _⟩ k
    have hk := hlo k.val k.isLt
    rw [bitAt_complement (vecMask_lt v) k.isLt, bitAt_vecMask u k, bitAt_vecMask v k] at hk
    cases hu : u k <;> cases hv : v k <;> simp_all

/-! ### 2. Realized Word-RAM Subroutines for the Yates Zeta Transform -/

/-- One step accumulating `acc + mem[base + k] * p2` and doubling `p2`. -/
def vecMaskStep (x : ℕ × (ℕ × (ℕ × ℕ))) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let base := Prod.fst x
  let k := Prod.fst (Prod.snd x)
  let acc := Prod.fst (Prod.snd (Prod.snd x))
  let p2 := Prod.snd (Prod.snd (Prod.snd x))
  let bit ← Memory.read (base + k)
  pure (k + 1, (acc + bit * p2, p2 + p2))

/-- Safety predicate for `vecMaskStep`. -/
abbrev VecMaskStepSafe (w : ℕ) (x : ℕ × (ℕ × (ℕ × ℕ))) (s : Memory.State) : Prop :=
  let base := Prod.fst x
  let k := Prod.fst (Prod.snd x)
  let acc := Prod.fst (Prod.snd (Prod.snd x))
  let p2 := Prod.snd (Prod.snd (Prod.snd x))
  Fits w (base + k) ∧ Fits w (k + 1) ∧ Fits w (s.mem (base + k) * p2) ∧
  Fits w (acc + s.mem (base + k) * p2) ∧ Fits w (p2 + p2)

theorem vecMaskStep_realizes :
    Realizes .exact vecMaskStep
      (appendWords wordWords (appendWords wordWords (appendWords wordWords wordWords)))
      (appendWords wordWords (appendWords wordWords wordWords))
      VecMaskStepSafe (fun _ _ => 0) := by
  unfold vecMaskStep
  realize
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2

/-- Computes `vecMask v` from `mem[base .. base + d - 1]`. -/
def vecMaskProg (x : ℕ × ℕ) : Memory.Prog ℕ := do
  let base := Prod.fst x
  let d := Prod.snd x
  let res ← iterate vecMaskStep base d (0, (0, 1))
  pure (Prod.fst (Prod.snd res))

/-- Safety predicate for `vecMaskProg`. -/
abbrev VecMaskSafe (w : ℕ) (x : ℕ × ℕ) (s : Memory.State) : Prop :=
  let base := Prod.fst x
  let d := Prod.snd x
  Fits w 1 ∧
  iterationSafe vecMaskStep VecMaskStepSafe w base d (0, (0, 1)) s

theorem vecMaskProg_realizes :
    Realizes .exact vecMaskProg (appendWords wordWords wordWords) wordWords
      VecMaskSafe (fun x _ => Prod.snd x) := by
  unfold vecMaskProg
  realize [vecMaskStep_realizes]
  all_goals first
    | exact h.1
    | exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)

/-- Exact specification of `vecMaskProg`. -/
theorem vecMaskProg_spec {w d base : ℕ} (v : Fin d → Bool) (s₀ : Memory.State)
    (hfr : base + d ≤ s₀.frontier)
    (hv : ∀ k : Fin d, s₀.mem (base + k.val) = if v k then 1 else 0)
    (hfit : Fits w (base + d + 2 * 2 ^ d + 4)) :
    VecMaskSafe w (base, d) s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (vecMaskProg (base, d))) ∧
    memoryCost (vecMaskProg (base, d)) s₀ ≤ d ∧
    (Memory.spec 0).clientState s₀ (vecMaskProg (base, d)) = s₀ ∧
    (Memory.spec 0).clientResult s₀ (vecMaskProg (base, d)) = vecMask v := by
  let Inv : ℕ → (ℕ × (ℕ × ℕ)) → Memory.State → Prop := fun j cur st =>
    st = s₀ ∧ cur.1 = j ∧ cur.2.2 = 2 ^ j ∧
    cur.2.1 = ∑ k ∈ Finset.range j, if h : k < d then (if v ⟨k, h⟩ then 2 ^ k else 0) else 0
  have hsum_lt : ∀ j ≤ d,
      (∑ k ∈ Finset.range j, if h : k < d then (if v ⟨k, h⟩ then 2 ^ k else 0) else 0) < 2 ^ j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_lt : j < d := by omega
      rw [Finset.sum_range_succ, pow_succ]
      simp only [hj_lt, ↓reduceDIte]
      have h1 := ih (by omega)
      cases v ⟨j, hj_lt⟩ <;> simp <;> omega
  have hit := iterate_spec_full (w := w) vecMaskStep VecMaskStepSafe (fun _ _ => 0) base 1 0 d Inv
    (fun j hj cur st hinv => by
      obtain ⟨hst, h1, h2, h3⟩ := hinv
      subst st
      rcases cur with ⟨k, acc, p2⟩
      dsimp only at h1 h2 h3; subst k; subst p2
      have hbit : s₀.mem (base + j) = if v ⟨j, hj⟩ then 1 else 0 := hv ⟨j, hj⟩
      have hpow_le : 2 ^ j ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hj.le
      have hpow_succ : 2 ^ j + 2 ^ j ≤ 2 ^ d := by
        rw [← Nat.two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by decide) hj
      have hacc_lt : acc < 2 ^ j := h3 ▸ hsum_lt j hj.le
      have hstep : vecMaskStep (base, (j, (acc, 2 ^ j))) =
          (Memory.read (base + j) >>= fun bit => pure (j + 1, (acc + bit * 2 ^ j, 2 ^ j +
            2 ^ j))) :=
        rfl
      refine ⟨⟨by dsimp only; exact hfit.of_le (by omega),
          by dsimp only; exact hfit.of_le (by omega),
          by dsimp only; rw [hbit]; cases v ⟨j, hj⟩ <;>
            simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul] <;>
            exact hfit.of_le (by omega),
          by dsimp only; rw [hbit]; cases v ⟨j, hj⟩ <;>
            simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, add_zero] <;>
            exact hfit.of_le (by omega),
          by dsimp only; exact hfit.of_le (by omega)⟩, ?_, ?_, le_rfl, ?_⟩
      · rw [hstep]; exact validHistory_read_bind (by omega) (validHistory_pure w _ _)
      · rw [hstep, memoryCost_bind', memoryCost_read, memoryCost_pure]
      · rw [hstep, StateTransitionSpec.clientState_bind, clientState_read,
          StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_bind,
          clientResult_read, StateTransitionSpec.clientResult_pure, hbit]
        refine ⟨rfl, rfl, by dsimp only; rw [pow_succ']; omega, ?_⟩
        dsimp only
        rw [h3, Finset.sum_range_succ]
        simp only [hj, ↓reduceDIte]
        cases v ⟨j, hj⟩ <;> simp) (0, (0, 1)) s₀ ⟨rfl, rfl, rfl, by simp⟩
  have hprog : vecMaskProg (base, d) =
      (iterate vecMaskStep base d (0, (0, 1)) >>= fun res => pure (Prod.fst (Prod.snd res))) := rfl
  refine ⟨⟨hfit.of_le (by omega), hit.1⟩, ?_, ?_, ?_, ?_⟩
  · rw [hprog]; exact validHistory_bind_step hit.2.1 (validHistory_pure w _ _)
  · rw [hprog, memoryCost_bind', memoryCost_pure, Nat.add_zero]
    simpa only [Nat.mul_one] using hit.2.2.1
  · rw [hprog, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
    exact hit.2.2.2.2.1
  · rw [hprog, StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
      hit.2.2.2.2.2.2.2]
    unfold vecMask
    rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < d then (if v ⟨k,
      h⟩ then 2 ^ k else 0) else 0)]
    refine Finset.sum_congr rfl fun k _ => by simp only [k.isLt, ↓reduceDIte]

/-- Inserts `X i` (`i + 1`) at `arrBase + vecMask (X i)`. -/
def insertXStep (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let d := Prod.fst (Prod.fst x)
  let arrBase := Prod.snd (Prod.fst x)
  let i := Prod.snd x
  let mask ← vecMaskProg (3 + i * d, d)
  Memory.write (arrBase + mask) (i + 1)
  pure (i + 1)

/-- Safety predicate for `insertXStep`. -/
abbrev InsertXStepSafe (w : ℕ) (x : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let d := Prod.fst (Prod.fst x)
  let arrBase := Prod.snd (Prod.fst x)
  let i := Prod.snd x
  let mask := (Memory.spec 0).clientResult s (vecMaskProg (3 + i * d, d))
  Fits w 3 ∧ Fits w (3 + i * d) ∧ Fits w (i + 1) ∧ Fits w (arrBase + mask) ∧
  VecMaskSafe w (3 + i * d, d) s

theorem insertXStep_realizes :
    Realizes .exact insertXStep (appendWords (appendWords wordWords wordWords) wordWords) wordWords
      InsertXStepSafe (fun x _ => Prod.fst (Prod.fst x)) := by
  unfold insertXStep
  realize [vecMaskProg_realizes]
  all_goals first
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2

/-- One inner Yates sweep step at bit `p2b = 2^b` and mask `mask`. -/
def yatesInnerStep (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let arrBase := Prod.fst (Prod.fst x)
  let p2b := Prod.snd (Prod.fst x)
  let mask := Prod.snd x
  if (mask / p2b) % 2 = 1 then
    let cur ← Memory.read (arrBase + mask)
    if cur = 0 then
      let sub ← Memory.read (arrBase + (mask - p2b))
      Memory.write (arrBase + mask) sub
      pure (mask + 1)
    else
      pure (mask + 1)
  else
    pure (mask + 1)

/-- Safety predicate for `yatesInnerStep`. -/
abbrev YatesInnerSafe (w : ℕ) (x : (ℕ × ℕ) × ℕ) (_ : Memory.State) : Prop :=
  let arrBase := Prod.fst (Prod.fst x)
  let p2b := Prod.snd (Prod.fst x)
  let mask := Prod.snd x
  p2b ≠ 0 ∧ Fits w 2 ∧ Fits w (arrBase + mask) ∧ Fits w (mask + 1) ∧
  ((mask / p2b) % 2 = 1 → p2b ≤ mask)

theorem yatesInnerStep_realizes :
    Realizes .exact yatesInnerStep
      (appendWords (appendWords wordWords wordWords) wordWords) wordWords
      YatesInnerSafe (fun _ _ => 0) := by
  unfold yatesInnerStep
  realize
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.1
    | exact h.2.2.2.2 (by assumption)
    | exact h.2.1.of_le (by decide)
    | exact h.2.2.1.of_le (by omega)
    | decide

/-- One outer Yates pass for bit `p2b`, sweeping `mask = 0 .. pow2d - 1` and doubling `p2b`. -/
def yatesOuterStep (x : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let arrBase := Prod.fst (Prod.fst x)
  let pow2d := Prod.snd (Prod.fst x)
  let p2b := Prod.snd x
  let _ ← iterate yatesInnerStep (arrBase, p2b) pow2d 0
  pure (p2b + p2b)

/-- Safety predicate for `yatesOuterStep`. -/
abbrev YatesOuterSafe (w : ℕ) (x : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let arrBase := Prod.fst (Prod.fst x)
  let pow2d := Prod.snd (Prod.fst x)
  let p2b := Prod.snd x
  Fits w (p2b + p2b) ∧
  iterationSafe yatesInnerStep YatesInnerSafe w (arrBase, p2b) pow2d 0 s

theorem yatesOuterStep_realizes :
    Realizes .exact yatesOuterStep
      (appendWords (appendWords wordWords wordWords) wordWords) wordWords
      YatesOuterSafe (fun x _ => Prod.snd (Prod.fst x)) := by
  unfold yatesOuterStep
  realize [yatesInnerStep_realizes]
  all_goals first
    | exact h.1
    | exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)
    | (rw [iterationWork_congr_env (w2 := fun _ _ => 0) (fun _ _ => rfl),
        iterationWork_const]; omega)

/-- Queries `Y j` against the Yates table at complement mask `(pow2d - 1) - vecMask (Y j)`. -/
def queryYStep (x : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let n := Prod.fst (Prod.fst (Prod.fst x))
  let d := Prod.snd (Prod.fst (Prod.fst x))
  let arrBase := Prod.fst (Prod.snd (Prod.fst x))
  let pow2d := Prod.snd (Prod.snd (Prod.fst x))
  let j := Prod.fst (Prod.snd x)
  let ans := Prod.snd (Prod.snd x)
  if ans = 0 then
    let mask ← vecMaskProg (3 + n * d + j * d, d)
    let v ← Memory.read (arrBase + (pow2d - 1 - mask))
    pure (j + 1, if v = 0 then 0 else 1 + (v - 1) * n + j)
  else
    pure (j + 1, ans)

/-- Safety predicate for `queryYStep`. -/
abbrev QueryYStepSafe (w : ℕ) (x : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let n := Prod.fst (Prod.fst (Prod.fst x))
  let d := Prod.snd (Prod.fst (Prod.fst x))
  let arrBase := Prod.fst (Prod.snd (Prod.fst x))
  let pow2d := Prod.snd (Prod.snd (Prod.fst x))
  let j := Prod.fst (Prod.snd x)
  let ans := Prod.snd (Prod.snd x)
  let mask := (Memory.spec 0).clientResult s (vecMaskProg (3 + n * d + j * d, d))
  let v := ((Memory.spec 0).clientState s (vecMaskProg (3 + n * d + j * d, d))).mem
    (arrBase + (pow2d - 1 - mask))
  Fits w (j + 1) ∧
  (ans = 0 →
    Fits w 3 ∧ Fits w (3 + n * d + j * d) ∧ 1 ≤ pow2d ∧ mask ≤ pow2d - 1 ∧
    Fits w (arrBase + (pow2d - 1 - mask)) ∧
    (v ≠ 0 → Fits w v ∧ Fits w (1 + (v - 1) * n + j)) ∧
    VecMaskSafe w (3 + n * d + j * d, d) s)

theorem queryYStep_realizes :
    Realizes .exact queryYStep
      (appendWords (appendWords (appendWords wordWords wordWords) (appendWords wordWords wordWords))
        (appendWords wordWords wordWords))
      (appendWords wordWords wordWords)
      QueryYStepSafe (fun x _ => Prod.snd (Prod.fst (Prod.fst x))) := by
  unfold queryYStep
  realize [vecMaskProg_realizes]
  all_goals first
    | exact h.1
    | exact (h.2 (by assumption)).2.1
    | exact (h.2 (by assumption)).2.2.1
    | exact (h.2 (by assumption)).2.2.2.1
    | exact (h.2 (by assumption)).2.2.2.2.1
    | exact (h.2 (by assumption)).2.2.2.2.2.2
    | (have hv := (h.2 (by assumption)).2.2.2.2.2.1 (by omega); exact hv.2.of_le (by omega))
    | (split_ifs <;> omega)
    | omega

/-! ### 3. Full Realized `yatesOVProg` and Standalone Word-RAM Program -/

/-- Phase 1 of Yates OV: reads `(n, d)`, computes `pow2d = 2^d`, allocates and zeroes
`arr[0..2^d)`. -/
def yatesAllocProg (_ : ℕ) : Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let n ← Memory.read 1
  let d ← Memory.read 2
  let pow2d ← powProg (2, d)
  let arrBase ← Memory.alloc pow2d
  pure ((n, d), (arrBase, pow2d))

/-- Safety predicate for `yatesAllocProg`. -/
abbrev YatesAllocSafe (w : ℕ) (_ : ℕ) (s : Memory.State) : Prop :=
  let d := s.mem 2
  Fits w 2 ∧ PowSafe w (2, d) s

theorem yatesAllocProg_realizes :
    Realizes .exact yatesAllocProg wordWords
      (appendWords (appendWords wordWords wordWords) (appendWords wordWords wordWords))
      YatesAllocSafe (fun _ s => s.mem 2) := by
  unfold yatesAllocProg
  realize [powProg_realizes]
  all_goals first
    | exact h.1
    | exact h.2
    | exact h.1.of_le (by decide)

/-- Complete exact Yates zeta-transform OV solver as a single `Memory.Prog ℕ`. -/
def yatesOVProg (_ : ℕ) : Memory.Prog ℕ := do
  let info ← yatesAllocProg 0
  let n := Prod.fst (Prod.fst info)
  let d := Prod.snd (Prod.fst info)
  let arrBase := Prod.fst (Prod.snd info)
  let pow2d := Prod.snd (Prod.snd info)
  let _ ← iterate insertXStep (d, arrBase) n 0
  let _ ← iterate yatesOuterStep (arrBase, pow2d) d 1
  let res ← iterate queryYStep info n (0, 0)
  pure (Prod.snd res)

/-- Safety predicate for `yatesOVProg`. -/
abbrev YatesOVSafe (w : ℕ) (_ : ℕ) (s : Memory.State) : Prop :=
  let info := (Memory.spec 0).clientResult s (yatesAllocProg 0)
  let s1 := (Memory.spec 0).clientState s (yatesAllocProg 0)
  let n := Prod.fst (Prod.fst info)
  let d := Prod.snd (Prod.fst info)
  let arrBase := Prod.fst (Prod.snd info)
  let pow2d := Prod.snd (Prod.snd info)
  let s2 := (Memory.spec 0).clientState s1 (iterate insertXStep (d, arrBase) n 0)
  let s3 := (Memory.spec 0).clientState s2 (iterate yatesOuterStep (arrBase, pow2d) d 1)
  Fits w 1 ∧
  YatesAllocSafe w 0 s ∧
  iterationSafe insertXStep InsertXStepSafe w (d, arrBase) n 0 s1 ∧
  iterationSafe yatesOuterStep YatesOuterSafe w (arrBase, pow2d) d 1 s2 ∧
  iterationSafe queryYStep QueryYStepSafe w info n (0, 0) s3

/-- Work function for `yatesOVProg`. -/
def yatesOVWork (_ : ℕ) (s : Memory.State) : ℕ :=
  let info := (Memory.spec 0).clientResult s (yatesAllocProg 0)
  let n := Prod.fst (Prod.fst info)
  let d := Prod.snd (Prod.fst info)
  let pow2d := Prod.snd (Prod.snd info)
  s.mem 2 + n * (d + 1) + d * (pow2d + 1) + n * (d + 1)

theorem yatesOVProg_realizes :
    Realizes .exact yatesOVProg wordWords wordWords YatesOVSafe yatesOVWork := by
  unfold yatesOVProg
  realize [yatesAllocProg_realizes, insertXStep_realizes, yatesOuterStep_realizes,
    queryYStep_realizes]
  all_goals first
    | exact h.1
    | exact h.2.1
    | exact iterationSafe_imp h.2.2.1 (fun _ => rfl) (fun _ _ hs => hs)
    | exact iterationSafe_imp h.2.2.2.1 (fun _ => rfl) (fun _ _ hs => hs)
    | exact iterationSafe_imp h.2.2.2.2 (fun _ => rfl) (fun _ _ hs => hs)
    | (dsimp only [yatesOVWork]
       rw [iterationWork_const, iterationWork_const, iterationWork_const]; omega)

/-- Exact correctness and runtime specification of `yatesOVProg` on `vecPairInput X Y`. -/
theorem yatesOVProg_spec {w n d : ℕ} (X Y : Fin n → Fin d → Bool) (s₀ : Memory.State)
    (hfr : s₀.frontier = 3 + 2 * (n * d))
    (hmem : ∀ a < 3 + 2 * (n * d), s₀.mem a = (Memory.State.init (vecPairInput X Y)).mem a)
    (hfit : Fits w (4 * (n * d) + 4 * 2 ^ d + n * n + 4 * n + 4 * d + 64)) :
    YatesOVSafe w 0 s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (yatesOVProg 0)) ∧
    memoryCost (yatesOVProg 0) s₀ ≤ 4 * (d + 1) * 2 ^ d + 4 * n * (d + 1) + 4 ∧
    yatesOVWork 0 s₀ ≤ 2 * (d + 1) * 2 ^ d + 4 * n * (d + 1) + 4 ∧
    ovAccepts (X, Y) (decodeOVOutput n ((Memory.spec 0).clientResult s₀ (yatesOVProg 0))) := by
  have hvpm := vecPairInput_mem X Y
  have hm1 : s₀.mem 1 = n := (hmem 1 (by omega)).trans hvpm.2.1
  have hm2 : s₀.mem 2 = d := (hmem 2 (by omega)).trans hvpm.2.2.1
  have hX : ∀ (i : Fin n) (k : Fin d), s₀.mem (3 + i.val * d + k.val) = if X i k then 1 else 0 := by
    intro i k
    have hi : (i.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d i.isLt
    rw [Nat.add_one_mul] at hi
    exact (hmem _ (by omega)).trans (hvpm.2.2.2.1 i k)
  have hY : ∀ (j : Fin n) (k : Fin d),
      s₀.mem (3 + n * d + j.val * d + k.val) = if Y j k then 1 else 0 := by
    intro j k
    have hj : (j.val + 1) * d ≤ n * d := Nat.mul_le_mul_right d j.isLt
    rw [Nat.add_one_mul] at hj
    exact (hmem _ (by omega)).trans (hvpm.2.2.2.2 j k)
  set arrBase := s₀.frontier
  have harr_eq : arrBase = 3 + 2 * (n * d) := hfr
  set pow2d := 2 ^ d
  have hpow_def : pow2d = 2 ^ d := rfl
  have hpow_pos : 1 ≤ pow2d := Nat.two_pow_pos d
  -- Step 1: `yatesAllocProg`
  have hpow_sp := powProg_spec (w := w) 2 d s₀
    (hfit.of_le (by rw [show (max 1 2 : ℕ) = 2 from rfl]; omega))
  have halloc_eq : yatesAllocProg 0 =
      (Memory.read 1 >>= fun n' => Memory.read 2 >>= fun d' =>
        powProg (2, d') >>= fun p => Memory.alloc p >>= fun ab => pure ((n', d'), (ab, p))) := rfl
  have hcs_alloc : ∀ (s : Memory.State) (k : ℕ),
      (Memory.spec 0).clientState s (Memory.alloc k) =
        ⟨clear s.mem s.frontier k, s.frontier + k⟩ := fun _ _ => rfl
  have hcr_alloc : ∀ (s : Memory.State) (k : ℕ),
      (Memory.spec 0).clientResult s (Memory.alloc k) = s.frontier := fun _ _ => rfl
  let s1 := (Memory.spec 0).clientState s₀ (yatesAllocProg 0)
  have hs1_eq : s1 = ⟨clear s₀.mem arrBase pow2d, arrBase + pow2d⟩ := by
    dsimp only [s1]
    rw [halloc_eq, StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
      StateTransitionSpec.clientState_bind, clientState_read, clientResult_read, hm1, hm2,
      StateTransitionSpec.clientState_bind, hpow_sp.2.2.2.1, hpow_sp.2.2.2.2,
      StateTransitionSpec.clientState_bind, hcs_alloc, StateTransitionSpec.clientState_pure]
  have halloc_res : (Memory.spec 0).clientResult s₀ (yatesAllocProg 0) =
    ((n, d), (arrBase, pow2d)) := by
    rw [halloc_eq, StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
      StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, hm1, hm2,
      StateTransitionSpec.clientResult_bind, hpow_sp.2.2.2.1, hpow_sp.2.2.2.2,
      StateTransitionSpec.clientResult_bind, hcr_alloc,
      StateTransitionSpec.clientResult_pure]
  have halloc_vh : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (yatesAllocProg 0)) := by
    rw [halloc_eq]
    refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
    rw [hm2]
    refine validHistory_bind_step hpow_sp.2.1 ?_
    rw [clientState_width, clientResult_width, hpow_sp.2.2.2.1, hpow_sp.2.2.2.2]
    exact validHistory_bind_step (validHistory_alloc (hfit.of_le (by omega)))
      (validHistory_pure w _ _)
  have halloc_mc : memoryCost (yatesAllocProg 0) s₀ = 3 + pow2d := by
    rw [halloc_eq, memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
      memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hm1, hm2,
      memoryCost_bind', hpow_sp.2.2.1, clientState_width 0, hpow_sp.2.2.2.1, hpow_sp.2.2.2.2,
      memoryCost_bind', memoryCost_alloc, memoryCost_pure]; omega
  -- Step 2: `insertXStep` loop
  let InvX : ℕ → ℕ → Memory.State → Prop := fun iDone iCur st =>
    iDone = iCur ∧ st.frontier = arrBase + pow2d ∧
    (∀ a < arrBase, st.mem a = s₀.mem a) ∧
    (∀ m < pow2d, st.mem (arrBase + m) = 0 ∨
      ∃ i : Fin n, i.val < iDone ∧ st.mem (arrBase + m) = i.val + 1 ∧ vecMask (X i) = m) ∧
    (∀ i : Fin n, i.val < iDone → st.mem (arrBase + vecMask (X i)) ≠ 0)
  have hitX := iterate_spec_full (w := w) insertXStep InsertXStepSafe
    (fun x _ => Prod.fst (Prod.fst x)) (d, arrBase) (d + 1) d n InvX
    (fun i hi iCur st hinv => by
      obtain ⟨rfl, hfr', hpres', hsound', hcomp'⟩ := hinv
      have hi_nd : (i + 1) * d ≤ n * d := Nat.mul_le_mul_right d hi
      rw [Nat.add_one_mul] at hi_nd
      have hvm := vecMaskProg_spec (w := w) (base := 3 + i * d) (X ⟨i, hi⟩) st (by omega)
        (fun k => by rw [hpres' _ (by omega)]; exact hX ⟨i, hi⟩ k)
        (hfit.of_le (by omega))
      have hmask_lt : vecMask (X ⟨i, hi⟩) < pow2d := vecMask_lt _
      have hstep : insertXStep ((d, arrBase), i) =
          (vecMaskProg (3 + i * d, d) >>= fun mask =>
            Memory.write (arrBase + mask) (i + 1) >>= fun _ => pure (i + 1)) := rfl
      refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; omega),
          hfit.of_le (by omega),
          by dsimp only; rw [hvm.2.2.2.2]; exact hfit.of_le (by omega), hvm.1⟩, ?_, ?_, le_rfl, ?_⟩
      · rw [hstep]
        refine validHistory_bind_step hvm.2.1 ?_
        rw [clientState_width, clientResult_width, hvm.2.2.2.1, hvm.2.2.2.2]
        exact validHistory_write_bind (by omega) (hfit.of_le (by omega)) (validHistory_pure w _ _)
      · rw [hstep, memoryCost_bind', clientState_width 0, hvm.2.2.2.1, hvm.2.2.2.2,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
        have := hvm.2.2.1; omega
      · rw [hstep, StateTransitionSpec.clientResult_bind, hvm.2.2.2.1, hvm.2.2.2.2,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
          StateTransitionSpec.clientState_bind, hvm.2.2.2.1, hvm.2.2.2.2,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
        refine ⟨rfl, hfr', fun a ha => ?_, fun m hm => ?_, fun i' hi' => ?_⟩
        · dsimp only; rw [Function.update_of_ne (by omega)]
          exact hpres' a ha
        · by_cases heq : m = vecMask (X ⟨i, hi⟩)
          · subst heq; right
            exact ⟨⟨i, hi⟩, Nat.lt_succ_self i, by dsimp only; rw [Function.update_self], rfl⟩
          · dsimp only; rw [Function.update_of_ne (by omega)]
            rcases hsound' m hm with h0 | ⟨i', hi', hval, hmk⟩
            · exact Or.inl h0
            · exact Or.inr ⟨i', by omega, hval, hmk⟩
        · by_cases heq : vecMask (X i') = vecMask (X ⟨i, hi⟩)
          · dsimp only; rw [heq, Function.update_self]; omega
          · dsimp only; rw [Function.update_of_ne (by omega)]
            by_cases hi'_eq : i'.val = i
            · exact absurd (congrArg (fun idx => vecMask (X idx)) (Fin.ext hi'_eq)) heq
            · exact hcomp' i' (by omega))
    0 s1 ⟨rfl, by rw [hs1_eq], fun a ha => by rw [hs1_eq]; simp [clear, show ¬(arrBase ≤ a ∧
      a < arrBase + pow2d) by omega],
      fun m hm => Or.inl (by rw [hs1_eq]; simp [clear, hm]),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
  let s2 := (Memory.spec 0).clientState s1 (iterate insertXStep (d, arrBase) n 0)
  -- Step 3: `yatesOuterStep` loop
  let InvOut : ℕ → ℕ → Memory.State → Prop := fun b p2b st =>
    p2b = 2 ^ b ∧ st.frontier = arrBase + pow2d ∧
    (∀ a < arrBase, st.mem a = s₀.mem a) ∧
    (∀ m < pow2d, st.mem (arrBase + m) = 0 ∨
      ∃ i : Fin n, st.mem (arrBase + m) = i.val + 1 ∧ SubmaskUpTo d b (vecMask (X i)) m) ∧
    (∀ m < pow2d, (∃ i : Fin n, SubmaskUpTo d b (vecMask (X i)) m) → st.mem (arrBase + m) ≠ 0)
  have hitOut := iterate_spec_full (w := w) yatesOuterStep YatesOuterSafe
    (fun x _ => Prod.snd (Prod.fst x)) (arrBase, pow2d) (3 * pow2d) pow2d d InvOut
    (fun b hb p2b st hinv => by
      obtain ⟨rfl, hfr', hpres', hsound', hcomp'⟩ := hinv
      have hp2b_pos : 2 ^ b ≠ 0 := (Nat.two_pow_pos b).ne'
      have hp2b_le : 2 ^ b + 2 ^ b ≤ pow2d := by
        rw [← Nat.two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by decide) hb
      let InvIn : ℕ → ℕ → Memory.State → Prop := fun mDone mCur st1 =>
        mDone = mCur ∧ st1.frontier = arrBase + pow2d ∧
        (∀ a < arrBase, st1.mem a = s₀.mem a) ∧
        (∀ m, mDone ≤ m → m < pow2d → st1.mem (arrBase + m) = st.mem (arrBase + m)) ∧
        (∀ m < pow2d, bitAt m b = 0 → st1.mem (arrBase + m) = st.mem (arrBase + m)) ∧
        (∀ m < mDone, st1.mem (arrBase + m) = 0 ∨
          ∃ i : Fin n, st1.mem (arrBase + m) = i.val + 1 ∧
            SubmaskUpTo d (b + 1) (vecMask (X i)) m) ∧
        (∀ m < mDone, (∃ i : Fin n, SubmaskUpTo d (b + 1) (vecMask (X i)) m) →
          st1.mem (arrBase + m) ≠ 0)
      have hitIn := iterate_spec_full (w := w) yatesInnerStep YatesInnerSafe (fun _ _ => 0)
        (arrBase, 2 ^ b) 3 0 pow2d InvIn
        (fun m hm mCur st1 hinv1 => by
          obtain ⟨rfl, hfr1, hpres1, hge1, hbit0, hsound1, hcomp1⟩ := hinv1
          have hstep : yatesInnerStep ((arrBase, 2 ^ b), m) =
              (if (m / 2 ^ b) % 2 = 1 then
                Memory.read (arrBase + m) >>= fun cur =>
                  if cur = 0 then
                    Memory.read (arrBase + (m - 2 ^ b)) >>= fun sub =>
                      Memory.write (arrBase + m) sub >>= fun _ => pure (m + 1)
                  else pure (m + 1)
               else pure (m + 1)) := rfl
          have hsub_le : m - 2 ^ b ≤ m := Nat.sub_le m (2 ^ b)
          have hsafe_in : YatesInnerSafe w ((arrBase, 2 ^ b), m) st1 :=
            ⟨hp2b_pos, hfit.of_le (by omega), hfit.of_le (by dsimp only; omega),
              hfit.of_le (by omega), fun h1 => (bitAt_sub_pow_self h1).1⟩
          refine ⟨hsafe_in, ?_, ?_, le_rfl, ?_⟩
          · rw [hstep]
            split_ifs with hbit
            · obtain ⟨hge_m, _, _⟩ := bitAt_sub_pow_self hbit
              refine validHistory_read_bind (by omega) ?_
              split_ifs
              · exact validHistory_read_bind (by omega)
                  (validHistory_write_bind (by omega) (by
                    have hval := hsound' (m - 2 ^ b) (by omega)
                    have hsub_eq := hbit0 (m - 2 ^ b) (by omega) (bitAt_sub_pow_self hbit).2.1
                    rw [hsub_eq]
                    rcases hval with h0 | ⟨i, hvi, _⟩
                    · rw [h0]; exact fits_zero w
                    · rw [hvi]; exact hfit.of_le (by have := i.isLt; omega))
                    (validHistory_pure w _ _))
              · exact validHistory_pure w _ _
            · exact validHistory_pure w _ _
          · rw [hstep]
            split_ifs with hbit
            · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
              split_ifs
              · rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
                  memoryCost_bind', memoryCost_write, memoryCost_pure]
              · rw [memoryCost_pure]; omega
            · rw [memoryCost_pure]; omega
          · rw [hstep]
            split_ifs with hbit
            · obtain ⟨hge_m, hsub0, hother⟩ := bitAt_sub_pow_self hbit
              have hcur_eq : st1.mem (arrBase + m) = st.mem (arrBase + m) := hge1 m le_rfl hm
              have hsub_eq : st1.mem (arrBase + (m - 2 ^ b)) = st.mem (arrBase + (m - 2 ^ b)) :=
                hbit0 (m - 2 ^ b) (by omega) hsub0
              by_cases hcur0 : st1.mem (arrBase + m) = 0
              · rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
                simp only [hcur0, ↓reduceIte]
                rw [StateTransitionSpec.clientState_bind, clientState_read,
                  clientResult_read, StateTransitionSpec.clientState_bind, clientState_write,
                  StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_bind,
                  clientState_read, clientResult_read]
                simp only [hcur0, ↓reduceIte]
                rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
                  StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
                refine ⟨rfl, hfr1, fun a ha => by
                    dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres1 a ha,
                  fun m' hm1 hm2 => by
                    dsimp only; rw [Function.update_of_ne (by omega)]
                    exact hge1 m' (by omega) hm2,
                  fun m' hm' h0' => by
                    have hne : m' ≠ m := fun h => by subst h; unfold bitAt at h0'; omega
                    dsimp only; rw [Function.update_of_ne (by omega)]
                    exact hbit0 m' hm' h0',
                  fun m' hm' => ?_, fun m' hm' hex' => ?_⟩
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | hm'_eq
                  · dsimp only; rw [Function.update_of_ne (by omega)]
                    exact hsound1 m' hlt
                  · subst m'; dsimp only; rw [Function.update_self, hsub_eq]
                    rcases hsound' (m - 2 ^ b) (by omega) with h0 | ⟨i, hvi, hsm⟩
                    · exact Or.inl h0
                    · exact Or.inr ⟨i, hvi, (submaskUpTo_step hb hbit).mpr (Or.inr hsm)⟩
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | hm'_eq
                  · dsimp only; rw [Function.update_of_ne (by omega)]
                    exact hcomp1 m' hlt hex'
                  · subst m'; dsimp only; rw [Function.update_self, hsub_eq]
                    obtain ⟨i, hsm⟩ := hex'
                    rcases (submaskUpTo_step hb hbit).mp hsm with h1 | h2
                    · exact absurd (hcur_eq.symm.trans hcur0) (hcomp' m hm ⟨i, h1⟩)
                    · exact hcomp' (m - 2 ^ b) (by omega) ⟨i, h2⟩
              · rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
                simp only [hcur0, ↓reduceIte]
                rw [StateTransitionSpec.clientState_pure,
                  StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
                simp only [hcur0, ↓reduceIte]
                rw [StateTransitionSpec.clientResult_pure]
                refine ⟨rfl, hfr1, hpres1, fun m' hm1 hm2 => hge1 m' (by omega) hm2, hbit0,
                  fun m' hm' => ?_, fun m' hm' hex' => ?_⟩
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | hm'_eq
                  · exact hsound1 m' hlt
                  · subst m'; rw [hcur_eq]
                    rcases hsound' m hm with h0 | ⟨i, hvi, hsm⟩
                    · exact Or.inl h0
                    · exact Or.inr ⟨i, hvi, (submaskUpTo_step hb hbit).mpr (Or.inl hsm)⟩
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | hm'_eq
                  · exact hcomp1 m' hlt hex'
                  · subst m'; exact hcur0
            · rw [StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
              have hbit0_m : bitAt m b = 0 := by unfold bitAt at hbit ⊢; omega
              have hcur_eq : st1.mem (arrBase + m) = st.mem (arrBase + m) := hge1 m le_rfl hm
              have hiff_b0 : ∀ a, SubmaskUpTo d (b + 1) a m ↔ SubmaskUpTo d b a m := fun a => by
                constructor
                · intro ⟨hlo, hhi⟩
                  refine ⟨fun k hk => hlo k (by omega), fun k hk1 hk2 => ?_⟩
                  rcases eq_or_lt_of_le hk1 with hkb | hgt
                  · subst k; have := hlo b (Nat.lt_succ_self b); omega
                  · exact hhi k (by omega) hk2
                · intro ⟨hlo, hhi⟩
                  refine ⟨fun k hk => ?_, fun k hk1 hk2 => hhi k (by omega) hk2⟩
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkb
                  · exact hlo k hlt
                  · subst k; rw [hhi b le_rfl hb]
              refine ⟨rfl, hfr1, hpres1, fun m' hm1 hm2 => hge1 m' (by omega) hm2, hbit0,
                fun m' hm' => ?_, fun m' hm' hex' => ?_⟩
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | hm'_eq
                · exact hsound1 m' hlt
                · subst m'; rw [hcur_eq]
                  rcases hsound' m hm with h0 | ⟨i, hvi, hsm⟩
                  · exact Or.inl h0
                  · exact Or.inr ⟨i, hvi, (hiff_b0 _).mpr hsm⟩
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | hm'_eq
                · exact hcomp1 m' hlt hex'
                · subst m'; rw [hcur_eq]
                  obtain ⟨i, hsm⟩ := hex'
                  exact hcomp' m hm ⟨i, (hiff_b0 _).mp hsm⟩)
        0 st ⟨rfl, hfr', hpres', fun _ _ _ => rfl, fun _ _ _ => rfl,
          fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
      have hstep : yatesOuterStep ((arrBase, pow2d), 2 ^ b) =
          (iterate yatesInnerStep (arrBase, 2 ^ b) pow2d 0 >>= fun _ => pure (2 ^ b + 2 ^ b)) := rfl
      refine ⟨⟨hfit.of_le (by omega), hitIn.1⟩, ?_, ?_, le_rfl, ?_⟩
      · rw [hstep]; exact validHistory_bind_step hitIn.2.1 (validHistory_pure w _ _)
      · rw [hstep, memoryCost_bind', memoryCost_pure, Nat.add_zero]
        have := hitIn.2.2.1; omega
      · rw [hstep, StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
        refine ⟨by rw [pow_succ']; omega, hitIn.2.2.2.2.2.1, hitIn.2.2.2.2.2.2.1,
          hitIn.2.2.2.2.2.2.2.2.2.1, hitIn.2.2.2.2.2.2.2.2.2.2⟩)
    1 s2 ⟨rfl, hitX.2.2.2.2.2.1, hitX.2.2.2.2.2.2.1,
      fun m hm => by
        rcases hitX.2.2.2.2.2.2.2.1 m hm with h0 | ⟨i, _, hvi, hmk⟩
        · exact Or.inl h0
        · exact Or.inr ⟨i, hvi, fun _ h => absurd h (Nat.not_lt_zero _), fun k _ _ => by rw [hmk]⟩,
      fun m hm ⟨i, _, hhi⟩ => by
        have hmk : vecMask (X i) = m :=
          eq_of_bitAt_eq (vecMask_lt _) hm (fun k hk => hhi k (Nat.zero_le _) hk)
        rw [← hmk]; exact hitX.2.2.2.2.2.2.2.2 i i.isLt⟩
  let s3 := (Memory.spec 0).clientState s2 (iterate yatesOuterStep (arrBase, pow2d) d 1)
  -- Step 4: `queryYStep` loop
  let InvQ : ℕ → (ℕ × ℕ) → Memory.State → Prop := fun jDone cur st =>
    st = s3 ∧ cur.1 = jDone ∧
    (cur.2 = 0 → ∀ (i j : Fin n), j.val < jDone → bitInnerProd (X i) (Y j) ≠ 0) ∧
    (cur.2 ≠ 0 → ∃ i j : Fin n, cur.2 = 1 + i.val * n + j.val ∧ bitInnerProd (X i) (Y j) = 0)
  have hitQ := iterate_spec_full (w := w) queryYStep QueryYStepSafe
    (fun x _ => Prod.snd (Prod.fst (Prod.fst x)))
    ((n, d), (arrBase, pow2d)) (d + 1) d n InvQ
    (fun j hj cur st hinvq => by
      obtain ⟨hst, hcur1, hzero, hnz⟩ := hinvq
      subst st
      rcases cur with ⟨j', ans⟩
      dsimp only at hcur1 hzero hnz; subst j'
      have hj_nd : (j + 1) * d ≤ n * d := Nat.mul_le_mul_right d hj
      rw [Nat.add_one_mul] at hj_nd
      have hvm := vecMaskProg_spec (w := w) (base := 3 + n * d + j * d) (Y ⟨j, hj⟩) s3
        (by rw [hitOut.2.2.2.2.2.1]; omega)
        (fun k => by rw [hitOut.2.2.2.2.2.2.1 _ (by omega)]; exact hY ⟨j, hj⟩ k)
        (hfit.of_le (by omega))
      set comp := pow2d - 1 - vecMask (Y ⟨j, hj⟩)
      have hcomp_lt : comp < pow2d := by have := vecMask_lt (Y ⟨j, hj⟩); omega
      have hstep : queryYStep (((n, d), (arrBase, pow2d)), (j, ans)) =
          (if ans = 0 then
            vecMaskProg (3 + n * d + j * d, d) >>= fun mask =>
              Memory.read (arrBase + (pow2d - 1 - mask)) >>= fun v =>
                pure (j + 1, if v = 0 then 0 else 1 + (v - 1) * n + j)
           else pure (j + 1, ans)) := rfl
      refine ⟨⟨hfit.of_le (by dsimp only; omega), fun _ => ⟨hfit.of_le (by omega),
          hfit.of_le (by dsimp only; omega),
          hpow_pos, by dsimp only; rw [hvm.2.2.2.2]; have := vecMask_lt (Y ⟨j, hj⟩); omega,
          by dsimp only; rw [hvm.2.2.2.2]; exact hfit.of_le (by omega),
          fun hv => by
            dsimp only at hv ⊢; rw [hvm.2.2.2.1, hvm.2.2.2.2] at hv ⊢
            rcases hitOut.2.2.2.2.2.2.2.1 comp hcomp_lt with h0 | ⟨i, hvi, _⟩
            · exact absurd h0 hv
            · rw [hvi, Nat.add_sub_cancel]
              have hm : i.val * n ≤ n * n := Nat.mul_le_mul_right n i.isLt.le
              exact ⟨hfit.of_le (by have := i.isLt; omega), hfit.of_le (by omega)⟩,
          hvm.1⟩⟩, ?_, ?_, le_rfl, ?_⟩
      · rw [hstep]
        split_ifs
        · refine validHistory_bind_step hvm.2.1 ?_
          rw [clientState_width, clientResult_width, hvm.2.2.2.1, hvm.2.2.2.2]
          exact validHistory_read_bind (by rw [hitOut.2.2.2.2.2.1]; omega) (validHistory_pure w _ _)
        · exact validHistory_pure w _ _
      · rw [hstep]
        split_ifs
        · rw [memoryCost_bind', clientState_width 0, hvm.2.2.2.1, hvm.2.2.2.2,
            memoryCost_bind', memoryCost_read, memoryCost_pure]
          have := hvm.2.2.1; omega
        · rw [memoryCost_pure]; omega
      · rw [hstep]
        split_ifs with hans0
        · rw [StateTransitionSpec.clientState_bind, hvm.2.2.2.1, hvm.2.2.2.2,
            StateTransitionSpec.clientState_bind, clientState_read,
            StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_bind,
            hvm.2.2.2.1, hvm.2.2.2.2, StateTransitionSpec.clientResult_bind, clientResult_read,
            StateTransitionSpec.clientResult_pure]
          refine ⟨rfl, rfl, fun hnew0 i j0 hj0 => ?_, fun hnew_nz => ?_⟩
          · by_cases hv0 : s3.mem (arrBase + comp) = 0
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hj0 with hlt | hj_eq
              · exact hzero hans0 i j0 hlt
              · intro horth
                have hjeq : j0 = ⟨j, hj⟩ := Fin.ext hj_eq
                subst hjeq
                have hsm := (bitInnerProd_eq_zero_iff_submask (X i) (Y ⟨j, hj⟩)).mp horth
                exact hitOut.2.2.2.2.2.2.2.2 comp hcomp_lt ⟨i, hsm⟩ hv0
            · dsimp only [comp] at hv0; simp [hv0] at hnew0
          · by_cases hv0 : s3.mem (arrBase + comp) = 0
            · dsimp only [comp] at hv0; simp [hv0] at hnew_nz
            · dsimp only [comp] at hv0; simp only [hv0, ↓reduceIte]
              rcases hitOut.2.2.2.2.2.2.2.1 comp hcomp_lt with h0 | ⟨i, hvi, hsm⟩
              · exact absurd h0 hv0
              · refine ⟨i, ⟨j, hj⟩, by rw [hvi]; simp, ?_⟩
                exact (bitInnerProd_eq_zero_iff_submask (X i) (Y ⟨j, hj⟩)).mpr hsm
        · rw [StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
          exact ⟨rfl, rfl, fun h => absurd h hans0, fun _ => hnz hans0⟩)
    (0, 0) s3 ⟨rfl, rfl, fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun h => absurd rfl h⟩
  have hprog : yatesOVProg 0 =
      (yatesAllocProg 0 >>= fun info =>
        iterate insertXStep (Prod.snd (Prod.fst info), Prod.fst (Prod.snd info))
          (Prod.fst (Prod.fst info)) 0 >>= fun _ =>
        iterate yatesOuterStep (Prod.fst (Prod.snd info), Prod.snd (Prod.snd info))
          (Prod.snd (Prod.fst info)) 1 >>= fun _ =>
        iterate queryYStep info (Prod.fst (Prod.fst info)) (0,
          0) >>= fun res => pure (Prod.snd res)) :=
    rfl
  refine ⟨⟨hfit.of_le (by omega), ⟨hfit.of_le (by omega), hm2 ▸ hpow_sp.1⟩,
      by rw [halloc_res]; exact hitX.1,
      by rw [halloc_res]; exact hitOut.1,
      by rw [halloc_res]; exact hitQ.1⟩, ?_, ?_, ?_, ?_⟩
  · rw [hprog]
    refine validHistory_bind_step halloc_vh ?_
    rw [clientState_width, clientResult_width, halloc_res]
    refine validHistory_bind_step hitX.2.1 ?_
    rw [clientState_width]
    refine validHistory_bind_step hitOut.2.1 ?_
    rw [clientState_width]
    exact validHistory_bind_step hitQ.2.1 (validHistory_pure w _ _)
  · rw [hprog, memoryCost_bind', halloc_mc, clientState_width 0, halloc_res,
      memoryCost_bind', clientState_width 0, memoryCost_bind', clientState_width 0,
      memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have h1 : memoryCost (iterate insertXStep (d, arrBase) n 0) s1 ≤ n * (d + 1) := hitX.2.2.1
    have h2 : memoryCost (iterate yatesOuterStep (arrBase, pow2d) d 1) s2 ≤ d * (3 * pow2d) :=
      hitOut.2.2.1
    have h3 : memoryCost (iterate queryYStep ((n, d), (arrBase, pow2d)) n (0, 0)) s3 ≤
        n * (d + 1) := hitQ.2.2.1
    have hmul1 : d * (3 * pow2d) + pow2d ≤ 4 * (d + 1) * pow2d := by
      have ha : 4 * (d + 1) * pow2d = 4 * (d * pow2d) + 4 * pow2d := by ring
      have hb : d * (3 * pow2d) = 3 * (d * pow2d) := by ring
      omega
    have hmul2 : n * (d + 1) + n * (d + 1) ≤ 4 * n * (d + 1) := by
      have : 4 * n * (d + 1) = 4 * (n * (d + 1)) := Nat.mul_assoc _ _ _
      omega
    change 3 + pow2d + (memoryCost (iterate insertXStep (d, arrBase) n 0) s1 +
      (memoryCost (iterate yatesOuterStep (arrBase, pow2d) d 1) s2 +
        memoryCost (iterate queryYStep ((n, d), (arrBase, pow2d)) n (0, 0)) s3)) ≤
      4 * (d + 1) * pow2d + 4 * n * (d + 1) + 4
    omega
  · dsimp only [yatesOVWork]; rw [halloc_res, hm2]
    change d + n * (d + 1) + d * (pow2d + 1) + n * (d + 1) ≤
      2 * (d + 1) * pow2d + 4 * n * (d + 1) + 4
    have hd1 : d * (pow2d + 1) + d ≤ 2 * (d + 1) * pow2d + 4 := by
      have h0 : d ≤ pow2d := Nat.lt_two_pow_self.le
      have h1 : d ≤ d * pow2d := Nat.le_mul_of_pos_right d hpow_pos
      have h2 : d * (pow2d + 1) = d * pow2d + d := by ring
      have h3 : 2 * (d + 1) * pow2d = 2 * (d * pow2d) + 2 * pow2d := by ring
      omega
    have hn1 : n * (d + 1) + n * (d + 1) ≤ 4 * n * (d + 1) := by
      have : 4 * n * (d + 1) = 4 * (n * (d + 1)) := Nat.mul_assoc _ _ _
      omega
    omega
  · rw [hprog, StateTransitionSpec.clientResult_bind, halloc_res,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
    obtain ⟨_, _, hzero, hnz⟩ := hitQ.2.2.2.2
    set ans := ((Memory.spec 0).clientResult s3
      (iterate queryYStep ((n, d), (arrBase, pow2d)) n (0, 0))).2
    by_cases h0 : ans = 0
    · rw [h0, decodeOVOutput_zero, ovAccepts_none]
      exact fun i j => hzero h0 i j j.isLt
    · obtain ⟨i, j, hval, horth⟩ := hnz h0
      rw [hval, decodeOVOutput_pair, ovAccepts_some]; exact horth

/-- **Standalone Yates OV Word-RAM Program**: a single uniform, width-blind, rand-free
`Program .standard R` that solves OV with zero error on every `(X, Y : Fin n → Fin d → Bool)` in
`O((d + 1) * 2^d + n * (d + 1))` steps. -/
theorem yatesOVProgram_spec :
    ∃ R C : ℕ, ∃ prog : Program .standard R, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (W n d : ℕ) (X Y : Fin n → Fin d → Bool),
        Fits W (4 * (n * d) + 4 * 2 ^ d + n * n + 4 * n + 4 * d + 64) →
        ∃ out t,
          Executes W prog (State.init (vecPairInput X Y)) out t ∧
          t ≤ C * ((d + 1) * 2 ^ d + n * (d + 1) + 1) ∧
          ovAccepts (X, Y) (decodeOVOutput n out) := by
  obtain ⟨nAux, C_y, emitY, hY⟩ := yatesOVProg_realizes
  let rY := 1 + 1 + (1 + nAux + 1)
  let R := 2 + rY
  let zeroReg : Fin R := ⟨0, by omega⟩
  let oneReg : Fin R := ⟨1, by omega⟩
  let yBank : Fin rY → Fin R := fun i => ⟨2 + i.val, by omega⟩
  let yFr : Fin rY := ⟨0, by omega⟩
  let ySrc : Fin 1 → Fin rY := fun i => ⟨1 + i.val, by omega⟩
  let yTmp : Fin (1 + nAux + 1) → Fin rY := fun j => ⟨2 + j.val, by omega⟩
  let yOut : Fin rY := yTmp (Fin.castAdd (nAux + 1) (0 : Fin 1))
  let yCode : Code .standard rY := (emitY yFr ySrc yTmp).mapSimulates .exactStandard
  let prepCode : Code .standard R :=
    .seq (.op (.const zeroReg 0)) <|
    .seq (.op (.const oneReg 1)) <|
    .seq (.op (.load (yBank yFr) zeroReg)) <|
    .seq (.op (.bin .add (yBank yFr) (yBank yFr) oneReg))
         (.op (.const (yBank (ySrc 0)) 0))
  let fullCode : Code .standard R := .seq prepCode (yCode.rename yBank)
  let prog : Program .standard R := stripRand (fullCode.program (yBank yOut))
  have hy_inj : yBank.Injective := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; simp [yBank] at this; omega)
  have hnw_y : ¬yCode.ReadsWidth := fun hr =>
    (hY yFr ySrc yTmp
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [yTmp] at this; omega))
      (fun i j h => by have := congrArg Fin.val h; simp [ySrc, yTmp] at this; omega)
      (fun j h => by have := congrArg Fin.val h; simp [yTmp, yFr] at this)
      (fun i h => by have := congrArg Fin.val h; simp [ySrc, yFr] at this)).1
      (Code.readsWidth_of_mapSimulates .exactStandard hr)
  have hnw_full : ¬fullCode.ReadsWidth := by
    simp [fullCode, prepCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, Code.readsWidth_rename, hnw_y]
  refine ⟨R, 10 * C_y + 10, prog,
    not_readsWidth_stripRand (Code.not_readsWidth_program hnw_full _), isRandFree_stripRand _, ?_⟩
  intro W n d X Y hfit
  have hin : InputFits W (vecPairInput X Y) :=
    vecPairInput_inputFits X Y (hfit.of_le (by omega))
  have hx0_bd : (Data.init (vecPairInput X Y) : Data R).Bounded W := Data.Bounded.init hin
  let x0 : Data R := Data.init (vecPairInput X Y)
  have hs1 : ExecWithin (B := .standard) W (.op (.const zeroReg 0)) x0 (x0.set zeroReg 0) 1 :=
    ExecWithin.const (fits_zero W)
  let x1 := x0.set zeroReg 0
  have hs2 : ExecWithin (B := .standard) W (.op (.const oneReg 1)) x1 (x1.set oneReg 1) 1 :=
    ExecWithin.const (hfit.of_le (by omega))
  let x2 := x1.set oneReg 1
  have hx0_m0 : x0.mem 0 = 2 + 2 * (n * d) := by
    change (Data.init (r := 0) (vecPairInput X Y)).mem 0 = _
    rw [Data.init_mem_zero, vecPairInput_length]
  have hs3 : ExecWithin (B := .standard) W (.op (.load (yBank yFr) zeroReg))
      x2 (x2.set (yBank yFr) (2 + 2 * (n * d))) 1 := by
    have hne01 : zeroReg ≠ oneReg := fun h => by
      have := congrArg Fin.val h; simp [zeroReg, oneReg] at this
    have hr : x2.regs zeroReg = 0 := by simp [x2, x1, Data.set, hne01]
    have hm : x2.mem 0 = 2 + 2 * (n * d) := hx0_m0
    rw [← hm, ← hr]; exact ExecWithin.load
  let x3 := x2.set (yBank yFr) (2 + 2 * (n * d))
  have hs4 : ExecWithin (B := .standard) W (.op (.bin .add (yBank yFr) (yBank yFr) oneReg))
      x3 (x3.set (yBank yFr) (3 + 2 * (n * d))) 1 := by
    have h1 : x3.regs (yBank yFr) = 2 + 2 * (n * d) := by simp [x3, Data.set]
    have h2 : x3.regs oneReg = 1 := by
      have hne : oneReg ≠ yBank yFr := fun h => by
        have := congrArg Fin.val h; simp [oneReg, yBank] at this; omega
      simp [x3, x2, Data.set, hne]
    have hbin := ExecWithin.bin (w := W) (f := .add)
      (d := yBank yFr) (i := yBank yFr) (j := oneReg) (x := x3)
      (by simp only [BinOp.eval, h1, h2]; exact hfit.of_le (by omega))
    simpa only [BinOp.eval, h1, h2, show 2 + 2 * (n * d) + 1 = 3 + 2 * (n * d) by omega] using hbin
  let x4 := x3.set (yBank yFr) (3 + 2 * (n * d))
  have hs5 : ExecWithin (B := .standard) W (.op (.const (yBank (ySrc 0)) 0))
      x4 (x4.set (yBank (ySrc 0)) 0) 1 := ExecWithin.const (fits_zero W)
  let x5 := x4.set (yBank (ySrc 0)) 0
  have hx5_exec := hs1.seq (hs2.seq (hs3.seq (hs4.seq hs5)))
  have hx5_bd : x5.Bounded W := hx5_exec.bounded hx0_bd
  have hx5_fr : x5.regs (yBank yFr) = 3 + 2 * (n * d) := by
    have hne : yBank yFr ≠ yBank (ySrc 0) := fun h => by
      have := congrArg Fin.val (hy_inj h); simp [yFr, ySrc] at this
    simp [x5, x4, Data.set, hne]
  have hx5_src : ∀ i : Fin 1, x5.regs (yBank (ySrc i)) = wordWords 0 i := fun i => by
    fin_cases i; simp [x5, Data.set]
  let s₀ : Memory.State := ⟨x5.mem, 3 + 2 * (n * d)⟩
  have hsp := yatesOVProg_spec (w := W) X Y s₀ rfl (fun _ _ => rfl) hfit
  obtain ⟨y, hy_exec, _, _, hy_out, _⟩ :=
    exec_realized_bank (W := W) emitY hY yBank hy_inj 0 x5 hx5_bd (3 + 2 * (n * d))
      hx5_fr hx5_src hsp.1 hsp.2.1
  have hfull := hx5_exec.seq hy_exec
  obtain ⟨steps, hsteps, hrun⟩ := hfull
  have hrun_prog : Runs W prog (State.init (vecPairInput X Y)) ⟨fullCode.size, y⟩ steps := by
    have hr := hrun.runs (pc := 0) (p := fullCode.program (yBank yOut))
      (Program.Contains.self _).append_left
    simpa only [Nat.zero_add, State.init] using runs_stripRand hr
  have hhalt : step W prog ⟨fullCode.size, y⟩ = .halt (y.regs (yBank yOut)) :=
    step_stripRand_of_halt (step_halt (by simp [Code.program]))
  refine ⟨y.regs (yBank yOut), steps +
    1, ⟨⟨fullCode.size, y⟩, steps, hrun_prog, hhalt, rfl⟩, ?_, ?_⟩
  · have hmc := hsp.2.2.1; have hwk := hsp.2.2.2.1
    change steps + 1 ≤ _
    have hsum : memoryCost (yatesOVProg 0) s₀ + yatesOVWork 0 s₀ + 1 ≤
        10 * ((d + 1) * 2 ^ d + n * (d + 1) + 1) := by
      have h1 : 4 * (d + 1) * 2 ^ d = 4 * ((d + 1) * 2 ^ d) := Nat.mul_assoc _ _ _
      have h2 : 2 * (d + 1) * 2 ^ d = 2 * ((d + 1) * 2 ^ d) := Nat.mul_assoc _ _ _
      have h3 : 4 * n * (d + 1) = 4 * (n * (d + 1)) := Nat.mul_assoc _ _ _
      omega
    have hmul : C_y * (memoryCost (yatesOVProg 0) s₀ + yatesOVWork 0 s₀ + 1) ≤
        10 * C_y * ((d + 1) * 2 ^ d + n * (d + 1) + 1) := by
      calc _ ≤ C_y * (10 * ((d + 1) * 2 ^ d + n * (d + 1) + 1)) := Nat.mul_le_mul_left C_y hsum
        _ = _ := by ring
    have h10 : (10 * C_y + 10) * ((d + 1) * 2 ^ d + n * (d + 1) + 1) =
        10 * C_y * ((d + 1) * 2 ^ d + n * (d + 1) + 1) +
        10 * ((d + 1) * 2 ^ d + n * (d + 1) + 1) := Nat.add_mul _ _ _
    dsimp only [s₀] at hmul
    omega
  · rw [hy_out 0]; exact hsp.2.2.2.2

end Papers.arxiv_2410_22477
