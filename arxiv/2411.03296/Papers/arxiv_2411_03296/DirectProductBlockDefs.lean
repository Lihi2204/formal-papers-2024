module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03296.DirectProductNodes

import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Block State and Steep-Jump Definitions for Direct Product Compression

This module defines the dyadic steep-jump classifier (`dyadicBucket`, `safeRatio`, `steepBit`),
the per-block stopping state `BlockState` and its transition API (`init`, `stoppedA`, `stoppedB`,
`stopped`, `step`), and tree path utilities (`pathBitsFrom`, `walkState`, `finalState`) supporting
the block rejection sampler in `thm: direct product` ([BRWY13], `main.tex:1011-1016`) of *Quantum
Communication Advantage in TFNP* (`arXiv:2411.03296`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section BlockRejectionDefs

variable {X Y Z : Type*} [Fintype X] [Fintype Y]

/-- Dyadic bucket index `k : Fin L` such that `2^{-(k+1)} < t ≤ 2^{-k}`, if `2^{-L} < t ≤ 1`. -/
def dyadicBucket (L : ℕ) (t : ℝ) : Option (Fin L) :=
  have : Decidable (∃ k : Fin L, (2 : ℝ) ^ (-((k.1 + 1 : ℕ) : ℤ)) < t ∧
      t ≤ (2 : ℝ) ^ (-(k.1 : ℤ))) := Classical.propDecidable _
  if h : ∃ k : Fin L, (2 : ℝ) ^ (-((k.1 + 1 : ℕ) : ℤ)) < t ∧ t ≤ (2 : ℝ) ^ (-(k.1 : ℤ)) then
    some h.choose
  else none

theorem dyadicBucket_spec {L : ℕ} {t : ℝ} {k : Fin L} (h : dyadicBucket L t = some k) :
    (2 : ℝ) ^ (-((k.1 + 1 : ℕ) : ℤ)) < t ∧ t ≤ (2 : ℝ) ^ (-(k.1 : ℤ)) := by
  classical
  unfold dyadicBucket at h
  split_ifs at h with hex
  cases h; exact hex.choose_spec

theorem exists_dyadicBucket {L : ℕ} {t : ℝ} (hlt : (2 : ℝ) ^ (-(L : ℤ)) < t) (hle : t ≤ 1) :
    ∃ k : Fin L, dyadicBucket L t = some k := by
  classical
  have hex : ∃ k : Fin L, (2 : ℝ) ^ (-((k.1 + 1 : ℕ) : ℤ)) < t ∧ t ≤ (2 : ℝ) ^ (-(k.1 : ℤ)) := by
    induction L with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zpow_zero] at hlt; linarith
    | succ L ih =>
      by_cases htop : (2 : ℝ) ^ (-(L : ℤ)) < t
      · obtain ⟨k, hk1, hk2⟩ := ih htop
        exact ⟨⟨k.1, Nat.lt_succ_of_lt k.2⟩, hk1, hk2⟩
      · push Not at htop
        refine ⟨⟨L, Nat.lt_succ_self L⟩, hlt, htop⟩
  refine ⟨hex.choose, ?_⟩
  unfold dyadicBucket
  simp only [hex, ↓reduceDIte]

/-- Safe likelihood ratio `q(b) / r(b)` returning `0` when `r(b) = 0`. -/
@[expose] def safeRatio (q r : PMF Bool) (b : Bool) : ℝ :=
  if (r b).toReal = 0 then 0 else (q b).toReal / (r b).toReal

theorem safeRatio_nonneg (q r : PMF Bool) (b : Bool) : 0 ≤ safeRatio q r b := by
  unfold safeRatio; split_ifs
  · exact le_rfl
  · exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem ref_mul_safeRatio {q r : PMF Bool} (hsupp : q.support ⊆ r.support) (b : Bool) :
    (r b).toReal * safeRatio q r b = (q b).toReal := by
  unfold safeRatio
  by_cases h0 : (r b).toReal = 0
  · simp only [h0, ↓reduceIte, mul_zero]
    have hr0 : r b = 0 := by
      by_contra hne
      exact (ENNReal.toReal_pos hne (PMF.apply_ne_top _ _)).ne' h0
    have hq0 : q b = 0 := by
      by_contra hne
      have := hsupp ((PMF.mem_support_iff _ _).mpr hne)
      exact (PMF.mem_support_iff _ _).mp this hr0
    simp [hq0]
  · simp only [h0, ↓reduceIte]
    exact mul_div_cancel₀ _ h0

/-- Unique steep-jump `(bit, bucket)` of `(q, r)` when some bit satisfies `4 * r(b) < q(b)`. -/
@[expose] def steepBit (L : ℕ) (q r : PMF Bool) : Option (Bool × Fin L) :=
  if 4 * (r false).toReal < (q false).toReal then
    (dyadicBucket L (q false).toReal).map (false, ·)
  else if 4 * (r true).toReal < (q true).toReal then
    (dyadicBucket L (q true).toReal).map (true, ·)
  else none

theorem not_both_steep (q r : PMF Bool) :
    ¬(4 * (r false).toReal < (q false).toReal ∧ 4 * (r true).toReal < (q true).toReal) := by
  rintro ⟨h1, h2⟩
  have hq : (q false).toReal + (q true).toReal = 1 := by
    simpa [Fintype.sum_bool, add_comm] using PMF.sum_toReal q
  have hr : (r false).toReal + (r true).toReal = 1 := by
    simpa [Fintype.sum_bool, add_comm] using PMF.sum_toReal r
  linarith

theorem steepBit_spec {L : ℕ} {q r : PMF Bool} {b : Bool} {k : Fin L}
    (h : steepBit L q r = some (b, k)) :
    4 * (r b).toReal < (q b).toReal ∧
      (2 : ℝ) ^ (-((k.1 + 1 : ℕ) : ℤ)) < (q b).toReal ∧
      (q b).toReal ≤ (2 : ℝ) ^ (-(k.1 : ℤ)) := by
  unfold steepBit at h
  split_ifs at h with hf ht
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨k', hk', hEq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨hf, dyadicBucket_spec hk'⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨k', hk', hEq⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨ht, dyadicBucket_spec hk'⟩

theorem steepBit_of_four_lt {L : ℕ} {ε : ℝ} (_hε : ε < 1 / 2)
    (hL : (2 : ℝ) ^ (-(L : ℤ)) ≤ ε) {q r : PMF Bool}
    (hclip : ∀ b : Bool, (q b).toReal = 0 ∨ ε < (q b).toReal)
    {b : Bool} (h4 : 4 * (r b).toReal < (q b).toReal) :
    ∃ k : Fin L, steepBit L q r = some (b, k) := by
  have hq_pos : 0 < (q b).toReal := lt_of_le_of_lt (by positivity) h4
  have hq_gt : (2 : ℝ) ^ (-(L : ℤ)) < (q b).toReal := by
    rcases hclip b with h0 | hgt
    · linarith
    · exact lt_of_le_of_lt hL hgt
  have hq_le1 : (q b).toReal ≤ 1 := by
    have hsum : (q false).toReal + (q true).toReal = 1 := by
      simpa [Fintype.sum_bool, add_comm] using PMF.sum_toReal q
    cases b <;> linarith [ENNReal.toReal_nonneg (a := q false), ENNReal.toReal_nonneg (a := q true)]
  obtain ⟨k, hk⟩ := exists_dyadicBucket hq_gt hq_le1
  refine ⟨k, ?_⟩
  unfold steepBit
  cases b
  · simp [h4, hk]
  · have hnf : ¬4 * (r false).toReal < (q false).toReal := fun hf =>
      not_both_steep q r ⟨hf, h4⟩
    simp [hnf, h4, hk]

theorem safeRatio_le_four_of_not_steep {L : ℕ} {ε : ℝ} (hε : ε < 1 / 2)
    (hL : (2 : ℝ) ^ (-(L : ℤ)) ≤ ε) {q r : PMF Bool}
    (hclip : (q = r) ∨ ∀ b : Bool, (q b).toReal = 0 ∨ ε < (q b).toReal)
    {b : Bool} (hnot : ∀ k : Fin L, steepBit L q r ≠ some (b, k)) :
    safeRatio q r b ≤ 4 := by
  unfold safeRatio
  split_ifs with hr0
  · norm_num
  · have hr_pos : 0 < (r b).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr0)
    rw [div_le_iff₀ hr_pos]
    by_contra hgt
    push Not at hgt
    rcases hclip with rfl | hcl
    · linarith
    · have h4 : 4 * (r b).toReal < (q b).toReal := by linarith
      obtain ⟨k, hk⟩ := steepBit_of_four_lt hε hL hcl h4
      exact hnot k hk

/-- Per-block state tracking Alice and Bob likelihood ratios, dyadic steep-jump counters, and
steep-jump stopping flags. -/
structure BlockState (L : ℕ) where
  /-- Alice's cumulative likelihood ratio on the current block. -/
  rA : ℝ
  /-- Bob's cumulative likelihood ratio on the current block. -/
  rB : ℝ
  /-- Alice's dyadic steep-jump counters indexed by bucket `k : Fin L`. -/
  cA : Fin L → ℕ
  /-- Bob's dyadic steep-jump counters indexed by bucket `k : Fin L`. -/
  cB : Fin L → ℕ
  /-- Flag set when Alice triggers a steep jump. -/
  steepA : Bool
  /-- Flag set when Bob triggers a steep jump. -/
  steepB : Bool

namespace BlockState

/-- Initial block state with unit likelihood ratios, zero counters, and cleared steep flags. -/
@[expose] def init (L : ℕ) : BlockState L := ⟨1, 1, fun _ => 0, fun _ => 0, false, false⟩

@[simp] theorem init_rA (L : ℕ) : (init L).rA = 1 := rfl
@[simp] theorem init_rB (L : ℕ) : (init L).rB = 1 := rfl
@[simp] theorem init_cA (L : ℕ) (k : Fin L) : (init L).cA k = 0 := rfl
@[simp] theorem init_cB (L : ℕ) (k : Fin L) : (init L).cB k = 0 := rfl
@[simp] theorem init_steepA (L : ℕ) : (init L).steepA = false := rfl
@[simp] theorem init_steepB (L : ℕ) : (init L).steepB = false := rfl

/-- Alice's local stopping condition (depends only on `(v, rA, cA, steepA)`). -/
@[expose] def stoppedA {p : Protocol X Y Z} {L : ℕ} (v : ProtocolNode p) (st : BlockState L) :
    Bool :=
  have : Decidable (4 < st.rA) := Classical.propDecidable _
  v.isLeaf || decide (4 < st.rA) || decide (∃ k : Fin L, 2 ^ (k.1 + 1) ≤ st.cA k) || st.steepA

omit [Fintype X] [Fintype Y] in
theorem stoppedA_eq {p : Protocol X Y Z} {L : ℕ} (v : ProtocolNode p) (st : BlockState L) :
    stoppedA v st =
      (v.isLeaf || @decide (4 < st.rA) (Classical.propDecidable _) ||
        decide (∃ k : Fin L, 2 ^ (k.1 + 1) ≤ st.cA k) || st.steepA) := rfl

/-- Bob's local stopping condition (depends only on `(v, rB, cB, steepB)`). -/
@[expose] def stoppedB {p : Protocol X Y Z} {L : ℕ} (v : ProtocolNode p) (st : BlockState L) :
    Bool :=
  have : Decidable (4 < st.rB) := Classical.propDecidable _
  v.isLeaf || decide (4 < st.rB) || decide (∃ k : Fin L, 2 ^ (k.1 + 1) ≤ st.cB k) || st.steepB

omit [Fintype X] [Fintype Y] in
theorem stoppedB_eq {p : Protocol X Y Z} {L : ℕ} (v : ProtocolNode p) (st : BlockState L) :
    stoppedB v st =
      (v.isLeaf || @decide (4 < st.rB) (Classical.propDecidable _) ||
        decide (∃ k : Fin L, 2 ^ (k.1 + 1) ≤ st.cB k) || st.steepB) := rfl

/-- Combined block stopping condition: `stoppedA ∨ stoppedB`. -/
@[expose] def stopped {p : Protocol X Y Z} {L : ℕ} (v : ProtocolNode p) (st : BlockState L) :
    Bool :=
  stoppedA v st || stoppedB v st

omit [Fintype X] [Fintype Y] in
theorem stopped_eq {p : Protocol X Y Z} {L : ℕ} (v : ProtocolNode p) (st : BlockState L) :
    stopped v st = (stoppedA v st || stoppedB v st) := rfl

omit [Fintype X] [Fintype Y] in
theorem stopped_init_eq_isLeaf {p : Protocol X Y Z} {L : ℕ} (v : ProtocolNode p) :
    stopped v (init L) = v.isLeaf := by
  classical
  have h4 : ¬(4 : ℝ) < 1 := by norm_num
  cases h : v.isLeaf <;> simp [stopped, stoppedA, stoppedB, init, h, h4]

omit [Fintype X] [Fintype Y] in
theorem isLeaf_eq_false_of_not_stopped {p : Protocol X Y Z} {L : ℕ} {v : ProtocolNode p}
    {st : BlockState L} (h : stopped v st ≠ true) : v.isLeaf = false := by
  cases hl : v.isLeaf
  · rfl
  · exfalso; apply h; simp [stopped, stoppedA, hl]

/-- One step update of `BlockState` from node `v` along bit `b`. -/
@[expose] def step {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) (b : Bool) (st : BlockState L) : BlockState L :=
  let r := ProtocolNode.refBit D v
  if v.isBobNode then
    let qB := ProtocolNode.bitB D j ε K_max y v
    match steepBit L qB r with
    | some (bStar, k) =>
        { st with
          rB := st.rB * safeRatio qB r b
          cB := Function.update st.cB k (st.cB k + 1)
          steepB := (b == bStar) }
    | none =>
        { st with rB := st.rB * safeRatio qB r b }
  else
    let qA := ProtocolNode.bitA D j ε K_max x v
    match steepBit L qA r with
    | some (bStar, k) =>
        { st with
          rA := st.rA * safeRatio qA r b
          cA := Function.update st.cA k (st.cA k + 1)
          steepA := (b == bStar) }
    | none =>
        { st with rA := st.rA * safeRatio qA r b }

theorem step_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) (b : Bool) (st : BlockState L) :
    step D j ε K_max L x y v b st =
      let r := ProtocolNode.refBit D v
      if v.isBobNode then
        let qB := ProtocolNode.bitB D j ε K_max y v
        match steepBit L qB r with
        | some (bStar, k) =>
            { st with
              rB := st.rB * safeRatio qB r b
              cB := Function.update st.cB k (st.cB k + 1)
              steepB := (b == bStar) }
        | none =>
            { st with rB := st.rB * safeRatio qB r b }
      else
        let qA := ProtocolNode.bitA D j ε K_max x v
        match steepBit L qA r with
        | some (bStar, k) =>
            { st with
              rA := st.rA * safeRatio qA r b
              cA := Function.update st.cA k (st.cA k + 1)
              steepA := (b == bStar) }
        | none =>
            { st with rA := st.rA * safeRatio qA r b } := rfl

theorem step_rA_nonneg {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) (b : Bool) {st : BlockState L} (h : 0 ≤ st.rA) :
    0 ≤ (step D j ε K_max L x y v b st).rA := by
  unfold step
  dsimp only
  split_ifs
  · cases steepBit L (ProtocolNode.bitB D j ε K_max y v) (ProtocolNode.refBit D v) with
    | none => exact h
    | some bk => exact h
  · cases steepBit L (ProtocolNode.bitA D j ε K_max x v) (ProtocolNode.refBit D v) with
    | none => exact mul_nonneg h (safeRatio_nonneg _ _ _)
    | some bk => exact mul_nonneg h (safeRatio_nonneg _ _ _)

theorem step_rB_nonneg {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) (b : Bool) {st : BlockState L} (h : 0 ≤ st.rB) :
    0 ≤ (step D j ε K_max L x y v b st).rB := by
  unfold step
  dsimp only
  split_ifs
  · cases steepBit L (ProtocolNode.bitB D j ε K_max y v) (ProtocolNode.refBit D v) with
    | none => exact mul_nonneg h (safeRatio_nonneg _ _ _)
    | some bk => exact mul_nonneg h (safeRatio_nonneg _ _ _)
  · cases steepBit L (ProtocolNode.bitA D j ε K_max x v) (ProtocolNode.refBit D v) with
    | none => exact h
    | some bk => exact h

end BlockState

/-- Because the protocol tree is a tree, every descendant `w` of `v` has a UNIQUE path from `v`
to `w`! Hence the final `BlockState` reached at a stopped descendant `w` is a deterministic
function of `(v, w)`! We capture this via the ancestor-path walk `stateAt v st w`. -/
@[expose] def pathBitsFrom : ∀ {q : Protocol X Y Z},
    ProtocolNode q → ProtocolNode q → Option (List Bool)
  | _, .root, .root => some []
  | _, .root, .aliceFalse w => (pathBitsFrom .root w).map (false :: ·)
  | _, .root, .aliceTrue w => (pathBitsFrom .root w).map (true :: ·)
  | _, .root, .bobFalse w => (pathBitsFrom .root w).map (false :: ·)
  | _, .root, .bobTrue w => (pathBitsFrom .root w).map (true :: ·)
  | _, .aliceFalse u, .aliceFalse w => pathBitsFrom u w
  | _, .aliceTrue u, .aliceTrue w => pathBitsFrom u w
  | _, .bobFalse u, .bobFalse w => pathBitsFrom u w
  | _, .bobTrue u, .bobTrue w => pathBitsFrom u w
  | _, _, _ => none

omit [Fintype X] [Fintype Y] in
theorem pathBitsFrom_self {q : Protocol X Y Z} (v : ProtocolNode q) :
    pathBitsFrom v v = some [] := by
  induction v <;> simp [pathBitsFrom, *]

omit [Fintype X] [Fintype Y] in
theorem pathBitsFrom_stepChild {q : Protocol X Y Z} {v : ProtocolNode q}
    (hnl : v.isLeaf = false) (b : Bool) (w : ProtocolNode q) (bs : List Bool) :
    pathBitsFrom (ProtocolNode.stepChild v b) w = some bs →
      pathBitsFrom v w = some (b :: bs) := by
  induction v generalizing bs with
  | @root q =>
    cases q with
    | output _ => simp at hnl
    | alice _ _ _ =>
      cases b <;> cases w <;> simp [pathBitsFrom] at *
    | bob _ _ _ =>
      cases b <;> cases w <;> simp [pathBitsFrom] at *
  | aliceFalse v ih =>
    cases w with
    | aliceFalse w => exact ih hnl w bs
    | _ => simp [pathBitsFrom]
  | aliceTrue v ih =>
    cases w with
    | aliceTrue w => exact ih hnl w bs
    | _ => simp [pathBitsFrom]
  | bobFalse v ih =>
    cases w with
    | bobFalse w => exact ih hnl w bs
    | _ => simp [pathBitsFrom]
  | bobTrue v ih =>
    cases w with
    | bobTrue w => exact ih hnl w bs
    | _ => simp [pathBitsFrom]

omit [Fintype X] [Fintype Y] in
theorem eq_of_pathBitsFrom_eq_some_nil {q : Protocol X Y Z} {v w : ProtocolNode q}
    (h : pathBitsFrom v w = some []) : v = w := by
  induction v with
  | @root q =>
    cases w with
    | root => rfl
    | _ => simp [pathBitsFrom] at h
  | aliceFalse u ih =>
    cases w with
    | aliceFalse w' => exact congrArg _ (ih h)
    | _ => simp [pathBitsFrom] at h
  | aliceTrue u ih =>
    cases w with
    | aliceTrue w' => exact congrArg _ (ih h)
    | _ => simp [pathBitsFrom] at h
  | bobFalse u ih =>
    cases w with
    | bobFalse w' => exact congrArg _ (ih h)
    | _ => simp [pathBitsFrom] at h
  | bobTrue u ih =>
    cases w with
    | bobTrue w' => exact congrArg _ (ih h)
    | _ => simp [pathBitsFrom] at h

omit [Fintype X] [Fintype Y] in
theorem pathBitsFrom_stepChild_of_cons {q : Protocol X Y Z} {v w : ProtocolNode q}
    {b : Bool} {bs : List Bool} (h : pathBitsFrom v w = some (b :: bs)) :
    pathBitsFrom (ProtocolNode.stepChild v b) w = some bs := by
  induction v with
  | @root q =>
    cases w with
    | root => simp [pathBitsFrom] at h
    | aliceFalse w' =>
      simp only [pathBitsFrom, Option.map_eq_some_iff] at h
      obtain ⟨bs', hbs', hEq⟩ := h; cases hEq
      simpa [pathBitsFrom] using hbs'
    | aliceTrue w' =>
      simp only [pathBitsFrom, Option.map_eq_some_iff] at h
      obtain ⟨bs', hbs', hEq⟩ := h; cases hEq
      simpa [pathBitsFrom] using hbs'
    | bobFalse w' =>
      simp only [pathBitsFrom, Option.map_eq_some_iff] at h
      obtain ⟨bs', hbs', hEq⟩ := h; cases hEq
      simpa [pathBitsFrom] using hbs'
    | bobTrue w' =>
      simp only [pathBitsFrom, Option.map_eq_some_iff] at h
      obtain ⟨bs', hbs', hEq⟩ := h; cases hEq
      simpa [pathBitsFrom] using hbs'
  | aliceFalse u ih =>
    cases w with
    | aliceFalse w' => exact ih h
    | _ => simp [pathBitsFrom] at h
  | aliceTrue u ih =>
    cases w with
    | aliceTrue w' => exact ih h
    | _ => simp [pathBitsFrom] at h
  | bobFalse u ih =>
    cases w with
    | bobFalse w' => exact ih h
    | _ => simp [pathBitsFrom] at h
  | bobTrue u ih =>
    cases w with
    | bobTrue w' => exact ih h
    | _ => simp [pathBitsFrom] at h

/-- Follow a list of bits `bs` starting from `(v, st)` to compute the resulting `BlockState`. -/
@[expose] def walkState {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) : ProtocolNode p → BlockState L → List Bool → BlockState L
  | _, st, [] => st
  | v, st, b :: bs =>
      walkState D j ε K_max L x y (ProtocolNode.stepChild v b)
        (BlockState.step D j ε K_max L x y v b st) bs

@[simp]
theorem walkState_nil {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) (st : BlockState L) :
    walkState D j ε K_max L x y v st [] = st := rfl

@[simp]
theorem walkState_cons {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) (st : BlockState L) (b : Bool) (bs : List Bool) :
    walkState D j ε K_max L x y v st (b :: bs) =
      walkState D j ε K_max L x y (ProtocolNode.stepChild v b)
        (BlockState.step D j ε K_max L x y v b st) bs := rfl

/-- Deterministic final `BlockState` reached when walking from `(v, st)` to descendant `w`. -/
@[expose] def finalState {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) (st : BlockState L) (w : ProtocolNode p) : BlockState L :=
  match pathBitsFrom v w with
  | some bs => walkState D j ε K_max L x y v st bs
  | none => st

theorem finalState_eq {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) (st : BlockState L) (w : ProtocolNode p) :
    finalState D j ε K_max L x y v st w =
      match pathBitsFrom v w with
      | some bs => walkState D j ε K_max L x y v st bs
      | none => st := rfl

theorem finalState_self {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) (st : BlockState L) :
    finalState D j ε K_max L x y v st v = st := by
  simp [finalState, pathBitsFrom_self]

end BlockRejectionDefs

end Papers.arxiv_2411_03296
