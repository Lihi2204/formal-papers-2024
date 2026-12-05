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

public import Papers.arxiv_2411_03296.DirectProductBlockDefs

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Rejection Sampler and Likelihood-Ratio Invariants for Direct Product Compression

This module defines the dyadic steep-jump classifier, per-block stopping state `BlockState`,
stopped block distributions `blockDist`, `blockDistRefA`, `blockDistRefB`, and proves the
inductive stopping and likelihood-ratio invariants (`blockDist_invariants`) used in
`thm: direct product` ([BRWY13], `main.tex:1011-1016`) of *Quantum Communication Advantage in
TFNP* (`arXiv:2411.03296`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### 2. Dyadic-bucket block stopping rule and exact block rejection sampler -/

section BlockRejectionSampler

variable {X Y Z : Type*} [Fintype X] [Fintype Y]

/-- Stopped block distribution returning the stopped node `w : ProtocolNode p`. -/
def blockDist {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) (st : BlockState L) : PMF (ProtocolNode p) :=
  if hv : BlockState.stopped v st = true then PMF.pure v
  else
    have _hltF : (ProtocolNode.stepChild v false).remDepth < v.remDepth :=
      ProtocolNode.remDepth_stepChild_lt (BlockState.isLeaf_eq_false_of_not_stopped hv) false
    have _hltT : (ProtocolNode.stepChild v true).remDepth < v.remDepth :=
      ProtocolNode.remDepth_stepChild_lt (BlockState.isLeaf_eq_false_of_not_stopped hv) true
    (ProtocolNode.stepBit D j ε K_max x y v).bind fun b =>
      if b then
        blockDist D j ε K_max L x y (ProtocolNode.stepChild v true)
          (BlockState.step D j ε K_max L x y v true st)
      else
        blockDist D j ε K_max L x y (ProtocolNode.stepChild v false)
          (BlockState.step D j ε K_max L x y v false st)
termination_by v.remDepth

theorem blockDist_of_stopped {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) {v : ProtocolNode p} {st : BlockState L}
    (hv : BlockState.stopped v st = true) :
    blockDist D j ε K_max L x y v st = PMF.pure v := by
  rw [blockDist]; simp [hv]

theorem blockDist_of_not_stopped {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) {v : ProtocolNode p} {st : BlockState L}
    (hv : BlockState.stopped v st = false) :
    blockDist D j ε K_max L x y v st =
      (ProtocolNode.stepBit D j ε K_max x y v).bind fun b =>
        if b then
          blockDist D j ε K_max L x y (ProtocolNode.stepChild v true)
            (BlockState.step D j ε K_max L x y v true st)
        else
          blockDist D j ε K_max L x y (ProtocolNode.stepChild v false)
            (BlockState.step D j ε K_max L x y v false st) := by
  rw [blockDist]; simp [hv]

/-- Hybrid stopped distribution where Alice uses `refBit` and Bob uses `bitB`. -/
def blockDistRefA {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) (st : BlockState L) : PMF (ProtocolNode p) :=
  if hv : BlockState.stopped v st = true then PMF.pure v
  else
    have _hltF : (ProtocolNode.stepChild v false).remDepth < v.remDepth :=
      ProtocolNode.remDepth_stepChild_lt (BlockState.isLeaf_eq_false_of_not_stopped hv) false
    have _hltT : (ProtocolNode.stepChild v true).remDepth < v.remDepth :=
      ProtocolNode.remDepth_stepChild_lt (BlockState.isLeaf_eq_false_of_not_stopped hv) true
    (if v.isBobNode then ProtocolNode.bitB D j ε K_max y v else ProtocolNode.refBit D v).bind
      fun b =>
        if b then
          blockDistRefA D j ε K_max L x y (ProtocolNode.stepChild v true)
            (BlockState.step D j ε K_max L x y v true st)
        else
          blockDistRefA D j ε K_max L x y (ProtocolNode.stepChild v false)
            (BlockState.step D j ε K_max L x y v false st)
termination_by v.remDepth

/-- Hybrid stopped distribution where Alice uses `bitA` and Bob uses `refBit`. -/
def blockDistRefB {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) (st : BlockState L) : PMF (ProtocolNode p) :=
  if hv : BlockState.stopped v st = true then PMF.pure v
  else
    have _hltF : (ProtocolNode.stepChild v false).remDepth < v.remDepth :=
      ProtocolNode.remDepth_stepChild_lt (BlockState.isLeaf_eq_false_of_not_stopped hv) false
    have _hltT : (ProtocolNode.stepChild v true).remDepth < v.remDepth :=
      ProtocolNode.remDepth_stepChild_lt (BlockState.isLeaf_eq_false_of_not_stopped hv) true
    (if v.isBobNode then ProtocolNode.refBit D v else ProtocolNode.bitA D j ε K_max x v).bind
      fun b =>
        if b then
          blockDistRefB D j ε K_max L x y (ProtocolNode.stepChild v true)
            (BlockState.step D j ε K_max L x y v true st)
        else
          blockDistRefB D j ε K_max L x y (ProtocolNode.stepChild v false)
            (BlockState.step D j ε K_max L x y v false st)
termination_by v.remDepth

/-- Composition of `blockDist` with `simTruncNode` reproduces `simTruncNode`. -/
theorem blockDist_bind_simTruncNode {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) (st : BlockState L) :
    (blockDist D j ε K_max L x y v st).bind (ProtocolNode.simTruncNode D j ε K_max x y) =
      ProtocolNode.simTruncNode D j ε K_max x y v := by
  generalize hd : v.remDepth = d
  induction d using Nat.strong_induction_on generalizing v st with
  | _ d ih =>
    cases hv : BlockState.stopped v st with
    | true =>
      rw [blockDist]; simp only [hv, ↓reduceDIte, PMF.pure_bind]
    | false =>
      rw [blockDist]; simp only [hv, Bool.false_eq_true, ↓reduceDIte, PMF.bind_bind]
      have hnl := BlockState.isLeaf_eq_false_of_not_stopped (Bool.eq_false_iff.mp hv)
      conv_rhs => rw [ProtocolNode.simTruncNode_of_not_isLeaf D j ε K_max x y hnl]
      congr 1; funext b
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih _ (hd ▸ ProtocolNode.remDepth_stepChild_lt hnl false) _ _ rfl
      · simp only [↓reduceIte]
        exact ih _ (hd ▸ ProtocolNode.remDepth_stepChild_lt hnl true) _ _ rfl

/-- Any node in the support of `blockDist v st` has `remDepth ≤ v.remDepth` (strictly `<` if not
stopped at `v`). -/
theorem blockDist_support_remDepth_le {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) (st : BlockState L) {w : ProtocolNode p}
    (hw : w ∈ (blockDist D j ε K_max L x y v st).support) :
    w.remDepth ≤ v.remDepth ∧ (BlockState.stopped v st ≠ true → w.remDepth < v.remDepth) := by
  generalize hd : v.remDepth = d
  induction d using Nat.strong_induction_on generalizing v st w hw with
  | _ d ih =>
    cases hv : BlockState.stopped v st with
    | true =>
      rw [blockDist] at hw
      simp only [hv, ↓reduceDIte, PMF.mem_support_pure_iff] at hw
      subst w
      exact ⟨hd.le, fun hne => absurd rfl hne⟩
    | false =>
      rw [blockDist] at hw
      simp only [hv, Bool.false_eq_true, ↓reduceDIte, PMF.mem_support_bind_iff] at hw
      obtain ⟨b, -, hwb⟩ := hw
      have hnl := BlockState.isLeaf_eq_false_of_not_stopped (Bool.eq_false_iff.mp hv)
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hwb
        have hlt : (ProtocolNode.stepChild v false).remDepth < d :=
          hd ▸ ProtocolNode.remDepth_stepChild_lt hnl false
        have hrec := (ih _ hlt _ _ hwb rfl).1
        exact ⟨hrec.trans hlt.le, fun _ => lt_of_le_of_lt hrec hlt⟩
      · simp only [↓reduceIte] at hwb
        have hlt : (ProtocolNode.stepChild v true).remDepth < d :=
          hd ▸ ProtocolNode.remDepth_stepChild_lt hnl true
        have hrec := (ih _ hlt _ _ hwb rfl).1
        exact ⟨hrec.trans hlt.le, fun _ => lt_of_le_of_lt hrec hlt⟩

private def isDesc {q : Protocol X Y Z} : ProtocolNode q → ProtocolNode q → Prop
  | .root, _ => True
  | .aliceFalse u, .aliceFalse w => isDesc u w
  | .aliceTrue u, .aliceTrue w => isDesc u w
  | .bobFalse u, .bobFalse w => isDesc u w
  | .bobTrue u, .bobTrue w => isDesc u w
  | _, _ => False

/-- Key structural property: `stepChild v false` and `stepChild v true` have disjoint descendant
sets! -/
theorem blockDist_support_disjoint_children {n : ℕ} {O : Type*}
    {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) {v : ProtocolNode p} (hnl : v.isLeaf = false)
    (st₀ st₁ : BlockState L) :
    Disjoint (blockDist D j ε K_max L x y (ProtocolNode.stepChild v false) st₀).support
      (blockDist D j ε K_max L x y (ProtocolNode.stepChild v true) st₁).support := by
  have hisDesc_refl : ∀ {q : Protocol (Fin n → X) (Fin n → Y) O} (u : ProtocolNode q),
      isDesc u u := by
    intro q u; induction u <;> simp [isDesc, *]
  have hisDesc_step : ∀ {q : Protocol (Fin n → X) (Fin n → Y) O} (u w : ProtocolNode q) (b : Bool),
      isDesc (ProtocolNode.stepChild u b) w → isDesc u w := by
    intro q u
    induction u with
    | @root q => intro _ _ _; trivial
    | aliceFalse u ih =>
      intro w b h
      cases w with | aliceFalse w => exact ih w b h | _ => simp [isDesc] at h
    | aliceTrue u ih =>
      intro w b h
      cases w with | aliceTrue w => exact ih w b h | _ => simp [isDesc] at h
    | bobFalse u ih =>
      intro w b h
      cases w with | bobFalse w => exact ih w b h | _ => simp [isDesc] at h
    | bobTrue u ih =>
      intro w b h
      cases w with | bobTrue w => exact ih w b h | _ => simp [isDesc] at h
  have hisDesc_disj : ∀ {q : Protocol (Fin n → X) (Fin n → Y) O} (u : ProtocolNode q),
      u.isLeaf = false → ∀ w, ¬(isDesc (ProtocolNode.stepChild u false) w ∧
        isDesc (ProtocolNode.stepChild u true) w) := by
    intro q u
    induction u with
    | @root q =>
      intro hnl w
      cases q with
      | output _ => simp at hnl
      | alice _ _ _ => cases w <;> simp [isDesc]
      | bob _ _ _ => cases w <;> simp [isDesc]
    | aliceFalse u ih =>
      intro hnl w
      cases w with
      | aliceFalse w => exact ih hnl w
      | _ => simp [isDesc]
    | aliceTrue u ih =>
      intro hnl w
      cases w with
      | aliceTrue w => exact ih hnl w
      | _ => simp [isDesc]
    | bobFalse u ih =>
      intro hnl w
      cases w with
      | bobFalse w => exact ih hnl w
      | _ => simp [isDesc]
    | bobTrue u ih =>
      intro hnl w
      cases w with
      | bobTrue w => exact ih hnl w
      | _ => simp [isDesc]
  have hsupp_desc : ∀ d : ℕ, ∀ (u : ProtocolNode p) (st : BlockState L), u.remDepth = d →
      ∀ w ∈ (blockDist D j ε K_max L x y u st).support, isDesc u w := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro u st hd w hw
      cases hu : BlockState.stopped u st with
      | true =>
        rw [blockDist] at hw
        simp only [hu, ↓reduceDIte, PMF.mem_support_pure_iff] at hw
        subst w; exact hisDesc_refl u
      | false =>
        rw [blockDist] at hw
        simp only [hu, Bool.false_eq_true, ↓reduceDIte, PMF.mem_support_bind_iff] at hw
        obtain ⟨b, -, hwb⟩ := hw
        have hunl := BlockState.isLeaf_eq_false_of_not_stopped (Bool.eq_false_iff.mp hu)
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hwb
          exact hisDesc_step u w false
            (ih _ (hd ▸ ProtocolNode.remDepth_stepChild_lt hunl false) _ _ rfl w hwb)
        · simp only [↓reduceIte] at hwb
          exact hisDesc_step u w true
            (ih _ (hd ▸ ProtocolNode.remDepth_stepChild_lt hunl true) _ _ rfl w hwb)
  rw [Set.disjoint_left]
  intro w hw0 hw1
  exact hisDesc_disj v hnl w ⟨hsupp_desc _ _ _ rfl w hw0, hsupp_desc _ _ _ rfl w hw1⟩

/-- Same descendant disjointness for `blockDistRefA` / `blockDistRefB` (and for any stopped
node-walker!). In fact, `blockDist.support ⊆ blockDistRefA.support` and `blockDistRefB.support`! -/
theorem blockDist_support_subset_refA {n : ℕ} {O : Type*}
    {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (K_max : ℝ) (L : ℕ) (x : X) (y : Y) (v : ProtocolNode p) (st : BlockState L) :
    (blockDist D j ε K_max L x y v st).support ⊆
      (blockDistRefA D j ε K_max L x y v st).support := by
  generalize hd : v.remDepth = d
  induction d using Nat.strong_induction_on generalizing v st with
  | _ d ih =>
    intro w hw
    cases hv : BlockState.stopped v st with
    | true =>
      rw [blockDist] at hw; rw [blockDistRefA]; simpa [hv] using hw
    | false =>
      rw [blockDist] at hw; rw [blockDistRefA]
      simp only [hv, Bool.false_eq_true, ↓reduceDIte, PMF.mem_support_bind_iff] at hw ⊢
      obtain ⟨b, hb, hwb⟩ := hw
      have hnl := BlockState.isLeaf_eq_false_of_not_stopped (Bool.eq_false_iff.mp hv)
      refine ⟨b, ?_, ?_⟩
      · rw [ProtocolNode.stepBit_eq] at hb
        split_ifs at hb ⊢
        · exact hb
        · exact ProtocolNode.bitA_support_subset D j hε K_max x v hb
      · cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hwb ⊢
          exact ih _ (hd ▸ ProtocolNode.remDepth_stepChild_lt hnl false) _ _ rfl hwb
        · simp only [↓reduceIte] at hwb ⊢
          exact ih _ (hd ▸ ProtocolNode.remDepth_stepChild_lt hnl true) _ _ rfl hwb

theorem blockDist_support_subset_refB {n : ℕ} {O : Type*}
    {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (K_max : ℝ) (L : ℕ) (x : X) (y : Y) (v : ProtocolNode p) (st : BlockState L) :
    (blockDist D j ε K_max L x y v st).support ⊆
      (blockDistRefB D j ε K_max L x y v st).support := by
  generalize hd : v.remDepth = d
  induction d using Nat.strong_induction_on generalizing v st with
  | _ d ih =>
    intro w hw
    cases hv : BlockState.stopped v st with
    | true =>
      rw [blockDist] at hw; rw [blockDistRefB]; simpa [hv] using hw
    | false =>
      rw [blockDist] at hw; rw [blockDistRefB]
      simp only [hv, Bool.false_eq_true, ↓reduceDIte, PMF.mem_support_bind_iff] at hw ⊢
      obtain ⟨b, hb, hwb⟩ := hw
      have hnl := BlockState.isLeaf_eq_false_of_not_stopped (Bool.eq_false_iff.mp hv)
      refine ⟨b, ?_, ?_⟩
      · rw [ProtocolNode.stepBit_eq] at hb
        split_ifs at hb ⊢
        · exact ProtocolNode.bitB_support_subset D j hε K_max y v hb
        · exact hb
      · cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hwb ⊢
          exact ih _ (hd ▸ ProtocolNode.remDepth_stepChild_lt hnl false) _ _ rfl hwb
        · simp only [↓reduceIte] at hwb ⊢
          exact ih _ (hd ▸ ProtocolNode.remDepth_stepChild_lt hnl true) _ _ rfl hwb

/-- Unified tree-walk invariants for `blockDist`: for every `w ∈ (blockDist v st).support`,
1. `pathBitsFrom v w` is `some bs`, so `finalState` tracks the exact `BlockState`,
2. `BlockState.stopped w (finalState v st w) = true`,
3. `(blockDist v st w).toReal * st.rA = (finalState v st w).rA * (blockDistRefA v st w).toReal`
   and `(blockDist v st w).toReal * st.rB = (finalState v st w).rB * (blockDistRefB v st w).toReal`,
4. For every `k : Fin L`,
   `((finalState v st w).cA k - st.cA k : ℝ) * 2^{-(k+2)} ≤ accKLA w - accKLA v`
   (and symmetrically for Bob)! -/
theorem blockDist_invariants {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (K_max : ℝ) (L : ℕ) (x : X) (y : Y) :
    ∀ (v : ProtocolNode p) (st : BlockState L), 0 ≤ st.rA → 0 ≤ st.rB →
      (∀ w ∈ (blockDist D j ε K_max L x y v st).support,
        (pathBitsFrom v w).isSome = true ∧
        BlockState.stopped w (finalState D j ε K_max L x y v st w) = true ∧
        (∀ k : Fin L, st.cA k ≤ (finalState D j ε K_max L x y v st w).cA k ∧
          ((((finalState D j ε K_max L x y v st w).cA k - st.cA k : ℕ) : ℝ) *
            (2 : ℝ) ^ (-((k.1 + 2 : ℕ) : ℤ)) ≤
              ProtocolNode.accKLA D j ε K_max x 0 w - ProtocolNode.accKLA D j ε K_max x 0 v)) ∧
        (∀ k : Fin L, st.cB k ≤ (finalState D j ε K_max L x y v st w).cB k ∧
          ((((finalState D j ε K_max L x y v st w).cB k - st.cB k : ℕ) : ℝ) *
            (2 : ℝ) ^ (-((k.1 + 2 : ℕ) : ℤ)) ≤
              ProtocolNode.accKLB D j ε K_max y 0 w - ProtocolNode.accKLB D j ε K_max y 0 v))) ∧
      (∀ w : ProtocolNode p,
        (blockDist D j ε K_max L x y v st w).toReal * st.rA =
          (finalState D j ε K_max L x y v st w).rA *
            (blockDistRefA D j ε K_max L x y v st w).toReal ∧
        (blockDist D j ε K_max L x y v st w).toReal * st.rB =
          (finalState D j ε K_max L x y v st w).rB *
            (blockDistRefB D j ε K_max L x y v st w).toReal) ∧
      (klBits (blockDist D j ε K_max L x y v st) (blockDistRefA D j ε K_max L x y v st) =
        (∑ w : ProtocolNode p, (blockDist D j ε K_max L x y v st w).toReal *
          ProtocolNode.accKLA D j ε K_max x 0 w) - ProtocolNode.accKLA D j ε K_max x 0 v) ∧
      (klBits (blockDist D j ε K_max L x y v st) (blockDistRefB D j ε K_max L x y v st) =
        (∑ w : ProtocolNode p, (blockDist D j ε K_max L x y v st w).toReal *
          ProtocolNode.accKLB D j ε K_max y 0 w) - ProtocolNode.accKLB D j ε K_max y 0 v) ∧
      ((∑ w : ProtocolNode p,
          if (finalState D j ε K_max L x y v st w).steepA && !st.steepA then
            (blockDist D j ε K_max L x y v st w).toReal else 0) ≤
        2 * ((∑ w : ProtocolNode p, (blockDist D j ε K_max L x y v st w).toReal *
          ProtocolNode.accKLA D j ε K_max x 0 w) - ProtocolNode.accKLA D j ε K_max x 0 v)) ∧
      ((∑ w : ProtocolNode p,
          if (finalState D j ε K_max L x y v st w).steepB && !st.steepB then
            (blockDist D j ε K_max L x y v st w).toReal else 0) ≤
        2 * ((∑ w : ProtocolNode p, (blockDist D j ε K_max L x y v st w).toReal *
          ProtocolNode.accKLB D j ε K_max y 0 w) - ProtocolNode.accKLB D j ε K_max y 0 v)) := by
  classical
  intro v st
  generalize hd : v.remDepth = d
  induction d using Nat.strong_induction_on generalizing v st with
  | _ d ih =>
    intro hrA hrB
    cases hv : BlockState.stopped v st with
    | true =>
      -- Stopped base case: all distributions are `PMF.pure v`.
      have hbd : blockDist D j ε K_max L x y v st = PMF.pure v := by rw [blockDist]; simp [hv]
      have hbdA : blockDistRefA D j ε K_max L x y v st = PMF.pure v := by
        rw [blockDistRefA]; simp [hv]
      have hbdB : blockDistRefB D j ε K_max L x y v st = PMF.pure v := by
        rw [blockDistRefB]; simp [hv]
      rw [hbd, hbdA, hbdB]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rw [PMF.mem_support_pure_iff] at hw; subst w
        refine ⟨by simp [pathBitsFrom_self], by rw [finalState_self]; exact hv,
          fun k => by rw [finalState_self]; exact ⟨le_rfl, by simp⟩,
          fun k => by rw [finalState_self]; exact ⟨le_rfl, by simp⟩⟩
      · intro w
        by_cases hvw : w = v
        · subst hvw; simp [finalState_self, mul_comm]
        · simp [PMF.pure_apply, hvw]
      · rw [klBits_self,
          Finset.sum_eq_single_of_mem v (Finset.mem_univ _) fun _ _ h => by simp [h]]
        simp
      · rw [klBits_self,
          Finset.sum_eq_single_of_mem v (Finset.mem_univ _) fun _ _ h => by simp [h]]
        simp
      · rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _) fun _ _ h => by simp [h],
          Finset.sum_eq_single_of_mem v (Finset.mem_univ _) fun _ _ h => by simp [h]]
        simp [finalState_self]
      · rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _) fun _ _ h => by simp [h],
          Finset.sum_eq_single_of_mem v (Finset.mem_univ _) fun _ _ h => by simp [h]]
        simp [finalState_self]
    | false =>
      -- Non-stopped step: unwrap one step into children `v₀, v₁` with states `st₀, st₁`.
      have hnl := BlockState.isLeaf_eq_false_of_not_stopped (Bool.eq_false_iff.mp hv)
      have hstA_false : st.steepA = false := by
        cases hs : st.steepA
        · rfl
        · simp [BlockState.stopped_eq, BlockState.stoppedA_eq, hs] at hv
      have hstB_false : st.steepB = false := by
        cases hs : st.steepB
        · rfl
        · simp [BlockState.stopped_eq, BlockState.stoppedB_eq, hs] at hv
      set v₀ := ProtocolNode.stepChild v false
      set v₁ := ProtocolNode.stepChild v true
      set st₀ := BlockState.step D j ε K_max L x y v false st
      set st₁ := BlockState.step D j ε K_max L x y v true st
      set P₀ := blockDist D j ε K_max L x y v₀ st₀
      set P₁ := blockDist D j ε K_max L x y v₁ st₁
      set PA₀ := blockDistRefA D j ε K_max L x y v₀ st₀
      set PA₁ := blockDistRefA D j ε K_max L x y v₁ st₁
      set PB₀ := blockDistRefB D j ε K_max L x y v₀ st₀
      set PB₁ := blockDistRefB D j ε K_max L x y v₁ st₁
      set qv := ProtocolNode.stepBit D j ε K_max x y v
      set rv := ProtocolNode.refBit D v
      set qAv := ProtocolNode.bitA D j ε K_max x v
      set qBv := ProtocolNode.bitB D j ε K_max y v
      set pAv := if v.isBobNode then qBv else rv
      set pBv := if v.isBobNode then rv else qAv
      have hih0 := ih _ (hd ▸ ProtocolNode.remDepth_stepChild_lt hnl false) v₀ st₀ rfl
        (BlockState.step_rA_nonneg _ _ _ _ _ _ _ _ _ hrA)
        (BlockState.step_rB_nonneg _ _ _ _ _ _ _ _ _ hrB)
      have hih1 := ih _ (hd ▸ ProtocolNode.remDepth_stepChild_lt hnl true) v₁ st₁ rfl
        (BlockState.step_rA_nonneg _ _ _ _ _ _ _ _ _ hrA)
        (BlockState.step_rB_nonneg _ _ _ _ _ _ _ _ _ hrB)
      have hbd_eq : blockDist D j ε K_max L x y v st =
          qv.bind fun b => if b then P₁ else P₀ := by
        rw [blockDist]; simp only [hv, Bool.false_eq_true, ↓reduceDIte]; rfl
      have hbdA_eq : blockDistRefA D j ε K_max L x y v st =
          pAv.bind fun b => if b then PA₁ else PA₀ := by
        rw [blockDistRefA]; simp only [hv, Bool.false_eq_true, ↓reduceDIte]; rfl
      have hbdB_eq : blockDistRefB D j ε K_max L x y v st =
          pBv.bind fun b => if b then PB₁ else PB₀ := by
        rw [blockDistRefB]; simp only [hv, Bool.false_eq_true, ↓reduceDIte]; rfl
      -- Helper: any node `w` has `pathBitsFrom v₀ w = some bs → finalState v st w = finalState v₀
      -- st₀ w`
      have hfin_child : ∀ (b : Bool) (w : ProtocolNode p),
          (pathBitsFrom (ProtocolNode.stepChild v b) w).isSome = true →
          finalState D j ε K_max L x y v st w =
            finalState D j ε K_max L x y (ProtocolNode.stepChild v b)
              (BlockState.step D j ε K_max L x y v b st) w := by
        intro b w hsome
        obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hsome
        have hpar := pathBitsFrom_stepChild hnl b w bs hbs
        simp [finalState_eq, hpar, hbs]
      -- Disjointness of `pathBitsFrom v₀ w` and `pathBitsFrom v₁ w`!
      have hdisj_path : ∀ w : ProtocolNode p,
          ¬((pathBitsFrom v₀ w).isSome = true ∧ (pathBitsFrom v₁ w).isSome = true) := by
        intro w ⟨h0, h1⟩
        obtain ⟨bs0, hbs0⟩ := Option.isSome_iff_exists.mp h0
        obtain ⟨bs1, hbs1⟩ := Option.isSome_iff_exists.mp h1
        have hp0 := pathBitsFrom_stepChild hnl false w bs0 hbs0
        have hp1 := pathBitsFrom_stepChild hnl true w bs1 hbs1
        rw [hp0] at hp1
        simp at hp1
      -- Helper: support of `PA₀, PB₀` (and `P₀`) lies inside `{w | (pathBitsFrom v₀ w).isSome}`!
      have hpath_of_supp : ∀ (b : Bool) (R : PMF (ProtocolNode p)),
          (R = blockDist D j ε K_max L x y (ProtocolNode.stepChild v b)
              (BlockState.step D j ε K_max L x y v b st) ∨
           R = blockDistRefA D j ε K_max L x y (ProtocolNode.stepChild v b)
              (BlockState.step D j ε K_max L x y v b st) ∨
           R = blockDistRefB D j ε K_max L x y (ProtocolNode.stepChild v b)
              (BlockState.step D j ε K_max L x y v b st)) →
          ∀ w ∈ R.support, (pathBitsFrom (ProtocolNode.stepChild v b) w).isSome = true := by
        -- Prove for ALL three by strong induction on `u.remDepth`!
        have hall : ∀ d' : ℕ, ∀ (u : ProtocolNode p) (stu : BlockState L), u.remDepth = d' →
            ∀ (w : ProtocolNode p),
              (w ∈ (blockDist D j ε K_max L x y u stu).support ∨
               w ∈ (blockDistRefA D j ε K_max L x y u stu).support ∨
               w ∈ (blockDistRefB D j ε K_max L x y u stu).support) →
              (pathBitsFrom u w).isSome = true := by
          intro d'
          induction d' using Nat.strong_induction_on with
          | _ d' ih' =>
            intro u stu hdu w hmem
            cases hu : BlockState.stopped u stu with
            | true =>
              rcases hmem with h1 | h2 | h3
              · rw [blockDist] at h1
                simp only [hu, ↓reduceDIte, PMF.mem_support_pure_iff] at h1
                subst h1; simp [pathBitsFrom_self]
              · rw [blockDistRefA] at h2
                simp only [hu, ↓reduceDIte, PMF.mem_support_pure_iff] at h2
                subst h2; simp [pathBitsFrom_self]
              · rw [blockDistRefB] at h3
                simp only [hu, ↓reduceDIte, PMF.mem_support_pure_iff] at h3
                subst h3; simp [pathBitsFrom_self]
            | false =>
              have hunl := BlockState.isLeaf_eq_false_of_not_stopped (Bool.eq_false_iff.mp hu)
              have hstep_mem : ∃ b' : Bool,
                  w ∈ (blockDist D j ε K_max L x y (ProtocolNode.stepChild u b')
                      (BlockState.step D j ε K_max L x y u b' stu)).support ∨
                  w ∈ (blockDistRefA D j ε K_max L x y (ProtocolNode.stepChild u b')
                      (BlockState.step D j ε K_max L x y u b' stu)).support ∨
                  w ∈ (blockDistRefB D j ε K_max L x y (ProtocolNode.stepChild u b')
                      (BlockState.step D j ε K_max L x y u b' stu)).support := by
                rcases hmem with h1 | h2 | h3
                · rw [blockDist] at h1
                  simp only [hu, Bool.false_eq_true, ↓reduceDIte, PMF.mem_support_bind_iff] at h1
                  obtain ⟨b', -, hw'⟩ := h1
                  cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw'
                  · exact ⟨false, Or.inl hw'⟩
                  · exact ⟨true, Or.inl hw'⟩
                · rw [blockDistRefA] at h2
                  simp only [hu, Bool.false_eq_true, ↓reduceDIte, PMF.mem_support_bind_iff] at h2
                  obtain ⟨b', -, hw'⟩ := h2
                  cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw'
                  · exact ⟨false, Or.inr (Or.inl hw')⟩
                  · exact ⟨true, Or.inr (Or.inl hw')⟩
                · rw [blockDistRefB] at h3
                  simp only [hu, Bool.false_eq_true, ↓reduceDIte, PMF.mem_support_bind_iff] at h3
                  obtain ⟨b', -, hw'⟩ := h3
                  cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw'
                  · exact ⟨false, Or.inr (Or.inr hw')⟩
                  · exact ⟨true, Or.inr (Or.inr hw')⟩
              obtain ⟨b', hb'⟩ := hstep_mem
              have hrec := ih' _ (hdu ▸ ProtocolNode.remDepth_stepChild_lt hunl b') _ _ rfl w hb'
              obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hrec
              rw [pathBitsFrom_stepChild hunl b' w bs hbs]; rfl
        intro b R hR w hw
        rcases hR with rfl | rfl | rfl
        · exact hall _ _ _ rfl w (Or.inl hw)
        · exact hall _ _ _ rfl w (Or.inr (Or.inl hw))
        · exact hall _ _ _ rfl w (Or.inr (Or.inr hw))
      -- Helper: single-step KL and counter increment bounds for `v`!
      have hklA_nn : 0 ≤ klBits qAv rv :=
        klBits_nonneg (ProtocolNode.bitA_support_subset D j hε K_max x v)
      have hklB_nn : 0 ≤ klBits qBv rv :=
        klBits_nonneg (ProtocolNode.bitB_support_subset D j hε K_max y v)
      have hstep_cA : ∀ (b : Bool) (k : Fin L),
          st.cA k ≤ (BlockState.step D j ε K_max L x y v b st).cA k ∧
          ((((BlockState.step D j ε K_max L x y v b st).cA k - st.cA k : ℕ) : ℝ) *
            (2 : ℝ) ^ (-((k.1 + 2 : ℕ) : ℤ)) ≤ klBits qAv rv) := by
        intro b k
        rw [BlockState.step_eq]
        dsimp only
        split_ifs with hB
        · cases steepBit L (ProtocolNode.bitB D j ε K_max y v) (ProtocolNode.refBit D v) <;>
            simp [hklA_nn]
        · cases hst : steepBit L (ProtocolNode.bitA D j ε K_max x v)
              (ProtocolNode.refBit D v) with
          | none => simp [hklA_nn]
          | some bk =>
            rcases bk with ⟨bStar, kStar⟩
            by_cases hk : k = kStar
            · subst hk
              simp only [Function.update_self, Nat.le_succ, Nat.add_sub_cancel_left, Nat.cast_one,
                one_mul, true_and]
              have hsp := steepBit_spec hst
              have hkl_ge : (ProtocolNode.bitA D j ε K_max x v bStar).toReal / 2 ≤
                  klBits qAv rv :=
                klBits_bool_ge_half_of_four_mul
                  (ProtocolNode.bitA_support_subset D j hε K_max x v) hsp.1.le
              have hpow : (2 : ℝ) ^ (-((k.1 + 2 : ℕ) : ℤ)) =
                  (2 : ℝ) ^ (-((k.1 + 1 : ℕ) : ℤ)) / 2 := by
                have heq : (-((k.1 + 2 : ℕ) : ℤ)) = (-((k.1 + 1 : ℕ) : ℤ)) + (-1) := by omega
                rw [heq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, div_eq_mul_inv]
              rw [hpow]; linarith [hsp.2.1, hkl_ge]
            · simp [Function.update_of_ne hk, hklA_nn]
      have hstep_cB : ∀ (b : Bool) (k : Fin L),
          st.cB k ≤ (BlockState.step D j ε K_max L x y v b st).cB k ∧
          ((((BlockState.step D j ε K_max L x y v b st).cB k - st.cB k : ℕ) : ℝ) *
            (2 : ℝ) ^ (-((k.1 + 2 : ℕ) : ℤ)) ≤ klBits qBv rv) := by
        intro b k
        rw [BlockState.step_eq]
        dsimp only
        split_ifs with hB
        · cases hst : steepBit L (ProtocolNode.bitB D j ε K_max y v)
              (ProtocolNode.refBit D v) with
          | none => simp [hklB_nn]
          | some bk =>
            rcases bk with ⟨bStar, kStar⟩
            by_cases hk : k = kStar
            · subst hk
              simp only [Function.update_self, Nat.le_succ, Nat.add_sub_cancel_left, Nat.cast_one,
                one_mul, true_and]
              have hsp := steepBit_spec hst
              have hkl_ge : (ProtocolNode.bitB D j ε K_max y v bStar).toReal / 2 ≤
                  klBits qBv rv :=
                klBits_bool_ge_half_of_four_mul
                  (ProtocolNode.bitB_support_subset D j hε K_max y v) hsp.1.le
              have hpow : (2 : ℝ) ^ (-((k.1 + 2 : ℕ) : ℤ)) =
                  (2 : ℝ) ^ (-((k.1 + 1 : ℕ) : ℤ)) / 2 := by
                have heq : (-((k.1 + 2 : ℕ) : ℤ)) = (-((k.1 + 1 : ℕ) : ℤ)) + (-1) := by omega
                rw [heq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, div_eq_mul_inv]
              rw [hpow]; linarith [hsp.2.1, hkl_ge]
            · simp [Function.update_of_ne hk, hklB_nn]
        · cases steepBit L (ProtocolNode.bitA D j ε K_max x v) (ProtocolNode.refBit D v) <;>
            simp [hklB_nn]
      -- Helper: `st.rA` and `st.rB` update ratios match `qv / pAv` and `qv / pBv`!
      have hratio_stepA : ∀ b : Bool,
          (qv b).toReal * st.rA =
            (BlockState.step D j ε K_max L x y v b st).rA * (pAv b).toReal := by
        intro b
        dsimp only [qv, pAv]; rw [ProtocolNode.stepBit_eq, BlockState.step_eq]
        dsimp only
        split_ifs with hB
        · cases steepBit L (ProtocolNode.bitB D j ε K_max y v) (ProtocolNode.refBit D v) <;>
            dsimp only <;> ring
        · have hmul := ref_mul_safeRatio (ProtocolNode.bitA_support_subset D j hε K_max x v) b
          cases steepBit L (ProtocolNode.bitA D j ε K_max x v) (ProtocolNode.refBit D v) <;>
            dsimp only <;> (rw [← hmul]; ring)
      have hratio_stepB : ∀ b : Bool,
          (qv b).toReal * st.rB =
            (BlockState.step D j ε K_max L x y v b st).rB * (pBv b).toReal := by
        intro b
        dsimp only [qv, pBv]; rw [ProtocolNode.stepBit_eq, BlockState.step_eq]
        dsimp only
        split_ifs with hB
        · have hmul := ref_mul_safeRatio (ProtocolNode.bitB_support_subset D j hε K_max y v) b
          cases steepBit L (ProtocolNode.bitB D j ε K_max y v) (ProtocolNode.refBit D v) <;>
            dsimp only <;> (rw [← hmul]; ring)
        · cases steepBit L (ProtocolNode.bitA D j ε K_max x v) (ProtocolNode.refBit D v) <;>
            dsimp only <;> ring
      -- Helper: branch probability evaluation (since `v₀` and `v₁` subtrees are disjoint!).
      have hbind_eval : ∀ (q : PMF Bool) (R₀ R₁ : PMF (ProtocolNode p)) (w : ProtocolNode p),
          ((q.bind fun b => if b then R₁ else R₀) w).toReal =
            (q false).toReal * (R₀ w).toReal + (q true).toReal * (R₁ w).toReal := by
        intro q R₀ R₁ w
        rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, ENNReal.toReal_add
          (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
          (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)), ENNReal.toReal_mul]
        ring
      -- Helper: KL chain rule for disjoint binary mixture!
      have hkl_mix : ∀ (q r : PMF Bool) (R₀ R₁ S₀ S₁ : PMF (ProtocolNode p)),
          q.support ⊆ r.support → R₀.support ⊆ S₀.support → R₁.support ⊆ S₁.support →
          Disjoint S₀.support S₁.support →
          klBits (q.bind fun b => if b then R₁ else R₀) (r.bind fun b => if b then S₁ else S₀) =
            klBits q r + (q false).toReal * klBits R₀ S₀ + (q true).toReal * klBits R₁ S₁ := by
        intro q r R₀ R₁ S₀ S₁ hqr h0 h1 hdisj
        have hdisjR0S1 : ∀ w ∈ R₀.support, S₁ w = 0 := fun w hw =>
          (PMF.apply_eq_zero_iff _ _).mpr (Set.disjoint_left.mp hdisj (h0 hw))
        have hdisjR1S0 : ∀ w ∈ R₁.support, S₀ w = 0 := fun w hw =>
          (PMF.apply_eq_zero_iff _ _).mpr (Set.disjoint_right.mp hdisj (h1 hw))
        have hdisjR0R1 : ∀ w ∈ R₀.support, R₁ w = 0 := fun w hw => by
          by_contra hne; exact Set.disjoint_left.mp hdisj (h0 hw)
            (h1 ((PMF.mem_support_iff _ _).mpr hne))
        have hdisjR1R0 : ∀ w ∈ R₁.support, R₀ w = 0 := fun w hw => by
          by_contra hne; exact Set.disjoint_right.mp hdisj (h1 hw)
            (h0 ((PMF.mem_support_iff _ _).mpr hne))
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        simp only [klBits_eq]
        simp_rw [← mul_div_assoc]
        rw [← add_div, ← add_div]
        congr 1
        have hpt : ∀ w : ProtocolNode p,
            ((q.bind fun b => if b then R₁ else R₀) w).toReal *
              Real.log (((q.bind fun b => if b then R₁ else R₀) w).toReal /
                ((r.bind fun b => if b then S₁ else S₀) w).toReal) =
            (q false).toReal * (R₀ w).toReal * Real.log ((q false).toReal / (r false).toReal) +
            (q false).toReal * ((R₀ w).toReal * Real.log ((R₀ w).toReal / (S₀ w).toReal)) +
            ((q true).toReal * (R₁ w).toReal * Real.log ((q true).toReal / (r true).toReal) +
            (q true).toReal * ((R₁ w).toReal * Real.log ((R₁ w).toReal / (S₁ w).toReal))) := by
          intro w
          rw [hbind_eval, hbind_eval]
          by_cases hw0 : w ∈ R₀.support
          · have hR1 : R₁ w = 0 := hdisjR0R1 w hw0
            have hS1 : S₁ w = 0 := hdisjR0S1 w hw0
            simp only [hR1, hS1, ENNReal.toReal_zero, mul_zero, add_zero, zero_mul, zero_div,
              Real.log_zero]
            by_cases hqf : q false = 0
            · simp [hqf]
            · have hqf_pos : 0 < (q false).toReal := ENNReal.toReal_pos hqf (PMF.apply_ne_top _ _)
              have hrf_pos : 0 < (r false).toReal :=
                ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp
                  (hqr ((PMF.mem_support_iff _ _).mpr hqf))) (PMF.apply_ne_top _ _)
              have hR0_pos : 0 < (R₀ w).toReal :=
                ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hw0) (PMF.apply_ne_top _ _)
              have hS0_pos : 0 < (S₀ w).toReal :=
                ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp (h0 hw0)) (PMF.apply_ne_top _ _)
              rw [mul_div_mul_comm, Real.log_mul (div_pos hqf_pos hrf_pos).ne'
                (div_pos hR0_pos hS0_pos).ne']
              ring
          · have hR0 : R₀ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr hw0
            by_cases hw1 : w ∈ R₁.support
            · have hS0 : S₀ w = 0 := hdisjR1S0 w hw1
              simp only [hR0, hS0, ENNReal.toReal_zero, mul_zero, zero_add, zero_mul, zero_div,
                Real.log_zero]
              by_cases hqt : q true = 0
              · simp [hqt]
              · have hqt_pos : 0 < (q true).toReal := ENNReal.toReal_pos hqt (PMF.apply_ne_top _ _)
                have hrt_pos : 0 < (r true).toReal :=
                  ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp
                    (hqr ((PMF.mem_support_iff _ _).mpr hqt))) (PMF.apply_ne_top _ _)
                have hR1_pos : 0 < (R₁ w).toReal :=
                  ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hw1) (PMF.apply_ne_top _ _)
                have hS1_pos : 0 < (S₁ w).toReal :=
                  ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp (h1 hw1)) (PMF.apply_ne_top _ _)
                rw [mul_div_mul_comm, Real.log_mul (div_pos hqt_pos hrt_pos).ne'
                  (div_pos hR1_pos hS1_pos).ne']
                ring
            · have hR1 : R₁ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr hw1
              simp [hR0, hR1]
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsumR0 : ∑ w : ProtocolNode p, (q false).toReal * (R₀ w).toReal *
            Real.log ((q false).toReal / (r false).toReal) =
            (q false).toReal * Real.log ((q false).toReal / (r false).toReal) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal, mul_one]
        have hsumR1 : ∑ w : ProtocolNode p, (q true).toReal * (R₁ w).toReal *
            Real.log ((q true).toReal / (r true).toReal) =
            (q true).toReal * Real.log ((q true).toReal / (r true).toReal) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, PMF.sum_toReal, mul_one]
        rw [hsumR0, hsumR1, Fintype.sum_bool]
        ring
      have hdisjPA : Disjoint PA₀.support PA₁.support := by
        rw [Set.disjoint_left]
        intro w h0 h1
        exact hdisj_path w ⟨hpath_of_supp false PA₀ (Or.inr (Or.inl rfl)) w h0,
          hpath_of_supp true PA₁ (Or.inr (Or.inl rfl)) w h1⟩
      have hdisjPB : Disjoint PB₀.support PB₁.support := by
        rw [Set.disjoint_left]
        intro w h0 h1
        exact hdisj_path w ⟨hpath_of_supp false PB₀ (Or.inr (Or.inr rfl)) w h0,
          hpath_of_supp true PB₁ (Or.inr (Or.inr rfl)) w h1⟩
      have hklA_step : klBits qv pAv = klBits qAv rv := by
        dsimp only [qv, pAv]; rw [ProtocolNode.stepBit_eq]
        split_ifs with hB
        · have hA : qAv = rv := by
            dsimp only [qAv, rv]; rw [ProtocolNode.bitA_eq]; rw [ProtocolNode.isBobNode_eq] at hB
            cases h : ProtocolNode.subprotocol v <;> simp [h] at hB ⊢
          rw [hA, klBits_self, klBits_self]
        · rfl
      have hklB_step : klBits qv pBv = klBits qBv rv := by
        dsimp only [qv, pBv]; rw [ProtocolNode.stepBit_eq]
        split_ifs with hB
        · rfl
        · have hB' : qBv = rv := by
            dsimp only [qBv, rv]; rw [ProtocolNode.bitB_eq]; rw [ProtocolNode.isBobNode_eq] at hB
            cases h : ProtocolNode.subprotocol v <;> simp [h] at hB ⊢
          rw [hB', klBits_self, klBits_self]
      have hqsum : (qv false).toReal + (qv true).toReal = 1 := by
        simpa [Fintype.sum_bool, add_comm] using PMF.sum_toReal qv
      have hklA_eq :
          klBits (blockDist D j ε K_max L x y v st) (blockDistRefA D j ε K_max L x y v st) =
            (∑ w : ProtocolNode p, (blockDist D j ε K_max L x y v st w).toReal *
              ProtocolNode.accKLA D j ε K_max x 0 w) - ProtocolNode.accKLA D j ε K_max x 0 v := by
        rw [hbd_eq, hbdA_eq, hkl_mix qv pAv P₀ P₁ PA₀ PA₁
          (by dsimp only [qv, pAv]; rw [ProtocolNode.stepBit_eq]; split_ifs
              · exact Set.Subset.refl _
              · exact ProtocolNode.bitA_support_subset D j hε K_max x v)
          (blockDist_support_subset_refA D j hε K_max L x y v₀ st₀)
          (blockDist_support_subset_refA D j hε K_max L x y v₁ st₁)
          hdisjPA, hklA_step, hih0.2.2.1, hih1.2.2.1]
        have hsum_split :
            ∑ w : ProtocolNode p, ((qv.bind fun b => if b then P₁ else P₀) w).toReal *
              ProtocolNode.accKLA D j ε K_max x 0 w =
            (qv false).toReal * (∑ w, (P₀ w).toReal * ProtocolNode.accKLA D j ε K_max x 0 w) +
            (qv true).toReal * (∑ w, (P₁ w).toReal * ProtocolNode.accKLA D j ε K_max x 0 w) := by
          simp_rw [hbind_eval, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hsum_split, ProtocolNode.accKLA_stepChild, ProtocolNode.accKLA_stepChild]
        have htr : (qv true).toReal = 1 - (qv false).toReal := by linarith
        dsimp only [qAv, rv]
        rw [htr]; ring
      have hklB_eq :
          klBits (blockDist D j ε K_max L x y v st) (blockDistRefB D j ε K_max L x y v st) =
            (∑ w : ProtocolNode p, (blockDist D j ε K_max L x y v st w).toReal *
              ProtocolNode.accKLB D j ε K_max y 0 w) - ProtocolNode.accKLB D j ε K_max y 0 v := by
        rw [hbd_eq, hbdB_eq, hkl_mix qv pBv P₀ P₁ PB₀ PB₁
          (by dsimp only [qv, pBv]; rw [ProtocolNode.stepBit_eq]; split_ifs
              · exact ProtocolNode.bitB_support_subset D j hε K_max y v
              · exact Set.Subset.refl _)
          (blockDist_support_subset_refB D j hε K_max L x y v₀ st₀)
          (blockDist_support_subset_refB D j hε K_max L x y v₁ st₁)
          hdisjPB, hklB_step, hih0.2.2.2.1, hih1.2.2.2.1]
        have hsum_split :
            ∑ w : ProtocolNode p, ((qv.bind fun b => if b then P₁ else P₀) w).toReal *
              ProtocolNode.accKLB D j ε K_max y 0 w =
            (qv false).toReal * (∑ w, (P₀ w).toReal * ProtocolNode.accKLB D j ε K_max y 0 w) +
            (qv true).toReal * (∑ w, (P₁ w).toReal * ProtocolNode.accKLB D j ε K_max y 0 w) := by
          simp_rw [hbind_eval, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hsum_split, ProtocolNode.accKLB_stepChild, ProtocolNode.accKLB_stepChild]
        have htr : (qv true).toReal = 1 - (qv false).toReal := by linarith
        dsimp only [qBv, rv]
        rw [htr]; ring
      refine ⟨?_, ?_, hklA_eq, hklB_eq, ?_, ?_⟩
      · -- Part 1: support invariants.
        intro w hw
        rw [hbd_eq, PMF.mem_support_bind_iff] at hw
        obtain ⟨b, -, hwb⟩ := hw
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hwb
          have h0 := hih0.1 w hwb
          obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp h0.1
          have hpar := pathBitsFrom_stepChild hnl false w bs hbs
          have hfeq := hfin_child false w h0.1
          refine ⟨by simp [hpar], by rw [hfeq]; exact h0.2.1, fun k => ?_, fun k => ?_⟩
          · rw [hfeq]
            have hst := hstep_cA false k
            have hrec := h0.2.2.1 k
            refine ⟨hst.1.trans hrec.1, ?_⟩
            have hsub : ((finalState D j ε K_max L x y v₀ st₀ w).cA k - st.cA k : ℕ) =
                ((finalState D j ε K_max L x y v₀ st₀ w).cA k - st₀.cA k) +
                  (st₀.cA k - st.cA k) := by
              have h1 : st.cA k ≤ st₀.cA k := hst.1; have h2 := hrec.1; omega
            rw [hsub, Nat.cast_add, add_mul]
            have hacc := ProtocolNode.accKLA_stepChild D j ε K_max x v false
            linarith
          · rw [hfeq]
            have hst := hstep_cB false k
            have hrec := h0.2.2.2 k
            refine ⟨hst.1.trans hrec.1, ?_⟩
            have hsub : ((finalState D j ε K_max L x y v₀ st₀ w).cB k - st.cB k : ℕ) =
                ((finalState D j ε K_max L x y v₀ st₀ w).cB k - st₀.cB k) +
                  (st₀.cB k - st.cB k) := by
              have h1 : st.cB k ≤ st₀.cB k := hst.1; have h2 := hrec.1; omega
            rw [hsub, Nat.cast_add, add_mul]
            have hacc := ProtocolNode.accKLB_stepChild D j ε K_max y v false
            linarith
        | true =>
          simp only [↓reduceIte] at hwb
          have h1 := hih1.1 w hwb
          obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp h1.1
          have hpar := pathBitsFrom_stepChild hnl true w bs hbs
          have hfeq := hfin_child true w h1.1
          refine ⟨by simp [hpar], by rw [hfeq]; exact h1.2.1, fun k => ?_, fun k => ?_⟩
          · rw [hfeq]
            have hst := hstep_cA true k
            have hrec := h1.2.2.1 k
            refine ⟨hst.1.trans hrec.1, ?_⟩
            have hsub : ((finalState D j ε K_max L x y v₁ st₁ w).cA k - st.cA k : ℕ) =
                ((finalState D j ε K_max L x y v₁ st₁ w).cA k - st₁.cA k) +
                  (st₁.cA k - st.cA k) := by
              have h1 : st.cA k ≤ st₁.cA k := hst.1; have h2 := hrec.1; omega
            rw [hsub, Nat.cast_add, add_mul]
            have hacc := ProtocolNode.accKLA_stepChild D j ε K_max x v true
            linarith
          · rw [hfeq]
            have hst := hstep_cB true k
            have hrec := h1.2.2.2 k
            refine ⟨hst.1.trans hrec.1, ?_⟩
            have hsub : ((finalState D j ε K_max L x y v₁ st₁ w).cB k - st.cB k : ℕ) =
                ((finalState D j ε K_max L x y v₁ st₁ w).cB k - st₁.cB k) +
                  (st₁.cB k - st.cB k) := by
              have h1 : st.cB k ≤ st₁.cB k := hst.1; have h2 := hrec.1; omega
            rw [hsub, Nat.cast_add, add_mul]
            have hacc := ProtocolNode.accKLB_stepChild D j ε K_max y v true
            linarith
      · -- Part 2: exact likelihood ratios `P(w) * st.rA = final.rA * PA(w)` and `PB(w)`.
        intro w
        rw [hbd_eq, hbdA_eq, hbdB_eq, hbind_eval, hbind_eval, hbind_eval]
        by_cases hw0 : (pathBitsFrom v₀ w).isSome = true
        · have hnot1 : ¬(pathBitsFrom v₁ w).isSome = true := fun h1 => hdisj_path w ⟨hw0, h1⟩
          have hP1 : P₁ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
            hnot1 (hpath_of_supp true P₁ (Or.inl rfl) w hm)
          have hPA1 : PA₁ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
            hnot1 (hpath_of_supp true PA₁ (Or.inr (Or.inl rfl)) w hm)
          have hPB1 : PB₁ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
            hnot1 (hpath_of_supp true PB₁ (Or.inr (Or.inr rfl)) w hm)
          rw [hP1, hPA1, hPB1, ENNReal.toReal_zero, mul_zero, mul_zero, mul_zero, add_zero,
            add_zero, add_zero, hfin_child false w hw0]
          have hA0 := (hih0.2.1 w).1
          have hB0 := (hih0.2.1 w).2
          have hrA0 := hratio_stepA false
          have hrB0 := hratio_stepB false
          constructor
          · calc (qv false).toReal * (P₀ w).toReal * st.rA
                = (P₀ w).toReal * ((qv false).toReal * st.rA) := by ring
              _ = (P₀ w).toReal * (st₀.rA * (pAv false).toReal) := by rw [hrA0]
              _ = ((P₀ w).toReal * st₀.rA) * (pAv false).toReal := by ring
              _ = ((finalState D j ε K_max L x y v₀ st₀ w).rA * (PA₀ w).toReal) *
                    (pAv false).toReal := by rw [hA0]
              _ = (finalState D j ε K_max L x y v₀ st₀ w).rA *
                    ((pAv false).toReal * (PA₀ w).toReal) := by ring
          · calc (qv false).toReal * (P₀ w).toReal * st.rB
                = (P₀ w).toReal * ((qv false).toReal * st.rB) := by ring
              _ = (P₀ w).toReal * (st₀.rB * (pBv false).toReal) := by rw [hrB0]
              _ = ((P₀ w).toReal * st₀.rB) * (pBv false).toReal := by ring
              _ = ((finalState D j ε K_max L x y v₀ st₀ w).rB * (PB₀ w).toReal) *
                    (pBv false).toReal := by rw [hB0]
              _ = (finalState D j ε K_max L x y v₀ st₀ w).rB *
                    ((pBv false).toReal * (PB₀ w).toReal) := by ring
        · by_cases hw1 : (pathBitsFrom v₁ w).isSome = true
          · have hP0 : P₀ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
              hw0 (hpath_of_supp false P₀ (Or.inl rfl) w hm)
            have hPA0 : PA₀ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
              hw0 (hpath_of_supp false PA₀ (Or.inr (Or.inl rfl)) w hm)
            have hPB0 : PB₀ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
              hw0 (hpath_of_supp false PB₀ (Or.inr (Or.inr rfl)) w hm)
            rw [hP0, hPA0, hPB0, ENNReal.toReal_zero, mul_zero, mul_zero, mul_zero, zero_add,
              zero_add, zero_add, hfin_child true w hw1]
            have hA1 := (hih1.2.1 w).1
            have hB1 := (hih1.2.1 w).2
            have hrA1 := hratio_stepA true
            have hrB1 := hratio_stepB true
            constructor
            · calc (qv true).toReal * (P₁ w).toReal * st.rA
                  = (P₁ w).toReal * ((qv true).toReal * st.rA) := by ring
                _ = (P₁ w).toReal * (st₁.rA * (pAv true).toReal) := by rw [hrA1]
                _ = ((P₁ w).toReal * st₁.rA) * (pAv true).toReal := by ring
                _ = ((finalState D j ε K_max L x y v₁ st₁ w).rA * (PA₁ w).toReal) *
                      (pAv true).toReal := by rw [hA1]
                _ = (finalState D j ε K_max L x y v₁ st₁ w).rA *
                      ((pAv true).toReal * (PA₁ w).toReal) := by ring
            · calc (qv true).toReal * (P₁ w).toReal * st.rB
                  = (P₁ w).toReal * ((qv true).toReal * st.rB) := by ring
                _ = (P₁ w).toReal * (st₁.rB * (pBv true).toReal) := by rw [hrB1]
                _ = ((P₁ w).toReal * st₁.rB) * (pBv true).toReal := by ring
                _ = ((finalState D j ε K_max L x y v₁ st₁ w).rB * (PB₁ w).toReal) *
                      (pBv true).toReal := by rw [hB1]
                _ = (finalState D j ε K_max L x y v₁ st₁ w).rB *
                      ((pBv true).toReal * (PB₁ w).toReal) := by ring
          · have hP0 : P₀ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
              hw0 (hpath_of_supp false P₀ (Or.inl rfl) w hm)
            have hP1 : P₁ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
              hw1 (hpath_of_supp true P₁ (Or.inl rfl) w hm)
            have hPA0 : PA₀ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
              hw0 (hpath_of_supp false PA₀ (Or.inr (Or.inl rfl)) w hm)
            have hPA1 : PA₁ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
              hw1 (hpath_of_supp true PA₁ (Or.inr (Or.inl rfl)) w hm)
            have hPB0 : PB₀ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
              hw0 (hpath_of_supp false PB₀ (Or.inr (Or.inr rfl)) w hm)
            have hPB1 : PB₁ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
              hw1 (hpath_of_supp true PB₁ (Or.inr (Or.inr rfl)) w hm)
            simp [hP0, hP1, hPA0, hPA1, hPB0, hPB1]
      · -- Part 5: Alice steep-jump probability `≤ 2 * K_A_block`.
        simp only [hstA_false, Bool.not_false, Bool.and_true]
        rw [hbd_eq]
        have hsplit :
            ∑ w : ProtocolNode p,
              (if (finalState D j ε K_max L x y v st w).steepA then
                ((qv.bind fun b => if b then P₁ else P₀) w).toReal else 0) =
            (qv false).toReal * (∑ w, if (finalState D j ε K_max L x y v₀ st₀ w).steepA then
                (P₀ w).toReal else 0) +
            (qv true).toReal * (∑ w, if (finalState D j ε K_max L x y v₁ st₁ w).steepA then
                (P₁ w).toReal else 0) := by
          have hpt : ∀ w : ProtocolNode p,
              (if (finalState D j ε K_max L x y v st w).steepA then
                ((qv.bind fun b => if b then P₁ else P₀) w).toReal else 0) =
              (qv false).toReal * (if (finalState D j ε K_max L x y v₀ st₀ w).steepA then
                (P₀ w).toReal else 0) +
              (qv true).toReal * (if (finalState D j ε K_max L x y v₁ st₁ w).steepA then
                (P₁ w).toReal else 0) := by
            intro w
            rw [hbind_eval]
            by_cases hw0 : (pathBitsFrom v₀ w).isSome = true
            · have hP1 : P₁ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
                hdisj_path w ⟨hw0, hpath_of_supp true P₁ (Or.inl rfl) w hm⟩
              rw [hP1, ENNReal.toReal_zero, mul_zero, add_zero, hfin_child false w hw0]
              split_ifs <;> simp
            · by_cases hw1 : (pathBitsFrom v₁ w).isSome = true
              · have hP0 : P₀ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
                  hw0 (hpath_of_supp false P₀ (Or.inl rfl) w hm)
                rw [hP0, ENNReal.toReal_zero, mul_zero, zero_add, hfin_child true w hw1]
                split_ifs <;> simp
              · have hP0 : P₀ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
                  hw0 (hpath_of_supp false P₀ (Or.inl rfl) w hm)
                have hP1 : P₁ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
                  hw1 (hpath_of_supp true P₁ (Or.inl rfl) w hm)
                simp [hP0, hP1]
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hrhs :
            (∑ w : ProtocolNode p, ((qv.bind fun b => if b then P₁ else P₀) w).toReal *
                ProtocolNode.accKLA D j ε K_max x 0 w) - ProtocolNode.accKLA D j ε K_max x 0 v =
            klBits qAv rv +
              (qv false).toReal * ((∑ w, (P₀ w).toReal * ProtocolNode.accKLA D j ε K_max x 0 w) -
                ProtocolNode.accKLA D j ε K_max x 0 v₀) +
              (qv true).toReal * ((∑ w, (P₁ w).toReal * ProtocolNode.accKLA D j ε K_max x 0 w) -
                ProtocolNode.accKLA D j ε K_max x 0 v₁) := by
          have hs :
              ∑ w : ProtocolNode p, ((qv.bind fun b => if b then P₁ else P₀) w).toReal *
                  ProtocolNode.accKLA D j ε K_max x 0 w =
              (qv false).toReal * (∑ w, (P₀ w).toReal * ProtocolNode.accKLA D j ε K_max x 0 w) +
              (qv true).toReal * (∑ w, (P₁ w).toReal * ProtocolNode.accKLA D j ε K_max x 0 w) := by
            simp_rw [hbind_eval, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          rw [hs, ProtocolNode.accKLA_stepChild, ProtocolNode.accKLA_stepChild]
          have htr : (qv true).toReal = 1 - (qv false).toReal := by linarith
          dsimp only [qAv, rv]
          rw [htr]; ring
        rw [hsplit, hrhs]
        have hchild_le : ∀ (b : Bool) (stB : BlockState L) (PB : PMF (ProtocolNode p))
          (vB : ProtocolNode p),
            (∑ w, if (finalState D j ε K_max L x y vB stB w).steepA && !stB.steepA then
              (PB w).toReal else 0) ≤
              2 * ((∑ w, (PB w).toReal * ProtocolNode.accKLA D j ε K_max x 0 w) -
                ProtocolNode.accKLA D j ε K_max x 0 vB) →
            (∑ w, if (finalState D j ε K_max L x y vB stB w).steepA then (PB w).toReal else 0) ≤
              (if stB.steepA then 1 else 0) +
              2 * ((∑ w, (PB w).toReal * ProtocolNode.accKLA D j ε K_max x 0 w) -
                ProtocolNode.accKLA D j ε K_max x 0 vB) := by
          intro _ stB PB vB hihB
          cases hsB : stB.steepA
          · simp only [hsB, Bool.not_false, Bool.and_true] at hihB
            simp [hihB]
          · simp only [↓reduceIte]
            have h1 : ∑ w, (if (finalState D j ε K_max L x y vB stB w).steepA then
                (PB w).toReal else 0) ≤ 1 := by
              calc _ ≤ ∑ w, (PB w).toReal := Finset.sum_le_sum fun w _ => by
                    split_ifs
                    · exact le_rfl
                    · exact ENNReal.toReal_nonneg
                _ = 1 := PMF.sum_toReal PB
            have hnn : 0 ≤ (∑ w, (PB w).toReal * ProtocolNode.accKLA D j ε K_max x 0 w) -
                ProtocolNode.accKLA D j ε K_max x 0 vB := by
              have h0 : (0 : ℝ) ≤ ∑ w, if (finalState D j ε K_max L x y vB stB w).steepA &&
                  !stB.steepA then (PB w).toReal else 0 :=
                Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
              linarith
            linarith
        have hc0 := hchild_le false st₀ P₀ v₀ hih0.2.2.2.2.1
        have hc1 := hchild_le true st₁ P₁ v₁ hih1.2.2.2.2.1
        have hstep_steep :
            (qv false).toReal * (if st₀.steepA then (1 : ℝ) else 0) +
            (qv true).toReal * (if st₁.steepA then (1 : ℝ) else 0) ≤ 2 * klBits qAv rv := by
          dsimp only [st₀, st₁, qv]
          simp only [BlockState.step_eq, ProtocolNode.stepBit_eq]
          cases hB : v.isBobNode with
          | true =>
            simp only [↓reduceIte]
            cases steepBit L (ProtocolNode.bitB D j ε K_max y v) (ProtocolNode.refBit D v) <;>
              (simp only [hstA_false, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero];
               linarith [hklA_nn])
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hst : steepBit L (ProtocolNode.bitA D j ε K_max x v)
                (ProtocolNode.refBit D v) with
            | none =>
              simp only [hstA_false, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
              linarith [hklA_nn]
            | some bk =>
              rcases bk with ⟨bStar, kStar⟩
              have hsp := steepBit_spec hst
              have hkl_ge : (ProtocolNode.bitA D j ε K_max x v bStar).toReal / 2 ≤
                  klBits qAv rv :=
                klBits_bool_ge_half_of_four_mul
                  (ProtocolNode.bitA_support_subset D j hε K_max x v) hsp.1.le
              cases bStar <;> simp <;> linarith
        have hm0 := mul_le_mul_of_nonneg_left hc0 (ENNReal.toReal_nonneg (a := qv false))
        have hm1 := mul_le_mul_of_nonneg_left hc1 (ENNReal.toReal_nonneg (a := qv true))
        linarith
      · -- Part 6: Bob steep-jump probability `≤ 2 * K_B_block` (symmetric to Part 5).
        simp only [hstB_false, Bool.not_false, Bool.and_true]
        rw [hbd_eq]
        have hsplit :
            ∑ w : ProtocolNode p,
              (if (finalState D j ε K_max L x y v st w).steepB then
                ((qv.bind fun b => if b then P₁ else P₀) w).toReal else 0) =
            (qv false).toReal * (∑ w, if (finalState D j ε K_max L x y v₀ st₀ w).steepB then
                (P₀ w).toReal else 0) +
            (qv true).toReal * (∑ w, if (finalState D j ε K_max L x y v₁ st₁ w).steepB then
                (P₁ w).toReal else 0) := by
          have hpt : ∀ w : ProtocolNode p,
              (if (finalState D j ε K_max L x y v st w).steepB then
                ((qv.bind fun b => if b then P₁ else P₀) w).toReal else 0) =
              (qv false).toReal * (if (finalState D j ε K_max L x y v₀ st₀ w).steepB then
                (P₀ w).toReal else 0) +
              (qv true).toReal * (if (finalState D j ε K_max L x y v₁ st₁ w).steepB then
                (P₁ w).toReal else 0) := by
            intro w
            rw [hbind_eval]
            by_cases hw0 : (pathBitsFrom v₀ w).isSome = true
            · have hP1 : P₁ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
                hdisj_path w ⟨hw0, hpath_of_supp true P₁ (Or.inl rfl) w hm⟩
              rw [hP1, ENNReal.toReal_zero, mul_zero, add_zero, hfin_child false w hw0]
              split_ifs <;> simp
            · by_cases hw1 : (pathBitsFrom v₁ w).isSome = true
              · have hP0 : P₀ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
                  hw0 (hpath_of_supp false P₀ (Or.inl rfl) w hm)
                rw [hP0, ENNReal.toReal_zero, mul_zero, zero_add, hfin_child true w hw1]
                split_ifs <;> simp
              · have hP0 : P₀ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
                  hw0 (hpath_of_supp false P₀ (Or.inl rfl) w hm)
                have hP1 : P₁ w = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
                  hw1 (hpath_of_supp true P₁ (Or.inl rfl) w hm)
                simp [hP0, hP1]
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hrhs :
            (∑ w : ProtocolNode p, ((qv.bind fun b => if b then P₁ else P₀) w).toReal *
                ProtocolNode.accKLB D j ε K_max y 0 w) - ProtocolNode.accKLB D j ε K_max y 0 v =
            klBits qBv rv +
              (qv false).toReal * ((∑ w, (P₀ w).toReal * ProtocolNode.accKLB D j ε K_max y 0 w) -
                ProtocolNode.accKLB D j ε K_max y 0 v₀) +
              (qv true).toReal * ((∑ w, (P₁ w).toReal * ProtocolNode.accKLB D j ε K_max y 0 w) -
                ProtocolNode.accKLB D j ε K_max y 0 v₁) := by
          have hs :
              ∑ w : ProtocolNode p, ((qv.bind fun b => if b then P₁ else P₀) w).toReal *
                  ProtocolNode.accKLB D j ε K_max y 0 w =
              (qv false).toReal * (∑ w, (P₀ w).toReal * ProtocolNode.accKLB D j ε K_max y 0 w) +
              (qv true).toReal * (∑ w, (P₁ w).toReal * ProtocolNode.accKLB D j ε K_max y 0 w) := by
            simp_rw [hbind_eval, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          rw [hs, ProtocolNode.accKLB_stepChild, ProtocolNode.accKLB_stepChild]
          have htr : (qv true).toReal = 1 - (qv false).toReal := by linarith
          dsimp only [qBv, rv]
          rw [htr]; ring
        rw [hsplit, hrhs]
        have hchild_le : ∀ (b : Bool) (stB : BlockState L) (PB : PMF (ProtocolNode p))
          (vB : ProtocolNode p),
            (∑ w, if (finalState D j ε K_max L x y vB stB w).steepB && !stB.steepB then
              (PB w).toReal else 0) ≤
              2 * ((∑ w, (PB w).toReal * ProtocolNode.accKLB D j ε K_max y 0 w) -
                ProtocolNode.accKLB D j ε K_max y 0 vB) →
            (∑ w, if (finalState D j ε K_max L x y vB stB w).steepB then (PB w).toReal else 0) ≤
              (if stB.steepB then 1 else 0) +
              2 * ((∑ w, (PB w).toReal * ProtocolNode.accKLB D j ε K_max y 0 w) -
                ProtocolNode.accKLB D j ε K_max y 0 vB) := by
          intro _ stB PB vB hihB
          cases hsB : stB.steepB
          · simp only [hsB, Bool.not_false, Bool.and_true] at hihB
            simp [hihB]
          · simp only [↓reduceIte]
            have h1 : ∑ w, (if (finalState D j ε K_max L x y vB stB w).steepB then
                (PB w).toReal else 0) ≤ 1 := by
              calc _ ≤ ∑ w, (PB w).toReal := Finset.sum_le_sum fun w _ => by
                    split_ifs
                    · exact le_rfl
                    · exact ENNReal.toReal_nonneg
                _ = 1 := PMF.sum_toReal PB
            have hnn : 0 ≤ (∑ w, (PB w).toReal * ProtocolNode.accKLB D j ε K_max y 0 w) -
                ProtocolNode.accKLB D j ε K_max y 0 vB := by
              have h0 : (0 : ℝ) ≤ ∑ w, if (finalState D j ε K_max L x y vB stB w).steepB &&
                  !stB.steepB then (PB w).toReal else 0 :=
                Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
              linarith
            linarith
        have hc0 := hchild_le false st₀ P₀ v₀ hih0.2.2.2.2.2
        have hc1 := hchild_le true st₁ P₁ v₁ hih1.2.2.2.2.2
        have hstep_steep :
            (qv false).toReal * (if st₀.steepB then (1 : ℝ) else 0) +
            (qv true).toReal * (if st₁.steepB then (1 : ℝ) else 0) ≤ 2 * klBits qBv rv := by
          dsimp only [st₀, st₁, qv]
          simp only [BlockState.step_eq, ProtocolNode.stepBit_eq]
          cases hB : v.isBobNode with
          | true =>
            simp only [↓reduceIte]
            cases hst : steepBit L (ProtocolNode.bitB D j ε K_max y v)
                (ProtocolNode.refBit D v) with
            | none =>
              simp only [hstB_false, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
              linarith [hklB_nn]
            | some bk =>
              rcases bk with ⟨bStar, kStar⟩
              have hsp := steepBit_spec hst
              have hkl_ge : (ProtocolNode.bitB D j ε K_max y v bStar).toReal / 2 ≤
                  klBits qBv rv :=
                klBits_bool_ge_half_of_four_mul
                  (ProtocolNode.bitB_support_subset D j hε K_max y v) hsp.1.le
              cases bStar <;> simp <;> linarith
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases steepBit L (ProtocolNode.bitA D j ε K_max x v) (ProtocolNode.refBit D v) <;>
              (simp only [hstB_false, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero];
               linarith [hklB_nn])
        have hm0 := mul_le_mul_of_nonneg_left hc0 (ENNReal.toReal_nonneg (a := qv false))
        have hm1 := mul_le_mul_of_nonneg_left hc1 (ENNReal.toReal_nonneg (a := qv true))
        linarith

end BlockRejectionSampler

end Papers.arxiv_2411_03296

end
