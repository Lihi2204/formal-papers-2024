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

public import Papers.arxiv_2411_03296.DirectProductBlock

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Communication Direct Product Theorem (`thm: direct product`, [BRWY13])

This module completes the unconditional proof of the Braverman–Rao–Weinstein–Yehudayoff direct
product theorem for two-way communication relations over product distributions
(`thm: direct product`, [BRWY13], `main.tex:1011-1016`) in *Quantum Communication Advantage in
TFNP* (`arXiv:2411.03296`), strictly under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2411_03296.aliceSendFin`, `Papers.arxiv_2411_03296.bobSendFin`: binary tree
  gadgets transmitting an element of `Fin (2 ^ k)` in `k` bits.
* `Papers.arxiv_2411_03296.BlockState`: per-block likelihood ratios, dyadic steep-jump bucket
  counters, and steep-jump stopping flags.
* `Papers.arxiv_2411_03296.blockDist`, `Papers.arxiv_2411_03296.expectedBlocks`,
  `Papers.arxiv_2411_03296.attemptKernel`: exact stopped block distribution, expected block
  count, and one-attempt Markov transition kernel.

## Main results

* `Papers.arxiv_2411_03296.thm_direct_product`: explicit universal constant `c₀ > 0` such that
  if `0 < n`, `T * (log₂ (T + 2)) ^ 2 ≤ c₀ * n * C`, and `maxSuccessProb R (μX × μY) C ≤ 2 / 3`,
  then `maxSuccessProb (prodRel R n) (prodDist μX μY n) T ≤ 2 ^ (-10⁻⁶ * n)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### 1. Finite-message communication gadgets -/

section SendFinGadgets

variable {X Y Z : Type*}

/-- Alice sends `k` bits encoding `f x : Fin (2 ^ k)` and then executes `cont (f x)`. -/
def aliceSendFin : ∀ (k : ℕ), (X → Fin (2 ^ k)) → (Fin (2 ^ k) → Protocol X Y Z) →
    Protocol X Y Z
  | 0, _, cont => cont ⟨0, by simp⟩
  | k + 1, f, cont =>
      .alice (fun x => (f x).1 % 2 == 1)
        (aliceSendFin k (fun x => ⟨(f x).1 / 2, by
            have := (f x).2; have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega⟩)
          (fun r => cont ⟨2 * r.1, by have := r.2; rw [pow_succ']; omega⟩))
        (aliceSendFin k (fun x => ⟨(f x).1 / 2, by
            have := (f x).2; have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega⟩)
          (fun r => cont ⟨2 * r.1 + 1, by have := r.2; rw [pow_succ']; omega⟩))

/-- Bob sends `k` bits encoding `g y : Fin (2 ^ k)` and then executes `cont (g y)`. -/
def bobSendFin : ∀ (k : ℕ), (Y → Fin (2 ^ k)) → (Fin (2 ^ k) → Protocol X Y Z) →
    Protocol X Y Z
  | 0, _, cont => cont ⟨0, by simp⟩
  | k + 1, g, cont =>
      .bob (fun y => (g y).1 % 2 == 1)
        (bobSendFin k (fun y => ⟨(g y).1 / 2, by
            have := (g y).2; have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega⟩)
          (fun r => cont ⟨2 * r.1, by have := r.2; rw [pow_succ']; omega⟩))
        (bobSendFin k (fun y => ⟨(g y).1 / 2, by
            have := (g y).2; have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega⟩)
          (fun r => cont ⟨2 * r.1 + 1, by have := r.2; rw [pow_succ']; omega⟩))

theorem aliceSendFin_run : ∀ (k : ℕ) (f : X → Fin (2 ^ k)) (cont : Fin (2 ^ k) → Protocol X Y Z)
    (x : X) (y : Y), (aliceSendFin k f cont).run x y = (cont (f x)).run x y
  | 0, f, cont, x, y => by
    have h0 : f x = ⟨0, by simp⟩ := Fin.ext (by have := (f x).2; simp at this; omega)
    simp [aliceSendFin, h0]
  | k + 1, f, cont, x, y => by
    simp only [aliceSendFin, Protocol.run]
    by_cases hmod : (f x).1 % 2 = 1
    · have hb : ((f x).1 % 2 == 1) = true := by simp [hmod]
      simp only [hb, Bool.cond_true, aliceSendFin_run]
      have heq : (⟨2 * ((f x).1 / 2) + 1, by
          have := (f x).2; have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega⟩ :
          Fin (2 ^ (k + 1))) = f x :=
        Fin.ext (by dsimp; omega)
      rw [heq]
    · have hb : ((f x).1 % 2 == 1) = false := by simp [hmod]
      simp only [hb, Bool.cond_false, aliceSendFin_run]
      have heq : (⟨2 * ((f x).1 / 2), by
          have := (f x).2; have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega⟩ :
          Fin (2 ^ (k + 1))) = f x :=
        Fin.ext (by dsimp; omega)
      rw [heq]

theorem bobSendFin_run : ∀ (k : ℕ) (g : Y → Fin (2 ^ k)) (cont : Fin (2 ^ k) → Protocol X Y Z)
    (x : X) (y : Y), (bobSendFin k g cont).run x y = (cont (g y)).run x y
  | 0, g, cont, x, y => by
    have h0 : g y = ⟨0, by simp⟩ := Fin.ext (by have := (g y).2; simp at this; omega)
    simp [bobSendFin, h0]
  | k + 1, g, cont, x, y => by
    simp only [bobSendFin, Protocol.run]
    by_cases hmod : (g y).1 % 2 = 1
    · have hb : ((g y).1 % 2 == 1) = true := by simp [hmod]
      simp only [hb, Bool.cond_true, bobSendFin_run]
      have heq : (⟨2 * ((g y).1 / 2) + 1, by
          have := (g y).2; have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega⟩ :
          Fin (2 ^ (k + 1))) = g y :=
        Fin.ext (by dsimp; omega)
      rw [heq]
    · have hb : ((g y).1 % 2 == 1) = false := by simp [hmod]
      simp only [hb, Bool.cond_false, bobSendFin_run]
      have heq : (⟨2 * ((g y).1 / 2), by
          have := (g y).2; have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega⟩ :
          Fin (2 ^ (k + 1))) = g y :=
        Fin.ext (by dsimp; omega)
      rw [heq]

theorem aliceSendFin_depth_le : ∀ (k : ℕ) (f : X → Fin (2 ^ k))
    (cont : Fin (2 ^ k) → Protocol X Y Z) {d : ℕ},
    (∀ i, (cont i).depth ≤ d) → (aliceSendFin k f cont).depth ≤ k + d
  | 0, _, cont, d, hd => by simpa [aliceSendFin] using hd ⟨0, by simp⟩
  | k + 1, f, cont, d, hd => by
    simp only [aliceSendFin, Protocol.depth]
    let f' : X → Fin (2 ^ k) := fun x => ⟨(f x).1 / 2, by
      have := (f x).2; have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega⟩
    have h0 := aliceSendFin_depth_le k f'
      (fun r => cont ⟨2 * r.1, by have := r.2; rw [pow_succ']; omega⟩) (fun r => hd _)
    have h1 := aliceSendFin_depth_le k f'
      (fun r => cont ⟨2 * r.1 + 1, by have := r.2; rw [pow_succ']; omega⟩) (fun r => hd _)
    dsimp only [f'] at h0 h1
    omega

theorem bobSendFin_depth_le : ∀ (k : ℕ) (g : Y → Fin (2 ^ k))
    (cont : Fin (2 ^ k) → Protocol X Y Z) {d : ℕ},
    (∀ i, (cont i).depth ≤ d) → (bobSendFin k g cont).depth ≤ k + d
  | 0, _, cont, d, hd => by simpa [bobSendFin] using hd ⟨0, by simp⟩
  | k + 1, g, cont, d, hd => by
    simp only [bobSendFin, Protocol.depth]
    let g' : Y → Fin (2 ^ k) := fun y => ⟨(g y).1 / 2, by
      have := (g y).2; have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k; omega⟩
    have h0 := bobSendFin_depth_le k g'
      (fun r => cont ⟨2 * r.1, by have := r.2; rw [pow_succ']; omega⟩) (fun r => hd _)
    have h1 := bobSendFin_depth_le k g'
      (fun r => cont ⟨2 * r.1 + 1, by have := r.2; rw [pow_succ']; omega⟩) (fun r => hd _)
    dsimp only [g'] at h0 h1
    omega

end SendFinGadgets

section ExpectedBlocksAndCompression

variable {X Y Z : Type*} [Fintype X] [Fintype Y]

/-- Probability that a single block starting at `(v, BlockState.init L)` stops at a non-leaf node
is at most `6` times the expected Alice+Bob KL consumed in that block! -/
theorem prob_blockDist_notLeaf_le {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (K_max : ℝ) (L : ℕ) (x : X) (y : Y) (v : ProtocolNode p) :
    (∑ w : ProtocolNode p,
        if w.isLeaf then 0 else (blockDist D j ε K_max L x y v (BlockState.init L) w).toReal) ≤
      6 * (ProtocolNode.remKL D j ε K_max x y v -
        ∑ w : ProtocolNode p, (blockDist D j ε K_max L x y v (BlockState.init L) w).toReal *
          ProtocolNode.remKL D j ε K_max x y w) := by
  classical
  set P := blockDist D j ε K_max L x y v (BlockState.init L)
  set PA := blockDistRefA D j ε K_max L x y v (BlockState.init L)
  set PB := blockDistRefB D j ε K_max L x y v (BlockState.init L)
  set fSt := finalState D j ε K_max L x y v (BlockState.init L)
  have hinv := blockDist_invariants D j hε K_max L x y v (BlockState.init L)
    (by simp) (by simp)
  set KA : ℝ := (∑ w, (P w).toReal * ProtocolNode.accKLA D j ε K_max x 0 w) -
      ProtocolNode.accKLA D j ε K_max x 0 v
  set KB : ℝ := (∑ w, (P w).toReal * ProtocolNode.accKLB D j ε K_max y 0 w) -
      ProtocolNode.accKLB D j ε K_max y 0 v
  -- First identify `remKL v - E_P[remKL w] = KA + KB` via `remKL_eq_sub_acc` and
  -- `blockDist_bind_simTruncNode`!
  have hrem_eq :
      ProtocolNode.remKL D j ε K_max x y v -
        ∑ w : ProtocolNode p, (P w).toReal * ProtocolNode.remKL D j ε K_max x y w = KA + KB := by
    simp_rw [ProtocolNode.remKL_eq_sub_acc]
    have hbind :
        ∑ w : ProtocolNode p, (P w).toReal *
          (∑ u : ProtocolNode p, (ProtocolNode.simTruncNode D j ε K_max x y w u).toReal *
            (ProtocolNode.accKLA D j ε K_max x 0 u + ProtocolNode.accKLB D j ε K_max y 0 u)) =
        ∑ u : ProtocolNode p, (ProtocolNode.simTruncNode D j ε K_max x y v u).toReal *
          (ProtocolNode.accKLA D j ε K_max x 0 u + ProtocolNode.accKLB D j ε K_max y 0 u) := by
      have hbd : P.bind (ProtocolNode.simTruncNode D j ε K_max x y) =
          ProtocolNode.simTruncNode D j ε K_max x y v :=
        blockDist_bind_simTruncNode D j ε K_max L x y v (BlockState.init L)
      rw [← hbd]
      have hpt : ∀ u : ProtocolNode p,
          ((P.bind (ProtocolNode.simTruncNode D j ε K_max x y)) u).toReal =
            ∑ w : ProtocolNode p, (P w).toReal *
              (ProtocolNode.simTruncNode D j ε K_max x y w u).toReal := fun u => by
        rw [PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
        refine Finset.sum_congr rfl fun w _ => ENNReal.toReal_mul
      simp_rw [hpt, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => by rw [← Finset.mul_sum]
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib] at hbind ⊢
    dsimp only [KA, KB]
    linarith
  rw [hrem_eq]
  -- Bound the 6 non-leaf stopping events:
  -- 1 & 2: mild jumps (`4 < rA`, `4 < rB`) via `klBits_event_ge_half_of_four_mul`.
  set EmA : Finset (ProtocolNode p) := Finset.univ.filter fun w => 4 < (fSt w).rA
  set EmB : Finset (ProtocolNode p) := Finset.univ.filter fun w => 4 < (fSt w).rB
  have hmA : ∑ w ∈ EmA, (P w).toReal ≤ 2 * KA := by
    have h4 : 4 * (∑ w ∈ EmA, (PA w).toReal) ≤ ∑ w ∈ EmA, (P w).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      have hr : (P w).toReal = (fSt w).rA * (PA w).toReal := by
        simpa only [show (BlockState.init L).rA = 1 from rfl, mul_one] using (hinv.2.1 w).1
      have hlt : 4 < (fSt w).rA := (Finset.mem_filter.mp hw).2
      nlinarith [ENNReal.toReal_nonneg (a := PA w)]
    have hkl : (∑ w ∈ EmA, (P w).toReal) / 2 ≤ klBits P PA := klBits_event_ge_half_of_four_mul
      (blockDist_support_subset_refA D j hε K_max L x y v (BlockState.init L)) EmA h4
    have hkl_eq : klBits P PA = KA := hinv.2.2.1
    linarith
  have hmB : ∑ w ∈ EmB, (P w).toReal ≤ 2 * KB := by
    have h4 : 4 * (∑ w ∈ EmB, (PB w).toReal) ≤ ∑ w ∈ EmB, (P w).toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw => ?_
      have hr : (P w).toReal = (fSt w).rB * (PB w).toReal := by
        simpa only [show (BlockState.init L).rB = 1 from rfl, mul_one] using (hinv.2.1 w).2
      have hlt : 4 < (fSt w).rB := (Finset.mem_filter.mp hw).2
      nlinarith [ENNReal.toReal_nonneg (a := PB w)]
    have hkl : (∑ w ∈ EmB, (P w).toReal) / 2 ≤ klBits P PB := klBits_event_ge_half_of_four_mul
      (blockDist_support_subset_refB D j hε K_max L x y v (BlockState.init L)) EmB h4
    have hkl_eq : klBits P PB = KB := hinv.2.2.2.1
    linarith
  -- 3 & 4: steep jumps directly from `hinv.2.2.2.2`.
  have hsA : (∑ w, if (fSt w).steepA then (P w).toReal else 0) ≤ 2 * KA := by
    simpa only [show (BlockState.init L).steepA = false from rfl, Bool.not_false,
      Bool.and_true] using hinv.2.2.2.2.1
  have hsB : (∑ w, if (fSt w).steepB then (P w).toReal else 0) ≤ 2 * KB := by
    simpa only [show (BlockState.init L).steepB = false from rfl, Bool.not_false,
      Bool.and_true] using hinv.2.2.2.2.2
  -- Helper: walking `pathBitsFrom u w' = some bs` reaches `w'`.
  have hfold : ∀ {q : Protocol (Fin n → X) (Fin n → Y) O} (u w' : ProtocolNode q)
      (bs : List Bool), pathBitsFrom u w' = some bs →
      bs.foldl (fun cur b => ProtocolNode.stepChild cur b) u = w' := by
    intro q u w' bs
    induction bs generalizing u with
    | nil =>
      intro hpb
      exact eq_of_pathBitsFrom_eq_some_nil hpb
    | cons b bs ihb =>
      intro hpb
      exact ihb _ (pathBitsFrom_stepChild_of_cons hpb)
  -- 5 & 6: counter overflows via Markov's inequality on `accKLA w - accKLA v` / `accKLB w - accKLB
  -- v`.
  have hcA : (∑ w, if ∃ k : Fin L, 2 ^ (k.1 + 1) ≤ (fSt w).cA k then (P w).toReal else 0) ≤
      2 * KA := by
    have hKA_diff :
        KA = ∑ w : ProtocolNode p, (P w).toReal *
          (ProtocolNode.accKLA D j ε K_max x 0 w - ProtocolNode.accKLA D j ε K_max x 0 v) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]; rfl
    rw [hKA_diff, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : w ∈ P.support
    · have h0 := hinv.1 w hw
      have hdiff_nn : 0 ≤ ProtocolNode.accKLA D j ε K_max x 0 w -
          ProtocolNode.accKLA D j ε K_max x 0 v := by
        by_cases hL : L = 0
        · have hkl_ge : ∀ (u : ProtocolNode p) (bs : List Bool),
              ProtocolNode.accKLA D j ε K_max x 0 u ≤
                ProtocolNode.accKLA D j ε K_max x 0
                  (bs.foldl (fun cur b => ProtocolNode.stepChild cur b) u) := by
            intro u bs
            induction bs generalizing u with
            | nil => exact le_rfl
            | cons b bs ih =>
              simp only [List.foldl_cons]
              have hstep : ProtocolNode.accKLA D j ε K_max x 0 u ≤
                  ProtocolNode.accKLA D j ε K_max x 0 (ProtocolNode.stepChild u b) := by
                rw [ProtocolNode.accKLA_stepChild]
                linarith [klBits_nonneg (ProtocolNode.bitA_support_subset D j hε K_max x u)]
              exact hstep.trans (ih _)
          obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp h0.1
          have hle := hkl_ge v bs; rw [hfold v w bs hbs] at hle; linarith
        · have hk0 : Fin L := ⟨0, Nat.pos_of_ne_zero hL⟩
          have hck := (h0.2.2.1 hk0).2
          have hnn : 0 ≤ (((fSt w).cA hk0 - (BlockState.init L).cA hk0 : ℕ) : ℝ) *
              (2 : ℝ) ^ (-((hk0.1 + 2 : ℕ) : ℤ)) := by positivity
          linarith
      split_ifs with hcnt
      · obtain ⟨k, hk⟩ := hcnt
        have hck : (((fSt w).cA k - (BlockState.init L).cA k : ℕ) : ℝ) *
            (2 : ℝ) ^ (-((k.1 + 2 : ℕ) : ℤ)) ≤
              ProtocolNode.accKLA D j ε K_max x 0 w - ProtocolNode.accKLA D j ε K_max x 0 v :=
          (h0.2.2.1 k).2
        simp only [BlockState.init_cA, Nat.sub_zero] at hck
        have hhalf : (1 / 2 : ℝ) ≤ ((fSt w).cA k : ℝ) * (2 : ℝ) ^ (-((k.1 + 2 : ℕ) : ℤ)) := by
          have hkR : (2 : ℝ) ^ (k.1 + 1) ≤ ((fSt w).cA k : ℝ) := by exact_mod_cast hk
          have hmul : (2 : ℝ) ^ (k.1 + 1) * (2 : ℝ) ^ (-((k.1 + 2 : ℕ) : ℤ)) = 1 / 2 := by
            rw [← zpow_natCast (2 : ℝ) (k.1 + 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            have heq : ((k.1 + 1 : ℕ) : ℤ) + -((k.1 + 2 : ℕ) : ℤ) = -1 := by omega
            rw [heq, zpow_neg_one, one_div]
          nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-((k.1 + 2 : ℕ) : ℤ))]
        nlinarith [ENNReal.toReal_nonneg (a := P w)]
      · exact mul_nonneg (by norm_num) (mul_nonneg ENNReal.toReal_nonneg hdiff_nn)
    · have h0 : P w = 0 := (PMF.apply_eq_zero_iff _ _).mpr hw
      simp [h0]
  have hcB : (∑ w, if ∃ k : Fin L, 2 ^ (k.1 + 1) ≤ (fSt w).cB k then (P w).toReal else 0) ≤
      2 * KB := by
    have hKB_diff :
        KB = ∑ w : ProtocolNode p, (P w).toReal *
          (ProtocolNode.accKLB D j ε K_max y 0 w - ProtocolNode.accKLB D j ε K_max y 0 v) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]; rfl
    rw [hKB_diff, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : w ∈ P.support
    · have h0 := hinv.1 w hw
      have hdiff_nn : 0 ≤ ProtocolNode.accKLB D j ε K_max y 0 w -
          ProtocolNode.accKLB D j ε K_max y 0 v := by
        by_cases hL : L = 0
        · have hkl_ge : ∀ (u : ProtocolNode p) (bs : List Bool),
              ProtocolNode.accKLB D j ε K_max y 0 u ≤
                ProtocolNode.accKLB D j ε K_max y 0
                  (bs.foldl (fun cur b => ProtocolNode.stepChild cur b) u) := by
            intro u bs
            induction bs generalizing u with
            | nil => exact le_rfl
            | cons b bs ih =>
              simp only [List.foldl_cons]
              have hstep : ProtocolNode.accKLB D j ε K_max y 0 u ≤
                  ProtocolNode.accKLB D j ε K_max y 0 (ProtocolNode.stepChild u b) := by
                rw [ProtocolNode.accKLB_stepChild]
                linarith [klBits_nonneg (ProtocolNode.bitB_support_subset D j hε K_max y u)]
              exact hstep.trans (ih _)
          obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp h0.1
          have hle := hkl_ge v bs; rw [hfold v w bs hbs] at hle; linarith
        · have hk0 : Fin L := ⟨0, Nat.pos_of_ne_zero hL⟩
          have hck := (h0.2.2.2 hk0).2
          have hnn : 0 ≤ (((fSt w).cB hk0 - (BlockState.init L).cB hk0 : ℕ) : ℝ) *
              (2 : ℝ) ^ (-((hk0.1 + 2 : ℕ) : ℤ)) := by positivity
          linarith
      split_ifs with hcnt
      · obtain ⟨k, hk⟩ := hcnt
        have hck : (((fSt w).cB k - (BlockState.init L).cB k : ℕ) : ℝ) *
            (2 : ℝ) ^ (-((k.1 + 2 : ℕ) : ℤ)) ≤
              ProtocolNode.accKLB D j ε K_max y 0 w - ProtocolNode.accKLB D j ε K_max y 0 v :=
          (h0.2.2.2 k).2
        simp only [BlockState.init_cB, Nat.sub_zero] at hck
        have hhalf : (1 / 2 : ℝ) ≤ ((fSt w).cB k : ℝ) * (2 : ℝ) ^ (-((k.1 + 2 : ℕ) : ℤ)) := by
          have hkR : (2 : ℝ) ^ (k.1 + 1) ≤ ((fSt w).cB k : ℝ) := by exact_mod_cast hk
          have hmul : (2 : ℝ) ^ (k.1 + 1) * (2 : ℝ) ^ (-((k.1 + 2 : ℕ) : ℤ)) = 1 / 2 := by
            rw [← zpow_natCast (2 : ℝ) (k.1 + 1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            have heq : ((k.1 + 1 : ℕ) : ℤ) + -((k.1 + 2 : ℕ) : ℤ) = -1 := by omega
            rw [heq, zpow_neg_one, one_div]
          nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-((k.1 + 2 : ℕ) : ℤ))]
        nlinarith [ENNReal.toReal_nonneg (a := P w)]
      · exact mul_nonneg (by norm_num) (mul_nonneg ENNReal.toReal_nonneg hdiff_nn)
    · have h0 : P w = 0 := (PMF.apply_eq_zero_iff _ _).mpr hw
      simp [h0]
  -- Union bound over the 6 stopping conditions!
  have hunion :
      (∑ w : ProtocolNode p, if w.isLeaf then 0 else (P w).toReal) ≤
        (∑ w ∈ EmA, (P w).toReal) + (∑ w ∈ EmB, (P w).toReal) +
        (∑ w, if (fSt w).steepA then (P w).toReal else 0) +
        (∑ w, if (fSt w).steepB then (P w).toReal else 0) +
        (∑ w, if ∃ k : Fin L, 2 ^ (k.1 + 1) ≤ (fSt w).cA k then (P w).toReal else 0) +
        (∑ w, if ∃ k : Fin L, 2 ^ (k.1 + 1) ≤ (fSt w).cB k then (P w).toReal else 0) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : w ∈ P.support
    · have hnn : ∀ (c : Prop) [Decidable c], (0 : ℝ) ≤ if c then (P w).toReal else 0 :=
        fun c _ => by split_ifs <;> positivity
      cases hl : w.isLeaf with
      | true =>
        simp only [↓reduceIte]
        linarith [hnn (4 < (fSt w).rA), hnn (4 < (fSt w).rB), hnn ((fSt w).steepA = true),
          hnn ((fSt w).steepB = true), hnn (∃ k : Fin L, 2 ^ (k.1 + 1) ≤ (fSt w).cA k),
          hnn (∃ k : Fin L, 2 ^ (k.1 + 1) ≤ (fSt w).cB k)]
      | false =>
        have hst : BlockState.stopped w (fSt w) = true := (hinv.1 w hw).2.1
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [BlockState.stopped_eq, BlockState.stoppedA_eq, BlockState.stoppedB_eq] at hst
        simp only [hl, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hst
        rcases hst with ((h1 | h2) | h3) | ((h4 | h5) | h6)
        · simp only [h1, ↓reduceIte]; linarith [hnn (4 < (fSt w).rB), hnn ((fSt w).steepA = true),
            hnn ((fSt w).steepB = true), hnn (∃ k : Fin L, 2 ^ (k.1 + 1) ≤ (fSt w).cA k),
            hnn (∃ k : Fin L, 2 ^ (k.1 + 1) ≤ (fSt w).cB k)]
        · simp only [h2, ↓reduceIte]; linarith [hnn (4 < (fSt w).rA), hnn (4 < (fSt w).rB),
            hnn ((fSt w).steepA = true), hnn ((fSt w).steepB = true),
            hnn (∃ k : Fin L, 2 ^ (k.1 + 1) ≤ (fSt w).cB k)]
        · simp only [h3, ↓reduceIte]; linarith [hnn (4 < (fSt w).rA), hnn (4 < (fSt w).rB),
            hnn ((fSt w).steepB = true), hnn (∃ k : Fin L, 2 ^ (k.1 + 1) ≤ (fSt w).cA k),
            hnn (∃ k : Fin L, 2 ^ (k.1 + 1) ≤ (fSt w).cB k)]
        · simp only [h4, ↓reduceIte]; linarith [hnn (4 < (fSt w).rA), hnn ((fSt w).steepA = true),
            hnn ((fSt w).steepB = true), hnn (∃ k : Fin L, 2 ^ (k.1 + 1) ≤ (fSt w).cA k),
            hnn (∃ k : Fin L, 2 ^ (k.1 + 1) ≤ (fSt w).cB k)]
        · simp only [h5, ↓reduceIte]; linarith [hnn (4 < (fSt w).rA), hnn (4 < (fSt w).rB),
            hnn ((fSt w).steepA = true), hnn ((fSt w).steepB = true),
            hnn (∃ k : Fin L, 2 ^ (k.1 + 1) ≤ (fSt w).cA k)]
        · simp only [h6, ↓reduceIte]; linarith [hnn (4 < (fSt w).rA), hnn (4 < (fSt w).rB),
            hnn ((fSt w).steepA = true), hnn (∃ k : Fin L, 2 ^ (k.1 + 1) ≤ (fSt w).cA k),
            hnn (∃ k : Fin L, 2 ^ (k.1 + 1) ≤ (fSt w).cB k)]
    · have h0 : P w = 0 := (PMF.apply_eq_zero_iff _ _).mpr hw
      simp [h0]
  linarith

/-- Expected number of blocks from node `v` until reaching a leaf of `p`. -/
def expectedBlocks {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) : ℝ :=
  if hv : v.isLeaf = true then 0
  else
    1 + ∑ w : {w : ProtocolNode p // w.remDepth < v.remDepth},
      (blockDist D j ε K_max L x y v (BlockState.init L) w.1).toReal *
        expectedBlocks D j ε K_max L x y w.1
termination_by v.remDepth

theorem expectedBlocks_nonneg {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) (v : ProtocolNode p) :
    0 ≤ expectedBlocks D j ε K_max L x y v := by
  suffices h : ∀ d : ℕ, ∀ v : ProtocolNode p, v.remDepth = d →
      0 ≤ expectedBlocks D j ε K_max L x y v from h v.remDepth v rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro v hd
    rw [expectedBlocks]
    cases hv : v.isLeaf with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceDIte]
      have hsum : 0 ≤ ∑ w : {w : ProtocolNode p // w.remDepth < v.remDepth},
          (blockDist D j ε K_max L x y v (BlockState.init L) w.1).toReal *
            expectedBlocks D j ε K_max L x y w.1 :=
        Finset.sum_nonneg fun w _ => mul_nonneg ENNReal.toReal_nonneg (ih _ (hd ▸ w.2) w.1 rfl)
      linarith

theorem expectedBlocks_unfold {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x : X) (y : Y) {v : ProtocolNode p} (hv : v.isLeaf = false) :
    expectedBlocks D j ε K_max L x y v =
      1 + ∑ w : ProtocolNode p,
        (blockDist D j ε K_max L x y v (BlockState.init L) w).toReal *
          expectedBlocks D j ε K_max L x y w := by
  classical
  have hv' : v.isLeaf ≠ true := by simp [hv]
  rw [expectedBlocks]; simp only [hv, Bool.false_eq_true, ↓reduceDIte]
  congr 1
  have hst : BlockState.stopped v (BlockState.init L) ≠ true := by
    rw [BlockState.stopped_init_eq_isLeaf]; exact hv'
  rw [← Finset.sum_subtype (Finset.univ.filter fun w : ProtocolNode p => w.remDepth < v.remDepth)
    (f := fun w : ProtocolNode p =>
      (blockDist D j ε K_max L x y v (BlockState.init L) w).toReal *
        expectedBlocks D j ε K_max L x y w)
    (fun w => by simp), Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs with hlt
  · rfl
  · have hnot : w ∉ (blockDist D j ε K_max L x y v (BlockState.init L)).support := fun hw =>
      hlt ((blockDist_support_remDepth_le D j ε K_max L x y v (BlockState.init L) hw).2 hst)
    have h0 : blockDist D j ε K_max L x y v (BlockState.init L) w = 0 :=
      (PMF.apply_eq_zero_iff _ _).mpr hnot
    simp [h0]

/-- Key expected-blocks bound: `expectedBlocks v ≤ (if v.isLeaf then 0 else 1) + 6 * remKL v`. -/
theorem expectedBlocks_le {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (K_max : ℝ) (L : ℕ) (x : X) (y : Y) (v : ProtocolNode p) :
    expectedBlocks D j ε K_max L x y v ≤
      (if v.isLeaf then 0 else 1) + 6 * ProtocolNode.remKL D j ε K_max x y v := by
  suffices h : ∀ d : ℕ, ∀ v : ProtocolNode p, v.remDepth = d →
      expectedBlocks D j ε K_max L x y v ≤
        (if v.isLeaf then 0 else 1) + 6 * ProtocolNode.remKL D j ε K_max x y v from
    h v.remDepth v rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro v hd
    cases hv : v.isLeaf with
    | true =>
      rw [expectedBlocks, ProtocolNode.remKL_of_isLeaf D j ε K_max x y hv]; simp [hv]
    | false =>
      have hnl : v.isLeaf = false := hv
      have hst : BlockState.stopped v (BlockState.init L) ≠ true := by
        rw [BlockState.stopped_init_eq_isLeaf, hv]; exact Bool.false_ne_true
      rw [expectedBlocks_unfold D j ε K_max L x y hnl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsum_le :
          ∑ w : ProtocolNode p,
            (blockDist D j ε K_max L x y v (BlockState.init L) w).toReal *
              expectedBlocks D j ε K_max L x y w ≤
          (∑ w : ProtocolNode p,
            if w.isLeaf then 0 else
              (blockDist D j ε K_max L x y v (BlockState.init L) w).toReal) +
          6 * ∑ w : ProtocolNode p,
            (blockDist D j ε K_max L x y v (BlockState.init L) w).toReal *
              ProtocolNode.remKL D j ε K_max x y w := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hw : w ∈ (blockDist D j ε K_max L x y v (BlockState.init L)).support
        · have hlt :=
            (blockDist_support_remDepth_le D j ε K_max L x y v (BlockState.init L) hw).2 hst
          have hrec := ih _ (hd ▸ hlt) w rfl
          have hmul := mul_le_mul_of_nonneg_left hrec
            (ENNReal.toReal_nonneg (a := blockDist D j ε K_max L x y v (BlockState.init L) w))
          split_ifs at hmul ⊢ <;> linarith
        · have h0 : blockDist D j ε K_max L x y v (BlockState.init L) w = 0 :=
            (PMF.apply_eq_zero_iff _ _).mpr hw
          simp [h0]
      have hnl_le := prob_blockDist_notLeaf_le D j hε K_max L x y v
      linarith

end ExpectedBlocksAndCompression

end Papers.arxiv_2411_03296

end
