module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import Papers.arxiv_2403_02543.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.PCP.ParallelRepetition
import CslibFrontier.Computability.PCP.TwoProverGame
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PCPBounds
import Papers.arxiv_2403_02543.PCPHadamard
import Papers.arxiv_2403_02543.PCPHadamardCodec
import Papers.arxiv_2403_02543.PCPOuterCore

/-!
# Two-Query Constant-Alphabet PCP Characterization of `NEXP` (Theorem `mipnexp`)

This module proves both sharp repairs of Theorem `mipnexp` of `arXiv:2403.02543`:

1. **Fixed 3-bit alphabet (`Fin 8`) with constant soundness**:
   reducing the 3-query Boolean PCP (`NEXP_subset_PCPAlphaPoly_three_bool`) to a 2-query bipartite
   game over alphabet `Fin 8` yields `PCPAlphaPoly 1 s 2 (encFin 8) encBits = NEXP encBits` for
   every `1 - 1 / 5120000 ≤ s < 1` (`mipnexp_fin8`).
2. **Arbitrary constant soundness `0 < s < 1` with constant alphabet `Fin K`**:
   applying `t`-fold parallel repetition (`Cslib.PCP.TwoProverGame.value_pow_le_of_value_le`)
   yields, for every `0 < s < 1`, an explicit constant alphabet size `K ≥ 2` such that
   `PCPAlphaPoly 1 s 2 (encFin K) encBits = NEXP encBits` (`mipnexp_const_alphabet`).

Together with the small-soundness disproof (`mipnexp_ne_of_lt_inv_64` in `PCPBounds.lean`), this
completes the sharp characterization of Theorem `mipnexp`.

## Main results

* `Papers.arxiv_2403_02543.mipnexp_fin8`:
  `∃ s₀ < 1, ∀ s ∈ [s₀, 1), PCPAlphaPoly 1 s 2 (encFin 8) encBits = NEXP encBits`.
* `Papers.arxiv_2403_02543.mipnexp_const_alphabet`:
  `∀ s ∈ (0, 1), ∃ K ≥ 2, PCPAlphaPoly 1 s 2 (encFin K) encBits = NEXP encBits`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Complexity Cslib.PCP Cslib.Probability
open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### Part 1: Bit-Level Packing of `Fin 8` and `Fin (8 ^ t)` Answers -/

/-- Pack 3 Booleans into `Fin 8` with bit `0, 1, 2` equal to `b0, b1, b2`. -/
private def pack3 (b0 b1 b2 : Bool) : Fin 8 :=
  ⟨b0.toNat + 2 * b1.toNat + 4 * b2.toNat, by cases b0 <;> cases b1 <;> cases b2 <;> decide⟩

private theorem testBit_pack3_zero (b0 b1 b2 : Bool) : (pack3 b0 b1 b2).val.testBit 0 = b0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private theorem testBit_pack3_one (b0 b1 b2 : Bool) : (pack3 b0 b1 b2).val.testBit 1 = b1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private theorem testBit_pack3_two (b0 b1 b2 : Bool) : (pack3 b0 b1 b2).val.testBit 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

/-- Pack a bit vector `f : Fin L → Bool` into `∑ i, (f i).toNat * 2 ^ i.val < 2 ^ L`. -/
private def packBitsVal {L : ℕ} (f : Fin L → Bool) : ℕ :=
  ∑ i : Fin L, (f i).toNat * 2 ^ i.val

private theorem packBitsVal_lt {L : ℕ} (f : Fin L → Bool) : packBitsVal f < 2 ^ L := by
  induction L with
  | zero => simp [packBitsVal]
  | succ L ih =>
    rw [packBitsVal, Fin.sum_univ_succ]
    have hrest : (∑ i : Fin L, (f i.succ).toNat * 2 ^ i.succ.val) =
        2 * packBitsVal (f ∘ Fin.succ) := by
      rw [packBitsVal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, Fin.val_succ, pow_succ']
      ring
    rw [hrest, pow_succ']
    have h0 : (f 0).toNat ≤ 1 := by cases f 0 <;> decide
    have h1 := ih (f ∘ Fin.succ)
    simp only [Fin.val_zero, pow_zero, mul_one]
    omega

private theorem testBit_packBitsVal {L : ℕ} (f : Fin L → Bool) (j : ℕ) :
    (packBitsVal f).testBit j = if h : j < L then f ⟨j, h⟩ else false := by
  induction L generalizing j with
  | zero => simp [packBitsVal]
  | succ L ih =>
    have hsplit : packBitsVal f = (f 0).toNat + 2 * packBitsVal (f ∘ Fin.succ) := by
      rw [packBitsVal, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one]
      congr 1
      rw [packBitsVal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, Fin.val_succ, pow_succ']
      ring
    rw [hsplit]
    cases j with
    | zero =>
      simp only [Nat.testBit_zero, Nat.add_mul_mod_self_left, Nat.zero_lt_succ, ↓reduceDIte]
      cases hf0 : f 0 <;> simp [hf0]
    | succ j =>
      have hdiv : ((f 0).toNat + 2 * packBitsVal (f ∘ Fin.succ)) / 2 =
          packBitsVal (f ∘ Fin.succ) := by
        rw [Nat.add_mul_div_left _ _ (by norm_num)]
        have : (f 0).toNat / 2 = 0 := by cases f 0 <;> decide
        omega
      rw [Nat.testBit_succ, hdiv, ih]
      by_cases hj : j < L
      · have hj' : j + 1 < L + 1 := by omega
        simp only [hj, hj', ↓reduceDIte, Function.comp_apply]
        rfl
      · have hj' : ¬ (j + 1 < L + 1) := by omega
        simp only [hj, hj', ↓reduceDIte]

/-- Pack `t` elements of `Fin 8` into `Fin (8 ^ t)` at bit positions `3 * i + k`. -/
private def packFin8Tuple {t : ℕ} (a : Fin t → Fin 8) : Fin (8 ^ t) :=
  ⟨packBitsVal fun p : Fin (3 * t) => (a ⟨p.val / 3, by omega⟩).val.testBit (p.val % 3), by
    calc packBitsVal _ < 2 ^ (3 * t) := packBitsVal_lt _
      _ = 8 ^ t := by rw [pow_mul]; norm_num⟩

private theorem testBit_packFin8Tuple {t : ℕ} (a : Fin t → Fin 8) (i : Fin t) {k : ℕ} (hk : k < 3) :
    (packFin8Tuple a).val.testBit (3 * i.val + k) = (a i).val.testBit k := by
  dsimp only [packFin8Tuple]
  rw [testBit_packBitsVal]
  have hlt : 3 * i.val + k < 3 * t := by omega
  simp only [hlt, ↓reduceDIte]
  have hdiv : (3 * i.val + k) / 3 = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hk, zero_add]
  have hmod : (3 * i.val + k) % 3 = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  simp only [hdiv, hmod, Fin.eta]

/-- Pack `t` Booleans into `Fin (8 ^ t)` at bit positions `0, ..., t - 1`. -/
private def packBoolTuple {t : ℕ} (b : Fin t → Bool) : Fin (8 ^ t) :=
  ⟨packBitsVal b, (packBitsVal_lt b).trans_le (Nat.pow_le_pow_left (by norm_num) t)⟩

private theorem testBit_packBoolTuple {t : ℕ} (b : Fin t → Bool) (i : Fin t) :
    (packBoolTuple b).val.testBit i.val = b i := by
  dsimp only [packBoolTuple]
  rw [testBit_packBitsVal]
  simp only [i.isLt, ↓reduceDIte, Fin.eta]

/-! ### Part 2: 3-Query Boolean PCP to Bipartite 2-Prover Game over `(Fin 8, Bool)` -/

/-- Map 2 selector coin bits to a query index in `{0, 1, 2}` (`(false, false) ↦ 0`,
`(false, true) ↦ 1`, `(true, false) ↦ 2`, `(true, true) ↦ 0`). -/
private def selIdx (s0 s1 : Bool) : ℕ :=
  if s0 == false && s1 == false then 0
  else if s0 == false && s1 == true then 1
  else if s0 == true && s1 == false then 2
  else 0

private theorem selIdx_lt_three (s0 s1 : Bool) : selIdx s0 s1 < 3 := by
  cases s0 <;> cases s1 <;> decide

/-- Single-round bipartite acceptance predicate checking `V₃.verdict` on Prover A's 3-bit answer
and consistency with Prover B's single-bit answer whenever a query matches `q`. -/
private def roundAccept (V₃ : PCPAlphaVerifier (List Bool) Bool) (a r : List Bool) (q : ℕ)
    (b0 b1 b2 bBit : Bool) : Bool :=
  let qs := V₃.queries (a, r)
  V₃.verdict ((a, r), [b0, b1, b2].take qs.length) &&
    ((!(qs.getD 0 0 == q) || (b0 == bBit)) &&
     (!(qs.getD 1 0 == q) || (b1 == bBit)) &&
     (!(qs.getD 2 0 == q) || (b2 == bBit)))

/-- Upper bound on query addresses produced by `V₃` on instance `a` across all coins of length
`V₃.coins a`. -/
private def maxQueryAddr (V₃ : PCPAlphaVerifier (List Bool) Bool) (a : List Bool) : ℕ :=
  (Finset.univ : Finset ((Fin (V₃.coins a) → Bool) × Fin 3)).sup fun p =>
    (V₃.queries (a, List.ofFn p.1)).getD p.2.val 0

private theorem queryAddr_le_max (V₃ : PCPAlphaVerifier (List Bool) Bool) (a : List Bool)
    (x : Fin (V₃.coins a) → Bool) (k : Fin 3) :
    (V₃.queries (a, List.ofFn x)).getD k.val 0 ≤ maxQueryAddr V₃ a :=
  Finset.le_sup (f := fun p : (Fin (V₃.coins a) → Bool) × Fin 3 =>
    (V₃.queries (a, List.ofFn p.1)).getD p.2.val 0) (Finset.mem_univ (x, k))

/-- Single-round two-prover game induced by a 3-query Boolean PCP `V₃` on instance `a`:
Prover A receives coin string `x : Fin R → Bool` and answers in `Fin 8` (3 bits);
Prover B receives query index `y : Fin (maxQueryAddr V₃ a + 1)` and answers in `Bool`. -/
private noncomputable def bipartiteGame (V₃ : PCPAlphaVerifier (List Bool) Bool) (a : List Bool) :
    TwoProverGame (Fin (V₃.coins a) → Bool) (Fin (maxQueryAddr V₃ a + 1)) (Fin 8) Bool where
  questions :=
    (PMF.uniformOfFintype ((Fin (V₃.coins a) → Bool) × (Fin 2 → Bool))).map fun p =>
      (p.1, ⟨(V₃.queries (a, List.ofFn p.1)).getD (selIdx (p.2 0) (p.2 1)) 0,
        Nat.lt_succ_of_le (queryAddr_le_max V₃ a p.1 ⟨selIdx (p.2 0) (p.2 1),
          selIdx_lt_three _ _⟩)⟩)
  accepts x y aVal bBit :=
    roundAccept V₃ a (List.ofFn x) y.val
      (aVal.val.testBit 0) (aVal.val.testBit 1) (aVal.val.testBit 2) bBit = true

/-- Soundness reduction from `V₃` to `bipartiteGame V₃ a`: if `V₃` has soundness at most `1 - δ` on
`a`, then `(bipartiteGame V₃ a).value ≤ 1 - δ / 4`. -/
private theorem value_bipartiteGame_le (V₃ : PCPAlphaVerifier (List Bool) Bool) (a : List Bool)
    {δ : ℝ}
    (hlen : ∀ ρ : List Bool, ρ.length = V₃.coins a → (V₃.queries (a, ρ)).length ≤ 3)
    (hsound : ∀ pf : ℕ → Bool, V₃.acceptProb a pf ≤ 1 - δ) :
    (bipartiteGame V₃ a).value ≤ 1 - δ / 4 := by
  classical
  set R := V₃.coins a
  set M := maxQueryAddr V₃ a
  refine ciSup_le fun ha => ciSup_le fun hb => ?_
  let qOf (x : Fin R → Bool) (s : Fin 2 → Bool) : Fin (M + 1) :=
    ⟨(V₃.queries (a, List.ofFn x)).getD (selIdx (s 0) (s 1)) 0,
      Nat.lt_succ_of_le (queryAddr_le_max V₃ a x ⟨selIdx (s 0) (s 1), selIdx_lt_three _ _⟩)⟩
  let pf : ℕ → Bool := fun addr => if h : addr < M + 1 then hb ⟨addr, h⟩ else false
  have hwin_eq : (bipartiteGame V₃ a).winProb ha hb =
      (((Finset.univ : Finset ((Fin R → Bool) × (Fin 2 → Bool))).filter fun p =>
        roundAccept V₃ a (List.ofFn p.1) (qOf p.1 p.2).val
          ((ha p.1).val.testBit 0) ((ha p.1).val.testBit 1) ((ha p.1).val.testBit 2)
          (hb (qOf p.1 p.2)) = true).card : ℝ) / (2 ^ R * 4 : ℝ) := by
    rw [TwoProverGame.winProb, bipartiteGame, PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hcard : (Fintype.card ((Fin R → Bool) × (Fin 2 → Bool)) : ℝ) = 2 ^ R * 4 := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      norm_num
    rw [hcard]
    congr 2
    exact congrArg Finset.card (by ext p; simp [qOf])
  rw [hwin_eq]
  -- Count accepted pairs `(x, s)` by fiber over `x : Fin R → Bool`.
  have hfiber_sum :
      ((Finset.univ : Finset ((Fin R → Bool) × (Fin 2 → Bool))).filter fun p =>
        roundAccept V₃ a (List.ofFn p.1) (qOf p.1 p.2).val
          ((ha p.1).val.testBit 0) ((ha p.1).val.testBit 1) ((ha p.1).val.testBit 2)
          (hb (qOf p.1 p.2)) = true).card =
      ∑ x : Fin R → Bool,
        ((Finset.univ : Finset (Fin 2 → Bool)).filter fun s =>
          roundAccept V₃ a (List.ofFn x) (qOf x s).val
            ((ha x).val.testBit 0) ((ha x).val.testBit 1) ((ha x).val.testBit 2)
            (hb (qOf x s)) = true).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hfiber_le (x : Fin R → Bool) :
      ((Finset.univ : Finset (Fin 2 → Bool)).filter fun s =>
        roundAccept V₃ a (List.ofFn x) (qOf x s).val
          ((ha x).val.testBit 0) ((ha x).val.testBit 1) ((ha x).val.testBit 2)
          (hb (qOf x s)) = true).card ≤
      if V₃.accepts a pf (List.ofFn x) = true then 4 else 3 := by
    split_ifs with hacc
    · calc _ ≤ (Finset.univ : Finset (Fin 2 → Bool)).card := Finset.card_filter_le _ _
        _ = 4 := by simp
    · -- Show there exists `s₀ : Fin 2 → Bool` rejected on `x`.
      have hbad : ∃ s₀ : Fin 2 → Bool,
          roundAccept V₃ a (List.ofFn x) (qOf x s₀).val
            ((ha x).val.testBit 0) ((ha x).val.testBit 1) ((ha x).val.testBit 2)
            (hb (qOf x s₀)) ≠ true := by
        set qs := V₃.queries (a, List.ofFn x)
        set ans3 := [(ha x).val.testBit 0, (ha x).val.testBit 1, (ha x).val.testBit 2].take
          qs.length
        by_cases hv : V₃.verdict ((a, List.ofFn x), ans3) = true
        · have hne_ans : ans3 ≠ qs.map pf := by
            intro heq
            apply hacc
            rw [PCPAlphaVerifier.accepts_eq, PCPAlphaVerifier.answers_eq, ← heq]
            exact hv
          have hqlen : qs.length ≤ 3 := hlen (List.ofFn x) (by simp [R])
          have hlen_eq : ans3.length = (qs.map pf).length := by simp [ans3, hqlen]
          have hex_diff : ∃ i : ℕ, ∃ hi : i < qs.length,
              ans3[i]'(by rw [hlen_eq, List.length_map]; exact hi) ≠
              (qs.map pf)[i]'(by rw [List.length_map]; exact hi) := by
            by_contra hall
            push Not at hall
            exact hne_ans (List.ext_getElem hlen_eq fun i h1 h2 =>
              hall i (by simpa using h2))
          obtain ⟨i, hi, hdiff⟩ := hex_diff
          have hi3 : i < 3 := by omega
          let s₀ : Fin 2 → Bool :=
            if i = 0 then fun _ => false
            else if i = 1 then fun j => if j = 0 then false else true
            else fun j => if j = 0 then true else false
          have hsel : selIdx (s₀ 0) (s₀ 1) = i := by
            dsimp only [s₀, selIdx]
            interval_cases i <;> decide
          refine ⟨s₀, ?_⟩
          have hqi_eq : (qOf x s₀).val = qs.getD i 0 := by simp [qOf, qs, hsel]
          have hpf_qi : hb (qOf x s₀) = pf (qs.getD i 0) := by
            have hlt : qs.getD i 0 < M + 1 := by
              rw [← hqi_eq]; exact (qOf x s₀).isLt
            dsimp only [pf]; simp only [hlt, ↓reduceDIte]
            congr 1; exact Fin.ext hqi_eq
          have hmap_i : (qs.map pf)[i]'(by rw [List.length_map]; exact hi) = pf (qs.getD i 0) := by
            rw [List.getElem_map, List.getD_eq_getElem _ 0 hi]
          rw [hmap_i, ← hpf_qi] at hdiff
          intro htrue
          simp only [roundAccept, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
            beq_iff_eq, beq_eq_false_iff_ne] at htrue
          interval_cases i
          · simp only [ans3, List.getElem_take, List.getElem_cons_zero] at hdiff
            rcases htrue.2.1.1 with hne | heq
            · exact hne hqi_eq.symm
            · exact hdiff heq
          · simp only [ans3, List.getElem_take, List.getElem_cons_succ,
              List.getElem_cons_zero] at hdiff
            rcases htrue.2.1.2 with hne | heq
            · exact hne hqi_eq.symm
            · exact hdiff heq
          · simp only [ans3, List.getElem_take, List.getElem_cons_succ,
              List.getElem_cons_zero] at hdiff
            rcases htrue.2.2 with hne | heq
            · exact hne hqi_eq.symm
            · exact hdiff heq
        · refine ⟨fun _ => false, ?_⟩
          have hv' : V₃.verdict ((a, List.ofFn x), ans3) = false := Bool.eq_false_iff.mpr hv
          unfold roundAccept
          dsimp only
          change (V₃.verdict ((a, List.ofFn x), ans3) && _) ≠ true
          rw [hv']
          simp
      obtain ⟨s₀, hs₀⟩ := hbad
      have hsub : (Finset.univ.filter fun s : Fin 2 → Bool =>
            roundAccept V₃ a (List.ofFn x) (qOf x s).val
              ((ha x).val.testBit 0) ((ha x).val.testBit 1) ((ha x).val.testBit 2)
              (hb (qOf x s)) = true) ⊆ Finset.univ.erase s₀ := by
        intro s hs
        rw [Finset.mem_erase]
        refine ⟨fun heq => hs₀ (heq ▸ (Finset.mem_filter.mp hs).2), Finset.mem_univ s⟩
      calc _ ≤ (Finset.univ.erase s₀).card := Finset.card_le_card hsub
        _ = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  have hsum_le :
      ((Finset.univ : Finset ((Fin R → Bool) × (Fin 2 → Bool))).filter fun p =>
        roundAccept V₃ a (List.ofFn p.1) (qOf p.1 p.2).val
          ((ha p.1).val.testBit 0) ((ha p.1).val.testBit 1) ((ha p.1).val.testBit 2)
          (hb (qOf p.1 p.2)) = true).card ≤
      3 * 2 ^ R + V₃.acceptCount a pf := by
    rw [hfiber_sum, acceptCount_eq_card_fin]
    have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hfiber_le x
    have h2 : (∑ x : Fin R → Bool, if V₃.accepts a pf (List.ofFn x) = true then 4 else 3) =
        3 * 2 ^ R + (Finset.univ.filter fun x : Fin R → Bool =>
          V₃.accepts a pf (List.ofFn x) = true).card := by
      have hite (x : Fin R → Bool) :
          (if V₃.accepts a pf (List.ofFn x) = true then 4 else 3) =
          3 + if V₃.accepts a pf (List.ofFn x) = true then 1 else 0 := by split_ifs <;> rfl
      simp_rw [hite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul, Finset.sum_boole,
        Nat.cast_id]
      ring
    exact h1.trans_eq h2
  have hsound_pf := hsound pf
  rw [PCPAlphaVerifier.acceptProb_eq] at hsound_pf
  have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
  have hcast : (((Finset.univ : Finset ((Fin R → Bool) × (Fin 2 → Bool))).filter fun p =>
        roundAccept V₃ a (List.ofFn p.1) (qOf p.1 p.2).val
          ((ha p.1).val.testBit 0) ((ha p.1).val.testBit 1) ((ha p.1).val.testBit 2)
          (hb (qOf p.1 p.2)) = true).card : ℝ) ≤
      3 * (2 : ℝ) ^ R + (V₃.acceptCount a pf : ℝ) := by
    exact_mod_cast hsum_le
  have hdiv : (((Finset.univ : Finset ((Fin R → Bool) × (Fin 2 → Bool))).filter fun p =>
        roundAccept V₃ a (List.ofFn p.1) (qOf p.1 p.2).val
          ((ha p.1).val.testBit 0) ((ha p.1).val.testBit 1) ((ha p.1).val.testBit 2)
          (hb (qOf p.1 p.2)) = true).card : ℝ) / ((2 : ℝ) ^ R * 4) ≤
      3 / 4 + ((V₃.acceptCount a pf : ℝ) / (2 : ℝ) ^ R) / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : (3 / 4 + ((V₃.acceptCount a pf : ℝ) / (2 : ℝ) ^ R) / 4) * ((2 : ℝ) ^ R * 4) =
        3 * (2 : ℝ) ^ R + (V₃.acceptCount a pf : ℝ) := by
      field_simp [h2R_pos.ne']
    linarith
  linarith

/-! ### Part 3: `t`-Fold Parallel-Repetition 2-Query Verifier over `Fin (8 ^ t)` -/

/-- Extract round `i`'s outer coin slice (length `R`) from `t`-round coins of length
`t * (R + 2)`. -/
private def roundCoins (R i : ℕ) (coins : List Bool) : List Bool :=
  (coins.drop (i * (R + 2))).take R

/-- Extract round `i`'s query address from `V₃` and selector bits at positions `i * (R + 2) + R`
and `i * (R + 2) + R + 1`. -/
private def roundQuery (V₃ : PCPAlphaVerifier (List Bool) Bool) (R i : ℕ)
    (a coins : List Bool) : ℕ :=
  let base := i * (R + 2)
  let r := (coins.drop base).take R
  let s0 := coins.getD (base + R) false
  let s1 := coins.getD (base + R + 1) false
  (V₃.queries (a, r)).getD (selIdx s0 s1) 0

/-- 2-query parallel-repetition verifier built from a 3-query Boolean verifier `V₃`, a unary upper
bound `B_coins` on `V₃.coins`, and a fixed repetition count `t ≥ 1`. -/
private def repVerifier (V₃ : PCPAlphaVerifier (List Bool) Bool) (B_coins : List Bool → ℕ)
    (t : ℕ) : PCPAlphaVerifier (List Bool) (Fin (8 ^ t)) where
  coins a := t * (V₃.coins a + 2)
  queries p :=
    let R := min (B_coins p.1) (V₃.coins p.1)
    let rFlat := (List.range t).flatMap fun i => roundCoins R i p.2
    let qList := (List.range t).map fun i => roundQuery V₃ R i p.1 p.2
    [encBitAddr 0 0 rFlat [], encBitAddr 1 0 (encList encNat qList) []]
  verdict p :=
    let a := p.1.1
    let coins := p.1.2
    let R := min (B_coins a) (V₃.coins a)
    let aVal := (p.2.getD 0 ⟨0, by positivity⟩).val
    let bVal := (p.2.getD 1 ⟨0, by positivity⟩).val
    (List.range t).all fun i =>
      let r := roundCoins R i coins
      let q := roundQuery V₃ R i a coins
      roundAccept V₃ a r q
        (aVal.testBit (3 * i)) (aVal.testBit (3 * i + 1)) (aVal.testBit (3 * i + 2))
        (bVal.testBit i)

private theorem length_repVerifier_queries (V₃ : PCPAlphaVerifier (List Bool) Bool)
    (B_coins : List Bool → ℕ) (t : ℕ) (p : List Bool × List Bool) :
    ((repVerifier V₃ B_coins t).queries p).length = 2 := rfl

/-- Polynomial-time computability of `repVerifier V₃ B_coins t` for any fixed constant `t : ℕ`. -/
private theorem polyTime_repVerifier (V₃ : PCPAlphaVerifier (List Bool) Bool)
    (hV₃ : V₃.PolyTime encBits encBool)
    {B_coins : List Bool → ℕ} (hB : ComputableInPolyTime B_coins encBits encUnary) (t : ℕ) :
    (repVerifier V₃ B_coins t).PolyTime encBits (encFin (8 ^ t)) := by
  have hcoins : ComputableInPolyTime (fun a : List Bool => t * (V₃.coins a + 2)) encBits encNat :=
    binary_mul' (const t) (binary_add' hV₃.coins (const 2))
  have hR_a : ComputableInPolyTime (fun a : List Bool => min (B_coins a) (V₃.coins a))
      encBits encUnary := binary_min_unary' hB hV₃.coins
  have hsel_pt {γ : Type} {encγ : γ ↪ List Bool} {fs0 fs1 : γ → Bool}
      (h0 : ComputableInPolyTime fs0 encγ encBool) (h1 : ComputableInPolyTime fs1 encγ encBool) :
      ComputableInPolyTime (fun x => selIdx (fs0 x) (fs1 x)) encγ encUnary :=
    (of_finite (encOut := encUnary) (fun p : Bool × Bool => selIdx p.1 p.2)).comp (h0.prod h1)
  have hqueries : ComputableInPolyTime (repVerifier V₃ B_coins t).queries
      (encPair encBits encBits) (encList encNat) := by
    let encQ := encPair encBits encBits
    have ha : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) encQ encBits := fst _ _
    have hc : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) encQ encBits := snd _ _
    have hR := hR_a.comp ha
    have hrq (i : ℕ) : ComputableInPolyTime (fun p : List Bool × List Bool =>
        roundQuery V₃ (min (B_coins p.1) (V₃.coins p.1)) i p.1 p.2) encQ encNat := by
      unfold roundQuery
      have hbase := unary_mul' (const i) (unary_add' hR (const 2))
      have hr := bitsTakeWithInput (bitsDropWithInput hc hbase) hR
      have hs0 := bitsGetDWithInput hc (unary_add' hbase hR) false
      have hs1 := bitsGetDWithInput hc (unary_add' (unary_add' hbase hR) (const 1)) false
      exact listGetDWithInput (hV₃.queries.comp (ha.prod hr)) (hsel_pt hs0 hs1) 0
    have hrFlat : ComputableInPolyTime (fun p : List Bool × List Bool =>
        (List.range t).flatMap fun i => roundCoins (min (B_coins p.1) (V₃.coins p.1)) i p.2)
        encQ encBits := by
      refine flatMapToBitsWithInput (enc := encUnary)
        (const (encOut := encList encUnary) (List.range t)) ?_
      have hp := fst encQ encUnary
      have hi := snd encQ encUnary
      have hRp := hR.comp hp
      exact bitsTakeWithInput
        (bitsDropWithInput (hc.comp hp) (unary_mul' hi (unary_add' hRp (const 2)))) hRp
    have hqList : ComputableInPolyTime (fun p : List Bool × List Bool =>
        (List.range t).map fun i => roundQuery V₃ (min (B_coins p.1) (V₃.coins p.1)) i p.1 p.2)
        encQ (encList encNat) :=
      mapConst (List.range t) fun i _ => hrq i
    have hq0 := computableInPolyTime_encBitAddr 0 (const 0) hrFlat (const [])
    have hq1 := computableInPolyTime_encBitAddr 1 (const 0) (encoding_comp hqList) (const [])
    exact (ComputableInPolyTime.cons encNat).comp
      (hq0.prod ((ComputableInPolyTime.cons encNat).comp (hq1.prod (const []))))
  have hverdict : ComputableInPolyTime (repVerifier V₃ B_coins t).verdict
      (encPair (encPair encBits encBits) (encList (encFin (8 ^ t)))) encBool := by
    let encV := encPair (encPair encBits encBits) (encList (encFin (8 ^ t)))
    have ha : ComputableInPolyTime (fun p : (List Bool × List Bool) × List (Fin (8 ^ t)) => p.1.1)
        encV encBits := (fst encBits encBits).comp (fst _ _)
    have hc : ComputableInPolyTime (fun p : (List Bool × List Bool) × List (Fin (8 ^ t)) => p.1.2)
        encV encBits := (snd encBits encBits).comp (fst _ _)
    have hans : ComputableInPolyTime (fun p : (List Bool × List Bool) × List (Fin (8 ^ t)) => p.2)
        encV (encList (encFin (8 ^ t))) := snd _ _
    have hR := hR_a.comp ha
    have hfinVal : ComputableInPolyTime (fun x : Fin (8 ^ t) => x.val) (encFin (8 ^ t)) encNat :=
      of_eq fun _ => rfl
    have haVal : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List (Fin (8 ^ t)) =>
          (p.2.getD 0 ⟨0, by positivity⟩).val) encV encNat :=
      hfinVal.comp (listGetDWithInput hans (const 0) ⟨0, by positivity⟩)
    have hbVal : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List (Fin (8 ^ t)) =>
          (p.2.getD 1 ⟨0, by positivity⟩).val) encV encNat :=
      hfinVal.comp (listGetDWithInput hans (const 1) ⟨0, by positivity⟩)
    have hbits_getD (n k : ℕ) : n.bits.getD k false = n.testBit k := by
      induction n using Nat.binaryRec generalizing k with
      | zero => simp
      | bit b n ih =>
        cases k with
        | zero =>
          by_cases h0 : n = 0 ∧ b = false
          · rcases h0 with ⟨rfl, rfl⟩; simp
          · rw [Nat.bits_append_bit _ _ (fun hn => by cases b <;> simp_all)]
            simp
        | succ k =>
          by_cases h0 : n = 0 ∧ b = false
          · rcases h0 with ⟨rfl, rfl⟩; simp
          · rw [Nat.bits_append_bit _ _ (fun hn => by cases b <;> simp_all)]
            simpa [Nat.testBit_bit_succ] using ih k
    have htestBit {fv : (List Bool × List Bool) × List (Fin (8 ^ t)) → ℕ}
        (hv : ComputableInPolyTime fv encV encNat) (k : ℕ) :
        ComputableInPolyTime (fun p => (fv p).testBit k) encV encBool :=
      (bitsGetDWithInput (natBits.comp hv) (const k) false).of_enc_eq fun p => by
        change encBool ((fv p).testBit k) = encBool ((fv p).bits.getD k false)
        rw [hbits_getD]
    have hbeqB {fa fb : (List Bool × List Bool) × List (Fin (8 ^ t)) → Bool}
        (h1 : ComputableInPolyTime fa encV encBool) (h2 : ComputableInPolyTime fb encV encBool) :
        ComputableInPolyTime (fun p => fa p == fb p) encV encBool :=
      (of_finite (encOut := encBool) (fun q : Bool × Bool => q.1 == q.2)).comp (h1.prod h2)
    have hlist3B {f0 f1 f2 : (List Bool × List Bool) × List (Fin (8 ^ t)) → Bool}
        (h0 : ComputableInPolyTime f0 encV encBool)
        (h1 : ComputableInPolyTime f1 encV encBool)
        (h2 : ComputableInPolyTime f2 encV encBool) :
        ComputableInPolyTime (fun p => [f0 p, f1 p, f2 p]) encV (encList encBool) :=
      (ComputableInPolyTime.cons encBool).comp
        (h0.prod ((ComputableInPolyTime.cons encBool).comp
          (h1.prod ((ComputableInPolyTime.cons encBool).comp (h2.prod (const []))))))
    refine allConst (List.range t) fun i _ => ?_
    have hbase := unary_mul' (const i) (unary_add' hR (const 2))
    have hr : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List (Fin (8 ^ t)) =>
          roundCoins (min (B_coins p.1.1) (V₃.coins p.1.1)) i p.1.2) encV encBits :=
      bitsTakeWithInput (bitsDropWithInput hc hbase) hR
    have hs0 := bitsGetDWithInput hc (unary_add' hbase hR) false
    have hs1 := bitsGetDWithInput hc (unary_add' (unary_add' hbase hR) (const 1)) false
    have hqs := hV₃.queries.comp (ha.prod hr)
    have hq : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List (Fin (8 ^ t)) =>
          roundQuery V₃ (min (B_coins p.1.1) (V₃.coins p.1.1)) i p.1.1 p.1.2) encV encNat :=
      listGetDWithInput hqs (hsel_pt hs0 hs1) 0
    have hb0 := htestBit haVal (3 * i)
    have hb1 := htestBit haVal (3 * i + 1)
    have hb2 := htestBit haVal (3 * i + 2)
    have hbb := htestBit hbVal i
    have hqlen : ComputableInPolyTime (fun p : (List Bool × List Bool) × List (Fin (8 ^ t)) =>
        (V₃.queries (p.1.1, roundCoins (min (B_coins p.1.1) (V₃.coins p.1.1)) i p.1.2)).length)
        encV encUnary :=
      (by fun_prop : ComputableInPolyTime (fun l : List ℕ => l.length)
        (encList encNat) encUnary).comp
        hqs
    have hans3 := listTakeWithInput (hlist3B hb0 hb1 hb2) hqlen
    have hverd := hV₃.verdict.comp ((ha.prod hr).prod hans3)
    have hnot {fb : (List Bool × List Bool) × List (Fin (8 ^ t)) → Bool}
        (h : ComputableInPolyTime fb encV encBool) :
        ComputableInPolyTime (fun p => !fb p) encV encBool :=
      (of_finite (encOut := encBool) fun b : Bool => !b).comp h
    have hchk (k : ℕ) (hbk : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List (Fin (8 ^ t)) => (p.2.getD 0 ⟨0,
          by positivity⟩).val.testBit (3 * i + k))
        encV encBool) :=
      bool_or' (hnot (ComputableInPolyTime.beq (listGetDWithInput hqs (const k) 0) hq))
        (hbeqB hbk hbb)
    exact (bool_and' hverd (bool_and' (bool_and' (hchk 0 hb0) (hchk 1 hb1)) (hchk 2 hb2))).of_enc_eq
      fun _ => rfl
  exact ⟨hcoins, hqueries, hverdict⟩

/-- Coin-splitting equivalence decomposing `t * (R + 2)` bits into `t` independent pairs
`(r_i : Fin R → Bool, s_i : Fin 2 → Bool)`. -/
private def repCoinsEquiv (t R : ℕ) :
    (Fin (t * (R + 2)) → Bool) ≃ (Fin t → (Fin R → Bool) × (Fin 2 → Bool)) where
  toFun c i :=
    (fun j => c ⟨i.val * (R + 2) + j.val, by
      have := i.isLt; have := j.isLt; nlinarith⟩,
     fun j => c ⟨i.val * (R + 2) + R + j.val, by
      have := i.isLt; have := j.isLt; nlinarith⟩)
  invFun d k :=
    let i : Fin t := ⟨k.val / (R + 2), Nat.div_lt_of_lt_mul (mul_comm t (R + 2) ▸ k.isLt)⟩
    let rem := k.val % (R + 2)
    if h : rem < R then (d i).1 ⟨rem, h⟩
    else (d i).2 ⟨rem - R, by
      have hrem : rem < R + 2 := Nat.mod_lt _ (by omega)
      omega⟩
  left_inv c := by
    funext k; dsimp only
    have hrem : k.val % (R + 2) < R + 2 := Nat.mod_lt _ (by omega)
    have hdm := Nat.div_add_mod k.val (R + 2)
    split_ifs with h
    · congr 1; ext; dsimp only; nlinarith
    · congr 1; ext; dsimp only
      have hge : R ≤ k.val % (R + 2) := Nat.le_of_not_lt h
      have hm : k.val / (R + 2) * (R + 2) + k.val % (R + 2) = k.val := by linarith
      omega
  right_inv d := by
    funext i
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · dsimp only
      have hdiv : (i.val * (R + 2) + j.val) / (R + 2) = i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (by have := j.isLt; omega), zero_add]
      have hmod : (i.val * (R + 2) + j.val) % (R + 2) = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      simp only [hdiv, hmod, j.isLt, ↓reduceDIte, Fin.eta]
    · dsimp only
      have hdiv : (i.val * (R + 2) + R + j.val) / (R + 2) = i.val := by
        rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (by have := j.isLt; omega), zero_add]
      have hmod : (i.val * (R + 2) + R + j.val) % (R + 2) = R + j.val := by
        rw [Nat.add_assoc, Nat.add_comm (i.val * (R + 2)), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      have hnot : ¬ (R + j.val < R) := by omega
      simp only [hdiv, hmod, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

private theorem flatten_ofFn_fixedLen_injective {t R : ℕ}
    {f g : Fin t → Fin R → Bool}
    (h : ((List.ofFn fun i : Fin t => List.ofFn (f i)).flatten) =
      ((List.ofFn fun i : Fin t => List.ofFn (g i)).flatten)) : f = g := by
  induction t with
  | zero => funext i; exact i.elim0
  | succ t ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons] at h
    obtain ⟨h0, hrest⟩ := List.append_inj h (by simp)
    have hf0 : f 0 = g 0 := List.ofFn_injective h0
    have htail : (fun i : Fin t => f i.succ) = (fun i : Fin t => g i.succ) := ih hrest
    funext i
    exact Fin.cases hf0 (fun j => congrFun htail j) i

private theorem roundCoins_ofFn_rep {t R : ℕ} (c : Fin (t * (R + 2)) → Bool) (i : Fin t) :
    roundCoins R i.val (List.ofFn c) = List.ofFn (repCoinsEquiv t R c i).1 := by
  unfold roundCoins
  have hsub : i.val * (R + 2) + R ≤ t * (R + 2) := by
    have := i.isLt; nlinarith
  refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  rfl

private theorem roundQuery_ofFn_rep (V₃ : PCPAlphaVerifier (List Bool) Bool) (a : List Bool)
    {t : ℕ} (c : Fin (t * (V₃.coins a + 2)) → Bool) (i : Fin t) :
    roundQuery V₃ (V₃.coins a) i.val a (List.ofFn c) =
      (V₃.queries (a, List.ofFn (repCoinsEquiv t (V₃.coins a) c i).1)).getD
        (selIdx ((repCoinsEquiv t (V₃.coins a) c i).2 0)
          ((repCoinsEquiv t (V₃.coins a) c i).2 1)) 0 := by
  have hsub : i.val * (V₃.coins a + 2) + V₃.coins a + 1 < t * (V₃.coins a + 2) := by
    have := i.isLt; nlinarith
  have hs0 : (List.ofFn c).getD (i.val * (V₃.coins a + 2) + V₃.coins a) false =
      (repCoinsEquiv t (V₃.coins a) c i).2 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    rfl
  have hs1 : (List.ofFn c).getD (i.val * (V₃.coins a + 2) + V₃.coins a + 1) false =
      (repCoinsEquiv t (V₃.coins a) c i).2 1 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    rfl
  have hrc : ((List.ofFn c).drop (i.val * (V₃.coins a + 2))).take (V₃.coins a) =
      List.ofFn (repCoinsEquiv t (V₃.coins a) c i).1 := roundCoins_ofFn_rep c i
  unfold roundQuery
  dsimp only [roundCoins]
  rw [hrc, hs0, hs1]

private theorem list_flatMap_range_eq_flatten_ofFn {α : Type*} (t : ℕ) (f : ℕ → List α) :
    (List.range t).flatMap f = (List.ofFn fun i : Fin t => f i.val).flatten := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, List.ofFn_succ',
      List.concat_eq_append, List.flatten_append, List.flatten_singleton]
    rfl

/-- Perfect completeness of `repVerifier V₃ B_coins t`. -/
private theorem repVerifier_complete (V₃ : PCPAlphaVerifier (List Bool) Bool)
    (B_coins : List Bool → ℕ) (t : ℕ) (a : List Bool)
    (hB_ge : V₃.coins a ≤ B_coins a)
    (hlen : ∀ ρ : List Bool, ρ.length = V₃.coins a → (V₃.queries (a, ρ)).length ≤ 3)
    {pf₃ : ℕ → Bool} (hacc : 1 ≤ V₃.acceptProb a pf₃) :
    ∃ pf : ℕ → Fin (8 ^ t), 1 ≤ (repVerifier V₃ B_coins t).acceptProb a pf := by
  classical
  have hall₃ := (V₃.one_le_acceptProb_iff a pf₃).mp hacc
  set R := V₃.coins a
  have hmin : min (B_coins a) (V₃.coins a) = R := min_eq_right hB_ge
  let pf : ℕ → Fin (8 ^ t) := fun addr =>
    if h0 : ∃ xs : Fin t → Fin R → Bool,
        addr = encBitAddr 0 0 ((List.ofFn fun i => List.ofFn (xs i)).flatten) [] then
      packFin8Tuple fun i =>
        let qs := V₃.queries (a, List.ofFn (h0.choose i))
        pack3 (pf₃ (qs.getD 0 0)) (pf₃ (qs.getD 1 0)) (pf₃ (qs.getD 2 0))
    else if h1 : ∃ qs : Fin t → ℕ,
        addr = encBitAddr 1 0 (encList encNat (List.ofFn qs)) [] then
      packBoolTuple fun i => pf₃ (h1.choose i)
    else ⟨0, by positivity⟩
  have hpf0 (xs : Fin t → Fin R → Bool) :
      pf (encBitAddr 0 0 ((List.ofFn fun i => List.ofFn (xs i)).flatten) []) =
        packFin8Tuple fun i =>
          let qs := V₃.queries (a, List.ofFn (xs i))
          pack3 (pf₃ (qs.getD 0 0)) (pf₃ (qs.getD 1 0)) (pf₃ (qs.getD 2 0)) := by
    have hex : ∃ xs' : Fin t → Fin R → Bool,
        encBitAddr 0 0 ((List.ofFn fun i => List.ofFn (xs i)).flatten) [] =
          encBitAddr 0 0 ((List.ofFn fun i => List.ofFn (xs' i)).flatten) [] := ⟨xs, rfl⟩
    dsimp only [pf]; simp only [hex, ↓reduceDIte]
    have hxs : xs = hex.choose :=
      flatten_ofFn_fixedLen_injective (encBitAddr_injective hex.choose_spec).2.2.1
    rw [← hxs]
  have hpf1 (qs : Fin t → ℕ) :
      pf (encBitAddr 1 0 (encList encNat (List.ofFn qs)) []) =
        packBoolTuple fun i => pf₃ (qs i) := by
    have hn0 : ¬ ∃ xs' : Fin t → Fin R → Bool,
        encBitAddr 1 0 (encList encNat (List.ofFn qs)) [] =
          encBitAddr 0 0 ((List.ofFn fun i => List.ofFn (xs' i)).flatten) [] := by
      rintro ⟨xs', h⟩; exact absurd (encBitAddr_injective h).1 (by decide)
    have hex : ∃ qs' : Fin t → ℕ,
        encBitAddr 1 0 (encList encNat (List.ofFn qs)) [] =
          encBitAddr 1 0 (encList encNat (List.ofFn qs')) [] := ⟨qs, rfl⟩
    dsimp only [pf]; simp only [hn0, hex, ↓reduceDIte]
    have hqs : qs = hex.choose :=
      List.ofFn_injective ((encList encNat).injective (encBitAddr_injective hex.choose_spec).2.2.1)
    rw [← hqs]
  refine ⟨pf, ((repVerifier V₃ B_coins t).one_le_acceptProb_iff a pf).mpr fun coins hcoins => ?_⟩
  have hcoinsR : coins.length = t * (R + 2) := hcoins
  let c : Fin (t * (R + 2)) → Bool := fun k => coins[k.val]'(hcoinsR.symm ▸ k.isLt)
  have hcoins_eq : coins = List.ofFn c :=
    List.ext_getElem (by simp [hcoinsR]) fun j _ _ => by simp [c]
  rw [hcoins_eq]
  let d := repCoinsEquiv t R c
  have hflat : ((List.range t).flatMap fun i => roundCoins R i (List.ofFn c)) =
      (List.ofFn fun i : Fin t => List.ofFn (d i).1).flatten := by
    rw [list_flatMap_range_eq_flatten_ofFn]
    congr 1; exact List.ext_getElem (by simp) fun j hj _ => by
      simp only [List.getElem_ofFn]; exact roundCoins_ofFn_rep c ⟨j, by simpa using hj⟩
  have hqlist : ((List.range t).map fun i => roundQuery V₃ R i a (List.ofFn c)) =
      List.ofFn fun i : Fin t => roundQuery V₃ R i.val a (List.ofFn c) := by
    refine List.ext_getElem (by simp) fun i hi _ => by simp
  dsimp only [PCPAlphaVerifier.accepts_eq, PCPAlphaVerifier.answers_eq, repVerifier]
  simp only [hmin, hflat, hqlist, List.map_cons, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ, hpf0, hpf1, List.all_eq_true, List.mem_range]
  intro i hi
  let fi : Fin t := ⟨i, hi⟩
  have hrc := roundCoins_ofFn_rep c fi
  have ha0 : (packFin8Tuple fun j : Fin t =>
      pack3 (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 0 0))
        (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 1 0))
        (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 2 0))).val.testBit (3 * i) =
      pf₃ ((V₃.queries (a, List.ofFn (d fi).1)).getD 0 0) := by
    have h0 := testBit_packFin8Tuple (fun j : Fin t =>
      pack3 (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 0 0))
        (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 1 0))
        (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 2 0))) fi (k := 0) (by omega)
    rw [show 3 * i = 3 * fi.val + 0 from rfl, h0, testBit_pack3_zero]
  have ha1 : (packFin8Tuple fun j : Fin t =>
      pack3 (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 0 0))
        (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 1 0))
        (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 2 0))).val.testBit (3 * i + 1) =
      pf₃ ((V₃.queries (a, List.ofFn (d fi).1)).getD 1 0) := by
    have h1 := testBit_packFin8Tuple (fun j : Fin t =>
      pack3 (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 0 0))
        (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 1 0))
        (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 2 0))) fi (k := 1) (by omega)
    rw [show 3 * i + 1 = 3 * fi.val + 1 from rfl, h1, testBit_pack3_one]
  have ha2 : (packFin8Tuple fun j : Fin t =>
      pack3 (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 0 0))
        (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 1 0))
        (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 2 0))).val.testBit (3 * i + 2) =
      pf₃ ((V₃.queries (a, List.ofFn (d fi).1)).getD 2 0) := by
    have h2 := testBit_packFin8Tuple (fun j : Fin t =>
      pack3 (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 0 0))
        (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 1 0))
        (pf₃ ((V₃.queries (a, List.ofFn (d j).1)).getD 2 0))) fi (k := 2) (by omega)
    rw [show 3 * i + 2 = 3 * fi.val + 2 from rfl, h2, testBit_pack3_two]
  have hb : (packBoolTuple fun j : Fin t =>
      pf₃ (roundQuery V₃ R j.val a (List.ofFn c))).val.testBit i =
      pf₃ (roundQuery V₃ R i a (List.ofFn c)) :=
    testBit_packBoolTuple (fun j : Fin t => pf₃ (roundQuery V₃ R j.val a (List.ofFn c))) fi
  rw [hrc, ha0, ha1, ha2, hb]
  unfold roundAccept
  dsimp only
  set qs := V₃.queries (a, List.ofFn (d fi).1)
  have htake : [pf₃ (qs.getD 0 0), pf₃ (qs.getD 1 0), pf₃ (qs.getD 2 0)].take qs.length =
      qs.map pf₃ := by
    have hql : qs.length ≤ 3 := hlen _ (by simp [R])
    refine List.ext_getElem (by simp [hql]) fun k hk _ => ?_
    have hk' : k < qs.length := by simpa [hql] using hk
    have hk3 : k < 3 := by omega
    simp only [List.getElem_take, List.getElem_map]
    interval_cases k
    · simp only [List.getElem_cons_zero]; rw [List.getD_eq_getElem _ 0 hk']
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; rw [List.getD_eq_getElem _ 0 hk']
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]; rw [List.getD_eq_getElem _ 0 hk']
  rw [htake]
  have hverd : V₃.verdict ((a, List.ofFn (d fi).1), qs.map pf₃) = true := hall₃ _ (by simp [R])
  change (V₃.verdict ((a, List.ofFn (d fi).1), qs.map pf₃) &&
    ((!(qs.getD 0 0 == roundQuery V₃ R i a (List.ofFn c)) ||
        (pf₃ (qs.getD 0 0) == pf₃ (roundQuery V₃ R i a (List.ofFn c)))) &&
     (!(qs.getD 1 0 == roundQuery V₃ R i a (List.ofFn c)) ||
        (pf₃ (qs.getD 1 0) == pf₃ (roundQuery V₃ R i a (List.ofFn c)))) &&
     (!(qs.getD 2 0 == roundQuery V₃ R i a (List.ofFn c)) ||
        (pf₃ (qs.getD 2 0) == pf₃ (roundQuery V₃ R i a (List.ofFn c)))))) = true
  rw [hverd]
  simp only [Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, beq_eq_false_iff_ne]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_cases h : qs.getD 0 0 = roundQuery V₃ R i a (List.ofFn c)
    · exact Or.inr (by rw [h])
    · exact Or.inl h
  · by_cases h : qs.getD 1 0 = roundQuery V₃ R i a (List.ofFn c)
    · exact Or.inr (by rw [h])
    · exact Or.inl h
  · by_cases h : qs.getD 2 0 = roundQuery V₃ R i a (List.ofFn c)
    · exact Or.inr (by rw [h])
    · exact Or.inl h

/-- Exact soundness bridge: for any oracle `pf : ℕ → Fin (8 ^ t)`, the acceptance probability of
`repVerifier V₃ B_coins t` on `a` is bounded above by the value of the `t`-fold parallel repetition
`((bipartiteGame V₃ a).pow t).value`. -/
private theorem repVerifier_acceptProb_le_value_pow (V₃ : PCPAlphaVerifier (List Bool) Bool)
    (B_coins : List Bool → ℕ) (t : ℕ) (a : List Bool)
    (hB_ge : V₃.coins a ≤ B_coins a) (pf : ℕ → Fin (8 ^ t)) :
    (repVerifier V₃ B_coins t).acceptProb a pf ≤ ((bipartiteGame V₃ a).pow t).value := by
  classical
  set R := V₃.coins a
  set M := maxQueryAddr V₃ a
  set G := bipartiteGame V₃ a
  have hmin : min (B_coins a) (V₃.coins a) = R := min_eq_right hB_ge
  let ha : (Fin t → (Fin R → Bool)) → Fin t → Fin 8 := fun xs i =>
    let v := (pf (encBitAddr 0 0 ((List.ofFn fun j => List.ofFn (xs j)).flatten) [])).val
    pack3 (v.testBit (3 * i.val)) (v.testBit (3 * i.val + 1)) (v.testBit (3 * i.val + 2))
  let hb : (Fin t → Fin (M + 1)) → Fin t → Bool := fun ys i =>
    let v := (pf (encBitAddr 1 0 (encList encNat (List.ofFn fun j => (ys j).val)) [])).val
    v.testBit i.val
  refine le_trans ?_ ((G.pow t).winProb_le_value ha hb)
  -- Express `(G.pow t).questions` as a map of `uniformOfFintype (Fin t → (Fin R → Bool) × (Fin 2 →
  -- Bool))`.
  let qStep (p : (Fin R → Bool) × (Fin 2 → Bool)) : (Fin R → Bool) × Fin (M + 1) :=
    (p.1, ⟨(V₃.queries (a, List.ofFn p.1)).getD (selIdx (p.2 0) (p.2 1)) 0,
      Nat.lt_succ_of_le (queryAddr_le_max V₃ a p.1 ⟨selIdx (p.2 0) (p.2 1),
        selIdx_lt_three _ _⟩)⟩)
  have hpow_q : (G.pow t).questions =
      (PMF.uniformOfFintype (Fin t → (Fin R → Bool) × (Fin 2 → Bool))).map
        (fun d => (fun i => (d i).1, fun i => (qStep (d i)).2)) := by
    dsimp only [TwoProverGame.pow, G, bipartiteGame]
    rw [Cslib.Probability.PMF.pi_map (fun _ : Fin t =>
        PMF.uniformOfFintype ((Fin R → Bool) × (Fin 2 → Bool))) (fun _ => qStep),
      Cslib.Probability.PMF.pi_uniformOfFintype, PMF.map_comp]
    rfl
  rw [TwoProverGame.winProb, hpow_q, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  rw [PCPAlphaVerifier.acceptProb_eq, acceptCount_eq_card_fin]
  have hcard_eq : (Fintype.card (Fin t → (Fin R → Bool) × (Fin 2 → Bool)) : ℝ) =
      (2 : ℝ) ^ (t * (R + 2)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    rw [← pow_add, ← pow_mul, mul_comm]
  change (((Finset.univ : Finset (Fin (t * (R + 2)) → Bool)).filter _).card : ℝ) /
      (2 : ℝ) ^ (t * (R + 2)) ≤ _
  rw [hcard_eq]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  suffices hcard_le : ((Finset.univ : Finset (Fin (t * (R + 2)) → Bool)).filter fun c =>
        (repVerifier V₃ B_coins t).accepts a pf (List.ofFn c) = true).card =
      ((Finset.univ : Finset (Fin t → (Fin R → Bool) × (Fin 2 → Bool))).filter fun d =>
        (G.pow t).accepts (fun i => (d i).1) (fun i => (qStep (d i)).2)
          (ha fun i => (d i).1) (hb fun i => (qStep (d i)).2)).card by
    exact_mod_cast hcard_le.le
  refine Finset.card_bij (fun c _ => repCoinsEquiv t R c)
    (fun c hc => ?_)
    (fun c₁ _ c₂ _ h => (repCoinsEquiv t R).injective h)
    (fun d hd => ⟨(repCoinsEquiv t R).symm d, ?_, (repCoinsEquiv t R).apply_symm_apply d⟩)
  · have hacc := (Finset.mem_filter.mp hc).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    set d := repCoinsEquiv t R c
    have hflat : ((List.range t).flatMap fun i => roundCoins R i (List.ofFn c)) =
        (List.ofFn fun i : Fin t => List.ofFn (d i).1).flatten := by
      rw [list_flatMap_range_eq_flatten_ofFn]
      congr 1; exact List.ext_getElem (by simp) fun j hj _ => by
        simp only [List.getElem_ofFn]; exact roundCoins_ofFn_rep c ⟨j, by simpa using hj⟩
    have hqlist : ((List.range t).map fun i => roundQuery V₃ R i a (List.ofFn c)) =
        List.ofFn fun i : Fin t => (qStep (d i)).2.val := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      have hi' : i < t := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact roundQuery_ofFn_rep V₃ a c ⟨i, hi'⟩
    dsimp only [PCPAlphaVerifier.accepts_eq, PCPAlphaVerifier.answers_eq, repVerifier] at hacc
    simp only [hmin, hflat, hqlist, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, List.all_eq_true, List.mem_range] at hacc
    intro i
    have hi := hacc i.val i.isLt
    rw [roundCoins_ofFn_rep c i, roundQuery_ofFn_rep V₃ a c i] at hi
    dsimp only [TwoProverGame.pow, G, bipartiteGame, ha, hb, qStep]
    simpa only [testBit_pack3_zero, testBit_pack3_one, testBit_pack3_two] using hi
  · have hacc := (Finset.mem_filter.mp hd).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    set c := (repCoinsEquiv t R).symm d
    have hcd : repCoinsEquiv t R c = d := (repCoinsEquiv t R).apply_symm_apply d
    have hflat : ((List.range t).flatMap fun i => roundCoins R i (List.ofFn c)) =
        (List.ofFn fun i : Fin t => List.ofFn (d i).1).flatten := by
      rw [list_flatMap_range_eq_flatten_ofFn]
      congr 1; exact List.ext_getElem (by simp) fun j hj _ => by
        simp only [List.getElem_ofFn]; rw [roundCoins_ofFn_rep c ⟨j, by simpa using hj⟩, hcd]
    have hqlist : ((List.range t).map fun i => roundQuery V₃ R i a (List.ofFn c)) =
        List.ofFn fun i : Fin t => (qStep (d i)).2.val := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      have hi' : i < t := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [roundQuery_ofFn_rep V₃ a c ⟨i, hi'⟩, hcd]
    dsimp only [PCPAlphaVerifier.accepts_eq, PCPAlphaVerifier.answers_eq, repVerifier]
    simp only [hmin, hflat, hqlist, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ, List.all_eq_true, List.mem_range]
    intro i hi
    have hi' := hacc ⟨i, hi⟩
    rw [roundCoins_ofFn_rep c ⟨i, hi⟩, roundQuery_ofFn_rep V₃ a c ⟨i, hi⟩, hcd]
    dsimp only [TwoProverGame.pow, G, bipartiteGame, ha, hb, qStep] at hi'
    simpa only [testBit_pack3_zero, testBit_pack3_one, testBit_pack3_two] using hi'

/-! ### Part 4: Main Theorems `mipnexp_fin8` and `mipnexp_const_alphabet` -/

/-- For `t = 1`, `((G.pow 1).value) ≤ G.value` directly by dropping the `Fin 1` coordinate. -/
private theorem value_pow_one_le {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] (G : TwoProverGame X Y A B) : (G.pow 1).value ≤ G.value := by
  classical
  refine ciSup_le fun ha => ciSup_le fun hb => ?_
  let ha₁ : X → A := fun x => ha (fun _ => x) 0
  let hb₁ : Y → B := fun y => hb (fun _ => y) 0
  have hwin : (G.pow 1).winProb ha hb = G.winProb ha₁ hb₁ := by
    rw [TwoProverGame.winProb, TwoProverGame.winProb, TwoProverGame.pow,
      PMF.toOuterMeasure_map_apply]
    have hpi : (Cslib.Probability.PMF.pi fun _ : Fin 1 => G.questions) =
        G.questions.map (fun q _ => q) := by
      ext f
      rw [Cslib.Probability.PMF.pi_apply, Fin.prod_univ_one, PMF.map_apply]
      rw [tsum_eq_single (f 0)]
      · have hf : f = (fun _ : Fin 1 => f 0) := funext fun i => by rw [Fin.eq_zero i]
        simp only [show (f = fun _ : Fin 1 => f 0) = True from eq_true hf, ↓reduceIte]
      · intro q hq
        have hne : f ≠ (fun _ : Fin 1 => q) := fun heq => hq (congrFun heq 0).symm
        simp [hne]
    rw [hpi, PMF.toOuterMeasure_map_apply]
    congr 2
    ext ⟨x, y⟩
    simp [ha₁, hb₁, Fin.forall_fin_one]
  rw [hwin]
  exact G.winProb_le_value ha₁ hb₁

/-- **Theorem `mipnexp`, Repair (a) (fixed 3-bit alphabet `Fin 8`)**: there exists an explicit
constant soundness threshold `s₀ < 1` (`s₀ = 1 - 1 / 5120000`) such that for every `s ∈ [s₀, 1)`,
`PCP_{1, s}[poly(n), 2]_{Fin 8} = NEXP`. -/
theorem mipnexp_fin8 :
    ∃ s₀ : ℝ, s₀ < 1 ∧ ∀ s : ℝ, s₀ ≤ s → s < 1 →
      PCPAlphaPoly 1 s 2 (encFin 8) encBits = NEXP encBits := by
  refine ⟨1 - 1 / 5120000, by norm_num, fun s hs_ge hs_lt => ?_⟩
  refine Set.Subset.antisymm (PCPAlphaPoly_subset_NEXP 8 2 hs_lt) ?_
  refine Set.Subset.trans ?_ (PCPAlphaPoly_mono_thresholds le_rfl hs_ge)
  intro A hA
  obtain ⟨V₃, k₃, d₃, hV₃_pt, hV₃⟩ := NEXP_subset_PCPAlphaPoly_three_bool hA
  let B (a : List Bool) : ℕ := k₃ * (a.length + 1) ^ d₃
  have hB_pt : ComputableInPolyTime B encBits encUnary :=
    unary_mul' (const k₃) ((unary_pow d₃).comp (unary_add' length_bits (const 1)))
  have hB_ge (a : List Bool) : V₃.coins a ≤ B a := by
    simpa [B, encBits_apply] using hV₃.coins_le a
  refine ⟨repVerifier V₃ B 1, k₃ + 2, d₃, polyTime_repVerifier V₃ hV₃_pt hB_pt 1, ?_, ?_, ?_, ?_⟩
  · intro a
    have h1 : V₃.coins a ≤ k₃ * (a.length + 1) ^ d₃ := hB_ge a
    have hpow : 1 ≤ (a.length + 1) ^ d₃ := Nat.one_le_pow _ _ (Nat.succ_pos _)
    simp only [repVerifier, one_mul, encBits_apply]
    nlinarith
  · intro a ρ _
    exact (length_repVerifier_queries V₃ B 1 (a, ρ)).le
  · intro a ha
    obtain ⟨pf₃, hpf₃⟩ := hV₃.complete a ha
    exact repVerifier_complete V₃ B 1 a (hB_ge a) (hV₃.length_queries_le a) hpf₃
  · intro a haNot pf
    calc (repVerifier V₃ B 1).acceptProb a pf
        ≤ ((bipartiteGame V₃ a).pow 1).value :=
            repVerifier_acceptProb_le_value_pow V₃ B 1 a (hB_ge a) pf
      _ ≤ (bipartiteGame V₃ a).value := value_pow_one_le (bipartiteGame V₃ a)
      _ ≤ 1 - (1 / 1280000 : ℝ) / 4 :=
            value_bipartiteGame_le V₃ a (hV₃.length_queries_le a) (hV₃.sound a haNot)
      _ = 1 - 1 / 5120000 := by norm_num

/-- **Theorem `mipnexp`, Repair (b) (arbitrary constant soundness `0 < s < 1`)**: for every
constant `s ∈ (0, 1)`, there exists a constant alphabet size `K ≥ 2` such that
`PCP_{1, s}[poly(n), 2]_{Fin K} = NEXP`. -/
theorem mipnexp_const_alphabet :
    ∀ s : ℝ, 0 < s → s < 1 → ∃ K : ℕ, 2 ≤ K ∧
      PCPAlphaPoly 1 s 2 (encFin K) encBits = NEXP encBits := by
  intro s hs_pos hs_lt
  set ε : ℝ := 1 / 5120000
  set r : ℝ := 1 - ε ^ 3 / 6000
  have hr_pos : 0 < r := by norm_num [r, ε]
  have hr_lt1 : r < 1 := by norm_num [r, ε]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hs_pos hr_lt1
  let k' : ℕ := max k 1
  let t : ℕ := 4 * k'
  have ht_pos : 1 ≤ t := by omega
  have hr_pow : r ^ k' ≤ s := by
    have hle : r ^ k' ≤ r ^ k := pow_le_pow_of_le_one hr_pos.le hr_lt1.le (le_max_left k 1)
    exact hle.trans hk.le
  refine ⟨8 ^ t, by
    calc 2 ≤ 8 ^ 1 := by norm_num
      _ ≤ 8 ^ t := Nat.pow_le_pow_right (by norm_num) ht_pos, ?_⟩
  refine Set.Subset.antisymm (PCPAlphaPoly_subset_NEXP (8 ^ t) 2 hs_lt) ?_
  intro A hA
  obtain ⟨V₃, k₃, d₃, hV₃_pt, hV₃⟩ := NEXP_subset_PCPAlphaPoly_three_bool hA
  let B (a : List Bool) : ℕ := k₃ * (a.length + 1) ^ d₃
  have hB_pt : ComputableInPolyTime B encBits encUnary :=
    unary_mul' (const k₃) ((unary_pow d₃).comp (unary_add' length_bits (const 1)))
  have hB_ge (a : List Bool) : V₃.coins a ≤ B a := by
    simpa [B, encBits_apply] using hV₃.coins_le a
  refine ⟨repVerifier V₃ B t, t * (k₃ + 2), d₃, polyTime_repVerifier V₃ hV₃_pt hB_pt t,
    ?_, ?_, ?_, ?_⟩
  · intro a
    have h1 : V₃.coins a ≤ k₃ * (a.length + 1) ^ d₃ := hB_ge a
    have hpow : 1 ≤ (a.length + 1) ^ d₃ := Nat.one_le_pow _ _ (Nat.succ_pos _)
    simp only [repVerifier, encBits_apply]
    nlinarith
  · intro a ρ _
    exact (length_repVerifier_queries V₃ B t (a, ρ)).le
  · intro a ha
    obtain ⟨pf₃, hpf₃⟩ := hV₃.complete a ha
    exact repVerifier_complete V₃ B t a (hB_ge a) (hV₃.length_queries_le a) hpf₃
  · intro a haNot pf
    have hAB : 2 ≤ Fintype.card (Fin 8) * Fintype.card Bool := by simp
    have hval : (bipartiteGame V₃ a).value ≤ 1 - ε := by
      have h1 := value_bipartiteGame_le V₃ a (hV₃.length_queries_le a) (hV₃.sound a haNot)
      have hε : (1 / 1280000 : ℝ) / 4 = ε := by norm_num [ε]
      rwa [hε] at h1
    have hrep := (bipartiteGame V₃ a).value_pow_le_of_value_le hAB hval t
    have hlog : Real.logb 2 ((Fintype.card (Fin 8) : ℝ) * (Fintype.card Bool : ℝ)) = 4 := by
      have h16 : (Fintype.card (Fin 8) : ℝ) * (Fintype.card Bool : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by
        simp only [Fintype.card_fin, Fintype.card_bool, Nat.cast_ofNat]; norm_num
      rw [h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat]
    have hexp : ((t : ℝ) / Real.logb 2 ((Fintype.card (Fin 8) : ℝ) * (Fintype.card Bool : ℝ))) =
        (k' : ℝ) := by
      rw [hlog]
      simp only [t, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hexp, Real.rpow_natCast] at hrep
    exact (repVerifier_acceptProb_le_value_pow V₃ B t a (hB_ge a) pf).trans (hrep.trans hr_pow)

end Papers.arxiv_2403_02543
