module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10338.FormulaEvalCore
public import Papers.arxiv_2408_10338.LogSpaceList

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import Mathlib.Tactic.Linarith

/-!
# LogSpace Primitives and Capped DFS Semantics for Formula Evaluation

This module provides the deterministic logarithmic-space primitives and capped evaluation helpers
underlying `Papers.arxiv_2408_10338.FormulaEvalLogSpace` (Theorem 1, `[BCGR92, HAB]`):

1. **Streaming Horner modular reduction & bounded-bit extraction**:
   `natModSmall_inSpace` computes `g a % m` in space `O(|m| + log |a|)` for any logspace-streamed
   `g : α → ℕ`, and `natMinBound_inSpace` computes `min (g a) (B a)` in space `O(S a)`.
2. **LogSpace preorder formula accessors & validation**:
   `nodeOpCap_inSpace`, `nodeSubSizeCap_inSpace`, `nodeRightCap_inSpace`, `nodeValMod_inSpace`, and
   `isValidPreorderFormulaBool_inSpace`.
3. **Capped Ben-Or–Cleve DFS transition & validity equivalence**:
   `splitStepCap`, `splitNodeCap`, `taskNumChildrenCap`, `taskChildCap`, `followPathCap`,
   `leafTaskMatModCap`, and `dfsStepSafe`, together with unconditional size bounds
   (`taskChildCap_bounds`) and exact agreement with `FormulaEvalCore.dfsStep` on valid formulas
   (`dfsStepSafe_eq_of_validPath`).
-/

public section

namespace Papers.arxiv_2408_10338

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- Conjunction of two `ComputableInSpace` Boolean predicates in the same space budget. -/
theorem budget_boolAnd {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → Bool} (ha : ComputableInSpace a encIn encBool Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2) (budget_prod ha hb)

/-- Disjunction of two `ComputableInSpace` Boolean predicates in the same space budget. -/
theorem budget_boolOr {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → Bool} (ha : ComputableInSpace a encIn encBool Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x || b x) encIn encBool Bs :=
  budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 || p.2) (budget_prod ha hb)

/-! ### Part 1: Streaming Horner Modular Reduction and Bounded-Bit Extraction -/

/-- Reconstruct a natural number from its little-endian binary digit list. -/
@[expose]
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * ofBits bs + if b then 1 else 0

/-- Base case of `ofBits` on the empty list. -/
theorem ofBits_nil : ofBits [] = 0 := by
  rfl

/-- Recursive step of `ofBits` on `b :: bs`. -/
theorem ofBits_cons (b : Bool) (bs : List Bool) :
    ofBits (b :: bs) = 2 * ofBits bs + if b then 1 else 0 := by
  rfl

theorem ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b m ih =>
    by_cases hbm : m = 0 ∧ b = false
    · rcases hbm with ⟨rfl, rfl⟩; rfl
    · have hne : m ≠ 0 ∨ b = true := by cases b <;> simp_all
      rw [Nat.bits_append_bit m b (fun hm => hne.resolve_left (not_not.mpr hm)), ofBits, ih,
        Nat.bit_val]
      cases b <;> simp [Nat.add_comm]

private theorem ofBits_drop_lt {bs : List Bool} {i : ℕ} (hi : i < bs.length) :
    ofBits (bs.drop i) = 2 * ofBits (bs.drop (i + 1)) + if bs[i] then 1 else 0 := by
  rw [List.drop_eq_getElem_cons hi, ofBits]

private theorem ofBits_drop_le (bs : List Bool) (i : ℕ) :
    ofBits (bs.drop i) ≤ ofBits bs := by
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases hi : i < bs.length
    · have h := ofBits_drop_lt hi
      omega
    · rw [List.drop_eq_nil_of_le (by omega), ofBits]
      exact Nat.zero_le _

/-- Computing `if m = 0 then 0 else g a % m` by scanning the binary digits of a logspace-streamed
natural number `g a` from MSB to LSB via Horner's rule uses space `O(|m| + log |a|)`. -/
theorem natModSmall_inSpace {α : Type} {encA : α ↪ List Bool} {g : α → ℕ}
    (hg : ComputableInLogSpace g encA encNat) :
    ComputableInSpace (fun p : ℕ × α => if p.1 = 0 then 0 else g p.2 % p.1)
      (encPair encNat encA) encNat
      fun p => (encNat p.1).length + Nat.log2 (encA p.2).length := by
  have hbits : ComputableInLogSpace (fun p : ℕ × α => (g p.2).bits)
      (encPair encNat encA) encBits :=
    hg.encoding_comp.comp' (ComputableInLogSpace.snd encNat encA)
  have hget := bitsGetElem_inSpace hbits
  obtain ⟨C, hC⟩ := log2_enc_length_le_of_logSpace hg
  have hlenG : ComputableInSpace (fun a : α => (g a).bits.length) encA encNat
      fun a => Nat.log2 (encA a).length :=
    (computableInLogSpace_bitsLength.comp' hg.encoding_comp).inSpace_of_length_log ⟨C, hC⟩
  obtain ⟨cl, hcl⟩ := hlenG.length_le
  let step : (ℕ × ℕ) × (ℕ × α) → Option (ℕ × ℕ) := fun q =>
    if 0 < q.1.1 then
      let b := ((g q.2.2).bits[q.1.1 - 1]?).getD false
      some (q.1.1 - 1, (2 * q.1.2 + if b then 1 else 0) % q.2.1)
    else none
  have hstep : ComputableInSpace step (encPair (encPair encNat encNat) (encPair encNat encA))
      (encOption (encPair encNat encNat))
      fun q => (encPair encNat encNat q.1).length +
        ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) := by
    have hlogQ : (fun q : (ℕ × ℕ) × (ℕ × α) =>
        Nat.log2 (encPair (encPair encNat encNat) (encPair encNat encA) q).length) ≼
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) :=
      ⟨4, fun q => by
        have h1 := log2_encPair_le (encPair encNat encNat) (encPair encNat encA) q
        have h2 := log2_encPair_le encNat encA q.2
        dsimp only; omega⟩
    have hreg : ComputableInSpace (fun q : (ℕ × ℕ) × (ℕ × α) => q.1)
        (encPair (encPair encNat encNat) (encPair encNat encA)) (encPair encNat encNat)
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) :=
      computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
        ⟨1, fun _ => by dsimp only; omega⟩
    have hrem := fst' hreg
    have hacc := snd' hreg
    have hm : ComputableInSpace (fun q : (ℕ × ℕ) × (ℕ × α) => q.2.1)
        (encPair (encPair encNat encNat) (encPair encNat encA)) encNat
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) :=
      computableInLogSpace_to_inSpace
        ((ComputableInLogSpace.fst encNat encA).comp' (ComputableInLogSpace.snd _ _)) hlogQ
        ⟨1, fun _ => by dsimp only; omega⟩
    have hpred := budget_natPred hrem
    have hbitOpt : ComputableInSpace
        (fun q : (ℕ × ℕ) × (ℕ × α) => (g q.2.2).bits[q.1.1 - 1]?)
        (encPair (encPair encNat encNat) (encPair encNat encA)) (encOption encBool)
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length) :=
      (ComputableInSpace.bindWith
        (Sg := fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length)) hpred
        ((hget.comp_logSpace_context
          (f := fun r : ℕ × ((ℕ × ℕ) × (ℕ × α)) => (r.1, r.2.2))
          (S := fun q => 4 * ((encPair encNat encNat q.1).length +
            ((encNat q.2.1).length + Nat.log2 (encA q.2.2).length)) + 4)
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            ((ComputableInLogSpace.snd _ _).comp' (ComputableInLogSpace.snd _ _)))
          ⟨1, fun r => by
            have h2 := log2_encPair_le encNat encA r.2.2
            dsimp only; omega⟩
          (fun q => by
            have h1 := log2_encPair_le (encPair encNat encNat) (encPair encNat encA) q
            have h2 := log2_encPair_le encNat encA q.2
            omega)).weaken ⟨5, fun _ => by dsimp only; omega⟩)).weaken
        ⟨12, fun q => by
          have h1 := log2_encPair_le (encPair encNat encNat) (encPair encNat encA) q
          have h2 := log2_encPair_le encNat encA q.2
          dsimp only; omega⟩
    have hbit := budget_optionGetD false hbitOpt
    have hnextAcc := budget_natMod
      (budget_natAdd (budget_natMul (budget_const 2) hacc)
        (budget_ite hbit (budget_const 1) (budget_const 0))) hm
    refine (budget_ite (budget_natLt (budget_const 0) hrem)
      (budget_optionSome (budget_prod hpred hnextAcc))
      (budget_const none)).of_enc_eq fun q => by
      by_cases h : 0 < q.1.1 <;> simp [step, h]
  have hinit : ComputableInSpace
      (fun p : ℕ × α => if p.1 = 0 then (0, 0) else ((g p.2).bits.length, 0))
      (encPair encNat encA) (encPair encNat encNat)
      fun p => (encNat p.1).length + Nat.log2 (encA p.2).length := by
    have hlogP : (fun p : ℕ × α => Nat.log2 (encPair encNat encA p).length) ≼
        fun p => (encNat p.1).length + Nat.log2 (encA p.2).length :=
      ⟨4, fun p => by have := log2_encPair_le encNat encA p; dsimp only; omega⟩
    have hm : ComputableInSpace (fun p : ℕ × α => p.1) (encPair encNat encA) encNat
        fun p => (encNat p.1).length + Nat.log2 (encA p.2).length :=
      computableInLogSpace_to_inSpace (ComputableInLogSpace.fst encNat encA) hlogP
        ⟨1, fun _ => by dsimp only; omega⟩
    have hlen : ComputableInSpace (fun p : ℕ × α => (g p.2).bits.length)
        (encPair encNat encA) encNat
        fun p => (encNat p.1).length + Nat.log2 (encA p.2).length :=
      computableInLogSpace_to_inSpace
        (hlenG.computableInLogSpace.comp' (ComputableInLogSpace.snd encNat encA)) hlogP
        ⟨cl, fun p => by have := hcl p.2; dsimp only; nlinarith⟩
    exact (budget_ite (budget_natEq hm (budget_const 0))
      (budget_const (encB := encPair encNat encNat) (0, 0))
      (budget_prod hlen (budget_const 0))).of_enc_eq fun p => by
      by_cases h : p.1 = 0 <;> simp [h]
  let nsteps (p : ℕ × α) : ℕ := if p.1 = 0 then 0 else (g p.2).bits.length
  let traj (p : ℕ × α) (j : ℕ) : ℕ × ℕ :=
    if p.1 = 0 then (0, 0)
    else ((g p.2).bits.length - j, ofBits ((g p.2).bits.drop ((g p.2).bits.length - j)) % p.1)
  have hloop := ComputableInSpace.loopWith
    (S := fun p => (encNat p.1).length + Nat.log2 (encA p.2).length)
    traj nsteps hinit hstep
    (fun p => by
      dsimp only [traj]
      by_cases h : p.1 = 0
      · simp [h]
      · simp [h, ofBits])
    (fun p j hj => by
      dsimp only [nsteps, traj, step] at hj ⊢
      by_cases h : p.1 = 0
      · simp [h] at hj
      · simp only [h, ↓reduceIte] at hj ⊢
        have hpos : 0 < (g p.2).bits.length - j := by omega
        have hlt : (g p.2).bits.length - j - 1 < (g p.2).bits.length := by omega
        have hsub : (g p.2).bits.length - (j + 1) = (g p.2).bits.length - j - 1 := by omega
        simp only [hpos, ↓reduceIte, List.getElem?_eq_getElem hlt, Option.getD_some,
          Option.some.injEq, Prod.mk.injEq, hsub, true_and]
        have hdrop := ofBits_drop_lt hlt
        rw [show (g p.2).bits.length - j - 1 + 1 = (g p.2).bits.length - j by omega] at hdrop
        rw [hdrop, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod])
    (fun p => by
      dsimp only [nsteps, traj, step]
      by_cases h : p.1 = 0 <;> simp [h])
    (B := fun p => (2 * C + 8) * ((encNat p.1).length + Nat.log2 (encA p.2).length + 1))
    (fun p j hj => by
      dsimp only [nsteps, traj] at hj ⊢
      by_cases h : p.1 = 0
      · simp only [h, ↓reduceIte, length_encPair]
        have h0 : (encNat 0).length = 0 := rfl
        rw [h0]
        nlinarith
      · simp only [h, ↓reduceIte, length_encPair]
        have h1 : (encNat ((g p.2).bits.length - j)).length ≤
            (encNat (g p.2).bits.length).length := length_encNat_mono (Nat.sub_le _ _)
        have h2 : (encNat (g p.2).bits.length).length ≤
            C * (Nat.log2 (encA p.2).length + 1) := by
          simpa [encNat_apply] using hC p.2
        have h3 : (encNat (ofBits ((g p.2).bits.drop ((g p.2).bits.length - j)) % p.1)).length ≤
            (encNat p.1).length :=
          length_encNat_mono (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).le
        nlinarith)
  refine ((snd' hloop).of_enc_eq fun p => ?_).weaken ⟨2 * C + 16, fun p => by
    have hlog := log2_encPair_le encNat encA p
    dsimp only; nlinarith⟩
  dsimp only [traj, nsteps]
  by_cases h : p.1 = 0
  · simp [h]
  · simp [h, ofBits_bits]

/-- If `a.bits.length < b.bits.length`, then `a < b`. -/
theorem lt_of_bits_length_lt {a b : ℕ} (h : a.bits.length < b.bits.length) : a < b := by
  by_contra hge
  have hle : b ≤ a := Nat.le_of_not_lt hge
  have hlen : (encNat b).length ≤ (encNat a).length := length_encNat_mono hle
  simp only [encNat_apply] at hlen
  omega

/-- Computing `n.bits.length` uses space linear in `|encNat n|`. -/
theorem natBitsLen_inSpace :
    ComputableInSpace (fun n : ℕ => n.bits.length) encNat encNat fun n => (encNat n).length :=
  computableInLogSpace_to_inSpace
    (computableInLogSpace_bitsLength.comp'
      (ComputableInLogSpace.id (encIn := encNat)).encoding_comp)
    ⟨1, fun n => by
      have h1 := Nat.log2_le_self (encNat n).length
      dsimp only; omega⟩
    ⟨1, fun n => by
      have hle : (encNat n.bits.length).length ≤ n.bits.length := length_encNat_le_self _
      simp only [encNat_apply] at hle ⊢; omega⟩

/-- Computing `min (g a) (B a)` for a logspace-streamed `g : α → ℕ` and a space-`S` upper bound
`B : α → ℕ` (with `log₂ |a| ≼ S`) uses space `O(S a)`. -/
theorem natMinBound_inSpace {α : Type} {encA : α ↪ List Bool} {g B : α → ℕ} {S : α → ℕ}
    (hg : ComputableInLogSpace g encA encNat)
    (hB : ComputableInSpace B encA encNat S)
    (hlogS : (fun a => Nat.log2 (encA a).length) ≼ S) :
    ComputableInSpace (fun a => min (g a) (B a)) encA encNat S := by
  have hget := bitsGetElem_inSpace hg.encoding_comp
  obtain ⟨C, hC⟩ := log2_enc_length_le_of_logSpace hg
  obtain ⟨cB, hcB⟩ := hB.length_le
  obtain ⟨cL, hcL⟩ := hlogS
  have hlenG : ComputableInSpace (fun a : α => (g a).bits.length) encA encNat S :=
    ((computableInLogSpace_bitsLength.comp' hg.encoding_comp).inSpace_of_length_log
      ⟨C, hC⟩).weaken ⟨cL + 1, fun a => by have := hcL a; dsimp only; nlinarith⟩
  have hlenB : ComputableInSpace (fun a : α => (B a).bits.length) encA encNat S :=
    budget_comp_linear (g := fun n : ℕ => n.bits.length) natBitsLen_inSpace hB
  have hshort : ComputableInSpace (fun a => decide ((g a).bits.length ≤ (B a).bits.length))
      encA encBool S := by
    have hgt := budget_natLt hlenB hlenG
    refine (budget_finite (encC := encBool) Bool.not hgt).of_enc_eq fun a => ?_
    congr 1
    by_cases h : (B a).bits.length < (g a).bits.length
    · have hle : ¬(g a).bits.length ≤ (B a).bits.length := by omega
      simp [h, hle]
    · have hle : (g a).bits.length ≤ (B a).bits.length := by omega
      simp [h, hle]
  let step : (ℕ × ℕ) × α → Option (ℕ × ℕ) := fun q =>
    if 0 < q.1.1 then
      let b := ((g q.2).bits[q.1.1 - 1]?).getD false
      some (q.1.1 - 1, 2 * q.1.2 + if b then 1 else 0)
    else none
  have hstep : ComputableInSpace step (encPair (encPair encNat encNat) encA)
      (encOption (encPair encNat encNat))
      fun q => (encPair encNat encNat q.1).length + S q.2 := by
    have hlogQ : (fun q : (ℕ × ℕ) × α =>
        Nat.log2 (encPair (encPair encNat encNat) encA q).length) ≼
        fun q => (encPair encNat encNat q.1).length + S q.2 :=
      ⟨cL + 4, fun q => by
        have h1 := log2_encPair_le (encPair encNat encNat) encA q
        have h2 : Nat.log2 (encA q.2).length ≤ cL * (S q.2 + 1) := hcL q.2
        dsimp only; nlinarith⟩
    have hreg : ComputableInSpace (fun q : (ℕ × ℕ) × α => q.1)
        (encPair (encPair encNat encNat) encA) (encPair encNat encNat)
        fun q => (encPair encNat encNat q.1).length + S q.2 :=
      computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
        ⟨1, fun _ => by dsimp only; omega⟩
    have hrem := fst' hreg
    have hacc := snd' hreg
    have hpred := budget_natPred hrem
    have hbitOpt : ComputableInSpace (fun q : (ℕ × ℕ) × α => (g q.2).bits[q.1.1 - 1]?)
        (encPair (encPair encNat encNat) encA) (encOption encBool)
        fun q => (encPair encNat encNat q.1).length + S q.2 :=
      (ComputableInSpace.bindWith
        (Sg := fun q => (encPair encNat encNat q.1).length + S q.2) hpred
        ((hget.comp_logSpace_context
          (f := fun r : ℕ × ((ℕ × ℕ) × α) => (r.1, r.2.2))
          (S := fun q => (cL + 4) * ((encPair encNat encNat q.1).length + S q.2 + 1))
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            ((ComputableInLogSpace.snd _ _).comp' (ComputableInLogSpace.snd _ _)))
          ⟨1, fun r => by
            have h2 : Nat.log2 (encA r.2.2).length ≤ cL * (S r.2.2 + 1) := hcL r.2.2
            dsimp only; nlinarith⟩
          (fun q => by
            have h1 := log2_encPair_le (encPair encNat encNat) encA q
            have h2 : Nat.log2 (encA q.2).length ≤ cL * (S q.2 + 1) := hcL q.2
            nlinarith)).weaken ⟨cL + 6, fun _ => by dsimp only; nlinarith⟩)).weaken
        ⟨cL + 12, fun q => by
          have h1 := log2_encPair_le (encPair encNat encNat) encA q
          have h2 : Nat.log2 (encA q.2).length ≤ cL * (S q.2 + 1) := hcL q.2
          dsimp only; nlinarith⟩
    have hbit := budget_optionGetD false hbitOpt
    have hnextAcc := budget_natAdd (budget_natMul (budget_const 2) hacc)
      (budget_ite hbit (budget_const 1) (budget_const 0))
    refine (budget_ite (budget_natLt (budget_const 0) hrem)
      (budget_optionSome (budget_prod hpred hnextAcc))
      (budget_const none)).of_enc_eq fun q => by
      by_cases h : 0 < q.1.1 <;> simp [step, h]
  have hinit : ComputableInSpace
      (fun a : α => if (g a).bits.length ≤
        (B a).bits.length then ((g a).bits.length, 0) else (0, 0))
      encA (encPair encNat encNat) S :=
    (budget_ite hshort (budget_prod hlenG (budget_const 0))
      (budget_const (encB := encPair encNat encNat) (0, 0))).of_enc_eq
      fun a => by by_cases h : (g a).bits.length ≤ (B a).bits.length <;> simp [h]
  let nsteps (a : α) : ℕ := if (g a).bits.length ≤ (B a).bits.length then (g a).bits.length else 0
  let traj (a : α) (j : ℕ) : ℕ × ℕ :=
    if (g a).bits.length ≤ (B a).bits.length then
      ((g a).bits.length - j, ofBits ((g a).bits.drop ((g a).bits.length - j)))
    else (0, 0)
  have hloop := ComputableInSpace.loopWith (S := S) traj nsteps hinit hstep
    (fun a => by
      dsimp only [traj]
      by_cases h : (g a).bits.length ≤ (B a).bits.length <;> simp [h, ofBits])
    (fun a j hj => by
      dsimp only [nsteps, traj, step] at hj ⊢
      by_cases h : (g a).bits.length ≤ (B a).bits.length
      · simp only [h, ↓reduceIte] at hj ⊢
        have hpos : 0 < (g a).bits.length - j := by omega
        have hlt : (g a).bits.length - j - 1 < (g a).bits.length := by omega
        have hsub : (g a).bits.length - (j + 1) = (g a).bits.length - j - 1 := by omega
        simp only [hpos, ↓reduceIte, List.getElem?_eq_getElem hlt, Option.getD_some,
          Option.some.injEq, Prod.mk.injEq, hsub, true_and]
        have hdrop := ofBits_drop_lt hlt
        rw [show (g a).bits.length - j - 1 + 1 = (g a).bits.length - j by omega] at hdrop
        exact hdrop.symm
      · simp [h] at hj)
    (fun a => by
      dsimp only [nsteps, traj, step]
      by_cases h : (g a).bits.length ≤ (B a).bits.length <;> simp [h])
    (B := fun a => (2 * C * (cL + 1) + cB + 10) * (S a + 1))
    (fun a j hj => by
      dsimp only [nsteps, traj] at hj ⊢
      by_cases h : (g a).bits.length ≤ (B a).bits.length
      · simp only [h, ↓reduceIte, length_encPair]
        have h1 : (encNat ((g a).bits.length - j)).length ≤ (encNat (g a).bits.length).length :=
          length_encNat_mono (Nat.sub_le _ _)
        have h2 : (encNat (g a).bits.length).length ≤ C * (Nat.log2 (encA a).length + 1) := by
          simpa [encNat_apply] using hC a
        have h3 : Nat.log2 (encA a).length ≤ cL * (S a + 1) := hcL a
        have h4 : (encNat (ofBits ((g a).bits.drop ((g a).bits.length - j)))).length ≤
            (encNat (g a)).length := by
          have hle : ofBits ((g a).bits.drop ((g a).bits.length - j)) ≤ g a := by
            simpa [ofBits_bits] using ofBits_drop_le (g a).bits ((g a).bits.length - j)
          exact length_encNat_mono hle
        have h5 : (encNat (g a)).length ≤ (encNat (B a)).length := by
          simpa [encNat_apply] using h
        have h6 : (encNat (B a)).length ≤ cB * (S a + 1) := hcB a
        have hmul : C * (Nat.log2 (encA a).length + 1) ≤ C * (cL * (S a + 1) + 1) :=
          Nat.mul_le_mul_left C (by omega)
        nlinarith
      · simp only [h, ↓reduceIte, length_encPair]
        have h0 : (encNat 0).length = 0 := rfl
        have hnn : 0 ≤ 2 * C * (cL + 1) := Nat.zero_le _
        rw [h0]; nlinarith)
  have hval : ComputableInSpace
      (fun a => if (g a).bits.length ≤ (B a).bits.length then g a else 0) encA encNat S :=
    ((snd' hloop).of_enc_eq fun a => by
      dsimp only [traj, nsteps]
      by_cases h : (g a).bits.length ≤ (B a).bits.length <;> simp [h, ofBits_bits]).weaken
      ⟨2 * C * (cL + 1) + cB + cL + 16, fun a => by
        have h3 : Nat.log2 (encA a).length ≤ cL * (S a + 1) := hcL a
        dsimp only; nlinarith⟩
  refine (budget_ite hshort (budget_ite (budget_natLt hval hB) hval hB) hB).of_enc_eq fun a => ?_
  by_cases h : (g a).bits.length ≤ (B a).bits.length
  · simp only [h, decide_true, ↓reduceIte]
    by_cases hlt : g a < B a
    · simp [hlt, Nat.min_eq_left hlt.le]
    · simp [hlt, Nat.min_eq_right (Nat.le_of_not_lt hlt)]
  · have hlt : B a < g a := lt_of_bits_length_lt (Nat.lt_of_not_ge h)
    simp [h, Nat.min_eq_right hlt.le]

/-! ### Part 2: LogSpace Preorder Formula Node Accessors and Validation -/

/-- Encoding of a preorder binary arithmetic formula array. -/
abbrev encFormula : List FormulaNode ↪ List Bool := encList encFormulaNode

/-- Length `F.length` of a preorder formula array is computable in `O(log |F|)` space. -/
theorem formulaLen_inSpace :
    ComputableInSpace (fun F : List FormulaNode => F.length) encFormula encNat
      fun F => Nat.log2 (encFormula F).length :=
  listLength_inSpace ComputableInLogSpace.id

/-- Random access `F.getD u default` is computable in logarithmic space. -/
theorem formulaNodeGetD_computableInLogSpace :
    ComputableInLogSpace (fun p : ℕ × List FormulaNode => p.2.getD p.1 default)
      (encPair encNat encFormula) encFormulaNode :=
  listGetD_computableInLogSpace default ComputableInLogSpace.id

/-- Capped operation code `min (F.getD u default).op 5` (equals `F[u].op` on valid formulas). -/
@[expose]
def nodeOpCap (F : List FormulaNode) (u : ℕ) : ℕ := min (F.getD u default).op 5

/-- Capped subtree size `min (F.getD u default).subSize (F.length + 1)`. -/
@[expose]
def nodeSubSizeCap (F : List FormulaNode) (u : ℕ) : ℕ :=
  min (F.getD u default).subSize (F.length + 1)

/-- Capped right-child index `min (F.getD u default).rightChild (F.length + 1)`. -/
@[expose]
def nodeRightCap (F : List FormulaNode) (u : ℕ) : ℕ :=
  min (F.getD u default).rightChild (F.length + 1)

/-- Modular leaf value `if m = 0 then 0 else (F.getD u default).val % m`. -/
@[expose]
def nodeValMod (m : ℕ) (F : List FormulaNode) (u : ℕ) : ℕ :=
  if m = 0 then 0 else (F.getD u default).val % m

theorem nodeOpCap_inSpace :
    ComputableInSpace (fun p : ℕ × List FormulaNode => nodeOpCap p.2 p.1)
      (encPair encNat encFormula) encNat
      fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length :=
  natMinBound_inSpace
    (encFormulaNode_op_logSpace.comp' formulaNodeGetD_computableInLogSpace)
    (budget_const 5)
    ⟨4, fun p => by have := log2_encPair_le encNat encFormula p; dsimp only; omega⟩

theorem nodeSubSizeCap_inSpace :
    ComputableInSpace (fun p : ℕ × List FormulaNode => nodeSubSizeCap p.2 p.1)
      (encPair encNat encFormula) encNat
      fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length := by
  obtain ⟨cl, hcl⟩ := formulaLen_inSpace.length_le
  have hlogP : (fun p : ℕ × List FormulaNode => Nat.log2 (encPair encNat encFormula p).length) ≼
      fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length :=
    ⟨4, fun p => by have := log2_encPair_le encNat encFormula p; dsimp only; omega⟩
  have hlen : ComputableInSpace (fun p : ℕ × List FormulaNode => p.2.length)
      (encPair encNat encFormula) encNat
      fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length :=
    computableInLogSpace_to_inSpace
      (formulaLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd encNat encFormula))
      hlogP ⟨cl, fun p => by have := hcl p.2; dsimp only; nlinarith⟩
  exact natMinBound_inSpace
    (encFormulaNode_subSize_logSpace.comp' formulaNodeGetD_computableInLogSpace)
    (budget_natSucc hlen) hlogP

theorem nodeRightCap_inSpace :
    ComputableInSpace (fun p : ℕ × List FormulaNode => nodeRightCap p.2 p.1)
      (encPair encNat encFormula) encNat
      fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length := by
  obtain ⟨cl, hcl⟩ := formulaLen_inSpace.length_le
  have hlogP : (fun p : ℕ × List FormulaNode => Nat.log2 (encPair encNat encFormula p).length) ≼
      fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length :=
    ⟨4, fun p => by have := log2_encPair_le encNat encFormula p; dsimp only; omega⟩
  have hlen : ComputableInSpace (fun p : ℕ × List FormulaNode => p.2.length)
      (encPair encNat encFormula) encNat
      fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length :=
    computableInLogSpace_to_inSpace
      (formulaLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd encNat encFormula))
      hlogP ⟨cl, fun p => by have := hcl p.2; dsimp only; nlinarith⟩
  exact natMinBound_inSpace
    (encFormulaNode_rightChild_logSpace.comp' formulaNodeGetD_computableInLogSpace)
    (budget_natSucc hlen) hlogP

theorem nodeValMod_inSpace :
    ComputableInSpace (fun p : (ℕ × ℕ) × List FormulaNode => nodeValMod p.1.1 p.2 p.1.2)
      (encPair (encPair encNat encNat) encFormula) encNat
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encFormula p.2).length := by
  have hraw := natModSmall_inSpace
    (encFormulaNode_val_logSpace.comp' formulaNodeGetD_computableInLogSpace)
  refine (hraw.comp_logSpace_context
    (f := fun p : (ℕ × ℕ) × List FormulaNode => (p.1.1, (p.1.2, p.2)))
    (S := fun F => Nat.log2 (encFormula F).length)
    (ComputableInLogSpace.pair
      ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ _))
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.snd encNat encNat).comp' (ComputableInLogSpace.fst _ _))
        (ComputableInLogSpace.snd _ _)))
    ⟨4, fun p => by
      have h2 := log2_encPair_le encNat encFormula (p.1.2, p.2)
      dsimp only at h2 ⊢
      simp only [length_encPair] at h2 ⊢
      omega⟩
    (fun _ => le_rfl)).weaken ⟨4, fun _ => by dsimp only; omega⟩

/-- Boolean validity check for a single preorder node `u < F.length`. -/
@[expose]
def validNodeBool (F : List FormulaNode) (u : ℕ) : Bool :=
  let op := nodeOpCap F u
  let sz := nodeSubSizeCap F u
  let rc := nodeRightCap F u
  decide (op ≤ 4) &&
  (if op = 0 ∨ op = 4 then decide (sz = 1)
   else decide (u + 1 < rc) && decide (rc < u + sz) && decide (u + sz ≤ F.length) &&
     decide (nodeSubSizeCap F (u + 1) = rc - (u + 1)) &&
     decide (nodeSubSizeCap F rc = u + sz - rc))

/-- Boolean decision procedure for `IsValidPreorderFormula F`. -/
@[expose]
def isValidPreorderFormulaBool (F : List FormulaNode) : Bool :=
  decide (0 < F.length) &&
  decide (nodeSubSizeCap F 0 = F.length) &&
  !(List.range F.length).any fun u => !validNodeBool F u

theorem isValidPreorderFormulaBool_eq_true_iff (F : List FormulaNode) :
    isValidPreorderFormulaBool F = true ↔ IsValidPreorderFormula F := by
  simp only [isValidPreorderFormulaBool, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.any_eq_false, List.mem_range, Bool.not_eq_false,
    isValidPreorderFormula_iff]
  constructor
  · rintro ⟨⟨hpos, hroot⟩, hall⟩
    have hroot' : F[0].subSize = F.length := by
      simp only [nodeSubSizeCap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos,
        Option.getD_some] at hroot
      omega
    refine ⟨hpos, fun _ => hroot', fun u hu => ?_⟩
    have hv : validNodeBool F u = true := hall u hu
    simp only [validNodeBool, nodeOpCap, nodeSubSizeCap, nodeRightCap,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some,
      Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨hop4, hrest⟩ := hv
    have hop_le : F[u].op ≤ 4 := by omega
    have hop_eq : min F[u].op 5 = F[u].op := Nat.min_eq_left (by omega)
    rw [hop_eq] at hrest
    refine ⟨hop_le, fun h04 => ?_, fun h123 => ?_⟩
    · simp only [h04, ↓reduceIte, decide_eq_true_eq] at hrest
      omega
    · have hnot04 : ¬(F[u].op = 0 ∨ F[u].op = 4) := by omega
      simp only [hnot04, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hrest
      have hsz_le : F[u].subSize ≤ F.length := by omega
      have hrc_le : F[u].rightChild ≤ F.length := by omega
      have hsz_eq : min F[u].subSize (F.length + 1) = F[u].subSize := Nat.min_eq_left (by omega)
      have hrc_eq : min F[u].rightChild (F.length + 1) = F[u].rightChild :=
        Nat.min_eq_left (by omega)
      simp only [hsz_eq, hrc_eq] at h1 h2 h3 h4 h5
      refine ⟨h1, h2, h3, fun hl => ?_, fun hr => ?_⟩
      · simp only [List.getElem?_eq_getElem hl, Option.getD_some] at h4
        omega
      · simp only [List.getElem?_eq_getElem hr, Option.getD_some] at h5
        omega
  · rintro ⟨hpos, hroot, hall⟩
    refine ⟨⟨hpos, ?_⟩, fun u hu => ?_⟩
    · simp only [nodeSubSizeCap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos,
        Option.getD_some, hroot hpos]
      exact Nat.min_eq_left (by omega)
    · obtain ⟨hop, hlf, hint⟩ := hall u hu
      have hsz_le : F[u].subSize ≤ F.length := by
        rcases (show F[u].op = 0 ∨ F[u].op = 4 ∨ (F[u].op = 1 ∨ F[u].op = 2 ∨ F[u].op = 3) by
          omega) with h | h | h
        · have := hlf (Or.inl h); omega
        · have := hlf (Or.inr h); omega
        · have := (hint h).2.2.1; omega
      simp only [validNodeBool, nodeOpCap, nodeSubSizeCap, nodeRightCap,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some,
        Nat.min_eq_left (show F[u].op ≤ 5 by omega),
        Nat.min_eq_left (show F[u].subSize ≤ F.length + 1 by omega),
        Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hop, ?_⟩
      by_cases h04 : F[u].op = 0 ∨ F[u].op = 4
      · simp only [h04, ↓reduceIte, decide_eq_true_eq]
        exact hlf h04
      · obtain ⟨h1, h2, h3, hl, hr⟩ := hint (by omega)
        have hl_lt : u + 1 < F.length := by omega
        have hr_lt : F[u].rightChild < F.length := by omega
        have hrc_eq : min F[u].rightChild (F.length + 1) = F[u].rightChild :=
          Nat.min_eq_left (by omega)
        simp only [h04, ↓reduceIte, hrc_eq, Bool.and_eq_true, decide_eq_true_eq,
          List.getElem?_eq_getElem hl_lt, List.getElem?_eq_getElem hr_lt, Option.getD_some,
          hl hl_lt, hr hr_lt]
        exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, Nat.min_eq_left (by omega)⟩, Nat.min_eq_left (by omega)⟩

theorem isValidPreorderFormulaBool_inSpace :
    ComputableInSpace isValidPreorderFormulaBool encFormula encBool
      fun F => Nat.log2 (encFormula F).length := by
  obtain ⟨cl, hcl⟩ := formulaLen_inSpace.length_le
  have hvalidNode : ComputableInSpace (fun p : ℕ × List FormulaNode => validNodeBool p.2 p.1)
      (encPair encNat encFormula) encBool
      fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length := by
    have hlogP : (fun p : ℕ × List FormulaNode => Nat.log2 (encPair encNat encFormula p).length) ≼
        fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length :=
      ⟨4, fun p => by have := log2_encPair_le encNat encFormula p; dsimp only; omega⟩
    have hu : ComputableInSpace (fun p : ℕ × List FormulaNode => p.1)
        (encPair encNat encFormula) encNat
        fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length :=
      computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP
        ⟨1, fun _ => by dsimp only; omega⟩
    have hlen : ComputableInSpace (fun p : ℕ × List FormulaNode => p.2.length)
        (encPair encNat encFormula) encNat
        fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length :=
      computableInLogSpace_to_inSpace
        (formulaLen_inSpace.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlogP
        ⟨cl, fun p => by have := hcl p.2; dsimp only; nlinarith⟩
    have hop := nodeOpCap_inSpace
    have hsz := nodeSubSizeCap_inSpace
    have hrc := nodeRightCap_inSpace
    have hcompSz : ∀ {idx : ℕ × List FormulaNode → ℕ},
        ComputableInSpace idx (encPair encNat encFormula) encNat
          (fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length) →
        ComputableInSpace (fun p => nodeSubSizeCap p.2 (idx p))
          (encPair encNat encFormula) encNat
          (fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length) := by
      intro idx hidx
      exact (ComputableInSpace.bindWith
        (Sg := fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length) hidx
        ((nodeSubSizeCap_inSpace.comp_logSpace_context
          (f := fun q : ℕ × (ℕ × List FormulaNode) => (q.1, q.2.2))
          (S := fun p => 2 * (encNat p.1).length + Nat.log2 (encFormula p.2).length + 2)
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            ((ComputableInLogSpace.snd _ _).comp' (ComputableInLogSpace.snd _ _)))
          ⟨1, fun _ => by dsimp only; omega⟩
          (fun p => log2_encPair_le encNat encFormula p)).weaken
          ⟨4, fun _ => by dsimp only; omega⟩)).weaken
        ⟨6, fun p => by have := log2_encPair_le encNat encFormula p; dsimp only; omega⟩
    have hu1 := budget_natSucc hu
    have hszL := hcompSz hu1
    have hszR := hcompSz hrc
    have husz := budget_natAdd hu hsz
    have hle4 := budget_natLt hop (budget_const 5)
    have h04 := budget_boolOr (budget_natEq hop (budget_const 0))
      (budget_natEq hop (budget_const 4))
    have hsz1 := budget_natEq hsz (budget_const 1)
    have hc1 := budget_natLt hu1 hrc
    have hc2 := budget_natLt hrc husz
    have hc3 := budget_natLt husz (budget_natSucc hlen)
    have hc4 := budget_natEq hszL (budget_natSub hrc hu1)
    have hc5 := budget_natEq hszR (budget_natSub husz hrc)
    have hint :=
      budget_boolAnd (budget_boolAnd (budget_boolAnd (budget_boolAnd hc1 hc2) hc3) hc4) hc5
    refine (budget_boolAnd hle4 (budget_ite h04 hsz1 hint)).of_enc_eq fun p => ?_
    simp only [validNodeBool]
    congr 1
    by_cases h1 : nodeOpCap p.2 p.1 ≤ 4
    · have h1' : nodeOpCap p.2 p.1 < 5 := by omega
      simp only [h1, h1', decide_true, Bool.true_and]
      by_cases h0 : nodeOpCap p.2 p.1 = 0 ∨ nodeOpCap p.2 p.1 = 4
      · rcases h0 with h0 | h0 <;> simp [h0]
      · have h0a : nodeOpCap p.2 p.1 ≠ 0 := fun e => h0 (Or.inl e)
        have h0b : nodeOpCap p.2 p.1 ≠ 4 := fun e => h0 (Or.inr e)
        simp only [h0a, h0b, decide_false, Bool.or_self, Bool.false_eq_true, or_self, ↓reduceIte]
        have h3eq : decide (p.1 + nodeSubSizeCap p.2 p.1 < p.2.length + 1) =
            decide (p.1 + nodeSubSizeCap p.2 p.1 ≤ p.2.length) := by
          simp
        rw [h3eq]
    · have h1' : ¬nodeOpCap p.2 p.1 < 5 := by omega
      simp [h1, h1']
  have hnotValid : ComputableInSpace (fun p : ℕ × List FormulaNode => !validNodeBool p.2 p.1)
      (encPair encNat encFormula) encBool
      fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length :=
    budget_finite (encC := encBool) Bool.not hvalidNode
  have hany : ComputableInSpace
      (fun F : List FormulaNode => (List.range F.length).any fun u => !validNodeBool F u)
      encFormula encBool fun F => Nat.log2 (encFormula F).length :=
    (ComputableInSpace.anyWith formulaLen_inSpace hnotValid).weaken
      ⟨2, fun _ => by dsimp only; omega⟩
  have hrootSz : ComputableInSpace (fun F : List FormulaNode => nodeSubSizeCap F 0)
      encFormula encNat fun F => Nat.log2 (encFormula F).length :=
    (ComputableInSpace.bindWith (Sg := fun F => Nat.log2 (encFormula F).length)
      (budget_const (Bs :=
        fun F => Nat.log2 (encFormula F).length) 0) nodeSubSizeCap_inSpace).weaken
      ⟨3, fun _ => by dsimp only; omega⟩
  exact (budget_boolAnd
    (budget_boolAnd (budget_natLt (budget_const 0) formulaLen_inSpace)
      (budget_natEq hrootSz formulaLen_inSpace))
    (budget_finite (encC := encBool) Bool.not hany)).of_enc_eq fun _ => rfl

/-! ### Part 3: Capped Ben-Or–Cleve DFS Transition and Equivalence on Valid Formulas -/

/-- Capped single split step matching `splitStep` on valid formulas. -/
@[expose]
def splitStepCap (F : List FormulaNode) (u : ℕ) (h : Option ℕ) (cur : ℕ) : Option ℕ :=
  let op := nodeOpCap F cur
  if op = 1 ∨ op = 2 ∨ op = 3 then
    let l := cur + 1
    let r := nodeRightCap F cur
    let ls := nodeSubSizeCap F l
    let rs := nodeSubSizeCap F r
    match h with
    | none =>
      let us := nodeSubSizeCap F u
      if ls ≥ rs then
        if 2 * ls > us then some l else none
      else
        if 2 * rs > us then some r else none
    | some v =>
      if cur = v then none
      else
        let seg := nodeSubSizeCap F u - nodeSubSizeCap F v
        let vs := nodeSubSizeCap F v
        let c := if v < r then l else r
        let cs := nodeSubSizeCap F c
        if 2 * (cs - vs) > seg then some c else none
  else none

/-- Capped fuel-bounded split walk matching `splitWalk` on valid formulas. -/
@[expose]
def splitWalkCap (F : List FormulaNode) (u : ℕ) (h : Option ℕ) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | fuel + 1, cur =>
    match splitStepCap F u h cur with
    | none => cur
    | some nxt => splitWalkCap F u h fuel nxt

/-- Capped split node clamped to `≤ F.length + 1`, matching `splitNode` on valid formulas. -/
@[expose]
def splitNodeCap (F : List FormulaNode) (u : ℕ) (h : Option ℕ) : ℕ :=
  min (splitWalkCap F u h F.length u) (F.length + 1)

/-- Capped child count of an `EvalTask`, matching `taskNumChildren` on valid tasks. -/
@[expose]
def taskNumChildrenCap (F : List FormulaNode) (t : EvalTask) : ℕ :=
  if t.kind = 0 then
    if t.hole = some t.u then 0
    else
      let op := nodeOpCap F t.u
      if op = 0 ∨ op = 4 then 0
      else if splitNodeCap F t.u t.hole = t.u then 1
      else 5
  else if t.kind = 1 then 2
  else
    let op := nodeOpCap F t.u
    if op = 3 then 4 else 2

/-- Capped child transition of an `EvalTask`, unconditionally bounding all fields by
`F.length + 1` and matching `taskChild` on valid tasks with `c < taskNumChildren F t`. -/
@[expose]
def taskChildCap (F : List FormulaNode) (t : EvalTask) (c : ℕ) : EvalTask :=
  if t.kind = 0 then
    let p := splitNodeCap F t.u t.hole
    if p = t.u then
      ⟨2, t.u, t.hole, t.b, t.i, t.j, t.neg⟩
    else
      let k := thirdIdx t.i t.j
      match c with
      | 0 => ⟨0, t.u, some p, false, t.i, t.j, t.neg⟩
      | 1 => ⟨1, t.u, some p, false, t.i, k, t.neg⟩
      | 2 => ⟨2, p, t.hole, t.b, k, t.j, false⟩
      | 3 => ⟨1, t.u, some p, false, t.i, k, !t.neg⟩
      | _ => ⟨2, p, t.hole, t.b, k, t.j, true⟩
  else if t.kind = 1 then
    match c with
    | 0 => ⟨0, t.u, t.hole, true, t.i, t.j, t.neg⟩
    | _ => ⟨0, t.u, t.hole, false, t.i, t.j, !t.neg⟩
  else
    let op := nodeOpCap F t.u
    let l := min (t.u + 1) (F.length + 1)
    let r := nodeRightCap F t.u
    let hL : Option ℕ :=
      match t.hole with | some v => if v < r then some v else none | none => none
    let hR : Option ℕ :=
      match t.hole with | some v => if v < r then none else some v | none => none
    if op = 1 then
      match c with
      | 0 => ⟨0, l, hL, t.b, t.i, t.j, t.neg⟩
      | _ => ⟨0, r, hR, t.b, t.i, t.j, t.neg⟩
    else if op = 2 then
      match c with
      | 0 => ⟨0, l, hL, t.b, t.i, t.j, t.neg⟩
      | _ => ⟨0, r, hR, t.b, t.i, t.j, !t.neg⟩
    else
      let k := thirdIdx t.i t.j
      match c with
      | 0 => ⟨0, l, hL, t.b, t.i, k, t.neg⟩
      | 1 => ⟨0, r, hR, t.b, k, t.j, false⟩
      | 2 => ⟨0, l, hL, t.b, t.i, k, !t.neg⟩
      | _ => ⟨0, r, hR, t.b, k, t.j, true⟩

/-- Reconstruct the `EvalTask` reached along base-6 path `p` using `taskChildCap`. -/
@[expose]
def followPathCap (F : List FormulaNode) (root : EvalTask) (p : ℕ) : EvalTask :=
  (pathDigits p).foldl (taskChildCap F) root

/-- Capped modular leaf elementary matrix matching `leafTaskMatMod` on valid formulas. -/
@[expose]
def leafTaskMatModCap (m : ℕ) (F : List FormulaNode) (t : EvalTask) : Mat3Nat :=
  if t.hole = some t.u then
    elemMatMod m t.i t.j t.neg (if t.b then 1 else 0)
  else
    let op := nodeOpCap F t.u
    let v := nodeValMod m F t.u
    if op = 0 then elemMatMod m t.i t.j t.neg v
    else elemMatMod m t.i t.j (!t.neg) v

/-- Safe DFS transition that halts immediately on `m = 0` or invalid `F`, and otherwise runs the
capped Ben-Or–Cleve DFS step. -/
@[expose]
def dfsStepSafe (m : ℕ) (F : List FormulaNode) (s : DFSState) : Option DFSState :=
  if 0 < m ∧ isValidPreorderFormulaBool F then
    if s.goingUp then
      if s.path = 0 then none
      else
        let parentPath := s.path / 6
        let c := s.path % 6 - 1
        let parent := followPathCap F rootTask parentPath
        if c + 1 < taskNumChildrenCap F parent then
          some ⟨6 * parentPath + (c + 2), false, s.acc⟩
        else
          some ⟨parentPath, true, s.acc⟩
    else
      let cur := followPathCap F rootTask s.path
      if taskNumChildrenCap F cur = 0 then
        some ⟨s.path, true, mat3MulMod m s.acc (leafTaskMatModCap m F cur)⟩
      else
        some ⟨6 * s.path + 1, false, s.acc⟩
  else none

/-- Expansion of `splitStepCap F u h cur`. -/
theorem splitStepCap_apply (F : List FormulaNode) (u : ℕ) (h : Option ℕ) (cur : ℕ) :
    splitStepCap F u h cur =
      (let op := nodeOpCap F cur
       if op = 1 ∨ op = 2 ∨ op = 3 then
         let l := cur + 1; let r := nodeRightCap F cur
         let ls := nodeSubSizeCap F l; let rs := nodeSubSizeCap F r
         match h with
         | none =>
           let us := nodeSubSizeCap F u
           if ls ≥ rs then if 2 * ls > us then some l else none
           else if 2 * rs > us then some r else none
         | some v =>
           if cur = v then none
           else
             let seg := nodeSubSizeCap F u - nodeSubSizeCap F v
             let vs := nodeSubSizeCap F v
             let c := if v < r then l else r
             let cs := nodeSubSizeCap F c
             if 2 * (cs - vs) > seg then some c else none
       else none) := by
  rfl

/-- Zero-fuel base case of `splitWalkCap`. -/
theorem splitWalkCap_zero (F : List FormulaNode) (u : ℕ) (h : Option ℕ) (cur : ℕ) :
    splitWalkCap F u h 0 cur = cur := by
  rfl

/-- Successor step of `splitWalkCap`. -/
theorem splitWalkCap_succ (F : List FormulaNode) (u : ℕ) (h : Option ℕ) (fuel cur : ℕ) :
    splitWalkCap F u h (fuel + 1) cur =
      match splitStepCap F u h cur with
      | none => cur
      | some nxt => splitWalkCap F u h fuel nxt := by
  rfl

/-- Expansion of `splitNodeCap F u h`. -/
theorem splitNodeCap_apply (F : List FormulaNode) (u : ℕ) (h : Option ℕ) :
    splitNodeCap F u h = min (splitWalkCap F u h F.length u) (F.length + 1) := by
  rfl

/-- Expansion of `taskNumChildrenCap F t`. -/
theorem taskNumChildrenCap_apply (F : List FormulaNode) (t : EvalTask) :
    taskNumChildrenCap F t =
      if t.kind = 0 then
        if t.hole = some t.u then 0
        else
          let op := nodeOpCap F t.u
          if op = 0 ∨ op = 4 then 0
          else if splitNodeCap F t.u t.hole = t.u then 1 else 5
      else if t.kind = 1 then 2
      else if nodeOpCap F t.u = 3 then 4 else 2 := by
  rfl

/-- Expansion of `taskChildCap F t c`. -/
theorem taskChildCap_apply (F : List FormulaNode) (t : EvalTask) (c : ℕ) :
    taskChildCap F t c =
      if t.kind = 0 then
        let p := splitNodeCap F t.u t.hole
        if p = t.u then ⟨2, t.u, t.hole, t.b, t.i, t.j, t.neg⟩
        else
          let k := thirdIdx t.i t.j
          match c with
          | 0 => ⟨0, t.u, some p, false, t.i, t.j, t.neg⟩
          | 1 => ⟨1, t.u, some p, false, t.i, k, t.neg⟩
          | 2 => ⟨2, p, t.hole, t.b, k, t.j, false⟩
          | 3 => ⟨1, t.u, some p, false, t.i, k, !t.neg⟩
          | _ => ⟨2, p, t.hole, t.b, k, t.j, true⟩
      else if t.kind = 1 then
        match c with
        | 0 => ⟨0, t.u, t.hole, true, t.i, t.j, t.neg⟩
        | _ => ⟨0, t.u, t.hole, false, t.i, t.j, !t.neg⟩
      else
        let op := nodeOpCap F t.u
        let l := min (t.u + 1) (F.length + 1); let r := nodeRightCap F t.u
        let hL : Option ℕ :=
          match t.hole with | some v => if v < r then some v else none | none => none
        let hR : Option ℕ :=
          match t.hole with | some v => if v < r then none else some v | none => none
        if op = 1 then
          match c with
          | 0 => ⟨0, l, hL, t.b, t.i, t.j, t.neg⟩
          | _ => ⟨0, r, hR, t.b, t.i, t.j, t.neg⟩
        else if op = 2 then
          match c with
          | 0 => ⟨0, l, hL, t.b, t.i, t.j, t.neg⟩
          | _ => ⟨0, r, hR, t.b, t.i, t.j, !t.neg⟩
        else
          let k := thirdIdx t.i t.j
          match c with
          | 0 => ⟨0, l, hL, t.b, t.i, k, t.neg⟩
          | 1 => ⟨0, r, hR, t.b, k, t.j, false⟩
          | 2 => ⟨0, l, hL, t.b, t.i, k, !t.neg⟩
          | _ => ⟨0, r, hR, t.b, k, t.j, true⟩ := by
  rfl

/-- Expansion of `followPathCap F root p`. -/
theorem followPathCap_apply (F : List FormulaNode) (root : EvalTask) (p : ℕ) :
    followPathCap F root p = (pathDigits p).foldl (taskChildCap F) root := by
  rfl

/-- Expansion of `leafTaskMatModCap m F t`. -/
theorem leafTaskMatModCap_apply (m : ℕ) (F : List FormulaNode) (t : EvalTask) :
    leafTaskMatModCap m F t =
      if t.hole = some t.u then elemMatMod m t.i t.j t.neg (if t.b then 1 else 0)
      else
        let op := nodeOpCap F t.u; let v := nodeValMod m F t.u
        if op = 0 then elemMatMod m t.i t.j t.neg v
        else elemMatMod m t.i t.j (!t.neg) v := by
  rfl

/-- Expansion of `dfsStepSafe m F s`. -/
theorem dfsStepSafe_apply (m : ℕ) (F : List FormulaNode) (s : DFSState) :
    dfsStepSafe m F s =
      if 0 < m ∧ isValidPreorderFormulaBool F then
        if s.goingUp then
          if s.path = 0 then none
          else
            let parentPath := s.path / 6; let c := s.path % 6 - 1
            let parent := followPathCap F rootTask parentPath
            if c + 1 < taskNumChildrenCap F parent then
              some ⟨6 * parentPath + (c + 2), false, s.acc⟩
            else some ⟨parentPath, true, s.acc⟩
        else
          let cur := followPathCap F rootTask s.path
          if taskNumChildrenCap F cur = 0 then
            some ⟨s.path, true, mat3MulMod m s.acc (leafTaskMatModCap m F cur)⟩
          else some ⟨6 * s.path + 1, false, s.acc⟩
      else none := by
  rfl

/-- Unconditional size bound on `EvalTask` fields relative to `F.length`. -/
@[expose]
def TaskBounded (F : List FormulaNode) (t : EvalTask) : Prop :=
  t.kind ≤ 2 ∧ t.i ≤ 3 ∧ t.j ≤ 3 ∧ t.u ≤ F.length + 1 ∧
    (∀ v, t.hole = some v → v ≤ F.length + 1)

theorem taskBounded_rootTask (F : List FormulaNode) : TaskBounded F rootTask :=
  ⟨by decide, by decide, by decide, Nat.zero_le _, fun _ h => by cases h⟩

theorem splitStepCap_le {F : List FormulaNode} {u cur nxt : ℕ} {h : Option ℕ}
    (hstep : splitStepCap F u h cur = some nxt) :
    nxt ≤ max (cur + 1) (F.length + 1) := by
  unfold splitStepCap at hstep
  dsimp only at hstep
  by_cases hop : nodeOpCap F cur = 1 ∨ nodeOpCap F cur = 2 ∨ nodeOpCap F cur = 3
  · simp only [hop, ↓reduceIte] at hstep
    cases h with
    | none =>
      split_ifs at hstep
      · injection hstep with h'; subst h'; omega
      · injection hstep with h'; subst h'
        have : nodeRightCap F cur ≤ F.length + 1 := Nat.min_le_right _ _
        omega
    | some v =>
      dsimp only at hstep
      split_ifs at hstep <;>
        (injection hstep with h'; subst h';
         have : nodeRightCap F cur ≤ F.length + 1 := Nat.min_le_right _ _; omega)
  · simp [hop] at hstep

theorem splitNodeCap_le (F : List FormulaNode) (u : ℕ) (h : Option ℕ) :
    splitNodeCap F u h ≤ F.length + 1 :=
  Nat.min_le_right _ _

theorem taskChildCap_bounds {F : List FormulaNode} {t : EvalTask} (ht : TaskBounded F t) (c : ℕ) :
    TaskBounded F (taskChildCap F t c) := by
  obtain ⟨hk, hi, hj, hu, hh⟩ := ht
  have hp : splitNodeCap F t.u t.hole ≤ F.length + 1 := splitNodeCap_le F t.u t.hole
  have hrc : nodeRightCap F t.u ≤ F.length + 1 := Nat.min_le_right _ _
  have hl : min (t.u + 1) (F.length + 1) ≤ F.length + 1 := Nat.min_le_right _ _
  have hk3 : thirdIdx t.i t.j ≤ 3 := by rw [thirdIdx_eq]; omega
  have hhL : ∀ v, (match t.hole with
      | some w => (if w < nodeRightCap F t.u then some w else none)
      | none => none) = some v → v ≤ F.length + 1 := by
    intro v hv
    cases h : t.hole with
    | none => simp [h] at hv
    | some w =>
      simp only [h] at hv
      split_ifs at hv with hw
      injection hv with hv; subst hv; exact hh w h
  have hhR : ∀ v, (match t.hole with
      | some w => (if w < nodeRightCap F t.u then none else some w)
      | none => none) = some v → v ≤ F.length + 1 := by
    intro v hv
    cases h : t.hole with
    | none => simp [h] at hv
    | some w =>
      simp only [h] at hv
      split_ifs at hv with hw
      injection hv with hv; subst hv; exact hh w h
  unfold taskChildCap
  dsimp only
  split_ifs
  · exact ⟨le_rfl, hi, hj, hu, hh⟩
  · rcases c with _ | _ | _ | _ | c
    · exact ⟨Nat.zero_le 2, hi, hj, hu, fun v hv => by injection hv with hv; subst hv; exact hp⟩
    · exact ⟨Nat.le_succ 1, hi, hk3, hu, fun v hv => by injection hv with hv; subst hv; exact hp⟩
    · exact ⟨le_rfl, hk3, hj, hp, hh⟩
    · exact ⟨Nat.le_succ 1, hi, hk3, hu, fun v hv => by injection hv with hv; subst hv; exact hp⟩
    · exact ⟨le_rfl, hk3, hj, hp, hh⟩
  · rcases c with _ | c <;> exact ⟨Nat.zero_le 2, hi, hj, hu, hh⟩
  · rcases c with _ | c
    · exact ⟨Nat.zero_le 2, hi, hj, hl, hhL⟩
    · exact ⟨Nat.zero_le 2, hi, hj, hrc, hhR⟩
  · rcases c with _ | c
    · exact ⟨Nat.zero_le 2, hi, hj, hl, hhL⟩
    · exact ⟨Nat.zero_le 2, hi, hj, hrc, hhR⟩
  · rcases c with _ | _ | _ | c
    · exact ⟨Nat.zero_le 2, hi, hk3, hl, hhL⟩
    · exact ⟨Nat.zero_le 2, hk3, hj, hrc, hhR⟩
    · exact ⟨Nat.zero_le 2, hi, hk3, hl, hhL⟩
    · exact ⟨Nat.zero_le 2, hk3, hj, hrc, hhR⟩

private theorem nodeOpCap_eq {F : List FormulaNode} (hF : IsValidPreorderFormula F) (u : ℕ) :
    nodeOpCap F u = (F.getD u default).op := by
  by_cases hu : u < F.length
  · simp only [nodeOpCap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
    exact Nat.min_eq_left (by have := (hF.2.2 u hu).1; omega)
  · simp only [nodeOpCap, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hu),
      Option.getD_none]
    exact Nat.min_eq_left (show (default : FormulaNode).op ≤ 5 by decide)

private theorem nodeSubSizeCap_eq {F : List FormulaNode} (hF : IsValidPreorderFormula F) (u : ℕ) :
    nodeSubSizeCap F u = (F.getD u default).subSize := by
  by_cases hu : u < F.length
  · simp only [nodeSubSizeCap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu,
      Option.getD_some]
    exact Nat.min_eq_left (by have := hF.add_subSize_le hu; omega)
  · simp only [nodeSubSizeCap, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.le_of_not_lt hu), Option.getD_none]
    exact Nat.min_eq_left (show (default : FormulaNode).subSize ≤ F.length + 1 by
      change 0 ≤ _; omega)

private theorem nodeRightCap_eq_of_internal {F : List FormulaNode} (hF : IsValidPreorderFormula F)
    {u : ℕ} (hop : (F.getD u default).op = 1 ∨ (F.getD u default).op = 2 ∨
      (F.getD u default).op = 3) :
    nodeRightCap F u = (F.getD u default).rightChild := by
  by_cases hu : u < F.length
  · simp only [nodeRightCap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu,
      Option.getD_some] at hop ⊢
    obtain ⟨_, h2, h3, _, _⟩ := (hF.2.2 u hu).2.2 hop
    exact Nat.min_eq_left (by omega)
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hu),
      Option.getD_none] at hop
    have h0 : (default : FormulaNode).op = 0 := rfl
    omega

private theorem splitStepCap_eq {F : List FormulaNode} (hF : IsValidPreorderFormula F)
    (u : ℕ) (h : Option ℕ) (cur : ℕ) :
    splitStepCap F u h cur = splitStep F u h cur := by
  unfold splitStepCap; rw [splitStep_eq]
  dsimp only
  rw [nodeOpCap_eq hF cur]
  by_cases hop : (F.getD cur default).op = 1 ∨ (F.getD cur default).op = 2 ∨
      (F.getD cur default).op = 3
  · simp only [hop, ↓reduceIte]
    rw [nodeRightCap_eq_of_internal hF hop]
    simp only [nodeSubSizeCap_eq hF]
    rfl
  · simp only [hop, ↓reduceIte]

private theorem splitWalkCap_eq {F : List FormulaNode} (hF : IsValidPreorderFormula F)
    (u : ℕ) (h : Option ℕ) (fuel cur : ℕ) :
    splitWalkCap F u h fuel cur = splitWalk F u h fuel cur := by
  induction fuel generalizing cur with
  | zero => rfl
  | succ fuel ih =>
    simp only [splitWalkCap, splitWalk_succ, splitStepCap_eq hF]
    cases splitStep F u h cur with
    | none => rfl
    | some nxt => exact ih nxt

private theorem splitNodeCap_eq_of_valid {F : List FormulaNode} (hF : IsValidPreorderFormula F)
    {u : ℕ} {h : Option ℕ} (hu : u < F.length)
    (hh : ∀ v, h = some v → u ≤ v ∧ v < u + F[u].subSize)
    (hnonbase : h ≠ some u ∧ (F[u].op = 1 ∨ F[u].op = 2 ∨ F[u].op = 3)) :
    splitNodeCap F u h = splitNode F u h := by
  unfold splitNodeCap; rw [splitNode_eq]
  rw [splitWalkCap_eq hF]
  obtain ⟨hp, _⟩ := splitNode_spec hF hu hh hnonbase
  exact Nat.min_eq_left (by rw [splitNode_eq] at hp; omega)

private theorem taskNumChildrenCap_eq_of_valid {F : List FormulaNode}
    (hF : IsValidPreorderFormula F) {t : EvalTask} (ht : ValidTask F t) :
    taskNumChildrenCap F t = taskNumChildren F t := by
  obtain ⟨_, _, _, hu, hk0, _, _, _⟩ := ht
  unfold taskNumChildrenCap; rw [taskNumChildren_eq]
  simp only [nodeOpCap_eq hF]
  by_cases hk : t.kind = 0
  · simp only [hk, ↓reduceIte]
    by_cases hh : t.hole = some t.u
    · simp [hh]
    · simp only [hh, ↓reduceIte]
      by_cases h04 : (F.getD t.u default).op = 0 ∨ (F.getD t.u default).op = 4
      · simp only [h04, ↓reduceIte]
      · simp only [h04, ↓reduceIte]
        have hop : F[t.u].op = 1 ∨ F[t.u].op = 2 ∨ F[t.u].op = 3 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
            at h04
          have := (hF.2.2 t.u hu).1; omega
        rw [splitNodeCap_eq_of_valid hF hu (hk0 hk) ⟨hh, hop⟩]
  · simp only [hk, ↓reduceIte]

private theorem taskChildCap_eq_of_valid {F : List FormulaNode} (hF : IsValidPreorderFormula F)
    {t : EvalTask} (ht : ValidTask F t) {c : ℕ} (hc : c < taskNumChildren F t) :
    taskChildCap F t c = taskChild F t c := by
  obtain ⟨_, _, _, hu, hk0, _, hk2, hkind⟩ := ht
  have hk_pos : 0 < taskNumChildren F t := by omega
  unfold taskChildCap; rw [taskChild_eq]
  simp only [nodeOpCap_eq hF]
  by_cases hk0' : t.kind = 0
  · simp only [hk0', ↓reduceIte]
    have hh : t.hole ≠ some t.u := fun heq => by simp [taskNumChildren_eq, hk0', heq] at hk_pos
    have hop : F[t.u].op = 1 ∨ F[t.u].op = 2 ∨ F[t.u].op = 3 := by
      have h04 : ¬(F[t.u].op = 0 ∨ F[t.u].op = 4) := fun h04 => by
        simp [taskNumChildren_eq, hk0', hh, List.getD_eq_getElem?_getD, hu, h04] at hk_pos
      have := (hF.2.2 t.u hu).1; omega
    rw [splitNodeCap_eq_of_valid hF hu (hk0 hk0') ⟨hh, hop⟩]
    rfl
  · simp only [hk0', ↓reduceIte]
    by_cases hk1' : t.kind = 1
    · simp only [hk1', ↓reduceIte]; rfl
    · simp only [hk1', ↓reduceIte]
      have h2 : t.kind = 2 := by omega
      have hop : F[t.u].op = 1 ∨ F[t.u].op = 2 ∨ F[t.u].op = 3 := (hk2 h2).1
      have hopD : (F.getD t.u default).op = 1 ∨ (F.getD t.u default).op = 2 ∨
          (F.getD t.u default).op = 3 := by
        simpa [List.getD_eq_getElem?_getD, hu] using hop
      obtain ⟨h1, h2', h3, _, _⟩ := (hF.2.2 t.u hu).2.2 hop
      have hl_min : min (t.u + 1) (F.length + 1) = t.u + 1 := Nat.min_eq_left (by omega)
      rw [hl_min, nodeRightCap_eq_of_internal hF hopD]
      rfl

private theorem leafTaskMatModCap_eq {F : List FormulaNode} (hF : IsValidPreorderFormula F)
    {m : ℕ} (hm : 0 < m) (t : EvalTask) :
    leafTaskMatModCap m F t = leafTaskMatMod m F t := by
  unfold leafTaskMatModCap; rw [leafTaskMatMod_eq]
  rw [nodeOpCap_eq hF]
  simp only [nodeValMod, hm.ne', ↓reduceIte, elemMatMod_eq, Nat.mod_mod]

private theorem validTask_taskChild {F : List FormulaNode} (hF : IsValidPreorderFormula F)
    {t : EvalTask} (ht : ValidTask F t) {c : ℕ} (hc : c < taskNumChildren F t) :
    ValidTask F (taskChild F t c) := by
  obtain ⟨hi, hj, hij, hu, hk0, hk1, hk2, hkind⟩ := ht
  have hget : F.getD t.u default = F[t.u] := by simp [List.getD_eq_getElem?_getD, hu]
  have hk_pos : 0 < taskNumChildren F t := by omega
  rcases (show t.kind = 0 ∨ t.kind = 1 ∨ t.kind = 2 by omega) with hk | hk | hk
  · have hne_hole : t.hole ≠ some t.u := fun heq => by simp [taskNumChildren_eq, hk, heq] at hk_pos
    have hop_int : F[t.u].op = 1 ∨ F[t.u].op = 2 ∨ F[t.u].op = 3 := by
      have h04 : ¬(F[t.u].op = 0 ∨ F[t.u].op = 4) := fun h04 => by
        simp only [taskNumChildren_eq, hk, hne_hole, hget, h04, ↓reduceIte] at hk_pos
        omega
      have := (hF.2.2 t.u hu).1; omega
    set q := splitNode F t.u t.hole
    obtain ⟨hq, hlo, hhi, hhq, hne_q, hq_int, _, _, _⟩ :=
      splitNode_spec hF hu (hk0 hk) ⟨hne_hole, hop_int⟩
    obtain ⟨hk3, hik, hkj⟩ := thirdIdx_spec hi hj hij
    by_cases hqu : q = t.u
    · simp only [taskChild_eq, hk, ↓reduceIte, q, hqu]
      exact ⟨hi, hj, hij, hu, by simp, by simp, fun _ => ⟨hop_int, hne_hole, hk0 hk⟩, le_rfl⟩
    · simp only [taskChild_eq, hk, ↓reduceIte, q, hqu]
      rcases c with _ | _ | _ | _ | c
      · exact ⟨hi, hj, hij, hu, fun _ v hv => by
          injection hv with hv; subst hv; exact ⟨hlo, hhi⟩, by simp, by simp, Nat.zero_le 2⟩
      · exact ⟨hi, hk3, hik, hu, by simp, fun _ => ⟨q, rfl, hlo, hhi⟩, by simp, Nat.le_succ 1⟩
      · exact ⟨hk3, hj, hkj, hq, by simp, by simp, fun _ => ⟨hq_int, hne_q, hhq⟩, le_rfl⟩
      · exact ⟨hi, hk3, hik, hu, by simp, fun _ => ⟨q, rfl, hlo, hhi⟩, by simp, Nat.le_succ 1⟩
      · exact ⟨hk3, hj, hkj, hq, by simp, by simp, fun _ => ⟨hq_int, hne_q, hhq⟩, le_rfl⟩
  · obtain ⟨q, hq, hlo, hhi⟩ := hk1 hk
    simp only [taskChild_eq, hk, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
    rcases c with _ | c <;>
      exact ⟨hi, hj, hij, hu, fun _ v hv => by
        rw [hq] at hv; injection hv with hv; subst hv; exact ⟨hlo, hhi⟩,
        by simp, by simp, Nat.zero_le 2⟩
  · obtain ⟨hop, hne_hole, hhole⟩ := hk2 hk
    obtain ⟨h1, h2, h3, hl, hr⟩ := (hF.2.2 t.u hu).2.2 hop
    have hl_lt : t.u + 1 < F.length := by omega
    have hr_lt : F[t.u].rightChild < F.length := by omega
    have hl_sz := hl hl_lt
    have hr_sz := hr hr_lt
    let hL : Option ℕ :=
      match t.hole with | some v => (if v < F[t.u].rightChild then some v else none) | none => none
    let hR : Option ℕ :=
      match t.hole with | some v => (if v < F[t.u].rightChild then none else some v) | none => none
    have hL_valid : ∀ v, hL = some v → t.u + 1 ≤ v ∧ v < (t.u + 1) + F[t.u + 1].subSize := by
      intro v hv
      cases hh : t.hole with
      | none => simp [hL, hh] at hv
      | some w =>
        simp only [hL, hh] at hv
        split_ifs at hv with hw
        · injection hv with hv; subst hv
          have := hhole w hh
          have hne_uw : t.u ≠ w := fun heq => hne_hole (by rw [hh, heq])
          omega
    have hR_valid : ∀ v, hR = some v →
        F[t.u].rightChild ≤ v ∧ v < F[t.u].rightChild + F[F[t.u].rightChild].subSize := by
      intro v hv
      cases hh : t.hole with
      | none => simp [hR, hh] at hv
      | some w =>
        simp only [hR, hh] at hv
        split_ifs at hv with hw
        · injection hv with hv; subst hv
          have := hhole w hh; omega
    obtain ⟨hk3, hik, hkj⟩ := thirdIdx_spec hi hj hij
    simp only [taskChild_eq, hk, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠
      1 by omega, ↓reduceIte, hget]
    rcases hop with hop1 | hop2 | hop3
    · simp only [hop1, ↓reduceIte]
      rcases c with _ | c
      · exact ⟨hi, hj, hij, hl_lt, fun _ => hL_valid, by simp, by simp, Nat.zero_le 2⟩
      · exact ⟨hi, hj, hij, hr_lt, fun _ => hR_valid, by simp, by simp, Nat.zero_le 2⟩
    · simp only [hop2, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
      rcases c with _ | c
      · exact ⟨hi, hj, hij, hl_lt, fun _ => hL_valid, by simp, by simp, Nat.zero_le 2⟩
      · exact ⟨hi, hj, hij, hr_lt, fun _ => hR_valid, by simp, by simp, Nat.zero_le 2⟩
    · simp only [hop3, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte]
      rcases c with _ | _ | _ | c
      · exact ⟨hi, hk3, hik, hl_lt, fun _ => hL_valid, by simp, by simp, Nat.zero_le 2⟩
      · exact ⟨hk3, hj, hkj, hr_lt, fun _ => hR_valid, by simp, by simp, Nat.zero_le 2⟩
      · exact ⟨hi, hk3, hik, hl_lt, fun _ => hL_valid, by simp, by simp, Nat.zero_le 2⟩
      · exact ⟨hk3, hj, hkj, hr_lt, fun _ => hR_valid, by simp, by simp, Nat.zero_le 2⟩

/-- Predicate stating that every base-6 digit of `p` is a valid child index in the virtual
evaluation tree of `F`. -/
@[expose]
def ValidPath (F : List FormulaNode) (p : ℕ) : Prop :=
  ∀ ds, pathDigits p = ds →
    ∀ i (hi : i < ds.length), ds[i] < taskNumChildren F ((ds.take i).foldl (taskChild F) rootTask)

theorem validPath_zero (F : List FormulaNode) : ValidPath F 0 := by
  intro ds hds i hi
  rw [pathDigits_zero] at hds
  subst hds
  simp at hi

theorem validPath_followPath_valid {F : List FormulaNode} (hF : IsValidPreorderFormula F)
    {p : ℕ} (hp : ValidPath F p) :
    ValidTask F (followPath F rootTask p) ∧
      followPathCap F rootTask p = followPath F rootTask p := by
  have hroot : ValidTask F rootTask :=
    ⟨by decide, by decide, by decide, hF.1, fun _ _ h => (by cases h), (by simp [rootTask_eq]),
      (by simp [rootTask_eq]), by decide⟩
  have hfold : ∀ (ds : List ℕ),
      (∀ i (hi : i < ds.length),
        ds[i] < taskNumChildren F ((ds.take i).foldl (taskChild F) rootTask)) →
      ValidTask F (ds.foldl (taskChild F) rootTask) ∧
        ds.foldl (taskChildCap F) rootTask = ds.foldl (taskChild F) rootTask := by
    intro ds
    induction ds using List.reverseRecOn with
    | nil => intro _; exact ⟨hroot, rfl⟩
    | append_singleton xs c ih =>
      intro hds
      have hxs : ∀ i (hi : i < xs.length),
          xs[i] < taskNumChildren F ((xs.take i).foldl (taskChild F) rootTask) := by
        intro i hi
        have h := hds i (by simp; omega)
        simp only [List.getElem_append_left hi, List.take_append_of_le_length hi.le] at h
        exact h
      obtain ⟨hvt, heq⟩ := ih hxs
      have hc : c < taskNumChildren F (xs.foldl (taskChild F) rootTask) := by
        have h := hds xs.length (by simp)
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
          List.take_append_of_le_length le_rfl, List.take_length] at h
        exact h
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, heq,
        taskChildCap_eq_of_valid hF hvt hc]
      exact ⟨validTask_taskChild hF hvt hc, rfl⟩
  exact hfold (pathDigits p) (hp (pathDigits p) rfl)

private theorem validPath_push {F : List FormulaNode} {p c : ℕ} (hp : ValidPath F p)
    (hc : c < taskNumChildren F (followPath F rootTask p)) :
    ValidPath F (6 * p + (c + 1)) := by
  have hc5 : c < 5 := lt_of_lt_of_le hc (taskNumChildren_le_five F _)
  intro ds hds i hi
  rw [pathDigits_push p c hc5] at hds
  subst hds
  rcases lt_or_eq_of_le (show i ≤ (pathDigits p).length by simp at hi; omega) with hlt | rfl
  · simp only [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
    exact hp (pathDigits p) rfl i hlt
  · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
      List.take_append_of_le_length le_rfl, List.take_length]
    exact hc

private theorem validPath_div_six {F : List FormulaNode} {p : ℕ} (hp : ValidPath F p) (hne : p ≠
    0) :
    ValidPath F (p / 6) := by
  intro ds hds i hi
  have hpd : pathDigits p = ds ++ [p % 6 - 1] := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [pathDigits_succ, hds]
  have h := hp (pathDigits p) rfl i (by rw [hpd]; simp; omega)
  simp only [hpd, List.getElem_append_left hi, List.take_append_of_le_length hi.le] at h
  exact h

/-- On valid formulas and valid paths, `dfsStepSafe` coincides with `dfsStep` and preserves
`ValidPath`. -/
theorem dfsStepSafe_eq_of_validPath {F : List FormulaNode} (hF : IsValidPreorderFormula F)
    {m : ℕ} (hm : 0 < m) {s : DFSState} (hp : ValidPath F s.path) :
    dfsStepSafe m F s = dfsStep m F s ∧
      ∀ s', dfsStep m F s = some s' → ValidPath F s'.path := by
  have hbool : isValidPreorderFormulaBool F = true :=
    (isValidPreorderFormulaBool_eq_true_iff F).mpr hF
  unfold dfsStepSafe; rw [dfsStep_eq]
  simp only [hm, hbool, and_self, ↓reduceIte]
  by_cases hup : s.goingUp
  · simp only [hup, ↓reduceIte]
    by_cases h0 : s.path = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hpar := validPath_div_six hp h0
      have ⟨hvt, hfp⟩ := validPath_followPath_valid hF hpar
      rw [hfp, taskNumChildrenCap_eq_of_valid hF hvt]
      refine ⟨rfl, fun s' hs' => ?_⟩
      split_ifs at hs' with hlt
      · injection hs' with hs'; subst hs'
        have heq : 6 * (s.path / 6) + (s.path % 6 - 1 + 2) =
            6 * (s.path / 6) + ((s.path % 6 - 1 + 1) + 1) := by omega
        rw [heq]
        exact validPath_push hpar hlt
      · injection hs' with hs'; subst hs'
        exact hpar
  · simp only [hup, Bool.false_eq_true, ↓reduceIte]
    have ⟨hvt, hfp⟩ := validPath_followPath_valid hF hp
    rw [hfp, taskNumChildrenCap_eq_of_valid hF hvt, leafTaskMatModCap_eq hF hm]
    refine ⟨rfl, fun s' hs' => ?_⟩
    split_ifs at hs' with hleaf
    · injection hs' with hs'; subst hs'; exact hp
    · injection hs' with hs'; subst hs'
      exact validPath_push hp (Nat.pos_of_ne_zero hleaf)

end Papers.arxiv_2408_10338
