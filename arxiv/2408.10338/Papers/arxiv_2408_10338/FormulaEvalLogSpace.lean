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

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import Papers.arxiv_2408_10338.EisensteinTreePoly
public import Papers.arxiv_2408_10338.FormulaEvalLogSpaceSteps

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPrime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Logarithmic-Space Arithmetic Formula Evaluation (Theorem 1)

This module compiles the balanced 1-hole Ben-Or–Cleve `3 × 3` matrix DFS evaluator into
deterministic logarithmic-space multi-tape Turing machines, establishing Theorem 1
(`[BCGR92, HAB]`, `main.tex:263-265`):

* `evalFormulaMod` and `formulaEvalMod_inSpace`: modular evaluation
  `(evalFormula (R := ZMod m) F).val` in work space `O(|m| + log |F|)`.
* `FormulaEvalEq` and `formulaEvalEq_mem_L`: exact integer arithmetic formula evaluation
  `{(F, y) : List FormulaNode × ℤ | IsValidPreorderFormula F ∧ evalFormula (R := ℤ) F = y}`
  belongs to `Cslib.Complexity.L (encPair encFormula encIntBin)` via Chinese Remaindering over
  primes `p ≤ P(|F, y|)`.
* `cslibFormula_eval_iff_mem_formulaEvalEq`: bridge to
  `Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℤ)` via `cslibFormulaToPreorder`.
-/

public section

namespace Papers.arxiv_2408_10338

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity

/-- Evaluates a valid preorder formula modulo `m > 0`, returning `0` on invalid inputs or
`m = 0`. -/
@[expose]
def evalFormulaMod (m : ℕ) (F : List FormulaNode) : ℕ :=
  if 0 < m ∧ isValidPreorderFormulaBool F then
    (evalFormula (R := ZMod m) F).val
  else 0

/-- Expansion of `evalFormulaMod m F`. -/
theorem evalFormulaMod_eq (m : ℕ) (F : List FormulaNode) :
    evalFormulaMod m F =
      if 0 < m ∧ isValidPreorderFormulaBool F then (evalFormula (R := ZMod m) F).val else 0 := by
  rfl

private theorem dfs_eval_traj_exists {cl cm cd : ℕ}
    (hcl : ∀ F : List FormulaNode,
      (encNat F.length).length ≤ cl * (Nat.log2 (encFormula F).length + 1))
    (hcm : ∀ M : Mat3 ℕ,
      (encMat3Nat M).length ≤ cm * ((encNat M.a00).length + (encNat M.a01).length +
        (encNat M.a02).length + (encNat M.a10).length + (encNat M.a11).length +
        (encNat M.a12).length + (encNat M.a20).length + (encNat M.a21).length +
        (encNat M.a22).length + 1))
    (hcd : ∀ s : DFSState,
      (encDFSState s).length ≤ cd * ((encNat s.path).length + (encMat3Nat s.acc).length + 1))
    (p : ℕ × List FormulaNode) :
    ∃ (N : ℕ) (traj : ℕ → DFSState),
      traj 0 = ⟨0, false, mat3Mod p.1 mat3One⟩ ∧
      (∀ j < N, dfsStepSafe p.1 p.2 (traj j) = some (traj (j + 1))) ∧
      dfsStepSafe p.1 p.2 (traj N) = none ∧
      (traj N).acc.a02 = evalFormulaMod p.1 p.2 ∧
      (∀ j ≤ N, (encDFSState (traj j)).length ≤
        (cd * (12 * cl + 9 * cm + 24)) *
          ((encNat p.1).length + Nat.log2 (encFormula p.2).length + 1)) := by
  rcases p with ⟨m, F⟩
  by_cases hg : 0 < m ∧ isValidPreorderFormulaBool F = true
  · obtain ⟨hm_pos, hFb⟩ := hg
    have hF : IsValidPreorderFormula F := (isValidPreorderFormulaBool_eq_true_iff F).mp hFb
    obtain ⟨N, traj, h0, hst, hstop, hval, hbd⟩ := dfs_eval_correct hF hm_pos
    have hvp : ∀ j ≤ N, ValidPath F (traj j).path := by
      intro j hj
      induction j with
      | zero => rw [h0]; exact validPath_zero F
      | succ j ih =>
        have hprev := ih (by omega)
        exact (dfsStepSafe_eq_of_validPath hF hm_pos hprev).2 _ (hst j (by omega))
    refine ⟨N, traj, h0, fun j hj => ?_, ?_, ?_, fun j hj => ?_⟩
    · rw [(dfsStepSafe_eq_of_validPath hF hm_pos (hvp j (by omega))).1]
      exact hst j hj
    · rw [(dfsStepSafe_eq_of_validPath hF hm_pos (hvp N le_rfl)).1]
      exact hstop
    · have hmodN := (hbd N le_rfl).2
      have hltm : (traj N).acc.a02 < m := by
        have := congrArg Mat3.a02 hmodN
        simp only [mat3Mod_eq] at this
        rw [this]
        exact Nat.mod_lt _ hm_pos
      have : NeZero m := ⟨hm_pos.ne'⟩
      simp only [evalFormulaMod, hm_pos, hFb, and_self, ↓reduceIte]
      rw [← hval, ZMod.val_natCast, Nat.mod_eq_of_lt hltm]
    · obtain ⟨hpath_lt, hmodj⟩ := hbd j hj
      have hpath_pow : (traj j).path < 2 ^ (3 * (4 * Nat.log2 F.length + 1)) := by
        have h68 : 6 ^ (4 * Nat.log2 F.length + 1) ≤ 8 ^ (4 * Nat.log2 F.length + 1) :=
          Nat.pow_le_pow_left (by omega) _
        have h82 : 8 ^ (4 * Nat.log2 F.length + 1) = 2 ^ (3 * (4 * Nat.log2 F.length + 1)) := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
        omega
      have hpath_len : (encNat (traj j).path).length ≤ 12 * Nat.log2 F.length + 3 := by
        have hsz := Nat.size_le.mpr hpath_pow
        simp only [encNat_apply, Nat.size_eq_bits_len] at hsz ⊢
        omega
      have hlogF : Nat.log2 F.length ≤ cl * (Nat.log2 (encFormula F).length + 1) := by
        have h1 : Nat.log2 F.length ≤ (encNat F.length).length := by
          rcases Nat.eq_zero_or_pos F.length with h0' | hpos'
          · simp [h0']
          · have h2 := Nat.log2_self_le hpos'.ne'
            have h3 := Nat.lt_size_self F.length
            have h4 : Nat.log2 F.length < F.length.size := by
              by_contra hge
              have hpow : 2 ^ F.length.size ≤ 2 ^ Nat.log2 F.length :=
                Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
              omega
            simp only [encNat_apply, Nat.size_eq_bits_len]
            omega
        exact h1.trans (hcl F)
      have hle_m : ∀ a : ℕ, a = a % m → (encNat a).length ≤ (encNat m).length :=
        fun a ha => length_encNat_mono (by rw [ha]; exact (Nat.mod_lt _ hm_pos).le)
      have h00 := hle_m _ (congrArg Mat3.a00 hmodj)
      have h01 := hle_m _ (congrArg Mat3.a01 hmodj)
      have h02 := hle_m _ (congrArg Mat3.a02 hmodj)
      have h10 := hle_m _ (congrArg Mat3.a10 hmodj)
      have h11 := hle_m _ (congrArg Mat3.a11 hmodj)
      have h12 := hle_m _ (congrArg Mat3.a12 hmodj)
      have h20 := hle_m _ (congrArg Mat3.a20 hmodj)
      have h21 := hle_m _ (congrArg Mat3.a21 hmodj)
      have h22 := hle_m _ (congrArg Mat3.a22 hmodj)
      have hmat_len : (encMat3Nat (traj j).acc).length ≤ cm * (9 * (encNat m).length + 1) :=
        (hcm (traj j).acc).trans (Nat.mul_le_mul_left cm (by omega))
      have hd_len := hcd (traj j)
      refine hd_len.trans ?_
      set S0 := (encNat m).length + Nat.log2 (encFormula F).length + 1
      have hpath_le : (encNat (traj j).path).length ≤ 12 * cl * S0 + 3 := by
        have h1 : 12 * Nat.log2 F.length ≤ 12 * (cl * (Nat.log2 (encFormula F).length + 1)) :=
          Nat.mul_le_mul_left 12 hlogF
        have h2 : cl * (Nat.log2 (encFormula F).length + 1) ≤ cl * S0 :=
          Nat.mul_le_mul_left cl (by dsimp only [S0]; omega)
        have h3 : 12 * (cl * S0) = 12 * cl * S0 := (Nat.mul_assoc 12 cl S0).symm
        omega
      have hmat_le : (encMat3Nat (traj j).acc).length ≤ 9 * cm * S0 := by
        have h1 : 9 * (encNat m).length + 1 ≤ 9 * S0 := by dsimp only [S0]; omega
        have h2 : cm * (9 * (encNat m).length + 1) ≤ cm * (9 * S0) :=
          Nat.mul_le_mul_left cm h1
        have h3 : cm * (9 * S0) = 9 * cm * S0 := by ring
        omega
      have hstep1 : (encNat (traj j).path).length + (encMat3Nat (traj j).acc).length + 1 ≤
          (12 * cl + 9 * cm + 24) * S0 := by
        have hS0 : 1 ≤ S0 := by dsimp only [S0]; omega
        have h24 : 4 ≤ 24 * S0 := by omega
        have hexp : (12 * cl + 9 * cm + 24) * S0 =
            12 * cl * S0 + 9 * cm * S0 + 24 * S0 := by ring
        omega
      calc cd * ((encNat (traj j).path).length + (encMat3Nat (traj j).acc).length + 1)
          ≤ cd * ((12 * cl + 9 * cm + 24) * S0) := Nat.mul_le_mul_left cd hstep1
        _ = cd * (12 * cl + 9 * cm + 24) * S0 := (Nat.mul_assoc _ _ _).symm
  · refine ⟨0, fun _ => ⟨0, false, mat3Mod m mat3One⟩, rfl, fun _ h => by omega, ?_, ?_, ?_⟩
    · simp [dfsStepSafe_apply, hg]
    · simp [evalFormulaMod, hg, mat3Mod_eq, mat3One_eq]
    · intro j _
      have h1m : (encNat (1 % m)).length ≤ 1 := by
        have : 1 % m ≤ 1 := Nat.mod_le 1 m
        exact (length_encNat_mono this).trans (by simp [encNat_apply])
      have h0m : (encNat (0 % m)).length = 0 := by simp [encNat_apply]
      have hmat : (encMat3Nat (mat3Mod m mat3One)).length ≤ cm * 4 := by
        have := hcm (mat3Mod m mat3One)
        simp only [mat3Mod_eq, mat3One_eq, h0m] at this
        refine this.trans (Nat.mul_le_mul_left cm (by omega))
      have hd_len := hcd ⟨0, false, mat3Mod m mat3One⟩
      have h0p : (encNat 0).length = 0 := rfl
      simp only [h0p] at hd_len
      set S0 := (encNat m).length + Nat.log2 (encFormula F).length + 1
      have hS0 : 1 ≤ S0 := by dsimp only [S0]; omega
      have hstep1 : 0 + (encMat3Nat (mat3Mod m mat3One)).length + 1 ≤
          (12 * cl + 9 * cm + 24) * S0 := by
        have h4cm : cm * 4 ≤ 9 * cm * S0 := by
          have h1 : 4 * cm ≤ 9 * cm := by omega
          have h2 : 9 * cm ≤ 9 * cm * S0 := Nat.le_mul_of_pos_right _ (by omega)
          omega
        have h24 : 1 ≤ 24 * S0 := by omega
        have hexp : (12 * cl + 9 * cm + 24) * S0 =
            12 * cl * S0 + 9 * cm * S0 + 24 * S0 := by ring
        omega
      calc (encDFSState ⟨0, false, mat3Mod m mat3One⟩).length
          ≤ cd * (0 + (encMat3Nat (mat3Mod m mat3One)).length + 1) := hd_len
        _ ≤ cd * ((12 * cl + 9 * cm + 24) * S0) := Nat.mul_le_mul_left cd hstep1
        _ = cd * (12 * cl + 9 * cm + 24) * S0 := (Nat.mul_assoc _ _ _).symm

/-- **Modular arithmetic formula evaluation in deterministic logarithmic space**:
computing `evalFormulaMod m F` uses work space `O(|m| + log |F|)`. -/
theorem formulaEvalMod_inSpace :
    ComputableInSpace (fun p : ℕ × List FormulaNode => evalFormulaMod p.1 p.2)
      (encPair encNat encFormula) encNat
      fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length := by
  let encP := encPair encNat encFormula
  obtain ⟨cl, hcl⟩ := formulaLen_inSpace.length_le
  obtain ⟨cm, hcm⟩ := length_encMat3Nat_le
  obtain ⟨cd, hcd⟩ := length_encDFSState_le
  have hlogP : (fun p : ℕ × List FormulaNode => Nat.log2 (encP p).length) ≼
      fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length :=
    ⟨4, fun p => by have := log2_encPair_le encNat encFormula p; dsimp only [encP]; omega⟩
  have hm : ComputableInSpace (fun p : ℕ × List FormulaNode => p.1) encP encNat
      fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP
      ⟨1, fun _ => by dsimp only; omega⟩
  let h1m := budget_natMod (budget_const 1) hm
  let h0n : ComputableInSpace (fun _ : ℕ × List FormulaNode => 0) encP encNat
      fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length := budget_const 0
  have hinit : ComputableInSpace
      (fun p : ℕ × List FormulaNode => (⟨0, false, mat3Mod p.1 mat3One⟩ : DFSState))
      encP encDFSState fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length :=
    (encDFSState_mk_budget h0n (budget_const false)
      (encMat3Nat_mk_budget h1m h0n h0n h0n h1m h0n h0n h0n h1m)).of_enc_eq fun p => by
        simp [mat3Mod_eq, mat3One_eq]
  choose N traj h0 hst hstop hval hbd using dfs_eval_traj_exists hcl hcm hcd
  have hloop := ComputableInSpace.loopWith
    (S := fun p => (encNat p.1).length + Nat.log2 (encFormula p.2).length)
    traj N hinit dfsStepSafe_inSpace h0 hst hstop
    (B := fun p => (cd * (12 * cl + 9 * cm + 24) + 1) *
      ((encNat p.1).length + Nat.log2 (encFormula p.2).length + 1))
    (fun p j hj => by
      have h1 := hbd p j hj
      set K := cd * (12 * cl + 9 * cm + 24)
      set S0 := (encNat p.1).length + Nat.log2 (encFormula p.2).length + 1
      have hmul : (K + 1) * S0 = K * S0 + S0 := by ring
      dsimp only at h1 ⊢
      omega)
  set K := cd * (12 * cl + 9 * cm + 24) + 1
  refine ((encMat3Nat_a02_budget (encDFSState_acc_budget hloop)).of_enc_eq fun p => ?_).weaken
    ⟨K + 16, fun p => by
      have hlog := log2_encPair_le encNat encFormula p
      set S0 := (encNat p.1).length + Nat.log2 (encFormula p.2).length + 1
      have h1 : (K + 16) * S0 = K * S0 + 16 * S0 := by ring
      change (encNat p.1).length + Nat.log2 (encFormula p.2).length +
          K * S0 + Nat.log2 (encPair encNat encFormula p).length ≤ (K + 16) * S0
      omega⟩
  rw [hval p]

/-! ### Part 4: Theorem 1 — Exact Integer Formula Evaluation in `L` (`main.tex:263-265`) -/

/-- Exact integer arithmetic formula evaluation decision problem (`main.tex:263-265`). -/
@[expose]
def FormulaEvalEq : Set (List FormulaNode × ℤ) :=
  {p | IsValidPreorderFormula p.1 ∧ evalFormula (R := ℤ) p.1 = p.2}

/-- Modular reduction of a binary integer `y : ℤ` modulo `m : ℕ` (`0` when `m = 0`). -/
@[expose]
def intModSmall (m : ℕ) (y : ℤ) : ℕ :=
  if m = 0 then 0 else ((y : ZMod m).val)

private theorem length_encNat_le_two_log2 (n : ℕ) :
    (encNat n).length ≤ 2 * (Nat.log2 n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [encNat_apply]
  · have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have hsz := Nat.size_le.mpr hlt
    simp only [encNat_apply, Nat.size_eq_bits_len] at hsz ⊢
    omega

private theorem intModSmall_eq_natAbs (m : ℕ) (y : ℤ) :
    intModSmall m y =
      if m = 0 then 0
      else if y < 0 then
        let r := y.natAbs % m
        if r = 0 then 0 else m - r
      else y.natAbs % m := by
  unfold intModSmall
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have : NeZero m := ⟨hm⟩
    by_cases hneg : y < 0
    · simp only [hneg, ↓reduceIte]
      have hy : y = -(y.natAbs : ℤ) := by omega
      conv_lhs => rw [hy]
      rw [Int.cast_neg, Int.cast_natCast]
      have hmod_lt : y.natAbs % m < m := Nat.mod_lt _ hm_pos
      have hcast : ((y.natAbs : ZMod m)) = ((y.natAbs % m : ℕ) : ZMod m) := by
        rw [ZMod.natCast_mod]
      rw [hcast]
      by_cases hr : y.natAbs % m = 0
      · simp [hr]
      · simp only [hr, ↓reduceIte]
        have hsub : -((y.natAbs % m : ℕ) : ZMod m) = ((m - y.natAbs % m : ℕ) : ZMod m) := by
          rw [Nat.cast_sub hmod_lt.le, ZMod.natCast_self, zero_sub]
        rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    · simp only [hneg, ↓reduceIte]
      have hy : y = (y.natAbs : ℤ) := by omega
      conv_lhs => rw [hy]
      rw [Int.cast_natCast, ZMod.val_natCast]

private theorem intAbsModSmall_inSpace :
    ComputableInSpace (fun p : ℕ × ℤ => if p.1 = 0 then 0 else p.2.natAbs % p.1)
      (encPair encNat encIntBin) encNat
      fun p => (encNat p.1).length + Nat.log2 (encIntBin p.2).length := by
  have hbits : ComputableInLogSpace (fun p : ℕ × ℤ => encIntBin p.2)
      (encPair encNat encIntBin) encBits :=
    (ComputableInLogSpace.snd encNat encIntBin).encoding_comp
  have hget := bitsGetElem_inSpace hbits
  have hlenY : ComputableInSpace (fun y : ℤ => (encIntBin y).length) encIntBin encNat
      fun y => Nat.log2 (encIntBin y).length :=
    (computableInLogSpace_bitsLength.comp'
      (ComputableInLogSpace.id (encIn := encIntBin)).encoding_comp).inSpace_of_length_log
      ⟨2, fun y => length_encNat_le_two_log2 (encIntBin y).length⟩
  obtain ⟨cl, hcl⟩ := hlenY.length_le
  let step : (ℕ × ℕ) × (ℕ × ℤ) → Option (ℕ × ℕ) := fun q =>
    if 0 < q.1.1 then
      let b := ((encIntBin q.2.2)[q.1.1]?).getD false
      some (q.1.1 - 1, (2 * q.1.2 + if b then 1 else 0) % q.2.1)
    else none
  have hstep : ComputableInSpace step (encPair (encPair encNat encNat) (encPair encNat encIntBin))
      (encOption (encPair encNat encNat))
      fun q => (encPair encNat encNat q.1).length +
        ((encNat q.2.1).length + Nat.log2 (encIntBin q.2.2).length) := by
    have hlogQ : (fun q : (ℕ × ℕ) × (ℕ × ℤ) =>
        Nat.log2 (encPair (encPair encNat encNat) (encPair encNat encIntBin) q).length) ≼
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encIntBin q.2.2).length) :=
      ⟨4, fun q => by
        have h1 := log2_encPair_le (encPair encNat encNat) (encPair encNat encIntBin) q
        have h2 := log2_encPair_le encNat encIntBin q.2
        dsimp only; omega⟩
    have hreg : ComputableInSpace (fun q : (ℕ × ℕ) × (ℕ × ℤ) => q.1)
        (encPair (encPair encNat encNat) (encPair encNat encIntBin)) (encPair encNat encNat)
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encIntBin q.2.2).length) :=
      computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
        ⟨1, fun _ => by dsimp only; omega⟩
    have hrem := fst' hreg
    have hacc := snd' hreg
    have hm : ComputableInSpace (fun q : (ℕ × ℕ) × (ℕ × ℤ) => q.2.1)
        (encPair (encPair encNat encNat) (encPair encNat encIntBin)) encNat
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encIntBin q.2.2).length) :=
      computableInLogSpace_to_inSpace
        ((ComputableInLogSpace.fst encNat encIntBin).comp' (ComputableInLogSpace.snd _ _)) hlogQ
        ⟨1, fun _ => by dsimp only; omega⟩
    have hbitOpt : ComputableInSpace (fun q : (ℕ × ℕ) × (ℕ × ℤ) => (encIntBin q.2.2)[q.1.1]?)
        (encPair (encPair encNat encNat) (encPair encNat encIntBin)) (encOption encBool)
        fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encIntBin q.2.2).length) :=
      (ComputableInSpace.bindWith
        (Sg := fun q => (encPair encNat encNat q.1).length +
          ((encNat q.2.1).length + Nat.log2 (encIntBin q.2.2).length)) hrem
        ((hget.comp_logSpace_context
          (f := fun r : ℕ × ((ℕ × ℕ) × (ℕ × ℤ)) => (r.1, r.2.2))
          (S := fun q => 4 * ((encPair encNat encNat q.1).length +
            ((encNat q.2.1).length + Nat.log2 (encIntBin q.2.2).length)) + 4)
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            ((ComputableInLogSpace.snd _ _).comp' (ComputableInLogSpace.snd _ _)))
          ⟨1, fun r => by
            have h2 := log2_encPair_le encNat encIntBin r.2.2
            dsimp only; omega⟩
          (fun q => by
            have h1 := log2_encPair_le (encPair encNat encNat) (encPair encNat encIntBin) q
            have h2 := log2_encPair_le encNat encIntBin q.2
            omega)).weaken ⟨5, fun _ => by dsimp only; omega⟩)).weaken
        ⟨12, fun q => by
          have h1 := log2_encPair_le (encPair encNat encNat) (encPair encNat encIntBin) q
          have h2 := log2_encPair_le encNat encIntBin q.2
          dsimp only; omega⟩
    have hbit := budget_optionGetD false hbitOpt
    have hnextAcc := budget_natMod
      (budget_natAdd (budget_natMul (budget_const 2) hacc)
        (budget_ite hbit (budget_const 1) (budget_const 0))) hm
    refine (budget_ite (budget_natLt (budget_const 0) hrem)
      (budget_optionSome (budget_prod (budget_natPred hrem) hnextAcc))
      (budget_const none)).of_enc_eq fun q => by
      by_cases h : 0 < q.1.1 <;> simp [step, h]
  have hinit : ComputableInSpace
      (fun p : ℕ × ℤ => if p.1 = 0 then (0, 0) else ((encIntBin p.2).length - 1, 0))
      (encPair encNat encIntBin) (encPair encNat encNat)
      fun p => (encNat p.1).length + Nat.log2 (encIntBin p.2).length := by
    have hlogP : (fun p : ℕ × ℤ => Nat.log2 (encPair encNat encIntBin p).length) ≼
        fun p => (encNat p.1).length + Nat.log2 (encIntBin p.2).length :=
      ⟨4, fun p => by have := log2_encPair_le encNat encIntBin p; dsimp only; omega⟩
    have hm : ComputableInSpace (fun p : ℕ × ℤ => p.1) (encPair encNat encIntBin) encNat
        fun p => (encNat p.1).length + Nat.log2 (encIntBin p.2).length :=
      computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP
        ⟨1, fun _ => by dsimp only; omega⟩
    have hlen : ComputableInSpace (fun p : ℕ × ℤ => (encIntBin p.2).length)
        (encPair encNat encIntBin) encNat
        fun p => (encNat p.1).length + Nat.log2 (encIntBin p.2).length :=
      computableInLogSpace_to_inSpace
        (hlenY.computableInLogSpace.comp' (ComputableInLogSpace.snd _ _)) hlogP
        ⟨cl, fun p => by have := hcl p.2; dsimp only; nlinarith⟩
    exact (budget_ite (budget_natEq hm (budget_const 0))
      (budget_const (encB := encPair encNat encNat) (0, 0))
      (budget_prod (budget_natPred hlen) (budget_const 0))).of_enc_eq
      fun p => by by_cases h : p.1 = 0 <;> simp [h]
  let nsteps (p : ℕ × ℤ) : ℕ := if p.1 = 0 then 0 else p.2.natAbs.bits.length
  let traj (p : ℕ × ℤ) (j : ℕ) : ℕ × ℕ :=
    if p.1 = 0 then (0, 0)
    else (p.2.natAbs.bits.length - j,
      ofBits (p.2.natAbs.bits.drop (p.2.natAbs.bits.length - j)) % p.1)
  have hloop := ComputableInSpace.loopWith
    (S := fun p => (encNat p.1).length + Nat.log2 (encIntBin p.2).length)
    traj nsteps hinit hstep
    (fun p => by
      dsimp only [traj]
      by_cases h : p.1 = 0
      · simp [h]
      · simp [h, encIntBin_apply, ofBits_nil])
    (fun p j hj => by
      dsimp only [nsteps, traj, step] at hj ⊢
      by_cases h : p.1 = 0
      · simp [h] at hj
      · simp only [h, ↓reduceIte] at hj ⊢
        have hpos : 0 < p.2.natAbs.bits.length - j := by omega
        have hlt : p.2.natAbs.bits.length - j - 1 < p.2.natAbs.bits.length := by omega
        have hsub : p.2.natAbs.bits.length - (j + 1) = p.2.natAbs.bits.length - j - 1 := by omega
        have hget_eq : (encIntBin p.2)[p.2.natAbs.bits.length - j]? =
            some p.2.natAbs.bits[p.2.natAbs.bits.length - j - 1] := by
          rw [encIntBin_apply]
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          conv_lhs => rw [hk, List.getElem?_cons_succ]
          have hkeq : k = p.2.natAbs.bits.length - j - 1 := by omega
          simp [hkeq, List.getElem?_eq_getElem hlt]
        simp only [hpos, ↓reduceIte, hget_eq, Option.getD_some,
          Option.some.injEq, Prod.mk.injEq, hsub, true_and]
        have hdrop : ofBits (p.2.natAbs.bits.drop (p.2.natAbs.bits.length - j - 1)) =
            2 * ofBits (p.2.natAbs.bits.drop (p.2.natAbs.bits.length - j)) +
              if p.2.natAbs.bits[p.2.natAbs.bits.length - j - 1] then 1 else 0 := by
          rw [List.drop_eq_getElem_cons hlt,
            show p.2.natAbs.bits.length - j - 1 + 1 = p.2.natAbs.bits.length - j by omega,
            ofBits_cons]
        rw [hdrop, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod])
    (fun p => by
      dsimp only [nsteps, traj, step]
      by_cases h : p.1 = 0 <;> simp [h])
    (B := fun p => (2 * cl + 8) * ((encNat p.1).length + Nat.log2 (encIntBin p.2).length + 1))
    (fun p j hj => by
      dsimp only [nsteps, traj] at hj ⊢
      by_cases h : p.1 = 0
      · simp only [h, ↓reduceIte, length_encPair]
        have h0 : (encNat 0).length = 0 := rfl
        rw [h0]; nlinarith
      · simp only [h, ↓reduceIte, length_encPair]
        have h1 : (encNat (p.2.natAbs.bits.length - j)).length ≤
            (encNat (encIntBin p.2).length).length := by
          refine length_encNat_mono ?_
          simp only [encIntBin_apply, List.length_cons]; omega
        have h2 := hcl p.2
        have h3 : (encNat (ofBits (p.2.natAbs.bits.drop (p.2.natAbs.bits.length - j)) % p.1)).length
            ≤ (encNat p.1).length :=
          length_encNat_mono (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).le
        nlinarith)
  refine ((snd' hloop).of_enc_eq fun p => ?_).weaken ⟨2 * cl + 16, fun p => by
    have hlog := log2_encPair_le encNat encIntBin p
    dsimp only; nlinarith⟩
  dsimp only [traj, nsteps]
  by_cases h : p.1 = 0
  · simp [h]
  · simp [h, ofBits_bits]

/-- Computing `intModSmall m y` uses space `O(|m| + log |y|)`. -/
theorem intModSmall_inSpace :
    ComputableInSpace (fun p : ℕ × ℤ => intModSmall p.1 p.2)
      (encPair encNat encIntBin) encNat
      fun p => (encNat p.1).length + Nat.log2 (encIntBin p.2).length := by
  have hlogP : (fun p : ℕ × ℤ => Nat.log2 (encPair encNat encIntBin p).length) ≼
      fun p => (encNat p.1).length + Nat.log2 (encIntBin p.2).length :=
    ⟨4, fun p => by have := log2_encPair_le encNat encIntBin p; dsimp only; omega⟩
  have hm : ComputableInSpace (fun p : ℕ × ℤ => p.1) (encPair encNat encIntBin) encNat
      fun p => (encNat p.1).length + Nat.log2 (encIntBin p.2).length :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogP
      ⟨1, fun _ => by dsimp only; omega⟩
  have hsignGet := bitsGetElem_inSpace
    ((ComputableInLogSpace.snd encNat encIntBin).encoding_comp)
  have hsignOpt : ComputableInSpace (fun p : ℕ × ℤ => (encIntBin p.2)[0]?)
      (encPair encNat encIntBin) (encOption encBool)
      fun p => (encNat p.1).length + Nat.log2 (encIntBin p.2).length :=
    (ComputableInSpace.bindWith
      (Sg := fun p => (encNat p.1).length + Nat.log2 (encIntBin p.2).length)
      (budget_const (Bs := fun p => (encNat p.1).length + Nat.log2 (encIntBin p.2).length) 0)
      (hsignGet.weaken ⟨4, fun r => by
        have := log2_encPair_le encNat encIntBin r.2
        dsimp only; omega⟩)).weaken
      ⟨6, fun p => by have := log2_encPair_le encNat encIntBin p; dsimp only; omega⟩
  have hsign := budget_optionGetD false hsignOpt
  have hr := intAbsModSmall_inSpace
  refine (budget_ite (budget_natEq hm (budget_const 0)) (budget_const 0)
    (budget_ite hsign
      (budget_ite (budget_natEq hr (budget_const 0)) (budget_const 0) (budget_natSub hm hr))
      hr)).of_enc_eq fun p => ?_
  rw [intModSmall_eq_natAbs]
  have hsign_eq : ((encIntBin p.2)[0]?).getD false = decide (p.2 < 0) := by
    simp [encIntBin_apply]
  rw [hsign_eq]
  by_cases hm0 : p.1 = 0
  · simp [hm0]
  · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hneg : p.2 < 0
    · simp only [hneg, decide_true, ↓reduceIte]
      by_cases hr0 : p.2.natAbs % p.1 = 0 <;> simp [hr0]
    · simp [hneg]

private theorem length_le_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, List.length_cons, length_frame]
    omega

private theorem elem_length_le_encList {α : Type} (enc : α ↪ List Bool) (l : List α) {u : ℕ}
    (hu : u < l.length) : (enc l[u]).length ≤ (encList enc l).length := by
  induction l generalizing u with
  | nil => simp at hu
  | cons a l ih =>
    cases u with
    | zero =>
      simp only [List.getElem_cons_zero, encList_cons, List.length_append, length_frame]
      omega
    | succ u =>
      simp only [List.getElem_cons_succ, encList_cons, List.length_append]
      have := ih (by simp at hu; omega)
      omega

private theorem evalFormula_diff_lt_primorial {F : List FormulaNode} {y : ℤ}
    (hF : IsValidPreorderFormula F) :
    let L := (encPair encFormula encIntBin (F, y)).length
    let P := 4 * (L * (L + 2) + 2) + 160000
    (evalFormula (R := ℤ) F - y).natAbs < primorial P := by
  intro L P
  have hFL : (encFormula F).length ≤ L := by
    dsimp only [L]; simp only [length_encPair]; omega
  have hYL : (encIntBin y).length ≤ L := by
    dsimp only [L]; simp only [length_encPair]; omega
  have hlenF : F.length ≤ L := (length_le_encList encFormulaNode F).trans hFL
  have hleaf : ∀ u (hu : u < F.length), F[u].val ≤ 2 ^ L := by
    intro u hu
    have h1 : (encNat F[u].val).length ≤ (encFormulaNode F[u]).length :=
      encFormulaNode_val_length_le F[u]
    have h2 : (encFormulaNode F[u]).length ≤ (encFormula F).length :=
      elem_length_le_encList encFormulaNode F hu
    have h3 : F[u].val.size ≤ L := by
      have : (encNat F[u].val).length = F[u].val.size := by
        simp [encNat_apply, Nat.size_eq_bits_len]
      omega
    exact (Nat.lt_size_self F[u].val).le.trans (Nat.pow_le_pow_right (by omega) h3)
  have heval := abs_evalFormula_le hF hleaf
  have hbase : ((2 ^ L : ℕ) : ℤ) + 2 ≤ (2 : ℤ) ^ (L + 2) := by
    have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ L := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℤ) ^ (L + 2) = 4 * (2 : ℤ) ^ L := by rw [pow_add]; ring
    push_cast; linarith
  have heval2 : |evalFormula (R := ℤ) F| ≤ (2 : ℤ) ^ (L * (L + 2)) := by
    calc |evalFormula (R := ℤ) F|
        ≤ (((2 ^ L : ℕ) : ℤ) + 2) ^ F.length := heval
      _ ≤ ((2 : ℤ) ^ (L + 2)) ^ F.length := pow_le_pow_left₀ (by positivity) hbase _
      _ = (2 : ℤ) ^ ((L + 2) * F.length) := by rw [← pow_mul]
      _ ≤ (2 : ℤ) ^ (L * (L + 2)) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          rw [Nat.mul_comm (L + 2)]
          exact Nat.mul_le_mul_right (L + 2) hlenF
  have hy_bd : |y| ≤ (2 : ℤ) ^ L := by
    have hsz : y.natAbs.size ≤ L := by
      rw [length_encIntBin] at hYL; omega
    have hlt : y.natAbs < 2 ^ L := (Nat.lt_size_self y.natAbs).trans_le
      (Nat.pow_le_pow_right (by omega) hsz)
    have hcast : (y.natAbs : ℤ) ≤ (2 : ℤ) ^ L := by exact_mod_cast hlt.le
    rw [Int.abs_eq_natAbs]
    exact hcast
  have hdiff : |evalFormula (R := ℤ) F - y| < (2 : ℤ) ^ (L * (L + 2) + 2) := by
    have h1 : (2 : ℤ) ^ L ≤ (2 : ℤ) ^ (L * (L + 2)) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have h2 : (2 : ℤ) ^ (L * (L + 2) + 2) = 4 * (2 : ℤ) ^ (L * (L + 2)) := by
      rw [pow_add]; ring
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (L * (L + 2)) := by positivity
    calc |evalFormula (R := ℤ) F - y|
        ≤ |evalFormula (R := ℤ) F| + |y| := abs_sub _ _
      _ ≤ (2 : ℤ) ^ (L * (L + 2)) + (2 : ℤ) ^ L := add_le_add heval2 hy_bd
      _ < (2 : ℤ) ^ (L * (L + 2) + 2) := by linarith
  have hnat : (evalFormula (R := ℤ) F - y).natAbs < 2 ^ (L * (L + 2) + 2) := by
    have hdiff' : ((evalFormula (R := ℤ) F - y).natAbs : ℤ) < (2 : ℤ) ^ (L * (L + 2) + 2) := by
      rwa [Int.abs_eq_natAbs] at hdiff
    exact_mod_cast hdiff'
  exact hnat.trans (two_pow_lt_primorial (L * (L + 2) + 2))

/-- **Theorem 1 (`[BCGR92, HAB]`, `main.tex:263-265`)**:
Evaluating an integer arithmetic formula (encoded in preorder) against a binary target integer
belongs to deterministic logarithmic space `Cslib.Complexity.L`. -/
theorem formulaEvalEq_mem_L :
    FormulaEvalEq ∈ Cslib.Complexity.L (encPair encFormula encIntBin) := by
  let encP := encPair encFormula encIntBin
  let Pbound (p : List FormulaNode × ℤ) : ℕ :=
    let L := (encP p).length
    4 * (L * (L + 2) + 2) + 160000
  let decideEval (p : List FormulaNode × ℤ) : Bool :=
    isValidPreorderFormulaBool p.1 &&
    !(List.range (Pbound p + 1)).any fun m =>
      PrimeSearch.isPrime m && decide (evalFormulaMod m p.1 ≠ intModSmall m p.2)
  refine ⟨decideEval, ?_, fun ⟨F, y⟩ => ?_⟩
  · -- Prove `decideEval` is computable in logarithmic space
    have hL : ComputableInSpace (fun p : List FormulaNode × ℤ => (encP p).length) encP encNat
        fun p => Nat.log2 (encP p).length :=
      (computableInLogSpace_bitsLength.comp'
        (ComputableInLogSpace.id (encIn := encP)).encoding_comp).inSpace_of_length_log
        ⟨2, fun p => length_encNat_le_two_log2 (encP p).length⟩
    have hP1 : ComputableInSpace (fun p : List FormulaNode × ℤ => Pbound p + 1) encP encNat
        fun p => Nat.log2 (encP p).length :=
      budget_natSucc (budget_natAdd
        (budget_natMul (budget_const 4)
          (budget_natAdd (budget_natMul hL (budget_natAdd hL (budget_const 2))) (budget_const 2)))
        (budget_const 160000))
    have hbad : ComputableInSpace
        (fun q : ℕ × (List FormulaNode × ℤ) =>
          PrimeSearch.isPrime q.1 && decide (evalFormulaMod q.1 q.2.1 ≠ intModSmall q.1 q.2.2))
        (encPair encNat encP) encBool
        fun q => (encNat q.1).length + Nat.log2 (encP q.2).length := by
      have hlogQ : (fun q : ℕ × (List FormulaNode × ℤ) =>
          Nat.log2 (encPair encNat encP q).length) ≼
          fun q => (encNat q.1).length + Nat.log2 (encP q.2).length :=
        ⟨4, fun q => by have := log2_encPair_le encNat encP q; dsimp only; omega⟩
      have hm : ComputableInSpace (fun q : ℕ × (List FormulaNode × ℤ) => q.1)
          (encPair encNat encP) encNat
          fun q => (encNat q.1).length + Nat.log2 (encP q.2).length :=
        computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
          ⟨1, fun _ => by dsimp only; omega⟩
      have hprime := budget_comp_linear PrimeSearch.isPrime_inSpace hm
      have hlhs : ComputableInSpace
          (fun q : ℕ × (List FormulaNode × ℤ) => evalFormulaMod q.1 q.2.1)
          (encPair encNat encP) encNat
          fun q => (encNat q.1).length + Nat.log2 (encP q.2).length :=
        (formulaEvalMod_inSpace.comp_logSpace_context
          (f := fun q : ℕ × (List FormulaNode × ℤ) => (q.1, q.2.1))
          (S := fun p => Nat.log2 (encP p).length)
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            ((ComputableInLogSpace.fst encFormula encIntBin).comp' (ComputableInLogSpace.snd _ _)))
          ⟨1, fun q => by
            have hle : (encFormula q.2.1).length ≤ (encP q.2).length := by
              dsimp only [encP]; simp only [length_encPair]; omega
            have := nat_log2_mono hle
            dsimp only; omega⟩
          (fun _ => le_rfl)).weaken ⟨2, fun _ => by dsimp only; omega⟩
      have hrhs : ComputableInSpace
          (fun q : ℕ × (List FormulaNode × ℤ) => intModSmall q.1 q.2.2)
          (encPair encNat encP) encNat
          fun q => (encNat q.1).length + Nat.log2 (encP q.2).length :=
        (intModSmall_inSpace.comp_logSpace_context
          (f := fun q : ℕ × (List FormulaNode × ℤ) => (q.1, q.2.2))
          (S := fun p => Nat.log2 (encP p).length)
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            ((ComputableInLogSpace.snd encFormula encIntBin).comp' (ComputableInLogSpace.snd _ _)))
          ⟨1, fun q => by
            have hle : (encIntBin q.2.2).length ≤ (encP q.2).length := by
              dsimp only [encP]; simp only [length_encPair]; omega
            have := nat_log2_mono hle
            dsimp only; omega⟩
          (fun _ => le_rfl)).weaken ⟨2, fun _ => by dsimp only; omega⟩
      have hne := budget_finite (encC := encBool) Bool.not (budget_natEq hlhs hrhs)
      refine (budget_boolAnd hprime hne).of_enc_eq fun q => ?_
      by_cases h : evalFormulaMod q.1 q.2.1 = intModSmall q.1 q.2.2 <;> simp [h]
    have hany : ComputableInSpace
        (fun p : List FormulaNode × ℤ =>
          (List.range (Pbound p + 1)).any fun m =>
            PrimeSearch.isPrime m && decide (evalFormulaMod m p.1 ≠ intModSmall m p.2))
        encP encBool fun p => Nat.log2 (encP p).length :=
      (ComputableInSpace.anyWith hP1 hbad).weaken ⟨2, fun _ => by dsimp only; omega⟩
    have hvalid : ComputableInSpace
        (fun p : List FormulaNode × ℤ => isValidPreorderFormulaBool p.1)
        encP encBool fun p => Nat.log2 (encP p).length :=
      computableInLogSpace_to_inSpace
        (isValidPreorderFormulaBool_inSpace.computableInLogSpace.comp'
          (ComputableInLogSpace.fst encFormula encIntBin))
        ⟨1, fun _ => by dsimp only; omega⟩ ⟨1, fun _ => by simp⟩
    exact ((budget_boolAnd hvalid (budget_finite (encC := encBool) Bool.not hany)).of_enc_eq
      fun _ => rfl).computableInLogSpace
  · -- Prove exact correctness of `decideEval` via Chinese Remaindering
    simp only [FormulaEvalEq, Set.mem_ofPred_eq, decideEval, Bool.and_eq_true,
      isValidPreorderFormulaBool_eq_true_iff, Bool.not_eq_true', List.any_eq_false,
      List.mem_range, PrimeSearch.isPrime_eq]
    constructor
    · rintro ⟨hF, heq⟩
      refine ⟨hF, fun m hm hbad => ?_⟩
      obtain ⟨hp_d, hne_d⟩ := hbad
      have hp : m.Prime := of_decide_eq_true hp_d
      have hne : evalFormulaMod m F ≠ intModSmall m y := of_decide_eq_true hne_d
      have hmpos : 0 < m := hp.pos
      have hFb : isValidPreorderFormulaBool F = true :=
        (isValidPreorderFormulaBool_eq_true_iff F).mpr hF
      apply hne
      simp only [evalFormulaMod, intModSmall, hmpos, hmpos.ne', hFb, and_self, ↓reduceIte]
      rw [← evalFormula_cast_zmod F m, heq]
    · rintro ⟨hF, hall⟩
      refine ⟨hF, ?_⟩
      have hFb : isValidPreorderFormulaBool F = true :=
        (isValidPreorderFormulaBool_eq_true_iff F).mpr hF
      have hbd : (evalFormula (R := ℤ) F - y).natAbs < primorial (Pbound (F, y)) :=
        evalFormula_diff_lt_primorial hF
      have hzero : (evalFormula (R := ℤ) F - y).natAbs = 0 := by
        refine eq_of_mod_primes_eq hbd (primorial_pos _) fun p hp hprime => ?_
        have heq_val : evalFormulaMod p F = intModSmall p y := by
          by_contra hne
          exact hall p (Nat.lt_succ_of_le hp) ⟨decide_eq_true hprime, decide_eq_true hne⟩
        have hppos : 0 < p := hprime.pos
        have : NeZero p := ⟨hppos.ne'⟩
        simp only [evalFormulaMod, intModSmall, hppos, hppos.ne', hFb, and_self, ↓reduceIte]
          at heq_val
        have hzmod : (evalFormula (R := ℤ) F : ZMod p) = (y : ZMod p) := by
          rw [evalFormula_cast_zmod F p]
          exact ZMod.val_injective p heq_val
        have hsub0 : ((evalFormula (R := ℤ) F - y : ℤ) : ZMod p) = 0 := by
          push_cast; exact sub_eq_zero.mpr hzmod
        have hdvd : (p : ℤ) ∣ (evalFormula (R := ℤ) F - y) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0
        have hdvdN : p ∣ (evalFormula (R := ℤ) F - y).natAbs :=
          Int.natCast_dvd.mp hdvd
        simp [Nat.mod_eq_zero_of_dvd hdvdN]
      omega

/-- Exact correspondence between `Cslib.Circuits.Formula (arithSignature ℤ)` evaluation and
`FormulaEvalEq` via `cslibFormulaToPreorder`. -/
theorem cslibFormula_eval_iff_mem_formulaEvalEq {n : ℕ} (x : Fin n → ℤ)
    (φ : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℤ) n) (y : ℤ) :
    (cslibFormulaToPreorder 0 x φ, y) ∈ FormulaEvalEq ↔
      φ.eval (Cslib.Circuits.arithInterpretation ℤ) x = y := by
  obtain ⟨hval, heval⟩ := cslibFormulaToPreorder_valid_and_eval x φ
  simp [FormulaEvalEq, hval, heval]

/-- Non-vacuity witness for `FormulaEvalEq`: the nontrivial formula `(2 + 3) * (7 - 4)` evaluates
to `15`. -/
theorem formulaEvalEq_witness :
    ([⟨3, 7, 4, 0⟩, ⟨1, 3, 3, 0⟩, ⟨0, 1, 0, 2⟩, ⟨0, 1, 0, 3⟩,
      ⟨2, 3, 6, 0⟩, ⟨0, 1, 0, 7⟩, ⟨0, 1, 0, 4⟩], (15 : ℤ)) ∈ FormulaEvalEq := by
  let F : List FormulaNode :=
    [⟨3, 7, 4, 0⟩, ⟨1, 3, 3, 0⟩, ⟨0, 1, 0, 2⟩, ⟨0, 1, 0, 3⟩,
     ⟨2, 3, 6, 0⟩, ⟨0, 1, 0, 7⟩, ⟨0, 1, 0, 4⟩]
  have hF : IsValidPreorderFormula F := by
    rw [← isValidPreorderFormulaBool_eq_true_iff]
    decide
  refine ⟨hF, ?_⟩
  change evalSeg (R := ℤ) F 0 none 0 = 15
  rw [evalSeg_unfold]; simp only [F, List.length_cons, List.length_nil, reduceCtorEq, ↓reduceIte,
    Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
  rw [evalSeg_unfold]; simp only [List.length_cons, List.length_nil, reduceCtorEq, ↓reduceIte,
    List.getElem_cons_succ, List.getElem_cons_zero]
  rw [evalSeg_unfold]; simp only [List.length_cons, List.length_nil, reduceCtorEq, ↓reduceIte,
    List.getElem_cons_succ, List.getElem_cons_zero]
  rw [evalSeg_unfold]; simp only [List.length_cons, List.length_nil, reduceCtorEq, ↓reduceIte,
    List.getElem_cons_succ, List.getElem_cons_zero]
  rw [evalSeg_unfold]; simp only [List.length_cons, List.length_nil, reduceCtorEq, ↓reduceIte,
    List.getElem_cons_succ, List.getElem_cons_zero]
  rw [evalSeg_unfold]; simp only [List.length_cons, List.length_nil, reduceCtorEq, ↓reduceIte,
    List.getElem_cons_succ, List.getElem_cons_zero]
  rw [evalSeg_unfold]; simp only [List.length_cons, List.length_nil, reduceCtorEq, ↓reduceIte,
    List.getElem_cons_succ, List.getElem_cons_zero]
  norm_num

end Papers.arxiv_2408_10338
