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

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.Code
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2403_02543.AffineCubeInterpPoly
public import Papers.arxiv_2403_02543.AffineCubeRREF
public import Papers.arxiv_2403_02543.Defs
public import Papers.arxiv_2403_02543.PDQMACompiler
public import Papers.arxiv_2403_02543.PDQMAFiber
public import Papers.arxiv_2403_02543.PDQMAProtocol

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.FiniteFieldInterp
import Papers.arxiv_2403_02543.PCPOuterCodec
import Papers.arxiv_2403_02543.ReversibleClean

/-!
# Phase-1 Branch Decomposition and Table-Equivalence Core for `NEXP ⊆ PDQMA`

This module provides the witness bit-encoding `encZY`, query bit-width bound, table reconstruction
specification (`pdqmaBuildTable_spec`), shared punctured-table equivalence with `FiberConsGood`,
and the explicit Phase-1 branch decomposition for the `PDQPVerifier` used in `NEXP ⊆ PDQMA`.

## Main definitions

* `Papers.arxiv_2403_02543.encZY`: fixed-width binary encoding of `(z, y) ∈ F^NN × F`.
* `Papers.arxiv_2403_02543.pdqmaLowerVerifier`: the P-uniform `PDQPVerifier` for a 2-query PCP.
* `Papers.arxiv_2403_02543.pdqmaPostState`, `pdqmaBranchVec`: exact Phase-1 post-measurement
  branch vectors.

## Main results

* `Papers.arxiv_2403_02543.exists_query_bitwidth_bound`: polynomial query bit-width bound `N ≥ 6`.
* `Papers.arxiv_2403_02543.pdqmaBuildTable_spec`: exact correspondence between `pdqmaBuildTable`
  and `ZMod p` fiber hit counts.
* `Papers.arxiv_2403_02543.table_agree_fiberConsGood_iff`: exact equivalence between the
  nat-level Phase-2 verification checks and `FiberConsGood`.
* `Papers.arxiv_2403_02543.pdqmaLower_acceptProb_eq`: exact branch-sum decomposition of
  `(pdqmaLowerVerifier ...).acceptProb`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Complexity Cslib.Quantum Turing.MultiTapeTM ComputableInPolyTime
open Finset Real
open scoped BigOperators

/-! ### Part 1: Basic Helpers (`R(π/8)^4`, Branch Scaling, Polynomial Query Bound) -/

theorem evalUnitary_four_rotPi8_ket {m w : ℕ} (hw : w < m) {X : Fin m → Bool}
    (hX : X ⟨w, hw⟩ = false) :
    evalUnitary m (List.replicate 4 (.rotPi8 w)) (ket X) =
      ket (Function.update X ⟨w, hw⟩ true) := by
  rw [evalUnitary_replicate_rotPi8, Nat.cast_ofNat, show (4 : ℝ) * (π / 8) = π / 2 by ring,
    applySingleGate_rotGate_ket hw (π / 2) X, Real.cos_pi_div_two, Real.sin_pi_div_two, hX]
  simp

theorem branchAcceptWeight_smul {m q : ℕ} (A : List Bool × List (List Bool) → Bool)
    (x : List Bool) (c : ℂ) (ψ : Qubits m) :
    branchAcceptWeight (q := q) A x (c • ψ) = ‖c‖ ^ 2 * branchAcceptWeight (q := q) A x ψ := by
  rw [branchAcceptWeight_eq, branchAcceptWeight_eq]
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hψ : ψ = 0
    · subst hψ; simp
    · have hcψ0 : ‖c • ψ‖ ≠ 0 := norm_ne_zero_iff.mpr (smul_ne_zero hc hψ)
      have hψ0 : ‖ψ‖ ≠ 0 := norm_ne_zero_iff.mpr hψ
      have hc0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcψ0),
        ite_eq_right_of_eq_false _ _ (eq_false hψ0), norm_smul, mul_pow, mul_assoc]
      congr 2
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow]
      exact mul_div_mul_left _ _ (pow_ne_zero 2 hc0)

private theorem poly_eval_le_coeff_sum (p : Polynomial ℕ) (m : ℕ) :
    p.eval m ≤ (p.sum fun _ c => c) * (m + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkd : k ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
  have hpow : m ^ k ≤ (m + 1) ^ p.natDegree :=
    (Nat.pow_le_pow_left (Nat.le_succ m) k).trans (Nat.pow_le_pow_right (Nat.succ_pos m) hkd)
  exact Nat.mul_le_mul_left _ hpow

theorem exists_query_bitwidth_bound {K : ℕ} (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (hV : V_pcp.PolyTime encBits (encFin K)) {C : ℕ → ℕ}
    (hC_pt : ComputableInPolyTime C encUnary encUnary)
    (hC_ge : ∀ x, V_pcp.coins x ≤ C x.length) :
    ∃ N : ℕ → ℕ, ComputableInPolyTime N encUnary encUnary ∧
      (∀ n, 6 ≤ N n) ∧
      (∀ x ρ, ρ.length = V_pcp.coins x → ∀ q ∈ V_pcp.queries (x, ρ), q < 2 ^ N x.length) := by
  obtain ⟨pQ, hpQ⟩ := hV.queries.polyBounded_length.exists_polynomial
  let kQ := pQ.sum fun _ c => c
  let dQ := pQ.natDegree
  let N (n : ℕ) : ℕ := kQ * (2 * n + 2 + C n) ^ dQ + 6
  have hN_pt : ComputableInPolyTime N encUnary encUnary :=
    unary_add' (unary_mul' (const kQ)
      ((unary_pow dQ).comp (unary_add' (unary_add' (unary_mul' (const 2) id') (const 2)) hC_pt)))
      (const 6)
  refine ⟨N, hN_pt, fun n => by dsimp only [N]; omega, fun x ρ hρ q hq => ?_⟩
  have hlen_enc : q.size ≤ (encList encNat (V_pcp.queries (x, ρ))).length := by
    have hq_size : (encNat q).length = q.size := by
      simp [encNat_apply, Nat.size_eq_bits_len]
    have hmem : (encNat q).length ≤
        ((V_pcp.queries (x, ρ)).map fun a => (encNat a).length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hq)
    exact (hq_size ▸ hmem).trans (sum_length_le_length_encList encNat _)
  have hpair_le : (encPair encBits encBits (x, ρ)).length ≤ 2 * x.length + 1 + C x.length := by
    rw [length_encPair]
    simp only [encBits_apply, hρ]
    have := hC_ge x
    omega
  have hpQ_le : (encList encNat (V_pcp.queries (x, ρ))).length ≤ N x.length := by
    calc (encList encNat (V_pcp.queries (x, ρ))).length
        ≤ pQ.eval (encPair encBits encBits (x, ρ)).length := hpQ (x, ρ)
      _ ≤ kQ * ((encPair encBits encBits (x, ρ)).length + 1) ^ dQ := poly_eval_le_coeff_sum pQ _
      _ ≤ kQ * (2 * x.length + 2 + C x.length) ^ dQ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ N x.length := Nat.le_add_right _ _
  exact (Nat.lt_size_self q).trans_le (Nat.pow_le_pow_right (by norm_num) (hlen_enc.trans hpQ_le))

/-! ### Part 2: Encoding `(z, y) ∈ F^NN × F` into Witness Bitstrings -/

/-- Bitstring encoding of `(z, y) ∈ (ZMod p)^NN × ZMod p` as `(NN + 1) * b` bits. -/
@[expose] def encZYBits (p b NN : ℕ) (z : Fin NN → ZMod p) (y : ZMod p) : List Bool :=
  packNatList p b (List.ofFn fun i => (z i).val) ++ binaryWord b y.val

theorem encZYBits_eq (p b NN : ℕ) (z : Fin NN → ZMod p) (y : ZMod p) :
    encZYBits p b NN z y = packNatList p b (List.ofFn fun i => (z i).val) ++ binaryWord b y.val :=
  rfl

theorem length_encZYBits {p b NN : ℕ} [Fact p.Prime] (hb : p < 2 ^ b)
    (z : Fin NN → ZMod p) (y : ZMod p) :
    (encZYBits p b NN z y).length = (NN + 1) * b := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold encZYBits
  rw [List.length_append, length_packNatList hp hb, List.length_ofFn,
    length_binaryWord (y.val_lt.trans hb)]; ring

/-- Fixed-width bit-vector encoding of `(z, y) ∈ (ZMod p)^NN × ZMod p`. -/
@[expose] def encZY {p b NN : ℕ} (_hb : p < 2 ^ b)
    (z : Fin NN → ZMod p) (y : ZMod p) : Fin ((NN + 1) * b) → Bool :=
  fun i => (encZYBits p b NN z y).getD i.val false

theorem ofFn_encZY {p b NN : ℕ} [Fact p.Prime] (hb : p < 2 ^ b)
    (z : Fin NN → ZMod p) (y : ZMod p) :
    List.ofFn (encZY hb z y) = encZYBits p b NN z y := by
  have hlen := length_encZYBits hb z y
  apply List.ext_getElem (by simp [hlen])
  intro i hi _
  simp only [List.length_ofFn] at hi
  simp only [List.getElem_ofFn, encZY]
  exact List.getD_eq_getElem _ _ (by omega)

theorem encZY_injective {p b NN : ℕ} [Fact p.Prime] (hb : p < 2 ^ b) :
    Function.Injective (fun zy : (Fin NN → ZMod p) × ZMod p => encZY hb zy.1 zy.2) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rintro ⟨z₁, y₁⟩ ⟨z₂, y₂⟩ heq
  dsimp only at heq
  have hbits : encZYBits p b NN z₁ y₁ = encZYBits p b NN z₂ y₂ := by
    rw [← ofFn_encZY hb z₁ y₁, ← ofFn_encZY hb z₂ y₂, heq]
  have hlen1 : (packNatList p b (List.ofFn fun i => (z₁ i).val)).length = NN * b := by
    rw [length_packNatList hp hb, List.length_ofFn]
  have hlen2 : (packNatList p b (List.ofFn fun i => (z₂ i).val)).length = NN * b := by
    rw [length_packNatList hp hb, List.length_ofFn]
  have ⟨hpack, hword⟩ := List.append_inj hbits (hlen1.trans hlen2.symm)
  have hz_list : (List.ofFn fun i => (z₁ i).val) = List.ofFn fun i => (z₂ i).val :=
    packNatList_injective hp hb
      (fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact (z₁ i).val_lt)
      (fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact (z₂ i).val_lt)
      hpack
  have hz : z₁ = z₂ := funext fun i => by
    have h1 := congrArg (fun l : List ℕ => l.getD i.val 0) hz_list
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp)] at h1
    simp only [List.getElem_ofFn] at h1
    exact ZMod.val_injective p h1
  have hy : y₁ = y₂ := by
    have hv := congrArg binaryValue hword
    rw [binaryValue_binaryWord, binaryValue_binaryWord] at hv
    exact ZMod.val_injective p hv
  exact Prod.ext hz hy

theorem decodeSampleZY_encZY_append {p b NN : ℕ} [Fact p.Prime] (hb : p < 2 ^ b)
    (z : Fin NN → ZMod p) (y : ZMod p) (pad : List Bool) :
    decodeSampleZY p b NN (List.ofFn (encZY hb z y) ++ pad) =
      (List.ofFn fun i => (z i).val, y.val) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [ofFn_encZY hb z y, decodeSampleZY_eq]
  unfold encZYBits
  have hlenZ : (packNatList p b (List.ofFn fun i => (z i).val)).length = NN * b := by
    rw [length_packNatList hp hb, List.length_ofFn]
  have hlenY : (binaryWord b y.val).length = b := length_binaryWord (y.val_lt.trans hb)
  rw [List.append_assoc, List.take_left' hlenZ, List.drop_left' hlenZ, List.take_left' hlenY,
    binaryValue_binaryWord, Nat.min_eq_right y.val_lt.le]
  have hup := unpackRawUnaryList_packNatList_append hp hb (List.ofFn fun i => (z i).val)
    (fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact (z i).val_lt) []
  simp only [List.append_nil, List.length_ofFn] at hup
  rw [hup]

theorem wBits_eq_encZY_of_inRange {p b NN : ℕ} [Fact p.Prime] (hb : p < 2 ^ b)
    (wBits : Fin ((NN + 1) * b) → Bool)
    (hzOk : (unpackRawUnaryList p b NN ((List.ofFn wBits).take (NN * b))).all
      (fun a => decide (a < p)) = true)
    (hyOk : min p (binaryValue (((List.ofFn wBits).drop (NN * b)).take b)) < p) :
    wBits = encZY hb
      (listToVec (N := NN) p (unpackRawUnaryList p b NN ((List.ofFn wBits).take (NN * b))))
      ((min p (binaryValue (((List.ofFn wBits).drop (NN * b)).take b)) : ℕ) : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz_all := (all_lt_unpackRawUnaryList_iff p b NN _).mp hzOk
  have hy_lt : binaryValue (((List.ofFn wBits).drop (NN * b)).take b) < p :=
    (min_lt_iff.mp hyOk).resolve_left (lt_irrefl p)
  set zL := unpackRawUnaryList p b NN ((List.ofFn wBits).take (NN * b))
  set z : Fin NN → ZMod p := listToVec (N := NN) p zL
  set y : ZMod p :=
    ((min p (binaryValue (((List.ofFn wBits).drop (NN * b)).take b)) : ℕ) : ZMod p)
  have hbits_eq : List.ofFn wBits = encZYBits p b NN z y := by
    have hsplit : List.ofFn wBits =
        (List.ofFn wBits).take (NN * b) ++ (List.ofFn wBits).drop (NN * b) :=
      (List.take_append_drop _ _).symm
    have hlenW : (List.ofFn wBits).length = (NN + 1) * b := List.length_ofFn
    have hlenT : ((List.ofFn wBits).take (NN * b)).length = NN * b := by
      rw [List.length_take, hlenW, Nat.min_eq_left (by nlinarith)]
    have hlenD : ((List.ofFn wBits).drop (NN * b)).length = b := by
      rw [List.length_drop, hlenW, show (NN + 1) * b = NN * b + b by ring, Nat.add_sub_cancel_left]
    have htake_eq : (List.ofFn wBits).take (NN * b) =
        packNatList p b (List.ofFn fun i => (z i).val) := by
      have hchunk : ∀ k (hk : k ≤ NN), ((List.ofFn wBits).take (k * b)) =
          packNatList p b ((List.finRange k).map fun i => (z ⟨i.val, by omega⟩).val) := by
        intro k
        induction k with
        | zero => intro _; simp [packNatList_eq, hp.ne']
        | succ k ih =>
          intro hk
          have hklt : k < NN := by omega
          have h1 : (List.ofFn wBits).take ((k + 1) * b) =
              (List.ofFn wBits).take (k * b) ++
                (((List.ofFn wBits).take (NN * b)).drop (k * b)).take b := by
            have hkb : (k + 1) * b = k * b + b := by ring
            have hle : k * b + b ≤ NN * b := by
              have : (k + 1) * b ≤ NN * b := Nat.mul_le_mul_right b hk; omega
            rw [hkb, List.take_add]
            congr 1
            simp only [List.take_drop, List.take_take, Nat.min_eq_left hle]
          have h2 : packNatList p b ((List.finRange (k + 1)).map fun i =>
                (z ⟨i.val, by omega⟩).val) =
              packNatList p b ((List.finRange k).map fun i => (z ⟨i.val, by omega⟩).val) ++
                binaryWord b ((z ⟨k, hklt⟩).val % p) := by
            have hfr : List.finRange (k + 1) =
                (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
              apply List.ext_getElem (by simp)
              intro i hi _
              simp only [List.length_finRange] at hi
              by_cases hilt : i < k
              · rw [List.getElem_append_left (by simp [hilt]), List.getElem_map,
                  List.getElem_finRange, List.getElem_finRange]; rfl
              · have hik : i = k := by omega
                subst hik
                rw [List.getElem_append_right (by simp), List.getElem_finRange]
                simp [Fin.last]
            rw [hfr, List.map_append, List.map_map, List.map_singleton]
            simp only [packNatList_eq, hp.ne', ↓reduceIte, List.flatMap_append, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, Fin.val_last]
            rfl
          rw [h1, h2, ih (by omega)]; congr 1
          have hcl : ((((List.ofFn wBits).take (NN * b)).drop (k * b)).take b).length = b := by
            rw [List.length_take, List.length_drop, hlenT, Nat.min_eq_left]
            have : (k + 1) * b ≤ NN * b := Nat.mul_le_mul_right b hk
            have : (k + 1) * b = k * b + b := by ring
            omega
          have hcv : binaryValue ((((List.ofFn wBits).take (NN * b)).drop (k * b)).take b) < p :=
            hz_all k hklt
          have hzk : (z ⟨k, hklt⟩).val =
              binaryValue ((((List.ofFn wBits).take (NN * b)).drop (k * b)).take b) := by
            dsimp only [z, zL]; rw [listToVec_apply, unpackRawUnaryList_eq]
            rw [List.getD_eq_getElem _ _ (by simp [hklt]), List.getElem_map, List.getElem_range,
              Nat.min_eq_right hcv.le, ZMod.val_natCast_of_lt hcv]
          rw [hzk, Nat.mod_eq_of_lt hcv]
          exact binaryValue_injective_of_length_eq
            (hcl.trans (length_binaryWord (hcv.trans hb)).symm)
            (by rw [binaryValue_binaryWord])
      have hN := hchunk NN le_rfl
      rw [hN]; congr 1
      apply List.ext_getElem (by simp)
      intro i hi _; simp
    have hdrop_eq : (List.ofFn wBits).drop (NN * b) = binaryWord b y.val := by
      have htakeD : ((List.ofFn wBits).drop (NN * b)).take b = (List.ofFn wBits).drop (NN * b) :=
        List.take_of_length_le hlenD.le
      have hyval : y.val = binaryValue ((List.ofFn wBits).drop (NN * b)) := by
        dsimp only [y]
        rw [htakeD, Nat.min_eq_right (htakeD ▸ hy_lt).le, ZMod.val_natCast_of_lt (htakeD ▸ hy_lt)]
      rw [hyval]
      exact binaryValue_injective_of_length_eq
        (hlenD.trans (length_binaryWord ((htakeD ▸ hy_lt).trans hb)).symm)
        (by rw [binaryValue_binaryWord])
    rw [hsplit, htake_eq, hdrop_eq]; rfl
  funext i
  have := congrArg (fun l : List Bool => l.getD i.val false) hbits_eq
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn] at this
  exact this

/-! ### Part 3: Sample-Table Specification & Punctured Equivalence with `FiberConsGood` -/

theorem extractDirsNat_drop_eq (p B NN C W : ℕ) (s : List Bool)
    (_hs : W + C + 4 * NN * B ≤ s.length) :
    extractDirsNat p B NN (s.drop (W + C)) =
      extractDirsNat p B NN ((s.take (W + (C + 4 * NN * B))).drop (W + C)) := by
  have hunpack (k : ℕ) (hk : k + NN * B ≤ 4 * NN * B) :
      unpackUnaryList p B NN ((s.drop (W + C)).drop k) =
        unpackUnaryList p B NN (((s.take (W + (C + 4 * NN * B))).drop (W + C)).drop k) := by
    rw [unpackUnaryList_eq, unpackUnaryList_eq]
    refine List.map_congr_left fun i hi => ?_
    have hi' : i < NN := List.mem_range.mp hi; congr 2
    simp only [List.drop_drop, List.take_drop]
    have hle : W + C + k + i * B + B ≤ W + (C + 4 * NN * B) := by
      have : (i + 1) * B ≤ NN * B := Nat.mul_le_mul_right B hi'
      have : (i + 1) * B = i * B + B := by ring
      omega
    rw [List.take_take, Nat.min_eq_left hle]
  rw [extractDirsNat_eq, extractDirsNat_eq]
  have h4 : 4 * NN * B = NN * B + NN * B + NN * B + NN * B := by ring
  have h2 : 2 * NN * B = NN * B + NN * B := by ring
  have h3 : 3 * NN * B = NN * B + NN * B + NN * B := by ring
  have h0 := hunpack 0 (by omega); simp only [List.drop_zero] at h0
  exact Prod.ext h0 (Prod.ext (hunpack (NN * B) (by omega))
    (Prod.ext (hunpack (2 * NN * B) (by omega)) (hunpack (3 * NN * B) (by omega))))

theorem pdqmaBuildTable_spec {p c0 NN : ℕ} [Fact p.Prime]
    (U : List (ℕ × List ℕ)) (hU_len : U.length ≤ 5)
    (hU_wf : ∀ row ∈ U, row.1 < NN ∧ row.2.length = NN)
    (w e : List ℕ) (hw : w.length = NN) (he : e.length = NN)
    (zyList : List (List ℕ × ℕ))
    (hzy_ok : ∀ zy ∈ zyList, zy.1.length = NN ∧ (∀ a ∈ zy.1, a < p) ∧ zy.2 < p) :
    let r := U.length
    let built := pdqmaBuildTable p c0 U w e zyList
    (built.1 = true ↔
      ∀ t : Fin (r + 1) → ZMod p, t (Fin.last r) ≠ 0 →
        let zPt := pointOfCoords (basisToZMod (N := NN) p U) (listToVec p w) (listToVec p e)
          (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt
            (congrArg (· + 1) (basisToZMod_length U hU_wf))⟩)
        let hits := zyList.filter fun zy => listToVec (N := NN) p zy.1 = zPt
        c0 ≤ hits.length ∧ ∀ zy₁ ∈ hits, ∀ zy₂ ∈ hits, zy₁.2 = zy₂.2) ∧
    (∀ t : Fin (r + 1) → ZMod p, t (Fin.last r) ≠ 0 →
      let zPt := pointOfCoords (basisToZMod (N := NN) p U) (listToVec p w) (listToVec p e)
        (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt
          (congrArg (· + 1) (basisToZMod_length U hU_wf))⟩)
      let hits := zyList.filter fun zy => listToVec (N := NN) p zy.1 = zPt
      built.2.getD (gridIdx p fun i => ⟨(t i).val, (t i).val_lt⟩) 0 =
        (hits.getD 0 ([], 0)).2) := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hr6 : U.length + 1 ≤ 6 := by omega
  have hr5 : U.length ≤ 6 := by omega
  dsimp only
  have hfilter_eq (t : Fin (U.length + 1) → ZMod p) :
      let idx := gridIdx p fun i => ⟨(t i).val, (t i).val_lt⟩
      let tL := (List.range (U.length + 1)).map fun a => modUnary (idx / powCap6 p a) p
      zyList.filter (fun zy => zy.1 == pointOfCoordsNat p U w e tL) =
        zyList.filter (fun zy =>
          decide (listToVec (N := NN) p zy.1 =
            pointOfCoords (basisToZMod (N := NN) p U) (listToVec p w) (listToVec p e)
              (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt
                (congrArg (· + 1) (basisToZMod_length U hU_wf))⟩))) := by
    intro idx tL
    have htL_vec : (fun i : Fin ((basisToZMod (N := NN) p U).length + 1) =>
        (tL.getD i.val 0 : ZMod p)) =
        fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt
          (congrArg (· + 1) (basisToZMod_length U hU_wf))⟩ := by
      funext i
      have hilt : i.val < U.length + 1 :=
        lt_of_lt_of_eq i.isLt (congrArg (· + 1) (basisToZMod_length U hU_wf))
      dsimp only [tL]
      rw [List.getD_eq_getElem _ _ (by simp [hilt]), List.getElem_map, List.getElem_range,
        modUnary_eq_mod hp_pos, powCap6_eq_pow (by omega : i.val ≤ 6)]
      have hdm := gridIdx_div_mod hp_pos (fun j : Fin (U.length + 1) => ⟨(t j).val, (t j).val_lt⟩)
        ⟨i.val, hilt⟩
      dsimp only [idx]
      rw [hdm, ZMod.natCast_zmod_val]
    have hpt_vec : listToVec (N := NN) p (pointOfCoordsNat p U w e tL) =
        pointOfCoords (basisToZMod (N := NN) p U) (listToVec p w) (listToVec p e)
          (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt
            (congrArg (· + 1) (basisToZMod_length U hU_wf))⟩) := by
      rw [listToVec_pointOfCoordsNat U hU_wf hw he, htL_vec]
    have hpt_len : (pointOfCoordsNat p U w e tL).length = NN := by
      rw [pointOfCoordsNat_length, hw]
    have hpt_lt : ∀ a ∈ pointOfCoordsNat p U w e tL, a < p := by
      intro a ha; rw [pointOfCoordsNat_eq] at ha
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha; exact modUnary_lt hp_pos
    refine List.filter_congr fun zy hzy => ?_
    obtain ⟨hzy_len, hzy_lt, _⟩ := hzy_ok zy hzy
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq,
      listToVec_eq_iff hzy_len hpt_len hzy_lt hpt_lt, hpt_vec]
  have hdiv_last (t : Fin (U.length + 1) → ZMod p) :
      (gridIdx p fun i => ⟨(t i).val, (t i).val_lt⟩) / powCap6 p U.length =
        (t (Fin.last U.length)).val := by
    rw [powCap6_eq_pow hr5]
    have h1 := gridIdx_div_mod hp_pos (fun i => ⟨(t i).val, (t i).val_lt⟩) (Fin.last U.length)
    have hlt : (gridIdx p fun i => ⟨(t i).val, (t i).val_lt⟩) / p ^ U.length < p := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hp_pos), mul_comm, ← pow_succ]
      exact gridIdx_lt hp_pos _
    rw [Fin.val_last, Nat.mod_eq_of_lt hlt] at h1; exact h1
  constructor
  · rw [pdqmaBuildTable_eq]
    simp only [List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, powCap6_eq_pow hr6]
    constructor
    · intro hall t htne
      let α : Fin (U.length + 1) → Fin p := fun i => ⟨(t i).val, (t i).val_lt⟩
      have h1 := hall (gridIdx p α) (gridIdx_lt hp_pos α)
      rw [pdqmaGridEntry_eq] at h1; dsimp only at h1
      have hne0 : gridIdx p α / powCap6 p U.length ≠ 0 := by
        rw [hdiv_last t]; intro h0
        exact htne (by rw [← ZMod.natCast_zmod_val (t (Fin.last U.length)), h0, Nat.cast_zero])
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne0)] at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h1
      rw [hfilter_eq t] at h1
      exact ⟨h1.1, fun zy₁ h₁ zy₂ h₂ => (h1.2 zy₁ h₁).trans (h1.2 zy₂ h₂).symm⟩
    · intro hall idx hidx
      let α := (gridEquiv p (U.length + 1) hp_pos).symm ⟨idx, hidx⟩
      let t : Fin (U.length + 1) → ZMod p := fun i => ((α i).val : ZMod p)
      have hα_eq : (fun i => (⟨(t i).val, (t i).val_lt⟩ : Fin p)) = α := by
        funext i; apply Fin.ext; exact ZMod.val_natCast_of_lt (α i).isLt
      have hidx_eq : gridIdx p (fun i => ⟨(t i).val, (t i).val_lt⟩) = idx := by
        rw [hα_eq]; exact congrArg Fin.val ((gridEquiv p (U.length + 1) hp_pos).apply_symm_apply _)
      rw [← hidx_eq, pdqmaGridEntry_eq]; dsimp only
      by_cases h0 : gridIdx p (fun i => ⟨(t i).val, (t i).val_lt⟩) / powCap6 p U.length = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
        have htne : t (Fin.last U.length) ≠ 0 :=
          fun ht0 => h0 (by rw [hdiv_last t, ht0, ZMod.val_zero])
        obtain ⟨hc0, hsame⟩ := hall t htne
        rw [hfilter_eq t]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
        refine ⟨hc0, fun zy hzy => ?_⟩
        let tB : Fin ((basisToZMod (N := NN) p U).length + 1) → ZMod p :=
          fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt
            (congrArg (· + 1) (basisToZMod_length U hU_wf))⟩
        by_cases hpos : 0 < (zyList.filter fun zy =>
            decide (listToVec (N := NN) p zy.1 =
              pointOfCoords (basisToZMod (N := NN) p U) (listToVec p w) (listToVec p e) tB)).length
        · rw [List.getD_eq_getElem _ _ hpos]; exact hsame zy hzy _ (List.getElem_mem hpos)
        · exfalso
          have : (zyList.filter fun zy =>
              decide (listToVec (N := NN) p zy.1 =
                pointOfCoords (basisToZMod (N := NN) p U) (listToVec p w) (listToVec p e) tB)) =
              [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [this] at hzy; simp at hzy
  · intro t htne
    let α : Fin (U.length + 1) → Fin p := fun i => ⟨(t i).val, (t i).val_lt⟩
    have hlt : gridIdx p α < powCap6 p (U.length + 1) := by
      rw [powCap6_eq_pow hr6]; exact gridIdx_lt hp_pos α
    rw [pdqmaBuildTable_eq]; dsimp only
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hlt),
      List.getElem_map, List.getElem_map, List.getElem_range, pdqmaGridEntry_eq]; dsimp only
    have hne0 : gridIdx p α / powCap6 p U.length ≠ 0 := by
      rw [hdiv_last t]; intro h0
      exact htne (by rw [← ZMod.natCast_zmod_val (t (Fin.last U.length)), h0, Nat.cast_zero])
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne0), hfilter_eq t]

/-- Shared equivalence between nat-level punctured low-degree + PCP verdict checks on `tab` and
`FiberConsGood` whenever `tab` agrees with `f` on all punctured coordinates `t_last ≠ 0`. -/
theorem table_agree_fiberConsGood_iff {K p NN : ℕ} (hK : 0 < K) [Fact p.Prime]
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K)) (x ρ : List Bool)
    (v0 v1 v2 v3 e : Fin NN → ZMod p) (f : (Fin NN → ZMod p) → ZMod p)
    (U_nat : List (ℕ × List ℕ)) (hU_le5 : U_nat.length ≤ 5)
    (hU_wf : ∀ row ∈ U_nat, row.1 < NN ∧ row.2.length = NN)
    (hU_eq : basisToZMod (N := NN) p U_nat =
      rrefBasis [bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 1 0)) -
        bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 0 0)), v0, v1, v2, v3])
    (tab : List ℕ)
    (htab : ∀ (t : Fin (U_nat.length + 1) → ZMod p), t (Fin.last U_nat.length) ≠ 0 →
      (tab.getD (gridIdx p fun i => ⟨(t i).val, (t i).val_lt⟩) 0 : ZMod p) =
        f (pointOfCoords (basisToZMod (N := NN) p U_nat)
          (bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 0 0))) e
          (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt
            (congrArg (· + 1) (basisToZMod_length U_nat hU_wf))⟩))) :
    let qs := V_pcp.queries (x, ρ)
    let wL := queryToFieldVec NN (qs.getD 0 0)
    let w'L := queryToFieldVec NN (qs.getD 1 0)
    let extTab := extFromUnitsNat p U_nat.length tab
    let valW := extTab.getD 0 0
    let valW' := extTab.getD (idxOfWPrimeNat p U_nat wL w'L) 0
    (checkLowDegOnPuncturedNat p U_nat.length NN tab = true ∧
      valW < K ∧ valW' < K ∧
      V_pcp.verdict ((x, ρ), evalTwoFin K hK qs valW valW') = true) ↔
    FiberConsGood K hK V_pcp p NN x ρ v0 v1 v2 v3 f e := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  dsimp only
  set qs := V_pcp.queries (x, ρ)
  set w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
  set w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
  set U := rrefBasis [w' - w, v0, v1, v2, v3]
  have hlenU : U_nat.length = U.length := by rw [← hU_eq, basisToZMod_length U_nat hU_wf]
  have htab_U (t : Fin (U_nat.length + 1) → ZMod p) (htne : t (Fin.last U_nat.length) ≠ 0) :
      (tab.getD (gridIdx p fun i => ⟨(t i).val, (t i).val_lt⟩) 0 : ZMod p) =
        f (pointOfCoords U w e fun i =>
          t ⟨i.val, lt_of_lt_of_eq i.isLt (congrArg (· + 1) hlenU.symm)⟩) := by
    rw [htab t htne]
    congr 1
    have hgen : ∀ (U₁ U₂ : List (Fin NN × (Fin NN → ZMod p))) (h : U₁ = U₂)
        (g : Fin (U₁.length + 1) → ZMod p),
        pointOfCoords U₁ w e g =
          pointOfCoords U₂ w e (fun i =>
            g ⟨i.val, lt_of_lt_of_eq i.isLt (congrArg (· + 1) (congrArg List.length h.symm))⟩) := by
      rintro U₁ _ rfl g; rfl
    exact (hgen _ _ hU_eq _).trans (by congr 1)
  have htab_ext (t : Fin (U_nat.length + 1) → ZMod p) :
      ((extFromUnitsNat p U_nat.length tab).getD
          (gridIdx p fun i => ⟨(t i).val, (t i).val_lt⟩) 0 : ZMod p) =
        extFromUnits p U.length (fun u => f (pointOfCoords U w e u))
          (fun i => t ⟨i.val, lt_of_lt_of_eq i.isLt (congrArg (· + 1) hlenU.symm)⟩) := by
    rw [natCast_extFromUnitsNat hU_le5]
    have heq_ext : ∀ (r₁ r₂ : ℕ) (h : r₁ = r₂)
        (g₁ : (Fin (r₁ + 1) → ZMod p) → ZMod p) (g₂ : (Fin (r₂ + 1) → ZMod p) → ZMod p),
        (∀ u, u (Fin.last r₁) ≠ 0 →
          g₁ u = g₂ (fun i => u ⟨i.val, lt_of_lt_of_eq i.isLt (congrArg (· + 1) h.symm)⟩)) →
        ∀ u, extFromUnits p r₁ g₁ u =
          extFromUnits p r₂ g₂
            (fun i => u ⟨i.val, lt_of_lt_of_eq i.isLt (congrArg (· + 1) h.symm)⟩) := by
      intro r₁ r₂ h; subst h; intro g₁ g₂ hagree u
      rw [extFromUnits_apply, extFromUnits_apply]
      by_cases hu0 : u (Fin.last r₁) = 0
      · simp only [hu0, ↓reduceIte]; congr 1
        refine Finset.sum_congr rfl fun s hs =>
          hagree _ (by simpa using (Finset.mem_erase.mp hs).1)
      · simp only [hu0, ↓reduceIte]; exact hagree u hu0
    exact heq_ext U_nat.length U.length hlenU _ _ htab_U t
  have hlow_iff :
      checkLowDegOnPuncturedNat p U_nat.length NN tab = true ↔
        IsLowDegOnPunctured p U.length NN (fun u => f (pointOfCoords U w e u)) := by
    rw [checkLowDegOnPuncturedNat_iff hU_le5]
    have hgen : ∀ (r₁ r₂ : ℕ) (h : r₁ = r₂)
        (g₁ : (Fin (r₁ + 1) → ZMod p) → ZMod p) (g₂ : (Fin (r₂ + 1) → ZMod p) → ZMod p),
        (∀ u, u (Fin.last r₁) ≠ 0 →
          g₁ u = g₂ (fun i => u ⟨i.val, lt_of_lt_of_eq i.isLt (congrArg (· + 1) h.symm)⟩)) →
        (IsLowDegOnPunctured p r₁ NN g₁ ↔ IsLowDegOnPunctured p r₂ NN g₂) := by
      intro r₁ r₂ h; subst h; intro g₁ g₂ hagree
      have hext : extFromUnits p r₁ g₁ = extFromUnits p r₁ g₂ := by
        funext u; rw [extFromUnits_apply, extFromUnits_apply]
        by_cases hu0 : u (Fin.last r₁) = 0
        · simp only [hu0, ↓reduceIte]; congr 1
          refine Finset.sum_congr rfl fun s hs =>
            hagree _ (by simpa using (Finset.mem_erase.mp hs).1)
        · simp only [hu0, ↓reduceIte]; exact hagree u hu0
      rw [isLowDegOnPunctured_eq_iff, isLowDegOnPunctured_eq_iff, hext]
    exact hgen U_nat.length U.length hlenU _ _ htab_U
  have hvalW_eq :
      (extFromUnitsNat p U_nat.length tab).getD 0 0 =
        (extFromUnits p U.length (fun u => f (pointOfCoords U w e u)) 0).val := by
    have hlt : (extFromUnitsNat p U_nat.length tab).getD 0 0 < p := by
      rw [extFromUnitsNat_eq]
      have hpos_tot : 0 < powCap6 p U_nat.length * p :=
        Nat.mul_pos (by rw [powCap6_eq_pow (by omega)]; exact Nat.pow_pos hp_pos) hp_pos
      rw [List.getD_eq_getElem _ _ (by simp [hpos_tot]), List.getElem_map, List.getElem_range]
      dsimp only; split_ifs <;> exact modUnary_lt hp_pos
    have h0grid : (0 : ℕ) = gridIdx p (fun i : Fin (U_nat.length + 1) =>
        ⟨((0 : Fin (U_nat.length + 1) → ZMod p) i).val,
          ((0 : Fin (U_nat.length + 1) → ZMod p) i).val_lt⟩) := by simp [gridIdx_eq]
    have hcast := htab_ext 0; rw [← h0grid] at hcast
    have hv := congrArg ZMod.val hcast; rwa [ZMod.val_natCast_of_lt hlt] at hv
  have hvalW'_eq :
      (extFromUnitsNat p U_nat.length tab).getD
          (idxOfWPrimeNat p U_nat (queryToFieldVec NN (qs.getD 0 0))
            (queryToFieldVec NN (qs.getD 1 0))) 0 =
        (extFromUnits p U.length (fun u => f (pointOfCoords U w e u))
          (coordsOfWPrime U w w')).val := by
    let tW' : Fin (U_nat.length + 1) → ZMod p :=
      fun i => coordsOfWPrime U w w' ⟨i.val, lt_of_lt_of_eq i.isLt (congrArg (· + 1) hlenU)⟩
    have hlen_b : (basisToZMod (N := NN) p U_nat).length = U.length := by rw [hU_eq]
    have hidxW'_eq : idxOfWPrimeNat p U_nat (queryToFieldVec NN (qs.getD 0 0))
        (queryToFieldVec NN (qs.getD 1 0)) =
        gridIdx p fun i => ⟨(tW' i).val, (tW' i).val_lt⟩ := by
      rw [idxOfWPrimeNat_eq_gridIdx U_nat hU_le5 hU_wf
        (length_queryToFieldVec _ _) (length_queryToFieldVec _ _), gridIdx_eq, gridIdx_eq]
      refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i => ?_; congr 1
      have hgen : ∀ (U₁ U₂ : List (Fin NN × (Fin NN → ZMod p))) (h : U₁ = U₂)
          (a₁ a₂ b₁ b₂ : Fin NN → ZMod p), a₁ = a₂ → b₁ = b₂ →
          ∀ i : Fin (U₁.length + 1),
            coordsOfWPrime U₁ a₁ b₁ i =
              coordsOfWPrime U₂ a₂ b₂
                ⟨i.val, lt_of_lt_of_eq i.isLt (congrArg (· + 1) (congrArg List.length h))⟩ := by
        rintro U₁ _ rfl a₁ _ b₁ _ rfl rfl i; rfl
      dsimp only
      rw [hgen _ _ hU_eq _ w _ w' (listToVec_queryToFieldVec _) (listToVec_queryToFieldVec _) i]
      simp [tW', finCongr]
    have hlt_idx : gridIdx p (fun i => ⟨(tW' i).val, (tW' i).val_lt⟩) <
        powCap6 p U_nat.length * p := by
      rw [powCap6_eq_pow (by omega), ← pow_succ]; exact gridIdx_lt hp_pos _
    have hlt : (extFromUnitsNat p U_nat.length tab).getD
        (gridIdx p fun i => ⟨(tW' i).val, (tW' i).val_lt⟩) 0 < p := by
      rw [extFromUnitsNat_eq]
      rw [List.getD_eq_getElem _ _ (by simp [hlt_idx]), List.getElem_map, List.getElem_range]
      dsimp only; split_ifs <;> exact modUnary_lt hp_pos
    rw [hidxW'_eq]; have hcast := htab_ext tW'
    have hv := congrArg ZMod.val hcast; rwa [ZMod.val_natCast_of_lt hlt] at hv
  rw [fiberConsGood_iff]; dsimp only; rw [hlow_iff, hvalW_eq, hvalW'_eq]

/-! ### Part 4: The Lower-Bound `PDQPVerifier` and Exact Phase-1 Branch Decomposition -/

/-- Total register width `(outStart n + fiberOutLen K N n) + 2` for `pdqmaLowerVerifier`. -/
@[expose] def pdqmaTotalWidth (K : ℕ) (N outStart : ℕ → ℕ) (n : ℕ) : ℕ :=
  outStart n + fiberOutLen K N n + 2

theorem pdqmaTotalWidth_eq (K : ℕ) (N outStart : ℕ → ℕ) (n : ℕ) :
    pdqmaTotalWidth K N outStart n = outStart n + fiberOutLen K N n + 2 := rfl

/-- Phase-1 `PDQP` gate sequence for `NEXP ⊆ PDQMA`. -/
@[expose] def pdqmaLowerGates (K : ℕ) (C N outStart : ℕ → ℕ)
    (gen : List Bool → List GateCode) (x : List Bool) : List PDQPGate :=
  let n := x.length
  let oneW := outStart n + fiberOutLen K N n
  coinFlipGates (fiberWitLen K N n) (fiberCoinsLen K C N n) ++
    List.replicate 4 (.rotPi8 oneW) ++
    compileCodes oneW (oneW + 1) (gen x) ++
    measureBlockGates (outStart n) (fiberOutLen K N n)

theorem computableInPolyTime_pdqmaAncLen (K : ℕ) {N outStart : ℕ → ℕ}
    (hN_pt : ComputableInPolyTime N encUnary encUnary)
    (hOS_pt : ComputableInPolyTime outStart encUnary encUnary) :
    ComputableInPolyTime (fun n => pdqmaTotalWidth K N outStart n - fiberWitLen K N n)
      encUnary encUnary := by
  have hwit := computableInPolyTime_fiberWitLen K hN_pt
  have hout := computableInPolyTime_fiberOutLen K hN_pt
  have hone := unary_add' hOS_pt hout
  have htot := unary_add' hone (const 2)
  exact (binary_min_unary' htot
    (binary_sub' (unary_to_binary.comp htot) (unary_to_binary.comp hwit))).of_enc_eq
    fun n => congrArg encUnary (Nat.min_eq_right (Nat.sub_le _ _)).symm

theorem computableInPolyTime_pdqmaLowerGates (K : ℕ) {C N outStart : ℕ → ℕ}
    {gen : List Bool → List GateCode}
    (hC_pt : ComputableInPolyTime C encUnary encUnary)
    (hN_pt : ComputableInPolyTime N encUnary encUnary)
    (hOS_pt : ComputableInPolyTime outStart encUnary encUnary)
    (hgen_pt : ComputableInPolyTime gen encBits (encList encGateCode)) :
    ComputableInPolyTime (pdqmaLowerGates K C N outStart gen) encBits (encList encPDQPGate) := by
  have hwit := computableInPolyTime_fiberWitLen K hN_pt
  have hcoins := computableInPolyTime_fiberCoinsLen K hC_pt hN_pt
  have hout := computableInPolyTime_fiberOutLen K hN_pt
  have hone := unary_add' hOS_pt hout
  have hscr := unary_add' hone (const 1)
  have h1 := computableInPolyTime_coinFlipGates (hwit.comp length_bits) (hcoins.comp length_bits)
  have hr1 := computableInPolyTime_pdqpRotPi8 (hone.comp length_bits)
  have h2 : ComputableInPolyTime
      (fun x => List.replicate 4 (.rotPi8 (outStart x.length + fiberOutLen K N x.length)))
      encBits (encList encPDQPGate) :=
    (ComputableInPolyTime.cons encPDQPGate).comp (hr1.prod
      ((ComputableInPolyTime.cons encPDQPGate).comp (hr1.prod
        ((ComputableInPolyTime.cons encPDQPGate).comp (hr1.prod
          ((ComputableInPolyTime.cons encPDQPGate).comp (hr1.prod (const []))))))))
  have h3 := computableInPolyTime_compileCodes (hone.comp length_bits)
    (hscr.comp length_bits) hgen_pt
  have h4 := computableInPolyTime_measureBlockGates (hOS_pt.comp length_bits)
    (hout.comp length_bits)
  have happ {f₁ f₂ : List Bool → List PDQPGate}
      (ha : ComputableInPolyTime f₁ encBits (encList encPDQPGate))
      (hb : ComputableInPolyTime f₂ encBits (encList encPDQPGate)) :
      ComputableInPolyTime (fun x => f₁ x ++ f₂ x) encBits (encList encPDQPGate) :=
    (listAppend encPDQPGate).comp (ha.prod hb)
  exact (happ (happ (happ h1 h2) h3) h4).of_enc_eq fun _ => rfl

theorem wellFormed_pdqmaLowerGates (K : ℕ) (C N outStart : ℕ → ℕ)
    (gen : List Bool → List GateCode)
    (hOS_ge : ∀ n, fiberInLen K C N n + n + 1 ≤ outStart n)
    (hgen_cls : ∀ x W, outStart x.length + fiberOutLen K N x.length ≤ W →
      GateCode.IsClassical W (gen x))
    (x : List Bool) :
    ∀ g ∈ pdqmaLowerGates K C N outStart gen x,
      g.WellFormed (fiberWitLen K N x.length +
        (pdqmaTotalWidth K N outStart x.length - fiberWitLen K N x.length)) := by
  intro g hg
  have hOS_in := hOS_ge x.length
  have hw_eq : fiberWitLen K N x.length +
      (pdqmaTotalWidth K N outStart x.length - fiberWitLen K N x.length) =
      pdqmaTotalWidth K N outStart x.length := Nat.add_sub_of_le (by
    rw [fiberInLen_eq] at hOS_in; dsimp only [pdqmaTotalWidth]; omega)
  rw [hw_eq]
  dsimp only [pdqmaLowerGates] at hg
  simp only [List.mem_append, List.mem_replicate] at hg
  rcases hg with (((h1 | ⟨_, rfl⟩) | h3) | h4)
  · exact wellFormed_coinFlipGates (by
      rw [fiberInLen_eq] at hOS_in; dsimp only [pdqmaTotalWidth]; omega) g h1
  · rw [PDQPGate.wellFormed_rotPi8]; dsimp only [pdqmaTotalWidth]; omega
  · exact wellFormed_compileCodes (by omega) (by dsimp only [pdqmaTotalWidth]; omega)
      (hgen_cls x _ le_rfl) g h3
  · exact wellFormed_measureBlockGates (by dsimp only [pdqmaTotalWidth]; omega) g h4

/-- Construct the P-uniform `PDQPVerifier` from a 2-query constant-alphabet PCP and its compiled
clean reversible circuit family. -/
@[expose] def pdqmaLowerVerifier (K : ℕ) (hK : 0 < K)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (hV_pt : V_pcp.PolyTime encBits (encFin K))
    (C N outStart : ℕ → ℕ) (gen : List Bool → List GateCode)
    (hC_pt : ComputableInPolyTime C encUnary encUnary)
    (hN_pt : ComputableInPolyTime N encUnary encUnary)
    (hOS_pt : ComputableInPolyTime outStart encUnary encUnary)
    (hgen_pt : ComputableInPolyTime gen encBits (encList encGateCode))
    (hOS_ge : ∀ n, fiberInLen K C N n + n + 1 ≤ outStart n)
    (hgen_cls : ∀ x W, outStart x.length + fiberOutLen K N x.length ≤ W →
      GateCode.IsClassical W (gen x)) : PDQPVerifier :=
  { witnessLength := fiberWitLen K N
    ancillaLength := fun n => pdqmaTotalWidth K N outStart n - fiberWitLen K N n
    gates := pdqmaLowerGates K C N outStart gen
    samples := pdqmaSamples K N
    accept := pdqmaAcceptFn K hK V_pcp C N outStart
    computableInPolyTime_witnessLength := computableInPolyTime_fiberWitLen K hN_pt
    computableInPolyTime_ancillaLength := computableInPolyTime_pdqmaAncLen K hN_pt hOS_pt
    computableInPolyTime_gates := computableInPolyTime_pdqmaLowerGates K hC_pt hN_pt hOS_pt hgen_pt
    computableInPolyTime_samples := computableInPolyTime_pdqmaSamples K hN_pt
    computableInPolyTime_accept := computableInPolyTime_pdqmaAcceptFn K hK V_pcp hV_pt
      hC_pt hN_pt hOS_pt
    wellFormed := wellFormed_pdqmaLowerGates K C N outStart gen hOS_ge hgen_cls }

/-- Output bitstring computed by Phase 1 on witness `wBits` and coin string `r`. -/
@[expose] def pdqmaOutBits (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N : ℕ → ℕ) (x : List Bool)
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) : List Bool :=
  fiberMapBits K V_pcp C N (x.length, (List.ofFn wBits ++ List.ofFn r) ++ x)

/-- Output bitvector of length `fiberOutLen K N x.length`. -/
@[expose] def pdqmaOutVec (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N : ℕ → ℕ) (x : List Bool)
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) :
    Fin (fiberOutLen K N x.length) → Bool :=
  fun i => (pdqmaOutBits K V_pcp C N x wBits r).getD i.val false

theorem pdqmaOutVec_apply (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N : ℕ → ℕ) (x : List Bool) (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) (i : Fin (fiberOutLen K N x.length)) :
    pdqmaOutVec K V_pcp C N x wBits r i =
      (pdqmaOutBits K V_pcp C N x wBits r).getD i.val false := rfl

/-- Post-Phase-1 basis state on `m` qubits for witness `wBits` and coin string `r`. -/
@[expose] def pdqmaPostState (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) (m : ℕ)
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) : Fin m → Bool :=
  fun j =>
    if h1 : j.val < fiberWitLen K N x.length then wBits ⟨j.val, h1⟩
    else if h2 : j.val < fiberWitLen K N x.length + fiberCoinsLen K C N x.length then
      r ⟨j.val - fiberWitLen K N x.length, by omega⟩
    else if _h3 : outStart x.length ≤ j.val ∧
        j.val < outStart x.length + fiberOutLen K N x.length then
      (pdqmaOutBits K V_pcp C N x wBits r).getD (j.val - outStart x.length) false
    else if j.val = outStart x.length + fiberOutLen K N x.length then true
    else false

theorem pdqmaPostState_apply (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) (m : ℕ)
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) (j : Fin m) :
    pdqmaPostState K V_pcp C N outStart x m wBits r j =
      if h1 : j.val < fiberWitLen K N x.length then wBits ⟨j.val, h1⟩
      else if h2 : j.val < fiberWitLen K N x.length + fiberCoinsLen K C N x.length then
        r ⟨j.val - fiberWitLen K N x.length, by omega⟩
      else if _h3 : outStart x.length ≤ j.val ∧
          j.val < outStart x.length + fiberOutLen K N x.length then
        (pdqmaOutBits K V_pcp C N x wBits r).getD (j.val - outStart x.length) false
      else if j.val = outStart x.length + fiberOutLen K N x.length then true
      else false := rfl

theorem pdqmaPostState_injective (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ} (hm : fiberWitLen K N x.length ≤ m)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) :
    Function.Injective (fun wBits => pdqmaPostState K V_pcp C N outStart x m wBits r) := by
  intro w₁ w₂ heq; funext i
  simpa [pdqmaPostState, i.isLt] using congrFun heq ⟨i.val, by omega⟩

/-- Unnormalized post-Phase-1 branch vector on outcome `(r, yOut)`. -/
@[expose] noncomputable def pdqmaBranchVec (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) (m : ℕ)
    (φ : Qubits (fiberWitLen K N x.length))
    (r : Fin (fiberCoinsLen K C N x.length) → Bool)
    (yOut : Fin (fiberOutLen K N x.length) → Bool) : Qubits m :=
  ∑ wBits ∈ Finset.univ.filter (fun wBits => pdqmaOutVec K V_pcp C N x wBits r = yOut),
    φ.ofLp wBits • ket (pdqmaPostState K V_pcp C N outStart x m wBits r)

theorem pdqmaBranchVec_apply (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ} (hm : fiberWitLen K N x.length ≤ m)
    (φ : Qubits (fiberWitLen K N x.length))
    (r : Fin (fiberCoinsLen K C N x.length) → Bool)
    (yOut : Fin (fiberOutLen K N x.length) → Bool) (s : Fin m → Bool) :
    (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut).ofLp s =
      if ∃ wBits, pdqmaOutVec K V_pcp C N x wBits r = yOut ∧
          pdqmaPostState K V_pcp C N outStart x m wBits r = s then
        φ.ofLp (fun i => s ⟨i.val, by omega⟩)
      else 0 := by
  unfold pdqmaBranchVec; rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply,
    mul_ite, mul_one, mul_zero]
  by_cases hex : ∃ wBits, pdqmaOutVec K V_pcp C N x wBits r = yOut ∧
      pdqmaPostState K V_pcp C N outStart x m wBits r = s
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hex)]; obtain ⟨w₀, hw₀_out, hw₀_post⟩ := hex
    rw [Finset.sum_eq_single w₀]
    · simp only [hw₀_post, ↓reduceIte]
      exact congrArg φ.ofLp (funext fun i => by
        simpa [pdqmaPostState, i.isLt] using congrFun hw₀_post ⟨i.val, by omega⟩)
    · intro w₁ _ hne
      have hne' : s ≠ pdqmaPostState K V_pcp C N outStart x m w₁ r := fun h =>
        hne (pdqmaPostState_injective K V_pcp C N outStart x hm r (hw₀_post.trans h)).symm
      simp [hne']
    · intro hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact absurd hw₀_out hnot
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hex)]
    refine Finset.sum_eq_zero fun w₁ hw₁ => ?_
    have hne : s ≠ pdqmaPostState K V_pcp C N outStart x m w₁ r := fun h =>
      hex ⟨w₁, (Finset.mem_filter.mp hw₁).2, h.symm⟩
    simp [hne]

theorem pdqmaBranchVec_norm_sq (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ} (hm : fiberWitLen K N x.length ≤ m)
    (φ : Qubits (fiberWitLen K N x.length))
    (r : Fin (fiberCoinsLen K C N x.length) → Bool)
    (yOut : Fin (fiberOutLen K N x.length) → Bool) :
    ‖pdqmaBranchVec K V_pcp C N outStart x m φ r yOut‖ ^ 2 =
      ∑ wBits ∈ Finset.univ.filter (fun wBits => pdqmaOutVec K V_pcp C N x wBits r = yOut),
        ‖φ.ofLp wBits‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsum_img :
      (∑ s : Fin m → Bool, ‖(pdqmaBranchVec K V_pcp C N outStart x m φ r yOut).ofLp s‖ ^ 2) =
      ∑ s ∈ (Finset.univ.filter fun wBits => pdqmaOutVec K V_pcp C N x wBits r = yOut).image
          (fun wBits => pdqmaPostState K V_pcp C N outStart x m wBits r),
        ‖(pdqmaBranchVec K V_pcp C N outStart x m φ r yOut).ofLp s‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hnot => ?_
    have hnex : ¬ ∃ wBits, pdqmaOutVec K V_pcp C N x wBits r = yOut ∧
        pdqmaPostState K V_pcp C N outStart x m wBits r = s := by
      rintro ⟨w₀, h1, h2⟩
      exact hnot (Finset.mem_image.mpr ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩)
    rw [pdqmaBranchVec_apply K V_pcp C N outStart x hm,
      ite_eq_right_of_eq_false _ _ (eq_false hnex), norm_zero, zero_pow two_ne_zero]
  rw [hsum_img, Finset.sum_image (fun a _ b _ h =>
    pdqmaPostState_injective K V_pcp C N outStart x hm r h)]
  refine Finset.sum_congr rfl fun wBits hw => ?_
  have hmem : ∃ w', pdqmaOutVec K V_pcp C N x w' r = yOut ∧
      pdqmaPostState K V_pcp C N outStart x m w' r =
        pdqmaPostState K V_pcp C N outStart x m wBits r :=
    ⟨wBits, (Finset.mem_filter.mp hw).2, rfl⟩
  rw [pdqmaBranchVec_apply K V_pcp C N outStart x hm, ite_eq_left_of_eq_true _ _ (eq_true hmem)]
  have hrec : (fun i : Fin (fiberWitLen K N x.length) =>
      pdqmaPostState K V_pcp C N outStart x m wBits r ⟨i.val, by omega⟩) = wBits := by
    funext i; simp only [pdqmaPostState, i.isLt, ↓reduceDIte]
  rw [hrec]

theorem pdqmaPostState_wit_eq (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ} (hm : fiberWitLen K N x.length ≤ m)
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) :
    (fun i : Fin (fiberWitLen K N x.length) =>
      pdqmaPostState K V_pcp C N outStart x m wBits r ⟨i.val, by omega⟩) = wBits := by
  funext i; simp only [pdqmaPostState, i.isLt, ↓reduceDIte]

theorem pdqmaPostState_out_eq (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ}
    (hOS_in : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ outStart x.length)
    (hm : outStart x.length + fiberOutLen K N x.length ≤ m)
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool)
    (k : ℕ) (hk : k < fiberOutLen K N x.length) :
    pdqmaPostState K V_pcp C N outStart x m wBits r ⟨outStart x.length + k, by omega⟩ =
      (pdqmaOutBits K V_pcp C N x wBits r).getD k false := by
  have h1 : ¬ outStart x.length + k < fiberWitLen K N x.length := by omega
  have h2 : ¬ outStart x.length + k < fiberWitLen K N x.length + fiberCoinsLen K C N x.length := by
    omega
  have h3 : outStart x.length ≤ outStart x.length + k ∧
      outStart x.length + k < outStart x.length + fiberOutLen K N x.length := ⟨by omega, by omega⟩
  simp only [pdqmaPostState, h1, h2, h3.1, h3.2, and_self, ↓reduceDIte, Nat.add_sub_cancel_left]

theorem pdqmaOutBits_eq_of_outVec_eq (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N : ℕ → ℕ) (x : List Bool) (r : Fin (fiberCoinsLen K C N x.length) → Bool)
    {w₁ w₂ : Fin (fiberWitLen K N x.length) → Bool}
    (heq : pdqmaOutVec K V_pcp C N x w₁ r = pdqmaOutVec K V_pcp C N x w₂ r) :
    pdqmaOutBits K V_pcp C N x w₁ r = pdqmaOutBits K V_pcp C N x w₂ r := by
  have h1 : (pdqmaOutBits K V_pcp C N x w₁ r).length = fiberOutLen K N x.length :=
    length_fiberMapBits K V_pcp C N (x.length, (List.ofFn w₁ ++ List.ofFn r) ++ x)
  have h2 : (pdqmaOutBits K V_pcp C N x w₂ r).length = fiberOutLen K N x.length :=
    length_fiberMapBits K V_pcp C N (x.length, (List.ofFn w₂ ++ List.ofFn r) ++ x)
  apply List.ext_getElem (h1.trans h2.symm)
  intro i hi hi₂
  have hget := congrFun heq ⟨i, lt_of_lt_of_eq hi h1⟩
  dsimp only [pdqmaOutVec] at hget
  rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi₂] at hget

theorem pdqmaPost_drop_eq (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N outStart : ℕ → ℕ) (x : List Bool) {m : ℕ}
    (hC_ge : V_pcp.coins x ≤ C x.length)
    (hWR : fiberWitLen K N x.length + fiberCoinsLen K C N x.length ≤ m)
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) :
    let n := x.length
    let W := fiberWitLen K N n
    ((List.ofFn (pdqmaPostState K V_pcp C N outStart x m wBits r)).drop W).take
        (min (C n) (V_pcp.coins x)) = (List.ofFn r).take (V_pcp.coins x) ∧
    extractDirsNat (fiberPrime K N n) (fiberRandBits K N n) (N n)
        ((List.ofFn (pdqmaPostState K V_pcp C N outStart x m wBits r)).drop (W + C n)) =
      extractDirsNat (fiberPrime K N n) (fiberRandBits K N n) (N n) ((List.ofFn r).drop (C n)) ∧
    (List.ofFn (pdqmaPostState K V_pcp C N outStart x m wBits r)).take W = List.ofFn wBits := by
  dsimp only
  have htakeWR : (List.ofFn (pdqmaPostState K V_pcp C N outStart x m wBits r)).take
        (fiberWitLen K N x.length + fiberCoinsLen K C N x.length) =
      List.ofFn wBits ++ List.ofFn r := by
    apply List.ext_getElem (by simp [Nat.min_eq_left hWR])
    intro i hi _
    simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hWR] at hi
    rw [List.getElem_take, List.getElem_ofFn]
    by_cases h1 : i < fiberWitLen K N x.length
    · rw [List.getElem_append_left (by simpa using h1), List.getElem_ofFn]
      simp only [pdqmaPostState, h1, ↓reduceDIte]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h1)]
      simp only [List.length_ofFn, List.getElem_ofFn, pdqmaPostState, h1, hi, ↓reduceDIte]
  have htakeW : (List.ofFn (pdqmaPostState K V_pcp C N outStart x m wBits r)).take
        (fiberWitLen K N x.length) = List.ofFn wBits := by
    have h1 : (List.ofFn (pdqmaPostState K V_pcp C N outStart x m wBits r)).take
          (fiberWitLen K N x.length) =
        ((List.ofFn (pdqmaPostState K V_pcp C N outStart x m wBits r)).take
          (fiberWitLen K N x.length + fiberCoinsLen K C N x.length)).take
          (fiberWitLen K N x.length) := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
    rw [h1, htakeWR, List.take_left' List.length_ofFn]
  have hρ_eq : ((List.ofFn (pdqmaPostState K V_pcp C N outStart x m wBits r)).drop
        (fiberWitLen K N x.length)).take (min (C x.length) (V_pcp.coins x)) =
      (List.ofFn r).take (V_pcp.coins x) := by
    rw [Nat.min_eq_right hC_ge]
    have hle : fiberWitLen K N x.length + V_pcp.coins x ≤
        fiberWitLen K N x.length + fiberCoinsLen K C N x.length := by
      rw [fiberCoinsLen_eq]; omega
    have h1 : ((List.ofFn (pdqmaPostState K V_pcp C N outStart x m wBits r)).drop
            (fiberWitLen K N x.length)).take (V_pcp.coins x) =
        (((List.ofFn (pdqmaPostState K V_pcp C N outStart x m wBits r)).take
            (fiberWitLen K N x.length + fiberCoinsLen K C N x.length)).drop
            (fiberWitLen K N x.length)).take (V_pcp.coins x) := by
      simp only [List.take_drop, List.take_take, Nat.min_eq_left hle]
    rw [h1, htakeWR, List.drop_left' List.length_ofFn]
  have hv_eq :
      extractDirsNat (fiberPrime K N x.length) (fiberRandBits K N x.length) (N x.length)
          ((List.ofFn (pdqmaPostState K V_pcp C N outStart x m wBits r)).drop
            (fiberWitLen K N x.length + C x.length)) =
        extractDirsNat (fiberPrime K N x.length) (fiberRandBits K N x.length) (N x.length)
          ((List.ofFn r).drop (C x.length)) := by
    rw [extractDirsNat_drop_eq _ _ _ (C x.length) (fiberWitLen K N x.length) _
      (by rw [List.length_ofFn]; rw [fiberCoinsLen_eq] at hWR; omega)]
    have hR_eq : fiberWitLen K N x.length +
          (C x.length + 4 * N x.length * fiberRandBits K N x.length) =
        fiberWitLen K N x.length + fiberCoinsLen K C N x.length := rfl
    rw [hR_eq, htakeWR, ← List.drop_drop, List.drop_left' List.length_ofFn]
  exact ⟨hρ_eq, hv_eq, htakeW⟩

theorem pdqmaOutBits_eq_cons (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N : ℕ → ℕ) (x : List Bool) (hC_ge : V_pcp.coins x ≤ C x.length)
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) :
    let p := fiberPrime K N x.length
    let b := fiberElemBits K N x.length
    let B := fiberRandBits K N x.length
    let NN := N x.length
    let ρ := (List.ofFn r).take (V_pcp.coins x)
    let U_nat := buildFiberBasisNat K V_pcp p B NN x ρ ((List.ofFn r).drop (C x.length))
    let zRaw := unpackRawUnaryList p b NN ((List.ofFn wBits).take (NN * b))
    let zOk := zRaw.all fun a => decide (a < p)
    let res := canonRepNat p U_nat (queryToFieldVec NN ((V_pcp.queries (x, ρ)).getD 0 0)) zRaw
    pdqmaOutBits K V_pcp C N x wBits r = (res.1 && zOk) :: packNatList p b res.2 := by
  dsimp only
  have hlen_inp : (List.ofFn wBits ++ List.ofFn r).length = fiberInLen K C N x.length := by
    simp only [List.length_append, List.length_ofFn, fiberInLen_eq]
  have htake_inp : ((List.ofFn wBits ++ List.ofFn r) ++ x).take (fiberInLen K C N x.length) =
      List.ofFn wBits ++ List.ofFn r := List.take_left' hlen_inp
  have hdrop_inp : ((List.ofFn wBits ++ List.ofFn r) ++ x).drop (fiberInLen K C N x.length) = x :=
    List.drop_left' hlen_inp
  have htake_z : (List.ofFn wBits ++ List.ofFn r).take (N x.length * fiberElemBits K N x.length) =
      (List.ofFn wBits).take (N x.length * fiberElemBits K N x.length) :=
    List.take_append_of_le_length (by rw [List.length_ofFn, fiberWitLen_eq]; nlinarith)
  have hdrop_ρ : ((List.ofFn wBits ++ List.ofFn r).drop (fiberWitLen K N x.length)).take
      (min (C x.length) (V_pcp.coins x)) = (List.ofFn r).take (V_pcp.coins x) := by
    rw [List.drop_left' List.length_ofFn, Nat.min_eq_right hC_ge]
  have hdrop_v : (List.ofFn wBits ++ List.ofFn r).drop (fiberWitLen K N x.length + C x.length) =
      (List.ofFn r).drop (C x.length) := by
    rw [← List.drop_drop, List.drop_left' List.length_ofFn]
  unfold pdqmaOutBits; rw [fiberMapBits_eq]; dsimp only
  rw [htake_inp, hdrop_inp, htake_z, hdrop_ρ, hdrop_v]

theorem buildFiberBasisNat_spec {K p B NN : ℕ} [Fact p.Prime]
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K)) (x ρ vBits : List Bool) :
    let dirs := extractDirsNat p B NN vBits
    let qs := V_pcp.queries (x, ρ)
    let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
    let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
    let U_nat := buildFiberBasisNat K V_pcp p B NN x ρ vBits
    let U := rrefBasis [w' - w, listToVec p dirs.1, listToVec p dirs.2.1,
      listToVec p dirs.2.2.1, listToVec p dirs.2.2.2]
    (∀ row ∈ U_nat, row.1 < NN ∧ row.2.length = NN) ∧
    basisToZMod (N := NN) p U_nat = U ∧
    U_nat.length ≤ 5 := by
  intro dirs qs w w' U_nat U
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hw'_len : (queryToFieldVec NN (qs.getD 1 0)).length = NN := length_queryToFieldVec _ _
  have hdiff_len : (vecSubMod p (queryToFieldVec NN (qs.getD 1 0))
      (queryToFieldVec NN (qs.getD 0 0))).length = NN := by rw [vecSubMod_length, hw'_len]
  have hd1 : dirs.1.length = NN := length_unpackUnaryList _ _ _ _
  have hd2 : dirs.2.1.length = NN := length_unpackUnaryList _ _ _ _
  have hd3 : dirs.2.2.1.length = NN := length_unpackUnaryList _ _ _ _
  have hd4 : dirs.2.2.2.length = NN := length_unpackUnaryList _ _ _ _
  have hU_wf : ∀ row ∈ U_nat, row.1 < NN ∧ row.2.length = NN := by
    dsimp only [U_nat]; rw [buildFiberBasisNat_eq]
    exact rrefBasis5Nat_wf hdiff_len hd1 hd2 hd3 hd4
  have hU_eq : basisToZMod (N := NN) p U_nat = U := by
    dsimp only [U_nat]; rw [buildFiberBasisNat_eq]
    rw [basisToZMod_rrefBasis5Nat hdiff_len hd1 hd2 hd3 hd4,
      listToVec_vecSubMod hp_pos hw'_len, listToVec_queryToFieldVec, listToVec_queryToFieldVec]
  have hU_le5 : U_nat.length ≤ 5 := by
    rw [← basisToZMod_length U_nat hU_wf, hU_eq]
    have hstep (V : List (Fin NN × (Fin NN → ZMod p))) (v : Fin NN → ZMod p) :
        (insertRREF V v).length ≤ V.length + 1 := by
      rw [insertRREF_eq]; dsimp only; cases firstNonzero (reduceByBasis V v) <;> simp
    have hfold : ∀ (ds : List (Fin NN → ZMod p)) (V : List (Fin NN × (Fin NN → ZMod p))),
        (ds.foldl insertRREF V).length ≤ V.length + ds.length := by
      intro ds; induction ds with
      | nil => intro V; simp
      | cons d ds ih =>
        intro V; simp only [List.foldl_cons, List.length_cons]
        exact (ih _).trans (by have := hstep V d; omega)
    exact (hfold _ []).trans (by simp)
  exact ⟨hU_wf, hU_eq, hU_le5⟩

theorem pdqmaOutBits_spec (K : ℕ) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (C N : ℕ → ℕ) (x : List Bool) {p : ℕ} [Fact p.Prime] (hp_eq : p = fiberPrime K N x.length)
    (hC_ge : V_pcp.coins x ≤ C x.length)
    (wBits : Fin (fiberWitLen K N x.length) → Bool)
    (r : Fin (fiberCoinsLen K C N x.length) → Bool) :
    let n := x.length
    let b := fiberElemBits K N n
    let B := fiberRandBits K N n
    let NN := N n
    let ρ := (List.ofFn r).take (V_pcp.coins x)
    let dirs := extractDirsNat p B NN ((List.ofFn r).drop (C n))
    let v0 := listToVec (N := NN) p dirs.1
    let v1 := listToVec (N := NN) p dirs.2.1
    let v2 := listToVec (N := NN) p dirs.2.2.1
    let v3 := listToVec (N := NN) p dirs.2.2.2
    let qs := V_pcp.queries (x, ρ)
    let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
    let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
    let U_nat := buildFiberBasisNat K V_pcp p B NN x ρ ((List.ofFn r).drop (C n))
    let U := rrefBasis [w' - w, v0, v1, v2, v3]
    let zRaw := unpackRawUnaryList p b NN ((List.ofFn wBits).take (NN * b))
    let zOk := zRaw.all fun a => decide (a < p)
    let z := listToVec (N := NN) p zRaw
    (∀ row ∈ U_nat, row.1 < NN ∧ row.2.length = NN) ∧
    basisToZMod (N := NN) p U_nat = U ∧
    U_nat.length ≤ 5 ∧
    (pdqmaOutBits K V_pcp C N x wBits r).getD 0 false = ((canonRep U w z).1 && zOk) ∧
    unpackRawUnaryList p b NN (((pdqmaOutBits K V_pcp C N x wBits r).drop 1).take (NN * b)) =
      (canonRepNat p U_nat (queryToFieldVec NN (qs.getD 0 0)) zRaw).2 ∧
    (pdqmaOutBits K V_pcp C N x wBits r).length = fiberOutLen K N n := by
  intro n b B NN ρ dirs v0 v1 v2 v3 qs w w' U_nat U zRaw zOk z
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hb_lt : p < 2 ^ b := hp_eq ▸ fiberPrime_lt_two_pow_elemBits K N n
  obtain ⟨hU_wf, hU_eq, hU_le5⟩ :=
    buildFiberBasisNat_spec (p := p) (B := B) (NN := NN) V_pcp x ρ ((List.ofFn r).drop (C n))
  have hw_len : (queryToFieldVec NN (qs.getD 0 0)).length = NN := length_queryToFieldVec _ _
  have hcr := canonRepNat_eq_canonRep (p := p) U_nat hU_wf hw_len
    (length_unpackRawUnaryList p b NN ((List.ofFn wBits).take (NN * b)))
  rw [hU_eq, listToVec_queryToFieldVec] at hcr
  have hout_eq : pdqmaOutBits K V_pcp C N x wBits r =
      ((canonRepNat p U_nat (queryToFieldVec NN (qs.getD 0 0)) zRaw).1 && zOk) ::
        packNatList p b (canonRepNat p U_nat (queryToFieldVec NN (qs.getD 0 0)) zRaw).2 := by
    have h := pdqmaOutBits_eq_cons K V_pcp C N x hC_ge wBits r
    dsimp only at h
    rw [← hp_eq] at h
    exact h
  have hbit0 : (pdqmaOutBits K V_pcp C N x wBits r).getD 0 false = ((canonRep U w z).1 && zOk) := by
    rw [hout_eq, List.getD_eq_getElem _ _ (Nat.zero_lt_succ _), List.getElem_cons_zero, hcr.1]
  have hpack_up :
      unpackRawUnaryList p b NN (((pdqmaOutBits K V_pcp C N x wBits r).drop 1).take (NN * b)) =
        (canonRepNat p U_nat (queryToFieldVec NN (qs.getD 0 0)) zRaw).2 := by
    rw [hout_eq]
    simp only [List.drop_succ_cons, List.drop_zero]
    have hlen_e : (canonRepNat p U_nat (queryToFieldVec NN (qs.getD 0 0)) zRaw).2.length = NN := by
      rw [canonRepNat_length, length_unpackRawUnaryList]
    have hlen_p : (packNatList p b
        (canonRepNat p U_nat (queryToFieldVec NN (qs.getD 0 0)) zRaw).2).length = NN * b := by
      rw [length_packNatList hp_pos hb_lt, hlen_e]
    rw [List.take_of_length_le hlen_p.le]
    have hup := unpackRawUnaryList_packNatList_append hp_pos hb_lt
      (canonRepNat p U_nat (queryToFieldVec NN (qs.getD 0 0)) zRaw).2
      (canonRepNat_mem_lt hp_pos _ _ _) []
    rw [hlen_e, List.append_nil] at hup
    exact hup
  have hlen_out : (pdqmaOutBits K V_pcp C N x wBits r).length = fiberOutLen K N n :=
    length_fiberMapBits K V_pcp C N (x.length, (List.ofFn wBits ++ List.ofFn r) ++ x)
  exact ⟨hU_wf, hU_eq, hU_le5, hbit0, hpack_up, hlen_out⟩

private def initRState (W R m : ℕ) (wBits : Fin W → Bool) (r : Fin R → Bool) : Fin m → Bool :=
  fun j =>
    if h1 : j.val < W then wBits ⟨j.val, h1⟩
    else if _h2 : j.val < W + R then r ⟨j.val - W, by omega⟩
    else false

private theorem coinFlip_branch_eq_sum_ket (W R anc : ℕ) (hWR : W + R ≤ W + anc)
    (φ : Qubits W) (r : Fin R → Bool) :
    (WithLp.toLp 2 fun s : Fin (W + anc) → Bool =>
      if ∀ i : Fin R, s ⟨W + i.val, by omega⟩ = r i then
        (witnessInitState (anc := anc) φ).ofLp
          (fun j => if W ≤ j.val ∧ j.val < W + R then false else s j)
      else 0) =
    ∑ wBits : Fin W → Bool, φ.ofLp wBits • ket (initRState W R (W + anc) wBits r) := by
  ext s
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply,
    mul_ite, mul_one, mul_zero]
  by_cases hs : s = initRState W R (W + anc) (fun i : Fin W => s ⟨i.val, by omega⟩) r
  · have hr_ok : ∀ i : Fin R, s ⟨W + i.val, by omega⟩ = r i := fun i => by
      rw [hs]; dsimp only [initRState]
      simp only [show ¬ W + i.val < W by omega, show W + i.val < W + R by omega, ↓reduceDIte]
      exact congrArg r (Fin.ext (by dsimp only; omega))
    rw [ite_eq_left_of_eq_true _ _ (eq_true hr_ok)]
    have hzero_rest : AgreeOff (Fin.castLEEmb (Nat.le_add_right W anc))
        (fun j => if W ≤ j.val ∧ j.val < W + R then false else s j) (fun _ => false) := by
      intro j hj
      have hge : W ≤ j.val := by by_contra hlt; exact hj ⟨j.val, by omega⟩ (Fin.ext rfl)
      dsimp only; split_ifs with hwr
      · rfl
      · rw [hs]; dsimp only [initRState]
        simp [show ¬ j.val < W by omega, show ¬ j.val < W + R by omega]
    have hwit_val : (witnessInitState (anc := anc) φ).ofLp
        (fun j => if W ≤ j.val ∧ j.val < W + R then false else s j) =
        φ.ofLp (fun i : Fin W => s ⟨i.val, by omega⟩) := by
      rw [witnessInitState_eq, embedState_apply, ite_eq_left_of_eq_true _ _ (eq_true hzero_rest)]
      exact congrArg φ.ofLp (funext fun i => ite_eq_right_of_eq_false _ _ (eq_false (by
        have := i.isLt
        simp only [Fin.castLEEmb_apply, Fin.val_castLE]; omega)))
    rw [hwit_val, Finset.sum_eq_single (fun i : Fin W => s ⟨i.val, by omega⟩)]
    · simp [hs.symm]
    · intro w₁ _ hne
      have hne' : s ≠ initRState W R (W + anc) w₁ r := fun h => hne (funext fun i => by
        have := congrFun h ⟨i.val, by omega⟩; simpa [initRState, i.isLt] using this.symm)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hnot_any : ∀ w₁ : Fin W → Bool, s ≠ initRState W R (W + anc) w₁ r := fun w₁ h => hs (by
      have hrec : (fun i : Fin W => initRState W R (W + anc) w₁ r ⟨i.val, by omega⟩) = w₁ :=
        funext fun i => by simp [initRState, i.isLt]
      rw [h, hrec])
    rw [Finset.sum_eq_zero fun w₁ _ => by simp [hnot_any w₁]]
    split_ifs with hr_ok
    · have hnot_z : ¬ AgreeOff (Fin.castLEEmb (Nat.le_add_right W anc))
          (fun j => if W ≤ j.val ∧ j.val < W + R then false else s j) (fun _ => false) := by
        intro hall; apply hs; funext j
        by_cases h1 : j.val < W
        · simp [initRState, h1]
        · by_cases h2 : j.val < W + R
          · simp only [initRState, h1, h2, ↓reduceDIte]
            have := hr_ok ⟨j.val - W, by omega⟩
            rwa [show (⟨W + (j.val - W), by omega⟩ : Fin (W + anc)) = j from
              Fin.ext (by dsimp; omega)] at this
          · simp only [initRState, h1, h2, ↓reduceDIte]
            have := hall j fun a ha => by have := congrArg Fin.val ha; dsimp at this; omega
            simpa [show ¬ (W ≤ j.val ∧ j.val < W + R) by omega] using this
      rw [witnessInitState_eq, embedState_apply, ite_eq_right_of_eq_false _ _ (eq_false hnot_z)]
    · rfl

private theorem proj_postSum_eq_smul_branch (W OS outL m : ℕ) (hOS : OS + outL ≤ m)
    (c : ℂ) (φ : Qubits W)
    (post : (Fin W → Bool) → Fin m → Bool)
    (hpost_inj : Function.Injective post)
    (outVec : (Fin W → Bool) → Fin outL → Bool)
    (hpost_out : ∀ wBits (i : Fin outL), post wBits ⟨OS + i.val, by omega⟩ = outVec wBits i)
    (yOut : Fin outL → Bool) :
    (WithLp.toLp 2 fun s : Fin m → Bool =>
      if ∀ i : Fin outL, s ⟨OS + i.val, by omega⟩ = yOut i then
        (c • ∑ wBits : Fin W → Bool, φ.ofLp wBits • ket (post wBits)).ofLp s
      else 0) =
    c • (WithLp.toLp 2 fun s : Fin m → Bool =>
      ∑ wBits ∈ Finset.univ.filter (fun wBits => outVec wBits = yOut),
        φ.ofLp wBits * (ket (post wBits)).ofLp s) := by
  classical
  ext s
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, ket_apply, mul_ite, mul_one, mul_zero]
  by_cases hex : ∃ wBits, outVec wBits = yOut ∧ post wBits = s
  · obtain ⟨w₀, hw₀_out, hw₀_post⟩ := hex
    have hy_ok : ∀ i : Fin outL, s ⟨OS + i.val, by omega⟩ = yOut i := fun i => by
      rw [← hw₀_post, hpost_out, hw₀_out]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hy_ok)]
    congr 1
    have hL : (∑ wBits : Fin W → Bool, if s = post wBits then φ.ofLp wBits else 0) = φ.ofLp w₀ := by
      rw [Finset.sum_eq_single w₀]
      · simp [hw₀_post]
      · intro w₁ _ hne
        have hne' : s ≠ post w₁ := fun h => hne (hpost_inj (hw₀_post.trans h)).symm
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ w₀) h
    have hR : (∑ wBits ∈ Finset.univ.filter (fun wBits => outVec wBits = yOut),
        if s = post wBits then φ.ofLp wBits else 0) = φ.ofLp w₀ := by
      rw [Finset.sum_eq_single w₀]
      · simp [hw₀_post]
      · intro w₁ _ hne
        have hne' : s ≠ post w₁ := fun h => hne (hpost_inj (hw₀_post.trans h)).symm
        simp [hne']
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀_out⟩) h
    rw [hL, hR]
  · have hzero_rhs :
        (∑ wBits ∈ Finset.univ.filter (fun wBits => outVec wBits = yOut),
          if s = post wBits then φ.ofLp wBits else 0) = 0 :=
      Finset.sum_eq_zero fun w₁ hw₁ => by
        have hne : s ≠ post w₁ := fun h => hex ⟨w₁, (Finset.mem_filter.mp hw₁).2, h.symm⟩
        simp [hne]
    rw [hzero_rhs, mul_zero]
    split_ifs with hy_ok
    · rw [Finset.sum_eq_zero]
      · ring
      · intro w₁ _
        by_cases hs : s = post w₁
        · exfalso; apply hex
          refine ⟨w₁, funext fun i => ?_, hs.symm⟩
          have hi := hy_ok i; rw [hs, hpost_out] at hi; exact hi
        · simp [hs]
    · rfl

/-- Exact Phase-1 branch decomposition of `(pdqmaLowerVerifier ...).acceptProb x φ`. -/
theorem pdqmaLower_acceptProb_eq (K : ℕ) (hK : 0 < K)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (hV_pt : V_pcp.PolyTime encBits (encFin K))
    (C N outStart : ℕ → ℕ) (gen : List Bool → List GateCode)
    (hC_pt : ComputableInPolyTime C encUnary encUnary)
    (hN_pt : ComputableInPolyTime N encUnary encUnary)
    (hOS_pt : ComputableInPolyTime outStart encUnary encUnary)
    (hgen_pt : ComputableInPolyTime gen encBits (encList encGateCode))
    (hOS_ge : ∀ n, fiberInLen K C N n + n + 1 ≤ outStart n)
    (hgen_cls : ∀ x W, outStart x.length + fiberOutLen K N x.length ≤ W →
      GateCode.IsClassical W (gen x))
    (hgen_sem : ∀ (x : List Bool) (W : ℕ), outStart x.length + fiberOutLen K N x.length ≤ W →
      ∀ (X : Fin W → Bool),
      (∀ p, fiberInLen K C N x.length ≤ p → p < outStart x.length → readBit X p = false) →
      let inp := (List.range (fiberInLen K C N x.length)).map (readBit X)
      ∀ p, readBit (GateCode.classicalRun (gen x) X) p =
        if outStart x.length ≤ p ∧ p < outStart x.length + fiberOutLen K N x.length then
          readBit X p ^^ (fiberMapBits K V_pcp C N (x.length, inp ++ x)).getD
            (p - outStart x.length) false
        else readBit X p)
    (x : List Bool) (φ : Qubits (fiberWitLen K N x.length)) :
    let V := pdqmaLowerVerifier K hK V_pcp hV_pt C N outStart gen hC_pt hN_pt hOS_pt hgen_pt
      hOS_ge hgen_cls
    V.acceptProb x φ =
      (1 / (2 : ℝ) ^ (fiberCoinsLen K C N x.length)) *
        ∑ r : Fin (fiberCoinsLen K C N x.length) → Bool,
          ∑ yOut : Fin (fiberOutLen K N x.length) → Bool,
            branchAcceptWeight (q := pdqmaSamples K N x.length) V.accept x
              (pdqmaBranchVec K V_pcp C N outStart x (V.width x.length) φ r yOut) := by
  intro V
  let n := x.length; let W := fiberWitLen K N n; let R := fiberCoinsLen K C N n
  let OS := outStart n; let outL := fiberOutLen K N n; let oneW := OS + outL
  let scrW := oneW + 1; let anc := pdqmaTotalWidth K N outStart n - W; let m := W + anc
  have hOS_in : W + R + n + 1 ≤ OS := hOS_ge n
  have hm_eq : m = oneW + 2 := Nat.add_sub_of_le (by unfold pdqmaTotalWidth; omega)
  have honeW_lt : oneW < m := by omega
  have hscrW_lt : scrW < m := by omega
  have hψ0 : ∀ i : Fin R, ∀ s : Fin m → Bool,
      s ⟨W + i.val, by omega⟩ = true → (witnessInitState (anc := anc) φ).ofLp s = 0 := by
    intro i s hs
    have hnot : ¬ AgreeOff (Fin.castLEEmb (Nat.le_add_right W anc)) s (fun _ => false) := fun h =>
      Bool.noConfusion <| hs.symm.trans <| h ⟨W + i.val, by omega⟩ fun a ha => by
        have := congrArg Fin.val ha; dsimp at this; omega
    rw [witnessInitState_eq, embedState_apply, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  refine (PDQPVerifier.acceptProb_eq V x φ).trans ?_
  change (List.map (branchAcceptWeight (q := pdqmaSamples K N x.length) V.accept x)
      (evalBranches m (pdqmaLowerGates K C N outStart gen x)
        (witnessInitState (anc := anc) φ))).sum =
    (1 / (2 : ℝ) ^ R) * ∑ r : Fin R → Bool, ∑ yOut : Fin outL → Bool,
      branchAcceptWeight (q := pdqmaSamples K N x.length) V.accept x
        (pdqmaBranchVec K V_pcp C N outStart x m φ r yOut)
  unfold pdqmaLowerGates; dsimp only
  rw [evalBranches_append, evalBranches_append, evalBranches_append]
  have hU4_eval (ψ : Qubits m) :
      evalBranches m (List.replicate 4 (.rotPi8 oneW)) ψ =
        [evalUnitary m (List.replicate 4 (.rotPi8 oneW)) ψ] := by
    rw [evalUnitary_replicate_rotPi8, Nat.cast_ofNat]
    simp only [List.replicate_succ, List.replicate_zero, evalBranches_rotPi8, evalBranches_nil]
    rw [applySingleGate_mul, applySingleGate_mul, applySingleGate_mul]
    congr 2
    change rotGate (π / 8) * rotGate (π / 8) * rotGate (π / 8) * rotGate (π / 8) =
      rotGate (4 * (π / 8))
    rw [rotGate_add, rotGate_add, rotGate_add]
    congr 1; ring
  have hUc : IsUnitaryList (compileCodes oneW scrW (gen x)) := isUnitaryList_compileCodes _ _ _
  have hflat (bs : List (Qubits m)) (F : Qubits m → ℝ) :
      ((bs.flatMap fun ψ => evalBranches m (measureBlockGates OS outL) ψ).map F).sum =
        (bs.map fun ψ => ((evalBranches m (measureBlockGates OS outL) ψ).map F).sum).sum := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  have hflatU (bs : List (Qubits m)) (gs : List PDQPGate) (hgs : IsUnitaryList gs) :
      bs.flatMap (evalBranches m gs) = bs.map (evalUnitary m gs) := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [List.flatMap_cons, evalBranches_of_isUnitaryList m hgs, ih]
  have hflatU4 (bs : List (Qubits m)) :
      bs.flatMap (evalBranches m (List.replicate 4 (.rotPi8 oneW))) =
        bs.map (evalUnitary m (List.replicate 4 (.rotPi8 oneW))) := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons, hU4_eval, List.singleton_append, ih, List.map_cons]
  rw [hflat, hflatU _ _ hUc, hflatU4, List.map_map, List.map_map]
  rw [sum_map_evalBranches_coinFlipGates (h := by omega) hψ0]
  have hcoeff_sq : ‖((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ R)‖ ^ 2 = 1 / (2 : ℝ) ^ R := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, inv_pow,
      ← pow_mul, mul_comm R 2, pow_mul, Real.sq_sqrt (by norm_num), one_div]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  dsimp only [Function.comp_apply]
  let initR (wBits : Fin W → Bool) : Fin m → Bool := initRState W R m wBits r
  have hcoin_eq :
      (WithLp.toLp 2 fun s : Fin m → Bool =>
        if ∀ i : Fin R, s ⟨W + i.val, by omega⟩ = r i then
          (witnessInitState (anc := anc) φ).ofLp
            (fun j => if W ≤ j.val ∧ j.val < W + R then false else s j)
        else 0) =
      ∑ wBits : Fin W → Bool, φ.ofLp wBits • ket (initR wBits) :=
    coinFlip_branch_eq_sum_ket W R anc (by omega) φ r
  rw [hcoin_eq, evalUnitary_smul, evalUnitary_smul, evalUnitary_sum, evalUnitary_sum]
  have hterm (wBits : Fin W → Bool) :
      evalUnitary m (compileCodes oneW scrW (gen x))
        (evalUnitary m (List.replicate 4 (.rotPi8 oneW)) (φ.ofLp wBits • ket (initR wBits))) =
      φ.ofLp wBits • ket (pdqmaPostState K V_pcp C N outStart x m wBits r) := by
    rw [evalUnitary_smul, evalUnitary_smul]
    congr 1
    have hinit_ge (k : ℕ) (hk : k < m) (hge : W + R ≤ k) : initR wBits ⟨k, hk⟩ = false := by
      dsimp only [initR, initRState]
      simp [show ¬ k < W by omega, show ¬ k < W + R by omega]
    rw [evalUnitary_four_rotPi8_ket honeW_lt (hinit_ge oneW honeW_lt (by dsimp only [oneW]; omega))]
    let X' := Function.update (initR wBits) ⟨oneW, honeW_lt⟩ true
    have hX'1 : X' ⟨oneW, honeW_lt⟩ = true := Function.update_self _ _ _
    have hX's : X' ⟨scrW, hscrW_lt⟩ = false := by
      have hne : (⟨scrW, hscrW_lt⟩ : Fin m) ≠ ⟨oneW, honeW_lt⟩ :=
        Fin.ne_of_val_ne (by dsimp only [scrW]; omega)
      dsimp only [X']; rw [Function.update_of_ne hne]
      exact hinit_ge scrW hscrW_lt (by dsimp only [scrW, oneW]; omega)
    rw [evalUnitary_compileCodes_ket (by dsimp only [scrW]; omega) hscrW_lt
      (hgen_cls x oneW le_rfl) hX'1 hX's]
    congr 1
    have hfin : fiberInLen K C N n = W + R := rfl
    have hOS_out_le : OS + outL ≤ m := by dsimp only [oneW] at honeW_lt; omega
    have hzero : ∀ p', fiberInLen K C N n ≤ p' → p' < OS → readBit X' p' = false := by
      intro p' hp1 hp2
      have hp'm : p' < m := by omega
      rw [readBit_of_lt X' hp'm]
      have hne : (⟨p', hp'm⟩ : Fin m) ≠ ⟨oneW, honeW_lt⟩ :=
        Fin.ne_of_val_ne (by dsimp only [oneW]; omega)
      dsimp only [X']; rw [Function.update_of_ne hne]
      exact hinit_ge p' hp'm (by omega)
    have hinp_eq : (List.range (fiberInLen K C N n)).map (readBit X') =
        List.ofFn wBits ++ List.ofFn r := by
      apply List.ext_getElem (by rw [List.length_map, List.length_range, List.length_append,
        List.length_ofFn, List.length_ofFn, hfin])
      intro i hi _
      rw [List.length_map, List.length_range] at hi
      have him : i < m := by omega
      rw [List.getElem_map, List.getElem_range, readBit_of_lt X' him]
      have hne : (⟨i, him⟩ : Fin m) ≠ ⟨oneW, honeW_lt⟩ :=
        Fin.ne_of_val_ne (by dsimp only [oneW]; omega)
      dsimp only [X']; rw [Function.update_of_ne hne]
      by_cases h1 : i < W
      · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact h1), List.getElem_ofFn]
        dsimp only [initR, initRState]; simp only [h1, ↓reduceDIte]
      · rw [List.getElem_append_right (by rw [List.length_ofFn]; exact Nat.le_of_not_lt h1)]
        have h2 : i < W + R := by omega
        simp only [List.length_ofFn, List.getElem_ofFn, initR, initRState, h1, h2, ↓reduceDIte]
    funext j
    have hsem := hgen_sem x m hOS_out_le X' hzero j.val
    rw [readBit_of_lt _ j.isLt, readBit_of_lt _ j.isLt, hinp_eq] at hsem
    rw [hsem]
    change (if OS ≤ j.val ∧ j.val < OS + outL then
        X' j ^^ (pdqmaOutBits K V_pcp C N x wBits r).getD (j.val - OS) false else X' j) =
      if h1 : j.val < W then wBits ⟨j.val, h1⟩
      else if h2 : j.val < W + R then r ⟨j.val - W, by omega⟩
      else if _h3 : OS ≤ j.val ∧ j.val < OS + outL then
        (pdqmaOutBits K V_pcp C N x wBits r).getD (j.val - OS) false
      else if j.val = OS + outL then true else false
    by_cases h3 : OS ≤ j.val ∧ j.val < OS + outL
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
      have hX'j : X' j = false := by
        have hne : j ≠ ⟨oneW, honeW_lt⟩ := Fin.ne_of_val_ne (by dsimp only [oneW]; omega)
        dsimp only [X']; rw [Function.update_of_ne hne]
        exact hinit_ge j.val j.isLt (by omega)
      rw [hX'j, Bool.false_xor]
      rw [dite_eq_right (show ¬ j.val < W by omega),
        dite_eq_right (show ¬ j.val < W + R by omega), dite_eq_left h3]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
      by_cases h1 : j.val < W
      · have hne : j ≠ ⟨oneW, honeW_lt⟩ := Fin.ne_of_val_ne (by dsimp only [oneW]; omega)
        rw [dite_eq_left h1]; dsimp only [X']
        rw [Function.update_of_ne hne]; dsimp only [initR, initRState]; rw [dite_eq_left h1]
      · rw [dite_eq_right h1]
        by_cases h2 : j.val < W + R
        · have hne : j ≠ ⟨oneW, honeW_lt⟩ := Fin.ne_of_val_ne (by dsimp only [oneW]; omega)
          rw [dite_eq_left h2]; dsimp only [X']
          rw [Function.update_of_ne hne]; dsimp only [initR, initRState]
          rw [dite_eq_right h1, dite_eq_left h2]
        · rw [dite_eq_right h2, dite_eq_right h3]
          by_cases h4 : j.val = oneW
          · have hjeq : j = ⟨oneW, honeW_lt⟩ := Fin.ext h4
            rw [hjeq]; dsimp only [X']; rw [Function.update_self]
            exact (ite_eq_left_of_eq_true _ _ (eq_true rfl)).symm
          · have hne : j ≠ ⟨oneW, honeW_lt⟩ := Fin.ne_of_val_ne h4
            dsimp only [X']; rw [Function.update_of_ne hne, hinit_ge j.val j.isLt (by omega)]
            exact (ite_eq_right_of_eq_false _ _ (eq_false h4)).symm
  simp_rw [hterm]
  have hW_eq : fiberWitLen K N x.length = W := rfl
  have hR_eq : fiberCoinsLen K C N x.length = R := rfl
  have hOS_eq : outStart x.length = OS := rfl
  have hOS_out_le : OS + outL ≤ m := by dsimp only [oneW] at honeW_lt; omega
  rw [sum_map_evalBranches_measureBlockGates (h := hOS_out_le)]
  refine Finset.sum_congr rfl fun yOut _ => ?_
  have hproj_eq :
      (WithLp.toLp 2 fun s : Fin m → Bool =>
        if ∀ i : Fin outL, s ⟨OS + i.val, by omega⟩ = yOut i then
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ R •
            ∑ wBits : Fin W → Bool,
              φ.ofLp wBits • ket (pdqmaPostState K V_pcp C N outStart x m wBits r)).ofLp s
        else 0) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ R •
        pdqmaBranchVec K V_pcp C N outStart x m φ r yOut := by
    have h1 := proj_postSum_eq_smul_branch W OS outL m hOS_out_le
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ R) φ
      (fun wBits => pdqmaPostState K V_pcp C N outStart x m wBits r)
      (pdqmaPostState_injective K V_pcp C N outStart x (by rw [hW_eq]; omega) r)
      (fun wBits => pdqmaOutVec K V_pcp C N x wBits r)
      (fun wBits i => pdqmaPostState_out_eq K V_pcp C N outStart x
        (by rw [hW_eq, hR_eq, hOS_eq]; omega) hOS_out_le wBits r i.val i.isLt)
      yOut
    refine h1.trans (congrArg ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ R • ·) ?_)
    ext s
    rw [WithLp.ofLp_toLp]
    simp only [pdqmaBranchVec, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr (by ext wBits; simp) fun _ _ => rfl
  rw [hproj_eq, branchAcceptWeight_smul, hcoeff_sq]

end Papers.arxiv_2403_02543
