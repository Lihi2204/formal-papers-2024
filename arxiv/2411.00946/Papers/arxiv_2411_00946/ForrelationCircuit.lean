module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00946.ForrelationDist
public import Papers.arxiv_2411_00946.OracleBBBV

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit 2-Query Forrelation Quantum Circuit

Constructs the explicit 2-external-query `{H, X}` quantum circuit `forrBlockGates` on query
register `[qOff, qOff + m)`, half-selector wire `bWire`, phase-kickback target `tWire`, and
read-only prefix address wires `prefWires`. Proves that on computational basis input `ket X`,
`forrBlockGates` cleanly restores `bWire`, `tWire`, and all wires outside `[qOff, qOff + m)`, and
places exact amplitude `forrPhi m w` on `0^m` (`eval_forrBlockGates_ket`).

## Main definitions

* `Papers.arxiv_2411_00946.forrBlockGates`: 2-query Forrelation quantum circuit.
* `Papers.arxiv_2411_00946.forrBlockAmp`: exact final amplitudes of `forrBlockGates`.

## Main results

* `Papers.arxiv_2411_00946.extQueryCount_forrBlockGates`, `.proofQueryCount_forrBlockGates`
* `Papers.arxiv_2411_00946.wellFormed_forrBlockGates`
* `Papers.arxiv_2411_00946.eval_forrBlockGates_ket`
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib Cslib.Quantum Cslib.BitString
open scoped BigOperators

/-! ### Explicit 2-Query Forrelation Quantum Circuit (`forrBlockGates`) -/

/-- Explicit 2-query quantum circuit on query wires `[qOff, qOff + m)`, half-selector wire `bWire`,
phase-kickback target wire `tWire`, and read-only prefix address wires `prefWires`.
Measures `0^m` on `[qOff, qOff + m)` with exact probability `(forrPhi m w)^2` while restoring
`bWire`, `tWire`, and all wires outside `[qOff, qOff + m)` cleanly to their initial basis values. -/
@[expose] def forrBlockGates (prefWires : List ℕ) (qOff bWire tWire m : ℕ) :
    List DualOracleGateCode :=
  let addrWires := prefWires ++ [bWire] ++ List.range' qOff m
  (hadamardCodes qOff m).map .elem ++
  [.elem (false, tWire, []), .elem (true, tWire, [])] ++
  [.extQuery addrWires tWire] ++
  (hadamardCodes qOff m).map .elem ++
  [.elem (false, bWire, [])] ++
  [.extQuery addrWires tWire] ++
  (hadamardCodes qOff m).map .elem ++
  [.elem (true, tWire, []), .elem (false, tWire, [])] ++
  [.elem (false, bWire, [])]

/-- Explicit gate-list expansion of `forrBlockGates`. -/
theorem forrBlockGates_eq_append (prefWires : List ℕ) (qOff bWire tWire m : ℕ) :
    forrBlockGates prefWires qOff bWire tWire m =
      let addrWires := prefWires ++ [bWire] ++ List.range' qOff m
      (hadamardCodes qOff m).map .elem ++
      [.elem (false, tWire, []), .elem (true, tWire, [])] ++
      [.extQuery addrWires tWire] ++
      (hadamardCodes qOff m).map .elem ++
      [.elem (false, bWire, [])] ++
      [.extQuery addrWires tWire] ++
      (hadamardCodes qOff m).map .elem ++
      [.elem (true, tWire, []), .elem (false, tWire, [])] ++
      [.elem (false, bWire, [])] := rfl

@[simp] theorem extQueryCount_forrBlockGates (prefWires : List ℕ) (qOff bWire tWire m : ℕ) :
    DualOracleGateCode.extQueryCount (forrBlockGates prefWires qOff bWire tWire m) = 2 := by
  simp only [forrBlockGates, DualOracleGateCode.extQueryCount_append,
    DualOracleGateCode.extQueryCount_map_elem]
  rfl

@[simp] theorem proofQueryCount_forrBlockGates (prefWires : List ℕ) (qOff bWire tWire m : ℕ) :
    DualOracleGateCode.proofQueryCount (forrBlockGates prefWires qOff bWire tWire m) = 0 := by
  simp only [forrBlockGates, DualOracleGateCode.proofQueryCount_append,
    DualOracleGateCode.proofQueryCount_map_elem]
  rfl

theorem wellFormed_forrBlockGates {W qOff bWire tWire m : ℕ} {prefWires : List ℕ}
    (hpref_nd : prefWires.Nodup) (hpref_lt : ∀ i ∈ prefWires, i < W)
    (hpref_disj_q : ∀ i ∈ prefWires, ¬ (qOff ≤ i ∧ i < qOff + m))
    (hpref_b : bWire ∉ prefWires) (hpref_t : tWire ∉ prefWires)
    (hq_le : qOff + m ≤ W) (hb_lt : bWire < W) (ht_lt : tWire < W)
    (hb_disj_q : ¬ (qOff ≤ bWire ∧ bWire < qOff + m))
    (ht_disj_q : ¬ (qOff ≤ tWire ∧ tWire < qOff + m))
    (hbt : bWire ≠ tWire) :
    ∀ g ∈ forrBlockGates prefWires qOff bWire tWire m, g.WellFormed W := by
  have haddr_nd : (tWire :: (prefWires ++ [bWire] ++ List.range' qOff m)).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, List.mem_range', not_or]
      refine ⟨⟨hpref_t, Ne.symm hbt⟩, fun ⟨i, hi, heq⟩ => ht_disj_q ⟨by omega, by omega⟩⟩
    · rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hpref_nd, List.nodup_singleton _, fun a ha b hb heq => by
          rw [List.mem_singleton.mp hb] at heq; exact hpref_b (heq ▸ ha)⟩,
        List.nodup_range', fun a ha b hb heq => ?_⟩
      subst heq
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hb
      rcases List.mem_append.mp ha with hap | hab
      · exact hpref_disj_q _ hap ⟨by omega, by omega⟩
      · have heq := List.mem_singleton.mp hab
        exact hb_disj_q ⟨by omega, by omega⟩
  have haddr_lt : ∀ i ∈ tWire :: (prefWires ++ [bWire] ++ List.range' qOff m), i < W := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ht_lt
    · rcases List.mem_append.mp hi with hi | hi
      · rcases List.mem_append.mp hi with hi | hi
        · exact hpref_lt i hi
        · rw [List.mem_singleton.mp hi]; exact hb_lt
      · obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp hi; omega
  intro g hg
  simp only [forrBlockGates, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with (((((((((⟨c, hc, rfl⟩ | (rfl | rfl)) | rfl) | ⟨c, hc, rfl⟩) | rfl) | rfl) |
    ⟨c, hc, rfl⟩) | (rfl | rfl)) | rfl))
  · exact wellFormed_hadamardCodes hq_le c hc
  · simp [GateCode.WellFormed, ht_lt]
  · simp [GateCode.WellFormed, ht_lt]
  · exact ⟨haddr_nd, haddr_lt⟩
  · exact wellFormed_hadamardCodes hq_le c hc
  · simp [GateCode.WellFormed, hb_lt]
  · exact ⟨haddr_nd, haddr_lt⟩
  · exact wellFormed_hadamardCodes hq_le c hc
  · simp [GateCode.WellFormed, ht_lt]
  · simp [GateCode.WellFormed, ht_lt]
  · simp [GateCode.WellFormed, hb_lt]

/-- Amplitude of `forrBlockGates` at output basis state `z : Fin m → Bool` on block table `w`. -/
noncomputable def forrBlockAmp (m : ℕ) (w : ForrCoord m → Bool) (z : Fin m → Bool) : ℝ :=
  ((2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m))⁻¹ *
    ∑ v : Fin m → Bool, ∑ u : Fin m → Bool,
      signVal (u ⬝ᵥ v) * signVal (u ⬝ᵥ z) * signVal (w (false, v)) * signVal (w (true, u))

theorem forrBlockAmp_zero (m : ℕ) (w : ForrCoord m → Bool) :
    forrBlockAmp m w (fun _ => false) = forrPhi m w := by
  unfold forrBlockAmp; rw [forrPhi_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  have hz : u ⬝ᵥ (fun _ : Fin m => false) = false := by
    change u ⬝ᵥ (0 : Fin m → Bool) = false; rw [dotProduct_zero]; rfl
  rw [hz, signVal_false, mul_one]

/-- **Exact state evolution of `forrBlockGates`**: on any basis state `ket X` with `false` on
`[qOff, qOff + m)`, `bWire`, and `tWire`, `forrBlockGates` restores `bWire`, `tWire`, and all
wires outside `[qOff, qOff + m)` and maps `[qOff, qOff + m)` to `∑ z, forrBlockAmp m w z • |z⟩`,
where `w (b, v) = decide (pref ++ [b] ++ List.ofFn v ∈ O)`. -/
theorem eval_forrBlockGates_ket {W qOff bWire tWire m : ℕ} {prefWires : List ℕ}
    (O : Set (List Bool)) (y : List Bool) (X : Fin W → Bool)
    (hpref_nd : prefWires.Nodup) (hpref_lt : ∀ i ∈ prefWires, i < W)
    (hpref_disj_q : ∀ i ∈ prefWires, ¬ (qOff ≤ i ∧ i < qOff + m))
    (hpref_b : bWire ∉ prefWires) (hpref_t : tWire ∉ prefWires)
    (hq_le : qOff + m ≤ W) (hb_lt : bWire < W) (ht_lt : tWire < W)
    (hb_disj_q : ¬ (qOff ≤ bWire ∧ bWire < qOff + m))
    (ht_disj_q : ¬ (qOff ≤ tWire ∧ tWire < qOff + m))
    (hbt : bWire ≠ tWire)
    (hXq : ∀ i : Fin m, X (blockEmb qOff hq_le i) = false)
    (hXb : X ⟨bWire, hb_lt⟩ = false) (hXt : X ⟨tWire, ht_lt⟩ = false) :
    let _ := Classical.decPred (· ∈ O)
    let w : ForrCoord m → Bool := fun p =>
      decide (prefWires.map (readBit X) ++ [p.1] ++ List.ofFn p.2 ∈ O)
    Circuit.eval
        (DualOracleGateCode.toCircuit W O y (forrBlockGates prefWires qOff bWire tWire m))
        (ket X) =
      ∑ z : Fin m → Bool, ((forrBlockAmp m w z : ℝ) : ℂ) •
        ket (glue (blockEmb qOff hq_le) z X) := by
  classical
  intro _ w
  let hwf := wellFormed_forrBlockGates hpref_nd hpref_lt hpref_disj_q hpref_b hpref_t
    hq_le hb_lt ht_lt hb_disj_q ht_disj_q hbt
  have haddr_wf :
      (tWire :: (prefWires ++ [bWire] ++ List.range' qOff m)).Nodup ∧
      ∀ i ∈ tWire :: (prefWires ++ [bWire] ++ List.range' qOff m), i < W := by
    have hmem : DualOracleGateCode.extQuery (prefWires ++ [bWire] ++ List.range' qOff m) tWire ∈
        forrBlockGates prefWires qOff bWire tWire m := by simp [forrBlockGates]
    exact hwf _ hmem
  let bF : Fin W := ⟨bWire, hb_lt⟩
  let tF : Fin W := ⟨tWire, ht_lt⟩
  have hbtF : bF ≠ tF := fun h => hbt (congrArg Fin.val h)
  have hbq (i : Fin m) : blockEmb qOff hq_le i ≠ bF := fun h => by
    have hv := congrArg Fin.val h; simp only [blockEmb_apply_val, bF] at hv
    exact hb_disj_q ⟨by omega, by omega⟩
  have htq (i : Fin m) : blockEmb qOff hq_le i ≠ tF := fun h => by
    have hv := congrArg Fin.val h; simp only [blockEmb_apply_val, tF] at hv
    exact ht_disj_q ⟨by omega, by omega⟩
  -- Helper basis state: `X` with `v` on `[qOff, qOff+m)`, `b` on `bWire`, `t` on `tWire`.
  let st (v : Fin m → Bool) (b t : Bool) : Fin W → Bool :=
    Function.update (Function.update (glue (blockEmb qOff hq_le) v X) bF b) tF t
  have hst_ff (v : Fin m → Bool) : st v false false = glue (blockEmb qOff hq_le) v X := by
    funext i
    dsimp only [st]
    by_cases hi1 : i = tF
    · subst hi1
      rw [Function.update_self, glue_blockEmb_apply, dite_eq_right (by simpa [tF] using ht_disj_q)]
      exact hXt.symm
    · rw [Function.update_of_ne hi1]
      by_cases hi2 : i = bF
      · subst hi2
        rw [Function.update_self, glue_blockEmb_apply,
          dite_eq_right (by simpa [bF] using hb_disj_q)]
        exact hXb.symm
      · rw [Function.update_of_ne hi2]
  -- Phase-kickback minus state `|v, b, -⟩`.
  let ketM (v : Fin m → Bool) (b : Bool) : Qubits W :=
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (st v b false) - ket (st v b true))
  -- Step helpers.
  have hprep_t (v : Fin m → Bool) :
      Circuit.eval (Circuit.ofCodes W [(false, tWire, []), (true, tWire, [])])
        (ket (glue (blockEmb qOff hq_le) v X)) = ketM v false := by
    rw [show [(false, tWire, []), (true, tWire, [])] =
        [(false, tWire, [])] ++ [(true, tWire, [])] from rfl,
      Circuit.ofCodes_append, Circuit.eval_append, eval_notCode_ket ht_lt]
    obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? W (true, tWire, []) = some g :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨ht_lt, rfl⟩)
    have hC : Circuit.ofCodes W [(true, tWire, [])] = [g] := by simp [Circuit.ofCodes, hg]
    rw [hC, Circuit.eval_cons, Circuit.eval_nil, GateCode.eval_toPlacedGate_hadamard_ket hg ht_lt,
      Fintype.sum_bool]
    have hXt_g : glue (blockEmb qOff hq_le) v X tF = false := by
      rw [glue_blockEmb_apply, dite_eq_right (by simpa [tF] using ht_disj_q)]; exact hXt
    have hupd_eq (c : Bool) :
        Function.update (Function.update (glue (blockEmb qOff hq_le) v X) tF true) tF c =
          st v false c := by
      rw [Function.update_idem, ← hst_ff v]
      dsimp only [st]; rw [Function.update_idem]
    simp only [tF, hXt_g, Bool.not_false, Function.update_self, Bool.true_and, Bool.false_eq_true,
      ite_true, ite_false, one_mul, neg_one_mul, hupd_eq, ketM, smul_sub]
    rw [neg_smul, sub_eq_add_neg, add_comm]
  have huncomp_t (v : Fin m → Bool) :
      Circuit.eval (Circuit.ofCodes W [(true, tWire, []), (false, tWire, [])])
        (ketM v true) = ket (st v true false) := by
    rw [show [(true, tWire, []), (false, tWire, [])] =
        [(true, tWire, [])] ++ [(false, tWire, [])] from rfl,
      Circuit.ofCodes_append, Circuit.eval_append]
    obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? W (true, tWire, []) = some g :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨ht_lt, rfl⟩)
    have hC : Circuit.ofCodes W [(true, tWire, [])] = [g] := by simp [Circuit.ofCodes, hg]
    have hH : Circuit.eval [g] (ketM v true) = ket (st v true true) := by
      dsimp only [ketM]
      rw [map_smul, map_sub, Circuit.eval_cons, Circuit.eval_nil, Circuit.eval_cons,
        Circuit.eval_nil, GateCode.eval_toPlacedGate_hadamard_ket hg ht_lt,
        GateCode.eval_toPlacedGate_hadamard_ket hg ht_lt, Fintype.sum_bool, Fintype.sum_bool]
      have hu (b c : Bool) : Function.update (st v true b) tF c = st v true c := by
        dsimp only [st]; rw [Function.update_idem]
      have hst_t (b : Bool) : st v true b tF = b := by dsimp only [st]; rw [Function.update_self]
      simp only [tF, hst_t, hu, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false,
        ite_true, one_mul, neg_one_mul]
      have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 1 := by
        have h1 : (Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹) = 1 := by
          have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          have hne : Real.sqrt 2 ≠ 0 := by positivity
          field_simp [hne]; linarith
        exact_mod_cast h1
      have hsub : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (st v true true) +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (st v true false)) -
          ((-(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) • ket (st v true true) +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ket (st v true false)) =
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
            ket (st v true true) := by
        rw [neg_smul, add_smul]; abel
      rw [hsub, smul_smul, hinv2, one_smul]
    rw [hC, hH, eval_notCode_ket ht_lt]
    congr 1
    dsimp only [st, tF]; rw [Function.update_self, Function.update_idem]; rfl
  have hflip_b (v : Fin m → Bool) (b : Bool) (t : Bool) :
      Circuit.eval (Circuit.ofCodes W [(false, bWire, [])]) (ket (st v b t)) =
        ket (st v (!b) t) := by
    rw [eval_notCode_ket hb_lt]
    congr 1
    funext i
    dsimp only [st]
    by_cases hi1 : i = tF
    · subst hi1
      rw [Function.update_of_ne (Ne.symm hbtF), Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hi1]
      by_cases hi2 : i = bF
      · subst hi2
        rw [Function.update_self, Function.update_of_ne hbtF, Function.update_self,
          Function.update_self]
      · rw [Function.update_of_ne hi2, Function.update_of_ne hi1, Function.update_of_ne hi2,
          Function.update_of_ne hi2]
  have hflip_bM (v : Fin m → Bool) :
      Circuit.eval (Circuit.ofCodes W [(false, bWire, [])]) (ketM v false) = ketM v true := by
    dsimp only [ketM]
    rw [map_smul, map_sub, hflip_b, hflip_b]; rfl
  have hH_ketM (v : Fin m → Bool) (b : Bool) :
      Circuit.eval (Circuit.ofCodes W (hadamardCodes qOff m)) (ketM v b) =
        ∑ u : Fin m → Bool,
          ((((Real.sqrt 2)⁻¹ : ℝ) ^ m * signVal (v ⬝ᵥ u) : ℝ) : ℂ) • ketM u b := by
    have hH_st (t : Bool) :
        Circuit.eval (Circuit.ofCodes W (hadamardCodes qOff m)) (ket (st v b t)) =
          ∑ u : Fin m → Bool,
            ((((Real.sqrt 2)⁻¹ : ℝ) ^ m * signVal (v ⬝ᵥ u) : ℝ) : ℂ) • ket (st u b t) := by
      rw [eval_hadamardCodes_ket_any hq_le (st v b t)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hread : (fun i : Fin m => st v b t (blockEmb qOff hq_le i)) = v := funext fun i => by
        dsimp only [st]
        rw [Function.update_of_ne (htq i), Function.update_of_ne (hbq i), glue_blockEmb_apply]
        have hi : qOff ≤ (blockEmb qOff hq_le i : ℕ) ∧ (blockEmb qOff hq_le i : ℕ) < qOff + m := by
          simp [blockEmb_apply_val]; omega
        rw [dite_eq_left hi]
        congr 1; ext; simp [blockEmb_apply_val]
      have hglue : glue (blockEmb qOff hq_le) u (st v b t) = st u b t := by
        funext i
        dsimp only [st]
        by_cases hi : qOff ≤ (i : ℕ) ∧ (i : ℕ) < qOff + m
        · have hne_t : i ≠ tF := fun h => by subst h; exact ht_disj_q hi
          have hne_b : i ≠ bF := fun h => by subst h; exact hb_disj_q hi
          rw [glue_blockEmb_apply, dite_eq_left hi, Function.update_of_ne hne_t,
            Function.update_of_ne hne_b, glue_blockEmb_apply, dite_eq_left hi]
        · rw [glue_blockEmb_apply, dite_eq_right hi]
          by_cases h1 : i = tF
          · subst h1; simp
          · rw [Function.update_of_ne h1, Function.update_of_ne h1]
            by_cases h2 : i = bF
            · subst h2; simp
            · rw [Function.update_of_ne h2, Function.update_of_ne h2,
                glue_blockEmb_apply, dite_eq_right hi, glue_blockEmb_apply, dite_eq_right hi]
      rw [hread, hglue]
    dsimp only [ketM]
    rw [map_smul, map_sub, hH_st false, hH_st true, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← smul_sub, smul_comm]
  have hQ_ketM (v : Fin m → Bool) (b : Bool) :
      Circuit.eval (DualOracleGateCode.toCircuit W O y
          [.extQuery (prefWires ++ [bWire] ++ List.range' qOff m) tWire]) (ketM v b) =
        ((signVal (w (b, v)) : ℝ) : ℂ) • ketM v b := by
    have hread_addr (t : Bool) :
        (prefWires ++ [bWire] ++ List.range' qOff m).map (readBit (st v b t)) =
          prefWires.map (readBit X) ++ [b] ++ List.ofFn v := by
      rw [List.map_append, List.map_append]
      congr 1
      · congr 1
        · refine List.map_congr_left fun i hi => ?_
          have hilt : i < W := hpref_lt i hi
          rw [readBit_of_lt _ hilt, readBit_of_lt _ hilt]
          have hne_t : (⟨i, hilt⟩ : Fin W) ≠ tF := fun h => by
            have hv : i = tWire := congrArg Fin.val h; subst hv; exact hpref_t hi
          have hne_b : (⟨i, hilt⟩ : Fin W) ≠ bF := fun h => by
            have hv : i = bWire := congrArg Fin.val h; subst hv; exact hpref_b hi
          dsimp only [st]
          rw [Function.update_of_ne hne_t, Function.update_of_ne hne_b, glue_blockEmb_apply,
            dite_eq_right (hpref_disj_q i hi)]
        · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
          rw [readBit_of_lt _ hb_lt]
          dsimp only [st]; rw [Function.update_of_ne hbtF, Function.update_self]
      · refine List.ext_getElem (by simp) fun i hi _ => ?_
        have him : i < m := by simpa using hi
        simp only [List.getElem_map, List.getElem_range', List.getElem_ofFn]
        rw [readBit_of_lt _ (by omega)]
        have heq_emb : (⟨qOff + 1 * i, by omega⟩ : Fin W) = blockEmb qOff hq_le ⟨i, him⟩ :=
          Fin.ext (by simp; omega)
        rw [heq_emb]
        dsimp only [st]
        rw [Function.update_of_ne (htq ⟨i, him⟩), Function.update_of_ne (hbq ⟨i, him⟩),
          glue_blockEmb_apply]
        have hiq : qOff ≤ (blockEmb qOff hq_le ⟨i, him⟩ : ℕ) ∧
            (blockEmb qOff hq_le ⟨i, him⟩ : ℕ) < qOff + m := by
          simp [blockEmb_apply_val]; omega
        rw [dite_eq_left hiq]
        congr 1; ext; simp [blockEmb_apply_val]
    have hQ_st (t : Bool) :
        Circuit.eval (DualOracleGateCode.toCircuit W O y
            [.extQuery (prefWires ++ [bWire] ++ List.range' qOff m) tWire]) (ket (st v b t)) =
          ket (st v b (t ^^ w (b, v))) := by
      rw [DualOracleGateCode.toCircuit_singleton_extQuery _ _ _ _ haddr_wf,
        Circuit.eval_cons, Circuit.eval_nil,
        DualOracleGateCode.eval_xorQuery_wireEmb_ket
          (f := fun s => let _ := Classical.decPred (· ∈ O); decide (s ∈ O)),
        hread_addr t]
      congr 1
      dsimp only [st, tF, w]
      rw [Function.update_self, Function.update_idem]
    dsimp only [ketM]
    rw [map_smul, map_sub, hQ_st false, hQ_st true]
    cases hw : w (b, v)
    · simp
    · simp only [Bool.xor_true, Bool.not_false, Bool.not_true, signVal_true,
        Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, ← smul_neg, neg_sub]
  -- Chain all 10 stages cleanly!
  simp only [forrBlockGates, DualOracleGateCode.toCircuit_append,
    show [DualOracleGateCode.elem (false, tWire, []), DualOracleGateCode.elem (true, tWire, [])] =
      [(false, tWire, []), (true, tWire, [])].map DualOracleGateCode.elem from rfl,
    show [DualOracleGateCode.elem (false, bWire, [])] =
      [(false, bWire, [])].map DualOracleGateCode.elem from rfl,
    show [DualOracleGateCode.elem (true, tWire, []), DualOracleGateCode.elem (false, tWire, [])] =
      [(true, tWire, []), (false, tWire, [])].map DualOracleGateCode.elem from rfl,
    DualOracleGateCode.toCircuit_map_elem, Circuit.eval_append]
  rw [eval_hadamardCodes_ket hq_le X hXq]
  simp only [map_sum, map_smul, hprep_t, hQ_ketM, hH_ketM, hflip_bM, huncomp_t, hflip_b,
    Bool.not_true, hst_ff, smul_sum, smul_smul]
  have hnorm_fac : ((Real.sqrt 2)⁻¹ : ℝ) ^ m * ((Real.sqrt 2)⁻¹ : ℝ) ^ m *
      ((Real.sqrt 2)⁻¹ : ℝ) ^ m = ((2 : ℝ) ^ m * Real.sqrt ((2 : ℝ) ^ m))⁻¹ := by
    have hsqp : ∀ j : ℕ, Real.sqrt ((2 : ℝ) ^ j) = Real.sqrt 2 ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
    rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      inv_pow, inv_pow, ← mul_inv, hsqp m]
  let term (v u z : Fin m → Bool) : ℂ :=
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m * ((signVal (w (false, v)) : ℝ) : ℂ) *
      ((((Real.sqrt 2)⁻¹ : ℝ) ^ m * signVal (v ⬝ᵥ u) : ℝ) : ℂ) *
      ((signVal (w (true, u)) : ℝ) : ℂ) *
      ((((Real.sqrt 2)⁻¹ : ℝ) ^ m * signVal (u ⬝ᵥ z) : ℝ) : ℂ)
  change (∑ v : Fin m → Bool, ∑ u : Fin m → Bool, ∑ z : Fin m → Bool,
      term v u z • ket (glue (blockEmb qOff hq_le) z X)) = _
  calc ∑ v : Fin m → Bool, ∑ u : Fin m → Bool, ∑ z : Fin m → Bool,
          term v u z • ket (glue (blockEmb qOff hq_le) z X)
      = ∑ v : Fin m → Bool, ∑ z : Fin m → Bool, ∑ u : Fin m → Bool,
          term v u z • ket (glue (blockEmb qOff hq_le) z X) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z : Fin m → Bool, ∑ v : Fin m → Bool, ∑ u : Fin m → Bool,
          term v u z • ket (glue (blockEmb qOff hq_le) z X) := Finset.sum_comm
    _ = ∑ z : Fin m → Bool, ((forrBlockAmp m w z : ℝ) : ℂ) •
          ket (glue (blockEmb qOff hq_le) z X) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [← Finset.sum_smul]
          congr 1
          unfold forrBlockAmp
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [term]
          have hnormC : ((2 : ℂ) ^ m * ((Real.sqrt ((2 : ℝ) ^ m) : ℝ) : ℂ))⁻¹ =
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m *
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m := by
            have := congrArg Complex.ofReal hnorm_fac.symm
            simpa [Complex.ofReal_ofNat] using this
          rw [hnormC, dotProduct_comm u v]
          push_cast; ring

end Papers.arxiv_2411_00946
