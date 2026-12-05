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

public import Papers.arxiv_2411_00946.QuantumCircuitModel
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Foundations.Data.BitString.Sign

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Hybrid (BBBV) Argument and Hadamard-Layer Action for Dual-Oracle Circuits

Shared quantum circuit analysis tools for `ForrelationCircuit`, `Forrelation`, `OracleSepQCMA`,
and `OracleSepLogQuery`:

* `eval_hadamardCodes_ket_any`: exact action of `H^{⊗ p}` (`hadamardCodes o p`) on an arbitrary
  computational basis state `ket X`.
* `eval_notCode_ket`: exact action of a single NOT gate code `(false, t, [])` on `ket X`.
* `norm_eval_toCircuit_sub_le`, `norm_sq_eval_toCircuit_sub_le`: generalized Bennett–Bernstein–
  Brassard–Vazirani hybrid argument for `DualOracleGateCode.toCircuit` under arbitrary oracle
  perturbation `O₁` vs `O₂`.
* `sum_norm_sq_runState_sub_insert_le`: `∑_{x ∈ {0,1}^L} ‖ψ^{O ∪ {x}} - ψ^O‖² ≤ 4 T²`.
* `abs_measureProb_sub_le`, `sum_abs_outputDist_sub_le`: trace/TV distance bounds from Euclidean
  state distance.
* `UniformDualOracleCircuit.exists_poly_query_and_len_bound`, `.runState_congr_le_maxExtAddrLen`:
  polynomial upper bounds on external query count and maximum external query address length.

## Main definitions

* `Papers.arxiv_2411_00946.queryProj`: orthogonal projection onto basis states querying `S`.
* `Papers.arxiv_2411_00946.extQuerySteps`: `(addrWires, preQueryState)` trace along a gate list.
* `Papers.arxiv_2411_00946.maxExtAddrLen`: maximum address length of an external query in `cs`.

## Main results

* `Papers.arxiv_2411_00946.eval_hadamardCodes_ket_any`
* `Papers.arxiv_2411_00946.norm_eval_toCircuit_sub_le`, `.norm_sq_eval_toCircuit_sub_le`
* `Papers.arxiv_2411_00946.sum_norm_sq_runState_sub_insert_le`
* `Papers.arxiv_2411_00946.abs_acceptProb_sub_le`, `.sum_abs_outputDist_sub_le`
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib Cslib.Quantum Cslib.BitString Turing.MultiTapeTM
open scoped BigOperators

/-! ### Exact Action of `hadamardCodes` and NOT Gate Codes on Arbitrary Basis States -/

/-- Exact action of a single NOT gate code `(false, t, [])` on a basis state `ket X`. -/
theorem eval_notCode_ket {N t : ℕ} (ht : t < N) (X : Fin N → Bool) :
    Circuit.eval (Circuit.ofCodes N [(false, t, [])]) (ket X) =
      ket (Function.update X ⟨t, ht⟩ (!X ⟨t, ht⟩)) := by
  have hwf : GateCode.WellFormed N (false, t, []) := by simp [GateCode.WellFormed, ht]
  obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? N (false, t, []) = some g :=
    Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hwf)
  have hC : Circuit.ofCodes N [(false, t, [])] = [g] := by simp [Circuit.ofCodes, hg]
  rw [hC, Circuit.eval_cons, Circuit.eval_nil]
  have h1 := GateCode.eval_toPlacedGate_ket hg ht X
  simpa [List.all_nil, Bool.xor_true] using h1

/-- Exact action of a Hadamard layer `hadamardCodes o p` on an ARBITRARY computational basis state
`ket X`: `H^{⊗ p} |X⟩ = 2^{-p/2} ∑_r (-1)^{X|_{[o,o+p)} ⬝ r} |glue r X⟩`. -/
theorem eval_hadamardCodes_ket_any {N o p : ℕ} (h : o + p ≤ N) (X : Fin N → Bool) :
    Circuit.eval (Circuit.ofCodes N (hadamardCodes o p)) (ket X) =
      ∑ r : Fin p → Bool,
        ((((Real.sqrt 2)⁻¹ : ℝ) ^ p *
            signVal ((fun i : Fin p => X (blockEmb o h i)) ⬝ᵥ r) : ℝ) : ℂ) •
          ket (glue (blockEmb o h) r X) := by
  induction p with
  | zero =>
    have hg (r : Fin 0 → Bool) : glue (blockEmb o h) r X = X := by
      funext i
      rw [glue_blockEmb_apply]
      exact dite_eq_right_iff.mpr fun h => by omega
    simp [hadamardCodes, hg, dotProduct, Bool.zero_eq_false]
  | succ p ih =>
    have h' : o + p ≤ N := by omega
    have ht : o + p < N := by omega
    rw [hadamardCodes, List.range_succ, List.map_append, Circuit.ofCodes_append,
      Circuit.eval_append]
    rw [show (List.range p).map (fun j => ((true, o + j, []) : GateCode)) = hadamardCodes o p
      from rfl, ih h']
    obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? N (true, o + p, []) = some g :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨ht, rfl⟩)
    have hC : Circuit.ofCodes N [(true, o + p, [])] = [g] := by simp [Circuit.ofCodes, hg]
    simp only [List.map_cons, List.map_nil, hC, map_sum, map_smul, Circuit.eval_cons,
      Circuit.eval_nil, GateCode.eval_toPlacedGate_hadamard_ket hg ht]
    have hlast (r : Fin p → Bool) : glue (blockEmb o h') r X ⟨o + p, ht⟩ = X ⟨o + p, ht⟩ := by
      rw [glue_blockEmb_apply, dite_eq_right (by simp)]
    have hupd (r : Fin p → Bool) (c : Bool) :
        Function.update (glue (blockEmb o h') r X) ⟨o + p, ht⟩ c =
          glue (blockEmb o h) (Fin.snoc r c) X := by
      funext i
      by_cases hi : (i : ℕ) = o + p
      · rw [show i = ⟨o + p, ht⟩ from Fin.ext hi, Function.update_self, glue_blockEmb_apply,
          dite_eq_left (by simp)]
        simp [Fin.snoc]
      · rw [Function.update_of_ne (fun h => hi (congrArg Fin.val h)), glue_blockEmb_apply,
          glue_blockEmb_apply]
        by_cases hi' : o ≤ (i : ℕ) ∧ (i : ℕ) < o + p
        · rw [dite_eq_left hi', dite_eq_left ⟨hi'.1, by omega⟩]
          rw [show (⟨i - o, by omega⟩ : Fin (p + 1)) = Fin.castSucc ⟨i - o, by omega⟩ from rfl,
            Fin.snoc_castSucc]
        · rw [dite_eq_right hi', dite_eq_right (by omega)]
    have hdot (r : Fin p → Bool) (c : Bool) :
        ((fun i : Fin (p + 1) => X (blockEmb o h i)) ⬝ᵥ Fin.snoc r c) =
          (((fun i : Fin p => X (blockEmb o h' i)) ⬝ᵥ r) ^^ (X ⟨o + p, ht⟩ && c)) := by
      simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      have h1 : ∀ i : Fin p, blockEmb o h (Fin.castSucc i) = blockEmb o h' i :=
        fun i => Fin.ext (by simp)
      have h2 : blockEmb o h (Fin.last p) = ⟨o + p, ht⟩ := Fin.ext (by simp; omega)
      simp only [h1, h2]
      cases (∑ x : Fin p, X (blockEmb o h' x) * r x) <;> cases X ⟨o + p, ht⟩ <;> cases c <;> rfl
    have hbit (b c : Bool) :
        (if b && c then (-1 : ℂ) else 1) = ((signVal (b && c) : ℝ) : ℂ) := by
      cases b <;> cases c <;> simp
    simp only [hlast, hupd, smul_sum, smul_smul, hbit]
    rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
    congr 1
    rw [Fin.snocEquiv_apply, hdot r c, signVal_xor, pow_succ]
    push_cast
    ring

/-! ### Query Projections and Generalized BBBV Hybrid Argument -/

/-- Orthogonal projection onto computational basis states whose address wires `as` hold a word in
`S : Set (List Bool)`. -/
noncomputable def queryProj (m : ℕ) (as : List ℕ) (S : Set (List Bool)) (ψ : Qubits m) :
    Qubits m :=
  let _ := Classical.decPred (· ∈ S)
  WithLp.toLp 2 fun z => if as.map (readBit z) ∈ S then ψ.ofLp z else 0

theorem queryProj_sub (m : ℕ) (as : List ℕ) (S : Set (List Bool)) (ψ φ : Qubits m) :
    queryProj m as S ψ - queryProj m as S φ = queryProj m as S (ψ - φ) := by
  ext z
  unfold queryProj
  simp only [PiLp.sub_apply]
  split_ifs <;> simp

theorem norm_sq_queryProj_eq_sum (m : ℕ) (as : List ℕ) (S : Set (List Bool))
    [DecidablePred (· ∈ S)] (ψ : Qubits m) :
    ‖queryProj m as S ψ‖ ^ 2 =
      ∑ z : Fin m → Bool, if as.map (readBit z) ∈ S then ‖ψ.ofLp z‖ ^ 2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold queryProj
  by_cases h : as.map (readBit z) ∈ S <;> simp [h]

theorem norm_sq_queryProj_mono (m : ℕ) (as : List ℕ) {S₁ S₂ : Set (List Bool)}
    (hsub : S₁ ⊆ S₂) (ψ : Qubits m) :
    ‖queryProj m as S₁ ψ‖ ^ 2 ≤ ‖queryProj m as S₂ ψ‖ ^ 2 := by
  classical
  rw [norm_sq_queryProj_eq_sum, norm_sq_queryProj_eq_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h1 : as.map (readBit z) ∈ S₁
  · simp [h1, hsub h1]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> positivity

theorem norm_sq_queryProj_finset (m : ℕ) (as : List ℕ) (W : Finset (List Bool)) (ψ : Qubits m) :
    ‖queryProj m as (W : Set (List Bool)) ψ‖ ^ 2 =
      ∑ w ∈ W, ‖queryProj m as {w} ψ‖ ^ 2 := by
  classical
  simp_rw [norm_sq_queryProj_eq_sum, ← Finset.sum_filter]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext z; simp
  · intro w₁ _ w₂ _ hne
    exact Finset.disjoint_left.mpr fun z h1 h2 =>
      hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)

theorem sum_norm_sq_queryProj_singleton_le (m : ℕ) (as : List ℕ) (W : Finset (List Bool))
    (ψ : Qubits m) :
    ∑ w ∈ W, ‖queryProj m as {w} ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  classical
  rw [← norm_sq_queryProj_finset, norm_sq_queryProj_eq_sum, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun z _ => ?_
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

/-- Trace of `(addrWires, preQueryState)` pairs for every external oracle query in `cs`. -/
noncomputable def extQuerySteps (m : ℕ) (O : Set (List Bool)) (y : List Bool) :
    List DualOracleGateCode → Qubits m → List (List ℕ × Qubits m)
  | [], _ => []
  | g :: cs, ψ =>
    let ψ' := Circuit.eval (DualOracleGateCode.toCircuit m O y [g]) ψ
    match g with
    | .extQuery as _ => (as, ψ) :: extQuerySteps m O y cs ψ'
    | _ => extQuerySteps m O y cs ψ'

theorem extQuerySteps_nil (m : ℕ) (O : Set (List Bool)) (y : List Bool) (ψ : Qubits m) :
    extQuerySteps m O y [] ψ = [] := by rfl

theorem extQuerySteps_cons_elem (m : ℕ) (O : Set (List Bool)) (y : List Bool)
    (c : GateCode) (cs : List DualOracleGateCode) (ψ : Qubits m) :
    extQuerySteps m O y (.elem c :: cs) ψ =
      extQuerySteps m O y cs (Circuit.eval (DualOracleGateCode.toCircuit m O y [.elem c]) ψ) := by
  rfl

theorem extQuerySteps_cons_proofQuery (m : ℕ) (O : Set (List Bool)) (y : List Bool)
    (as : List ℕ) (t : ℕ) (cs : List DualOracleGateCode) (ψ : Qubits m) :
    extQuerySteps m O y (.proofQuery as t :: cs) ψ =
      extQuerySteps m O y cs
        (Circuit.eval (DualOracleGateCode.toCircuit m O y [.proofQuery as t]) ψ) := by
  rfl

theorem extQuerySteps_cons_extQuery (m : ℕ) (O : Set (List Bool)) (y : List Bool)
    (as : List ℕ) (t : ℕ) (cs : List DualOracleGateCode) (ψ : Qubits m) :
    extQuerySteps m O y (.extQuery as t :: cs) ψ =
      (as, ψ) :: extQuerySteps m O y cs
        (Circuit.eval (DualOracleGateCode.toCircuit m O y [.extQuery as t]) ψ) := by
  rfl

theorem length_extQuerySteps (m : ℕ) (O : Set (List Bool)) (y : List Bool)
    (cs : List DualOracleGateCode) (ψ : Qubits m) :
    (extQuerySteps m O y cs ψ).length = DualOracleGateCode.extQueryCount cs := by
  induction cs generalizing ψ with
  | nil => simp [extQuerySteps]
  | cons g cs ih =>
    cases g <;> simp [extQuerySteps, ih, add_comm]

theorem norm_of_mem_extQuerySteps {m : ℕ} {O : Set (List Bool)} {y : List Bool}
    {cs : List DualOracleGateCode} {ψ : Qubits m} {p : List ℕ × Qubits m}
    (hp : p ∈ extQuerySteps m O y cs ψ) : ‖p.2‖ = ‖ψ‖ := by
  induction cs generalizing ψ with
  | nil => simp [extQuerySteps] at hp
  | cons g cs ih =>
    have hnorm : ‖Circuit.eval (DualOracleGateCode.toCircuit m O y [g]) ψ‖ = ‖ψ‖ :=
      Circuit.norm_eval _ _
    cases g with
    | elem c =>
      simp only [extQuerySteps] at hp
      exact (ih hp).trans hnorm
    | proofQuery as t =>
      simp only [extQuerySteps] at hp
      exact (ih hp).trans hnorm
    | extQuery as t =>
      simp only [extQuerySteps, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · rfl
      · exact (ih hp').trans hnorm

/-- Single external-query perturbation bound for a well-formed `.extQuery as t`: changing `O₁` to
`O₂` moves `ψ` by at most `2 * ‖queryProj m as (symmDiff O₁ O₂) ψ‖`. -/
theorem norm_eval_extQuery_sub_le (m : ℕ) (O₁ O₂ : Set (List Bool)) (y : List Bool)
    (as : List ℕ) (t : ℕ) (h : (t :: as).Nodup ∧ ∀ i ∈ t :: as, i < m) (ψ : Qubits m) :
    ‖Circuit.eval (DualOracleGateCode.toCircuit m O₂ y [.extQuery as t]) ψ -
        Circuit.eval (DualOracleGateCode.toCircuit m O₁ y [.extQuery as t]) ψ‖ ≤
      2 * ‖queryProj m as (symmDiff O₁ O₂) ψ‖ := by
  classical
  let C₁ := DualOracleGateCode.toCircuit m O₁ y [.extQuery as t]
  let C₂ := DualOracleGateCode.toCircuit m O₂ y [.extQuery as t]
  let φ := queryProj m as (symmDiff O₁ O₂) ψ
  have hdiff_eq : Circuit.eval C₂ ψ - Circuit.eval C₁ ψ =
      Circuit.eval C₂ φ - Circuit.eval C₁ φ := by
    have hrest : Circuit.eval C₂ (ψ - φ) = Circuit.eval C₁ (ψ - φ) := by
      have hdecomp : ψ - φ = ∑ z : Fin m → Bool, ((ψ - φ).ofLp z) • ket z := by
        ext x
        simp [ket_apply, Finset.sum_apply]
      rw [hdecomp, map_sum, map_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_smul, map_smul]
      by_cases hz : as.map (readBit z) ∈ symmDiff O₁ O₂
      · have h0 : (ψ - φ).ofLp z = 0 := by simp [φ, queryProj, hz]
        rw [h0, zero_smul, zero_smul]
      · congr 1
        have hiff : as.map (readBit z) ∈ O₁ ↔ as.map (readBit z) ∈ O₂ := by
          simp only [Set.mem_symmDiff, not_or, not_and, not_not] at hz
          exact ⟨hz.1, hz.2⟩
        simp only [C₁, C₂, DualOracleGateCode.toCircuit_singleton_extQuery _ _ as t h,
          Circuit.eval_cons, Circuit.eval_nil]
        rw [DualOracleGateCode.eval_xorQuery_wireEmb_ket (f := fun w =>
              let _ := Classical.decPred (· ∈ O₂); decide (w ∈ O₂)),
          DualOracleGateCode.eval_xorQuery_wireEmb_ket (f := fun w =>
              let _ := Classical.decPred (· ∈ O₁); decide (w ∈ O₁))]
        congr 2
        simp [hiff]
    have hlin := congrArg (fun v => v + Circuit.eval C₂ φ - Circuit.eval C₁ φ) hrest
    simp only [map_sub] at hlin
    have h1 : Circuit.eval C₂ ψ - Circuit.eval C₂ φ + Circuit.eval C₂ φ - Circuit.eval C₁ φ =
        Circuit.eval C₂ ψ - Circuit.eval C₁ φ := by abel
    have h2 : Circuit.eval C₁ ψ - Circuit.eval C₁ φ + Circuit.eval C₂ φ - Circuit.eval C₁ φ =
        Circuit.eval C₁ ψ + Circuit.eval C₂ φ - 2 • Circuit.eval C₁ φ := by abel
    have hsub_eq : Circuit.eval C₂ ψ - Circuit.eval C₁ ψ =
        Circuit.eval C₂ φ - Circuit.eval C₁ φ := by
      have h0 : (Circuit.eval C₂ ψ - Circuit.eval C₂ φ) =
          Circuit.eval C₁ ψ - Circuit.eval C₁ φ := by
        simpa [map_sub] using hrest
      have := congrArg (fun v => v + Circuit.eval C₂ φ - Circuit.eval C₁ ψ) h0
      simpa using (by abel_nf at this ⊢; exact this)
    exact hsub_eq
  rw [hdiff_eq]
  calc ‖Circuit.eval C₂ φ - Circuit.eval C₁ φ‖
      ≤ ‖Circuit.eval C₂ φ‖ + ‖Circuit.eval C₁ φ‖ := norm_sub_le _ _
    _ = ‖φ‖ + ‖φ‖ := by rw [Circuit.norm_eval, Circuit.norm_eval]
    _ = 2 * ‖φ‖ := by ring

/-- **Generalized BBBV hybrid argument for well-formed dual-oracle circuits**: replacing external
oracle `O₁` by `O₂` perturbs the final state by at most `2 ∑_{k} ‖Π_{O₁ Δ O₂} ψ_k‖`. -/
theorem norm_eval_toCircuit_sub_le (m : ℕ) (O₁ O₂ : Set (List Bool)) (y : List Bool)
    (cs : List DualOracleGateCode) (hcs : ∀ g ∈ cs, g.WellFormed m) (ψ₀ : Qubits m) :
    ‖Circuit.eval (DualOracleGateCode.toCircuit m O₂ y cs) ψ₀ -
        Circuit.eval (DualOracleGateCode.toCircuit m O₁ y cs) ψ₀‖ ≤
      2 * ((extQuerySteps m O₁ y cs ψ₀).map fun p =>
        ‖queryProj m p.1 (symmDiff O₁ O₂) p.2‖).sum := by
  induction cs generalizing ψ₀ with
  | nil => simp [extQuerySteps]
  | cons g cs ih =>
    have hg : g.WellFormed m := hcs g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ cs, g'.WellFormed m := fun g' hg' => hcs g' (List.mem_cons_of_mem _ hg')
    rw [DualOracleGateCode.toCircuit_cons m O₂ y g cs,
      DualOracleGateCode.toCircuit_cons m O₁ y g cs,
      Circuit.eval_append, Circuit.eval_append]
    set ψ₁ := Circuit.eval (DualOracleGateCode.toCircuit m O₁ y [g]) ψ₀
    set ψ₂ := Circuit.eval (DualOracleGateCode.toCircuit m O₂ y [g]) ψ₀
    have htri :
        ‖Circuit.eval (DualOracleGateCode.toCircuit m O₂ y cs) ψ₂ -
            Circuit.eval (DualOracleGateCode.toCircuit m O₁ y cs) ψ₁‖ ≤
        ‖ψ₂ - ψ₁‖ +
          ‖Circuit.eval (DualOracleGateCode.toCircuit m O₂ y cs) ψ₁ -
              Circuit.eval (DualOracleGateCode.toCircuit m O₁ y cs) ψ₁‖ := by
      calc _ ≤ ‖Circuit.eval (DualOracleGateCode.toCircuit m O₂ y cs) ψ₂ -
                Circuit.eval (DualOracleGateCode.toCircuit m O₂ y cs) ψ₁‖ +
              ‖Circuit.eval (DualOracleGateCode.toCircuit m O₂ y cs) ψ₁ -
                Circuit.eval (DualOracleGateCode.toCircuit m O₁ y cs) ψ₁‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖ψ₂ - ψ₁‖ + _ := by rw [← map_sub, Circuit.norm_eval]
    cases g with
    | elem c =>
      have hsame : ψ₂ = ψ₁ := by
        dsimp only [ψ₁, ψ₂]
        rw [show [DualOracleGateCode.elem c] = [c].map .elem from rfl,
          DualOracleGateCode.toCircuit_map_elem, DualOracleGateCode.toCircuit_map_elem]
      simp only [extQuerySteps, hsame, sub_self, norm_zero, zero_add] at htri ⊢
      exact htri.trans (ih hrest ψ₁)
    | proofQuery as t =>
      have hsame : ψ₂ = ψ₁ := by
        dsimp only [ψ₁, ψ₂]
        rw [DualOracleGateCode.toCircuit_singleton_proofQuery _ _ as t hg,
          DualOracleGateCode.toCircuit_singleton_proofQuery _ _ as t hg]
      simp only [extQuerySteps, hsame, sub_self, norm_zero, zero_add] at htri ⊢
      exact htri.trans (ih hrest ψ₁)
    | extQuery as t =>
      simp only [extQuerySteps, List.map_cons, List.sum_cons, mul_add]
      have hstep : ‖ψ₂ - ψ₁‖ ≤ 2 * ‖queryProj m as (symmDiff O₁ O₂) ψ₀‖ :=
        norm_eval_extQuery_sub_le m O₁ O₂ y as t hg ψ₀
      have htail := ih hrest ψ₁
      linarith

/-- Squared Cauchy–Schwarz form of the generalized BBBV hybrid bound. -/
theorem norm_sq_eval_toCircuit_sub_le (m : ℕ) (O₁ O₂ : Set (List Bool)) (y : List Bool)
    (cs : List DualOracleGateCode) (hcs : ∀ g ∈ cs, g.WellFormed m) (ψ₀ : Qubits m) :
    ‖Circuit.eval (DualOracleGateCode.toCircuit m O₂ y cs) ψ₀ -
        Circuit.eval (DualOracleGateCode.toCircuit m O₁ y cs) ψ₀‖ ^ 2 ≤
      4 * (DualOracleGateCode.extQueryCount cs : ℝ) *
        ((extQuerySteps m O₁ y cs ψ₀).map fun p =>
          ‖queryProj m p.1 (symmDiff O₁ O₂) p.2‖ ^ 2).sum := by
  have h1 := norm_eval_toCircuit_sub_le m O₁ O₂ y cs hcs ψ₀
  have hsq : ‖Circuit.eval (DualOracleGateCode.toCircuit m O₂ y cs) ψ₀ -
        Circuit.eval (DualOracleGateCode.toCircuit m O₁ y cs) ψ₀‖ ^ 2 ≤
      4 * (((extQuerySteps m O₁ y cs ψ₀).map fun p =>
        ‖queryProj m p.1 (symmDiff O₁ O₂) p.2‖).sum) ^ 2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [show (2 * ((extQuerySteps m O₁ y cs ψ₀).map fun p =>
        ‖queryProj m p.1 (symmDiff O₁ O₂) p.2‖).sum) ^ 2 =
      4 * (((extQuerySteps m O₁ y cs ψ₀).map fun p =>
        ‖queryProj m p.1 (symmDiff O₁ O₂) p.2‖).sum) ^ 2 by ring]
  set L := extQuerySteps m O₁ y cs ψ₀
  have hcs_list : ((L.map fun p => ‖queryProj m p.1 (symmDiff O₁ O₂) p.2‖).sum) ^ 2 ≤
      (L.length : ℝ) * ((L.map fun p => ‖queryProj m p.1 (symmDiff O₁ O₂) p.2‖ ^ 2).sum) := by
    have hsum_fin (f : List ℕ × Qubits m → ℝ) :
        (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
      rw [← List.sum_ofFn]
      congr 1
      exact List.ext_getElem (by simp) fun i hi _ => by simp
    rw [hsum_fin, hsum_fin]
    simpa [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin L.length)))
        (f := fun i => ‖queryProj m L[i].1 (symmDiff O₁ O₂) L[i].2‖)
  have hlen : L.length = DualOracleGateCode.extQueryCount cs := length_extQuerySteps m O₁ y cs ψ₀
  rw [hlen] at hcs_list
  nlinarith

/-- **Single-string BBBV sum bound**: inserting a single string `x ∈ {0, 1}^L` into `O` satisfies
`∑_{x : Fin L → Bool} ‖F.runState (insert (List.ofFn x) O) y inp - F.runState O y inp‖² ≤ 4 T²`.
-/
theorem sum_norm_sq_runState_sub_insert_le (F : UniformDualOracleCircuit) (O : Set (List Bool))
    (y inp : List Bool) (L : ℕ) :
    ∑ x : Fin L → Bool,
      ‖F.runState (insert (List.ofFn x) O) y inp - F.runState O y inp‖ ^ 2 ≤
      4 * (DualOracleGateCode.extQueryCount (F.gates inp.length) : ℝ) ^ 2 := by
  let m := F.width inp.length
  let cs := F.gates inp.length
  let ψ₀ : Qubits m := ket (inputState m inp)
  let steps := extQuerySteps m O y cs ψ₀
  have hsub (x : Fin L → Bool) :
      symmDiff O (insert (List.ofFn x) O) ⊆ {List.ofFn x} := by
    intro w hw
    simp only [Set.mem_symmDiff, Set.mem_insert_iff] at hw
    rcases hw with ⟨hwO, hnot⟩ | ⟨rfl | hwO, hnot⟩
    · exact absurd (Or.inr hwO) hnot
    · exact Set.mem_singleton _
    · exact absurd hwO hnot
  have hterm (x : Fin L → Bool) :
      ‖F.runState (insert (List.ofFn x) O) y inp - F.runState O y inp‖ ^ 2 ≤
        4 * (DualOracleGateCode.extQueryCount cs : ℝ) *
          (steps.map fun p => ‖queryProj m p.1 {List.ofFn x} p.2‖ ^ 2).sum := by
    rw [UniformDualOracleCircuit.runState_eq_run]
    simp only [Circuit.run]
    refine (norm_sq_eval_toCircuit_sub_le m O (insert (List.ofFn x) O) y cs
      (F.wellFormed inp.length) ψ₀).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hle : ∀ l : List (List ℕ × Qubits m),
        (l.map fun p => ‖queryProj m p.1 (symmDiff O (insert (List.ofFn x) O)) p.2‖ ^ 2).sum ≤
        (l.map fun p => ‖queryProj m p.1 {List.ofFn x} p.2‖ ^ 2).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (norm_sq_queryProj_mono m p.1 (hsub x) p.2) ih
    exact hle steps
  calc ∑ x : Fin L → Bool, ‖F.runState (insert (List.ofFn x) O) y inp - F.runState O y inp‖ ^ 2
      ≤ ∑ x : Fin L → Bool, 4 * (DualOracleGateCode.extQueryCount cs : ℝ) *
          (steps.map fun p => ‖queryProj m p.1 {List.ofFn x} p.2‖ ^ 2).sum :=
        Finset.sum_le_sum fun x _ => hterm x
    _ = 4 * (DualOracleGateCode.extQueryCount cs : ℝ) *
          (steps.map fun p => ∑ x : Fin L → Bool, ‖queryProj m p.1 {List.ofFn x} p.2‖ ^ 2).sum := by
        rw [← Finset.mul_sum]
        congr 1
        have hswap : ∀ l : List (List ℕ × Qubits m),
            (∑ x : Fin L → Bool, (l.map fun p => ‖queryProj m p.1 {List.ofFn x} p.2‖ ^ 2).sum) =
            (l.map fun p => ∑ x : Fin L → Bool, ‖queryProj m p.1 {List.ofFn x} p.2‖ ^ 2).sum := by
          intro l
          induction l with
          | nil => simp
          | cons p l ih =>
            simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
        exact hswap steps
    _ ≤ 4 * (DualOracleGateCode.extQueryCount cs : ℝ) * (steps.length : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hstep_le (p : List ℕ × Qubits m) (hp : p ∈ steps) :
            ∑ x : Fin L → Bool, ‖queryProj m p.1 {List.ofFn x} p.2‖ ^ 2 ≤ 1 := by
          have himg : ∑ x : Fin L → Bool, ‖queryProj m p.1 {List.ofFn x} p.2‖ ^ 2 =
              ∑ w ∈ Finset.univ.image (fun x : Fin L → Bool => List.ofFn x),
                ‖queryProj m p.1 {w} p.2‖ ^ 2 := by
            symm
            exact Finset.sum_image fun x₁ _ x₂ _ heq => List.ofFn_injective heq
          rw [himg]
          refine (sum_norm_sq_queryProj_singleton_le m p.1 _ p.2).trans ?_
          rw [norm_of_mem_extQuerySteps hp, show ‖ψ₀‖ = 1 from norm_ket _, one_pow]
        have hsum_le := List.sum_le_length_nsmul
          (steps.map fun p => ∑ x : Fin L → Bool, ‖queryProj m p.1 {List.ofFn x} p.2‖ ^ 2) (1 : ℝ)
          fun v hv => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv; exact hstep_le p hp
        simpa [List.length_map, nsmul_eq_mul, mul_one] using hsum_le
    _ = 4 * (DualOracleGateCode.extQueryCount cs : ℝ) ^ 2 := by
        rw [show steps.length = DualOracleGateCode.extQueryCount cs from
          length_extQuerySteps m O y cs ψ₀]; ring

/-! ### Measurement and Total Variation Bounds from State Distance -/

/-- For unit states `ψ, φ : Qubits m` and any event `E : Finset (Fin m → Bool)`,
`|measureProb ψ E - measureProb φ E| ≤ 2 * ‖ψ - φ‖`. -/
theorem abs_measureProb_sub_le {m : ℕ} {ψ φ : Qubits m} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (E : Finset (Fin m → Bool)) :
    |measureProb ψ E - measureProb φ E| ≤ 2 * ‖ψ - φ‖ := by
  let projE (v : Qubits m) : Qubits m :=
    WithLp.toLp 2 fun z => if z ∈ E then v.ofLp z else 0
  have hnorm_sq (v : Qubits m) : ‖projE v‖ ^ 2 = measureProb v E := by
    rw [EuclideanSpace.norm_sq_eq, measureProb]
    have hpt (z : Fin m → Bool) : ‖(projE v).ofLp z‖ ^ 2 = if z ∈ E then ‖v.ofLp z‖ ^ 2 else 0 := by
      by_cases hz : z ∈ E <;> simp [projE, hz]
    simp_rw [hpt, ← Finset.sum_filter]
    have hflt : Finset.univ.filter (· ∈ E) = E := by ext z; simp
    rw [hflt]
  have hle_norm (v : Qubits m) : ‖projE v‖ ≤ ‖v‖ := by
    have hsq : ‖projE v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_sum fun z _ => by simp only [projE]; split_ifs <;> simp
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hsub : projE ψ - projE φ = projE (ψ - φ) := by
    ext z; simp only [projE, PiLp.sub_apply]; split_ifs <;> simp
  have h1 : |‖projE ψ‖ - ‖projE φ‖| ≤ ‖ψ - φ‖ :=
    (abs_norm_sub_norm_le _ _).trans (by rw [hsub]; exact hle_norm (ψ - φ))
  have h2 : ‖projE ψ‖ + ‖projE φ‖ ≤ 2 := by
    linarith [hle_norm ψ, hle_norm φ]
  rw [← hnorm_sq ψ, ← hnorm_sq φ,
    show ‖projE ψ‖ ^ 2 - ‖projE φ‖ ^ 2 = (‖projE ψ‖ + ‖projE φ‖) * (‖projE ψ‖ - ‖projE φ‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)

/-- Acceptance probability perturbation bound from state distance. -/
theorem abs_acceptProb_sub_le (F : UniformDualOracleCircuit) (O₁ O₂ : Set (List Bool))
    (y x : List Bool) :
    |F.acceptProb O₂ y x - F.acceptProb O₁ y x| ≤ 2 * ‖F.runState O₂ y x - F.runState O₁ y x‖ :=
  abs_measureProb_sub_le (F.norm_runState O₂ y x) (F.norm_runState O₁ y x)
    (onesAt (F.width x.length) [F.outStart x.length])

/-- Total variation distance bound on `F.outputDist` from state distance:
for every finite set `S : Finset (List Bool)`,
`∑ r ∈ S, |(F.outputDist O₂ y x r).toReal - (F.outputDist O₁ y x r).toReal| ≤ 4 * ‖ψ₂ - ψ₁‖`. -/
theorem sum_abs_outputDist_sub_le (F : UniformDualOracleCircuit) (O₁ O₂ : Set (List Bool))
    (y x : List Bool) (S : Finset (List Bool)) :
    ∑ r ∈ S, |(F.outputDist O₂ y x r).toReal - (F.outputDist O₁ y x r).toReal| ≤
      4 * ‖F.runState O₂ y x - F.runState O₁ y x‖ := by
  classical
  let ψ₁ := F.runState O₁ y x
  let ψ₂ := F.runState O₂ y x
  let f := F.readout x.length
  have hprob (O : Set (List Bool)) (r : List Bool) :
      (F.outputDist O y x r).toReal =
        measureProb (F.runState O y x) (Finset.univ.filter fun z => f z = r) := by
    rw [UniformDualOracleCircuit.outputDist_eq_measureOut]
    rw [measureOut_eq_ofReal_measureProb, ENNReal.toReal_ofReal (measureProb_nonneg _ _)]
  let Spos := S.filter fun r => (F.outputDist O₁ y x r).toReal ≤ (F.outputDist O₂ y x r).toReal
  let Sneg := S.filter fun r => ¬ ((F.outputDist O₁ y x r).toReal ≤ (F.outputDist O₂ y x r).toReal)
  have hsum_meas (O : Set (List Bool)) (T : Finset (List Bool)) :
      ∑ r ∈ T, (F.outputDist O y x r).toReal =
        measureProb (F.runState O y x) (Finset.univ.filter fun z => f z ∈ T) := by
    simp_rw [hprob O]
    unfold measureProb
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z; simp
    · intro r₁ _ r₂ _ hne
      exact Finset.disjoint_left.mpr fun z h1 h2 =>
        hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
  rw [← Finset.sum_filter_add_sum_filter_not S
    (fun r => (F.outputDist O₁ y x r).toReal ≤ (F.outputDist O₂ y x r).toReal)]
  have h1 : ∑ r ∈ Spos, |(F.outputDist O₂ y x r).toReal - (F.outputDist O₁ y x r).toReal| ≤
      2 * ‖ψ₂ - ψ₁‖ := by
    have heq : ∑ r ∈ Spos, |(F.outputDist O₂ y x r).toReal - (F.outputDist O₁ y x r).toReal| =
        measureProb ψ₂ (Finset.univ.filter fun z => f z ∈ Spos) -
          measureProb ψ₁ (Finset.univ.filter fun z => f z ∈ Spos) := by
      rw [← hsum_meas O₂ Spos, ← hsum_meas O₁ Spos, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr =>
        abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hr).2)
    rw [heq]
    exact (le_abs_self _).trans (abs_measureProb_sub_le (F.norm_runState O₂ y x)
      (F.norm_runState O₁ y x) _)
  have h2 : ∑ r ∈ Sneg, |(F.outputDist O₂ y x r).toReal - (F.outputDist O₁ y x r).toReal| ≤
      2 * ‖ψ₂ - ψ₁‖ := by
    have heq : ∑ r ∈ Sneg, |(F.outputDist O₂ y x r).toReal - (F.outputDist O₁ y x r).toReal| =
        -(measureProb ψ₂ (Finset.univ.filter fun z => f z ∈ Sneg) -
          measureProb ψ₁ (Finset.univ.filter fun z => f z ∈ Sneg)) := by
      rw [← hsum_meas O₂ Sneg, ← hsum_meas O₁ Sneg, ← Finset.sum_sub_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr =>
        abs_of_neg (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp hr).2))
    rw [heq]
    exact (neg_le_abs _).trans (abs_measureProb_sub_le (F.norm_runState O₂ y x)
      (F.norm_runState O₁ y x) _)
  linarith

/-! ### Polynomial Query-Count and Query-Length Bounds for `UniformDualOracleCircuit` -/

/-- Maximum address length among all external oracle queries in `cs`. -/
@[expose] def maxExtAddrLen (cs : List DualOracleGateCode) : ℕ :=
  cs.foldl (fun acc g => match g with | .extQuery as _ => max acc as.length | _ => acc) 0

/-- Fold expansion of `maxExtAddrLen`. -/
theorem maxExtAddrLen_eq_foldl (cs : List DualOracleGateCode) :
    maxExtAddrLen cs =
      cs.foldl (fun acc g => match g with | .extQuery as _ => max acc as.length | _ => acc) 0 :=
  rfl

/-- Every `UniformDualOracleCircuit` has polynomially bounded external query count and maximum
external query address length. -/
theorem UniformDualOracleCircuit.exists_poly_query_and_len_bound (F : UniformDualOracleCircuit) :
    ∃ C D : ℕ, ∀ n : ℕ,
      DualOracleGateCode.extQueryCount (F.gates n) ≤ C * (n + 1) ^ D ∧
      maxExtAddrLen (F.gates n) ≤ C * (n + 1) ^ D := by
  obtain ⟨C, D, hCD⟩ := F.computableInPolyTime_gates.polyBounded_length.exists_le
  refine ⟨C, D, fun n => ?_⟩
  have hlen_enc : (encList DualOracleGateCode.enc (F.gates n)).length ≤ C * (n + 1) ^ D := by
    simpa [encUnary_apply] using hCD n
  have hcnt : DualOracleGateCode.extQueryCount (F.gates n) ≤
      (encList DualOracleGateCode.enc (F.gates n)).length :=
    (List.countP_le_length).trans (length_le_length_encList _ _)
  have hmax : maxExtAddrLen (F.gates n) ≤
      (encList DualOracleGateCode.enc (F.gates n)).length := by
    have hfold : ∀ (l : List DualOracleGateCode) (acc : ℕ),
        l.foldl (fun a g => match g with | .extQuery as _ => max a as.length | _ => a) acc ≤
          max acc (encList DualOracleGateCode.enc l).length := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons g l ih =>
        intro acc
        have hlen_cons : (encList DualOracleGateCode.enc (g :: l)).length =
            2 * (DualOracleGateCode.enc g).length + 1 +
              (encList DualOracleGateCode.enc l).length := by
          simp [length_encList]
        have hg_as : (match g with | .extQuery as _ => as.length | _ => 0) ≤
            (DualOracleGateCode.enc g).length := by
          cases g with
          | elem _ => exact Nat.zero_le _
          | proofQuery _ _ => exact Nat.zero_le _
          | extQuery as t =>
            dsimp only
            have henc : DualOracleGateCode.enc (.extQuery as t) =
                encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))
                  (true, false, t, as) := rfl
            rw [henc, length_encPair, length_encPair, length_encPair]
            dsimp only
            have h1 := length_le_length_encList encUnary as
            omega
        simp only [List.foldl_cons]
        refine (ih _).trans ?_
        cases g with
        | elem _ => dsimp only at hg_as ⊢; omega
        | proofQuery _ _ => dsimp only at hg_as ⊢; omega
        | extQuery as t => dsimp only at hg_as ⊢; omega
    exact (hfold (F.gates n) 0).trans (by simp)
  exact ⟨hcnt.trans hlen_enc, hmax.trans hlen_enc⟩

/-- If `O₁` and `O₂` agree on all strings of length `≤ maxExtAddrLen (F.gates x.length)`, then
`F.runState O₁ y x = F.runState O₂ y x`. -/
theorem UniformDualOracleCircuit.runState_congr_le_maxExtAddrLen (F : UniformDualOracleCircuit)
    {O₁ O₂ : Set (List Bool)} {y x : List Bool}
    (hagree : ∀ w : List Bool, w.length ≤ maxExtAddrLen (F.gates x.length) →
      (w ∈ O₁ ↔ w ∈ O₂)) :
    F.runState O₁ y x = F.runState O₂ y x := by
  have haux : ∀ (cs : List DualOracleGateCode) (_hcs : ∀ g ∈ cs, g.WellFormed (F.width x.length))
      (acc : ℕ),
      (∀ w : List Bool, w.length ≤
          cs.foldl (fun a g => match g with | .extQuery as _ => max a as.length | _ => a) acc →
        (w ∈ O₁ ↔ w ∈ O₂)) →
      DualOracleGateCode.toCircuit (F.width x.length) O₁ y cs =
        DualOracleGateCode.toCircuit (F.width x.length) O₂ y cs := by
    intro cs
    induction cs with
    | nil => intro _ _ _; simp
    | cons g cs ih =>
      intro hcs acc hag
      have hg : g.WellFormed (F.width x.length) := hcs g (List.mem_cons_self ..)
      have hrest : ∀ g' ∈ cs, g'.WellFormed (F.width x.length) :=
        fun g' hg' => hcs g' (List.mem_cons_of_mem _ hg')
      rw [DualOracleGateCode.toCircuit_cons _ O₁ y g cs,
        DualOracleGateCode.toCircuit_cons _ O₂ y g cs]
      have hfold_ge : ∀ (l : List DualOracleGateCode) (a : ℕ),
          a ≤ l.foldl (fun a g => match g with | .extQuery as _ => max a as.length | _ => a) a := by
        intro l
        induction l with
        | nil => intro a; exact le_rfl
        | cons g' l' ih' =>
          intro a
          simp only [List.foldl_cons]
          cases g' with
          | elem _ => exact ih' a
          | proofQuery _ _ => exact ih' a
          | extQuery as' _ => exact (le_max_left a as'.length).trans (ih' _)
      congr 1
      · cases g with
        | elem c =>
          rw [show [DualOracleGateCode.elem c] = [c].map .elem from rfl,
            DualOracleGateCode.toCircuit_map_elem _ O₁, DualOracleGateCode.toCircuit_map_elem _ O₂]
        | proofQuery as t =>
          rw [DualOracleGateCode.toCircuit_singleton_proofQuery O₁ y as t hg,
            DualOracleGateCode.toCircuit_singleton_proofQuery O₂ y as t hg]
        | extQuery as t =>
          rw [DualOracleGateCode.toCircuit_singleton_extQuery O₁ y as t hg,
            DualOracleGateCode.toCircuit_singleton_extQuery O₂ y as t hg]
          congr 1
          have has_le : as.length ≤
              (DualOracleGateCode.extQuery as t :: cs).foldl
                (fun a g => match g with | .extQuery as _ => max a as.length | _ => a) acc := by
            simp only [List.foldl_cons]
            exact (le_max_right acc as.length).trans (hfold_ge cs _)
          have hfn : (fun (a : Fin as.length → Bool) (_ : Fin 1) =>
                let _ := Classical.decPred (· ∈ O₁); decide (List.ofFn a ∈ O₁)) =
              (fun (a : Fin as.length → Bool) (_ : Fin 1) =>
                let _ := Classical.decPred (· ∈ O₂); decide (List.ofFn a ∈ O₂)) := by
            funext a _
            simp [hag (List.ofFn a) (by rw [List.length_ofFn]; exact has_le)]
          exact congrArg (fun fn => xorQuery fn (DualOracleGateCode.wireEmb _ as t hg)) hfn
      · exact ih hrest _ hag
  rw [UniformDualOracleCircuit.runState_eq_run, UniformDualOracleCircuit.runState_eq_run]
  rw [haux (F.gates x.length) (F.wellFormed x.length) 0 hagree]

end Papers.arxiv_2411_00946
