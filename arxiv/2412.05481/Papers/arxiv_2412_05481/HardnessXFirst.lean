module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Denis Deratani Mauá, Guy Van
   den Broeck, YooJung Choi, "A Compositional Atlas for Algebraic Circuits", arXiv:2412.05481,
   https://arxiv.org/abs/2412.05481. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Metric
public import CslibFrontier.Computability.Complexity.Problems.SharpDNF
public import CslibFrontier.Computability.Complexity.Problems.SharpSAT
public import Papers.arxiv_2412_05481.HardnessXFirstDef

import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# `#P`-Hardness of 2AMC under `X`-Firstness (Theorem 6)

This module formalizes **Theorem 6 (`thm:2amc-hard-xfirst`, `main.tex:689-691, 1209-1226`)**
of *"A Compositional Atlas for Algebraic Circuits"* (`arXiv:2412.05481`):

> **Theorem 6 (`twoAMC_xFirst_sharpPMetricHard`)**: 2AMC is `#P`-hard (under polynomial-time
> metric reductions, `Cslib.Complexity.SharpPMetricHard`), even when restricted to univariate
> Boolean circuits that are reachable, smooth, decomposable, deterministic, node-deterministic,
> and `X`-first, paired with the fixed constant-time elementwise mapping `xFirstDivMap`
> (`(a, b) ↦ a / b`, `0 / 0 = 0`).

The proof proceeds in two polynomial-time stages:
1. `#SAT ≤_m #DNF` (`sharpSAT_metricReducible_sharpDNF`, `sharpDNF_sharpPMetricHard`): De Morgan
   duality (`CNF.negate`) yields `SharpSAT φ = 2 ^ φ.numVars - SharpDNF φ.negate`, transferring
   `#P`-hardness from the parsimonious Cook–Levin theorem (`CookLevin.SharpSAT_sharpPHard`).
2. `#DNF ≤_p 2AMC` (`dnfToValidTwoAMCXFirst`): each consistent DNF term `i` is encoded via
   `termBlock` over `X = {0, ..., n - 1}` and `Y = {n, ..., n + l}` (`l = m.size`), conjuncting
   the term with the `l`-bit binary index of `i` and `Y_l = true`. Its exact 2AMC value equals
   `SharpDNF φ` (both over `ℕ` and cast to `ℝ≥0` with `maxEntDivMap`,
   `dnfToTwoAMCXFirst_eval_eq_nnreal`).

## Main definitions

* `dnfToTwoAMCXFirst`, `dnfToValidTwoAMCXFirst`: polynomial-time reduction from `#DNF` to
  `ValidTwoAMCXFirstInstance`.

## Main results

* `sharpSAT_metricReducible_sharpDNF`, `sharpDNF_sharpPMetricHard`: `#DNF` is `#P`-hard.
* `dnfToTwoAMCXFirst_valid`: every reduced instance satisfies all Theorem 6 circuit properties.
* `dnfToValidTwoAMCXFirst_eval`, `dnfToTwoAMCXFirst_eval_eq_nnreal`: parsimonious correctness
  and exact bridge to the `ℝ≥0` probability-semiring 2AMC formulation.
* `computableInPolyTime_dnfToValidTwoAMCXFirst`: polynomial-time computability.
* `twoAMC_xFirst_sharpPMetricHard`: **Theorem 6 (`thm:2amc-hard-xfirst`)**.
* `witness_twoAMC_xFirst_valid`: concrete non-vacuity witness.
-/

public section

namespace Papers.arxiv_2412_05481

open scoped NNReal
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Stage 1: `#SAT ≤_m #DNF` via De Morgan Duality -/

private theorem cnf_vars_negate (φ : CNF ℕ) : CNF.vars φ.negate = CNF.vars φ := by
  unfold CNF.vars CNF.negate
  rw [List.map_flatten, List.map_flatten, List.map_map]
  congr 1
  exact List.map_congr_left fun c _ ↦ Clause.map_fst_negate c

private theorem sharpSAT_add_sharpDNF_negate (φ : CNF ℕ) :
    SharpSAT φ + SharpDNF φ.negate = 2 ^ CNF.numVars φ := by
  unfold SharpSAT SharpDNF CNF.modelCount DNF.modelCount
  have hvars : (CNF.vars φ.negate).toFinset = (CNF.vars φ).toFinset := by
    rw [cnf_vars_negate]
  have hcard :
      (Finset.univ.filter fun τ : (CNF.vars φ.negate).toFinset → Bool ↦
        DNF.eval (CNF.extendAssignment φ.negate τ) φ.negate = true).card =
      (Finset.univ.filter fun τ : (CNF.vars φ).toFinset → Bool ↦
        CNF.eval (CNF.extendAssignment φ τ) φ = false).card := by
    let eV : ↥(CNF.vars φ.negate).toFinset ≃ ↥(CNF.vars φ).toFinset :=
      { toFun := fun v ↦ ⟨v.1, hvars ▸ v.2⟩
        invFun := fun v ↦ ⟨v.1, hvars.symm ▸ v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let e : ((CNF.vars φ.negate).toFinset → Bool) ≃ ((CNF.vars φ).toFinset → Bool) :=
      Equiv.arrowCongr eV (Equiv.refl Bool)
    refine Finset.card_equiv e fun τ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, CNF.eval_negate,
      Bool.not_eq_true']
    have hext : CNF.extendAssignment φ.negate τ = CNF.extendAssignment φ (e τ) := by
      funext v
      unfold CNF.extendAssignment
      by_cases hv : v ∈ (CNF.vars φ).toFinset
      · have hv' : v ∈ (CNF.vars φ.negate).toFinset := hvars.symm ▸ hv
        simp only [hv, hv', ↓reduceDIte, e, eV, Equiv.arrowCongr_apply, Equiv.coe_refl]
        rfl
      · have hv' : v ∉ (CNF.vars φ.negate).toFinset := by rw [hvars]; exact hv
        simp only [hv, hv', ↓reduceDIte]
    rw [hext]
  rw [hcard]
  have hpart :
      (Finset.univ.filter fun τ : (CNF.vars φ).toFinset → Bool ↦
        CNF.eval (CNF.extendAssignment φ τ) φ = true).card +
      (Finset.univ.filter fun τ : (CNF.vars φ).toFinset → Bool ↦
        CNF.eval (CNF.extendAssignment φ τ) φ = false).card =
      Fintype.card ((CNF.vars φ).toFinset → Bool) := by
    rw [← Finset.card_union_of_disjoint]
    · have huniv :
          (Finset.univ.filter fun τ : (CNF.vars φ).toFinset → Bool ↦
            CNF.eval (CNF.extendAssignment φ τ) φ = true) ∪
          (Finset.univ.filter fun τ : (CNF.vars φ).toFinset → Bool ↦
            CNF.eval (CNF.extendAssignment φ τ) φ = false) = Finset.univ := by
        ext τ
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases CNF.eval (CNF.extendAssignment φ τ) φ <;> simp
      rw [huniv, Finset.card_univ]
    · rw [Finset.disjoint_left]
      intro τ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      rw [h1.2] at h2
      exact Bool.noConfusion h2.2
  rw [hpart, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rfl

/-- `#SAT` reduces to `#DNF` by a polynomial-time metric reduction (`CNF.negate` and
`ans ↦ 2 ^ φ.numVars - ans`). -/
theorem sharpSAT_metricReducible_sharpDNF :
    MetricReducible encCNF encDNF encNat encNat SharpSAT SharpDNF := by
  refine ⟨CNF.negate, fun p ↦ 2 ^ CNF.numVars p.1 - p.2, ?_, ?_, ?_⟩
  · have hclause : ComputableInPolyTime (Clause.negate (V := ℕ))
        (encClause encNat) (encClause encNat) := by
      unfold Clause.negate
      fun_prop
    exact (ComputableInPolyTime.map hclause).of_enc_eq fun _ ↦ rfl
  · have hnv : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ CNF.numVars p.1)
        (encPair encCNF encNat) encUnary :=
      (CNF.computableInPolyTime_numVars encNat).comp (ComputableInPolyTime.fst encCNF encNat)
    have hpow : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ 2 ^ CNF.numVars p.1)
        (encPair encCNF encNat) encNat :=
      ComputableInPolyTime.binary_two_pow.comp hnv
    exact ComputableInPolyTime.binary_sub' hpow (ComputableInPolyTime.snd encCNF encNat)
  · intro φ
    have h := sharpSAT_add_sharpDNF_negate φ
    dsimp only
    omega

/-- `#DNF` is `#P`-hard under polynomial-time metric reductions (Valiant 1979). -/
theorem sharpDNF_sharpPMetricHard : SharpPMetricHard encDNF encNat SharpDNF :=
  CookLevin.SharpSAT_sharpPHard.sharpPMetricHard.trans sharpSAT_metricReducible_sharpDNF

/-! ### 2. Stage 2: Reduction `dnfToTwoAMCXFirst` and Validity -/

/-- Polynomial-time reduction from a DNF formula `φ` to a `TwoAMCXFirstInstance` following
`main.tex:1212-1225`. -/
@[expose] def dnfToTwoAMCXFirst (φ : DNF ℕ) : TwoAMCXFirstInstance :=
  let vs := CNF.distinctVars φ
  let n := vs.length
  let terms := φ.filter Term.consistent
  let m := terms.length
  if m = 0 then
    { numX := n
      numY := 1
      gates := termBlock vs 0 [] 0 false 0
      weightsX := List.replicate n (1, 1)
      weightsY := [((0, 1), (1, 1))] }
  else
    let l := m.size
    let stride := termBlockStride n l
    let termGates := terms.zipIdx.flatMap fun ti ↦
      termBlock vs l ti.1 ti.2 true (ti.2 * stride)
    let rootChildren := (List.range m).map fun i ↦ (i + 1) * stride - 1
    { numX := n
      numY := l + 1
      gates := termGates ++ [.sum rootChildren]
      weightsX := List.replicate n (1, 1)
      weightsY := List.replicate l ((1, 1), (1, 1)) ++ [((0, 1), (1, 1))] }

private theorem dnfToTwoAMCXFirst_gates_len_pos (φ : DNF ℕ)
    (hm : (φ.filter Term.consistent).length ≠ 0) :
    (dnfToTwoAMCXFirst φ).gates.length =
      (φ.filter Term.consistent).length *
        termBlockStride (CNF.distinctVars φ).length (φ.filter Term.consistent).length.size + 1 := by
  unfold dnfToTwoAMCXFirst
  simp only [hm, ↓reduceIte, List.length_append, List.length_singleton]
  rw [length_flatMap_const _ _ (termBlockStride (CNF.distinctVars φ).length
        (φ.filter Term.consistent).length.size)
      (fun ti _ ↦ termBlock_length _ _ ti.1 ti.2 true _), List.length_zipIdx]

private theorem isDeterministic_of_isNodeDeterministic {ι : Type*} [DecidableEq ι] [Fintype ι]
    {Dom : ι → Type*} {S : Type*} [CommSemiring S] {N : Type*} [Fintype N]
    (C : AlgCircuit ι Dom S N) (hsm : C.IsSmooth) (hndet : C.IsNodeDeterministic)
    (hvars : C.vars = Finset.univ) : C.IsDeterministic := by
  rw [AlgCircuit.isDeterministic_iff, AlgCircuit.isXDeterministic_iff]
  intro u cs hne hku
  right
  intro p q hpq y₁ y₂ hagree hp1
  have hscope : C.scope (cs.get q) = C.scope (cs.get p) :=
    (AlgCircuit.isSmooth_iff C).mp hsm u cs hne hku (cs.get q) (List.get_mem _ _)
      (cs.get p) (List.get_mem _ _)
  have heq : C.eval (cs.get q) y₂ = C.eval (cs.get q) y₁ :=
    C.eval_congr (cs.get q) fun k hk ↦ (hagree k (Finset.mem_inter.mpr
      ⟨hscope ▸ hk, hvars ▸ Finset.mem_univ k⟩)).symm
  rw [heq]
  exact (AlgCircuit.isNodeDeterministic_iff C).mp hndet u cs hne hku p q hpq y₁ hp1

private theorem toAlgCircuit_evalRoot_cast {a b : ℕ} (hab : a = b) (gates : List BoolGate)
    (wf1 : BoolCircuitDAG.IsWellFormed a gates) (wf2 : BoolCircuitDAG.IsWellFormed b gates)
    (z : Fin a → Bool) :
    (BoolCircuitDAG.toAlgCircuit a gates wf1).evalRoot z =
    (BoolCircuitDAG.toAlgCircuit b gates wf2).evalRoot (fun q ↦ z ⟨q.1, hab ▸ q.2⟩) := by
  subst hab; rfl

private theorem dnfToTwoAMCXFirst_gates_term (φ : DNF ℕ)
    (hm : (φ.filter Term.consistent).length ≠ 0)
    (i : ℕ) (hi : i < (φ.filter Term.consistent).length)
    (k : ℕ) (hk : k < termBlockStride (CNF.distinctVars φ).length
      (φ.filter Term.consistent).length.size)
    (hidx : i * termBlockStride (CNF.distinctVars φ).length
      (φ.filter Term.consistent).length.size + k < (dnfToTwoAMCXFirst φ).gates.length) :
    (dnfToTwoAMCXFirst φ).gates[i * termBlockStride (CNF.distinctVars φ).length
      (φ.filter Term.consistent).length.size + k] =
      (termBlock (CNF.distinctVars φ) (φ.filter Term.consistent).length.size
        (φ.filter Term.consistent)[i] i true
        (i * termBlockStride (CNF.distinctVars φ).length
          (φ.filter Term.consistent).length.size))[k]'(by rw [termBlock_length]; exact hk) := by
  have hgates : (dnfToTwoAMCXFirst φ).gates =
      ((φ.filter Term.consistent).zipIdx.flatMap fun ti ↦
        termBlock (CNF.distinctVars φ) (φ.filter Term.consistent).length.size ti.1 ti.2 true
          (ti.2 * termBlockStride (CNF.distinctVars φ).length
            (φ.filter Term.consistent).length.size)) ++
      [.sum ((List.range (φ.filter Term.consistent).length).map fun j ↦
        (j + 1) * termBlockStride (CNF.distinctVars φ).length
          (φ.filter Term.consistent).length.size - 1)] := by
    unfold dnfToTwoAMCXFirst; simp only [hm, ↓reduceIte]
  have hstride_pos : 0 < termBlockStride (CNF.distinctVars φ).length
      (φ.filter Term.consistent).length.size := termBlockStride_pos _ _
  have htg_len : ((φ.filter Term.consistent).zipIdx.flatMap fun ti ↦
      termBlock (CNF.distinctVars φ) (φ.filter Term.consistent).length.size ti.1 ti.2 true
        (ti.2 * termBlockStride (CNF.distinctVars φ).length
          (φ.filter Term.consistent).length.size)).length =
      (φ.filter Term.consistent).length *
        termBlockStride (CNF.distinctVars φ).length (φ.filter Term.consistent).length.size := by
    rw [length_flatMap_const _ _ (termBlockStride (CNF.distinctVars φ).length
          (φ.filter Term.consistent).length.size)
        (fun ti _ ↦ termBlock_length _ _ ti.1 ti.2 true _), List.length_zipIdx]
  have hlt : i * termBlockStride (CNF.distinctVars φ).length
        (φ.filter Term.consistent).length.size + k <
      (φ.filter Term.consistent).length *
        termBlockStride (CNF.distinctVars φ).length (φ.filter Term.consistent).length.size := by
    have : (i + 1) * termBlockStride (CNF.distinctVars φ).length
        (φ.filter Term.consistent).length.size ≤
      (φ.filter Term.consistent).length * termBlockStride (CNF.distinctVars φ).length
        (φ.filter Term.consistent).length.size := Nat.mul_le_mul_right _ hi
    linarith
  simp only [hgates]
  rw [List.getElem_append_left (by rw [htg_len]; exact hlt)]
  rw [getElem_flatMap_const _ _ (termBlockStride (CNF.distinctVars φ).length
        (φ.filter Term.consistent).length.size) hstride_pos
      (fun ti _ ↦ termBlock_length _ _ ti.1 ti.2 true _)]
  have hd : (i * termBlockStride (CNF.distinctVars φ).length
        (φ.filter Term.consistent).length.size + k) /
      termBlockStride (CNF.distinctVars φ).length (φ.filter Term.consistent).length.size = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hstride_pos, Nat.div_eq_of_lt hk, add_zero]
  have hm' : (i * termBlockStride (CNF.distinctVars φ).length
        (φ.filter Term.consistent).length.size + k) %
      termBlockStride (CNF.distinctVars φ).length (φ.filter Term.consistent).length.size = k := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  simp only [hd, hm', List.getElem_zipIdx, Nat.zero_add]

private theorem dnfToTwoAMCXFirst_gates_root (φ : DNF ℕ)
    (hm : (φ.filter Term.consistent).length ≠ 0) :
    (dnfToTwoAMCXFirst φ).gates[(φ.filter Term.consistent).length *
      termBlockStride (CNF.distinctVars φ).length (φ.filter Term.consistent).length.size]'(by
        rw [dnfToTwoAMCXFirst_gates_len_pos φ hm]; omega) =
      .sum ((List.range (φ.filter Term.consistent).length).map fun i ↦
        (i + 1) * termBlockStride (CNF.distinctVars φ).length
          (φ.filter Term.consistent).length.size - 1) := by
  have hgates : (dnfToTwoAMCXFirst φ).gates =
      ((φ.filter Term.consistent).zipIdx.flatMap fun ti ↦
        termBlock (CNF.distinctVars φ) (φ.filter Term.consistent).length.size ti.1 ti.2 true
          (ti.2 * termBlockStride (CNF.distinctVars φ).length
            (φ.filter Term.consistent).length.size)) ++
      [.sum ((List.range (φ.filter Term.consistent).length).map fun j ↦
        (j + 1) * termBlockStride (CNF.distinctVars φ).length
          (φ.filter Term.consistent).length.size - 1)] := by
    unfold dnfToTwoAMCXFirst; simp only [hm, ↓reduceIte]
  have htg_len : ((φ.filter Term.consistent).zipIdx.flatMap fun ti ↦
      termBlock (CNF.distinctVars φ) (φ.filter Term.consistent).length.size ti.1 ti.2 true
        (ti.2 * termBlockStride (CNF.distinctVars φ).length
          (φ.filter Term.consistent).length.size)).length =
      (φ.filter Term.consistent).length *
        termBlockStride (CNF.distinctVars φ).length (φ.filter Term.consistent).length.size := by
    rw [length_flatMap_const _ _ (termBlockStride (CNF.distinctVars φ).length
          (φ.filter Term.consistent).length.size)
        (fun ti _ ↦ termBlock_length _ _ ti.1 ti.2 true _), List.length_zipIdx]
  simp only [hgates]
  rw [List.getElem_append_right (by rw [htg_len])]
  simp only [htg_len, List.getElem_singleton]

/-- Every instance produced by `dnfToTwoAMCXFirst` satisfies `TwoAMCXFirstInstance.Valid`
(well-formed, reachable, smooth, decomposable, univariate, deterministic, node-deterministic,
`X`-first, spanning `Finset.univ`). -/
theorem dnfToTwoAMCXFirst_valid (φ : DNF ℕ) : (dnfToTwoAMCXFirst φ).Valid := by
  by_cases hm : (φ.filter Term.consistent).length = 0
  · have hinst : dnfToTwoAMCXFirst φ =
        { numX := (CNF.distinctVars φ).length
          numY := 1
          gates := termBlock (CNF.distinctVars φ) 0 [] 0 false 0
          weightsX := List.replicate (CNF.distinctVars φ).length (1, 1)
          weightsY := [((0, 1), (1, 1))] } := by
      unfold dnfToTwoAMCXFirst; simp only [hm, ↓reduceIte]
    rw [hinst]
    set vs := CNF.distinctVars φ
    have hstride : termBlockStride vs.length 0 = 4 * vs.length + 1 := by
      rw [termBlockStride_eq]; omega
    have hgl : (termBlock vs 0 [] 0 false 0).length = termBlockStride vs.length 0 :=
      termBlock_length vs 0 [] 0 false 0
    have hslice : ∀ (k : ℕ) (hk : k < termBlockStride vs.length 0)
        (hbk : 0 + k < (termBlock vs 0 [] 0 false 0).length),
        (termBlock vs 0 [] 0 false 0)[0 + k] =
          (termBlock vs 0 [] 0 false 0)[k]'(by rw [termBlock_length]; exact hk) := by
      intro k hk hbk; simp only [Nat.zero_add]
    have hwf : BoolCircuitDAG.IsWellFormed (vs.length + 1) (termBlock vs 0 [] 0 false 0) := by
      refine ⟨fun he ↦ ?_, ?_⟩
      · have := congrArg List.length he; rw [hgl, hstride, List.length_nil] at this; omega
      · intro u
        exact termBlock_wf_at vs 0 [] 0 false 0 hslice (Nat.zero_le _) (by have := u.2; omega)
    set C := BoolCircuitDAG.toAlgCircuit (vs.length + 1) (termBlock vs 0 [] 0 false 0) hwf
    have hprops := fun u : Fin (termBlock vs 0 [] 0 false 0).length ↦
      termBlock_node_props vs 0 [] 0 false 0 hwf (by omega) hslice
        (Nat.zero_le _) (by omega) (u := u)
    have hC_sm : C.IsSmooth := by
      rw [AlgCircuit.isSmooth_iff]; intro u cs hne hku v hv w hw
      exact (hprops u).1 cs hne hku v hv w hw
    have hC_ndet : C.IsNodeDeterministic := by
      rw [AlgCircuit.isNodeDeterministic_iff]; intro u cs hne hku p q hpq x hpx
      exact (hprops u).2.2.1 cs hne hku p q hpq x hpx
    have hC_vars : C.vars = Finset.univ := by
      rw [AlgCircuit.vars_eq]
      have hse := termBlock_scope_and_eval vs 0 [] 0 false 0 hwf (by omega) hslice
        (termBlockStride vs.length 0 - 1) (by omega)
      have hroot : (⟨0 + (termBlockStride vs.length 0 - 1), by omega⟩ :
          Fin (termBlock vs 0 [] 0 false 0).length) = C.root := Fin.ext (by
        dsimp only; rw [BoolCircuitDAG.toAlgCircuit_root_val, hgl]; omega)
      rw [hroot, termBlockScope_last] at hse
      exact hse.1
    refine
      { wf := hwf
        weightsX_len := List.length_replicate
        weightsY_len := rfl
        reachable := by
          rw [AlgCircuit.isReachable_iff]; intro u
          have htop : C.Reachable ⟨0 + (termBlockStride vs.length 0 - 1), by omega⟩ := by
            have hroot : (⟨0 + (termBlockStride vs.length 0 - 1), by omega⟩ :
                Fin (termBlock vs 0 [] 0 false 0).length) = C.root := Fin.ext (by
              dsimp only; rw [BoolCircuitDAG.toAlgCircuit_root_val, hgl]; omega)
            rw [hroot]; exact AlgCircuit.Reachable.root
          have hu2 : u.1 < (termBlock vs 0 [] 0 false 0).length := u.2
          have hr := termBlock_reachable vs 0 [] 0 false 0 hwf (by omega) hslice htop u.1
            (by omega)
          have h2 : (⟨0 + u.1, by omega⟩ : Fin (termBlock vs 0 [] 0 false 0).length) = u :=
            Fin.ext (by dsimp only; omega)
          rwa [h2] at hr
        smooth := hC_sm
        decomposable := by
          rw [AlgCircuit.isDecomposable_iff]; intro u a b hku
          exact (hprops u).2.1 a b hku
        univariate := BoolCircuitDAG.toAlgCircuit_isUnivariate _ _ hwf
        deterministic := isDeterministic_of_isNodeDeterministic C hC_sm hC_ndet hC_vars
        nodeDeterministic := hC_ndet
        xFirst := by
          rw [AlgCircuit.isXFirst_iff]; intro u a b hku
          rcases (hprops u).2.2.2 a b hku with ⟨ha | ha, hb | hb⟩ | ⟨_, hb⟩ | ⟨ha, _⟩
          · exact Or.inl ha
          · exact Or.inl ha
          · exact Or.inr (Or.inl hb)
          · exact Or.inr (Or.inr ⟨ha, hb⟩)
          · exact Or.inr (Or.inl hb)
          · exact Or.inl ha
        vars_eq := hC_vars }
  · have hgl0 := dnfToTwoAMCXFirst_gates_len_pos φ hm
    have hgt0 := fun i hi k hk hidx ↦ dnfToTwoAMCXFirst_gates_term φ hm i hi k hk hidx
    have hgr0 := dnfToTwoAMCXFirst_gates_root φ hm
    have hinst : dnfToTwoAMCXFirst φ =
        { numX := (CNF.distinctVars φ).length
          numY := (φ.filter Term.consistent).length.size + 1
          gates := (dnfToTwoAMCXFirst φ).gates
          weightsX := List.replicate (CNF.distinctVars φ).length (1, 1)
          weightsY := List.replicate (φ.filter Term.consistent).length.size ((1, 1), (1, 1)) ++
            [((0, 1), (1, 1))] } := by
      cases h : dnfToTwoAMCXFirst φ with
      | mk nx ny gs wx wy =>
        have h' : { numX := nx, numY := ny, gates := gs, weightsX := wx, weightsY := wy } =
            dnfToTwoAMCXFirst φ := h.symm
        unfold dnfToTwoAMCXFirst at h; simp only [hm, ↓reduceIte] at h
        cases h; rfl
    set vs := CNF.distinctVars φ
    set terms := φ.filter Term.consistent
    set m := terms.length
    set l := m.size
    set stride := termBlockStride vs.length l
    have hstride_pos : 0 < stride := termBlockStride_pos vs.length l
    have hgl : (dnfToTwoAMCXFirst φ).gates.length = m * stride + 1 := hgl0
    have hslice_i : ∀ i (hi : i < m),
        ∀ (k : ℕ) (hk : k < stride) (hbk : i * stride + k < (dnfToTwoAMCXFirst φ).gates.length),
          (dnfToTwoAMCXFirst φ).gates[i * stride + k] =
            (termBlock vs l terms[i] i true (i * stride))[k]'(by
              rw [termBlock_length]; exact hk) := hgt0
    have hbound_i : ∀ i < m, i * stride + stride ≤ (dnfToTwoAMCXFirst φ).gates.length := by
      intro i hi
      have h1 : (i + 1) * stride ≤ m * stride := Nat.mul_le_mul_right stride hi
      have h2 : (i + 1) * stride = i * stride + stride := by ring
      rw [hgl]; omega
    have hwf0 : BoolCircuitDAG.IsWellFormed (vs.length + (l + 1)) (dnfToTwoAMCXFirst φ).gates := by
      have hne_g : (dnfToTwoAMCXFirst φ).gates ≠ [] := fun he ↦ by
        have := congrArg List.length he; rw [hgl, List.length_nil] at this; omega
      refine ⟨hne_g, fun u ↦ ?_⟩
      by_cases hroot : u.1 = m * stride
      · have hgu : (dnfToTwoAMCXFirst φ).gates.get u =
            .sum ((List.range m).map fun i ↦ (i + 1) * stride - 1) := by
          rw [List.get_eq_getElem]; simpa [hroot] using hgr0
        rw [hgu]
        refine ⟨by simp [hm], fun c hc ↦ ?_⟩
        rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
        rw [List.mem_range] at hi
        have h1 : (i + 1) * stride ≤ m * stride := Nat.mul_le_mul_right stride hi
        have hpos : 0 < (i + 1) * stride := Nat.mul_pos (Nat.succ_pos i) hstride_pos
        omega
      · have hlt : u.1 < m * stride := by have := u.2; omega
        set i := u.1 / stride
        have hi : i < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hlo : i * stride ≤ u.1 := Nat.mul_div_le u.1 stride |> fun h ↦ by
          rwa [Nat.mul_comm] at h
        have hhi : u.1 < i * stride + stride := by
          have hdm : stride * i + u.1 % stride = u.1 := Nat.div_add_mod u.1 stride
          have hmod := Nat.mod_lt u.1 hstride_pos
          have hcomm : stride * i = i * stride := Nat.mul_comm stride i
          omega
        exact termBlock_wf_at vs l terms[i] i true (i * stride) (hslice_i i hi) hlo hhi
    set C := BoolCircuitDAG.toAlgCircuit (vs.length + (l + 1)) (dnfToTwoAMCXFirst φ).gates hwf0
    have hgu_root : (dnfToTwoAMCXFirst φ).gates.get C.root =
        .sum ((List.range m).map fun i ↦ (i + 1) * stride - 1) := by
      rw [List.get_eq_getElem]
      have hrv : C.root.1 = m * stride := by rw [BoolCircuitDAG.toAlgCircuit_root_val, hgl]; omega
      simpa [hrv] using hgr0
    obtain ⟨cs_root, hne_root, hmap_root, hku_root⟩ :=
      BoolCircuitDAG.toAlgCircuit_kind_sum hwf0 hgu_root
    have hcs_root_len : cs_root.length = m := by
      simpa only [List.length_map, List.length_range] using congrArg List.length hmap_root
    have hcs_root_get : ∀ p : Fin cs_root.length,
        (cs_root.get p).1 = (p.1 + 1) * stride - 1 := fun p ↦ by
      have h1 := congrArg (fun lst ↦ lst[p.1]?) hmap_root
      simp only [List.getElem?_map, List.getElem?_eq_getElem p.2,
        List.getElem?_eq_getElem (show p.1 < (List.range m).length by simp; omega),
        Option.map_some, Option.some.injEq, List.getElem_range] at h1
      simpa [List.get_eq_getElem] using h1
    have hchild_lt : ∀ i < m, (i + 1) * stride - 1 < (dnfToTwoAMCXFirst φ).gates.length :=
      fun i hi ↦ by
        have := hbound_i i hi
        have : (i + 1) * stride = i * stride + stride := by ring
        omega
    have hchild_scope : ∀ i (hi : i < m),
        C.scope ⟨(i + 1) * stride - 1, hchild_lt i hi⟩ = Finset.univ := by
      intro i hi
      have hse := termBlock_scope_and_eval vs l terms[i] i true (i * stride) hwf0 (hbound_i i hi)
        (hslice_i i hi) (stride - 1) (by omega)
      have heq : (⟨i * stride + (stride - 1), by have := hbound_i i hi; omega⟩ :
          Fin (dnfToTwoAMCXFirst φ).gates.length) =
          ⟨(i + 1) * stride - 1, hchild_lt i hi⟩ := Fin.ext (by
        dsimp only
        have : (i + 1) * stride = i * stride + stride := by ring
        omega)
      rw [← heq, hse.1, termBlockScope_last]
    have hchild_eval_y : ∀ i (hi : i < m) x,
        C.eval ⟨(i + 1) * stride - 1, hchild_lt i hi⟩ x ≠ 0 →
        ∀ r (hr : r < l), x ⟨vs.length + r, by omega⟩ = i.testBit r := by
      intro i hi x hne r hr
      have hse := termBlock_scope_and_eval vs l terms[i] i true (i * stride) hwf0 (hbound_i i hi)
        (hslice_i i hi) (stride - 1) (by omega)
      have heq : (⟨i * stride + (stride - 1), by have := hbound_i i hi; omega⟩ :
          Fin (dnfToTwoAMCXFirst φ).gates.length) =
          ⟨(i + 1) * stride - 1, hchild_lt i hi⟩ := Fin.ext (by
        dsimp only
        have : (i + 1) * stride = i * stride + stride := by ring
        omega)
      rw [← heq, hse.2 x] at hne
      have ht_cons : terms[i].consistent = true :=
        (List.mem_filter.mp (List.getElem_mem hi)).2
      have ht_vars : ∀ lit ∈ terms[i], lit.1 ∈ vs := fun lit hlit ↦ by
        rw [CNF.mem_distinctVars]
        have hmem_phi : terms[i] ∈ φ := (List.mem_filter.mp (List.getElem_mem hi)).1
        exact CNF.mem_vars.mpr ⟨terms[i], hmem_phi, lit.2, hlit⟩
      rw [termBlockEval_last_iff vs (CNF.nodup_distinctVars φ) l terms[i] ht_cons ht_vars i true x]
        at hne
      split_ifs at hne with hcond
      · simpa only [yTargetBit_of_lt hr] using hcond.1 r (by omega) (by omega)
      · exact (hne rfl).elim
    have hroot_det : ∀ (p q : Fin cs_root.length), p ≠ q → ∀ x,
        C.eval (cs_root.get p) x ≠ 0 → C.eval (cs_root.get q) x = 0 := by
      intro p q hpq x hpx
      by_contra hqx
      have hp_eq : cs_root.get p = ⟨(p.1 + 1) * stride - 1, hchild_lt p.1 (by omega)⟩ :=
        Fin.ext (hcs_root_get p)
      have hq_eq : cs_root.get q = ⟨(q.1 + 1) * stride - 1, hchild_lt q.1 (by omega)⟩ :=
        Fin.ext (hcs_root_get q)
      rw [hp_eq] at hpx; rw [hq_eq] at hqx
      have hp_bits := hchild_eval_y p.1 (by omega) x hpx
      have hq_bits := hchild_eval_y q.1 (by omega) x hqx
      have hp_lt : p.1 < 2 ^ l := lt_trans (by omega) (Nat.lt_size_self m)
      have hq_lt : q.1 < 2 ^ l := lt_trans (by omega) (Nat.lt_size_self m)
      have heq_pq : p.1 = q.1 := Nat.eq_of_testBit_eq fun r ↦ by
        by_cases hr : r < l
        · rw [← hp_bits r hr, hq_bits r hr]
        · have hle : 2 ^ l ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.testBit_eq_false_of_lt (hp_lt.trans_le hle),
              Nat.testBit_eq_false_of_lt (hq_lt.trans_le hle)]
      exact hpq (Fin.ext heq_pq)
    have hsplit_u : ∀ u : Fin (dnfToTwoAMCXFirst φ).gates.length, u ≠ C.root →
        ∃ (i : ℕ) (hi : i < m), i * stride ≤ u.1 ∧ u.1 < i * stride + stride := fun u hru ↦ by
      have hrv : C.root.1 = m * stride := by rw [BoolCircuitDAG.toAlgCircuit_root_val, hgl]; omega
      have hlt : u.1 < m * stride := by
        have : u.1 ≠ m * stride := fun h ↦ hru (Fin.ext (h.trans hrv.symm))
        have := u.2; omega
      refine ⟨u.1 / stride, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), ?_, ?_⟩
      · have := Nat.mul_div_le u.1 stride; rwa [Nat.mul_comm] at this
      · have hdm := Nat.div_add_mod u.1 stride
        have hmod := Nat.mod_lt u.1 hstride_pos
        have hcomm : stride * (u.1 / stride) = (u.1 / stride) * stride := Nat.mul_comm _ _
        omega
    have hC_reach : C.IsReachable := by
      rw [AlgCircuit.isReachable_iff]; intro u
      by_cases hru : u = C.root
      · subst hru; exact AlgCircuit.Reachable.root
      · obtain ⟨i, hi, hlo, hhi⟩ := hsplit_u u hru
        set k := u.1 - i * stride
        have hmem : (⟨(i + 1) * stride - 1, hchild_lt i hi⟩ :
            Fin (dnfToTwoAMCXFirst φ).gates.length) ∈ cs_root := by
          have h1 : cs_root.get ⟨i, by omega⟩ =
              ⟨(i + 1) * stride - 1, hchild_lt i hi⟩ :=
            Fin.ext (hcs_root_get ⟨i, by omega⟩)
          rw [← h1]; exact List.get_mem _ _
        have htop : C.Reachable ⟨i * stride + (stride - 1), by have := hbound_i i hi; omega⟩ := by
          have heq : (⟨(i + 1) * stride - 1, hchild_lt i hi⟩ :
              Fin (dnfToTwoAMCXFirst φ).gates.length) =
              ⟨i * stride + (stride - 1), by have := hbound_i i hi; omega⟩ := Fin.ext (by
            dsimp only
            have : (i + 1) * stride = i * stride + stride := by ring
            omega)
          rw [← heq]; exact AlgCircuit.Reachable.sum AlgCircuit.Reachable.root hku_root hmem
        have hr := termBlock_reachable vs l terms[i] i true (i * stride) hwf0 (hbound_i i hi)
          (hslice_i i hi) htop k (by omega)
        have hueq : (⟨i * stride + k, by have := hbound_i i hi; omega⟩ :
            Fin (dnfToTwoAMCXFirst φ).gates.length) = u :=
          Fin.ext (by dsimp only; omega)
        rwa [hueq] at hr
    have hC_sm : C.IsSmooth := by
      rw [AlgCircuit.isSmooth_iff]; intro u cs hne hku v hv w hw
      by_cases hru : u = C.root
      · subst hru; rw [hku_root] at hku; cases hku
        obtain ⟨pv, rfl⟩ := List.mem_iff_get.mp hv
        obtain ⟨pw, rfl⟩ := List.mem_iff_get.mp hw
        have hpv : cs_root.get pv = ⟨(pv.1 + 1) * stride - 1, hchild_lt pv.1 (by omega)⟩ :=
          Fin.ext (hcs_root_get pv)
        have hpw : cs_root.get pw = ⟨(pw.1 + 1) * stride - 1, hchild_lt pw.1 (by omega)⟩ :=
          Fin.ext (hcs_root_get pw)
        rw [hpv, hpw, hchild_scope pv.1 (by omega), hchild_scope pw.1 (by omega)]
      · obtain ⟨i, hi, hlo, hhi⟩ := hsplit_u u hru
        exact (termBlock_node_props vs l terms[i] i true (i * stride) hwf0 (hbound_i i hi)
          (hslice_i i hi) hlo hhi).1 cs hne hku v hv w hw
    have hC_dec : C.IsDecomposable := by
      rw [AlgCircuit.isDecomposable_iff]; intro u a b hku
      by_cases hru : u = C.root
      · subst hru; rw [hku_root] at hku; cases hku
      · obtain ⟨i, hi, hlo, hhi⟩ := hsplit_u u hru
        exact (termBlock_node_props vs l terms[i] i true (i * stride) hwf0 (hbound_i i hi)
          (hslice_i i hi) hlo hhi).2.1 a b hku
    have hC_ndet : C.IsNodeDeterministic := by
      rw [AlgCircuit.isNodeDeterministic_iff]; intro u cs hne hku p q hpq x hpx
      by_cases hru : u = C.root
      · subst hru; rw [hku_root] at hku; cases hku
        exact hroot_det p q hpq x hpx
      · obtain ⟨i, hi, hlo, hhi⟩ := hsplit_u u hru
        exact (termBlock_node_props vs l terms[i] i true (i * stride) hwf0 (hbound_i i hi)
          (hslice_i i hi) hlo hhi).2.2.1 cs hne hku p q hpq x hpx
    have hC_xf : C.IsXFirst (Finset.univ.filter fun v ↦ v.1 < vs.length)
        (Finset.univ.filter fun v ↦ vs.length ≤ v.1) := by
      rw [AlgCircuit.isXFirst_iff]; intro u a b hku
      by_cases hru : u = C.root
      · subst hru; rw [hku_root] at hku; cases hku
      · obtain ⟨i, hi, hlo, hhi⟩ := hsplit_u u hru
        rcases (termBlock_node_props vs l terms[i] i true (i * stride) hwf0 (hbound_i i hi)
          (hslice_i i hi) hlo hhi).2.2.2 a b hku with ⟨ha | ha, hb | hb⟩ | ⟨_, hb⟩ | ⟨ha, _⟩
        · exact Or.inl ha
        · exact Or.inl ha
        · exact Or.inr (Or.inl hb)
        · exact Or.inr (Or.inr ⟨ha, hb⟩)
        · exact Or.inr (Or.inl hb)
        · exact Or.inl ha
    have hC_vars : C.vars = Finset.univ := by
      rw [AlgCircuit.vars_eq, C.scope_sum hku_root]
      have hmap : cs_root.map C.scope = cs_root.map fun _ ↦ Finset.univ :=
        List.map_congr_left fun v hv ↦ by
          obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hv
          have hp : cs_root.get p = ⟨(p.1 + 1) * stride - 1, hchild_lt p.1 (by omega)⟩ :=
            Fin.ext (hcs_root_get p)
          rw [hp, hchild_scope p.1 (by omega)]
      rw [hmap]
      have hfold : ∀ (ls : List (Fin (dnfToTwoAMCXFirst φ).gates.length)), ls ≠ [] →
          (ls.map fun _ ↦ (Finset.univ : Finset (Fin (vs.length + (l + 1))))).foldr (· ∪ ·) ∅ =
            Finset.univ := by
        intro ls hls
        induction ls with
        | nil => exact (hls rfl).elim
        | cons a tl ih =>
          cases tl with
          | nil => simp
          | cons b bs =>
            rw [List.map_cons, List.foldr_cons, ih (List.cons_ne_nil b bs), Finset.union_idempotent]
      exact hfold cs_root hne_root
    have hC_det : C.IsDeterministic :=
      isDeterministic_of_isNodeDeterministic C hC_sm hC_ndet hC_vars
    rw [hinst]
    refine
      { wf := hwf0
        weightsX_len := List.length_replicate
        weightsY_len := by simp [l]
        reachable := hC_reach
        smooth := hC_sm
        decomposable := hC_dec
        univariate := BoolCircuitDAG.toAlgCircuit_isUnivariate _ _ hwf0
        deterministic := hC_det
        nodeDeterministic := hC_ndet
        xFirst := hC_xf
        vars_eq := hC_vars }

/-- Bundled valid `X`-first 2AMC instance produced by the `#DNF` reduction. -/
@[expose] def dnfToValidTwoAMCXFirst (φ : DNF ℕ) : ValidTwoAMCXFirstInstance :=
  ⟨dnfToTwoAMCXFirst φ, dnfToTwoAMCXFirst_valid φ⟩

/-! ### 3. Parsimonious Evaluation & `ℝ≥0` Semiring Bridge -/

private theorem dnf_eval_filter_consistent (σ : ℕ → Bool) (φ : DNF ℕ) :
    DNF.eval σ (φ.filter Term.consistent) = DNF.eval σ φ := by
  rw [Bool.eq_iff_iff, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
  constructor
  · rintro ⟨t, ht, hev⟩; exact ⟨t, (List.mem_filter.mp ht).1, hev⟩
  · rintro ⟨t, ht, hev⟩
    exact ⟨t, List.mem_filter.mpr ⟨ht, Term.consistent_iff_exists_eval.mpr ⟨σ, hev⟩⟩, hev⟩

private theorem dnfToTwoAMCXFirst_inner_sum (φ : DNF ℕ)
    (wX : Assign (fun _ : Fin ((dnfToValidTwoAMCXFirst φ).1.numX +
      (dnfToValidTwoAMCXFirst φ).1.numY) ↦ Bool) (dnfToValidTwoAMCXFirst φ).1.xVars) :
    let inst := dnfToValidTwoAMCXFirst φ
    let C := BoolCircuitDAG.toAlgCircuit (inst.1.numX + inst.1.numY) inst.1.gates inst.2.wf
    let xVec : Fin (CNF.numVars φ) → Bool := fun j ↦
      wX ⟨⟨j.1, by
        unfold dnfToValidTwoAMCXFirst dnfToTwoAMCXFirst; dsimp only
        have hnv := CNF.length_distinctVars φ; split_ifs <;> dsimp only <;> omega⟩, by
        rw [TwoAMCXFirstInstance.mem_xVars_iff]
        unfold dnfToValidTwoAMCXFirst dnfToTwoAMCXFirst; dsimp only
        have hnv := CNF.length_distinctVars φ; split_ifs <;> dsimp only <;> omega⟩
    let inner := ∑ wY : Assign (fun _ : Fin (inst.1.numX + inst.1.numY) ↦ Bool) inst.1.yVars,
      supportMap (S := BoolSemiring) (S' := ℕ × ℕ)
        (C.evalRoot (override (override (fun _ ↦ false) wX) wY)) *
        ∏ j ∈ inst.1.yVars, inst.1.omegaY j (override (override (fun _ ↦ false) wX) wY j)
    (DNF.eval (wordAssignment (CNF.distinctVars φ) (List.ofFn xVec)) φ = true →
      ∃ k : ℕ, 0 < k ∧ inner = (k, k)) ∧
    (DNF.eval (wordAssignment (CNF.distinctVars φ) (List.ofFn xVec)) φ = false →
      inner.1 = 0) := by
  classical
  dsimp only
  set vs := CNF.distinctVars φ
  have hnv : vs.length = CNF.numVars φ := CNF.length_distinctVars φ
  by_cases hm : (φ.filter Term.consistent).length = 0
  · have hnumX : (dnfToValidTwoAMCXFirst φ).1.numX = vs.length := by
      unfold dnfToValidTwoAMCXFirst dnfToTwoAMCXFirst; simp only [hm, ↓reduceIte, vs]
    have hnumY : (dnfToValidTwoAMCXFirst φ).1.numY = 1 := by
      unfold dnfToValidTwoAMCXFirst dnfToTwoAMCXFirst; simp only [hm, ↓reduceIte]
    have hgl : (dnfToValidTwoAMCXFirst φ).1.gates.length = termBlockStride vs.length 0 := by
      unfold dnfToValidTwoAMCXFirst dnfToTwoAMCXFirst; simp only [hm, ↓reduceIte, vs]
      exact termBlock_length vs 0 [] 0 false 0
    have hslice : ∀ (k : ℕ) (hk : k < termBlockStride vs.length 0)
        (hbk : 0 + k < (dnfToValidTwoAMCXFirst φ).1.gates.length),
        (dnfToValidTwoAMCXFirst φ).1.gates[0 + k] = (termBlock vs 0 [] 0 false 0)[k]'(by
          rw [termBlock_length]; exact hk) := by
      intro k hk hbk; unfold dnfToValidTwoAMCXFirst dnfToTwoAMCXFirst
      simp only [hm, ↓reduceIte, Nat.zero_add, vs]
    have hwy0 : (dnfToValidTwoAMCXFirst φ).1.weightsY = [((0, 1), (1, 1))] := by
      unfold dnfToValidTwoAMCXFirst dnfToTwoAMCXFirst; simp only [hm, ↓reduceIte]
    have hfalse : DNF.eval (wordAssignment vs (List.ofFn fun j : Fin (CNF.numVars φ) ↦
        wX ⟨⟨j.1, by rw [hnumX, hnumY]; omega⟩, by
          rw [TwoAMCXFirstInstance.mem_xVars_iff]; dsimp only; omega⟩)) φ = false := by
      rw [← dnf_eval_filter_consistent]
      have hnil : φ.filter Term.consistent = [] := List.eq_nil_of_length_eq_zero hm
      rw [hnil]; rfl
    refine ⟨(fun htrue ↦ by rw [hfalse] at htrue; cases htrue), fun _ ↦ ?_⟩
    rw [Prod.fst_sum]
    refine Finset.sum_eq_zero fun wY _ ↦ ?_
    simp only [Prod.fst_mul]
    have hny_mem : (⟨vs.length, by rw [hnumX, hnumY]; omega⟩ :
        Fin ((dnfToValidTwoAMCXFirst φ).1.numX + (dnfToValidTwoAMCXFirst φ).1.numY)) ∈
        (dnfToValidTwoAMCXFirst φ).1.yVars := by
      rw [TwoAMCXFirstInstance.mem_yVars_iff]; dsimp only; omega
    cases hwy : wY ⟨⟨vs.length, by rw [hnumX, hnumY]; omega⟩, hny_mem⟩
    · have hprod0 : (∏ j ∈ (dnfToValidTwoAMCXFirst φ).1.yVars,
          (dnfToValidTwoAMCXFirst φ).1.omegaY j
            (override (override (fun _ ↦ false) wX) wY j)).1 = 0 := by
        rw [Prod.fst_prod]
        refine Finset.prod_eq_zero hny_mem ?_
        have hidx : (⟨vs.length, by rw [hnumX, hnumY]; omega⟩ :
            Fin ((dnfToValidTwoAMCXFirst φ).1.numX + (dnfToValidTwoAMCXFirst φ).1.numY)).1 -
            (dnfToValidTwoAMCXFirst φ).1.numX < (dnfToValidTwoAMCXFirst φ).1.weightsY.length := by
          dsimp only; rw [hwy0]; simp; omega
        rw [override_mem _ _ hny_mem, hwy, TwoAMCXFirstInstance.omegaY_of_lt _ hidx]
        simp only [hwy0, show vs.length - (dnfToValidTwoAMCXFirst φ).1.numX = 0 by omega,
          Bool.false_eq_true, ↓reduceIte, List.getElem_singleton]
      rw [hprod0, mul_zero]
    · have hwf0 : BoolCircuitDAG.IsWellFormed (vs.length + (0 + 1))
          (dnfToValidTwoAMCXFirst φ).1.gates := by
        simpa [hnumX, hnumY] using (dnfToValidTwoAMCXFirst φ).2.wf
      have hstride_pos0 : 0 < termBlockStride vs.length 0 := termBlockStride_pos vs.length 0
      have hse := termBlock_scope_and_eval vs 0 [] 0 false 0 hwf0 (by omega) hslice
        (termBlockStride vs.length 0 - 1) (by omega)
      have hev0 : (BoolCircuitDAG.toAlgCircuit _ _ (dnfToValidTwoAMCXFirst φ).2.wf).evalRoot
          (override (override (fun _ ↦ false) wX) wY) = 0 := by
        have hroot : (⟨0 + (termBlockStride vs.length 0 - 1), by omega⟩ :
              Fin (dnfToValidTwoAMCXFirst φ).1.gates.length) =
            (BoolCircuitDAG.toAlgCircuit (vs.length + (0 + 1))
              (dnfToValidTwoAMCXFirst φ).1.gates hwf0).root := Fin.ext (by
          dsimp only; rw [BoolCircuitDAG.toAlgCircuit_root_val, hgl]; omega)
        have hev' := hse.2 (fun i ↦ override (override (fun _ ↦ false) wX) wY
          ⟨i.1, by rw [hnumX, hnumY]; exact i.2⟩)
        rw [termBlockEval_last_iff vs (CNF.nodup_distinctVars φ) 0 [] rfl (by simp) 0 false] at hev'
        have hnot : ¬(∀ s ≤ 0, ∀ hs : vs.length + s < vs.length + (0 + 1),
            override (override (fun _ ↦ false) wX) wY
              ⟨(⟨vs.length + s, hs⟩ : Fin (vs.length + (0 + 1))).1, by
                rw [hnumX, hnumY]; exact hs⟩ =
              yTargetBit 0 0 false s) := by
          intro h
          have h0 := h 0 (le_refl 0) (by omega)
          rw [yTargetBit_of_le (Nat.zero_le 0)] at h0
          simp only [Nat.add_zero] at h0
          rw [override_mem _ _ hny_mem, hwy] at h0
          cases h0
        rw [ite_eq_right (fun h ↦ hnot h.1)] at hev'
        have hconv := toAlgCircuit_evalRoot_cast
          (show (dnfToValidTwoAMCXFirst φ).1.numX + (dnfToValidTwoAMCXFirst φ).1.numY =
            vs.length + (0 + 1) by omega)
          (dnfToValidTwoAMCXFirst φ).1.gates (dnfToValidTwoAMCXFirst φ).2.wf hwf0
          (override (override (fun _ ↦ false) wX) wY)
        rw [hconv, AlgCircuit.evalRoot_eq, ← hroot]
        exact hev'
      rw [hev0, supportMap_zero]; simp
  · have hnumX : (dnfToValidTwoAMCXFirst φ).1.numX = vs.length := by
      unfold dnfToValidTwoAMCXFirst dnfToTwoAMCXFirst; simp only [hm, ↓reduceIte, vs]
    have hnumY : (dnfToValidTwoAMCXFirst φ).1.numY =
        (φ.filter Term.consistent).length.size + 1 := by
      unfold dnfToValidTwoAMCXFirst dnfToTwoAMCXFirst; simp only [hm, ↓reduceIte]
    have hwy_list : (dnfToValidTwoAMCXFirst φ).1.weightsY =
        List.replicate (φ.filter Term.consistent).length.size ((1, 1), (1, 1)) ++
          [((0, 1), (1, 1))] := by
      unfold dnfToValidTwoAMCXFirst dnfToTwoAMCXFirst; simp only [hm, ↓reduceIte]
    have hgl : (dnfToValidTwoAMCXFirst φ).1.gates.length = (φ.filter Term.consistent).length *
        termBlockStride vs.length (φ.filter Term.consistent).length.size + 1 :=
      dnfToTwoAMCXFirst_gates_len_pos φ hm
    have hgr0 := dnfToTwoAMCXFirst_gates_root φ hm
    have hgt0 := fun i hi k hk hidx ↦ dnfToTwoAMCXFirst_gates_term φ hm i hi k hk hidx
    set terms := φ.filter Term.consistent
    set m := terms.length
    set l := m.size
    set stride := termBlockStride vs.length l
    have hstride_pos : 0 < stride := termBlockStride_pos vs.length l
    have hwf0 : BoolCircuitDAG.IsWellFormed (vs.length + (l + 1))
        (dnfToValidTwoAMCXFirst φ).1.gates := by
      simpa [hnumX, hnumY] using (dnfToValidTwoAMCXFirst φ).2.wf
    set C0 := BoolCircuitDAG.toAlgCircuit (vs.length + (l + 1))
      (dnfToValidTwoAMCXFirst φ).1.gates hwf0
    have hbound_i : ∀ i < m, i * stride + stride ≤ (dnfToValidTwoAMCXFirst φ).1.gates.length :=
      fun i hi ↦ by
        have : (i + 1) * stride ≤ m * stride := Nat.mul_le_mul_right stride hi
        have : (i + 1) * stride = i * stride + stride := by ring
        rw [hgl]; omega
    have hgu_root : (dnfToValidTwoAMCXFirst φ).1.gates.get C0.root =
        .sum ((List.range m).map fun i ↦ (i + 1) * stride - 1) := by
      rw [List.get_eq_getElem]
      have hrv : C0.root.1 = m * stride := by rw [BoolCircuitDAG.toAlgCircuit_root_val, hgl]; omega
      simpa [dnfToValidTwoAMCXFirst, hrv] using hgr0
    obtain ⟨cs_root, hne_root, hmap_root, hku_root⟩ :=
      BoolCircuitDAG.toAlgCircuit_kind_sum hwf0 hgu_root
    have hcs_root_len : cs_root.length = m := by
      simpa only [List.length_map, List.length_range] using congrArg List.length hmap_root
    have hcs_root_get : ∀ p : Fin cs_root.length,
        (cs_root.get p).1 = (p.1 + 1) * stride - 1 := fun p ↦ by
      have h1 := congrArg (fun lst ↦ lst[p.1]?) hmap_root
      simp only [List.getElem?_map, List.getElem?_eq_getElem p.2,
        List.getElem?_eq_getElem (show p.1 < (List.range m).length by simp; omega),
        Option.map_some, Option.some.injEq, List.getElem_range] at h1
      simpa [List.get_eq_getElem] using h1
    set xVec : Fin (CNF.numVars φ) → Bool := fun j ↦
      wX ⟨⟨j.1, by rw [hnumX, hnumY]; omega⟩, by
        rw [TwoAMCXFirstInstance.mem_xVars_iff]; dsimp only; omega⟩
    set σ := wordAssignment vs (List.ofFn xVec)
    have hroot_eval_iff : ∀ wY : Assign (fun _ ↦ Bool) (dnfToValidTwoAMCXFirst φ).1.yVars,
        (BoolCircuitDAG.toAlgCircuit _ _ (dnfToValidTwoAMCXFirst φ).2.wf).evalRoot
          (override (override (fun _ ↦ false) wX) wY) = 1 ↔
        ∃ (i : ℕ) (hi : i < m),
          (∀ s ≤ l, ∀ hs : vs.length + s <
              (dnfToValidTwoAMCXFirst φ).1.numX + (dnfToValidTwoAMCXFirst φ).1.numY,
            wY ⟨⟨vs.length + s, hs⟩, by
              rw [TwoAMCXFirstInstance.mem_yVars_iff]; dsimp only; omega⟩ = yTargetBit l i true s) ∧
          terms[i].eval σ = true := by
      intro wY
      set z := override (override (fun _ ↦ false) wX) wY
      have hconv : (BoolCircuitDAG.toAlgCircuit _ _ (dnfToValidTwoAMCXFirst φ).2.wf).evalRoot z =
          C0.eval C0.root (fun q ↦ z ⟨q.1, by rw [hnumX, hnumY]; exact q.2⟩) := by
        rw [← AlgCircuit.evalRoot_eq]
        exact toAlgCircuit_evalRoot_cast
          (show (dnfToValidTwoAMCXFirst φ).1.numX + (dnfToValidTwoAMCXFirst φ).1.numY =
            vs.length + (l + 1) by omega)
          (dnfToValidTwoAMCXFirst φ).1.gates (dnfToValidTwoAMCXFirst φ).2.wf hwf0 z
      rw [hconv, C0.eval_sum hku_root]
      have hlist_one : ∀ (ls : List BoolSemiring), ls.sum = 1 ↔ ∃ a ∈ ls, a = 1 := by
        intro ls
        induction ls with
        | nil => simp [BoolSemiring.one_ne_zero.symm]
        | cons a ls ih =>
          rw [List.sum_cons]
          cases a with
          | mk b =>
            cases b
            · simp only [show (⟨false⟩ : BoolSemiring) = 0 from rfl, zero_add, ih, List.mem_cons,
                exists_eq_or_imp, BoolSemiring.one_ne_zero.symm, false_or]
            · simp only [show (⟨true⟩ : BoolSemiring) = 1 from rfl, List.mem_cons,
                exists_eq_or_imp, true_or, iff_true]
              cases ls.sum with | mk b' => cases b' <;> rfl
      rw [hlist_one]
      have hzX : (List.ofFn fun j : Fin vs.length ↦
          z ⟨j.1, by rw [hnumX, hnumY]; omega⟩) = List.ofFn xVec := by
        apply List.ext_getElem (by simp [hnv])
        intro j hj1 hj2
        simp only [List.getElem_ofFn, z, xVec]
        have hj_lt : j < vs.length := by simpa using hj1
        have hx_mem : (⟨j, by rw [hnumX, hnumY]; omega⟩ :
            Fin ((dnfToValidTwoAMCXFirst φ).1.numX + (dnfToValidTwoAMCXFirst φ).1.numY)) ∈
            (dnfToValidTwoAMCXFirst φ).1.xVars := by
          rw [TwoAMCXFirstInstance.mem_xVars_iff]; dsimp only; omega
        have hny_not : (⟨j, by rw [hnumX, hnumY]; omega⟩ :
            Fin ((dnfToValidTwoAMCXFirst φ).1.numX + (dnfToValidTwoAMCXFirst φ).1.numY)) ∉
            (dnfToValidTwoAMCXFirst φ).1.yVars := by
          rw [TwoAMCXFirstInstance.mem_yVars_iff]; dsimp only; omega
        rw [override_not_mem _ _ hny_not, override_mem _ _ hx_mem]
      constructor
      · rintro ⟨_, hv, hv1⟩
        rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        obtain ⟨p, rfl⟩ := List.mem_iff_get.mp hu
        have hp_lt : p.1 < m := by omega
        have hp_eq : cs_root.get p = ⟨p.1 * stride + (stride - 1), by
            have := hbound_i p.1 hp_lt; omega⟩ := Fin.ext (by
          dsimp only; rw [hcs_root_get p]
          have : (p.1 + 1) * stride = p.1 * stride + stride := by ring
          omega)
        rw [hp_eq] at hv1
        have hse := termBlock_scope_and_eval vs l terms[p.1] p.1 true (p.1 * stride) hwf0
          (hbound_i p.1 hp_lt) (hgt0 p.1 hp_lt) (stride - 1) (by omega)
        rw [hse.2] at hv1
        have ht_cons : terms[p.1].consistent = true :=
          (List.mem_filter.mp (List.getElem_mem hp_lt)).2
        have ht_vars : ∀ lit ∈ terms[p.1], lit.1 ∈ vs := fun lit hlit ↦ by
          rw [CNF.mem_distinctVars]
          have hmem_phi : terms[p.1] ∈ φ := (List.mem_filter.mp (List.getElem_mem hp_lt)).1
          exact CNF.mem_vars.mpr ⟨terms[p.1], hmem_phi, lit.2, hlit⟩
        rw [termBlockEval_last_iff vs (CNF.nodup_distinctVars φ) l terms[p.1] ht_cons ht_vars p.1
          true] at hv1
        split_ifs at hv1 with hcond
        · refine ⟨p.1, hp_lt, ?_, ?_⟩
          · intro s hs hs'
            have h1 := hcond.1 s hs (by omega)
            have hym : (⟨vs.length + s, hs'⟩ :
                Fin ((dnfToValidTwoAMCXFirst φ).1.numX + (dnfToValidTwoAMCXFirst φ).1.numY)) ∈
                (dnfToValidTwoAMCXFirst φ).1.yVars := by
              rw [TwoAMCXFirstInstance.mem_yVars_iff]; dsimp only; omega
            dsimp only [z] at h1
            rw [override_mem _ _ hym] at h1
            exact h1
          · rw [hzX] at hcond; exact hcond.2
        · exact (BoolSemiring.one_ne_zero hv1.symm).elim
      · rintro ⟨i, hi, hy_cond, ht_cond⟩
        let p : Fin cs_root.length := ⟨i, by omega⟩
        refine ⟨C0.eval (cs_root.get p) (fun q ↦ z ⟨q.1, by rw [hnumX, hnumY]; exact q.2⟩),
          List.mem_map.mpr ⟨cs_root.get p, List.get_mem _ _, rfl⟩, ?_⟩
        have hp_eq : cs_root.get p = ⟨i * stride + (stride - 1), by
            have := hbound_i i hi; omega⟩ := Fin.ext (by
          dsimp only; rw [hcs_root_get p]; dsimp only [p]
          have : (i + 1) * stride = i * stride + stride := by ring
          omega)
        rw [hp_eq]
        have hse := termBlock_scope_and_eval vs l terms[i] i true (i * stride) hwf0
          (hbound_i i hi) (hgt0 i hi) (stride - 1) (by omega)
        rw [hse.2]
        have ht_cons : terms[i].consistent = true :=
          (List.mem_filter.mp (List.getElem_mem hi)).2
        have ht_vars : ∀ lit ∈ terms[i], lit.1 ∈ vs := fun lit hlit ↦ by
          rw [CNF.mem_distinctVars]
          have hmem_phi : terms[i] ∈ φ := (List.mem_filter.mp (List.getElem_mem hi)).1
          exact CNF.mem_vars.mpr ⟨terms[i], hmem_phi, lit.2, hlit⟩
        rw [termBlockEval_last_iff vs (CNF.nodup_distinctVars φ) l terms[i] ht_cons ht_vars i true]
        have hcond : (∀ s ≤ l, ∀ hs : vs.length + s < vs.length + (l + 1),
            z ⟨vs.length + s, by rw [hnumX, hnumY]; exact hs⟩ = yTargetBit l i true s) ∧
            terms[i].eval (wordAssignment vs (List.ofFn fun j : Fin vs.length ↦
              z ⟨j.1, by rw [hnumX, hnumY]; omega⟩)) = true := by
          refine ⟨fun s hs hs' ↦ ?_, by rw [hzX]; exact ht_cond⟩
          have hym : (⟨vs.length + s, by rw [hnumX, hnumY]; exact hs'⟩ :
              Fin ((dnfToValidTwoAMCXFirst φ).1.numX + (dnfToValidTwoAMCXFirst φ).1.numY)) ∈
              (dnfToValidTwoAMCXFirst φ).1.yVars := by
            rw [TwoAMCXFirstInstance.mem_yVars_iff]; dsimp only; omega
          simpa [z, override_mem _ _ hym] using hy_cond s hs (by rw [hnumX, hnumY]; exact hs')
        exact ite_eq_left hcond
    have hweight_one : ∀ wY : Assign (fun _ ↦ Bool) (dnfToValidTwoAMCXFirst φ).1.yVars,
        (BoolCircuitDAG.toAlgCircuit _ _ (dnfToValidTwoAMCXFirst φ).2.wf).evalRoot
          (override (override (fun _ ↦ false) wX) wY) = 1 →
        (∏ j ∈ (dnfToValidTwoAMCXFirst φ).1.yVars,
          (dnfToValidTwoAMCXFirst φ).1.omegaY j
            (override (override (fun _ ↦ false) wX) wY j)) = (1, 1) := by
      intro wY h1
      obtain ⟨i, hi, hy_cond, _⟩ := (hroot_eval_iff wY).mp h1
      refine Finset.prod_eq_one fun q hq ↦ ?_
      rw [override_mem _ _ hq]
      have hq_ge : vs.length ≤ q.1 := by
        rw [TwoAMCXFirstInstance.mem_yVars_iff] at hq; omega
      set s := q.1 - vs.length
      have hs_le : s ≤ l := by have := q.2; omega
      have hsub : q.1 - (dnfToValidTwoAMCXFirst φ).1.numX = s := by dsimp only [s]; omega
      rw [TwoAMCXFirstInstance.omegaY_of_lt _ (by rw [hsub, hwy_list]; simp; omega)]
      simp only [hsub, hwy_list]
      by_cases hsl : s < l
      · rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hsl),
          List.getElem_replicate]
        cases wY ⟨q, hq⟩ <;> rfl
      · have hsl_eq : s = l := by omega
        have hyl_true : wY ⟨q, hq⟩ = true := by
          have h1 := hy_cond l (le_refl l) (by rw [hnumX, hnumY]; omega)
          have hq_eq : (⟨q, hq⟩ : ↥(dnfToValidTwoAMCXFirst φ).1.yVars) =
              ⟨⟨vs.length + l, by rw [hnumX, hnumY]; omega⟩, by
                rw [TwoAMCXFirstInstance.mem_yVars_iff]; dsimp only; omega⟩ :=
            Subtype.ext (Fin.ext (by dsimp only; omega))
          rw [hq_eq, h1, yTargetBit_of_le (le_refl l)]
        simp only [hsl_eq, hyl_true, ↓reduceIte]
        rw [List.getElem_append_right (by simp)]
        simp
    have hinner_eq :
        (∑ wY : Assign (fun _ ↦ Bool) (dnfToValidTwoAMCXFirst φ).1.yVars,
          supportMap (S := BoolSemiring) (S' := ℕ × ℕ)
            ((BoolCircuitDAG.toAlgCircuit _ _ (dnfToValidTwoAMCXFirst φ).2.wf).evalRoot
              (override (override (fun _ ↦ false) wX) wY)) *
            ∏ j ∈ (dnfToValidTwoAMCXFirst φ).1.yVars,
              (dnfToValidTwoAMCXFirst φ).1.omegaY j
                (override (override (fun _ ↦ false) wX) wY j)) =
        ((Finset.univ.filter fun wY : Assign (fun _ ↦ Bool) (dnfToValidTwoAMCXFirst φ).1.yVars ↦
            (BoolCircuitDAG.toAlgCircuit _ _ (dnfToValidTwoAMCXFirst φ).2.wf).evalRoot
              (override (override (fun _ ↦ false) wX) wY) = 1).card,
         (Finset.univ.filter fun wY : Assign (fun _ ↦ Bool) (dnfToValidTwoAMCXFirst φ).1.yVars ↦
            (BoolCircuitDAG.toAlgCircuit _ _ (dnfToValidTwoAMCXFirst φ).2.wf).evalRoot
              (override (override (fun _ ↦ false) wX) wY) = 1).card) := by
      have hterm : ∀ wY : Assign (fun _ ↦ Bool) (dnfToValidTwoAMCXFirst φ).1.yVars,
          supportMap (S := BoolSemiring) (S' := ℕ × ℕ)
            ((BoolCircuitDAG.toAlgCircuit _ _ (dnfToValidTwoAMCXFirst φ).2.wf).evalRoot
              (override (override (fun _ ↦ false) wX) wY)) *
            (∏ j ∈ (dnfToValidTwoAMCXFirst φ).1.yVars,
              (dnfToValidTwoAMCXFirst φ).1.omegaY j
                (override (override (fun _ ↦ false) wX) wY j)) =
          if (BoolCircuitDAG.toAlgCircuit _ _ (dnfToValidTwoAMCXFirst φ).2.wf).evalRoot
              (override (override (fun _ ↦ false) wX) wY) = 1 then (1, 1) else 0 := by
        intro wY
        cases hcv : (BoolCircuitDAG.toAlgCircuit _ _ (dnfToValidTwoAMCXFirst φ).2.wf).evalRoot
            (override (override (fun _ ↦ false) wX) wY) with
        | mk b =>
          cases b
          · change supportMap (S := BoolSemiring) (S' := ℕ × ℕ) (0 : BoolSemiring) * _ =
              if (0 : BoolSemiring) = 1 then (1, 1) else 0
            rw [supportMap_zero, zero_mul, ite_eq_right BoolSemiring.one_ne_zero.symm]
          · have h1 : (BoolCircuitDAG.toAlgCircuit _ _ (dnfToValidTwoAMCXFirst φ).2.wf).evalRoot
                (override (override (fun _ ↦ false) wX) wY) = 1 := hcv
            change supportMap (S := BoolSemiring) (S' := ℕ × ℕ) (1 : BoolSemiring) * _ =
              if (1 : BoolSemiring) = 1 then (1, 1) else 0
            rw [supportMap_of_ne_zero BoolSemiring.one_ne_zero, one_mul, hweight_one wY h1,
              ite_eq_left rfl]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Prod.smul_mk,
        smul_eq_mul, mul_one]
    rw [hinner_eq]
    constructor
    · intro htrue
      rw [← dnf_eval_filter_consistent, DNF.eval_eq_true_iff] at htrue
      rcases htrue with ⟨t, ht_mem, ht_ev⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht_mem
      refine ⟨_, Finset.card_pos.mpr ⟨fun q ↦ yTargetBit l i true (q.1.1 - vs.length), ?_⟩, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hroot_eval_iff]
      refine ⟨i, hi, fun s hs hs' ↦ by simp [show vs.length + s - vs.length = s by omega], ht_ev⟩
    · intro hfalse
      dsimp only
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro wY _ h1
      obtain ⟨i, hi, _, ht_ev⟩ := (hroot_eval_iff wY).mp h1
      have htrue : DNF.eval σ φ = true := by
        rw [← dnf_eval_filter_consistent, DNF.eval_eq_true_iff]
        exact ⟨terms[i], List.getElem_mem hi, ht_ev⟩
      rw [hfalse] at htrue; cases htrue

/-- **Parsimonious correctness of the `#DNF` reduction**: `eval (dnfToValidTwoAMCXFirst φ)` equals
`SharpDNF φ` for every DNF formula `φ`. -/
theorem dnfToValidTwoAMCXFirst_eval (φ : DNF ℕ) :
    (dnfToValidTwoAMCXFirst φ).eval = SharpDNF φ := by
  classical
  unfold SharpDNF
  rw [ValidTwoAMCXFirstInstance.eval_eq_sum, DNF.modelCount_eq_card_filter]
  set inst := dnfToValidTwoAMCXFirst φ
  set vs := CNF.distinctVars φ
  have hnv : vs.length = CNF.numVars φ := CNF.length_distinctVars φ
  have hnumX : inst.1.numX = CNF.numVars φ := by
    unfold inst dnfToValidTwoAMCXFirst dnfToTwoAMCXFirst; dsimp only
    split_ifs <;> exact hnv
  have hwx_one : ∀ wX : Assign (fun _ ↦ Bool) inst.1.xVars,
      (∏ i ∈ inst.1.xVars, inst.1.omegaX i (override (fun _ ↦ false) wX i)) = 1 := fun wX ↦ by
    refine Finset.prod_eq_one fun q hq ↦ ?_
    have hq_lt : q.1 < inst.1.numX := (inst.1.mem_xVars_iff q).mp hq
    have hwx_list : inst.1.weightsX = List.replicate inst.1.numX (1, 1) := by
      unfold inst dnfToValidTwoAMCXFirst dnfToTwoAMCXFirst; dsimp only; split_ifs <;> rfl
    rw [inst.1.omegaX_of_lt (by rw [hwx_list, List.length_replicate]; exact hq_lt)]
    simp only [hwx_list, List.getElem_replicate]
    cases override (fun _ ↦ false) wX q <;> rfl
  let e : (Assign (fun _ : Fin (inst.1.numX + inst.1.numY) ↦ Bool) inst.1.xVars) ≃
      (Fin (CNF.numVars φ) → Bool) :=
    { toFun := fun wX j ↦ wX ⟨⟨j.1, by omega⟩, (inst.1.mem_xVars_iff _).mpr (by dsimp only; omega)⟩
      invFun := fun xVec q ↦ xVec ⟨q.1.1, by have h := (inst.1.mem_xVars_iff q.1).mp q.2; omega⟩
      left_inv := fun wX ↦ by funext q; rfl
      right_inv := fun xVec ↦ by funext j; rfl }
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Fintype.sum_equiv e _ _ fun wX ↦ ?_
  rw [hwx_one wX, mul_one]
  have hinner := dnfToTwoAMCXFirst_inner_sum φ wX
  cases hev : DNF.eval (wordAssignment vs (List.ofFn (e wX))) φ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact xFirstDivMap_of_fst_eq_zero (hinner.2 hev)
  · simp only [↓reduceIte]
    obtain ⟨k, hk_pos, hk_eq⟩ := hinner.1 hev
    rw [hk_eq, xFirstDivMap_self hk_pos]

/-- **Bridge to the `ℝ≥0` probability-semiring formulation (`main.tex:1218-1224`)**: on every
instance constructed by `dnfToTwoAMCXFirst`, the `ℕ`-valued 2AMC value cast to `ℝ≥0` equals the
exact `ℝ≥0` 2AMC value with `ωX ≡ 1`, `S_Y = ℕ × ℕ`, and `τ((a, b)) = (a : ℝ≥0) / (b : ℝ≥0)`
(`0 / 0 = 0`). -/
theorem dnfToTwoAMCXFirst_eval_eq_nnreal (φ : DNF ℕ) :
    let inst := dnfToValidTwoAMCXFirst φ
    let C := BoolCircuitDAG.toAlgCircuit (inst.1.numX + inst.1.numY) inst.1.gates inst.2.wf
    ((inst.eval : ℕ) : ℝ≥0) =
      twoAMCValue inst.1.xVars inst.1.yVars C.evalRoot inst.1.omegaY (fun _ _ ↦ (1 : ℝ≥0))
        (fun p : ℕ × ℕ ↦ (p.1 : ℝ≥0) / (p.2 : ℝ≥0)) (fun _ ↦ false) := by
  classical
  set inst := dnfToValidTwoAMCXFirst φ
  set C := BoolCircuitDAG.toAlgCircuit (inst.1.numX + inst.1.numY) inst.1.gates inst.2.wf
  dsimp only
  rw [ValidTwoAMCXFirstInstance.eval_eq_sum, twoAMCValue_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun wX _ ↦ ?_
  have hwx_one : (∏ i ∈ inst.1.xVars, inst.1.omegaX i (override (fun _ ↦ false) wX i)) = 1 := by
    refine Finset.prod_eq_one fun q hq ↦ ?_
    have hq_lt : q.1 < inst.1.numX := (inst.1.mem_xVars_iff q).mp hq
    have hwx_list : inst.1.weightsX = List.replicate inst.1.numX (1, 1) := by
      unfold inst dnfToValidTwoAMCXFirst dnfToTwoAMCXFirst; dsimp only; split_ifs <;> rfl
    rw [inst.1.omegaX_of_lt (by rw [hwx_list, List.length_replicate]; exact hq_lt)]
    simp only [hwx_list, List.getElem_replicate]
    cases override (fun _ ↦ false) wX q <;> rfl
  rw [hwx_one, mul_one, Finset.prod_const_one, mul_one]
  have hinner := dnfToTwoAMCXFirst_inner_sum φ wX
  cases hev : DNF.eval (wordAssignment (CNF.distinctVars φ) (List.ofFn fun j : Fin (CNF.numVars φ) ↦
      wX ⟨⟨j.1, by
        unfold inst dnfToValidTwoAMCXFirst dnfToTwoAMCXFirst; dsimp only
        have hnv := CNF.length_distinctVars φ; split_ifs <;> dsimp only <;> omega⟩, by
        rw [TwoAMCXFirstInstance.mem_xVars_iff]
        unfold inst dnfToValidTwoAMCXFirst dnfToTwoAMCXFirst; dsimp only
        have hnv := CNF.length_distinctVars φ; split_ifs <;> dsimp only <;> omega⟩)) φ
  · have h0 := hinner.2 hev
    rw [xFirstDivMap_of_fst_eq_zero h0, h0, Nat.cast_zero, zero_div]
  · obtain ⟨k, hk_pos, hk_eq⟩ := hinner.1 hev
    rw [hk_eq, xFirstDivMap_self hk_pos, Nat.cast_one]
    exact (div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk_pos))).symm

/-! ### 4. Polynomial-Time Computability of `dnfToValidTwoAMCXFirst` -/

private theorem computableInPolyTime_yTargetBit :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × Bool) × ℕ ↦ yTargetBit p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encBool) encUnary) encBool := by
  have hlt : ComputableInPolyTime (fun p : ((ℕ × ℕ) × Bool) × ℕ ↦ decide (p.2 < p.1.1.1))
      (encPair (encPair (encPair encUnary encUnary) encBool) encUnary) encBool := by fun_prop
  have htb : ComputableInPolyTime (fun p : ((ℕ × ℕ) × Bool) × ℕ ↦ p.1.1.2.testBit p.2)
      (encPair (encPair (encPair encUnary encUnary) encBool) encUnary) encBool := by fun_prop
  have hlast : ComputableInPolyTime (fun p : ((ℕ × ℕ) × Bool) × ℕ ↦ p.1.2)
      (encPair (encPair (encPair encUnary encUnary) encBool) encUnary) encBool := by fun_prop
  refine (hlt.ite' htb hlast).of_enc_eq fun p ↦ congrArg encBool ?_
  by_cases h : p.2 < p.1.1.1
  · simp only [h, decide_true, ↓reduceIte, yTargetBit_of_lt]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, yTargetBit_of_le (Nat.not_lt.mp h)]

attribute [local fun_prop] computableInPolyTime_yTargetBit

private abbrev TermBlockArg := (((List ℕ × ℕ) × Term ℕ) × ((ℕ × Bool) × ℕ))

private def encTermBlockArg : TermBlockArg ↪ List Bool :=
  encPair (encPair (encPair (encList encNat) encUnary) encTerm)
    (encPair (encPair encUnary encBool) encUnary)

private theorem computableInPolyTime_tba_proj :
    ComputableInPolyTime (fun a : TermBlockArg ↦ a.1.1.1) encTermBlockArg (encList encNat) ∧
    ComputableInPolyTime (fun a : TermBlockArg ↦ a.1.1.2) encTermBlockArg encUnary ∧
    ComputableInPolyTime (fun a : TermBlockArg ↦ a.1.2) encTermBlockArg encTerm ∧
    ComputableInPolyTime (fun a : TermBlockArg ↦ a.2.1.1) encTermBlockArg encUnary ∧
    ComputableInPolyTime (fun a : TermBlockArg ↦ a.2.1.2) encTermBlockArg encBool ∧
    ComputableInPolyTime (fun a : TermBlockArg ↦ a.2.2) encTermBlockArg encUnary :=
  ⟨((ComputableInPolyTime.fst _ _).fst'.fst').of_enc_eq fun _ ↦ rfl,
   ((ComputableInPolyTime.fst _ _).fst'.snd').of_enc_eq fun _ ↦ rfl,
   ((ComputableInPolyTime.fst _ _).snd').of_enc_eq fun _ ↦ rfl,
   ((ComputableInPolyTime.snd _ _).fst'.fst').of_enc_eq fun _ ↦ rfl,
   ((ComputableInPolyTime.snd _ _).fst'.snd').of_enc_eq fun _ ↦ rfl,
   ((ComputableInPolyTime.snd _ _).snd').of_enc_eq fun _ ↦ rfl⟩

private theorem computableInPolyTime_termBlock_yHead :
    ComputableInPolyTime (fun a : TermBlockArg ↦
        [BoolGate.lit a.1.1.1.length (yTargetBit a.1.1.2 a.2.1.1 a.2.1.2 0)])
      encTermBlockArg (encList encBoolGate) := by
  obtain ⟨hvs, hl, _, hi, hlb, _⟩ := computableInPolyTime_tba_proj
  have h_n := (ComputableInPolyTime.length_list encNat).comp hvs
  have harg := ((hl.prod hi).prod hlb).prod (ComputableInPolyTime.const (encOut := encUnary) 0)
  have hgate : ComputableInPolyTime (fun a : TermBlockArg ↦
      BoolGate.lit a.1.1.1.length (yTargetBit a.1.1.2 a.2.1.1 a.2.1.2 0))
      encTermBlockArg encBoolGate :=
    computableInPolyTime_boolGate_lit.comp
      ((ComputableInPolyTime.unary_to_binary.comp h_n).prod
        (computableInPolyTime_yTargetBit.comp harg))
  exact (ComputableInPolyTime.cons encBoolGate).comp
    (hgate.prod (ComputableInPolyTime.const (encOut := encList encBoolGate) []))

private theorem computableInPolyTime_termBlock_yTail :
    ComputableInPolyTime (fun a : TermBlockArg ↦
        (List.range a.1.1.2).flatMap fun r ↦
          [BoolGate.lit (a.1.1.1.length + r + 1) (yTargetBit a.1.1.2 a.2.1.1 a.2.1.2 (r + 1)),
           BoolGate.prod (a.2.2 + 2 * r) (a.2.2 + 2 * r + 1)])
      encTermBlockArg (encList encBoolGate) := by
  obtain ⟨hvs, hl, _, hi, hlb, hbase⟩ := computableInPolyTime_tba_proj
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hl) ?_
  have hp1 := ComputableInPolyTime.fst encTermBlockArg encUnary
  have hp2 := ComputableInPolyTime.snd encTermBlockArg encUnary
  have h_n := (ComputableInPolyTime.length_list encNat).comp hvs
  have hvar := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (h_n.comp hp1) hp2)
    (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hr1 := ComputableInPolyTime.unary_add' hp2
    (ComputableInPolyTime.const (encOut := encUnary) 1)
  have hyarg := (((hl.comp hp1).prod (hi.comp hp1)).prod (hlb.comp hp1)).prod hr1
  have h1 : ComputableInPolyTime (fun p : TermBlockArg × ℕ ↦
      BoolGate.lit (p.1.1.1.1.length + p.2 + 1)
        (yTargetBit p.1.1.1.2 p.1.2.1.1 p.1.2.1.2 (p.2 + 1)))
      (encPair encTermBlockArg encUnary) encBoolGate :=
    computableInPolyTime_boolGate_lit.comp
      ((ComputableInPolyTime.unary_to_binary.comp hvar).prod
        (computableInPolyTime_yTargetBit.comp hyarg))
  have h2l := ComputableInPolyTime.unary_add' (hbase.comp hp1)
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 2) hp2)
  have h2r := ComputableInPolyTime.unary_add' h2l
    (ComputableInPolyTime.const (encOut := encUnary) 1)
  have h2 : ComputableInPolyTime (fun p : TermBlockArg × ℕ ↦
      BoolGate.prod (p.1.2.2 + 2 * p.2) (p.1.2.2 + 2 * p.2 + 1))
      (encPair encTermBlockArg encUnary) encBoolGate :=
    computableInPolyTime_boolGate_prod.comp
      ((ComputableInPolyTime.unary_to_binary.comp h2l).prod
        (ComputableInPolyTime.unary_to_binary.comp h2r))
  exact (ComputableInPolyTime.cons encBoolGate).comp
    (h1.prod ((ComputableInPolyTime.cons encBoolGate).comp
      (h2.prod (ComputableInPolyTime.const (encOut := encList encBoolGate) []))))

private theorem computableInPolyTime_termBlock_xStep :
    ComputableInPolyTime (fun p : TermBlockArg × ℕ ↦
        xFactorBlock p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.2 p.2)
      (encPair encTermBlockArg encUnary) (encList encBoolGate) := by
  obtain ⟨hvs, hl, ht, _, _, hbase⟩ := computableInPolyTime_tba_proj
  have hp1 := ComputableInPolyTime.fst encTermBlockArg encUnary
  have hp2 := ComputableInPolyTime.snd encTermBlockArg encUnary
  have hp_vs : ComputableInPolyTime (fun p : TermBlockArg × ℕ ↦ p.1.1.1.1)
      (encPair encTermBlockArg encUnary) (encList encNat) := hvs.comp hp1
  have hp_l : ComputableInPolyTime (fun p : TermBlockArg × ℕ ↦ p.1.1.1.2)
      (encPair encTermBlockArg encUnary) encUnary := hl.comp hp1
  have hp_t : ComputableInPolyTime (fun p : TermBlockArg × ℕ ↦ p.1.1.2)
      (encPair encTermBlockArg encUnary) encTerm := ht.comp hp1
  have hp_base : ComputableInPolyTime (fun p : TermBlockArg × ℕ ↦ p.1.2.2)
      (encPair encTermBlockArg encUnary) encUnary := hbase.comp hp1
  have hv : ComputableInPolyTime (fun p : TermBlockArg × ℕ ↦ p.1.1.1.1.getD p.2 0)
      (encPair encTermBlockArg encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput hp_vs hp2 0
  have hb2l : ComputableInPolyTime (fun p : TermBlockArg × ℕ ↦ p.1.2.2 + 2 * p.1.1.1.2)
      (encPair encTermBlockArg encUnary) encUnary :=
    ComputableInPolyTime.unary_add' hp_base
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 2) hp_l)
  have hgb : ComputableInPolyTime (fun p : TermBlockArg × ℕ ↦
      p.1.2.2 + 2 * p.1.1.1.2 + 1 + 4 * p.2)
      (encPair encTermBlockArg encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hb2l (ComputableInPolyTime.const (encOut := encUnary) 1))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 4) hp2)
  have hprev : ComputableInPolyTime (fun p : TermBlockArg × ℕ ↦
      if p.2 = 0 then p.1.2.2 + 2 * p.1.1.1.2 else (p.1.2.2 + 2 * p.1.1.1.2 + 1 + 4 * p.2) - 1)
      (encPair encTermBlockArg encUnary) encUnary := by
    have h0 : ComputableInPolyTime (fun p : TermBlockArg × ℕ ↦ decide (p.2 = 0))
        (encPair encTermBlockArg encUnary) encBool :=
      ComputableInPolyTime.decide_eq' hp2 (ComputableInPolyTime.const (encOut := encUnary) 0)
    have hgb_m1 := ComputableInPolyTime.unary_sub' hgb
      (ComputableInPolyTime.const (encOut := encUnary) 1)
    simpa only [decide_eq_true_eq] using h0.ite' hb2l hgb_m1
  have hPos : ComputableInPolyTime (fun p : TermBlockArg × ℕ ↦
      p.1.1.2.any fun lit ↦ lit.1 == p.1.1.1.1.getD p.2 0 && lit.2)
      (encPair encTermBlockArg encUnary) encBool := by
    refine ComputableInPolyTime.anyWithInput (list := fun p : TermBlockArg × ℕ ↦ p.1.1.2) hp_t ?_
    have hq1 := ComputableInPolyTime.fst (encPair encTermBlockArg encUnary) (encPair encNat encBool)
    have hq2 := ComputableInPolyTime.snd (encPair encTermBlockArg encUnary) (encPair encNat encBool)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.beq hq2.fst' (hv.comp hq1)) hq2.snd'
  have hNeg : ComputableInPolyTime (fun p : TermBlockArg × ℕ ↦
      p.1.1.2.any fun lit ↦ lit.1 == p.1.1.1.1.getD p.2 0 && !lit.2)
      (encPair encTermBlockArg encUnary) encBool := by
    refine ComputableInPolyTime.anyWithInput (list := fun p : TermBlockArg × ℕ ↦ p.1.1.2) hp_t ?_
    have hq1 := ComputableInPolyTime.fst (encPair encTermBlockArg encUnary) (encPair encNat encBool)
    have hq2 := ComputableInPolyTime.snd (encPair encTermBlockArg encUnary) (encPair encNat encBool)
    have hnot : ComputableInPolyTime (fun b : Bool ↦ !b) encBool encBool :=
      ((ComputableInPolyTime.id' (encIn := encBool)).ite'
        (ComputableInPolyTime.const (encOut := encBool) false)
        (ComputableInPolyTime.const (encOut := encBool) true)).of_enc_eq fun b ↦
        congrArg encBool (by cases b <;> rfl)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.beq hq2.fst' (hv.comp hq1)) (hnot.comp hq2.snd')
  have hjBin := ComputableInPolyTime.unary_to_binary.comp hp2
  have hgbBin := ComputableInPolyTime.unary_to_binary.comp hgb
  have hgb1Bin := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add' hgb (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hgb2Bin := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add' hgb (ComputableInPolyTime.const (encOut := encUnary) 2))
  have hprevBin := ComputableInPolyTime.unary_to_binary.comp hprev
  have hlitT := computableInPolyTime_boolGate_lit.comp
    (hjBin.prod (ComputableInPolyTime.const (encOut := encBool) true))
  have hlitF := computableInPolyTime_boolGate_lit.comp
    (hjBin.prod (ComputableInPolyTime.const (encOut := encBool) false))
  have hnilN := ComputableInPolyTime.const (encIn := encPair encTermBlockArg encUnary)
    (encOut := encList encNat) []
  have hnilG := ComputableInPolyTime.const (encIn := encPair encTermBlockArg encUnary)
    (encOut := encList encBoolGate) []
  have hsum0 := computableInPolyTime_boolGate_sum.comp
    ((ComputableInPolyTime.cons encNat).comp (hgbBin.prod hnilN))
  have hsum1 := computableInPolyTime_boolGate_sum.comp
    ((ComputableInPolyTime.cons encNat).comp (hgb1Bin.prod hnilN))
  have hsum01 := computableInPolyTime_boolGate_sum.comp
    ((ComputableInPolyTime.cons encNat).comp
      (hgbBin.prod ((ComputableInPolyTime.cons encNat).comp (hgb1Bin.prod hnilN))))
  have hprod := (ComputableInPolyTime.cons encBoolGate).comp
    ((computableInPolyTime_boolGate_prod.comp (hprevBin.prod hgb2Bin)).prod hnilG)
  have hmk3 (a b c : TermBlockArg × ℕ → BoolGate)
      (ha : ComputableInPolyTime a (encPair encTermBlockArg encUnary) encBoolGate)
      (hb : ComputableInPolyTime b (encPair encTermBlockArg encUnary) encBoolGate)
      (hc : ComputableInPolyTime c (encPair encTermBlockArg encUnary) encBoolGate) :
      ComputableInPolyTime (fun p ↦ [a p, b p, c p])
        (encPair encTermBlockArg encUnary) (encList encBoolGate) :=
    (ComputableInPolyTime.cons encBoolGate).comp
      (ha.prod ((ComputableInPolyTime.cons encBoolGate).comp
        (hb.prod ((ComputableInPolyTime.cons encBoolGate).comp (hc.prod hnilG)))))
  have hfactor := hPos.ite' (hmk3 _ _ _ hlitT hsum0 hsum1)
    (hNeg.ite' (hmk3 _ _ _ hlitF hsum0 hsum1) (hmk3 _ _ _ hlitF hlitT hsum01))
  exact ((ComputableInPolyTime.listAppend encBoolGate).comp (hfactor.prod hprod)).of_enc_eq fun p ↦
    congrArg (encList encBoolGate) (xFactorBlock_eq_append ..).symm

private theorem computableInPolyTime_termBlock :
    ComputableInPolyTime
      (fun a : TermBlockArg ↦ termBlock a.1.1.1 a.1.1.2 a.1.2 a.2.1.1 a.2.1.2 a.2.2)
      encTermBlockArg (encList encBoolGate) := by
  have h_n := (ComputableInPolyTime.length_list encNat).comp computableInPolyTime_tba_proj.1
  have h_xGates : ComputableInPolyTime (fun a : TermBlockArg ↦
      (List.range a.1.1.1.length).flatMap (xFactorBlock a.1.1.1 a.1.1.2 a.1.2 a.2.2))
      encTermBlockArg (encList encBoolGate) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' h_n)
      computableInPolyTime_termBlock_xStep
  refine ((ComputableInPolyTime.listAppend encBoolGate).comp
    (((ComputableInPolyTime.listAppend encBoolGate).comp
      (computableInPolyTime_termBlock_yHead.prod computableInPolyTime_termBlock_yTail)).prod
      h_xGates)).of_enc_eq fun a ↦ congrArg (encList encBoolGate) (termBlock_eq_append ..).symm

private def encTwoAMCXFirstTuple :
    ((ℕ × ℕ) × (List BoolGate × (List (ℕ × ℕ) × List ((ℕ × ℕ) × (ℕ × ℕ))))) ↪ List Bool :=
  encPair (encPair encNat encNat)
    (encPair (encList encBoolGate)
      (encPair (encList (encPair encNat encNat))
        (encList (encPair (encPair encNat encNat) (encPair encNat encNat)))))

private def dnfPosGates (φ : DNF ℕ) : List BoolGate :=
  let vs := CNF.distinctVars φ
  let terms := φ.filter Term.consistent
  let l := terms.length.size
  let stride := termBlockStride vs.length l
  (terms.zipIdx.flatMap fun ti ↦ termBlock vs l ti.1 ti.2 true (ti.2 * stride)) ++
    [.sum ((List.range terms.length).map fun i ↦ (i + 1) * stride - 1)]

private theorem computableInPolyTime_dnfGates_pos :
    ComputableInPolyTime dnfPosGates encDNF (encList encBoolGate) := by
  unfold dnfPosGates
  have hvs : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encDNF (encList encNat) :=
    (CNF.computableInPolyTime_distinctVars encNat).of_enc_eq fun _ ↦ rfl
  have hn := (ComputableInPolyTime.length_list encNat).comp hvs
  have hterms : ComputableInPolyTime (fun φ : DNF ℕ ↦ φ.filter Term.consistent) encDNF encDNF :=
    (ComputableInPolyTime.filter KarpLubyMadras.computableInPolyTime_consistent).of_enc_eq
      fun _ ↦ rfl
  have hm := (ComputableInPolyTime.length_list encTerm).comp hterms
  have hl := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hm)
  have hstride : ComputableInPolyTime
      (fun φ : DNF ℕ ↦ termBlockStride (CNF.distinctVars φ).length
        (φ.filter Term.consistent).length.size)
      encDNF encUnary :=
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 2) hl)
        (ComputableInPolyTime.const (encOut := encUnary) 1))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (encOut := encUnary) 4) hn)
    ).of_enc_eq fun _ ↦ congrArg encUnary (termBlockStride_eq ..).symm
  have htermGates : ComputableInPolyTime (fun φ : DNF ℕ ↦
      (φ.filter Term.consistent).zipIdx.flatMap fun ti ↦
        termBlock (CNF.distinctVars φ) (φ.filter Term.consistent).length.size ti.1 ti.2 true
          (ti.2 * termBlockStride (CNF.distinctVars φ).length
            (φ.filter Term.consistent).length.size))
      encDNF (encList encBoolGate) := by
    refine ComputableInPolyTime.flatMapWithInput
      ((ComputableInPolyTime.zipIdx encTerm).comp hterms) ?_
    have h1 := ComputableInPolyTime.fst encDNF (encPair encTerm encUnary)
    have h2 := ComputableInPolyTime.snd encDNF (encPair encTerm encUnary)
    have hbase := ComputableInPolyTime.unary_mul' h2.snd' (hstride.comp h1)
    have harg : ComputableInPolyTime (fun p : DNF ℕ × (Term ℕ × ℕ) ↦
        (((CNF.distinctVars p.1, (p.1.filter Term.consistent).length.size), p.2.1),
          ((p.2.2, true),
            p.2.2 * termBlockStride (CNF.distinctVars p.1).length
              (p.1.filter Term.consistent).length.size)))
        (encPair encDNF (encPair encTerm encUnary)) encTermBlockArg :=
      (((((hvs.comp h1).prod (hl.comp h1)).prod h2.fst').prod
        ((h2.snd'.prod (ComputableInPolyTime.const (encOut := encBool) true)).prod
          hbase))).of_enc_eq fun _ ↦ rfl
    exact computableInPolyTime_termBlock.comp harg
  have hrootCh : ComputableInPolyTime (fun φ : DNF ℕ ↦
      (List.range (φ.filter Term.consistent).length).map fun i ↦
        (i + 1) * termBlockStride (CNF.distinctVars φ).length
          (φ.filter Term.consistent).length.size - 1)
      encDNF (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hm) ?_
    have h1 := ComputableInPolyTime.fst encDNF encUnary
    have h2 := ComputableInPolyTime.snd encDNF encUnary
    exact ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_add' h2 (ComputableInPolyTime.const (encOut := encUnary) 1))
        (hstride.comp h1))
      (ComputableInPolyTime.const (encOut := encUnary) 1))
  exact (ComputableInPolyTime.listAppend encBoolGate).comp
    (htermGates.prod ((ComputableInPolyTime.cons encBoolGate).comp
      ((computableInPolyTime_boolGate_sum.comp hrootCh).prod
        (ComputableInPolyTime.const (encOut := encList encBoolGate) []))))

/-- The `#DNF → 2AMC` reduction `dnfToValidTwoAMCXFirst` runs in polynomial time. -/
theorem computableInPolyTime_dnfToValidTwoAMCXFirst :
    ComputableInPolyTime dnfToValidTwoAMCXFirst encDNF encValidTwoAMCXFirstInstance := by
  have hvs : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encDNF (encList encNat) :=
    (CNF.computableInPolyTime_distinctVars encNat).of_enc_eq fun _ ↦ rfl
  have hn := (ComputableInPolyTime.length_list encNat).comp hvs
  have hterms : ComputableInPolyTime (fun φ : DNF ℕ ↦ φ.filter Term.consistent) encDNF encDNF :=
    (ComputableInPolyTime.filter KarpLubyMadras.computableInPolyTime_consistent).of_enc_eq
      fun _ ↦ rfl
  have hm := (ComputableInPolyTime.length_list encTerm).comp hterms
  have hl := ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.unary_to_binary.comp hm)
  have hm0 : ComputableInPolyTime
      (fun φ : DNF ℕ ↦ decide ((φ.filter Term.consistent).length = 0)) encDNF encBool :=
    ComputableInPolyTime.decide_eq' hm (ComputableInPolyTime.const (encOut := encUnary) 0)
  have hwx := ComputableInPolyTime.replicate hn
    (ComputableInPolyTime.const (encOut := encPair encNat encNat) (1, 1))
  have hg0 : ComputableInPolyTime
      (fun φ : DNF ℕ ↦ termBlock (CNF.distinctVars φ) 0 [] 0 false 0)
      encDNF (encList encBoolGate) := by
    have harg : ComputableInPolyTime (fun φ : DNF ℕ ↦
        (((CNF.distinctVars φ, 0), []), ((0, false), 0))) encDNF encTermBlockArg :=
      (((hvs.prod (ComputableInPolyTime.const (encOut := encUnary) 0)).prod
        (ComputableInPolyTime.const (encOut := encTerm) [])).prod
        (((ComputableInPolyTime.const (encOut := encUnary) 0).prod
          (ComputableInPolyTime.const (encOut := encBool) false)).prod
          (ComputableInPolyTime.const (encOut := encUnary) 0))).of_enc_eq fun _ ↦ rfl
    exact computableInPolyTime_termBlock.comp harg
  let encWY := encPair (encPair encNat encNat) (encPair encNat encNat)
  have hwy1 := (ComputableInPolyTime.listAppend encWY).comp
    ((ComputableInPolyTime.replicate hl (ComputableInPolyTime.const (encOut := encWY)
      ((1, 1), (1, 1)))).prod
      (ComputableInPolyTime.const (encOut := encList encWY) [((0, 1), (1, 1))]))
  have hnumXBin := ComputableInPolyTime.unary_to_binary.comp hn
  have hnumY1Bin := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add' hl (ComputableInPolyTime.const (encOut := encUnary) 1))
  have hbranch0 : ComputableInPolyTime (fun φ : DNF ℕ ↦
      (((CNF.distinctVars φ).length, 1),
        (termBlock (CNF.distinctVars φ) 0 [] 0 false 0,
          (List.replicate (CNF.distinctVars φ).length (1, 1), [((0, 1), (1, 1))]))))
      encDNF encTwoAMCXFirstTuple :=
    ((hnumXBin.prod (ComputableInPolyTime.const (encOut := encNat) 1)).prod
      (hg0.prod (hwx.prod (ComputableInPolyTime.const (encOut := encList encWY)
        [((0, 1), (1, 1))])))).of_enc_eq fun _ ↦ rfl
  have hbranch1 : ComputableInPolyTime (fun φ : DNF ℕ ↦
      (((CNF.distinctVars φ).length, (φ.filter Term.consistent).length.size + 1),
        (dnfPosGates φ, (List.replicate (CNF.distinctVars φ).length (1, 1),
          List.replicate (φ.filter Term.consistent).length.size ((1, 1), (1, 1)) ++
            [((0, 1), (1, 1))]))))
      encDNF encTwoAMCXFirstTuple :=
    ((hnumXBin.prod hnumY1Bin).prod
      (computableInPolyTime_dnfGates_pos.prod (hwx.prod hwy1))).of_enc_eq fun _ ↦ rfl
  refine (hm0.ite' hbranch0 hbranch1).of_enc_eq fun φ ↦ ?_
  rw [show encValidTwoAMCXFirstInstance (dnfToValidTwoAMCXFirst φ) =
      encTwoAMCXFirstTuple (dnfToTwoAMCXFirst φ).toTuple from rfl]
  congr 1
  unfold dnfToTwoAMCXFirst dnfPosGates
  dsimp only
  by_cases h0 : (φ.filter Term.consistent).length = 0
  · simp only [h0, decide_true, ↓reduceIte, TwoAMCXFirstInstance.toTuple_mk]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, TwoAMCXFirstInstance.toTuple_mk]

/-! ### 5. Theorem 6 (`thm:2amc-hard-xfirst`) & Non-Vacuity Witness -/

/-- **Theorem 6 (`thm:2amc-hard-xfirst`, `main.tex:689-691, 1209-1226`) — `#P`-Hardness of 2AMC
with `X`-Firstness**:
Computing the exact 2AMC value is `#P`-hard (under polynomial-time metric reductions,
`Cslib.Complexity.SharpPMetricHard`), even when restricted to univariate Boolean circuits that are
reachable, smooth, decomposable, deterministic, node-deterministic, and `X`-first, paired with the
fixed constant-time elementwise mapping `xFirstDivMap ((a, b) ↦ a / b)` (`0 / 0 = 0`). -/
theorem twoAMC_xFirst_sharpPMetricHard :
    SharpPMetricHard encValidTwoAMCXFirstInstance encNat ValidTwoAMCXFirstInstance.eval := by
  have hred : ParsimoniousReducible encDNF encValidTwoAMCXFirstInstance
      SharpDNF ValidTwoAMCXFirstInstance.eval :=
    ⟨dnfToValidTwoAMCXFirst, computableInPolyTime_dnfToValidTwoAMCXFirst,
      fun φ ↦ (dnfToValidTwoAMCXFirst_eval φ).symm⟩
  exact sharpDNF_sharpPMetricHard.trans hred.metricReducible

/-- Non-vacuity witness for Theorem 6: on the 2-variable, 2-term DNF `φ = (x₀) ∨ (x₁)`
(which has 3 satisfying assignments out of 4), `dnfToValidTwoAMCXFirst φ` produces a valid
reachable, smooth, decomposable, univariate, deterministic, node-deterministic, `X`-first circuit
whose exact 2AMC value is `3`. -/
theorem witness_twoAMC_xFirst_valid :
    let φ : DNF ℕ := [[(0, true)], [(1, true)]]
    let inst := dnfToValidTwoAMCXFirst φ
    inst.1.numX = 2 ∧ inst.1.numY = 3 ∧ inst.eval = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · rw [dnfToValidTwoAMCXFirst_eval]
    decide

end Papers.arxiv_2412_05481
