module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Inenaga, "Faster and Simpler
   Online Computation of String Net Frequency", arXiv:2410.06837,
   https://arxiv.org/abs/2410.06837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Amortized
public import CslibFrontier.DataStructure.StateTransition.StepFunction
public import Papers.arxiv_2410_06837.WeinerAlgorithm
public import Papers.arxiv_2410_06837.WeinerQueries

/-!
# Online Amortized Complexity, Adaptive State-Transition Interface, and Main Theorems

This module packages the verified online Weiner suffix-tree and net-frequency algorithms into
upstream `Cslib.DataStructure.StateTransitionSpec` / `StateTransitionImpl` / `Amortized`
interfaces and proves all headline algorithmic complexity results of the paper
(`main.tex`, Sections 3 and 4.3):

* **Lemma 5 (`lem:Weiner_time`, `main.tex:636-640`)**: amortized `O(1)` visited nodes per
  character and amortized `O(log σ)` update time for Weiner's online suffix-tree maintenance.
* **Theorem 1 (`main.tex:1100-1105`)**: Problem 1 (`prob:online_NF_right_to_left`) in
  `O(log σ)` amortized time per character and `O(n)` space.
* **Corollary 2 (`main.tex:1127-1132`)**: online data structure in `O(n log σ)` total time and
  `O(n)` space answering `Single-NF` queries in `O(m log σ)` worst-case time.
* **Corollary 3 (`main.tex:1136-1141`)**: online data structure in `O(n log σ)` total time and
  `O(n)` space answering `All-NF` in output-optimal `O(|PNF(S)|)` time.
* **Corollary 4 (`main.tex:1149-1154`)**: online data structure in `O(n log σ)` total time and
  `O(n)` space answering `All-NF-Extract` in output-optimal `O(|PNF(S)|)` time.

## Main definitions

* `OnlineNFOp`, `OnlineNFOp.Result`: typed operation signature for adaptive clients.
* `onlineNFSpec`, `onlineNFRep`, `onlineNFStep`, `onlineNFImpl`, `onlineNFCharge`: deterministic
  `StateTransitionSpec`, concrete `StepResult` backend, `StateTransitionImpl`, and charge table.
* `prependBatch`, `totalVisitedNodes`: right-to-left batch runner and visited-node counter.

## Main results

* `onlineNFAmortized`, `onlineNF_adaptive_client`: full `Cslib.DataStructure.Amortized` certificate
  and adaptive-client correctness + telescoping cost + `O(n)` space theorem.
* `lemma5_weiner_time`, `theorem1_online_NF`, `corollary2_single_NF`, `corollary3_all_NF`,
  `corollary4_all_NF_extract`: headline paper theorems.
* `nonvacuity_online_pipeline`: concrete joint non-vacuity witness exercising all four operations
  on a non-degenerate multi-character string with positive net frequencies.
-/

public section

namespace Papers.arxiv_2410_06837

open Cslib.DataStructure

variable {α : Type} [LinearOrder α]

/-! ### Upstream `Cslib.DataStructure.StateTransition` adaptive client interface -/

/-- Operations of the online string net-frequency data structure (`Theorem 1`,
`Corollaries 2–4`, `main.tex:1100-1154`). -/
inductive OnlineNFOp (α : Type) where
  /-- Right-to-left online prepend `S ↦ a :: S`, returning `PNF(aS) Δ PNF(S)` (`Problem 1`). -/
  | prepend (a : α)
  /-- `Single-NF(P)` query returning `φ_S(P)` (`Corollary 2`). -/
  | singleNF (P : List α)
  /-- `All-NF` query returning `PNF(S)` (`Corollary 3`). -/
  | allNF
  /-- `All-NF-Extract` query returning `{(w, |w| · φ_S(w)) | (w, φ_S(w)) ∈ PNF(S)}`
  (`Corollary 4`). -/
  | allNFExtract

/-- Observation type returned by each `OnlineNFOp`. -/
@[expose] def OnlineNFOp.Result : OnlineNFOp α → Type
  | .prepend _ => Finset (List α × ℕ)
  | .singleNF _ => ℕ
  | .allNF => Finset (List α × ℕ)
  | .allNFExtract => Finset (List α × ℕ)

/-- Pure mathematical state-transition function for `onlineNFSpec`. -/
@[expose] def onlineNFSpecStepFn (S : List α) :
    (o : OnlineNFOp α) → List α × OnlineNFOp.Result o
  | .prepend a =>
    let d : Finset (List α × ℕ) := symmDiff (posNetFreq (a :: S)) (posNetFreq S)
    (a :: S, d)
  | .singleNF P => (S, netFreq S P)
  | .allNF => (S, posNetFreq S)
  | .allNFExtract => (S, (posNetFreq S).image fun p => (p.1, p.1.length * p.2))

/-- Admissibility precondition for `onlineNFSpec`: prepended characters must belong to `alphabet`
and differ from `sentinel`; all queries are unconditionally admissible. -/
@[expose] def onlineNFSpecValid (sentinel : α) (alphabet : Finset α) (_ : List α) :
    OnlineNFOp α → Prop
  | .prepend a => a ≠ sentinel ∧ a ∈ alphabet
  | .singleNF _ => True
  | .allNF => True
  | .allNFExtract => True

/-- Deterministic `Cslib.DataStructure.StateTransitionSpec` for the online net-frequency data
structure over a fixed finite alphabet `alphabet` with sentinel `sentinel`. -/
abbrev onlineNFSpec (sentinel : α) (alphabet : Finset α) : StateTransitionSpec :=
  StateTransitionSpec.ofFn onlineNFSpecStepFn (onlineNFSpecValid sentinel alphabet)

/-- Representation invariant linking an abstract sentinel-terminated string `S` over `alphabet`
with its concrete `WeinerNFState α`. -/
def onlineNFRep (sentinel : α) (alphabet : Finset α) (S : List α) (st : WeinerNFState α) : Prop :=
  ValidState sentinel st S ∧ S.toFinset ⊆ alphabet

/-- Characterization of `onlineNFRep`. -/
theorem onlineNFRep_iff {sentinel : α} {alphabet : Finset α} {S : List α} {st : WeinerNFState α} :
    onlineNFRep sentinel alphabet S st ↔ ValidState sentinel st S ∧ S.toFinset ⊆ alphabet :=
  Iff.rfl

/-- `initState sentinel` satisfies `onlineNFRep` for `[sentinel]` whenever `sentinel ∈ alphabet`. -/
theorem onlineNFRep_init {sentinel : α} {alphabet : Finset α} (hsen : sentinel ∈ alphabet) :
    onlineNFRep sentinel alphabet [sentinel] (initState sentinel) := by
  refine ⟨validState_init sentinel, ?_⟩
  intro x hx
  simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.notMem_empty, or_false] at hx
  exact hx ▸ hsen

/-- Concrete step function for `onlineNFImpl`, wrapping `prependStep`, `singleNFStep`,
`allNFStep`, and `allNFExtractStep` and recording their exact native comparison/structural cost as
the `StepResult` trace. -/
def onlineNFStep (st : WeinerNFState α) :
    (o : OnlineNFOp α) → StepResult (WeinerNFState α) ℕ (OnlineNFOp.Result o)
  | .prepend a =>
    let res := prependStep st a
    let S' := res.state.revText.toList.reverse
    ⟨res.state,
      (res.delta.map fun t => (decodeSpan S' t.1 t.2.1, t.2.2)).toFinset,
      res.cost⟩
  | .singleNF P =>
    let res := singleNFStep st P
    ⟨st, res.1, res.2⟩
  | .allNF =>
    let res := allNFStep st
    let S := st.revText.toList.reverse
    ⟨st,
      (res.1.map fun t => (decodeSpan S t.1 t.2.1, t.2.2)).toFinset,
      res.2⟩
  | .allNFExtract =>
    let res := allNFExtractStep st
    let S := st.revText.toList.reverse
    ⟨st,
      (res.1.map fun t => (decodeSpan S t.1 t.2.1, t.2.2)).toFinset,
      res.2⟩

/-- Verified `Cslib.DataStructure.StateTransitionImpl` of `onlineNFSpec` by `onlineNFStep`. -/
abbrev onlineNFImpl (sentinel : α) (alphabet : Finset α) :
    StateTransitionImpl (onlineNFSpec sentinel alphabet) (Execution.ofStep onlineNFStep) :=
  StateTransitionImpl.ofStep (D := onlineNFSpec sentinel alphabet)
    (onlineNFRep sentinel alphabet) onlineNFStep (by
    intro S st o hrep hval
    obtain ⟨hv, hsub⟩ := onlineNFRep_iff.mp hrep
    cases o with
    | prepend a =>
      obtain ⟨ha, haMem⟩ := hval
      have hspec := prependStep_spec hv ha (Finset.card_le_card hsub)
      dsimp only [onlineNFStep, StateTransitionSpec.stepFn, onlineNFSpecStepFn]
      refine ⟨?_, onlineNFRep_iff.mpr ⟨hspec.1, ?_⟩⟩
      · rw [hspec.1.revText_eq]
        exact hspec.2.2.1
      · intro x hx
        simp only [List.toFinset_cons, Finset.mem_insert] at hx
        rcases hx with rfl | hxS
        · exact haMem
        · exact hsub hxS
    | singleNF P =>
      have hspec := singleNFStep_spec (P := P) hv (Finset.card_le_card hsub)
      dsimp only [onlineNFStep, StateTransitionSpec.stepFn, onlineNFSpecStepFn]
      exact ⟨hspec.1, onlineNFRep_iff.mpr ⟨hv, hsub⟩⟩
    | allNF =>
      have hspec := allNFStep_spec hv
      dsimp only [onlineNFStep, StateTransitionSpec.stepFn, onlineNFSpecStepFn]
      refine ⟨?_, onlineNFRep_iff.mpr ⟨hv, hsub⟩⟩
      rw [hv.revText_eq]
      exact hspec.2.1
    | allNFExtract =>
      have hspec := allNFExtractStep_spec hv
      dsimp only [onlineNFStep, StateTransitionSpec.stepFn, onlineNFSpecStepFn]
      refine ⟨?_, onlineNFRep_iff.mpr ⟨hv, hsub⟩⟩
      rw [hv.revText_eq]
      exact hspec.2.1)

/-- Amortized per-operation charge table for `onlineNFAmortized`:
- `prepend a`: `prependCharge σ = 13 * B(σ) + 5 = O(log σ)`;
- `singleNF P`: `(B(σ) + 1) * |P| + 1 = O(m log σ)`;
- `allNF`: `|PNF(S)| + 1 = O(|PNF(S)|)`;
- `allNFExtract`: `|PNF(S)| + 1 = O(|PNF(S)|)`. -/
@[expose] def onlineNFCharge (σ : ℕ) (S : List α) : OnlineNFOp α → ℕ
  | .prepend _ => prependCharge σ
  | .singleNF P => (btreeOpBound σ + 1) * P.length + 1
  | .allNF => (posNetFreq S).card + 1
  | .allNFExtract => (posNetFreq S).card + 1

/-- Verified `Cslib.DataStructure.Amortized` resource certificate for `onlineNFImpl` using
potential `Φ_σ(S) = weinerPotential alphabet.card S` and charge table
`onlineNFCharge alphabet.card`. -/
theorem onlineNFAmortized (sentinel : α) (alphabet : Finset α) :
    Amortized (onlineNFImpl sentinel alphabet) id
      (fun S _ => weinerPotential alphabet.card S) (onlineNFCharge alphabet.card) :=
  Amortized.ofFn (by
    intro S st o a st' cost hrep hval hexec
    obtain ⟨hv, hsub⟩ := onlineNFRep_iff.mp hrep
    have hσ : S.toFinset.card ≤ alphabet.card := Finset.card_le_card hsub
    have heq : onlineNFStep st o = ⟨st', a, cost⟩ := hexec
    cases o with
    | prepend c =>
      obtain ⟨hc, _⟩ := hval
      dsimp only [onlineNFStep] at heq
      have hcost : cost = (prependStep st c).cost := by
        simpa using congrArg StepResult.trace heq.symm
      rw [hcost]
      exact prependStep_potential_le hv hc hσ
    | singleNF P =>
      dsimp only [onlineNFStep] at heq
      have hcost : cost = (singleNFStep st P).2 := by
        simpa using congrArg StepResult.trace heq.symm
      have hspec := (singleNFStep_spec (P := P) hv hσ).2
      dsimp only [id, StateTransitionSpec.stepFn, onlineNFSpecStepFn, onlineNFCharge]
      omega
    | allNF =>
      dsimp only [onlineNFStep] at heq
      have hcost : cost = (allNFStep st).2 := by
        simpa using congrArg StepResult.trace heq.symm
      have hspec := (allNFStep_spec hv).2.2
      dsimp only [id, StateTransitionSpec.stepFn, onlineNFSpecStepFn, onlineNFCharge]
      omega
    | allNFExtract =>
      dsimp only [onlineNFStep] at heq
      have hcost : cost = (allNFExtractStep st).2 := by
        simpa using congrArg StepResult.trace heq.symm
      have hspec := (allNFExtractStep_spec hv).2.2
      dsimp only [id, StateTransitionSpec.stepFn, onlineNFSpecStepFn, onlineNFCharge]
      omega)

/-- **Adaptive-Client Master Theorem**: for any admissible adaptive client `p` starting from
`initState sentinel` (with `sentinel ∈ alphabet`), running `Execution.run onlineNFStep` returns the
exact specification result, ends in a `ValidState` using at most `9 * finalS.length` space, and
satisfies the telescoping amortized cost bound under `onlineNFCharge alphabet.card`. -/
theorem onlineNF_adaptive_client {β : Type} {sentinel : α} {alphabet : Finset α}
    (hsen : sentinel ∈ alphabet)
    (p : (onlineNFSpec sentinel alphabet).Client β)
    (hvalid : (onlineNFSpec sentinel alphabet).ValidHistory [sentinel]
      ((onlineNFSpec sentinel alphabet).clientHistory [sentinel] p)) :
    let run := Execution.run onlineNFStep (initState sentinel) p
    let finalS := (onlineNFSpec sentinel alphabet).clientState [sentinel] p
    run.value = (onlineNFSpec sentinel alphabet).clientResult [sentinel] p ∧
    ValidState sentinel run.state finalS ∧
    stateSpace run.state ≤ 9 * finalS.length ∧
    total id run.traces + weinerPotential alphabet.card finalS ≤
      (onlineNFSpec sentinel alphabet).totalCost (onlineNFCharge alphabet.card) [sentinel]
        ((onlineNFSpec sentinel alphabet).clientHistory [sentinel] p) +
      (2 * btreeOpBound alphabet.card + 3) := by
  dsimp only
  have hexec := Execution.executes_run onlineNFStep p (initState sentinel)
  have hrep0 := onlineNFRep_init hsen
  have hcorr := (onlineNFImpl sentinel alphabet).correct_client hrep0 hvalid hexec
  have hamort := (onlineNFAmortized sentinel alphabet).client hrep0 hvalid hexec
  have hpot0 := weinerPotential_singleton_le alphabet.card sentinel
  have hvFin := (onlineNFRep_iff.mp hcorr.2).1
  exact ⟨hcorr.1, hvFin, hvFin.stateSpace_le, by omega⟩

/-! ### Right-to-left batch execution and visited-node accounting -/

/-- Executes `prependStep` right-to-left over a string `w : List α` starting from
`initState sentinel` (representing `[sentinel]`), returning `(finalState, deltas, totalCost)`.
At index `k < w.length`, `deltas[k]` is the compact `(startPos, len, freq)` span list for the
step prepending `w[k]` onto `w.drop (k + 1) ++ [sentinel]`. -/
def prependBatch (sentinel : α) : List α → WeinerNFState α × List (List (ℕ × ℕ × ℕ)) × ℕ
  | [] => (initState sentinel, [], 0)
  | a :: w =>
    let (st, deltas, cost) := prependBatch sentinel w
    let res := prependStep st a
    (res.state, res.delta :: deltas, res.cost + cost)

/-- Total number of nodes climbed across both Weiner phases (`climbedToV` + `climbedVtoZ`) during
right-to-left construction of `w ++ [sentinel]`. -/
def totalVisitedNodes (sentinel : α) : List α → ℕ
  | [] => 0
  | a :: w =>
    (climbedToV (w ++ [sentinel]) a).card +
      (climbedVtoZ (w ++ [sentinel]) a).card +
      totalVisitedNodes sentinel w

/-- **Visited-node telescoping (`lem:Weiner_time`, `main.tex:636-640`)**: the cumulative number of
nodes visited while updating `STree` right-to-left over `w` is at most `3 * w.length + 1`
(amortized `≤ 3 = O(1)` nodes per character). -/
theorem totalVisitedNodes_add_treeDepth_le {sentinel : α} {w : List α}
    (hw : sentinel ∉ w) :
    totalVisitedNodes sentinel w + treeDepth (w ++ [sentinel]) (w ++ [sentinel]) ≤
      3 * w.length + 1 := by
  induction w with
  | nil =>
    simp only [totalVisitedNodes, List.nil_append, treeDepth_singleton, List.length_nil]
    omega
  | cons a w ih =>
    have ha : a ≠ sentinel := fun h => hw (by simp [h])
    have hw' : sentinel ∉ w := fun h => hw (List.mem_cons_of_mem a h)
    have hS : EndsWithUniqueSentinel sentinel (w ++ [sentinel]) :=
      endsWithUniqueSentinel_iff.mpr ⟨w, rfl, hw'⟩
    have hstep := climbedNodes_add_treeDepth_le hS ha
    have hih := ih hw'
    simp only [totalVisitedNodes, List.cons_append, List.length_cons] at hstep ⊢
    omega

/-- Exact specification of `prependBatch`:
1. `finalState` validly represents `w ++ [sentinel]`.
2. `deltas.length = w.length`, and for every `k < w.length`, `deltas[k]` decodes to a
   duplicate-free listing of
   `symmDiff (posNetFreq (w.drop k ++ [sentinel])) (posNetFreq (w.drop (k + 1) ++ [sentinel]))`.
3. `totalCost + Φ_σ(w ++ [sentinel]) ≤ w.length * prependCharge σ + Φ_σ([sentinel])`. -/
theorem prependBatch_spec {sentinel : α} {w : List α} {σ : ℕ}
    (hw : sentinel ∉ w) (hσ : (w ++ [sentinel]).toFinset.card ≤ σ) :
    let res := prependBatch sentinel w
    ValidState sentinel res.1 (w ++ [sentinel]) ∧
    res.2.1.length = w.length ∧
    (∀ k (hk' : k < res.2.1.length),
      let decoded := (res.2.1[k]'hk').map
        fun t => (decodeSpan (w.drop k ++ [sentinel]) t.1 t.2.1, t.2.2)
      decoded.Nodup ∧
      decoded.toFinset =
        symmDiff (posNetFreq (w.drop k ++ [sentinel]))
          (posNetFreq (w.drop (k + 1) ++ [sentinel]))) ∧
    res.2.2 + weinerPotential σ (w ++ [sentinel]) ≤
      w.length * prependCharge σ + weinerPotential σ [sentinel] := by
  induction w with
  | nil =>
    simp only [prependBatch, List.nil_append, List.length_nil, Nat.zero_mul, Nat.zero_add,
      Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, le_refl, and_true]
    exact validState_init sentinel
  | cons a w ih =>
    have ha : a ≠ sentinel := fun h => hw (by simp [h])
    have hw' : sentinel ∉ w := fun h => hw (List.mem_cons_of_mem a h)
    have hσ' : (w ++ [sentinel]).toFinset.card ≤ σ := by
      refine le_trans (Finset.card_le_card ?_) hσ
      intro x hx
      simp only [List.mem_toFinset, List.cons_append, List.mem_cons] at hx ⊢
      exact Or.inr hx
    have hih := ih hw' hσ'
    rcases hbatch : prependBatch sentinel w with ⟨st, deltas, cost⟩
    rw [hbatch] at hih
    dsimp only at hih
    obtain ⟨hv, hlen, hdeltas, hcost⟩ := hih
    have hstep := prependStep_spec hv ha hσ'
    dsimp only [prependBatch]
    rw [hbatch]
    dsimp only
    refine ⟨hstep.1, by simp [hlen], ?_, ?_⟩
    · intro k hk'
      cases k with
      | zero =>
        simpa only [List.getElem_cons_zero, List.drop_zero, List.drop_succ_cons,
          List.cons_append] using ⟨hstep.2.1, hstep.2.2.1⟩
      | succ k' =>
        have hk2 : k' < deltas.length := Nat.lt_of_succ_lt_succ hk'
        simpa only [List.getElem_cons_succ, List.drop_succ_cons] using hdeltas k' hk2
    · have hpot := hstep.2.2.2
      simp only [List.cons_append, List.length_cons, Nat.add_mul, Nat.one_mul] at hpot ⊢
      omega

/-! ### Headline Paper Theorems (`Lemma 5`, `Theorem 1`, `Corollaries 2–4`) -/

/-- **Lemma 5 (`lem:Weiner_time`, `main.tex:636-640`)**:
Across right-to-left online construction of `S = w ++ [sentinel]` over an alphabet of size at most
`σ` (`|w| = n`), Weiner's algorithm:
1. visits at most `3 * n + 1` nodes in total (`O(1)` amortized per character);
2. maintains a valid suffix tree with soft and hard Weiner links in total time cost at most
   `n * prependCharge σ + (2 * btreeOpBound σ + 3)` (`O(log σ)` amortized per character, with
   `prependCharge σ ≤ 52 * Nat.log 2 σ + 70`); and
3. uses at most `9 * (n + 1)` (`O(n)`) space. -/
theorem lemma5_weiner_time {sentinel : α} {w : List α} {σ : ℕ}
    (hw : sentinel ∉ w) (hσ : (w ++ [sentinel]).toFinset.card ≤ σ) :
    let res := prependBatch sentinel w
    totalVisitedNodes sentinel w ≤ 3 * w.length + 1 ∧
    ValidState sentinel res.1 (w ++ [sentinel]) ∧
    res.2.2 ≤ w.length * prependCharge σ + (2 * btreeOpBound σ + 3) ∧
    stateSpace res.1 ≤ 9 * (w.length + 1) := by
  have hvis := totalVisitedNodes_add_treeDepth_le hw
  have hbatch := prependBatch_spec hw hσ
  have hpot0 := weinerPotential_singleton_le σ sentinel
  have hsp := hbatch.1.stateSpace_le
  simp only [List.length_append, List.length_singleton] at hsp
  exact ⟨by omega, hbatch.1, by omega, hsp⟩

/-- **Theorem 1 (`main.tex:1100-1105`)**:
For any string `w` of length `n` over an alphabet of size at most `σ` (with unique right-end
sentinel `sentinel ∉ w`), Weiner's online algorithm solves Problem 1
(`prob:online_NF_right_to_left`) in `O(log σ)` amortized time per character and `O(n)` space:
- every step `k` outputs a duplicate-free compact span encoding of
  `symmDiff (posNetFreq (w.drop k ++ [sentinel])) (posNetFreq (w.drop (k + 1) ++ [sentinel]))`;
- total space is at most `9 * (n + 1) = O(n)`;
- total time cost is at most `n * prependCharge σ + (2 * btreeOpBound σ + 3) = O(n log σ)`
  (with `prependCharge σ ≤ 52 * Nat.log 2 σ + 70`). -/
theorem theorem1_online_NF {sentinel : α} {w : List α} {σ : ℕ}
    (hw : sentinel ∉ w) (hσ : (w ++ [sentinel]).toFinset.card ≤ σ) :
    let res := prependBatch sentinel w
    ValidState sentinel res.1 (w ++ [sentinel]) ∧
    res.2.1.length = w.length ∧
    (∀ k (hk' : k < res.2.1.length),
      let decoded := (res.2.1[k]'hk').map
        fun t => (decodeSpan (w.drop k ++ [sentinel]) t.1 t.2.1, t.2.2)
      decoded.Nodup ∧
      decoded.toFinset =
        symmDiff (posNetFreq (w.drop k ++ [sentinel]))
          (posNetFreq (w.drop (k + 1) ++ [sentinel]))) ∧
    stateSpace res.1 ≤ 9 * (w.length + 1) ∧
    res.2.2 ≤ w.length * prependCharge σ + (2 * btreeOpBound σ + 3) := by
  have hbatch := prependBatch_spec hw hσ
  have hpot0 := weinerPotential_singleton_le σ sentinel
  have hsp := hbatch.1.stateSpace_le
  simp only [List.length_append, List.length_singleton] at hsp
  exact ⟨hbatch.1, hbatch.2.1, hbatch.2.2.1, hsp, by omega⟩

/-- **Corollary 2 (`main.tex:1127-1132`)**:
There exists an online data structure (`prependBatch` / `singleNFStep`) maintained in
`O(n log σ)` total time (`≤ n * prependCharge σ + 2 * btreeOpBound σ + 3`) and `O(n)` space
(`≤ 9 * (n + 1)`), answering every `Single-NF` query `P` of length `m` with exact
`netFreq (w ++ [sentinel]) P` in at most `(btreeOpBound σ + 1) * m + 1` (`O(m log σ)`) time. -/
theorem corollary2_single_NF {sentinel : α} {w : List α} {σ : ℕ}
    (hw : sentinel ∉ w) (hσ : (w ++ [sentinel]).toFinset.card ≤ σ) :
    let built := prependBatch sentinel w
    stateSpace built.1 ≤ 9 * (w.length + 1) ∧
    built.2.2 ≤ w.length * prependCharge σ + (2 * btreeOpBound σ + 3) ∧
    ∀ P : List α,
      (singleNFStep built.1 P).1 = netFreq (w ++ [sentinel]) P ∧
      (singleNFStep built.1 P).2 ≤ (btreeOpBound σ + 1) * P.length + 1 := by
  have hthm := theorem1_online_NF hw hσ
  exact ⟨hthm.2.2.2.1, hthm.2.2.2.2, fun P => singleNFStep_spec hthm.1 hσ⟩

/-- **Corollary 3 (`main.tex:1136-1141`)**:
There exists an online data structure (`prependBatch` / `allNFStep`) maintained in `O(n log σ)`
total time and `O(n)` space, reporting all answers to `All-NF` (a duplicate-free span list
decoding to `posNetFreq (w ++ [sentinel])`) in output-optimal exact time
`(posNetFreq (w ++ [sentinel])).card + 1` (`O(|PNF(S)|)`). -/
theorem corollary3_all_NF {sentinel : α} {w : List α} {σ : ℕ}
    (hw : sentinel ∉ w) (hσ : (w ++ [sentinel]).toFinset.card ≤ σ) :
    let built := prependBatch sentinel w
    let q := allNFStep built.1
    let decoded := q.1.map fun e => (decodeSpan (w ++ [sentinel]) e.1 e.2.1, e.2.2)
    stateSpace built.1 ≤ 9 * (w.length + 1) ∧
    built.2.2 ≤ w.length * prependCharge σ + (2 * btreeOpBound σ + 3) ∧
    decoded.Nodup ∧
    decoded.toFinset = posNetFreq (w ++ [sentinel]) ∧
    q.2 = (posNetFreq (w ++ [sentinel])).card + 1 := by
  have hthm := theorem1_online_NF hw hσ
  have hq := allNFStep_spec hthm.1
  exact ⟨hthm.2.2.2.1, hthm.2.2.2.2, hq.1, hq.2.1, hq.2.2⟩

/-- **Corollary 4 (`main.tex:1149-1154`)**:
There exists an online data structure (`prependBatch` / `allNFExtractStep`) maintained in
`O(n log σ)` total time and `O(n)` space, reporting all answers to `All-NF-Extract` (a
duplicate-free span list decoding to `{(u, |u| · φ_S(u)) | (u, φ_S(u)) ∈ PNF(S)}`) in
output-optimal exact time `(posNetFreq (w ++ [sentinel])).card + 1` (`O(|PNF(S)|)`). -/
theorem corollary4_all_NF_extract {sentinel : α} {w : List α} {σ : ℕ}
    (hw : sentinel ∉ w) (hσ : (w ++ [sentinel]).toFinset.card ≤ σ) :
    let built := prependBatch sentinel w
    let q := allNFExtractStep built.1
    let decoded := q.1.map fun e => (decodeSpan (w ++ [sentinel]) e.1 e.2.1, e.2.2)
    stateSpace built.1 ≤ 9 * (w.length + 1) ∧
    built.2.2 ≤ w.length * prependCharge σ + (2 * btreeOpBound σ + 3) ∧
    decoded.Nodup ∧
    decoded.toFinset = (posNetFreq (w ++ [sentinel])).image (fun p => (p.1, p.1.length * p.2)) ∧
    q.2 = (posNetFreq (w ++ [sentinel])).card + 1 := by
  have hthm := theorem1_online_NF hw hσ
  have hq := allNFExtractStep_spec hthm.1
  exact ⟨hthm.2.2.2.1, hthm.2.2.2.2, hq.1, hq.2.1, hq.2.2⟩

/-! ### Concrete joint non-vacuity witnesses on non-degenerate integer-alphabet strings -/

/-- Joint non-vacuity witness exercising `lemma5_weiner_time`, `theorem1_online_NF`,
`corollary2_single_NF`, `corollary3_all_NF`, and `corollary4_all_NF_extract` on the non-degenerate
integer-alphabet string `[1, 1, 2, 1, 1, 0]` (`"aabaa$"` with sentinel `0` over `{0, 1, 2}`,
`σ = 3`), where pattern `[1, 1]` has positive net frequency. -/
theorem nonvacuity_online_pipeline :
    let w : List ℕ := [1, 1, 2, 1, 1]
    let alphabet : Finset ℕ := {0, 1, 2}
    0 ∉ w ∧
    (w ++ [0]).toFinset.card ≤ alphabet.card ∧
    0 ∈ alphabet ∧
    0 < netFreq (w ++ [0]) [1, 1] ∧
    totalVisitedNodes 0 w ≤ 3 * w.length + 1 ∧
    (prependBatch 0 w).2.2 ≤ w.length * prependCharge alphabet.card +
      (2 * btreeOpBound alphabet.card + 3) ∧
    stateSpace (prependBatch 0 w).1 ≤ 9 * (w.length + 1) ∧
    (singleNFStep (prependBatch 0 w).1 [1, 1]).1 = netFreq (w ++ [0]) [1, 1] ∧
    ((allNFStep (prependBatch 0 w).1).1.map
      fun e => (decodeSpan (w ++ [0]) e.1 e.2.1, e.2.2)).toFinset = posNetFreq (w ++ [0]) ∧
    ((allNFExtractStep (prependBatch 0 w).1).1.map
      fun e => (decodeSpan (w ++ [0]) e.1 e.2.1, e.2.2)).toFinset =
      (posNetFreq (w ++ [0])).image (fun p => (p.1, p.1.length * p.2)) := by
  dsimp only
  have hw : (0 : ℕ) ∉ ([1, 1, 2, 1, 1] : List ℕ) := by decide
  have hσ : (([1, 1, 2, 1, 1] : List ℕ) ++ [0]).toFinset.card ≤
      ({0, 1, 2} : Finset ℕ).card := by decide
  have hsen : (0 : ℕ) ∈ ({0, 1, 2} : Finset ℕ) := by decide
  have hnfPos : 0 < netFreq ([1, 1, 2, 1, 1, 0] : List ℕ) [1, 1] := by
    rw [netFreq_eq_netFreqList]; decide
  have hl5 := lemma5_weiner_time (sentinel := (0 : ℕ)) hw hσ
  have hc2 := corollary2_single_NF (sentinel := (0 : ℕ)) hw hσ
  have hc3 := corollary3_all_NF (sentinel := (0 : ℕ)) hw hσ
  have hc4 := corollary4_all_NF_extract (sentinel := (0 : ℕ)) hw hσ
  exact ⟨hw, hσ, hsen, hnfPos, hl5.1, hc2.2.1, hc2.1, (hc2.2.2 [1, 1]).1,
    hc3.2.2.2.1, hc4.2.2.2.1⟩

/-- Concrete adaptive-client witness exercising `onlineNF_adaptive_client` on an interactive
`onlineNFSpec` program that prepends `[1, 2, 1, 2]` onto `[0]` and then queries `singleNF [1, 2]`
and `allNF`. -/
theorem nonvacuity_adaptive_client :
    let alphabet : Finset ℕ := {0, 1, 2}
    let D := onlineNFSpec (0 : ℕ) alphabet
    let prog : D.Client (ℕ × Finset (List ℕ × ℕ)) :=
      D.call (.prepend 2) >>= fun _ =>
      D.call (.prepend 1) >>= fun _ =>
      D.call (.prepend 2) >>= fun _ =>
      D.call (.prepend 1) >>= fun _ =>
      D.call (.singleNF [1, 2]) >>= fun nf =>
      D.call .allNF >>= fun all =>
      pure (nf, all)
    let run := Execution.run onlineNFStep (initState (0 : ℕ)) prog
    run.value = (netFreq [1, 2, 1, 2, 0] [1, 2], posNetFreq [1, 2, 1, 2, 0]) ∧
    ValidState (0 : ℕ) run.state [1, 2, 1, 2, 0] ∧
    stateSpace run.state ≤ 45 := by
  dsimp only
  have hsen : (0 : ℕ) ∈ ({0, 1, 2} : Finset ℕ) := by decide
  let alphabet : Finset ℕ := {0, 1, 2}
  let D := onlineNFSpec (0 : ℕ) alphabet
  let prog : D.Client (ℕ × Finset (List ℕ × ℕ)) :=
    D.call (.prepend 2) >>= fun _ =>
    D.call (.prepend 1) >>= fun _ =>
    D.call (.prepend 2) >>= fun _ =>
    D.call (.prepend 1) >>= fun _ =>
    D.call (.singleNF [1, 2]) >>= fun nf =>
    D.call .allNF >>= fun all =>
    pure (nf, all)
  have hhistEq : D.clientHistory [0] prog =
      [.prepend 2, .prepend 1, .prepend 2, .prepend 1, .singleNF [1, 2], .allNF] := rfl
  have hvalid : D.ValidHistory [0] (D.clientHistory [0] prog) := by
    rw [hhistEq]
    simp only [D, onlineNFSpec, StateTransitionSpec.validHistory_cons,
      StateTransitionSpec.validHistory_nil, onlineNFSpecValid, alphabet]
    decide
  have hres := onlineNF_adaptive_client hsen prog hvalid
  have hvalEq : D.clientResult [0] prog =
      (netFreq [1, 2, 1, 2, 0] [1, 2], posNetFreq [1, 2, 1, 2, 0]) := rfl
  have hstEq : D.clientState [0] prog = [1, 2, 1, 2, 0] := rfl
  have h1 : (Execution.run onlineNFStep (initState (0 : ℕ)) prog).value =
      (netFreq [1, 2, 1, 2, 0] [1, 2], posNetFreq [1, 2, 1, 2, 0]) :=
    hres.1.trans hvalEq
  have h2 : ValidState (0 : ℕ) (Execution.run onlineNFStep (initState (0 : ℕ)) prog).state
      [1, 2, 1, 2, 0] := hstEq ▸ hres.2.1
  have h3 : stateSpace (Execution.run onlineNFStep (initState (0 : ℕ)) prog).state ≤ 45 := by
    have hsp := hres.2.2.1
    change stateSpace (Execution.run onlineNFStep (initState (0 : ℕ)) prog).state ≤
      9 * (D.clientState [0] prog).length at hsp
    rw [hstEq] at hsp
    simpa only [List.length_cons, List.length_nil] using hsp
  exact ⟨h1, h2, h3⟩

end Papers.arxiv_2410_06837
