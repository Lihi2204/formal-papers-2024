module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Lotfi, Ian McQuillan, Steven Rayan, "A
   Graph-Based Classical and Quantum Approach to Deterministic L-System Inference",
   arXiv:2411.19906, https://arxiv.org/abs/2411.19906. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2411_19906.CharacteristicGraph
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Reductions from D0LII to MIS and SAT

This module formalizes Corollary 3.3 (`MIS-encoding-cor-2`, `main.tex:381–383`) and Figure 1
(`fig:dlip-mis-sat`, `main.tex:234–249`) of Lotfi, McQuillan, and Rayan, *"A Graph-Based
Classical and Quantum Approach to Deterministic L-System Inference"* (`arXiv:2411.19906`),
proving genuine multi-tape Turing-machine polynomial-time many-one reductions (`PolyTimeReducible`)
in `CslibFrontier`:

* `D0LII ≤_p IndependentSet` via the characteristic-graph encoding `d0liiToIndependentSet`.
* `IndependentSet ≤_p SAT` via `Cslib.Complexity.CookLevin.SAT_npHard` and
  `Cslib.Complexity.IndependentSet.mem_NP`.
* `D0LII ≤_p SAT` by transitivity of polynomial-time reductions.
* Explicit production-rule extraction from any size-`k` independent set of the encoded graph.

## Main definitions

* `Papers.arxiv_2411_19906.D0LIIInstance`, `Papers.arxiv_2411_19906.encD0LIIInstance`:
  encodable D0LII input `θ = (w_0, w_1, …, w_m)` over symbols in `ℕ`.
* `Papers.arxiv_2411_19906.D0LII`: the D0L inductive inference decision problem.
* `Papers.arxiv_2411_19906.d0liiToIndependentSet`: polynomial-time encoding `g` from `D0LII`
  to `Cslib.Complexity.IndependentSetInstance`.

## Main results

* `Papers.arxiv_2411_19906.d0liiToIndependentSet_mem_iff`: correctness of the encoding `g`.
* `Papers.arxiv_2411_19906.computableInPolyTime_d0liiToIndependentSet`: `g` is computable in
  polynomial time on multi-tape Turing machines.
* `Papers.arxiv_2411_19906.polyTimeReducible_d0lii_independentSet`: Corollary 3.3 (`D0LII ≤_p
  MIS`).
* `Papers.arxiv_2411_19906.polyTimeReducible_independentSet_sat`: Figure 1 (`MIS ≤_p SAT`).
* `Papers.arxiv_2411_19906.polyTimeReducible_d0lii_sat`: Corollary 3.3 (`D0LII ≤_p SAT`).
* `Papers.arxiv_2411_19906.extractD0L_of_encoded_mis`: extracting a compatible partial
  D0L-system directly from an independent set of the encoded graph.
-/

public section

namespace Papers.arxiv_2411_19906

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Encodable D0LII instances and decision problem -/

noncomputable section

/-- An encodable instance of D0LII (`main.tex:200`), consisting of an initial word `w_0` and
subsequent trace words `(w_1, …, w_m)` over symbols encoded as natural numbers. -/
@[ext]
structure D0LIIInstance where
  /-- The starting word `w_0`. -/
  axiomWord : List ℕ
  /-- The subsequent words `(w_1, …, w_m)`. -/
  steps : List (List ℕ)
  deriving DecidableEq, Repr, Inhabited

end

/-- Binary encoding of a `D0LIIInstance` via framed lists of binary-encoded symbols. -/
def encD0LIIInstance : D0LIIInstance ↪ List Bool :=
  ⟨fun x ↦ encPair (encList encNat) (encList (encList encNat)) (x.axiomWord, x.steps),
   fun x y h ↦ by
     have h' := (encPair (encList encNat) (encList (encList encNat))).injective h
     exact D0LIIInstance.ext (Prod.mk.inj h').1 (Prod.mk.inj h').2⟩

private theorem encD0LIIInstance_toProd_polyTime :
    ComputableInPolyTime (fun x : D0LIIInstance ↦ (x.axiomWord, x.steps))
      encD0LIIInstance (encPair (encList encNat) (encList (encList encNat))) :=
  of_eq fun _ ↦ rfl

private theorem encD0LIIInstance_axiomWord_polyTime :
    ComputableInPolyTime D0LIIInstance.axiomWord encD0LIIInstance (encList encNat) :=
  (fst (encList encNat) (encList (encList encNat))).comp encD0LIIInstance_toProd_polyTime

private theorem encD0LIIInstance_steps_polyTime :
    ComputableInPolyTime D0LIIInstance.steps encD0LIIInstance (encList (encList encNat)) :=
  (snd (encList encNat) (encList (encList encNat))).comp encD0LIIInstance_toProd_polyTime

namespace D0LIIInstance

/-- The full list of words `[w_0, w_1, …, w_m]` of length `m + 1`. -/
def allWords (x : D0LIIInstance) : List (List ℕ) :=
  x.axiomWord :: x.steps

theorem length_allWords (x : D0LIIInstance) : x.allWords.length = x.steps.length + 1 := by rfl

/-- The indexed trace `θ : Fin (m + 1) → List ℕ` of `x`. -/
def word (x : D0LIIInstance) (i : Fin (x.steps.length + 1)) : List ℕ :=
  x.allWords[i.val]'(by rw [length_allWords]; exact i.isLt)

theorem word_eq_getD (x : D0LIIInstance) (i : Fin (x.steps.length + 1)) :
    x.word i = x.allWords.getD i.val [] := by
  have hi : i.val < x.allWords.length := by rw [length_allWords]; exact i.isLt
  rw [word, List.getD_eq_getElem _ _ hi]

theorem word_zero (x : D0LIIInstance) : x.word 0 = x.axiomWord := by rfl

end D0LIIInstance

/-- The D0L inductive inference decision problem (`main.tex:200`): the set of sequences
`θ = (w_0, …, w_m)` compatible with some deterministic 0L-system. -/
def D0LII : Set D0LIIInstance :=
  { x | ∃ G : D0LRule ℕ, G.IsCompatible x.word }

theorem mem_D0LII_iff {x : D0LIIInstance} :
    x ∈ D0LII ↔ ∃ G : D0LRule ℕ, G.IsCompatible x.word :=
  Iff.rfl

/-! ### Executable characteristic-graph construction and reduction `g : D0LII → MIS` -/

/-- Injectively encode a vertex tuple `((i, j), (s, e))` as a single natural number via
Cantor pairing (`Nat.pair`). -/
def quadVertexId (q : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  Nat.pair (Nat.pair q.1.1 q.1.2) (Nat.pair q.2.1 q.2.2)

theorem quadVertexId_injective : Function.Injective quadVertexId := by
  intro ⟨⟨i₁, j₁⟩, ⟨s₁, e₁⟩⟩ ⟨⟨i₂, j₂⟩, ⟨s₂, e₂⟩⟩ h
  rcases Nat.pair_eq_pair.1 h with ⟨h1, h2⟩
  rcases Nat.pair_eq_pair.1 h1 with ⟨rfl, rfl⟩
  rcases Nat.pair_eq_pair.1 h2 with ⟨rfl, rfl⟩
  rfl

/-- Executable test that `x` satisfies empty-word propagation `∀ i < m, w_i = ε → w_{i+1} = ε`. -/
def emptyPropOkBool (x : D0LIIInstance) : Bool :=
  (List.range x.steps.length).all fun i ↦
    !(x.allWords.getD i []).isEmpty || (x.allWords.getD (i + 1) []).isEmpty

theorem emptyPropOkBool_eq_true_iff (x : D0LIIInstance) :
    emptyPropOkBool x = true ↔
      ∀ i : Fin x.steps.length, x.word i.castSucc = [] → x.word i.succ = [] := by
  simp only [emptyPropOkBool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', List.isEmpty_iff, List.isEmpty_eq_false_iff]
  constructor
  · intro h i hi
    have hstep := h i.val i.isLt
    rw [x.word_eq_getD i.castSucc] at hi
    rw [x.word_eq_getD i.succ]
    rcases hstep with hne | hnil
    · exact (hne hi).elim
    · exact hnil
  · intro h i hi
    by_cases hnil : x.allWords.getD i [] = []
    · right
      have hi' := h ⟨i, hi⟩
      rw [x.word_eq_getD, x.word_eq_getD] at hi'
      exact hi' hnil
    · exact Or.inl hnil

/-- Executable enumeration of all valid characteristic-graph vertex tuples `((i, j), (s, e))`
with 0-based `i, j` and 1-based `1 ≤ s ≤ e ≤ |w_{i+1}| + 1` (`main.tex:255–275`). -/
def vertexTuples (x : D0LIIInstance) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range x.steps.length).flatMap fun i ↦
    let wi := x.allWords.getD i []
    let wn := x.allWords.getD (i + 1) []
    (List.range wi.length).flatMap fun j ↦
      (List.range (wn.length + 1)).flatMap fun s' ↦
        (List.range (wn.length + 1)).flatMap fun e' ↦
          if decide (s' ≤ e') &&
              (!decide (j = 0) || decide (s' = 0)) &&
              (!decide (j + 1 = wi.length) || decide (e' = wn.length)) then
            [((i, j), (s' + 1, e' + 1))]
          else []

theorem mem_vertexTuples_iff (x : D0LIIInstance) (q : (ℕ × ℕ) × (ℕ × ℕ)) :
    q ∈ vertexTuples x ↔
      ∃ hi : q.1.1 < x.steps.length,
        let i : Fin x.steps.length := ⟨q.1.1, hi⟩
        q.1.2 < (x.word i.castSucc).length ∧
          1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ (x.word i.succ).length + 1 ∧
          (q.1.2 = 0 → q.2.1 = 1) ∧
          (q.1.2 + 1 = (x.word i.castSucc).length → q.2.2 = (x.word i.succ).length + 1) := by
  rcases q with ⟨⟨i, j⟩, ⟨s, e⟩⟩
  simp only [vertexTuples, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i', hi', j', hj', s', hs', e', he', hmem⟩
    split_ifs at hmem with hcond
    · rw [List.mem_singleton] at hmem
      rcases Prod.mk.inj hmem with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at hcond
      rcases hcond with ⟨⟨hle, hfirst⟩, hlast⟩
      let fi : Fin x.steps.length := ⟨i, hi'⟩
      refine ⟨hi', ?_, by omega, by omega, ?_, ?_, ?_⟩
      · have h := x.word_eq_getD fi.castSucc
        simp only [fi, Fin.val_castSucc] at h
        rwa [h]
      · have h := x.word_eq_getD fi.succ
        simp only [fi, Fin.val_succ] at h
        rw [h]; omega
      · intro hj0
        rcases hfirst with hne | hs0
        · exact (hne hj0).elim
        · omega
      · intro hjlast
        have h1 := x.word_eq_getD fi.castSucc
        have h2 := x.word_eq_getD fi.succ
        simp only [fi, Fin.val_castSucc] at h1
        simp only [fi, Fin.val_succ] at h2
        rw [h1] at hjlast
        rw [h2]
        rcases hlast with hne | he_end
        · exact (hne hjlast).elim
        · omega
    · simp at hmem
  · rintro ⟨hi, hj, hs1, hse, he_le, hfirst, hlast⟩
    let fi : Fin x.steps.length := ⟨i, hi⟩
    have hj' : j < (x.allWords.getD i []).length := by
      have h := x.word_eq_getD fi.castSucc
      simp only [fi, Fin.val_castSucc] at h
      rwa [← h]
    have he' : e ≤ (x.allWords.getD (i + 1) []).length + 1 := by
      have h := x.word_eq_getD fi.succ
      simp only [fi, Fin.val_succ] at h
      rwa [← h]
    refine ⟨i, hi, j, hj', s - 1, by omega, e - 1, by omega, ?_⟩
    have hcond : (decide (s - 1 ≤ e - 1) &&
        (!decide (j = 0) || decide (s - 1 = 0)) &&
        (!decide (j + 1 = (x.allWords.getD i []).length) ||
          decide (e - 1 = (x.allWords.getD (i + 1) []).length))) = true := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · by_cases hj0 : j = 0
        · right; have := hfirst hj0; omega
        · exact Or.inl hj0
      · by_cases hjl : j + 1 = (x.allWords.getD i []).length
        · right
          have h1 := x.word_eq_getD fi.castSucc
          have h2 := x.word_eq_getD fi.succ
          simp only [fi, Fin.val_castSucc] at h1
          simp only [fi, Fin.val_succ] at h2
          have hjl' : j + 1 = (x.word fi.castSucc).length := by rwa [h1]
          have := hlast hjl'
          rw [h2] at this
          omega
        · exact Or.inl hjl
    simp only [hcond, ↓reduceIte, List.mem_singleton]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> omega

/-- Executable adjacency test on vertex tuples matching `charGraph x.word` (`main.tex:277–293`). -/
def quadConflictBool (x : D0LIIInstance) (p q : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  let wi₁ := x.allWords.getD p.1.1 []
  let wi₂ := x.allWords.getD q.1.1 []
  let wn₁ := x.allWords.getD (p.1.1 + 1) []
  let wn₂ := x.allWords.getD (q.1.1 + 1) []
  let sym₁ := wi₁.getD p.1.2 0
  let sym₂ := wi₂.getD q.1.2 0
  let sub₁ := (wn₁.take (p.2.2 - 1)).drop (p.2.1 - 1)
  let sub₂ := (wn₂.take (q.2.2 - 1)).drop (q.2.1 - 1)
  !decide (p = q) &&
    ((decide (p.1.1 = q.1.1) && decide (p.1.2 = q.1.2)) ||
     (decide (sym₁ = sym₂) && !decide (sub₁ = sub₂)) ||
     (decide (p.1.1 = q.1.1) && decide (q.1.2 = p.1.2 + 1) && !decide (p.2.2 = q.2.1)) ||
     (decide (q.1.1 = p.1.1) && decide (p.1.2 = q.1.2 + 1) && !decide (q.2.2 = p.2.1)))

/-- Executable target size `k = ∑_{i=0}^{m-1} |w_i|` computed as the length of the flattened
prefix word list. -/
def targetSizeNat (x : D0LIIInstance) : ℕ :=
  ((List.range x.steps.length).flatMap fun i ↦ x.allWords.getD i []).length

theorem targetSizeNat_eq_targetSize (x : D0LIIInstance) :
    targetSizeNat x = targetSize x.word := by
  have hlen : ∀ n (hn : n ≤ x.steps.length),
      ((List.range n).flatMap fun i ↦ x.allWords.getD i []).length =
        ∑ i : Fin n, (x.word ⟨i.val, by omega⟩).length := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
        ih (by omega), Fin.sum_univ_castSucc]
      congr 1
      simp only [Fin.val_last]
      rw [x.word_eq_getD ⟨n, by omega⟩]
  rw [targetSizeNat, hlen x.steps.length le_rfl, ← card_cliqueIdx_eq_targetSize]
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rfl

/-- The polynomial-time reduction `g : D0LII → IndependentSet` (`main.tex:231, 381–383`):
constructs the encoded characteristic graph `G_θ` with target size `k` when empty-word
propagation holds, and outputs the fixed canonical NO-instance `⟨⟨[], []⟩, 1⟩` otherwise. -/
def d0liiToIndependentSet (x : D0LIIInstance) : IndependentSetInstance :=
  if emptyPropOkBool x then
    let vs := vertexTuples x
    ⟨⟨vs.map quadVertexId,
      vs.flatMap fun p ↦
        (vs.filter fun q ↦ quadConflictBool x p q).map fun q ↦
          (quadVertexId p, quadVertexId q)⟩,
     targetSizeNat x⟩
  else
    ⟨⟨[], []⟩, 1⟩

/-! ### Correctness via graph isomorphism `charGraph x.word ≃g ...induced` -/

private def charVertexToQuad {x : D0LIIInstance} (v : CharVertex x.word) :
    (ℕ × ℕ) × (ℕ × ℕ) :=
  ((v.step.val, v.pos.val), (v.startIdx, v.endIdx))

private theorem charVertexToQuad_mem {x : D0LIIInstance} (v : CharVertex x.word) :
    charVertexToQuad v ∈ vertexTuples x := by
  rw [mem_vertexTuples_iff]
  refine ⟨v.step.isLt, v.pos.isLt, v.hstart_ge, v.hstart_le_end, v.hend_le, v.hfirst, v.hlast⟩

private theorem charVertexToQuad_injective {x : D0LIIInstance} :
    Function.Injective (charVertexToQuad (x := x)) := by
  intro v w h
  rcases Prod.mk.inj h with ⟨h1, h2⟩
  rcases Prod.mk.inj h1 with ⟨hstep, hpos⟩
  rcases Prod.mk.inj h2 with ⟨hstart, hend⟩
  exact CharVertex.ext (Fin.ext hstep) hpos hstart hend

private theorem quadConflictBool_charVertex {x : D0LIIInstance} (v w : CharVertex x.word) :
    quadConflictBool x (charVertexToQuad v) (charVertexToQuad w) = true ↔
      (charGraph x.word).Adj v w := by
  have hsym₁ : (x.allWords.getD v.step.val []).getD v.pos.val 0 = v.symbol := by
    have h := x.word_eq_getD v.step.castSucc
    simp only [Fin.val_castSucc] at h
    rw [← h, List.getD_eq_getElem _ _ v.pos.isLt]
    exact (CharVertex.symbol_eq_of_cliqueIdx_eq
      (CharVertex.cliqueIdx_eq_mk_iff.2 ⟨rfl, rfl⟩)).symm
  have hsym₂ : (x.allWords.getD w.step.val []).getD w.pos.val 0 = w.symbol := by
    have h := x.word_eq_getD w.step.castSucc
    simp only [Fin.val_castSucc] at h
    rw [← h, List.getD_eq_getElem _ _ w.pos.isLt]
    exact (CharVertex.symbol_eq_of_cliqueIdx_eq
      (CharVertex.cliqueIdx_eq_mk_iff.2 ⟨rfl, rfl⟩)).symm
  have hsub₁ : ((x.allWords.getD (v.step.val + 1) []).take (v.endIdx - 1)).drop
      (v.startIdx - 1) = v.substring := by
    have hsucc : x.allWords.getD (v.step.val + 1) [] = x.word v.step.succ := by
      have h := x.word_eq_getD v.step.succ
      simp only [Fin.val_succ] at h
      exact h.symm
    rw [hsucc, CharVertex.substring_eq_slice,
      slice_eq_take_drop _ v.hstart_ge v.hstart_le_end]
  have hsub₂ : ((x.allWords.getD (w.step.val + 1) []).take (w.endIdx - 1)).drop
      (w.startIdx - 1) = w.substring := by
    have hsucc : x.allWords.getD (w.step.val + 1) [] = x.word w.step.succ := by
      have h := x.word_eq_getD w.step.succ
      simp only [Fin.val_succ] at h
      exact h.symm
    rw [hsucc, CharVertex.substring_eq_slice,
      slice_eq_take_drop _ w.hstart_ge w.hstart_le_end]
  rw [charGraph_adj_iff]
  unfold quadConflictBool
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  rw [charVertexToQuad_injective.eq_iff]
  dsimp only [charVertexToQuad]
  rw [hsym₁, hsym₂, hsub₁, hsub₂]
  have hcl_iff : (v.step.val = w.step.val ∧ v.pos.val = w.pos.val) ↔
      v.cliqueIdx = w.cliqueIdx := by
    rw [CharVertex.cliqueIdx_eq_iff, Fin.ext_iff]
  have hstep_iff : v.step.val = w.step.val ↔ v.step = w.step := Fin.ext_iff.symm
  have hstep_iff' : w.step.val = v.step.val ↔ w.step = v.step := Fin.ext_iff.symm
  rw [hcl_iff, hstep_iff, hstep_iff']
  tauto

/-- When empty-word propagation holds, the abstract characteristic graph `charGraph x.word` is
graph-isomorphic to the encoded graph `(d0liiToIndependentSet x).graph.induced`. -/
def charGraphIsoEncoded {x : D0LIIInstance} (hok : emptyPropOkBool x = true) :
    charGraph x.word ≃g (d0liiToIndependentSet x).graph.induced where
  toFun v :=
    ⟨quadVertexId (charVertexToQuad v), by
      simp only [d0liiToIndependentSet, hok, ↓reduceIte, List.mem_map]
      exact ⟨charVertexToQuad v, charVertexToQuad_mem v, rfl⟩⟩
  invFun u := by
    have hu : u.val ∈ (vertexTuples x).map quadVertexId := by
      simpa only [d0liiToIndependentSet, hok, ↓reduceIte] using u.property
    have hex : ∃ q ∈ vertexTuples x, quadVertexId q = u.val := List.mem_map.1 hu
    let q := ((Nat.unpair (Nat.unpair u.val).1), (Nat.unpair (Nat.unpair u.val).2))
    have hq_mem : q ∈ vertexTuples x := by
      rcases hex with ⟨⟨⟨i, j⟩, ⟨s, e⟩⟩, hmem, hId⟩
      have hqeq : q = ((i, j), (s, e)) := by
        simp only [q, ← hId, quadVertexId, Nat.unpair_pair]
      rwa [hqeq]
    have hspec := (mem_vertexTuples_iff x q).1 hq_mem
    exact
      { step := ⟨q.1.1, hspec.1⟩
        pos := ⟨q.1.2, hspec.2.1⟩
        startIdx := q.2.1
        endIdx := q.2.2
        hstart_ge := hspec.2.2.1
        hstart_le_end := hspec.2.2.2.1
        hend_le := hspec.2.2.2.2.1
        hfirst := hspec.2.2.2.2.2.1
        hlast := hspec.2.2.2.2.2.2 }
  left_inv v := by
    apply CharVertex.ext
    · exact Fin.ext (by simp [quadVertexId, charVertexToQuad, Nat.unpair_pair])
    · simp [quadVertexId, charVertexToQuad, Nat.unpair_pair]
    · simp [quadVertexId, charVertexToQuad, Nat.unpair_pair]
    · simp [quadVertexId, charVertexToQuad, Nat.unpair_pair]
  right_inv u := by
    apply Subtype.ext
    dsimp only [charVertexToQuad, quadVertexId]
    simp [Nat.pair_unpair]
  map_rel_iff' := by
    intro v w
    simp only [Graph.induced_adj, Graph.toSimpleGraph_adj, d0liiToIndependentSet, hok, ↓reduceIte,
      List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨p, hp, q, ⟨hq, hconf⟩, h1, h2⟩ | ⟨p, hp, q, ⟨hq, hconf⟩, h1, h2⟩⟩
      · have hp' : p = charVertexToQuad v := quadVertexId_injective h1
        have hq' : q = charVertexToQuad w := quadVertexId_injective h2
        rw [hp', hq'] at hconf
        exact (quadConflictBool_charVertex v w).1 hconf
      · have hp' : p = charVertexToQuad w := quadVertexId_injective h1
        have hq' : q = charVertexToQuad v := quadVertexId_injective h2
        rw [hp', hq'] at hconf
        exact ((quadConflictBool_charVertex w v).1 hconf).symm
    · intro hadj
      refine ⟨fun hEq ↦ hadj.ne (charVertexToQuad_injective (quadVertexId_injective hEq)),
        Or.inl ⟨charVertexToQuad v, charVertexToQuad_mem v, charVertexToQuad w,
          ⟨charVertexToQuad_mem w, (quadConflictBool_charVertex v w).2 hadj⟩, rfl, rfl⟩⟩

/-- **Correctness of the D0LII-to-MIS reduction**: `d0liiToIndependentSet x ∈ IndependentSet`
if and only if `x ∈ D0LII`. -/
theorem d0liiToIndependentSet_mem_iff (x : D0LIIInstance) :
    d0liiToIndependentSet x ∈ IndependentSet ↔ x ∈ D0LII := by
  by_cases hok : emptyPropOkBool x = true
  · have hEmpty := (emptyPropOkBool_eq_true_iff x).1 hok
    have hiso := charGraphIsoEncoded hok
    have hm : (d0liiToIndependentSet x).m = targetSize x.word := by
      simp only [d0liiToIndependentSet, hok, ↓reduceIte, targetSizeNat_eq_targetSize]
    rw [mem_D0LII_iff, exists_d0lRule_compatible_iff_exists_mis hEmpty]
    constructor
    · rintro ⟨S, hS⟩
      let I : Finset (CharVertex x.word) := S.map hiso.symm.toEquiv.toEmbedding
      have hI_indep : (charGraph x.word).IsIndepSet (I : Set (CharVertex x.word)) := by
        intro u hu w hw hne hadj
        rw [Finset.mem_coe, Finset.mem_map] at hu hw
        obtain ⟨u', hu', rfl⟩ := hu
        obtain ⟨w', hw', rfl⟩ := hw
        have hne' : u' ≠ w' := fun h ↦ hne (congrArg hiso.symm h)
        have hadj' : (d0liiToIndependentSet x).graph.induced.Adj u' w' :=
          hiso.symm.map_rel_iff.1 hadj
        exact hS.isIndepSet hu' hw' hne' hadj'
      have hI_card : I.card = targetSize x.word := by
        rw [Finset.card_map, hS.card_eq, hm]
      exact ⟨I, isMaximumIndepSet_of_card_eq_targetSize hI_indep hI_card, hI_card⟩
    · rintro ⟨I, hImis, hcard⟩
      let S : Finset { v // v ∈ (d0liiToIndependentSet x).graph.vertices } :=
        I.map hiso.toEquiv.toEmbedding
      refine ⟨S, ⟨?_, ?_⟩⟩
      · intro u hu w hw hne hadj
        rw [Finset.mem_coe, Finset.mem_map] at hu hw
        obtain ⟨u', hu', rfl⟩ := hu
        obtain ⟨w', hw', rfl⟩ := hw
        have hne' : u' ≠ w' := fun h ↦ hne (congrArg hiso h)
        exact hImis.isIndepSet hu' hw' hne' (hiso.map_rel_iff.1 hadj)
      · rw [Finset.card_map, hcard, hm]
  · have hok_f : emptyPropOkBool x = false := Bool.eq_false_iff.2 hok
    have hnot_mis : d0liiToIndependentSet x ∉ IndependentSet := by
      simp only [d0liiToIndependentSet, hok_f, Bool.false_eq_true, ↓reduceIte,
        mem_IndependentSet_iff_mk]
      rintro ⟨S, hSV, hS⟩
      have hemp : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        exact List.not_mem_nil (hSV v hv)
      have hcard := hS.card_eq
      simp [hemp] at hcard
    have hnot_d0l : x ∉ D0LII := by
      rintro ⟨G, hG⟩
      have hEmpty : ∀ i : Fin x.steps.length, x.word i.castSucc = [] → x.word i.succ = [] :=
        fun i hi ↦ by rw [hG.step i, hi]; rfl
      exact hok ((emptyPropOkBool_eq_true_iff x).2 hEmpty)
    exact iff_of_false hnot_mis hnot_d0l

/-- **Rule extraction from an encoded MIS (`main.tex:382`)**: given any size-`k` independent set
`S : Finset ℕ` of declared vertices of `(d0liiToIndependentSet x).graph`, decoding `S` via the
graph isomorphism yields a partial D0L-system compatible with `x.word`. -/
theorem extractD0L_of_encoded_mis {x : D0LIIInstance} {S : Finset ℕ}
    (hSV : ∀ v ∈ S, v ∈ (d0liiToIndependentSet x).graph.vertices)
    (hS : (d0liiToIndependentSet x).graph.toSimpleGraph.IsNIndepSet
      (d0liiToIndependentSet x).m S) :
    ∃ G : LSystem ℕ, G.IsPartialD0L ∧ G.IsCompatible x.word := by
  have hmem : d0liiToIndependentSet x ∈ IndependentSet :=
    mem_IndependentSet_iff.2 ⟨S, hSV, hS⟩
  have hok : emptyPropOkBool x = true := by
    by_contra hnot
    have hnot_f : emptyPropOkBool x = false := Bool.eq_false_iff.2 hnot
    have : d0liiToIndependentSet x ∉ IndependentSet := by
      simp only [d0liiToIndependentSet, hnot_f, Bool.false_eq_true, ↓reduceIte,
        mem_IndependentSet_iff_mk]
      rintro ⟨T, hTV, hT⟩
      have hemp : T = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun v hv ↦
        List.not_mem_nil (hTV v hv)
      have hcard := hT.card_eq
      simp [hemp] at hcard
    exact this hmem
  have hEmpty := (emptyPropOkBool_eq_true_iff x).1 hok
  have hiso := charGraphIsoEncoded hok
  let S' : Finset { v // v ∈ (d0liiToIndependentSet x).graph.vertices } :=
    S.subtype (· ∈ (d0liiToIndependentSet x).graph.vertices)
  have hmap : S'.map (.subtype _) = S :=
    (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hSV)
  let I : Finset (CharVertex x.word) := S'.map hiso.symm.toEquiv.toEmbedding
  have hI_indep : (charGraph x.word).IsIndepSet (I : Set (CharVertex x.word)) := by
    intro u hu w hw hne hadj
    rw [Finset.mem_coe, Finset.mem_map] at hu hw
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨w', hw', rfl⟩ := hw
    have huS : u'.val ∈ S := (Finset.mem_subtype.1 hu')
    have hwS : w'.val ∈ S := (Finset.mem_subtype.1 hw')
    have hne' : u'.val ≠ w'.val := fun h ↦ hne (congrArg hiso.symm (Subtype.ext h))
    have hadj' : (d0liiToIndependentSet x).graph.toSimpleGraph.Adj u'.val w'.val := by
      have := hiso.symm.map_rel_iff.1 hadj
      simpa [Graph.induced_adj] using this
    exact hS.isIndepSet huS hwS hne' hadj'
  have hI_card : I.card = targetSize x.word := by
    have hm : (d0liiToIndependentSet x).m = targetSize x.word := by
      simp only [d0liiToIndependentSet, hok, ↓reduceIte, targetSizeNat_eq_targetSize]
    rw [Finset.card_map, ← Finset.card_map (.subtype _), hmap, hS.card_eq, hm]
  have hcomp := extractedPartialD0L_compatible hEmpty hI_indep hI_card
  exact ⟨extractedPartialLSystem x.word I, hcomp.1, hcomp.2.2⟩

/-! ### Multi-tape Turing-machine polynomial-time computability -/

private abbrev encQuad : ((ℕ × ℕ) × (ℕ × ℕ)) ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encUnary encUnary)

private theorem computableInPolyTime_allWords :
    ComputableInPolyTime D0LIIInstance.allWords encD0LIIInstance (encList (encList encNat)) := by
  have hax := encD0LIIInstance_axiomWord_polyTime
  have hst := encD0LIIInstance_steps_polyTime
  exact (cons (encList encNat)).comp (hax.prod hst)

private theorem computableInPolyTime_quadVertexId :
    ComputableInPolyTime quadVertexId encQuad encNat := by
  unfold quadVertexId
  exact unary_to_binary.comp (by fun_prop)

private theorem computableInPolyTime_emptyPropOkBool :
    ComputableInPolyTime emptyPropOkBool encD0LIIInstance encBool := by
  have hall := computableInPolyTime_allWords
  have hst := encD0LIIInstance_steps_polyTime
  unfold emptyPropOkBool
  fun_prop

private theorem computableInPolyTime_targetSizeNat :
    ComputableInPolyTime targetSizeNat encD0LIIInstance encNat := by
  have hall := computableInPolyTime_allWords
  have hst := encD0LIIInstance_steps_polyTime
  have hunary : ComputableInPolyTime targetSizeNat encD0LIIInstance encUnary := by
    unfold targetSizeNat
    fun_prop
  exact unary_to_binary.comp hunary

private theorem computableInPolyTime_vertexTuples :
    ComputableInPolyTime vertexTuples encD0LIIInstance (encList encQuad) := by
  have hall := computableInPolyTime_allWords
  have hst := encD0LIIInstance_steps_polyTime
  unfold vertexTuples
  fun_prop

private theorem computableInPolyTime_quadConflictBool :
    ComputableInPolyTime
      (fun p : (D0LIIInstance × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) ↦
        quadConflictBool p.1.1 p.1.2 p.2)
      (encPair (encPair encD0LIIInstance encQuad) encQuad) encBool := by
  have hall := computableInPolyTime_allWords
  unfold quadConflictBool
  fun_prop

/-- The characteristic-graph reduction `d0liiToIndependentSet` is computable in polynomial time
on multi-tape Turing machines (`main.tex:231, 381–383`). -/
theorem computableInPolyTime_d0liiToIndependentSet :
    ComputableInPolyTime d0liiToIndependentSet encD0LIIInstance encIndependentSetInstance := by
  have hok := computableInPolyTime_emptyPropOkBool
  have hvs := computableInPolyTime_vertexTuples
  have hid := computableInPolyTime_quadVertexId
  have hconf := computableInPolyTime_quadConflictBool
  have htar := computableInPolyTime_targetSizeNat
  have hverts : ComputableInPolyTime (fun x : D0LIIInstance ↦ (vertexTuples x).map quadVertexId)
      encD0LIIInstance (encList encNat) :=
    mapWithInput hvs (hid.comp (snd encD0LIIInstance encQuad))
  have hfilt : ComputableInPolyTime
      (fun p : D0LIIInstance × ((ℕ × ℕ) × (ℕ × ℕ)) ↦
        (vertexTuples p.1).filter fun q ↦ quadConflictBool p.1 p.2 q)
      (encPair encD0LIIInstance encQuad) (encList encQuad) :=
    filterWithInput (hvs.comp (fst encD0LIIInstance encQuad)) hconf
  have hedg_row : ComputableInPolyTime
      (fun p : D0LIIInstance × ((ℕ × ℕ) × (ℕ × ℕ)) ↦
        ((vertexTuples p.1).filter fun q ↦ quadConflictBool p.1 p.2 q).map fun q ↦
          (quadVertexId p.2, quadVertexId q))
      (encPair encD0LIIInstance encQuad) (encList (encPair encNat encNat)) :=
    mapWithInput hfilt
      ((hid.comp ((snd encD0LIIInstance encQuad).comp
          (fst (encPair encD0LIIInstance encQuad) encQuad))).prod
        (hid.comp (snd (encPair encD0LIIInstance encQuad) encQuad)))
  have hedges : ComputableInPolyTime
      (fun x : D0LIIInstance ↦
        (vertexTuples x).flatMap fun p ↦
          ((vertexTuples x).filter fun q ↦ quadConflictBool x p q).map fun q ↦
            (quadVertexId p, quadVertexId q))
      encD0LIIInstance (encList (encPair encNat encNat)) :=
    flatMapWithInput hvs hedg_row
  have hgraph : ComputableInPolyTime
      (fun x : D0LIIInstance ↦
        Graph.mk ((vertexTuples x).map quadVertexId)
          ((vertexTuples x).flatMap fun p ↦
            ((vertexTuples x).filter fun q ↦ quadConflictBool x p q).map fun q ↦
              (quadVertexId p, quadVertexId q)))
      encD0LIIInstance encGraph :=
    encGraph_mk_polyTime hverts hedges
  have hinst : ComputableInPolyTime
      (fun x : D0LIIInstance ↦
        IndependentSetInstance.mk
          (Graph.mk ((vertexTuples x).map quadVertexId)
            ((vertexTuples x).flatMap fun p ↦
              ((vertexTuples x).filter fun q ↦ quadConflictBool x p q).map fun q ↦
                (quadVertexId p, quadVertexId q)))
          (targetSizeNat x))
      encD0LIIInstance encIndependentSetInstance :=
    encIndependentSetInstance_mk_polyTime hgraph htar
  exact hok.ite hinst (const (⟨⟨[], []⟩, 1⟩ : IndependentSetInstance))

/-! ### Corollary 3.3 (`MIS-encoding-cor-2`) and Figure 1 (`fig:dlip-mis-sat`) -/

/-- **Corollary 3.3 (`MIS-encoding-cor-2`, part 1, `main.tex:381–383`)**: D0LII reduces in
polynomial time to `IndependentSet` via the characteristic-graph encoding
`d0liiToIndependentSet`. -/
theorem polyTimeReducible_d0lii_independentSet :
    PolyTimeReducible encD0LIIInstance encIndependentSetInstance D0LII IndependentSet :=
  ⟨d0liiToIndependentSet, computableInPolyTime_d0liiToIndependentSet,
    fun x ↦ (d0liiToIndependentSet_mem_iff x).symm⟩

/-- **Figure 1 (`fig:dlip-mis-sat`, `main.tex:231, 234–249`)**: `IndependentSet` reduces in
polynomial time to `SAT` (from `IndependentSet ∈ NP` and the Cook–Levin theorem). -/
theorem polyTimeReducible_independentSet_sat :
    PolyTimeReducible encIndependentSetInstance encCNF IndependentSet SAT :=
  CookLevin.SAT_npHard encIndependentSetInstance IndependentSet IndependentSet.mem_NP

/-- **Corollary 3.3 (`MIS-encoding-cor-2`, part 2, `main.tex:381–383`)**: composing the
characteristic-graph reduction `g : D0LII → MIS` with `f : MIS → SAT` yields a polynomial-time
reduction `f ∘ g : D0LII → SAT`. -/
theorem polyTimeReducible_d0lii_sat :
    PolyTimeReducible encD0LIIInstance encCNF D0LII SAT :=
  polyTimeReducible_d0lii_independentSet.trans polyTimeReducible_independentSet_sat

/-! ### Positive and negative instances of `D0LII` -/

/-- Positive and negative ground witnesses for `D0LII` and `d0liiToIndependentSet`:
the Fibonacci trace `([0], [0, 1], [0, 1, 0])` lies in `D0LII` (and maps into `IndependentSet`),
while `([0, 0], [1])` does not lie in `D0LII` (and maps outside `IndependentSet`). -/
theorem d0lii_reduction_witness :
    let xPos : D0LIIInstance := ⟨[0], [[0, 1], [0, 1, 0]]⟩
    let xNeg : D0LIIInstance := ⟨[0, 0], [[1]]⟩
    (xPos ∈ D0LII ∧ d0liiToIndependentSet xPos ∈ IndependentSet) ∧
      (xNeg ∉ D0LII ∧ d0liiToIndependentSet xNeg ∉ IndependentSet) := by
  let xPos : D0LIIInstance := ⟨[0], [[0, 1], [0, 1, 0]]⟩
  let xNeg : D0LIIInstance := ⟨[0, 0], [[1]]⟩
  have hPos : xPos ∈ D0LII := by
    refine ⟨⟨[0], fun n ↦ if n = 0 then [0, 1] else [0]⟩, (D0LRule.isCompatible_iff _ _).2
      ⟨rfl, fun i ↦ ?_⟩⟩
    fin_cases i <;> rfl
  have hNeg : xNeg ∉ D0LII := by
    rintro ⟨G, hG⟩
    have h0 := hG.step 0
    have hlen := congrArg List.length h0
    simp only [xNeg, D0LIIInstance.word, D0LIIInstance.allWords, Fin.val_succ, Fin.val_zero,
      Fin.val_castSucc, List.getElem_cons_succ, List.getElem_cons_zero, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_cons, List.length_nil,
      List.length_append] at hlen
    omega
  exact ⟨⟨hPos, (d0liiToIndependentSet_mem_iff xPos).2 hPos⟩,
    ⟨hNeg, fun h ↦ hNeg ((d0liiToIndependentSet_mem_iff xNeg).1 h)⟩⟩

attribute [nolint defsWithUnderscore]
  instDecidableEqD0LIIInstance instDecidableEqD0LIIInstance.decEq instReprD0LIIInstance
  instReprD0LIIInstance.repr instInhabitedD0LIIInstance instInhabitedD0LIIInstance.default
  encD0LIIInstance D0LIIInstance.axiomWord D0LIIInstance.steps D0LIIInstance.allWords
  D0LIIInstance.word D0LII quadVertexId emptyPropOkBool vertexTuples quadConflictBool
  targetSizeNat d0liiToIndependentSet charGraphIsoEncoded

end Papers.arxiv_2411_19906
