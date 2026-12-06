module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlei Liu, "An NP-hard generalization of
   Nim", arXiv:2408.13834 (v1), https://arxiv.org/abs/2408.13834v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2408_13834.OccupationGame

import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size

/-!
# General Succinct Representation of Occupation Games

This module defines a general succinct representation `SuccinctOccupationGame` for arbitrary
finite occupation games $(X, S, O)$ and positions $A \subseteq X$ (`arXiv:2408.13834v1`,
Definitions 1.1–1.2 and Theorem 1.7), together with its canonical binary encoding
`encSuccinctOccupationGame` and its decision language `succinctOccupationGameTruthLanguage`.

## Mathematical rationale for succinctness

In Section 2 (Definition 2.1) of `arXiv:2408.13834v1`, the occupation game associated with a
Subset Sum instance $(t_1, \dots, t_n, t)$ has ground set cardinality
$|X| = 3n - 1 + 2nt + \sum_{i=1}^n t_i$, which is exponential in the binary input length of
$(t_1, \dots, t_n, t)$, and exponentially/doubly-exponentially many admissible states $S$ and moves
$O$. Consequently, Theorem 1.7 holds under a **succinct** representation of $(X, S, O, A)$ rather
than an explicit listing of $X$, $S$, and $O$.

## Representation and universality

A `SuccinctOccupationGame` specifies:
- `numBits : ℕ` (unary-encoded input width) and `numElems : ℕ` (binary-encoded cardinality
  $|X| = \mathrm{numElems} \le 2^{\mathrm{numBits}}$), identifying
  $X = \mathrm{Fin}\, \mathrm{numElems}$;
- `position`: a De Morgan Boolean circuit on `numBits` inputs deciding membership $x \in A$;
- `states` and `moves` (`SuccinctSetFamily`): De Morgan Boolean circuits combining atomic
  cardinality comparisons `CardAtom` of the form
  $|B \cap R_1| + c_1 \le |B \cap R_2| + c_2$, where $R_1, R_2 \subseteq X$ are defined by
  De Morgan Boolean circuits on `numBits` inputs.

Every finite occupation game $(G, A)$ on `Fin N` is faithfully represented by a well-formed
`SuccinctOccupationGame` (`toSuccinctOccupationGame`, `toSuccinctOccupationGame_eq`).

## Main declarations

- `Papers.arxiv_2408_13834.CardAtom`, `Papers.arxiv_2408_13834.encCardAtom`
- `Papers.arxiv_2408_13834.SuccinctSetFamily`, `Papers.arxiv_2408_13834.encSuccinctSetFamily`
- `Papers.arxiv_2408_13834.SuccinctOccupationGame`,
  `Papers.arxiv_2408_13834.encSuccinctOccupationGame`
- `Papers.arxiv_2408_13834.SuccinctOccupationGame.WellFormed`,
  `Papers.arxiv_2408_13834.SuccinctOccupationGame.positionSet`,
  `Papers.arxiv_2408_13834.SuccinctOccupationGame.toOccupationGame`,
  `Papers.arxiv_2408_13834.succinctOccupationGameTruthLanguage`
- `Papers.arxiv_2408_13834.toSuccinctOccupationGame`,
  `Papers.arxiv_2408_13834.toSuccinctOccupationGame_wellFormed`,
  `Papers.arxiv_2408_13834.toSuccinctOccupationGame_eq`
-/

public section

namespace Papers.arxiv_2408_13834

open Cslib.Circuits Turing.MultiTapeTM

/-! ### 1. Equivariance of `OccupationGame.truth` under equivalences -/

section EquivTruth

/-- `OccupationGame.truth` is invariant under bijections preserving `states` and `moves`. -/
theorem OccupationGame.truth_map_equiv {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (G₁ : OccupationGame X) (G₂ : OccupationGame Y)
    (hS : ∀ A : Finset X, A ∈ G₁.states ↔ A.map e.toEmbedding ∈ G₂.states)
    (hO : ∀ σ : Finset X, σ ∈ G₁.moves ↔ σ.map e.toEmbedding ∈ G₂.moves)
    (A : Finset X) :
    G₂.truth (A.map e.toEmbedding) = G₁.truth A := by
  have hcard : ∀ (m : ℕ) (B : Finset X), B.card ≤ m →
      G₂.truth (B.map e.toEmbedding) = G₁.truth B := by
    intro m
    induction m with
    | zero =>
      intro B hB
      have hBe : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB)
      subst hBe
      simp
    | succ m ih =>
      intro B hB
      have hadm : ∀ σ : Finset X,
          σ ∈ G₁.admissible B ↔
            σ.map e.toEmbedding ∈ G₂.admissible (B.map e.toEmbedding) := by
        intro σ
        simp only [OccupationGame.mem_admissible_iff, hO σ]
        constructor
        · rintro ⟨hm, hsub, hs⟩
          refine ⟨hm, Finset.map_subset_map.mpr hsub, ?_⟩
          have hs' := (hS (B \ σ)).mp hs
          rwa [Finset.map_sdiff] at hs'
        · rintro ⟨hm, hsub, hs⟩
          refine ⟨hm, Finset.map_subset_map.mp hsub, ?_⟩
          rw [← Finset.map_sdiff] at hs
          exact (hS (B \ σ)).mpr hs
      have hiff : G₂.truth (B.map e.toEmbedding) = 1 ↔ G₁.truth B = 1 := by
        rw [OccupationGame.truth_eq_one_iff, OccupationGame.truth_eq_one_iff]
        constructor
        · rintro ⟨τ, hτ, htr⟩
          let σ : Finset X := τ.map e.symm.toEmbedding
          have hmap : σ.map e.toEmbedding = τ := by
            ext y
            simp [σ]
          have hσ : σ ∈ G₁.admissible B := (hadm σ).mpr (hmap ▸ hτ)
          have hlt : (B \ σ).card ≤ m := by
            have := G₁.card_sdiff_lt_of_mem_admissible hσ
            omega
          refine ⟨σ, hσ, ?_⟩
          rw [← ih (B \ σ) hlt, Finset.map_sdiff, hmap]
          exact htr
        · rintro ⟨σ, hσ, htr⟩
          have hlt : (B \ σ).card ≤ m := by
            have := G₁.card_sdiff_lt_of_mem_admissible hσ
            omega
          refine ⟨σ.map e.toEmbedding, (hadm σ).mp hσ, ?_⟩
          rw [← Finset.map_sdiff, ih (B \ σ) hlt]
          exact htr
      rcases G₁.truth_eq_zero_or_one B with h1 | h1 <;>
        rcases G₂.truth_eq_zero_or_one (B.map e.toEmbedding) with h2 | h2
      · rw [h1, h2]
      · exact absurd (hiff.mp h2) (by omega)
      · exact absurd (hiff.mpr h1) (by omega)
      · rw [h1, h2]
  exact hcard A.card A le_rfl

end EquivTruth

/-! ### 2. Succinct Occupation Games and Canonical Binary Encoding -/

section SuccinctDefs

/-- An atomic cardinality comparison on subsets $B \subseteq X$:
$|B \cap R_1| + c_1 \le |B \cap R_2| + c_2$, where $R_1, R_2 \subseteq X$ are specified by
De Morgan Boolean circuits `left` and `right` on `numBits` inputs. -/
@[ext]
structure CardAtom where
  /-- Circuit defining the left region $R_1 \subseteq X$. -/
  left : Σ m, Circuit Boolean.signature m 1
  /-- Circuit defining the right region $R_2 \subseteq X$. -/
  right : Σ m, Circuit Boolean.signature m 1
  /-- Additive natural-number offset $c_1$ on the left-hand side. -/
  lhsConst : ℕ
  /-- Additive natural-number offset $c_2$ on the right-hand side. -/
  rhsConst : ℕ

/-- Canonical binary encoding of `CardAtom`. -/
enc_structure encCardAtom : CardAtom where
  left : (Boolean.encCircuit 1),
  right : (Boolean.encCircuit 1),
  lhsConst : encNat,
  rhsConst : encNat

/-- A succinct predicate defining a family of subsets of $X$: a list of `m` atomic cardinality
comparisons `atoms` combined by a De Morgan Boolean circuit `formula` on `m` input wires. -/
@[ext]
structure SuccinctSetFamily where
  /-- List of atomic cardinality comparisons evaluated on the candidate subset $B \subseteq X$. -/
  atoms : List CardAtom
  /-- De Morgan Boolean circuit combining the Boolean outcomes of `atoms`. -/
  formula : Σ m, Circuit Boolean.signature m 1

/-- Canonical binary encoding of `SuccinctSetFamily`. -/
enc_structure encSuccinctSetFamily : SuccinctSetFamily where
  atoms : (encList encCardAtom),
  formula : (Boolean.encCircuit 1)

/-- A general succinct representation of an occupation game $(X, S, O)$ and initial position
$A \subseteq X$:
- `X = Fin numElems` with elements indexed in `numBits` bits (`numElems ≤ 2 ^ numBits`);
- `position` is a De Morgan Boolean circuit on `numBits` inputs specifying $A \subseteq X$;
- `states` is a succinct set-family predicate specifying $S \subseteq \mathcal{P}(X)$;
- `moves` is a succinct set-family predicate specifying $O \subseteq \mathcal{P}(X) \setminus
  \{\emptyset\}$. -/
@[ext]
structure SuccinctOccupationGame where
  /-- Bit-width for element indices ($|X| \le 2^{\mathrm{numBits}}$). -/
  numBits : ℕ
  /-- Cardinality $|X|$ of the ground set $X = \mathrm{Fin}\, \mathrm{numElems}$. -/
  numElems : ℕ
  /-- De Morgan Boolean circuit specifying the position $A \subseteq X$. -/
  position : Σ m, Circuit Boolean.signature m 1
  /-- Succinct set-family predicate specifying the admissible state collection $S$. -/
  states : SuccinctSetFamily
  /-- Succinct set-family predicate specifying the move collection $O$. -/
  moves : SuccinctSetFamily

/-- Canonical binary encoding of `SuccinctOccupationGame`. -/
enc_structure encSuccinctOccupationGame : SuccinctOccupationGame where
  numBits : encUnary,
  numElems : encNat,
  position : (Boolean.encCircuit 1),
  states : encSuccinctSetFamily,
  moves : encSuccinctSetFamily

/-- Evaluate a single-output De Morgan Boolean circuit `c` on the LSB-first binary digits of
`x : ℕ`. -/
@[expose]
def evalCircuitOnNat (c : Σ m, Circuit Boolean.signature m 1) (x : ℕ) : Bool :=
  c.2.eval Boolean.interpretation (fun j : Fin c.1 ↦ x.testBit j.1) 0

/-- The subset of `Fin numElems` recognized by a De Morgan Boolean circuit `c`. -/
def regionFinset (numElems : ℕ) (c : Σ m, Circuit Boolean.signature m 1) :
    Finset (Fin numElems) :=
  Finset.univ.filter fun x ↦ evalCircuitOnNat c x.val

@[simp]
theorem mem_regionFinset_iff {numElems : ℕ} {c : Σ m, Circuit Boolean.signature m 1}
    {x : Fin numElems} :
    x ∈ regionFinset numElems c ↔ evalCircuitOnNat c x.val = true := by
  simp [regionFinset]

/-- Well-formedness of an atomic cardinality comparison for bit-width `numBits`. -/
def CardAtom.WellFormed (numBits : ℕ) (a : CardAtom) : Prop :=
  a.left.1 = numBits ∧ a.right.1 = numBits

/-- Characterization of `CardAtom.WellFormed`. -/
theorem CardAtom.wellFormed_iff {numBits : ℕ} {a : CardAtom} :
    a.WellFormed numBits ↔ a.left.1 = numBits ∧ a.right.1 = numBits := .rfl

/-- Evaluate an atomic cardinality comparison `|B ∩ R₁| + c₁ ≤ |B ∩ R₂| + c₂` on
`B : Finset (Fin numElems)`. -/
def CardAtom.eval (numElems : ℕ) (a : CardAtom) (B : Finset (Fin numElems)) : Bool :=
  decide ((B ∩ regionFinset numElems a.left).card + a.lhsConst ≤
    (B ∩ regionFinset numElems a.right).card + a.rhsConst)

@[simp]
theorem CardAtom.eval_eq_true_iff {numElems : ℕ} {a : CardAtom} {B : Finset (Fin numElems)} :
    a.eval numElems B = true ↔
      (B ∩ regionFinset numElems a.left).card + a.lhsConst ≤
        (B ∩ regionFinset numElems a.right).card + a.rhsConst := by
  simp [CardAtom.eval]

/-- Well-formedness of a `SuccinctSetFamily` for bit-width `numBits`. -/
def SuccinctSetFamily.WellFormed (numBits : ℕ) (F : SuccinctSetFamily) : Prop :=
  (∀ a ∈ F.atoms, a.WellFormed numBits) ∧ F.formula.1 = F.atoms.length

/-- Characterization of `SuccinctSetFamily.WellFormed`. -/
theorem SuccinctSetFamily.wellFormed_iff {numBits : ℕ} {F : SuccinctSetFamily} :
    F.WellFormed numBits ↔ (∀ a ∈ F.atoms, a.WellFormed numBits) ∧ F.formula.1 = F.atoms.length :=
  .rfl

/-- Evaluate a `SuccinctSetFamily` on a candidate subset `B : Finset (Fin numElems)`. -/
def SuccinctSetFamily.eval (numElems : ℕ) (F : SuccinctSetFamily)
    (B : Finset (Fin numElems)) : Bool :=
  F.formula.2.eval Boolean.interpretation
    (fun j : Fin F.formula.1 ↦
      if h : j.1 < F.atoms.length then (F.atoms[j.1]'h).eval numElems B else false) 0

/-- Definitional characterization of `SuccinctSetFamily.eval`. -/
theorem SuccinctSetFamily.eval_def {numElems : ℕ} {F : SuccinctSetFamily}
    {B : Finset (Fin numElems)} :
    F.eval numElems B =
      F.formula.2.eval Boolean.interpretation
        (fun j : Fin F.formula.1 ↦
          if h : j.1 < F.atoms.length then (F.atoms[j.1]'h).eval numElems B else false) 0 := by
  unfold SuccinctSetFamily.eval; rfl

namespace SuccinctOccupationGame

/-- Well-formedness of a `SuccinctOccupationGame`: `numElems ≤ 2 ^ numBits`, every element-level
circuit takes `numBits` inputs, and each set-family formula matches the length of its `atoms`. -/
def WellFormed (g : SuccinctOccupationGame) : Prop :=
  g.numElems ≤ 2 ^ g.numBits ∧
    g.position.1 = g.numBits ∧
    g.states.WellFormed g.numBits ∧
    g.moves.WellFormed g.numBits

/-- Characterization of `SuccinctOccupationGame.WellFormed`. -/
theorem wellFormed_iff {g : SuccinctOccupationGame} :
    g.WellFormed ↔
      g.numElems ≤ 2 ^ g.numBits ∧
        g.position.1 = g.numBits ∧
        g.states.WellFormed g.numBits ∧
        g.moves.WellFormed g.numBits := .rfl

/-- The initial position $A \subseteq X$ decoded from `g.position`. -/
def positionSet (g : SuccinctOccupationGame) : Finset (Fin g.numElems) :=
  regionFinset g.numElems g.position

/-- Definitional characterization of `SuccinctOccupationGame.positionSet`. -/
theorem positionSet_def (g : SuccinctOccupationGame) :
    g.positionSet = regionFinset g.numElems g.position := by
  unfold SuccinctOccupationGame.positionSet; rfl

/-- The occupation game $(X, S, O)$ on `Fin g.numElems` decoded from `g`. -/
def toOccupationGame (g : SuccinctOccupationGame) : OccupationGame (Fin g.numElems) where
  states := {B : Finset (Fin g.numElems) | g.states.eval g.numElems B = true}
  moves := {σ : Finset (Fin g.numElems) | σ.Nonempty ∧ g.moves.eval g.numElems σ = true}
  nonempty_of_mem_moves := fun _ h ↦ h.1

@[simp]
theorem mem_toOccupationGame_states_iff (g : SuccinctOccupationGame)
    (B : Finset (Fin g.numElems)) :
    B ∈ g.toOccupationGame.states ↔ g.states.eval g.numElems B = true := by rfl

@[simp]
theorem mem_toOccupationGame_moves_iff (g : SuccinctOccupationGame)
    (σ : Finset (Fin g.numElems)) :
    σ ∈ g.toOccupationGame.moves ↔ σ.Nonempty ∧ g.moves.eval g.numElems σ = true := by rfl

end SuccinctOccupationGame

/-- The decision language for Theorem 1.7 (`arXiv:2408.13834v1`): well-formed succinctly encoded
occupation games `g` together with an admissible position $A \in S$ satisfying
$\mathrm{Truth}(A) = 1$. -/
def succinctOccupationGameTruthLanguage : Set SuccinctOccupationGame :=
  {g : SuccinctOccupationGame |
    g.WellFormed ∧
      g.positionSet ∈ g.toOccupationGame.states ∧
      g.toOccupationGame.truth g.positionSet = 1}

@[simp]
theorem mem_succinctOccupationGameTruthLanguage_iff {g : SuccinctOccupationGame} :
    g ∈ succinctOccupationGameTruthLanguage ↔
      g.WellFormed ∧
        g.positionSet ∈ g.toOccupationGame.states ∧
        g.toOccupationGame.truth g.positionSet = 1 := .rfl

end SuccinctDefs

/-! ### 3. Circuit Code Builders and Evaluation Lemmas -/

section CircuitBuilders

/-- Single-step evaluation of a Boolean constant gate in `evalCode`. -/
theorem evalCode_const_step (vals : List Bool) (b : Bool) :
    evalCode Boolean.interpretation false vals [(.const b, [])] = vals ++ [b] := rfl

/-- Single-step evaluation of a Boolean `NOT` gate in `evalCode`. -/
theorem evalCode_not_step (vals : List Bool) (a : ℕ) :
    evalCode Boolean.interpretation false vals [(.not, [a])] =
      vals ++ [!(vals.getD a false)] := rfl

/-- Single-step evaluation of a Boolean `AND` gate in `evalCode`. -/
theorem evalCode_and_step (vals : List Bool) (a b : ℕ) :
    evalCode Boolean.interpretation false vals [(.and, [a, b])] =
      vals ++ [vals.getD a false && vals.getD b false] := rfl

/-- Single-step evaluation of a Boolean `OR` gate in `evalCode`. -/
theorem evalCode_or_step (vals : List Bool) (a b : ℕ) :
    evalCode Boolean.interpretation false vals [(.or, [a, b])] =
      vals ++ [vals.getD a false || vals.getD b false] := rfl

/-- Fallback single-gate constant-false circuit used when decoding invalid circuit codes. -/
private def fallbackCircuit (k : ℕ) : Circuit Boolean.signature k 1 :=
  ⟨Program.empty.gate ⟨.const false, Fin.elim0⟩, fun _ ↦ Wire.gate ⟨0, Nat.zero_lt_succ 0⟩⟩

/-- Decode a gate list `gates` and output wire `out` into a typed `Circuit Boolean.signature k 1`
via `Circuit.ofCode`. -/
def mkCircuit (k : ℕ) (gates : List (Boolean.Op × List ℕ)) (out : ℕ) :
    Circuit Boolean.signature k 1 :=
  (Circuit.ofCode k 1 (gates, [out])).getD (fallbackCircuit k)

theorem mkCircuit_code {k : ℕ} {gates : List (Boolean.Op × List ℕ)} {out : ℕ}
    (hg : Program.IsCodeFrom Boolean.signature k 0 gates) (hout : out < k + gates.length) :
    (mkCircuit k gates out).code = (gates, [out]) := by
  have hsome :
      (Circuit.ofCode k 1 (gates, [out]) : Option (Circuit Boolean.signature k 1)).isSome :=
    (Circuit.isSome_ofCode_iff (σ := Boolean.signature) (n := k) (m := 1)).mpr
      ⟨hg, rfl, by simp [hout]⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
  have hmk : mkCircuit k gates out = c := by simp [mkCircuit, hc]
  rw [hmk]
  exact Circuit.code_of_ofCode_eq_some hc

theorem evalCircuit_mkCircuit {k : ℕ} {gates : List (Boolean.Op × List ℕ)} {out : ℕ}
    (hg : Program.IsCodeFrom Boolean.signature k 0 gates) (hout : out < k + gates.length)
    (x : Fin k → Bool) :
    (mkCircuit k gates out).eval Boolean.interpretation x 0 =
      Boolean.evalOutput (List.ofFn x) gates out := by
  rw [Circuit.eval_eq_evalOutput]
  have hcode := mkCircuit_code hg hout
  have h1 : (mkCircuit k gates out).code.1 = gates := by rw [hcode]
  have h2 : ((mkCircuit k gates out).outputs 0).toNat = out := by
    have := congrArg (fun p : List (Boolean.Op × List ℕ) × List ℕ ↦ p.2.getD 0 0) hcode
    simpa [Circuit.code] using this
  rw [h1, h2]

theorem evalCircuitOnNat_mkCircuit {k : ℕ} {gates : List (Boolean.Op × List ℕ)} {out : ℕ}
    (hg : Program.IsCodeFrom Boolean.signature k 0 gates) (hout : out < k + gates.length)
    (x : ℕ) :
    evalCircuitOnNat ⟨k, mkCircuit k gates out⟩ x =
      Boolean.evalOutput (List.ofFn fun j : Fin k ↦ x.testBit j.1) gates out :=
  evalCircuit_mkCircuit hg hout _

/-- Shift gate-wire references `w ≥ k` in `gates` by `offset` while preserving input wires
`w < k`. -/
@[expose]
def shiftGates (offset k : ℕ) (gates : List (Boolean.Op × List ℕ)) :
    List (Boolean.Op × List ℕ) :=
  gates.map fun g ↦ (g.1, g.2.map fun w ↦ if w < k then w else w + offset)

/-- Definitional unfolding of `shiftGates`. -/
theorem shiftGates_eq (offset k : ℕ) (gates : List (Boolean.Op × List ℕ)) :
    shiftGates offset k gates =
      gates.map fun g ↦ (g.1, g.2.map fun w ↦ if w < k then w else w + offset) := rfl

@[simp]
theorem length_shiftGates (offset k : ℕ) (gates : List (Boolean.Op × List ℕ)) :
    (shiftGates offset k gates).length = gates.length := by
  simp [shiftGates]

theorem isCodeFrom_shiftGates {k m offset : ℕ} {gates : List (Boolean.Op × List ℕ)}
    (h : Program.IsCodeFrom Boolean.signature k m gates) :
    Program.IsCodeFrom Boolean.signature k (m + offset) (shiftGates offset k gates) := by
  apply Program.isCodeFrom_of_getElem
  intro j hj
  rw [length_shiftGates] at hj
  have hg := h.getElem j hj
  simp only [shiftGates, List.getElem_map]
  refine ⟨by simp [hg.1], ?_⟩
  intro w hw
  rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
  have hu' := hg.2 u hu
  split_ifs <;> omega

private theorem getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem getD_drop_eq {α : Type*} (l : List α) (d : α) (k i : ℕ) :
    (l.drop k).getD i d = l.getD (k + i) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem evalCode_shiftGates_aux (k offset : ℕ) (x vals : List Bool)
    (hx : x.length = k) (hvals : vals.length = k + offset)
    (hpre : ∀ i < k, vals.getD i false = x.getD i false) :
    ∀ (m : ℕ) (gates : List (Boolean.Op × List ℕ)),
      Program.IsCodeFrom Boolean.signature k 0 gates →
      m ≤ gates.length →
      evalCode Boolean.interpretation false vals (shiftGates offset k (gates.take m)) =
        vals ++ (evalCode Boolean.interpretation false x (gates.take m)).drop k := by
  intro m
  induction m with
  | zero =>
    intro gates _ _
    rw [List.take_zero]
    simp [shiftGates, evalCode, List.drop_of_length_le (by omega : x.length ≤ k)]
  | succ m ih =>
    intro gates hg hm
    have hm' : m < gates.length := by omega
    have htake : gates.take (m + 1) = gates.take m ++ [gates[m]] :=
      List.take_succ_eq_append_getElem hm'
    rw [htake, shiftGates, List.map_append, List.map_singleton]
    have ih' := ih gates hg (by omega)
    change evalCode Boolean.interpretation false vals
        (shiftGates offset k (gates.take m) ++
          [(gates[m].1, gates[m].2.map fun w ↦ if w < k then w else w + offset)]) = _
    rw [evalCode_append_singleton, ih', evalCode_append_singleton]
    have hdrop : (evalCode Boolean.interpretation false x (gates.take m) ++
        [Boolean.interpretation gates[m].1 fun a ↦
          gates[m].2[a.val]?.elim false
            ((evalCode Boolean.interpretation false x (gates.take m)).getD · false)]).drop k =
        (evalCode Boolean.interpretation false x (gates.take m)).drop k ++
        [Boolean.interpretation gates[m].1 fun a ↦
          gates[m].2[a.val]?.elim false
            ((evalCode Boolean.interpretation false x (gates.take m)).getD · false)] := by
      rw [List.drop_append_of_le_length]
      rw [length_evalCode, hx]
      omega
    rw [hdrop, ← List.append_assoc]
    congr 1
    congr 1
    congr 1
    funext a
    have hg_m := hg.getElem m hm'
    simp only [List.getElem?_map]
    rcases hget : gates[m].2[a.val]? with _ | w
    · simp
    · simp only [Option.map_some, Option.elim_some]
      have hw_mem : w ∈ gates[m].2 := List.mem_of_getElem? hget
      have hw_lt : w < k + m := by simpa using hg_m.2 w hw_mem
      have hlen_x : (evalCode Boolean.interpretation false x (gates.take m)).length = k + m := by
        rw [length_evalCode, hx, List.length_take_of_le (by omega)]
      split_ifs with hwk
      · rw [getD_append_left _ _ _ (by omega)]
        rw [getD_evalCode_of_lt _ _ _ _ (by omega)]
        exact hpre w hwk
      · rw [getD_append_right _ _ _ (by omega)]
        rw [hvals, show w + offset - (k + offset) = w - k by omega]
        rw [getD_drop_eq, show k + (w - k) = w by omega]

theorem evalCode_shiftGates {k offset : ℕ} {x vals : List Bool}
    (hx : x.length = k) (hvals : vals.length = k + offset)
    (hpre : ∀ i < k, vals.getD i false = x.getD i false)
    {gates : List (Boolean.Op × List ℕ)}
    (hg : Program.IsCodeFrom Boolean.signature k 0 gates) :
    evalCode Boolean.interpretation false vals (shiftGates offset k gates) =
      vals ++ (evalCode Boolean.interpretation false x gates).drop k := by
  have h := evalCode_shiftGates_aux k offset x vals hx hvals hpre gates.length gates hg le_rfl
  simpa using h

/-- Constant circuit on `k` inputs returning `b`. -/
def constCircuit (k : ℕ) (b : Bool) : Circuit Boolean.signature k 1 :=
  mkCircuit k [(.const b, [])] k

theorem constCircuit_code (k : ℕ) (b : Bool) :
    (constCircuit k b).code = ([(.const b, [])], [k]) :=
  mkCircuit_code (by simp [Program.IsCodeFrom]) (by simp)

theorem evalCircuitOnNat_constCircuit (k : ℕ) (b : Bool) (x : ℕ) :
    evalCircuitOnNat ⟨k, constCircuit k b⟩ x = b := by
  have hg : Program.IsCodeFrom Boolean.signature k 0 [(.const b, [])] := by
    simp [Program.IsCodeFrom]
  rw [constCircuit, evalCircuitOnNat_mkCircuit hg (by simp)]
  rw [Boolean.evalOutput, evalCode_const_step, getD_append_right _ _ _ (by simp),
    List.length_ofFn, Nat.sub_self, List.getD_cons_zero]

/-- Recursive gate list for testing `∀ j < m, x_j = c.testBit j`, with gate indices starting at
`k`. -/
def eqConstGatesAux (k c : ℕ) : ℕ → List (Boolean.Op × List ℕ)
  | 0 => [(.const true, [])]
  | m + 1 =>
    eqConstGatesAux k c m ++
      [(.not, [m]),
       (.not, [if c.testBit m then k + 1 + 3 * m else m]),
       (.and, [k + 3 * m, k + 1 + 3 * m + 1])]

theorem length_eqConstGatesAux (k c m : ℕ) :
    (eqConstGatesAux k c m).length = 1 + 3 * m := by
  induction m with
  | zero => simp [eqConstGatesAux]
  | succ m ih => simp [eqConstGatesAux, ih]; omega

theorem isCodeFrom_eqConstGatesAux (k c m : ℕ) (hm : m ≤ k) :
    Program.IsCodeFrom Boolean.signature k 0 (eqConstGatesAux k c m) := by
  induction m with
  | zero =>
    simp [eqConstGatesAux, Program.IsCodeFrom]
  | succ m ih =>
    rw [eqConstGatesAux, Program.isCodeFrom_append]
    refine ⟨ih (by omega), ?_⟩
    rw [length_eqConstGatesAux]
    rw [Program.isCodeFrom_cons, Program.isCodeFrom_cons, Program.isCodeFrom_cons]
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, by simp [Program.IsCodeFrom]⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; omega
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      split_ifs <;> omega
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega

private theorem evalCode_eqConstGatesAux (k c : ℕ) (x : List Bool) (hx : x.length = k) :
    ∀ m ≤ k,
      let vals := evalCode Boolean.interpretation false x (eqConstGatesAux k c m)
      vals.length = k + 1 + 3 * m ∧
      (∀ i < k, vals.getD i false = x.getD i false) ∧
      vals.getD (k + 3 * m) false =
        decide (∀ j < m, x.getD j false = c.testBit j) := by
  intro m hm
  induction m with
  | zero =>
    rw [eqConstGatesAux, evalCode_const_step]
    refine ⟨by simp [hx], ?_, ?_⟩
    · intro i hi
      rw [getD_append_left _ _ _ (by omega)]
    · rw [Nat.mul_zero, Nat.add_zero, getD_append_right _ _ _ (by omega), hx, Nat.sub_self,
        List.getD_cons_zero]
      exact (decide_eq_true (fun j hj ↦ (Nat.not_lt_zero j hj).elim)).symm
  | succ m ih =>
    obtain ⟨hlen, hpre, hres⟩ := ih (by omega)
    rw [eqConstGatesAux, evalCode_append]
    set vals0 := evalCode Boolean.interpretation false x (eqConstGatesAux k c m)
    set b1 : Bool := !(vals0.getD m false)
    have h1 : evalCode Boolean.interpretation false vals0 [(.not, [m])] = vals0 ++ [b1] :=
      evalCode_not_step vals0 m
    set vals1 := vals0 ++ [b1]
    have hlen1 : vals1.length = k + 1 + 3 * m + 1 := by simp [vals1, hlen]
    set idx2 : ℕ := if c.testBit m then k + 1 + 3 * m else m
    set b2 : Bool := !(vals1.getD idx2 false)
    have h2 : evalCode Boolean.interpretation false vals1 [(.not, [idx2])] = vals1 ++ [b2] :=
      evalCode_not_step vals1 idx2
    set vals2 := vals1 ++ [b2]
    have hlen2 : vals2.length = k + 1 + 3 * m + 2 := by simp [vals2, hlen1]
    set b3 : Bool := vals2.getD (k + 3 * m) false && vals2.getD (k + 1 + 3 * m + 1) false
    have h3 : evalCode Boolean.interpretation false vals2
        [(.and, [k + 3 * m, k + 1 + 3 * m + 1])] = vals2 ++ [b3] :=
      evalCode_and_step vals2 (k + 3 * m) (k + 1 + 3 * m + 1)
    have hsteps : evalCode Boolean.interpretation false vals0
        [(Boolean.Op.not, [m]), (Boolean.Op.not, [idx2]),
         (Boolean.Op.and, [k + 3 * m, k + 1 + 3 * m + 1])] =
        vals2 ++ [b3] := by
      rw [show [(Boolean.Op.not, [m]), (Boolean.Op.not, [idx2]),
            (Boolean.Op.and, [k + 3 * m, k + 1 + 3 * m + 1])] =
          [(Boolean.Op.not, [m])] ++
            ([(Boolean.Op.not, [idx2])] ++
              [(Boolean.Op.and, [k + 3 * m, k + 1 + 3 * m + 1])]) from rfl]
      rw [evalCode_append, h1, evalCode_append, h2, h3]
    rw [hsteps]
    have hlen3 : (vals2 ++ [b3]).length = k + 1 + 3 * (m + 1) := by
      simp [hlen2]; omega
    refine ⟨hlen3, ?_, ?_⟩
    · intro i hi
      rw [getD_append_left _ _ _ (by simp [vals2, vals1]; omega)]
      rw [getD_append_left _ _ _ (by simp [vals1]; omega)]
      rw [getD_append_left _ _ _ (by omega)]
      exact hpre i hi
    · have hidx3 : k + 3 * (m + 1) = vals2.length := by rw [hlen2]; omega
      rw [hidx3, getD_append_right _ _ _ le_rfl, Nat.sub_self]
      simp only [List.getD_cons_zero]
      have hv2_a : vals2.getD (k + 3 * m) false = vals0.getD (k + 3 * m) false := by
        rw [getD_append_left _ _ _ (by simp [vals1]; omega)]
        rw [getD_append_left _ _ _ (by omega)]
      have hv2_b : vals2.getD (k + 1 + 3 * m + 1) false = b2 := by
        have hpos : k + 1 + 3 * m + 1 = vals1.length := by omega
        rw [hpos, getD_append_right _ _ _ le_rfl, Nat.sub_self]
        simp
      have hb2_val : b2 = decide (x.getD m false = c.testBit m) := by
        dsimp only [b2, idx2]
        split_ifs with hbit
        · have hpos : k + 1 + 3 * m = vals0.length := by omega
          rw [getD_append_right _ _ _ (by omega), hpos, Nat.sub_self]
          simp only [List.getD_cons_zero, b1, Bool.not_not, hpre m (by omega), hbit]
          cases x.getD m false <;> rfl
        · rw [getD_append_left _ _ _ (by omega), hpre m (by omega)]
          cases x.getD m false <;> simp [hbit]
      dsimp only [b3]
      rw [hv2_a, hv2_b, hres, hb2_val]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.lt_succ_iff]
      exact ⟨fun ⟨h1, h2⟩ j hj ↦ (lt_or_eq_of_le hj).elim (h1 j) (· ▸ h2),
        fun h ↦ ⟨fun j hj ↦ h j (le_of_lt hj), h m le_rfl⟩⟩

/-- Circuit on `k` inputs checking `∀ j < k, x j = c.testBit j`. -/
def eqConstCircuit (k c : ℕ) : Circuit Boolean.signature k 1 :=
  mkCircuit k (eqConstGatesAux k c k) (k + 3 * k)

theorem evalCircuit_eqConstCircuit (k c : ℕ) (x : Fin k → Bool) :
    (eqConstCircuit k c).eval Boolean.interpretation x 0 =
      decide (∀ j : Fin k, x j = c.testBit j.1) := by
  have hg := isCodeFrom_eqConstGatesAux k c k le_rfl
  have hout : k + 3 * k < k + (eqConstGatesAux k c k).length := by
    rw [length_eqConstGatesAux]; omega
  rw [eqConstCircuit, evalCircuit_mkCircuit hg hout]
  unfold Boolean.evalOutput
  have hev := (evalCode_eqConstGatesAux k c (List.ofFn x) (by simp) k le_rfl).2.2
  rw [hev]
  congr 1
  rw [propext_iff]
  constructor
  · intro h j
    have hj := h j.1 j.2
    simpa [List.getD_eq_getElem?_getD, j.isLt] using hj
  · intro h j hj
    have hj' := h ⟨j, hj⟩
    simpa [List.getD_eq_getElem?_getD, hj] using hj'

theorem evalCircuitOnNat_eqConstCircuit (k c x : ℕ) (hc : c < 2 ^ k) (hx : x < 2 ^ k) :
    evalCircuitOnNat ⟨k, eqConstCircuit k c⟩ x = decide (x = c) := by
  unfold evalCircuitOnNat
  rw [evalCircuit_eqConstCircuit]
  congr 1
  rw [propext_iff]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < k
    · exact h ⟨j, hj⟩
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega)
          (le_of_not_gt hj))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega)
          (le_of_not_gt hj)))]
  · rintro rfl j
    rfl

/-- Combine a list of `k`-input single-output gate descriptions `(gates, out)` by disjunction
(`OR`). -/
def orCombineListAux (k : ℕ) :
    List (List (Boolean.Op × List ℕ) × ℕ) → List (Boolean.Op × List ℕ) × ℕ
  | [] => ([(.const false, [])], k)
  | (g, o) :: rest =>
    let r := orCombineListAux k rest
    let offset1 := r.1.length
    let g' := shiftGates offset1 k g
    let o' := if o < k then o else o + offset1
    (r.1 ++ g' ++ [(.or, [r.2, o'])], k + r.1.length + g.length)

theorem orCombineListAux_spec (k : ℕ)
    (items : List (List (Boolean.Op × List ℕ) × ℕ))
    (hitems : ∀ p ∈ items, Program.IsCodeFrom Boolean.signature k 0 p.1 ∧ p.2 < k + p.1.length) :
    let res := orCombineListAux k items
    Program.IsCodeFrom Boolean.signature k 0 res.1 ∧
      res.2 < k + res.1.length ∧
      ∀ x : Fin k → Bool,
        Boolean.evalOutput (List.ofFn x) res.1 res.2 =
          items.any fun p ↦ Boolean.evalOutput (List.ofFn x) p.1 p.2 := by
  induction items with
  | nil =>
    simp only [orCombineListAux, List.any_nil]
    refine ⟨by simp [Program.IsCodeFrom], by simp, ?_⟩
    intro x
    rw [Boolean.evalOutput, evalCode_const_step, getD_append_right _ _ _ (by simp),
      List.length_ofFn, Nat.sub_self, List.getD_cons_zero]
  | cons hd tl ih =>
    rcases hd with ⟨g, o⟩
    have hhd := hitems (g, o) List.mem_cons_self
    dsimp only at hhd
    have htl := ih fun p hp ↦ hitems p (List.mem_cons_of_mem _ hp)
    obtain ⟨hr_code, hr_out, hr_eval⟩ := htl
    set r := orCombineListAux k tl
    set offset1 := r.1.length
    set g' := shiftGates offset1 k g
    set o' := if o < k then o else o + offset1
    have hg'_code : Program.IsCodeFrom Boolean.signature k offset1 g' := by
      have := isCodeFrom_shiftGates (offset := offset1) hhd.1
      simpa using this
    have hstep_code : Program.IsCodeFrom Boolean.signature k (r.1.length + g'.length)
        [(Boolean.Op.or, [r.2, o'])] := by
      rw [Program.isCodeFrom_cons]
      refine ⟨⟨rfl, ?_⟩, by simp [Program.IsCodeFrom]⟩
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · omega
      · dsimp only [o']
        split_ifs <;> rw [length_shiftGates] <;> omega
    have hcode : Program.IsCodeFrom Boolean.signature k 0
        (r.1 ++ g' ++ [(Boolean.Op.or, [r.2, o'])]) := by
      rw [Program.isCodeFrom_append, Program.isCodeFrom_append]
      refine ⟨⟨hr_code, ?_⟩, ?_⟩
      · simpa [Nat.zero_add, offset1] using hg'_code
      · simpa [g', offset1] using hstep_code
    have hout : k + r.1.length + g.length <
        k + (r.1 ++ g' ++ [(Boolean.Op.or, [r.2, o'])]).length := by
      simp [g']; omega
    refine ⟨hcode, hout, ?_⟩
    intro x
    simp only [orCombineListAux, List.any_cons]
    unfold Boolean.evalOutput
    rw [evalCode_append_singleton, evalCode_append]
    set vals0 := evalCode Boolean.interpretation false (List.ofFn x) r.1
    have hvals0_len : vals0.length = k + r.1.length := by
      simp [vals0, length_evalCode]
    have hvals0_pre : ∀ i < k, vals0.getD i false = (List.ofFn x).getD i false := by
      intro i hi
      exact getD_evalCode_of_lt _ _ _ _ (by simp [hi])
    have hvals1 : evalCode Boolean.interpretation false vals0 g' =
        vals0 ++ (evalCode Boolean.interpretation false (List.ofFn x) g).drop k :=
      evalCode_shiftGates (by simp) hvals0_len hvals0_pre hhd.1
    change (evalCode Boolean.interpretation false vals0 g' ++
        [Boolean.interpretation Boolean.Op.or fun a ↦
          [r.2, o'][a.val]?.elim false
            ((evalCode Boolean.interpretation false vals0 g').getD · false)]).getD
        (k + r.1.length + g.length) false = _
    rw [hvals1]
    set vals1 := vals0 ++ (evalCode Boolean.interpretation false (List.ofFn x) g).drop k
    have hvals1_len : vals1.length = k + r.1.length + g.length := by
      simp only [vals1, List.length_append, hvals0_len, List.length_drop, length_evalCode,
        List.length_ofFn]
      omega
    rw [show k + r.1.length + g.length = vals1.length from hvals1_len.symm]
    rw [getD_append_right _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
    rw [show (Boolean.interpretation Boolean.Op.or fun a ↦
        [r.2, o'][a.val]?.elim false (vals1.getD · false)) =
      (vals1.getD r.2 false || vals1.getD o' false) from rfl]
    have hr2_get : vals1.getD r.2 false = vals0.getD r.2 false :=
      getD_append_left _ _ _ (by omega)
    have ho'_get : vals1.getD o' false =
        (evalCode Boolean.interpretation false (List.ofFn x) g).getD o false := by
      dsimp only [o']
      split_ifs with hok
      · rw [getD_append_left _ _ _ (by omega)]
        rw [hvals0_pre o hok]
        rw [getD_evalCode_of_lt _ _ _ _ (by simp [hok])]
      · rw [getD_append_right _ _ _ (by omega)]
        rw [hvals0_len, show o + r.1.length - (k + r.1.length) = o - k by omega]
        rw [getD_drop_eq, show k + (o - k) = o by omega]
    have hre := hr_eval x
    unfold Boolean.evalOutput at hre
    rw [hr2_get, ho'_get]
    dsimp only [vals0, Boolean.evalOutput]
    rw [hre, Bool.or_comm]

private def ltGatesAux (k c : ℕ) : ℕ → List (Boolean.Op × List ℕ)
  | 0 => [(.const false, [])]
  | m + 1 =>
    ltGatesAux k c m ++
      [(.not, [m]),
       (if c.testBit m then Boolean.Op.or else Boolean.Op.and, [k + 2 * m + 1, k + 2 * m])]

/-- Gate list on `k` inputs testing `x < c`, with output wire `k + 2 * k`. -/
@[expose]
def ltGates (k c : ℕ) : List (Boolean.Op × List ℕ) :=
  [(.const false, [])] ++
    (List.range k).flatMap fun m ↦
      [(.not, [m]),
       (if c.testBit m then Boolean.Op.or else Boolean.Op.and, [k + 2 * m + 1, k + 2 * m])]

private lemma ltGates_eq_aux (k c m : ℕ) :
    [(.const false, [])] ++
      (List.range m).flatMap (fun j ↦
        [(.not, [j]),
         (if c.testBit j then Boolean.Op.or else Boolean.Op.and, [k + 2 * j + 1, k + 2 * j])]) =
      ltGatesAux k c m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, ih,
      ltGatesAux]

private lemma length_ltGatesAux (k c m : ℕ) :
    (ltGatesAux k c m).length = 1 + 2 * m := by
  induction m with
  | zero => simp [ltGatesAux]
  | succ m ih => simp [ltGatesAux, ih]; omega

theorem length_ltGates (k c : ℕ) : (ltGates k c).length = 1 + 2 * k := by
  rw [ltGates, ltGates_eq_aux, length_ltGatesAux]

private lemma isCodeFrom_ltGatesAux (k c m : ℕ) (hm : m ≤ k) :
    Program.IsCodeFrom Boolean.signature k 0 (ltGatesAux k c m) := by
  induction m with
  | zero => simp [ltGatesAux, Program.IsCodeFrom]
  | succ m ih =>
    rw [ltGatesAux, Program.isCodeFrom_append]
    refine ⟨ih (by omega), ?_⟩
    rw [length_ltGatesAux, Program.isCodeFrom_cons, Program.isCodeFrom_cons]
    refine ⟨⟨rfl, ?_⟩, ⟨?_, ?_⟩, by simp [Program.IsCodeFrom]⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; omega
    · split_ifs <;> rfl
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega

theorem isCodeFrom_ltGates (k c : ℕ) :
    Program.IsCodeFrom Boolean.signature k 0 (ltGates k c) := by
  rw [ltGates, ltGates_eq_aux]
  exact isCodeFrom_ltGatesAux k c k le_rfl

private lemma mod_pow_two_succ (c m : ℕ) :
    c % 2 ^ (m + 1) = c % 2 ^ m + if c.testBit m then 2 ^ m else 0 := by
  have ha := Nat.div_add_mod c (2 ^ m)
  have hb := Nat.div_add_mod (c / 2 ^ m) 2
  have h1 : c % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hlt : c % 2 ^ m + 2 ^ m * (c / 2 ^ m % 2) < 2 ^ (m + 1) := by
    rw [pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ m) with h0 | h0 <;>
      simp only [h0, mul_zero, mul_one, add_zero] <;> omega
  have hdecomp : c = 2 ^ (m + 1) * (c / 2 ^ m / 2) + (c % 2 ^ m + 2 ^ m * (c / 2 ^ m % 2)) := by
    calc
      c = 2 ^ m * (c / 2 ^ m) + c % 2 ^ m := ha.symm
      _ = 2 ^ m * (2 * (c / 2 ^ m / 2) + c / 2 ^ m % 2) + c % 2 ^ m := by rw [hb]
      _ = 2 ^ (m + 1) * (c / 2 ^ m / 2) + (c % 2 ^ m + 2 ^ m * (c / 2 ^ m % 2)) := by
        rw [pow_succ]; ring
  have hmod : c % 2 ^ (m + 1) = c % 2 ^ m + 2 ^ m * (c / 2 ^ m % 2) := by
    conv_lhs => rw [hdecomp]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
  rw [hmod, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ m) with h0 | h0 <;> simp [h0]

private lemma evalCode_ltGatesAux (k c xNat : ℕ) (x : List Bool) (hx : x.length = k)
    (hbits : ∀ j < k, x.getD j false = xNat.testBit j) :
    ∀ m ≤ k,
      let vals := evalCode Boolean.interpretation false x (ltGatesAux k c m)
      vals.length = k + 1 + 2 * m ∧
      (∀ i < k, vals.getD i false = x.getD i false) ∧
      vals.getD (k + 2 * m) false = decide (xNat % 2 ^ m < c % 2 ^ m) := by
  intro m hm
  induction m with
  | zero =>
    rw [ltGatesAux, evalCode_const_step]
    refine ⟨by simp [hx], ?_, ?_⟩
    · intro i hi
      rw [getD_append_left _ _ _ (by omega)]
    · rw [Nat.mul_zero, Nat.add_zero, getD_append_right _ _ _ (by omega), hx, Nat.sub_self,
        List.getD_cons_zero, pow_zero, Nat.mod_one, Nat.mod_one]
      exact (decide_eq_false (Nat.lt_irrefl 0)).symm
  | succ m ih =>
    obtain ⟨hlen, hpre, hres⟩ := ih (by omega)
    rw [ltGatesAux, evalCode_append]
    set vals0 := evalCode Boolean.interpretation false x (ltGatesAux k c m)
    set b1 : Bool := !(vals0.getD m false)
    have h1 : evalCode Boolean.interpretation false vals0 [(Boolean.Op.not, [m])] =
        vals0 ++ [b1] :=
      evalCode_not_step vals0 m
    set vals1 := vals0 ++ [b1]
    have hlen1 : vals1.length = k + 1 + 2 * m + 1 := by simp [vals1, hlen]
    set op : Boolean.Op := if c.testBit m then Boolean.Op.or else Boolean.Op.and
    set b2 : Bool := Boolean.interpretation op fun a ↦
      [k + 2 * m + 1, k + 2 * m][a.val]?.elim false (vals1.getD · false)
    have h2 : evalCode Boolean.interpretation false vals1
        [(op, [k + 2 * m + 1, k + 2 * m])] = vals1 ++ [b2] := by
      simp [evalCode, evalCodeStep, b2]
    have hsteps : evalCode Boolean.interpretation false vals0
        [(Boolean.Op.not, [m]), (op, [k + 2 * m + 1, k + 2 * m])] = vals1 ++ [b2] := by
      rw [show [(Boolean.Op.not, [m]), (op, [k + 2 * m + 1, k + 2 * m])] =
          [(Boolean.Op.not, [m])] ++ [(op, [k + 2 * m + 1, k + 2 * m])] from rfl]
      rw [evalCode_append, h1, h2]
    rw [hsteps]
    refine ⟨by simp [vals1, hlen]; omega, ?_, ?_⟩
    · intro i hi
      rw [getD_append_left _ _ _ (by simp [vals1]; omega)]
      rw [getD_append_left _ _ _ (by omega)]
      exact hpre i hi
    · have hidx : k + 2 * (m + 1) = vals1.length := by rw [hlen1]; omega
      rw [hidx, getD_append_right _ _ _ le_rfl, Nat.sub_self]
      simp only [List.getD_cons_zero]
      have hv1_a : vals1.getD (k + 2 * m + 1) false = b1 := by
        have hpos : k + 2 * m + 1 = vals0.length := by omega
        rw [hpos, getD_append_right _ _ _ le_rfl, Nat.sub_self]
        simp
      have hv1_b : vals1.getD (k + 2 * m) false = vals0.getD (k + 2 * m) false := by
        rw [getD_append_left _ _ _ (by omega)]
      have hb1_eq : b1 = !(xNat.testBit m) := by
        dsimp only [b1]
        rw [hpre m (by omega), hbits m (by omega)]
      have hb2_simp : b2 = if c.testBit m then b1 || vals0.getD (k + 2 * m) false
          else b1 && vals0.getD (k + 2 * m) false := by
        dsimp only [b2, op]
        by_cases hcm : c.testBit m = true
        · rw [ite_eq_left hcm, ite_eq_left hcm]
          rw [show (Boolean.interpretation Boolean.Op.or fun a ↦
              [k + 2 * m + 1, k + 2 * m][a.val]?.elim false (vals1.getD · false)) =
            (vals1.getD (k + 2 * m + 1) false || vals1.getD (k + 2 * m) false) from rfl,
            hv1_a, hv1_b]
        · rw [ite_eq_right hcm, ite_eq_right hcm]
          rw [show (Boolean.interpretation Boolean.Op.and fun a ↦
              [k + 2 * m + 1, k + 2 * m][a.val]?.elim false (vals1.getD · false)) =
            (vals1.getD (k + 2 * m + 1) false && vals1.getD (k + 2 * m) false) from rfl,
            hv1_a, hv1_b]
      rw [hb2_simp, hb1_eq, hres, mod_pow_two_succ c m, mod_pow_two_succ xNat m]
      have hxm_lt : xNat % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hcm_lt : c % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.pow_pos (by omega))
      cases hcm : c.testBit m <;> cases hxm : xNat.testBit m <;> simp <;> omega

private lemma evalCode_ltGates (k c xNat : ℕ) (hc : c < 2 ^ k) (hx : xNat < 2 ^ k) :
    (evalCode Boolean.interpretation false (List.ofFn fun j : Fin k ↦ xNat.testBit j.1)
      (ltGates k c)).getD (k + 2 * k) false = decide (xNat < c) := by
  rw [ltGates, ltGates_eq_aux]
  have hev := (evalCode_ltGatesAux k c xNat (List.ofFn fun j : Fin k ↦ xNat.testBit j.1)
    (by simp) (fun j hj ↦ by simp [List.getD_eq_getElem?_getD, hj]) k le_rfl).2.2
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hc] at hev

/-- Gate list on `k` inputs testing `lo ≤ x ∧ x < hi`, with output wire `5 * k + 3`. -/
@[expose]
def intervalGates (k lo hi : ℕ) : List (Boolean.Op × List ℕ) :=
  ltGates k lo ++ shiftGates (1 + 2 * k) k (ltGates k hi) ++
    [(.not, [k + 2 * k]), (.and, [k + 2 * (1 + 2 * k), k + 2 * k + (1 + 2 * k)])]

theorem length_intervalGates (k lo hi : ℕ) :
    (intervalGates k lo hi).length = 4 * k + 4 := by
  simp [intervalGates, length_ltGates]; omega

theorem isCodeFrom_intervalGates (k lo hi : ℕ) :
    Program.IsCodeFrom Boolean.signature k 0 (intervalGates k lo hi) := by
  rw [intervalGates, Program.isCodeFrom_append, Program.isCodeFrom_append]
  refine ⟨⟨isCodeFrom_ltGates k lo, ?_⟩, ?_⟩
  · simpa [Nat.zero_add, length_ltGates] using
      (isCodeFrom_shiftGates (offset := 1 + 2 * k) (isCodeFrom_ltGates k hi))
  · simp only [Nat.zero_add, List.length_append, length_ltGates, length_shiftGates]
    rw [Program.isCodeFrom_cons, Program.isCodeFrom_cons]
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, by simp [Program.IsCodeFrom]⟩
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw; omega
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega

/-- De Morgan Boolean circuit on `k` inputs testing `lo ≤ x ∧ x < hi`. -/
def intervalCircuit (k lo hi : ℕ) : Circuit Boolean.signature k 1 :=
  mkCircuit k (intervalGates k lo hi) (5 * k + 3)

theorem intervalCircuit_code (k lo hi : ℕ) :
    (intervalCircuit k lo hi).code = (intervalGates k lo hi, [5 * k + 3]) :=
  mkCircuit_code (isCodeFrom_intervalGates k lo hi) (by rw [length_intervalGates]; omega)

theorem evalCircuitOnNat_intervalCircuit (k lo hi x : ℕ)
    (hlo : lo < 2 ^ k) (hhi : hi < 2 ^ k) (hx : x < 2 ^ k) :
    evalCircuitOnNat ⟨k, intervalCircuit k lo hi⟩ x = decide (lo ≤ x ∧ x < hi) := by
  rw [intervalCircuit, evalCircuitOnNat_mkCircuit (isCodeFrom_intervalGates k lo hi)
    (by rw [length_intervalGates]; omega)]
  unfold Boolean.evalOutput
  rw [intervalGates, evalCode_append, evalCode_append]
  set xs := List.ofFn fun j : Fin k ↦ x.testBit j.1
  set v0 := evalCode Boolean.interpretation false xs (ltGates k lo)
  have hv0_len : v0.length = k + 1 + 2 * k := by
    simp [v0, length_evalCode, xs, length_ltGates]; omega
  have hv0_pre : ∀ i < k, v0.getD i false = xs.getD i false := fun i hi' ↦
    getD_evalCode_of_lt _ _ _ _ (by simp [xs, hi'])
  have hv0_out : v0.getD (k + 2 * k) false = decide (x < lo) :=
    evalCode_ltGates k lo x hlo hx
  have hv1 : evalCode Boolean.interpretation false v0 (shiftGates (1 + 2 * k) k (ltGates k hi)) =
      v0 ++ (evalCode Boolean.interpretation false xs (ltGates k hi)).drop k :=
    evalCode_shiftGates (by simp [xs]) (by rw [hv0_len]; omega) hv0_pre (isCodeFrom_ltGates k hi)
  rw [hv1]
  set v1 := v0 ++ (evalCode Boolean.interpretation false xs (ltGates k hi)).drop k
  have hv1_len : v1.length = k + 2 * (1 + 2 * k) := by
    simp only [v1, List.length_append, hv0_len, List.length_drop, length_evalCode, xs,
      List.length_ofFn, length_ltGates]
    omega
  set bNot : Bool := !(v1.getD (k + 2 * k) false)
  have hstep1 : evalCode Boolean.interpretation false v1 [(Boolean.Op.not, [k + 2 * k])] =
      v1 ++ [bNot] :=
    evalCode_not_step v1 (k + 2 * k)
  have hstep2 : evalCode Boolean.interpretation false (v1 ++ [bNot])
      [(Boolean.Op.and, [k + 2 * (1 + 2 * k), k + 2 * k + (1 + 2 * k)])] =
      (v1 ++ [bNot]) ++
        [(v1 ++ [bNot]).getD (k + 2 * (1 + 2 * k)) false &&
          (v1 ++ [bNot]).getD (k + 2 * k + (1 + 2 * k)) false] :=
    evalCode_and_step (v1 ++ [bNot]) (k + 2 * (1 + 2 * k)) (k + 2 * k + (1 + 2 * k))
  rw [show [(Boolean.Op.not, [k + 2 * k]),
        (Boolean.Op.and, [k + 2 * (1 + 2 * k), k + 2 * k + (1 + 2 * k)])] =
      [(Boolean.Op.not, [k + 2 * k])] ++
        [(Boolean.Op.and, [k + 2 * (1 + 2 * k), k + 2 * k + (1 + 2 * k)])] from rfl]
  rw [evalCode_append, hstep1, hstep2]
  have hidx_out : 5 * k + 3 = (v1 ++ [bNot]).length := by simp [hv1_len]; omega
  rw [hidx_out, getD_append_right _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
  have hnot_eq : (v1 ++ [bNot]).getD (k + 2 * (1 + 2 * k)) false = bNot := by
    rw [← hv1_len, getD_append_right _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
  have hbNot_val : bNot = !(decide (x < lo)) := by
    dsimp only [bNot, v1]
    rw [getD_append_left _ _ _ (by omega), hv0_out]
  have hhi_eq : (v1 ++ [bNot]).getD (k + 2 * k + (1 + 2 * k)) false = decide (x < hi) := by
    rw [getD_append_left _ _ _ (by omega)]
    dsimp only [v1]
    rw [getD_append_right _ _ _ (by omega)]
    rw [hv0_len, show k + 2 * k + (1 + 2 * k) - (k + 1 + 2 * k) = 2 * k by omega]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    have hev := evalCode_ltGates k hi x hhi hx
    simpa [List.getD_eq_getElem?_getD] using hev
  rw [hnot_eq, hhi_eq, hbNot_val]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    not_lt]

/-- Gate list on `k` inputs testing `(lo₁ ≤ x ∧ x < hi₁) ∨ (lo₂ ≤ x ∧ x < hi₂)`. -/
@[expose]
def unionIntervalGates (k lo₁ hi₁ lo₂ hi₂ : ℕ) : List (Boolean.Op × List ℕ) :=
  intervalGates k lo₁ hi₁ ++ shiftGates (4 * k + 4) k (intervalGates k lo₂ hi₂) ++
    [(.or, [5 * k + 3, 5 * k + 3 + (4 * k + 4)])]

theorem length_unionIntervalGates (k lo₁ hi₁ lo₂ hi₂ : ℕ) :
    (unionIntervalGates k lo₁ hi₁ lo₂ hi₂).length = 8 * k + 9 := by
  simp [unionIntervalGates, length_intervalGates]; omega

theorem isCodeFrom_unionIntervalGates (k lo₁ hi₁ lo₂ hi₂ : ℕ) :
    Program.IsCodeFrom Boolean.signature k 0 (unionIntervalGates k lo₁ hi₁ lo₂ hi₂) := by
  rw [unionIntervalGates, Program.isCodeFrom_append, Program.isCodeFrom_append]
  refine ⟨⟨isCodeFrom_intervalGates k lo₁ hi₁, ?_⟩, ?_⟩
  · simpa [Nat.zero_add, length_intervalGates] using
      (isCodeFrom_shiftGates (offset := 4 * k + 4) (isCodeFrom_intervalGates k lo₂ hi₂))
  · simp only [Nat.zero_add, List.length_append, length_intervalGates, length_shiftGates]
    rw [Program.isCodeFrom_cons]
    refine ⟨⟨rfl, ?_⟩, by simp [Program.IsCodeFrom]⟩
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> omega

/-- De Morgan Boolean circuit on `k` inputs testing
`(lo₁ ≤ x ∧ x < hi₁) ∨ (lo₂ ≤ x ∧ x < hi₂)`. -/
def unionIntervalCircuit (k lo₁ hi₁ lo₂ hi₂ : ℕ) : Circuit Boolean.signature k 1 :=
  mkCircuit k (unionIntervalGates k lo₁ hi₁ lo₂ hi₂) (9 * k + 8)

theorem unionIntervalCircuit_code (k lo₁ hi₁ lo₂ hi₂ : ℕ) :
    (unionIntervalCircuit k lo₁ hi₁ lo₂ hi₂).code =
      (unionIntervalGates k lo₁ hi₁ lo₂ hi₂, [9 * k + 8]) :=
  mkCircuit_code (isCodeFrom_unionIntervalGates k lo₁ hi₁ lo₂ hi₂)
    (by rw [length_unionIntervalGates]; omega)

theorem evalCircuitOnNat_unionIntervalCircuit (k lo₁ hi₁ lo₂ hi₂ x : ℕ)
    (hlo₁ : lo₁ < 2 ^ k) (hhi₁ : hi₁ < 2 ^ k)
    (hlo₂ : lo₂ < 2 ^ k) (hhi₂ : hi₂ < 2 ^ k) (hx : x < 2 ^ k) :
    evalCircuitOnNat ⟨k, unionIntervalCircuit k lo₁ hi₁ lo₂ hi₂⟩ x =
      decide ((lo₁ ≤ x ∧ x < hi₁) ∨ (lo₂ ≤ x ∧ x < hi₂)) := by
  rw [unionIntervalCircuit, evalCircuitOnNat_mkCircuit
    (isCodeFrom_unionIntervalGates k lo₁ hi₁ lo₂ hi₂)
    (by rw [length_unionIntervalGates]; omega)]
  unfold Boolean.evalOutput
  rw [unionIntervalGates, evalCode_append_singleton, evalCode_append]
  set xs := List.ofFn fun j : Fin k ↦ x.testBit j.1
  set v0 := evalCode Boolean.interpretation false xs (intervalGates k lo₁ hi₁)
  have hv0_len : v0.length = k + (4 * k + 4) := by
    simp [v0, length_evalCode, xs, length_intervalGates]
  have hv0_pre : ∀ i < k, v0.getD i false = xs.getD i false := fun i hi' ↦
    getD_evalCode_of_lt _ _ _ _ (by simp [xs, hi'])
  have hv1 : evalCode Boolean.interpretation false v0
      (shiftGates (4 * k + 4) k (intervalGates k lo₂ hi₂)) =
      v0 ++ (evalCode Boolean.interpretation false xs (intervalGates k lo₂ hi₂)).drop k :=
    evalCode_shiftGates (by simp [xs]) (by rw [hv0_len]) hv0_pre
      (isCodeFrom_intervalGates k lo₂ hi₂)
  rw [hv1]
  set v1 := v0 ++ (evalCode Boolean.interpretation false xs (intervalGates k lo₂ hi₂)).drop k
  have hv1_len : v1.length = 9 * k + 8 := by
    simp only [v1, List.length_append, hv0_len, List.length_drop, length_evalCode, xs,
      List.length_ofFn, length_intervalGates]
    omega
  rw [show 9 * k + 8 = v1.length from hv1_len.symm]
  rw [getD_append_right _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
  rw [show (Boolean.interpretation Boolean.Op.or fun a ↦
      [5 * k + 3, 5 * k + 3 + (4 * k + 4)][a.val]?.elim false (v1.getD · false)) =
    (v1.getD (5 * k + 3) false || v1.getD (5 * k + 3 + (4 * k + 4)) false) from rfl]
  have h1 : v1.getD (5 * k + 3) false = decide (lo₁ ≤ x ∧ x < hi₁) := by
    dsimp only [v1]
    rw [getD_append_left _ _ _ (by omega)]
    have hev := evalCircuitOnNat_intervalCircuit k lo₁ hi₁ x hlo₁ hhi₁ hx
    rw [intervalCircuit, evalCircuitOnNat_mkCircuit (isCodeFrom_intervalGates k lo₁ hi₁)
      (by rw [length_intervalGates]; omega)] at hev
    exact hev
  have h2 : v1.getD (5 * k + 3 + (4 * k + 4)) false = decide (lo₂ ≤ x ∧ x < hi₂) := by
    dsimp only [v1]
    rw [getD_append_right _ _ _ (by omega)]
    rw [hv0_len, show 5 * k + 3 + (4 * k + 4) - (k + (4 * k + 4)) = 4 * k + 3 by omega]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    have hev := evalCircuitOnNat_intervalCircuit k lo₂ hi₂ x hlo₂ hhi₂ hx
    rw [intervalCircuit, evalCircuitOnNat_mkCircuit (isCodeFrom_intervalGates k lo₂ hi₂)
      (by rw [length_intervalGates]; omega)] at hev
    simpa [Boolean.evalOutput, xs, List.getD_eq_getElem?_getD,
      show k + (4 * k + 3) = 5 * k + 3 by omega] using hev
  rw [h1, h2]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]

end CircuitBuilders

/-! ### 4. Universality of `SuccinctOccupationGame` -/

section Universality

/-- Construct a well-formed `SuccinctOccupationGame` representing an arbitrary finite occupation
game `G : OccupationGame (Fin N)` and position `A : Finset (Fin N)`. -/
@[expose]
noncomputable def toSuccinctOccupationGame (N : ℕ) (G : OccupationGame (Fin N))
    (A : Finset (Fin N)) : SuccinctOccupationGame := by
  classical
  let k := N.size
  let posItems := A.toList.map fun i ↦ (eqConstGatesAux k i.val k, k + 3 * k)
  let posRes := orCombineListAux k posItems
  let posCirc : Σ m, Circuit Boolean.signature m 1 := ⟨k, mkCircuit k posRes.1 posRes.2⟩
  let atoms : List CardAtom :=
    (List.finRange N).map fun i ↦
      ⟨⟨k, constCircuit k false⟩, ⟨k, eqConstCircuit k i.val⟩, 1, 0⟩
  let stateVecs : List (Fin N → Bool) :=
    (Finset.univ.filter fun v : Fin N → Bool ↦
      Finset.univ.filter (fun i ↦ v i = true) ∈ G.states).toList
  let moveVecs : List (Fin N → Bool) :=
    (Finset.univ.filter fun v : Fin N → Bool ↦
      Finset.univ.filter (fun i ↦ v i = true) ∈ G.moves).toList
  let vecCode (v : Fin N → Bool) : ℕ :=
    ∑ i : Fin N, if v i then 2 ^ i.val else 0
  let stateRes := orCombineListAux N (stateVecs.map fun v ↦
    (eqConstGatesAux N (vecCode v) N, N + 3 * N))
  let moveRes := orCombineListAux N (moveVecs.map fun v ↦
    (eqConstGatesAux N (vecCode v) N, N + 3 * N))
  exact
    { numBits := k
      numElems := N
      position := posCirc
      states := ⟨atoms, ⟨N, mkCircuit N stateRes.1 stateRes.2⟩⟩
      moves := ⟨atoms, ⟨N, mkCircuit N moveRes.1 moveRes.2⟩⟩ }

theorem toSuccinctOccupationGame_wellFormed (N : ℕ) (G : OccupationGame (Fin N))
    (A : Finset (Fin N)) :
    (toSuccinctOccupationGame N G A).WellFormed := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · by_cases hN : N = 0
    · subst hN; exact Nat.zero_le _
    · exact Nat.le_of_lt (Nat.lt_size_self N)
  · refine ⟨?_, by simp [toSuccinctOccupationGame]⟩
    intro a ha
    simp only [toSuccinctOccupationGame, List.mem_map] at ha
    rcases ha with ⟨i, _, rfl⟩
    exact ⟨rfl, rfl⟩
  · refine ⟨?_, by simp [toSuccinctOccupationGame]⟩
    intro a ha
    simp only [toSuccinctOccupationGame, List.mem_map] at ha
    rcases ha with ⟨i, _, rfl⟩
    exact ⟨rfl, rfl⟩

private theorem sum_pow_two_lt (m : ℕ) (v : ℕ → Bool) :
    (∑ i ∈ Finset.range m, if v i then 2 ^ i else 0) < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ']
    split_ifs <;> omega

private theorem testBit_sum_pow_two_range (m : ℕ) (v : ℕ → Bool) (j : ℕ) (hj : j < m) :
    (∑ i ∈ Finset.range m, if v i then 2 ^ i else 0).testBit j = v j := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hlt := sum_pow_two_lt m v
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
    · rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ m = 2 ^ (j + 1) * 2 ^ (m - (j + 1)) := by
        rw [← pow_add, show j + 1 + (m - (j + 1)) = m by omega]
      split_ifs with hvm
      · have hdiv : (∑ i ∈ Finset.range m, (if v i then 2 ^ i else 0) + 2 ^ m) / 2 ^ j =
            (∑ i ∈ Finset.range m, if v i then 2 ^ i else 0) / 2 ^ j +
              2 * 2 ^ (m - (j + 1)) := by
          rw [hpow, pow_succ', mul_assoc, mul_left_comm 2 (2 ^ j),
            Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
        rw [hdiv, Nat.add_mul_mod_self_left, ← Nat.testBit_eq_decide_div_mod_eq]
        exact ih hjm
      · simp only [Nat.add_zero, ← Nat.testBit_eq_decide_div_mod_eq]
        exact ih hjm
    · rw [Nat.testBit_eq_decide_div_mod_eq]
      split_ifs with hvm
      · have hdiv : (∑ i ∈ Finset.range j, (if v i then 2 ^ i else 0) + 2 ^ j) / 2 ^ j = 1 :=
          Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hdiv]
        simp [hvm]
      · have hdiv : (∑ i ∈ Finset.range j, if v i then 2 ^ i else 0) / 2 ^ j = 0 :=
          Nat.div_eq_of_lt hlt
        rw [Nat.add_zero, hdiv]
        simp [Bool.eq_false_iff.mpr hvm]

private theorem testBit_sum_pow_two_fin {N : ℕ} (v : Fin N → Bool) (j : Fin N) :
    (∑ i : Fin N, if v i then 2 ^ i.val else 0).testBit j.val = v j := by
  let v' : ℕ → Bool := fun i ↦ if h : i < N then v ⟨i, h⟩ else false
  have hsum : (∑ i : Fin N, if v i then 2 ^ i.val else 0) =
      ∑ i ∈ Finset.range N, if v' i then 2 ^ i else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [v', i.isLt]
  rw [hsum, testBit_sum_pow_two_range N v' j.val j.isLt]
  simp [v', j.isLt]

theorem toSuccinctOccupationGame_eq (N : ℕ) (G : OccupationGame (Fin N))
    (A : Finset (Fin N)) :
    (toSuccinctOccupationGame N G A).positionSet = A ∧
      (toSuccinctOccupationGame N G A).toOccupationGame = G := by
  have hN_lt : ∀ x : Fin N, x.val < 2 ^ N.size := fun x ↦
    lt_of_lt_of_le x.isLt (by
      by_cases hN : N = 0
      · exact Fin.elim0 (hN ▸ x)
      · exact Nat.le_of_lt (Nat.lt_size_self N))
  have hpos_spec := orCombineListAux_spec N.size
    (A.toList.map fun i ↦ (eqConstGatesAux N.size i.val N.size, N.size + 3 * N.size))
    (by
      intro p hp
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      refine ⟨isCodeFrom_eqConstGatesAux N.size i.val N.size le_rfl, ?_⟩
      rw [length_eqConstGatesAux]; omega)
  have hposSet : (toSuccinctOccupationGame N G A).positionSet = A := by
    dsimp only [SuccinctOccupationGame.positionSet, toSuccinctOccupationGame]
    ext x
    simp only [mem_regionFinset_iff, evalCircuitOnNat]
    rw [evalCircuit_mkCircuit hpos_spec.1 hpos_spec.2.1, hpos_spec.2.2, List.any_map]
    simp only [Function.comp_def]
    constructor
    · intro h
      rcases List.any_eq_true.mp h with ⟨i, hi, heval⟩
      have hiA : i ∈ A := Finset.mem_toList.mp hi
      have hce := evalCircuitOnNat_eqConstCircuit N.size i.val x.val (hN_lt i) (hN_lt x)
      have hcode := isCodeFrom_eqConstGatesAux N.size i.val N.size le_rfl
      have hout : N.size + 3 * N.size < N.size + (eqConstGatesAux N.size i.val N.size).length := by
        rw [length_eqConstGatesAux]; omega
      have hce' : Boolean.evalOutput (List.ofFn fun j : Fin N.size ↦ x.val.testBit j.1)
          (eqConstGatesAux N.size i.val N.size) (N.size + 3 * N.size) = decide (x = i) := by
        rw [← evalCircuitOnNat_mkCircuit hcode hout]
        simpa [eqConstCircuit, Fin.ext_iff] using hce
      rw [hce'] at heval
      exact (decide_eq_true_eq.mp heval) ▸ hiA
    · intro hxA
      refine List.any_eq_true.mpr ⟨x, Finset.mem_toList.mpr hxA, ?_⟩
      have hcode := isCodeFrom_eqConstGatesAux N.size x.val N.size le_rfl
      have hout : N.size + 3 * N.size < N.size + (eqConstGatesAux N.size x.val N.size).length := by
        rw [length_eqConstGatesAux]; omega
      rw [← evalCircuitOnNat_mkCircuit hcode hout]
      have hce := evalCircuitOnNat_eqConstCircuit N.size x.val x.val (hN_lt x) (hN_lt x)
      simpa [eqConstCircuit] using hce
  have hatom_eval : ∀ (B : Finset (Fin N)) (j : Fin N),
      (CardAtom.mk ⟨N.size, constCircuit N.size false⟩
        ⟨N.size, eqConstCircuit N.size j.val⟩ 1 0).eval N B = decide (j ∈ B) := by
    intro B j
    rw [CardAtom.eval]
    have hL : regionFinset N ⟨N.size, constCircuit N.size false⟩ = ∅ := by
      ext y
      simp [evalCircuitOnNat_constCircuit]
    have hR : regionFinset N ⟨N.size, eqConstCircuit N.size j.val⟩ = {j} := by
      ext y
      simp [evalCircuitOnNat_eqConstCircuit N.size j.val y.val (hN_lt j) (hN_lt y),
        Fin.ext_iff, eq_comm]
    rw [hL, hR, Finset.inter_empty, Finset.card_empty, Nat.zero_add, Nat.add_zero]
    by_cases hjB : j ∈ B
    · have : B ∩ {j} = {j} := by ext y; simp [hjB]
      rw [this]
      simp [hjB]
    · have : B ∩ {j} = ∅ := by ext y; simp [hjB]
      rw [this]
      simp [hjB]
  have hdnf : ∀ (P : Finset (Fin N) → Prop) [DecidablePred P] (B : Finset (Fin N)),
      let vecs := (Finset.univ.filter fun v : Fin N → Bool ↦
        P (Finset.univ.filter fun i ↦ v i = true)).toList
      let vecCode (v : Fin N → Bool) : ℕ := ∑ i : Fin N, if v i then 2 ^ i.val else 0
      let res := orCombineListAux N (vecs.map fun v ↦
        (eqConstGatesAux N (vecCode v) N, N + 3 * N))
      (mkCircuit N res.1 res.2).eval Boolean.interpretation
        (fun j : Fin N ↦ decide (j ∈ B)) 0 = decide (P B) := by
    intro P _ B
    dsimp only
    set vecs := (Finset.univ.filter fun v : Fin N → Bool ↦
      P (Finset.univ.filter fun i ↦ v i = true)).toList
    set vecCode := fun v : Fin N → Bool ↦ ∑ i : Fin N, if v i then 2 ^ i.val else 0
    have hres := orCombineListAux_spec N
      (vecs.map fun v ↦ (eqConstGatesAux N (vecCode v) N, N + 3 * N))
      (by
        intro p hp
        rcases List.mem_map.mp hp with ⟨v, _, rfl⟩
        refine ⟨isCodeFrom_eqConstGatesAux N (vecCode v) N le_rfl, ?_⟩
        rw [length_eqConstGatesAux]; omega)
    rw [evalCircuit_mkCircuit hres.1 hres.2.1, hres.2.2, List.any_map]
    simp only [Function.comp_def]
    have heq_eval : ∀ v : Fin N → Bool,
        Boolean.evalOutput (List.ofFn fun j : Fin N ↦ decide (j ∈ B))
          (eqConstGatesAux N (vecCode v) N) (N + 3 * N) =
        decide (∀ j : Fin N, decide (j ∈ B) = v j) := by
      intro v
      have hcode := isCodeFrom_eqConstGatesAux N (vecCode v) N le_rfl
      have hout : N + 3 * N < N + (eqConstGatesAux N (vecCode v) N).length := by
        rw [length_eqConstGatesAux]; omega
      rw [← evalCircuit_mkCircuit hcode hout]
      have hev := evalCircuit_eqConstCircuit N (vecCode v) (fun j : Fin N ↦ decide (j ∈ B))
      simp only [eqConstCircuit] at hev
      rw [hev]
      congr 1
      simp only [vecCode, testBit_sum_pow_two_fin]
    by_cases hPB : P B
    · rw [decide_eq_true hPB]
      apply List.any_eq_true.mpr
      refine ⟨fun i ↦ decide (i ∈ B), ?_, ?_⟩
      · simp only [vecs, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
        convert hPB
        ext i
        simp
      · rw [heq_eval]
        simp
    · rw [decide_eq_false hPB, Bool.eq_false_iff]
      intro htrue
      rcases List.any_eq_true.mp htrue with ⟨v, hv, hev⟩
      rw [heq_eval] at hev
      have hv_eq : v = fun j ↦ decide (j ∈ B) := by
        funext j
        exact (decide_eq_true_eq.mp hev j).symm
      subst hv_eq
      simp only [vecs, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hB_filt : Finset.univ.filter (fun i : Fin N ↦ decide (i ∈ B) = true) = B := by
        ext i; simp
      rw [hB_filt] at hv
      exact hPB hv
  have hGame : (toSuccinctOccupationGame N G A).toOccupationGame = G := by
    classical
    dsimp only [SuccinctOccupationGame.toOccupationGame, toSuccinctOccupationGame]
    ext B
    · simp only [Set.mem_ofPred_eq, SuccinctSetFamily.eval]
      have harg : (fun j : Fin N ↦
          if h : j.1 < ((List.finRange N).map fun i ↦
              CardAtom.mk ⟨N.size, constCircuit N.size false⟩
                ⟨N.size, eqConstCircuit N.size i.val⟩ 1 0).length then
            (((List.finRange N).map fun i ↦
              CardAtom.mk ⟨N.size, constCircuit N.size false⟩
                ⟨N.size, eqConstCircuit N.size i.val⟩ 1 0)[j.1]'h).eval N B
          else false) = (fun j : Fin N ↦ decide (j ∈ B)) := by
        funext j
        have hjlen : j.1 < ((List.finRange N).map fun i ↦
            CardAtom.mk ⟨N.size, constCircuit N.size false⟩
              ⟨N.size, eqConstCircuit N.size i.val⟩ 1 0).length := by
          simp
        simp only [hjlen, ↓reduceDIte]
        simpa using hatom_eval B j
      rw [harg]
      have hdnf_s := hdnf (· ∈ G.states) B
      dsimp only at hdnf_s
      rw [hdnf_s]
      simp
    · simp only [Set.mem_ofPred_eq, SuccinctSetFamily.eval]
      have harg : (fun j : Fin N ↦
          if h : j.1 < ((List.finRange N).map fun i ↦
              CardAtom.mk ⟨N.size, constCircuit N.size false⟩
                ⟨N.size, eqConstCircuit N.size i.val⟩ 1 0).length then
            (((List.finRange N).map fun i ↦
              CardAtom.mk ⟨N.size, constCircuit N.size false⟩
                ⟨N.size, eqConstCircuit N.size i.val⟩ 1 0)[j.1]'h).eval N B
          else false) = (fun j : Fin N ↦ decide (j ∈ B)) := by
        funext j
        have hjlen : j.1 < ((List.finRange N).map fun i ↦
            CardAtom.mk ⟨N.size, constCircuit N.size false⟩
              ⟨N.size, eqConstCircuit N.size i.val⟩ 1 0).length := by
          simp
        simp only [hjlen, ↓reduceDIte]
        simpa using hatom_eval B j
      rw [harg]
      have hdnf_m := hdnf (· ∈ G.moves) B
      dsimp only at hdnf_m
      rw [hdnf_m]
      constructor
      · rintro ⟨_, hm⟩
        exact decide_eq_true_eq.mp hm
      · intro hB
        exact ⟨G.nonempty_of_mem_moves hB, decide_eq_true_eq.mpr hB⟩
  exact ⟨hposSet, hGame⟩

end Universality

end Papers.arxiv_2408_13834
