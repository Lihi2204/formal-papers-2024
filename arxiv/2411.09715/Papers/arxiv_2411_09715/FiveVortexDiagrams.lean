module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Yu, Shuqiang Zhu, "Two Colored
   Diagrams for Central Configurations of the Planar Five-vortex Problem", arXiv:2411.09715,
   https://arxiv.org/abs/2411.09715. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09715.DiagramAdmissibility
public import Papers.arxiv_2411_09715.RobertsContinuum

/-!
# The Thirty-One Possible Two-Colored Diagrams of the Planar Five-Vortex Problem

This module completes the formalization of Sections 5 and 6 (`\label{sec:matrixrules}` and
`\label{sec:diagram&constraints}`, lines 768–1377) of Xiang Yu and Shuqiang Zhu, *Two Colored
Diagrams for Central Configurations of the Planar Five-vortex Problem* (`arXiv:2411.09715`):

* **All 39 explicit candidate diagrams** (`figC0_1`..`figC8_2`) depicted across Figures 2–14,
  partitioned into:
  - `eightExcludedDiagrams` (the 8 diagrams excluded in Section 5, lines 1345–1346);
  - `nineList1Diagrams` (Figure 15, 9 diagrams);
  - `twentyTwoList2Diagrams` (Figure 16, 22 diagrams);
  - `thirtyOnePossibleDiagrams := nineList1Diagrams ++ twentyTwoList2Diagrams` (all 31 surviving
    diagrams).
* **Impossibility of all 8 excluded diagrams** (`not_realizable_of_mem_eightExcludedDiagrams` and
  individual theorems `not_realizable_figC2_1`..`not_realizable_figC6_1_2`).
* **Realizability of `figC2_2` by Roberts' rational five-vortex continuum**
  (`robertsSingularSequence_diagramIso_figC2_2`, Section 5.2 line 858).
* **Pairwise non-isomorphism and per-$C$ distribution of the 31 diagrams**
  (`thirtyOnePossibleDiagrams_pairwise_not_iso`, `thirtyOnePossibleDiagrams_count_by_C`:
  counts `(4, 1, 0, 10, 5, 8, 1, 2)` for $C = 0, 2, 3, 4, 5, 6, 7, 8$).
* **Main Classification Theorem** (`five_vortex_singular_sequence_diagram_classification`): for any
  singular sequence `S` of the planar five-vortex problem with nonzero real vorticities, there
  exists a **unique** diagram `D₀ ∈ thirtyOnePossibleDiagrams` such that `DiagramIso S.diagram D₀`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_09715

open scoped BigOperators

/-! ### Bitmask Encoding and Reconstruction of `TwoColoredDiagram 5` -/

/-- Index `0..9` of an unordered distinct pair `{j, k}` in `Fin 5`. -/
def pairBit5 (j k : Fin 5) : Option (Fin 10) :=
  match j.val, k.val with
  | 0, 1 | 1, 0 => some 0
  | 0, 2 | 2, 0 => some 1
  | 0, 3 | 3, 0 => some 2
  | 0, 4 | 4, 0 => some 3
  | 1, 2 | 2, 1 => some 4
  | 1, 3 | 3, 1 => some 5
  | 1, 4 | 4, 1 => some 6
  | 2, 3 | 3, 2 => some 7
  | 2, 4 | 4, 2 => some 8
  | 3, 4 | 4, 3 => some 9
  | _, _ => none

theorem pairBit5_symm (j k : Fin 5) : pairBit5 j k = pairBit5 k j := by
  fin_cases j <;> fin_cases k <;> rfl

theorem pairBit5_irrefl (j : Fin 5) : pairBit5 j j = none := by
  fin_cases j <;> rfl

/-- Decode a 10-bit graph mask `g : Nat` into a symmetric irreflexive relation on `Fin 5`. -/
def decodeStroke5 (g : Nat) (j k : Fin 5) : Bool :=
  match pairBit5 j k with
  | some b => g.testBit b.val
  | none => false

theorem decodeStroke5_symm (g : Nat) (j k : Fin 5) :
    decodeStroke5 g j k = decodeStroke5 g k j := by
  simp [decodeStroke5, pairBit5_symm j k]

theorem decodeStroke5_irrefl (g : Nat) (j : Fin 5) :
    decodeStroke5 g j j = false := by
  simp [decodeStroke5, pairBit5_irrefl j]

/-- Decode a 5-bit circle mask `c : Nat` into a vertex predicate on `Fin 5`. -/
def decodeCircle5 (c : Nat) (i : Fin 5) : Bool :=
  c.testBit i.val

/-- Construct a `TwoColoredDiagram 5` from 10-bit $z$/$w$-stroke masks and 5-bit $z$/$w$-circle
masks. -/
def mkDiagram5 (gz gw cz cw : Nat) : TwoColoredDiagram 5 where
  zStroke := decodeStroke5 gz
  wStroke := decodeStroke5 gw
  zCircle := decodeCircle5 cz
  wCircle := decodeCircle5 cw
  zStroke_symm := decodeStroke5_symm gz
  zStroke_irrefl := decodeStroke5_irrefl gz
  wStroke_symm := decodeStroke5_symm gw
  wStroke_irrefl := decodeStroke5_irrefl gw

@[simp]
theorem mkDiagram5_zStroke (gz gw cz cw : Nat) :
    (mkDiagram5 gz gw cz cw).zStroke = decodeStroke5 gz := rfl

@[simp]
theorem mkDiagram5_wStroke (gz gw cz cw : Nat) :
    (mkDiagram5 gz gw cz cw).wStroke = decodeStroke5 gw := rfl

@[simp]
theorem mkDiagram5_swapZW (gz gw cz cw : Nat) :
    (mkDiagram5 gz gw cz cw).swapZW = mkDiagram5 gw gz cw cz := rfl

/-- Encode the upper-triangular entries of `stroke : Fin 5 → Fin 5 → Bool` into a 10-bit `Nat`. -/
def encodeGraph5 (stroke : Fin 5 → Fin 5 → Bool) : Nat :=
  (if stroke 0 1 then 1 else 0) |||
  (if stroke 0 2 then 2 else 0) |||
  (if stroke 0 3 then 4 else 0) |||
  (if stroke 0 4 then 8 else 0) |||
  (if stroke 1 2 then 16 else 0) |||
  (if stroke 1 3 then 32 else 0) |||
  (if stroke 1 4 then 64 else 0) |||
  (if stroke 2 3 then 128 else 0) |||
  (if stroke 2 4 then 256 else 0) |||
  (if stroke 3 4 then 512 else 0)

/-- Encode `circ : Fin 5 → Bool` into a 5-bit `Nat`. -/
def encodeCircles5 (circ : Fin 5 → Bool) : Nat :=
  (if circ 0 then 1 else 0) |||
  (if circ 1 then 2 else 0) |||
  (if circ 2 then 4 else 0) |||
  (if circ 3 then 8 else 0) |||
  (if circ 4 then 16 else 0)

private theorem ite_lt_two_pow (b : Bool) (p n : Nat) (hp : p < 2 ^ n) :
    (if b then p else 0) < 2 ^ n := by
  cases b
  · exact Nat.two_pow_pos n
  · exact hp

theorem encodeGraph5_lt (stroke : Fin 5 → Fin 5 → Bool) : encodeGraph5 stroke < 1024 := by
  unfold encodeGraph5
  change _ < 2 ^ 10
  repeat' apply Nat.or_lt_two_pow
  all_goals { refine ite_lt_two_pow _ _ 10 ?_; decide }

theorem encodeCircles5_lt (circ : Fin 5 → Bool) : encodeCircles5 circ < 32 := by
  unfold encodeCircles5
  change _ < 2 ^ 5
  repeat' apply Nat.or_lt_two_pow
  all_goals { refine ite_lt_two_pow _ _ 5 ?_; decide }

private theorem testBit_ite_zero (b : Bool) (p k : Nat) :
    (if b then p else 0).testBit k = (p.testBit k && b) := by
  cases b <;> simp

private theorem eq_bool_of_cases {lhs rhs : Bool}
    (hf : rhs = false → lhs = false) (ht : rhs = true → lhs = true) : lhs = rhs := by
  cases rhs with
  | false => exact hf rfl
  | true => exact ht rfl

private theorem fin5_forall {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i : Fin 5, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private theorem decodeStroke5_encodeGraph5_of_lt (stroke : Fin 5 → Fin 5 → Bool) :
    ∀ j k : Fin 5, j < k → decodeStroke5 (encodeGraph5 stroke) j k = stroke j k := by
  refine fin5_forall ?_ ?_ ?_ ?_ ?_ <;> refine fin5_forall ?_ ?_ ?_ ?_ ?_ <;> intro hjk <;>
    try exact absurd hjk (by decide)
  all_goals {
    simp only [decodeStroke5, pairBit5, encodeGraph5, Nat.testBit_or, testBit_ite_zero]
    apply eq_bool_of_cases <;> intro hr <;> rw [hr] <;> rfl
  }

/-- Every `TwoColoredDiagram 5` is uniquely reconstructed from its 4 bitmask codes. -/
theorem mkDiagram5_encode (D : TwoColoredDiagram 5) :
    mkDiagram5 (encodeGraph5 D.zStroke) (encodeGraph5 D.wStroke)
      (encodeCircles5 D.zCircle) (encodeCircles5 D.wCircle) = D := by
  ext j k
  · rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact decodeStroke5_encodeGraph5_of_lt D.zStroke j k hlt
    · exact (decodeStroke5_irrefl _ j).trans (D.zStroke_irrefl j).symm
    · rw [mkDiagram5_zStroke, decodeStroke5_symm, D.zStroke_symm,
        decodeStroke5_encodeGraph5_of_lt D.zStroke k j hgt]
  · rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact decodeStroke5_encodeGraph5_of_lt D.wStroke j k hlt
    · exact (decodeStroke5_irrefl _ j).trans (D.wStroke_irrefl j).symm
    · rw [mkDiagram5_wStroke, decodeStroke5_symm, D.wStroke_symm,
        decodeStroke5_encodeGraph5_of_lt D.wStroke k j hgt]
  · revert j
    refine fin5_forall ?_ ?_ ?_ ?_ ?_ <;> {
      simp only [mkDiagram5, decodeCircle5, encodeCircles5, Nat.testBit_or, testBit_ite_zero]
      apply eq_bool_of_cases <;> intro hr <;> rw [hr] <;> rfl
    }
  · revert j
    refine fin5_forall ?_ ?_ ?_ ?_ ?_ <;> {
      simp only [mkDiagram5, decodeCircle5, encodeCircles5, Nat.testBit_or, testBit_ite_zero]
      apply eq_bool_of_cases <;> intro hr <;> rw [hr] <;> rfl
    }

/-- Mixed-radix transposition parameterization of $S_5$ (`k = 0..119`). -/
def permByCode5 (k : Nat) : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 ⟨k % 5, Nat.mod_lt k (by decide)⟩ *
    Equiv.swap 1 ⟨1 + (k / 5) % 4, by omega⟩ *
    Equiv.swap 2 ⟨2 + (k / 20) % 3, by omega⟩ *
    Equiv.swap 3 ⟨3 + (k / 60) % 2, by omega⟩

/-- Induced action of `permByCode5 k` on 10-bit graph masks. -/
def permGraph5 (k g : Nat) : Nat :=
  encodeGraph5 (fun i j ↦ decodeStroke5 g (permByCode5 k i) (permByCode5 k j))

/-- Induced action of `permByCode5 k` on 5-bit circle masks. -/
def permCircles5 (k c : Nat) : Nat :=
  encodeCircles5 (fun i ↦ decodeCircle5 c (permByCode5 k i))

theorem mkDiagram5_act (k : Nat) (swap : Bool) (gz gw cz cw : Nat) :
    (mkDiagram5 gz gw cz cw).act (permByCode5 k) swap =
      if swap then
        mkDiagram5 (permGraph5 k gw) (permGraph5 k gz)
          (permCircles5 k cw) (permCircles5 k cz)
      else
        mkDiagram5 (permGraph5 k gz) (permGraph5 k gw)
          (permCircles5 k cz) (permCircles5 k cw) := by
  have hp := mkDiagram5_encode ((mkDiagram5 gz gw cz cw).permute (permByCode5 k))
  cases swap
  · rw [TwoColoredDiagram.act_false]
    exact hp.symm
  · rw [TwoColoredDiagram.act_true, ← hp, mkDiagram5_swapZW]
    rfl

/-! ### All 39 Explicit Candidate Diagrams of Section 5 (Figures 2–14) -/

/-- Candidate diagram 1 of Figure 2 (`C = 0`, Subsection 5.1; List 2). -/
def figC0_1 : TwoColoredDiagram 5 := mkDiagram5 1 128 3 12
/-- Candidate diagram 2 of Figure 2 (`C = 0`, Subsection 5.1; List 1). -/
def figC0_2 : TwoColoredDiagram 5 := mkDiagram5 1 896 3 0
/-- Candidate diagram 3 of Figure 2 (`C = 0`, Subsection 5.1; List 1). -/
def figC0_3 : TwoColoredDiagram 5 := mkDiagram5 1 896 3 12
/-- Candidate diagram 4 of Figure 2 (`C = 0`, Subsection 5.1; List 2). -/
def figC0_4 : TwoColoredDiagram 5 := mkDiagram5 1 896 3 28

/-- Candidate diagram 1 of Figure 3 (`C = 2`, Subsection 5.2; excluded by Proposition 4.9). -/
def figC2_1 : TwoColoredDiagram 5 := mkDiagram5 129 129 15 15
/-- Candidate diagram 2 of Figure 3 (`C = 2`, Subsection 5.2; realized by Roberts' continuum). -/
def figC2_2 : TwoColoredDiagram 5 := mkDiagram5 129 20 15 15

/-- Candidate diagram 1 of Figure 4 (`C = 3`, Subsection 5.3; excluded by Corollary 4.4). -/
def figC3_1 : TwoColoredDiagram 5 := mkDiagram5 19 20 0 15
/-- Candidate diagram 2 of Figure 4 (`C = 3`, Subsection 5.3; excluded by Proposition 4.1). -/
def figC3_2 : TwoColoredDiagram 5 := mkDiagram5 19 20 6 15

/-- Candidate diagram 1 of Figure 5 (`C = 4`, Subsection 5.4.1; List 2). -/
def figC4_1_1 : TwoColoredDiagram 5 := mkDiagram5 19 19 0 0
/-- Candidate diagram 2 of Figure 5 (`C = 4`, Subsection 5.4.1; excluded by Proposition 4.7). -/
def figC4_1_2 : TwoColoredDiagram 5 := mkDiagram5 19 19 7 7
/-- Candidate diagram 3 of Figure 5 (`C = 4`, Subsection 5.4.1; List 1). -/
def figC4_1_3 : TwoColoredDiagram 5 := mkDiagram5 531 19 24 0
/-- Candidate diagram 4 of Figure 5 (`C = 4`, Subsection 5.4.1; excluded by Proposition 4.7). -/
def figC4_1_4 : TwoColoredDiagram 5 := mkDiagram5 531 19 31 7
/-- Candidate diagram 5 of Figure 5 (`C = 4`, Subsection 5.4.1; List 2). -/
def figC4_1_5 : TwoColoredDiagram 5 := mkDiagram5 531 531 31 31

/-- Candidate diagram 1 of Figure 6 (`C = 4`, Subsection 5.4.2; List 2). -/
def figC4_2_1 : TwoColoredDiagram 5 := mkDiagram5 134 37 0 0
/-- Candidate diagram 2 of Figure 6 (`C = 4`, Subsection 5.4.2; List 2). -/
def figC4_2_2 : TwoColoredDiagram 5 := mkDiagram5 198 37 31 0
/-- Candidate diagram 3 of Figure 6 (`C = 4`, Subsection 5.4.2; List 2). -/
def figC4_2_3 : TwoColoredDiagram 5 := mkDiagram5 198 293 31 31
/-- Candidate diagram 4 of Figure 6 (`C = 4`, Subsection 5.4.2; excluded at line 983). -/
def figC4_2_4 : TwoColoredDiagram 5 := mkDiagram5 183 129 15 15

/-- Candidate diagram 1 of Figure 7 (`C = 4`, Subsection 5.4.3; List 2). -/
def figC4_3_1 : TwoColoredDiagram 5 := mkDiagram5 524 19 0 0
/-- Candidate diagram 2 of Figure 7 (`C = 4`, Subsection 5.4.3; List 1). -/
def figC4_3_2 : TwoColoredDiagram 5 := mkDiagram5 524 19 24 0
/-- Candidate diagram 3 of Figure 7 (`C = 4`, Subsection 5.4.3; List 2). -/
def figC4_3_3 : TwoColoredDiagram 5 := mkDiagram5 524 19 24 6
/-- Candidate diagram 4 of Figure 7 (`C = 4`, Subsection 5.4.3; List 1). -/
def figC4_3_4 : TwoColoredDiagram 5 := mkDiagram5 540 531 31 31

/-- Candidate diagram 1 of Figure 8 (`C = 5`, Subsection 5.5.1; List 1). -/
def figC5_1_1 : TwoColoredDiagram 5 := mkDiagram5 183 19 15 0
/-- Candidate diagram 2 of Figure 8 (`C = 5`, Subsection 5.5.1; List 1). -/
def figC5_1_2 : TwoColoredDiagram 5 := mkDiagram5 183 531 7 31

/-- Candidate diagram 1 of Figure 9 (`C = 5`, Subsection 5.5.2; List 2). -/
def figC5_2_1 : TwoColoredDiagram 5 := mkDiagram5 266 183 0 0
/-- Candidate diagram 2 of Figure 9 (`C = 5`, Subsection 5.5.2; List 1). -/
def figC5_2_2 : TwoColoredDiagram 5 := mkDiagram5 266 183 0 10
/-- Candidate diagram 3 of Figure 9 (`C = 5`, Subsection 5.5.2; excluded by Corollary 4.4). -/
def figC5_2_3 : TwoColoredDiagram 5 := mkDiagram5 298 183 15 0
/-- Candidate diagram 4 of Figure 9 (`C = 5`, Subsection 5.5.2; List 2). -/
def figC5_2_4 : TwoColoredDiagram 5 := mkDiagram5 298 183 31 0

/-- Candidate diagram 1 of Figure 10 (`C = 6`, Subsection 5.6.1; List 2). -/
def figC6_1_1 : TwoColoredDiagram 5 := mkDiagram5 183 183 0 0
/-- Candidate diagram 2 of Figure 10 (`C = 6`, Subsection 5.6.1; excluded by Proposition 4.10). -/
def figC6_1_2 : TwoColoredDiagram 5 := mkDiagram5 183 183 15 15

/-- Candidate diagram 1 of Figure 11 (`C = 6`, Subsection 5.6.2; List 2). -/
def figC6_2_1 : TwoColoredDiagram 5 := mkDiagram5 1023 19 15 0
/-- Candidate diagram 2 of Figure 11 (`C = 6`, Subsection 5.6.2; List 2). -/
def figC6_2_2 : TwoColoredDiagram 5 := mkDiagram5 1023 19 31 0
/-- Candidate diagram 3 of Figure 11 (`C = 6`, Subsection 5.6.2; List 2). -/
def figC6_2_3 : TwoColoredDiagram 5 := mkDiagram5 1023 19 0 0
/-- Candidate diagram 4 of Figure 11 (`C = 6`, Subsection 5.6.2; List 2). -/
def figC6_2_4 : TwoColoredDiagram 5 := mkDiagram5 1023 19 24 0
/-- Candidate diagram 5 of Figure 11 (`C = 6`, Subsection 5.6.2; List 1). -/
def figC6_2_5 : TwoColoredDiagram 5 := mkDiagram5 1023 531 7 31
/-- Candidate diagram 6 of Figure 11 (`C = 6`, Subsection 5.6.2; List 2). -/
def figC6_2_6 : TwoColoredDiagram 5 := mkDiagram5 1023 531 31 31

/-- Candidate diagram of Figure 12 (`C = 6`, Subsection 5.6.3; List 2). -/
def figC6_3_1 : TwoColoredDiagram 5 := mkDiagram5 183 347 0 0

/-- Candidate diagram of Figure 13 (`C = 7`, Subsection 5.7; List 2). -/
def figC7_1 : TwoColoredDiagram 5 := mkDiagram5 1023 183 31 0

/-- Candidate diagram 1 of Figure 14 (`C = 8`, Subsection 5.8; List 2). -/
def figC8_1 : TwoColoredDiagram 5 := mkDiagram5 1023 1023 0 0
/-- Candidate diagram 2 of Figure 14 (`C = 8`, Subsection 5.8; List 2). -/
def figC8_2 : TwoColoredDiagram 5 := mkDiagram5 1023 1023 31 31

/-- The 8 candidate diagrams explicitly excluded in Section 5 (Section 6, lines 1345–1346). -/
def eightExcludedDiagrams : List (TwoColoredDiagram 5) :=
  [figC2_1, figC3_1, figC3_2, figC4_1_2, figC4_1_4, figC4_2_4, figC5_2_3, figC6_1_2]

/-- The 9 diagrams of List 1 (Figure 15, Section 6 lines 1349–1364). -/
def nineList1Diagrams : List (TwoColoredDiagram 5) :=
  [figC0_2, figC0_3, figC4_1_3, figC4_3_2, figC4_3_4, figC5_1_1, figC5_1_2, figC5_2_2, figC6_2_5]

/-- The 22 diagrams of List 2 (Figure 16, Section 6 lines 1349–1376). -/
def twentyTwoList2Diagrams : List (TwoColoredDiagram 5) :=
  [figC0_1, figC0_4, figC2_2, figC4_1_1, figC4_1_5, figC4_2_1, figC4_2_2, figC4_2_3,
   figC4_3_1, figC4_3_3, figC5_2_1, figC5_2_4, figC6_1_1, figC6_2_1, figC6_2_2, figC6_2_3,
   figC6_2_4, figC6_2_6, figC6_3_1, figC7_1, figC8_1, figC8_2]

/-- All 31 surviving diagrams of the planar five-vortex problem (Section 6, line 1348). -/
def thirtyOnePossibleDiagrams : List (TwoColoredDiagram 5) :=
  nineList1Diagrams ++ twentyTwoList2Diagrams

/-- All 39 diagrams analyzed across Figures 2–14 of Section 5 (Section 6, line 1345). -/
def thirtyNineSection5Diagrams : List (TwoColoredDiagram 5) :=
  eightExcludedDiagrams ++ thirtyOnePossibleDiagrams

@[simp]
theorem length_eightExcludedDiagrams : eightExcludedDiagrams.length = 8 := rfl

@[simp]
theorem length_nineList1Diagrams : nineList1Diagrams.length = 9 := rfl

@[simp]
theorem length_twentyTwoList2Diagrams : twentyTwoList2Diagrams.length = 22 := rfl

@[simp]
theorem length_thirtyOnePossibleDiagrams : thirtyOnePossibleDiagrams.length = 31 := rfl

@[simp]
theorem length_thirtyNineSection5Diagrams : thirtyNineSection5Diagrams.length = 39 := rfl

/-! ### Impossibility of the 8 Excluded Diagrams & Roberts Realizability Witness -/

theorem eightExcludedDiagrams_inadmissible :
    eightExcludedDiagrams.all (fun D ↦ !AdmissibleFiveVortexDiagram D) = true := by
  decide

theorem thirtyOnePossibleDiagrams_admissible :
    thirtyOnePossibleDiagrams.all AdmissibleFiveVortexDiagram = true := by
  decide

/-- None of the 8 excluded diagrams of Section 5 can occur (even up to `DiagramIso`) as the diagram
of a five-vortex singular sequence with nonzero real vorticities. -/
theorem not_realizable_of_mem_eightExcludedDiagrams {D : TwoColoredDiagram 5}
    (hmem : D ∈ eightExcludedDiagrams) :
    ¬ ∃ (Γ : Fin 5 → ℝ) (Λ : ℂ) (S : SingularSequence Γ Λ),
        (∀ i, Γ i ≠ 0) ∧ DiagramIso S.diagram D := by
  rintro ⟨Γ, Λ, S, hΓ, hiso⟩
  have hadm : AdmissibleFiveVortexDiagram D = true := S.admissible_of_diagramIso hΓ hiso
  have hinadm : (!AdmissibleFiveVortexDiagram D) = true :=
    (List.all_eq_true.mp eightExcludedDiagrams_inadmissible) D hmem
  rw [hadm] at hinadm
  exact Bool.noConfusion hinadm

theorem not_realizable_figC2_1 :
    ¬ ∃ (Γ : Fin 5 → ℝ) (Λ : ℂ) (S : SingularSequence Γ Λ),
        (∀ i, Γ i ≠ 0) ∧ DiagramIso S.diagram figC2_1 :=
  not_realizable_of_mem_eightExcludedDiagrams (by simp [eightExcludedDiagrams])

theorem not_realizable_figC3_1 :
    ¬ ∃ (Γ : Fin 5 → ℝ) (Λ : ℂ) (S : SingularSequence Γ Λ),
        (∀ i, Γ i ≠ 0) ∧ DiagramIso S.diagram figC3_1 :=
  not_realizable_of_mem_eightExcludedDiagrams (by simp [eightExcludedDiagrams])

theorem not_realizable_figC3_2 :
    ¬ ∃ (Γ : Fin 5 → ℝ) (Λ : ℂ) (S : SingularSequence Γ Λ),
        (∀ i, Γ i ≠ 0) ∧ DiagramIso S.diagram figC3_2 :=
  not_realizable_of_mem_eightExcludedDiagrams (by simp [eightExcludedDiagrams])

theorem not_realizable_figC4_1_2 :
    ¬ ∃ (Γ : Fin 5 → ℝ) (Λ : ℂ) (S : SingularSequence Γ Λ),
        (∀ i, Γ i ≠ 0) ∧ DiagramIso S.diagram figC4_1_2 :=
  not_realizable_of_mem_eightExcludedDiagrams (by simp [eightExcludedDiagrams])

theorem not_realizable_figC4_1_4 :
    ¬ ∃ (Γ : Fin 5 → ℝ) (Λ : ℂ) (S : SingularSequence Γ Λ),
        (∀ i, Γ i ≠ 0) ∧ DiagramIso S.diagram figC4_1_4 :=
  not_realizable_of_mem_eightExcludedDiagrams (by simp [eightExcludedDiagrams])

theorem not_realizable_figC4_2_4 :
    ¬ ∃ (Γ : Fin 5 → ℝ) (Λ : ℂ) (S : SingularSequence Γ Λ),
        (∀ i, Γ i ≠ 0) ∧ DiagramIso S.diagram figC4_2_4 :=
  not_realizable_of_mem_eightExcludedDiagrams (by simp [eightExcludedDiagrams])

theorem not_realizable_figC5_2_3 :
    ¬ ∃ (Γ : Fin 5 → ℝ) (Λ : ℂ) (S : SingularSequence Γ Λ),
        (∀ i, Γ i ≠ 0) ∧ DiagramIso S.diagram figC5_2_3 :=
  not_realizable_of_mem_eightExcludedDiagrams (by simp [eightExcludedDiagrams])

theorem not_realizable_figC6_1_2 :
    ¬ ∃ (Γ : Fin 5 → ℝ) (Λ : ℂ) (S : SingularSequence Γ Λ),
        (∀ i, Γ i ≠ 0) ∧ DiagramIso S.diagram figC6_1_2 :=
  not_realizable_of_mem_eightExcludedDiagrams (by simp [eightExcludedDiagrams])

/-- Explicit bitmask identification of the diagram of `robertsSingularSequence`. -/
theorem robertsSingularSequence_diagram_eq :
    robertsSingularSequence.diagram = mkDiagram5 40 513 27 27 := by
  obtain ⟨hz_lt, hw_lt, hzc, hwc⟩ := robertsSingularSequence_diagram_spec
  ext j k
  · rcases lt_trichotomy j k with hlt | rfl | hgt
    · rw [hz_lt j k hlt]
      fin_cases j <;> fin_cases k <;> try exact absurd hlt (by decide)
      all_goals decide
    · exact (robertsSingularSequence.diagram.zStroke_irrefl j).trans
        (decodeStroke5_irrefl 40 j).symm
    · rw [robertsSingularSequence.diagram.zStroke_symm, hz_lt k j hgt, mkDiagram5_zStroke,
        decodeStroke5_symm]
      fin_cases j <;> fin_cases k <;> try exact absurd hgt (by decide)
      all_goals decide
  · rcases lt_trichotomy j k with hlt | rfl | hgt
    · rw [hw_lt j k hlt]
      fin_cases j <;> fin_cases k <;> try exact absurd hlt (by decide)
      all_goals decide
    · exact (robertsSingularSequence.diagram.wStroke_irrefl j).trans
        (decodeStroke5_irrefl 513 j).symm
    · rw [robertsSingularSequence.diagram.wStroke_symm, hw_lt k j hgt, mkDiagram5_wStroke,
        decodeStroke5_symm]
      fin_cases j <;> fin_cases k <;> try exact absurd hgt (by decide)
      all_goals decide
  · rw [hzc j]
    fin_cases j <;> decide
  · rw [hwc j]
    fin_cases j <;> decide

/-- **Section 5.2 Realizability Witness** (line 858): Roberts' rational five-vortex continuum
realizes the unique surviving $C = 2$ diagram `figC2_2` (Figure 3, right). -/
theorem robertsSingularSequence_diagramIso_figC2_2 :
    DiagramIso robertsSingularSequence.diagram figC2_2 :=
  ⟨permByCode5 41, true, by
    rw [robertsSingularSequence_diagram_eq, mkDiagram5_act]
    decide⟩

/-! ### Pairwise Non-Isomorphism and Per-$C$ Distribution of `thirtyOnePossibleDiagrams` -/

/-- Vertex-level structural code used to build a fast $S_5 \times \mathbb{Z}_2$ orbit invariant. -/
def vertexHashZ5 (D : TwoColoredDiagram 5) (i : Fin 5) : Nat :=
  let dz := ((List.finRange 5).filter (fun j ↦ D.zStroke i j)).length
  let dw := ((List.finRange 5).filter (fun j ↦ D.wStroke i j)).length
  let dzw := ((List.finRange 5).filter (fun j ↦ D.zStroke i j && D.wStroke i j)).length
  let cz := if D.zCircle i then 1 else 0
  let cw := if D.wCircle i then 1 else 0
  let x := dz + 5 * dw + 25 * dzw + 125 * cz + 250 * cw + 1
  x ^ 3 + 1000003 * x ^ 2 + 999983 * x

/-- Sum of `vertexHashZ5` over all 5 vertices. -/
def totalHashZ5 (D : TwoColoredDiagram 5) : Nat :=
  vertexHashZ5 D 0 + vertexHashZ5 D 1 + vertexHashZ5 D 2 + vertexHashZ5 D 3 + vertexHashZ5 D 4

/-- Unordered pair `(min H_z H_w, max H_z H_w)` invariant under $S_5 \times \mathbb{Z}_2$. -/
def diagramInvariant5 (D : TwoColoredDiagram 5) : Nat × Nat :=
  let hz := totalHashZ5 D
  let hw := totalHashZ5 D.swapZW
  (min hz hw, max hz hw)

private theorem filter_length_permute5 (f : Fin 5 → Bool) (σ : Equiv.Perm (Fin 5)) :
    ((List.finRange 5).filter (fun j ↦ f (σ j))).length =
      ((List.finRange 5).filter f).length := by
  have h1 : ((List.finRange 5).filter (fun j ↦ f (σ j))).length =
      (Finset.univ.filter (fun j ↦ f (σ j) = true)).card := by
    have hs : Finset.univ.filter (fun j ↦ f (σ j) = true) =
        ((List.finRange 5).filter (fun j ↦ f (σ j))).toFinset := by
      ext j; simp
    rw [hs, List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
  have h2 : ((List.finRange 5).filter f).length =
      (Finset.univ.filter (fun j ↦ f j = true)).card := by
    have hs : Finset.univ.filter (fun j ↦ f j = true) =
        ((List.finRange 5).filter f).toFinset := by
      ext j; simp
    rw [hs, List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
  rw [h1, h2]
  exact Finset.card_bij (fun j _ ↦ σ j)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun k hk ↦ ⟨σ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [σ.apply_symm_apply]; exact (Finset.mem_filter.mp hk).2⟩, σ.apply_symm_apply k⟩)

private theorem totalHashZ5_permute (σ : Equiv.Perm (Fin 5)) (D : TwoColoredDiagram 5) :
    totalHashZ5 (D.permute σ) = totalHashZ5 D := by
  have hv : ∀ i : Fin 5, vertexHashZ5 (D.permute σ) i = vertexHashZ5 D (σ i) := by
    intro i
    dsimp only [vertexHashZ5, TwoColoredDiagram.permute_zStroke, TwoColoredDiagram.permute_wStroke,
      TwoColoredDiagram.permute_zCircle, TwoColoredDiagram.permute_wCircle]
    rw [filter_length_permute5 (fun j ↦ D.zStroke (σ i) j) σ,
      filter_length_permute5 (fun j ↦ D.wStroke (σ i) j) σ,
      filter_length_permute5 (fun j ↦ D.zStroke (σ i) j && D.wStroke (σ i) j) σ]
    rfl
  have hsum : ∀ f : Fin 5 → Nat, f 0 + f 1 + f 2 + f 3 + f 4 = ∑ i : Fin 5, f i := fun f ↦ by
    rw [Fin.sum_univ_five]
  dsimp only [totalHashZ5]
  rw [hsum (vertexHashZ5 (D.permute σ)), hsum (vertexHashZ5 D)]
  simp only [hv]
  exact Equiv.sum_comp σ (vertexHashZ5 D)

theorem DiagramIso.diagramInvariant5_eq {D₁ D₂ : TwoColoredDiagram 5} (h : DiagramIso D₁ D₂) :
    diagramInvariant5 D₁ = diagramInvariant5 D₂ := by
  obtain ⟨σ, swap, rfl⟩ := h
  cases swap
  · rw [TwoColoredDiagram.act_false]
    dsimp [diagramInvariant5]
    rw [totalHashZ5_permute σ D₁, TwoColoredDiagram.permute_swapZW,
      totalHashZ5_permute σ D₁.swapZW]
  · rw [TwoColoredDiagram.act_true]
    dsimp [diagramInvariant5]
    rw [TwoColoredDiagram.swapZW_swapZW, totalHashZ5_permute σ D₁,
      TwoColoredDiagram.permute_swapZW, totalHashZ5_permute σ D₁.swapZW,
      Nat.min_comm, Nat.max_comm]

theorem thirtyOnePossibleDiagrams_invariants_nodup :
    (thirtyOnePossibleDiagrams.map diagramInvariant5).Nodup := by
  decide

/-- All 31 surviving diagrams in `thirtyOnePossibleDiagrams` belong to pairwise distinct
$S_5 \times \mathbb{Z}_2$ isomorphism classes. -/
theorem thirtyOnePossibleDiagrams_pairwise_not_iso {i j : Fin 31} (hij : i ≠ j) :
    ¬ DiagramIso (thirtyOnePossibleDiagrams[i.val]) (thirtyOnePossibleDiagrams[j.val]) := by
  intro hiso
  have heq := hiso.diagramInvariant5_eq
  have hnodup := List.nodup_iff_injective_get.mp thirtyOnePossibleDiagrams_invariants_nodup
  have hi : i.val < (thirtyOnePossibleDiagrams.map diagramInvariant5).length := by simp [i.isLt]
  have hj : j.val < (thirtyOnePossibleDiagrams.map diagramInvariant5).length := by simp [j.isLt]
  have hget : (thirtyOnePossibleDiagrams.map diagramInvariant5).get ⟨i.val, hi⟩ =
      (thirtyOnePossibleDiagrams.map diagramInvariant5).get ⟨j.val, hj⟩ := by
    simpa using heq
  have hidx := congrArg Fin.val (hnodup hget)
  exact hij (Fin.ext hidx)

/-- Per-$C$ orbit counts `(4, 1, 0, 10, 5, 8, 1, 2)` across $C \in \{0, 2, 3, 4, 5, 6, 7, 8\}$
matching Subsections 5.1–5.8 of the paper. -/
theorem thirtyOnePossibleDiagrams_count_by_C :
    ([0, 2, 3, 4, 5, 6, 7, 8].map fun c ↦
      (thirtyOnePossibleDiagrams.filter (fun D ↦ D.maxBicoloredStrokes == c)).length) =
    [4, 1, 0, 10, 5, 8, 1, 2] := by
  decide

/-! ### Main Exhaustive Classification Theorem (Sections 5 & 6) -/

/-- Decidable check that a 10-bit mask `g` defines a nonempty transitive relation on `Fin 5`. -/
def isValidGraphMask5 (g : Nat) : Bool :=
  ((List.finRange 5).any fun i ↦ (List.finRange 5).any fun j ↦ decodeStroke5 g i j) &&
  ((List.finRange 5).all fun i ↦ (List.finRange 5).all fun j ↦ (List.finRange 5).all fun k ↦
    if decide (i ≠ k) && decodeStroke5 g i j && decodeStroke5 g j k then
      decodeStroke5 g i k
    else
      true)

/-- Decidable check of Rules I.1, I.2, II, and IV.1 on `(gz, gw, cz)`. -/
def validCircleIV1 (gz gw cz : Nat) : Bool :=
  ((List.finRange 5).all fun i ↦
    let nbrs := (List.finRange 5).filter (fun j ↦ decodeStroke5 gz i j)
    (!decodeCircle5 cz i || decide (0 < nbrs.length)) &&
      (!decide (nbrs.length = 1) || decodeCircle5 cz i)) &&
  ((List.finRange 5).all fun i ↦ (List.finRange 5).all fun j ↦
    if decodeStroke5 gw i j then decodeCircle5 cz i == decodeCircle5 cz j else true) &&
  ((List.finRange 32).all fun m ↦
    if isIsolatedMask5 (decodeStroke5 gz) m.val then
      let cCnt := ((List.finRange 5).filter
        (fun i ↦ inMask5 m.val i && decodeCircle5 cz i)).length
      decide (cCnt ≠ 1)
    else
      true)

private theorem basicOneColorRules5_mkDiagram5_iff (gz gw cz cw : Nat) :
    BasicOneColorRules5 (mkDiagram5 gz gw cz cw) = true ↔
      isValidGraphMask5 gz = true ∧ validCircleIV1 gz gw cz = true := by
  rw [BasicOneColorRules5_def]
  simp only [isValidGraphMask5, validCircleIV1, mkDiagram5, Bool.and_eq_true, and_assoc]
  rfl

private def reps6 : List Nat :=
  [1, 19, 20, 183, 184, 1023]

private def validGraphMasks5 : List Nat :=
  [1, 2, 4, 8, 16, 19, 20, 24, 32, 34, 37, 40, 64, 66, 68, 73, 128, 129, 134, 136, 176, 183,
   184, 192, 198, 201, 256, 257, 260, 266, 288, 293, 298, 336, 340, 347, 512, 513, 514, 524,
   528, 531, 540, 608, 610, 621, 896, 897, 910, 1008, 1023]

private def stage1aTable : List (Nat × Nat × Nat) :=
  [(1, 0, 0), (2, 0, 5), (4, 0, 10), (8, 0, 15), (16, 0, 2), (19, 1, 0), (20, 2, 0),
   (24, 2, 60), (32, 0, 3), (34, 2, 1), (37, 1, 20), (40, 2, 41), (64, 0, 4), (66, 2, 61),
   (68, 2, 40), (73, 1, 40), (128, 0, 8), (129, 2, 2), (134, 1, 10), (136, 2, 17),
   (176, 1, 3), (183, 3, 0), (184, 4, 0), (192, 2, 14), (198, 4, 1), (201, 4, 43),
   (256, 0, 9), (257, 2, 62), (260, 2, 15), (266, 1, 15), (288, 2, 16), (293, 4, 2),
   (298, 4, 18), (336, 1, 4), (340, 4, 60), (347, 3, 60), (512, 0, 14), (513, 2, 44),
   (514, 2, 19), (524, 1, 35), (528, 2, 4), (531, 4, 3), (540, 4, 17), (608, 1, 24),
   (610, 4, 40), (621, 3, 40), (896, 1, 14), (897, 4, 15), (910, 3, 15), (1008, 3, 4),
   (1023, 5, 0)]

private def reps47 : List (Nat × Nat) :=
  [(1, 1), (1, 2), (1, 19), (1, 20), (1, 128), (1, 129), (1, 134), (1, 136), (1, 183),
   (1, 184), (1, 201), (1, 896), (1, 897), (1, 910), (1, 1023), (19, 19), (19, 20), (19, 37),
   (19, 40), (19, 183), (19, 184), (19, 513), (19, 524), (19, 531), (19, 540), (19, 621),
   (19, 1023), (20, 20), (20, 24), (20, 34), (20, 40), (20, 183), (20, 184), (20, 201),
   (20, 340), (20, 347), (20, 1023), (183, 183), (183, 184), (183, 201), (183, 347),
   (183, 1023), (184, 184), (184, 198), (184, 201), (184, 1023), (1023, 1023)]

private def stage1bSubtable : Nat → List (Nat × Nat × Nat × Nat × Nat × Bool)
  | 1 =>
    [(1, 1, 1, 1, 0, false), (1, 2, 1, 2, 0, false), (1, 4, 1, 2, 20, false),
     (1, 8, 1, 2, 40, false), (1, 16, 1, 2, 1, false), (1, 19, 1, 19, 0, false),
     (1, 20, 1, 20, 0, false), (1, 24, 1, 20, 60, false), (1, 32, 1, 2, 21, false),
     (1, 34, 1, 20, 1, false), (1, 37, 1, 19, 20, false), (1, 40, 1, 20, 41, false),
     (1, 64, 1, 2, 41, false), (1, 66, 1, 20, 61, false), (1, 68, 1, 20, 40, false),
     (1, 73, 1, 19, 40, false), (1, 128, 1, 128, 0, false), (1, 129, 1, 129, 0, false),
     (1, 134, 1, 134, 0, false), (1, 136, 1, 136, 0, false), (1, 176, 1, 134, 1, false),
     (1, 183, 1, 183, 0, false), (1, 184, 1, 184, 0, false), (1, 192, 1, 136, 1, false),
     (1, 198, 1, 184, 1, false), (1, 201, 1, 201, 0, false), (1, 256, 1, 128, 60, false),
     (1, 257, 1, 129, 60, false), (1, 260, 1, 136, 60, false), (1, 266, 1, 134, 60, false),
     (1, 288, 1, 136, 61, false), (1, 293, 1, 201, 60, false), (1, 298, 1, 184, 61, false),
     (1, 336, 1, 134, 61, false), (1, 340, 1, 184, 60, false), (1, 347, 1, 183, 60, false),
     (1, 512, 1, 128, 40, false), (1, 513, 1, 129, 40, false), (1, 514, 1, 136, 40, false),
     (1, 524, 1, 134, 40, false), (1, 528, 1, 136, 41, false), (1, 531, 1, 201, 40, false),
     (1, 540, 1, 184, 41, false), (1, 608, 1, 134, 41, false), (1, 610, 1, 184, 40, false),
     (1, 621, 1, 183, 40, false), (1, 896, 1, 896, 0, false), (1, 897, 1, 897, 0, false),
     (1, 910, 1, 910, 0, false), (1, 1008, 1, 910, 1, false), (1, 1023, 1, 1023, 0, false)]
  | 19 =>
    [(19, 1, 1, 19, 0, true), (19, 2, 1, 19, 5, true), (19, 4, 1, 134, 10, true),
     (19, 8, 1, 134, 75, true), (19, 16, 1, 19, 2, true), (19, 19, 19, 19, 0, false),
     (19, 20, 19, 20, 0, false), (19, 24, 19, 20, 60, false), (19, 32, 1, 134, 11, true),
     (19, 34, 19, 20, 1, false), (19, 37, 19, 37, 0, false), (19, 40, 19, 40, 0, false),
     (19, 64, 1, 134, 76, true), (19, 66, 19, 20, 61, false), (19, 68, 19, 40, 1, false),
     (19, 73, 19, 37, 60, false), (19, 128, 1, 134, 12, true), (19, 129, 19, 20, 2, false),
     (19, 134, 19, 37, 5, false), (19, 136, 19, 40, 5, false), (19, 176, 19, 37, 2, false),
     (19, 183, 19, 183, 0, false), (19, 184, 19, 184, 0, false), (19, 192, 19, 40, 6, false),
     (19, 198, 19, 184, 1, false), (19, 201, 19, 184, 62, false), (19, 256, 1, 134, 77, true),
     (19, 257, 19, 20, 62, false), (19, 260, 19, 40, 7, false), (19, 266, 19, 37, 65, false),
     (19, 288, 19, 40, 2, false), (19, 293, 19, 184, 2, false), (19, 298, 19, 184, 61, false),
     (19, 336, 19, 37, 62, false), (19, 340, 19, 184, 60, false), (19, 347, 19, 183, 60, false),
     (19, 512, 1, 896, 14, true), (19, 513, 19, 513, 0, false), (19, 514, 19, 513, 5, false),
     (19, 524, 19, 524, 0, false), (19, 528, 19, 513, 2, false), (19, 531, 19, 531, 0, false),
     (19, 540, 19, 540, 0, false), (19, 608, 19, 524, 1, false), (19, 610, 19, 540, 1, false),
     (19, 621, 19, 621, 0, false), (19, 896, 19, 524, 2, false), (19, 897, 19, 540, 2, false),
     (19, 910, 19, 621, 5, false), (19, 1008, 19, 621, 2, false),
     (19, 1023, 19, 1023, 0, false)]
  | 20 =>
    [(20, 1, 1, 20, 0, true), (20, 2, 1, 20, 5, true),
     (20, 4, 1, 129, 10, true), (20, 8, 1, 136, 75, true), (20, 16, 1, 129, 2, true),
     (20, 19, 19, 20, 0, true), (20, 20, 20, 20, 0, false), (20, 24, 20, 24, 0, false),
     (20, 32, 1, 20, 3, true), (20, 34, 20, 34, 0, false), (20, 37, 19, 20, 21, true),
     (20, 40, 20, 40, 0, false), (20, 64, 1, 136, 56, true), (20, 66, 20, 40, 21, false),
     (20, 68, 20, 24, 21, false), (20, 73, 19, 40, 41, true), (20, 128, 1, 20, 8, true),
     (20, 129, 20, 34, 3, false), (20, 134, 19, 20, 12, true), (20, 136, 20, 40, 5, false),
     (20, 176, 19, 20, 3, true), (20, 183, 20, 183, 0, false), (20, 184, 20, 184, 0, false),
     (20, 192, 20, 40, 31, false), (20, 198, 20, 184, 21, false), (20, 201, 20, 201, 0, false),
     (20, 256, 1, 136, 17, true), (20, 257, 20, 40, 27, false), (20, 260, 20, 24, 12, false),
     (20, 266, 19, 40, 47, true), (20, 288, 20, 40, 12, false), (20, 293, 20, 184, 12, false),
     (20, 298, 20, 201, 5, false), (20, 336, 19, 513, 42, true), (20, 340, 20, 340, 0, false),
     (20, 347, 20, 347, 0, false), (20, 512, 1, 136, 78, true), (20, 513, 20, 40, 3, false),
     (20, 514, 20, 40, 8, false), (20, 524, 19, 513, 50, true), (20, 528, 20, 24, 3, false),
     (20, 531, 20, 184, 3, false), (20, 540, 20, 340, 12, false), (20, 608, 19, 40, 51, true),
     (20, 610, 20, 201, 3, false), (20, 621, 20, 347, 21, false), (20, 896, 19, 40, 108, true),
     (20, 897, 20, 201, 8, false), (20, 910, 20, 347, 12, false), (20, 1008, 20, 347, 3, false),
     (20, 1023, 20, 1023, 0, false)]
  | 183 =>
    [(183, 1, 1, 183, 0, true), (183, 2, 1, 183, 5, true),
     (183, 4, 1, 183, 10, true), (183, 8, 1, 910, 15, true), (183, 16, 1, 183, 2, true),
     (183, 19, 19, 183, 0, true), (183, 20, 20, 183, 0, true), (183, 24, 20, 347, 60, true),
     (183, 32, 1, 183, 3, true), (183, 34, 20, 183, 1, true), (183, 37, 19, 183, 20, true),
     (183, 40, 20, 347, 80, true), (183, 64, 1, 910, 16, true), (183, 66, 20, 347, 61, true),
     (183, 68, 20, 347, 81, true), (183, 73, 19, 621, 40, true), (183, 128, 1, 183, 8, true),
     (183, 129, 20, 183, 2, true), (183, 134, 19, 183, 10, true), (183, 136, 20, 347, 70, true),
     (183, 176, 19, 183, 3, true), (183, 183, 183, 183, 0, false),
     (183, 184, 183, 184, 0, false), (183, 192, 20, 347, 71, true),
     (183, 198, 183, 184, 1, false), (183, 201, 183, 201, 0, false),
     (183, 256, 1, 910, 17, true), (183, 257, 20, 347, 62, true), (183, 260, 20, 347, 72, true),
     (183, 266, 19, 621, 45, true), (183, 288, 20, 347, 82, true),
     (183, 293, 183, 184, 2, false), (183, 298, 183, 201, 5, false),
     (183, 336, 19, 621, 42, true), (183, 340, 183, 201, 2, false),
     (183, 347, 183, 347, 0, false), (183, 512, 1, 910, 18, true),
     (183, 513, 20, 347, 83, true), (183, 514, 20, 347, 73, true),
     (183, 524, 19, 621, 50, true), (183, 528, 20, 347, 63, true),
     (183, 531, 183, 184, 3, false), (183, 540, 183, 201, 10, false),
     (183, 608, 19, 621, 43, true), (183, 610, 183, 201, 3, false),
     (183, 621, 183, 347, 20, false), (183, 896, 19, 621, 48, true),
     (183, 897, 183, 201, 8, false), (183, 910, 183, 347, 10, false),
     (183, 1008, 183, 347, 3, false), (183, 1023, 183, 1023, 0, false)]
  | 184 =>
    [(184, 1, 1, 184, 0, true), (184, 2, 1, 184, 5, true), (184, 4, 1, 184, 10, true),
     (184, 8, 1, 897, 15, true), (184, 16, 1, 201, 62, true), (184, 19, 19, 184, 0, true),
     (184, 20, 20, 184, 0, true), (184, 24, 20, 340, 60, true), (184, 32, 1, 201, 43, true),
     (184, 34, 20, 184, 20, true), (184, 37, 19, 184, 20, true), (184, 40, 20, 340, 80, true),
     (184, 64, 1, 184, 4, true), (184, 66, 20, 201, 66, true), (184, 68, 20, 201, 43, true),
     (184, 73, 19, 540, 41, true), (184, 128, 1, 201, 48, true), (184, 129, 20, 184, 10, true),
     (184, 134, 19, 184, 10, true), (184, 136, 20, 340, 70, true), (184, 176, 19, 531, 3, true),
     (184, 183, 183, 184, 0, true), (184, 184, 184, 184, 0, false),
     (184, 192, 20, 184, 14, true), (184, 198, 184, 198, 0, false),
     (184, 201, 184, 201, 0, false), (184, 256, 1, 184, 9, true), (184, 257, 20, 201, 62, true),
     (184, 260, 20, 201, 48, true), (184, 266, 19, 540, 17, true),
     (184, 288, 20, 184, 24, true), (184, 293, 184, 198, 5, false),
     (184, 298, 184, 201, 5, false), (184, 336, 19, 184, 4, true),
     (184, 340, 184, 198, 14, false), (184, 347, 183, 201, 62, true),
     (184, 512, 1, 184, 14, true), (184, 513, 20, 201, 51, true), (184, 514, 20, 201, 88, true),
     (184, 524, 19, 540, 38, true), (184, 528, 20, 184, 4, true),
     (184, 531, 184, 198, 10, false), (184, 540, 184, 201, 10, false),
     (184, 608, 19, 184, 24, true), (184, 610, 184, 198, 9, false),
     (184, 621, 183, 201, 43, true), (184, 896, 19, 184, 14, true),
     (184, 897, 184, 198, 4, false), (184, 910, 183, 201, 48, true),
     (184, 1008, 183, 184, 4, true), (184, 1023, 184, 1023, 0, false)]
  | 1023 =>
    [(1023, 1, 1, 1023, 0, true), (1023, 2, 1, 1023, 5, true), (1023, 4, 1, 1023, 10, true),
     (1023, 8, 1, 1023, 15, true), (1023, 16, 1, 1023, 2, true), (1023, 19, 19, 1023, 0, true),
     (1023, 20, 20, 1023, 0, true), (1023, 24, 20, 1023, 60, true),
     (1023, 32, 1, 1023, 3, true), (1023, 34, 20, 1023, 1, true),
     (1023, 37, 19, 1023, 20, true), (1023, 40, 20, 1023, 41, true),
     (1023, 64, 1, 1023, 4, true), (1023, 66, 20, 1023, 61, true),
     (1023, 68, 20, 1023, 40, true), (1023, 73, 19, 1023, 40, true),
     (1023, 128, 1, 1023, 8, true), (1023, 129, 20, 1023, 2, true),
     (1023, 134, 19, 1023, 10, true), (1023, 136, 20, 1023, 17, true),
     (1023, 176, 19, 1023, 3, true), (1023, 183, 183, 1023, 0, true),
     (1023, 184, 184, 1023, 0, true), (1023, 192, 20, 1023, 14, true),
     (1023, 198, 184, 1023, 1, true), (1023, 201, 184, 1023, 43, true),
     (1023, 256, 1, 1023, 9, true), (1023, 257, 20, 1023, 62, true),
     (1023, 260, 20, 1023, 15, true), (1023, 266, 19, 1023, 15, true),
     (1023, 288, 20, 1023, 16, true), (1023, 293, 184, 1023, 2, true),
     (1023, 298, 184, 1023, 18, true), (1023, 336, 19, 1023, 4, true),
     (1023, 340, 184, 1023, 60, true), (1023, 347, 183, 1023, 60, true),
     (1023, 512, 1, 1023, 14, true), (1023, 513, 20, 1023, 44, true),
     (1023, 514, 20, 1023, 19, true), (1023, 524, 19, 1023, 35, true),
     (1023, 528, 20, 1023, 4, true), (1023, 531, 184, 1023, 3, true),
     (1023, 540, 184, 1023, 17, true), (1023, 608, 19, 1023, 24, true),
     (1023, 610, 184, 1023, 40, true), (1023, 621, 183, 1023, 40, true),
     (1023, 896, 19, 1023, 14, true), (1023, 897, 184, 1023, 15, true),
     (1023, 910, 183, 1023, 15, true), (1023, 1008, 183, 1023, 4, true),
     (1023, 1023, 1023, 1023, 0, false)]
  | _ => []

private def cands81 : List (Nat × Nat × Nat × Nat) :=
  [(1, 1, 3, 3), (1, 128, 3, 12), (1, 129, 3, 15), (1, 896, 3, 0), (1, 896, 3, 12),
   (1, 896, 3, 20), (1, 896, 3, 24), (1, 896, 3, 28), (1, 897, 3, 3), (1, 897, 3, 15),
   (1, 897, 3, 23), (1, 897, 3, 27), (1, 897, 3, 31), (19, 19, 0, 0), (19, 19, 0, 7),
   (19, 19, 7, 0), (19, 19, 7, 7), (19, 20, 0, 15), (19, 20, 6, 15), (19, 37, 0, 0),
   (19, 183, 0, 0), (19, 183, 0, 7), (19, 183, 0, 15), (19, 184, 0, 23), (19, 184, 0, 31),
   (19, 524, 0, 0), (19, 524, 0, 24), (19, 524, 6, 0), (19, 524, 6, 24), (19, 531, 0, 24),
   (19, 531, 0, 31), (19, 531, 7, 24), (19, 531, 7, 31), (19, 540, 0, 15), (19, 540, 0, 23),
   (19, 540, 0, 31), (19, 540, 6, 15), (19, 540, 6, 23), (19, 540, 6, 31), (19, 621, 0, 0),
   (19, 621, 0, 24), (19, 1023, 0, 0), (19, 1023, 0, 7), (19, 1023, 0, 15), (19, 1023, 0, 23),
   (19, 1023, 0, 24), (19, 1023, 0, 31), (20, 20, 15, 15), (20, 34, 15, 15), (20, 183, 15, 0),
   (20, 183, 15, 6), (20, 183, 15, 9), (20, 183, 15, 15), (183, 183, 0, 0), (183, 183, 0, 15),
   (183, 183, 15, 0), (183, 183, 15, 15), (183, 184, 0, 31), (183, 184, 14, 31),
   (183, 201, 0, 15), (183, 201, 0, 31), (183, 201, 12, 15), (183, 201, 12, 31),
   (183, 347, 0, 0), (183, 1023, 0, 0), (183, 1023, 0, 15), (183, 1023, 0, 31),
   (184, 184, 17, 17), (184, 184, 17, 31), (184, 184, 31, 17), (184, 184, 31, 31),
   (184, 198, 31, 31), (184, 201, 31, 31), (184, 1023, 31, 0), (184, 1023, 31, 14),
   (184, 1023, 31, 17), (184, 1023, 31, 31), (1023, 1023, 0, 0), (1023, 1023, 0, 31),
   (1023, 1023, 31, 0), (1023, 1023, 31, 31)]

private def surviving35Table : List (Nat × Nat × Nat × Nat × Nat × Nat × Bool) :=
  [(1, 128, 3, 12, 9, 0, false), (1, 896, 3, 0, 0, 0, false), (1, 896, 3, 12, 1, 0, false),
   (1, 896, 3, 20, 1, 60, false), (1, 896, 3, 24, 1, 40, false),
   (1, 896, 3, 28, 10, 0, false), (19, 19, 0, 0, 12, 0, false), (19, 37, 0, 0, 14, 10, false),
   (19, 183, 0, 15, 5, 0, true), (19, 184, 0, 31, 15, 21, true), (19, 524, 0, 0, 17, 0, true),
   (19, 524, 0, 24, 3, 0, true), (19, 524, 6, 0, 3, 35, false), (19, 524, 6, 24, 18, 0, true),
   (19, 531, 0, 24, 2, 0, true), (19, 621, 0, 0, 19, 55, false),
   (19, 621, 0, 24, 7, 55, false), (19, 1023, 0, 0, 24, 0, true),
   (19, 1023, 0, 15, 22, 0, true), (19, 1023, 0, 23, 22, 60, true),
   (19, 1023, 0, 24, 25, 0, true), (19, 1023, 0, 31, 23, 0, true),
   (20, 34, 15, 15, 11, 3, true), (183, 183, 0, 0, 21, 0, false),
   (183, 184, 14, 31, 6, 3, false), (183, 201, 0, 31, 20, 5, true),
   (183, 347, 0, 0, 27, 0, false), (183, 1023, 0, 31, 28, 0, true),
   (184, 184, 31, 31, 13, 3, false), (184, 198, 31, 31, 16, 2, true),
   (184, 201, 31, 31, 4, 11, true), (184, 1023, 31, 14, 8, 3, true),
   (184, 1023, 31, 31, 26, 3, true), (1023, 1023, 0, 0, 29, 0, false),
   (1023, 1023, 31, 31, 30, 0, false)]

private def excluded46List : List (Nat × Nat × Nat × Nat) :=
  [(1, 1, 3, 3), (1, 129, 3, 15), (1, 897, 3, 3), (1, 897, 3, 15), (1, 897, 3, 23),
   (1, 897, 3, 27), (1, 897, 3, 31), (19, 19, 0, 7), (19, 19, 7, 0), (19, 19, 7, 7),
   (19, 20, 0, 15), (19, 20, 6, 15), (19, 183, 0, 0), (19, 183, 0, 7), (19, 184, 0, 23),
   (19, 531, 0, 31), (19, 531, 7, 24), (19, 531, 7, 31), (19, 540, 0, 15), (19, 540, 0, 23),
   (19, 540, 0, 31), (19, 540, 6, 15), (19, 540, 6, 23), (19, 540, 6, 31), (19, 1023, 0, 7),
   (20, 20, 15, 15), (20, 183, 15, 0), (20, 183, 15, 6), (20, 183, 15, 9), (20, 183, 15, 15),
   (183, 183, 0, 15), (183, 183, 15, 0), (183, 183, 15, 15), (183, 184, 0, 31),
   (183, 201, 0, 15), (183, 201, 12, 15), (183, 201, 12, 31), (183, 1023, 0, 0),
   (183, 1023, 0, 15), (184, 184, 17, 17), (184, 184, 17, 31), (184, 184, 31, 17),
   (184, 1023, 31, 0), (184, 1023, 31, 17), (1023, 1023, 0, 31), (1023, 1023, 31, 0)]

private theorem validGraphMasks5_complete :
    ((List.finRange 32).all fun hi ↦
      (List.finRange 32).all fun lo ↦
        let g := 32 * hi.val + lo.val
        !isValidGraphMask5 g || decide (g ∈ validGraphMasks5)) = true := by
  decide

private theorem mem_validGraphMasks5 {g : Nat} (hlt : g < 1024)
    (hval : isValidGraphMask5 g = true) : g ∈ validGraphMasks5 := by
  let hi : Fin 32 := ⟨g / 32, by omega⟩
  let lo : Fin 32 := ⟨g % 32, by omega⟩
  have h1 := (List.all_eq_true.mp validGraphMasks5_complete) hi (List.mem_finRange hi)
  have h2 := (List.all_eq_true.mp h1) lo (List.mem_finRange lo)
  have hg : 32 * hi.val + lo.val = g := by dsimp [hi, lo]; omega
  dsimp only at h2
  rw [hg, hval, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h2
  exact h2

private theorem stage1aTable_keys :
    validGraphMasks5.all (fun g ↦ stage1aTable.any (fun e ↦ e.1 == g)) = true := by
  decide

private theorem stage1aTable_spec :
    stage1aTable.all (fun e ↦
      match reps6[e.2.1]? with
      | some r => decide (r ∈ reps6) && (permGraph5 e.2.2 e.1 == r)
      | none => false) = true := by
  decide

private theorem stage1bTable_keys :
    reps6.all (fun r ↦ validGraphMasks5.all (fun gw ↦
      (stage1bSubtable r).any (fun e ↦ (e.1 == r) && (e.2.1 == gw)))) = true := by
  decide

private theorem stage1bTable_spec :
    reps6.all (fun r0 ↦ (stage1bSubtable r0).all (fun e ↦
      let r := e.1
      let gw := e.2.1
      let rz := e.2.2.1
      let rw := e.2.2.2.1
      let p := e.2.2.2.2.1
      let sw := e.2.2.2.2.2
      reps47.any (fun q ↦ (q.1 == rz) && (q.2 == rw)) &&
        if sw then
          (permGraph5 p gw == rz) && (permGraph5 p r == rw)
        else
          (permGraph5 p r == rz) && (permGraph5 p gw == rw))) = true := by
  decide

private theorem cands81_complete :
    reps47.all (fun p ↦
      (List.finRange 32).all (fun cz ↦
        if validCircleIV1 p.1 p.2 cz.val then
          (List.finRange 32).all (fun cw ↦
            if validCircleIV1 p.2 p.1 cw.val then
              cands81.any (fun q ↦
                (q.1 == p.1) && (q.2.1 == p.2) &&
                  (q.2.2.1 == cz.val) && (q.2.2.2 == cw.val))
            else true)
        else true)) = true := by
  decide

private theorem cands81_partition :
    cands81.all (fun q ↦
      surviving35Table.any (fun e ↦
        (e.1 == q.1) && (e.2.1 == q.2.1) && (e.2.2.1 == q.2.2.1) && (e.2.2.2.1 == q.2.2.2)) ||
        decide (q ∈ excluded46List)) = true := by
  decide

private theorem excluded46_inadmissible :
    excluded46List.all (fun q ↦
      !AdmissibleFiveVortexDiagram (mkDiagram5 q.1 q.2.1 q.2.2.1 q.2.2.2)) = true := by
  decide

private theorem surviving35_spec :
    surviving35Table.all (fun e ↦
      let rz := e.1
      let rw := e.2.1
      let cz := e.2.2.1
      let cw := e.2.2.2.1
      let sIdx := e.2.2.2.2.1
      let p := e.2.2.2.2.2.1
      let sw := e.2.2.2.2.2.2
      match thirtyOnePossibleDiagrams[sIdx]? with
      | some D₀ =>
        decide (D₀ ∈ thirtyOnePossibleDiagrams) &&
          decide ((if sw then
              mkDiagram5 (permGraph5 p rw) (permGraph5 p rz)
                (permCircles5 p cw) (permCircles5 p cz)
            else
              mkDiagram5 (permGraph5 p rz) (permGraph5 p rw)
                (permCircles5 p cz) (permCircles5 p cw)) = D₀)
      | none => false) = true := by
  decide

/-- **Main Classification Theorem of `arXiv:2411.09715`** (Sections 5 & 6, lines 1348–1351):
For every singular sequence `S` of the planar five-vortex problem with nonzero real vorticities
($\forall i, \Gamma_i \neq 0$), there exists a **unique** diagram `D₀` in the 31-diagram list
`thirtyOnePossibleDiagrams` (Figures 15 & 16) such that `DiagramIso S.diagram D₀`. -/
theorem five_vortex_singular_sequence_diagram_classification {Γ : Fin 5 → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0) :
    ∃! D₀ : TwoColoredDiagram 5,
      D₀ ∈ thirtyOnePossibleDiagrams ∧ DiagramIso S.diagram D₀ := by
  -- Step 1: Extract codes of S.diagram and show gz ∈ validGraphMasks5
  let gz0 := encodeGraph5 S.diagram.zStroke
  let gw0 := encodeGraph5 S.diagram.wStroke
  let cz0 := encodeCircles5 S.diagram.zCircle
  let cw0 := encodeCircles5 S.diagram.wCircle
  have hD0_eq : mkDiagram5 gz0 gw0 cz0 cw0 = S.diagram := mkDiagram5_encode S.diagram
  have hadm0 : AdmissibleFiveVortexDiagram (mkDiagram5 gz0 gw0 cz0 cw0) = true := by
    rw [hD0_eq]; exact S.admissible_five_vortex_diagram hΓ
  have hbasic0 : BasicDiagramRules5 (mkDiagram5 gz0 gw0 cz0 cw0) = true :=
    (Bool.and_eq_true_iff.mp hadm0).1
  have hgz0_val : isValidGraphMask5 gz0 = true :=
    ((basicOneColorRules5_mkDiagram5_iff gz0 gw0 cz0 cw0).mp
      (Bool.and_eq_true_iff.mp hbasic0).1).1
  have hgz0_mem : gz0 ∈ validGraphMasks5 := mem_validGraphMasks5 (encodeGraph5_lt _) hgz0_val
  -- Step 2: Apply stage1aTable to normalize z-graph to r ∈ reps6
  have h1a_any : stage1aTable.any (fun e ↦ e.1 == gz0) = true :=
    (List.all_eq_true.mp stage1aTable_keys) gz0 hgz0_mem
  obtain ⟨⟨g_a, rIdx, p1⟩, he1a, hg_eq⟩ := List.any_eq_true.mp h1a_any
  dsimp only at hg_eq
  rw [beq_iff_eq.mp hg_eq] at he1a
  have h1a_ok := (List.all_eq_true.mp stage1aTable_spec) (gz0, rIdx, p1) he1a
  dsimp only at h1a_ok
  cases hr_opt : reps6[rIdx]? with
  | none => rw [hr_opt] at h1a_ok; exact Bool.noConfusion h1a_ok
  | some r =>
    rw [hr_opt] at h1a_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1a_ok
    obtain ⟨hr_mem, hperm_r⟩ := h1a_ok
    let gw1 := permGraph5 p1 gw0
    let cz1 := permCircles5 p1 cz0
    let cw1 := permCircles5 p1 cw0
    have hiso1 : DiagramIso S.diagram (mkDiagram5 r gw1 cz1 cw1) := by
      refine ⟨permByCode5 p1, false, ?_⟩
      rw [← hD0_eq, mkDiagram5_act]
      change mkDiagram5 (permGraph5 p1 gz0) gw1 cz1 cw1 = mkDiagram5 r gw1 cz1 cw1
      rw [hperm_r]
    have hadm1 : AdmissibleFiveVortexDiagram (mkDiagram5 r gw1 cz1 cw1) = true :=
      S.admissible_of_diagramIso hΓ hiso1
    have hgw1_lt : gw1 < 1024 := encodeGraph5_lt _
    have hbasic1 : BasicOneColorRules5 (mkDiagram5 gw1 r cw1 cz1) = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hadm1).1).2
    have hgw1_val : isValidGraphMask5 gw1 = true :=
      ((basicOneColorRules5_mkDiagram5_iff gw1 r cw1 cz1).mp hbasic1).1
    have hgw1_mem : gw1 ∈ validGraphMasks5 := mem_validGraphMasks5 hgw1_lt hgw1_val
    -- Step 3: Apply stage1bSubtable on (r, gw1) ∈ reps6 × validGraphMasks5
    have h1b_row := (List.all_eq_true.mp stage1bTable_keys) r hr_mem
    have h1b_any := (List.all_eq_true.mp h1b_row) gw1 hgw1_mem
    obtain ⟨⟨r_b, gw_b, rz, rw, p2, sw2⟩, he1b, hpair_eq⟩ := List.any_eq_true.mp h1b_any
    dsimp only at hpair_eq
    simp only [Bool.and_eq_true, beq_iff_eq] at hpair_eq
    rw [hpair_eq.1, hpair_eq.2] at he1b
    have h1b_sub := (List.all_eq_true.mp stage1bTable_spec) r hr_mem
    have h1b_ok := (List.all_eq_true.mp h1b_sub) (r, gw1, rz, rw, p2, sw2) he1b
    dsimp only at h1b_ok
    simp only [Bool.and_eq_true] at h1b_ok
    obtain ⟨hrep47_any, hperm2⟩ := h1b_ok
    obtain ⟨⟨rz_p, rw_p⟩, hrep47, hrep_eq⟩ := List.any_eq_true.mp hrep47_any
    dsimp only at hrep_eq
    simp only [Bool.and_eq_true, beq_iff_eq] at hrep_eq
    rw [hrep_eq.1, hrep_eq.2] at hrep47
    let cz2 := if sw2 then permCircles5 p2 cw1 else permCircles5 p2 cz1
    let cw2 := if sw2 then permCircles5 p2 cz1 else permCircles5 p2 cw1
    have hcz2_lt : cz2 < 32 := by
      dsimp [cz2]; split_ifs <;> exact encodeCircles5_lt _
    have hcw2_lt : cw2 < 32 := by
      dsimp [cw2]; split_ifs <;> exact encodeCircles5_lt _
    have hiso2 : DiagramIso (mkDiagram5 r gw1 cz1 cw1) (mkDiagram5 rz rw cz2 cw2) := by
      refine ⟨permByCode5 p2, sw2, ?_⟩
      dsimp only [cz2, cw2]
      rw [mkDiagram5_act]
      cases hsw : sw2
      · rw [hsw] at hperm2
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hperm2
        simp only [Bool.false_eq_true, ↓reduceIte, hperm2.1, hperm2.2]
      · rw [hsw] at hperm2
        simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hperm2
        simp only [↓reduceIte, hperm2.1, hperm2.2]
    have hiso02 : DiagramIso S.diagram (mkDiagram5 rz rw cz2 cw2) := hiso1.trans hiso2
    have hadm2 : AdmissibleFiveVortexDiagram (mkDiagram5 rz rw cz2 cw2) = true :=
      S.admissible_of_diagramIso hΓ hiso02
    -- Step 4: Show (rz, rw, cz2, cw2) ∈ cands81
    have hb2 := (Bool.and_eq_true_iff.mp hadm2).1
    have hcz2_val : validCircleIV1 rz rw cz2 = true :=
      ((basicOneColorRules5_mkDiagram5_iff rz rw cz2 cw2).mp
        (Bool.and_eq_true_iff.mp hb2).1).2
    have hcw2_val : validCircleIV1 rw rz cw2 = true :=
      ((basicOneColorRules5_mkDiagram5_iff rw rz cw2 cz2).mp
        (Bool.and_eq_true_iff.mp hb2).2).2
    have hcand_mem : (rz, rw, cz2, cw2) ∈ cands81 := by
      have h1 := (List.all_eq_true.mp cands81_complete) (rz, rw) hrep47
      let czFin : Fin 32 := ⟨cz2, hcz2_lt⟩
      let cwFin : Fin 32 := ⟨cw2, hcw2_lt⟩
      have h2 := (List.all_eq_true.mp h1) czFin (List.mem_finRange czFin)
      simp only [czFin, hcz2_val, ↓reduceIte] at h2
      have h3 := (List.all_eq_true.mp h2) cwFin (List.mem_finRange cwFin)
      simp only [cwFin, hcw2_val, ↓reduceIte] at h3
      obtain ⟨⟨rz_c, rw_c, cz_c, cw_c⟩, hc_mem, hc_eq⟩ := List.any_eq_true.mp h3
      dsimp only at hc_eq
      simp only [Bool.and_eq_true, beq_iff_eq] at hc_eq
      rwa [hc_eq.1.1.1, hc_eq.1.1.2, hc_eq.1.2, hc_eq.2] at hc_mem
    -- Step 5: Split cands81 into surviving35Table vs excluded46List
    have hpart := (List.all_eq_true.mp cands81_partition) (rz, rw, cz2, cw2) hcand_mem
    simp only [Bool.or_eq_true] at hpart
    rcases hpart with hsurv | hexcl
    · obtain ⟨⟨rz', rw', cz', cw', sIdx, p3, sw3⟩, he3, hq_eq⟩ := List.any_eq_true.mp hsurv
      dsimp only at hq_eq
      simp only [Bool.and_eq_true, beq_iff_eq] at hq_eq
      obtain ⟨⟨⟨hrz', hrw'⟩, hcz'⟩, hcw'⟩ := hq_eq
      rw [hrz', hrw', hcz', hcw'] at he3
      have h3_ok := (List.all_eq_true.mp surviving35_spec)
        (rz, rw, cz2, cw2, sIdx, p3, sw3) he3
      dsimp only at h3_ok
      cases hD_opt : thirtyOnePossibleDiagrams[sIdx]? with
      | none => rw [hD_opt] at h3_ok; exact Bool.noConfusion h3_ok
      | some D₀ =>
        rw [hD_opt] at h3_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h3_ok
        obtain ⟨hD₀_mem, hact3⟩ := h3_ok
        have hiso3 : DiagramIso (mkDiagram5 rz rw cz2 cw2) D₀ := by
          refine ⟨permByCode5 p3, sw3, ?_⟩
          rw [mkDiagram5_act]
          exact hact3
        have hiso_final : DiagramIso S.diagram D₀ := hiso02.trans hiso3
        -- Existence and uniqueness in thirtyOnePossibleDiagrams:
        refine ⟨D₀, ⟨hD₀_mem, hiso_final⟩, ?_⟩
        rintro D' ⟨hD'_mem, hiso'⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD'_mem
        obtain ⟨j, hj, hD₀_get⟩ := List.mem_iff_getElem.mp hD₀_mem
        rw [← hD₀_get] at hiso_final ⊢
        have hi31 : i < 31 := by simpa using hi
        have hj31 : j < 31 := by simpa using hj
        by_contra hne_D
        have hne_idx : (⟨i, hi31⟩ : Fin 31) ≠ ⟨j, hj31⟩ := fun h ↦ by
          have hv : i = j := congrArg Fin.val h
          subst hv; exact hne_D rfl
        exact thirtyOnePossibleDiagrams_pairwise_not_iso hne_idx (hiso'.symm.trans hiso_final)
    · have hexcl' : (rz, rw, cz2, cw2) ∈ excluded46List := of_decide_eq_true hexcl
      have hinadm := (List.all_eq_true.mp excluded46_inadmissible) (rz, rw, cz2, cw2) hexcl'
      dsimp only at hinadm
      rw [hadm2] at hinadm
      exact Bool.noConfusion hinadm

/-- **Section 6 Two-List Partition Corollary** (Figures 15 & 16, lines 1348–1351): Every singular
sequence `S` of the planar five-vortex problem with nonzero real vorticities has diagram isomorphic
either to one of the 9 diagrams in `nineList1Diagrams` or to one of the 22 diagrams in
`twentyTwoList2Diagrams` (and never both). -/
theorem five_vortex_diagram_in_list1_or_list2 {Γ : Fin 5 → ℝ} {Λ : ℂ}
    (S : SingularSequence Γ Λ) (hΓ : ∀ i, Γ i ≠ 0) :
    (∃ D₀ ∈ nineList1Diagrams, DiagramIso S.diagram D₀) ∨
      (∃ D₀ ∈ twentyTwoList2Diagrams, DiagramIso S.diagram D₀) := by
  obtain ⟨D₀, ⟨hmem, hiso⟩, _⟩ := five_vortex_singular_sequence_diagram_classification S hΓ
  rw [thirtyOnePossibleDiagrams, List.mem_append] at hmem
  exact hmem.imp (fun h ↦ ⟨D₀, h, hiso⟩) (fun h ↦ ⟨D₀, h, hiso⟩)

end Papers.arxiv_2411_09715
