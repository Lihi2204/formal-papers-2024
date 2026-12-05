module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randy Davila, "Artificial intelligence and
   machine learning generated conjectures with TxGraffiti", arXiv:2407.02731 (v1),
   https://arxiv.org/abs/2407.02731v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2407_02731.Defs
public import Papers.arxiv_2407_02731.TableBounds

/-!
# Concrete Graph Invariants, Hypotheses, and Candidate Conjectures

This module instantiates the abstract TxGraffiti feature-table and affine-conjecture framework from
`Papers.arxiv_2407_02731.Defs` on finite simple graphs for Sections 1, 3.3, and 4 of Randy
Davila, *Artificial intelligence and machine learning generated conjectures with TxGraffiti*
(`arXiv:2407.02731v1`).

## Main declarations

- **Concrete graph invariants and evaluation**:
  - `Papers.arxiv_2407_02731.GraphInvariant`,
    `Papers.arxiv_2407_02731.evalGraphInvariant`.
- **Structural Boolean hypotheses and graph feature table**:
  - `Papers.arxiv_2407_02731.isConnectedBool`,
    `Papers.arxiv_2407_02731.isClawFreeBool`,
    `Papers.arxiv_2407_02731.isNoIsolatedClawFreeBool`,
    `Papers.arxiv_2407_02731.isConnectedCubicBool`,
    `Papers.arxiv_2407_02731.isConnectedPosRegularBool`,
    `Papers.arxiv_2407_02731.GraphHypothesis`,
    `Papers.arxiv_2407_02731.evalGraphHypothesis`,
    `Papers.arxiv_2407_02731.graphFeatureTable`.
- **Candidate affine conjectures (Equations (1)–(2), Table 1, Conjectures 2–4)**:
  - `Papers.arxiv_2407_02731.conjIndepOrder`,
    `Papers.arxiv_2407_02731.conjIndepOrderConnected`,
    `Papers.arxiv_2407_02731.conjZeroForcingVertexCoverClawFree`,
    `Papers.arxiv_2407_02731.conjIndepTotalDomCubic`,
    `Papers.arxiv_2407_02731.conjIndepTwoDomClawFree`,
    `Papers.arxiv_2407_02731.conjEdgeDomMatchingCubic`,
    `Papers.arxiv_2407_02731.conjAlphaMuCubic`,
    `Papers.arxiv_2407_02731.conjAlphaMuPosRegular`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.02731v1`), Sections 1, 3,
and 4.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2407_02731

/-! ### Concrete Graph Feature Tables and Candidate Conjectures -/

section ConcreteGraphDefs

/-- The concrete graph invariants studied in Sections 1, 3.3, and 4 of `arXiv:2407.02731v1`:
independence number $\alpha(G)$, matching number $\mu(G)$, order $n(G)$, total domination number
$\gamma_t(G)$, $2$-domination number $\gamma_2(G)$, edge domination number $\gamma_e(G)$, zero
forcing number $Z(G)$, and vertex cover number $\beta(G)$. -/
inductive GraphInvariant : Type
  /-- Independence number $\alpha(G)$ (`G.indepNum`). -/
  | indep
  /-- Matching number $\mu(G)$ (`G.matchingNumber`). -/
  | matching
  /-- Vertex order $n(G)$ (`Fintype.card V`). -/
  | order
  /-- Total domination number $\gamma_t(G)$ (`G.totalDominationNumber`). -/
  | totalDom
  /-- $2$-domination number $\gamma_2(G)$ (`G.multiDominationNumber 2`). -/
  | twoDom
  /-- Edge domination number $\gamma_e(G)$ (`G.edgeDominationNumber`). -/
  | edgeDom
  /-- Zero forcing number $Z(G)$ (`G.zeroForcingNumber`). -/
  | zeroForcing
  /-- Vertex cover number $\beta(G)$ (`G.vertexCoverNum.toNat`). -/
  | vertexCover
  deriving DecidableEq, Repr

/-- Evaluation of `GraphInvariant` on a finite simple graph `G : SimpleGraph V`. -/
noncomputable def evalGraphInvariant {V : Type*} [Fintype V] (i : GraphInvariant)
    (G : SimpleGraph V) : ℝ :=
  match i with
  | .indep => G.indepNum
  | .matching => G.matchingNumber
  | .order => Fintype.card V
  | .totalDom => G.totalDominationNumber
  | .twoDom => G.multiDominationNumber 2
  | .edgeDom => G.edgeDominationNumber
  | .zeroForcing => G.zeroForcingNumber
  | .vertexCover => G.vertexCoverNum.toNat

/-- Simp evaluation of `evalGraphInvariant .indep`. -/
@[simp, grind =]
lemma evalGraphInvariant_indep {V : Type*} [Fintype V] (G : SimpleGraph V) :
    evalGraphInvariant .indep G = (G.indepNum : ℝ) := by rfl

/-- Simp evaluation of `evalGraphInvariant .matching`. -/
@[simp, grind =]
lemma evalGraphInvariant_matching {V : Type*} [Fintype V] (G : SimpleGraph V) :
    evalGraphInvariant .matching G = (G.matchingNumber : ℝ) := by rfl

/-- Simp evaluation of `evalGraphInvariant .order`. -/
@[simp, grind =]
lemma evalGraphInvariant_order {V : Type*} [Fintype V] (G : SimpleGraph V) :
    evalGraphInvariant .order G = (Fintype.card V : ℝ) := by rfl

/-- Simp evaluation of `evalGraphInvariant .totalDom`. -/
@[simp, grind =]
lemma evalGraphInvariant_totalDom {V : Type*} [Fintype V] (G : SimpleGraph V) :
    evalGraphInvariant .totalDom G = (G.totalDominationNumber : ℝ) := by rfl

/-- Simp evaluation of `evalGraphInvariant .twoDom`. -/
@[simp, grind =]
lemma evalGraphInvariant_twoDom {V : Type*} [Fintype V] (G : SimpleGraph V) :
    evalGraphInvariant .twoDom G = (G.multiDominationNumber 2 : ℝ) := by rfl

/-- Simp evaluation of `evalGraphInvariant .edgeDom`. -/
@[simp, grind =]
lemma evalGraphInvariant_edgeDom {V : Type*} [Fintype V] (G : SimpleGraph V) :
    evalGraphInvariant .edgeDom G = (G.edgeDominationNumber : ℝ) := by rfl

/-- Simp evaluation of `evalGraphInvariant .zeroForcing`. -/
@[simp, grind =]
lemma evalGraphInvariant_zeroForcing {V : Type*} [Fintype V] (G : SimpleGraph V) :
    evalGraphInvariant .zeroForcing G = (G.zeroForcingNumber : ℝ) := by rfl

/-- Simp evaluation of `evalGraphInvariant .vertexCover`. -/
@[simp, grind =]
lemma evalGraphInvariant_vertexCover {V : Type*} [Fintype V] (G : SimpleGraph V) :
    evalGraphInvariant .vertexCover G = (G.vertexCoverNum.toNat : ℝ) := by rfl

/-- Boolean predicate on `SimpleGraph V` testing whether `G` is connected. -/
noncomputable def isConnectedBool {V : Type*} (G : SimpleGraph V) : Bool := by
  classical
  exact decide G.Connected

/-- Characterization of `isConnectedBool G = true`. -/
@[simp, grind =]
lemma isConnectedBool_eq_true_iff {V : Type*} (G : SimpleGraph V) :
    isConnectedBool G = true ↔ G.Connected := by
  classical
  simp [isConnectedBool]

/-- Boolean predicate on `SimpleGraph V` testing whether `G` is claw-free. -/
noncomputable def isClawFreeBool {V : Type*} (G : SimpleGraph V) : Bool := by
  classical
  exact decide G.IsClawFree

/-- Characterization of `isClawFreeBool G = true`. -/
@[simp, grind =]
lemma isClawFreeBool_eq_true_iff {V : Type*} (G : SimpleGraph V) :
    isClawFreeBool G = true ↔ G.IsClawFree := by
  classical
  simp [isClawFreeBool]

/-- Boolean predicate on `SimpleGraph V` testing whether `G` has no isolated vertices and is
claw-free, representing the hypothesis of Table 1 Row 2. -/
noncomputable def isNoIsolatedClawFreeBool {V : Type*} (G : SimpleGraph V) : Bool := by
  classical
  exact decide (G.HasNoIsolatedVertices ∧ G.IsClawFree)

/-- Characterization of `isNoIsolatedClawFreeBool G = true`. -/
@[simp, grind =]
lemma isNoIsolatedClawFreeBool_eq_true_iff {V : Type*} (G : SimpleGraph V) :
    isNoIsolatedClawFreeBool G = true ↔ G.HasNoIsolatedVertices ∧ G.IsClawFree := by
  classical
  simp [isNoIsolatedClawFreeBool]

/-- Boolean predicate on `SimpleGraph V` testing whether `G` is connected and cubic ($3$-regular),
representing the hypothesis of Conjecture 2 and Conjecture 4. -/
noncomputable def isConnectedCubicBool {V : Type*} [Fintype V] (G : SimpleGraph V) : Bool := by
  classical
  exact decide (G.Connected ∧ G.IsRegularOfDegree 3)

/-- Characterization of `isConnectedCubicBool G = true`. -/
@[simp, grind =]
lemma isConnectedCubicBool_eq_true_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    isConnectedCubicBool G = true ↔ G.Connected ∧ G.IsRegularOfDegree 3 := by
  classical
  simp only [isConnectedCubicBool, decide_eq_true_eq]
  convert Iff.rfl

/-- Boolean predicate on `SimpleGraph V` testing whether `G` is connected and $r$-regular for some
$r > 0$, representing the hypothesis of Conjecture 3. -/
noncomputable def isConnectedPosRegularBool {V : Type*} [Fintype V] (G : SimpleGraph V) : Bool := by
  classical
  exact decide (G.Connected ∧ ∃ r > 0, G.IsRegularOfDegree r)

/-- Characterization of `isConnectedPosRegularBool G = true`. -/
@[simp, grind =]
lemma isConnectedPosRegularBool_eq_true_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    isConnectedPosRegularBool G = true ↔ G.Connected ∧ ∃ r > 0, G.IsRegularOfDegree r := by
  classical
  simp only [isConnectedPosRegularBool, decide_eq_true_eq]
  convert Iff.rfl

/-- Boolean structural properties tracked in TxGraffiti's graph feature table
(`\label{subsec:feature}`, Figure 1 `\label{fig:1}`). -/
inductive GraphHypothesis : Type
  /-- Unconstrained database membership (`true`). -/
  | all
  /-- Connected simple graphs. -/
  | connected
  /-- Claw-free simple graphs. -/
  | clawFree
  /-- Claw-free simple graphs without isolated vertices. -/
  | noIsolatedClawFree
  /-- Connected cubic ($3$-regular) simple graphs. -/
  | connectedCubic
  /-- Connected $r$-regular simple graphs with $r > 0$. -/
  | connectedPosRegular
  deriving DecidableEq, Repr

/-- Evaluation of `GraphHypothesis` on a finite simple graph `G : SimpleGraph V`. -/
noncomputable def evalGraphHypothesis {V : Type*} [Fintype V] (k : GraphHypothesis)
    (G : SimpleGraph V) : Bool :=
  match k with
  | .all => true
  | .connected => isConnectedBool G
  | .clawFree => isClawFreeBool G
  | .noIsolatedClawFree => isNoIsolatedClawFreeBool G
  | .connectedCubic => isConnectedCubicBool G
  | .connectedPosRegular => isConnectedPosRegularBool G

/-- Simp evaluation of `evalGraphHypothesis .all`. -/
@[simp, grind =]
lemma evalGraphHypothesis_all {V : Type*} [Fintype V] (G : SimpleGraph V) :
    evalGraphHypothesis .all G = true := by rfl

/-- Simp evaluation of `evalGraphHypothesis .connected`. -/
@[simp, grind =]
lemma evalGraphHypothesis_connected {V : Type*} [Fintype V] (G : SimpleGraph V) :
    evalGraphHypothesis .connected G = isConnectedBool G := by rfl

/-- Simp evaluation of `evalGraphHypothesis .clawFree`. -/
@[simp, grind =]
lemma evalGraphHypothesis_clawFree {V : Type*} [Fintype V] (G : SimpleGraph V) :
    evalGraphHypothesis .clawFree G = isClawFreeBool G := by rfl

/-- Simp evaluation of `evalGraphHypothesis .noIsolatedClawFree`. -/
@[simp, grind =]
lemma evalGraphHypothesis_noIsolatedClawFree {V : Type*} [Fintype V] (G : SimpleGraph V) :
    evalGraphHypothesis .noIsolatedClawFree G = isNoIsolatedClawFreeBool G := by rfl

/-- Simp evaluation of `evalGraphHypothesis .connectedCubic`. -/
@[simp, grind =]
lemma evalGraphHypothesis_connectedCubic {V : Type*} [Fintype V] (G : SimpleGraph V) :
    evalGraphHypothesis .connectedCubic G = isConnectedCubicBool G := by rfl

/-- Simp evaluation of `evalGraphHypothesis .connectedPosRegular`. -/
@[simp, grind =]
lemma evalGraphHypothesis_connectedPosRegular {V : Type*} [Fintype V] (G : SimpleGraph V) :
    evalGraphHypothesis .connectedPosRegular G = isConnectedPosRegularBool G := by rfl

/-- The canonical TxGraffiti `FeatureTable` instantiated on a finite database `db` of simple graphs
on vertex type `V`, recording the eight numerical invariants in `GraphInvariant` and the six
Boolean properties in `GraphHypothesis` (`\label{subsec:feature}`, Figure 1 `\label{fig:1}`). -/
noncomputable def graphFeatureTable {V : Type*} [Fintype V] (db : Finset (SimpleGraph V)) :
    FeatureTable (SimpleGraph V) GraphInvariant GraphHypothesis where
  objects := db
  numProp := evalGraphInvariant
  boolProp := evalGraphHypothesis

/-- Objects field of `graphFeatureTable`. -/
@[simp, grind =]
lemma graphFeatureTable_objects {V : Type*} [Fintype V] (db : Finset (SimpleGraph V)) :
    (graphFeatureTable db).objects = db := by rfl

/-- Numerical-property field of `graphFeatureTable`. -/
@[simp, grind =]
lemma graphFeatureTable_numProp {V : Type*} [Fintype V] (db : Finset (SimpleGraph V)) :
    (graphFeatureTable db).numProp = evalGraphInvariant := by rfl

/-- Boolean-property field of `graphFeatureTable`. -/
@[simp, grind =]
lemma graphFeatureTable_boolProp {V : Type*} [Fintype V] (db : Finset (SimpleGraph V)) :
    (graphFeatureTable db).boolProp = evalGraphHypothesis := by rfl

/-- **Equation (1)** encoded as an `AffineConjecture`:
$\alpha(G) \le 1 \cdot n(G) + 0$ for all finite graphs $G$. -/
def conjIndepOrder (V : Type*) :
    AffineConjecture (SimpleGraph V) GraphInvariant where
  hypothesis := fun _ ↦ true
  target := .indep
  predictor := .order
  dir := .upper
  slope := 1
  intercept := 0

/-- Definitional equality for `conjIndepOrder`. -/
lemma conjIndepOrder_def (V : Type*) :
    conjIndepOrder V = ⟨fun _ ↦ true, .indep, .order, .upper, 1, 0⟩ := by rfl

/-- **Equation (2)** encoded as an `AffineConjecture`:
if $G$ is connected (on a nontrivial vertex type `V`), then $\alpha(G) \le 1 \cdot n(G) + (-1)$. -/
noncomputable def conjIndepOrderConnected (V : Type*) :
    AffineConjecture (SimpleGraph V) GraphInvariant where
  hypothesis := isConnectedBool
  target := .indep
  predictor := .order
  dir := .upper
  slope := 1
  intercept := -1

/-- Definitional equality for `conjIndepOrderConnected`. -/
lemma conjIndepOrderConnected_def (V : Type*) :
    conjIndepOrderConnected V = ⟨isConnectedBool, .indep, .order, .upper, 1, -1⟩ := by rfl

/-- **Table 1 Row 2** encoded as an `AffineConjecture`:
if $G$ is claw-free without isolated vertices, then $Z(G) \le 1 \cdot \beta(G) + 0$. -/
noncomputable def conjZeroForcingVertexCoverClawFree (V : Type*) :
    AffineConjecture (SimpleGraph V) GraphInvariant where
  hypothesis := isNoIsolatedClawFreeBool
  target := .zeroForcing
  predictor := .vertexCover
  dir := .upper
  slope := 1
  intercept := 0

/-- Definitional equality for `conjZeroForcingVertexCoverClawFree`. -/
lemma conjZeroForcingVertexCoverClawFree_def (V : Type*) :
    conjZeroForcingVertexCoverClawFree V =
      ⟨isNoIsolatedClawFreeBool, .zeroForcing, .vertexCover, .upper, 1, 0⟩ := by rfl

/-- **Table 1 Row 3** encoded as an `AffineConjecture`:
if $G$ is connected and cubic, then $\alpha(G) \le \frac{3}{2} \gamma_t(G) + 0$. -/
noncomputable def conjIndepTotalDomCubic (V : Type*) [Fintype V] :
    AffineConjecture (SimpleGraph V) GraphInvariant where
  hypothesis := isConnectedCubicBool
  target := .indep
  predictor := .totalDom
  dir := .upper
  slope := 3 / 2
  intercept := 0

/-- Definitional equality for `conjIndepTotalDomCubic`. -/
lemma conjIndepTotalDomCubic_def (V : Type*) [Fintype V] :
    conjIndepTotalDomCubic V = ⟨isConnectedCubicBool, .indep, .totalDom, .upper, 3 / 2, 0⟩ := by rfl

/-- **Table 1 Row 4** encoded as an `AffineConjecture`:
if $G$ is claw-free, then $\alpha(G) \le 1 \cdot \gamma_2(G) + 0$. -/
noncomputable def conjIndepTwoDomClawFree (V : Type*) :
    AffineConjecture (SimpleGraph V) GraphInvariant where
  hypothesis := isClawFreeBool
  target := .indep
  predictor := .twoDom
  dir := .upper
  slope := 1
  intercept := 0

/-- Definitional equality for `conjIndepTwoDomClawFree`. -/
lemma conjIndepTwoDomClawFree_def (V : Type*) :
    conjIndepTwoDomClawFree V = ⟨isClawFreeBool, .indep, .twoDom, .upper, 1, 0⟩ := by rfl

/-- **Table 1 Row 5** encoded as an `AffineConjecture`:
if $G$ is connected and cubic, then $\gamma_e(G) \ge \frac{3}{5} \mu(G) + 0$. -/
noncomputable def conjEdgeDomMatchingCubic (V : Type*) [Fintype V] :
    AffineConjecture (SimpleGraph V) GraphInvariant where
  hypothesis := isConnectedCubicBool
  target := .edgeDom
  predictor := .matching
  dir := .lower
  slope := 3 / 5
  intercept := 0

/-- Definitional equality for `conjEdgeDomMatchingCubic`. -/
lemma conjEdgeDomMatchingCubic_def (V : Type*) [Fintype V] :
    conjEdgeDomMatchingCubic V = ⟨isConnectedCubicBool, .edgeDom, .matching, .lower, 3 / 5, 0⟩ := by
  rfl

/-- **Conjecture 2 and Conjecture 4**
encoded as an `AffineConjecture`: if $G$ is connected and cubic, then
$\alpha(G) \le 1 \cdot \mu(G) + 0$. -/
noncomputable def conjAlphaMuCubic (V : Type*) [Fintype V] :
    AffineConjecture (SimpleGraph V) GraphInvariant where
  hypothesis := isConnectedCubicBool
  target := .indep
  predictor := .matching
  dir := .upper
  slope := 1
  intercept := 0

/-- Definitional equality for `conjAlphaMuCubic`. -/
lemma conjAlphaMuCubic_def (V : Type*) [Fintype V] :
    conjAlphaMuCubic V = ⟨isConnectedCubicBool, .indep, .matching, .upper, 1, 0⟩ := by rfl

/-- **Conjecture 3** encoded as an `AffineConjecture`: if $G$ is
connected and $r$-regular with $r > 0$, then $\alpha(G) \le 1 \cdot \mu(G) + 0$. -/
noncomputable def conjAlphaMuPosRegular (V : Type*) [Fintype V] :
    AffineConjecture (SimpleGraph V) GraphInvariant where
  hypothesis := isConnectedPosRegularBool
  target := .indep
  predictor := .matching
  dir := .upper
  slope := 1
  intercept := 0

/-- Definitional equality for `conjAlphaMuPosRegular`. -/
lemma conjAlphaMuPosRegular_def (V : Type*) [Fintype V] :
    conjAlphaMuPosRegular V =
      ⟨isConnectedPosRegularBool, .indep, .matching, .upper, 1, 0⟩ := by rfl

end ConcreteGraphDefs

end Papers.arxiv_2407_02731
