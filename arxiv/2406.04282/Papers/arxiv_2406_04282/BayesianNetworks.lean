module
/-
Source paper attribution (adapted work):
- Authors: Benedikt Böck, Michael Baur, Nurettin Turan, Dominik Semmler, Wolfgang Utschick
- Title: "A Statistical Characterization of Wireless Channels Conditioned on Side Information"
- Source: arXiv:2406.04282 (v1), https://arxiv.org/abs/2406.04282v1
- Copyright: Copyright © 2024 Benedikt Böck, Michael Baur, Nurettin Turan, Dominik Semmler,
  Wolfgang Utschick (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "AS IS" without warranty of any kind; see Section 5 of the
  CC BY 4.0 Legal Code.
- Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
  paper; changes were made by translating the informal mathematical text into formal Lean 4 code.
- Non-endorsement: Neither the authors nor any attribution parties endorse this formalization or
  its use.
-/

public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import PaperLib.Statistics.Causal.DSeparation
public import Papers.arxiv_2406_04282.MainTheorem

/-!
# Sections II.B, III.A & III.B: Bayesian Networks, $d$-Separation & Setup Characterizations

This module formalizes the graphical models (Figure 1 a, b, c, ) and
$d$-separation analyses of Sections II.B (, `letter_arxiv.tex:188-197`),
III.A (, `letter_arxiv.tex:221-225`), and III.B
(, `letter_arxiv.tex:226-229`) of `arXiv:2406.04282v1` on the
canonical `Digraph`, `Digraph.IsDSeparated`, `Digraph.DSeparated`, and
`ProbabilityTheory.IsDirectedGlobalMarkov` / `ProbabilityTheory.blockCondIndep` carriers from
`PaperLib.Statistics.Causal.DSeparation`, `PaperLib.Probability.GraphicalModel.DSeparation`,
and `PaperLib.Probability.GraphicalModel.BayesianNetwork`:

1. **Section II.B & Figure 1 a) — Exemplary 4-Node Bayesian Network** (`ExemplaryNode`,
   `exemplaryBN`, `letter_arxiv.tex:188-197`, `plots/prob_graphs_figure.pdf` panel a)):
   nodes $\{A, B, C, D\}$ with directed edges $A \to C$, $B \to C$, and $C \to D$.
   We prove directed acyclicity (`isAcyclic_exemplaryBN`), that for the v-structure $(A, C, B)$
   ($A \to C \leftarrow B$) with descendant $D$ ($C \to D$) the endpoints $A$ and $B$ are
   $d$-separated if and only if neither $C$ nor $D$ is observed
   (`isDSeparated_exemplaryBN_A_B_empty`, `not_isDSeparated_exemplaryBN_A_B_C`,
   `not_isDSeparated_exemplaryBN_A_B_D`, `isDSeparated_exemplaryBN_A_B_iff`), and that for the
   directed chain $(A, C, D)$ ($A \to C \to D$) the endpoints $A$ and $D$ are $d$-separated if and
   only if the center node $C$ is observed (`not_isDSeparated_exemplaryBN_A_D_empty`,
   `isDSeparated_exemplaryBN_A_D_C`, `isDSeparated_exemplaryBN_A_D_iff`).
2. **Section III.A & Figure 1 b) — Sensing & Channel Modeling Setup** (`ChannelNode`,
   `sensingModelingBN`, `letter_arxiv.tex:221-225`, `plots/prob_graphs_figure.pdf` panel b)):
   nodes $\{\bm{\Xi}, \bm{\beta}, \bm{H}, \bm{z}\}$ with directed edges $\bm{z} \to \bm{\Xi}$,
   $\bm{z} \to \bm{H}$, $\bm{\Xi} \to \bm{H}$, and $\bm{\beta} \to \bm{H}$.
   We prove directed acyclicity (`isAcyclic_sensingModelingBN`), that $\bm{\beta}$ is $d$-separated
   from $\{\bm{\Xi}, \bm{z}\}$ by $\emptyset$ (`isDSeparated_sensingModelingBN_beta_Xi_z_empty` and
   `dSeparated_sensingModelingBN_beta_Xi_z_empty`), that $\bm{\beta}$ is $d$-separated from
   $\bm{z}$ by $\emptyset$ and by $\{\bm{\Xi}\}$ (`isDSeparated_sensingModelingBN_beta_z_empty`,
   `isDSeparated_sensingModelingBN_beta_z_given_Xi`), that $\bm{\beta}$ is $d$-separated from
   $\bm{\Xi}$ by $\emptyset$ and by $\{\bm{z}\}$ (`isDSeparated_sensingModelingBN_beta_Xi_empty`,
   `isDSeparated_sensingModelingBN_beta_Xi_given_z`), and that either direct independence or
   `IsDirectedGlobalMarkov sensingModelingBN (blockCondIndep (channelVarFamily ...) P)`
   (`indepFun_of_blockCondIndep_empty`, `sensing_modeling_of_isDirectedGlobalMarkov`) guarantees
   $\mathbb{E}[\bm{H} \mid \bm{z}] = \bm{0}$ and
   $\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z}] \in \bar{\mathcal{C}}_{\mathcal{T}}$ via
   Theorem 1 (`sensing_modeling_preserves_zero_mean_and_toeplitz`).
3. **Section III.B & Figure 1 c) — Direct Inference Setup** (`directInferenceBN`,
   `letter_arxiv.tex:226-229`, `plots/prob_graphs_figure.pdf` panel c)):
   directed edges $\bm{\Xi} \to \bm{H}$, $\bm{\beta} \to \bm{H}$, and $\bm{H} \to \bm{z}$.
   We prove directed acyclicity (`isAcyclic_directInferenceBN`), that $\bm{\beta}$ and $\bm{z}$ are
   not $d$-separated by $\emptyset$ or by $\{\bm{\Xi}\}$
   (`not_isDSeparated_directInferenceBN_beta_z_empty`,
   `not_isDSeparated_directInferenceBN_beta_z_given_Xi`), and that while $\bm{\beta}$ and
   $\bm{\Xi}$ are $d$-separated by $\emptyset$ (`isDSeparated_directInferenceBN_beta_Xi_empty`),
   conditioning on the descendant $\bm{z}$ of collider $\bm{H}$ unblocks $\bm{\beta} \to \bm{H}
   \leftarrow \bm{\Xi}$ (`not_isDSeparated_directInferenceBN_beta_Xi_given_z`).

(See `Papers/arxiv_2406_04282/PhaseCounterexample.lean` for the single-probability-space
counterexample showing Theorem 1 requires joint conditional phase uniformity
`HasJointCondUniformPhases` rather than marginal conditional uniformity Eq. (9) alone.)
-/

@[expose] public section

namespace Papers.arxiv_2406_04282

open MeasureTheory ProbabilityTheory Complex Matrix Relation
open scoped Matrix ComplexConjugate ENNReal ProbabilityTheory

/-! ### 1. Section II.B & Figure 1 a): Exemplary 4-Node Bayesian Network -/

section ExemplaryBN

/-- The four nodes $\{A, B, C, D\}$ of the exemplary Bayesian network in Figure 1 a)
(, Section II.B , `letter_arxiv.tex:188-197`,
`plots/prob_graphs_figure.pdf` panel a)). -/
inductive ExemplaryNode : Type
  | A : ExemplaryNode
  | B : ExemplaryNode
  | C : ExemplaryNode
  | D : ExemplaryNode
  deriving DecidableEq

/-- Topological index on `ExemplaryNode` witnessing directed acyclicity of `exemplaryBN`. -/
def ExemplaryNode.topoIndex : ExemplaryNode → ℕ
  | .A => 0
  | .B => 1
  | .C => 2
  | .D => 3

/-- The exemplary 4-node Bayesian network of Figure 1 a) (,
`letter_arxiv.tex:190`, `plots/prob_graphs_figure.pdf` panel a)), with directed edges $A \to C$,
$B \to C$, and $C \to D$. -/
def exemplaryBN : Digraph ExemplaryNode where
  Adj u v :=
    (u = .A ∧ v = .C) ∨ (u = .B ∧ v = .C) ∨ (u = .C ∧ v = .D)

/-- Adjacency characterization for `exemplaryBN`. -/
@[simp, grind =]
theorem exemplaryBN_adj (u v : ExemplaryNode) :
    exemplaryBN.Adj u v ↔
      (u = .A ∧ v = .C) ∨ (u = .B ∧ v = .C) ∨ (u = .C ∧ v = .D) := .rfl

private lemma isAcyclic_of_topo {V : Type*} {D : Digraph V} (f : V → ℕ)
    (hf : ∀ {a b : V}, D.Adj a b → f a < f b) : D.IsAcyclic := by
  have hlt : ∀ {u v : V}, TransGen D.Adj u v → f u < f v := by
    intro u v ht
    induction ht with
    | single h => exact hf h
    | tail _ h ih => exact ih.trans (hf h)
  exact fun v hv ↦ Nat.lt_irrefl (f v) (hlt hv)

/-- The exemplary Bayesian network `exemplaryBN` of Figure 1 a) is a directed acyclic graph. -/
theorem isAcyclic_exemplaryBN : exemplaryBN.IsAcyclic :=
  isAcyclic_of_topo ExemplaryNode.topoIndex
    (by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- In `exemplaryBN`, vertex $B$ is a source node with no incoming edges. -/
@[simp]
theorem inNeighborSet_B_exemplaryBN :
    exemplaryBN.inNeighborSet .B = ∅ := by
  ext u
  simp [Digraph.mem_inNeighborSet_iff]

/-- In `exemplaryBN` (Figure 1 a)), the descendant set of the collider $C$ is $\{C, D\}$. -/
theorem descendantSet_C_exemplaryBN :
    exemplaryBN.descendantSet {.C} = {.C, .D} := by
  ext w
  simp only [Digraph.mem_descendantSet_iff, Set.mem_singleton_iff, exists_eq_left,
    Set.mem_insert_iff]
  constructor
  · intro hpath
    induction hpath with
    | refl => exact .inl rfl
    | tail _ hadj ih =>
      rcases ih with rfl | rfl
      · rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact .inr rfl
      · rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · rintro (rfl | rfl)
    · exact .refl
    · exact .single (.inr (.inr ⟨rfl, rfl⟩))

/-- In Figure 1 a) (`letter_arxiv.tex:190`), the endpoints $A$ and $B$ of the v-structure
$A \to C \leftarrow B$ are $d$-separated when neither $C$ nor its descendant $D$ is observed
($Z = \emptyset$). -/
theorem isDSeparated_exemplaryBN_A_B_empty :
    exemplaryBN.IsDSeparated {.A} {.B} ∅ := by
  have hstep : ∀ {a b : ExemplaryNode}, exemplaryBN.Adj a b → a.topoIndex < b.topoIndex := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  have hle : ∀ {a b : ExemplaryNode}, ReflTransGen exemplaryBN.Adj a b →
      a.topoIndex ≤ b.topoIndex := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (hstep h).le
  have hsub : ({.A} : Set ExemplaryNode) ⊆
      (Set.univ \ exemplaryBN.descendantSet {.B}) \ exemplaryBN.inNeighborSet .B := by
    rintro x rfl
    simp only [inNeighborSet_B_exemplaryBN, Set.sdiff_empty, Set.mem_sdiff, Set.mem_univ, true_and,
      Digraph.mem_descendantSet_iff, Set.mem_singleton_iff, exists_eq_left]
    exact fun h ↦ absurd (hle h) (by decide)
  have hB := (isAcyclic_exemplaryBN.isDSeparated_singleton_nonDescendant .B).mono_right hsub
  rw [inNeighborSet_B_exemplaryBN] at hB
  exact hB.symm

/-- In Figure 1 a) (`letter_arxiv.tex:190`), observing the center collider node $C$ of the
v-structure $A \to C \leftarrow B$ unblocks the trail between $A$ and $B$. -/
theorem not_isDSeparated_exemplaryBN_A_B_C :
    ¬ exemplaryBN.IsDSeparated {.A} {.B} {.C} := by
  intro hsep
  have hAC : exemplaryBN.Adj .A .C := .inl ⟨rfl, rfl⟩
  have hBC : exemplaryBN.Adj .B .C := .inr (.inl ⟨rfl, rfl⟩)
  refine hsep ⟨.A, rfl, .B, rfl, .consFwd hAC (.consBwd hBC .nil), ?_⟩
  exact ⟨by simp, exemplaryBN.subset_ancestorSet {.C} rfl, by simp⟩

/-- In Figure 1 a) (`letter_arxiv.tex:190`), observing the descendant $D$ of the center node $C$
(via $C \to D$) also unblocks the v-structure $A \to C \leftarrow B$. -/
theorem not_isDSeparated_exemplaryBN_A_B_D :
    ¬ exemplaryBN.IsDSeparated {.A} {.B} {.D} := by
  intro hsep
  have hAC : exemplaryBN.Adj .A .C := .inl ⟨rfl, rfl⟩
  have hBC : exemplaryBN.Adj .B .C := .inr (.inl ⟨rfl, rfl⟩)
  have hCD : exemplaryBN.Adj .C .D := .inr (.inr ⟨rfl, rfl⟩)
  refine hsep ⟨.A, rfl, .B, rfl, .consFwd hAC (.consBwd hBC .nil), ?_⟩
  exact ⟨by simp, ⟨.D, rfl, .single hCD⟩, by simp⟩

/-- **Section II.B V-Structure Equivalence** (`letter_arxiv.tex:190`, Figure 1 a)):
for any conditioning subset $Z \subseteq \{C, D\}$ of the non-endpoint nodes, the endpoints $A$ and
$B$ of the v-structure $A \to C \leftarrow B$ are $d$-separated by $Z$ if and only if neither the
center node $C$ nor its descendant $D$ is observed (`C ∉ Z ∧ D ∉ Z`). -/
theorem isDSeparated_exemplaryBN_A_B_iff {Z : Set ExemplaryNode}
    (hZ : Z ⊆ ({.C, .D} : Set ExemplaryNode)) :
    exemplaryBN.IsDSeparated {.A} {.B} Z ↔ ExemplaryNode.C ∉ Z ∧ ExemplaryNode.D ∉ Z := by
  have hAZ : ExemplaryNode.A ∉ Z := fun h ↦ by
    rcases hZ h with h1 | h1 <;> exact absurd h1 (by decide)
  have hBZ : ExemplaryNode.B ∉ Z := fun h ↦ by
    rcases hZ h with h1 | h1 <;> exact absurd h1 (by decide)
  have hAC : exemplaryBN.Adj .A .C := .inl ⟨rfl, rfl⟩
  have hBC : exemplaryBN.Adj .B .C := .inr (.inl ⟨rfl, rfl⟩)
  have hCD : exemplaryBN.Adj .C .D := .inr (.inr ⟨rfl, rfl⟩)
  refine ⟨fun hsep ↦ ⟨fun hCZ ↦ ?_, fun hDZ ↦ ?_⟩, fun ⟨hCZ, hDZ⟩ ↦ ?_⟩
  · exact hsep ⟨.A, rfl, .B, rfl, .consFwd hAC (.consBwd hBC .nil),
      ⟨hAZ, exemplaryBN.subset_ancestorSet Z hCZ, hBZ⟩⟩
  · exact hsep ⟨.A, rfl, .B, rfl, .consFwd hAC (.consBwd hBC .nil),
      ⟨hAZ, ⟨.D, hDZ, .single hCD⟩, hBZ⟩⟩
  · have hZ_empty : Z = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      rcases hZ hx with rfl | rfl
      · exact hCZ hx
      · exact hDZ hx
    rw [hZ_empty]
    exact isDSeparated_exemplaryBN_A_B_empty

/-- In Figure 1 a) (`letter_arxiv.tex:190`), along the directed chain $A \to C \to D$, the endpoints
$A$ and $D$ are not $d$-separated when $C$ is unobserved ($Z = \emptyset$). -/
theorem not_isDSeparated_exemplaryBN_A_D_empty :
    ¬ exemplaryBN.IsDSeparated {.A} {.D} ∅ := by
  intro hsep
  have hAC : exemplaryBN.Adj .A .C := .inl ⟨rfl, rfl⟩
  have hCD : exemplaryBN.Adj .C .D := .inr (.inr ⟨rfl, rfl⟩)
  exact hsep ⟨.A, rfl, .D, rfl, .consFwd hAC (.consFwd hCD .nil), by simp⟩

/-- In Figure 1 a) (`letter_arxiv.tex:190`), for any conditioning set $Z$ containing the center node
$C$ (`C ∈ Z`), the endpoints $A$ and $D$ of the chain $A \to C \to D$ are $d$-separated by $Z$. -/
theorem isDSeparated_exemplaryBN_A_D_of_C_mem {Z : Set ExemplaryNode}
    (hCZ : ExemplaryNode.C ∈ Z) :
    exemplaryBN.IsDSeparated {.A} {.D} Z := by
  rw [Digraph.isDSeparated_comm]
  rintro ⟨x, hx, y, hy, w, hw⟩
  rw [Set.mem_singleton_iff] at hx hy
  subst hx hy
  cases w with
  | consFwd h₁ _ =>
    rcases h₁ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  | consBwd h₁ rest =>
    rcases h₁ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hw.2.start_notMem hCZ

/-- In Figure 1 a) (`letter_arxiv.tex:190`), observing the center node $\{C\}$ blocks the directed
chain $A \to C \to D$, so $A$ and $D$ are $d$-separated by $\{C\}$. -/
theorem isDSeparated_exemplaryBN_A_D_C :
    exemplaryBN.IsDSeparated {.A} {.D} {.C} :=
  isDSeparated_exemplaryBN_A_D_of_C_mem rfl

/-- **Section II.B Chain Equivalence** (`letter_arxiv.tex:190`, Figure 1 a)):
for any conditioning subset $Z \subseteq \{B, C\}$ of the non-endpoint nodes, the endpoints $A$ and
$D$ of the chain $A \to C \to D$ are $d$-separated by $Z$ if and only if the center node $C$ is
observed (`C ∈ Z`). -/
theorem isDSeparated_exemplaryBN_A_D_iff {Z : Set ExemplaryNode}
    (hZ : Z ⊆ ({.B, .C} : Set ExemplaryNode)) :
    exemplaryBN.IsDSeparated {.A} {.D} Z ↔ ExemplaryNode.C ∈ Z := by
  refine ⟨fun hsep ↦ by_contra fun hCZ ↦ ?_, isDSeparated_exemplaryBN_A_D_of_C_mem⟩
  have hAZ : ExemplaryNode.A ∉ Z := fun h ↦ by
    rcases hZ h with h1 | h1 <;> exact absurd h1 (by decide)
  have hDZ : ExemplaryNode.D ∉ Z := fun h ↦ by
    rcases hZ h with h1 | h1 <;> exact absurd h1 (by decide)
  have hAC : exemplaryBN.Adj .A .C := .inl ⟨rfl, rfl⟩
  have hCD : exemplaryBN.Adj .C .D := .inr (.inr ⟨rfl, rfl⟩)
  exact hsep ⟨.A, rfl, .D, rfl, .consFwd hAC (.consFwd hCD .nil), ⟨hAZ, hCZ, hDZ⟩⟩

end ExemplaryBN

/-! ### 2. Section III.A & Figure 1 b): Sensing & Channel Modeling Setup -/

section SensingModelingSetup

/-- The four random-variable nodes $\{\bm{\Xi}, \bm{\beta}, \bm{H}, \bm{z}\}$ of the channel
Bayesian networks in Figure 1 b) and Figure 1 c) (, Sections III.A–III.B,
`letter_arxiv.tex:221-229`). -/
inductive ChannelNode : Type
  | Xi : ChannelNode
  | beta : ChannelNode
  | H : ChannelNode
  | z : ChannelNode
  deriving DecidableEq

/-- Topological index on `ChannelNode` for the sensing / channel modeling setup (Figure 1 b),
where $\bm{z} \to \bm{\Xi}$, $\bm{z} \to \bm{H}$, $\bm{\Xi} \to \bm{H}$, and
$\bm{\beta} \to \bm{H}$). -/
def ChannelNode.modelingTopoIndex : ChannelNode → ℕ
  | .z => 0
  | .Xi => 1
  | .beta => 2
  | .H => 3

/-- The Bayesian network of the sensing and channel modeling setup in Figure 1 b)
(, Section III.A , `letter_arxiv.tex:221-225`,
`plots/prob_graphs_figure.pdf` panel b)), with the four directed edges $\bm{\Xi} \to \bm{H}$,
$\bm{\beta} \to \bm{H}$, $\bm{z} \to \bm{\Xi}$, and $\bm{z} \to \bm{H}$. -/
def sensingModelingBN : Digraph ChannelNode where
  Adj u v :=
    (u = .Xi ∧ v = .H) ∨ (u = .beta ∧ v = .H) ∨ (u = .z ∧ v = .Xi) ∨ (u = .z ∧ v = .H)

/-- Adjacency characterization for `sensingModelingBN`. -/
@[simp, grind =]
theorem sensingModelingBN_adj (u v : ChannelNode) :
    sensingModelingBN.Adj u v ↔
      (u = .Xi ∧ v = .H) ∨ (u = .beta ∧ v = .H) ∨ (u = .z ∧ v = .Xi) ∨ (u = .z ∧ v = .H) := .rfl

/-- The sensing and channel modeling Bayesian network `sensingModelingBN` (Figure 1 b)) is a
directed acyclic graph. -/
theorem isAcyclic_sensingModelingBN : sensingModelingBN.IsAcyclic :=
  isAcyclic_of_topo ChannelNode.modelingTopoIndex
    (by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- In `sensingModelingBN`, the phase node $\bm{\beta}$ has no incoming edges. -/
@[simp]
theorem inNeighborSet_beta_sensingModelingBN :
    sensingModelingBN.inNeighborSet .beta = ∅ := by
  ext u
  simp [Digraph.mem_inNeighborSet_iff]

/-- In `sensingModelingBN` (Figure 1 b)), the channel node $\bm{H}$ has no outgoing edges, so its
descendant set is $\{\bm{H}\}$. -/
theorem descendantSet_H_sensingModelingBN :
    sensingModelingBN.descendantSet {.H} = {.H} := by
  refine Set.Subset.antisymm ?_ (sensingModelingBN.subset_descendantSet {.H})
  rintro w ⟨v, hv, hvw⟩
  rw [Set.mem_singleton_iff] at hv ⊢
  subst hv
  cases hvw using ReflTransGen.head_induction_on with
  | refl => rfl
  | head hadj _ =>
    rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- In `sensingModelingBN` (Figure 1 b)), neither $\bm{\Xi}$ nor $\bm{z}$ is a descendant of
$\bm{\beta}$. -/
theorem subset_nonDescendant_beta_sensingModelingBN :
    ({.Xi, .z} : Set ChannelNode) ⊆
      (Set.univ \ sensingModelingBN.descendantSet {.beta}) \
        sensingModelingBN.inNeighborSet .beta := by
  intro x hx
  simp only [inNeighborSet_beta_sensingModelingBN, Set.sdiff_empty, Set.mem_sdiff, Set.mem_univ,
    true_and, Digraph.mem_descendantSet_iff, Set.mem_singleton_iff, exists_eq_left]
  intro hpath
  have hsub : ∀ {u : ChannelNode}, ReflTransGen sensingModelingBN.Adj .beta u →
      u = .beta ∨ u = .H := by
    intro u hu
    induction hu with
    | refl => exact .inl rfl
    | tail _ hadj ih =>
      rcases ih with rfl | rfl
      · rcases hadj with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h (by decide)
        · exact .inr rfl
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  rcases hx with rfl | rfl <;> rcases hsub hpath with h | h <;> exact absurd h (by decide)

/-- In the sensing and channel modeling setup of Figure 1 b) (`letter_arxiv.tex:224`), the phase
vector $\bm{\beta}$ is $d$-separated from $\{\bm{\Xi}, \bm{z}\}$ by the empty set $\emptyset$,
since all trails between $\bm{\beta}$ and $\{\bm{\Xi}, \bm{z}\}$ ($\bm{z} \to \bm{H} \leftarrow
\bm{\beta}$, $\bm{z} \to \bm{\Xi} \to \bm{H} \leftarrow \bm{\beta}$,
$\bm{\Xi} \to \bm{H} \leftarrow \bm{\beta}$, and
$\bm{\Xi} \leftarrow \bm{z} \to \bm{H} \leftarrow \bm{\beta}$) contain the v-structure collider at
$\bm{H}$ with no observed descendants. -/
theorem isDSeparated_sensingModelingBN_beta_Xi_z_empty :
    sensingModelingBN.IsDSeparated {.beta} {.Xi, .z} ∅ := by
  have h := (isAcyclic_sensingModelingBN.isDSeparated_singleton_nonDescendant .beta).mono_right
    subset_nonDescendant_beta_sensingModelingBN
  simpa using h

/-- In Figure 1 b) (`letter_arxiv.tex:224`), $\bm{\beta}$ and $\bm{z}$ are $d$-separated by the
empty set $\emptyset$ because both trails $\bm{z} \to \bm{H} \leftarrow \bm{\beta}$ and
$\bm{z} \to \bm{\Xi} \to \bm{H} \leftarrow \bm{\beta}$ have the unconditioned head-to-head collider
$\bm{H}$. -/
theorem isDSeparated_sensingModelingBN_beta_z_empty :
    sensingModelingBN.IsDSeparated {.beta} {.z} ∅ :=
  isDSeparated_sensingModelingBN_beta_Xi_z_empty.mono_right (by intro x hx; exact .inr hx)

/-- In Figure 1 b) (`letter_arxiv.tex:224`), $\bm{\beta}$ and $\bm{\Xi}$ are $d$-separated by the
empty set $\emptyset$ along both trails $\bm{\Xi} \to \bm{H} \leftarrow \bm{\beta}$ and
$\bm{\Xi} \leftarrow \bm{z} \to \bm{H} \leftarrow \bm{\beta}$. -/
theorem isDSeparated_sensingModelingBN_beta_Xi_empty :
    sensingModelingBN.IsDSeparated {.beta} {.Xi} ∅ :=
  isDSeparated_sensingModelingBN_beta_Xi_z_empty.mono_right (by intro x hx; exact .inl hx)

/-- In Figure 1 b) (`letter_arxiv.tex:224`), $\bm{\beta}$ and $\bm{z}$ are $d$-separated when
conditioning on $\{\bm{\Xi}\}$ because the collider $\bm{H}$ along
$\bm{z} \to \bm{H} \leftarrow \bm{\beta}$ and
$\bm{z} \to \bm{\Xi} \to \bm{H} \leftarrow \bm{\beta}$ remains unconditioned. -/
theorem isDSeparated_sensingModelingBN_beta_z_given_Xi :
    sensingModelingBN.IsDSeparated {.beta} {.z} {.Xi} := by
  have h : sensingModelingBN.IsDSeparated {.beta} ({.z} ∪ {.Xi}) ∅ :=
    isDSeparated_sensingModelingBN_beta_Xi_z_empty.mono_right
      (by rintro x (rfl | rfl) <;> simp)
  simpa using h.weak_union

/-- In Figure 1 b) (`letter_arxiv.tex:224`), $\bm{\beta}$ and $\bm{\Xi}$ remain $d$-separated when
conditioning on the side information $\{\bm{z}\}$ because $\bm{z}$ is not a descendant of the
collider $\bm{H}$. -/
theorem isDSeparated_sensingModelingBN_beta_Xi_given_z :
    sensingModelingBN.IsDSeparated {.beta} {.Xi} {.z} := by
  have h : sensingModelingBN.IsDSeparated {.beta} ({.Xi} ∪ {.z}) ∅ :=
    isDSeparated_sensingModelingBN_beta_Xi_z_empty
  simpa using h.weak_union

/-- In Figure 1 b), conditioning on the channel collider $\{\bm{H}\}$ itself unblocks the trail
$\bm{\beta} \to \bm{H} \leftarrow \bm{\Xi}$. -/
theorem not_isDSeparated_sensingModelingBN_beta_Xi_given_H :
    ¬ sensingModelingBN.IsDSeparated {.beta} {.Xi} {.H} := by
  intro hsep
  have hbH : sensingModelingBN.Adj .beta .H := .inr (.inl ⟨rfl, rfl⟩)
  have hXiH : sensingModelingBN.Adj .Xi .H := .inl ⟨rfl, rfl⟩
  refine hsep ⟨.beta, rfl, .Xi, rfl, .consFwd hbH (.consBwd hXiH .nil), ?_⟩
  refine ⟨by simp, sensingModelingBN.subset_ancestorSet {.H} rfl, by simp⟩

/-- **Section III.A Main Conclusion — Sensing & Channel Modeling Preserves Zero Mean and Toeplitz
Covariance** (, `letter_arxiv.tex:223-225`):
when $\bm{\beta}$ satisfies prior phase uniformity (`HasUniformPhases β P`), prior path/phase
independence (`HasIndependentPhases β Ξ P`), and independence from $(\bm{\Xi}, \bm{z})$
(`IndepFun β (fun ω ↦ (Ξ ω, z ω)) P`, as guaranteed by the $d$-separation
`isDSeparated_sensingModelingBN_beta_Xi_z_empty` in Figure 1 b)), conditional phase uniformity
`HasJointCondUniformPhases β Ξ z P` holds and Theorem 1 guarantees
$$\mathbb{E}[\bm{H} \mid \bm{z}] = \bm{0} \quad \text{and} \quad
\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z}] \in \bar{\mathcal{C}}_{\mathcal{T}}.$$ -/
theorem sensing_modeling_preserves_zero_mean_and_toeplitz
    {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z)
    (hp_sqrt : ∀ ℓ : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p) P)
    (hp_prod :
      ∀ ℓ ℓ' : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p * Real.sqrt (Ξ ω ℓ').p) P)
    (hunif : HasUniformPhases β P) (hind : HasIndependentPhases β Ξ P)
    (hind_z : IndepFun β (fun ω ↦ (Ξ ω, z ω)) P) :
    HasJointCondUniformPhases β Ξ z P ∧
    (∀ i : ChannelIndex M_SC M_SN M_R M_T,
      (fun ω ↦ condChannelMean M_SC M_SN M_R M_T L Δf ΔT Ξ β z P ω i) =ᵐ[P] 0) ∧
    (∀ᵐ ω ∂P, condChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P ω ∈
      fourDomainToeplitzCovSet M_SC M_SN M_R M_T) ∧
    (∀ ⦃A : Set 𝓩⦄, MeasurableSet A →
      eventChannelMean M_SC M_SN M_R M_T L Δf ΔT Ξ β z P A = 0 ∧
      eventChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P A ∈
        fourDomainToeplitzCovSet M_SC M_SN M_R M_T) := by
  have hcond := hasJointCondUniformPhases_of_indepFun hunif hind hΞ.aemeasurable hz.aemeasurable
    hind_z
  exact ⟨hcond, beta_main M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz hp_sqrt hp_prod hcond⟩

/-- Canonical measurable value types assigned to the four nodes of `ChannelNode`
($\bm{\Xi}, \bm{\beta}, \bm{H}, \bm{z}$) for instantiating `ProbabilityTheory.blockCondIndep` and
`ProbabilityTheory.IsDirectedGlobalMarkov` on `sensingModelingBN` and `directInferenceBN`.
Using `ULift` keeps all four node value types in the same universe as `𝓩 : Type*`. -/
def ChannelNodeVal (M_SC M_SN M_R M_T L : ℕ) (𝓩 : Type*) : ChannelNode → Type _
  | .Xi => ULift (ChannelParams L)
  | .beta => ULift (Fin L → ℝ)
  | .H => ULift (ChannelIndex M_SC M_SN M_R M_T → ℂ)
  | .z => 𝓩

/-- Measurable space structure on `ChannelNodeVal M_SC M_SN M_R M_T L 𝓩 v`. -/
instance instMeasurableSpaceChannelNodeVal {M_SC M_SN M_R M_T L : ℕ} {𝓩 : Type*}
    [m𝓩 : MeasurableSpace 𝓩] :
    ∀ v : ChannelNode, MeasurableSpace (ChannelNodeVal M_SC M_SN M_R M_T L 𝓩 v)
  | .Xi => inferInstanceAs (MeasurableSpace (ULift (ChannelParams L)))
  | .beta => inferInstanceAs (MeasurableSpace (ULift (Fin L → ℝ)))
  | .H => inferInstanceAs (MeasurableSpace (ULift (ChannelIndex M_SC M_SN M_R M_T → ℂ)))
  | .z => m𝓩

/-- Random-variable family indexed by `ChannelNode` pairing non-phase parameters $\bm{\Xi}$,
phases $\bm{\beta}$, channel vector $\bm{H}$ (`channelVec`), and side information $\bm{z}$. -/
noncomputable def channelVarFamily {Ω 𝓩 : Type*} (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : Ω → ChannelParams L) (β : Ω → Fin L → ℝ) (z : Ω → 𝓩) :
    ∀ v : ChannelNode, Ω → ChannelNodeVal M_SC M_SN M_R M_T L 𝓩 v
  | .Xi, ω => ULift.up (Ξ ω)
  | .beta, ω => ULift.up (β ω)
  | .H, ω => ULift.up (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω))
  | .z, ω => z ω

/-- Measurability of every coordinate of `channelVarFamily`. -/
theorem measurable_channelVarFamily {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z : Ω → 𝓩}
    (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z) :
    ∀ v : ChannelNode, Measurable (channelVarFamily M_SC M_SN M_R M_T L Δf ΔT Ξ β z v)
  | .Xi => measurable_up.comp hΞ
  | .beta => measurable_up.comp hβ
  | .H => by
    refine measurable_up.comp (measurable_pi_iff.mpr fun i ↦ ?_)
    simp only [channelVec_apply]
    refine Finset.measurable_sum Finset.univ fun ℓ _ ↦ ?_
    have hΞℓ : Measurable fun ω ↦ Ξ ω ℓ := (measurable_pi_apply ℓ).comp hΞ
    have hp : Measurable fun ω ↦ ((Real.sqrt (Ξ ω ℓ).p : ℝ) : ℂ) := by
      have hp0 := measurable_pathParams_p.comp hΞℓ
      fun_prop
    have hphase : Measurable fun ω ↦ Complex.exp (-Complex.I * (β ω ℓ : ℂ)) := by
      have hβℓ := (measurable_pi_apply ℓ).comp hβ
      fun_prop
    have hsteer : Measurable fun ω ↦ pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (Ξ ω ℓ) i := by
      rcases i with ⟨i_f, i_t, i_R, i_T⟩
      simp only [pathSteeringVec_def, fourDomainVec_apply, freqSteeringVec_apply,
        timeSteeringVec_apply, rxSteeringVec_apply, txSteeringVec_apply]
      have hτ := measurable_pathParams_τ.comp hΞℓ
      have hν := measurable_pathParams_ν.comp hΞℓ
      have hR := measurable_pathParams_θ_R.comp hΞℓ
      have hT := measurable_pathParams_θ_T.comp hΞℓ
      fun_prop
    exact (hp.mul hphase).mul hsteer
  | .z => hz

/-- In `PaperLib.Probability.GraphicalModel.DSeparation`'s `Digraph.DSeparated` formulation,
$\bm{\beta}$ is $d$-separated from $\{\bm{\Xi}, \bm{z}\}$ by $\emptyset$ in `sensingModelingBN`. -/
theorem dSeparated_sensingModelingBN_beta_Xi_z_empty :
    sensingModelingBN.DSeparated {.beta} {.Xi, .z} ∅ := by
  have hsub : ({.Xi, .z} : Set ChannelNode) ⊆
      sensingModelingBN.nonDescendants .beta \ sensingModelingBN.inNeighborSet .beta := by
    intro x hx
    have hnd := subset_nonDescendant_beta_sensingModelingBN hx
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Digraph.mem_descendantSet_iff,
      Set.mem_singleton_iff, exists_eq_left] at hnd
    exact ⟨Digraph.mem_nonDescendants_iff.mpr hnd.1, hnd.2⟩
  have h := (isAcyclic_sensingModelingBN.dSeparated_singleton_nonDescendants .beta).mono_right hsub
  rwa [inNeighborSet_beta_sensingModelingBN] at h

private lemma indep_of_subsigmaCondIndep_bot {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : @Measure Ω m₀} [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀) (hsub : SubsigmaCondIndep ⊥ m₁ m₂ P) :
    Indep m₁ m₂ P := by
  rw [@ProbabilityTheory.Indep_iff Ω m₁ m₂ m₀ P]
  intro t₁ t₂ ht₁ ht₂
  have ht₁' : @MeasurableSet Ω m₀ t₁ := hm₁ _ ht₁
  have ht₂' : @MeasurableSet Ω m₀ t₂ := hm₂ _ ht₂
  have hae := (subsigmaCondIndep_iff.mp hsub) ht₁ ht₂
  obtain ⟨ω, hω⟩ := hae.exists
  simp only [Pi.mul_apply, MeasureTheory.condExp_bot] at hω
  have hI (s : Set Ω) (hs : @MeasurableSet Ω m₀ s) :
      ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x ∂P = P.real s := by
    rw [MeasureTheory.integral_indicator (μ := P) hs, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_one]
  rw [hI _ (ht₁'.inter ht₂'), hI _ ht₁', hI _ ht₂',
    Measure.real_def, Measure.real_def, Measure.real_def, ← ENNReal.toReal_mul] at hω
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp hω

/-- In `sensingModelingBN`, block conditional independence
`blockCondIndep (channelVarFamily ...) P {.beta} {.Xi, .z} ∅` entails unconditional
probabilistic independence `IndepFun β (fun ω ↦ (Ξ ω, z ω)) P` (without requiring
`StandardBorelSpace Ω`). -/
theorem indepFun_of_blockCondIndep_empty {Ω 𝓩 : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝓩]
    (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z)
    (hblock : blockCondIndep (channelVarFamily M_SC M_SN M_R M_T L Δf ΔT Ξ β z) P
      {.beta} {.Xi, .z} ∅) :
    IndepFun β (fun ω ↦ (Ξ ω, z ω)) P := by
  let X := channelVarFamily M_SC M_SN M_R M_T L Δf ΔT Ξ β z
  have hX := measurable_channelVarFamily M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz
  have hm₁ : TauCeti.Probability.blockSigma X {.beta} ≤ mΩ :=
    TauCeti.Probability.blockSigma_le _ fun v _ ↦ hX v
  have hm₂ : TauCeti.Probability.blockSigma X {.Xi, .z} ≤ mΩ :=
    TauCeti.Probability.blockSigma_le _ fun v _ ↦ hX v
  have hsub : SubsigmaCondIndep ⊥ (TauCeti.Probability.blockSigma X {.beta})
      (TauCeti.Probability.blockSigma X {.Xi, .z}) P := by
    simpa [blockCondIndep_iff, TauCeti.Probability.blockSigma_empty] using hblock
  have hind := indep_of_subsigmaCondIndep_bot hm₁ hm₂ hsub
  have hβ_m1 : Measurable[TauCeti.Probability.blockSigma X {.beta}] β :=
    measurable_down.comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (i := ChannelNode.beta)
        (Set.mem_singleton _))
  have hXi_m2 : Measurable[TauCeti.Probability.blockSigma X {.Xi, .z}] Ξ :=
    measurable_down.comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (i := ChannelNode.Xi)
        (Set.mem_insert ChannelNode.Xi {ChannelNode.z}))
  have hz_m2 : Measurable[TauCeti.Probability.blockSigma X {.Xi, .z}] z :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (i := ChannelNode.z)
      (Set.mem_insert_of_mem ChannelNode.Xi (Set.mem_singleton ChannelNode.z))
  have hXiz_m2 : Measurable[TauCeti.Probability.blockSigma X {.Xi, .z}] (fun ω ↦ (Ξ ω, z ω)) :=
    hXi_m2.prodMk hz_m2
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  exact (ProbabilityTheory.Indep_iff _ _ P).mp hind (β ⁻¹' s) ((fun ω ↦ (Ξ ω, z ω)) ⁻¹' t)
    (hβ_m1 hs) (hXiz_m2 ht)

/-- **Section III.A Graphical Markov Bridge (`IsDirectedGlobalMarkov` → Theorem 1)**:
if the channel random-variable family `channelVarFamily` satisfies the directed global Markov
property `IsDirectedGlobalMarkov sensingModelingBN (blockCondIndep ... P)` on Figure 1 b) together
with prior phase uniformity `HasUniformPhases β P` and prior phase independence
`HasIndependentPhases β Ξ P`, then `d`-separation `dSeparated_sensingModelingBN_beta_Xi_z_empty`
yields `IndepFun β (fun ω ↦ (Ξ ω, z ω)) P`, `HasJointCondUniformPhases β Ξ z P`, zero conditional
mean, and four-domain Toeplitz conditional covariance. -/
theorem sensing_modeling_of_isDirectedGlobalMarkov
    {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z)
    (hp_sqrt : ∀ ℓ : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p) P)
    (hp_prod :
      ∀ ℓ ℓ' : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p * Real.sqrt (Ξ ω ℓ').p) P)
    (hunif : HasUniformPhases β P) (hind : HasIndependentPhases β Ξ P)
    (hGM : IsDirectedGlobalMarkov sensingModelingBN
      (blockCondIndep (channelVarFamily M_SC M_SN M_R M_T L Δf ΔT Ξ β z) P)) :
    HasJointCondUniformPhases β Ξ z P ∧
    (∀ i : ChannelIndex M_SC M_SN M_R M_T,
      (fun ω ↦ condChannelMean M_SC M_SN M_R M_T L Δf ΔT Ξ β z P ω i) =ᵐ[P] 0) ∧
    (∀ᵐ ω ∂P, condChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P ω ∈
      fourDomainToeplitzCovSet M_SC M_SN M_R M_T) ∧
    (∀ ⦃A : Set 𝓩⦄, MeasurableSet A →
      eventChannelMean M_SC M_SN M_R M_T L Δf ΔT Ξ β z P A = 0 ∧
      eventChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P A ∈
        fourDomainToeplitzCovSet M_SC M_SN M_R M_T) := by
  have hX := measurable_channelVarFamily M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz
  have hblock :=
    (isDirectedGlobalMarkov_blockCondIndep_iff_forall_dSeparated hX sensingModelingBN).mp hGM
      dSeparated_sensingModelingBN_beta_Xi_z_empty
  exact sensing_modeling_preserves_zero_mean_and_toeplitz M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz
    hp_sqrt hp_prod hunif hind
    (indepFun_of_blockCondIndep_empty M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz hblock)

end SensingModelingSetup

/-! ### 3. Section III.B & Figure 1 c): Direct Inference Setup -/

section DirectInferenceSetup

/-- Topological index on `ChannelNode` for the direct inference setup (Figure 1 c), where
$\bm{\Xi} \to \bm{H}$, $\bm{\beta} \to \bm{H}$, and $\bm{H} \to \bm{z}$). -/
def ChannelNode.inferenceTopoIndex : ChannelNode → ℕ
  | .Xi => 0
  | .beta => 1
  | .H => 2
  | .z => 3

/-- The Bayesian network of the direct inference setup in Figure 1 c) (,
Section III.B , `letter_arxiv.tex:226-229`,
`plots/prob_graphs_figure.pdf` panel c)), with directed edges $\bm{\Xi} \to \bm{H}$,
$\bm{\beta} \to \bm{H}$, and $\bm{H} \to \bm{z}$. -/
def directInferenceBN : Digraph ChannelNode where
  Adj u v :=
    (u = .Xi ∧ v = .H) ∨ (u = .beta ∧ v = .H) ∨ (u = .H ∧ v = .z)

/-- Adjacency characterization for `directInferenceBN`. -/
@[simp, grind =]
theorem directInferenceBN_adj (u v : ChannelNode) :
    directInferenceBN.Adj u v ↔
      (u = .Xi ∧ v = .H) ∨ (u = .beta ∧ v = .H) ∨ (u = .H ∧ v = .z) := .rfl

/-- The direct-inference Bayesian network `directInferenceBN` (Figure 1 c)) is a directed acyclic
graph. -/
theorem isAcyclic_directInferenceBN : directInferenceBN.IsAcyclic :=
  isAcyclic_of_topo ChannelNode.inferenceTopoIndex
    (by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

/-- In `directInferenceBN`, the phase node $\bm{\beta}$ has no incoming edges. -/
@[simp]
theorem inNeighborSet_beta_directInferenceBN :
    directInferenceBN.inNeighborSet .beta = ∅ := by
  ext u
  simp [Digraph.mem_inNeighborSet_iff]

/-- In `directInferenceBN` (Figure 1 c)), the side-information node $\bm{z}$ is a descendant of the
channel collider $\bm{H}$ via the directed edge $\bm{H} \to \bm{z}$. -/
theorem mem_ancestorSet_z_H_directInferenceBN :
    ChannelNode.H ∈ directInferenceBN.ancestorSet {.z} :=
  ⟨.z, rfl, .single (.inr (.inr ⟨rfl, rfl⟩))⟩

/-- In Figure 1 c) (`letter_arxiv.tex:228`), $\bm{\beta}$ and $\bm{z}$ are not $d$-separated by the
empty set $\emptyset$ because the directed chain $\bm{\beta} \to \bm{H} \to \bm{z}$ is active. -/
theorem not_isDSeparated_directInferenceBN_beta_z_empty :
    ¬ directInferenceBN.IsDSeparated {.beta} {.z} ∅ := by
  intro hsep
  have hbH : directInferenceBN.Adj .beta .H := .inr (.inl ⟨rfl, rfl⟩)
  have hHz : directInferenceBN.Adj .H .z := .inr (.inr ⟨rfl, rfl⟩)
  exact hsep ⟨.beta, rfl, .z, rfl, .consFwd hbH (.consFwd hHz .nil), by simp⟩

/-- In Figure 1 c) (`letter_arxiv.tex:228`), conditioning on $\{\bm{\Xi}\}$ does not block the
directed chain $\bm{\beta} \to \bm{H} \to \bm{z}$, so $\bm{\beta}$ and $\bm{z}$ are not
$d$-separated by $\{\bm{\Xi}\}$. -/
theorem not_isDSeparated_directInferenceBN_beta_z_given_Xi :
    ¬ directInferenceBN.IsDSeparated {.beta} {.z} {.Xi} := by
  intro hsep
  have hbH : directInferenceBN.Adj .beta .H := .inr (.inl ⟨rfl, rfl⟩)
  have hHz : directInferenceBN.Adj .H .z := .inr (.inr ⟨rfl, rfl⟩)
  exact hsep ⟨.beta, rfl, .z, rfl, .consFwd hbH (.consFwd hHz .nil), by simp⟩

/-- In Figure 1 c) (`letter_arxiv.tex:228`), $\bm{\beta}$ and $\bm{\Xi}$ are $d$-separated by the
empty set $\emptyset$ because $\bm{H}$ is an unconditioned head-to-head collider along
$\bm{\beta} \to \bm{H} \leftarrow \bm{\Xi}$. -/
theorem isDSeparated_directInferenceBN_beta_Xi_empty :
    directInferenceBN.IsDSeparated {.beta} {.Xi} ∅ := by
  have hstep : ∀ {a b : ChannelNode},
      directInferenceBN.Adj a b → a.inferenceTopoIndex < b.inferenceTopoIndex := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  have hle : ∀ {a b : ChannelNode}, ReflTransGen directInferenceBN.Adj a b →
      a.inferenceTopoIndex ≤ b.inferenceTopoIndex := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (hstep h).le
  have hsub : ({.Xi} : Set ChannelNode) ⊆
      (Set.univ \ directInferenceBN.descendantSet {.beta}) \
        directInferenceBN.inNeighborSet .beta := by
    rintro x rfl
    simp only [inNeighborSet_beta_directInferenceBN, Set.sdiff_empty, Set.mem_sdiff, Set.mem_univ,
      true_and, Digraph.mem_descendantSet_iff, Set.mem_singleton_iff, exists_eq_left]
    exact fun h ↦ absurd (hle h) (by decide)
  have h :=
    (isAcyclic_directInferenceBN.isDSeparated_singleton_nonDescendant .beta).mono_right hsub
  simpa using h

/-- In Figure 1 c) (`letter_arxiv.tex:228`), conditioning on the side information $\{\bm{z}\}$
unblocks the collider trail $\bm{\beta} \to \bm{H} \leftarrow \bm{\Xi}$ because $\bm{z}$ is a
descendant of $\bm{H}$, so $\bm{\beta}$ and $\bm{\Xi}$ are not $d$-separated by $\{\bm{z}\}$. -/
theorem not_isDSeparated_directInferenceBN_beta_Xi_given_z :
    ¬ directInferenceBN.IsDSeparated {.beta} {.Xi} {.z} := by
  intro hsep
  have hbH : directInferenceBN.Adj .beta .H := .inr (.inl ⟨rfl, rfl⟩)
  have hXiH : directInferenceBN.Adj .Xi .H := .inl ⟨rfl, rfl⟩
  refine hsep ⟨.beta, rfl, .Xi, rfl, .consFwd hbH (.consBwd hXiH .nil), ?_⟩
  exact ⟨by simp, mem_ancestorSet_z_H_directInferenceBN, by simp⟩

end DirectInferenceSetup

end Papers.arxiv_2406_04282
