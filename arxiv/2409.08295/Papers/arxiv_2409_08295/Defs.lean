module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kořenek, Pavel Sanda, Jaroslav
   Hlinka, "Higher order definition of causality by optimally conditioned transfer entropy",
   arXiv:2409.08295 (v1), https://arxiv.org/abs/2409.08295v1, DOI:
   https://doi.org/10.1103/PhysRevE.111.L042302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import Mathlib.Data.Finset.Powerset

/-!
# Definitions for Higher-Order Causality via Optimally Conditioned Transfer Entropy

Core mathematical definitions from Kořenek, Sanda, and Hlinka, *Higher order definition of
causality by optimally conditioned transfer entropy* (`arXiv:2409.08295v1`, `Phys. Rev. E` 111,
L042302, 2025).

## Main declarations

- `Papers.arxiv_2409_08295.subFamily`: Restriction of a family of candidate source random
  variables `X : Π i : ι, Ω → α i` to a finite subset `S : Finset ι`.
- `Papers.arxiv_2409_08295.multivariateTE`: Multivariate transfer entropy
  `I(X_I; Y | X_{univ \ I})`.
- `Papers.arxiv_2409_08295.pairwiseTE`: Classical pairwise transfer entropy
  `I(X_i; Y | X_{univ \ {i}})`.
- `Papers.arxiv_2409_08295.octe`: Optimally conditioned transfer entropy
  `min_{S ⊆ univ \ I} I(X_I; Y | X_S)`.
- `Papers.arxiv_2409_08295.HasCausalEffect`: Unaccountable causal effect predicate requiring
  `0 < I(X_I; Y | X_S)` for all `S ⊆ univ \ I`.
- `Papers.arxiv_2409_08295.IsMinimalCausalSet`: Irreducible higher-order causal set having a
  causal effect with no proper subset having a causal effect.
- `Papers.arxiv_2409_08295.DirectedHypergraph`: Directed hypergraph `(V, E)` with
  `E ⊆ P(V) × P(V)`, specialized to causal and minimal causal hypergraphs.
- `Papers.arxiv_2409_08295.octeReal` and `Papers.arxiv_2409_08295.octeBits`: Real-valued
  finite-alphabet OCTE in nats and bits, plus the three-variable partial information
  decomposition `Papers.arxiv_2409_08295.octePID` and `Papers.arxiv_2409_08295.WilliamsBeerPID`.
- `Papers.arxiv_2409_08295.StructuralSystem` and
  `Papers.arxiv_2409_08295.HasInterventionalDirectCausalEffect`: Interventional direct causal
  effect across all fixed subsets of remaining variables.

## Source correspondence

- Directed hypergraph $(V, E)$: `main.tex` line 106.
- Pairwise and multivariate transfer entropy: `main.tex` lines 124–134.
- Unaccountable causal effect & optimally conditioned transfer entropy: `main.tex` lines 188–201.
- Irreducible / non-inherited higher-order causal effect: `main.tex` lines 206–210.
- Three-variable partial information decomposition from OCTE: `main.tex` line 210.
- Interventional direct causal effect across fixed subsets: `main.tex` lines 278–286.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Papers.arxiv_2409_08295

section SubFamily

variable {Ω ι : Type*} {α : ι → Type*}

/-- Restriction of a candidate source family `X : Π i : ι, Ω → α i` to a finite subset `S`. -/
def subFamily (X : Π i : ι, Ω → α i) (S : Finset ι) (ω : Ω) : Π i : S, α i :=
  fun i ↦ X i.1 ω

/-- Definitional unfolding of `subFamily`. -/
lemma subFamily_def (X : Π i : ι, Ω → α i) (S : Finset ι) :
    subFamily X S = fun ω (i : S) ↦ X i.1 ω := rfl

/-- Evaluation of `subFamily` at an element `i : S` and outcome `ω : Ω`. -/
@[simp, grind =]
lemma subFamily_apply (X : Π i : ι, Ω → α i) (S : Finset ι) (ω : Ω) (i : S) :
    subFamily X S ω i = X i.1 ω := rfl

/-- Measurability of `subFamily X S` when every component `X i` is measurable. -/
lemma measurable_subFamily [MeasurableSpace Ω] [∀ i, MeasurableSpace (α i)]
    {X : Π i : ι, Ω → α i} (hX : ∀ i, Measurable (X i)) (S : Finset ι) :
    Measurable (subFamily X S) :=
  Measurable.of_eval fun i ↦ hX i.1

/-- `AEMeasurable` for `subFamily X S` when every component `X i` is `AEMeasurable`. -/
lemma aemeasurable_subFamily [MeasurableSpace Ω] [∀ i, MeasurableSpace (α i)]
    {P : Measure Ω} {X : Π i : ι, Ω → α i} (hX : ∀ i, AEMeasurable (X i) P) (S : Finset ι) :
    AEMeasurable (subFamily X S) P :=
  AEMeasurable.of_eval fun i ↦ hX i.1

end SubFamily

section InformationTheoreticCausality

variable {Ω ι β : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
  [∀ i, Nonempty (α i)]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]

/-- Multivariate transfer entropy `TE_{X_I → Y} = I(X_I; Y | X_{univ \ I})`. -/
def multivariateTE (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (I : Finset ι) : ℝ≥0∞ :=
  condMutualInfoRV (subFamily X I) Y (subFamily X (Finset.univ \ I)) P

/-- Definitional unfolding of `multivariateTE`. -/
lemma multivariateTE_def (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (I : Finset ι) :
    multivariateTE X Y P I =
      condMutualInfoRV (subFamily X I) Y (subFamily X (Finset.univ \ I)) P := rfl

/-- Classical pairwise transfer entropy `TE_{X_i → Y} = I(X_i; Y | X_{univ \ {i}})`. -/
def pairwiseTE (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (i : ι) : ℝ≥0∞ :=
  multivariateTE X Y P {i}

/-- Definitional unfolding of `pairwiseTE`. -/
lemma pairwiseTE_def (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (i : ι) :
    pairwiseTE X Y P i = multivariateTE X Y P {i} := rfl

/-- Optimally conditioned transfer entropy
`OCTE_{X_I → Y} = min_{S ⊆ univ \ I} I(X_I; Y | X_S)`. -/
def octe (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (I : Finset ι) : ℝ≥0∞ :=
  ⨅ S ∈ (Finset.univ \ I).powerset, condMutualInfoRV (subFamily X I) Y (subFamily X S) P

/-- Definitional unfolding of `octe`. -/
lemma octe_def (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (I : Finset ι) :
    octe X Y P I =
      ⨅ S ∈ (Finset.univ \ I).powerset,
        condMutualInfoRV (subFamily X I) Y (subFamily X S) P := rfl

/-- A source subset `X_I` has an unaccountable causal effect on `Y` iff
`I(X_I; Y | X_S) > 0` for every conditioning subset `S ⊆ univ \ I`. -/
def HasCausalEffect (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (I : Finset ι) : Prop :=
  ∀ S ⊆ Finset.univ \ I, 0 < condMutualInfoRV (subFamily X I) Y (subFamily X S) P

/-- Characterization of `HasCausalEffect`. -/
@[simp, grind =]
lemma hasCausalEffect_iff (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (I : Finset ι) :
    HasCausalEffect X Y P I ↔
      ∀ S ⊆ Finset.univ \ I, 0 < condMutualInfoRV (subFamily X I) Y (subFamily X S) P :=
  Iff.rfl

/-- A source subset `X_I` is a minimal (irreducible) higher-order causal set for `Y` iff it has
a causal effect on `Y` and no proper subset `J ⊂ I` has a causal effect on `Y`. -/
def IsMinimalCausalSet (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (I : Finset ι) : Prop :=
  HasCausalEffect X Y P I ∧ ∀ J ⊂ I, ¬ HasCausalEffect X Y P J

/-- Characterization of `IsMinimalCausalSet`. -/
@[simp, grind =]
lemma isMinimalCausalSet_iff (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (I : Finset ι) :
    IsMinimalCausalSet X Y P I ↔
      HasCausalEffect X Y P I ∧ ∀ J ⊂ I, ¬ HasCausalEffect X Y P J :=
  Iff.rfl

end InformationTheoreticCausality

section CausalHypergraph

/-- A directed hypergraph `(V, E)` consists of a vertex set `vertexSet ⊆ V` and a set `edgeSet`
of directed hyperedges `(D, C)` with tail `D ⊆ vertexSet` and head `C ⊆ vertexSet`. -/
@[ext]
structure DirectedHypergraph (V : Type*) where
  /-- The set of vertices of the directed hypergraph. -/
  vertexSet : Set V
  /-- The set of directed hyperedges `(tail, head)`. -/
  edgeSet : Set (Set V × Set V)
  /-- Every hyperedge has tail contained in `vertexSet`. -/
  tail_subset_vertexSet : ∀ ⦃e⦄, e ∈ edgeSet → e.1 ⊆ vertexSet
  /-- Every hyperedge has head contained in `vertexSet`. -/
  head_subset_vertexSet : ∀ ⦃e⦄, e ∈ edgeSet → e.2 ⊆ vertexSet

/-- Membership of a hyperedge `(D, C)` in the causal hypergraph induced by `HasCausalEffect`
from candidate sources `ι` to a target node `target : V`. -/
def causalHypergraph {Ω ι V β : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    [∀ i, Nonempty (α i)]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (srcNode : ι → V) (target : V)
    (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] :
    DirectedHypergraph V where
  vertexSet := Set.range srcNode ∪ {target}
  edgeSet := {e | ∃ I : Finset ι, HasCausalEffect X Y P I ∧ e = (srcNode '' (I : Set ι), {target})}
  tail_subset_vertexSet := by
    rintro e ⟨I, _, rfl⟩ x ⟨i, _, rfl⟩
    exact Or.inl ⟨i, rfl⟩
  head_subset_vertexSet := by
    rintro e ⟨I, _, rfl⟩ x hx
    exact Or.inr hx

/-- Membership of a hyperedge `(D, C)` in the minimal (irreducible) causal hypergraph induced by
`IsMinimalCausalSet`. -/
def minimalCausalHypergraph {Ω ι V β : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    [∀ i, Nonempty (α i)]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (srcNode : ι → V) (target : V)
    (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P] :
    DirectedHypergraph V where
  vertexSet := Set.range srcNode ∪ {target}
  edgeSet :=
    {e | ∃ I : Finset ι, IsMinimalCausalSet X Y P I ∧ e = (srcNode '' (I : Set ι), {target})}
  tail_subset_vertexSet := by
    rintro e ⟨I, _, rfl⟩ x ⟨i, _, rfl⟩
    exact Or.inl ⟨i, rfl⟩
  head_subset_vertexSet := by
    rintro e ⟨I, _, rfl⟩ x hx
    exact Or.inr hx

/-- Characterization of hyperedges in `causalHypergraph`. -/
@[simp, grind =]
lemma mem_causalHypergraph_edgeSet {Ω ι V β : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    [∀ i, Nonempty (α i)]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (srcNode : ι → V) (target : V)
    (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (e : Set V × Set V) :
    e ∈ (causalHypergraph srcNode target X Y P).edgeSet ↔
      ∃ I : Finset ι, HasCausalEffect X Y P I ∧ e = (srcNode '' (I : Set ι), {target}) :=
  Iff.rfl

/-- Characterization of hyperedges in `minimalCausalHypergraph`. -/
@[simp, grind =]
lemma mem_minimalCausalHypergraph_edgeSet {Ω ι V β : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, StandardBorelSpace (α i)]
    [∀ i, Nonempty (α i)]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    (srcNode : ι → V) (target : V)
    (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (e : Set V × Set V) :
    e ∈ (minimalCausalHypergraph srcNode target X Y P).edgeSet ↔
      ∃ I : Finset ι, IsMinimalCausalSet X Y P I ∧ e = (srcNode '' (I : Set ι), {target}) :=
  Iff.rfl

end CausalHypergraph

section FiniteAlphabetAndPID

variable {Ω ι β : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
  [Fintype β] [MeasurableSpace β]

/-- Real-valued finite-alphabet optimally conditioned transfer entropy in nats (`log` base `e`). -/
def octeReal (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω) (I : Finset ι) : ℝ :=
  sInf ((fun S ↦ condMutualInfoRVReal (subFamily X I) Y (subFamily X S) P) ''
    ((Finset.univ \ I).powerset : Set (Finset ι)))

/-- Definitional unfolding of `octeReal`. -/
lemma octeReal_def (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω) (I : Finset ι) :
    octeReal X Y P I =
      sInf ((fun S ↦ condMutualInfoRVReal (subFamily X I) Y (subFamily X S) P) ''
        ((Finset.univ \ I).powerset : Set (Finset ι))) := rfl

/-- Real-valued finite-alphabet optimally conditioned transfer entropy in bits (`log` base `2`). -/
def octeBits (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω) (I : Finset ι) : ℝ :=
  octeReal X Y P I / Real.log 2

/-- Definitional unfolding of `octeBits`. -/
lemma octeBits_def (X : Π i : ι, Ω → α i) (Y : Ω → β) (P : Measure Ω) (I : Finset ι) :
    octeBits X Y P I = octeReal X Y P I / Real.log 2 := rfl

omit [Fintype β] in
/-- Williams–Beer partial information decomposition (PID) predicate for two sources
`(X₁, X₂)` and target `Y` into unique informations `(U₁, U₂)`, redundancy `R`, and synergy `S`. -/
def WilliamsBeerPID {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (P : Measure Ω)
    (U₁ U₂ R S : ℝ) : Prop :=
  0 ≤ U₁ ∧ 0 ≤ U₂ ∧ 0 ≤ R ∧ 0 ≤ S ∧
    (mutualInfoRV X₁ Y P).toReal = U₁ + R ∧
    (mutualInfoRV X₂ Y P).toReal = U₂ + R ∧
    (mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P).toReal = U₁ + U₂ + R + S

omit [Fintype β] in
/-- Characterization of `WilliamsBeerPID`. -/
@[simp, grind =]
lemma williamsBeerPID_iff {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (P : Measure Ω)
    (U₁ U₂ R S : ℝ) :
    WilliamsBeerPID X₁ X₂ Y P U₁ U₂ R S ↔
      0 ≤ U₁ ∧ 0 ≤ U₂ ∧ 0 ≤ R ∧ 0 ≤ S ∧
        (mutualInfoRV X₁ Y P).toReal = U₁ + R ∧
        (mutualInfoRV X₂ Y P).toReal = U₂ + R ∧
        (mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P).toReal = U₁ + U₂ + R + S :=
  Iff.rfl

/-- Three-variable PID quadruple `(U₁, U₂, R, S)` constructed from OCTE by setting
`U₁ = min(I(X₁; Y), I(X₁; Y | X₂))`, `U₂ = min(I(X₂; Y), I(X₂; Y | X₁))`,
`R = I(X₁; Y) - U₁`, and `S = I((X₁, X₂); Y) - U₁ - U₂ - R`. -/
def octePID {α₁ α₂ : Type*} [Fintype α₁] [MeasurableSpace α₁]
    [Fintype α₂] [MeasurableSpace α₂]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (P : Measure Ω) : ℝ × ℝ × ℝ × ℝ :=
  let U₁ := min (mutualInfoRV X₁ Y P).toReal (condMutualInfoRVReal X₁ Y X₂ P)
  let U₂ := min (mutualInfoRV X₂ Y P).toReal (condMutualInfoRVReal X₂ Y X₁ P)
  let R := (mutualInfoRV X₁ Y P).toReal - U₁
  let S := (mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P).toReal - U₁ - U₂ - R
  (U₁, U₂, R, S)

/-- Definitional unfolding of `octePID`. -/
lemma octePID_def {α₁ α₂ : Type*} [Fintype α₁] [MeasurableSpace α₁]
    [Fintype α₂] [MeasurableSpace α₂]
    (X₁ : Ω → α₁) (X₂ : Ω → α₂) (Y : Ω → β) (P : Measure Ω) :
    octePID X₁ X₂ Y P =
      let U₁ := min (mutualInfoRV X₁ Y P).toReal (condMutualInfoRVReal X₁ Y X₂ P)
      let U₂ := min (mutualInfoRV X₂ Y P).toReal (condMutualInfoRVReal X₂ Y X₁ P)
      let R := (mutualInfoRV X₁ Y P).toReal - U₁
      let S := (mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) Y P).toReal - U₁ - U₂ - R
      (U₁, U₂, R, S) := rfl

end FiniteAlphabetAndPID

section InterventionalCausality

/-- Structural causal equation `Y = mechanism X ε` with background noise distribution `noiseMeasure`
and observational source law `sourceMeasure`, modeling Pearl-style interventions. -/
structure StructuralSystem (ι : Type*) [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ i, MeasurableSpace (α i)]
    (β : Type*) [MeasurableSpace β]
    (ε : Type*) [MeasurableSpace ε] where
  /-- Deterministic structural assignment producing the target `Y`. -/
  mechanism : (Π i : ι, α i) → ε → β
  /-- Measurability of `mechanism`. -/
  measurable_mechanism : Measurable (Function.uncurry mechanism)
  /-- Observational joint distribution of the candidate sources. -/
  sourceMeasure : Measure (Π i : ι, α i)
  /-- Background noise distribution. -/
  noiseMeasure : Measure ε

/-- Interventional output distribution `P(Y_{x_I, s} ∈ A)` obtained by clamping coordinates in
`I` to `xI`, clamping coordinates in `S` to `s`, and integrating over the remaining sources and
background noise. -/
def interventionalLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {β : Type*} [MeasurableSpace β]
    {ε : Type*} [MeasurableSpace ε]
    (M : StructuralSystem ι α β ε)
    {I S : Finset ι} (xI : Π i : I, α i) (s : Π i : S, α i) : Measure β :=
  (M.sourceMeasure.prod M.noiseMeasure).map fun p ↦
    M.mechanism
      (fun i ↦ if hi : i ∈ I then xI ⟨i, hi⟩ else if hs : i ∈ S then s ⟨i, hs⟩ else p.1 i)
      p.2

/-- Definitional unfolding of `interventionalLaw`. -/
lemma interventionalLaw_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {β : Type*} [MeasurableSpace β]
    {ε : Type*} [MeasurableSpace ε]
    (M : StructuralSystem ι α β ε)
    {I S : Finset ι} (xI : Π i : I, α i) (s : Π i : S, α i) :
    interventionalLaw M xI s =
      (M.sourceMeasure.prod M.noiseMeasure).map fun p ↦
        M.mechanism
          (fun i ↦ if hi : i ∈ I then xI ⟨i, hi⟩ else if hs : i ∈ S then s ⟨i, hs⟩ else p.1 i)
          p.2 := rfl

/-- Pearl's total causal effect of `I` on `Y`: there exists an intervention `xI` shifting the
output distribution away from the observational law `interventionalLaw M (I := ∅) (S := ∅)`. -/
def HasPearlTotalEffect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {β : Type*} [MeasurableSpace β]
    {ε : Type*} [MeasurableSpace ε]
    (M : StructuralSystem ι α β ε) (I : Finset ι) : Prop :=
  ∃ xI : Π i : I, α i,
    interventionalLaw M (S := ∅) xI (fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)) ≠
      interventionalLaw M (I := ∅) (S := ∅)
        (fun i ↦ False.elim (Finset.notMem_empty i.1 i.2))
        (fun i ↦ False.elim (Finset.notMem_empty i.1 i.2))

/-- Characterization of `HasPearlTotalEffect`. -/
@[simp, grind =]
lemma hasPearlTotalEffect_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {β : Type*} [MeasurableSpace β]
    {ε : Type*} [MeasurableSpace ε]
    (M : StructuralSystem ι α β ε) (I : Finset ι) :
    HasPearlTotalEffect M I ↔
      ∃ xI : Π i : I, α i,
        interventionalLaw M (S := ∅) xI (fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)) ≠
          interventionalLaw M (I := ∅) (S := ∅)
            (fun i ↦ False.elim (Finset.notMem_empty i.1 i.2))
            (fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)) :=
  Iff.rfl

/-- Pearl's controlled direct effect of `I` on `Y` holding the remaining variables `univ \ I`
fixed at some configuration `s`. -/
def HasPearlControlledDirectEffect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {β : Type*} [MeasurableSpace β]
    {ε : Type*} [MeasurableSpace ε]
    (M : StructuralSystem ι α β ε) (I : Finset ι) : Prop :=
  ∃ (s : Π i : (Finset.univ \ I : Finset ι), α i) (xI xI' : Π i : I, α i),
    interventionalLaw M xI s ≠ interventionalLaw M xI' s

/-- Characterization of `HasPearlControlledDirectEffect`. -/
@[simp, grind =]
lemma hasPearlControlledDirectEffect_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {β : Type*} [MeasurableSpace β]
    {ε : Type*} [MeasurableSpace ε]
    (M : StructuralSystem ι α β ε) (I : Finset ι) :
    HasPearlControlledDirectEffect M I ↔
      ∃ (s : Π i : (Finset.univ \ I : Finset ι), α i) (xI xI' : Π i : I, α i),
        interventionalLaw M xI s ≠ interventionalLaw M xI' s :=
  Iff.rfl

/-- Higher-order interventional direct causal effect: perturbations of `X_I` alter the output
distribution `Y` regardless of which subset `S ⊆ univ \ I` of other variables is kept fixed. -/
def HasInterventionalDirectCausalEffect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {β : Type*} [MeasurableSpace β]
    {ε : Type*} [MeasurableSpace ε]
    (M : StructuralSystem ι α β ε) (I : Finset ι) : Prop :=
  ∀ S ⊆ Finset.univ \ I, ∃ (s : Π i : S, α i) (xI xI' : Π i : I, α i),
    interventionalLaw M xI s ≠ interventionalLaw M xI' s

/-- Characterization of `HasInterventionalDirectCausalEffect`. -/
@[simp, grind =]
lemma hasInterventionalDirectCausalEffect_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {β : Type*} [MeasurableSpace β]
    {ε : Type*} [MeasurableSpace ε]
    (M : StructuralSystem ι α β ε) (I : Finset ι) :
    HasInterventionalDirectCausalEffect M I ↔
      ∀ S ⊆ Finset.univ \ I, ∃ (s : Π i : S, α i) (xI xI' : Π i : I, α i),
        interventionalLaw M xI s ≠ interventionalLaw M xI' s :=
  Iff.rfl

end InterventionalCausality

end Papers.arxiv_2409_08295
