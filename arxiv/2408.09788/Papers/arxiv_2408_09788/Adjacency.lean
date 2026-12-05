module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandala von Westenholz, Martin Atzmueller,
   Tim Römer, "Simplicial complexes in network intrusion profiling", arXiv:2408.09788,
   https://arxiv.org/abs/2408.09788. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09788.Preliminaries
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FinCases

/-!
# Simplicial Adjacencies and Degrees

Formalizes Section 3 of `arXiv:2408.09788`: $p$-upper and
strict $p$-upper adjacency, $p$-lower and strict $p$-lower adjacency, $p$-adjacency, maximal
$p$-adjacency, all associated simplicial degrees, the $p$-upper adjacency simple graph
`pUpperAdjGraph`, Examples 3.2 and 3.4, Lemma 3.5, and Lemma 3.6.

## Main declarations

- `Papers.arxiv_2408_09788.UpperAdj`, `Papers.arxiv_2408_09788.StrictUpperAdj`,
  `Papers.arxiv_2408_09788.upperDeg`, `Papers.arxiv_2408_09788.hpUpperDeg`,
  `Papers.arxiv_2408_09788.strictHpUpperDeg`, `Papers.arxiv_2408_09788.maxUpperDeg`:
  upper adjacency and upper degrees.
- `Papers.arxiv_2408_09788.LowerAdj`, `Papers.arxiv_2408_09788.StrictLowerAdj`,
  `Papers.arxiv_2408_09788.lowerDeg`, `Papers.arxiv_2408_09788.SimplicialAdj`,
  `Papers.arxiv_2408_09788.adjDeg`, `Papers.arxiv_2408_09788.MaxSimplicialAdj`,
  `Papers.arxiv_2408_09788.maxAdjDeg`, `Papers.arxiv_2408_09788.totalMaxAdjDeg`,
  `Papers.arxiv_2408_09788.maxSimplicialDeg`: lower adjacency, $p$-adjacency, maximal
  $p$-adjacency, and simplicial degree.
- `Papers.arxiv_2408_09788.pUpperAdjGraph`: simple graph on `V` induced by $p$-upper
  adjacency of vertices.
- `Papers.arxiv_2408_09788.graphAdj_iff_upperAdj_one`,
  `Papers.arxiv_2408_09788.vertex_not_lowerAdj`,
  `Papers.arxiv_2408_09788.vertex_not_simplicialAdj`: `\label{Lem: graph adjancency}`.
- `Papers.arxiv_2408_09788.lowerDeg_vertex_pos`,
  `Papers.arxiv_2408_09788.adjDeg_vertex_pos`,
  `Papers.arxiv_2408_09788.adjDeg_vertex_zero`,
  `Papers.arxiv_2408_09788.lowerDeg_vertex_zero_eq`,
  `Papers.arxiv_2408_09788.maxSimplicialDeg_vertex_eq`: `\label{Lem: properties vertex}`
  (with `lowerDeg_vertex_zero_eq` recording the sharp vertex formula).

## Source correspondence

- `\label{Def: upper adjacency and degree}` (`main.tex`,
  L456–478): `UpperAdj`, `StrictUpperAdj`, `upperDeg`, `hpUpperDeg`, `strictHpUpperDeg`,
  `maxUpperDeg`.
- Example (`main.tex:481–489`): `tetrahedron_upperAdj_three`,
  `strictUpperAdj_one_vertex_iff`.
- `\label{Def: First part adjacency and degree}` (`main.tex:492–524`): `LowerAdj`,
  `StrictLowerAdj`, `lowerDeg`, `SimplicialAdj`, `adjDeg`, `MaxSimplicialAdj`, `maxAdjDeg`,
  `totalMaxAdjDeg`, `maxSimplicialDeg`.
- Example (`main.tex:527–537`): `exampleComplex_simplicialAdj_witness`,
  `adjDeg_exampleComplex_zero`.
- `\label{Lem: graph adjancency}` (`main.tex:546–563`): `graphAdj_iff_upperAdj_one`,
  `graphAdj_iff_upperAdj_one_skeleton`, `vertex_not_lowerAdj`, `vertex_not_simplicialAdj`.
- `\label{Lem: properties vertex}` (`main.tex:567–585`): `lowerDeg_vertex_pos`,
  `adjDeg_vertex_pos`, `adjDeg_vertex_zero`, `lowerDeg_vertex_zero_eq`,
  `maxSimplicialDeg_vertex_eq`.

## Formalization Notes

- In `\label{Lem: properties vertex}` (ii) (`main.tex:571`, proof L580), the paper asserts
  $\deg_L^0(v) = 0$ for every vertex $v \in \Delta$. Whenever $v$ lies in at least one simplex
  of dimension $\ge 1$ (e.g. an edge $\{v, w\} \in \Delta$), $\{v\}$ and $\{v, w\}$ are distinct
  simplices sharing the $0$-face $\{v\}$, so $\deg_L^0(\{v\}) = |\{\sigma \in \Delta : v \in
  \sigma, \sigma \neq \{v\}\}| > 0$. Both `adjDeg_vertex_zero` ($\deg_A^0(\{v\}) = 0$) and
  `maxSimplicialDeg_vertex_eq` ($\deg^*(\{v\}) = \deg_U^*(\{v\})$) hold unconditionally.
-/

public section

namespace Papers.arxiv_2408_09788

section UpperAdjacency

variable {V : Type*}

/-- Two simplices `σ₁, σ₂ ∈ Δ` are `p`-upper adjacent (`\label{Def: upper adjacency and degree}`
(i), `main.tex:460–462`) if `σ₁ ≠ σ₂` and there exists a `p`-simplex `τ ∈ Δ` containing both. -/
def UpperAdj (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ₁ σ₂ : Finset V) : Prop :=
  σ₁ ∈ Δ ∧ σ₂ ∈ Δ ∧ σ₁ ≠ σ₂ ∧ ∃ τ ∈ Δ, τ.card = p + 1 ∧ σ₁ ⊆ τ ∧ σ₂ ⊆ τ

/-- Definitional characterization of `UpperAdj`. -/
theorem upperAdj_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ₁ σ₂ : Finset V) :
    UpperAdj Δ p σ₁ σ₂ =
      (σ₁ ∈ Δ ∧ σ₂ ∈ Δ ∧ σ₁ ≠ σ₂ ∧ ∃ τ ∈ Δ, τ.card = p + 1 ∧ σ₁ ⊆ τ ∧ σ₂ ⊆ τ) := by rfl

/-- Characterization of `UpperAdj`. -/
@[simp, grind =] theorem upperAdj_iff {Δ : AbstractSimplicialComplex V} {p : ℕ}
    {σ₁ σ₂ : Finset V} :
    UpperAdj Δ p σ₁ σ₂ ↔
      σ₁ ∈ Δ ∧ σ₂ ∈ Δ ∧ σ₁ ≠ σ₂ ∧ ∃ τ ∈ Δ, τ.card = p + 1 ∧ σ₁ ⊆ τ ∧ σ₂ ⊆ τ := by rfl

/-- `UpperAdj` is symmetric in `σ₁, σ₂`. -/
theorem UpperAdj.symm {Δ : AbstractSimplicialComplex V} {p : ℕ} {σ₁ σ₂ : Finset V}
    (h : UpperAdj Δ p σ₁ σ₂) : UpperAdj Δ p σ₂ σ₁ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, let ⟨τ, hτ, hcard, h1, h2⟩ := h.2.2.2; ⟨τ, hτ, hcard, h2, h1⟩⟩

/-- Any `p`-upper adjacency implies `1 ≤ p`. -/
theorem UpperAdj.one_le {Δ : AbstractSimplicialComplex V} {p : ℕ} {σ₁ σ₂ : Finset V}
    (h : UpperAdj Δ p σ₁ σ₂) : 1 ≤ p := by
  rcases h with ⟨h1, h2, hne, τ, -, hcard, h1τ, h2τ⟩
  by_contra hp
  have hp0 : p = 0 := by omega
  rw [hp0, zero_add] at hcard
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hs1 : σ₁ = {x} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨(Δ.isRelLowerSet_faces h1).1, fun y hy ↦ Finset.mem_singleton.mp (hx ▸ h1τ hy)⟩
  have hs2 : σ₂ = {x} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨(Δ.isRelLowerSet_faces h2).1, fun y hy ↦ Finset.mem_singleton.mp (hx ▸ h2τ hy)⟩
  exact hne (hs1.trans hs2.symm)

/-- On a finite vertex type, any `p`-upper adjacency satisfies `p ≤ simplicialDim Δ`. -/
theorem UpperAdj.le_simplicialDim [Finite V] {Δ : AbstractSimplicialComplex V} {p : ℕ}
    {σ₁ σ₂ : Finset V} (h : UpperAdj Δ p σ₁ σ₂) : p ≤ simplicialDim Δ := by
  rcases h with ⟨_, _, _, τ, hτ, hcard, _, _⟩
  have hle := card_sub_one_le_simplicialDim hτ
  omega

/-- On a finite vertex type, `UpperAdj Δ (simplicialDim Δ + 1) σ₁ σ₂` is always false
(`main.tex:465`). -/
theorem not_upperAdj_succ_simplicialDim [Finite V] {Δ : AbstractSimplicialComplex V}
    {σ₁ σ₂ : Finset V} : ¬ UpperAdj Δ (simplicialDim Δ + 1) σ₁ σ₂ := by
  intro h
  have := h.le_simplicialDim
  omega

/-- If `σ₁, σ₂` are `p`-upper adjacent and `(σ₁ ∪ σ₂).card ≤ q + 1 ≤ p + 1`, then they are
`q`-upper adjacent (with `σ₁ ∪ σ₂ ≠ ∅`). -/
theorem UpperAdj.downward {Δ : AbstractSimplicialComplex V} [DecidableEq V] {q p : ℕ}
    (hqp : q ≤ p) {σ₁ σ₂ : Finset V} (hcard_le : (σ₁ ∪ σ₂).card ≤ q + 1)
    (h : UpperAdj Δ p σ₁ σ₂) :
    UpperAdj Δ q σ₁ σ₂ := by
  rcases h with ⟨h1, h2, hne, τ, hτ, hcard, h1τ, h2τ⟩
  have hinter : (τ \ (σ₁ ∪ σ₂)).card + (σ₁ ∪ σ₂).card = p + 1 := by
    have hs := Finset.card_sdiff_add_card_inter τ (σ₁ ∪ σ₂)
    rw [Finset.inter_eq_right.mpr (Finset.union_subset h1τ h2τ), hcard] at hs
    exact hs
  have hk : q + 1 - (σ₁ ∪ σ₂).card ≤ (τ \ (σ₁ ∪ σ₂)).card := by omega
  obtain ⟨η, hηsub, hηcard⟩ := Finset.exists_subset_card_eq hk
  refine ⟨h1, h2, hne, (σ₁ ∪ σ₂) ∪ η, ?_, ?_, ?_, ?_⟩
  · refine (Δ.isRelLowerSet_faces hτ).2 ?_ ?_
    · exact Finset.union_subset (Finset.union_subset h1τ h2τ) (hηsub.trans Finset.sdiff_subset)
    · exact ((Δ.isRelLowerSet_faces h1).1.mono Finset.subset_union_left).mono
        Finset.subset_union_left
  · have hdis : Disjoint (σ₁ ∪ σ₂) η :=
      Disjoint.mono_right hηsub disjoint_sdiff_self_right
    rw [Finset.card_union_of_disjoint hdis, hηcard]
    omega
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  · exact Finset.subset_union_right.trans Finset.subset_union_left

/-- For two vertices `u, v : V`, `p`-upper adjacency (`1 ≤ p`) implies `q`-upper adjacency for
every `1 ≤ q ≤ p` (in particular, `1`-upper adjacency). -/
theorem UpperAdj.vertex_downward {Δ : AbstractSimplicialComplex V} {q p : ℕ} (hq : 1 ≤ q)
    (hqp : q ≤ p) {u v : V} (h : UpperAdj Δ p {u} {v}) : UpperAdj Δ q {u} {v} := by
  classical
  refine h.downward hqp ?_
  have hle : ({u} ∪ {v} : Finset V).card ≤ 2 :=
    (Finset.card_union_le {u} {v}).trans (by simp)
  omega

/-- Two simplices are strictly `p`-upper adjacent (`\label{Def: upper adjacency and degree}` (ii),
`main.tex:464`) iff they are `p`-upper adjacent and not `(p + 1)`-upper adjacent. -/
def StrictUpperAdj (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ₁ σ₂ : Finset V) : Prop :=
  UpperAdj Δ p σ₁ σ₂ ∧ ¬ UpperAdj Δ (p + 1) σ₁ σ₂

/-- Definitional characterization of `StrictUpperAdj`. -/
theorem strictUpperAdj_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ₁ σ₂ : Finset V) :
    StrictUpperAdj Δ p σ₁ σ₂ = (UpperAdj Δ p σ₁ σ₂ ∧ ¬ UpperAdj Δ (p + 1) σ₁ σ₂) := by rfl

/-- Characterization of `StrictUpperAdj`. -/
@[simp, grind =] theorem strictUpperAdj_iff {Δ : AbstractSimplicialComplex V} {p : ℕ}
    {σ₁ σ₂ : Finset V} :
    StrictUpperAdj Δ p σ₁ σ₂ ↔ UpperAdj Δ p σ₁ σ₂ ∧ ¬ UpperAdj Δ (p + 1) σ₁ σ₂ := by rfl

/-- The `p`-upper degree `\deg_U^p(σ)` (`\label{Def: upper adjacency and degree}` (iii),
`main.tex:468`): number of simplices `p`-upper adjacent to `σ`. -/
noncomputable def upperDeg (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ : Finset V) : ℕ :=
  Set.ncard {τ : Finset V | UpperAdj Δ p σ τ}

/-- Definitional equation for `upperDeg`. -/
theorem upperDeg_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ : Finset V) :
    upperDeg Δ p σ = Set.ncard {τ : Finset V | UpperAdj Δ p σ τ} := by rfl

/-- The `(h, p)`-upper degree `\deg_U^{(h, p)}(σ)` (`\label{Def: upper adjacency and degree}`
(iv), `main.tex:471`): number of `(q + h)`-simplices that are `p`-upper adjacent to `σ`, where
`q = σ.card - 1`. -/
noncomputable def hpUpperDeg (Δ : AbstractSimplicialComplex V) (h p : ℕ) (σ : Finset V) : ℕ :=
  Set.ncard {τ : Finset V | τ.card = (σ.card - 1 + h) + 1 ∧ UpperAdj Δ p τ σ}

/-- Definitional equation for `hpUpperDeg`. -/
theorem hpUpperDeg_def (Δ : AbstractSimplicialComplex V) (h p : ℕ) (σ : Finset V) :
    hpUpperDeg Δ h p σ =
      Set.ncard {τ : Finset V | τ.card = (σ.card - 1 + h) + 1 ∧ UpperAdj Δ p τ σ} := by rfl

/-- The strict `(h, p)`-upper degree `\deg_U^{(h, p)^*}(σ)`
(`\label{Def: upper adjacency and degree}` (v), `main.tex:474`). -/
noncomputable def strictHpUpperDeg (Δ : AbstractSimplicialComplex V) (h p : ℕ)
    (σ : Finset V) : ℕ :=
  Set.ncard {τ : Finset V | τ.card = (σ.card - 1 + h) + 1 ∧ StrictUpperAdj Δ p τ σ}

/-- Definitional equation for `strictHpUpperDeg`. -/
theorem strictHpUpperDeg_def (Δ : AbstractSimplicialComplex V) (h p : ℕ) (σ : Finset V) :
    strictHpUpperDeg Δ h p σ =
      Set.ncard {τ : Finset V | τ.card = (σ.card - 1 + h) + 1 ∧ StrictUpperAdj Δ p τ σ} := by
  rfl

/-- Maximal simplicial upper degree `\deg_U^*(σ)` (`\label{Def: upper adjacency and degree}` (vi),
`main.tex:476`): `∑ h ∈ Icc 1 (dim Δ - q), deg_U^{(h, q + h)^*}(σ)` where `q = σ.card - 1`. -/
noncomputable def maxUpperDeg (Δ : AbstractSimplicialComplex V) (σ : Finset V) : ℕ :=
  ∑ h ∈ Finset.Icc 1 (simplicialDim Δ - (σ.card - 1)),
    strictHpUpperDeg Δ h (σ.card - 1 + h) σ

/-- Definitional equation for `maxUpperDeg`. -/
theorem maxUpperDeg_def (Δ : AbstractSimplicialComplex V) (σ : Finset V) :
    maxUpperDeg Δ σ =
      ∑ h ∈ Finset.Icc 1 (simplicialDim Δ - (σ.card - 1)),
        strictHpUpperDeg Δ h (σ.card - 1 + h) σ := by rfl

/-- The `p`-upper adjacency simple graph on `V` (`main.tex:797–800`, `903–925`): two distinct
vertices `u, v : V` are adjacent iff they are `p`-upper adjacent in `Δ`. -/
def pUpperAdjGraph (Δ : AbstractSimplicialComplex V) (p : ℕ) : SimpleGraph V where
  Adj u v := UpperAdj Δ p {u} {v}
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩

/-- Adjacency characterization for `pUpperAdjGraph`. -/
@[simp, grind =] theorem pUpperAdjGraph_adj {Δ : AbstractSimplicialComplex V} {p : ℕ} {u v : V} :
    (pUpperAdjGraph Δ p).Adj u v ↔ UpperAdj Δ p {u} {v} := by rfl

/-- For `1 ≤ q ≤ p`, `pUpperAdjGraph Δ p ≤ pUpperAdjGraph Δ q`. -/
theorem pUpperAdjGraph_le_of_le (Δ : AbstractSimplicialComplex V) {q p : ℕ} (hq : 1 ≤ q)
    (hqp : q ≤ p) : pUpperAdjGraph Δ p ≤ pUpperAdjGraph Δ q :=
  fun _ _ h ↦ h.vertex_downward hq hqp

/-- `pUpperAdjGraph Δ 1` equals `Δ.oneSkeleton`. -/
theorem pUpperAdjGraph_one_eq_oneSkeleton (Δ : AbstractSimplicialComplex V) :
    pUpperAdjGraph Δ 1 = Δ.oneSkeleton := by
  classical
  ext u v
  rw [pUpperAdjGraph_adj, AbstractSimplicialComplex.oneSkeleton_adj, upperAdj_iff]
  refine ⟨fun ⟨_, _, hne, τ, hτ, hcard, hu, hv⟩ ↦ ?_, fun ⟨hne, huv⟩ ↦ ?_⟩
  · refine ⟨Finset.singleton_inj.ne.mp hne, ?_⟩
    exact (Δ.isRelLowerSet_faces hτ).2
      (Finset.insert_subset_iff.mpr ⟨Finset.singleton_subset_iff.mp hu, hv⟩)
      (Finset.insert_nonempty u {v})
  · refine ⟨Δ.singleton_mem u, Δ.singleton_mem v, Finset.singleton_inj.ne.mpr hne,
      {u, v}, huv, Finset.card_pair hne, ?_, ?_⟩
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {v})
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))

end UpperAdjacency

section LowerAndSimplicialAdjacency

variable {V : Type*}

/-- Two simplices `σ₁, σ₂ ∈ Δ` are `p`-lower adjacent
(`\label{Def: First part adjacency and degree}` (i), `main.tex:496–500`) if `σ₁ ≠ σ₂` and they
share a `p`-simplex face `τ ∈ Δ`. -/
def LowerAdj (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ₁ σ₂ : Finset V) : Prop :=
  σ₁ ∈ Δ ∧ σ₂ ∈ Δ ∧ σ₁ ≠ σ₂ ∧ ∃ τ ∈ Δ, τ.card = p + 1 ∧ τ ⊆ σ₁ ∧ τ ⊆ σ₂

/-- Definitional characterization of `LowerAdj`. -/
theorem lowerAdj_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ₁ σ₂ : Finset V) :
    LowerAdj Δ p σ₁ σ₂ =
      (σ₁ ∈ Δ ∧ σ₂ ∈ Δ ∧ σ₁ ≠ σ₂ ∧ ∃ τ ∈ Δ, τ.card = p + 1 ∧ τ ⊆ σ₁ ∧ τ ⊆ σ₂) := by rfl

/-- Characterization of `LowerAdj`. -/
@[simp, grind =] theorem lowerAdj_iff {Δ : AbstractSimplicialComplex V} {p : ℕ}
    {σ₁ σ₂ : Finset V} :
    LowerAdj Δ p σ₁ σ₂ ↔
      σ₁ ∈ Δ ∧ σ₂ ∈ Δ ∧ σ₁ ≠ σ₂ ∧ ∃ τ ∈ Δ, τ.card = p + 1 ∧ τ ⊆ σ₁ ∧ τ ⊆ σ₂ := by rfl

/-- `LowerAdj` is symmetric in `σ₁, σ₂`. -/
theorem LowerAdj.symm {Δ : AbstractSimplicialComplex V} {p : ℕ} {σ₁ σ₂ : Finset V}
    (h : LowerAdj Δ p σ₁ σ₂) : LowerAdj Δ p σ₂ σ₁ :=
  ⟨h.2.1, h.1, h.2.2.1.symm, let ⟨τ, hτ, hcard, h1, h2⟩ := h.2.2.2; ⟨τ, hτ, hcard, h2, h1⟩⟩

/-- Two simplices are strictly `p`-lower adjacent (`\label{Def: First part adjacency and degree}`
(ii), `main.tex:501–505`) iff they are `p`-lower adjacent and not `(p + 1)`-lower adjacent. -/
def StrictLowerAdj (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ₁ σ₂ : Finset V) : Prop :=
  LowerAdj Δ p σ₁ σ₂ ∧ ¬ LowerAdj Δ (p + 1) σ₁ σ₂

/-- Definitional characterization of `StrictLowerAdj`. -/
theorem strictLowerAdj_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ₁ σ₂ : Finset V) :
    StrictLowerAdj Δ p σ₁ σ₂ = (LowerAdj Δ p σ₁ σ₂ ∧ ¬ LowerAdj Δ (p + 1) σ₁ σ₂) := by rfl

/-- Characterization of `StrictLowerAdj`. -/
@[simp, grind =] theorem strictLowerAdj_iff {Δ : AbstractSimplicialComplex V} {p : ℕ}
    {σ₁ σ₂ : Finset V} :
    StrictLowerAdj Δ p σ₁ σ₂ ↔ LowerAdj Δ p σ₁ σ₂ ∧ ¬ LowerAdj Δ (p + 1) σ₁ σ₂ := by rfl

/-- The `p`-lower degree `\deg_L^p(σ)` (`\label{Def: First part adjacency and degree}` (iii),
`main.tex:508`). -/
noncomputable def lowerDeg (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ : Finset V) : ℕ :=
  Set.ncard {τ : Finset V | LowerAdj Δ p σ τ}

/-- Definitional equation for `lowerDeg`. -/
theorem lowerDeg_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ : Finset V) :
    lowerDeg Δ p σ = Set.ncard {τ : Finset V | LowerAdj Δ p σ τ} := by rfl

/-- Two simplices `σ₁, σ₂` are `p`-adjacent (`\label{Def: First part adjacency and degree}` (iv),
`main.tex:509–510`) iff they are strictly `p`-lower adjacent and not `p'`-upper adjacent for
`p' = (σ₁.card - 1) + (σ₂.card - 1) - p`. -/
def SimplicialAdj (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ₁ σ₂ : Finset V) : Prop :=
  StrictLowerAdj Δ p σ₁ σ₂ ∧ ¬ UpperAdj Δ ((σ₁.card - 1) + (σ₂.card - 1) - p) σ₁ σ₂

/-- Definitional characterization of `SimplicialAdj`. -/
theorem simplicialAdj_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ₁ σ₂ : Finset V) :
    SimplicialAdj Δ p σ₁ σ₂ =
      (StrictLowerAdj Δ p σ₁ σ₂ ∧ ¬ UpperAdj Δ ((σ₁.card - 1) + (σ₂.card - 1) - p) σ₁ σ₂) := by
  rfl

/-- Characterization of `SimplicialAdj`. -/
@[simp, grind =] theorem simplicialAdj_iff {Δ : AbstractSimplicialComplex V} {p : ℕ}
    {σ₁ σ₂ : Finset V} :
    SimplicialAdj Δ p σ₁ σ₂ ↔
      StrictLowerAdj Δ p σ₁ σ₂ ∧ ¬ UpperAdj Δ ((σ₁.card - 1) + (σ₂.card - 1) - p) σ₁ σ₂ := by
  rfl

/-- The `p`-adjacency degree `\deg_A^p(σ)` (`\label{Def: First part adjacency and degree}` (v),
`main.tex:512`). -/
noncomputable def adjDeg (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ : Finset V) : ℕ :=
  Set.ncard {τ : Finset V | SimplicialAdj Δ p σ τ}

/-- Definitional equation for `adjDeg`. -/
theorem adjDeg_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ : Finset V) :
    adjDeg Δ p σ = Set.ncard {τ : Finset V | SimplicialAdj Δ p σ τ} := by rfl

/-- `σ₁` and `σ₂` are maximal `p`-adjacent (`\label{Def: First part adjacency and degree}` (vi),
`main.tex:513–516`) iff `σ₁` is `p`-adjacent to `σ₂` and `σ₂` is not strictly contained in any
`σ''` that is `p`-adjacent to `σ₁`. -/
def MaxSimplicialAdj (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ₁ σ₂ : Finset V) : Prop :=
  SimplicialAdj Δ p σ₁ σ₂ ∧ ∀ σ'' : Finset V, SimplicialAdj Δ p σ₁ σ'' → ¬ (σ₂ ⊂ σ'')

/-- Definitional characterization of `MaxSimplicialAdj`. -/
theorem maxSimplicialAdj_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ₁ σ₂ : Finset V) :
    MaxSimplicialAdj Δ p σ₁ σ₂ =
      (SimplicialAdj Δ p σ₁ σ₂ ∧ ∀ σ'' : Finset V, SimplicialAdj Δ p σ₁ σ'' → ¬ (σ₂ ⊂ σ'')) := by
  rfl

/-- Characterization of `MaxSimplicialAdj`. -/
@[simp, grind =] theorem maxSimplicialAdj_iff {Δ : AbstractSimplicialComplex V} {p : ℕ}
    {σ₁ σ₂ : Finset V} :
    MaxSimplicialAdj Δ p σ₁ σ₂ ↔
      SimplicialAdj Δ p σ₁ σ₂ ∧ ∀ σ'' : Finset V, SimplicialAdj Δ p σ₁ σ'' → ¬ (σ₂ ⊂ σ'') := by
  rfl

/-- Maximal `p`-adjacency degree `\deg_A^{p^*}(σ)`
(`\label{Def: First part adjacency and degree}` (vii), `main.tex:518`). -/
noncomputable def maxAdjDeg (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ : Finset V) : ℕ :=
  Set.ncard {τ : Finset V | MaxSimplicialAdj Δ p σ τ}

/-- Definitional equation for `maxAdjDeg`. -/
theorem maxAdjDeg_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (σ : Finset V) :
    maxAdjDeg Δ p σ = Set.ncard {τ : Finset V | MaxSimplicialAdj Δ p σ τ} := by rfl

/-- Total maximal adjacency degree `\deg_A^*(σ) = ∑_{p = 0}^{q - 1} \deg_A^{p^*}(σ)`
(`main.tex:522`, where `q = σ.card - 1`). -/
noncomputable def totalMaxAdjDeg (Δ : AbstractSimplicialComplex V) (σ : Finset V) : ℕ :=
  ∑ p ∈ Finset.range (σ.card - 1), maxAdjDeg Δ p σ

/-- Definitional equation for `totalMaxAdjDeg`. -/
theorem totalMaxAdjDeg_def (Δ : AbstractSimplicialComplex V) (σ : Finset V) :
    totalMaxAdjDeg Δ σ = ∑ p ∈ Finset.range (σ.card - 1), maxAdjDeg Δ p σ := by rfl

/-- Maximal simplicial degree `\deg^*(σ) = \deg_A^*(σ) + \deg_U^*(σ)`
(`\label{Def: First part adjacency and degree}` (viii), `main.tex:521`). -/
noncomputable def maxSimplicialDeg (Δ : AbstractSimplicialComplex V) (σ : Finset V) : ℕ :=
  totalMaxAdjDeg Δ σ + maxUpperDeg Δ σ

/-- Definitional equation for `maxSimplicialDeg`. -/
theorem maxSimplicialDeg_def (Δ : AbstractSimplicialComplex V) (σ : Finset V) :
    maxSimplicialDeg Δ σ = totalMaxAdjDeg Δ σ + maxUpperDeg Δ σ := by rfl

end LowerAndSimplicialAdjacency

section ExamplesAndLemmas

variable {V : Type*}

/-- Example (`main.tex:484`): any two distinct nonempty faces of a tetrahedron
(`⊤ : AbstractSimplicialComplex (Fin 4)`) are `3`-upper adjacent. -/
theorem tetrahedron_upperAdj_three {σ₁ σ₂ : Finset (Fin 4)} (h₁ : σ₁.Nonempty)
    (h₂ : σ₂.Nonempty) (hne : σ₁ ≠ σ₂) :
    UpperAdj (⊤ : AbstractSimplicialComplex (Fin 4)) 3 σ₁ σ₂ := by
  refine ⟨h₁, h₂, hne, Finset.univ, Finset.univ_nonempty, by decide, Finset.subset_univ _,
    Finset.subset_univ _⟩

/-- Example (`main.tex:486`): two distinct vertices `{u}, {v}` are `1`-upper adjacent iff `{u, v}`
is an edge of `Δ`, and strictly `1`-upper adjacent iff `{u, v} ∈ Δ` and no triangle contains
both. -/
theorem strictUpperAdj_one_vertex_iff [DecidableEq V] (Δ : AbstractSimplicialComplex V)
    {u v : V} :
    StrictUpperAdj Δ 1 {u} {v} ↔
      u ≠ v ∧ ({u, v} : Finset V) ∈ Δ ∧ ∀ τ ∈ Δ, τ.card = 3 → ¬ (u ∈ τ ∧ v ∈ τ) := by
  rw [strictUpperAdj_iff, upperAdj_iff, upperAdj_iff]
  constructor
  · rintro ⟨⟨_, _, hne, τ, hτ, hcard, hu, hv⟩, hnot⟩
    have huv : u ≠ v := Finset.singleton_inj.ne.mp hne
    have hmem : ({u, v} : Finset V) ∈ Δ := (Δ.isRelLowerSet_faces hτ).2
      (Finset.insert_subset_iff.mpr ⟨Finset.singleton_subset_iff.mp hu, hv⟩)
      (Finset.insert_nonempty u {v})
    refine ⟨huv, hmem, fun η hη hηcard ⟨huη, hvη⟩ ↦ hnot ?_⟩
    exact ⟨Δ.singleton_mem u, Δ.singleton_mem v, hne, η, hη, hηcard,
      Finset.singleton_subset_iff.mpr huη, Finset.singleton_subset_iff.mpr hvη⟩
  · rintro ⟨hne, huv, hnot3⟩
    have hsne : ({u} : Finset V) ≠ {v} := Finset.singleton_inj.ne.mpr hne
    refine ⟨⟨Δ.singleton_mem u, Δ.singleton_mem v, hsne, {u, v}, huv, Finset.card_pair hne,
      ?_, ?_⟩, ?_⟩
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {v})
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    · rintro ⟨_, _, _, η, hη, hηcard, huη, hvη⟩
      exact hnot3 η hη hηcard
        ⟨Finset.singleton_subset_iff.mp huη, Finset.singleton_subset_iff.mp hvη⟩

private lemma subset_singleton_one_of_sub {η τ : Finset (Fin 5)} (h1 : η ⊆ {0, 1, 2})
    (h2 : η ⊆ τ) (hτ : τ ⊆ {1, 3, 4}) : η ⊆ {1} := by
  intro x hx
  have hx1 : x ∈ ({0, 1, 2} : Finset (Fin 5)) := h1 hx
  have hx2 : x ∈ ({1, 3, 4} : Finset (Fin 5)) := hτ (h2 hx)
  fin_cases x <;> simp_all

private lemma exampleComplex_simplicialAdj_set :
    {τ : Finset (Fin 5) | SimplicialAdj exampleComplex 0 {0, 1, 2} τ} =
      ({{1, 3}, {1, 4}, {1, 3, 4}} : Finset (Finset (Fin 5))) := by
  ext τ
  simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, simplicialAdj_iff, strictLowerAdj_iff, lowerAdj_iff, upperAdj_iff,
    mem_exampleComplex_iff]
  constructor
  · rintro ⟨⟨⟨_, ⟨hτne, hsub1 | hsub2⟩, hne, η, -, hηcard, hη1, hη2⟩, hnotl⟩, hnotu⟩
    · exfalso
      have hsub_lt : τ.card < 3 := by
        have hss : τ ⊂ {0, 1, 2} := Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, hne.symm⟩
        exact (Finset.card_lt_card hss).trans_eq (by decide)
      have hcard_pos : 0 < τ.card := hτne.card_pos
      have hc012 : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
      have hsub_eq : τ.card = 1 ∨ τ.card = 2 := by omega
      rcases hsub_eq with h1 | h2
      · refine hnotu ⟨⟨by decide, Or.inl Finset.Subset.rfl⟩, ⟨hτne, Or.inl hsub1⟩, hne,
          {0, 1, 2}, ⟨by decide, Or.inl Finset.Subset.rfl⟩, ?_, Finset.Subset.rfl, hsub1⟩
        rw [hc012, h1]
      · exact hnotl ⟨⟨by decide, Or.inl Finset.Subset.rfl⟩, ⟨hτne, Or.inl hsub1⟩, hne,
          τ, ⟨hτne, Or.inl hsub1⟩, h2, hsub1, Finset.Subset.rfl⟩
    · have h1mem : (1 : Fin 5) ∈ τ := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < η.card)
        have hx1 := subset_singleton_one_of_sub hη1 hη2 hsub2 hx
        rw [Finset.mem_singleton] at hx1
        exact hx1 ▸ hη2 hx
      by_cases h3 : (3 : Fin 5) ∈ τ <;> by_cases h4 : (4 : Fin 5) ∈ τ
      · refine Or.inr (Or.inr (Finset.Subset.antisymm hsub2 fun x hx ↦ ?_))
        fin_cases hx <;> simp_all
      · refine Or.inl (Finset.Subset.antisymm (fun x hx ↦ ?_) ?_)
        · have hx' := hsub2 hx
          fin_cases hx' <;> simp_all
        · intro x hx; fin_cases hx <;> simp_all
      · refine Or.inr (Or.inl (Finset.Subset.antisymm (fun x hx ↦ ?_) ?_))
        · have hx' := hsub2 hx
          fin_cases hx' <;> simp_all
        · intro x hx; fin_cases hx <;> simp_all
      · exfalso
        have hτ1 : τ = {1} := Finset.Subset.antisymm (fun x hx ↦ by
          have hx' := hsub2 hx
          fin_cases hx' <;> simp_all) (Finset.singleton_subset_iff.mpr h1mem)
        subst hτ1
        exact hnotu ⟨⟨by decide, Or.inl Finset.Subset.rfl⟩, ⟨by decide, Or.inr (by decide)⟩,
          by decide, {0, 1, 2}, ⟨by decide, Or.inl Finset.Subset.rfl⟩, by decide,
          Finset.Subset.rfl, by decide⟩
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨⟨⟨by decide, Or.inl Finset.Subset.rfl⟩, ⟨by decide, Or.inr (by decide)⟩, by decide,
        {1}, ⟨by decide, Or.inl (by decide)⟩, by decide, by decide, by decide⟩, ?_⟩, ?_⟩
      · rintro ⟨_, _, _, η, -, hcard, h1, h2⟩
        have hsub : η ⊆ {1} := subset_singleton_one_of_sub h1 h2 (by decide)
        have := (Finset.card_le_card hsub).trans (Finset.card_singleton (1 : Fin 5)).le
        omega
      · rintro ⟨_, _, _, η, ⟨_, hsub | hsub⟩, _, h1, h2⟩
        · have hmem : (3 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)) := hsub (h2 (by decide))
          exact absurd hmem (by decide)
        · have hmem : (0 : Fin 5) ∈ ({1, 3, 4} : Finset (Fin 5)) := hsub (h1 (by decide))
          exact absurd hmem (by decide)
    · refine ⟨⟨⟨⟨by decide, Or.inl Finset.Subset.rfl⟩, ⟨by decide, Or.inr (by decide)⟩, by decide,
        {1}, ⟨by decide, Or.inl (by decide)⟩, by decide, by decide, by decide⟩, ?_⟩, ?_⟩
      · rintro ⟨_, _, _, η, -, hcard, h1, h2⟩
        have hsub : η ⊆ {1} := subset_singleton_one_of_sub h1 h2 (by decide)
        have := (Finset.card_le_card hsub).trans (Finset.card_singleton (1 : Fin 5)).le
        omega
      · rintro ⟨_, _, _, η, ⟨_, hsub | hsub⟩, _, h1, h2⟩
        · have hmem : (4 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)) := hsub (h2 (by decide))
          exact absurd hmem (by decide)
        · have hmem : (0 : Fin 5) ∈ ({1, 3, 4} : Finset (Fin 5)) := hsub (h1 (by decide))
          exact absurd hmem (by decide)
    · refine ⟨⟨⟨⟨by decide, Or.inl Finset.Subset.rfl⟩, ⟨by decide, Or.inr (by decide)⟩, by decide,
        {1}, ⟨by decide, Or.inl (by decide)⟩, by decide, by decide, by decide⟩, ?_⟩, ?_⟩
      · rintro ⟨_, _, _, η, -, hcard, h1, h2⟩
        have hsub : η ⊆ {1} := subset_singleton_one_of_sub h1 h2 (by decide)
        have := (Finset.card_le_card hsub).trans (Finset.card_singleton (1 : Fin 5)).le
        omega
      · rintro ⟨_, _, _, η, ⟨_, hsub | hsub⟩, _, h1, h2⟩
        · have hmem : (3 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)) := hsub (h2 (by decide))
          exact absurd hmem (by decide)
        · have hmem : (0 : Fin 5) ∈ ({1, 3, 4} : Finset (Fin 5)) := hsub (h1 (by decide))
          exact absurd hmem (by decide)

/-- Example (`main.tex:528–534`): in `exampleComplex`, `{0, 1, 2}` and `{1, 3, 4}` are strictly
`0`-lower adjacent, not `p`-upper adjacent for any `p`, `0`-adjacent, and `adjDeg exampleComplex
0 {0, 1, 2} = 3`. -/
theorem exampleComplex_simplicialAdj_witness :
    StrictLowerAdj exampleComplex 0 {0, 1, 2} {1, 3, 4} ∧
      (∀ p : ℕ, ¬ UpperAdj exampleComplex p {0, 1, 2} {1, 3, 4}) ∧
      SimplicialAdj exampleComplex 0 {0, 1, 2} {1, 3, 4} := by
  have hnot_up : ∀ p : ℕ, ¬ UpperAdj exampleComplex p {0, 1, 2} {1, 3, 4} := by
    intro p h
    rw [upperAdj_iff] at h
    rcases h with ⟨_, _, _, η, hη, _, h1, h2⟩
    rw [mem_exampleComplex_iff] at hη
    rcases hη with ⟨_, hsub | hsub⟩
    · have : (3 : Fin 5) ∈ ({0, 1, 2} : Finset (Fin 5)) := hsub (h2 (by decide))
      revert this; decide
    · have : (0 : Fin 5) ∈ ({1, 3, 4} : Finset (Fin 5)) := hsub (h1 (by decide))
      revert this; decide
  have hsim : SimplicialAdj exampleComplex 0 {0, 1, 2} {1, 3, 4} := by
    have hmem : ({1, 3, 4} : Finset (Fin 5)) ∈
        ({{1, 3}, {1, 4}, {1, 3, 4}} : Finset (Finset (Fin 5))) := by decide
    have hcoe : ({1, 3, 4} : Finset (Fin 5)) ∈
        (({{1, 3}, {1, 4}, {1, 3, 4}} : Finset (Finset (Fin 5))) : Set (Finset (Fin 5))) := hmem
    rw [← exampleComplex_simplicialAdj_set] at hcoe
    exact hcoe
  exact ⟨hsim.1, hnot_up, hsim⟩

/-- Example (`main.tex:534`): `\deg_A^0({x₁, x₂, x₃}) = 3` in `exampleComplex`. -/
theorem adjDeg_exampleComplex_zero : adjDeg exampleComplex 0 {0, 1, 2} = 3 := by
  rw [adjDeg_def, exampleComplex_simplicialAdj_set, Set.ncard_coe_finset]
  decide

/-- `\label{Lem: graph adjancency}` (i) (`main.tex:549`): two vertices `v, w` are adjacent in `G`
iff `{v}` and `{w}` are `1`-upper adjacent in `G.cliqueComplex`. -/
theorem graphAdj_iff_upperAdj_one (G : SimpleGraph V) {v w : V} :
    G.Adj v w ↔ UpperAdj G.cliqueComplex 1 {v} {w} := by
  have h1 : G.cliqueComplex.oneSkeleton = G := SimpleGraph.oneSkeleton_cliqueComplex G
  rw [← pUpperAdjGraph_one_eq_oneSkeleton G.cliqueComplex] at h1
  have hadj := congrArg (fun H : SimpleGraph V ↦ H.Adj v w) h1
  simpa [pUpperAdjGraph_adj] using hadj.symm

/-- `\label{Lem: graph adjancency}` (i) on the `1`-skeleton complex `G.cliqueComplex.skeleton 1`
(`main.tex:549`). -/
theorem graphAdj_iff_upperAdj_one_skeleton (G : SimpleGraph V) {v w : V} :
    G.Adj v w ↔ UpperAdj (G.cliqueComplex.skeleton 1) 1 {v} {w} := by
  classical
  rw [graphAdj_iff_upperAdj_one G]
  refine ⟨fun ⟨_, _, hsne, τ, hτ, hcard, hv, hw⟩ ↦ ?_, fun ⟨_, _, hsne, τ, hτ, hcard, hv, hw⟩ ↦ ?_⟩
  · exact ⟨(G.cliqueComplex.skeleton 1).singleton_mem v,
      (G.cliqueComplex.skeleton 1).singleton_mem w, hsne, τ,
      AbstractSimplicialComplex.mem_skeleton.mpr ⟨hτ, by omega⟩, hcard, hv, hw⟩
  · exact ⟨G.cliqueComplex.singleton_mem v, G.cliqueComplex.singleton_mem w, hsne, τ,
      (AbstractSimplicialComplex.mem_skeleton.mp hτ).1, hcard, hv, hw⟩

/-- `\label{Lem: graph adjancency}` (ii), part 1 (`main.tex:550`): distinct vertices `{v}` and
`{w}` are never `p`-lower adjacent for any `p : ℕ`. -/
theorem vertex_not_lowerAdj (Δ : AbstractSimplicialComplex V) {v w : V} (hne : v ≠ w) (p : ℕ) :
    ¬ LowerAdj Δ p {v} {w} := by
  rintro ⟨_, _, _, τ, hτ, -, hv, hw⟩
  obtain ⟨x, hx⟩ := (Δ.isRelLowerSet_faces hτ).1
  have hxv : x = v := Finset.mem_singleton.mp (hv hx)
  have hxw : x = w := Finset.mem_singleton.mp (hw hx)
  exact hne (hxv.symm.trans hxw)

/-- `\label{Lem: graph adjancency}` (ii), part 2 (`main.tex:550`): distinct vertices `{v}` and
`{w}` are never `p`-adjacent for any `p : ℕ`. -/
theorem vertex_not_simplicialAdj (Δ : AbstractSimplicialComplex V) {v w : V} (hne : v ≠ w)
    (p : ℕ) : ¬ SimplicialAdj Δ p {v} {w} :=
  fun h ↦ vertex_not_lowerAdj Δ hne p h.1.1

/-- `\label{Lem: properties vertex}` (i), part 1 (`main.tex:570`): for every vertex `v` and
`p > 0`, `\deg_L^p({v}) = 0`. -/
theorem lowerDeg_vertex_pos (Δ : AbstractSimplicialComplex V) (v : V) {p : ℕ} (hp : 0 < p) :
    lowerDeg Δ p {v} = 0 := by
  have hempty : {σ : Finset V | LowerAdj Δ p {v} σ} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun σ hσ ↦ ?_
    rw [Set.mem_ofPred_eq, lowerAdj_iff] at hσ
    rcases hσ with ⟨_, _, _, τ, -, hcard, hsub, _⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton, hcard] at hle
    omega
  rw [lowerDeg_def, hempty, Set.ncard_empty]

/-- `\label{Lem: properties vertex}` (i), part 2 (`main.tex:570`): for every vertex `v` and
`p > 0`, `\deg_A^p({v}) = 0`. -/
theorem adjDeg_vertex_pos (Δ : AbstractSimplicialComplex V) (v : V) {p : ℕ} (hp : 0 < p) :
    adjDeg Δ p {v} = 0 := by
  have hempty : {σ : Finset V | SimplicialAdj Δ p {v} σ} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun σ hσ ↦ ?_
    rw [Set.mem_ofPred_eq, simplicialAdj_iff, strictLowerAdj_iff, lowerAdj_iff] at hσ
    rcases hσ.1.1 with ⟨_, _, _, τ, -, hcard, hsub, _⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton, hcard] at hle
    omega
  rw [adjDeg_def, hempty, Set.ncard_empty]

/-- `\label{Lem: properties vertex}` (ii), adjacency part (`main.tex:571`): `\deg_A^0({v}) = 0`
for every vertex `v ∈ Δ`. -/
theorem adjDeg_vertex_zero (Δ : AbstractSimplicialComplex V) (v : V) :
    adjDeg Δ 0 {v} = 0 := by
  have hempty : {σ : Finset V | SimplicialAdj Δ 0 {v} σ} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun σ ⟨hstrict, hnotup⟩ ↦ hnotup ?_
    rcases hstrict.1 with ⟨hv, hσ, hne, τ, -, hτcard, hτv, hτσ⟩
    have hneτ : τ.Nonempty := by rw [← Finset.card_pos, hτcard]; exact Nat.one_pos
    have hτeq : τ = {v} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨hneτ, fun x hx ↦ Finset.mem_singleton.mp (hτv hx)⟩
    have hvσ : {v} ⊆ σ := hτeq ▸ hτσ
    refine ⟨hv, hσ, hne, σ, hσ, ?_, hvσ, Finset.Subset.rfl⟩
    have hpos : 0 < σ.card := Finset.card_pos.mpr (Δ.isRelLowerSet_faces hσ).1
    simp only [Finset.card_singleton, tsub_self, zero_add, Nat.sub_zero]
    omega
  rw [adjDeg_def, hempty, Set.ncard_empty]

/-- Sharp repair for `\label{Lem: properties vertex}` (ii) (`main.tex:571`): `\deg_L^0({v})`
counts all higher-dimensional simplices `σ ∈ Δ` (`σ ≠ {v}`) containing `v`, which is `0` iff
`v` is isolated rather than unconditionally `0`. -/
theorem lowerDeg_vertex_zero_eq (Δ : AbstractSimplicialComplex V) (v : V) :
    lowerDeg Δ 0 {v} = Set.ncard {σ : Finset V | σ ∈ Δ ∧ v ∈ σ ∧ σ ≠ {v}} := by
  rw [lowerDeg_def]
  congr 1
  ext σ
  simp only [Set.mem_ofPred_eq, lowerAdj_iff]
  constructor
  · rintro ⟨_, hσ, hne, τ, hτ, hcard, hτv, hτσ⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show τ.card = 1 by omega)
    have hxv : x = v := Finset.mem_singleton.mp (Finset.singleton_subset_iff.mp hτv)
    subst hxv
    exact ⟨hσ, Finset.singleton_subset_iff.mp hτσ, hne.symm⟩
  · rintro ⟨hσ, hvσ, hne⟩
    exact ⟨Δ.singleton_mem v, hσ, hne.symm, {v}, Δ.singleton_mem v, Finset.card_singleton v,
      Finset.Subset.rfl, Finset.singleton_subset_iff.mpr hvσ⟩

/-- `\label{Lem: properties vertex}` (iii) (`main.tex:572`): `\deg^*({v}) = \deg_U^*({v})`
for every vertex `v ∈ Δ`. -/
theorem maxSimplicialDeg_vertex_eq (Δ : AbstractSimplicialComplex V) (v : V) :
    maxSimplicialDeg Δ {v} = maxUpperDeg Δ {v} := by
  rw [maxSimplicialDeg_def, totalMaxAdjDeg_def]
  simp

end ExamplesAndLemmas

end Papers.arxiv_2408_09788
