module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Agarwal, Varun Jindal, "Set
   Convergences via bornology", arXiv:2405.07705, https://arxiv.org/abs/2405.07705. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07705.Defs
public import Papers.arxiv_2405_07705.BasicRelations
public import Papers.arxiv_2405_07705.MissCharacterization
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coincidence of the Upper Distance and Upper Gap Topologies

This module formalizes Section 5 of Yogesh Agarwal and Varun Jindal's *Set Convergences via
bornology* (`arXiv:2405.07705v1`) on canonical `Mathlib` and `PaperLib` hyperspace carriers,
under standard Lean axioms:

- A closure-based sufficient condition for
  $\tau_{\mathcal{S}, d}^+ = \mathsf{G}_{\mathcal{S}, d}^+$ on `NonemptyCloseds X`, together
  with the `ℝ` finite-bornology counterexample showing that the converse fails.
- The strict $\mathcal{S}$-inclusion criterion `strictlyIncluded_compl_of_pos_gapDist` for
  disjoint positive-gap subsets and the directed poset structures `BornFiniteThickening` and
  `BornStrictSubcover`.
- The full equivalence characterizing $\tau_{\mathcal{S}, d}^+ = \mathsf{G}_{\mathcal{S}, d}^+$
  on `NonemptyCloseds X` in terms of `Metric.IsStrictlyIncluded` for variable-radius enlargements,
  alongside net-convergence equivalence.
- Classical specializations to the upper Attouch–Wets, upper Hausdorff, and upper Wijsman
  topologies (together with their lower-semicontinuity universal properties) and the separating
  horizontal-ray bornology example in Euclidean `ℝ²`.

## Main declarations

- `Papers.«arxiv-2405.07705».tendsto_upperDistTopology_of_upperGapTopology_of_closure`,
  `Papers.«arxiv-2405.07705».tendsto_upperDistTopology_iff_upperGapTopology_of_closure`,
  `Papers.«arxiv-2405.07705».upperDistTopology_eq_upperGapTopology_of_closure`,
  `Papers.«arxiv-2405.07705».upperDistTopology_finiteNonemptySets_eq_upperGapTopology`,
  `Papers.«arxiv-2405.07705».not_closure_condition_bot_real`,
  `Papers.«arxiv-2405.07705».converse_suffcondition_counterexample_real`.
- `Papers.«arxiv-2405.07705».strictlyIncluded_compl_of_pos_gapDist`,
  `Papers.«arxiv-2405.07705».BornFiniteThickening`,
  `Papers.«arxiv-2405.07705».BornStrictSubcover`.
- `Papers.«arxiv-2405.07705».tendsto_upperDistTopology_of_upperGapTopology_of_strictlyIncluded`,
  `Papers.«arxiv-2405.07705».tendsto_upperDistTopology_iff_upperGapTopology_of_strictlyIncluded`,
  `Papers.«arxiv-2405.07705».tfae_upperDistTopology_eq_upperGapTopology`,
  `Papers.«arxiv-2405.07705».upperDistTopology_eq_upperGapTopology_iff_tendsto_net`,
  `Papers.«arxiv-2405.07705».upperDistTopology_eq_upperGapTopology_iff`.
- `Papers.«arxiv-2405.07705».upperGapTopology_le_iff_lowerSemicontinuous_closeds`,
  `Papers.«arxiv-2405.07705».upperAttouchWets_eq_upperGapTopology_bounded`,
  `Papers.«arxiv-2405.07705».upperAttouchWets_le_iff_lowerSemicontinuous`,
  `Papers.«arxiv-2405.07705».upperHausdorff_eq_upperGapTopology_univ`,
  `Papers.«arxiv-2405.07705».upperHausdorff_le_iff_lowerSemicontinuous`.
- `Papers.«arxiv-2405.07705».horizRayBase`, `Papers.«arxiv-2405.07705».horizRayBornology`,
  `Papers.«arxiv-2405.07705».horizRaySeq`, `Papers.«arxiv-2405.07705».vertRayLim`,
  `Papers.«arxiv-2405.07705».tendsto_horizRaySeq_upperGapTopology`,
  `Papers.«arxiv-2405.07705».not_tendsto_horizRaySeq_upperDistTopology`,
  `Papers.«arxiv-2405.07705».horizRaySeq_separates_upperGap_upperDist`.

## Source correspondence

- `Set_Convergences_via_bornology_YV.tex` (`arXiv:2405.07705v1`), Section 5 (`L332–497`):
  - Theorem (`\label{suffconditiondistnceandgap}`, `L338–343`) and converse remark (`L345`):
    `upperDistTopology_eq_upperGapTopology_of_closure`, `not_closure_condition_bot_real`,
    `converse_suffcondition_counterexample_real`.
  - Proposition (`\label{Strictly included sets}`, `L360–376`):
    `strictlyIncluded_compl_of_pos_gapDist`.
  - Directed set `𝒩` (`L381–389`) and Lemma (`\label{Directed set}`, `L392–402`):
    `BornFiniteThickening`, `BornStrictSubcover`.
  - Theorem (`\label{gap and Stopology equivaalence}`, `L415–437`):
    `tfae_upperDistTopology_eq_upperGapTopology`, `upperDistTopology_eq_upperGapTopology_iff`,
    `upperDistTopology_eq_upperGapTopology_iff_tendsto_net`.
  - Corollaries (`L444–456`) and partial Remark (`L478–486`):
    `upperAttouchWets_eq_upperGapTopology_bounded`, `upperHausdorff_eq_upperGapTopology_univ`,
    `upperDistTopology_finiteNonemptySets_eq_upperGapTopology`.
  - Example (`L490–496`): `horizRayBase`, `horizRayBornology`, `horizRaySeq`, `vertRayLim`,
    `horizRaySeq_separates_upperGap_upperDist`.
-/

public section

universe u

namespace Papers.arxiv_2405_07705

open Filter Set TopologicalSpace
open scoped Topology

/-! ### Part 1: Sufficient Closure Condition and Converse Counterexample -/

section SufficientCondition

/-- Under the variable-radius closure-or-univ condition on `nonemptySets b`, convergence in
`NonemptyCloseds.upperGapTopology (nonemptySets b)` implies convergence in
`NonemptyCloseds.upperDistTopology (nonemptySets b)`. -/
theorem tendsto_upperDistTopology_of_upperGapTopology_of_closure
    {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    (hb : ∀ S ∈ nonemptySets b, ∀ f : X → ℝ, (∀ x, 0 < f x) →
      funEnlargement S f ∈ nonemptySets b ∨ closure (funEnlargement S f) = Set.univ)
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X}
    (h : Tendsto A_ L (@nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets b)) A)) :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A) := by
  rw [tendsto_upperDistTopology_iff_isUpperFunEnlargementMiss, isUpperFunEnlargementMiss_iff]
  intro S hS f g hf _ hinf hdisj
  have hSne : S.Nonempty := nonempty_of_mem_nonemptySets hS
  obtain ⟨r, hr0, hrgf⟩ := (pos_sInf_sub_iff hSne).mp hinf
  have hcl_sub : closure (funEnlargement S f) ⊆ funEnlargement S g :=
    closure_funEnlargement_subset hr0 hrgf
  have hcl_ne : closure (funEnlargement S f) ≠ Set.univ := by
    intro huniv
    obtain ⟨a, haA⟩ := A.nonempty
    exact Set.disjoint_left.mp hdisj haA (hcl_sub (huniv ▸ Set.mem_univ a))
  have hS'_mem : funEnlargement S f ∈ nonemptySets b := (hb S hS f hf).resolve_right hcl_ne
  have hthick_sub : Metric.thickening (r / 2) (funEnlargement S f) ⊆ funEnlargement S g :=
    thickening_funEnlargement_subset fun x hx ↦ by linarith [hrgf x hx]
  have hgap := (tendsto_upperGapTopology_iff_disjoint_thickening_closeds
    (fun _ hT ↦ nonempty_of_mem_nonemptySets hT)).mp h (funEnlargement S f) hS'_mem
    (r / 4) (r / 2) (by positivity) (by linarith) (hdisj.mono_right hthick_sub)
  exact hgap.mono fun _ hi ↦
    hi.mono_right (Metric.self_subset_thickening (by positivity) (funEnlargement S f))

/-- Under the variable-radius closure-or-univ condition on `nonemptySets b`, filter convergence
in `NonemptyCloseds.upperDistTopology (nonemptySets b)` and in
`NonemptyCloseds.upperGapTopology (nonemptySets b)` are equivalent. -/
theorem tendsto_upperDistTopology_iff_upperGapTopology_of_closure
    {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    (hb : ∀ S ∈ nonemptySets b, ∀ f : X → ℝ, (∀ x, 0 < f x) →
      funEnlargement S f ∈ nonemptySets b ∨ closure (funEnlargement S f) = Set.univ)
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A) ↔
      Tendsto A_ L (@nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets b)) A) :=
  ⟨tendsto_upperGapTopology_of_tendsto_upperDistTopology_closeds,
    tendsto_upperDistTopology_of_upperGapTopology_of_closure hb⟩

/-- Sufficient condition for the coincidence
`NonemptyCloseds.upperDistTopology (nonemptySets b) =`
`NonemptyCloseds.upperGapTopology (nonemptySets b)`:
for every `S ∈ nonemptySets b` and every positive function `f : X → ℝ`, either
`funEnlargement S f ∈ nonemptySets b` or `closure (funEnlargement S f) = Set.univ`. -/
theorem upperDistTopology_eq_upperGapTopology_of_closure
    {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    (hb : ∀ S ∈ nonemptySets b, ∀ f : X → ℝ, (∀ x, 0 < f x) →
      funEnlargement S f ∈ nonemptySets b ∨ closure (funEnlargement S f) = Set.univ) :
    NonemptyCloseds.upperDistTopology (nonemptySets b) =
      NonemptyCloseds.upperGapTopology (nonemptySets b) := by
  refine le_antisymm (upperDistTopology_le_upperGapTopology_closeds b) ?_
  rw [TopologicalSpace.le_def]
  intro U hU
  rw [@isOpen_iff_mem_nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets b))]
  intro A hAU
  exact (tendsto_upperDistTopology_of_upperGapTopology_of_closure hb tendsto_id)
    (@IsOpen.mem_nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) _ _ hU hAU)

/-- For `finiteNonemptySets X`, the upper distance topology coincides with the upper gap topology
(and both coincide with `NonemptyCloseds.upperWijsman X`). -/
theorem upperDistTopology_finiteNonemptySets_eq_upperGapTopology
    (X : Type*) [PseudoMetricSpace X] :
    NonemptyCloseds.upperDistTopology (finiteNonemptySets X) =
      NonemptyCloseds.upperGapTopology (finiteNonemptySets X) := by
  rw [upperGapTopology_finiteNonemptySets_eq_upperWijsman, finiteNonemptySets_eq,
    NonemptyCloseds.upperWijsman_def]

/-- On `(ℝ, dist)` with the finite-set bornology `⊥`, the closure-or-univ condition fails for
`S = {0}` and `f _ = 1`. -/
theorem not_closure_condition_bot_real :
    ¬ (∀ S ∈ nonemptySets (⊥ : Bornology ℝ), ∀ f : ℝ → ℝ, (∀ x, 0 < f x) →
      funEnlargement S f ∈ nonemptySets (⊥ : Bornology ℝ) ∨
        closure (funEnlargement S f) = Set.univ) := by
  intro h
  have hS : ({0} : Set ℝ) ∈ nonemptySets (⊥ : Bornology ℝ) :=
    singleton_mem_nonemptySets (⊥ : Bornology ℝ) 0
  have heq : funEnlargement ({0} : Set ℝ) (fun _ ↦ (1 : ℝ)) = Set.Ioo (-1 : ℝ) 1 := by
    rw [funEnlargement_const, Metric.thickening_singleton, Real.ball_eq_Ioo]
    norm_num
  rcases h ({0} : Set ℝ) hS (fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos) with hmem | huniv
  · rw [heq, mem_nonemptySets, Bornology.isBounded_bot_iff] at hmem
    exact Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1) hmem.2
  · rw [heq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at huniv
    have h2 : (2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := huniv ▸ Set.mem_univ (2 : ℝ)
    norm_num at h2

/-- Counterexample showing the converse of the closure-or-univ sufficiency fails: on `(ℝ, dist)`
with `finiteNonemptySets ℝ`, the upper distance and upper gap topologies both equal
`NonemptyCloseds.upperWijsman ℝ`, while the closure-or-univ condition fails. -/
theorem converse_suffcondition_counterexample_real :
    NonemptyCloseds.upperDistTopology (finiteNonemptySets ℝ) =
        NonemptyCloseds.upperGapTopology (finiteNonemptySets ℝ) ∧
      NonemptyCloseds.upperGapTopology (finiteNonemptySets ℝ) =
        NonemptyCloseds.upperWijsman ℝ ∧
      ¬ (∀ S ∈ nonemptySets (⊥ : Bornology ℝ), ∀ f : ℝ → ℝ, (∀ x, 0 < f x) →
        funEnlargement S f ∈ nonemptySets (⊥ : Bornology ℝ) ∨
          closure (funEnlargement S f) = Set.univ) :=
  ⟨upperDistTopology_finiteNonemptySets_eq_upperGapTopology ℝ,
    upperGapTopology_finiteNonemptySets_eq_upperWijsman ℝ,
    not_closure_condition_bot_real⟩

end SufficientCondition

/-! ### Part 2: Strict Inclusion Criterion and Directed Subcover Posets -/

section StrictInclusionAndDirectedPosets

/-- Any `A ∈ nonemptySets b` having positive gap distance from a nonempty set `B` is strictly
`nonemptySets b`-included in `Bᶜ`. -/
theorem strictlyIncluded_compl_of_pos_gapDist {X : Type*} [PseudoMetricSpace X]
    {b : Bornology X} {A B : Set X} (hB : B.Nonempty) (hA : A ∈ nonemptySets b)
    (hpos : 0 < Metric.gapDist A B) :
    Metric.IsStrictlyIncluded (nonemptySets b) A Bᶜ := by
  let ε : ℝ := Metric.gapDist A B
  rw [Metric.isStrictlyIncluded_iff]
  refine ⟨0, fun _ ↦ A, fun _ ↦ ε / 3, fun _ ↦ ε / 2, fun _ ↦ hA,
    fun _ ↦ ⟨by dsimp [ε]; positivity, by dsimp [ε]; linarith⟩, ?_, ?_⟩
  · exact (Metric.self_subset_thickening (by dsimp [ε]; positivity) A).trans
      (Set.subset_iUnion (fun _ : Fin 1 ↦ Metric.thickening (ε / 3) A) 0)
  · refine Set.iUnion_subset fun _ ↦ ?_
    exact ((Metric.le_gapDist_iff_disjoint_thickening (nonempty_of_mem_nonemptySets hA) hB).mp
      (by dsimp [ε]; linarith)).subset_compl_left

/-- A nonempty finite indexed family of pairs `(S_i, α_i)` with `S_i ∈ nonemptySets b` and
`0 < α_i`, representing an element of the directed family $\mathcal{N}$. -/
structure BornFiniteThickening (X : Type u) [PseudoMetricSpace X] (b : Bornology X) : Type u where
  /-- One less than the cardinality of the nonempty finite family. -/
  n : ℕ
  /-- Family of `b`-bounded nonempty subsets. -/
  sets : Fin (n + 1) → Set X
  /-- Family of positive thickening radii. -/
  radii : Fin (n + 1) → ℝ
  /-- Membership of every indexed set in `nonemptySets b`. -/
  mem_sets : ∀ i, sets i ∈ nonemptySets b
  /-- Strict positivity of every indexed radius. -/
  pos_radii : ∀ i, 0 < radii i

namespace BornFiniteThickening

section Api

variable {X : Type u} [PseudoMetricSpace X] {b : Bornology X}

/-- Union of the open thickenings indexed by a `BornFiniteThickening`. -/
def unionThickening (p : BornFiniteThickening X b) : Set X :=
  ⋃ i, Metric.thickening (p.radii i) (p.sets i)

/-- Definitional unfolding of `BornFiniteThickening.unionThickening`. -/
theorem unionThickening_def (p : BornFiniteThickening X b) :
    p.unionThickening = ⋃ i, Metric.thickening (p.radii i) (p.sets i) := by rfl

@[simp, grind =]
theorem mem_unionThickening_iff {p : BornFiniteThickening X b} {x : X} :
    x ∈ p.unionThickening ↔ ∃ i, x ∈ Metric.thickening (p.radii i) (p.sets i) := by
  simp [unionThickening_def]

/-- `p.unionThickening` is open in `X`. -/
theorem isOpen_unionThickening (p : BornFiniteThickening X b) : IsOpen p.unionThickening := by
  rw [unionThickening_def]
  exact isOpen_iUnion fun _ ↦ Metric.isOpen_thickening

/-- Preorder on `BornFiniteThickening X b` by inclusion of `unionThickening`. -/
instance instPreorder : Preorder (BornFiniteThickening X b) where
  le p q := p.unionThickening ⊆ q.unionThickening
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans

/-- Characterization of the preorder `≤` on `BornFiniteThickening X b`. -/
theorem le_iff {p q : BornFiniteThickening X b} :
    p ≤ q ↔ p.unionThickening ⊆ q.unionThickening := by rfl

/-- Singleton-indexed `BornFiniteThickening` centered at `{x}` with radius `r > 0`. -/
def singleton (b : Bornology X) (x : X) (r : ℝ) (hr : 0 < r) : BornFiniteThickening X b where
  n := 0
  sets := fun _ ↦ {x}
  radii := fun _ ↦ r
  mem_sets := fun _ ↦ singleton_mem_nonemptySets b x
  pos_radii := fun _ ↦ hr

/-- Concatenation of two `BornFiniteThickening` families via `Fin.append`. -/
def append (p q : BornFiniteThickening X b) : BornFiniteThickening X b where
  n := p.n + 1 + q.n
  sets := Fin.append (m := p.n + 1) (n := q.n + 1) p.sets q.sets
  radii := Fin.append (m := p.n + 1) (n := q.n + 1) p.radii q.radii
  mem_sets := (Fin.forall_fin_add (m := p.n + 1) (n := q.n + 1) _).mpr
    ⟨fun i ↦ by simpa [Fin.append_left] using p.mem_sets i,
     fun j ↦ by simpa [Fin.append_right] using q.mem_sets j⟩
  pos_radii := (Fin.forall_fin_add (m := p.n + 1) (n := q.n + 1) _).mpr
    ⟨fun i ↦ by simpa [Fin.append_left] using p.pos_radii i,
     fun j ↦ by simpa [Fin.append_right] using q.pos_radii j⟩

/-- `unionThickening` of `p.append q` is the union of the two `unionThickening`s. -/
theorem unionThickening_append (p q : BornFiniteThickening X b) :
    (p.append q).unionThickening = p.unionThickening ∪ q.unionThickening := by
  ext x
  simp only [mem_unionThickening_iff, Set.mem_union]
  constructor
  · rintro ⟨k, hk⟩
    revert k hk
    refine Fin.addCases (m := p.n + 1) (n := q.n + 1) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
    · exact Or.inl ⟨i, by simpa [append, Fin.append_left] using hi⟩
    · exact Or.inr ⟨j, by simpa [append, Fin.append_right] using hj⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd (q.n + 1) i, by simpa [append, Fin.append_left] using hi⟩
    · exact ⟨Fin.natAdd (p.n + 1) j, by simpa [append, Fin.append_right] using hj⟩

/-- Left family lies below `p.append q`. -/
theorem le_append_left (p q : BornFiniteThickening X b) : p ≤ p.append q := by
  rw [le_iff, unionThickening_append]
  exact Set.subset_union_left

/-- Right family lies below `p.append q`. -/
theorem le_append_right (p q : BornFiniteThickening X b) : q ≤ p.append q := by
  rw [le_iff, unionThickening_append]
  exact Set.subset_union_right

/-- `BornFiniteThickening X b` is a directed poset under `unionThickening` inclusion. -/
instance instIsDirectedOrder : IsDirectedOrder (BornFiniteThickening X b) where
  directed p q := ⟨p.append q, le_append_left p q, le_append_right p q⟩

/-- When `X` is nonempty, `BornFiniteThickening X b` is nonempty. -/
instance instNonempty [Nonempty X] : Nonempty (BornFiniteThickening X b) :=
  let ⟨x⟩ := ‹Nonempty X›
  ⟨singleton b x 1 zero_lt_one⟩

end Api

end BornFiniteThickening

/-- The subcollection $\Omega \subseteq \mathcal{N}$ of finite `b`-bounded families `(S_i, α_i)`
that strictly fit inside a subset `C : Set X` via enlarged radii `ε_i > α_i`. -/
structure BornStrictSubcover (X : Type u) [PseudoMetricSpace X] (b : Bornology X)
    (C : Set X) : Type u where
  /-- Underlying finite family of `b`-bounded sets and positive radii. -/
  toThickening : BornFiniteThickening X b
  /-- Witness radii strictly larger than `toThickening.radii` whose thickenings lie inside `C`. -/
  strict_spec : ∃ ε : Fin (toThickening.n + 1) → ℝ,
    (∀ i, toThickening.radii i < ε i) ∧
      (⋃ i, Metric.thickening (ε i) (toThickening.sets i)) ⊆ C

namespace BornStrictSubcover

section Api

variable {X : Type u} [PseudoMetricSpace X] {b : Bornology X} {C : Set X}

/-- Preorder on `BornStrictSubcover X b C` induced from `BornFiniteThickening X b`. -/
instance instPreorder : Preorder (BornStrictSubcover X b C) where
  le p q := p.toThickening ≤ q.toThickening
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans

/-- Characterization of the preorder `≤` on `BornStrictSubcover X b C`. -/
theorem le_iff {p q : BornStrictSubcover X b C} :
    p ≤ q ↔ p.toThickening ≤ q.toThickening := by rfl

/-- `BornStrictSubcover X b C` is a directed poset under `unionThickening` inclusion. -/
instance instIsDirectedOrder : IsDirectedOrder (BornStrictSubcover X b C) where
  directed p q := by
    obtain ⟨ε₁, hε₁, hC₁⟩ := p.strict_spec
    obtain ⟨ε₂, hε₂, hC₂⟩ := q.strict_spec
    let r : BornFiniteThickening X b := p.toThickening.append q.toThickening
    let ε : Fin ((p.toThickening.n + 1) + (q.toThickening.n + 1)) → ℝ :=
      Fin.append (m := p.toThickening.n + 1) (n := q.toThickening.n + 1) ε₁ ε₂
    have hε : ∀ k : Fin ((p.toThickening.n + 1) + (q.toThickening.n + 1)),
        r.radii k < ε k :=
      (Fin.forall_fin_add (m := p.toThickening.n + 1) (n := q.toThickening.n + 1) _).mpr
        ⟨fun i ↦ by simpa [r, ε, BornFiniteThickening.append, Fin.append_left] using hε₁ i,
         fun j ↦ by simpa [r, ε, BornFiniteThickening.append, Fin.append_right] using hε₂ j⟩
    have hC : (⋃ k : Fin ((p.toThickening.n + 1) + (q.toThickening.n + 1)),
        Metric.thickening (ε k) (r.sets k)) ⊆ C := by
      refine Set.iUnion_subset ?_
      refine Fin.addCases (m := p.toThickening.n + 1) (n := q.toThickening.n + 1)
        (fun i ↦ ?_) (fun j ↦ ?_)
      · refine le_trans ?_ ((Set.subset_iUnion _ i).trans hC₁)
        simp [r, ε, BornFiniteThickening.append, Fin.append_left]
      · refine le_trans ?_ ((Set.subset_iUnion _ j).trans hC₂)
        simp [r, ε, BornFiniteThickening.append, Fin.append_right]
    exact ⟨⟨r, ⟨ε, hε, hC⟩⟩, BornFiniteThickening.le_append_left _ _,
      BornFiniteThickening.le_append_right _ _⟩

/-- Whenever `C : Set X` is nonempty and open, `BornStrictSubcover X b C` is nonempty. -/
theorem nonempty_of_isOpen (b : Bornology X) (hC_open : IsOpen C) (hC_ne : C.Nonempty) :
    Nonempty (BornStrictSubcover X b C) := by
  obtain ⟨x, hxC⟩ := hC_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hC_open x hxC
  refine ⟨⟨BornFiniteThickening.singleton b x (δ / 2) (half_pos hδ),
    ⟨fun _ ↦ δ, fun _ ↦ half_lt_self hδ, Set.iUnion_subset fun _ ↦ ?_⟩⟩⟩
  simpa [BornFiniteThickening.singleton, Metric.thickening_singleton] using hball

end Api

end BornStrictSubcover

end StrictInclusionAndDirectedPosets

/-! ### Part 3: Coincidence Criterion for Upper Distance and Upper Gap Topologies -/

section GapCoincidenceTheorem

/-- If every variable-radius gap pair `funEnlargement S f` / `funEnlargement S g` satisfies either
`Metric.IsStrictlyIncluded (nonemptySets b) (funEnlargement S f) (funEnlargement S g)` or
`funEnlargement S g = Set.univ`, then convergence in
`NonemptyCloseds.upperGapTopology (nonemptySets b)` implies convergence in
`NonemptyCloseds.upperDistTopology (nonemptySets b)`. -/
theorem tendsto_upperDistTopology_of_upperGapTopology_of_strictlyIncluded
    {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    (hb : ∀ S ∈ nonemptySets b, ∀ f g : X → ℝ, (∀ x, 0 < f x) → (∀ x, 0 < g x) →
      0 < sInf ((fun x ↦ g x - f x) '' S) →
      Metric.IsStrictlyIncluded (nonemptySets b) (funEnlargement S f) (funEnlargement S g) ∨
        funEnlargement S g = Set.univ)
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X}
    (h : Tendsto A_ L (@nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets b)) A)) :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A) := by
  rw [tendsto_upperDistTopology_iff_isUpperFunEnlargementMiss, isUpperFunEnlargementMiss_iff]
  intro S hS f g hf hg hinf hdisj
  rcases hb S hS f g hf hg hinf with hinc | huniv
  · obtain ⟨n, S', α, ε, hS', hαε, hsub_f, hsub_g⟩ := Metric.isStrictlyIncluded_iff.mp hinc
    have hgap_all : ∀ i : Fin (n + 1),
        ∀ᶠ j in L, Disjoint (A_ j : Set X) (Metric.thickening (α i) (S' i)) := fun i ↦
      (tendsto_upperGapTopology_iff_disjoint_thickening_closeds
        (fun _ hT ↦ nonempty_of_mem_nonemptySets hT)).mp h (S' i) (hS' i) (α i) (ε i)
        (hαε i).1 (hαε i).2 (hdisj.mono_right ((Set.subset_iUnion _ i).trans hsub_g))
    exact (Filter.eventually_all.mpr hgap_all).mono fun _ hj ↦
      (Set.disjoint_iUnion_right.mpr hj).mono_right hsub_f
  · obtain ⟨a, haA⟩ := A.nonempty
    exact absurd (huniv ▸ Set.mem_univ a) (Set.disjoint_left.mp hdisj haA)

/-- Under the strict-inclusion dichotomy for `funEnlargement`, filter convergence in
`NonemptyCloseds.upperDistTopology (nonemptySets b)` and in
`NonemptyCloseds.upperGapTopology (nonemptySets b)` are equivalent. -/
theorem tendsto_upperDistTopology_iff_upperGapTopology_of_strictlyIncluded
    {X : Type*} [PseudoMetricSpace X] {b : Bornology X}
    (hb : ∀ S ∈ nonemptySets b, ∀ f g : X → ℝ, (∀ x, 0 < f x) → (∀ x, 0 < g x) →
      0 < sInf ((fun x ↦ g x - f x) '' S) →
      Metric.IsStrictlyIncluded (nonemptySets b) (funEnlargement S f) (funEnlargement S g) ∨
        funEnlargement S g = Set.univ)
    {ι : Type*} {L : Filter ι} {A_ : ι → NonemptyCloseds X} {A : NonemptyCloseds X} :
    Tendsto A_ L (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A) ↔
      Tendsto A_ L (@nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets b)) A) :=
  ⟨tendsto_upperGapTopology_of_tendsto_upperDistTopology_closeds,
    tendsto_upperDistTopology_of_upperGapTopology_of_strictlyIncluded hb⟩

/-- Three-way equivalence (`List.TFAE`) characterizing when
`NonemptyCloseds.upperDistTopology (nonemptySets b)` equals
`NonemptyCloseds.upperGapTopology (nonemptySets b)`: equality of the topologies, coincidence of
net convergence across directed `Type u` index sets, and the `Metric.IsStrictlyIncluded`
dichotomy for variable-radius enlargements. -/
theorem tfae_upperDistTopology_eq_upperGapTopology {X : Type u} [PseudoMetricSpace X]
    (b : Bornology X) :
    List.TFAE
      [ NonemptyCloseds.upperDistTopology (nonemptySets b) =
          NonemptyCloseds.upperGapTopology (nonemptySets b),
        ∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
          (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
          Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A) ↔
            Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets b)) A),
        ∀ S ∈ nonemptySets b, ∀ f g : X → ℝ, (∀ x, 0 < f x) → (∀ x, 0 < g x) →
          0 < sInf ((fun x ↦ g x - f x) '' S) →
          Metric.IsStrictlyIncluded (nonemptySets b) (funEnlargement S f) (funEnlargement S g) ∨
            funEnlargement S g = Set.univ ] := by
  classical
  tfae_have 1 → 2 := fun h _ _ _ _ _ _ ↦ by rw [h]
  tfae_have 2 → 3 := by
    intro hnet
    by_contra hnot
    push Not at hnot
    obtain ⟨S₀, hS₀, f, g, hf, hg, hinf, hnot_inc, hne_univ⟩ := hnot
    let C : Set X := funEnlargement S₀ g
    have hC_open : IsOpen C := isOpen_funEnlargement S₀ g
    have hC_ne : C.Nonempty := nonempty_funEnlargement (nonempty_of_mem_nonemptySets hS₀)
      fun x _ ↦ hg x
    let Ω := BornStrictSubcover X b C
    let _ : Nonempty Ω := BornStrictSubcover.nonempty_of_isOpen b hC_open hC_ne
    have h_not_sub : ∀ p : Ω, ¬ (funEnlargement S₀ f ⊆ p.toThickening.unionThickening) := by
      intro p hsub
      obtain ⟨ε, hε, hε_sub⟩ := p.strict_spec
      exact hnot_inc (Metric.isStrictlyIncluded_iff.mpr
        ⟨p.toThickening.n, p.toThickening.sets, p.toThickening.radii, ε,
          p.toThickening.mem_sets, fun i ↦ ⟨p.toThickening.pos_radii i, hε i⟩, hsub, hε_sub⟩)
    choose x hx_f hx_not using fun p : Ω ↦ Set.not_subset.mp (h_not_sub p)
    let A : NonemptyCloseds X :=
      ⟨⟨Cᶜ, hC_open.isClosed_compl⟩, Set.nonempty_compl.mpr hne_univ⟩
    let A_ : Ω → NonemptyCloseds X := fun p ↦
      ⟨⟨(A : Set X) ∪ closure {x p}, A.isClosed.union isClosed_closure⟩,
        A.nonempty.mono Set.subset_union_left⟩
    have h_gap :
        Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets b)) A) := by
      rw [tendsto_def]
      intro N hN
      obtain ⟨m, S', α', hS', hα', hA_basic, hbasic_sub⟩ :=
        NonemptyCloseds.mem_nhds_upperGapTopology_iff.mp hN
      rcases m with _ | k
      · obtain ⟨p₀⟩ := ‹Nonempty Ω›
        exact mem_atTop_sets.mpr ⟨p₀, fun p _ ↦
          hbasic_sub (NonemptyCloseds.mem_gapBasicOpen_iff.mpr fun i ↦ i.elim0)⟩
      · rw [NonemptyCloseds.mem_gapBasicOpen_iff] at hA_basic
        let gap : Fin (k + 1) → ℝ := fun i ↦ Metric.gapDist (S' i) (A : Set X)
        let ε' : Fin (k + 1) → ℝ := fun i ↦ (2 * α' i + gap i) / 3
        let r' : Fin (k + 1) → ℝ := fun i ↦ (α' i + 2 * gap i) / 3
        have h_lt₁ : ∀ i, α' i < ε' i := fun i ↦ by dsimp [ε', gap]; linarith [hA_basic i]
        have h_lt₂ : ∀ i, ε' i < r' i := fun i ↦ by dsimp [ε', r', gap]; linarith [hA_basic i]
        have h_lt₃ : ∀ i, r' i < gap i := fun i ↦ by dsimp [r', gap]; linarith [hA_basic i]
        let p_base : BornFiniteThickening X b :=
          ⟨k, S', ε', hS', fun i ↦ (hα' i).trans (h_lt₁ i)⟩
        have hr'_sub : (⋃ i, Metric.thickening (r' i) (p_base.sets i)) ⊆ C := by
          refine Set.iUnion_subset fun i ↦ ?_
          have hdisj_i : Disjoint (A : Set X) (Metric.thickening (r' i) (S' i)) :=
            (Metric.le_gapDist_iff_disjoint_thickening (nonempty_of_mem_nonemptySets (hS' i))
              A.nonempty).mp (h_lt₃ i).le
          exact hdisj_i.subset_compl_left.trans (by simp [A, C])
        let p' : Ω := BornStrictSubcover.mk p_base ⟨r', h_lt₂, hr'_sub⟩
        refine mem_atTop_sets.mpr ⟨p', fun p hp ↦ hbasic_sub ?_⟩
        rw [NonemptyCloseds.mem_gapBasicOpen_iff]
        intro i
        have hxp_not_i : x p ∉ Metric.thickening (ε' i) (S' i) := fun hmem ↦
          hx_not p ((BornStrictSubcover.le_iff.mp hp)
            (BornFiniteThickening.mem_unionThickening_iff.mpr ⟨i, hmem⟩))
        have hcl_compl : closure {x p} ⊆ (Metric.thickening (ε' i) (S' i))ᶜ :=
          closure_minimal (Set.singleton_subset_iff.mpr hxp_not_i)
            Metric.isOpen_thickening.isClosed_compl
        have hgap_ge : ε' i ≤ Metric.gapDist (S' i) (A_ p : Set X) := by
          refine (Metric.le_gapDist_iff (nonempty_of_mem_nonemptySets (hS' i))
            (A_ p).nonempty).mpr fun s hs z hz ↦ ?_
          rcases hz with hzA | hzcl
          · exact (h_lt₂ i).le.trans ((h_lt₃ i).le.trans (Metric.gapDist_le_dist_of_mem hs hzA))
          · have hz_not : z ∉ Metric.thickening (ε' i) (S' i) := hcl_compl hzcl
            rw [Metric.mem_thickening_iff] at hz_not
            push Not at hz_not
            rw [dist_comm]
            exact hz_not s hs
        exact (h_lt₁ i).trans_le hgap_ge
    have h_dist := (hnet A_ A).mpr h_gap
    rw [tendsto_upperDistTopology_iff_isUpperFunEnlargementMiss,
      isUpperFunEnlargementMiss_iff] at h_dist
    obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp (h_dist S₀ hS₀ f g hf hg hinf disjoint_compl_left)
    have hx_mem_A : x p₀ ∈ (A_ p₀ : Set X) :=
      Set.mem_union_right _ (subset_closure (Set.mem_singleton (x p₀)))
    exact Set.disjoint_left.mp (hp₀ p₀ le_rfl) hx_mem_A (hx_f p₀)
  tfae_have 3 → 1 := by
    intro hb
    refine le_antisymm (upperDistTopology_le_upperGapTopology_closeds b) ?_
    rw [TopologicalSpace.le_def]
    intro U hU
    rw [@isOpen_iff_mem_nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets b))]
    intro A hAU
    exact (tendsto_upperDistTopology_of_upperGapTopology_of_strictlyIncluded hb tendsto_id)
      (@IsOpen.mem_nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) _ _ hU hAU)
  tfae_finish

/-- Equivalence between equality of `NonemptyCloseds.upperDistTopology (nonemptySets b)` and
`NonemptyCloseds.upperGapTopology (nonemptySets b)` and net-convergence equivalence across all
directed `Type u` index sets. -/
theorem upperDistTopology_eq_upperGapTopology_iff_tendsto_net {X : Type u} [PseudoMetricSpace X]
    (b : Bornology X) :
    NonemptyCloseds.upperDistTopology (nonemptySets b) =
        NonemptyCloseds.upperGapTopology (nonemptySets b) ↔
      ∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
        (A_ : ι → NonemptyCloseds X) (A : NonemptyCloseds X),
        Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets b)) A) ↔
          Tendsto A_ atTop (@nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets b)) A) :=
  (tfae_upperDistTopology_eq_upperGapTopology b).out 1 2

/-- Characterization of when `NonemptyCloseds.upperDistTopology (nonemptySets b)` coincides with
`NonemptyCloseds.upperGapTopology (nonemptySets b)` via `Metric.IsStrictlyIncluded`. -/
theorem upperDistTopology_eq_upperGapTopology_iff {X : Type*} [PseudoMetricSpace X]
    (b : Bornology X) :
    NonemptyCloseds.upperDistTopology (nonemptySets b) =
        NonemptyCloseds.upperGapTopology (nonemptySets b) ↔
      ∀ S ∈ nonemptySets b, ∀ f g : X → ℝ, (∀ x, 0 < f x) → (∀ x, 0 < g x) →
        0 < sInf ((fun x ↦ g x - f x) '' S) →
        Metric.IsStrictlyIncluded (nonemptySets b) (funEnlargement S f) (funEnlargement S g) ∨
          funEnlargement S g = Set.univ :=
  (tfae_upperDistTopology_eq_upperGapTopology b).out 1 3

end GapCoincidenceTheorem

/-! ### Part 4: Classical Corollaries and Universal Properties -/

section ClassicalCorollaries

/-- Universal property on `NonemptyCloseds X`: `NonemptyCloseds.upperGapTopology 𝒮` is the
coarsest topology making every gap functional `C ↦ Metric.gapDist S (C : Set X)` (`S ∈ 𝒮`)
lower semicontinuous. -/
theorem upperGapTopology_le_iff_lowerSemicontinuous_closeds {X : Type*} [PseudoMetricSpace X]
    {𝒮 : Set (Set X)} {t : TopologicalSpace (NonemptyCloseds X)} :
    t ≤ NonemptyCloseds.upperGapTopology 𝒮 ↔
      ∀ S ∈ 𝒮, @LowerSemicontinuous (NonemptyCloseds X) ℝ t _
        (fun C ↦ Metric.gapDist S (C : Set X)) := by
  have heq (S : Set X) (r : ℝ) :
      NonemptyCloseds.toNonemptySubsets ⁻¹'
          {C : NonemptySubsets X | r < Metric.gapDist S (C : Set X)} =
        (fun C : NonemptyCloseds X ↦ Metric.gapDist S (C : Set X)) ⁻¹' Set.Ioi r := by
    ext C; simp [NonemptyCloseds.coe_toNonemptySubsets]
  rw [NonemptyCloseds.upperGapTopology_def, NonemptySubsets.upperGapTopology_def,
    induced_generateFrom_eq, le_generateFrom_iff_subset_isOpen]
  let _ := t
  constructor
  · intro h S hS
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro r
    rw [← heq S r]
    exact h ⟨{C : NonemptySubsets X | r < Metric.gapDist S (C : Set X)}, ⟨S, hS, r, rfl⟩, rfl⟩
  · rintro h _ ⟨_, ⟨S, hS, r, rfl⟩, rfl⟩
    rw [heq S r]; exact (lowerSemicontinuous_iff_isOpen_preimage.mp (h S hS)) r

private lemma strictlyIncluded_funEnlargement_of_mem {X : Type*} [PseudoMetricSpace X]
    {b : Bornology X} {S : Set X} (hSne : S.Nonempty) {f g : X → ℝ}
    (hmem : funEnlargement S f ∈ nonemptySets b) (hguniv : funEnlargement S g ≠ Set.univ)
    (hinf : 0 < sInf ((fun x ↦ g x - f x) '' S)) :
    Metric.IsStrictlyIncluded (nonemptySets b) (funEnlargement S f) (funEnlargement S g) := by
  obtain ⟨r, hr0, hrgf⟩ := (pos_sInf_sub_iff hSne).mp hinf
  have hthick : Metric.thickening r (funEnlargement S f) ⊆ funEnlargement S g :=
    thickening_funEnlargement_subset fun x hx ↦ by linarith [hrgf x hx]
  have hgap : 0 < Metric.gapDist (funEnlargement S f) (funEnlargement S g)ᶜ := by
    refine hr0.trans_le ((Metric.le_gapDist_iff (nonempty_of_mem_nonemptySets hmem)
      (Set.nonempty_compl.mpr hguniv)).mpr fun y hy z hz ↦ not_lt.mp fun hlt ↦ ?_)
    exact hz (hthick (Metric.mem_thickening_iff.mpr ⟨y, hy, by rw [dist_comm]; exact hlt⟩))
  simpa only [compl_compl] using
    strictlyIncluded_compl_of_pos_gapDist (Set.nonempty_compl.mpr hguniv) hmem hgap

/-- On `NonemptyCloseds X`, `upperAttouchWets X` coincides with
`upperGapTopology (boundedNonemptySets X)`. -/
theorem upperAttouchWets_eq_upperGapTopology_bounded (X : Type*) [PseudoMetricSpace X] :
    NonemptyCloseds.upperAttouchWets X =
      NonemptyCloseds.upperGapTopology (boundedNonemptySets X) := by
  have hset : {S : Set X | S.Nonempty ∧ Bornology.IsBounded S} =
      nonemptySets (inferInstance : Bornology X) := by ext S; exact mem_nonemptySets.symm
  rw [NonemptyCloseds.upperAttouchWets_def, hset, boundedNonemptySets_def,
    upperDistTopology_eq_upperGapTopology_iff]
  intro S hS f g hf _ hinf
  by_cases hguniv : funEnlargement S g = Set.univ
  · exact Or.inr hguniv
  · left
    have hSne : S.Nonempty := nonempty_of_mem_nonemptySets hS
    obtain ⟨r, hr0, hrgf⟩ := (pos_sInf_sub_iff hSne).mp hinf
    have hf_sub_g : funEnlargement S f ⊆ funEnlargement S g :=
      (Metric.self_subset_thickening hr0 _).trans
        (thickening_funEnlargement_subset fun x hx ↦ by linarith [hrgf x hx])
    have hf_bd : Bornology.IsBounded (funEnlargement S f) :=
      (isBounded_or_eq_univ_funEnlargement (isBounded_of_mem_nonemptySets hS) f).elim id
        fun hfuniv ↦ False.elim (hguniv (Set.eq_univ_of_univ_subset (hfuniv ▸ hf_sub_g)))
    exact strictlyIncluded_funEnlargement_of_mem hSne
      (mem_nonemptySets.mpr ⟨nonempty_funEnlargement hSne fun x _ ↦ hf x, hf_bd⟩) hguniv hinf

/-- Universal property of `NonemptyCloseds.upperAttouchWets X`: it is the coarsest topology making
every bounded gap functional `C ↦ Metric.gapDist S (C : Set X)` (`S ∈ boundedNonemptySets X`)
lower semicontinuous. -/
theorem upperAttouchWets_le_iff_lowerSemicontinuous {X : Type*} [PseudoMetricSpace X]
    {t : TopologicalSpace (NonemptyCloseds X)} :
    t ≤ NonemptyCloseds.upperAttouchWets X ↔
      ∀ S ∈ boundedNonemptySets X, @LowerSemicontinuous (NonemptyCloseds X) ℝ t _
        (fun C ↦ Metric.gapDist S (C : Set X)) := by
  rw [upperAttouchWets_eq_upperGapTopology_bounded,
    upperGapTopology_le_iff_lowerSemicontinuous_closeds]

/-- On `NonemptyCloseds X`, `upperHausdorff X` coincides with
`upperGapTopology (univNonemptySets X)`. -/
theorem upperHausdorff_eq_upperGapTopology_univ (X : Type*) [PseudoMetricSpace X] :
    NonemptyCloseds.upperHausdorff X = NonemptyCloseds.upperGapTopology (univNonemptySets X) := by
  have hset : {S : Set X | S.Nonempty} = nonemptySets (⊤ : Bornology X) := by
    ext S; simp [mem_nonemptySets]
  rw [← NonemptyCloseds.upperHausdorffDist_eq_upperHausdorff,
    NonemptyCloseds.upperHausdorffDist_def, hset, univNonemptySets_def,
    upperDistTopology_eq_upperGapTopology_iff]
  intro S hS f g hf _ hinf
  by_cases hguniv : funEnlargement S g = Set.univ
  · exact Or.inr hguniv
  · left
    have hSne : S.Nonempty := nonempty_of_mem_nonemptySets hS
    exact strictlyIncluded_funEnlargement_of_mem hSne
      (mem_nonemptySets.mpr
        ⟨nonempty_funEnlargement hSne fun x _ ↦ hf x, Bornology.isBounded_top _⟩) hguniv hinf

/-- Universal property of `NonemptyCloseds.upperHausdorff X`: it is the coarsest topology making
every gap functional `C ↦ Metric.gapDist S (C : Set X)` (`S ∈ univNonemptySets X`) lower
semicontinuous. -/
theorem upperHausdorff_le_iff_lowerSemicontinuous {X : Type*} [PseudoMetricSpace X]
    {t : TopologicalSpace (NonemptyCloseds X)} :
    t ≤ NonemptyCloseds.upperHausdorff X ↔
      ∀ S ∈ univNonemptySets X, @LowerSemicontinuous (NonemptyCloseds X) ℝ t _
        (fun C ↦ Metric.gapDist S (C : Set X)) := by
  rw [upperHausdorff_eq_upperGapTopology_univ,
    upperGapTopology_le_iff_lowerSemicontinuous_closeds]

end ClassicalCorollaries

/-! ### Part 5: Separating Horizontal-Ray Example in Euclidean `ℝ²` -/

section SeparatingExample

/-- Generating horizontal ray `S₀ = {(x, 1) | 1 ≤ x}` in `EuclideanSpace ℝ (Fin 2)`. -/
def horizRayBase : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 1 ≤ p 0 ∧ p 1 = 1}

/-- Definitional unfolding of `horizRayBase`. -/
theorem horizRayBase_def :
    horizRayBase = {p : EuclideanSpace ℝ (Fin 2) | 1 ≤ p 0 ∧ p 1 = 1} := by rfl

@[simp, grind =]
theorem mem_horizRayBase_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ horizRayBase ↔ 1 ≤ p 0 ∧ p 1 = 1 := by rfl

/-- Bornology on `EuclideanSpace ℝ (Fin 2)` generated by `horizRayBase`. -/
@[instance_reducible]
def horizRayBornology : Bornology (EuclideanSpace ℝ (Fin 2)) :=
  Bornology.generateFrom {horizRayBase}

/-- Definitional unfolding of `horizRayBornology`. -/
theorem horizRayBornology_def :
    horizRayBornology = Bornology.generateFrom {horizRayBase} := by rfl

/-- Bounded subsets in `horizRayBornology` are subsets of `horizRayBase ∪ F` with `F` finite. -/
theorem isBounded_horizRayBornology_iff {B : Set (EuclideanSpace ℝ (Fin 2))} :
    @Bornology.IsBounded (EuclideanSpace ℝ (Fin 2)) horizRayBornology B ↔
      ∃ F : Set (EuclideanSpace ℝ (Fin 2)), F.Finite ∧ B ⊆ horizRayBase ∪ F := by
  rw [horizRayBornology_def, Bornology.isBounded_generateFrom_iff]
  refine ⟨fun ⟨F, hF, T, _, hTsub, hB⟩ ↦ ⟨F, hF, hB.trans (Set.union_subset Set.subset_union_right
    fun x ⟨t, htT, hxt⟩ ↦ Set.mem_union_left F (Set.mem_singleton_iff.mp (hTsub htT) ▸ hxt))⟩,
    fun ⟨F, hF, hB⟩ ↦ ⟨F, hF, {horizRayBase}, Set.finite_singleton _, Subset.rfl, by
      simpa [Set.union_comm] using hB⟩⟩

/-- Nonempty bounded subsets of `horizRayBornology`. -/
theorem mem_nonemptySets_horizRayBornology {B : Set (EuclideanSpace ℝ (Fin 2))} :
    B ∈ nonemptySets horizRayBornology ↔
      B.Nonempty ∧ ∃ F : Set (EuclideanSpace ℝ (Fin 2)), F.Finite ∧ B ⊆ horizRayBase ∪ F := by
  rw [mem_nonemptySets, isBounded_horizRayBornology_iff]

/-- Sequence of closed horizontal rays `A_n = {(x, n) | 0 ≤ x}` in `EuclideanSpace ℝ (Fin 2)`. -/
def horizRaySeq (n : ℕ) : NonemptyCloseds (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | 0 ≤ p 0 ∧ p 1 = (n : ℝ)}
  isClosed' :=
    (isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  nonempty' := ⟨!₂[0, (n : ℝ)], le_rfl, rfl⟩

/-- Definitional unfolding of `horizRaySeq`. -/
theorem horizRaySeq_def (n : ℕ) :
    (horizRaySeq n : Set (EuclideanSpace ℝ (Fin 2))) = {p | 0 ≤ p 0 ∧ p 1 = (n : ℝ)} := by rfl

@[simp, grind =]
theorem mem_horizRaySeq_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ horizRaySeq n ↔ 0 ≤ p 0 ∧ p 1 = (n : ℝ) := by rfl

/-- Closed vertical ray `A = {(0, y) | 0 ≤ y}` in `EuclideanSpace ℝ (Fin 2)`. -/
def vertRayLim : NonemptyCloseds (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p 0 = 0 ∧ 0 ≤ p 1}
  isClosed' :=
    (isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  nonempty' := ⟨!₂[0, 0], rfl, le_rfl⟩

/-- Definitional unfolding of `vertRayLim`. -/
theorem vertRayLim_def :
    (vertRayLim : Set (EuclideanSpace ℝ (Fin 2))) = {p | p 0 = 0 ∧ 0 ≤ p 1} := by rfl

@[simp, grind =]
theorem mem_vertRayLim_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ vertRayLim ↔ p 0 = 0 ∧ 0 ≤ p 1 := by rfl

private lemma dist_vec2_vertical {x y₁ y₂ : ℝ} :
    dist (!₂[x, y₁]) (!₂[x, y₂]) = |y₁ - y₂| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- The sequence `horizRaySeq` converges to `vertRayLim` in
`NonemptyCloseds.upperGapTopology (nonemptySets horizRayBornology)`. -/
theorem tendsto_horizRaySeq_upperGapTopology :
    Tendsto horizRaySeq atTop
      (@nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets horizRayBornology))
        vertRayLim) := by
  rw [NonemptyCloseds.tendsto_upperGapTopology_iff]
  rintro S hS r -
  obtain ⟨hSne, F, hF, hSsub⟩ := mem_nonemptySets_horizRayBornology.mp hS
  obtain ⟨M₀, hM₀_one, hM₀_ub⟩ :=
    (hF.image (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1)).bddAbove.exists_ge 1
  obtain ⟨N, hN⟩ := exists_nat_gt (M₀ + max r 0 + 1)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  refine lt_of_lt_of_le (by linarith [le_max_left r 0] : r < max r 0 + 1)
    ((Metric.le_gapDist_iff hSne (horizRaySeq n).nonempty).mpr fun p hp a ha ↦ ?_)
  have hp1_le : p 1 ≤ M₀ := (hSsub hp).elim (fun h ↦ h.2 ▸ hM₀_one)
    fun h ↦ hM₀_ub (p 1) (Set.mem_image_of_mem _ h)
  have hcoord : |p 1 - a 1| ≤ dist p a := by simpa [Real.dist_eq] using PiLp.dist_apply_le p a 1
  have hn_ge : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  rw [ha.2, abs_sub_comm] at hcoord
  exact (show max r 0 + 1 ≤ (n : ℝ) - p 1 by linarith).trans ((le_abs_self _).trans hcoord)

/-- The sequence `horizRaySeq` fails to converge to `vertRayLim` in
`NonemptyCloseds.upperDistTopology (nonemptySets horizRayBornology)`. -/
theorem not_tendsto_horizRaySeq_upperDistTopology :
    ¬ Tendsto horizRaySeq atTop
      (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets horizRayBornology))
        vertRayLim) := by
  intro htend
  rw [tendsto_upperDistTopology_iff_isUpperFunEnlargementMiss,
    isUpperFunEnlargementMiss_iff] at htend
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {p | ∃ m : ℕ, p 0 = (m : ℝ) + 1 ∧ p 1 = 1}
  have hSne : S.Nonempty := ⟨!₂[1, 1], 0, by simp⟩
  have hSmem : S ∈ nonemptySets horizRayBornology :=
    mem_nonemptySets_horizRayBornology.mpr ⟨hSne, ∅, Set.finite_empty, fun p ⟨m, hm0, hm1⟩ ↦
      Or.inl ⟨by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m], hm1⟩⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ max (p 0) 1 / 8
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ max (p 0) 1 / 4
  have hinf : 0 < sInf ((fun p ↦ g p - f p) '' S) :=
    (pos_sInf_sub_iff hSne).mpr ⟨1 / 8, by norm_num, fun p ⟨m, hm0, _⟩ ↦ by
      have hp1 : 1 ≤ p 0 := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
      dsimp [f, g]; rw [max_eq_left hp1]; linarith⟩
  have hdisj : Disjoint (vertRayLim : Set (EuclideanSpace ℝ (Fin 2))) (funEnlargement S g) := by
    refine Set.disjoint_left.mpr fun a haA haEnl ↦ ?_
    obtain ⟨p, ⟨m, hm0, _⟩, hap⟩ := mem_funEnlargement_iff.mp haEnl
    have hp1 : 1 ≤ p 0 := by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
    have hcoord : |a 0 - p 0| ≤ dist a p := by simpa [Real.dist_eq] using PiLp.dist_apply_le a p 0
    rw [haA.1, zero_sub, abs_neg, abs_of_pos (by linarith)] at hcoord
    dsimp [g] at hap; rw [max_eq_left hp1] at hap; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend S hSmem f g
    (fun p ↦ by dsimp [f]; linarith [le_max_right (p 0) 1])
    (fun p ↦ by dsimp [g]; linarith [le_max_right (p 0) 1]) hinf hdisj)
  let a : EuclideanSpace ℝ (Fin 2) := !₂[16 * ((N : ℝ) + 1), (N : ℝ)]
  let p : EuclideanSpace ℝ (Fin 2) := !₂[16 * ((N : ℝ) + 1), 1]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ha_mem : a ∈ (horizRaySeq N : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨by change 0 ≤ 16 * ((N : ℝ) + 1); positivity, rfl⟩
  have hp_mem : p ∈ S := ⟨16 * N + 15, by change 16 * ((N : ℝ) + 1) = _; push_cast; ring, rfl⟩
  have hfp : f p = 2 * ((N : ℝ) + 1) := by
    dsimp [f]; rw [max_eq_left (show 1 ≤ p 0 by change 1 ≤ 16 * ((N : ℝ) + 1); linarith)]
    change 16 * ((N : ℝ) + 1) / 8 = _; ring
  have hap : dist a p < f p := by
    dsimp [a, p]; rw [dist_vec2_vertical, hfp]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact Set.disjoint_left.mp (hN N le_rfl) ha_mem (mem_funEnlargement_iff.mpr ⟨p, hp_mem, hap⟩)

/-- Combined separating example: `horizRaySeq` converges to `vertRayLim` in
`NonemptyCloseds.upperGapTopology (nonemptySets horizRayBornology)` while failing to converge in
`NonemptyCloseds.upperDistTopology (nonemptySets horizRayBornology)`. -/
theorem horizRaySeq_separates_upperGap_upperDist :
    Tendsto horizRaySeq atTop
        (@nhds _ (NonemptyCloseds.upperGapTopology (nonemptySets horizRayBornology))
          vertRayLim) ∧
      ¬ Tendsto horizRaySeq atTop
        (@nhds _ (NonemptyCloseds.upperDistTopology (nonemptySets horizRayBornology))
          vertRayLim) :=
  ⟨tendsto_horizRaySeq_upperGapTopology, not_tendsto_horizRaySeq_upperDistTopology⟩

end SeparatingExample

end Papers.arxiv_2405_07705
