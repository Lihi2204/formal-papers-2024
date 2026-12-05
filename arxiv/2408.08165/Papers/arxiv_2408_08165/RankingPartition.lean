module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hans Colonius,
"A technical note on finite best-worst random utility model representations",
arXiv:2408.08165 (v2), https://arxiv.org/abs/2408.08165. Original paper copyright (c) 2024
Hans Colonius, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv-2408.08165/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Ranking Partitions for Best-Worst Choice Sets

Formalization (under standard Lean axioms) of the ranking combinatorics, disjoint cell
decompositions, and counting formulas underlying finite best-worst random utility representations
from Hans Colonius, *A technical note on finite best-worst random utility model representations*
(`arXiv:2408.08165v2`).

Given a finite set $A$ of alternatives, a strict ranking of $A$ is modeled as a bijection
$A \simeq \mathrm{Fin}\,|A|$ assigning higher numerical ranks to more preferred alternatives
($\pi(b) < \pi(a)$ means $a$ is ranked higher than $b$). For a subset $D \subseteq A$ and
alternatives $a, b \in A$, the best-worst ranking set $\mathrm{S}(a~D~b)$ consists of all rankings
of $A$ in which $a \in D$ is ranked highest and $b \in D$ is ranked lowest among the elements of
$D$. When $D = A \setminus B$, each ranking in $\mathrm{S}(a~A\setminus B~b)$ determines the subset
$C \subseteq B$ of alternatives ranked strictly outside the interval $[\pi(b), \pi(a)]$, the induced
ranking on $C$, and the split point separating elements of $C$ ranked above $a$ from those ranked
below $b$.

## Main declarations

- `Papers.arxiv_2408_08165.Ranking`: strict rankings of a finite type `A` as bijections
  `A ≃ Fin (Fintype.card A)`, equipped with `CoeFun`, `DecidableEq`, `Fintype`, `card_ranking`,
  `Nonempty`, the discrete `MeasurableSpace`, `Ranking.injective`, `Ranking.equivPerm`,
  `Ranking.ofInjective`, and `Ranking.restrict`.
- `bestWorstRankingSet`: the finite set of rankings of `A` in which `a` is ranked
  highest and `b` is ranked lowest within `D`, together with the three-alternative partition
  `bestWorstRankingSet_pair_eq_biUnion_triple` and pairwise disjointness.
- `splitRankingSet` and `outerBestWorstRankingSet`: fine split
  cells $\mathrm{S}(\pi_1 a~(A \setminus C)~b \pi_2)$ and their union over all rankings and splits
  of $B$, characterized by `mem_outerBestWorstRankingSet`.
- `Papers.arxiv_2408_08165.bestWorstRankingSet_sdiff_eq_biUnion_splitRankingSet` and
  `Papers.arxiv_2408_08165.bestWorstRankingSet_sdiff_eq_biUnion_outerBestWorstRankingSet`: disjoint
  decomposition of `bestWorstRankingSet (Finset.univ \ B) a b` across `C ∈ B.powerset`, plus the
  four-alternative cell counts (`card_splitRankingSet_fin4_empty`,
  `card_splitRankingSet_fin4_nonempty`, `card_splitCells_fin4_pair`,
  `card_bestWorstRankingSet_fin4_pair`).
- `card_splitRankingSet`, `card_outerBestWorstRankingSet`,
  `Papers.arxiv_2408_08165.card_bestWorstRankingSet_mul`,
  `Papers.arxiv_2408_08165.card_bestWorstRankingSet_sdiff_eq_sum`, and
  `card_bestWorstRankingSet_eq_outer_iff`: exact cardinalities of split cells,
  outer best-worst cells, and full best-worst ranking sets, alongside `Fin 4` counterexamples
  `card_bestWorstRankingSet_fin4_singleton_ne` and `card_bestWorstRankingSet_fin4_pair_ne`.
- `Papers.arxiv_2408_08165.existsUnique_outerBestWorstRankingSet_pair`,
  `Papers.arxiv_2408_08165.univ_eq_biUnion_outerBestWorstRankingSet`, and
  `sum_card_outerBestWorstRankingSet_pair`: fixed-pair partition of all rankings
  of `A` across `B ∈ (Finset.univ \ {i, j}).powerset` and orientation swaps `(i, j)` versus
  `(j, i)`.

## Source correspondence

- Subsection "Some more definitions" (`\Pi_A`, line 319): `Ranking`, `card_ranking`,
  `Ranking.equivPerm`, `Ranking.ofInjective`.
- Definition 4 (`\mathrm{S}(a~A\setminus B~b)`, lines 322–325): `bestWorstRankingSet`,
  `mem_bestWorstRankingSet`, `bestWorstRankingSet_pair_eq_biUnion_triple`.
- Lemma 5 (lines 329–338): `splitRankingSet`, `outerBestWorstRankingSet`,
  `disjoint_splitRankingSet_of_ne`, `bestWorstRankingSet_sdiff_eq_biUnion_splitRankingSet`,
  `bestWorstRankingSet_sdiff_eq_biUnion_outerBestWorstRankingSet`.
- Example 6 (lines 340–350): `card_splitRankingSet_fin4_empty`,
  `card_splitRankingSet_fin4_nonempty`, `card_splitCells_fin4_pair`,
  `card_bestWorstRankingSet_fin4_pair`.
- Lemma 9 (lines 399–410): `card_bestWorstRankingSet_fin4_singleton_ne`,
  `card_bestWorstRankingSet_fin4_pair_ne`, `card_outerBestWorstRankingSet`,
  `card_bestWorstRankingSet_mul`, `card_bestWorstRankingSet_sdiff_eq_sum`,
  `card_bestWorstRankingSet_eq_outer_iff`.
- Table 1 (lines 414–438): `existsUnique_outerBestWorstRankingSet_pair`,
  `univ_eq_biUnion_outerBestWorstRankingSet`, `sum_card_outerBestWorstRankingSet_pair`,
  `sum_card_outerBestWorstRankingSet_pair_eq_twenty_four`.
-/

@[expose] public section

namespace Papers.arxiv_2408_08165

/-! ### Rankings of a finite set of alternatives -/

/-- A strict ranking of a finite set of alternatives `A`, represented as a bijection
`A ≃ Fin (Fintype.card A)` where larger values in `Fin (Fintype.card A)` indicate higher preference
(`π b < π a` means `a` is ranked higher than `b`). -/
@[ext]
structure Ranking (A : Type*) [Fintype A] where
  /-- The underlying bijection assigning each alternative its rank in `0, …, |A| - 1`. -/
  toEquiv : A ≃ Fin (Fintype.card A)

namespace Ranking

section Fintype

variable {A : Type*} [Fintype A]

/-- Coercion of a `Ranking A` to its rank assignment `A → Fin (Fintype.card A)`. -/
instance instCoeFun : CoeFun (Ranking A) (fun _ ↦ A → Fin (Fintype.card A)) where
  coe π := π.toEquiv

@[simp, grind =]
theorem mk_apply (e : A ≃ Fin (Fintype.card A)) (a : A) :
    (⟨e⟩ : Ranking A) a = e a :=
  rfl

/-- Canonical equivalence between `Ranking A` and bijections `A ≃ Fin (Fintype.card A)`. -/
def equivEquiv : Ranking A ≃ (A ≃ Fin (Fintype.card A)) where
  toFun := toEquiv
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivEquiv_apply (π : Ranking A) :
    equivEquiv π = π.toEquiv :=
  rfl

@[simp, grind =]
theorem equivEquiv_symm_apply (e : A ≃ Fin (Fintype.card A)) :
    equivEquiv.symm e = ⟨e⟩ :=
  rfl

/-- Equality of rankings is decidable by pointwise comparison in `Fin (Fintype.card A)`. -/
instance instDecidableEq : DecidableEq (Ranking A) :=
  fun π₁ π₂ ↦ decidable_of_iff (∀ a : A, π₁ a = π₂ a)
    ⟨fun h ↦ Ranking.ext (Equiv.ext h), fun h a ↦ congrArg (fun π : Ranking A ↦ π a) h⟩

/-- Finite enumeration of all strict rankings on a finite type `A`. -/
noncomputable instance instFintype : Fintype (Ranking A) := by
  classical
  exact Fintype.ofEquiv (A ≃ Fin (Fintype.card A)) equivEquiv.symm

/-- Every finite type admits at least one strict ranking. -/
instance instNonempty : Nonempty (Ranking A) :=
  ⟨⟨Fintype.equivFin A⟩⟩

/-- The discrete power-set measurable space on `Ranking A`. -/
instance instMeasurableSpace : MeasurableSpace (Ranking A) := ⊤

/-- Every subset of `Ranking A` is measurable under its power-set measurable space. -/
instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace (Ranking A) :=
  ⟨fun _ ↦ trivial⟩

/-- Every ranking assigns distinct ranks to distinct alternatives. -/
theorem injective (π : Ranking A) : Function.Injective π :=
  π.toEquiv.injective

/-- Every ranking is a bijection onto `Fin (Fintype.card A)`. -/
theorem bijective (π : Ranking A) : Function.Bijective π :=
  π.toEquiv.bijective

/-- Two alternatives have the same rank under `π` if and only if they are equal. -/
@[grind =]
theorem apply_eq_iff (π : Ranking A) {x y : A} :
    π x = π y ↔ x = y :=
  π.injective.eq_iff

/-- Two rankings of `A` that induce the same weak order are equal. -/
theorem eq_of_le_imp_le {π₁ π₂ : Ranking A} (h : ∀ x y : A, π₁ x ≤ π₁ y → π₂ x ≤ π₂ y) :
    π₁ = π₂ := by
  have hmono : StrictMono (π₁.toEquiv.symm.trans π₂.toEquiv) := by
    intro i j hij
    have hle : π₂ (π₁.toEquiv.symm i) ≤ π₂ (π₁.toEquiv.symm j) := by
      apply h
      simp [hij.le]
    exact lt_of_le_of_ne hle fun heq ↦ hij.ne (π₁.toEquiv.symm.injective (π₂.injective heq))
  let iso : Fin (Fintype.card A) ≃o Fin (Fintype.card A) :=
    StrictMono.orderIsoOfSurjective _ hmono (π₁.toEquiv.symm.trans π₂.toEquiv).surjective
  have hiso : iso = OrderIso.refl (Fin (Fintype.card A)) := Subsingleton.elim _ _
  apply Ranking.ext
  apply Equiv.ext
  intro a
  have key := congrArg (fun f : Fin (Fintype.card A) ≃o Fin (Fintype.card A) ↦ f (π₁ a)) hiso
  simpa [iso] using key.symm

/-- Induced ranking on a finite type `A` from an injective real utility function `u : A → ℝ`,
ordering alternatives strictly by increasing utility. -/
noncomputable def ofInjective (u : A → ℝ) (hu : Function.Injective u) : Ranking A :=
  let S : Finset ℝ := Finset.univ.map ⟨u, hu⟩
  have hcard : S.card = Fintype.card A := by simp [S]
  let toSub : A ≃ S := Equiv.ofBijective
    (fun a ↦ ⟨u a, Finset.mem_map_of_mem ⟨u, hu⟩ (Finset.mem_univ a)⟩)
    ⟨fun _ _ h ↦ hu (Subtype.ext_iff.mp h), fun ⟨r, hr⟩ ↦ by
      rcases Finset.mem_map.mp hr with ⟨a, _, rfl⟩
      exact ⟨a, rfl⟩⟩
  ⟨toSub.trans (S.orderIsoOfFin hcard).symm.toEquiv⟩

@[simp, grind =]
theorem ofInjective_le_iff (u : A → ℝ) (hu : Function.Injective u) {x y : A} :
    ofInjective u hu x ≤ ofInjective u hu y ↔ u x ≤ u y := by
  dsimp only [ofInjective]
  erw [OrderIso.le_iff_le]
  rfl

@[simp, grind =]
theorem ofInjective_lt_iff (u : A → ℝ) (hu : Function.Injective u) {x y : A} :
    ofInjective u hu x < ofInjective u hu y ↔ u x < u y := by
  dsimp only [ofInjective]
  erw [OrderIso.lt_iff_lt]
  rfl

/-- Restriction of a ranking `ξ : Ranking A` to a subset `S : Finset A`, preserving the relative
preference order among elements of `S`. -/
noncomputable def restrict (ξ : Ranking A) (S : Finset A) : Ranking S :=
  ofInjective (fun s : S ↦ ((ξ s : ℕ) : ℝ))
    (show Function.Injective fun s : S ↦ ((ξ s : ℕ) : ℝ) from fun _ _ h ↦
      Subtype.ext (ξ.injective (Fin.ext (Nat.cast_injective h))))

@[simp, grind =]
theorem restrict_le_iff (ξ : Ranking A) (S : Finset A) {x y : S} :
    ξ.restrict S x ≤ ξ.restrict S y ↔ ξ x ≤ ξ y := by
  dsimp only [restrict]
  erw [ofInjective_le_iff]
  simp

@[simp, grind =]
theorem restrict_lt_iff (ξ : Ranking A) (S : Finset A) {x y : S} :
    ξ.restrict S x < ξ.restrict S y ↔ ξ x < ξ y := by
  dsimp only [restrict]
  erw [ofInjective_lt_iff]
  simp

/-- Action of a permutation `σ : Equiv.Perm A` on rankings by precomposition with `σ.symm`, so
that `(π.permCongr σ) (σ a) = π a`. -/
def permCongr (σ : Equiv.Perm A) (π : Ranking A) : Ranking A :=
  ⟨σ.symm.trans π.toEquiv⟩

@[simp, grind =]
theorem permCongr_apply (σ : Equiv.Perm A) (π : Ranking A) (a : A) :
    π.permCongr σ a = π (σ.symm a) :=
  rfl

/-- Evaluating `π.permCongr σ` at `σ a` recovers `π a`. -/
@[grind =]
theorem permCongr_symm_apply (σ : Equiv.Perm A) (π : Ranking A) (a : A) :
    π.permCongr σ (σ a) = π a := by
  simp [permCongr]

end Fintype

section LinearOrder

variable {A : Type*} [Fintype A] [LinearOrder A]

/-- Equivalence between strict rankings `Ranking A` and permutations `Equiv.Perm A` induced by a
fixed linear order on `A`, preserving relative rank comparisons. -/
noncomputable def equivPerm : Ranking A ≃ Equiv.Perm A :=
  let toA : ↥(Finset.univ : Finset A) ≃o A :=
    { toFun := Subtype.val
      invFun := fun a ↦ ⟨a, Finset.mem_univ a⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let iso : Fin (Fintype.card A) ≃o A :=
    ((Finset.univ : Finset A).orderIsoOfFin (by simp)).trans toA
  { toFun := fun π ↦ π.toEquiv.trans iso.toEquiv
    invFun := fun σ ↦ ⟨σ.trans iso.symm.toEquiv⟩
    left_inv := fun π ↦ by apply Ranking.ext; ext a; simp
    right_inv := fun σ ↦ by ext a; simp }

@[simp, grind =]
theorem equivPerm_le_iff (π : Ranking A) {x y : A} :
    equivPerm π x ≤ equivPerm π y ↔ π x ≤ π y := by
  dsimp only [equivPerm]
  erw [OrderIso.le_iff_le]

@[simp, grind =]
theorem equivPerm_lt_iff (π : Ranking A) {x y : A} :
    equivPerm π x < equivPerm π y ↔ π x < π y := by
  dsimp only [equivPerm]
  erw [OrderIso.lt_iff_lt]

end LinearOrder

end Ranking

/-- The number of strict rankings of a finite type `A` is `|A|!`. -/
@[simp]
theorem card_ranking (A : Type*) [Fintype A] :
    Fintype.card (Ranking A) = (Fintype.card A).factorial := by
  classical
  have heq : Ranking A ≃ Equiv.Perm (Fin (Fintype.card A)) :=
    Ranking.equivEquiv.trans (Equiv.equivCongr (Fintype.equivFin A) (Equiv.refl _))
  rw [Fintype.card_congr heq, Fintype.card_perm, Fintype.card_fin]

/-! ### Best-worst ranking sets -/

section BestWorst

variable {A : Type*} [Fintype A]

/-- The finite set of rankings of `A` in which `a ∈ D` is ranked highest and `b ∈ D` is ranked
lowest among all alternatives in `D`. -/
noncomputable def bestWorstRankingSet (D : Finset A) (a b : A) : Finset (Ranking A) := by
  classical
  exact Finset.univ.filter fun π ↦ a ∈ D ∧ b ∈ D ∧ ∀ c ∈ D, π b ≤ π c ∧ π c ≤ π a

@[simp, grind =]
theorem mem_bestWorstRankingSet {D : Finset A} {a b : A} {π : Ranking A} :
    π ∈ bestWorstRankingSet D a b ↔ a ∈ D ∧ b ∈ D ∧ ∀ c ∈ D, π b ≤ π c ∧ π c ≤ π a := by
  classical
  simp [bestWorstRankingSet]

/-- Unfolding identity expressing `bestWorstRankingSet` as an explicit `Finset.univ.filter`. -/
theorem bestWorstRankingSet_def [DecidableEq A] (D : Finset A) (a b : A) :
    bestWorstRankingSet D a b =
      Finset.univ.filter fun π ↦ a ∈ D ∧ b ∈ D ∧ ∀ c ∈ D, π b ≤ π c ∧ π c ≤ π a := by
  ext π
  simp

/-- Best-worst ranking sets on the same menu `D` for distinct best-worst pairs are disjoint. -/
theorem disjoint_bestWorstRankingSet_of_ne {D : Finset A} {a₁ b₁ a₂ b₂ : A}
    (h : (a₁, b₁) ≠ (a₂, b₂)) :
    Disjoint (bestWorstRankingSet D a₁ b₁) (bestWorstRankingSet D a₂ b₂) := by
  rw [Finset.disjoint_left]
  intro π h₁ h₂
  rcases mem_bestWorstRankingSet.mp h₁ with ⟨ha₁, hb₁, hord₁⟩
  rcases mem_bestWorstRankingSet.mp h₂ with ⟨ha₂, hb₂, hord₂⟩
  have heqa : a₁ = a₂ := π.injective (le_antisymm (hord₂ a₁ ha₁).2 (hord₁ a₂ ha₂).2)
  have heqb : b₁ = b₂ := π.injective (le_antisymm (hord₁ b₂ hb₂).1 (hord₂ b₁ hb₁).1)
  exact h (Prod.ext heqa heqb)

end BestWorst

section BestWorstTriple

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Decomposition of the pair ranking set `bestWorstRankingSet {a, b} a b` into the three
three-alternative best-worst ranking sets on `{a, b, c}` according to the position of `c`
relative to `a` and `b`. -/
theorem bestWorstRankingSet_pair_eq_biUnion_triple (a b c : A) :
    bestWorstRankingSet {a, b} a b =
      bestWorstRankingSet {a, b, c} a b ∪
        bestWorstRankingSet {a, b, c} a c ∪
        bestWorstRankingSet {a, b, c} c b := by
  ext π
  simp only [Finset.mem_union, mem_bestWorstRankingSet]
  constructor
  · rintro ⟨_, _, hord⟩
    have hba : π b ≤ π a := (hord a (by simp)).1
    rcases le_total (π c) (π b) with hcb | hbc
    · refine Or.inl (Or.inr ⟨by simp, by simp, fun d hd ↦ ?_⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact ⟨hcb.trans hba, le_rfl⟩
      · exact ⟨hcb, hba⟩
      · exact ⟨le_rfl, hcb.trans hba⟩
    · rcases le_total (π a) (π c) with hac | hca
      · refine Or.inr ⟨by simp, by simp, fun d hd ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl
        · exact ⟨hba, hac⟩
        · exact ⟨le_rfl, hba.trans hac⟩
        · exact ⟨hba.trans hac, le_rfl⟩
      · refine Or.inl (Or.inl ⟨by simp, by simp, fun d hd ↦ ?_⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl
        · exact ⟨hba, le_rfl⟩
        · exact ⟨le_rfl, hba⟩
        · exact ⟨hbc, hca⟩
  · have hmem : ∀ hba : π b ≤ π a, a ∈ ({a, b} : Finset A) ∧ b ∈ ({a, b} : Finset A) ∧
        ∀ d ∈ ({a, b} : Finset A), π b ≤ π d ∧ π d ≤ π a := by
      intro hba
      refine ⟨by simp, by simp, fun d hd ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact ⟨hba, le_rfl⟩
      · exact ⟨le_rfl, hba⟩
    rintro ((⟨_, _, hord⟩ | ⟨_, _, hord⟩) | ⟨_, _, hord⟩)
    · exact hmem (hord a (by simp)).1
    · exact hmem (hord b (by simp)).2
    · exact hmem (hord a (by simp)).1

/-- On `{a, b, c}` with `b ≠ c`, the cells where `(a, b)` and `(a, c)` are best-worst are
disjoint. -/
theorem disjoint_bestWorstRankingSet_triple_ab_ac {a b c : A} (hbc : b ≠ c) :
    Disjoint (bestWorstRankingSet {a, b, c} a b) (bestWorstRankingSet {a, b, c} a c) :=
  disjoint_bestWorstRankingSet_of_ne fun h ↦ hbc (Prod.mk.inj h).2

/-- On `{a, b, c}` with `a ≠ c`, the cells where `(a, b)` and `(c, b)` are best-worst are
disjoint. -/
theorem disjoint_bestWorstRankingSet_triple_ab_cb {a b c : A} (hac : a ≠ c) :
    Disjoint (bestWorstRankingSet {a, b, c} a b) (bestWorstRankingSet {a, b, c} c b) :=
  disjoint_bestWorstRankingSet_of_ne fun h ↦ hac (Prod.mk.inj h).1

/-- On `{a, b, c}` with `a ≠ b`, the cells where `(a, c)` and `(c, b)` are best-worst are
disjoint. -/
theorem disjoint_bestWorstRankingSet_triple_ac_cb {a b c : A} (hab : a ≠ b) :
    Disjoint (bestWorstRankingSet {a, b, c} a c) (bestWorstRankingSet {a, b, c} c b) := by
  rw [Finset.disjoint_left]
  intro π h₁ h₂
  rcases mem_bestWorstRankingSet.mp h₁ with ⟨_, _, hord₁⟩
  rcases mem_bestWorstRankingSet.mp h₂ with ⟨_, _, hord₂⟩
  have hcb : π c ≤ π b := (hord₁ b (by simp)).1
  have hbc : π b ≤ π c := (hord₂ b (by simp)).2
  have hca : π c ≤ π a := (hord₁ a (by simp)).1
  have hac : π a ≤ π c := (hord₂ a (by simp)).2
  exact hab (π.injective ((le_antisymm hac hca).trans (le_antisymm hcb hbc)))

/-- Pairwise disjointness of `bestWorstRankingSet {a, b, c} p.1 p.2` across the three index pairs
`{(a, b), (a, c), (c, b)}`. -/
theorem pairwiseDisjoint_bestWorstRankingSet_triple (a b c : A) :
    ({(a, b), (a, c), (c, b)} : Set (A × A)).PairwiseDisjoint
      fun p ↦ bestWorstRankingSet {a, b, c} p.1 p.2 :=
  fun _ _ _ _ hne ↦ disjoint_bestWorstRankingSet_of_ne hne

/-- Additivity of cardinalities across the three-alternative partition of
`bestWorstRankingSet {a, b} a b` when `c` is distinct from `a` and `b`. -/
theorem card_bestWorstRankingSet_pair_eq_add_triple {a b c : A} (hac : a ≠ c) (hbc : b ≠ c) :
    (bestWorstRankingSet {a, b} a b).card =
      (bestWorstRankingSet {a, b, c} a b).card +
        (bestWorstRankingSet {a, b, c} a c).card +
        (bestWorstRankingSet {a, b, c} c b).card := by
  rw [bestWorstRankingSet_pair_eq_biUnion_triple a b c,
    Finset.card_union_of_disjoint, Finset.card_union_of_disjoint
      (disjoint_bestWorstRankingSet_triple_ab_ac hbc)]
  rw [Finset.disjoint_union_left]
  exact ⟨disjoint_bestWorstRankingSet_triple_ab_cb hac,
    disjoint_bestWorstRankingSet_of_ne fun h ↦ hac (Prod.mk.inj h).1⟩

end BestWorstTriple

/-! ### Split ranking cells and outer best-worst ranking cells -/

section SplitCells

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Downward-closed subsets of `Fin n` are initial segments `{j | j < S.card}`. -/
private lemma mem_finset_fin_iff_lt_card {n : ℕ} {S : Finset (Fin n)}
    (hdown : ∀ i ∈ S, ∀ j : Fin n, j < i → j ∈ S) (x : Fin n) :
    x ∈ S ↔ (x : ℕ) < S.card := by
  have hle : S.card ≤ n := by simpa using S.card_le_univ
  let emb : Fin S.card ↪ Fin n := ⟨fun k ↦ ⟨k, Nat.lt_of_lt_of_le k.isLt hle⟩,
    fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let T : Finset (Fin n) := Finset.univ.map emb
  have hT_mem : ∀ y : Fin n, y ∈ T ↔ (y : ℕ) < S.card := by
    intro y
    simp only [T, Finset.mem_map, Finset.mem_univ, true_and, emb]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  have hT_card : T.card = S.card := by simp [T]
  have hsub : S ⊆ T := by
    intro i hi
    by_contra hni
    have hge : S.card ≤ (i : ℕ) := Nat.le_of_not_lt ((hT_mem i).not.mp hni)
    have hsub' : T ⊆ S.erase i := by
      intro j hj
      have hjlt : j < i := Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le ((hT_mem j).mp hj) hge)
      exact Finset.mem_erase.mpr ⟨hjlt.ne, hdown i hi j hjlt⟩
    have hcard := Finset.card_le_card hsub'
    rw [hT_card, Finset.card_erase_of_mem hi] at hcard
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have hST : S = T := Finset.eq_of_subset_of_card_le hsub (le_of_eq hT_card)
  have hmem : x ∈ S ↔ x ∈ T := by rw [hST]
  exact hmem.trans (hT_mem x)

/-- The split ranking cell $\mathrm{S}(\pi_1 a~(A \setminus C)~b \pi_2)$ determined by a subset
`C : Finset A`, a ranking `π : Ranking C`, a split count `k : Fin (C.card + 1)` of top elements of
`C` placed strictly above `a` (with the remaining `C.card - k` bottom elements placed strictly
below `b`), and alternatives `a, b : A` forming the best and worst elements of `Finset.univ \ C`. -/
noncomputable def splitRankingSet (C : Finset A) (π : Ranking C) (k : Fin (C.card + 1)) (a b : A) :
    Finset (Ranking A) :=
  Finset.univ.filter fun ξ ↦
    a ∈ Finset.univ \ C ∧ b ∈ Finset.univ \ C ∧ ξ b < ξ a ∧
      (∀ x ∈ (Finset.univ \ C) \ {a, b}, ξ b < ξ x ∧ ξ x < ξ a) ∧
      (∀ c : C, (C.card - (k : ℕ) ≤ (π c : ℕ) → ξ a < ξ c) ∧
        ((π c : ℕ) < C.card - (k : ℕ) → ξ c < ξ b)) ∧
      (∀ c₁ c₂ : C, π c₁ ≤ π c₂ → ξ c₁ ≤ ξ c₂)

/-- Unfolding identity for `splitRankingSet`. -/
theorem splitRankingSet_def (C : Finset A) (π : Ranking C) (k : Fin (C.card + 1)) (a b : A) :
    splitRankingSet C π k a b =
      Finset.univ.filter fun ξ ↦
        a ∈ Finset.univ \ C ∧ b ∈ Finset.univ \ C ∧ ξ b < ξ a ∧
          (∀ x ∈ (Finset.univ \ C) \ {a, b}, ξ b < ξ x ∧ ξ x < ξ a) ∧
          (∀ c : C, (C.card - (k : ℕ) ≤ (π c : ℕ) → ξ a < ξ c) ∧
            ((π c : ℕ) < C.card - (k : ℕ) → ξ c < ξ b)) ∧
          (∀ c₁ c₂ : C, π c₁ ≤ π c₂ → ξ c₁ ≤ ξ c₂) :=
  rfl

@[simp, grind =]
theorem mem_splitRankingSet {C : Finset A} {π : Ranking C} {k : Fin (C.card + 1)} {a b : A}
    {ξ : Ranking A} :
    ξ ∈ splitRankingSet C π k a b ↔
      a ∈ Finset.univ \ C ∧ b ∈ Finset.univ \ C ∧ ξ b < ξ a ∧
        (∀ x ∈ (Finset.univ \ C) \ {a, b}, ξ b < ξ x ∧ ξ x < ξ a) ∧
        (∀ c : C, (C.card - (k : ℕ) ≤ (π c : ℕ) → ξ a < ξ c) ∧
          ((π c : ℕ) < C.card - (k : ℕ) → ξ c < ξ b)) ∧
        (∀ c₁ c₂ : C, π c₁ ≤ π c₂ → ξ c₁ ≤ ξ c₂) := by
  simp [splitRankingSet]

/-- Any ranking `ξ` in `splitRankingSet C π k a b` restricts to `π` on `C`. -/
theorem restrict_eq_of_mem_splitRankingSet {C : Finset A} {π : Ranking C}
    {k : Fin (C.card + 1)} {a b : A} {ξ : Ranking A} (hξ : ξ ∈ splitRankingSet C π k a b) :
    ξ.restrict C = π := by
  symm
  apply Ranking.eq_of_le_imp_le
  intro c₁ c₂ hc
  rw [Ranking.restrict_le_iff]
  exact (mem_splitRankingSet.mp hξ).2.2.2.2.2 c₁ c₂ hc

/-- On `C`, a ranking `ξ ∈ splitRankingSet C π k a b` preserves strict preference iff `π` does. -/
theorem lt_iff_lt_of_mem_splitRankingSet {C : Finset A} {π : Ranking C}
    {k : Fin (C.card + 1)} {a b : A} {ξ : Ranking A} (hξ : ξ ∈ splitRankingSet C π k a b)
    (c₁ c₂ : C) :
    ξ c₁ < ξ c₂ ↔ π c₁ < π c₂ := by
  rw [← restrict_eq_of_mem_splitRankingSet hξ, Ranking.restrict_lt_iff]

/-- For `ξ ∈ splitRankingSet C π k a b`, the alternatives ranked strictly above `a` are precisely
the top `k` elements `{c ∈ C | C.card - k ≤ π c}`. -/
theorem lt_above_iff_of_mem_splitRankingSet {C : Finset A} {π : Ranking C}
    {k : Fin (C.card + 1)} {a b : A} {ξ : Ranking A} (hξ : ξ ∈ splitRankingSet C π k a b)
    (x : A) :
    ξ a < ξ x ↔ ∃ hx : x ∈ C, C.card - (k : ℕ) ≤ (π ⟨x, hx⟩ : ℕ) := by
  rcases mem_splitRankingSet.mp hξ with ⟨_, _, hba, hmid, hsplit, _⟩
  constructor
  · intro hax
    by_cases hx : x ∈ C
    · refine ⟨hx, ?_⟩
      by_contra hlt
      have hxb := (hsplit ⟨x, hx⟩).2 (Nat.lt_of_not_ge hlt)
      exact lt_asymm hax (hxb.trans hba)
    · rcases eq_or_ne x a with rfl | hxa
      · exact False.elim (lt_irrefl _ hax)
      · rcases eq_or_ne x b with rfl | hxb
        · exact False.elim (lt_asymm hax hba)
        · have hxmem : x ∈ (Finset.univ \ C) \ {a, b} := by simp [hx, hxa, hxb]
          exact False.elim (lt_asymm hax (hmid x hxmem).2)
  · rintro ⟨hx, hge⟩
    exact (hsplit ⟨x, hx⟩).1 hge

/-- For `ξ ∈ splitRankingSet C π k a b`, the alternatives ranked strictly below `b` are precisely
the bottom `C.card - k` elements `{c ∈ C | π c < C.card - k}`. -/
theorem lt_below_iff_of_mem_splitRankingSet {C : Finset A} {π : Ranking C}
    {k : Fin (C.card + 1)} {a b : A} {ξ : Ranking A} (hξ : ξ ∈ splitRankingSet C π k a b)
    (x : A) :
    ξ x < ξ b ↔ ∃ hx : x ∈ C, (π ⟨x, hx⟩ : ℕ) < C.card - (k : ℕ) := by
  rcases mem_splitRankingSet.mp hξ with ⟨_, _, hba, hmid, hsplit, _⟩
  constructor
  · intro hxb
    by_cases hx : x ∈ C
    · refine ⟨hx, ?_⟩
      by_contra hge
      have hax := (hsplit ⟨x, hx⟩).1 (Nat.le_of_not_lt hge)
      exact lt_asymm hxb (hba.trans hax)
    · rcases eq_or_ne x a with rfl | hxa
      · exact False.elim (lt_asymm hxb hba)
      · rcases eq_or_ne x b with rfl | hxb'
        · exact False.elim (lt_irrefl _ hxb)
        · have hxmem : x ∈ (Finset.univ \ C) \ {a, b} := by simp [hx, hxa, hxb']
          exact False.elim (lt_asymm hxb (hmid x hxmem).1)
  · rintro ⟨hx, hlt⟩
    exact (hsplit ⟨x, hx⟩).2 hlt

/-- For `ξ ∈ splitRankingSet C π k a b`, an alternative lies in `C` if and only if it is ranked
strictly outside `[ξ b, ξ a]`. -/
theorem mem_iff_outside_of_mem_splitRankingSet {C : Finset A} {π : Ranking C}
    {k : Fin (C.card + 1)} {a b : A} {ξ : Ranking A} (hξ : ξ ∈ splitRankingSet C π k a b)
    (x : A) :
    ξ a < ξ x ∨ ξ x < ξ b ↔ x ∈ C := by
  rw [lt_above_iff_of_mem_splitRankingSet hξ, lt_below_iff_of_mem_splitRankingSet hξ]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    rcases le_or_gt (C.card - (k : ℕ)) (π ⟨x, hx⟩ : ℕ) with hge | hlt
    · exact Or.inl ⟨hx, hge⟩
    · exact Or.inr ⟨hx, hlt⟩

/-- Split ranking cells `splitRankingSet C π k a b` are pairwise disjoint across distinct dependent
triples `⟨C, π, k⟩`. -/
theorem disjoint_splitRankingSet_of_ne
    {t₁ t₂ : (C : Finset A) × Ranking C × Fin (C.card + 1)} (hne : t₁ ≠ t₂) (a b : A) :
    Disjoint (splitRankingSet t₁.1 t₁.2.1 t₁.2.2 a b)
      (splitRankingSet t₂.1 t₂.2.1 t₂.2.2 a b) := by
  rcases t₁ with ⟨C₁, π₁, k₁⟩
  rcases t₂ with ⟨C₂, π₂, k₂⟩
  dsimp only at hne ⊢
  rw [Finset.disjoint_left]
  intro ξ h₁ h₂
  have hC : C₁ = C₂ := by
    ext x
    rw [← mem_iff_outside_of_mem_splitRankingSet h₁, mem_iff_outside_of_mem_splitRankingSet h₂]
  subst hC
  have hπ : π₁ = π₂ := by
    rw [← restrict_eq_of_mem_splitRankingSet h₁, restrict_eq_of_mem_splitRankingSet h₂]
  subst hπ
  have hk : k₁ = k₂ := by
    have hlow : ∀ k : Fin (C₁.card + 1), ξ ∈ splitRankingSet C₁ π₁ k a b →
        ((Finset.univ : Finset C₁).filter fun c : C₁ ↦ ξ c.1 < ξ b).card =
          C₁.card - (k : ℕ) := by
      intro k hkmem
      have hset : ((Finset.univ : Finset C₁).filter fun c : C₁ ↦ ξ c.1 < ξ b) =
          (Finset.univ : Finset C₁).filter fun c : C₁ ↦ (π₁ c : ℕ) < C₁.card - (k : ℕ) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [lt_below_iff_of_mem_splitRankingSet hkmem]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨c.2, h⟩⟩
      rw [hset]
      have hle : C₁.card - (k : ℕ) ≤ Fintype.card C₁ := by
        rw [Fintype.card_coe]
        exact Nat.sub_le _ _
      let emb : Fin (C₁.card - (k : ℕ)) ↪ C₁ :=
        ⟨fun i ↦ π₁.toEquiv.symm ⟨i, Nat.lt_of_lt_of_le i.isLt hle⟩,
          fun i₁ i₂ h ↦ Fin.ext (Fin.mk.inj (π₁.toEquiv.symm.injective h))⟩
      have himg : ((Finset.univ : Finset C₁).filter
            fun c : C₁ ↦ (π₁ c : ℕ) < C₁.card - (k : ℕ)) = Finset.univ.map emb := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hc
          refine ⟨⟨π₁ c, hc⟩, ?_⟩
          dsimp only [emb]
          exact π₁.toEquiv.symm_apply_apply c
        · rintro ⟨i, rfl⟩
          change (π₁.toEquiv (π₁.toEquiv.symm ⟨i, Nat.lt_of_lt_of_le i.isLt hle⟩) : ℕ) <
            C₁.card - (k : ℕ)
          rw [Equiv.apply_symm_apply]
          exact i.isLt
      rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hsub_eq : C₁.card - (k₁ : ℕ) = C₁.card - (k₂ : ℕ) :=
      (hlow k₁ h₁).symm.trans (hlow k₂ h₂)
    have hk₁ : (k₁ : ℕ) ≤ C₁.card := Nat.le_of_lt_succ k₁.isLt
    have hk₂ : (k₂ : ℕ) ≤ C₁.card := Nat.le_of_lt_succ k₂.isLt
    exact Fin.ext (by omega)
  exact hne (by simp [hk])

/-- Global pairwise disjointness of `splitRankingSet` across all triples `⟨C, π, k⟩`. -/
theorem pairwiseDisjoint_splitRankingSet (a b : A) :
    (Set.univ : Set ((C : Finset A) × Ranking C × Fin (C.card + 1))).PairwiseDisjoint
      fun t ↦ splitRankingSet t.1 t.2.1 t.2.2 a b :=
  fun _ _ _ _ hne ↦ disjoint_splitRankingSet_of_ne hne a b

/-- The outer best-worst ranking set for `B : Finset A` and `a, b : A`, defined as the union of
`splitRankingSet B π k a b` over all rankings `π : Ranking B` and split points
`k : Fin (B.card + 1)`. -/
noncomputable def outerBestWorstRankingSet (B : Finset A) (a b : A) : Finset (Ranking A) :=
  Finset.univ.biUnion fun π : Ranking B ↦
    Finset.univ.biUnion fun k : Fin (B.card + 1) ↦ splitRankingSet B π k a b

/-- Unfolding identity for `outerBestWorstRankingSet`. -/
theorem outerBestWorstRankingSet_def (B : Finset A) (a b : A) :
    outerBestWorstRankingSet B a b =
      Finset.univ.biUnion fun π : Ranking B ↦
        Finset.univ.biUnion fun k : Fin (B.card + 1) ↦ splitRankingSet B π k a b :=
  rfl

@[simp, grind =]
theorem mem_outerBestWorstRankingSet {B : Finset A} {a b : A} {ξ : Ranking A} :
    ξ ∈ outerBestWorstRankingSet B a b ↔
      a ∈ Finset.univ \ B ∧ b ∈ Finset.univ \ B ∧ ξ b < ξ a ∧
        (∀ c ∈ (Finset.univ \ B) \ {a, b}, ξ b < ξ c ∧ ξ c < ξ a) ∧
        (∀ d ∈ B, ξ a < ξ d ∨ ξ d < ξ b) := by
  rw [outerBestWorstRankingSet_def]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨π, k, hξ⟩
    rcases mem_splitRankingSet.mp hξ with ⟨ha, hb, hba, hmid, _, _⟩
    refine ⟨ha, hb, hba, hmid, fun d hd ↦ ?_⟩
    exact (mem_iff_outside_of_mem_splitRankingSet hξ d).mpr hd
  · rintro ⟨ha, hb, hba, hmid, hout⟩
    let π : Ranking B := ξ.restrict B
    let L : Finset (Fin (Fintype.card B)) :=
      Finset.univ.filter fun i ↦ ξ (π.toEquiv.symm i) < ξ b
    have hL_le : L.card ≤ B.card := by
      simpa [Fintype.card_coe] using L.card_le_univ
    have hdown : ∀ i ∈ L, ∀ j : Fin (Fintype.card B), j < i → j ∈ L := by
      intro i hi j hji
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hjlt : ξ (π.toEquiv.symm j) < ξ (π.toEquiv.symm i) := by
        rw [← Ranking.restrict_lt_iff ξ B]
        change π (π.toEquiv.symm j) < π (π.toEquiv.symm i)
        simpa using hji
      exact hjlt.trans hi
    have hL_iff : ∀ c : B, ξ c < ξ b ↔ (π c : ℕ) < L.card := by
      intro c
      have := mem_finset_fin_iff_lt_card hdown (π c)
      simpa [L] using this
    refine ⟨π, ⟨B.card - L.card, by omega⟩, mem_splitRankingSet.mpr ?_⟩
    have hsub : B.card - (B.card - L.card) = L.card := by omega
    refine ⟨ha, hb, hba, hmid, fun c ↦ ⟨fun hge ↦ ?_, fun hlt ↦ ?_⟩, fun c₁ c₂ hc ↦ ?_⟩
    · simp only [hsub] at hge
      rcases hout c c.2 with hax | hcb
      · exact hax
      · exact False.elim (Nat.not_lt.mpr hge ((hL_iff c).mp hcb))
    · simp only [hsub] at hlt
      exact (hL_iff c).mpr hlt
    · exact (Ranking.restrict_le_iff ξ B).mp hc

/-! ### Disjoint decomposition over subsets and the four-alternative example -/

/-- Outer best-worst ranking sets for distinct excluded subsets are disjoint. -/
theorem disjoint_outerBestWorstRankingSet_of_ne {C₁ C₂ : Finset A} (hne : C₁ ≠ C₂) (a b : A) :
    Disjoint (outerBestWorstRankingSet C₁ a b) (outerBestWorstRankingSet C₂ a b) := by
  rw [Finset.disjoint_left]
  intro ξ h₁ h₂
  rw [outerBestWorstRankingSet_def] at h₁ h₂
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at h₁ h₂
  rcases h₁ with ⟨π₁, k₁, hξ₁⟩
  rcases h₂ with ⟨π₂, k₂, hξ₂⟩
  exact Finset.disjoint_left.mp
    (disjoint_splitRankingSet_of_ne (t₁ := ⟨C₁, π₁, k₁⟩) (t₂ := ⟨C₂, π₂, k₂⟩)
      (fun h ↦ hne (congrArg Sigma.fst h)) a b) hξ₁ hξ₂

/-- Pairwise disjointness of `outerBestWorstRankingSet C a b` across `C ∈ B.powerset`. -/
theorem pairwiseDisjoint_outerBestWorstRankingSet (B : Finset A) (a b : A) :
    (B.powerset : Set (Finset A)).PairwiseDisjoint fun C ↦ outerBestWorstRankingSet C a b :=
  fun _ _ _ _ hne ↦ disjoint_outerBestWorstRankingSet_of_ne hne a b

/-- Partition of `bestWorstRankingSet (Finset.univ \ B) a b` into outer best-worst cells
`outerBestWorstRankingSet C a b` indexed by subsets `C ∈ B.powerset`. -/
theorem bestWorstRankingSet_sdiff_eq_biUnion_outerBestWorstRankingSet {B : Finset A} {a b : A}
    (ha : a ∈ Finset.univ \ B) (hb : b ∈ Finset.univ \ B) (hab : a ≠ b) :
    bestWorstRankingSet (Finset.univ \ B) a b =
      B.powerset.biUnion fun C ↦ outerBestWorstRankingSet C a b := by
  ext ξ
  simp only [mem_bestWorstRankingSet, Finset.mem_biUnion, Finset.mem_powerset,
    mem_outerBestWorstRankingSet]
  constructor
  · rintro ⟨_, _, hord⟩
    have hba : ξ b < ξ a :=
      lt_of_le_of_ne (hord a ha).1 fun h ↦ hab (ξ.injective h.symm)
    let C : Finset A := B.filter fun x ↦ ξ a < ξ x ∨ ξ x < ξ b
    have hCB : C ⊆ B := Finset.filter_subset _ _
    have haC : a ∈ Finset.univ \ C :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun ha' ↦ (Finset.mem_sdiff.mp ha).2 (hCB ha')⟩
    have hbC : b ∈ Finset.univ \ C :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun hb' ↦ (Finset.mem_sdiff.mp hb).2 (hCB hb')⟩
    refine ⟨C, hCB, haC, hbC, hba, ?_, fun d hd ↦ (Finset.mem_filter.mp hd).2⟩
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxC, hxab⟩
    have hxa : x ≠ a := fun h ↦ hxab (by simp [h])
    have hxb : x ≠ b := fun h ↦ hxab (by simp [h])
    by_cases hxB : x ∈ B
    · have hnotC : x ∉ C := (Finset.mem_sdiff.mp hxC).2
      have hnot_out : ¬ (ξ a < ξ x ∨ ξ x < ξ b) := fun hout ↦
        hnotC (Finset.mem_filter.mpr ⟨hxB, hout⟩)
      push Not at hnot_out
      exact ⟨lt_of_le_of_ne hnot_out.2 (ξ.injective.ne hxb.symm),
        lt_of_le_of_ne hnot_out.1 (ξ.injective.ne hxa)⟩
    · have hx_sdiff : x ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxB⟩
      exact ⟨lt_of_le_of_ne (hord x hx_sdiff).1 (ξ.injective.ne hxb.symm),
        lt_of_le_of_ne (hord x hx_sdiff).2 (ξ.injective.ne hxa)⟩
  · rintro ⟨C, hCB, _, _, hba, hmid, _⟩
    refine ⟨ha, hb, fun c hc ↦ ?_⟩
    rcases eq_or_ne c a with rfl | hca
    · exact ⟨hba.le, le_rfl⟩
    · rcases eq_or_ne c b with rfl | hcb
      · exact ⟨le_rfl, hba.le⟩
      · have hcC : c ∈ (Finset.univ \ C) \ {a, b} := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, ?_⟩, ?_⟩
          · exact fun h ↦ (Finset.mem_sdiff.mp hc).2 (hCB h)
          · simp [hca, hcb]
        exact ⟨(hmid c hcC).1.le, (hmid c hcC).2.le⟩

/-- Partition of `bestWorstRankingSet (Finset.univ \ B) a b` into fine split ranking cells
`splitRankingSet C π k a b` over all `C ∈ B.powerset`, `π : Ranking C`, and
`k : Fin (C.card + 1)`. -/
theorem bestWorstRankingSet_sdiff_eq_biUnion_splitRankingSet {B : Finset A} {a b : A}
    (ha : a ∈ Finset.univ \ B) (hb : b ∈ Finset.univ \ B) (hab : a ≠ b) :
    bestWorstRankingSet (Finset.univ \ B) a b =
      B.powerset.biUnion fun C ↦
        Finset.univ.biUnion fun π : Ranking C ↦
          Finset.univ.biUnion fun k : Fin (C.card + 1) ↦ splitRankingSet C π k a b := by
  exact bestWorstRankingSet_sdiff_eq_biUnion_outerBestWorstRankingSet ha hb hab

/-! ### Exact cardinalities, counterexamples, and fixed-pair partition -/

/-- Whenever `a` and `b` are distinct elements of `Finset.univ \ C`, `Finset.univ \ C` has at
least two elements. -/
theorem two_le_card_sdiff {C : Finset A} {a b : A}
    (ha : a ∈ Finset.univ \ C) (hb : b ∈ Finset.univ \ C) (hab : a ≠ b) :
    2 ≤ (Finset.univ \ C).card := by
  have hsub : ({a, b} : Finset A) ⊆ Finset.univ \ C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha
    · exact Finset.mem_singleton.mp hx' ▸ hb
  simpa [Finset.card_pair hab] using Finset.card_le_card hsub

/-- Two rankings in `splitRankingSet C π k a b` whose restrictions to `(Finset.univ \ C) \ {a, b}`
coincide are equal. -/
theorem eq_of_mem_splitRankingSet_of_restrict_eq {C : Finset A} {π : Ranking C}
    {k : Fin (C.card + 1)} {a b : A} {ξ ξ' : Ranking A}
    (hξ : ξ ∈ splitRankingSet C π k a b) (hξ' : ξ' ∈ splitRankingSet C π k a b)
    (hrest : ξ'.restrict ((Finset.univ \ C) \ {a, b}) = ξ.restrict ((Finset.univ \ C) \ {a, b})) :
    ξ' = ξ := by
  let M : Finset A := (Finset.univ \ C) \ {a, b}
  symm
  apply Ranking.eq_of_le_imp_le
  intro x y hxy
  rcases mem_splitRankingSet.mp hξ with ⟨_, _, hba, hmid, hsplit, _⟩
  rcases mem_splitRankingSet.mp hξ' with ⟨_, _, hba', hmid', hsplit', _⟩
  rcases eq_or_ne x y with rfl | hne
  · exact le_rfl
  have hxlt : ξ x < ξ y := lt_of_le_of_ne hxy (ξ.injective.ne hne)
  suffices ξ' x < ξ' y from this.le
  by_cases hxC : x ∈ C
  · rcases lt_or_ge (π ⟨x, hxC⟩ : ℕ) (C.card - (k : ℕ)) with hxs | hxs
    · have hxb' : ξ' x < ξ' b := (hsplit' ⟨x, hxC⟩).2 hxs
      by_cases hyC : y ∈ C
      · exact (lt_iff_lt_of_mem_splitRankingSet hξ' ⟨x, hxC⟩ ⟨y, hyC⟩).mpr
          ((lt_iff_lt_of_mem_splitRankingSet hξ ⟨x, hxC⟩ ⟨y, hyC⟩).mp hxlt)
      · rcases eq_or_ne y b with rfl | hyb
        · exact hxb'
        · rcases eq_or_ne y a with rfl | hya
          · exact hxb'.trans hba'
          · exact hxb'.trans (hmid' y (by simp [hyC, hya, hyb])).1
    · have hay : ξ a < ξ y := ((hsplit ⟨x, hxC⟩).1 hxs).trans hxlt
      rcases (lt_above_iff_of_mem_splitRankingSet hξ y).mp hay with ⟨hyC, _⟩
      exact (lt_iff_lt_of_mem_splitRankingSet hξ' ⟨x, hxC⟩ ⟨y, hyC⟩).mpr
        ((lt_iff_lt_of_mem_splitRankingSet hξ ⟨x, hxC⟩ ⟨y, hyC⟩).mp hxlt)
  · rcases eq_or_ne x b with rfl | hxb
    · by_cases hyC : y ∈ C
      · rcases lt_or_ge (π ⟨y, hyC⟩ : ℕ) (C.card - (k : ℕ)) with hys | hys
        · exact False.elim (lt_asymm hxlt ((hsplit ⟨y, hyC⟩).2 hys))
        · exact hba'.trans ((hsplit' ⟨y, hyC⟩).1 hys)
      · rcases eq_or_ne y a with rfl | hya
        · exact hba'
        · exact (hmid' y (by simp [hyC, hya, hne.symm])).1
    · rcases eq_or_ne x a with rfl | hxa
      · rcases (lt_above_iff_of_mem_splitRankingSet hξ y).mp hxlt with ⟨hyC, hys⟩
        exact (hsplit' ⟨y, hyC⟩).1 hys
      · have hxM : x ∈ M := by simp [M, hxC, hxa, hxb]
        by_cases hyC : y ∈ C
        · rcases lt_or_ge (π ⟨y, hyC⟩ : ℕ) (C.card - (k : ℕ)) with hys | hys
          · exact False.elim (lt_asymm ((hmid x hxM).1.trans hxlt) ((hsplit ⟨y, hyC⟩).2 hys))
          · exact (hmid' x hxM).2.trans ((hsplit' ⟨y, hyC⟩).1 hys)
        · rcases eq_or_ne y b with rfl | hyb
          · exact False.elim (lt_asymm hxlt (hmid x hxM).1)
          · rcases eq_or_ne y a with rfl | hya
            · exact (hmid' x hxM).2
            · have hyM : y ∈ M := by simp [M, hyC, hya, hyb]
              change ξ' (⟨x, hxM⟩ : M) < ξ' (⟨y, hyM⟩ : M)
              rw [← Ranking.restrict_lt_iff ξ' M, hrest, Ranking.restrict_lt_iff]
              exact hxlt

/-- Bijection between `splitRankingSet C π k a b` and strict rankings of the strictly intermediate
set `(Finset.univ \ C) \ {a, b}`. -/
noncomputable def splitRankingSetEquiv {C : Finset A} (π : Ranking C) (k : Fin (C.card + 1))
    {a b : A} (ha : a ∈ Finset.univ \ C) (hb : b ∈ Finset.univ \ C) (hab : a ≠ b) :
    {ξ // ξ ∈ splitRankingSet C π k a b} ≃ Ranking ↥((Finset.univ \ C) \ {a, b}) := by
  let M : Finset A := (Finset.univ \ C) \ {a, b}
  have hab_sub : ({a, b} : Finset A) ⊆ Finset.univ \ C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha
    · exact Finset.mem_singleton.mp hx' ▸ hb
  have hM_card : M.card + 2 = (Finset.univ \ C).card := by
    have hs : M.card = (Finset.univ \ C).card - ({a, b} : Finset A).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hab_sub]
    have h2 : ({a, b} : Finset A).card = 2 := Finset.card_pair hab
    have hle := two_le_card_sdiff ha hb hab
    omega
  have hA_card : C.card + M.card + 2 = Fintype.card A := by
    have hs : (Finset.univ \ C).card = Fintype.card A - C.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ C), Finset.card_univ]
    have hle : C.card ≤ Fintype.card A := C.card_le_univ
    omega
  have hk_le : (k : ℕ) ≤ C.card := Nat.le_of_lt_succ k.isLt
  have haC : a ∉ C := (Finset.mem_sdiff.mp ha).2
  have hbC : b ∉ C := (Finset.mem_sdiff.mp hb).2
  let buildNat (τ : Ranking M) (x : A) : ℕ :=
    if hxC : x ∈ C then
      if (π ⟨x, hxC⟩ : ℕ) < C.card - (k : ℕ) then (π ⟨x, hxC⟩ : ℕ)
      else (π ⟨x, hxC⟩ : ℕ) + M.card + 2
    else if hxb : x = b then C.card - (k : ℕ)
    else if hxa : x = a then C.card - (k : ℕ) + 1 + M.card
    else C.card - (k : ℕ) + 1 + (τ ⟨x, by simp [M, hxC, hxa, hxb]⟩ : ℕ)
  have buildNat_lt (τ : Ranking M) (x : A) : buildNat τ x < Fintype.card A := by
    dsimp only [buildNat]
    split_ifs with hxC hlt hxb hxa
    · omega
    · have : (π ⟨x, hxC⟩ : ℕ) < C.card := by simpa using (π ⟨x, hxC⟩).isLt
      omega
    · omega
    · omega
    · have : (τ ⟨x, by simp [M, hxC, hxa, hxb]⟩ : ℕ) < M.card := by
        simpa using (τ ⟨x, by simp [M, hxC, hxa, hxb]⟩).isLt
      omega
  let buildFun (τ : Ranking M) (x : A) : Fin (Fintype.card A) := ⟨buildNat τ x, buildNat_lt τ x⟩
  have not_eq_mem_notMem (τ : Ranking M) {u v : A} (hu : u ∈ C) (hv : v ∉ C)
      (heq : buildNat τ u = buildNat τ v) : False := by
    have huc : (π ⟨u, hu⟩ : ℕ) < C.card := by simpa using (π ⟨u, hu⟩).isLt
    simp only [buildNat, hu, hv, ↓reduceDIte] at heq
    split_ifs at heq with h₁ hvb hva hvb hva
    · omega
    · omega
    · have : (τ ⟨v, by simp [M, hv, hva, hvb]⟩ : ℕ) < M.card := by
        simpa using (τ ⟨v, by simp [M, hv, hva, hvb]⟩).isLt
      omega
    · omega
    · omega
    · have : (τ ⟨v, by simp [M, hv, hva, hvb]⟩ : ℕ) < M.card := by
        simpa using (τ ⟨v, by simp [M, hv, hva, hvb]⟩).isLt
      omega
  have buildInj (τ : Ranking M) : Function.Injective (buildFun τ) := by
    intro x y hxy
    have hval : buildNat τ x = buildNat τ y := congrArg Fin.val hxy
    by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C
    · have hxc : (π ⟨x, hxC⟩ : ℕ) < C.card := by simpa using (π ⟨x, hxC⟩).isLt
      have hyc : (π ⟨y, hyC⟩ : ℕ) < C.card := by simpa using (π ⟨y, hyC⟩).isLt
      simp only [buildNat, hxC, hyC, ↓reduceDIte] at hval
      split_ifs at hval
      · exact congrArg Subtype.val (π.injective (Fin.ext hval))
      · omega
      · omega
      · have hπeq : (π ⟨x, hxC⟩ : ℕ) = (π ⟨y, hyC⟩ : ℕ) := by omega
        exact congrArg Subtype.val (π.injective (Fin.ext hπeq))
    · exact False.elim (not_eq_mem_notMem τ hxC hyC hval)
    · exact False.elim (not_eq_mem_notMem τ hyC hxC hval.symm)
    · simp only [buildNat, hxC, hyC, ↓reduceDIte] at hval
      split_ifs at hval with hxb hyb hya hxa hyb hya hyb hya
      · exact hxb.trans hyb.symm
      · omega
      · omega
      · omega
      · exact hxa.trans hya.symm
      · have : (τ ⟨y, by simp [M, hyC, hya, hyb]⟩ : ℕ) < M.card := by
          simpa using (τ ⟨y, by simp [M, hyC, hya, hyb]⟩).isLt
        omega
      · omega
      · have : (τ ⟨x, by simp [M, hxC, hxa, hxb]⟩ : ℕ) < M.card := by
          simpa using (τ ⟨x, by simp [M, hxC, hxa, hxb]⟩).isLt
        omega
      · have hτeq : (τ ⟨x, by simp [M, hxC, hxa, hxb]⟩ : ℕ) =
            (τ ⟨y, by simp [M, hyC, hya, hyb]⟩ : ℕ) := by omega
        exact congrArg Subtype.val (τ.injective (Fin.ext hτeq))
  let build (τ : Ranking M) : {ξ // ξ ∈ splitRankingSet C π k a b} := by
    let ξ : Ranking A := ⟨Equiv.ofBijective (buildFun τ)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨buildInj τ, by simp⟩)⟩
    refine ⟨ξ, mem_splitRankingSet.mpr ⟨ha, hb, ?_, ?_, ?_, ?_⟩⟩
    · change buildNat τ b < buildNat τ a
      simp only [buildNat, hbC, haC, hab, ↓reduceDIte]
      omega
    · intro x hxM
      rcases Finset.mem_sdiff.mp hxM with ⟨hxC', hxab⟩
      have hxC : x ∉ C := (Finset.mem_sdiff.mp hxC').2
      have hxa : x ≠ a := fun h ↦ hxab (by simp [h])
      have hxb : x ≠ b := fun h ↦ hxab (by simp [h])
      change buildNat τ b < buildNat τ x ∧ buildNat τ x < buildNat τ a
      simp only [buildNat, hbC, haC, hxC, hab, hxb, hxa, ↓reduceDIte]
      have : (τ ⟨x, hxM⟩ : ℕ) < M.card := by simpa using (τ ⟨x, hxM⟩).isLt
      omega
    · intro c
      change (C.card - (k : ℕ) ≤ (π c : ℕ) → buildNat τ a < buildNat τ c) ∧
        ((π c : ℕ) < C.card - (k : ℕ) → buildNat τ c < buildNat τ b)
      have hc_eq : (⟨(c : A), c.2⟩ : C) = c := Subtype.ext rfl
      simp only [buildNat, haC, hbC, hab, c.2, ↓reduceDIte, hc_eq]
      refine ⟨fun hge ↦ ?_, fun hlt ↦ by simp only [hlt, ↓reduceIte]⟩
      have hnot : ¬ (π c : ℕ) < C.card - (k : ℕ) := Nat.not_lt.mpr hge
      simp only [hnot, ↓reduceIte]
      omega
    · intro c₁ c₂ hc
      change buildNat τ c₁ ≤ buildNat τ c₂
      have hcval : (π c₁ : ℕ) ≤ (π c₂ : ℕ) := Fin.le_iff_val_le_val.mp hc
      have hc₁_eq : (⟨(c₁ : A), c₁.2⟩ : C) = c₁ := Subtype.ext rfl
      have hc₂_eq : (⟨(c₂ : A), c₂.2⟩ : C) = c₂ := Subtype.ext rfl
      simp only [buildNat, c₁.2, c₂.2, ↓reduceDIte, hc₁_eq, hc₂_eq]
      split_ifs <;> omega
  have build_restrict (τ : Ranking M) : (build τ).1.restrict M = τ := by
    symm
    apply Ranking.eq_of_le_imp_le
    intro m₁ m₂ hm
    rw [Ranking.restrict_le_iff]
    have hm₁C : (m₁ : A) ∉ C := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp m₁.2).1).2
    have hm₁a : (m₁ : A) ≠ a := fun h ↦ (Finset.mem_sdiff.mp m₁.2).2 (by simp [h])
    have hm₁b : (m₁ : A) ≠ b := fun h ↦ (Finset.mem_sdiff.mp m₁.2).2 (by simp [h])
    have hm₂C : (m₂ : A) ∉ C := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp m₂.2).1).2
    have hm₂a : (m₂ : A) ≠ a := fun h ↦ (Finset.mem_sdiff.mp m₂.2).2 (by simp [h])
    have hm₂b : (m₂ : A) ≠ b := fun h ↦ (Finset.mem_sdiff.mp m₂.2).2 (by simp [h])
    change buildNat τ m₁ ≤ buildNat τ m₂
    have hmval : (τ m₁ : ℕ) ≤ (τ m₂ : ℕ) := Fin.le_iff_val_le_val.mp hm
    have hm₁_eq : (⟨(m₁ : A), m₁.2⟩ : M) = m₁ := Subtype.ext rfl
    have hm₂_eq : (⟨(m₂ : A), m₂.2⟩ : M) = m₂ := Subtype.ext rfl
    simp only [buildNat, hm₁C, hm₁b, hm₁a, hm₂C, hm₂b, hm₂a, ↓reduceDIte, hm₁_eq, hm₂_eq]
    omega
  exact
    { toFun := fun ξ ↦ ξ.1.restrict M
      invFun := build
      left_inv := fun ⟨ξ, hξ⟩ ↦ Subtype.ext
        (eq_of_mem_splitRankingSet_of_restrict_eq hξ (build (ξ.restrict M)).2
          (build_restrict (ξ.restrict M)))
      right_inv := build_restrict }

/-- Each split ranking cell `splitRankingSet C π k a b` with distinct `a, b ∈ Finset.univ \ C`
has cardinality `((Finset.univ \ C).card - 2)!`. -/
theorem card_splitRankingSet {C : Finset A} (π : Ranking C) (k : Fin (C.card + 1)) {a b : A}
    (ha : a ∈ Finset.univ \ C) (hb : b ∈ Finset.univ \ C) (hab : a ≠ b) :
    (splitRankingSet C π k a b).card = ((Finset.univ \ C).card - 2).factorial := by
  have hcard : (splitRankingSet C π k a b).card =
      Fintype.card {ξ // ξ ∈ splitRankingSet C π k a b} :=
    (Fintype.card_coe _).symm
  rw [hcard, Fintype.card_congr (splitRankingSetEquiv π k ha hb hab), card_ranking,
    Fintype.card_coe]
  have hab_sub : ({a, b} : Finset A) ⊆ Finset.univ \ C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha
    · exact Finset.mem_singleton.mp hx' ▸ hb
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hab_sub, Finset.card_pair hab]

/-- The outer best-worst ranking set `outerBestWorstRankingSet B a b` for distinct
`a, b ∈ Finset.univ \ B` has cardinality `(|B| + 1)! * (|A \ B| - 2)!`. -/
theorem card_outerBestWorstRankingSet {B : Finset A} {a b : A}
    (ha : a ∈ Finset.univ \ B) (hb : b ∈ Finset.univ \ B) (hab : a ≠ b) :
    (outerBestWorstRankingSet B a b).card =
      (B.card + 1).factorial * ((Finset.univ \ B).card - 2).factorial := by
  have heq : outerBestWorstRankingSet B a b =
      (Finset.univ : Finset (Ranking B × Fin (B.card + 1))).biUnion
        fun p ↦ splitRankingSet B p.1 p.2 a b := by
    ext ξ
    simp [outerBestWorstRankingSet_def, Prod.exists]
  rw [heq, Finset.card_biUnion]
  · simp only [card_splitRankingSet _ _ ha hb hab, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_prod, card_ranking, Fintype.card_coe, Fintype.card_fin]
    rw [Nat.factorial_succ, mul_comm (B.card + 1) B.card.factorial]
  · intro p₁ _ p₂ _ hne
    exact disjoint_splitRankingSet_of_ne (t₁ := ⟨B, p₁⟩) (t₂ := ⟨B, p₂⟩)
      (fun h ↦ hne (eq_of_heq (Sigma.mk.inj h).2)) a b

/-- Every outer best-worst ranking set with distinct `a, b ∈ Finset.univ \ B` is nonempty. -/
theorem card_outerBestWorstRankingSet_pos {B : Finset A} {a b : A}
    (ha : a ∈ Finset.univ \ B) (hb : b ∈ Finset.univ \ B) (hab : a ≠ b) :
    0 < (outerBestWorstRankingSet B a b).card := by
  rw [card_outerBestWorstRankingSet ha hb hab]
  exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

end SplitCells

section ExactCard

/-- For any subset `D : Finset A` and distinct `a, b ∈ D`, the best-worst ranking set
`bestWorstRankingSet D a b` satisfies
`(bestWorstRankingSet D a b).card * (D.card * (D.card - 1)) = (Fintype.card A).factorial`. -/
theorem card_bestWorstRankingSet_mul {A : Type*} [Fintype A] {D : Finset A} {a b : A}
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) :
    (bestWorstRankingSet D a b).card * (D.card * (D.card - 1)) = (Fintype.card A).factorial := by
  classical
  have hperm_eq : ∀ {σ : Equiv.Perm A}, (∀ z, σ z ∈ D ↔ z ∈ D) →
      (bestWorstRankingSet D a b).card = (bestWorstRankingSet D (σ a) (σ b)).card := by
    intro σ hσD
    refine Finset.card_bij (fun π _ ↦ π.permCongr σ) ?_ ?_ ?_
    · intro π hπ
      rcases mem_bestWorstRankingSet.mp hπ with ⟨_, _, hord⟩
      refine mem_bestWorstRankingSet.mpr ⟨(hσD a).mpr ha, (hσD b).mpr hb, fun c hc ↦ ?_⟩
      have hc' : σ.symm c ∈ D := by
        rw [← hσD, Equiv.apply_symm_apply]
        exact hc
      simpa using hord (σ.symm c) hc'
    · intro π₁ _ π₂ _ h
      apply Ranking.ext
      apply Equiv.ext
      intro x
      have hx := congrArg (fun ρ : Ranking A ↦ ρ (σ x)) h
      simpa using hx
    · intro ρ hρ
      refine ⟨ρ.permCongr σ.symm, ?_, ?_⟩
      · rcases mem_bestWorstRankingSet.mp hρ with ⟨_, _, hord⟩
        refine mem_bestWorstRankingSet.mpr ⟨ha, hb, fun c hc ↦ ?_⟩
        simpa using hord (σ c) ((hσD c).mpr hc)
      · apply Ranking.ext
        apply Equiv.ext
        intro x
        simp [Ranking.permCongr]
  have hswap_mem : ∀ {u v : A}, u ∈ D → v ∈ D → ∀ z, Equiv.swap u v z ∈ D ↔ z ∈ D := by
    intro u v hu hv z
    by_cases hzu : z = u
    · subst hzu; simp [hu, hv]
    · by_cases hzv : z = v
      · subst hzv; simp [hu, hv]
      · rw [Equiv.swap_apply_of_ne_of_ne hzu hzv]
  have heq_card : ∀ p ∈ D.offDiag,
      (bestWorstRankingSet D p.1 p.2).card = (bestWorstRankingSet D a b).card := by
    rintro ⟨x, y⟩ hp
    rcases Finset.mem_offDiag.mp hp with ⟨hx, hy, hxy⟩
    let σ₁ : Equiv.Perm A := Equiv.swap a x
    have hσ₁D : ∀ z, σ₁ z ∈ D ↔ z ∈ D := hswap_mem ha hx
    let b' : A := σ₁ b
    have hb'D : b' ∈ D := (hσ₁D b).mpr hb
    have hb'x : b' ≠ x := by
      have : σ₁ b ≠ σ₁ a := σ₁.injective.ne hab.symm
      simpa [σ₁] using this
    let σ₂ : Equiv.Perm A := Equiv.swap b' y
    have hσ₂D : ∀ z, σ₂ z ∈ D ↔ z ∈ D := hswap_mem hb'D hy
    let σ : Equiv.Perm A := σ₁.trans σ₂
    have hσD : ∀ z, σ z ∈ D ↔ z ∈ D := fun z ↦ (hσ₂D (σ₁ z)).trans (hσ₁D z)
    have hσa : σ a = x := by
      change σ₂ (σ₁ a) = x
      have h₁ : σ₁ a = x := Equiv.swap_apply_left a x
      rw [h₁, Equiv.swap_apply_of_ne_of_ne hb'x.symm hxy]
    have hσb : σ b = y := by
      change σ₂ b' = y
      exact Equiv.swap_apply_left b' y
    rw [hperm_eq hσD, hσa, hσb]
  have huniv : (Finset.univ : Finset (Ranking A)) =
      D.offDiag.biUnion fun p ↦ bestWorstRankingSet D p.1 p.2 := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_offDiag, true_iff, Prod.exists]
    obtain ⟨x, hxD, hxmax⟩ := Finset.exists_max_image D π ⟨a, ha⟩
    obtain ⟨y, hyD, hymin⟩ := Finset.exists_min_image D π ⟨b, hb⟩
    have hxy : x ≠ y := by
      intro heq
      subst heq
      have hxa : x = a := π.injective (le_antisymm (hymin a ha) (hxmax a ha))
      have hxb : x = b := π.injective (le_antisymm (hymin b hb) (hxmax b hb))
      exact hab (hxa.symm.trans hxb)
    exact ⟨x, y, ⟨hxD, hyD, hxy⟩, mem_bestWorstRankingSet.mpr ⟨hxD, hyD, fun c hc ↦
      ⟨hymin c hc, hxmax c hc⟩⟩⟩
  have hfact : (Fintype.card A).factorial = (Finset.univ : Finset (Ranking A)).card := by
    rw [Finset.card_univ, card_ranking]
  rw [hfact, huniv, Finset.card_biUnion
    (fun _ _ _ _ hne ↦ disjoint_bestWorstRankingSet_of_ne hne),
    Finset.sum_congr rfl heq_card, Finset.sum_const, smul_eq_mul, Finset.offDiag_card,
    Nat.mul_sub_left_distrib, mul_one, mul_comm]

end ExactCard

section SdiffAndExamples

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Cardinality of `bestWorstRankingSet (Finset.univ \ B) a b` expanded over `C ∈ B.powerset` as
`∑ C ∈ B.powerset, (|C| + 1)! * (|A \ C| - 2)!`. -/
theorem card_bestWorstRankingSet_sdiff_eq_sum {B : Finset A} {a b : A}
    (ha : a ∈ Finset.univ \ B) (hb : b ∈ Finset.univ \ B) (hab : a ≠ b) :
    (bestWorstRankingSet (Finset.univ \ B) a b).card =
      ∑ C ∈ B.powerset, (C.card + 1).factorial * ((Finset.univ \ C).card - 2).factorial := by
  rw [bestWorstRankingSet_sdiff_eq_biUnion_outerBestWorstRankingSet ha hb hab,
    Finset.card_biUnion (pairwiseDisjoint_outerBestWorstRankingSet B a b)]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hCB : C ⊆ B := Finset.mem_powerset.mp hC
  have haC : a ∈ Finset.univ \ C :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun h ↦ (Finset.mem_sdiff.mp ha).2 (hCB h)⟩
  have hbC : b ∈ Finset.univ \ C :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun h ↦ (Finset.mem_sdiff.mp hb).2 (hCB h)⟩
  exact card_outerBestWorstRankingSet haC hbC hab

/-- For distinct `a, b ∈ Finset.univ \ B`, the cardinality of
`bestWorstRankingSet (Finset.univ \ B) a b` equals `(|B| + 1)! * (|A \ B| - 2)!` if and only if
`B = ∅`. -/
theorem card_bestWorstRankingSet_eq_outer_iff {B : Finset A} {a b : A}
    (ha : a ∈ Finset.univ \ B) (hb : b ∈ Finset.univ \ B) (hab : a ≠ b) :
    (bestWorstRankingSet (Finset.univ \ B) a b).card =
      (B.card + 1).factorial * ((Finset.univ \ B).card - 2).factorial ↔ B = ∅ := by
  constructor
  · intro heq
    rw [card_bestWorstRankingSet_sdiff_eq_sum ha hb hab,
      ← Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr fun _ h ↦ h)] at heq
    have hzero : ∑ C ∈ B.powerset.erase B,
        (C.card + 1).factorial * ((Finset.univ \ C).card - 2).factorial = 0 := by omega
    by_contra hne
    have hempty : (∅ : Finset A) ∈ B.powerset.erase B :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.empty_mem_powerset B⟩
    have hterm := (Finset.sum_eq_zero_iff.mp hzero) ∅ hempty
    have hpos : 0 < ((∅ : Finset A).card + 1).factorial *
        ((Finset.univ \ (∅ : Finset A)).card - 2).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    omega
  · rintro rfl
    rw [card_bestWorstRankingSet_sdiff_eq_sum ha hb hab, Finset.powerset_empty,
      Finset.sum_singleton]

/-- On `Fin 4`, the empty-subset split cell `splitRankingSet ∅ π₀ 0 0 1` has cardinality `2`. -/
theorem card_splitRankingSet_fin4_empty (π₀ : Ranking (∅ : Finset (Fin 4))) :
    (splitRankingSet ∅ π₀ 0 (0 : Fin 4) 1).card = 2 := by
  rw [card_splitRankingSet π₀ 0 (by decide) (by decide) (by decide)]
  decide

/-- On `Fin 4`, every split cell `splitRankingSet C π k 0 1` for a nonempty subset
`C ⊆ {2, 3}` is a singleton (`card = 1`). -/
theorem card_splitRankingSet_fin4_nonempty {C : Finset (Fin 4)} (hC : C ⊆ {2, 3})
    (hne : C.Nonempty) (π : Ranking C) (k : Fin (C.card + 1)) :
    (splitRankingSet C π k (0 : Fin 4) 1).card = 1 := by
  have ha : (0 : Fin 4) ∈ Finset.univ \ C :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by have := hC h; revert this; decide⟩
  have hb : (1 : Fin 4) ∈ Finset.univ \ C :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by have := hC h; revert this; decide⟩
  rw [card_splitRankingSet π k ha hb (by decide)]
  have hpos : 1 ≤ C.card := Finset.card_pos.mpr hne
  have hsdiff : (Finset.univ \ C).card = 4 - C.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ C)]
    rfl
  rw [hsdiff]
  have hle : 4 - C.card - 2 ≤ 1 := by omega
  match 4 - C.card - 2, hle with
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, h => exact absurd h (by omega)

/-- On `Fin 4` with `B = {2, 3}`, there are `11` split-cell parameter triples `⟨C, π, k⟩` across
`C ∈ ({2, 3} : Finset (Fin 4)).powerset`. -/
theorem card_splitCells_fin4_pair :
    ((({2, 3} : Finset (Fin 4)).powerset.sigma
      fun C ↦ (Finset.univ : Finset (Ranking C × Fin (C.card + 1))))).card = 11 := by
  simp only [Finset.card_sigma, Finset.card_univ, Fintype.card_prod, card_ranking,
    Fintype.card_coe, Fintype.card_fin]
  decide

/-- On `Fin 4` with `B = {2, 3}`, `bestWorstRankingSet (Finset.univ \ {2, 3}) 0 1` contains `12`
rankings. -/
theorem card_bestWorstRankingSet_fin4_pair :
    (bestWorstRankingSet (Finset.univ \ ({2, 3} : Finset (Fin 4))) (0 : Fin 4) 1).card = 12 := by
  have hmul := card_bestWorstRankingSet_mul
    (D := Finset.univ \ ({2, 3} : Finset (Fin 4))) (a := 0) (b := 1)
    (by decide) (by decide) (by decide)
  have hD : (Finset.univ \ ({2, 3} : Finset (Fin 4))).card = 2 := by decide
  rw [hD, Fintype.card_fin] at hmul
  norm_num [Nat.factorial] at hmul
  omega

/-- Counterexample on `Fin 4` (`B = {2}`, `a = 0`, `b = 1`) showing that
`(bestWorstRankingSet (Finset.univ \ {2}) 0 1).card = 4`, whereas
`(|{2}| + 1)! * (|Finset.univ \ {2}| - 2)! = 2`. -/
theorem card_bestWorstRankingSet_fin4_singleton_ne :
    (bestWorstRankingSet (Finset.univ \ ({2} : Finset (Fin 4))) (0 : Fin 4) 1).card = 4 ∧
      (bestWorstRankingSet (Finset.univ \ ({2} : Finset (Fin 4))) (0 : Fin 4) 1).card ≠
        (({2} : Finset (Fin 4)).card + 1).factorial *
          ((Finset.univ \ ({2} : Finset (Fin 4))).card - 2).factorial := by
  have hmul := card_bestWorstRankingSet_mul
    (D := Finset.univ \ ({2} : Finset (Fin 4))) (a := 0) (b := 1)
    (by decide) (by decide) (by decide)
  have hD : (Finset.univ \ ({2} : Finset (Fin 4))).card = 3 := by decide
  have hB : ({2} : Finset (Fin 4)).card = 1 := by decide
  rw [hD, Fintype.card_fin] at hmul
  have hcard :
      (bestWorstRankingSet (Finset.univ \ ({2} : Finset (Fin 4))) (0 : Fin 4) 1).card = 4 := by
    norm_num [Nat.factorial] at hmul
    omega
  refine ⟨hcard, ?_⟩
  rw [hcard, hB, hD]
  norm_num [Nat.factorial]

/-- Counterexample on `Fin 4` (`B = {2, 3}`, `a = 0`, `b = 1`) showing that
`(bestWorstRankingSet (Finset.univ \ {2, 3}) 0 1).card = 12`, whereas
`(|{2, 3}| + 1)! * (|Finset.univ \ {2, 3}| - 2)! = 6`. -/
theorem card_bestWorstRankingSet_fin4_pair_ne :
    (bestWorstRankingSet (Finset.univ \ ({2, 3} : Finset (Fin 4))) (0 : Fin 4) 1).card = 12 ∧
      (bestWorstRankingSet (Finset.univ \ ({2, 3} : Finset (Fin 4))) (0 : Fin 4) 1).card ≠
        (({2, 3} : Finset (Fin 4)).card + 1).factorial *
          ((Finset.univ \ ({2, 3} : Finset (Fin 4))).card - 2).factorial := by
  refine ⟨card_bestWorstRankingSet_fin4_pair, ?_⟩
  have hD : (Finset.univ \ ({2, 3} : Finset (Fin 4))).card = 2 := by decide
  have hB : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
  rw [card_bestWorstRankingSet_fin4_pair, hB, hD]
  norm_num [Nat.factorial]

/-! ### Fixed-pair partition of `Ranking A` -/

/-- For any `B : Finset A` and `i, j : A`, the oppositely oriented outer best-worst sets
`outerBestWorstRankingSet B i j` and `outerBestWorstRankingSet B j i` are disjoint. -/
theorem disjoint_outerBestWorstRankingSet_swap (B : Finset A) (i j : A) :
    Disjoint (outerBestWorstRankingSet B i j) (outerBestWorstRankingSet B j i) := by
  rw [Finset.disjoint_left]
  intro ξ h₁ h₂
  exact lt_asymm (mem_outerBestWorstRankingSet.mp h₁).2.2.1
    (mem_outerBestWorstRankingSet.mp h₂).2.2.1

/-- Pairwise disjointness of `outerBestWorstRankingSet B i j ∪ outerBestWorstRankingSet B j i`
across subsets `B ∈ (Finset.univ \ {i, j}).powerset`. -/
theorem pairwiseDisjoint_outerBestWorstRankingSet_union_swap (i j : A) :
    ((Finset.univ \ {i, j}).powerset : Set (Finset A)).PairwiseDisjoint
      fun B ↦ outerBestWorstRankingSet B i j ∪ outerBestWorstRankingSet B j i := by
  intro B₁ _ B₂ _ hne
  simp only [Function.onFun, Finset.disjoint_union_left, Finset.disjoint_union_right]
  refine ⟨⟨disjoint_outerBestWorstRankingSet_of_ne hne i j, ?_⟩,
    ⟨?_, disjoint_outerBestWorstRankingSet_of_ne hne j i⟩⟩ <;>
  · rw [Finset.disjoint_left]
    intro ξ h₁ h₂
    exact lt_asymm (mem_outerBestWorstRankingSet.mp h₁).2.2.1
      (mem_outerBestWorstRankingSet.mp h₂).2.2.1

/-- Characterization of the unique `(B, swap)` cell containing a given ranking `ξ : Ranking A`
relative to a fixed pair of distinct alternatives `i ≠ j`. -/
theorem mem_outerBestWorstRankingSet_pair_iff {i j : A} (hij : i ≠ j) (ξ : Ranking A)
    (B : Finset A) (swap : Bool) :
    B ∈ (Finset.univ \ {i, j}).powerset ∧
        ξ ∈ outerBestWorstRankingSet B (if swap then j else i) (if swap then i else j) ↔
      B = Finset.univ.filter (fun x ↦ max (ξ i) (ξ j) < ξ x ∨ ξ x < min (ξ i) (ξ j)) ∧
        swap = decide (ξ i < ξ j) := by
  constructor
  · rintro ⟨_, hξ⟩
    rcases mem_outerBestWorstRankingSet.mp hξ with ⟨_, _, hlt, hmid, hout⟩
    have hswap : swap = decide (ξ i < ξ j) := by
      cases swap
      · simp only [Bool.false_eq_true, ↓reduceIte] at hlt
        simp [not_lt.mpr hlt.le]
      · simp only [↓reduceIte] at hlt
        simp [hlt]
    refine ⟨?_, hswap⟩
    have hmax : max (ξ i) (ξ j) = ξ (if swap then j else i) := by
      cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      · exact max_eq_left hlt.le
      · exact max_eq_right hlt.le
    have hmin : min (ξ i) (ξ j) = ξ (if swap then i else j) := by
      cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢
      · exact min_eq_right hlt.le
      · exact min_eq_left hlt.le
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmax, hmin]
    constructor
    · exact fun hx ↦ hout x hx
    · intro hxout
      by_contra hxB
      rcases eq_or_ne x (if swap then j else i) with rfl | hxa
      · rcases hxout with h | h
        · exact lt_irrefl _ h
        · exact lt_asymm h hlt
      · rcases eq_or_ne x (if swap then i else j) with rfl | hxb
        · rcases hxout with h | h
          · exact lt_asymm h hlt
          · exact lt_irrefl _ h
        · have hxM : x ∈ (Finset.univ \ B) \ {if swap then j else i, if swap then i else j} := by
            simp [hxB, hxa, hxb]
          rcases hxout with h | h
          · exact lt_asymm h (hmid x hxM).2
          · exact lt_asymm h (hmid x hxM).1
  · rintro ⟨rfl, rfl⟩
    let B₀ : Finset A :=
      Finset.univ.filter fun x ↦ max (ξ i) (ξ j) < ξ x ∨ ξ x < min (ξ i) (ξ j)
    have hiB : i ∉ B₀ := by simp [B₀]
    have hjB : j ∉ B₀ := by simp [B₀]
    have hBp : B₀ ∈ (Finset.univ \ {i, j}).powerset := by
      rw [Finset.mem_powerset]
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hiB hx
      · exact hjB hx
    refine ⟨hBp, mem_outerBestWorstRankingSet.mpr ?_⟩
    have horient : ∀ {u v : A}, u ∉ B₀ → v ∉ B₀ → ξ v < ξ u →
        max (ξ i) (ξ j) = ξ u → min (ξ i) (ξ j) = ξ v →
        u ∈ Finset.univ \ B₀ ∧ v ∈ Finset.univ \ B₀ ∧ ξ v < ξ u ∧
          (∀ c ∈ (Finset.univ \ B₀) \ {u, v}, ξ v < ξ c ∧ ξ c < ξ u) ∧
          (∀ d ∈ B₀, ξ u < ξ d ∨ ξ d < ξ v) := by
      intro u v hu hv hvu hmax hmin
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩, hvu, ?_, ?_⟩
      · intro c hc
        rcases Finset.mem_sdiff.mp hc with ⟨hcB, hcuv⟩
        have hcu : c ≠ u := fun h ↦ hcuv (by simp [h])
        have hcv : c ≠ v := fun h ↦ hcuv (by simp [h])
        have hnot : ¬ (max (ξ i) (ξ j) < ξ c ∨ ξ c < min (ξ i) (ξ j)) := by
          simpa [B₀] using (Finset.mem_sdiff.mp hcB).2
        push Not at hnot
        rw [hmax, hmin] at hnot
        exact ⟨lt_of_le_of_ne hnot.2 (ξ.injective.ne hcv.symm),
          lt_of_le_of_ne hnot.1 (ξ.injective.ne hcu)⟩
      · intro d hd
        have hd' : max (ξ i) (ξ j) < ξ d ∨ ξ d < min (ξ i) (ξ j) := (Finset.mem_filter.mp hd).2
        rwa [hmax, hmin] at hd'
    rcases lt_or_gt_of_ne (ξ.injective.ne hij) with hij_lt | hji_lt
    · simp only [decide_eq_true hij_lt, ↓reduceIte]
      exact horient hjB hiB hij_lt (max_eq_right hij_lt.le) (min_eq_left hij_lt.le)
    · simp only [decide_eq_false (not_lt.mpr hji_lt.le), Bool.false_eq_true, ↓reduceIte]
      exact horient hiB hjB hji_lt (max_eq_left hji_lt.le) (min_eq_right hji_lt.le)

/-- For any distinct alternatives `i ≠ j` and any ranking `ξ : Ranking A`, there exists a unique
pair `(B, swap)` with `B ∈ (Finset.univ \ {i, j}).powerset` and `swap : Bool` such that
`ξ ∈ outerBestWorstRankingSet B (if swap then j else i) (if swap then i else j)`. -/
theorem existsUnique_outerBestWorstRankingSet_pair {i j : A} (hij : i ≠ j) (ξ : Ranking A) :
    ∃! p : Finset A × Bool,
      p.1 ∈ (Finset.univ \ {i, j}).powerset ∧
        ξ ∈ outerBestWorstRankingSet p.1 (if p.2 then j else i) (if p.2 then i else j) := by
  refine ⟨(Finset.univ.filter (fun x ↦ max (ξ i) (ξ j) < ξ x ∨ ξ x < min (ξ i) (ξ j)),
    decide (ξ i < ξ j)), ?_, ?_⟩
  · exact (mem_outerBestWorstRankingSet_pair_iff hij ξ _ _).mpr ⟨rfl, rfl⟩
  · rintro ⟨B, swap⟩ hp
    rcases (mem_outerBestWorstRankingSet_pair_iff hij ξ B swap).mp hp with ⟨rfl, rfl⟩
    rfl

/-- Fixed-pair partition of all rankings of `A` into the disjoint outer best-worst cells
`outerBestWorstRankingSet B i j ∪ outerBestWorstRankingSet B j i` over
`B ∈ (Finset.univ \ {i, j}).powerset`. -/
theorem univ_eq_biUnion_outerBestWorstRankingSet {i j : A} (hij : i ≠ j) :
    (Finset.univ : Finset (Ranking A)) =
      (Finset.univ \ {i, j}).powerset.biUnion
        fun B ↦ outerBestWorstRankingSet B i j ∪ outerBestWorstRankingSet B j i := by
  ext ξ
  simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_union, true_iff]
  obtain ⟨⟨B, swap⟩, ⟨hB, hξ⟩, _⟩ := existsUnique_outerBestWorstRankingSet_pair hij ξ
  refine ⟨B, hB, ?_⟩
  cases swap
  · exact Or.inl hξ
  · exact Or.inr hξ

/-- Summing `(outerBestWorstRankingSet B i j).card + (outerBestWorstRankingSet B j i).card` over
`B ∈ (Finset.univ \ {i, j}).powerset` for distinct `i ≠ j` yields `|A|!`. -/
theorem sum_card_outerBestWorstRankingSet_pair {i j : A} (hij : i ≠ j) :
    ∑ B ∈ (Finset.univ \ {i, j}).powerset,
      ((outerBestWorstRankingSet B i j).card + (outerBestWorstRankingSet B j i).card) =
        (Fintype.card A).factorial := by
  have hfact : (Fintype.card A).factorial = (Finset.univ : Finset (Ranking A)).card := by
    rw [Finset.card_univ, card_ranking]
  rw [hfact, univ_eq_biUnion_outerBestWorstRankingSet hij,
    Finset.card_biUnion (pairwiseDisjoint_outerBestWorstRankingSet_union_swap i j)]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  exact (Finset.card_union_of_disjoint (disjoint_outerBestWorstRankingSet_swap B i j)).symm

/-- Specialization of `sum_card_outerBestWorstRankingSet_pair` to four alternatives (`|A| = 4`),
yielding `4! = 24` total rankings. -/
theorem sum_card_outerBestWorstRankingSet_pair_eq_twenty_four {i j : A}
    (hcard : Fintype.card A = 4) (hij : i ≠ j) :
    ∑ B ∈ (Finset.univ \ {i, j}).powerset,
      ((outerBestWorstRankingSet B i j).card + (outerBestWorstRankingSet B j i).card) = 24 := by
  rw [sum_card_outerBestWorstRankingSet_pair hij, hcard]
  norm_num [Nat.factorial]

end SdiffAndExamples

end Papers.arxiv_2408_08165
