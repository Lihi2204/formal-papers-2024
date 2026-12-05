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

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2408_08165.BlockMarschak
public import Papers.arxiv_2408_08165.RankingPartition

import Mathlib.Probability.Distributions.Uniform

/-!
# Best-Worst Random Utility Models and Ranking Measure Equivalence

Formalization (under standard Lean axioms) of Section 2 and the Block–Marschak random-ranking
equivalence theorem of Hans Colonius, *A technical note on finite best-worst random utility model
representations* (`arXiv:2408.08165v2`, https://arxiv.org/abs/2408.08165), together with the
necessary Block–Marschak inequalities and the `Fin 4` Doignon non-representability counterexample.

Given a finite set of alternatives $A$, a best-worst choice probability assignment `bw` admits a
random utility representation if there exist a probability space $(\Omega, \mu)$ and measurable
real-valued utility variables $\{U_c\}_{c \in A}$ such that, for every offered subset
$B \subseteq A$ with $|B| \ge 2$ and distinct $a, b \in B$,
$$BW_B(a, b) = \mu\{\omega \in \Omega : U_b(\omega) \le U_c(\omega) \le U_a(\omega)
  \text{ for all } c \in B\}.$$
Pairwise normalization on $\{a, b\}$ forces ties $\{U_x = U_y\}$ ($x \ne y$) to have measure zero,
yielding an equivalence between random utility representability and the existence of a probability
measure $P$ on strict rankings `Ranking A` satisfying
$BW_B(a, b) = P(\mathrm{S}(a~B~b))$ for all $B \in \mathscr{P}(A, \ge 2)$ and distinct
$a, b \in B$. Under such a ranking measure, outer best-worst cell probabilities equal the
best-worst Block–Marschak polynomials $K_{ab, B} \ge 0$, and binary choice probabilities satisfy
the three-item marginal decomposition $BW_{\{a,b\}}(a,b) = BW_{\{a,b,c\}}(a,b) +
BW_{\{a,b,c\}}(a,c) + BW_{\{a,b,c\}}(c,b)$. Consequently, `strictPosBMChoiceProb` on `Fin 4` is
not random-utility representable despite having strictly positive Block–Marschak polynomials at all
arguments, whereas both `uniformBestWorstChoiceProb` (on any finite type) and a concrete
`(3/4, 1/4)` mixture `nonUniformFin4ChoiceProb` are random-utility representable.

## Main declarations

- `Papers.arxiv_2408_08165.BestWorstChoiceProb.ofRankingMeasure`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.ofRankingMeasure_def`,
  `BestWorstChoiceProb.ofRankingMeasure_apply`: induced `BestWorstChoiceProb A`
  of a probability measure on `Ranking A`.
- `Papers.arxiv_2408_08165.BestWorstChoiceProb.IsRandomUtility`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.isRandomUtility_def`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.isRandomUtility_iff`: predicate for existence of a
  measurable real random utility representation on a probability space.
- `measure_tie_eq_zero_of_bestWorst`: pairwise best-worst normalization implies
  $\mu\{U_x = U_y\} = 0$ for all $x \ne y$.
- `Papers.arxiv_2408_08165.exists_ranking_measure_of_randomUtility`: pushforward construction of a
  representing probability measure on `Ranking A` from any random utility representation.
- `Papers.arxiv_2408_08165.BestWorstChoiceProb.isRandomUtility_iff_exists_ranking_measure`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.isRandomUtility_iff_exists_ranking_measure_card`,
  `BestWorstChoiceProb.isRandomUtility_ofRankingMeasure`: equivalence between
  random utility representability and ranking-measure representability.
- `BestWorstChoiceProb.measure_bestWorstRankingSet_eq_iff_outer_eq_blockMarschak`:
  all-pairs equivalence between `bw D a b = P.real (bestWorstRankingSet D a b)` and
  `P.real (outerBestWorstRankingSet B a b) = bw.blockMarschak a b B`.
- `BestWorstChoiceProb.IsRandomUtility.blockMarschak_nonneg`: nonnegativity of
  best-worst Block–Marschak polynomials under random utility representability.
- `Papers.arxiv_2408_08165.BestWorstChoiceProb.IsRandomUtility.apply_pair_eq_sum_triple`:
  binary-to-triple marginal identity for random utility models.
- `Papers.arxiv_2408_08165.not_isRandomUtility_strictPosBMChoiceProb`,
  `not_exists_ranking_measure_strictPosBMChoiceProb`: non-representability of
  `strictPosBMChoiceProb` on `Fin 4`.
- `isRandomUtility_uniformBestWorstChoiceProb`: random utility representability
  of `uniformBestWorstChoiceProb A`.
- `Papers.arxiv_2408_08165.nonUniformFin4PMF`, `Papers.arxiv_2408_08165.nonUniformFin4ChoiceProb`,
  `Papers.arxiv_2408_08165.isRandomUtility_nonUniformFin4ChoiceProb`,
  `Papers.arxiv_2408_08165.nonUniformFin4ChoiceProb_ne_uniformBestWorstChoiceProb`: non-uniform
  `(3/4, 1/4)` mixture random utility witness on `Fin 4`.

## Source correspondence

Anchored to the compiled source of `arXiv:2408.08165v2` (Section 2, lines 369–386 of
`Colonius_Technical_Note_on_BestWorstRUM_Rev_10-09-2024.tex`):

- Section 2, Lemma 7 (lines 374–382):
  `Papers.arxiv_2408_08165.exists_ranking_measure_of_randomUtility`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.isRandomUtility_iff_exists_ranking_measure`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.isRandomUtility_iff_exists_ranking_measure_card`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.ofRankingMeasure`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.isRandomUtility_ofRankingMeasure`.
- Section 1 / Section 2 background (tie-freeness, Block–Marschak nonnegativity, and Doignon's
  `Fin 4` insufficiency benchmark):
  `Papers.arxiv_2408_08165.measure_tie_eq_zero_of_bestWorst`,
  `BestWorstChoiceProb.measure_bestWorstRankingSet_eq_iff_outer_eq_blockMarschak`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.IsRandomUtility.blockMarschak_nonneg`,
  `Papers.arxiv_2408_08165.BestWorstChoiceProb.IsRandomUtility.apply_pair_eq_sum_triple`,
  `Papers.arxiv_2408_08165.not_isRandomUtility_strictPosBMChoiceProb`,
  `Papers.arxiv_2408_08165.not_exists_ranking_measure_strictPosBMChoiceProb`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2408_08165

/-! ### Best-worst choice probabilities induced by a ranking measure -/

namespace BestWorstChoiceProb

private lemma univ_eq_biUnion_bestWorstRankingSet {A : Type*} [Fintype A]
    {B : Finset A} (hB : 2 ≤ B.card) :
    (Finset.univ : Finset (Ranking A)) =
      B.offDiag.biUnion fun x ↦ bestWorstRankingSet B x.1 x.2 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hB
  ext π
  simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_offDiag, true_iff, Prod.exists]
  obtain ⟨x, hxB, hxmax⟩ := Finset.exists_max_image B π ⟨a, ha⟩
  obtain ⟨y, hyB, hymin⟩ := Finset.exists_min_image B π ⟨b, hb⟩
  have hxy : x ≠ y := by
    intro heq
    subst heq
    have hxa : x = a := π.injective (le_antisymm (hymin a ha) (hxmax a ha))
    have hxb : x = b := π.injective (le_antisymm (hymin b hb) (hxmax b hb))
    exact hab (hxa.symm.trans hxb)
  exact ⟨x, y, ⟨hxB, hyB, hxy⟩, mem_bestWorstRankingSet.mpr ⟨hxB, hyB, fun c hc ↦
    ⟨hymin c hc, hxmax c hc⟩⟩⟩

/-- The best-worst choice probability assignment on `A` induced by a probability measure `P` on
strict rankings `Ranking A`, setting `BW_D(a, b) = P.real (bestWorstRankingSet D a b)`. -/
noncomputable def ofRankingMeasure {A : Type*} [Fintype A]
    (P : MeasureTheory.Measure (Ranking A)) [MeasureTheory.IsProbabilityMeasure P] :
    BestWorstChoiceProb A where
  toFun D a b := P.real (bestWorstRankingSet D a b : Set (Ranking A))
  nonneg' := fun _ _ _ _ _ _ _ ↦ MeasureTheory.measureReal_nonneg
  sum_offDiag_eq_one' := by
    intro B hB
    have hdisj : (B.offDiag : Set (A × A)).PairwiseDisjoint
        fun x ↦ (bestWorstRankingSet B x.1 x.2 : Set (Ranking A)) := by
      intro x _ y _ hxy
      exact Finset.disjoint_coe.mpr (disjoint_bestWorstRankingSet_of_ne hxy)
    have hmeas : ∀ x ∈ B.offDiag,
        MeasurableSet (bestWorstRankingSet B x.1 x.2 : Set (Ranking A)) :=
      fun _ _ ↦ MeasurableSet.of_discrete
    have hsum := MeasureTheory.measureReal_biUnion_finset hdisj hmeas
      (fun x _ ↦ MeasureTheory.measure_ne_top P _)
    rw [← hsum]
    have hunion : (⋃ x ∈ B.offDiag, (bestWorstRankingSet B x.1 x.2 : Set (Ranking A))) =
        (Set.univ : Set (Ranking A)) := by
      ext π
      simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop, Set.mem_univ, iff_true]
      have hmem := Finset.mem_univ π
      rwa [univ_eq_biUnion_bestWorstRankingSet hB, Finset.mem_biUnion] at hmem
    rw [hunion, MeasureTheory.probReal_univ]

/-- Unfolding identity for `BestWorstChoiceProb.ofRankingMeasure`. -/
theorem ofRankingMeasure_def {A : Type*} [Fintype A]
    (P : MeasureTheory.Measure (Ranking A)) [MeasureTheory.IsProbabilityMeasure P]
    (D : Finset A) (a b : A) :
    ofRankingMeasure P D a b = P.real (bestWorstRankingSet D a b : Set (Ranking A)) :=
  rfl

/-- Pointwise evaluation of `BestWorstChoiceProb.ofRankingMeasure`. -/
@[simp, grind =]
theorem ofRankingMeasure_apply {A : Type*} [Fintype A]
    (P : MeasureTheory.Measure (Ranking A)) [MeasureTheory.IsProbabilityMeasure P]
    (D : Finset A) (a b : A) :
    ofRankingMeasure P D a b = P.real (bestWorstRankingSet D a b : Set (Ranking A)) :=
  rfl

/-! ### Best-worst random utility representation -/

/-- A best-worst choice probability assignment `bw` on `A` has a random utility representation if
there exist a probability space `(Ω, μ)` and measurable real random variables `U : A → Ω → ℝ` such
that for every subset `B : Finset A` with `2 ≤ B.card` and distinct `a, b ∈ B`, `bw B a b` equals
the probability that `U b ω ≤ U c ω ≤ U a ω` for all `c ∈ B`. -/
def IsRandomUtility {A : Type u} [Fintype A] (bw : BestWorstChoiceProb A) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
    (_ : MeasureTheory.IsProbabilityMeasure μ) (U : A → Ω → ℝ),
    (∀ c : A, Measurable (U c)) ∧
    ∀ B : Finset A, 2 ≤ B.card → ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
      bw B a b = μ.real {ω : Ω | ∀ c ∈ B, U b ω ≤ U c ω ∧ U c ω ≤ U a ω}

/-- Unfolding identity for `BestWorstChoiceProb.IsRandomUtility`. -/
theorem isRandomUtility_def {A : Type u} [Fintype A] (bw : BestWorstChoiceProb A) :
    bw.IsRandomUtility =
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (_ : MeasureTheory.IsProbabilityMeasure μ) (U : A → Ω → ℝ),
        (∀ c : A, Measurable (U c)) ∧
        ∀ B : Finset A, 2 ≤ B.card → ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
          bw B a b = μ.real {ω : Ω | ∀ c ∈ B, U b ω ≤ U c ω ∧ U c ω ≤ U a ω} :=
  rfl

/-- Characterization of `BestWorstChoiceProb.IsRandomUtility`. -/
@[simp, grind =]
theorem isRandomUtility_iff {A : Type u} [Fintype A] (bw : BestWorstChoiceProb A) :
    bw.IsRandomUtility ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (_ : MeasureTheory.IsProbabilityMeasure μ) (U : A → Ω → ℝ),
        (∀ c : A, Measurable (U c)) ∧
        ∀ B : Finset A, 2 ≤ B.card → ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
          bw B a b = μ.real {ω : Ω | ∀ c ∈ B, U b ω ≤ U c ω ∧ U c ω ≤ U a ω} :=
  Iff.rfl

end BestWorstChoiceProb

/-! ### Zero-probability of ties and construction of ranking measures -/

/-- Under any measurable real random utility representation on a probability space `(Ω, μ)` matching
pairwise best-worst choice probabilities `bw {a, b} a b` for distinct `a ≠ b`, utility ties
`{ω : Ω | U x ω = U y ω}` have measure zero whenever `x ≠ y`. -/
theorem measure_tie_eq_zero_of_bestWorst {A : Type u} [Fintype A] [DecidableEq A]
    {Ω : Type v} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {U : A → Ω → ℝ} (bw : BestWorstChoiceProb A)
    (hMeas : ∀ c : A, Measurable (U c))
    (hPair : ∀ a b : A, a ≠ b →
      bw {a, b} a b = μ.real {ω : Ω | ∀ c ∈ ({a, b} : Finset A), U b ω ≤ U c ω ∧ U c ω ≤ U a ω})
    {x y : A} (hxy : x ≠ y) :
    μ {ω : Ω | U x ω = U y ω} = 0 := by
  let E₁ : Set Ω := {ω : Ω | U y ω ≤ U x ω}
  let E₂ : Set Ω := {ω : Ω | U x ω ≤ U y ω}
  have hE₂_meas : MeasurableSet E₂ := measurableSet_le (hMeas x) (hMeas y)
  have hE₁_set :
      E₁ = {ω : Ω | ∀ c ∈ ({x, y} : Finset A), U y ω ≤ U c ω ∧ U c ω ≤ U x ω} := by
    ext ω
    simp [E₁]
  have hE₂_set :
      E₂ = {ω : Ω | ∀ c ∈ ({y, x} : Finset A), U x ω ≤ U c ω ∧ U c ω ≤ U y ω} := by
    ext ω
    simp [E₂, and_comm]
  have hbw₁ : bw {x, y} x y = μ.real E₁ := by
    rw [hE₁_set]
    exact hPair x y hxy
  have hbw₂ : bw {x, y} y x = μ.real E₂ := by
    rw [Finset.pair_comm x y, hE₂_set]
    exact hPair y x hxy.symm
  have hsum_real : μ.real E₁ + μ.real E₂ = 1 := by
    rw [← hbw₁, ← hbw₂]
    exact bw.apply_pair_add_swap_eq_one hxy
  have hunion : E₁ ∪ E₂ = Set.univ := by
    ext ω
    simp [E₁, E₂, le_total]
  have hinter : E₁ ∩ E₂ = {ω : Ω | U x ω = U y ω} := by
    ext ω
    simp [E₁, E₂, le_antisymm_iff, and_comm]
  have hadd := MeasureTheory.measureReal_union_add_inter hE₂_meas
    (MeasureTheory.measure_ne_top μ E₁) (MeasureTheory.measure_ne_top μ E₂)
  rw [hunion, hinter, MeasureTheory.probReal_univ, hsum_real] at hadd
  have hinter_real_zero : μ.real {ω : Ω | U x ω = U y ω} = 0 := by linarith
  exact (MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top μ _)).mp
    hinter_real_zero

/-- Any measurable real random utility representation of `bw` on a probability space `(Ω, μ)`
induces via pushforward off the finite tie union a probability measure `P` on `Ranking A`
representing `bw` on every subset of size at least `2`. -/
theorem exists_ranking_measure_of_randomUtility {A : Type u} [Fintype A]
    {Ω : Type v} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {U : A → Ω → ℝ} (bw : BestWorstChoiceProb A)
    (hMeas : ∀ c : A, Measurable (U c))
    (hRep : ∀ B : Finset A, 2 ≤ B.card → ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
      bw B a b = μ.real {ω : Ω | ∀ c ∈ B, U b ω ≤ U c ω ∧ U c ω ≤ U a ω}) :
    ∃ (P : MeasureTheory.Measure (Ranking A)) (_ : MeasureTheory.IsProbabilityMeasure P),
      ∀ B : Finset A, 2 ≤ B.card → ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
        bw B a b = P.real (bestWorstRankingSet B a b : Set (Ranking A)) := by
  classical
  have hPair : ∀ a b : A, a ≠ b →
      bw {a, b} a b =
        μ.real {ω : Ω | ∀ c ∈ ({a, b} : Finset A), U b ω ≤ U c ω ∧ U c ω ≤ U a ω} := by
    intro a b hab
    exact hRep {a, b} (by rw [Finset.card_pair hab]) a (by simp) b (by simp) hab
  let TieSet : Set Ω :=
    ⋃ p ∈ ((Finset.univ : Finset A).offDiag : Set (A × A)), {ω : Ω | U p.1 ω = U p.2 ω}
  have hTie_zero : μ TieSet = 0 := by
    rw [MeasureTheory.measure_biUnion_null_iff (Finset.countable_toSet _)]
    intro p hp
    exact measure_tie_eq_zero_of_bestWorst μ bw hMeas hPair (Finset.mem_offDiag.mp hp).2.2
  have hTie_meas : MeasurableSet TieSet := by
    refine MeasurableSet.biUnion (Finset.countable_toSet _) fun p _ ↦ ?_
    have heq : {ω : Ω | U p.1 ω = U p.2 ω} =
        {ω : Ω | U p.2 ω ≤ U p.1 ω} ∩ {ω : Ω | U p.1 ω ≤ U p.2 ω} := by
      ext ω
      simp [le_antisymm_iff, and_comm]
    rw [heq]
    exact (measurableSet_le (hMeas p.2) (hMeas p.1)).inter
      (measurableSet_le (hMeas p.1) (hMeas p.2))
  have hInj : ∀ ω ∉ TieSet, Function.Injective (fun c : A ↦ U c ω) := by
    intro ω hω x y hxy
    by_contra hne
    have hmem : (x, y) ∈ ((Finset.univ : Finset A).offDiag : Set (A × A)) :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ x, Finset.mem_univ y, hne⟩
    exact hω (Set.mem_biUnion hmem (show U x ω = U y ω from hxy))
  let Φ : Ω → Ranking A := fun ω ↦
    if h : ω ∈ TieSet then Classical.arbitrary (Ranking A)
    else Ranking.ofInjective (fun c : A ↦ U c ω) (hInj ω h)
  have hΦ_singleton : ∀ π : Ranking A, MeasurableSet (Φ ⁻¹' {π}) := by
    intro π
    have hpre : Φ ⁻¹' {π} =
        (TieSet ∩ {ω : Ω | Classical.arbitrary (Ranking A) = π}) ∪
          (TieSetᶜ ∩ {ω : Ω | ∀ x y : A, π x ≤ π y → U x ω ≤ U y ω}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
        Set.mem_compl_iff]
      by_cases hω : ω ∈ TieSet
      · simp [Φ, hω]
      · simp only [Φ, dite_eq_right hω, hω, false_and, not_false_eq_true, true_and, false_or]
        constructor
        · intro hEq x y hxy
          have hle : Ranking.ofInjective (fun c : A ↦ U c ω) (hInj ω hω) x ≤
              Ranking.ofInjective (fun c : A ↦ U c ω) (hInj ω hω) y := by
            rw [hEq]
            exact hxy
          exact (Ranking.ofInjective_le_iff _ _).mp hle
        · intro hImp
          symm
          apply Ranking.eq_of_le_imp_le
          intro x y hxy
          exact (Ranking.ofInjective_le_iff _ _).mpr (hImp x y hxy)
    rw [hpre]
    have hconst_meas : MeasurableSet {ω : Ω | Classical.arbitrary (Ranking A) = π} := by
      by_cases h : Classical.arbitrary (Ranking A) = π <;> simp [h]
    have hord_meas : MeasurableSet {ω : Ω | ∀ x y : A, π x ≤ π y → U x ω ≤ U y ω} := by
      have hset : {ω : Ω | ∀ x y : A, π x ≤ π y → U x ω ≤ U y ω} =
          ⋂ x : A, ⋂ y : A, {ω : Ω | π x ≤ π y → U x ω ≤ U y ω} := by
        ext ω
        simp
      rw [hset]
      refine MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun y ↦ ?_
      by_cases hxy : π x ≤ π y
      · simpa [hxy] using measurableSet_le (hMeas x) (hMeas y)
      · simp [hxy]
    exact (hTie_meas.inter hconst_meas).union (hTie_meas.compl.inter hord_meas)
  have hΦ_meas : Measurable Φ := by
    intro S _
    rw [← Set.biUnion_of_singleton S, Set.preimage_iUnion₂]
    exact MeasurableSet.biUnion (Set.to_countable S) fun π _ ↦ hΦ_singleton π
  refine ⟨μ.map Φ, inferInstance, ?_⟩
  intro B hB a ha b hb hab
  rw [MeasureTheory.map_measureReal_apply hΦ_meas MeasurableSet.of_discrete]
  have hae : (Φ ⁻¹' (bestWorstRankingSet B a b : Set (Ranking A))) =ᵐ[μ]
      {ω : Ω | ∀ c ∈ B, U b ω ≤ U c ω ∧ U c ω ≤ U a ω} := by
    filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.mp hTie_zero] with ω hω
    change Φ ω ∈ bestWorstRankingSet B a b ↔ ∀ c ∈ B, U b ω ≤ U c ω ∧ U c ω ≤ U a ω
    simp only [Φ, dite_eq_right hω, mem_bestWorstRankingSet, ha, hb, true_and]
    refine forall₂_congr fun c _ ↦ ?_
    simp [Ranking.ofInjective_le_iff]
  rw [MeasureTheory.measureReal_congr hae]
  exact hRep B hB a ha b hb hab

namespace BestWorstChoiceProb

/-! ### Block–Marschak equivalence and outer-cell characterization -/

/-- A best-worst choice probability assignment `bw` on a finite set `A` has a random utility
representation if and only if there exists a probability measure `P` on `Ranking A` such that
`bw B a b = P.real (bestWorstRankingSet B a b)` for all `B ∈ subsetsGe A 2` and distinct
`a, b ∈ B`. -/
theorem isRandomUtility_iff_exists_ranking_measure {A : Type*} [Fintype A]
    (bw : BestWorstChoiceProb A) :
    bw.IsRandomUtility ↔
      ∃ (P : MeasureTheory.Measure (Ranking A)) (_ : MeasureTheory.IsProbabilityMeasure P),
        ∀ B ∈ subsetsGe A 2, ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
          bw B a b = P.real (bestWorstRankingSet B a b : Set (Ranking A)) := by
  constructor
  · intro hru
    rcases (isRandomUtility_iff bw).mp hru with ⟨Ω, _, μ, _, U, hMeas, hRep⟩
    obtain ⟨P, hP, hEq⟩ := exists_ranking_measure_of_randomUtility μ bw hMeas hRep
    exact ⟨P, hP, fun B hB a ha b hb hab ↦ hEq B (mem_subsetsGe.mp hB) a ha b hb hab⟩
  · rintro ⟨P, hP, hEq⟩
    refine (isRandomUtility_iff bw).mpr ⟨Ranking A, inferInstance, P, hP,
      (fun c π ↦ ((π c : ℕ) : ℝ)), (fun _ ↦ Measurable.of_discrete), ?_⟩
    intro B hB a ha b hb hab
    rw [hEq B (mem_subsetsGe.mpr hB) a ha b hb hab]
    congr 1
    ext π
    simp only [Finset.mem_coe, mem_bestWorstRankingSet, ha, hb, true_and, Set.mem_ofPred_eq,
      Nat.cast_le]
    rfl

/-- Cardinality-indexed variant of `BestWorstChoiceProb.isRandomUtility_iff_exists_ranking_measure`
using `2 ≤ B.card` instead of `B ∈ subsetsGe A 2`. -/
theorem isRandomUtility_iff_exists_ranking_measure_card {A : Type*} [Fintype A]
    (bw : BestWorstChoiceProb A) :
    bw.IsRandomUtility ↔
      ∃ (P : MeasureTheory.Measure (Ranking A)) (_ : MeasureTheory.IsProbabilityMeasure P),
        ∀ B : Finset A, 2 ≤ B.card → ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
          bw B a b = P.real (bestWorstRankingSet B a b : Set (Ranking A)) := by
  rw [isRandomUtility_iff_exists_ranking_measure]
  simp only [mem_subsetsGe]

/-- Every best-worst choice probability assignment induced by a probability measure `P` on
`Ranking A` has a random utility representation. -/
theorem isRandomUtility_ofRankingMeasure {A : Type*} [Fintype A]
    (P : MeasureTheory.Measure (Ranking A)) [MeasureTheory.IsProbabilityMeasure P] :
    (ofRankingMeasure P).IsRandomUtility :=
  (isRandomUtility_iff_exists_ranking_measure_card (ofRankingMeasure P)).mpr
    ⟨P, inferInstance, fun B _ a _ b _ _ ↦ ofRankingMeasure_apply P B a b⟩

/-- A probability measure `P` on `Ranking A` represents `bw` on all subsets `D ∈ subsetsGe A 2` and
distinct `a, b ∈ D` if and only if the `P`-measure of every outer best-worst ranking cell
`outerBestWorstRankingSet B a b` equals the Block–Marschak polynomial `bw.blockMarschak a b B`
for all `B : Finset A` and distinct `a, b ∈ Finset.univ \ B`. -/
theorem measure_bestWorstRankingSet_eq_iff_outer_eq_blockMarschak {A : Type*}
    [Fintype A] [DecidableEq A] (bw : BestWorstChoiceProb A)
    (P : MeasureTheory.Measure (Ranking A)) [MeasureTheory.IsProbabilityMeasure P] :
    (∀ D ∈ subsetsGe A 2, ∀ a ∈ D, ∀ b ∈ D, a ≠ b →
        bw D a b = P.real (bestWorstRankingSet D a b : Set (Ranking A))) ↔
      (∀ B : Finset A, ∀ a ∈ Finset.univ \ B, ∀ b ∈ Finset.univ \ B, a ≠ b →
        P.real (outerBestWorstRankingSet B a b : Set (Ranking A)) = bw.blockMarschak a b B) := by
  constructor
  · intro h B a ha b hb hab
    let U : Finset A := Finset.univ \ {a, b}
    have hBU : B ∈ U.powerset := by
      rw [Finset.mem_powerset]
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact (Finset.mem_sdiff.mp ha).2 hx
      · exact (Finset.mem_sdiff.mp hb).2 hx
    have hsum : ∀ D ∈ U.powerset,
        (∑ C ∈ D.powerset, P.real (outerBestWorstRankingSet C a b : Set (Ranking A))) =
          bw (Finset.univ \ D) a b := by
      intro D hDU
      have hsubU : D ⊆ U := Finset.mem_powerset.mp hDU
      have haD : a ∈ Finset.univ \ D := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun ha' ↦ ?_⟩
        exact (Finset.mem_sdiff.mp (hsubU ha')).2 (by simp)
      have hbD : b ∈ Finset.univ \ D := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun hb' ↦ ?_⟩
        exact (Finset.mem_sdiff.mp (hsubU hb')).2 (by simp)
      have hdisj : (D.powerset : Set (Finset A)).PairwiseDisjoint
          fun C ↦ (outerBestWorstRankingSet C a b : Set (Ranking A)) := by
        intro C₁ hC₁ C₂ hC₂ hne
        exact Finset.disjoint_coe.mpr
          (pairwiseDisjoint_outerBestWorstRankingSet D a b hC₁ hC₂ hne)
      have hmeas : ∀ C ∈ D.powerset,
          MeasurableSet (outerBestWorstRankingSet C a b : Set (Ranking A)) :=
        fun _ _ ↦ MeasurableSet.of_discrete
      rw [← MeasureTheory.measureReal_biUnion_finset hdisj hmeas
        (fun C _ ↦ MeasureTheory.measure_ne_top P _)]
      have hunion :
          (⋃ C ∈ D.powerset, (outerBestWorstRankingSet C a b : Set (Ranking A))) =
            (bestWorstRankingSet (Finset.univ \ D) a b : Set (Ranking A)) := by
        ext ξ
        simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
        rw [bestWorstRankingSet_sdiff_eq_biUnion_outerBestWorstRankingSet haD hbD hab,
          Finset.mem_biUnion]
      rw [hunion]
      exact (h (Finset.univ \ D) (mem_subsetsGe.mpr (two_le_card_sdiff haD hbD hab))
        a haD b hbD hab).symm
    exact bw.eq_blockMarschak_of_forall_sum_powerset_eq hsum hBU
  · intro h D _ a ha b hb hab
    let B : Finset A := Finset.univ \ D
    have hBD : Finset.univ \ B = D := Finset.sdiff_sdiff_eq_self (Finset.subset_univ D)
    have haB : a ∈ Finset.univ \ B := hBD.symm ▸ ha
    have hbB : b ∈ Finset.univ \ B := hBD.symm ▸ hb
    have hdisj : (B.powerset : Set (Finset A)).PairwiseDisjoint
        fun C ↦ (outerBestWorstRankingSet C a b : Set (Ranking A)) := by
      intro C₁ hC₁ C₂ hC₂ hne
      exact Finset.disjoint_coe.mpr
        (pairwiseDisjoint_outerBestWorstRankingSet B a b hC₁ hC₂ hne)
    have hmeas : ∀ C ∈ B.powerset,
        MeasurableSet (outerBestWorstRankingSet C a b : Set (Ranking A)) :=
      fun _ _ ↦ MeasurableSet.of_discrete
    have hunion :
        (bestWorstRankingSet D a b : Set (Ranking A)) =
          ⋃ C ∈ B.powerset, (outerBestWorstRankingSet C a b : Set (Ranking A)) := by
      ext ξ
      simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
      rw [← hBD, bestWorstRankingSet_sdiff_eq_biUnion_outerBestWorstRankingSet haB hbB hab,
        Finset.mem_biUnion]
    rw [hunion, MeasureTheory.measureReal_biUnion_finset hdisj hmeas
      (fun C _ ↦ MeasureTheory.measure_ne_top P _), bw.apply_eq_sum_blockMarschak_sdiff D a b]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    have hCB : C ⊆ Finset.univ \ D := Finset.mem_powerset.mp hC
    have haC : a ∈ Finset.univ \ C :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun hmem ↦ (Finset.mem_sdiff.mp (hCB hmem)).2 ha⟩
    have hbC : b ∈ Finset.univ \ C :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun hmem ↦ (Finset.mem_sdiff.mp (hCB hmem)).2 hb⟩
    exact (h C a haC b hbC hab).symm

/-- Necessary Block–Marschak inequality: every best-worst Block–Marschak polynomial of a random
utility choice probability assignment is nonnegative. -/
theorem IsRandomUtility.blockMarschak_nonneg {A : Type*} [Fintype A] [DecidableEq A]
    {bw : BestWorstChoiceProb A} (hru : bw.IsRandomUtility) {B : Finset A} {a b : A}
    (ha : a ∈ Finset.univ \ B) (hb : b ∈ Finset.univ \ B) (hab : a ≠ b) :
    0 ≤ bw.blockMarschak a b B := by
  obtain ⟨P, _, hP⟩ := (isRandomUtility_iff_exists_ranking_measure bw).mp hru
  have houter := (measure_bestWorstRankingSet_eq_iff_outer_eq_blockMarschak bw P).mp hP B a ha b hb
    hab
  rw [← houter]
  exact MeasureTheory.measureReal_nonneg

/-- Necessary marginal consistency identity: in any random utility best-worst choice model, the
binary choice probability `bw {a, b} a b` splits as the sum of the three consistent triple choice
probabilities on `{a, b, c}`. -/
theorem IsRandomUtility.apply_pair_eq_sum_triple {A : Type*} [Fintype A] [DecidableEq A]
    {bw : BestWorstChoiceProb A} (hru : bw.IsRandomUtility) {a b c : A}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    bw {a, b} a b = bw {a, b, c} a b + bw {a, b, c} a c + bw {a, b, c} c b := by
  obtain ⟨P, _, hP⟩ := (isRandomUtility_iff_exists_ranking_measure_card bw).mp hru
  have hcard3 : 2 ≤ ({a, b, c} : Finset A).card :=
    Finset.one_lt_card.mpr ⟨a, by simp, b, by simp, hab⟩
  rw [hP {a, b} (by rw [Finset.card_pair hab]) a (by simp) b (by simp) hab,
    hP {a, b, c} hcard3 a (by simp) b (by simp) hab,
    hP {a, b, c} hcard3 a (by simp) c (by simp) hac,
    hP {a, b, c} hcard3 c (by simp) b (by simp) hbc.symm,
    bestWorstRankingSet_pair_eq_biUnion_triple a b c]
  have hdisj₁₂ : Disjoint
      (bestWorstRankingSet {a, b, c} a b : Set (Ranking A))
      (bestWorstRankingSet {a, b, c} a c : Set (Ranking A)) :=
    Finset.disjoint_coe.mpr (disjoint_bestWorstRankingSet_triple_ab_ac hbc)
  have hdisj₁₂₃ : Disjoint
      ((bestWorstRankingSet {a, b, c} a b ∪
        bestWorstRankingSet {a, b, c} a c : Finset (Ranking A)) : Set (Ranking A))
      (bestWorstRankingSet {a, b, c} c b : Set (Ranking A)) := by
    refine Finset.disjoint_coe.mpr ?_
    rw [Finset.disjoint_union_left]
    exact ⟨disjoint_bestWorstRankingSet_triple_ab_cb hac,
      disjoint_bestWorstRankingSet_triple_ac_cb hab⟩
  rw [Finset.coe_union,
    MeasureTheory.measureReal_union hdisj₁₂₃ MeasurableSet.of_discrete
      (MeasureTheory.measure_ne_top P _) (MeasureTheory.measure_ne_top P _),
    Finset.coe_union,
    MeasureTheory.measureReal_union hdisj₁₂ MeasurableSet.of_discrete
      (MeasureTheory.measure_ne_top P _) (MeasureTheory.measure_ne_top P _)]

end BestWorstChoiceProb

/-! ### `Fin 4` non-representability counterexample and positive witnesses -/

/-- Even though every best-worst Block–Marschak polynomial of `strictPosBMChoiceProb` is strictly
positive, `strictPosBMChoiceProb` has no random utility representation (Doignon-type
counterexample on `Fin 4`). -/
theorem not_isRandomUtility_strictPosBMChoiceProb :
    ¬ strictPosBMChoiceProb.IsRandomUtility := by
  intro hru
  have hsum := hru.apply_pair_eq_sum_triple (a := (0 : Fin 4)) (b := 1) (c := 2)
    (by decide) (by decide) (by decide)
  rw [strictPosBMChoiceProb_zero_one,
    strictPosBMChoiceProb_triple (c := 2) (by decide) (by decide) (by simp) (by simp) (by decide),
    strictPosBMChoiceProb_triple (c := 2) (by decide) (by decide) (by simp) (by simp) (by decide),
    strictPosBMChoiceProb_triple (c := 2) (by decide) (by decide) (by simp) (by simp) (by decide)]
    at hsum
  norm_num at hsum

/-- Equivalently, no probability measure on `Ranking (Fin 4)` represents `strictPosBMChoiceProb`
on all subsets of cardinality at least `2`. -/
theorem not_exists_ranking_measure_strictPosBMChoiceProb :
    ¬ ∃ (P : MeasureTheory.Measure (Ranking (Fin 4))) (_ : MeasureTheory.IsProbabilityMeasure P),
      ∀ B ∈ subsetsGe (Fin 4) 2, ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
        strictPosBMChoiceProb B a b =
          P.real (bestWorstRankingSet B a b : Set (Ranking (Fin 4))) :=
  mt (BestWorstChoiceProb.isRandomUtility_iff_exists_ranking_measure strictPosBMChoiceProb).mpr
    not_isRandomUtility_strictPosBMChoiceProb

/-- The uniform best-worst choice probability assignment on any finite type `A` admits a random
utility representation (induced by the uniform probability measure on `Ranking A`). -/
theorem isRandomUtility_uniformBestWorstChoiceProb {A : Type*} [Fintype A] [DecidableEq A] :
    (uniformBestWorstChoiceProb A).IsRandomUtility := by
  let P : MeasureTheory.Measure (Ranking A) :=
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Ranking A))
  have hcard_pos : 0 < (Finset.univ : Finset (Ranking A)).card := by
    rw [Finset.card_univ, card_ranking]
    exact Nat.factorial_pos _
  have hcard_ne_zero : ((Finset.univ : Finset (Ranking A)).card : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hP_prob : MeasureTheory.IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, MeasureTheory.Measure.uniformOfFinset_apply, Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self hcard_ne_zero (ENNReal.natCast_ne_top _)
  refine (BestWorstChoiceProb.isRandomUtility_iff_exists_ranking_measure
    (uniformBestWorstChoiceProb A)).mpr ⟨P, hP_prob, ?_⟩
  intro B hB a ha b hb hab
  rw [uniformBestWorstChoiceProb_apply, ite_eq_left ⟨ha, hb, hab⟩]
  have hP_real : ∀ s : Finset (Ranking A),
      P.real (s : Set (Ranking A)) = (s.card : ℝ) / ((Fintype.card A).factorial : ℝ) := by
    intro s
    have hsum : P.real (s : Set (Ranking A)) = ∑ π ∈ s, P.real ({π} : Set (Ranking A)) :=
      (MeasureTheory.sum_measureReal_singleton s).symm
    have hpt : ∀ π : Ranking A,
        P.real ({π} : Set (Ranking A)) = ((Fintype.card A).factorial : ℝ)⁻¹ := by
      intro π
      rw [MeasureTheory.measureReal_def]
      simp [P, MeasureTheory.Measure.uniformOfFinset_apply_singleton, card_ranking]
    rw [hsum, Finset.sum_congr rfl (fun π _ ↦ hpt π), Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv]
  rw [hP_real (bestWorstRankingSet B a b)]
  have hmul : ((bestWorstRankingSet B a b).card : ℝ) * ((B.card : ℝ) * ((B.card : ℝ) - 1)) =
      ((Fintype.card A).factorial : ℝ) := by
    have h2 : 1 ≤ B.card := le_trans (by decide) (mem_subsetsGe.mp hB)
    have hcast := congrArg (Nat.cast : ℕ → ℝ) (card_bestWorstRankingSet_mul ha hb hab)
    push_cast [Nat.cast_sub h2] at hcast
    exact hcast
  have hB2 : (2 : ℝ) ≤ B.card := by exact_mod_cast mem_subsetsGe.mp hB
  have hB_ne : (B.card : ℝ) ≠ 0 := by linarith
  have hB1_ne : (B.card : ℝ) - 1 ≠ 0 := by linarith
  have hden_ne : (B.card : ℝ) * ((B.card : ℝ) - 1) ≠ 0 := mul_ne_zero hB_ne hB1_ne
  have hfact_ne : ((Fintype.card A).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_div_iff hden_ne hfact_ne, one_mul]
  exact hmul.symm

private lemma fin4_refl_ne_swap :
    (⟨Equiv.refl (Fin 4)⟩ : Ranking (Fin 4)) ≠ ⟨Equiv.swap (0 : Fin 4) 1⟩ := by
  intro h
  have h0 := congrArg (fun π : Ranking (Fin 4) ↦ π 0) h
  exact absurd h0 (by decide)

/-- A concrete `(3/4, 1/4)` probability mass function supported on two distinct rankings
`⟨Equiv.refl (Fin 4)⟩` and `⟨Equiv.swap 0 1⟩` of `Fin 4`. -/
noncomputable def nonUniformFin4PMF : PMF (Ranking (Fin 4)) :=
  PMF.ofFinset
    (fun π ↦ if π = ⟨Equiv.refl (Fin 4)⟩ then (3 / 4 : ENNReal)
      else if π = ⟨Equiv.swap (0 : Fin 4) 1⟩ then (1 / 4 : ENNReal) else 0)
    ({⟨Equiv.refl (Fin 4)⟩, ⟨Equiv.swap (0 : Fin 4) 1⟩} : Finset (Ranking (Fin 4)))
    (by
      rw [Finset.sum_pair fin4_refl_ne_swap]
      simp only [↓reduceIte, fin4_refl_ne_swap.symm]
      rw [ENNReal.div_add_div_same, show (3 : ENNReal) + 1 = 4 by norm_num,
        ENNReal.div_self (by norm_num) (by norm_num)])
    (by
      intro π hπ
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hπ
      simp [hπ.1, hπ.2])

/-- Unfolding identity for `nonUniformFin4PMF`. -/
theorem nonUniformFin4PMF_def (π : Ranking (Fin 4)) :
    nonUniformFin4PMF π =
      if π = ⟨Equiv.refl (Fin 4)⟩ then (3 / 4 : ENNReal)
      else if π = ⟨Equiv.swap (0 : Fin 4) 1⟩ then (1 / 4 : ENNReal) else 0 :=
  rfl

/-- Pointwise evaluation of `nonUniformFin4PMF`. -/
@[simp, grind =]
theorem nonUniformFin4PMF_apply (π : Ranking (Fin 4)) :
    nonUniformFin4PMF π =
      if π = ⟨Equiv.refl (Fin 4)⟩ then (3 / 4 : ENNReal)
      else if π = ⟨Equiv.swap (0 : Fin 4) 1⟩ then (1 / 4 : ENNReal) else 0 :=
  rfl

/-- Non-uniform best-worst choice probability assignment on `Fin 4` induced by the `(3/4, 1/4)`
ranking mixture `nonUniformFin4PMF`. -/
noncomputable def nonUniformFin4ChoiceProb : BestWorstChoiceProb (Fin 4) :=
  BestWorstChoiceProb.ofRankingMeasure nonUniformFin4PMF.toMeasure

/-- Unfolding identity for `nonUniformFin4ChoiceProb`. -/
theorem nonUniformFin4ChoiceProb_def (D : Finset (Fin 4)) (a b : Fin 4) :
    nonUniformFin4ChoiceProb D a b =
      nonUniformFin4PMF.toMeasure.real (bestWorstRankingSet D a b : Set (Ranking (Fin 4))) :=
  rfl

/-- Closed-form evaluation of `nonUniformFin4ChoiceProb` via the support of `nonUniformFin4PMF`. -/
@[simp, grind =]
theorem nonUniformFin4ChoiceProb_apply (D : Finset (Fin 4)) (a b : Fin 4) :
    nonUniformFin4ChoiceProb D a b =
      (if (⟨Equiv.refl (Fin 4)⟩ : Ranking (Fin 4)) ∈ bestWorstRankingSet D a b
        then (3 : ℝ) / 4 else 0) +
      (if (⟨Equiv.swap (0 : Fin 4) 1⟩ : Ranking (Fin 4)) ∈ bestWorstRankingSet D a b
        then (1 : ℝ) / 4 else 0) := by
  let π₀ : Ranking (Fin 4) := ⟨Equiv.refl (Fin 4)⟩
  let π₁ : Ranking (Fin 4) := ⟨Equiv.swap (0 : Fin 4) 1⟩
  have hsum : nonUniformFin4ChoiceProb D a b =
      ∑ π ∈ bestWorstRankingSet D a b,
        (nonUniformFin4PMF π).toReal := by
    rw [nonUniformFin4ChoiceProb_def,
      ← MeasureTheory.sum_measureReal_singleton (bestWorstRankingSet D a b)]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [MeasureTheory.measureReal_def,
      nonUniformFin4PMF.toMeasure_apply_singleton π (measurableSet_singleton π)]
  rw [hsum]
  have h0 : (nonUniformFin4PMF π₀).toReal = (3 : ℝ) / 4 := by
    simp [π₀]
  have h1 : (nonUniformFin4PMF π₁).toReal = (1 : ℝ) / 4 := by
    simp [π₁, fin4_refl_ne_swap.symm]
  have hother : ∀ π ∈ bestWorstRankingSet D a b, π ∉ ({π₀, π₁} : Finset (Ranking (Fin 4))) →
      (nonUniformFin4PMF π).toReal = 0 := by
    intro π _ hπ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hπ
    simp [π₀, π₁, hπ.1, hπ.2]
  have hsub : ∑ π ∈ bestWorstRankingSet D a b, (nonUniformFin4PMF π).toReal =
      ∑ π ∈ bestWorstRankingSet D a b ∩ {π₀, π₁}, (nonUniformFin4PMF π).toReal := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun π hπ hnot ↦ ?_
    apply hother π hπ
    intro hmem
    exact hnot (Finset.mem_inter.mpr ⟨hπ, hmem⟩)
  rw [hsub]
  by_cases hm₀ : π₀ ∈ bestWorstRankingSet D a b <;> by_cases hm₁ : π₁ ∈ bestWorstRankingSet D a b
  · have hinter : bestWorstRankingSet D a b ∩ {π₀, π₁} = {π₀, π₁} := by
      ext π
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, and_iff_right_iff_imp]
      rintro (rfl | rfl) <;> assumption
    rw [hinter, Finset.sum_pair fin4_refl_ne_swap, h0, h1, ite_eq_left hm₀, ite_eq_left hm₁]
  · have hinter : bestWorstRankingSet D a b ∩ {π₀, π₁} = {π₀} := by
      ext π
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hmem, rfl | rfl⟩
        · rfl
        · exact absurd hmem hm₁
      · rintro rfl
        exact ⟨hm₀, Or.inl rfl⟩
    rw [hinter, Finset.sum_singleton, h0, ite_eq_left hm₀, ite_eq_right hm₁, add_zero]
  · have hinter : bestWorstRankingSet D a b ∩ {π₀, π₁} = {π₁} := by
      ext π
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hmem, rfl | rfl⟩
        · exact absurd hmem hm₀
        · rfl
      · rintro rfl
        exact ⟨hm₁, Or.inr rfl⟩
    rw [hinter, Finset.sum_singleton, h1, ite_eq_right hm₀, ite_eq_left hm₁, zero_add]
  · have hinter : bestWorstRankingSet D a b ∩ {π₀, π₁} = ∅ := by
      ext π
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro hmem (rfl | rfl)
      · exact hm₀ hmem
      · exact hm₁ hmem
    rw [hinter, Finset.sum_empty, ite_eq_right hm₀, ite_eq_right hm₁, add_zero]

/-- The concrete `(3/4, 1/4)` mixture `nonUniformFin4ChoiceProb` on `Fin 4` admits a random
utility representation. -/
theorem isRandomUtility_nonUniformFin4ChoiceProb :
    nonUniformFin4ChoiceProb.IsRandomUtility :=
  BestWorstChoiceProb.isRandomUtility_ofRankingMeasure nonUniformFin4PMF.toMeasure

/-- The concrete random utility model `nonUniformFin4ChoiceProb` on `Fin 4` is distinct from the
uniform model `uniformBestWorstChoiceProb (Fin 4)`. -/
theorem nonUniformFin4ChoiceProb_ne_uniformBestWorstChoiceProb :
    nonUniformFin4ChoiceProb ≠ uniformBestWorstChoiceProb (Fin 4) := by
  intro heq
  have hval := congrArg (fun bw : BestWorstChoiceProb (Fin 4) ↦ bw {0, 1} 0 1) heq
  have hnot0 : (⟨Equiv.refl (Fin 4)⟩ : Ranking (Fin 4)) ∉
      bestWorstRankingSet ({0, 1} : Finset (Fin 4)) 0 1 := by
    rw [mem_bestWorstRankingSet]
    rintro ⟨_, _, hord⟩
    have hle := (hord 1 (by simp)).2
    change (1 : Fin 4) ≤ 0 at hle
    exact absurd hle (by decide)
  have hmem1 : (⟨Equiv.swap (0 : Fin 4) 1⟩ : Ranking (Fin 4)) ∈
      bestWorstRankingSet ({0, 1} : Finset (Fin 4)) 0 1 := by
    refine mem_bestWorstRankingSet.mpr ⟨by simp, by simp, fun c hc ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> decide
  have hleft : nonUniformFin4ChoiceProb {0, 1} 0 1 = 1 / 4 := by
    rw [nonUniformFin4ChoiceProb_apply, ite_eq_right hnot0, ite_eq_left hmem1, zero_add]
  have hright : uniformBestWorstChoiceProb (Fin 4) {0, 1} 0 1 = 1 / 2 := by
    have hmem : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) ∧
        (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) ∧ (0 : Fin 4) ≠ 1 := by decide
    have hcard : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    rw [uniformBestWorstChoiceProb_apply, ite_eq_left hmem, hcard]
    norm_num
  rw [hleft, hright] at hval
  norm_num at hval

end Papers.arxiv_2408_08165
