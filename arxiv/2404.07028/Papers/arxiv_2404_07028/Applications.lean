module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Galit Ashkenazi-Golan, János Flesch, Arkadi
   Predtetchinski, Eilon Solan, "Approximations of expectations under infinite product
   measures", arXiv:2404.07028, https://arxiv.org/abs/2404.07028. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07028.StrongApprox
public import Papers.arxiv_2404_07028.WeakApprox

/-!
# Applications to Game Theory and Decision Theory

This module formalizes Section 4 (`\label{section:application}`, lines 239–297) and the
application motivation from Section 1 (lines 99–112) of Galit Ashkenazi-Golan, János Flesch,
Arkadi Predtetchinski, and Eilon Solan, *Approximations of expectations under infinite product
measures* (`arXiv:2404.07028`, `main.tex`):

- **Eventually pure product probability measures ($\Sigma^*$)**:
  `ProbabilityTheory.IsPureMeasure`, `ProbabilityTheory.IsEventuallyPureFamily`,
  `ProbabilityTheory.eventuallyPureProbMeasures` ($\Sigma^* \subseteq \Sigma$), the exact
  `prefixDiracMeasure` characterization
  `ProbabilityTheory.mem_eventuallyPureProbMeasures_iff_exists_prefixDiracMeasure`, and coordinate
  nonemptiness equivalences.
- **Game Theory — minmax vs. finitistic minmax (`\label{minmax-oneshot}`)**:
  `ProbabilityTheory.dirac_prod_eq_map` and `ProbabilityTheory.integral_dirac_prod_eq`,
  `ProbabilityTheory.maxExpectedPayoff`, `ProbabilityTheory.minmaxValue` ($v$),
  `ProbabilityTheory.finitisticMinmaxValue` ($v^*$), boundedness/attainment guards, $v \le v^*$
  (`ProbabilityTheory.minmaxValue_le_finitisticMinmaxValue`), equality $v = v^*$ for nonempty
  finite action sets (`ProbabilityTheory.minmaxValue_eq_finitisticMinmaxValue`), operational
  $\varepsilon$-minmax approximation
  `ProbabilityTheory.exists_mem_eventuallyPureProbMeasures_maxExpectedPayoff_le_add`, and the
  infinite-action counterexample `ProbabilityTheory.infiniteActionPayoff` ($v = 1/2 < 1 = v^*$).
- **Decision Theory — Markov vs. eventually pure Markov payoffs**:
  `ProbabilityTheory.markovPayoffSet`, `ProbabilityTheory.eventuallyPureMarkovPayoffSet`,
  `ProbabilityTheory.eventuallyPureMarkovPayoffSet_eq_markovPayoffSet`, and the single-stage
  refinement `ProbabilityTheory.markovPayoffSet_eq_singleCoordMeasure_payoffs`.
- **Intended-domain non-vacuity witnesses on $\mathbb{N} \to \mathbb{R}$**:
  `ProbabilityTheory.realGamePayoff`,
  `ProbabilityTheory.exists_uncountable_polish_game_minmaxValue_eq`, and
  `ProbabilityTheory.exists_uncountable_polish_markovPayoffSet_eq`.

## Main declarations

- `ProbabilityTheory.IsPureMeasure`, `ProbabilityTheory.IsEventuallyPureFamily`,
  `ProbabilityTheory.eventuallyPureProbMeasures`,
  `ProbabilityTheory.mem_eventuallyPureProbMeasures_iff_exists_prefixDiracMeasure`,
  `ProbabilityTheory.productProbMeasures_nonempty_iff`,
  `ProbabilityTheory.eventuallyPureProbMeasures_nonempty_iff`.
- `ProbabilityTheory.dirac_prod_eq_map`, `ProbabilityTheory.integral_dirac_prod_eq`,
  `ProbabilityTheory.maxExpectedPayoff`, `ProbabilityTheory.minmaxValue`,
  `ProbabilityTheory.finitisticMinmaxValue`, `ProbabilityTheory.maxExpectedPayoff_eq_sup'`,
  `ProbabilityTheory.exists_eq_maxExpectedPayoff`,
  `ProbabilityTheory.minmaxValue_le_finitisticMinmaxValue`,
  `ProbabilityTheory.exists_mem_eventuallyPureProbMeasures_maxExpectedPayoff_le_add`,
  `ProbabilityTheory.minmaxValue_eq_finitisticMinmaxValue`.
- `ProbabilityTheory.infiniteActionPayoff`, `ProbabilityTheory.minmaxValue_infiniteActionPayoff`,
  `ProbabilityTheory.finitisticMinmaxValue_infiniteActionPayoff`,
  `ProbabilityTheory.minmaxValue_lt_finitisticMinmaxValue_infiniteActionPayoff`,
  `ProbabilityTheory.exists_infinite_action_minmaxValue_lt_finitisticMinmaxValue`.
- `ProbabilityTheory.markovPayoffSet`, `ProbabilityTheory.eventuallyPureMarkovPayoffSet`,
  `ProbabilityTheory.markovPayoffSet_eq_singleCoordMeasure_payoffs`,
  `ProbabilityTheory.eventuallyPureMarkovPayoffSet_eq_markovPayoffSet`.
- `ProbabilityTheory.realGamePayoff`,
  `ProbabilityTheory.exists_uncountable_polish_game_minmaxValue_eq`,
  `ProbabilityTheory.exists_uncountable_polish_markovPayoffSet_eq`.

## Source correspondence

- Eventually pure profiles $\Sigma^* \subseteq \Sigma$ (`main.tex:250, 294`):
  `ProbabilityTheory.IsPureMeasure`, `ProbabilityTheory.IsEventuallyPureFamily`,
  `ProbabilityTheory.eventuallyPureProbMeasures`.
- Product bridge $\mathbb{E}_{a \otimes \sigma}[u] = \mathbb{E}_\sigma[f_a]$
  (`main.tex:254–255, 275`): `ProbabilityTheory.dirac_prod_eq_map`,
  `ProbabilityTheory.integral_dirac_prod_eq`.
- Theorem 8 (`\label{minmax-oneshot}`, `main.tex:252–281`):
  `Papers.«arxiv_2404_07028».minmaxValue_le_finitisticMinmaxValue`,
  `Papers.«arxiv_2404_07028».minmaxValue_eq_finitisticMinmaxValue`.
- Example 9 (`main.tex:283–290`): `Papers.«arxiv_2404_07028».infiniteActionPayoff`,
  `Papers.«arxiv_2404_07028».minmaxValue_lt_finitisticMinmaxValue_infiniteActionPayoff`.
- Decision Theory Markov payoff equality (`main.tex:105–112, 292–297`):
  `Papers.«arxiv_2404_07028».eventuallyPureMarkovPayoffSet_eq_markovPayoffSet`,
  `Papers.«arxiv_2404_07028».markovPayoffSet_eq_singleCoordMeasure_payoffs`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Papers.«arxiv_2404_07028»

/-! ### Eventually pure product probability measures $\Sigma^*$ -/

section EventuallyPureMeasures

/-- A measure `μ` on `α` is pure if it equals a point mass `Measure.dirac a` for some `a : α`. -/
def IsPureMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α) : Prop :=
  ∃ a : α, μ = Measure.dirac a

/-- Definitional unfolding of `ProbabilityTheory.IsPureMeasure`. -/
theorem isPureMeasure_def {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    IsPureMeasure μ ↔ ∃ a : α, μ = Measure.dirac a := Iff.rfl

/-- Characterization of `ProbabilityTheory.IsPureMeasure`. -/
@[grind =]
theorem isPureMeasure_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    IsPureMeasure μ ↔ ∃ a : α, μ = Measure.dirac a := Iff.rfl

/-- Every Dirac point mass `Measure.dirac a` is a pure measure. -/
@[simp]
theorem isPureMeasure_dirac {α : Type*} [MeasurableSpace α] (a : α) :
    IsPureMeasure (Measure.dirac a) := ⟨a, rfl⟩

/-- Every pure measure is a probability measure. -/
theorem IsPureMeasure.isProbabilityMeasure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : IsPureMeasure μ) : IsProbabilityMeasure μ := by
  obtain ⟨a, rfl⟩ := hμ; infer_instance

/-- A coordinate family of measures `σ : ∀ i, Measure (X i)` is eventually pure if `σ i` is a pure
measure for all but finitely many coordinates `i : ℕ`. -/
def IsEventuallyPureFamily {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (σ : ∀ i, Measure (X i)) : Prop :=
  {i : ℕ | ¬ IsPureMeasure (σ i)}.Finite

/-- Definitional unfolding of `ProbabilityTheory.IsEventuallyPureFamily`. -/
theorem isEventuallyPureFamily_def {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (σ : ∀ i, Measure (X i)) :
    IsEventuallyPureFamily σ ↔ {i : ℕ | ¬ IsPureMeasure (σ i)}.Finite := Iff.rfl

/-- Characterization of `ProbabilityTheory.IsEventuallyPureFamily`. -/
@[simp, grind =]
theorem isEventuallyPureFamily_iff {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {σ : ∀ i, Measure (X i)} :
    IsEventuallyPureFamily σ ↔ {i : ℕ | ¬ IsPureMeasure (σ i)}.Finite := Iff.rfl

/-- A coordinate family `σ` is eventually pure if and only if `σ i` is a Dirac measure for all
sufficiently large coordinates `i : ℕ`. -/
theorem isEventuallyPureFamily_iff_eventually {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {σ : ∀ i, Measure (X i)} :
    IsEventuallyPureFamily σ ↔ ∀ᶠ i in atTop, ∃ a : X i, σ i = Measure.dirac a := by
  classical
  rw [isEventuallyPureFamily_iff, eventually_atTop]
  constructor
  · intro hfin
    refine ⟨hfin.toFinset.sup id + 1, fun i hi ↦ ?_⟩
    by_contra hnot
    exact absurd (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hnot))
      (not_le_of_gt (Nat.lt_of_succ_le hi))
  · rintro ⟨N, hN⟩
    refine (Set.finite_lt_nat N).subset fun i hi ↦ ?_
    by_contra hge
    exact hi (hN i (not_lt.mp hge))

/-- The set $\Sigma^*$ of eventually pure product probability measures on
$\prod_{i \in \mathbb{N}} X_i$. -/
def eventuallyPureProbMeasures (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)] :
    Set (Measure (∀ i, X i)) :=
  {μ | ∃ σ : ∀ i, Measure (X i),
    (∀ i, IsProbabilityMeasure (σ i)) ∧ IsEventuallyPureFamily σ ∧ μ = Measure.infinitePi σ}

/-- Definitional unfolding of `ProbabilityTheory.eventuallyPureProbMeasures`. -/
theorem eventuallyPureProbMeasures_def (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)] :
    eventuallyPureProbMeasures X = {μ | ∃ σ : ∀ i, Measure (X i),
      (∀ i, IsProbabilityMeasure (σ i)) ∧ IsEventuallyPureFamily σ ∧
        μ = Measure.infinitePi σ} := rfl

/-- Membership characterization for `ProbabilityTheory.eventuallyPureProbMeasures`. -/
@[simp, grind =]
theorem mem_eventuallyPureProbMeasures_iff {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : Measure (∀ i, X i)} :
    μ ∈ eventuallyPureProbMeasures X ↔ ∃ σ : ∀ i, Measure (X i),
      (∀ i, IsProbabilityMeasure (σ i)) ∧ IsEventuallyPureFamily σ ∧
        μ = Measure.infinitePi σ := Iff.rfl

/-- Every eventually pure product probability measure is a product probability measure:
$\Sigma^* \subseteq \Sigma$. -/
theorem eventuallyPureProbMeasures_subset_productProbMeasures
    (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)] :
    eventuallyPureProbMeasures X ⊆ productProbMeasures X := by
  rintro μ ⟨σ, hσ, -, rfl⟩; exact ⟨σ, hσ, rfl⟩

/-- Every measure in `ProbabilityTheory.eventuallyPureProbMeasures X` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_eventuallyPureProbMeasures {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : Measure (∀ i, X i)}
    (hμ : μ ∈ eventuallyPureProbMeasures X) : IsProbabilityMeasure μ :=
  isProbabilityMeasure_of_mem_productProbMeasures
    (eventuallyPureProbMeasures_subset_productProbMeasures X hμ)

/-- Every Dirac measure `Measure.dirac x` on `∀ i, X i` belongs to
`ProbabilityTheory.eventuallyPureProbMeasures X`. -/
theorem dirac_mem_eventuallyPureProbMeasures {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (x : ∀ i, X i) : Measure.dirac x ∈ eventuallyPureProbMeasures X :=
  ⟨fun i ↦ Measure.dirac (x i), fun _ ↦ inferInstance, by simp, (Measure.infinitePi_dirac x).symm⟩

/-- Every finite-prefix spliced measure `prefixDiracMeasure n τ x` built from prefix probability
measures belongs to `ProbabilityTheory.eventuallyPureProbMeasures X`. -/
theorem prefixDiracMeasure_mem_eventuallyPureProbMeasures {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] (n : ℕ) (τ : ∀ i : Fin n, Measure (X i))
    [∀ i, IsProbabilityMeasure (τ i)] (x : ∀ i, X i) :
    prefixDiracMeasure n τ x ∈ eventuallyPureProbMeasures X := by
  refine ⟨fun i ↦ if h : i < n then τ ⟨i, h⟩ else Measure.dirac (x i), fun i ↦ ?_, ?_,
    prefixDiracMeasure_def n τ x⟩
  · dsimp only; split_ifs <;> infer_instance
  · rw [isEventuallyPureFamily_iff_eventually, eventually_atTop]
    exact ⟨n, fun i hi ↦ ⟨x i, by simp [not_lt_of_ge hi]⟩⟩

/-- Every strong-prefix measure `strongPrefixMeasure n σ x` built from a coordinate probability
family belongs to `ProbabilityTheory.eventuallyPureProbMeasures X`. -/
theorem strongPrefixMeasure_mem_eventuallyPureProbMeasures {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] (n : ℕ) (σ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (σ i)] (x : ∀ i, X i) :
    strongPrefixMeasure n σ x ∈ eventuallyPureProbMeasures X := by
  rw [strongPrefixMeasure_eq_prefixDiracMeasure]
  exact prefixDiracMeasure_mem_eventuallyPureProbMeasures n (fun i : Fin n ↦ σ i) x

/-- Every single-coordinate spliced measure `singleCoordMeasure k μk x` built from a coordinate
probability measure `μk` belongs to `ProbabilityTheory.eventuallyPureProbMeasures X`. -/
theorem singleCoordMeasure_mem_eventuallyPureProbMeasures {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] (k : ℕ) (μk : Measure (X k)) [IsProbabilityMeasure μk]
    (x : ∀ i, X i) : singleCoordMeasure k μk x ∈ eventuallyPureProbMeasures X := by
  refine ⟨Function.update (fun i ↦ Measure.dirac (x i)) k μk, fun i ↦ ?_, ?_,
    singleCoordMeasure_def k μk x⟩
  · by_cases hik : i = k
    · subst hik; simpa using ‹IsProbabilityMeasure μk›
    · rw [Function.update_of_ne hik]; infer_instance
  · rw [isEventuallyPureFamily_iff]
    refine (Set.finite_singleton k).subset fun i hi ↦ ?_
    by_contra hik
    exact hi (by rw [Function.update_of_ne hik]; exact isPureMeasure_dirac (x i))

private lemma nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra! hempty
  have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set α), measure_empty] at h1
  exact zero_ne_one h1

/-- Exact prefix-splicing characterization of `ProbabilityTheory.eventuallyPureProbMeasures`:
a measure belongs to $\Sigma^*$ if and only if it equals `prefixDiracMeasure n τ x` for some
cutoff `n : ℕ`, prefix probability measures `τ`, and sequence `x : ∀ i, X i`. -/
theorem mem_eventuallyPureProbMeasures_iff_exists_prefixDiracMeasure
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {μ : Measure (∀ i, X i)} :
    μ ∈ eventuallyPureProbMeasures X ↔
      ∃ (n : ℕ) (τ : ∀ i : Fin n, Measure (X i)) (x : ∀ i, X i),
        (∀ i, IsProbabilityMeasure (τ i)) ∧ μ = prefixDiracMeasure n τ x := by
  classical
  constructor
  · rintro ⟨σ, hσ, hpure, rfl⟩
    have hne : ∀ i, Nonempty (X i) := fun i ↦ @nonempty_of_isProbabilityMeasure _ _ (σ i) (hσ i)
    obtain ⟨n, hn⟩ := eventually_atTop.mp (isEventuallyPureFamily_iff_eventually.mp hpure)
    let x : ∀ i, X i := fun i ↦
      if hi : n ≤ i then (hn i hi).choose else Classical.choice (hne i)
    refine ⟨n, fun i ↦ σ i, x, fun i ↦ hσ i, ?_⟩
    rw [prefixDiracMeasure_def]
    congr 1; funext i
    by_cases hi : i < n
    · simp [hi]
    · have hge : n ≤ i := not_lt.mp hi
      have hx : x i = (hn i hge).choose := dite_eq_left hge
      rw [dite_eq_right hi, hx, ← (hn i hge).choose_spec]
  · rintro ⟨n, τ, x, hτ, rfl⟩
    let _ : ∀ i, IsProbabilityMeasure (τ i) := hτ
    exact prefixDiracMeasure_mem_eventuallyPureProbMeasures n τ x

/-- The set `ProbabilityTheory.productProbMeasures X` is nonempty if and only if every coordinate
space `X i` is nonempty. -/
theorem productProbMeasures_nonempty_iff {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] :
    (productProbMeasures X).Nonempty ↔ ∀ i, Nonempty (X i) := by
  refine ⟨fun ⟨_, σ, hσ, _⟩ i ↦ @nonempty_of_isProbabilityMeasure _ _ (σ i) (hσ i), fun hne ↦ ?_⟩
  exact ⟨Measure.infinitePi fun i ↦ Measure.dirac (Classical.choice (hne i)),
    infinitePi_mem_productProbMeasures _⟩

/-- The set `ProbabilityTheory.eventuallyPureProbMeasures X` is nonempty if and only if every
coordinate space `X i` is nonempty. -/
theorem eventuallyPureProbMeasures_nonempty_iff {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] :
    (eventuallyPureProbMeasures X).Nonempty ↔ ∀ i, Nonempty (X i) := by
  refine ⟨fun hne ↦ productProbMeasures_nonempty_iff.mp
    (hne.mono (eventuallyPureProbMeasures_subset_productProbMeasures X)), fun hne ↦ ?_⟩
  exact ⟨Measure.dirac (fun i ↦ Classical.choice (hne i)), dirac_mem_eventuallyPureProbMeasures _⟩

end EventuallyPureMeasures

/-! ### Product measure bridge for $a \otimes \sigma$ -/

section DiracProdBridge

/-- For any point `a : A` and $\sigma$-finite measure `μ` on `Ω`, the product measure
`(Measure.dirac a).prod μ` equals the pushforward `μ.map (Prod.mk a)`. -/
theorem dirac_prod_eq_map {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (a : A) (μ : Measure Ω) [SFinite μ] :
    (Measure.dirac a).prod μ = μ.map (Prod.mk a) := by
  have hm : Measurable (Prod.mk a : Ω → A × Ω) := measurable_const.prodMk measurable_id
  ext s hs
  rw [Measure.prod_apply hs, Measure.map_apply hm hs,
    lintegral_dirac' _ (measurable_measure_prodMk_left hs)]

/-- For any point `a : A`, $\sigma$-finite measure `μ` on `Ω`, and measurable payoff
`u : A × Ω → ℝ`, the expectation of `u` under `(Measure.dirac a).prod μ` equals the slice
expectation `∫ x, u (a, x) ∂μ`. -/
theorem integral_dirac_prod_eq {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (a : A) (μ : Measure Ω) [SFinite μ] {u : A × Ω → ℝ} (hu : Measurable u) :
    ∫ p, u p ∂((Measure.dirac a).prod μ) = ∫ x, u (a, x) ∂μ := by
  have hm : Measurable (Prod.mk a : Ω → A × Ω) := measurable_const.prodMk measurable_id
  rw [dirac_prod_eq_map a μ, integral_map hm.aemeasurable hu.aestronglyMeasurable]

end DiracProdBridge

/-! ### Game Theory: minmax value vs. finitistic minmax value -/

section GameTheoryMinmax

/-- Player $0$'s worst-case (maximal) expected payoff $\sup_{a \in A} \mathbb{E}_{a \otimes \mu}[u]$
against an opponent strategy profile `μ`. -/
noncomputable def maxExpectedPayoff {A : Type*} [MeasurableSpace A] {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] (u : A × (∀ i, X i) → ℝ) (μ : Measure (∀ i, X i)) : ℝ :=
  ⨆ a : A, ∫ p, u p ∂((Measure.dirac a).prod μ)

/-- Definitional unfolding of `ProbabilityTheory.maxExpectedPayoff`. -/
theorem maxExpectedPayoff_def {A : Type*} [MeasurableSpace A] {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] (u : A × (∀ i, X i) → ℝ) (μ : Measure (∀ i, X i)) :
    maxExpectedPayoff u μ = ⨆ a : A, ∫ p, u p ∂((Measure.dirac a).prod μ) := rfl

/-- For a measurable payoff `u` and $\sigma$-finite opponent measure `μ`,
`ProbabilityTheory.maxExpectedPayoff u μ` equals `⨆ a : A, ∫ x, u (a, x) ∂μ`. -/
theorem maxExpectedPayoff_eq_iSup_slice {A : Type*} [MeasurableSpace A] {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] {u : A × (∀ i, X i) → ℝ} (hu : Measurable u)
    (μ : Measure (∀ i, X i)) [SFinite μ] :
    maxExpectedPayoff u μ = ⨆ a : A, ∫ x, u (a, x) ∂μ := by
  rw [maxExpectedPayoff_def]
  exact iSup_congr fun a ↦ integral_dirac_prod_eq a μ hu

private lemma maxExpectedPayoff_dirac {A : Type*} [MeasurableSpace A] {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] {u : A × (∀ i, X i) → ℝ} (hu : Measurable u) (x : ∀ i, X i) :
    maxExpectedPayoff u (Measure.dirac x) = ⨆ a : A, u (a, x) := by
  rw [maxExpectedPayoff_eq_iSup_slice hu (Measure.dirac x)]
  exact iSup_congr fun a ↦ integral_dirac' (fun y ↦ u (a, y)) x
    (hu.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable

/-- Player $0$'s minmax value
$v = \inf_{\sigma \in \Sigma} \sup_{a \in A} \mathbb{E}_{a \otimes \sigma}[u]$
against arbitrary product probability strategy profiles of the opponents. -/
noncomputable def minmaxValue (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)]
    {A : Type*} [MeasurableSpace A] (u : A × (∀ i, X i) → ℝ) : ℝ :=
  sInf (maxExpectedPayoff u '' productProbMeasures X)

/-- Definitional unfolding of `ProbabilityTheory.minmaxValue`. -/
theorem minmaxValue_def (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)]
    {A : Type*} [MeasurableSpace A] (u : A × (∀ i, X i) → ℝ) :
    minmaxValue X u = sInf (maxExpectedPayoff u '' productProbMeasures X) := rfl

/-- Player $0$'s finitistic minmax value
$v^* = \inf_{\sigma \in \Sigma^*} \sup_{a \in A} \mathbb{E}_{a \otimes \sigma}[u]$
against eventually pure product probability strategy profiles of the opponents. -/
noncomputable def finitisticMinmaxValue (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)]
    {A : Type*} [MeasurableSpace A] (u : A × (∀ i, X i) → ℝ) : ℝ :=
  sInf (maxExpectedPayoff u '' eventuallyPureProbMeasures X)

/-- Definitional unfolding of `ProbabilityTheory.finitisticMinmaxValue`. -/
theorem finitisticMinmaxValue_def (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)]
    {A : Type*} [MeasurableSpace A] (u : A × (∀ i, X i) → ℝ) :
    finitisticMinmaxValue X u = sInf (maxExpectedPayoff u '' eventuallyPureProbMeasures X) := rfl

/-- When player $0$'s action type `A` is finite and nonempty (`[Fintype A] [Nonempty A]`),
`ProbabilityTheory.maxExpectedPayoff` agrees with the `Finset.sup'` maximum over `Finset.univ`. -/
theorem maxExpectedPayoff_eq_sup' {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (u : A × (∀ i, X i) → ℝ)
    (μ : Measure (∀ i, X i)) :
    maxExpectedPayoff u μ =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ ∫ p, u p ∂((Measure.dirac a).prod μ)) := by
  let g : A → ℝ := fun a ↦ ∫ p, u p ∂((Measure.dirac a).prod μ)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty g
  have hle : ∀ a : A, g a ≤ M := fun a ↦ Finset.le_sup' g (Finset.mem_univ a)
  have hbdd : BddAbove (Set.range g) := ⟨M, by rintro _ ⟨a, rfl⟩; exact hle a⟩
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  rw [maxExpectedPayoff_def]
  exact le_antisymm (ciSup_le hle) (ha₀ ▸ le_ciSup hbdd a₀)

/-- When player $0$'s action set `A` is finite and nonempty, the supremum in
`ProbabilityTheory.maxExpectedPayoff u μ` is attained at some action `a : A`. -/
theorem exists_eq_maxExpectedPayoff {A : Type*} [MeasurableSpace A] [Finite A] [Nonempty A]
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (u : A × (∀ i, X i) → ℝ)
    (μ : Measure (∀ i, X i)) :
    ∃ a : A, maxExpectedPayoff u μ = ∫ p, u p ∂((Measure.dirac a).prod μ) := by
  cases nonempty_fintype A
  rw [maxExpectedPayoff_eq_sup']
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a ↦ ∫ p, u p ∂((Measure.dirac a).prod μ))
  exact ⟨a, ha⟩

private lemma norm_integral_dirac_prod_le {A : Type*} [MeasurableSpace A] {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] {u : A × (∀ i, X i) → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ p, ‖u p‖ ≤ C) (a : A) (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ] :
    ‖∫ p, u p ∂((Measure.dirac a).prod μ)‖ ≤ C := by
  by_cases hint : Integrable u ((Measure.dirac a).prod μ)
  · calc ‖∫ p, u p ∂((Measure.dirac a).prod μ)‖
        ≤ ∫ p, ‖u p‖ ∂((Measure.dirac a).prod μ) := norm_integral_le_integral_norm u
      _ ≤ ∫ _, C ∂((Measure.dirac a).prod μ) := integral_mono hint.norm (integrable_const C) hC
      _ = C := by simp [probReal_univ]
  · rw [integral_undef hint, norm_zero]; exact hC0

/-- For any bounded payoff `u` and probability measure `μ`, the family of expected payoffs
`a ↦ ∫ p, u p ∂((Measure.dirac a).prod μ)` is bounded above in `ℝ`. -/
theorem bddAbove_range_expectedPayoff {A : Type*} [MeasurableSpace A] {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] {u : A × (∀ i, X i) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) (μ : Measure (∀ i, X i))
    [IsProbabilityMeasure μ] :
    BddAbove (Set.range fun a : A ↦ ∫ p, u p ∂((Measure.dirac a).prod μ)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hu_bdd
  refine ⟨max 0 C, ?_⟩; rintro _ ⟨a, rfl⟩
  exact (le_abs_self _).trans (norm_integral_dirac_prod_le (le_max_left 0 C)
    (fun p ↦ (hC (u p) ⟨p, rfl⟩).trans (le_max_right 0 C)) a μ)

/-- For any bounded payoff `u` and probability measure `μ`, the family of expected payoffs
`a ↦ ∫ p, u p ∂((Measure.dirac a).prod μ)` is bounded below in `ℝ`. -/
theorem bddBelow_range_expectedPayoff {A : Type*} [MeasurableSpace A] {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] {u : A × (∀ i, X i) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) (μ : Measure (∀ i, X i))
    [IsProbabilityMeasure μ] :
    BddBelow (Set.range fun a : A ↦ ∫ p, u p ∂((Measure.dirac a).prod μ)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hu_bdd
  refine ⟨-max 0 C, ?_⟩; rintro _ ⟨a, rfl⟩
  exact neg_le_of_abs_le (norm_integral_dirac_prod_le (le_max_left 0 C)
    (fun p ↦ (hC (u p) ⟨p, rfl⟩).trans (le_max_right 0 C)) a μ)

/-- For any nonempty action type `A` and bounded payoff `u`, the image
`maxExpectedPayoff u '' productProbMeasures X` is bounded below in `ℝ`. -/
theorem bddBelow_image_maxExpectedPayoff_productProbMeasures {A : Type*} [MeasurableSpace A]
    [Nonempty A] {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {u : A × (∀ i, X i) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    BddBelow (maxExpectedPayoff u '' productProbMeasures X) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hu_bdd
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine ⟨-max 0 C, ?_⟩; rintro _ ⟨μ, hμ, rfl⟩
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_of_mem_productProbMeasures hμ
  exact (neg_le_of_abs_le (norm_integral_dirac_prod_le (le_max_left 0 C)
    (fun p ↦ (hC (u p) ⟨p, rfl⟩).trans (le_max_right 0 C)) a₀ μ)).trans
    (le_ciSup (bddAbove_range_expectedPayoff hu_bdd μ) a₀)

/-- For any nonempty action type `A` and bounded payoff `u`, the image
`maxExpectedPayoff u '' eventuallyPureProbMeasures X` is bounded below in `ℝ`. -/
theorem bddBelow_image_maxExpectedPayoff_eventuallyPureProbMeasures {A : Type*} [MeasurableSpace A]
    [Nonempty A] {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {u : A × (∀ i, X i) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    BddBelow (maxExpectedPayoff u '' eventuallyPureProbMeasures X) :=
  (bddBelow_image_maxExpectedPayoff_productProbMeasures hu_bdd).mono
    (Set.image_mono (eventuallyPureProbMeasures_subset_productProbMeasures X))

/-- For any nonempty action type `A` and bounded payoff `u`, player $0$'s minmax value is at most
her finitistic minmax value: $v \le v^*$. -/
theorem minmaxValue_le_finitisticMinmaxValue {A : Type*} [MeasurableSpace A] [Nonempty A]
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] {u : A × (∀ i, X i) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    minmaxValue X u ≤ finitisticMinmaxValue X u := by
  by_cases hne : ∀ i, Nonempty (X i)
  · exact csInf_le_csInf (bddBelow_image_maxExpectedPayoff_productProbMeasures hu_bdd)
      ((eventuallyPureProbMeasures_nonempty_iff.mpr hne).image (maxExpectedPayoff u))
      (Set.image_mono (eventuallyPureProbMeasures_subset_productProbMeasures X))
  · rw [minmaxValue_def, finitisticMinmaxValue_def,
      Set.not_nonempty_iff_eq_empty.mp (mt productProbMeasures_nonempty_iff.mp hne),
      Set.not_nonempty_iff_eq_empty.mp (mt eventuallyPureProbMeasures_nonempty_iff.mp hne)]

/-- Operational finitistic $\varepsilon$-minmax guarantee: when player $0$'s action set `A` is
finite and nonempty, each coordinate space `X i` is nonempty, and `u` is bounded and measurable,
for every `ε > 0` there exists an eventually pure product strategy profile `τ ∈ Σ*` holding
player $0$'s maximal expected payoff to at most `minmaxValue X u + ε`. -/
theorem exists_mem_eventuallyPureProbMeasures_maxExpectedPayoff_le_add
    {A : Type*} [MeasurableSpace A] [Finite A] [Nonempty A]
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, Nonempty (X i)]
    {u : A × (∀ i, X i) → ℝ} (hu_meas : Measurable u)
    (hu_bdd : Bornology.IsBounded (Set.range u)) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ ∈ eventuallyPureProbMeasures X, maxExpectedPayoff u τ ≤ minmaxValue X u + ε := by
  have hδ : 0 < ε / 2 := half_pos hε
  have h_prod_ne : (maxExpectedPayoff u '' productProbMeasures X).Nonempty :=
    (productProbMeasures_nonempty_iff.mpr ‹∀ i, Nonempty (X i)›).image (maxExpectedPayoff u)
  obtain ⟨_, ⟨μ, ⟨σ, hσ, rfl⟩, rfl⟩, hμ_lt⟩ :=
    exists_lt_of_csInf_lt h_prod_ne (lt_add_of_pos_right (minmaxValue X u) hδ)
  let _ : ∀ i, IsProbabilityMeasure (σ i) := hσ
  have hcnt : Countable A := Finite.to_countable
  have hae_all : ∀ᵐ x ∂(Measure.infinitePi σ), ∀ a : A,
      Tendsto (fun n ↦ ∫ y, u (a, y) ∂(strongPrefixMeasure n σ x))
        atTop (𝓝 (∫ y, u (a, y) ∂(Measure.infinitePi σ))) :=
    ae_all_iff.mpr fun a ↦ ae_tendsto_integral_strongPrefixMeasure σ
      (hu_meas.comp (measurable_const.prodMk measurable_id))
      (hu_bdd.subset (by rintro _ ⟨x, rfl⟩; exact ⟨(a, x), rfl⟩))
  obtain ⟨x, hx⟩ := hae_all.exists
  have hev_all : ∀ᶠ n in atTop, ∀ a : A,
      ∫ y, u (a, y) ∂(strongPrefixMeasure n σ x) ≤
        ∫ y, u (a, y) ∂(Measure.infinitePi σ) + ε / 2 := by
    refine Filter.eventually_all.mpr fun a ↦ ?_
    filter_upwards [(hx a).eventually (Metric.ball_mem_nhds _ hδ)] with n hn
    rw [Real.dist_eq] at hn
    linarith [(le_abs_self _).trans hn.le]
  obtain ⟨n, hn⟩ := hev_all.exists
  refine ⟨strongPrefixMeasure n σ x, strongPrefixMeasure_mem_eventuallyPureProbMeasures n σ x, ?_⟩
  rw [maxExpectedPayoff_eq_iSup_slice hu_meas]
  refine ciSup_le fun a ↦ ?_
  have hslice_le : ∫ y, u (a, y) ∂(Measure.infinitePi σ) ≤
      maxExpectedPayoff u (Measure.infinitePi σ) := by
    rw [← integral_dirac_prod_eq a (Measure.infinitePi σ) hu_meas]
    exact le_ciSup (bddAbove_range_expectedPayoff hu_bdd (Measure.infinitePi σ)) a
  linarith [hn a, hslice_le, hμ_lt]

/-- When player $0$'s action set `A` is finite and nonempty and `u : A × (∀ i, X i) → ℝ` is bounded
and measurable, player $0$'s minmax value equals her finitistic minmax value: $v = v^*$. -/
theorem minmaxValue_eq_finitisticMinmaxValue
    {A : Type*} [MeasurableSpace A] [Finite A] [Nonempty A]
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {u : A × (∀ i, X i) → ℝ} (hu_meas : Measurable u)
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    minmaxValue X u = finitisticMinmaxValue X u := by
  by_cases hne : ∀ i, Nonempty (X i)
  · let _ : ∀ i, Nonempty (X i) := hne
    refine le_antisymm (minmaxValue_le_finitisticMinmaxValue hu_bdd)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨τ, hτ, hle⟩ :=
      exists_mem_eventuallyPureProbMeasures_maxExpectedPayoff_le_add hu_meas hu_bdd hε
    exact (csInf_le (bddBelow_image_maxExpectedPayoff_eventuallyPureProbMeasures hu_bdd)
      ⟨τ, hτ, rfl⟩).trans hle
  · rw [minmaxValue_def, finitisticMinmaxValue_def,
      Set.not_nonempty_iff_eq_empty.mp (mt productProbMeasures_nonempty_iff.mp hne),
      Set.not_nonempty_iff_eq_empty.mp (mt eventuallyPureProbMeasures_nonempty_iff.mp hne)]

end GameTheoryMinmax

/-! ### Infinite-action counterexample ($v = 1 / 2 < 1 = v^*$) -/

section InfiniteActionCounterexample

/-- Payoff function on `(ℕ × Bool) × (ℕ → Bool)` where player $0$ names an opponent coordinate
`n : ℕ` and Boolean action `b : Bool`, receiving payoff `1` if `b = x n` and `0` otherwise. -/
def infiniteActionPayoff : (ℕ × Bool) × (ℕ → Bool) → ℝ :=
  fun p ↦ if p.1.2 = p.2 p.1.1 then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.infiniteActionPayoff`. -/
theorem infiniteActionPayoff_def :
    infiniteActionPayoff = fun p : (ℕ × Bool) × (ℕ → Bool) ↦
      if p.1.2 = p.2 p.1.1 then 1 else 0 := rfl

/-- Evaluation formula for `ProbabilityTheory.infiniteActionPayoff`. -/
@[simp, grind =]
theorem infiniteActionPayoff_apply (p : (ℕ × Bool) × (ℕ → Bool)) :
    infiniteActionPayoff p = if p.1.2 = p.2 p.1.1 then 1 else 0 := rfl

/-- `ProbabilityTheory.infiniteActionPayoff` is jointly measurable on `(ℕ × Bool) × (ℕ → Bool)`. -/
theorem measurable_infiniteActionPayoff : Measurable infiniteActionPayoff := by
  let E : Set ((ℕ × Bool) × (ℕ → Bool)) := {p | p.1.2 = p.2 p.1.1}
  have hE_eq : E = ⋃ (n : ℕ) (b : Bool),
      ({p | p.1.1 = n} ∩ {p | p.1.2 = b}) ∩ {p | p.2 n = b} := by
    ext ⟨⟨n, b⟩, x⟩
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨n, b, ⟨⟨rfl, rfl⟩, h.symm⟩⟩, by rintro ⟨_, _, ⟨⟨rfl, rfl⟩, hx⟩⟩; exact hx.symm⟩
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun b ↦ ?_
    exact (((measurableSet_singleton n).preimage (measurable_fst.comp measurable_fst)).inter
      ((measurableSet_singleton b).preimage (measurable_snd.comp measurable_fst))).inter
      ((measurableSet_singleton b).preimage ((measurable_pi_apply n).comp measurable_snd))
  have hfn : infiniteActionPayoff = E.indicator 1 := by
    ext p; by_cases hp : p.1.2 = p.2 p.1.1 <;> simp [E, hp]
  exact hfn ▸ measurable_one.indicator hE_meas

/-- `ProbabilityTheory.infiniteActionPayoff` has bounded range contained in `[0, 1]`. -/
theorem isBounded_range_infiniteActionPayoff :
    Bornology.IsBounded (Set.range infiniteActionPayoff) := by
  refine (Metric.isBounded_Icc (0 : ℝ) 1).subset (Set.range_subset_iff.mpr fun p ↦ ?_)
  by_cases hp : p.1.2 = p.2 p.1.1 <;> simp [hp]

private lemma integral_infiniteActionPayoff_infinitePi (n : ℕ) (b : Bool)
    (σ : ℕ → Measure Bool) [∀ i, IsProbabilityMeasure (σ i)] :
    ∫ x, infiniteActionPayoff ((n, b), x) ∂(Measure.infinitePi σ) = (σ n).real {b} := by
  let S : Set (ℕ → Bool) := {x | x n = b}
  have hS : MeasurableSet S := (measurableSet_singleton b).preimage (measurable_pi_apply n)
  have hfn : (fun x : ℕ → Bool ↦ infiniteActionPayoff ((n, b), x)) = S.indicator (fun _ ↦ 1) := by
    ext x; rw [infiniteActionPayoff_apply]
    by_cases hx : x n = b
    · simp [S, hx]
    · simp [S, hx, Ne.symm hx]
  rw [hfn, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
  have hpre : S = Function.eval (β := fun _ : ℕ ↦ Bool) n ⁻¹' {b} := rfl
  rw [hpre, Measure.real_def,
    ← Measure.map_apply (measurable_pi_apply (X := fun _ : ℕ ↦ Bool) n)
      (measurableSet_singleton b),
    Measure.infinitePi_map_eval]
  rfl

private noncomputable def fairCoinFamily : ℕ → Measure Bool :=
  fun _ ↦ (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasureFairCoinFamily (i : ℕ) :
    IsProbabilityMeasure (fairCoinFamily i) := ⟨by
  simp only [fairCoinFamily, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two⟩

/-- For the infinite-action guessing game `ProbabilityTheory.infiniteActionPayoff`, player $0$'s
minmax value against all product probability strategies equals `1 / 2`. -/
theorem minmaxValue_infiniteActionPayoff :
    minmaxValue (fun _ : ℕ ↦ Bool) infiniteActionPayoff = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · have hmem : Measure.infinitePi fairCoinFamily ∈ productProbMeasures (fun _ : ℕ ↦ Bool) :=
      infinitePi_mem_productProbMeasures fairCoinFamily
    have hval : maxExpectedPayoff infiniteActionPayoff (Measure.infinitePi fairCoinFamily) =
        1 / 2 := by
      rw [maxExpectedPayoff_eq_iSup_slice measurable_infiniteActionPayoff]
      have hconst : ∀ a : ℕ × Bool,
          ∫ x, infiniteActionPayoff (a, x) ∂(Measure.infinitePi fairCoinFamily) = 1 / 2 := by
        rintro ⟨n, b⟩
        rw [integral_infiniteActionPayoff_infinitePi n b fairCoinFamily]
        cases b <;> simp [fairCoinFamily, Measure.real]
      simp_rw [hconst, ciSup_const]
    exact hval ▸ csInf_le
      (bddBelow_image_maxExpectedPayoff_productProbMeasures isBounded_range_infiniteActionPayoff)
      ⟨Measure.infinitePi fairCoinFamily, hmem, rfl⟩
  · refine le_csInf ((productProbMeasures_nonempty_iff.mpr fun _ ↦ inferInstance).image _) ?_
    rintro _ ⟨μ, ⟨σ, hσ, rfl⟩, rfl⟩
    let _ : ∀ i, IsProbabilityMeasure (σ i) := hσ
    have huniv : ({true} ∪ {false} : Set Bool) = Set.univ := by ext b; cases b <;> simp
    have hsum : (σ 0).real {true} + (σ 0).real {false} = 1 := by
      rw [← measureReal_union (by simp) (measurableSet_singleton false), huniv, probReal_univ]
    have hbdd := bddAbove_range_expectedPayoff isBounded_range_infiniteActionPayoff
      (Measure.infinitePi σ)
    rcases le_total (1 / 2 : ℝ) ((σ 0).real {true}) with htrue | hfalse
    · refine htrue.trans ?_
      rw [← integral_infiniteActionPayoff_infinitePi 0 true σ,
        ← integral_dirac_prod_eq (0, true) (Measure.infinitePi σ) measurable_infiniteActionPayoff]
      exact le_ciSup hbdd (0, true)
    · refine (show (1 / 2 : ℝ) ≤ (σ 0).real {false} by linarith).trans ?_
      rw [← integral_infiniteActionPayoff_infinitePi 0 false σ,
        ← integral_dirac_prod_eq (0, false) (Measure.infinitePi σ) measurable_infiniteActionPayoff]
      exact le_ciSup hbdd (0, false)

/-- For the infinite-action guessing game `ProbabilityTheory.infiniteActionPayoff`, player $0$'s
finitistic minmax value against eventually pure product strategies equals `1`. -/
theorem finitisticMinmaxValue_infiniteActionPayoff :
    finitisticMinmaxValue (fun _ : ℕ ↦ Bool) infiniteActionPayoff = 1 := by
  refine le_antisymm ?_ ?_
  · have hle : maxExpectedPayoff infiniteActionPayoff (Measure.dirac (fun _ ↦ false)) ≤ 1 := by
      rw [maxExpectedPayoff_dirac measurable_infiniteActionPayoff]
      refine ciSup_le fun a ↦ ?_
      by_cases hp : a.2 = false <;> simp [hp]
    exact (csInf_le (bddBelow_image_maxExpectedPayoff_eventuallyPureProbMeasures
      isBounded_range_infiniteActionPayoff)
      ⟨Measure.dirac (fun _ ↦ false), dirac_mem_eventuallyPureProbMeasures _, rfl⟩).trans hle
  · refine le_csInf ((eventuallyPureProbMeasures_nonempty_iff.mpr fun _ ↦ inferInstance).image _) ?_
    rintro _ ⟨μ, ⟨σ, hσ, hpure, rfl⟩, rfl⟩
    let _ : ∀ i, IsProbabilityMeasure (σ i) := hσ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (isEventuallyPureFamily_iff_eventually.mp hpure)
    obtain ⟨b, hb⟩ := hN N le_rfl
    have h1 : ∫ p, infiniteActionPayoff p ∂((Measure.dirac (N, b)).prod (Measure.infinitePi σ)) =
        1 := by
      rw [integral_dirac_prod_eq (N, b) (Measure.infinitePi σ) measurable_infiniteActionPayoff,
        integral_infiniteActionPayoff_infinitePi N b σ, hb]
      simp [Measure.real]
    exact h1 ▸ le_ciSup (bddAbove_range_expectedPayoff isBounded_range_infiniteActionPayoff
      (Measure.infinitePi σ)) (N, b)

/-- Strict separation $v < v^*$ for `ProbabilityTheory.infiniteActionPayoff` when player $0$'s
action set is countably infinite. -/
theorem minmaxValue_lt_finitisticMinmaxValue_infiniteActionPayoff :
    minmaxValue (fun _ : ℕ ↦ Bool) infiniteActionPayoff <
      finitisticMinmaxValue (fun _ : ℕ ↦ Bool) infiniteActionPayoff := by
  rw [minmaxValue_infiniteActionPayoff, finitisticMinmaxValue_infiniteActionPayoff]; norm_num

/-- Sharpness of the finiteness hypothesis on player $0$'s action set `A`: there exist a countably
infinite nonempty action space `A`, Polish Borel opponent action spaces `X i`, and a bounded
measurable payoff `u : A × (∀ i, X i) → ℝ` such that `minmaxValue X u < finitisticMinmaxValue X u`.
-/
theorem exists_infinite_action_minmaxValue_lt_finitisticMinmaxValue :
    ∃ (A : Type) (_ : MeasurableSpace A) (_ : Infinite A) (_ : Nonempty A)
      (X : ℕ → Type) (_ : ∀ i, TopologicalSpace (X i)) (_ : ∀ i, PolishSpace (X i))
      (_ : ∀ i, MeasurableSpace (X i)) (_ : ∀ i, BorelSpace (X i))
      (u : A × (∀ i, X i) → ℝ),
      Measurable u ∧ Bornology.IsBounded (Set.range u) ∧
      minmaxValue X u < finitisticMinmaxValue X u :=
  ⟨ℕ × Bool, inferInstance, inferInstance, inferInstance, fun _ ↦ Bool,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    infiniteActionPayoff, measurable_infiniteActionPayoff, isBounded_range_infiniteActionPayoff,
    minmaxValue_lt_finitisticMinmaxValue_infiniteActionPayoff⟩

end InfiniteActionCounterexample

/-! ### Decision Theory: Markov vs. eventually pure Markov payoffs -/

section DecisionTheoryMarkov

/-- The set of expected payoffs $\{\mathbb{E}_\sigma[u] \mid \sigma \in \Sigma\}$ achievable in an
infinite-horizon decision problem by Markov strategies (product probability measures). -/
noncomputable def markovPayoffSet (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)]
    (u : (∀ i, X i) → ℝ) : Set ℝ :=
  (fun μ ↦ ∫ x, u x ∂μ) '' productProbMeasures X

/-- Definitional unfolding of `ProbabilityTheory.markovPayoffSet`. -/
theorem markovPayoffSet_def (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)]
    (u : (∀ i, X i) → ℝ) :
    markovPayoffSet X u = (fun μ ↦ ∫ x, u x ∂μ) '' productProbMeasures X := rfl

/-- Membership characterization for `ProbabilityTheory.markovPayoffSet`. -/
@[simp, grind =]
theorem mem_markovPayoffSet_iff {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {u : (∀ i, X i) → ℝ} {r : ℝ} :
    r ∈ markovPayoffSet X u ↔ ∃ μ ∈ productProbMeasures X, ∫ x, u x ∂μ = r := Iff.rfl

/-- The set of expected payoffs $\{\mathbb{E}_\sigma[u] \mid \sigma \in \Sigma^*\}$ achievable in an
infinite-horizon decision problem by eventually pure Markov strategies. -/
noncomputable def eventuallyPureMarkovPayoffSet (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)]
    (u : (∀ i, X i) → ℝ) : Set ℝ :=
  (fun μ ↦ ∫ x, u x ∂μ) '' eventuallyPureProbMeasures X

/-- Definitional unfolding of `ProbabilityTheory.eventuallyPureMarkovPayoffSet`. -/
theorem eventuallyPureMarkovPayoffSet_def (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)]
    (u : (∀ i, X i) → ℝ) :
    eventuallyPureMarkovPayoffSet X u =
      (fun μ ↦ ∫ x, u x ∂μ) '' eventuallyPureProbMeasures X := rfl

/-- Membership characterization for `ProbabilityTheory.eventuallyPureMarkovPayoffSet`. -/
@[simp, grind =]
theorem mem_eventuallyPureMarkovPayoffSet_iff {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {u : (∀ i, X i) → ℝ} {r : ℝ} :
    r ∈ eventuallyPureMarkovPayoffSet X u ↔
      ∃ μ ∈ eventuallyPureProbMeasures X, ∫ x, u x ∂μ = r := Iff.rfl

/-- Over arbitrary coordinate measurable spaces, every expected payoff achievable by an eventually
pure Markov strategy is achievable by a Markov strategy. -/
theorem eventuallyPureMarkovPayoffSet_subset_markovPayoffSet
    (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)] (u : (∀ i, X i) → ℝ) :
    eventuallyPureMarkovPayoffSet X u ⊆ markovPayoffSet X u :=
  Set.image_mono (eventuallyPureProbMeasures_subset_productProbMeasures X)

/-- Single-stage randomization refinement: on a countable product of Polish Borel spaces, for any
bounded Borel measurable payoff `u`, the set of expected payoffs achievable by general Markov
strategies already coincides with the set of expected payoffs achievable by Markov strategies that
randomize at most at a single stage `n : ℕ`. -/
theorem markovPayoffSet_eq_singleCoordMeasure_payoffs
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {u : (∀ i, X i) → ℝ} (hu_meas : Measurable u)
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    markovPayoffSet X u =
      {r : ℝ | ∃ (x : ∀ i, X i) (n : ℕ) (τ : Measure (X n)) (_ : IsProbabilityMeasure τ),
        ∫ y, u y ∂(singleCoordMeasure n τ x) = r} := by
  ext r
  simp only [mem_markovPayoffSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨μ, ⟨σ, hσ, rfl⟩, rfl⟩
    let _ : ∀ i, IsProbabilityMeasure (σ i) := hσ
    obtain ⟨x, n, τ, hτ, -, hint⟩ := exists_singleCoordMeasure_integral_eq σ hu_meas hu_bdd
    exact ⟨x, n, τ, hτ, hint⟩
  · rintro ⟨x, n, τ, hτ, rfl⟩
    let _ : IsProbabilityMeasure τ := hτ
    exact ⟨singleCoordMeasure n τ x, eventuallyPureProbMeasures_subset_productProbMeasures X
      (singleCoordMeasure_mem_eventuallyPureProbMeasures n τ x), rfl⟩

/-- On a countable product of Polish Borel spaces, for every bounded Borel measurable payoff
`u : (∀ i, X i) → ℝ`, the set of expected payoffs achievable by eventually pure Markov strategies
equals the set of expected payoffs achievable by arbitrary Markov strategies. -/
theorem eventuallyPureMarkovPayoffSet_eq_markovPayoffSet
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {u : (∀ i, X i) → ℝ} (hu_meas : Measurable u)
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    eventuallyPureMarkovPayoffSet X u = markovPayoffSet X u := by
  refine Set.Subset.antisymm (eventuallyPureMarkovPayoffSet_subset_markovPayoffSet X u) ?_
  intro r hr
  rw [markovPayoffSet_eq_singleCoordMeasure_payoffs hu_meas hu_bdd] at hr
  obtain ⟨x, n, τ, hτ, rfl⟩ := hr
  let _ : IsProbabilityMeasure τ := hτ
  exact ⟨singleCoordMeasure n τ x, singleCoordMeasure_mem_eventuallyPureProbMeasures n τ x, rfl⟩

end DecisionTheoryMarkov

/-! ### Intended-domain non-vacuity witnesses on uncountable Polish product `ℕ → ℝ` -/

section RealDomainWitnesses

/-- Concrete continuous bounded payoff on `Bool × (ℕ → ℝ)` where player `0` chooses `true` to
receive `realSeqPayoff x` and `false` to receive `1 - realSeqPayoff x`. -/
def realGamePayoff (p : Bool × (ℕ → ℝ)) : ℝ :=
  if p.1 then realSeqPayoff p.2 else 1 - realSeqPayoff p.2

/-- Definitional unfolding of `ProbabilityTheory.realGamePayoff`. -/
theorem realGamePayoff_def :
    realGamePayoff = fun p : Bool × (ℕ → ℝ) ↦
      if p.1 then realSeqPayoff p.2 else 1 - realSeqPayoff p.2 := rfl

/-- Evaluation formula for `ProbabilityTheory.realGamePayoff`. -/
@[simp, grind =]
theorem realGamePayoff_apply (p : Bool × (ℕ → ℝ)) :
    realGamePayoff p = if p.1 then realSeqPayoff p.2 else 1 - realSeqPayoff p.2 := rfl

/-- `ProbabilityTheory.realGamePayoff` is continuous on `Bool × (ℕ → ℝ)`. -/
theorem continuous_realGamePayoff : Continuous realGamePayoff := by
  refine continuous_prod_of_discrete_left.mpr fun b ↦ ?_
  cases b
  · change Continuous fun x : ℕ → ℝ ↦ 1 - realSeqPayoff x
    exact continuous_const.sub continuous_realSeqPayoff
  · exact continuous_realSeqPayoff

/-- `ProbabilityTheory.realGamePayoff` is Borel measurable on `Bool × (ℕ → ℝ)`. -/
theorem measurable_realGamePayoff : Measurable realGamePayoff :=
  continuous_realGamePayoff.measurable

/-- `ProbabilityTheory.realGamePayoff` has bounded range contained in `[0, 1]`. -/
theorem isBounded_range_realGamePayoff :
    Bornology.IsBounded (Set.range realGamePayoff) := by
  refine (Metric.isBounded_Icc (0 : ℝ) 1).subset (Set.range_subset_iff.mpr fun ⟨b, x⟩ ↦ ?_)
  cases b <;> simp

/-- Concrete instantiation of minmax equality on the uncountable Polish Borel product `ℕ → ℝ` for
`ProbabilityTheory.realGamePayoff`. -/
theorem minmaxValue_realGamePayoff_eq_finitisticMinmaxValue :
    minmaxValue (fun _ : ℕ ↦ ℝ) realGamePayoff =
      finitisticMinmaxValue (fun _ : ℕ ↦ ℝ) realGamePayoff :=
  minmaxValue_eq_finitisticMinmaxValue measurable_realGamePayoff isBounded_range_realGamePayoff

private lemma not_countable_real : ¬ Countable ℝ := by
  intro hcnt
  have h0 : volume (Set.Icc (0 : ℝ) 1) = 0 := (Set.to_countable _).measure_zero volume
  rw [Real.volume_Icc] at h0; norm_num at h0

/-- Joint non-vacuity witness for the game-theoretic minmax theorem on uncountable Polish Borel
opponent spaces `ℕ → ℝ`, certifying nonemptiness of $\Sigma$ and $\Sigma^*$, measurability and
boundedness of `realGamePayoff`, genuine non-constancy of `maxExpectedPayoff realGamePayoff` across
`productProbMeasures`, and `minmaxValue = finitisticMinmaxValue`. -/
theorem exists_uncountable_polish_game_minmaxValue_eq :
    ∃ (A : Type) (_ : MeasurableSpace A) (_ : Finite A) (_ : Nonempty A)
      (X : ℕ → Type) (_ : ∀ i, TopologicalSpace (X i)) (_ : ∀ i, PolishSpace (X i))
      (_ : ∀ i, MeasurableSpace (X i)) (_ : ∀ i, BorelSpace (X i))
      (u : A × (∀ i, X i) → ℝ),
      (∀ i, ¬ Countable (X i)) ∧
      (productProbMeasures X).Nonempty ∧
      (eventuallyPureProbMeasures X).Nonempty ∧
      Measurable u ∧ Bornology.IsBounded (Set.range u) ∧
      (∃ μ₁ ∈ productProbMeasures X, ∃ μ₂ ∈ productProbMeasures X,
        maxExpectedPayoff u μ₁ ≠ maxExpectedPayoff u μ₂) ∧
      minmaxValue X u = finitisticMinmaxValue X u := by
  refine ⟨Bool, inferInstance, inferInstance, inferInstance, fun _ ↦ ℝ,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    realGamePayoff, fun _ ↦ not_countable_real,
    productProbMeasures_nonempty_iff.mpr fun _ ↦ inferInstance,
    eventuallyPureProbMeasures_nonempty_iff.mpr fun _ ↦ inferInstance,
    measurable_realGamePayoff, isBounded_range_realGamePayoff, ?_,
    minmaxValue_realGamePayoff_eq_finitisticMinmaxValue⟩
  have hmem (x : ℕ → ℝ) : Measure.dirac x ∈ productProbMeasures (fun _ : ℕ ↦ ℝ) :=
    eventuallyPureProbMeasures_subset_productProbMeasures _
      (dirac_mem_eventuallyPureProbMeasures x)
  refine ⟨Measure.dirac (fun _ ↦ 0), hmem _, Measure.dirac (fun _ ↦ 1 / 2), hmem _, ?_⟩
  have hbdd (x : ℕ → ℝ) : BddAbove (Set.range fun b : Bool ↦ realGamePayoff (b, x)) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hval₀ : maxExpectedPayoff realGamePayoff (Measure.dirac (fun _ ↦ 0)) = 1 := by
    rw [maxExpectedPayoff_dirac measurable_realGamePayoff]
    refine le_antisymm (ciSup_le fun b ↦ ?_) ?_
    · cases b <;> norm_num [realGamePayoff_apply, realSeqPayoff_apply]
    · exact (show realGamePayoff (false, fun _ ↦ 0) = 1 by
        norm_num [realGamePayoff_apply, realSeqPayoff_apply]) ▸ le_ciSup (hbdd _) false
  have hval₁ : maxExpectedPayoff realGamePayoff (Measure.dirac (fun _ ↦ 1 / 2)) = 1 / 2 := by
    rw [maxExpectedPayoff_dirac measurable_realGamePayoff]
    have hconst : ∀ b : Bool, realGamePayoff (b, fun _ ↦ 1 / 2) = 1 / 2 := fun b ↦ by
      cases b <;> norm_num [realGamePayoff_apply, realSeqPayoff_apply]
    simp_rw [hconst, ciSup_const]
  rw [hval₀, hval₁]; norm_num

/-- Concrete instantiation of the Decision Theory Markov payoff theorem on the uncountable Polish
Borel product `ℕ → ℝ` for `ProbabilityTheory.realSeqPayoff`. -/
theorem markovPayoffSet_realSeqPayoff_eq_eventuallyPureMarkovPayoffSet :
    markovPayoffSet (fun _ : ℕ ↦ ℝ) realSeqPayoff =
      eventuallyPureMarkovPayoffSet (fun _ : ℕ ↦ ℝ) realSeqPayoff :=
  (eventuallyPureMarkovPayoffSet_eq_markovPayoffSet
    measurable_realSeqPayoff isBounded_range_realSeqPayoff).symm

/-- Joint non-vacuity witness for the Decision Theory Markov payoff theorem on `ℕ → ℝ`, certifying
uncountability of each stage action space, equality of the Markov and eventually pure Markov payoff
sets, and nontriviality via distinct achievable payoffs `0` and `1`. -/
theorem exists_uncountable_polish_markovPayoffSet_eq :
    ∃ (X : ℕ → Type) (_ : ∀ i, TopologicalSpace (X i)) (_ : ∀ i, PolishSpace (X i))
      (_ : ∀ i, MeasurableSpace (X i)) (_ : ∀ i, BorelSpace (X i))
      (u : (∀ i, X i) → ℝ),
      (∀ i, ¬ Countable (X i)) ∧
      Continuous u ∧ Measurable u ∧ Bornology.IsBounded (Set.range u) ∧
      markovPayoffSet X u = eventuallyPureMarkovPayoffSet X u ∧
      (0 : ℝ) ∈ eventuallyPureMarkovPayoffSet X u ∧
      (1 : ℝ) ∈ eventuallyPureMarkovPayoffSet X u := by
  refine ⟨fun _ ↦ ℝ, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, realSeqPayoff, fun _ ↦ not_countable_real,
    continuous_realSeqPayoff, measurable_realSeqPayoff, isBounded_range_realSeqPayoff,
    markovPayoffSet_realSeqPayoff_eq_eventuallyPureMarkovPayoffSet, ?_, ?_⟩
  · refine ⟨Measure.dirac (fun _ ↦ (0 : ℝ)), dirac_mem_eventuallyPureProbMeasures _, ?_⟩
    dsimp only
    rw [integral_dirac' realSeqPayoff _ measurable_realSeqPayoff.stronglyMeasurable]
    norm_num [realSeqPayoff_apply]
  · refine ⟨Measure.dirac (fun _ ↦ (1 : ℝ)), dirac_mem_eventuallyPureProbMeasures _, ?_⟩
    dsimp only
    rw [integral_dirac' realSeqPayoff _ measurable_realSeqPayoff.stronglyMeasurable]
    norm_num [realSeqPayoff_apply]

end RealDomainWitnesses

end Papers.«arxiv_2404_07028»
