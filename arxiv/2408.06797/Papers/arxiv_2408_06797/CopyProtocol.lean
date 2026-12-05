module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Laurens Walleghem,
"Stunned by Sleeping Beauty: How Prince Probability updates his forecast upon
their fateful encounter", arXiv:2408.06797 (v1),
https://arxiv.org/abs/2408.06797. Original paper copyright (c) 2024 Laurens
Walleghem, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2408.06797/README.md.
-/

public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Measure.Real

/-!
# The Copy-Sleeping-Beauty Protocol and Unfair-Coin Bayesian Updating

This module formalizes the copy-Sleeping-Beauty variation and its multi-lab and unfair-coin
generalizations under standard Lean axioms on the finite sample space
`Bool × Finset (Fin M) × Fin M` for `M` sealed laboratories (`2 ≤ M`):

* `ω.1 : Bool` records the coin outcome (`true` for Heads with prior probability `h`, `false` for
  Tails with prior probability `1 - h`);
* `ω.2.1 : Finset (Fin M)` records the subset of sealed laboratories occupied by a Sleeping Beauty
  (one uniformly chosen laboratory under Heads, and two distinct uniformly chosen laboratories
  under Tails; when `M = 2`, both laboratories are occupied under Tails);
* `ω.2.2 : Fin M` records the sealed laboratory independently opened uniformly at random by the
  outsider Prince Probability.

## Main declarations

* `Papers.arxiv_2408_06797.copySBMeasure`: joint probability law of the `M`-laboratory
  copy-Sleeping-Beauty protocol with Heads bias `h`, together with
  `Papers.arxiv_2408_06797.copySBMeasure_def`,
  `Papers.arxiv_2408_06797.copySBMeasure_eq_map_prodAssoc`, and
  `Papers.arxiv_2408_06797.isProbabilityMeasure_copySBMeasure`.
* `Papers.arxiv_2408_06797.copyHeadsEvent`, `Papers.arxiv_2408_06797.copyTailsEvent`,
  `Papers.arxiv_2408_06797.princeFindsSB`, `Papers.arxiv_2408_06797.princeFindsHeadsSB`,
  `Papers.arxiv_2408_06797.princeFindsNoSB`, `Papers.arxiv_2408_06797.labOccupied`,
  `Papers.arxiv_2408_06797.princeOpensLab`: canonical events of the copy-Sleeping-Beauty
  experiment.
* `Papers.arxiv_2408_06797.copySBMeasure_real_copyHeadsEvent`,
  `Papers.arxiv_2408_06797.copySBMeasure_real_copyTailsEvent`,
  `Papers.arxiv_2408_06797.cond_copyHeadsEvent_real_princeFindsSB`,
  `Papers.arxiv_2408_06797.cond_copyTailsEvent_real_princeFindsSB`,
  `Papers.arxiv_2408_06797.copySBMeasure_real_princeFindsHeadsSB`,
  `Papers.arxiv_2408_06797.copySBMeasure_real_princeFindsSB`: prior credences, likelihoods, and
  marginal probabilities of encountering Sleeping Beauty.
* `Papers.arxiv_2408_06797.cond_princeFindsSB_real_copyHeadsEvent`,
  `Papers.arxiv_2408_06797.cond_princeFindsSB_real_princeFindsHeadsSB`: general posterior credence
  `h / (h + 2 * (1 - h))` upon encountering Sleeping Beauty, independent of `M ≥ 2`.
* `Papers.arxiv_2408_06797.copySBMeasure_two_half_real_princeFindsSB`,
  `Papers.arxiv_2408_06797.copySBMeasure_two_half_real_princeFindsHeadsSB`,
  `Papers.arxiv_2408_06797.cond_princeFindsSB_two_half_real_copyHeadsEvent`,
  `Papers.arxiv_2408_06797.cond_princeFindsSB_two_half_real_princeFindsHeadsSB`,
  `Papers.arxiv_2408_06797.cond_princeFindsSB_two_half_lt_prior`: two-laboratory fair-coin
  probabilities (`3 / 4`, `1 / 4`, posterior `1 / 3 < 1 / 2`).
* `Papers.arxiv_2408_06797.cond_princeFindsNoSB_real_copyHeadsEvent`,
  `Papers.arxiv_2408_06797.cond_princeFindsNoSB_two_real_copyHeadsEvent`,
  `Papers.arxiv_2408_06797.cond_princeFindsNoSB_half_real_copyHeadsEvent`,
  `Papers.arxiv_2408_06797.half_lt_cond_princeFindsNoSB_half_real_copyHeadsEvent`,
  `Papers.arxiv_2408_06797.cond_princeFindsNoSB_half_real_copyHeadsEvent_lt_one`,
  `Papers.arxiv_2408_06797.cond_princeFindsNoSB_half_strictAnti`: posterior credence in Heads upon
  opening an empty laboratory (`1` for `M = 2`, strictly in `(1 / 2, 1)` for `M > 2` with a fair
  coin, and strictly decreasing in `M`).
* `Papers.arxiv_2408_06797.cond_copyHeadsEvent_real_labOccupied`,
  `Papers.arxiv_2408_06797.cond_copyTailsEvent_real_labOccupied`,
  `Papers.arxiv_2408_06797.cond_labOccupied_real_copyHeadsEvent`,
  `Papers.arxiv_2408_06797.cond_labOccupied_real_copyTailsEvent`,
  `Papers.arxiv_2408_06797.cond_labOccupied_two_half_real_copyTailsEvent`,
  `Papers.arxiv_2408_06797.cond_labOccupied_two_half_real_copyHeadsEvent`,
  `Papers.arxiv_2408_06797.cond_labOccupied_inter_princeOpensLab_real_copyHeadsEvent`,
  `Papers.arxiv_2408_06797.cond_princeFindsSB_eq_cond_labOccupied_real_copyHeadsEvent`: Sleeping
  Beauty's self-locating conditioning in a designated laboratory, invariance under Prince
  Probability's visit, and agreement of credences upon meeting.
* `Papers.arxiv_2408_06797.copySBMeasure_two_quarter_real_princeFindsSB`,
  `Papers.arxiv_2408_06797.copySBMeasure_two_quarter_real_princeFindsHeadsSB`,
  `Papers.arxiv_2408_06797.cond_princeFindsSB_two_quarter_real_copyHeadsEvent`,
  `Papers.arxiv_2408_06797.cond_princeFindsSB_two_quarter_real_princeFindsHeadsSB`: unfair-coin
  probabilities for `h = 1 / 4` (`7 / 8`, `1 / 8`, posterior `1 / 7`).

## Source correspondence

* Laurens Walleghem, *Stunned by Sleeping Beauty: How Prince Probability updates his forecast upon
  their fateful encounter*, `arXiv:2408.06797v1` (`main.tex`),
  Section 3 (`\label{sec:SB_variations}`):
  * Section 3.1 (`\label{sec:copy_SB}`, lines 267--372): Eqs. (10)--(12) for Prince Probability's
    perspective, lines 328--331 for empty-laboratory updating with two or more laboratories,
    Eqs. (13)--(16) for Sleeping Beauty's perspective in a designated laboratory, and lines
    337--372 for meeting invariance and agreement upon meeting.
  * Section 3.2 (`\label{sec:unfair_coin}`, lines 378--390): Footnote 6 (multi-laboratory
    invariance of the posterior upon finding Sleeping Beauty) and Eqs. (17)--(19) for the unfair
    coin with Heads probability `1 / 4`.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2408_06797

/-! ### Probability space and canonical events -/

/-- Joint probability measure of the `M`-laboratory copy-Sleeping-Beauty experiment with Heads
probability `h`: with weight `h` the coin lands Heads (`true`) and `1` uniformly random laboratory
among `Fin M` is occupied, with weight `1 - h` the coin lands Tails (`false`) and `2` distinct
uniformly random laboratories among `Fin M` are occupied, and independently Prince Probability
selects a laboratory uniformly from `Set.univ : Set (Fin M)`. -/
noncomputable def copySBMeasure (M : ℕ) (h : ℝ) :
    Measure (Bool × Finset (Fin M) × Fin M) :=
  ENNReal.ofReal h • (Measure.dirac true).prod
      ((ProbabilityTheory.uniformOn {S : Finset (Fin M) | S.card = 1}).prod
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin M)))) +
    ENNReal.ofReal (1 - h) • (Measure.dirac false).prod
      ((ProbabilityTheory.uniformOn {S : Finset (Fin M) | S.card = 2}).prod
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin M))))

/-- Explicit unfolding equation for `copySBMeasure`. -/
theorem copySBMeasure_def (M : ℕ) (h : ℝ) :
    copySBMeasure M h =
      ENNReal.ofReal h • (Measure.dirac true).prod
          ((ProbabilityTheory.uniformOn {S : Finset (Fin M) | S.card = 1}).prod
            (ProbabilityTheory.uniformOn (Set.univ : Set (Fin M)))) +
        ENNReal.ofReal (1 - h) • (Measure.dirac false).prod
          ((ProbabilityTheory.uniformOn {S : Finset (Fin M) | S.card = 2}).prod
            (ProbabilityTheory.uniformOn (Set.univ : Set (Fin M)))) := by
  rfl

/-- Representation of `copySBMeasure` as the pushforward along product associativity of the joint
coin-and-occupancy law tensored with Prince Probability's uniform laboratory choice. -/
theorem copySBMeasure_eq_map_prodAssoc (M : ℕ) (h : ℝ) :
    copySBMeasure M h =
      Measure.map MeasurableEquiv.prodAssoc
        (((ENNReal.ofReal h • (Measure.dirac true).prod
            (ProbabilityTheory.uniformOn {S : Finset (Fin M) | S.card = 1})) +
          (ENNReal.ofReal (1 - h) • (Measure.dirac false).prod
            (ProbabilityTheory.uniformOn {S : Finset (Fin M) | S.card = 2}))).prod
          (ProbabilityTheory.uniformOn (Set.univ : Set (Fin M)))) := by
  have _ : IsFiniteMeasure (ENNReal.ofReal h • (Measure.dirac true).prod
      (ProbabilityTheory.uniformOn {S : Finset (Fin M) | S.card = 1})) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have _ : IsFiniteMeasure (ENNReal.ofReal (1 - h) • (Measure.dirac false).prod
      (ProbabilityTheory.uniformOn {S : Finset (Fin M) | S.card = 2})) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.map_add _ _ MeasurableEquiv.prodAssoc.measurable,
    Measure.map_smul _ MeasurableEquiv.prodAssoc.measurable.aemeasurable,
    Measure.map_smul _ MeasurableEquiv.prodAssoc.measurable.aemeasurable,
    Measure.prodAssoc_prod, Measure.prodAssoc_prod, copySBMeasure_def]

/-- The measure `copySBMeasure M h` is finite for all parameters `M` and `h`. -/
instance instIsFiniteMeasureCopySBMeasure (M : ℕ) (h : ℝ) :
    IsFiniteMeasure (copySBMeasure M h) := by
  refine ⟨?_⟩
  rw [copySBMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

/-- The event that the coin toss lands Heads (`true`) in the `M`-laboratory copy-Sleeping-Beauty
experiment. -/
def copyHeadsEvent (M : ℕ) : Set (Bool × Finset (Fin M) × Fin M) :=
  {ω | ω.1 = true}

/-- Explicit definition of `copyHeadsEvent`. -/
theorem copyHeadsEvent_def (M : ℕ) : copyHeadsEvent M = {ω | ω.1 = true} := by rfl

@[simp, grind =]
theorem mem_copyHeadsEvent_iff {M : ℕ} {ω : Bool × Finset (Fin M) × Fin M} :
    ω ∈ copyHeadsEvent M ↔ ω.1 = true := by rfl

/-- The event that the coin toss lands Tails (`false`) in the `M`-laboratory copy-Sleeping-Beauty
experiment. -/
def copyTailsEvent (M : ℕ) : Set (Bool × Finset (Fin M) × Fin M) :=
  {ω | ω.1 = false}

/-- Explicit definition of `copyTailsEvent`. -/
theorem copyTailsEvent_def (M : ℕ) : copyTailsEvent M = {ω | ω.1 = false} := by rfl

@[simp, grind =]
theorem mem_copyTailsEvent_iff {M : ℕ} {ω : Bool × Finset (Fin M) × Fin M} :
    ω ∈ copyTailsEvent M ↔ ω.1 = false := by rfl

@[simp]
theorem compl_copyHeadsEvent (M : ℕ) : (copyHeadsEvent M)ᶜ = copyTailsEvent M := by
  ext ω; simp

@[simp]
theorem compl_copyTailsEvent (M : ℕ) : (copyTailsEvent M)ᶜ = copyHeadsEvent M := by
  ext ω; simp

/-- The event that Prince Probability opens a laboratory occupied by a Sleeping Beauty. -/
def princeFindsSB (M : ℕ) : Set (Bool × Finset (Fin M) × Fin M) :=
  {ω | ω.2.2 ∈ ω.2.1}

/-- Explicit definition of `princeFindsSB`. -/
theorem princeFindsSB_def (M : ℕ) : princeFindsSB M = {ω | ω.2.2 ∈ ω.2.1} := by rfl

@[simp, grind =]
theorem mem_princeFindsSB_iff {M : ℕ} {ω : Bool × Finset (Fin M) × Fin M} :
    ω ∈ princeFindsSB M ↔ ω.2.2 ∈ ω.2.1 := by rfl

/-- The joint event that the coin lands Heads and Prince Probability opens a laboratory occupied by
Sleeping Beauty. -/
def princeFindsHeadsSB (M : ℕ) : Set (Bool × Finset (Fin M) × Fin M) :=
  copyHeadsEvent M ∩ princeFindsSB M

/-- Explicit definition of `princeFindsHeadsSB`. -/
theorem princeFindsHeadsSB_def (M : ℕ) :
    princeFindsHeadsSB M = copyHeadsEvent M ∩ princeFindsSB M := by rfl

@[simp, grind =]
theorem mem_princeFindsHeadsSB_iff {M : ℕ} {ω : Bool × Finset (Fin M) × Fin M} :
    ω ∈ princeFindsHeadsSB M ↔ ω.1 = true ∧ ω.2.2 ∈ ω.2.1 := by rfl

/-- The event that Prince Probability opens an unoccupied laboratory. -/
def princeFindsNoSB (M : ℕ) : Set (Bool × Finset (Fin M) × Fin M) :=
  (princeFindsSB M)ᶜ

/-- Explicit definition of `princeFindsNoSB`. -/
theorem princeFindsNoSB_def (M : ℕ) : princeFindsNoSB M = (princeFindsSB M)ᶜ := by rfl

@[simp, grind =]
theorem mem_princeFindsNoSB_iff {M : ℕ} {ω : Bool × Finset (Fin M) × Fin M} :
    ω ∈ princeFindsNoSB M ↔ ω.2.2 ∉ ω.2.1 := by rfl

/-- The event that a specific sealed laboratory `lab` is occupied by a Sleeping Beauty. -/
def labOccupied (M : ℕ) (lab : Fin M) : Set (Bool × Finset (Fin M) × Fin M) :=
  {ω | lab ∈ ω.2.1}

/-- Explicit definition of `labOccupied`. -/
theorem labOccupied_def (M : ℕ) (lab : Fin M) : labOccupied M lab = {ω | lab ∈ ω.2.1} := by rfl

@[simp, grind =]
theorem mem_labOccupied_iff {M : ℕ} {lab : Fin M} {ω : Bool × Finset (Fin M) × Fin M} :
    ω ∈ labOccupied M lab ↔ lab ∈ ω.2.1 := by rfl

/-- The event that Prince Probability chooses to open the specific laboratory `lab`. -/
def princeOpensLab (M : ℕ) (lab : Fin M) : Set (Bool × Finset (Fin M) × Fin M) :=
  {ω | ω.2.2 = lab}

/-- Explicit definition of `princeOpensLab`. -/
theorem princeOpensLab_def (M : ℕ) (lab : Fin M) :
    princeOpensLab M lab = {ω | ω.2.2 = lab} := by rfl

@[simp, grind =]
theorem mem_princeOpensLab_iff {M : ℕ} {lab : Fin M} {ω : Bool × Finset (Fin M) × Fin M} :
    ω ∈ princeOpensLab M lab ↔ ω.2.2 = lab := by rfl

/-! ### Private combinatorial and measure-evaluation helpers -/

private lemma cardSet_eq_coe_powersetCard (M k : ℕ) :
    {S : Finset (Fin M) | S.card = k} =
      (((Finset.univ : Finset (Fin M)).powersetCard k : Finset (Finset (Fin M))) :
        Set (Finset (Fin M))) := by
  ext S
  simp [Finset.mem_powersetCard]

private lemma isProbabilityMeasure_uniformOn_card {M k : ℕ} (hk : k ≤ M) :
    IsProbabilityMeasure (uniformOn {S : Finset (Fin M) | S.card = k}) := by
  have hfin : ({S : Finset (Fin M) | S.card = k}).Finite := Set.toFinite _
  have hcard : 0 < ((Finset.univ : Finset (Fin M)).powersetCard k).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hk
  have hne : ({S : Finset (Fin M) | S.card = k}).Nonempty := by
    rw [cardSet_eq_coe_powersetCard, Finset.coe_nonempty]
    exact Finset.card_pos.mp hcard
  exact isProbabilityMeasure_uniformOn hfin hne

private lemma isProbabilityMeasure_branchProd {M k : ℕ} (hM : 1 ≤ M) (hk : k ≤ M) :
    IsProbabilityMeasure
      ((uniformOn {S : Finset (Fin M) | S.card = k}).prod
        (uniformOn (Set.univ : Set (Fin M)))) := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have _ : IsProbabilityMeasure (uniformOn {S : Finset (Fin M) | S.card = k}) :=
    isProbabilityMeasure_uniformOn_card hk
  infer_instance

/-- When there are at least two laboratories (`2 ≤ M`) and `h ∈ [0, 1]`, `copySBMeasure M h` is a
probability measure. -/
theorem isProbabilityMeasure_copySBMeasure {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    IsProbabilityMeasure (copySBMeasure M h) := by
  have hM₁ : 1 ≤ M := by omega
  have _ := isProbabilityMeasure_branchProd hM₁ hM₁
  have _ := isProbabilityMeasure_branchProd hM₁ hM
  refine ⟨?_⟩
  rw [copySBMeasure_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hh₀ (sub_nonneg.mpr hh₁), add_sub_cancel, ENNReal.ofReal_one]

private lemma cond_real_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {s t : Set Ω} (ht : MeasurableSet t) :
    (μ[|s]).real t = μ.real (s ∩ t) / μ.real s := by
  rw [measureReal_def, cond_apply' ht, ENNReal.toReal_mul, ENNReal.toReal_inv,
    measureReal_def, measureReal_def, div_eq_inv_mul]

private lemma copySBMeasure_real_eq {M : ℕ} {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1)
    (E : Set (Bool × Finset (Fin M) × Fin M)) :
    (copySBMeasure M h).real E =
      h * (((uniformOn {S : Finset (Fin M) | S.card = 1}).prod
            (uniformOn (Set.univ : Set (Fin M)))).real (Prod.mk true ⁻¹' E)) +
        (1 - h) * (((uniformOn {S : Finset (Fin M) | S.card = 2}).prod
            (uniformOn (Set.univ : Set (Fin M)))).real (Prod.mk false ⁻¹' E)) := by
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  let ν₁ := (uniformOn {S : Finset (Fin M) | S.card = 1}).prod
    (uniformOn (Set.univ : Set (Fin M)))
  let ν₂ := (uniformOn {S : Finset (Fin M) | S.card = 2}).prod
    (uniformOn (Set.univ : Set (Fin M)))
  have h1 : (Measure.dirac true).prod ν₁ E = ν₁ (Prod.mk true ⁻¹' E) := by
    rw [Measure.prod_apply hE, lintegral_dirac' _ (measurable_measure_prodMk_left hE)]
  have h2 : (Measure.dirac false).prod ν₂ E = ν₂ (Prod.mk false ⁻¹' E) := by
    rw [Measure.prod_apply hE, lintegral_dirac' _ (measurable_measure_prodMk_left hE)]
  have hfin₁ : ENNReal.ofReal h * ν₁ (Prod.mk true ⁻¹' E) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hfin₂ : ENNReal.ofReal (1 - h) * ν₂ (Prod.mk false ⁻¹' E) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [measureReal_def, copySBMeasure_def, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, h1, h2, ENNReal.toReal_add hfin₁ hfin₂,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hh₀,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hh₁), ← measureReal_def, ← measureReal_def]

private lemma card_filter_mem_powersetCard_eq {M k : ℕ} (lab₀ lab : Fin M) :
    (((Finset.univ : Finset (Fin M)).powersetCard k).filter (lab₀ ∈ ·)).card =
      (((Finset.univ : Finset (Fin M)).powersetCard k).filter (lab ∈ ·)).card := by
  let σ : Fin M ≃ Fin M := Equiv.swap lab₀ lab
  refine Finset.card_bij (fun S _ ↦ S.map σ.toEmbedding) ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard_univ] at hS ⊢
    refine ⟨by rw [Finset.card_map, hS.1], ?_⟩
    rw [Finset.mem_map]
    exact ⟨lab₀, hS.2, Equiv.swap_apply_left lab₀ lab⟩
  · intro S₁ _ S₂ _ hEq
    exact Finset.map_injective σ.toEmbedding hEq
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard_univ] at hT
    refine ⟨T.map σ.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard_univ, Finset.card_map]
      refine ⟨hT.1, ?_⟩
      rw [Finset.mem_map]
      exact ⟨lab, hT.2, Equiv.swap_apply_right lab₀ lab⟩
    · ext x
      simp [σ]

private lemma mul_card_filter_mem_powersetCard (M k : ℕ) (lab₀ : Fin M) :
    M * (((Finset.univ : Finset (Fin M)).powersetCard k).filter (lab₀ ∈ ·)).card =
      ((Finset.univ : Finset (Fin M)).powersetCard k).card * k := by
  let P := (Finset.univ : Finset (Fin M)).powersetCard k
  have hconst : ∑ lab : Fin M, (P.filter (lab ∈ ·)).card =
      M * (P.filter (lab₀ ∈ ·)).card := by
    calc
      ∑ lab : Fin M, (P.filter (lab ∈ ·)).card
        = ∑ _lab : Fin M, (P.filter (lab₀ ∈ ·)).card :=
            Finset.sum_congr rfl fun lab _ ↦ (card_filter_mem_powersetCard_eq lab₀ lab).symm
      _ = M * (P.filter (lab₀ ∈ ·)).card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hdouble : ∑ lab : Fin M, (P.filter (lab ∈ ·)).card = P.card * k := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      ∑ S ∈ P, ∑ lab : Fin M, (if lab ∈ S then 1 else 0)
        = ∑ S ∈ P, S.card := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ _S ∈ P, k := by
            refine Finset.sum_congr rfl fun S hS ↦ ?_
            exact (Finset.mem_powersetCard_univ.mp hS)
      _ = P.card * k := by rw [Finset.sum_const, smul_eq_mul]
  exact hconst.symm.trans hdouble

private lemma uniformOn_card_mem_lab {M k : ℕ} (hk : k ≤ M) (lab : Fin M) :
    uniformOn {S : Finset (Fin M) | S.card = k} {S | lab ∈ S} = (k : ℝ≥0∞) / M := by
  have hM₀ : 0 < M := Fin.pos lab
  let P : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard k
  let Q : Finset (Finset (Fin M)) := Finset.univ.filter (lab ∈ ·)
  have hQ : (Q : Set (Finset (Fin M))) = {S | lab ∈ S} := by
    ext S
    simp [Q]
  have hPQ : P ∩ Q = P.filter (lab ∈ ·) := by
    ext S
    simp [P, Q]
  rw [cardSet_eq_coe_powersetCard, ← hQ, uniformOn_apply_finset, hPQ]
  have hPpos : 0 < P.card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hk
  have hrel : (M : ℝ≥0∞) * ((P.filter (lab ∈ ·)).card : ℝ≥0∞) =
      (P.card : ℝ≥0∞) * (k : ℝ≥0∞) := by
    exact_mod_cast mul_card_filter_mem_powersetCard M k lab
  rw [ENNReal.div_eq_div_iff (by positivity) (ENNReal.natCast_ne_top _)
    (by positivity) (ENNReal.natCast_ne_top _)]
  exact hrel

private lemma branchProd_real_mem {M k : ℕ} (hM : 1 ≤ M) (hk : k ≤ M) :
    (((uniformOn {S : Finset (Fin M) | S.card = k}).prod
        (uniformOn (Set.univ : Set (Fin M)))).real
      {p : Finset (Fin M) × Fin M | p.2 ∈ p.1}) = (k : ℝ) / (M : ℝ) := by
  have hM₀ : (M : ℝ≥0∞) ≠ 0 := by positivity
  have _ : IsProbabilityMeasure (uniformOn {S : Finset (Fin M) | S.card = k}) :=
    isProbabilityMeasure_uniformOn_card hk
  have hA : MeasurableSet {p : Finset (Fin M) × Fin M | p.2 ∈ p.1} := MeasurableSet.of_discrete
  have hslice (S : Finset (Fin M)) :
      uniformOn (Set.univ : Set (Fin M)) (Prod.mk S ⁻¹' {p | p.2 ∈ p.1}) =
        (S.card : ℝ≥0∞) / M := by
    have hpre : Prod.mk S ⁻¹' {p : Finset (Fin M) × Fin M | p.2 ∈ p.1} = (S : Set (Fin M)) := by
      ext x
      simp
    rw [hpre, ← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter,
      Finset.card_univ, Fintype.card_fin]
  have hae : ∀ᵐ S ∂(uniformOn {S : Finset (Fin M) | S.card = k}),
      (S.card : ℝ≥0∞) / M = (k : ℝ≥0∞) / M := by
    filter_upwards [ae_cond_mem (MeasurableSet.of_discrete :
      MeasurableSet {S : Finset (Fin M) | S.card = k})] with S hS
    rw [hS]
  have heval : ((uniformOn {S : Finset (Fin M) | S.card = k}).prod
      (uniformOn (Set.univ : Set (Fin M)))) {p | p.2 ∈ p.1} = (k : ℝ≥0∞) / M := by
    rw [Measure.prod_apply hA]
    simp_rw [hslice]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  rw [measureReal_def, heval, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma branchProd_real_labOccupied {M k : ℕ} (hk : k ≤ M) (lab : Fin M) :
    (((uniformOn {S : Finset (Fin M) | S.card = k}).prod
        (uniformOn (Set.univ : Set (Fin M)))).real
      {p : Finset (Fin M) × Fin M | lab ∈ p.1}) = (k : ℝ) / (M : ℝ) := by
  have _ : Nonempty (Fin M) := ⟨lab⟩
  have hset : {p : Finset (Fin M) × Fin M | lab ∈ p.1} =
      {S : Finset (Fin M) | lab ∈ S} ×ˢ (Set.univ : Set (Fin M)) := by
    ext p
    simp
  rw [measureReal_def, hset, Measure.prod_prod, measure_univ, mul_one,
    uniformOn_card_mem_lab hk lab, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

private lemma branchProd_real_labOccupied_inter_opens {M k : ℕ} (hk : k ≤ M) (lab : Fin M) :
    (((uniformOn {S : Finset (Fin M) | S.card = k}).prod
        (uniformOn (Set.univ : Set (Fin M)))).real
      {p : Finset (Fin M) × Fin M | lab ∈ p.1 ∧ p.2 = lab}) =
        ((k : ℝ) / (M : ℝ)) * (1 / (M : ℝ)) := by
  have hset : {p : Finset (Fin M) × Fin M | lab ∈ p.1 ∧ p.2 = lab} =
      {S : Finset (Fin M) | lab ∈ S} ×ˢ ({lab} : Set (Fin M)) := by
    ext p
    simp
  have huniv : uniformOn (Set.univ : Set (Fin M)) ({lab} : Set (Fin M)) = 1 / M := by
    rw [← Finset.coe_univ, ← Finset.coe_singleton, uniformOn_apply_finset,
      Finset.univ_inter, Finset.card_singleton, Finset.card_univ, Fintype.card_fin, Nat.cast_one]
  rw [measureReal_def, hset, Measure.prod_prod, uniformOn_card_mem_lab hk lab, huniv,
    ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-! ### Prior credences -/

/-- Prior probability of Heads in the `M`-laboratory copy-Sleeping-Beauty experiment (`2 ≤ M`,
`0 ≤ h ≤ 1`). -/
theorem copySBMeasure_real_copyHeadsEvent {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    (copySBMeasure M h).real (copyHeadsEvent M) = h := by
  have hM₁ : 1 ≤ M := by omega
  have _ := isProbabilityMeasure_branchProd hM₁ hM₁
  have htrue : Prod.mk true ⁻¹' copyHeadsEvent M = Set.univ := by ext p; simp
  have hfalse : Prod.mk false ⁻¹' copyHeadsEvent M = ∅ := by ext p; simp
  rw [copySBMeasure_real_eq hh₀ hh₁, htrue, hfalse, probReal_univ, measureReal_empty]
  ring

/-- Prior probability of Heads for a fair coin (`h = 1 / 2`) in the `M`-laboratory
copy-Sleeping-Beauty experiment (`2 ≤ M`). -/
theorem copySBMeasure_half_real_copyHeadsEvent {M : ℕ} (hM : 2 ≤ M) :
    (copySBMeasure M (1 / 2)).real (copyHeadsEvent M) = 1 / 2 :=
  copySBMeasure_real_copyHeadsEvent hM (by norm_num) (by norm_num)

/-- Prior probability of Tails in the `M`-laboratory copy-Sleeping-Beauty experiment (`2 ≤ M`,
`0 ≤ h ≤ 1`). -/
theorem copySBMeasure_real_copyTailsEvent {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    (copySBMeasure M h).real (copyTailsEvent M) = 1 - h := by
  have hM₁ : 1 ≤ M := by omega
  have _ := isProbabilityMeasure_branchProd hM₁ hM
  have htrue : Prod.mk true ⁻¹' copyTailsEvent M = ∅ := by ext p; simp
  have hfalse : Prod.mk false ⁻¹' copyTailsEvent M = Set.univ := by ext p; simp
  rw [copySBMeasure_real_eq hh₀ hh₁, htrue, hfalse, measureReal_empty, probReal_univ]
  ring

/-- Prior probability of Tails for a fair coin (`h = 1 / 2`) in the `M`-laboratory
copy-Sleeping-Beauty experiment (`2 ≤ M`). -/
theorem copySBMeasure_half_real_copyTailsEvent {M : ℕ} (hM : 2 ≤ M) :
    (copySBMeasure M (1 / 2)).real (copyTailsEvent M) = 1 / 2 := by
  rw [copySBMeasure_real_copyTailsEvent hM (by norm_num) (by norm_num)]
  norm_num

/-! ### Prince Probability's likelihoods and marginals -/

/-- Joint probability that the coin lands Heads and Prince Probability opens an occupied
laboratory (`2 ≤ M`, `0 ≤ h ≤ 1`). -/
theorem copySBMeasure_real_princeFindsHeadsSB {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    (copySBMeasure M h).real (princeFindsHeadsSB M) = h / (M : ℝ) := by
  have hM₁ : 1 ≤ M := by omega
  have htrue : Prod.mk true ⁻¹' princeFindsHeadsSB M =
      {p : Finset (Fin M) × Fin M | p.2 ∈ p.1} := by ext p; simp
  have hfalse : Prod.mk false ⁻¹' princeFindsHeadsSB M = ∅ := by ext p; simp
  rw [copySBMeasure_real_eq hh₀ hh₁, htrue, hfalse, branchProd_real_mem hM₁ hM₁,
    measureReal_empty]
  ring

/-- Marginal probability that Prince Probability finds a Sleeping Beauty upon opening a uniformly
chosen laboratory (`2 ≤ M`, `0 ≤ h ≤ 1`). -/
theorem copySBMeasure_real_princeFindsSB {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    (copySBMeasure M h).real (princeFindsSB M) = (h + 2 * (1 - h)) / (M : ℝ) := by
  have hM₁ : 1 ≤ M := by omega
  have htrue : Prod.mk true ⁻¹' princeFindsSB M =
      {p : Finset (Fin M) × Fin M | p.2 ∈ p.1} := by ext p; simp
  have hfalse : Prod.mk false ⁻¹' princeFindsSB M =
      {p : Finset (Fin M) × Fin M | p.2 ∈ p.1} := by ext p; simp
  rw [copySBMeasure_real_eq hh₀ hh₁, htrue, hfalse, branchProd_real_mem hM₁ hM₁,
    branchProd_real_mem hM₁ hM]
  ring

/-- Conditional probability that Prince Probability finds a Sleeping Beauty given Heads (`2 ≤ M`,
`0 < h ≤ 1`). -/
theorem cond_copyHeadsEvent_real_princeFindsSB {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 < h) (hh₁ : h ≤ 1) :
    ((copySBMeasure M h)[|copyHeadsEvent M]).real (princeFindsSB M) = 1 / (M : ℝ) := by
  rw [cond_real_apply _ MeasurableSet.of_discrete, ← princeFindsHeadsSB_def,
    copySBMeasure_real_princeFindsHeadsSB hM hh₀.le hh₁,
    copySBMeasure_real_copyHeadsEvent hM hh₀.le hh₁]
  have hh : h ≠ 0 := hh₀.ne'
  field_simp

/-- In the two-laboratory protocol (`M = 2`), conditioned on Heads (`0 < h ≤ 1`), Prince
Probability finds a Sleeping Beauty with probability `1 / 2`. -/
theorem cond_copyHeadsEvent_two_real_princeFindsSB {h : ℝ}
    (hh₀ : 0 < h) (hh₁ : h ≤ 1) :
    ((copySBMeasure 2 h)[|copyHeadsEvent 2]).real (princeFindsSB 2) = 1 / 2 := by
  simpa using cond_copyHeadsEvent_real_princeFindsSB (le_refl 2) hh₀ hh₁

/-- In the two-laboratory fair-coin protocol (`M = 2`, `h = 1 / 2`), conditioned on Heads, Prince
Probability finds a Sleeping Beauty with probability `1 / 2`. -/
theorem cond_copyHeadsEvent_two_half_real_princeFindsSB :
    ((copySBMeasure 2 (1 / 2))[|copyHeadsEvent 2]).real (princeFindsSB 2) = 1 / 2 :=
  cond_copyHeadsEvent_two_real_princeFindsSB (by norm_num) (by norm_num)

/-- Conditional probability that Prince Probability finds a Sleeping Beauty given Tails (`2 ≤ M`,
`0 ≤ h < 1`). -/
theorem cond_copyTailsEvent_real_princeFindsSB {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h < 1) :
    ((copySBMeasure M h)[|copyTailsEvent M]).real (princeFindsSB M) = 2 / (M : ℝ) := by
  have hM₁ : 1 ≤ M := by omega
  have htrue : Prod.mk true ⁻¹' (copyTailsEvent M ∩ princeFindsSB M) = ∅ := by ext p; simp
  have hfalse : Prod.mk false ⁻¹' (copyTailsEvent M ∩ princeFindsSB M) =
      {p : Finset (Fin M) × Fin M | p.2 ∈ p.1} := by ext p; simp
  rw [cond_real_apply _ MeasurableSet.of_discrete, copySBMeasure_real_eq hh₀ hh₁.le, htrue,
    hfalse, measureReal_empty, branchProd_real_mem hM₁ hM,
    copySBMeasure_real_copyTailsEvent hM hh₀ hh₁.le]
  have hh : 1 - h ≠ 0 := sub_ne_zero.mpr hh₁.ne'
  field_simp
  push_cast
  ring

/-- In the two-laboratory protocol (`M = 2`), conditioned on Tails (`0 ≤ h < 1`), both laboratories
are occupied so Prince Probability finds a Sleeping Beauty with probability `1`. -/
theorem cond_copyTailsEvent_two_real_princeFindsSB {h : ℝ}
    (hh₀ : 0 ≤ h) (hh₁ : h < 1) :
    ((copySBMeasure 2 h)[|copyTailsEvent 2]).real (princeFindsSB 2) = 1 := by
  rw [cond_copyTailsEvent_real_princeFindsSB (le_refl 2) hh₀ hh₁]
  norm_num

/-- In the two-laboratory fair-coin protocol (`M = 2`, `h = 1 / 2`), conditioned on Tails, Prince
Probability finds a Sleeping Beauty with probability `1`. -/
theorem cond_copyTailsEvent_two_half_real_princeFindsSB :
    ((copySBMeasure 2 (1 / 2))[|copyTailsEvent 2]).real (princeFindsSB 2) = 1 :=
  cond_copyTailsEvent_two_real_princeFindsSB (by norm_num) (by norm_num)

/-! ### Posterior credence upon finding Sleeping Beauty (general `M` and `h`) -/

/-- Upon opening a laboratory and finding a Sleeping Beauty, Prince Probability's posterior
credence in Heads equals `h / (h + 2 * (1 - h))`, independent of the total number of laboratories
`M ≥ 2`. -/
theorem cond_princeFindsSB_real_copyHeadsEvent {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    ((copySBMeasure M h)[|princeFindsSB M]).real (copyHeadsEvent M) =
      h / (h + 2 * (1 - h)) := by
  have hM₀ : (M : ℝ) ≠ 0 := by positivity
  have hden : h + 2 * (1 - h) ≠ 0 := by linarith
  rw [cond_real_apply _ MeasurableSet.of_discrete, Set.inter_comm, ← princeFindsHeadsSB_def,
    copySBMeasure_real_princeFindsHeadsSB hM hh₀ hh₁,
    copySBMeasure_real_princeFindsSB hM hh₀ hh₁]
  field_simp

/-- Conditioned on finding a Sleeping Beauty (`2 ≤ M`, `0 ≤ h ≤ 1`), the probability that she is a
Heads Sleeping Beauty equals `h / (h + 2 * (1 - h))`. -/
theorem cond_princeFindsSB_real_princeFindsHeadsSB {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    ((copySBMeasure M h)[|princeFindsSB M]).real (princeFindsHeadsSB M) =
      h / (h + 2 * (1 - h)) := by
  have hinter : princeFindsSB M ∩ princeFindsHeadsSB M = princeFindsSB M ∩ copyHeadsEvent M := by
    ext ω
    simp [and_comm]
  rw [cond_real_apply _ MeasurableSet.of_discrete, hinter,
    ← cond_real_apply _ MeasurableSet.of_discrete,
    cond_princeFindsSB_real_copyHeadsEvent hM hh₀ hh₁]

/-- Upon opening a laboratory and finding a Sleeping Beauty (`2 ≤ M`, `0 ≤ h ≤ 1`), Prince
Probability's posterior credence in Tails equals `2 * (1 - h) / (h + 2 * (1 - h))`. -/
theorem cond_princeFindsSB_real_copyTailsEvent {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    ((copySBMeasure M h)[|princeFindsSB M]).real (copyTailsEvent M) =
      2 * (1 - h) / (h + 2 * (1 - h)) := by
  have hM₁ : 1 ≤ M := by omega
  have hM₀ : (M : ℝ) ≠ 0 := by positivity
  have hden : h + 2 * (1 - h) ≠ 0 := by linarith
  have htrue : Prod.mk true ⁻¹' (princeFindsSB M ∩ copyTailsEvent M) = ∅ := by ext p; simp
  have hfalse : Prod.mk false ⁻¹' (princeFindsSB M ∩ copyTailsEvent M) =
      {p : Finset (Fin M) × Fin M | p.2 ∈ p.1} := by ext p; simp
  rw [cond_real_apply _ MeasurableSet.of_discrete, copySBMeasure_real_eq hh₀ hh₁, htrue, hfalse,
    measureReal_empty, branchProd_real_mem hM₁ hM, copySBMeasure_real_princeFindsSB hM hh₀ hh₁]
  field_simp
  push_cast
  ring

/-- For any non-degenerate coin (`0 < h < 1`) and `2 ≤ M`, finding a Sleeping Beauty strictly
lowers Prince Probability's credence in Heads below his prior `h`. -/
theorem cond_princeFindsSB_lt_prior {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 < h) (hh₁ : h < 1) :
    ((copySBMeasure M h)[|princeFindsSB M]).real (copyHeadsEvent M) <
      (copySBMeasure M h).real (copyHeadsEvent M) := by
  rw [cond_princeFindsSB_real_copyHeadsEvent hM hh₀.le hh₁.le,
    copySBMeasure_real_copyHeadsEvent hM hh₀.le hh₁.le]
  have hden : 1 < h + 2 * (1 - h) := by linarith
  exact div_lt_self hh₀ hden

/-! ### Fair-coin two-laboratory specializations -/

/-- For two laboratories and a fair coin (`M = 2`, `h = 1 / 2`), Prince Probability finds a
Sleeping Beauty with probability `3 / 4`. -/
theorem copySBMeasure_two_half_real_princeFindsSB :
    (copySBMeasure 2 (1 / 2)).real (princeFindsSB 2) = 3 / 4 := by
  rw [copySBMeasure_real_princeFindsSB (le_refl 2) (by norm_num) (by norm_num)]
  norm_num

/-- For two laboratories and a fair coin (`M = 2`, `h = 1 / 2`), the joint probability that the
coin lands Heads and Prince Probability finds a Sleeping Beauty equals `1 / 4`. -/
theorem copySBMeasure_two_half_real_princeFindsHeadsSB :
    (copySBMeasure 2 (1 / 2)).real (princeFindsHeadsSB 2) = 1 / 4 := by
  rw [copySBMeasure_real_princeFindsHeadsSB (le_refl 2) (by norm_num) (by norm_num)]
  norm_num

/-- For `2 ≤ M` laboratories and a fair coin (`h = 1 / 2`), finding a Sleeping Beauty updates
Prince Probability's credence in Heads to `1 / 3`. -/
theorem cond_princeFindsSB_half_real_copyHeadsEvent {M : ℕ} (hM : 2 ≤ M) :
    ((copySBMeasure M (1 / 2))[|princeFindsSB M]).real (copyHeadsEvent M) = 1 / 3 := by
  rw [cond_princeFindsSB_real_copyHeadsEvent hM (by norm_num) (by norm_num)]
  norm_num

/-- For two laboratories and a fair coin (`M = 2`, `h = 1 / 2`), finding a Sleeping Beauty updates
Prince Probability's credence in Heads to `1 / 3`. -/
theorem cond_princeFindsSB_two_half_real_copyHeadsEvent :
    ((copySBMeasure 2 (1 / 2))[|princeFindsSB 2]).real (copyHeadsEvent 2) = 1 / 3 :=
  cond_princeFindsSB_half_real_copyHeadsEvent (le_refl 2)

/-- For two laboratories and a fair coin (`M = 2`, `h = 1 / 2`), conditioned on finding a Sleeping
Beauty, the probability that she is a Heads Sleeping Beauty equals `1 / 3`. -/
theorem cond_princeFindsSB_two_half_real_princeFindsHeadsSB :
    ((copySBMeasure 2 (1 / 2))[|princeFindsSB 2]).real (princeFindsHeadsSB 2) = 1 / 3 := by
  rw [cond_princeFindsSB_real_princeFindsHeadsSB (le_refl 2) (by norm_num) (by norm_num)]
  norm_num

/-- In the two-laboratory fair-coin protocol (`M = 2`, `h = 1 / 2`), finding a Sleeping Beauty
strictly lowers Prince Probability's credence in Heads from `1 / 2` to `1 / 3`. -/
theorem cond_princeFindsSB_two_half_lt_prior :
    ((copySBMeasure 2 (1 / 2))[|princeFindsSB 2]).real (copyHeadsEvent 2) <
      (copySBMeasure 2 (1 / 2)).real (copyHeadsEvent 2) :=
  cond_princeFindsSB_lt_prior (le_refl 2) (by norm_num) (by norm_num)

/-! ### Finding an empty laboratory and dependence on the number of laboratories -/

/-- Marginal probability that Prince Probability opens an unoccupied laboratory (`2 ≤ M`,
`0 ≤ h ≤ 1`). -/
theorem copySBMeasure_real_princeFindsNoSB {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    (copySBMeasure M h).real (princeFindsNoSB M) = ((M : ℝ) - 2 + h) / (M : ℝ) := by
  have _ := isProbabilityMeasure_copySBMeasure hM hh₀ hh₁
  have hM₀ : (M : ℝ) ≠ 0 := by positivity
  rw [princeFindsNoSB_def, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    copySBMeasure_real_princeFindsSB hM hh₀ hh₁]
  field_simp
  ring

/-- Posterior credence in Heads when Prince Probability opens an unoccupied laboratory (`2 ≤ M`,
`0 < h ≤ 1`). -/
theorem cond_princeFindsNoSB_real_copyHeadsEvent {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 < h) (hh₁ : h ≤ 1) :
    ((copySBMeasure M h)[|princeFindsNoSB M]).real (copyHeadsEvent M) =
      h * ((M : ℝ) - 1) / ((M : ℝ) - 2 + h) := by
  have hM₁ : 1 ≤ M := by omega
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM₀ : (M : ℝ) ≠ 0 := by positivity
  have hden : (M : ℝ) - 2 + h ≠ 0 := by linarith
  have _ := isProbabilityMeasure_branchProd hM₁ hM₁
  have htrue : Prod.mk true ⁻¹' (princeFindsNoSB M ∩ copyHeadsEvent M) =
      ({p : Finset (Fin M) × Fin M | p.2 ∈ p.1})ᶜ := by ext p; simp
  have hfalse : Prod.mk false ⁻¹' (princeFindsNoSB M ∩ copyHeadsEvent M) = ∅ := by ext p; simp
  rw [cond_real_apply _ MeasurableSet.of_discrete, copySBMeasure_real_eq hh₀.le hh₁, htrue,
    hfalse, probReal_compl_eq_one_sub MeasurableSet.of_discrete, branchProd_real_mem hM₁ hM₁,
    measureReal_empty, copySBMeasure_real_princeFindsNoSB hM hh₀.le hh₁]
  field_simp
  ring

/-- With exactly two laboratories (`M = 2`) and `0 < h ≤ 1`, opening an unoccupied laboratory
certifies with posterior probability `1` that the coin landed Heads. -/
theorem cond_princeFindsNoSB_two_real_copyHeadsEvent {h : ℝ}
    (hh₀ : 0 < h) (hh₁ : h ≤ 1) :
    ((copySBMeasure 2 h)[|princeFindsNoSB 2]).real (copyHeadsEvent 2) = 1 := by
  rw [cond_princeFindsNoSB_real_copyHeadsEvent (le_refl 2) hh₀ hh₁]
  have hh : h ≠ 0 := hh₀.ne'
  field_simp
  ring

/-- With two laboratories and a fair coin (`M = 2`, `h = 1 / 2`), opening an unoccupied laboratory
yields posterior credence `1` in Heads. -/
theorem cond_princeFindsNoSB_two_half_real_copyHeadsEvent :
    ((copySBMeasure 2 (1 / 2))[|princeFindsNoSB 2]).real (copyHeadsEvent 2) = 1 :=
  cond_princeFindsNoSB_two_real_copyHeadsEvent (by norm_num) (by norm_num)

/-- With `2 ≤ M` laboratories and a fair coin (`h = 1 / 2`), opening an unoccupied laboratory
yields posterior credence `((M : ℝ) - 1) / (2 * (M : ℝ) - 3)` in Heads. -/
theorem cond_princeFindsNoSB_half_real_copyHeadsEvent {M : ℕ} (hM : 2 ≤ M) :
    ((copySBMeasure M (1 / 2))[|princeFindsNoSB M]).real (copyHeadsEvent M) =
      ((M : ℝ) - 1) / (2 * (M : ℝ) - 3) := by
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hden₁ : (M : ℝ) - 2 + 1 / 2 ≠ 0 := by linarith
  have hden₂ : 2 * (M : ℝ) - 3 ≠ 0 := by linarith
  rw [cond_princeFindsNoSB_real_copyHeadsEvent hM (by norm_num) (by norm_num)]
  field_simp
  ring

/-- When additional unoccupied laboratories are present (`2 < M`) and the coin is fair
(`h = 1 / 2`), opening an unoccupied laboratory raises Prince Probability's credence in Heads
strictly above `1 / 2`. -/
theorem half_lt_cond_princeFindsNoSB_half_real_copyHeadsEvent {M : ℕ} (hM : 2 < M) :
    1 / 2 < ((copySBMeasure M (1 / 2))[|princeFindsNoSB M]).real (copyHeadsEvent M) := by
  have hM₂ : 2 ≤ M := hM.le
  have hM_real : (2 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hden : 0 < 2 * (M : ℝ) - 3 := by linarith
  rw [cond_princeFindsNoSB_half_real_copyHeadsEvent hM₂, div_lt_div_iff₀ (by norm_num) hden]
  linarith

/-- When additional unoccupied laboratories are present (`2 < M`) and the coin is fair
(`h = 1 / 2`), opening an unoccupied laboratory leaves Prince Probability's credence in Heads
strictly below `1`. -/
theorem cond_princeFindsNoSB_half_real_copyHeadsEvent_lt_one {M : ℕ} (hM : 2 < M) :
    ((copySBMeasure M (1 / 2))[|princeFindsNoSB M]).real (copyHeadsEvent M) < 1 := by
  have hM₂ : 2 ≤ M := hM.le
  have hM_real : (2 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hden : 0 < 2 * (M : ℝ) - 3 := by linarith
  rw [cond_princeFindsNoSB_half_real_copyHeadsEvent hM₂, div_lt_one hden]
  linarith

/-- For a fair coin (`h = 1 / 2`), Prince Probability's posterior credence in Heads upon opening an
unoccupied laboratory is strictly decreasing in the total number of laboratories `M ≥ 2`. -/
theorem cond_princeFindsNoSB_half_strictAnti {M₁ M₂ : ℕ}
    (hM₁ : 2 ≤ M₁) (hM : M₁ < M₂) :
    ((copySBMeasure M₂ (1 / 2))[|princeFindsNoSB M₂]).real (copyHeadsEvent M₂) <
      ((copySBMeasure M₁ (1 / 2))[|princeFindsNoSB M₁]).real (copyHeadsEvent M₁) := by
  have hM₂ : 2 ≤ M₂ := hM₁.trans hM.le
  have hM₁_real : (2 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
  have hlt_real : (M₁ : ℝ) < (M₂ : ℝ) := by exact_mod_cast hM
  have hden₁ : 0 < 2 * (M₁ : ℝ) - 3 := by linarith
  have hden₂ : 0 < 2 * (M₂ : ℝ) - 3 := by linarith
  rw [cond_princeFindsNoSB_half_real_copyHeadsEvent hM₂,
    cond_princeFindsNoSB_half_real_copyHeadsEvent hM₁, div_lt_div_iff₀ hden₂ hden₁]
  nlinarith

/-! ### Sleeping Beauty's perspective in a designated laboratory and agreement upon meeting -/

/-- Marginal probability that a designated laboratory `lab` is occupied by a Sleeping Beauty
(`2 ≤ M`, `0 ≤ h ≤ 1`). -/
theorem copySBMeasure_real_labOccupied {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (lab : Fin M) :
    (copySBMeasure M h).real (labOccupied M lab) = (h + 2 * (1 - h)) / (M : ℝ) := by
  have hM₁ : 1 ≤ M := by omega
  have htrue : Prod.mk true ⁻¹' labOccupied M lab =
      {p : Finset (Fin M) × Fin M | lab ∈ p.1} := by ext p; simp
  have hfalse : Prod.mk false ⁻¹' labOccupied M lab =
      {p : Finset (Fin M) × Fin M | lab ∈ p.1} := by ext p; simp
  rw [copySBMeasure_real_eq hh₀ hh₁, htrue, hfalse, branchProd_real_labOccupied hM₁ lab,
    branchProd_real_labOccupied hM lab]
  ring

/-- Conditional probability that a designated laboratory `lab` is occupied given Heads (`2 ≤ M`,
`0 < h ≤ 1`). -/
theorem cond_copyHeadsEvent_real_labOccupied {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 < h) (hh₁ : h ≤ 1) (lab : Fin M) :
    ((copySBMeasure M h)[|copyHeadsEvent M]).real (labOccupied M lab) = 1 / (M : ℝ) := by
  have hM₁ : 1 ≤ M := by omega
  have htrue : Prod.mk true ⁻¹' (copyHeadsEvent M ∩ labOccupied M lab) =
      {p : Finset (Fin M) × Fin M | lab ∈ p.1} := by ext p; simp
  have hfalse : Prod.mk false ⁻¹' (copyHeadsEvent M ∩ labOccupied M lab) = ∅ := by ext p; simp
  rw [cond_real_apply _ MeasurableSet.of_discrete, copySBMeasure_real_eq hh₀.le hh₁, htrue,
    hfalse, branchProd_real_labOccupied hM₁ lab, measureReal_empty,
    copySBMeasure_real_copyHeadsEvent hM hh₀.le hh₁]
  have hh : h ≠ 0 := hh₀.ne'
  field_simp
  push_cast
  ring

/-- Conditional probability that a designated laboratory `lab` is occupied given Tails (`2 ≤ M`,
`0 ≤ h < 1`). -/
theorem cond_copyTailsEvent_real_labOccupied {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h < 1) (lab : Fin M) :
    ((copySBMeasure M h)[|copyTailsEvent M]).real (labOccupied M lab) = 2 / (M : ℝ) := by
  have htrue : Prod.mk true ⁻¹' (copyTailsEvent M ∩ labOccupied M lab) = ∅ := by ext p; simp
  have hfalse : Prod.mk false ⁻¹' (copyTailsEvent M ∩ labOccupied M lab) =
      {p : Finset (Fin M) × Fin M | lab ∈ p.1} := by ext p; simp
  rw [cond_real_apply _ MeasurableSet.of_discrete, copySBMeasure_real_eq hh₀ hh₁.le, htrue,
    hfalse, measureReal_empty, branchProd_real_labOccupied hM lab,
    copySBMeasure_real_copyTailsEvent hM hh₀ hh₁.le]
  have hh : 1 - h ≠ 0 := sub_ne_zero.mpr hh₁.ne'
  field_simp
  push_cast
  ring

/-- Conditional probability of Heads given that a designated laboratory `lab` is occupied by a
Sleeping Beauty (`2 ≤ M`, `0 ≤ h ≤ 1`). -/
theorem cond_labOccupied_real_copyHeadsEvent {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (lab : Fin M) :
    ((copySBMeasure M h)[|labOccupied M lab]).real (copyHeadsEvent M) =
      h / (h + 2 * (1 - h)) := by
  have hM₁ : 1 ≤ M := by omega
  have hM₀ : (M : ℝ) ≠ 0 := by positivity
  have hden : h + 2 * (1 - h) ≠ 0 := by linarith
  have htrue : Prod.mk true ⁻¹' (labOccupied M lab ∩ copyHeadsEvent M) =
      {p : Finset (Fin M) × Fin M | lab ∈ p.1} := by ext p; simp
  have hfalse : Prod.mk false ⁻¹' (labOccupied M lab ∩ copyHeadsEvent M) = ∅ := by ext p; simp
  rw [cond_real_apply _ MeasurableSet.of_discrete, copySBMeasure_real_eq hh₀ hh₁, htrue, hfalse,
    branchProd_real_labOccupied hM₁ lab, measureReal_empty,
    copySBMeasure_real_labOccupied hM hh₀ hh₁ lab]
  field_simp
  push_cast
  ring

/-- Conditional probability of Tails given that a designated laboratory `lab` is occupied by a
Sleeping Beauty (`2 ≤ M`, `0 ≤ h ≤ 1`). -/
theorem cond_labOccupied_real_copyTailsEvent {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (lab : Fin M) :
    ((copySBMeasure M h)[|labOccupied M lab]).real (copyTailsEvent M) =
      2 * (1 - h) / (h + 2 * (1 - h)) := by
  have hM₀ : (M : ℝ) ≠ 0 := by positivity
  have hden : h + 2 * (1 - h) ≠ 0 := by linarith
  have htrue : Prod.mk true ⁻¹' (labOccupied M lab ∩ copyTailsEvent M) = ∅ := by ext p; simp
  have hfalse : Prod.mk false ⁻¹' (labOccupied M lab ∩ copyTailsEvent M) =
      {p : Finset (Fin M) × Fin M | lab ∈ p.1} := by ext p; simp
  rw [cond_real_apply _ MeasurableSet.of_discrete, copySBMeasure_real_eq hh₀ hh₁, htrue, hfalse,
    measureReal_empty, branchProd_real_labOccupied hM lab,
    copySBMeasure_real_labOccupied hM hh₀ hh₁ lab]
  field_simp
  push_cast
  ring

/-- In the two-laboratory fair-coin protocol (`M = 2`, `h = 1 / 2`), conditioned on Tails, any
designated laboratory `lab : Fin 2` is occupied with probability `1`. -/
theorem cond_copyTailsEvent_two_half_real_labOccupied (lab : Fin 2) :
    ((copySBMeasure 2 (1 / 2))[|copyTailsEvent 2]).real (labOccupied 2 lab) = 1 := by
  rw [cond_copyTailsEvent_real_labOccupied (le_refl 2) (by norm_num) (by norm_num) lab]
  norm_num

/-- In the two-laboratory fair-coin protocol (`M = 2`, `h = 1 / 2`), conditioned on Heads, any
designated laboratory `lab : Fin 2` is occupied with probability `1 / 2`. -/
theorem cond_copyHeadsEvent_two_half_real_labOccupied (lab : Fin 2) :
    ((copySBMeasure 2 (1 / 2))[|copyHeadsEvent 2]).real (labOccupied 2 lab) = 1 / 2 := by
  simpa using cond_copyHeadsEvent_real_labOccupied (le_refl 2) (by norm_num) (by norm_num) lab

/-- In the two-laboratory fair-coin protocol (`M = 2`, `h = 1 / 2`), any designated laboratory
`lab : Fin 2` is occupied with marginal probability `3 / 4`. -/
theorem copySBMeasure_two_half_real_labOccupied (lab : Fin 2) :
    (copySBMeasure 2 (1 / 2)).real (labOccupied 2 lab) = 3 / 4 := by
  rw [copySBMeasure_real_labOccupied (le_refl 2) (by norm_num) (by norm_num) lab]
  norm_num

/-- In the two-laboratory fair-coin protocol (`M = 2`, `h = 1 / 2`), conditioned on a designated
laboratory `lab : Fin 2` being occupied, Tails has probability `2 / 3`. -/
theorem cond_labOccupied_two_half_real_copyTailsEvent (lab : Fin 2) :
    ((copySBMeasure 2 (1 / 2))[|labOccupied 2 lab]).real (copyTailsEvent 2) = 2 / 3 := by
  rw [cond_labOccupied_real_copyTailsEvent (le_refl 2) (by norm_num) (by norm_num) lab]
  norm_num

/-- In the two-laboratory fair-coin protocol (`M = 2`, `h = 1 / 2`), conditioned on a designated
laboratory `lab : Fin 2` being occupied, Heads has probability `1 / 3`. -/
theorem cond_labOccupied_two_half_real_copyHeadsEvent (lab : Fin 2) :
    ((copySBMeasure 2 (1 / 2))[|labOccupied 2 lab]).real (copyHeadsEvent 2) = 1 / 3 := by
  rw [cond_labOccupied_real_copyHeadsEvent (le_refl 2) (by norm_num) (by norm_num) lab]
  norm_num

/-- Prince Probability opening a Sleeping Beauty's laboratory `lab` conveys no additional
information about the coin outcome beyond `lab` being occupied (`2 ≤ M`, `0 ≤ h ≤ 1`). -/
theorem cond_labOccupied_inter_princeOpensLab_real_copyHeadsEvent {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (lab : Fin M) :
    ((copySBMeasure M h)[|labOccupied M lab ∩ princeOpensLab M lab]).real (copyHeadsEvent M) =
      ((copySBMeasure M h)[|labOccupied M lab]).real (copyHeadsEvent M) := by
  have hM₁ : 1 ≤ M := by omega
  have hM₀ : (M : ℝ) ≠ 0 := by positivity
  have hden : h + 2 * (1 - h) ≠ 0 := by linarith
  have htrue₁ : Prod.mk true ⁻¹'
      ((labOccupied M lab ∩ princeOpensLab M lab) ∩ copyHeadsEvent M) =
      {p : Finset (Fin M) × Fin M | lab ∈ p.1 ∧ p.2 = lab} := by ext p; simp
  have hfalse₁ : Prod.mk false ⁻¹'
      ((labOccupied M lab ∩ princeOpensLab M lab) ∩ copyHeadsEvent M) = ∅ := by ext p; simp
  have htrue₂ : Prod.mk true ⁻¹' (labOccupied M lab ∩ princeOpensLab M lab) =
      {p : Finset (Fin M) × Fin M | lab ∈ p.1 ∧ p.2 = lab} := by ext p; simp
  have hfalse₂ : Prod.mk false ⁻¹' (labOccupied M lab ∩ princeOpensLab M lab) =
      {p : Finset (Fin M) × Fin M | lab ∈ p.1 ∧ p.2 = lab} := by ext p; simp
  rw [cond_real_apply _ MeasurableSet.of_discrete, copySBMeasure_real_eq hh₀ hh₁,
    copySBMeasure_real_eq hh₀ hh₁, htrue₁, hfalse₁, htrue₂, hfalse₂,
    branchProd_real_labOccupied_inter_opens hM₁ lab, measureReal_empty,
    branchProd_real_labOccupied_inter_opens hM lab,
    cond_labOccupied_real_copyHeadsEvent hM hh₀ hh₁ lab]
  field_simp
  push_cast
  ring

/-- Upon meeting, Prince Probability's posterior credence in Heads conditioned on finding a
Sleeping Beauty agrees with Sleeping Beauty's credence conditioned on occupying laboratory `lab`
(`2 ≤ M`, `0 ≤ h ≤ 1`). -/
theorem cond_princeFindsSB_eq_cond_labOccupied_real_copyHeadsEvent {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (lab : Fin M) :
    ((copySBMeasure M h)[|princeFindsSB M]).real (copyHeadsEvent M) =
      ((copySBMeasure M h)[|labOccupied M lab]).real (copyHeadsEvent M) := by
  rw [cond_princeFindsSB_real_copyHeadsEvent hM hh₀ hh₁,
    cond_labOccupied_real_copyHeadsEvent hM hh₀ hh₁ lab]

/-- Upon meeting, Prince Probability's posterior credence in Tails conditioned on finding a
Sleeping Beauty agrees with Sleeping Beauty's credence conditioned on occupying laboratory `lab`
(`2 ≤ M`, `0 ≤ h ≤ 1`). -/
theorem cond_princeFindsSB_eq_cond_labOccupied_real_copyTailsEvent {M : ℕ} {h : ℝ}
    (hM : 2 ≤ M) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (lab : Fin M) :
    ((copySBMeasure M h)[|princeFindsSB M]).real (copyTailsEvent M) =
      ((copySBMeasure M h)[|labOccupied M lab]).real (copyTailsEvent M) := by
  rw [cond_princeFindsSB_real_copyTailsEvent hM hh₀ hh₁,
    cond_labOccupied_real_copyTailsEvent hM hh₀ hh₁ lab]

/-! ### Unfair coin with Heads probability `1 / 4` -/

/-- For two laboratories and an unfair coin with Heads probability `h = 1 / 4`, Prince Probability
finds a Sleeping Beauty with probability `7 / 8`. -/
theorem copySBMeasure_two_quarter_real_princeFindsSB :
    (copySBMeasure 2 (1 / 4)).real (princeFindsSB 2) = 7 / 8 := by
  rw [copySBMeasure_real_princeFindsSB (le_refl 2) (by norm_num) (by norm_num)]
  norm_num

/-- For two laboratories and an unfair coin with Heads probability `h = 1 / 4`, the joint
probability that the coin lands Heads and Prince Probability finds a Sleeping Beauty is `1 / 8`. -/
theorem copySBMeasure_two_quarter_real_princeFindsHeadsSB :
    (copySBMeasure 2 (1 / 4)).real (princeFindsHeadsSB 2) = 1 / 8 := by
  rw [copySBMeasure_real_princeFindsHeadsSB (le_refl 2) (by norm_num) (by norm_num)]
  norm_num

/-- For `2 ≤ M` laboratories and an unfair coin with Heads probability `h = 1 / 4`, finding a
Sleeping Beauty updates Prince Probability's credence in Heads to `1 / 7`. -/
theorem cond_princeFindsSB_quarter_real_copyHeadsEvent {M : ℕ} (hM : 2 ≤ M) :
    ((copySBMeasure M (1 / 4))[|princeFindsSB M]).real (copyHeadsEvent M) = 1 / 7 := by
  rw [cond_princeFindsSB_real_copyHeadsEvent hM (by norm_num) (by norm_num)]
  norm_num

/-- For two laboratories and an unfair coin with Heads probability `h = 1 / 4`, finding a Sleeping
Beauty updates Prince Probability's credence in Heads to `1 / 7`. -/
theorem cond_princeFindsSB_two_quarter_real_copyHeadsEvent :
    ((copySBMeasure 2 (1 / 4))[|princeFindsSB 2]).real (copyHeadsEvent 2) = 1 / 7 :=
  cond_princeFindsSB_quarter_real_copyHeadsEvent (le_refl 2)

/-- For two laboratories and an unfair coin with Heads probability `h = 1 / 4`, conditioned on
finding a Sleeping Beauty, the probability that she is a Heads Sleeping Beauty equals `1 / 7`. -/
theorem cond_princeFindsSB_two_quarter_real_princeFindsHeadsSB :
    ((copySBMeasure 2 (1 / 4))[|princeFindsSB 2]).real (princeFindsHeadsSB 2) = 1 / 7 := by
  rw [cond_princeFindsSB_real_princeFindsHeadsSB (le_refl 2) (by norm_num) (by norm_num)]
  norm_num

/-- For `2 ≤ M` laboratories and an unfair coin with Heads probability `h = 1 / 4`, Sleeping Beauty
in any designated laboratory `lab` assigns credence `1 / 7` to Heads. -/
theorem cond_labOccupied_quarter_real_copyHeadsEvent {M : ℕ} (hM : 2 ≤ M) (lab : Fin M) :
    ((copySBMeasure M (1 / 4))[|labOccupied M lab]).real (copyHeadsEvent M) = 1 / 7 := by
  rw [cond_labOccupied_real_copyHeadsEvent hM (by norm_num) (by norm_num) lab]
  norm_num

end Papers.arxiv_2408_06797
