module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipayan Banerjee, Alan Erera, Alejandro
   Toriello, "On Linear Threshold Policies for Continuous-Time Dynamic Yield Management",
   arXiv:2403.11443, https://arxiv.org/abs/2403.11443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.OccurrenceTime.Gap
public import TauCeti.Probability.PointProcess.OccurrenceTime.Stopping
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Count
public import TauCeti.Probability.PointProcess.Poisson.Independence
public import TauCeti.Probability.PointProcess.Poisson.IntegerValued
public import TauCeti.Probability.PointProcess.Poisson.Law
public import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime
public import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.Distributions.Poisson.FactorialMoments
import TauCeti.Probability.Distributions.Poisson.SmallRate
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Continuous-Time Dynamic Yield Management Arrival Model and Deterministic Linear Program

This module formalizes the arrival process, deterministic linear programming approximation
(`\eqref{baseDLP}`), chronological event enumeration, time-shifting, and time-rescaling
infrastructure for Banerjee, Erera, and Toriello (`arXiv:2403.11443`, Sections 1 and 2.1):

- **Arrival model**: independent homogeneous Poisson random measures `M₁` (offline, rate `lam₁ > 0`)
  and `M₂` (online, rate `lam₂ > 0`) on `ℝ≥0`, together with the canonical product probability
  measure `canonicalTwoClassMeasure lam₁ lam₂` and almost-sure simple disjointness
  (`ae_isSimpleDisjointConfig`).
- **Deterministic linear program (`\eqref{baseDLP}`)**: `dlpObjective`, `dlpFeasible`, and exact
  optimality across all inventory-to-time regimes (`dlp_optimal_on_line`, `dlp_optimal_low`,
  `dlp_optimal_high`).
- **Chronological event enumeration, shifting, and rescaling**: `arrivalCount`, `arrivalEvents`,
  `shiftMeasure`, and `scaleMeasure`, establishing Poisson-law preservation and
  independent-increment decompositions for shifted and time-rescaled configurations.

## Main declarations

- `Papers.«arxiv-2403.11443».IsSimpleDisjointConfig`: pathwise regularity predicate for simple,
  locally finite, integer-valued arrival measures with disjoint supports and no atom at `0`.
- `Papers.«arxiv-2403.11443».canonicalTwoClassMeasure`,
  `Papers.«arxiv-2403.11443».hasLaw_pair_canonicalTwoClass`,
  `Papers.«arxiv-2403.11443».ae_isSimpleDisjointConfig`.
- `Papers.«arxiv-2403.11443».dlpObjective`, `Papers.«arxiv-2403.11443».dlpFeasible`,
  `Papers.«arxiv-2403.11443».dlp_optimal_on_line`,
  `Papers.«arxiv-2403.11443».dlp_optimal_low`,
  `Papers.«arxiv-2403.11443».dlp_optimal_high`.
- `Papers.«arxiv-2403.11443».arrivalCount`, `Papers.«arxiv-2403.11443».arrivalEvents`,
  `Papers.«arxiv-2403.11443».shiftMeasure`, `Papers.«arxiv-2403.11443».scaleMeasure`.

## Source correspondence

- `_main.tex`:
  - Section 1 & `\eqref{baseDLP}`: `dlpObjective`, `dlpFeasible`, `dlp_optimal_on_line`.
  - Section 1.2: `arrivalCount`, `arrivalEvents`.
  - Section 2.1: `shiftMeasure`, `scaleMeasure`.

## Formalization notes

None in this module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Simple Disjoint Point Configurations & Canonical Two-Class Space -/

/-- Half-line Lebesgue measure scaled by a finite rate is σ-finite. -/
scoped instance instSigmaFiniteSmulNNVolume (r : ℝ≥0) :
    SigmaFinite ((r : ℝ≥0∞) • nnvolume) :=
  ⟨⟨{ set := fun n : ℕ ↦ Set.Iic (n : ℝ≥0)
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ by
        rw [smul_apply, smul_eq_mul, nnvolume_Iic, ← ENNReal.coe_mul]
        exact ENNReal.coe_lt_top
      spanning := iUnion_eq_univ_iff.mpr fun x ↦ exists_nat_ge x }⟩⟩

/-- Pathwise regularity of a pair of counting measures `(μ₁, μ₂)` on `ℝ≥0`: both are locally
finite and integer-valued, neither has an atom at `0`, every point carries mass at most `1`, and
their supports are disjoint (no simultaneous arrivals). -/
def IsSimpleDisjointConfig (μ₁ μ₂ : Measure ℝ≥0) : Prop :=
  IsLocallyFiniteMeasure μ₁ ∧ IsLocallyFiniteMeasure μ₂ ∧
    μ₁.IsIntegerValued ∧ μ₂.IsIntegerValued ∧
    μ₁ {0} = 0 ∧ μ₂ {0} = 0 ∧
    (∀ x, μ₁ {x} ≤ 1) ∧ (∀ x, μ₂ {x} ≤ 1) ∧
    (∀ x, μ₁ {x} = 0 ∨ μ₂ {x} = 0)

/-- Unfolding characterization of `IsSimpleDisjointConfig`. -/
@[simp, grind =]
theorem isSimpleDisjointConfig_iff {μ₁ μ₂ : Measure ℝ≥0} :
    IsSimpleDisjointConfig μ₁ μ₂ ↔
      IsLocallyFiniteMeasure μ₁ ∧ IsLocallyFiniteMeasure μ₂ ∧
        μ₁.IsIntegerValued ∧ μ₂.IsIntegerValued ∧
        μ₁ {0} = 0 ∧ μ₂ {0} = 0 ∧
        (∀ x, μ₁ {x} ≤ 1) ∧ (∀ x, μ₂ {x} ≤ 1) ∧
        (∀ x, μ₁ {x} = 0 ∨ μ₂ {x} = 0) :=
  Iff.rfl

/-- Canonical product probability measure supporting independent homogeneous Poisson random
measures of rates `lam₁` and `lam₂` on `ℝ≥0`. -/
noncomputable def canonicalTwoClassMeasure (lam₁ lam₂ : ℝ≥0) :
    Measure (Measure ℝ≥0 × Measure ℝ≥0) :=
  (Measure.poissonLaw ((lam₁ : ℝ≥0∞) • nnvolume)).prod
    (Measure.poissonLaw ((lam₂ : ℝ≥0∞) • nnvolume))

/-- Definitional unfolding of `canonicalTwoClassMeasure`. -/
theorem canonicalTwoClassMeasure_def (lam₁ lam₂ : ℝ≥0) :
    canonicalTwoClassMeasure lam₁ lam₂ =
      (Measure.poissonLaw ((lam₁ : ℝ≥0∞) • nnvolume)).prod
        (Measure.poissonLaw ((lam₂ : ℝ≥0∞) • nnvolume)) :=
  rfl

/-- `canonicalTwoClassMeasure lam₁ lam₂` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalTwoClass (lam₁ lam₂ : ℝ≥0) :
    IsProbabilityMeasure (canonicalTwoClassMeasure lam₁ lam₂) :=
  inferInstanceAs (IsProbabilityMeasure
    ((Measure.poissonLaw ((lam₁ : ℝ≥0∞) • nnvolume)).prod
      (Measure.poissonLaw ((lam₂ : ℝ≥0∞) • nnvolume))))

private theorem isPoissonRandomMeasure_id_poissonLaw (r : ℝ≥0) :
    IsPoissonRandomMeasure (Measure.poissonLaw ((r : ℝ≥0∞) • nnvolume)) id
      ((r : ℝ≥0∞) • nnvolume) :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    (fun _ hf ↦ Measure.laplaceFunctional_poissonLaw _ hf)

/-- First coordinate projection on `canonicalTwoClassMeasure lam₁ lam₂` is a homogeneous Poisson
random measure of rate `lam₁`. -/
theorem isPoissonRandomMeasure_fst_canonicalTwoClass (lam₁ lam₂ : ℝ≥0) :
    IsPoissonRandomMeasure (canonicalTwoClassMeasure lam₁ lam₂) Prod.fst
      ((lam₁ : ℝ≥0∞) • nnvolume) := by
  have hid : IdentDistrib id (Prod.fst : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0)
      (Measure.poissonLaw ((lam₁ : ℝ≥0∞) • nnvolume))
      (canonicalTwoClassMeasure lam₁ lam₂) := by
    refine ⟨measurable_id.aemeasurable, measurable_fst.aemeasurable, ?_⟩
    rw [Measure.map_id, canonicalTwoClassMeasure, Measure.map_fst_prod, measure_univ, one_smul]
  exact (isPoissonRandomMeasure_id_poissonLaw lam₁).of_identDistrib measurable_fst hid

/-- Second coordinate projection on `canonicalTwoClassMeasure lam₁ lam₂` is a homogeneous Poisson
random measure of rate `lam₂`. -/
theorem isPoissonRandomMeasure_snd_canonicalTwoClass (lam₁ lam₂ : ℝ≥0) :
    IsPoissonRandomMeasure (canonicalTwoClassMeasure lam₁ lam₂) Prod.snd
      ((lam₂ : ℝ≥0∞) • nnvolume) := by
  have hid : IdentDistrib id (Prod.snd : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0)
      (Measure.poissonLaw ((lam₂ : ℝ≥0∞) • nnvolume))
      (canonicalTwoClassMeasure lam₁ lam₂) := by
    refine ⟨measurable_id.aemeasurable, measurable_snd.aemeasurable, ?_⟩
    rw [Measure.map_id, canonicalTwoClassMeasure, Measure.map_snd_prod, measure_univ, one_smul]
  exact (isPoissonRandomMeasure_id_poissonLaw lam₂).of_identDistrib measurable_snd hid

/-- Coordinate projections are independent under `canonicalTwoClassMeasure lam₁ lam₂`. -/
theorem indepFun_canonicalTwoClass (lam₁ lam₂ : ℝ≥0) :
    IndepFun (Prod.fst : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0) Prod.snd
      (canonicalTwoClassMeasure lam₁ lam₂) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have h1 : (Prod.fst : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0) ⁻¹' s ∩ Prod.snd ⁻¹' t =
      s ×ˢ t := by
    ext ⟨x, y⟩; simp
  have h2 : (Prod.fst : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0) ⁻¹' s = s ×ˢ Set.univ := by
    ext ⟨x, y⟩; simp
  have h3 : (Prod.snd : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0) ⁻¹' t = Set.univ ×ˢ t := by
    ext ⟨x, y⟩; simp
  rw [canonicalTwoClassMeasure, h1, h2, h3, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod]
  simp only [measure_univ, mul_one, one_mul]

/-- Any pair of independent homogeneous Poisson random measures on `ℝ≥0` has joint law
`canonicalTwoClassMeasure lam₁ lam₂`. -/
theorem hasLaw_pair_canonicalTwoClass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₁ M₂ : Ω → Measure ℝ≥0} {lam₁ lam₂ : ℝ≥0}
    (hM₁ : IsPoissonRandomMeasure P M₁ ((lam₁ : ℝ≥0∞) • nnvolume))
    (hM₂ : IsPoissonRandomMeasure P M₂ ((lam₂ : ℝ≥0∞) • nnvolume))
    (hind : IndepFun M₁ M₂ P) :
    HasLaw (fun ω ↦ (M₁ ω, M₂ ω)) (canonicalTwoClassMeasure lam₁ lam₂) P := by
  have := hM₁.isProbabilityMeasure
  refine ⟨(hM₁.measurable.prodMk hM₂.measurable).aemeasurable, ?_⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map
    hM₁.measurable.aemeasurable hM₂.measurable.aemeasurable).mp hind]
  have h1 : P.map M₁ = Measure.poissonLaw ((lam₁ : ℝ≥0∞) • nnvolume) := by
    simpa using (hM₁.identDistrib (isPoissonRandomMeasure_id_poissonLaw lam₁)).map_eq
  have h2 : P.map M₂ = Measure.poissonLaw ((lam₂ : ℝ≥0∞) • nnvolume) := by
    simpa using (hM₂.identDistrib (isPoissonRandomMeasure_id_poissonLaw lam₂)).map_eq
  rw [h1, h2, canonicalTwoClassMeasure]

private theorem ae_singleton_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} {r : ℝ≥0}
    (hM : IsPoissonRandomMeasure P M ((r : ℝ≥0∞) • nnvolume)) :
    ∀ᵐ ω ∂P, M ω {0} = 0 := by
  have hlaw := hM.hasLaw (measurableSet_singleton (0 : ℝ≥0)) (by simp)
  have hzero : (((r : ℝ≥0∞) • nnvolume) {0}).toNNReal = 0 := by simp
  rw [hzero, poissonMeasure_zero, Measure.map_dirac] at hlaw
  simp only [Nat.cast_zero] at hlaw
  exact HasLaw.ae_eq_of_dirac hlaw

private theorem ae_no_double_atoms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} {r : ℝ≥0}
    (hM : IsPoissonRandomMeasure P M ((r : ℝ≥0∞) • nnvolume)) :
    ∀ᵐ ω ∂P, ∀ x : ℝ≥0, M ω {x} ≤ 1 := by
  have hprob := hM.isProbabilityMeasure
  have hlf : IsLocallyFiniteMeasure ((r : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hint := hM.ae_isIntegerValued (Λ := (r : ℝ≥0∞) • nnvolume)
  have hloc := hM.ae_isLocallyFiniteMeasure (Λ := (r : ℝ≥0∞) • nnvolume)
  have h0 := ae_singleton_zero_eq_zero hM
  have hIoc (N : ℕ) : ∀ᵐ ω ∂P, ∀ x ∈ Set.Ioc (0 : ℝ≥0) N, M ω {x} ≤ 1 := by
    let cell (k : ℕ) (i : Fin k) : Set ℝ≥0 :=
      Set.Ioc ((i : ℝ≥0) * N / k) (((i + 1 : ℕ) : ℝ≥0) * N / k)
    let X (k : ℕ) (i : Fin k) (ω : Ω) : ℕ := ⌊(M ω (cell k i)).toNNReal⌋₊
    have hX (k : ℕ) (i : Fin k) : HasLaw (X k i) (poissonMeasure (r * N / k)) P := by
      have hlen : ((r : ℝ≥0∞) • nnvolume) (cell k i) = (((r * N / k : ℝ≥0) : ℝ≥0∞)) := by
        rw [smul_apply, smul_eq_mul, nnvolume_Ioc]
        have hsub : (((i + 1 : ℕ) : ℝ≥0) * N / k) - ((i : ℝ≥0) * N / k) =
            (N : ℝ≥0) / k := by
          by_cases hk : k = 0
          · subst hk; simp
          · apply NNReal.coe_injective
            have hle : ((i : ℝ≥0) * N / k) ≤ (((i + 1 : ℕ) : ℝ≥0) * N / k) := by
              gcongr
              exact Nat.le_succ i
            rw [NNReal.coe_sub hle]
            push_cast
            ring
        rw [hsub, ← ENNReal.coe_mul, mul_div_assoc]
      have hl := hM.hasLaw_natFloor (A := cell k i) measurableSet_Ioc
        (by rw [hlen]; exact ENNReal.coe_lt_top)
      simpa only [X, hlen, ENNReal.toNNReal_coe] using hl
    have htend := tendsto_measureReal_exists_two_le_of_hasLaw_poissonMeasure (r * N)
      (fun k i ↦ by simpa [mul_div_assoc] using hX k i)
    let bad : Set Ω := {ω | IsLocallyFiniteMeasure (M ω) ∧ (M ω).IsIntegerValued ∧
      ∃ x ∈ Set.Ioc (0 : ℝ≥0) N, 2 ≤ M ω {x}}
    have hbad_sub (k : ℕ) (hk : 0 < k) : bad ⊆ {ω | ∃ i : Fin k, 2 ≤ X k i ω} := by
      rintro ω ⟨hlocω, hintω, x, hx, hx2⟩
      have hNpos : 0 < N := by
        by_contra hN0
        have hN0' : N = 0 := by omega
        rw [hN0', Nat.cast_zero, Set.Ioc_eq_empty_of_le (le_refl 0)] at hx
        exact hx
      have hcov : Set.Ioc (0 : ℝ≥0) N ⊆ ⋃ i : Fin k, cell k i := by
        intro y hy
        have hypos : (0 : ℝ) < (y : ℝ) * k / N :=
          div_pos (mul_pos (NNReal.coe_pos.mpr hy.1) (Nat.cast_pos.mpr hk))
            (Nat.cast_pos.mpr hNpos)
        have hceil_pos : 1 ≤ ⌈(y : ℝ) * k / N⌉₊ := Nat.one_le_ceil_iff.mpr hypos
        have hceil_le : ⌈(y : ℝ) * k / N⌉₊ ≤ k := by
          refine Nat.ceil_le.mpr ?_
          rw [div_le_iff₀ (Nat.cast_pos.mpr hNpos)]
          have hyN : (y : ℝ) ≤ N := hy.2
          exact (mul_le_mul_of_nonneg_right hyN (Nat.cast_nonneg k)).trans_eq (mul_comm _ _)
        let idx : ℕ := ⌈(y : ℝ) * k / N⌉₊ - 1
        have hidx_lt : idx < k := by omega
        have hidx_succ : idx + 1 = ⌈(y : ℝ) * k / N⌉₊ := Nat.sub_add_cancel hceil_pos
        refine Set.mem_iUnion.mpr ⟨⟨idx, hidx_lt⟩, ?_⟩
        refine ⟨?_, ?_⟩
        · change ((idx : ℝ≥0) * N / k) < y
          rw [← NNReal.coe_lt_coe]
          push_cast
          rw [div_lt_iff₀ (Nat.cast_pos.mpr hk), ← lt_div_iff₀ (Nat.cast_pos.mpr hNpos)]
          exact Nat.lt_ceil.mp (by omega : idx < ⌈(y : ℝ) * k / N⌉₊)
        · change y ≤ (((idx + 1 : ℕ) : ℝ≥0) * N / k)
          rw [← NNReal.coe_le_coe]
          push_cast
          rw [le_div_iff₀ (Nat.cast_pos.mpr hk), ← div_le_iff₀ (Nat.cast_pos.mpr hNpos)]
          have hle_ceil : (y : ℝ) * k / N ≤ ((idx + 1 : ℕ) : ℝ) :=
            hidx_succ ▸ Nat.le_ceil ((y : ℝ) * k / N)
          simpa [Nat.cast_add, Nat.cast_one] using hle_ceil
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
      refine ⟨i, ?_⟩
      have hle : (2 : ℝ≥0∞) ≤ M ω (cell k i) :=
        hx2.trans (measure_mono (Set.singleton_subset_iff.mpr hi))
      have hlt : M ω (cell k i) < ∞ :=
        lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top
      obtain ⟨m, hm⟩ := hintω.exists_eq_natCast measurableSet_Ioc hlt
      rw [hm] at hle
      have hm2 : 2 ≤ m := by exact_mod_cast hle
      dsimp [X]
      rw [hm]
      simpa using hm2
    have hbad_null : P bad = 0 := by
      rw [← measureReal_eq_zero_iff]
      apply le_antisymm _ measureReal_nonneg
      refine ge_of_tendsto htend ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      exact measureReal_mono (hbad_sub k hk) (measure_ne_top _ _)
    filter_upwards [hloc, hint, compl_mem_ae_iff.mpr hbad_null] with ω hlocω hintω hnbad
    intro x hx
    by_contra! hgt
    have hone : (2 : ℝ≥0∞) ≤ M ω {x} := by
      have hlt : M ω {x} < ∞ :=
        lt_of_le_of_lt (measure_mono (Set.singleton_subset_iff.mpr hx.2)) measure_Iic_lt_top
      obtain ⟨m, hm⟩ := hintω.exists_eq_natCast (measurableSet_singleton x) hlt
      rw [hm] at hgt ⊢
      have : 1 < m := by exact_mod_cast hgt
      exact_mod_cast (by omega : 2 ≤ m)
    exact hnbad ⟨hlocω, hintω, x, hx, hone⟩
  filter_upwards [h0, ae_all_iff.mpr hIoc] with ω h0ω hIocω x
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [h0ω]
  · obtain ⟨N, hN⟩ := exists_nat_ge x
    exact hIocω N x ⟨pos_iff_ne_zero.mpr hx0, hN⟩

/-- Any pair of independent homogeneous Poisson random measures on `ℝ≥0` almost surely realizes a
simple, locally finite, integer-valued configuration with disjoint supports and no atom at `0`. -/
theorem ae_isSimpleDisjointConfig {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₁ M₂ : Ω → Measure ℝ≥0} {lam₁ lam₂ : ℝ≥0}
    (hM₁ : IsPoissonRandomMeasure P M₁ ((lam₁ : ℝ≥0∞) • nnvolume))
    (hM₂ : IsPoissonRandomMeasure P M₂ ((lam₂ : ℝ≥0∞) • nnvolume))
    (hind : IndepFun M₁ M₂ P) :
    ∀ᵐ ω ∂P, IsSimpleDisjointConfig (M₁ ω) (M₂ ω) := by
  have hprob := hM₁.isProbabilityMeasure
  have hlf₁ : IsLocallyFiniteMeasure ((lam₁ : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hlf₂ : IsLocallyFiniteMeasure ((lam₂ : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hindFin : iIndepFun (fun b : Fin 2 ↦ ![M₁, M₂] b) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S s hs
    have h12 := indepFun_iff_measure_inter_preimage_eq_mul.mp hind
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = Finset.univ := by
        ext i; fin_cases i <;> simp [h0, h1]
      subst hS
      simp only [Finset.mem_univ, iInter_true, Fin.prod_univ_two]
      have hinter : (⋂ i : Fin 2, ![M₁, M₂] i ⁻¹' s i) = M₁ ⁻¹' s 0 ∩ M₂ ⁻¹' s 1 := by
        ext ω; simp [Fin.forall_fin_two]
      rw [hinter]
      exact h12 (s 0) (s 1) (hs 0 (Finset.mem_univ 0)) (hs 1 (Finset.mem_univ 1))
    · have hS : S = {0} := by
        ext i; fin_cases i <;> simp [h0, h1]
      subst hS
      simp
    · have hS : S = {1} := by
        ext i; fin_cases i <;> simp [h0, h1]
      subst hS
      simp
    · have hS : S = ∅ := by
        ext i; fin_cases i <;> simp [h0, h1]
      subst hS
      simp
  have hMsum : IsPoissonRandomMeasure P (fun ω ↦ M₁ ω + M₂ ω)
      (((lam₁ + lam₂ : ℝ≥0) : ℝ≥0∞) • nnvolume) := by
    have hs := isPoissonRandomMeasure_finsetSum (s := Finset.univ)
      (N := fun b : Fin 2 ↦ ![M₁, M₂] b)
      (Λ := fun b : Fin 2 ↦ ((![lam₁, lam₂] b : ℝ≥0) : ℝ≥0∞) • nnvolume)
      (fun b _ ↦ by fin_cases b <;> simpa using ‹_›)
      (hindFin.precomp Subtype.val_injective)
    have hsumN : (fun ω ↦ ∑ b ∈ (Finset.univ : Finset (Fin 2)), ![M₁, M₂] b ω) =
        fun ω ↦ M₁ ω + M₂ ω := by
      ext ω
      simp [Fin.sum_univ_two]
    have hsumL : (∑ b ∈ (Finset.univ : Finset (Fin 2)),
        ((![lam₁, lam₂] b : ℝ≥0) : ℝ≥0∞) • nnvolume) =
        (((lam₁ + lam₂ : ℝ≥0) : ℝ≥0∞) • nnvolume) := by
      simp [Fin.sum_univ_two, add_smul, ENNReal.coe_add]
    rwa [hsumN, hsumL] at hs
  filter_upwards [hM₁.ae_isLocallyFiniteMeasure, hM₂.ae_isLocallyFiniteMeasure,
    hM₁.ae_isIntegerValued, hM₂.ae_isIntegerValued,
    ae_singleton_zero_eq_zero hM₁, ae_singleton_zero_eq_zero hM₂,
    ae_no_double_atoms hM₁, ae_no_double_atoms hM₂,
    ae_no_double_atoms hMsum] with ω h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun x ↦ ?_⟩
  by_contra! hne
  have hlt1 : M₁ ω {x} < ∞ := lt_of_le_of_lt (h7 x) (by simp)
  have hlt2 : M₂ ω {x} < ∞ := lt_of_le_of_lt (h8 x) (by simp)
  have ha1 := h3.one_le_apply hne.1
  have ha2 := h4.one_le_apply hne.2
  have hsumle := h9 x
  simp only [FunLike.coe_add, Pi.add_apply] at hsumle
  have h2le : (2 : ℝ≥0∞) ≤ M₁ ω {x} + M₂ ω {x} := by
    have : (1 : ℝ≥0∞) + 1 ≤ M₁ ω {x} + M₂ ω {x} := add_le_add ha1 ha2
    simpa [one_add_one_eq_two] using this
  exact absurd (h2le.trans hsumle) (by norm_num)

/-! ### 2. Deterministic Linear Program (`\eqref{baseDLP}`) -/

/-- Objective value of the deterministic linear program `\eqref{baseDLP}` for acceptance proportions
`z₁, z₂`. -/
def dlpObjective (lam₁ lam₂ T p₁ p₂ z₁ z₂ : ℝ) : ℝ :=
  lam₁ * T * p₁ * z₁ + lam₂ * T * p₂ * z₂

/-- Feasibility predicate of the deterministic linear program `\eqref{baseDLP}`. -/
def dlpFeasible (lam₁ lam₂ T n z₁ z₂ : ℝ) : Prop :=
  z₁ ∈ Set.Icc 0 1 ∧ z₂ ∈ Set.Icc 0 1 ∧ lam₁ * T * z₁ + lam₂ * T * z₂ ≤ n

/-- When `lam₁ * T ≤ n ≤ (lam₁ + lam₂) * T`, the deterministic linear program `\eqref{baseDLP}` is
solved by `z₁* = 1` and `z₂* = (n - lam₁ * T) / (lam₂ * T)` (on the `β`-line `n = β * T`,
`z₂* = (β - lam₁) / lam₂`). -/
theorem dlp_optimal_on_line {lam₁ lam₂ T p₁ p₂ n : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hT : 0 < T) (hp₂ : 0 < p₂) (hp : p₂ ≤ p₁)
    (hlow : lam₁ * T ≤ n) (hhigh : n ≤ (lam₁ + lam₂) * T) :
    let z₁ := (1 : ℝ)
    let z₂ := (n - lam₁ * T) / (lam₂ * T)
    dlpFeasible lam₁ lam₂ T n z₁ z₂ ∧
      ∀ w₁ w₂, dlpFeasible lam₁ lam₂ T n w₁ w₂ →
        dlpObjective lam₁ lam₂ T p₁ p₂ w₁ w₂ ≤ dlpObjective lam₁ lam₂ T p₁ p₂ z₁ z₂ := by
  intro z₁ z₂
  have hden : 0 < lam₂ * T := mul_pos hlam₂ hT
  refine ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨div_nonneg (sub_nonneg.mpr hlow) hden.le,
    (div_le_one hden).mpr (by linarith)⟩, ?_⟩, fun w₁ w₂ ⟨hw₁, _, hcap⟩ ↦ ?_⟩
  · dsimp [z₁, z₂]
    rw [mul_one, mul_div_cancel₀ _ hden.ne']
    linarith
  · dsimp [dlpObjective, z₁, z₂]
    have hdiff : 0 ≤ (p₁ - p₂) * (lam₁ * T * (1 - w₁)) :=
      mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg (mul_pos hlam₁ hT).le (sub_nonneg.mpr hw₁.2))
    have hcap' : p₂ * (lam₁ * T * w₁ + lam₂ * T * w₂) ≤ p₂ * n :=
      mul_le_mul_of_nonneg_left hcap hp₂.le
    have hid : lam₁ * T * p₁ * 1 + lam₂ * T * p₂ * ((n - lam₁ * T) / (lam₂ * T)) =
        p₂ * n + (p₁ - p₂) * (lam₁ * T) := by
      have hmul : lam₂ * T * p₂ * ((n - lam₁ * T) / (lam₂ * T)) = p₂ * (n - lam₁ * T) := by
        rw [mul_assoc, mul_comm p₂ _, ← mul_assoc, mul_div_cancel₀ _ hden.ne', mul_comm]
      rw [hmul]
      ring
    rw [hid]
    nlinarith

/-- When `0 ≤ n ≤ lam₁ * T`, the deterministic linear program `\eqref{baseDLP}` is solved by
`z₁* = n / (lam₁ * T)` and `z₂* = 0`. -/
theorem dlp_optimal_low {lam₁ lam₂ T p₁ p₂ n : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hT : 0 < T) (hp₂ : 0 < p₂) (hp : p₂ ≤ p₁)
    (hn : 0 ≤ n) (hlow : n ≤ lam₁ * T) :
    let z₁ := n / (lam₁ * T)
    let z₂ := (0 : ℝ)
    dlpFeasible lam₁ lam₂ T n z₁ z₂ ∧
      ∀ w₁ w₂, dlpFeasible lam₁ lam₂ T n w₁ w₂ →
        dlpObjective lam₁ lam₂ T p₁ p₂ w₁ w₂ ≤ dlpObjective lam₁ lam₂ T p₁ p₂ z₁ z₂ := by
  intro z₁ z₂
  have hden : 0 < lam₁ * T := mul_pos hlam₁ hT
  refine ⟨⟨⟨div_nonneg hn hden.le, (div_le_one hden).mpr hlow⟩, ⟨le_rfl, zero_le_one⟩, ?_⟩,
    fun w₁ w₂ ⟨_, hw₂, hcap⟩ ↦ ?_⟩
  · dsimp [z₁, z₂]
    rw [mul_zero, add_zero, mul_div_cancel₀ _ hden.ne']
  · dsimp [dlpObjective, z₁, z₂]
    have h1 : lam₁ * T * p₁ * (n / (lam₁ * T)) + lam₂ * T * p₂ * 0 = p₁ * n := by
      rw [mul_zero, add_zero, mul_assoc, mul_comm p₁ _, ← mul_assoc,
        mul_div_cancel₀ _ hden.ne', mul_comm]
    rw [h1]
    have h2 : lam₁ * T * p₁ * w₁ + lam₂ * T * p₂ * w₂ ≤
        p₁ * (lam₁ * T * w₁ + lam₂ * T * w₂) := by
      have : lam₂ * T * p₂ * w₂ ≤ lam₂ * T * p₁ * w₂ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_pos hlam₂ hT).le) hw₂.1
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_left hcap (hp₂.le.trans hp))

/-- When `(lam₁ + lam₂) * T ≤ n`, the deterministic linear program `\eqref{baseDLP}` is solved by
`z₁* = 1` and `z₂* = 1`. -/
theorem dlp_optimal_high {lam₁ lam₂ T p₁ p₂ n : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hT : 0 < T) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hhigh : (lam₁ + lam₂) * T ≤ n) :
    dlpFeasible lam₁ lam₂ T n 1 1 ∧
      ∀ w₁ w₂, dlpFeasible lam₁ lam₂ T n w₁ w₂ →
        dlpObjective lam₁ lam₂ T p₁ p₂ w₁ w₂ ≤ dlpObjective lam₁ lam₂ T p₁ p₂ 1 1 := by
  refine ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, by linarith⟩,
    fun w₁ w₂ ⟨hw₁, hw₂, _⟩ ↦ ?_⟩
  dsimp [dlpObjective]
  have h1 : lam₁ * T * p₁ * w₁ ≤ lam₁ * T * p₁ * 1 :=
    mul_le_mul_of_nonneg_left hw₁.2 (by positivity)
  have h2 : lam₂ * T * p₂ * w₂ ≤ lam₂ * T * p₂ * 1 :=
    mul_le_mul_of_nonneg_left hw₂.2 (by positivity)
  exact add_le_add h1 h2

/-! ### 3. Arrival Counts, Chronological Enumeration, Time-Shifting & Rescaling -/

/-- Number of arrivals of counting measure `μ` during elapsed time `(0, u]`. -/
noncomputable def arrivalCount (μ : Measure ℝ≥0) (u : ℝ≥0) : ℕ :=
  ⌊(μ (Set.Ioc 0 u)).toNNReal⌋₊

/-- Definitional unfolding of `arrivalCount`. -/
theorem arrivalCount_def (μ : Measure ℝ≥0) (u : ℝ≥0) :
    arrivalCount μ u = ⌊(μ (Set.Ioc 0 u)).toNNReal⌋₊ :=
  rfl

@[simp]
theorem arrivalCount_zero (μ : Measure ℝ≥0) : arrivalCount μ 0 = 0 := by
  simp [arrivalCount]

theorem arrivalCount_mono {μ : Measure ℝ≥0} [IsLocallyFiniteMeasure μ] :
    Monotone (arrivalCount μ) := by
  intro a b hab
  refine Nat.floor_mono (ENNReal.toNNReal_mono ?_ (measure_mono (Set.Ioc_subset_Ioc_right hab)))
  exact lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top |>.ne

theorem natCast_arrivalCount_eq {μ : Measure ℝ≥0} [IsLocallyFiniteMeasure μ]
    (hint : μ.IsIntegerValued) (u : ℝ≥0) :
    (arrivalCount μ u : ℝ≥0∞) = μ (Set.Ioc 0 u) := by
  have hlt : μ (Set.Ioc 0 u) < ∞ :=
    lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top
  obtain ⟨m, hm⟩ := hint.exists_eq_natCast measurableSet_Ioc hlt
  simp [arrivalCount, hm]

theorem natCast_arrivalCount_eq_Iic {μ : Measure ℝ≥0} [IsLocallyFiniteMeasure μ]
    (hint : μ.IsIntegerValued) (h0 : μ {0} = 0) (u : ℝ≥0) :
    (arrivalCount μ u : ℝ≥0∞) = μ (Set.Iic u) := by
  rw [natCast_arrivalCount_eq hint u]
  have hunion : Set.Iic u = {0} ∪ Set.Ioc 0 u := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · intro hx
      rcases eq_or_ne x 0 with rfl | hx0
      · exact Or.inl rfl
      · exact Or.inr ⟨pos_iff_ne_zero.mpr hx0, hx⟩
    · rintro (rfl | hx)
      · exact bot_le
      · exact hx.2
  rw [hunion, measure_union (by simp) measurableSet_Ioc, h0, zero_add]

theorem hasLaw_arrivalCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} {r : ℝ≥0}
    (hM : IsPoissonRandomMeasure P M ((r : ℝ≥0∞) • nnvolume)) (u : ℝ≥0) :
    HasLaw (fun ω ↦ arrivalCount (M ω) u) (poissonMeasure (r * u)) P := by
  simpa [arrivalCount] using hM.hasLaw_nat_count_Ioc_smul_nnvolume 0 u

theorem integrable_arrivalCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} {r : ℝ≥0}
    (hM : IsPoissonRandomMeasure P M ((r : ℝ≥0∞) • nnvolume)) (u : ℝ≥0) :
    Integrable (fun ω ↦ (arrivalCount (M ω) u : ℝ)) P := by
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure (r * u)) := by
    simpa only [mixedPoissonMeasure_dirac, Nat.descFactorial_one] using
      (integrable_descFactorial_mixedPoissonMeasure_iff
        (ρ := Measure.dirac (r * u)) 1).2
        (integrable_dirac (by simp [← ENNReal.coe_mul, ENNReal.coe_lt_top]))
  have hmap : Measure.map (fun ω ↦ arrivalCount (M ω) u) P = poissonMeasure (r * u) :=
    (hasLaw_arrivalCount hM u).map_eq
  have hint' : Integrable (fun k : ℕ ↦ (k : ℝ))
      (Measure.map (fun ω ↦ arrivalCount (M ω) u) P) := hmap ▸ hint
  exact (integrable_map_measure hint'.aestronglyMeasurable
    (hM.measurable_nat_count u).aemeasurable).mp hint'

/-- Chronological list of offline arrival events `(u, true)` in `(0, T]`. -/
noncomputable def offlineEvents (μ₁ : Measure ℝ≥0) (T : ℝ≥0) : List (ℝ≥0 × Bool) :=
  (List.range (arrivalCount μ₁ T)).map fun k ↦ ((μ₁.occurrenceTime k).toNNReal, true)

/-- Definitional unfolding of `offlineEvents`. -/
theorem offlineEvents_def (μ₁ : Measure ℝ≥0) (T : ℝ≥0) :
    offlineEvents μ₁ T =
      (List.range (arrivalCount μ₁ T)).map fun k ↦ ((μ₁.occurrenceTime k).toNNReal, true) :=
  rfl

/-- Chronological list of online arrival events `(u, false)` in `(0, T]`. -/
noncomputable def onlineEvents (μ₂ : Measure ℝ≥0) (T : ℝ≥0) : List (ℝ≥0 × Bool) :=
  (List.range (arrivalCount μ₂ T)).map fun k ↦ ((μ₂.occurrenceTime k).toNNReal, false)

/-- Definitional unfolding of `onlineEvents`. -/
theorem onlineEvents_def (μ₂ : Measure ℝ≥0) (T : ℝ≥0) :
    onlineEvents μ₂ T =
      (List.range (arrivalCount μ₂ T)).map fun k ↦ ((μ₂.occurrenceTime k).toNNReal, false) :=
  rfl

/-- Merged chronological list of all arrival events `(u, b)` (`b = true` offline,
`b = false` online) in `(0, T]`. -/
noncomputable def arrivalEvents (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) : List (ℝ≥0 × Bool) :=
  (offlineEvents μ₁ T ++ onlineEvents μ₂ T).mergeSort (fun a b ↦ decide (a.1 ≤ b.1))

/-- Definitional unfolding of `arrivalEvents`. -/
theorem arrivalEvents_def (μ₁ μ₂ : Measure ℝ≥0) (T : ℝ≥0) :
    arrivalEvents μ₁ μ₂ T =
      (offlineEvents μ₁ T ++ onlineEvents μ₂ T).mergeSort (fun a b ↦ decide (a.1 ≤ b.1)) :=
  rfl

private theorem occurrenceTime_lt_top_of_lt_arrivalCount {μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure μ] (hint : μ.IsIntegerValued) {T : ℝ≥0} {k : ℕ}
    (hk : k < arrivalCount μ T) :
    μ.occurrenceTime k ≤ T := by
  rw [μ.occurrenceTime_le_iff k T]
  have hle : ((k + 1 : ℕ) : ℝ≥0∞) ≤ (arrivalCount μ T : ℝ≥0∞) := by exact_mod_cast hk
  push_cast at hle
  exact hle.trans ((natCast_arrivalCount_eq hint T).symm ▸ measure_mono Set.Ioc_subset_Iic_self)

private theorem measure_Iio_occurrenceTime_le {μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure μ] (hint : μ.IsIntegerValued)
    (k : ℕ) {t : ℝ≥0} (ht : ((t : ℝ≥0∞) = μ.occurrenceTime k)) :
    μ (Set.Iio t) ≤ k := by
  by_cases ht0 : t = 0
  · subst ht0
    simp
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
    let seq : ℕ → ℝ≥0 := fun n ↦ t * (1 - 1 / ((n : ℝ≥0) + 2))
    have hseq_lt (n : ℕ) : seq n < t := by
      have hlt1 : (1 - 1 / ((n : ℝ≥0) + 2) : ℝ≥0) < 1 := by
        rw [← NNReal.coe_lt_coe]
        push_cast
        have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have h1le : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
        rw [NNReal.coe_sub (div_le_self zero_le_one h1le)]
        push_cast
        linarith [div_pos zero_lt_one hpos2]
      simpa [seq] using mul_lt_of_lt_one_right htpos hlt1
    have hseq_mono : Monotone seq := by
      intro m n hmn
      refine mul_le_mul_of_nonneg_left ?_ t.coe_nonneg
      rw [← NNReal.coe_le_coe]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      rw [NNReal.coe_sub (div_le_self zero_le_one hm1),
        NNReal.coe_sub (div_le_self zero_le_one hn1)]
      push_cast
      have hdiv : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      linarith
    have hunion : Set.Iio t = ⋃ n : ℕ, Set.Iic (seq n) := by
      ext x
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hx
        have hdiff : 0 < (t : ℝ) - x := sub_pos.mpr hx
        have htposR : (0 : ℝ) < t := NNReal.coe_pos.mpr htpos
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hdiff htposR)
        refine ⟨n + 1, ?_⟩
        have hsub : (1 : ℝ≥0) / (((n + 1 : ℕ) : ℝ≥0) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast (by omega : 1 ≤ n + 1 + 2)
        have hcoe_sub : ((1 - 1 / (((n + 1 : ℕ) : ℝ≥0) + 2) : ℝ≥0) : ℝ) =
            1 - 1 / (((n : ℝ) + 1) + 2) := by
          rw [NNReal.coe_sub hsub]
          push_cast
          ring
        change (x : ℝ) ≤ (t : ℝ) * ((1 - 1 / (((n + 1 : ℕ) : ℝ≥0) + 2) : ℝ≥0) : ℝ)
        rw [hcoe_sub]
        have hn' : (1 : ℝ) / (((n : ℝ) + 1) + 2) < ((t : ℝ) - x) / t := by
          refine lt_trans (one_div_lt_one_div_of_lt (by positivity) ?_) hn
          linarith
        rw [lt_div_iff₀ htposR] at hn'
        linarith
      · rintro ⟨n, hn⟩
        exact lt_of_le_of_lt hn (hseq_lt n)
    have hmono_set : Monotone (fun n : ℕ ↦ Set.Iic (seq n)) :=
      fun _ _ hmn ↦ Set.Iic_subset_Iic.mpr (hseq_mono hmn)
    rw [hunion, hmono_set.measure_iUnion]
    refine iSup_le fun n ↦ ?_
    have hlt_occ : (seq n : ℝ≥0∞) < μ.occurrenceTime k := by
      rw [← ht]
      exact_mod_cast hseq_lt n
    have hlt_meas : μ (Set.Iic (seq n)) < k + 1 := by
      by_contra! hge
      exact hlt_occ.not_ge (μ.occurrenceTime_le_of_le hge)
    have hfin : μ (Set.Iic (seq n)) < ∞ := measure_Iic_lt_top
    obtain ⟨m, hm⟩ := hint.exists_eq_natCast measurableSet_Iic hfin
    rw [hm] at hlt_meas ⊢
    have hm_lt : m < k + 1 := by exact_mod_cast hlt_meas
    exact_mod_cast (by omega : m ≤ k)

private theorem singleton_occurrenceTime_eq_one {μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure μ] (hint : μ.IsIntegerValued)
    (hsimple : ∀ x, μ {x} ≤ 1) {T : ℝ≥0} {k : ℕ} (hk : k < arrivalCount μ T) :
    μ {(μ.occurrenceTime k).toNNReal} = 1 := by
  have hleT := occurrenceTime_lt_top_of_lt_arrivalCount hint hk
  have hne : μ.occurrenceTime k ≠ ∞ := (lt_of_le_of_lt hleT ENNReal.coe_lt_top).ne
  set t : ℝ≥0 := (μ.occurrenceTime k).toNNReal
  have ht : (t : ℝ≥0∞) = μ.occurrenceTime k := ENNReal.coe_toNNReal hne
  have hIic : (k + 1 : ℝ≥0∞) ≤ μ (Set.Iic t) := by
    rw [← μ.occurrenceTime_le_iff k t, ht]
  have hIio : μ (Set.Iio t) ≤ k := measure_Iio_occurrenceTime_le hint k ht
  have hsplit : Set.Iic t = Set.Iio t ∪ {t} := Set.Iio_union_right.symm
  rw [hsplit, measure_union (by simp) (measurableSet_singleton t)] at hIic
  refine le_antisymm (hsimple t) ?_
  by_contra! hlt
  have hlt_fin : μ {t} < ∞ := lt_of_le_of_lt (hsimple t) (by simp)
  obtain ⟨m, hm⟩ := hint.exists_eq_natCast (measurableSet_singleton t) hlt_fin
  rw [hm] at hlt hIic
  have hm0 : m = 0 := by
    have : m < 1 := by exact_mod_cast hlt
    omega
  rw [hm0, Nat.cast_zero, add_zero] at hIic
  have hcontr := hIic.trans hIio
  have : k + 1 ≤ k := by exact_mod_cast hcontr
  omega

private theorem mem_unitEvents_iff {μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure μ] (hint : μ.IsIntegerValued) (h0 : μ {0} = 0)
    (hsimple : ∀ x, μ {x} ≤ 1) (T : ℝ≥0) (b : Bool) (u : ℝ≥0) :
    (u, b) ∈ (List.range (arrivalCount μ T)).map (fun k ↦ ((μ.occurrenceTime k).toNNReal, b)) ↔
      u ∈ Set.Ioc 0 T ∧ μ {u} = 1 := by
  rw [List.mem_map]
  simp only [List.mem_range, Prod.mk.injEq, and_true]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hleT := occurrenceTime_lt_top_of_lt_arrivalCount hint hk
    have h1 := singleton_occurrenceTime_eq_one hint hsimple hk
    have hleT' : (μ.occurrenceTime k).toNNReal ≤ T := by
      simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top hleT
    refine ⟨⟨?_, hleT'⟩, h1⟩
    by_contra! hu0
    have hu0' : (μ.occurrenceTime k).toNNReal = 0 := le_bot_iff.mp hu0
    rw [hu0', h0] at h1
    exact zero_ne_one h1
  · rintro ⟨⟨hu0, huT⟩, h1⟩
    have hle_cnt : μ (Set.Ioc 0 u) ≤ arrivalCount μ T := by
      rw [natCast_arrivalCount_eq hint T]
      exact measure_mono (Set.Ioc_subset_Ioc_right huT)
    have hlt_fin : μ (Set.Ioc 0 u) < ∞ :=
      lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top
    obtain ⟨k, hk⟩ := hint.exists_eq_natCast measurableSet_Ioc hlt_fin
    have hpos_k : 1 ≤ k := by
      have hle1 : (1 : ℝ≥0∞) ≤ μ (Set.Ioc 0 u) :=
        h1 ▸ measure_mono (Set.singleton_subset_iff.mpr ⟨hu0, le_rfl⟩)
      rw [hk] at hle1
      exact_mod_cast hle1
    let m := k - 1
    have hm_eq : m + 1 = k := Nat.sub_add_cancel hpos_k
    have hm_lt : m < arrivalCount μ T := by
      rw [hk, ← hm_eq] at hle_cnt
      exact_mod_cast hle_cnt
    refine ⟨m, hm_lt, ?_⟩
    have hle_occ : μ.occurrenceTime m ≤ u := by
      rw [μ.occurrenceTime_le_iff m u, ← natCast_arrivalCount_eq_Iic hint h0 u,
        natCast_arrivalCount_eq hint u, hk, ← hm_eq]
      exact_mod_cast (by omega : m + 1 ≤ m + 1)
    have hge_occ : (u : ℝ≥0∞) ≤ μ.occurrenceTime m := by
      by_contra! hlt_occ
      obtain ⟨s, hsu, hs_meas⟩ := (μ.occurrenceTime_lt_iff m u).1 hlt_occ
      have hsu' : s < u := by exact_mod_cast hsu
      have hsub : Set.Iic s ∪ {u} ⊆ Set.Iic u :=
        Set.union_subset (Set.Iic_subset_Iic.mpr hsu'.le) (Set.singleton_subset_iff.mpr le_rfl)
      have hsum_le : μ (Set.Iic s) + μ {u} ≤ μ (Set.Iic u) := by
        rw [← measure_union (Set.disjoint_singleton_right.mpr (notMem_Iic.mpr hsu'))
          (measurableSet_singleton u)]
        exact measure_mono hsub
      rw [← natCast_arrivalCount_eq_Iic hint h0 u, natCast_arrivalCount_eq hint u, hk,
        ← hm_eq, h1] at hsum_le
      have hsum_le' : μ (Set.Iic s) + 1 ≤ ((m + 1 : ℕ) : ℝ≥0∞) := by
        simpa [Nat.cast_add, Nat.cast_one] using hsum_le
      have hcontr := (add_le_add_left hs_meas 1).trans hsum_le'
      have : m + 1 + 1 ≤ m + 1 := by exact_mod_cast hcontr
      omega
    have heq_occ : μ.occurrenceTime m = u := le_antisymm hle_occ hge_occ
    rw [heq_occ, ENNReal.toNNReal_coe]

theorem mem_arrivalEvents_iff {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (T : ℝ≥0) (ev : ℝ≥0 × Bool) :
    ev ∈ arrivalEvents μ₁ μ₂ T ↔
      ev.1 ∈ Set.Ioc 0 T ∧ cond ev.2 (μ₁ {ev.1} = 1) (μ₂ {ev.1} = 1) := by
  rcases hcfg with ⟨hlf₁, hlf₂, hint₁, hint₂, h0₁, h0₂, hs₁, hs₂, _⟩
  rw [arrivalEvents, List.mem_mergeSort, List.mem_append]
  rcases ev with ⟨u, b⟩
  cases b
  · have hmem2 := mem_unitEvents_iff hint₂ h0₂ hs₂ T false u
    have hnot1 : (u, false) ∉ offlineEvents μ₁ T := by
      simp [offlineEvents]
    simpa [onlineEvents, hnot1] using hmem2
  · have hmem1 := mem_unitEvents_iff hint₁ h0₁ hs₁ T true u
    have hnot2 : (u, true) ∉ onlineEvents μ₂ T := by
      simp [onlineEvents]
    simpa [offlineEvents, hnot2] using hmem1

private theorem strictMono_toNNReal_occurrenceTime {μ : Measure ℝ≥0}
    [IsLocallyFiniteMeasure μ] (hint : μ.IsIntegerValued)
    (hsimple : ∀ x, μ {x} ≤ 1) (T : ℝ≥0) :
    StrictMonoOn (fun k : ℕ ↦ (μ.occurrenceTime k).toNNReal) {k | k < arrivalCount μ T} := by
  intro i hi j hj hij
  have hi' : i < arrivalCount μ T := hi
  have hj' : j < arrivalCount μ T := hj
  have hle : (μ.occurrenceTime i).toNNReal ≤ (μ.occurrenceTime j).toNNReal :=
    ENNReal.toNNReal_mono (lt_of_le_of_lt (occurrenceTime_lt_top_of_lt_arrivalCount hint hj')
      ENNReal.coe_lt_top).ne (μ.monotone_occurrenceTime hij.le)
  refine lt_of_le_of_ne hle ?_
  intro heq
  change (μ.occurrenceTime i).toNNReal = (μ.occurrenceTime j).toNNReal at heq
  have hi_ne : μ.occurrenceTime i ≠ ∞ :=
    (lt_of_le_of_lt (occurrenceTime_lt_top_of_lt_arrivalCount hint hi') ENNReal.coe_lt_top).ne
  have hj_ne : μ.occurrenceTime j ≠ ∞ :=
    (lt_of_le_of_lt (occurrenceTime_lt_top_of_lt_arrivalCount hint hj') ENNReal.coe_lt_top).ne
  have hocc_eq : μ.occurrenceTime i = μ.occurrenceTime j := by
    rw [← ENNReal.coe_toNNReal hi_ne, ← ENNReal.coe_toNNReal hj_ne, heq]
  set t : ℝ≥0 := (μ.occurrenceTime i).toNNReal
  have ht : (t : ℝ≥0∞) = μ.occurrenceTime i := ENNReal.coe_toNNReal hi_ne
  have hj_le : ((j : ℕ) + 1 : ℝ≥0∞) ≤ μ (Set.Iic t) := by
    rw [← μ.occurrenceTime_le_iff j t, ht, hocc_eq]
  have hi_io : μ (Set.Iio t) ≤ i := measure_Iio_occurrenceTime_le hint i ht
  have hsplit : Set.Iic t = Set.Iio t ∪ {t} := Set.Iio_union_right.symm
  rw [hsplit, measure_union (by simp) (measurableSet_singleton t)] at hj_le
  have hsum_le : μ (Set.Iio t) + μ {t} ≤ (i : ℝ≥0∞) + 1 := add_le_add hi_io (hsimple t)
  have hcontr := hj_le.trans hsum_le
  have : (j : ℕ) + 1 ≤ (i : ℕ) + 1 := by exact_mod_cast hcontr
  omega

/-- The chronological arrival list `arrivalEvents μ₁ μ₂ T` is strictly ordered by arrival time
whenever `IsSimpleDisjointConfig μ₁ μ₂` holds. -/
theorem pairwise_lt_arrivalEvents {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (T : ℝ≥0) :
    (arrivalEvents μ₁ μ₂ T).Pairwise (fun a b ↦ a.1 < b.1) := by
  rcases hcfg with ⟨hlf₁, hlf₂, hint₁, hint₂, _, _, hs₁, hs₂, hdisj⟩
  have hsorted : (arrivalEvents μ₁ μ₂ T).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
    simpa [arrivalEvents] using
      (List.pairwise_mergeSort (le := fun a b : ℝ≥0 × Bool ↦ decide (a.1 ≤ b.1))
        (fun a b c ↦ by simp only [decide_eq_true_eq]; exact le_trans)
        (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a.1 b.1)
        (offlineEvents μ₁ T ++ onlineEvents μ₂ T))
  have hpairwise_map_range (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ]
      (hint : μ.IsIntegerValued) (hsimple : ∀ x, μ {x} ≤ 1) (b : Bool) :
      ((List.range (arrivalCount μ T)).map
        (fun k ↦ ((μ.occurrenceTime k).toNNReal, b))).Pairwise (fun x y ↦ x.1 ≠ y.1) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range]
    exact ((strictMono_toNNReal_occurrenceTime hint hsimple T) hi hj hij).ne
  have hnodup_base : (offlineEvents μ₁ T ++ onlineEvents μ₂ T).Pairwise (fun a b ↦ a.1 ≠ b.1) := by
    rw [List.pairwise_append]
    refine ⟨hpairwise_map_range μ₁ hint₁ hs₁ true, hpairwise_map_range μ₂ hint₂ hs₂ false,
      fun a ha b hb h ↦ ?_⟩
    rw [offlineEvents, List.mem_map] at ha
    rw [onlineEvents, List.mem_map] at hb
    rcases ha with ⟨i, hi, rfl⟩
    rcases hb with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hi hj
    have h1 := singleton_occurrenceTime_eq_one hint₁ hs₁ hi
    have h2 := singleton_occurrenceTime_eq_one hint₂ hs₂ hj
    change (μ₁.occurrenceTime i).toNNReal = (μ₂.occurrenceTime j).toNNReal at h
    rw [h] at h1
    rcases hdisj (μ₂.occurrenceTime j).toNNReal with hz | hz
    · rw [hz] at h1; exact zero_ne_one h1
    · rw [hz] at h2; exact zero_ne_one h2
  have hnodup_time : (arrivalEvents μ₁ μ₂ T).Pairwise (fun a b ↦ a.1 ≠ b.1) :=
    ((List.mergeSort_perm _ _).symm.pairwise_iff (fun {_ _} h ↦ h.symm)).mp hnodup_base
  exact (hsorted.and hnodup_time).imp fun hab ↦ lt_of_le_of_ne hab.1 hab.2

/-- Filtering `arrivalEvents μ₁ μ₂ T` to timestamps `≤ s` (for `s ≤ T`) recovers
`arrivalEvents μ₁ μ₂ s`. -/
theorem filter_le_arrivalEvents {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {s T : ℝ≥0} (hsT : s ≤ T) :
    (arrivalEvents μ₁ μ₂ T).filter (fun ev ↦ decide (ev.1 ≤ s)) = arrivalEvents μ₁ μ₂ s := by
  have hp1 := (pairwise_lt_arrivalEvents hcfg T).filter (fun ev ↦ decide (ev.1 ≤ s))
  have hp2 := pairwise_lt_arrivalEvents hcfg s
  have hnodup1 : ((arrivalEvents μ₁ μ₂ T).filter (fun ev ↦ decide (ev.1 ≤ s))).Nodup :=
    hp1.imp fun h ↦ Prod.ext_iff.not.mpr (not_and.mpr fun h1 _ ↦ h.ne h1)
  have hnodup2 : (arrivalEvents μ₁ μ₂ s).Nodup :=
    hp2.imp fun h ↦ Prod.ext_iff.not.mpr (not_and.mpr fun h1 _ ↦ h.ne h1)
  have hperm : List.Perm
      ((arrivalEvents μ₁ μ₂ T).filter (fun ev ↦ decide (ev.1 ≤ s)))
      (arrivalEvents μ₁ μ₂ s) := by
    rw [List.perm_ext_iff_of_nodup hnodup1 hnodup2]
    intro ev
    simp only [List.mem_filter, decide_eq_true_eq, mem_arrivalEvents_iff hcfg]
    exact ⟨fun ⟨⟨⟨h0, _⟩, hb⟩, hs⟩ ↦ ⟨⟨h0, hs⟩, hb⟩,
      fun ⟨⟨h0, hs⟩, hb⟩ ↦ ⟨⟨⟨h0, hs.trans hsT⟩, hb⟩, hs⟩⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ False.elim (lt_asymm h1 h2)) hp1 hp2

/-- Time-shifted counting measure `μ((a, a + ·])` obtained by restricting `μ` to `(a, ∞)` and
mapping forward along `x ↦ x - a`. -/
noncomputable def shiftMeasure (μ : Measure ℝ≥0) (a : ℝ≥0) : Measure ℝ≥0 :=
  (μ.restrict (Set.Ioi a)).map (fun x : ℝ≥0 ↦ x - a)

theorem shiftMeasure_def (μ : Measure ℝ≥0) (a : ℝ≥0) :
    shiftMeasure μ a = (μ.restrict (Set.Ioi a)).map (fun x : ℝ≥0 ↦ x - a) := rfl

theorem shiftMeasure_apply (μ : Measure ℝ≥0) (a : ℝ≥0) {A : Set ℝ≥0} (hA : MeasurableSet A) :
    shiftMeasure μ a A = μ (Set.Ioi a ∩ (fun x : ℝ≥0 ↦ x - a) ⁻¹' A) := by
  have hsub : Measurable (fun x : ℝ≥0 ↦ x - a) := measurable_id.sub_const a
  rw [shiftMeasure, Measure.map_apply hsub hA, Measure.restrict_apply (hsub hA), Set.inter_comm]

theorem shiftMeasure_singleton (μ : Measure ℝ≥0) (a u : ℝ≥0) :
    shiftMeasure μ a {u} = if u = 0 then 0 else μ {u + a} := by
  rw [shiftMeasure_apply μ a (measurableSet_singleton u)]
  by_cases hu : u = 0
  · subst hu
    have hempty : Set.Ioi a ∩ (fun x : ℝ≥0 ↦ x - a) ⁻¹' {(0 : ℝ≥0)} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hax
      exact (tsub_pos_of_lt hax).ne'
    simp [hempty]
  · have hu_pos : 0 < u := pos_iff_ne_zero.mpr hu
    have hset : Set.Ioi a ∩ (fun x : ℝ≥0 ↦ x - a) ⁻¹' {u} = {u + a} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hax, hxa⟩
        rw [← hxa, tsub_add_cancel_of_le hax.le]
      · rintro rfl
        exact ⟨lt_add_of_pos_left a hu_pos, add_tsub_cancel_right u a⟩
    simp [hu, hset]

theorem shiftMeasure_Ioc (μ : Measure ℝ≥0) (a b c : ℝ≥0) :
    shiftMeasure μ a (Set.Ioc b c) = μ (Set.Ioc (b + a) (c + a)) := by
  rw [shiftMeasure_apply μ a measurableSet_Ioc]
  have hset : Set.Ioi a ∩ (fun x : ℝ≥0 ↦ x - a) ⁻¹' Set.Ioc b c = Set.Ioc (b + a) (c + a) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage, Set.mem_Ioc]
    constructor
    · rintro ⟨_, hbx, hxc⟩
      exact ⟨lt_tsub_iff_right.mp hbx, tsub_le_iff_right.mp hxc⟩
    · rintro ⟨hba, hca⟩
      exact ⟨lt_of_le_of_lt le_add_self hba,
        lt_tsub_iff_right.mpr hba, tsub_le_iff_right.mpr hca⟩
  rw [hset]

theorem isSimpleDisjointConfig_shiftMeasure {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) (a : ℝ≥0) :
    IsSimpleDisjointConfig (shiftMeasure μ₁ a) (shiftMeasure μ₂ a) := by
  rcases hcfg with ⟨hlf₁, hlf₂, hint₁, hint₂, _, _, hs₁, hs₂, hdisj⟩
  have hlf_shift (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] :
      IsLocallyFiniteMeasure (shiftMeasure μ a) := by
    refine ⟨fun x ↦ ⟨Set.Iic (x + 1), Iic_mem_nhds (lt_add_one x), ?_⟩⟩
    have hsub : Set.Iic (x + 1) ⊆ Set.Ioc 0 (x + 1) ∪ {0} := fun y hy ↦ by
      rcases eq_or_ne y 0 with rfl | hy0
      · exact Or.inr rfl
      · exact Or.inl ⟨pos_iff_ne_zero.mpr hy0, hy⟩
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [measure_union (by simp) (measurableSet_singleton 0), shiftMeasure_singleton]
    simp only [↓reduceIte, add_zero, shiftMeasure_Ioc μ a 0 (x + 1), zero_add]
    exact lt_of_le_of_lt (measure_mono Set.Ioc_subset_Iic_self) measure_Iic_lt_top
  have hint_shift (μ : Measure ℝ≥0) (hint : μ.IsIntegerValued) :
      (shiftMeasure μ a).IsIntegerValued := by
    rw [Measure.isIntegerValued_def]
    intro A hA hfin
    rw [shiftMeasure_apply μ a hA] at hfin ⊢
    exact hint.exists_eq_natCast (measurableSet_Ioi.inter ((measurable_id.sub_const a) hA)) hfin
  refine ⟨hlf_shift μ₁, hlf_shift μ₂, hint_shift μ₁ hint₁, hint_shift μ₂ hint₂,
    by simp [shiftMeasure_singleton], by simp [shiftMeasure_singleton],
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [shiftMeasure_singleton]; split_ifs <;> simp [hs₁]
  · rw [shiftMeasure_singleton]; split_ifs <;> simp [hs₂]
  · simp only [shiftMeasure_singleton]
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      exact hdisj (x + a)

/-- Shifting a homogeneous Poisson random measure on `ℝ≥0` by deterministic time `a` preserves
the homogeneous Poisson random measure law with the same intensity. -/
theorem isPoissonRandomMeasure_shiftMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} {r : ℝ≥0}
    (hM : IsPoissonRandomMeasure P M ((r : ℝ≥0∞) • nnvolume)) (a : ℝ≥0) :
    IsPoissonRandomMeasure P (fun ω ↦ shiftMeasure (M ω) a) ((r : ℝ≥0∞) • nnvolume) := by
  have hsub : Measurable (fun x : ℝ≥0 ↦ x - a) := measurable_id.sub_const a
  have h1 := (hM.restrict (s := Set.Ioi a) measurableSet_Ioi).map hsub
  have hint_eq : (((r : ℝ≥0∞) • nnvolume).restrict (Set.Ioi a)).map (fun x : ℝ≥0 ↦ x - a) =
      (r : ℝ≥0∞) • nnvolume := by
    have hval (x y : ℝ≥0) :
        (((r : ℝ≥0∞) • nnvolume).restrict (Set.Ioi a)).map (fun z : ℝ≥0 ↦ z - a) (Set.Ico x y) =
          ((r : ℝ≥0∞) • nnvolume) (Set.Ico x y) := by
      rw [Measure.map_apply hsub measurableSet_Ico,
        Measure.restrict_apply (hsub measurableSet_Ico)]
      by_cases hx : x = 0
      · subst hx
        have hset : (fun z : ℝ≥0 ↦ z - a) ⁻¹' Set.Ico 0 y ∩ Set.Ioi a = Set.Ioo a (y + a) := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, zero_le, true_and,
            Set.mem_Ioi, Set.mem_Ioo]
          constructor
          · rintro ⟨hzy, haz⟩
            refine ⟨haz, ?_⟩
            rw [← NNReal.coe_lt_coe, NNReal.coe_add]
            rw [← NNReal.coe_lt_coe, NNReal.coe_sub haz.le] at hzy
            linarith
          · rintro ⟨haz, hza⟩
            refine ⟨?_, haz⟩
            rw [← NNReal.coe_lt_coe, NNReal.coe_sub haz.le]
            rw [← NNReal.coe_lt_coe, NNReal.coe_add] at hza
            linarith
        rw [hset, smul_apply, smul_eq_mul, nnvolume_Ioo, add_tsub_cancel_right,
          smul_apply, smul_eq_mul, nnvolume_Ico, tsub_zero]
      · have hx_pos : 0 < x := pos_iff_ne_zero.mpr hx
        have hset : (fun z : ℝ≥0 ↦ z - a) ⁻¹' Set.Ico x y ∩ Set.Ioi a =
            Set.Ico (x + a) (y + a) := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, Set.mem_Ioi]
          constructor
          · rintro ⟨⟨hxz, hzy⟩, haz⟩
            have hsub_coe : ((z - a : ℝ≥0) : ℝ) = (z : ℝ) - a := NNReal.coe_sub haz.le
            rw [← NNReal.coe_le_coe, hsub_coe] at hxz
            rw [← NNReal.coe_lt_coe, hsub_coe] at hzy
            exact ⟨by rw [← NNReal.coe_le_coe, NNReal.coe_add]; linarith,
              by rw [← NNReal.coe_lt_coe, NNReal.coe_add]; linarith⟩
          · rintro ⟨hxz, hzy⟩
            have haz : a < z := lt_of_lt_of_le (lt_add_of_pos_left a hx_pos) hxz
            have hsub_coe : ((z - a : ℝ≥0) : ℝ) = (z : ℝ) - a := NNReal.coe_sub haz.le
            rw [← NNReal.coe_le_coe, NNReal.coe_add] at hxz
            rw [← NNReal.coe_lt_coe, NNReal.coe_add] at hzy
            exact ⟨⟨by rw [← NNReal.coe_le_coe, hsub_coe]; linarith,
              by rw [← NNReal.coe_lt_coe, hsub_coe]; linarith⟩, haz⟩
        rw [hset, smul_apply, smul_eq_mul, nnvolume_Ico, add_tsub_add_eq_tsub_right,
          smul_apply, smul_eq_mul, nnvolume_Ico]
    refine Measure.ext_of_Ico' _ _ (fun x y _ ↦ ?_) (fun x y _ ↦ hval x y)
    rw [hval x y, smul_apply, smul_eq_mul, nnvolume_Ico, ← ENNReal.coe_mul]
    exact ENNReal.coe_ne_top
  simpa only [shiftMeasure, hint_eq] using h1

private theorem measurable_restrict_nnreal {s : Set ℝ≥0} (hs : MeasurableSet s) :
    Measurable (fun μ : Measure ℝ≥0 ↦ μ.restrict s) := by
  refine Measure.measurable_measure.mpr fun A hA ↦ ?_
  simpa only [Measure.restrict_apply hA] using Measure.measurable_coe (hA.inter hs)

/-- Pre-`a` restrictions and post-`a` shifted measures of independent Poisson random measures are
independent. -/
theorem indepFun_restrict_Ioc_shiftMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₁ M₂ : Ω → Measure ℝ≥0} {lam₁ lam₂ : ℝ≥0}
    (hM₁ : IsPoissonRandomMeasure P M₁ ((lam₁ : ℝ≥0∞) • nnvolume))
    (hM₂ : IsPoissonRandomMeasure P M₂ ((lam₂ : ℝ≥0∞) • nnvolume))
    (hind : IndepFun M₁ M₂ P) (a : ℝ≥0) :
    IndepFun
      (fun ω ↦ ((M₁ ω).restrict (Set.Ioc 0 a), (M₂ ω).restrict (Set.Ioc 0 a)))
      (fun ω ↦ (shiftMeasure (M₁ ω) a, shiftMeasure (M₂ ω) a)) P := by
  have := hM₁.isProbabilityMeasure
  let R₁ : Ω → Measure ℝ≥0 := fun ω ↦ (M₁ ω).restrict (Set.Ioc 0 a)
  let S₁ : Ω → Measure ℝ≥0 := fun ω ↦ (M₁ ω).restrict (Set.Ioi a)
  let R₂ : Ω → Measure ℝ≥0 := fun ω ↦ (M₂ ω).restrict (Set.Ioc 0 a)
  let S₂ : Ω → Measure ℝ≥0 := fun ω ↦ (M₂ ω).restrict (Set.Ioi a)
  have hR₁ : Measurable R₁ := (measurable_restrict_nnreal measurableSet_Ioc).comp hM₁.measurable
  have hS₁ : Measurable S₁ := (measurable_restrict_nnreal measurableSet_Ioi).comp hM₁.measurable
  have hR₂ : Measurable R₂ := (measurable_restrict_nnreal measurableSet_Ioc).comp hM₂.measurable
  have hS₂ : Measurable S₂ := (measurable_restrict_nnreal measurableSet_Ioi).comp hM₂.measurable
  have hind₁ : IndepFun R₁ S₁ P := hM₁.indepFun_restrict (s := Set.Ioc 0 a) (t := Set.Ioi a)
    measurableSet_Ioc measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)
  have hind₂ : IndepFun R₂ S₂ P := hM₂.indepFun_restrict (s := Set.Ioc 0 a) (t := Set.Ioi a)
    measurableSet_Ioc measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)
  have hindR : IndepFun R₁ R₂ P :=
    hind.comp (measurable_restrict_nnreal measurableSet_Ioc)
      (measurable_restrict_nnreal measurableSet_Ioc)
  have hindS : IndepFun S₁ S₂ P :=
    hind.comp (measurable_restrict_nnreal measurableSet_Ioi)
      (measurable_restrict_nnreal measurableSet_Ioi)
  have hind12 : IndepFun (fun ω ↦ (R₁ ω, S₁ ω)) (fun ω ↦ (R₂ ω, S₂ ω)) P :=
    hind.comp
      ((measurable_restrict_nnreal measurableSet_Ioc).prodMk
        (measurable_restrict_nnreal measurableSet_Ioi))
      ((measurable_restrict_nnreal measurableSet_Ioc).prodMk
        (measurable_restrict_nnreal measurableSet_Ioi))
  let swapMid : (Measure ℝ≥0 × Measure ℝ≥0) × (Measure ℝ≥0 × Measure ℝ≥0) ≃ᵐ
      (Measure ℝ≥0 × Measure ℝ≥0) × (Measure ℝ≥0 × Measure ℝ≥0) :=
    { toEquiv :=
        { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
          invFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
      measurable_toFun :=
        (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
          (measurable_fst.snd.prodMk measurable_snd.snd)
      measurable_invFun :=
        (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
          (measurable_fst.snd.prodMk measurable_snd.snd) }
  have hindRS : IndepFun (fun ω ↦ (R₁ ω, R₂ ω)) (fun ω ↦ (S₁ ω, S₂ ω)) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hR₁.prodMk hR₂).aemeasurable
      (hS₁.prodMk hS₂).aemeasurable]
    have hmap_swap : P.map (fun ω ↦ ((R₁ ω, R₂ ω), (S₁ ω, S₂ ω))) =
        (P.map (fun ω ↦ ((R₁ ω, S₁ ω), (R₂ ω, S₂ ω)))).map swapMid := by
      rw [Measure.map_map swapMid.measurable
        ((hR₁.prodMk hS₁).prodMk (hR₂.prodMk hS₂))]
      rfl
    have hlaw12 : P.map (fun ω ↦ ((R₁ ω, S₁ ω), (R₂ ω, S₂ ω))) =
        ((P.map R₁).prod (P.map S₁)).prod ((P.map R₂).prod (P.map S₂)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (hR₁.prodMk hS₁).aemeasurable
        (hR₂.prodMk hS₂).aemeasurable).mp hind12,
        (indepFun_iff_map_prod_eq_prod_map_map hR₁.aemeasurable hS₁.aemeasurable).mp hind₁,
        (indepFun_iff_map_prod_eq_prod_map_map hR₂.aemeasurable hS₂.aemeasurable).mp hind₂]
    have hlawR : P.map (fun ω ↦ (R₁ ω, R₂ ω)) = (P.map R₁).prod (P.map R₂) :=
      (indepFun_iff_map_prod_eq_prod_map_map hR₁.aemeasurable hR₂.aemeasurable).mp hindR
    have hlawS : P.map (fun ω ↦ (S₁ ω, S₂ ω)) = (P.map S₁).prod (P.map S₂) :=
      (indepFun_iff_map_prod_eq_prod_map_map hS₁.aemeasurable hS₂.aemeasurable).mp hindS
    rw [hmap_swap, hlaw12, hlawR, hlawS]
    set μ₁ := P.map R₁
    set ν₁ := P.map S₁
    set μ₂ := P.map R₂
    set ν₂ := P.map S₂
    let P₁ := ((μ₁.prod ν₁).prod (μ₂.prod ν₂)).map swapMid
    let P₂ := (μ₁.prod μ₂).prod (ν₁.prod ν₂)
    have hrect (A₁ A₂ B₁ B₂ : Set (Measure ℝ≥0))
        (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
        (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
        P₁ ((A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂)) = P₂ ((A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂)) := by
      have hpre : swapMid ⁻¹' ((A₁ ×ˢ A₂) ×ˢ (B₁ ×ˢ B₂)) = (A₁ ×ˢ B₁) ×ˢ (A₂ ×ˢ B₂) := by
        ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
        simp only [Set.mem_preimage, Set.mem_prod, swapMid]
        tauto
      rw [Measure.map_apply swapMid.measurable ((hA₁.prod hA₂).prod (hB₁.prod hB₂)), hpre,
        Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
        Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
      exact mul_mul_mul_comm (μ₁ A₁) (ν₁ B₁) (μ₂ A₂) (ν₂ B₂)
    have hstrip (A₁ A₂ : Set (Measure ℝ≥0))
        (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
        {B : Set (Measure ℝ≥0 × Measure ℝ≥0)} (hB : MeasurableSet B) :
        P₁ ((A₁ ×ˢ A₂) ×ˢ B) = P₂ ((A₁ ×ˢ A₂) ×ˢ B) := by
      let Q₁ : Measure (Measure ℝ≥0 × Measure ℝ≥0) :=
        (P₁.restrict ((A₁ ×ˢ A₂) ×ˢ Set.univ)).map Prod.snd
      let Q₂ : Measure (Measure ℝ≥0 × Measure ℝ≥0) :=
        (P₂.restrict ((A₁ ×ˢ A₂) ×ˢ Set.univ)).map Prod.snd
      have hQ₁ (C : Set (Measure ℝ≥0 × Measure ℝ≥0)) (hC : MeasurableSet C) :
          Q₁ C = P₁ ((A₁ ×ˢ A₂) ×ˢ C) := by
        rw [Measure.map_apply measurable_snd hC, Measure.restrict_apply (measurable_snd hC)]
        have hinter : Prod.snd ⁻¹' C ∩ (A₁ ×ˢ A₂) ×ˢ Set.univ = (A₁ ×ˢ A₂) ×ˢ C := by
          ext ⟨x, y⟩
          simp [and_comm]
        rw [hinter]
      have hQ₂ (C : Set (Measure ℝ≥0 × Measure ℝ≥0)) (hC : MeasurableSet C) :
          Q₂ C = P₂ ((A₁ ×ˢ A₂) ×ˢ C) := by
        rw [Measure.map_apply measurable_snd hC, Measure.restrict_apply (measurable_snd hC)]
        have hinter : Prod.snd ⁻¹' C ∩ (A₁ ×ˢ A₂) ×ˢ Set.univ = (A₁ ×ˢ A₂) ×ˢ C := by
          ext ⟨x, y⟩
          simp [and_comm]
        rw [hinter]
      have hQeq : Q₁ = Q₂ := by
        refine Measure.ext_prod fun {B₁ B₂} hB₁ hB₂ ↦ ?_
        rw [hQ₁ _ (hB₁.prod hB₂), hQ₂ _ (hB₁.prod hB₂)]
        exact hrect A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂
      rw [← hQ₁ B hB, ← hQ₂ B hB, hQeq]
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    let L₁ : Measure (Measure ℝ≥0 × Measure ℝ≥0) :=
      (P₁.restrict (Set.univ ×ˢ B)).map Prod.fst
    let L₂ : Measure (Measure ℝ≥0 × Measure ℝ≥0) :=
      (P₂.restrict (Set.univ ×ˢ B)).map Prod.fst
    have hL₁ (C : Set (Measure ℝ≥0 × Measure ℝ≥0)) (hC : MeasurableSet C) :
        L₁ C = P₁ (C ×ˢ B) := by
      rw [Measure.map_apply measurable_fst hC, Measure.restrict_apply (measurable_fst hC)]
      have hinter : Prod.fst ⁻¹' C ∩ Set.univ ×ˢ B = C ×ˢ B := by
        ext ⟨x, y⟩
        simp
      rw [hinter]
    have hL₂ (C : Set (Measure ℝ≥0 × Measure ℝ≥0)) (hC : MeasurableSet C) :
        L₂ C = P₂ (C ×ˢ B) := by
      rw [Measure.map_apply measurable_fst hC, Measure.restrict_apply (measurable_fst hC)]
      have hinter : Prod.fst ⁻¹' C ∩ Set.univ ×ˢ B = C ×ˢ B := by
        ext ⟨x, y⟩
        simp
      rw [hinter]
    have hLeq : L₁ = L₂ := by
      refine Measure.ext_prod fun {A₁ A₂} hA₁ hA₂ ↦ ?_
      rw [hL₁ _ (hA₁.prod hA₂), hL₂ _ (hA₁.prod hA₂)]
      exact hstrip A₁ A₂ hA₁ hA₂ hB
    rw [← hL₁ A hA, ← hL₂ A hA, hLeq]
  have hsub : Measurable (fun x : ℝ≥0 ↦ x - a) := measurable_id.sub_const a
  let f : Measure ℝ≥0 × Measure ℝ≥0 → Measure ℝ≥0 × Measure ℝ≥0 :=
    fun p ↦ (p.1.map (fun x : ℝ≥0 ↦ x - a), p.2.map (fun x : ℝ≥0 ↦ x - a))
  have hf : Measurable f :=
    ((Measure.measurable_map _ hsub).comp measurable_fst).prodMk
      ((Measure.measurable_map _ hsub).comp measurable_snd)
  exact hindRS.comp measurable_id hf

/-- Chronological arrival events on `(0, T]` split cleanly at any intermediate time `a ≤ T`. -/
theorem arrivalEvents_split {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {a T : ℝ≥0} (haT : a ≤ T) :
    arrivalEvents μ₁ μ₂ T =
      arrivalEvents μ₁ μ₂ a ++
        (arrivalEvents (shiftMeasure μ₁ a) (shiftMeasure μ₂ a) (T - a)).map
          (fun ev ↦ (ev.1 + a, ev.2)) := by
  have hcfg_s := isSimpleDisjointConfig_shiftMeasure hcfg a
  have hp1 := pairwise_lt_arrivalEvents hcfg T
  have hp2a := pairwise_lt_arrivalEvents hcfg a
  have hp2b : ((arrivalEvents (shiftMeasure μ₁ a) (shiftMeasure μ₂ a) (T - a)).map
      (fun ev ↦ (ev.1 + a, ev.2))).Pairwise (fun x y ↦ x.1 < y.1) := by
    rw [List.pairwise_map]
    refine (pairwise_lt_arrivalEvents hcfg_s (T - a)).imp ?_
    intro x y h
    exact add_lt_add_left h a
  have hp2 : (arrivalEvents μ₁ μ₂ a ++
      (arrivalEvents (shiftMeasure μ₁ a) (shiftMeasure μ₂ a) (T - a)).map
        (fun ev ↦ (ev.1 + a, ev.2))).Pairwise (fun x y ↦ x.1 < y.1) := by
    rw [List.pairwise_append]
    refine ⟨hp2a, hp2b, fun x hx y hy ↦ ?_⟩
    rw [mem_arrivalEvents_iff hcfg] at hx
    simp only [List.mem_map, mem_arrivalEvents_iff hcfg_s] at hy
    obtain ⟨z, ⟨⟨hz0, _⟩, _⟩, rfl⟩ := hy
    exact hx.1.2.trans_lt (lt_add_of_pos_left a hz0)
  have hnd1 : (arrivalEvents μ₁ μ₂ T).Nodup :=
    hp1.imp fun h ↦ Prod.ext_iff.not.mpr (not_and.mpr fun h1 _ ↦ h.ne h1)
  have hnd2 : (arrivalEvents μ₁ μ₂ a ++
      (arrivalEvents (shiftMeasure μ₁ a) (shiftMeasure μ₂ a) (T - a)).map
        (fun ev ↦ (ev.1 + a, ev.2))).Nodup :=
    hp2.imp fun h ↦ Prod.ext_iff.not.mpr (not_and.mpr fun h1 _ ↦ h.ne h1)
  have hperm : List.Perm (arrivalEvents μ₁ μ₂ T)
      (arrivalEvents μ₁ μ₂ a ++
        (arrivalEvents (shiftMeasure μ₁ a) (shiftMeasure μ₂ a) (T - a)).map
          (fun ev ↦ (ev.1 + a, ev.2))) := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    rintro ⟨u, b⟩
    simp only [List.mem_append, List.mem_map, mem_arrivalEvents_iff hcfg,
      mem_arrivalEvents_iff hcfg_s]
    constructor
    · rintro ⟨⟨hu0, huT⟩, hb⟩
      rcases le_or_gt u a with hua | hau
      · exact Or.inl ⟨⟨hu0, hua⟩, hb⟩
      · refine Or.inr ⟨(u - a, b), ⟨⟨tsub_pos_of_lt hau, tsub_le_tsub_right huT a⟩, ?_⟩,
          Prod.ext (tsub_add_cancel_of_le hau.le) rfl⟩
        have hne : u - a ≠ 0 := (tsub_pos_of_lt hau).ne'
        rcases b with _ | _
        · simp only [Bool.cond_false, shiftMeasure_singleton, hne, ↓reduceIte,
            tsub_add_cancel_of_le hau.le] at hb ⊢
          exact hb
        · simp only [Bool.cond_true, shiftMeasure_singleton, hne, ↓reduceIte,
            tsub_add_cancel_of_le hau.le] at hb ⊢
          exact hb
    · rintro (⟨⟨hu0, hua⟩, hb⟩ | ⟨⟨v, b'⟩, ⟨⟨hv0, hvT⟩, hb⟩, heq⟩)
      · exact ⟨⟨hu0, hua.trans haT⟩, hb⟩
      · cases heq
        refine ⟨⟨lt_of_le_of_lt a.coe_nonneg (lt_add_of_pos_left a hv0),
          (add_le_add_left hvT a).trans_eq (tsub_add_cancel_of_le haT)⟩, ?_⟩
        rcases b' with _ | _
        · simp only [Bool.cond_false, shiftMeasure_singleton, hv0.ne', ↓reduceIte] at hb ⊢
          exact hb
        · simp only [Bool.cond_true, shiftMeasure_singleton, hv0.ne', ↓reduceIte] at hb ⊢
          exact hb
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ False.elim (lt_asymm h1 h2)) hp1 hp2

/-- Time-rescaled counting measure pushing `μ` forward along `u ↦ β * u`. -/
noncomputable def scaleMeasure (μ : Measure ℝ≥0) (β : ℝ≥0) : Measure ℝ≥0 :=
  μ.map (fun u : ℝ≥0 ↦ β * u)

theorem isPoissonRandomMeasure_scaleMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} {r β : ℝ≥0} (hβ : 0 < β)
    (hM : IsPoissonRandomMeasure P M ((r : ℝ≥0∞) • nnvolume)) :
    IsPoissonRandomMeasure P (fun ω ↦ scaleMeasure (M ω) β)
      (((r / β : ℝ≥0) : ℝ≥0∞) • nnvolume) := by
  have hmul : Measurable (fun u : ℝ≥0 ↦ β * u) := measurable_const.mul measurable_id
  have hmap := hM.map hmul
  have hint_eq : ((r : ℝ≥0∞) • nnvolume).map (fun u : ℝ≥0 ↦ β * u) =
      ((r / β : ℝ≥0) : ℝ≥0∞) • nnvolume := by
    have hval (a b : ℝ≥0) (hab : a ≤ b) :
        (((r : ℝ≥0∞) • nnvolume).map (fun u : ℝ≥0 ↦ β * u)) (Set.Ico a b) =
          (((r / β : ℝ≥0) : ℝ≥0∞) • nnvolume) (Set.Ico a b) := by
      rw [Measure.map_apply hmul measurableSet_Ico]
      have hpre : (fun u : ℝ≥0 ↦ β * u) ⁻¹' Set.Ico a b = Set.Ico (a / β) (b / β) := by
        ext u
        simp only [Set.mem_preimage, Set.mem_Ico]
        exact and_congr (by rw [mul_comm β u, div_le_iff₀ hβ])
          (by rw [mul_comm β u, lt_div_iff₀ hβ])
      rw [hpre, smul_apply, smul_eq_mul, nnvolume_Ico, smul_apply, smul_eq_mul, nnvolume_Ico,
        ← ENNReal.coe_mul, ← ENNReal.coe_mul]
      congr 1
      rw [← NNReal.coe_inj]
      have hab' : a / β ≤ b / β := div_le_div_of_nonneg_right hab hβ.le
      rw [NNReal.coe_mul, NNReal.coe_sub hab', NNReal.coe_mul, NNReal.coe_sub hab]
      push_cast
      field_simp [hβ.ne']
    refine Measure.ext_of_Ico' _ _ (fun a b hab ↦ ?_) (fun a b hab ↦ hval a b hab.le)
    rw [hval a b hab.le, smul_apply, smul_eq_mul, nnvolume_Ico, ← ENNReal.coe_mul]
    exact ENNReal.coe_ne_top
  simpa only [scaleMeasure, hint_eq] using hmap

theorem isSimpleDisjointConfig_scaleMeasure {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {β : ℝ≥0} (hβ : 0 < β) :
    IsSimpleDisjointConfig (scaleMeasure μ₁ β) (scaleMeasure μ₂ β) := by
  rcases hcfg with ⟨hlf₁, hlf₂, hint₁, hint₂, h0₁, h0₂, hs₁, hs₂, hdisj⟩
  have hmul : Measurable (fun u : ℝ≥0 ↦ β * u) := measurable_const.mul measurable_id
  have hpre_sing (x : ℝ≥0) : (fun u : ℝ≥0 ↦ β * u) ⁻¹' {x} = {x / β} := by
    ext u
    simp [mul_comm β u, eq_div_iff hβ.ne']
  have hscale_sing (μ : Measure ℝ≥0) (x : ℝ≥0) : scaleMeasure μ β {x} = μ {x / β} := by
    rw [scaleMeasure, Measure.map_apply hmul (measurableSet_singleton x), hpre_sing]
  have hlf_scale (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] :
      IsLocallyFiniteMeasure (scaleMeasure μ β) := by
    refine ⟨fun x ↦ ⟨Set.Iic (x + 1), Iic_mem_nhds (lt_add_one x), ?_⟩⟩
    rw [scaleMeasure, Measure.map_apply hmul measurableSet_Iic]
    have hpre : (fun u : ℝ≥0 ↦ β * u) ⁻¹' Set.Iic (x + 1) = Set.Iic ((x + 1) / β) := by
      ext u
      simp [mul_comm β u, le_div_iff₀ hβ]
    rw [hpre]
    exact measure_Iic_lt_top
  have hint_scale (μ : Measure ℝ≥0) (hint : μ.IsIntegerValued) :
      (scaleMeasure μ β).IsIntegerValued := by
    rw [Measure.isIntegerValued_def]
    intro A hA hfin
    rw [scaleMeasure, Measure.map_apply hmul hA] at hfin ⊢
    exact hint.exists_eq_natCast (hmul hA) hfin
  refine ⟨hlf_scale μ₁, hlf_scale μ₂, hint_scale μ₁ hint₁, hint_scale μ₂ hint₂,
    by simp [hscale_sing, h0₁], by simp [hscale_sing, h0₂],
    fun x ↦ by simpa [hscale_sing] using hs₁ (x / β),
    fun x ↦ by simpa [hscale_sing] using hs₂ (x / β),
    fun x ↦ by simpa [hscale_sing] using hdisj (x / β)⟩

theorem arrivalCount_scaleMeasure (μ : Measure ℝ≥0) {β : ℝ≥0} (hβ : 0 < β) (u : ℝ≥0) :
    arrivalCount (scaleMeasure μ β) (β * u) = arrivalCount μ u := by
  have hmul : Measurable (fun x : ℝ≥0 ↦ β * x) := measurable_const.mul measurable_id
  rw [arrivalCount, arrivalCount, scaleMeasure, Measure.map_apply hmul measurableSet_Ioc]
  have hpre : (fun x : ℝ≥0 ↦ β * x) ⁻¹' Set.Ioc 0 (β * u) = Set.Ioc 0 u := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc]
    exact and_congr (mul_pos_iff_of_pos_left hβ) (mul_le_mul_iff_right₀ hβ)
  rw [hpre]

theorem arrivalEvents_scale {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {β : ℝ≥0} (hβ : 0 < β) (T : ℝ≥0) :
    arrivalEvents (scaleMeasure μ₁ β) (scaleMeasure μ₂ β) (β * T) =
      (arrivalEvents μ₁ μ₂ T).map (fun ev ↦ (β * ev.1, ev.2)) := by
  have hcfg_s := isSimpleDisjointConfig_scaleMeasure hcfg hβ
  have hmul : Measurable (fun u : ℝ≥0 ↦ β * u) := measurable_const.mul measurable_id
  have hp1 := pairwise_lt_arrivalEvents hcfg_s (β * T)
  have hp2 : ((arrivalEvents μ₁ μ₂ T).map (fun ev ↦ (β * ev.1, ev.2))).Pairwise
      (fun a b ↦ a.1 < b.1) := by
    rw [List.pairwise_map]
    refine (pairwise_lt_arrivalEvents hcfg T).imp ?_
    intro x y h
    exact mul_lt_mul_of_pos_left h hβ
  have hnd1 : (arrivalEvents (scaleMeasure μ₁ β) (scaleMeasure μ₂ β) (β * T)).Nodup :=
    hp1.imp fun h ↦ Prod.ext_iff.not.mpr (not_and.mpr fun h1 _ ↦ h.ne h1)
  have hnd2 : ((arrivalEvents μ₁ μ₂ T).map (fun ev ↦ (β * ev.1, ev.2))).Nodup :=
    hp2.imp fun h ↦ Prod.ext_iff.not.mpr (not_and.mpr fun h1 _ ↦ h.ne h1)
  have hperm : List.Perm
      (arrivalEvents (scaleMeasure μ₁ β) (scaleMeasure μ₂ β) (β * T))
      ((arrivalEvents μ₁ μ₂ T).map (fun ev ↦ (β * ev.1, ev.2))) := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    rintro ⟨v, b⟩
    simp only [List.mem_map]
    rw [mem_arrivalEvents_iff hcfg_s]
    simp_rw [mem_arrivalEvents_iff hcfg]
    have hpre (x : ℝ≥0) : (fun u : ℝ≥0 ↦ β * u) ⁻¹' {x} = {x / β} := by
      ext u
      simp [mul_comm β u, eq_div_iff hβ.ne']
    constructor
    · rintro ⟨⟨hv0, hvT⟩, hb⟩
      refine ⟨(v / β, b), ⟨⟨div_pos hv0 hβ, (div_le_iff₀ hβ).mpr (by simpa [mul_comm] using hvT)⟩,
        ?_⟩, Prod.ext (mul_div_cancel₀ v hβ.ne') rfl⟩
      rcases b with _ | _
      · simp only [Bool.cond_false] at hb ⊢
        rw [scaleMeasure, Measure.map_apply hmul (measurableSet_singleton v), hpre v] at hb
        exact hb
      · simp only [Bool.cond_true] at hb ⊢
        rw [scaleMeasure, Measure.map_apply hmul (measurableSet_singleton v), hpre v] at hb
        exact hb
    · rintro ⟨⟨u, b'⟩, ⟨⟨hu0, huT⟩, hb⟩, heq⟩
      cases heq
      refine ⟨⟨mul_pos hβ hu0, (mul_le_mul_iff_right₀ hβ).mpr huT⟩, ?_⟩
      rcases b' with _ | _
      · simp only [Bool.cond_false] at hb ⊢
        rw [scaleMeasure, Measure.map_apply hmul (measurableSet_singleton (β * u)),
          hpre (β * u), mul_div_cancel_left₀ u hβ.ne']
        exact hb
      · simp only [Bool.cond_true] at hb ⊢
        rw [scaleMeasure, Measure.map_apply hmul (measurableSet_singleton (β * u)),
          hpre (β * u), mul_div_cancel_left₀ u hβ.ne']
        exact hb
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ False.elim (lt_asymm h1 h2)) hp1 hp2

/-- Valid threshold ordering for `K` customer classes with arrival rates `lam : Fin K → ℝ` and
thresholds `β : Fin (K - 1) → ℝ`: for each `j` (`0 ≤ j < K - 1`),
`∑_{i ≤ j} λ_i < β_j < ∑_{i ≤ j + 1} λ_i`. -/
def IsValidMultiClassThresholds (K : ℕ) (lam : Fin K → ℝ) (β : Fin (K - 1) → ℝ) : Prop :=
  ∀ j : Fin (K - 1),
    (∑ i : Fin K, if (i : ℕ) ≤ (j : ℕ) then lam i else 0) < β j ∧
      β j < ∑ i : Fin K, if (i : ℕ) ≤ (j : ℕ) + 1 then lam i else 0

/-- Unfolding equivalence for `IsValidMultiClassThresholds`. -/
@[simp, grind =]
theorem isValidMultiClassThresholds_iff (K : ℕ) (lam : Fin K → ℝ) (β : Fin (K - 1) → ℝ) :
    IsValidMultiClassThresholds K lam β ↔
      ∀ j : Fin (K - 1),
        (∑ i : Fin K, if (i : ℕ) ≤ (j : ℕ) then lam i else 0) < β j ∧
          β j < ∑ i : Fin K, if (i : ℕ) ≤ (j : ℕ) + 1 then lam i else 0 :=
  Iff.rfl

end Papers.arxiv_2403_11443

