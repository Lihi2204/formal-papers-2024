module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto M. Campos, "First order of the
   renewal covering of the natural numbers", arXiv:2405.05793 (v1),
   https://arxiv.org/abs/2405.05793. Original paper copyright (c) 2024 Alberto M. Campos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2405_05793.Model

/-!
# Bernoulli Sieve Construction and History Filtration Conditioning

This module verifies that the informal Bernoulli-sieve construction in `arXiv:2405.05793v1`
yields the shifted geometric step law $\mathrm{Geo}(\lambda_n)$, and develops the countable-fiber
conditioning API with respect to the history filtration $\mathcal{F}_m = \sigma(P_1, \dots,
P_{m+1})$ for `lintegral`, Bochner `integral`, and conditional expectation `μ[· | ℱ_{n-1}]`.

## Main declarations

* `sieveStepMeasure`, `sieveMeasure`, `sieveWaitingTime`,
  `sieveWaitingTime_hasLaw_shiftedGeometricMeasure`: Bernoulli sieve model for the random
  multiples $\mathcal{M}_1, \dots, \mathcal{M}_n$ and proof that the waiting time to the first
  uncovered integer follows `shiftedGeometricMeasure (lamPrefix n a)`.
* `prefixFiltration`, `prefixFiltration_apply`, `measurable_prefixFiltration_prefix`,
  `stronglyMeasurable_prefixFiltration_prefix`: history filtration
  $\mathcal{F}_m = \sigma(P_1, \dots, P_{m+1})$ and measurability of prefix functions.
* `lintegral_prefix_gap_eq`, `integral_prefix_gap_eq`, `condExp_prefix_gap_ae_eq`:
  countable-fiber conditioning formulas for step observables of $(P_1, \dots, P_n, P_{n+1} - P_n)$.

## Source correspondence

* `arXiv:2405.05793v1`, `\label{sec:Intro}` (`main.tex`, lines 88–101): `sieveStepMeasure`,
  `sieveMeasure`, `sieveWaitingTime`, and `sieveWaitingTime_hasLaw_shiftedGeometricMeasure`.
* `arXiv:2405.05793v1`, `\label{sec:Intro}` (`main.tex`, lines 107–118): `prefixFiltration`,
  `lintegral_prefix_gap_eq`,
  `integral_prefix_gap_eq`, and `condExp_prefix_gap_ae_eq`.

## Formalization Notes

* In `main.tex`, line 101 writes $\prod_{k=1}^j (1 - 1/P_j)$ for the step parameter of
  $P_j - P_{j-1}$ in place of $\prod_{k=1}^{j-1} (1 - 1/P_k)$;
  `sieveWaitingTime_hasLaw_shiftedGeometricMeasure` proves the exact conditional parameter
  `lamPrefix n a = \prod_{k=1}^n (1 - 1/a_k)` for $P_{n+1} - P_n$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2405_05793

/-! ### 1. Bernoulli Sieve Construction Verification -/

section BernoulliSieve

/-- Single-step Bernoulli sieve measure at a candidate integer `k > a_n`: for each generator
`i : Fin n`, `v i = true` marks a random multiple of `a_{i+1}` with probability `1 / a_{i+1}`,
and `v i = false` leaves the point unmarked by `a_{i+1}` with probability `1 - 1 / a_{i+1}`. -/
noncomputable def sieveStepMeasure (n : ℕ) (a : ℕ → ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun i : Fin n ↦ bernoulliMeasure false true (oneSubInvUnit (a (i.1 + 1)))

/-- Definitional unfolding of `sieveStepMeasure`. -/
theorem sieveStepMeasure_def (n : ℕ) (a : ℕ → ℕ) :
    sieveStepMeasure n a =
      Measure.pi fun i : Fin n ↦ bernoulliMeasure false true (oneSubInvUnit (a (i.1 + 1))) := by
  rfl

instance isProbabilityMeasure_sieveStepMeasure (n : ℕ) (a : ℕ → ℕ) :
    IsProbabilityMeasure (sieveStepMeasure n a) := by
  rw [sieveStepMeasure_def]
  infer_instance

/-- Infinite-horizon independent Bernoulli sieve measure across all candidate steps `k : ℕ`. -/
noncomputable def sieveMeasure (n : ℕ) (a : ℕ → ℕ) : Measure (ℕ → Fin n → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ sieveStepMeasure n a

/-- Definitional unfolding of `sieveMeasure`. -/
theorem sieveMeasure_def (n : ℕ) (a : ℕ → ℕ) :
    sieveMeasure n a = Measure.infinitePi fun _ : ℕ ↦ sieveStepMeasure n a := by
  rfl

instance isProbabilityMeasure_sieveMeasure (n : ℕ) (a : ℕ → ℕ) :
    IsProbabilityMeasure (sieveMeasure n a) := by
  rw [sieveMeasure_def]
  infer_instance

/-- Waiting time (shifted by `1`, i.e., in `{1, 2, …}`) until the first candidate step `k : ℕ`
not marked as a multiple by any previous generator (`∀ i, ξ k i = false`), returning `0` on the
null event that every candidate step is covered. -/
noncomputable def sieveWaitingTime (n : ℕ) (ξ : ℕ → Fin n → Bool) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, ∀ i : Fin n, ξ k i = false then Nat.find h + 1 else 0

private lemma sieveWaitingTime_eq_succ_iff {n : ℕ} {ξ : ℕ → Fin n → Bool} {m : ℕ} :
    sieveWaitingTime n ξ = m + 1 ↔
      (∀ k < m, ξ k ≠ fun _ ↦ false) ∧ (ξ m = fun _ ↦ false) := by
  rw [sieveWaitingTime]
  split_ifs with hex
  · constructor
    · intro h
      have hfind : Nat.find hex = m := Nat.succ.inj h
      have hspec : ξ m = fun _ ↦ false := funext (hfind ▸ Nat.find_spec hex)
      refine ⟨fun k hk heq ↦ ?_, hspec⟩
      exact Nat.find_min hex (hfind.symm ▸ hk) (fun i ↦ congrFun heq i)
    · rintro ⟨hprev, hm⟩
      have hle : Nat.find hex ≤ m := Nat.find_le (fun i ↦ congrFun hm i)
      have hge : m ≤ Nat.find hex := by
        by_contra hlt
        push Not at hlt
        exact hprev _ hlt (funext (Nat.find_spec hex))
      rw [le_antisymm hle hge]
  · constructor
    · intro h
      exact False.elim h
    · rintro ⟨_, hm⟩
      exact absurd ⟨m, fun i ↦ congrFun hm i⟩ hex

private lemma sieveWaitingTime_eq_zero_iff {n : ℕ} {ξ : ℕ → Fin n → Bool} :
    sieveWaitingTime n ξ = 0 ↔ ∀ k : ℕ, ξ k ≠ fun _ ↦ false := by
  rw [sieveWaitingTime]
  split_ifs with hex
  · constructor
    · intro h
      exact False.elim h
    · intro h
      obtain ⟨k, hk⟩ := hex
      exact absurd (funext hk) (h k)
  · constructor
    · intro _ k hk
      exact hex ⟨k, fun i ↦ congrFun hk i⟩
    · intro _
      rfl

private lemma sieveWaitingTime_preimage_succ (n m : ℕ) :
    sieveWaitingTime n ⁻¹' {m + 1} =
      ((Finset.range (m + 1) : Finset ℕ) : Set ℕ).pi
        (fun k ↦ if k < m then {v : Fin n → Bool | v ≠ fun _ ↦ false}
          else {fun _ : Fin n ↦ false}) := by
  ext ξ
  simp only [mem_preimage, mem_singleton_iff, sieveWaitingTime_eq_succ_iff, Set.mem_pi,
    Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨hprev, hm⟩ k hk
    split_ifs with hkm
    · exact hprev k hkm
    · have hkm_eq : k = m := by omega
      simpa [hkm_eq] using hm
  · intro h
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · have hk' := h k (by omega)
      rwa [ite_eq_left_iff.mpr (by intro hnot; exact absurd hk hnot)] at hk'
    · have hm' := h m (by omega)
      rwa [ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (lt_irrefl m))] at hm'

private lemma measurable_sieveWaitingTime (n : ℕ) : Measurable (sieveWaitingTime n) := by
  intro s _
  have hpre : sieveWaitingTime n ⁻¹' s = ⋃ j ∈ s, sieveWaitingTime n ⁻¹' {j} := by
    ext ξ; simp
  rw [hpre]
  refine MeasurableSet.biUnion s.to_countable fun j _ ↦ ?_
  rcases j with _ | m
  · have h0 : sieveWaitingTime n ⁻¹' {0} =
        ⋂ k : ℕ, (fun ξ : ℕ → Fin n → Bool ↦ ξ k) ⁻¹' {v | v ≠ fun _ ↦ false} := by
      ext ξ
      simp [sieveWaitingTime_eq_zero_iff]
    rw [h0]
    exact MeasurableSet.iInter fun k ↦ (measurable_pi_apply k) MeasurableSet.of_discrete
  · rw [sieveWaitingTime_preimage_succ]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ by
      split_ifs <;> exact MeasurableSet.of_discrete

private lemma sieveStepMeasure_singleton_false {n : ℕ} {a : ℕ → ℕ} :
    sieveStepMeasure n a {fun _ : Fin n ↦ false} =
      ENNReal.ofReal (lamPrefix n a : ℝ) := by
  rw [sieveStepMeasure_def, ← Set.univ_pi_singleton, Measure.pi_pi]
  have hprod : (∏ i : Fin n,
      bernoulliMeasure false true (oneSubInvUnit (a (i.1 + 1))) {false}) =
      ∏ i : Fin n, ENNReal.ofReal (oneSubInvUnit (a (i.1 + 1)) : ℝ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton false)
      (mem_singleton false) (by simp)]
    rw [ENNReal.ofReal_eq_coe_nnreal (oneSubInvUnit _).2.1]
    rfl
  rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (oneSubInvUnit _).2.1)]
  congr 1
  rw [lamPrefix_coe]
  have heq : Finset.Icc 1 n = (Finset.univ : Finset (Fin n)).image (fun i : Fin n ↦ i.1 + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hk
      exact ⟨⟨k - 1, by omega⟩, by simp; omega⟩
    · rintro ⟨i, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [heq, Finset.prod_image]
  · intro i _ j _ hij
    exact Fin.ext (Nat.succ.inj hij)

/-- **Bernoulli-sieve derivation of the shifted geometric step law** (`main.tex`, lines 88–101):
for generators `a_1, …, a_n ≥ 2`, the waiting time `sieveWaitingTime n` to the first uncovered
integer under `sieveMeasure n a` has exact law `shiftedGeometricMeasure (lamPrefix n a)`. -/
theorem sieveWaitingTime_hasLaw_shiftedGeometricMeasure {n : ℕ} {a : ℕ → ℕ}
    (ha : ∀ i ∈ Finset.Icc 1 n, 2 ≤ a i) :
    HasLaw (sieveWaitingTime n) (shiftedGeometricMeasure (lamPrefix n a)) (sieveMeasure n a) := by
  have hp_ne : lamPrefix n a ≠ 0 := lamPrefix_ne_zero ha
  have hmeas : Measurable (sieveWaitingTime n) := measurable_sieveWaitingTime n
  refine ⟨hmeas.aemeasurable, ?_⟩
  have hsucc : ∀ m : ℕ,
      (sieveMeasure n a).map (sieveWaitingTime n) {m + 1} =
        shiftedGeometricMeasure (lamPrefix n a) {m + 1} := by
    intro m
    rw [Measure.map_apply hmeas (measurableSet_singleton (m + 1)), sieveWaitingTime_preimage_succ,
      sieveMeasure_def, Measure.infinitePi_pi _ fun _ _ ↦ by
        split_ifs <;> exact MeasurableSet.of_discrete]
    have hcomp : sieveStepMeasure n a {v : Fin n → Bool | v ≠ fun _ ↦ false} =
        ENNReal.ofReal (1 - (lamPrefix n a : ℝ)) := by
      have hset : {v : Fin n → Bool | v ≠ fun _ ↦ false} = ({fun _ : Fin n ↦ false} : Set _)ᶜ := by
        ext v; simp
      rw [hset, prob_compl_eq_one_sub (measurableSet_singleton _), sieveStepMeasure_singleton_false,
        ENNReal.ofReal_sub _ (lamPrefix n a).2.1, ENNReal.ofReal_one]
    rw [Finset.prod_range_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl m)),
      Finset.prod_congr rfl (fun k hk ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hk) h), hcomp]),
      Finset.prod_const, Finset.card_range, sieveStepMeasure_singleton_false,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr (lamPrefix n a).2.2),
      ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr (lamPrefix n a).2.2) m),
      shiftedGeometricMeasure_singleton hp_ne m]
  have hsum_succ :
      ∑' m : ℕ, (sieveMeasure n a).map (sieveWaitingTime n) {m + 1} = 1 := by
    simp_rw [hsucc]
    have huniv : ({0}ᶜ : Set ℕ) = ⋃ m : ℕ, {m + 1} := by
      ext j
      simp only [mem_compl_iff, mem_singleton_iff, mem_iUnion]
      constructor
      · intro hj; exact ⟨j - 1, by omega⟩
      · rintro ⟨m, rfl⟩; omega
    have hdisj : Pairwise (fun a b : ℕ ↦ Disjoint ({a + 1} : Set ℕ) ({b + 1} : Set ℕ)) :=
      fun a b hab ↦ Set.disjoint_singleton.mpr (by omega)
    rw [← measure_iUnion hdisj (fun m ↦ measurableSet_singleton (m + 1)), ← huniv,
      prob_compl_eq_one_sub (measurableSet_singleton 0), shiftedGeometricMeasure_singleton_zero,
      tsub_zero]
  have hzero : (sieveMeasure n a).map (sieveWaitingTime n) {0} =
      shiftedGeometricMeasure (lamPrefix n a) {0} := by
    have huniv : ({0}ᶜ : Set ℕ) = ⋃ m : ℕ, {m + 1} := by
      ext j
      simp only [mem_compl_iff, mem_singleton_iff, mem_iUnion]
      constructor
      · intro hj; exact ⟨j - 1, by omega⟩
      · rintro ⟨m, rfl⟩; omega
    have hdisj : Pairwise (fun a b : ℕ ↦ Disjoint ({a + 1} : Set ℕ) ({b + 1} : Set ℕ)) :=
      fun a b hab ↦ Set.disjoint_singleton.mpr (by omega)
    have hcompl : (sieveMeasure n a).map (sieveWaitingTime n) {0}ᶜ = 1 := by
      rw [huniv, measure_iUnion hdisj (fun m ↦ measurableSet_singleton (m + 1)), hsum_succ]
    have _ : IsProbabilityMeasure ((sieveMeasure n a).map (sieveWaitingTime n)) :=
      (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
    nth_rw 1 [← compl_compl ({0} : Set ℕ)]
    rw [prob_compl_eq_one_sub (measurableSet_singleton 0).compl, hcompl, tsub_self,
      shiftedGeometricMeasure_singleton_zero]
  ext s _
  rw [← Set.biUnion_of_singleton s,
    measure_biUnion s.to_countable (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun j _ ↦ measurableSet_singleton j),
    measure_biUnion s.to_countable (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun j _ ↦ measurableSet_singleton j)]
  refine tsum_congr fun j ↦ ?_
  rcases j with _ | m
  · exact hzero
  · exact hsucc m

end BernoulliSieve

/-! ### 2. History Filtration and Countable-Fiber Conditioning -/

section Conditioning

private lemma prefixVec_comp_le {Ω : Type*} (P : ℕ → Ω → ℕ) {m n : ℕ} (hmn : m ≤ n) :
    prefixVec P m = (fun v : Fin n → ℕ ↦ fun i : Fin m ↦ v ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) ∘
      prefixVec P n := by
  ext ω i
  rw [Function.comp_apply, prefixVec_apply, prefixVec_apply]

/-- Natural history filtration $\mathcal{F}_m = \sigma(P_1, \dots, P_{m+1})$ indexed by `m : ℕ`.
Note that `prefixFiltration hP m` is the `σ`-algebra generated by `prefixVec P (m + 1)`, so
`P (m + 2) - P (m + 1)` has conditional law `shiftedGeometricMeasure (lam P (m + 1))` given
`prefixFiltration hP m`. -/
def prefixFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) :
    Filtration ℕ mΩ where
  seq m := MeasurableSpace.comap (prefixVec P (m + 1)) inferInstance
  mono' m n hmn := by
    refine MeasurableSpace.comap_le_comap_of_eq_comp
      (fun v : Fin (n + 1) → ℕ ↦ fun i : Fin (m + 1) ↦ v ⟨i.1, by omega⟩)
      Measurable.of_discrete ?_
    exact prefixVec_comp_le P (Nat.succ_le_succ hmn)
  le' m := (hP.measurable_prefixVec (m + 1)).comap_le

theorem prefixFiltration_apply {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ) (m : ℕ) :
    prefixFiltration hP m = MeasurableSpace.comap (prefixVec P (m + 1)) inferInstance := by rfl

theorem measurable_prefixFiltration_prefix {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    (n : ℕ) {α : Type*} [MeasurableSpace α] (g : (Fin (n + 1) → ℕ) → α)
    (hg : Measurable g) :
    Measurable[prefixFiltration hP n] (fun ω ↦ g (prefixVec P (n + 1) ω)) := by
  rw [prefixFiltration_apply]
  exact hg.comp (Measurable.of_comap_le le_rfl)

theorem stronglyMeasurable_prefixFiltration_prefix {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    (n : ℕ) {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (g : (Fin (n + 1) → ℕ) → E) :
    StronglyMeasurable[prefixFiltration hP n] (fun ω ↦ g (prefixVec P (n + 1) ω)) := by
  have hg : Measurable g := measurable_of_countable g
  exact (measurable_prefixFiltration_prefix hP n g hg).stronglyMeasurable

/-- **Fiber conditioning for `lintegral`**: for any `n ≥ 1` and any nonnegative observable
`F : (Fin n → ℕ) → ℕ → ℝ≥0∞` of the prefix `(P_1, …, P_n)` and the next gap `P_{n+1} - P_n`,
integrating `F` against `μ` equals integrating its conditional geometric expectation against `μ`. -/
theorem lintegral_prefix_gap_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {n : ℕ} (hn : 1 ≤ n) (F : (Fin n → ℕ) → ℕ → ℝ≥0∞) :
    ∫⁻ ω, F (prefixVec P n ω) (P (n + 1) ω - P n ω) ∂μ =
      ∫⁻ ω, ∫⁻ j : ℕ, F (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω) ∂μ := by
  let X : Ω → (Fin n → ℕ) × ℕ := fun ω ↦ (prefixVec P n ω, P (n + 1) ω - P n ω)
  have hX_meas : Measurable X :=
    (hP.measurable_prefixVec n).prodMk ((hP.measurable (n + 1) (by omega)).sub (hP.measurable n hn))
  have hF_meas : Measurable (Function.uncurry F) := measurable_of_countable _
  have hlhs : ∫⁻ ω, F (prefixVec P n ω) (P (n + 1) ω - P n ω) ∂μ =
      ∑' p : (Fin n → ℕ) × ℕ, F p.1 p.2 * μ (X ⁻¹' {p}) := by
    calc ∫⁻ ω, Function.uncurry F (X ω) ∂μ
        = ∫⁻ p : (Fin n → ℕ) × ℕ, Function.uncurry F p ∂(μ.map X) :=
            (lintegral_map hF_meas hX_meas).symm
      _ = ∑' p : (Fin n → ℕ) × ℕ, F p.1 p.2 * (μ.map X) {p} := by
            rw [lintegral_countable' _]
            refine tsum_congr fun p ↦ ?_
            rw [Function.uncurry_apply_pair]
      _ = ∑' p : (Fin n → ℕ) × ℕ, F p.1 p.2 * μ (X ⁻¹' {p}) := by
            refine tsum_congr fun p ↦ ?_
            rw [Measure.map_apply hX_meas (measurableSet_singleton p)]
  have hg_meas : Measurable (fun v : Fin n → ℕ ↦
      ∫⁻ j : ℕ, F v j ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))) :=
    measurable_of_countable _
  have hrhs : ∫⁻ ω, ∫⁻ j : ℕ, F (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω) ∂μ =
      ∑' v : Fin n → ℕ, (∫⁻ j : ℕ, F v j ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))) *
        μ (prefixVec P n ⁻¹' {v}) := by
    have hcongr : (fun ω ↦ ∫⁻ j : ℕ, F (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)) =
        fun ω ↦ ∫⁻ j : ℕ, F (prefixVec P n ω) j
          ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix (prefixVec P n ω))) := by
      ext ω
      rw [lamPrefix_extendPrefix]
    rw [hcongr]
    calc ∫⁻ ω, (fun v ↦ ∫⁻ j : ℕ, F v j
            ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))) (prefixVec P n ω) ∂μ
        = ∫⁻ v : Fin n → ℕ, (∫⁻ j : ℕ, F v j
            ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))) ∂(μ.map (prefixVec P n)) :=
            (lintegral_map hg_meas (hP.measurable_prefixVec n)).symm
      _ = ∑' v : Fin n → ℕ, (∫⁻ j : ℕ, F v j
            ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))) *
            (μ.map (prefixVec P n)) {v} := lintegral_countable' _
      _ = ∑' v : Fin n → ℕ, (∫⁻ j : ℕ, F v j
            ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))) *
            μ (prefixVec P n ⁻¹' {v}) := by
            refine tsum_congr fun v ↦ ?_
            rw [Measure.map_apply (hP.measurable_prefixVec n) (measurableSet_singleton v)]
  rw [hlhs, hrhs, tsum_prod']
  refine tsum_congr fun v ↦ ?_
  have hterm : ∀ j : ℕ,
      F v j * μ (X ⁻¹' {(v, j)}) =
        μ (prefixVec P n ⁻¹' {v}) *
          (F v j * shiftedGeometricMeasure (lamPrefix n (extendPrefix v)) {j}) := by
    intro j
    have hpre : X ⁻¹' {(v, j)} = {ω | prefixVec P n ω = v ∧ P (n + 1) ω - P n ω = j} := by
      ext ω; simp [X, Prod.ext_iff]
    rw [hpre, hP.cond_step_fin hn v j]
    change _ = μ {ω | prefixVec P n ω = v} * _
    ring
  simp_rw [hterm, ENNReal.tsum_mul_left, lintegral_countable']
  ring

/-- **Fiber conditioning for Bochner `integral`**: for any `n ≥ 1` and any `F : (Fin n → ℕ) → ℕ → ℝ`
such that `ω ↦ F (prefixVec P n ω) (P (n + 1) ω - P n ω)` is `μ`-integrable, the outer integral
equals the integral of the conditional geometric expectation. -/
theorem integral_prefix_gap_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {n : ℕ} (hn : 1 ≤ n) (F : (Fin n → ℕ) → ℕ → ℝ)
    (hF_int : Integrable (fun ω ↦ F (prefixVec P n ω) (P (n + 1) ω - P n ω)) μ) :
    (∀ᵐ ω ∂μ, Integrable (F (prefixVec P n ω)) (shiftedGeometricMeasure (lam P n ω))) ∧
      Integrable (fun ω ↦ ∫ j : ℕ, F (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)) μ ∧
      ∫ ω, F (prefixVec P n ω) (P (n + 1) ω - P n ω) ∂μ =
        ∫ ω, ∫ j : ℕ, F (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω) ∂μ := by
  have hnorm_lt : ∫⁻ ω, ∫⁻ j : ℕ, ‖F (prefixVec P n ω) j‖ₑ
      ∂shiftedGeometricMeasure (lam P n ω) ∂μ < ⊤ := by
    rw [← lintegral_prefix_gap_eq hP hn (fun v j ↦ ‖F v j‖ₑ)]
    exact hF_int.2
  have hae_int :
      ∀ᵐ ω ∂μ, Integrable (F (prefixVec P n ω)) (shiftedGeometricMeasure (lam P n ω)) := by
    filter_upwards [ae_lt_top (by
      have hm : Measurable (fun v : Fin n → ℕ ↦
          ∫⁻ j : ℕ, ‖F v j‖ₑ ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))) :=
        measurable_of_countable _
      have heq : (fun ω ↦ ∫⁻ j : ℕ, ‖F (prefixVec P n ω) j‖ₑ
          ∂shiftedGeometricMeasure (lam P n ω)) =
          (fun v ↦ ∫⁻ j : ℕ, ‖F v j‖ₑ
            ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))) ∘ prefixVec P n := by
        ext ω; simp [lamPrefix_extendPrefix]
      rw [heq]
      exact hm.comp (hP.measurable_prefixVec n)) hnorm_lt.ne] with ω hω
    exact ⟨(measurable_of_countable _).aestronglyMeasurable, hω⟩
  have hint_outer :
      Integrable (fun ω ↦ ∫ j : ℕ, F (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω))
        μ := by
    have hm : Measurable (fun ω ↦ ∫ j : ℕ, F (prefixVec P n ω) j
        ∂shiftedGeometricMeasure (lam P n ω)) := by
      have hm0 : Measurable (fun v : Fin n → ℕ ↦
          ∫ j : ℕ, F v j ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))) :=
        measurable_of_countable _
      have heq : (fun ω ↦ ∫ j : ℕ, F (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)) =
          (fun v ↦ ∫ j : ℕ, F v j ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))) ∘
            prefixVec P n := by
        ext ω; simp [lamPrefix_extendPrefix]
      rw [heq]
      exact hm0.comp (hP.measurable_prefixVec n)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    calc ∫⁻ ω, ‖∫ j : ℕ, F (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)‖ₑ ∂μ
        ≤ ∫⁻ ω, ∫⁻ j : ℕ, ‖F (prefixVec P n ω) j‖ₑ ∂shiftedGeometricMeasure (lam P n ω) ∂μ := by
          refine lintegral_mono fun ω ↦ ?_
          exact eNorm_integral_le_lintegral_eNorm _
      _ < ⊤ := hnorm_lt
  refine ⟨hae_int, hint_outer, ?_⟩
  let Fp : (Fin n → ℕ) → ℕ → ℝ≥0∞ := fun v j ↦ ENNReal.ofReal (max (F v j) 0)
  let Fn : (Fin n → ℕ) → ℕ → ℝ≥0∞ := fun v j ↦ ENNReal.ofReal (max (-F v j) 0)
  have h_eq_sub : ∀ (v : Fin n → ℕ) (j : ℕ),
      F v j = (Fp v j).toReal - (Fn v j).toReal := fun v j ↦ by
    simp only [Fp, Fn, ENNReal.toReal_ofReal (le_max_right _ _)]
    exact (max_zero_sub_max_neg_zero_eq_self (F v j)).symm
  have hFp_eq := lintegral_prefix_gap_eq hP hn Fp
  have hFn_eq := lintegral_prefix_gap_eq hP hn Fn
  have hL : ∫ ω, F (prefixVec P n ω) (P (n + 1) ω - P n ω) ∂μ =
      (∫⁻ ω, Fp (prefixVec P n ω) (P (n + 1) ω - P n ω) ∂μ).toReal -
        (∫⁻ ω, Fn (prefixVec P n ω) (P (n + 1) ω - P n ω) ∂μ).toReal := by
    have hp_int : Integrable (fun ω ↦ (Fp (prefixVec P n ω) (P (n + 1) ω - P n ω)).toReal) μ :=
      (hF_int.pos_part).congr (Eventually.of_forall fun ω ↦ by
        simp [Fp]
        rfl)
    have hn_int : Integrable (fun ω ↦ (Fn (prefixVec P n ω) (P (n + 1) ω - P n ω)).toReal) μ :=
      (hF_int.neg_part).congr (Eventually.of_forall fun ω ↦ by
        simp [Fn]
        rfl)
    have hfun : (fun ω ↦ F (prefixVec P n ω) (P (n + 1) ω - P n ω)) =
        fun ω ↦ (Fp (prefixVec P n ω) (P (n + 1) ω - P n ω)).toReal -
          (Fn (prefixVec P n ω) (P (n + 1) ω - P n ω)).toReal := by
      ext ω; exact h_eq_sub _ _
    rw [hfun, integral_sub hp_int hn_int,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        hp_int.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        hn_int.aestronglyMeasurable]
    congr 2 <;> [refine lintegral_congr fun ω ↦ ?_; refine lintegral_congr fun ω ↦ ?_] <;>
      exact ENNReal.ofReal_toReal (by simp [Fp, Fn])
  have hR : ∫ ω, (∫ j : ℕ, F (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)) ∂μ =
      (∫⁻ ω, ∫⁻ j : ℕ, Fp (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω) ∂μ).toReal -
        (∫⁻ ω,
          ∫⁻ j : ℕ, Fn (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω) ∂μ).toReal := by
    have hFp_rhs_lt : ∫⁻ ω, ∫⁻ j : ℕ, Fp (prefixVec P n ω) j
        ∂shiftedGeometricMeasure (lam P n ω) ∂μ < ⊤ := by
      rw [← hFp_eq]
      refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hF_int.2
      simp only [Fp, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hFn_rhs_lt : ∫⁻ ω, ∫⁻ j : ℕ, Fn (prefixVec P n ω) j
        ∂shiftedGeometricMeasure (lam P n ω) ∂μ < ⊤ := by
      rw [← hFn_eq]
      refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hF_int.2
      simp only [Fn, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    have hae_pos : ∀ᵐ ω ∂μ,
        (∫⁻ j : ℕ, Fp (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)) ≠ ⊤ :=
      ae_lt_top (by
        have hm : Measurable (fun v : Fin n → ℕ ↦
            ∫⁻ j : ℕ, Fp v j ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))) :=
          measurable_of_countable _
        have heq :
            (fun ω ↦ ∫⁻ j : ℕ, Fp (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)) =
            (fun v ↦ ∫⁻ j : ℕ, Fp v j ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))) ∘
              prefixVec P n := by
          ext ω; simp [lamPrefix_extendPrefix]
        rw [heq]; exact hm.comp (hP.measurable_prefixVec n)) hFp_rhs_lt.ne |>.mono fun _ h ↦ h.ne
    have hae_neg : ∀ᵐ ω ∂μ,
        (∫⁻ j : ℕ, Fn (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)) ≠ ⊤ :=
      ae_lt_top (by
        have hm : Measurable (fun v : Fin n → ℕ ↦
            ∫⁻ j : ℕ, Fn v j ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))) :=
          measurable_of_countable _
        have heq :
            (fun ω ↦ ∫⁻ j : ℕ, Fn (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)) =
            (fun v ↦ ∫⁻ j : ℕ, Fn v j ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))) ∘
              prefixVec P n := by
          ext ω; simp [lamPrefix_extendPrefix]
        rw [heq]; exact hm.comp (hP.measurable_prefixVec n)) hFn_rhs_lt.ne |>.mono fun _ h ↦ h.ne
    have hsplit :
        (fun ω ↦ ∫ j : ℕ, F (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)) =ᵐ[μ]
        fun ω ↦ (∫⁻ j : ℕ, Fp (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)).toReal -
          (∫⁻ j : ℕ, Fn (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)).toReal := by
      filter_upwards [hae_int, hae_pos, hae_neg] with ω hω hωp hωn
      have hp_int : Integrable (fun j ↦ (Fp (prefixVec P n ω) j).toReal)
          (shiftedGeometricMeasure (lam P n ω)) :=
        hω.pos_part.congr (Eventually.of_forall fun j ↦ by
          simp [Fp]
          rfl)
      have hn_int : Integrable (fun j ↦ (Fn (prefixVec P n ω) j).toReal)
          (shiftedGeometricMeasure (lam P n ω)) :=
        hω.neg_part.congr (Eventually.of_forall fun j ↦ by
          simp [Fn]
          rfl)
      have hfun : F (prefixVec P n ω) = fun j ↦
          (Fp (prefixVec P n ω) j).toReal - (Fn (prefixVec P n ω) j).toReal := by
        ext j; exact h_eq_sub _ _
      conv_lhs => rw [hfun]
      rw [integral_sub hp_int hn_int,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
          hp_int.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
          hn_int.aestronglyMeasurable]
      congr 2 <;> [refine lintegral_congr fun j ↦ ?_; refine lintegral_congr fun j ↦ ?_] <;>
        exact ENNReal.ofReal_toReal (by simp [Fp, Fn])
    have hp_out : Integrable (fun ω ↦
        (∫⁻ j : ℕ, Fp (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)).toReal) μ := by
      refine ⟨(measurable_of_countable (fun v ↦ (∫⁻ j : ℕ, Fp v j
        ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))).toReal) |>.comp
        (hP.measurable_prefixVec n)).aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦ by
        simp [lamPrefix_extendPrefix]), ?_⟩
      refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hFp_rhs_lt
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    have hn_out : Integrable (fun ω ↦
        (∫⁻ j : ℕ, Fn (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)).toReal) μ := by
      refine ⟨(measurable_of_countable (fun v ↦ (∫⁻ j : ℕ, Fn v j
        ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))).toReal) |>.comp
        (hP.measurable_prefixVec n)).aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦ by
        simp [lamPrefix_extendPrefix]), ?_⟩
      refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hFn_rhs_lt
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    rw [integral_congr_ae hsplit, integral_sub hp_out hn_out,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        hp_out.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
        hn_out.aestronglyMeasurable]
    congr 1
    · exact congrArg ENNReal.toReal
        (lintegral_congr_ae (hae_pos.mono fun ω hω ↦ ENNReal.ofReal_toReal hω))
    · exact congrArg ENNReal.toReal
        (lintegral_congr_ae (hae_neg.mono fun ω hω ↦ ENNReal.ofReal_toReal hω))
  rw [hL, hR, hFp_eq, hFn_eq]

/-- **Conditional expectation of a step observable given the history $\mathcal{F}_{n-1}$**:
for `n ≥ 1` and `F : (Fin n → ℕ) → ℕ → ℝ` with `ω ↦ F (prefixVec P n ω) (P (n + 1) ω - P n ω)`
integrable under `μ`,
$$\mathbb{E}[F(P_1, \dots, P_n, P_{n+1} - P_n) \mid \mathcal{F}_{n-1}] =
  \int j,\, F(P_1, \dots, P_n, j)\, \mathrm{d}\mathrm{Geo}(\lambda_n) \quad \text{a.s.}$$ -/
theorem condExp_prefix_gap_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Ω → ℕ} {μ : Measure Ω} (hP : IsRenewalCoveringProcess P μ)
    {n : ℕ} (hn : 1 ≤ n) (F : (Fin n → ℕ) → ℕ → ℝ)
    (hF_int : Integrable (fun ω ↦ F (prefixVec P n ω) (P (n + 1) ω - P n ω)) μ) :
    μ[fun ω ↦ F (prefixVec P n ω) (P (n + 1) ω - P n ω) | prefixFiltration hP (n - 1)] =ᵐ[μ]
      fun ω ↦ ∫ j : ℕ, F (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω) := by
  classical
  have := hP.isProbabilityMeasure
  have hm_eq : prefixFiltration hP (n - 1) =
      MeasurableSpace.comap (prefixVec P n) inferInstance := by
    rw [prefixFiltration_apply, Nat.sub_add_cancel hn]
  have houter := (integral_prefix_gap_eq hP hn F hF_int).2.1
  have hm_sm : StronglyMeasurable[prefixFiltration hP (n - 1)]
      (fun ω ↦ ∫ j : ℕ, F (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)) := by
    rw [hm_eq]
    have hcomp :
        (fun ω ↦ ∫ j : ℕ, F (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)) =
        (fun v ↦ ∫ j : ℕ, F v j ∂shiftedGeometricMeasure (lamPrefix n (extendPrefix v))) ∘
          prefixVec P n := by
      ext ω; simp [lamPrefix_extendPrefix]
    rw [hcomp]
    exact (measurable_of_countable _ |>.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((prefixFiltration hP).le (n - 1)) hF_int
    (fun s _ _ ↦ houter.integrableOn) ?_ hm_sm.aestronglyMeasurable).symm
  intro s hs _
  rw [hm_eq] at hs
  obtain ⟨S, _, rfl⟩ := hs
  let FS : (Fin n → ℕ) → ℕ → ℝ := fun v j ↦ if v ∈ S then F v j else 0
  have hFS_eq : (fun ω ↦ FS (prefixVec P n ω) (P (n + 1) ω - P n ω)) =
      (prefixVec P n ⁻¹' S).indicator (fun ω ↦ F (prefixVec P n ω) (P (n + 1) ω - P n ω)) := by
    ext ω
    by_cases hω : prefixVec P n ω ∈ S <;> simp [FS, hω]
  have hFS_int : Integrable (fun ω ↦ FS (prefixVec P n ω) (P (n + 1) ω - P n ω)) μ := by
    rw [hFS_eq]
    exact hF_int.indicator ((hP.measurable_prefixVec n) MeasurableSet.of_discrete)
  have hpref_meas : MeasurableSet (prefixVec P n ⁻¹' S) :=
    (hP.measurable_prefixVec n) MeasurableSet.of_discrete
  have hmain := (integral_prefix_gap_eq hP hn FS hFS_int).2.2
  have hFS_rhs :
      (fun ω ↦ ∫ j : ℕ, FS (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)) =
      (prefixVec P n ⁻¹' S).indicator
        (fun ω ↦ ∫ j : ℕ, F (prefixVec P n ω) j ∂shiftedGeometricMeasure (lam P n ω)) := by
    ext ω
    by_cases hω : prefixVec P n ω ∈ S <;> simp [FS, hω]
  rw [← integral_indicator hpref_meas, ← integral_indicator hpref_meas, ← hFS_eq, ← hFS_rhs]
  exact hmain.symm

end Conditioning

end Papers.arxiv_2405_05793
