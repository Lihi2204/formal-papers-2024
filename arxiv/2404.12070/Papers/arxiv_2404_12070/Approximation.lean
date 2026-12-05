module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Anyszka, "Towards an Approximation
   Theory of Observable Operator Models", arXiv:2404.12070, https://arxiv.org/abs/2404.12070.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12070.InnerProduct
public import Papers.arxiv_2404_12070.Completeness

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Martingale.Convergence

/-!
# Approximation Theory, L² Continuity, and Hilbert Space Characterization for OOMs

This module formalizes the approximation theorems, L² continuity of observable operators, and
Hilbert space characterization from Section 5 ("Approximation Theory") of Wojciech Anyszka's
*Towards an Approximation Theory of Observable Operator Models* (`arXiv:2404.12070`), together with
joint non-vacuity witnesses, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_12070.HasDensityRatioLimit`: the standing `μ_ε`-almost-everywhere density
  ratio convergence condition `lim_{k → ∞} g_c(x^k) / g_ε(x^k)`.
* `Papers.arxiv_2404_12070.hasDensityRatioLimit_of_stationary`: unconditional proof of
  `HasDensityRatioLimit` for every stationary discrete-time process over a countable alphabet via
  Lévy's upward martingale convergence theorem.
* `Papers.arxiv_2404_12070.approx_futureDensity_ae`,
  `Papers.arxiv_2404_12070.approx_futureRep_ae`,
  `Papers.arxiv_2404_12070.approx_futureInner_tendsto`,
  `Papers.arxiv_2404_12070.approx_futureInner_futureDistVec`: pointwise `μ_ε`-a.e.
  approximation of Radon–Nikodym densities `γ(g)`, cylinder-level `L²` inner product
  approximation, and OOM operator-word approximation of `⟨g_c, g_d⟩`.
* `Papers.arxiv_2404_12070.norm_obsOpL2_le`,
  `Papers.arxiv_2404_12070.continuous_obsOpL2`,
  `Papers.arxiv_2404_12070.FutureDistL2.obsOpCLM`,
  `Papers.arxiv_2404_12070.opNorm_obsOpL2CLM_le_one`: continuity and contraction bound
  `‖t_a‖ ≤ 1` of the observable operators in the `L²(μ_ε)` norm.
* `Papers.arxiv_2404_12070.completeSpace_futureDistL2_iff`: the inner product space
  `FutureDistL2 P X hstat` is a Hilbert space if and only if the process is finite-dimensional.
* `Papers.arxiv_2404_12070.hasDensityRatioLimit_altBinaryProcess`,
  `Papers.arxiv_2404_12070.completeSpace_futureDistL2_altBinaryProcess`,
  `Papers.arxiv_2404_12070.opNorm_obsOpL2CLM_altBinaryProcess`,
  `Papers.arxiv_2404_12070.hasDensityRatioLimit_geomProcess`,
  `Papers.arxiv_2404_12070.not_completeSpace_futureDistL2_geomProcess`,
  `Papers.arxiv_2404_12070.opNorm_obsOpL2CLM_geomProcess`: joint non-vacuity and norm-sharpness
  witnesses on the 2D alternating binary process and the infinite-dimensional geometric process.

## Source correspondence

* `body.tex`, Section 5, Theorem 5.1:
  `HasDensityRatioLimit`, `approx_futureRep_ae`, `approx_futureInner_tendsto`,
  `approx_futureInner_futureDistVec`.
* `body.tex`, Section 5, Theorem 5.2:
  `norm_obsOpL2_le`, `continuous_obsOpL2`, `FutureDistL2.obsOpCLM`, `opNorm_obsOpL2CLM_le_one`.
* `body.tex`, Section 5, Corollary 5.5:
  `completeSpace_futureDistL2_iff`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Function ProbabilityTheory InnerProductSpace Topology

namespace Papers.arxiv_2404_12070

/-! ### Zero-Probability Word Safeguards and Prefix Ratio Bounds -/

section ZeroWordSafeguards

variable {Ω O : Type*} [MeasurableSpace Ω]

/-- Any function `g ∈ FutureDistSpace P X` vanishes on every word `a` of probability zero. -/
theorem apply_eq_zero_of_wordProb_eq_zero [MeasurableSpace O] [MeasurableSingletonClass O]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℤ → Ω → O} (hstat : IsStationaryProcess P X)
    (g : FutureDistSpace P X) {a : List O} (ha : wordProb P X a = 0) :
    (g : List O → ℝ) a = 0 := by
  have hg : (g : List O → ℝ) ∈ Submodule.span ℝ (Set.range (futureDist P X)) :=
    (mem_futureDistSpace_iff P X _).1 g.2
  refine Submodule.span_induction ?_ rfl (fun u v _ _ hu hv ↦ by simp [hu, hv])
    (fun r u _ hu ↦ by simp [hu]) hg
  rintro _ ⟨c, rfl⟩
  rw [hstat.futureDist_eq_div c a]
  have hca : wordProb P X (c ++ a) = 0 :=
    le_antisymm ((hstat.wordProb_append_le_right c a).trans ha.le) (wordProb_nonneg P X _)
  simp [hca]

/-- Any function `g ∈ FutureDistSpace P X` vanishes on every word `a` with `g_ε(a) = 0`. -/
theorem apply_eq_zero_of_futureDist_nil_eq_zero [MeasurableSpace O] [MeasurableSingletonClass O]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → O} (hstat : IsStationaryProcess P X)
    (g : FutureDistSpace P X) {a : List O} (ha : futureDist P X [] a = 0) :
    (g : List O → ℝ) a = 0 := by
  rw [hstat.futureDist_nil_left] at ha
  exact apply_eq_zero_of_wordProb_eq_zero hstat g ha

/-- Left marginalization sum `HasSum` for stationary word probabilities:
`∑' a : O, P(a :: u) = P(u)`. -/
theorem hasSum_wordProb_cons_left [MeasurableSpace O] [Countable O] [MeasurableSingletonClass O]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℤ → Ω → O} (hstat : IsStationaryProcess P X)
    (u : List O) :
    HasSum (fun a : O ↦ wordProb P X (a :: u)) (wordProb P X u) := by
  have hm : ∀ a : O, MeasurableSet (wordEvent X (-1) (a :: u)) := fun a ↦
    measurableSet_wordEvent hstat.measurable_coord (-1) (a :: u)
  have hdisj : Pairwise (fun a₁ a₂ : O ↦
      Disjoint (wordEvent X (-1) (a₁ :: u)) (wordEvent X (-1) (a₂ :: u))) := by
    intro a₁ a₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    rw [wordEvent_cons] at h₁ h₂
    exact hne (h₁.1.symm.trans h₂.1)
  have hunion : (⋃ a : O, wordEvent X (-1) (a :: u)) = wordEvent X 0 u := by
    ext ω
    simp only [Set.mem_iUnion, wordEvent_cons, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, _, hu⟩
      simpa using hu
    · intro hu
      refine ⟨X (-1) ω, rfl, by simpa using hu⟩
  have hmeas : P (wordEvent X 0 u) = ∑' a : O, P (wordEvent X 0 (a :: u)) := by
    calc
      P (wordEvent X 0 u) = P (⋃ a : O, wordEvent X (-1) (a :: u)) := by rw [hunion]
      _ = ∑' a : O, P (wordEvent X (-1) (a :: u)) := measure_iUnion hdisj hm
      _ = ∑' a : O, P (wordEvent X 0 (a :: u)) :=
        tsum_congr fun a ↦ hstat.measure_wordEvent_eq (-1) 0 (a :: u)
  have hne : ∑' a : O, P (wordEvent X 0 (a :: u)) ≠ ∞ := by
    rw [← hmeas]
    exact measure_ne_top P _
  have hsum := ENNReal.hasSum_toReal hne
  rwa [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hne), ← hmeas] at hsum

/-- Left marginalization identity for stationary word probabilities:
`∑' a : O, P(a :: u) = P(u)`. -/
theorem tsum_wordProb_cons_left [MeasurableSpace O] [Countable O] [MeasurableSingletonClass O]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℤ → Ω → O} (hstat : IsStationaryProcess P X)
    (u : List O) :
    (∑' a : O, wordProb P X (a :: u)) = wordProb P X u :=
  (hasSum_wordProb_cons_left hstat u).tsum_eq

/-- Along `μ_ε`-almost every infinite sequence `x : ℕ → O`, every finite prefix `x^k` has strictly
positive probability `g_ε(x^k) > 0`. -/
theorem ae_forall_futureDist_nil_pathPrefix_pos [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) :
    ∀ᵐ x ∂(cylinderMeasure P X hstat []), ∀ k : ℕ, 0 < futureDist P X [] (pathPrefix x k) := by
  let μ_ε := cylinderMeasure P X hstat []
  let Z : ℕ → Set (ℕ → O) := fun k ↦
    ⋃ w : {u : {v : List O // v.length = k} // futureDist P X [] u.1 = 0},
      cylinderSet w.1.1
  have hZ : ∀ k : ℕ, μ_ε (Z k) = 0 := fun k ↦ measure_iUnion_null fun w ↦ by
    rw [cylinderMeasure_cylinderSet, w.2, ENNReal.ofReal_zero]
  have hUnion : μ_ε (⋃ k : ℕ, Z k) = 0 := measure_iUnion_null hZ
  filter_upwards [compl_mem_ae_iff.mpr hUnion] with x hx k
  have hne : futureDist P X [] (pathPrefix x k) ≠ 0 := by
    intro hzero
    apply hx
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨⟨⟨pathPrefix x k, length_pathPrefix x k⟩,
      hzero⟩, ?_⟩⟩
    simp [mem_cylinderSet_iff]
  exact lt_of_le_of_ne (futureDist_nonneg P X [] (pathPrefix x k)) hne.symm

/-- Along `μ_ε`-almost every infinite sequence `x : ℕ → O`, every finite prefix `x^k` satisfies
`P(x^k) > 0`. -/
theorem ae_forall_wordProb_pathPrefix_pos [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) :
    ∀ᵐ x ∂(cylinderMeasure P X hstat []), ∀ k : ℕ, 0 < wordProb P X (pathPrefix x k) := by
  filter_upwards [ae_forall_futureDist_nil_pathPrefix_pos P X hstat] with x hx k
  simpa [hstat.futureDist_nil_left] using hx k

/-- Non-negativity of the density ratio `g_c(w) / g_ε(w)`. -/
theorem futureDist_div_futureDist_nil_nonneg (P : Measure Ω) (X : ℤ → Ω → O) (c w : List O) :
    0 ≤ futureDist P X c w / futureDist P X [] w :=
  div_nonneg (futureDist_nonneg P X c w) (futureDist_nonneg P X [] w)

/-- Pointwise bound `g_c(w) / g_ε(w) ≤ 1 / P(c)` when `P(c) ≠ 0`, and `0` otherwise. -/
theorem futureDist_div_futureDist_nil_le [MeasurableSpace O] [MeasurableSingletonClass O]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → O} (hstat : IsStationaryProcess P X)
    (c w : List O) :
    futureDist P X c w / futureDist P X [] w ≤
      if wordProb P X c = 0 then 0 else 1 / wordProb P X c := by
  by_cases hc : wordProb P X c = 0
  · simp [hc, futureDist_of_wordProb_eq_zero P X hc]
  · simp only [hc, ↓reduceIte, hstat.futureDist_nil_left, hstat.futureDist_eq_div c w]
    by_cases hw : wordProb P X w = 0
    · simp only [hw, div_zero]
      exact div_nonneg zero_le_one (wordProb_nonneg P X c)
    · have hcpos : 0 < wordProb P X c := wordProb_pos_iff.mpr hc
      have hwpos : 0 < wordProb P X w := wordProb_pos_iff.mpr hw
      have hdiv : wordProb P X (c ++ w) / wordProb P X c / wordProb P X w =
          wordProb P X (c ++ w) / (wordProb P X c * wordProb P X w) :=
        div_div _ _ _
      rw [hdiv]
      calc
        wordProb P X (c ++ w) / (wordProb P X c * wordProb P X w)
            ≤ wordProb P X w / (wordProb P X c * wordProb P X w) :=
          div_le_div_of_nonneg_right (hstat.wordProb_append_le_right c w)
            (mul_nonneg hcpos.le hwpos.le)
        _ = 1 / wordProb P X c := by field_simp [hc, hw]

/-- Uniform bound on `|g(w) / g_ε(w)|` over all words `w ∈ O^*` for every
`g ∈ FutureDistSpace P X`. -/
theorem exists_bound_abs_div_futureDist_nil [MeasurableSpace O] [MeasurableSingletonClass O]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → O} (hstat : IsStationaryProcess P X)
    (g : FutureDistSpace P X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List O, |(g : List O → ℝ) w / futureDist P X [] w| ≤ C := by
  have hg : (g : List O → ℝ) ∈ Submodule.span ℝ (Set.range (futureDist P X)) :=
    (mem_futureDistSpace_iff P X _).1 g.2
  refine Submodule.span_induction ?_ ⟨0, le_rfl, fun w ↦ by simp⟩ ?_ ?_ hg
  · rintro _ ⟨c, rfl⟩
    refine ⟨if wordProb P X c = 0 then 0 else 1 / wordProb P X c, ?_, fun w ↦ ?_⟩
    · split_ifs
      · exact le_rfl
      · exact one_div_nonneg.mpr (wordProb_nonneg P X c)
    · rw [abs_of_nonneg (futureDist_div_futureDist_nil_nonneg P X c w)]
      exact futureDist_div_futureDist_nil_le hstat c w
  · rintro u v _ _ ⟨C₁, hC₁, hu⟩ ⟨C₂, hC₂, hv⟩
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun w ↦ ?_⟩
    have hadd : (u + v) w / futureDist P X [] w =
        u w / futureDist P X [] w + v w / futureDist P X [] w := by
      simp [add_div]
    rw [hadd]
    exact (abs_add_le _ _).trans (add_le_add (hu w) (hv w))
  · rintro r u _ ⟨C, hC, hu⟩
    refine ⟨|r| * C, mul_nonneg (abs_nonneg r) hC, fun w ↦ ?_⟩
    have hsmul : (r • u) w / futureDist P X [] w = r * (u w / futureDist P X [] w) := by
      simp [smul_eq_mul, mul_div_assoc]
    rw [hsmul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hu w) (abs_nonneg r)

private lemma pathPrefix_take_of_le {O : Type*} (x : ℕ → O) {k l : ℕ} (hkl : k ≤ l) :
    pathPrefix x k = (pathPrefix x l).take k := by
  apply List.ext_getElem
  · simp [length_pathPrefix, hkl]
  · intro i h₁ h₂
    have hik : i < k := by simpa [length_pathPrefix] using h₁
    have hil : i < l := lt_of_lt_of_le hik hkl
    rw [pathPrefix_getElem x k hik, List.getElem_take, pathPrefix_getElem x l hil]

private theorem preimage_pathPrefix_eq_biUnion {O : Type*} (k : ℕ) (S : Set (List O)) :
    (fun x : ℕ → O ↦ pathPrefix x k) ⁻¹' S =
      ⋃ w ∈ {w : {u : List O // u.length = k} | w.1 ∈ S}, cylinderSet w.1 := by
  ext x
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, mem_cylinderSet_iff]
  constructor
  · intro hx
    exact ⟨⟨pathPrefix x k, length_pathPrefix x k⟩, hx, by simp [length_pathPrefix]⟩
  · rintro ⟨w, hwS, hxw⟩
    rw [w.2] at hxw
    rwa [hxw]

private theorem measurable_pathPrefix_top {O : Type*} [Countable O] [MeasurableSpace O]
    [MeasurableSingletonClass O] (k : ℕ) :
    @Measurable (ℕ → O) (List O) MeasurableSpace.pi ⊤ (fun x : ℕ → O ↦ pathPrefix x k) := by
  intro S _
  rw [preimage_pathPrefix_eq_biUnion]
  exact MeasurableSet.biUnion (Set.to_countable _) fun w _ ↦ measurableSet_cylinderSet w.1

private theorem measurable_comp_pathPrefix {O : Type*} [Countable O] [MeasurableSpace O]
    [MeasurableSingletonClass O] (h : List O → ℝ) (k : ℕ) :
    Measurable (fun x : ℕ → O ↦ h (pathPrefix x k)) := by
  have hm : @Measurable (List O) ℝ ⊤ _ h := fun _ _ ↦ trivial
  exact hm.comp (measurable_pathPrefix_top k)

end ZeroWordSafeguards

/-! ### Standing Density-Ratio Limit Condition and Lévy Upward Theorem -/

section DensityRatioLimit

variable {Ω O : Type*} [MeasurableSpace Ω]

/-- The density-ratio convergence condition: for every finite word `c` and `μ_ε`-almost every
infinite sequence `x : ℕ → O`, the ratio `g_c(x^k) / g_ε(x^k)` converges in `ℝ` as `k → ∞`. -/
def HasDensityRatioLimit [MeasurableSpace O] [Countable O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) : Prop :=
  ∀ c : List O, ∀ᵐ x ∂(cylinderMeasure P X hstat []), ∃ L : ℝ,
    Tendsto (fun k : ℕ ↦
      futureDist P X c (pathPrefix x k) / futureDist P X [] (pathPrefix x k))
      atTop (nhds L)

/-- Unfolding characterization of `HasDensityRatioLimit`. -/
theorem hasDensityRatioLimit_def [MeasurableSpace O] [Countable O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) :
    HasDensityRatioLimit P X hstat ↔
      ∀ c : List O, ∀ᵐ x ∂(cylinderMeasure P X hstat []), ∃ L : ℝ,
        Tendsto (fun k : ℕ ↦
          futureDist P X c (pathPrefix x k) / futureDist P X [] (pathPrefix x k))
          atTop (nhds L) :=
  Iff.rfl

/-- Equational characterization of `HasDensityRatioLimit`. -/
@[simp, grind =]
theorem hasDensityRatioLimit_iff [MeasurableSpace O] [Countable O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) :
    HasDensityRatioLimit P X hstat ↔
      ∀ c : List O, ∀ᵐ x ∂(cylinderMeasure P X hstat []), ∃ L : ℝ,
        Tendsto (fun k : ℕ ↦
          futureDist P X c (pathPrefix x k) / futureDist P X [] (pathPrefix x k))
          atTop (nhds L) :=
  Iff.rfl

private def prefixFiltration (O : Type*) [Countable O] [MeasurableSpace O]
    [MeasurableSingletonClass O] :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → O)) where
  seq k := @MeasurableSpace.comap (ℕ → O) (List O) (fun x ↦ pathPrefix x k) ⊤
  mono' k l hkl := by
    have hcomp : (fun x : ℕ → O ↦ pathPrefix x k) =
        List.take k ∘ (fun x : ℕ → O ↦ pathPrefix x l) := by
      funext x
      exact pathPrefix_take_of_le x hkl
    have htake : @Measurable (List O) (List O) ⊤ ⊤ (List.take k) := fun _ _ ↦ trivial
    have hpref : @Measurable (ℕ → O) (List O)
        (@MeasurableSpace.comap (ℕ → O) (List O) (fun x ↦ pathPrefix x l) ⊤) ⊤
        (fun x ↦ pathPrefix x l) :=
      @Measurable.of_comap_le (ℕ → O) (List O) _ ⊤ _ le_rfl
    have hm := htake.comp hpref
    rw [← hcomp] at hm
    exact hm.comap_le
  le' k := (measurable_pathPrefix_top k).comap_le

private theorem iSup_prefixFiltration_eq_pi (O : Type*) [Countable O] [MeasurableSpace O]
    [MeasurableSingletonClass O] :
    (⨆ k : ℕ, prefixFiltration O k) = (MeasurableSpace.pi : MeasurableSpace (ℕ → O)) := by
  refine le_antisymm (iSup_le fun k ↦ (prefixFiltration O).le k) ?_
  conv_lhs => rw [← generateFrom_cylinderAlgebra_eq_pi O]
  refine MeasurableSpace.generateFrom_le ?_
  rintro S ⟨k, K, _, rfl⟩
  have hS : (⋃ b ∈ K, cylinderSet b.1) =
      (fun x : ℕ → O ↦ pathPrefix x k) ⁻¹' (Subtype.val '' K) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_image, mem_cylinderSet_iff]
    constructor
    · rintro ⟨b, hbK, hxb⟩
      refine ⟨b, hbK, ?_⟩
      rw [b.2] at hxb
      exact hxb.symm
    · rintro ⟨b, hbK, hxb⟩
      refine ⟨b, hbK, ?_⟩
      rw [b.2]
      exact hxb.symm
  rw [hS]
  have hm : @MeasurableSet (ℕ → O) (prefixFiltration O k)
      ((fun x : ℕ → O ↦ pathPrefix x k) ⁻¹' (Subtype.val '' K)) :=
    ⟨Subtype.val '' K, trivial, rfl⟩
  exact le_iSup (fun i ↦ prefixFiltration O i) k _ hm

private theorem ratio_ae_eq_condExp_prefixFiltration [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (c : List O) (k : ℕ) :
    (fun x : ℕ → O ↦
        futureDist P X c (pathPrefix x k) / futureDist P X [] (pathPrefix x k))
      =ᵐ[cylinderMeasure P X hstat []]
      (cylinderMeasure P X hstat [])[futureDensity P X hstat c | prefixFiltration O k] := by
  let μ_ε := cylinderMeasure P X hstat []
  let ℱ := prefixFiltration O
  let g_k : (ℕ → O) → ℝ := fun x ↦
    futureDist P X c (pathPrefix x k) / futureDist P X [] (pathPrefix x k)
  have _ : IsFiniteMeasure (μ_ε.trim (ℱ.le k)) := ⟨by simp⟩
  have hpref_meas : @Measurable (ℕ → O) (List O) (ℱ k) ⊤ (fun x ↦ pathPrefix x k) :=
    @Measurable.of_comap_le (ℕ → O) (List O) (ℱ k) ⊤ _ le_rfl
  have hlist_meas : @Measurable (List O) ℝ ⊤ _
      (fun w : List O ↦ futureDist P X c w / futureDist P X [] w) := fun _ _ ↦ trivial
  have hg_sm : StronglyMeasurable[ℱ k] g_k :=
    (hlist_meas.stronglyMeasurable.comp_measurable hpref_meas)
  have hg_int : Integrable g_k μ_ε := by
    refine Integrable.of_bound (hg_sm.mono (ℱ.le k)).aestronglyMeasurable
      (if wordProb P X c = 0 then 0 else 1 / wordProb P X c) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (futureDist_div_futureDist_nil_nonneg P X c (pathPrefix x k))]
    exact futureDist_div_futureDist_nil_le hstat c (pathPrefix x k)
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) (integrable_futureDensity P X hstat c)
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable
  rcases hs with ⟨T, _, rfl⟩
  let K : Set {u : List O // u.length = k} := {w | w.1 ∈ T}
  have hs_eq : (fun x : ℕ → O ↦ pathPrefix x k) ⁻¹' T =
      ⋃ w : K, cylinderSet w.1.1 := by
    rw [preimage_pathPrefix_eq_biUnion, Set.biUnion_eq_iUnion]
  have hm_cyl : ∀ w : K, MeasurableSet (cylinderSet w.1.1) := fun w ↦
    measurableSet_cylinderSet w.1.1
  have hdisj : Pairwise (Disjoint on fun w : K ↦ cylinderSet w.1.1) := fun w₁ w₂ hne ↦
    disjoint_cylinderSet_of_ne_of_length_eq (w₁.1.2.trans w₂.1.2.symm)
      fun heq ↦ hne (Subtype.ext (Subtype.ext heq))
  rw [hs_eq, integral_iUnion hm_cyl hdisj hg_int.integrableOn,
    integral_iUnion hm_cyl hdisj (integrable_futureDensity P X hstat c).integrableOn]
  refine tsum_congr fun w ↦ ?_
  have hconst : EqOn g_k (fun _ ↦ futureDist P X c w.1.1 / futureDist P X [] w.1.1)
      (cylinderSet w.1.1) := by
    intro x hx
    rw [mem_cylinderSet_iff] at hx
    have hpx : pathPrefix x k = w.1.1 := by simpa [w.1.2] using hx
    simp [g_k, hpx]
  rw [setIntegral_congr_fun (measurableSet_cylinderSet w.1.1) hconst, setIntegral_const,
    smul_eq_mul, cylinderMeasure_real_cylinderSet, setIntegral_futureDensity_cylinderSet]
  by_cases hw : futureDist P X [] w.1.1 = 0
  · have hzero : futureDist P X c w.1.1 = 0 := by
      have hwp : wordProb P X w.1.1 = 0 := by rwa [← hstat.futureDist_nil_left]
      exact apply_eq_zero_of_wordProb_eq_zero hstat (futureDistVec P X c) hwp
    simp [hw, hzero]
  · rw [mul_comm, div_mul_cancel₀ _ hw]

/-- By Lévy's upward martingale convergence theorem, for every stationary discrete-time process over
a countable alphabet `O` and every finite word `c`, the density ratio `g_c(x^k) / g_ε(x^k)`
converges `μ_ε`-almost everywhere to `futureDensity P X hstat c x`. -/
theorem tendsto_futureDist_ratio_ae_futureDensity_of_stationary [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (c : List O) :
    ∀ᵐ x ∂(cylinderMeasure P X hstat []),
      Tendsto (fun k : ℕ ↦
        futureDist P X c (pathPrefix x k) / futureDist P X [] (pathPrefix x k))
        atTop (nhds (futureDensity P X hstat c x)) := by
  let μ_ε := cylinderMeasure P X hstat []
  let ℱ := prefixFiltration O
  have hsm : StronglyMeasurable[⨆ k : ℕ, ℱ k] (futureDensity P X hstat c) := by
    rw [iSup_prefixFiltration_eq_pi]
    exact (measurable_futureDensity P X hstat c).stronglyMeasurable
  have ht := (integrable_futureDensity P X hstat c).tendsto_ae_condExp hsm
  have hae : ∀ k : ℕ, ∀ᵐ x ∂μ_ε,
      (μ_ε[futureDensity P X hstat c | ℱ k]) x =
        futureDist P X c (pathPrefix x k) / futureDist P X [] (pathPrefix x k) :=
    fun k ↦ (ratio_ae_eq_condExp_prefixFiltration P X hstat c k).symm
  rw [← ae_all_iff] at hae
  filter_upwards [ht, hae] with x hxt hxeq
  exact hxt.congr hxeq

/-- Every stationary discrete-time process over a countable alphabet satisfies
`HasDensityRatioLimit` unconditionally. -/
theorem hasDensityRatioLimit_of_stationary [MeasurableSpace O] [Countable O]
    [MeasurableSingletonClass O] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) :
    HasDensityRatioLimit P X hstat := fun c ↦ by
  filter_upwards [tendsto_futureDist_ratio_ae_futureDensity_of_stationary P X hstat c] with x hx
  exact ⟨futureDensity P X hstat c x, hx⟩

end DensityRatioLimit

/-! ### Approximation Theorems for Densities and Inner Products -/

section ApproximationTheorems

variable {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [Countable O]
  [MeasurableSingletonClass O]

private theorem setIntegral_prefixRatio_cylinderSet (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (c b : List O) {k : ℕ}
    (hk : b.length ≤ k) :
    ∫ x in cylinderSet b,
      (futureDist P X c (pathPrefix x k) / futureDist P X [] (pathPrefix x k))
      ∂(cylinderMeasure P X hstat []) = futureDist P X c b := by
  let μ_ε := cylinderMeasure P X hstat []
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  let f_k : (ℕ → O) → ℝ := fun x ↦
    futureDist P X c (pathPrefix x (b.length + d)) /
      futureDist P X [] (pathPrefix x (b.length + d))
  have hc_int : Integrable f_k μ_ε := by
    refine Integrable.of_bound
      (measurable_comp_pathPrefix (fun w ↦ futureDist P X c w / futureDist P X [] w)
        (b.length + d)).aestronglyMeasurable
      (if wordProb P X c = 0 then 0 else 1 / wordProb P X c) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg
      (futureDist_div_futureDist_nil_nonneg P X c (pathPrefix x (b.length + d)))]
    exact futureDist_div_futureDist_nil_le hstat c (pathPrefix x (b.length + d))
  have hunion : cylinderSet b =
      ⋃ w : {u : List O // u.length = d}, cylinderSet (b ++ w.1) := by
    ext x
    simp only [Set.mem_iUnion, mem_cylinderSet_iff]
    constructor
    · intro hxb
      refine ⟨⟨List.ofFn (fun i : Fin d ↦ x (b.length + i.1)), List.length_ofFn⟩, ?_⟩
      have hlen : (b ++ List.ofFn (fun i : Fin d ↦ x (b.length + i.1))).length =
          b.length + d := by
        simp
      dsimp only
      rw [hlen]
      apply List.ext_getElem
      · simp [length_pathPrefix, hlen]
      · intro i hi₁ hi₂
        have hlt : i < b.length + d := by simpa [length_pathPrefix] using hi₁
        rw [pathPrefix_getElem x (b.length + d) hlt]
        by_cases hbi : i < b.length
        · have hbget : b[i]'hbi = x i := by
            have h := congrArg (fun l : List O ↦ l[i]?) hxb
            have hbi' : i < (pathPrefix x b.length).length := by
              simpa [length_pathPrefix] using hbi
            rw [List.getElem?_eq_getElem hbi', List.getElem?_eq_getElem hbi,
              pathPrefix_getElem x b.length hbi] at h
            exact (Option.some.inj h).symm
          rw [List.getElem_append_left hbi, hbget]
        · have hge : b.length ≤ i := Nat.le_of_not_lt hbi
          rw [List.getElem_append_right hge]
          simp [Nat.add_sub_cancel' hge]
    · rintro ⟨w, hxw⟩
      exact cylinderSet_subset_of_prefix (List.prefix_append b w.1) hxw
  have hdisj : Pairwise (Disjoint on fun w : {u : List O // u.length = d} ↦
      cylinderSet (b ++ w.1)) := fun w₁ w₂ hne ↦ by
    refine disjoint_cylinderSet_of_ne_of_length_eq ?_ fun heq ↦
        hne (Subtype.ext (List.append_cancel_left heq))
    rw [List.length_append, List.length_append, w₁.2, w₂.2]
  have hm : ∀ w : {u : List O // u.length = d}, MeasurableSet (cylinderSet (b ++ w.1)) :=
    fun w ↦ measurableSet_cylinderSet (b ++ w.1)
  rw [hunion, integral_iUnion hm hdisj hc_int.integrableOn]
  have hterm : ∀ w : {u : List O // u.length = d},
      ∫ x in cylinderSet (b ++ w.1), f_k x ∂μ_ε = futureDist P X c (b ++ w.1) := fun w ↦ by
    have hconst : EqOn f_k (fun _ ↦ futureDist P X c (b ++ w.1) / futureDist P X [] (b ++ w.1))
        (cylinderSet (b ++ w.1)) := fun x hx ↦ by
      rw [mem_cylinderSet_iff] at hx
      have hpx : pathPrefix x (b.length + d) = b ++ w.1 := by simpa [w.2] using hx
      simp [f_k, hpx]
    rw [setIntegral_congr_fun (measurableSet_cylinderSet (b ++ w.1)) hconst, setIntegral_const,
      smul_eq_mul, cylinderMeasure_real_cylinderSet]
    by_cases hw : futureDist P X [] (b ++ w.1) = 0
    · have hzero : futureDist P X c (b ++ w.1) = 0 :=
        apply_eq_zero_of_futureDist_nil_eq_zero hstat (futureDistVec P X c) hw
      simp [hw, hzero]
    · rw [mul_comm, div_mul_cancel₀ _ hw]
  simp_rw [hterm]
  by_cases hc : wordProb P X c = 0
  · simp [futureDist_of_wordProb_eq_zero P X hc]
  · have hsum : HasSum (fun w : {u : List O // u.length = d} ↦ futureDist P X c (b ++ w.1))
        (futureDist P X c b) := by
      have hdiv := (hasSum_wordProb_append_length (P := P) hstat.measurable_coord
        (c ++ b) d).div_const (wordProb P X c)
      have hcongr : (fun w : {u : List O // u.length = d} ↦
          wordProb P X ((c ++ b) ++ w.1) / wordProb P X c) =
          fun w : {u : List O // u.length = d} ↦ futureDist P X c (b ++ w.1) := by
        ext w
        rw [List.append_assoc, ← hstat.futureDist_eq_div c (b ++ w.1)]
      rw [hcongr, ← hstat.futureDist_eq_div c b] at hdiv
      exact hdiv
    exact hsum.tsum_eq

/-- Almost-everywhere approximation of the basis density `γ(g_c)` by `g_c(b^k) / g_ε(b^k)` under
the standing density-ratio limit assumption. -/
theorem approx_futureDensity_ae (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (hlim : HasDensityRatioLimit P X hstat) (c : List O) :
    ∀ᵐ b ∂(cylinderMeasure P X hstat []),
      Tendsto (fun k : ℕ ↦
        futureDist P X c (pathPrefix b k) / futureDist P X [] (pathPrefix b k))
        atTop (nhds (futureDensity P X hstat c b)) := by
  classical
  let μ_ε := cylinderMeasure P X hstat []
  let μ_c := cylinderMeasure P X hstat c
  by_cases hc : wordProb P X c = 0
  · refine Eventually.of_forall fun b ↦ ?_
    simp [futureDist_of_wordProb_eq_zero P X hc, futureDensity_of_wordProb_eq_zero P X hstat hc]
  · let r : List O → ℝ := fun w ↦ futureDist P X c w / futureDist P X [] w
    let f_k : ℕ → (ℕ → O) → ℝ := fun k x ↦ r (pathPrefix x k)
    let f : (ℕ → O) → ℝ := fun x ↦
      if h : ∃ L : ℝ, Tendsto (fun k : ℕ ↦ f_k k x) atTop (nhds L) then h.choose else 0
    have hf_lim : ∀ᵐ x ∂μ_ε, Tendsto (fun k : ℕ ↦ f_k k x) atTop (nhds (f x)) := by
      filter_upwards [hlim c] with x hx
      dsimp only [f]
      rw [dite_eq_left hx]
      exact hx.choose_spec
    have hf_meas : AEStronglyMeasurable f μ_ε :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun k ↦ (measurable_comp_pathPrefix r k).aestronglyMeasurable) hf_lim
    have hbound : ∀ k x, ‖f_k k x‖ ≤ 1 / wordProb P X c := fun k x ↦ by
      rw [Real.norm_of_nonneg (futureDist_div_futureDist_nil_nonneg P X c (pathPrefix x k))]
      simpa [hc] using futureDist_div_futureDist_nil_le hstat c (pathPrefix x k)
    have hf_bound : ∀ᵐ x ∂μ_ε, ‖f x‖ ≤ 1 / wordProb P X c := by
      filter_upwards [hf_lim] with x hx
      exact le_of_tendsto hx.norm (Eventually.of_forall fun k ↦ hbound k x)
    have hf_int : Integrable f μ_ε :=
      Integrable.of_bound hf_meas (1 / wordProb P X c) hf_bound
    have hf_nonneg : 0 ≤ᵐ[μ_ε] f := by
      filter_upwards [hf_lim] with x hx
      exact ge_of_tendsto hx
        (Eventually.of_forall fun k ↦ futureDist_div_futureDist_nil_nonneg P X c (pathPrefix x k))
    have halg : ∀ B ∈ cylinderAlgebra O, ∫ x in B, f x ∂μ_ε = μ_c.real B := by
      rintro B ⟨n, K, _, rfl⟩
      have h_dct : Tendsto (fun k : ℕ ↦ ∫ x in ⋃ b ∈ K, cylinderSet b.1, f_k k x ∂μ_ε)
          atTop (nhds (∫ x in ⋃ b ∈ K, cylinderSet b.1, f x ∂μ_ε)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1 / wordProb P X c)
          (fun k ↦ (measurable_comp_pathPrefix r k).aestronglyMeasurable.restrict)
          (integrableOn_const (measure_ne_top μ_ε _))
          (fun k ↦ Eventually.of_forall fun x ↦ hbound k x) ?_
        exact ae_restrict_of_ae hf_lim
      have h_const : ∀ k ≥ n, ∫ x in ⋃ b ∈ K, cylinderSet b.1, f_k k x ∂μ_ε =
          μ_c.real (⋃ b ∈ K, cylinderSet b.1) := by
        intro k hk
        have hdisj : Pairwise (Disjoint on fun b : K ↦ cylinderSet b.1.1) := fun b₁ b₂ hne ↦
          disjoint_cylinderSet_of_ne_of_length_eq (b₁.1.2.trans b₂.1.2.symm)
            fun heq ↦ hne (Subtype.ext (Subtype.ext heq))
        have hm_b : ∀ b : K, MeasurableSet (cylinderSet b.1.1) := fun b ↦
          measurableSet_cylinderSet b.1.1
        have hfk_int : Integrable (f_k k) μ_ε :=
          Integrable.of_bound (measurable_comp_pathPrefix r k).aestronglyMeasurable
            (1 / wordProb P X c) (Eventually.of_forall fun x ↦ hbound k x)
        rw [Set.biUnion_eq_iUnion, integral_iUnion hm_b hdisj hfk_int.integrableOn]
        have h_lhs : (∑' b : K, ∫ x in cylinderSet b.1.1, f_k k x ∂μ_ε) =
            ∑' b : K, futureDist P X c b.1.1 := tsum_congr fun b ↦
          setIntegral_prefixRatio_cylinderSet P X hstat c b.1.1 (by simpa [b.1.2] using hk)
        have hmeas_union : μ_c (⋃ b : K, cylinderSet b.1.1) =
            ∑' b : K, μ_c (cylinderSet b.1.1) := measure_iUnion hdisj hm_b
        have hne_top : ∑' b : K, μ_c (cylinderSet b.1.1) ≠ ∞ := by
          rw [← hmeas_union]
          exact measure_ne_top μ_c _
        have h_rhs : μ_c.real (⋃ b : K, cylinderSet b.1.1) =
            ∑' b : K, futureDist P X c b.1.1 := by
          rw [Measure.real, hmeas_union, ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hne_top)]
          exact tsum_congr fun b ↦ by
            rw [← Measure.real_def, cylinderMeasure_real_cylinderSet]
        exact h_lhs.trans h_rhs.symm
      have h_ev : Tendsto (fun k : ℕ ↦ ∫ x in ⋃ b ∈ K, cylinderSet b.1, f_k k x ∂μ_ε)
          atTop (nhds (μ_c.real (⋃ b ∈ K, cylinderSet b.1))) :=
        tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun k hk ↦ (h_const k hk).symm⟩)
      exact tendsto_nhds_unique h_dct h_ev
    let ν := μ_ε.withDensity (fun x ↦ ENNReal.ofReal (f x))
    have hfin_ν : IsFiniteMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg]
      exact ENNReal.ofReal_lt_top⟩
    have hagree : ∀ B ∈ cylinderAlgebra O, ν B = μ_c B := fun B hB ↦ by
      have hmB := measurableSet_of_mem_cylinderAlgebra hB
      rw [withDensity_apply _ hmB,
        ← ofReal_integral_eq_lintegral_ofReal hf_int.restrict (ae_restrict_of_ae hf_nonneg),
        halg B hB, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ_c B)]
    have hν_eq : ν = μ_c := ext_of_generate_finite (cylinderAlgebra O)
      (generateFrom_cylinderAlgebra_eq_pi O).symm
      (isBooleanSetAlgebra_cylinderAlgebra O).isPiSystem
      hagree (hagree Set.univ (univ_mem_cylinderAlgebra O))
    have hall : ∀ A : Set (ℕ → O), MeasurableSet A →
        ∫ x in A, f x ∂μ_ε = μ_c.real A := fun A hA ↦ by
      have hA_eq := congrArg (fun μ : Measure (ℕ → O) ↦ μ A) hν_eq
      rw [withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hf_int.restrict
        (ae_restrict_of_ae hf_nonneg)] at hA_eq
      have hnonneg : 0 ≤ ∫ x in A, f x ∂μ_ε := setIntegral_nonneg_of_ae hf_nonneg
      rw [Measure.real]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ_c A)] at hA_eq
      exact (ENNReal.ofReal_eq_ofReal_iff hnonneg ENNReal.toReal_nonneg).mp hA_eq
    have hae_eq : f =ᵐ[μ_ε] futureDensity P X hstat c :=
      ae_eq_futureDensity_of_setIntegral_eq P X hstat c hf_int hall
    filter_upwards [hf_lim, hae_eq] with x hx heq
    rwa [heq] at hx

/-- Part (i) of the approximation theorem: under `HasDensityRatioLimit`, for every `g ∈ G`,
`g(b^k) / g_ε(b^k) → γ(g)(b)` as `k → ∞` for `μ_ε`-almost every `b : ℕ → O`. -/
theorem approx_futureRep_ae (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (hlim : HasDensityRatioLimit P X hstat)
    (g : FutureDistSpace P X) :
    ∀ᵐ b ∂(cylinderMeasure P X hstat []),
      Tendsto (fun k : ℕ ↦
        (g : List O → ℝ) (pathPrefix b k) / futureDist P X [] (pathPrefix b k))
        atTop (nhds (futureRep P X hstat g b)) := by
  let μ_ε := cylinderMeasure P X hstat []
  have hspan : ∀ (f : List O → ℝ) (hf : f ∈ FutureDistSpace P X),
      ∀ᵐ b ∂μ_ε, Tendsto (fun k : ℕ ↦ f (pathPrefix b k) / futureDist P X [] (pathPrefix b k))
        atTop (nhds (futureRep P X hstat ⟨f, hf⟩ b)) := by
    intro f hf
    rw [futureDistSpace_def] at hf
    induction hf using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨c, rfl⟩
      filter_upwards [approx_futureDensity_ae P X hstat hlim c,
        futureRep_ae_eq_futureDensity P X hstat c] with b hlim_b hrep_b
      rwa [show (⟨futureDist P X c, _⟩ : FutureDistSpace P X) = futureDistVec P X c from rfl,
        hrep_b]
    | zero =>
      have h0 : futureRep P X hstat 0 =ᵐ[μ_ε] 0 := by
        rw [futureRep_def, map_zero]
        exact Lp.coeFn_zero ℝ 2 μ_ε
      filter_upwards [h0] with b hb
      rw [show (⟨0, Submodule.zero_mem _⟩ : FutureDistSpace P X) = 0 from rfl, hb]
      simp
    | add u v hu hv ihu ihv =>
      let gu : FutureDistSpace P X := ⟨u, hu⟩
      let gv : FutureDistSpace P X := ⟨v, hv⟩
      filter_upwards [ihu hu, ihv hv, futureRep_add_ae_eq P X hstat gu gv] with b hbu hbv hadd
      rw [show (⟨u + v, _⟩ : FutureDistSpace P X) = gu + gv from rfl, hadd]
      simpa [add_div] using hbu.add hbv
    | smul r u hu ihu =>
      let gu : FutureDistSpace P X := ⟨u, hu⟩
      filter_upwards [ihu hu, futureRep_smul_ae_eq P X hstat r gu] with b hbu hsmul
      rw [show (⟨r • u, _⟩ : FutureDistSpace P X) = r • gu from rfl, hsmul]
      simpa [smul_eq_mul, mul_div_assoc] using hbu.const_mul r
  exact hspan g.1 g.2

/-- Unconditional form of Part (i) for every stationary process over a countable alphabet. -/
theorem approx_futureRep_ae_of_stationary (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (g : FutureDistSpace P X) :
    ∀ᵐ b ∂(cylinderMeasure P X hstat []),
      Tendsto (fun k : ℕ ↦
        (g : List O → ℝ) (pathPrefix b k) / futureDist P X [] (pathPrefix b k))
        atTop (nhds (futureRep P X hstat g b)) :=
  approx_futureRep_ae P X hstat (hasDensityRatioLimit_of_stationary P X hstat) g

/-- Summability of the level-`n` inner product approximants
`g₁(a) * g₂(a) / g_ε(a)` over `a ∈ O^n`. -/
theorem summable_futureDist_mul_div (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (g₁ g₂ : FutureDistSpace P X) (n : ℕ) :
    Summable (fun a : {w : List O // w.length = n} ↦
      (g₁ : List O → ℝ) a.1 * (g₂ : List O → ℝ) a.1 / futureDist P X [] a.1) := by
  obtain ⟨C₁, hC₁, hg₁⟩ := exists_bound_abs_div_futureDist_nil hstat g₁
  obtain ⟨C₂, hC₂, hg₂⟩ := exists_bound_abs_div_futureDist_nil hstat g₂
  have hsum_nil : Summable (fun a : {w : List O // w.length = n} ↦
      (C₁ * C₂) * futureDist P X [] a.1) :=
    (hstat.hasSum_futureDist_length [] n).summable.mul_left (C₁ * C₂)
  refine Summable.of_norm_bounded hsum_nil fun a ↦ ?_
  rw [Real.norm_eq_abs]
  by_cases ha : futureDist P X [] a.1 = 0
  · simp [ha]
  · have hpos : 0 < futureDist P X [] a.1 :=
      lt_of_le_of_ne (futureDist_nonneg P X [] a.1) (Ne.symm ha)
    have hsplit : (g₁ : List O → ℝ) a.1 * (g₂ : List O → ℝ) a.1 / futureDist P X [] a.1 =
        ((g₁ : List O → ℝ) a.1 / futureDist P X [] a.1) *
          ((g₂ : List O → ℝ) a.1 / futureDist P X [] a.1) * futureDist P X [] a.1 := by
      field_simp [ha]
    rw [hsplit, abs_mul, abs_mul, abs_of_nonneg hpos.le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hg₁ a.1) (hg₂ a.1) (abs_nonneg _) hC₁) hpos.le

/-- Summability of the level-`n` inner product approximants restricted to words with
`g_ε(a) ≠ 0`. -/
theorem summable_futureDist_mul_div_nonzero (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (g₁ g₂ : FutureDistSpace P X) (n : ℕ) :
    Summable (fun a : {w : List O // w.length = n ∧ futureDist P X [] w ≠ 0} ↦
      (g₁ : List O → ℝ) a.1 * (g₂ : List O → ℝ) a.1 / futureDist P X [] a.1) := by
  let e : {w : List O // w.length = n ∧ futureDist P X [] w ≠ 0} →
      {w : List O // w.length = n} := fun a ↦ ⟨a.1, a.2.1⟩
  have hinj : Function.Injective e := fun a b h ↦
    Subtype.ext (congrArg (Subtype.val : {w : List O // w.length = n} → List O) h)
  exact (summable_futureDist_mul_div P X hstat g₁ g₂ n).comp_injective hinj

omit [MeasurableSpace O] [Countable O] [MeasurableSingletonClass O] in
/-- Equivalence between the full level-`n` sum and the nonzero-probability restricted sum. -/
theorem tsum_futureDist_mul_div_eq_nonzero (P : Measure Ω) (X : ℤ → Ω → O)
    (g₁ g₂ : FutureDistSpace P X) (n : ℕ) :
    (∑' a : {w : List O // w.length = n},
        (g₁ : List O → ℝ) a.1 * (g₂ : List O → ℝ) a.1 / futureDist P X [] a.1) =
      ∑' a : {w : List O // w.length = n ∧ futureDist P X [] w ≠ 0},
        (g₁ : List O → ℝ) a.1 * (g₂ : List O → ℝ) a.1 / futureDist P X [] a.1 := by
  let ι := {w : List O // w.length = n}
  let ι' := {w : List O // w.length = n ∧ futureDist P X [] w ≠ 0}
  let f : ι → ℝ := fun a ↦
    (g₁ : List O → ℝ) a.1 * (g₂ : List O → ℝ) a.1 / futureDist P X [] a.1
  let e : ι' → ι := fun a ↦ ⟨a.1, a.2.1⟩
  have hinj : Function.Injective e := fun a b h ↦
    Subtype.ext (congrArg (Subtype.val : ι → List O) h)
  have hsupp : Function.support f ⊆ Set.range e := by
    intro a ha
    have hfa : f a ≠ 0 := Function.mem_support.mp ha
    have hne : futureDist P X [] a.1 ≠ 0 := by
      intro hzero
      apply hfa
      simp [f, hzero]
    exact ⟨⟨a.1, a.2, hne⟩, Subtype.ext rfl⟩
  exact (Function.Injective.tsum_eq hinj hsupp).symm

/-- Part (ii) of the approximation theorem: under `HasDensityRatioLimit`, the inner product
`futureInner P X hstat g₁ g₂` is the limit as `n → ∞` of
`∑' a ∈ O^n, g₁(a) g₂(a) / g_ε(a)`. -/
theorem approx_futureInner_tendsto (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (hlim : HasDensityRatioLimit P X hstat)
    (g₁ g₂ : FutureDistSpace P X) :
    Tendsto (fun n : ℕ ↦ ∑' a : {w : List O // w.length = n},
        (g₁ : List O → ℝ) a.1 * (g₂ : List O → ℝ) a.1 / futureDist P X [] a.1)
      atTop (nhds (futureInner P X hstat g₁ g₂)) := by
  let μ_ε := cylinderMeasure P X hstat []
  obtain ⟨C₁, hC₁, hg₁⟩ := exists_bound_abs_div_futureDist_nil hstat g₁
  obtain ⟨C₂, hC₂, hg₂⟩ := exists_bound_abs_div_futureDist_nil hstat g₂
  let r : List O → ℝ := fun w ↦
    ((g₁ : List O → ℝ) w / futureDist P X [] w) *
      ((g₂ : List O → ℝ) w / futureDist P X [] w)
  let f_n : ℕ → (ℕ → O) → ℝ := fun n x ↦ r (pathPrefix x n)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (f_n n) μ_ε := fun n ↦
    (measurable_comp_pathPrefix r n).aestronglyMeasurable
  have hbound : ∀ (n : ℕ) (x : ℕ → O), ‖f_n n x‖ ≤ C₁ * C₂ := fun n x ↦ by
    dsimp only [f_n, r]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hg₁ (pathPrefix x n)) (hg₂ (pathPrefix x n)) (abs_nonneg _) hC₁
  have h_ae : ∀ᵐ x ∂μ_ε, Tendsto (fun n : ℕ ↦ f_n n x) atTop
      (nhds (futureRep P X hstat g₁ x * futureRep P X hstat g₂ x)) := by
    filter_upwards [approx_futureRep_ae P X hstat hlim g₁,
      approx_futureRep_ae P X hstat hlim g₂] with x hx₁ hx₂
    exact hx₁.mul hx₂
  have hdct : Tendsto (fun n : ℕ ↦ ∫ x, f_n n x ∂μ_ε) atTop
      (nhds (∫ x, futureRep P X hstat g₁ x * futureRep P X hstat g₂ x ∂μ_ε)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C₁ * C₂) hmeas
      (integrable_const (C₁ * C₂)) (fun n ↦ Eventually.of_forall fun x ↦ hbound n x) h_ae
  rw [← futureInner_eq_integral P X hstat g₁ g₂] at hdct
  have hint_eq : ∀ n : ℕ, ∫ x, f_n n x ∂μ_ε = ∑' a : {w : List O // w.length = n},
      (g₁ : List O → ℝ) a.1 * (g₂ : List O → ℝ) a.1 / futureDist P X [] a.1 := fun n ↦ by
    have hfn_int : Integrable (f_n n) μ_ε :=
      Integrable.of_bound (hmeas n) (C₁ * C₂) (Eventually.of_forall fun x ↦ hbound n x)
    have hdisj : Pairwise (Disjoint on fun a : {w : List O // w.length = n} ↦
        cylinderSet a.1) := fun a₁ a₂ hne ↦
      disjoint_cylinderSet_of_ne_of_length_eq (a₁.2.trans a₂.2.symm)
        fun heq ↦ hne (Subtype.ext heq)
    have hm : ∀ a : {w : List O // w.length = n}, MeasurableSet (cylinderSet a.1) :=
      fun a ↦ measurableSet_cylinderSet a.1
    rw [← setIntegral_univ, ← iUnion_cylinderSet_length O n,
      integral_iUnion hm hdisj hfn_int.integrableOn]
    refine tsum_congr fun a ↦ ?_
    have hconst : EqOn (f_n n) (fun _ ↦
        ((g₁ : List O → ℝ) a.1 / futureDist P X [] a.1) *
          ((g₂ : List O → ℝ) a.1 / futureDist P X [] a.1)) (cylinderSet a.1) := fun x hx ↦ by
      rw [mem_cylinderSet_iff] at hx
      have hpx : pathPrefix x n = a.1 := by simpa [a.2] using hx
      simp [f_n, r, hpx]
    rw [setIntegral_congr_fun (measurableSet_cylinderSet a.1) hconst, setIntegral_const,
      smul_eq_mul, cylinderMeasure_real_cylinderSet]
    by_cases ha : futureDist P X [] a.1 = 0
    · simp [ha]
    · field_simp [ha]
  simpa [hint_eq] using hdct

/-- Nonzero-word-restricted form of `approx_futureInner_tendsto`. -/
theorem approx_futureInner_tendsto_nonzero (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (hlim : HasDensityRatioLimit P X hstat)
    (g₁ g₂ : FutureDistSpace P X) :
    Tendsto (fun n : ℕ ↦ ∑' a : {w : List O // w.length = n ∧ futureDist P X [] w ≠ 0},
        (g₁ : List O → ℝ) a.1 * (g₂ : List O → ℝ) a.1 / futureDist P X [] a.1)
      atTop (nhds (futureInner P X hstat g₁ g₂)) :=
  (approx_futureInner_tendsto P X hstat hlim g₁ g₂).congr
    fun n ↦ tsum_futureDist_mul_div_eq_nonzero P X g₁ g₂ n

/-- `FutureDistL2` inner product form of Part (ii). -/
theorem approx_innerL2_tendsto (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (hlim : HasDensityRatioLimit P X hstat)
    (g₁ g₂ : FutureDistL2 P X hstat) :
    Tendsto (fun n : ℕ ↦ ∑' a : {w : List O // w.length = n},
        (g₁.toFutureDistSpace : List O → ℝ) a.1 * (g₂.toFutureDistSpace : List O → ℝ) a.1 /
          futureDist P X [] a.1)
      atTop (nhds ⟪g₁, g₂⟫_ℝ) := by
  rw [FutureDistL2.inner_eq_futureInner]
  exact approx_futureInner_tendsto P X hstat hlim g₁.toFutureDistSpace g₂.toFutureDistSpace

/-- Unconditional form of Part (ii) for every stationary process over a countable alphabet. -/
theorem approx_futureInner_tendsto_of_stationary (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (g₁ g₂ : FutureDistSpace P X) :
    Tendsto (fun n : ℕ ↦ ∑' a : {w : List O // w.length = n},
        (g₁ : List O → ℝ) a.1 * (g₂ : List O → ℝ) a.1 / futureDist P X [] a.1)
      atTop (nhds (futureInner P X hstat g₁ g₂)) :=
  approx_futureInner_tendsto P X hstat (hasDensityRatioLimit_of_stationary P X hstat) g₁ g₂

/-- Summability of the OOM evaluation ratios `σ(t_{ca} g_ε) σ(t_{da} g_ε) / σ(t_a g_ε)` over
`a ∈ O^n`. -/
theorem summable_evalEmpty_obsOpWord_mul_div (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (c d : List O) (n : ℕ) :
    Summable (fun a : {w : List O // w.length = n} ↦
      (evalEmpty P X (obsOpWord P X hstat (c ++ a.1) (futureDistVec P X [])) *
        evalEmpty P X (obsOpWord P X hstat (d ++ a.1) (futureDistVec P X []))) /
        evalEmpty P X (obsOpWord P X hstat a.1 (futureDistVec P X []))) := by
  have hcongr : (fun a : {w : List O // w.length = n} ↦
      (evalEmpty P X (obsOpWord P X hstat (c ++ a.1) (futureDistVec P X [])) *
        evalEmpty P X (obsOpWord P X hstat (d ++ a.1) (futureDistVec P X []))) /
        evalEmpty P X (obsOpWord P X hstat a.1 (futureDistVec P X []))) =
      fun a : {w : List O // w.length = n} ↦
        (wordProb P X c * wordProb P X d) *
          ((futureDistVec P X c : List O → ℝ) a.1 * (futureDistVec P X d : List O → ℝ) a.1 /
            futureDist P X [] a.1) := by
    ext a
    simp only [← fundamental_theorem_oom, coe_futureDistVec, hstat.futureDist_nil_left,
      hstat.futureDist_eq_div]
    by_cases hc : wordProb P X c = 0
    · have hca : wordProb P X (c ++ a.1) = 0 :=
        le_antisymm ((wordProb_append_le_left P X c a.1).trans hc.le) (wordProb_nonneg P X _)
      simp [hc, hca]
    · by_cases hd : wordProb P X d = 0
      · have hda : wordProb P X (d ++ a.1) = 0 :=
          le_antisymm ((wordProb_append_le_left P X d a.1).trans hd.le) (wordProb_nonneg P X _)
        simp [hd, hda]
      · by_cases ha : wordProb P X a.1 = 0
        · simp [ha]
        · field_simp [hc, hd, ha]
  rw [hcongr]
  have hsum := summable_futureDist_mul_div P X hstat
    (futureDistVec P X c) (futureDistVec P X d) n
  exact hsum.mul_left (wordProb P X c * wordProb P X d)

/-- Part (iii) of the approximation theorem: when `P(c) ≠ 0` and `P(d) ≠ 0`, `⟨g_c, g_d⟩` equals
`(σ(t_c g_ε) σ(t_d g_ε))⁻¹ lim_{n → ∞} ∑' a ∈ O^n, σ(t_{ca} g_ε) σ(t_{da} g_ε) / σ(t_a g_ε)`. -/
theorem approx_futureInner_futureDistVec (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (hlim : HasDensityRatioLimit P X hstat) {c d : List O}
    (hc : wordProb P X c ≠ 0) (hd : wordProb P X d ≠ 0) :
    Tendsto (fun n : ℕ ↦
        (1 / (evalEmpty P X (obsOpWord P X hstat c (futureDistVec P X [])) *
          evalEmpty P X (obsOpWord P X hstat d (futureDistVec P X [])))) *
          ∑' a : {w : List O // w.length = n},
            (evalEmpty P X (obsOpWord P X hstat (c ++ a.1) (futureDistVec P X [])) *
              evalEmpty P X (obsOpWord P X hstat (d ++ a.1) (futureDistVec P X []))) /
              evalEmpty P X (obsOpWord P X hstat a.1 (futureDistVec P X [])))
      atTop (nhds (futureInner P X hstat (futureDistVec P X c) (futureDistVec P X d))) := by
  have hconv :=
    approx_futureInner_tendsto P X hstat hlim (futureDistVec P X c) (futureDistVec P X d)
  refine hconv.congr fun n ↦ ?_
  simp_rw [← fundamental_theorem_oom, coe_futureDistVec, hstat.futureDist_nil_left,
    hstat.futureDist_eq_div]
  have hterm : ∀ a : {w : List O // w.length = n},
      (1 / (wordProb P X c * wordProb P X d)) *
        (wordProb P X (c ++ a.1) * wordProb P X (d ++ a.1) / wordProb P X a.1) =
        (wordProb P X (c ++ a.1) / wordProb P X c) *
          (wordProb P X (d ++ a.1) / wordProb P X d) / wordProb P X a.1 := fun a ↦ by
    by_cases ha : wordProb P X a.1 = 0
    · simp [ha]
    · field_simp [hc, hd, ha]
  rw [← tsum_mul_left]
  exact (tsum_congr hterm).symm

/-- `FutureDistL2` formulation of Part (iii) using `FutureDistL2.evalEmpty`,
`FutureDistL2.obsOpWord`, and `FutureDistL2.vec`. -/
theorem approx_innerL2_vec (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (hlim : HasDensityRatioLimit P X hstat) {c d : List O}
    (hc : wordProb P X c ≠ 0) (hd : wordProb P X d ≠ 0) :
    Tendsto (fun n : ℕ ↦
        (1 / (FutureDistL2.evalEmpty P X hstat
            (FutureDistL2.obsOpWord P X hstat c (FutureDistL2.vec P X hstat [])) *
          FutureDistL2.evalEmpty P X hstat
            (FutureDistL2.obsOpWord P X hstat d (FutureDistL2.vec P X hstat [])))) *
          ∑' a : {w : List O // w.length = n},
            (FutureDistL2.evalEmpty P X hstat
                (FutureDistL2.obsOpWord P X hstat (c ++ a.1) (FutureDistL2.vec P X hstat [])) *
              FutureDistL2.evalEmpty P X hstat
                (FutureDistL2.obsOpWord P X hstat (d ++ a.1) (FutureDistL2.vec P X hstat []))) /
              FutureDistL2.evalEmpty P X hstat
                (FutureDistL2.obsOpWord P X hstat a.1 (FutureDistL2.vec P X hstat [])))
      atTop (nhds ⟪FutureDistL2.vec P X hstat c, FutureDistL2.vec P X hstat d⟫_ℝ) := by
  rw [FutureDistL2.inner_eq_futureInner]
  simpa [FutureDistL2.evalEmpty_apply, FutureDistL2.toFutureDistSpace_obsOpWord,
    FutureDistL2.toFutureDistSpace_vec] using approx_futureInner_futureDistVec P X hstat hlim hc hd

end ApproximationTheorems

/-! ### L² Continuity and Contraction Bound `‖t_a‖ ≤ 1` -/

section L2Continuity

variable {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [Countable O]
  [MeasurableSingletonClass O]

/-- Finite-level contraction inequality comparing the level-`n` sum for `t_a g` against the
level-`(n + 1)` sum for `g`. -/
theorem tsum_obsOp_sq_div_le (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O) (g : FutureDistSpace P X) (n : ℕ) :
    (∑' w : {u : List O // u.length = n},
        ((obsOp P X hstat a g : List O → ℝ) w.1) ^ 2 / futureDist P X [] w.1) ≤
      ∑' v : {v : List O // v.length = n + 1},
        ((g : List O → ℝ) v.1) ^ 2 / futureDist P X [] v.1 := by
  let f₁ : {u : List O // u.length = n} → ℝ := fun w ↦
    (g : List O → ℝ) (a :: w.1) * (g : List O → ℝ) (a :: w.1) / futureDist P X [] w.1
  let f₂ : {v : List O // v.length = n + 1} → ℝ := fun v ↦
    (g : List O → ℝ) v.1 * (g : List O → ℝ) v.1 / futureDist P X [] v.1
  let e : {u : List O // u.length = n} → {v : List O // v.length = n + 1} :=
    fun w ↦ ⟨a :: w.1, by simp [w.2]⟩
  have hinj : Function.Injective e := fun w₁ w₂ h ↦ by
    have heq := congrArg Subtype.val h
    exact Subtype.ext (List.cons.inj heq).2
  have hsum₁ : Summable f₁ := by
    simpa [f₁, sq, obsOp_apply_coe] using
      summable_futureDist_mul_div P X hstat (obsOp P X hstat a g) (obsOp P X hstat a g) n
  have hsum₂ : Summable f₂ := summable_futureDist_mul_div P X hstat g g (n + 1)
  have hnonneg : ∀ v : {v : List O // v.length = n + 1}, v ∉ Set.range e → 0 ≤ f₂ v := fun v _ ↦
    div_nonneg (mul_self_nonneg _) (futureDist_nonneg P X [] v.1)
  have hle : ∀ w : {u : List O // u.length = n}, f₁ w ≤ f₂ (e w) := fun w ↦ by
    dsimp only [f₁, f₂, e]
    rw [hstat.futureDist_nil_left w.1, hstat.futureDist_nil_left (a :: w.1)]
    by_cases haw : wordProb P X (a :: w.1) = 0
    · have hg0 : (g : List O → ℝ) (a :: w.1) = 0 := apply_eq_zero_of_wordProb_eq_zero hstat g haw
      simp [haw, hg0]
    · have haw_pos : 0 < wordProb P X (a :: w.1) := wordProb_pos_iff.mpr haw
      have hprob_le : wordProb P X (a :: w.1) ≤ wordProb P X w.1 := by
        simpa using hstat.wordProb_append_le_right [a] w.1
      have hsq : 0 ≤ (g : List O → ℝ) (a :: w.1) * (g : List O → ℝ) (a :: w.1) :=
        mul_self_nonneg _
      have hinv : (wordProb P X w.1)⁻¹ ≤ (wordProb P X (a :: w.1))⁻¹ :=
        inv_anti₀ haw_pos hprob_le
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hsq
  have htsum := hsum₁.tsum_le_tsum_of_inj e hinj hnonneg hle hsum₂
  simpa [f₁, f₂, sq, obsOp_apply_coe] using htsum

/-- Contraction estimate `⟨t_a g, t_a g⟩ ≤ ⟨g, g⟩` on `FutureDistSpace P X`. -/
theorem futureInner_obsOp_self_le (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (hlim : HasDensityRatioLimit P X hstat) (a : O)
    (g : FutureDistSpace P X) :
    futureInner P X hstat (obsOp P X hstat a g) (obsOp P X hstat a g) ≤
      futureInner P X hstat g g := by
  have hlhs : Tendsto (fun n : ℕ ↦ ∑' w : {u : List O // u.length = n},
        ((obsOp P X hstat a g : List O → ℝ) w.1) ^ 2 / futureDist P X [] w.1)
      atTop (nhds (futureInner P X hstat (obsOp P X hstat a g) (obsOp P X hstat a g))) := by
    simpa [sq] using approx_futureInner_tendsto P X hstat hlim
      (obsOp P X hstat a g) (obsOp P X hstat a g)
  have hrhs0 : Tendsto (fun n : ℕ ↦ ∑' v : {v : List O // v.length = n},
        ((g : List O → ℝ) v.1) ^ 2 / futureDist P X [] v.1)
      atTop (nhds (futureInner P X hstat g g)) := by
    simpa [sq] using approx_futureInner_tendsto P X hstat hlim g g
  have hrhs : Tendsto (fun n : ℕ ↦ ∑' v : {v : List O // v.length = n + 1},
        ((g : List O → ℝ) v.1) ^ 2 / futureDist P X [] v.1)
      atTop (nhds (futureInner P X hstat g g)) :=
    (tendsto_add_atTop_iff_nat 1).2 hrhs0
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (Eventually.of_forall fun n ↦ tsum_obsOp_sq_div_le P X hstat a g n)

/-- Contractive `L²` norm bound `‖t_a g‖ ≤ ‖g‖` on `FutureDistL2 P X hstat`. -/
theorem norm_obsOpL2_le (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (hlim : HasDensityRatioLimit P X hstat) (a : O)
    (g : FutureDistL2 P X hstat) :
    ‖FutureDistL2.obsOp P X hstat a g‖ ≤ ‖g‖ := by
  have hsq : ‖FutureDistL2.obsOp P X hstat a g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      FutureDistL2.inner_eq_futureInner, FutureDistL2.inner_eq_futureInner,
      FutureDistL2.toFutureDistSpace_obsOp]
    exact futureInner_obsOp_self_le P X hstat hlim a g.toFutureDistSpace
  nlinarith [norm_nonneg (FutureDistL2.obsOp P X hstat a g), norm_nonneg g]

/-- Continuity of the observable operator `t_a` with respect to the `L²(μ_ε)` norm on `G`. -/
theorem continuous_obsOpL2 (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (hlim : HasDensityRatioLimit P X hstat) (a : O) :
    Continuous (FutureDistL2.obsOp P X hstat a) :=
  ((FutureDistL2.obsOp P X hstat a).mkContinuous 1 fun g ↦ by
    simpa only [one_mul] using norm_obsOpL2_le P X hstat hlim a g).continuous

/-- The observable operator `t_a` bundled as a continuous linear operator on
`FutureDistL2 P X hstat`. -/
noncomputable def FutureDistL2.obsOpCLM (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (hlim : HasDensityRatioLimit P X hstat) (a : O) :
    FutureDistL2 P X hstat →L[ℝ] FutureDistL2 P X hstat :=
  (FutureDistL2.obsOp P X hstat a).mkContinuous 1 fun g ↦ by
    simpa only [one_mul] using norm_obsOpL2_le P X hstat hlim a g

/-- Application equation for `FutureDistL2.obsOpCLM`. -/
@[simp]
theorem FutureDistL2.obsOpCLM_apply (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (hlim : HasDensityRatioLimit P X hstat) (a : O)
    (g : FutureDistL2 P X hstat) :
    FutureDistL2.obsOpCLM P X hstat hlim a g = FutureDistL2.obsOp P X hstat a g :=
  rfl

/-- Operator norm bound `‖t_a‖ ≤ 1` in the `L²(μ_ε)` norm on `G`. -/
theorem opNorm_obsOpL2CLM_le_one (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (hlim : HasDensityRatioLimit P X hstat) (a : O) :
    ‖FutureDistL2.obsOpCLM P X hstat hlim a‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun g ↦ by
    simpa only [one_mul] using norm_obsOpL2_le P X hstat hlim a g

/-- Multi-symbol observable operator `t_w` as a continuous linear operator on
`FutureDistL2 P X hstat`. -/
noncomputable def FutureDistL2.obsOpWordCLM (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) (hlim : HasDensityRatioLimit P X hstat) :
    List O → (FutureDistL2 P X hstat →L[ℝ] FutureDistL2 P X hstat)
  | [] => ContinuousLinearMap.id ℝ _
  | a :: w => (FutureDistL2.obsOpWordCLM P X hstat hlim w).comp
      (FutureDistL2.obsOpCLM P X hstat hlim a)

/-- Underlying linear map compatibility for `FutureDistL2.obsOpWordCLM`. -/
@[simp]
theorem FutureDistL2.coe_obsOpWordCLM (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (hlim : HasDensityRatioLimit P X hstat) (w : List O)
    (g : FutureDistL2 P X hstat) :
    FutureDistL2.obsOpWordCLM P X hstat hlim w g = FutureDistL2.obsOpWord P X hstat w g := by
  induction w generalizing g with
  | nil =>
    ext : 1
    simp [FutureDistL2.obsOpWordCLM]
  | cons a w ih =>
    simp only [FutureDistL2.obsOpWordCLM, ContinuousLinearMap.comp_apply,
      FutureDistL2.obsOpCLM_apply]
    rw [ih]
    ext : 1
    simp

/-- Multi-symbol `L²` operator norm bound `‖t_w‖ ≤ 1`. -/
theorem opNorm_obsOpWordL2CLM_le_one (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (hlim : HasDensityRatioLimit P X hstat) (w : List O) :
    ‖FutureDistL2.obsOpWordCLM P X hstat hlim w‖ ≤ 1 := by
  induction w with
  | nil =>
    simpa [FutureDistL2.obsOpWordCLM] using
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := FutureDistL2 P X hstat))
  | cons a w ih =>
    have hcomp := ContinuousLinearMap.opNorm_comp_le
      (FutureDistL2.obsOpWordCLM P X hstat hlim w) (FutureDistL2.obsOpCLM P X hstat hlim a)
    exact hcomp.trans (by nlinarith [ih, opNorm_obsOpL2CLM_le_one P X hstat hlim a,
      ContinuousLinearMap.opNorm_nonneg (FutureDistL2.obsOpCLM P X hstat hlim a)])

/-- Unconditional `L²` norm contraction bound `‖t_a g‖ ≤ ‖g‖` for every stationary process over
a countable alphabet. -/
theorem norm_obsOpL2_le_of_stationary (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O) (g : FutureDistL2 P X hstat) :
    ‖FutureDistL2.obsOp P X hstat a g‖ ≤ ‖g‖ :=
  norm_obsOpL2_le P X hstat (hasDensityRatioLimit_of_stationary P X hstat) a g

/-- Unconditional `L²` continuity of every observable operator `t_a` for every stationary process
over a countable alphabet. -/
theorem continuous_obsOpL2_of_stationary (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O) :
    Continuous (FutureDistL2.obsOp P X hstat a) :=
  continuous_obsOpL2 P X hstat (hasDensityRatioLimit_of_stationary P X hstat) a

end L2Continuity

/-! ### Hilbert Space Characterization of `FutureDistL2` -/

section HilbertCharacterization

variable {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O] [Countable O]
  [MeasurableSingletonClass O]

/-- The `L²` inner product space `FutureDistL2 P X hstat` is a Hilbert space (complete) if and
only if the underlying process is finite-dimensional. -/
theorem completeSpace_futureDistL2_iff (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) :
    CompleteSpace (FutureDistL2 P X hstat) ↔ IsFiniteDimensionalProcess P X :=
  completeSpace_iff_isFiniteDimensionalProcess_of_linearEquiv P X
    (FutureDistL2.equiv P X hstat).symm

/-- `FutureDistL2 P X hstat` is a Hilbert space if and only if `FutureDistSpace P X` is
finite-dimensional over `ℝ`. -/
theorem completeSpace_futureDistL2_iff_finiteDimensional (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) :
    CompleteSpace (FutureDistL2 P X hstat) ↔ FiniteDimensional ℝ (FutureDistSpace P X) :=
  completeSpace_iff_finiteDimensional_of_linearEquiv P X (FutureDistL2.equiv P X hstat).symm

/-- `FutureDistL2 P X hstat` is a Hilbert space if and only if it is finite-dimensional over `ℝ`. -/
theorem completeSpace_futureDistL2_iff_finiteDimensional_self (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) :
    CompleteSpace (FutureDistL2 P X hstat) ↔ FiniteDimensional ℝ (FutureDistL2 P X hstat) := by
  rw [completeSpace_futureDistL2_iff_finiteDimensional]
  exact ⟨fun _ ↦ (FutureDistL2.equiv P X hstat).symm.finiteDimensional,
    fun _ ↦ (FutureDistL2.equiv P X hstat).finiteDimensional⟩

/-- `FutureDistL2 P X hstat` is a Hilbert space if and only if `processDim P X < ℵ₀`. -/
theorem completeSpace_futureDistL2_iff_processDim_lt_aleph0 (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) :
    CompleteSpace (FutureDistL2 P X hstat) ↔ processDim P X < Cardinal.aleph0 :=
  (completeSpace_futureDistL2_iff P X hstat).trans
    (isFiniteDimensionalProcess_iff_processDim_lt_aleph0 P X)

end HilbertCharacterization

/-! ### Joint Non-Vacuity and Norm-Sharpness Witnesses -/

section JointWitnesses

/-! #### Witness 1: Alternating Binary Process (`dim G = 2`, Hilbert space, `‖t_a‖₂ = 1`) -/

/-- The 2-dimensional alternating binary process satisfies `HasDensityRatioLimit`. -/
theorem hasDensityRatioLimit_altBinaryProcess :
    HasDensityRatioLimit altBinaryMeasure altBinaryProcess isStationaryProcess_altBinaryProcess :=
  hasDensityRatioLimit_of_stationary altBinaryMeasure altBinaryProcess
    isStationaryProcess_altBinaryProcess

/-- `FutureDistL2` for the alternating binary process is a Hilbert space (`CompleteSpace`). -/
theorem completeSpace_futureDistL2_altBinaryProcess :
    CompleteSpace (FutureDistL2 altBinaryMeasure altBinaryProcess
      isStationaryProcess_altBinaryProcess) :=
  (completeSpace_futureDistL2_iff altBinaryMeasure altBinaryProcess
    isStationaryProcess_altBinaryProcess).2 isFiniteDimensionalProcess_altBinaryProcess

private theorem wordProb_altBinaryProcess_singleton_ne_zero (x : Bool) :
    wordProb altBinaryMeasure altBinaryProcess [x] ≠ 0 := by
  intro hzero
  have h1 : futureDist altBinaryMeasure altBinaryProcess [x] [!x] = 1 := by
    rw [futureDist_altBinaryProcess_singleton]
    simp
  rw [futureDist_of_wordProb_eq_zero _ _ hzero] at h1
  exact zero_ne_one h1

private theorem wordProb_altBinaryProcess_same_eq_zero (x : Bool) :
    wordProb altBinaryMeasure altBinaryProcess [x, x] = 0 := by
  have hfd : futureDist altBinaryMeasure altBinaryProcess [x] [x] = 0 := by
    rw [futureDist_altBinaryProcess_singleton]
    simp
  rw [isStationaryProcess_altBinaryProcess.futureDist_eq_div [x] [x]] at hfd
  have hne := wordProb_altBinaryProcess_singleton_ne_zero x
  exact (div_eq_zero_iff.mp hfd).resolve_right hne

private theorem wordProb_altBinaryProcess_cons_not (x : Bool) (w : List Bool) :
    wordProb altBinaryMeasure altBinaryProcess ((!x) :: x :: w) =
      wordProb altBinaryMeasure altBinaryProcess (x :: w) := by
  have hsum := tsum_wordProb_cons_left isStationaryProcess_altBinaryProcess (x :: w)
  have hx0 : wordProb altBinaryMeasure altBinaryProcess (x :: x :: w) = 0 := by
    have hle : wordProb altBinaryMeasure altBinaryProcess ([x, x] ++ w) ≤
        wordProb altBinaryMeasure altBinaryProcess [x, x] :=
      wordProb_append_le_left altBinaryMeasure altBinaryProcess [x, x] w
    rw [wordProb_altBinaryProcess_same_eq_zero x] at hle
    exact le_antisymm hle (wordProb_nonneg altBinaryMeasure altBinaryProcess _)
  rw [tsum_bool] at hsum
  cases x
  · simp only [Bool.not_false] at hx0 ⊢
    rw [hx0, zero_add] at hsum
    exact hsum
  · simp only [Bool.not_true] at hx0 ⊢
    rw [hx0, add_zero] at hsum
    exact hsum

private theorem obsOp_futureDistVec_altBinaryProcess_not (a : Bool) :
    obsOp altBinaryMeasure altBinaryProcess isStationaryProcess_altBinaryProcess a
      (futureDistVec altBinaryMeasure altBinaryProcess [!a]) =
      futureDistVec altBinaryMeasure altBinaryProcess [a] := by
  have hcond : condWordProb altBinaryMeasure altBinaryProcess [a] [!a] = 1 := by
    rw [← futureDist_of_wordProb_ne_zero _ _ (wordProb_altBinaryProcess_singleton_ne_zero (!a)) [a],
      futureDist_altBinaryProcess_singleton]
    simp
  have heq_vec : futureDistVec altBinaryMeasure altBinaryProcess ([!a] ++ [a]) =
      futureDistVec altBinaryMeasure altBinaryProcess [a] := by
    ext w
    simp only [coe_futureDistVec, isStationaryProcess_altBinaryProcess.futureDist_eq_div]
    have h1 := wordProb_altBinaryProcess_cons_not a w
    have h2 := wordProb_altBinaryProcess_cons_not a []
    rw [show ([!a] ++ [a]) ++ w = (!a) :: a :: w from rfl,
      show [!a] ++ [a] = [!a, a] from rfl, h1, h2]
    rfl
  rw [obsOp_futureDistVec, hcond, one_smul, heq_vec]

/-- Sharpness of `‖t_a‖ ≤ 1` in the `L²` norm on the alternating binary process: every observable
operator has `L²` operator norm equal to `1`. -/
theorem opNorm_obsOpL2CLM_altBinaryProcess (a : Bool) :
    ‖FutureDistL2.obsOpCLM altBinaryMeasure altBinaryProcess isStationaryProcess_altBinaryProcess
      hasDensityRatioLimit_altBinaryProcess a‖ = 1 := by
  let T := FutureDistL2.obsOpCLM altBinaryMeasure altBinaryProcess
    isStationaryProcess_altBinaryProcess hasDensityRatioLimit_altBinaryProcess
  refine le_antisymm (opNorm_obsOpL2CLM_le_one _ _ _ _ a) ?_
  let g : FutureDistL2 altBinaryMeasure altBinaryProcess isStationaryProcess_altBinaryProcess :=
    FutureDistL2.vec altBinaryMeasure altBinaryProcess isStationaryProcess_altBinaryProcess [!a]
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hvec0 : futureDistVec altBinaryMeasure altBinaryProcess [!a] = 0 :=
      congrArg FutureDistL2.toFutureDistSpace hg0
    rw [isStationaryProcess_altBinaryProcess.futureDistVec_eq_zero_iff] at hvec0
    exact wordProb_altBinaryProcess_singleton_ne_zero (!a) hvec0
  have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  have hstep1 : T a g = FutureDistL2.vec altBinaryMeasure altBinaryProcess
      isStationaryProcess_altBinaryProcess [a] := by
    ext : 1
    exact obsOp_futureDistVec_altBinaryProcess_not a
  have hstep2 : T (!a) (T a g) = g := by
    rw [hstep1]
    ext : 1
    change obsOp altBinaryMeasure altBinaryProcess isStationaryProcess_altBinaryProcess (!a)
      (futureDistVec altBinaryMeasure altBinaryProcess [a]) =
      futureDistVec altBinaryMeasure altBinaryProcess [!a]
    simpa [Bool.not_not] using obsOp_futureDistVec_altBinaryProcess_not (!a)
  have hle : ‖g‖ ≤ ‖T (!a)‖ * (‖T a‖ * ‖g‖) := calc
    ‖g‖ = ‖T (!a) (T a g)‖ := by rw [hstep2]
    _ ≤ ‖T (!a)‖ * ‖T a g‖ := (T (!a)).le_opNorm (T a g)
    _ ≤ ‖T (!a)‖ * (‖T a‖ * ‖g‖) :=
      mul_le_mul_of_nonneg_left ((T a).le_opNorm g) (ContinuousLinearMap.opNorm_nonneg _)
  have hle' : ‖g‖ ≤ 1 * (‖T a‖ * ‖g‖) :=
    hle.trans (mul_le_mul_of_nonneg_right (opNorm_obsOpL2CLM_le_one _ _ _ _ (!a))
      (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hgnorm.le))
  rw [one_mul] at hle'
  exact (div_self hgnorm.ne').symm.trans_le ((div_le_iff₀ hgnorm).mpr hle')

/-- Explicit instantiation of the `L²` inner product approximation theorem on the alternating
binary process. -/
theorem approx_futureInner_altBinaryProcess
    (g₁ g₂ : FutureDistSpace altBinaryMeasure altBinaryProcess) :
    Tendsto (fun n : ℕ ↦ ∑' a : {w : List Bool // w.length = n},
        (g₁ : List Bool → ℝ) a.1 * (g₂ : List Bool → ℝ) a.1 /
          futureDist altBinaryMeasure altBinaryProcess [] a.1)
      atTop (nhds (futureInner altBinaryMeasure altBinaryProcess
        isStationaryProcess_altBinaryProcess g₁ g₂)) :=
  approx_futureInner_tendsto altBinaryMeasure altBinaryProcess
    isStationaryProcess_altBinaryProcess hasDensityRatioLimit_altBinaryProcess g₁ g₂

/-! #### Witness 2: Geometric Stationary Process (`rank = ℵ₀`, non-Hilbert, `‖t_a‖₂ = 1`) -/

/-- `μ_ε`-almost every infinite sequence of `geomProcess` is a constant path `fun _ ↦ m`. -/
theorem ae_exists_const_path_geomProcess :
    ∀ᵐ x ∂(cylinderMeasure geomMeasure geomProcess isStationaryProcess_geomProcess []),
      ∃ m : ℕ, x = fun _ : ℕ ↦ m := by
  let μ_ε := cylinderMeasure geomMeasure geomProcess isStationaryProcess_geomProcess []
  let c : ℕ → ℕ → ℕ := fun m _ ↦ m
  have h_eq_iInter : ∀ m : ℕ, ({c m} : Set (ℕ → ℕ)) =
      ⋂ k : ℕ, cylinderSet (List.replicate (k + 1) m) := fun m ↦ by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_iInter, mem_cylinderSet_iff_forall,
      List.length_replicate, List.getElem_replicate]
    constructor
    · rintro rfl k i _
      rfl
    · intro h
      ext k
      exact h k k (Nat.lt_succ_self k)
  have hmeas_sing : ∀ m : ℕ, MeasurableSet ({c m} : Set (ℕ → ℕ)) := fun m ↦ by
    rw [h_eq_iInter m]
    exact MeasurableSet.iInter fun k ↦ measurableSet_cylinderSet (List.replicate (k + 1) m)
  have hmass_sing : ∀ m : ℕ, μ_ε {c m} = (2⁻¹ : ℝ≥0∞) ^ (m + 1) := fun m ↦ by
    have hanti : Antitone (fun k : ℕ ↦ cylinderSet (List.replicate (k + 1) m)) := by
      intro k l hkl
      refine cylinderSet_subset_of_prefix ?_
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
      refine ⟨List.replicate d m, ?_⟩
      rw [← List.replicate_add]
      congr 1
      omega
    have hlim := tendsto_measure_iInter_atTop
      (fun k ↦ (measurableSet_cylinderSet (List.replicate (k + 1) m)).nullMeasurableSet) hanti
      ⟨0, measure_ne_top μ_ε _⟩
    have hconst : ∀ k : ℕ, μ_ε (cylinderSet (List.replicate (k + 1) m)) =
        (2⁻¹ : ℝ≥0∞) ^ (m + 1) := fun k ↦ by
      rw [cylinderMeasure_cylinderSet, isStationaryProcess_geomProcess.futureDist_nil_left,
        wordProb_geomProcess_replicate m (Nat.succ_ne_zero k),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [← h_eq_iInter m] at hlim
    exact tendsto_nhds_unique (hlim.congr fun k ↦ hconst k) tendsto_const_nhds
  let S : Set (ℕ → ℕ) := ⋃ m : ℕ, ({c m} : Set (ℕ → ℕ))
  have hdisj : Pairwise (Disjoint on fun m : ℕ ↦ ({c m} : Set (ℕ → ℕ))) := by
    intro m₁ m₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x h₁ h₂
    simp only [Set.mem_singleton_iff] at h₁ h₂
    have h0 := congrFun (h₁.symm.trans h₂) 0
    exact hne h0
  have hmass_S : μ_ε S = 1 := by
    rw [show S = ⋃ m : ℕ, ({c m} : Set (ℕ → ℕ)) from rfl, measure_iUnion hdisj hmeas_sing]
    simp_rw [hmass_sing, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
      ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hcompl : μ_ε Sᶜ = 0 := by
    rw [measure_compl (MeasurableSet.iUnion hmeas_sing) (measure_ne_top μ_ε _), measure_univ,
      hmass_S, tsub_self]
  filter_upwards [compl_mem_ae_iff.mpr hcompl] with x hx
  have hx' : x ∈ S := by simpa using hx
  rcases Set.mem_iUnion.mp hx' with ⟨m, hm⟩
  exact ⟨m, hm⟩

private lemma replicate_succ_eq_append {α : Type*} (n : ℕ) (a : α) :
    List.replicate (n + 1) a = List.replicate n a ++ [a] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, ih, ← List.cons_append, ← List.replicate_succ, ih]

private theorem wordProb_geomProcess_replicate_cons_eq (m : ℕ) (c : List ℕ) (k : ℕ) :
    wordProb geomMeasure geomProcess (c ++ List.replicate (k + 1) m) =
      wordProb geomMeasure geomProcess (c ++ [m]) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum := tsum_wordProb_append_singleton (P := geomMeasure)
      isStationaryProcess_geomProcess.measurable_coord (c ++ List.replicate (k + 1) m)
    have hstep : List.replicate (k + 1 + 1) m = List.replicate (k + 1) m ++ [m] :=
      replicate_succ_eq_append (k + 1) m
    have hsingle : ∀ b : ℕ, b ≠ m →
        wordProb geomMeasure geomProcess ((c ++ List.replicate (k + 1) m) ++ [b]) = 0 := by
      intro b hbm
      have heq_app : (c ++ List.replicate (k + 1) m) ++ [b] =
          (c ++ List.replicate k m) ++ [m, b] := by
        rw [replicate_succ_eq_append k m]
        simp [List.append_assoc]
      rw [heq_app]
      have hle := isStationaryProcess_geomProcess.wordProb_append_le_right
        (c ++ List.replicate k m) [m, b]
      rw [wordProb_geomProcess_pair m b, ite_eq_right hbm.symm] at hle
      exact le_antisymm hle (wordProb_nonneg geomMeasure geomProcess _)
    rw [tsum_eq_single m hsingle] at hsum
    rw [hstep, ← List.append_assoc, hsum]
    exact ih

/-- The infinite-dimensional geometric stationary process satisfies `HasDensityRatioLimit`
(proved directly on its constant-path support). -/
theorem hasDensityRatioLimit_geomProcess :
    HasDensityRatioLimit geomMeasure geomProcess isStationaryProcess_geomProcess := by
  intro c
  filter_upwards [ae_exists_const_path_geomProcess] with x ⟨m, hx⟩
  subst hx
  refine ⟨futureDist geomMeasure geomProcess c [m] /
      futureDist geomMeasure geomProcess [] [m], ?_⟩
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  have hpref : pathPrefix (fun _ : ℕ ↦ m) (1 + k') = List.replicate (k' + 1) m := by
    apply List.ext_getElem
    · simp [length_pathPrefix]
      omega
    · intro i hi₁ hi₂
      have hilt : i < 1 + k' := by simpa [length_pathPrefix] using hi₁
      rw [pathPrefix_getElem _ _ hilt, List.getElem_replicate]
  dsimp only
  rw [hpref, isStationaryProcess_geomProcess.futureDist_eq_div c (List.replicate (k' + 1) m),
    isStationaryProcess_geomProcess.futureDist_nil_left,
    isStationaryProcess_geomProcess.futureDist_eq_div c [m],
    isStationaryProcess_geomProcess.futureDist_nil_left,
    wordProb_geomProcess_replicate_cons_eq m c k',
    wordProb_geomProcess_replicate m (Nat.succ_ne_zero k'),
    wordProb_geomProcess_singleton m]

/-- `FutureDistL2` for the infinite-dimensional geometric stationary process is not complete
(not a Hilbert space). -/
theorem not_completeSpace_futureDistL2_geomProcess :
    ¬ CompleteSpace (FutureDistL2 geomMeasure geomProcess isStationaryProcess_geomProcess) := by
  rw [completeSpace_futureDistL2_iff]
  exact not_isFiniteDimensionalProcess_geomProcess

private theorem wordProb_geomProcess_cons_same (a : ℕ) (w : List ℕ) :
    wordProb geomMeasure geomProcess (a :: a :: w) =
      wordProb geomMeasure geomProcess (a :: w) := by
  have hsum := tsum_wordProb_cons_left isStationaryProcess_geomProcess (a :: w)
  have hzero : ∀ b : ℕ, b ≠ a → wordProb geomMeasure geomProcess (b :: a :: w) = 0 := by
    intro b hba
    have hle : wordProb geomMeasure geomProcess ([b, a] ++ w) ≤
        wordProb geomMeasure geomProcess [b, a] :=
      wordProb_append_le_left geomMeasure geomProcess [b, a] w
    rw [wordProb_geomProcess_pair b a, ite_eq_right hba] at hle
    exact le_antisymm hle (wordProb_nonneg geomMeasure geomProcess _)
  rw [tsum_eq_single a hzero] at hsum
  exact hsum

/-- Sharpness of `‖t_a‖ ≤ 1` in the `L²` norm on the infinite-dimensional geometric stationary
process: every observable operator has `L²` operator norm equal to `1`. -/
theorem opNorm_obsOpL2CLM_geomProcess (a : ℕ) :
    ‖FutureDistL2.obsOpCLM geomMeasure geomProcess isStationaryProcess_geomProcess
      hasDensityRatioLimit_geomProcess a‖ = 1 := by
  let T := FutureDistL2.obsOpCLM geomMeasure geomProcess
    isStationaryProcess_geomProcess hasDensityRatioLimit_geomProcess
  refine le_antisymm (opNorm_obsOpL2CLM_le_one _ _ _ _ a) ?_
  let g : FutureDistL2 geomMeasure geomProcess isStationaryProcess_geomProcess :=
    FutureDistL2.vec geomMeasure geomProcess isStationaryProcess_geomProcess [a]
  have hprob_ne : wordProb geomMeasure geomProcess [a] ≠ 0 := by
    rw [wordProb_geomProcess_singleton]
    positivity
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hvec0 : futureDistVec geomMeasure geomProcess [a] = 0 :=
      congrArg FutureDistL2.toFutureDistSpace hg0
    rw [isStationaryProcess_geomProcess.futureDistVec_eq_zero_iff] at hvec0
    exact hprob_ne hvec0
  have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  have hfix : T a g = g := by
    ext : 1
    have hcond : condWordProb geomMeasure geomProcess [a] [a] = 1 := by
      rw [← futureDist_of_wordProb_ne_zero _ _ hprob_ne [a], futureDist_geomProcess_singleton]
      simp
    have hvec_eq : futureDistVec geomMeasure geomProcess ([a] ++ [a]) =
        futureDistVec geomMeasure geomProcess [a] := by
      ext w
      simp only [coe_futureDistVec, isStationaryProcess_geomProcess.futureDist_eq_div]
      have h1 := wordProb_geomProcess_cons_same a w
      have h2 := wordProb_geomProcess_cons_same a []
      rw [show ([a] ++ [a]) ++ w = a :: a :: w from rfl,
        show [a] ++ [a] = [a, a] from rfl, h1, h2]
      rfl
    change obsOp geomMeasure geomProcess isStationaryProcess_geomProcess a
      (futureDistVec geomMeasure geomProcess [a]) =
      futureDistVec geomMeasure geomProcess [a]
    rw [obsOp_futureDistVec, hcond, one_smul, hvec_eq]
  have hle : ‖g‖ ≤ ‖T a‖ * ‖g‖ := by
    calc
      ‖g‖ = ‖T a g‖ := by rw [hfix]
      _ ≤ ‖T a‖ * ‖g‖ := (T a).le_opNorm g
  exact (div_self hgnorm.ne').symm.trans_le ((div_le_iff₀ hgnorm).mpr hle)

/-- Explicit instantiation of the `L²` inner product approximation theorem on the geometric
stationary process. -/
theorem approx_futureInner_geomProcess
    (g₁ g₂ : FutureDistSpace geomMeasure geomProcess) :
    Tendsto (fun n : ℕ ↦ ∑' a : {w : List ℕ // w.length = n},
        (g₁ : List ℕ → ℝ) a.1 * (g₂ : List ℕ → ℝ) a.1 /
          futureDist geomMeasure geomProcess [] a.1)
      atTop (nhds (futureInner geomMeasure geomProcess isStationaryProcess_geomProcess g₁ g₂)) :=
  approx_futureInner_tendsto geomMeasure geomProcess
    isStationaryProcess_geomProcess hasDensityRatioLimit_geomProcess g₁ g₂

end JointWitnesses

end Papers.arxiv_2404_12070
