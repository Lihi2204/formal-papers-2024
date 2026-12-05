module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Dirac-type Theorems for
Inhomogenous Random Graphs", arXiv:2404.02267, https://arxiv.org/abs/2404.02267. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_02267.Defs

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.InhomogeneousConcentration
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Integration
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Bernoulli Deviation Bounds and Step 1 External-Neighborhood Concentration

This module formalizes the standard two-sided multiplicative Chernoff inequality (Equation (2.5))
and Step 1 of the proof of Theorem 1 in Ghurumuruhan Ganesan, *Dirac-type Theorems for Inhomogenous
Random Graphs* (`arXiv:2404.02267`, Section 2, lines 468–509):

1. **Two-sided Bernoulli deviation estimate (`bernoulli_sum_two_sided_chernoff`)**: for mutually
   independent `[0, 1]`-valued (in particular Bernoulli) random variables `Z₁, …, Z_t` with sum
   `W_t` and expectation `μ_t`, and any `0 < η < 1 / 2`,
   `ℙ(|W_t - μ_t| ≥ η μ_t) ≤ 2 exp(-(η² / 4) μ_t)`.
2. **External neighborhood counts (`outNeighborFinset`, `outNeighborCount`)**: the external
   neighborhood `N_out(S) = {v ∈ V \ S | ∃ u ∈ S, G.Adj u v}`, its mutual-independence
   decomposition across vertices `v ∈ V \ S`, and the inductive expectation bounds
   `(3 / 4) c₁ n p s ≤ 𝔼[N_out(S)] ≤ c₂ n p s` for `1 ≤ s ≤ 1 / (10 c₂ p)` (Equation (2.6)).
3. **Uniform good-expansion event (`IsGoodExpansion`, `measureReal_isGoodExpansion_ge`)**:
   simultaneous two-sided concentration `(1 / 2) c₁ n p s ≤ N_out(S) ≤ 2 c₂ n p s` (hence
   `≤ 4 c₂ n p s`) across all `S` with `1 ≤ |S| ≤ 1 / (10 c₂ p)` with probability at least
   `1 - 2 exp(-C₁ n p)` for all sufficiently large `n` (Equation (2.9)).

## Main declarations

- `Papers.arxiv_2404_02267.bernoulli_sum_two_sided_chernoff`.
- `Papers.arxiv_2404_02267.outNeighborFinset`,
  `Papers.arxiv_2404_02267.outNeighborCount`,
  `Papers.arxiv_2404_02267.outNeighborCount_expectation_le`,
  `Papers.arxiv_2404_02267.outNeighborCount_expectation_bounds`.
- `Papers.arxiv_2404_02267.IsGoodExpansion`,
  `Papers.arxiv_2404_02267.measureReal_isGoodExpansion_ge`.

## Source correspondence

- `long_path_inhom_sub.tex` (lines 468–472):
  `bernoulli_sum_two_sided_chernoff`.
- `long_path_inhom_sub.tex` (lines 476–495): `outNeighborFinset`, `outNeighborCount`, and
  `outNeighborCount_expectation_bounds`.
- `long_path_inhom_sub.tex` (lines 500–509):
  `IsGoodExpansion` and `measureReal_isGoodExpansion_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_02267

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset Topology

/-! ### 1. Two-sided multiplicative Chernoff bound (Equation (2.5)) -/

section Chernoff

private lemma measureReal_mono_finite {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsFiniteMeasure μ] {s₁ s₂ : Set Ω} (h : s₁ ⊆ s₂) :
    μ.real s₁ ≤ μ.real s₂ :=
  ENNReal.toReal_mono (measure_ne_top μ s₂) (measure_mono h)

private lemma measureReal_union_le_finite {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsFiniteMeasure μ] (s₁ s₂ : Set Ω) :
    μ.real (s₁ ∪ s₂) ≤ μ.real s₁ + μ.real s₂ := by
  simp only [measureReal_def]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ s₁, measure_ne_top μ s₂⟩)
    (measure_union_le s₁ s₂)).trans
    (ENNReal.toReal_add (measure_ne_top μ s₁) (measure_ne_top μ s₂)).le

private lemma measureReal_add_compl_eq_one {V : Type*} [Finite V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (A : Set (SimpleGraph V)) :
    μ.real A + μ.real Aᶜ = 1 := by
  have hu : μ (A ∪ Aᶜ) = μ A + μ Aᶜ :=
    measure_union disjoint_compl_right (Set.toFinite Aᶜ).measurableSet
  rw [Set.union_compl_self, measure_univ] at hu
  have hadd := ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ Aᶜ)
  simp only [measureReal_def]
  rw [← hadd, ← hu, ENNReal.toReal_one]

private lemma measureReal_biUnion_finset_le' {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] (J : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ J, f i) ≤ ∑ i ∈ J, μ.real (f i) := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | insert a K ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le_finite μ (f a) (⋃ i ∈ K, f i)).trans (add_le_add le_rfl ih)

/-- Two-sided multiplicative Chernoff bound for finite sums of mutually independent `[0, 1]`-valued
(in particular `{0, 1}` Bernoulli) random variables (Equation (2.5) of `arXiv:2404.02267`): for
`W_t = ∑_{i=1}^t Z_i`, `μ_t = 𝔼[W_t]`, and `0 < η < 1 / 2`,
`ℙ(|W_t - μ_t| ≥ η μ_t) ≤ 2 exp(-(η² / 4) μ_t)`. -/
theorem bernoulli_sum_two_sided_chernoff {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ι → Ω → ℝ}
    (h_indep : iIndepFun Z μ) (h_meas : ∀ i, AEMeasurable (Z i) μ)
    (h01 : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    μ.real {ω | η * (∑ i : ι, μ[Z i]) ≤ |(∑ i : ι, Z i ω) - (∑ i : ι, μ[Z i])|} ≤
      2 * Real.exp (-(η ^ 2 / 4) * (∑ i : ι, μ[Z i])) := by
  set m : ℝ := ∑ i : ι, μ[Z i]
  have hm_nonneg : 0 ≤ m := Finset.sum_nonneg fun i _ ↦
    integral_nonneg_of_ae ((h01 i).mono fun _ hω ↦ hω.1)
  have hsub : {ω | η * m ≤ |(∑ i : ι, Z i ω) - m|} ⊆
      {ω | (1 + η) * m ≤ ∑ i : ι, Z i ω} ∪ {ω | ∑ i : ι, Z i ω ≤ (1 - η) * m} := by
    intro ω hω
    change η * m ≤ |(∑ i : ι, Z i ω) - m| at hω
    rcases le_abs.mp hω with h1 | h2
    · left; change (1 + η) * m ≤ ∑ i : ι, Z i ω; linarith
    · right; change ∑ i : ι, Z i ω ≤ (1 - η) * m; linarith
  have hup := h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three (s := Finset.univ)
    (fun i _ ↦ h_meas i) (fun i _ ↦ h01 i) hη0.le (by linarith)
  have hlo := h_indep.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.univ)
    (fun i _ ↦ h_meas i) (fun i _ ↦ h01 i) hη0.le
  have hexp_up : Real.exp (-m * η ^ 2 / 3) ≤ Real.exp (-(η ^ 2 / 4) * m) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg η])
  have hexp_lo : Real.exp (-m * η ^ 2 / 2) ≤ Real.exp (-(η ^ 2 / 4) * m) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg η])
  calc
    μ.real {ω | η * m ≤ |(∑ i : ι, Z i ω) - m|} ≤
        μ.real ({ω | (1 + η) * m ≤ ∑ i : ι, Z i ω} ∪ {ω | ∑ i : ι, Z i ω ≤ (1 - η) * m}) :=
      measureReal_mono_finite μ hsub
    _ ≤ μ.real {ω | (1 + η) * m ≤ ∑ i : ι, Z i ω} +
          μ.real {ω | ∑ i : ι, Z i ω ≤ (1 - η) * m} :=
      measureReal_union_le_finite μ _ _
    _ ≤ Real.exp (-(η ^ 2 / 4) * m) + Real.exp (-(η ^ 2 / 4) * m) :=
      add_le_add (hup.trans hexp_up) (hlo.trans hexp_lo)
    _ = 2 * Real.exp (-(η ^ 2 / 4) * m) := by ring

end Chernoff

/-! ### 2. External neighborhoods and independent-indicator decomposition -/

section ExternalNeighborhood

/-- The external neighborhood `N_out(S)` of a vertex subset `S : Finset V` in `G : SimpleGraph V`:
all vertices in `V \ S` adjacent in `G` to at least one vertex of `S`. -/
noncomputable def outNeighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) : Finset V :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  (Finset.univ \ S).filter fun v ↦ ∃ u ∈ S, G.Adj u v

/-- Definitional unfolding of `outNeighborFinset` under arbitrary decidability instances. -/
theorem outNeighborFinset_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    outNeighborFinset G S = (Finset.univ \ S).filter fun v ↦ ∃ u ∈ S, G.Adj u v := by
  ext v
  unfold outNeighborFinset
  simp

@[simp]
theorem mem_outNeighborFinset_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {v : V} :
    v ∈ outNeighborFinset G S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj u v := by
  classical
  rw [outNeighborFinset_def]
  simp

/-- Cardinality `#N_out(S)` of the external neighborhood `outNeighborFinset G S`. -/
noncomputable def outNeighborCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) : ℕ :=
  (outNeighborFinset G S).card

/-- Definitional unfolding of `outNeighborCount`. -/
theorem outNeighborCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    outNeighborCount G S = (outNeighborFinset G S).card := by
  rfl

private noncomputable def starBundle {V : Type*} (S : Finset V) (v : V) : Finset (Sym2 V) :=
  let _ := Classical.decEq V
  S.image fun u ↦ s(u, v)

private lemma starBundle_not_isDiag {V : Type*} {S : Finset V} {v : V} (hv : v ∉ S) :
    ∀ e ∈ starBundle S v, ¬ e.IsDiag := by
  classical
  intro e he
  unfold starBundle at he
  obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp he
  rw [Sym2.mk_isDiag_iff]
  intro huv
  exact hv (huv ▸ huS)

private lemma starBundle_disjoint {V : Type*} (S : Finset V) :
    Pairwise fun v₁ v₂ : {v : V // v ∉ S} ↦ Disjoint (starBundle S v₁.1) (starBundle S v₂.1) := by
  classical
  intro v₁ v₂ hne
  refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ hne (Subtype.ext ?_)
  unfold starBundle at he₁ he₂
  obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp he₁
  obtain ⟨u₂, hu₂, hEq⟩ := Finset.mem_image.mp he₂
  rcases Sym2.eq_iff.mp hEq with ⟨_, hvv⟩ | ⟨huv, _⟩
  · exact hvv.symm
  · exact False.elim (v₁.2 (huv.symm ▸ hu₂))

private noncomputable def outVertInd {V : Type*} (S : Finset V) (v : V)
    (G : SimpleGraph V) : ℝ :=
  @ite _ (∃ u ∈ S, G.Adj u v) (Classical.propDecidable _) 1 0

private lemma outVertInd_eq_bundle {V : Type*} (S : Finset V) (v : V) (G : SimpleGraph V) :
    outVertInd S v G =
      @ite _ ((G.edgeSet ∩ (starBundle S v : Set (Sym2 V))).Nonempty)
        (Classical.propDecidable _) 1 0 := by
  classical
  have hiff : (∃ u ∈ S, G.Adj u v) ↔
      (G.edgeSet ∩ (starBundle S v : Set (Sym2 V))).Nonempty := by
    constructor
    · rintro ⟨u, huS, hadj⟩
      refine ⟨s(u, v), G.mem_edgeSet.mpr hadj, ?_⟩
      unfold starBundle
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ huS)
    · rintro ⟨e, heG, heB⟩
      unfold starBundle at heB
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp heB)
      exact ⟨u, huS, G.mem_edgeSet.mp heG⟩
  unfold outVertInd
  by_cases h : ∃ u ∈ S, G.Adj u v
  · have h' := hiff.mp h
    simp [h, h']
  · have h' : ¬ (G.edgeSet ∩ (starBundle S v : Set (Sym2 V))).Nonempty :=
      fun hn ↦ h (hiff.mpr hn)
    simp [h, h']

private lemma iIndepFun_outVertInd {V : Type*} [Fintype V] (prob : Sym2 V → unitInterval)
    (S : Finset V) :
    iIndepFun (fun v : {v : V // v ∉ S} ↦ outVertInd S v.1)
      (inhomogeneousRandomMeasure V prob) := by
  have hind := SimpleGraph.iIndepFun_edgeSet_inter_inhomogeneousRandomMeasure (V := V)
    (ι := {v : V // v ∉ S}) prob (S := fun v ↦ starBundle S v.1)
    (starBundle_disjoint S) (fun v ↦ starBundle_not_isDiag v.2)
    (fun _ U ↦ @ite _ U.Nonempty (Classical.propDecidable _) (1 : ℝ) 0)
  have hEq : (fun (v : {v : V // v ∉ S}) (G : SimpleGraph V) ↦
      @ite _ ((G.edgeSet ∩ (starBundle S v.1 : Set (Sym2 V))).Nonempty)
        (Classical.propDecidable _) (1 : ℝ) 0) =
      fun v : {v : V // v ∉ S} ↦ outVertInd S v.1 := by
    ext v G
    exact (outVertInd_eq_bundle S v.1 G).symm
  rwa [hEq] at hind

private lemma sum_complSubtype_eq_finset {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (f : V → ℝ) :
    (∑ v : {v : V // v ∉ S}, f v.1) = ∑ v ∈ Finset.univ \ S, f v := by
  let e : {v : V // v ∉ S} ≃ {v : V // v ∈ Finset.univ \ S} :=
    { toFun := fun v ↦ ⟨v.1, by simp [v.2]⟩
      invFun := fun v ↦ ⟨v.1, (Finset.mem_sdiff.mp v.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_coe_sort (Finset.univ \ S) f, ← e.sum_comp]
  rfl

private lemma outNeighborCount_eq_sum_outVertInd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    (outNeighborCount G S : ℝ) = ∑ v : {v : V // v ∉ S}, outVertInd S v.1 G := by
  classical
  rw [sum_complSubtype_eq_finset S (fun v ↦ outVertInd S v G), outNeighborCount_def,
    outNeighborFinset_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  unfold outVertInd
  by_cases h : ∃ u ∈ S, G.Adj u v <;> simp [h]

private lemma integral_outVertInd {V : Type*} [Fintype V] (prob : Sym2 V → unitInterval)
    {S : Finset V} {v : V} (hv : v ∉ S) :
    ∫ G, outVertInd S v G ∂(inhomogeneousRandomMeasure V prob) =
      1 - ∏ u ∈ S, (1 - (prob s(u, v) : ℝ)) := by
  classical
  set μ := inhomogeneousRandomMeasure V prob
  let A : Set (SimpleGraph V) := {G | ∃ u ∈ S, G.Adj u v}
  have hpt : outVertInd S v = A.indicator (1 : SimpleGraph V → ℝ) := by
    ext G
    unfold outVertInd
    by_cases h : ∃ u ∈ S, G.Adj u v <;> simp [A, h]
  rw [hpt, integral_indicator_one (Set.toFinite A).measurableSet]
  have hcompl : Aᶜ = {G : SimpleGraph V |
      (∀ e ∈ (∅ : Finset (Sym2 V)), e ∈ G.edgeSet) ∧
      (∀ e ∈ starBundle S v, e ∉ G.edgeSet)} := by
    ext G
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and, starBundle, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, mem_edgeSet]
    push Not
    rfl
  have hcyl := SimpleGraph.inhomogeneousRandomMeasure_cylinder (V := V) prob
    (A := ∅) (B := starBundle S v)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim) (starBundle_not_isDiag hv)
    (Finset.disjoint_empty_left _)
  have hprod_eq : ∏ e ∈ starBundle S v, (1 - (prob e : ℝ)) =
      ∏ u ∈ S, (1 - (prob s(u, v) : ℝ)) := by
    unfold starBundle
    refine Finset.prod_image fun u₁ hu₁ u₂ _ hEq ↦ ?_
    rcases Sym2.eq_iff.mp hEq with ⟨huu, _⟩ | ⟨huv, _⟩
    · exact huu
    · exact False.elim (hv (huv ▸ hu₁))
  have hnn : 0 ≤ ∏ u ∈ S, (1 - (prob s(u, v) : ℝ)) :=
    Finset.prod_nonneg fun u _ ↦ sub_nonneg.mpr (prob s(u, v)).2.2
  have hreal_compl : μ.real Aᶜ = ∏ u ∈ S, (1 - (prob s(u, v) : ℝ)) := by
    rw [measureReal_def, hcompl, hcyl, Finset.prod_empty, one_mul, hprod_eq,
      ENNReal.toReal_ofReal hnn]
  have hprob := measureReal_add_compl_eq_one μ A
  linarith

private lemma prod_one_sub_bounds {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ S, 0 ≤ f i) (hf1 : ∀ i ∈ S, f i ≤ 1) :
    0 ≤ ∏ i ∈ S, (1 - f i) ∧ ∏ i ∈ S, (1 - f i) ≤ 1 := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a T)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a T)
    obtain ⟨hP0, hP1⟩ := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    exact ⟨by nlinarith, by nlinarith⟩

private lemma one_sub_prod_one_sub_le_sum {ι : Type*} (S : Finset ι)
    (f : ι → ℝ) (hf0 : ∀ i ∈ S, 0 ≤ f i) (hf1 : ∀ i ∈ S, f i ≤ 1) :
    1 - ∏ i ∈ S, (1 - f i) ≤ ∑ i ∈ S, f i := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a T)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a T)
    have hih := ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    have hP1 : ∏ i ∈ T, (1 - f i) ≤ 1 :=
      (prod_one_sub_bounds T f
        (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))).2
    calc
      1 - (1 - f a) * ∏ i ∈ T, (1 - f i) =
          f a + (1 - f a) * (1 - ∏ i ∈ T, (1 - f i)) := by ring
      _ ≤ f a + 1 * (1 - ∏ i ∈ T, (1 - f i)) := by nlinarith
      _ ≤ f a + ∑ i ∈ T, f i := by linarith

/-- Upper bound on `𝔼[N_out(S)]`: whenever `prob` is `(α, c₁, c₂, p)`-good with `α ≤ 7 / 8` and
`|S| ≤ |V| / 8`, `𝔼[N_out(S)] ≤ c₂ |V| p |S|`. -/
theorem outNeighborCount_expectation_le {V : Type*} [Fintype V] {α c₁ c₂ p : ℝ}
    (hc₂ : 0 ≤ c₂) (hp : 0 ≤ p) (hα : α ≤ 7 / 8)
    {prob : Sym2 V → unitInterval} (hgood : IsGoodProbAssignment α c₁ c₂ p prob)
    {S : Finset V} (hS : (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 8) :
    ∫ G, (outNeighborCount G S : ℝ) ∂(inhomogeneousRandomMeasure V prob) ≤
      c₂ * (Fintype.card V : ℝ) * p * (S.card : ℝ) := by
  classical
  simp_rw [outNeighborCount_eq_sum_outVertInd]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hcompl_card : α * (Fintype.card V : ℝ) ≤ ((Finset.univ \ S).card : ℝ) := by
    have hsub : S ⊆ Finset.univ := Finset.subset_univ S
    have hcard : (Finset.univ \ S).card = Fintype.card V - S.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ]
    have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
    have hVnn : 0 ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    have hαV : α * (Fintype.card V : ℝ) ≤ (7 / 8) * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right hα hVnn
    rw [hcard, Nat.cast_sub hle]
    linarith
  calc
    ∑ v : {v : V // v ∉ S}, ∫ G, outVertInd S v.1 G ∂(inhomogeneousRandomMeasure V prob)
      = ∑ v : {v : V // v ∉ S}, (1 - ∏ u ∈ S, (1 - (prob s(u, v.1) : ℝ))) :=
        Finset.sum_congr rfl fun v _ ↦ integral_outVertInd prob v.2
    _ ≤ ∑ v : {v : V // v ∉ S}, ∑ u ∈ S, (prob s(u, v.1) : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ one_sub_prod_one_sub_le_sum S _
          (fun u _ ↦ (prob s(u, v.1)).2.1) (fun u _ ↦ (prob s(u, v.1)).2.2)
    _ = ∑ v ∈ Finset.univ \ S, ∑ u ∈ S, (prob s(u, v) : ℝ) :=
        sum_complSubtype_eq_finset S (fun v ↦ ∑ u ∈ S, (prob s(u, v) : ℝ))
    _ = ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (prob s(u, v) : ℝ) := Finset.sum_comm
    _ ≤ ∑ _u ∈ S, (c₂ * ((Finset.univ \ S).card : ℝ) * p) :=
        Finset.sum_le_sum fun u huS ↦ hgood.sum_le (by simp [huS]) hcompl_card
    _ ≤ ∑ _u ∈ S, (c₂ * (Fintype.card V : ℝ) * p) := by
        refine Finset.sum_le_sum fun _ _ ↦ ?_
        have hle : ((Finset.univ \ S).card : ℝ) ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast Finset.card_le_univ (Finset.univ \ S)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hc₂) hp
    _ = c₂ * (Fintype.card V : ℝ) * p * (S.card : ℝ) := by
        simp [mul_left_comm, mul_comm]

private lemma rpow_half_step_tendsto {k : ℕ} :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (2 * ((k : ℝ) + 1)))) atTop atTop :=
  (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop

private lemma log_le_rpow_half_step {k n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ 2 * ((k : ℝ) + 1) * (n : ℝ) ^ (1 / (2 * ((k : ℝ) + 1))) := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  set e : ℝ := 1 / (2 * ((k : ℝ) + 1))
  have hlog : Real.log ((n : ℝ) ^ e) = e * Real.log (n : ℝ) :=
    Real.log_rpow hn_pos e
  have hle : Real.log ((n : ℝ) ^ e) ≤ (n : ℝ) ^ e - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos e)
  have hmul : 2 * ((k : ℝ) + 1) * (e * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
    dsimp [e]; field_simp
  have hk_pos : 0 < 2 * ((k : ℝ) + 1) := by positivity
  nlinarith

private lemma mul_probScale_eq_rpow {C : ℝ} {k n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))) =
      C * (n : ℝ) ^ (1 / (2 * ((k : ℝ) + 1))) * (n : ℝ) ^ (1 / (2 * ((k : ℝ) + 1))) := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have h1 : (n : ℝ) * (C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))) =
      C * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))) := by
    rw [Real.rpow_one]; ring
  rw [h1, ← Real.rpow_add hn_pos, mul_assoc, ← Real.rpow_add hn_pos]
  congr 2
  field_simp
  ring

private lemma mul_le_mul_sq_of_one_le {a q : ℝ} (ha : 0 ≤ a) (hq : 1 ≤ q) :
    a * q ≤ a * (q * q) := by
  calc
    a * q = (a * q) * 1 := (mul_one _).symm
    _ ≤ (a * q) * q := mul_le_mul_of_nonneg_left hq (mul_nonneg ha (zero_le_one.trans hq))
    _ = a * (q * q) := mul_assoc a q q

private noncomputable def reachedInCompl {n : ℕ} (S S_u : Finset (Fin n))
    (G : SimpleGraph (Fin n)) : Finset (Fin n) :=
  let _ := Classical.decPred fun v : Fin n ↦ ∃ x ∈ S_u, G.Adj x v
  (Finset.univ \ S).filter fun v ↦ ∃ x ∈ S_u, G.Adj x v

private lemma mem_reachedInCompl_iff {n : ℕ} {S S_u : Finset (Fin n)}
    {G : SimpleGraph (Fin n)} {v : Fin n} :
    v ∈ reachedInCompl S S_u G ↔ v ∈ Finset.univ \ S ∧ ∃ x ∈ S_u, G.Adj x v := by
  unfold reachedInCompl
  simp

private noncomputable def unreachedInCompl {n : ℕ} (S S_u : Finset (Fin n))
    (E : Set (Sym2 (Fin n))) : Finset (Fin n) :=
  let _ := Classical.decPred fun v : Fin n ↦ ¬ ∃ x ∈ S_u, s(x, v) ∈ E
  (Finset.univ \ S).filter fun v ↦ ¬ ∃ x ∈ S_u, s(x, v) ∈ E

private lemma mem_unreachedInCompl_iff {n : ℕ} {S S_u : Finset (Fin n)}
    {E : Set (Sym2 (Fin n))} {v : Fin n} :
    v ∈ unreachedInCompl S S_u E ↔ v ∈ Finset.univ \ S ∧ ¬ ∃ x ∈ S_u, s(x, v) ∈ E := by
  unfold unreachedInCompl
  simp

private lemma unreachedInCompl_subset {n : ℕ} (S S_u : Finset (Fin n))
    (E : Set (Sym2 (Fin n))) : unreachedInCompl S S_u E ⊆ Finset.univ \ S :=
  fun _ hv ↦ (mem_unreachedInCompl_iff.mp hv).1

/-- Inductive lower-bound step for Equation (2.6): given `u ∈ S` with `S_u = S.erase u` of size
`s' ≥ 1` satisfying the induction hypothesis on `S_u`, `𝔼[N_out(S)] ≥ 3 c₁ n p (s' + 1) / 4`. -/
private lemma expectation_insert_step {n s' : ℕ} {α c₁ c₂ p : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp_pos : 0 < p) (hα : α ≤ 7 / 8)
    (hn1 : 1 ≤ n) (hs'_pos : 0 < s')
    (hc1np_ge32 : 32 < c₁ * (n : ℝ) * p)
    (hexp_small : 2 * Real.exp (-(3 / 400) * c₁ * (n : ℝ) * p) ≤ 1 / 14)
    (hs_cap_n : 1 / (10 * c₂ * p) ≤ (n : ℝ) / 200)
    {prob : Sym2 (Fin n) → unitInterval} (hgood : IsGoodProbAssignment α c₁ c₂ p prob)
    {S : Finset (Fin n)} (hScard : S.card = s' + 1)
    (hs_cap : ((s' + 1 : ℕ) : ℝ) ≤ 1 / (10 * c₂ * p))
    {u : Fin n} (huS : u ∈ S)
    (hih_lo : 3 * c₁ * (n : ℝ) * p * (s' : ℝ) / 4 ≤
      ∫ G, (outNeighborCount G (S.erase u) : ℝ) ∂(inhomogeneousRandomMeasure (Fin n) prob))
    (hih_up : ∫ G, (outNeighborCount G (S.erase u) : ℝ)
        ∂(inhomogeneousRandomMeasure (Fin n) prob) ≤ c₂ * (n : ℝ) * p * (s' : ℝ)) :
    3 * c₁ * (n : ℝ) * p * ((s' + 1 : ℕ) : ℝ) / 4 ≤
      ∫ G, (outNeighborCount G S : ℝ) ∂(inhomogeneousRandomMeasure (Fin n) prob) := by
  set S_u : Finset (Fin n) := S.erase u
  set μ := inhomogeneousRandomMeasure (Fin n) prob
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hs'_cap : (s' : ℝ) ≤ 1 / (10 * c₂ * p) := by
    have hle : (s' : ℝ) ≤ ((s' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ s'
    exact hle.trans hs_cap
  let B_Su : Finset (Sym2 (Fin n)) := (S_u ×ˢ (Finset.univ \ S)).image fun x ↦ s(x.1, x.2)
  let B_u_fin : Finset (Sym2 (Fin n)) := (Finset.univ \ S).image fun v ↦ s(u, v)
  have hB_Su_nd : ∀ e ∈ B_Su, ¬ e.IsDiag := by
    intro e he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hxSu, hySc⟩ := Finset.mem_product.mp hxy
    rw [Sym2.mk_isDiag_iff]
    intro hEq
    exact (Finset.mem_sdiff.mp hySc).2 (hEq ▸ Finset.mem_of_mem_erase hxSu)
  have hB_u_nd : ∀ e ∈ B_u_fin, ¬ e.IsDiag := by
    intro e he
    obtain ⟨v, hvSc, rfl⟩ := Finset.mem_image.mp he
    rw [Sym2.mk_isDiag_iff]
    intro hEq
    exact (Finset.mem_sdiff.mp hvSc).2 (hEq ▸ huS)
  have hB_disj : Disjoint B_Su B_u_fin := by
    refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨hxSu, hySc⟩ := Finset.mem_product.mp hxy
    obtain ⟨v, _, hEq⟩ := Finset.mem_image.mp he2
    dsimp only at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨hux, _⟩ | ⟨huy, _⟩
    · exact Finset.ne_of_mem_erase hxSu hux.symm
    · exact (Finset.mem_sdiff.mp hySc).2 (huy ▸ huS)
  let M_count : SimpleGraph (Fin n) → ℝ := fun G ↦ ((reachedInCompl S S_u G).card : ℝ)
  let U_count : SimpleGraph (Fin n) → ℝ := fun G ↦
    ∑ v ∈ unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n)))),
      SimpleGraph.edgeMemIndicator s(u, v) G
  have hmem_T_iff : ∀ (G : SimpleGraph (Fin n)) (v : Fin n),
      v ∈ unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n)))) ↔
        v ∈ Finset.univ \ S ∧ ¬ ∃ x ∈ S_u, G.Adj x v := by
    intro G v
    rw [mem_unreachedInCompl_iff]
    refine and_congr_right fun hvSc ↦ not_congr ?_
    constructor
    · rintro ⟨x, hxSu, hadj, _⟩
      exact ⟨x, hxSu, G.mem_edgeSet.mp hadj⟩
    · rintro ⟨x, hxSu, hadj⟩
      exact ⟨x, hxSu, G.mem_edgeSet.mpr hadj, Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(x, v), Finset.mem_product.mpr ⟨hxSu, hvSc⟩, rfl⟩)⟩
  have hsplit : ∀ G : SimpleGraph (Fin n),
      (outNeighborCount G S : ℝ) = M_count G + U_count G := by
    intro G
    classical
    let T_G := unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n))))
    have hU_eq : U_count G = ((T_G.filter fun v ↦ G.Adj u v).card : ℝ) := by
      dsimp only [U_count, T_G]
      rw [← Finset.sum_filter_add_sum_filter_not
        (unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n))))) (fun v ↦ G.Adj u v)]
      have h0 : ∑ x ∈ (unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n))))).filter
          (fun v ↦ ¬ G.Adj u v), SimpleGraph.edgeMemIndicator s(u, x) G = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hna : ¬ G.Adj u v := (Finset.mem_filter.mp hv).2
        exact SimpleGraph.edgeMemIndicator_of_notMem (fun hm ↦ hna (G.mem_edgeSet.mp hm))
      have h1 : ∑ x ∈ (unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n))))).filter
          (fun v ↦ G.Adj u v), SimpleGraph.edgeMemIndicator s(u, x) G =
          (((unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n))))).filter
            fun v ↦ G.Adj u v).card : ℝ) := by
        trans ∑ _x ∈ (unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n))))).filter
            (fun v ↦ G.Adj u v), (1 : ℝ)
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          exact SimpleGraph.edgeMemIndicator_of_mem
            (G.mem_edgeSet.mpr (Finset.mem_filter.mp hv).2)
        · simp
      rw [h0, h1, add_zero]
    dsimp only [M_count]
    rw [hU_eq, ← Nat.cast_add, outNeighborCount_def]
    congr 1
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext v
      simp only [mem_outNeighborFinset_iff, Finset.mem_union, mem_reachedInCompl_iff,
        Finset.mem_filter, T_G, hmem_T_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvS, w, hwS, hadj⟩
        by_cases hex : ∃ x ∈ S_u, G.Adj x v
        · exact Or.inl ⟨hvS, hex⟩
        · right
          refine ⟨⟨hvS, hex⟩, ?_⟩
          by_cases hwu : w = u
          · exact hwu ▸ hadj
          · exact False.elim (hex ⟨w, Finset.mem_erase.mpr ⟨hwu, hwS⟩, hadj⟩)
      · rintro (⟨hvS, x, hxSu, hadj⟩ | ⟨⟨hvS, _⟩, hadj⟩)
        · exact ⟨hvS, x, Finset.mem_of_mem_erase hxSu, hadj⟩
        · exact ⟨hvS, u, huS, hadj⟩
    · refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
      exact ((hmem_T_iff G v).mp (Finset.mem_filter.mp hv2).1).2
        (mem_reachedInCompl_iff.mp hv1).2
  have hM_bounds : ∀ G : SimpleGraph (Fin n),
      (outNeighborCount G S_u : ℝ) - 1 ≤ M_count G ∧
        M_count G ≤ (outNeighborCount G S_u : ℝ) := by
    intro G
    dsimp only [M_count]
    rw [outNeighborCount_def]
    have hsub1 : reachedInCompl S S_u G ⊆ outNeighborFinset G S_u := fun v hv ↦ by
      obtain ⟨hvSc, x, hxSu, hadj⟩ := mem_reachedInCompl_iff.mp hv
      exact mem_outNeighborFinset_iff.mpr
        ⟨fun hvSu ↦ (Finset.mem_sdiff.mp hvSc).2 (Finset.mem_of_mem_erase hvSu),
          x, hxSu, hadj⟩
    have hsub2 : outNeighborFinset G S_u ⊆ insert u (reachedInCompl S S_u G) := fun v hv ↦ by
      obtain ⟨hvnotSu, x, hxSu, hadj⟩ := mem_outNeighborFinset_iff.mp hv
      by_cases hvu : v = u
      · exact Finset.mem_insert.mpr (Or.inl hvu)
      · refine Finset.mem_insert.mpr (Or.inr (mem_reachedInCompl_iff.mpr ⟨?_, x, hxSu, hadj⟩))
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
          fun hvS ↦ hvnotSu (Finset.mem_erase.mpr ⟨hvu, hvS⟩)⟩
    have hle1 : (reachedInCompl S S_u G).card ≤ (outNeighborFinset G S_u).card :=
      Finset.card_le_card hsub1
    have hle2 : (outNeighborFinset G S_u).card ≤ (reachedInCompl S S_u G).card + 1 :=
      (Finset.card_le_card hsub2).trans (Finset.card_insert_le u _)
    have hr1 : ((reachedInCompl S S_u G).card : ℝ) ≤ ((outNeighborFinset G S_u).card : ℝ) := by
      exact_mod_cast hle1
    have hr2 : ((outNeighborFinset G S_u).card : ℝ) ≤ ((reachedInCompl S S_u G).card : ℝ) + 1 := by
      exact_mod_cast hle2
    exact ⟨by linarith, hr1⟩
  set m_u : ℝ := ∫ G, (outNeighborCount G S_u : ℝ) ∂μ
  have hm_u_sum : m_u = ∑ v : {v : Fin n // v ∉ S_u}, μ[outVertInd S_u v.1] := by
    dsimp only [m_u]
    simp_rw [outNeighborCount_eq_sum_outVertInd]
    exact integral_finsetSum _ fun _ _ ↦ Integrable.of_finite
  have hchern := bernoulli_sum_two_sided_chernoff (μ := μ)
    (iIndepFun_outVertInd prob S_u)
    (fun _ ↦ Integrable.of_finite.aemeasurable)
    (fun _ ↦ Eventually.of_forall fun G ↦ by unfold outVertInd; split_ifs <;> norm_num)
    (η := 1 / 5) (by norm_num) (by norm_num)
  rw [← hm_u_sum] at hchern
  let GoodSu : Set (SimpleGraph (Fin n)) := {G | M_count G ≤ (6 / 5) * m_u}
  have hGoodSu_prob : 1 - 2 * Real.exp (-(3 / 400) * c₁ * (n : ℝ) * p) ≤ μ.real GoodSu := by
    have hcompl_sub : GoodSuᶜ ⊆
        {G | (1 / 5 : ℝ) * m_u ≤
          |(∑ v : {v : Fin n // v ∉ S_u}, outVertInd S_u v.1 G) - m_u|} := by
      intro G hG
      simp only [GoodSu, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG
      have hle : M_count G ≤ ∑ v : {v : Fin n // v ∉ S_u}, outVertInd S_u v.1 G := by
        rw [← outNeighborCount_eq_sum_outVertInd]
        exact (hM_bounds G).2
      change (1 / 5 : ℝ) * m_u ≤
        |(∑ v : {v : Fin n // v ∉ S_u}, outVertInd S_u v.1 G) - m_u|
      exact le_trans (by linarith) (le_abs_self _)
    have hexp_le : 2 * Real.exp (-((1 / 5 : ℝ) ^ 2 / 4) * m_u) ≤
        2 * Real.exp (-(3 / 400) * c₁ * (n : ℝ) * p) := by
      have hs'1 : (1 : ℝ) ≤ (s' : ℝ) := by exact_mod_cast hs'_pos
      have hm_u_ge : 3 * c₁ * (n : ℝ) * p / 4 ≤ m_u := by
        have hmul : 3 * c₁ * (n : ℝ) * p * 1 / 4 ≤ 3 * c₁ * (n : ℝ) * p * (s' : ℝ) / 4 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs'1 (by positivity)) (by norm_num)
        linarith
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      linarith
    have hcompl_le : μ.real GoodSuᶜ ≤ 2 * Real.exp (-(3 / 400) * c₁ * (n : ℝ) * p) :=
      (measureReal_mono_finite μ hcompl_sub).trans (hchern.trans hexp_le)
    have hsum1 := measureReal_add_compl_eq_one μ GoodSu
    linarith
  have hU_int_ge : (7 / 8) * c₁ * (n : ℝ) * p * μ.real GoodSu ≤ ∫ G, U_count G ∂μ := by
    have hU_sum : ∀ G : SimpleGraph (Fin n),
        U_count G = ∑ v ∈ Finset.univ \ S,
          (@ite _ (v ∈ unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n)))))
            (Classical.propDecidable _) (1 : ℝ) 0) *
          SimpleGraph.edgeMemIndicator s(u, v) G := by
      intro G
      dsimp only [U_count]
      rw [← Finset.sum_subset
        (unreachedInCompl_subset S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n)))))]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_; simp [hv]
      · intro v _ hvnot; simp [hvnot]
    simp_rw [hU_sum]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hfactor : ∀ v ∈ Finset.univ \ S,
        ∫ G, (@ite _ (v ∈ unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n)))))
            (Classical.propDecidable _) (1 : ℝ) 0) *
          SimpleGraph.edgeMemIndicator s(u, v) G ∂μ =
          (∫ G, (@ite _ (v ∈ unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n)))))
            (Classical.propDecidable _) (1 : ℝ) 0) ∂μ) * (prob s(u, v) : ℝ) := by
      intro v hvSc
      let S_pair : Bool → Finset (Sym2 (Fin n)) := fun b ↦ if b then B_Su else {s(u, v)}
      have hpair_disj : Pairwise fun b₁ b₂ : Bool ↦ Disjoint (S_pair b₁) (S_pair b₂) := by
        intro b₁ b₂ hne
        have hsub_v : ({s(u, v)} : Finset (Sym2 (Fin n))) ⊆ B_u_fin :=
          Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hvSc)
        cases b₁ <;> cases b₂
        · exact (hne rfl).elim
        · exact (hB_disj.mono_right hsub_v).symm
        · exact hB_disj.mono_right hsub_v
        · exact (hne rfl).elim
      have hpair_nd : ∀ b : Bool, ∀ e ∈ S_pair b, ¬ e.IsDiag := by
        intro b e he
        cases b
        · exact hB_u_nd e (Finset.mem_singleton.mp he ▸ Finset.mem_image_of_mem _ hvSc)
        · exact hB_Su_nd e he
      let g_pair : Bool → Set (Sym2 (Fin n)) → ℝ := fun b U ↦
        if b then @ite _ (v ∈ unreachedInCompl S S_u U) (Classical.propDecidable _) 1 0
        else @ite _ (s(u, v) ∈ U) (Classical.propDecidable _) 1 0
      have hind2 := SimpleGraph.iIndepFun_edgeSet_inter_inhomogeneousRandomMeasure
        (V := Fin n) (ι := Bool) prob hpair_disj hpair_nd g_pair
      have hindep := hind2.indepFun (show true ≠ false by decide)
      have hf1 : (fun G : SimpleGraph (Fin n) ↦
          g_pair true (G.edgeSet ∩ (S_pair true : Set (Sym2 (Fin n))))) =
          fun G ↦ @ite _ (v ∈ unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n)))))
            (Classical.propDecidable _) (1 : ℝ) 0 := by
        ext G
        simp [g_pair, S_pair]
      have hf2 : (fun G : SimpleGraph (Fin n) ↦
          g_pair false (G.edgeSet ∩ (S_pair false : Set (Sym2 (Fin n))))) =
          SimpleGraph.edgeMemIndicator s(u, v) := by
        ext G
        simp only [g_pair, S_pair, Bool.false_eq_true, ↓reduceIte, Finset.coe_singleton,
          Set.mem_inter_iff, Set.mem_singleton_iff, and_true]
        by_cases he : s(u, v) ∈ G.edgeSet <;> simp [he]
      rw [hf1, hf2] at hindep
      have hmul := IndepFun.integral_fun_mul_eq_mul_integral hindep
        Integrable.of_finite.aestronglyMeasurable Integrable.of_finite.aestronglyMeasurable
      have hv_nd : ¬ s(u, v).IsDiag := hB_u_nd s(u, v) (Finset.mem_image_of_mem _ hvSc)
      rw [SimpleGraph.integral_edgeMemIndicator_inhomogeneousRandomMeasure prob hv_nd] at hmul
      exact hmul
    rw [Finset.sum_congr rfl hfactor]
    have hswap :
        ∑ v ∈ Finset.univ \ S,
          (∫ G, (@ite _ (v ∈ unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n)))))
            (Classical.propDecidable _) (1 : ℝ) 0) ∂μ) * (prob s(u, v) : ℝ) =
        ∫ G, (∑ v ∈ unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n)))),
          (prob s(u, v) : ℝ)) ∂μ := by
      simp_rw [← integral_mul_const, ← integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      refine integral_congr_ae (Eventually.of_forall fun G ↦ ?_)
      dsimp only
      rw [← Finset.sum_subset
        (unreachedInCompl_subset S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n)))))]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_; simp [hv]
      · intro v _ hvnot; simp [hvnot]
    rw [hswap]
    have hpt_ge : ∀ G : SimpleGraph (Fin n),
        GoodSu.indicator (fun _ ↦ (7 / 8) * c₁ * (n : ℝ) * p) G ≤
          ∑ v ∈ unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n)))),
            (prob s(u, v) : ℝ) := by
      intro G
      by_cases hG : G ∈ GoodSu
      · rw [Set.indicator_of_mem hG]
        have hT_card_add :
            (unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n))))).card +
              (reachedInCompl S S_u G).card = (Finset.univ \ S).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1
            ext v
            rw [Finset.mem_union, hmem_T_iff, mem_reachedInCompl_iff]
            by_cases hex : ∃ x ∈ S_u, G.Adj x v <;> simp [hex]
          · refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
            exact ((hmem_T_iff G v).mp hv1).2 (mem_reachedInCompl_iff.mp hv2).2
        have hm_u_le : m_u ≤ (n : ℝ) / 10 := by
          have h1 : c₂ * (n : ℝ) * p * (s' : ℝ) ≤ (n : ℝ) / 10 := by
            have hpos10 : 0 < 10 * c₂ * p := by positivity
            have hsp : (s' : ℝ) * (10 * c₂ * p) ≤ 1 := (le_div_iff₀ hpos10).mp hs'_cap
            have hmul := mul_le_mul_of_nonneg_left hsp hn_pos.le
            linarith
          exact hih_up.trans h1
        have hM_le : M_count G ≤ (6 / 50) * (n : ℝ) := by
          have hG' : M_count G ≤ (6 / 5) * m_u := hG
          linarith
        have hSc_card : ((Finset.univ \ S).card : ℝ) = (n : ℝ) - ((s' + 1 : ℕ) : ℝ) := by
          have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
          have hc : (Finset.univ \ S).card = n - S.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
              Finset.card_univ, Fintype.card_fin]
          rw [hc, hScard, Nat.cast_sub (hScard ▸ hle)]
        have hs_le : ((s' + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 200 := hs_cap.trans hs_cap_n
        have hT_card_ge : (7 / 8) * (n : ℝ) ≤
            ((unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n))))).card : ℝ) := by
          have hcast :
              ((unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n))))).card : ℝ) +
                M_count G = ((Finset.univ \ S).card : ℝ) := by
            dsimp only [M_count]
            exact_mod_cast hT_card_add
          linarith
        have hu_notMem :
            u ∉ unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n)))) := by
          intro huT
          exact (Finset.mem_sdiff.mp (unreachedInCompl_subset S S_u _ huT)).2 huS
        have hα_ge : α * (Fintype.card (Fin n) : ℝ) ≤
            ((unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n))))).card : ℝ) := by
          rw [Fintype.card_fin]
          exact (mul_le_mul_of_nonneg_right hα hn_pos.le).trans hT_card_ge
        have hgoodT := hgood.sum_ge hu_notMem hα_ge
        have hc1p_nn : 0 ≤ c₁ * p := (mul_pos hc₁ hp_pos).le
        have hmul_T : c₁ * ((7 / 8) * (n : ℝ)) * p ≤
            c₁ * ((unreachedInCompl S S_u (G.edgeSet ∩ (B_Su : Set (Sym2 (Fin n))))).card : ℝ) *
              p := by
          have := mul_le_mul_of_nonneg_left hT_card_ge hc1p_nn
          linarith
        linarith
      · rw [Set.indicator_of_notMem hG]
        exact Finset.sum_nonneg fun v _ ↦ (prob s(u, v)).2.1
    have hint_le := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hpt_ge
    rw [integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_comm] at hint_le
    exact hint_le
  have hM_int_ge : m_u - 1 ≤ ∫ G, M_count G ∂μ := by
    have h1 : ∫ G, ((outNeighborCount G S_u : ℝ) - 1) ∂μ ≤ ∫ G, M_count G ∂μ :=
      integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ (hM_bounds G).1
    rw [integral_sub Integrable.of_finite (integrable_const 1), integral_const,
      probReal_univ, one_smul] at h1
    exact h1
  have hsum_int :
      ∫ G, (outNeighborCount G S : ℝ) ∂μ = ∫ G, M_count G ∂μ + ∫ G, U_count G ∂μ := by
    simp_rw [hsplit]
    exact integral_add Integrable.of_finite Integrable.of_finite
  rw [hsum_int, Nat.cast_add, Nat.cast_one]
  have h78 :
      (7 / 8) * c₁ * (n : ℝ) * p * (1 - 2 * Real.exp (-(3 / 400) * c₁ * (n : ℝ) * p)) ≤
        ∫ G, U_count G ∂μ :=
    (mul_le_mul_of_nonneg_left hGoodSu_prob (by positivity)).trans hU_int_ge
  have hexp_13 : 13 / 14 ≤ 1 - 2 * Real.exp (-(3 / 400) * c₁ * (n : ℝ) * p) := by linarith
  have hU_13 : (7 / 8) * c₁ * (n : ℝ) * p * (13 / 14) ≤ ∫ G, U_count G ∂μ :=
    (mul_le_mul_of_nonneg_left hexp_13 (by positivity)).trans h78
  linarith

/-- Step 1 expectation bounds (Equation (2.6) of `arXiv:2404.02267`): for
`p_n = C n^{-k/(k+1)}` with `C > 0` and `α ≤ 7 / 8`, eventually for all large `n`, every
`(α, c₁, c₂, p_n)`-good probability assignment `prob` and every subset `S : Finset (Fin n)` with
`1 ≤ S.card` and `(S.card : ℝ) ≤ 1 / (10 c₂ p_n)` satisfy
`3 c₁ n p_n |S| / 4 ≤ 𝔼[N_out(S)] ≤ c₂ n p_n |S|`. -/
theorem outNeighborCount_expectation_bounds {k : ℕ} {α c₁ c₂ C : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC0 : 0 < C) (hα : α ≤ 7 / 8) :
    ∀ᶠ n : ℕ in atTop,
      let p := C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))
      ∀ prob : Sym2 (Fin n) → unitInterval,
        IsGoodProbAssignment α c₁ c₂ p prob →
          ∀ S : Finset (Fin n), 1 ≤ S.card → (S.card : ℝ) ≤ 1 / (10 * c₂ * p) →
            3 * c₁ * (n : ℝ) * p * (S.card : ℝ) / 4 ≤
                ∫ G, (outNeighborCount G S : ℝ) ∂(inhomogeneousRandomMeasure (Fin n) prob) ∧
              ∫ G, (outNeighborCount G S : ℝ) ∂(inhomogeneousRandomMeasure (Fin n) prob) ≤
                c₂ * (n : ℝ) * p * (S.card : ℝ) := by
  have h_ev1 : ∀ᶠ n : ℕ in atTop, 16 ≤ n := eventually_ge_atTop 16
  let M : ℝ :=
    max (20 / (c₂ * C) + 1) (max (32 / (c₁ * C) + 1) (400 * Real.log 28 / (3 * c₁ * C) + 1))
  have h_ev2 : ∀ᶠ n : ℕ in atTop, M ≤ (n : ℝ) ^ (1 / (2 * ((k : ℝ) + 1))) :=
    rpow_half_step_tendsto.eventually (eventually_ge_atTop M)
  filter_upwards [h_ev1, h_ev2] with n hn16 hnM
  intro p prob hgood
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hp_pos : 0 < p := mul_pos hC0 (Real.rpow_pos_of_pos hn_pos _)
  set q : ℝ := (n : ℝ) ^ (1 / (2 * ((k : ℝ) + 1)))
  have hq_ge1 : 1 ≤ q := Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
  have hnp_eq : (n : ℝ) * p = C * (q * q) := by
    rw [mul_probScale_eq_rpow hn1, mul_assoc]
  have hq_M1 : 20 / (c₂ * C) < q :=
    lt_of_lt_of_le ((lt_add_one _).trans_le (le_max_left _ _)) hnM
  have hq_M2 : 32 / (c₁ * C) < q :=
    lt_of_lt_of_le ((lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_right _ _))) hnM
  have hq_M3 : 400 * Real.log 28 / (3 * c₁ * C) < q :=
    lt_of_lt_of_le ((lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_right _ _))) hnM
  have hc2np_gt20 : 20 < c₂ * ((n : ℝ) * p) := by
    have h1 : 20 < q * (c₂ * C) := (div_lt_iff₀ (mul_pos hc₂ hC0)).mp hq_M1
    have h2 : (c₂ * C) * q ≤ (c₂ * C) * (q * q) :=
      mul_le_mul_sq_of_one_le (by positivity) hq_ge1
    rw [hnp_eq]; linarith
  have hs_cap_n : 1 / (10 * c₂ * p) ≤ (n : ℝ) / 200 := by
    have hpos1 : 0 < 10 * c₂ * p := by positivity
    rw [div_le_div_iff₀ hpos1 (by norm_num)]
    linarith
  have hc1np_ge32 : 32 < c₁ * (n : ℝ) * p := by
    have h1 : 32 < q * (c₁ * C) := (div_lt_iff₀ (mul_pos hc₁ hC0)).mp hq_M2
    have h2 : (c₁ * C) * q ≤ (c₁ * C) * (q * q) :=
      mul_le_mul_sq_of_one_le (by positivity) hq_ge1
    rw [mul_assoc c₁, hnp_eq]; linarith
  have hexp_small : 2 * Real.exp (-(3 / 400) * c₁ * (n : ℝ) * p) ≤ 1 / 14 := by
    have h3c1C : 0 < 3 * c₁ * C := by positivity
    have h1 : 400 * Real.log 28 < q * (3 * c₁ * C) := (div_lt_iff₀ h3c1C).mp hq_M3
    have h2 : (3 * c₁ * C) * q ≤ (3 * c₁ * C) * (q * q) :=
      mul_le_mul_sq_of_one_le h3c1C.le hq_ge1
    have hlog28 : Real.log 28 ≤ (3 / 400) * c₁ * (n : ℝ) * p := by
      rw [show (3 / 400) * c₁ * (n : ℝ) * p = (1 / 400) * (3 * c₁ * ((n : ℝ) * p)) by ring, hnp_eq]
      linarith
    have hexp : Real.exp (-(3 / 400) * c₁ * (n : ℝ) * p) ≤ Real.exp (-Real.log 28) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 28)] at hexp
    linarith
  have hmain : ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ 1 / (10 * c₂ * p) →
      ∀ S : Finset (Fin n), S.card = s →
        3 * c₁ * (n : ℝ) * p * (s : ℝ) / 4 ≤
            ∫ G, (outNeighborCount G S : ℝ) ∂(inhomogeneousRandomMeasure (Fin n) prob) ∧
          ∫ G, (outNeighborCount G S : ℝ) ∂(inhomogeneousRandomMeasure (Fin n) prob) ≤
            c₂ * (n : ℝ) * p * (s : ℝ) := by
    intro s
    induction s with
    | zero => intro h0; omega
    | succ s' ih =>
      intro _ hs_cap S hScard
      have hup : ∫ G, (outNeighborCount G S : ℝ) ∂(inhomogeneousRandomMeasure (Fin n) prob) ≤
          c₂ * (n : ℝ) * p * ((s' + 1 : ℕ) : ℝ) := by
        have hScard_le : (S.card : ℝ) ≤ (Fintype.card (Fin n) : ℝ) / 8 := by
          rw [Fintype.card_fin, hScard]
          linarith [hs_cap.trans hs_cap_n]
        simpa [Fintype.card_fin, hScard] using
          outNeighborCount_expectation_le hc₂.le hp_pos.le hα hgood hScard_le
      refine ⟨?_, hup⟩
      rcases Nat.eq_zero_or_pos s' with rfl | hs'_pos
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hScard
        simp_rw [outNeighborCount_eq_sum_outVertInd]
        rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        have hsum_eq :
            (∑ v : {v : Fin n // v ∉ ({u} : Finset (Fin n))},
              ∫ G, outVertInd {u} v.1 G ∂(inhomogeneousRandomMeasure (Fin n) prob)) =
              ∑ v ∈ Finset.univ \ {u}, (prob s(u, v) : ℝ) := by
          calc
            _ = ∑ v : {v : Fin n // v ∉ ({u} : Finset (Fin n))},
                  (1 - ∏ x ∈ ({u} : Finset (Fin n)), (1 - (prob s(x, v.1) : ℝ))) :=
                Finset.sum_congr rfl fun v _ ↦ integral_outVertInd prob v.2
            _ = ∑ v : {v : Fin n // v ∉ ({u} : Finset (Fin n))}, (prob s(u, v.1) : ℝ) := by
                simp
            _ = ∑ v ∈ Finset.univ \ {u}, (prob s(u, v) : ℝ) :=
                sum_complSubtype_eq_finset ({u} : Finset (Fin n)) (fun v ↦ (prob s(u, v) : ℝ))
        rw [hsum_eq]
        have hcard_compl : (Finset.univ \ ({u} : Finset (Fin n))).card = n - 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
        have hcard_ge : α * (Fintype.card (Fin n) : ℝ) ≤
            ((Finset.univ \ ({u} : Finset (Fin n))).card : ℝ) := by
          rw [Fintype.card_fin, hcard_compl, Nat.cast_sub hn1, Nat.cast_one]
          have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 8 ≤ n by omega)
          have hαn : α * (n : ℝ) ≤ (7 / 8) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hα hn_pos.le
          linarith
        have hge := hgood.sum_ge (u := u) (S := Finset.univ \ {u}) (by simp) hcard_ge
        rw [hcard_compl, Nat.cast_sub hn1, Nat.cast_one] at hge
        have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
        have h34 : 3 * c₁ * (n : ℝ) * p * ((0 + 1 : ℕ) : ℝ) / 4 ≤ c₁ * ((n : ℝ) - 1) * p := by
          simp only [zero_add, Nat.cast_one, mul_one]
          nlinarith [mul_pos hc₁ hp_pos]
        exact h34.trans hge
      · obtain ⟨u, huS⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
        have hSu_card : (S.erase u).card = s' := by
          rw [Finset.card_erase_of_mem huS, hScard]; omega
        have hs'_cap : (s' : ℝ) ≤ 1 / (10 * c₂ * p) := by
          have hle : (s' : ℝ) ≤ ((s' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ s'
          exact hle.trans hs_cap
        obtain ⟨hih_lo, hih_up⟩ := ih hs'_pos hs'_cap (S.erase u) hSu_card
        exact expectation_insert_step hc₁ hc₂ hp_pos hα hn1 hs'_pos hc1np_ge32 hexp_small
          hs_cap_n hgood hScard hs_cap huS hih_lo hih_up
  intro S hS1 hScap
  exact hmain S.card hS1 hScap S rfl

end ExternalNeighborhood

/-! ### 3. Uniform good-expansion event `E_good` (Equation (2.9)) -/

section GoodExpansion

/-- The Step 1 uniform expansion property `E_good` (`arXiv:2404.02267`, lines 500–501): every
subset `S : Finset V` with `1 ≤ |S| ≤ 1 / (10 c₂ p)` has external neighborhood size satisfying
`c₁ |V| p |S| / 2 ≤ N_out(S) ≤ 2 c₂ |V| p |S|` (and hence `≤ 4 c₂ |V| p |S|`). -/
def IsGoodExpansion {V : Type*} [Fintype V] (c₁ c₂ p : ℝ) (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, 1 ≤ S.card → (S.card : ℝ) ≤ 1 / (10 * c₂ * p) →
    c₁ * (Fintype.card V : ℝ) * p * (S.card : ℝ) / 2 ≤ (outNeighborCount G S : ℝ) ∧
      (outNeighborCount G S : ℝ) ≤ 2 * c₂ * (Fintype.card V : ℝ) * p * (S.card : ℝ)

/-- Definitional unfolding of `IsGoodExpansion`. -/
theorem isGoodExpansion_def {V : Type*} [Fintype V] (c₁ c₂ p : ℝ) (G : SimpleGraph V) :
    IsGoodExpansion c₁ c₂ p G ↔
      ∀ S : Finset V, 1 ≤ S.card → (S.card : ℝ) ≤ 1 / (10 * c₂ * p) →
        c₁ * (Fintype.card V : ℝ) * p * (S.card : ℝ) / 2 ≤ (outNeighborCount G S : ℝ) ∧
          (outNeighborCount G S : ℝ) ≤ 2 * c₂ * (Fintype.card V : ℝ) * p * (S.card : ℝ) := by
  rfl

@[simp]
theorem isGoodExpansion_iff {V : Type*} [Fintype V] {c₁ c₂ p : ℝ} {G : SimpleGraph V} :
    IsGoodExpansion c₁ c₂ p G ↔
      ∀ S : Finset V, 1 ≤ S.card → (S.card : ℝ) ≤ 1 / (10 * c₂ * p) →
        c₁ * (Fintype.card V : ℝ) * p * (S.card : ℝ) / 2 ≤ (outNeighborCount G S : ℝ) ∧
          (outNeighborCount G S : ℝ) ≤ 2 * c₂ * (Fintype.card V : ℝ) * p * (S.card : ℝ) := by
  rfl

/-- Under `IsGoodExpansion c₁ c₂ p G`, the paper's relaxed `4 c₂ |V| p |S|` upper bound holds for
every permissible `S`. -/
theorem IsGoodExpansion.outNeighborCount_le_four {V : Type*} [Fintype V] {c₁ c₂ p : ℝ}
    (hc₂ : 0 ≤ c₂) (hp : 0 ≤ p) {G : SimpleGraph V} (h : IsGoodExpansion c₁ c₂ p G)
    {S : Finset V} (hS1 : 1 ≤ S.card) (hScap : (S.card : ℝ) ≤ 1 / (10 * c₂ * p)) :
    (outNeighborCount G S : ℝ) ≤ 4 * c₂ * (Fintype.card V : ℝ) * p * (S.card : ℝ) := by
  have h2 := (h S hS1 hScap).2
  have hnn : 0 ≤ c₂ * (Fintype.card V : ℝ) * p * (S.card : ℝ) := by positivity
  linarith

private lemma nat_choose_le_pow (n s : ℕ) : n.choose s ≤ n ^ s := by
  induction n generalizing s with
  | zero =>
    cases s <;> simp
  | succ n ih =>
    cases s with
    | zero => simp
    | succ s =>
      rw [Nat.choose_succ_succ]
      cases s with
      | zero => simp; omega
      | succ s' =>
        have h1 := ih (s' + 1)
        have h2 := ih (s' + 2)
        have hpow : n ^ (s' + 1) + n ^ (s' + 2) ≤ (n + 1) ^ (s' + 2) := by
          calc
            n ^ (s' + 1) + n ^ (s' + 2) = n ^ s' * (n + n ^ 2) := by ring
            _ ≤ (n + 1) ^ s' * (n + 1) ^ 2 := by
                refine Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ n) s') ?_
                nlinarith
            _ = (n + 1) ^ (s' + 2) := by ring
        exact (Nat.add_le_add h1 h2).trans hpow

private lemma mul_one_sub_sum_geom_Icc {r : ℝ} (m : ℕ) :
    (1 - r) * ∑ s ∈ Finset.Icc 1 (m + 1), r ^ s = r - r ^ (m + 2) := by
  induction m with
  | zero => simp; ring
  | succ m ihm =>
    have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ihm]
    ring

private lemma sum_geom_Icc_one_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (n : ℕ) :
    ∑ s ∈ Finset.Icc 1 n, r ^ s ≤ 2 * r := by
  cases n with
  | zero => simp; linarith
  | succ m =>
    have htel := mul_one_sub_sum_geom_Icc (r := r) m
    have hrn : 0 ≤ r ^ (m + 2) := pow_nonneg hr0 _
    nlinarith

/-- Step 1 high-probability bound for `E_good` (Equation (2.9) of `arXiv:2404.02267`): there exists
a constant `C₁ > 0` such that eventually for all large `n`, every `(α, c₁, c₂, p_n)`-good
probability assignment `prob` satisfies
`ℙ(E_good) ≥ 1 - 2 exp(-C₁ n p_n)`. -/
theorem measureReal_isGoodExpansion_ge {k : ℕ} {α c₁ c₂ C : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC0 : 0 < C) (hα : α ≤ 7 / 8) :
    ∃ C₁ > 0, ∀ᶠ n : ℕ in atTop,
      let p := C * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) + 1))
      ∀ prob : Sym2 (Fin n) → unitInterval,
        IsGoodProbAssignment α c₁ c₂ p prob →
          1 - 2 * Real.exp (-C₁ * (n : ℝ) * p) ≤
            (inhomogeneousRandomMeasure (Fin n) prob).real
              {G | IsGoodExpansion c₁ c₂ p G} := by
  let C₁ : ℝ := c₁ / 256
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos, ?_⟩
  have h_exp := outNeighborCount_expectation_bounds (k := k) hc₁ hc₂ hC0 hα
  let M : ℝ := max (2 * ((k : ℝ) + 1) / (C₁ * C) + 1) (Real.log 2 / (C₁ * C) + 1)
  have h_rpow : ∀ᶠ n : ℕ in atTop, M ≤ (n : ℝ) ^ (1 / (2 * ((k : ℝ) + 1))) :=
    rpow_half_step_tendsto.eventually (eventually_ge_atTop M)
  filter_upwards [eventually_ge_atTop 2, h_exp, h_rpow] with n hn2 hexp_n hnM
  intro p prob hgood
  set μ := inhomogeneousRandomMeasure (Fin n) prob
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
  have hp_pos : 0 < p := mul_pos hC0 (Real.rpow_pos_of_pos hn_pos _)
  set q : ℝ := (n : ℝ) ^ (1 / (2 * ((k : ℝ) + 1)))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hn_pos _
  have hq_ge1 : 1 ≤ q := Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
  have hnp_eq : (n : ℝ) * p = C * (q * q) := by
    rw [mul_probScale_eq_rpow hn1, mul_assoc]
  have hC₁np_ge_log : Real.log (n : ℝ) ≤ C₁ * (n : ℝ) * p := by
    have hlog := log_le_rpow_half_step (k := k) hn1
    have hM1 : 2 * ((k : ℝ) + 1) / (C₁ * C) < q :=
      lt_of_lt_of_le ((lt_add_one _).trans_le (le_max_left _ _)) hnM
    have hpos : 0 < C₁ * C := mul_pos hC₁_pos hC0
    have h1 : 2 * ((k : ℝ) + 1) < q * (C₁ * C) := (div_lt_iff₀ hpos).mp hM1
    have hmul : (2 * ((k : ℝ) + 1)) * q ≤ (C₁ * C * q) * q :=
      mul_le_mul_of_nonneg_right (by linarith) hq_pos.le
    have hid : C₁ * (n : ℝ) * p = (C₁ * C * q) * q := by
      rw [mul_assoc C₁, hnp_eq]; ring
    linarith
  have hC₁np_ge_log2 : Real.log 2 ≤ C₁ * (n : ℝ) * p := by
    have hM2 : Real.log 2 / (C₁ * C) < q :=
      lt_of_lt_of_le ((lt_add_one _).trans_le (le_max_right _ _)) hnM
    have hpos : 0 < C₁ * C := mul_pos hC₁_pos hC0
    have h1 : Real.log 2 < q * (C₁ * C) := (div_lt_iff₀ hpos).mp hM2
    have h2 : (C₁ * C) * q ≤ (C₁ * C) * (q * q) :=
      mul_le_mul_sq_of_one_le hpos.le hq_ge1
    rw [mul_assoc C₁, hnp_eq]
    linarith
  let BadS : Finset (Fin n) → Set (SimpleGraph (Fin n)) := fun S ↦
    {G | ¬ (c₁ * (n : ℝ) * p * (S.card : ℝ) / 2 ≤ (outNeighborCount G S : ℝ) ∧
      (outNeighborCount G S : ℝ) ≤ 2 * c₂ * (n : ℝ) * p * (S.card : ℝ))}
  have hBadS_le : ∀ S : Finset (Fin n), 1 ≤ S.card → (S.card : ℝ) ≤ 1 / (10 * c₂ * p) →
      μ.real (BadS S) ≤ Real.exp (-2 * C₁ * (n : ℝ) * p * (S.card : ℝ)) := by
    intro S hS1 hScap
    obtain ⟨hm_lo, hm_up⟩ := hexp_n prob hgood S hS1 hScap
    set m : ℝ := ∫ G, (outNeighborCount G S : ℝ) ∂μ
    have hm_sum : m = ∑ v : {v : Fin n // v ∉ S}, μ[outVertInd S v.1] := by
      dsimp only [m]
      simp_rw [outNeighborCount_eq_sum_outVertInd]
      exact integral_finsetSum _ fun _ _ ↦ Integrable.of_finite
    have hchern := bernoulli_sum_two_sided_chernoff (μ := μ)
      (iIndepFun_outVertInd prob S)
      (fun _ ↦ Integrable.of_finite.aemeasurable)
      (fun _ ↦ Eventually.of_forall fun G ↦ by unfold outVertInd; split_ifs <;> norm_num)
      (η := 1 / 4) (by norm_num) (by norm_num)
    rw [← hm_sum] at hchern
    have hsub : BadS S ⊆
        {G | (1 / 4 : ℝ) * m ≤ |(∑ v : {v : Fin n // v ∉ S}, outVertInd S v.1 G) - m|} := by
      intro G hG
      simp only [BadS, Set.mem_ofPred_eq, not_and_or, not_le] at hG
      change (1 / 4 : ℝ) * m ≤ |(∑ v : {v : Fin n // v ∉ S}, outVertInd S v.1 G) - m|
      rw [← outNeighborCount_eq_sum_outVertInd]
      rcases hG with hlt | hgt
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
    have hS1_real : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS1
    have hexp_bound : 2 * Real.exp (-((1 / 4 : ℝ) ^ 2 / 4) * m) ≤
        Real.exp (-2 * C₁ * (n : ℝ) * p * (S.card : ℝ)) := by
      have hlog2_le : Real.log 2 ≤ C₁ * (n : ℝ) * p * (S.card : ℝ) := by
        calc
          Real.log 2 ≤ C₁ * (n : ℝ) * p * 1 := by linarith
          _ ≤ C₁ * (n : ℝ) * p * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_left hS1_real (by positivity)
      have hrate : -((1 / 4 : ℝ) ^ 2 / 4) * m ≤
          -3 * C₁ * (n : ℝ) * p * (S.card : ℝ) := by
        dsimp only [C₁]
        linarith
      calc
        2 * Real.exp (-((1 / 4 : ℝ) ^ 2 / 4) * m) =
            Real.exp (Real.log 2 + (-((1 / 4 : ℝ) ^ 2 / 4) * m)) := by
              rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ Real.exp (-2 * C₁ * (n : ℝ) * p * (S.card : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith)
    exact (measureReal_mono_finite μ hsub).trans (hchern.trans hexp_bound)
  classical
  let permFinset : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S : Finset (Fin n) ↦
      1 ≤ S.card ∧ (S.card : ℝ) ≤ 1 / (10 * c₂ * p)
  have hcompl_sub : {G : SimpleGraph (Fin n) | IsGoodExpansion c₁ c₂ p G}ᶜ ⊆
      ⋃ S ∈ permFinset, BadS S := by
    intro G hG
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, isGoodExpansion_iff, Fintype.card_fin,
      not_forall, exists_prop] at hG
    obtain ⟨S, hS1, hScap, hbad⟩ := hG
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS1, hScap⟩) hbad
  have hunion_le : μ.real (⋃ S ∈ permFinset, BadS S) ≤ 2 * Real.exp (-C₁ * (n : ℝ) * p) := by
    calc
      μ.real (⋃ S ∈ permFinset, BadS S) ≤ ∑ S ∈ permFinset, μ.real (BadS S) :=
        measureReal_biUnion_finset_le' μ permFinset BadS
      _ ≤ ∑ S ∈ permFinset, Real.exp (-2 * C₁ * (n : ℝ) * p * (S.card : ℝ)) :=
        Finset.sum_le_sum fun S hS ↦
          hBadS_le S (Finset.mem_filter.mp hS).2.1 (Finset.mem_filter.mp hS).2.2
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S ↦ 1 ≤ S.card),
            Real.exp (-2 * C₁ * (n : ℝ) * p * (S.card : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_)
          (fun _ _ _ ↦ (Real.exp_pos _).le)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, (Finset.mem_filter.mp hS).2.1⟩
      _ = ∑ s ∈ Finset.Icc 1 n,
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              Real.exp (-2 * C₁ * (n : ℝ) * p * (S.card : ℝ)) := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_Icc, Finset.mem_powersetCard]
          refine ⟨fun h1 ↦ ⟨S.card, ⟨h1, by simpa using Finset.card_le_univ S⟩,
              Finset.subset_univ S, rfl⟩, ?_⟩
          rintro ⟨s, ⟨hs1, _⟩, ⟨_, rfl⟩⟩
          exact hs1
        · intro s₁ _ s₂ _ hne
          refine Finset.disjoint_left.mpr fun S h₁ h₂ ↦ hne ?_
          rw [← (Finset.mem_powersetCard.mp h₁).2, (Finset.mem_powersetCard.mp h₂).2]
      _ ≤ ∑ s ∈ Finset.Icc 1 n, (Real.exp (-C₁ * (n : ℝ) * p)) ^ s := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hconst : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            Real.exp (-2 * C₁ * (n : ℝ) * p * (S.card : ℝ)) =
            (n.choose s : ℝ) * Real.exp (-2 * C₁ * (n : ℝ) * p * (s : ℝ)) := by
          trans ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              Real.exp (-2 * C₁ * (n : ℝ) * p * (s : ℝ))
          · refine Finset.sum_congr rfl fun S hS ↦ ?_
            rw [(Finset.mem_powersetCard.mp hS).2]
          · simp [Finset.card_powersetCard]
        rw [hconst, ← Real.exp_nat_mul]
        have hchoose : (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast nat_choose_le_pow n s
        have hpow_exp : (n : ℝ) ^ s = Real.exp ((s : ℝ) * Real.log (n : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]
        calc
          (n.choose s : ℝ) * Real.exp (-2 * C₁ * (n : ℝ) * p * (s : ℝ))
            ≤ (n : ℝ) ^ s * Real.exp (-2 * C₁ * (n : ℝ) * p * (s : ℝ)) :=
              mul_le_mul_of_nonneg_right hchoose (Real.exp_pos _).le
          _ = Real.exp ((s : ℝ) * Real.log (n : ℝ) + (-2 * C₁ * (n : ℝ) * p * (s : ℝ))) := by
              rw [hpow_exp, Real.exp_add]
          _ ≤ Real.exp ((s : ℝ) * (-C₁ * (n : ℝ) * p)) := by
              refine Real.exp_le_exp.mpr ?_
              have hs_nn : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
              have hm := mul_le_mul_of_nonneg_left hC₁np_ge_log hs_nn
              linarith
      _ ≤ 2 * Real.exp (-C₁ * (n : ℝ) * p) := by
        refine sum_geom_Icc_one_le_two_mul (Real.exp_pos _).le ?_ n
        have hle : Real.exp (-C₁ * (n : ℝ) * p) ≤ Real.exp (-Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith)
        rwa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), inv_eq_one_div] at hle
  have hprob_compl := measureReal_add_compl_eq_one μ {G | IsGoodExpansion c₁ c₂ p G}
  have hbad := (measureReal_mono_finite μ hcompl_sub).trans hunion_le
  linarith

end GoodExpansion

end Papers.arxiv_2404_02267
