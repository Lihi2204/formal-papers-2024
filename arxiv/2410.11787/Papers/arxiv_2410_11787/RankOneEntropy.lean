module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Non-recurrence and
   divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms", arXiv:2410.11787,
   https://arxiv.org/abs/2410.11787. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Papers.arxiv_2410_11787.EntropyApprox
public import Papers.arxiv_2410_11787.GordinHomoclinic
public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.RankOneDynamics

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Order.Partition.Finpartition

/-!
# Zero Kolmogorov–Sinai Entropy for Rank-One Poisson Suspensions and Products

Proves that the Poisson suspension of any rank-one transformation `p : RankOneParams` has zero
Kolmogorov–Sinai entropy (`kolmogorovSinaiEntropy_poissonAut_eq_zero`), and that the binary
product of zero-entropy measure-preserving probability transformations has zero Kolmogorov–Sinai
entropy (`kolmogorovSinaiEntropy_prod_eq_zero`).

## Main declarations

- `Papers.«arxiv-2410.11787».kolmogorovSinaiEntropy_poissonAut_eq_zero`: zero entropy for the
  Poisson suspension of any rank-one transformation.
- `Papers.«arxiv-2410.11787».kolmogorovSinaiEntropy_prod_eq_zero`: zero entropy for the binary
  product of two zero-entropy probability-preserving systems.

## Source correspondence

Corresponds to the zero-entropy properties in Sections 2–4 of `arXiv:2410.11787`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal symmDiff Topology

namespace Papers.arxiv_2410_11787

/-! ### 1. Zero Entropy of Rank-One Poisson Suspensions -/

section RankOnePoissonEntropy


private lemma measurable_const_with {Ω M : Type*} (m : MeasurableSpace Ω) [MeasurableSpace M]
    (c : M) : Measurable[m] (fun _ : Ω ↦ c) := by
  let _ : MeasurableSpace Ω := m
  exact measurable_const

private lemma measurable_ite_with {Ω M : Type*} (m : MeasurableSpace Ω) [MeasurableSpace M]
    {p : Ω → Prop} [DecidablePred p] {f g : Ω → M}
    (hp : MeasurableSet[m] {ω | p ω}) (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ if p ω then f ω else g ω) := by
  let _ : MeasurableSpace Ω := m
  exact Measurable.ite hp hf hg

private lemma measurable_finset_sum_with {ι Ω M : Type*} [AddCommMonoid M]
    (m : MeasurableSpace Ω) [MeasurableSpace M] [MeasurableAdd₂ M]
    (s : Finset ι) (f : ι → Ω → M) (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  let _ : MeasurableSpace Ω := m
  exact Finset.measurable_sum s hf

private lemma measurable_sub_with {Ω M : Type*} [Sub M]
    (m : MeasurableSpace Ω) [MeasurableSpace M] [MeasurableSub₂ M]
    {f g : Ω → M} (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ f ω - g ω) := by
  let _ : MeasurableSpace Ω := m
  exact hf.sub hg

private def stageTopPart (p : RankOneParams) (j : ℕ) :
    Finpartition (Set.univ : Set (Measure PhaseSpace)) :=
  Finpartition.bipartition
    {θ : Measure PhaseSpace | θ (p.floorSetIoi j (p.height j - 1)) = 0}

private def stageRefinement (p : RankOneParams) (j : ℕ) :
    Finpartition (Set.univ : Set (Measure PhaseSpace)) :=
  (stageTopPart p j).dynamicalRefinement (poissonAut p.equiv p.measurePreserving) (p.height j)

private lemma measurableSet_stageTopPart (p : RankOneParams) (j : ℕ) :
    ∀ A ∈ (stageTopPart p j).parts, MeasurableSet A := by
  intro A hA
  let E : Set (Measure PhaseSpace) :=
    {θ : Measure PhaseSpace | θ (p.floorSetIoi j (p.height j - 1)) = 0}
  have hEm : MeasurableSet E :=
    (Measure.measurable_coe (p.measurableSet_floorSetIoi j _)) (measurableSet_singleton 0)
  rw [stageTopPart, Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
    Finset.mem_singleton] at hA
  rcases hA.2 with rfl | rfl
  · exact hEm
  · exact hEm.compl

private lemma measurableSet_stageRefinement (p : RankOneParams) (j : ℕ) :
    ∀ C ∈ (stageRefinement p j).parts, MeasurableSet C :=
  fun _ ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement
    (measurableSet_stageTopPart p j)
    (poissonAut p.equiv p.measurePreserving).measurable (p.height j)

private lemma poissonLaw_floorSetIoi_eq_zero (p : RankOneParams) (j i : ℕ) :
    phaseVol.poissonLaw {θ : Measure PhaseSpace | θ (p.floorSetIoi j i) = 0} =
      ENNReal.ofReal (Real.exp (-p.floorLen j)) := by
  have hmeas : MeasurableSet (p.floorSetIoi j i) := p.measurableSet_floorSetIoi j i
  have hfin : phaseVol (p.floorSetIoi j i) < ⊤ := by
    rw [p.volume_floorSetIoi]
    exact ENNReal.ofReal_lt_top
  have hlaw := (isPoissonRandomMeasure_poissonLaw phaseVol).hasLaw hmeas hfin
  change phaseVol.poissonLaw ((fun ω : Measure PhaseSpace ↦ (id ω) (p.floorSetIoi j i)) ⁻¹'
    {(0 : ℝ≥0∞)}) = ENNReal.ofReal (Real.exp (-p.floorLen j))
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
    hlaw.map_eq, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(0 : ℝ≥0∞)} = {0} := by
    ext n
    simp
  have hr_eq : (phaseVol (p.floorSetIoi j i)).toNNReal = (p.floorLen j).toNNReal := by
    ext
    change (phaseVol (p.floorSetIoi j i)).toReal = ((p.floorLen j).toNNReal : ℝ)
    rw [p.volume_floorSetIoi, ENNReal.toReal_ofReal (p.floorLen_pos j).le,
      Real.coe_toNNReal _ (p.floorLen_pos j).le]
  rw [hpre, poissonMeasure_singleton, hr_eq]
  simp [Real.coe_toNNReal _ (p.floorLen_pos j).le]

private lemma tendsto_dynamicalPartitionEntropy_stageRefinement (p : RankOneParams) :
    Tendsto (fun j : ℕ ↦
      dynamicalPartitionEntropy (poissonAut p.equiv p.measurePreserving)
        phaseVol.poissonLaw (stageRefinement p j)) atTop (𝓝 0) := by
  let T := poissonAut p.equiv p.measurePreserving
  let hT := measurePreserving_poissonAut p.equiv p.measurePreserving
  let μ₀ := phaseVol.poissonLaw
  have hle : ∀ j : ℕ,
      dynamicalPartitionEntropy T μ₀ (stageRefinement p j) ≤
        Real.negMulLog (Real.exp (-p.floorLen j)) +
          Real.negMulLog (1 - Real.exp (-p.floorLen j)) := by
    intro j
    have href : dynamicalPartitionEntropy T μ₀ (stageRefinement p j) =
        dynamicalPartitionEntropy T μ₀ (stageTopPart p j) :=
      hT.dynamicalPartitionEntropy_dynamicalRefinement
        (measurableSet_stageTopPart p j) (p.height_pos j)
    have hstep := hT.dynamicalPartitionEntropy_le_partitionEntropy (measurableSet_stageTopPart p j)
    let Aj : Set (Measure PhaseSpace) :=
      {θ : Measure PhaseSpace | θ (p.floorSetIoi j (p.height j - 1)) = 0}
    have hAj_meas : MeasurableSet Aj :=
      (Measure.measurable_coe (p.measurableSet_floorSetIoi j _)) (measurableSet_singleton 0)
    have hpart : partitionEntropy μ₀ (stageTopPart p j) ≤
        Real.negMulLog (μ₀.real Aj) + Real.negMulLog (μ₀.real Ajᶜ) :=
      partitionEntropy_bipartition_le Aj
    have hreal : μ₀.real Aj = Real.exp (-p.floorLen j) := by
      rw [Measure.real, poissonLaw_floorSetIoi_eq_zero, ENNReal.toReal_ofReal (by positivity)]
    have hreal_c : μ₀.real Ajᶜ = 1 - Real.exp (-p.floorLen j) := by
      rw [measureReal_compl hAj_meas, probReal_univ, hreal]
    rw [href]
    exact hstep.trans (hpart.trans_eq (by rw [hreal, hreal_c]))
  have htend_rhs : Tendsto (fun j : ℕ ↦
      Real.negMulLog (Real.exp (-p.floorLen j)) +
        Real.negMulLog (1 - Real.exp (-p.floorLen j))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun j : ℕ ↦ -p.floorLen j) atTop (𝓝 0) := by
      simpa using p.tendsto_floorLen.neg
    have hexp : Tendsto (fun j : ℕ ↦ Real.exp (-p.floorLen j)) atTop (𝓝 1) := by
      have hc : Tendsto (Real.exp ∘ fun j : ℕ ↦ -p.floorLen j) atTop (𝓝 (Real.exp 0)) :=
        (Real.continuous_exp.tendsto 0).comp hneg
      simpa [Function.comp_def] using hc
    have h1 : Tendsto (fun j : ℕ ↦ Real.negMulLog (Real.exp (-p.floorLen j))) atTop (𝓝 0) := by
      have hc : Tendsto (Real.negMulLog ∘ fun j : ℕ ↦ Real.exp (-p.floorLen j))
          atTop (𝓝 (Real.negMulLog 1)) :=
        (Real.continuous_negMulLog.tendsto 1).comp hexp
      simpa [Function.comp_def] using hc
    have hsub1 : Tendsto (fun j : ℕ ↦ 1 - Real.exp (-p.floorLen j)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
    have h2 : Tendsto (fun j : ℕ ↦ Real.negMulLog (1 - Real.exp (-p.floorLen j)))
        atTop (𝓝 0) := by
      have hc : Tendsto (Real.negMulLog ∘ fun j : ℕ ↦ 1 - Real.exp (-p.floorLen j))
          atTop (𝓝 (Real.negMulLog 0)) :=
        (Real.continuous_negMulLog.tendsto 0).comp hsub1
      simpa [Function.comp_def] using hc
    simpa using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
    (fun j ↦ dynamicalPartitionEntropy_nonneg _ _) hle

private lemma preimage_iterate_stageTopSet (p : RankOneParams) (j q : ℕ) (hq : q < p.height j) :
    ((poissonAut p.equiv p.measurePreserving)^[p.height j - 1 - q]) ⁻¹'
        {θ : Measure PhaseSpace | θ (p.floorSetIoi j (p.height j - 1)) = 0} =
      {θ : Measure PhaseSpace | θ (p.floorSetIoi j q) = 0} := by
  let h := p.height j
  have hh : 0 < h := p.height_pos j
  let k := h - 1 - q
  have hqk : q + k = h - 1 := by omega
  have hlt : q + k < h := by omega
  ext θ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, poissonAut_iterate_apply]
  rw [Measure.map_apply (p.equiv.measurable.iterate k) (p.measurableSet_floorSetIoi j _)]
  change θ ((p.equiv^[k]) ⁻¹' p.floorSetIoi j (h - 1)) = 0 ↔ θ (p.floorSetIoi j q) = 0
  rw [← hqk, p.preimage_iterate_floorSetIoi j hlt]

private lemma measurableSet_floorSetIoi_eq_zero_stageRefinement (p : RankOneParams)
    (j q : ℕ) (hq : q < p.height j) :
    MeasurableSet[MeasurableSpace.generateFrom
      ((stageRefinement p j).parts : Set (Set (Measure PhaseSpace)))]
      {θ : Measure PhaseSpace | θ (p.floorSetIoi j q) = 0} := by
  let T := poissonAut p.equiv p.measurePreserving
  let Aj : Set (Measure PhaseSpace) :=
    {θ : Measure PhaseSpace | θ (p.floorSetIoi j (p.height j - 1)) = 0}
  let h := p.height j
  have hh : 0 < h := p.height_pos j
  let k := h - 1 - q
  have hk : k < p.height j := by change h - 1 - q < h; omega
  have hpre_eq : (T^[k]) ⁻¹' Aj = {θ : Measure PhaseSpace | θ (p.floorSetIoi j q) = 0} :=
    preimage_iterate_stageTopSet p j q hq
  rw [← hpre_eq]
  have href : stageRefinement p j ≤ (stageTopPart p j).preimage (T^[k]) :=
    dynamicalRefinement_le_preimage_iterate (stageTopPart p j) T hk
  refine generateFrom_parts_mono href _ (MeasurableSpace.measurableSet_generateFrom ?_)
  simp only [Finpartition.parts_preimage, Finset.mem_coe, Finset.mem_erase, Finset.mem_image]
  have hAj_ne : Aj ≠ (⊥ : Set (Measure PhaseSpace)) := by
    intro hbot
    have h0 : (0 : Measure PhaseSpace) ∈ Aj := by simp [Aj]
    rw [hbot] at h0
    exact h0
  have hpre_ne : (T^[k]) ⁻¹' Aj ≠ (⊥ : Set (Measure PhaseSpace)) := by
    intro hbot
    have h0 : (0 : Measure PhaseSpace) ∈ (T^[k]) ⁻¹' Aj := by
      simp [Aj, T, poissonAut_iterate_apply]
    rw [hbot] at h0
    exact h0
  exact ⟨hpre_ne, Aj, Finpartition.mem_bipartition_of_ne_bot hAj_ne, rfl⟩

private lemma measurableSpace_stageRefinement_mono (p : RankOneParams) (j : ℕ) :
    MeasurableSpace.generateFrom
        ((stageRefinement p j).parts : Set (Set (Measure PhaseSpace))) ≤
      MeasurableSpace.generateFrom
        ((stageRefinement p (j + 1)).parts : Set (Set (Measure PhaseSpace))) := by
  let T := poissonAut p.equiv p.measurePreserving
  let Aj : Set (Measure PhaseSpace) :=
    {θ : Measure PhaseSpace | θ (p.floorSetIoi j (p.height j - 1)) = 0}
  let ℱnext := MeasurableSpace.generateFrom
    ((stageRefinement p (j + 1)).parts : Set (Set (Measure PhaseSpace)))
  have hpre_meas : ∀ k < p.height j, MeasurableSet[ℱnext] ((T^[k]) ⁻¹' Aj) := by
    intro k hk
    let h := p.height j
    have hh : 0 < h := p.height_pos j
    let q := h - 1 - k
    have hq : q < p.height j := by change h - 1 - k < h; omega
    have hkq : p.height j - 1 - q = k := by change h - 1 - (h - 1 - k) = k; omega
    have hpre_eq : (T^[k]) ⁻¹' Aj = {θ : Measure PhaseSpace | θ (p.floorSetIoi j q) = 0} := by
      have h' := preimage_iterate_stageTopSet p j q hq
      rwa [hkq] at h'
    rw [hpre_eq]
    have hbi : p.floorSetIoi j q =
        ⋃ c ∈ Finset.range (p.r j), p.floorSetIoi (j + 1) (p.colStart j c + q) :=
      p.floorSetIoi_eq_biUnion_cols j hq
    have hinter : {θ : Measure PhaseSpace | θ (p.floorSetIoi j q) = 0} =
        ⋂ c ∈ Finset.range (p.r j),
          {θ : Measure PhaseSpace | θ (p.floorSetIoi (j + 1) (p.colStart j c + q)) = 0} := by
      ext θ
      simp only [hbi, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
        measure_iUnion_null_iff]
    rw [hinter]
    have hind_range : ∀ n ≤ p.r j, MeasurableSet[ℱnext]
        (⋂ c ∈ Finset.range n,
          {θ : Measure PhaseSpace | θ (p.floorSetIoi (j + 1) (p.colStart j c + q)) = 0}) := by
      intro n hn
      induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
        exact @MeasurableSet.univ _ ℱnext
      | succ n ih =>
        have hsplit : (⋂ c ∈ Finset.range (n + 1),
            {θ : Measure PhaseSpace | θ (p.floorSetIoi (j + 1) (p.colStart j c + q)) = 0}) =
            (⋂ c ∈ Finset.range n,
              {θ : Measure PhaseSpace | θ (p.floorSetIoi (j + 1) (p.colStart j c + q)) = 0}) ∩
            {θ : Measure PhaseSpace | θ (p.floorSetIoi (j + 1) (p.colStart j n + q)) = 0} := by
          ext θ
          simp only [Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq, Set.mem_inter_iff]
          exact ⟨fun h ↦ ⟨fun c hc ↦ h c (Or.inl hc), h n (Or.inr rfl)⟩,
            fun ⟨h1, h2⟩ c hc ↦ hc.elim (h1 c) (fun hcn ↦ hcn ▸ h2)⟩
        rw [hsplit]
        refine MeasurableSet.inter (ih (Nat.le_of_succ_le hn)) ?_
        have hlt := p.colStart_add_lt_top j ⟨n, hn⟩ hq
        exact measurableSet_floorSetIoi_eq_zero_stageRefinement p (j + 1) (p.colStart j n + q)
          (Nat.lt_of_succ_lt hlt)
    exact hind_range (p.r j) le_rfl
  have hind : ∀ n ≤ p.height j, ∀ C ∈ ((stageTopPart p j).dynamicalRefinement T n).parts,
      MeasurableSet[ℱnext] C := by
    intro n hn
    induction n with
    | zero =>
      intro C hC
      rw [Finpartition.dynamicalRefinement_zero] at hC
      have hsub := Finpartition.parts_top_subset Set.univ hC
      rw [Finset.mem_singleton] at hsub
      exact hsub ▸ @MeasurableSet.univ _ ℱnext
    | succ n ih =>
      intro C hC
      rw [Finpartition.dynamicalRefinement_add, Finpartition.dynamicalRefinement_one] at hC
      refine @measurableSet_of_mem_inf _ ℱnext _ _
        (fun D hD ↦ ih (Nat.le_of_succ_le hn) D hD) (fun D hD ↦ ?_) C hC
      obtain ⟨_, E, hE, rfl⟩ := (Finpartition.mem_parts_preimage_iff).mp hD
      rw [stageTopPart, Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton] at hE
      rcases hE.2 with rfl | rfl
      · exact hpre_meas n hn
      · rw [Set.preimage_compl]
        exact @MeasurableSet.compl _ _ ℱnext (hpre_meas n hn)
  exact MeasurableSpace.generateFrom_le (hind (p.height j) le_rfl)

private lemma real_one_sub_exp_sub_mul_exp_le_sq {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.exp (-x) - Real.exp (-x) * x ≤ x ^ 2 := by
  have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h1 : 1 - Real.exp (-x) ≤ x := by linarith
  have h2 : 1 - Real.exp (-x) - Real.exp (-x) * x =
      (1 - Real.exp (-x)) - x * Real.exp (-x) := by ring
  nlinarith

private lemma poissonLaw_ge_two_le (p : RankOneParams) (j q : ℕ) :
    phaseVol.poissonLaw
        {θ : Measure PhaseSpace | 2 ≤ ⌊(θ (p.floorSetIoi j q)).toNNReal⌋₊} ≤
      ENNReal.ofReal ((p.floorLen j) ^ 2) := by
  have hmeas : MeasurableSet (p.floorSetIoi j q) := p.measurableSet_floorSetIoi j q
  have hfin : phaseVol (p.floorSetIoi j q) < ⊤ := by
    rw [p.volume_floorSetIoi]
    exact ENNReal.ofReal_lt_top
  have hlaw := (isPoissonRandomMeasure_poissonLaw phaseVol).hasLaw_natFloor hmeas hfin
  let r : ℝ≥0 := (p.floorLen j).toNNReal
  have hr_eq : (phaseVol (p.floorSetIoi j q)).toNNReal = r := by
    ext
    change (phaseVol (p.floorSetIoi j q)).toReal = ((p.floorLen j).toNNReal : ℝ)
    rw [p.volume_floorSetIoi, ENNReal.toReal_ofReal (p.floorLen_pos j).le,
      Real.coe_toNNReal _ (p.floorLen_pos j).le]
  change phaseVol.poissonLaw
      ((fun ω : Measure PhaseSpace ↦ ⌊((id ω) (p.floorSetIoi j q)).toNNReal⌋₊) ⁻¹'
        {n : ℕ | 2 ≤ n}) ≤
    ENNReal.ofReal ((p.floorLen j) ^ 2)
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    (MeasurableSet.of_discrete (s := {n : ℕ | 2 ≤ n})), hlaw.map_eq, hr_eq]
  have hsplit : (Set.univ : Set ℕ) = ({0} ∪ {1}) ∪ {n : ℕ | 2 ≤ n} := by
    ext n
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, true_iff]
    omega
  have hdisj12 : Disjoint ({0} : Set ℕ) {1} := by simp
  have hdisj123 : Disjoint ({0} ∪ {1} : Set ℕ) {n : ℕ | 2 ≤ n} := by
    rw [Set.disjoint_left]
    intro n hn1 hn2
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hn1 hn2
    omega
  have huniv_real : (poissonMeasure r).real Set.univ =
      (poissonMeasure r).real {0} + (poissonMeasure r).real {1} +
        (poissonMeasure r).real {n : ℕ | 2 ≤ n} := by
    conv_lhs => rw [hsplit]
    rw [measureReal_union hdisj123 (MeasurableSet.of_discrete),
      measureReal_union hdisj12 (MeasurableSet.of_discrete)]
  rw [probReal_univ, poissonMeasure_real_singleton, poissonMeasure_real_singleton] at huniv_real
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one] at huniv_real
  have hr_real : (r : ℝ) = p.floorLen j := Real.coe_toNNReal _ (p.floorLen_pos j).le
  have hge2_real : (poissonMeasure r).real {n : ℕ | 2 ≤ n} ≤ (p.floorLen j) ^ 2 := by
    have hle := real_one_sub_exp_sub_mul_exp_le_sq (p.floorLen_pos j).le
    rw [← hr_real] at hle ⊢
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure r) _)]
  exact ENNReal.ofReal_le_ofReal hge2_real

private structure StageFiltration (p : RankOneParams) where
  ms : MeasurableSpace (Measure PhaseSpace)

private def stageFiltration (p : RankOneParams) : StageFiltration p :=
  ⟨⨆ j : ℕ, MeasurableSpace.generateFrom
    ((stageRefinement p j).parts : Set (Set (Measure PhaseSpace)))⟩

private lemma stageFiltration_le (p : RankOneParams) :
    (stageFiltration p).ms ≤ (inferInstance : MeasurableSpace (Measure PhaseSpace)) := by
  refine iSup_le fun j ↦ MeasurableSpace.generateFrom_le fun A hA ↦ ?_
  exact measurableSet_stageRefinement p j A hA

private lemma ae_measurable_eval_floorSetIoi (p : RankOneParams) (m i : ℕ) (hi : i < p.height m) :
    ∃ g : Measure PhaseSpace → ℝ≥0∞,
      Measurable[(stageFiltration p).ms] g ∧
      (fun θ : Measure PhaseSpace ↦ θ (p.floorSetIoi m i)) =ᵐ[phaseVol.poissonLaw] g := by
  classical
  let μ₀ := phaseVol.poissonLaw
  let B := p.floorSetIoi m i
  have hsub : ∀ j : ℕ, m ≤ j → ∃ S : Finset ℕ,
      (∀ q ∈ S, q < p.height j) ∧ B = ⋃ q ∈ S, p.floorSetIoi j q :=
    fun j hmj ↦ p.floorSetIoi_sub_floorSetIoi m hmj hi
  let S : ℕ → Finset ℕ := fun j ↦ if hmj : m ≤ j then (hsub j hmj).choose else ∅
  have hS_lt : ∀ j (hmj : m ≤ j), ∀ q ∈ S j, q < p.height j := by
    intro j hmj q hq
    dsimp only [S] at hq
    rw [dite_eq_left hmj] at hq
    exact (hsub j hmj).choose_spec.1 q hq
  have hS_eq : ∀ j (hmj : m ≤ j), B = ⋃ q ∈ S j, p.floorSetIoi j q := by
    intro j hmj
    dsimp only [S]
    rw [dite_eq_left hmj]
    exact (hsub j hmj).choose_spec.2
  let N : ℕ → Measure PhaseSpace → ℝ≥0∞ := fun j θ ↦
    if m ≤ j then ((∑ q ∈ S j, if θ (p.floorSetIoi j q) = 0 then (0 : ℕ) else 1 : ℕ) : ℝ≥0∞)
    else 0
  have hN_meas : ∀ j : ℕ, Measurable[(stageFiltration p).ms] (N j) := by
    intro j
    by_cases hmj : m ≤ j
    · have hN_eq : N j = fun θ : Measure PhaseSpace ↦
          ((∑ q ∈ S j, if θ (p.floorSetIoi j q) = 0 then (0 : ℕ) else 1 : ℕ) : ℝ≥0∞) := by
        ext θ
        exact ite_eq_left hmj
      rw [hN_eq]
      have hcast : Measurable[⊤] (Nat.cast : ℕ → ℝ≥0∞) := measurable_from_top
      refine hcast.comp (measurable_finset_sum_with (stageFiltration p).ms (S j) _ fun q hq ↦ ?_)
      have hqm : MeasurableSet[(stageFiltration p).ms]
          {θ : Measure PhaseSpace | θ (p.floorSetIoi j q) = 0} :=
        le_iSup (fun u ↦ MeasurableSpace.generateFrom
          ((stageRefinement p u).parts : Set (Set (Measure PhaseSpace)))) j _
          (measurableSet_floorSetIoi_eq_zero_stageRefinement p j q (hS_lt j hmj q hq))
      exact measurable_ite_with (stageFiltration p).ms hqm
        (measurable_const_with (stageFiltration p).ms 0)
        (measurable_const_with (stageFiltration p).ms 1)
    · have hN_eq : N j = fun _ : Measure PhaseSpace ↦ (0 : ℝ≥0∞) := by
        ext θ
        exact ite_eq_right hmj
      rw [hN_eq]
      exact measurable_const_with (stageFiltration p).ms 0
  let Bad : ℕ → Set (Measure PhaseSpace) := fun j ↦
    if m ≤ j then
      {θ : Measure PhaseSpace | ¬ ∃ k : ℕ, θ B = k} ∪
      (⋃ q ∈ S j, {θ : Measure PhaseSpace | ¬ ∃ k : ℕ, θ (p.floorSetIoi j q) = k}) ∪
      (⋃ q ∈ S j, {θ : Measure PhaseSpace | 2 ≤ ⌊(θ (p.floorSetIoi j q)).toNNReal⌋₊})
    else ∅
  have hBad_good : ∀ j (hmj : m ≤ j) (θ : Measure PhaseSpace),
      θ ∉ Bad j → N j θ = θ B := by
    intro j hmj θ hθ
    dsimp only [Bad] at hθ
    rw [ite_eq_left hmj, Set.mem_union, Set.mem_union, not_or, not_or] at hθ
    rcases hθ with ⟨⟨hB_nat, hq_nat⟩, hq_lt2⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hB_nat hq_nat hq_lt2
    obtain ⟨k, hk⟩ := not_forall_not.mp hB_nat
    have hq_ex : ∀ q ∈ S j, ∃ kq : ℕ, θ (p.floorSetIoi j q) = kq := fun q hq ↦
      not_forall_not.mp (hq_nat q hq)
    choose kq hkq using hq_ex
    have hdisj : (S j : Set ℕ).PairwiseDisjoint (p.floorSetIoi j) := by
      intro q₁ h₁ q₂ h₂ hne
      exact p.pairwiseDisjoint_floorSetIoi j
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS_lt j hmj q₁ h₁)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS_lt j hmj q₂ h₂))) hne
    have hN_eq : (∑ q ∈ S j, if θ (p.floorSetIoi j q) = 0 then (0 : ℕ) else 1) =
        ∑ q ∈ (S j).attach, kq q.1 q.2 := by
      rw [← Finset.sum_attach (S j)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hlt2 : ⌊(θ (p.floorSetIoi j q.1)).toNNReal⌋₊ < 2 := hq_lt2 q.1 q.2
      rw [hkq q.1 q.2] at hlt2 ⊢
      simp only [ENNReal.toNNReal_natCast, Nat.floor_natCast] at hlt2
      rcases Nat.le_succ_iff.mp (Nat.lt_succ_iff.mp hlt2) with h0 | h1
      · have hkq0 : kq q.1 q.2 = 0 := Nat.le_zero.mp h0
        rw [hkq0]
        simp
      · rw [h1]
        simp
    have hsum_attach : (∑ q ∈ (S j).attach, (kq q.1 q.2 : ℝ≥0∞)) = θ B := by
      conv_rhs => rw [hS_eq j hmj]
      rw [measure_biUnion_finset hdisj (fun q _ ↦ p.measurableSet_floorSetIoi j q),
        ← Finset.sum_attach (S j)]
      exact Finset.sum_congr rfl fun q _ ↦ (hkq q.1 q.2).symm
    dsimp only [N]
    rw [ite_eq_left hmj, hN_eq, Nat.cast_sum]
    exact hsum_attach
  have hBad_meas : ∀ j : ℕ, μ₀ (Bad j) ≤ ENNReal.ofReal (p.floorLen m * (1 / 2 : ℝ) ^ j) := by
    intro j
    by_cases hmj : m ≤ j
    · dsimp only [Bad]
      rw [ite_eq_left hmj]
      have hB_fin : phaseVol B < ⊤ := by
        rw [p.volume_floorSetIoi]
        exact ENNReal.ofReal_lt_top
      have h1 : μ₀ {θ : Measure PhaseSpace | ¬ ∃ k : ℕ, θ B = k} = 0 :=
        ae_iff.mp ((isPoissonRandomMeasure_poissonLaw phaseVol).ae_exists_eq_natCast
          (p.measurableSet_floorSetIoi m i) hB_fin)
      have h2 : μ₀ (⋃ q ∈ S j, {θ : Measure PhaseSpace | ¬ ∃ k : ℕ, θ (p.floorSetIoi j q) = k}) =
          0 := by
        refine (measure_biUnion_null_iff (S j).countable_toSet).mpr fun q _ ↦ ?_
        have hq_fin : phaseVol (p.floorSetIoi j q) < ⊤ := by
          rw [p.volume_floorSetIoi]
          exact ENNReal.ofReal_lt_top
        exact ae_iff.mp ((isPoissonRandomMeasure_poissonLaw phaseVol).ae_exists_eq_natCast
          (p.measurableSet_floorSetIoi j q) hq_fin)
      have h3 : μ₀ (⋃ q ∈ S j,
          {θ : Measure PhaseSpace | 2 ≤ ⌊(θ (p.floorSetIoi j q)).toNNReal⌋₊}) ≤
          ENNReal.ofReal (p.floorLen m * (1 / 2 : ℝ) ^ j) := by
        have hdisj : (S j : Set ℕ).PairwiseDisjoint (p.floorSetIoi j) := by
          intro q₁ h₁ q₂ h₂ hne
          exact p.pairwiseDisjoint_floorSetIoi j
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS_lt j hmj q₁ h₁)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS_lt j hmj q₂ h₂))) hne
        have hvolB : phaseVol B = ∑ q ∈ S j, phaseVol (p.floorSetIoi j q) := by
          conv_lhs => rw [hS_eq j hmj]
          exact measure_biUnion_finset hdisj (fun q _ ↦ p.measurableSet_floorSetIoi j q)
        simp only [B, p.volume_floorSetIoi, Finset.sum_const, nsmul_eq_mul] at hvolB
        have hcard_mul : ((S j).card : ℝ) * p.floorLen j = p.floorLen m := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hvolB
          exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (Nat.cast_nonneg _)
            (p.floorLen_pos j).le) (p.floorLen_pos m).le).mp hvolB.symm
        calc μ₀ (⋃ q ∈ S j, {θ : Measure PhaseSpace | 2 ≤ ⌊(θ (p.floorSetIoi j q)).toNNReal⌋₊})
            ≤ ∑ q ∈ S j,
                μ₀ {θ : Measure PhaseSpace | 2 ≤ ⌊(θ (p.floorSetIoi j q)).toNNReal⌋₊} :=
              measure_biUnion_finset_le _ _
          _ ≤ ∑ _q ∈ S j, ENNReal.ofReal ((p.floorLen j) ^ 2) :=
              Finset.sum_le_sum fun q _ ↦ poissonLaw_ge_two_le p j q
          _ = ENNReal.ofReal (((S j).card : ℝ) * (p.floorLen j) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ = ENNReal.ofReal (p.floorLen m * p.floorLen j) := by
              rw [sq, ← mul_assoc, hcard_mul]
          _ ≤ ENNReal.ofReal (p.floorLen m * (1 / 2 : ℝ) ^ j) := by
              refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                (p.floorLen_le_two_pow j) (p.floorLen_pos m).le)
      calc μ₀ ({θ : Measure PhaseSpace | ¬ ∃ k : ℕ, θ B = k} ∪
              (⋃ q ∈ S j, {θ : Measure PhaseSpace | ¬ ∃ k : ℕ, θ (p.floorSetIoi j q) = k}) ∪
              (⋃ q ∈ S j, {θ : Measure PhaseSpace | 2 ≤ ⌊(θ (p.floorSetIoi j q)).toNNReal⌋₊}))
          ≤ μ₀ ({θ : Measure PhaseSpace | ¬ ∃ k : ℕ, θ B = k} ∪
              (⋃ q ∈ S j, {θ : Measure PhaseSpace | ¬ ∃ k : ℕ, θ (p.floorSetIoi j q) = k})) +
              μ₀ (⋃ q ∈ S j,
                {θ : Measure PhaseSpace | 2 ≤ ⌊(θ (p.floorSetIoi j q)).toNNReal⌋₊}) :=
            measure_union_le _ _
        _ ≤ (μ₀ {θ : Measure PhaseSpace | ¬ ∃ k : ℕ, θ B = k} +
              μ₀ (⋃ q ∈ S j, {θ : Measure PhaseSpace | ¬ ∃ k : ℕ, θ (p.floorSetIoi j q) = k})) +
              ENNReal.ofReal (p.floorLen m * (1 / 2 : ℝ) ^ j) :=
            add_le_add (measure_union_le _ _) h3
        _ = ENNReal.ofReal (p.floorLen m * (1 / 2 : ℝ) ^ j) := by
            rw [h1, h2, zero_add, zero_add]
    · dsimp only [Bad]
      rw [ite_eq_right hmj]
      simp
  have hsum_ne_top : ∑' j : ℕ, μ₀ (Bad j) ≠ ⊤ := by
    have hsum_geom : Summable (fun j : ℕ ↦ p.floorLen m * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_tsum : ∑' j : ℕ, μ₀ (Bad j) ≤
        ∑' j : ℕ, ENNReal.ofReal (p.floorLen m * (1 / 2 : ℝ) ^ j) :=
      tsum_le_tsum hBad_meas
    refine ne_top_of_le_ne_top ?_ hle_tsum
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (p.floorLen_pos m).le (by positivity))
      hsum_geom]
    exact ENNReal.ofReal_ne_top
  have hae_not_mem := ae_eventually_notMem hsum_ne_top
  let g : Measure PhaseSpace → ℝ≥0∞ := fun θ ↦ ⨆ n : ℕ, ⨅ k : ℕ, ⨅ (_ : n ≤ k), N k θ
  have hg_meas : Measurable[(stageFiltration p).ms] g :=
    Measurable.iSup fun n ↦ Measurable.iInf fun k ↦ Measurable.iInf fun _ ↦ hN_meas k
  refine ⟨g, hg_meas, ?_⟩
  filter_upwards [hae_not_mem] with θ hθ
  rw [Filter.eventually_atTop] at hθ
  obtain ⟨n₀, hn₀⟩ := hθ
  let M := max m n₀
  have heq_M : ∀ k ≥ M, N k θ = θ B :=
    fun k hk ↦ hBad_good k ((le_max_left m n₀).trans hk) θ (hn₀ k ((le_max_right m n₀).trans hk))
  have hinf_eq : ∀ n ≥ M, (⨅ k : ℕ, ⨅ (_ : n ≤ k), N k θ) = θ B := by
    intro n hn
    refine le_antisymm ?_ ?_
    · exact (iInf_le _ n).trans (iInf_le _ le_rfl) |>.trans_eq (heq_M n hn)
    · exact le_iInf fun k ↦ le_iInf fun hnk ↦ (heq_M k (hn.trans hnk)).ge
  have hsup_eq : (⨆ n : ℕ, ⨅ k : ℕ, ⨅ (_ : n ≤ k), N k θ) = θ B := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun n ↦ ?_
      have hle_max : (⨅ k : ℕ, ⨅ (_ : n ≤ k), N k θ) ≤
          ⨅ k : ℕ, ⨅ (_ : max n M ≤ k), N k θ :=
        le_iInf fun k ↦ le_iInf fun hmax ↦
          (iInf_le _ k).trans (iInf_le _ ((le_max_left n M).trans hmax))
      exact hle_max.trans_eq (hinf_eq (max n M) (le_max_right n M))
    · exact (hinf_eq M le_rfl).ge.trans (le_iSup (fun n : ℕ ↦ ⨅ k : ℕ, ⨅ (_ : n ≤ k), N k θ) M)
  exact hsup_eq.symm

private lemma measurableSpace_phaseSpace_eq_generateFrom_floors (p : RankOneParams) :
    (inferInstance : MeasurableSpace PhaseSpace) =
      MeasurableSpace.generateFrom
        {S : Set PhaseSpace | S = ∅ ∨ ∃ m i, i < p.height m ∧ S = p.floorSetIoi m i} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · have hborel : (inferInstance : MeasurableSpace PhaseSpace) =
        MeasurableSpace.comap Subtype.val (borel ℝ) := rfl
    rw [hborel, Real.borel_eq_generateFrom_Ioo_rat, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at ht
    rcases ht with ⟨a, b, _, rfl⟩
    let a' : ℝ := max (a : ℝ) 0
    have hpre_eq : (Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioo (a : ℝ) (b : ℝ) =
        (Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioo a' (b : ℝ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioo]
      exact ⟨fun ⟨hax, hxb⟩ ↦ ⟨max_lt hax x.2, hxb⟩,
        fun ⟨ha'x, hxb⟩ ↦ ⟨lt_of_le_of_lt (le_max_left (a : ℝ) 0) ha'x, hxb⟩⟩
    rw [hpre_eq]
    let idx : ℕ → Finset ℕ := fun j ↦
      (Finset.range (p.height j)).filter
        fun i ↦ a' ≤ p.floorStart j i ∧ p.floorStart j i + p.floorLen j < (b : ℝ)
    have hunion : (Subtype.val : PhaseSpace → ℝ) ⁻¹' Set.Ioo a' (b : ℝ) =
        ⋃ j : ℕ, ⋃ i ∈ idx j, p.floorSetIoi j i := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_iUnion, exists_prop,
        RankOneParams.mem_floorSetIoi_iff]
      constructor
      · rintro ⟨ha'x, hxb⟩
        obtain ⟨j₁, hj₁⟩ := (p.htend.eventually (eventually_ge_atTop (x : ℝ))).exists
        obtain ⟨j₂, hj₂⟩ :=
          (p.tendsto_floorLen.eventually
            (eventually_lt_nhds (sub_pos.mpr ha'x))).exists
        obtain ⟨j₃, hj₃⟩ :=
          (p.tendsto_floorLen.eventually
            (eventually_lt_nhds (sub_pos.mpr hxb))).exists
        let j := max j₁ (max j₂ j₃)
        have htot : (x : ℝ) ≤ p.totalLen j := by
          have hmono : Monotone p.totalLen := monotone_nat_of_le_succ fun u ↦ by
            rw [p.totalLen_succ]
            exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (p.floorLen_pos _).le)
          exact hj₁.trans (hmono (le_max_left _ _))
        have hmem_tower : (x : ℝ) ∈ Set.Ioc 0 (p.totalLen j) := ⟨x.2, htot⟩
        rw [← p.biUnion_floorSet j, Set.mem_iUnion₂] at hmem_tower
        obtain ⟨i, hi, hxi⟩ := hmem_tower
        rw [Finset.mem_range] at hi
        have hanti : Antitone p.floorLen := antitone_nat_of_succ_le fun u ↦ by
          rw [p.floorLen_succ]
          have hr2 : (2 : ℝ) ≤ (p.r u : ℝ) := by exact_mod_cast p.hr u
          exact (div_le_div_of_nonneg_left (p.floorLen_pos u).le (by norm_num) hr2).trans
            (by linarith [p.floorLen_pos u])
        have hL2 : p.floorLen j < (x : ℝ) - a' :=
          lt_of_le_of_lt (hanti ((le_max_left _ _).trans (le_max_right _ _))) hj₂
        have hL3 : p.floorLen j < (b : ℝ) - (x : ℝ) :=
          lt_of_le_of_lt (hanti ((le_max_right _ _).trans (le_max_right _ _))) hj₃
        refine ⟨j, i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_, ?_⟩, hxi⟩
        · linarith [hxi.2]
        · linarith [hxi.1]
      · rintro ⟨j, i, hij, hxi⟩
        obtain ⟨_, hai, hib⟩ := Finset.mem_filter.mp hij
        exact ⟨lt_of_le_of_lt hai hxi.1, lt_of_le_of_lt hxi.2 hib⟩
    rw [hunion]
    refine MeasurableSet.iUnion fun j ↦ MeasurableSet.biUnion (idx j).countable_toSet
      fun i hi ↦ MeasurableSpace.measurableSet_generateFrom
        (Or.inr ⟨j, i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1, rfl⟩)
  · rintro S (rfl | ⟨m, i, _, rfl⟩)
    · exact MeasurableSet.empty
    · exact p.measurableSet_floorSetIoi m i

private lemma ae_measurable_eval_all (p : RankOneParams) (B : Set PhaseSpace)
    (hB : MeasurableSet B) :
    ∃ g : Measure PhaseSpace → ℝ≥0∞,
      Measurable[(stageFiltration p).ms] g ∧
      (fun θ : Measure PhaseSpace ↦ θ B) =ᵐ[phaseVol.poissonLaw] g := by
  let μ₀ := phaseVol.poissonLaw
  let ℒ : Set PhaseSpace → Prop := fun E ↦ MeasurableSet E ∧
    ∃ g : Measure PhaseSpace → ℝ≥0∞,
      Measurable[(stageFiltration p).ms] g ∧ (fun θ ↦ θ E) =ᵐ[μ₀] g
  have hℒ_empty : ℒ ∅ :=
    ⟨MeasurableSet.empty, fun _ ↦ 0,
      measurable_const_with (stageFiltration p).ms 0,
      Eventually.of_forall fun _ ↦ by simp⟩
  have hℒ_iUnion : ∀ f : ℕ → Set PhaseSpace, Pairwise (Disjoint on f) →
      (∀ n, ℒ (f n)) → ℒ (⋃ n, f n) := by
    intro f hdisj hf
    choose g hg_meas hg_ae using fun n ↦ (hf n).2
    refine ⟨MeasurableSet.iUnion fun n ↦ (hf n).1,
      fun θ ↦ ⨆ N : ℕ, ∑ n ∈ Finset.range N, g n θ, ?_, ?_⟩
    · exact Measurable.iSup fun N ↦
        measurable_finset_sum_with (stageFiltration p).ms (Finset.range N) g fun n _ ↦ hg_meas n
    · filter_upwards [ae_all_iff.mpr hg_ae] with θ hθ
      rw [measure_iUnion hdisj fun n ↦ (hf n).1, ENNReal.tsum_eq_iSup_nat]
      exact iSup_congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ hθ n
  have hℒ_diff : ∀ {E₁ E₂ : Set PhaseSpace}, E₂ ⊆ E₁ → phaseVol E₁ < ⊤ →
      ℒ E₁ → ℒ E₂ → ℒ (E₁ \ E₂) := by
    intro E₁ E₂ hsub hfin ⟨hE₁m, g₁, hg₁m, hg₁ae⟩ ⟨hE₂m, g₂, hg₂m, hg₂ae⟩
    refine ⟨hE₁m.diff hE₂m, fun θ ↦ (g₁ θ - g₂ θ : ℝ≥0∞),
      measurable_sub_with (stageFiltration p).ms hg₁m hg₂m, ?_⟩
    have hae_fin : ∀ᵐ θ ∂μ₀, θ E₂ < ⊤ :=
      (isPoissonRandomMeasure_poissonLaw phaseVol).ae_lt_top hE₂m
        (lt_of_le_of_lt (measure_mono hsub) hfin)
    filter_upwards [hg₁ae, hg₂ae, hae_fin] with θ h1 h2 hlt
    rw [measure_sdiff hsub hE₂m.nullMeasurableSet hlt.ne, h1, h2]
  let PiSet : Set (Set PhaseSpace) :=
    {S : Set PhaseSpace | S = ∅ ∨ ∃ m i, i < p.height m ∧ S = p.floorSetIoi m i}
  have hPi_pi : IsPiSystem PiSet := by
    rintro S₁ (rfl | ⟨m₁, i₁, hi₁, rfl⟩) S₂ (rfl | ⟨m₂, i₂, hi₂, rfl⟩) ⟨x, hx₁, hx₂⟩
    · simp at hx₁
    · simp at hx₁
    · simp at hx₂
    · rcases le_total m₁ m₂ with hle | hle
      · obtain ⟨S, hS_lt, hS_eq⟩ := p.floorSetIoi_sub_floorSetIoi m₁ hle hi₁
        rw [hS_eq, Set.mem_iUnion₂] at hx₁
        obtain ⟨q, hqS, hxq⟩ := hx₁
        have hnotdisj : ¬ Disjoint (p.floorSetIoi m₂ q) (p.floorSetIoi m₂ i₂) :=
          Set.not_disjoint_iff.mpr ⟨x, hxq, hx₂⟩
        have hqi : q = i₂ := by
          by_contra hne
          exact hnotdisj (p.pairwiseDisjoint_floorSetIoi m₂
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS_lt q hqS)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr hi₂)) hne)
        subst hqi
        have hsub : p.floorSetIoi m₂ q ⊆ p.floorSetIoi m₁ i₁ := by
          rw [hS_eq]
          exact Set.subset_biUnion_of_mem hqS
        rw [Set.inter_eq_right.mpr hsub]
        exact Or.inr ⟨m₂, q, hi₂, rfl⟩
      · obtain ⟨S, hS_lt, hS_eq⟩ := p.floorSetIoi_sub_floorSetIoi m₂ hle hi₂
        rw [hS_eq, Set.mem_iUnion₂] at hx₂
        obtain ⟨q, hqS, hxq⟩ := hx₂
        have hnotdisj : ¬ Disjoint (p.floorSetIoi m₁ q) (p.floorSetIoi m₁ i₁) :=
          Set.not_disjoint_iff.mpr ⟨x, hxq, hx₁⟩
        have hqi : q = i₁ := by
          by_contra hne
          exact hnotdisj (p.pairwiseDisjoint_floorSetIoi m₁
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (hS_lt q hqS)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr hi₁)) hne)
        subst hqi
        have hsub : p.floorSetIoi m₁ q ⊆ p.floorSetIoi m₂ i₂ := by
          rw [hS_eq]
          exact Set.subset_biUnion_of_mem hqS
        rw [Set.inter_eq_left.mpr hsub]
        exact Or.inr ⟨m₁, q, hi₁, rfl⟩
  have hℒ_Pi : ∀ S ∈ PiSet, ℒ S := by
    rintro S (rfl | ⟨m, i, hi, rfl⟩)
    · exact hℒ_empty
    · exact ⟨p.measurableSet_floorSetIoi m i, ae_measurable_eval_floorSetIoi p m i hi⟩
  have hℒ_tower : ∀ k : ℕ, ℒ (p.towerSet k) := by
    intro k
    rw [← p.biUnion_floorSetIoi k]
    have hdisj : Pairwise (Disjoint on fun i : ℕ ↦
        if hi : i ∈ Finset.range (p.height k) then p.floorSetIoi k i else ∅) := by
      intro i₁ i₂ hne
      dsimp [Function.onFun]
      split_ifs with h₁ h₂
      · exact p.pairwiseDisjoint_floorSetIoi k h₁ h₂ hne
      · simp
      · simp
      · simp
    have hunion_eq : (⋃ i ∈ Finset.range (p.height k), p.floorSetIoi k i) =
        ⋃ i : ℕ, if hi : i ∈ Finset.range (p.height k) then p.floorSetIoi k i else ∅ := by
      ext x
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, hxi⟩
        exact ⟨i, by simp [hi, hxi]⟩
      · rintro ⟨i, hxi⟩
        split_ifs at hxi with hi
        · exact ⟨i, by simpa using hi, hxi⟩
        · simp at hxi
    rw [hunion_eq]
    refine hℒ_iUnion _ hdisj fun i ↦ ?_
    by_cases hi : i ∈ Finset.range (p.height k)
    · simp only [dite_eq_left hi]
      exact hℒ_Pi _ (Or.inr ⟨k, i, Finset.mem_range.mp hi, rfl⟩)
    · simp only [dite_eq_right hi]
      exact hℒ_empty
  have htower_fin : ∀ k : ℕ, phaseVol (p.towerSet k) < ⊤ := by
    intro k
    rw [p.towerSet_def k, phaseVol_preimage_Ioc le_rfl (p.totalLen_nonneg k)]
    exact ENNReal.ofReal_lt_top
  have hBk : ∀ k : ℕ, ℒ (B ∩ p.towerSet k) := by
    intro k
    refine MeasurableSpace.induction_on_inter
      (measurableSpace_phaseSpace_eq_generateFrom_floors p) hPi_pi
      (C := fun E _ ↦ ℒ (E ∩ p.towerSet k))
      (by rw [Set.empty_inter]; exact hℒ_empty)
      (fun S hS ↦ ?_)
      (fun E _ hE ↦ by
        have hdiff_eq : Eᶜ ∩ p.towerSet k = p.towerSet k \ (E ∩ p.towerSet k) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
          tauto
        rw [hdiff_eq]
        exact hℒ_diff Set.inter_subset_right (htower_fin k) (hℒ_tower k) hE)
      (fun f hdisj _ hf ↦ by
        rw [Set.iUnion_inter]
        exact hℒ_iUnion _ (fun i j hij ↦ (hdisj hij).mono
          Set.inter_subset_left Set.inter_subset_left) hf)
      B hB
    rw [← p.biUnion_floorSetIoi k]
    have hdisj : Pairwise (Disjoint on fun i : ℕ ↦
        if hi : i ∈ Finset.range (p.height k) then S ∩ p.floorSetIoi k i else ∅) := by
      intro i₁ i₂ hne
      dsimp [Function.onFun]
      split_ifs with h₁ h₂
      · exact (p.pairwiseDisjoint_floorSetIoi k h₁ h₂ hne).mono
          Set.inter_subset_right Set.inter_subset_right
      · simp
      · simp
      · simp
    have hunion_eq : S ∩ (⋃ i ∈ Finset.range (p.height k), p.floorSetIoi k i) =
        ⋃ i : ℕ, if hi : i ∈ Finset.range (p.height k) then S ∩ p.floorSetIoi k i else ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Finset.mem_range]
      constructor
      · rintro ⟨hxS, i, hi, hxi⟩
        exact ⟨i, by simp [hi, hxS, hxi]⟩
      · rintro ⟨i, hxi⟩
        split_ifs at hxi with hi
        · exact ⟨hxi.1, i, by simpa using hi, hxi.2⟩
        · simp at hxi
    rw [hunion_eq]
    refine hℒ_iUnion _ hdisj fun i ↦ ?_
    by_cases hi : i ∈ Finset.range (p.height k)
    · simp only [dite_eq_left hi]
      by_cases hne : (S ∩ p.floorSetIoi k i).Nonempty
      · exact hℒ_Pi _ (hPi_pi S hS (p.floorSetIoi k i)
          (Or.inr ⟨k, i, by simpa using hi, rfl⟩) hne)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        exact hℒ_empty
    · simp only [dite_eq_right hi]
      exact hℒ_empty
  choose gk hgk_meas hgk_ae using fun k ↦ (hBk k).2
  have hmono_tower : Monotone p.towerSet := monotone_nat_of_le_succ fun k ↦ by
    intro x hx
    simp only [RankOneParams.mem_towerSet_iff] at hx ⊢
    have hle : p.totalLen k ≤ p.totalLen (k + 1) := by
      rw [p.totalLen_succ]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (p.floorLen_pos _).le)
    exact ⟨hx.1, hx.2.trans hle⟩
  refine ⟨fun θ ↦ ⨆ k : ℕ, gk k θ, Measurable.iSup hgk_meas, ?_⟩
  filter_upwards [ae_all_iff.mpr hgk_ae] with θ hθ
  have hunion_B : B = ⋃ k : ℕ, B ∩ p.towerSet k := by
    rw [← Set.inter_iUnion, p.iUnion_towerSet_eq_univ, Set.inter_univ]
  have hmono_B : Monotone (fun k : ℕ ↦ B ∩ p.towerSet k) :=
    fun k₁ k₂ hle ↦ Set.inter_subset_inter_right B (hmono_tower hle)
  conv_lhs => rw [hunion_B]
  rw [hmono_B.measure_iUnion]
  exact iSup_congr hθ

private lemma trim_apply_stageFiltration (p : RankOneParams) {s : Set (Measure PhaseSpace)}
    (hs : MeasurableSet[(stageFiltration p).ms] s) :
    phaseVol.poissonLaw.trim (stageFiltration_le p) s = phaseVol.poissonLaw s :=
  trim_measurableSet_eq (stageFiltration_le p) hs

private lemma exists_stageRefinement_symmDiff_lt (p : RankOneParams)
    (C : Set (Set (Measure PhaseSpace))) (hC_ring : IsSetRing C)
    (hC_cov : ∃ D : Set (Set (Measure PhaseSpace)), D.Countable ∧ D ⊆ C ∧
      phaseVol.poissonLaw (⋃₀ D)ᶜ = 0)
    (hℱ_eq_C : (stageFiltration p).ms = MeasurableSpace.generateFrom C)
    {A' : Set (Measure PhaseSpace)} (hA'm : MeasurableSet[(stageFiltration p).ms] A')
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ A ∈ C, phaseVol.poissonLaw (A' ∆ A) < δ := by
  let _ : MeasurableSpace (Measure PhaseSpace) := (stageFiltration p).ms
  let μtrim : Measure (Measure PhaseSpace) := phaseVol.poissonLaw.trim (stageFiltration_le p)
  have htrim_fin : IsFiniteMeasure μtrim := by
    refine ⟨?_⟩
    change phaseVol.poissonLaw.trim (stageFiltration_le p) Set.univ < ⊤
    rw [trim_apply_stageFiltration p (@MeasurableSet.univ _ (stageFiltration p).ms)]
    exact measure_lt_top _ _
  have hC_cov' : ∃ D : Set (Set (Measure PhaseSpace)), D.Countable ∧ D ⊆ C ∧
      μtrim (⋃₀ D)ᶜ = 0 := by
    obtain ⟨D, hDc, hDC, hDnull⟩ := hC_cov
    refine ⟨D, hDc, hDC, ?_⟩
    have hDc_meas : MeasurableSet[(stageFiltration p).ms] (⋃₀ D)ᶜ := by
      refine MeasurableSet.compl (MeasurableSet.sUnion hDc fun d hd ↦ ?_)
      rw [hℱ_eq_C]
      exact MeasurableSpace.measurableSet_generateFrom (hDC hd)
    change phaseVol.poissonLaw.trim (stageFiltration_le p) (⋃₀ D)ᶜ = 0
    rwa [trim_apply_stageFiltration p hDc_meas]
  obtain ⟨A, hAC, hAA'⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μtrim) hC_ring hC_cov' hℱ_eq_C hA'm hδ
  have hA_meas : MeasurableSet[(stageFiltration p).ms] A := by
    rw [hℱ_eq_C]
    exact MeasurableSpace.measurableSet_generateFrom hAC
  have hsymm_meas : MeasurableSet[(stageFiltration p).ms] (A' ∆ A) := hA'm.symmDiff hA_meas
  have htr := trim_apply_stageFiltration p hsymm_meas
  change phaseVol.poissonLaw.trim (stageFiltration_le p) (A ∆ A') < δ at hAA'
  rw [symmDiff_comm] at hAA'
  exact ⟨A, hAC, htr ▸ hAA'⟩

/-- Every rank-one Poisson suspension has zero Kolmogorov–Sinai entropy. -/
theorem kolmogorovSinaiEntropy_poissonAut_eq_zero (p : RankOneParams) :
    kolmogorovSinaiEntropy (poissonAut p.equiv p.measurePreserving) phaseVol.poissonLaw = 0 := by
  let T := poissonAut p.equiv p.measurePreserving
  let hT := measurePreserving_poissonAut p.equiv p.measurePreserving
  let μ₀ := phaseVol.poissonLaw
  let ℱj : ℕ → MeasurableSpace (Measure PhaseSpace) := fun j ↦
    MeasurableSpace.generateFrom ((stageRefinement p j).parts : Set (Set (Measure PhaseSpace)))
  have hℱ_mono : Monotone ℱj := monotone_nat_of_le_succ (measurableSpace_stageRefinement_mono p)
  let C : Set (Set (Measure PhaseSpace)) :=
    ⋃ j : ℕ, {A : Set (Measure PhaseSpace) | MeasurableSet[ℱj j] A}
  have hop : ∀ {op : Set (Measure PhaseSpace) → Set (Measure PhaseSpace) →
      Set (Measure PhaseSpace)},
      (∀ j s t, MeasurableSet[ℱj j] s → MeasurableSet[ℱj j] t → MeasurableSet[ℱj j] (op s t)) →
      ∀ ⦃s t⦄, s ∈ C → t ∈ C → op s t ∈ C := by
    intro op h s t hs ht
    obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp hs
    obtain ⟨j₂, hj₂⟩ := Set.mem_iUnion.mp ht
    exact Set.mem_iUnion.mpr ⟨max j₁ j₂, h _ _ _
      (hℱ_mono (le_max_left j₁ j₂) s hj₁) (hℱ_mono (le_max_right j₁ j₂) t hj₂)⟩
  have hC_ring : IsSetRing C :=
    { empty_mem := Set.mem_iUnion.mpr ⟨0, @MeasurableSet.empty _ (ℱj 0)⟩
      union_mem := hop fun j _ _ ↦ @MeasurableSet.union _ (ℱj j) _ _
      sdiff_mem := hop fun j _ _ ↦ @MeasurableSet.diff _ (ℱj j) _ _ }
  have hC_cov : ∃ D : Set (Set (Measure PhaseSpace)), D.Countable ∧ D ⊆ C ∧ μ₀ (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (Set.mem_iUnion.mpr ⟨0, @MeasurableSet.univ _ (ℱj 0)⟩), by simp⟩
  have hℱ_eq_C : (stageFiltration p).ms = MeasurableSpace.generateFrom C := by
    refine le_antisymm (iSup_le fun j ↦ MeasurableSpace.generateFrom_le fun A hA ↦
      MeasurableSpace.measurableSet_generateFrom
        (Set.mem_iUnion.mpr ⟨j, MeasurableSpace.measurableSet_generateFrom hA⟩))
      (MeasurableSpace.generateFrom_le fun A hA ↦ ?_)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hA
    exact le_iSup ℱj j A hj
  have hℱ_approx : ∀ M : Set (Measure PhaseSpace), MeasurableSet M →
      ∃ A : Set (Measure PhaseSpace), MeasurableSet[(stageFiltration p).ms] A ∧ μ₀ (M ∆ A) = 0 := by
    intro M hM
    let Gen : Set (Set (Measure PhaseSpace)) :=
      ⋃ s : {s : Set PhaseSpace // MeasurableSet s},
        {A : Set (Measure PhaseSpace) | MeasurableSet[(borel ℝ≥0∞).comap fun θ ↦ θ s.1] A}
    have hM_gen : MeasurableSet[MeasurableSpace.generateFrom Gen] M := by
      have hle : (Measure.instMeasurableSpace : MeasurableSpace (Measure PhaseSpace)) ≤
          MeasurableSpace.generateFrom Gen := by
        refine iSup₂_le fun s hs A hA ↦ ?_
        rcases hA with ⟨C, hCm, rfl⟩
        exact @MeasurableSpace.measurableSet_generateFrom (Measure PhaseSpace) Gen _
          (Set.mem_iUnion.mpr ⟨⟨s, hs⟩, C, hCm, rfl⟩)
      exact hle M hM
    refine MeasurableSpace.generateFrom_induction Gen (fun M _ ↦
      ∃ A : Set (Measure PhaseSpace), MeasurableSet[(stageFiltration p).ms] A ∧ μ₀ (M ∆ A) = 0)
      (fun s hs _ ↦ by
        rcases Set.mem_iUnion.mp hs with ⟨⟨B, hBm⟩, C, hCm, rfl⟩
        obtain ⟨g, hg_meas, hg_ae⟩ := ae_measurable_eval_all p B hBm
        refine ⟨g ⁻¹' C, hg_meas hCm, measure_mono_null (fun θ hθ ↦ ?_) (ae_iff.mp hg_ae)⟩
        simp only [Set.mem_symmDiff, Set.mem_preimage, Set.mem_ofPred_eq] at hθ ⊢
        intro heq
        rw [heq] at hθ
        tauto)
      ⟨∅, @MeasurableSet.empty _ (stageFiltration p).ms, by simp⟩
      (fun M _ ⟨A, hAm, hMA⟩ ↦ by
        have hcomp : Mᶜ ∆ Aᶜ = M ∆ A := by
          ext x
          simp only [Set.mem_symmDiff, Set.mem_compl_iff]
          tauto
        exact ⟨Aᶜ, @MeasurableSet.compl _ _ (stageFiltration p).ms hAm, hcomp ▸ hMA⟩)
      (fun f _ ih ↦ by
        choose A hAm hMA using ih
        refine ⟨⋃ n, A n,
          @MeasurableSet.iUnion (Measure PhaseSpace) ℕ (stageFiltration p).ms _ A hAm, ?_⟩
        refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hMA)
        simp only [Set.mem_symmDiff, Set.mem_iUnion] at hx ⊢
        rcases hx with ⟨⟨n, hfn⟩, hnA⟩ | ⟨⟨n, hAn⟩, hfn⟩
        · exact ⟨n, Or.inl ⟨hfn, fun h ↦ hnA ⟨n, h⟩⟩⟩
        · exact ⟨n, Or.inr ⟨hAn, fun h ↦ hfn ⟨n, h⟩⟩⟩)
      M hM_gen
  refine kolmogorovSinaiEntropy_eq_zero_of_approx hT fun R hR ε δ hε hδ ↦ ?_
  obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_dynamicalPartitionEntropy_stageRefinement p) ε hε
  have happrox_B : ∀ B ∈ R.parts, ∃ j : ℕ, ∃ A : Set (Measure PhaseSpace),
      MeasurableSet[ℱj j] A ∧ μ₀ (B ∆ A) < δ := by
    intro B hB
    obtain ⟨A', hA'm, hBA'⟩ := hℱ_approx B (hR B hB)
    obtain ⟨A, hAC, hA'A⟩ := exists_stageRefinement_symmDiff_lt p C hC_ring hC_cov hℱ_eq_C
      hA'm hδ
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hAC
    refine ⟨j, A, hj, ?_⟩
    have htri : μ₀ (B ∆ A) ≤ μ₀ (B ∆ A') + μ₀ (A' ∆ A) := measure_symmDiff_le B A' A
    rw [hBA', zero_add] at htri
    exact lt_of_le_of_lt htri hA'A
  choose jB AB hABm hABlt using fun B : R.parts ↦ happrox_B B.1 B.2
  let J : ℕ := max J₀ (Finset.univ.sup jB)
  refine ⟨stageRefinement p J, measurableSet_stageRefinement p J, ?_, fun B hB ↦ ?_⟩
  · have hd := hJ₀ J (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dynamicalPartitionEntropy_nonneg _ _)] at hd
    exact hd
  · refine ⟨AB ⟨B, hB⟩, hℱ_mono ((Finset.le_sup (Finset.mem_univ (⟨B, hB⟩ : R.parts))).trans
      (le_max_right _ _)) _ (hABm ⟨B, hB⟩), hABlt ⟨B, hB⟩⟩

end RankOnePoissonEntropy

/-! ### 3. Zero Entropy of Binary Products -/

section ProductEntropy

private lemma dynamicalRefinement_inf {X : Type*}
    (P Q : Finpartition (Set.univ : Set X)) (T : X → X) (n : ℕ) :
    (P ⊓ Q).dynamicalRefinement T n = P.dynamicalRefinement T n ⊓ Q.dynamicalRefinement T n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ, ih, Finpartition.preimage_inf,
      Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ]
    ac_rfl

private lemma dynamicalPartitionEntropy_prod_le {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : X → X} {S : Y → Y} (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    {P : Finpartition (Set.univ : Set X)} {Q : Finpartition (Set.univ : Set Y)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    dynamicalPartitionEntropy (fun q : X × Y ↦ (T q.1, S q.2)) (μ.prod ν)
        (P.preimage Prod.fst ⊓ Q.preimage Prod.snd) ≤
      dynamicalPartitionEntropy T μ P + dynamicalPartitionEntropy S ν Q := by
  let TS : X × Y → X × Y := fun q ↦ (T q.1, S q.2)
  have hTS : MeasurePreserving TS (μ.prod ν) (μ.prod ν) := hT.prod hS
  let R := P.preimage Prod.fst ⊓ Q.preimage Prod.snd
  have hR_meas : ∀ C ∈ R.parts, MeasurableSet C :=
    measurableSet_of_mem_inf
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP measurable_fst)
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ measurable_snd)
  have hsem1 : Function.Semiconj Prod.fst TS T := fun _ ↦ rfl
  have hsem2 : Function.Semiconj Prod.snd TS S := fun _ ↦ rfl
  have hpre1 : ∀ n, (P.preimage Prod.fst).dynamicalRefinement TS n =
      (P.dynamicalRefinement T n).preimage Prod.fst := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finpartition.dynamicalRefinement_succ, ih, ← Finpartition.preimage_comp, hsem1.comp_eq,
        Finpartition.preimage_comp, ← Finpartition.preimage_inf,
        Finpartition.dynamicalRefinement_succ]
  have hpre2 : ∀ n, (Q.preimage Prod.snd).dynamicalRefinement TS n =
      (Q.dynamicalRefinement S n).preimage Prod.snd := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finpartition.dynamicalRefinement_succ, ih, ← Finpartition.preimage_comp, hsem2.comp_eq,
        Finpartition.preimage_comp, ← Finpartition.preimage_inf,
        Finpartition.dynamicalRefinement_succ]
  have hbound : ∀ n : ℕ, 1 ≤ n →
      partitionEntropy (μ.prod ν) (R.dynamicalRefinement TS n) / (n : ℝ) ≤
        partitionEntropy μ (P.dynamicalRefinement T n) / (n : ℝ) +
          partitionEntropy ν (Q.dynamicalRefinement S n) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [dynamicalRefinement_inf, hpre1 n, hpre2 n]
    have hPn : ∀ A ∈ (P.dynamicalRefinement T n).parts, MeasurableSet A :=
      fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n
    have hQn : ∀ B ∈ (Q.dynamicalRefinement S n).parts, MeasurableSet B :=
      fun _ ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ hS.measurable n
    have hsub := partitionEntropy_inf_le_add (μ := μ.prod ν)
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hPn measurable_fst)
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQn measurable_snd)
    rw [MeasureTheory.measurePreserving_fst.partitionEntropy_preimage hPn,
      MeasureTheory.measurePreserving_snd.partitionEntropy_preimage hQn] at hsub
    exact (div_le_div_of_nonneg_right hsub hn_pos.le).trans_eq (add_div _ _ _)
  exact le_of_tendsto_of_tendsto (hTS.tendsto_partitionEntropy_div hR_meas)
    ((hT.tendsto_partitionEntropy_div hP).add (hS.tendsto_partitionEntropy_div hQ))
    ((eventually_ge_atTop 1).mono hbound)

/-- Binary product of two zero-entropy probability-preserving systems has zero Kolmogorov–Sinai
entropy. -/
theorem kolmogorovSinaiEntropy_prod_eq_zero {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : X → X} {S : Y → Y} (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hT0 : kolmogorovSinaiEntropy T μ = 0) (hS0 : kolmogorovSinaiEntropy S ν = 0) :
    kolmogorovSinaiEntropy (fun q : X × Y ↦ (T q.1, S q.2)) (μ.prod ν) = 0 := by
  let TS : X × Y → X × Y := fun q ↦ (T q.1, S q.2)
  have hTS : MeasurePreserving TS (μ.prod ν) (μ.prod ν) := hT.prod hS
  let C : Set (Set (X × Y)) := {A : Set (X × Y) |
    ∃ (P : Finpartition (Set.univ : Set X)) (Q : Finpartition (Set.univ : Set Y)),
      (∀ u ∈ P.parts, MeasurableSet u) ∧ (∀ v ∈ Q.parts, MeasurableSet v) ∧
      MeasurableSet[MeasurableSpace.generateFrom
        (((P.preimage Prod.fst ⊓ Q.preimage Prod.snd)).parts : Set (Set (X × Y)))] A}
  have huniv_C : (Set.univ : Set (X × Y)) ∈ C :=
    ⟨⊤, ⊤, fun _ h ↦ (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ h)) ▸ .univ,
      fun _ h ↦ (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ h)) ▸ .univ,
      @MeasurableSet.univ (X × Y) (MeasurableSpace.generateFrom _)⟩
  have hC_ring : IsSetRing C :=
    { empty_mem := ⟨⊤, ⊤,
        fun _ h ↦ (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ h)) ▸ .univ,
        fun _ h ↦ (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ h)) ▸ .univ,
        @MeasurableSet.empty (X × Y) (MeasurableSpace.generateFrom _)⟩
      union_mem := by
        rintro s t ⟨P₁, Q₁, hP₁, hQ₁, hs⟩ ⟨P₂, Q₂, hP₂, hQ₂, ht⟩
        refine ⟨P₁ ⊓ P₂, Q₁ ⊓ Q₂, measurableSet_of_mem_inf hP₁ hP₂,
          measurableSet_of_mem_inf hQ₁ hQ₂, ?_⟩
        have hle1 : (P₁ ⊓ P₂).preimage Prod.fst ⊓ (Q₁ ⊓ Q₂).preimage Prod.snd ≤
            P₁.preimage Prod.fst ⊓ Q₁.preimage Prod.snd :=
          inf_le_inf (Finpartition.preimage_mono inf_le_left _)
            (Finpartition.preimage_mono inf_le_left _)
        have hle2 : (P₁ ⊓ P₂).preimage Prod.fst ⊓ (Q₁ ⊓ Q₂).preimage Prod.snd ≤
            P₂.preimage Prod.fst ⊓ Q₂.preimage Prod.snd :=
          inf_le_inf (Finpartition.preimage_mono inf_le_right _)
            (Finpartition.preimage_mono inf_le_right _)
        exact MeasurableSet.union (generateFrom_parts_mono hle1 s hs)
          (generateFrom_parts_mono hle2 t ht)
      sdiff_mem := by
        rintro s t ⟨P₁, Q₁, hP₁, hQ₁, hs⟩ ⟨P₂, Q₂, hP₂, hQ₂, ht⟩
        refine ⟨P₁ ⊓ P₂, Q₁ ⊓ Q₂, measurableSet_of_mem_inf hP₁ hP₂,
          measurableSet_of_mem_inf hQ₁ hQ₂, ?_⟩
        have hle1 : (P₁ ⊓ P₂).preimage Prod.fst ⊓ (Q₁ ⊓ Q₂).preimage Prod.snd ≤
            P₁.preimage Prod.fst ⊓ Q₁.preimage Prod.snd :=
          inf_le_inf (Finpartition.preimage_mono inf_le_left _)
            (Finpartition.preimage_mono inf_le_left _)
        have hle2 : (P₁ ⊓ P₂).preimage Prod.fst ⊓ (Q₁ ⊓ Q₂).preimage Prod.snd ≤
            P₂.preimage Prod.fst ⊓ Q₂.preimage Prod.snd :=
          inf_le_inf (Finpartition.preimage_mono inf_le_right _)
            (Finpartition.preimage_mono inf_le_right _)
        exact MeasurableSet.diff (generateFrom_parts_mono hle1 s hs)
          (generateFrom_parts_mono hle2 t ht) }
  have hC_cov : ∃ D : Set (Set (X × Y)), D.Countable ∧ D ⊆ C ∧ (μ.prod ν) (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr huniv_C, by simp⟩
  have hprod_eq : (inferInstance : MeasurableSpace (X × Y)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · change MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace X) ⊔
        MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace Y) ≤
        MeasurableSpace.generateFrom C
      refine sup_le ?_ ?_
      · rw [MeasurableSpace.comap_eq_generateFrom]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨u, hu, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom ⟨Finpartition.bipartition u, ⊤, ?_,
          fun _ h ↦ (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ h)) ▸ .univ,
          ?_⟩
        · intro a ha
          rw [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton] at ha
          rcases ha.2 with rfl | rfl
          · exact hu
          · exact hu.compl
        · rw [Finpartition.preimage_top, inf_top_eq]
          by_cases hu_bot : Prod.fst ⁻¹' u = (∅ : Set (X × Y))
          · rw [hu_bot]
            exact @MeasurableSet.empty (X × Y) (MeasurableSpace.generateFrom _)
          · have hu_x : u ≠ ⊥ := fun h ↦ hu_bot (by rw [h, Set.bot_eq_empty, Set.preimage_empty])
            refine MeasurableSpace.measurableSet_generateFrom ?_
            rw [Finpartition.parts_preimage, Finset.mem_coe, Finset.mem_erase, Finset.mem_image]
            exact ⟨hu_bot, u, Finpartition.mem_bipartition_of_ne_bot hu_x, rfl⟩
      · rw [MeasurableSpace.comap_eq_generateFrom]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨v, hv, rfl⟩
        refine MeasurableSpace.measurableSet_generateFrom ⟨⊤, Finpartition.bipartition v,
          fun _ h ↦ (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ h)) ▸ .univ,
          ?_, ?_⟩
        · intro a ha
          rw [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
            Finset.mem_singleton] at ha
          rcases ha.2 with rfl | rfl
          · exact hv
          · exact hv.compl
        · rw [Finpartition.preimage_top, top_inf_eq]
          by_cases hv_bot : Prod.snd ⁻¹' v = (∅ : Set (X × Y))
          · rw [hv_bot]
            exact @MeasurableSet.empty (X × Y) (MeasurableSpace.generateFrom _)
          · have hv_y : v ≠ ⊥ := fun h ↦ hv_bot (by rw [h, Set.bot_eq_empty, Set.preimage_empty])
            refine MeasurableSpace.measurableSet_generateFrom ?_
            rw [Finpartition.parts_preimage, Finset.mem_coe, Finset.mem_erase, Finset.mem_image]
            exact ⟨hv_bot, v, Finpartition.mem_bipartition_of_ne_bot hv_y, rfl⟩
    · rintro A ⟨P, Q, hP, hQ, hA⟩
      exact MeasurableSpace.generateFrom_le
        (measurableSet_of_mem_inf
          (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP measurable_fst)
          (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ measurable_snd)) A hA
  refine kolmogorovSinaiEntropy_eq_zero_of_approx hTS fun W hW ε δ hε hδ ↦ ?_
  have hex : ∀ B : W.parts, ∃ P : Finpartition (Set.univ : Set X),
      ∃ Q : Finpartition (Set.univ : Set Y),
        (∀ u ∈ P.parts, MeasurableSet u) ∧ (∀ v ∈ Q.parts, MeasurableSet v) ∧
        ∃ A : Set (X × Y), MeasurableSet[MeasurableSpace.generateFrom
          (((P.preimage Prod.fst ⊓ Q.preimage Prod.snd)).parts : Set (Set (X × Y)))] A ∧
        (μ.prod ν) (B.1 ∆ A) < δ := by
    intro B
    obtain ⟨A, ⟨P, Q, hP, hQ, hAm⟩, hlt⟩ :=
      exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC_ring hC_cov hprod_eq (hW B.1 B.2) hδ
    exact ⟨P, Q, hP, hQ, A, hAm, by rwa [symmDiff_comm]⟩
  choose PB QB hPB hQB AB hABm hABlt using hex
  let P : Finpartition (Set.univ : Set X) := Finset.univ.inf PB
  let Q : Finpartition (Set.univ : Set Y) := Finset.univ.inf QB
  have hP_meas : ∀ u ∈ P.parts, MeasurableSet u := by
    have hind : ∀ s : Finset W.parts, ∀ u ∈ (s.inf PB).parts, MeasurableSet u := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro u hu
        rw [Finset.inf_empty, Finpartition.parts_top (univ_ne_bot_prob μ),
          Finset.mem_singleton] at hu
        exact hu ▸ MeasurableSet.univ
      | @insert B s _ ih =>
        intro u hu
        rw [Finset.inf_insert] at hu
        exact measurableSet_of_mem_inf (hPB B) ih u hu
    exact hind Finset.univ
  have hQ_meas : ∀ v ∈ Q.parts, MeasurableSet v := by
    have hind : ∀ s : Finset W.parts, ∀ v ∈ (s.inf QB).parts, MeasurableSet v := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro v hv
        rw [Finset.inf_empty, Finpartition.parts_top (univ_ne_bot_prob ν),
          Finset.mem_singleton] at hv
        exact hv ▸ MeasurableSet.univ
      | @insert B s _ ih =>
        intro v hv
        rw [Finset.inf_insert] at hv
        exact measurableSet_of_mem_inf (hQB B) ih v hv
    exact hind Finset.univ
  let R := P.preimage Prod.fst ⊓ Q.preimage Prod.snd
  have hR_meas : ∀ C ∈ R.parts, MeasurableSet C :=
    measurableSet_of_mem_inf
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP_meas measurable_fst)
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ_meas measurable_snd)
  have hP0 : dynamicalPartitionEntropy T μ P = 0 := by
    refine le_antisymm ?_ (dynamicalPartitionEntropy_nonneg T P)
    have hle : ENNReal.ofReal (dynamicalPartitionEntropy T μ P) ≤ 0 := by
      rw [← hT0, kolmogorovSinaiEntropy_def]
      exact le_iSup₂ (f := fun (P₁ : Finpartition (Set.univ : Set X))
        (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦ ENNReal.ofReal (dynamicalPartitionEntropy T μ P₁))
        P hP_meas
    simpa using hle
  have hQ0 : dynamicalPartitionEntropy S ν Q = 0 := by
    refine le_antisymm ?_ (dynamicalPartitionEntropy_nonneg S Q)
    have hle : ENNReal.ofReal (dynamicalPartitionEntropy S ν Q) ≤ 0 := by
      rw [← hS0, kolmogorovSinaiEntropy_def]
      exact le_iSup₂ (f := fun (Q₁ : Finpartition (Set.univ : Set Y))
        (_ : ∀ B ∈ Q₁.parts, MeasurableSet B) ↦ ENNReal.ofReal (dynamicalPartitionEntropy S ν Q₁))
        Q hQ_meas
    simpa using hle
  have hR_ent : dynamicalPartitionEntropy TS (μ.prod ν) R < ε := by
    have hle := dynamicalPartitionEntropy_prod_le hT hS hP_meas hQ_meas
    rw [hP0, hQ0, add_zero] at hle
    exact hle.trans_lt hε
  refine ⟨R, hR_meas, hR_ent, fun B hB ↦ ?_⟩
  have hle_R : R ≤ (PB ⟨B, hB⟩).preimage Prod.fst ⊓ (QB ⟨B, hB⟩).preimage Prod.snd :=
    inf_le_inf (Finpartition.preimage_mono (Finset.inf_le (Finset.mem_univ _)) _)
      (Finpartition.preimage_mono (Finset.inf_le (Finset.mem_univ _)) _)
  exact ⟨AB ⟨B, hB⟩, generateFrom_parts_mono hle_R _ (hABm ⟨B, hB⟩), hABlt ⟨B, hB⟩⟩

end ProductEntropy

end Papers.arxiv_2410_11787
