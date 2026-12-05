module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuetian Luo, Rina Foygel Barber, "Is
   Algorithmic Stability Testable? A Unified Framework under Computational Constraints",
   arXiv:2405.15107 (v1), https://arxiv.org/abs/2405.15107. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2405_15107.MixtureCoupling
public import TauCeti.Probability.Distributions.Multinomial.Basic

import PaperLib.MeasureTheory.Measure.BoundedAtomPartition
import PaperLib.Probability.Distributions.MultinomialPointMass
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Bounded-Atom Partitions, Multinomial Cell Counts, and Histogram Perturbations

Formalization of the bounded-atom measurable partition and multinomial count-vector lemmas
(Appendix H), the uniform empirical cell-count bound (Appendix E, Lemma 4), and the histogram-cell
algorithm override and Bernoulli Hoeffding concentration lemmas used in the deterministic
computational impossibility proof (Appendix E) from Yuetian Luo and Rina Foygel Barber,
*Is Algorithmic Stability Testable? A Unified Framework under Computational Constraints*
(`arXiv:2405.15107v1`), proved under standard Lean axioms.

## Main declarations

- `lem_partition_2`, `lem_partition`, `lem_multinom`, `dataCountVec`, `dataCountVec_apply`,
  `measurable_dataCountVec`, `lem_data_counts`.
- `HistIndex`, `histIndexOf`, `histIndexOf_eq_iff`, `measurable_histIndexOf`.
- `histOverrideAlg`, `histOverrideAlg_false`, `histOverrideAlg_run_of_ne_true`,
  `histOverrideAlg_isSymmetric`, `histOverrideAlg_isDeterministic`,
  `one_sub_instabilityProb_histOverrideAlg`.
- `measureReal_pi_bernoulli_false`, `hoeffding_bernoulli_weighted_sum`,
  `exp_neg_two_div_sq_mul_le`.

## Source correspondence

`arXiv:2405.15107v1` (`alg_stability_comp.tex`):
- Appendix E (`\label{lem:data_counts}`, lines 773–852): `dataCountVec`, `lem_data_counts`,
  `HistIndex`, `histIndexOf`, `histOverrideAlg`, `one_sub_instabilityProb_histOverrideAlg`,
  `measureReal_pi_bernoulli_false`, `hoeffding_bernoulli_weighted_sum`,
  `exp_neg_two_div_sq_mul_le`.
- Appendix H (`\label{lem:multinom}`,
  lines 960–1063): `lem_multinom`, `lem_partition`, `lem_partition_2`.

## Formalization Notes

None.
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_15107

/-! ### 1. Bounded-Atom Partitions, Multinomial PMF Bounds, and Empirical Cell Counts -/

section PartitionAndMultinomial

/-- For any probability measure $P$ on a countably separated measurable space whose singleton
masses satisfy $P(\{z\}) \le \gamma \le 1$, there exists a measurable set $C$ with
$\gamma / 2 \le P(C) \le \gamma$. -/
theorem lem_partition_2 {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
    (P : Measure Z) [IsProbabilityMeasure P] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hP : ∀ z : Z, P.real {z} ≤ γ) :
    ∃ C : Set Z, MeasurableSet C ∧ γ / 2 ≤ P.real C ∧ P.real C ≤ γ :=
  MeasureTheory.exists_measurableSet_measureReal_mem_Icc_of_le P hγ0 hγ1 hP

/-- For $M \ge 2$ and any probability measure $P$ on a countably separated measurable space whose
singleton masses satisfy $P(\{z\}) \le \gamma < 1 / (M - 1)$, there exists a measurable $M$-way
partition $(C_m)_{m < M}$ with $P(C_m) \ge \min(1 / (2M - 1),\, 1 - (M - 1)\gamma)$ for each $m$. -/
theorem lem_partition {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
    (P : Measure Z) [IsProbabilityMeasure P] {M : ℕ} (hM : 2 ≤ M) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : γ < 1 / ((M : ℝ) - 1)) (hP : ∀ z : Z, P.real {z} ≤ γ) :
    ∃ C : Fin M → Set Z,
      (∀ m, MeasurableSet (C m)) ∧ Pairwise (Disjoint on C) ∧ (⋃ m, C m) = Set.univ ∧
      ∀ m, min (1 / (2 * (M : ℝ) - 1)) (1 - ((M : ℝ) - 1) * γ) ≤ P.real (C m) :=
  MeasureTheory.exists_measurable_partition_measureReal_ge_of_le P hM hγ0 hγ hP

/-- For every $M \ge 2$, there exists a constant $C_M > 0$ depending only on $M$ such that for
every strictly positive probability vector $p$ on $M$ categories, every sample size $n \ge 1$, and
every count vector $k : \mathrm{Fin}\,M \to \mathbb{N}$, the multinomial point mass at $k$ is at
most $C_M / \sqrt{n^{M - 1} \prod_{m=1}^M p_m}$. -/
theorem lem_multinom {M : ℕ} (hM : 2 ≤ M) :
    ∃ C_M : ℝ, 0 < C_M ∧
      ∀ (p : Convexity.StdSimplex ℝ≥0 (Fin M)), (∀ m : Fin M, 0 < (p.weights m : ℝ)) →
        ∀ {n : ℕ}, 1 ≤ n → ∀ k : Fin M → ℕ,
          (TauCeti.Probability.multinomialMeasure n p).real {k} ≤
            C_M / Real.sqrt ((n : ℝ) ^ (M - 1) * ∏ m : Fin M, (p.weights m : ℝ)) := by
  obtain ⟨C_M, hC_pos, hbound⟩ :=
    ProbabilityTheory.exists_multinomialMeasure_real_singleton_le_sqrt_prod M hM
  exact ⟨C_M, hC_pos, fun p hp _ hn k ↦ hbound (Fintype.card_fin M) p hp hn k⟩

/-- Empirical cell-count vector $c(\mathcal{D}_n) = (c_1(\mathcal{D}_n), \dots, c_M(\mathcal{D}_n))$
recording the number of sample points of $D$ falling into each set $C_m$. -/
noncomputable def dataCountVec {Z : Type*} {M n : ℕ} (C : Fin M → Set Z) (D : Fin n → Z) :
    Fin M → ℕ :=
  fun m ↦ by classical exact (Finset.univ.filter fun j : Fin n ↦ D j ∈ C m).card

/-- Evaluation of `dataCountVec` at cell index `m` as the cardinality of sample indices in `C m`. -/
@[simp]
theorem dataCountVec_apply {Z : Type*} {M n : ℕ} (C : Fin M → Set Z) (D : Fin n → Z) (m : Fin M)
    [DecidablePred (· ∈ C m)] :
    dataCountVec C D m = (Finset.univ.filter fun j : Fin n ↦ D j ∈ C m).card := by
  dsimp only [dataCountVec]
  exact congrArg (fun d ↦ (@Finset.filter _ (fun j ↦ D j ∈ C m) d Finset.univ).card)
    (Subsingleton.elim _ _)

private lemma dataCountVec_le {Z : Type*} {M n : ℕ} (C : Fin M → Set Z) (D : Fin n → Z)
    (m : Fin M) : dataCountVec C D m ≤ n := by
  classical rw [dataCountVec_apply]; exact (Finset.card_filter_le _ _).trans_eq (by simp)

private lemma dataCountVec_comp_perm {Z : Type*} {M n : ℕ} (C : Fin M → Set Z) (D : Fin n → Z)
    (σ : Equiv.Perm (Fin n)) : dataCountVec C (D ∘ σ) = dataCountVec C D := by
  classical
  funext m; rw [dataCountVec_apply, dataCountVec_apply]
  exact Finset.card_bij (fun j _ ↦ σ j) (fun j hj ↦ by simpa using hj)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩)

private noncomputable def cellOf {Z : Type*} {M : ℕ} {C : Fin M → Set Z}
    (hunion : (⋃ m, C m) = Set.univ) (z : Z) : Fin M :=
  (Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ z)).choose

private lemma mem_cell_iff_cellOf_eq {Z : Type*} {M : ℕ} {C : Fin M → Set Z}
    (hdisj : Pairwise (Disjoint on C)) (hunion : (⋃ m, C m) = Set.univ) (z : Z) (m : Fin M) :
    z ∈ C m ↔ cellOf hunion z = m := by
  have hspec : z ∈ C (cellOf hunion z) :=
    (Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ z)).choose_spec
  refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ hspec⟩
  by_contra hne
  exact Set.disjoint_left.mp (hdisj (Ne.symm hne)) hz hspec

private lemma dataCountVec_eq_card_cellOf {Z : Type*} {M n : ℕ} {C : Fin M → Set Z}
    (hdisj : Pairwise (Disjoint on C)) (hunion : (⋃ m, C m) = Set.univ) (D : Fin n → Z)
    (m : Fin M) :
    dataCountVec C D m = (Finset.univ.filter fun j : Fin n ↦ cellOf hunion (D j) = m).card := by
  classical
  rw [dataCountVec_apply]; congr 1; ext j; simp [mem_cell_iff_cellOf_eq hdisj hunion]

private lemma dataCountVec_sum_eq {Z : Type*} {M n : ℕ} {C : Fin M → Set Z}
    (hdisj : Pairwise (Disjoint on C)) (hunion : (⋃ m, C m) = Set.univ) (D : Fin n → Z) :
    ∑ m : Fin M, dataCountVec C D m = n := by
  have hrew : (∑ m : Fin M, dataCountVec C D m) = ∑ m ∈ (Finset.univ : Finset (Fin M)),
      (Finset.univ.filter fun j : Fin n ↦ cellOf hunion (D j) = m).card :=
    Finset.sum_congr rfl fun m _ ↦ dataCountVec_eq_card_cellOf hdisj hunion D m
  rw [hrew, ← Finset.card_eq_sum_card_fiberwise (fun j _ ↦ Finset.mem_univ (cellOf hunion (D j))),
    Finset.card_fin]

private lemma measurable_cellOf {Z : Type*} [MeasurableSpace Z] {M : ℕ} {C : Fin M → Set Z}
    (hC : ∀ m, MeasurableSet (C m)) (hdisj : Pairwise (Disjoint on C))
    (hunion : (⋃ m, C m) = Set.univ) : Measurable (cellOf hunion) := by
  intro s _; classical
  have hs : s = ⋃ m ∈ s.toFinset, ({m} : Set (Fin M)) := by ext m; simp
  rw [hs, Set.preimage_iUnion₂]
  refine Finset.measurableSet_biUnion _ fun m _ ↦ ?_
  have hpre : cellOf hunion ⁻¹' ({m} : Set (Fin M)) = C m := by
    ext z; simp [mem_cell_iff_cellOf_eq hdisj hunion]
  exact hpre ▸ hC m

/-- Measurability of the empirical cell-count map `dataCountVec C` for a measurable
partition `C`. -/
theorem measurable_dataCountVec {Z : Type*} [MeasurableSpace Z] {M n : ℕ}
    {C : Fin M → Set Z} (hC : ∀ m, MeasurableSet (C m)) (hdisj : Pairwise (Disjoint on C))
    (hunion : (⋃ m, C m) = Set.univ) : Measurable (dataCountVec C : (Fin n → Z) → Fin M → ℕ) := by
  have hcomp : (dataCountVec C : (Fin n → Z) → Fin M → ℕ) =
      (fun (g : Fin n → Fin M) (m : Fin M) ↦ (Finset.univ.filter fun j ↦ g j = m).card) ∘
        (fun D j ↦ cellOf hunion (D j)) := by
    funext D m; exact dataCountVec_eq_card_cellOf hdisj hunion D m
  rw [hcomp]
  exact Measurable.of_discrete.comp
    (Measurable.of_eval fun j ↦ (measurable_cellOf hC hdisj hunion).comp (measurable_pi_apply j))

private noncomputable def partitionSimplex {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {M : ℕ} {C : Fin M → Set Z} (hC : ∀ m, MeasurableSet (C m))
    (hdisj : Pairwise (Disjoint on C)) (hunion : (⋃ m, C m) = Set.univ) :
    Convexity.StdSimplex ℝ≥0 (Fin M) where
  weights := Finsupp.equivFunOnFinite.symm fun m ↦ Real.toNNReal (P.real (C m))
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    ext; push_cast
    simp_rw [Real.coe_toNNReal _ measureReal_nonneg, Measure.real_def]
    have hbi : (⋃ m ∈ (Finset.univ : Finset (Fin M)), C m) = Set.univ := by simpa using hunion
    have htr := congrArg ENNReal.toReal (measure_biUnion_finset (μ := P) (s := Finset.univ)
      (fun _ _ _ _ hij ↦ hdisj hij) (fun m _ ↦ hC m))
    rw [hbi, measure_univ, ENNReal.toReal_one,
      ENNReal.toReal_sum (fun m _ ↦ measure_ne_top P (C m))] at htr
    exact htr.symm

private lemma map_dataCountVec_pi {Z : Type*} [MeasurableSpace Z] (P : Measure Z)
    [IsProbabilityMeasure P] {M : ℕ} {C : Fin M → Set Z} (hC : ∀ m, MeasurableSet (C m))
    (hdisj : Pairwise (Disjoint on C)) (hunion : (⋃ m, C m) = Set.univ) (n : ℕ) :
    (Measure.pi (fun _ : Fin n ↦ P)).map (dataCountVec C) =
      TauCeti.Probability.multinomialMeasure n (partitionSimplex P hC hdisj hunion) := by
  let p := partitionSimplex P hC hdisj hunion
  have hcell_meas : Measurable (cellOf hunion) := measurable_cellOf hC hdisj hunion
  have hcat : P.map (cellOf hunion) = TauCeti.Probability.categoricalMeasure p := by
    ext s _; classical
    have hs : s = ⋃ m ∈ s.toFinset, ({m} : Set (Fin M)) := by ext m; simp
    rw [hs, measure_biUnion_finset (fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr hij)
        (fun m _ ↦ measurableSet_singleton m),
      measure_biUnion_finset (fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr hij)
        (fun m _ ↦ measurableSet_singleton m)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Measure.map_apply hcell_meas (measurableSet_singleton m),
      TauCeti.Probability.categoricalMeasure_singleton]
    have hpre : cellOf hunion ⁻¹' ({m} : Set (Fin M)) = C m := by
      ext z; simp [mem_cell_iff_cellOf_eq hdisj hunion]
    rw [hpre]
    dsimp only [p, partitionSimplex]
    rw [Finsupp.equivFunOnFinite_symm_apply_apply, Measure.real_def, ← ENNReal.ofReal,
      ENNReal.ofReal_toReal (measure_ne_top P (C m))]
  let cellVec : (Fin n → Z) → (Fin n → Fin M) := fun D j ↦ cellOf hunion (D j)
  have hcellVec_meas : Measurable cellVec :=
    Measurable.of_eval fun j ↦ hcell_meas.comp (measurable_pi_apply j)
  have hcomp : (dataCountVec C : (Fin n → Z) → Fin M → ℕ) =
      (fun (g : Fin n → Fin M) m ↦ (Finset.univ.filter fun j ↦ g j = m).card) ∘ cellVec := by
    funext D m; exact dataCountVec_eq_card_cellOf hdisj hunion D m
  have hpi_map : (Measure.pi (fun _ : Fin n ↦ P)).map cellVec =
      Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure p) := by
    rw [Measure.pi_map_pi (fun _ ↦ hcell_meas.aemeasurable)]; simp only [hcat]
  rw [hcomp, ← Measure.map_map Measurable.of_discrete hcellVec_meas, hpi_map,
    TauCeti.Probability.map_card_filter_pi_categoricalMeasure, Fintype.card_fin]

/-- Uniform empirical cell-count upper bound: for every $M \ge 2$ and $0 \le \gamma < 1 / (M - 1)$,
there exists $C_{M, \gamma} > 0$ depending only on $M$ and $\gamma$ such that any probability
measure $P$ on a countably separated measurable space with $\sup_z P(\{z\}) \le \gamma$ admits a
measurable $M$-way partition $C$ satisfying
$P^n\{c(\mathcal{D}_n) = k\} \le C_{M, \gamma} / n^{(M - 1) / 2}$ for all $n \ge 1$ and $k$. -/
theorem lem_data_counts {M : ℕ} (hM : 2 ≤ M) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ : γ < 1 / ((M : ℝ) - 1)) :
    ∃ C_Mg : ℝ, 0 < C_Mg ∧
      ∀ {Z : Type*} [MeasurableSpace Z] [MeasurableSpace.CountablySeparated Z]
        (P : Measure Z) [IsProbabilityMeasure P], (∀ z : Z, P.real {z} ≤ γ) →
        ∃ C : Fin M → Set Z,
          (∀ m, MeasurableSet (C m)) ∧ Pairwise (Disjoint on C) ∧ (⋃ m, C m) = Set.univ ∧
          ∀ {n : ℕ}, 1 ≤ n → ∀ k : Fin M → ℕ,
            (Measure.pi (fun _ : Fin n ↦ P)).real {D : Fin n → Z | dataCountVec C D = k} ≤
              C_Mg / (n : ℝ) ^ (((M : ℝ) - 1) / 2) := by
  have hM_ge : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1_pos : 0 < (M : ℝ) - 1 := by linarith
  let b : ℝ := min (1 / (2 * (M : ℝ) - 1)) (1 - ((M : ℝ) - 1) * γ)
  have hb_pos : 0 < b := lt_min (div_pos one_pos (by linarith))
    (by have := (lt_div_iff₀ hM1_pos).mp hγ; linarith)
  have hsqrt_b_pos : 0 < Real.sqrt (b ^ M) := Real.sqrt_pos.mpr (pow_pos hb_pos M)
  let C_Mg : ℝ := ProbabilityTheory.multinomialProdConst M / Real.sqrt (b ^ M)
  refine ⟨C_Mg, div_pos (ProbabilityTheory.multinomialProdConst_pos M) hsqrt_b_pos,
    fun {Z} _ _ P _ hP ↦ ?_⟩
  obtain ⟨C, hC_meas, hC_disj, hC_union, hC_ge⟩ := lem_partition P hM hγ0 hγ hP
  refine ⟨C, hC_meas, hC_disj, hC_union, fun {n} hn k ↦ ?_⟩
  let p := partitionSimplex P hC_meas hC_disj hC_union
  have hp_ge : ∀ m : Fin M, b ≤ (p.weights m : ℝ) := fun m ↦ by
    dsimp only [p, partitionSimplex]
    rw [Finsupp.equivFunOnFinite_symm_apply_apply, Real.coe_toNNReal _ measureReal_nonneg]
    exact hC_ge m
  have hprod_ge : b ^ M ≤ ∏ m : Fin M, (p.weights m : ℝ) := by
    rw [show b ^ M = ∏ _m : Fin M, b by simp]
    gcongr
    exact hp_ge _
  have hmap_real : (Measure.pi (fun _ : Fin n ↦ P)).real {D : Fin n → Z | dataCountVec C D = k} =
      (TauCeti.Probability.multinomialMeasure n p).real {k} := by
    change ((Measure.pi fun _ : Fin n ↦ P) (dataCountVec C ⁻¹' {k})).toReal = _
    rw [← Measure.map_apply (measurable_dataCountVec hC_meas hC_disj hC_union)
        MeasurableSet.of_discrete,
      map_dataCountVec_pi P hC_meas hC_disj hC_union n, Measure.real_def]
  have hmult := ProbabilityTheory.multinomialMeasure_real_singleton_le_sqrt_prod
    (ι := Fin M) (by simp; omega) (fun m ↦ hb_pos.trans_le (hp_ge m)) hn k
  simp only [Fintype.card_fin] at hmult
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pow : Real.sqrt ((n : ℝ) ^ (M - 1)) = (n : ℝ) ^ (((M : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) (M - 1), ← Real.rpow_mul hn_pos.le,
      Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    ring_nf
  have hdenom_ge : Real.sqrt (b ^ M) * (n : ℝ) ^ (((M : ℝ) - 1) / 2) ≤
      Real.sqrt ((n : ℝ) ^ (M - 1) * ∏ m : Fin M, (p.weights m : ℝ)) := by
    rw [← hsqrt_pow, ← Real.sqrt_mul (pow_nonneg hb_pos.le M), mul_comm (b ^ M)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hprod_ge (pow_nonneg hn_pos.le _))
  rw [hmap_real]
  exact hmult.trans ((div_le_div_of_nonneg_left (ProbabilityTheory.multinomialProdConst_pos M).le
    (mul_pos hsqrt_b_pos (Real.rpow_pos_of_pos hn_pos _)) hdenom_ge).trans_eq
    (div_mul_eq_div_div _ _ _))

end PartitionAndMultinomial

/-! ### 2. Histogram Indices, Perturbed Deterministic Overrides, and Bernoulli Concentration -/

section HistogramPerturbation

/-- Index set $\mathbf{I}_{n, M}$ of $M$-cell count histograms summing to $n$. -/
abbrev HistIndex (n M : ℕ) := {i : Fin M → Fin (n + 1) // ∑ m : Fin M, (i m : ℕ) = n}

/-- Histogram index of an $n$-point dataset $D$ relative to a partition $C$. -/
noncomputable def histIndexOf {Z : Type*} {n M : ℕ} {C : Fin M → Set Z}
    (hdisj : Pairwise (Disjoint on C)) (hunion : (⋃ m, C m) = Set.univ) (D : Fin n → Z) :
    HistIndex n M :=
  ⟨fun m ↦ ⟨dataCountVec C D m, Nat.lt_succ_of_le (dataCountVec_le C D m)⟩,
    dataCountVec_sum_eq hdisj hunion D⟩

/-- The histogram index of $D$ equals $i$ if and only if its empirical cell counts match $i$. -/
theorem histIndexOf_eq_iff {Z : Type*} {n M : ℕ} {C : Fin M → Set Z}
    (hdisj : Pairwise (Disjoint on C)) (hunion : (⋃ m, C m) = Set.univ) (D : Fin n → Z)
    (i : HistIndex n M) :
    histIndexOf hdisj hunion D = i ↔ dataCountVec C D = fun m ↦ (i.1 m : ℕ) := by
  simp only [histIndexOf, Subtype.ext_iff, funext_iff, Fin.ext_iff]

private lemma histIndexOf_comp_perm {Z : Type*} {n M : ℕ} {C : Fin M → Set Z}
    (hdisj : Pairwise (Disjoint on C)) (hunion : (⋃ m, C m) = Set.univ) (D : Fin n → Z)
    (σ : Equiv.Perm (Fin n)) :
    histIndexOf hdisj hunion (D ∘ σ) = histIndexOf hdisj hunion D := by
  ext m; simp only [histIndexOf, congrFun (dataCountVec_comp_perm C D σ) m]

/-- Measurability of the empirical histogram index map `histIndexOf`. -/
theorem measurable_histIndexOf {Z : Type*} [MeasurableSpace Z] {n M : ℕ}
    {C : Fin M → Set Z} (hC : ∀ m, MeasurableSet (C m)) (hdisj : Pairwise (Disjoint on C))
    (hunion : (⋃ m, C m) = Set.univ) : Measurable (histIndexOf hdisj hunion : (Fin n → Z) → _) := by
  intro s _; classical
  have hs : s = ⋃ i ∈ s.toFinset, ({i} : Set (HistIndex n M)) := by ext i; simp
  rw [hs, Set.preimage_iUnion₂]
  refine Finset.measurableSet_biUnion _ fun i _ ↦ ?_
  have hpre : histIndexOf hdisj hunion ⁻¹' ({i} : Set (HistIndex n M)) =
      dataCountVec C ⁻¹' {fun m ↦ (i.1 m : ℕ)} := by ext D; simp [histIndexOf_eq_iff hdisj hunion]
  exact hpre ▸ (measurable_dataCountVec hC hdisj hunion) MeasurableSet.of_discrete

/-- Perturbed algorithm $\mathcal{A}'_q$ that overrides $A$ with `adversarialBaseAlg A ε` on
datasets of size $n$ whose $6$-cell empirical histogram index $i$ has $q(i) = \mathrm{true}$. -/
noncomputable def histOverrideAlg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) (ε : ℝ) (n : ℕ) {C : Fin 6 → Set (X × Y)}
    (hC : ∀ m, MeasurableSet (C m)) (hdisj : Pairwise (Disjoint on C))
    (hunion : (⋃ m, C m) = Set.univ) (q : HistIndex n 6 → Bool) : Algorithm X Y :=
  overrideAlg A (adversarialBaseAlg A ε)
    (fun m D _ _ ↦ ∃ h : m = n, q (histIndexOf hdisj hunion (h ▸ D)) = true)
    (fun m ↦ by
      by_cases hmn : m = n
      · subst hmn
        have heq : {p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X |
              ∃ h : m = m, q (histIndexOf hdisj hunion (h ▸ p.1)) = true} =
            (fun p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X ↦
              q (histIndexOf hdisj hunion p.1)) ⁻¹' {true} := by ext p; simp
        rw [heq]
        exact (Measurable.of_discrete.comp
          ((measurable_histIndexOf hC hdisj hunion).comp measurable_fst))
          (measurableSet_singleton true)
      · have heq : {p : (Fin m → X × Y) × Set.Icc (0 : ℝ) 1 × X |
              ∃ h : m = n, q (histIndexOf hdisj hunion (h ▸ p.1)) = true} = ∅ := by
          ext p; simp [hmn]
        exact heq ▸ MeasurableSet.empty)

/-- When `q` is identically `false`, `histOverrideAlg` coincides with the original algorithm `A`. -/
@[simp]
theorem histOverrideAlg_false {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) (ε : ℝ) (n : ℕ) {C : Fin 6 → Set (X × Y)}
    (hC : ∀ m, MeasurableSet (C m)) (hdisj : Pairwise (Disjoint on C))
    (hunion : (⋃ m, C m) = Set.univ) :
    histOverrideAlg A ε n hC hdisj hunion (fun _ ↦ false) = A := by
  ext m D ξ x
  exact overrideAlg_run_of_neg _ _ _ _ fun ⟨_, h⟩ ↦ Bool.false_ne_true h

/-- On any dataset whose size-$n$ histogram indicator under `q` is `false`, `histOverrideAlg`
evaluates identically to `A`. -/
theorem histOverrideAlg_run_of_ne_true {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) (ε : ℝ) (n : ℕ) {C : Fin 6 → Set (X × Y)}
    (hC : ∀ m, MeasurableSet (C m)) (hdisj : Pairwise (Disjoint on C))
    (hunion : (⋃ m, C m) = Set.univ) (q : HistIndex n 6 → Bool)
    {m : ℕ} {D : Fin m → X × Y}
    (hq : ∀ hmn : m = n, q (histIndexOf hdisj hunion (hmn ▸ D)) = false)
    (ξ : Set.Icc (0 : ℝ) 1) (x : X) :
    (histOverrideAlg A ε n hC hdisj hunion q).run m D ξ x = A.run m D ξ x :=
  overrideAlg_run_of_neg _ _ _ _ fun ⟨hmn, htrue⟩ ↦ Bool.false_ne_true ((hq hmn).symm.trans htrue)

/-- `histOverrideAlg` preserves permutation symmetry of the underlying algorithm `A`. -/
theorem histOverrideAlg_isSymmetric {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {A : Algorithm X Y} (hA : A.IsSymmetric) (ε : ℝ) (n : ℕ) {C : Fin 6 → Set (X × Y)}
    (hC : ∀ m, MeasurableSet (C m)) (hdisj : Pairwise (Disjoint on C))
    (hunion : (⋃ m, C m) = Set.univ) (q : HistIndex n 6 → Bool) :
    (histOverrideAlg A ε n hC hdisj hunion q).IsSymmetric := by
  refine overrideAlg_isSymmetric hA (adversarialBaseAlg_isSymmetric A ε) _ fun m D σ _ _ ↦ ?_
  by_cases hmn : m = n
  · subst hmn; simp [histIndexOf_comp_perm hdisj hunion]
  · simp [hmn]

/-- `histOverrideAlg` preserves determinism of the underlying algorithm `A`. -/
theorem histOverrideAlg_isDeterministic {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {A : Algorithm X Y} (hA : A.IsDeterministic) (ε : ℝ) (n : ℕ) {C : Fin 6 → Set (X × Y)}
    (hC : ∀ m, MeasurableSet (C m)) (hdisj : Pairwise (Disjoint on C))
    (hunion : (⋃ m, C m) = Set.univ) (q : HistIndex n 6 → Bool) :
    (histOverrideAlg A ε n hC hdisj hunion q).IsDeterministic :=
  overrideAlg_isDeterministic hA (adversarialBaseAlg_isDeterministic hA ε) _ fun _ _ _ _ _ ↦ Iff.rfl

/-- Exact decomposition of the stability probability $1 - \delta^*_\epsilon(\mathcal{A}'_q)$ across
unperturbed histogram cells $q(i) = \mathrm{false}$. -/
theorem one_sub_instabilityProb_histOverrideAlg {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (A : Algorithm X Y) (P : Measure (X × Y)) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) {C : Fin 6 → Set (X × Y)}
    (hC : ∀ m, MeasurableSet (C m)) (hdisj : Pairwise (Disjoint on C))
    (hunion : (⋃ m, C m) = Set.univ) (q : HistIndex n 6 → Bool) :
    1 - instabilityProb (histOverrideAlg A ε n hC hdisj hunion q) P hn ε =
      ∑ i : HistIndex n 6, if q i then 0 else (stabMeasure P n).real
        {ω | predDiff A hn ω ≤ ε ∧ histIndexOf hdisj hunion (trainPrefixN n ω.1) = i} := by
  let A' := histOverrideAlg A ε n hC hdisj hunion q
  have hpred_off : ∀ (D : Fin (n - 1) → X × Y) ξ x, A'.run (n - 1) D ξ x = A.run (n - 1) D ξ x :=
    fun D ξ x ↦ overrideAlg_run_of_neg _ _ _ _ (fun ⟨h, _⟩ ↦ by omega)
  let cellSet : HistIndex n 6 → Set ((Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1) :=
    fun i ↦ {ω | predDiff A hn ω ≤ ε ∧ histIndexOf hdisj hunion (trainPrefixN n ω.1) = i}
  have hcell_meas : ∀ i, MeasurableSet (cellSet i) := fun i ↦
    (measurableSet_le (measurable_predDiff A hn) measurable_const).inter
      (((measurable_histIndexOf hC hdisj hunion).comp
        (Measurable.of_eval fun j : Fin n ↦ (measurable_pi_apply j.castSucc).comp measurable_fst))
        (measurableSet_singleton i))
  have hset_eq : {ω | predDiff A' hn ω ≤ ε} =
      ⋃ i ∈ Finset.univ.filter (fun i : HistIndex n 6 ↦ q i = false), cellSet i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      cellSet]
    refine ⟨fun hle ↦ ?_, fun ⟨i, hqi, hle, hhist⟩ ↦ ?_⟩
    · let i := histIndexOf hdisj hunion (trainPrefixN n ω.1)
      cases hqi : q i with
      | false =>
        have hrun_n : ∀ x, A'.run n (trainPrefixN n ω.1) ω.2 x =
            A.run n (trainPrefixN n ω.1) ω.2 x := fun x ↦
          overrideAlg_run_of_neg _ _ _ _ fun ⟨_, hq⟩ ↦ Bool.false_ne_true (hqi.symm.trans hq)
        rw [predDiff_def, hrun_n, hpred_off, ← predDiff_def] at hle
        exact ⟨i, hqi, hle, rfl⟩
      | true =>
        have hrun_n : A'.run n (trainPrefixN n ω.1) ω.2 (ω.1 (Fin.last n)).1 =
            (adversarialBaseAlg A ε).run n (trainPrefixN n ω.1) ω.2 (ω.1 (Fin.last n)).1 :=
          overrideAlg_run_of_pos _ _ _ _ ⟨rfl, hqi⟩
        have hgt : ε < predDiff A' hn ω := by
          rw [predDiff_def, hrun_n]
          exact adversarialBaseAlg_predDiff_gt_eps A ε hn (hpred_off _ _ _)
        exact absurd hgt (not_lt_of_ge hle)
    · have hrun_n : ∀ x, A'.run n (trainPrefixN n ω.1) ω.2 x =
          A.run n (trainPrefixN n ω.1) ω.2 x := fun x ↦
        overrideAlg_run_of_neg _ _ _ _ fun ⟨_, hq⟩ ↦
          Bool.false_ne_true (hqi.symm.trans (hhist ▸ hq))
      rwa [predDiff_def, hrun_n, hpred_off, ← predDiff_def]
  rw [one_sub_instabilityProb_eq, hset_eq, Measure.real_def,
    measure_biUnion_finset
      (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        simp only [cellSet, Set.mem_ofPred_eq] at h₁ h₂
        exact hne (h₁.2.symm.trans h₂.2))
      (fun i _ ↦ hcell_meas i),
    ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases q i <;> simp [Measure.real_def, cellSet]

/-- Under a product of $\mathrm{Bernoulli}(\rho)$ measures, the probability that
$q_i = \mathrm{false}$ for every index $i \in S$ equals $(1 - \rho)^{|S|}$. -/
theorem measureReal_pi_bernoulli_false {ι : Type*} [Fintype ι]
    (ρ : unitInterval) (S : Finset ι) :
    (Measure.pi (fun _ : ι ↦ ProbabilityTheory.bernoulliMeasure true false ρ)).real
        {q : ι → Bool | ∀ i ∈ S, q i = false} = (1 - (ρ : ℝ)) ^ S.card := by
  classical
  let μ_b := ProbabilityTheory.bernoulliMeasure true false ρ
  have hfalse : (μ_b {false}).toReal = 1 - (ρ : ℝ) :=
    ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem ρ
      (measurableSet_singleton false) (by decide) (Set.mem_singleton false)
  have heq : {q : ι → Bool | ∀ i ∈ S, q i = false} =
      Set.univ.pi (fun i : ι ↦ if i ∈ S then ({false} : Set Bool) else Set.univ) := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
    · split_ifs with hi
      · exact Set.mem_singleton_iff.mpr (h i hi)
      · exact Set.mem_univ _
    · have hi' := h i
      rwa [ite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot, Set.mem_singleton_iff] at hi'
  change ((Measure.pi fun _ : ι ↦ μ_b) {q : ι → Bool | ∀ i ∈ S, q i = false}).toReal = _
  rw [heq, Measure.pi_pi, ENNReal.toReal_prod]
  have hprod : (∏ i : ι, (μ_b (if i ∈ S then ({false} : Set Bool) else Set.univ)).toReal) =
      ∏ i : ι, (if i ∈ S then (1 - (ρ : ℝ)) else 1) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs
    · exact hfalse
    · rw [measure_univ, ENNReal.toReal_one]
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Hoeffding upper-tail bound for a nonnegative weighted sum
$\sum_i p_i \mathbf{1}_{q_i = \mathrm{false}}$ of independent $\mathrm{Bernoulli}(\rho)$
indicators. -/
theorem hoeffding_bernoulli_weighted_sum {ι : Type*} [Fintype ι]
    (ρ : unitInterval) {p : ι → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi (fun _ : ι ↦ ProbabilityTheory.bernoulliMeasure true false ρ)).real
        {q : ι → Bool |
          (1 - (ρ : ℝ)) * (∑ i : ι, p i) + t ≤ ∑ i : ι, (if q i then (0 : ℝ) else p i)} ≤
      Real.exp (-2 * t ^ 2 / ∑ i : ι, (p i) ^ 2) := by
  let μ_b := ProbabilityTheory.bernoulliMeasure true false ρ
  let μ_q := Measure.pi (fun _ : ι ↦ μ_b)
  let g : ι → Bool → ℝ := fun i b ↦ if b then 0 else p i
  let Y : ι → (ι → Bool) → ℝ := fun i q ↦ g i (q i)
  have hY_meas : ∀ i : ι, Measurable (Y i) := fun i ↦
    (Measurable.of_discrete (f := g i)).comp (measurable_pi_apply i)
  have hY_mean : ∀ i : ι, μ_q[Y i] = (1 - (ρ : ℝ)) * p i := fun i ↦ by
    have hmp := (measurePreserving_eval (fun _ : ι ↦ μ_b) i).map_eq
    have heval : ∫ q, g i (q i) ∂μ_q = ∫ b, g i b ∂(μ_q.map (fun q ↦ q i)) :=
      (integral_map (measurable_pi_apply i).aemeasurable
        (Measurable.of_discrete (f := g i)).aestronglyMeasurable).symm
    change ∫ q, g i (q i) ∂μ_q = _
    rw [heval, hmp, ProbabilityTheory.integral_bernoulliMeasure]
    simp [g]
  let Z : ι → (ι → Bool) → ℝ := fun i q ↦ Y i q - μ_q[Y i]
  have hindep : ProbabilityTheory.iIndepFun Z μ_q :=
    ProbabilityTheory.iIndepFun_pi (X := fun i b ↦ g i b - μ_q[Y i])
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
  let c : ι → ℝ≥0 := fun i ↦ (‖p i - 0‖₊ / 2) ^ 2
  have hsubG :
      ∀ i ∈ (Finset.univ : Finset ι), ProbabilityTheory.HasSubgaussianMGF (Z i) (c i) μ_q :=
    fun i _ ↦ ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ_q) (X := Y i)
      (a := 0) (b := p i) (hY_meas i).aemeasurable
      (Filter.Eventually.of_forall fun q ↦ by
        dsimp only [Y, g]; cases q i
        · exact ⟨hp_nonneg i, le_rfl⟩
        · exact ⟨le_rfl, hp_nonneg i⟩)
  have hev : {q : ι → Bool |
        (1 - (ρ : ℝ)) * (∑ i : ι, p i) + t ≤ ∑ i : ι, (if q i then (0 : ℝ) else p i)} =
      {q : ι → Bool | t ≤ ∑ i : ι, Z i q} := by
    ext q
    simp only [Set.mem_ofPred_eq, Z, Y, g, Finset.sum_sub_distrib, hY_mean, ← Finset.mul_sum]
    constructor <;> intro h <;> linarith
  rw [hev]
  refine (ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG ht).trans
    (le_of_eq ?_)
  congr 1
  have hsum_c : (↑(∑ i : ι, c i) : ℝ) = (∑ i : ι, (p i) ^ 2) / 4 := by
    push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [c, sub_zero, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_of_nonneg (hp_nonneg i)]
    ring
  rw [hsum_c]
  by_cases hS : (∑ i : ι, (p i) ^ 2) = 0
  · simp [hS]
  · field_simp [hS]; ring

/-- Elementary bound $\exp(-2 / (n^2 S_2)) \le C_6^2 / n$ when $0 < S_2 \le C_6 / n^{5/2}$. -/
theorem exp_neg_two_div_sq_mul_le {C6 : ℝ} (hC6 : 0 < C6) {n : ℕ} (hn : 1 ≤ n)
    {S2 : ℝ} (hS2_pos : 0 < S2) (hS2_le : S2 ≤ C6 / (n : ℝ) ^ ((5 : ℝ) / 2)) :
    Real.exp (-2 / ((n : ℝ) ^ 2 * S2)) ≤ C6 ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrpow : (n : ℝ) ^ ((5 : ℝ) / 2) = (n : ℝ) ^ 2 * Real.sqrt n := by
    rw [show ((5 : ℝ) / 2) = (2 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_two,
      ← Real.sqrt_eq_rpow]
  have hprod_le : (n : ℝ) ^ 2 * S2 ≤ C6 / Real.sqrt n := by
    have h := mul_le_mul_of_nonneg_left hS2_le (sq_nonneg (n : ℝ))
    rw [hrpow] at h
    exact h.trans_eq (by field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne'])
  let w : ℝ := Real.sqrt n / C6
  have hw_pos : 0 < w := div_pos (Real.sqrt_pos.mpr hn_pos) hC6
  have hrate : -2 / ((n : ℝ) ^ 2 * S2) ≤ -(2 * w) := by
    have hle : 2 * w ≤ 2 / ((n : ℝ) ^ 2 * S2) := by
      have hw_eq : 2 * w = 2 / (C6 / Real.sqrt n) := by
        dsimp only [w]; field_simp [hC6.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      rw [hw_eq]
      exact div_le_div_of_nonneg_left zero_le_two (mul_pos (sq_pos_of_pos hn_pos) hS2_pos) hprod_le
    rw [neg_div]; exact neg_le_neg hle
  have hw2_exp : w ^ 2 ≤ Real.exp (2 * w) := by
    have hw_exp : w ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
    calc w ^ 2 ≤ (Real.exp w) ^ 2 := pow_le_pow_left₀ hw_pos.le hw_exp 2
      _ = Real.exp (2 * w) := by rw [sq, ← Real.exp_add, two_mul]
  have hw2_eq : w ^ 2 = (n : ℝ) / C6 ^ 2 := by
    dsimp only [w]; rw [div_pow, Real.sq_sqrt hn_pos.le]
  calc Real.exp (-2 / ((n : ℝ) ^ 2 * S2))
      ≤ Real.exp (-(2 * w)) := Real.exp_le_exp.mpr hrate
    _ = (Real.exp (2 * w))⁻¹ := Real.exp_neg (2 * w)
    _ ≤ (w ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hw_pos) hw2_exp
    _ = C6 ^ 2 / (n : ℝ) := by rw [hw2_eq, inv_div]

end HistogramPerturbation

end Papers.arxiv_2405_15107
