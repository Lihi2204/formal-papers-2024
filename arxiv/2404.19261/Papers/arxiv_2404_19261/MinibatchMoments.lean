module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atish Agarwala, Jeffrey Pennington, "High
   dimensional analysis reveals conservative sharpening and a stochastic edge of stability",
   arXiv:2404.19261 (v1), https://arxiv.org/abs/2404.19261. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2404_19261.Defs
public import Papers.arxiv_2404_19261.DefsAPI
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Minibatch Moments, Averaging Lemma, and Linearized First-Moment Dynamics

Formalizes Section 2.1, Appendix A.1 (`lem:ave_lemma`), and a canonical uniform without-replacement
minibatch probability space for Agarwala–Pennington (`arXiv:2404.19261v1`), proved under standard
Lean axioms by delegating subset combinatorics and uniform subset matrix moments to
`PaperLib.Probability.Combinatorics.UniformSubsetMoments`.

Main results: `card_powersetCard_univ_filter_mem`, `card_powersetCard_univ_filter_mem_pair`,
`card_powersetCard_univ_filter_mem_pair_of_le_one`, `integral_minibatchDiagMatrix`,
`integral_minibatchDiagMatrix_mul_ne_of_indep`, `integral_minibatchDiagMatrix_mul_self_of_indep`,
`integral_minibatchDiagMatrix_mul_ne`, `integral_minibatchDiagMatrix_mul_self`,
`linearSgdParamSeq_residual_closure`, `integral_linearSgdResidualSeq`,
`integral_linearSgdResidualSeq_succ_sub`, `deterministicEOS_iff`, `uniformMinibatchMeasure`,
`uniformMinibatchPseq`, and `uniformMinibatchPseq_isUniformMinibatchSeq`.
-/

public section

namespace Papers.arxiv_2404_19261

open Matrix MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology InnerProductSpace

/-! ### Finite subset combinatorics and sampling fraction identities -/

/-- Number of size-`B` subsets of `Fin D` containing `i` (`1 ≤ B`). -/
theorem card_powersetCard_univ_filter_mem {D B : ℕ} (hB : 1 ≤ B) (i : Fin D) :
    ((Finset.univ.powersetCard B : Finset (Finset (Fin D))).filter fun S ↦ i ∈ S).card =
      Nat.choose (D - 1) (B - 1) := by
  simpa using Finset.card_powersetCard_filter_mem (U := Fin D) hB i

/-- Number of size-`B` subsets of `Fin D` containing distinct `i ≠ j` (`2 ≤ B`). -/
theorem card_powersetCard_univ_filter_mem_pair {D B : ℕ} (hB : 2 ≤ B) {i j : Fin D}
    (hij : i ≠ j) :
    ((Finset.univ.powersetCard B : Finset (Finset (Fin D))).filter
        fun S ↦ i ∈ S ∧ j ∈ S).card = Nat.choose (D - 2) (B - 2) := by
  simpa using Finset.card_powersetCard_filter_mem_pair (U := Fin D) hB hij

/-- No subset of size `B ≤ 1` contains two distinct elements `i ≠ j`. -/
theorem card_powersetCard_univ_filter_mem_pair_of_le_one {D B : ℕ} (hB : B ≤ 1) {i j : Fin D}
    (hij : i ≠ j) :
    ((Finset.univ.powersetCard B : Finset (Finset (Fin D))).filter
        fun S ↦ i ∈ S ∧ j ∈ S).card = 0 :=
  Finset.card_powersetCard_filter_mem_pair_of_le_one (U := Fin D) hB hij

/-- Ratio identity $\binom{D-1}{B-1} / \binom{D}{B} = B / D = \beta$ for $1 \le B \le D$. -/
theorem choose_sub_one_mul_inv_choose {D B : ℕ} (hB : 1 ≤ B) (hBD : B ≤ D) :
    (Nat.choose (D - 1) (B - 1) : ℝ) * (Nat.choose D B : ℝ)⁻¹ = batchFraction B D := by
  have hreal : (D : ℝ) * (Nat.choose (D - 1) (B - 1) : ℝ) = (Nat.choose D B : ℝ) * (B : ℝ) := by
    exact_mod_cast (by simpa [Nat.sub_add_cancel (le_trans hB hBD), Nat.sub_add_cancel hB] using
      Nat.add_one_mul_choose_eq (D - 1) (B - 1))
  have hch : (Nat.choose D B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hBD).ne'
  have hDn : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [batchFraction_def]; field_simp [hch, hDn]; linarith

/-- Ratio identity $\binom{D-2}{B-2} / \binom{D}{B} = \beta\tilde{\beta}$ for $2 \le B \le D$. -/
theorem choose_sub_two_mul_inv_choose {D B : ℕ} (hB : 2 ≤ B) (hBD : B ≤ D) :
    (Nat.choose (D - 2) (B - 2) : ℝ) * (Nat.choose D B : ℝ)⁻¹ =
      batchFraction B D * pairBatchFraction B D := by
  have h1 : (D : ℝ) * (Nat.choose (D - 1) (B - 1) : ℝ) = (Nat.choose D B : ℝ) * (B : ℝ) := by
    exact_mod_cast (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ D),
      Nat.sub_add_cancel (by omega : 1 ≤ B)] using Nat.add_one_mul_choose_eq (D - 1) (B - 1))
  have h2' : ((D - 1 : ℕ) : ℝ) * (Nat.choose (D - 2) (B - 2) : ℝ) =
      (Nat.choose (D - 1) (B - 1) : ℝ) * ((B - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by simpa [show D - 2 + 1 = D - 1 by omega,
      show B - 2 + 1 = B - 1 by omega] using Nat.add_one_mul_choose_eq (D - 2) (B - 2))
  rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one] at h2'
  have hch : (Nat.choose D B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hBD).ne'
  have hDn : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDm1 : (D : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : D ≠ 1))
  rw [batchFraction_def, pairBatchFraction_def]; field_simp [hch, hDn, hDm1]
  calc (Nat.choose (D - 2) (B - 2) : ℝ) * (D : ℝ) * ((D : ℝ) - 1)
      = (D : ℝ) * (((D : ℝ) - 1) * (Nat.choose (D - 2) (B - 2) : ℝ)) := by ring
    _ = ((D : ℝ) * (Nat.choose (D - 1) (B - 1) : ℝ)) * ((B : ℝ) - 1) := by rw [h2']; ring
    _ = (Nat.choose D B : ℝ) * (B : ℝ) * ((B : ℝ) - 1) := by rw [h1]

/-! ### Diagonal matrix algebra and basic properties of `IsUniformMinibatchSeq` -/

@[simp] theorem minibatchDiagMatrix_mul_apply {D : ℕ} (S : Finset (Fin D))
    (M : Matrix (Fin D) (Fin D) ℝ) (i j : Fin D) :
    (minibatchDiagMatrix S * M) i j = minibatchDiagMatrix S i i * M i j := by
  rw [minibatchDiagMatrix_def, Matrix.diagonal_mul]; simp

@[simp] theorem mul_minibatchDiagMatrix_apply {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ)
    (S : Finset (Fin D)) (i j : Fin D) :
    (M * minibatchDiagMatrix S) i j = M i j * minibatchDiagMatrix S j j := by
  rw [minibatchDiagMatrix_def, Matrix.mul_diagonal]; simp

theorem minibatchDiagMatrix_mul_mul_apply {D : ℕ} (S T : Finset (Fin D))
    (M : Matrix (Fin D) (Fin D) ℝ) (i j : Fin D) :
    (minibatchDiagMatrix S * M * minibatchDiagMatrix T) i j =
      minibatchDiagMatrix S i i * M i j * minibatchDiagMatrix T j j := by
  rw [mul_minibatchDiagMatrix_apply, minibatchDiagMatrix_mul_apply]

@[simp] theorem minibatchDiagMatrix_mulVec_apply {D : ℕ} (S : Finset (Fin D)) (z : Fin D → ℝ)
    (i : Fin D) : (minibatchDiagMatrix S *ᵥ z) i = minibatchDiagMatrix S i i * z i := by
  rw [minibatchDiagMatrix_def, Matrix.mulVec_diagonal]; simp

section UniformMinibatchSeqProps

variable {D B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {P : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}

theorem isUniformMinibatchSeq_isProbabilityMeasure (hP : IsUniformMinibatchSeq B μ P) :
    IsProbabilityMeasure μ := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨_, _, _, _, hindep, _⟩
  exact hindep.isProbabilityMeasure

theorem isUniformMinibatchSeq_le_dim (hP : IsUniformMinibatchSeq B μ P) : B ≤ D := by
  have hprob := isUniformMinibatchSeq_isProbabilityMeasure hP
  have hne : Nonempty Ω := by
    by_contra h; rw [not_nonempty_iff] at h
    have h1 := hprob.measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1; exact zero_ne_one h1
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, _, hcard, _, _, _⟩
  obtain ⟨ω⟩ := hne
  exact (hcard 0 ω).symm.trans_le (by simpa using Finset.card_le_univ (S 0 ω))

private lemma isUniformMinibatchSeq_entry_mem_Icc (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) (ω : Ω) (i j : Fin D) : P t ω i j ∈ Set.Icc 0 1 := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  rw [hPS t ω]; by_cases hij : i = j
  · subst hij; rw [minibatchDiagMatrix_apply_same]; split_ifs <;> simp
  · rw [minibatchDiagMatrix_apply_of_ne _ hij]; simp

theorem isUniformMinibatchSeq_entry_nonneg (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) (ω : Ω) (i j : Fin D) : 0 ≤ P t ω i j :=
  (isUniformMinibatchSeq_entry_mem_Icc hP t ω i j).1

theorem isUniformMinibatchSeq_entry_le_one (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) (ω : Ω) (i j : Fin D) : P t ω i j ≤ 1 :=
  (isUniformMinibatchSeq_entry_mem_Icc hP t ω i j).2

theorem isUniformMinibatchSeq_entry_norm_le_one (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) (ω : Ω) (i j : Fin D) : ‖P t ω i j‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (isUniformMinibatchSeq_entry_nonneg hP t ω i j)]
  exact isUniformMinibatchSeq_entry_le_one hP t ω i j

theorem isUniformMinibatchSeq_entry_eq_zero_of_ne (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) (ω : Ω) {i j : Fin D} (hij : i ≠ j) : P t ω i j = 0 := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  rw [hPS t ω, minibatchDiagMatrix_apply_of_ne _ hij]

theorem isUniformMinibatchSeq_measurable_entry (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) (i j : Fin D) : Measurable fun ω ↦ P t ω i j := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _, hS_meas, _⟩
  have hfun : (fun ω ↦ P t ω i j) = (fun A : Finset (Fin D) ↦ minibatchDiagMatrix A i j) ∘ S t :=
    funext fun ω ↦ congrFun (congrFun (hPS t ω) i) j
  rw [hfun]; exact (measurable_of_countable _).comp (hS_meas t)

theorem isUniformMinibatchSeq_measurable (hP : IsUniformMinibatchSeq B μ P) (t : ℕ) :
    Measurable (P t) :=
  Matrix.measurable_iff.mpr fun i j ↦ isUniformMinibatchSeq_measurable_entry hP t i j

theorem isUniformMinibatchSeq_entry_memLp_top (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) (i j : Fin D) : MemLp (fun ω ↦ P t ω i j) ⊤ μ :=
  memLp_top_of_bound (isUniformMinibatchSeq_measurable_entry hP t i j).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ isUniformMinibatchSeq_entry_norm_le_one hP t ω i j)

theorem isUniformMinibatchSeq_entry_integrable (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) (i j : Fin D) : Integrable (fun ω ↦ P t ω i j) μ := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  exact Integrable.of_bound (isUniformMinibatchSeq_measurable_entry hP t i j).aestronglyMeasurable
    1 (Eventually.of_forall fun ω ↦ isUniformMinibatchSeq_entry_norm_le_one hP t ω i j)

theorem isUniformMinibatchSeq_iIndepFun (hP : IsUniformMinibatchSeq B μ P) : iIndepFun P μ := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _, _, hS_indep, _⟩
  have hEq : P = fun t ω ↦ minibatchDiagMatrix (S t ω) := by
    ext t ω i j; exact congrFun (congrFun (hPS t ω) i) j
  rw [hEq]; exact hS_indep.comp (fun _ ↦ minibatchDiagMatrix)
    fun _ ↦ Matrix.measurable_iff.mpr fun _ _ ↦ measurable_of_countable _

theorem isUniformMinibatchSeq_indepFun (hP : IsUniformMinibatchSeq B μ P)
    {t s : ℕ} (hts : t ≠ s) : IndepFun (P t) (P s) μ :=
  (isUniformMinibatchSeq_iIndepFun hP).indepFun hts

end UniformMinibatchSeqProps

/-! ### Minibatch moment identities and Lemma A.1 (`lem:ave_lemma`) -/

private lemma map_uniformMinibatch_eq_uniformSubsetMeasure {D B : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (hμ : IsProbabilityMeasure μ) (hBD : B ≤ D)
    {S : Ω → Finset (Fin D)} (hcard : ∀ ω, (S ω).card = B) (hmeas : Measurable S)
    (hunif : ∀ A : Finset (Fin D), A.card = B → μ.real {ω | S ω = A} = (Nat.choose D B : ℝ)⁻¹) :
    Measure.map S μ = uniformSubsetMeasure (Fin D) B := by
  have : IsProbabilityMeasure (uniformSubsetMeasure (Fin D) B) :=
    isProbabilityMeasure_uniformSubsetMeasure (by simpa using hBD)
  refine Measure.ext_of_singleton fun A ↦ ?_
  have hmap_ne : Measure.map S μ {A} ≠ ⊤ := by
    rw [Measure.map_apply hmeas (measurableSet_singleton A)]; exact measure_ne_top _ _
  conv_lhs => rw [← ENNReal.ofReal_toReal hmap_ne]
  conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  rw [Measure.map_apply hmeas (measurableSet_singleton A), uniformSubsetMeasure_def]
  conv_rhs =>
    rw [show ({A} : Set (Finset (Fin D))) =
      (({A} : Finset (Finset (Fin D))) : Set (Finset (Fin D))) by simp,
      uniformOn_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Finset.card_powersetCard, Finset.card_fin]
  by_cases hA : A.card = B
  · have hinter : (Finset.univ : Finset (Fin D)).powersetCard B ∩ ({A} : Finset _) = {A} :=
      Finset.inter_eq_right.mpr
        (Finset.singleton_subset_iff.mpr (Finset.mem_powersetCard_univ.mpr hA))
    rw [hinter, Finset.card_singleton, Nat.cast_one, one_div]
    simpa [measureReal_def, Set.preimage] using hunif A hA
  · have hempty : S ⁻¹' {A} = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro rfl; exact hA (hcard ω)
    have hnotmem : A ∉ (Finset.univ : Finset (Fin D)).powersetCard B := by
      rw [Finset.mem_powersetCard_univ]; exact hA
    have hinter : (Finset.univ : Finset (Fin D)).powersetCard B ∩ ({A} : Finset _) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_right.mpr hnotmem)
    rw [hempty, measure_empty, ENNReal.toReal_zero, hinter, Finset.card_empty, Nat.cast_zero,
      zero_div]

private lemma integral_isUniformMinibatchSeq_eq {D B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ P) (t : ℕ) (f : Matrix (Fin D) (Fin D) ℝ → ℝ) :
    ∫ ω, f (P t ω) ∂μ = ∫ S, f (diagProjMatrix S) ∂(uniformSubsetMeasure (Fin D) B) := by
  have hprob := isUniformMinibatchSeq_isProbabilityMeasure hP
  have hBD := isUniformMinibatchSeq_le_dim hP
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, hcard, hmeas, _, hunif⟩
  have hfun : ∀ ω, f (P t ω) = f (diagProjMatrix (S t ω)) := fun ω ↦ by
    rw [hPS t ω, minibatchDiagMatrix_eq_diagProjMatrix]
  simp_rw [hfun]
  rw [← map_uniformMinibatch_eq_uniformSubsetMeasure hprob hBD (hcard t) (hmeas t) (hunif t),
    integral_map (hmeas t).aemeasurable (measurable_of_countable _).aestronglyMeasurable]

section MinibatchMomentsSection

variable {D B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {P : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}

/-- Entrywise first moment $\mathbb{E}[(\mathbf{P}_t)_{ij}] = \delta_{ij}\beta$. -/
theorem integral_minibatchDiagMatrix_entry (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) (i j : Fin D) : ∫ ω, P t ω i j ∂μ = if i = j then batchFraction B D else 0 := by
  rw [integral_isUniformMinibatchSeq_eq hP t (fun A ↦ A i j),
    integral_diagProjMatrix_entry_uniformSubsetMeasure
      (by simpa using isUniformMinibatchSeq_le_dim hP) i j, Fintype.card_fin, batchFraction_def]

/-- Diagonal-pair second moment $\mathbb{E}[(\mathbf{P}_t)_{ii}(\mathbf{P}_t)_{jj}]$. -/
theorem integral_minibatchDiagMatrix_pair_diag_entry (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) (i j : Fin D) :
    ∫ ω, P t ω i i * P t ω j j ∂μ =
      if i = j then batchFraction B D else batchFraction B D * pairBatchFraction B D := by
  rw [integral_isUniformMinibatchSeq_eq hP t (fun A ↦ A i i * A j j),
    integral_diagProjMatrix_pair_uniformSubsetMeasure
      (by simpa using isUniformMinibatchSeq_le_dim hP) i j,
    Fintype.card_fin, batchFraction_def, pairBatchFraction_def]

/-- Lemma A.1 (part 1): $\mathbb{E}[\mathbf{P}_t] = \beta \mathbf{I}$. -/
theorem integral_minibatchDiagMatrix (hP : IsUniformMinibatchSeq B μ P) (t : ℕ) :
    (Matrix.of fun i j ↦ ∫ ω, P t ω i j ∂μ) =
      batchFraction B D • (1 : Matrix (Fin D) (Fin D) ℝ) := by
  have hfun : ∀ i j, (∫ ω, P t ω i j ∂μ) =
      ∫ S, diagProjMatrix S i j ∂(uniformSubsetMeasure (Fin D) B) := fun i j ↦
    integral_isUniformMinibatchSeq_eq hP t (fun A ↦ A i j)
  simp_rw [hfun]
  rw [integral_diagProjMatrix_uniformSubsetMeasure
      (by simpa using isUniformMinibatchSeq_le_dim hP), Fintype.card_fin, batchFraction_def]

theorem integrable_minibatchDiagMatrix_mul_entry (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) {M : Ω → Matrix (Fin D) (Fin D) ℝ}
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) (i j : Fin D) :
    Integrable (fun ω ↦ (P t ω * M ω) i j) μ := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  have hfun : ∀ ω, (P t ω * M ω) i j = P t ω i i * M ω i j := fun ω ↦ by
    rw [hPS t ω, minibatchDiagMatrix_mul_apply]
  simp_rw [hfun]
  exact (hM i j).bdd_mul (isUniformMinibatchSeq_measurable_entry hP t i i).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ isUniformMinibatchSeq_entry_norm_le_one hP t ω i i)

theorem integrable_minibatchDiagMatrix_mul_mul_entry (hP : IsUniformMinibatchSeq B μ P)
    (t s : ℕ) {M : Ω → Matrix (Fin D) (Fin D) ℝ}
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) (i j : Fin D) :
    Integrable (fun ω ↦ (P t ω * M ω * P s ω) i j) μ := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  have hfun : ∀ ω, (P t ω * M ω * P s ω) i j = (P t ω i i * P s ω j j) * M ω i j := fun ω ↦ by
    rw [hPS t ω, hPS s ω, minibatchDiagMatrix_mul_mul_apply]; ring
  simp_rw [hfun]
  refine (hM i j).bdd_mul (c := 1)
    ((isUniformMinibatchSeq_measurable_entry hP t i i).mul
      (isUniformMinibatchSeq_measurable_entry hP s j j)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul]
  simpa using mul_le_mul (isUniformMinibatchSeq_entry_norm_le_one hP t ω i i)
    (isUniformMinibatchSeq_entry_norm_le_one hP s ω j j) (norm_nonneg _) zero_le_one

theorem integrable_minibatchDiagMatrix_mulVec_entry (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) {z : Ω → Fin D → ℝ} (hz : ∀ i, Integrable (fun ω ↦ z ω i) μ) (i : Fin D) :
    Integrable (fun ω ↦ (P t ω *ᵥ z ω) i) μ := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  have hfun : ∀ ω, (P t ω *ᵥ z ω) i = P t ω i i * z ω i := fun ω ↦ by
    rw [hPS t ω, minibatchDiagMatrix_mulVec_apply]
  simp_rw [hfun]
  exact (hz i).bdd_mul (isUniformMinibatchSeq_measurable_entry hP t i i).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ isUniformMinibatchSeq_entry_norm_le_one hP t ω i i)

theorem integral_minibatchDiagMatrix_mul_of_indep (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) {M : Ω → Matrix (Fin D) (Fin D) ℝ}
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ M ω i j) μ)
    (hInd : IndepFun (P t) M μ) (i j : Fin D) :
    ∫ ω, (P t ω * M ω) i j ∂μ = batchFraction B D * ∫ ω, M ω i j ∂μ := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  have hfun : ∀ ω, (P t ω * M ω) i j = P t ω i i * M ω i j := fun ω ↦ by
    rw [hPS t ω, minibatchDiagMatrix_mul_apply]
  simp_rw [hfun]
  have hInd' : IndepFun (fun ω ↦ P t ω i i) (fun ω ↦ M ω i j) μ :=
    hInd.comp (Matrix.measurable_apply (i := i) (j := i))
      (Matrix.measurable_apply (i := i) (j := j))
  rw [hInd'.integral_fun_mul_eq_mul_integral
    (isUniformMinibatchSeq_measurable_entry hP t i i).aestronglyMeasurable (hM_meas i j)]
  simp [integral_minibatchDiagMatrix_entry hP t i i]

theorem integral_minibatchDiagMatrix_mulVec_of_indep (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) {z : Ω → Fin D → ℝ} (hz_meas : ∀ i, AEStronglyMeasurable (fun ω ↦ z ω i) μ)
    (hInd : IndepFun (P t) z μ) (i : Fin D) :
    ∫ ω, (P t ω *ᵥ z ω) i ∂μ = batchFraction B D * ∫ ω, z ω i ∂μ := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  have hfun : ∀ ω, (P t ω *ᵥ z ω) i = P t ω i i * z ω i := fun ω ↦ by
    rw [hPS t ω, minibatchDiagMatrix_mulVec_apply]
  simp_rw [hfun]
  have hInd' : IndepFun (fun ω ↦ P t ω i i) (fun ω ↦ z ω i) μ :=
    hInd.comp (Matrix.measurable_apply (i := i) (j := i)) (measurable_pi_apply i)
  rw [hInd'.integral_fun_mul_eq_mul_integral
    (isUniformMinibatchSeq_measurable_entry hP t i i).aestronglyMeasurable (hz_meas i)]
  simp [integral_minibatchDiagMatrix_entry hP t i i]

theorem integral_minibatchDiagMatrix_mul_const (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) (M : Matrix (Fin D) (Fin D) ℝ) (i j : Fin D) :
    ∫ ω, (P t ω * M) i j ∂μ = batchFraction B D * M i j := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  simpa using integral_minibatchDiagMatrix_mul_of_indep hP t (M := fun _ ↦ M)
    (fun _ _ ↦ aestronglyMeasurable_const) (indepFun_const_right (P t) M) i j

theorem integral_const_mul_minibatchDiagMatrix (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) (M : Matrix (Fin D) (Fin D) ℝ) (i j : Fin D) :
    ∫ ω, (M * P t ω) i j ∂μ = M i j * batchFraction B D := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  have hfun : ∀ ω, (M * P t ω) i j = M i j * P t ω j j := fun ω ↦ by
    rw [hPS t ω, mul_minibatchDiagMatrix_apply]
  simp_rw [hfun]
  rw [integral_const_mul, integral_minibatchDiagMatrix_entry hP t j j]; simp

theorem integral_minibatchDiagMatrix_mulVec_const (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) (z : Fin D → ℝ) (i : Fin D) :
    ∫ ω, (P t ω *ᵥ z) i ∂μ = batchFraction B D * z i := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  simpa using integral_minibatchDiagMatrix_mulVec_of_indep hP t (z := fun _ ↦ z)
    (fun _ ↦ aestronglyMeasurable_const) (indepFun_const_right (P t) z) i

/-- Lemma A.1 (part 2, entrywise random-matrix form). -/
theorem integral_minibatchDiagMatrix_mul_ne_entry_of_indep (hP : IsUniformMinibatchSeq B μ P)
    {t s : ℕ} (hts : t ≠ s) {M : Ω → Matrix (Fin D) (Fin D) ℝ}
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ M ω i j) μ)
    (hInd : IndepFun (fun ω ↦ (P t ω, P s ω)) M μ) (i j : Fin D) :
    ∫ ω, (P t ω * M ω * P s ω) i j ∂μ = (batchFraction B D) ^ 2 * ∫ ω, M ω i j ∂μ := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  have hfun : ∀ ω, (P t ω * M ω * P s ω) i j = (P t ω i i * P s ω j j) * M ω i j := fun ω ↦ by
    rw [hPS t ω, hPS s ω, minibatchDiagMatrix_mul_mul_apply]; ring
  simp_rw [hfun]
  have hmeas_prod :
      Measurable (fun p : Matrix (Fin D) (Fin D) ℝ × Matrix (Fin D) (Fin D) ℝ ↦
        p.1 i i * p.2 j j) :=
    (Matrix.measurable_apply.comp measurable_fst).mul (Matrix.measurable_apply.comp measurable_snd)
  have hInd_prod : IndepFun (fun ω ↦ P t ω i i * P s ω j j) (fun ω ↦ M ω i j) μ :=
    hInd.comp hmeas_prod (Matrix.measurable_apply (i := i) (j := j))
  have hInd_ts : IndepFun (fun ω ↦ P t ω i i) (fun ω ↦ P s ω j j) μ :=
    (isUniformMinibatchSeq_indepFun hP hts).comp
      (Matrix.measurable_apply (i := i) (j := i)) (Matrix.measurable_apply (i := j) (j := j))
  rw [hInd_prod.integral_fun_mul_eq_mul_integral
      ((isUniformMinibatchSeq_measurable_entry hP t i i).mul
        (isUniformMinibatchSeq_measurable_entry hP s j j)).aestronglyMeasurable (hM_meas i j),
    hInd_ts.integral_fun_mul_eq_mul_integral
      (isUniformMinibatchSeq_measurable_entry hP t i i).aestronglyMeasurable
      (isUniformMinibatchSeq_measurable_entry hP s j j).aestronglyMeasurable]
  simp [integral_minibatchDiagMatrix_entry hP, sq]

/-- Lemma A.1 (part 2, matrix random-matrix form):
$\mathbb{E}[\mathbf{P}_t \mathbf{M} \mathbf{P}_s] =
  \beta^2 \mathbb{E}[\mathbf{M}]$ for $t \ne s$. -/
theorem integral_minibatchDiagMatrix_mul_ne_of_indep (hP : IsUniformMinibatchSeq B μ P)
    {t s : ℕ} (hts : t ≠ s) {M : Ω → Matrix (Fin D) (Fin D) ℝ}
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ M ω i j) μ)
    (hInd : IndepFun (fun ω ↦ (P t ω, P s ω)) M μ) :
    (Matrix.of fun i j ↦ ∫ ω, (P t ω * M ω * P s ω) i j ∂μ) =
      (batchFraction B D) ^ 2 • Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ := by
  ext i j; simp [integral_minibatchDiagMatrix_mul_ne_entry_of_indep hP hts hM_meas hInd]

/-- Lemma A.1 (part 2, entrywise deterministic form). -/
theorem integral_minibatchDiagMatrix_mul_ne_entry (hP : IsUniformMinibatchSeq B μ P)
    {t s : ℕ} (hts : t ≠ s) (M : Matrix (Fin D) (Fin D) ℝ) (i j : Fin D) :
    ∫ ω, (P t ω * M * P s ω) i j ∂μ = (batchFraction B D) ^ 2 * M i j := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  simpa using integral_minibatchDiagMatrix_mul_ne_entry_of_indep hP hts (M := fun _ ↦ M)
    (fun _ _ ↦ aestronglyMeasurable_const)
    (indepFun_const_right (fun ω ↦ (P t ω, P s ω)) M) i j

/-- Lemma A.1 (part 2, matrix deterministic form):
$\mathbb{E}[\mathbf{P}_t \mathbf{M} \mathbf{P}_s] = \beta^2 \mathbf{M}$ for $t \ne s$. -/
theorem integral_minibatchDiagMatrix_mul_ne (hP : IsUniformMinibatchSeq B μ P)
    {t s : ℕ} (hts : t ≠ s) (M : Matrix (Fin D) (Fin D) ℝ) :
    (Matrix.of fun i j ↦ ∫ ω, (P t ω * M * P s ω) i j ∂μ) = (batchFraction B D) ^ 2 • M := by
  ext i j; simp [integral_minibatchDiagMatrix_mul_ne_entry hP hts]

/-- Lemma A.1 (part 2, sequence-independence form). -/
theorem integral_minibatchDiagMatrix_mul_ne_of_indep_seq (hP : IsUniformMinibatchSeq B μ P)
    {t s : ℕ} (hts : t ≠ s) {M : Ω → Matrix (Fin D) (Fin D) ℝ}
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ M ω i j) μ)
    (hInd : IndepFun (fun ω r ↦ P r ω) M μ) :
    (Matrix.of fun i j ↦ ∫ ω, (P t ω * M ω * P s ω) i j ∂μ) =
      (batchFraction B D) ^ 2 • Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ :=
  integral_minibatchDiagMatrix_mul_ne_of_indep hP hts hM_meas
    (hInd.comp ((measurable_pi_apply t).prodMk (measurable_pi_apply s)) measurable_id)

/-- Lemma A.1 (part 3, entrywise random-matrix form). -/
theorem integral_minibatchDiagMatrix_mul_self_entry_of_indep (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) {M : Ω → Matrix (Fin D) (Fin D) ℝ}
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ M ω i j) μ)
    (hInd : IndepFun (P t) M μ) (i j : Fin D) :
    ∫ ω, (P t ω * M ω * P t ω) i j ∂μ =
      (batchFraction B D * pairBatchFraction B D) * (∫ ω, M ω i j ∂μ) +
        (batchFraction B D * (1 - pairBatchFraction B D)) *
          diagPart (Matrix.of fun a b ↦ ∫ ω, M ω a b ∂μ) i j := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  have hfun : ∀ ω, (P t ω * M ω * P t ω) i j = (P t ω i i * P t ω j j) * M ω i j := fun ω ↦ by
    rw [hPS t ω, minibatchDiagMatrix_mul_mul_apply]; ring
  simp_rw [hfun]
  have hmeas_diag : Measurable (fun A : Matrix (Fin D) (Fin D) ℝ ↦ A i i * A j j) :=
    (Matrix.measurable_apply (i := i) (j := i)).mul (Matrix.measurable_apply (i := j) (j := j))
  have hInd_diag : IndepFun (fun ω ↦ P t ω i i * P t ω j j) (fun ω ↦ M ω i j) μ :=
    hInd.comp hmeas_diag (Matrix.measurable_apply (i := i) (j := j))
  rw [hInd_diag.integral_fun_mul_eq_mul_integral
      ((isUniformMinibatchSeq_measurable_entry hP t i i).mul
        (isUniformMinibatchSeq_measurable_entry hP t j j)).aestronglyMeasurable (hM_meas i j),
    integral_minibatchDiagMatrix_pair_diag_entry hP t i j]
  by_cases hij : i = j
  · subst hij; simp [diagPart_apply_same]; ring
  · simp [hij, diagPart_apply_of_ne]

/-- Lemma A.1 (part 3, matrix random-matrix form):
$\mathbb{E}[\mathbf{P}_t \mathbf{M} \mathbf{P}_t] =
\beta\tilde{\beta}\mathbb{E}[\mathbf{M}] +
\beta(1-\tilde{\beta})\mathrm{diag}(\mathbb{E}[\mathbf{M}])$. -/
theorem integral_minibatchDiagMatrix_mul_self_of_indep (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) {M : Ω → Matrix (Fin D) (Fin D) ℝ}
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ M ω i j) μ)
    (hInd : IndepFun (P t) M μ) :
    (Matrix.of fun i j ↦ ∫ ω, (P t ω * M ω * P t ω) i j ∂μ) =
      (batchFraction B D * pairBatchFraction B D) • (Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ) +
        (batchFraction B D * (1 - pairBatchFraction B D)) •
          diagPart (Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ) := by
  ext i j; simp [integral_minibatchDiagMatrix_mul_self_entry_of_indep hP t hM_meas hInd]

/-- Lemma A.1 (part 3, entrywise deterministic form). -/
theorem integral_minibatchDiagMatrix_mul_self_entry (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) (M : Matrix (Fin D) (Fin D) ℝ) (i j : Fin D) :
    ∫ ω, (P t ω * M * P t ω) i j ∂μ =
      (batchFraction B D * pairBatchFraction B D) * M i j +
        (batchFraction B D * (1 - pairBatchFraction B D)) * diagPart M i j := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  have h := integral_minibatchDiagMatrix_mul_self_entry_of_indep hP t (M := fun _ ↦ M)
    (fun _ _ ↦ aestronglyMeasurable_const) (indepFun_const_right (P t) M) i j
  have hof : (Matrix.of fun a b ↦ M a b) = M := by ext a b; rfl
  simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_mul] at h
  rwa [hof] at h

/-- Lemma A.1 (part 3, matrix deterministic form):
$\mathbb{E}[\mathbf{P}_t \mathbf{M} \mathbf{P}_t] =
\beta\tilde{\beta}\mathbf{M} + \beta(1-\tilde{\beta})\mathrm{diag}(\mathbf{M})$. -/
theorem integral_minibatchDiagMatrix_mul_self (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) (M : Matrix (Fin D) (Fin D) ℝ) :
    (Matrix.of fun i j ↦ ∫ ω, (P t ω * M * P t ω) i j ∂μ) =
      (batchFraction B D * pairBatchFraction B D) • M +
        (batchFraction B D * (1 - pairBatchFraction B D)) • diagPart M := by
  have hfun : ∀ i j, (∫ ω, (P t ω * M * P t ω) i j ∂μ) =
      ∫ S, (diagProjMatrix S * M * diagProjMatrix S) i j ∂(uniformSubsetMeasure (Fin D) B) :=
    fun i j ↦ integral_isUniformMinibatchSeq_eq hP t (fun A ↦ (A * M * A) i j)
  simp_rw [hfun]
  rw [integral_diagProjMatrix_mul_self_uniformSubsetMeasure
      (by simpa using isUniformMinibatchSeq_le_dim hP) M,
    Fintype.card_fin, batchFraction_def, pairBatchFraction_def, diagPart_def]
  congr 1; ext i j; simp only [Matrix.smul_apply, smul_eq_mul]; ring

/-- Lemma A.1 (part 3, sequence-independence form). -/
theorem integral_minibatchDiagMatrix_mul_self_of_indep_seq (hP : IsUniformMinibatchSeq B μ P)
    (t : ℕ) {M : Ω → Matrix (Fin D) (Fin D) ℝ}
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ M ω i j) μ)
    (hInd : IndepFun (fun ω r ↦ P r ω) M μ) :
    (Matrix.of fun i j ↦ ∫ ω, (P t ω * M ω * P t ω) i j ∂μ) =
      (batchFraction B D * pairBatchFraction B D) • (Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ) +
        (batchFraction B D * (1 - pairBatchFraction B D)) •
          diagPart (Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ) :=
  integral_minibatchDiagMatrix_mul_self_of_indep hP t hM_meas
    (hInd.comp (measurable_pi_apply t) measurable_id)

end MinibatchMomentsSection

/-- One-dimensional ($D = 1$) specialization of Lemma A.1 (part 3). -/
theorem integral_minibatchDiagMatrix_mul_self_dim_one {B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : ℕ → Ω → Matrix (Fin 1) (Fin 1) ℝ}
    (hP : IsUniformMinibatchSeq B μ P) (t : ℕ) (M : Matrix (Fin 1) (Fin 1) ℝ) :
    (Matrix.of fun i j ↦ ∫ ω, (P t ω * M * P t ω) i j ∂μ) = batchFraction B 1 • M := by
  have hdiag : diagPart M = M := by
    ext i j; have hij : i = j := Subsingleton.elim i j; subst hij; simp [diagPart_apply_same]
  rw [integral_minibatchDiagMatrix_mul_self hP t M, hdiag, ← add_smul]; congr 1; ring

/-! ### Section 2.1 linearized SGD residual closure, Eq. (6), and deterministic EOS -/

/-- Parameter-space minibatch SGD closes in function space onto `linearSgdResidualSeq`
(Section 2.1, Eq. (5)). -/
theorem linearSgdParamSeq_residual_closure {D P : ℕ} (η : ℝ) (B : ℕ)
    (f₀ yTr : Fin D → ℝ) (J : Matrix (Fin D) (Fin P) ℝ) (θ₀ : Fin P → ℝ)
    {Ω : Type*} (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (θInit : Fin P → ℝ)
    (t : ℕ) (ω : Ω) :
    linearizedModel f₀ J θ₀ (linearSgdParamSeq η B f₀ yTr J θ₀ Pseq θInit t ω) - yTr =
      linearSgdResidualSeq η B J Pseq (linearizedModel f₀ J θ₀ θInit - yTr) t ω := by
  induction t with
  | zero => rw [linearSgdParamSeq_zero, linearSgdResidualSeq_zero]
  | succ t ih =>
    rw [linearSgdParamSeq_succ, linearSgdResidualSeq_succ, ← ih]
    simp only [linearizedModel_apply]
    rw [sub_right_comm _ _ θ₀, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    abel

private noncomputable def detResidualSeq {D P : ℕ} (η : ℝ) (B : ℕ)
    (J : Matrix (Fin D) (Fin P) ℝ) (z₀ : Fin D → ℝ) :
    (t : ℕ) → (Fin t → Finset (Fin D)) → (Fin D → ℝ)
  | 0, _ => z₀
  | t + 1, seq =>
      let zt := detResidualSeq η B J z₀ t (fun k : Fin t ↦ seq k.castSucc)
      zt - (η / (B : ℝ)) • ((J * Jᵀ * minibatchDiagMatrix (seq (Fin.last t))) *ᵥ zt)

private lemma linearSgdResidualSeq_eq_detResidualSeq {D P B : ℕ} (η : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) {Ω : Type*}
    (Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ) (z₀ : Fin D → ℝ)
    (S : ℕ → Ω → Finset (Fin D)) (hPS : ∀ t ω, Pseq t ω = minibatchDiagMatrix (S t ω))
    (t : ℕ) (ω : Ω) :
    linearSgdResidualSeq η B J Pseq z₀ t ω =
      detResidualSeq η B J z₀ t (fun k : Fin t ↦ S k ω) := by
  induction t with
  | zero => rw [linearSgdResidualSeq_zero, detResidualSeq]
  | succ t ih =>
    rw [linearSgdResidualSeq_succ, detResidualSeq]
    have hpref : (fun k : Fin t ↦ S (k.castSucc : ℕ) ω) = fun k : Fin t ↦ S k ω := rfl
    have hlast : S (Fin.last t : ℕ) ω = S t ω := rfl
    rw [hpref, hlast, ← ih, ← hPS t ω]

theorem linearSgdResidualSeq_measurable {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (η : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    (z₀ : Fin D → ℝ) (t : ℕ) : Measurable (linearSgdResidualSeq η B J Pseq z₀ t) := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _, hS_meas, _⟩
  have hEq : linearSgdResidualSeq η B J Pseq z₀ t =
      (detResidualSeq η B J z₀ t) ∘ fun ω (k : Fin t) ↦ S k ω := by
    ext ω i; exact congrFun (linearSgdResidualSeq_eq_detResidualSeq η J Pseq z₀ S hPS t ω) i
  rw [hEq]; exact (measurable_of_countable _).comp (measurable_pi_iff.mpr fun k ↦ hS_meas k.1)

theorem linearSgdResidualSeq_integrable_entry {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (η : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    (z₀ : Fin D → ℝ) (t : ℕ) (i : Fin D) :
    Integrable (fun ω ↦ linearSgdResidualSeq η B J Pseq z₀ t ω i) μ := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _⟩
  refine Integrable.of_bound
    (linearSgdResidualSeq_measurable hP η J z₀ t).eval.aestronglyMeasurable
    (∑ seq : Fin t → Finset (Fin D), ‖detResidualSeq η B J z₀ t seq i‖)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [linearSgdResidualSeq_eq_detResidualSeq η J Pseq z₀ S hPS t ω]
  exact Finset.single_le_sum (f := fun seq ↦ ‖detResidualSeq η B J z₀ t seq i‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)

theorem linearSgdResidualSeq_indepFun_next {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (η : ℝ) (J : Matrix (Fin D) (Fin P) ℝ)
    (z₀ : Fin D → ℝ) (t : ℕ) :
    IndepFun (Pseq t) (linearSgdResidualSeq η B J Pseq z₀ t) μ := by
  rcases (isUniformMinibatchSeq_iff _ _ _).mp hP with ⟨S, hPS, _, hS_meas, hS_indep, _⟩
  have hind := hS_indep.indepFun_finset {t} (Finset.range t) (by simp) hS_meas
  let φ : (↥({t} : Finset ℕ) → Finset (Fin D)) → Matrix (Fin D) (Fin D) ℝ :=
    fun g ↦ minibatchDiagMatrix (g ⟨t, Finset.mem_singleton_self t⟩)
  let ψ : (↥(Finset.range t) → Finset (Fin D)) → (Fin D → ℝ) :=
    fun g ↦ detResidualSeq η B J z₀ t fun k : Fin t ↦ g ⟨k.1, Finset.mem_range.mpr k.2⟩
  have hcomp := hind.comp (measurable_of_countable φ) (measurable_of_countable ψ)
  have hleft : (φ ∘ fun ω (k : ↥({t} : Finset ℕ)) ↦ S k.1 ω) = Pseq t := by
    ext ω i j; exact congrFun (congrFun (hPS t ω).symm i) j
  have hright : (ψ ∘ fun ω (k : ↥(Finset.range t)) ↦ S k.1 ω) =
      linearSgdResidualSeq η B J Pseq z₀ t := by
    ext ω i; exact congrFun (linearSgdResidualSeq_eq_detResidualSeq η J Pseq z₀ S hPS t ω).symm i
  rwa [hleft, hright] at hcomp

/-- General one-step first-moment identity when `z` is independent of `Pseq t`. -/
theorem integral_linearSgdResidualSeq_step_of_indep {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) (η : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) {z : Ω → Fin D → ℝ}
    (hz_int : ∀ j, Integrable (fun ω ↦ z ω j) μ) (t : ℕ) (hInd : IndepFun (Pseq t) z μ)
    (i : Fin D) :
    ∫ ω, (z ω - (η / (B : ℝ)) • ((J * Jᵀ * Pseq t ω) *ᵥ z ω)) i ∂μ =
      ((1 - η • empiricalNTK J) *ᵥ (fun j ↦ ∫ ω, z ω j ∂μ)) i := by
  have hint_P : ∀ j, Integrable (fun ω ↦ (Pseq t ω *ᵥ z ω) j) μ :=
    fun j ↦ integrable_minibatchDiagMatrix_mulVec_entry hP t hz_int j
  have hint_sum :
      Integrable (fun ω ↦ (η / (B : ℝ)) * ∑ j : Fin D, (J * Jᵀ) i j * (Pseq t ω *ᵥ z ω) j) μ :=
    (integrable_finsetSum _ fun j _ ↦ (hint_P j).const_mul _).const_mul _
  have hpoint :
      (fun ω ↦ (z ω - (η / (B : ℝ)) • ((J * Jᵀ * Pseq t ω) *ᵥ z ω)) i) =
        fun ω ↦ z ω i - (η / (B : ℝ)) * ∑ j : Fin D, (J * Jᵀ) i j * (Pseq t ω *ᵥ z ω) j := by
    ext ω; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Matrix.mulVec_mulVec (z ω) (J * Jᵀ) (Pseq t ω)]; rfl
  rw [hpoint, integral_sub (hz_int i) hint_sum, integral_const_mul,
    integral_finsetSum _ fun j _ ↦ (hint_P j).const_mul _]
  have hterm : ∀ j : Fin D,
      ∫ ω, (J * Jᵀ) i j * (Pseq t ω *ᵥ z ω) j ∂μ =
        (J * Jᵀ) i j * (batchFraction B D * ∫ ω, z ω j ∂μ) := fun j ↦ by
    rw [integral_const_mul, integral_minibatchDiagMatrix_mulVec_of_indep hP t
      (fun k ↦ (hz_int k).aestronglyMeasurable) hInd j]
  simp_rw [hterm]
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoeff : (η / (B : ℝ)) * batchFraction B D = η * (1 / (D : ℝ)) := by
    rw [batchFraction_def]; field_simp [hBne]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul]
  have hmul : (empiricalNTK J *ᵥ fun j ↦ ∫ ω, z ω j ∂μ) i =
      ∑ j : Fin D, ((1 / (D : ℝ)) * (J * Jᵀ) i j) * ∫ ω, z ω j ∂μ := by
    simp [Matrix.mulVec, dotProduct, empiricalNTK_apply]
  rw [hmul, Finset.mul_sum, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc (η / (B : ℝ)) * ((J * Jᵀ) i j * (batchFraction B D * ∫ ω, z ω j ∂μ))
      = ((η / (B : ℝ)) * batchFraction B D) * ((J * Jᵀ) i j * ∫ ω, z ω j ∂μ) := by ring
    _ = η * (((1 / (D : ℝ)) * (J * Jᵀ) i j) * ∫ ω, z ω j ∂μ) := by rw [hcoeff]; ring

theorem integral_linearSgdResidualSeq_one {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) (η : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (z₀ : Fin D → ℝ) (i : Fin D) :
    ∫ ω, linearSgdResidualSeq η B J Pseq z₀ 1 ω i ∂μ = ((1 - η • empiricalNTK J) *ᵥ z₀) i := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  simpa [linearSgdResidualSeq_succ, linearSgdResidualSeq_zero] using
    integral_linearSgdResidualSeq_step_of_indep hP hB η J (z := fun _ ↦ z₀)
      (fun j ↦ integrable_const (z₀ j)) 0 (indepFun_const_right (Pseq 0) z₀) i

/-- Eq. (6):
$\mathbb{E}[\mathbf{z}_t] = (\mathbf{I} - \eta\hat{\boldsymbol{\Theta}})^t \mathbf{z}_0$. -/
theorem integral_linearSgdResidualSeq {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) (η : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (z₀ : Fin D → ℝ) (t : ℕ) :
    (fun i ↦ ∫ ω, linearSgdResidualSeq η B J Pseq z₀ t ω i ∂μ) =
      (1 - η • empiricalNTK J) ^ t *ᵥ z₀ := by
  have : IsProbabilityMeasure μ := isUniformMinibatchSeq_isProbabilityMeasure hP
  induction t with
  | zero => ext i; simp [linearSgdResidualSeq_zero]
  | succ t ih =>
    ext i; simp_rw [linearSgdResidualSeq_succ]
    rw [integral_linearSgdResidualSeq_step_of_indep hP hB η J
      (linearSgdResidualSeq_integrable_entry hP η J z₀ t)
      t (linearSgdResidualSeq_indepFun_next hP η J z₀ t) i, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Eq. (6) (`\label{eq:z_ave_quad}`, difference form):
$\mathbb{E}[\mathbf{z}_{t+1}] - \mathbb{E}[\mathbf{z}_t] =
-\eta\hat{\boldsymbol{\Theta}}\mathbb{E}[\mathbf{z}_t]$. -/
theorem integral_linearSgdResidualSeq_succ_sub {D P B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) (η : ℝ)
    (J : Matrix (Fin D) (Fin P) ℝ) (z₀ : Fin D → ℝ) (t : ℕ) :
    (fun i ↦ ∫ ω, linearSgdResidualSeq η B J Pseq z₀ (t + 1) ω i ∂μ) -
        (fun i ↦ ∫ ω, linearSgdResidualSeq η B J Pseq z₀ t ω i ∂μ) =
      -(η • empiricalNTK J) *ᵥ (fun i ↦ ∫ ω, linearSgdResidualSeq η B J Pseq z₀ t ω i ∂μ) := by
  rw [integral_linearSgdResidualSeq hP hB η J z₀ (t + 1),
    integral_linearSgdResidualSeq hP hB η J z₀ t, pow_succ', ← Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec]
  abel

/-- Deterministic Edge of Stability criterion (`sgd_eos.tex:454-456`):
$(\mathbf{I} - \eta\boldsymbol{\Theta})^t \mathbf{z}_0 \to \mathbf{0}$ for all $\mathbf{z}_0$
if and only if $\eta \max\lambda[\boldsymbol{\Theta}] < 2$. -/
theorem deterministicEOS_iff {D : ℕ} {η : ℝ} {Θ : Matrix (Fin D) (Fin D) ℝ}
    (hΘ : Θ.PosDef) (hη : 0 < η) :
    (∀ z₀ : Fin D → ℝ, Tendsto (fun t ↦ (1 - η • Θ) ^ t *ᵥ z₀) atTop (𝓝 0)) ↔
      η * maxEigenvalue Θ < 2 := by
  have heig_pow : ∀ (v : Fin D → ℝ) (μ : ℝ) (hv : Θ *ᵥ v = μ • v) (t : ℕ),
      (1 - η • Θ) ^ t *ᵥ v = (1 - η * μ) ^ t • v := by
    intro v μ hv t; induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv, smul_smul,
        show v - (η * μ) • v = (1 - η * μ) • v by rw [sub_smul, one_smul],
        smul_smul, ← pow_succ]
  by_cases hD : Nonempty (Fin D)
  · constructor
    · intro htend
      obtain ⟨u, hu_unit, hu_eig⟩ := Matrix.exists_unit_eigenvector_realMaxEigenvalue hΘ.1
      rw [maxEigenvalue_eq_realMaxEigenvalue]
      have hu_ne : u ≠ 0 := by rintro rfl; simp at hu_unit
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hu_ne
      have hcoord : Tendsto (fun t : ℕ ↦ (1 - η * Θ.realMaxEigenvalue) ^ t * u i) atTop (𝓝 0) := by
        simpa [heig_pow u Θ.realMaxEigenvalue hu_eig] using (tendsto_pi_nhds.mp (htend u)) i
      have hpow0 : Tendsto (fun t : ℕ ↦ (1 - η * Θ.realMaxEigenvalue) ^ t) atTop (𝓝 0) := by
        simpa [mul_assoc, mul_inv_cancel₀ hi] using hcoord.mul_const (u i)⁻¹
      by_contra hge; push Not at hge
      have h_abs : 1 ≤ |1 - η * Θ.realMaxEigenvalue| := by
        rw [abs_of_nonpos (by linarith)]; linarith
      have hpow_ge : ∀ t : ℕ, 1 ≤ |(1 - η * Θ.realMaxEigenvalue) ^ t| := fun t ↦ by
        rw [abs_pow]; exact one_le_pow₀ h_abs
      have hle := le_of_tendsto_of_tendsto tendsto_const_nhds hpow0.abs
        (Eventually.of_forall hpow_ge)
      norm_num at hle
    · intro hmax z₀
      let x : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 z₀
      have hz₀ : z₀ = ∑ j : Fin D, ⟪hΘ.1.eigenvectorBasis j, x⟫_ℝ •
          ⇑(hΘ.1.eigenvectorBasis j) := by
        have hrepr := (hΘ.1.eigenvectorBasis.sum_repr' x).symm
        ext i; simpa [x] using congrArg (fun y : EuclideanSpace ℝ (Fin D) ↦ y i) hrepr
      have hexp : ∀ t : ℕ, (1 - η • Θ) ^ t *ᵥ z₀ =
          ∑ j : Fin D, (⟪hΘ.1.eigenvectorBasis j, x⟫_ℝ *
            (1 - η * hΘ.1.eigenvalues j) ^ t) • ⇑(hΘ.1.eigenvectorBasis j) := by
        intro t; conv_lhs => rw [hz₀]; rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mulVec_smul, heig_pow _ _ (hΘ.1.mulVec_eigenvectorBasis j) t, smul_smul]
      simp_rw [hexp]; rw [show (0 : Fin D → ℝ) = ∑ _j : Fin D, (0 : Fin D → ℝ) by simp]
      refine tendsto_finsetSum _ fun j _ ↦ ?_
      have hj_pos : 0 < hΘ.1.eigenvalues j := hΘ.eigenvalues_pos j
      have hj_le : hΘ.1.eigenvalues j ≤ maxEigenvalue Θ := by
        rw [maxEigenvalue_eq_realMaxEigenvalue]; exact Matrix.eigenvalue_le_realMaxEigenvalue hΘ.1 j
      have hprod_pos : 0 < η * hΘ.1.eigenvalues j := mul_pos hη hj_pos
      have hprod_lt2 : η * hΘ.1.eigenvalues j < 2 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hj_le hη.le) hmax
      have habs : |1 - η * hΘ.1.eigenvalues j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      simpa using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).const_mul
        ⟪hΘ.1.eigenvectorBasis j, x⟫_ℝ).smul_const (⇑(hΘ.1.eigenvectorBasis j))
  · have : IsEmpty (Fin D) := not_nonempty_iff.mp hD
    rw [maxEigenvalue_eq_realMaxEigenvalue, Matrix.realMaxEigenvalue_of_isEmpty]
    simp only [mul_zero, Nat.ofNat_pos, iff_true]
    intro z₀
    rw [show (fun t ↦ (1 - η • Θ) ^ t *ᵥ z₀) = fun _ ↦ 0 from
      funext fun _ ↦ Subsingleton.elim _ _]
    exact tendsto_const_nhds

/-- Combined Section 2.1 conclusion: $\mathbb{E}[\mathbf{z}_t] \to \mathbf{0}$ for all
$\mathbf{z}_0$ if and only if $\eta \max\lambda[\hat{\boldsymbol{\Theta}}] < 2$. -/
theorem linearSgdResidualSeq_expectation_tendsto_zero_iff {D P B : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {Pseq : ℕ → Ω → Matrix (Fin D) (Fin D) ℝ}
    (hP : IsUniformMinibatchSeq B μ Pseq) (hB : 1 ≤ B) {η : ℝ} (hη : 0 < η)
    {J : Matrix (Fin D) (Fin P) ℝ} (hΘ : (empiricalNTK J).PosDef) :
    (∀ z₀ : Fin D → ℝ,
        Tendsto (fun t i ↦ ∫ ω, linearSgdResidualSeq η B J Pseq z₀ t ω i ∂μ)
          atTop (𝓝 0)) ↔
      η * maxEigenvalue (empiricalNTK J) < 2 := by
  simp_rw [show ∀ z₀ : Fin D → ℝ,
      (fun t i ↦ ∫ ω, linearSgdResidualSeq η B J Pseq z₀ t ω i ∂μ) =
        fun t ↦ (1 - η • empiricalNTK J) ^ t *ᵥ z₀ from
    fun z₀ ↦ funext fun t ↦ integral_linearSgdResidualSeq hP hB η J z₀ t]
  exact deterministicEOS_iff hΘ hη

/-! ### Standalone uniform minibatch probability space construction -/

/-- Canonical size-`B` subset `{i : Fin D | (i : ℕ) < B}` of `Fin D`. -/
@[expose] def canonicalBatch (D B : ℕ) : Finset (Fin D) :=
  Finset.univ.filter fun i : Fin D ↦ (i : ℕ) < B

/-- Cardinality of `canonicalBatch D B` equals `B` whenever `B ≤ D`. -/
theorem canonicalBatch_card {D B : ℕ} (hBD : B ≤ D) : (canonicalBatch D B).card = B := by
  rw [canonicalBatch]
  have hmap :
      (Finset.univ.filter fun i : Fin D ↦ (i : ℕ) < B).card = (Finset.range B).card := by
    refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (by simpa using hi)
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro n hn; have hnB := Finset.mem_range.mp hn
      exact ⟨⟨n, lt_of_lt_of_le hnB hBD⟩, by simp [hnB], rfl⟩
  rw [hmap, Finset.card_range]

/-- Clamping map returning `S` when `S.card = B` and `canonicalBatch D B` otherwise. -/
@[expose] def clampUniformBatch (D B : ℕ) (S : Finset (Fin D)) : Finset (Fin D) :=
  if S.card = B then S else canonicalBatch D B

theorem clampUniformBatch_def (D B : ℕ) (S : Finset (Fin D)) :
    clampUniformBatch D B S = if S.card = B then S else canonicalBatch D B := rfl

@[simp]
theorem clampUniformBatch_of_card {D B : ℕ} {S : Finset (Fin D)} (hS : S.card = B) :
    clampUniformBatch D B S = S := by
  simp [clampUniformBatch, hS]

/-- Clamping any subset produces a subset of cardinality `B` whenever `B ≤ D`. -/
theorem clampUniformBatch_card {D B : ℕ} (hBD : B ≤ D) (S : Finset (Fin D)) :
    (clampUniformBatch D B S).card = B := by
  rw [clampUniformBatch_def]; split_ifs with h
  · exact h
  · exact canonicalBatch_card hBD

/-- Under `ProbabilityTheory.uniformSubsetMeasure (Fin D) B`, the preimage of a size-`B`
subset `{A}` under `clampUniformBatch D B` has probability `(Nat.choose D B : ℝ)⁻¹`. -/
theorem uniformSubsetMeasure_real_preimage_clampUniformBatch {D B : ℕ} {A : Finset (Fin D)}
    (hA : A.card = B) :
    (ProbabilityTheory.uniformSubsetMeasure (Fin D) B).real (clampUniformBatch D B ⁻¹' {A}) =
      (Nat.choose D B : ℝ)⁻¹ := by
  have hinter :
      ((Finset.univ.powersetCard B : Finset (Finset (Fin D))) : Set (Finset (Fin D))) ∩
          (clampUniformBatch D B ⁻¹' {A}) = {A} := by
    ext X
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_powersetCard_univ,
      Set.mem_preimage, Set.mem_singleton_iff, clampUniformBatch]
    constructor
    · rintro ⟨hX, hEq⟩; simpa [hX] using hEq
    · rintro rfl; exact ⟨hA, by simp [hA]⟩
  rw [measureReal_def, uniformSubsetMeasure_def,
    ← uniformOn_inter_self (Finset.finite_toSet _), hinter,
    Finset.uniformOn_coe_finset_apply_singleton]
  have hmem : A ∈ (Finset.univ.powersetCard B : Finset (Finset (Fin D))) :=
    Finset.mem_powersetCard_univ.mpr hA
  simp [hmem, Finset.card_powersetCard, ENNReal.toReal_inv]

/-- Canonical infinite product probability measure for i.i.d. uniform size-`B` minibatches. -/
@[expose] noncomputable def uniformMinibatchMeasure (D B : ℕ) : Measure (ℕ → Finset (Fin D)) :=
  Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.uniformSubsetMeasure (Fin D) B

theorem uniformMinibatchMeasure_def (D B : ℕ) :
    uniformMinibatchMeasure D B =
      Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.uniformSubsetMeasure (Fin D) B := rfl

theorem uniformMinibatchMeasure_isProbabilityMeasure {D B : ℕ} (hBD : B ≤ D) :
    IsProbabilityMeasure (uniformMinibatchMeasure D B) := by
  rw [uniformMinibatchMeasure_def]
  have : IsProbabilityMeasure (ProbabilityTheory.uniformSubsetMeasure (Fin D) B) :=
    isProbabilityMeasure_uniformSubsetMeasure (by simpa using hBD)
  infer_instance

/-- Clamped coordinate subset sequence on `ℕ → Finset (Fin D)`. -/
def uniformMinibatchBatchSeq (D B : ℕ) (t : ℕ) (ω : ℕ → Finset (Fin D)) :
    Finset (Fin D) :=
  clampUniformBatch D B (ω t)

theorem uniformMinibatchBatchSeq_card {D B : ℕ} (hBD : B ≤ D) (t : ℕ)
    (ω : ℕ → Finset (Fin D)) :
    (uniformMinibatchBatchSeq D B t ω).card = B :=
  clampUniformBatch_card hBD (ω t)

/-- Canonical diagonal projection matrix sequence on `(ℕ → Finset (Fin D),
uniformMinibatchMeasure D B)`. -/
@[expose] def uniformMinibatchPseq (D B : ℕ) (t : ℕ) (ω : ℕ → Finset (Fin D)) :
    Matrix (Fin D) (Fin D) ℝ :=
  minibatchDiagMatrix (uniformMinibatchBatchSeq D B t ω)

@[simp]
theorem uniformMinibatchPseq_apply (D B : ℕ) (t : ℕ) (ω : ℕ → Finset (Fin D)) :
    uniformMinibatchPseq D B t ω =
      minibatchDiagMatrix (uniformMinibatchBatchSeq D B t ω) := rfl

/-- For every `B ≤ D`, `uniformMinibatchPseq D B` satisfies `IsUniformMinibatchSeq` under
`uniformMinibatchMeasure D B`. -/
theorem uniformMinibatchPseq_isUniformMinibatchSeq {D B : ℕ} (hBD : B ≤ D) :
    IsUniformMinibatchSeq B (uniformMinibatchMeasure D B) (uniformMinibatchPseq D B) := by
  have : IsProbabilityMeasure (ProbabilityTheory.uniformSubsetMeasure (Fin D) B) :=
    isProbabilityMeasure_uniformSubsetMeasure (by simpa using hBD)
  have hmeas_clamp : Measurable (clampUniformBatch D B) := measurable_of_countable _
  rw [isUniformMinibatchSeq_iff]
  refine ⟨uniformMinibatchBatchSeq D B, fun _ _ ↦ rfl, uniformMinibatchBatchSeq_card hBD, ?_, ?_,
    ?_⟩
  · intro t; exact hmeas_clamp.comp (measurable_pi_apply t)
  · rw [uniformMinibatchMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ ↦ clampUniformBatch D B) (fun _ ↦ hmeas_clamp)
  · intro t A hA
    have heval := measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ ProbabilityTheory.uniformSubsetMeasure (Fin D) B) t
    have hpre :
        {ω : ℕ → Finset (Fin D) | uniformMinibatchBatchSeq D B t ω = A} =
          (fun ω : ℕ → Finset (Fin D) ↦ ω t) ⁻¹' (clampUniformBatch D B ⁻¹' {A}) := rfl
    rw [measureReal_def, uniformMinibatchMeasure_def, hpre,
      heval.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
      ← measureReal_def]
    exact uniformSubsetMeasure_real_preimage_clampUniformBatch hA

end Papers.arxiv_2404_19261
