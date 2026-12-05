module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Conditional uncorrelation
   equals independence", arXiv:2406.01849, https://arxiv.org/abs/2406.01849, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130175. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.TruncatedFirstMoment
public import Mathlib.Probability.Distributions.Cauchy
public import Papers.arxiv_2406_01849.Conditioning

import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2406_01849.BivariateIndependence
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Cauchy.Support

/-!
# Multivariate Independence via Cylinder-Conditioned Correlation Matrices

This module formalizes cylinder conditioning events, the conditional correlation matrix with the
Kronecker-delta zero-variance convention, the characterization of mutual stochastic independence of
`n` real random variables via identity conditional correlation matrices and vanishing off-diagonal
conditional covariances on compact interval cylinders (without moment assumptions) and half-bounded
tail cylinders (under finite second moments), the deduction of mutual independence from pairwise
conditional independence on cylinders, and three-dimensional heavy-tailed Cauchy and mixed
discrete-continuous non-vacuity witnesses (`arXiv:2406.01849`).

## Main declarations

* `cylEvent`, `cylEvent_def`, `mem_cylEvent_iff`, `cylEvent_eq_preimage_univ_pi`,
  `cylEvent_inter_cylEvent`, `cylEvent_univ`, `cylEvent_fin_two`, `measurableSet_cylEvent`,
  `cond_cylEvent_of_iIndepFun`, `cov_cond_cylEvent_eq_zero_of_iIndepFun`.
* `condCorrMatrix`, `condCorrMatrix_def`, `condCorrMatrix_apply`,
  `condCorrMatrix_apply_self_of_aemeasurable`, `condCorrMatrix_apply_self`,
  `condCorrMatrix_apply_of_ne`, `condCorrMatrix_isSymm`, `condCorrMatrix_transpose`,
  `condCorrMatrix_eq_one_iff_pearsonCorr_eq_zero`, `condCorrMatrix_eq_one_iff_cov_eq_zero`,
  `condCorrMatrix_cylEvent_eq_one_of_iIndepFun`.
* `iIndepFun_iff_condCov_Ici_eq_zero`, `iIndepFun_iff_condCorrMatrix_Ici_eq_one`,
  `iIndepFun_iff_condCov_Iic_eq_zero`, `iIndepFun_iff_condCorrMatrix_Iic_eq_one`,
  `iIndepFun_iff_condCov_Icc_eq_zero`, `iIndepFun_iff_condCorrMatrix_Icc_eq_one`.
* `iIndepFun_of_pairwise_cond_indepFun_Icc`, `iIndepFun_iff_pairwise_cond_indepFun_Icc`,
  `iIndepFun_of_pairwise_cond_prob_mul_Icc`, `iIndepFun_of_pairwise_cond_indepFun_Ici`,
  `iIndepFun_of_pairwise_cond_prob_mul_Ici`, `iIndepFun_of_pairwise_cond_indepFun_Iic`.
* `exists_cauchy_triple_condCorrMatrix_Icc_witness`,
  `exists_mixedAtom_triple_condCorrMatrix_Ici_witness`.

## Source correspondence

* `arXiv:2406.01849`: Section 4 Part B (Theorem 5 and Remark 2).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_01849

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MeasureTheory ProbabilityTheory Topology

/-! ### 1. Cylinder Conditioning Events and Conditional Mutual Independence -/

section CylinderEvents

variable {ι Ω α : Type*}

/-- The cylinder conditioning event `⋂ i, X i ⁻¹' A i = {ω | ∀ i, X i ω ∈ A i}` associated to an
indexed family of random elements `X : ι → Ω → α` and coordinate target sets `A : ι → Set α`. -/
def cylEvent (X : ι → Ω → α) (A : ι → Set α) : Set Ω := ⋂ i, X i ⁻¹' A i

/-- Definitional unfolding of `cylEvent`. -/
theorem cylEvent_def (X : ι → Ω → α) (A : ι → Set α) : cylEvent X A = ⋂ i, X i ⁻¹' A i := by rfl

/-- Membership in `cylEvent X A` holds if and only if `X i ω ∈ A i` for every index `i`. -/
@[simp, grind =]
theorem mem_cylEvent_iff {X : ι → Ω → α} {A : ι → Set α} {ω : Ω} :
    ω ∈ cylEvent X A ↔ ∀ i, X i ω ∈ A i := by simp [cylEvent_def]

/-- `cylEvent X A` is the preimage of `Set.pi Set.univ A` under `ω ↦ (fun i ↦ X i ω)`. -/
theorem cylEvent_eq_preimage_univ_pi (X : ι → Ω → α) (A : ι → Set α) :
    cylEvent X A = (fun ω i ↦ X i ω) ⁻¹' Set.pi Set.univ A := by ext ω; simp

/-- Intersection of two cylinder events for the same tuple `X` intersects coordinatewise. -/
theorem cylEvent_inter_cylEvent (X : ι → Ω → α) (A B : ι → Set α) :
    cylEvent X A ∩ cylEvent X B = cylEvent X (fun i ↦ A i ∩ B i) := by ext ω; simp [forall_and]

/-- The cylinder event with coordinatewise target `Set.univ` is the whole sample space. -/
@[simp]
theorem cylEvent_univ (X : ι → Ω → α) : cylEvent X (fun _ ↦ Set.univ) = Set.univ := by ext ω; simp

/-- For two real random variables indexed by `Fin 2`, `cylEvent` coincides with `rectEvent`. -/
theorem cylEvent_fin_two (X : Fin 2 → Ω → ℝ) (A : Fin 2 → Set ℝ) :
    cylEvent X A = rectEvent (X 0) (X 1) (A 0) (A 1) := by ext ω; simp [Fin.forall_fin_two]

/-- `cylEvent X A` is measurable whenever `ι` is countable and each `X i` and `A i` is
measurable. -/
theorem measurableSet_cylEvent [Countable ι] [MeasurableSpace Ω] [MeasurableSpace α]
    {X : ι → Ω → α} {A : ι → Set α} (hX : ∀ i, Measurable (X i)) (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (cylEvent X A) :=
  MeasurableSet.iInter fun i ↦ hX i (hA i)

/-- Mutual independence of a finite family of measurable random elements `X : ι → Ω → α` is
preserved under conditioning on any positive-probability measurable cylinder event
`cylEvent X A`. -/
theorem cond_cylEvent_of_iIndepFun [Finite ι] [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : ι → Ω → α} {A : ι → Set α} (h : iIndepFun X P)
    (hX : ∀ i, Measurable (X i)) (hA : ∀ i, MeasurableSet (A i)) (hpos : P (cylEvent X A) ≠ 0) :
    iIndepFun X (P[|cylEvent X A]) := by
  have hdiag : iIndepFun (fun i ω ↦ (X i ω, X i ω)) P :=
    h.comp (g := fun _ x ↦ (x, x)) fun _ ↦ measurable_id.prodMk measurable_id
  have hXi : ∀ i, P (X i ⁻¹' A i) ≠ 0 := fun i h0 ↦
    hpos (measure_mono_null (fun _ hω ↦ mem_cylEvent_iff.mp hω i) h0)
  rw [cylEvent_def]; exact iIndepFun.cond hX hdiag hXi hA

private lemma covariance_eq_zero_of_indepFun_measurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] {Y₁ Y₂ : Ω → ℝ}
    (h12 : Y₁ ⟂ᵢ[μ] Y₂) (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂) : cov[Y₁, Y₂; μ] = 0 := by
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | hprob
  · exact covariance_zero_measure
  · have hrect : rectEvent Y₁ Y₂ Set.univ Set.univ = Set.univ := by ext ω; simp
    simpa only [condRectCov_def, hrect, cond_univ] using
      condRectCov_eq_zero_of_indepFun h12 hY₁ hY₂ .univ .univ

/-- Mutually independent measurable real random variables have zero off-diagonal covariance when
conditioned on any measurable cylinder event `cylEvent X A`, without moment assumptions. -/
theorem cov_cond_cylEvent_eq_zero_of_iIndepFun [Finite ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {A : ι → Set ℝ} (h : iIndepFun X P)
    (hX : ∀ i, Measurable (X i)) (hA : ∀ i, MeasurableSet (A i)) {i j : ι} (hij : i ≠ j) :
    cov[X i, X j; P[|cylEvent X A]] = 0 := by
  rcases eq_or_ne (P (cylEvent X A)) 0 with h0 | hpos
  · rw [cond_eq_zero_of_meas_eq_zero h0, covariance_zero_measure]
  · exact covariance_eq_zero_of_indepFun_measurable
      ((cond_cylEvent_of_iIndepFun h hX hA hpos).indepFun hij) (hX i) (hX j)

end CylinderEvents

/-! ### 2. Conditional Correlation Matrix -/

section CondCorrMatrix

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The `n × n` conditional correlation matrix `Σ_U` of `X : Fin n → Ω → ℝ` given `U : Set Ω`
under `P`, with the Kronecker-delta `δ_{ij}` convention whenever either marginal conditional
standard deviation `√Var[X i; P[|U]]` or `√Var[X j; P[|U]]` vanishes. -/
def condCorrMatrix (X : Fin n → Ω → ℝ) (U : Set Ω) (P : Measure Ω) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if √Var[X i; P[|U]] = 0 ∨ √Var[X j; P[|U]] = 0 then if i = j then 1 else 0
    else pearsonCorr (X i) (X j) (P[|U])

/-- Definitional unfolding of `condCorrMatrix`. -/
theorem condCorrMatrix_def (X : Fin n → Ω → ℝ) (U : Set Ω) (P : Measure Ω) :
    condCorrMatrix X U P = Matrix.of fun i j ↦
      if √Var[X i; P[|U]] = 0 ∨ √Var[X j; P[|U]] = 0 then if i = j then 1 else 0
      else pearsonCorr (X i) (X j) (P[|U]) := by rfl

/-- Entrywise evaluation of `condCorrMatrix`. -/
@[simp, grind =]
theorem condCorrMatrix_apply (X : Fin n → Ω → ℝ) (U : Set Ω) (P : Measure Ω) (i j : Fin n) :
    condCorrMatrix X U P i j =
      if √Var[X i; P[|U]] = 0 ∨ √Var[X j; P[|U]] = 0 then if i = j then 1 else 0
      else pearsonCorr (X i) (X j) (P[|U]) := by rfl

/-- Every diagonal entry `condCorrMatrix X U P i i` equals `1` whenever `X i` is
`P[|U]`-almost-everywhere measurable. -/
theorem condCorrMatrix_apply_self_of_aemeasurable {X : Fin n → Ω → ℝ} {U : Set Ω} {P : Measure Ω}
    {i : Fin n} (hXi : AEMeasurable (X i) (P[|U])) : condCorrMatrix X U P i i = 1 := by
  rw [condCorrMatrix_apply]
  by_cases hsd : √Var[X i; P[|U]] = 0
  · simp [hsd]
  · simp only [hsd, or_self, ↓reduceIte]
    have hV_ne : Var[X i; P[|U]] ≠ 0 := fun h0 ↦ hsd (by simp [h0])
    exact pearsonCorr_self (memLp_two_of_variance_ne_zero hXi.aestronglyMeasurable hV_ne)
      ((variance_nonneg _ _).lt_of_ne' hV_ne)

/-- Every diagonal entry `condCorrMatrix X U P i i` equals `1` for measurable `X i`. -/
theorem condCorrMatrix_apply_self {X : Fin n → Ω → ℝ} {U : Set Ω} {P : Measure Ω}
    {i : Fin n} (hXi : Measurable (X i)) : condCorrMatrix X U P i i = 1 :=
  condCorrMatrix_apply_self_of_aemeasurable hXi.aemeasurable

/-- Every off-diagonal entry `condCorrMatrix X U P i j` (`i ≠ j`) equals
`pearsonCorr (X i) (X j) (P[|U])` unconditionally. -/
theorem condCorrMatrix_apply_of_ne (X : Fin n → Ω → ℝ) (U : Set Ω) (P : Measure Ω)
    {i j : Fin n} (hij : i ≠ j) : condCorrMatrix X U P i j = pearsonCorr (X i) (X j) (P[|U]) := by
  rw [condCorrMatrix_apply]
  split_ifs with hsd
  · rw [pearsonCorr_def]; rcases hsd with h0 | h0 <;> simp [h0]
  · rfl

/-- The conditional correlation matrix `condCorrMatrix X U P` is symmetric. -/
theorem condCorrMatrix_isSymm (X : Fin n → Ω → ℝ) (U : Set Ω) (P : Measure Ω) :
    (condCorrMatrix X U P).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [condCorrMatrix_apply_of_ne X U P (Ne.symm hij),
      condCorrMatrix_apply_of_ne X U P hij, pearsonCorr_comm]

/-- Transpose invariance of `condCorrMatrix`. -/
@[simp]
theorem condCorrMatrix_transpose (X : Fin n → Ω → ℝ) (U : Set Ω) (P : Measure Ω) :
    (condCorrMatrix X U P)ᵀ = condCorrMatrix X U P := condCorrMatrix_isSymm X U P

/-- When all coordinates `X k` are `P[|U]`-almost-everywhere measurable, `condCorrMatrix X U P = 1`
if and only if all off-diagonal conditional Pearson correlations vanish. -/
theorem condCorrMatrix_eq_one_iff_pearsonCorr_eq_zero {X : Fin n → Ω → ℝ} {U : Set Ω}
    {P : Measure Ω} (hX : ∀ k, AEMeasurable (X k) (P[|U])) :
    condCorrMatrix X U P = 1 ↔ ∀ i j : Fin n, i ≠ j → pearsonCorr (X i) (X j) (P[|U]) = 0 := by
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ?_⟩
  · rw [← condCorrMatrix_apply_of_ne X U P hij, h, Matrix.one_apply_ne hij]
  · ext i j
    by_cases hij : i = j
    · subst hij; rw [condCorrMatrix_apply_self_of_aemeasurable (hX i), Matrix.one_apply_eq]
    · rw [condCorrMatrix_apply_of_ne X U P hij, h i j hij, Matrix.one_apply_ne hij]

/-- When all coordinates satisfy `MemLp (X k) 2 (P[|U])`, the conditional correlation matrix equals
the identity matrix `1` if and only if all off-diagonal conditional covariances vanish. -/
theorem condCorrMatrix_eq_one_iff_cov_eq_zero {X : Fin n → Ω → ℝ} {U : Set Ω} {P : Measure Ω}
    (hLp : ∀ k, MemLp (X k) 2 (P[|U])) :
    condCorrMatrix X U P = 1 ↔ ∀ i j : Fin n, i ≠ j → cov[X i, X j; P[|U]] = 0 := by
  rw [condCorrMatrix_eq_one_iff_pearsonCorr_eq_zero fun k ↦ (hLp k).aemeasurable]
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · have hcorr := h i j hij; rw [pearsonCorr_def] at hcorr
    by_cases hden : √Var[X i; P[|U]] * √Var[X j; P[|U]] = 0
    · have habs := abs_covariance_le_sqrt_variance_mul (hLp i) (hLp j)
      rw [hden] at habs; exact abs_nonpos_iff.mp habs
    · exact (div_eq_zero_iff.mp hcorr).resolve_right hden
  · rw [pearsonCorr_def, h i j hij, zero_div]

/-- Mutually independent measurable real random variables have identity conditional correlation
matrix on any measurable cylinder event `cylEvent X A`, without moment assumptions. -/
theorem condCorrMatrix_cylEvent_eq_one_of_iIndepFun {P : Measure Ω} {X : Fin n → Ω → ℝ}
    {A : Fin n → Set ℝ} (h : iIndepFun X P) (hX : ∀ k, Measurable (X k))
    (hA : ∀ k, MeasurableSet (A k)) : condCorrMatrix X (cylEvent X A) P = 1 := by
  rw [condCorrMatrix_eq_one_iff_pearsonCorr_eq_zero fun k ↦ (hX k).aemeasurable]
  intro i j hij; rw [pearsonCorr_def, cov_cond_cylEvent_eq_zero_of_iIndepFun h hX hA hij, zero_div]

end CondCorrMatrix

/-! ### 3. Multivariate Independence via Conditional Correlation Matrices -/

section MultivariateHelpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma memLp_cond_of_memLp {P : Measure Ω} {U : Set Ω} {Z : Ω → ℝ} {p : ℝ≥0∞}
    (hZ : MemLp Z p P) : MemLp Z p (P[|U]) := by
  by_cases hPU : P U = 0
  · rw [cond_eq_zero_of_meas_eq_zero hPU]
    exact MemLp.of_bound (aestronglyMeasurable_zero_measure Z) 0 (by simp)
  · rw [ProbabilityTheory.cond]; exact (hZ.restrict U).smul_measure (ENNReal.inv_ne_top.mpr hPU)

private lemma memLp_two_cond_cylEvent_Icc {n : ℕ} {X : Fin n → Ω → ℝ} (a b : Fin n → ℝ)
    (hX : ∀ k, Measurable (X k)) (P : Measure Ω) (k : Fin n) :
    MemLp (X k) 2 (P[|cylEvent X (fun l ↦ Set.Icc (a l) (b l))]) := by
  set U := cylEvent X (fun l ↦ Set.Icc (a l) (b l))
  rcases eq_or_ne (P U) 0 with h0 | _
  · rw [cond_eq_zero_of_meas_eq_zero h0]
    exact MemLp.of_bound (aestronglyMeasurable_zero_measure _) 0 (by simp)
  · refine MemLp.of_bound (hX k).aestronglyMeasurable (max |a k| |b k|) ?_
    filter_upwards [ae_cond_mem (measurableSet_cylEvent hX fun _ ↦ measurableSet_Icc)] with ω hω
    obtain ⟨haX, hXb⟩ := mem_cylEvent_iff.mp hω k; rw [Real.norm_eq_abs, abs_le]
    exact ⟨((neg_le_neg (le_max_left |a k| |b k|)).trans (neg_abs_le (a k))).trans haX,
      hXb.trans ((le_abs_self (b k)).trans (le_max_right |a k| |b k|))⟩

private lemma eq_of_measureReal_eq_mul {μ : Measure Ω} [IsFiniteMeasure μ]
    {E A B : Set Ω} (h : μ.real E = μ.real A * μ.real B) : μ E = μ A * μ B := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E),
    ← ENNReal.ofReal_toReal (measure_ne_top μ A),
    ← ENNReal.ofReal_toReal (measure_ne_top μ B), ← measureReal_def, ← measureReal_def,
    ← measureReal_def, h, ENNReal.ofReal_mul measureReal_nonneg]

private lemma tendsto_cond_measureReal_of_monotone (P : Measure Ω) [IsFiniteMeasure P]
    {W : ℕ → Set Ω} {U : Set Ω} (hW_meas : ∀ N, MeasurableSet (W N)) (hU_meas : MeasurableSet U)
    (hW_mono : Monotone W) (hW_union : (⋃ N, W N) = U) (hPU : P U ≠ 0) :
    (∀ᶠ N in atTop, P (W N) ≠ 0) ∧
      ∀ E : Set Ω, Tendsto (fun N ↦ (P[|W N]).real E) atTop (𝓝 ((P[|U]).real E)) := by
  have ht_real : ∀ E : Set Ω,
      Tendsto (fun N ↦ P.real (W N ∩ E)) atTop (𝓝 (P.real (U ∩ E))) := fun E ↦ by
    have ht : Tendsto (fun N ↦ P (W N ∩ E)) atTop (𝓝 (P (⋃ N, W N ∩ E))) :=
      tendsto_measure_iUnion_atTop fun _ _ h ↦ Set.inter_subset_inter_left E (hW_mono h)
    rw [← Set.iUnion_inter, hW_union] at ht
    exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht
  have ht_den : Tendsto (fun N ↦ P.real (W N)) atTop (𝓝 (P.real U)) := by
    simpa only [Set.inter_univ] using ht_real Set.univ
  have hPU_pos : 0 < P.real U := ENNReal.toReal_pos hPU (measure_ne_top P U)
  have hrew : ∀ {S : Set Ω}, MeasurableSet S → ∀ E, (P[|S]).real E = P.real (S ∩ E) / P.real S :=
    fun hS E ↦ by rw [measureReal_def, cond_apply hS, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
  refine ⟨(ht_den.eventually (eventually_gt_nhds hPU_pos)).mono fun N hN ↦
    (measureReal_ne_zero_iff (measure_ne_top P _)).mp hN.ne', fun E ↦ ?_⟩
  simp_rw [hrew (hW_meas _) E, hrew hU_meas E]
  simpa only [Pi.div_def] using Filter.Tendsto.div (ht_real E) ht_den hPU_pos.ne'

private lemma iIndepFun_of_indepFun_succAbove {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin (n + 1) → Ω → ℝ} (p : Fin (n + 1)) (hrem : iIndepFun (X ∘ p.succAbove) P)
    (hp : X p ⟂ᵢ[P] (fun ω (r : Fin n) ↦ X (p.succAbove r) ω)) : iIndepFun X P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
  let s' : Fin (n + 1) → Set ℝ := fun i ↦ if i ∈ S then s i else Set.univ
  have hs'_meas : ∀ i, MeasurableSet (s' i) := fun i ↦ by
    dsimp only [s']; split_ifs with hi; exacts [hs i hi, .univ]
  have hinter_eq : (⋂ i ∈ S, X i ⁻¹' s i) = ⋂ i : Fin (n + 1), X i ⁻¹' s' i := by ext ω; simp [s']
  have hprod_eq : (∏ i ∈ S, P (X i ⁻¹' s i)) = ∏ i : Fin (n + 1), P (X i ⁻¹' s' i) := by
    have hterm : ∀ i, P (X i ⁻¹' s' i) = if i ∈ S then P (X i ⁻¹' s i) else 1 := fun i ↦ by
      dsimp only [s']; split_ifs with hi <;> simp
    simp_rw [hterm, Finset.prod_ite_mem, Finset.univ_inter]
  rw [hinter_eq, hprod_eq]
  have hsplit_set : (⋂ i : Fin (n + 1), X i ⁻¹' s' i) = X p ⁻¹' s' p ∩
      (fun ω (r : Fin n) ↦ X (p.succAbove r) ω) ⁻¹' Set.pi Set.univ (fun r ↦ s' (p.succAbove r)) :=
    by ext ω; simp [Fin.forall_iff_succAbove p]
  have hrem_set : (fun ω (r : Fin n) ↦ X (p.succAbove r) ω) ⁻¹'
      Set.pi Set.univ (fun r ↦ s' (p.succAbove r)) =
      ⋂ r : Fin n, (X ∘ p.succAbove) r ⁻¹' s' (p.succAbove r) := by ext ω; simp
  rw [hsplit_set, hp.measure_inter_preimage_eq_mul (s' p) _ (hs'_meas p)
      (.univ_pi fun r ↦ hs'_meas (p.succAbove r)), hrem_set,
    hrem.meas_iInter fun r ↦ ⟨s' (p.succAbove r), hs'_meas (p.succAbove r), rfl⟩]
  dsimp only [Function.comp_apply]; rw [← Fin.prod_univ_succAbove (fun i ↦ P (X i ⁻¹' s' i)) p]

private lemma indepFun_succAbove_of_iIndepFun {n : ℕ} {P : Measure Ω}
    {X : Fin (n + 1) → Ω → ℝ} (h : iIndepFun X P) (hX : ∀ k, Measurable (X k)) (p : Fin (n + 1)) :
    X p ⟂ᵢ[P] (fun ω (r : Fin n) ↦ X (p.succAbove r) ω) := by
  have := h.isProbabilityMeasure
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
  let S : Set (Fin (n + 1)) := {p}; let T : Set (Fin (n + 1)) := Set.range p.succAbove
  have hdisj : Disjoint S T :=
    Set.disjoint_singleton_left.mpr fun ⟨r, hr⟩ ↦ Fin.succAbove_ne p r hr
  let φS : ((i : S) → ℝ) → ℝ := fun f ↦ f ⟨p, Set.mem_singleton p⟩
  let φT : ((i : T) → ℝ) → Fin n → ℝ := fun g r ↦ g ⟨p.succAbove r, Set.mem_range_self r⟩
  have hφS : Measurable φS := measurable_pi_apply _
  have hφT : Measurable φT := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  exact ((h.indepFun_set S T hdisj hX).comp hφS hφT).measure_inter_preimage_eq_mul A B hA hB

private lemma indepFun_pi_of_measure_Ici_cylEvent_eq_mul {m : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y₁ : Ω → ℝ} {W : Fin m → Ω → ℝ}
    (hY₁ : Measurable Y₁) (hW : ∀ q, Measurable (W q))
    (hmul : ∀ (b : ℝ) (tW : Fin m → ℝ),
      μ (Y₁ ⁻¹' Set.Ici b ∩ cylEvent W (fun q ↦ Set.Ici (tW q))) =
        μ (Y₁ ⁻¹' Set.Ici b) * μ (cylEvent W (fun q ↦ Set.Ici (tW q)))) :
    Y₁ ⟂ᵢ[μ] (fun ω q ↦ W q ω) := by
  let Φ : Ω → Fin m → ℝ := fun ω q ↦ W q ω
  have hΦ : Measurable Φ := measurable_pi_iff.mpr hW
  let p1 : Set (Set Ω) := Set.range fun b : ℝ ↦ Y₁ ⁻¹' Set.Ici b
  let p2 : Set (Set Ω) := Set.range fun tW : Fin m → ℝ ↦ cylEvent W (fun q ↦ Set.Ici (tW q))
  have hp1_pi : IsPiSystem p1 := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _; exact ⟨max a b, by rw [← Set.preimage_inter, Set.Ici_inter_Ici]⟩
  have hp2_pi : IsPiSystem p2 := by
    rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ _; refine ⟨fun q ↦ max (t₁ q) (t₂ q), ?_⟩
    rw [cylEvent_inter_cylEvent]; simp_rw [Set.Ici_inter_Ici]
  have hm1 : MeasurableSpace.comap Y₁ inferInstance = MeasurableSpace.generateFrom p1 := by
    rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ici,
      MeasurableSpace.comap_generateFrom]; congr 1; ext s; simp [p1]
  have hspan_Ici : IsCountablySpanning (Set.range (Set.Ici : ℝ → Set ℝ)) := by
    refine ⟨fun k : ℕ ↦ Set.Ici (-(k : ℝ)), fun k ↦ ⟨-(k : ℝ), rfl⟩, ?_⟩
    ext x; simp only [mem_iUnion, mem_Ici, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_ge (-x); exact ⟨k, neg_le.mp hk⟩
  have hpi_gen : (inferInstance : MeasurableSpace (Fin m → ℝ)) =
      MeasurableSpace.generateFrom
        (Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin m ↦ Set.range Set.Ici) :=
    (generateFrom_eq_pi (fun _ ↦ ((BorelSpace.measurable_eq (α := ℝ)).trans
      (borel_eq_generateFrom_Ici (α := ℝ))).symm) fun _ ↦ hspan_Ici).symm
  have hm2 : MeasurableSpace.comap Φ inferInstance = MeasurableSpace.generateFrom p2 := by
    rw [hpi_gen, MeasurableSpace.comap_generateFrom]; congr 1; ext s
    simp only [mem_image, mem_univ_pi, mem_range, p2]
    constructor
    · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
      choose tW htW using hC; refine ⟨tW, ?_⟩; ext ω; simp [Φ, ← htW]
    · rintro ⟨tW, rfl⟩
      refine ⟨Set.pi Set.univ fun q ↦ Set.Ici (tW q),
        ⟨fun q ↦ Set.Ici (tW q), fun q ↦ ⟨tW q, rfl⟩, rfl⟩, ?_⟩
      ext ω; simp [Φ, Pi.le_def]
  rw [IndepFun_iff_Indep]
  refine IndepSets.indep hY₁.comap_le hΦ.comap_le hp1_pi hp2_pi hm1 hm2 ?_
  rw [IndepSets_iff]; rintro _ _ ⟨b, rfl⟩ ⟨tW, rfl⟩; exact hmul b tW

private lemma condCov_Ici_succAbove_of_condCov_Ici {n : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin (n + 1) → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hLp : ∀ k, MemLp (X k) 2 P)
    (hcov : ∀ t : Fin (n + 1) → ℝ, P (cylEvent X (fun k ↦ Set.Ici (t k))) ≠ 0 →
      ∀ i j : Fin (n + 1), i ≠ j → cov[X i, X j; P[|cylEvent X (fun k ↦ Set.Ici (t k))]] = 0)
    (p : Fin (n + 1)) :
    ∀ t' : Fin n → ℝ, P (cylEvent (X ∘ p.succAbove) (fun r ↦ Set.Ici (t' r))) ≠ 0 →
      ∀ r₁ r₂ : Fin n, r₁ ≠ r₂ →
        cov[(X ∘ p.succAbove) r₁, (X ∘ p.succAbove) r₂;
          P[|cylEvent (X ∘ p.succAbove) (fun r ↦ Set.Ici (t' r))]] = 0 := by
  intro t' hPU r₁ r₂ hr
  let U : Set Ω := cylEvent (X ∘ p.succAbove) (fun r ↦ Set.Ici (t' r))
  let tN (N : ℕ) : Fin (n + 1) → ℝ := p.insertNth (-(N : ℝ)) t'
  let UN (N : ℕ) : Set Ω := cylEvent X (fun k ↦ Set.Ici (tN N k))
  have hUN_eq : ∀ N, UN N = X p ⁻¹' Set.Ici (-(N : ℝ)) ∩ U := fun N ↦ by
    ext ω; simp [UN, U, tN, Fin.forall_iff_succAbove p]
  have hUN_meas : ∀ N, MeasurableSet (UN N) := fun _ ↦
    measurableSet_cylEvent hX fun _ ↦ measurableSet_Ici
  have hUN_mono : Monotone UN := fun m₁ m₂ hm ω hω ↦ by
    rw [hUN_eq] at hω ⊢
    exact ⟨(neg_le_neg (by exact_mod_cast hm : (m₁ : ℝ) ≤ m₂)).trans hω.1, hω.2⟩
  have hUN_union : (⋃ N, UN N) = U := by
    ext ω; simp only [hUN_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_Ici]
    refine ⟨fun ⟨_, _, hωU⟩ ↦ hωU, fun hωU ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (-X p ω); exact ⟨N, neg_le.mp hN, hωU⟩
  have hm_tendsto : Tendsto (fun N ↦ P.real (UN N)) atTop (𝓝 (P.real U)) := by
    simpa only [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top P U)).comp
        (hUN_union ▸ tendsto_measure_iUnion_atTop hUN_mono)
  have hPU_real_pos : 0 < P.real U := ENNReal.toReal_pos hPU (measure_ne_top P U)
  have htendsto_cond : ∀ {Z : Ω → ℝ}, Integrable Z P →
      Tendsto (fun N ↦ (P[|UN N])[Z]) atTop (𝓝 ((P[|U])[Z])) := fun hZ ↦ by
    simp_rw [integral_cond_eq_div_measureReal]
    simpa only [Pi.div_def] using Filter.Tendsto.div (hUN_union ▸
      tendsto_setIntegral_of_monotone hUN_meas hUN_mono (hUN_union.symm ▸ hZ.integrableOn))
      hm_tendsto hPU_real_pos.ne'
  set i := p.succAbove r₁; set j := p.succAbove r₂
  have hij : i ≠ j := p.succAbove_right_injective.ne hr
  have hlim := (htendsto_cond ((hLp i).integrable_mul (hLp j))).sub
    ((htendsto_cond ((hLp i).integrable one_le_two)).mul
      (htendsto_cond ((hLp j).integrable one_le_two)))
  have : IsProbabilityMeasure (P[|U]) := cond_isProbabilityMeasure hPU
  have hev : (fun N ↦ (P[|UN N])[X i * X j] - (P[|UN N])[X i] * (P[|UN N])[X j]) =ᶠ[atTop]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hm_tendsto.eventually (eventually_gt_nhds hPU_real_pos)] with N hNpos
    have hPUN : P (UN N) ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top P _)).mp hNpos.ne'
    have : IsProbabilityMeasure (P[|UN N]) := cond_isProbabilityMeasure hPUN
    rw [← covariance_eq_sub (memLp_cond_of_memLp (hLp i)) (memLp_cond_of_memLp (hLp j))]
    exact hcov (tN N) hPUN i j hij
  change cov[X i, X j; P[|U]] = 0
  rw [covariance_eq_sub (memLp_cond_of_memLp (hLp i)) (memLp_cond_of_memLp (hLp j))]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)

private lemma iIndepFun_of_condCov_Ici_eq_zero :
    ∀ (n : ℕ) {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → ℝ},
      (∀ k, Measurable (X k)) → (∀ k, MemLp (X k) 2 P) →
      (∀ t : Fin n → ℝ, P (cylEvent X (fun k ↦ Set.Ici (t k))) ≠ 0 →
        ∀ i j : Fin n, i ≠ j → cov[X i, X j; P[|cylEvent X (fun k ↦ Set.Ici (t k))]] = 0) →
      iIndepFun X P
  | 0, _, _, _, _, _, _ => iIndepFun.of_subsingleton
  | 1, _, _, _, _, _, _ => iIndepFun.of_subsingleton
  | m + 2, P, _, X, hX, hLp, hcov => by
    have hIH : ∀ p : Fin (m + 2), iIndepFun (X ∘ p.succAbove) P := fun p ↦
      iIndepFun_of_condCov_Ici_eq_zero (m + 1) (fun r ↦ hX (p.succAbove r))
        (fun r ↦ hLp (p.succAbove r)) (condCov_Ici_succAbove_of_condCov_Ici hX hLp hcov p)
    let W : Fin (m + 1) → Ω → ℝ := fun q ↦ X ((1 : Fin (m + 2)).succAbove q)
    let Z : Fin m → Ω → ℝ := fun r ↦ X r.succ.succ
    have hX1_indep_Z : X 1 ⟂ᵢ[P] (fun ω (r : Fin m) ↦ Z r ω) := by
      simpa only [Function.comp_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one] using
        indepFun_succAbove_of_iIndepFun (hIH 0) (fun r ↦ hX ((0 : Fin (m + 2)).succAbove r)) 0
    refine iIndepFun_of_indepFun_succAbove 1 (hIH 1) ?_
    refine indepFun_pi_of_measure_Ici_cylEvent_eq_mul (hX 1) (W := W)
      (fun q ↦ hX ((1 : Fin (m + 2)).succAbove q)) fun b tW ↦ ?_
    let t₀ : ℝ := tW 0; let tZ : Fin m → ℝ := fun r ↦ tW r.succ
    let CZ : Set Ω := cylEvent Z (fun r ↦ Set.Ici (tZ r))
    have hCZ_meas : MeasurableSet CZ :=
      measurableSet_cylEvent (fun r ↦ hX r.succ.succ) fun _ ↦ measurableSet_Ici
    have hW_cyl : cylEvent W (fun q ↦ Set.Ici (tW q)) = X 0 ⁻¹' Set.Ici t₀ ∩ CZ := by
      ext ω; simp [W, Z, CZ, t₀, tZ, Fin.forall_fin_succ]
    rw [hW_cyl]
    rcases eq_or_ne (P CZ) 0 with hPCZ0 | hPCZ
    · rw [measure_mono_null (Set.inter_subset_right.trans Set.inter_subset_right) hPCZ0,
        measure_mono_null Set.inter_subset_right hPCZ0, mul_zero]
    · have : IsProbabilityMeasure (P[|CZ]) := cond_isProbabilityMeasure hPCZ
      have h01_indep : X 0 ⟂ᵢ[P[|CZ]] X 1 := by
        refine (indepFun_iff_condRectCov_Ici_eq_zero (hX 0) (hX 1)
          (memLp_cond_of_memLp (hLp 0)) (memLp_cond_of_memLp (hLp 1))).mpr fun u v hpos ↦ ?_
        let t : Fin (m + 2) → ℝ := Fin.cons u (Fin.cons v tZ)
        have hinter : CZ ∩ rectEvent (X 0) (X 1) (Set.Ici u) (Set.Ici v) =
            cylEvent X (fun k ↦ Set.Ici (t k)) := by
          ext ω; simp [CZ, Z, t, Fin.forall_fin_succ, and_assoc, and_comm]
        rw [cond_apply hCZ_meas, hinter] at hpos
        rw [condRectCov_def, cond_cond_eq_cond_inter hCZ_meas
          (measurableSet_rectEvent (hX 0) (hX 1) measurableSet_Ici measurableSet_Ici) P, hinter]
        exact hcov t (right_ne_zero_of_mul hpos) 0 1 Fin.zero_ne_one
      have hcond_mul := h01_indep.measure_inter_preimage_eq_mul
        (Set.Ici t₀) (Set.Ici b) measurableSet_Ici measurableSet_Ici
      have hX1_CZ : P (X 1 ⁻¹' Set.Ici b ∩ CZ) = P (X 1 ⁻¹' Set.Ici b) * P CZ := by
        rw [show CZ = (fun ω r ↦ Z r ω) ⁻¹' Set.pi Set.univ (fun r ↦ Set.Ici (tZ r)) from
          cylEvent_eq_preimage_univ_pi Z _]
        exact hX1_indep_Z.measure_inter_preimage_eq_mul (Set.Ici b) _ measurableSet_Ici
          (.univ_pi fun _ ↦ measurableSet_Ici)
      have hcond_X1 : (P[|CZ]) (X 1 ⁻¹' Set.Ici b) = P (X 1 ⁻¹' Set.Ici b) := by
        rw [cond_apply hCZ_meas, Set.inter_comm, hX1_CZ, mul_comm (P (X 1 ⁻¹' Set.Ici b)),
          ← mul_assoc, ENNReal.inv_mul_cancel hPCZ (measure_ne_top P CZ), one_mul]
      rw [hcond_X1, cond_apply hCZ_meas, cond_apply hCZ_meas] at hcond_mul
      have hset1 : X 1 ⁻¹' Set.Ici b ∩ (X 0 ⁻¹' Set.Ici t₀ ∩ CZ) =
          CZ ∩ (X 0 ⁻¹' Set.Ici t₀ ∩ X 1 ⁻¹' Set.Ici b) := by
        ext ω; simp only [mem_inter_iff]; tauto
      rw [hset1, Set.inter_comm (X 0 ⁻¹' Set.Ici t₀) CZ,
        ← one_mul (P (CZ ∩ (X 0 ⁻¹' Set.Ici t₀ ∩ X 1 ⁻¹' Set.Ici b))),
        ← ENNReal.mul_inv_cancel hPCZ (measure_ne_top P CZ), mul_assoc, hcond_mul,
        ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hPCZ (measure_ne_top P CZ), one_mul,
        mul_comm]

private lemma tendsto_finset_prod_atTop {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun N ↦ ∏ i ∈ S, f i N) atTop (𝓝 (∏ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma iIndepFun_of_eventually_iIndepFun_cond {ι : Type*} {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Set Ω} (hW_meas : ∀ N, MeasurableSet (W N))
    (hW_mono : Monotone W) (hW_union : (⋃ N, W N) = Set.univ) {X : ι → Ω → ℝ}
    (hindep : ∀ N, P (W N) ≠ 0 → iIndepFun X (P[|W N])) : iIndepFun X P := by
  obtain ⟨hev_ne, ht_cond'⟩ := tendsto_cond_measureReal_of_monotone P hW_meas .univ hW_mono
    hW_union (by simp)
  have ht_cond : ∀ E : Set Ω, Tendsto (fun N ↦ (P[|W N]).real E) atTop (𝓝 (P.real E)) :=
    fun E ↦ by simpa only [cond_univ] using ht_cond' E
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S s hs
  have hev : (fun N ↦ (P[|W N]).real (⋂ i ∈ S, X i ⁻¹' s i)) =ᶠ[atTop]
      fun N ↦ ∏ i ∈ S, (P[|W N]).real (X i ⁻¹' s i) := by
    filter_upwards [hev_ne] with N hPWN
    have : IsProbabilityMeasure (P[|W N]) := cond_isProbabilityMeasure hPWN
    rw [measureReal_def, (hindep N hPWN).measure_inter_preimage_eq_mul S hs, ENNReal.toReal_prod]
    rfl
  have hreal_eq := tendsto_nhds_unique (ht_cond (⋂ i ∈ S, X i ⁻¹' s i))
    ((tendsto_finset_prod_atTop S fun i _ ↦ ht_cond (X i ⁻¹' s i)).congr' hev.symm)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P (⋂ i ∈ S, X i ⁻¹' s i)), ← measureReal_def,
    hreal_eq, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ measureReal_nonneg]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]

private lemma countable_preimage_singleton_ne_zero {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → ℝ} (hZ : Measurable Z) : {r : ℝ | P (Z ⁻¹' {r}) ≠ 0}.Countable := by
  refine Summable.countable_support_ennreal (ne_top_of_le_ne_top (measure_ne_top P Set.univ) ?_)
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s ↦ (measure_biUnion_finset
    (fun _ _ _ _ h ↦ (Set.disjoint_singleton.mpr h).preimage Z)
    fun r _ ↦ hZ (measurableSet_singleton r)).symm.trans_le (measure_mono (Set.subset_univ _))

end MultivariateHelpers

section MultivariateTheorems

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Square-integrable real random variables `X : Fin n → Ω → ℝ` on a probability space are
mutually independent if and only if all off-diagonal conditional covariances vanish on every
positive-probability upper-tail cylinder `cylEvent X (fun k ↦ Set.Ici (t k))`. -/
theorem iIndepFun_iff_condCov_Ici_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hLp : ∀ k, MemLp (X k) 2 P) :
    iIndepFun X P ↔ ∀ t : Fin n → ℝ, P (cylEvent X (fun k ↦ Set.Ici (t k))) ≠ 0 →
      ∀ i j : Fin n, i ≠ j → cov[X i, X j; P[|cylEvent X (fun k ↦ Set.Ici (t k))]] = 0 :=
  ⟨fun h _ _ _ _ hij ↦ cov_cond_cylEvent_eq_zero_of_iIndepFun h hX (fun _ ↦ measurableSet_Ici) hij,
    iIndepFun_of_condCov_Ici_eq_zero n hX hLp⟩

/-- Square-integrable real random variables `X : Fin n → Ω → ℝ` on a probability space are
mutually independent if and only if the conditional correlation matrix equals the identity matrix
on every positive-probability upper-tail cylinder `cylEvent X (fun k ↦ Set.Ici (t k))`. -/
theorem iIndepFun_iff_condCorrMatrix_Ici_eq_one {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hLp : ∀ k, MemLp (X k) 2 P) :
    iIndepFun X P ↔ ∀ t : Fin n → ℝ, P (cylEvent X (fun k ↦ Set.Ici (t k))) ≠ 0 →
      condCorrMatrix X (cylEvent X (fun k ↦ Set.Ici (t k))) P = 1 := by
  rw [iIndepFun_iff_condCov_Ici_eq_zero hX hLp]
  exact ⟨fun h t hpos ↦ (condCorrMatrix_eq_one_iff_cov_eq_zero fun k ↦
      memLp_cond_of_memLp (hLp k)).mpr (h t hpos),
    fun h t hpos ↦ (condCorrMatrix_eq_one_iff_cov_eq_zero fun k ↦
      memLp_cond_of_memLp (hLp k)).mp (h t hpos)⟩

/-- Square-integrable real random variables `X : Fin n → Ω → ℝ` on a probability space are
mutually independent if and only if all off-diagonal conditional covariances vanish on every
positive-probability lower-tail cylinder `cylEvent X (fun k ↦ Set.Iic (t k))`. -/
theorem iIndepFun_iff_condCov_Iic_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hLp : ∀ k, MemLp (X k) 2 P) :
    iIndepFun X P ↔ ∀ t : Fin n → ℝ, P (cylEvent X (fun k ↦ Set.Iic (t k))) ≠ 0 →
      ∀ i j : Fin n, i ≠ j → cov[X i, X j; P[|cylEvent X (fun k ↦ Set.Iic (t k))]] = 0 := by
  have hneg_indep : iIndepFun X P ↔ iIndepFun (fun k ↦ -X k) P :=
    ⟨fun h ↦ h.comp (g := fun _ ↦ Neg.neg) fun _ ↦ measurable_neg, fun h ↦ by
      simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using
        h.comp (g := fun _ ↦ Neg.neg) fun _ ↦ measurable_neg⟩
  have hcyl_neg : ∀ t : Fin n → ℝ, cylEvent (fun k ↦ -X k) (fun k ↦ Set.Ici (t k)) =
      cylEvent X (fun k ↦ Set.Iic (-t k)) := fun t ↦ by ext ω; simp [le_neg]
  rw [hneg_indep, iIndepFun_iff_condCov_Ici_eq_zero (fun k ↦ (hX k).neg) (fun k ↦ (hLp k).neg)]
  refine ⟨fun h t hpos i j hij ↦ ?_, fun h t hpos i j hij ↦ ?_⟩
  · have hset : cylEvent (fun k ↦ -X k) (fun k ↦ Set.Ici (-t k)) =
        cylEvent X (fun k ↦ Set.Iic (t k)) := by rw [hcyl_neg]; simp
    have hcov := h (fun k ↦ -t k) (hset.symm ▸ hpos) i j hij
    rwa [hset, covariance_neg_left, covariance_neg_right, neg_neg] at hcov
  · rw [hcyl_neg] at hpos ⊢; rw [covariance_neg_left, covariance_neg_right, neg_neg]
    exact h (fun k ↦ -t k) hpos i j hij

/-- Square-integrable real random variables `X : Fin n → Ω → ℝ` on a probability space are
mutually independent if and only if the conditional correlation matrix equals the identity matrix
on every positive-probability lower-tail cylinder `cylEvent X (fun k ↦ Set.Iic (t k))`. -/
theorem iIndepFun_iff_condCorrMatrix_Iic_eq_one {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hLp : ∀ k, MemLp (X k) 2 P) :
    iIndepFun X P ↔ ∀ t : Fin n → ℝ, P (cylEvent X (fun k ↦ Set.Iic (t k))) ≠ 0 →
      condCorrMatrix X (cylEvent X (fun k ↦ Set.Iic (t k))) P = 1 := by
  rw [iIndepFun_iff_condCov_Iic_eq_zero hX hLp]
  exact ⟨fun h t hpos ↦ (condCorrMatrix_eq_one_iff_cov_eq_zero fun k ↦
      memLp_cond_of_memLp (hLp k)).mpr (h t hpos),
    fun h t hpos ↦ (condCorrMatrix_eq_one_iff_cov_eq_zero fun k ↦
      memLp_cond_of_memLp (hLp k)).mp (h t hpos)⟩

/-- Arbitrary measurable real random variables `X : Fin n → Ω → ℝ` on a probability space are
mutually independent if and only if all off-diagonal conditional covariances vanish on every
positive-probability compact-interval cylinder `cylEvent X (fun k ↦ Set.Icc (a k) (b k))` with
`∀ k, a k < b k`. -/
theorem iIndepFun_iff_condCov_Icc_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX : ∀ k, Measurable (X k)) :
    iIndepFun X P ↔ ∀ a b : Fin n → ℝ, (∀ k, a k < b k) →
      P (cylEvent X (fun k ↦ Set.Icc (a k) (b k))) ≠ 0 → ∀ i j : Fin n, i ≠ j →
        cov[X i, X j; P[|cylEvent X (fun k ↦ Set.Icc (a k) (b k))]] = 0 := by
  refine ⟨fun h _ _ _ _ _ _ hij ↦
    cov_cond_cylEvent_eq_zero_of_iIndepFun h hX (fun _ ↦ measurableSet_Icc) hij, fun hcov ↦ ?_⟩
  let Atoms : Set ℝ := ⋃ k : Fin n, {r : ℝ | P (X k ⁻¹' {r}) ≠ 0}
  have hAtoms0 : volume Atoms = 0 :=
    (Set.countable_iUnion fun k ↦ countable_preimage_singleton_ne_zero (hX k)).measure_zero volume
  have hex_M : ∀ N : ℕ, ∃ r ∈ Set.Ioo (N : ℝ) (N + 1), r ∉ Atoms := fun N ↦ by
    have hvol : volume (Set.Ioo (N : ℝ) (N + 1) \ Atoms) ≠ 0 := by
      rw [measure_sdiff_null hAtoms0, Real.volume_Ioo]; simp
    obtain ⟨r, hr_mem, hr_not⟩ := nonempty_of_measure_ne_zero hvol; exact ⟨r, hr_mem, hr_not⟩
  choose M hM_Ioo hM_notMem using hex_M
  let C (N : ℕ) : Set Ω := cylEvent X (fun _ ↦ Set.Icc (-M N) (M N))
  have hC_meas : ∀ N, MeasurableSet (C N) := fun _ ↦
    measurableSet_cylEvent hX fun _ ↦ measurableSet_Icc
  have hC_mono : Monotone C := fun m₁ m₂ hm ω hω ↦ by
    rcases hm.eq_or_lt with rfl | hlt
    · exact hω
    · have hm_lt : M m₁ < M m₂ := (hM_Ioo m₁).2.trans_le
        (((by exact_mod_cast hlt : (m₁ : ℝ) + 1 ≤ m₂)).trans (hM_Ioo m₂).1.le)
      exact mem_cylEvent_iff.mpr fun k ↦
        Set.Icc_subset_Icc (neg_le_neg hm_lt.le) hm_lt.le (mem_cylEvent_iff.mp hω k)
  have hC_union : (⋃ N, C N) = Set.univ := by
    ext ω; simp only [C, mem_iUnion, mem_cylEvent_iff, mem_Icc, mem_univ, iff_true]
    obtain ⟨N, hN⟩ := exists_nat_gt (∑ k : Fin n, |X k ω|)
    exact ⟨N, fun k ↦ abs_le.mp (((Finset.single_le_sum (fun j _ ↦ abs_nonneg (X j ω))
      (Finset.mem_univ k)).trans hN.le).trans (hM_Ioo N).1.le)⟩
  refine iIndepFun_of_eventually_iIndepFun_cond hC_meas hC_mono hC_union fun N hPCN ↦ ?_
  have : IsProbabilityMeasure (P[|C N]) := cond_isProbabilityMeasure hPCN
  refine (iIndepFun_iff_condCov_Ici_eq_zero hX
    (memLp_two_cond_cylEvent_Icc (fun _ ↦ -M N) (fun _ ↦ M N) hX P)).mpr fun t hpos i j hij ↦ ?_
  let a : Fin n → ℝ := fun k ↦ max (-M N) (t k); let b : Fin n → ℝ := fun _ ↦ M N
  have hinter : C N ∩ cylEvent X (fun k ↦ Set.Ici (t k)) =
      cylEvent X (fun k ↦ Set.Icc (a k) (b k)) := by
    ext ω; simp only [C, a, b, mem_inter_iff, mem_cylEvent_iff, mem_Icc, mem_Ici, max_le_iff]
    exact ⟨fun ⟨h1, h2⟩ k ↦ ⟨⟨(h1 k).1, h2 k⟩, (h1 k).2⟩,
      fun h ↦ ⟨fun k ↦ ⟨(h k).1.1, (h k).2⟩, fun k ↦ (h k).1.2⟩⟩
  rw [cond_apply (hC_meas N), hinter] at hpos
  have hPab : P (cylEvent X (fun k ↦ Set.Icc (a k) (b k))) ≠ 0 := right_ne_zero_of_mul hpos
  have hab : ∀ k, a k < b k := fun k ↦ by
    refine (lt_trichotomy (a k) (b k)).resolve_right (fun h ↦ h.elim (fun heq ↦ ?_) fun hgt ↦ ?_)
    · have hsub : cylEvent X (fun l ↦ Set.Icc (a l) (b l)) ⊆ X k ⁻¹' {M N} := fun ω hω ↦ by
        have hmem := mem_cylEvent_iff.mp hω k; dsimp only [b] at heq hmem
        rwa [heq, Set.Icc_self] at hmem
      exact hPab (measure_mono_null hsub (not_not.mp fun h0 ↦
        hM_notMem N (Set.mem_iUnion.mpr ⟨k, h0⟩)))
    · have hsub : cylEvent X (fun l ↦ Set.Icc (a l) (b l)) = ∅ := by
        ext ω; simp only [mem_cylEvent_iff, mem_empty_iff_false, iff_false, not_forall]
        exact ⟨k, by rw [Set.Icc_eq_empty hgt.not_ge]; exact notMem_empty _⟩
      exact hPab (by simp [hsub])
  rw [cond_cond_eq_cond_inter (hC_meas N)
    (measurableSet_cylEvent hX fun _ ↦ measurableSet_Ici) P, hinter]
  exact hcov a b hab hPab i j hij

/-- Arbitrary measurable real random variables `X : Fin n → Ω → ℝ` on a probability space are
mutually independent if and only if the conditional correlation matrix equals the identity matrix
on every positive-probability compact-interval cylinder `cylEvent X (fun k ↦ Set.Icc (a k) (b k))`
with `∀ k, a k < b k`. -/
theorem iIndepFun_iff_condCorrMatrix_Icc_eq_one {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX : ∀ k, Measurable (X k)) :
    iIndepFun X P ↔ ∀ a b : Fin n → ℝ, (∀ k, a k < b k) →
      P (cylEvent X (fun k ↦ Set.Icc (a k) (b k))) ≠ 0 →
        condCorrMatrix X (cylEvent X (fun k ↦ Set.Icc (a k) (b k))) P = 1 := by
  rw [iIndepFun_iff_condCov_Icc_eq_zero hX]
  exact ⟨fun h a b hab hpos ↦ (condCorrMatrix_eq_one_iff_cov_eq_zero
      (memLp_two_cond_cylEvent_Icc a b hX P)).mpr (h a b hab hpos),
    fun h a b hab hpos ↦ (condCorrMatrix_eq_one_iff_cov_eq_zero
      (memLp_two_cond_cylEvent_Icc a b hX P)).mp (h a b hab hpos)⟩

end MultivariateTheorems

/-! ### 4. Mutual Independence from Pairwise Conditional Independence on Cylinders -/

section PairwiseConditionalIndependence

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- If measurable real random variables `X : Fin n → Ω → ℝ` on a probability space are pairwise
conditionally independent given every positive-probability compact-interval cylinder
`cylEvent X (fun k ↦ Set.Icc (a k) (b k))` with `∀ k, a k < b k`, then `X` is mutually
independent. -/
theorem iIndepFun_of_pairwise_cond_indepFun_Icc {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hpair : ∀ (a b : Fin n → ℝ), (∀ k, a k < b k) →
      P (cylEvent X (fun k ↦ Set.Icc (a k) (b k))) ≠ 0 →
      ∀ i j : Fin n, i ≠ j → X i ⟂ᵢ[P[|cylEvent X (fun k ↦ Set.Icc (a k) (b k))]] X j) :
    iIndepFun X P :=
  (iIndepFun_iff_condCov_Icc_eq_zero hX).mpr fun a b hab hpos i j hij ↦
    covariance_eq_zero_of_indepFun_measurable (hpair a b hab hpos i j hij) (hX i) (hX j)

/-- Equivalence between mutual independence of `X : Fin n → Ω → ℝ` and pairwise conditional
independence across all positive-probability compact-interval cylinders. -/
theorem iIndepFun_iff_pairwise_cond_indepFun_Icc {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX : ∀ k, Measurable (X k)) :
    iIndepFun X P ↔
      ∀ (a b : Fin n → ℝ), (∀ k, a k < b k) →
        P (cylEvent X (fun k ↦ Set.Icc (a k) (b k))) ≠ 0 →
        ∀ i j : Fin n, i ≠ j → X i ⟂ᵢ[P[|cylEvent X (fun k ↦ Set.Icc (a k) (b k))]] X j :=
  ⟨fun h _ _ _ hpos _ _ hij ↦
    (cond_cylEvent_of_iIndepFun h hX (fun _ ↦ measurableSet_Icc) hpos).indepFun hij,
    iIndepFun_of_pairwise_cond_indepFun_Icc hX⟩

/-- Eventwise conditional probability factorization form of pairwise conditional independence on
compact-interval cylinders: if `P[X_i ∈ A, X_j ∈ B | U] = P[X_i ∈ A | U] * P[X_j ∈ B | U]` for
all `i ≠ j`, Borel sets `A, B ⊆ ℝ`, and positive-probability compact-interval cylinders `U`, then
`X` is mutually independent. -/
theorem iIndepFun_of_pairwise_cond_prob_mul_Icc {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hpair : ∀ (a b : Fin n → ℝ), (∀ k, a k < b k) →
      P (cylEvent X (fun k ↦ Set.Icc (a k) (b k))) ≠ 0 →
      ∀ i j : Fin n, i ≠ j → ∀ (A B : Set ℝ), MeasurableSet A → MeasurableSet B →
        (P[|cylEvent X (fun k ↦ Set.Icc (a k) (b k))]) (X i ⁻¹' A ∩ X j ⁻¹' B) =
          (P[|cylEvent X (fun k ↦ Set.Icc (a k) (b k))]) (X i ⁻¹' A) *
            (P[|cylEvent X (fun k ↦ Set.Icc (a k) (b k))]) (X j ⁻¹' B)) :
    iIndepFun X P :=
  iIndepFun_of_pairwise_cond_indepFun_Icc hX fun a b hab hpos i j hij ↦
    (indepFun_iff_measure_inter_preimage_eq_mul).mpr (hpair a b hab hpos i j hij)

/-- Moment-free upper-tail cylinder theorem for pairwise conditional independence: if measurable
real random variables `X : Fin n → Ω → ℝ` are pairwise conditionally independent given every
positive-probability upper-tail cylinder `cylEvent X (fun k ↦ Set.Ici (t k))`, then `X` is
mutually independent without moment assumptions. -/
theorem iIndepFun_of_pairwise_cond_indepFun_Ici {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hpair : ∀ (t : Fin n → ℝ), P (cylEvent X (fun k ↦ Set.Ici (t k))) ≠ 0 →
      ∀ i j : Fin n, i ≠ j → X i ⟂ᵢ[P[|cylEvent X (fun k ↦ Set.Ici (t k))]] X j) :
    iIndepFun X P := by
  let Y : Fin n → Ω → ℝ := fun k ω ↦ Real.arctan (X k ω)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ Real.continuous_arctan.measurable.comp (hX k)
  have hY_Lp : ∀ k, MemLp (Y k) 2 P := fun k ↦
    MemLp.of_bound (hY_meas k).aestronglyMeasurable (Real.pi / 2) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
  have hY_indep : iIndepFun Y P := by
    refine (iIndepFun_iff_condCov_Ici_eq_zero hY_meas hY_Lp).mpr fun s hpos i j hij ↦ ?_
    let U : Set Ω := cylEvent Y (fun k ↦ Set.Ici (s k))
    have hU_meas : MeasurableSet U := measurableSet_cylEvent hY_meas fun _ ↦ measurableSet_Ici
    have hs_lt : ∀ k : Fin n, s k < Real.pi / 2 := fun k ↦ by
      refine lt_of_not_ge fun hge ↦ hpos ?_
      have hempty : U = ∅ := by
        ext ω; simp only [U, Y, mem_cylEvent_iff, mem_Ici, mem_empty_iff_false, iff_false,
          not_forall]
        exact ⟨k, not_le.mpr ((Real.arctan_lt_pi_div_two (X k ω)).trans_le hge)⟩
      simp [U, hempty]
    let tN (N : ℕ) (k : Fin n) : ℝ :=
      if -(Real.pi / 2) < s k then Real.tan (s k) else -(N : ℝ)
    let UN (N : ℕ) : Set Ω := cylEvent X (fun k ↦ Set.Ici (tN N k))
    have hUN_meas : ∀ N, MeasurableSet (UN N) := fun _ ↦
      measurableSet_cylEvent hX fun _ ↦ measurableSet_Ici
    have hUN_mono : Monotone UN := fun m₁ m₂ hm ω hω ↦ mem_cylEvent_iff.mpr fun k ↦ by
      have hk := mem_cylEvent_iff.mp hω k; dsimp only [tN] at hk ⊢
      by_cases hsk : -(Real.pi / 2) < s k
      · simp only [hsk, ↓reduceIte] at hk ⊢; exact hk
      · simp only [hsk, ↓reduceIte] at hk ⊢
        exact (neg_le_neg (by exact_mod_cast hm : (m₁ : ℝ) ≤ m₂)).trans hk
    have hUN_union : (⋃ N, UN N) = U := by
      ext ω; simp only [UN, U, Y, mem_iUnion, mem_cylEvent_iff, mem_Ici]
      refine ⟨fun ⟨N, hN⟩ k ↦ ?_, fun hω ↦ ?_⟩
      · have hk := hN k; dsimp only [tN] at hk
        by_cases hsk : -(Real.pi / 2) < s k
        · simp only [hsk, ↓reduceIte] at hk
          rw [← Real.arctan_tan hsk (hs_lt k)]; exact Real.arctan_mono hk
        · exact (not_lt.mp hsk).trans (Real.neg_pi_div_two_lt_arctan (X k ω)).le
      · obtain ⟨N, hN⟩ := exists_nat_ge (∑ k : Fin n, |X k ω|)
        refine ⟨N, fun k ↦ ?_⟩; dsimp only [tN]; split_ifs with hsk
        · have hk := hω k; rwa [← Real.arctan_tan hsk (hs_lt k), Real.arctan_le_arctan_iff] at hk
        · exact (neg_le_neg ((Finset.single_le_sum (fun l _ ↦ abs_nonneg (X l ω))
            (Finset.mem_univ k)).trans hN)).trans (neg_abs_le (X k ω))
    obtain ⟨hev_ne, ht_cond⟩ := tendsto_cond_measureReal_of_monotone P hUN_meas hU_meas hUN_mono
      hUN_union hpos
    have hYiYj : Y i ⟂ᵢ[P[|U]] Y j := by
      have : IsProbabilityMeasure (P[|U]) := cond_isProbabilityMeasure hpos
      rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
      have hev : (fun N ↦ (P[|UN N]).real (Y i ⁻¹' A ∩ Y j ⁻¹' B)) =ᶠ[atTop]
          fun N ↦ (P[|UN N]).real (Y i ⁻¹' A) * (P[|UN N]).real (Y j ⁻¹' B) := by
        filter_upwards [hev_ne] with N hPUN
        have hindN : Y i ⟂ᵢ[P[|UN N]] Y j := (hpair (tN N) hPUN i j hij).comp
          Real.continuous_arctan.measurable Real.continuous_arctan.measurable
        rw [measureReal_def, hindN.measure_inter_preimage_eq_mul A B hA hB, ENNReal.toReal_mul,
          ← measureReal_def, ← measureReal_def]
      exact eq_of_measureReal_eq_mul <| tendsto_nhds_unique (ht_cond (Y i ⁻¹' A ∩ Y j ⁻¹' B))
        (((ht_cond (Y i ⁻¹' A)).mul (ht_cond (Y j ⁻¹' B))).congr' hev.symm)
    exact covariance_eq_zero_of_indepFun_measurable hYiYj (hY_meas i) (hY_meas j)
  have hXY : (fun k ↦ Real.tan ∘ Y k) = X := by ext k ω; exact Real.tan_arctan (X k ω)
  simpa only [hXY] using hY_indep.comp (g := fun _ ↦ Real.tan) fun _ ↦
    (by rw [funext Real.tan_eq_sin_div_cos]
        exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable)

/-- Eventwise conditional probability factorization form of pairwise conditional independence on
upper-tail cylinders without moment assumptions. -/
theorem iIndepFun_of_pairwise_cond_prob_mul_Ici {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hpair : ∀ (t : Fin n → ℝ), P (cylEvent X (fun k ↦ Set.Ici (t k))) ≠ 0 →
      ∀ i j : Fin n, i ≠ j → ∀ (A B : Set ℝ), MeasurableSet A → MeasurableSet B →
        (P[|cylEvent X (fun k ↦ Set.Ici (t k))]) (X i ⁻¹' A ∩ X j ⁻¹' B) =
          (P[|cylEvent X (fun k ↦ Set.Ici (t k))]) (X i ⁻¹' A) *
            (P[|cylEvent X (fun k ↦ Set.Ici (t k))]) (X j ⁻¹' B)) :
    iIndepFun X P :=
  iIndepFun_of_pairwise_cond_indepFun_Ici hX fun t hpos i j hij ↦
    (indepFun_iff_measure_inter_preimage_eq_mul).mpr (hpair t hpos i j hij)

/-- Moment-free lower-tail cylinder theorem for pairwise conditional independence: if measurable
real random variables `X : Fin n → Ω → ℝ` are pairwise conditionally independent given every
positive-probability lower-tail cylinder `cylEvent X (fun k ↦ Set.Iic (t k))`, then `X` is
mutually independent without moment assumptions. -/
theorem iIndepFun_of_pairwise_cond_indepFun_Iic {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hpair : ∀ (t : Fin n → ℝ), P (cylEvent X (fun k ↦ Set.Iic (t k))) ≠ 0 →
      ∀ i j : Fin n, i ≠ j → X i ⟂ᵢ[P[|cylEvent X (fun k ↦ Set.Iic (t k))]] X j) :
    iIndepFun X P := by
  have hneg : iIndepFun (fun k ↦ -X k) P := by
    refine iIndepFun_of_pairwise_cond_indepFun_Ici (fun k ↦ (hX k).neg) fun t hpos i j hij ↦ ?_
    have hcyl : cylEvent (fun k ↦ -X k) (fun k ↦ Set.Ici (t k)) =
        cylEvent X (fun k ↦ Set.Iic (-t k)) := by ext ω; simp [le_neg]
    rw [hcyl] at hpos ⊢
    exact (hpair (fun k ↦ -t k) hpos i j hij).comp measurable_neg measurable_neg
  simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using
    hneg.comp (g := fun _ ↦ Neg.neg) fun _ ↦ measurable_neg

end PairwiseConditionalIndependence

/-! ### 5. Joint Heavy-Tail and Mixed-Atom Three-Variable Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma measure_pi_cylEvent_ne_zero {n : ℕ} {μ : Measure ℝ} [SigmaFinite μ]
    {A : Fin n → Set ℝ} (hA : ∀ k, μ (A k) ≠ 0) :
    (Measure.pi fun _ : Fin n ↦ μ) (cylEvent (fun k (ω : Fin n → ℝ) ↦ ω k) A) ≠ 0 := by
  have hpi : cylEvent (fun k (ω : Fin n → ℝ) ↦ ω k) A = Set.pi Set.univ A := by ext ω; simp
  rw [hpi, Measure.pi_pi]; exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA k

private lemma pi_eval_hasLaw_and_iIndepFun {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ k : Fin n, Measurable fun ω : Fin n → ℝ ↦ ω k) ∧
      (∀ k : Fin n, HasLaw (fun ω : Fin n → ℝ ↦ ω k) μ (Measure.pi fun _ : Fin n ↦ μ)) ∧
      iIndepFun (fun (k : Fin n) (ω : Fin n → ℝ) ↦ ω k) (Measure.pi fun _ : Fin n ↦ μ) :=
  ⟨fun k ↦ measurable_pi_apply k,
    fun k ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) k).hasLaw,
    iIndepFun_pi (X := fun _ : Fin n ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id⟩

/-- Heavy-tailed standard Cauchy three-variable witness: three mutually independent standard
Cauchy random variables on `Fin 3 → ℝ` have full support `ℝ`, lack finite first absolute moments
(`∀ k, ¬ Integrable (X k) P`), assign positive probability to every non-degenerate compact
cylinder `[a 0, b 0] × [a 1, b 1] × [a 2, b 2]`, and jointly satisfy the moment-free
compact-cylinder conditional correlation matrix, off-diagonal covariance, and pairwise conditional
independence characterizations. -/
theorem exists_cauchy_triple_condCorrMatrix_Icc_witness :
    ∃ (P : Measure (Fin 3 → ℝ)) (X : Fin 3 → (Fin 3 → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ (∀ k, Measurable (X k)) ∧
      (∀ k, HasLaw (X k) (cauchyMeasure 0 1) P) ∧ (∀ k, (P.map (X k)).support = Set.univ) ∧
      (∀ k, ¬ Integrable (X k) P) ∧ iIndepFun X P ∧
      (∀ a b : Fin 3 → ℝ, (∀ k, a k < b k) → P (cylEvent X (fun k ↦ Set.Icc (a k) (b k))) ≠ 0) ∧
      (∀ a b : Fin 3 → ℝ, (∀ k, a k < b k) →
        condCorrMatrix X (cylEvent X (fun k ↦ Set.Icc (a k) (b k))) P = 1 ∧
        ∀ i j : Fin 3, i ≠ j → X i ⟂ᵢ[P[|cylEvent X (fun k ↦ Set.Icc (a k) (b k))]] X j ∧
          cov[X i, X j; P[|cylEvent X (fun k ↦ Set.Icc (a k) (b k))]] = 0) := by
  let μ : Measure ℝ := cauchyMeasure 0 1
  let P : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ μ
  let X : Fin 3 → (Fin 3 → ℝ) → ℝ := fun k ω ↦ ω k
  obtain ⟨hX_meas, hX_law, hindep⟩ := pi_eval_hasLaw_and_iIndepFun (n := 3) μ
  have hsupp_μ : μ.support = Set.univ := by
    simpa only [one_ne_zero, ↓reduceIte] using TauCeti.Probability.support_cauchyMeasure 0 1
  have hnot_int_μ : ¬ Integrable id μ :=
    TauCeti.Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero
  have hnot_int : ∀ k, ¬ Integrable (X k) P := fun k h ↦ hnot_int_μ <| (hX_law k).map_eq ▸
    (integrable_map_measure aestronglyMeasurable_id (hX_meas k).aemeasurable).mpr h
  have hcyl_pos : ∀ a b : Fin 3 → ℝ, (∀ k, a k < b k) →
      P (cylEvent X (fun k ↦ Set.Icc (a k) (b k))) ≠ 0 := fun a b hab ↦
    measure_pi_cylEvent_ne_zero fun k h0 ↦ by
      have hsub := Measure.subset_compl_support_of_isOpen isOpen_Ioo
        (measure_mono_null Set.Ioo_subset_Icc_self h0)
      rw [hsupp_μ, Set.compl_univ] at hsub
      obtain ⟨x, hx⟩ := Set.nonempty_Ioo.mpr (hab k); exact hsub hx
  refine ⟨P, X, inferInstance, hX_meas, hX_law,
    fun k ↦ congrArg Measure.support (hX_law k).map_eq |>.trans hsupp_μ, hnot_int, hindep,
    hcyl_pos, fun a b hab ↦ ⟨(iIndepFun_iff_condCorrMatrix_Icc_eq_one hX_meas).mp hindep a b hab
      (hcyl_pos a b hab), fun i j hij ↦
      ⟨(iIndepFun_iff_pairwise_cond_indepFun_Icc hX_meas).mp hindep a b hab (hcyl_pos a b hab)
        i j hij,
      (iIndepFun_iff_condCov_Icc_eq_zero hX_meas).mp hindep a b hab (hcyl_pos a b hab) i j hij⟩⟩⟩

/-- Mixed discrete-continuous three-variable tail witness: three mutually independent random
variables with law `mixedAtomUniformMeasure` on `Fin 3 → ℝ` have atoms (`¬ NullSingletonClass`),
nontrivial support `[0, 1]`, finite second moments (`MemLp · 2 P`), positive probability on the
atom upper-tail cylinder `[1 / 2, ∞)³`, and jointly satisfy both the compact-interval and
upper-tail conditional correlation matrix and covariance characterizations of mutual
independence. -/
theorem exists_mixedAtom_triple_condCorrMatrix_Ici_witness :
    ∃ (P : Measure (Fin 3 → ℝ)) (X : Fin 3 → (Fin 3 → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ (∀ k, Measurable (X k)) ∧
      (∀ k, HasLaw (X k) mixedAtomUniformMeasure P) ∧
      (∀ k, ¬ NullSingletonClass (P.map (X k))) ∧ (∀ k, (P.map (X k)).support.Nontrivial) ∧
      (∀ k, MemLp (X k) 2 P) ∧ iIndepFun X P ∧ P (cylEvent X (fun _ ↦ Set.Ici (1 / 2))) ≠ 0 ∧
      (∀ a b : Fin 3 → ℝ, (∀ k, a k < b k) → P (cylEvent X (fun k ↦ Set.Icc (a k) (b k))) ≠ 0 →
        condCorrMatrix X (cylEvent X (fun k ↦ Set.Icc (a k) (b k))) P = 1) ∧
      (∀ t : Fin 3 → ℝ, P (cylEvent X (fun k ↦ Set.Ici (t k))) ≠ 0 →
        condCorrMatrix X (cylEvent X (fun k ↦ Set.Ici (t k))) P = 1 ∧
        ∀ i j : Fin 3, i ≠ j → cov[X i, X j; P[|cylEvent X (fun k ↦ Set.Ici (t k))]] = 0) := by
  let μ : Measure ℝ := mixedAtomUniformMeasure
  let P : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ μ
  let X : Fin 3 → (Fin 3 → ℝ) → ℝ := fun k ω ↦ ω k
  obtain ⟨hX_meas, hX_law, hindep⟩ := pi_eval_hasLaw_and_iIndepFun (n := 3) μ
  have hμ_Lp : MemLp id 2 μ := MemLp.of_bound aestronglyMeasurable_id 1 <| by
    filter_upwards [μ.support_mem_ae] with x hx
    rw [support_mixedAtomUniformMeasure] at hx
    rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
  have hX_Lp : ∀ k, MemLp (X k) 2 P := fun k ↦
    (memLp_map_measure_iff aestronglyMeasurable_id (hX_meas k).aemeasurable).mp
      ((hX_law k).map_eq.symm ▸ hμ_Lp)
  have hhalf_pos : P (cylEvent X (fun _ ↦ Set.Ici (1 / 2))) ≠ 0 :=
    measure_pi_cylEvent_ne_zero fun _ h0 ↦ mixedAtomUniformMeasure_singleton_half_ne_zero
      (measure_mono_null (Set.singleton_subset_iff.mpr (le_rfl : (1 / 2 : ℝ) ∈ Set.Ici (1 / 2)))
        h0)
  refine ⟨P, X, inferInstance, hX_meas, hX_law,
    fun k ↦ (hX_law k).map_eq.symm ▸ not_nullSingletonClass_mixedAtomUniformMeasure,
    fun k ↦ (hX_law k).map_eq.symm ▸ nontrivial_support_mixedAtomUniformMeasure,
    hX_Lp, hindep, hhalf_pos, (iIndepFun_iff_condCorrMatrix_Icc_eq_one hX_meas).mp hindep,
    fun t hpos ↦ ⟨(iIndepFun_iff_condCorrMatrix_Ici_eq_one hX_meas hX_Lp).mp hindep t hpos,
      (iIndepFun_iff_condCov_Ici_eq_zero hX_meas hX_Lp).mp hindep t hpos⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2406_01849
