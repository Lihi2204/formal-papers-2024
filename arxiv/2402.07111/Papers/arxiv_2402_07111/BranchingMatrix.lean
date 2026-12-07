module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Serik Sagitov, Lotta Eriksson, and Marija Cvijovic, "A multitype Galton-Watson model for
rejuvenating cells", arXiv:2402.07111, https://arxiv.org/abs/2402.07111v2. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2402_07111.MarkovChain
public import PaperLib.Probability.BranchingProcess.MultitypeSubstitution

/-!
# Multitype Galton–Watson Branching Process and Mean Offspring Matrix

This module constructs the multitype Galton–Watson cell-population process `Z_t` over the
non-senescent biological ages `Fin n = {0, ..., n - 1}`, relates its offspring distribution and
mean matrix `M` to `ProbabilityTheory.offspringMeanMatrix` and
`ProbabilityTheory.IsStochasticSubstitutionProcess`, establishes the expected population vector
formula `E[Z_t] = Z_0 M^t`, and specializes `M` to the `(m, α)`-case.

## Main declarations

* `Papers.arxiv_2402_07111.offspringTypeMap` and
  `Papers.arxiv_2402_07111.offspringPMF`: offspring count vector on `Fin n` and its
  single-mother offspring distribution induced by `stepJointPMF`.
* `Papers.arxiv_2402_07111.GWSample`,
  `Papers.arxiv_2402_07111.gwMeasure`,
  `Papers.arxiv_2402_07111.gwFiltration`, and
  `Papers.arxiv_2402_07111.gwProcess`: canonical realization of the multitype
  Galton–Watson process `Z_t`, satisfying `gwProcess_isStochasticSubstitutionProcess`.
* `Papers.arxiv_2402_07111.meanMatrix`,
  `Papers.arxiv_2402_07111.meanMatrix_nonneg`,
  `Papers.arxiv_2402_07111.meanMatrix_symm_prob`,
  `Papers.arxiv_2402_07111.meanMatrix_eq_offspringMeanMatrix`,
  `Papers.arxiv_2402_07111.integral_dotProduct_gwProcess_eq`,
  `Papers.arxiv_2402_07111.expectedPopulationSize_eq_pow`, and
  `Papers.arxiv_2402_07111.expectedTotalPopulationSize_single_eq_pow`: the mean offspring matrix
  `M_{ij} = Q_{ij} + R_{ij}(p) + R_{ij}(1 - p)` and exact matrix-power formula for `E[Z_t | Z_0]`.
* `Papers.arxiv_2402_07111.meanMatrixMA`,
  `Papers.arxiv_2402_07111.meanMatrixMA_of_lt`,
  `Papers.arxiv_2402_07111.meanMatrixMA_of_ge`,
  `Papers.arxiv_2402_07111.meanMatrixMA_of_lt_col`, and
  `Papers.arxiv_2402_07111.counterexample_expectedPopulationSize_transpose`: the `(m, α)`-case
  mean matrix and intended-domain witness for the transpose convention in `\eqref{Zt}`.

## Source correspondence

Formalizes `\label{Zt}`, and `\label{muv}` of `arXiv:2402.07111`.

## Formalization Notes

* In `\eqref{Zt}` (line 323 of `arXiv:2402.07111v2`), the paper writes
  `\mathrm{E}(\boldsymbol{Z}_t \mid \boldsymbol{Z}_0) = \mathbb{M}^t \boldsymbol{Z}_0^\intercal`
  while defining `M_{ij} = \mathrm{E}(1_{\{\xi_1=j\}} + 1_{\{\eta_1=j\}} \mid \xi_0 = i)`. With
  row index `i` for the parent and column index `j` for the offspring, the true expectation of the
  row vector `\boldsymbol{Z}_t` is `\boldsymbol{Z}_0 \mathbb{M}^t` (equivalently
  `(\mathbb{M}^\intercal)^t \boldsymbol{Z}_0^\intercal` in column form), proved in
  `expectedPopulationSize_eq_pow`. The right-multiplication formula
  `\mathbb{M}^t \boldsymbol{Z}_0^\intercal` differs when `\mathbb{M}` is asymmetric, witnessed
  at `(n, m, p, α) = (3, 1, 1/2, 2)` by `counterexample_expectedPopulationSize_transpose`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix Topology unitInterval

namespace Papers.arxiv_2402_07111
/-! ### Galton–Watson Branching Process and Mean Matrix -/

section GaltonWatsonProcess

/-- Map a mother–daughter transition outcome `(ξ₁, η₁) : Fin (n + 1) × Fin (n + 2)` to the
vector of non-senescent offspring counts on `Fin n = {0, ..., n - 1}`. -/
def offspringTypeMap (n : ℕ) (x : Fin (n + 1) × Fin (n + 2)) : Fin n → ℕ :=
  fun j ↦ (if x.1.1 = j.1 then 1 else 0) + (if x.2.1 = j.1 then 1 else 0)

lemma offspringTypeMap_def (n : ℕ) (x : Fin (n + 1) × Fin (n + 2)) :
    offspringTypeMap n x =
      fun j ↦ (if x.1.1 = j.1 then 1 else 0) + (if x.2.1 = j.1 then 1 else 0) :=
  rfl

@[simp, grind =]
lemma offspringTypeMap_apply (n : ℕ) (x : Fin (n + 1) × Fin (n + 2)) (j : Fin n) :
    offspringTypeMap n x j = (if x.1.1 = j.1 then 1 else 0) + (if x.2.1 = j.1 then 1 else 0) :=
  rfl

/-- Offspring distribution of a single non-senescent mother cell of biological age `i : Fin n`,
pushing forward `stepJointPMF n q p b i.castSucc` along `offspringTypeMap n`. -/
noncomputable def offspringPMF (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i : Fin n) :
    PMF (Fin n → ℕ) :=
  (stepJointPMF n q p b i.castSucc).map (offspringTypeMap n)

lemma offspringPMF_def (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i : Fin n) :
    offspringPMF n q p b i = (stepJointPMF n q p b i.castSucc).map (offspringTypeMap n) :=
  rfl

/-- Canonical sample space for the `n`-type Galton–Watson process with mother–daughter choices in
`Fin (n + 1) × Fin (n + 2)`. -/
abbrev GWSample (n : ℕ) : Type :=
  CanonicalSubstSample (Fin n) (fun _ ↦ Fin (n + 1) × Fin (n + 2))

/-- Canonical product probability measure for the multitype Galton–Watson process driven by
`(n, q, p, b)`. -/
noncomputable def gwMeasure (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) : Measure (GWSample n) :=
  canonicalSubstMeasure fun i : Fin n ↦ stepJointPMF n q p b i.castSucc

lemma gwMeasure_def (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    gwMeasure n q p b =
      canonicalSubstMeasure fun i : Fin n ↦ stepJointPMF n q p b i.castSucc :=
  rfl

/-- `gwMeasure` is a probability measure on `GWSample n`. -/
instance instIsProbabilityMeasureGWMeasure (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    IsProbabilityMeasure (gwMeasure n q p b) := by
  rw [gwMeasure_def]; infer_instance

/-- Natural generation filtration for the multitype Galton–Watson process on `GWSample n`. -/
noncomputable def gwFiltration (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (GWSample n)) :=
  canonicalSubstFiltration fun _ : Fin n ↦ Fin (n + 1) × Fin (n + 2)

lemma gwFiltration_def (n : ℕ) :
    gwFiltration n = canonicalSubstFiltration fun _ : Fin n ↦ Fin (n + 1) × Fin (n + 2) :=
  rfl

/-- Genuine multitype Galton–Watson process `Z_t = (Z_t(0), ..., Z_t(n - 1))` started from initial
population vector `z₀ : Fin n → ℕ`, realized via `ProbabilityTheory.canonicalSubstProcess`. -/
noncomputable def gwProcess (n : ℕ) (z₀ : Fin n → ℕ) : ℕ → GWSample n → (Fin n → ℕ) :=
  canonicalSubstProcess (fun _ : Fin n ↦ offspringTypeMap n) z₀

lemma gwProcess_def (n : ℕ) (z₀ : Fin n → ℕ) :
    gwProcess n z₀ = canonicalSubstProcess (fun _ : Fin n ↦ offspringTypeMap n) z₀ :=
  rfl

@[simp, grind =]
lemma gwProcess_zero (n : ℕ) (z₀ : Fin n → ℕ) (ω : GWSample n) :
    gwProcess n z₀ 0 ω = z₀ :=
  rfl

@[simp, grind =]
lemma gwProcess_succ (n : ℕ) (z₀ : Fin n → ℕ) (t : ℕ) (ω : GWSample n) :
    gwProcess n z₀ (t + 1) ω =
      canonicalSubstStep (fun _ : Fin n ↦ offspringTypeMap n) t (gwProcess n z₀ t ω) ω :=
  rfl

/-- `gwProcess` is a genuine multitype stochastic substitution process adapted to `gwFiltration n`
under `gwMeasure n q p b`. -/
theorem gwProcess_isStochasticSubstitutionProcess (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (z₀ : Fin n → ℕ) :
    IsStochasticSubstitutionProcess (gwFiltration n) (gwMeasure n q p b)
      (fun i : Fin n ↦ stepJointPMF n q p b i.castSucc) (fun _ : Fin n ↦ offspringTypeMap n)
      (gwProcess n z₀) :=
  isStochasticSubstitutionProcess_canonicalSubstProcess
    (fun i : Fin n ↦ stepJointPMF n q p b i.castSucc)
    (fun _ : Fin n ↦ offspringTypeMap n) z₀

/-- Mean offspring matrix `M = (M_{ij})_{i,j=0}^{n-1}` defined by
`M_{ij} = Q_{ij} + R_{ij}(p) + R_{ij}(1 - p)`. -/
noncomputable def meanMatrix (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ noDivProb n q p b i.castSucc j.castSucc +
    divProb n q p b i.castSucc j.castSucc +
    divProb n q (unitInterval.symm p) b i.castSucc j.castSucc

lemma meanMatrix_def (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    meanMatrix n q p b =
      fun i j ↦ noDivProb n q p b i.castSucc j.castSucc +
        divProb n q p b i.castSucc j.castSucc +
        divProb n q (unitInterval.symm p) b i.castSucc j.castSucc :=
  rfl

@[simp, grind =]
lemma meanMatrix_apply (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin n) :
    meanMatrix n q p b i j =
      noDivProb n q p b i.castSucc j.castSucc +
        divProb n q p b i.castSucc j.castSucc +
        divProb n q (unitInterval.symm p) b i.castSucc j.castSucc :=
  rfl

/-- Every entry of `meanMatrix n q p b` is nonnegative. -/
theorem meanMatrix_nonneg (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin n) :
    0 ≤ meanMatrix n q p b i j := by
  rw [meanMatrix_apply, noDivProb_def, divProb_def, divProb_def]
  exact add_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg

private lemma noDivProb_symm_prob (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) (i j : Fin n) :
    noDivProb n q (unitInterval.symm p) b i.castSucc j.castSucc =
      noDivProb n q p b i.castSucc j.castSucc := by
  have hj : j.castSucc.1 < n := j.2
  have hi : i.castSucc.1 < n := i.2
  by_cases hij : i.1 ≤ j.1
  · exact (prop_MC_le q (unitInterval.symm p) b hij hj).1.trans
      (prop_MC_le q p b hij hj).1.symm
  · have hji : j.castSucc.1 < i.castSucc.1 := by simp only [Fin.val_castSucc]; omega
    exact (prop_MC_lt q (unitInterval.symm p) b hji hi).1.trans
      (prop_MC_lt q p b hji hi).1.symm

/-- Symmetry of the mean offspring matrix around `p = 1/2`: replacing `p` by `1 - p` leaves
`meanMatrix` unchanged. -/
theorem meanMatrix_symm_prob (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    meanMatrix n q (unitInterval.symm p) b = meanMatrix n q p b := by
  ext i j
  rw [meanMatrix_apply, meanMatrix_apply, noDivProb_symm_prob, unitInterval.symm_symm]
  ring

private lemma stepGivenInflowPMF_eq (n m : ℕ) (p : I) (b : ℕ → I) :
    stepGivenInflowPMF n m p b =
      (bernoulliMeasure true false (b m)).toPMF.bind fun div ↦
        if div then
          (binomial m p).toPMF.map fun B ↦ (capFin n B, capDaughterFin n (m - B))
        else
          PMF.pure (capFin n m, Fin.last (n + 1)) :=
  rfl

private lemma stepGivenInflowPMF_symm_prob (n m : ℕ) (p : I) (b : ℕ → I)
    (ξ η : Fin (n + 1)) :
    stepGivenInflowPMF n m (unitInterval.symm p) b (η, ξ.castSucc) =
      stepGivenInflowPMF n m p b (ξ, η.castSucc) := by
  classical
  rw [stepGivenInflowPMF_eq, stepGivenInflowPMF_eq, PMF.bind_apply, PMF.bind_apply,
    tsum_fintype, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool]
  have hpure (x z : Fin (n + 1)) :
      PMF.pure (capFin n m, Fin.last (n + 1)) (x, z.castSucc) = 0 := by
    rw [PMF.pure_apply]
    refine ite_eq_right fun h ↦ ?_
    have hv := congrArg (fun w : Fin (n + 2) ↦ w.1) (Prod.mk.inj h).2
    simp only [Fin.val_castSucc, Fin.val_last] at hv
    omega
  rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true, hpure, mul_zero, add_zero,
    ite_eq_left rfl, ite_eq_right Bool.false_ne_true, hpure, mul_zero, add_zero]
  congr 1
  rw [PMF.map_apply, PMF.map_apply]
  have hbinom_zero (r : I) {B : ℕ} (hB : m < B) : (binomial m r).toPMF B = 0 := by
    rw [Measure.toPMF_apply, binomial_singleton, Nat.choose_eq_zero_of_lt hB]; simp
  rw [tsum_eq_sum (s := Finset.range (m + 1)) fun B hB ↦ by
      have hgt : m < B := by simp only [Finset.mem_range, not_lt] at hB; omega
      simp [hbinom_zero (unitInterval.symm p) hgt],
    tsum_eq_sum (s := Finset.range (m + 1)) fun B hB ↦ by
      have hgt : m < B := by simp only [Finset.mem_range, not_lt] at hB; omega
      simp [hbinom_zero p hgt],
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hBm : B ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hB)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hBm]
  have hmass :
      (binomial m (unitInterval.symm p)).toPMF (m - B) = (binomial m p).toPMF B := by
    rw [Measure.toPMF_apply, Measure.toPMF_apply, binomial_singleton, binomial_singleton,
      Nat.choose_symm hBm, Nat.sub_sub_self hBm, unitInterval.coe_symm_eq, sub_sub_cancel]
    exact congrArg ENNReal.ofReal (by ring)
  have heq_iff :
      (η, ξ.castSucc) = (capFin n (m - B), capDaughterFin n B) ↔
        (ξ, η.castSucc) = (capFin n B, capDaughterFin n (m - B)) := by
    simp only [Prod.mk.injEq, Fin.ext_iff, val_capFin, val_capDaughterFin, Fin.val_castSucc]
    tauto
  by_cases hcond : (ξ, η.castSucc) = (capFin n B, capDaughterFin n (m - B))
  · rw [ite_eq_left (heq_iff.mpr hcond), ite_eq_left hcond, hmass]
  · rw [ite_eq_right (fun h ↦ hcond (heq_iff.mp h)), ite_eq_right hcond]

private lemma stepJointPMF_symm_prob (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (i : Fin n) (ξ η : Fin (n + 1)) :
    stepJointPMF n q (unitInterval.symm p) b i.castSucc (η, ξ.castSucc) =
      stepJointPMF n q p b i.castSucc (ξ, η.castSucc) := by
  have hi : i.castSucc.1 < n := i.2
  rw [stepJointPMF_of_lt q (unitInterval.symm p) b hi, stepJointPMF_of_lt q p b hi,
    PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun k ↦ congrArg _ ?_
  simpa only [Fin.val_castSucc] using stepGivenInflowPMF_symm_prob n (i.1 + k) p b ξ η

/-- Exact agreement between `meanMatrix n q p b` and `ProbabilityTheory.offspringMeanMatrix` for
the single-mother offspring distribution `stepJointPMF` pushed forward by `offspringTypeMap`. -/
theorem meanMatrix_eq_offspringMeanMatrix (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I) :
    meanMatrix n q p b =
      offspringMeanMatrix (fun i : Fin n ↦ stepJointPMF n q p b i.castSucc)
        (fun _ : Fin n ↦ offspringTypeMap n) := by
  classical
  ext i j
  rw [meanMatrix_apply, offspringMeanMatrix_apply]
  have hsplit :
      (∑ x : Fin (n + 1) × Fin (n + 2),
        (stepJointPMF n q p b i.castSucc x).toReal * (offspringTypeMap n x j : ℝ)) =
      (∑ x : Fin (n + 1) × Fin (n + 2),
        (stepJointPMF n q p b i.castSucc x).toReal *
          (if x.1.1 = j.1 then (1 : ℝ) else 0)) +
      (∑ x : Fin (n + 1) × Fin (n + 2),
        (stepJointPMF n q p b i.castSucc x).toReal *
          (if x.2.1 = j.1 then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [offspringTypeMap_apply]
    push_cast
    ring
  have hfst :
      (∑ x : Fin (n + 1) × Fin (n + 2),
        (stepJointPMF n q p b i.castSucc x).toReal * (if x.1.1 = j.1 then (1 : ℝ) else 0)) =
      noDivProb n q p b i.castSucc j.castSucc + divProb n q p b i.castSucc j.castSucc := by
    rw [Fintype.sum_prod_type]
    have hinner (ξ : Fin (n + 1)) :
        (∑ η : Fin (n + 2),
          (stepJointPMF n q p b i.castSucc (ξ, η)).toReal *
            (if ξ.1 = j.1 then (1 : ℝ) else 0)) =
        if ξ = j.castSucc then
          ∑ η : Fin (n + 2), (stepJointPMF n q p b i.castSucc (j.castSucc, η)).toReal
        else 0 := by
      by_cases hξ : ξ = j.castSucc
      · subst hξ; simp
      · have hne : ξ.1 ≠ j.1 := fun heq ↦ hξ (Fin.ext heq)
        simp [hξ, hne]
    simp_rw [hinner]
    rw [Finset.sum_eq_single j.castSucc]
    · rw [ite_eq_left rfl, Fin.sum_univ_castSucc, divProb_eq_sum_pmf_toReal,
        noDivProb_eq_pmf_toReal, add_comm]
    · intro ξ _ hξ; exact ite_eq_right hξ
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsnd :
      (∑ x : Fin (n + 1) × Fin (n + 2),
        (stepJointPMF n q p b i.castSucc x).toReal * (if x.2.1 = j.1 then (1 : ℝ) else 0)) =
      divProb n q (unitInterval.symm p) b i.castSucc j.castSucc := by
    rw [Fintype.sum_prod_type_right]
    have hinner (η : Fin (n + 2)) :
        (∑ ξ : Fin (n + 1),
          (stepJointPMF n q p b i.castSucc (ξ, η)).toReal *
            (if η.1 = j.1 then (1 : ℝ) else 0)) =
        if η = j.castSucc.castSucc then
          ∑ ξ : Fin (n + 1),
            (stepJointPMF n q p b i.castSucc (ξ, j.castSucc.castSucc)).toReal
        else 0 := by
      by_cases hη : η = j.castSucc.castSucc
      · subst hη; simp
      · have hne : η.1 ≠ j.1 := fun heq ↦ hη (Fin.ext heq)
        simp [hη, hne]
    simp_rw [hinner]
    rw [Finset.sum_eq_single j.castSucc.castSucc]
    · rw [ite_eq_left rfl, divProb_eq_sum_pmf_toReal]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [stepJointPMF_symm_prob]
    · intro η _ hη; exact ite_eq_right hη
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsplit, hfst, hsnd]

private lemma integrable_dotProduct_gwProcess (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (z₀ : Fin n → ℕ) (t : ℕ) (w : Fin n → ℝ) :
    Integrable (fun ω ↦ ∑ j : Fin n, (gwProcess n z₀ t ω j : ℝ) * w j) (gwMeasure n q p b) := by
  have hproc := gwProcess_isStochasticSubstitutionProcess n q p b z₀
  have hzero : MemLp (fun ω ↦ ∑ i : Fin n, (gwProcess n z₀ 0 ω i : ℝ)) 1 (gwMeasure n q p b) := by
    simpa [gwProcess_zero] using
      (memLp_const (∑ i : Fin n, (z₀ i : ℝ)) : MemLp _ 1 (gwMeasure n q p b))
  have hmem := memLp_sum_of_memLp_zero hproc hzero t
  have hadapt : Measurable (gwProcess n z₀ t) :=
    (hproc.adapted t).mono ((gwFiltration n).le t) le_rfl
  have haes : AEStronglyMeasurable
      (fun ω ↦ ∑ j : Fin n, (gwProcess n z₀ t ω j : ℝ) * w j) (gwMeasure n q p b) :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_from_top.comp ((measurable_pi_apply j).comp hadapt)).mul_const (w j))
      |>.stronglyMeasurable.aestronglyMeasurable
  have hdom := (hmem.integrable le_rfl).const_mul (∑ j : Fin n, |w j|)
  refine hdom.mono' haes (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm (|w j|)]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ ↦ Nat.cast_nonneg (gwProcess n z₀ t ω k)) (Finset.mem_univ j))
    (abs_nonneg _)

/-- Expected linear functional `E[Z_t ⬝ᵥ w | Z_0 = z₀] = z₀ ⬝ᵥ (M ^ t *ᵥ w)` along the
multitype Galton–Watson process `gwProcess`. -/
theorem integral_dotProduct_gwProcess_eq (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (z₀ : Fin n → ℕ) (t : ℕ) (w : Fin n → ℝ) :
    ∫ ω, (∑ j : Fin n, (gwProcess n z₀ t ω j : ℝ) * w j) ∂(gwMeasure n q p b) =
      (fun i : Fin n ↦ (z₀ i : ℝ)) ⬝ᵥ (meanMatrix n q p b ^ t *ᵥ w) := by
  induction t generalizing w with
  | zero => simp [gwProcess_zero, dotProduct]
  | succ t ih =>
    have hproc := gwProcess_isStochasticSubstitutionProcess n q p b z₀
    have h1 : Integrable (fun ω ↦ ∑ j : Fin n, (gwProcess n z₀ (t + 1) ω j : ℝ) * w j)
        (gwMeasure n q p b) :=
      integrable_dotProduct_gwProcess n q p b z₀ (t + 1) w
    have hmean_eq (z : Fin n → ℕ) :
        (∑' y : Fin n → ℕ,
          (branchStepPMF (fun i : Fin n ↦ stepJointPMF n q p b i.castSucc)
            (fun _ : Fin n ↦ offspringTypeMap n) z y).toReal * (∑ j, (y j : ℝ) * w j)) =
        ∑ i : Fin n, (z i : ℝ) * (meanMatrix n q p b *ᵥ w) i := by
      rw [tsum_branchStepPMF_mul_dotProduct_eq_mulVec, ← meanMatrix_eq_offspringMeanMatrix]
    have h2 : Integrable (fun ω ↦ ∑' y : Fin n → ℕ,
        (branchStepPMF (fun i : Fin n ↦ stepJointPMF n q p b i.castSucc)
          (fun _ : Fin n ↦ offspringTypeMap n) (gwProcess n z₀ t ω) y).toReal *
          (∑ j, (y j : ℝ) * w j)) (gwMeasure n q p b) := by
      simpa only [hmean_eq] using
        integrable_dotProduct_gwProcess n q p b z₀ t (meanMatrix n q p b *ᵥ w)
    have hstep := setIntegral_comp_succ_eq hproc (B := Set.univ) MeasurableSet.univ
      (fun y : Fin n → ℕ ↦ ∑ j, (y j : ℝ) * w j) h1 h2
    simp only [setIntegral_univ] at hstep
    rw [hstep]
    simp_rw [hmean_eq]
    rw [ih (meanMatrix n q p b *ᵥ w), pow_succ, Matrix.mulVec_mulVec]

/-- Exact expected population vector formula `\label{Zt}`: for `gwProcess` started from `z₀`,
`E[Z_t(j)] = (z₀ ᵥ* M ^ t) j` (i.e. `((M ^ t)ᵀ *ᵥ z₀) j`), correcting the matrix-transpose
convention in `\eqref{Zt}` of `arXiv:2402.07111`. -/
theorem expectedPopulationSize_eq_pow (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (z₀ : Fin n → ℕ) (t : ℕ) (j : Fin n) :
    ∫ ω, (gwProcess n z₀ t ω j : ℝ) ∂(gwMeasure n q p b) =
      ((fun i : Fin n ↦ (z₀ i : ℝ)) ᵥ* meanMatrix n q p b ^ t) j := by
  classical
  let w : Fin n → ℝ := Pi.single j 1
  have h := integral_dotProduct_gwProcess_eq n q p b z₀ t w
  have hlhs :
      (fun ω ↦ ∑ k : Fin n, (gwProcess n z₀ t ω k : ℝ) * w k) =
        fun ω ↦ (gwProcess n z₀ t ω j : ℝ) := by
    ext ω
    rw [Finset.sum_eq_single j]
    · simp [w]
    · intro k _ hk; simp [w, Pi.single_eq_of_ne hk]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hrhs :
      (fun i : Fin n ↦ (z₀ i : ℝ)) ⬝ᵥ (meanMatrix n q p b ^ t *ᵥ w) =
        ((fun i : Fin n ↦ (z₀ i : ℝ)) ᵥ* meanMatrix n q p b ^ t) j := by
    rw [Matrix.dotProduct_mulVec]
    simp only [dotProduct, w]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [hlhs, hrhs] at h
  exact h

/-- Expected total population size at time `t` starting from a single cell of biological age `i`:
`∑ j, E[Z_t(j) | Z_0 = e_i] = ((M ^ t) *ᵥ 1) i`. -/
theorem expectedTotalPopulationSize_single_eq_pow (n : ℕ) (q : PMF ℕ) (p : I) (b : ℕ → I)
    (i : Fin n) (t : ℕ) :
    (∑ j : Fin n, ∫ ω, (gwProcess n (Pi.single i 1) t ω j : ℝ) ∂(gwMeasure n q p b)) =
      ((meanMatrix n q p b ^ t) *ᵥ 1) i := by
  classical
  have h := integral_dotProduct_gwProcess_eq n q p b (Pi.single i 1) t (1 : Fin n → ℝ)
  have hsum_int :
      (∑ j : Fin n, ∫ ω, (gwProcess n (Pi.single i 1) t ω j : ℝ) ∂(gwMeasure n q p b)) =
        ∫ ω, ∑ j : Fin n, (gwProcess n (Pi.single i 1) t ω j : ℝ) * (1 : Fin n → ℝ) j
          ∂(gwMeasure n q p b) := by
    rw [← integral_finsetSum _ fun j _ ↦ ?_]
    · congr 1; ext ω; simp
    · simpa [Pi.single_apply] using
        integrable_dotProduct_gwProcess n q p b (Pi.single i 1) t (Pi.single j 1)
  rw [hsum_int, h]
  simp only [dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

end GaltonWatsonProcess

/-! ### The `(m, α)`-Case Mean Matrix -/

section MeanMatrixMA

/-- Mean offspring matrix `\mathbb{M}` in the `(m, α)`-case. -/
noncomputable def meanMatrixMA (n m : ℕ) (p : I) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  meanMatrix n (PMF.pure m) p (divProbMAUnit n α)

lemma meanMatrixMA_def (n m : ℕ) (p : I) (α : ℝ) :
    meanMatrixMA n m p α = meanMatrix n (PMF.pure m) p (divProbMAUnit n α) :=
  rfl

@[simp, grind =]
lemma meanMatrixMA_apply (n m : ℕ) (p : I) (α : ℝ) (i j : Fin n) :
    meanMatrixMA n m p α i j = meanMatrix n (PMF.pure m) p (divProbMAUnit n α) i j :=
  rfl

/-- Every entry of `meanMatrixMA n m p α` is nonnegative. -/
theorem meanMatrixMA_nonneg (n m : ℕ) (p : I) (α : ℝ) (i j : Fin n) :
    0 ≤ meanMatrixMA n m p α i j :=
  meanMatrix_nonneg n (PMF.pure m) p (divProbMAUnit n α) i j

/-- Symmetry of `meanMatrixMA` in `p` around `p = 1/2`. -/
theorem meanMatrixMA_symm_prob (n m : ℕ) (p : I) (α : ℝ) :
    meanMatrixMA n m (unitInterval.symm p) α = meanMatrixMA n m p α :=
  meanMatrix_symm_prob n (PMF.pure m) p (divProbMAUnit n α)

/-- Explicit formula `\eqref{muv}` in the `(m, α)`-case for `0 ≤ α` and `i < n - m`. -/
theorem meanMatrixMA_of_lt {n m : ℕ} (p : I) {α : ℝ} (hα : 0 ≤ α) {i j : Fin n}
    (hi : i.1 < n - m) :
    meanMatrixMA n m p α i j =
      (if j.1 = i.1 + m then (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α else 0) +
        (1 - (((i.1 + m : ℕ) : ℝ) / (n : ℝ)) ^ α) *
          (binomWeight (i.1 + m) j.1 (p : ℝ) + binomWeight (i.1 + m) j.1 (1 - (p : ℝ))) := by
  have hi' : i.castSucc.1 < n - m := hi
  rw [meanMatrixMA_apply, meanMatrix_apply,
    ← noDivProbMA_def n m p α i.castSucc j.castSucc,
    ← divTransProbMA_def n m p α i.castSucc j.castSucc,
    ← divTransProbMA_def n m (unitInterval.symm p) α i.castSucc j.castSucc,
    noDivProbMA_of_lt p hα hi', divTransProbMA_of_lt p hα hi',
    divTransProbMA_of_lt (unitInterval.symm p) hα hi']
  simp only [Fin.val_castSucc, unitInterval.coe_symm_eq]
  ring

/-- For `0 ≤ α` and `n - m ≤ i`, row `i` of `meanMatrixMA` is identically `0`. -/
theorem meanMatrixMA_of_ge {n m : ℕ} (p : I) {α : ℝ} (hα : 0 ≤ α) {i j : Fin n}
    (hi : n - m ≤ i.1) :
    meanMatrixMA n m p α i j = 0 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  have htr1 : transProbMA n m p α i.castSucc j.castSucc = 0 :=
    transProbMA_eq_zero_of_ge_of_lt p hn hα hi j.2
  have htr2 : transProbMA n m (unitInterval.symm p) α i.castSucc j.castSucc = 0 :=
    transProbMA_eq_zero_of_ge_of_lt (unitInterval.symm p) hn hα hi j.2
  rw [transProbMA_eq_add] at htr1 htr2
  have hQnn : 0 ≤ noDivProbMA n m p α i.castSucc j.castSucc := by
    rw [noDivProbMA_def, noDivProb_def]; exact measureReal_nonneg
  have hR1nn : 0 ≤ divTransProbMA n m p α i.castSucc j.castSucc := by
    rw [divTransProbMA_def, divProb_def]; exact measureReal_nonneg
  have hQ2nn : 0 ≤ noDivProbMA n m (unitInterval.symm p) α i.castSucc j.castSucc := by
    rw [noDivProbMA_def, noDivProb_def]; exact measureReal_nonneg
  have hR2nn : 0 ≤ divTransProbMA n m (unitInterval.symm p) α i.castSucc j.castSucc := by
    rw [divTransProbMA_def, divProb_def]; exact measureReal_nonneg
  rw [meanMatrixMA_apply, meanMatrix_apply,
    ← noDivProbMA_def n m p α i.castSucc j.castSucc,
    ← divTransProbMA_def n m p α i.castSucc j.castSucc,
    ← divTransProbMA_def n m (unitInterval.symm p) α i.castSucc j.castSucc]
  linarith

/-- For `0 ≤ α` and `i + m < j`, entry `(i, j)` of `meanMatrixMA` is `0`. -/
theorem meanMatrixMA_of_lt_col {n m : ℕ} (p : I) {α : ℝ} (hα : 0 ≤ α) {i j : Fin n}
    (hij : i.1 + m < j.1) :
    meanMatrixMA n m p α i j = 0 := by
  by_cases hi : i.1 < n - m
  · rw [meanMatrixMA_of_lt p hα hi, ite_eq_right (by omega),
      binomWeight_of_gt hij, binomWeight_of_gt hij]
    ring
  · exact meanMatrixMA_of_ge p hα (not_lt.mp hi)

/-- Concrete intended-domain witness at `(n, m, p, α) = (3, 1, 1/2, 2)` showing that
`\mathbb{M} \boldsymbol{Z}_0^\intercal` differs from the true expectation
`\mathrm{E}[\boldsymbol{Z}_1 \mid \boldsymbol{Z}_0] = \boldsymbol{Z}_0 \mathbb{M}` in `\eqref{Zt}`
because `\mathbb{M}` is asymmetric. -/
theorem counterexample_expectedPopulationSize_transpose :
    let pHalf : I := ⟨1 / 2, by constructor <;> norm_num⟩
    let z₀ : Fin 3 → ℕ := Pi.single 0 1
    let M := meanMatrixMA 3 1 pHalf 2
    (∫ ω, (gwProcess 3 z₀ 1 ω 1 : ℝ) ∂(gwMeasure 3 (PMF.pure 1) pHalf (divProbMAUnit 3 2))) = 1 ∧
      (M *ᵥ (fun i : Fin 3 ↦ (z₀ i : ℝ))) 1 = 5 / 18 ∧
      (∫ ω, (gwProcess 3 z₀ 1 ω 1 : ℝ) ∂(gwMeasure 3 (PMF.pure 1) pHalf (divProbMAUnit 3 2))) ≠
        (M *ᵥ (fun i : Fin 3 ↦ (z₀ i : ℝ))) 1 := by
  intro pHalf z₀ M
  have hp : (pHalf : ℝ) = 1 / 2 := rfl
  have hexp :
      (∫ ω, (gwProcess 3 z₀ 1 ω 1 : ℝ) ∂(gwMeasure 3 (PMF.pure 1) pHalf (divProbMAUnit 3 2))) =
        1 := by
    rw [expectedPopulationSize_eq_pow, pow_one]
    have hM01 : meanMatrix 3 (PMF.pure 1) pHalf (divProbMAUnit 3 2) 0 1 = 1 := by
      rw [← meanMatrixMA_apply,
        meanMatrixMA_of_lt (n := 3) (m := 1) pHalf (α := 2) (by norm_num) (by decide)]
      simp only [Fin.val_zero, Fin.val_one, zero_add, ite_true, hp, Real.rpow_two]
      rw [binomWeight_of_le le_rfl, binomWeight_of_le le_rfl]
      norm_num
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, z₀, Pi.single_apply]
    norm_num
    exact hM01
  have hwrong : (M *ᵥ (fun i : Fin 3 ↦ (z₀ i : ℝ))) 1 = 5 / 18 := by
    have hM10 : meanMatrixMA 3 1 pHalf 2 1 0 = 5 / 18 := by
      rw [meanMatrixMA_of_lt (n := 3) (m := 1) pHalf (α := 2) (by norm_num) (by decide)]
      simp only [Fin.val_one, Fin.val_zero, hp, Real.rpow_two]
      rw [ite_eq_right (by decide), binomWeight_of_le (by decide), binomWeight_of_le (by decide)]
      norm_num
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, z₀, Pi.single_apply]
    norm_num
    exact hM10
  refine ⟨hexp, hwrong, ?_⟩
  rw [hexp, hwrong]
  norm_num

end MeanMatrixMA

end Papers.arxiv_2402_07111
