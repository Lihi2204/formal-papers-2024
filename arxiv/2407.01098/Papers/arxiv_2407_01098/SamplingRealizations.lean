module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassilis Kalantzis, Yuanzhe Xi, Lior
   Horesh, Yousef Saad, "Straggler-Tolerant Stationary Methods for Linear Systems",
   arXiv:2407.01098, https://arxiv.org/abs/2407.01098, DOI: https://doi.org/10.1137/24m1673346.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2407_01098.SamplingModel

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Canonical Sampling Realizations and Independent Matrix Products (`arXiv:2407.01098`)

Canonical probability-space realizations and expectation factorization for ordered products of
independent random matrices (`arXiv:2407.01098`):
1. Canonical finite-support PMF `uniformSubsetPairPMF` realizing `IsCondUniformSubset` for any
   cardinality distribution `p : PMF ℕ` supported on `[1, N]`.
2. Canonical i.i.d. infinite-product realization via `MeasureTheory.Measure.infinitePi`.
3. Measurability, integrability, and expectation factorization for right-to-left ordered products
   `revProd` of mutually independent integrable random matrices
   (`integral_matrixRevProd_of_iIndepFun`).

## Main declarations

- `Papers.arxiv_2407_01098.uniformSubsetPairPMF`,
  `Papers.arxiv_2407_01098.isCondUniformSubset_uniformSubsetPairPMF`,
  `Papers.arxiv_2407_01098.integral_fst_uniformSubsetPairPMF`.
- `Papers.arxiv_2407_01098.isCondUniformSubset_infinitePi_eval`,
  `Papers.arxiv_2407_01098.iIndepFun_infinitePi_eval`,
  `Papers.arxiv_2407_01098.identDistrib_infinitePi_eval`.
- `Papers.arxiv_2407_01098.measurable_matrixRevProd`,
  `Papers.arxiv_2407_01098.integrable_matrixRevProd_of_iIndepFun`,
  `Papers.arxiv_2407_01098.integral_matrixRevProd_of_iIndepFun`,
  `Papers.arxiv_2407_01098.integral_matrixRevProd_const_of_iIndepFun`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2407.01098`) Section 2
(`\label{def:one}`, lines 180–196), Section 3 (`\label{thm1}` product expectation factorization,
lines 509–526), and Section 4 (`\label{thm2}` block product expectation factorization,
lines 785–791).

## Formalization Notes

None in the results covered by this module.
-/

public section

namespace Papers.arxiv_2407_01098

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator BigOperators

section CanonicalRealizations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mem_uniformSubsetPairSupport_iff (x : ℕ × Finset ι) :
    x ∈ ((Finset.Icc 1 (Fintype.card ι)).biUnion fun t ↦
      ((Finset.univ : Finset ι).powersetCard t).map
        ⟨fun U ↦ (t, U), fun _ _ h ↦ by cases h; rfl⟩) ↔
      x.2.card = x.1 ∧ 1 ≤ x.1 ∧ x.1 ≤ Fintype.card ι := by
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨t, ⟨ht₁, ht₂⟩, U, hU, hxtU⟩
    rcases Prod.ext_iff.mp hxtU with ⟨rfl, rfl⟩
    exact ⟨hU, ht₁, ht₂⟩
  · rintro ⟨hcard, ht₁, ht₂⟩
    exact ⟨x.1, ⟨ht₁, ht₂⟩, x.2, hcard, rfl⟩

/-- Canonical joint PMF on `(T, S) : ℕ × Finset ι` realizing `IsCondUniformSubset` for any
distribution `p : PMF ℕ` supported on `[1, Fintype.card ι]`. -/
noncomputable def uniformSubsetPairPMF (p : PMF ℕ)
    (hp : ∀ t ∈ p.support, 1 ≤ t ∧ t ≤ Fintype.card ι) : PMF (ℕ × Finset ι) :=
  PMF.ofFinset
    (fun x ↦ if x.2.card = x.1 ∧ 1 ≤ x.1 ∧ x.1 ≤ Fintype.card ι then
      p x.1 * ((Fintype.card ι).choose x.1 : ℝ≥0∞)⁻¹ else 0)
    ((Finset.Icc 1 (Fintype.card ι)).biUnion fun t ↦
      ((Finset.univ : Finset ι).powersetCard t).map
        ⟨fun U ↦ (t, U), fun _ _ h ↦ by cases h; rfl⟩)
    (by
      let emb (t : ℕ) : Finset ι ↪ ℕ × Finset ι :=
        ⟨fun U ↦ (t, U), fun _ _ h ↦ by cases h; rfl⟩
      let f : ℕ → Finset (ℕ × Finset ι) := fun t ↦
        ((Finset.univ : Finset ι).powersetCard t).map (emb t)
      have hdisj : ((Finset.Icc 1 (Fintype.card ι) : Set ℕ)).PairwiseDisjoint f := by
        intro t₁ _ t₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx₁ hx₂
        rw [Finset.mem_map] at hx₁ hx₂
        rcases hx₁ with ⟨U₁, _, rfl⟩
        rcases hx₂ with ⟨U₂, _, h₂⟩
        exact hne (Prod.ext_iff.mp h₂).1.symm
      rw [Finset.sum_biUnion hdisj]
      have hinner :
          (∑ t ∈ Finset.Icc 1 (Fintype.card ι),
            ∑ x ∈ f t,
              (if x.2.card = x.1 ∧ 1 ≤ x.1 ∧ x.1 ≤ Fintype.card ι then
                p x.1 * ((Fintype.card ι).choose x.1 : ℝ≥0∞)⁻¹ else 0)) =
          ∑ t ∈ Finset.Icc 1 (Fintype.card ι), p t := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht_b := Finset.mem_Icc.mp ht
        dsimp only [f]
        rw [Finset.sum_map]
        have hconst : ∀ U ∈ (Finset.univ : Finset ι).powersetCard t,
            (if (emb t U).2.card = (emb t U).1 ∧ 1 ≤ (emb t U).1 ∧
                (emb t U).1 ≤ Fintype.card ι then
              p (emb t U).1 * ((Fintype.card ι).choose (emb t U).1 : ℝ≥0∞)⁻¹ else 0) =
              p t * ((Fintype.card ι).choose t : ℝ≥0∞)⁻¹ := fun U hU ↦ by
          change (if U.card = t ∧ 1 ≤ t ∧ t ≤ Fintype.card ι then
              p t * ((Fintype.card ι).choose t : ℝ≥0∞)⁻¹ else 0) =
            p t * ((Fintype.card ι).choose t : ℝ≥0∞)⁻¹
          simp [(Finset.mem_powersetCard.mp hU).2, ht_b.1, ht_b.2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, nsmul_eq_mul, mul_comm (p t), ← mul_assoc, ENNReal.mul_inv_cancel,
          one_mul]
        · exact Nat.cast_ne_zero.mpr (Nat.choose_pos ht_b.2).ne'
        · exact ENNReal.natCast_ne_top _
      rw [hinner]
      calc ∑ t ∈ Finset.Icc 1 (Fintype.card ι), p t
          = ∑' t : ℕ, p t := by
            refine (tsum_eq_sum (L := SummationFilter.unconditional _) fun t ht ↦ ?_).symm
            by_contra hpt
            exact ht (Finset.mem_Icc.mpr
              (hp t (not_not.mp ((PMF.apply_eq_zero_iff p t).not.mp hpt))))
        _ = 1 := p.tsum_coe)
    fun x hx ↦ by
      have hnot := (mem_uniformSubsetPairSupport_iff (ι := ι) x).not.mp hx
      simp [hnot]

@[simp, grind =]
theorem uniformSubsetPairPMF_apply (p : PMF ℕ)
    (hp : ∀ t ∈ p.support, 1 ≤ t ∧ t ≤ Fintype.card ι) (x : ℕ × Finset ι) :
    uniformSubsetPairPMF p hp x =
      if x.2.card = x.1 ∧ 1 ≤ x.1 ∧ x.1 ≤ Fintype.card ι then
        p x.1 * ((Fintype.card ι).choose x.1 : ℝ≥0∞)⁻¹ else 0 := by
  rfl

/-- Pushing forward `uniformSubsetPairPMF p hp` along `Prod.fst` recovers `p`. -/
@[simp]
theorem uniformSubsetPairPMF_map_fst (p : PMF ℕ)
    (hp : ∀ t ∈ p.support, 1 ≤ t ∧ t ≤ Fintype.card ι) :
    (uniformSubsetPairPMF p hp).map Prod.fst = p := by
  ext t
  rw [PMF.map_apply]
  by_cases ht : 1 ≤ t ∧ t ≤ Fintype.card ι
  · let emb : Finset ι ↪ ℕ × Finset ι := ⟨fun U ↦ (t, U), fun _ _ h ↦ Prod.ext_iff.mp h |>.2⟩
    refine (tsum_eq_sum (L := SummationFilter.unconditional _)
      (s := ((Finset.univ : Finset ι).powersetCard t).map emb) fun x hx ↦ ?_).trans ?_
    · simp only [Finset.mem_map, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        not_exists, not_and] at hx
      split_ifs with htx
      · subst htx
        simp only [uniformSubsetPairPMF_apply, ht.1, ht.2, and_true, ite_eq_right_iff]
        intro hcard
        exact (hx x.2 hcard rfl).elim
      · rfl
    · rw [Finset.sum_map]
      trans ∑ _U ∈ (Finset.univ : Finset ι).powersetCard t,
          p t * ((Fintype.card ι).choose t : ℝ≥0∞)⁻¹
      · refine Finset.sum_congr rfl fun U hU ↦ ?_
        have hcardU : U.card = t := (Finset.mem_powersetCard.mp hU).2
        have hemb : emb U = (t, U) := rfl
        rw [hemb]
        simp [uniformSubsetPairPMF_apply, hcardU, ht.1, ht.2]
      · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul,
          mul_comm (p t), ← mul_assoc, ENNReal.mul_inv_cancel, one_mul]
        · exact Nat.cast_ne_zero.mpr (Nat.choose_pos ht.2).ne'
        · exact ENNReal.natCast_ne_top _
  · have hpt : p t = 0 := by
      by_contra hne
      exact ht (hp t (not_not.mp ((PMF.apply_eq_zero_iff p t).not.mp hne)))
    rw [hpt, tsum_eq_zero_iff]
    intro x
    split_ifs with htx
    · subst htx
      simp [uniformSubsetPairPMF_apply, ht]
    · rfl

/-- The canonical joint PMF `(uniformSubsetPairPMF p hp).toMeasure` satisfies
`IsCondUniformSubset` for `(Prod.fst, Prod.snd)`. -/
theorem isCondUniformSubset_uniformSubsetPairPMF (p : PMF ℕ)
    (hp : ∀ t ∈ p.support, 1 ≤ t ∧ t ≤ Fintype.card ι) :
    IsCondUniformSubset (uniformSubsetPairPMF p hp).toMeasure Prod.fst Prod.snd := by
  classical
  rw [isCondUniformSubset_iff]
  refine ⟨measurable_fst, measurable_snd, ?_, ?_, ?_⟩
  · refine ae_iff.mpr ?_
    rw [PMF.toMeasure_apply_eq_tsum _ _, tsum_eq_zero_iff]
    intro x
    rw [Set.indicator_apply]
    split_ifs with hx
    · simp only [Set.mem_ofPred_eq, not_and, not_le] at hx
      by_cases h1 : 1 ≤ x.1
      · simp [uniformSubsetPairPMF_apply, (hx h1).not_ge]
      · simp [uniformSubsetPairPMF_apply, h1]
    · rfl
  · refine ae_iff.mpr ?_
    rw [PMF.toMeasure_apply_eq_tsum _ _, tsum_eq_zero_iff]
    intro x
    rw [Set.indicator_apply]
    split_ifs with hx
    · simp only [Set.mem_ofPred_eq] at hx
      simp [uniformSubsetPairPMF_apply, hx]
    · rfl
  · intro t U hU
    have hfst : (uniformSubsetPairPMF p hp).toMeasure (Prod.fst ⁻¹' {t}) = p t := by
      rw [← Measure.map_apply measurable_fst (MeasurableSet.singleton t),
        PMF.toMeasure_map Prod.fst (uniformSubsetPairPMF p hp) measurable_fst,
        uniformSubsetPairPMF_map_fst,
        PMF.toMeasure_apply_singleton p t (MeasurableSet.singleton t)]
    rw [hfst, PMF.toMeasure_apply_eq_tsum _ _,
      tsum_eq_single (t, U) (L := SummationFilter.unconditional _)]
    · by_cases ht : 1 ≤ t ∧ t ≤ Fintype.card ι
      · simp [uniformSubsetPairPMF_apply, hU, ht.1, ht.2, mul_comm]
      · have hpt : p t = 0 := by
          by_contra hne
          exact ht (hp t (not_not.mp ((PMF.apply_eq_zero_iff p t).not.mp hne)))
        simp [uniformSubsetPairPMF_apply, hpt, ht]
    · intro x hx
      rw [Set.indicator_apply]
      split_ifs with hmem
      · exact (hx (Prod.ext hmem.1 hmem.2)).elim
      · rfl

/-- Expectation of `Prod.fst` under `uniformSubsetPairPMF p hp` equals the expectation under `p`. -/
theorem integral_fst_uniformSubsetPairPMF (p : PMF ℕ)
    (hp : ∀ t ∈ p.support, 1 ≤ t ∧ t ≤ Fintype.card ι) :
    ∫ x : ℕ × Finset ι, (x.1 : ℝ) ∂(uniformSubsetPairPMF p hp).toMeasure =
      ∫ t : ℕ, (t : ℝ) ∂p.toMeasure := by
  have hmap := integral_map measurable_fst.aemeasurable
    (Measurable.of_discrete (f := fun t : ℕ ↦ (t : ℝ))).aestronglyMeasurable
    (μ := (uniformSubsetPairPMF p hp).toMeasure)
  rw [PMF.toMeasure_map Prod.fst (uniformSubsetPairPMF p hp) measurable_fst,
    uniformSubsetPairPMF_map_fst] at hmap
  exact hmap.symm

end CanonicalRealizations

section InfinitePiRealization

/-- Each coordinate `(fun ω ↦ ω k)` of `Measure.infinitePi (fun _ ↦ μ)` inherits
`IsCondUniformSubset` whenever `μ` satisfies `IsCondUniformSubset` for `(T, S)`. -/
theorem isCondUniformSubset_infinitePi_eval {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T : Ω → ℕ} {S : Ω → Finset ι}
    (h : IsCondUniformSubset μ T S) (k : ℕ) :
    IsCondUniformSubset (Measure.infinitePi fun _ : ℕ ↦ μ)
      (fun ω ↦ T (ω k)) (fun ω ↦ S (ω k)) := by
  let P : Measure (ℕ → Ω) := Measure.infinitePi fun _ : ℕ ↦ μ
  change IsCondUniformSubset P (fun ω ↦ T (ω k)) (fun ω ↦ S (ω k))
  have hk_meas : Measurable (fun ω : ℕ → Ω ↦ ω k) := measurable_pi_apply k
  have hk_map : P.map (fun ω ↦ ω k) = μ := Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) k
  rw [isCondUniformSubset_iff]
  refine ⟨h.measurable_T.comp hk_meas, h.measurable_S.comp hk_meas, ?_, ?_, ?_⟩
  · have hm : MeasurableSet {x : Ω | 1 ≤ T x ∧ T x ≤ Fintype.card ι}ᶜ :=
      (h.measurable_T (MeasurableSet.of_discrete (s := {t : ℕ | 1 ≤ t ∧ t ≤ Fintype.card ι}))).compl
    rw [ae_iff, show {ω : ℕ → Ω | ¬(1 ≤ T (ω k) ∧ T (ω k) ≤ Fintype.card ι)} =
        (fun ω ↦ ω k) ⁻¹' {x : Ω | 1 ≤ T x ∧ T x ≤ Fintype.card ι}ᶜ from rfl,
      ← Measure.map_apply hk_meas hm, hk_map]
    exact ae_iff.mp h.ae_range_T
  · have hm : MeasurableSet {x : Ω | (S x).card = T x}ᶜ := by
      refine MeasurableSet.compl ?_
      exact measurableSet_eq_fun ((Measurable.of_discrete (f := Finset.card)).comp h.measurable_S)
        h.measurable_T
    rw [ae_iff, show {ω : ℕ → Ω | ¬(S (ω k)).card = T (ω k)} =
        (fun ω ↦ ω k) ⁻¹' {x : Ω | (S x).card = T x}ᶜ from rfl,
      ← Measure.map_apply hk_meas hm, hk_map]
    exact ae_iff.mp h.ae_card_S
  · intro t U hU
    have hm₁ : MeasurableSet (T ⁻¹' {t}) := h.measurable_T (MeasurableSet.singleton t)
    have hm₂ : MeasurableSet (T ⁻¹' {t} ∩ S ⁻¹' {U}) :=
      hm₁.inter (h.measurable_S (MeasurableSet.singleton U))
    change P ((fun ω ↦ ω k) ⁻¹' (T ⁻¹' {t} ∩ S ⁻¹' {U})) =
      ((Fintype.card ι).choose t : ℝ≥0∞)⁻¹ * P ((fun ω ↦ ω k) ⁻¹' (T ⁻¹' {t}))
    rw [← Measure.map_apply hk_meas hm₂, ← Measure.map_apply hk_meas hm₁, hk_map]
    exact h.cond_uniform hU

/-- The coordinates of `Measure.infinitePi (fun _ : ℕ ↦ μ)` are mutually independent. -/
theorem iIndepFun_infinitePi_eval {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    iIndepFun (fun k (ω : ℕ → Ω) ↦ ω k) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)

/-- Every coordinate of `Measure.infinitePi (fun _ : ℕ ↦ μ)` is identically distributed with
`id` under `μ`. -/
theorem identDistrib_infinitePi_eval {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k : ℕ) :
    IdentDistrib (fun ω : ℕ → Ω ↦ ω k) id (Measure.infinitePi fun _ : ℕ ↦ μ) μ :=
  ⟨(measurable_pi_apply k).aemeasurable, measurable_id.aemeasurable, by
    rw [Measure.infinitePi_map_eval, Measure.map_id]⟩

end InfinitePiRealization

section MatrixRevProdExpectation

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype κ] [DecidableEq κ]

private lemma measurable_matrixRevProd_finset (i k : ℕ) :
    Measurable fun f : (Finset.Ico i (i + k)) → Matrix κ κ ℝ ↦
      revProd (fun j ↦ if hj : j ∈ Finset.Ico i (i + k) then f ⟨j, hj⟩ else 1) i k := by
  induction k with
  | zero =>
    simp only [revProd_zero]
    exact measurable_const
  | succ k ih =>
    let g : ((Finset.Ico i (i + (k + 1))) → Matrix κ κ ℝ) →
        ((Finset.Ico i (i + k)) → Matrix κ κ ℝ) := fun f j ↦
      f ⟨j.1, Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp j.2).1, by have := (Finset.mem_Ico.mp j.2).2; omega⟩⟩
    have hg : Measurable g :=
      Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hk_mem : i + k ∈ Finset.Ico i (i + (k + 1)) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have heq :
        (fun f : (Finset.Ico i (i + (k + 1))) → Matrix κ κ ℝ ↦
          revProd (fun j ↦ if hj : j ∈ Finset.Ico i (i + (k + 1)) then f ⟨j, hj⟩ else 1)
            i (k + 1)) =
        fun f ↦ f ⟨i + k, hk_mem⟩ *
          revProd (fun j ↦ if hj : j ∈ Finset.Ico i (i + k) then g f ⟨j, hj⟩ else 1)
            i k := by
      funext f
      rw [revProd_succ]
      simp only [hk_mem, ↓reduceDIte]
      congr 1
      refine revProd_congr fun j hj ↦ ?_
      have hj' : j ∈ Finset.Ico i (i + (k + 1)) := Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩
      simp [g, hj, hj']
    rw [heq]
    exact (measurable_pi_apply ⟨i + k, hk_mem⟩).mul (ih.comp hg)

/-- Measurability of `fun ω ↦ revProd (fun j ↦ M j ω) i k` for measurable matrix factors. -/
theorem measurable_matrixRevProd {M : ℕ → Ω → Matrix κ κ ℝ} (hMeas : ∀ k, Measurable (M k))
    (i k : ℕ) :
    Measurable fun ω ↦ revProd (fun j ↦ M j ω) i k := by
  have hcomp := (measurable_matrixRevProd_finset (κ := κ) i k).comp
    (Measurable.of_eval fun j : Finset.Ico i (i + k) ↦ hMeas j.1)
  have heq : (fun ω ↦ revProd (fun j ↦ M j ω) i k) =
      (fun f : Finset.Ico i (i + k) → Matrix κ κ ℝ ↦
        revProd (fun j ↦ if hj : j ∈ Finset.Ico i (i + k) then f ⟨j, hj⟩ else 1) i k) ∘
        (fun ω j ↦ M j.1 ω) := by
    funext ω
    exact revProd_congr fun j hj ↦ by simp [hj]
  rw [heq]
  exact hcomp

private lemma indepFun_factor_matrixRevProd
    {M : ℕ → Ω → Matrix κ κ ℝ} (hIndep : iIndepFun M μ) (hMeas : ∀ k, Measurable (M k))
    (i k : ℕ) :
    IndepFun (M (i + k)) (fun ω ↦ revProd (fun j ↦ M j ω) i k) μ := by
  have hdisj : Disjoint ({i + k} : Finset ℕ) (Finset.Ico i (i + k)) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_Ico]
    omega
  have hind := hIndep.indepFun_finset {i + k} (Finset.Ico i (i + k)) hdisj hMeas
  have hφ : Measurable fun f : ({i + k} : Finset ℕ) → Matrix κ κ ℝ ↦
      f ⟨i + k, Finset.mem_singleton_self _⟩ := measurable_pi_apply _
  have hψ := measurable_matrixRevProd_finset (κ := κ) i k
  have hind' := hind.comp hφ hψ
  refine hind'.congr (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun _ ↦ ?_)
  exact revProd_congr fun j hj ↦ by simp [hj]

/-- Integrability of an ordered random matrix product `revProd (fun j ↦ M j ω) i k`
for mutually independent integrable random matrices. -/
theorem integrable_matrixRevProd_of_iIndepFun [IsProbabilityMeasure μ]
    {M : ℕ → Ω → Matrix κ κ ℝ} (hIndep : iIndepFun M μ) (hMeas : ∀ k, Measurable (M k))
    (hInt : ∀ k, Integrable (M k) μ) (i k : ℕ) :
    Integrable (fun ω ↦ revProd (fun j ↦ M j ω) i k) μ := by
  induction k with
  | zero =>
    simpa only [revProd_zero] using integrable_const (1 : Matrix κ κ ℝ)
  | succ k ih =>
    simp_rw [revProd_succ]
    have hbilin := (indepFun_factor_matrixRevProd hIndep hMeas i k).integrable_bilin
      (hInt (i + k)) ih (ContinuousLinearMap.mul ℝ (Matrix κ κ ℝ))
    have hmeas_prod : Measurable fun ω ↦ M (i + k) ω * revProd (fun j ↦ M j ω) i k :=
      (hMeas (i + k)).mul (measurable_matrixRevProd hMeas i k)
    exact ⟨hmeas_prod.aestronglyMeasurable, hbilin.hasFiniteIntegral⟩

/-- Expectation of an ordered random matrix product `revProd` factorizes as the ordered product of
expectations for mutually independent integrable random matrices. -/
theorem integral_matrixRevProd_of_iIndepFun [IsProbabilityMeasure μ]
    {M : ℕ → Ω → Matrix κ κ ℝ} (hIndep : iIndepFun M μ) (hMeas : ∀ k, Measurable (M k))
    (hInt : ∀ k, Integrable (M k) μ) (i k : ℕ) :
    ∫ ω, revProd (fun j ↦ M j ω) i k ∂μ =
      revProd (fun j ↦ ∫ ω, M j ω ∂μ) i k := by
  induction k with
  | zero =>
    simp [revProd_zero]
  | succ k ih =>
    have hbilin := (indepFun_factor_matrixRevProd hIndep hMeas i k).integral_bilin
      (hInt (i + k)) (integrable_matrixRevProd_of_iIndepFun hIndep hMeas hInt i k)
      (ContinuousLinearMap.mul ℝ (Matrix κ κ ℝ))
    simpa only [revProd_succ, ContinuousLinearMap.mul_apply', ih] using hbilin

/-- Specialization of `integral_matrixRevProd_of_iIndepFun` when every factor has common
expectation `C`: $\mathbb{E}[\mathrm{revProd}\,M\,i\,k] = C^k$. -/
theorem integral_matrixRevProd_const_of_iIndepFun [IsProbabilityMeasure μ]
    {M : ℕ → Ω → Matrix κ κ ℝ} (hIndep : iIndepFun M μ) (hMeas : ∀ k, Measurable (M k))
    (hInt : ∀ k, Integrable (M k) μ) {C : Matrix κ κ ℝ} (hMean : ∀ k, ∫ ω, M k ω ∂μ = C)
    (i k : ℕ) :
    ∫ ω, revProd (fun j ↦ M j ω) i k ∂μ = C ^ k := by
  rw [integral_matrixRevProd_of_iIndepFun hIndep hMeas hInt i k,
    revProd_congr (fun j _ ↦ hMean j), revProd_const]

end MatrixRevProdExpectation

end Papers.arxiv_2407_01098
