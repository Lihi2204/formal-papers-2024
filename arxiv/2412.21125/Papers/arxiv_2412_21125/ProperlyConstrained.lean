module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Optimal e-value testing
   for properly constrained hypotheses", arXiv:2412.21125, https://arxiv.org/abs/2412.21125.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_21125.Defs
public import Papers.arxiv_2412_21125.TestingGame

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Papers.arxiv_2412_21125.ConvexGeometry
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Properly Constrained Hypotheses, Dual E-Variables, and Matching Sets

This module formalizes Section 4, the foundational dual e-class properties from Section 5,
and the matching-set theory of Section 7 (together with their Appendix A proofs) from
Eugenio Clerico, *Optimal e-value testing for properly constrained hypotheses*
(`arXiv:2412.21125v3`), under standard Lean axioms:

- Finite and countable strictly positive convex combinations inside constrained hypotheses
  (`finset_convex_comb_mem_constraint`, `countable_convex_comb_mem_constraint`).
- Section 4 (`sec:PCH`) & Appendix A (`app:proofs`): finite-support witnesses charging any
  prescribed point (`lemma_prored`), atom-positivity characterization and uniform e-variable
  envelopes (`lemma_finicovpro`), linear-independence characterization of minimal constraints
  (`lemma_prominiff`), existence of minimal constraints (`lemma_prominc`), and full-support
  characterization (`lemma_profull`).
- Section 5 (`sec:dual`): e-variable membership, unit expectation, and maximality of every
  dual e-variable (`dualEVar_mem_eVars_and_expect_eq_one`, `dualEClassOf_subset_eVars`,
  `dualEClass_subset_eVars`, `isEClass_dualEClass`, `lemma_dualmax`,
  `dualEClass_subset_maxEVars`).
- Section 7 (`sec:matching`) & Appendix A: subtype inclusion bridges for measures,
  expectations, integrable domains, and e-variables (`subMeasure_map_inclusion`,
  `expectENN_restrictFun`, `expectReal_restrictFun`, `expectVec_restrictFun`,
  `probPhi_inter_probSpace_eq`, `restrictFun_mem_eVars`), convex-hull characterization of
  compatible sets (`lemma_Hsfic`), equivalence of matching sets and proper constraints on
  restricted hypotheses (`lemma_comsupp`), and closure under finite unions plus finite
  matching supersets (`lemma_finprocont`).

## Main declarations

- `Papers.«arxiv-2412.21125».finset_convex_comb_mem_constraint`,
  `Papers.«arxiv-2412.21125».countable_convex_comb_mem_constraint`
- `Papers.«arxiv-2412.21125».lemma_prored`, `Papers.«arxiv-2412.21125».lemma_finicovpro`,
  `Papers.«arxiv-2412.21125».lemma_prominiff`, `Papers.«arxiv-2412.21125».lemma_prominc`,
  `Papers.«arxiv-2412.21125».lemma_profull`
- `Papers.«arxiv-2412.21125».dualEVar_mem_eVars_and_expect_eq_one`,
  `Papers.«arxiv-2412.21125».lemma_dualmax`,
  `Papers.«arxiv-2412.21125».dualEClass_subset_maxEVars`
- `Papers.«arxiv-2412.21125».subMeasure_map_inclusion`,
  `Papers.«arxiv-2412.21125».probPhi_inter_probSpace_eq`,
  `Papers.«arxiv-2412.21125».lemma_Hsfic`, `Papers.«arxiv-2412.21125».lemma_comsupp`,
  `Papers.«arxiv-2412.21125».lemma_finprocont`

## Source correspondence

- Section 4 & Appendix A (`sec:PCH`, `app:proofs`, `main.tex:289–309, 673–718`):
  `lemma_finicovpro` (`lemma:finicovpro`), `lemma_prored` (`lemma:prored`),
  `lemma_prominiff` (`lemma:prominiff`), `lemma_prominc` (`lemma:prominc`),
  `lemma_profull` (`lemma:profull`).
- Section 5 (`sec:dual`, `main.tex:332, 357–362`): `dualEVar_mem_eVars_and_expect_eq_one`,
  `dualEClassOf_subset_eVars`, `dualEClass_subset_eVars`, `lemma_dualmax` (`lemma:dualmax`).
- Section 7 & Appendix A (`sec:matching`, `app:proofs`, `main.tex:403–425, 721–745`):
  `probPhi_inter_probSpace_eq`, `lemma_Hsfic` (`lemma:Hsfic`),
  `lemma_comsupp` (`lemma:comsupp`), `lemma_finprocont` (`lemma:finprocont`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2412_21125

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### Finite and countable convex combinations in constrained hypotheses -/

private lemma support_smul_measure_of_ne_zero {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} {c : ℝ≥0∞} (hc : c ≠ 0) :
    (c • μ).support = μ.support := by
  ext x; simp only [Measure.mem_support_iff_forall, smul_apply, smul_eq_mul]
  exact ⟨fun h U hU ↦ pos_iff_ne_zero.mpr fun h0 ↦ by simpa [h0] using h U hU,
    fun h U hU ↦ ENNReal.mul_pos hc (h U hU).ne'⟩

private lemma support_finset_sum_measure {ι α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] (s : Finset ι) (ν : ι → Measure α) :
    (∑ i ∈ s, ν i).support = ⋃ i ∈ s, (ν i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Measure.support_add, ih, Finset.set_biUnion_insert]

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (t : Set α) : (∑ i ∈ s, ν i) t = ∑ i ∈ s, ν i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma subMeasure_eq_finset_sum {ι : Type*} {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    (s : Finset ι) (P : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (c : ι → ℝ≥0∞)
    (Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (hQ : (Q : Measure (EuclideanSpace ℝ (Fin n))) =
      ∑ i ∈ s, c i • (P i : Measure (EuclideanSpace ℝ (Fin n)))) :
    subMeasure X Q = ∑ i ∈ s, c i • subMeasure X (P i) := by
  ext t ht
  rw [subMeasure_apply hX Q ht, hQ, finset_sum_measure_apply, finset_sum_measure_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [smul_apply, smul_eq_mul, subMeasure_apply hX (P i) ht]

private lemma subMeasure_eq_measure_sum {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    (P : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (c : ℕ → ℝ≥0∞)
    (Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (hQ : (Q : Measure (EuclideanSpace ℝ (Fin n))) =
      Measure.sum fun i ↦ c i • (P i : Measure (EuclideanSpace ℝ (Fin n)))) :
    subMeasure X Q = Measure.sum fun i ↦ c i • subMeasure X (P i) := by
  ext t ht
  have himg : MeasurableSet (Subtype.val '' t) :=
    (MeasurableEmbedding.subtype_coe hX.measurableSet).measurableSet_image.mpr ht
  rw [subMeasure_apply hX Q ht, hQ, Measure.sum_apply _ himg, Measure.sum_apply _ ht]
  exact tsum_congr fun i ↦ by simp only [smul_apply, smul_eq_mul, subMeasure_apply hX (P i) ht]

/-- A strictly positive finite convex combination of probability measures in a constrained
hypothesis `H` belongs to `H`, and its topological support is the union of their supports. -/
theorem finset_convex_comb_mem_constraint {ι : Type*} {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : IsConstraint X H Φ)
    (s : Finset ι) (P : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ i ∈ s, P i ∈ H) (w : ι → ℝ) (hw_pos : ∀ i ∈ s, 0 < w i)
    (hw_sum : ∑ i ∈ s, w i = 1) :
    ∃ Q ∈ H,
      (Q : Measure (EuclideanSpace ℝ (Fin n))) =
        ∑ i ∈ s, ENNReal.ofReal (w i) • (P i : Measure (EuclideanSpace ℝ (Fin n))) ∧
      (Q : Measure (EuclideanSpace ℝ (Fin n))).support =
        ⋃ i ∈ s, (P i : Measure (EuclideanSpace ℝ (Fin n))).support := by
  obtain ⟨_, hΦ_cont, hH_eq⟩ := isConstraint_iff.mp hΦ
  let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
    ∑ i ∈ s, ENNReal.ofReal (w i) • (P i : Measure (EuclideanSpace ℝ (Fin n)))
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [finset_sum_measure_apply]; simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i hi ↦ (hw_pos i hi).le, hw_sum, ENNReal.ofReal_one]⟩
  let Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := ⟨μ, hμ_prob⟩
  have hQ_coe : (Q : Measure (EuclideanSpace ℝ (Fin n))) = μ := rfl
  have hsupp : (Q : Measure (EuclideanSpace ℝ (Fin n))).support =
      ⋃ i ∈ s, (P i : Measure (EuclideanSpace ℝ (Fin n))).support := by
    rw [hQ_coe, support_finset_sum_measure]; ext z; simp only [mem_iUnion]
    exact exists_congr fun i ↦ exists_congr fun hi ↦ by
      rw [support_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (hw_pos i hi)).ne']
  have hsubQ : subMeasure X Q = ∑ i ∈ s, ENNReal.ofReal (w i) • subMeasure X (P i) :=
    subMeasure_eq_finset_sum hX s P (fun i ↦ ENNReal.ofReal (w i)) Q hQ_coe
  have hP_mem : ∀ i ∈ s, P i ∈ probPhi X Φ ∧ expectVec X (P i) Φ = 0 := fun i hi ↦ by
    have hiH := hP i hi; rwa [hH_eq] at hiH
  have hint_each : ∀ i ∈ s, Integrable Φ (ENNReal.ofReal (w i) • subMeasure X (P i)) :=
    fun i hi ↦
      (((mem_probPhi_iff_integrable hΦ_cont.measurable).mp (hP_mem i hi).1).2).smul_measure
        ENNReal.ofReal_ne_top
  have hQ_X : Q ∈ probSpace X := mem_probSpace_iff.mpr <| hsupp ▸ iUnion₂_subset fun i hi ↦
    mem_probSpace_iff.mp ((probPhi_subset_probSpace X Φ) (hP_mem i hi).1)
  have hQ_phi : Q ∈ probPhi X Φ := (mem_probPhi_iff_integrable hΦ_cont.measurable).mpr
    ⟨hQ_X, hsubQ ▸ integrable_finsetSum_measure.mpr hint_each⟩
  have hQ_exp : expectVec X Q Φ = 0 := by
    rw [expectVec_apply, hsubQ, integral_finsetSum_measure hint_each]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [integral_smul_measure, ← expectVec_apply, (hP_mem i hi).2, smul_zero]
  exact ⟨Q, hH_eq ▸ ⟨hQ_phi, hQ_exp⟩, hQ_coe, hsupp⟩

/-- Given any sequence `(P_i)_{i ∈ ℕ}` in a constrained hypothesis `H` on a closed set `X`,
there exists a countable convex combination `Q ∈ H` whose support equals the closure of
`⋃ i : ℕ, supp P_i`. -/
theorem countable_convex_comb_mem_constraint {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : IsConstraint X H Φ)
    (P : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) (hP : ∀ i, P i ∈ H) :
    ∃ Q ∈ H,
      (⋃ i : ℕ, (P i : Measure (EuclideanSpace ℝ (Fin n))).support) ⊆
        (Q : Measure (EuclideanSpace ℝ (Fin n))).support ∧
      (Q : Measure (EuclideanSpace ℝ (Fin n))).support ⊆
        closure (⋃ i : ℕ, (P i : Measure (EuclideanSpace ℝ (Fin n))).support) ∧
      (Q : Measure (EuclideanSpace ℝ (Fin n))).support =
        closure (⋃ i : ℕ, (P i : Measure (EuclideanSpace ℝ (Fin n))).support) := by
  obtain ⟨_, hΦ_cont, hH_eq⟩ := isConstraint_iff.mp hΦ
  have hP_mem : ∀ i : ℕ, P i ∈ probPhi X Φ ∧ expectVec X (P i) Φ = 0 := fun i ↦ by
    have hi := hP i; rwa [hH_eq] at hi
  let cENN : ℕ → ℝ≥0∞ := fun i ↦ expectENN X (P i) (fun x ↦ l1Norm (Φ x))
  have hc_lt : ∀ i : ℕ, cENN i < ⊤ := fun i ↦ (mem_probPhi_iff.mp (hP_mem i).1).2
  let ζ : ℕ → ℝ := fun i ↦ (cENN i).toReal
  have hζ_nn : ∀ i : ℕ, 0 ≤ ζ i := fun _ ↦ ENNReal.toReal_nonneg
  let α : ℕ → ℝ := fun i ↦ ((1 / 2 : ℝ) ^ (i + 1)) / (1 + ζ i)
  have hα_pos : ∀ i : ℕ, 0 < α i := fun i ↦
    div_pos (pow_pos (by norm_num) _) (by linarith [hζ_nn i])
  have hα_le : ∀ i : ℕ, α i ≤ (1 / 2 : ℝ) ^ (i + 1) := fun i ↦
    div_le_self (pow_nonneg (by norm_num) _) (by linarith [hζ_nn i])
  have hgeom : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) := by
    simpa [pow_succ'] using (summable_geometric_two).mul_left (1 / 2 : ℝ)
  have hα_sum : Summable α := Summable.of_nonneg_of_le (fun i ↦ (hα_pos i).le) hα_le hgeom
  let ξ : ℝ := ∑' i : ℕ, α i
  have hξ_pos : 0 < ξ := (hα_pos 0).trans_le (hα_sum.le_tsum 0 fun i _ ↦ (hα_pos i).le)
  let w : ℕ → ℝ := fun i ↦ α i / ξ
  have hw_pos : ∀ i : ℕ, 0 < w i := fun i ↦ div_pos (hα_pos i) hξ_pos
  have hw_sum : Summable w := hα_sum.div_const ξ
  have hw_tsum : ∑' i : ℕ, w i = 1 := by
    change (∑' i : ℕ, α i / ξ) = 1; rw [tsum_div_const, div_self hξ_pos.ne']
  let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
    Measure.sum fun i : ℕ ↦ ENNReal.ofReal (w i) • (P i : Measure (EuclideanSpace ℝ (Fin n)))
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (hw_pos i).le) hw_sum, hw_tsum,
      ENNReal.ofReal_one]⟩
  let Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := ⟨μ, hμ_prob⟩
  have hQ_coe : (Q : Measure (EuclideanSpace ℝ (Fin n))) = μ := rfl
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ i : ℕ, (P i : Measure (EuclideanSpace ℝ (Fin n))).support
  have hsupp_ge : U ⊆ (Q : Measure (EuclideanSpace ℝ (Fin n))).support := by
    refine iUnion_subset fun i z hz ↦ (Measure.mem_support_iff_forall _).mpr fun V hV ↦ ?_
    obtain ⟨O, hOV, hO_open, hzO⟩ := mem_nhds_iff.mp hV
    have hPO : 0 < (P i : Measure (EuclideanSpace ℝ (Fin n))) O :=
      (Measure.mem_support_iff_forall _).mp hz O (hO_open.mem_nhds hzO)
    have hterm_pos : 0 < ENNReal.ofReal (w i) * (P i : Measure (EuclideanSpace ℝ (Fin n))) O :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hw_pos i)).ne' hPO.ne'
    have hle_sum : ENNReal.ofReal (w i) * (P i : Measure (EuclideanSpace ℝ (Fin n))) O ≤ μ O := by
      rw [Measure.sum_apply _ hO_open.measurableSet]
      exact le_tsum (fun j : ℕ ↦
        (ENNReal.ofReal (w j) • (P j : Measure (EuclideanSpace ℝ (Fin n)))) O) i
    exact (hterm_pos.trans_le hle_sum).trans_le (measure_mono hOV)
  have hsupp_le : (Q : Measure (EuclideanSpace ℝ (Fin n))).support ⊆ closure U := by
    apply Measure.support_subset_of_isClosed isClosed_closure
    rw [mem_ae_iff, hQ_coe, Measure.sum_apply _ isClosed_closure.isOpen_compl.measurableSet]
    simp only [smul_apply, smul_eq_mul, tsum_eq_zero_iff, mul_eq_zero]
    exact fun i ↦ Or.inr <| measure_mono_null
      (compl_subset_compl.mpr ((subset_iUnion
        (fun j ↦ (P j : Measure (EuclideanSpace ℝ (Fin n))).support) i).trans subset_closure))
      Measure.measure_compl_support
  have hsupp_eq : (Q : Measure (EuclideanSpace ℝ (Fin n))).support = closure U :=
    Subset.antisymm hsupp_le (closure_minimal hsupp_ge Measure.isClosed_support)
  have hQ_X : Q ∈ probSpace X := mem_probSpace_iff.mpr <| hsupp_eq ▸
    closure_minimal (iUnion_subset fun i ↦
      mem_probSpace_iff.mp ((probPhi_subset_probSpace X Φ) (hP_mem i).1)) hX
  have hsubQ : subMeasure X Q =
      Measure.sum fun i : ℕ ↦ ENNReal.ofReal (w i) • subMeasure X (P i) :=
    subMeasure_eq_measure_sum hX P (fun i ↦ ENNReal.ofReal (w i)) Q hQ_coe
  have hwζ_sum : Summable (fun i : ℕ ↦ w i * ζ i) := by
    refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hw_pos i).le (hζ_nn i))
      (fun i ↦ ?_) (hgeom.div_const ξ)
    dsimp only [w, α]; rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hξ_pos.le
    rw [div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by linarith [hζ_nn i]) (pow_nonneg (by norm_num) _)
      (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (i + 1)])
  have hQ_fin : expectENN X Q (fun x ↦ l1Norm (Φ x)) < ⊤ := by
    rw [expectENN_apply, hsubQ, lintegral_sum_measure]
    have hterm : (fun i : ℕ ↦ ∫⁻ x, ENNReal.ofReal (l1Norm (Φ x))
        ∂(ENNReal.ofReal (w i) • subMeasure X (P i))) =
        fun i : ℕ ↦ ENNReal.ofReal (w i * ζ i) := by
      ext i
      rw [lintegral_smul_measure, smul_eq_mul, ← expectENN_apply,
        ENNReal.ofReal_mul (hw_pos i).le, ENNReal.ofReal_toReal (hc_lt i).ne]
    rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
      (fun i ↦ mul_nonneg (hw_pos i).le (hζ_nn i)) hwζ_sum]
    exact ENNReal.ofReal_lt_top
  have hQ_phi : Q ∈ probPhi X Φ := mem_probPhi_iff.mpr ⟨hQ_X, hQ_fin⟩
  have hQ_int : Integrable Φ (subMeasure X Q) :=
    ((mem_probPhi_iff_integrable hΦ_cont.measurable).mp hQ_phi).2
  have hQ_exp : expectVec X Q Φ = 0 := by
    rw [expectVec_apply, hsubQ, integral_sum_measure (hsubQ ▸ hQ_int)]
    have hzero : (fun i : ℕ ↦ ∫ x, Φ x ∂(ENNReal.ofReal (w i) • subMeasure X (P i))) =
        fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin m)) := by
      ext i j; rw [integral_smul_measure, ← expectVec_apply, (hP_mem i).2, smul_zero]
    rw [hzero, tsum_zero]
  exact ⟨Q, hH_eq ▸ ⟨hQ_phi, hQ_exp⟩, hsupp_ge, hsupp_le, hsupp_eq⟩

/-! ### Section 4: Properly constrained hypotheses (`sec:PCH`, `app:proofs`) -/

/-- **Lemma 5** (`lemma:prored`): If `H` is a properly constrained hypothesis on a closed set
`X ⊆ ℝⁿ`, then for every `x ∈ X` there exists `P ∈ H` with finite support satisfying
`x ∈ supp P` and `P({x}) > 0`. -/
theorem lemma_prored {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsProperlyConstrained X H)
    (x : X) :
    ∃ P ∈ H,
      (P : Measure (EuclideanSpace ℝ (Fin n))).support.Finite ∧
      (x : EuclideanSpace ℝ (Fin n)) ∈ (P : Measure (EuclideanSpace ℝ (Fin n))).support ∧
      0 < (P : Measure (EuclideanSpace ℝ (Fin n))) {(x : EuclideanSpace ℝ (Fin n))} := by
  classical
  obtain ⟨m, Φ, hΦ_prop⟩ := isProperlyConstrained_iff.mp hH
  obtain ⟨hΦ_con, h0_relint⟩ := isProperConstraint_iff.mp hΦ_prop
  obtain ⟨_, hΦ_cont, hH_eq⟩ := isConstraint_iff.mp hΦ_con
  obtain ⟨P', hP'Y, hP'fin, hy_mem, hy_pos, _, hP'mean⟩ :=
    cor_Yfinsupp (Set.range Φ) h0_relint (mem_range_self x)
  let s : Finset (EuclideanSpace ℝ (Fin m)) := hP'fin.toFinset
  have hs_coe : (s : Set (EuclideanSpace ℝ (Fin m))) =
      (P' : Measure (EuclideanSpace ℝ (Fin m))).support := hP'fin.coe_toFinset
  have hae_s : ∀ᵐ z ∂(P' : Measure (EuclideanSpace ℝ (Fin m))), z ∈ s := by
    rw [ae_iff, show {z | z ∉ s} = ((P' : Measure _).support)ᶜ by ext z; simp [← hs_coe]]
    exact Measure.measure_compl_support
  have hP'_decomp : (P' : Measure (EuclideanSpace ℝ (Fin m))) =
      ∑ y ∈ s, ((P' : Measure (EuclideanSpace ℝ (Fin m))) {y}) • Measure.dirac y :=
    Measure.ae_mem_finset_iff.mp hae_s
  have hy_s : Φ x ∈ s := by rw [← Finset.mem_coe, hs_coe]; exact hy_mem
  have hs_pos : ∀ y ∈ s, 0 < (P' : Measure (EuclideanSpace ℝ (Fin m))) {y} := by
    intro y hy
    have hy_supp : y ∈ (P' : Measure (EuclideanSpace ℝ (Fin m))).support := by
      rwa [← hs_coe, Finset.mem_coe]
    have hopen : IsOpen ({y} ∪ ((s : Set (EuclideanSpace ℝ (Fin m))))ᶜ) := by
      rw [show ({y} ∪ ((s : Set (EuclideanSpace ℝ (Fin m))))ᶜ) =
        (((s : Set (EuclideanSpace ℝ (Fin m))) \ {y}))ᶜ by
        ext z; simp only [mem_union, mem_singleton_iff, mem_compl_iff, Set.mem_sdiff]; tauto]
      exact (s.finite_toSet.sdiff).isClosed.isOpen_compl
    have hpos_open : 0 < (P' : Measure (EuclideanSpace ℝ (Fin m)))
        ({y} ∪ ((s : Set (EuclideanSpace ℝ (Fin m))))ᶜ) :=
      (Measure.mem_support_iff_forall _).mp hy_supp _ (hopen.mem_nhds (Or.inl rfl))
    have hcompl : (P' : Measure (EuclideanSpace ℝ (Fin m)))
        (((s : Set (EuclideanSpace ℝ (Fin m))))ᶜ) = 0 := by
      rw [hs_coe]; exact Measure.measure_compl_support
    have hle := measure_union_le (μ := (P' : Measure (EuclideanSpace ℝ (Fin m))))
      {y} ((s : Set (EuclideanSpace ℝ (Fin m))))ᶜ
    rw [hcompl, add_zero] at hle
    exact hpos_open.trans_le hle
  let pick : EuclideanSpace ℝ (Fin m) → X := fun y ↦
    if y = Φ x then x else if hy : y ∈ Set.range Φ then hy.choose else x
  have hpick_x : pick (Φ x) = x := by simp [pick]
  have hpick_spec : ∀ y ∈ s, Φ (pick y) = y := by
    intro y hy
    by_cases hyx : y = Φ x
    · simp [pick, hyx]
    · have hy_ran : y ∈ Set.range Φ :=
        (mem_probSpace_iff.mp hP'Y) (by rwa [← hs_coe, Finset.mem_coe])
      simp only [pick, hyx, ↓reduceIte, hy_ran, ↓reduceDIte]
      exact hy_ran.choose_spec
  let c : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ :=
    fun y ↦ (P' : Measure (EuclideanSpace ℝ (Fin m))) {y}
  let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
    ∑ y ∈ s, c y • (diracProb (pick y : EuclideanSpace ℝ (Fin n)) : Measure _)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [finset_sum_measure_apply]; simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    have huniv : (P' : Measure (EuclideanSpace ℝ (Fin m))) Set.univ = 1 := measure_univ
    conv_lhs at huniv => rw [hP'_decomp]
    rw [finset_sum_measure_apply] at huniv
    simpa [c, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ] using huniv⟩
  let P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := ⟨μ, hμ_prob⟩
  have hP_coe : (P : Measure (EuclideanSpace ℝ (Fin n))) = μ := rfl
  have hsupp_eq : (P : Measure (EuclideanSpace ℝ (Fin n))).support =
      ((s.image fun y ↦ (pick y : EuclideanSpace ℝ (Fin n))) : Set _) := by
    rw [hP_coe, support_finset_sum_measure]; ext z
    simp only [mem_iUnion, Finset.coe_image, mem_image, Finset.mem_coe]
    refine ⟨fun ⟨y, hy, hz⟩ ↦ ?_, fun ⟨y, hy, hzy⟩ ↦ ⟨y, hy, ?_⟩⟩
    · rw [support_smul_measure_of_ne_zero (hs_pos y hy).ne', support_diracProb,
        mem_singleton_iff] at hz
      exact ⟨y, hy, hz.symm⟩
    · rw [support_smul_measure_of_ne_zero (hs_pos y hy).ne', support_diracProb, mem_singleton_iff]
      exact hzy.symm
  have hP_X : P ∈ probSpace X := by
    rw [mem_probSpace_iff, hsupp_eq, Finset.coe_image]; rintro _ ⟨y, _, rfl⟩; exact (pick y).2
  have hsubP : subMeasure X P = ∑ y ∈ s, c y • Measure.dirac (pick y) := by
    rw [subMeasure_eq_finset_sum hX s (fun y ↦ diracProb (pick y).1) c P hP_coe]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [subMeasure_diracProb hX (pick y)]
  have hint_P : ∀ y ∈ s, Integrable Φ (c y • Measure.dirac (pick y)) := fun y _ ↦
    ((integrable_const (Φ (pick y))).congr (ae_eq_dirac Φ).symm).smul_measure (measure_ne_top _ _)
  have hP_phi : P ∈ probPhi X Φ := (mem_probPhi_iff_integrable hΦ_cont.measurable).mpr
    ⟨hP_X, hsubP ▸ integrable_finsetSum_measure.mpr hint_P⟩
  have hint_id : ∀ y ∈ s, Integrable (id : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
      (c y • Measure.dirac y) := fun y _ ↦
    ((integrable_const y).congr (ae_eq_dirac id).symm).smul_measure (measure_ne_top _ _)
  have hsum_zero : ∑ y ∈ s, (c y).toReal • y = 0 := by
    have hm : ∫ z, id z ∂(P' : Measure (EuclideanSpace ℝ (Fin m))) = 0 := hP'mean
    rw [hP'_decomp, integral_finsetSum_measure hint_id] at hm
    simpa [c, integral_smul_measure] using hm
  have hP_exp : expectVec X P Φ = 0 := by
    rw [expectVec_apply, hsubP, integral_finsetSum_measure hint_P]
    simp only [integral_smul_measure, integral_dirac]
    exact (Finset.sum_congr rfl fun y hy ↦ by rw [hpick_spec y hy]).trans hsum_zero
  have hPH : P ∈ H := hH_eq ▸ ⟨hP_phi, hP_exp⟩
  have hx_supp : (x : EuclideanSpace ℝ (Fin n)) ∈
      (P : Measure (EuclideanSpace ℝ (Fin n))).support := by
    rw [hsupp_eq, Finset.coe_image]; exact ⟨Φ x, hy_s, by simp only [hpick_x]⟩
  have hx_pos :
      0 < (P : Measure (EuclideanSpace ℝ (Fin n))) {(x : EuclideanSpace ℝ (Fin n))} := by
    rw [hP_coe, finset_sum_measure_apply]
    have hle : (c (Φ x) • (diracProb (pick (Φ x)).1 : Measure _)) {x.1} ≤
        ∑ y ∈ s, (c y • (diracProb (pick y).1 : Measure _)) {x.1} :=
      Finset.single_le_sum (f := fun y ↦ (c y • (diracProb (pick y).1 : Measure _)) {x.1})
        (fun _ _ ↦ zero_le) hy_s
    refine lt_of_lt_of_le ?_ hle
    rw [hpick_x, smul_apply, coe_diracProb, Measure.dirac_apply' _ (measurableSet_singleton x.1)]
    simpa [c] using hy_pos
  exact ⟨P, hPH, hsupp_eq ▸ Finset.finite_toSet _, hx_supp, hx_pos⟩

private lemma convex_of_mem_supportingHyperplanesZero {m : ℕ}
    {C π : Set (EuclideanSpace ℝ (Fin m))} (hπ : π ∈ supportingHyperplanesZero C) :
    Convex ℝ π := by
  obtain ⟨v, _, rfl, _⟩ := mem_supportingHyperplanesZero_iff.mp hπ
  intro a ha b hb α β _ _ _
  change inner ℝ v (α • a + β • b) = 0
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, mem_ofPred_eq.mp ha,
    mem_ofPred_eq.mp hb, mul_zero, mul_zero, add_zero]

private lemma isProperConstraint_of_atomSup_pos {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : IsConstraint X H Φ)
    (hpos : ∀ x : X, 0 < atomSup H (x : EuclideanSpace ℝ (Fin n))) :
    IsProperConstraint X H Φ := by
  obtain ⟨hH_hyp, hΦ_cont, hH_eq⟩ := isConstraint_iff.mp hΦ
  have hH_ne : H.Nonempty := (isHypothesis_iff.mp hH_hyp).1
  obtain ⟨P₀, hP₀H⟩ := (isHypothesis_iff.mp hH_hyp).1
  have hP₀_mem : P₀ ∈ probPhi X Φ ∧ expectVec X P₀ Φ = 0 := by rwa [hH_eq] at hP₀H
  let C : Set (EuclideanSpace ℝ (Fin m)) := convexHull ℝ (Set.range Φ)
  have h0C : (0 : EuclideanSpace ℝ (Fin m)) ∈ C :=
    lemma_convP_zero_mem hX hΦ_cont.measurable ⟨P₀, hP₀_mem.1, hP₀_mem.2⟩
  refine isProperConstraint_iff.mpr ⟨hΦ, ?_⟩
  by_contra h0_nint
  have h0_bdry : (0 : EuclideanSpace ℝ (Fin m)) ∈ relBoundary C :=
    mem_relBoundary_iff.mpr ⟨h0C, h0_nint⟩
  obtain ⟨_, ⟨π₀, hπ₀_mem, hπ₀_disj⟩, _⟩ :=
    exists_supportingHyperplaneZero_disjoint_relint (convex_convexHull ℝ (Set.range Φ)) h0_bdry
  obtain ⟨z₀, hz₀⟩ :=
    (intrinsicInterior_nonempty (convex_convexHull ℝ (Set.range Φ))).mpr ⟨0, h0C⟩
  have hπ₀_conv : Convex ℝ π₀ := convex_of_mem_supportingHyperplanesZero hπ₀_mem
  have hnot_sub : ¬ Set.range Φ ⊆ π₀ := fun hsub ↦ Set.disjoint_left.mp hπ₀_disj
    (convexHull_min hsub hπ₀_conv (intrinsicInterior_subset hz₀)) hz₀
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀_not⟩ := not_subset.mp hnot_sub
  obtain ⟨P, hPH, hPx₀⟩ := (atomSup_pos_iff hH_ne x₀.1).mp (hpos x₀)
  have hP_mem : P ∈ probPhi X Φ ∧ expectVec X P Φ = 0 := by rwa [hH_eq] at hPH
  have hx₀_supp : x₀.1 ∈ (P : Measure (EuclideanSpace ℝ (Fin n))).support :=
    (Measure.mem_support_iff_forall _).mpr fun U hU ↦
      hPx₀.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := (lemma_convP hX hΦ_cont h0_bdry hP_mem.1 hP_mem.2).1 hx₀_supp
  obtain rfl : x₁ = x₀ := Subtype.ext hx₁_eq
  exact hx₀_not (mem_iInter₂.mp hx₁ π₀ hπ₀_mem)

/-- **Lemma 4** (`lemma:finicovpro`): Let `H` be a finitely constrained hypothesis on a closed
set `X ⊆ ℝⁿ`. Then `H` is properly constrained if and only if `atomSup H x > 0` for every
`x ∈ X`. Moreover, when `H` is properly constrained, every constraint `Φ` for `H` is proper
and there exists `A : X → [1, +∞)` pointwise dominating all `E ∈ ℰ_H`. -/
theorem lemma_finicovpro {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsFinitelyConstrained X H) :
    (IsProperlyConstrained X H ↔
      ∀ x : X, 0 < atomSup H (x : EuclideanSpace ℝ (Fin n))) ∧
    (IsProperlyConstrained X H →
      (∀ {m : ℕ} (Φ : X → EuclideanSpace ℝ (Fin m)),
        IsConstraint X H Φ → IsProperConstraint X H Φ) ∧
      ∃ A : X → ℝ, (∀ x, 1 ≤ A x) ∧ ∀ E ∈ eVars X H, E ≤ A) := by
  have hH_hyp : IsHypothesis X H := hH.isHypothesis
  have hH_ne : H.Nonempty := (isHypothesis_iff.mp hH_hyp).1
  have hiff : IsProperlyConstrained X H ↔
      ∀ x : X, 0 < atomSup H (x : EuclideanSpace ℝ (Fin n)) := by
    refine ⟨fun hprop x ↦ ?_, fun hpos ↦ ?_⟩
    · obtain ⟨P, hPH, _, _, hPx⟩ := lemma_prored hX hprop x
      exact (atomSup_pos_iff hH_ne x.1).mpr ⟨P, hPH, hPx⟩
    · obtain ⟨m, Φ, hΦ⟩ := isFinitelyConstrained_iff.mp hH
      exact isProperlyConstrained_iff.mpr ⟨m, Φ, isProperConstraint_of_atomSup_pos hX hΦ hpos⟩
  refine ⟨hiff, fun hprop ↦ ?_⟩
  have hpos := hiff.mp hprop
  exact ⟨fun Φ hΦ ↦ isProperConstraint_of_atomSup_pos hX hΦ hpos,
    ⟨fun x ↦ 1 / atomSup H x.1, fun x ↦ one_le_one_div (hpos x) (atomSup_le_one hH_ne x.1),
      fun E hE x ↦ eVar_le_one_div_atomSup hX hH_hyp hE x (hpos x)⟩⟩

private lemma affineSpan_eq_top_of_zero_mem_and_direction_top {m : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin m))}
    (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ affineSpan ℝ s)
    (hdir : (affineSpan ℝ s).direction = ⊤) : affineSpan ℝ s = ⊤ := by
  ext w; simp only [AffineSubspace.mem_top, iff_true]
  simpa using AffineSubspace.vadd_mem_of_mem_direction
    (v := w -ᵥ (0 : EuclideanSpace ℝ (Fin m))) (by rw [hdir]; trivial) h0

private lemma intrinsicInterior_eq_interior_of_affineSpan_top {m : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin m))} (haff : affineSpan ℝ s = ⊤) :
    intrinsicInterior ℝ s = interior s := by
  ext y; rw [TauCeti.mem_intrinsicInterior_iff_eventually, haff, mem_interior_iff_mem_nhds]; simp

/-- **Lemma 6** (`lemma:prominiff`): A proper constraint `Φ : X → ℝᵐ` for a hypothesis `H`
is minimal if and only if its coordinate scalar functions `x ↦ Φ(x)_i` (`i ∈ Fin m`) are
linearly independent over `ℝ`. -/
theorem lemma_prominiff {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : IsProperConstraint X H Φ) :
    IsMinimalConstraint X H Φ ↔ LinearIndependent ℝ (fun i : Fin m ↦ fun x : X ↦ Φ x i) := by
  obtain ⟨hΦ_con, h0_relint⟩ := isProperConstraint_iff.mp hΦ
  let C : Set (EuclideanSpace ℝ (Fin m)) := convexHull ℝ (Set.range Φ)
  have h0C : (0 : EuclideanSpace ℝ (Fin m)) ∈ C := intrinsicInterior_subset h0_relint
  have hli_iff : LinearIndependent ℝ (fun i : Fin m ↦ fun x : X ↦ Φ x i) ↔
      Module.finrank ℝ (spanPhi Φ) = m := by
    have hker_iff : LinearIndependent ℝ (fun i : Fin m ↦ fun x : X ↦ Φ x i) ↔
        LinearMap.ker (evalPhiLin Φ) = ⊥ := by
      rw [Fintype.linearIndependent_iff, LinearMap.ker_eq_bot']
      refine ⟨fun hli v hv ↦ ?_, fun hker g hg i ↦ ?_⟩
      · ext i; refine hli (fun j ↦ v j) (funext fun x ↦ ?_) i
        have hx := congr_fun hv x
        rw [evalPhiLin_apply, Pi.zero_apply, PiLp.inner_apply] at hx
        simpa [Finset.sum_apply, mul_comm] using hx
      · let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 g
        have hv : evalPhiLin Φ v = 0 := funext fun x ↦ by
          have hx := congr_fun hg x
          rw [evalPhiLin_apply, Pi.zero_apply, PiLp.inner_apply]
          simpa [v, Finset.sum_apply, mul_comm] using hx
        exact congr_arg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) (hker v hv)
    rw [hker_iff]
    have hdim := LinearMap.finrank_range_add_finrank_ker (evalPhiLin Φ)
    rw [← spanPhi_def, finrank_euclideanSpace, Fintype.card_fin] at hdim
    exact ⟨fun hbot ↦ by rw [hbot, finrank_bot, add_zero] at hdim; exact hdim,
      fun hrank ↦ Submodule.finrank_eq_zero.mp (by omega)⟩
  have hdim_aff : Module.finrank ℝ (affineSpan ℝ C).direction =
      Module.finrank ℝ (spanPhi Φ) := by
    rw [affineSpan_convexHull]; exact lemma_dimaff Φ h0C
  rw [isMinimalConstraint_iff, hli_iff, ← hdim_aff]
  refine ⟨fun ⟨_, h0_int⟩ ↦ ?_, fun hrank ↦ ⟨hΦ_con, ?_⟩⟩
  · have hdir_top : (affineSpan ℝ C).direction = ⊤ := by
      rw [eq_top_iff]; intro w _
      have hnhds : (affineSpan ℝ C : Set (EuclideanSpace ℝ (Fin m))) ∈
          𝓝 (0 : EuclideanSpace ℝ (Fin m)) :=
        Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp h0_int) (subset_affineSpan ℝ C)
      have hcont : Continuous (fun t : ℝ ↦ t • w) := by fun_prop
      have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • w ∈ (affineSpan ℝ C : Set _) :=
        (hcont.tendsto' 0 0 (zero_smul ℝ w)).eventually hnhds
      obtain ⟨t, ht_mem, ht_pos⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      replace ht_pos : 0 < t := mem_Ioi.mp ht_pos
      have htw_dir : t • w ∈ (affineSpan ℝ C).direction := by
        simpa using AffineSubspace.vsub_mem_direction ht_mem (subset_affineSpan ℝ C h0C)
      rw [show w = t⁻¹ • (t • w) by rw [inv_smul_smul₀ ht_pos.ne']]
      exact (affineSpan ℝ C).direction.smul_mem t⁻¹ htw_dir
    rw [hdir_top, finrank_top, finrank_euclideanSpace, Fintype.card_fin]
  · have hdir_top : (affineSpan ℝ C).direction = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_euclideanSpace, Fintype.card_fin, hrank])
    have haff_top : affineSpan ℝ C = ⊤ :=
      affineSpan_eq_top_of_zero_mem_and_direction_top (subset_affineSpan ℝ C h0C) hdir_top
    rwa [← intrinsicInterior_eq_interior_of_affineSpan_top haff_top]

/-- **Lemma 7** (`lemma:prominc`): Every properly constrained hypothesis admits a minimal
constraint. -/
theorem lemma_prominc {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsProperlyConstrained X H) :
    ∃ (m : ℕ) (Φ : X → EuclideanSpace ℝ (Fin m)), IsMinimalConstraint X H Φ := by
  obtain ⟨m, Φ, hΦ_prop⟩ := isProperlyConstrained_iff.mp hH
  obtain ⟨hΦ_con, h0_relint⟩ := isProperConstraint_iff.mp hΦ_prop
  obtain ⟨hH_hyp, hΦ_cont, hH_eq⟩ := isConstraint_iff.mp hΦ_con
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ (Set.range Φ)
  let e : U ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ U)) :=
    (stdOrthonormalBasis ℝ U).repr
  let j : EuclideanSpace ℝ (Fin (Module.finrank ℝ U)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    U.subtypeₗᵢ.comp e.symm.toLinearIsometry
  let Ψ : X → EuclideanSpace ℝ (Fin (Module.finrank ℝ U)) :=
    fun x ↦ e ⟨Φ x, Submodule.subset_span (mem_range_self x)⟩
  have hjΨ : ∀ x : X, j (Ψ x) = Φ x := fun x ↦ by simp [j, Ψ]
  have hΨ_cont : Continuous Ψ :=
    e.continuous.comp (hΦ_cont.subtype_mk fun x ↦ Submodule.subset_span (mem_range_self x))
  have hprob_eq : probPhi X Ψ = probPhi X Φ := by
    ext P
    rw [mem_probPhi_iff_integrable hΨ_cont.measurable,
      mem_probPhi_iff_integrable hΦ_cont.measurable]
    refine and_congr_right fun _ ↦ ⟨fun hint ↦ ?_, fun hint ↦ ?_⟩
    · simpa [Function.comp_def, hjΨ] using j.toContinuousLinearMap.integrable_comp hint
    · exact hint.mono hΨ_cont.measurable.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [← hjΨ x, j.norm_map])
  have hexp_iff : ∀ P ∈ probPhi X Ψ, expectVec X P Ψ = 0 ↔ expectVec X P Φ = 0 := by
    intro P hPΨ
    have hintΨ : Integrable Ψ (subMeasure X P) :=
      ((mem_probPhi_iff_integrable hΨ_cont.measurable).mp hPΨ).2
    have hj_exp : j (expectVec X P Ψ) = expectVec X P Φ := by
      rw [expectVec_apply, expectVec_apply]
      simpa [hjΨ] using (j.toContinuousLinearMap.integral_comp_comm hintΨ).symm
    exact ⟨fun h0 ↦ by rw [← hj_exp, h0, map_zero],
      fun h0 ↦ j.injective (by rw [hj_exp, h0, map_zero])⟩
  have hΨ_con : IsConstraint X H Ψ := by
    refine isConstraint_iff.mpr ⟨hH_hyp, hΨ_cont, ?_⟩
    rw [hH_eq]; ext P; simp only [mem_ofPred_eq]
    exact ⟨fun ⟨hPΦ, h0⟩ ↦ ⟨hprob_eq.symm ▸ hPΦ, (hexp_iff P (hprob_eq.symm ▸ hPΦ)).mpr h0⟩,
      fun ⟨hPΨ, h0⟩ ↦ ⟨hprob_eq ▸ hPΨ, (hexp_iff P hPΨ).mp h0⟩⟩
  have himg_range : j '' Set.range Ψ = Set.range Φ := by
    ext y; simp only [mem_image, mem_range]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨x, (hjΨ x).symm.trans hy⟩,
      fun ⟨x, hx⟩ ↦ ⟨Ψ x, ⟨x, rfl⟩, hx ▸ hjΨ x⟩⟩
  have himg_conv : j '' convexHull ℝ (Set.range Ψ) = convexHull ℝ (Set.range Φ) := by
    have himg := j.toLinearMap.image_convexHull (Set.range Ψ)
    rwa [LinearIsometry.coe_toLinearMap, himg_range] at himg
  have h0_relintΨ :
      (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ U))) ∈
        intrinsicInterior ℝ (convexHull ℝ (Set.range Ψ)) := by
    have himg_int := j.toAffineIsometry.intrinsicInterior_image (convexHull ℝ (Set.range Ψ))
    rw [show (j.toAffineIsometry :
      EuclideanSpace ℝ (Fin (Module.finrank ℝ U)) → EuclideanSpace ℝ (Fin m)) = j
      from rfl, himg_conv] at himg_int
    rw [himg_int] at h0_relint
    obtain ⟨z, hz, hjz⟩ := h0_relint
    exact (j.injective (hjz.trans (map_zero j).symm)) ▸ hz
  have hspan_top : Submodule.span ℝ (Set.range Ψ) = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hjw : j w ∈ Submodule.span ℝ (Set.range Φ) := (e.symm w).2
    have hmap := Submodule.map_span j.toLinearMap (Set.range Ψ)
    rw [LinearIsometry.coe_toLinearMap, himg_range] at hmap
    rw [← hmap] at hjw
    obtain ⟨w', hw', hjw'⟩ := Submodule.mem_map.mp hjw
    exact (j.injective hjw') ▸ hw'
  have h0_convΨ :
      (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ U))) ∈ convexHull ℝ (Set.range Ψ) :=
    intrinsicInterior_subset h0_relintΨ
  have hdir_top : (affineSpan ℝ (convexHull ℝ (Set.range Ψ))).direction = ⊤ := by
    rw [eq_top_iff, ← hspan_top]
    exact Submodule.span_le.mpr fun w hw ↦ by
      rw [direction_affineSpan]
      simpa using vsub_mem_vectorSpan ℝ (subset_convexHull ℝ (Set.range Ψ) hw) h0_convΨ
  have haff_top : affineSpan ℝ (convexHull ℝ (Set.range Ψ)) = ⊤ :=
    affineSpan_eq_top_of_zero_mem_and_direction_top (subset_affineSpan ℝ _ h0_convΨ) hdir_top
  refine ⟨Module.finrank ℝ U, Ψ, isMinimalConstraint_iff.mpr ⟨hΨ_con, ?_⟩⟩
  rwa [← intrinsicInterior_eq_interior_of_affineSpan_top haff_top]

/-- **Lemma 8** (`lemma:profull`): A finitely constrained hypothesis `H` on a closed set
`X ⊆ ℝⁿ` is properly constrained if and only if some `P ∈ H` satisfies `supp P = X`. -/
theorem lemma_profull {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsFinitelyConstrained X H) :
    IsProperlyConstrained X H ↔
      ∃ P ∈ H, (P : Measure (EuclideanSpace ℝ (Fin n))).support = X := by
  refine ⟨fun hprop ↦ ?_, fun ⟨P, hPH, hP_supp⟩ ↦ ?_⟩
  · obtain ⟨m, Φ, hΦ_prop⟩ := isProperlyConstrained_iff.mp hprop
    have hΦ_con : IsConstraint X H Φ := (isProperConstraint_iff.mp hΦ_prop).1
    have hX_ne : X.Nonempty := hH.isHypothesis.nonempty_domain
    obtain ⟨t, ht_count, htX, hX_cl⟩ := TopologicalSpace.exists_countable_dense_subset X
    have ht_ne : t.Nonempty := nonempty_iff_ne_empty.mpr fun he ↦ by
      rw [he, closure_empty, subset_empty_iff] at hX_cl; exact hX_ne.ne_empty hX_cl
    obtain ⟨z, rfl⟩ := ht_count.exists_eq_range ht_ne
    choose P hPH _ hP_mem _ using fun i : ℕ ↦ lemma_prored hX hprop ⟨z i, htX (mem_range_self i)⟩
    obtain ⟨Q, hQH, hQ_ge, _, _⟩ := countable_convex_comb_mem_constraint hX hΦ_con P hPH
    have hQX : (Q : Measure (EuclideanSpace ℝ (Fin n))).support ⊆ X :=
      mem_probSpace_iff.mp ((isHypothesis_iff.mp hH.isHypothesis).2 hQH)
    have hrange_sub : Set.range z ⊆ (Q : Measure (EuclideanSpace ℝ (Fin n))).support := by
      rintro _ ⟨i, rfl⟩; exact hQ_ge (mem_iUnion.mpr ⟨i, hP_mem i⟩)
    exact ⟨Q, hQH, Subset.antisymm hQX
      (hX_cl.trans (closure_minimal hrange_sub Measure.isClosed_support))⟩
  · obtain ⟨m, Φ, hΦ_con⟩ := isFinitelyConstrained_iff.mp hH
    obtain ⟨_, hΦ_cont, hH_eq⟩ := isConstraint_iff.mp hΦ_con
    have hP_mem : P ∈ probPhi X Φ ∧ expectVec X P Φ = 0 := by rwa [hH_eq] at hPH
    let C : Set (EuclideanSpace ℝ (Fin m)) := convexHull ℝ (Set.range Φ)
    have h0C : (0 : EuclideanSpace ℝ (Fin m)) ∈ C :=
      lemma_convP_zero_mem hX hΦ_cont.measurable ⟨P, hP_mem.1, hP_mem.2⟩
    refine isProperlyConstrained_iff.mpr ⟨m, Φ, isProperConstraint_iff.mpr ⟨hΦ_con, ?_⟩⟩
    by_contra h0_nint
    have h0_bdry : (0 : EuclideanSpace ℝ (Fin m)) ∈ relBoundary C :=
      mem_relBoundary_iff.mpr ⟨h0C, h0_nint⟩
    obtain ⟨_, ⟨π₀, hπ₀_mem, hπ₀_disj⟩, _⟩ :=
      exists_supportingHyperplaneZero_disjoint_relint (convex_convexHull ℝ (Set.range Φ)) h0_bdry
    have hπ₀_conv : Convex ℝ π₀ := convex_of_mem_supportingHyperplanesZero hπ₀_mem
    have hsupp_sub := (lemma_convP hX hΦ_cont h0_bdry hP_mem.1 hP_mem.2).1
    rw [hP_supp] at hsupp_sub
    have hrange_sub : Set.range Φ ⊆ π₀ := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨x₁, hx₁, hx₁_eq⟩ := hsupp_sub x.2
      obtain rfl : x₁ = x := Subtype.ext hx₁_eq
      exact mem_iInter₂.mp hx₁ π₀ hπ₀_mem
    obtain ⟨z₀, hz₀⟩ :=
      (intrinsicInterior_nonempty (convex_convexHull ℝ (Set.range Φ))).mpr ⟨0, h0C⟩
    exact Set.disjoint_left.mp hπ₀_disj
      (convexHull_min hrange_sub hπ₀_conv (intrinsicInterior_subset hz₀)) hz₀

/-! ### Section 5: Basic dual e-class properties and maximality (`sec:dual`) -/

/-- Every dual function `dualEVar Φ v` with `v ∈ lambdaFull Φ` for a constraint `Φ` of `H` on a
closed set `X` is an e-variable whose Lebesgue and Bochner expectations equal `1` under every
`P ∈ H`. -/
theorem dualEVar_mem_eVars_and_expect_eq_one {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : IsConstraint X H Φ)
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ∈ lambdaFull Φ) :
    dualEVar Φ v ∈ eVars X H ∧
      ∀ P ∈ H, expectENN X P (dualEVar Φ v) = 1 ∧ expectReal X P (dualEVar Φ v) = 1 := by
  obtain ⟨hH_hyp, hΦ_cont, hH_eq⟩ := isConstraint_iff.mp hΦ
  have hH_sub := (isHypothesis_iff.mp hH_hyp).2
  have hE_cont : Continuous (dualEVar Φ v) := by
    rw [show dualEVar Φ v = fun x : X ↦ 1 - inner ℝ v (Φ x) from funext (dualEVar_apply Φ v)]
    exact continuous_const.sub (continuous_const.inner hΦ_cont)
  have hE_nn : ∀ x : X, 0 ≤ dualEVar Φ v x := fun x ↦ by
    rw [dualEVar_apply]; exact sub_nonneg.mpr (mem_lambdaFull_iff.mp hv x)
  have hexp : ∀ P ∈ H, expectENN X P (dualEVar Φ v) = 1 ∧ expectReal X P (dualEVar Φ v) = 1 := by
    intro P hPH
    have _ : IsProbabilityMeasure (subMeasure X P) :=
      isProbabilityMeasure_subMeasure hX (hH_sub hPH)
    have hP_mem : P ∈ probPhi X Φ ∧ expectVec X P Φ = 0 := by rwa [hH_eq] at hPH
    have hint_Φ : Integrable Φ (subMeasure X P) :=
      ((mem_probPhi_iff_integrable hΦ_cont.measurable).mp hP_mem.1).2
    let g : X → ℝ := fun x ↦ inner ℝ v (Φ x)
    have hint_g : Integrable g (subMeasure X P) := (innerSL ℝ v).integrable_comp hint_Φ
    have hint_1 : Integrable (fun _ : X ↦ (1 : ℝ)) (subMeasure X P) := integrable_const 1
    have hE_eq : ∀ x : X, dualEVar Φ v x = 1 - g x := dualEVar_apply Φ v
    have hint_E : Integrable (dualEVar Φ v) (subMeasure X P) := by
      rw [show dualEVar Φ v = fun x : X ↦ 1 - g x from funext hE_eq]; exact hint_1.sub hint_g
    have hg_zero : ∫ x, g x ∂(subMeasure X P) = 0 := by
      change ∫ x, innerSL ℝ v (Φ x) ∂(subMeasure X P) = 0
      rw [(innerSL ℝ v).integral_comp_comm hint_Φ, ← expectVec_apply, hP_mem.2, map_zero]
    have hreal : expectReal X P (dualEVar Φ v) = 1 := by
      rw [expectReal_apply]; simp_rw [hE_eq]
      rw [integral_sub hint_1 hint_g, hg_zero, sub_zero, integral_const, probReal_univ, one_smul]
    have henn : expectENN X P (dualEVar Φ v) = 1 := by
      rw [expectENN_apply,
        ← ofReal_integral_eq_lintegral_ofReal hint_E (Eventually.of_forall hE_nn),
        ← expectReal_apply, hreal, ENNReal.ofReal_one]
    exact ⟨henn, hreal⟩
  exact ⟨mem_eVars_iff.mpr (isEVariable_iff.mpr ⟨hE_cont.measurable, hE_nn,
    fun P hPH ↦ (hexp P hPH).1.le⟩), hexp⟩

/-- For any constraint `Φ` of `H` on a closed set `X`, `dualEClassOf Φ ⊆ eVars X H`. -/
theorem dualEClassOf_subset_eVars {n m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : IsConstraint X H Φ) :
    dualEClassOf Φ ⊆ eVars X H := by
  intro E hE
  obtain ⟨v, hv, rfl⟩ := mem_dualEClassOf_iff.mp hE
  exact (dualEVar_mem_eVars_and_expect_eq_one hX hΦ hv).1

/-- On any closed set `X`, the dual e-class `dualEClass X H` is contained in `eVars X H`. -/
theorem dualEClass_subset_eVars {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :
    dualEClass X H ⊆ eVars X H := by
  intro E hE
  obtain ⟨_, Φ, hΦ, hE_of⟩ := mem_dualEClass_iff.mp hE
  exact dualEClassOf_subset_eVars hX hΦ hE_of

/-- On any closed set `X`, `dualEClass X H` is an e-class for `H`. -/
theorem isEClass_dualEClass {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :
    IsEClass X H (dualEClass X H) :=
  isEClass_iff.mpr (dualEClass_subset_eVars hX H)

/-- **Lemma 9** (`lemma:dualmax`): For any properly constrained hypothesis `H` on a closed set
`X ⊆ ℝⁿ`, every element `E ∈ dualEClass X H` is a maximal e-variable. -/
theorem lemma_dualmax {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsProperlyConstrained X H) :
    ∀ E ∈ dualEClass X H, IsMaximalEVar X H E := by
  classical
  intro E hE
  obtain ⟨m, Φ, hΦ, hE_of⟩ := mem_dualEClass_iff.mp hE
  obtain ⟨v, hv, rfl⟩ := mem_dualEClassOf_iff.mp hE_of
  obtain ⟨hE_mem, hexp1⟩ := dualEVar_mem_eVars_and_expect_eq_one hX hΦ hv
  obtain ⟨hE_meas, hE_nn, _⟩ := isEVariable_iff.mp (mem_eVars_iff.mp hE_mem)
  rw [isMaximalEVar_iff]
  refine ⟨hE_mem, fun ⟨E', hE'_mem, hlt⟩ ↦ ?_⟩
  obtain ⟨_, _, hE'_exp⟩ := isEVariable_iff.mp (mem_eVars_iff.mp hE'_mem)
  obtain ⟨hle, hnot_le⟩ := lt_iff_le_not_ge.mp hlt
  obtain ⟨x₀, hx₀_lt⟩ := not_forall.mp hnot_le
  replace hx₀_lt : dualEVar Φ v x₀ < E' x₀ := lt_of_not_ge hx₀_lt
  obtain ⟨P, hPH, _, _, hPx₀⟩ := lemma_prored hX hH x₀
  have hsub_pos : 0 < subMeasure X P {x₀} := by rw [subMeasure_singleton hX P x₀]; exact hPx₀
  have hsplit : (fun x : X ↦ ENNReal.ofReal (E' x)) =
      fun x : X ↦ ENNReal.ofReal (dualEVar Φ v x) + ENNReal.ofReal (E' x - dualEVar Φ v x) := by
    ext x; rw [← ENNReal.ofReal_add (hE_nn x) (sub_nonneg.mpr (hle x)), add_sub_cancel]
  let δ : ℝ≥0∞ := ENNReal.ofReal (E' x₀ - dualEVar Φ v x₀) * subMeasure X P {x₀}
  have hδ_pos : 0 < δ :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hx₀_lt)).ne' hsub_pos.ne'
  have hδ_le : δ ≤ ∫⁻ x : X, ENNReal.ofReal (E' x - dualEVar Φ v x) ∂(subMeasure X P) := by
    calc
      δ = ∫⁻ x in (({x₀} : Finset X) : Set X),
            ENNReal.ofReal (E' x - dualEVar Φ v x) ∂(subMeasure X P) := by
          rw [lintegral_finset ({x₀} : Finset X)]; simp [δ]
      _ ≤ ∫⁻ x : X, ENNReal.ofReal (E' x - dualEVar Φ v x) ∂(subMeasure X P) :=
          setLIntegral_le_lintegral _ _
  have h1_lt : (1 : ℝ≥0∞) < 1 + δ := ENNReal.lt_add_right ENNReal.one_ne_top hδ_pos.ne'
  have hmeas_ofReal : Measurable (fun x : X ↦ ENNReal.ofReal (dualEVar Φ v x)) := by fun_prop
  have hsum_le : 1 + δ ≤ 1 := by
    calc
      1 + δ ≤ expectENN X P (dualEVar Φ v) +
          ∫⁻ x : X, ENNReal.ofReal (E' x - dualEVar Φ v x) ∂(subMeasure X P) := by
          rw [(hexp1 P hPH).1]; gcongr
      _ = expectENN X P E' := by
          rw [expectENN_apply, expectENN_apply, hsplit, lintegral_add_left hmeas_ofReal]
      _ ≤ 1 := hE'_exp P hPH
  exact (h1_lt.trans_le hsum_le).false

/-- Every element of `dualEClass X H` for a properly constrained hypothesis `H` on a closed set
`X` belongs to `maxEVars X H`. -/
theorem dualEClass_subset_maxEVars {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    (hH : IsProperlyConstrained X H) :
    dualEClass X H ⊆ maxEVars X H :=
  fun E hE ↦ mem_maxEVars_iff.mpr (lemma_dualmax hX hH E hE)

/-! ### Section 7: Restriction bridges and matching sets (`sec:matching`, `app:proofs`) -/

private lemma restrictFun_eq_comp {α : Type*} {n : ℕ}
    {X S : Set (EuclideanSpace ℝ (Fin n))} (hSX : S ⊆ X) (f : X → α) :
    restrictFun hSX f = f ∘ fun s : S ↦ (⟨s.1, hSX s.2⟩ : X) :=
  funext (restrictFun_apply hSX f)

/-- For closed sets `S ⊆ X` in `ℝⁿ` and any `P ∈ probSpace S`, pushing `subMeasure S P` forward
along the subtype inclusion `S → X` recovers `subMeasure X P`. -/
theorem subMeasure_map_inclusion {n : ℕ} {X S : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) (hS : IsClosed S) (hSX : S ⊆ X)
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hPS : P ∈ probSpace S) :
    (subMeasure S P).map (fun s : S ↦ (⟨s.1, hSX s.2⟩ : X)) = subMeasure X P := by
  let ι : S → X := fun s ↦ ⟨s.1, hSX s.2⟩
  have hι_meas : Measurable ι := (continuous_subtype_val.subtype_mk _).measurable
  ext t ht
  rw [Measure.map_apply hι_meas ht, subMeasure_apply hS P (hι_meas ht), subMeasure_apply hX P ht]
  have himg : Subtype.val '' (ι ⁻¹' t) = (Subtype.val '' t) ∩ S := by
    ext z; simp only [mem_image, mem_preimage, mem_inter_iff, ι]
    refine ⟨fun ⟨s, hs, hsz⟩ ↦ ⟨⟨⟨s.1, hSX s.2⟩, hs, hsz⟩, hsz ▸ s.2⟩,
      fun ⟨⟨x, hxt, hxz⟩, hzS⟩ ↦ ⟨⟨z, hzS⟩, ?_, rfl⟩⟩
    exact (Subtype.ext hxz.symm : (⟨z, hSX hzS⟩ : X) = x).symm ▸ hxt
  rw [himg]
  have hnull : (P : Measure (EuclideanSpace ℝ (Fin n))) ((Subtype.val '' t) \ S) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) (measure_compl_eq_zero_of_mem_probSpace hPS)
  have hunion : Subtype.val '' t = ((Subtype.val '' t) ∩ S) ∪ ((Subtype.val '' t) \ S) :=
    (inter_union_sdiff _ _).symm
  refine le_antisymm (measure_mono inter_subset_left) ?_
  calc
    (P : Measure (EuclideanSpace ℝ (Fin n))) (Subtype.val '' t)
      ≤ (P : Measure _) ((Subtype.val '' t) ∩ S) +
          (P : Measure _) ((Subtype.val '' t) \ S) := by
        conv_lhs => rw [hunion]
        exact measure_union_le _ _
    _ = (P : Measure _) ((Subtype.val '' t) ∩ S) := by rw [hnull, add_zero]

/-- For closed sets `S ⊆ X`, `P ∈ probSpace S`, and Borel `f : X → ℝ`, the Lebesgue expectation
of `restrictFun hSX f` on `S` equals `expectENN X P f`. -/
theorem expectENN_restrictFun {n : ℕ} {X S : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) (hS : IsClosed S) (hSX : S ⊆ X)
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hPS : P ∈ probSpace S)
    {f : X → ℝ} (hf : Measurable f) :
    expectENN S P (restrictFun hSX f) = expectENN X P f := by
  have hι_meas : Measurable (fun s : S ↦ (⟨s.1, hSX s.2⟩ : X)) :=
    (continuous_subtype_val.subtype_mk _).measurable
  have hf_enn : Measurable (fun x : X ↦ ENNReal.ofReal (f x)) := by fun_prop
  rw [expectENN_apply, expectENN_apply, ← subMeasure_map_inclusion hX hS hSX hPS,
    lintegral_map hf_enn hι_meas]
  simp_rw [restrictFun_apply]

/-- For closed sets `S ⊆ X`, `P ∈ probSpace S`, and Borel `f : X → ℝ`, the real Bochner
expectation of `restrictFun hSX f` on `S` equals `expectReal X P f`. -/
theorem expectReal_restrictFun {n : ℕ} {X S : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) (hS : IsClosed S) (hSX : S ⊆ X)
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hPS : P ∈ probSpace S)
    {f : X → ℝ} (hf : Measurable f) :
    expectReal S P (restrictFun hSX f) = expectReal X P f := by
  have hι_meas : Measurable (fun s : S ↦ (⟨s.1, hSX s.2⟩ : X)) :=
    (continuous_subtype_val.subtype_mk _).measurable
  rw [expectReal_apply, expectReal_apply, ← subMeasure_map_inclusion hX hS hSX hPS,
    integral_map hι_meas.aemeasurable hf.aestronglyMeasurable]
  simp_rw [restrictFun_apply]

/-- For closed sets `S ⊆ X`, `P ∈ probSpace S`, and Borel `Φ : X → ℝᵐ`, the vector Bochner
expectation of `restrictFun hSX Φ` on `S` equals `expectVec X P Φ`. -/
theorem expectVec_restrictFun {n m : ℕ} {X S : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) (hS : IsClosed S) (hSX : S ⊆ X)
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hPS : P ∈ probSpace S)
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : Measurable Φ) :
    expectVec S P (restrictFun hSX Φ) = expectVec X P Φ := by
  have hι_meas : Measurable (fun s : S ↦ (⟨s.1, hSX s.2⟩ : X)) :=
    (continuous_subtype_val.subtype_mk _).measurable
  rw [expectVec_apply, expectVec_apply, ← subMeasure_map_inclusion hX hS hSX hPS,
    integral_map hι_meas.aemeasurable hΦ.aestronglyMeasurable]
  simp_rw [restrictFun_apply]

/-- For closed sets `S ⊆ X` and Borel `Φ : X → ℝᵐ`, `𝒫_Φ ∩ 𝒫_S = 𝒫_{Φ|_S}`. -/
theorem probPhi_inter_probSpace_eq {n m : ℕ} {X S : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) (hS : IsClosed S) (hSX : S ⊆ X)
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : Measurable Φ) :
    probPhi X Φ ∩ probSpace S = probPhi S (restrictFun hSX Φ) := by
  ext P; simp only [mem_inter_iff, mem_probPhi_iff]
  have hmeas_l1 : Measurable (fun x : X ↦ l1Norm (Φ x)) := continuous_l1Norm.measurable.comp hΦ
  have hl1_eq : (fun s : S ↦ l1Norm (restrictFun hSX Φ s)) =
      restrictFun hSX (fun x : X ↦ l1Norm (Φ x)) := by ext s; simp [restrictFun_apply]
  rw [hl1_eq]
  refine ⟨fun ⟨⟨_, hfin⟩, hPS⟩ ↦ ⟨hPS, ?_⟩, fun ⟨hPS, hfin⟩ ↦ ⟨⟨probSpace_mono hSX hPS, ?_⟩, hPS⟩⟩
  · rwa [expectENN_restrictFun hX hS hSX hPS hmeas_l1]
  · rwa [← expectENN_restrictFun hX hS hSX hPS hmeas_l1]

/-- Restricting an e-variable `E ∈ eVars X H` along an inclusion `S ⊆ X` of closed sets yields
an e-variable in `eVars S (restrictHyp H S)`. -/
theorem restrictFun_mem_eVars {n : ℕ} {X S : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsClosed X) (hS : IsClosed S) (hSX : S ⊆ X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {E : X → ℝ} (hE : E ∈ eVars X H) :
    restrictFun hSX E ∈ eVars S (restrictHyp H S) := by
  obtain ⟨hE_meas, hE_nn, hE_exp⟩ := isEVariable_iff.mp (mem_eVars_iff.mp hE)
  have hmeas_res : Measurable (restrictFun hSX E) := by
    rw [restrictFun_eq_comp]; exact hE_meas.comp (continuous_subtype_val.subtype_mk _).measurable
  refine mem_eVars_iff.mpr (isEVariable_iff.mpr ⟨hmeas_res,
    fun s ↦ by rw [restrictFun_apply]; exact hE_nn ⟨s.1, hSX s.2⟩, fun P hPR ↦ ?_⟩)
  obtain ⟨hPH, hPS⟩ := mem_restrictHyp_iff.mp hPR
  rw [expectENN_restrictFun hX hS hSX (mem_probSpace_iff.mpr hPS) hE_meas]
  exact hE_exp P hPH

/-- **Lemma 11** (`lemma:Hsfic`): For a hypothesis `H` on a closed set `X` with constraint `Φ`
and any closed subset `S ⊆ X`, `S` is compatible if and only if `0 ∈ conv Φ(S)`; when `S` is
compatible, `restrictHyp H S` is a finitely constrained hypothesis on `S` with constraint
`restrictFun hSX Φ`. -/
theorem lemma_Hsfic {n m : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))}
    {Φ : X → EuclideanSpace ℝ (Fin m)} (hΦ : IsConstraint X H Φ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsClosed S) (hSX : S ⊆ X) :
    (IsCompatibleSet X H S ↔
      (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ (Set.range (restrictFun hSX Φ))) ∧
    (IsCompatibleSet X H S →
      IsFinitelyConstrained S (restrictHyp H S) ∧
      IsConstraint S (restrictHyp H S) (restrictFun hSX Φ) ∧
      restrictHyp H S =
        {P ∈ probPhi S (restrictFun hSX Φ) | expectVec S P (restrictFun hSX Φ) = 0}) := by
  obtain ⟨_, hΦ_cont, hH_eq⟩ := isConstraint_iff.mp hΦ
  let ΦS : S → EuclideanSpace ℝ (Fin m) := restrictFun hSX Φ
  have hΦS_cont : Continuous ΦS := by
    rw [show ΦS = Φ ∘ fun s : S ↦ (⟨s.1, hSX s.2⟩ : X) from restrictFun_eq_comp hSX Φ]
    exact hΦ_cont.comp (continuous_subtype_val.subtype_mk _)
  have hEq : restrictHyp H S = {P ∈ probPhi S ΦS | expectVec S P ΦS = 0} := by
    ext P; rw [mem_restrictHyp_iff, ← mem_probSpace_iff, hH_eq]; simp only [mem_ofPred_eq]
    have hprob := Set.ext_iff.mp (probPhi_inter_probSpace_eq hX hS hSX hΦ_cont.measurable) P
    rw [mem_inter_iff] at hprob
    refine ⟨fun ⟨⟨hPΦ, hexp⟩, hPS⟩ ↦ ⟨hprob.mp ⟨hPΦ, hPS⟩, ?_⟩, fun ⟨hPΦS, hexp⟩ ↦ ?_⟩
    · rwa [expectVec_restrictFun hX hS hSX hPS hΦ_cont.measurable]
    · obtain ⟨hPΦ, hPS⟩ := hprob.mpr hPΦS
      rw [expectVec_restrictFun hX hS hSX hPS hΦ_cont.measurable] at hexp
      exact ⟨⟨hPΦ, hexp⟩, hPS⟩
  have hiff : IsCompatibleSet X H S ↔
      (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ (Set.range ΦS) := by
    refine ⟨fun hcomp ↦ ?_, fun h0 ↦ ?_⟩
    · obtain ⟨_, _, P, hPH, hPsupp⟩ := isCompatibleSet_iff.mp hcomp
      have hPR : P ∈ restrictHyp H S := mem_restrictHyp_iff.mpr ⟨hPH, hPsupp⟩
      rw [hEq] at hPR
      exact lemma_convP_zero_mem hS hΦS_cont.measurable ⟨P, hPR.1, hPR.2⟩
    · classical
      obtain ⟨ι, _, z, w, hz_ran, _, hw_pos, hw_sum, hw_eq⟩ :=
        eq_pos_convex_span_of_mem_convexHull h0
      choose pt hpt using fun i : ι ↦ hz_ran (mem_range_self i)
      let μ : Measure (EuclideanSpace ℝ (Fin n)) :=
        ∑ i : ι, ENNReal.ofReal (w i) • (diracProb (pt i : EuclideanSpace ℝ (Fin n)) : Measure _)
      have hμ_prob : IsProbabilityMeasure μ := ⟨by
        rw [finset_sum_measure_apply]; simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hw_pos i).le, hw_sum, ENNReal.ofReal_one]⟩
      let P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := ⟨μ, hμ_prob⟩
      have hP_coe : (P : Measure (EuclideanSpace ℝ (Fin n))) = μ := rfl
      have hP_supp : (P : Measure (EuclideanSpace ℝ (Fin n))).support ⊆ S := by
        rw [hP_coe, support_finset_sum_measure]; refine iUnion₂_subset fun i _ ↦ ?_
        rw [support_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (hw_pos i)).ne',
          support_diracProb, singleton_subset_iff]; exact (pt i).2
      have hsubP : subMeasure S P = ∑ i : ι, ENNReal.ofReal (w i) • Measure.dirac (pt i) := by
        rw [subMeasure_eq_finset_sum hS Finset.univ
          (fun i ↦ diracProb (pt i).1) (fun i ↦ ENNReal.ofReal (w i)) P hP_coe]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [subMeasure_diracProb hS (pt i)]
      have hint_P : ∀ i ∈ (Finset.univ : Finset ι),
          Integrable ΦS (ENNReal.ofReal (w i) • Measure.dirac (pt i)) := fun i _ ↦
        ((integrable_const (ΦS (pt i))).congr (ae_eq_dirac ΦS).symm).smul_measure
          ENNReal.ofReal_ne_top
      have hP_phiS : P ∈ probPhi S ΦS := (mem_probPhi_iff_integrable hΦS_cont.measurable).mpr
        ⟨mem_probSpace_iff.mpr hP_supp, hsubP ▸ integrable_finsetSum_measure.mpr hint_P⟩
      have hP_expS : expectVec S P ΦS = 0 := by
        rw [expectVec_apply, hsubP, integral_finsetSum_measure hint_P]
        simp only [integral_smul_measure, integral_dirac]
        exact (Finset.sum_congr rfl fun i _ ↦ by
          rw [ENNReal.toReal_ofReal (hw_pos i).le, hpt i]).trans hw_eq
      have hPR : P ∈ restrictHyp H S := hEq ▸ ⟨hP_phiS, hP_expS⟩
      obtain ⟨hPH, hPsupp'⟩ := mem_restrictHyp_iff.mp hPR
      exact isCompatibleSet_iff.mpr ⟨hS, hSX, P, hPH, hPsupp'⟩
  refine ⟨hiff, fun hcomp ↦ ?_⟩
  obtain ⟨_, _, P₀, hP₀H, hP₀_supp⟩ := isCompatibleSet_iff.mp hcomp
  have hhypS : IsHypothesis S (restrictHyp H S) :=
    isHypothesis_iff.mpr ⟨⟨P₀, mem_restrictHyp_iff.mpr ⟨hP₀H, hP₀_supp⟩⟩,
      fun _ hP ↦ mem_probSpace_iff.mpr (mem_restrictHyp_iff.mp hP).2⟩
  have hconS : IsConstraint S (restrictHyp H S) ΦS := isConstraint_iff.mpr ⟨hhypS, hΦS_cont, hEq⟩
  exact ⟨isFinitelyConstrained_iff.mpr ⟨m, ΦS, hconS⟩, hconS, hEq⟩

/-- **Lemma 12** (`lemma:comsupp`): Let `H` be a properly constrained hypothesis on a closed set
`X ⊆ ℝⁿ` and `S ⊆ X` a compatible set. Then `S` is a matching set for `H` if and only if
`restrictHyp H S` is a properly constrained hypothesis on `S`. -/
theorem lemma_comsupp {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsProperlyConstrained X H)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsCompatibleSet X H S) :
    IsMatchingSet X H S ↔ IsProperlyConstrained S (restrictHyp H S) := by
  obtain ⟨hS_closed, hSX, _⟩ := isCompatibleSet_iff.mp hS
  obtain ⟨_, Φ, hΦ⟩ := isFinitelyConstrained_iff.mp hH.isFinitelyConstrained
  have hfinS : IsFinitelyConstrained S (restrictHyp H S) :=
    ((lemma_Hsfic hX hΦ hS_closed hSX).2 hS).1
  rw [lemma_profull hS_closed hfinS, isMatchingSet_iff]
  exact ⟨fun ⟨_, _, P, hPH, hsupp⟩ ↦ ⟨P, mem_restrictHyp_iff.mpr ⟨hPH, hsupp.subset⟩, hsupp⟩,
    fun ⟨P, hPR, hsupp⟩ ↦ ⟨hS_closed, hSX, P, (mem_restrictHyp_iff.mp hPR).1, hsupp⟩⟩

private lemma isMatchingSet_biUnion {ι : Type*} {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsProperlyConstrained X H)
    (t : Finset ι) (S : ι → Set (EuclideanSpace ℝ (Fin n))) (ht : t.Nonempty)
    (hmatch : ∀ i ∈ t, IsMatchingSet X H (S i)) :
    IsMatchingSet X H (⋃ i ∈ t, S i) := by
  classical
  obtain ⟨_, Φ, hΦ_prop⟩ := isProperlyConstrained_iff.mp hH
  have hΦ_con : IsConstraint X H Φ := (isProperConstraint_iff.mp hΦ_prop).1
  obtain ⟨⟨P₀, _⟩, _⟩ := isHypothesis_iff.mp hH.isHypothesis
  have hcl : IsClosed (⋃ i ∈ t, S i) :=
    t.finite_toSet.isClosed_biUnion fun i hi ↦ (isMatchingSet_iff.mp (hmatch i hi)).1
  have hsubX : (⋃ i ∈ t, S i) ⊆ X :=
    iUnion₂_subset fun i hi ↦ (isMatchingSet_iff.mp (hmatch i hi)).2.1
  let P : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) := fun i ↦
    if hi : i ∈ t then (isMatchingSet_iff.mp (hmatch i hi)).2.2.choose else P₀
  have hP_mem : ∀ i ∈ t, P i ∈ H := fun i hi ↦ by
    simp only [P, hi, ↓reduceDIte]; exact (isMatchingSet_iff.mp (hmatch i hi)).2.2.choose_spec.1
  have hP_supp : ∀ i ∈ t, (P i : Measure (EuclideanSpace ℝ (Fin n))).support = S i :=
    fun i hi ↦ by
      simp only [P, hi, ↓reduceDIte]; exact (isMatchingSet_iff.mp (hmatch i hi)).2.2.choose_spec.2
  have hcard_pos : (0 : ℝ) < t.card := Nat.cast_pos.mpr ht.card_pos
  let w : ι → ℝ := fun _ ↦ (t.card : ℝ)⁻¹
  have hw_pos : ∀ i ∈ t, 0 < w i := fun _ _ ↦ inv_pos.mpr hcard_pos
  have hw_sum : ∑ i ∈ t, w i = 1 := by simp [w, hcard_pos.ne']
  obtain ⟨Q, hQH, _, hQ_supp⟩ :=
    finset_convex_comb_mem_constraint hX hΦ_con t P hP_mem w hw_pos hw_sum
  exact isMatchingSet_iff.mpr ⟨hcl, hsubX, Q, hQH, hQ_supp.trans (iUnion₂_congr hP_supp)⟩

/-- **Lemma 13** (`lemma:finprocont`): For a properly constrained hypothesis `H` on a closed set
`X ⊆ ℝⁿ`, any non-empty finite union of matching sets is a matching set, and every finite subset
`S ⊆ X` is contained in a finite matching set `S'`. -/
theorem lemma_finprocont {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsProperlyConstrained X H) :
    (∀ {ι : Type*} (t : Finset ι) (S : ι → Set (EuclideanSpace ℝ (Fin n))),
      t.Nonempty → (∀ i ∈ t, IsMatchingSet X H (S i)) →
        IsMatchingSet X H (⋃ i ∈ t, S i)) ∧
    (∀ S : Set (EuclideanSpace ℝ (Fin n)), S.Finite → S ⊆ X →
      ∃ S' : Set (EuclideanSpace ℝ (Fin n)), S'.Finite ∧ S ⊆ S' ∧ IsMatchingSet X H S') := by
  classical
  have hH_hyp : IsHypothesis X H := hH.isHypothesis
  obtain ⟨⟨P₀, _⟩, hH_sub⟩ := isHypothesis_iff.mp hH_hyp
  refine ⟨fun t S ht hmatch ↦ isMatchingSet_biUnion hX hH t S ht hmatch,
    fun S hS_fin hSX ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · obtain ⟨x₀, hx₀⟩ := hH_hyp.nonempty_domain
    obtain ⟨P, hPH, hP_fin, _, _⟩ := lemma_prored hX hH ⟨x₀, hx₀⟩
    exact ⟨(P : Measure (EuclideanSpace ℝ (Fin n))).support, hP_fin, empty_subset _,
      isMatchingSet_iff.mpr ⟨Measure.isClosed_support, mem_probSpace_iff.mp (hH_sub hPH),
        P, hPH, rfl⟩⟩
  · let t : Finset (EuclideanSpace ℝ (Fin n)) := hS_fin.toFinset
    have ht_ne : t.Nonempty := (hS_fin.toFinset_nonempty).mpr hS_ne
    have htX : ∀ z ∈ t, z ∈ X := fun z hz ↦ hSX ((hS_fin.mem_toFinset).mp hz)
    let Pz : EuclideanSpace ℝ (Fin n) → ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
      fun z ↦ if hz : z ∈ t then (lemma_prored hX hH ⟨z, htX z hz⟩).choose else P₀
    let Sz : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
      fun z ↦ (Pz z : Measure (EuclideanSpace ℝ (Fin n))).support
    have hPz_spec : ∀ z ∈ t, Pz z ∈ H ∧ (Sz z).Finite ∧ z ∈ Sz z := fun z hz ↦ by
      have hspec := (lemma_prored hX hH ⟨z, htX z hz⟩).choose_spec
      simp only [Pz, Sz, hz, ↓reduceDIte]
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
    have hSz_match : ∀ z ∈ t, IsMatchingSet X H (Sz z) := fun z hz ↦
      isMatchingSet_iff.mpr ⟨Measure.isClosed_support,
        mem_probSpace_iff.mp (hH_sub (hPz_spec z hz).1), Pz z, (hPz_spec z hz).1, rfl⟩
    exact ⟨⋃ z ∈ t, Sz z, t.finite_toSet.biUnion (fun z hz ↦ (hPz_spec z hz).2.1),
      fun z hz ↦ mem_iUnion₂.mpr ⟨z, (hS_fin.mem_toFinset).mpr hz,
        (hPz_spec z ((hS_fin.mem_toFinset).mpr hz)).2.2⟩,
      isMatchingSet_biUnion hX hH t Sz ht_ne hSz_match⟩

end Papers.arxiv_2412_21125
