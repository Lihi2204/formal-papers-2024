module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Martyn, "The discrete charm of
   iterated function systems. A computer scientist's perspective on approximation of IFS
   invariant sets and measures", arXiv:2410.15139, https://arxiv.org/abs/2410.15139v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15139.HyperbolicApprox
public import Papers.arxiv_2410_15139.RandomAffineContractions
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Weak Convergence of DIFS Stationary Distributions to the IFS Invariant Measure

Formalization of the Markov operator characterization and Theorem 6.12
(`\label{thm_conv2invmeasure}`, lines 74–78, 99, 1022–1055) of Tomasz Martyn,
*"The discrete charm of iterated function systems. A computer scientist's perspective on
approximation of IFS invariant sets and measures"*, `arXiv:2410.15139v1`:

* `ifsMarkovOp`, `IsIFSInvariantMeasure`: the IFS Markov transfer operator
  $T^*(\mu) = \sum_{i \in \iota} q_i\, \mu \circ w_i^{-1}$ and its Borel invariant probability
  measures.
* `ifsCodingMap`, `measurable_ifsCodingMap`, `ifsInvariantMeasure`: the continuous symbolic
  coding map $\pi : \iota^{\mathbb{N}} \to A_\infty$ and the canonical invariant measure
  $\pi_\infty = \pi_* \beta_q$ pushed forward from `Dynamics.bernoulliSymMeasure q`.
* `tendsto_iterate_ifsMarkovOp`, `existsUnique_isIFSInvariantMeasure`: global weak attractivity
  $(T^*)^{\circ m} \mu \Rightarrow \pi_\infty$ and uniqueness of the invariant probability
  measure.
* `forall_pos_exists_delta_abs_tsum_sub_integral_lt`, `tendsto_tsum_stationary_measure_integral`,
  `tendsto_probMeasure_stationary_of_difs`: Theorem 6.12 — uniform
  weak convergence $\pi_k(\delta) \Rightarrow \pi_\infty$ as $\delta \to 0^+$ for arbitrary
  selections of DIFS stationary distributions supported on positive recurrent classes.
* `exists_nonvacuous_weak_conv_euclid2`: joint intended-domain non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` uniting Theorem 6.7, Corollary 6.8, Lemma 6.9, Theorem 6.10,
  Corollary 6.11, and Theorem 6.12.

* Source discrepancies: None in Section 6.4 (`thm_conv2invmeasure`); see
  `README.md#formalization-notes`
  for Section 4
  errata (Remark 4.1 and the radius typo in the proof of Theorem 4.7 in `GridAndAbsorbing.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2410_15139

open BoundedContinuousFunction Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

/-! ### Section 1: IFS Markov Operator and Invariant Probability Measures -/

section IFSMarkovOperator

variable {E ι : Type*} [MeasurableSpace E] [Fintype ι]

/-- The IFS Markov operator $T^*(\mu) = \sum_{i \in \iota} q_i \, (\mu \circ w_i^{-1})$. -/
noncomputable def ifsMarkovOp (w : ι → E → E) (q : ι → ℝ) (μ : Measure E) : Measure E :=
  ∑ i : ι, ENNReal.ofReal (q i) • μ.map (w i)

lemma ifsMarkovOp_def (w : ι → E → E) (q : ι → ℝ) (μ : Measure E) :
    ifsMarkovOp w q μ = ∑ i : ι, ENNReal.ofReal (q i) • μ.map (w i) := rfl

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace β]
    (s : Finset α) (m : α → Measure β) (t : Set β) :
    (∑ i ∈ s, m i) t = ∑ i ∈ s, m i t := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp

@[simp, grind =]
lemma ifsMarkovOp_apply (w : ι → E → E) (q : ι → ℝ) (μ : Measure E) (s : Set E) :
    ifsMarkovOp w q μ s = ∑ i : ι, ENNReal.ofReal (q i) * μ.map (w i) s := by
  rw [ifsMarkovOp_def, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul]

lemma isProbabilityMeasure_ifsMarkovOp {w : ι → E → E} {q : ι → ℝ} {μ : Measure E}
    [IsProbabilityMeasure μ] (hw : ∀ i, Measurable (w i)) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i : ι, q i = 1) : IsProbabilityMeasure (ifsMarkovOp w q μ) := by
  refine ⟨?_⟩
  rw [ifsMarkovOp_apply]
  have hmap : ∀ i : ι, μ.map (w i) Set.univ = 1 := fun i ↦ by
    rw [Measure.map_apply (hw i) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  simp_rw [hmap, mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hq0 i), hq1,
    ENNReal.ofReal_one]

lemma isProbabilityMeasure_iterate_ifsMarkovOp {w : ι → E → E} {q : ι → ℝ} {μ : Measure E}
    [IsProbabilityMeasure μ] (hw : ∀ i, Measurable (w i)) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i : ι, q i = 1) (m : ℕ) : IsProbabilityMeasure ((ifsMarkovOp w q)^[m] μ) := by
  induction m with
  | zero => simpa using ‹IsProbabilityMeasure μ›
  | succ m ih =>
    rw [iterate_succ_apply']
    exact isProbabilityMeasure_ifsMarkovOp hw hq0 hq1

lemma integral_ifsMarkovOp {w : ι → E → E} {q : ι → ℝ} {μ : Measure E} [IsFiniteMeasure μ]
    (hw : ∀ i, Measurable (w i)) (hq0 : ∀ i, 0 ≤ q i) {f : E → ℝ} (hf_m : Measurable f)
    {C : ℝ} (hf_b : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂(ifsMarkovOp w q μ) = ∑ i : ι, q i * ∫ x, f (w i x) ∂μ := by
  have hint_i : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable f (ENNReal.ofReal (q i) • μ.map (w i)) := fun i _ ↦ by
    have _ : IsFiniteMeasure (μ.map (w i)) := Measure.isFiniteMeasure_map μ (w i)
    have hint : Integrable f (μ.map (w i)) :=
      Integrable.of_bound hf_m.aestronglyMeasurable C
        (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hf_b x)
    exact hint.smul_measure ENNReal.ofReal_ne_top
  rw [ifsMarkovOp_def, integral_finsetSum_measure hint_i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (hq0 i),
    MeasureTheory.integral_map (hw i).aemeasurable hf_m.aestronglyMeasurable]

private lemma sum_wordsOfLengthFinset_succ {α : Type*} [Fintype α] (m : ℕ)
    (g : Dynamics.Word α → ℝ) :
    ∑ u ∈ Dynamics.wordsOfLengthFinset α (m + 1), g u =
      ∑ i : α, ∑ u ∈ Dynamics.wordsOfLengthFinset α m, g (i :: u) := by
  let s : Finset (α × Dynamics.Word α) := Finset.univ ×ˢ Dynamics.wordsOfLengthFinset α m
  let emb : α × Dynamics.Word α ↪ Dynamics.Word α :=
    ⟨fun p ↦ p.1 :: p.2, fun _ _ h ↦ Prod.ext (List.cons.inj h).1 (List.cons.inj h).2⟩
  have himg : s.map emb = Dynamics.wordsOfLengthFinset α (m + 1) := by
    ext w
    simp only [s, emb, Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and,
      Dynamics.mem_wordsOfLengthFinset_iff]
    constructor
    · rintro ⟨⟨i, u⟩, hu, rfl⟩
      change (i :: u).length = m + 1
      simp [hu]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons i u => exact ⟨⟨i, u⟩, Nat.succ.inj hw, rfl⟩
  rw [← himg, Finset.sum_map, Finset.sum_product]
  rfl

lemma integral_iterate_ifsMarkovOp {w : ι → E → E} {q : ι → ℝ} {μ : Measure E}
    [IsProbabilityMeasure μ] (hw : ∀ i, Measurable (w i)) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i : ι, q i = 1) (m : ℕ) {f : E → ℝ} (hf_m : Measurable f) {C : ℝ}
    (hf_b : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂((ifsMarkovOp w q)^[m] μ) =
      ∑ u ∈ Dynamics.wordsOfLengthFinset ι m,
        Dynamics.wordProd q u * ∫ x, f (Dynamics.wordMap w u x) ∂μ := by
  induction m generalizing f with
  | zero => simp [Dynamics.wordsOfLengthFinset_zero]
  | succ m ih =>
    have _ := isProbabilityMeasure_iterate_ifsMarkovOp (μ := μ) hw hq0 hq1 m
    rw [iterate_succ_apply', integral_ifsMarkovOp hw hq0 hf_m hf_b, sum_wordsOfLengthFinset_succ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := ih (f := fun x ↦ f (w i x)) (hf_m.comp (hw i)) fun x ↦ hf_b (w i x)
    rw [hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Dynamics.wordProd_cons, Dynamics.wordMap_cons, Function.comp_apply, mul_assoc]

/-- A Borel probability measure $\pi$ on `E` is an invariant measure of the IFS `(w, q)` with
positive weights $q_i > 0$ summing to $1$ if $T^*(\pi) = \pi$. -/
def IsIFSInvariantMeasure (w : ι → E → E) (q : ι → ℝ) (π : Measure E) : Prop :=
  IsProbabilityMeasure π ∧ (∀ i : ι, 0 < q i) ∧ (∑ i : ι, q i = 1) ∧ ifsMarkovOp w q π = π

lemma isIFSInvariantMeasure_def (w : ι → E → E) (q : ι → ℝ) (π : Measure E) :
    IsIFSInvariantMeasure w q π =
      (IsProbabilityMeasure π ∧ (∀ i : ι, 0 < q i) ∧ (∑ i : ι, q i = 1) ∧
        ifsMarkovOp w q π = π) := rfl

@[simp, grind =]
lemma isIFSInvariantMeasure_iff {w : ι → E → E} {q : ι → ℝ} {π : Measure E} :
    IsIFSInvariantMeasure w q π ↔
      IsProbabilityMeasure π ∧ (∀ i : ι, 0 < q i) ∧ (∑ i : ι, q i = 1) ∧
        ifsMarkovOp w q π = π := Iff.rfl

lemma IsIFSInvariantMeasure.isProbabilityMeasure {w : ι → E → E} {q : ι → ℝ} {π : Measure E}
    (h : IsIFSInvariantMeasure w q π) : IsProbabilityMeasure π := h.1

lemma IsIFSInvariantMeasure.weight_pos {w : ι → E → E} {q : ι → ℝ} {π : Measure E}
    (h : IsIFSInvariantMeasure w q π) (i : ι) : 0 < q i := h.2.1 i

lemma IsIFSInvariantMeasure.sum_weights {w : ι → E → E} {q : ι → ℝ} {π : Measure E}
    (h : IsIFSInvariantMeasure w q π) : ∑ i : ι, q i = 1 := h.2.2.1

lemma IsIFSInvariantMeasure.markovOp_eq {w : ι → E → E} {q : ι → ℝ} {π : Measure E}
    (h : IsIFSInvariantMeasure w q π) : ifsMarkovOp w q π = π := h.2.2.2

lemma isIFSInvariantMeasure_iff_forall_integral_bcf [TopologicalSpace E] [HasOuterApproxClosed E]
    [BorelSpace E] {w : ι → E → E} (hw : ∀ i, Continuous (w i)) {q : ι → ℝ} {π : Measure E} :
    IsIFSInvariantMeasure w q π ↔
      IsProbabilityMeasure π ∧ (∀ i : ι, 0 < q i) ∧ (∑ i : ι, q i = 1) ∧
        ∀ f : E →ᵇ ℝ, ∑ i : ι, q i * ∫ x, f (w i x) ∂π = ∫ x, f x ∂π := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun f ↦ ?_⟩, fun ⟨hprob, hpos, hsum, hall⟩ ↦ ?_⟩
  · have _ := h.1
    rw [← integral_ifsMarkovOp (fun i ↦ (hw i).measurable) (fun i ↦ (h.weight_pos i).le)
      f.continuous.measurable (fun x ↦ by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x),
      h.markovOp_eq]
  · refine ⟨hprob, hpos, hsum, ?_⟩
    have _ := isProbabilityMeasure_ifsMarkovOp (μ := π) (fun i ↦ (hw i).measurable)
      (fun i ↦ (hpos i).le) hsum
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    rw [integral_ifsMarkovOp (fun i ↦ (hw i).measurable) (fun i ↦ (hpos i).le)
      f.continuous.measurable (fun x ↦ by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x),
      hall f]

end IFSMarkovOperator

/-! ### Section 2: Coding Map Measurability, Canonical Invariant Measure, and Uniqueness -/

section CanonicalInvariantMeasure

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The unique symbolic coding map $\pi : (\mathbb{N} \to \iota) \to A_\infty$ of a hyperbolic
IFS `w` on finite-dimensional normed space `E`. -/
noncomputable def ifsCodingMap (b : Module.Basis (Fin n) ℝ E) {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) : (ℕ → ι) → E :=
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  Classical.choose (Dynamics.existsUnique_codingMap (isHyperbolicIFSWith_maxContractFactor hw))

lemma isCodingMap_ifsCodingMap (b : Module.Basis (Fin n) ℝ E) {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) :
    let _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    let _ : Nonempty E := ⟨0⟩
    Dynamics.IsCodingMap w
      ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor : Set E)
      (ifsCodingMap b hw) := by
  intro _ _ _
  have hspec := Classical.choose_spec
    (Dynamics.existsUnique_codingMap (isHyperbolicIFSWith_maxContractFactor hw))
  rw [← (isHyperbolicIFSWith_maxContractFactor hw).attractor_eq]
  exact hspec.1

lemma tendsto_wordMap_ifsCodingMap (b : Module.Basis (Fin n) ℝ E) {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) (x₀ : E) (ω : ℕ → ι) :
    Tendsto (fun m : ℕ ↦ Dynamics.wordMap w (Dynamics.seqRestrict ω m) x₀)
      atTop (𝓝 (ifsCodingMap b hw ω)) := by
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hcod := isCodingMap_ifsCodingMap b hw
  set lmax := maxContractFactor r
  have hl_lt : (lmax : ℝ) < 1 := NNReal.coe_lt_one.mpr (maxContractFactor_lt_one fun i ↦ (hw i).1)
  have hA_comp : IsCompact
      ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor : Set E) :=
    ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor).isCompact
  let D : ℝ := Metric.diam (insert x₀
    ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor : Set E))
  have htend : Tendsto (fun m : ℕ ↦ (lmax : ℝ) ^ m * D) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one lmax.coe_nonneg hl_lt).mul_const D
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) htend)
  have hω_eq : ifsCodingMap b hw ω =
      Dynamics.wordMap w (Dynamics.seqRestrict ω m)
        (ifsCodingMap b hw (Dynamics.seqShift^[m] ω)) := by
    conv_lhs => rw [← Dynamics.seqAppendWord_seqRestrict_seqShift ω m, hcod.map_seqAppendWord]
  have hmemA : ifsCodingMap b hw (Dynamics.seqShift^[m] ω) ∈
      ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor : Set E) :=
    hcod.mem_attractor _
  have hbdd : Bornology.IsBounded (insert x₀
      ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor : Set E)) :=
    (Bornology.isBounded_singleton.union hA_comp.isBounded).subset (fun y hy ↦ hy)
  have hdx : dist x₀ (ifsCodingMap b hw (Dynamics.seqShift^[m] ω)) ≤ D :=
    Metric.dist_le_diam_of_mem hbdd (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hmemA)
  have hlip :=
    Dynamics.lipschitzWith_wordMap (isHyperbolicIFSWith_maxContractFactor hw).lipschitzWith
      (Dynamics.seqRestrict ω m)
  rw [Dynamics.length_seqRestrict] at hlip
  calc dist (Dynamics.wordMap w (Dynamics.seqRestrict ω m) x₀) (ifsCodingMap b hw ω)
      ≤ ((lmax : ℝ) ^ m) * dist x₀ (ifsCodingMap b hw (Dynamics.seqShift^[m] ω)) := by
          conv_lhs => rw [hω_eq]
          simpa only [NNReal.coe_pow] using hlip.dist_le_mul _ _
    _ ≤ (lmax : ℝ) ^ m * D := mul_le_mul_of_nonneg_left hdx (pow_nonneg lmax.coe_nonneg m)

lemma measurable_ifsCodingMap (b : Module.Basis (Fin n) ℝ E) [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) :
    Measurable (ifsCodingMap b hw) := by
  have huncurry : Measurable (uncurry w) := by
    intro s hs
    have hpre : uncurry w ⁻¹' s = ⋃ i : ι, ({i} : Set ι) ×ˢ (w i ⁻¹' s) := by
      ext ⟨i, x⟩
      simp [Set.mem_preimage, Set.mem_prod]
    rw [hpre]
    exact MeasurableSet.iUnion fun i ↦
      MeasurableSet.of_discrete.prod (hs.preimage (hw i).toLipschitzWith.continuous.measurable)
  have hstep : ∀ m : ℕ, Measurable (fun ω : ℕ → ι ↦
      Dynamics.wordMap w (Dynamics.seqRestrict ω m) 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hshift : Measurable (Dynamics.seqShift : (ℕ → ι) → ℕ → ι) :=
        measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + 1)
      have heq : (fun ω : ℕ → ι ↦ Dynamics.wordMap w (Dynamics.seqRestrict ω (m + 1)) 0) =
          uncurry w ∘ fun ω ↦
            (ω 0, Dynamics.wordMap w (Dynamics.seqRestrict (Dynamics.seqShift ω) m) 0) := by
        ext ω
        simp [Dynamics.seqRestrict_succ, Dynamics.wordMap_cons]
      rw [heq]
      exact huncurry.comp ((measurable_pi_apply 0).prodMk (ih.comp hshift))
  exact measurable_of_tendsto_metrizable hstep
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_wordMap_ifsCodingMap b hw 0 ω)

/-- The canonical invariant measure $\pi_\infty$ of a hyperbolic IFS `(w, q)`, defined as the
pushforward of `Dynamics.bernoulliSymMeasure q` along `ifsCodingMap b hw`. -/
noncomputable def ifsInvariantMeasure (b : Module.Basis (Fin n) ℝ E) [MeasurableSpace E]
    {w : ι → E → E} {r : ι → ℝ≥0} (hw : ∀ i : ι, ContractingWith (r i) (w i))
    (q : ι → ℝ) : Measure E :=
  let _ : MeasurableSpace ι := ⊤
  (Dynamics.bernoulliSymMeasure q).map (ifsCodingMap b hw)

lemma ifsInvariantMeasure_def (b : Module.Basis (Fin n) ℝ E) [MeasurableSpace E]
    {w : ι → E → E} {r : ι → ℝ≥0} (hw : ∀ i : ι, ContractingWith (r i) (w i)) (q : ι → ℝ) :
    ifsInvariantMeasure b hw q =
      let _ : MeasurableSpace ι := ⊤
      (Dynamics.bernoulliSymMeasure q).map (ifsCodingMap b hw) := rfl

omit [Nonempty ι] in
private lemma isProbabilityMeasure_discreteWeights [MeasurableSpace ι]
    {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1) :
    IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (q i) • Measure.dirac i) :=
  ⟨by
    rw [finset_sum_measure_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hq0 i), hq1, ENNReal.ofReal_one]⟩

omit [Nonempty ι] in
private lemma bernoulliSymMeasure_eq_sum_map_seqPrepend [MeasurableSpace ι]
    {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1) :
    Dynamics.bernoulliSymMeasure q =
      ∑ i : ι, ENNReal.ofReal (q i) •
        (Dynamics.bernoulliSymMeasure q).map (Dynamics.seqPrepend i) := by
  classical
  set μ₀ : Measure ι := ∑ i : ι, ENNReal.ofReal (q i) • Measure.dirac i
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_discreteWeights hq0 hq1
  symm
  refine Measure.eq_infinitePi (μ := fun _ : ℕ ↦ μ₀) fun s u hu ↦ ?_
  let s' : Finset ℕ := (Finset.range (s.sup id)).filter fun k ↦ k + 1 ∈ s
  have hs'_mem : ∀ k : ℕ, k ∈ s' ↔ k + 1 ∈ s := fun k ↦ by
    simp only [s', Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hk ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Finset.le_sup (f := id) hk)
  have hpre : ∀ i : ι, Dynamics.seqPrepend i ⁻¹' Set.pi (s : Set ℕ) u =
      if 0 ∈ s then if i ∈ u 0 then Set.pi (s' : Set ℕ) (fun k ↦ u (k + 1)) else ∅
      else Set.pi (s' : Set ℕ) (fun k ↦ u (k + 1)) := fun i ↦ by
    ext ω
    by_cases h0 : 0 ∈ s
    · by_cases hi : i ∈ u 0
      · simp only [h0, hi, ↓reduceIte, mem_preimage, Set.mem_pi, Finset.mem_coe, hs'_mem]
        exact ⟨fun h k hk ↦ h (k + 1) hk, fun h n hn ↦ by
          cases n with | zero => simpa using hi | succ k => exact h k hn⟩
      · simp only [h0, hi, ↓reduceIte, mem_preimage, Set.mem_pi, Finset.mem_coe,
          mem_empty_iff_false, iff_false, not_forall]
        exact ⟨0, h0, by simpa using hi⟩
    · simp only [h0, ↓reduceIte, mem_preimage, Set.mem_pi, Finset.mem_coe, hs'_mem]
      exact ⟨fun h k hk ↦ h (k + 1) hk, fun h n hn ↦ by
        cases n with | zero => exact (h0 hn).elim | succ k => exact h k hn⟩
  have hprod_s' : ∏ k ∈ s', μ₀ (u (k + 1)) = ∏ n ∈ s.erase 0, μ₀ (u n) :=
    Finset.prod_nbij (· + 1) (fun k hk ↦ Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k,
      (hs'_mem k).mp hk⟩) (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun n hn ↦ by
        obtain ⟨hn0, hns⟩ := Finset.mem_erase.mp hn
        cases n with | zero => exact (hn0 rfl).elim | succ k => exact ⟨k, (hs'_mem k).mpr hns, rfl⟩)
      (fun _ _ ↦ rfl)
  have hmeas_prep : ∀ i : ι, Measurable (Dynamics.seqPrepend i : (ℕ → ι) → ℕ → ι) := fun i ↦
    measurable_pi_iff.mpr fun k ↦ by
      cases k with
      | zero => simpa only [Dynamics.seqPrepend_zero] using measurable_const
      | succ j => simpa only [Dynamics.seqPrepend_succ] using measurable_pi_apply j
  rw [finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul]
  simp_rw [Measure.map_apply (hmeas_prep _)
    (MeasurableSet.pi s.countable_toSet fun k _ ↦ hu k), hpre]
  by_cases h0 : 0 ∈ s
  · simp only [h0, ↓reduceIte]
    have hterm : ∀ i : ι, ENNReal.ofReal (q i) * Dynamics.bernoulliSymMeasure q
          (if i ∈ u 0 then Set.pi (s' : Set ℕ) (fun k ↦ u (k + 1)) else ∅) =
        (ENNReal.ofReal (q i) * (if i ∈ u 0 then 1 else 0)) * ∏ k ∈ s', μ₀ (u (k + 1)) :=
      fun i ↦ by
      split_ifs with hi
      · rw [mul_one, Dynamics.bernoulliSymMeasure_def,
          Measure.infinitePi_pi _ (fun k _ ↦ hu (k + 1))]
      · simp
    simp_rw [hterm, ← Finset.sum_mul, hprod_s']
    rw [show (∑ i : ι, ENNReal.ofReal (q i) * if i ∈ u 0 then (1 : ℝ≥0∞) else 0) = μ₀ (u 0) by
        change _ = (∑ i : ι, ENNReal.ofReal (q i) • Measure.dirac i) (u 0)
        rw [finset_sum_measure_apply]
        simp [Measure.dirac_apply' _ (hu 0), Set.indicator_apply],
      Finset.mul_prod_erase s (fun n ↦ μ₀ (u n)) h0]
  · simp only [h0, ↓reduceIte]
    rw [← Finset.sum_mul, show (∑ i : ι, ENNReal.ofReal (q i)) = 1 by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hq0 i), hq1, ENNReal.ofReal_one],
      one_mul, Dynamics.bernoulliSymMeasure_def,
      Measure.infinitePi_pi _ (fun k _ ↦ hu (k + 1)), hprod_s', Finset.erase_eq_of_notMem h0]

private lemma isProbabilityMeasure_bernoulliMap (b : Module.Basis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {w : ι → E → E} {r : ι → ℝ≥0} (hw : ∀ i : ι, ContractingWith (r i) (w i))
    {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i : ι, q i = 1) :
    IsProbabilityMeasure ((Dynamics.bernoulliSymMeasure q).map (ifsCodingMap b hw)) := by
  have _ := isProbabilityMeasure_discreteWeights hq0 hq1
  rw [Measure.isProbabilityMeasure_map_iff (measurable_ifsCodingMap b hw).aemeasurable,
    Dynamics.bernoulliSymMeasure_def]
  infer_instance

theorem isProbabilityMeasure_ifsInvariantMeasure (b : Module.Basis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i : ι, q i = 1) :
    IsProbabilityMeasure (ifsInvariantMeasure b hw q) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  change IsProbabilityMeasure ((Dynamics.bernoulliSymMeasure q).map (ifsCodingMap b hw))
  exact isProbabilityMeasure_bernoulliMap b hw hq0 hq1

private lemma bernoulliMap_attractor_compl_eq_zero (b : Module.Basis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {w : ι → E → E} {r : ι → ℝ≥0} (hw : ∀ i : ι, ContractingWith (r i) (w i)) (q : ι → ℝ) :
    let _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    let _ : Nonempty E := ⟨0⟩
    ((Dynamics.bernoulliSymMeasure q).map (ifsCodingMap b hw))
      ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor : Set E)ᶜ = 0 := by
  intro _ _ _
  have hA_closed : IsClosed
      ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor : Set E) :=
    ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor).isCompact.isClosed
  rw [Measure.map_apply (measurable_ifsCodingMap b hw) hA_closed.measurableSet.compl]
  have hpre : ifsCodingMap b hw ⁻¹'
      ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor : Set E)ᶜ = ∅ := by
    ext ω
    simp [(isCodingMap_ifsCodingMap b hw).mem_attractor ω]
  rw [hpre, measure_empty]

theorem ifsInvariantMeasure_attractor_compl_eq_zero (b : Module.Basis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) (q : ι → ℝ) :
    let _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    let _ : Nonempty E := ⟨0⟩
    ifsInvariantMeasure b hw q
      ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor : Set E)ᶜ = 0 := by
  intro _ _ _
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  change ((Dynamics.bernoulliSymMeasure q).map (ifsCodingMap b hw)) _ = 0
  exact bernoulliMap_attractor_compl_eq_zero b hw q

private lemma ifsMarkovOp_bernoulliMap (b : Module.Basis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {w : ι → E → E} {r : ι → ℝ≥0} (hw : ∀ i : ι, ContractingWith (r i) (w i))
    {q : ι → ℝ} (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : ι, q i = 1) :
    ifsMarkovOp w q ((Dynamics.bernoulliSymMeasure q).map (ifsCodingMap b hw)) =
      (Dynamics.bernoulliSymMeasure q).map (ifsCodingMap b hw) := by
  have hcod := isCodingMap_ifsCodingMap b hw
  have hmeas_c : Measurable (ifsCodingMap b hw) := measurable_ifsCodingMap b hw
  have hmeas_p : ∀ i : ι, Measurable (Dynamics.seqPrepend i : (ℕ → ι) → ℕ → ι) := fun i ↦
    measurable_pi_iff.mpr fun k ↦ by
      cases k with
      | zero => simpa only [Dynamics.seqPrepend_zero] using measurable_const
      | succ j => simpa only [Dynamics.seqPrepend_succ] using measurable_pi_apply j
  ext s hs
  rw [ifsMarkovOp_apply, Measure.map_apply hmeas_c hs]
  symm
  calc Dynamics.bernoulliSymMeasure q (ifsCodingMap b hw ⁻¹' s)
      = ∑ i : ι, ENNReal.ofReal (q i) *
          (Dynamics.bernoulliSymMeasure q).map (Dynamics.seqPrepend i)
            (ifsCodingMap b hw ⁻¹' s) := by
          conv_lhs =>
            rw [bernoulliSymMeasure_eq_sum_map_seqPrepend (fun i ↦ (hq_pos i).le) hq_sum]
          rw [finset_sum_measure_apply]
          simp only [smul_apply, smul_eq_mul]
    _ = ∑ i : ι, ENNReal.ofReal (q i) *
          ((Dynamics.bernoulliSymMeasure q).map (ifsCodingMap b hw)).map (w i) s := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          rw [Measure.map_apply (hmeas_p i) (hmeas_c hs),
            Measure.map_apply (hw i).toLipschitzWith.continuous.measurable hs,
            Measure.map_apply hmeas_c
              (hs.preimage (hw i).toLipschitzWith.continuous.measurable)]
          congr 1
          ext ω
          simp [hcod.map_seqPrepend i ω]

theorem isIFSInvariantMeasure_ifsInvariantMeasure (b : Module.Basis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) {q : ι → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i : ι, q i = 1) :
    IsIFSInvariantMeasure w q (ifsInvariantMeasure b hw q) := by
  refine ⟨isProbabilityMeasure_ifsInvariantMeasure b hw (fun i ↦ (hq_pos i).le) hq_sum,
    hq_pos, hq_sum, ?_⟩
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  change ifsMarkovOp w q ((Dynamics.bernoulliSymMeasure q).map (ifsCodingMap b hw)) =
    (Dynamics.bernoulliSymMeasure q).map (ifsCodingMap b hw)
  exact ifsMarkovOp_bernoulliMap b hw hq_pos hq_sum

theorem tendsto_iterate_ifsMarkovOp (b : Module.Basis (Fin n) ℝ E) [MeasurableSpace E]
    [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0} (hw : ∀ i : ι, ContractingWith (r i) (w i))
    {q : ι → ℝ} (hq_pos : ∀ i, 0 < q i) (hq_sum : ∑ i : ι, q i = 1)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    Tendsto (fun m : ℕ ↦
      @Measure.toProbabilityMeasure E _ ((ifsMarkovOp w q)^[m] μ)
        (isProbabilityMeasure_iterate_ifsMarkovOp
          (fun i ↦ (hw i).toLipschitzWith.continuous.measurable)
          (fun i ↦ (hq_pos i).le) hq_sum m))
      atTop (𝓝 (@Measure.toProbabilityMeasure E _ (ifsInvariantMeasure b hw q)
        (isProbabilityMeasure_ifsInvariantMeasure b hw (fun i ↦ (hq_pos i).le) hq_sum))) := by
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  let lmax := maxContractFactor r
  let rad₀ := contractionBallFactor lmax * maxFixedPointDist b hw 0
  have hl : lmax < 1 := maxContractFactor_lt_one fun i ↦ (hw i).1
  have hl_lt : (lmax : ℝ) < 1 := NNReal.coe_lt_one.mpr hl
  have hμ_iUnion : Tendsto (fun k : ℕ ↦ μ (Metric.closedBall (0 : E) (rad₀ + k + 1)))
      atTop (𝓝 (μ (⋃ k : ℕ, Metric.closedBall (0 : E) (rad₀ + k + 1)))) := by
    refine tendsto_measure_iUnion_atTop fun i j hij ↦
      Metric.closedBall_subset_closedBall (by gcongr)
  have hiUnion_univ : (⋃ k : ℕ, Metric.closedBall (0 : E) (rad₀ + k + 1)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_gt (‖x‖ - rad₀)
    exact ⟨k, by linarith⟩
  rw [hiUnion_univ, measure_univ] at hμ_iUnion
  let δ_m : ℝ := if ‖f‖ = 0 then 1 else ε / (8 * ‖f‖ + 4)
  have hδm_pos : 0 < δ_m := by
    dsimp only [δ_m]
    split_ifs <;> positivity
  have htend_compl : Tendsto
      (fun k : ℕ ↦ μ.real (Metric.closedBall (0 : E) (rad₀ + k + 1))ᶜ) atTop (𝓝 0) := by
    have h1 : ∀ k : ℕ, μ.real (Metric.closedBall (0 : E) (rad₀ + k + 1))ᶜ =
        1 - μ.real (Metric.closedBall (0 : E) (rad₀ + k + 1)) := fun k ↦ by
      have huniv : μ (Metric.closedBall (0 : E) (rad₀ + k + 1)) +
          μ (Metric.closedBall (0 : E) (rad₀ + k + 1))ᶜ = μ Set.univ :=
        measure_add_measure_compl Metric.isClosed_closedBall.measurableSet
      rw [measure_univ] at huniv
      have hne1 : μ (Metric.closedBall (0 : E) (rad₀ + k + 1)) ≠ ⊤ := measure_ne_top _ _
      have hne2 : μ (Metric.closedBall (0 : E) (rad₀ + k + 1))ᶜ ≠ ⊤ := measure_ne_top _ _
      have hto := congrArg ENNReal.toReal huniv
      rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_one,
        ← measureReal_def, ← measureReal_def] at hto
      linarith
    have hμ_real : Tendsto
        (fun k : ℕ ↦ μ.real (Metric.closedBall (0 : E) (rad₀ + k + 1))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_one] using
        (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hμ_iUnion
    simpa only [h1, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hμ_real
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp htend_compl δ_m hδm_pos
  have hcompl_lt : μ.real (Metric.closedBall (0 : E) (rad₀ + k₀ + 1))ᶜ < δ_m := by
    have hmem := hk₀ k₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hmem
  let K : Set E := Metric.closedBall (0 : E) (rad₀ + (k₀ : ℝ) + 1)
  have hK_res := ifs_mapsTo_ball_and_attractor_subset b hw
    (fun i ↦ (contraction_existsUnique_fixedPoint b (hw i)).choose_spec.1) 0
    (ε := (k₀ : ℝ) + 1) (by positivity)
  have hK_maps : ∀ i : ι, MapsTo (w i) K K := by
    simpa only [K, add_assoc] using hK_res.2.1
  have hA_sub_K : ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor : Set E) ⊆
      K := by
    simpa only [K, add_assoc] using hK_res.2.2
  have hK_comp : IsCompact K := isCompact_closedBall 0 _
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by
    have := one_le_contractionBallFactor hl
    have := maxFixedPointDist_nonneg b hw 0
    positivity)⟩
  have hUC := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous f.continuous.continuousOn) (ε / 4) (by positivity)
  obtain ⟨η, hη, hη_uc⟩ := hUC
  have htend_diam : Tendsto (fun m : ℕ ↦ (lmax : ℝ) ^ m * Metric.diam K) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one lmax.coe_nonneg hl_lt).mul_const (Metric.diam K)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_diam η hη
  refine ⟨N, fun m hm ↦ ?_⟩
  have hdiam_lt : (lmax : ℝ) ^ m * Metric.diam K < η := by
    have hmem := hN m hm
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (pow_nonneg lmax.coe_nonneg m) Metric.diam_nonneg)] at hmem
  have hwm_maps : ∀ u : Dynamics.Word ι, ∀ x ∈ K, Dynamics.wordMap w u x ∈ K := by
    intro u
    induction u with
    | nil => intro x hx; exact hx
    | cons i u ih =>
      intro x hx
      rw [Dynamics.wordMap_cons, Function.comp_apply]
      exact hK_maps i (ih x hx)
  have hπ_inv := isIFSInvariantMeasure_ifsInvariantMeasure b hw hq_pos hq_sum
  have _ := hπ_inv.isProbabilityMeasure
  have hπ_iter :
      (ifsMarkovOp w q)^[m] (ifsInvariantMeasure b hw q) = ifsInvariantMeasure b hw q := by
    suffices h : ∀ k : ℕ,
        (ifsMarkovOp w q)^[k] (ifsInvariantMeasure b hw q) = ifsInvariantMeasure b hw q from h m
    intro k
    induction k with
    | zero => rfl
    | succ k ihk => rw [iterate_succ_apply', ihk, hπ_inv.markovOp_eq]
  have hπ_K_compl : ifsInvariantMeasure b hw q Kᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hA_sub_K)
      (ifsInvariantMeasure_attractor_compl_eq_zero b hw q)
  have hint_μ := integral_iterate_ifsMarkovOp (w := w) (q := q) (μ := μ)
    (fun i ↦ (hw i).toLipschitzWith.continuous.measurable) (fun i ↦ (hq_pos i).le) hq_sum m
    f.continuous.measurable (fun x ↦ by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)
  have hint_π := integral_iterate_ifsMarkovOp (w := w) (q := q) (μ := ifsInvariantMeasure b hw q)
    (fun i ↦ (hw i).toLipschitzWith.continuous.measurable) (fun i ↦ (hq_pos i).le) hq_sum m
    f.continuous.measurable (fun x ↦ by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)
  rw [hπ_iter] at hint_π
  change |(∫ x, f x ∂((ifsMarkovOp w q)^[m] μ)) - ∫ x, f x ∂(ifsInvariantMeasure b hw q)| < ε
  rw [hint_μ, hint_π, ← Finset.sum_sub_distrib]
  obtain ⟨x₀, hx₀⟩ := hK_ne
  have hterm : ∀ u ∈ Dynamics.wordsOfLengthFinset ι m,
      |Dynamics.wordProd q u * ∫ x, f (Dynamics.wordMap w u x) ∂μ -
        Dynamics.wordProd q u * ∫ x, f (Dynamics.wordMap w u x) ∂(ifsInvariantMeasure b hw q)| ≤
      Dynamics.wordProd q u * (3 * ε / 4) := fun u hu ↦ by
    have hu_len : u.length = m := (Dynamics.mem_wordsOfLengthFinset_iff).mp hu
    have hwp_nn : 0 ≤ Dynamics.wordProd q u := Dynamics.wordProd_nonneg (fun i ↦ (hq_pos i).le) u
    rw [← mul_sub, abs_mul, abs_of_nonneg hwp_nn]
    refine mul_le_mul_of_nonneg_left ?_ hwp_nn
    have hpt_bd : ∀ x ∈ K, |f (Dynamics.wordMap w u x) - f (Dynamics.wordMap w u x₀)| < ε / 4 := by
      intro x hx
      refine hη_uc _ (hwm_maps u x hx) _ (hwm_maps u x₀ hx₀) ?_
      have hlip := Dynamics.lipschitzWith_wordMap
        (isHyperbolicIFSWith_maxContractFactor hw).lipschitzWith u
      have hle := hlip.dist_le_mul x x₀
      rw [NNReal.coe_pow, hu_len] at hle
      exact hle.trans_lt <| (mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem hK_comp.isBounded hx hx₀)
        (pow_nonneg lmax.coe_nonneg m)).trans_lt hdiam_lt
    have hμ_int_f : Integrable (fun x ↦ f (Dynamics.wordMap w u x)) μ :=
      (f.compContinuous ⟨_, Dynamics.continuous_wordMap
        (fun i ↦ (hw i).toLipschitzWith.continuous) u⟩).integrable μ
    have hμ_int : Integrable (fun x ↦ f (Dynamics.wordMap w u x) - f (Dynamics.wordMap w u x₀)) μ :=
      hμ_int_f.sub (integrable_const _)
    have hμ_const : ∫ _x, f (Dynamics.wordMap w u x₀) ∂μ = f (Dynamics.wordMap w u x₀) := by
      simp [integral_const]
    have hμ_split : |∫ x, f (Dynamics.wordMap w u x) ∂μ - f (Dynamics.wordMap w u x₀)| ≤
        ε / 2 := by
      rw [← hμ_const, ← integral_sub hμ_int_f (integrable_const _)]
      have h_eq : ∫ x, (f (Dynamics.wordMap w u x) - f (Dynamics.wordMap w u x₀)) ∂μ =
          (∫ x in K, (f (Dynamics.wordMap w u x) - f (Dynamics.wordMap w u x₀)) ∂μ) +
          (∫ x in Kᶜ, (f (Dynamics.wordMap w u x) - f (Dynamics.wordMap w u x₀)) ∂μ) :=
        (integral_add_compl Metric.isClosed_closedBall.measurableSet hμ_int).symm
      rw [h_eq]
      have h1 : ‖∫ x in K, (f (Dynamics.wordMap w u x) - f (Dynamics.wordMap w u x₀)) ∂μ‖ ≤
          (ε / 4) * μ.real K := by
        refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x hx ↦ ?_
        simpa only [Real.norm_eq_abs] using (hpt_bd x hx).le
      have h2 : ‖∫ x in Kᶜ, (f (Dynamics.wordMap w u x) - f (Dynamics.wordMap w u x₀)) ∂μ‖ ≤
          (2 * ‖f‖) * μ.real Kᶜ := by
        refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x _ ↦ ?_
        rw [Real.norm_eq_abs]
        have ha := f.norm_coe_le_norm (Dynamics.wordMap w u x)
        have hb := f.norm_coe_le_norm (Dynamics.wordMap w u x₀)
        rw [Real.norm_eq_abs] at ha hb
        linarith [abs_sub (f (Dynamics.wordMap w u x)) (f (Dynamics.wordMap w u x₀))]
      have hμK_le : μ.real K ≤ 1 := by
        calc μ.real K ≤ μ.real Set.univ :=
              measureReal_mono (Set.subset_univ K) (measure_ne_top μ Set.univ)
          _ = 1 := by simp
      have h2_le : (2 * ‖f‖) * μ.real Kᶜ ≤ ε / 4 := by
        by_cases hf0 : ‖f‖ = 0
        · simp [hf0]; linarith
        · have hδm_eq : δ_m = ε / (8 * ‖f‖ + 4) := by
            dsimp only [δ_m]
            split_ifs
            rfl
          rw [hδm_eq] at hcompl_lt
          have hfn : 0 < 8 * ‖f‖ + 4 := by positivity
          have hmul : (2 * ‖f‖) * (ε / (8 * ‖f‖ + 4)) ≤ ε / 4 := by
            rw [mul_div_assoc', div_le_div_iff₀ hfn (by norm_num : (0 : ℝ) < 4)]
            nlinarith [norm_nonneg f, hε]
          exact (mul_le_mul_of_nonneg_left hcompl_lt.le (by positivity)).trans hmul
      have hnorm : ‖(∫ x in K, (f (Dynamics.wordMap w u x) - f (Dynamics.wordMap w u x₀)) ∂μ) +
          (∫ x in Kᶜ, (f (Dynamics.wordMap w u x) - f (Dynamics.wordMap w u x₀)) ∂μ)‖ ≤ ε / 2 := by
        refine (norm_add_le _ _).trans ?_
        have h1' : ‖∫ x in K, (f (Dynamics.wordMap w u x) - f (Dynamics.wordMap w u x₀)) ∂μ‖ ≤
            ε / 4 := h1.trans (by nlinarith [hμK_le, hε])
        linarith
      rwa [Real.norm_eq_abs] at hnorm
    have hπ_const : ∫ _y, f (Dynamics.wordMap w u x₀) ∂(ifsInvariantMeasure b hw q) =
        f (Dynamics.wordMap w u x₀) := by
      simp [integral_const]
    have hπ_split : |∫ y, f (Dynamics.wordMap w u y) ∂(ifsInvariantMeasure b hw q) -
        f (Dynamics.wordMap w u x₀)| ≤ ε / 4 := by
      have hπ_int_f :
          Integrable (fun y ↦ f (Dynamics.wordMap w u y)) (ifsInvariantMeasure b hw q) :=
        (f.compContinuous ⟨_, Dynamics.continuous_wordMap
          (fun i ↦ (hw i).toLipschitzWith.continuous) u⟩).integrable
          (ifsInvariantMeasure b hw q)
      rw [← hπ_const, ← integral_sub hπ_int_f (integrable_const _)]
      have h_ae : ∀ᵐ y ∂(ifsInvariantMeasure b hw q), y ∈ K := ae_iff.mpr hπ_K_compl
      have hnorm : ‖∫ y, (f (Dynamics.wordMap w u y) - f (Dynamics.wordMap w u x₀))
          ∂(ifsInvariantMeasure b hw q)‖ ≤ ε / 4 := by
        refine (norm_integral_le_of_norm_le_const (C := ε / 4)
          (h_ae.mono fun y hy ↦ ?_)).trans_eq (by simp)
        simpa only [Real.norm_eq_abs] using (hpt_bd y hy).le
      rwa [Real.norm_eq_abs] at hnorm
    have htri := abs_sub_le (∫ x, f (Dynamics.wordMap w u x) ∂μ) (f (Dynamics.wordMap w u x₀))
      (∫ y, f (Dynamics.wordMap w u y) ∂(ifsInvariantMeasure b hw q))
    rw [abs_sub_comm (f (Dynamics.wordMap w u x₀))] at htri
    linarith
  calc |∑ u ∈ Dynamics.wordsOfLengthFinset ι m,
          (Dynamics.wordProd q u * ∫ x, f (Dynamics.wordMap w u x) ∂μ -
            Dynamics.wordProd q u * ∫ x, f (Dynamics.wordMap w u x) ∂(ifsInvariantMeasure b hw q))|
      ≤ ∑ u ∈ Dynamics.wordsOfLengthFinset ι m,
          |Dynamics.wordProd q u * ∫ x, f (Dynamics.wordMap w u x) ∂μ -
            Dynamics.wordProd q u *
              ∫ x, f (Dynamics.wordMap w u x) ∂(ifsInvariantMeasure b hw q)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ Dynamics.wordsOfLengthFinset ι m, Dynamics.wordProd q u * (3 * ε / 4) :=
          Finset.sum_le_sum hterm
    _ = (∑ u ∈ Dynamics.wordsOfLengthFinset ι m, Dynamics.wordProd q u) * (3 * ε / 4) :=
          (Finset.sum_mul _ _ _).symm
    _ = 3 * ε / 4 := by
          rw [Dynamics.sum_wordsOfLengthFinset_wordProd, hq_sum, one_pow, one_mul]
    _ < ε := by linarith

theorem existsUnique_isIFSInvariantMeasure (b : Module.Basis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) {q : ι → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i : ι, q i = 1) :
    ∃! π : Measure E, IsIFSInvariantMeasure w q π := by
  refine ⟨ifsInvariantMeasure b hw q,
    isIFSInvariantMeasure_ifsInvariantMeasure b hw hq_pos hq_sum, fun π hπ ↦ ?_⟩
  have _ := hπ.isProbabilityMeasure
  have _ := isProbabilityMeasure_ifsInvariantMeasure b hw (fun i ↦ (hq_pos i).le) hq_sum
  have hconst : ∀ f : E →ᵇ ℝ, Tendsto (fun m : ℕ ↦ ∫ x, f x ∂((ifsMarkovOp w q)^[m] π))
      atTop (𝓝 (∫ x, f x ∂π)) := fun f ↦ by
    have heq : ∀ m : ℕ, (ifsMarkovOp w q)^[m] π = π := fun m ↦ by
      induction m with | zero => rfl | succ m ih => rw [iterate_succ_apply', ih, hπ.markovOp_eq]
    simp only [heq, tendsto_const_nhds_iff]
  have htend := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).mp
    (tendsto_iterate_ifsMarkovOp b hw hq_pos hq_sum π)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦
    tendsto_nhds_unique (hconst f) (htend f)

end CanonicalInvariantMeasure

/-! ### Section 3: Theorem 6.12 (`thm_conv2invmeasure` / `weak_conv`) — Weak Convergence of DIFS
Stationary Distributions to the IFS Invariant Measure -/

section WeakConvergence

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι]

lemma tsum_measureReal_singleton_eq_integral_map (b : Module.Basis (Fin n) ℝ E) {δ : ℝ}
    [MeasurableSpace E] [BorelSpace E] (π : Measure (discretizationLattice b δ))
    [IsProbabilityMeasure π] (f : E →ᵇ ℝ) :
    ∑' x : discretizationLattice b δ, π.real {x} * f x.1 =
      ∫ x, f x ∂(π.map Subtype.val) := by
  have hint_map : ∫ x, f x ∂(π.map Subtype.val) =
      ∫ x : discretizationLattice b δ, f x.1 ∂π :=
    MeasureTheory.integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable
  have hint_cnt : ∫ x : discretizationLattice b δ, f x.1 ∂π =
      ∑' x : discretizationLattice b δ, π.real {x} * f x.1 := by
    let fc : discretizationLattice b δ →ᵇ ℝ :=
      f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
    simpa only [fc, smul_eq_mul, compContinuous_apply, ContinuousMap.coe_mk] using
      integral_countable (BoundedContinuousFunction.integrable π fc)
  exact hint_map.trans hint_cnt |>.symm

omit [Nonempty ι] in
private lemma difs_kernel_invariant_map_coe_eq_ifsMarkovOp (b : Module.Basis (Fin n) ℝ E)
    {δ : ℝ} (hδ : 0 < δ) [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) {q : ι → ℝ}
    (d : DIFS (discretizationLattice b δ) ι)
    (hd_maps : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1)
    (hd_weights : ∀ i x, d.weights i x = q i)
    (π : Measure (discretizationLattice b δ)) (hinv : d.kernel.Invariant π) :
    ifsMarkovOp (fun i ↦ roundoffMap b δ (w i)) q (π.map Subtype.val) = π.map Subtype.val := by
  classical
  let _ : MeasurableSpace ι := ⊤
  let _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  have hw_meas : ∀ i : ι, Measurable (roundoffMap b δ (w i)) := fun i ↦
    (measurable_roundoff b hδ).comp (hw i).toLipschitzWith.continuous.measurable
  ext s hs
  rw [ifsMarkovOp_apply, Measure.map_apply measurable_subtype_coe hs]
  have hs_sub : MeasurableSet (Subtype.val ⁻¹' s : Set (discretizationLattice b δ)) :=
    hs.preimage measurable_subtype_coe
  have hkern_eq : ∀ x : discretizationLattice b δ,
      d.kernel x (Subtype.val ⁻¹' s) =
        ∑ i : ι, ENNReal.ofReal (q i) * s.indicator 1 (roundoffMap b δ (w i) x.1) := fun x ↦ by
    rw [d.kernel_apply x hs_sub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hd_weights i x]
    by_cases hi : roundoffMap b δ (w i) x.1 ∈ s
    · have hi' : d.maps i x ∈ Subtype.val ⁻¹' s := by
        rw [Set.mem_preimage, hd_maps i x]; exact hi
      simp [hi, hi']
    · have hi' : d.maps i x ∉ Subtype.val ⁻¹' s := by
        rw [Set.mem_preimage, hd_maps i x]; exact hi
      simp [hi, hi']
  calc ∑ i : ι, ENNReal.ofReal (q i) *
        (π.map Subtype.val).map (roundoffMap b δ (w i)) s
      = ∑ i : ι, ENNReal.ofReal (q i) *
          π (Subtype.val ⁻¹' (roundoffMap b δ (w i) ⁻¹' s)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Measure.map_apply (hw_meas i) hs,
            Measure.map_apply measurable_subtype_coe (hs.preimage (hw_meas i))]
    _ = ∑ i : ι, ENNReal.ofReal (q i) *
          ∫⁻ x : discretizationLattice b δ, s.indicator 1 (roundoffMap b δ (w i) x.1) ∂π := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hpre : Subtype.val ⁻¹' (roundoffMap b δ (w i) ⁻¹' s) =
              (fun x : discretizationLattice b δ ↦ roundoffMap b δ (w i) x.1) ⁻¹' s := rfl
          have hm : Measurable (fun x : discretizationLattice b δ ↦ roundoffMap b δ (w i) x.1) :=
            (hw_meas i).comp measurable_subtype_coe
          rw [hpre, ← lintegral_indicator_one (hs.preimage hm)]
          rfl
    _ = ∑ i : ι, ∫⁻ x : discretizationLattice b δ,
          ENNReal.ofReal (q i) * s.indicator 1 (roundoffMap b δ (w i) x.1) ∂π := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hm : Measurable (fun x : discretizationLattice b δ ↦
              s.indicator (1 : E → ℝ≥0∞) (roundoffMap b δ (w i) x.1)) :=
            (measurable_one.indicator hs).comp ((hw_meas i).comp measurable_subtype_coe)
          rw [← lintegral_const_mul (ENNReal.ofReal (q i)) hm]
    _ = ∫⁻ x : discretizationLattice b δ,
          ∑ i : ι, ENNReal.ofReal (q i) * s.indicator 1 (roundoffMap b δ (w i) x.1) ∂π := by
          symm
          refine lintegral_finsetSum Finset.univ fun i _ ↦ ?_
          exact ((measurable_one.indicator hs).comp
            ((hw_meas i).comp measurable_subtype_coe)).const_mul _
    _ = ∫⁻ x : discretizationLattice b δ, d.kernel x (Subtype.val ⁻¹' s) ∂π := by
          simp_rw [hkern_eq]
    _ = (π.bind d.kernel) (Subtype.val ⁻¹' s) :=
          (Measure.bind_apply hs_sub (Kernel.aemeasurable _)).symm
    _ = π (Subtype.val ⁻¹' s) := by rw [hinv.def]

/-- Uniform $\varepsilon$-$\delta$ approximation (Theorem 6.12):
for any bounded continuous $f : E \to \mathbb{R}$ and any $\varepsilon > 0$, there exists
$\delta_0 > 0$ such that for every $0 < \delta < \delta_0$ and every stationary probability
distribution $\pi$ of the discretized DIFS, the expectation
$\sum_{\tilde{x}} f(\tilde{x})\pi\{\tilde{x}\}$ lies within $\varepsilon$ of
$\int_E f\, d\pi_\infty$. -/
theorem forall_pos_exists_delta_abs_tsum_sub_integral_lt (b : Module.Basis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) {q : ι → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i : ι, q i = 1) (d : ∀ δ : ℝ, 0 < δ → DIFS (discretizationLattice b δ) ι)
    (hd_maps : ∀ δ (hδ : 0 < δ) i x, ((d δ hδ).maps i x : E) = roundoffMap b δ (w i) x.1)
    (hd_weights : ∀ δ (hδ : 0 < δ) i x, (d δ hδ).weights i x = q i)
    (f : E →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ (δ : ℝ) (hδ : 0 < δ), δ < δ₀ →
      ∀ (π : Measure (discretizationLattice b δ)),
        IsProbabilityMeasure π → (d δ hδ).kernel.Invariant π →
          |∑' x : discretizationLattice b δ, π.real {x} * f x.1 -
            ∫ x, f x ∂(ifsInvariantMeasure b hw q)| < ε := by
  have _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let lmax := maxContractFactor r
  have hl : lmax < 1 := maxContractFactor_lt_one fun i ↦ (hw i).1
  have hl_lt : (lmax : ℝ) < 1 := NNReal.coe_lt_one.mpr hl
  have hpos : 0 < 1 - (lmax : ℝ) := sub_pos.mpr hl_lt
  let θ₁ : ℝ := halfCubeDiam b 1 / (1 - (lmax : ℝ))
  have hθ₁_nn : 0 ≤ θ₁ := div_nonneg (halfCubeDiam_nonneg b 1) hpos.le
  let rad₀ := contractionBallFactor lmax * maxFixedPointDist b hw 0
  let R₁ := rad₀ + θ₁ + 1
  let R₂ := rad₀ + 2 * θ₁ + 1
  let K : Set E := Metric.closedBall (0 : E) R₁
  let K' : Set E := Metric.closedBall (0 : E) R₂
  have hxf : ∀ i : ι, w i ((contraction_existsUnique_fixedPoint b (hw i)).choose) =
      (contraction_existsUnique_fixedPoint b (hw i)).choose :=
    fun i ↦ (contraction_existsUnique_fixedPoint b (hw i)).choose_spec.1
  have hK_res := ifs_mapsTo_ball_and_attractor_subset b hw hxf 0 (ε := θ₁ + 1) (by positivity)
  have hK_maps : ∀ i : ι, MapsTo (w i) K K := by simpa only [K, R₁, add_assoc] using hK_res.2.1
  have hA_sub_K : ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor : Set E) ⊆
      K := by simpa only [K, R₁, add_assoc] using hK_res.2.2
  have hK_sub_K' : K ⊆ K' := Metric.closedBall_subset_closedBall (by dsimp [R₁, R₂]; linarith)
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by
    have := one_le_contractionBallFactor hl
    have := maxFixedPointDist_nonneg b hw 0
    positivity)⟩
  have hK_comp : IsCompact K := isCompact_closedBall 0 _
  have hK'_comp : IsCompact K' := isCompact_closedBall 0 _
  have hUC := Metric.uniformContinuousOn_iff.mp
    (hK'_comp.uniformContinuousOn_of_continuous f.continuous.continuousOn) (ε / 4) (by positivity)
  obtain ⟨η, hη, hη_uc⟩ := hUC
  have htend_diam : Tendsto (fun m : ℕ ↦ (lmax : ℝ) ^ m * Metric.diam K) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one lmax.coe_nonneg hl_lt).mul_const (Metric.diam K)
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend_diam η hη
  have hdiam_lt : (lmax : ℝ) ^ m * Metric.diam K < η := by
    have hmem := hm m le_rfl
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (pow_nonneg lmax.coe_nonneg m) Metric.diam_nonneg)] at hmem
  have htend_θ : Tendsto (fun δ : ℝ ↦ halfCubeDiam b δ / (1 - (lmax : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using (tendsto_halfCubeDiam_zero b).div_const (1 - (lmax : ℝ))
  obtain ⟨δ_raw, hδ_raw, hδ_lt⟩ := (Metric.tendsto_nhdsWithin_nhds.mp htend_θ) η hη
  refine ⟨min δ_raw 1, lt_min hδ_raw zero_lt_one, fun δ hδ hδ_lt_min π hπ_prob hπ_inv ↦ ?_⟩
  have hδ_le_1 : δ ≤ 1 := (hδ_lt_min.trans_le (min_le_right _ _)).le
  have hδ_raw_dist : dist δ 0 < δ_raw := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact hδ_lt_min.trans_le (min_le_left _ _)
  have hθδ_lt : halfCubeDiam b δ / (1 - (lmax : ℝ)) < η := by
    have hmem := hδ_lt hδ hδ_raw_dist
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (halfCubeDiam_nonneg b δ) hpos.le)] at hmem
  have hθδ_le_1 : halfCubeDiam b δ / (1 - (lmax : ℝ)) ≤ θ₁ := by
    have hsc : halfCubeDiam b δ = δ * halfCubeDiam b 1 := by
      rw [halfCubeDiam_eq_mul b hδ, halfCubeDiam_eq_mul b zero_lt_one, one_mul]
    rw [hsc, mul_div_assoc]
    exact mul_le_of_le_one_left hθ₁_nn hδ_le_1
  let μ_δ : Measure E := π.map Subtype.val
  have _ : IsProbabilityMeasure μ_δ :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hμ_δ_inv : ifsMarkovOp (fun i ↦ roundoffMap b δ (w i)) q μ_δ = μ_δ :=
    difs_kernel_invariant_map_coe_eq_ifsMarkovOp b hδ hw (d δ hδ)
      (hd_maps δ hδ) (hd_weights δ hδ) π hπ_inv
  have hμ_δ_iter : (ifsMarkovOp (fun i ↦ roundoffMap b δ (w i)) q)^[m] μ_δ = μ_δ := by
    suffices h : ∀ k : ℕ, (ifsMarkovOp (fun i ↦ roundoffMap b δ (w i)) q)^[k] μ_δ = μ_δ from h m
    intro k
    induction k with
    | zero => rfl
    | succ k ihk => rw [iterate_succ_apply', ihk, hμ_δ_inv]
  have hπ_inv_m := isIFSInvariantMeasure_ifsInvariantMeasure b hw hq_pos hq_sum
  have hπ_iter :
      (ifsMarkovOp w q)^[m] (ifsInvariantMeasure b hw q) = ifsInvariantMeasure b hw q := by
    suffices h : ∀ k : ℕ,
        (ifsMarkovOp w q)^[k] (ifsInvariantMeasure b hw q) = ifsInvariantMeasure b hw q from h m
    intro k
    induction k with
    | zero => rfl
    | succ k ihk => rw [iterate_succ_apply', ihk, hπ_inv_m.markovOp_eq]
  have hμ_δ_supp : μ_δ Kᶜ = 0 := by
    have hball := difs_contraction_ball b hδ hw hxf (d δ hδ) (hd_maps δ hδ) 0 zero_lt_one
    have hsU_sub : ⋃₀ posRecurrentClasses (d δ hδ).kernel ⊆
        Subtype.val ⁻¹' Metric.ball 0 (rad₀ + halfCubeDiam b δ / (1 - (lmax : ℝ)) + 1) := by
      refine Set.Subset.trans ?_ (by simpa only [add_assoc] using hball.2.2.2.2.2.2.2)
      rintro x ⟨A, hA, hx⟩
      exact ⟨A, posRecurrentClasses_subset_recurrentClasses hA, hx⟩
    have hball_sub_K : Metric.ball (0 : E) (rad₀ + halfCubeDiam b δ / (1 - (lmax : ℝ)) + 1) ⊆ K :=
      fun x hx ↦ Metric.mem_closedBall.mpr <| by
        have hx' := Metric.mem_ball.mp hx
        linarith
    have hπ_sub : π (Subtype.val ⁻¹' Kᶜ) = 0 := by
      refine measure_mono_null ?_ (invariant_probability_support_subset hπ_inv)
      intro x hx
      rw [Set.mem_preimage, Set.mem_compl_iff] at hx
      exact fun hx_sU ↦ hx (hball_sub_K (hsU_sub hx_sU))
    dsimp only [μ_δ]
    rw [Measure.map_apply measurable_subtype_coe Metric.isClosed_closedBall.measurableSet.compl]
    exact hπ_sub
  have hπ_supp : ifsInvariantMeasure b hw q Kᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hA_sub_K)
      (ifsInvariantMeasure_attractor_compl_eq_zero b hw q)
  have _ := isProbabilityMeasure_ifsInvariantMeasure b hw (fun i ↦ (hq_pos i).le) hq_sum
  have hw_meas : ∀ i : ι, Measurable (w i) := fun i ↦ (hw i).toLipschitzWith.continuous.measurable
  have hwr_meas : ∀ i : ι, Measurable (roundoffMap b δ (w i)) := fun i ↦
    (measurable_roundoff b hδ).comp (hw_meas i)
  have hint_δ := integral_iterate_ifsMarkovOp (w := fun i ↦ roundoffMap b δ (w i)) (q := q)
    (μ := μ_δ) hwr_meas (fun i ↦ (hq_pos i).le) hq_sum m f.continuous.measurable
    (fun x ↦ by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)
  have hint_π := integral_iterate_ifsMarkovOp (w := w) (q := q)
    (μ := ifsInvariantMeasure b hw q) hw_meas (fun i ↦ (hq_pos i).le) hq_sum m
    f.continuous.measurable (fun x ↦ by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)
  rw [hμ_δ_iter] at hint_δ
  rw [hπ_iter] at hint_π
  rw [tsum_measureReal_singleton_eq_integral_map b π f]
  change |∫ x, f x ∂μ_δ - ∫ x, f x ∂(ifsInvariantMeasure b hw q)| < ε
  rw [hint_δ, hint_π, ← Finset.sum_sub_distrib]
  have hwm_maps : ∀ u : Dynamics.Word ι, ∀ x ∈ K, Dynamics.wordMap w u x ∈ K := by
    intro u
    induction u with
    | nil => intro x hx; exact hx
    | cons i u ih =>
      intro x hx
      rw [Dynamics.wordMap_cons, Function.comp_apply]
      exact hK_maps i (ih x hx)
  have hm_all : ∀ v : Dynamics.Word ι,
      Measurable (Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i)) v) := by
    intro v
    induction v with
    | nil => exact measurable_id
    | cons i v ih => rw [Dynamics.wordMap_cons]; exact (hwr_meas i).comp ih
  obtain ⟨x₀, hx₀⟩ := hK_ne
  have hterm : ∀ u ∈ Dynamics.wordsOfLengthFinset ι m,
      |Dynamics.wordProd q u *
          ∫ x, f (Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i)) u x) ∂μ_δ -
        Dynamics.wordProd q u * ∫ x, f (Dynamics.wordMap w u x) ∂(ifsInvariantMeasure b hw q)| ≤
      Dynamics.wordProd q u * (3 * ε / 4) := fun u hu ↦ by
    have hu_len : u.length = m := (Dynamics.mem_wordsOfLengthFinset_iff).mp hu
    have hwp_nn : 0 ≤ Dynamics.wordProd q u := Dynamics.wordProd_nonneg (fun i ↦ (hq_pos i).le) u
    rw [← mul_sub, abs_mul, abs_of_nonneg hwp_nn]
    refine mul_le_mul_of_nonneg_left ?_ hwp_nn
    have hwr_mem_K' : ∀ x ∈ K, Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i)) u x ∈ K' := by
      intro x hx
      have hw_mem := hwm_maps u x hx
      have hsh := dist_wordMap_roundoff_le b hδ hw x u
      rw [dist_comm] at hsh
      rw [Metric.mem_closedBall] at hw_mem ⊢
      have hdist_tri := dist_triangle (Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i)) u x)
        (Dynamics.wordMap w u x) 0
      dsimp only [K', R₂]
      linarith
    have hpt_round : ∀ x ∈ K,
        |f (Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i)) u x) -
          f (Dynamics.wordMap w u x)| < ε / 4 := fun x hx ↦ by
      refine hη_uc _ (hwr_mem_K' x hx) _ (hK_sub_K' (hwm_maps u x hx)) ?_
      have hsh : dist (Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i)) u x)
          (Dynamics.wordMap w u x) ≤ halfCubeDiam b δ / (1 - (lmax : ℝ)) := by
        rw [dist_comm]
        exact dist_wordMap_roundoff_le b hδ hw x u
      exact hsh.trans_lt hθδ_lt
    have hpt_exact : ∀ x ∈ K, |f (Dynamics.wordMap w u x) - f (Dynamics.wordMap w u x₀)| < ε / 4 :=
      fun x hx ↦ by
        refine hη_uc _ (hK_sub_K' (hwm_maps u x hx)) _ (hK_sub_K' (hwm_maps u x₀ hx₀)) ?_
        have hlip := Dynamics.lipschitzWith_wordMap
          (isHyperbolicIFSWith_maxContractFactor hw).lipschitzWith u
        have hle := hlip.dist_le_mul x x₀
        rw [NNReal.coe_pow, hu_len] at hle
        exact hle.trans_lt <| (mul_le_mul_of_nonneg_left
          (Metric.dist_le_diam_of_mem hK_comp.isBounded hx hx₀)
          (pow_nonneg lmax.coe_nonneg m)).trans_lt hdiam_lt
    have hwr_meas_u :
        Measurable (fun x ↦ f (Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i)) u x)) :=
      f.continuous.measurable.comp (hm_all u)
    have hwr_int :
        Integrable (fun x ↦ f (Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i)) u x)) μ_δ :=
      Integrable.of_bound hwr_meas_u.aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun x ↦ f.norm_coe_le_norm _)
    have hμ_const : ∫ _x, f (Dynamics.wordMap w u x₀) ∂μ_δ = f (Dynamics.wordMap w u x₀) := by
      simp [integral_const]
    have hμ_split : |∫ x, f (Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i)) u x) ∂μ_δ -
        f (Dynamics.wordMap w u x₀)| ≤ ε / 2 := by
      rw [← hμ_const, ← integral_sub hwr_int (integrable_const _)]
      have h_ae : ∀ᵐ x ∂μ_δ, x ∈ K := ae_iff.mpr hμ_δ_supp
      have hnorm : ‖∫ x, (f (Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i)) u x) -
          f (Dynamics.wordMap w u x₀)) ∂μ_δ‖ ≤ ε / 2 := by
        refine (norm_integral_le_of_norm_le_const (C := ε / 2)
          (h_ae.mono fun x hx ↦ ?_)).trans_eq (by simp)
        rw [Real.norm_eq_abs]
        have h1 := hpt_round x hx
        have h2 := hpt_exact x hx
        have htri := abs_sub_le (f (Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i)) u x))
          (f (Dynamics.wordMap w u x)) (f (Dynamics.wordMap w u x₀))
        linarith
      rwa [Real.norm_eq_abs] at hnorm
    have hπ_const : ∫ _y, f (Dynamics.wordMap w u x₀) ∂(ifsInvariantMeasure b hw q) =
        f (Dynamics.wordMap w u x₀) := by
      simp [integral_const]
    have hπ_split : |∫ y, f (Dynamics.wordMap w u y) ∂(ifsInvariantMeasure b hw q) -
        f (Dynamics.wordMap w u x₀)| ≤ ε / 4 := by
      have hπ_int :
          Integrable (fun y ↦ f (Dynamics.wordMap w u y)) (ifsInvariantMeasure b hw q) :=
        (f.compContinuous ⟨_, Dynamics.continuous_wordMap
          (fun i ↦ (hw i).toLipschitzWith.continuous) u⟩).integrable
          (ifsInvariantMeasure b hw q)
      rw [← hπ_const, ← integral_sub hπ_int (integrable_const _)]
      have h_ae : ∀ᵐ y ∂(ifsInvariantMeasure b hw q), y ∈ K := ae_iff.mpr hπ_supp
      have hnorm : ‖∫ y, (f (Dynamics.wordMap w u y) - f (Dynamics.wordMap w u x₀))
          ∂(ifsInvariantMeasure b hw q)‖ ≤ ε / 4 := by
        refine (norm_integral_le_of_norm_le_const (C := ε / 4)
          (h_ae.mono fun y hy ↦ ?_)).trans_eq (by simp)
        simpa only [Real.norm_eq_abs] using (hpt_exact y hy).le
      rwa [Real.norm_eq_abs] at hnorm
    have htri := abs_sub_le (∫ x, f (Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i)) u x) ∂μ_δ)
      (f (Dynamics.wordMap w u x₀)) (∫ y, f (Dynamics.wordMap w u y) ∂(ifsInvariantMeasure b hw q))
    rw [abs_sub_comm (f (Dynamics.wordMap w u x₀))] at htri
    linarith
  calc |∑ u ∈ Dynamics.wordsOfLengthFinset ι m,
          (Dynamics.wordProd q u *
              ∫ x, f (Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i)) u x) ∂μ_δ -
            Dynamics.wordProd q u *
              ∫ x, f (Dynamics.wordMap w u x) ∂(ifsInvariantMeasure b hw q))|
      ≤ ∑ u ∈ Dynamics.wordsOfLengthFinset ι m,
          |Dynamics.wordProd q u *
              ∫ x, f (Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i)) u x) ∂μ_δ -
            Dynamics.wordProd q u *
              ∫ x, f (Dynamics.wordMap w u x) ∂(ifsInvariantMeasure b hw q)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ Dynamics.wordsOfLengthFinset ι m, Dynamics.wordProd q u * (3 * ε / 4) :=
          Finset.sum_le_sum hterm
    _ = (∑ u ∈ Dynamics.wordsOfLengthFinset ι m, Dynamics.wordProd q u) * (3 * ε / 4) :=
          (Finset.sum_mul _ _ _).symm
    _ = 3 * ε / 4 := by
          rw [Dynamics.sum_wordsOfLengthFinset_wordProd, hq_sum, one_pow, one_mul]
    _ < ε := by linarith

/-- Equivalence form of weak convergence (Eq. `\eqref{weak_conv}`): for any selection
$\delta \mapsto \pi_k(\delta) \in \mathit{\Pi}(\delta)$ of stationary probability distributions
supported on positive recurrent classes,
$\sum_{\tilde{x} \in \mathcal{D}^n(\delta)} f(\tilde{x})\pi_k(\delta)\{\tilde{x}\} \to
\int_E f\, d\pi_\infty$ as $\delta \to 0^+$ for any continuous bounded function
$f : E \to \mathbb{R}$. -/
theorem tendsto_tsum_stationary_measure_integral (b : Module.Basis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) {q : ι → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i : ι, q i = 1) (d : ∀ δ : ℝ, 0 < δ → DIFS (discretizationLattice b δ) ι)
    (hd_maps : ∀ δ (hδ : 0 < δ) i x, ((d δ hδ).maps i x : E) = roundoffMap b δ (w i) x.1)
    (hd_weights : ∀ δ (hδ : 0 < δ) i x, (d δ hδ).weights i x = q i)
    (π_sel : ∀ δ : ℝ, 0 < δ → Measure (discretizationLattice b δ))
    (hπ_sel : ∀ (δ : ℝ) (hδ : 0 < δ), ∃ A ∈ posRecurrentClasses (d δ hδ).kernel,
      IsProbabilityMeasure (π_sel δ hδ) ∧ (d δ hδ).kernel.Invariant (π_sel δ hδ) ∧
        π_sel δ hδ Aᶜ = 0)
    (f : E →ᵇ ℝ) :
    Tendsto (fun δ : Set.Ioi (0 : ℝ) ↦
        ∑' x : discretizationLattice b δ.1, (π_sel δ.1 δ.2).real {x} * f x.1)
      (comap Subtype.val (𝓝 0)) (𝓝 (∫ x, f x ∂(ifsInvariantMeasure b hw q))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hbd⟩ := forall_pos_exists_delta_abs_tsum_sub_integral_lt b hw hq_pos hq_sum
    d hd_maps hd_weights f hε
  refine eventually_comap.mpr (Metric.eventually_nhds_iff.mpr ⟨δ₀, hδ₀, fun {y} hy δ hδ_eq ↦ ?_⟩)
  subst hδ_eq
  obtain ⟨_, _, hprob, hinv, _⟩ := hπ_sel δ.1 δ.2
  have hlt : |δ.1| < δ₀ := by simpa [Real.dist_eq] using hy
  have hδ_lt : δ.1 < δ₀ := (abs_of_pos δ.2) ▸ hlt
  simpa [Real.dist_eq] using hbd δ.1 δ.2 hδ_lt (π_sel δ.1 δ.2) hprob hinv

/-- Theorem 6.12 (`\label{thm_conv2invmeasure}`, `ProbabilityMeasure E` weak convergence form):
embedding any family of DIFS stationary probability measures
$\pi_k(\delta) \in \mathit{\Pi}(\delta)$ into Borel probability measures on `E` yields weak
convergence $\pi_k(\delta) \Rightarrow \pi_\infty$ as $\delta \to 0^+$, for any invariant
probability measure $\pi_\infty$ of `(w, q)`. -/
theorem tendsto_probMeasure_stationary_of_difs (b : Module.Basis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) {q : ι → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i : ι, q i = 1) (d : ∀ δ : ℝ, 0 < δ → DIFS (discretizationLattice b δ) ι)
    (hd_maps : ∀ δ (hδ : 0 < δ) i x, ((d δ hδ).maps i x : E) = roundoffMap b δ (w i) x.1)
    (hd_weights : ∀ δ (hδ : 0 < δ) i x, (d δ hδ).weights i x = q i)
    (π_inf : ProbabilityMeasure E) (hπ_inf : IsIFSInvariantMeasure w q (π_inf : Measure E))
    (μ_sel : ℝ → ProbabilityMeasure E)
    (hμ_sel : ∀ (δ : ℝ) (hδ : 0 < δ), ∃ A ∈ posRecurrentClasses (d δ hδ).kernel,
      ∃ π : Measure (discretizationLattice b δ),
        IsProbabilityMeasure π ∧ (d δ hδ).kernel.Invariant π ∧ π Aᶜ = 0 ∧
          (μ_sel δ : Measure E) = π.map Subtype.val) :
    Tendsto μ_sel (𝓝[>] 0) (𝓝 π_inf) := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isIFSInvariantMeasure b hw hq_pos hq_sum
  have hπ_eq : (π_inf : Measure E) = ifsInvariantMeasure b hw q :=
    (huniq (π_inf : Measure E) hπ_inf).trans
      (huniq (ifsInvariantMeasure b hw q)
        (isIFSInvariantMeasure_ifsInvariantMeasure b hw hq_pos hq_sum)).symm
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hbd⟩ := forall_pos_exists_delta_abs_tsum_sub_integral_lt b hw hq_pos hq_sum
    d hd_maps hd_weights f hε
  refine ⟨δ₀, hδ₀, fun {δ} hδ_gt hδ_dist ↦ ?_⟩
  rw [Set.mem_Ioi] at hδ_gt
  have hδ_lt : δ < δ₀ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hδ_gt] at hδ_dist
  obtain ⟨_, _, π, hprob, hinv, _, hmap⟩ := hμ_sel δ hδ_gt
  have hlt := hbd δ hδ_gt hδ_lt π hprob hinv
  rwa [tsum_measureReal_singleton_eq_integral_map b π f, ← hmap, ← hπ_eq] at hlt

end WeakConvergence

/-! ### Section 4: Joint Intended-Domain Non-Vacuity Witness on $\mathbb{R}^2$ -/

section NonVacuity

private lemma contractingWith_half_affine_euclid2 (c : EuclideanSpace ℝ (Fin 2)) :
    ContractingWith (1 / 2)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • c) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, show ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • c) -
      ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • c) = (1 / 2 : ℝ) • (x - y) by simp [smul_sub],
    norm_smul, Real.norm_of_nonneg (by norm_num)]
  rfl

/-- Concrete joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the
non-origin two-map contraction pair $w_0(x) = \frac{1}{2} x$,
$w_1(x) = \frac{1}{2} x + \frac{1}{2} e_0$ with uniform weights $(1/2, 1/2)$, establishing
simultaneously nonemptiness of positive recurrent classes for all $\delta > 0$, Hausdorff
convergence $\mathcal{A}^+(\delta) \to A_\infty$ (Theorem 6.10 / Corollary 6.11), and weak
convergence $\pi(\delta) \Rightarrow \pi_\infty$ (Theorem 6.12). -/
theorem exists_nonvacuous_weak_conv_euclid2 :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let b := euclidBasis 2
    let e₀ : E₂ := b 0
    let w : Fin 2 → E₂ → E₂ := fun i x ↦
      if i = 0 then (1 / 2 : ℝ) • x else (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • e₀
    let r : Fin 2 → ℝ≥0 := fun _ ↦ 1 / 2
    let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
    ∃ (hw : ∀ i : Fin 2, ContractingWith (r i) (w i))
      (d : ∀ δ : ℝ, 0 < δ → DIFS (discretizationLattice b δ) (Fin 2))
      (A_sel : ℝ → Set E₂) (μ_sel : ℝ → ProbabilityMeasure E₂) (π_inf : ProbabilityMeasure E₂),
      (∀ i, w i ≠ id) ∧
      IsIFSInvariantMeasure w q (π_inf : Measure E₂) ∧
      (∀ (δ : ℝ) (hδ : 0 < δ), ∃ A ∈ posRecurrentClasses (d δ hδ).kernel,
        A_sel δ = Subtype.val '' A) ∧
      Tendsto (fun δ ↦ Metric.hausdorffDist (A_sel δ)
          ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor : Set E₂))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto μ_sel (𝓝[>] 0) (𝓝 π_inf) := by
  dsimp only
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let b := euclidBasis 2
  let e₀ : E₂ := b 0
  let w : Fin 2 → E₂ → E₂ := fun i x ↦
    if i = 0 then (1 / 2 : ℝ) • x else (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • e₀
  let r : Fin 2 → ℝ≥0 := fun _ ↦ 1 / 2
  let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
  have hw0 : w 0 = fun x : E₂ ↦ (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (0 : E₂) := by
    ext x; simp [w]
  have hw1 : w 1 = fun x : E₂ ↦ (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • e₀ := by
    ext x; simp [w, h1ne0]
  have hw : ∀ i : Fin 2, ContractingWith (r i) (w i) := fun i ↦ by
    fin_cases i
    · change ContractingWith (1 / 2) (w 0)
      rw [hw0]
      exact contractingWith_half_affine_euclid2 (0 : E₂)
    · change ContractingWith (1 / 2) (w 1)
      rw [hw1]
      exact contractingWith_half_affine_euclid2 e₀
  have hxf : ∀ i : Fin 2, w i (if i = 0 then 0 else e₀) = if i = 0 then 0 else e₀ := fun i ↦ by
    fin_cases i
    · simp [w]
    · change w 1 e₀ = e₀
      rw [hw1]
      dsimp only
      rw [← add_smul]
      norm_num
  have hq_pos : ∀ i : Fin 2, 0 < q i := fun _ ↦ by norm_num
  have hq_sum : ∑ i : Fin 2, q i = 1 := by norm_num [q, Fin.sum_univ_two]
  let d : ∀ δ : ℝ, 0 < δ → DIFS (discretizationLattice b δ) (Fin 2) := fun δ _ ↦
    DIFS.ofLattice b δ (fun i ↦ roundoffMap b δ (w i))
      (fun i ↦ mapsTo_roundoffMap_lattice b δ (w i))
      (fun _ _ ↦ 1 / 2) (fun _ _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num [Fin.sum_univ_two])
  have hd_maps : ∀ (δ : ℝ) (hδ : 0 < δ) i x,
      ((d δ hδ).maps i x : E₂) = roundoffMap b δ (w i) x.1 := fun _ _ _ _ ↦ rfl
  have hd_weights : ∀ (δ : ℝ) (hδ : 0 < δ) i x, (d δ hδ).weights i x = q i :=
    fun _ _ _ _ ↦ rfl
  have hpos : ∀ (δ : ℝ) (hδ : 0 < δ),
      ∃ A ∈ posRecurrentClasses (d δ hδ).kernel,
        ∃ π : Measure (discretizationLattice b δ),
          IsProbabilityMeasure π ∧ (d δ hδ).kernel.Invariant π ∧ π Aᶜ = 0 := by
    intro δ hδ
    obtain ⟨_, _, _, ⟨A, hA⟩, _, _⟩ := coro_difs_contr b hδ hw hxf (d δ hδ) (hd_maps δ hδ)
    obtain ⟨π, ⟨hprob, hinv, hsupp⟩, _⟩ :=
      existsUnique_invariant_probability_on_posRecurrentClass hA
    exact ⟨A, hA, π, hprob, hinv, hsupp⟩
  let A_sel : ℝ → Set E₂ := fun δ ↦
    if hδ : 0 < δ then Subtype.val '' (hpos δ hδ).choose else ∅
  let μ_sel : ℝ → ProbabilityMeasure E₂ := fun δ ↦
    if hδ : 0 < δ then
      let π := (hpos δ hδ).choose_spec.2.choose
      have _ : IsProbabilityMeasure π := (hpos δ hδ).choose_spec.2.choose_spec.1
      have _ : IsProbabilityMeasure (π.map Subtype.val) :=
        ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      @Measure.toProbabilityMeasure E₂ _ (π.map Subtype.val) inferInstance
    else @Measure.toProbabilityMeasure E₂ _ (Measure.dirac 0) inferInstance
  let π_inf : ProbabilityMeasure E₂ :=
    @Measure.toProbabilityMeasure E₂ _ (ifsInvariantMeasure b hw q)
      (isProbabilityMeasure_ifsInvariantMeasure b hw (fun i ↦ (hq_pos i).le) hq_sum)
  have hπ_inv : IsIFSInvariantMeasure w q (π_inf : Measure E₂) :=
    isIFSInvariantMeasure_ifsInvariantMeasure b hw hq_pos hq_sum
  refine ⟨hw, d, A_sel, μ_sel, π_inf, fun i heq ↦ ?_, hπ_inv, fun δ hδ ↦ ?_, ?_, ?_⟩
  · have he₀_norm : ‖e₀‖ = 1 := by
      simpa only [e₀, b, euclidBasis_def, OrthonormalBasis.coe_toBasis] using
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
    fin_cases i
    · have hval : w 0 e₀ = id e₀ := congrFun heq e₀
      rw [hw0] at hval
      dsimp only [id_eq] at hval
      rw [smul_zero, add_zero] at hval
      have hhalf : (1 / 2 : ℝ) * ‖e₀‖ = ‖e₀‖ := by
        simpa [norm_smul] using congrArg norm hval
      rw [he₀_norm] at hhalf
      norm_num at hhalf
    · have h0' : w 1 0 = id 0 := congrFun heq (0 : E₂)
      rw [hw1] at h0'
      dsimp only [id_eq] at h0'
      rw [smul_zero, zero_add] at h0'
      have hzero : ‖(1 / 2 : ℝ) • e₀‖ = 0 := by rw [h0', norm_zero]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm] at hzero
      norm_num at hzero
  · refine ⟨(hpos δ hδ).choose, (hpos δ hδ).choose_spec.1, ?_⟩
    dsimp only [A_sel]
    split_ifs
    rfl
  · exact tendsto_hausdorffDist_posRecurrentClass_attractor_zero b hw d hd_maps A_sel
      fun δ hδ ↦ ⟨(hpos δ hδ).choose, (hpos δ hδ).choose_spec.1, by
        dsimp only [A_sel]
        split_ifs
        rfl⟩
  · exact tendsto_probMeasure_stationary_of_difs b hw hq_pos hq_sum d hd_maps hd_weights
      π_inf hπ_inv μ_sel fun δ hδ ↦
        ⟨(hpos δ hδ).choose, (hpos δ hδ).choose_spec.1, (hpos δ hδ).choose_spec.2.choose,
          (hpos δ hδ).choose_spec.2.choose_spec.1,
          (hpos δ hδ).choose_spec.2.choose_spec.2.1,
          (hpos δ hδ).choose_spec.2.choose_spec.2.2, by
            dsimp only [μ_sel]
            split_ifs
            rfl⟩

end NonVacuity

end Papers.arxiv_2410_15139
