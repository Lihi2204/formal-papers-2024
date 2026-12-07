module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Bell, Avinash Mudireddy, Ivan
   Johnson-Eversoll, Soura Dasgupta, Raghu Mudumbai, "Slaves to the Law of Large Numbers: An
   Asymptotic Equipartition Property for Perplexity in Generative Language Models",
   arXiv:2405.13798 (v4), https://arxiv.org/abs/2405.13798. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.Language
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Process.Stopping
public import Papers.arxiv_2405_13798.Defs
public import Papers.arxiv_2405_13798.GenWLLN
public import Papers.arxiv_2405_13798.ToyAndCrossAEP
public import Papers.arxiv_2405_13798.UnEquipartition
public import Papers.arxiv_2405_13798.TypicalSets

import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# The Grammar Police: Rejection-Sampling Constriction and Joint Non-Vacuity (`arXiv:2405.13798v4`)

Formalization of Section 4.3 (*Constriction by Staying True to Type*, Figure 2,
`typical_sets.tex:94-120`) of *Slaves to the Law of Large Numbers: An Asymptotic
Equipartition Property for Perplexity in Generative Language Models* (`arXiv:2405.13798v4`),
verified under standard Lean axioms.

## Main declarations

- `grammarHittingTime`, `grammarHittingTimeNat`, `grammarPoliceOutput`: infinite-stream
  rejection-sampling process $G = (M, D)$ (Figure 2) drawing i.i.d. candidates from
  `M.prefixPMF n` until the first string in $\mathcal{G}(n)$ is obtained.
- `grammarTrialFiltration`, `isStoppingTime_grammarHittingTime`,
  `isStoppingTime_grammarHittingTime_add_one`: stopping-time properties with respect to
  `tokenFiltration (Fin n → 𝒴)`.
- `seqMeasure_iid_grammarHittingTime_gt_eq`, `ae_grammarHittingTime_lt_top`,
  `seqMeasure_iid_map_grammarHittingTimeNat_eq_geometricMeasure`,
  `grammarPoliceOutput_law_eq_condGrammaticalPMF`: geometric waiting-time law, almost-sure
  termination under `0 < M.grammaticalProb 𝒢`, and output law `M.condGrammaticalPMF 𝒢 h𝒢`.
- `grammarPolice_tendsto_purgedTypicalSet`, `grammarPolice_constriction`,
  `languageGrammaticalSet`: asymptotic concentration of $G$ on $\mathcal{P}_{M,G}^n(\varepsilon)$
  despite exponential smallness relative to $\mathcal{G}(n)$ and decidable `Language` grammars.
- `witnessLanguage`, `witnessGrammatical`, `witnessModel`, `witness_joint_nonvacuity`: concrete
  non-degenerate non-uniform model on `Fin 4` simultaneously satisfying all hypotheses of
  `prop_purge`, `HasEntropyGap`, `prop_typical`, `prop_overtypical`, and
  `grammarPolice_constriction`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_13798

/-! ### 1. Rejection-Sampling Process and Stopping Time -/

section RejectionSamplingProcess

/-- First trial index `t : ℕ` along an i.i.d. candidate stream `ω : ℕ → Fin n → 𝒴` whose
length-`n` output lies in `𝒢` (`⊤` if no candidate is grammatical). -/
def grammarHittingTime {𝒴 : Type*} {n : ℕ} (𝒢 : Finset (Fin n → 𝒴))
    (ω : ℕ → Fin n → 𝒴) : WithTop ℕ :=
  ⨅ (t : ℕ) (_ : ω t ∈ 𝒢), (t : WithTop ℕ)
lemma grammarHittingTime_def {𝒴 : Type*} {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) :
    grammarHittingTime 𝒢 = fun ω ↦ ⨅ (t : ℕ) (_ : ω t ∈ 𝒢), (t : WithTop ℕ) := by rfl

lemma grammarHittingTime_le_iff {𝒴 : Type*} {n : ℕ} (𝒢 : Finset (Fin n → 𝒴))
    (ω : ℕ → Fin n → 𝒴) (k : ℕ) :
    grammarHittingTime 𝒢 ω ≤ k ↔ ∃ t ≤ k, ω t ∈ 𝒢 := by
  rw [grammarHittingTime_def]; dsimp only; constructor
  · intro hle; by_contra hnone; push Not at hnone
    have hge : ((k + 1 : ℕ) : WithTop ℕ) ≤ ⨅ (t : ℕ) (_ : ω t ∈ 𝒢), (t : WithTop ℕ) :=
      le_iInf₂ fun t ht ↦ Nat.cast_le.2 (Nat.succ_le_of_lt (not_le.1 fun h ↦ hnone t h ht))
    have hlt := hge.trans hle; rw [Nat.cast_le] at hlt; omega
  · rintro ⟨t, htk, ht⟩; exact (iInf₂_le t ht).trans (Nat.cast_le.2 htk)

lemma lt_grammarHittingTime_iff {𝒴 : Type*} {n : ℕ} (𝒢 : Finset (Fin n → 𝒴))
    (ω : ℕ → Fin n → 𝒴) (k : ℕ) :
    (k : WithTop ℕ) < grammarHittingTime 𝒢 ω ↔ ∀ t ≤ k, ω t ∉ 𝒢 := by
  rw [← not_le, grammarHittingTime_le_iff]; push Not; rfl

lemma grammarHittingTime_eq_coe_iff {𝒴 : Type*} {n : ℕ} (𝒢 : Finset (Fin n → 𝒴))
    (ω : ℕ → Fin n → 𝒴) (k : ℕ) :
    grammarHittingTime 𝒢 ω = k ↔ ω k ∈ 𝒢 ∧ ∀ t < k, ω t ∉ 𝒢 := by
  constructor
  · intro hk; obtain ⟨t, htk, ht⟩ := (grammarHittingTime_le_iff 𝒢 ω k).1 hk.le
    have hmin : ∀ s < k, ω s ∉ 𝒢 := fun s hs hmem ↦ by
      have hle : (k : WithTop ℕ) ≤ (s : WithTop ℕ) :=
        hk.symm.le.trans ((grammarHittingTime_le_iff 𝒢 ω s).2 ⟨s, le_rfl, hmem⟩)
      rw [Nat.cast_le] at hle; omega
    exact ⟨(le_antisymm htk (not_lt.1 fun hlt ↦ hmin t hlt ht)) ▸ ht, hmin⟩
  · rintro ⟨hk, hmin⟩; refine le_antisymm ((grammarHittingTime_le_iff 𝒢 ω k).2 ⟨k, le_rfl, hk⟩) ?_
    rw [grammarHittingTime_def]; dsimp only
    exact le_iInf₂ fun t ht ↦ Nat.cast_le.2 (not_lt.1 fun hlt ↦ hmin t hlt ht)

lemma grammarHittingTime_eq_top_iff {𝒴 : Type*} {n : ℕ} (𝒢 : Finset (Fin n → 𝒴))
    (ω : ℕ → Fin n → 𝒴) : grammarHittingTime 𝒢 ω = ⊤ ↔ ∀ t : ℕ, ω t ∉ 𝒢 := by
  rw [grammarHittingTime_def]; dsimp only; constructor
  · intro htop t ht
    have hle : ⊤ ≤ (t : WithTop ℕ) := htop ▸ iInf₂_le t ht
    rw [top_le_iff, ← ENat.some_eq_natCast] at hle; exact WithTop.coe_ne_top hle
  · intro hnone; exact le_antisymm le_top (le_iInf₂ fun t ht ↦ absurd ht (hnone t))

/-- Extracted natural-number stopping index (`0` on the null non-terminating event). -/
def grammarHittingTimeNat {𝒴 : Type*} {n : ℕ} (𝒢 : Finset (Fin n → 𝒴))
    (ω : ℕ → Fin n → 𝒴) : ℕ := (grammarHittingTime 𝒢 ω).untopD 0
lemma grammarHittingTimeNat_def {𝒴 : Type*} {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) :
    grammarHittingTimeNat 𝒢 = fun ω ↦ (grammarHittingTime 𝒢 ω).untopD 0 := by rfl
@[simp] lemma grammarHittingTimeNat_apply {𝒴 : Type*} {n : ℕ} (𝒢 : Finset (Fin n → 𝒴))
    (ω : ℕ → Fin n → 𝒴) : grammarHittingTimeNat 𝒢 ω = (grammarHittingTime 𝒢 ω).untopD 0 := by rfl

lemma grammarHittingTimeNat_eq_of_eq_coe {𝒴 : Type*} {n : ℕ} {𝒢 : Finset (Fin n → 𝒴)}
    {ω : ℕ → Fin n → 𝒴} {k : ℕ} (h : grammarHittingTime 𝒢 ω = k) :
    grammarHittingTimeNat 𝒢 ω = k := by
  rw [grammarHittingTimeNat_apply, h, ← ENat.some_eq_natCast, WithTop.untopD_coe]

lemma grammarHittingTimeNat_eq_iff_of_pos {𝒴 : Type*} {n : ℕ} (𝒢 : Finset (Fin n → 𝒴))
    (ω : ℕ → Fin n → 𝒴) {k : ℕ} (hk : 0 < k) :
    grammarHittingTimeNat 𝒢 ω = k ↔ grammarHittingTime 𝒢 ω = k := by
  rw [grammarHittingTimeNat_apply]
  cases grammarHittingTime 𝒢 ω <;> simp [hk.ne, ← ENat.some_eq_natCast]

lemma grammarHittingTimeNat_mem_of_lt_top {𝒴 : Type*} {n : ℕ} {𝒢 : Finset (Fin n → 𝒴)}
    {ω : ℕ → Fin n → 𝒴} (h : grammarHittingTime 𝒢 ω < ⊤) :
    ω (grammarHittingTimeNat 𝒢 ω) ∈ 𝒢 := by
  lift grammarHittingTime 𝒢 ω to ℕ using h.ne with k hk
  rw [grammarHittingTimeNat_eq_of_eq_coe hk.symm]
  exact ((grammarHittingTime_eq_coe_iff 𝒢 ω k).1 hk.symm).1

/-- Output string produced by the augmented Grammar Police model $G = (M, D)$ (Figure 2). -/
def grammarPoliceOutput {𝒴 : Type*} {n : ℕ} (𝒢 : Finset (Fin n → 𝒴))
    (ω : ℕ → Fin n → 𝒴) : Fin n → 𝒴 := ω (grammarHittingTimeNat 𝒢 ω)
lemma grammarPoliceOutput_def {𝒴 : Type*} {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) :
    grammarPoliceOutput 𝒢 = fun ω ↦ ω (grammarHittingTimeNat 𝒢 ω) := by rfl
@[simp] lemma grammarPoliceOutput_apply {𝒴 : Type*} {n : ℕ} (𝒢 : Finset (Fin n → 𝒴))
    (ω : ℕ → Fin n → 𝒴) : grammarPoliceOutput 𝒢 ω = ω (grammarHittingTimeNat 𝒢 ω) := by rfl

lemma grammarPoliceOutput_eq_stoppedValue_of_ne_top {𝒴 : Type*} {n : ℕ}
    {𝒢 : Finset (Fin n → 𝒴)} {ω : ℕ → Fin n → 𝒴} (h : grammarHittingTime 𝒢 ω ≠ ⊤) :
    grammarPoliceOutput 𝒢 ω =
      stoppedValue (fun t (η : ℕ → Fin n → 𝒴) ↦ η t) (grammarHittingTime 𝒢) ω := by
  lift grammarHittingTime 𝒢 ω to ℕ using h with k hk
  rw [grammarPoliceOutput_apply, grammarHittingTimeNat_eq_of_eq_coe hk.symm, stoppedValue, ← hk,
    WithTop.untopA, WithTop.untopD_coe]

lemma grammarPoliceOutput_mem_of_lt_top {𝒴 : Type*} {n : ℕ} {𝒢 : Finset (Fin n → 𝒴)}
    {ω : ℕ → Fin n → 𝒴} (h : grammarHittingTime 𝒢 ω < ⊤) : grammarPoliceOutput 𝒢 ω ∈ 𝒢 :=
  grammarHittingTimeNat_mem_of_lt_top h

/-- Observation filtration on streams `ℕ → (Fin n → 𝒴)` at trial `k`, given by
`tokenFiltration (Fin n → 𝒴) (k + 1)` (observing trials `0, ..., k`). -/
def grammarTrialFiltration (𝒴 : Type*) [MeasurableSpace 𝒴] (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin n → 𝒴)) where
  seq k := tokenFiltration (Fin n → 𝒴) (k + 1)
  mono' _ _ hij := (tokenFiltration (Fin n → 𝒴)).mono (Nat.succ_le_succ hij)
  le' k := (tokenFiltration (Fin n → 𝒴)).le (k + 1)
lemma grammarTrialFiltration_def (𝒴 : Type*) [MeasurableSpace 𝒴] (n : ℕ) :
    (grammarTrialFiltration 𝒴 n : ℕ → MeasurableSpace (ℕ → Fin n → 𝒴)) =
      fun k ↦ tokenFiltration (Fin n → 𝒴) (k + 1) := by rfl
@[simp] lemma grammarTrialFiltration_apply (𝒴 : Type*) [MeasurableSpace 𝒴] (n k : ℕ) :
    grammarTrialFiltration 𝒴 n k = tokenFiltration (Fin n → 𝒴) (k + 1) := by rfl

private lemma measurableSet_eval_in_tokenFiltration {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {n k t : ℕ} (ht : t ≤ k) (s : Set (Fin n → 𝒴)) :
    MeasurableSet[tokenFiltration (Fin n → 𝒴) (k + 1)]
      {ω : ℕ → Fin n → 𝒴 | ω t ∈ s} := by
  rw [tokenFiltration_apply]
  have hpre : {ω : ℕ → Fin n → 𝒴 | ω t ∈ s} =
      takePrefix (k + 1) ⁻¹' {y : Fin (k + 1) → Fin n → 𝒴 | y ⟨t, Nat.lt_succ_of_le ht⟩ ∈ s} := by
    ext ω; simp [takePrefix_apply]
  rw [hpre]; exact ⟨_, MeasurableSet.of_discrete, rfl⟩

/-- `grammarHittingTime 𝒢` is a stopping time w.r.t. `grammarTrialFiltration 𝒴 n`. -/
theorem isStoppingTime_grammarHittingTime {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) :
    IsStoppingTime (grammarTrialFiltration 𝒴 n) (grammarHittingTime 𝒢) := by
  intro k
  change MeasurableSet[(grammarTrialFiltration 𝒴 n) k]
    {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω ≤ (k : WithTop ℕ)}
  have heq : {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω ≤ (k : WithTop ℕ)} =
      ⋃ t ∈ Finset.range (k + 1), {ω : ℕ → Fin n → 𝒴 | ω t ∈ (𝒢 : Set (Fin n → 𝒴))} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
      exists_prop, grammarHittingTime_le_iff, Finset.mem_coe]
  rw [heq, grammarTrialFiltration_apply]
  exact Finset.measurableSet_biUnion (Finset.range (k + 1)) fun t ht ↦
    measurableSet_eval_in_tokenFiltration (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)) _

/-- Under the 1-indexed convention of `tokenFiltration (Fin n → 𝒴)` (level `m` observes trials
`0, ..., m - 1`), `grammarHittingTime 𝒢 ω + 1` is a stopping time for `tokenFiltration`. -/
theorem isStoppingTime_grammarHittingTime_add_one {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) :
    IsStoppingTime (tokenFiltration (Fin n → 𝒴)) (fun ω ↦ grammarHittingTime 𝒢 ω + 1) := by
  intro m; cases m with
  | zero =>
    change MeasurableSet[tokenFiltration (Fin n → 𝒴) 0]
      {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω + 1 ≤ (0 : WithTop ℕ)}
    have he : {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω + 1 ≤ (0 : WithTop ℕ)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      cases grammarHittingTime 𝒢 ω <;> simp
    rw [he]; exact @MeasurableSet.empty _ (tokenFiltration (Fin n → 𝒴) 0)
  | succ k =>
    change MeasurableSet[tokenFiltration (Fin n → 𝒴) (k + 1)]
      {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω + 1 ≤ ((k + 1 : ℕ) : WithTop ℕ)}
    have he : {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω + 1 ≤ ((k + 1 : ℕ) : WithTop ℕ)} =
        {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω ≤ (k : WithTop ℕ)} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      cases grammarHittingTime 𝒢 ω with
      | top => simp
      | coe t =>
        change (t : WithTop ℕ) + 1 ≤ ((k + 1 : ℕ) : WithTop ℕ) ↔ (t : WithTop ℕ) ≤ (k : WithTop ℕ)
        rw [← Nat.cast_one, ← Nat.cast_add, Nat.cast_le, Nat.cast_le]; exact Nat.succ_le_succ_iff
    rw [he]; exact isStoppingTime_grammarHittingTime 𝒢 k

lemma measurable_grammarHittingTime {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) :
    Measurable (grammarHittingTime 𝒢) := (isStoppingTime_grammarHittingTime 𝒢).measurable'
lemma measurable_grammarHittingTimeNat {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) :
    Measurable (grammarHittingTimeNat 𝒢) := (measurable_grammarHittingTime 𝒢).untopD 0

lemma measurable_grammarPoliceOutput {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) :
    Measurable (grammarPoliceOutput 𝒢) := by
  refine measurable_to_countable' fun y ↦ ?_
  have heq : grammarPoliceOutput 𝒢 ⁻¹' {y} =
      ({ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω = ⊤} ∩ {ω | ω 0 = y}) ∪
        ⋃ k : ℕ, ({ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω = k} ∩ {ω | ω k = y}) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, grammarPoliceOutput_apply,
      Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    cases h : grammarHittingTime 𝒢 ω with
    | top => simp [grammarHittingTimeNat_apply, h]
    | coe k => simp [grammarHittingTimeNat_apply, h, ← ENat.some_eq_natCast]
  rw [heq]
  exact ((isStoppingTime_grammarHittingTime 𝒢).measurableSet_eq_top.inter
    ((measurableSet_singleton y).preimage (measurable_pi_apply 0))).union
    (MeasurableSet.iUnion fun k ↦ ((grammarTrialFiltration 𝒴 n).le k _
      ((isStoppingTime_grammarHittingTime 𝒢).measurableSet_eq k)).inter
      ((measurableSet_singleton y).preimage (measurable_pi_apply k)))

end RejectionSamplingProcess

/-! ### 2. Exact Geometric Stopping Law and Output Law -/

section StoppingTimeAndOutputLaw

private lemma toMeasure_compl_finset {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) {n : ℕ} (𝒢 : Finset (Fin n → 𝒴)) :
    (M.prefixPMF n).toMeasure (𝒢 : Set (Fin n → 𝒴))ᶜ = 1 - M.grammaticalProb 𝒢 := by
  rw [measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ,
    M.grammaticalProb_eq_toMeasure]

private lemma seqMeasure_iid_pi_event {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (N : ℕ) (S : Fin N → Set α) :
    (SequentialModel.iid p).seqMeasure (takePrefix N ⁻¹' Set.univ.pi S) =
      ∏ i : Fin N, p.toMeasure (S i) := by
  rw [← Measure.map_apply (measurable_takePrefix N)
    (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete),
    SequentialModel.iid_eq_indep, indep_seqMeasure_map_takePrefix_eq_pi, Measure.pi_pi]

/-- Exact geometric tail probability $\Pr((k : \mathbb{N}) < \tau) = (1 - p_G(n))^{k + 1}$. -/
theorem seqMeasure_iid_grammarHittingTime_gt_eq {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (k : ℕ) :
    (SequentialModel.iid (M.prefixPMF n)).seqMeasure
        {ω | (k : WithTop ℕ) < grammarHittingTime 𝒢 ω} =
      (1 - M.grammaticalProb 𝒢) ^ (k + 1) := by
  have heq : {ω : ℕ → Fin n → 𝒴 | (k : WithTop ℕ) < grammarHittingTime 𝒢 ω} =
      takePrefix (k + 1) ⁻¹' Set.univ.pi (fun _ : Fin (k + 1) ↦ (𝒢 : Set (Fin n → 𝒴))ᶜ) := by
    ext ω; simp only [Set.mem_ofPred_eq, lt_grammarHittingTime_iff, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, Set.mem_compl_iff, Finset.mem_coe, true_implies, takePrefix_apply]
    exact ⟨fun h i ↦ h i.val (Nat.lt_succ_iff.1 i.isLt), fun h t ht ↦ h ⟨t, Nat.lt_succ_of_le ht⟩⟩
  rw [heq, seqMeasure_iid_pi_event, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    toMeasure_compl_finset]

/-- Real-valued geometric tail probability $(1 - p_G(n))^{k + 1}$. -/
theorem seqMeasureReal_iid_grammarHittingTime_gt_eq {𝒴 : Type*} [Countable 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (k : ℕ) :
    ((SequentialModel.iid (M.prefixPMF n)).seqMeasure).real
        {ω | (k : WithTop ℕ) < grammarHittingTime 𝒢 ω} =
      (1 - (M.grammaticalProb 𝒢).toReal) ^ (k + 1) := by
  rw [measureReal_def, seqMeasure_iid_grammarHittingTime_gt_eq, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (M.grammaticalProb_le_one 𝒢) ENNReal.one_ne_top, ENNReal.toReal_one]

private lemma seqMeasure_iid_grammarHittingTime_eq_and_mem {𝒴 : Type*} [Countable 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (k : ℕ) (s : Set (Fin n → 𝒴)) :
    (SequentialModel.iid (M.prefixPMF n)).seqMeasure
        {ω | grammarHittingTime 𝒢 ω = k ∧ ω k ∈ s} =
      (1 - M.grammaticalProb 𝒢) ^ k * (M.prefixPMF n).toMeasure (s ∩ (𝒢 : Set (Fin n → 𝒴))) := by
  let S : Fin (k + 1) → Set (Fin n → 𝒴) := fun i ↦
    if i.val < k then (𝒢 : Set (Fin n → 𝒴))ᶜ else s ∩ (𝒢 : Set (Fin n → 𝒴))
  have heq : {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω = k ∧ ω k ∈ s} =
      takePrefix (k + 1) ⁻¹' Set.univ.pi S := by
    ext ω; simp only [Set.mem_ofPred_eq, grammarHittingTime_eq_coe_iff, Set.mem_preimage,
      Set.mem_pi, Set.mem_univ, true_implies, takePrefix_apply, S]
    refine ⟨fun ⟨⟨hkG, hmin⟩, hks⟩ i ↦ ?_, fun hi ↦ ?_⟩
    · by_cases hi : i.val < k
      · simp [hi, hmin i.val hi]
      · simp [Nat.le_antisymm (Nat.lt_succ_iff.1 i.isLt) (Nat.le_of_not_lt hi), hks, hkG]
    · have hlast := hi (Fin.last k)
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, Set.mem_inter_iff,
        Finset.mem_coe] at hlast
      exact ⟨⟨hlast.2, fun t ht ↦ by simpa [ht] using hi ⟨t, Nat.lt_succ_of_lt ht⟩⟩, hlast.1⟩
  rw [heq, seqMeasure_iid_pi_event, Fin.prod_univ_castSucc]
  have hconst : ∀ i : Fin k, (M.prefixPMF n).toMeasure (S i.castSucc) =
      1 - M.grammaticalProb 𝒢 := fun i ↦ by simp [S, i.isLt, toMeasure_compl_finset]
  rw [Finset.prod_congr rfl fun i _ ↦ hconst i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  simp [S]

/-- Exact probability $\Pr(\tau = k) = (1 - p_G(n))^k p_G(n)$. -/
theorem seqMeasure_iid_grammarHittingTime_eq {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (k : ℕ) :
    (SequentialModel.iid (M.prefixPMF n)).seqMeasure {ω | grammarHittingTime 𝒢 ω = k} =
      (1 - M.grammaticalProb 𝒢) ^ k * M.grammaticalProb 𝒢 := by
  simpa [Set.univ_inter, ← M.grammaticalProb_eq_toMeasure 𝒢] using
    seqMeasure_iid_grammarHittingTime_eq_and_mem M 𝒢 k Set.univ

/-- Almost-sure termination of $G = (M, D)$ whenever `M.grammaticalProb 𝒢 ≠ 0`. -/
theorem ae_grammarHittingTime_lt_top {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) {n : ℕ} (𝒢 : Finset (Fin n → 𝒴))
    (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) :
    ∀ᵐ ω ∂(SequentialModel.iid (M.prefixPMF n)).seqMeasure,
      grammarHittingTime 𝒢 ω < ⊤ := by
  let μ := (SequentialModel.iid (M.prefixPMF n)).seqMeasure
  have htop_eq : {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω = ⊤} =
      ⋂ k : ℕ, {ω : ℕ → Fin n → 𝒴 | (k : WithTop ℕ) < grammarHittingTime 𝒢 ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, grammarHittingTime_eq_top_iff,
      lt_grammarHittingTime_iff]
    exact ⟨fun h k t _ ↦ h t, fun h t ↦ h t t le_rfl⟩
  have htend_meas := tendsto_measure_iInter_atTop (μ := μ)
    (fun k ↦ ((grammarTrialFiltration 𝒴 n).le k _
      ((isStoppingTime_grammarHittingTime 𝒢).measurableSet_gt k)).nullMeasurableSet)
    (fun _ _ hij _ hω ↦ lt_of_le_of_lt (Nat.cast_le.2 hij) (by dsimp at hω; exact hω))
    ⟨0, measure_ne_top μ _⟩
  have htend_zero : Tendsto
      (fun k : ℕ ↦ μ {ω | (k : WithTop ℕ) < grammarHittingTime 𝒢 ω}) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ μ {ω | (k : WithTop ℕ) < grammarHittingTime 𝒢 ω}) =
        fun k : ℕ ↦ (1 - M.grammaticalProb 𝒢) ^ (k + 1) :=
      funext fun k ↦ seqMeasure_iid_grammarHittingTime_gt_eq M 𝒢 k
    rw [heq]
    exact (tendsto_add_atTop_iff_nat 1).2 (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h𝒢))
  have hzero : μ {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω = ⊤} = 0 := by
    rw [htop_eq]; exact tendsto_nhds_unique htend_meas htend_zero
  rw [ae_iff]; simpa [lt_top_iff_ne_top] using hzero

/-- Almost surely under `M.grammaticalProb 𝒢 ≠ 0`, `grammarPoliceOutput 𝒢 ω ∈ 𝒢`. -/
theorem ae_grammarPoliceOutput_mem {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) {n : ℕ} (𝒢 : Finset (Fin n → 𝒴))
    (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) :
    ∀ᵐ ω ∂(SequentialModel.iid (M.prefixPMF n)).seqMeasure, grammarPoliceOutput 𝒢 ω ∈ 𝒢 := by
  filter_upwards [ae_grammarHittingTime_lt_top M 𝒢 h𝒢] with ω hω
  exact grammarPoliceOutput_mem_of_lt_top hω

/-- Unit-interval conversion of `M.grammaticalProb 𝒢` for parameterizing `geometricMeasure`. -/
def grammaticalProbUnitInterval {𝒴 : Type*} (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) : unitInterval :=
  ⟨(M.grammaticalProb 𝒢).toReal, ENNReal.toReal_nonneg,
    (ENNReal.toReal_mono ENNReal.one_ne_top (M.grammaticalProb_le_one 𝒢)).trans_eq
      ENNReal.toReal_one⟩
lemma grammaticalProbUnitInterval_coe {𝒴 : Type*} (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) :
    ((grammaticalProbUnitInterval M 𝒢 : unitInterval) : ℝ) =
      (M.grammaticalProb 𝒢).toReal := by rfl

lemma grammaticalProbUnitInterval_ne_zero {𝒴 : Type*} (M : SequentialModel 𝒴) {n : ℕ}
    {𝒢 : Finset (Fin n → 𝒴)} (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) :
    grammaticalProbUnitInterval M 𝒢 ≠ 0 := by
  intro h; have hr := congrArg Subtype.val h
  rw [grammaticalProbUnitInterval_coe] at hr
  exact (M.toReal_grammaticalProb_pos h𝒢).ne' (by simpa using hr)

/-- Exact identification of the rejection count law `(grammarHittingTimeNat 𝒢)` with Mathlib's
`ProbabilityTheory.geometricMeasure`. -/
theorem seqMeasure_iid_map_grammarHittingTimeNat_eq_geometricMeasure {𝒴 : Type*} [Countable 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) :
    ((SequentialModel.iid (M.prefixPMF n)).seqMeasure).map (grammarHittingTimeNat 𝒢) =
      ProbabilityTheory.geometricMeasure (grammaticalProbUnitInterval M 𝒢) := by
  let μ := (SequentialModel.iid (M.prefixPMF n)).seqMeasure
  have hae : μ {ω | grammarHittingTime 𝒢 ω = ⊤} = 0 := by
    simpa [ae_iff, lt_top_iff_ne_top] using ae_grammarHittingTime_lt_top M 𝒢 h𝒢
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply (measurable_grammarHittingTimeNat 𝒢) (measurableSet_singleton k),
    geometricMeasure_singleton (grammaticalProbUnitInterval_ne_zero M h𝒢) k]
  have hpre_eq : μ (grammarHittingTimeNat 𝒢 ⁻¹' {k}) =
      μ {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω = k} := by
    by_cases hk0 : k = 0
    · subst hk0
      have hset : grammarHittingTimeNat 𝒢 ⁻¹' {0} =
          {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω = (0 : ℕ)} ∪
            {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω = ⊤} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, grammarHittingTimeNat_apply,
          Set.mem_union, Set.mem_ofPred_eq]; cases grammarHittingTime 𝒢 ω <;> simp
      have hdisj : Disjoint {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω = (0 : ℕ)}
          {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω = ⊤} :=
        Set.disjoint_left.2 fun ω h1 h2 ↦ by dsimp at h1 h2; rw [h1] at h2; simp at h2
      rw [hset, measure_union hdisj
        ((isStoppingTime_grammarHittingTime 𝒢).measurableSet_eq_top), hae, add_zero]
    · congr 1; ext ω; exact grammarHittingTimeNat_eq_iff_of_pos 𝒢 ω (Nat.pos_of_ne_zero hk0)
  rw [hpre_eq, seqMeasure_iid_grammarHittingTime_eq M 𝒢 k,
    ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.pow_ne_top
      (ENNReal.sub_ne_top ENNReal.one_ne_top)) (M.grammaticalProb_ne_top 𝒢)),
    ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (M.grammaticalProb_le_one 𝒢) ENNReal.one_ne_top, ENNReal.toReal_one,
    ← grammaticalProbUnitInterval_coe M 𝒢]

private lemma tsum_pow_one_sub_eq_inv {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp1 : p ≤ 1) :
    (∑' k : ℕ, (1 - p) ^ k) = p⁻¹ := by
  have hp_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  let p0 : ℝ≥0 := p.toNNReal; let r : ℝ≥0 := 1 - p0
  have hp0_eq : (p0 : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp_top
  have hp0_pos : (0 : ℝ) < (p0 : ℝ) := NNReal.coe_pos.2 (ENNReal.toNNReal_pos hp0 hp_top)
  have hr_eq : (r : ℝ≥0∞) = 1 - p := by rw [← hp0_eq, ← ENNReal.coe_one, ← ENNReal.coe_sub]
  have hr_real : (r : ℝ) = 1 - (p0 : ℝ) :=
    NNReal.coe_sub (by rw [← ENNReal.coe_le_coe, hp0_eq]; exact hp1)
  have hgeom : HasSum (fun k : ℕ ↦ (r : ℝ) ^ k) (p0 : ℝ)⁻¹ := by
    have h0 : HasSum (fun k : ℕ ↦ (r : ℝ) ^ k) (1 - (r : ℝ))⁻¹ :=
      hasSum_geometric_of_lt_one (NNReal.coe_nonneg r) (by linarith : (r : ℝ) < 1)
    rwa [show 1 - (r : ℝ) = (p0 : ℝ) by linarith] at h0
  have hgeom_nn : HasSum (fun k : ℕ ↦ r ^ k) p0⁻¹ := by
    rw [← NNReal.hasSum_coe]; simpa [NNReal.coe_pow, NNReal.coe_inv] using hgeom
  simp_rw [fun k : ℕ ↦ show (1 - p) ^ k = ((r ^ k : ℝ≥0) : ℝ≥0∞) by rw [← hr_eq, ENNReal.coe_pow]]
  rw [ENNReal.tsum_coe_eq hgeom_nn, ← hp0_eq, ENNReal.coe_inv (NNReal.coe_pos.1 hp0_pos).ne']

/-- **Output law of the Grammar Police model $G = (M, D)$**: when `0 < M.grammaticalProb 𝒢`,
the distribution of `grammarPoliceOutput 𝒢` under i.i.d. sampling from `M.prefixPMF n` equals
`M.condGrammaticalPMF 𝒢 h𝒢` (Equation (20), `typical_sets.tex:14,107`). -/
theorem grammarPoliceOutput_law_eq_condGrammaticalPMF {𝒴 : Type*} [Countable 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) {n : ℕ}
    (𝒢 : Finset (Fin n → 𝒴)) (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) :
    ((SequentialModel.iid (M.prefixPMF n)).seqMeasure).map (grammarPoliceOutput 𝒢) =
      (M.condGrammaticalPMF 𝒢 h𝒢).toMeasure := by
  let μ := (SequentialModel.iid (M.prefixPMF n)).seqMeasure
  have hae : μ {ω | grammarHittingTime 𝒢 ω = ⊤} = 0 := by
    simpa [ae_iff, lt_top_iff_ne_top] using ae_grammarHittingTime_lt_top M 𝒢 h𝒢
  ext s _
  rw [Measure.map_apply (measurable_grammarPoliceOutput 𝒢) MeasurableSet.of_discrete,
    M.toMeasure_condGrammaticalPMF_apply 𝒢 h𝒢 s]
  let U := ⋃ k : ℕ, {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω = k ∧ ω k ∈ s}
  have hpre_split : μ (grammarPoliceOutput 𝒢 ⁻¹' s) = μ U := by
    have hsub1 : U ⊆ grammarPoliceOutput 𝒢 ⁻¹' s := by
      rintro ω hω; obtain ⟨k, hk, hks⟩ := Set.mem_iUnion.1 hω
      rwa [Set.mem_preimage, grammarPoliceOutput_apply, grammarHittingTimeNat_eq_of_eq_coe hk]
    have hsub2 : grammarPoliceOutput 𝒢 ⁻¹' s ⊆
        U ∪ {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω = ⊤} := by
      intro ω hω; by_cases htop : grammarHittingTime 𝒢 ω = ⊤
      · exact Or.inr htop
      · left; lift grammarHittingTime 𝒢 ω to ℕ using htop with k hk
        refine Set.mem_iUnion.2 ⟨k, hk.symm, ?_⟩
        rwa [Set.mem_preimage, grammarPoliceOutput_apply,
          grammarHittingTimeNat_eq_of_eq_coe hk.symm] at hω
    exact le_antisymm
      ((measure_mono hsub2).trans ((measure_union_le _ _).trans_eq (by rw [hae, add_zero])))
      (measure_mono hsub1)
  have hdisj : Pairwise (fun i j : ℕ ↦ Disjoint
      {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω = i ∧ ω i ∈ s}
      {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω = j ∧ ω j ∈ s}) := fun _ _ hij ↦
    Set.disjoint_left.2 fun _ ⟨hi, _⟩ ⟨hj, _⟩ ↦ hij (Nat.cast_injective (hi.symm.trans hj))
  have hmeas_piece : ∀ k : ℕ, MeasurableSet
      {ω : ℕ → Fin n → 𝒴 | grammarHittingTime 𝒢 ω = k ∧ ω k ∈ s} := fun k ↦
    ((grammarTrialFiltration 𝒴 n).le k _
      ((isStoppingTime_grammarHittingTime 𝒢).measurableSet_eq k)).inter
      ((measurable_pi_apply k) MeasurableSet.of_discrete)
  rw [hpre_split, measure_iUnion hdisj hmeas_piece,
    tsum_congr fun k ↦ seqMeasure_iid_grammarHittingTime_eq_and_mem M 𝒢 k s,
    ENNReal.tsum_mul_right, tsum_pow_one_sub_eq_inv h𝒢 (M.grammaticalProb_le_one 𝒢)]

/-- Exact probability that $G = (M, D)$ outputs `y` equals `M.condGrammaticalPMF 𝒢 h𝒢 y`
(`typical_sets.tex:107`). -/
theorem seqMeasure_iid_grammarPoliceOutput_eq {𝒴 : Type*} [Countable 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) {n : ℕ} (𝒢 : Finset (Fin n → 𝒴))
    (h𝒢 : M.grammaticalProb 𝒢 ≠ 0) (y : Fin n → 𝒴) :
    (SequentialModel.iid (M.prefixPMF n)).seqMeasure {ω | grammarPoliceOutput 𝒢 ω = y} =
      M.condGrammaticalPMF 𝒢 h𝒢 y := by
  have hpre : {ω : ℕ → Fin n → 𝒴 | grammarPoliceOutput 𝒢 ω = y} =
      grammarPoliceOutput 𝒢 ⁻¹' {y} := rfl
  rw [hpre, ← Measure.map_apply (measurable_grammarPoliceOutput 𝒢) (measurableSet_singleton y),
    grammarPoliceOutput_law_eq_condGrammaticalPMF M 𝒢 h𝒢, PMF.toMeasure_apply_eq_tsum,
    tsum_eq_single y (fun z hz ↦ by simp [Set.mem_singleton_iff, hz]), Set.indicator_of_mem rfl]

end StoppingTimeAndOutputLaw

/-! ### 3. Constriction onto the Purged Typical Set -/

section GrammarPoliceConstriction

variable {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]

/-- Under $p_G(n) \ge p_G > 0$ for $n \ge 1$, $G = (M, D)$ outputs strings in
$\mathcal{P}_{M,G}^n(\varepsilon)$ with probability tending to $1$ as $n \to \infty$
(`typical_sets.tex:107`). -/
theorem grammarPolice_tendsto_purgedTypicalSet (M : SequentialModel 𝒴)
    (𝒢 : ∀ n : ℕ, Finset (Fin n → 𝒴)) {pG : ℝ≥0∞} (hpG : 0 < pG)
    (h𝒢 : ∀ n : ℕ, 1 ≤ n → pG ≤ M.grammaticalProb (𝒢 n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (SequentialModel.iid (M.prefixPMF n)).seqMeasure
        {ω : ℕ → Fin n → 𝒴 | grammarPoliceOutput (𝒢 n) ω ∈ M.purgedTypicalSet (𝒢 n) ε})
      atTop (𝓝 1) := by
  refine (tendsto_add_atTop_iff_nat 1).1
    ((tendsto_condProb_purgedTypicalSet M 𝒢 hpG h𝒢 hε).congr fun n ↦ ?_)
  have hpre : {ω : ℕ → Fin (n + 1) → 𝒴 |
      grammarPoliceOutput (𝒢 (n + 1)) ω ∈ M.purgedTypicalSet (𝒢 (n + 1)) ε} =
      grammarPoliceOutput (𝒢 (n + 1)) ⁻¹'
        (M.purgedTypicalSet (𝒢 (n + 1)) ε : Set (Fin (n + 1) → 𝒴)) := rfl
  rw [hpre,
    ← Measure.map_apply (measurable_grammarPoliceOutput (𝒢 (n + 1))) MeasurableSet.of_discrete,
    grammarPoliceOutput_law_eq_condGrammaticalPMF M (𝒢 (n + 1))
      (lt_of_lt_of_le hpG (h𝒢 (n + 1) (Nat.succ_pos n))).ne']

omit [Fintype 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴] in
/-- Lower bound $|\mathcal{G}(n)| \ge 2^{n g_{\min}}$ whenever `g(n) ≥ g_min > 0` and `n > 0`. -/
theorem card_ge_two_rpow_of_grammaticalRate_ge {n : ℕ} (hn : 0 < n)
    {𝒢 : Finset (Fin n → 𝒴)} {gmin : ℝ} (hgmin : 0 < gmin)
    (hrate : gmin ≤ grammaticalRate 𝒢) :
    (2 : ℝ) ^ ((n : ℝ) * gmin) ≤ (𝒢.card : ℝ) := by
  rw [← two_rpow_mul_grammaticalRate hn (nonempty_of_pos_grammaticalRate (hgmin.trans_le hrate))]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg n))

/-- **Grammar Police Constriction (Section 4.3, `typical_sets.tex:107-119`)**:
under $p_G(n) \ge p_G > 0$ for $n \ge 1$, `HasEntropyGap M 𝒢 ε Δg ρ`, and `0 < ε < Δg`, $G = (M, D)$
terminates a.s. at every length $n \ge 1$ and concentrates onto
$\mathcal{P}_{M,G}^n(\varepsilon) \subseteq \mathcal{G}(n)$, while
$|\mathcal{P}_{M,G}^n(\varepsilon)| / |\mathcal{G}(n)| \le 2^{-n(\Delta g - \varepsilon)/2} \to 0$.
-/
theorem grammarPolice_constriction (M : SequentialModel 𝒴)
    (𝒢 : ∀ n : ℕ, Finset (Fin n → 𝒴)) {pG : ℝ≥0∞} (hpG : 0 < pG)
    (h𝒢 : ∀ n : ℕ, 1 ≤ n → pG ≤ M.grammaticalProb (𝒢 n)) {ε Δg ρ : ℝ}
    (hgap : HasEntropyGap M 𝒢 ε Δg ρ) (hε : 0 < ε) (hε_lt : ε < Δg) :
    (∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂(SequentialModel.iid (M.prefixPMF n)).seqMeasure,
      grammarHittingTime (𝒢 n) ω < ⊤) ∧
    (∀ n : ℕ, M.purgedTypicalSet (𝒢 n) ε ⊆ 𝒢 n) ∧
    Tendsto (fun n : ℕ ↦
      (SequentialModel.iid (M.prefixPMF n)).seqMeasure
        {ω : ℕ → Fin n → 𝒴 | grammarPoliceOutput (𝒢 n) ω ∈ M.purgedTypicalSet (𝒢 n) ε})
      atTop (𝓝 1) ∧
    (∀ᶠ n : ℕ in atTop,
      ((M.purgedTypicalSet (𝒢 n) ε).card : ℝ) / ((𝒢 n).card : ℝ) ≤
        (2 : ℝ) ^ (-(n : ℝ) * ((Δg - ε) / 2))) ∧
    Tendsto (fun n : ℕ ↦
      ((M.purgedTypicalSet (𝒢 n) ε).card : ℝ) / ((𝒢 n).card : ℝ)) atTop (𝓝 0) := by
  have htyp := prop_typical M 𝒢 hgap hε_lt
  exact ⟨fun n hn ↦ ae_grammarHittingTime_lt_top M (𝒢 n) (lt_of_lt_of_le hpG (h𝒢 n hn)).ne',
    fun n ↦ M.purgedTypicalSet_subset (𝒢 n) ε,
    grammarPolice_tendsto_purgedTypicalSet M 𝒢 hpG h𝒢 hε, htyp.1, htyp.2⟩

/-- Positive-rate specialization adding $|\mathcal{G}(n)| \ge 2^{n g_{\min}}$. -/
theorem grammarPolice_constriction_of_rate (M : SequentialModel 𝒴)
    (𝒢 : ∀ n : ℕ, Finset (Fin n → 𝒴)) {pG : ℝ≥0∞} (hpG : 0 < pG)
    (h𝒢 : ∀ n : ℕ, 1 ≤ n → pG ≤ M.grammaticalProb (𝒢 n)) {ε Δg ρ gmin : ℝ}
    (hgap : HasEntropyGap M 𝒢 ε Δg ρ) (hε : 0 < ε) (hε_lt : ε < Δg)
    (hgmin : 0 < gmin) (hrate : ∀ᶠ n : ℕ in atTop, gmin ≤ grammaticalRate (𝒢 n)) :
    (∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) * gmin) ≤ ((𝒢 n).card : ℝ)) ∧
    Tendsto (fun n : ℕ ↦
      (SequentialModel.iid (M.prefixPMF n)).seqMeasure
        {ω : ℕ → Fin n → 𝒴 | grammarPoliceOutput (𝒢 n) ω ∈ M.purgedTypicalSet (𝒢 n) ε})
      atTop (𝓝 1) ∧
    (∀ᶠ n : ℕ in atTop,
      ((M.purgedTypicalSet (𝒢 n) ε).card : ℝ) / ((𝒢 n).card : ℝ) ≤
        (2 : ℝ) ^ (-(n : ℝ) * ((Δg - ε) / 2))) ∧
    Tendsto (fun n : ℕ ↦
      ((M.purgedTypicalSet (𝒢 n) ε).card : ℝ) / ((𝒢 n).card : ℝ)) atTop (𝓝 0) := by
  have hcon := grammarPolice_constriction M 𝒢 hpG h𝒢 hgap hε hε_lt
  refine ⟨?_, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2⟩
  filter_upwards [eventually_gt_atTop 0, hrate] with n hn hr
  exact card_ge_two_rpow_of_grammaticalRate_ge hn hgmin hr

end GrammarPoliceConstriction

/-! ### 4. Decidable Formal Languages as Grammatical Dictionaries -/

section DecidableFormalLanguages

/-- Finite grammatical dictionary $\mathcal{G}(n) \subseteq \mathcal{Y}^n$ carved out by a
decidable formal language `L : Language 𝒴` (`typical_sets.tex:98`). -/
def languageGrammaticalSet {𝒴 : Type*} [Fintype 𝒴] (L : Language 𝒴)
    [DecidablePred (· ∈ L)] (n : ℕ) : Finset (Fin n → 𝒴) :=
  Finset.univ.filter fun y ↦ List.ofFn y ∈ L
lemma languageGrammaticalSet_def {𝒴 : Type*} [Fintype 𝒴] (L : Language 𝒴)
    [DecidablePred (· ∈ L)] (n : ℕ) :
    languageGrammaticalSet L n = Finset.univ.filter fun y ↦ List.ofFn y ∈ L := by rfl
@[simp] lemma mem_languageGrammaticalSet_iff {𝒴 : Type*} [Fintype 𝒴] (L : Language 𝒴)
    [DecidablePred (· ∈ L)] (n : ℕ) (y : Fin n → 𝒴) :
    y ∈ languageGrammaticalSet L n ↔ List.ofFn y ∈ L := by simp [languageGrammaticalSet_def]

/-- `grammarPolice_constriction` specialized to a decidable `Language 𝒴` (without requiring
`[] ∈ L`). -/
theorem grammarPolice_constriction_of_language {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (M : SequentialModel 𝒴) (L : Language 𝒴)
    [DecidablePred (· ∈ L)] {pG : ℝ≥0∞} (hpG : 0 < pG)
    (hL : ∀ n : ℕ, 1 ≤ n → pG ≤ M.grammaticalProb (languageGrammaticalSet L n)) {ε Δg ρ : ℝ}
    (hgap : HasEntropyGap M (languageGrammaticalSet L) ε Δg ρ) (hε : 0 < ε) (hε_lt : ε < Δg) :
    (∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂(SequentialModel.iid (M.prefixPMF n)).seqMeasure,
      grammarHittingTime (languageGrammaticalSet L n) ω < ⊤) ∧
    Tendsto (fun n : ℕ ↦
      (SequentialModel.iid (M.prefixPMF n)).seqMeasure
        {ω : ℕ → Fin n → 𝒴 | grammarPoliceOutput (languageGrammaticalSet L n) ω ∈
          M.purgedTypicalSet (languageGrammaticalSet L n) ε})
      atTop (𝓝 1) ∧
    (∀ᶠ n : ℕ in atTop,
      ((M.purgedTypicalSet (languageGrammaticalSet L n) ε).card : ℝ) /
          ((languageGrammaticalSet L n).card : ℝ) ≤
        (2 : ℝ) ^ (-(n : ℝ) * ((Δg - ε) / 2))) ∧
    Tendsto (fun n : ℕ ↦
      ((M.purgedTypicalSet (languageGrammaticalSet L n) ε).card : ℝ) /
        ((languageGrammaticalSet L n).card : ℝ)) atTop (𝓝 0) := by
  have hcon := grammarPolice_constriction M (languageGrammaticalSet L) hpG hL hgap hε hε_lt
  exact ⟨hcon.1, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2⟩

end DecidableFormalLanguages

/-! ### 5. Concrete Joint Non-Vacuity Witness -/

section JointNonVacuityWitness

/-- Concrete decidable language over `Fin 4` of all strings with tokens in `{0, 1}`. -/
def witnessLanguage : Language (Fin 4) := {w : List (Fin 4) | ∀ a ∈ w, a.val < 2}
lemma witnessLanguage_def :
    witnessLanguage = {w : List (Fin 4) | ∀ a ∈ w, a.val < 2} := by rfl
@[simp] lemma mem_witnessLanguage_iff (w : List (Fin 4)) :
    w ∈ witnessLanguage ↔ ∀ a ∈ w, a.val < 2 := by rfl
instance instDecidablePredMemWitnessLanguage : DecidablePred (· ∈ witnessLanguage) :=
  fun w ↦ inferInstanceAs (Decidable (∀ a ∈ w, a.val < 2))

/-- Length-`n` grammatical dictionary generated by `witnessLanguage`. -/
def witnessGrammatical (n : ℕ) : Finset (Fin n → Fin 4) :=
  languageGrammaticalSet witnessLanguage n
lemma witnessGrammatical_def (n : ℕ) :
    witnessGrammatical n = languageGrammaticalSet witnessLanguage n := by rfl
@[simp] lemma mem_witnessGrammatical_iff (n : ℕ) (y : Fin n → Fin 4) :
    y ∈ witnessGrammatical n ↔ ∀ k : Fin n, (y k).val < 2 := by
  rw [witnessGrammatical_def, mem_languageGrammaticalSet_iff, mem_witnessLanguage_iff]
  simp [List.mem_ofFn]

/-- Exact cardinality `|(witnessGrammatical n)| = 2 ^ n`. -/
theorem card_witnessGrammatical (n : ℕ) : (witnessGrammatical n).card = 2 ^ n := by
  let e : {y : Fin n → Fin 4 // y ∈ witnessGrammatical n} ≃ (Fin n → Fin 2) :=
    { toFun := fun y k ↦ ⟨(y.1 k).val, (mem_witnessGrammatical_iff n y.1).1 y.2 k⟩
      invFun := fun z ↦ ⟨fun k ↦ ⟨(z k).val, Nat.lt_trans (z k).isLt (by decide)⟩,
        (mem_witnessGrammatical_iff n _).2 fun k ↦ (z k).isLt⟩
      left_inv := fun _ ↦ by ext _; rfl
      right_inv := fun _ ↦ by ext _; rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- Exact dictionary growth rate `grammaticalRate (witnessGrammatical n) = 1` for `0 < n`. -/
theorem grammaticalRate_witnessGrammatical {n : ℕ} (hn : 0 < n) :
    grammaticalRate (witnessGrammatical n) = 1 := by
  rw [grammaticalRate_apply, card_witnessGrammatical, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne')]

/-- Initial-step distribution `(1/4, 1/4, 1/2, 0)` on `Fin 4` for `witnessModel`. -/
def witnessStep0PMF : PMF (Fin 4) :=
  PMF.ofFintype (fun a : Fin 4 ↦
    ((match a with | 0 => (1 / 4 : ℝ≥0) | 1 => 1 / 4 | 2 => 1 / 2 | 3 => 0 : ℝ≥0) : ℝ≥0∞)) <| by
    rw [Fin.sum_univ_four, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add,
      ← ENNReal.coe_one]
    congr 1; apply Subtype.ext; norm_num
@[simp] lemma witnessStep0PMF_apply (a : Fin 4) :
    witnessStep0PMF a =
      ((match a with | 0 => (1 / 4 : ℝ≥0) | 1 => 1 / 4 | 2 => 1 / 2 | 3 => 0 : ℝ≥0) : ℝ≥0∞) := by
  rfl

/-- Skewed grammatical distribution `(3/4, 1/4, 0, 0)` on `Fin 4` for `witnessModel`. -/
def witnessSkewPMF : PMF (Fin 4) :=
  PMF.ofFintype (fun a : Fin 4 ↦
    ((match a with | 0 => (3 / 4 : ℝ≥0) | 1 => 1 / 4 | 2 => 0 | 3 => 0 : ℝ≥0) : ℝ≥0∞)) <| by
    rw [Fin.sum_univ_four, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add,
      ← ENNReal.coe_one]
    congr 1; apply Subtype.ext; norm_num
@[simp] lemma witnessSkewPMF_apply (a : Fin 4) :
    witnessSkewPMF a =
      ((match a with | 0 => (3 / 4 : ℝ≥0) | 1 => 1 / 4 | 2 => 0 | 3 => 0 : ℝ≥0) : ℝ≥0∞) := by
  rfl

private lemma sum_two_witnessStep0PMF :
    witnessStep0PMF 0 + witnessStep0PMF 1 = (1 / 2 : ℝ≥0∞) := by
  rw [witnessStep0PMF_apply, witnessStep0PMF_apply, ← ENNReal.coe_add]
  have h : (1 / 4 : ℝ≥0) + 1 / 4 = 1 / 2 := by apply Subtype.ext; norm_num
  rw [h]; norm_num

private lemma sum_two_witnessSkewPMF : witnessSkewPMF 0 + witnessSkewPMF 1 = 1 := by
  rw [witnessSkewPMF_apply, witnessSkewPMF_apply, ← ENNReal.coe_add]
  have h : (3 / 4 : ℝ≥0) + 1 / 4 = 1 := by apply Subtype.ext; norm_num
  rw [h, ENNReal.coe_one]

/-- Concrete non-uniform, imperfect sequential generative model on `Fin 4`: token `0` uses
`(1/4, 1/4, 1/2, 0)`, and step `k + 1` uses `(3/4, 1/4, 0, 0)` on grammatical prefixes and
`PMF.pure 2` otherwise. -/
def witnessModel : SequentialModel (Fin 4) where
  nextDist k pref :=
    match k with
    | 0 => witnessStep0PMF
    | _ + 1 => if ∀ j, (pref j).val < 2 then witnessSkewPMF else PMF.pure 2
lemma witnessModel_nextDist_zero (pref : Fin 0 → Fin 4) :
    witnessModel.nextDist 0 pref = witnessStep0PMF := by rfl
lemma witnessModel_nextDist_succ (k : ℕ) (pref : Fin (k + 1) → Fin 4) :
    witnessModel.nextDist (k + 1) pref =
      if ∀ j, (pref j).val < 2 then witnessSkewPMF else PMF.pure 2 := by rfl

private lemma witnessGrammatical_succ (m : ℕ) :
    witnessGrammatical (m + 1) =
      (witnessGrammatical m ×ˢ ({0, 1} : Finset (Fin 4))).image (fun p ↦ Fin.snoc p.1 p.2) := by
  ext y; simp only [mem_witnessGrammatical_iff, Finset.mem_image, Finset.mem_product,
    Finset.mem_insert, Finset.mem_singleton, Prod.exists]
  constructor
  · intro hy
    refine ⟨Fin.init y, y (Fin.last m), ⟨fun j ↦ hy j.castSucc, ?_⟩, Fin.snoc_init_self y⟩
    have hlast := hy (Fin.last m)
    rcases (by omega : (y (Fin.last m)).val = 0 ∨ (y (Fin.last m)).val = 1) with h | h
    · left; exact Fin.ext (h.trans rfl)
    · right; exact Fin.ext (h.trans rfl)
  · rintro ⟨pref, a, ⟨hpref, ha⟩, rfl⟩ k
    refine Fin.lastCases (by rcases ha with rfl | rfl <;> simp) (fun j ↦ by simp [hpref j]) k

/-- At length `0`, `witnessModel.grammaticalProb (witnessGrammatical 0) = 1`. -/
theorem grammaticalProb_witnessGrammatical_zero :
    witnessModel.grammaticalProb (witnessGrammatical 0) = 1 := by
  rw [SequentialModel.grammaticalProb_apply]
  have h0 : witnessGrammatical 0 = {Fin.elim0} := by ext y; simp [Subsingleton.elim y Fin.elim0]
  simp [h0, SequentialModel.prefixPMF_zero]

private lemma fin_snoc_injective (m : ℕ) {α : Type*} :
    Function.Injective (fun p : (Fin m → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (m + 1) → α)) :=
  fun _ _ h ↦ Prod.ext (by simpa using congrArg Fin.init h) (by
    have h2 := congrArg (fun z ↦ z (Fin.last m)) h
    dsimp only at h2; rwa [Fin.snoc_last, Fin.snoc_last] at h2)

/-- At every positive length `n + 1`, `witnessModel.grammaticalProb (witnessGrammatical (n + 1))
= 1 / 2`. -/
theorem grammaticalProb_witnessGrammatical_succ :
    ∀ n : ℕ, witnessModel.grammaticalProb (witnessGrammatical (n + 1)) = 1 / 2
  | 0 => by
    rw [SequentialModel.grammaticalProb_apply, witnessGrammatical_succ 0,
      Finset.sum_image (fun _ _ _ _ h ↦ fin_snoc_injective 0 h), Finset.sum_product]
    have h0 : witnessGrammatical 0 = {Fin.elim0} := by ext y; simp [Subsingleton.elim y Fin.elim0]
    rw [h0, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
    simp only [SequentialModel.prefixPMF_succ_apply, SequentialModel.prefixPMF_zero,
      Fin.init_snoc, Fin.snoc_last, PMF.pure_apply_self, one_mul, witnessModel_nextDist_zero]
    exact sum_two_witnessStep0PMF
  | m + 1 => by
    have ih := grammaticalProb_witnessGrammatical_succ m
    rw [SequentialModel.grammaticalProb_apply] at ih ⊢
    rw [witnessGrammatical_succ (m + 1),
      Finset.sum_image (fun _ _ _ _ h ↦ fin_snoc_injective (m + 1) h), Finset.sum_product]
    refine (Finset.sum_congr rfl fun pref hpref ↦ ?_).trans ih
    rw [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
    simp only [SequentialModel.prefixPMF_succ_apply, Fin.init_snoc, Fin.snoc_last]
    have hpref' := (mem_witnessGrammatical_iff (m + 1) pref).1 hpref
    rw [witnessModel_nextDist_succ, ite_eq_left_iff.mpr fun h ↦ absurd hpref' h, ← mul_add,
      sum_two_witnessSkewPMF, mul_one]

/-- `1/2 ≤ witnessModel.grammaticalProb (witnessGrammatical n)` for all `n : ℕ`. -/
theorem grammaticalProb_witnessGrammatical_ge_half (n : ℕ) :
    (1 / 2 : ℝ≥0∞) ≤ witnessModel.grammaticalProb (witnessGrammatical n) := by
  cases n with
  | zero => rw [grammaticalProb_witnessGrammatical_zero]; norm_num
  | succ m => rw [grammaticalProb_witnessGrammatical_succ m]

/-- `witnessModel.prefixPMF 2` is non-uniform on `witnessGrammatical 2`. -/
theorem witnessModel_nonuniform :
    witnessModel.prefixPMF 2 (fun _ ↦ 0) ≠ witnessModel.prefixPMF 2 (fun _ ↦ 1) := by
  have heval (a : Fin 4) (ha : a.val < 2) :
      witnessModel.prefixPMF 2 (fun _ ↦ a) = witnessStep0PMF a * witnessSkewPMF a := by
    rw [SequentialModel.prefixPMF_succ_apply, SequentialModel.prefixPMF_succ_apply,
      SequentialModel.prefixPMF_zero]
    have hinit2 : Fin.init (fun _ : Fin 2 ↦ a) = fun _ ↦ a := rfl
    have hinit1 : Fin.init (fun _ : Fin 1 ↦ a) = Fin.elim0 := Subsingleton.elim _ _
    rw [hinit2, hinit1, PMF.pure_apply_self, one_mul, witnessModel_nextDist_zero,
      witnessModel_nextDist_succ, ite_eq_left_iff.mpr fun h ↦ absurd (fun _ ↦ ha) h]
  rw [heval 0 (by decide), heval 1 (by decide)]
  intro h; have hreal := congrArg ENNReal.toReal h
  simp only [witnessStep0PMF_apply, witnessSkewPMF_apply, ENNReal.toReal_mul,
    ENNReal.coe_toReal] at hreal
  norm_num at hreal

private lemma logb_two_one_fourth : Real.logb 2 (1 / 4 : ℝ) = -2 := by
  rw [one_div, Real.logb_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]; ring

private lemma pmfEntropyBase_witnessStep0PMF :
    InformationTheory.pmfEntropyBase 2 witnessStep0PMF = 3 / 2 := by
  rw [← crossEntropyBase2_self, crossEntropyBase2_def, Fin.sum_univ_four]
  simp only [witnessStep0PMF_apply, ENNReal.coe_toReal]; norm_num
  rw [logb_two_one_fourth, show Real.logb 2 (1 / 2 : ℝ) = -1 by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]]; ring

private lemma pmfEntropyBase_witnessSkewPMF_lt :
    InformationTheory.pmfEntropyBase 2 witnessSkewPMF < 7 / 8 := by
  rw [← crossEntropyBase2_self, crossEntropyBase2_def, Fin.sum_univ_four]
  simp only [witnessSkewPMF_apply, ENNReal.coe_toReal]; norm_num
  have h34 : Real.logb 2 (3 / 4 : ℝ) = Real.logb 2 3 - 2 := by
    rw [Real.logb_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
  have hlog3 : 3 / 2 < Real.logb 2 3 := by
    have hpow : (2 : ℝ) ^ (3 / 2 : ℝ) < 3 := by
      have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < (3 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)]
    have h := Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num) hpow
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  rw [h34, logb_two_one_fourth]; linarith

private lemma empiricalEntropy_witnessModel_le {n : ℕ} (hn : 10 ≤ n)
    {y : Fin n → Fin 4} (hy : y ∈ witnessGrammatical n) :
    witnessModel.empiricalEntropy y ≤ 1 - 1 / 16 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hy' := (mem_witnessGrammatical_iff (m + 1) y).1 hy
  rw [SequentialModel.empiricalEntropy_def, Fin.sum_univ_succ]
  have h0 : witnessModel.condDistAt y 0 = witnessStep0PMF := by
    rw [SequentialModel.condDistAt_def]; exact witnessModel_nextDist_zero _
  have hsucc : ∀ j : Fin m, witnessModel.condDistAt y j.succ = witnessSkewPMF := fun j ↦ by
    rw [SequentialModel.condDistAt_def]
    exact (witnessModel_nextDist_succ j.val _).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd (fun i ↦ by simp [Fin.take_apply, hy']) h)
  rw [h0, pmfEntropyBase_witnessStep0PMF, Finset.sum_congr rfl fun j _ ↦ by rw [hsucc j],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_inv_mul,
    div_le_iff₀ (Nat.cast_pos.2 (Nat.succ_pos m))]
  have hm9 : (9 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 9 ≤ m)
  have hmul : (m : ℝ) * InformationTheory.pmfEntropyBase 2 witnessSkewPMF ≤ (m : ℝ) * (7 / 8) :=
    mul_le_mul_of_nonneg_left pmfEntropyBase_witnessSkewPMF_lt.le (Nat.cast_nonneg m)
  push_cast; linarith

/-- Concrete non-vacuity of `HasEntropyGap` for `witnessModel` and `witnessGrammatical` with
`ε = 1/32`, `Δg = 1/16`, and `ρ = 1`. -/
theorem hasEntropyGap_witnessModel :
    HasEntropyGap witnessModel witnessGrammatical (1 / 32) (1 / 16) 1 := by
  rw [hasEntropyGap_iff]; refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 10] with n hn
  rw [one_mul]; refine Nat.cast_le.2 (Finset.card_le_card fun y hy ↦ ?_)
  rw [SequentialModel.mem_lowEntropyTypicalSet_iff]
  have hrate := grammaticalRate_witnessGrammatical (Nat.lt_of_lt_of_le (by decide : 0 < 10) hn)
  exact ⟨hy, hrate ▸ empiricalEntropy_witnessModel_le hn
    (witnessModel.purgedTypicalSet_subset (witnessGrammatical n) (1 / 32) hy)⟩

/-- **Joint non-vacuity theorem**: `witnessModel` and `witnessLanguage` simultaneously satisfy all
standing hypotheses ($g(n) \ge g_{\min} = 1 > 0$, $g(n) < \log_2 |\mathcal{Y}|$,
$1/2 \le p_G(n) < 1$ for $n \ge 1$, non-uniform prefix distribution, and `HasEntropyGap` with
$\Delta g = 1/16$, $\rho = 1$, $0 < \varepsilon = 1/32 \le \Delta g / 2$) and all conclusions of
`prop_purge`, `prop_typical`, `prop_overtypical`, and `grammarPolice_constriction`. -/
theorem witness_joint_nonvacuity :
    ((1 : ℝ) > 0 ∧ (∀ n : ℕ, 1 ≤ n →
      1 ≤ grammaticalRate (witnessGrammatical n) ∧
      grammaticalRate (witnessGrammatical n) < Real.logb 2 (Fintype.card (Fin 4) : ℝ))) ∧
    ((1 / 2 : ℝ≥0∞) > 0 ∧
      (∀ n : ℕ, (1 / 2 : ℝ≥0∞) ≤ witnessModel.grammaticalProb (witnessGrammatical n)) ∧
      (∀ n : ℕ, 1 ≤ n → witnessModel.grammaticalProb (witnessGrammatical n) < 1)) ∧
    witnessModel.prefixPMF 2 (fun _ ↦ 0) ≠ witnessModel.prefixPMF 2 (fun _ ↦ 1) ∧
    HasEntropyGap witnessModel witnessGrammatical (1 / 32) (1 / 16) 1 ∧
    Tendsto (fun n : ℕ ↦
      (witnessModel.condGrammaticalPMF (witnessGrammatical n)
        (lt_of_lt_of_le (by norm_num)
          (grammaticalProb_witnessGrammatical_ge_half n)).ne').toMeasure
          {y : Fin n → Fin 4 |
            grammaticalRate (witnessGrammatical n) + 1 / 32 < witnessModel.empiricalEntropy y})
      atTop (𝓝 0) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((SequentialModel.iid (witnessModel.prefixPMF n)).seqMeasure).map
        (grammarHittingTimeNat (witnessGrammatical n)) =
          ProbabilityTheory.geometricMeasure ⟨1 / 2, by norm_num⟩) ∧
    (∀ n : ℕ, ∀ᵐ ω ∂(SequentialModel.iid (witnessModel.prefixPMF n)).seqMeasure,
      grammarHittingTime (witnessGrammatical n) ω < ⊤) ∧
    Tendsto (fun n : ℕ ↦
      (SequentialModel.iid (witnessModel.prefixPMF n)).seqMeasure
        {ω : ℕ → Fin n → Fin 4 | grammarPoliceOutput (witnessGrammatical n) ω ∈
          witnessModel.purgedTypicalSet (witnessGrammatical n) (1 / 32)}) atTop (𝓝 1) ∧
    (∀ᶠ n : ℕ in atTop,
      ((witnessModel.purgedTypicalSet (witnessGrammatical n) (1 / 32)).card : ℝ) /
        ((witnessGrammatical n).card : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 / 16 - 1 / 32) / 2))) ∧
    Tendsto (fun n : ℕ ↦
      ((witnessModel.purgedTypicalSet (witnessGrammatical n) (1 / 32)).card : ℝ) /
        ((witnessGrammatical n).card : ℝ)) atTop (𝓝 0) ∧
    (∀ n : ℕ, ((witnessModel.overTypicalSet (witnessGrammatical n) (1 / 32)).card : ℝ) /
      ((witnessGrammatical n).card : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * (1 / 32))) ∧
    Tendsto (fun n : ℕ ↦
      ((witnessModel.overTypicalSet (witnessGrammatical n) (1 / 32)).card : ℝ) /
        ((witnessGrammatical n).card : ℝ)) atTop (𝓝 0) := by
  have hpG : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
  have hcon := grammarPolice_constriction witnessModel witnessGrammatical hpG
    (fun n _ ↦ grammaticalProb_witnessGrammatical_ge_half n) hasEntropyGap_witnessModel
    (by norm_num) (by norm_num)
  have hover := prop_overtypical witnessModel witnessGrammatical (ε := 1 / 32) (by norm_num)
  have hpurge : Tendsto (fun n : ℕ ↦
      (witnessModel.condGrammaticalPMF (witnessGrammatical n)
        (lt_of_lt_of_le hpG (grammaticalProb_witnessGrammatical_ge_half n)).ne').toMeasure
        {y : Fin n → Fin 4 |
          grammaticalRate (witnessGrammatical n) + 1 / 32 < witnessModel.empiricalEntropy y})
      atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 (prop_purge witnessModel witnessGrammatical hpG
      (fun n _ ↦ grammaticalProb_witnessGrammatical_ge_half n) (ε := 1 / 32) (by norm_num))
  have hterm : ∀ n : ℕ, ∀ᵐ ω ∂(SequentialModel.iid (witnessModel.prefixPMF n)).seqMeasure,
      grammarHittingTime (witnessGrammatical n) ω < ⊤ := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ae_grammarHittingTime_lt_top witnessModel (witnessGrammatical 0)
        (by rw [grammaticalProb_witnessGrammatical_zero]; exact one_ne_zero)
    · exact hcon.1 n hn
  refine ⟨⟨by norm_num, fun n hn ↦ ?_⟩, ⟨hpG, grammaticalProb_witnessGrammatical_ge_half,
      fun n hn ↦ ?_⟩, witnessModel_nonuniform, hasEntropyGap_witnessModel, hpurge,
    fun n hn ↦ ?_, hterm, hcon.2.2.1, hcon.2.2.2.1, hcon.2.2.2.2, hover.1, hover.2⟩
  · have hlog4 : Real.logb 2 (Fintype.card (Fin 4) : ℝ) = 2 := by
      rw [Fintype.card_fin, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.cast_pow, Nat.cast_ofNat,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
    rw [grammaticalRate_witnessGrammatical hn, hlog4]; exact ⟨le_rfl, by norm_num⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [grammaticalProb_witnessGrammatical_succ m]; norm_num
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hlaw := seqMeasure_iid_map_grammarHittingTimeNat_eq_geometricMeasure
      witnessModel (witnessGrammatical (m + 1))
      (lt_of_lt_of_le hpG (grammaticalProb_witnessGrammatical_ge_half (m + 1))).ne'
    have hparam : grammaticalProbUnitInterval witnessModel (witnessGrammatical (m + 1)) =
        ⟨1 / 2, by norm_num⟩ := by
      ext; rw [grammaticalProbUnitInterval_coe, grammaticalProb_witnessGrammatical_succ m]
      norm_num
    rwa [hparam] at hlaw

end JointNonVacuityWitness

end Papers.arxiv_2405_13798

end
