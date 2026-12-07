module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, Amira
   Alloum, Touraj Soleymani, "Optimal Denial-of-Service Attacks Against Partially-Observable
   Real-Time Monitoring Systems", arXiv:2409.16794 (v2), https://arxiv.org/abs/2409.16794.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Probability.Process.MarkovChain
public import PaperLib.Probability.Control.AverageOptimality

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# System Model, Expected AoII Dynamics, and Single-Source POMDP Formulation

This module formalizes the binary Markovian source, expected age of incorrect information (EAoII)
sequence $s_k$, channel and jamming transition probabilities, and the infinite-horizon
average-reward POMDP formulation for a single-source monitoring system under denial-of-service
jamming attacks.

## Main declarations

* `Papers.arxiv_2409_16794.sourceKernel`, `Papers.arxiv_2409_16794.sourceLaw`: Markov kernel
  and path law of the symmetric binary Markovian source with switching probability $r$.
* `Papers.arxiv_2409_16794.ageOfIncorrect`, `Papers.arxiv_2409_16794.eaoii`: exact age of
  incorrect information lag $t - V(t)$ and closed-form EAoII $s_k$ (`eq:exp_aoii`), proved equal
  to the expected AoII over the source Markov chain (`integral_ageOfIncorrect_eq_eaoii`).
* `Papers.arxiv_2409_16794.eaoii_strictMono`: monotonicity of $s_i$ with respect to $i$
  (`lem:aoui_increasing`).
* `Papers.arxiv_2409_16794.jammingKernel`, `Papers.arxiv_2409_16794.jammingExpOp`: single-slot
  controlled EAoII transition kernel (`eq:trans_pb`) and its `IsMarkovExpectationOp` operator.
* `Papers.arxiv_2409_16794.causalPolicyLaw`, `Papers.arxiv_2409_16794.avgCausalReward`:
  trajectory measure and infinite-horizon average expected reward (`eq:problem_formulation`) over
  general causal jamming policies.
* `Papers.arxiv_2409_16794.thresholdPolicy`,
  `Papers.arxiv_2409_16794.finiteHorizonCausalAvg_stationary`: deterministic threshold
  policies (extended to `ℕ∞`) and reduction of stationary policy trajectories to iterated
  `policyTransitionOp`.

## Source correspondence

* `main.tex` (`arXiv:2409.16794v2`):
  * Section 2.1: `sourceKernel`, `jammingKernel`.
  * Section 2.2: `ageOfIncorrect`, `eaoii`,
    `integral_ageOfIncorrect_eq_eaoii`, `jammingKernel_apply_false`, `jammingKernel_apply_true`.
  * Section 2.3: `causalPolicyLaw`, `avgCausalReward`.
  * Section 2.4: `eaoii_strictMono`.

## Formalization Notes

None in this module (the standard domain assumptions $0 < p < 1$, $0 < q < 1$, and
$0 < r \le 1/2$ are stated explicitly on each theorem).
-/

public section

namespace Papers.arxiv_2409_16794

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology unitInterval

section BinarySourceAndEAoII

/-- Markov transition kernel of the symmetric binary Markovian source: from state `b : Bool`, the
source switches to `!b` with probability `r` and remains in `b` with probability `1 - r`. -/
noncomputable def sourceKernel {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) : Kernel Bool Bool :=
  Kernel.ofFunOfCountable (fun b ↦
    bernoulliMeasure (!b) b ⟨r, hr₀.le, hr₁.trans (by norm_num)⟩)

/-- Definitional formula for `sourceKernel`. -/
lemma sourceKernel_def {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    sourceKernel hr₀ hr₁ =
      Kernel.ofFunOfCountable (fun b ↦
        bernoulliMeasure (!b) b ⟨r, hr₀.le, hr₁.trans (by norm_num)⟩) := by rfl

/-- Evaluation of `sourceKernel` at a state `b : Bool`. -/
@[simp, grind =]
lemma sourceKernel_apply {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (b : Bool) :
    sourceKernel hr₀ hr₁ b =
      bernoulliMeasure (!b) b ⟨r, hr₀.le, hr₁.trans (by norm_num)⟩ := by rfl

instance instIsMarkovKernelSourceKernel {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) :
    IsMarkovKernel (sourceKernel hr₀ hr₁) := by
  refine ⟨fun b ↦ ?_⟩
  rw [sourceKernel_apply]
  infer_instance

/-- Path law of the binary symmetric Markovian source starting at `x₀ : Bool`. -/
noncomputable def sourceLaw {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (x₀ : Bool) :
    Measure (ℕ → Bool) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (sourceKernel hr₀ hr₁)

/-- Definitional formula for `sourceLaw`. -/
lemma sourceLaw_def {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (x₀ : Bool) :
    sourceLaw hr₀ hr₁ x₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (sourceKernel hr₀ hr₁) := by rfl

instance instIsProbabilityMeasureSourceLaw {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2)
    (x₀ : Bool) : IsProbabilityMeasure (sourceLaw hr₀ hr₁ x₀) := by
  rw [sourceLaw_def]
  infer_instance

/-- Last match time `V(k) ≤ k` at which the source path `ω` agrees with `x₀` up to slot `k`. -/
def lastMatchTime (x₀ : Bool) (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if ω (k + 1) = x₀ then k + 1 else lastMatchTime x₀ ω k

@[simp, grind =]
lemma lastMatchTime_zero (x₀ : Bool) (ω : ℕ → Bool) : lastMatchTime x₀ ω 0 = 0 := by rfl

@[simp, grind =]
lemma lastMatchTime_succ (x₀ : Bool) (ω : ℕ → Bool) (k : ℕ) :
    lastMatchTime x₀ ω (k + 1) =
      if ω (k + 1) = x₀ then k + 1 else lastMatchTime x₀ ω k := by rfl

lemma lastMatchTime_le (x₀ : Bool) (ω : ℕ → Bool) (k : ℕ) : lastMatchTime x₀ ω k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [lastMatchTime_succ]
    split_ifs <;> omega

/-- Instantaneous Age of Incorrect Information (AoII) `k - V(k)` at lag `k = t - g(t)` when the
last successfully received estimate was `x₀`. -/
def ageOfIncorrect (x₀ : Bool) (ω : ℕ → Bool) (k : ℕ) : ℕ :=
  k - lastMatchTime x₀ ω k

lemma ageOfIncorrect_def (x₀ : Bool) (ω : ℕ → Bool) (k : ℕ) :
    ageOfIncorrect x₀ ω k = k - lastMatchTime x₀ ω k := by rfl

@[simp, grind =]
lemma ageOfIncorrect_zero (x₀ : Bool) (ω : ℕ → Bool) : ageOfIncorrect x₀ ω 0 = 0 := by
  simp [ageOfIncorrect_def]

lemma ageOfIncorrect_succ (x₀ : Bool) (ω : ℕ → Bool) (k : ℕ) :
    ageOfIncorrect x₀ ω (k + 1) =
      if ω (k + 1) = x₀ then 0 else ageOfIncorrect x₀ ω k + 1 := by
  have hle := lastMatchTime_le x₀ ω k
  simp only [ageOfIncorrect_def, lastMatchTime_succ]
  split_ifs <;> omega

lemma ageOfIncorrect_le (x₀ : Bool) (ω : ℕ → Bool) (k : ℕ) : ageOfIncorrect x₀ ω k ≤ k := by
  rw [ageOfIncorrect_def]
  exact Nat.sub_le k _

private lemma lt_ageOfIncorrect_iff (x₀ : Bool) (ω : ℕ → Bool) (k m : ℕ) :
    m < ageOfIncorrect x₀ ω k ↔ m < k ∧ ∀ j ∈ Finset.Icc (k - m) k, ω j ≠ x₀ := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [ageOfIncorrect_succ]
    split_ifs with h
    · refine ⟨fun hm ↦ False.elim (Nat.not_lt_zero m hm), fun ⟨hm, hall⟩ ↦ ?_⟩
      exfalso
      refine hall (k + 1) ?_ h
      rw [Finset.mem_Icc]
      exact ⟨Nat.sub_le (k + 1) m, le_rfl⟩
    · cases m with
      | zero =>
        simp only [Nat.zero_lt_succ, true_and, Nat.sub_zero, Finset.Icc_self,
          Finset.mem_singleton, forall_eq]
        exact ⟨fun _ ↦ h, fun _ ↦ trivial⟩
      | succ m =>
        rw [Nat.succ_lt_succ_iff, ih m, Nat.succ_lt_succ_iff, Nat.succ_sub_succ]
        constructor
        · rintro ⟨hm, hall⟩
          refine ⟨hm, fun j hj ↦ ?_⟩
          rw [Finset.mem_Icc] at hj
          by_cases hjk : j = k + 1
          · exact hjk ▸ h
          · exact hall j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩)
        · rintro ⟨hm, hall⟩
          refine ⟨hm, fun j hj ↦ ?_⟩
          rw [Finset.mem_Icc] at hj
          exact hall j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩)

private lemma sourceLaw_eval_eq {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (x₀ : Bool) (k : ℕ) :
    (sourceLaw hr₀ hr₁ x₀).real {ω | ω k = x₀} = (1 + (1 - 2 * r) ^ k) / 2 ∧
      (sourceLaw hr₀ hr₁ x₀).real {ω | ω k ≠ x₀} = (1 - (1 - 2 * r) ^ k) / 2 := by
  have hm : ∀ j : ℕ, MeasurableSet {ω : ℕ → Bool | ω j = x₀} := fun j ↦
    measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  induction k with
  | zero =>
    have h0 : (sourceLaw hr₀ hr₁ x₀) {ω | ω 0 = x₀} = 1 := by
      have hmap0 := TauCeti.Probability.markovChainLaw_map_eval_zero
        (ν := Measure.dirac x₀) (κ := sourceKernel hr₀ hr₁)
      have heq : {ω : ℕ → Bool | ω 0 = x₀} = (fun ω : ℕ → Bool ↦ ω 0) ⁻¹' ({x₀} : Set Bool) :=
        rfl
      rw [sourceLaw_def, heq, ← Measure.map_apply (measurable_pi_apply 0)
        (measurableSet_singleton x₀), hmap0, Measure.dirac_apply' _ (measurableSet_singleton x₀)]
      simp
    have h0r : (sourceLaw hr₀ hr₁ x₀).real {ω | ω 0 = x₀} = 1 := by
      simp [Measure.real, h0]
    have h1r : (sourceLaw hr₀ hr₁ x₀).real {ω | ω 0 ≠ x₀} = 0 := by
      have hc : {ω : ℕ → Bool | ω 0 ≠ x₀} = {ω | ω 0 = x₀}ᶜ := rfl
      rw [hc, measureReal_compl (hm 0), probReal_univ, h0r, sub_self]
    refine ⟨?_, ?_⟩
    · rw [h0r]; norm_num
    · rw [h1r]; norm_num
  | succ k ih =>
    have hsucc := TauCeti.Probability.markovChainLaw_map_pair_succ
      (ν := Measure.dirac x₀) (κ := sourceKernel hr₀ hr₁) k
    have hpair_eq : (sourceLaw hr₀ hr₁ x₀) {ω | ω (k + 1) = x₀} =
        ((sourceLaw hr₀ hr₁ x₀).map (fun ω ↦ ω k) ⊗ₘ sourceKernel hr₀ hr₁)
          (Set.univ ×ˢ {x₀}) := by
      rw [sourceLaw_def, ← hsucc, Measure.map_apply
        ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1)))
        (MeasurableSet.univ.prod (measurableSet_singleton x₀))]
      congr 1
      ext ω
      simp
    have hcomp_sum :
        (sourceLaw hr₀ hr₁ x₀).real {ω | ω (k + 1) = x₀} =
          (1 - r) * (sourceLaw hr₀ hr₁ x₀).real {ω | ω k = x₀} +
            r * (sourceLaw hr₀ hr₁ x₀).real {ω | ω k ≠ x₀} := by
      rw [Measure.real, hpair_eq, Measure.compProd_apply
        (MeasurableSet.univ.prod (measurableSet_singleton x₀))]
      have hsplit : ∀ b : Bool,
          (sourceKernel hr₀ hr₁ b) (Prod.mk b ⁻¹' (Set.univ ×ˢ {x₀})) =
            if b = x₀ then ENNReal.ofReal (1 - r) else ENNReal.ofReal r := by
        intro b
        have hpre : Prod.mk b ⁻¹' (Set.univ ×ˢ {x₀}) = ({x₀} : Set Bool) := by
          ext y; simp
        rw [hpre, sourceKernel_apply]
        split_ifs with hbx
        · subst hbx
          rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton b)
            (by simp) (Set.mem_singleton b), ← ENNReal.ofReal_coe_nnreal,
            unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
        · have hbne : (!b) = x₀ := by cases b <;> cases x₀ <;> simp_all
          rw [← hbne, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton (!b))
            (Set.mem_singleton (!b)) (by simp), ← ENNReal.ofReal_coe_nnreal,
            unitInterval.coe_toNNReal]
      have hlint : ∫⁻ b, (sourceKernel hr₀ hr₁ b) (Prod.mk b ⁻¹' (Set.univ ×ˢ {x₀}))
          ∂((sourceLaw hr₀ hr₁ x₀).map (fun ω ↦ ω k)) =
          ENNReal.ofReal (1 - r) * (sourceLaw hr₀ hr₁ x₀) {ω | ω k = x₀} +
            ENNReal.ofReal r * (sourceLaw hr₀ hr₁ x₀) {ω | ω k ≠ x₀} := by
        simp_rw [hsplit]
        rw [lintegral_fintype]
        have hbool : ∀ P : Bool → ℝ≥0∞, (∑ b : Bool, P b) = P x₀ + P (!x₀) := fun P ↦ by
          cases x₀ <;> simp [add_comm]
        rw [hbool]
        have heq_map : ((sourceLaw hr₀ hr₁ x₀).map (fun ω ↦ ω k)) {x₀} =
            (sourceLaw hr₀ hr₁ x₀) {ω | ω k = x₀} := by
          rw [Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton x₀)]
          rfl
        have hne_map : ((sourceLaw hr₀ hr₁ x₀).map (fun ω ↦ ω k)) {!x₀} =
            (sourceLaw hr₀ hr₁ x₀) {ω | ω k ≠ x₀} := by
          rw [Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton (!x₀))]
          congr 1
          ext ω
          cases x₀ <;> cases hω : ω k <;> simp
        simp only [ite_true, Bool.not_eq_self, ite_false, heq_map, hne_map]
      rw [hlint, ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hr₀.le]
      simp only [Measure.real]
    have heq_next : (sourceLaw hr₀ hr₁ x₀).real {ω | ω (k + 1) = x₀} =
        (1 + (1 - 2 * r) ^ (k + 1)) / 2 := by
      rw [hcomp_sum, ih.1, ih.2, pow_succ]
      ring
    have hne_next : (sourceLaw hr₀ hr₁ x₀).real {ω | ω (k + 1) ≠ x₀} =
        (1 - (1 - 2 * r) ^ (k + 1)) / 2 := by
      have hc : {ω : ℕ → Bool | ω (k + 1) ≠ x₀} = {ω | ω (k + 1) = x₀}ᶜ := rfl
      rw [hc, measureReal_compl (hm (k + 1)), probReal_univ, heq_next]
      ring
    exact ⟨heq_next, hne_next⟩

private lemma sourceLaw_tail_mismatch_eq {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2)
    (x₀ : Bool) (k m : ℕ) (hm : m < k) :
    (sourceLaw hr₀ hr₁ x₀).real {ω | ∀ j ∈ Finset.Icc (k - m) k, ω j ≠ x₀} =
      ((1 - (1 - 2 * r) ^ (k - m)) / 2) * (1 - r) ^ m := by
  induction m generalizing k with
  | zero =>
    simp only [Nat.sub_zero, Finset.Icc_self, Finset.mem_singleton, forall_eq, pow_zero, mul_one]
    exact (sourceLaw_eval_eq hr₀ hr₁ x₀ k).2
  | succ m ih =>
    have hk_pos : 0 < k := by omega
    have hm' : m < k - 1 := by omega
    have hset : {ω : ℕ → Bool | ∀ j ∈ Finset.Icc (k - (m + 1)) k, ω j ≠ x₀} =
        {ω : ℕ → Bool | ∀ j ∈ Finset.Icc (k - 1 - m) (k - 1), ω j ≠ x₀} ∩
          (fun ω ↦ ω k) ⁻¹' {b | b ≠ x₀} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Finset.mem_Icc]
      constructor
      · intro h
        exact ⟨fun j hj ↦ h j ⟨by omega, by omega⟩, h k ⟨by omega, le_rfl⟩⟩
      · rintro ⟨h1, h2⟩ j hj
        by_cases hjk : j = k
        · exact hjk ▸ h2
        · exact h1 j ⟨by omega, by omega⟩
    have hB_piLE : MeasurableSet[MeasureTheory.Filtration.piLE (k - 1)]
        {ω : ℕ → Bool | ∀ j ∈ Finset.Icc (k - 1 - m) (k - 1), ω j ≠ x₀} := by
      rw [MeasureTheory.Filtration.piLE_eq_comap_frestrictLe]
      refine ⟨{w : Finset.Iic (k - 1) → Bool | ∀ j : Finset.Iic (k - 1),
        j.1 ∈ Finset.Icc (k - 1 - m) (k - 1) → w j ≠ x₀}, .of_discrete, ?_⟩
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Preorder.frestrictLe_apply]
      constructor
      · intro h j hj; exact h ⟨j, Finset.mem_Iic.mpr (Finset.mem_Icc.mp hj).2⟩ hj
      · intro h j hj; exact h j.1 hj
    have hinter := MeasureTheory.Measure.markovChainLaw_inter_preimage_eval_succ
      (ν := Measure.dirac x₀) (κ := sourceKernel hr₀ hr₁) (k - 1) hB_piLE
      (.of_discrete (s := {b : Bool | b ≠ x₀}))
    have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
    rw [hk_eq] at hinter
    rw [hset, sourceLaw_def, Measure.real, hinter]
    have hconst : ∫⁻ ω in {ω : ℕ → Bool | ∀ j ∈ Finset.Icc (k - 1 - m) (k - 1), ω j ≠ x₀},
        sourceKernel hr₀ hr₁ (ω (k - 1)) {b | b ≠ x₀}
        ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (sourceKernel hr₀ hr₁)) =
        ENNReal.ofReal (1 - r) *
          (TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (sourceKernel hr₀ hr₁))
            {ω : ℕ → Bool | ∀ j ∈ Finset.Icc (k - 1 - m) (k - 1), ω j ≠ x₀} := by
      rw [setLIntegral_congr_fun (g := fun _ ↦ ENNReal.ofReal (1 - r))
        (MeasureTheory.Filtration.piLE.le (k - 1) _ hB_piLE)]
      · rw [setLIntegral_const]
      · intro ω hω
        have hkm : ω (k - 1) ≠ x₀ := hω (k - 1) (Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩)
        have hset_c : {b : Bool | b ≠ x₀} = ({!x₀} : Set Bool) := by
          ext b; cases b <;> cases x₀ <;> simp
        have hkm_eq : ω (k - 1) = !x₀ := by cases h1 : ω (k - 1) <;> cases x₀ <;> simp_all
        dsimp only
        rw [hkm_eq, hset_c, sourceKernel_apply,
          bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton (!x₀))
            (by simp) (Set.mem_singleton (!x₀)),
          ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    rw [hconst, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    have ih_k := ih (k - 1) hm'
    rw [sourceLaw_def, Measure.real] at ih_k
    have hsub_eq : k - 1 - m = k - (m + 1) := by omega
    simp_rw [hsub_eq] at ih_k ⊢
    rw [ih_k, pow_succ]
    ring

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Closed-form Expected Age of Incorrect Information (EAoII) at lag `k` (`eq:exp_aoii`):
`s_k = (1 + (1 - 2r)^{k+1} - 2(1 - r)^{k+1}) / (2r)`. -/
noncomputable def eaoii (r : ℝ) (k : ℕ) : ℝ :=
  (1 + (1 - 2 * r) ^ (k + 1) - 2 * (1 - r) ^ (k + 1)) / (2 * r)

/-- Definitional formula for `eaoii`. -/
lemma eaoii_def (r : ℝ) (k : ℕ) :
    eaoii r k = (1 + (1 - 2 * r) ^ (k + 1) - 2 * (1 - r) ^ (k + 1)) / (2 * r) := by rfl

@[simp, grind =]
lemma eaoii_zero (r : ℝ) : eaoii r 0 = 0 := by
  rw [eaoii_def]
  ring

/-- Successive difference of the EAoII sequence:
`s_{i+1} - s_i = (1 - r)^{i+1} - (1 - 2r)^{i+1}`. -/
lemma eaoii_succ_sub {r : ℝ} (hr : r ≠ 0) (i : ℕ) :
    eaoii r (i + 1) - eaoii r i = (1 - r) ^ (i + 1) - (1 - 2 * r) ^ (i + 1) := by
  simp only [eaoii_def, pow_succ]
  field_simp [hr]
  ring

/-- Lemma 1 (`lem:aoui_increasing`): for `0 < r ≤ 1/2`, the EAoII sequence `k ↦ s_k` is strictly
increasing. -/
theorem eaoii_strictMono {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) : StrictMono (eaoii r) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  rw [← sub_pos, eaoii_succ_sub hr₀.ne' i]
  have h0 : 0 ≤ 1 - 2 * r := by linarith
  have hlt : 1 - 2 * r < 1 - r := by linarith
  exact sub_pos.mpr (pow_lt_pow_left₀ hlt h0 (Nat.succ_ne_zero i))

/-- Nonnegativity of `eaoii r k` for `0 < r ≤ 1/2`. -/
lemma eaoii_nonneg {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (k : ℕ) : 0 ≤ eaoii r k := by
  rw [← eaoii_zero r]
  exact (eaoii_strictMono hr₀ hr₁).monotone (Nat.zero_le k)

/-- Upper bound `eaoii r k ≤ 1 / (2 * r)` for `0 < r ≤ 1/2`. -/
lemma eaoii_le {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (k : ℕ) :
    eaoii r k ≤ 1 / (2 * r) := by
  rw [eaoii_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : (1 - 2 * r) ^ (k + 1) ≤ 2 * (1 - r) ^ (k + 1) := by
    have hle : 1 - 2 * r ≤ 1 - r := by linarith
    have h0 : 0 ≤ 1 - 2 * r := by linarith
    have hpow : (1 - 2 * r) ^ (k + 1) ≤ (1 - r) ^ (k + 1) := pow_le_pow_left₀ h0 hle _
    have hnonneg : 0 ≤ (1 - r) ^ (k + 1) := pow_nonneg (by linarith) _
    linarith
  linarith

/-- Derivation of `eq:exp_aoii` from the binary symmetric Markovian source (`kriouile2021aoii`,
Lemmas 1 and 2): the expected age of incorrect information `E[t - V(t)]` at lag `k = t - g(t)`
equals `eaoii r k`. -/
theorem integral_ageOfIncorrect_eq_eaoii {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2)
    (x₀ : Bool) (k : ℕ) :
    ∫ ω, (ageOfIncorrect x₀ ω k : ℝ) ∂(sourceLaw hr₀ hr₁ x₀) = eaoii r k := by
  have hint_sum : ∀ ω : ℕ → Bool, (ageOfIncorrect x₀ ω k : ℝ) =
      ∑ m ∈ Finset.range k,
        ({ω | m < ageOfIncorrect x₀ ω k}).indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    have hcard : (Finset.filter (fun m ↦ m < ageOfIncorrect x₀ ω k) (Finset.range k)).card =
        ageOfIncorrect x₀ ω k := by
      have hsub : Finset.filter (fun m ↦ m < ageOfIncorrect x₀ ω k) (Finset.range k) =
          Finset.range (ageOfIncorrect x₀ ω k) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h (ageOfIncorrect_le x₀ ω k), h⟩⟩
      rw [hsub, Finset.card_range]
    rw [← hcard, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Set.indicator_apply]
  have hm_meas : ∀ m : ℕ, MeasurableSet {ω : ℕ → Bool | m < ageOfIncorrect x₀ ω k} :=
    fun m ↦ by
      have : {ω : ℕ → Bool | m < ageOfIncorrect x₀ ω k} =
          {ω : ℕ → Bool | m < k ∧ ∀ j ∈ Finset.Icc (k - m) k, ω j ≠ x₀} := by
        ext ω; exact lt_ageOfIncorrect_iff x₀ ω k m
      rw [this]
      by_cases hmk : m < k
      · have hbi : {ω : ℕ → Bool | m < k ∧ ∀ j ∈ Finset.Icc (k - m) k, ω j ≠ x₀} =
            ⋂ j ∈ Finset.Icc (k - m) k, {ω : ℕ → Bool | ω j ≠ x₀} := by
          ext ω; simp [hmk]
        rw [hbi]
        exact Finset.measurableSet_biInter _ fun j _ ↦
          (measurableSet_eq_fun (measurable_pi_apply j) measurable_const).compl
      · simp [hmk]
  have h_eq : ∫ ω, (ageOfIncorrect x₀ ω k : ℝ) ∂(sourceLaw hr₀ hr₁ x₀) =
      ∑ m ∈ Finset.range k,
        (sourceLaw hr₀ hr₁ x₀).real {ω | m < ageOfIncorrect x₀ ω k} := by
    simp_rw [hint_sum]
    rw [integral_finset_sum_real (Finset.range k) fun m _ ↦
      (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator (hm_meas m)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1eq : (fun _ : ℕ → Bool ↦ (1 : ℝ)) = 1 := rfl
    rw [h1eq, integral_indicator_one (hm_meas m)]
  rw [h_eq]
  have hterm : ∀ m ∈ Finset.range k,
      (sourceLaw hr₀ hr₁ x₀).real {ω | m < ageOfIncorrect x₀ ω k} =
        ((1 - (1 - 2 * r) ^ (k - m)) / 2) * (1 - r) ^ m := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hset : {ω : ℕ → Bool | m < ageOfIncorrect x₀ ω k} =
        {ω : ℕ → Bool | ∀ j ∈ Finset.Icc (k - m) k, ω j ≠ x₀} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [lt_ageOfIncorrect_iff]
      simp [hm]
    rw [hset]
    exact sourceLaw_tail_mismatch_eq hr₀ hr₁ x₀ k m hm
  rw [Finset.sum_congr rfl hterm]
  clear hint_sum hm_meas h_eq hterm
  have hr_ne : (1 - r : ℝ) ≠ 1 := by linarith
  have h1 : ∑ m ∈ Finset.range k, ((1 : ℝ) / 2) * (1 - r) ^ m =
      (1 - (1 - r) ^ k) / (2 * r) := by
    rw [← Finset.mul_sum, geom_sum_eq hr_ne]
    field_simp [hr₀.ne']
    ring
  have h2 : ∑ m ∈ Finset.range k, (((1 - 2 * r) ^ (k - m)) / 2) * (1 - r) ^ m =
      (1 - 2 * r) * ((1 - r) ^ k - (1 - 2 * r) ^ k) / (2 * r) := by
    have hmul : 2 * r * ∑ m ∈ Finset.range k,
        (((1 - 2 * r) ^ (k - m)) / 2) * (1 - r) ^ m =
        (1 - 2 * r) * ((1 - r) ^ k - (1 - 2 * r) ^ k) := by
      have hterm2 : ∀ m ∈ Finset.range k,
          2 * r * ((((1 - 2 * r) ^ (k - m)) / 2) * (1 - r) ^ m) =
            (1 - 2 * r) * ((1 - 2 * r) ^ (k - (m + 1)) * (1 - r) ^ (m + 1) -
              (1 - 2 * r) ^ (k - m) * (1 - r) ^ m) := by
        intro m hm
        rw [Finset.mem_range] at hm
        have hpow : (1 - 2 * r) ^ (k - m) = (1 - 2 * r) ^ (k - (m + 1)) * (1 - 2 * r) := by
          rw [← pow_succ, show k - (m + 1) + 1 = k - m by omega]
        rw [hpow, pow_succ]
        ring
      rw [Finset.mul_sum, Finset.sum_congr rfl hterm2, ← Finset.mul_sum,
        Finset.sum_range_sub (fun m ↦ (1 - 2 * r) ^ (k - m) * (1 - r) ^ m) k]
      simp
    have h2r : 2 * r ≠ 0 := by positivity
    exact (eq_div_iff h2r).mpr (by rw [mul_comm, hmul])
  have hsplit : ∑ m ∈ Finset.range k, ((1 - (1 - 2 * r) ^ (k - m)) / 2) * (1 - r) ^ m =
      (∑ m ∈ Finset.range k, ((1 : ℝ) / 2) * (1 - r) ^ m) -
        ∑ m ∈ Finset.range k, (((1 - 2 * r) ^ (k - m)) / 2) * (1 - r) ^ m := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hsplit, h1, h2, eaoii_def]
  field_simp [hr₀.ne']
  ring

end BinarySourceAndEAoII

section ControlledTransitionAndPOMDP

/-- Controlled single-step EAoII transition kernel (`eq:trans_pb`): under passive action `false`
(`d = 0`), transitions from `k` to `0` with probability `p` and `k + 1` with `1 - p`; under active
jamming `true` (`d = 1`), transitions to `0` with probability `p(1 - q)` and `k + 1` with
`1 - p(1 - q)`. -/
noncomputable def jammingKernel {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (d : Bool) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable (fun k ↦
    if d then
      bernoulliMeasure 0 (k + 1) ⟨p * (1 - q), by positivity, by nlinarith⟩
    else bernoulliMeasure 0 (k + 1) ⟨p, hp₀.le, hp₁.le⟩)

/-- Definitional formula for `jammingKernel`. -/
lemma jammingKernel_def {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (d : Bool) :
    jammingKernel hp₀ hp₁ hq₀ hq₁ d = Kernel.ofFunOfCountable (fun k ↦
      if d then
        bernoulliMeasure 0 (k + 1) ⟨p * (1 - q), by positivity, by nlinarith⟩
      else bernoulliMeasure 0 (k + 1) ⟨p, hp₀.le, hp₁.le⟩) := by rfl

@[simp, grind =]
lemma jammingKernel_apply_false {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (k : ℕ) :
    jammingKernel hp₀ hp₁ hq₀ hq₁ false k = bernoulliMeasure 0 (k + 1) ⟨p, hp₀.le, hp₁.le⟩ := by
  rfl

@[simp, grind =]
lemma jammingKernel_apply_true {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (k : ℕ) :
    jammingKernel hp₀ hp₁ hq₀ hq₁ true k =
      bernoulliMeasure 0 (k + 1) ⟨p * (1 - q), by positivity, by nlinarith⟩ := by
  rfl

instance instIsMarkovKernelJammingKernel {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (d : Bool) : IsMarkovKernel (jammingKernel hp₀ hp₁ hq₀ hq₁ d) := by
  refine ⟨fun k ↦ ?_⟩
  cases d
  · rw [jammingKernel_apply_false]; infer_instance
  · rw [jammingKernel_apply_true]; infer_instance

/-- Pointwise expectation identity for `jammingKernel` under passive action (`d = 0`). -/
@[grind =]
lemma integral_jammingKernel_false {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (k : ℕ) (f : ℕ → ℝ) :
    ∫ s', f s' ∂(jammingKernel hp₀ hp₁ hq₀ hq₁ false k) = p * f 0 + (1 - p) * f (k + 1) := by
  rw [jammingKernel_apply_false, integral_bernoulliMeasure]
  simp

/-- Pointwise expectation identity for `jammingKernel` under active jamming (`d = 1`). -/
@[grind =]
lemma integral_jammingKernel_true {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (k : ℕ) (f : ℕ → ℝ) :
    ∫ s', f s' ∂(jammingKernel hp₀ hp₁ hq₀ hq₁ true k) =
      p * (1 - q) * f 0 + (1 - p * (1 - q)) * f (k + 1) := by
  rw [jammingKernel_apply_true, integral_bernoulliMeasure]
  simp

private lemma integrable_jammingKernel {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (d : Bool) (k : ℕ) (f : ℕ → ℝ) :
    Integrable f (jammingKernel hp₀ hp₁ hq₀ hq₁ d k) := by
  cases d
  · rw [jammingKernel_apply_false]; exact integrable_bernoulliMeasure 0 (k + 1) _ f
  · rw [jammingKernel_apply_true]; exact integrable_bernoulliMeasure 0 (k + 1) _ f

/-- Markov expectation operator `K : Bool → (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)` associated to
`jammingKernel`. -/
noncomputable def jammingExpOp {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (d : Bool) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun f k := ∫ s', f s' ∂(jammingKernel hp₀ hp₁ hq₀ hq₁ d k)
  map_add' f g := by
    ext k
    exact integral_add (integrable_jammingKernel hp₀ hp₁ hq₀ hq₁ d k f)
      (integrable_jammingKernel hp₀ hp₁ hq₀ hq₁ d k g)
  map_smul' c f := by
    ext k
    exact integral_smul c f

lemma jammingExpOp_def {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (d : Bool) (f : ℕ → ℝ) :
    jammingExpOp hp₀ hp₁ hq₀ hq₁ d f =
      fun k ↦ ∫ s', f s' ∂(jammingKernel hp₀ hp₁ hq₀ hq₁ d k) := by rfl

@[simp, grind =]
lemma jammingExpOp_apply_false {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : ℕ → ℝ) (k : ℕ) :
    jammingExpOp hp₀ hp₁ hq₀ hq₁ false f k = p * f 0 + (1 - p) * f (k + 1) :=
  integral_jammingKernel_false hp₀ hp₁ hq₀ hq₁ k f

@[simp, grind =]
lemma jammingExpOp_apply_true {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : ℕ → ℝ) (k : ℕ) :
    jammingExpOp hp₀ hp₁ hq₀ hq₁ true f k =
      p * (1 - q) * f 0 + (1 - p * (1 - q)) * f (k + 1) :=
  integral_jammingKernel_true hp₀ hp₁ hq₀ hq₁ k f

/-- `jammingExpOp` is a Markov expectation operator (`IsMarkovExpectationOp`) for each action. -/
theorem isMarkovExpectationOp_jammingExpOp {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (d : Bool) : IsMarkovExpectationOp (jammingExpOp hp₀ hp₁ hq₀ hq₁ d) := by
  rw [isMarkovExpectationOp_iff]
  refine ⟨fun f g hfg k ↦ ?_, fun k ↦ ?_⟩
  · exact integral_mono (integrable_jammingKernel hp₀ hp₁ hq₀ hq₁ d k f)
      (integrable_jammingKernel hp₀ hp₁ hq₀ hq₁ d k g) hfg
  · cases d <;> simp

/-- Instantaneous single-source reward `R(s_k, d) = s_k - λ d`. -/
noncomputable def singleStepReward (r lam : ℝ) (k : ℕ) (d : Bool) : ℝ :=
  eaoii r k - lam * (if d then 1 else 0)

lemma singleStepReward_def (r lam : ℝ) :
    singleStepReward r lam = fun k d ↦ eaoii r k - lam * (if d then 1 else 0) := by rfl

@[simp, grind =]
lemma singleStepReward_apply (r lam : ℝ) (k : ℕ) (d : Bool) :
    singleStepReward r lam k d = eaoii r k - lam * (if d then 1 else 0) := by rfl

/-- Unit-cost indicator `c(k, d) = 1_{d = true}` for active jamming. -/
def actionCost (_k : ℕ) (d : Bool) : ℝ :=
  if d then 1 else 0

lemma actionCost_def :
    actionCost = fun (_k : ℕ) (d : Bool) ↦ if d then (1 : ℝ) else 0 := by rfl

@[simp, grind =]
lemma actionCost_apply (k : ℕ) (d : Bool) : actionCost k d = if d then 1 else 0 := by rfl

/-- Net reward `r - λ c` coincides with `singleStepReward`. -/
lemma netReward_eaoii_eq_singleStepReward (r lam : ℝ) (k : ℕ) (d : Bool) :
    netReward (fun x _ ↦ eaoii r x) actionCost lam k d = singleStepReward r lam k d := by
  simp [netReward_apply, actionCost_apply, singleStepReward_apply]

/-- Causal (possibly randomized, history-dependent) jamming policy: at each slot `n`, a Markov
kernel selecting the jamming action `Bool` given the observed state history `(Finset.Iic n → ℕ)`.
-/
abbrev CausalJammingPolicy : Type :=
  (n : ℕ) → Kernel (Π _ : Finset.Iic n, ℕ) Bool

/-- Extract the state history from a state-action history `(Finset.Iic n → ℕ × Bool)` and append
next state `s'`. -/
def appendStateHistory (n : ℕ) (h : Π _ : Finset.Iic n, ℕ × Bool) (s' : ℕ) :
    Π _ : Finset.Iic (n + 1), ℕ :=
  fun i ↦ if hi : i.1 ≤ n then (h ⟨i.1, Finset.mem_Iic.mpr hi⟩).1 else s'

/-- Single-step state-action transition kernel on histories for a causal jamming policy `φ`. -/
noncomputable def causalStepKernel {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (φ : CausalJammingPolicy) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, ℕ × Bool) (ℕ × Bool) :=
  Kernel.compProd
    (Kernel.ofFunOfCountable fun h : Π _ : Finset.Iic n, ℕ × Bool ↦
      jammingKernel hp₀ hp₁ hq₀ hq₁ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
        (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1)
    (Kernel.comap (φ (n + 1)) (fun hs ↦ appendStateHistory n hs.1 hs.2) .of_discrete)

lemma causalStepKernel_def {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (φ : CausalJammingPolicy) (n : ℕ) :
    causalStepKernel hp₀ hp₁ hq₀ hq₁ φ n =
      Kernel.compProd
        (Kernel.ofFunOfCountable fun h : Π _ : Finset.Iic n, ℕ × Bool ↦
          jammingKernel hp₀ hp₁ hq₀ hq₁ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
            (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1)
        (Kernel.comap (φ (n + 1)) (fun hs ↦ appendStateHistory n hs.1 hs.2) .of_discrete) := by
  rfl

instance instIsMarkovKernelCausalStepKernel {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (φ : CausalJammingPolicy) [∀ n, IsMarkovKernel (φ n)]
    (n : ℕ) : IsMarkovKernel (causalStepKernel hp₀ hp₁ hq₀ hq₁ φ n) := by
  rw [causalStepKernel_def]
  have hfst : IsMarkovKernel
      (Kernel.ofFunOfCountable fun h : Π _ : Finset.Iic n, ℕ × Bool ↦
        jammingKernel hp₀ hp₁ hq₀ hq₁ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
          (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1) :=
    ⟨fun h ↦ (instIsMarkovKernelJammingKernel hp₀ hp₁ hq₀ hq₁
      (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2).isProbabilityMeasure _⟩
  exact ProbabilityTheory.Kernel.IsMarkovKernel.compProd _ _

/-- Initial distribution on `ℕ × Bool` starting at state `k₀` under `φ 0`. -/
noncomputable def causalInitLaw (φ : CausalJammingPolicy) (k₀ : ℕ) : Measure (ℕ × Bool) :=
  Measure.dirac k₀ ⊗ₘ (φ 0).comap (fun s (_ : Finset.Iic 0) ↦ s) .of_discrete

lemma causalInitLaw_def (φ : CausalJammingPolicy) (k₀ : ℕ) :
    causalInitLaw φ k₀ =
      Measure.dirac k₀ ⊗ₘ (φ 0).comap (fun s (_ : Finset.Iic 0) ↦ s) .of_discrete := by rfl

instance instIsProbabilityMeasureCausalInitLaw (φ : CausalJammingPolicy)
    [∀ n, IsMarkovKernel (φ n)] (k₀ : ℕ) : IsProbabilityMeasure (causalInitLaw φ k₀) := by
  rw [causalInitLaw_def]
  infer_instance

/-- Path probability measure `P^{φ}_{k₀}` on trajectories `ℕ → ℕ × Bool` induced by a causal
jamming policy `φ` starting at EAoII index `k₀`. -/
noncomputable def causalPolicyLaw {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (φ : CausalJammingPolicy) [∀ n, IsMarkovKernel (φ n)] (k₀ : ℕ) : Measure (ℕ → ℕ × Bool) :=
  Kernel.trajMeasure (X := fun _ ↦ ℕ × Bool) (causalInitLaw φ k₀)
    (causalStepKernel hp₀ hp₁ hq₀ hq₁ φ)

/-- Definitional formula for `causalPolicyLaw`. -/
lemma causalPolicyLaw_def {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (φ : CausalJammingPolicy) [∀ n, IsMarkovKernel (φ n)] (k₀ : ℕ) :
    causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀ =
      Kernel.trajMeasure (X := fun _ ↦ ℕ × Bool) (causalInitLaw φ k₀)
        (causalStepKernel hp₀ hp₁ hq₀ hq₁ φ) := by rfl

instance instIsProbabilityMeasureCausalPolicyLaw {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (φ : CausalJammingPolicy) [∀ n, IsMarkovKernel (φ n)]
    (k₀ : ℕ) : IsProbabilityMeasure (causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀) := by
  rw [causalPolicyLaw_def]
  infer_instance

/-- Canonical causal jamming policy associated to any stationary deterministic policy
`π : ℕ → Bool`. -/
noncomputable def stationaryCausalPolicy (π : ℕ → Bool) : CausalJammingPolicy :=
  fun n ↦ Kernel.deterministic (fun h ↦ π (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)) .of_discrete

instance instIsMarkovKernelStationaryCausalPolicy (π : ℕ → Bool) (n : ℕ) :
    IsMarkovKernel (stationaryCausalPolicy π n) := by
  rw [stationaryCausalPolicy]
  infer_instance

/-- Finite-horizon expected total reward
`(1 / T) E^φ [ ∑_{t=0}^{T-1} R^φ(t) | s(0) = s_{k₀} ]`. -/
noncomputable def finiteHorizonCausalAvg {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (r lam : ℝ) (φ : CausalJammingPolicy) [∀ n, IsMarkovKernel (φ n)]
    (k₀ T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∫ ω, (∑ t ∈ Finset.range T, singleStepReward r lam (ω t).1 (ω t).2)
    ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀)

lemma finiteHorizonCausalAvg_def {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (r lam : ℝ) (φ : CausalJammingPolicy) [∀ n, IsMarkovKernel (φ n)]
    (k₀ T : ℕ) :
    finiteHorizonCausalAvg hp₀ hp₁ hq₀ hq₁ r lam φ k₀ T =
      (1 / (T : ℝ)) * ∫ ω, (∑ t ∈ Finset.range T, singleStepReward r lam (ω t).1 (ω t).2)
        ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀) := by rfl

/-- Long-run expected average reward (`eq:problem_formulation`) of a causal jamming policy `φ`
starting from `s_{k₀}`:
`liminf_{T → ∞} (1 / T) E^φ [ ∑_{t=0}^{T-1} R^φ(t) | s(0) = s_{k₀} ]`. -/
noncomputable def avgCausalReward {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (r lam : ℝ) (φ : CausalJammingPolicy) [∀ n, IsMarkovKernel (φ n)] (k₀ : ℕ) : ℝ :=
  Filter.liminf (finiteHorizonCausalAvg hp₀ hp₁ hq₀ hq₁ r lam φ k₀) atTop

lemma avgCausalReward_def {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (r lam : ℝ) (φ : CausalJammingPolicy) [∀ n, IsMarkovKernel (φ n)] (k₀ : ℕ) :
    avgCausalReward hp₀ hp₁ hq₀ hq₁ r lam φ k₀ =
      Filter.liminf (finiteHorizonCausalAvg hp₀ hp₁ hq₀ hq₁ r lam φ k₀) atTop := by rfl

/-- Boundedness of `singleStepReward r lam`. -/
lemma abs_singleStepReward_le {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ) (k : ℕ)
    (d : Bool) : |singleStepReward r lam k d| ≤ 1 / (2 * r) + |lam| := by
  rw [singleStepReward_apply]
  have hs0 : 0 ≤ eaoii r k := eaoii_nonneg hr₀ hr₁ k
  have hs1 : eaoii r k ≤ 1 / (2 * r) := eaoii_le hr₀ hr₁ k
  have h1 : |eaoii r k| ≤ 1 / (2 * r) := abs_le.mpr ⟨by linarith, hs1⟩
  have h2 : |lam * (if d then (1 : ℝ) else 0)| ≤ |lam| := by
    split_ifs <;> simp
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- One-step causal trajectory expectation law for any bounded function `V : ℕ → ℝ` of the next
state: `E^φ[V(s_{n+1})] = E^φ[(K_{a_n} V)(s_n)]`. -/
theorem integral_causalPolicyLaw_succ_state {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (φ : CausalJammingPolicy) [∀ n, IsMarkovKernel (φ n)] (k₀ n : ℕ)
    (V : ℕ → ℝ) (hV_bdd : ∃ B : ℝ, ∀ k, |V k| ≤ B) :
    ∫ ω, V (ω (n + 1)).1 ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀) =
      ∫ ω, jammingExpOp hp₀ hp₁ hq₀ hq₁ (ω n).2 V (ω n).1
        ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀) := by
  obtain ⟨B, hB⟩ := hV_bdd
  let μ := causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀
  have hprob : IsProbabilityMeasure μ :=
    instIsProbabilityMeasureCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀
  have hmap := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ ↦ ℕ × Bool) (μ₀ := causalInitLaw φ k₀)
    (κ := causalStepKernel hp₀ hp₁ hq₀ hq₁ φ) (a := n)
  have hV_int_pair : Integrable (fun z : (Π _ : Finset.Iic n, ℕ × Bool) × (ℕ × Bool) ↦ V z.2.1)
      (μ.map (Preorder.frestrictLe n) ⊗ₘ causalStepKernel hp₀ hp₁ hq₀ hq₁ φ n) := by
    refine Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) B ?_
    exact Eventually.of_forall fun z ↦ by simpa using hB z.2.1
  have h1 : ∫ ω, V (ω (n + 1)).1 ∂μ =
      ∫ z : (Π _ : Finset.Iic n, ℕ × Bool) × (ℕ × Bool), V z.2.1
        ∂(μ.map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1)))) := by
    rw [integral_map]
    · exact ((Preorder.measurable_frestrictLe n).prodMk
        (measurable_pi_apply (n + 1))).aemeasurable
    · exact Measurable.of_discrete.aestronglyMeasurable
  rw [h1]
  change ∫ z, V z.2.1 ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀).map
      (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) = _
  rw [causalPolicyLaw_def, ← hmap, Measure.integral_compProd (by
    rw [← causalPolicyLaw_def]; exact hV_int_pair)]
  have hinner : ∀ h : Π _ : Finset.Iic n, ℕ × Bool,
      ∫ y : ℕ × Bool, V y.1 ∂(causalStepKernel hp₀ hp₁ hq₀ hq₁ φ n h) =
        jammingExpOp hp₀ hp₁ hq₀ hq₁ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 V
          (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1 := by
    intro h
    rw [causalStepKernel_def]
    have hfst : IsMarkovKernel
        (Kernel.ofFunOfCountable fun h' : Π _ : Finset.Iic n, ℕ × Bool ↦
          jammingKernel hp₀ hp₁ hq₀ hq₁ (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
            (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1) :=
      ⟨fun h' ↦ (instIsMarkovKernelJammingKernel hp₀ hp₁ hq₀ hq₁
        (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2).isProbabilityMeasure _⟩
    have hV_int_k : Integrable (fun y : ℕ × Bool ↦ V y.1)
        ((Kernel.compProd
          (Kernel.ofFunOfCountable fun h' : Π _ : Finset.Iic n, ℕ × Bool ↦
            jammingKernel hp₀ hp₁ hq₀ hq₁ (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
              (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1)
          (Kernel.comap (φ (n + 1)) (fun hs ↦ appendStateHistory n hs.1 hs.2)
            .of_discrete)) h) := by
      refine Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) B ?_
      exact Eventually.of_forall fun y ↦ by simpa using hB y.1
    rw [ProbabilityTheory.integral_compProd hV_int_k]
    have hconst_int : ∀ s' : ℕ,
        ∫ _ : Bool, V s' ∂((φ (n + 1)) (appendStateHistory n h s')) = V s' := fun s' ↦ by
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    simp_rw [Kernel.comap_apply, hconst_int]
    rfl
  simp_rw [hinner]
  rw [← causalPolicyLaw_def, integral_map]
  · simp [Preorder.frestrictLe_apply]
  · exact (Preorder.measurable_frestrictLe n).aemeasurable
  · exact Measurable.of_discrete.aestronglyMeasurable

/-- Expected state at time `0` under `causalPolicyLaw` equals `V k₀`. -/
theorem integral_causalPolicyLaw_zero_state {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (φ : CausalJammingPolicy) [∀ n, IsMarkovKernel (φ n)] (k₀ : ℕ)
    (V : ℕ → ℝ) :
    ∫ ω, V (ω 0).1 ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀) = V k₀ := by
  have hmap0 : (causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀).map (fun ω ↦ ω 0) =
      causalInitLaw φ k₀ := by
    have hev : (fun ω : ℕ → ℕ × Bool ↦ ω 0) =
        (fun w : Π _ : Finset.Iic 0, ℕ × Bool ↦ w ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
          Preorder.frestrictLe 0 := rfl
    have hfrestrict :
        (causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀).map (Preorder.frestrictLe 0) =
          (causalInitLaw φ k₀).map
            (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℕ × Bool)).symm := by
      rw [causalPolicyLaw_def, Kernel.trajMeasure,
        Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    have hcoord : Measurable
        (fun w : Π _ : Finset.Iic 0, ℕ × Bool ↦ w ⟨0, Finset.mem_Iic.mpr le_rfl⟩) :=
      measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0)
    rw [hev, ← Measure.map_map hcoord (Preorder.measurable_frestrictLe 0), hfrestrict,
      Measure.map_map hcoord (MeasurableEquiv.piUnique _).symm.measurable]
    have hcomp_id :
        ((fun w : Π _ : Finset.Iic 0, ℕ × Bool ↦ w ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
          ⇑(MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℕ × Bool)).symm) = id := by
      ext x <;> rfl
    rw [hcomp_id, Measure.map_id]
  have h1 : ∫ ω, V (ω 0).1 ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀) =
      ∫ z : ℕ × Bool, V z.1 ∂(causalInitLaw φ k₀) := by
    rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  rw [h1, causalInitLaw_def]
  have hV_int : Integrable (fun z : ℕ × Bool ↦ V z.1)
      (Measure.dirac k₀ ⊗ₘ (φ 0).comap (fun s (_ : Finset.Iic 0) ↦ s) .of_discrete) := by
    rw [Measure.integrable_compProd_iff Measurable.of_discrete.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x ↦ integrable_const (V x), integrable_dirac eNorm_lt_top⟩
  rw [Measure.integral_compProd hV_int]
  simp_rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  rw [integral_dirac]

/-- Threshold jamming policy `thresholdPolicy n k`: passive (`false`) when `k < n` and active
(`true`) when `n ≤ k` (for `n = ⊤`, passive everywhere). -/
def thresholdPolicy (n : ℕ∞) (k : ℕ) : Bool :=
  decide (n ≤ (k : ℕ∞))

lemma thresholdPolicy_def (n : ℕ∞) :
    thresholdPolicy n = fun k : ℕ ↦ decide (n ≤ (k : ℕ∞)) := by rfl

@[simp, grind =]
lemma thresholdPolicy_apply (n : ℕ∞) (k : ℕ) :
    thresholdPolicy n k = decide (n ≤ (k : ℕ∞)) := by rfl

lemma thresholdPolicy_top (k : ℕ) : thresholdPolicy ⊤ k = false := by
  simp [thresholdPolicy_apply]

lemma thresholdPolicy_coe (n k : ℕ) :
    thresholdPolicy (n : ℕ∞) k = decide (n ≤ k) := by
  simp [thresholdPolicy_apply]

lemma stationaryCausalPolicy_def (π : ℕ → Bool) (n : ℕ) :
    stationaryCausalPolicy π n =
      Kernel.deterministic (fun h ↦ π (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩)) .of_discrete := by
  rfl

/-- Expected joint state-action payoff at time `0` under a stationary deterministic policy `π`. -/
theorem integral_causalPolicyLaw_stationary_zero {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (π : ℕ → Bool) (k₀ : ℕ) (g : ℕ → Bool → ℝ) :
    ∫ ω, g (ω 0).1 (ω 0).2 ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ (stationaryCausalPolicy π) k₀) =
      g k₀ (π k₀) := by
  have hmap0 : (causalPolicyLaw hp₀ hp₁ hq₀ hq₁ (stationaryCausalPolicy π) k₀).map
      (fun ω ↦ ω 0) = causalInitLaw (stationaryCausalPolicy π) k₀ := by
    have hev : (fun ω : ℕ → ℕ × Bool ↦ ω 0) =
        (fun w : Π _ : Finset.Iic 0, ℕ × Bool ↦ w ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
          Preorder.frestrictLe 0 := rfl
    have hfrestrict :
        (causalPolicyLaw hp₀ hp₁ hq₀ hq₁ (stationaryCausalPolicy π) k₀).map
            (Preorder.frestrictLe 0) =
          (causalInitLaw (stationaryCausalPolicy π) k₀).map
            (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℕ × Bool)).symm := by
      rw [causalPolicyLaw_def, Kernel.trajMeasure,
        Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    have hcoord : Measurable
        (fun w : Π _ : Finset.Iic 0, ℕ × Bool ↦ w ⟨0, Finset.mem_Iic.mpr le_rfl⟩) :=
      measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0)
    rw [hev, ← Measure.map_map hcoord (Preorder.measurable_frestrictLe 0), hfrestrict,
      Measure.map_map hcoord (MeasurableEquiv.piUnique _).symm.measurable]
    have hcomp_id :
        ((fun w : Π _ : Finset.Iic 0, ℕ × Bool ↦ w ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
          ⇑(MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℕ × Bool)).symm) = id := by
      ext x <;> rfl
    rw [hcomp_id, Measure.map_id]
  have h1 :
      ∫ ω, g (ω 0).1 (ω 0).2 ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ (stationaryCausalPolicy π) k₀) =
        ∫ z : ℕ × Bool, g z.1 z.2 ∂(causalInitLaw (stationaryCausalPolicy π) k₀) := by
    rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  rw [h1, causalInitLaw_def]
  have hg_int : Integrable (fun z : ℕ × Bool ↦ g z.1 z.2)
      (Measure.dirac k₀ ⊗ₘ
        (stationaryCausalPolicy π 0).comap (fun s (_ : Finset.Iic 0) ↦ s) .of_discrete) := by
    rw [Measure.integrable_compProd_iff Measurable.of_discrete.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x ↦ ?_, integrable_dirac eNorm_lt_top⟩
    rw [Kernel.comap_apply, stationaryCausalPolicy_def, Kernel.deterministic_apply]
    exact integrable_dirac eNorm_lt_top
  rw [Measure.integral_compProd hg_int]
  have hinner : ∀ x : ℕ,
      ∫ b : Bool, g x b ∂(((stationaryCausalPolicy π 0).comap
        (fun s (_ : Finset.Iic 0) ↦ s) .of_discrete) x) = g x (π x) := fun x ↦ by
    rw [Kernel.comap_apply, stationaryCausalPolicy_def, Kernel.deterministic_apply,
      integral_dirac]
  simp_rw [hinner]
  rw [integral_dirac]

/-- One-step trajectory expectation law for joint state-action payoffs under a stationary
deterministic policy `π`. -/
theorem integral_causalPolicyLaw_stationary_succ {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (π : ℕ → Bool) (k₀ n : ℕ) (g : ℕ → Bool → ℝ)
    (hg_bdd : ∃ B : ℝ, ∀ k b, |g k b| ≤ B) :
    ∫ ω, g (ω (n + 1)).1 (ω (n + 1)).2
        ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ (stationaryCausalPolicy π) k₀) =
      ∫ ω, jammingExpOp hp₀ hp₁ hq₀ hq₁ (ω n).2 (fun s' ↦ g s' (π s')) (ω n).1
        ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ (stationaryCausalPolicy π) k₀) := by
  obtain ⟨B, hB⟩ := hg_bdd
  let φ := stationaryCausalPolicy π
  let μ := causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀
  have hprob : IsProbabilityMeasure μ :=
    instIsProbabilityMeasureCausalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀
  have hmap := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ ↦ ℕ × Bool) (μ₀ := causalInitLaw φ k₀)
    (κ := causalStepKernel hp₀ hp₁ hq₀ hq₁ φ) (a := n)
  have hg_int_pair : Integrable (fun z : (Π _ : Finset.Iic n, ℕ × Bool) × (ℕ × Bool) ↦
      g z.2.1 z.2.2) (μ.map (Preorder.frestrictLe n) ⊗ₘ causalStepKernel hp₀ hp₁ hq₀ hq₁ φ n) := by
    refine Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) B ?_
    exact Eventually.of_forall fun z ↦ by simpa using hB z.2.1 z.2.2
  have h1 : ∫ ω, g (ω (n + 1)).1 (ω (n + 1)).2 ∂μ =
      ∫ z : (Π _ : Finset.Iic n, ℕ × Bool) × (ℕ × Bool), g z.2.1 z.2.2
        ∂(μ.map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1)))) := by
    rw [integral_map]
    · exact ((Preorder.measurable_frestrictLe n).prodMk
        (measurable_pi_apply (n + 1))).aemeasurable
    · exact Measurable.of_discrete.aestronglyMeasurable
  rw [h1]
  change ∫ z, g z.2.1 z.2.2 ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ φ k₀).map
      (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) = _
  rw [causalPolicyLaw_def, ← hmap, Measure.integral_compProd (by
    rw [← causalPolicyLaw_def]; exact hg_int_pair)]
  have hinner : ∀ h : Π _ : Finset.Iic n, ℕ × Bool,
      ∫ y : ℕ × Bool, g y.1 y.2 ∂(causalStepKernel hp₀ hp₁ hq₀ hq₁ φ n h) =
        jammingExpOp hp₀ hp₁ hq₀ hq₁ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
          (fun s' ↦ g s' (π s')) (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1 := by
    intro h
    rw [causalStepKernel_def]
    have hfst : IsMarkovKernel
        (Kernel.ofFunOfCountable fun h' : Π _ : Finset.Iic n, ℕ × Bool ↦
          jammingKernel hp₀ hp₁ hq₀ hq₁ (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
            (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1) :=
      ⟨fun h' ↦ (instIsMarkovKernelJammingKernel hp₀ hp₁ hq₀ hq₁
        (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2).isProbabilityMeasure _⟩
    have hg_int_k : Integrable (fun y : ℕ × Bool ↦ g y.1 y.2)
        ((Kernel.compProd
          (Kernel.ofFunOfCountable fun h' : Π _ : Finset.Iic n, ℕ × Bool ↦
            jammingKernel hp₀ hp₁ hq₀ hq₁ (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
              (h' ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1)
          (Kernel.comap (φ (n + 1)) (fun hs ↦ appendStateHistory n hs.1 hs.2)
            .of_discrete)) h) := by
      refine Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) B ?_
      exact Eventually.of_forall fun y ↦ by simpa using hB y.1 y.2
    rw [ProbabilityTheory.integral_compProd hg_int_k]
    have hdet_int : ∀ s' : ℕ,
        ∫ b : Bool, g s' b ∂((φ (n + 1)) (appendStateHistory n h s')) = g s' (π s') := fun s' ↦ by
      change ∫ b : Bool, g s' b ∂(stationaryCausalPolicy π (n + 1)
        (appendStateHistory n h s')) = g s' (π s')
      rw [stationaryCausalPolicy_def, Kernel.deterministic_apply, integral_dirac]
      simp [appendStateHistory]
    simp_rw [Kernel.comap_apply, hdet_int]
    rfl
  simp_rw [hinner]
  rw [← causalPolicyLaw_def, integral_map]
  · simp [Preorder.frestrictLe_apply]
  · exact (Preorder.measurable_frestrictLe n).aemeasurable
  · exact Measurable.of_discrete.aestronglyMeasurable

/-- Time-`t` expected payoff under a stationary deterministic policy `π` equals the `t`-th
iterate of `policyTransitionOp (jammingExpOp ...) π`. -/
theorem integral_causalPolicyLaw_stationary_iter {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hq₀ : 0 < q) (hq₁ : q < 1) (π : ℕ → Bool) (k₀ t : ℕ) (g : ℕ → Bool → ℝ)
    (hg_bdd : ∃ B : ℝ, ∀ k b, |g k b| ≤ B) :
    ∫ ω, g (ω t).1 (ω t).2
        ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ (stationaryCausalPolicy π) k₀) =
      ((policyTransitionOp (jammingExpOp hp₀ hp₁ hq₀ hq₁) π)^[t] (fun k ↦ g k (π k))) k₀ := by
  induction t generalizing g with
  | zero =>
    simp [integral_causalPolicyLaw_stationary_zero]
  | succ t ih =>
    obtain ⟨B, hB⟩ := hg_bdd
    let g' : ℕ → Bool → ℝ := fun k b ↦ jammingExpOp hp₀ hp₁ hq₀ hq₁ b (fun s' ↦ g s' (π s')) k
    have hg'_bdd : ∃ B' : ℝ, ∀ k b, |g' k b| ≤ B' := by
      refine ⟨B, fun k b ↦ ?_⟩
      exact (isMarkovExpectationOp_jammingExpOp hp₀ hp₁ hq₀ hq₁ b).abs_apply_le
        (fun s' ↦ hB s' (π s')) k
    rw [integral_causalPolicyLaw_stationary_succ hp₀ hp₁ hq₀ hq₁ π k₀ t g ⟨B, hB⟩,
      ih g' hg'_bdd, Function.iterate_succ_apply]
    congr 1

/-- Finite-horizon Cesàro average of any bounded trajectory payoff `g (ω t).1 (ω t).2` under
a stationary deterministic policy `π` coincides with the Cesàro average of iterated
`policyTransitionOp`. -/
theorem finiteHorizonCausal_stationary_sum {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) (π : ℕ → Bool) (k₀ T : ℕ) (g : ℕ → Bool → ℝ)
    (hg_bdd : ∃ B : ℝ, ∀ k b, |g k b| ≤ B) :
    (1 / (T : ℝ)) * ∫ ω, (∑ t ∈ Finset.range T, g (ω t).1 (ω t).2)
        ∂(causalPolicyLaw hp₀ hp₁ hq₀ hq₁ (stationaryCausalPolicy π) k₀) =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ((policyTransitionOp (jammingExpOp hp₀ hp₁ hq₀ hq₁) π)^[t] (fun k ↦ g k (π k))) k₀ := by
  obtain ⟨B, hB⟩ := hg_bdd
  have hint_t : ∀ t ∈ Finset.range T, Integrable
      (fun ω : ℕ → ℕ × Bool ↦ g (ω t).1 (ω t).2)
      (causalPolicyLaw hp₀ hp₁ hq₀ hq₁ (stationaryCausalPolicy π) k₀) := fun t _ ↦ by
    refine Integrable.of_bound
      ((Measurable.of_discrete (f := fun z : ℕ × Bool ↦ g z.1 z.2)).comp
        (measurable_pi_apply t)).aestronglyMeasurable B ?_
    exact Eventually.of_forall fun ω ↦ by simpa using hB (ω t).1 (ω t).2
  rw [integral_finset_sum_real (Finset.range T) hint_t]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  exact integral_causalPolicyLaw_stationary_iter hp₀ hp₁ hq₀ hq₁ π k₀ t g ⟨B, hB⟩

/-- Finite-horizon average expected reward of a stationary deterministic policy `π` coincides with
the Cesàro average of iterated `policyTransitionOp`. -/
theorem finiteHorizonCausalAvg_stationary {p q : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hq₁ : q < 1) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 2) (lam : ℝ) (π : ℕ → Bool) (k₀ T : ℕ) :
    finiteHorizonCausalAvg hp₀ hp₁ hq₀ hq₁ r lam (stationaryCausalPolicy π) k₀ T =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ((policyTransitionOp (jammingExpOp hp₀ hp₁ hq₀ hq₁) π)^[t]
          (fun k ↦ singleStepReward r lam k (π k))) k₀ :=
  finiteHorizonCausal_stationary_sum hp₀ hp₁ hq₀ hq₁ π k₀ T (singleStepReward r lam)
    ⟨1 / (2 * r) + |lam|, abs_singleStepReward_le hr₀ hr₁ lam⟩

end ControlledTransitionAndPOMDP

end Papers.arxiv_2409_16794

end
