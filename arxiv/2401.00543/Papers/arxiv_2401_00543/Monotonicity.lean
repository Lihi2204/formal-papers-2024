module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Pelekis, "A binomial random
   multigraph", arXiv:2401.00543 (v1), https://arxiv.org/abs/2401.00543. Original paper copyright
   (c) 2023 Christos Pelekis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00543.RandomHypergraph

import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Monotonicity and Gapped Thresholds in Binomial Random Multigraphs

This module formalizes Sections 4 and 5 (with the corresponding main theorems from Section 1.3) of
Christos Pelekis, *A binomial random multigraph* (`arXiv:2401.00543v1`):

- **Monotonicity** (Section 4): `(HypergraphM.binomialMultigraph p ℋ).real P` (and its `ℝ≥0∞`
  counterpart) is non-decreasing in `p : I` and in `ℋ` (`ℋ₁ ⊆ ℋ₂`) for monotone increasing `P`.
- **Edge-existence threshold** (Section 5): exact formulas `(1 - p) ^ ℋ.card` (`Multigraph.IsEmpty`)
  and `1 - (1 - p) ^ ℋ.card` (`Multigraph.HasEdge`), yielding threshold `1 / (ℋ n).card`.
- **Completeness at `p = 1` & random shadows** (Section 5): for `k ≥ 3` and `k`-uniform `ℋ n` with
  pair degrees `≥ c * n^{k-2}` (or `Θ(n^{k-2})`), `G(n, 1; ℋ n)` is complete a.a.s., so a uniform
  shadow `𝒟 ∈ 𝒮(binom([n], k))` satisfies `HypergraphM.IsCompleteTwoUniform` a.a.s.
- **Gapped thresholds** (Sections 1.3 & 5): non-trivial monotone increasing properties admitting a
  threshold `c` in `G(n, p; binom([n], 2))` (or via
  `SimpleGraph.IsGraphPropertyRisingWeakThreshold` on `G(Fin n, p)`) admit a gapped threshold with
  lower sequence `fun n ↦ 1 / (n : ℝ) ^ k` and upper sequence `c` in `G(n, p; binom([n], k))`.

## Main declarations

- `HypergraphM.binomialMultigraph_mono_prob`, `HypergraphM.binomialMultigraph_real_mono_prob`,
  `HypergraphM.binomialMultigraph_mono_hypergraph`,
  `HypergraphM.binomialMultigraph_real_mono_hypergraph`.
- `HypergraphM.binomialMultigraph_isEmpty`, `HypergraphM.binomialMultigraph_real_isEmpty`,
  `HypergraphM.binomialMultigraph_real_hasEdge`, `hasThreshold_hasEdge`.
- `tendsto_binomialMultigraph_one_isComplete_of_subsetDeg_ge`,
  `tendsto_binomialMultigraph_one_isComplete`.
- `HypergraphM.IsCompleteTwoUniform`, `HypergraphM.isCompleteTwoUniform_iff_completeUniform_subset`,
  `HypergraphM.binomialMultigraph_one_real_isComplete_eq_shadowMeasure`,
  `HypergraphM.subsetDeg_completeUniform_pair`,
  `tendsto_shadowMeasure_completeUniform_isCompleteTwoUniform`.
- `binomialMultigraph_completeUniform_two_real_preimage_toSimpleGraph`,
  `hasThreshold_completeUniform_two_of_isGraphPropertyRisingWeakThreshold`,
  `gapped_threshold_completeUniform`,
  `gapped_threshold_completeUniform_of_simpleGraph`,
  `gapped_threshold_completeUniform_witness`.

## Source correspondence

- `main.tex` (`arXiv:2401.00543v1`):
  - `\label{monot:1}`: `HypergraphM.binomialMultigraph_mono_prob`,
    `HypergraphM.binomialMultigraph_real_mono_prob`.
  - `\label{monot:2}`: `HypergraphM.binomialMultigraph_mono_hypergraph`,
    `HypergraphM.binomialMultigraph_real_mono_hypergraph`.
  - `\label{all_edges}`: `HypergraphM.binomialMultigraph_real_isEmpty`,
    `HypergraphM.binomialMultigraph_real_hasEdge`, `hasThreshold_hasEdge`.
  - `\label{lim_one}`: `tendsto_binomialMultigraph_one_isComplete_of_subsetDeg_ge`,
    `tendsto_binomialMultigraph_one_isComplete`.
  - `\label{randd}`: `HypergraphM.IsCompleteTwoUniform`,
    `tendsto_shadowMeasure_completeUniform_isCompleteTwoUniform`.
  - `\label{gap_threshold}`: `gapped_threshold_completeUniform`,
    `gapped_threshold_completeUniform_of_simpleGraph`,
    `gapped_threshold_completeUniform_witness`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal unitInterval ProbabilityTheory

namespace Papers.arxiv_2401_00543

/-! ### 1. Monotonicity in `p` and `ℋ` (Section 4) -/

namespace HypergraphM

local instance instDiscreteMeasurableSpaceProdMultigraph (n : ℕ) :
    DiscreteMeasurableSpace (Multigraph n × Multigraph n) :=
  MeasurableSingletonClass.toDiscreteMeasurableSpace

private lemma isMonotoneIncreasing_add_right {n : ℕ} {P : Set (Multigraph n)}
    (hP : Multigraph.IsMonotoneIncreasing P) (G₂ : Multigraph n) :
    Multigraph.IsMonotoneIncreasing {G₁ : Multigraph n | G₁ + G₂ ∈ P} := by
  rw [Multigraph.isMonotoneIncreasing_iff] at hP ⊢
  exact fun _ _ hAB hA ↦ hP (fun e ↦ Nat.add_le_add_right (hAB e) (G₂ e)) hA

private lemma multigraphConv_mono_left {n : ℕ} {μ₁ μ₂ : Measure (Multigraph n)}
    (ν : Measure (Multigraph n)) [SFinite μ₁] [SFinite μ₂] [SFinite ν]
    (hμ : ∀ Q : Set (Multigraph n), Multigraph.IsMonotoneIncreasing Q → μ₁ Q ≤ μ₂ Q)
    {P : Set (Multigraph n)} (hP : Multigraph.IsMonotoneIncreasing P) :
    multigraphConv μ₁ ν P ≤ multigraphConv μ₂ ν P := by
  rw [multigraphConv_def, multigraphConv_def,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.prod_apply_symm MeasurableSet.of_discrete,
    Measure.prod_apply_symm MeasurableSet.of_discrete]
  exact lintegral_mono fun G₂ ↦ hμ {G₁ | G₁ + G₂ ∈ P} (isMonotoneIncreasing_add_right hP G₂)

private lemma pairTrialLaw_mono_prob {n : ℕ} {p₁ p₂ : I} (hp : p₁ ≤ p₂) (e : EdgePair n)
    {P : Set (Multigraph n)} (hP : Multigraph.IsMonotoneIncreasing P) :
    pairTrialLaw p₁ e P ≤ pairTrialLaw p₂ e P := by
  rw [pairTrialLaw_def, pairTrialLaw_def]
  simp only [add_apply, smul_apply, smul_eq_mul]
  by_cases hemp : Multigraph.empty n ∈ P
  · have hsing : Multigraph.singleEdge e ∈ P :=
      (Multigraph.isMonotoneIncreasing_iff P).mp hP (fun _ ↦ Nat.zero_le _) hemp
    simp only [Measure.dirac_apply_of_mem hemp, Measure.dirac_apply_of_mem hsing, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr p₁.2.2) p₁.2.1,
      ← ENNReal.ofReal_add (sub_nonneg.mpr p₂.2.2) p₂.2.1, sub_add_cancel, sub_add_cancel]
  · have hdir0 : Measure.dirac (Multigraph.empty n) P = 0 := by
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hemp]
    simp only [hdir0, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hp) zero_le

private lemma hyperedgeTrialLaw_mono_prob {n : ℕ} {p₁ p₂ : I} (hp : p₁ ≤ p₂)
    {H : Finset (Fin n)} (hH : 2 ≤ H.card)
    {P : Set (Multigraph n)} (hP : Multigraph.IsMonotoneIncreasing P) :
    hyperedgeTrialLaw p₁ H P ≤ hyperedgeTrialLaw p₂ H P := by
  rw [hyperedgeTrialLaw_eq_avg_pairTrialLaw p₁ hH, hyperedgeTrialLaw_eq_avg_pairTrialLaw p₂ hH]
  simp only [smul_apply, _root_.sum_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ pairTrialLaw_mono_prob hp e hP)
    zero_le

/-- For any `ℋ : HypergraphM n` and monotone increasing `P`, `binomialMultigraph p ℋ P` is
non-decreasing in `p : I`. -/
theorem binomialMultigraph_mono_prob {n : ℕ} {p₁ p₂ : I} (hp : p₁ ≤ p₂) (ℋ : HypergraphM n)
    {P : Set (Multigraph n)} (hP : Multigraph.IsMonotoneIncreasing P) :
    binomialMultigraph p₁ ℋ P ≤ binomialMultigraph p₂ ℋ P := by
  rcases ℋ with ⟨E, hE⟩
  induction E using Multiset.induction generalizing P with
  | empty =>
    rw [show (⟨0, hE⟩ : HypergraphM n) = empty n from rfl, binomialMultigraph_empty,
      binomialMultigraph_empty]
  | cons H E ih =>
    have hH : 2 ≤ H.card := hE H (Multiset.mem_cons_self _ _)
    have hE' : ∀ H' ∈ E, 2 ≤ H'.card := fun H' hH' ↦ hE H' (Multiset.mem_cons_of_mem hH')
    rw [show (⟨H ::ₘ E, hE⟩ : HypergraphM n) = (⟨E, hE'⟩ : HypergraphM n).cons H hH from rfl,
      binomialMultigraph_cons, binomialMultigraph_cons]
    refine (multigraphConv_mono_left (binomialMultigraph p₁ ⟨E, hE'⟩)
      (fun Q hQ ↦ hyperedgeTrialLaw_mono_prob hp hH hQ) hP).trans ?_
    rw [multigraphConv_comm (hyperedgeTrialLaw p₂ H) (binomialMultigraph p₁ ⟨E, hE'⟩),
      multigraphConv_comm (hyperedgeTrialLaw p₂ H) (binomialMultigraph p₂ ⟨E, hE'⟩)]
    exact multigraphConv_mono_left (hyperedgeTrialLaw p₂ H) (fun Q hQ ↦ @ih Q hQ hE') hP

/-- For any `ℋ : HypergraphM n` and monotone increasing `P`, `(binomialMultigraph p ℋ).real P` is
non-decreasing in `p : I`. -/
theorem binomialMultigraph_real_mono_prob {n : ℕ} {p₁ p₂ : I} (hp : p₁ ≤ p₂) (ℋ : HypergraphM n)
    {P : Set (Multigraph n)} (hP : Multigraph.IsMonotoneIncreasing P) :
    (binomialMultigraph p₁ ℋ).real P ≤ (binomialMultigraph p₂ ℋ).real P :=
  ENNReal.toReal_mono (measure_ne_top _ _) (binomialMultigraph_mono_prob hp ℋ hP)

private lemma le_multigraphConv_of_isMonotoneIncreasing {n : ℕ}
    (μ ν : Measure (Multigraph n)) [IsProbabilityMeasure ν]
    {P : Set (Multigraph n)} (hP : Multigraph.IsMonotoneIncreasing P) :
    μ P ≤ multigraphConv μ ν P := by
  rw [multigraphConv_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hsub : P ×ˢ (Set.univ : Set (Multigraph n)) ⊆
      (fun x : Multigraph n × Multigraph n ↦ x.1 + x.2) ⁻¹' P := by
    rintro ⟨G₁, G₂⟩ ⟨hG₁, -⟩
    exact (Multigraph.isMonotoneIncreasing_iff P).mp hP (fun e ↦ Nat.le_add_right (G₁ e) (G₂ e)) hG₁
  rw [← mul_one (μ P), ← measure_univ (μ := ν), ← Measure.prod_prod]
  exact measure_mono hsub

/-- For `p : I`, `ℋ₁ ⊆ ℋ₂`, and monotone increasing `P`,
`binomialMultigraph p ℋ₁ P ≤ binomialMultigraph p ℋ₂ P`. -/
theorem binomialMultigraph_mono_hypergraph {n : ℕ} (p : I) {ℋ₁ ℋ₂ : HypergraphM n}
    (hℋ : ℋ₁ ⊆ ℋ₂) {P : Set (Multigraph n)} (hP : Multigraph.IsMonotoneIncreasing P) :
    binomialMultigraph p ℋ₁ P ≤ binomialMultigraph p ℋ₂ P := by
  obtain ⟨E, hE⟩ := Multiset.le_iff_exists_add.mp ((subset_iff ℋ₁ ℋ₂).mp hℋ)
  let ℋ' : HypergraphM n :=
    ⟨E, fun H hH ↦ ℋ₂.card_ge_two H (by rw [hE]; exact Multiset.mem_add.mpr (Or.inr hH))⟩
  rw [show ℋ₂ = ℋ₁.add ℋ' from HypergraphM.ext (by simpa [ℋ'] using hE), binomialMultigraph_add]
  exact le_multigraphConv_of_isMonotoneIncreasing _ _ hP

/-- For `p : I`, `ℋ₁ ⊆ ℋ₂`, and monotone increasing `P`,
`(binomialMultigraph p ℋ₁).real P ≤ (binomialMultigraph p ℋ₂).real P`. -/
theorem binomialMultigraph_real_mono_hypergraph {n : ℕ} (p : I) {ℋ₁ ℋ₂ : HypergraphM n}
    (hℋ : ℋ₁ ⊆ ℋ₂) {P : Set (Multigraph n)} (hP : Multigraph.IsMonotoneIncreasing P) :
    (binomialMultigraph p ℋ₁).real P ≤ (binomialMultigraph p ℋ₂).real P :=
  ENNReal.toReal_mono (measure_ne_top _ _) (binomialMultigraph_mono_hypergraph p hℋ hP)

/-! ### 2. Edgeless probability and threshold for edge existence (Section 5) -/

private lemma multigraphConv_isEmpty {n : ℕ} (μ ν : Measure (Multigraph n)) [SFinite ν] :
    multigraphConv μ ν {G | G.IsEmpty} = μ {G | G.IsEmpty} * ν {G | G.IsEmpty} := by
  rw [multigraphConv_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hpre : (fun x : Multigraph n × Multigraph n ↦ x.1 + x.2) ⁻¹' {G | G.IsEmpty} =
      {G | G.IsEmpty} ×ˢ {G | G.IsEmpty} := by
    ext ⟨G₁, G₂⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Multigraph.isEmpty_iff,
      Pi.add_apply, Nat.add_eq_zero_iff, forall_and]
  rw [hpre, Measure.prod_prod]

private lemma hyperedgeTrialLaw_isEmpty {n : ℕ} (p : I) {H : Finset (Fin n)} (hH : 2 ≤ H.card) :
    hyperedgeTrialLaw p H {G | G.IsEmpty} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [hyperedgeTrialLaw_eq_avg_pairTrialLaw p hH]
  simp only [smul_apply, _root_.sum_apply, smul_eq_mul]
  have hterm : ∀ e : EdgePair n, pairTrialLaw p e {G | G.IsEmpty} =
      ENNReal.ofReal (1 - (p : ℝ)) := fun e ↦ by
    rw [pairTrialLaw_def]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hemp : Multigraph.empty n ∈ {G : Multigraph n | G.IsEmpty} := by simp
    have hsing : Multigraph.singleEdge e ∉ {G : Multigraph n | G.IsEmpty} := by
      intro h; have h0 := (Multigraph.isEmpty_iff _).mp h e; simp at h0
    have hdir0 : Measure.dirac (Multigraph.singleEdge e) {G | G.IsEmpty} = 0 := by
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hsing]
    rw [Measure.dirac_apply_of_mem hemp, hdir0, mul_one, mul_zero, add_zero]
  simp_rw [hterm, Finset.sum_const, nsmul_eq_mul]
  have hpos : 0 < (doubletons H).card := by rw [card_doubletons]; exact Nat.choose_pos hH
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hpos.ne')
    (ENNReal.natCast_ne_top _), one_mul]

/-- Exact `ℝ≥0∞` probability that `G ~ G(n, p; ℋ)` is edgeless: `(1 - p) ^ ℋ.card`. -/
theorem binomialMultigraph_isEmpty {n : ℕ} (p : I) (ℋ : HypergraphM n) :
    binomialMultigraph p ℋ {G | Multigraph.IsEmpty G} =
      (ENNReal.ofReal (1 - (p : ℝ))) ^ ℋ.card := by
  rcases ℋ with ⟨E, hE⟩
  induction E using Multiset.induction with
  | empty =>
    rw [show (⟨0, hE⟩ : HypergraphM n) = empty n from rfl, binomialMultigraph_empty, card_empty,
      pow_zero]
    exact Measure.dirac_apply_of_mem (by simp)
  | cons H E ih =>
    have hH : 2 ≤ H.card := hE H (Multiset.mem_cons_self _ _)
    have hE' : ∀ H' ∈ E, 2 ≤ H'.card := fun H' hH' ↦ hE H' (Multiset.mem_cons_of_mem hH')
    rw [show (⟨H ::ₘ E, hE⟩ : HypergraphM n) = (⟨E, hE'⟩ : HypergraphM n).cons H hH from rfl,
      binomialMultigraph_cons, multigraphConv_isEmpty, hyperedgeTrialLaw_isEmpty p hH, ih hE',
      card_cons, pow_succ']

/-- Exact real probability that `G ~ G(n, p; ℋ)` is edgeless: `(1 - p) ^ ℋ.card`. -/
theorem binomialMultigraph_real_isEmpty {n : ℕ} (p : I) (ℋ : HypergraphM n) :
    (binomialMultigraph p ℋ).real {G | Multigraph.IsEmpty G} = (1 - (p : ℝ)) ^ ℋ.card := by
  rw [measureReal_def, binomialMultigraph_isEmpty, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]

/-- Exact real probability that `G ~ G(n, p; ℋ)` has at least one edge: `1 - (1 - p) ^ ℋ.card`. -/
theorem binomialMultigraph_real_hasEdge {n : ℕ} (p : I) (ℋ : HypergraphM n) :
    (binomialMultigraph p ℋ).real {G | Multigraph.HasEdge G} = 1 - (1 - (p : ℝ)) ^ ℋ.card := by
  have hcompl : {G : Multigraph n | Multigraph.HasEdge G} = {G | Multigraph.IsEmpty G}ᶜ := by
    ext G; exact Multigraph.hasEdge_iff_not_isEmpty G
  rw [hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ,
    binomialMultigraph_real_isEmpty]

end HypergraphM

/-- For any sequence of multi-hypergraphs `ℋ : (n : ℕ) → HypergraphM n` with `1 ≤ (ℋ n).card`
eventually, the property `{G | G.HasEdge}` of containing at least one edge has threshold function
`fun n ↦ 1 / ((ℋ n).card : ℝ)` in `G(n, p; ℋ n)`. -/
theorem hasThreshold_hasEdge (ℋ : (n : ℕ) → HypergraphM n)
    (hℋ : ∀ᶠ n in atTop, 1 ≤ (ℋ n).card) :
    HasThreshold ℋ (fun n ↦ {G : Multigraph n | G.HasEdge}) (fun n ↦ 1 / ((ℋ n).card : ℝ)) := by
  rw [hasThreshold_iff]
  intro p hp
  simp_rw [HypergraphM.binomialMultigraph_real_hasEdge]
  refine ⟨fun hsmall ↦ ?_, fun hlarge ↦ ?_⟩
  · have hprod : Tendsto (fun n ↦ (p n : ℝ) * ((ℋ n).card : ℝ)) atTop (𝓝 0) :=
      (ProbabilityTheory.asymptoticallyMuchSmaller_iff.mp hsmall).2.congr fun n ↦ by
        rw [one_div, div_inv_eq_mul]
    refine squeeze_zero
      (fun n ↦ sub_nonneg.mpr <| pow_le_one₀ (sub_nonneg.mpr (p n).2.2)
        (sub_le_self 1 (p n).2.1)) (fun n ↦ ?_) hprod
    have hbern : 1 - ((ℋ n).card : ℝ) * (p n : ℝ) ≤ (1 - (p n : ℝ)) ^ (ℋ n).card := by
      simpa [sub_eq_add_neg] using
        one_add_mul_le_pow (a := -(p n : ℝ)) (by linarith [(p n).2.2]) (ℋ n).card
    linarith
  · have hc_pos : ∀ᶠ n in atTop, 0 < 1 / ((ℋ n).card : ℝ) :=
      hℋ.mono fun n hn ↦ one_div_pos.mpr (by exact_mod_cast hn)
    have hmul : Tendsto (fun n ↦ (p n : ℝ) * ((ℋ n).card : ℝ)) atTop atTop :=
      (hlarge.tendsto_inv_div_atTop hc_pos hp).congr fun n ↦ by rw [one_div, div_inv_eq_mul]
    have hexp_arg : Tendsto (fun n ↦ -(((ℋ n).card : ℝ) * (p n : ℝ))) atTop atBot :=
      tendsto_neg_atBot_iff.mpr (hmul.congr fun _ ↦ mul_comm _ _)
    have hpow : Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ (ℋ n).card) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ pow_nonneg (sub_nonneg.mpr (p n).2.2) _)
        (fun n ↦ (pow_le_pow_left₀ (sub_nonneg.mpr (p n).2.2)
          (Real.one_sub_le_exp_neg _) _).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; ring))
        (Real.tendsto_exp_atBot.comp hexp_arg)
    simpa only [sub_zero] using tendsto_const_nhds (x := (1 : ℝ)).sub hpow

/-! ### 3. Completeness at `p = 1` for `k`-uniform hypergraphs (Section 5) -/

namespace HypergraphM

private lemma multigraphConv_real_apply_eq_zero {n : ℕ} (μ ν : Measure (Multigraph n))
    [SFinite ν] (e : EdgePair n) :
    (multigraphConv μ ν).real {G | G e = 0} = μ.real {G | G e = 0} * ν.real {G | G e = 0} := by
  rw [measureReal_def, measureReal_def, measureReal_def, multigraphConv_def,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hpre : (fun x : Multigraph n × Multigraph n ↦ x.1 + x.2) ⁻¹' {G | G e = 0} =
      {G | G e = 0} ×ˢ {G | G e = 0} := by ext ⟨G₁, G₂⟩; simp [Nat.add_eq_zero_iff]
  rw [hpre, Measure.prod_prod, ENNReal.toReal_mul]

private lemma pairTrialLaw_real_apply_eq_zero {n : ℕ} (p : I) (e' e : EdgePair n) :
    (pairTrialLaw p e').real {G | G e = 0} = if e' = e then 1 - (p : ℝ) else 1 := by
  have hemp : Multigraph.empty n ∈ {G : Multigraph n | G e = 0} := rfl
  rw [measureReal_def, pairTrialLaw_def]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hemp, mul_one]
  by_cases h : e' = e
  · subst h
    have hnot : Multigraph.singleEdge e' ∉ {G : Multigraph n | G e' = 0} := by simp
    have hdir0 : Measure.dirac (Multigraph.singleEdge e') {G | G e' = 0} = 0 := by
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hnot]
    simp [hdir0, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]
  · have hmem : Multigraph.singleEdge e' ∈ {G : Multigraph n | G e = 0} := by simp [Ne.symm h]
    rw [Measure.dirac_apply_of_mem hmem, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr p.2.2) p.2.1, sub_add_cancel, ENNReal.ofReal_one,
      ENNReal.toReal_one]
    simp [h]

private lemma hyperedgeTrialLaw_real_apply_eq_zero {n : ℕ} (p : I) {H : Finset (Fin n)}
    (hH : 2 ≤ H.card) (e : EdgePair n) [Decidable (e.toFinset ⊆ H)] :
    (hyperedgeTrialLaw p H).real {G | G e = 0} =
      if e.toFinset ⊆ H then 1 - (p : ℝ) / (H.card.choose 2 : ℝ) else 1 := by
  classical
  have hpos : 0 < H.card.choose 2 := Nat.choose_pos hH
  have hne : (H.card.choose 2 : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [measureReal_def, hyperedgeTrialLaw_eq_avg_pairTrialLaw p hH, smul_apply, _root_.sum_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, card_doubletons,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  simp_rw [← measureReal_def, pairTrialLaw_real_apply_eq_zero]
  by_cases hsub : e.toFinset ⊆ H
  · have he : e ∈ doubletons H := (mem_doubletons H e).mpr hsub
    rw [← Finset.add_sum_erase _ _ he]
    have herase : ∑ x ∈ (doubletons H).erase e, (if x = e then 1 - (p : ℝ) else 1) =
        ((H.card.choose 2 : ℝ) - 1) := by
      have hcongr : ∑ x ∈ (doubletons H).erase e, (if x = e then 1 - (p : ℝ) else 1) =
          ∑ _ ∈ (doubletons H).erase e, (1 : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem he,
        card_doubletons, Nat.cast_sub hpos, Nat.cast_one]
    simp only [↓reduceIte, herase, hsub]; field_simp; ring
  · have hall : ∑ x ∈ doubletons H, (if x = e then 1 - (p : ℝ) else 1) =
        (H.card.choose 2 : ℝ) := by
      have hcongr : ∑ x ∈ doubletons H, (if x = e then 1 - (p : ℝ) else 1) =
          ∑ _ ∈ doubletons H, (1 : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have hxe : x ≠ e := fun hxeq ↦ hsub ((mem_doubletons H e).mp (hxeq ▸ hx))
          simp [hxe]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, card_doubletons]
    rw [hall, inv_mul_cancel₀ hne]; simp [hsub]

private lemma binomialMultigraph_real_apply_eq_zero_of_isUniform {n k : ℕ} (hk : 2 ≤ k)
    (p : I) {ℋ : HypergraphM n} (hU : ℋ.IsUniform k) (e : EdgePair n) :
    (binomialMultigraph p ℋ).real {G | G e = 0} =
      (1 - (p : ℝ) / (k.choose 2 : ℝ)) ^ (ℋ.subsetDeg e.toFinset) := by
  classical
  rcases ℋ with ⟨E, hE⟩
  induction E using Multiset.induction with
  | empty =>
    rw [show (⟨0, hE⟩ : HypergraphM n) = empty n from rfl, binomialMultigraph_empty, subsetDeg_def,
      empty_edges, Multiset.filter_zero, Multiset.card_zero, pow_zero, measureReal_def,
      Measure.dirac_apply_of_mem rfl, ENNReal.toReal_one]
  | cons H E ih =>
    have hHk : H.card = k := (isUniform_iff _ k).mp hU H (Multiset.mem_cons_self _ _)
    have hH : 2 ≤ H.card := by omega
    have hE' : ∀ H' ∈ E, 2 ≤ H'.card := fun H' hH' ↦ hE H' (Multiset.mem_cons_of_mem hH')
    have hUE : (⟨E, hE'⟩ : HypergraphM n).IsUniform k :=
      (isUniform_iff _ k).mpr fun H' hH' ↦
        (isUniform_iff _ k).mp hU H' (Multiset.mem_cons_of_mem hH')
    have := isProbabilityMeasure_hyperedgeTrialLaw p hH
    rw [show (⟨H ::ₘ E, hE⟩ : HypergraphM n) = (⟨E, hE'⟩ : HypergraphM n).cons H hH from rfl,
      binomialMultigraph_cons, multigraphConv_real_apply_eq_zero,
      hyperedgeTrialLaw_real_apply_eq_zero p hH e, hHk, ih hE' hUE,
      subsetDeg_def, subsetDeg_def, cons_edges, Multiset.filter_cons]
    by_cases hsub : e.toFinset ⊆ H <;> simp [hsub, pow_succ']

end HypergraphM

private lemma tendsto_sq_mul_exp_neg_natCast {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-(α * (n : ℝ)))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (tendsto_const_nhds (x := 27 / α ^ 3).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  have hy : 0 < α * (n : ℝ) := mul_pos hα hn
  have hcube : (α * (n : ℝ) / 3) ^ 3 ≤ Real.exp (α * (n : ℝ)) :=
    (pow_le_pow_left₀ (by positivity) (by linarith : α * (n : ℝ) / 3 ≤ α * (n : ℝ) / 3 + 1) 3).trans
      ((pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 3).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring))
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hcube).trans_eq
    (by field_simp; ring)

/-- For fixed `k ≥ 3` and any sequence `ℋ : (n : ℕ) → HypergraphM n` of `k`-uniform
multi-hypergraphs whose pair degrees satisfy `(ℋ n).subsetDeg e.toFinset ≥ c * n ^ (k - 2)`
eventually for some constant `c > 0`, the probability that `G ~ G(n, 1; ℋ n)` is complete tends
to `1` as `n → ∞`. -/
theorem tendsto_binomialMultigraph_one_isComplete_of_subsetDeg_ge {k : ℕ} (hk : 3 ≤ k)
    (ℋ : (n : ℕ) → HypergraphM n) (hU : ∀ n, (ℋ n).IsUniform k)
    (hdeg : ∃ c > 0, ∀ᶠ n in atTop,
      ∀ e : EdgePair n, c * (n : ℝ) ^ (k - 2) ≤ ((ℋ n).subsetDeg e.toFinset : ℝ)) :
    Tendsto (fun n ↦ (HypergraphM.binomialMultigraph 1 (ℋ n)).real {G | Multigraph.IsComplete G})
      atTop (𝓝 1) := by
  obtain ⟨c, hc, hdeg_ev⟩ := hdeg
  have hk2 : 3 ≤ k.choose 2 := by simpa using Nat.choose_le_choose 2 hk
  let q : ℝ := 1 / (k.choose 2 : ℝ)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_lt_one : q < 1 := by
    dsimp [q]; rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < k.choose 2)
  have hcompl_zero :
      Tendsto (fun n ↦
        (HypergraphM.binomialMultigraph 1 (ℋ n)).real {G | Multigraph.IsComplete G}ᶜ)
        atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_sq_mul_exp_neg_natCast (mul_pos hq_pos hc))
    filter_upwards [eventually_ge_atTop (1 : ℕ), hdeg_ev] with n hn1 hndeg
    have hunion : ({G : Multigraph n | Multigraph.IsComplete G}ᶜ : Set (Multigraph n)) =
        ⋃ e : EdgePair n, {G : Multigraph n | G e = 0} := by
      ext G; simp [Multigraph.isComplete_iff, not_forall]
    rw [hunion]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have hterm_le : ∀ e : EdgePair n,
        (HypergraphM.binomialMultigraph 1 (ℋ n)).real {G | G e = 0} ≤
          Real.exp (-(q * c * (n : ℝ))) := fun e ↦ by
      rw [HypergraphM.binomialMultigraph_real_apply_eq_zero_of_isUniform (by omega) 1 (hU n) e]
      simp only [Set.Icc.coe_one]
      change (1 - q) ^ ((ℋ n).subsetDeg e.toFinset) ≤ Real.exp (-(q * c * (n : ℝ)))
      have hn_pow : (n : ℝ) ≤ (n : ℝ) ^ (k - 2) := by
        simpa using pow_le_pow_right₀ (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) (by omega : 1 ≤ k - 2)
      have hcn : c * (n : ℝ) ≤ ((ℋ n).subsetDeg e.toFinset : ℝ) :=
        (mul_le_mul_of_nonneg_left hn_pow hc.le).trans (hndeg e)
      refine (pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg q) _).trans ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by nlinarith)
    refine (Finset.sum_le_sum fun e _ ↦ hterm_le e).trans ?_
    rw [Finset.sum_const, Finset.card_univ, card_edgePair, nsmul_eq_mul]
    gcongr
    have hnat : n.choose 2 ≤ n ^ 2 := by
      rw [Nat.choose_two_right]; exact (Nat.div_le_self _ 2).trans (by nlinarith [Nat.sub_le n 1])
    exact_mod_cast hnat
  have heq : (fun n ↦ (HypergraphM.binomialMultigraph 1 (ℋ n)).real {G | Multigraph.IsComplete G}) =
      fun n ↦ 1 - (HypergraphM.binomialMultigraph 1 (ℋ n)).real {G | Multigraph.IsComplete G}ᶜ := by
    funext n; rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ, sub_sub_cancel]
  rw [heq]
  simpa only [sub_zero] using tendsto_const_nhds (x := (1 : ℝ)).sub hcompl_zero

/-- For fixed `k ≥ 3` and any sequence `ℋ : (n : ℕ) → HypergraphM n` of `k`-uniform
multi-hypergraphs whose pair degrees have order `Θ(n ^ (k - 2))` uniformly over all
`e : EdgePair n`, the probability that `G ~ G(n, 1; ℋ n)` is complete tends to `1` as `n → ∞`. -/
theorem tendsto_binomialMultigraph_one_isComplete {k : ℕ} (hk : 3 ≤ k)
    (ℋ : (n : ℕ) → HypergraphM n) (hU : ∀ n, (ℋ n).IsUniform k)
    (hdeg : ∃ c > 0, ∃ C > 0, ∀ᶠ n in atTop, ∀ e : EdgePair n,
      c * (n : ℝ) ^ (k - 2) ≤ ((ℋ n).subsetDeg e.toFinset : ℝ) ∧
        ((ℋ n).subsetDeg e.toFinset : ℝ) ≤ C * (n : ℝ) ^ (k - 2)) :
    Tendsto (fun n ↦ (HypergraphM.binomialMultigraph 1 (ℋ n)).real {G | Multigraph.IsComplete G})
      atTop (𝓝 1) := by
  rcases hdeg with ⟨c, hc, hC⟩
  exact tendsto_binomialMultigraph_one_isComplete_of_subsetDeg_ge hk ℋ hU
    ⟨c, hc, hC.choose_spec.2.mono fun n hn e ↦ (hn e).1⟩

/-! ### 4. Complete `2`-uniform shadows (Section 5) -/

namespace HypergraphM

/-- A hypergraph `𝒟 : HypergraphM n` contains every vertex doubleton `e.toFinset` with multiplicity
at least `1` (so a `2`-uniform shadow `𝒟` covers all `binom(n, 2)` edges). -/
def IsCompleteTwoUniform {n : ℕ} (𝒟 : HypergraphM n) : Prop :=
  ∀ e : EdgePair n, 1 ≤ 𝒟.multiplicity e.toFinset

/-- Definitional unfolding of `HypergraphM.IsCompleteTwoUniform`. -/
lemma isCompleteTwoUniform_def {n : ℕ} (𝒟 : HypergraphM n) :
    𝒟.IsCompleteTwoUniform = (∀ e : EdgePair n, 1 ≤ 𝒟.multiplicity e.toFinset) := rfl

@[simp, grind =] lemma isCompleteTwoUniform_iff {n : ℕ} (𝒟 : HypergraphM n) :
    𝒟.IsCompleteTwoUniform ↔ ∀ e : EdgePair n, 1 ≤ 𝒟.multiplicity e.toFinset := Iff.rfl

/-- `𝒟.IsCompleteTwoUniform` holds iff `completeUniform n 2 _ ⊆ 𝒟` (in particular characterizing
complete `2`-uniform hypergraphs via sub-hypergraph containment of `binom([n], 2)`). -/
lemma isCompleteTwoUniform_iff_completeUniform_subset {n : ℕ} (𝒟 : HypergraphM n) :
    𝒟.IsCompleteTwoUniform ↔ completeUniform n 2 (by norm_num) ⊆ 𝒟 := by
  rw [isCompleteTwoUniform_iff, subset_iff, Multiset.le_iff_count]
  constructor
  · intro h H
    by_cases hmem : H ∈ (completeUniform n 2 (by norm_num)).edges
    · have hcard : H.card = 2 := (mem_completeUniform_edges (by norm_num) H).mp hmem
      have hcnt : (completeUniform n 2 (by norm_num)).edges.count H = 1 :=
        Multiset.count_eq_one_of_mem (isSimple_completeUniform n 2 (by norm_num)) hmem
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      rw [hcnt, ← multiplicity_def, ← EdgePair.toFinset_mk' huv]
      exact h (EdgePair.mk' huv)
    · rw [Multiset.count_eq_zero.mpr hmem]; exact Nat.zero_le _
  · intro h e
    have hmem : e.toFinset ∈ (completeUniform n 2 (by norm_num)).edges :=
      (mem_completeUniform_edges (by norm_num) e.toFinset).mpr e.card_toFinset
    have hcnt : (completeUniform n 2 (by norm_num)).edges.count e.toFinset = 1 :=
      Multiset.count_eq_one_of_mem (isSimple_completeUniform n 2 (by norm_num)) hmem
    rw [multiplicity_def, ← hcnt]; exact h e.toFinset

private lemma multiplicity_le_subsetDeg {n : ℕ} (𝒟 : HypergraphM n) (A : Finset (Fin n)) :
    𝒟.multiplicity A ≤ 𝒟.subsetDeg A := by
  rw [multiplicity_def, subsetDeg_def]
  suffices h : ∀ E : Multiset (Finset (Fin n)), E.count A ≤ (E.filter (fun H ↦ A ⊆ H)).card from
    h 𝒟.edges
  intro E
  induction E using Multiset.induction with
  | empty => simp
  | cons H E ih =>
    by_cases hAH : H = A
    · subst hAH; simp [ih]
    · rw [Multiset.count_cons_of_ne (Ne.symm hAH)]
      by_cases hsub : A ⊆ H <;> simp [hsub, ih, Nat.le_succ_of_le]

private lemma subsetDeg_eq_multiplicity_of_isUniform_two {n : ℕ} {𝒟 : HypergraphM n}
    (h𝒟 : 𝒟.IsUniform 2) (e : EdgePair n) :
    𝒟.subsetDeg e.toFinset = 𝒟.multiplicity e.toFinset := by
  rw [subsetDeg_def, multiplicity_def, Multiset.count_eq_card_filter_eq]
  congr 1
  rcases 𝒟 with ⟨E, hE⟩
  rw [isUniform_iff] at h𝒟
  dsimp only at h𝒟 ⊢
  induction E using Multiset.induction with
  | empty => simp
  | cons H E ih =>
    have hH2 : H.card = 2 := h𝒟 H (Multiset.mem_cons_self _ _)
    have hE' : ∀ H' ∈ E, 2 ≤ H'.card := fun H' hH' ↦ hE H' (Multiset.mem_cons_of_mem hH')
    have hE2 : ∀ H' ∈ E, H'.card = 2 := fun H' hH' ↦ h𝒟 H' (Multiset.mem_cons_of_mem hH')
    have hiff : e.toFinset ⊆ H ↔ e.toFinset = H :=
      ⟨fun hsub ↦ Finset.eq_of_subset_of_card_le hsub (by rw [hH2, e.card_toFinset]),
        fun heq ↦ heq ▸ Finset.Subset.rfl⟩
    rw [Multiset.filter_cons, Multiset.filter_cons, ih hE' hE2]
    by_cases h : e.toFinset = H
    · simp [h]
    · have hs : ¬ e.toFinset ⊆ H := fun hc ↦ h (hiff.mp hc); simp [h, hs]

private lemma binomialMultigraph_one_real_isComplete_of_isUniform_two {n : ℕ}
    {𝒟 : HypergraphM n} (h𝒟 : 𝒟.IsUniform 2) [Decidable 𝒟.IsCompleteTwoUniform] :
    (binomialMultigraph 1 𝒟).real {G | Multigraph.IsComplete G} =
      if 𝒟.IsCompleteTwoUniform then 1 else 0 := by
  by_cases hcomp : 𝒟.IsCompleteTwoUniform
  · simp only [hcomp, ↓reduceIte]
    have hzero : (binomialMultigraph 1 𝒟).real {G | Multigraph.IsComplete G}ᶜ = 0 := by
      have hunion : ({G : Multigraph n | Multigraph.IsComplete G}ᶜ : Set (Multigraph n)) =
          ⋃ e : EdgePair n, {G : Multigraph n | G e = 0} := by
        ext G; simp [Multigraph.isComplete_iff, not_forall]
      have hle : (binomialMultigraph 1 𝒟).real {G | Multigraph.IsComplete G}ᶜ ≤
          ∑ e : EdgePair n, (binomialMultigraph 1 𝒟).real {G | G e = 0} := by
        rw [hunion]; exact measureReal_iUnion_fintype_le _
      have hsum0 : ∑ e : EdgePair n, (binomialMultigraph 1 𝒟).real {G | G e = 0} = 0 := by
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [binomialMultigraph_real_apply_eq_zero_of_isUniform le_rfl 1 h𝒟 e]
        have hdeg1 : 1 ≤ 𝒟.subsetDeg e.toFinset :=
          (hcomp e).trans (multiplicity_le_subsetDeg 𝒟 e.toFinset)
        simp [zero_pow (by omega : 𝒟.subsetDeg e.toFinset ≠ 0)]
      exact le_antisymm (hle.trans_eq hsum0) measureReal_nonneg
    rw [← probReal_univ (μ := binomialMultigraph 1 𝒟),
      ← measureReal_add_measureReal_compl (s := {G | Multigraph.IsComplete G})
        MeasurableSet.of_discrete, hzero, add_zero]
  · simp only [hcomp, ↓reduceIte]
    rw [isCompleteTwoUniform_iff, not_forall] at hcomp
    obtain ⟨e, he⟩ := hcomp
    have hd0 : 𝒟.subsetDeg e.toFinset = 0 := by
      rw [subsetDeg_eq_multiplicity_of_isUniform_two h𝒟 e]; omega
    have he0 : (binomialMultigraph 1 𝒟).real {G | G e = 0} = 1 := by
      rw [binomialMultigraph_real_apply_eq_zero_of_isUniform le_rfl 1 h𝒟 e, hd0, pow_zero]
    have hsub : {G : Multigraph n | Multigraph.IsComplete G} ⊆ {G | G e = 0}ᶜ := by
      intro G hG; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      have h1 : 1 ≤ G e := hG e; omega
    have hle : (binomialMultigraph 1 𝒟).real {G | Multigraph.IsComplete G} ≤ 0 :=
      (measureReal_mono hsub).trans_eq <| by
        rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ, he0, sub_self]
    exact le_antisymm hle measureReal_nonneg

private lemma sum_ite_const_eq_card_filter_mul {α : Type*} (M : Multiset α) (p : α → Prop)
    [DecidablePred p] (q : ℝ) :
    (M.map fun x ↦ if p x then q else 0).sum = ((M.filter p).card : ℝ) * q := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a M ih =>
    by_cases ha : p a
    · simp [ha, ih]; ring
    · simp [ha, ih]

/-- For every `ℋ : HypergraphM n`, `Pr(G(n, 1; ℋ) complete)` equals the `shadowMeasure ℋ`
probability of `IsCompleteTwoUniform`. -/
theorem binomialMultigraph_one_real_isComplete_eq_shadowMeasure {n : ℕ} (ℋ : HypergraphM n) :
    (binomialMultigraph 1 ℋ).real {G | Multigraph.IsComplete G} =
      (shadowMeasure ℋ).real {𝒟 | 𝒟.IsCompleteTwoUniform} := by
  classical
  rw [binomialMultigraph_real_apply_shadow_mixture, shadowMeasure_real_apply]
  have hprod : (ℋ.edges.map fun H ↦ (H.card.choose 2 : ℝ)).prod = (ℋ.shadow.card : ℝ) := by
    rw [card_shadow, Nat.cast_multiset_prod, Multiset.map_map]; rfl
  have hmap : (ℋ.shadow.map fun 𝒟 ↦ (binomialMultigraph 1 𝒟).real {G | Multigraph.IsComplete G}) =
      (ℋ.shadow.map fun 𝒟 ↦ if 𝒟 ∈ {𝒟' : HypergraphM n | 𝒟'.IsCompleteTwoUniform} then (1 : ℝ)
        else 0) :=
    Multiset.map_congr rfl fun 𝒟 h𝒟 ↦
      binomialMultigraph_one_real_isComplete_of_isUniform_two (isUniform_of_mem_shadow h𝒟)
  rw [hprod, hmap,
    sum_ite_const_eq_card_filter_mul ℋ.shadow (· ∈ {𝒟 : HypergraphM n | 𝒟.IsCompleteTwoUniform}) 1,
    mul_one, div_eq_inv_mul]

/-- In the complete `k`-uniform hypergraph `completeUniform n k hk` (`2 ≤ k`), every vertex pair
`e : EdgePair n` has degree `(n - 2).choose (k - 2)`. -/
lemma subsetDeg_completeUniform_pair {n k : ℕ} (hk : 2 ≤ k) (e : EdgePair n) :
    (completeUniform n k hk).subsetDeg e.toFinset = (n - 2).choose (k - 2) := by
  classical
  rw [subsetDeg_def, completeUniform_def, ofFinset_edges, ← Finset.filter_val, Finset.card_val]
  let U : Finset (Fin n) := Finset.univ \ e.toFinset
  have hUcard : U.card = n - 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, e.card_toFinset]
  rw [← hUcard, ← Finset.card_powersetCard (k - 2) U]
  refine Finset.card_bij (fun H _ ↦ H \ e.toFinset) ?_ ?_ ?_
  · intro H hH
    rcases Finset.mem_filter.mp hH with ⟨hHpow, hsub⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      (Finset.mem_powersetCard.mp hHpow).2, e.card_toFinset]
  · intro H₁ h₁ H₂ h₂ heq
    rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp h₁).2,
      ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp h₂).2, heq]
  · intro S hS
    rcases Finset.mem_powersetCard.mp hS with ⟨hSU, hScard⟩
    have hdisj : Disjoint e.toFinset S := disjoint_sdiff_self_right.mono_right hSU
    refine ⟨e.toFinset ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩, Finset.union_sdiff_cancel_left hdisj⟩
    rw [Finset.card_union_of_disjoint hdisj, e.card_toFinset, hScard]; omega

end HypergraphM

private lemma descFactorial_le_pow_nat (m r : ℕ) : m.descFactorial r ≤ m ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.descFactorial_succ, pow_succ']; exact Nat.mul_le_mul (Nat.sub_le m r) ih

private lemma pow_le_two_pow_mul_descFactorial {n r : ℕ} (hn : 2 * (r + 2) ≤ n) :
    n ^ r ≤ 2 ^ r * (n - 2).descFactorial r := by
  have hprod_le :
      (∏ _ ∈ Finset.range r, n) ≤ ∏ i ∈ Finset.range r, (2 * (n - 2 - i)) := by
    refine Finset.prod_le_prod fun i hi ↦ ?_
    have hir : i < r := Finset.mem_range.mp hi
    omega
  have hdesc : ∏ i ∈ Finset.range r, (n - 2 - i) = (n - 2).descFactorial r := by
    clear hn hprod_le
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]
  simpa [Finset.prod_const, Finset.card_range, Finset.prod_mul_distrib, hdesc] using hprod_le

private lemma theta_subsetDeg_completeUniform {k : ℕ} (hk : 3 ≤ k) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ n in atTop, ∀ e : EdgePair n,
      c * (n : ℝ) ^ (k - 2) ≤
          ((HypergraphM.completeUniform n k (by omega)).subsetDeg e.toFinset : ℝ) ∧
        ((HypergraphM.completeUniform n k (by omega)).subsetDeg e.toFinset : ℝ) ≤
          C * (n : ℝ) ^ (k - 2) := by
  let r : ℕ := k - 2
  let D : ℝ := ((2 ^ r * r.factorial : ℕ) : ℝ)
  have hDpos : 0 < D := by
    dsimp [D]; exact_mod_cast Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.factorial_pos r)
  refine ⟨1 / D, one_div_pos.mpr hDpos, 1, one_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * k)] with n hn e
  rw [HypergraphM.subsetDeg_completeUniform_pair (by omega) e]
  change 1 / D * (n : ℝ) ^ r ≤ ((n - 2).choose r : ℝ) ∧ ((n - 2).choose r : ℝ) ≤ 1 * (n : ℝ) ^ r
  refine ⟨?_, ?_⟩
  · have hnat : n ^ r ≤ (2 ^ r * r.factorial) * (n - 2).choose r := by
      rw [mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact pow_le_two_pow_mul_descFactorial (by omega)
    have hreal : (n : ℝ) ^ r ≤ D * ((n - 2).choose r : ℝ) := by dsimp [D]; exact_mod_cast hnat
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hDpos]; linarith
  · rw [one_mul]
    have hnat : (n - 2).choose r ≤ n ^ r :=
      (Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)).trans <|
        (Nat.descFactorial_eq_factorial_mul_choose _ _).symm.le.trans <|
          (descFactorial_le_pow_nat (n - 2) r).trans (Nat.pow_le_pow_left (Nat.sub_le n 2) r)
    exact_mod_cast hnat

/-- For every fixed `k ≥ 3`, a `2`-uniform hypergraph `𝒟` chosen uniformly at random from the
shadow `𝒮(binom([n], k))` (`HypergraphM.shadowMeasure (HypergraphM.completeUniform n k _)`)
satisfies `IsCompleteTwoUniform` with probability tending to `1` as `n → ∞`. -/
theorem tendsto_shadowMeasure_completeUniform_isCompleteTwoUniform {k : ℕ} (hk : 3 ≤ k) :
    Tendsto (fun n ↦
      (HypergraphM.shadowMeasure (HypergraphM.completeUniform n k (by omega))).real
        {𝒟 | 𝒟.IsCompleteTwoUniform}) atTop (𝓝 1) := by
  simp_rw [← HypergraphM.binomialMultigraph_one_real_isComplete_eq_shadowMeasure]
  exact tendsto_binomialMultigraph_one_isComplete hk
    (fun n ↦ HypergraphM.completeUniform n k (by omega))
    (fun n ↦ HypergraphM.isUniform_completeUniform n k (by omega))
    (theta_subsetDeg_completeUniform hk)

/-! ### 5. Simple-graph threshold bridge and gapped thresholds -/

local instance instDiscreteMeasurableSpaceSimpleGraphFin' (n : ℕ) :
    DiscreteMeasurableSpace (SimpleGraph (Fin n)) :=
  MeasurableSingletonClass.toDiscreteMeasurableSpace

/-- Lifting an upwards-closed `Θ : Set (SimpleGraph (Fin n))` along `Multigraph.toSimpleGraph`
produces a monotone increasing multigraph property. -/
lemma isMonotoneIncreasing_preimage_toSimpleGraph {n : ℕ} {Θ : Set (SimpleGraph (Fin n))}
    (hΘ : SimpleGraph.IsUpwardsClosed Θ) :
    Multigraph.IsMonotoneIncreasing {G : Multigraph n | G.toSimpleGraph ∈ Θ} := by
  rw [Multigraph.isMonotoneIncreasing_iff]; rw [SimpleGraph.isUpwardsClosed_iff] at hΘ
  exact fun _ _ hle hmem ↦ hΘ (Multigraph.toSimpleGraph_mono hle) hmem

/-- Lifting `Θ` with `⊥ ∉ Θ` and `⊤ ∈ Θ` along `Multigraph.toSimpleGraph` gives `IsNonTrivial`. -/
lemma isNonTrivial_preimage_toSimpleGraph {n : ℕ} {Θ : Set (SimpleGraph (Fin n))}
    (hbot : ⊥ ∉ Θ) (htop : ⊤ ∈ Θ) :
    Multigraph.IsNonTrivial {G : Multigraph n | G.toSimpleGraph ∈ Θ} := by
  rw [Multigraph.isNonTrivial_iff]; simp [hbot, htop]

/-- The probability that `G(n, p; binom([n], 2))` has underlying simple graph in `Θ` equals the
`SimpleGraph.binomialRandom (Fin n) p` probability of `Θ`. -/
theorem binomialMultigraph_completeUniform_two_real_preimage_toSimpleGraph
    (n : ℕ) (p : I) (Θ : Set (SimpleGraph (Fin n))) :
    (HypergraphM.binomialMultigraph p (HypergraphM.completeUniform n 2 (by norm_num))).real
        {G | G.toSimpleGraph ∈ Θ} = (SimpleGraph.binomialRandom (Fin n) p).real Θ := by
  rw [← map_toSimpleGraph_binomialMultigraph_completeUniform_two n p, measureReal_def,
    measureReal_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  rfl

/-- Bridge from `SimpleGraph.IsGraphPropertyRisingWeakThreshold` on
`SimpleGraph.binomialRandom (Fin n) p` to `HasThreshold` in `G(n, p; binom([n], 2))`. -/
theorem hasThreshold_completeUniform_two_of_isGraphPropertyRisingWeakThreshold
    {Θ : (n : ℕ) → Set (SimpleGraph (Fin n))} {c : ℕ → ℝ}
    (hΘ : SimpleGraph.IsGraphPropertyRisingWeakThreshold
      (fun n q ↦ SimpleGraph.binomialRandom (Fin n) (Set.projIcc 0 1 zero_le_one q)) Θ c) :
    HasThreshold (fun n ↦ HypergraphM.completeUniform n 2 (by norm_num))
      (fun n ↦ {G | G.toSimpleGraph ∈ Θ n}) c := by
  rw [SimpleGraph.isGraphPropertyRisingWeakThreshold_iff,
    ProbabilityTheory.isRisingWeakThreshold_iff] at hΘ
  rw [hasThreshold_iff]; intro p hp
  have hp_eq : ∀ n,
      (HypergraphM.binomialMultigraph (p n) (HypergraphM.completeUniform n 2 (by norm_num))).real
          {G | G.toSimpleGraph ∈ Θ n} =
        SimpleGraph.graphPropertyProb
          (fun n q ↦ SimpleGraph.binomialRandom (Fin n) (Set.projIcc 0 1 zero_le_one q)) Θ n
          (p n : ℝ) := fun n ↦ by
    rw [binomialMultigraph_completeUniform_two_real_preimage_toSimpleGraph,
      SimpleGraph.graphPropertyProb_apply, Set.projIcc_of_mem zero_le_one (p n).2]
  simp_rw [hp_eq]; exact hΘ (fun n ↦ (p n : ℝ)) hp

private lemma shadowMeasure_mul_completeUniform_two_le {n : ℕ} (p : I) (ℋ : HypergraphM n)
    {P : Set (Multigraph n)} (hmono : Multigraph.IsMonotoneIncreasing P) :
    (HypergraphM.shadowMeasure ℋ).real {𝒟 | 𝒟.IsCompleteTwoUniform} *
        (HypergraphM.binomialMultigraph p (HypergraphM.completeUniform n 2 (by norm_num))).real P ≤
      (HypergraphM.binomialMultigraph p ℋ).real P := by
  classical
  rw [HypergraphM.binomialMultigraph_real_apply_shadow_mixture p ℋ P,
    HypergraphM.shadowMeasure_real_apply]
  have hprod : (ℋ.edges.map fun H ↦ (H.card.choose 2 : ℝ)).prod = (ℋ.shadow.card : ℝ) := by
    rw [HypergraphM.card_shadow, Nat.cast_multiset_prod, Multiset.map_map]; rfl
  rw [hprod, div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  let q₀ : ℝ :=
    (HypergraphM.binomialMultigraph p (HypergraphM.completeUniform n 2 (by norm_num))).real P
  change ((ℋ.shadow.filter (· ∈ {𝒟 : HypergraphM n | 𝒟.IsCompleteTwoUniform})).card : ℝ) * q₀ ≤ _
  rw [← HypergraphM.sum_ite_const_eq_card_filter_mul ℋ.shadow
    (· ∈ {𝒟 : HypergraphM n | 𝒟.IsCompleteTwoUniform}) q₀]
  suffices hsum : ∀ M : Multiset (HypergraphM n),
      (M.map fun 𝒟 ↦ if 𝒟 ∈ {𝒟' : HypergraphM n | 𝒟'.IsCompleteTwoUniform} then q₀ else 0).sum ≤
        (M.map fun 𝒟 ↦ (HypergraphM.binomialMultigraph p 𝒟).real P).sum from hsum ℋ.shadow
  intro M
  induction M using Multiset.induction with
  | empty => simp
  | cons 𝒟 M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine add_le_add ?_ ih
    by_cases h𝒟 : 𝒟.IsCompleteTwoUniform
    · simp only [Set.mem_ofPred_eq, h𝒟, ↓reduceIte]
      exact HypergraphM.binomialMultigraph_real_mono_hypergraph p
        ((HypergraphM.isCompleteTwoUniform_iff_completeUniform_subset 𝒟).mp h𝒟) hmono
    · simp only [Set.mem_ofPred_eq, h𝒟, ↓reduceIte]; exact measureReal_nonneg

/-- For `k ≥ 3` and non-trivial monotone increasing `P` admitting threshold `c` in
`G(n, p; binom([n], 2))`, `(fun n ↦ 1 / (n : ℝ) ^ k, c)` gives a gapped threshold in
`G(n, p; binom([n], k))`. -/
theorem gapped_threshold_completeUniform {k : ℕ} (hk : 3 ≤ k)
    {P : (n : ℕ) → Set (Multigraph n)} (hnt : ∀ n, 2 ≤ n → Multigraph.IsNonTrivial (P n))
    (hmono : ∀ n, Multigraph.IsMonotoneIncreasing (P n))
    {c : ℕ → ℝ}
    (hc : HasThreshold (fun n ↦ HypergraphM.completeUniform n 2 (by norm_num)) P c) :
    ∀ p : ℕ → I, (∀ᶠ n in atTop, 0 < (p n : ℝ)) →
      (AsymptoticallyMuchSmaller (fun n ↦ (p n : ℝ)) (fun n ↦ 1 / (n : ℝ) ^ k) →
        Tendsto (fun n ↦ (HypergraphM.binomialMultigraph (p n)
          (HypergraphM.completeUniform n k (by omega))).real (P n)) atTop (𝓝 0)) ∧
      (AsymptoticallyMuchLarger (fun n ↦ (p n : ℝ)) c →
        Tendsto (fun n ↦ (HypergraphM.binomialMultigraph (p n)
          (HypergraphM.completeUniform n k (by omega))).real (P n)) atTop (𝓝 1)) := by
  let ℋ : (n : ℕ) → HypergraphM n := fun n ↦ HypergraphM.completeUniform n k (by omega)
  refine fun p hp ↦ ⟨fun hsmall ↦ ?_, fun hlarge ↦ ?_⟩
  · have hcard_ev : ∀ᶠ n in atTop, 1 ≤ (ℋ n).card := by
      filter_upwards [eventually_ge_atTop k] with n hnk
      rw [HypergraphM.card_completeUniform]; exact Nat.choose_pos hnk
    have hsmall_card :
        AsymptoticallyMuchSmaller (fun n ↦ (p n : ℝ)) (fun n ↦ 1 / ((ℋ n).card : ℝ)) := by
      rw [ProbabilityTheory.asymptoticallyMuchSmaller_iff] at hsmall ⊢
      refine ⟨hcard_ev.mono fun n hn ↦
        one_div_ne_zero (by exact_mod_cast (by omega : (ℋ n).card ≠ 0)), ?_⟩
      refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (p n).2.1 (by positivity)) ?_
        hsmall.2
      filter_upwards [hcard_ev] with n _
      rw [one_div, div_inv_eq_mul, one_div, div_inv_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (p n).2.1
      rw [HypergraphM.card_completeUniform]
      have hnat : n.choose k ≤ n ^ k :=
        (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans <|
          (Nat.descFactorial_eq_factorial_mul_choose n k).symm.le.trans
            (descFactorial_le_pow_nat n k)
      exact_mod_cast hnat
    have hedge_zero := ((hasThreshold_iff _ _ _).mp (hasThreshold_hasEdge ℋ hcard_ev) p hp).1
      hsmall_card
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hedge_zero
    filter_upwards [eventually_ge_atTop 2] with n hn2
    refine measureReal_mono fun G hGP ↦ ?_
    rw [Set.mem_ofPred_eq, Multigraph.hasEdge_iff_not_isEmpty, Multigraph.isEmpty_iff_eq_empty]
    rintro rfl; exact ((Multigraph.isNonTrivial_iff _).mp (hnt n hn2)).1 hGP
  · have h1 := tendsto_shadowMeasure_completeUniform_isCompleteTwoUniform hk
    have h2 := ((hasThreshold_iff _ _ _).mp hc p hp).2 hlarge
    have hprod : Tendsto (fun n ↦
        (HypergraphM.shadowMeasure (ℋ n)).real {𝒟 | 𝒟.IsCompleteTwoUniform} *
          (HypergraphM.binomialMultigraph (p n)
            (HypergraphM.completeUniform n 2 (by norm_num))).real (P n)) atTop (𝓝 1) := by
      simpa using h1.mul h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hprod tendsto_const_nhds
      (fun n ↦ shadowMeasure_mul_completeUniform_two_le (p n) (ℋ n) (hmono n))
      (fun _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

/-- Simple-graph specialization of the gapped threshold theorem via
`SimpleGraph.IsGraphPropertyRisingWeakThreshold` on `SimpleGraph.binomialRandom (Fin n) p`. -/
theorem gapped_threshold_completeUniform_of_simpleGraph {k : ℕ} (hk : 3 ≤ k)
    {Θ : (n : ℕ) → Set (SimpleGraph (Fin n))} (hnt : ∀ n, 2 ≤ n → ⊥ ∉ Θ n ∧ ⊤ ∈ Θ n)
    (hmono : ∀ n, SimpleGraph.IsUpwardsClosed (Θ n))
    {c : ℕ → ℝ}
    (hc : SimpleGraph.IsGraphPropertyRisingWeakThreshold
      (fun n q ↦ SimpleGraph.binomialRandom (Fin n) (Set.projIcc 0 1 zero_le_one q)) Θ c) :
    ∀ p : ℕ → I, (∀ᶠ n in atTop, 0 < (p n : ℝ)) →
      (AsymptoticallyMuchSmaller (fun n ↦ (p n : ℝ)) (fun n ↦ 1 / (n : ℝ) ^ k) →
        Tendsto (fun n ↦ (HypergraphM.binomialMultigraph (p n)
          (HypergraphM.completeUniform n k (by omega))).real {G | G.toSimpleGraph ∈ Θ n})
          atTop (𝓝 0)) ∧
      (AsymptoticallyMuchLarger (fun n ↦ (p n : ℝ)) c →
        Tendsto (fun n ↦ (HypergraphM.binomialMultigraph (p n)
          (HypergraphM.completeUniform n k (by omega))).real {G | G.toSimpleGraph ∈ Θ n})
          atTop (𝓝 1)) :=
  gapped_threshold_completeUniform hk
    (fun n hn ↦ isNonTrivial_preimage_toSimpleGraph (hnt n hn).1 (hnt n hn).2)
    (fun n ↦ isMonotoneIncreasing_preimage_toSimpleGraph (hmono n))
    (hasThreshold_completeUniform_two_of_isGraphPropertyRisingWeakThreshold hc)

/-- Unconditional non-vacuity witness for `gapped_threshold_completeUniform_of_simpleGraph` on
`k = 3`, `Θ n = {G : SimpleGraph (Fin n) | G ≠ ⊥}`, and threshold `c n = ((n : ℝ) ^ 2)⁻¹`,
with explicit subcritical sequence `p₀ n = 1 / (n + 2) ^ 4 ≪ 1 / n ^ 3` and supercritical
sequence `p₁ n = 1 / (n + 2) ≫ 1 / n ^ 2`. -/
theorem gapped_threshold_completeUniform_witness :
    let Θ : (n : ℕ) → Set (SimpleGraph (Fin n)) := fun n ↦ {G | G ≠ ⊥}
    let p₀ : ℕ → I := fun n ↦ Set.projIcc 0 1 zero_le_one (1 / ((n : ℝ) + 2) ^ 4)
    let p₁ : ℕ → I := fun n ↦ Set.projIcc 0 1 zero_le_one (1 / ((n : ℝ) + 2))
    (∀ n, 2 ≤ n → ⊥ ∉ Θ n ∧ ⊤ ∈ Θ n) ∧
    (∀ n, SimpleGraph.IsUpwardsClosed (Θ n)) ∧
    SimpleGraph.IsGraphPropertyRisingWeakThreshold
      (fun n q ↦ SimpleGraph.binomialRandom (Fin n) (Set.projIcc 0 1 zero_le_one q))
      Θ (fun n ↦ ((n : ℝ) ^ 2)⁻¹) ∧
    (∀ n, 0 < (p₀ n : ℝ)) ∧
    AsymptoticallyMuchSmaller (fun n ↦ (p₀ n : ℝ)) (fun n ↦ 1 / (n : ℝ) ^ 3) ∧
    Tendsto (fun n ↦ (HypergraphM.binomialMultigraph (p₀ n)
      (HypergraphM.completeUniform n 3 (by norm_num))).real {G | G.toSimpleGraph ∈ Θ n})
      atTop (𝓝 0) ∧
    (∀ n, 0 < (p₁ n : ℝ)) ∧
    AsymptoticallyMuchLarger (fun n ↦ (p₁ n : ℝ)) (fun n ↦ ((n : ℝ) ^ 2)⁻¹) ∧
    Tendsto (fun n ↦ (HypergraphM.binomialMultigraph (p₁ n)
      (HypergraphM.completeUniform n 3 (by norm_num))).real {G | G.toSimpleGraph ∈ Θ n})
      atTop (𝓝 1) := by
  intro Θ p₀ p₁
  have hnt : ∀ n, 2 ≤ n → ⊥ ∉ Θ n ∧ ⊤ ∈ Θ n := by
    intro n hn
    refine ⟨by simp [Θ], fun hbot ↦ ?_⟩
    have hadj :=
      congrArg (fun G : SimpleGraph (Fin n) ↦ G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) hbot
    simp [Fin.ext_iff] at hadj
  have hmono : ∀ n, SimpleGraph.IsUpwardsClosed (Θ n) := fun _ ↦ SimpleGraph.isUpwardsClosed_ne_bot
  have hc : SimpleGraph.IsGraphPropertyRisingWeakThreshold
      (fun n q ↦ SimpleGraph.binomialRandom (Fin n) (Set.projIcc 0 1 zero_le_one q))
      Θ (fun n ↦ ((n : ℝ) ^ 2)⁻¹) :=
    SimpleGraph.isGraphPropertyRisingWeakThreshold_ne_bot_binomialRandom
  have hgap := gapped_threshold_completeUniform_of_simpleGraph (le_rfl : 3 ≤ 3) hnt hmono hc
  have hp₀_eq : ∀ n, (p₀ n : ℝ) = 1 / ((n : ℝ) + 2) ^ 4 := fun n ↦
    congrArg Subtype.val <| Set.projIcc_of_mem zero_le_one
      ⟨by positivity, (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))⟩
  have hp₁_eq : ∀ n, (p₁ n : ℝ) = 1 / ((n : ℝ) + 2) := fun n ↦
    congrArg Subtype.val <| Set.projIcc_of_mem zero_le_one
      ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hp₀_pos : ∀ n, 0 < (p₀ n : ℝ) := fun n ↦ by rw [hp₀_eq]; positivity
  have hp₁_pos : ∀ n, 0 < (p₁ n : ℝ) := fun n ↦ by rw [hp₁_eq]; positivity
  have hp₀_small :
      AsymptoticallyMuchSmaller (fun n ↦ (p₀ n : ℝ)) (fun n ↦ 1 / (n : ℝ) ^ 3) := by
    rw [ProbabilityTheory.asymptoticallyMuchSmaller_iff]
    refine ⟨(eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ ?_, ?_⟩
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    · refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (p₀ n).2.1 (by positivity))
        ?_ tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [hp₀_eq, one_div, one_div, div_inv_eq_mul, inv_mul_eq_div,
        div_le_div_iff₀ (by positivity) hn0]
      calc (n : ℝ) ^ 3 * (n : ℝ) = (n : ℝ) ^ 4 := by ring
        _ ≤ ((n : ℝ) + 2) ^ 4 := pow_le_pow_left₀ hn0.le (by linarith) 4
        _ = 1 * ((n : ℝ) + 2) ^ 4 := (one_mul _).symm
  have hp₁_large :
      AsymptoticallyMuchLarger (fun n ↦ (p₁ n : ℝ)) (fun n ↦ ((n : ℝ) ^ 2)⁻¹) := by
    rw [ProbabilityTheory.asymptoticallyMuchLarger_iff]
    refine ⟨Eventually.of_forall fun n ↦ (hp₁_pos n).ne', ?_⟩
    have hlim : Tendsto (fun n : ℕ ↦ (3 : ℝ) * (1 / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (by positivity) (p₁ n).2.1)
      ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    rw [hp₁_eq, one_div, div_inv_eq_mul, inv_mul_eq_div, mul_one_div,
      div_le_div_iff₀ (by positivity) hn0]
    nlinarith
  exact ⟨hnt, hmono, hc, hp₀_pos, hp₀_small,
    (hgap p₀ (Eventually.of_forall hp₀_pos)).1 hp₀_small,
    hp₁_pos, hp₁_large,
    (hgap p₁ (Eventually.of_forall hp₁_pos)).2 hp₁_large⟩

end Papers.arxiv_2401_00543
