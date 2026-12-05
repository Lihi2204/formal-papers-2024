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

public import Papers.arxiv_2401_00543.Degree
public import Papers.arxiv_2401_00543.Monotonicity

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Isolated-Vertex and Connectivity Thresholds in `G(n, p; binom([n], 3))`

Formalizes Section 6.2 and Theorem `\label{thm:connected}` (Section 1.3) of Christos Pelekis,
*A binomial random multigraph* (`arXiv:2401.00543v1`) under standard Lean axioms:
- Single-vertex and pairwise isolation probabilities (`\label{cor:1}`, `main.tex:896-901`);
- Isolated-vertex threshold `Real.log n / n ^ 2` (`\label{thm:isolated}`, `main.tex:870-923`);
- Connectivity threshold `Real.log n / n ^ 2`
  (`\label{thm:connected}`, `main.tex:346-348, 927-970`).

## Main declarations

- `binomialMultigraph_real_isIsolated_completeUniform_three`,
  `binomialMultigraph_real_isIsolated_pair_completeUniform_three`,
  `binomialMultigraph_real_isIsolated_pair_completeUniform_three_le`.
- `tendsto_binomialMultigraph_completeUniform_three_hasNoIsolated_one`,
  `tendsto_binomialMultigraph_completeUniform_three_hasNoIsolated_zero`,
  `hasThreshold_hasNoIsolated_completeUniform_three`.
- `Multigraph.IsConnected.hasNoIsolated`,
  `tendsto_binomialMultigraph_completeUniform_three_isConnected_zero`,
  `tendsto_binomialMultigraph_completeUniform_three_isConnected_one`,
  `hasThreshold_isConnected_completeUniform_three`.

## Source correspondence

- `main.tex` (`arXiv:2401.00543v1`):
  - Single-vertex and pairwise isolation (`main.tex:877-901`):
    `binomialMultigraph_real_isIsolated_completeUniform_three`,
    `binomialMultigraph_real_isIsolated_pair_completeUniform_three`,
    `binomialMultigraph_real_isIsolated_pair_completeUniform_three_le`.
  - `\label{thm:isolated}` (Theorem 6.1, `main.tex:870-923`):
    `tendsto_binomialMultigraph_completeUniform_three_hasNoIsolated_one`,
    `tendsto_binomialMultigraph_completeUniform_three_hasNoIsolated_zero`,
    `hasThreshold_hasNoIsolated_completeUniform_three`.
  - `\label{thm:connected}` (Theorem 1.5, `main.tex:346-348, 927-970`):
    `tendsto_binomialMultigraph_completeUniform_three_isConnected_zero`,
    `tendsto_binomialMultigraph_completeUniform_three_isConnected_one`,
    `hasThreshold_isConnected_completeUniform_three`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal unitInterval ProbabilityTheory

namespace Papers.arxiv_2401_00543

/-! ### 1. Multiplicative multigraph events and isolation probabilities -/

private lemma multigraphConv_real_of_add_iff {n : ℕ} (μ ν : Measure (Multigraph n)) [SFinite ν]
    {S : Set (Multigraph n)} (hadd : ∀ G₁ G₂ : Multigraph n, G₁ + G₂ ∈ S ↔ G₁ ∈ S ∧ G₂ ∈ S) :
    (HypergraphM.multigraphConv μ ν).real S = μ.real S * ν.real S := by
  rw [measureReal_def, measureReal_def, measureReal_def, HypergraphM.multigraphConv_def,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    show (fun x : Multigraph n × Multigraph n ↦ x.1 + x.2) ⁻¹' S = S ×ˢ S from by
      ext ⟨G₁, G₂⟩; exact hadd G₁ G₂,
    Measure.prod_prod, ENNReal.toReal_mul]

private lemma binomialMultigraph_real_of_add_iff {n : ℕ} (p : I) (ℋ : HypergraphM n)
    {S : Set (Multigraph n)} (h0 : Multigraph.empty n ∈ S)
    (hadd : ∀ G₁ G₂ : Multigraph n, G₁ + G₂ ∈ S ↔ G₁ ∈ S ∧ G₂ ∈ S) :
    (HypergraphM.binomialMultigraph p ℋ).real S =
      (ℋ.edges.map fun H ↦ (HypergraphM.hyperedgeTrialLaw p H).real S).prod := by
  rcases ℋ with ⟨E, hE⟩
  induction E using Multiset.induction with
  | empty =>
    rw [show (⟨0, hE⟩ : HypergraphM n) = HypergraphM.empty n from rfl,
      HypergraphM.binomialMultigraph_empty, measureReal_def, Measure.dirac_apply_of_mem h0,
      ENNReal.toReal_one]; simp
  | cons H E ih =>
    have hH : 2 ≤ H.card := hE H (Multiset.mem_cons_self _ _)
    have hE' : ∀ H' ∈ E, 2 ≤ H'.card := fun H' hH' ↦ hE H' (Multiset.mem_cons_of_mem hH')
    have := HypergraphM.isProbabilityMeasure_hyperedgeTrialLaw p hH
    rw [show (⟨H ::ₘ E, hE⟩ : HypergraphM n) = (⟨E, hE'⟩ : HypergraphM n).cons H hH from rfl,
      HypergraphM.binomialMultigraph_cons, multigraphConv_real_of_add_iff _ _ hadd, ih hE']; simp

private lemma hyperedgeTrialLaw_real_of_empty_mem {n : ℕ} (p : I) {H : Finset (Fin n)}
    (hH : 2 ≤ H.card) {S : Set (Multigraph n)} (h0 : Multigraph.empty n ∈ S)
    [DecidablePred (fun e : EdgePair n ↦ Multigraph.singleEdge e ∈ S)] :
    (HypergraphM.hyperedgeTrialLaw p H).real S =
      1 - (p : ℝ) +
        (p : ℝ) * (((HypergraphM.doubletons H).filter
          (fun e ↦ Multigraph.singleEdge e ∈ S)).card : ℝ) / (H.card.choose 2 : ℝ) := by
  have hne : (H.card.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hH).ne'
  rw [measureReal_def, HypergraphM.hyperedgeTrialLaw_eq_avg_pairTrialLaw p hH, smul_apply,
    _root_.sum_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    HypergraphM.card_doubletons, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  have hpair (e : EdgePair n) :
      (HypergraphM.pairTrialLaw p e).real S =
        if Multigraph.singleEdge e ∈ S then 1 else 1 - (p : ℝ) := by
    rw [measureReal_def, HypergraphM.pairTrialLaw_def]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem h0, mul_one]
    by_cases he : Multigraph.singleEdge e ∈ S
    · rw [Measure.dirac_apply_of_mem he, mul_one,
        ← ENNReal.ofReal_add (sub_nonneg.mpr p.2.2) p.2.1,
        sub_add_cancel, ENNReal.ofReal_one, ENNReal.toReal_one]; simp [he]
    · simp [Measure.dirac_apply' _ MeasurableSet.of_discrete,
        ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2), he]
  simp_rw [← measureReal_def, hpair]
  rw [← Finset.sum_filter_add_sum_filter_not (HypergraphM.doubletons H)
    (fun e ↦ Multigraph.singleEdge e ∈ S)]
  let D1 := (HypergraphM.doubletons H).filter (fun e ↦ Multigraph.singleEdge e ∈ S)
  let D0 := (HypergraphM.doubletons H).filter (fun e ↦ Multigraph.singleEdge e ∉ S)
  have hreal : (D1.card : ℝ) + (D0.card : ℝ) = (H.card.choose 2 : ℝ) := by
    exact_mod_cast (show D1.card + D0.card = H.card.choose 2 by
      rw [← HypergraphM.card_doubletons H]; exact Finset.card_filter_add_card_filter_not _)
  have h1 : ∑ e ∈ D1, (if Multigraph.singleEdge e ∈ S then (1 : ℝ) else 1 - (p : ℝ)) =
      (D1.card : ℝ) := by
    rw [Finset.sum_eq_card_nsmul (b := (1 : ℝ)) fun e he ↦ by simp [(Finset.mem_filter.mp he).2],
      nsmul_eq_mul, mul_one]
  have h2 : ∑ e ∈ D0, (if Multigraph.singleEdge e ∈ S then (1 : ℝ) else 1 - (p : ℝ)) =
      ((H.card.choose 2 : ℝ) - (D1.card : ℝ)) * (1 - (p : ℝ)) := by
    rw [Finset.sum_eq_card_nsmul (b := 1 - (p : ℝ))
        fun e he ↦ by simp [(Finset.mem_filter.mp he).2], nsmul_eq_mul,
      show (D0.card : ℝ) = (H.card.choose 2 : ℝ) - (D1.card : ℝ) by linarith]
  change _ * (∑ e ∈ D1, _ + ∑ e ∈ D0, _) = _
  rw [h1, h2]; field_simp; ring

/-- Single-vertex isolation probability in `G(n, p; binom([n], 3))`: the probability that a
fixed vertex `v : Fin n` is isolated equals `(1 - 2 * p / 3) ^ (n - 1).choose 2`. -/
theorem binomialMultigraph_real_isIsolated_completeUniform_three (n : ℕ) (p : I) (v : Fin n) :
    (HypergraphM.binomialMultigraph p (HypergraphM.completeUniform n 3 (by norm_num))).real
      {G | G.IsIsolated v} = (1 - 2 * (p : ℝ) / 3) ^ ((n - 1).choose 2) := by
  rw [binomialMultigraph_real_isIsolated (by norm_num) p
      (HypergraphM.isUniform_completeUniform n 3 (by norm_num)) v,
    HypergraphM.vertexDeg_completeUniform (by norm_num) v]
  norm_num

private lemma hyperedgeTrialLaw_real_isIsolated_pair {n : ℕ} (p : I) {i j : Fin n} (hij : i ≠ j)
    {H : Finset (Fin n)} (hH : H.card = 3) :
    (HypergraphM.hyperedgeTrialLaw p H).real {G | G.IsIsolated i ∧ G.IsIsolated j} =
      if i ∈ H then if j ∈ H then 1 - (p : ℝ) else 1 - 2 * (p : ℝ) / 3
      else if j ∈ H then 1 - 2 * (p : ℝ) / 3 else 1 := by
  classical
  rw [hyperedgeTrialLaw_real_of_empty_mem p (by omega) (by simp), hH]
  have hfil : (HypergraphM.doubletons H).filter
      (fun e ↦ Multigraph.singleEdge e ∈ {G : Multigraph n | G.IsIsolated i ∧ G.IsIsolated j}) =
      HypergraphM.doubletons ((H.erase i).erase j) := by
    ext e
    simp only [Finset.mem_filter, HypergraphM.mem_doubletons, Set.mem_ofPred_eq,
      Multigraph.isIsolated_iff, Multigraph.degree_singleEdge]
    constructor
    · rintro ⟨heH, h1, h2⟩ x hx
      have hi : i ∉ e.1 := by by_contra hc; simp [hc] at h1
      have hj : j ∉ e.1 := by by_contra hc; simp [hc] at h2
      refine Finset.mem_erase.mpr ⟨fun hxj ↦ hj (hxj ▸ (EdgePair.mem_toFinset e x).mp hx),
        Finset.mem_erase.mpr ⟨fun hxi ↦ hi (hxi ▸ (EdgePair.mem_toFinset e x).mp hx), heH hx⟩⟩
    · intro he
      refine ⟨fun x hx ↦ Finset.erase_subset _ _ (Finset.erase_subset _ _ (he hx)), ?_, ?_⟩
      · have hi : i ∉ e.1 := fun hc ↦ Finset.notMem_erase i H
          (Finset.erase_subset j _ (he ((EdgePair.mem_toFinset e i).mpr hc)))
        simp [hi]
      · have hj : j ∉ e.1 := fun hc ↦
          Finset.notMem_erase j (H.erase i) (he ((EdgePair.mem_toFinset e j).mpr hc))
        simp [hj]
  rw [hfil, HypergraphM.card_doubletons]
  by_cases hi : i ∈ H <;> by_cases hj : j ∈ H
  · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
      Finset.card_erase_of_mem hi, hH]; simp [hi, hj]
  · rw [Finset.erase_eq_of_notMem (fun hc ↦ hj (Finset.erase_subset _ _ hc)),
      Finset.card_erase_of_mem hi, hH]; simp only [hi, hj, ↓reduceIte]; norm_num; ring
  · rw [Finset.erase_eq_of_notMem hi, Finset.card_erase_of_mem hj, hH]
    simp only [hi, hj, ↓reduceIte]; norm_num; ring
  · rw [Finset.erase_eq_of_notMem hi, Finset.erase_eq_of_notMem hj, hH]
    simp only [hi, hj, ↓reduceIte]; norm_num

private lemma card_powersetCard_three_filter_mem_notMem {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun H ↦ i ∈ H ∧ j ∉ H)).card =
      (n - 2).choose 2 := by
  classical
  let U : Finset (Fin n) := Finset.univ \ {i, j}
  have hUcard : U.card = n - 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hij]
  rw [← hUcard, ← Finset.card_powersetCard 2 U]
  refine Finset.card_bij (fun H _ ↦ H.erase i) ?_ ?_ ?_
  · intro H hH
    rcases Finset.mem_filter.mp hH with ⟨hHp, hiH, hjH⟩
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hm ↦ (Finset.mem_insert.mp hm).elim (fun hxi ↦ Finset.notMem_erase i H (hxi ▸ hx))
        (fun hxj ↦ hjH ((Finset.mem_singleton.mp hxj) ▸ Finset.erase_subset _ _ hx))⟩,
      by rw [Finset.card_erase_of_mem hiH, (Finset.mem_powersetCard.mp hHp).2]⟩
  · intro H₁ h₁ H₂ h₂ heq
    rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2.1,
      ← Finset.insert_erase (Finset.mem_filter.mp h₂).2.1, heq]
  · intro S hS
    rcases Finset.mem_powersetCard.mp hS with ⟨hSU, hSc⟩
    have hiS : i ∉ S := fun hc ↦ (Finset.mem_sdiff.mp (hSU hc)).2 (Finset.mem_insert_self i _)
    have hjS : j ∉ S := fun hc ↦
      (Finset.mem_sdiff.mp (hSU hc)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    exact ⟨insert i S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hiS, hSc]⟩,
      Finset.mem_insert_self _ _, fun hc ↦ (Finset.mem_insert.mp hc).elim
        (fun hji ↦ hij hji.symm) hjS⟩, Finset.erase_insert hiS⟩

private lemma card_powersetCard_three_filter_mem_mem {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun H ↦ i ∈ H ∧ j ∈ H)).card =
      n - 2 := by
  classical
  let U : Finset (Fin n) := Finset.univ \ {i, j}
  have hUcard : U.card = n - 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hij]
  rw [← hUcard, ← Nat.choose_one_right U.card, ← Finset.card_powersetCard 1 U]
  refine Finset.card_bij (fun H _ ↦ (H.erase i).erase j) ?_ ?_ ?_
  · intro H hH
    rcases Finset.mem_filter.mp hH with ⟨hHp, hiH, hjH⟩
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hm ↦ (Finset.mem_insert.mp hm).elim
        (fun hxi ↦ Finset.notMem_erase i H (hxi ▸ Finset.erase_subset j (H.erase i) hx))
        (fun hxj ↦ Finset.notMem_erase j _ ((Finset.mem_singleton.mp hxj) ▸ hx))⟩, by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hjH⟩),
        Finset.card_erase_of_mem hiH, (Finset.mem_powersetCard.mp hHp).2]⟩
  · intro H₁ h₁ H₂ h₂ heq
    have h₁' := (Finset.mem_filter.mp h₁).2; have h₂' := (Finset.mem_filter.mp h₂).2
    rw [← Finset.insert_erase h₁'.1,
      ← Finset.insert_erase (Finset.mem_erase.mpr ⟨hij.symm, h₁'.2⟩), heq,
      Finset.insert_erase (Finset.mem_erase.mpr ⟨hij.symm, h₂'.2⟩), Finset.insert_erase h₂'.1]
  · intro S hS
    rcases Finset.mem_powersetCard.mp hS with ⟨hSU, hSc⟩
    have hiS : i ∉ S := fun hc ↦ (Finset.mem_sdiff.mp (hSU hc)).2 (Finset.mem_insert_self i _)
    have hjS : j ∉ S := fun hc ↦
      (Finset.mem_sdiff.mp (hSU hc)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    have hi' : i ∉ insert j S := fun hc ↦ (Finset.mem_insert.mp hc).elim hij hiS
    exact ⟨insert i (insert j S), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hjS, hSc]⟩,
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩,
      by rw [Finset.erase_insert hi', Finset.erase_insert hjS]⟩

/-- Pairwise isolation probability in `G(n, p; binom([n], 3))`: for distinct vertices `i ≠ j`,
`Pr(i and j are both isolated) = (1 - 2p / 3) ^ (2 * binom(n - 2, 2)) * (1 - p) ^ (n - 2)`. -/
theorem binomialMultigraph_real_isIsolated_pair_completeUniform_three (n : ℕ) (p : I)
    {i j : Fin n} (hij : i ≠ j) :
    (HypergraphM.binomialMultigraph p (HypergraphM.completeUniform n 3 (by norm_num))).real
      {G | G.IsIsolated i ∧ G.IsIsolated j} =
      (1 - 2 * (p : ℝ) / 3) ^ (2 * (n - 2).choose 2) * (1 - (p : ℝ)) ^ (n - 2) := by
  classical
  have hadd : ∀ G₁ G₂ : Multigraph n,
      G₁ + G₂ ∈ {G : Multigraph n | G.IsIsolated i ∧ G.IsIsolated j} ↔
        G₁ ∈ {G : Multigraph n | G.IsIsolated i ∧ G.IsIsolated j} ∧
        G₂ ∈ {G : Multigraph n | G.IsIsolated i ∧ G.IsIsolated j} := fun G₁ G₂ ↦ by
    simp only [Set.mem_ofPred_eq, Multigraph.isIsolated_iff, Multigraph.degree_add,
      Nat.add_eq_zero_iff]; tauto
  rw [binomialMultigraph_real_of_add_iff p _ (by simp) hadd, HypergraphM.completeUniform_def,
    HypergraphM.ofFinset_edges]
  let P3 := (Finset.univ : Finset (Fin n)).powersetCard 3
  let f : Finset (Fin n) → ℝ := fun H ↦
    if i ∈ H then if j ∈ H then 1 - (p : ℝ) else 1 - 2 * (p : ℝ) / 3
    else if j ∈ H then 1 - 2 * (p : ℝ) / 3 else 1
  change (P3.val.map fun H ↦ (HypergraphM.hyperedgeTrialLaw p H).real
    {G | G.IsIsolated i ∧ G.IsIsolated j}).prod = _
  rw [← Finset.prod_eq_multiset_prod, Finset.prod_congr rfl fun H hH ↦
      hyperedgeTrialLaw_real_isIsolated_pair p hij (Finset.mem_powersetCard.mp hH).2,
    ← Finset.prod_filter_mul_prod_filter_not P3 (fun H ↦ i ∈ H)]
  change (∏ H ∈ P3.filter (fun H ↦ i ∈ H), f H) *
      (∏ H ∈ P3.filter (fun H ↦ i ∉ H), f H) = _
  have hp_c : ∀ (s : Finset (Finset (Fin n))) (c : ℝ),
      (∀ H ∈ s, f H = c) → ∏ H ∈ s, f H = c ^ s.card :=
    fun s c hc ↦ (Finset.prod_congr rfl hc).trans (Finset.prod_const c)
  have h1 : ∏ H ∈ P3.filter (fun H ↦ i ∈ H), f H =
      (1 - (p : ℝ)) ^ (n - 2) * (1 - 2 * (p : ℝ) / 3) ^ ((n - 2).choose 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (P3.filter (fun H ↦ i ∈ H)) (fun H ↦ j ∈ H),
      hp_c _ (1 - (p : ℝ)) (fun H hH ↦ by
        rcases Finset.mem_filter.mp hH with ⟨h1, h2⟩; simp [f, (Finset.mem_filter.mp h1).2, h2]),
      hp_c _ (1 - 2 * (p : ℝ) / 3) (fun H hH ↦ by
        rcases Finset.mem_filter.mp hH with ⟨h1, h2⟩; simp [f, (Finset.mem_filter.mp h1).2, h2]),
      show (P3.filter (fun H ↦ i ∈ H)).filter (fun H ↦ j ∈ H) = P3.filter (fun H ↦ i ∈ H ∧ j ∈ H)
        from by ext H; simp [and_assoc],
      show (P3.filter (fun H ↦ i ∈ H)).filter (fun H ↦ j ∉ H) = P3.filter (fun H ↦ i ∈ H ∧ j ∉ H)
        from by ext H; simp [and_assoc],
      card_powersetCard_three_filter_mem_mem hij, card_powersetCard_three_filter_mem_notMem hij]
  have h2 : ∏ H ∈ P3.filter (fun H ↦ i ∉ H), f H =
      (1 - 2 * (p : ℝ) / 3) ^ ((n - 2).choose 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (P3.filter (fun H ↦ i ∉ H)) (fun H ↦ j ∈ H),
      hp_c _ (1 - 2 * (p : ℝ) / 3) (fun H hH ↦ by
        rcases Finset.mem_filter.mp hH with ⟨h1, h2⟩; simp [f, (Finset.mem_filter.mp h1).2, h2]),
      show (P3.filter (fun H ↦ i ∉ H)).filter (fun H ↦ j ∈ H) = P3.filter (fun H ↦ j ∈ H ∧ i ∉ H)
        from by ext H; simp; tauto,
      card_powersetCard_three_filter_mem_notMem hij.symm, Finset.prod_eq_one (fun H hH ↦ by
        rcases Finset.mem_filter.mp hH with ⟨h1, h2⟩; simp [f, (Finset.mem_filter.mp h1).2, h2]),
      mul_one]
  rw [h1, h2, mul_assoc, ← pow_add, ← two_mul, mul_comm]

/-- Upper bound on pairwise isolation probability in `G(n, p; binom([n], 3))`:
`Pr(i and j are both isolated) ≤ (1 - 2p / 3) ^ (2 * binom(n - 2, 2) + (n - 2))`. -/
theorem binomialMultigraph_real_isIsolated_pair_completeUniform_three_le (n : ℕ) (p : I)
    {i j : Fin n} (hij : i ≠ j) :
    (HypergraphM.binomialMultigraph p (HypergraphM.completeUniform n 3 (by norm_num))).real
      {G | G.IsIsolated i ∧ G.IsIsolated j} ≤
      (1 - 2 * (p : ℝ) / 3) ^ (2 * (n - 2).choose 2 + (n - 2)) := by
  rw [binomialMultigraph_real_isIsolated_pair_completeUniform_three n p hij, pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]) _)
    (pow_nonneg (by linarith [p.2.2]) _)

/-! ### 2. Elementary analytic and combinatorial estimates -/

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hpos : 0 < 1 - x := by linarith
  have hle : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    (by nlinarith : 1 ≤ (1 - x) * (1 + 2 * x)).trans
      (mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (2 * x)) hpos.le)
  rw [show (-2 : ℝ) * x = -(2 * x) by ring, Real.exp_neg, inv_eq_one_div]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hle

private lemma choose_le_exp_mul_pow {n m : ℕ} :
    (n.choose m : ℝ) ≤ (Real.exp 1 * (n : ℝ)) ^ m := by
  have hnat : n.choose m ≤ n ^ m := by
    have hdesc : n.choose m * m.factorial ≤ n ^ m := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.descFactorial_succ, pow_succ']; exact Nat.mul_le_mul (Nat.sub_le n m) ih
    exact le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos m)) hdesc
  exact (by exact_mod_cast hnat : (n.choose m : ℝ) ≤ (n : ℝ) ^ m).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg n)
      (le_mul_of_one_le_left (Nat.cast_nonneg n) (Real.one_le_exp zero_le_one)) m)

private lemma geom_sum_Icc_one_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, r ^ m ≤ r / (1 - r) := by
  have himg : Finset.Icc 1 K = (Finset.range K).image Nat.succ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, hK⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, hk, hkm⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [himg, Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h)]
  simp_rw [pow_succ', ← Finset.mul_sum]
  have hle : ∑ k ∈ Finset.range K, r ^ k ≤ 1 / (1 - r) :=
    (le_div_iff₀ (sub_pos.mpr hr1)).mpr
      ((geom_sum_mul_neg r K).symm ▸ sub_le_self 1 (pow_nonneg hr0 K))
  exact (mul_le_mul_of_nonneg_left hle hr0).trans_eq (mul_one_div r (1 - r))

private lemma tendsto_log_sub_const_mul_sq_atBot {p : ℕ → I}
    (hlarge : AsymptoticallyMuchLarger (fun n ↦ (p n : ℝ))
      (fun n ↦ Real.log (n : ℝ) / (n : ℝ) ^ 2))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) - c * (p n : ℝ) * (n : ℝ) ^ 2) atTop atBot := by
  have hp : ∀ᶠ n in atTop, 0 < (p n : ℝ) :=
    hlarge.1.mono fun n hn ↦ lt_of_le_of_ne (p n).2.1 (Ne.symm hn)
  have hc_pos : ∀ᶠ (n : ℕ) in atTop, 0 < Real.log (n : ℝ) / (n : ℝ) ^ 2 :=
    (eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦
      div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) (by positivity)
  have hdiv : Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ)) atTop atTop :=
    (hlarge.tendsto_inv_div_atTop hc_pos hp).congr'
      ((eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        field_simp)
  have hneg_log : Tendsto (fun n : ℕ ↦ -Real.log (n : ℝ)) atTop atBot :=
    tendsto_neg_atBot_iff.mpr (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_atBot_mono' atTop ?_ hneg_log
  filter_upwards [eventually_ge_atTop (2 : ℕ), hdiv.eventually_ge_atTop (2 / c)] with n hn hge
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hmul : 2 / c * Real.log (n : ℝ) ≤ (p n : ℝ) * (n : ℝ) ^ 2 := (le_div_iff₀ hlog).mp hge
  have hcmul : 2 * Real.log (n : ℝ) ≤ c * (p n : ℝ) * (n : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hmul hc.le,
      show c * (2 / c * Real.log (n : ℝ)) = 2 * Real.log (n : ℝ) by field_simp [hc.ne']]
  linarith

private lemma tendsto_natCast_mul_zero_of_muchSmaller {p : ℕ → I}
    (hsmall : AsymptoticallyMuchSmaller (fun n ↦ (p n : ℝ))
      (fun n ↦ Real.log (n : ℝ) / (n : ℝ) ^ 2)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
  have hmul : Tendsto (fun n : ℕ ↦
      ((p n : ℝ) / (Real.log (n : ℝ) / (n : ℝ) ^ 2)) * (Real.log (n : ℝ) / (n : ℝ)))
      atTop (𝓝 0) := by simpa using hsmall.2.mul hlog_div
  refine hmul.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  field_simp

/-! ### 3. Threshold for no isolated vertices -/

private lemma choose_two_pred_ge_sq_div_nine {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ^ 2 / 9 ≤ ((n - 1).choose 2 : ℝ) := by
  have hd : 2 * (n - 1).choose 2 = (n - 1) * (n - 2) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 1)).two_dvd
  have h1 : 2 * n ^ 2 ≤ 18 * (n - 1).choose 2 := by
    have heq : n = (n - 3) + 3 := by omega
    rw [heq, show (n - 3) + 3 - 1 = (n - 3) + 2 by omega] at hd ⊢
    rw [show (n - 3) + 3 - 2 = (n - 3) + 1 by omega] at hd
    nlinarith
  have hreal : 2 * (n : ℝ) ^ 2 ≤ 18 * ((n - 1).choose 2 : ℝ) := by exact_mod_cast h1
  linarith

/-- Supercritical isolated-vertex threshold: if `p n ≫ log n / n ^ 2`, then
`Pr(G(n, p n; binom([n], 3)).HasNoIsolated) → 1`. -/
theorem tendsto_binomialMultigraph_completeUniform_three_hasNoIsolated_one (p : ℕ → I)
    (hlarge : AsymptoticallyMuchLarger (fun n ↦ (p n : ℝ))
      (fun n ↦ Real.log (n : ℝ) / (n : ℝ) ^ 2)) :
    Tendsto (fun n ↦
      (HypergraphM.binomialMultigraph (p n) (HypergraphM.completeUniform n 3 (by norm_num))).real
        {G | G.HasNoIsolated}) atTop (𝓝 1) := by
  have hcompl_zero : Tendsto (fun n ↦
      (HypergraphM.binomialMultigraph (p n) (HypergraphM.completeUniform n 3 (by norm_num))).real
        {G | G.HasNoIsolated}ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (Real.tendsto_exp_atBot.comp
        (tendsto_log_sub_const_mul_sq_atBot hlarge (by norm_num : (0 : ℝ) < 2 / 27)))
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [show ({G : Multigraph n | G.HasNoIsolated}ᶜ : Set (Multigraph n)) =
      ⋃ v : Fin n, {G : Multigraph n | G.IsIsolated v} by
        ext G; simp [Multigraph.hasNoIsolated_iff, not_forall]]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    simp_rw [binomialMultigraph_real_isIsolated_completeUniform_three n (p n), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow : (1 - 2 * (p n : ℝ) / 3) ^ ((n - 1).choose 2) ≤
        Real.exp (-(((n - 1).choose 2 : ℝ) * (2 * (p n : ℝ) / 3))) := by
      refine (pow_le_pow_left₀ (by linarith [(p n).2.2])
        (Real.one_sub_le_exp_neg _) _).trans_eq ?_
      rw [← Real.exp_nat_mul]; congr 1; ring
    have harg : -(((n - 1).choose 2 : ℝ) * (2 * (p n : ℝ) / 3)) ≤
        -((2 / 27 : ℝ) * (p n : ℝ) * (n : ℝ) ^ 2) := by
      have := choose_two_pred_ge_sq_div_nine hn3; have hp0 := (p n).2.1; nlinarith
    calc (n : ℝ) * (1 - 2 * (p n : ℝ) / 3) ^ ((n - 1).choose 2)
        ≤ (n : ℝ) * Real.exp (-((2 / 27 : ℝ) * (p n : ℝ) * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hpow.trans (Real.exp_le_exp.mpr harg)) hn_pos.le
      _ = Real.exp (Real.log (n : ℝ) - (2 / 27 : ℝ) * (p n : ℝ) * (n : ℝ) ^ 2) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hn_pos]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ)).sub hcompl_zero).congr fun n ↦ by
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ, sub_sub_cancel]

/-- Subcritical isolated-vertex threshold: if `p n ≪ log n / n ^ 2`, then
`Pr(G(n, p n; binom([n], 3)).HasNoIsolated) → 0`. -/
theorem tendsto_binomialMultigraph_completeUniform_three_hasNoIsolated_zero (p : ℕ → I)
    (hsmall : AsymptoticallyMuchSmaller (fun n ↦ (p n : ℝ))
      (fun n ↦ Real.log (n : ℝ) / (n : ℝ) ^ 2)) :
    Tendsto (fun n ↦
      (HypergraphM.binomialMultigraph (p n) (HypergraphM.completeUniform n 3 (by norm_num))).real
        {G | G.HasNoIsolated}) atTop (𝓝 0) := by
  classical
  let μ : ℕ → ℝ := fun n ↦ (n : ℝ) * (1 - 2 * (p n : ℝ) / 3) ^ ((n - 1).choose 2)
  have hnp_zero := tendsto_natCast_mul_zero_of_muchSmaller hsmall
  have hp_zero : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n ↦ (p n).2.1)
      ((eventually_ge_atTop (1 : ℕ)).mono fun n hn1 ↦
        le_mul_of_one_le_left (p n).2.1 (by exact_mod_cast hn1)) hnp_zero
  have hp_half : ∀ᶠ n in atTop, (p n : ℝ) ≤ 1 / 2 :=
    hp_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hμ_atTop : Tendsto μ atTop atTop := by
    have hratio_zero : Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ))
        atTop (𝓝 0) := hsmall.2.congr' ((eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦ by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp)
    refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 2)))
    filter_upwards [eventually_ge_atTop (2 : ℕ), hp_half,
      hratio_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 3 / 4))] with n hn2 hph hrat
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpow_ge : Real.exp (-(((n - 1).choose 2 : ℝ) * (4 * (p n : ℝ) / 3))) ≤
        (1 - 2 * (p n : ℝ) / 3) ^ ((n - 1).choose 2) := by
      rw [show -(((n - 1).choose 2 : ℝ) * (4 * (p n : ℝ) / 3)) =
        (((n - 1).choose 2 : ℕ) : ℝ) * (-2 * (2 * (p n : ℝ) / 3)) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le_one_sub
        (div_nonneg (mul_nonneg (by norm_num) (p n).2.1) (by norm_num)) (by linarith)) _
    have hch_ub : ((n - 1).choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have hnat : 2 * (n - 1).choose 2 ≤ n ^ 2 := by
        rw [Nat.choose_two_right]
        exact (Nat.mul_div_le _ 2).trans (by nlinarith [Nat.sub_le n 1, Nat.sub_le (n - 1) 1])
      have hreal : 2 * ((n - 1).choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
      linarith
    have hp0 := (p n).2.1
    have h1 : ((n - 1).choose 2 : ℝ) * (4 * (p n : ℝ) / 3) ≤
        (2 / 3 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2) :=
      (mul_le_mul_of_nonneg_right hch_ub (by positivity)).trans_eq (by ring)
    have h2 : (p n : ℝ) * (n : ℝ) ^ 2 ≤ 3 / 4 * Real.log (n : ℝ) := (div_le_iff₀ hlog_pos).mp hrat
    calc Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ))
        ≤ Real.exp (Real.log (n : ℝ) - ((n - 1).choose 2 : ℝ) * (4 * (p n : ℝ) / 3)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (n : ℝ) * Real.exp (-(((n - 1).choose 2 : ℝ) * (4 * (p n : ℝ) / 3))) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hn_pos]
      _ ≤ μ n := mul_le_mul_of_nonneg_left hpow_ge hn_pos.le
  have h1p_tendsto : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) ^ n) atTop (𝓝 1) := by
    have hexp_one :
        Tendsto (fun n : ℕ ↦ Real.exp (-(2 * ((n : ℝ) * (p n : ℝ))))) atTop (𝓝 1) := by
      simpa using (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds (x := (-2 : ℝ)).mul hnp_zero)).congr fun n ↦
          congrArg Real.exp (by ring)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp_one tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ pow_le_one₀ (sub_nonneg.mpr (p n).2.2)
        (sub_le_self 1 (p n).2.1))
    filter_upwards [hp_half] with n hph
    rw [show -(2 * ((n : ℝ) * (p n : ℝ))) = (n : ℝ) * (-2 * (p n : ℝ)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le_one_sub (p n).2.1 hph) n
  have hbound_zero :
      Tendsto (fun n : ℕ ↦ (μ n)⁻¹ + ((1 - (p n : ℝ)) ^ n)⁻¹ - 1) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 0 + 1⁻¹ - 1 by norm_num]
    exact ((tendsto_inv_atTop_zero.comp hμ_atTop).add
      (h1p_tendsto.inv₀ one_ne_zero)).sub_const (1 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbound_zero
  filter_upwards [eventually_ge_atTop (2 : ℕ), hp_half, hμ_atTop.eventually_gt_atTop 0] with
      n hn2 hph hμ_pos
  let Pn := HypergraphM.binomialMultigraph (p n) (HypergraphM.completeUniform n 3 (by norm_num))
  let A : Fin n → Set (Multigraph n) := fun v ↦ {G | G.IsIsolated v}
  let X : Multigraph n → ℝ := fun G ↦ ∑ v : Fin n, (A v).indicator (1 : Multigraph n → ℝ) G
  have hno_iso : {G : Multigraph n | G.HasNoIsolated} = {G : Multigraph n | X G = 0} := by
    ext G
    have hnn : ∀ v : Fin n, 0 ≤ (A v).indicator (1 : Multigraph n → ℝ) G :=
      fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) G
    dsimp only [Set.mem_ofPred_eq, X]
    rw [Multigraph.hasNoIsolated_iff, Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hnn v]
    refine ⟨fun h v _ ↦ Set.indicator_of_notMem (h v) 1, fun h v ↦ ?_⟩
    have hv := h v (Finset.mem_univ v)
    simp only [A, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, ite_eq_right_iff,
      one_ne_zero, imp_false] at hv
    exact hv
  have hX_Lp : MemLp X 2 Pn := memLp_finsetSum Finset.univ fun v _ ↦
    (memLp_const (μ := Pn) (p := 2) (1 : ℝ)).indicator MeasurableSet.of_discrete.nullMeasurableSet
  have hX_nn : 0 ≤ᵐ[Pn] X := ae_of_all _ fun G ↦
    Finset.sum_nonneg fun v _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) G
  have hX_int : ∫ G, X G ∂Pn = μ n := by
    rw [integral_sum_indicator_one Pn Finset.univ A (fun _ _ ↦ MeasurableSet.of_discrete)]
    simp_rw [A, Pn, binomialMultigraph_real_isIsolated_completeUniform_three n (p n),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  let γ : ℝ := ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Pn.real (A i ∩ A j)
  have hvar : Var[X; Pn] = μ n + γ - (μ n) ^ 2 := by
    rw [variance_sum_indicator_one_eq Finset.univ (fun _ _ ↦ MeasurableSet.of_discrete)]
    have hsum_er : ∀ (i : Fin n) (f : Fin n → ℝ) (d : DecidablePred (fun j : Fin n ↦ j ≠ i)),
        ∑ j ∈ @Finset.filter (Fin n) (fun j ↦ j ≠ i) d Finset.univ, f j =
          ∑ j ∈ Finset.univ.erase i, f j := fun i f d ↦ by congr 1; ext j; simp
    have hsingle : ∀ v : Fin n, Pn.real (A v) = (1 - 2 * (p n : ℝ) / 3) ^ ((n - 1).choose 2) :=
      fun v ↦ binomialMultigraph_real_isIsolated_completeUniform_three n (p n) v
    let α : ℝ := (1 - 2 * (p n : ℝ) / 3) ^ ((n - 1).choose 2)
    simp_rw [hsum_er, Finset.sum_sub_distrib, hsingle]
    change ∑ _ : Fin n, α * (1 - α) +
        (γ - ∑ i : Fin n, ∑ _ ∈ Finset.univ.erase i, α * α) = μ n + γ - (μ n) ^ 2
    have hsum1 : ∑ _ : Fin n, α * (1 - α) = μ n - (n : ℝ) * α ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, μ, α]; ring
    have hsub_sum : ∑ i : Fin n, ∑ _ ∈ Finset.univ.erase i, α * α =
        (n : ℝ) * ((n : ℝ) - 1) * α ^ 2 := by
      simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ n)]; ring
    have hμ_sq : (μ n) ^ 2 = (n : ℝ) ^ 2 * α ^ 2 := by dsimp [μ, α]; ring
    rw [hsum1, hsub_sum]; linarith
  have hγ_ub : γ ≤ (n : ℝ) * ((n : ℝ) - 1) *
      (1 - 2 * (p n : ℝ) / 3) ^ (2 * (n - 2).choose 2 + (n - 2)) := by
    calc γ ≤ ∑ i : Fin n, ∑ _ ∈ Finset.univ.erase i,
          (1 - 2 * (p n : ℝ) / 3) ^ (2 * (n - 2).choose 2 + (n - 2)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦
          binomialMultigraph_real_isIsolated_pair_completeUniform_three_le n (p n)
            (Finset.ne_of_mem_erase hj).symm
      _ = (n : ℝ) * ((n : ℝ) - 1) *
          (1 - 2 * (p n : ℝ) / 3) ^ (2 * (n - 2).choose 2 + (n - 2)) := by
        simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hcheb := ProbabilityTheory.measureReal_eq_zero_le_variance_div_sq hX_Lp hX_nn
    (hX_int ▸ hμ_pos)
  rw [← hno_iso, hX_int, hvar] at hcheb
  have hpascal : 2 * (n - 1).choose 2 = (2 * (n - 2).choose 2 + (n - 2)) + (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]; ring
  have hbase_pos : 0 < 1 - 2 * (p n : ℝ) / 3 := by linarith [(p n).2.2]
  have h1p_pos : 0 < 1 - (p n : ℝ) := by linarith
  have hpow_le_1p : (1 - (p n : ℝ)) ^ n ≤ (1 - 2 * (p n : ℝ) / 3) ^ (n - 2) :=
    (pow_le_pow_of_le_one h1p_pos.le (sub_le_self 1 (p n).2.1) (Nat.sub_le n 2)).trans
      (pow_le_pow_left₀ h1p_pos.le (by linarith [(p n).2.1]) _)
  have hγ_div : γ / (μ n) ^ 2 ≤ ((1 - (p n : ℝ)) ^ n)⁻¹ := by
    have hμ_sq_eq : (μ n) ^ 2 = (n : ℝ) ^ 2 *
        ((1 - 2 * (p n : ℝ) / 3) ^ (2 * (n - 2).choose 2 + (n - 2)) *
          (1 - 2 * (p n : ℝ) / 3) ^ (n - 2)) := by
      dsimp [μ]; rw [mul_pow, ← pow_mul, mul_comm ((n - 1).choose 2) 2, hpascal, pow_add]
    calc γ / (μ n) ^ 2
        ≤ ((n : ℝ) * ((n : ℝ) - 1) *
            (1 - 2 * (p n : ℝ) / 3) ^ (2 * (n - 2).choose 2 + (n - 2))) / (μ n) ^ 2 :=
          div_le_div_of_nonneg_right hγ_ub (sq_pos_of_pos hμ_pos).le
      _ ≤ ((n : ℝ) ^ 2 *
            (1 - 2 * (p n : ℝ) / 3) ^ (2 * (n - 2).choose 2 + (n - 2))) / (μ n) ^ 2 := by
          gcongr; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      _ = ((1 - 2 * (p n : ℝ) / 3) ^ (n - 2))⁻¹ := by
          rw [hμ_sq_eq, mul_div_mul_left _ _ (by positivity),
            div_mul_cancel_left₀ (pow_pos hbase_pos _).ne']
      _ ≤ ((1 - (p n : ℝ)) ^ n)⁻¹ :=
          (inv_le_inv₀ (pow_pos hbase_pos _) (pow_pos h1p_pos _)).mpr hpow_le_1p
  have hvar_div : (μ n + γ - (μ n) ^ 2) / (μ n) ^ 2 = (μ n)⁻¹ + γ / (μ n) ^ 2 - 1 := by
    field_simp [hμ_pos.ne']
  change Pn.real {G | G.HasNoIsolated} ≤ _; linarith

/-- The property `{G | G.HasNoIsolated}` of having no isolated vertices has threshold function
`Real.log n / n ^ 2` in `G(n, p; binom([n], 3))`. -/
theorem hasThreshold_hasNoIsolated_completeUniform_three :
    HasThreshold (fun n ↦ HypergraphM.completeUniform n 3 (by norm_num))
      (fun n ↦ {G : Multigraph n | G.HasNoIsolated})
      (fun n ↦ Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
  rw [hasThreshold_iff]; intro p _
  exact ⟨tendsto_binomialMultigraph_completeUniform_three_hasNoIsolated_zero p,
    tendsto_binomialMultigraph_completeUniform_three_hasNoIsolated_one p⟩

/-! ### 4. Threshold for connectivity -/

/-- On `n ≥ 2` vertices, a connected multigraph has no isolated vertices. -/
theorem Multigraph.IsConnected.hasNoIsolated {n : ℕ} (hn : 2 ≤ n) {G : Multigraph n}
    (hG : G.IsConnected) : G.HasNoIsolated := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [Multigraph.isConnected_iff] at hG
  intro v hiso
  obtain ⟨u, hadj⟩ := hG.preconnected.exists_adj_of_nontrivial v
  have huv : v ≠ u := G.toSimpleGraph.ne_of_adj hadj
  have h1 : 1 ≤ G (EdgePair.mk' huv) := (G.toSimpleGraph_adj_iff huv).mp hadj
  have hmem : EdgePair.mk' huv ∈ (Finset.univ : Finset (EdgePair n)).filter (fun e ↦ v ∈ e.1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  have hle : G (EdgePair.mk' huv) ≤ G.degree v := by
    rw [Multigraph.degree_def]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  rw [Multigraph.isIsolated_iff] at hiso; omega

private def noCrossingEdges {n : ℕ} (M : Finset (Fin n)) : Set (Multigraph n) :=
  {G : Multigraph n | ∀ x ∈ M, ∀ y ∉ M, ∀ h : x ≠ y, G (EdgePair.mk' h) = 0}

private lemma exists_cut_of_not_isConnected {n : ℕ} (hn : 2 ≤ n) {G : Multigraph n}
    (hG : ¬ G.IsConnected) :
    ∃ M : Finset (Fin n), 1 ≤ M.card ∧ M.card ≤ n / 2 ∧ G ∈ noCrossingEdges M := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [Multigraph.isConnected_iff, SimpleGraph.connected_iff] at hG
  have hnot_pre : ¬ G.toSimpleGraph.Preconnected := fun hp ↦ hG ⟨hp, inferInstance⟩
  rw [SimpleGraph.Preconnected] at hnot_pre; push Not at hnot_pre
  obtain ⟨u, v, huv⟩ := hnot_pre
  let C : Finset (Fin n) := Finset.univ.filter (fun w ↦ G.toSimpleGraph.Reachable u w)
  have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u⟩⟩
  have hvC : v ∉ C := fun hc ↦ huv (Finset.mem_filter.mp hc).2
  have hcomp_pos : 1 ≤ (Finset.univ \ C).card :=
    Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC⟩⟩
  have hc_sdiff : (Finset.univ \ C).card = n - C.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hC_le : C.card ≤ n := by simpa using Finset.card_le_univ C
  have hC_no : ∀ x ∈ C, ∀ y ∉ C, ∀ h : x ≠ y, G (EdgePair.mk' h) = 0 := by
    intro x hx y hy hxy; by_contra hne0
    have hadj : G.toSimpleGraph.Adj x y :=
      (G.toSimpleGraph_adj_iff hxy).mpr (Nat.one_le_iff_ne_zero.mpr hne0)
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hx).2.trans hadj.reachable⟩)
  by_cases hhalf : C.card ≤ n / 2
  · exact ⟨C, hC_pos, hhalf, hC_no⟩
  · refine ⟨Finset.univ \ C, by omega, by omega, fun x hx y hy hxy ↦ ?_⟩
    have hyC : y ∈ C := by by_contra hyn; exact hy (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyn⟩)
    rw [show EdgePair.mk' hxy = EdgePair.mk' hxy.symm from Subtype.ext Sym2.eq_swap]
    exact hC_no y hyC x (Finset.mem_sdiff.mp hx).2 hxy.symm

private lemma singleEdge_mem_noCrossingEdges_iff {n : ℕ} (M : Finset (Fin n)) (e : EdgePair n) :
    Multigraph.singleEdge e ∈ noCrossingEdges M ↔ e.toFinset ⊆ M ∨ Disjoint e.toFinset M := by
  constructor
  · intro he
    by_cases hsub : e.toFinset ⊆ M
    · exact Or.inl hsub
    · right
      obtain ⟨y, hy_e, hy_M⟩ := Finset.not_subset.mp hsub
      refine Finset.disjoint_left.mpr fun x hx_e hx_M ↦ ?_
      have hxy : x ≠ y := fun h ↦ hy_M (h ▸ hx_M)
      have he_eq : e = EdgePair.mk' hxy := EdgePair.toFinset_injective
        (Finset.eq_of_subset_of_card_le (fun w hw ↦ by
          rw [EdgePair.toFinset_mk'] at hw
          exact (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hx_e)
            fun h ↦ (Finset.mem_singleton.mp h) ▸ hy_e)
          (by rw [EdgePair.toFinset_mk', EdgePair.card_toFinset, Finset.card_pair hxy])).symm
      have h0 := he x hx_M y hy_M hxy
      rw [← he_eq] at h0; simp at h0
  · rintro (hsub | hdisj) x hxM y hyM hxy
    · simp [show EdgePair.mk' hxy ≠ e from fun heq ↦ hyM (hsub (heq ▸ (by simp)))]
    · simp [show EdgePair.mk' hxy ≠ e from
        fun heq ↦ Finset.disjoint_left.mp hdisj (heq ▸ (by simp)) hxM]

private lemma hyperedgeTrialLaw_real_noCrossingEdges {n : ℕ} (p : I) (M H : Finset (Fin n))
    (hH : H.card = 3) :
    (HypergraphM.hyperedgeTrialLaw p H).real (noCrossingEdges M) =
      if (H ∩ M).card = 1 ∨ (H ∩ M).card = 2 then 1 - 2 * (p : ℝ) / 3 else 1 := by
  classical
  have h0 : Multigraph.empty n ∈ noCrossingEdges M := fun _ _ _ _ _ ↦ rfl
  rw [hyperedgeTrialLaw_real_of_empty_mem p (by omega) h0, hH]
  have hfil : (HypergraphM.doubletons H).filter
      (fun e ↦ Multigraph.singleEdge e ∈ noCrossingEdges M) =
      HypergraphM.doubletons (H ∩ M) ∪ HypergraphM.doubletons (H \ M) := by
    ext e
    simp only [Finset.mem_filter, HypergraphM.mem_doubletons, Finset.mem_union,
      singleEdge_mem_noCrossingEdges_iff]
    exact ⟨fun ⟨heH, h⟩ ↦ h.elim (fun hM ↦ Or.inl (Finset.subset_inter heH hM))
        (fun hD ↦ Or.inr (Finset.subset_sdiff.mpr ⟨heH, hD⟩)),
      fun h ↦ h.elim (fun hHM ↦ ⟨hHM.trans Finset.inter_subset_left,
        Or.inl (hHM.trans Finset.inter_subset_right)⟩)
        (fun hHsM ↦ let he := Finset.subset_sdiff.mp hHsM; ⟨he.1, Or.inr he.2⟩)⟩
  have hdisj : Disjoint (HypergraphM.doubletons (H ∩ M)) (HypergraphM.doubletons (H \ M)) := by
    rw [Finset.disjoint_left]; intro e he1 he2
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [e.card_toFinset]; norm_num : 0 < e.toFinset.card)
    exact (Finset.mem_sdiff.mp ((HypergraphM.mem_doubletons _ _).mp he2 hv)).2
      (Finset.mem_inter.mp ((HypergraphM.mem_doubletons _ _).mp he1 hv)).2
  rw [hfil, Finset.card_union_of_disjoint hdisj, HypergraphM.card_doubletons,
    HypergraphM.card_doubletons]
  have hsum_card : (H ∩ M).card + (H \ M).card = 3 := by
    rw [Finset.card_inter_add_card_sdiff, hH]
  rcases (by omega : (H ∩ M).card = 0 ∨ (H ∩ M).card = 1 ∨
    (H ∩ M).card = 2 ∨ (H ∩ M).card = 3) with hc | hc | hc | hc <;>
    simp only [hc, show (H \ M).card = 3 - (H ∩ M).card by omega] <;> norm_num <;> ring

private lemma card_powersetCard_three_filter_inter_eq_two {n : ℕ} (M : Finset (Fin n)) :
    (((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun H ↦ (H ∩ M).card = 2)).card =
      (n - M.card) * M.card.choose 2 := by
  classical
  have hMc : (Finset.univ \ M).card = n - M.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [← hMc, ← Nat.choose_one_right (Finset.univ \ M).card,
    ← Finset.card_powersetCard 1 (Finset.univ \ M), ← Finset.card_powersetCard 2 M,
    ← Finset.card_product]
  refine Finset.card_bij (fun H _ ↦ (H \ M, H ∩ M)) ?_ ?_ ?_
  · intro H hH
    rcases Finset.mem_filter.mp hH with ⟨hHp, hHM⟩
    have hH3 : H.card = 3 := (Finset.mem_powersetCard.mp hHp).2
    have hHsM : (H \ M).card = 1 := by have := Finset.card_inter_add_card_sdiff H M; omega
    exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff
      (Finset.subset_univ _) Finset.Subset.rfl, hHsM⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hHM⟩⟩
  · intro H₁ _ H₂ _ heq
    injection heq with h1 h2
    rw [← Finset.sdiff_union_inter H₁ M, ← Finset.sdiff_union_inter H₂ M, h1, h2]
  · rintro ⟨A, B⟩ hAB
    rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
    rcases Finset.mem_powersetCard.mp hA with ⟨hAU, hAc⟩
    rcases Finset.mem_powersetCard.mp hB with ⟨hBM, hBc⟩
    have hdisjAM : Disjoint A M := disjoint_sdiff_self_left.mono_left hAU
    have hinter : (A ∪ B) ∩ M = B := by
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisjAM,
        Finset.empty_union, Finset.inter_eq_left.mpr hBM]
    have hsdiff : (A ∪ B) \ M = A := by
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdisjAM,
        Finset.sdiff_eq_empty_iff_subset.mpr hBM, Finset.union_empty]
    exact ⟨A ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_union_of_disjoint (hdisjAM.mono_right hBM), hAc, hBc]⟩,
      by rw [hinter, hBc]⟩, Prod.ext hsdiff hinter⟩

private lemma binomialMultigraph_real_noCrossingEdges_completeUniform_three {n : ℕ} (p : I)
    (M : Finset (Fin n)) :
    (HypergraphM.binomialMultigraph p (HypergraphM.completeUniform n 3 (by norm_num))).real
      (noCrossingEdges M) =
      (1 - 2 * (p : ℝ) / 3) ^
        ((n - M.card) * M.card.choose 2 + M.card * (n - M.card).choose 2) := by
  classical
  have hadd : ∀ G₁ G₂ : Multigraph n,
      G₁ + G₂ ∈ noCrossingEdges M ↔ G₁ ∈ noCrossingEdges M ∧ G₂ ∈ noCrossingEdges M :=
    fun G₁ G₂ ↦ by
      simp only [noCrossingEdges, Set.mem_ofPred_eq, Pi.add_apply, Nat.add_eq_zero_iff,
        imp_and, forall_and]
  rw [binomialMultigraph_real_of_add_iff p _ (fun _ _ _ _ _ ↦ rfl) hadd,
    HypergraphM.completeUniform_def, HypergraphM.ofFinset_edges]
  let P3 := (Finset.univ : Finset (Fin n)).powersetCard 3
  let f : Finset (Fin n) → ℝ := fun H ↦
    if (H ∩ M).card = 1 ∨ (H ∩ M).card = 2 then 1 - 2 * (p : ℝ) / 3 else 1
  change (P3.val.map fun H ↦
    (HypergraphM.hyperedgeTrialLaw p H).real (noCrossingEdges M)).prod = _
  rw [← Finset.prod_eq_multiset_prod, Finset.prod_congr rfl fun H hH ↦
      hyperedgeTrialLaw_real_noCrossingEdges p M H (Finset.mem_powersetCard.mp hH).2,
    ← Finset.prod_filter_mul_prod_filter_not P3 (fun H ↦ (H ∩ M).card = 1 ∨ (H ∩ M).card = 2)]
  change (∏ H ∈ P3.filter (fun H ↦ (H ∩ M).card = 1 ∨ (H ∩ M).card = 2), f H) *
      (∏ H ∈ P3.filter (fun H ↦ ¬ ((H ∩ M).card = 1 ∨ (H ∩ M).card = 2)), f H) = _
  rw [Finset.prod_congr rfl (fun H hH ↦
        show f H = 1 - 2 * (p : ℝ) / 3 by simp [f, (Finset.mem_filter.mp hH).2]),
    Finset.prod_const, Finset.prod_eq_one (fun H hH ↦ by simp [f, (Finset.mem_filter.mp hH).2]),
    mul_one]
  congr 1
  let Q1 := P3.filter (fun H ↦ (H ∩ M).card = 1)
  let Q2 := P3.filter (fun H ↦ (H ∩ M).card = 2)
  have hdisj : Disjoint Q2 Q1 := Finset.disjoint_left.mpr fun H h2 h1 ↦ by
    have c2 := (Finset.mem_filter.mp h2).2; have c1 := (Finset.mem_filter.mp h1).2; omega
  have hQ1 : Q1 = P3.filter (fun H ↦ (H ∩ (Finset.univ \ M)).card = 2) := by
    ext H; simp only [Q1, Finset.mem_filter]
    refine and_congr_right fun hH ↦ ?_
    have hH3 : H.card = 3 := (Finset.mem_powersetCard.mp hH).2
    rw [show H ∩ (Finset.univ \ M) = H \ M by ext x; simp [Finset.mem_inter, Finset.mem_sdiff]]
    have := Finset.card_inter_add_card_sdiff H M; omega
  have hMc : (Finset.univ \ M).card = n - M.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [show P3.filter (fun H ↦ (H ∩ M).card = 1 ∨ (H ∩ M).card = 2) = Q2 ∪ Q1 by
      ext H; simp only [Q1, Q2, Finset.mem_filter, Finset.mem_union]; tauto,
    Finset.card_union_of_disjoint hdisj, card_powersetCard_three_filter_inter_eq_two M, hQ1,
    card_powersetCard_three_filter_inter_eq_two (Finset.univ \ M),
    hMc, Nat.sub_sub_self (by simpa using Finset.card_le_univ M)]

private lemma cut_crossing_count_ge {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hm2 : m ≤ n / 2) :
    (m : ℝ) * ((n : ℝ) * ((n : ℝ) - 2) / 4) ≤
      (((n - m) * m.choose 2 + m * (n - m).choose 2 : ℕ) : ℝ) := by
  have hm_lt : m < n := by omega
  have hd1 : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  have hd2 : 2 * (n - m).choose 2 = (n - m) * (n - m - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - m)).two_dvd
  have hnat : 2 * ((n - m) * m.choose 2 + m * (n - m).choose 2) = m * (n - m) * (n - 2) := by
    calc 2 * ((n - m) * m.choose 2 + m * (n - m).choose 2)
        = (n - m) * (2 * m.choose 2) + m * (2 * (n - m).choose 2) := by ring
      _ = m * (n - m) * ((m - 1) + (n - m - 1)) := by rw [hd1, hd2]; ring
      _ = m * (n - m) * (n - 2) := by congr 1; omega
  have hreal : 2 * (((n - m) * m.choose 2 + m * (n - m).choose 2 : ℕ) : ℝ) =
      (m : ℝ) * ((n - m : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_sub (by omega), Nat.cast_sub hn] at hreal; norm_num at hreal ⊢
  have h2m : (2 * m : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * m ≤ n)
  have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hle : (m : ℝ) * ((n : ℝ) / 2) * ((n : ℝ) - 2) ≤
      (m : ℝ) * ((n : ℝ) - m) * ((n : ℝ) - 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)) hn2
  linarith [hle, show 2 * ((m : ℝ) * ((n : ℝ) * ((n : ℝ) - 2) / 4)) =
    (m : ℝ) * ((n : ℝ) / 2) * ((n : ℝ) - 2) by ring]

/-- Subcritical connectivity threshold: if `p n ≪ log n / n ^ 2`, then
`Pr(G(n, p n; binom([n], 3)).IsConnected) → 0`. -/
theorem tendsto_binomialMultigraph_completeUniform_three_isConnected_zero (p : ℕ → I)
    (hsmall : AsymptoticallyMuchSmaller (fun n ↦ (p n : ℝ))
      (fun n ↦ Real.log (n : ℝ) / (n : ℝ) ^ 2)) :
    Tendsto (fun n ↦
      (HypergraphM.binomialMultigraph (p n) (HypergraphM.completeUniform n 3 (by norm_num))).real
        {G | G.IsConnected}) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_binomialMultigraph_completeUniform_three_hasNoIsolated_zero p hsmall)
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
  exact measureReal_mono fun _ hG ↦ hG.hasNoIsolated hn2

/-- Supercritical connectivity threshold: if `p n ≫ log n / n ^ 2`, then
`Pr(G(n, p n; binom([n], 3)).IsConnected) → 1`. -/
theorem tendsto_binomialMultigraph_completeUniform_three_isConnected_one (p : ℕ → I)
    (hlarge : AsymptoticallyMuchLarger (fun n ↦ (p n : ℝ))
      (fun n ↦ Real.log (n : ℝ) / (n : ℝ) ^ 2)) :
    Tendsto (fun n ↦
      (HypergraphM.binomialMultigraph (p n) (HypergraphM.completeUniform n 3 (by norm_num))).real
        {G | G.IsConnected}) atTop (𝓝 1) := by
  let A : ℕ → ℝ := fun n ↦
    Real.exp 1 * (n : ℝ) * Real.exp (-((2 * (p n : ℝ) / 3) * ((n : ℝ) * ((n : ℝ) - 2) / 4)))
  have hA_zero : Tendsto A atTop (𝓝 0) := by
    have hexp_zero := Real.tendsto_exp_atBot.comp
      (tendsto_log_sub_const_mul_sq_atBot hlarge (by norm_num : (0 : ℝ) < 1 / 18))
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by dsimp [A]; positivity) ?_
      (by simpa only [mul_zero] using hexp_zero.const_mul (Real.exp 1))
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn3
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn3_real : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hp0 := (p n).2.1
    have harg : -((2 * (p n : ℝ) / 3) * ((n : ℝ) * ((n : ℝ) - 2) / 4)) ≤
        -((1 / 18 : ℝ) * (p n : ℝ) * (n : ℝ) ^ 2) := by
      have : (n : ℝ) ^ 2 / 3 ≤ (n : ℝ) * ((n : ℝ) - 2) := by nlinarith
      nlinarith
    dsimp [A]; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
    conv_rhs => rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hn_pos]
    gcongr
  have hgeom_zero : Tendsto (fun n ↦ A n / (1 - A n)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n ↦ A n / (1 - A n)) atTop (𝓝 (0 / (1 - 0))) :=
      hA_zero.div (tendsto_const_nhds (x := (1 : ℝ)).sub hA_zero) (by norm_num)
    simpa only [sub_zero, div_one] using hdiv
  have hcompl_zero : Tendsto (fun n ↦
      (HypergraphM.binomialMultigraph (p n) (HypergraphM.completeUniform n 3 (by norm_num))).real
        {G | G.IsConnected}ᶜ) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hgeom_zero
    filter_upwards [eventually_ge_atTop (2 : ℕ), hA_zero.eventually (gt_mem_nhds one_pos)] with
        n hn2 hA1
    have hsub : {G : Multigraph n | G.IsConnected}ᶜ ⊆ ⋃ m ∈ Finset.Icc 1 (n / 2),
        ⋃ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m, noCrossingEdges M := fun G hG ↦ by
      obtain ⟨M, hM1, hM2, hMc⟩ := exists_cut_of_not_isConnected hn2 hG
      exact Set.mem_iUnion₂.mpr ⟨M.card, Finset.mem_Icc.mpr ⟨hM1, hM2⟩,
        Set.mem_iUnion₂.mpr ⟨M, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hMc⟩⟩
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun m hm ↦ (measureReal_biUnion_finset_le _ _).trans ?_).trans
      (geom_sum_Icc_one_le (by dsimp [A]; positivity) hA1 (n / 2))
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm2 : m ≤ n / 2 := (Finset.mem_Icc.mp hm).2
    have hterm : ∀ M ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        (HypergraphM.binomialMultigraph (p n)
          (HypergraphM.completeUniform n 3 (by norm_num))).real (noCrossingEdges M) ≤
          (Real.exp (-((2 * (p n : ℝ) / 3) * ((n : ℝ) * ((n : ℝ) - 2) / 4)))) ^ m := by
      intro M hM
      rw [binomialMultigraph_real_noCrossingEdges_completeUniform_three (p n) M,
        (Finset.mem_powersetCard.mp hM).2]
      have hpow_exp : (1 - 2 * (p n : ℝ) / 3) ^ ((n - m) * m.choose 2 + m * (n - m).choose 2) ≤
          Real.exp (-(((n - m) * m.choose 2 + m * (n - m).choose 2 : ℕ) : ℝ) *
            (2 * (p n : ℝ) / 3)) := by
        refine (pow_le_pow_left₀ (by linarith [(p n).2.2])
          (Real.one_sub_le_exp_neg _) _).trans_eq ?_
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h2p3 : (0 : ℝ) ≤ 2 * (p n : ℝ) / 3 := by have := (p n).2.1; positivity
      have hexp_arg : -(((n - m) * m.choose 2 + m * (n - m).choose 2 : ℕ) : ℝ) *
            (2 * (p n : ℝ) / 3) ≤
          (m : ℝ) * (-((2 * (p n : ℝ) / 3) * ((n : ℝ) * ((n : ℝ) - 2) / 4))) := by
        nlinarith [mul_le_mul_of_nonneg_right (cut_crossing_count_ge hn2 hm1 hm2) h2p3]
      exact hpow_exp.trans ((Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_nat_mul _ m))
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right choose_le_exp_mul_pow
      (pow_nonneg (Real.exp_pos _).le _)).trans_eq (by dsimp [A]; rw [← mul_pow])
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ)).sub hcompl_zero).congr fun n ↦ by
      rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ, sub_sub_cancel]

/-- The property `{G | G.IsConnected}` of being connected has threshold function
`Real.log n / n ^ 2` in `G(n, p; binom([n], 3))`. -/
theorem hasThreshold_isConnected_completeUniform_three :
    HasThreshold (fun n ↦ HypergraphM.completeUniform n 3 (by norm_num))
      (fun n ↦ {G : Multigraph n | G.IsConnected})
      (fun n ↦ Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
  rw [hasThreshold_iff]; intro p _
  exact ⟨tendsto_binomialMultigraph_completeUniform_three_isConnected_zero p,
    tendsto_binomialMultigraph_completeUniform_three_isConnected_one p⟩

end Papers.arxiv_2401_00543
