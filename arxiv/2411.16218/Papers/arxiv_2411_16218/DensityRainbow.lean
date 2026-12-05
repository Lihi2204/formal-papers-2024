module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Giovanne Santos,
   Mathias Schacht, "Canonical Ramsey numbers for partite hypergraphs", arXiv:2411.16218,
   https://arxiv.org/abs/2411.16218. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16218.BoundedColorings
public import TauCeti.Probability.Distributions.Uniform.Finite
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Dense Rainbow Subhypergraphs in Bounded Colourings

Extraction of dense rainbow induced subhypergraphs from $\boldsymbol{\delta}$-bounded colourings
of general $k$-partite $k$-uniform hypergraphs of positive edge density via independent uniform
$m$-subset sampling, Markov's inequality on obstruction counts, and Chebyshev's inequality on
the induced edge count, formalized in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2411_16218.PartiteHypergraph.`
  `exists_inducedSub_rainbow_density_ge_of_isBoundedColoringOn`:
  ambient-colouring form of Proposition 2.4.
- `Papers.arxiv_2411_16218.PartiteHypergraph.`
  `exists_inducedSub_rainbow_density_ge_of_isBoundedColoring`:
  typeclass-free edge-colouring form of Proposition 2.4 for `ϕ : H.edges → C`.

## Source correspondence

Corresponds to `canonical-partite.tex`, Section 2.2 (lines
629–731):
- Proposition 2.4 (`\label{prop:densitybdd}`, condition `\label{eq:rainbow}`, Markov bound
  `\label{eq:densitybdd1}`, Chebyshev bound `\label{eq:densitybdd2}`):
  `PartiteHypergraph.exists_inducedSub_rainbow_density_ge_of_isBoundedColoringOn` and
  `PartiteHypergraph.exists_inducedSub_rainbow_density_ge_of_isBoundedColoring`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_16218

namespace PartiteHypergraph

section DensityRainbow

open MeasureTheory ProbabilityTheory
open scoped Finset SampleProbability ENNReal

private lemma mul_sub_one_div_le_sq_div {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (hn2 : 2 ≤ n) :
    ((m : ℝ) * ((m : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ (m : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hmnR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  rw [div_le_div_iff₀ (mul_pos hn0 hn1) (sq_pos_of_pos hn0)]
  have hdiff : (m : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) -
      (m : ℝ) * ((m : ℝ) - 1) * (n : ℝ) ^ 2 = (m : ℝ) * (n : ℝ) * ((n : ℝ) - (m : ℝ)) := by
    ring
  have hnonneg : 0 ≤ (m : ℝ) * (n : ℝ) * ((n : ℝ) - (m : ℝ)) :=
    mul_nonneg (mul_nonneg hm0.le hn0.le) (by linarith)
  linarith

private lemma isRainbowOn_of_obstructionSum_lt_one {k : ℕ} {α : Fin k → Type*}
    [∀ i, DecidableEq (α i)] {C : Type*} {V : ∀ i : Fin k, Finset (α i)}
    (H : PartiteHypergraph k V) (ϕ : (∀ i : Fin k, α i) → C)
    (W : ∀ i : Fin k, Finset (α i))
    (hX : ∑ J ∈ Finset.univ.erase Finset.univ, (H.obstructionCount J ϕ W : ℝ) < 1) :
    (H.inducedSub W).IsRainbowOn ϕ := by
  have hnat : ∑ J ∈ Finset.univ.erase Finset.univ, H.obstructionCount J ϕ W = 0 := by
    have hlt : ((∑ J ∈ Finset.univ.erase Finset.univ, H.obstructionCount J ϕ W : ℕ) : ℝ) < 1 := by
      simpa [Nat.cast_sum] using hX
    have hlt_nat : ∑ J ∈ Finset.univ.erase Finset.univ, H.obstructionCount J ϕ W < 1 := by
      exact_mod_cast hlt
    omega
  rw [Finset.sum_eq_zero_iff] at hnat
  rw [PartiteHypergraph.isRainbowOn_iff]
  intro e₁ he₁ e₂ he₂ hcol
  by_contra hne
  let J : Finset (Fin k) := agreeFinset e₁ e₂
  have hJne : J ≠ Finset.univ := by
    intro hJu
    apply hne
    funext i
    apply mem_agreeFinset_iff.mp
    change i ∈ J
    rw [hJu]
    exact Finset.mem_univ i
  have hJS : J ∈ Finset.univ.erase Finset.univ := Finset.mem_erase.mpr ⟨hJne, Finset.mem_univ J⟩
  have hpair_mem : ({e₁, e₂} : Finset (∀ i : Fin k, α i)) ∈
      (H.inducedSub W).exactObstructionPairs J ϕ :=
    ((H.inducedSub W).pair_mem_exactObstructionPairs_iff).mpr
      ⟨he₁, he₂, hne, agreesExactlyOn_iff_agreeFinset_eq.mpr rfl, hcol⟩
  have hpos : 0 < H.obstructionCount J ϕ W := by
    rw [H.obstructionCount_def]
    exact Finset.card_pos.mpr ⟨{e₁, e₂}, hpair_mem⟩
  exact hpos.ne' (hnat J hJS)

private lemma meas_obstructionSum_ge_one_lt {k : ℕ} {α : Fin k → Type*}
    [∀ i, DecidableEq (α i)] {C : Type*} {V : ∀ i : Fin k, Finset (α i)}
    (H : PartiteHypergraph k V) {δ : Fin k → ℝ} {ϕ : (∀ i : Fin k, α i) → C}
    {m : ℕ} (hm1 : 1 ≤ m) (hm_ub : ∀ i : Fin k, m ≤ #(V i))
    (hbdd : H.IsBoundedColoringOn δ ϕ)
    (hδ_lt : ∀ j : Fin k, δ j < 1 / ((2 : ℝ) ^ (k + 1) * (m : ℝ) ^ (2 * k - j.1))) :
    (SampleProbability.sampleMeasure V m).real
      {W | (1 : ℝ) ≤ ∑ J ∈ Finset.univ.erase Finset.univ, (H.obstructionCount J ϕ W : ℝ)} <
      1 / 2 := by
  let S_proper : Finset (Finset (Fin k)) := Finset.univ.erase Finset.univ
  let μ := SampleProbability.sampleMeasure V m
  let X : (∀ i : Fin k, Finset (α i)) → ℝ := fun W ↦
    ∑ J ∈ S_proper, (H.obstructionCount J ϕ W : ℝ)
  have hprob : IsProbabilityMeasure μ :=
    SampleProbability.isProbabilityMeasure_sampleMeasure hm_ub
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hJ_int : ∀ J ∈ S_proper,
      ∫ W, (H.obstructionCount J ϕ W : ℝ) ∂μ ≤ 1 / (2 : ℝ) ^ (k + 1) := by
    intro J hJ
    have hJne : J ≠ Finset.univ := (Finset.mem_erase.mp hJ).1
    have hJk : #J < k := lt_of_le_of_ne ((Finset.card_le_univ J).trans_eq (Fintype.card_fin k))
      fun heq ↦ hJne (Finset.eq_univ_of_card J (heq.trans (Fintype.card_fin k).symm))
    let j : Fin k := ⟨#J, hJk⟩
    have hJbdd : H.IsDeltaJBoundedOn (δ j) J ϕ := hbdd.isDeltaJBoundedOn hJne
    have hint := H.integral_obstructionCount_le hJbdd hm1 hm_ub
    refine hint.trans ?_
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (2 * k - #J) := pow_pos hm_pos _
    have hlt := mul_lt_mul_of_pos_right (hδ_lt j) hpow_pos
    have hj_eq : j.1 = #J := rfl
    have hne : (m : ℝ) ^ (2 * k - #J) ≠ 0 := hpow_pos.ne'
    have hrhs : (1 / ((2 : ℝ) ^ (k + 1) * (m : ℝ) ^ (2 * k - j.1))) * (m : ℝ) ^ (2 * k - #J) =
        1 / (2 : ℝ) ^ (k + 1) := by
      rw [hj_eq]
      field_simp [hne]
    exact (hlt.le).trans_eq hrhs
  have hX_int : ∫ W, X W ∂μ < 1 / 2 := by
    have hint_eq : ∫ W, X W ∂μ =
        ∑ J ∈ S_proper, ∫ W, (H.obstructionCount J ϕ W : ℝ) ∂μ := by
      dsimp only [X]
      exact MeasureTheory.integral_finsetSum S_proper
        fun J _ ↦ SampleProbability.integrable_sampleMeasure hm_ub _
    have hsum_le : ∑ J ∈ S_proper, ∫ W, (H.obstructionCount J ϕ W : ℝ) ∂μ ≤
        (#S_proper : ℝ) * (1 / (2 : ℝ) ^ (k + 1)) := by
      calc ∑ J ∈ S_proper, ∫ W, (H.obstructionCount J ϕ W : ℝ) ∂μ
          ≤ ∑ _J ∈ S_proper, (1 / (2 : ℝ) ^ (k + 1)) := Finset.sum_le_sum hJ_int
        _ = (#S_proper : ℝ) * (1 / (2 : ℝ) ^ (k + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_lt : (#S_proper : ℝ) < (2 : ℝ) ^ k := by
      have hcard_S : #S_proper = 2 ^ k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
          Fintype.card_fin]
      have h2k_pos : 0 < 2 ^ k := by positivity
      have hnat : #S_proper < 2 ^ k := by omega
      exact_mod_cast hnat
    have hpos_term : (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1) := by positivity
    calc ∫ W, X W ∂μ
        = ∑ J ∈ S_proper, ∫ W, (H.obstructionCount J ϕ W : ℝ) ∂μ := hint_eq
      _ ≤ (#S_proper : ℝ) * (1 / (2 : ℝ) ^ (k + 1)) := hsum_le
      _ < (2 : ℝ) ^ k * (1 / (2 : ℝ) ^ (k + 1)) := mul_lt_mul_of_pos_right hcard_lt hpos_term
      _ = 1 / 2 := by
          rw [pow_succ]
          field_simp
  have hX_nonneg : ∀ᵐ W ∂μ, 0 ≤ X W :=
    Filter.Eventually.of_forall fun W ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hX_nonneg
    (SampleProbability.integrable_sampleMeasure hm_ub X) 1
  rw [one_mul] at hmarkov
  exact hmarkov.trans_lt hX_int

private noncomputable def edgeInd {k : ℕ} {α : Fin k → Type*} [∀ i, DecidableEq (α i)]
    (e : ∀ i : Fin k, α i) (W : ∀ i : Fin k, Finset (α i)) : ℝ :=
  if ∀ i : Fin k, e i ∈ W i then (1 : ℝ) else 0

private lemma edgeInd_apply {k : ℕ} {α : Fin k → Type*} [∀ i, DecidableEq (α i)]
    (e : ∀ i : Fin k, α i) (W : ∀ i : Fin k, Finset (α i)) :
    edgeInd e W = if ∀ i : Fin k, e i ∈ W i then (1 : ℝ) else 0 := rfl

private lemma memLp_edgeInd {k : ℕ} {α : Fin k → Type*} [∀ i, DecidableEq (α i)]
    {V : ∀ i : Fin k, Finset (α i)} {m : ℕ} (hm_ub : ∀ i : Fin k, m ≤ #(V i))
    (e : ∀ i : Fin k, α i) :
    MemLp (edgeInd e) 2 (SampleProbability.sampleMeasure V m) := by
  have : IsProbabilityMeasure (SampleProbability.sampleMeasure V m) :=
    SampleProbability.isProbabilityMeasure_sampleMeasure hm_ub
  refine MeasureTheory.MemLp.of_bound
    (SampleProbability.integrable_sampleMeasure hm_ub (edgeInd e)).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun W ↦ ?_
  dsimp only [edgeInd]
  split_ifs
  · norm_num
  · norm_num

private lemma edgeInd_sq_eq {k : ℕ} {α : Fin k → Type*} [∀ i, DecidableEq (α i)]
    (e : ∀ i : Fin k, α i) :
    (edgeInd e) ^ 2 = edgeInd e := by
  ext W
  simp only [Pi.pow_apply, edgeInd]
  split_ifs
  · norm_num
  · norm_num

private lemma edgeInd_mul_eq_pair {k : ℕ} {α : Fin k → Type*} [∀ i, DecidableEq (α i)]
    (e₁ e₂ : ∀ i : Fin k, α i) :
    edgeInd e₁ * edgeInd e₂ =
      fun W ↦ if ∀ i : Fin k, e₁ i ∈ W i ∧ e₂ i ∈ W i then (1 : ℝ) else 0 := by
  ext W
  simp only [Pi.mul_apply, edgeInd]
  by_cases h1 : ∀ i : Fin k, e₁ i ∈ W i
  · by_cases h2 : ∀ i : Fin k, e₂ i ∈ W i
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1, forall_and]

private lemma integral_edgeSum {k : ℕ} {α : Fin k → Type*} [∀ i, DecidableEq (α i)]
    {V : ∀ i : Fin k, Finset (α i)} (H : PartiteHypergraph k V)
    {m : ℕ} (hm1 : 1 ≤ m) (hm_ub : ∀ i : Fin k, m ≤ #(V i)) :
    ∫ W, (∑ e ∈ H.edges, edgeInd e W) ∂SampleProbability.sampleMeasure V m =
      H.density * (m : ℝ) ^ k := by
  let μ := SampleProbability.sampleMeasure V m
  have hint_sum : ∫ W, (∑ e ∈ H.edges, edgeInd e W) ∂μ =
      ∑ e ∈ H.edges, ∫ W, edgeInd e W ∂μ :=
    MeasureTheory.integral_finsetSum H.edges
      fun e _ ↦ SampleProbability.integrable_sampleMeasure hm_ub (edgeInd e)
  have hterm : ∀ e ∈ H.edges,
      ∫ W, edgeInd e W ∂μ = (m : ℝ) ^ k / ∏ i : Fin k, (#(V i) : ℝ) := by
    intro e he
    simpa only [edgeInd_apply, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] using
      SampleProbability.integral_edgeIndicator_sampleMeasure hm_ub (H.edges_subset he)
  rw [hint_sum, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hprod_ne : (∏ i : Fin k, (#(V i) : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have hi : 1 ≤ #(V i) := hm1.trans (hm_ub i)
    exact (Nat.cast_pos.mpr hi).ne'
  rw [H.card_edges_eq_density_mul_prod]
  field_simp [hprod_ne]

private lemma cov_edgeInd_self_le {k : ℕ} {α : Fin k → Type*} [∀ i, DecidableEq (α i)]
    {V : ∀ i : Fin k, Finset (α i)} {m : ℕ} (hm_ub : ∀ i : Fin k, m ≤ #(V i))
    (e : ∀ i : Fin k, α i) :
    cov[edgeInd e, edgeInd e; SampleProbability.sampleMeasure V m] ≤
      (SampleProbability.sampleMeasure V m)[edgeInd e] := by
  let μ := SampleProbability.sampleMeasure V m
  have : IsProbabilityMeasure μ := SampleProbability.isProbabilityMeasure_sampleMeasure hm_ub
  have hLp := memLp_edgeInd hm_ub e
  rw [ProbabilityTheory.covariance_self hLp.aemeasurable]
  refine (ProbabilityTheory.variance_le_expectation_sq hLp.aestronglyMeasurable).trans_eq ?_
  rw [edgeInd_sq_eq]

private lemma cov_edgeInd_disjoint_le_zero {k : ℕ} {α : Fin k → Type*}
    [∀ i, DecidableEq (α i)] {V : ∀ i : Fin k, Finset (α i)}
    (H : PartiteHypergraph k V) {m : ℕ} (hm2 : 2 ≤ m) (hm_ub : ∀ i : Fin k, m ≤ #(V i))
    {e f : ∀ i : Fin k, α i} (he : e ∈ H.edges) (hf : f ∈ H.edges)
    (hdisj : agreeFinset e f = ∅) :
    cov[edgeInd e, edgeInd f; SampleProbability.sampleMeasure V m] ≤ 0 := by
  let μ := SampleProbability.sampleMeasure V m
  have : IsProbabilityMeasure μ := SampleProbability.isProbabilityMeasure_sampleMeasure hm_ub
  have hLpe := memLp_edgeInd hm_ub e
  have hLpf := memLp_edgeInd hm_ub f
  rw [ProbabilityTheory.covariance_eq_sub hLpe hLpf, sub_nonpos]
  have he_int : μ[edgeInd e] = ∏ i : Fin k, (m : ℝ) / (#(V i) : ℝ) := by
    simpa only [edgeInd_apply] using
      SampleProbability.integral_edgeIndicator_sampleMeasure hm_ub (H.edges_subset he)
  have hf_int : μ[edgeInd f] = ∏ i : Fin k, (m : ℝ) / (#(V i) : ℝ) := by
    simpa only [edgeInd_apply] using
      SampleProbability.integral_edgeIndicator_sampleMeasure hm_ub (H.edges_subset hf)
  have hef_int : μ[edgeInd e * edgeInd f] =
      ∏ j : Fin k, ((m : ℝ) * ((m : ℝ) - 1)) / ((#(V j) : ℝ) * ((#(V j) : ℝ) - 1)) := by
    rw [edgeInd_mul_eq_pair,
      SampleProbability.integral_pairIndicator_sampleMeasure hm_ub
        (H.edges_subset he) (H.edges_subset hf),
      hdisj]
    simp
  rw [hef_int, he_int, hf_int, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · have hm1R : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hV2 : 2 ≤ #(V j) := hm2.trans (hm_ub j)
    have hV1R : (0 : ℝ) < (#(V j) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (#(V j) : ℝ) := by exact_mod_cast hV2
      linarith
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg m) hm1R)
      (mul_nonneg (Nat.cast_nonneg _) hV1R.le)
  · rw [← sq, div_pow]
    exact mul_sub_one_div_le_sq_div (by omega) (hm_ub j) (hm2.trans (hm_ub j))

private lemma cov_edgeInd_agree_eq_le {k : ℕ} {α : Fin k → Type*}
    [∀ i, DecidableEq (α i)] {V : ∀ i : Fin k, Finset (α i)}
    (H : PartiteHypergraph k V) {m : ℕ} (hm_ub : ∀ i : Fin k, m ≤ #(V i))
    {e f : ∀ i : Fin k, α i} (he : e ∈ H.edges) (hf : f ∈ H.edges)
    {J : Finset (Fin k)} (hJ : agreeFinset e f = J) :
    cov[edgeInd e, edgeInd f; SampleProbability.sampleMeasure V m] ≤
      (SampleProbability.sampleMeasure V m)[edgeInd e] *
        ∏ j ∈ Jᶜ, ((m : ℝ) - 1) / ((#(V j) : ℝ) - 1) := by
  let μ := SampleProbability.sampleMeasure V m
  have : IsProbabilityMeasure μ := SampleProbability.isProbabilityMeasure_sampleMeasure hm_ub
  have hLpe := memLp_edgeInd hm_ub e
  have hLpf := memLp_edgeInd hm_ub f
  rw [ProbabilityTheory.covariance_eq_sub hLpe hLpf]
  have hnonneg_prod : 0 ≤ μ[edgeInd e] * μ[edgeInd f] := by
    refine mul_nonneg (MeasureTheory.integral_nonneg fun W ↦ ?_)
      (MeasureTheory.integral_nonneg fun W ↦ ?_)
    · dsimp only [edgeInd]
      split_ifs
      · norm_num
      · norm_num
    · dsimp only [edgeInd]
      split_ifs
      · norm_num
      · norm_num
  refine (sub_le_self _ hnonneg_prod).trans_eq ?_
  have he_int : μ[edgeInd e] = ∏ i : Fin k, (m : ℝ) / (#(V i) : ℝ) := by
    simpa only [edgeInd_apply] using
      SampleProbability.integral_edgeIndicator_sampleMeasure hm_ub (H.edges_subset he)
  rw [edgeInd_mul_eq_pair,
    SampleProbability.integral_pairIndicator_sampleMeasure hm_ub
      (H.edges_subset he) (H.edges_subset hf),
    hJ, he_int]
  have hsplit : ∀ j ∈ Jᶜ,
      ((m : ℝ) * ((m : ℝ) - 1)) / ((#(V j) : ℝ) * ((#(V j) : ℝ) - 1)) =
        ((m : ℝ) / (#(V j) : ℝ)) * (((m : ℝ) - 1) / ((#(V j) : ℝ) - 1)) := by
    intro j _
    exact (div_mul_div_comm (m : ℝ) (#(V j) : ℝ) ((m : ℝ) - 1) ((#(V j) : ℝ) - 1)).symm
  rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, ← mul_assoc,
    Finset.prod_mul_prod_compl J]

private lemma card_edges_filter_agreeFinset_le {k : ℕ} {α : Fin k → Type*}
    [∀ i, DecidableEq (α i)] {V : ∀ i : Fin k, Finset (α i)}
    (H : PartiteHypergraph k V) {e : ∀ i : Fin k, α i} (he : e ∈ H.edges)
    (J : Finset (Fin k)) :
    #(H.edges.filter fun f ↦ agreeFinset e f = J) ≤ ∏ j ∈ Jᶜ, (#(V j) - 1) := by
  let T : Finset (∀ j : ↥(Jᶜ), α j.1) :=
    Fintype.piFinset fun j : ↥(Jᶜ) ↦ (V j.1).erase (e j.1)
  have hle : #(H.edges.filter fun f ↦ agreeFinset e f = J) ≤ #T := by
    refine Finset.card_le_card_of_injOn (fun f ↦ edgeRestrict Jᶜ f) ?_ ?_
    · intro f hf
      rw [Finset.mem_coe, Finset.mem_filter] at hf
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro j
      dsimp only
      rw [edgeRestrict_apply]
      refine Finset.mem_erase.mpr ⟨?_, H.edges_subset hf.1 j.1⟩
      intro heq
      have hj_mem : j.1 ∈ agreeFinset e f := mem_agreeFinset_iff.mpr heq.symm
      exact (Finset.mem_compl.mp j.2) (hf.2 ▸ hj_mem)
    · intro f₁ hf₁ f₂ hf₂ hrest
      rw [Finset.mem_coe, Finset.mem_filter] at hf₁ hf₂
      funext i
      by_cases hi : i ∈ J
      · have h1 : e i = f₁ i := mem_agreeFinset_iff.mp (hf₁.2.symm ▸ hi)
        have h2 : e i = f₂ i := mem_agreeFinset_iff.mp (hf₂.2.symm ▸ hi)
        exact h1.symm.trans h2
      · have h' := congrFun hrest ⟨i, Finset.mem_compl.mpr hi⟩
        simpa only [edgeRestrict_apply] using h'
  refine hle.trans_eq ?_
  rw [Fintype.card_piFinset, Finset.prod_coe_sort Jᶜ fun j ↦ #((V j).erase (e j))]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.card_erase_of_mem (H.edges_subset he j)

private lemma sum_cov_mid_le {k : ℕ} {α : Fin k → Type*}
    [∀ i, DecidableEq (α i)] {V : ∀ i : Fin k, Finset (α i)}
    (H : PartiteHypergraph k V) {m : ℕ} (hm2 : 2 ≤ m) (hm_ub : ∀ i : Fin k, m ≤ #(V i))
    {e : ∀ i : Fin k, α i} (he : e ∈ H.edges) {J : Finset (Fin k)} (hJne_empty : J ≠ ∅) :
    ∑ f ∈ H.edges.filter fun f ↦ agreeFinset e f = J,
        cov[edgeInd e, edgeInd f; SampleProbability.sampleMeasure V m] ≤
      (SampleProbability.sampleMeasure V m)[edgeInd e] * (m : ℝ) ^ (k - 1) := by
  let μ := SampleProbability.sampleMeasure V m
  let E_J := H.edges.filter fun f ↦ agreeFinset e f = J
  have hterm : ∀ f ∈ E_J, cov[edgeInd e, edgeInd f; μ] ≤
      μ[edgeInd e] * ∏ j ∈ Jᶜ, ((m : ℝ) - 1) / ((#(V j) : ℝ) - 1) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    exact cov_edgeInd_agree_eq_le H hm_ub he hf.1 hf.2
  have hsum_le : ∑ f ∈ E_J, cov[edgeInd e, edgeInd f; μ] ≤
      (#E_J : ℝ) * (μ[edgeInd e] * ∏ j ∈ Jᶜ, ((m : ℝ) - 1) / ((#(V j) : ℝ) - 1)) := by
    calc ∑ f ∈ E_J, cov[edgeInd e, edgeInd f; μ]
        ≤ ∑ _f ∈ E_J, (μ[edgeInd e] * ∏ j ∈ Jᶜ, ((m : ℝ) - 1) / ((#(V j) : ℝ) - 1)) :=
          Finset.sum_le_sum hterm
      _ = (#E_J : ℝ) * (μ[edgeInd e] * ∏ j ∈ Jᶜ, ((m : ℝ) - 1) / ((#(V j) : ℝ) - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hfactor_nonneg : 0 ≤ μ[edgeInd e] * ∏ j ∈ Jᶜ, ((m : ℝ) - 1) / ((#(V j) : ℝ) - 1) := by
    refine mul_nonneg (MeasureTheory.integral_nonneg fun W ↦ ?_)
      (Finset.prod_nonneg fun j _ ↦ ?_)
    · dsimp only [edgeInd]
      split_ifs
      · norm_num
      · norm_num
    · have hm1R : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hV2 : 2 ≤ #(V j) := hm2.trans (hm_ub j)
      have hV1R : (0 : ℝ) ≤ (#(V j) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (#(V j) : ℝ) := by exact_mod_cast hV2
        linarith
      exact div_nonneg hm1R hV1R
  have hcard_R : (#E_J : ℝ) ≤ ∏ j ∈ Jᶜ, ((#(V j) : ℝ) - 1) := by
    have hnat : #E_J ≤ ∏ j ∈ Jᶜ, (#(V j) - 1) := card_edges_filter_agreeFinset_le H he J
    calc (#E_J : ℝ)
        ≤ ((∏ j ∈ Jᶜ, (#(V j) - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      _ = ∏ j ∈ Jᶜ, ((#(V j) : ℝ) - 1) := by
          rw [Nat.cast_prod]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hV1 : 1 ≤ #(V j) := by
            have := hm_ub j
            omega
          rw [Nat.cast_sub hV1, Nat.cast_one]
  have hcancel : (∏ j ∈ Jᶜ, ((#(V j) : ℝ) - 1)) *
      ∏ j ∈ Jᶜ, ((m : ℝ) - 1) / ((#(V j) : ℝ) - 1) = ((m : ℝ) - 1) ^ #Jᶜ := by
    rw [← Finset.prod_mul_distrib]
    have hterm_eq : ∀ j ∈ Jᶜ,
        ((#(V j) : ℝ) - 1) * (((m : ℝ) - 1) / ((#(V j) : ℝ) - 1)) = (m : ℝ) - 1 := by
      intro j _
      have hV2 : 2 ≤ #(V j) := hm2.trans (hm_ub j)
      have hne : ((#(V j) : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ (#(V j) : ℝ) := by exact_mod_cast hV2
        linarith
      field_simp [hne]
    rw [Finset.prod_congr rfl hterm_eq, Finset.prod_const]
  have hpow_le : ((m : ℝ) - 1) ^ #Jᶜ ≤ (m : ℝ) ^ (k - 1) := by
    have hm1R : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hcard_le : #Jᶜ ≤ k - 1 := by
      have hJpos : 1 ≤ #J := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJne_empty)
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    calc ((m : ℝ) - 1) ^ #Jᶜ
        ≤ (m : ℝ) ^ #Jᶜ := pow_le_pow_left₀ hm1R (by linarith) _
      _ ≤ (m : ℝ) ^ (k - 1) := pow_le_pow_right₀ hm_ge1 hcard_le
  have he_nonneg : 0 ≤ μ[edgeInd e] := MeasureTheory.integral_nonneg fun W ↦ by
    dsimp only [edgeInd]
    split_ifs
    · norm_num
    · norm_num
  calc ∑ f ∈ E_J, cov[edgeInd e, edgeInd f; μ]
      ≤ (#E_J : ℝ) * (μ[edgeInd e] * ∏ j ∈ Jᶜ, ((m : ℝ) - 1) / ((#(V j) : ℝ) - 1)) := hsum_le
    _ ≤ (∏ j ∈ Jᶜ, ((#(V j) : ℝ) - 1)) *
          (μ[edgeInd e] * ∏ j ∈ Jᶜ, ((m : ℝ) - 1) / ((#(V j) : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right hcard_R hfactor_nonneg
    _ = μ[edgeInd e] * ((∏ j ∈ Jᶜ, ((#(V j) : ℝ) - 1)) *
          ∏ j ∈ Jᶜ, ((m : ℝ) - 1) / ((#(V j) : ℝ) - 1)) := by ring
    _ = μ[edgeInd e] * ((m : ℝ) - 1) ^ #Jᶜ := by rw [hcancel]
    _ ≤ μ[edgeInd e] * (m : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_left hpow_le he_nonneg

private lemma variance_edgeSum_lt {k : ℕ} {α : Fin k → Type*}
    [∀ i, DecidableEq (α i)] {V : ∀ i : Fin k, Finset (α i)}
    (hk : 2 ≤ k) (H : PartiteHypergraph k V) (hd_pos : 0 < H.density)
    {m : ℕ} (hm2 : 2 ≤ m) (hm_ub : ∀ i : Fin k, m ≤ #(V i)) :
    Var[fun W ↦ ∑ e ∈ H.edges, edgeInd e W; SampleProbability.sampleMeasure V m] <
      (2 : ℝ) ^ k * (m : ℝ) ^ (k - 1) *
        (SampleProbability.sampleMeasure V m)[fun W ↦ ∑ e ∈ H.edges, edgeInd e W] := by
  let μ := SampleProbability.sampleMeasure V m
  have : IsProbabilityMeasure μ := SampleProbability.isProbabilityMeasure_sampleMeasure hm_ub
  have hvar_eq : Var[fun W ↦ ∑ e ∈ H.edges, edgeInd e W; μ] =
      ∑ e ∈ H.edges, ∑ f ∈ H.edges, cov[edgeInd e, edgeInd f; μ] :=
    ProbabilityTheory.variance_fun_sum' fun e _ ↦ memLp_edgeInd hm_ub e
  let S_proper : Finset (Finset (Fin k)) := Finset.univ.erase Finset.univ
  let S_mid : Finset (Finset (Fin k)) := S_proper.erase ∅
  have hne_empty_univ : (∅ : Finset (Fin k)) ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hrow : ∀ e ∈ H.edges, ∑ f ∈ H.edges, cov[edgeInd e, edgeInd f; μ] ≤
      (1 + ((2 : ℝ) ^ k - 2) * (m : ℝ) ^ (k - 1)) * μ[edgeInd e] := by
    intro e he
    let F : Finset (Fin k) → ℝ := fun J ↦
      ∑ f ∈ H.edges.filter fun f ↦ agreeFinset e f = J, cov[edgeInd e, edgeInd f; μ]
    have hfib : ∑ f ∈ H.edges, cov[edgeInd e, edgeInd f; μ] = ∑ J ∈ Finset.univ, F J := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    have hsplit1 : ∑ J ∈ Finset.univ, F J = F Finset.univ + ∑ J ∈ S_proper, F J := by
      rw [← Finset.add_sum_erase _ F (Finset.mem_univ _)]
    have hsplit2 : ∑ J ∈ S_proper, F J = F ∅ + ∑ J ∈ S_mid, F J := by
      have h0mem : (∅ : Finset (Fin k)) ∈ S_proper :=
        Finset.mem_erase.mpr ⟨hne_empty_univ, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase S_proper F h0mem]
    have hF_univ : F Finset.univ ≤ μ[edgeInd e] := by
      have hfilt : (H.edges.filter fun f ↦ agreeFinset e f = Finset.univ) = {e} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hf⟩
          funext i
          exact (mem_agreeFinset_iff.mp (hf.symm ▸ Finset.mem_univ i)).symm
        · rintro rfl
          refine ⟨he, Finset.eq_univ_of_forall fun i ↦ mem_agreeFinset_iff.mpr rfl⟩
      dsimp only [F]
      rw [hfilt, Finset.sum_singleton]
      exact cov_edgeInd_self_le hm_ub e
    have hF_empty : F ∅ ≤ 0 := by
      refine Finset.sum_nonpos fun f hf ↦ ?_
      rw [Finset.mem_filter] at hf
      exact cov_edgeInd_disjoint_le_zero H hm2 hm_ub he hf.1 hf.2
    have hF_mid : ∑ J ∈ S_mid, F J ≤ ((2 : ℝ) ^ k - 2) * (m : ℝ) ^ (k - 1) * μ[edgeInd e] := by
      have hterm_J : ∀ J ∈ S_mid, F J ≤ μ[edgeInd e] * (m : ℝ) ^ (k - 1) := by
        intro J hJ
        exact sum_cov_mid_le H hm2 hm_ub he (Finset.mem_erase.mp hJ).1
      have hcard_mid : (#S_mid : ℝ) = (2 : ℝ) ^ k - 2 := by
        have h0mem : (∅ : Finset (Fin k)) ∈ S_proper :=
          Finset.mem_erase.mpr ⟨hne_empty_univ, Finset.mem_univ _⟩
        have hcard_proper : #S_proper = 2 ^ k - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
            Fintype.card_fin]
        have hcard_nat : #S_mid = 2 ^ k - 2 := by
          rw [Finset.card_erase_of_mem h0mem, hcard_proper]
          omega
        have h2k_ge : 2 ≤ 2 ^ k := by
          have : 4 ≤ 2 ^ k := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
          omega
        calc (#S_mid : ℝ) = ((2 ^ k - 2 : ℕ) : ℝ) := by rw [hcard_nat]
          _ = ((2 ^ k : ℕ) : ℝ) - (2 : ℝ) := by
              rw [Nat.cast_sub h2k_ge]
              norm_num
          _ = (2 : ℝ) ^ k - 2 := by
              push_cast
              rfl
      calc ∑ J ∈ S_mid, F J
          ≤ ∑ _J ∈ S_mid, (μ[edgeInd e] * (m : ℝ) ^ (k - 1)) := Finset.sum_le_sum hterm_J
        _ = (#S_mid : ℝ) * (μ[edgeInd e] * (m : ℝ) ^ (k - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((2 : ℝ) ^ k - 2) * (m : ℝ) ^ (k - 1) * μ[edgeInd e] := by
            rw [hcard_mid]
            ring
    calc ∑ f ∈ H.edges, cov[edgeInd e, edgeInd f; μ]
        = F Finset.univ + (F ∅ + ∑ J ∈ S_mid, F J) := by rw [hfib, hsplit1, hsplit2]
      _ ≤ μ[edgeInd e] + (0 + ((2 : ℝ) ^ k - 2) * (m : ℝ) ^ (k - 1) * μ[edgeInd e]) :=
          add_le_add hF_univ (add_le_add hF_empty hF_mid)
      _ = (1 + ((2 : ℝ) ^ k - 2) * (m : ℝ) ^ (k - 1)) * μ[edgeInd e] := by ring
  have hsum_row : ∑ e ∈ H.edges, ∑ f ∈ H.edges, cov[edgeInd e, edgeInd f; μ] ≤
      (1 + ((2 : ℝ) ^ k - 2) * (m : ℝ) ^ (k - 1)) * ∑ e ∈ H.edges, μ[edgeInd e] := by
    calc ∑ e ∈ H.edges, ∑ f ∈ H.edges, cov[edgeInd e, edgeInd f; μ]
        ≤ ∑ e ∈ H.edges, (1 + ((2 : ℝ) ^ k - 2) * (m : ℝ) ^ (k - 1)) * μ[edgeInd e] :=
          Finset.sum_le_sum hrow
      _ = (1 + ((2 : ℝ) ^ k - 2) * (m : ℝ) ^ (k - 1)) * ∑ e ∈ H.edges, μ[edgeInd e] := by
          rw [← Finset.mul_sum]
  have hY_int : μ[fun W ↦ ∑ e ∈ H.edges, edgeInd e W] = ∑ e ∈ H.edges, μ[edgeInd e] :=
    MeasureTheory.integral_finsetSum H.edges
      fun e _ ↦ SampleProbability.integrable_sampleMeasure hm_ub (edgeInd e)
  have hY_pos : 0 < μ[fun W ↦ ∑ e ∈ H.edges, edgeInd e W] := by
    rw [integral_edgeSum H (by omega) hm_ub]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    exact mul_pos hd_pos (pow_pos hm_pos k)
  have hcoeff_lt :
      1 + ((2 : ℝ) ^ k - 2) * (m : ℝ) ^ (k - 1) < (2 : ℝ) ^ k * (m : ℝ) ^ (k - 1) := by
    have hk1 : 1 ≤ k - 1 := by omega
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hpow_ge : (2 : ℝ) ≤ (m : ℝ) ^ (k - 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (m : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) hm_ge2 1
        _ ≤ (m : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by linarith) hk1
    linarith
  calc Var[fun W ↦ ∑ e ∈ H.edges, edgeInd e W; μ]
      ≤ (1 + ((2 : ℝ) ^ k - 2) * (m : ℝ) ^ (k - 1)) * μ[fun W ↦ ∑ e ∈ H.edges, edgeInd e W] := by
          rw [hvar_eq, hY_int]
          exact hsum_row
    _ < ((2 : ℝ) ^ k * (m : ℝ) ^ (k - 1)) * μ[fun W ↦ ∑ e ∈ H.edges, edgeInd e W] :=
        mul_lt_mul_of_pos_right hcoeff_lt hY_pos
    _ = (2 : ℝ) ^ k * (m : ℝ) ^ (k - 1) * μ[fun W ↦ ∑ e ∈ H.edges, edgeInd e W] := by ring

private lemma meas_edgeSum_lt_half_lt {k : ℕ} {α : Fin k → Type*}
    [∀ i, DecidableEq (α i)] {V : ∀ i : Fin k, Finset (α i)}
    (hk : 2 ≤ k) (H : PartiteHypergraph k V) (hd_pos : 0 < H.density)
    {m : ℕ} (hm2 : 2 ≤ m) (hm_lb : (2 : ℝ) ^ (k + 3) / H.density ≤ (m : ℝ))
    (hm_ub : ∀ i : Fin k, m ≤ #(V i)) :
    (SampleProbability.sampleMeasure V m).real
      {W | (∑ e ∈ H.edges, edgeInd e W) <
        (SampleProbability.sampleMeasure V m)[fun W ↦ ∑ e ∈ H.edges, edgeInd e W] / 2} <
      1 / 2 := by
  let μ := SampleProbability.sampleMeasure V m
  let Y : (∀ i : Fin k, Finset (α i)) → ℝ := fun W ↦ ∑ e ∈ H.edges, edgeInd e W
  have : IsProbabilityMeasure μ := SampleProbability.isProbabilityMeasure_sampleMeasure hm_ub
  have hY_memLp : MemLp Y 2 μ := by
    have hsum : Y = ∑ e ∈ H.edges, edgeInd e := by
      ext W
      simp [Y]
    rw [hsum]
    exact MeasureTheory.memLp_finsetSum' H.edges fun e _ ↦ memLp_edgeInd hm_ub e
  have hY_eq : μ[Y] = H.density * (m : ℝ) ^ k := integral_edgeSum H (by omega) hm_ub
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hY_pos : 0 < μ[Y] := by
    rw [hY_eq]
    exact mul_pos hd_pos (pow_pos hm_pos k)
  have hc_pos : 0 < μ[Y] / 2 := half_pos hY_pos
  have hsub : {W | Y W < μ[Y] / 2} ⊆ {W | μ[Y] / 2 ≤ |Y W - μ[Y]|} := by
    intro W hW
    simp only [Set.mem_ofPred_eq] at hW ⊢
    rw [abs_of_neg (by linarith)]
    linarith
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hY_memLp hc_pos
  have hreal_cheb : μ.real {W | μ[Y] / 2 ≤ |Y W - μ[Y]|} ≤ Var[Y; μ] / (μ[Y] / 2) ^ 2 := by
    rw [measureReal_def]
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    have hdiv_nonneg : 0 ≤ Var[Y; μ] / (μ[Y] / 2) ^ 2 :=
      div_nonneg (ProbabilityTheory.variance_nonneg Y μ) (sq_nonneg _)
    rwa [ENNReal.toReal_ofReal hdiv_nonneg] at htoReal
  have hmono : μ.real {W | Y W < μ[Y] / 2} ≤ μ.real {W | μ[Y] / 2 ≤ |Y W - μ[Y]|} :=
    measureReal_mono hsub
  have hvar_lt := variance_edgeSum_lt hk H hd_pos hm2 hm_ub
  have hmk_split : (m : ℝ) ^ k = (m : ℝ) ^ (k - 1) * (m : ℝ) := by
    have hks : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hks, pow_succ]
  have hden_pos : 0 < (μ[Y] / 2) ^ 2 := sq_pos_of_pos hc_pos
  have hbound : Var[Y; μ] / (μ[Y] / 2) ^ 2 < 1 / 2 := by
    calc Var[Y; μ] / (μ[Y] / 2) ^ 2
        < ((2 : ℝ) ^ k * (m : ℝ) ^ (k - 1) * μ[Y]) / (μ[Y] / 2) ^ 2 :=
          div_lt_div_of_pos_right hvar_lt hden_pos
      _ = (2 : ℝ) ^ (k + 2) * (m : ℝ) ^ (k - 1) / μ[Y] := by
          have hY_ne : μ[Y] ≠ 0 := hY_pos.ne'
          rw [pow_add]
          field_simp [hY_ne]
      _ = (2 : ℝ) ^ (k + 2) / (H.density * (m : ℝ)) := by
          rw [hY_eq, hmk_split]
          have hm_ne : (m : ℝ) ^ (k - 1) ≠ 0 := (pow_pos hm_pos _).ne'
          have hd_ne : H.density ≠ 0 := hd_pos.ne'
          field_simp [hm_ne, hd_ne, hm_pos.ne']
      _ ≤ 1 / 2 := by
          have hprod_ge : (2 : ℝ) ^ (k + 3) ≤ H.density * (m : ℝ) := by
            rwa [div_le_iff₀' hd_pos] at hm_lb
          have hpow3 : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by
            rw [show k + 3 = (k + 2) + 1 from rfl, pow_succ]
            ring
          rw [div_le_div_iff₀ (mul_pos hd_pos hm_pos) (by norm_num)]
          linarith
  exact (hmono.trans hreal_cheb).trans_lt hbound

/-- For `k ≥ 2`, a `k`-partite `k`-uniform hypergraph `H` of density `d > 0`, and a `δ`-bounded
ambient colouring `ϕ` satisfying `2 ^ (k + 3) / d ≤ m ≤ min_i |V_i|` and
`δ j < 1 / (2 ^ (k + 1) * m ^ (2 * k - j))` for every `j < k`, there exist subsets `U i ⊆ V i`
of size `m` such that `H.inducedSub U` has density at least `d / 2` and is rainbow under `ϕ`. -/
theorem exists_inducedSub_rainbow_density_ge_of_isBoundedColoringOn
    {k : ℕ} {α : Fin k → Type*} [∀ i, DecidableEq (α i)] {C : Type*}
    {V : ∀ i : Fin k, Finset (α i)} (hk : 2 ≤ k) (H : PartiteHypergraph k V)
    (hd_pos : 0 < H.density) {δ : Fin k → ℝ} {ϕ : (∀ i : Fin k, α i) → C} {m : ℕ}
    (hm_lb : (2 : ℝ) ^ (k + 3) / H.density ≤ (m : ℝ))
    (hm_ub : ∀ i : Fin k, m ≤ #(V i))
    (hbdd : H.IsBoundedColoringOn δ ϕ)
    (hδ_lt : ∀ j : Fin k, δ j < 1 / ((2 : ℝ) ^ (k + 1) * (m : ℝ) ^ (2 * k - j.1))) :
    ∃ U : ∀ i : Fin k, Finset (α i),
      (∀ i : Fin k, U i ⊆ V i) ∧ (∀ i : Fin k, #(U i) = m) ∧
        H.density / 2 ≤ (H.inducedSub U).density ∧ (H.inducedSub U).IsRainbowOn ϕ := by
  have hm_ge32 : 32 ≤ m := by
    have hd_le1 : H.density ≤ 1 := H.density_le_one
    have hpow_ge : (32 : ℝ) ≤ (2 : ℝ) ^ (k + 3) := by
      have : (5 : ℕ) ≤ k + 3 := by omega
      calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (2 : ℝ) ^ (k + 3) := pow_le_pow_right₀ (by norm_num) this
    have hdiv_ge : (2 : ℝ) ^ (k + 3) ≤ (2 : ℝ) ^ (k + 3) / H.density :=
      le_div_self (by positivity) hd_pos hd_le1
    have h32R : (32 : ℝ) ≤ (m : ℝ) := hpow_ge.trans (hdiv_ge.trans hm_lb)
    exact_mod_cast h32R
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  let μ := SampleProbability.sampleMeasure V m
  have : IsProbabilityMeasure μ := SampleProbability.isProbabilityMeasure_sampleMeasure hm_ub
  let S_proper : Finset (Finset (Fin k)) := Finset.univ.erase Finset.univ
  let X : (∀ i : Fin k, Finset (α i)) → ℝ := fun W ↦
    ∑ J ∈ S_proper, (H.obstructionCount J ϕ W : ℝ)
  let Y : (∀ i : Fin k, Finset (α i)) → ℝ := fun W ↦ ∑ e ∈ H.edges, edgeInd e W
  let A₁ : Set (∀ i : Fin k, Finset (α i)) := {W | 1 ≤ X W}
  let A₂ : Set (∀ i : Fin k, Finset (α i)) := {W | Y W < μ[Y] / 2}
  have hA₁ : μ.real A₁ < 1 / 2 := meas_obstructionSum_ge_one_lt H hm1 hm_ub hbdd hδ_lt
  have hA₂ : μ.real A₂ < 1 / 2 := meas_edgeSum_lt_half_lt hk H hd_pos hm2 hm_lb hm_ub
  have hunion : μ.real (A₁ ∪ A₂) < 1 := by
    have hle : μ.real (A₁ ∪ A₂) ≤ μ.real A₁ + μ.real A₂ := measureReal_union_le A₁ A₂
    linarith
  have hfam_ne : (SampleProbability.sampleFamily V m).Nonempty :=
    SampleProbability.sampleFamily_nonempty_of_le hm_ub
  have hfam_real : μ.real (SampleProbability.sampleFamily V m : Set _) = 1 := by
    rw [measureReal_def]
    dsimp only [μ]
    rw [SampleProbability.sampleMeasure_eq_uniformOn hm_ub,
      ProbabilityTheory.uniformOn_self (SampleProbability.sampleFamily V m).finite_toSet
        (Finset.coe_nonempty.mpr hfam_ne)]
    simp
  have hex : ∃ U ∈ SampleProbability.sampleFamily V m, U ∉ A₁ ∪ A₂ := by
    by_contra hnone
    push Not at hnone
    have hsub : (SampleProbability.sampleFamily V m : Set _) ⊆ A₁ ∪ A₂ := fun W hW ↦ hnone W hW
    have hle := measureReal_mono hsub (μ := μ)
    rw [hfam_real] at hle
    linarith
  obtain ⟨U, hU_mem, hU_not⟩ := hex
  have hU_mem' := SampleProbability.mem_sampleFamily_iff.mp hU_mem
  have hUV : ∀ i : Fin k, U i ⊆ V i := fun i ↦ (hU_mem' i).1
  have hUcard : ∀ i : Fin k, #(U i) = m := fun i ↦ (hU_mem' i).2
  have hXU_lt : X U < 1 := by
    by_contra hge
    push Not at hge
    exact hU_not (Or.inl hge)
  have hYU_ge : μ[Y] / 2 ≤ Y U := by
    by_contra hlt
    push Not at hlt
    exact hU_not (Or.inr hlt)
  have hrain : (H.inducedSub U).IsRainbowOn ϕ :=
    isRainbowOn_of_obstructionSum_lt_one H ϕ U hXU_lt
  have hY_eq_card : Y U = (#(H.inducedSub U).edges : ℝ) := by
    rw [H.inducedSub_edges, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    dsimp only [edgeInd]
    split_ifs
    · simp
    · simp
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hmk_pos : (0 : ℝ) < (m : ℝ) ^ k := pow_pos hm_pos k
  have hprod_U : ∏ i : Fin k, (#(U i) : ℝ) = (m : ℝ) ^ k := by
    have : ∀ i : Fin k, (#(U i) : ℝ) = (m : ℝ) := fun i ↦ by exact_mod_cast hUcard i
    simp [this]
  have hμY : μ[Y] = H.density * (m : ℝ) ^ k := integral_edgeSum H hm1 hm_ub
  have hdens : H.density / 2 ≤ (H.inducedSub U).density := by
    rw [PartiteHypergraph.density_def (H.inducedSub U), hprod_U, ← hY_eq_card,
      le_div_iff₀ hmk_pos]
    rw [hμY] at hYU_ge
    linarith
  exact ⟨U, hUV, hUcard, hdens, hrain⟩

/-- For `k ≥ 2`, a `k`-partite `k`-uniform hypergraph `H` of density `d > 0`, and a `δ`-bounded
edge colouring `ϕ : H.edges → C` satisfying `2 ^ (k + 3) / d ≤ m ≤ min_i |V_i|` and
`δ j < 1 / (2 ^ (k + 1) * m ^ (2 * k - j))` for every `j < k`, there exist subsets `U i ⊆ V i`
of size `m` such that `H.inducedSub U` has density at least `d / 2` and is rainbow under `ϕ`. -/
theorem exists_inducedSub_rainbow_density_ge_of_isBoundedColoring
    {k : ℕ} {α : Fin k → Type*} [∀ i, DecidableEq (α i)] {C : Type*}
    {V : ∀ i : Fin k, Finset (α i)} (hk : 2 ≤ k) (H : PartiteHypergraph k V)
    (hd_pos : 0 < H.density) {δ : Fin k → ℝ} {ϕ : H.edges → C} {m : ℕ}
    (hm_lb : (2 : ℝ) ^ (k + 3) / H.density ≤ (m : ℝ))
    (hm_ub : ∀ i : Fin k, m ≤ #(V i))
    (hbdd : H.IsBoundedColoring δ ϕ)
    (hδ_lt : ∀ j : Fin k, δ j < 1 / ((2 : ℝ) ^ (k + 1) * (m : ℝ) ^ (2 * k - j.1))) :
    ∃ U : ∀ i : Fin k, Finset (α i),
      (∀ i : Fin k, U i ⊆ V i) ∧ (∀ i : Fin k, #(U i) = m) ∧
        H.density / 2 ≤ (H.inducedSub U).density ∧
        ∀ ⦃e₁ e₂ : H.edges⦄, (∀ i : Fin k, e₁.1 i ∈ U i) →
          (∀ i : Fin k, e₂.1 i ∈ U i) → ϕ e₁ = ϕ e₂ → e₁ = e₂ := by
  classical
  obtain ⟨e₀, he₀⟩ := H.density_pos_iff.mp hd_pos
  let c₀ : C := ϕ ⟨e₀, he₀⟩
  let ϕ' : (∀ i : Fin k, α i) → C := fun e ↦ if h : e ∈ H.edges then ϕ ⟨e, h⟩ else c₀
  have hrestr : (fun e : H.edges ↦ ϕ' e.1) = ϕ := by
    funext e
    dsimp only [ϕ']
    split_ifs with h
    · rfl
    · exact (h e.2).elim
  have hbdd' : H.IsBoundedColoringOn δ ϕ' := by
    rw [← H.isBoundedColoring_restrict_iff, hrestr]
    exact hbdd
  obtain ⟨U, hUV, hUcard, hdens, hrain⟩ :=
    H.exists_inducedSub_rainbow_density_ge_of_isBoundedColoringOn
      hk hd_pos hm_lb hm_ub hbdd' hδ_lt
  refine ⟨U, hUV, hUcard, hdens, fun e₁ e₂ he₁ he₂ hcol ↦ Subtype.ext ?_⟩
  have h1 : e₁.1 ∈ (H.inducedSub U).edges := (H.mem_inducedSub_edges_iff U).mpr ⟨e₁.2, he₁⟩
  have h2 : e₂.1 ∈ (H.inducedSub U).edges := (H.mem_inducedSub_edges_iff U).mpr ⟨e₂.2, he₂⟩
  have hcol' : ϕ' e₁.1 = ϕ' e₂.1 := by
    have h1eq : ϕ' e₁.1 = ϕ e₁ := congrFun hrestr e₁
    have h2eq : ϕ' e₂.1 = ϕ e₂ := congrFun hrestr e₂
    rw [h1eq, h2eq, hcol]
  exact (PartiteHypergraph.isRainbowOn_iff.mp hrain) h1 h2 hcol'

end DensityRainbow

end PartiteHypergraph

end Papers.arxiv_2411_16218
