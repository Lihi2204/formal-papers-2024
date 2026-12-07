module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v2, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Uniform `r`-Subset Measure (`arXiv:2411.00979`)

Constructs the canonical uniform `r`-subset distribution `unifSubsetMeasure K r` on
`Finset.powersetCard r (Finset.Icc 1 K)` (`main.tex:566, 949`) using Mathlib's
`Measure.uniformOfFinset`, defines the per-index selection weights `subsetWeight`, and verifies
marginal inclusion probabilities (`unifSubsetMeasure_real_mem`) and weight expectations
(`integral_unifSubset_weight`).

## Main declarations

- `subsetWeight`, `subsetWeight_apply`, `subsetWeight_nonneg`, `subsetWeight_le_one`,
  `subsetWeight_measurable`: per-index empirical subset selection weight `1 / |S ω|` on `S ω` and
  `0` elsewhere, with nonnegativity, unit bound, and comap measurability.
- `unifSubsetMeasure`, `isProbabilityMeasure_unifSubsetMeasure`,
  `ae_mem_powersetCard_unifSubset`, `unifSubsetMeasure_real_mem`, `integral_unifSubset_weight`:
  uniform `r`-subset measure on `Finset.Icc 1 K` achieving marginal probability `r / K` and weight
  expectation `K⁻¹`.

## Source correspondence (`arXiv:2411.00979v2`)

Read against `main.tex` (lines 558–566, 949, 965–967).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2411_00979

section UniformSubsetBasic

variable {Ω : Type*}

/-- Per-index empirical subset selection weight `1 / |S ω|` if `i ∈ S ω`, else `0`. -/
@[expose] noncomputable def subsetWeight (S : Ω → Finset ℕ) (i : ℕ) (ω : Ω) : ℝ :=
  if i ∈ S ω then ((S ω).card : ℝ)⁻¹ else 0

@[grind =]
theorem subsetWeight_apply (S : Ω → Finset ℕ) (i : ℕ) (ω : Ω) :
    subsetWeight S i ω = if i ∈ S ω then ((S ω).card : ℝ)⁻¹ else 0 := rfl

theorem subsetWeight_nonneg (S : Ω → Finset ℕ) (i : ℕ) (ω : Ω) :
    0 ≤ subsetWeight S i ω := by
  dsimp only [subsetWeight]; split_ifs <;> positivity

theorem subsetWeight_le_one (S : Ω → Finset ℕ) (i : ℕ) (ω : Ω) :
    subsetWeight S i ω ≤ 1 := by
  dsimp only [subsetWeight]; split_ifs with hi
  · rcases eq_or_ne (S ω).card 0 with hc | hc
    · rw [Finset.card_eq_zero.mp hc] at hi; simp at hi
    · have hge : (1 : ℝ) ≤ (S ω).card := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hc)
      exact inv_le_one_of_one_le₀ hge
  · exact zero_le_one

lemma subsetWeight_measurable (S : Ω → Finset ℕ) (i : ℕ) :
    Measurable[MeasurableSpace.comap S inferInstance] (subsetWeight S i) := by
  change Measurable[MeasurableSpace.comap S inferInstance]
    ((fun s : Finset ℕ ↦ if i ∈ s then (s.card : ℝ)⁻¹ else 0) ∘ S)
  exact Measurable.comp Measurable.of_discrete (comap_measurable S)

/-- Canonical uniform measure on `r`-element subsets of `{1, ..., K}` (`main.tex:566, 949`). -/
@[expose] noncomputable def unifSubsetMeasure (K r : ℕ) : Measure (Finset ℕ) :=
  Measure.uniformOfFinset (Finset.powersetCard r (Finset.Icc 1 K))

/-- For `r ≤ K`, `unifSubsetMeasure K r` is a probability measure on `Finset ℕ`. -/
theorem isProbabilityMeasure_unifSubsetMeasure {K r : ℕ} (hrK : r ≤ K) :
    IsProbabilityMeasure (unifSubsetMeasure K r) := by
  have hcard : (Finset.powersetCard r (Finset.Icc 1 K)).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa [Nat.card_Icc] using hrK)
  refine ⟨?_⟩
  unfold unifSubsetMeasure
  rw [Measure.uniformOfFinset_apply]
  have hne : ((Finset.powersetCard r (Finset.Icc 1 K)).card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard.card_pos.ne'
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self hne (ENNReal.natCast_ne_top _)

/-- Almost every subset under `unifSubsetMeasure K r` belongs to
`Finset.powersetCard r (Finset.Icc 1 K)`. -/
lemma ae_mem_powersetCard_unifSubset {K r : ℕ} :
    ∀ᵐ s ∂(unifSubsetMeasure K r), s ∈ Finset.powersetCard r (Finset.Icc 1 K) := by
  rw [ae_iff]
  unfold unifSubsetMeasure
  rw [Measure.uniformOfFinset_apply]
  simp [Finset.filter_false_of_mem]

private lemma powersetCard_Icc_filter_card_eq {K r : ℕ}
    {i : ℕ} (hi : i ∈ Finset.Icc 1 K) :
    K * ((Finset.powersetCard r (Finset.Icc 1 K)).filter (i ∈ ·)).card =
      r * (Finset.powersetCard r (Finset.Icc 1 K)).card := by
  let P := Finset.powersetCard r (Finset.Icc 1 K)
  have h_const : ∀ j ∈ Finset.Icc 1 K,
      (P.filter (i ∈ ·)).card = (P.filter (j ∈ ·)).card := fun j hj ↦ by
    let σ := Equiv.swap i j
    have hP_map : ∀ {s : Finset ℕ}, s ∈ P → s.map σ.toEmbedding ∈ P := fun {s} hs ↦ by
      simp only [Finset.mem_powersetCard, P] at hs ⊢
      refine ⟨fun y hy ↦ ?_, by simpa using hs.2⟩
      rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
      dsimp only [Equiv.toEmbedding_apply, σ]
      rcases eq_or_ne x i with rfl | hxi
      · simpa using hj
      · rcases eq_or_ne x j with rfl | hxj
        · simpa using hi
        · simpa [Equiv.swap_apply_of_ne_of_ne hxi hxj] using hs.1 hx
    refine Finset.card_bij (fun s _ ↦ s.map σ.toEmbedding) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨hP_map hs.1, Finset.mem_map.mpr ⟨i, hs.2, by simp [σ]⟩⟩
    · intro s₁ _ s₂ _ heq
      ext x
      have hx : σ x ∈ s₁.map σ.toEmbedding ↔ σ x ∈ s₂.map σ.toEmbedding := by rw [heq]
      simpa using hx
    · intro t ht
      rw [Finset.mem_filter] at ht
      refine ⟨t.map σ.toEmbedding, Finset.mem_filter.mpr
        ⟨hP_map ht.1, Finset.mem_map.mpr ⟨j, ht.2, by simp [σ]⟩⟩, ?_⟩
      ext x; simp [σ]
  have hsum : ∑ j ∈ Finset.Icc 1 K, (P.filter (j ∈ ·)).card = r * P.card := by
    have h1 : ∀ j ∈ Finset.Icc 1 K,
        (P.filter (j ∈ ·)).card = ∑ s ∈ P, if j ∈ s then 1 else 0 := fun j _ ↦ by
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    calc
      ∑ s ∈ P, ∑ j ∈ Finset.Icc 1 K, (if j ∈ s then 1 else 0) =
          ∑ s ∈ P, s.card := Finset.sum_congr rfl fun s hs ↦ by
        have hs' := (Finset.mem_powersetCard.mp hs).1
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs']
      _ = r * P.card := by
        rw [Finset.sum_congr rfl fun s hs ↦ (Finset.mem_powersetCard.mp hs).2,
          Finset.sum_const, smul_eq_mul, mul_comm]
  have hK_eq : ∑ j ∈ Finset.Icc 1 K, (P.filter (j ∈ ·)).card =
      K * (P.filter (i ∈ ·)).card := by
    rw [Finset.sum_congr rfl fun j hj ↦ (h_const j hj).symm, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  linarith

/-- Uniform `r`-subset marginal inclusion probability: for `1 ≤ r ≤ K` and `i ∈ Finset.Icc 1 K`,
`(unifSubsetMeasure K r).real {s | i ∈ s} = (r : ℝ) / (K : ℝ)`. -/
theorem unifSubsetMeasure_real_mem {K r : ℕ} (hr : 1 ≤ r) (hrK : r ≤ K)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 K) :
    (unifSubsetMeasure K r).real { s | i ∈ s } = (r : ℝ) / (K : ℝ) := by
  let P := Finset.powersetCard r (Finset.Icc 1 K)
  have hP_ne : P.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa [Nat.card_Icc] using hrK)
  have hP_pos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP_ne.card_pos
  have hK_pos : (0 : ℝ) < K := by have := (Finset.mem_Icc.mp hi).1; exact_mod_cast by omega
  rw [Measure.real]
  unfold unifSubsetMeasure
  rw [Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  have heq : (K : ℝ) * (((Finset.powersetCard r (Finset.Icc 1 K)).filter (· ∈ { s | i ∈ s })).card :
      ℝ) = (r : ℝ) * ((Finset.powersetCard r (Finset.Icc 1 K)).card : ℝ) := by
    have h := powersetCard_Icc_filter_card_eq (r := r) hi
    have hflt : (Finset.powersetCard r (Finset.Icc 1 K)).filter (· ∈ { s | i ∈ s }) =
        (Finset.powersetCard r (Finset.Icc 1 K)).filter (i ∈ ·) := by
      ext s; simp only [Finset.mem_filter, Set.mem_ofPred_eq]
    rw [hflt]; exact_mod_cast h
  have hP_pos' : (0 : ℝ) < (Finset.powersetCard r (Finset.Icc 1 K)).card := hP_pos
  rw [div_eq_div_iff hP_pos'.ne' hK_pos.ne', mul_comm _ (K : ℝ)]
  convert heq

/-- For `1 ≤ r ≤ K` and `i ∈ Finset.Icc 1 K`,
`∫ s, (if i ∈ s then (s.card : ℝ)⁻¹ else 0) ∂(unifSubsetMeasure K r) = (K : ℝ)⁻¹`. -/
theorem integral_unifSubset_weight {K r : ℕ} (hr : 1 ≤ r) (hrK : r ≤ K)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 K) :
    ∫ s, (if i ∈ s then (s.card : ℝ)⁻¹ else 0) ∂(unifSubsetMeasure K r) = (K : ℝ)⁻¹ := by
  have := isProbabilityMeasure_unifSubsetMeasure hrK
  have hae : (fun s : Finset ℕ ↦ if i ∈ s then (s.card : ℝ)⁻¹ else 0) =ᵐ[unifSubsetMeasure K r]
      Set.indicator { s | i ∈ s } (fun _ ↦ (r : ℝ)⁻¹) := by
    filter_upwards [ae_mem_powersetCard_unifSubset] with s hs
    have hcard := (Finset.mem_powersetCard.mp hs).2
    by_cases his : i ∈ s <;> simp [his, hcard]
  have hm : MeasurableSet { s : Finset ℕ | i ∈ s } := MeasurableSet.of_discrete
  rw [integral_congr_ae hae, integral_indicator_const _ hm, smul_eq_mul,
    unifSubsetMeasure_real_mem hr hrK hi]
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hK_ne : (K : ℝ) ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; exact_mod_cast by omega
  field_simp [hr_ne, hK_ne]

end UniformSubsetBasic

end Papers.arxiv_2411_00979
