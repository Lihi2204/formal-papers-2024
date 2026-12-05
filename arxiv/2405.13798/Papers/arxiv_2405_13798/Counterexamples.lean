module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Bell, Avinash Mudireddy, Ivan
   Johnson-Eversoll, Soura Dasgupta, Raghu Mudumbai, "Slaves to the Law of Large Numbers: An
   Asymptotic Equipartition Property for Perplexity in Generative Language Models",
   arXiv:2405.13798 (v1), https://arxiv.org/abs/2405.13798. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2405_13798.Defs
public import Papers.arxiv_2405_13798.ToyAndCrossAEP
public import Papers.arxiv_2405_13798.TypicalSets
public import Papers.arxiv_2405_13798.UnEquipartition

import Mathlib.Basic.Real.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Scope-Boundary and Errata Counterexamples (`arXiv:2405.13798v1`)

Concrete `SequentialModel` counterexamples establishing the exact scope boundaries noted in
*Slaves to the Law of Large Numbers: An Asymptotic Equipartition Property for Perplexity in
Generative Language Models* (`arXiv:2405.13798v1`) together with counterexamples to the two
compiled-source discrepancies in `typical_sets.tex`, verified under
standard Lean axioms:

- `exists_dependent_chebyshev_violation`: a two-step dependent `SequentialModel (Fin 5)` whose
  Chebyshev tail at $\alpha = 2$ exceeds $1/4$, proving the auxiliary independent model
  `M.auxIndependent s` is genuinely needed in `auxIndependent_chebyshev` (`theory.tex:147`).
- `prop_newaep_non_converse`: distinct IID binary models `M₁` and `M₂` with normalized total
  variation distance $1 - 2^{-N}$ for every $N$, yet `(M₁.prefixPMF N).toMeasure` assigns
  probability $1$ to `M₂.typicalSet N ε` (`llm_experiment.tex:121`).
- `prop_typical_counterexample_large_eps`: a `SequentialModel (Fin 4)` satisfying every standing
  assumption of `typical_sets.tex:5-64` for $\varepsilon = 10 > \Delta g = 1/5$ whose purged
  typical set retains at least half of all grammatical strings (`typical_sets.tex:55-64`).
- `prop_typical_sign_erratum_counterexample`: an IID `SequentialModel (Fin 4)` satisfying every
  assumption of `typical_sets.tex:5-70` (including $0 < \varepsilon \le \Delta g / 2$) for all
  $n \ge 1$ that strictly violates the sign $-\log_2(\rho) / n$ in `typical_sets.tex:72` for
  $1 \le n \le 6$.

See `README.md#formalization-notes` for full documentation of the two `typical_sets.tex`
errata proved here.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_13798

/-! ### 1. Finite Probability Helpers and Binary Grammatical Dictionaries -/

section Helpers

private def finPMF {k : ℕ} (w : Fin k → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : Fin k, w i = 1) : PMF (Fin k) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (w i)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nn i, hw_sum, ENNReal.ofReal_one]

private lemma finPMF_apply {k : ℕ} (w : Fin k → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : Fin k, w i = 1) (i : Fin k) :
    finPMF w hw_nn hw_sum i = ENNReal.ofReal (w i) := by
  simp [finPMF]

private lemma toReal_finPMF {k : ℕ} (w : Fin k → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : Fin k, w i = 1) (i : Fin k) :
    (finPMF w hw_nn hw_sum i).toReal = w i := by
  rw [finPMF_apply, ENNReal.toReal_ofReal (hw_nn i)]

private lemma entropy_finPMF {k : ℕ} (w : Fin k → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i : Fin k, w i = 1) :
    InformationTheory.pmfEntropyBase 2 (finPMF w hw_nn hw_sum) =
      ∑ i : Fin k, -w i * Real.logb 2 (w i) := by
  rw [← crossEntropyBase2_self, crossEntropyBase2_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [toReal_finPMF]

private lemma logb_two_inv_pow (k : ℕ) : Real.logb 2 (((2 : ℝ) ^ k)⁻¹) = -(k : ℝ) := by
  rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private lemma logDev_sq_pure_zero {k : ℕ} [NeZero k] :
    (logDev (PMF.pure (0 : Fin k))) ^ 2 = 0 := by
  rw [logDev_sq_eq_sum_sub_sq, InformationTheory.pmfEntropyBase_pure]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i = 0
  · subst hi; simp
  · simp [PMF.pure_apply, hi]

private def fin4W (a b c d : ℝ) : Fin 4 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private def binDict (n : ℕ) : Finset (Fin n → Fin 4) :=
  Finset.univ.filter fun y ↦ ∀ k : Fin n, y k = 0 ∨ y k = 1

private lemma mem_binDict_iff {n : ℕ} (y : Fin n → Fin 4) :
    y ∈ binDict n ↔ ∀ k : Fin n, y k = 0 ∨ y k = 1 := by
  simp [binDict]

private lemma card_binDict (n : ℕ) : (binDict n).card = 2 ^ n := by
  let f : (Fin n → Bool) → {y : Fin n → Fin 4 // y ∈ binDict n} :=
    fun b ↦ ⟨fun k ↦ if b k then 1 else 0,
      (mem_binDict_iff _).2 fun k ↦ by cases b k <;> simp⟩
  let g : {y : Fin n → Fin 4 // y ∈ binDict n} → (Fin n → Bool) :=
    fun y k ↦ decide (y.1 k = 1)
  have e : (Fin n → Bool) ≃ {y : Fin n → Fin 4 // y ∈ binDict n} :=
    { toFun := f, invFun := g
      left_inv := fun b ↦ funext fun k ↦ by cases h : b k <;> simp [f, g, h]
      right_inv := fun y ↦ Subtype.ext <| funext fun k ↦ by
        rcases (mem_binDict_iff y.1).1 y.2 k with hk | hk <;> simp [f, g, hk] }
  simpa [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    (Fintype.card_congr e).symm

end Helpers

/-! ### 2. Failure of Dependent Chebyshev Without `auxIndependent` (`theory.tex:147`) -/

section DependentChebyshev

private def twoTierW (a : ℝ) : Fin 5 → ℝ :=
  fun i ↦ if i = 0 then a else (1 - a) / 4

private lemma twoTierW_nonneg {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (i : Fin 5) :
    0 ≤ twoTierW a i := by
  dsimp [twoTierW]; split_ifs <;> linarith

private lemma twoTierW_sum (a : ℝ) : ∑ i : Fin 5, twoTierW a i = 1 := by
  simp only [Fin.sum_univ_five, twoTierW]; norm_num; ring

private def twoTierPMF (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) : PMF (Fin 5) :=
  finPMF (twoTierW a) (twoTierW_nonneg ha0 ha1) (twoTierW_sum a)

private lemma twoTierPMF_apply_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    twoTierPMF a ha0 ha1 0 = ENNReal.ofReal a := by
  dsimp only [twoTierPMF]
  rw [finPMF_apply, twoTierW, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma twoTierPMF_apply_ne {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {i : Fin 5}
    (hi : i ≠ 0) : twoTierPMF a ha0 ha1 i = ENNReal.ofReal ((1 - a) / 4) := by
  dsimp only [twoTierPMF]
  rw [finPMF_apply, twoTierW, ite_eq_right_iff.mpr fun h ↦ absurd h hi]

private lemma twoTierPMF_entropy {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    InformationTheory.pmfEntropyBase 2 (twoTierPMF a ha0 ha1) =
      -a * Real.logb 2 a - (1 - a) * Real.logb 2 ((1 - a) / 4) := by
  dsimp only [twoTierPMF]
  rw [entropy_finPMF, Fin.sum_univ_five]
  simp only [twoTierW]; norm_num; ring

private lemma twoTierPMF_surprisal_sub_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    -Real.logb 2 (twoTierPMF a ha0 ha1 0).toReal -
        InformationTheory.pmfEntropyBase 2 (twoTierPMF a ha0 ha1) =
      -(1 - a) * Real.logb 2 (a / ((1 - a) / 4)) := by
  have hb0 : 0 < (1 - a) / 4 := by linarith
  rw [twoTierPMF_apply_zero ha0 ha1, ENNReal.toReal_ofReal ha0.le,
    twoTierPMF_entropy ha0 ha1, Real.logb_div ha0.ne' hb0.ne']
  ring

private lemma twoTierPMF_surprisal_sub_ne {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {i : Fin 5} (hi : i ≠ 0) :
    -Real.logb 2 (twoTierPMF a ha0 ha1 i).toReal -
        InformationTheory.pmfEntropyBase 2 (twoTierPMF a ha0 ha1) =
      a * Real.logb 2 (a / ((1 - a) / 4)) := by
  have hb0 : 0 < (1 - a) / 4 := by linarith
  rw [twoTierPMF_apply_ne ha0 ha1 hi, ENNReal.toReal_ofReal hb0.le,
    twoTierPMF_entropy ha0 ha1, Real.logb_div ha0.ne' hb0.ne']
  ring

private lemma twoTierPMF_logDev_sq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (logDev (twoTierPMF a ha0 ha1)) ^ 2 =
      a * (1 - a) * (Real.logb 2 (a / ((1 - a) / 4))) ^ 2 := by
  have hb0 : 0 ≤ (1 - a) / 4 := by linarith
  have hs := fun (i : Fin 5) (hi : i ≠ 0) ↦ twoTierPMF_surprisal_sub_ne ha0 ha1 hi
  have hp := fun (i : Fin 5) (hi : i ≠ 0) ↦ twoTierPMF_apply_ne ha0 ha1 hi
  rw [logDev_sq_eq_sum_sub_sq, Fin.sum_univ_five, twoTierPMF_surprisal_sub_zero ha0 ha1,
    hs 1 (by decide), hs 2 (by decide), hs 3 (by decide), hs 4 (by decide),
    twoTierPMF_apply_zero ha0 ha1, hp 1 (by decide), hp 2 (by decide), hp 3 (by decide),
    hp 4 (by decide), ENNReal.toReal_ofReal ha0.le, ENNReal.toReal_ofReal hb0]
  ring

private def chebyP1 : PMF (Fin 5) := twoTierPMF (3 / 16) (by norm_num) (by norm_num)
private def chebyP2 : PMF (Fin 5) := twoTierPMF (7 / 8) (by norm_num) (by norm_num)

private def chebyCounterModel : SequentialModel (Fin 5) where
  nextDist
    | 0, _ => chebyP1
    | 1, pref => if pref 0 = 0 then PMF.pure 0 else chebyP2
    | _ + 2, _ => PMF.pure 0

private lemma cheby_condDistAt_zero (y : Fin 2 → Fin 5) :
    chebyCounterModel.condDistAt y 0 = chebyP1 := by
  rw [SequentialModel.condDistAt_def]; rfl

private lemma cheby_condDistAt_one (y : Fin 2 → Fin 5) :
    chebyCounterModel.condDistAt y 1 = if y 0 = 0 then PMF.pure 0 else chebyP2 := by
  rw [SequentialModel.condDistAt_def]; rfl

private lemma cheby_k1_bounds :
    0 < Real.logb 2 (13 / 12 : ℝ) ∧ Real.logb 2 (13 / 12 : ℝ) < 1 / 2 := by
  refine ⟨Real.logb_pos (by norm_num) (by norm_num), ?_⟩
  have h2 : ((2 : ℕ) : ℝ) * Real.logb 2 (13 / 12 : ℝ) < 1 := by
    rw [← Real.logb_pow, show (13 / 12 : ℝ) ^ 2 = 169 / 144 by norm_num]
    calc Real.logb 2 (169 / 144 : ℝ) < Real.logb 2 2 :=
          Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  norm_num at h2; linarith

private lemma cheby_four_lt_k2 : (4 : ℝ) < Real.logb 2 (28 : ℝ) := by
  have h16 : Real.logb 2 (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
  calc (4 : ℝ) = Real.logb 2 (16 : ℝ) := h16.symm
    _ < Real.logb 2 (28 : ℝ) := Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

private lemma cheby_case_zero (y : Fin 2 → Fin 5) (hy0 : y 0 = 0) (hy1 : y 1 = 0) :
    2 * chebyCounterModel.stringLogDev y <
      |chebyCounterModel.logPerplexity y - chebyCounterModel.empiricalEntropy y| := by
  set K₁ : ℝ := Real.logb 2 (13 / 12 : ℝ)
  have hK₁_pos : 0 < K₁ := cheby_k1_bounds.1
  have hd0 := cheby_condDistAt_zero y
  have hd1 : chebyCounterModel.condDistAt y 1 = PMF.pure 0 := by
    rw [cheby_condDistAt_one, ite_eq_left_iff.mpr fun h ↦ absurd hy0 h]
  have hL1 : Real.logb 2 ((3 / 16 : ℝ) / ((1 - 3 / 16) / 4)) = -K₁ := by
    rw [show ((3 / 16 : ℝ) / ((1 - 3 / 16) / 4)) = (13 / 12 : ℝ)⁻¹ by norm_num, Real.logb_inv]
  have hs0 : -Real.logb 2 (chebyP1 (y 0)).toReal -
      InformationTheory.pmfEntropyBase 2 chebyP1 = (13 / 16 : ℝ) * K₁ := by
    rw [hy0, chebyP1, twoTierPMF_surprisal_sub_zero, hL1]; ring
  have hs1 : -Real.logb 2 ((PMF.pure (0 : Fin 5)) (y 1)).toReal -
      InformationTheory.pmfEntropyBase 2 (PMF.pure (0 : Fin 5)) = 0 := by
    rw [hy1, InformationTheory.pmfEntropyBase_pure]; simp
  have hdiff : chebyCounterModel.logPerplexity y - chebyCounterModel.empiricalEntropy y =
      (13 / 32 : ℝ) * K₁ := by
    rw [SequentialModel.logPerplexity_def, SequentialModel.empiricalEntropy_def,
      Fin.sum_univ_two, Fin.sum_univ_two, hd0, hd1]; linarith
  have hlam : 2 * chebyCounterModel.stringLogDev y = Real.sqrt ((39 / 256 : ℝ) * K₁ ^ 2) := by
    rw [SequentialModel.stringLogDev_def, Fin.sum_univ_two, hd0, hd1, logDev_sq_pure_zero,
      add_zero, chebyP1, twoTierPMF_logDev_sq, hL1]; norm_num; ring_nf
  rw [hlam, hdiff]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  rw [Real.sqrt_lt' (by positivity)]
  nlinarith [sq_pos_of_pos hK₁_pos]

private lemma cheby_case_nonzero (y : Fin 2 → Fin 5) (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    2 * chebyCounterModel.stringLogDev y <
      |chebyCounterModel.logPerplexity y - chebyCounterModel.empiricalEntropy y| := by
  set K₁ : ℝ := Real.logb 2 (13 / 12 : ℝ)
  set K₂ : ℝ := Real.logb 2 (28 : ℝ)
  have hK₁_pos : 0 < K₁ := cheby_k1_bounds.1
  have hK₁_lt : K₁ < 1 / 2 := cheby_k1_bounds.2
  have hK₂_gt : 4 < K₂ := cheby_four_lt_k2
  have hK₁₂ : 8 * K₁ < K₂ := by linarith
  have hd0 := cheby_condDistAt_zero y
  have hd1 : chebyCounterModel.condDistAt y 1 = chebyP2 := by
    rw [cheby_condDistAt_one, ite_eq_right_iff.mpr fun h ↦ absurd h hy0]
  have hL1 : Real.logb 2 ((3 / 16 : ℝ) / ((1 - 3 / 16) / 4)) = -K₁ := by
    rw [show ((3 / 16 : ℝ) / ((1 - 3 / 16) / 4)) = (13 / 12 : ℝ)⁻¹ by norm_num, Real.logb_inv]
  have hL2 : Real.logb 2 ((7 / 8 : ℝ) / ((1 - 7 / 8) / 4)) = K₂ := by
    rw [show ((7 / 8 : ℝ) / ((1 - 7 / 8) / 4)) = (28 : ℝ) by norm_num]
  have hs0 : -Real.logb 2 (chebyP1 (y 0)).toReal -
      InformationTheory.pmfEntropyBase 2 chebyP1 = -(3 / 16 : ℝ) * K₁ := by
    rw [chebyP1, twoTierPMF_surprisal_sub_ne (hi := hy0), hL1]; ring
  have hs1 : -Real.logb 2 (chebyP2 (y 1)).toReal -
      InformationTheory.pmfEntropyBase 2 chebyP2 = (7 / 8 : ℝ) * K₂ := by
    rw [chebyP2, twoTierPMF_surprisal_sub_ne (hi := hy1), hL2]
  have hdiff : chebyCounterModel.logPerplexity y - chebyCounterModel.empiricalEntropy y =
      (1 / 2 : ℝ) * ((7 / 8 : ℝ) * K₂ - (3 / 16 : ℝ) * K₁) := by
    rw [SequentialModel.logPerplexity_def, SequentialModel.empiricalEntropy_def,
      Fin.sum_univ_two, Fin.sum_univ_two, hd0, hd1]; linarith
  have hlam : 2 * chebyCounterModel.stringLogDev y =
      Real.sqrt ((39 / 256 : ℝ) * K₁ ^ 2 + (7 / 64 : ℝ) * K₂ ^ 2) := by
    rw [SequentialModel.stringLogDev_def, Fin.sum_univ_two, hd0, hd1, chebyP1, chebyP2,
      twoTierPMF_logDev_sq, twoTierPMF_logDev_sq, hL1, hL2]; norm_num; ring_nf
  have hrhs_pos : 0 < (1 / 2 : ℝ) * ((7 / 8 : ℝ) * K₂ - (3 / 16 : ℝ) * K₁) := by linarith
  have hK₁_sq : K₁ ^ 2 < (K₂ / 8) ^ 2 := by nlinarith
  have hsq : (39 / 256 : ℝ) * K₁ ^ 2 + (7 / 64 : ℝ) * K₂ ^ 2 <
      ((1 / 2 : ℝ) * ((7 / 8 : ℝ) * K₂ - (3 / 16 : ℝ) * K₁)) ^ 2 := by
    have h1 : (39 / 256 : ℝ) * K₁ ^ 2 + (7 / 64 : ℝ) * K₂ ^ 2 <
        (1831 / 16384 : ℝ) * K₂ ^ 2 := by nlinarith
    have h2 : (109 / 256 : ℝ) * K₂ <
        (1 / 2 : ℝ) * ((7 / 8 : ℝ) * K₂ - (3 / 16 : ℝ) * K₁) := by linarith
    have h3 : ((109 / 256 : ℝ) * K₂) ^ 2 <
        ((1 / 2 : ℝ) * ((7 / 8 : ℝ) * K₂ - (3 / 16 : ℝ) * K₁)) ^ 2 := by nlinarith
    have hK₂_sq : 0 < K₂ ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  rw [hlam, hdiff]
  exact lt_of_lt_of_le ((Real.sqrt_lt' hrhs_pos).2 hsq) (le_abs_self _)

private lemma cheby_tail_gt :
    ENNReal.ofReal (1 / 4 : ℝ) <
      (chebyCounterModel.prefixPMF 2).toMeasure
        {y : Fin 2 → Fin 5 |
          2 * chebyCounterModel.stringLogDev y <
            |chebyCounterModel.logPerplexity y - chebyCounterModel.empiricalEntropy y|} := by
  let E : Finset (Fin 2 → Fin 5) :=
    Finset.univ.filter fun y ↦ (y 0 = 0 ∧ y 1 = 0) ∨ (y 0 ≠ 0 ∧ y 1 ≠ 0)
  have hsub : (E : Set (Fin 2 → Fin 5)) ⊆
      {y : Fin 2 → Fin 5 |
        2 * chebyCounterModel.stringLogDev y <
          |chebyCounterModel.logPerplexity y - chebyCounterModel.empiricalEntropy y|} := by
    intro y hy
    rcases (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact cheby_case_zero y h0 h1
    · exact cheby_case_nonzero y h0 h1
  have hterm : ∀ y ∈ E, (chebyCounterModel.prefixPMF 2 y).toReal =
      if y 0 = 0 then (3 / 16 : ℝ) else (13 / 2048 : ℝ) := by
    intro y hy
    rw [chebyCounterModel.prefixPMF_eq_prod 2 y, Fin.prod_univ_two,
      cheby_condDistAt_zero, cheby_condDistAt_one, ENNReal.toReal_mul]
    rcases (Finset.mem_filter.1 hy).2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, ite_eq_left_iff.mpr fun h ↦ absurd h0 h,
        h0, h1, chebyP1, twoTierPMF_apply_zero, ENNReal.toReal_ofReal (by norm_num)]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
        chebyP1, chebyP2, twoTierPMF_apply_ne (hi := h0), twoTierPMF_apply_ne (hi := h1),
        ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
      norm_num
  have hreal_sum : ∑ y ∈ E, (chebyCounterModel.prefixPMF 2 y).toReal = 37 / 128 := by
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter_add_sum_filter_not E (fun y ↦ y 0 = 0)]
    have hE0 : E.filter (fun y ↦ y 0 = 0) = {![0, 0]} := by
      ext y; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨h, hy0⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
      rcases h with ⟨_, hy1⟩ | ⟨h0, _⟩
      · ext k; fin_cases k <;> simp [hy0, hy1]
      · exact absurd hy0 h0
    have hE1 : E.filter (fun y ↦ ¬y 0 = 0) =
        Finset.univ.filter (fun y : Fin 2 → Fin 5 ↦ y 0 ≠ 0 ∧ y 1 ≠ 0) := by
      ext y; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      exact ⟨fun ⟨h, hy0⟩ ↦ h.elim (fun ⟨h0, _⟩ ↦ absurd h0 hy0) id,
        fun ⟨h0, h1⟩ ↦ ⟨Or.inr ⟨h0, h1⟩, h0⟩⟩
    have hcard1 : (Finset.univ.filter (fun y : Fin 2 → Fin 5 ↦ y 0 ≠ 0 ∧ y 1 ≠ 0)).card = 16 := by
      decide
    rw [hE0, hE1, Finset.sum_singleton]
    simp only [Matrix.cons_val_zero, ↓reduceIte]
    have hconst : ∑ y ∈ Finset.univ.filter (fun y : Fin 2 → Fin 5 ↦ y 0 ≠ 0 ∧ y 1 ≠ 0),
        (if y 0 = 0 then (3 / 16 : ℝ) else (13 / 2048 : ℝ)) =
        ∑ _y ∈ Finset.univ.filter (fun y : Fin 2 → Fin 5 ↦ y 0 ≠ 0 ∧ y 1 ≠ 0),
          (13 / 2048 : ℝ) :=
      Finset.sum_congr rfl fun y hy ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.1 hy).2.1
    rw [hconst, Finset.sum_const, hcard1, nsmul_eq_mul]; norm_num
  have hmeas_E : (chebyCounterModel.prefixPMF 2).toMeasure (E : Set (Fin 2 → Fin 5)) =
      ENNReal.ofReal (37 / 128 : ℝ) := by
    rw [PMF.toMeasure_apply_finset, ← ENNReal.ofReal_toReal (ENNReal.sum_lt_top.2 fun y _ ↦
      (chebyCounterModel.prefixPMF 2).apply_lt_top y).ne,
      ENNReal.toReal_sum fun y _ ↦ (chebyCounterModel.prefixPMF 2).apply_ne_top y, hreal_sum]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [hmeas_E]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

/-- **Scope boundary (`theory.tex:147`)**: the Chebyshev tail bound `\label{eq:cheby}` genuinely
requires the auxiliary independent model `M.auxIndependent s` and fails for general dependent
models `M`. There exists a two-step dependent `SequentialModel (Fin 5)` whose tail at $\alpha = 2$
strictly exceeds $1/4$, while every `M.auxIndependent s` still satisfies the $1/4$ bound. -/
theorem exists_dependent_chebyshev_violation :
    ∃ M : SequentialModel (Fin 5),
      ENNReal.ofReal (1 / 4 : ℝ) <
        (M.prefixPMF 2).toMeasure
          {y : Fin 2 → Fin 5 |
            2 * M.stringLogDev y < |M.logPerplexity y - M.empiricalEntropy y|} ∧
      ∀ s : ℕ → Fin 5,
        ((M.auxIndependent s).prefixPMF 2).toMeasure
          {y : Fin 2 → Fin 5 |
            2 * (M.auxIndependent s).stringLogDev y <
              |(M.auxIndependent s).logPerplexity y -
                (M.auxIndependent s).empiricalEntropy y|} ≤
          ENNReal.ofReal (1 / 4 : ℝ) := by
  refine ⟨chebyCounterModel, cheby_tail_gt, fun s ↦ ?_⟩
  have heq :
      {y : Fin 2 → Fin 5 |
        2 * (chebyCounterModel.auxIndependent s).stringLogDev y <
          |(chebyCounterModel.auxIndependent s).logPerplexity y -
            (chebyCounterModel.auxIndependent s).empiricalEntropy y|} =
        {y : Fin 2 → Fin 5 |
          2 * chebyCounterModel.stringLogDev (takePrefix 2 s) <
            |(chebyCounterModel.auxIndependent s).logPerplexity y -
              chebyCounterModel.empiricalEntropy (takePrefix 2 s)|} := by
    ext y; simp only [Set.mem_ofPred_eq, auxIndependent_stringLogDev_eq,
      auxIndependent_empiricalEntropy_eq]
  rw [heq]
  simpa [show (1 : ℝ) / (2 : ℝ) ^ 2 = 1 / 4 by norm_num] using
    auxIndependent_chebyshev chebyCounterModel s 2 (by norm_num : (0 : ℝ) < 2)

end DependentChebyshev

/-! ### 3. Non-Converse of the Un-Equipartition Property (`llm_experiment.tex:121`) -/

section NonConverse

private lemma bool_uniform_entropy :
    InformationTheory.pmfEntropyBase 2 (PMF.uniformFintype Bool) = 1 := by
  rw [← crossEntropyBase2_self, crossEntropyBase2_def, Fintype.sum_bool]
  simp only [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- **Non-converse (`llm_experiment.tex:121`)**: being typical for a model `M₂` with probability
`1` does not imply being generated by `M₂`. Taking `M₁ = iid (PMF.pure true)` and `M₂ = iid
(uniform Bool)`, `M₁.prefixPMF N ≠ M₂.prefixPMF N` for every `N ≥ 1` with normalized total
variation distance $1 - 2^{-N}$, yet `(M₁.prefixPMF N).toMeasure` assigns mass `1` to
`M₂.typicalSet N ε` for every `N` and `ε > 0`. -/
theorem prop_newaep_non_converse :
    ∃ M₁ M₂ : SequentialModel Bool,
      (∀ N : ℕ, 1 ≤ N → M₁.prefixPMF N ≠ M₂.prefixPMF N) ∧
      (∀ N : ℕ, (1 / 2 : ℝ) *
        MeasureTheory.tvDist (M₁.prefixPMF N).toMeasure (M₂.prefixPMF N).toMeasure =
          1 - (2 : ℝ) ^ (-(N : ℝ))) ∧
      (∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
        (M₁.prefixPMF N).toMeasure (M₂.typicalSet N ε : Set (Fin N → Bool)) = 1) := by
  let M₁ : SequentialModel Bool := SequentialModel.iid (PMF.pure true)
  let M₂ : SequentialModel Bool := SequentialModel.iid (PMF.uniformFintype Bool)
  have hM₁_eq : ∀ N : ℕ, M₁.prefixPMF N = PMF.pure (fun _ : Fin N ↦ true) := by
    intro N; ext y; rw [M₁.prefixPMF_eq_prod]
    by_cases hy : y = fun _ : Fin N ↦ true
    · subst hy; simp [M₁]
    · obtain ⟨k, hk⟩ := not_forall.1 fun h ↦ hy (funext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [M₁, PMF.pure_apply, hk]),
        PMF.pure_apply]
      split_ifs; rfl
  have hM₂_apply : ∀ (N : ℕ) (y : Fin N → Bool), M₂.prefixPMF N y = (2 : ℝ≥0∞)⁻¹ ^ N := by
    intro N y; rw [M₂.prefixPMF_eq_prod]; simp [M₂, PMF.uniformFintype_apply]
  refine ⟨M₁, M₂, ?_, ?_, ?_⟩
  · intro N hN heq
    have hval := congrArg (fun p : PMF (Fin N → Bool) ↦ p (fun _ ↦ false)) heq
    rw [hM₁_eq N, hM₂_apply N, PMF.pure_apply] at hval
    have hne : (fun _ : Fin N ↦ false) ≠ (fun _ : Fin N ↦ true) := fun h ↦ by
      have h0 := congrFun h ⟨0, hN⟩; simp at h0
    split_ifs at hval with h
    · exact absurd h hne
    · exact pow_ne_zero N (ENNReal.inv_ne_zero.2 (by norm_num)) hval.symm
  · intro N
    rw [hM₁_eq N, PMF.toMeasure_pure,
      MeasureTheory.tvDist_dirac_left (fun _ : Fin N ↦ true) (ν := (M₂.prefixPMF N).toMeasure)]
    have hreal : ((M₂.prefixPMF N).toMeasure).real {fun _ : Fin N ↦ true} =
        (2 : ℝ) ^ (-(N : ℝ)) := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        hM₂_apply N, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
        Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
    rw [hreal]; ring
  · intro N ε hε
    have htyp : M₂.typicalSet N ε = Finset.univ := by
      ext y; simp only [M₂.mem_typicalSet_iff, Finset.mem_univ, iff_true]
      refine ⟨by rw [hM₂_apply N]; exact pow_ne_zero N (ENNReal.inv_ne_zero.2 (by norm_num)), ?_⟩
      have heq : M₂.logPerplexity y = M₂.empiricalEntropy y := by
        rw [SequentialModel.logPerplexity_def, SequentialModel.empiricalEntropy_def]
        simp only [M₂, SequentialModel.condDistAt_iid, bool_uniform_entropy,
          PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
          ENNReal.toReal_ofNat, Real.logb_inv,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [heq, sub_self, abs_zero]; exact hε
    rw [htyp, Finset.coe_univ, measure_univ]

end NonConverse

/-! ### 4. Counterexamples to `typical_sets.tex` Errata -/

section TypicalSetErrata

private def largeInitPMF : PMF (Fin 4) :=
  finPMF (fin4W (1 / 4) (1 / 4) (1 / 2) 0)
    (fun i ↦ by fin_cases i <;> dsimp [fin4W] <;> norm_num)
    (by simp only [Fin.sum_univ_four, fin4W]; norm_num)

private def largeLowPMF : PMF (Fin 4) :=
  finPMF (fin4W (15 / 16) (1 / 16) 0 0)
    (fun i ↦ by fin_cases i <;> dsimp [fin4W] <;> norm_num)
    (by simp only [Fin.sum_univ_four, fin4W]; norm_num)

private def largeUnifPMF : PMF (Fin 4) :=
  finPMF (fin4W (1 / 2) (1 / 2) 0 0)
    (fun i ↦ by fin_cases i <;> dsimp [fin4W] <;> norm_num)
    (by simp only [Fin.sum_univ_four, fin4W]; norm_num)

private def largeEpsModel : SequentialModel (Fin 4) where
  nextDist
    | 0, _ => largeInitPMF
    | _ + 1, pref =>
      if pref 0 = 0 then largeLowPMF
      else if pref 0 = 1 then largeUnifPMF
      else PMF.pure 2

private lemma grammaticalRate_binDict {n : ℕ} (hn : 1 ≤ n) :
    grammaticalRate (binDict n) = 1 := by
  rw [grammaticalRate_apply, card_binDict, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    inv_mul_cancel₀ (Nat.cast_pos.2 hn).ne']

private lemma largeEps_grammaticalProb {n : ℕ} (hn : 1 ≤ n) :
    largeEpsModel.grammaticalProb (binDict n) = (1 / 2 : ℝ≥0∞) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
  induction m with
  | zero =>
    rw [SequentialModel.grammaticalProb_apply]
    have hsum : ∑ y ∈ binDict 1, largeEpsModel.prefixPMF 1 y =
        ∑ y : Fin 1 → Fin 4, if y 0 = 0 ∨ y 0 = 1 then largeInitPMF (y 0) else 0 := by
      dsimp only [binDict]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [Fin.forall_fin_one]
      split_ifs with h
      · rw [largeEpsModel.prefixPMF_eq_prod 1 y, Fin.prod_univ_one,
          SequentialModel.condDistAt_def]
        rfl
      · rfl
    have heq := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4))
      (fun y ↦ if y 0 = 0 ∨ y 0 = 1 then largeInitPMF (y 0) else 0)
      (fun a : Fin 4 ↦ if a = 0 ∨ a = 1 then largeInitPMF a else 0) (fun _ ↦ rfl)
    rw [hsum, heq, Fin.sum_univ_four]
    simp only [Fin.isValue, largeInitPMF, finPMF_apply, fin4W]
    norm_num
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  | succ k ih =>
    have hk : 1 ≤ k + 1 := Nat.succ_pos k
    have hstep_sum : ∀ pref ∈ binDict (k + 1),
        (largeEpsModel.nextDist (k + 1) pref 0 + largeEpsModel.nextDist (k + 1) pref 1) = 1 := by
      intro pref hp
      have hp0 := (mem_binDict_iff pref).1 hp 0
      rcases hp0 with h0 | h1
      · dsimp [largeEpsModel]
        split_ifs with h
        · have h15 : largeLowPMF 0 = ENNReal.ofReal (15 / 16) := by
            dsimp only [largeLowPMF]; rw [finPMF_apply]; rfl
          have h1' : largeLowPMF 1 = ENNReal.ofReal (1 / 16) := by
            dsimp only [largeLowPMF]; rw [finPMF_apply]; rfl
          rw [h15, h1', ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
        · exact absurd h0 h
      · dsimp [largeEpsModel]
        split_ifs with h0'
        · exfalso; rw [h1] at h0'; simp at h0'
        · have hu0 : largeUnifPMF 0 = ENNReal.ofReal (1 / 2) := by
            dsimp only [largeUnifPMF]; rw [finPMF_apply]; rfl
          have hu1 : largeUnifPMF 1 = ENNReal.ofReal (1 / 2) := by
            dsimp only [largeUnifPMF]; rw [finPMF_apply]; rfl
          rw [hu0, hu1, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have hsplit : ∀ m : ℕ, ∑ y ∈ binDict m, largeEpsModel.prefixPMF m y =
        ∑ y : Fin m → Fin 4, if y ∈ binDict m then largeEpsModel.prefixPMF m y else 0 :=
      fun m ↦ by dsimp only [binDict]; rw [Finset.sum_filter]; simp_rw [Finset.mem_filter,
        Finset.mem_univ, true_and]
    rw [SequentialModel.grammaticalProb_apply, hsplit (k + 2),
      ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (k + 2) ↦ Fin 4)), Fintype.sum_prod_type_right]
    have hrow : ∀ pref : Fin (k + 1) → Fin 4,
        (∑ a : Fin 4,
          if Fin.snocEquiv (fun _ : Fin (k + 2) ↦ Fin 4) (a, pref) ∈ binDict (k + 2) then
            largeEpsModel.prefixPMF (k + 2)
              (Fin.snocEquiv (fun _ : Fin (k + 2) ↦ Fin 4) (a, pref))
          else 0) =
          if pref ∈ binDict (k + 1) then largeEpsModel.prefixPMF (k + 1) pref else 0 := by
      intro pref
      by_cases hp : pref ∈ binDict (k + 1)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
        have hmem_iff : ∀ a : Fin 4, Fin.snoc pref a ∈ binDict (k + 2) ↔ a = 0 ∨ a = 1 :=
          fun a ↦ by
            rw [mem_binDict_iff]
            refine ⟨fun h ↦ by simpa [Fin.snoc_last] using h (Fin.last (k + 1)), fun ha j ↦ ?_⟩
            exact Fin.lastCases (by simpa using ha)
              (fun i ↦ by simpa using (mem_binDict_iff pref).1 hp i) j
        simp only [Fin.snocEquiv_apply, hmem_iff, Fin.sum_univ_four, Fin.isValue]
        simp only [true_or, or_true, ↓reduceIte]
        have hf2 : ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) := by decide
        have hf3 : ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) := by decide
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf2,
          ite_eq_right_iff.mpr fun h ↦ absurd h hf3, add_zero, add_zero]
        simp only [SequentialModel.prefixPMF_succ_apply, Fin.init_snoc, Fin.snoc_last,
          ← mul_add, hstep_sum pref hp, mul_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hnot : Fin.snocEquiv (fun _ : Fin (k + 2) ↦ Fin 4) (a, pref) ∉ binDict (k + 2) :=
          fun hmem ↦ hp ((mem_binDict_iff pref).2 fun i ↦ by
            simpa [Fin.snocEquiv_apply] using (mem_binDict_iff _).1 hmem i.castSucc)
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    simp_rw [hrow, ← hsplit (k + 1)]
    rw [← SequentialModel.grammaticalProb_apply]
    exact ih hk

private lemma largeInitPMF_entropy :
    InformationTheory.pmfEntropyBase 2 largeInitPMF = 3 / 2 := by
  rw [largeInitPMF, entropy_finPMF, Fin.sum_univ_four]
  simp only [fin4W]
  rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, logb_two_inv_pow 2,
    show (1 / 2 : ℝ) = ((2 : ℝ) ^ (1 : ℕ))⁻¹ by norm_num, logb_two_inv_pow 1]
  norm_num

private lemma largeLowPMF_entropy_lt :
    InformationTheory.pmfEntropyBase 2 largeLowPMF < 23 / 32 := by
  rw [largeLowPMF, entropy_finPMF, Fin.sum_univ_four]
  simp only [fin4W]
  have h15_gt : (7 / 2 : ℝ) < Real.logb 2 (15 : ℝ) := by
    have h2 : (7 : ℝ) < ((2 : ℕ) : ℝ) * Real.logb 2 (15 : ℝ) := by
      rw [← Real.logb_pow, show (15 : ℝ) ^ 2 = 225 by norm_num,
        show (7 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (7 : ℕ)) by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num]
      exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    norm_num at h2; linarith
  have h15_div : Real.logb 2 (15 / 16 : ℝ) = Real.logb 2 (15 : ℝ) - 4 := by
    rw [Real.logb_div (by norm_num) (by norm_num),
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
  have h1_div : Real.logb 2 (1 / 16 : ℝ) = -4 := by
    rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ))⁻¹ by norm_num, logb_two_inv_pow 4]; norm_num
  norm_num; rw [h15_div, h1_div]; linarith

private lemma binDictZero_card {n : ℕ} (hn : 1 ≤ n) :
    2 * ((binDict n).filter fun y ↦ y ⟨0, hn⟩ = 0).card = (binDict n).card := by
  let Z := (binDict n).filter fun y ↦ y ⟨0, hn⟩ = 0
  let O := (binDict n).filter fun y ↦ y ⟨0, hn⟩ = 1
  let flip : (Fin n → Fin 4) → (Fin n → Fin 4) := fun y k ↦
    if k.val = 0 then (if y k = 0 then 1 else 0) else y k
  have hflip_invol : ∀ y ∈ binDict n, flip (flip y) = y := by
    intro y hy; ext k; by_cases hk0 : k.val = 0
    · rcases (mem_binDict_iff y).1 hy k with hk | hk <;> simp [flip, hk0, hk]
    · simp [flip, hk0]
  have hflip_bin : ∀ y ∈ binDict n, flip y ∈ binDict n := by
    intro y hy; refine (mem_binDict_iff _).2 fun k ↦ ?_
    by_cases hk0 : k.val = 0
    · rcases (mem_binDict_iff y).1 hy k with hk | hk <;> simp [flip, hk0, hk]
    · simp only [flip, hk0, ↓reduceIte]; exact (mem_binDict_iff y).1 hy k
  have hbij : Z.card = O.card := Finset.card_nbij' flip flip
    (fun y hy ↦ by
      obtain ⟨hyB, hy0⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_filter.2 ⟨hflip_bin y hyB, by simp [flip, hy0]⟩)
    (fun y hy ↦ by
      obtain ⟨hyB, hy1⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_filter.2 ⟨hflip_bin y hyB, by simp [flip, hy1]⟩)
    (fun y hy ↦ hflip_invol y (Finset.mem_filter.1 hy).1)
    (fun y hy ↦ hflip_invol y (Finset.mem_filter.1 hy).1)
  have hunion : binDict n = Z ∪ O := by
    ext y; simp only [Z, O, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hy ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases (mem_binDict_iff y).1 hy ⟨0, hn⟩ with h0 | h1
    · exact Or.inl ⟨hy, h0⟩
    · exact Or.inr ⟨hy, h1⟩
  have hdisj : Disjoint Z O := Finset.disjoint_left.2 fun y hZ hO ↦ by
    have h0 := (Finset.mem_filter.1 hZ).2; have h1 := (Finset.mem_filter.1 hO).2
    rw [h0] at h1; simp at h1
  calc 2 * Z.card = Z.card + O.card := by rw [two_mul, hbij]
    _ = (Z ∪ O).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = (binDict n).card := congrArg Finset.card hunion.symm

private lemma binDictZero_subset_lowEntropy {n : ℕ} (hn : 10 ≤ n) :
    ((binDict n).filter fun y ↦ y ⟨0, by omega⟩ = 0) ⊆
      largeEpsModel.lowEntropyTypicalSet (binDict n) 10 (1 / 5) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn1
  have hrate1 : grammaticalRate (binDict n) = 1 := grammaticalRate_binDict hn1
  intro y hy
  obtain ⟨hyB, hy0⟩ := Finset.mem_filter.1 hy
  have hk0 : largeEpsModel.condDistAt y ⟨0, hn1⟩ = largeInitPMF := by
    rw [SequentialModel.condDistAt_def]; rfl
  have hk_pos : ∀ k : Fin n, 0 < k.val → largeEpsModel.condDistAt y k = largeLowPMF := by
    intro k hk
    rw [SequentialModel.condDistAt_def]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have haux : ∀ (d : ℕ) (hd : d ≤ n) (hdm : d = m + 1),
        (Fin.take d hd y) ⟨0, by rw [hdm]; exact Nat.zero_lt_succ _⟩ = 0 →
          largeEpsModel.nextDist d (Fin.take d hd y) = largeLowPMF := by
      rintro _ hd rfl h0
      dsimp [largeEpsModel]
      exact ite_eq_left_iff.mpr fun h ↦ absurd h0 h
    exact haux k.val (Nat.le_of_lt k.isLt) hm (by rw [Fin.take_apply]; exact hy0)
  have hnz : largeEpsModel.prefixPMF n y ≠ 0 := by
    rw [largeEpsModel.prefixPMF_ne_zero_iff]
    intro k
    rcases Nat.eq_zero_or_pos k.val with hk | hk
    · have hk' : k = ⟨0, hn1⟩ := Fin.ext hk
      rw [hk', hk0, hy0, largeInitPMF, finPMF_apply, fin4W]; norm_num
    · rw [hk_pos k hk]
      rcases (mem_binDict_iff y).1 hyB k with hk' | hk' <;>
        simp [largeLowPMF, finPMF_apply, fin4W, hk']
  have hstep_bd : ∀ k : Fin n,
      0 ≤ -Real.logb 2 (largeEpsModel.condDistAt y k (y k)).toReal ∧
        -Real.logb 2 (largeEpsModel.condDistAt y k (y k)).toReal ≤ 4 := by
    intro k
    have hp_ge : (1 / 16 : ℝ) ≤ (largeEpsModel.condDistAt y k (y k)).toReal := by
      rcases Nat.eq_zero_or_pos k.val with hk | hk
      · have hk' : k = ⟨0, hn1⟩ := Fin.ext hk
        rw [hk', hk0, hy0, largeInitPMF, toReal_finPMF, fin4W]; norm_num
      · rw [hk_pos k hk]
        rcases (mem_binDict_iff y).1 hyB k with hk' | hk' <;>
          simp [largeLowPMF, toReal_finPMF, fin4W, hk']; norm_num
    have hp_le : (largeEpsModel.condDistAt y k (y k)).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
    refine ⟨neg_nonneg.2 (Real.logb_nonpos (by norm_num) (by linarith) hp_le), ?_⟩
    have hlog4 : Real.logb 2 (1 / 16 : ℝ) = -4 := by
      rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ))⁻¹ by norm_num, logb_two_inv_pow 4]; norm_num
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hp_ge
    linarith
  have hl_nn : 0 ≤ largeEpsModel.logPerplexity y := largeEpsModel.logPerplexity_nonneg y
  have hl_le4 : largeEpsModel.logPerplexity y ≤ 4 := by
    rw [SequentialModel.logPerplexity_def, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    have hsum : ∑ k : Fin n, -Real.logb 2 (largeEpsModel.condDistAt y k (y k)).toReal ≤
        (n : ℝ) * 4 :=
      (Finset.sum_le_sum fun k _ ↦ (hstep_bd k).2).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hn_pos.ne' _)
  have hh_nn : 0 ≤ largeEpsModel.empiricalEntropy y := largeEpsModel.empiricalEntropy_nonneg y
  have hh_le : largeEpsModel.empiricalEntropy y ≤ grammaticalRate (binDict n) - 1 / 5 := by
    rw [hrate1, SequentialModel.empiricalEntropy_def]
    have hsum_ent :
        ∑ k : Fin n, InformationTheory.pmfEntropyBase 2 (largeEpsModel.condDistAt y k) ≤
          3 / 2 + ((n : ℝ) - 1) * (23 / 32) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn1⟩ : Fin n)),
        hk0, largeInitPMF_entropy]
      have hpt : ∀ k ∈ Finset.univ.erase (⟨0, hn1⟩ : Fin n),
          InformationTheory.pmfEntropyBase 2 (largeEpsModel.condDistAt y k) ≤ 23 / 32 := by
        intro k hk
        rw [hk_pos k (Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.1 hk).1 (Fin.ext h))]
        exact largeLowPMF_entropy_lt.le
      have hrest := (Finset.sum_le_sum hpt).trans_eq <| by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]
      linarith
    have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hbound : 3 / 2 + ((n : ℝ) - 1) * (23 / 32) ≤ (n : ℝ) * (4 / 5) := by linarith
    calc (n : ℝ)⁻¹ *
          ∑ k : Fin n, InformationTheory.pmfEntropyBase 2 (largeEpsModel.condDistAt y k)
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (4 / 5)) :=
          mul_le_mul_of_nonneg_left (hsum_ent.trans hbound) (inv_nonneg.2 hn_pos.le)
      _ = 1 - 1 / 5 := by rw [inv_mul_cancel_left₀ hn_pos.ne']; norm_num
  have hdiff_lt : |largeEpsModel.logPerplexity y - largeEpsModel.empiricalEntropy y| < 10 := by
    rw [abs_lt]; constructor <;> linarith
  have hl_purge : largeEpsModel.logPerplexity y ≤ grammaticalRate (binDict n) + 10 / 2 := by
    rw [hrate1]; linarith
  rw [largeEpsModel.mem_lowEntropyTypicalSet_iff, largeEpsModel.mem_purgedTypicalSet_iff']
  exact ⟨⟨hyB, hnz, hdiff_lt, hl_purge⟩, hh_le⟩

/-- **Large-$\varepsilon$ counterexample (`typical_sets.tex:55-64`)**: `prop_typical` requires
$\varepsilon < \Delta g$. For $\varepsilon = 10 > \Delta g = 1/5$, `largeEpsModel` and
$\mathcal{G}(n) = \{0, 1\}^n \subseteq (\mathrm{Fin}\;4)^n$ satisfy every standing assumption of
`typical_sets.tex:5-64` (`g_min = 1`, `p_G = 1/2`, `HasEntropyGap M 𝒢 10 (1/5) (1/2)`) for all
`n ≥ 10`, yet `|\mathcal{P}_{M,G}^n(10)| \ge \frac{1}{2} |\mathcal{G}(n)|`, refuting any
exponential decay $2^{-\gamma n}$ ($\gamma > 0$). -/
theorem prop_typical_counterexample_large_eps :
    ∃ (M : SequentialModel (Fin 4)) (𝒢 : ∀ n : ℕ, Finset (Fin n → Fin 4)),
      (∀ n : ℕ, 𝒢 n = Finset.univ.filter fun y ↦ ∀ k : Fin n, y k = 0 ∨ y k = 1) ∧
      (∀ n : ℕ, (𝒢 n).card = 2 ^ n) ∧
      (∀ n : ℕ, 1 ≤ n → (1 : ℝ) ≤ grammaticalRate (𝒢 n)) ∧
      (∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ≥0∞) ≤ M.grammaticalProb (𝒢 n)) ∧
      HasEntropyGap M 𝒢 10 (1 / 5) (1 / 2) ∧
      (∀ n : ℕ, 10 ≤ n →
        (1 / 2 : ℝ) * ((𝒢 n).card : ℝ) ≤ ((M.purgedTypicalSet (𝒢 n) 10).card : ℝ)) ∧
      (∀ γ : ℝ, 0 < γ → ¬ (∀ᶠ n : ℕ in atTop,
        ((M.purgedTypicalSet (𝒢 n) 10).card : ℝ) / ((𝒢 n).card : ℝ) ≤
          (2 : ℝ) ^ (-(n : ℝ) * γ))) ∧
      ¬ Tendsto (fun n : ℕ ↦ ((M.purgedTypicalSet (𝒢 n) 10).card : ℝ) / ((𝒢 n).card : ℝ))
        atTop (𝓝 0) := by
  have hhalf_card : ∀ n : ℕ, 10 ≤ n →
      (1 / 2 : ℝ) * ((binDict n).card : ℝ) ≤
        ((largeEpsModel.lowEntropyTypicalSet (binDict n) 10 (1 / 5)).card : ℝ) := by
    intro n hn
    have hc : (2 : ℝ) * (((binDict n).filter fun y ↦ y ⟨0, by omega⟩ = 0).card : ℝ) =
        ((binDict n).card : ℝ) := by exact_mod_cast binDictZero_card (by omega)
    have hle : (((binDict n).filter fun y ↦ y ⟨0, by omega⟩ = 0).card : ℝ) ≤
        ((largeEpsModel.lowEntropyTypicalSet (binDict n) 10 (1 / 5)).card : ℝ) :=
      Nat.cast_le.2 (Finset.card_le_card (binDictZero_subset_lowEntropy hn))
    linarith
  have hhalf_purged : ∀ n : ℕ, 10 ≤ n →
      (1 / 2 : ℝ) * ((binDict n).card : ℝ) ≤
        ((largeEpsModel.purgedTypicalSet (binDict n) 10).card : ℝ) := fun n hn ↦
    (hhalf_card n hn).trans (Nat.cast_le.2 (Finset.card_le_card
      (largeEpsModel.lowEntropyTypicalSet_subset _ _ _)))
  have hhalf_ev : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) ≤ ((largeEpsModel.purgedTypicalSet (binDict n) 10).card : ℝ) /
        ((binDict n).card : ℝ) := by
    filter_upwards [eventually_ge_atTop 10] with n hn
    have hG_pos : (0 : ℝ) < ((binDict n).card : ℝ) := by rw [card_binDict]; positivity
    exact (le_div_iff₀ hG_pos).2 (hhalf_purged n hn)
  refine ⟨largeEpsModel, binDict, fun _ ↦ rfl, card_binDict,
    fun _ hn ↦ (grammaticalRate_binDict hn).ge,
    fun _ hn ↦ (largeEps_grammaticalProb hn).ge, ?_, hhalf_purged, ?_, ?_⟩
  · rw [hasEntropyGap_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 10] with n hn
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card
      (largeEpsModel.purgedTypicalSet_subset (binDict n) 10))) (by norm_num)).trans
      (hhalf_card n hn)
  · intro γ hγ hdecay
    have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℝ) * γ)) atTop (𝓝 0) := by
      have hlt : (2 : ℝ) ^ (-γ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.2 hγ)
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one
        (Real.rpow_nonneg (by norm_num) _) hlt).congr fun n ↦ ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) n, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    obtain ⟨n, hn1, hn2, hn3⟩ :=
      (hhalf_ev.and (hdecay.and (hlim (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))).exists
    linarith [Set.mem_Iio.1 hn3]
  · intro htend
    exact absurd (ge_of_tendsto htend hhalf_ev) (by norm_num)

private def errSignPMF : PMF (Fin 4) :=
  finPMF (fin4W (1 / 2) (1 / 2) 0 0)
    (fun i ↦ by fin_cases i <;> dsimp [fin4W] <;> norm_num)
    (by simp only [Fin.sum_univ_four, fin4W]; norm_num)

private lemma errSignPMF_entropy :
    InformationTheory.pmfEntropyBase 2 errSignPMF = 1 := by
  rw [errSignPMF, entropy_finPMF, Fin.sum_univ_four]
  simp only [fin4W]
  rw [show (1 / 2 : ℝ) = ((2 : ℝ) ^ (1 : ℕ))⁻¹ by norm_num, logb_two_inv_pow 1]
  norm_num

/-- **Sign erratum counterexample (`typical_sets.tex:72`)**: the formula
$|\mathcal{P}_{M,G}^n(\varepsilon)| \le |\mathcal{G}(n)| 2^{-n(\Delta g / 2 - \log_2(\rho)/n)}$
in `typical_sets.tex:72` has the wrong sign on $\log_2(\rho) / n$. For the IID model
`iid (1/2, 1/2, 0, 0)` on `Fin 4`, $\mathcal{G}(n) = \mathrm{univ}$, `g_min = 2`, `p_G = 1`,
`Δg = 1`, `ρ = 1/16`, and `ε = 1/2` (satisfying $0 < \varepsilon \le \Delta g / 2$ and
$|l_M - h_M| = 0 \le \Delta g / 2$ for every $n \ge 1$), the `typical_sets.tex:72` upper bound
is strictly violated for all $1 \le n \le 6$ (in fact $1 \le n \le 7$). -/
theorem prop_typical_sign_erratum_counterexample :
    ∃ (M : SequentialModel (Fin 4)) (𝒢 : ∀ n : ℕ, Finset (Fin n → Fin 4)),
      (∀ n : ℕ, 𝒢 n = Finset.univ) ∧
      (∀ n : ℕ, 1 ≤ n → (2 : ℝ) ≤ grammaticalRate (𝒢 n)) ∧
      (∀ n : ℕ, 1 ≤ n → (1 : ℝ≥0∞) ≤ M.grammaticalProb (𝒢 n)) ∧
      HasEntropyGap M 𝒢 (1 / 2) 1 (1 / 16) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ y ∈ M.purgedTypicalSet (𝒢 n) (1 / 2),
        |M.logPerplexity y - M.empiricalEntropy y| ≤ (1 : ℝ) / 2) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ 6 →
        ((𝒢 n).card : ℝ) *
          (2 : ℝ) ^ (-(n : ℝ) * ((1 : ℝ) / 2 - Real.logb 2 (1 / 16 : ℝ) / (n : ℝ))) <
          ((M.purgedTypicalSet (𝒢 n) (1 / 2)).card : ℝ)) := by
  let M : SequentialModel (Fin 4) := SequentialModel.iid errSignPMF
  let 𝒢 : ∀ n : ℕ, Finset (Fin n → Fin 4) := fun _ ↦ Finset.univ
  have hrate : ∀ n : ℕ, 1 ≤ n → grammaticalRate (𝒢 n) = 2 := by
    intro n hn; rw [grammaticalRate_apply]
    have hcard : ((𝒢 n).card : ℝ) = (2 : ℝ) ^ (2 * n) := by
      simp only [𝒢, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      push_cast; rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]
    rw [hcard, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul,
      Nat.cast_ofNat, mul_comm (2 : ℝ) (n : ℝ), inv_mul_cancel_left₀ (Nat.cast_pos.2 hn).ne']
  have hent : ∀ {n : ℕ} (hn : 1 ≤ n) (y : Fin n → Fin 4), M.empiricalEntropy y = 1 := by
    intro n hn y
    simp only [M, SequentialModel.empiricalEntropy_def, SequentialModel.condDistAt_iid,
      errSignPMF_entropy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    exact inv_mul_cancel₀ (Nat.cast_pos.2 hn).ne'
  have hperp : ∀ {n : ℕ} (hn : 1 ≤ n) {y : Fin n → Fin 4},
      y ∈ binDict n → M.logPerplexity y = 1 := by
    intro n hn y hy; rw [SequentialModel.logPerplexity_def]
    have hpt : ∀ k : Fin n, Real.logb 2 (M.condDistAt y k (y k)).toReal = -1 := fun k ↦ by
      rcases (mem_binDict_iff y).1 hy k with hk | hk <;>
        · rw [SequentialModel.condDistAt_iid, hk, errSignPMF, toReal_finPMF, fin4W,
            show (1 / 2 : ℝ) = ((2 : ℝ) ^ (1 : ℕ))⁻¹ by norm_num, logb_two_inv_pow 1]; norm_num
    rw [Finset.sum_congr rfl fun k _ ↦ hpt k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [(Nat.cast_pos.2 hn).ne']
  have hpurged : ∀ n : ℕ, 1 ≤ n → M.purgedTypicalSet (𝒢 n) (1 / 2) = binDict n := by
    intro n hn; ext y; rw [M.mem_purgedTypicalSet_iff', mem_binDict_iff]
    refine ⟨fun ⟨_, hnz, _, _⟩ k ↦ ?_, fun hy ↦ ?_⟩
    · have hk_nz : errSignPMF (y k) ≠ 0 := by
        simpa [M] using (M.prefixPMF_ne_zero_iff n y).1 hnz k
      have hfin4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
      rcases hfin4 (y k) with h0 | h1 | h2 | h3
      · exact Or.inl h0
      · exact Or.inr h1
      · exact absurd (by simp [errSignPMF, finPMF_apply, fin4W, h2]) hk_nz
      · exact absurd (by simp [errSignPMF, finPMF_apply, fin4W, h3]) hk_nz
    · have hnz : M.prefixPMF n y ≠ 0 := (M.prefixPMF_ne_zero_iff n y).2 fun k ↦ by
        rcases hy k with hk | hk <;> simp [M, errSignPMF, finPMF_apply, fin4W, hk]
      refine ⟨Finset.mem_univ y, hnz, ?_, ?_⟩
      · rw [hperp hn ((mem_binDict_iff y).2 hy), hent hn y, sub_self, abs_zero]; norm_num
      · rw [hperp hn ((mem_binDict_iff y).2 hy), hrate n hn]; norm_num
  have hlow : ∀ n : ℕ, 1 ≤ n → M.lowEntropyTypicalSet (𝒢 n) (1 / 2) 1 = binDict n := by
    intro n hn; ext y; rw [M.mem_lowEntropyTypicalSet_iff, hpurged n hn]
    exact ⟨And.left, fun hy ↦ ⟨hy, by rw [hent hn y, hrate n hn]; norm_num⟩⟩
  refine ⟨M, 𝒢, fun _ ↦ rfl, fun n hn ↦ (hrate n hn).ge, ?_, ?_, ?_, ?_⟩
  · intro n _; rw [SequentialModel.grammaticalProb_apply]; simp only [𝒢]
    rw [← (M.prefixPMF n).tsum_coe, tsum_fintype]
  · rw [hasEntropyGap_iff]; refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hpurged n hn, hlow n hn, card_binDict]
    have hpos : (0 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · intro n hn y hy; rw [hpurged n hn] at hy
    rw [hperp hn hy, hent hn y, sub_self, abs_zero]; norm_num
  · intro n hn1 hn6; rw [hpurged n hn1, card_binDict]
    have hlog16 : Real.logb 2 (1 / 16 : ℝ) = -4 := by
      rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ))⁻¹ by norm_num, logb_two_inv_pow 4]; norm_num
    have hcardG : ((𝒢 n).card : ℝ) = (2 : ℝ) ^ (2 * (n : ℝ)) := by
      simp only [𝒢, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_natCast ((2 : ℝ) ^ (2 : ℝ)) n, ← Real.rpow_mul (by norm_num)]
    have hrhs : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by push_cast; rw [Real.rpow_natCast]
    rw [hlog16, hcardG, hrhs, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    have hn_pos : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn1).ne'
    have hn_le : (n : ℝ) ≤ 6 := by exact_mod_cast hn6
    have hexp : 2 * (n : ℝ) + -(n : ℝ) * ((1 : ℝ) / 2 - -4 / (n : ℝ)) =
        (3 : ℝ) * (n : ℝ) / 2 - 4 := by field_simp [hn_pos]; ring
    rw [hexp]; linarith

end TypicalSetErrata

end Papers.arxiv_2405_13798

end
