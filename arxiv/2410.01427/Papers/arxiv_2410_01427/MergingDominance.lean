module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Regularized e-processes:
   Anytime valid inference with knowledge-based efficiency gains", arXiv:2410.01427 (v2),
   https://arxiv.org/abs/2410.01427, DOI: https://doi.org/10.3150/25-bej1939. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01427.DecisionRisk
public import Papers.arxiv_2410_01427.PriorModels
public import Papers.arxiv_2410_01427.REMerging

import PaperLib.Statistics.Sequential.ConfidenceSequence
import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Convex Credal Counterexample to Unqualified RE-Merging Dominance and Joint Sequential Witness

Explicit convex non-singleton credal set counterexample on `Fin 3` for Proposition 3, separating
witnesses for optimal IM actions and RE-merging predicates,
and the joint intended-domain sequential main-theorem witness on `ℝ × (ℕ → Bool)`
(`arXiv:2410.01427v2`).

## Main declarations

- `Papers.arxiv_2410_01427.exists_finThree_counterexample_reMerging`.
- `Papers.arxiv_2410_01427.exists_nontrivial_decision_and_merger_witnesses`,
  `Papers.arxiv_2410_01427.exists_nontrivial_joint_regVille_validity_decision_witness`.

## Source correspondence

Reference: `imeval.tex` (`arXiv:2410.01427v2`):
- `\label{prop:dominates}`,
  `\label{thm:imdec}`: `exists_finThree_counterexample_reMerging`,
  `exists_nontrivial_decision_and_merger_witnesses`,
  `exists_nontrivial_joint_regVille_validity_decision_witness`.

## Formalization notes

See `Papers/arxiv_2410_01427/README.md` (`## Formalization Notes`, Proposition 3 /
`\label{prop:dominates}`): convex non-singleton credal set counterexample on `Fin 3`
(`exists_finThree_counterexample_reMerging`).
-/

public section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_01427

private noncomputable def decCoin (p : unitInterval) : Measure Bool :=
  bernoulliMeasure true false p
private instance instIsProbabilityMeasureDecCoin (p : unitInterval) :
    IsProbabilityMeasure (decCoin p) := by dsimp [decCoin]; infer_instance
private lemma decCoin_singleton_true (p : unitInterval) :
    decCoin p {true} = ENNReal.ofReal (p : ℝ) := by
  rw [← ofReal_measureReal (measure_ne_top _ _), decCoin,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
private lemma decCoin_singleton_false (p : unitInterval) :
    decCoin p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [← ofReal_measureReal (measure_ne_top _ _), decCoin,
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
private lemma integral_decCoin (p : unitInterval) (g : Bool → ℝ) :
    ∫ b, g b ∂(decCoin p) = (p : ℝ) * g true + (1 - (p : ℝ)) * g false := by
  simp only [decCoin, integral_bernoulliMeasure, smul_eq_mul]
private lemma lintegral_decCoin (p : unitInterval) (g : Bool → ℝ≥0∞) :
    ∫⁻ b, g b ∂(decCoin p) =
      ENNReal.ofReal (p : ℝ) * g true + ENNReal.ofReal (1 - (p : ℝ)) * g false := by
  rw [lintegral_fintype, Fintype.sum_bool, decCoin_singleton_true, decCoin_singleton_false,
    mul_comm (g true), mul_comm (g false)]

section REMergingCounterexampleAndRepair

private lemma isProb_two_dirac {α : Type*} [MeasurableSpace α] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (x y : α) :
    IsProbabilityMeasure
      (ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y) :=
  ⟨by simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one];
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩

private lemma ofReal_lin_comb {a x b y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hb : 0 ≤ b) (hy : 0 ≤ y) :
    ENNReal.ofReal a * ENNReal.ofReal x + ENNReal.ofReal b * ENNReal.ofReal y =
      ENNReal.ofReal (a * x + b * y) := by
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_add (mul_nonneg ha hx) (mul_nonneg hb hy)]

private noncomputable def fin3Q₁ : Measure (Fin 3) :=
  ENNReal.ofReal (3 / 4) • Measure.dirac 0 + ENNReal.ofReal (1 / 4) • Measure.dirac 2
private noncomputable def fin3Q₂ : Measure (Fin 3) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 1
private def fin3Credal : Set (Measure (Fin 3)) :=
  {Q | ∃ t ∈ Set.Icc (0 : ℝ) 1, Q = ENNReal.ofReal (1 - t) • fin3Q₁ + ENNReal.ofReal t • fin3Q₂}
private noncomputable def fin3Reg (i : Fin 3) : ℝ≥0∞ :=
  if i = 0 then ENNReal.ofReal (1 / 2)
  else if i = 1 then ENNReal.ofReal (3 / 2) else ENNReal.ofReal 2
private noncomputable def fin3Merger (r e : ℝ≥0∞) : ℝ≥0∞ :=
  if r = ENNReal.ofReal 2 ∧ 1 ≤ e then ENNReal.ofReal (5 / 2) * e else r * e

private lemma fin3_isREMerging :
    IsREMerging (fun _ : Fin 3 ↦ decCoin ⟨1 / 2, by norm_num, by norm_num⟩)
      fin3Credal fin3Reg fin3Merger := by
  have h25 : ENNReal.ofReal 2 ≤ ENNReal.ofReal (5 / 2) := ENNReal.ofReal_le_ofReal (by norm_num)
  rw [isREMerging_iff, isSovereignMerger_iff]
  refine ⟨fun r e _ _ he ↦ ?_, fun E hE ↦ iSup₂_le fun Q ⟨t, ht, hQeq⟩ ↦ ?_⟩
  · dsimp only [fin3Merger]; split_ifs with h
    · rw [h.1]; exact h25.trans (le_mul_of_one_le_right' he)
    · exact le_mul_of_one_le_right' he
  · let P : Fin 3 → Measure Bool := fun _ ↦ decCoin ⟨1 / 2, by norm_num, by norm_num⟩
    have hm_le : ∀ e : ℝ≥0∞, fin3Merger (ENNReal.ofReal 2) e ≤ ENNReal.ofReal (5 / 2) * e :=
      fun e ↦ by dsimp only [fin3Merger]; split_ifs <;> [exact le_rfl; gcongr]
    have hI : ∀ θ : Fin 3, (∫⁻ z, fin3Merger (fin3Reg θ) (ENNReal.ofReal (E θ z)) ∂(P θ)) ≤
        if θ = 0 then ENNReal.ofReal (1 / 2)
        else if θ = 1 then ENNReal.ofReal (3 / 2) else ENNReal.ofReal (5 / 2) := fun θ ↦ by
      have hint_le : ∫⁻ z, ENNReal.ofReal (E θ z) ∂(P θ) ≤ 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hE θ).integrable (hE θ).ae_nonneg]
        exact ENNReal.ofReal_le_one.mpr (hE θ).integral_le_one
      fin_cases θ
      · have hm0 : ∀ e, fin3Merger (fin3Reg 0) e = ENNReal.ofReal (1 / 2) * e := fun e ↦ by
          have hne : ENNReal.ofReal (1 / 2) ≠ ENNReal.ofReal 2 := by
            rw [ne_eq, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)]; norm_num
          exact ite_eq_right (fun h : _ ∧ 1 ≤ e ↦ hne h.1)
        change (∫⁻ z, fin3Merger (fin3Reg 0) (ENNReal.ofReal (E 0 z)) ∂(P 0)) ≤ _
        simp_rw [hm0]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact (mul_le_mul_right hint_le _).trans_eq (mul_one _)
      · have hm1 : ∀ e, fin3Merger (fin3Reg 1) e = ENNReal.ofReal (3 / 2) * e := fun e ↦ by
          have hne : ENNReal.ofReal (3 / 2) ≠ ENNReal.ofReal 2 := by
            rw [ne_eq, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)]; norm_num
          exact ite_eq_right (fun h : _ ∧ 1 ≤ e ↦ hne h.1)
        change (∫⁻ z, fin3Merger (fin3Reg 1) (ENNReal.ofReal (E 1 z)) ∂(P 1)) ≤ _
        simp_rw [hm1]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact (mul_le_mul_right hint_le _).trans_eq (mul_one _)
      · refine (lintegral_mono fun _ ↦ hm_le _).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact (mul_le_mul_right hint_le _).trans_eq (mul_one _)
    have hQ₁_le : ∫⁻ θ, (∫⁻ z, fin3Merger (fin3Reg θ) (ENNReal.ofReal (E θ z)) ∂(P θ)) ∂fin3Q₁ ≤
        1 := by
      refine (lintegral_mono hI).trans ?_; simp only [fin3Q₁, lintegral_add_measure,
        lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      rw [ofReal_lin_comb (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    have hQ₂_le : ∫⁻ θ, (∫⁻ z, fin3Merger (fin3Reg θ) (ENNReal.ofReal (E θ z)) ∂(P θ)) ∂fin3Q₂ ≤
        1 := by
      refine (lintegral_mono hI).trans ?_; simp only [fin3Q₂, lintegral_add_measure,
        lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      rw [ofReal_lin_comb (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
    rw [hQeq, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
      smul_eq_mul]
    calc ENNReal.ofReal (1 - t) * _ + ENNReal.ofReal t * _
        ≤ ENNReal.ofReal (1 - t) * 1 + ENNReal.ofReal t * 1 := by gcongr
      _ = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel,
          ENNReal.ofReal_one]

/-- **Non-Singleton Credal `Fin 3` Counterexample to Product-Merger Dominance**: over a
convex nonempty credal set `𝒬` of probability measures on `Fin 3` with an admissible nontrivial
regularizer `ρ`, there exists an RE-merging function `m` that `StrictWeaklyDominatesUnitEVar`-
and `StrictWeaklyDominatesExistsEVar`-dominates `(· * ·)`. -/
theorem exists_finThree_counterexample_reMerging :
    ∃ (P : Fin 3 → Measure Bool) (𝒬 : Set (Measure (Fin 3))) (ρ : Fin 3 → ℝ≥0∞)
      (m : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞) (Q₁ Q₂ : Measure (Fin 3)),
      𝒬.Nonempty ∧ (∀ Q ∈ 𝒬, IsProbabilityMeasure Q) ∧ Convex ℝ≥0 𝒬 ∧
      Q₁ ∈ 𝒬 ∧ Q₂ ∈ 𝒬 ∧ (∀ θ, IsProbabilityMeasure (P θ)) ∧
      IsAdmissibleRegularizer 𝒬 ρ ∧ IsRegularizer 𝒬 ρ ∧ IsNontrivialRegularizer 𝒬 ρ ∧
      ∫⁻ θ, ρ θ ∂Q₁ = ENNReal.ofReal (7 / 8) ∧ ∫⁻ θ, ρ θ ∂Q₂ = 1 ∧
      IsREMerging P 𝒬 ρ m ∧ WeaklyDominatesMerger m (· * ·) ∧
      StrictWeaklyDominatesUnitEVar P 𝒬 ρ m (· * ·) ∧
      StrictWeaklyDominatesExistsEVar P 𝒬 ρ m (· * ·) := by
  let P : Fin 3 → Measure Bool := fun _ ↦ decCoin ⟨1 / 2, by norm_num, by norm_num⟩
  have hQ₁_prob : IsProbabilityMeasure fin3Q₁ :=
    isProb_two_dirac (by norm_num) (by norm_num) (by norm_num) 0 2
  have hQ₂_prob : IsProbabilityMeasure fin3Q₂ :=
    isProb_two_dirac (by norm_num) (by norm_num) (by norm_num) 0 1
  have hQ₁_mem : fin3Q₁ ∈ fin3Credal := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [fin3Q₁]⟩
  have hQ₂_mem : fin3Q₂ ∈ fin3Credal := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [fin3Q₂]⟩
  have h𝒬_prob : ∀ Q ∈ fin3Credal, IsProbabilityMeasure Q := by
    rintro Q ⟨t, ht, rfl⟩; refine ⟨?_⟩
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]
  have h𝒬_conv : Convex ℝ≥0 fin3Credal := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b _ _ hab
    have habr : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    refine ⟨(a : ℝ) * t₁ + (b : ℝ) * t₂,
      ⟨add_nonneg (mul_nonneg a.coe_nonneg ht₁.1) (mul_nonneg b.coe_nonneg ht₂.1),
        by nlinarith [ht₁.2, ht₂.2, a.coe_nonneg, b.coe_nonneg]⟩, Measure.ext fun s _ ↦ ?_⟩
    simp only [add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      show 1 - ((a : ℝ) * t₁ + (b : ℝ) * t₂) = (a : ℝ) * (1 - t₁) + (b : ℝ) * (1 - t₂) by linarith,
      ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (sub_nonneg.mpr ht₁.2))
        (mul_nonneg b.coe_nonneg (sub_nonneg.mpr ht₂.2)),
      ENNReal.ofReal_add (mul_nonneg a.coe_nonneg ht₁.1) (mul_nonneg b.coe_nonneg ht₂.1),
      ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg,
      ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_mul b.coe_nonneg]; ring
  have hQ₁_ρ : ∫⁻ θ, fin3Reg θ ∂fin3Q₁ = ENNReal.ofReal (7 / 8) := by
    simp only [fin3Q₁, fin3Reg, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    rw [ofReal_lin_comb (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hQ₂_ρ : ∫⁻ θ, fin3Reg θ ∂fin3Q₂ = 1 := by
    simp only [fin3Q₂, fin3Reg, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    rw [ofReal_lin_comb (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hadm : IsAdmissibleRegularizer fin3Credal fin3Reg := by
    rw [isAdmissibleRegularizer_iff]
    refine ⟨measurable_of_countable _,
      le_antisymm (iSup₂_le fun Q ⟨t, ht, hQeq⟩ ↦ ?_)
        (hQ₂_ρ ▸ le_biSup (fun Q ↦ ∫⁻ θ, fin3Reg θ ∂Q) hQ₂_mem)⟩
    rw [hQeq, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
      smul_eq_mul, hQ₁_ρ, hQ₂_ρ, mul_one]
    refine (add_le_add_left (mul_le_mul_right
      (ENNReal.ofReal_le_one.mpr (by norm_num)) _) _).trans_eq ?_
    rw [mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel,
      ENNReal.ofReal_one]
  have hnt : IsNontrivialRegularizer fin3Credal fin3Reg := by
    rw [isNontrivialRegularizer_iff_exists_pos h𝒬_prob]; refine ⟨fin3Q₂, hQ₂_mem, ?_⟩
    have h1mem : (1 : Fin 3) ∈ {θ : Fin 3 | 1 < fin3Reg θ} := by
      simp only [mem_ofPred_eq, fin3Reg, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact ENNReal.one_lt_ofReal.mpr (by norm_num)
    have hQ₂_1 : fin3Q₂.real {(1 : Fin 3)} = 1 / 2 := by
      have : fin3Q₂ {(1 : Fin 3)} = ENNReal.ofReal (1 / 2) := by simp [fin3Q₂]
      rw [measureReal_def, this, ENNReal.toReal_ofReal (by norm_num)]
    exact (by linarith [hQ₂_1] : (0 : ℝ) < fin3Q₂.real {(1 : Fin 3)}).trans_le
      (measureReal_mono (singleton_subset_iff.mpr h1mem))
  have h25 : ENNReal.ofReal 2 ≤ ENNReal.ofReal (5 / 2) := ENNReal.ofReal_le_ofReal (by norm_num)
  have hweak : WeaklyDominatesMerger fin3Merger (· * ·) :=
    weaklyDominatesMerger_iff.mpr fun r e _ _ ↦ by
      dsimp only [fin3Merger]; split_ifs with h <;> [(rw [h.1]; gcongr); exact le_rfl]
  have hsdom : StrictWeaklyDominatesUnitEVar P fin3Credal fin3Reg fin3Merger (· * ·) := by
    rw [strictWeaklyDominatesUnitEVar_iff]
    refine ⟨hweak, fun E hE ↦ ?_⟩
    have hexp2 : 1 / 2 * E 2 true + 1 / 2 * E 2 false = 1 := by
      have h := (hE 2).2; dsimp only [P] at h; rw [integral_decCoin] at h; linarith
    have hor : 1 ≤ E 2 true ∨ 1 ≤ E 2 false := by by_contra! hlt; linarith
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Bool, 1 ≤ E 2 b₀ :=
      hor.elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
    have hb₀_mem : b₀ ∈ {z : Bool | fin3Reg 2 * ENNReal.ofReal (E 2 z) <
        fin3Merger (fin3Reg 2) (ENNReal.ofReal (E 2 z)) ∧ 1 ≤ fin3Reg 2 ∧ 1 ≤ E 2 z} := by
      have he1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (E 2 b₀) := ENNReal.one_le_ofReal.mpr hb₀
      refine ⟨?_, ENNReal.one_le_ofReal.mpr (by norm_num), hb₀⟩
      change ENNReal.ofReal 2 * _ < fin3Merger (ENNReal.ofReal 2) _
      simp only [fin3Merger, he1, and_self, ↓reduceIte]
      rw [mul_comm (ENNReal.ofReal 2), mul_comm (ENNReal.ofReal (5 / 2))]
      exact ENNReal.mul_lt_mul_right (zero_lt_one.trans_le he1).ne' ENNReal.ofReal_ne_top
        ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 5 / 2)).mpr
          (by norm_num : (2 : ℝ) < 5 / 2))
    have hP2_pos : (0 : ℝ≥0∞) < (P 2) {z : Bool | fin3Reg 2 * ENNReal.ofReal (E 2 z) <
        fin3Merger (fin3Reg 2) (ENNReal.ofReal (E 2 z)) ∧ 1 ≤ fin3Reg 2 ∧ 1 ≤ E 2 z} := by
      have hsing : (P 2) {b₀} = ENNReal.ofReal (1 / 2) := by
        cases b₀ <;> dsimp only [P]
        · rw [decCoin_singleton_false]; norm_num
        · exact decCoin_singleton_true _
      exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).trans_le
        (hsing ▸ measure_mono (singleton_subset_iff.mpr hb₀_mem))
    have hQ₁_pos : 0 < ∫⁻ θ, (P θ) {z : Bool | fin3Reg θ * ENNReal.ofReal (E θ z) <
        fin3Merger (fin3Reg θ) (ENNReal.ofReal (E θ z)) ∧ 1 ≤ fin3Reg θ ∧ 1 ≤ E θ z} ∂fin3Q₁ := by
      simp only [fin3Q₁, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
        smul_eq_mul]
      exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hP2_pos.ne')
        le_add_self
    exact hQ₁_pos.trans_le (le_biSup (fun Q ↦ ∫⁻ θ, (P θ) {z | fin3Reg θ * ENNReal.ofReal (E θ z) <
      fin3Merger (fin3Reg θ) (ENNReal.ofReal (E θ z)) ∧ 1 ≤ fin3Reg θ ∧ 1 ≤ E θ z} ∂Q) hQ₁_mem)
  exact ⟨P, fin3Credal, fin3Reg, fin3Merger, fin3Q₁, fin3Q₂, ⟨fin3Q₁, hQ₁_mem⟩, h𝒬_prob,
    h𝒬_conv, hQ₁_mem, hQ₂_mem, fun _ ↦ instIsProbabilityMeasureDecCoin _, hadm, hadm.isRegularizer,
    hnt, hQ₁_ρ, hQ₂_ρ, fin3_isREMerging, hweak, hsdom,
    hsdom.strictWeaklyDominatesExistsEVar fun _ ↦ instIsProbabilityMeasureDecCoin _⟩


end REMergingCounterexampleAndRepair

/-! ### 5. `[Nontrivial]` separating witnesses and joint intended-domain sequential witness -/

section JointWitness

/-- Nontrivial positive and negative witnesses for `IsOptimalIMAction`, `IsSovereignMerger`,
`IsREMerging`, `WeaklyDominatesMerger`, and `StrictWeaklyDominatesUnitEVarAt` on `Bool`. -/
theorem exists_nontrivial_decision_and_merger_witnesses :
    Nontrivial Bool ∧
      (∃ (E : Bool → ℕ → Bool → ℝ) (τ : Bool → WithTop ℕ) (loss : Bool → Bool → ℝ≥0∞),
        IsOptimalIMAction 1 E τ loss true false ∧ ¬ IsOptimalIMAction 1 E τ loss true true) ∧
      (IsSovereignMerger (· * ·) ∧ ¬ IsSovereignMerger (fun _ _ ↦ 0)) ∧
      (∃ (P : Bool → Measure Bool) (𝒬 : Set (Measure Bool)),
        IsREMerging P 𝒬 1 (· * ·) ∧ ¬ IsREMerging P 𝒬 1 (fun r e ↦ 2 * (r * e)) ∧
        ¬ StrictWeaklyDominatesUnitEVarAt P (Measure.dirac true) 1 (· * ·) (· * ·)) ∧
      (WeaklyDominatesMerger (fun r e ↦ 2 * (r * e)) (· * ·) ∧
        ¬ WeaklyDominatesMerger (· * ·) (fun r e ↦ 2 * (r * e))) := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · let E : Bool → ℕ → Bool → ℝ := fun _ _ _ ↦ 1
    let τ : Bool → WithTop ℕ := fun _ ↦ ((0 : ℕ) : WithTop ℕ)
    let loss : Bool → Bool → ℝ≥0∞ := fun a _ ↦ if a then 1 else 0
    have hq1 : ∀ θ, regEPossContour (1 : Bool → ℝ≥0∞) E τ true θ = 1 := fun θ ↦ by
      rw [regEPossContour_apply]
      have hst : stoppedRegEProcess (1 : Bool → ℝ≥0∞) E τ true θ = 1 := by
        rw [stoppedRegEProcess_const, regularizedEProcess_apply]; simp [E]
      rw [hst, capInvContour_one]
    have hrf : regIMActionRisk 1 E τ loss true false = 0 := by
      simp [regIMActionRisk_apply, possChoquetLIntegral_apply, loss]
    have hrt : regIMActionRisk 1 E τ loss true true = 1 := by
      rw [regIMActionRisk_apply, possChoquetLIntegral_apply]
      have hsup : ∀ s ∈ Ioo (0 : ℝ) 1,
          (⨆ θ ∈ {θ : Bool | s < regEPossContour 1 E τ true θ}, loss true θ) = 1 := fun s hs ↦
        le_antisymm (iSup₂_le fun _ _ ↦ by simp [loss])
          (le_iSup_of_le true (le_iSup_of_le
            (show s < regEPossContour (1 : Bool → ℝ≥0∞) E τ true true by rw [hq1]; exact hs.2)
            (by simp [loss])))
      rw [setLIntegral_congr_fun measurableSet_Ioo hsup, setLIntegral_const, Real.volume_Ioo]; simp
    refine ⟨E, τ, loss, isOptimalIMAction_iff.mpr fun _ ↦ by rw [hrf]; exact zero_le, fun hopt ↦ ?_⟩
    have hle := isOptimalIMAction_iff.mp hopt false
    rw [hrt, hrf] at hle; exact one_ne_zero (nonpos_iff_eq_zero.mp hle)
  · exact ⟨isSovereignMerger_iff.mpr fun r e _ _ he ↦ le_mul_of_one_le_right' he, fun hs ↦
      one_ne_zero (nonpos_iff_eq_zero.mp
        (isSovereignMerger_iff.mp hs 1 1 zero_lt_one ENNReal.one_lt_top le_rfl))⟩
  · let P : Bool → Measure Bool := fun _ ↦ Measure.dirac true
    let 𝒬 : Set (Measure Bool) := {Measure.dirac true}
    refine ⟨P, 𝒬, isREMerging_mul P (isRegularizer_const_one (by rintro _ rfl; infer_instance)),
      fun hre ↦ ?_, fun hs ↦ ?_⟩
    · have hle := (isREMerging_iff.mp hre).2 (fun _ _ ↦ 1) (fun _ ↦ isEVariable_one _)
      simp [𝒬, P] at hle
    · have hpos := (strictWeaklyDominatesUnitEVarAt_iff.mp hs).2 (fun _ _ ↦ 1)
        (fun _ ↦ ⟨isEVariable_one _, by simp [P]⟩)
      simp at hpos
  · exact ⟨weaklyDominatesMerger_iff.mpr fun _ _ _ _ ↦ le_mul_of_one_le_left' (by norm_num),
      fun hw ↦ by have hle := weaklyDominatesMerger_iff.mp hw 1 1 le_rfl le_rfl; norm_num at hle⟩

private lemma one_lt_inv_vovkWang_one_tenth :
    1 < (vovkWangRecipCalibrator 1 (1 / 10))⁻¹ := by
  have h1 : Real.exp 2 < 10 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le two_ne_zero).trans (by norm_num)
  have h2 : (10 : ℝ) < Real.exp (5 / 2) := by
    refine lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le ?_
    rw [show (Real.exp (5 / 2)) ^ 2 = (Real.exp 1) ^ 5 by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num]
    exact (by norm_num : (10 : ℝ) ^ 2 < (2.7182818283 : ℝ) ^ 5).trans
      (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num))
  have hlog2 : 2 < Real.log 10 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1
  have hlog52 : Real.log 10 < 5 / 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h2
  rw [vovkWangRecipCalibrator_one_left_of_mem_Ioo ⟨by norm_num, by norm_num⟩,
    ← inv_one (G := ℝ≥0∞), ENNReal.inv_lt_inv, ENNReal.ofReal_lt_one,
    show Real.log (1 / 10 : ℝ) = -Real.log 10 by rw [one_div, Real.log_inv], neg_sq,
    div_lt_one (by linarith)]
  nlinarith

/-- **Joint Intended-Domain `[Nontrivial]` Main-Theorem Witness** on `ℝ × (ℕ → Bool)` verifying
all hypotheses and conclusions of Regularized Ville, Strong Anytime Validity, Cap-Corrected
Decision Reliability (`≤ 2`), Excess Bound (`≤ 1`), Decision Ville (`≤ α`), and Non-Triviality. -/
theorem exists_nontrivial_joint_regVille_validity_decision_witness :
    Nontrivial ℝ ∧ Nontrivial (ℕ → Bool) ∧
      ∃ (P : ℝ → Measure (ℕ → Bool))
        (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
        (E : ℝ → ℕ → (ℕ → Bool) → ℝ),
        let q := tailPossContour (1 / 2)
        let 𝒬 := possCredalSet q
        let ρ := calibratedRegularizer (vovkWangRecipCalibrator 1) q
        IsNormalPossibilityContour q ∧ IsRegularizer 𝒬 ρ ∧ IsNontrivialRegularizer 𝒬 ρ ∧
        (∀ θ, IsProbabilityMeasure (P θ)) ∧
        (∀ θ, IsTestMartingale (E θ) ℱ (P θ) ∧ IsEProcess (E θ) ℱ (P θ)) ∧
        E 0 1 (fun _ ↦ true) ≠ E 0 1 (fun _ ↦ false) ∧
        E 0 1 (fun _ ↦ true) ≠ E 0 0 (fun _ ↦ true) ∧
        (∀ {τ : (ℕ → Bool) → WithTop ℕ}, IsStoppingTime ℱ τ →
          upperJointLIntegral P id 𝒬 (fun z θ ↦ stoppedRegEProcess ρ E τ z θ) ≤ 1 ∧
          (∀ {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
            upperJointProbReal P id 𝒬
              {p | (ENNReal.ofReal α)⁻¹ ≤ stoppedRegEProcess ρ E τ p.1 p.2} ≤ α) ∧
          (∀ {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
            upperJointProbReal P id 𝒬
              {p | regEPossContour ρ E τ p.1 p.2 ≤ α} ≤ α) ∧
          (∀ {A : Type} (loss : A → ℝ → ℝ≥0∞),
            upperJointLIntegral P id 𝒬
              (fun z θ ↦ ⨆ a : A, actionLossRatio ρ E τ loss z a θ) ≤ 2 ∧
            upperJointLIntegral P id 𝒬
              (fun z θ ↦ (⨆ a : A, actionLossRatio ρ E τ loss z a θ) - 1) ≤ 1 ∧
            (∀ {α : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 →
              upperJointProbReal P id 𝒬
                {p | (ENNReal.ofReal α)⁻¹ ≤
                  ⨆ a : A, actionLossRatio ρ E τ loss p.1 a p.2} ≤ α))) := by
  let q := tailPossContour (1 / 2)
  let 𝒬 := possCredalSet q
  let ρ := calibratedRegularizer (vovkWangRecipCalibrator 1) q
  have hq : IsNormalPossibilityContour q :=
    isNormalPossibilityContour_tailPossContour ⟨by norm_num, by norm_num⟩
  have hρ : IsRegularizer 𝒬 ρ :=
    isRegularizer_possCredalSet_vovkWang hq.1 (measurable_tailPossContour (1 / 2)) zero_lt_one
  have hnt : IsNontrivialRegularizer 𝒬 ρ := by
    rw [isNontrivialRegularizer_iff_exists_pos
      (fun _ hQ ↦ isProbabilityMeasure_of_mem_possCredalSet hQ)]
    let Q₀ : Measure ℝ :=
      ENNReal.ofReal (9 / 10) • Measure.dirac 0 + ENNReal.ofReal (1 / 10) • Measure.dirac 2
    have hQ₀_prob : IsProbabilityMeasure Q₀ :=
      isProb_two_dirac (a := 9 / 10) (b := 1 / 10) (by norm_num) (by norm_num) (by norm_num) 0 2
    have hQ₀_mem : Q₀ ∈ 𝒬 := by
      rw [mem_possCredalSet_tailPossContour_iff ⟨by norm_num, by norm_num⟩]
      refine ⟨hQ₀_prob, ?_⟩
      have hmeas : Q₀ {θ : ℝ | 2 * (1 / 2 : ℝ) < |θ|} = ENNReal.ofReal (1 / 10) := by simp [Q₀]
      rw [measureReal_def, hmeas, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    refine ⟨Q₀, hQ₀_mem, ?_⟩
    have h2mem : (2 : ℝ) ∈ {θ : ℝ | 1 < ρ θ} := by
      dsimp only [ρ]; rw [mem_ofPred_eq, calibratedRegularizer_apply]
      rw [show q 2 = 1 / 10 by simp [q, tailPossContour_apply]; norm_num]
      exact one_lt_inv_vovkWang_one_tenth
    have hQ₀2 : Q₀.real {(2 : ℝ)} = 1 / 10 := by
      have : Q₀ {(2 : ℝ)} = ENNReal.ofReal (1 / 10) := by simp [Q₀]
      rw [measureReal_def, this, ENNReal.toReal_ofReal (by norm_num)]
    exact (by linarith [hQ₀2] : (0 : ℝ) < Q₀.real {(2 : ℝ)}).trans_le
      (measureReal_mono (singleton_subset_iff.mpr h2mem))
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
    prefixFiltration (fun k (z : ℕ → Bool) ↦ z k) (fun k ↦ measurable_pi_apply k)
  let X : ℕ → (ℕ → Bool) → ℝ := fun k z ↦ if z k then 1 else -1
  let μ₀ : ℝ → ℝ := fun θ ↦ max (-1 / 2) (min θ (1 / 2))
  have hμ₀_bnd : ∀ θ : ℝ, μ₀ θ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun θ ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  let pθ : ℝ → unitInterval := fun θ ↦ ⟨(1 + μ₀ θ) / 2,
    ⟨by linarith [(hμ₀_bnd θ).1], by linarith [(hμ₀_bnd θ).2]⟩⟩
  let P : ℝ → Measure (ℕ → Bool) := fun θ ↦ Measure.infinitePi (fun _ : ℕ ↦ decCoin (pθ θ))
  let E : ℝ → ℕ → (ℕ → Bool) → ℝ := fun θ ↦ bettingWealthProcess X (fun _ _ ↦ 1 / 2) (μ₀ θ)
  have hP : ∀ θ, IsProbabilityMeasure (P θ) := fun θ ↦ by dsimp only [P]; infer_instance
  have hE : ∀ θ, IsTestMartingale (E θ) ℱ (P θ) ∧ IsEProcess (E θ) ℱ (P θ) := fun θ ↦ by
    have := hP θ
    let gStep : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hgStep : Measurable gStep := Measurable.of_discrete
    have hX_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X k) := fun k ↦
      (hgStep.comp (measurable_prefixFiltration_succ (fun j (z : ℕ → Bool) ↦ z j)
        (fun j ↦ measurable_pi_apply j) k)).stronglyMeasurable
    have hX_int : ∀ k, Integrable (X k) (P θ) := fun k ↦
      Integrable.of_bound
        (hgStep.comp (measurable_pi_apply k)).stronglyMeasurable.aestronglyMeasurable
        1 (Eventually.of_forall fun z ↦ by dsimp [X]; cases z k <;> norm_num)
    have hfac_nn : ∀ k, 0 ≤ᵐ[P θ] fun z ↦ 1 + (1 / 2 : ℝ) * (X k z - μ₀ θ) := fun k ↦
      Eventually.of_forall fun z ↦ by
        by_cases hzk : z k <;> simp [X, hzk] <;> linarith [(hμ₀_bnd θ).1, (hμ₀_bnd θ).2]
    have hcond : ∀ k, (P θ)[X k | ℱ k] =ᵐ[P θ] fun _ ↦ μ₀ θ := fun k ↦ by
      have hindep : iIndepFun (fun j (z : ℕ → Bool) ↦ z j) (P θ) :=
        iIndepFun_infinitePi (P := fun _ : ℕ ↦ decCoin (pθ θ)) (X := fun _ b ↦ b)
          (fun _ ↦ measurable_id)
      have hind_k := hindep.indep_prefixFiltration (fun j ↦ measurable_pi_apply j) k
      have hX_comap :
          StronglyMeasurable[MeasurableSpace.comap (fun z : ℕ → Bool ↦ z k) inferInstance] (X k) :=
        (hgStep.comp (comap_measurable _)).stronglyMeasurable
      have hce := condExp_indep_eq (measurable_pi_apply k).comap_le (ℱ.le k) hX_comap hind_k.symm
      have hint_eq : ∫ z, X k z ∂(P θ) = μ₀ θ := by
        have hmap_int := integral_map (μ := P θ) (φ := fun z : ℕ → Bool ↦ z k)
          (measurable_pi_apply k).aemeasurable (f := gStep) hgStep.aestronglyMeasurable
        rw [Measure.infinitePi_map_eval (fun _ : ℕ ↦ decCoin (pθ θ)) k, integral_decCoin]
          at hmap_int
        refine hmap_int.symm.trans ?_; simp only [pθ, gStep, ↓reduceIte, Bool.false_eq_true]; ring
      simpa only [hint_eq] using hce
    have hmart := isTestMartingale_bettingWealthProcess hX_meas hX_int
      (fun _ ↦ stronglyMeasurable_const) hfac_nn hcond
    exact ⟨hmart, hmart.isEProcess⟩
  have hne_z : E 0 1 (fun _ ↦ true) ≠ E 0 1 (fun _ ↦ false) := by
    have hμ0 : μ₀ 0 = 0 := by norm_num [μ₀]
    simp [E, bettingWealthProcess_succ, bettingWealthProcess_zero, X, hμ0]; norm_num
  have hne_n : E 0 1 (fun _ ↦ true) ≠ E 0 0 (fun _ ↦ true) := by
    have hμ0 : μ₀ 0 = 0 := by norm_num [μ₀]
    simp [E, bettingWealthProcess_succ, bettingWealthProcess_zero, X, hμ0]
  refine ⟨inferInstance, ⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ Bool.noConfusion (congrFun h 0)⟩,
    P, ℱ, E, hq, hρ, hnt, hP, hE, hne_z, hne_n, fun {τ} hτ ↦ ?_⟩
  have hEp : ∀ θ, IsEProcess (E (id θ)) ℱ (P θ) := fun θ ↦ (hE θ).2
  exact ⟨upperJointLIntegral_stoppedRegEProcess_le_one measurable_id hρ hEp hτ,
    fun {α} hα ↦ upperJointProbReal_stoppedRegEProcess_inv_le measurable_id hρ hEp hτ hα.1,
    fun {α} hα ↦ upperJointProbReal_regEPossContour_le hP measurable_id hρ hEp hτ hα,
    fun {A} loss ↦ ⟨upperJointLIntegral_iSup_actionLossRatio_le_two hP measurable_id hρ hEp hτ loss,
      upperJointLIntegral_iSup_actionLossRatio_sub_one_le_one measurable_id hρ hEp hτ loss,
      fun {α} hα ↦
        upperJointProbReal_iSup_actionLossRatio_inv_le hP measurable_id hρ hEp hτ loss hα⟩⟩

end JointWitness

end Papers.arxiv_2410_01427
