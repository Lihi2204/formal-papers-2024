module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelia Dragazi, Shuaiqiang Liu, Antonis
   Papapantoleon, "Improved model-free bounds for multi-asset options using option-implied
   information and deep learning", arXiv:2404.02343 (v1), https://arxiv.org/abs/2404.02343.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02343.StaircaseSetup

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.FinCases

/-!
# Derivative Portfolio Coercivity in the 2-Asset Staircase Market

This module constructs a four-parameter family of couplings of `ceMarginals` isolating the atoms
`{1, 1 / 2} × {2, 3}` from the remaining marginal tails, and proves that for every nonzero
derivative position `b : Fin 1 → ℝ`, there exist couplings `μ_pos` and `μ_neg` of `ceMarginals`
attaining strictly higher and strictly lower expected payoff than `b 0 * cePrice 0`
(`ce_coercive`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_02343.ce_coercive`: strict two-sided derivative portfolio coercivity on the
  set of couplings of `ceMarginals` for every nonzero position `b ≠ 0`.

## Source correspondence

Verifies the coupling coercivity hypothesis for the Section 3 counterexample (`\label{sec:optimal}`,
lines 775–789) of `main.tex` (`arXiv:2404.02343v1`).

## Formalization Notes

See `Papers.arxiv-2404.02343.StaircaseCounterexample` and `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal Topology

noncomputable section

namespace Papers.arxiv_2404_02343

private lemma ce_tsum_half_pow : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n) = 2 := by
  rw [ENNReal.tsum_geometric]
  norm_num

private lemma ce_ennreal_tsum_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n + 1) :=
  tsum_eq_zero_add' CompleteLattice.summable

private lemma ce_ennreal_eq_of_toReal {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : a.toReal = b.toReal) : a = b :=
  (ENNReal.toReal_eq_toReal_iff' ha hb).mp h

private def ceProd2 (μ₀ μ₁ : Measure ℝ) : Measure (Fin 2 → ℝ) :=
  (μ₀.prod μ₁).map fun p : ℝ × ℝ ↦ ![p.1, p.2]

private lemma measurable_prod2 : Measurable fun p : ℝ × ℝ ↦ ![p.1, p.2] := by
  refine Measurable.of_eval fun j ↦ ?_
  fin_cases j
  · exact measurable_fst
  · exact measurable_snd

private lemma ceProd2_map_zero (μ₀ μ₁ : Measure ℝ) [SFinite μ₁] :
    (ceProd2 μ₀ μ₁).map (Function.eval 0) = (μ₁ Set.univ) • μ₀ := by
  rw [ceProd2, Measure.map_map (measurable_pi_apply 0) measurable_prod2]
  exact Measure.map_fst_prod

private lemma ceProd2_map_one (μ₀ μ₁ : Measure ℝ) [SFinite μ₁] :
    (ceProd2 μ₀ μ₁).map (Function.eval 1) = (μ₀ Set.univ) • μ₁ := by
  rw [ceProd2, Measure.map_map (measurable_pi_apply 1) measurable_prod2]
  exact Measure.map_snd_prod

private lemma ceProd2_univ (μ₀ μ₁ : Measure ℝ) [SFinite μ₁] :
    ceProd2 μ₀ μ₁ Set.univ = (μ₀ Set.univ) * (μ₁ Set.univ) := by
  rw [ceProd2, Measure.map_apply measurable_prod2 MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod]

private lemma integral_ceProd2_eq_zero (μ₀ μ₁ : Measure ℝ)
    [IsFiniteMeasure μ₁] {s₀ s₁ : Set ℝ} (hs₀ : MeasurableSet s₀) (hs₁ : MeasurableSet s₁)
    (hμ₀ : μ₀ s₀ᶜ = 0) (hμ₁ : μ₁ s₁ᶜ = 0)
    (hvan : ∀ x ∈ s₀, ∀ y ∈ s₁, ceOption 0 ![x, y] = 0) :
    ∫ x, ceOption 0 x ∂(ceProd2 μ₀ μ₁) = 0 := by
  refine integral_eq_zero_of_ae ?_
  change ceProd2 μ₀ μ₁ {x : Fin 2 → ℝ | ceOption 0 x ≠ 0} = 0
  have hsub : {x : Fin 2 → ℝ | ceOption 0 x ≠ 0} ⊆
      (Function.eval 0 ⁻¹' s₀ᶜ) ∪ (Function.eval 1 ⁻¹' s₁ᶜ) := by
    intro x hx
    by_contra hmem
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at hmem
    apply hx
    have hx_eq : x = ![x 0, x 1] := by
      ext j
      fin_cases j <;> rfl
    rw [hx_eq]
    exact hvan (x 0) hmem.1 (x 1) hmem.2
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [← Measure.map_apply (measurable_pi_apply 0) hs₀.compl, ceProd2_map_zero]
    simp [hμ₀]
  · rw [← Measure.map_apply (measurable_pi_apply 1) hs₁.compl, ceProd2_map_one]
    simp [hμ₁]

private def ceTail0 : Measure ℝ :=
  Measure.sum fun n : ℕ ↦
    ((1 / 3 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac (1 / ((n + 3 : ℕ) : ℝ))

private def ceTail1 : Measure ℝ :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac 0) +
  ((1 / 4 : ℝ≥0∞) • Measure.dirac 1) +
  Measure.sum fun n : ℕ ↦
    ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 4)) • Measure.dirac ((n + 4 : ℕ) : ℝ)

private lemma ceTail0_univ : ceTail0 Set.univ = 1 / 3 := by
  simp only [ceTail0, Measure.sum_apply _ MeasurableSet.univ, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one, pow_succ', ← mul_assoc, ENNReal.tsum_mul_left, ce_tsum_half_pow]
  exact ce_ennreal_eq_of_toReal
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
      (by norm_num)) (by norm_num))
    (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by simp)

private lemma ceTail1_univ : ceTail1 Set.univ = 13 / 16 := by
  simp only [ceTail1, add_apply, Measure.sum_apply _ MeasurableSet.univ, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one]
  rw [show (∑' n : ℕ, (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (n + 4)) =
      ((1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 4) * ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_add, mul_left_comm, mul_comm ((1 / 2 : ℝ≥0∞) ^ n)], ce_tsum_half_pow]
  refine ce_ennreal_eq_of_toReal
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨by norm_num, by norm_num⟩,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (by norm_num)) (by norm_num)⟩)
    (ENNReal.div_ne_top (by norm_num) (by norm_num)) ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨by norm_num, by norm_num⟩)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (by norm_num)) (by norm_num)),
    ENNReal.toReal_add (by norm_num) (by norm_num)]
  simp
  norm_num

private lemma ceMarginals_zero_decomp :
    ceMarginals 0 =
      ((1 / 3 : ℝ≥0∞) • Measure.dirac 1) +
      ((1 / 3 : ℝ≥0∞) • Measure.dirac (1 / 2)) + ceTail0 := by
  ext s hs
  simp only [ceMarginals_zero, ceTail0, add_apply, Measure.sum_apply _ hs, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [ce_ennreal_tsum_zero_add]
  simp only [zero_add, Nat.cast_ofNat, pow_zero, mul_one, add_assoc]

private lemma ceMarginals_one_decomp :
    ceMarginals 1 =
      ((1 / 8 : ℝ≥0∞) • Measure.dirac 2) +
      ((1 / 16 : ℝ≥0∞) • Measure.dirac 3) + ceTail1 := by
  ext s hs
  simp only [ceMarginals_one, ceTail1, add_apply, Measure.sum_apply _ hs, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [ce_ennreal_tsum_zero_add, ce_ennreal_tsum_zero_add, ce_ennreal_tsum_zero_add,
    ce_ennreal_tsum_zero_add]
  simp only [zero_add, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, mul_one]
  have h14 : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 2 = 1 / 8 :=
    ce_ennreal_eq_of_toReal (ENNReal.mul_ne_top (by norm_num) (by norm_num)) (by norm_num)
      (by simp; norm_num)
  have h15 : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ 3 = 1 / 16 :=
    ce_ennreal_eq_of_toReal (ENNReal.mul_ne_top (by norm_num) (by norm_num)) (by norm_num)
      (by simp; norm_num)
  have h12 : (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 / 4 :=
    ce_ennreal_eq_of_toReal (ENNReal.mul_ne_top (by norm_num) (by norm_num)) (by norm_num)
      (by simp; norm_num)
  have h2 : (1 + 1 : ℕ) = 2 := rfl
  have h3 : (1 + (1 + 1) : ℕ) = 3 := rfl
  have h4 : ∀ n : ℕ, n + 1 + 1 + 1 + 1 = n + 4 := fun n ↦ by omega
  simp_rw [h2, h3, h4, h12, h14, h15]
  simp only [Nat.cast_ofNat, add_assoc, add_left_comm]

private instance instIsFiniteMeasureCeTail0 : IsFiniteMeasure ceTail0 :=
  ⟨ceTail0_univ ▸ ENNReal.div_lt_top (by norm_num) (by norm_num)⟩

private instance instIsFiniteMeasureCeTail1 : IsFiniteMeasure ceTail1 :=
  ⟨ceTail1_univ ▸ ENNReal.div_lt_top (by norm_num) (by norm_num)⟩

private def ceCoupling (a b c d : ℝ≥0∞) : Measure (Fin 2 → ℝ) :=
  (a • Measure.dirac ![1, 2] + b • Measure.dirac ![1, 3] +
    c • Measure.dirac ![1 / 2, 2] + d • Measure.dirac ![1 / 2, 3]) +
  ((2 / 3 : ℝ≥0∞) •
    ceProd2 ((1 / 2 : ℝ≥0∞) • Measure.dirac 1 +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2)) ceTail1) +
  ((3 / 16 : ℝ≥0∞) •
    ceProd2 ceTail0 ((2 / 3 : ℝ≥0∞) • Measure.dirac 2 +
      (1 / 3 : ℝ≥0∞) • Measure.dirac 3)) +
  ceProd2 ceTail0 ceTail1

private lemma map_eval_smul_dirac (j : Fin 2) (c : ℝ≥0∞) (x : Fin 2 → ℝ) :
    Measure.map (fun y : Fin 2 → ℝ ↦ y j) (c • Measure.dirac x) = c • Measure.dirac (x j) := by
  rw [Measure.map_smul, Measure.map_dirac]
  exact (measurable_pi_apply j).aemeasurable

private lemma ceCoupling_map_zero {a b c d : ℝ≥0∞}
    (hab : a + b = 3 / 48) (hcd : c + d = 3 / 48) :
    (ceCoupling a b c d).map (Function.eval 0) = ceMarginals 0 := by
  have hm0 : Measurable (Function.eval (0 : Fin 2) : (Fin 2 → ℝ) → ℝ) :=
    measurable_pi_apply (0 : Fin 2)
  rw [ceCoupling, Measure.map_add _ _ hm0, Measure.map_add _ _ hm0, Measure.map_add _ _ hm0,
    Measure.map_add _ _ hm0, Measure.map_add _ _ hm0, Measure.map_add _ _ hm0]
  have hm23 : SFinite ((2 / 3 : ℝ≥0∞) • Measure.dirac (2 : ℝ) +
      (1 / 3 : ℝ≥0∞) • Measure.dirac (3 : ℝ)) := by
    have : IsFiniteMeasure ((2 / 3 : ℝ≥0∞) • Measure.dirac (2 : ℝ) +
        (1 / 3 : ℝ≥0∞) • Measure.dirac (3 : ℝ)) := ⟨by
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.div_lt_top (by norm_num) (by norm_num), by norm_num⟩⟩
    infer_instance
  simp only [map_eval_smul_dirac, Matrix.cons_val_zero]
  rw [Measure.map_smul _ hm0.aemeasurable, Measure.map_smul _ hm0.aemeasurable, ceProd2_map_zero,
    ceProd2_map_zero, ceProd2_map_zero, ceTail1_univ]
  have hu1 : (((2 / 3 : ℝ≥0∞) • Measure.dirac (2 : ℝ) +
      (1 / 3 : ℝ≥0∞) • Measure.dirac (3 : ℝ)) Set.univ) = 1 := by
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ce_ennreal_eq_of_toReal
      (ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by norm_num) (by norm_num), by norm_num⟩)
      (by simp) (by rw [ENNReal.toReal_add (ENNReal.div_ne_top (by norm_num) (by norm_num))
        (by norm_num)]; norm_num)
  rw [hu1, one_smul, ceMarginals_zero_decomp]
  ext s hs
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have h1 : a * (Measure.dirac (1 : ℝ)) s + b * (Measure.dirac (1 : ℝ)) s +
      (2 / 3 : ℝ≥0∞) * ((13 / 16 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * (Measure.dirac (1 : ℝ)) s)) =
      (1 / 3 : ℝ≥0∞) * (Measure.dirac (1 : ℝ)) s := by
    have hc1 : (a + b) + (2 / 3 : ℝ≥0∞) * ((13 / 16 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) = 1 / 3 := by
      rw [hab]
      refine ce_ennreal_eq_of_toReal
        (ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by norm_num) (by norm_num),
          ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
            (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by norm_num))⟩)
        (by norm_num) ?_
      rw [ENNReal.toReal_add (ENNReal.div_ne_top (by norm_num) (by norm_num))
          (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
            (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by norm_num))),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      norm_num
    calc
      a * (Measure.dirac (1 : ℝ)) s + b * (Measure.dirac (1 : ℝ)) s +
          (2 / 3 : ℝ≥0∞) * ((13 / 16 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * (Measure.dirac (1 : ℝ)) s))
        = ((a + b) + (2 / 3 : ℝ≥0∞) * ((13 / 16 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞))) *
            (Measure.dirac (1 : ℝ)) s := by ring
      _ = (1 / 3 : ℝ≥0∞) * (Measure.dirac (1 : ℝ)) s := by rw [hc1]
  have h2 : c * (Measure.dirac (1 / 2 : ℝ)) s + d * (Measure.dirac (1 / 2 : ℝ)) s +
      (2 / 3 : ℝ≥0∞) * ((13 / 16 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * (Measure.dirac (1 / 2 : ℝ)) s)) =
      (1 / 3 : ℝ≥0∞) * (Measure.dirac (1 / 2 : ℝ)) s := by
    have hc2 : (c + d) + (2 / 3 : ℝ≥0∞) * ((13 / 16 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞)) = 1 / 3 := by
      rw [hcd]
      refine ce_ennreal_eq_of_toReal
        (ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by norm_num) (by norm_num),
          ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
            (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by norm_num))⟩)
        (by norm_num) ?_
      rw [ENNReal.toReal_add (ENNReal.div_ne_top (by norm_num) (by norm_num))
          (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
            (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (by norm_num))),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      norm_num
    calc
      c * (Measure.dirac (1 / 2 : ℝ)) s + d * (Measure.dirac (1 / 2 : ℝ)) s +
          (2 / 3 : ℝ≥0∞) * ((13 / 16 : ℝ≥0∞) *
            ((1 / 2 : ℝ≥0∞) * (Measure.dirac (1 / 2 : ℝ)) s))
        = ((c + d) + (2 / 3 : ℝ≥0∞) * ((13 / 16 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞))) *
            (Measure.dirac (1 / 2 : ℝ)) s := by ring
      _ = (1 / 3 : ℝ≥0∞) * (Measure.dirac (1 / 2 : ℝ)) s := by rw [hc2]
  have h3 : (3 / 16 : ℝ≥0∞) * ceTail0 s + (13 / 16 : ℝ≥0∞) * ceTail0 s = ceTail0 s := by
    have hc3 : (3 / 16 : ℝ≥0∞) + (13 / 16 : ℝ≥0∞) = 1 :=
      ce_ennreal_eq_of_toReal
        (ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by norm_num) (by norm_num),
          ENNReal.div_ne_top (by norm_num) (by norm_num)⟩) (by simp)
        (by rw [ENNReal.toReal_add (ENNReal.div_ne_top (by norm_num) (by norm_num))
          (ENNReal.div_ne_top (by norm_num) (by norm_num))]; norm_num)
    calc
      (3 / 16 : ℝ≥0∞) * ceTail0 s + (13 / 16 : ℝ≥0∞) * ceTail0 s
        = ((3 / 16 : ℝ≥0∞) + (13 / 16 : ℝ≥0∞)) * ceTail0 s := by ring
      _ = ceTail0 s := by rw [hc3, one_mul]
  calc
    a * (Measure.dirac 1) s + b * (Measure.dirac 1) s +
        c * (Measure.dirac (1 / 2)) s + d * (Measure.dirac (1 / 2)) s +
        (2 / 3) * ((13 / 16) * ((1 / 2) * (Measure.dirac 1) s +
          (1 / 2) * (Measure.dirac (1 / 2)) s)) +
        (3 / 16) * ceTail0 s + (13 / 16) * ceTail0 s
      = (a * (Measure.dirac 1) s + b * (Measure.dirac 1) s +
          (2 / 3) * ((13 / 16) * ((1 / 2) * (Measure.dirac 1) s))) +
        (c * (Measure.dirac (1 / 2)) s + d * (Measure.dirac (1 / 2)) s +
          (2 / 3) * ((13 / 16) * ((1 / 2) * (Measure.dirac (1 / 2)) s))) +
        ((3 / 16) * ceTail0 s + (13 / 16) * ceTail0 s) := by ring
    _ = (1 / 3) * (Measure.dirac 1) s + (1 / 3) * (Measure.dirac (1 / 2)) s + ceTail0 s := by
        rw [h1, h2, h3]

private lemma ceCoupling_map_one {a b c d : ℝ≥0∞}
    (hac : a + c = 4 / 48) (hbd : b + d = 2 / 48) :
    (ceCoupling a b c d).map (Function.eval 1) = ceMarginals 1 := by
  have hm1 : Measurable (Function.eval (1 : Fin 2) : (Fin 2 → ℝ) → ℝ) :=
    measurable_pi_apply (1 : Fin 2)
  rw [ceCoupling, Measure.map_add _ _ hm1, Measure.map_add _ _ hm1, Measure.map_add _ _ hm1,
    Measure.map_add _ _ hm1, Measure.map_add _ _ hm1, Measure.map_add _ _ hm1]
  have hm23 : SFinite ((2 / 3 : ℝ≥0∞) • Measure.dirac (2 : ℝ) +
      (1 / 3 : ℝ≥0∞) • Measure.dirac (3 : ℝ)) := by
    have : IsFiniteMeasure ((2 / 3 : ℝ≥0∞) • Measure.dirac (2 : ℝ) +
        (1 / 3 : ℝ≥0∞) • Measure.dirac (3 : ℝ)) := ⟨by
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.div_lt_top (by norm_num) (by norm_num), by norm_num⟩⟩
    infer_instance
  simp only [map_eval_smul_dirac, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [Measure.map_smul _ hm1.aemeasurable, Measure.map_smul _ hm1.aemeasurable, ceProd2_map_one,
    ceProd2_map_one, ceProd2_map_one, ceTail0_univ]
  have hu0 : (((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ)) Set.univ) = 1 := by
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ce_ennreal_eq_of_toReal (ENNReal.add_ne_top.mpr ⟨by simp, by simp⟩) (by simp)
      (by rw [ENNReal.toReal_add (by simp) (by simp)]; norm_num)
  rw [hu0, one_smul, ceMarginals_one_decomp]
  ext s hs
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have h1 : a * (Measure.dirac (2 : ℝ)) s + c * (Measure.dirac (2 : ℝ)) s +
      (3 / 16 : ℝ≥0∞) * ((1 / 3 : ℝ≥0∞) * ((2 / 3 : ℝ≥0∞) * (Measure.dirac (2 : ℝ)) s)) =
      (1 / 8 : ℝ≥0∞) * (Measure.dirac (2 : ℝ)) s := by
    have hc1 : (a + c) + (3 / 16 : ℝ≥0∞) * ((1 / 3 : ℝ≥0∞) * (2 / 3 : ℝ≥0∞)) = 1 / 8 := by
      rw [hac]
      refine ce_ennreal_eq_of_toReal
        (ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by norm_num) (by norm_num),
          ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
            (ENNReal.mul_ne_top (by norm_num) (ENNReal.div_ne_top (by norm_num) (by norm_num)))⟩)
        (by norm_num) ?_
      rw [ENNReal.toReal_add (ENNReal.div_ne_top (by norm_num) (by norm_num))
          (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
            (ENNReal.mul_ne_top (by norm_num) (ENNReal.div_ne_top (by norm_num) (by norm_num)))),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      norm_num
    calc
      a * (Measure.dirac (2 : ℝ)) s + c * (Measure.dirac (2 : ℝ)) s +
          (3 / 16 : ℝ≥0∞) * ((1 / 3 : ℝ≥0∞) * ((2 / 3 : ℝ≥0∞) * (Measure.dirac (2 : ℝ)) s))
        = ((a + c) + (3 / 16 : ℝ≥0∞) * ((1 / 3 : ℝ≥0∞) * (2 / 3 : ℝ≥0∞))) *
            (Measure.dirac (2 : ℝ)) s := by ring
      _ = (1 / 8 : ℝ≥0∞) * (Measure.dirac (2 : ℝ)) s := by rw [hc1]
  have h2 : b * (Measure.dirac (3 : ℝ)) s + d * (Measure.dirac (3 : ℝ)) s +
      (3 / 16 : ℝ≥0∞) * ((1 / 3 : ℝ≥0∞) * ((1 / 3 : ℝ≥0∞) * (Measure.dirac (3 : ℝ)) s)) =
      (1 / 16 : ℝ≥0∞) * (Measure.dirac (3 : ℝ)) s := by
    have hc2 : (b + d) + (3 / 16 : ℝ≥0∞) * ((1 / 3 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞)) = 1 / 16 := by
      rw [hbd]
      refine ce_ennreal_eq_of_toReal
        (ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by norm_num) (by norm_num),
          ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
            (ENNReal.mul_ne_top (by norm_num) (by norm_num))⟩)
        (by norm_num) ?_
      rw [ENNReal.toReal_add (ENNReal.div_ne_top (by norm_num) (by norm_num))
          (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))
            (ENNReal.mul_ne_top (by norm_num) (by norm_num))),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      norm_num
    calc
      b * (Measure.dirac (3 : ℝ)) s + d * (Measure.dirac (3 : ℝ)) s +
          (3 / 16 : ℝ≥0∞) * ((1 / 3 : ℝ≥0∞) * ((1 / 3 : ℝ≥0∞) * (Measure.dirac (3 : ℝ)) s))
        = ((b + d) + (3 / 16 : ℝ≥0∞) * ((1 / 3 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞))) *
            (Measure.dirac (3 : ℝ)) s := by ring
      _ = (1 / 16 : ℝ≥0∞) * (Measure.dirac (3 : ℝ)) s := by rw [hc2]
  have h3 : (2 / 3 : ℝ≥0∞) * ceTail1 s + (1 / 3 : ℝ≥0∞) * ceTail1 s = ceTail1 s := by
    have hc3 : (2 / 3 : ℝ≥0∞) + (1 / 3 : ℝ≥0∞) = 1 :=
      ce_ennreal_eq_of_toReal
        (ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top (by norm_num) (by norm_num), by norm_num⟩)
        (by simp)
        (by rw [ENNReal.toReal_add (ENNReal.div_ne_top (by norm_num) (by norm_num))
          (by norm_num)]; norm_num)
    calc
      (2 / 3 : ℝ≥0∞) * ceTail1 s + (1 / 3 : ℝ≥0∞) * ceTail1 s
        = ((2 / 3 : ℝ≥0∞) + (1 / 3 : ℝ≥0∞)) * ceTail1 s := by ring
      _ = ceTail1 s := by rw [hc3, one_mul]
  calc
    a * (Measure.dirac 2) s + b * (Measure.dirac 3) s +
        c * (Measure.dirac 2) s + d * (Measure.dirac 3) s +
        (2 / 3) * ceTail1 s +
        (3 / 16) * ((1 / 3) * ((2 / 3) * (Measure.dirac 2) s + (1 / 3) * (Measure.dirac 3) s)) +
        (1 / 3) * ceTail1 s
      = (a * (Measure.dirac 2) s + c * (Measure.dirac 2) s +
          (3 / 16) * ((1 / 3) * ((2 / 3) * (Measure.dirac 2) s))) +
        (b * (Measure.dirac 3) s + d * (Measure.dirac 3) s +
          (3 / 16) * ((1 / 3) * ((1 / 3) * (Measure.dirac 3) s))) +
        ((2 / 3) * ceTail1 s + (1 / 3) * ceTail1 s) := by ring
    _ = (1 / 8) * (Measure.dirac 2) s + (1 / 16) * (Measure.dirac 3) s + ceTail1 s := by
        rw [h1, h2, h3]

private lemma ceCoupling_prob {a b c d : ℝ≥0∞}
    (hab : a + b = 3 / 48) (hcd : c + d = 3 / 48) :
    IsProbabilityMeasure (ceCoupling a b c d) := ⟨by
  have hm0 : (ceCoupling a b c d).map (Function.eval 0) Set.univ = 1 := by
    rw [ceCoupling_map_zero hab hcd, measure_univ]
  rwa [Measure.map_apply (measurable_pi_apply (0 : Fin 2)) MeasurableSet.univ,
    Set.preimage_univ] at hm0⟩

private lemma ceCoupling_integral {a b c d : ℝ≥0∞}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) (hd : d ≠ ⊤) :
    ∫ x, ceOption 0 x ∂(ceCoupling a b c d) = a.toReal - b.toReal := by
  classical
  let m12 : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 / 2)
  let m23 : Measure ℝ := (2 / 3 : ℝ≥0∞) • Measure.dirac 2 + (1 / 3 : ℝ≥0∞) • Measure.dirac 3
  have hm12 : IsFiniteMeasure m12 := ⟨by
    simp only [m12, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨by norm_num, by norm_num⟩⟩
  have hm23 : IsFiniteMeasure m23 := ⟨by
    simp only [m23, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.div_lt_top (by norm_num) (by norm_num), by norm_num⟩⟩
  let p1 : Measure (Fin 2 → ℝ) :=
    a • Measure.dirac ![1, 2] + b • Measure.dirac ![1, 3] +
    c • Measure.dirac ![1 / 2, 2] + d • Measure.dirac ![1 / 2, 3]
  let p2 : Measure (Fin 2 → ℝ) := (2 / 3 : ℝ≥0∞) • ceProd2 m12 ceTail1
  let p3 : Measure (Fin 2 → ℝ) := (3 / 16 : ℝ≥0∞) • ceProd2 ceTail0 m23
  let p4 : Measure (Fin 2 → ℝ) := ceProd2 ceTail0 ceTail1
  have hp1 : IsFiniteMeasure p1 := ⟨by
    simp only [p1, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨ha.lt_top, hb.lt_top⟩, hc.lt_top⟩, hd.lt_top⟩⟩
  have hp2 : IsFiniteMeasure p2 := ⟨by
    simp only [p2, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ceProd2_univ]
    exact ENNReal.mul_lt_top (ENNReal.div_lt_top (by norm_num) (by norm_num))
      (ENNReal.mul_lt_top (measure_lt_top m12 _) (measure_lt_top ceTail1 _))⟩
  have hp3 : IsFiniteMeasure p3 := ⟨by
    simp only [p3, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ceProd2_univ]
    exact ENNReal.mul_lt_top (ENNReal.div_lt_top (by norm_num) (by norm_num))
      (ENNReal.mul_lt_top (measure_lt_top ceTail0 _) (measure_lt_top m23 _))⟩
  have hp4 : IsFiniteMeasure p4 := ⟨by
    rw [ceProd2_univ]
    exact ENNReal.mul_lt_top (measure_lt_top ceTail0 _) (measure_lt_top ceTail1 _)⟩
  change ∫ x, ceOption 0 x ∂(p1 + p2 + p3 + p4) = a.toReal - b.toReal
  rw [integral_add_measure ((ceOption 0).integrable (p1 + p2 + p3)) ((ceOption 0).integrable p4),
    integral_add_measure ((ceOption 0).integrable (p1 + p2)) ((ceOption 0).integrable p3),
    integral_add_measure ((ceOption 0).integrable p1) ((ceOption 0).integrable p2)]
  have hs0_meas : MeasurableSet {x : ℝ | x ≤ 1 / 2} :=
    measurableSet_le measurable_id measurable_const
  have hs1_meas : MeasurableSet {y : ℝ | y ≤ 1 ∨ 4 ≤ y} :=
    (measurableSet_le measurable_id measurable_const).union
      (measurableSet_le measurable_const measurable_id)
  have htail0_null : ceTail0 {x : ℝ | x ≤ 1 / 2}ᶜ = 0 := by
    simp only [ceTail0, Measure.sum_apply _ hs0_meas.compl, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ hs0_meas.compl, Set.indicator_apply, Set.mem_compl_iff,
      Pi.one_apply]
    have hmem : ∀ n : ℕ, (1 / ((n + 3 : ℕ) : ℝ)) ∈ {x : ℝ | x ≤ 1 / 2} := by
      intro n
      have h3 : (2 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 3)
      exact one_div_le_one_div_of_le (by norm_num) h3
    simp_rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hmem _) h), mul_zero, tsum_zero]
  have htail1_null : ceTail1 {y : ℝ | y ≤ 1 ∨ 4 ≤ y}ᶜ = 0 := by
    simp only [ceTail1, add_apply, Measure.sum_apply _ hs1_meas.compl, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs1_meas.compl, Set.indicator_apply,
      Set.mem_compl_iff, Pi.one_apply]
    have h0 : (0 : ℝ) ∈ {y : ℝ | y ≤ 1 ∨ 4 ≤ y} := Or.inl (by norm_num)
    have h1 : (1 : ℝ) ∈ {y : ℝ | y ≤ 1 ∨ 4 ≤ y} := Or.inl (by norm_num)
    have hn : ∀ n : ℕ, ((n + 4 : ℕ) : ℝ) ∈ {y : ℝ | y ≤ 1 ∨ 4 ≤ y} := fun n ↦
      Or.inr (by exact_mod_cast (by omega : 4 ≤ n + 4))
    simp_rw [ite_eq_right_iff.mpr (fun h ↦ absurd h0 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd (hn _) h), mul_zero, add_zero, tsum_zero, add_zero]
  have hi2 : ∫ x, ceOption 0 x ∂p2 = 0 := by
    simp only [p2]
    rw [integral_smul_measure]
    have hi := integral_ceProd2_eq_zero m12 ceTail1 MeasurableSet.univ hs1_meas (by simp)
      htail1_null fun x _ y hy ↦ by
        rcases hy with hy1 | hy4
        · exact ceOption_eq_zero_of_le_one (by simpa using hy1)
        · exact ceOption_eq_zero_of_ge_four (by simpa using hy4)
    rw [hi, smul_zero]
  have hi3 : ∫ x, ceOption 0 x ∂p3 = 0 := by
    simp only [p3]
    rw [integral_smul_measure]
    have hi := integral_ceProd2_eq_zero ceTail0 m23 hs0_meas MeasurableSet.univ htail0_null
      (by simp) fun x hx y _ ↦ ceOption_eq_zero_of_le_half (by simpa using hx)
    rw [hi, smul_zero]
  have hi4 : ∫ x, ceOption 0 x ∂p4 = 0 :=
    integral_ceProd2_eq_zero ceTail0 ceTail1 hs0_meas MeasurableSet.univ htail0_null (by simp)
      fun x hx y _ ↦ ceOption_eq_zero_of_le_half (by simpa using hx)
  have hi1 : ∫ x, ceOption 0 x ∂p1 = a.toReal - b.toReal := by
    have _ : IsFiniteMeasure (a • Measure.dirac (![1, 2] : Fin 2 → ℝ)) := ⟨by simp [ha.lt_top]⟩
    have _ : IsFiniteMeasure (b • Measure.dirac (![1, 3] : Fin 2 → ℝ)) := ⟨by simp [hb.lt_top]⟩
    have _ : IsFiniteMeasure (c • Measure.dirac (![1 / 2, 2] : Fin 2 → ℝ)) := ⟨by simp [hc.lt_top]⟩
    have _ : IsFiniteMeasure (d • Measure.dirac (![1 / 2, 3] : Fin 2 → ℝ)) := ⟨by simp [hd.lt_top]⟩
    simp only [p1]
    rw [integral_add_measure ((ceOption 0).integrable _) ((ceOption 0).integrable _),
      integral_add_measure ((ceOption 0).integrable _) ((ceOption 0).integrable _),
      integral_add_measure ((ceOption 0).integrable _) ((ceOption 0).integrable _),
      integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, integral_dirac, integral_dirac]
    have hv12 : ceOption 0 ![1, 2] = 1 := by norm_num [ceOption_apply]
    have hv13 : ceOption 0 ![1, 3] = -1 := by norm_num [ceOption_apply]
    have hv22 : ceOption 0 ![1 / 2, 2] = 0 := ceOption_eq_zero_of_le_half (by norm_num)
    have hv23 : ceOption 0 ![1 / 2, 3] = 0 := ceOption_eq_zero_of_le_half (by norm_num)
    rw [hv12, hv13, hv22, hv23]
    simp only [smul_eq_mul, mul_one, mul_neg, mul_zero, add_zero]
    ring
  rw [hi1, hi2, hi3, hi4, add_zero, add_zero, add_zero]

/-- For every nonzero option position `b : Fin 1 → ℝ`, there exist couplings `μ_pos` and `μ_neg` of
`ceMarginals` achieving strictly higher and strictly lower expected payoff than `b 0 * cePrice 0`,
verifying coercivity of the traded derivative portfolio. -/
theorem ce_coercive :
    ∀ b : Fin 1 → ℝ, b ≠ 0 →
      ∃ μ_pos : Measure (Fin 2 → ℝ), ∃ μ_neg : Measure (Fin 2 → ℝ),
        IsProbabilityMeasure μ_pos ∧ (∀ j, μ_pos.map (Function.eval j) = ceMarginals j) ∧
        IsProbabilityMeasure μ_neg ∧ (∀ j, μ_neg.map (Function.eval j) = ceMarginals j) ∧
        ∫ x, b 0 * ceOption 0 x ∂μ_neg < b 0 * cePrice 0 ∧
        b 0 * cePrice 0 < ∫ x, b 0 * ceOption 0 x ∂μ_pos := by
  intro b hb
  have hb0 : b 0 ≠ 0 := by
    intro h0
    apply hb
    ext i
    fin_cases i
    exact h0
  let μA := ceCoupling (2 / 48) (1 / 48) (2 / 48) (1 / 48)
  let μB := ceCoupling (1 / 48) (2 / 48) (3 / 48) 0
  have h1_48 : (1 / 48 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h2_48 : (2 / 48 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h3_48 : (3 / 48 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h4_48 : (4 / 48 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have habA : (2 / 48 : ℝ≥0∞) + 1 / 48 = 3 / 48 :=
    ce_ennreal_eq_of_toReal (ENNReal.add_ne_top.mpr ⟨h2_48, h1_48⟩) h3_48
      (by rw [ENNReal.toReal_add h2_48 h1_48]; norm_num)
  have hcdA : (2 / 48 : ℝ≥0∞) + 1 / 48 = 3 / 48 := habA
  have hacA : (2 / 48 : ℝ≥0∞) + 2 / 48 = 4 / 48 :=
    ce_ennreal_eq_of_toReal (ENNReal.add_ne_top.mpr ⟨h2_48, h2_48⟩) h4_48
      (by rw [ENNReal.toReal_add h2_48 h2_48]; norm_num)
  have hbdA : (1 / 48 : ℝ≥0∞) + 1 / 48 = 2 / 48 :=
    ce_ennreal_eq_of_toReal (ENNReal.add_ne_top.mpr ⟨h1_48, h1_48⟩) h2_48
      (by rw [ENNReal.toReal_add h1_48 h1_48]; norm_num)
  have habB : (1 / 48 : ℝ≥0∞) + 2 / 48 = 3 / 48 :=
    ce_ennreal_eq_of_toReal (ENNReal.add_ne_top.mpr ⟨h1_48, h2_48⟩) h3_48
      (by rw [ENNReal.toReal_add h1_48 h2_48]; norm_num)
  have hcdB : (3 / 48 : ℝ≥0∞) + 0 = 3 / 48 := add_zero _
  have hacB : (1 / 48 : ℝ≥0∞) + 3 / 48 = 4 / 48 :=
    ce_ennreal_eq_of_toReal (ENNReal.add_ne_top.mpr ⟨h1_48, h3_48⟩) h4_48
      (by rw [ENNReal.toReal_add h1_48 h3_48]; norm_num)
  have hbdB : (2 / 48 : ℝ≥0∞) + 0 = 2 / 48 := add_zero _
  have hprobA : IsProbabilityMeasure μA := ceCoupling_prob habA hcdA
  have hprobB : IsProbabilityMeasure μB := ceCoupling_prob habB hcdB
  have hmargA : ∀ j, μA.map (Function.eval j) = ceMarginals j := fun j ↦ by
    fin_cases j
    · exact ceCoupling_map_zero habA hcdA
    · exact ceCoupling_map_one hacA hbdA
  have hmargB : ∀ j, μB.map (Function.eval j) = ceMarginals j := fun j ↦ by
    fin_cases j
    · exact ceCoupling_map_zero habB hcdB
    · exact ceCoupling_map_one hacB hbdB
  have hintA : 0 < ∫ x, ceOption 0 x ∂μA := by
    dsimp only [μA]
    rw [ceCoupling_integral h2_48 h1_48 h2_48 h1_48]
    norm_num
  have hintB : ∫ x, ceOption 0 x ∂μB < 0 := by
    dsimp only [μB]
    rw [ceCoupling_integral h1_48 h2_48 h3_48 (by simp)]
    norm_num
  rcases lt_or_gt_of_ne hb0 with hneg | hpos
  · refine ⟨μB, μA, hprobB, hmargB, hprobA, hmargA, ?_, ?_⟩
    · rw [integral_const_mul, cePrice_apply, mul_zero]
      exact mul_neg_of_neg_of_pos hneg hintA
    · rw [integral_const_mul, cePrice_apply, mul_zero]
      exact mul_pos_of_neg_of_neg hneg hintB
  · refine ⟨μA, μB, hprobA, hmargA, hprobB, hmargB, ?_, ?_⟩
    · rw [integral_const_mul, cePrice_apply, mul_zero]
      exact mul_neg_of_pos_of_neg hpos hintB
    · rw [integral_const_mul, cePrice_apply, mul_zero]
      exact mul_pos hpos hintA

end Papers.arxiv_2404_02343

end
