module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edith J. Zhang, James Scott, Qiang Du, Mason A. Porter,
"Ginzburg--Landau Functionals in the Large-Graph Limit", arXiv:2408.00422 (v8),
https://arxiv.org/abs/2408.00422. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_00422.ExamplesConstant
public import Papers.arxiv_2408_00422.ProductYoungMeasures

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Constant-Graphon Young-Measure Minimizers and Oversaturation Analysis

This module formalizes the continuum Young-measure calculations and the oversaturated regime from
Section 7.1 of Zhang--Scott--Du--Porter (*Ginzburg--Landau Functionals in the Large-Graph Limit*,
`arXiv:2408.00422v8`), complementing the discrete Euler--Lagrange reduction in
`ExamplesConstant.lean`.

## Main declarations

- `Papers.arxiv_2408_00422.constYM₁`, `Papers.arxiv_2408_00422.constYM₁_apply`,
  `Papers.arxiv_2408_00422.constYM₂`, `Papers.arxiv_2408_00422.constTVYM`: the fully
  oscillatory Young measure `\label{eq: const ym minimizer}`, the single-interface Young measure
  `\nu^{(2)}`, and the sharp interface limit `\label{eq: const tv minimizer}`.
- `Papers.arxiv_2408_00422.constYM₁ExactMean`: the mean-`c`-corrected homogeneous Young measure
  together with `constYM₁ExactMean_isMinOn`.
- `Papers.arxiv_2408_00422.graphonGL_constYM₁`,
  `Papers.arxiv_2408_00422.graphonGL_constYM₂`,
  `Papers.arxiv_2408_00422.graphonGL_constYM₁_eq_constYM₂_const`: exact energy formulas
  `\label{eq: gl for nu one}`, and invariance under oscillation on
  the constant graphon.
- `Papers.arxiv_2408_00422.constYM₁_mean`, `Papers.arxiv_2408_00422.constYM₂_mean`: spatial
  mean evaluation showing `c * √(1 - ε p)` (vs. `c` stated in the source).
- `Papers.arxiv_2408_00422.tendsto_constYM₁_constTVYM`: narrow convergence of `constYM₁` to
  `constTVYM` as `ε → 0⁺`.
- `Papers.arxiv_2408_00422.isMinOn_constRescaledEnergy_oversaturated`,
  `Papers.arxiv_2408_00422.isMinOn_constGraphGL_oversaturated`: characterization and uniqueness
  of constant minimizers in the oversaturated regime `|c / √(1 - ε p)| ≥ 1`, together with the
  energy comparison for `constRescaledEnergy` and the repaired comparison for `graphGL`.

## Source correspondence

Corresponds to `GL-reformatted-v8-clean-arXiv.tex`
(`arXiv:2408.00422v8`), Section 7.1, Equations
`\label{eq: const ym minimizer}`--`\label{eq: const tv minimizer}` and Lemma
`\label{lem: oversaturation const case}`.

## Formalization Notes

- In `\label{eq: const ym minimizer}` and the ensuing definition of `\nu^{(2)}`, the paper assigns
  weights `(1 ± c) / 2` to `±√(1 - ε p)` while stating that the mean constraint `\label{eq:
  graphon mean-value constraint}` with value `c` holds; the true spatial mean is `c * √(1 - ε p)`
  (`constYM₁_mean`, `constYM₂_mean`).
- In Lemma `\label{lem: oversaturation const case}`, `E_n(v^*)` is minimized over
  `|c| ≥ √(1 - ε p)` at `|c| = √(1 - ε p)` (`constRescaledEnergy_const_lt_of_oversaturated`),
  whereas `GL^{W_n}_ε(u^*) = (c^2 - 1)^2 / ε` is instead strictly smaller at `c = 1` (where it
  vanishes) than at `|c| = √(1 - ε p)` whenever `0 < ε p < 1` and `p ≠ 0`
  (`ErrataCounterexamples.lean`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2408_00422

section ConstantYoungMeasures

/-- The spatially homogeneous (fully oscillatory) Young measure from
`\label{eq: const ym minimizer}`:
`ν^{(1)}_x = ((1 + c) / 2) δ_{√(1 - ε p)} + ((1 - c) / 2) δ_{-√(1 - ε p)}`. -/
noncomputable def constYM₁ (p ε c : ℝ) : ℝ → Measure ℝ :=
  fun _ ↦
    ENNReal.ofReal ((1 + c) / 2) • Measure.dirac (Real.sqrt (1 - ε * p)) +
      ENNReal.ofReal ((1 - c) / 2) • Measure.dirac (-Real.sqrt (1 - ε * p))

/-- Definitional unfolding of `constYM₁`. -/
theorem constYM₁_apply (p ε c x : ℝ) :
    constYM₁ p ε c x =
      ENNReal.ofReal ((1 + c) / 2) • Measure.dirac (Real.sqrt (1 - ε * p)) +
        ENNReal.ofReal ((1 - c) / 2) • Measure.dirac (-Real.sqrt (1 - ε * p)) := rfl

private lemma isProbabilityMeasure_two_dirac {w₁ w₂ s₁ s₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hsum : w₁ + w₂ = 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂) := by
  refine ⟨?_⟩
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one, ← ENNReal.ofReal_add hw₁ hw₂, hsum, ENNReal.ofReal_one]

private lemma two_dirac_compl_eq_zero {w₁ w₂ s₁ s₂ R : ℝ} (h1 : |s₁| ≤ R) (h2 : |s₂| ≤ R) :
    (ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂)
        (Set.Icc (-R) R)ᶜ = 0 := by
  have hmem₁ : s₁ ∈ Set.Icc (-R) R := abs_le.mp h1
  have hmem₂ : s₂ ∈ Set.Icc (-R) R := abs_le.mp h2
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.compl measurableSet_Icc),
    Measure.dirac_apply' _ (MeasurableSet.compl measurableSet_Icc),
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem₁),
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem₂)]
  simp

private lemma two_dirac_pair_compl_eq_zero (w₁ w₂ s₁ s₂ : ℝ) :
    (ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂)
        ({s₁, s₂} : Set ℝ)ᶜ = 0 := by
  have hmem₁ : s₁ ∈ ({s₁, s₂} : Set ℝ) := by simp
  have hmem₂ : s₂ ∈ ({s₁, s₂} : Set ℝ) := by simp
  have hm : MeasurableSet ({s₁, s₂} : Set ℝ) :=
    (measurableSet_singleton s₂).insert s₁
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hm.compl, Measure.dirac_apply' _ hm.compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem₁),
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem₂)]
  simp

private lemma integral_two_dirac {w₁ w₂ s₁ s₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (g : ℝ → ℝ) :
    ∫ t, g t ∂(ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂) =
      w₁ * g s₁ + w₂ * g s₂ := by
  let μ₁ : Measure ℝ := ENNReal.ofReal w₁ • Measure.dirac s₁
  let μ₂ : Measure ℝ := ENNReal.ofReal w₂ • Measure.dirac s₂
  have h1 : Integrable g μ₁ :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have h2 : Integrable g μ₂ :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂]

private lemma integrable_prod_two_dirac (w₁ w₂ s₁ s₂ : ℝ) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hsum : w₁ + w₂ = 1) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    let μ₀ := ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂
    Integrable f (μ₀.prod μ₀) := by
  intro μ₀
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_two_dirac hw₁ hw₂ hsum
  let M : ℝ := max (‖f (s₁, s₁)‖) (max (‖f (s₁, s₂)‖) (max (‖f (s₂, s₁)‖) ‖f (s₂, s₂)‖))
  have hae1 : ∀ᵐ a ∂μ₀, a ∈ ({s₁, s₂} : Set ℝ) := by
    rw [ae_iff]
    exact two_dirac_pair_compl_eq_zero w₁ w₂ s₁ s₂
  have hae_prod : ∀ᵐ q : ℝ × ℝ ∂(μ₀.prod μ₀), q ∈ ({s₁, s₂} : Set ℝ) ×ˢ ({s₁, s₂} : Set ℝ) :=
    ((Measure.quasiMeasurePreserving_fst (μ := μ₀) (ν := μ₀)).ae hae1).and
      ((Measure.quasiMeasurePreserving_snd (μ := μ₀) (ν := μ₀)).ae hae1)
  refine Integrable.of_bound hf.aestronglyMeasurable M (hae_prod.mono fun q hq ↦ ?_)
  rcases q with ⟨x, y⟩
  simp only [Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with ⟨rfl | rfl, rfl | rfl⟩ <;> simp [M]

private lemma integral_prod_two_dirac {w₁ w₂ s₁ s₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hsum : w₁ + w₂ = 1) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    let μ₀ := ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂
    ∫ q : ℝ × ℝ, f q ∂(μ₀.prod μ₀) =
      w₁ * (w₁ * f (s₁, s₁) + w₂ * f (s₁, s₂)) +
        w₂ * (w₁ * f (s₂, s₁) + w₂ * f (s₂, s₂)) := by
  intro μ₀
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_two_dirac hw₁ hw₂ hsum
  have hint := integrable_prod_two_dirac w₁ w₂ s₁ s₂ hw₁ hw₂ hsum hf
  rw [integral_prod _ hint]
  have hinner : ∀ x, ∫ y, f (x, y) ∂μ₀ = w₁ * f (x, s₁) + w₂ * f (x, s₂) := fun x ↦
    integral_two_dirac hw₁ hw₂ (fun y ↦ f (x, y))
  have houter : ∫ x, ∫ y, f (x, y) ∂μ₀ ∂μ₀ = ∫ x, (w₁ * f (x, s₁) + w₂ * f (x, s₂)) ∂μ₀ :=
    integral_congr_ae (.of_forall hinner)
  rw [houter]
  exact integral_two_dirac hw₁ hw₂ _

/-- `constYM₁ p ε c` is a Young measure whenever `|c| ≤ 1`. -/
theorem isYoungMeasure_constYM₁ {p ε c : ℝ} (hc : |c| ≤ 1) :
    IsYoungMeasure (constYM₁ p ε c) := by
  have hcb := abs_le.mp hc
  have : IsProbabilityMeasure (constYM₁ p ε c 0) :=
    isProbabilityMeasure_two_dirac (by linarith) (by linarith) (by ring)
  exact isYoungMeasure_const (constYM₁ p ε c 0)

/-- When `|c| ≤ 1` and `0 ≤ ε * p`, `constYM₁ p ε c` is a bounded Young measure of radius `1`. -/
theorem isBoundedYoungMeasure_constYM₁ {p ε c : ℝ} (hc : |c| ≤ 1) (hεp₀ : 0 ≤ ε * p) :
    IsBoundedYoungMeasure unitMeasure (constYM₁ p ε c) 1 := by
  refine ⟨isYoungMeasure_constYM₁ hc, zero_le_one, .of_forall fun x ↦ ?_⟩
  have hs_le : Real.sqrt (1 - ε * p) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
  have hs_nn : 0 ≤ Real.sqrt (1 - ε * p) := Real.sqrt_nonneg _
  rw [constYM₁_apply]
  exact two_dirac_compl_eq_zero (by rw [abs_of_nonneg hs_nn]; exact hs_le)
    (by rw [abs_neg, abs_of_nonneg hs_nn]; exact hs_le)

/-- Spatial mean of `constYM₁ p ε c`: `∫_0^1 ∫ λ dν^{(1)}_x(λ) dx = c * √(1 - ε p)`. -/
theorem constYM₁_mean {p ε c : ℝ} (hc : |c| ≤ 1) :
    ∫ x, ∫ t, t ∂(constYM₁ p ε c x) ∂unitMeasure = c * Real.sqrt (1 - ε * p) := by
  have hcb := abs_le.mp hc
  have hinner : ∀ x, ∫ t, t ∂(constYM₁ p ε c x) = c * Real.sqrt (1 - ε * p) := fun x ↦ by
    rw [constYM₁_apply, integral_two_dirac (by linarith) (by linarith) (fun t ↦ t)]
    ring
  simp_rw [hinner, integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- Exact evaluation of `graphonGL W ε` on `constYM₁ p ε c`:
`2 * (1 - ε p) * (1 - c) * (1 + c) * ∫∫ W + ε p^2`. -/
theorem graphonGL_constYM₁ (W : ℝ → ℝ → ℝ) {p ε c : ℝ} (hc : |c| ≤ 1) (hεp : ε * p ≤ 1) :
    graphonGL W ε (constYM₁ p ε c) =
      2 * (1 - ε * p) * (1 - c) * (1 + c) * (∫ q, W q.1 q.2 ∂unitProdMeasure) +
        ε * p ^ 2 := by
  have hcb := abs_le.mp hc
  have hw₁ : 0 ≤ (1 + c) / 2 := by linarith
  have hw₂ : 0 ≤ (1 - c) / 2 := by linarith
  let s : ℝ := Real.sqrt (1 - ε * p)
  have hs2 : s ^ 2 = 1 - ε * p := Real.sq_sqrt (by linarith)
  have hdir : ∀ x y : ℝ,
      ∫ q : ℝ × ℝ, (q.1 - q.2) ^ 2 ∂((constYM₁ p ε c x).prod (constYM₁ p ε c y)) =
        2 * (1 - ε * p) * (1 - c) * (1 + c) := fun x y ↦ by
    have hcont : Continuous (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ 2) := by fun_prop
    rw [constYM₁_apply, constYM₁_apply, integral_prod_two_dirac hw₁ hw₂ (by ring) hcont]
    have hs1 : s - s = 0 := sub_self s
    have hs3 : s - -s = 2 * s := by ring
    have hs4 : -s - s = -2 * s := by ring
    have hs5 : -s - -s = 0 := by ring
    change ((1 + c) / 2) * (((1 + c) / 2) * (s - s) ^ 2 + ((1 - c) / 2) * (s - -s) ^ 2) +
        ((1 - c) / 2) * (((1 + c) / 2) * (-s - s) ^ 2 + ((1 - c) / 2) * (-s - -s) ^ 2) = _
    rw [hs1, hs3, hs4, hs5]
    have hmul : 4 * s ^ 2 = 4 * (1 - ε * p) := by rw [hs2]
    calc ((1 + c) / 2) * (((1 + c) / 2) * 0 ^ 2 + ((1 - c) / 2) * (2 * s) ^ 2) +
          ((1 - c) / 2) * (((1 + c) / 2) * (-2 * s) ^ 2 + ((1 - c) / 2) * 0 ^ 2)
        = (1 - c) * (1 + c) * (4 * s ^ 2) / 2 := by ring
      _ = (1 - c) * (1 + c) * (4 * (1 - ε * p)) / 2 := by rw [hmul]
      _ = 2 * (1 - ε * p) * (1 - c) * (1 + c) := by ring
  have hdw : ∀ x, youngPairing (constYM₁ p ε c x) doubleWell = (ε * p) ^ 2 := fun x ↦ by
    rw [youngPairing_apply, constYM₁_apply, integral_two_dirac hw₁ hw₂ doubleWell]
    have hd1 : doubleWell s = (ε * p) ^ 2 := by
      rw [doubleWell_def, hs2]
      ring
    have hd2 : doubleWell (-s) = (ε * p) ^ 2 := by rw [doubleWell_neg]; exact hd1
    change ((1 + c) / 2) * doubleWell s + ((1 - c) / 2) * doubleWell (-s) = (ε * p) ^ 2
    rw [hd1, hd2]
    ring
  rw [graphonGL_def, graphonDirichlet_def, graphonFunctional_def, graphonDoubleWell_def]
  simp_rw [hdir, hdw, integral_mul_const, integral_const, smul_eq_mul, probReal_univ, one_mul]
  field_simp

/-- The mean-corrected homogeneous Young measure with support `{±√(1 - ε p)}` and spatial mean
exactly equal to `c` when `|c| ≤ √(1 - ε p)` and `ε * p < 1`. -/
noncomputable def constYM₁ExactMean (p ε c : ℝ) : ℝ → Measure ℝ :=
  fun _ ↦
    let s := Real.sqrt (1 - ε * p)
    ENNReal.ofReal ((1 + c / s) / 2) • Measure.dirac s +
      ENNReal.ofReal ((1 - c / s) / 2) • Measure.dirac (-s)

/-- When `|c| ≤ √(1 - ε p)`, `0 ≤ ε * p`, and `ε * p < 1`, `constYM₁ExactMean p ε c` is a bounded
Young measure of radius `1` with spatial mean `c`. -/
theorem constYM₁ExactMean_spec {p ε c : ℝ} (hεp₀ : 0 ≤ ε * p) (hεp₁ : ε * p < 1)
    (hc : |c| ≤ Real.sqrt (1 - ε * p)) :
    IsBoundedYoungMeasure unitMeasure (constYM₁ExactMean p ε c) 1 ∧
      ∫ x, ∫ t, t ∂(constYM₁ExactMean p ε c x) ∂unitMeasure = c := by
  let s : ℝ := Real.sqrt (1 - ε * p)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_le : s ≤ 1 := (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
  have hcs : |c / s| ≤ 1 := by
    rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]
    exact hc
  have hcb := abs_le.mp hcs
  have hw₁ : 0 ≤ (1 + c / s) / 2 := by linarith
  have hw₂ : 0 ≤ (1 - c / s) / 2 := by linarith
  have : IsProbabilityMeasure (constYM₁ExactMean p ε c 0) :=
    isProbabilityMeasure_two_dirac hw₁ hw₂ (by ring)
  have hym : IsYoungMeasure (constYM₁ExactMean p ε c) :=
    isYoungMeasure_const (constYM₁ExactMean p ε c 0)
  refine ⟨⟨hym, zero_le_one, .of_forall fun _ ↦ ?_⟩, ?_⟩
  · exact two_dirac_compl_eq_zero (by rw [abs_of_pos hs_pos]; exact hs_le)
      (by rw [abs_neg, abs_of_pos hs_pos]; exact hs_le)
  · have hinner : ∀ x, ∫ t, t ∂(constYM₁ExactMean p ε c x) = c := fun _ ↦ by
      change ∫ t, t ∂(ENNReal.ofReal ((1 + c / s) / 2) • Measure.dirac s +
        ENNReal.ofReal ((1 - c / s) / 2) • Measure.dirac (-s)) = c
      rw [integral_two_dirac hw₁ hw₂ (fun t ↦ t)]
      have : ((1 + c / s) / 2) * s + ((1 - c / s) / 2) * (-s) = (c / s) * s := by ring
      rw [this, div_mul_cancel₀ c hs_pos.ne']
    simp_rw [hinner, integral_const, smul_eq_mul, probReal_univ, one_mul]

private lemma integrable_pow_of_ae_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ}
    (hmem : ∀ᵐ t ∂μ, t ∈ Set.Icc (-R) R) (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k) μ := by
  refine Integrable.of_bound ((continuous_id.pow k).aestronglyMeasurable) (R ^ k)
    (hmem.mono fun t ht ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) k

private lemma boundedYoungMeasure_const_decomp {R : ℝ} (p : ℝ) {ε c : ℝ} (hε : ε ≠ 0)
    {η : ℝ → Measure ℝ} (hη : IsBoundedYoungMeasure unitMeasure η R)
    (hmean : ∫ x, ∫ t, t ∂(η x) ∂unitMeasure = c) :
    graphonGL (fun _ _ ↦ p) ε η =
      (1 / ε) * (∫ x, ∫ t, (t ^ 2 - (1 - ε * p)) ^ 2 ∂(η x) ∂unitMeasure) -
        2 * p * c ^ 2 - (1 / ε) * (1 - ε * p) ^ 2 + 1 / ε := by
  have hR_nn : 0 ≤ R := hη.nonneg
  let f₁ : ℝ → ℝ := fun x ↦ ∫ t, t ∂(η x)
  let f₂ : ℝ → ℝ := fun x ↦ ∫ t, t ^ 2 ∂(η x)
  let f₄ : ℝ → ℝ := fun x ↦ ∫ t, t ^ 4 ∂(η x)
  have hint_cont : ∀ {g : ℝ → ℝ}, Continuous g →
      Integrable (fun x ↦ ∫ t, g t ∂(η x)) unitMeasure := fun {g} hg ↦ by
    have hg_eq : (fun x ↦ ∫ t, g t ∂(η x)) =ᵐ[unitMeasure]
        fun x ↦ youngPairing (η x) (clampToBCF hR_nn hg) :=
      hη.ae_mem_Icc.mono fun x hx ↦ by
        dsimp only
        rw [youngPairing_apply]
        exact integral_congr_ae (hx.mono fun t ht ↦ (clampToBCF_eq_of_mem_Icc hR_nn hg ht).symm)
    refine (Integrable.of_bound
      (hη.isYoungMeasure.stronglyMeasurable_youngPairing
        (clampToBCF hR_nn hg).continuous.stronglyMeasurable).aestronglyMeasurable
      ‖clampToBCF hR_nn hg‖ (.of_forall fun x ↦ ?_)).congr hg_eq.symm
    have := hη.isYoungMeasure.isProbabilityMeasure x
    rw [Real.norm_eq_abs]
    exact abs_youngPairing_boundedContinuousFunction_le (η x) _
  have hf₁_int : Integrable f₁ unitMeasure := hint_cont continuous_id
  have hf₂_int : Integrable f₂ unitMeasure := hint_cont (continuous_id.pow 2)
  have hf₄_int : Integrable f₄ unitMeasure := hint_cont (continuous_id.pow 4)
  have hprod_ae : ∀ᵐ q : ℝ × ℝ ∂unitProdMeasure,
      (∫ s : ℝ × ℝ, (s.1 - s.2) ^ 2 ∂((η q.1).prod (η q.2))) =
        f₂ q.1 - 2 * f₁ q.1 * f₁ q.2 + f₂ q.2 := by
    have hae1 :=
      (Measure.quasiMeasurePreserving_fst (μ := unitMeasure) (ν := unitMeasure)).ae hη.ae_mem_Icc
    have hae2 :=
      (Measure.quasiMeasurePreserving_snd (μ := unitMeasure) (ν := unitMeasure)).ae hη.ae_mem_Icc
    filter_upwards [hae1, hae2] with q hq1 hq2
    have := hη.isYoungMeasure.isProbabilityMeasure q.1
    have := hη.isYoungMeasure.isProbabilityMeasure q.2
    have hq_prod : ∀ᵐ s : ℝ × ℝ ∂((η q.1).prod (η q.2)),
        s.1 ∈ Set.Icc (-R) R ∧ s.2 ∈ Set.Icc (-R) R :=
      ((Measure.quasiMeasurePreserving_fst (μ := η q.1) (ν := η q.2)).ae hq1).and
        ((Measure.quasiMeasurePreserving_snd (μ := η q.1) (ν := η q.2)).ae hq2)
    have hint_sq : Integrable (fun s : ℝ × ℝ ↦ (s.1 - s.2) ^ 2) ((η q.1).prod (η q.2)) := by
      refine Integrable.of_bound (by fun_prop : Continuous fun s : ℝ × ℝ ↦
          (s.1 - s.2) ^ 2).aestronglyMeasurable ((2 * R) ^ 2) (hq_prod.mono fun s ⟨hs1, hs2⟩ ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (s.1 - s.2)]
      have h1 : |s.1| ≤ R := abs_le.mpr hs1
      have h2 : |s.2| ≤ R := abs_le.mpr hs2
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
    have hi1x := integrable_pow_of_ae_mem_Icc hq1 1
    have hi2x := integrable_pow_of_ae_mem_Icc hq1 2
    have hi1y := integrable_pow_of_ae_mem_Icc hq2 1
    have hi2y := integrable_pow_of_ae_mem_Icc hq2 2
    simp only [pow_one] at hi1x hi1y
    rw [integral_prod _ hint_sq]
    have hinner : ∀ a : ℝ, ∫ b : ℝ, (a - b) ^ 2 ∂(η q.2) = a ^ 2 - 2 * a * f₁ q.2 + f₂ q.2 :=
      fun a ↦ by
        have heq : (fun b : ℝ ↦ (a - b) ^ 2) = fun b ↦ (a ^ 2 - (2 * a) * b) + b ^ 2 := by
          ext b; ring
        have hi_2a : Integrable (fun b : ℝ ↦ (2 * a) * b) (η q.2) := hi1y.const_mul (2 * a)
        have hi_sub : Integrable (fun b : ℝ ↦ a ^ 2 - (2 * a) * b) (η q.2) :=
          (integrable_const (a ^ 2)).sub hi_2a
        have hsub : ∫ b : ℝ, (a ^ 2 - (2 * a) * b) ∂(η q.2) = a ^ 2 - 2 * a * f₁ q.2 := by
          rw [integral_sub (integrable_const (a ^ 2)) hi_2a,
            integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
        rw [heq, integral_add hi_sub hi2y, hsub]
    simp_rw [hinner]
    have hx_eq : (fun a : ℝ ↦ a ^ 2 - 2 * a * f₁ q.2 + f₂ q.2) =
        fun a : ℝ ↦ (a ^ 2 - a * (2 * f₁ q.2)) + f₂ q.2 := by
      ext a; ring
    have hi_mul : Integrable (fun a : ℝ ↦ a * (2 * f₁ q.2)) (η q.1) :=
      hi1x.mul_const (2 * f₁ q.2)
    have hx_sub_int : Integrable (fun a : ℝ ↦ a ^ 2 - a * (2 * f₁ q.2)) (η q.1) :=
      hi2x.sub hi_mul
    have hx_sub : ∫ a : ℝ, (a ^ 2 - a * (2 * f₁ q.2)) ∂(η q.1) = f₂ q.1 - 2 * f₁ q.1 * f₁ q.2 := by
      rw [integral_sub hi2x hi_mul, integral_mul_const]
      change f₂ q.1 - f₁ q.1 * (2 * f₁ q.2) = f₂ q.1 - 2 * f₁ q.1 * f₁ q.2
      ring
    rw [hx_eq, integral_add hx_sub_int (integrable_const (f₂ q.2)),
      hx_sub, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hdir_val :
      graphonDirichlet (fun _ _ ↦ p) η = 2 * p * ∫ x, f₂ x ∂unitMeasure - 2 * p * c ^ 2 := by
    have hae_mul : (fun q : ℝ × ℝ ↦ p * ∫ s, (s.1 - s.2) ^ 2 ∂((η q.1).prod (η q.2))) =ᵐ[
        unitProdMeasure] fun q ↦ p * (f₂ q.1 - 2 * f₁ q.1 * f₁ q.2 + f₂ q.2) :=
      hprod_ae.mono fun q hq ↦ by dsimp only; rw [hq]
    have hf1_prod : Integrable (fun q : ℝ × ℝ ↦ f₁ q.1 * f₁ q.2) unitProdMeasure :=
      Integrable.op_fst_snd continuous_mul ⟨1, fun x y ↦ by rw [one_mul]; exact norm_mul_le x y⟩
        hf₁_int hf₁_int
    have hf2_fst : Integrable (fun q : ℝ × ℝ ↦ f₂ q.1) unitProdMeasure :=
      hf₂_int.comp_fst unitMeasure
    have hf2_snd : Integrable (fun q : ℝ × ℝ ↦ f₂ q.2) unitProdMeasure :=
      hf₂_int.comp_snd unitMeasure
    have hsplit : (fun q : ℝ × ℝ ↦ f₂ q.1 - 2 * f₁ q.1 * f₁ q.2 + f₂ q.2) =
        fun q : ℝ × ℝ ↦ (f₂ q.1 - 2 * (f₁ q.1 * f₁ q.2)) + f₂ q.2 := by
      ext q; ring
    have hsub_int : Integrable (fun q : ℝ × ℝ ↦ f₂ q.1 - 2 * (f₁ q.1 * f₁ q.2)) unitProdMeasure :=
      hf2_fst.sub (hf1_prod.const_mul 2)
    have hsub : ∫ q : ℝ × ℝ, (f₂ q.1 - 2 * (f₁ q.1 * f₁ q.2)) ∂unitProdMeasure =
        (∫ x, f₂ x ∂unitMeasure) - 2 * c ^ 2 := by
      rw [integral_sub hf2_fst (hf1_prod.const_mul 2), integral_const_mul, unitProdMeasure_def,
        integral_fun_fst, probReal_univ, one_smul, integral_prod_mul f₁ f₁, hmean]
      ring
    rw [graphonDirichlet_def, graphonFunctional_def, integral_congr_ae hae_mul, integral_const_mul,
      hsplit, integral_add hsub_int hf2_snd, hsub,
      unitProdMeasure_def, integral_fun_snd, probReal_univ, one_smul]
    ring
  have hdw_eq : graphonDoubleWell doubleWell η =
      (∫ x, f₄ x ∂unitMeasure) - 2 * (∫ x, f₂ x ∂unitMeasure) + 1 := by
    have hae_dw : (fun x ↦ youngPairing (η x) doubleWell) =ᵐ[unitMeasure]
        fun x ↦ f₄ x - 2 * f₂ x + 1 :=
      hη.ae_mem_Icc.mono fun x hx ↦ by
        dsimp only
        have := hη.isYoungMeasure.isProbabilityMeasure x
        have hi2 := integrable_pow_of_ae_mem_Icc hx 2
        have hi4 := integrable_pow_of_ae_mem_Icc hx 4
        rw [youngPairing_apply]
        have heq : (fun t : ℝ ↦ doubleWell t) = fun t ↦ (t ^ 4 - 2 * t ^ 2) + 1 := by
          ext t; rw [doubleWell_def]; ring
        have hi_sub : Integrable (fun t : ℝ ↦ t ^ 4 - 2 * t ^ 2) (η x) :=
          hi4.sub (hi2.const_mul 2)
        have hsub : ∫ t, (t ^ 4 - 2 * t ^ 2) ∂(η x) = f₄ x - 2 * f₂ x := by
          rw [integral_sub hi4 (hi2.const_mul 2), integral_const_mul]
        rw [heq, integral_add hi_sub (integrable_const (1 : ℝ)), hsub,
          integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hsplit : (fun x ↦ f₄ x - 2 * f₂ x + 1) = fun x ↦ (f₄ x - 2 * f₂ x) + 1 := rfl
    have hsub_int : Integrable (fun x ↦ f₄ x - 2 * f₂ x) unitMeasure :=
      hf₄_int.sub (hf₂_int.const_mul 2)
    have hsub : ∫ x, (f₄ x - 2 * f₂ x) ∂unitMeasure =
        (∫ x, f₄ x ∂unitMeasure) - 2 * (∫ x, f₂ x ∂unitMeasure) := by
      rw [integral_sub hf₄_int (hf₂_int.const_mul 2), integral_const_mul]
    rw [graphonDoubleWell_def, integral_congr_ae hae_dw, hsplit,
      integral_add hsub_int (integrable_const (1 : ℝ)), hsub,
      integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hsh_eq : (∫ x, ∫ t, (t ^ 2 - (1 - ε * p)) ^ 2 ∂(η x) ∂unitMeasure) =
      (∫ x, f₄ x ∂unitMeasure) - 2 * (1 - ε * p) * (∫ x, f₂ x ∂unitMeasure) +
        (1 - ε * p) ^ 2 := by
    have hae_sh : (fun x ↦ ∫ t, (t ^ 2 - (1 - ε * p)) ^ 2 ∂(η x)) =ᵐ[unitMeasure]
        fun x ↦ f₄ x - 2 * (1 - ε * p) * f₂ x + (1 - ε * p) ^ 2 :=
      hη.ae_mem_Icc.mono fun x hx ↦ by
        dsimp only
        have := hη.isYoungMeasure.isProbabilityMeasure x
        have hi2 := integrable_pow_of_ae_mem_Icc hx 2
        have hi4 := integrable_pow_of_ae_mem_Icc hx 4
        have heq : (fun t : ℝ ↦ (t ^ 2 - (1 - ε * p)) ^ 2) =
            fun t ↦ (t ^ 4 - 2 * (1 - ε * p) * t ^ 2) + (1 - ε * p) ^ 2 := by
          ext t; ring
        have hi_sub : Integrable (fun t : ℝ ↦ t ^ 4 - 2 * (1 - ε * p) * t ^ 2) (η x) :=
          hi4.sub (hi2.const_mul _)
        have hsub : ∫ t, (t ^ 4 - 2 * (1 - ε * p) * t ^ 2) ∂(η x) =
            f₄ x - 2 * (1 - ε * p) * f₂ x := by
          rw [integral_sub hi4 (hi2.const_mul _), integral_const_mul]
        rw [heq, integral_add hi_sub (integrable_const _), hsub,
          integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hsplit : (fun x ↦ f₄ x - 2 * (1 - ε * p) * f₂ x + (1 - ε * p) ^ 2) =
        fun x ↦ (f₄ x - 2 * (1 - ε * p) * f₂ x) + (1 - ε * p) ^ 2 := rfl
    have hsub_int : Integrable (fun x ↦ f₄ x - 2 * (1 - ε * p) * f₂ x) unitMeasure :=
      hf₄_int.sub (hf₂_int.const_mul _)
    have hsub : ∫ x, (f₄ x - 2 * (1 - ε * p) * f₂ x) ∂unitMeasure =
        (∫ x, f₄ x ∂unitMeasure) - 2 * (1 - ε * p) * (∫ x, f₂ x ∂unitMeasure) := by
      rw [integral_sub hf₄_int (hf₂_int.const_mul _), integral_const_mul]
    rw [integral_congr_ae hae_sh, hsplit,
      integral_add hsub_int (integrable_const _), hsub,
      integral_const, smul_eq_mul, probReal_univ, one_mul]
  rw [graphonGL_def, hdir_val, hdw_eq, hsh_eq]
  field_simp [hε]
  ring

/-- Global optimality of `constYM₁ExactMean p ε c` for `graphonGL (fun _ _ ↦ p) ε` among all
bounded Young measures `ν : BoundedYoungMeasure ℝ unitMeasure R` satisfying the mean-value
constraint `∫ x, ∫ t, t ∂(ν.toFun x) ∂unitMeasure = c` when `0 < ε`, `0 ≤ ε * p < 1`, and
`|c| ≤ √(1 - ε p)`. -/
theorem constYM₁ExactMean_isMinOn {R p ε c : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hεp₀ : 0 ≤ ε * p)
    (hεp₁ : ε * p < 1) (hc : |c| ≤ Real.sqrt (1 - ε * p)) :
    let hspec := constYM₁ExactMean_spec hεp₀ hεp₁ hc
    let ν₀ : BoundedYoungMeasure ℝ unitMeasure R :=
      ⟨constYM₁ExactMean p ε c, hspec.1.mono hR⟩
    IsMinOn (fun ν : BoundedYoungMeasure ℝ unitMeasure R ↦ graphonGL (fun _ _ ↦ p) ε ν.toFun)
      {ν : BoundedYoungMeasure ℝ unitMeasure R |
        ∫ x, ∫ t, t ∂(ν.toFun x) ∂unitMeasure = c} ν₀ := by
  intro hspec ν₀ ν hν_mean
  change ∫ x, ∫ t, t ∂(ν.toFun x) ∂unitMeasure = c at hν_mean
  have h0 := boundedYoungMeasure_const_decomp p hε.ne' ν₀.isBounded hspec.2
  have h1 := boundedYoungMeasure_const_decomp p hε.ne' ν.isBounded hν_mean
  let s : ℝ := Real.sqrt (1 - ε * p)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hcs : |c / s| ≤ 1 := by
    rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]
    exact hc
  have hcb := abs_le.mp hcs
  have hw₁ : 0 ≤ (1 + c / s) / 2 := by linarith
  have hw₂ : 0 ≤ (1 - c / s) / 2 := by linarith
  have hs2 : (s ^ 2 - (1 - ε * p)) ^ 2 = 0 := by
    have : s ^ 2 = 1 - ε * p := Real.sq_sqrt (by linarith)
    rw [this, sub_self, zero_pow (by norm_num)]
  have hzero : (∫ x, ∫ t, (t ^ 2 - (1 - ε * p)) ^ 2 ∂(ν₀.toFun x) ∂unitMeasure) = 0 := by
    have hpt : ∀ x, ∫ t, (t ^ 2 - (1 - ε * p)) ^ 2 ∂(ν₀.toFun x) = 0 := fun _ ↦ by
      change ∫ t, (t ^ 2 - (1 - ε * p)) ^ 2 ∂(ENNReal.ofReal ((1 + c / s) / 2) • Measure.dirac s +
        ENNReal.ofReal ((1 - c / s) / 2) • Measure.dirac (-s)) = 0
      rw [integral_two_dirac hw₁ hw₂]
      simp [hs2]
    simp_rw [hpt, integral_zero]
  have hnn : 0 ≤ ∫ x, ∫ t, (t ^ 2 - (1 - ε * p)) ^ 2 ∂(ν.toFun x) ∂unitMeasure :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  change graphonGL (fun _ _ ↦ p) ε ν₀.toFun ≤ graphonGL (fun _ _ ↦ p) ε ν.toFun
  rw [h0, h1, hzero, mul_zero]
  have hmul_nn : 0 ≤ (1 / ε) * ∫ x, ∫ t, (t ^ 2 - (1 - ε * p)) ^ 2 ∂(ν.toFun x) ∂unitMeasure :=
    mul_nonneg (one_div_nonneg.mpr hε.le) hnn
  linarith

/-- The single-interface Young measure `ν^{(2)}_x = δ_{u(x)}` where `u(x) = -√(1 - ε p)` on
`(0, (1 - c) / 2)` and `u(x) = √(1 - ε p)` on `[(1 - c) / 2, 1)`. -/
noncomputable def constYM₂Fn (p ε c : ℝ) (x : ℝ) : ℝ :=
  if x < (1 - c) / 2 then -Real.sqrt (1 - ε * p) else Real.sqrt (1 - ε * p)

/-- The Dirac Young measure associated with `constYM₂Fn p ε c`. -/
noncomputable def constYM₂ (p ε c : ℝ) : ℝ → Measure ℝ :=
  fun x ↦ Measure.dirac (constYM₂Fn p ε c x)

private lemma measurable_constYM₂Fn (p ε c : ℝ) : Measurable (constYM₂Fn p ε c) :=
  Measurable.ite (measurableSet_Iio) measurable_const measurable_const

/-- `constYM₂ p ε c` is a Young measure. -/
theorem isYoungMeasure_constYM₂ (p ε c : ℝ) : IsYoungMeasure (constYM₂ p ε c) :=
  isYoungMeasure_dirac (measurable_constYM₂Fn p ε c)

/-- When `0 ≤ ε * p`, `constYM₂ p ε c` is a bounded Young measure of radius `1`. -/
theorem isBoundedYoungMeasure_constYM₂ {p ε c : ℝ} (hεp₀ : 0 ≤ ε * p) :
    IsBoundedYoungMeasure unitMeasure (constYM₂ p ε c) 1 := by
  refine IsBoundedYoungMeasure.dirac zero_le_one (measurable_constYM₂Fn p ε c)
    (.of_forall fun x ↦ ?_)
  have hs_le : Real.sqrt (1 - ε * p) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
  have hs_nn : 0 ≤ Real.sqrt (1 - ε * p) := Real.sqrt_nonneg _
  dsimp only [constYM₂Fn]
  split_ifs
  · rwa [abs_neg, abs_of_nonneg hs_nn]
  · rwa [abs_of_nonneg hs_nn]

/-- Spatial mean of `constYM₂ p ε c`: `∫_0^1 ∫ λ dν^{(2)}_x(λ) dx = c * √(1 - ε p)`. -/
theorem constYM₂_mean {p ε c : ℝ} (hc : |c| ≤ 1) :
    ∫ x, ∫ t, t ∂(constYM₂ p ε c x) ∂unitMeasure = c * Real.sqrt (1 - ε * p) := by
  have hcb := abs_le.mp hc
  let a : ℝ := (1 - c) / 2
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith
  have ha1 : a ≤ 1 := by dsimp only [a]; linarith
  let s : ℝ := Real.sqrt (1 - ε * p)
  have hinner : ∀ x, ∫ t, t ∂(constYM₂ p ε c x) = constYM₂Fn p ε c x := fun x ↦ by
    simp [constYM₂]
  simp_rw [hinner]
  have hsplit : (fun x ↦ constYM₂Fn p ε c x) =
      fun x ↦ s - (2 * s) * (Set.Iio a).indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    by_cases hx : x < a
    · simp [constYM₂Fn, a, s, hx]; ring
    · simp [constYM₂Fn, a, s, hx]
  have hint_ind : Integrable (fun x ↦ (2 * s) * (Set.Iio a).indicator (fun _ ↦ (1 : ℝ)) x)
      unitMeasure :=
    ((integrable_indicator_iff measurableSet_Iio).mpr
      (integrableOn_const (hs := measure_ne_top unitMeasure _))).const_mul (2 * s)
  have hmeas_a : unitMeasure.real (Set.Iio a) = a := by
    rw [measureReal_def, unitMeasure_def, Measure.restrict_apply measurableSet_Iio,
      Set.Iio_inter_Ioo, min_eq_left ha1, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ha0]
  rw [hsplit, integral_sub (integrable_const s) hint_ind, integral_const_mul, integral_const,
    smul_eq_mul, probReal_univ, one_mul, integral_indicator measurableSet_Iio, setIntegral_const,
    smul_eq_mul, mul_one, hmeas_a]
  dsimp only [a, s]
  ring

/-- Exact evaluation of `graphonGL W ε` on `constYM₂ p ε c`:
for any symmetric integrable kernel `W`,
`graphonGL W ε (constYM₂ p ε c) = 8 (1 - ε p) ∫_{(0, (1 - c)/2) × ((1 - c)/2, 1)} W + ε p^2`. -/
theorem graphonGL_constYM₂ {W : ℝ → ℝ → ℝ}
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_symm : ∀ x y, W x y = W y x) {p ε c : ℝ} (hεp : ε * p ≤ 1) :
    graphonGL W ε (constYM₂ p ε c) =
      8 * (1 - ε * p) *
          (∫ q in Set.Ioo (0 : ℝ) ((1 - c) / 2) ×ˢ Set.Ioo ((1 - c) / 2) 1,
            W q.1 q.2 ∂unitProdMeasure) +
        ε * p ^ 2 := by
  let a : ℝ := (1 - c) / 2
  let s : ℝ := Real.sqrt (1 - ε * p)
  have hs2 : s ^ 2 = 1 - ε * p := Real.sq_sqrt (by linarith)
  have hdir_ae : ∀ᵐ q : ℝ × ℝ ∂unitProdMeasure, q.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      q.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ((Measure.quasiMeasurePreserving_fst (μ := unitMeasure) (ν := unitMeasure)).ae
      ae_mem_unitOpenInterval).and
      ((Measure.quasiMeasurePreserving_snd (μ := unitMeasure) (ν := unitMeasure)).ae
        ae_mem_unitOpenInterval)
  let R₁ : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo a 1
  let R₂ : Set (ℝ × ℝ) := Set.Ioo a 1 ×ˢ Set.Ioo (0 : ℝ) a
  have hR₁ : MeasurableSet R₁ := measurableSet_Ioo.prod measurableSet_Ioo
  have hR₂ : MeasurableSet R₂ := measurableSet_Ioo.prod measurableSet_Ioo
  have hae_diff : (fun q : ℝ × ℝ ↦ W q.1 q.2 * (constYM₂Fn p ε c q.1 - constYM₂Fn p ε c q.2) ^ 2)
      =ᵐ[unitProdMeasure]
      fun q ↦ (4 * (1 - ε * p)) * (R₁.indicator (Function.uncurry W) q +
        R₂.indicator (Function.uncurry W) q) := by
    have hsing : unitMeasure {a} = 0 := by simp [unitMeasure_def]
    have hae_ne : ∀ᵐ x ∂unitMeasure, x ≠ a := ae_iff.mpr (by simpa [not_not] using hsing)
    have hneq1 : ∀ᵐ q : ℝ × ℝ ∂unitProdMeasure, q.1 ≠ a :=
      (Measure.quasiMeasurePreserving_fst (μ := unitMeasure) (ν := unitMeasure)).ae hae_ne
    have hneq2 : ∀ᵐ q : ℝ × ℝ ∂unitProdMeasure, q.2 ≠ a :=
      (Measure.quasiMeasurePreserving_snd (μ := unitMeasure) (ν := unitMeasure)).ae hae_ne
    filter_upwards [hdir_ae, hneq1, hneq2] with q ⟨⟨hq10, hq11⟩, ⟨hq20, hq21⟩⟩ hne1 hne2
    dsimp only [constYM₂Fn, R₁, R₂]
    rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
    · have hm1 : q ∉ Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo a 1 := fun h ↦ h.2.1.not_ge h2.le
      have hm2 : q ∉ Set.Ioo a 1 ×ˢ Set.Ioo (0 : ℝ) a := fun h ↦ h.1.1.not_ge h1.le
      simp [a, h1, h2, hm1, hm2]
    · have hm1 : q ∈ Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo a 1 := ⟨⟨hq10, h1⟩, ⟨h2, hq21⟩⟩
      have hm2 : q ∉ Set.Ioo a 1 ×ˢ Set.Ioo (0 : ℝ) a := fun h ↦ h.1.1.not_ge h1.le
      have hnot2 : ¬(q.2 < a) := h2.not_gt
      simp only [a] at h1 hnot2 hm1 hm2 ⊢
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2),
        Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2]
      have hsq' : (-s - s) ^ 2 = 4 * (1 - ε * p) := by
        calc (-s - s) ^ 2 = 4 * s ^ 2 := by ring
          _ = 4 * (1 - ε * p) := by rw [hs2]
      change W q.1 q.2 * (-s - s) ^ 2 = 4 * (1 - ε * p) * (W q.1 q.2 + 0)
      rw [hsq', add_zero, mul_comm]
    · have hm1 : q ∉ Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo a 1 := fun h ↦ h.1.2.not_ge h1.le
      have hm2 : q ∈ Set.Ioo a 1 ×ˢ Set.Ioo (0 : ℝ) a := ⟨⟨h1, hq11⟩, ⟨hq20, h2⟩⟩
      have hnot1 : ¬(q.1 < a) := h1.not_gt
      simp only [a] at hnot1 h2 hm1 hm2 ⊢
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2]
      have hsq' : (s - -s) ^ 2 = 4 * (1 - ε * p) := by
        calc (s - -s) ^ 2 = 4 * s ^ 2 := by ring
          _ = 4 * (1 - ε * p) := by rw [hs2]
      change W q.1 q.2 * (s - -s) ^ 2 = 4 * (1 - ε * p) * (0 + W q.1 q.2)
      rw [hsq', zero_add, mul_comm]
    · have hm1 : q ∉ Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo a 1 := fun h ↦ h.1.2.not_ge h1.le
      have hm2 : q ∉ Set.Ioo a 1 ×ˢ Set.Ioo (0 : ℝ) a := fun h ↦ h.2.2.not_ge h2.le
      have hnot1 : ¬(q.1 < a) := h1.not_gt
      have hnot2 : ¬(q.2 < a) := h2.not_gt
      simp [a, hnot1, hnot2, hm1, hm2]
  have hint₁ : Integrable (R₁.indicator (Function.uncurry W)) unitProdMeasure :=
    (integrable_indicator_iff hR₁).mpr hW_int.integrableOn
  have hint₂ : Integrable (R₂.indicator (Function.uncurry W)) unitProdMeasure :=
    (integrable_indicator_iff hR₂).mpr hW_int.integrableOn
  have hswap_eq : ∫ q in R₂, W q.1 q.2 ∂unitProdMeasure =
      ∫ q in R₁, W q.1 q.2 ∂unitProdMeasure := by
    rw [← integral_indicator hR₂, ← integral_indicator hR₁, unitProdMeasure_def,
      ← integral_prod_swap (R₁.indicator fun p' : ℝ × ℝ ↦ W p'.1 p'.2)]
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only
    by_cases hq : q ∈ R₂
    · have hqs : q.swap ∈ R₁ := ⟨hq.2, hq.1⟩
      simp only [R₁, R₂] at hq hqs ⊢
      rw [Set.indicator_of_mem hq, Set.indicator_of_mem hqs, Prod.fst_swap, Prod.snd_swap,
        hW_symm q.2 q.1]
    · have hqs : q.swap ∉ R₁ := fun hc' ↦ hq ⟨hc'.2, hc'.1⟩
      rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hqs]
  have hdir_val : graphonDirichlet W (constYM₂ p ε c) =
      8 * (1 - ε * p) * ∫ q in R₁, W q.1 q.2 ∂unitProdMeasure := by
    rw [graphonDirichlet_def,
      show constYM₂ p ε c = fun x ↦ Measure.dirac (constYM₂Fn p ε c x) from rfl,
      graphonFunctional_dirac, integral_congr_ae hae_diff,
      integral_const_mul, integral_add hint₁ hint₂,
      integral_indicator hR₁, integral_indicator hR₂]
    change 4 * (1 - ε * p) * ((∫ q in R₁, W q.1 q.2 ∂unitProdMeasure) +
      ∫ q in R₂, W q.1 q.2 ∂unitProdMeasure) = _
    rw [hswap_eq]
    ring
  have hdw_val : graphonDoubleWell doubleWell (constYM₂ p ε c) = (ε * p) ^ 2 := by
    rw [show constYM₂ p ε c = fun x ↦ Measure.dirac (constYM₂Fn p ε c x) from rfl,
      graphonDoubleWell_dirac]
    have hpt : ∀ x, doubleWell (constYM₂Fn p ε c x) = (ε * p) ^ 2 := fun x ↦ by
      dsimp only [constYM₂Fn]
      have hd1 : doubleWell s = (ε * p) ^ 2 := by
        rw [doubleWell_def, hs2]
        ring
      split_ifs
      · rw [doubleWell_neg]; exact hd1
      · exact hd1
    simp_rw [hpt, integral_const, smul_eq_mul, probReal_univ, one_mul]
  rw [graphonGL_def, hdir_val, hdw_val]
  field_simp
  ring

/-- Equality of `graphonGL` on `constYM₁` and `constYM₂` for any constant graphon `W ≡ w`,
demonstrating invariance under rapid oscillation (Section 7.1, `W ≡ 1` and `W ≡ p`). -/
theorem graphonGL_constYM₁_eq_constYM₂_const (w : ℝ) {p ε c : ℝ} (hc : |c| ≤ 1)
    (hεp : ε * p ≤ 1) :
    graphonGL (fun _ _ ↦ w) ε (constYM₁ p ε c) =
      graphonGL (fun _ _ ↦ w) ε (constYM₂ p ε c) ∧
      graphonGL (fun _ _ ↦ w) ε (constYM₁ p ε c) =
        2 * w * (1 - ε * p) * (1 - c) * (1 + c) + ε * p ^ 2 := by
  have hcb := abs_le.mp hc
  let a : ℝ := (1 - c) / 2
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith
  have ha1 : a ≤ 1 := by dsimp only [a]; linarith
  have hW_int : Integrable (Function.uncurry fun (_ _ : ℝ) ↦ w) unitProdMeasure :=
    integrable_const w
  have h1 := graphonGL_constYM₁ (fun _ _ ↦ w) hc hεp
  have h2 := graphonGL_constYM₂ hW_int (fun _ _ ↦ rfl) (c := c) hεp
  have hI1 : ∫ _q : ℝ × ℝ, w ∂unitProdMeasure = w := by
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hm1 : unitMeasure.real (Set.Ioo (0 : ℝ) a) = a := by
    rw [measureReal_def, unitMeasure_def, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right ha1), Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal ha0]
  have hm2 : unitMeasure.real (Set.Ioo a 1) = 1 - a := by
    rw [measureReal_def, unitMeasure_def, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_left ha0), Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
  have hI2 : ∫ _q in Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo a 1, w ∂unitProdMeasure =
      w * ((1 - c) * (1 + c) / 4) := by
    rw [setIntegral_const, smul_eq_mul, unitProdMeasure_def,
      MeasureTheory.measureReal_prod_prod, hm1, hm2]
    have halg : a * (1 - a) = (1 - c) * (1 + c) / 4 := by dsimp only [a]; ring
    rw [halg, mul_comm]
  rw [hI1] at h1
  change _ = 8 * (1 - ε * p) * (∫ _q in Set.Ioo (0 : ℝ) a ×ˢ Set.Ioo a 1, w ∂unitProdMeasure) +
    ε * p ^ 2 at h2
  rw [hI2] at h2
  have hcalc1 : 2 * (1 - ε * p) * (1 - c) * (1 + c) * w + ε * p ^ 2 =
      2 * w * (1 - ε * p) * (1 - c) * (1 + c) + ε * p ^ 2 := by ring
  have hcalc2 : 8 * (1 - ε * p) * (w * ((1 - c) * (1 + c) / 4)) + ε * p ^ 2 =
      2 * w * (1 - ε * p) * (1 - c) * (1 + c) + ε * p ^ 2 := by ring
  exact ⟨by rw [h1, h2, hcalc1, hcalc2], h1.trans hcalc1⟩

/-- The sharp-interface binary Young measure limit `\label{eq: const tv minimizer}`:
`ν_x = ((1 + c) / 2) δ_1 + ((1 - c) / 2) δ_{-1}`. -/
noncomputable def constTVYM (c : ℝ) : ℝ → Measure ℝ :=
  fun _ ↦
    ENNReal.ofReal ((1 + c) / 2) • Measure.dirac (1 : ℝ) +
      ENNReal.ofReal ((1 - c) / 2) • Measure.dirac (-1 : ℝ)

/-- `constTVYM c` is a binary Young measure for `|c| ≤ 1`. -/
theorem isBinaryYoungMeasure_constTVYM {c : ℝ} (hc : |c| ≤ 1) :
    IsBinaryYoungMeasure (constTVYM c) := by
  have hcb := abs_le.mp hc
  have : IsProbabilityMeasure (constTVYM c 0) :=
    isProbabilityMeasure_two_dirac (by linarith) (by linarith) (by ring)
  refine ⟨isYoungMeasure_const (constTVYM c 0), .of_forall fun _ ↦ ?_⟩
  have hpair : ({-1, 1} : Set ℝ) = ({1, -1} : Set ℝ) := by ext t; simp [or_comm]
  rw [hpair]
  exact two_dirac_pair_compl_eq_zero ((1 + c) / 2) ((1 - c) / 2) 1 (-1)

/-- As `ε → 0⁺`, `constYM₁ p ε c` converges narrowly to `constTVYM c` in
`YoungMeasureSpace ℝ unitMeasure`. -/
theorem tendsto_constYM₁_constTVYM (p : ℝ) {c : ℝ} (hc : |c| ≤ 1) :
    Tendsto (fun ε : ℝ ↦ (⟨constYM₁ p ε c, isYoungMeasure_constYM₁ hc⟩ :
        YoungMeasureSpace ℝ unitMeasure))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟨constTVYM c, (isBinaryYoungMeasure_constTVYM hc).1⟩) := by
  have hcb := abs_le.mp hc
  have hw₁ : 0 ≤ (1 + c) / 2 := by linarith
  have hw₂ : 0 ≤ (1 - c) / 2 := by linarith
  have hbin0 := (isBinaryYoungMeasure_constTVYM hc).1
  have hind : Topology.IsInducing (youngMeasurePairingMap unitMeasure) := ⟨rfl⟩
  rw [hind.tendsto_nhds_iff, tendsto_pi_nhds]
  rintro ⟨f, g, hg⟩
  have heval_ε : ∀ ε : ℝ,
      youngMeasurePairingMap unitMeasure ⟨constYM₁ p ε c, isYoungMeasure_constYM₁ hc⟩ ⟨f, ⟨g, hg⟩⟩ =
        (((1 + c) / 2) * f (Real.sqrt (1 - ε * p)) +
          ((1 - c) / 2) * f (-Real.sqrt (1 - ε * p))) * ∫ x, g x ∂unitMeasure := fun ε ↦ by
    change ∫ x, youngPairing (constYM₁ p ε c x) f * g x ∂unitMeasure = _
    have hpt : ∀ x, youngPairing (constYM₁ p ε c x) f =
        ((1 + c) / 2) * f (Real.sqrt (1 - ε * p)) +
          ((1 - c) / 2) * f (-Real.sqrt (1 - ε * p)) := fun _ ↦ by
      rw [youngPairing_apply, constYM₁_apply, integral_two_dirac hw₁ hw₂ f]
    simp_rw [hpt, integral_const_mul]
  have heval_0 :
      youngMeasurePairingMap unitMeasure ⟨constTVYM c, hbin0⟩ ⟨f, ⟨g, hg⟩⟩ =
        (((1 + c) / 2) * f 1 + ((1 - c) / 2) * f (-1)) * ∫ x, g x ∂unitMeasure := by
    change ∫ x, youngPairing (constTVYM c x) f * g x ∂unitMeasure = _
    have hpt : ∀ x, youngPairing (constTVYM c x) f =
        ((1 + c) / 2) * f 1 + ((1 - c) / 2) * f (-1) := fun _ ↦ by
      rw [youngPairing_apply, constTVYM, integral_two_dirac hw₁ hw₂ f]
    simp_rw [hpt, integral_const_mul]
  change Tendsto (fun ε : ℝ ↦
      youngMeasurePairingMap unitMeasure ⟨constYM₁ p ε c, isYoungMeasure_constYM₁ hc⟩
        (f, ⟨g, hg⟩))
    (𝓝[>] (0 : ℝ)) (𝓝 (youngMeasurePairingMap unitMeasure ⟨constTVYM c, hbin0⟩ (f, ⟨g, hg⟩)))
  simp_rw [heval_ε]
  rw [heval_0]
  have hsqrt : Tendsto (fun ε : ℝ ↦ Real.sqrt (1 - ε * p)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun ε : ℝ ↦ 1 - ε * p) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h0 : Tendsto (fun ε : ℝ ↦ 1 - ε * p) (𝓝 (0 : ℝ)) (𝓝 (1 - 0 * p)) :=
        (continuous_const.sub (continuous_id.mul continuous_const)).tendsto 0
      simpa only [zero_mul, sub_zero] using h0.mono_left nhdsWithin_le_nhds
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1
  exact (((tendsto_const_nhds.mul ((f.continuous.tendsto 1).comp hsqrt)).add
    (tendsto_const_nhds.mul ((f.continuous.tendsto (-1)).comp hsqrt.neg))).mul
    tendsto_const_nhds)

end ConstantYoungMeasures

section Oversaturation

private lemma tangent_doubleWell_eq (γ s : ℝ) :
    (s ^ 2 - 1) ^ 2 - ((γ ^ 2 - 1) ^ 2 + 4 * γ * (γ ^ 2 - 1) * (s - γ)) =
      (s - γ) ^ 2 * (2 * (γ ^ 2 - 1) + (s + γ) ^ 2) := by ring

/-- Tangent-line lower bound in the oversaturated regime `|γ| ≥ 1`:
`(s^2 - 1)^2 ≥ (γ^2 - 1)^2 + 4 γ (γ^2 - 1)(s - γ)`. -/
private lemma tangent_doubleWell_le {γ : ℝ} (hγ : 1 ≤ |γ|) (s : ℝ) :
    (γ ^ 2 - 1) ^ 2 + 4 * γ * (γ ^ 2 - 1) * (s - γ) ≤ (s ^ 2 - 1) ^ 2 := by
  have hγ2 : 0 ≤ γ ^ 2 - 1 := by
    have h1 : 1 ≤ γ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg γ]
    linarith
  have hrhs : 0 ≤ (s - γ) ^ 2 * (2 * (γ ^ 2 - 1) + (s + γ) ^ 2) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (by linarith) (sq_nonneg _))
  linarith [tangent_doubleWell_eq γ s]

/-- **Lemma (`\label{lem: oversaturation const case}`, rescaled part)**: when `n > 0` and
`|γ| ≥ 1`, the constant function `v^* ≡ γ` is the unique constrained minimizer of
`constRescaledEnergy n` under mean `(1 / n) ∑ i, v i = γ`, with value `n (γ^2 - 1)^2`. -/
theorem isMinOn_constRescaledEnergy_oversaturated {n : ℕ} (hn : 0 < n) {γ : ℝ} (hγ : 1 ≤ |γ|) :
    let vStar : Fin n → ℝ := fun _ ↦ γ
    (1 / (n : ℝ)) * ∑ i : Fin n, vStar i = γ ∧
      constRescaledEnergy n vStar = (n : ℝ) * (γ ^ 2 - 1) ^ 2 ∧
      IsMinOn (constRescaledEnergy n) {v | (1 / (n : ℝ)) * ∑ i : Fin n, v i = γ} vStar ∧
      ∀ v : Fin n → ℝ, (1 / (n : ℝ)) * ∑ i : Fin n, v i = γ →
        constRescaledEnergy n v ≤ constRescaledEnergy n vStar → v = vStar := by
  intro vStar
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmean : (1 / (n : ℝ)) * ∑ i : Fin n, vStar i = γ := by
    simp [vStar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn_pos.ne']
  have heval : constRescaledEnergy n vStar = (n : ℝ) * (γ ^ 2 - 1) ^ 2 := by
    simp [constRescaledEnergy_def, vStar, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hmin_and_eq : ∀ v : Fin n → ℝ, (1 / (n : ℝ)) * ∑ i : Fin n, v i = γ →
      constRescaledEnergy n vStar ≤ constRescaledEnergy n v ∧
        (constRescaledEnergy n v ≤ constRescaledEnergy n vStar → v = vStar) := fun v hv ↦ by
    have hsum_v : ∑ i : Fin n, v i = (n : ℝ) * γ := by
      rw [one_div] at hv
      field_simp [hn_pos.ne'] at hv
      linarith
    have hdiff_sum : ∑ i : Fin n, (v i - γ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsum_v, sub_self]
    have hge : constRescaledEnergy n vStar ≤ constRescaledEnergy n v := by
      rw [heval, constRescaledEnergy_def]
      calc (n : ℝ) * (γ ^ 2 - 1) ^ 2
          = ∑ i : Fin n, ((γ ^ 2 - 1) ^ 2 + 4 * γ * (γ ^ 2 - 1) * (v i - γ)) := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum, hdiff_sum, mul_zero, add_zero]
        _ ≤ ∑ i : Fin n, (v i ^ 2 - 1) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ tangent_doubleWell_le hγ (v i)
    refine ⟨hge, fun hle ↦ ?_⟩
    have heq : constRescaledEnergy n v = constRescaledEnergy n vStar := le_antisymm hle hge
    ext i
    rcases lt_or_eq_of_le hγ with hγ_gt | hγ_eq
    · have hγ2_pos : 0 < γ ^ 2 - 1 := by
        have h1 : 1 < γ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg γ]
        linarith
      have hterm_eq : constRescaledEnergy n v - constRescaledEnergy n vStar =
          ∑ j : Fin n, (v j - γ) ^ 2 * (2 * (γ ^ 2 - 1) + (v j + γ) ^ 2) := by
        rw [constRescaledEnergy_def, heval]
        have h0 : ∑ j : Fin n, ((γ ^ 2 - 1) ^ 2 + 4 * γ * (γ ^ 2 - 1) * (v j - γ)) =
            (n : ℝ) * (γ ^ 2 - 1) ^ 2 := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, hdiff_sum, mul_zero, add_zero]
        rw [← h0, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ tangent_doubleWell_eq γ (v j)
      have hsum0 : ∑ j : Fin n, (v j - γ) ^ 2 * (2 * (γ ^ 2 - 1) + (v j + γ) ^ 2) = 0 := by
        linarith
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (sq_nonneg _) (add_nonneg (by linarith) (sq_nonneg _))).mp hsum0 i
        (Finset.mem_univ i)
      have hpos : 0 < 2 * (γ ^ 2 - 1) + (v i + γ) ^ 2 := by positivity
      rcases mul_eq_zero.mp hj0 with hsq0 | hnz
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      · exact absurd hnz hpos.ne'
    · have hγ2_eq : γ ^ 2 - 1 = 0 := by
        have h1 : γ ^ 2 = 1 := by rw [← sq_abs, ← hγ_eq]; norm_num
        linarith
      rw [heval, hγ2_eq, zero_pow (by norm_num), mul_zero, constRescaledEnergy_def] at heq
      have hbin : ∀ j : Fin n, v j = 1 ∨ v j = -1 := fun j ↦ by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp heq j
          (Finset.mem_univ j)
        exact sq_eq_one_iff.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp h0))
      rcases eq_or_eq_neg_of_abs_eq hγ_eq.symm with rfl | rfl
      · have hle1 : ∀ j : Fin n, v j ≤ 1 := fun j ↦ by
          rcases hbin j with h | h <;> linarith
        have hdiff_nn : ∑ j : Fin n, (1 - v j) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, hsum_v, mul_one, sub_self]
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hle1 j)).mp
          hdiff_nn i (Finset.mem_univ i)
        linarith
      · have hge1 : ∀ j : Fin n, -1 ≤ v j := fun j ↦ by
          rcases hbin j with h | h <;> linarith
        have hdiff_nn : ∑ j : Fin n, (v j - (-1)) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hsum_v]
          ring
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hge1 j)).mp
          hdiff_nn i (Finset.mem_univ i)
        linarith
  exact ⟨hmean, heval, fun v hv ↦ (hmin_and_eq v hv).1, fun v hv hle ↦ (hmin_and_eq v hv).2 hle⟩

/-- **Lemma (`\label{lem: oversaturation const case}`, graph-GL part)**: when `n > 0`, `0 < ε`,
`ε * p < 1`, and `√(1 - ε p) ≤ |c|`, the constant function `u^* ≡ c` is the unique constrained
minimizer of `graphGL n (fun _ _ ↦ p) ε` under mean `(1 / n) ∑ i, u i = c`, with minimum energy
`(1 / ε) * doubleWell c = (1 / ε) * (c^2 - 1)^2`. -/
theorem isMinOn_constGraphGL_oversaturated {n : ℕ} (hn : 0 < n) (p : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hεp : ε * p < 1) {c : ℝ} (hc : Real.sqrt (1 - ε * p) ≤ |c|) :
    let uStar : Fin n → ℝ := fun _ ↦ c
    (1 / (n : ℝ)) * ∑ i : Fin n, uStar i = c ∧
      graphGL n (fun _ _ ↦ p) ε uStar = (1 / ε) * doubleWell c ∧
      IsMinOn (graphGL n (fun _ _ ↦ p) ε) {u | (1 / (n : ℝ)) * ∑ i : Fin n, u i = c} uStar ∧
      ∀ u : Fin n → ℝ, (1 / (n : ℝ)) * ∑ i : Fin n, u i = c →
        graphGL n (fun _ _ ↦ p) ε u ≤ graphGL n (fun _ _ ↦ p) ε uStar → u = uStar := by
  intro uStar
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let s : ℝ := Real.sqrt (1 - ε * p)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hγ : 1 ≤ |c / s| := by
    rw [abs_div, abs_of_pos hs_pos, one_le_div hs_pos]
    exact hc
  have hmean : (1 / (n : ℝ)) * ∑ i : Fin n, uStar i = c := by
    simp [uStar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn_pos.ne']
  have heval : graphGL n (fun _ _ ↦ p) ε uStar = (1 / ε) * doubleWell c := by
    rw [graphGL_def, graphDirichlet_def]
    simp [uStar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  obtain ⟨_, _, hv_min, hv_uniq⟩ := isMinOn_constRescaledEnergy_oversaturated hn hγ
  have hmin : IsMinOn (graphGL n (fun _ _ ↦ p) ε)
      {u | (1 / (n : ℝ)) * ∑ i : Fin n, u i = c} uStar := by
    rw [isMinOn_constGraphGL_iff_constRescaledEnergy hn p hε hεp c hmean]
    convert hv_min using 1
  refine ⟨hmean, heval, hmin, fun u hu hle ↦ ?_⟩
  let v : Fin n → ℝ := fun i ↦ u i / s
  have hv_mean : (1 / (n : ℝ)) * ∑ i : Fin n, v i = c / s := by
    dsimp only [v]
    rw [← Finset.sum_div]
    have : (1 / (n : ℝ)) * ((∑ i : Fin n, u i) / s) = ((1 / (n : ℝ)) * ∑ i : Fin n, u i) / s :=
      by ring
    rw [this, hu]
  have hpos_coef : 0 < (1 - ε * p) ^ 2 / (ε * (n : ℝ)) :=
    div_pos (sq_pos_of_pos (by linarith)) (mul_pos hε hn_pos)
  have huv : ∀ i, u i = s * v i := fun i ↦ (mul_div_cancel₀ (u i) hs_pos.ne').symm
  have huStar_v : ∀ i, uStar i = s * (c / s) := fun _ ↦ (mul_div_cancel₀ c hs_pos.ne').symm
  rw [constGraphGL_rescaled_eq hn p hε hεp huv hu,
    constGraphGL_rescaled_eq hn p hε hεp huStar_v hmean] at hle
  have hE_le : constRescaledEnergy n v ≤ constRescaledEnergy n (fun _ ↦ c / s) := by
    have hmul : (1 - ε * p) ^ 2 / (ε * (n : ℝ)) * constRescaledEnergy n v ≤
        (1 - ε * p) ^ 2 / (ε * (n : ℝ)) * constRescaledEnergy n (fun _ ↦ c / s) := by linarith
    exact (mul_le_mul_iff_right₀ hpos_coef).mp hmul
  have hv_eq := hv_uniq v hv_mean hE_le
  ext i
  rw [huv i, congrFun hv_eq i, huStar_v i]

/-- Comparison of the rescaled energies `E_n(v^*)` in
`\label{lem: oversaturation const case}`: for `n > 0`, `0 < ε`, `ε * p < 1`, if
`|c₀| = √(1 - ε p) < |c₁|`, then `E_n` at `c₀` (`= 0`) is strictly smaller than `E_n` at `c₁`. -/
theorem constRescaledEnergy_const_lt_of_oversaturated {n : ℕ} (hn : 0 < n) {p ε c₀ c₁ : ℝ}
    (hεp : ε * p < 1) (hc₀ : |c₀| = Real.sqrt (1 - ε * p))
    (hc₁ : Real.sqrt (1 - ε * p) < |c₁|) :
    constRescaledEnergy n (fun _ ↦ c₀ / Real.sqrt (1 - ε * p)) <
      constRescaledEnergy n (fun _ ↦ c₁ / Real.sqrt (1 - ε * p)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let s : ℝ := Real.sqrt (1 - ε * p)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have h0 : constRescaledEnergy n (fun _ ↦ c₀ / s) = 0 := by
    have hc₀2 : (c₀ / s) ^ 2 = 1 := by
      rw [div_pow, ← sq_abs c₀, hc₀, Real.sq_sqrt (by linarith), div_self (by linarith)]
    simp [constRescaledEnergy_def, hc₀2]
  have h1 : 0 < constRescaledEnergy n (fun _ ↦ c₁ / s) := by
    have hgt : 1 < |c₁ / s| := by
      rw [abs_div, abs_of_pos hs_pos, one_lt_div hs_pos]
      exact hc₁
    have hc₁2 : 1 < (c₁ / s) ^ 2 := by rw [← sq_abs (c₁ / s)]; nlinarith [abs_nonneg (c₁ / s)]
    simp only [constRescaledEnergy_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_pos hn_pos (sq_pos_of_pos (by linarith))
  linarith

/-- Repaired monotonicity of `graphGL` on constant profiles `u^* ≡ c` in
`\label{lem: oversaturation const case}`: for `n > 0` and `0 < ε`, `(1 / ε) (c^2 - 1)^2`
is minimized globally at `|c| = 1` (`0`) and strictly increases with `|c|` on `[1, ∞)`. -/
theorem graphGL_const_lt_of_one_le {n : ℕ} (hn : 0 < n) (p : ℝ) {ε c₀ c₁ : ℝ} (hε : 0 < ε)
    (hc₀ : 1 ≤ |c₀|) (hc₁ : |c₀| < |c₁|) :
    graphGL n (fun _ _ ↦ p) ε (fun _ ↦ c₀) < graphGL n (fun _ _ ↦ p) ε (fun _ ↦ c₁) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hval : ∀ c : ℝ, graphGL n (fun _ _ ↦ p) ε (fun _ ↦ c) = (1 / ε) * (c ^ 2 - 1) ^ 2 :=
    fun c ↦ by
      rw [graphGL_def, graphDirichlet_def]
      simp [doubleWell_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_ne]
  rw [hval c₀, hval c₁]
  have hsq : c₀ ^ 2 < c₁ ^ 2 := by
    rw [← sq_abs c₀, ← sq_abs c₁]
    nlinarith [abs_nonneg c₀, abs_nonneg c₁]
  have hsq0 : 0 ≤ c₀ ^ 2 - 1 := by
    have : 1 ≤ c₀ ^ 2 := by rw [← sq_abs c₀]; nlinarith [abs_nonneg c₀]
    linarith
  have hdw : (c₀ ^ 2 - 1) ^ 2 < (c₁ ^ 2 - 1) ^ 2 := by nlinarith
  exact mul_lt_mul_of_pos_left hdw (one_div_pos.mpr hε)

end Oversaturation

end Papers.arxiv_2408_00422
