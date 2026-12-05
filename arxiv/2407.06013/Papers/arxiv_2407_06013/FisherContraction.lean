module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michail Fasoulakis, Konstantinos Varsos,
   Apostolos Traganitis, "Revisit the Arimoto-Blahut algorithm: New Analysis with
   Approximation", arXiv:2407.06013 (v1), https://arxiv.org/abs/2407.06013v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06013.JacobianExtension

import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Fisher-Metric Contraction on the Type-I Tangent Space

Fisher inner product `fisherInner`, norm `fisherNorm`, and Type-I tangent operator `kOp` used to
prove contraction of `jacobianLM W p_star` on the active tangent subspace `T_I` when
`optimalInputSet W = {p_star}` and `channelTypeIISet W p_star = ∅`:

- `fisherInner`, `fisherNormSq`, `fisherNorm`, `fisherNorm_add_le`, `fisherNorm_sub_le`.
- `kOp`, `kOp_def`, `kOp_zero`, `kOp_sum`, `jacobianLM_eq_sub_kOp`.
- `fisherNorm_jacobian_le_of_mem_TI`: existence of a uniform Fisher-norm contraction constant
  `β ∈ [0, 1)` on `T_I`.

## Source correspondence

In `main.tex`:
- Section `\label{sec:approximate Arimoto Blahut}` (`main.tex:163-185`): Fisher-metric contraction
  step underlying Theorem `\ref{thm:Unique solution in interior}` and Theorem
  `\ref{thm:Nakagawa2020 m_II empty}`.

## Formalization notes

None in this module (see `Papers/arxiv_2407_06013/README.md`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2407_06013

/-! ### Fisher inner product, Type-I tangent operator, and PSD contraction -/

section FisherContraction

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Fisher inner product `⟨u₁, u₂⟩_* = ∑_{x : p_star x ≠ 0} (u₁ x * u₂ x) / (p_star x).toReal`. -/
def fisherInner (p_star : PMF X) (u₁ u₂ : X → ℝ) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x ↦ p_star x ≠ 0), (u₁ x * u₂ x) / (p_star x).toReal

/-- Definitional unfolding of `fisherInner`. -/
lemma fisherInner_def (p_star : PMF X) (u₁ u₂ : X → ℝ) :
    fisherInner p_star u₁ u₂ =
      ∑ x ∈ Finset.univ.filter (fun x ↦ p_star x ≠ 0),
        (u₁ x * u₂ x) / (p_star x).toReal := by rfl

/-- Squared Fisher norm `‖u‖_*^2 = fisherInner p_star u u`. -/
def fisherNormSq (p_star : PMF X) (u : X → ℝ) : ℝ := fisherInner p_star u u

/-- Definitional unfolding of `fisherNormSq`. -/
lemma fisherNormSq_def (p_star : PMF X) (u : X → ℝ) :
    fisherNormSq p_star u = fisherInner p_star u u := by rfl

/-- Fisher norm `‖u‖_* = √(fisherNormSq p_star u)`. -/
def fisherNorm (p_star : PMF X) (u : X → ℝ) : ℝ := √(fisherNormSq p_star u)

/-- Definitional unfolding of `fisherNorm`. -/
lemma fisherNorm_def (p_star : PMF X) (u : X → ℝ) :
    fisherNorm p_star u = √(fisherNormSq p_star u) := by rfl

/-- Nonnegativity of `fisherNormSq`. -/
theorem fisherNormSq_nonneg (p_star : PMF X) (u : X → ℝ) : 0 ≤ fisherNormSq p_star u :=
  Finset.sum_nonneg fun x _ ↦ div_nonneg (mul_self_nonneg (u x)) ENNReal.toReal_nonneg

/-- Nonnegativity of `fisherNorm`. -/
theorem fisherNorm_nonneg (p_star : PMF X) (u : X → ℝ) : 0 ≤ fisherNorm p_star u :=
  Real.sqrt_nonneg _

private lemma fisherNormSq_eq_zero_iff {p_star : PMF X} {u : X → ℝ}
    (hu : ∀ x : X, p_star x = 0 → u x = 0) : fisherNormSq p_star u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ funext fun x ↦ ?_, fun h0 ↦ by simp [h0, fisherNormSq_def, fisherInner_def]⟩
  by_cases hx : p_star x = 0
  · exact hu x hx
  · rw [fisherNormSq_def, fisherInner_def] at h0
    have hx_eq := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
      div_nonneg (mul_self_nonneg (u x')) ENNReal.toReal_nonneg).1 h0 x (by simp [hx])
    have hpx : 0 < (p_star x).toReal := ENNReal.toReal_pos hx (p_star.apply_ne_top x)
    exact mul_self_eq_zero.1 ((div_eq_zero_iff.1 hx_eq).resolve_right hpx.ne')

private lemma fisherInner_comm (p_star : PMF X) (u₁ u₂ : X → ℝ) :
    fisherInner p_star u₁ u₂ = fisherInner p_star u₂ u₁ := by
  simp only [fisherInner_def, mul_comm]

private lemma fisherInner_add_left (p_star : PMF X) (u₁ u₂ u₃ : X → ℝ) :
    fisherInner p_star (u₁ + u₂) u₃ = fisherInner p_star u₁ u₃ + fisherInner p_star u₂ u₃ := by
  simp only [fisherInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma fisherInner_add_right (p_star : PMF X) (u₁ u₂ u₃ : X → ℝ) :
    fisherInner p_star u₁ (u₂ + u₃) = fisherInner p_star u₁ u₂ + fisherInner p_star u₁ u₃ := by
  rw [fisherInner_comm, fisherInner_add_left, fisherInner_comm p_star u₂,
    fisherInner_comm p_star u₃]

private lemma fisherInner_smul_left (p_star : PMF X) (c : ℝ) (u₁ u₂ : X → ℝ) :
    fisherInner p_star (c • u₁) u₂ = c * fisherInner p_star u₁ u₂ := by
  simp only [fisherInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma fisherInner_smul_right (p_star : PMF X) (c : ℝ) (u₁ u₂ : X → ℝ) :
    fisherInner p_star u₁ (c • u₂) = c * fisherInner p_star u₁ u₂ := by
  rw [fisherInner_comm, fisherInner_smul_left, fisherInner_comm]

private lemma fisherInner_sq_le (p_star : PMF X) (u₁ u₂ : X → ℝ) :
    fisherInner p_star u₁ u₂ ^ 2 ≤ fisherNormSq p_star u₁ * fisherNormSq p_star u₂ := by
  set S := Finset.univ.filter (fun x : X ↦ p_star x ≠ 0)
  have hpx : ∀ x ∈ S, 0 < (p_star x).toReal := fun x hx ↦
    ENNReal.toReal_pos (Finset.mem_filter.1 hx).2 (p_star.apply_ne_top x)
  have heq : ∀ a b : X → ℝ, fisherInner p_star a b =
      ∑ x ∈ S, (a x / √(p_star x).toReal) * (b x / √(p_star x).toReal) := fun a b ↦ by
    rw [fisherInner_def]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [div_mul_div_comm, Real.mul_self_sqrt (hpx x hx).le]
  rw [heq u₁ u₂, fisherNormSq_def, fisherNormSq_def, heq u₁ u₁, heq u₂ u₂]; simp_rw [← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq S _ _

/-- Triangle inequality for `fisherNorm`. -/
theorem fisherNorm_add_le (p_star : PMF X) (u₁ u₂ : X → ℝ) :
    fisherNorm p_star (u₁ + u₂) ≤ fisherNorm p_star u₁ + fisherNorm p_star u₂ := by
  have h_exp : fisherNormSq p_star (u₁ + u₂) =
      fisherNormSq p_star u₁ + 2 * fisherInner p_star u₁ u₂ + fisherNormSq p_star u₂ := by
    simp only [fisherNormSq_def, fisherInner_add_left, fisherInner_add_right,
      fisherInner_comm p_star u₂ u₁]
    ring
  have hcs : fisherInner p_star u₁ u₂ ≤ fisherNorm p_star u₁ * fisherNorm p_star u₂ := by
    have h1 := Real.sqrt_le_sqrt (fisherInner_sq_le p_star u₁ u₂)
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (fisherNormSq_nonneg p_star u₁)] at h1
    exact (le_abs_self _).trans h1
  have hsq : fisherNormSq p_star (u₁ + u₂) ≤
      (fisherNorm p_star u₁ + fisherNorm p_star u₂) ^ 2 := by
    rw [h_exp, add_sq, fisherNorm_def, fisherNorm_def,
      Real.sq_sqrt (fisherNormSq_nonneg p_star u₁), Real.sq_sqrt (fisherNormSq_nonneg p_star u₂)]
    rw [fisherNorm_def, fisherNorm_def] at hcs; linarith
  calc fisherNorm p_star (u₁ + u₂) = √(fisherNormSq p_star (u₁ + u₂)) := rfl
    _ ≤ √((fisherNorm p_star u₁ + fisherNorm p_star u₂) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = fisherNorm p_star u₁ + fisherNorm p_star u₂ :=
        Real.sqrt_sq (add_nonneg (fisherNorm_nonneg p_star u₁) (fisherNorm_nonneg p_star u₂))

/-- Subtraction triangle inequality for `fisherNorm`. -/
theorem fisherNorm_sub_le (p_star : PMF X) (u₁ u₂ : X → ℝ) :
    fisherNorm p_star (u₁ - u₂) ≤ fisherNorm p_star u₁ + fisherNorm p_star u₂ := by
  have hneg : fisherNorm p_star (-u₂) = fisherNorm p_star u₂ := by
    simp [fisherNorm_def, fisherNormSq_def, fisherInner_def]
  rw [sub_eq_add_neg, ← hneg]; exact fisherNorm_add_le p_star u₁ (-u₂)

/-- Linearized output-channel operator `kOp W p_star` appearing in `jacobianLM W p_star`. -/
def kOp (W : DiscreteChannel X Y) (p_star : PMF X) (u : X → ℝ) (x : X) : ℝ :=
  (p_star x).toReal * ∑ y : Y, if ∀ x' : X, W x' y = 0 then 0 else
    ((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W u y

/-- Definitional unfolding of `kOp`. -/
lemma kOp_def (W : DiscreteChannel X Y) (p_star : PMF X) (u : X → ℝ) (x : X) :
    kOp W p_star u x =
      (p_star x).toReal * ∑ y : Y, if ∀ x' : X, W x' y = 0 then 0 else
        ((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W u y := by rfl

/-- Evaluation of `kOp` on inactive symbols (`p_star x = 0`). -/
theorem kOp_zero {W : DiscreteChannel X Y} {p_star : PMF X} (u : X → ℝ) {x : X}
    (hx : p_star x = 0) : kOp W p_star u x = 0 := by simp [kOp_def, hx]

/-- Coordinate sum preservation `∑ x, kOp W p_star u x = 0` on zero-sum tangent vectors. -/
theorem kOp_sum {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {u : X → ℝ} (hu : ∑ x : X, u x = 0) :
    ∑ x : X, kOp W p_star u x = 0 := by
  simp only [kOp_def, Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [sum_p_mul_div_q hp_opt u, qExt_def]; rw [Finset.sum_comm]
  have hx_eq : ∀ x : X, ∑ y : Y, u x * (W x y).toReal = u x := fun x ↦ by
    rw [← Finset.mul_sum, (W x).sum_toReal_eq_one, mul_one]
  simp_rw [hx_eq]; exact hu

/-- Decomposition `jacobianLM W p_star u = u - kOp W p_star u` on the Type-I tangent space
`T_I`. -/
theorem jacobianLM_eq_sub_kOp {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {u : X → ℝ} (hu0 : ∀ x : X, p_star x = 0 → u x = 0)
    (hu_sum : ∑ x : X, u x = 0) :
    jacobianLM W p_star u = u - kOp W p_star u := by
  ext x; by_cases hx : p_star x = 0
  · simp [jacobianLM_apply_zero W p_star u hx, hu0 x hx, kOp_zero u hx]
  · have hsum_a : ∑ x' : X, abAlpha W p_star x' * u x' = 0 := by
      have hterm : ∀ x' : X, abAlpha W p_star x' * u x' = u x' := fun x' ↦ by
        by_cases hx' : p_star x' = 0
        · simp [hu0 x' hx']
        · rw [abAlpha_eq_one_of_ne_zero hp_opt hx', one_mul]
      simp_rw [hterm, hu_sum]
    rw [jacobianLM_apply_ne_zero hp_opt hu_sum hx, hsum_a, add_zero, Pi.sub_apply, kOp_def]

private lemma fisherInner_kOp_eq {W : DiscreteChannel X Y} {p_star : PMF X} {u₁ u₂ : X → ℝ}
    (hu₁ : ∀ x : X, p_star x = 0 → u₁ x = 0) :
    fisherInner p_star u₁ (kOp W p_star u₂) =
      ∑ y : Y, if ∀ x' : X, W x' y = 0 then 0 else
        (qExt W u₁ y * qExt W u₂ y) / (channelOutputPMF p_star W y).toReal := by
  rw [fisherInner_def, Finset.sum_filter]
  have heq : (∑ x : X, if p_star x ≠ 0 then
      (u₁ x * kOp W p_star u₂ x) / (p_star x).toReal else 0) =
      ∑ x : X, u₁ x * ∑ y : Y, if ∀ x' : X, W x' y = 0 then 0 else
        ((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W u₂ y := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · have hpx : 0 < (p_star x).toReal := ENNReal.toReal_pos hx (p_star.apply_ne_top x)
      simp only [kOp_def]; field_simp [hpx.ne']
    · simp [hu₁ x (not_not.1 hx)]
  rw [heq]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ∀ x' : X, W x' y = 0
  · simp [hy]
  · simp only [hy, ↓reduceIte, qExt_def, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma fisherInner_kOp_nonneg {W : DiscreteChannel X Y} {p_star : PMF X} {u : X → ℝ}
    (hu : ∀ x : X, p_star x = 0 → u x = 0) : 0 ≤ fisherInner p_star u (kOp W p_star u) := by
  rw [fisherInner_kOp_eq hu]
  exact Finset.sum_nonneg fun y _ ↦ by
    split_ifs <;> [exact le_rfl; exact div_nonneg (mul_self_nonneg _) ENNReal.toReal_nonneg]

private lemma fisherInner_kOp_le_fisherNormSq {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {u : X → ℝ}
    (hu : ∀ x : X, p_star x = 0 → u x = 0) :
    fisherInner p_star u (kOp W p_star u) ≤ fisherNormSq p_star u := by
  set S : Finset X := Finset.univ.filter (fun x ↦ p_star x ≠ 0)
  rw [fisherInner_kOp_eq hu]
  have hterm : ∀ y : Y, (if ∀ x' : X, W x' y = 0 then (0 : ℝ) else
      (qExt W u y * qExt W u y) / (channelOutputPMF p_star W y).toReal) ≤
      ∑ x ∈ S, (u x ^ 2 * (W x y).toReal) / (p_star x).toReal := fun y ↦ by
    by_cases hy : ∀ x' : X, W x' y = 0
    · simp only [hy, implies_true, ↓reduceIte]
      exact Finset.sum_nonneg fun x _ ↦
        div_nonneg (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    · simp only [hy, ↓reduceIte]; push Not at hy; obtain ⟨x₀, hx₀⟩ := hy
      have hq_pos := toReal_channelOutputPMF_pos_of_mem_optimalInputSet hp_opt hx₀
      have hq_eq : qExt W u y =
          ∑ x ∈ S, (u x * √((W x y).toReal / (p_star x).toReal)) *
            √((p_star x).toReal * (W x y).toReal) := by
        rw [qExt_def, Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs with hx
        · have hpx : 0 < (p_star x).toReal := ENNReal.toReal_pos hx (p_star.apply_ne_top x)
          have hw_nn : 0 ≤ (W x y).toReal := ENNReal.toReal_nonneg
          have hsq_id : √((W x y).toReal / (p_star x).toReal) *
              √((p_star x).toReal * (W x y).toReal) = (W x y).toReal := by
            rw [← Real.sqrt_mul (div_nonneg hw_nn hpx.le)]
            rw [show ((W x y).toReal / (p_star x).toReal) * ((p_star x).toReal * (W x y).toReal) =
              (W x y).toReal * (W x y).toReal by field_simp [hpx.ne']]
            exact Real.sqrt_mul_self hw_nn
          calc u x * (W x y).toReal
              = u x * (√((W x y).toReal / (p_star x).toReal) *
                  √((p_star x).toReal * (W x y).toReal)) := by rw [hsq_id]
            _ = _ := by ring
        · simp [hu x (not_not.1 hx)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
        (fun x ↦ u x * √((W x y).toReal / (p_star x).toReal))
        (fun x ↦ √((p_star x).toReal * (W x y).toReal))
      rw [← hq_eq] at hcs
      have h1_eq : (∑ x ∈ S, (u x * √((W x y).toReal / (p_star x).toReal)) ^ 2) =
          ∑ x ∈ S, (u x ^ 2 * (W x y).toReal) / (p_star x).toReal :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [mul_pow, Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]; ring
      have h2_eq : (∑ x ∈ S, (√((p_star x).toReal * (W x y).toReal)) ^ 2) =
          (channelOutputPMF p_star W y).toReal := by
        rw [toReal_channelOutputPMF_apply, Finset.sum_filter]
        exact Finset.sum_congr rfl fun x _ ↦ by
          split_ifs with hx
          · exact Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          · simp [not_not.1 hx]
      rw [h1_eq, h2_eq] at hcs; rw [← sq, div_le_iff₀ hq_pos]; exact hcs
  calc (∑ y : Y, if ∀ x' : X, W x' y = 0 then (0 : ℝ) else
          (qExt W u y * qExt W u y) / (channelOutputPMF p_star W y).toReal)
      ≤ ∑ y : Y, ∑ x ∈ S, (u x ^ 2 * (W x y).toReal) / (p_star x).toReal :=
        Finset.sum_le_sum fun y _ ↦ hterm y
    _ = ∑ x ∈ S, ∑ y : Y, (u x ^ 2 * (W x y).toReal) / (p_star x).toReal := Finset.sum_comm
    _ = fisherNormSq p_star u := by
        rw [fisherNormSq_def, fisherInner_def]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rw [← Finset.sum_div, ← Finset.mul_sum, (W x).sum_toReal_eq_one, mul_one, sq]

private lemma fisherInner_kOp_pos_of_ne_zero {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) (huniq : optimalInputSet W = {p_star})
    {u : X → ℝ} (hu0 : ∀ x : X, p_star x = 0 → u x = 0) (hu_sum : ∑ x : X, u x = 0)
    (hu_ne : u ≠ 0) :
    0 < fisherInner p_star u (kOp W p_star u) := by
  rcases eq_or_lt_of_le (fisherInner_kOp_nonneg (W := W) hu0) with heq | hpos
  · exfalso
    have hsum0 : (∑ y : Y, if ∀ x' : X, W x' y = 0 then (0 : ℝ) else
        (qExt W u y * qExt W u y) / (channelOutputPMF p_star W y).toReal) = 0 := by
      rw [← fisherInner_kOp_eq (W := W) hu0, ← heq]
    have hq_zero : ∀ y : Y, qExt W u y = 0 := fun y ↦ by
      by_cases hy : ∀ x' : X, W x' y = 0
      · simp [qExt_def, hy]
      · have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ by
            split_ifs <;>
              [exact le_rfl; exact div_nonneg (mul_self_nonneg _) ENNReal.toReal_nonneg]).1
          hsum0 y (Finset.mem_univ y)
        simp only [hy, ↓reduceIte] at hterm; push Not at hy; obtain ⟨x₀, hx₀⟩ := hy
        have hq_pos := toReal_channelOutputPMF_pos_of_mem_optimalInputSet hp_opt hx₀
        exact mul_self_eq_zero.1 ((div_eq_zero_iff.1 hterm).resolve_right hq_pos.ne')
    set M_u : ℝ := 1 + ∑ x : X, |u x|
    have hM_pos : 0 < M_u := by positivity
    set S : Finset X := Finset.univ.filter (fun x ↦ p_star x ≠ 0)
    have hS_ne : S.Nonempty := by
      by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      apply hu_ne; ext x; refine hu0 x ?_; by_contra hne
      exact Finset.notMem_empty x (h_empty ▸ by simp [S, hne])
    set t : ℝ := S.inf' hS_ne (fun x ↦ (p_star x).toReal / (2 * M_u))
    have ht_pos : 0 < t := (Finset.lt_inf'_iff _).2 fun x hx ↦ by
      have hpx := ENNReal.toReal_pos (Finset.mem_filter.1 hx).2 (p_star.apply_ne_top x); positivity
    have hpt_nn : ∀ x : X, 0 ≤ (p_star x).toReal + t * u x := fun x ↦ by
      by_cases hx : p_star x = 0
      · simp [hx, hu0 x hx]
      · have ht_le : t ≤ (p_star x).toReal / (2 * M_u) := Finset.inf'_le _ (by simp [S, hx])
        have hu_le : |u x| ≤ M_u := by
          have h1 := Finset.single_le_sum (f := fun x' : X ↦ |u x'|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
          linarith
        have htu : t * |u x| ≤ (p_star x).toReal / 2 := by
          calc t * |u x| ≤ ((p_star x).toReal / (2 * M_u)) * M_u :=
                mul_le_mul ht_le hu_le (abs_nonneg _) (by positivity)
            _ = (p_star x).toReal / 2 := by field_simp [hM_pos.ne']
        have hpx : 0 < (p_star x).toReal := ENNReal.toReal_pos hx (p_star.apply_ne_top x)
        linarith [mul_le_mul_of_nonneg_left (neg_abs_le (u x)) ht_pos.le]
    have hpt_sum : ∑ x : X, ((p_star x).toReal + t * u x) = 1 := by
      rw [Finset.sum_add_distrib, p_star.sum_toReal_eq_one, ← Finset.mul_sum, hu_sum, mul_zero,
        add_zero]
    let p_t : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal ((p_star x).toReal + t * u x)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hpt_nn x, hpt_sum, ENNReal.ofReal_one])
    have hp_t_toReal : ∀ x : X, (p_t x).toReal = (p_star x).toReal + t * u x := fun x ↦ by
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hpt_nn x)]
    have hout_eq : channelOutputPMF p_t W = channelOutputPMF p_star W := by
      ext y
      apply (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF p_t W).apply_ne_top y)
        ((channelOutputPMF p_star W).apply_ne_top y)).1
      rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply]
      calc ∑ x : X, (p_t x).toReal * (W x y).toReal
          = (∑ x : X, (p_star x).toReal * (W x y).toReal) + t * qExt W u y := by
            simp_rw [hp_t_toReal, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
              qExt_def]
        _ = ∑ x : X, (p_star x).toReal * (W x y).toReal := by rw [hq_zero y, mul_zero, add_zero]
    have hmi_eq : channelMutualInfoNat p_t W = infoCapacityNat W := by
      rw [channelMutualInfoNat_eq_sum_discreteKLDiv, hout_eq]
      have hterm : ∀ x : X, (p_t x).toReal * discreteKLDiv (fun y ↦ (W x y).toReal)
            (fun y ↦ (channelOutputPMF p_star W y).toReal) =
            (p_t x).toReal * infoCapacityNat W := fun x ↦ by
        by_cases hx : p_star x = 0
        · simp [hp_t_toReal x, hx, hu0 x hx]
        · rw [infoCapacityNat_def]
          exact congrArg ((p_t x).toReal * ·)
            (discreteKLDiv_row_eq_mul_infoCapacity_of_ne_zero hp_opt hx)
      simp_rw [hterm, ← Finset.sum_mul, p_t.sum_toReal_eq_one, one_mul]
    have hp_t_eq : p_t = p_star := by
      have hp_t_opt : p_t ∈ optimalInputSet W := mem_optimalInputSet_iff_nat.2 hmi_eq
      rw [huniq] at hp_t_opt; exact hp_t_opt
    apply hu_ne; ext x
    have h1 := congrArg (fun q : PMF X ↦ (q x).toReal) hp_t_eq; rw [hp_t_toReal] at h1
    exact (mul_eq_zero.1 (by linarith)).resolve_left ht_pos.ne'
  · exact hpos

private lemma fisherNorm_jacobian_le_of_lambda {W : DiscreteChannel X Y} {p_star : PMF X}
    (hp_opt : p_star ∈ optimalInputSet W) {lam : ℝ} (hlam_le : lam ≤ 1)
    (hlam : ∀ u : X → ℝ, (∀ x : X, p_star x = 0 → u x = 0) → (∑ x : X, u x = 0) →
      lam * fisherNormSq p_star u ≤ fisherInner p_star u (kOp W p_star u))
    {u : X → ℝ} (hu0 : ∀ x : X, p_star x = 0 → u x = 0) (hu_sum : ∑ x : X, u x = 0) :
    fisherNorm p_star (jacobianLM W p_star u) ≤ (1 - lam) * fisherNorm p_star u := by
  let B : (X → ℝ) → (X → ℝ) → ℝ := fun u₁ u₂ ↦
    fisherInner p_star u₁ (jacobianLM W p_star u₂)
  have hB_eq : ∀ u₁ u₂ : X → ℝ, (∀ x, p_star x = 0 → u₂ x = 0) → (∑ x, u₂ x = 0) →
      B u₁ u₂ = fisherInner p_star u₁ u₂ - fisherInner p_star u₁ (kOp W p_star u₂) :=
    fun u₁ u₂ h₂0 h₂s ↦ by
      simp only [B, jacobianLM_eq_sub_kOp hp_opt h₂0 h₂s, sub_eq_add_neg, fisherInner_add_right]
      have hneg := fisherInner_smul_right p_star (-1) u₁ (kOp W p_star u₂)
      simp only [neg_one_smul, neg_one_mul] at hneg; linarith
  have hB_symm : ∀ u₁ u₂ : X → ℝ, (∀ x, p_star x = 0 → u₁ x = 0) → (∑ x, u₁ x = 0) →
      (∀ x, p_star x = 0 → u₂ x = 0) → (∑ x, u₂ x = 0) → B u₁ u₂ = B u₂ u₁ :=
    fun u₁ u₂ h₁0 h₁s h₂0 h₂s ↦ by
      rw [hB_eq u₁ u₂ h₂0 h₂s, hB_eq u₂ u₁ h₁0 h₁s, fisherInner_comm,
        fisherInner_kOp_eq h₁0, fisherInner_kOp_eq h₂0]
      congr 1; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
  have hB_nn : ∀ v : X → ℝ, (∀ x, p_star x = 0 → v x = 0) → (∑ x, v x = 0) → 0 ≤ B v v :=
    fun v hv0 hvs ↦ by
      rw [hB_eq v v hv0 hvs, ← fisherNormSq_def]
      linarith [fisherInner_kOp_le_fisherNormSq hp_opt hv0]
  have hB_ub : ∀ v : X → ℝ, (∀ x, p_star x = 0 → v x = 0) → (∑ x, v x = 0) →
      B v v ≤ (1 - lam) * fisherNormSq p_star v := fun v hv0 hvs ↦ by
    rw [hB_eq v v hv0 hvs, ← fisherNormSq_def]; linarith [hlam v hv0 hvs]
  have hB_cs : ∀ u₁ u₂ : X → ℝ, (∀ x, p_star x = 0 → u₁ x = 0) → (∑ x, u₁ x = 0) →
      (∀ x, p_star x = 0 → u₂ x = 0) → (∑ x, u₂ x = 0) →
      B u₁ u₂ ^ 2 ≤ B u₁ u₁ * B u₂ u₂ := fun u₁ u₂ h₁0 h₁s h₂0 h₂s ↦ by
    have hquad : ∀ t : ℝ, 0 ≤ B u₁ u₁ + 2 * t * B u₁ u₂ + t ^ 2 * B u₂ u₂ := fun t ↦ by
      have ht0 : ∀ x, p_star x = 0 → (u₁ + t • u₂) x = 0 := fun x hx ↦ by
        simp [h₁0 x hx, h₂0 x hx]
      have hts : ∑ x, (u₁ + t • u₂) x = 0 := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, h₁s, h₂s]
      have hpos := hB_nn (u₁ + t • u₂) ht0 hts
      have hexp : B (u₁ + t • u₂) (u₁ + t • u₂) =
          B u₁ u₁ + 2 * t * B u₁ u₂ + t ^ 2 * B u₂ u₂ := by
        simp only [B, map_add, map_smul]
        rw [fisherInner_add_left, fisherInner_add_right, fisherInner_add_right,
          fisherInner_smul_left, fisherInner_smul_right, fisherInner_smul_right,
          fisherInner_smul_left]
        have hsym := hB_symm u₁ u₂ h₁0 h₁s h₂0 h₂s; dsimp only [B] at hsym; rw [← hsym]; ring
      linarith
    rcases eq_or_lt_of_le (hB_nn u₂ h₂0 h₂s) with h0 | hpos
    · have hb0 : B u₁ u₂ = 0 := by
        by_contra hne
        have h1 := hquad (-(B u₁ u₁ + 1) / (2 * B u₁ u₂)); rw [← h0, mul_zero, add_zero] at h1
        have h2 : 2 * (-(B u₁ u₁ + 1) / (2 * B u₁ u₂)) * B u₁ u₂ = -(B u₁ u₁ + 1) := by
          field_simp [hne]
        linarith
      rw [hb0, sq, mul_zero, ← h0, mul_zero]
    · have h1 := hquad (-B u₁ u₂ / B u₂ u₂)
      have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
      have hid : B u₂ u₂ * (B u₁ u₁ + 2 * (-B u₁ u₂ / B u₂ u₂) * B u₁ u₂ +
          (-B u₁ u₂ / B u₂ u₂) ^ 2 * B u₂ u₂) = B u₁ u₁ * B u₂ u₂ - B u₁ u₂ ^ 2 := by
        field_simp [hpos.ne']; ring
      linarith
  have hJu0 : ∀ x, p_star x = 0 → jacobianLM W p_star u x = 0 := fun x hx ↦ by
    rw [jacobianLM_eq_sub_kOp hp_opt hu0 hu_sum]; simp [hu0 x hx, kOp_zero u hx]
  have hJu_sum : ∑ x, jacobianLM W p_star u x = 0 := by
    rw [jacobianLM_eq_sub_kOp hp_opt hu0 hu_sum]
    simp [Finset.sum_sub_distrib, hu_sum, kOp_sum hp_opt hu_sum]
  have hsq_Ju : fisherNormSq p_star (jacobianLM W p_star u) ^ 2 ≤
      ((1 - lam) * fisherNormSq p_star (jacobianLM W p_star u)) *
        ((1 - lam) * fisherNormSq p_star u) := by
    have hcs := hB_cs (jacobianLM W p_star u) u hJu0 hJu_sum hu0 hu_sum
    have hleft : B (jacobianLM W p_star u) u = fisherNormSq p_star (jacobianLM W p_star u) := by
      simp [B, fisherNormSq_def]
    rw [hleft] at hcs
    exact hcs.trans (mul_le_mul (hB_ub _ hJu0 hJu_sum) (hB_ub u hu0 hu_sum)
      (hB_nn u hu0 hu_sum) (mul_nonneg (sub_nonneg.mpr hlam_le) (fisherNormSq_nonneg _ _)))
  have hnormSq_le : fisherNormSq p_star (jacobianLM W p_star u) ≤
      (1 - lam) ^ 2 * fisherNormSq p_star u := by
    rcases eq_or_lt_of_le (fisherNormSq_nonneg p_star (jacobianLM W p_star u)) with h0 | hpos
    · rw [← h0]; exact mul_nonneg (sq_nonneg _) (fisherNormSq_nonneg _ _)
    · have h1 : fisherNormSq p_star (jacobianLM W p_star u) *
          fisherNormSq p_star (jacobianLM W p_star u) ≤
          fisherNormSq p_star (jacobianLM W p_star u) *
            ((1 - lam) ^ 2 * fisherNormSq p_star u) := by
        linarith [sq (fisherNormSq p_star (jacobianLM W p_star u))]
      exact le_of_mul_le_mul_left h1 hpos
  calc fisherNorm p_star (jacobianLM W p_star u)
      = √(fisherNormSq p_star (jacobianLM W p_star u)) := rfl
    _ ≤ √((1 - lam) ^ 2 * fisherNormSq p_star u) := Real.sqrt_le_sqrt hnormSq_le
    _ = (1 - lam) * fisherNorm p_star u := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hlam_le), fisherNorm_def]

/-- Fisher-norm contraction of `jacobianLM W p_star` on the Type-I tangent space `T_I`. -/
theorem fisherNorm_jacobian_le_of_mem_TI [Nontrivial X] {W : DiscreteChannel X Y}
    {p_star : PMF X} (hp_opt : p_star ∈ optimalInputSet W)
    (huniq : optimalInputSet W = {p_star}) (hII : channelTypeIISet W p_star = ∅) :
    ∃ β : ℝ, 0 ≤ β ∧ β < 1 ∧ ∀ u : X → ℝ,
      (∀ x : X, p_star x = 0 → u x = 0) → (∑ x : X, u x = 0) →
        fisherNorm p_star (jacobianLM W p_star u) ≤ β * fisherNorm p_star u := by
  let S_I : Set (X → ℝ) := {u : X → ℝ |
    (∀ x : X, p_star x = 0 → u x = 0) ∧ (∑ x : X, u x = 0) ∧ fisherNormSq p_star u = 1}
  have hS_ne : S_I.Nonempty := by
    classical
    have hcard := card_channelTypeISet_ge_two_of_nontrivial hp_opt hII
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le (by norm_num) hcard)
    let u₀ : X → ℝ := fun x ↦ (if x = x₁ then 1 else 0) - (if x = x₂ then 1 else 0)
    have hu₀0 : ∀ x : X, p_star x = 0 → u₀ x = 0 := fun x hx ↦ by
      have h1 : x ≠ x₁ := fun heq ↦ (Finset.mem_filter.1 hx₁).2 (heq ▸ hx)
      have h2 : x ≠ x₂ := fun heq ↦ (Finset.mem_filter.1 hx₂).2 (heq ▸ hx)
      simp [u₀, h1, h2]
    have hu₀_sum : ∑ x : X, u₀ x = 0 := by simp [u₀]
    have hu₀_ne : u₀ ≠ 0 := fun heq ↦ by
      have hval := congrFun heq x₁; simp [u₀, hne] at hval
    have hu₀_pos : 0 < fisherNormSq p_star u₀ :=
      lt_of_le_of_ne (fisherNormSq_nonneg p_star u₀)
        (Ne.symm (mt (fisherNormSq_eq_zero_iff hu₀0).1 hu₀_ne))
    set r : ℝ := √(fisherNormSq p_star u₀)
    refine ⟨r⁻¹ • u₀, fun x hx ↦ by simp [hu₀0 x hx], by simp [← Finset.mul_sum, hu₀_sum], ?_⟩
    rw [fisherNormSq_def, fisherInner_smul_left, fisherInner_smul_right, ← fisherNormSq_def]
    have hr2 : r * r = fisherNormSq p_star u₀ := Real.mul_self_sqrt hu₀_pos.le
    calc r⁻¹ * (r⁻¹ * fisherNormSq p_star u₀) = (r * r)⁻¹ * fisherNormSq p_star u₀ := by ring
      _ = 1 := by rw [hr2, inv_mul_cancel₀ hu₀_pos.ne']
  have hS_closed : IsClosed S_I := by
    have heq : S_I = (⋂ x : X, if p_star x = 0 then {u : X → ℝ | u x = 0} else Set.univ) ∩
        {u : X → ℝ | ∑ x : X, u x = 0} ∩ {u : X → ℝ | fisherNormSq p_star u = 1} := by
      ext u; simp only [S_I, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩; refine ⟨⟨fun x ↦ ?_, h2⟩, h3⟩
        split_ifs with hx <;> [exact h1 x hx; trivial]
      · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨fun x hx ↦ ?_, h2, h3⟩
        have hx' := h1 x; simp only [hx, ↓reduceIte, Set.mem_ofPred_eq] at hx'; exact hx'
    rw [heq]; refine (IsClosed.inter (isClosed_iInter fun x ↦ ?_) ?_).inter ?_
    · split_ifs <;> [exact isClosed_eq (continuous_apply x) continuous_const; exact isClosed_univ]
    · exact isClosed_eq (by fun_prop) continuous_const
    · have hcont_sq : Continuous (fisherNormSq p_star) := by
        have hsq : fisherNormSq p_star = fun u ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ p_star x ≠ 0),
            (u x * u x) / (p_star x).toReal :=
          funext fun u ↦ by rw [fisherNormSq_def, fisherInner_def]
        rw [hsq]; fun_prop
      exact isClosed_eq hcont_sq continuous_const
  have hS_bdd : Bornology.IsBounded S_I := by
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨1, fun u hu ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro x; rw [Real.norm_eq_abs]
    by_cases hx : p_star x = 0
    · simp [hu.1 x hx]
    · have hpx : 0 < (p_star x).toReal := ENNReal.toReal_pos hx (p_star.apply_ne_top x)
      have hp_le1 : (p_star x).toReal ≤ 1 :=
        ENNReal.toReal_mono ENNReal.one_ne_top (p_star.coe_le_one x)
      have hterm : u x ^ 2 / (p_star x).toReal ≤ 1 := by
        rw [← hu.2.2, fisherNormSq_def, fisherInner_def]
        simpa [sq] using Finset.single_le_sum
          (f := fun x' ↦ (u x' * u x') / (p_star x').toReal)
          (fun x' _ ↦ div_nonneg (mul_self_nonneg _) ENNReal.toReal_nonneg) (by simp [hx])
      exact abs_le.2 (abs_le_of_sq_le_sq'
        (((div_le_one hpx).1 hterm).trans hp_le1 |>.trans (by norm_num)) zero_le_one)
  have hS_compact : IsCompact S_I := Metric.isCompact_iff_isClosed_bounded.2 ⟨hS_closed, hS_bdd⟩
  have hobj_cont : Continuous (fun u : X → ℝ ↦ fisherInner p_star u (kOp W p_star u)) := by
    have hq_cont : ∀ y : Y, Continuous (fun u : X → ℝ ↦ qExt W u y) := fun y ↦ by
      simp only [qExt_def]; fun_prop
    have hk_cont : ∀ x : X, Continuous (fun u : X → ℝ ↦ kOp W p_star u x) := fun x ↦ by
      have hc_y : ∀ y : Y, Continuous (fun u : X → ℝ ↦
          if ∀ x' : X, W x' y = 0 then (0 : ℝ) else
            ((W x y).toReal / (channelOutputPMF p_star W y).toReal) * qExt W u y) := fun y ↦ by
        split_ifs <;> [exact continuous_const; exact continuous_const.mul (hq_cont y)]
      simp only [kOp_def]; fun_prop
    simp only [fisherInner_def]; fun_prop
  obtain ⟨u_min, hu_min_mem, hu_min⟩ := hS_compact.exists_isMinOn hS_ne hobj_cont.continuousOn
  set lam : ℝ := fisherInner p_star u_min (kOp W p_star u_min)
  have hu_min_ne : u_min ≠ 0 := fun h0 ↦ by
    have h1 := hu_min_mem.2.2; simp [h0, fisherNormSq_def, fisherInner_def] at h1
  have hlam_pos : 0 < lam :=
    fisherInner_kOp_pos_of_ne_zero hp_opt huniq hu_min_mem.1 hu_min_mem.2.1 hu_min_ne
  have hlam_le : lam ≤ 1 := by
    have h1 := fisherInner_kOp_le_fisherNormSq hp_opt hu_min_mem.1
    rw [hu_min_mem.2.2] at h1; exact h1
  have hlam_bound : ∀ u : X → ℝ, (∀ x : X, p_star x = 0 → u x = 0) → (∑ x : X, u x = 0) →
      lam * fisherNormSq p_star u ≤ fisherInner p_star u (kOp W p_star u) := fun u hu0 hus ↦ by
    by_cases hu : u = 0
    · simp [hu, fisherNormSq_def, fisherInner_def]
    · have hpos : 0 < fisherNormSq p_star u :=
        lt_of_le_of_ne (fisherNormSq_nonneg p_star u)
          (Ne.symm (mt (fisherNormSq_eq_zero_iff hu0).1 hu))
      set r : ℝ := √(fisherNormSq p_star u)
      have hr2 : r * r = fisherNormSq p_star u := Real.mul_self_sqrt hpos.le
      have hr_mem : r⁻¹ • u ∈ S_I := by
        refine ⟨fun x hx ↦ by simp [hu0 x hx], by simp [← Finset.mul_sum, hus], ?_⟩
        rw [fisherNormSq_def, fisherInner_smul_left, fisherInner_smul_right, ← fisherNormSq_def]
        calc r⁻¹ * (r⁻¹ * fisherNormSq p_star u) = (r * r)⁻¹ * fisherNormSq p_star u := by ring
          _ = 1 := by rw [hr2, inv_mul_cancel₀ hpos.ne']
      have hmin : lam ≤ fisherInner p_star (r⁻¹ • u) (kOp W p_star (r⁻¹ • u)) := hu_min hr_mem
      have hk_smul : kOp W p_star (r⁻¹ • u) = r⁻¹ • kOp W p_star u := by
        ext x
        have hq : ∀ y, qExt W (r⁻¹ • u) y = r⁻¹ * qExt W u y := fun y ↦ by
          simp [qExt_def, mul_assoc, Finset.mul_sum]
        simp only [kOp_def, Pi.smul_apply, smul_eq_mul, hq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
      rw [hk_smul, fisherInner_smul_left, fisherInner_smul_right] at hmin
      have hmin' : lam ≤ (fisherNormSq p_star u)⁻¹ * fisherInner p_star u (kOp W p_star u) := by
        have heq : r⁻¹ * (r⁻¹ * fisherInner p_star u (kOp W p_star u)) =
            (fisherNormSq p_star u)⁻¹ * fisherInner p_star u (kOp W p_star u) := by
          calc r⁻¹ * (r⁻¹ * fisherInner p_star u (kOp W p_star u))
              = (r * r)⁻¹ * fisherInner p_star u (kOp W p_star u) := by ring
            _ = _ := by rw [hr2]
        exact hmin.trans_eq heq
      calc lam * fisherNormSq p_star u
          ≤ ((fisherNormSq p_star u)⁻¹ * fisherInner p_star u (kOp W p_star u)) *
              fisherNormSq p_star u := mul_le_mul_of_nonneg_right hmin' hpos.le
        _ = fisherInner p_star u (kOp W p_star u) := by
            rw [mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul]
  refine ⟨1 - lam, sub_nonneg.mpr hlam_le, sub_lt_self 1 hlam_pos, fun u hu0 hus ↦ ?_⟩
  exact fisherNorm_jacobian_le_of_lambda hp_opt hlam_le hlam_bound hu0 hus

end FisherContraction

end Papers.arxiv_2407_06013

end
