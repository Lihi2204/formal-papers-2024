module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Giles, "Strong convergence of
   path sensitivities", arXiv:2411.15930, https://arxiv.org/abs/2411.15930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_15930.VectorConvergence

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.MeanInequalities
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.Stopping

/-!
# Strong $O(h^{p/2})$ Convergence for Vector Second-Order Hessian Sensitivities

Establishes the strong $O(h^{p/2})$ running-supremum $L^p$ convergence theorem for the Euler
Hessian sensitivity tensor $\widehat{H}_{i,j,k}(t) \in \mathbb{R}^{d \times r \times r}$ to
$H_{i,j,k}(t) = \partial^2 (S_t)_i / (\partial \theta_j \partial \theta_k)$ in Section 4.1
(`Vector SDEs and vector parameters`, `SDE_analysis.tex:486-490`) of Michael B. Giles, *Strong
convergence of path sensitivities* (`arXiv:2411.15930v1`).

## Main declarations

* `Papers.«arxiv-2411.15930».eulerVectorSecondSensitivitySDE_memLp_and_rpow_sSup_sub_le`.

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 4.1 (`SDE_analysis.tex:486-490`): strong $O(h^{p/2})$ convergence for second-order
    multi-parameter path sensitivity tensors of $d$-dimensional SDEs driven by $m$-dimensional
    Brownian motion.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Real TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

section PrivateHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma aestronglyMeasurable_uncurry_sum {ι : Type*} (s : Finset ι)
    {T : ℝ≥0} {f : ι → ℝ≥0 → Ω → ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (Function.uncurry (f i)) ((timeMeasure T).prod P)) :
    AEStronglyMeasurable (Function.uncurry fun t ω ↦ ∑ i ∈ s, f i t ω)
      ((timeMeasure T).prod P) := by
  have hm := Finset.aestronglyMeasurable_sum s hf
  refine hm.congr (.of_forall fun ⟨t, ω⟩ ↦ ?_)
  simp [Function.uncurry]

private lemma sqrt_mul_rpow_eq {C hr p : ℝ} (hC : 0 ≤ C) (hhr : 0 ≤ hr) :
    (C * hr ^ p) ^ ((1 : ℝ) / 2) = C ^ ((1 : ℝ) / 2) * hr ^ (p / 2) := by
  rw [Real.mul_rpow hC (Real.rpow_nonneg hhr p), ← Real.rpow_mul hhr,
    show p * ((1 : ℝ) / 2) = p / 2 by ring]

private lemma integral_add3_eq {f₁ f₂ f₃ : Ω → ℝ}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P) :
    (∫ ω, (f₁ ω + f₂ ω + f₃ ω) ∂P) = ∫ ω, f₁ ω ∂P + ∫ ω, f₂ ω ∂P + ∫ ω, f₃ ω ∂P := by
  have h₁₂ : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂]

private lemma integral_add4_eq {f₁ f₂ f₃ f₄ : Ω → ℝ}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P)
    (h₄ : Integrable f₄ P) :
    (∫ ω, (f₁ ω + f₂ ω + f₃ ω + f₄ ω) ∂P) =
      ∫ ω, f₁ ω ∂P + ∫ ω, f₂ ω ∂P + ∫ ω, f₃ ω ∂P + ∫ ω, f₄ ω ∂P := by
  have h₁₂ : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.add h₂
  have h₁₂₃ : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) P := h₁₂.add h₃
  rw [integral_add h₁₂₃ h₄, integral_add h₁₂ h₃, integral_add h₁ h₂]

private lemma rpow_add4_le {a b c d p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : 1 ≤ p) :
    (a + b + c + d) ^ p ≤ (4 : ℝ) ^ (p - 1) * (a ^ p + b ^ p + c ^ p + d ^ p) := by
  calc (a + b + c + d) ^ p
      = ((a + b) + (c + d)) ^ p := by ring_nf
    _ ≤ (2 : ℝ) ^ (p - 1) * ((a + b) ^ p + (c + d) ^ p) :=
        rpow_add2_le (add_nonneg ha hb) (add_nonneg hc hd) hp
    _ ≤ (2 : ℝ) ^ (p - 1) *
          ((2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) + (2 : ℝ) ^ (p - 1) * (c ^ p + d ^ p)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (rpow_add2_le ha hb hp) (rpow_add2_le hc hd hp)) (by positivity)
    _ = (4 : ℝ) ^ (p - 1) * (a ^ p + b ^ p + c ^ p + d ^ p) := by
        have h4 : (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p - 1) = (4 : ℝ) ^ (p - 1) := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        calc (2 : ℝ) ^ (p - 1) *
              ((2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) + (2 : ℝ) ^ (p - 1) * (c ^ p + d ^ p))
            = ((2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p - 1)) * (a ^ p + b ^ p + c ^ p + d ^ p) := by ring
          _ = _ := by rw [h4]

end PrivateHelpers

/-! ### Theorem 3: Strong $O(h^{p/2})$ convergence for Hessian second sensitivities -/

section VectorSecondSensitivityConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

private lemma abs_vectorSecondDrift_diff_le {d r : ℕ}
    {a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    {a'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {da' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin r → ℝ}
    {dda : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → Fin r → ℝ}
    {θ : Fin r → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (ha'_bdd : ∀ x i q, |a' θ x i q| ≤ L)
    (ha''_bdd : ∀ x i p' q, |a'' θ x i p' q| ≤ L)
    (hda'_bdd : ∀ x i q j, |da' θ x i q j| ≤ L)
    (ha'_lip : ∀ x y i q, |a' θ x i q - a' θ y i q| ≤ L * ∑ u : Fin d, |x u - y u|)
    (ha''_lip : ∀ x y i p' q, |a'' θ x i p' q - a'' θ y i p' q| ≤ L * ∑ u : Fin d, |x u - y u|)
    (hda'_lip : ∀ x y i q j, |da' θ x i q j - da' θ y i q j| ≤ L * ∑ u : Fin d, |x u - y u|)
    (hdda_lip : ∀ x y i j k, |dda θ x i j k - dda θ y i j k| ≤ L * ∑ u : Fin d, |x u - y u|)
    (S₁ S₂ : Fin d → ℝ) (J₁ J₂ : Fin d → Fin r → ℝ) (H₁ H₂ H_mid : Fin d → Fin r → Fin r → ℝ)
    (i : Fin d) (j k : Fin r) :
    |vectorSecondSensitivityDrift a' a'' da' dda θ S₁ J₁ H₁ i j k -
        vectorSecondSensitivityDrift a' a'' da' dda θ S₂ J₂ H₂ i j k| ≤
      L * ((∑ u : Fin d, |S₁ u - S₂ u|) +
        (∑ q : Fin d, |J₁ q k - J₂ q k|) +
        (∑ q : Fin d, |J₁ q j - J₂ q j|) +
        (∑ q : Fin d, |H₂ q j k - H_mid q j k|) +
        (∑ u : Fin d, |S₁ u - S₂ u|) * (∑ q : Fin d, |J₂ q k|) +
        (∑ u : Fin d, |S₁ u - S₂ u|) * (∑ q : Fin d, |J₂ q j|) +
        (∑ u : Fin d, |S₁ u - S₂ u|) * (∑ q : Fin d, |H₂ q j k|) +
        (∑ p' : Fin d, |J₁ p' k - J₂ p' k|) * (∑ q : Fin d, |J₁ q j|) +
        (∑ q : Fin d, |J₁ q j - J₂ q j|) * (∑ p' : Fin d, |J₂ p' k|) +
        (∑ u : Fin d, |S₁ u - S₂ u|) * ((∑ p' : Fin d, |J₂ p' k|) * (∑ q : Fin d, |J₂ q j|))) +
      L * ∑ q : Fin d, |H₁ q j k - H_mid q j k| := by
  rw [vectorSecondSensitivityDrift_apply, vectorSecondSensitivityDrift_apply]
  let dS : ℝ := ∑ u : Fin d, |S₁ u - S₂ u|
  have hdS_nn : 0 ≤ dS := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have b1 : |dda θ S₁ i j k - dda θ S₂ i j k| ≤ L * dS := hdda_lip S₁ S₂ i j k
  have hbilin (c₁ c₂ : Fin d → ℝ) (hc₁_b : ∀ q, |c₁ q| ≤ L)
      (hc_lip : ∀ q, |c₁ q - c₂ q| ≤ L * dS) (v₁ v₂ : Fin d → ℝ) :
      |(∑ q : Fin d, c₁ q * v₁ q) - ∑ q : Fin d, c₂ q * v₂ q| ≤
        L * (∑ q : Fin d, |v₁ q - v₂ q|) + L * (dS * ∑ q : Fin d, |v₂ q|) := by
    rw [← Finset.sum_sub_distrib]
    have hq_le : ∀ q ∈ (Finset.univ : Finset (Fin d)),
        |c₁ q * v₁ q - c₂ q * v₂ q| ≤ L * |v₁ q - v₂ q| + L * dS * |v₂ q| := fun q _ ↦ by
      have heq : c₁ q * v₁ q - c₂ q * v₂ q =
          c₁ q * (v₁ q - v₂ q) + (c₁ q - c₂ q) * v₂ q := by ring
      rw [heq]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc₁_b q) (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hc_lip q) (abs_nonneg _)
    have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hq_le)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_assoc] at hs
    exact hs
  have b2 := hbilin (fun q ↦ da' θ S₁ i q j) (fun q ↦ da' θ S₂ i q j)
    (fun q ↦ hda'_bdd S₁ i q j) (fun q ↦ hda'_lip S₁ S₂ i q j) (fun q ↦ J₁ q k) (fun q ↦ J₂ q k)
  have b3 := hbilin (fun q ↦ da' θ S₁ i q k) (fun q ↦ da' θ S₂ i q k)
    (fun q ↦ hda'_bdd S₁ i q k) (fun q ↦ hda'_lip S₁ S₂ i q k) (fun q ↦ J₁ q j) (fun q ↦ J₂ q j)
  have b4 : |(∑ p' : Fin d, ∑ q : Fin d, a'' θ S₁ i p' q * J₁ p' k * J₁ q j) -
        (∑ p' : Fin d, ∑ q : Fin d, a'' θ S₂ i p' q * J₂ p' k * J₂ q j)| ≤
      L * ((∑ p' : Fin d, |J₁ p' k - J₂ p' k|) * (∑ q : Fin d, |J₁ q j|)) +
        L * ((∑ q : Fin d, |J₁ q j - J₂ q j|) * (∑ p' : Fin d, |J₂ p' k|)) +
        L * (dS * ((∑ p' : Fin d, |J₂ p' k|) * (∑ q : Fin d, |J₂ q j|))) := by
    simp_rw [← Finset.sum_sub_distrib]
    have hpq : ∀ p' ∈ (Finset.univ : Finset (Fin d)),
        |∑ q : Fin d, (a'' θ S₁ i p' q * J₁ p' k * J₁ q j -
            a'' θ S₂ i p' q * J₂ p' k * J₂ q j)| ≤
        ∑ q : Fin d, (L * |J₁ p' k - J₂ p' k| * |J₁ q j| +
          L * |J₂ p' k| * |J₁ q j - J₂ q j| +
          L * dS * |J₂ p' k| * |J₂ q j|) := fun p' _ ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
      have heq : a'' θ S₁ i p' q * J₁ p' k * J₁ q j - a'' θ S₂ i p' q * J₂ p' k * J₂ q j =
          a'' θ S₁ i p' q * (J₁ p' k - J₂ p' k) * J₁ q j +
            a'' θ S₁ i p' q * J₂ p' k * (J₁ q j - J₂ q j) +
            (a'' θ S₁ i p' q - a'' θ S₂ i p' q) * J₂ p' k * J₂ q j := by ring
      rw [heq]
      have s1 := abs_add_le
        (a'' θ S₁ i p' q * (J₁ p' k - J₂ p' k) * J₁ q j +
          a'' θ S₁ i p' q * J₂ p' k * (J₁ q j - J₂ q j))
        ((a'' θ S₁ i p' q - a'' θ S₂ i p' q) * J₂ p' k * J₂ q j)
      have s2 := abs_add_le
        (a'' θ S₁ i p' q * (J₁ p' k - J₂ p' k) * J₁ q j)
        (a'' θ S₁ i p' q * J₂ p' k * (J₁ q j - J₂ q j))
      have q1 : |a'' θ S₁ i p' q * (J₁ p' k - J₂ p' k) * J₁ q j| ≤
          L * |J₁ p' k - J₂ p' k| * |J₁ q j| := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ha''_bdd S₁ i p' q) (abs_nonneg _)) (abs_nonneg _)
      have q2 : |a'' θ S₁ i p' q * J₂ p' k * (J₁ q j - J₂ q j)| ≤
          L * |J₂ p' k| * |J₁ q j - J₂ q j| := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ha''_bdd S₁ i p' q) (abs_nonneg _)) (abs_nonneg _)
      have q3 : |(a'' θ S₁ i p' q - a'' θ S₂ i p' q) * J₂ p' k * J₂ q j| ≤
          L * dS * |J₂ p' k| * |J₂ q j| := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ha''_lip S₁ S₂ i p' q) (abs_nonneg _)) (abs_nonneg _)
      linarith
    have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpq)
    have hfactor : (∑ p' : Fin d, ∑ q : Fin d,
          (L * |J₁ p' k - J₂ p' k| * |J₁ q j| +
            L * |J₂ p' k| * |J₁ q j - J₂ q j| +
            L * dS * |J₂ p' k| * |J₂ q j|)) =
        L * ((∑ p' : Fin d, |J₁ p' k - J₂ p' k|) * (∑ q : Fin d, |J₁ q j|)) +
          L * ((∑ q : Fin d, |J₁ q j - J₂ q j|) * (∑ p' : Fin d, |J₂ p' k|)) +
          L * (dS * ((∑ p' : Fin d, |J₂ p' k|) * (∑ q : Fin d, |J₂ q j|))) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rwa [hfactor] at hs
  have b5 : |(∑ q : Fin d, a' θ S₁ i q * H₁ q j k) - ∑ q : Fin d, a' θ S₂ i q * H₂ q j k| ≤
      L * (∑ q : Fin d, |H₂ q j k - H_mid q j k|) +
        L * (dS * ∑ q : Fin d, |H₂ q j k|) +
        L * ∑ q : Fin d, |H₁ q j k - H_mid q j k| := by
    have hb5 := hbilin (fun q ↦ a' θ S₁ i q) (fun q ↦ a' θ S₂ i q)
      (fun q ↦ ha'_bdd S₁ i q) (fun q ↦ ha'_lip S₁ S₂ i q)
      (fun q ↦ H₁ q j k) (fun q ↦ H₂ q j k)
    have htri_H : (∑ q : Fin d, |H₁ q j k - H₂ q j k|) ≤
        (∑ q : Fin d, |H₁ q j k - H_mid q j k|) + ∑ q : Fin d, |H₂ q j k - H_mid q j k| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [abs_sub_comm (H₂ q j k)]
      simpa using abs_add_le (H₁ q j k - H_mid q j k) (H_mid q j k - H₂ q j k)
    linarith [mul_le_mul_of_nonneg_left htri_H hL]
  have hsplit5 : (dda θ S₁ i j k + (∑ q, da' θ S₁ i q j * J₁ q k) +
        (∑ q, da' θ S₁ i q k * J₁ q j) +
        (∑ p', ∑ q, a'' θ S₁ i p' q * J₁ p' k * J₁ q j) +
        ∑ q, a' θ S₁ i q * H₁ q j k) -
      (dda θ S₂ i j k + (∑ q, da' θ S₂ i q j * J₂ q k) +
        (∑ q, da' θ S₂ i q k * J₂ q j) +
        (∑ p', ∑ q, a'' θ S₂ i p' q * J₂ p' k * J₂ q j) +
        ∑ q, a' θ S₂ i q * H₂ q j k) =
      (dda θ S₁ i j k - dda θ S₂ i j k) +
        ((∑ q, da' θ S₁ i q j * J₁ q k) - ∑ q, da' θ S₂ i q j * J₂ q k) +
        ((∑ q, da' θ S₁ i q k * J₁ q j) - ∑ q, da' θ S₂ i q k * J₂ q j) +
        ((∑ p', ∑ q, a'' θ S₁ i p' q * J₁ p' k * J₁ q j) -
          ∑ p', ∑ q, a'' θ S₂ i p' q * J₂ p' k * J₂ q j) +
        ((∑ q, a' θ S₁ i q * H₁ q j k) - ∑ q, a' θ S₂ i q * H₂ q j k) := by ring
  rw [hsplit5]
  have tri5 : ∀ u₁ u₂ u₃ u₄ u₅ : ℝ,
      |u₁ + u₂ + u₃ + u₄ + u₅| ≤ |u₁| + |u₂| + |u₃| + |u₄| + |u₅| := by
    intro u₁ u₂ u₃ u₄ u₅
    have s1 : |u₁ + u₂ + u₃ + u₄ + u₅| ≤ |u₁ + u₂ + u₃ + u₄| + |u₅| := abs_add_le _ _
    have s2 : |u₁ + u₂ + u₃ + u₄| ≤ |u₁ + u₂ + u₃| + |u₄| := abs_add_le _ _
    have s3 : |u₁ + u₂ + u₃| ≤ |u₁ + u₂| + |u₃| := abs_add_le _ _
    have s4 : |u₁ + u₂| ≤ |u₁| + |u₂| := abs_add_le _ _
    linarith
  refine ((tri5 _ _ _ _ _).trans
    (add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) b5)).trans_eq ?_
  dsimp only [dS]; ring

/-- **Strong $O(h^{p/2})$ $L^p$ running-supremum convergence for the second-order Hessian
sensitivity tensor** $H_{i,j,k}(t) = \partial^2 (S_t)_i / (\partial \theta_j \partial \theta_k)$
(`SDE_analysis.tex:485, 598-600`): under bounded and state-Lipschitz first- and second-order drift
and diffusion derivatives, if $S_0, J_0 \in L^{4p}(P)$ and $H_0 \in L^{2p}(P)$ ($p \ge 2$), there
exists $c_p^{(3,H)} \ge 0$ (independent of $h$, $\widehat{S}$, $\widehat{J}$, and $\widehat{H}$)
such that for every $h > 0$,
$$\sum_{i=1}^d \sum_{j=1}^r \sum_{k=1}^r
  \mathbb{E}\Bigl[\sup_{0 \le t \le T} |\widehat{H}_{i,j,k}(t) - H_{i,j,k}(t)|^p\Bigr]
  \le c_p^{(3,H)}\, h^{p/2}.$$ -/
theorem eulerVectorSecondSensitivitySDE_memLp_and_rpow_sSup_sub_le [IsProbabilityMeasure P]
    {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (hc : ∀ l : Fin m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω l))
    {a : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → ℝ}
    {a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ}
    {da : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → ℝ}
    {a'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ}
    {da' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin r → ℝ}
    {dda : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → Fin r → ℝ}
    {b : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → ℝ}
    {b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ}
    {db : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → ℝ}
    {b'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin d → ℝ}
    {db' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin r → ℝ}
    {ddb : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → Fin r → ℝ}
    {θ : Fin r → ℝ} {L_a L_b : ℝ} (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b)
    (ha_lip : ∀ x y i, |a θ x i - a θ y i| ≤ L_a * ∑ q : Fin d, |x q - y q|)
    (hb_lip : ∀ x y i l, |b θ x i l - b θ y i l| ≤ L_b * ∑ q : Fin d, |x q - y q|)
    (ha'_bdd : ∀ x i q, |a' θ x i q| ≤ L_a) (hda_bdd : ∀ x i j, |da θ x i j| ≤ L_a)
    (ha''_bdd : ∀ x i p' q, |a'' θ x i p' q| ≤ L_a)
    (hda'_bdd : ∀ x i q j, |da' θ x i q j| ≤ L_a)
    (hdda_bdd : ∀ x i j k, |dda θ x i j k| ≤ L_a)
    (hb'_bdd : ∀ x i l q, |b' θ x i l q| ≤ L_b) (hdb_bdd : ∀ x i l j, |db θ x i l j| ≤ L_b)
    (hb''_bdd : ∀ x i l p' q, |b'' θ x i l p' q| ≤ L_b)
    (hdb'_bdd : ∀ x i l q j, |db' θ x i l q j| ≤ L_b)
    (hddb_bdd : ∀ x i l j k, |ddb θ x i l j k| ≤ L_b)
    (ha'_lip : ∀ x y i q, |a' θ x i q - a' θ y i q| ≤ L_a * ∑ u : Fin d, |x u - y u|)
    (hda_lip : ∀ x y i j, |da θ x i j - da θ y i j| ≤ L_a * ∑ u : Fin d, |x u - y u|)
    (ha''_lip : ∀ x y i p' q, |a'' θ x i p' q - a'' θ y i p' q| ≤ L_a * ∑ u : Fin d, |x u - y u|)
    (hda'_lip : ∀ x y i q j, |da' θ x i q j - da' θ y i q j| ≤ L_a * ∑ u : Fin d, |x u - y u|)
    (hdda_lip : ∀ x y i j k, |dda θ x i j k - dda θ y i j k| ≤ L_a * ∑ u : Fin d, |x u - y u|)
    (hb'_lip : ∀ x y i l q, |b' θ x i l q - b' θ y i l q| ≤ L_b * ∑ u : Fin d, |x u - y u|)
    (hdb_lip : ∀ x y i l j, |db θ x i l j - db θ y i l j| ≤ L_b * ∑ u : Fin d, |x u - y u|)
    (hb''_lip : ∀ x y i l p' q,
      |b'' θ x i l p' q - b'' θ y i l p' q| ≤ L_b * ∑ u : Fin d, |x u - y u|)
    (hdb'_lip : ∀ x y i l q j,
      |db' θ x i l q j - db' θ y i l q j| ≤ L_b * ∑ u : Fin d, |x u - y u|)
    (hddb_lip : ∀ x y i l j k,
      |ddb θ x i l j k - ddb θ y i l j k| ≤ L_b * ∑ u : Fin d, |x u - y u|)
    (T : ℝ≥0) {p : ℝ} (hp : 2 ≤ p)
    {S₀ : Ω → Fin d → ℝ}
    (hS₀_lp4 : ∀ i : Fin d, MemLp (fun ω ↦ S₀ ω i) (ENNReal.ofReal (4 * p)) P)
    {J₀ : Ω → Fin d → Fin r → ℝ}
    (hJ₀_lp4 : ∀ (i : Fin d) (j : Fin r), MemLp (fun ω ↦ J₀ ω i j) (ENNReal.ofReal (4 * p)) P)
    {H₀ : Ω → Fin d → Fin r → Fin r → ℝ}
    (hH₀_lp2 : ∀ (i : Fin d) (j k : Fin r), MemLp (fun ω ↦ H₀ ω i j k) (ENNReal.ofReal (2 * p)) P)
    {S : ℝ≥0 → Ω → Fin d → ℝ} (hS : IsVectorStateSDE hW a b θ S₀ S)
    {J : ℝ≥0 → Ω → Fin d → Fin r → ℝ}
    (hJ : IsVectorFirstSensitivitySDE hW a' da b' db θ S J₀ J)
    {H : ℝ≥0 → Ω → Fin d → Fin r → Fin r → ℝ}
    (hH : IsVectorSecondSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ S J H₀ H) :
    ∃ c₃ : ℝ, 0 ≤ c₃ ∧
      ∀ (h : ℝ≥0), 0 < h →
        ∀ (Shat : ℝ≥0 → Ω → Fin d → ℝ) (Jhat : ℝ≥0 → Ω → Fin d → Fin r → ℝ)
          (Hhat : ℝ≥0 → Ω → Fin d → Fin r → Fin r → ℝ),
          IsEulerVectorStateSDE hW a b θ h S₀ Shat →
          IsEulerVectorFirstSensitivitySDE hW a' da b' db θ h Shat J₀ Jhat →
          IsEulerVectorSecondSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ h
            Shat Jhat H₀ Hhat →
          (∀ (i : Fin d) (j k : Fin r),
            MemLp (fun ω ↦ sSup ((fun t ↦ |Hhat t ω i j k - H t ω i j k|) '' Set.Icc 0 T))
              (ENNReal.ofReal p) P) ∧
          ∑ x : Fin d × Fin r × Fin r,
            ∫ ω, (sSup ((fun t ↦ |Hhat t ω x.1 x.2.1 x.2.2 - H t ω x.1 x.2.1 x.2.2|) ''
              Set.Icc 0 T)) ^ p ∂P ≤ c₃ * (h : ℝ) ^ (p / 2) := by
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have h2p : 2 ≤ 2 * p := by linarith
  have h2p0 : 0 < 2 * p := by linarith
  have h2p1 : 1 ≤ 2 * p := by linarith
  have h4p : 2 ≤ 4 * p := by linarith
  have h4p0 : 0 < 4 * p := by linarith
  have h4p1 : 1 ≤ 4 * p := by linarith
  have hp2_nn : 0 ≤ p / 2 := (half_pos hp0).le
  have hp_le_2p : ENNReal.ofReal p ≤ ENNReal.ofReal (2 * p) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have h2p_le_4p : ENNReal.ofReal (2 * p) ≤ ENNReal.ofReal (4 * p) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hS₀_lp2 (i : Fin d) := (hS₀_lp4 i).mono_exponent h2p_le_4p
  have hJ₀_lp2 (i : Fin d) (j : Fin r) := (hJ₀_lp4 i j).mono_exponent h2p_le_4p
  have hH₀_lp (i : Fin d) (j k : Fin r) := (hH₀_lp2 i j k).mono_exponent hp_le_2p
  have hS_proc (i : Fin d) := (isVectorStateSDE_iff hW a b θ S₀ S).mp hS i
  have hJ_proc (x : Fin d × Fin r) :=
    (isVectorFirstSensitivitySDE_iff hW a' da b' db θ S J₀ J).mp hJ x.1 x.2
  have hH_proc (x : Fin d × Fin r × Fin r) :=
    (isVectorSecondSensitivitySDE_iff hW a' a'' da' dda b' b'' db' ddb θ S J H₀ H).mp hH
      x.1 x.2.1 x.2.2
  -- Step 1: Collect h-independent moment, increment, and convergence constants
  obtain ⟨c₃_S2, hc₃_S2_nn, hS_conv2⟩ := eulerVectorStateSDE_memLp_and_rpow_sSup_sub_le hW hc
    hLa hLb ha_lip hb_lip T h2p hS₀_lp2 hS
  obtain ⟨c₂_S2, hc₂_S2_nn, hS_inc2⟩ := vectorStateSDE_rpow_sSup_sub_le hW hc hLa hLb ha_lip hb_lip
    T h2p hS₀_lp2 hS
  have h22p_eq : 2 * (2 * p) = 4 * p := by ring
  obtain ⟨c₃_J2, hc₃_J2_nn, hJ_conv2⟩ := eulerVectorFirstSensitivitySDE_memLp_and_rpow_sSup_sub_le
    hW hc hLa hLb ha_lip hb_lip ha'_bdd hda_bdd hb'_bdd hdb_bdd ha'_lip hda_lip hb'_lip hdb_lip
    T h2p (by simpa only [h22p_eq] using hS₀_lp4) (by simpa only [h22p_eq] using hJ₀_lp4) hS hJ
  obtain ⟨c₂_J2, hc₂_J2_nn, hJ_inc2⟩ := vectorFirstSensitivitySDE_rpow_sSup_sub_le hW hc hLa hLb
    ha'_bdd hda_bdd hb'_bdd hdb_bdd T h2p hJ₀_lp2 hJ
  obtain ⟨hMJ_lp4, c₁_J4, hc₁_J4_nn, hMJ_b4⟩ := vectorFirstSensitivitySDE_memLp_and_rpow_sSup_le
    hW hc hLa hLb ha'_bdd hda_bdd hb'_bdd hdb_bdd T h4p hJ₀_lp4 hJ
  have hMJ_lp2 (i : Fin d) (j : Fin r) := (hMJ_lp4 i j).mono_exponent h2p_le_4p
  -- Uniform Euler Jhat moment constant in L^{2p} (instantiate at dummy h = 0? No! We can get the
  -- exact h-independent constant directly Inside `fun h hh Shat Jhat Hhat`? WAIT: `c₃` MUST NOT
  -- depend on `h`, `Shat`, `Jhat`, `Hhat`! Notice `eulerVectorFirstSensitivitySDE_memLp...`
  -- constructs `c₁_hat` purely from `(J₀, L_a, L_b, T, 2*p)`! Let's build a canonical zero-step or
  -- direct bound on `Jhat` via `localized_multiItoSystem_sSup_le`!)
  let A₀_Jhat (y : Fin d × Fin r) (ω : Ω) : ℝ := L_a + L_a * ∑ q : Fin d, |J₀ ω q y.2|
  let B₀_Jhat (y : Fin d × Fin r) (_ : Fin m) (ω : Ω) : ℝ := L_b + L_b * ∑ q : Fin d, |J₀ ω q y.2|
  let c₁_Jhat2 : ℝ := (2 : ℝ) ^ (2 * p - 1) *
      (∑ y : Fin d × Fin r, ∫ ω, |J₀ ω y.1 y.2| ^ (2 * p) ∂P) +
    (2 : ℝ) ^ (2 * p - 1) * multiConstShortTimeConst (Fintype.card (Fin d × Fin r)) m (2 * p)
      L_a L_b 0 T (∑ y : Fin d × Fin r, ∫ ω, |A₀_Jhat y ω| ^ (2 * p) ∂P)
      (∑ y : Fin d × Fin r, ∑ l : Fin m, ∫ ω, |B₀_Jhat y l ω| ^ (2 * p) ∂P) *
      (T : ℝ) ^ ((2 * p) / 2)
  have hc₁_Jhat2_nn : 0 ≤ c₁_Jhat2 := by
    dsimp [c₁_Jhat2]
    have h1 : 0 ≤ ∑ y : Fin d × Fin r, ∫ ω, |J₀ ω y.1 y.2| ^ (2 * p) ∂P :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have h2 : 0 ≤ ∑ y : Fin d × Fin r, ∫ ω, |A₀_Jhat y ω| ^ (2 * p) ∂P :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have h3 : 0 ≤ ∑ y : Fin d × Fin r, ∑ l : Fin m, ∫ ω, |B₀_Jhat y l ω| ^ (2 * p) ∂P :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have := multiConstShortTimeConst_nonneg (N := Fintype.card (Fin d × Fin r)) (m := m) h2p
      hLa hLb (zero_le : (0 : ℝ≥0) ≤ T) h2 h3
    positivity
  obtain ⟨hMH_lp2, c₁_H2, hc₁_H2_nn, hMH_b2⟩ := vectorSecondSensitivitySDE_memLp_and_rpow_sSup_le
    hW hc hLa hLb ha'_bdd ha''_bdd hda'_bdd hdda_bdd hb'_bdd hb''_bdd hdb'_bdd hddb_bdd T h2p
    (fun i j ↦ (hJ_proc (i, j)).ae_continuous)
    (by simpa only [h22p_eq] using hMJ_lp4) hH₀_lp2 hH
  obtain ⟨c₂_Hp, hc₂_Hp_nn, hH_incp⟩ := vectorSecondSensitivitySDE_rpow_sSup_sub_le hW hc hLa hLb
    ha'_bdd ha''_bdd hda'_bdd hdda_bdd hb'_bdd hb''_bdd hdb'_bdd hddb_bdd T hp
    (fun i j ↦ (hJ_proc (i, j)).ae_continuous) hMJ_lp2 hH₀_lp hH
  let N₃ := Fintype.card (Fin d × Fin r × Fin r)
  let K_DS2 : ℝ := (2 : ℝ) ^ (2 * p - 1) * (max 1 (d : ℝ)) ^ (2 * p - 1) * (c₃_S2 + c₂_S2)
  let K_DJ2 : ℝ := (2 : ℝ) ^ (2 * p - 1) * (max 1 (d : ℝ)) ^ (2 * p - 1) * (c₃_J2 + c₂_J2)
  let K_SJ4 : ℝ := (max 1 (d : ℝ)) ^ (4 * p - 1) * c₁_J4
  let K_SJ2 : ℝ := 1 + K_SJ4
  let K_SJhat2 : ℝ := (max 1 (d : ℝ)) ^ (2 * p - 1) * c₁_Jhat2
  let K_SH2 : ℝ := (max 1 (d : ℝ)) ^ (2 * p - 1) * c₁_H2
  have hK_DS2_nn : 0 ≤ K_DS2 := by
    dsimp [K_DS2]; have : 0 < max 1 (d : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hK_DJ2_nn : 0 ≤ K_DJ2 := by
    dsimp [K_DJ2]; have : 0 < max 1 (d : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hK_SJ4_nn : 0 ≤ K_SJ4 := by
    dsimp [K_SJ4]; have : 0 < max 1 (d : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hK_SJ2_nn : 0 ≤ K_SJ2 := by dsimp [K_SJ2]; positivity
  have hK_SJhat2_nn : 0 ≤ K_SJhat2 := by
    dsimp [K_SJhat2]; have : 0 < max 1 (d : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hK_SH2_nn : 0 ≤ K_SH2 := by
    dsimp [K_SH2]; have : 0 < max 1 (d : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  let c_lin : ℝ := (4 : ℝ) ^ (p - 1) *
    (K_DS2 ^ ((1 : ℝ) / 2) + 2 * K_DJ2 ^ ((1 : ℝ) / 2) + (max 1 (d : ℝ)) ^ (p - 1) * c₂_Hp)
  let c_quad1 : ℝ := (3 : ℝ) ^ (p - 1) *
    (2 * (K_DS2 ^ ((1 : ℝ) / 2) * K_SJ2 ^ ((1 : ℝ) / 2)) +
      K_DS2 ^ ((1 : ℝ) / 2) * K_SH2 ^ ((1 : ℝ) / 2))
  let c_quad2 : ℝ := (3 : ℝ) ^ (p - 1) *
    (K_DJ2 ^ ((1 : ℝ) / 2) * K_SJhat2 ^ ((1 : ℝ) / 2) +
      K_DJ2 ^ ((1 : ℝ) / 2) * K_SJ2 ^ ((1 : ℝ) / 2) +
      K_DS2 ^ ((1 : ℝ) / 2) * K_SJ4 ^ ((1 : ℝ) / 2))
  let c_single : ℝ := (3 : ℝ) ^ (p - 1) * (c_lin + c_quad1 + c_quad2)
  let c_G : ℝ := (N₃ : ℝ) * c_single
  have hc_G_nn : 0 ≤ c_G := by
    dsimp [c_G, c_single, c_lin, c_quad1, c_quad2]
    have : 0 < max 1 (d : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  let c₃ : ℝ := multiConstShortTimeConst N₃ m p L_a L_b 0 T
    (L_a ^ p * c_G) ((m : ℝ) * (L_b ^ p * c_G)) * (T : ℝ) ^ (p / 2)
  have hc₃_nn : 0 ≤ c₃ :=
    mul_nonneg (multiConstShortTimeConst_nonneg (N := N₃) (m := m) hp hLa hLb
      (zero_le : (0 : ℝ≥0) ≤ T) (by positivity) (by positivity)) (by positivity)
  refine ⟨c₃, hc₃_nn, fun h hh Shat Jhat Hhat hShat hJhat hHhat ↦ ?_⟩
  have hhr_nn : 0 ≤ (h : ℝ) := NNReal.coe_nonneg h
  have hp_div2 : (2 * p) / 2 = p := by ring
  have hShat_proc (i : Fin d) := (isEulerVectorStateSDE_iff hW a b θ h S₀ Shat).mp hShat i
  have hJhat_proc (y : Fin d × Fin r) :=
    (isEulerVectorFirstSensitivitySDE_iff hW a' da b' db θ h Shat J₀ Jhat).mp hJhat y.1 y.2
  have hHhat_proc (x : Fin d × Fin r × Fin r) :=
    (isEulerVectorSecondSensitivitySDE_iff hW a' a'' da' dda b' b'' db' ddb θ h
      Shat Jhat H₀ Hhat).mp hHhat x.1 x.2.1 x.2.2
  have hEH_proc (x : Fin d × Fin r × Fin r) := (hHhat_proc x).sub hc (hH_proc x)
  -- Establish `∑ y, ∫ M_Jhat y ^ (2*p) ≤ c₁_Jhat2`
  have hJhat_mom2 : (∀ y : Fin d × Fin r,
      MemLp (fun ω ↦ sSup ((fun t ↦ |Jhat t ω y.1 y.2|) '' Set.Icc 0 T))
        (ENNReal.ofReal (2 * p)) P) ∧
      ∑ y : Fin d × Fin r,
        ∫ ω, (sSup ((fun t ↦ |Jhat t ω y.1 y.2|) '' Set.Icc 0 T)) ^ (2 * p) ∂P ≤ c₁_Jhat2 := by
    have hA₀_lp (y : Fin d × Fin r) : MemLp (A₀_Jhat y) (ENNReal.ofReal (2 * p)) P :=
      (memLp_const L_a).add
        ((memLp_sum_finset Finset.univ fun q _ ↦ (hJ₀_lp2 q y.2).norm).const_mul L_a)
    have hB₀_lp (y : Fin d × Fin r) (l : Fin m) :
        MemLp (B₀_Jhat y l) (ENNReal.ofReal (2 * p)) P :=
      (memLp_const L_b).add
        ((memLp_sum_finset Finset.univ fun q _ ↦ (hJ₀_lp2 q y.2).norm).const_mul L_b)
    have hμJ_b (y : Fin d × Fin r) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
        |da θ (Shat (floorStep h s) ω) y.1 y.2 +
          ∑ q : Fin d, a' θ (Shat (floorStep h s) ω) y.1 q * Jhat (floorStep h s) ω q y.2| ≤
          |A₀_Jhat y ω| + L_a * ∑ z : Fin d × Fin r,
            sSup ((fun u ↦ |Jhat u ω z.1 z.2 - Jhat 0 ω z.1 z.2|) '' Set.Icc 0 s) := by
      filter_upwards [ae_all_iff.mpr fun z : Fin d × Fin r ↦ (hJhat_proc z).ae_continuous,
        ae_all_iff.mpr fun z : Fin d × Fin r ↦ (hJhat_proc z).zero_ae_eq hc] with ω hcJ h0 s _
      have h1 := (abs_add_le (da θ (Shat (floorStep h s) ω) y.1 y.2)
          (∑ q : Fin d, a' θ (Shat (floorStep h s) ω) y.1 q *
            Jhat (floorStep h s) ω q y.2)).trans
        (add_le_add (hda_bdd _ y.1 y.2) (Finset.abs_sum_le_sum_abs _ Finset.univ))
      have h2 : (∑ q : Fin d, |a' θ (Shat (floorStep h s) ω) y.1 q *
            Jhat (floorStep h s) ω q y.2|) ≤
          L_a * ∑ q : Fin d, (|J₀ ω q y.2| +
            sSup ((fun u ↦ |Jhat u ω q y.2 - Jhat 0 ω q y.2|) '' Set.Icc 0 s)) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ ↦ ?_
        rw [abs_mul]; refine mul_le_mul (ha'_bdd _ y.1 q) ?_ (abs_nonneg _) hLa
        have htri : |Jhat (floorStep h s) ω q y.2| ≤
            |Jhat 0 ω q y.2| + |Jhat (floorStep h s) ω q y.2 - Jhat 0 ω q y.2| := by
          simpa using abs_add_le (Jhat 0 ω q y.2)
            (Jhat (floorStep h s) ω q y.2 - Jhat 0 ω q y.2)
        calc |Jhat (floorStep h s) ω q y.2|
            ≤ |Jhat 0 ω q y.2| + |Jhat (floorStep h s) ω q y.2 - Jhat 0 ω q y.2| := htri
          _ = |J₀ ω q y.2| + |Jhat (floorStep h s) ω q y.2 - Jhat 0 ω q y.2| :=
            congr_arg (· + _) (congr_arg abs (h0 (q, y.2)))
          _ ≤ _ := add_le_add le_rfl
              (le_csSup (isCompact_Icc.image ((hcJ (q, y.2)).sub continuous_const).abs).bddAbove
                ⟨floorStep h s, ⟨zero_le, floorStep_le h s⟩, rfl⟩)
      rw [Finset.sum_add_distrib, mul_add] at h2
      have hslice := sum_slice_prod_le_vec
        (f := fun z : Fin d × Fin r ↦
          sSup ((fun u ↦ |Jhat u ω z.1 z.2 - Jhat 0 ω z.1 z.2|) '' Set.Icc 0 s))
        (fun z ↦ sSup_abs_Icc_nonneg_vec zero_le ((hcJ z).sub continuous_const)) y.2
      have hA_nn : 0 ≤ A₀_Jhat y ω :=
        add_nonneg hLa (mul_nonneg hLa (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      rw [abs_of_nonneg hA_nn]; dsimp only [A₀_Jhat]
      linarith [mul_le_mul_of_nonneg_left hslice hLa]
    have hσJ_b (y : Fin d × Fin r) (l : Fin m) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
        |db θ (Shat (floorStep h s) ω) y.1 l y.2 +
          ∑ q : Fin d, b' θ (Shat (floorStep h s) ω) y.1 l q * Jhat (floorStep h s) ω q y.2| ≤
          |B₀_Jhat y l ω| + L_b * ∑ z : Fin d × Fin r,
            sSup ((fun u ↦ |Jhat u ω z.1 z.2 - Jhat 0 ω z.1 z.2|) '' Set.Icc 0 s) := by
      filter_upwards [ae_all_iff.mpr fun z : Fin d × Fin r ↦ (hJhat_proc z).ae_continuous,
        ae_all_iff.mpr fun z : Fin d × Fin r ↦ (hJhat_proc z).zero_ae_eq hc] with ω hcJ h0 s _
      have h1 := (abs_add_le (db θ (Shat (floorStep h s) ω) y.1 l y.2)
          (∑ q : Fin d, b' θ (Shat (floorStep h s) ω) y.1 l q *
            Jhat (floorStep h s) ω q y.2)).trans
        (add_le_add (hdb_bdd _ y.1 l y.2) (Finset.abs_sum_le_sum_abs _ Finset.univ))
      have h2 : (∑ q : Fin d, |b' θ (Shat (floorStep h s) ω) y.1 l q *
            Jhat (floorStep h s) ω q y.2|) ≤
          L_b * ∑ q : Fin d, (|J₀ ω q y.2| +
            sSup ((fun u ↦ |Jhat u ω q y.2 - Jhat 0 ω q y.2|) '' Set.Icc 0 s)) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ ↦ ?_
        rw [abs_mul]; refine mul_le_mul (hb'_bdd _ y.1 l q) ?_ (abs_nonneg _) hLb
        have htri : |Jhat (floorStep h s) ω q y.2| ≤
            |Jhat 0 ω q y.2| + |Jhat (floorStep h s) ω q y.2 - Jhat 0 ω q y.2| := by
          simpa using abs_add_le (Jhat 0 ω q y.2)
            (Jhat (floorStep h s) ω q y.2 - Jhat 0 ω q y.2)
        calc |Jhat (floorStep h s) ω q y.2|
            ≤ |Jhat 0 ω q y.2| + |Jhat (floorStep h s) ω q y.2 - Jhat 0 ω q y.2| := htri
          _ = |J₀ ω q y.2| + |Jhat (floorStep h s) ω q y.2 - Jhat 0 ω q y.2| :=
            congr_arg (· + _) (congr_arg abs (h0 (q, y.2)))
          _ ≤ _ := add_le_add le_rfl
              (le_csSup (isCompact_Icc.image ((hcJ (q, y.2)).sub continuous_const).abs).bddAbove
                ⟨floorStep h s, ⟨zero_le, floorStep_le h s⟩, rfl⟩)
      rw [Finset.sum_add_distrib, mul_add] at h2
      have hslice := sum_slice_prod_le_vec
        (f := fun z : Fin d × Fin r ↦
          sSup ((fun u ↦ |Jhat u ω z.1 z.2 - Jhat 0 ω z.1 z.2|) '' Set.Icc 0 s))
        (fun z ↦ sSup_abs_Icc_nonneg_vec zero_le ((hcJ z).sub continuous_const)) y.2
      have hB_nn : 0 ≤ B₀_Jhat y l ω :=
        add_nonneg hLb (mul_nonneg hLb (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      rw [abs_of_nonneg hB_nn]; dsimp only [B₀_Jhat]
      linarith [mul_le_mul_of_nonneg_left hslice hLb]
    exact localized_multiItoSystem_sSup_le hW hc hJhat_proc T h2p (fun y ↦ hJ₀_lp2 y.1 y.2)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      le_rfl hLa hLb
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hA₀_lp hB₀_lp le_rfl le_rfl hμJ_b hσJ_b
  obtain ⟨hMS_err_lp2, hMS_err_b2⟩ := hS_conv2 h hh Shat hShat
  obtain ⟨hMJ_err_lp2, hMJ_err_b2⟩ := hJ_conv2 h hh Shat Jhat hShat hJhat
  rw [hp_div2] at hMS_err_b2 hMJ_err_b2
  -- Define shared forcing building blocks
  let D_S (s : ℝ≥0) (ω : Ω) : ℝ := ∑ u : Fin d,
    (|Shat (floorStep h s) ω u - S (floorStep h s) ω u| + |S s ω u - S (floorStep h s) ω u|)
  let D_J (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ := ∑ q : Fin d,
    (|Jhat (floorStep h s) ω q j - J (floorStep h s) ω q j| +
      |J s ω q j - J (floorStep h s) ω q j|)
  let SJ_s (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ := ∑ q : Fin d, |J s ω q j|
  let SJ_hat_fl (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ := ∑ q : Fin d, |Jhat (floorStep h s) ω q j|
  let SH_s (j k : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ := ∑ q : Fin d, |H s ω q j k|
  let Lag_H (j k : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ :=
    ∑ q : Fin d, |H s ω q j k - H (floorStep h s) ω q j k|
  let G_lin (x : Fin d × Fin r × Fin r) (s : ℝ≥0) (ω : Ω) : ℝ :=
    D_S s ω + D_J x.2.2 s ω + D_J x.2.1 s ω + Lag_H x.2.1 x.2.2 s ω
  let G_q1 (x : Fin d × Fin r × Fin r) (s : ℝ≥0) (ω : Ω) : ℝ :=
    D_S s ω * SJ_s x.2.2 s ω + D_S s ω * SJ_s x.2.1 s ω + D_S s ω * SH_s x.2.1 x.2.2 s ω
  let G_q2 (x : Fin d × Fin r × Fin r) (s : ℝ≥0) (ω : Ω) : ℝ :=
    D_J x.2.2 s ω * SJ_hat_fl x.2.1 s ω + D_J x.2.1 s ω * SJ_s x.2.2 s ω +
      D_S s ω * (SJ_s x.2.2 s ω * SJ_s x.2.1 s ω)
  let G (x : Fin d × Fin r × Fin r) (s : ℝ≥0) (ω : Ω) : ℝ :=
    G_lin x s ω + G_q1 x s ω + G_q2 x s ω
  have hDS_nn (s : ℝ≥0) (ω : Ω) : 0 ≤ D_S s ω :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hDJ_nn (j : Fin r) (s : ℝ≥0) (ω : Ω) : 0 ≤ D_J j s ω :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hSJs_nn (j : Fin r) (s : ℝ≥0) (ω : Ω) : 0 ≤ SJ_s j s ω :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hSJhat_nn (j : Fin r) (s : ℝ≥0) (ω : Ω) : 0 ≤ SJ_hat_fl j s ω :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hSHs_nn (j k : Fin r) (s : ℝ≥0) (ω : Ω) : 0 ≤ SH_s j k s ω :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hLagH_nn (j k : Fin r) (s : ℝ≥0) (ω : Ω) : 0 ≤ Lag_H j k s ω :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hGlin_nn (x : Fin d × Fin r × Fin r) (s : ℝ≥0) (ω : Ω) : 0 ≤ G_lin x s ω :=
    add_nonneg (add_nonneg (add_nonneg (hDS_nn s ω) (hDJ_nn x.2.2 s ω)) (hDJ_nn x.2.1 s ω))
      (hLagH_nn x.2.1 x.2.2 s ω)
  have hGq1_nn (x : Fin d × Fin r × Fin r) (s : ℝ≥0) (ω : Ω) : 0 ≤ G_q1 x s ω :=
    add_nonneg (add_nonneg (mul_nonneg (hDS_nn s ω) (hSJs_nn x.2.2 s ω))
      (mul_nonneg (hDS_nn s ω) (hSJs_nn x.2.1 s ω)))
      (mul_nonneg (hDS_nn s ω) (hSHs_nn x.2.1 x.2.2 s ω))
  have hGq2_nn (x : Fin d × Fin r × Fin r) (s : ℝ≥0) (ω : Ω) : 0 ≤ G_q2 x s ω :=
    add_nonneg (add_nonneg (mul_nonneg (hDJ_nn x.2.2 s ω) (hSJhat_nn x.2.1 s ω))
      (mul_nonneg (hDJ_nn x.2.1 s ω) (hSJs_nn x.2.2 s ω)))
      (mul_nonneg (hDS_nn s ω) (mul_nonneg (hSJs_nn x.2.2 s ω) (hSJs_nn x.2.1 s ω)))
  have hG_nn (x : Fin d × Fin r × Fin r) (s : ℝ≥0) (ω : Ω) : 0 ≤ G x s ω :=
    add_nonneg (add_nonneg (hGlin_nn x s ω) (hGq1_nn x s ω)) (hGq2_nn x s ω)
  -- Product measurability of `G`
  have hDS_meas : AEStronglyMeasurable (Function.uncurry D_S) ((timeMeasure T).prod P) :=
    aestronglyMeasurable_uncurry_sum Finset.univ fun u _ ↦
      (aestronglyMeasurable_uncurry_abs_sub
        (aestronglyMeasurable_uncurry_floorStep T h (hShat_proc u).stronglyAdapted
          (hShat_proc u).ae_continuous)
        (aestronglyMeasurable_uncurry_floorStep T h (hS_proc u).stronglyAdapted
          (hS_proc u).ae_continuous)).add
      (aestronglyMeasurable_uncurry_abs_sub
        (aestronglyMeasurable_uncurry_adapted T (hS_proc u).stronglyAdapted
          (hS_proc u).ae_continuous)
        (aestronglyMeasurable_uncurry_floorStep T h (hS_proc u).stronglyAdapted
          (hS_proc u).ae_continuous))
  have hDJ_meas (j : Fin r) :
      AEStronglyMeasurable (Function.uncurry (D_J j)) ((timeMeasure T).prod P) :=
    aestronglyMeasurable_uncurry_sum Finset.univ fun q _ ↦
      (aestronglyMeasurable_uncurry_abs_sub
        (aestronglyMeasurable_uncurry_floorStep T h (hJhat_proc (q, j)).stronglyAdapted
          (hJhat_proc (q, j)).ae_continuous)
        (aestronglyMeasurable_uncurry_floorStep T h (hJ_proc (q, j)).stronglyAdapted
          (hJ_proc (q, j)).ae_continuous)).add
      (aestronglyMeasurable_uncurry_abs_sub
        (aestronglyMeasurable_uncurry_adapted T (hJ_proc (q, j)).stronglyAdapted
          (hJ_proc (q, j)).ae_continuous)
        (aestronglyMeasurable_uncurry_floorStep T h (hJ_proc (q, j)).stronglyAdapted
          (hJ_proc (q, j)).ae_continuous))
  have hSJs_meas (j : Fin r) :
      AEStronglyMeasurable (Function.uncurry (SJ_s j)) ((timeMeasure T).prod P) :=
    aestronglyMeasurable_uncurry_sum Finset.univ fun q _ ↦
      aestronglyMeasurable_uncurry_abs
        (aestronglyMeasurable_uncurry_adapted T (hJ_proc (q, j)).stronglyAdapted
          (hJ_proc (q, j)).ae_continuous)
  have hSJhat_meas (j : Fin r) :
      AEStronglyMeasurable (Function.uncurry (SJ_hat_fl j)) ((timeMeasure T).prod P) :=
    aestronglyMeasurable_uncurry_sum Finset.univ fun q _ ↦
      aestronglyMeasurable_uncurry_abs
        (aestronglyMeasurable_uncurry_floorStep T h (hJhat_proc (q, j)).stronglyAdapted
          (hJhat_proc (q, j)).ae_continuous)
  have hSHs_meas (j k : Fin r) :
      AEStronglyMeasurable (Function.uncurry (SH_s j k)) ((timeMeasure T).prod P) :=
    aestronglyMeasurable_uncurry_sum Finset.univ fun q _ ↦
      aestronglyMeasurable_uncurry_abs
        (aestronglyMeasurable_uncurry_adapted T (hH_proc (q, j, k)).stronglyAdapted
          (hH_proc (q, j, k)).ae_continuous)
  have hLagH_meas (j k : Fin r) :
      AEStronglyMeasurable (Function.uncurry (Lag_H j k)) ((timeMeasure T).prod P) :=
    aestronglyMeasurable_uncurry_sum Finset.univ fun q _ ↦
      aestronglyMeasurable_uncurry_abs_sub
        (aestronglyMeasurable_uncurry_adapted T (hH_proc (q, j, k)).stronglyAdapted
          (hH_proc (q, j, k)).ae_continuous)
        (aestronglyMeasurable_uncurry_floorStep T h (hH_proc (q, j, k)).stronglyAdapted
          (hH_proc (q, j, k)).ae_continuous)
  have hG_meas (x : Fin d × Fin r × Fin r) :
      AEStronglyMeasurable (Function.uncurry (G x)) ((timeMeasure T).prod P) := by
    have m_lin := ((hDS_meas.add (hDJ_meas x.2.2)).add (hDJ_meas x.2.1)).add
      (hLagH_meas x.2.1 x.2.2)
    have m_q1 := ((hDS_meas.mul (hSJs_meas x.2.2)).add (hDS_meas.mul (hSJs_meas x.2.1))).add
      (hDS_meas.mul (hSHs_meas x.2.1 x.2.2))
    have m_q2 := (((hDJ_meas x.2.2).mul (hSJhat_meas x.2.1)).add
      ((hDJ_meas x.2.1).mul (hSJs_meas x.2.2))).add
      (hDS_meas.mul ((hSJs_meas x.2.2).mul (hSJs_meas x.2.1)))
    exact (m_lin.add m_q1).add m_q2
  -- Slice moment bounds at `s ∈ Set.Ioc 0 T`
  have hDS_slice (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) :
      MemLp (D_S s) (ENNReal.ofReal (2 * p)) P ∧
        ∫ ω, |D_S s ω| ^ (2 * p) ∂P ≤ K_DS2 * (h : ℝ) ^ p := by
    have hfl_mem : floorStep h s ∈ Set.Icc 0 T := ⟨zero_le, (floorStep_le h s).trans hs.2⟩
    have hu1 (u : Fin d) := memLp_eval_le_sSup hfl_mem h2p0
      ((hShat_proc u).sub hc (hS_proc u)).stronglyAdapted
      ((hShat_proc u).sub hc (hS_proc u)).ae_continuous (hMS_err_lp2 u)
    obtain ⟨hinc_lp, hinc_b⟩ := hS_inc2 (floorStep h s) s (floorStep_le h s) hs.2
    rw [hp_div2] at hinc_b
    have hu2 (u : Fin d) := memLp_eval_sub_le_sSup (floorStep_le h s) h2p0
      (hS_proc u).stronglyAdapted (hS_proc u).ae_continuous (hinc_lp u)
    have hterm_lp (u : Fin d) : MemLp (fun ω ↦
        |Shat (floorStep h s) ω u - S (floorStep h s) ω u| +
          |S s ω u - S (floorStep h s) ω u|) (ENNReal.ofReal (2 * p)) P :=
      (hu1 u).1.add (hu2 u).1
    have hterm_sum : ∑ u : Fin d, ∫ ω,
        (|Shat (floorStep h s) ω u - S (floorStep h s) ω u| +
          |S s ω u - S (floorStep h s) ω u|) ^ (2 * p) ∂P ≤
        (2 : ℝ) ^ (2 * p - 1) * (c₃_S2 + c₂_S2) * (h : ℝ) ^ p := by
      have hu_le (u : Fin d) : ∫ ω,
          (|Shat (floorStep h s) ω u - S (floorStep h s) ω u| +
            |S s ω u - S (floorStep h s) ω u|) ^ (2 * p) ∂P ≤
          (2 : ℝ) ^ (2 * p - 1) *
            (∫ ω, |Shat (floorStep h s) ω u - S (floorStep h s) ω u| ^ (2 * p) ∂P +
              ∫ ω, |S s ω u - S (floorStep h s) ω u| ^ (2 * p) ∂P) := by
        have hi_lhs : Integrable (fun ω ↦
            (|Shat (floorStep h s) ω u - S (floorStep h s) ω u| +
              |S s ω u - S (floorStep h s) ω u|) ^ (2 * p)) P := by
          refine (integrable_rpow_of_memLp_abs_vec h2p0 (hterm_lp u)).congr (.of_forall fun _ ↦ ?_)
          dsimp only; rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
        have hi1 : Integrable (fun ω ↦
            |Shat (floorStep h s) ω u - S (floorStep h s) ω u| ^ (2 * p)) P := by
          simpa only [abs_abs, Pi.sub_apply] using
            integrable_rpow_of_memLp_abs_vec h2p0 (hu1 u).1
        have hi2 : Integrable (fun ω ↦ |S s ω u - S (floorStep h s) ω u| ^ (2 * p)) P := by
          simpa only [abs_abs] using integrable_rpow_of_memLp_abs_vec h2p0 (hu2 u).1
        calc _ ≤ ∫ ω, ((2 : ℝ) ^ (2 * p - 1) *
                |Shat (floorStep h s) ω u - S (floorStep h s) ω u| ^ (2 * p) +
              (2 : ℝ) ^ (2 * p - 1) *
                |S s ω u - S (floorStep h s) ω u| ^ (2 * p)) ∂P :=
              integral_mono hi_lhs ((hi1.const_mul _).add (hi2.const_mul _)) fun _ ↦
                (rpow_add2_le (abs_nonneg _) (abs_nonneg _) h2p1).trans_eq (mul_add _ _ _)
          _ = _ := by
              rw [integral_add (hi1.const_mul _) (hi2.const_mul _),
                integral_const_mul, integral_const_mul, mul_add]
      have s1 := (Finset.sum_le_sum fun u _ ↦ (hu1 u).2).trans hMS_err_b2
      have s2 := (Finset.sum_le_sum fun u _ ↦ (hu2 u).2).trans
        (hinc_b.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (floorStep_le h s)))
            (sub_floorStep_le hh s) hp0.le) hc₂_S2_nn))
      calc _ ≤ ∑ u : Fin d, (2 : ℝ) ^ (2 * p - 1) *
              (∫ ω, |Shat (floorStep h s) ω u - S (floorStep h s) ω u| ^ (2 * p) ∂P +
                ∫ ω, |S s ω u - S (floorStep h s) ω u| ^ (2 * p) ∂P) :=
            Finset.sum_le_sum fun u _ ↦ hu_le u
        _ = (2 : ℝ) ^ (2 * p - 1) *
              ((∑ u, ∫ ω, |Shat (floorStep h s) ω u - S (floorStep h s) ω u| ^ (2 * p) ∂P) +
                ∑ u, ∫ ω, |S s ω u - S (floorStep h s) ω u| ^ (2 * p) ∂P) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (2 : ℝ) ^ (2 * p - 1) * (c₃_S2 * (h : ℝ) ^ p + c₂_S2 * (h : ℝ) ^ p) :=
            mul_le_mul_of_nonneg_left (add_le_add s1 s2) (by positivity)
        _ = _ := by ring
    obtain ⟨hlp, _, hle⟩ := memLp_and_rpow_sum_le h2p1
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hterm_lp hterm_sum
    rw [Fintype.card_fin] at hle
    have habs_eq : (∫ ω, |D_S s ω| ^ (2 * p) ∂P) = ∫ ω, D_S s ω ^ (2 * p) ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [abs_of_nonneg (hDS_nn s ω)])
    exact ⟨hlp, habs_eq.trans_le (hle.trans_eq (by dsimp [K_DS2]; ring))⟩
  have hDJ_slice (j : Fin r) (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) :
      MemLp (D_J j s) (ENNReal.ofReal (2 * p)) P ∧
        ∫ ω, |D_J j s ω| ^ (2 * p) ∂P ≤ K_DJ2 * (h : ℝ) ^ p := by
    have hfl_mem : floorStep h s ∈ Set.Icc 0 T := ⟨zero_le, (floorStep_le h s).trans hs.2⟩
    have hq1 (q : Fin d) := memLp_eval_le_sSup hfl_mem h2p0
      ((hJhat_proc (q, j)).sub hc (hJ_proc (q, j))).stronglyAdapted
      ((hJhat_proc (q, j)).sub hc (hJ_proc (q, j))).ae_continuous (hMJ_err_lp2 q j)
    obtain ⟨hinc_lp, hinc_b⟩ := hJ_inc2 (floorStep h s) s (floorStep_le h s) hs.2
    rw [hp_div2] at hinc_b
    have hq2 (q : Fin d) := memLp_eval_sub_le_sSup (floorStep_le h s) h2p0
      (hJ_proc (q, j)).stronglyAdapted (hJ_proc (q, j)).ae_continuous (hinc_lp q j)
    have hterm_lp (q : Fin d) : MemLp (fun ω ↦
        |Jhat (floorStep h s) ω q j - J (floorStep h s) ω q j| +
          |J s ω q j - J (floorStep h s) ω q j|) (ENNReal.ofReal (2 * p)) P :=
      (hq1 q).1.add (hq2 q).1
    have hterm_sum : ∑ q : Fin d, ∫ ω,
        (|Jhat (floorStep h s) ω q j - J (floorStep h s) ω q j| +
          |J s ω q j - J (floorStep h s) ω q j|) ^ (2 * p) ∂P ≤
        (2 : ℝ) ^ (2 * p - 1) * (c₃_J2 + c₂_J2) * (h : ℝ) ^ p := by
      have hq_le (q : Fin d) : ∫ ω,
          (|Jhat (floorStep h s) ω q j - J (floorStep h s) ω q j| +
            |J s ω q j - J (floorStep h s) ω q j|) ^ (2 * p) ∂P ≤
          (2 : ℝ) ^ (2 * p - 1) *
            (∫ ω, |Jhat (floorStep h s) ω q j - J (floorStep h s) ω q j| ^ (2 * p) ∂P +
              ∫ ω, |J s ω q j - J (floorStep h s) ω q j| ^ (2 * p) ∂P) := by
        have hi_lhs : Integrable (fun ω ↦
            (|Jhat (floorStep h s) ω q j - J (floorStep h s) ω q j| +
              |J s ω q j - J (floorStep h s) ω q j|) ^ (2 * p)) P := by
          refine (integrable_rpow_of_memLp_abs_vec h2p0 (hterm_lp q)).congr (.of_forall fun _ ↦ ?_)
          dsimp only; rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
        have hi1 : Integrable (fun ω ↦
            |Jhat (floorStep h s) ω q j - J (floorStep h s) ω q j| ^ (2 * p)) P := by
          simpa only [abs_abs, Pi.sub_apply] using
            integrable_rpow_of_memLp_abs_vec h2p0 (hq1 q).1
        have hi2 : Integrable (fun ω ↦ |J s ω q j - J (floorStep h s) ω q j| ^ (2 * p)) P := by
          simpa only [abs_abs] using integrable_rpow_of_memLp_abs_vec h2p0 (hq2 q).1
        calc _ ≤ ∫ ω, ((2 : ℝ) ^ (2 * p - 1) *
                |Jhat (floorStep h s) ω q j - J (floorStep h s) ω q j| ^ (2 * p) +
              (2 : ℝ) ^ (2 * p - 1) *
                |J s ω q j - J (floorStep h s) ω q j| ^ (2 * p)) ∂P :=
              integral_mono hi_lhs ((hi1.const_mul _).add (hi2.const_mul _)) fun _ ↦
                (rpow_add2_le (abs_nonneg _) (abs_nonneg _) h2p1).trans_eq (mul_add _ _ _)
          _ = _ := by
              rw [integral_add (hi1.const_mul _) (hi2.const_mul _),
                integral_const_mul, integral_const_mul, mul_add]
      have s1 : ∑ q : Fin d,
          ∫ ω, |Jhat (floorStep h s) ω q j - J (floorStep h s) ω q j| ^ (2 * p) ∂P ≤
          c₃_J2 * (h : ℝ) ^ p :=
        (Finset.sum_le_sum fun q _ ↦ (hq1 q).2).trans
          ((sum_slice_prod_le_vec
            (f := fun y : Fin d × Fin r ↦
              ∫ ω, (sSup ((fun t ↦ |Jhat t ω y.1 y.2 - J t ω y.1 y.2|) ''
                Set.Icc 0 T)) ^ (2 * p) ∂P)
            (fun y ↦ integral_nonneg_of_ae
              (((hJhat_proc y).sub hc (hJ_proc y)).ae_continuous.mono fun _ hcE ↦
                Real.rpow_nonneg (sSup_abs_Icc_nonneg_vec zero_le hcE) _)) j).trans hMJ_err_b2)
      have s2 : ∑ q : Fin d, ∫ ω, |J s ω q j - J (floorStep h s) ω q j| ^ (2 * p) ∂P ≤
          c₂_J2 * (h : ℝ) ^ p :=
        (Finset.sum_le_sum fun q _ ↦ (hq2 q).2).trans
          ((sum_slice_prod_le_vec
            (f := fun y : Fin d × Fin r ↦
              ∫ ω, (sSup ((fun r ↦ |J r ω y.1 y.2 - J (floorStep h s) ω y.1 y.2|) ''
                Set.Icc (floorStep h s) s)) ^ (2 * p) ∂P)
            (fun y ↦ integral_nonneg_of_ae ((hJ_proc y).ae_continuous.mono fun _ hcJ ↦
              Real.rpow_nonneg
                (sSup_abs_Icc_nonneg_vec (floorStep_le h s) (hcJ.sub continuous_const)) _)) j).trans
            (hinc_b.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (floorStep_le h s)))
                (sub_floorStep_le hh s) hp0.le) hc₂_J2_nn)))
      calc _ ≤ ∑ q : Fin d, (2 : ℝ) ^ (2 * p - 1) *
              (∫ ω, |Jhat (floorStep h s) ω q j - J (floorStep h s) ω q j| ^ (2 * p) ∂P +
                ∫ ω, |J s ω q j - J (floorStep h s) ω q j| ^ (2 * p) ∂P) :=
            Finset.sum_le_sum fun q _ ↦ hq_le q
        _ = (2 : ℝ) ^ (2 * p - 1) *
              ((∑ q, ∫ ω, |Jhat (floorStep h s) ω q j - J (floorStep h s) ω q j| ^ (2 * p) ∂P) +
                ∑ q, ∫ ω, |J s ω q j - J (floorStep h s) ω q j| ^ (2 * p) ∂P) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (2 : ℝ) ^ (2 * p - 1) * (c₃_J2 * (h : ℝ) ^ p + c₂_J2 * (h : ℝ) ^ p) :=
            mul_le_mul_of_nonneg_left (add_le_add s1 s2) (by positivity)
        _ = _ := by ring
    obtain ⟨hlp, _, hle⟩ := memLp_and_rpow_sum_le h2p1
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hterm_lp hterm_sum
    rw [Fintype.card_fin] at hle
    have habs_eq : (∫ ω, |D_J j s ω| ^ (2 * p) ∂P) = ∫ ω, D_J j s ω ^ (2 * p) ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [abs_of_nonneg (hDJ_nn j s ω)])
    exact ⟨hlp, habs_eq.trans_le (hle.trans_eq (by dsimp [K_DJ2]; ring))⟩
  have hSJs_slice4 (j : Fin r) (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) :
      MemLp (SJ_s j s) (ENNReal.ofReal (4 * p)) P ∧
        ∫ ω, |SJ_s j s ω| ^ (4 * p) ∂P ≤ K_SJ4 := by
    have hq (q : Fin d) := memLp_eval_le_sSup ⟨zero_le, hs.2⟩ h4p0
      (hJ_proc (q, j)).stronglyAdapted (hJ_proc (q, j)).ae_continuous (hMJ_lp4 q j)
    have hsum_q : ∑ q : Fin d, ∫ ω, |J s ω q j| ^ (4 * p) ∂P ≤ c₁_J4 :=
      (Finset.sum_le_sum fun q _ ↦ (hq q).2).trans
        ((sum_slice_prod_le_vec
          (f := fun y : Fin d × Fin r ↦
            ∫ ω, (sSup ((fun t ↦ |J t ω y.1 y.2|) '' Set.Icc 0 T)) ^ (4 * p) ∂P)
          (fun y ↦ integral_nonneg_of_ae ((hJ_proc y).ae_continuous.mono fun _ hcJ ↦
            Real.rpow_nonneg (sSup_abs_Icc_nonneg_vec zero_le hcJ) _)) j).trans hMJ_b4)
    obtain ⟨hlp, _, hle⟩ := memLp_and_rpow_sum_le h4p1 (fun _ _ ↦ abs_nonneg _)
      (fun q ↦ (hq q).1) hsum_q
    rw [Fintype.card_fin] at hle
    have habs_eq : (∫ ω, |SJ_s j s ω| ^ (4 * p) ∂P) = ∫ ω, SJ_s j s ω ^ (4 * p) ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [abs_of_nonneg (hSJs_nn j s ω)])
    exact ⟨hlp, habs_eq.trans_le hle⟩
  have hSJs_slice2 (j : Fin r) (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) :
      MemLp (SJ_s j s) (ENNReal.ofReal (2 * p)) P ∧
        ∫ ω, |SJ_s j s ω| ^ (2 * p) ∂P ≤ K_SJ2 := by
    obtain ⟨hlp4, hb4⟩ := hSJs_slice4 j s hs
    have hlp2 := hlp4.mono_exponent h2p_le_4p
    have hpt : ∀ ω, |SJ_s j s ω| ^ (2 * p) ≤ 1 + |SJ_s j s ω| ^ (4 * p) := fun ω ↦ by
      rcases le_total |SJ_s j s ω| 1 with hle1 | hge1
      · exact (Real.rpow_le_one (abs_nonneg _) hle1 h2p0.le).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
      · exact (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith : 2 * p ≤ 4 * p)).trans
          (le_add_of_nonneg_left zero_le_one)
    refine ⟨hlp2, ?_⟩
    calc ∫ ω, |SJ_s j s ω| ^ (2 * p) ∂P
        ≤ ∫ ω, (1 + |SJ_s j s ω| ^ (4 * p)) ∂P :=
          integral_mono (integrable_rpow_of_memLp_abs_vec h2p0 hlp2)
            ((integrable_const 1).add (integrable_rpow_of_memLp_abs_vec h4p0 hlp4)) hpt
      _ = 1 + ∫ ω, |SJ_s j s ω| ^ (4 * p) ∂P := by
          rw [integral_add (integrable_const 1) (integrable_rpow_of_memLp_abs_vec h4p0 hlp4),
            integral_const, probReal_univ, one_smul]
      _ ≤ K_SJ2 := add_le_add le_rfl hb4
  have hSJhat_slice2 (j : Fin r) (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) :
      MemLp (SJ_hat_fl j s) (ENNReal.ofReal (2 * p)) P ∧
        ∫ ω, |SJ_hat_fl j s ω| ^ (2 * p) ∂P ≤ K_SJhat2 := by
    have hfl_mem : floorStep h s ∈ Set.Icc 0 T := ⟨zero_le, (floorStep_le h s).trans hs.2⟩
    have hq (q : Fin d) := memLp_eval_le_sSup hfl_mem h2p0
      (hJhat_proc (q, j)).stronglyAdapted (hJhat_proc (q, j)).ae_continuous (hJhat_mom2.1 (q, j))
    have hsum_q : ∑ q : Fin d, ∫ ω, |Jhat (floorStep h s) ω q j| ^ (2 * p) ∂P ≤ c₁_Jhat2 :=
      (Finset.sum_le_sum fun q _ ↦ (hq q).2).trans
        ((sum_slice_prod_le_vec
          (f := fun y : Fin d × Fin r ↦
            ∫ ω, (sSup ((fun t ↦ |Jhat t ω y.1 y.2|) '' Set.Icc 0 T)) ^ (2 * p) ∂P)
          (fun y ↦ integral_nonneg_of_ae ((hJhat_proc y).ae_continuous.mono fun _ hcJ ↦
            Real.rpow_nonneg (sSup_abs_Icc_nonneg_vec zero_le hcJ) _)) j).trans hJhat_mom2.2)
    obtain ⟨hlp, _, hle⟩ := memLp_and_rpow_sum_le h2p1 (fun _ _ ↦ abs_nonneg _)
      (fun q ↦ (hq q).1) hsum_q
    rw [Fintype.card_fin] at hle
    have habs_eq : (∫ ω, |SJ_hat_fl j s ω| ^ (2 * p) ∂P) = ∫ ω, SJ_hat_fl j s ω ^ (2 * p) ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [abs_of_nonneg (hSJhat_nn j s ω)])
    exact ⟨hlp, habs_eq.trans_le hle⟩
  have hSHs_slice2 (j k : Fin r) (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) :
      MemLp (SH_s j k s) (ENNReal.ofReal (2 * p)) P ∧
        ∫ ω, |SH_s j k s ω| ^ (2 * p) ∂P ≤ K_SH2 := by
    have hq (q : Fin d) := memLp_eval_le_sSup ⟨zero_le, hs.2⟩ h2p0
      (hH_proc (q, j, k)).stronglyAdapted (hH_proc (q, j, k)).ae_continuous (hMH_lp2 q j k)
    have hsum_q : ∑ q : Fin d, ∫ ω, |H s ω q j k| ^ (2 * p) ∂P ≤ c₁_H2 :=
      (Finset.sum_le_sum fun q _ ↦ (hq q).2).trans
        ((sum_slice_triple_le_vec
          (f := fun z : Fin d × Fin r × Fin r ↦
            ∫ ω, (sSup ((fun t ↦ |H t ω z.1 z.2.1 z.2.2|) '' Set.Icc 0 T)) ^ (2 * p) ∂P)
          (fun z ↦ integral_nonneg_of_ae ((hH_proc z).ae_continuous.mono fun _ hcH ↦
            Real.rpow_nonneg (sSup_abs_Icc_nonneg_vec zero_le hcH) _)) j k).trans hMH_b2)
    obtain ⟨hlp, _, hle⟩ := memLp_and_rpow_sum_le h2p1 (fun _ _ ↦ abs_nonneg _)
      (fun q ↦ (hq q).1) hsum_q
    rw [Fintype.card_fin] at hle
    have habs_eq : (∫ ω, |SH_s j k s ω| ^ (2 * p) ∂P) = ∫ ω, SH_s j k s ω ^ (2 * p) ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [abs_of_nonneg (hSHs_nn j k s ω)])
    exact ⟨hlp, habs_eq.trans_le hle⟩
  have hLagH_slice (j k : Fin r) (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) :
      MemLp (Lag_H j k s) (ENNReal.ofReal p) P ∧
        ∫ ω, Lag_H j k s ω ^ p ∂P ≤
          ((max 1 (d : ℝ)) ^ (p - 1) * c₂_Hp) * (h : ℝ) ^ (p / 2) := by
    obtain ⟨hinc_lp, hinc_b⟩ := hH_incp (floorStep h s) s (floorStep_le h s) hs.2
    have hq (q : Fin d) := memLp_eval_sub_le_sSup (floorStep_le h s) hp0
      (hH_proc (q, j, k)).stronglyAdapted (hH_proc (q, j, k)).ae_continuous (hinc_lp q j k)
    have hsum_q : ∑ q : Fin d, ∫ ω, |H s ω q j k - H (floorStep h s) ω q j k| ^ p ∂P ≤
        c₂_Hp * (h : ℝ) ^ (p / 2) := by
      calc ∑ q : Fin d, ∫ ω, |H s ω q j k - H (floorStep h s) ω q j k| ^ p ∂P
          ≤ ∑ q : Fin d, ∫ ω, (sSup ((fun r ↦ |H r ω q j k - H (floorStep h s) ω q j k|) ''
              Set.Icc (floorStep h s) s)) ^ p ∂P := Finset.sum_le_sum fun q _ ↦ (hq q).2
        _ ≤ ∑ z : Fin d × Fin r × Fin r,
              ∫ ω, (sSup ((fun r ↦
                |H r ω z.1 z.2.1 z.2.2 - H (floorStep h s) ω z.1 z.2.1 z.2.2|) ''
                Set.Icc (floorStep h s) s)) ^ p ∂P :=
            sum_slice_triple_le_vec
              (f := fun z : Fin d × Fin r × Fin r ↦
                ∫ ω, (sSup ((fun r ↦
                  |H r ω z.1 z.2.1 z.2.2 - H (floorStep h s) ω z.1 z.2.1 z.2.2|) ''
                  Set.Icc (floorStep h s) s)) ^ p ∂P)
              (fun z ↦ integral_nonneg_of_ae ((hH_proc z).ae_continuous.mono fun _ hcH ↦
                Real.rpow_nonneg
                  (sSup_abs_Icc_nonneg_vec (floorStep_le h s) (hcH.sub continuous_const)) _)) j k
        _ ≤ c₂_Hp * ((s : ℝ) - (floorStep h s : ℝ)) ^ (p / 2) := hinc_b
        _ ≤ c₂_Hp * (h : ℝ) ^ (p / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (floorStep_le h s)))
                (sub_floorStep_le hh s) hp2_nn) hc₂_Hp_nn
    obtain ⟨hlp, _, hle⟩ := memLp_and_rpow_sum_le hp1 (fun _ _ ↦ abs_nonneg _)
      (fun q ↦ (hq q).1) hsum_q
    rw [Fintype.card_fin] at hle
    exact ⟨hlp, hle.trans_eq (by ring)⟩
  -- Combine into `G x s` slice bound
  have hcs_helper {X Y : Ω → ℝ} {CX CY : ℝ} (hCX : 0 ≤ CX) (_hCY : 0 ≤ CY)
      (hX_nn : ∀ ω, 0 ≤ X ω) (hY_nn : ∀ ω, 0 ≤ Y ω)
      (hX2 : MemLp X (ENNReal.ofReal (2 * p)) P) (hY2 : MemLp Y (ENNReal.ofReal (2 * p)) P)
      (hXb : ∫ ω, |X ω| ^ (2 * p) ∂P ≤ CX * (h : ℝ) ^ p)
      (hYb : ∫ ω, |Y ω| ^ (2 * p) ∂P ≤ CY) :
      MemLp (fun ω ↦ X ω * Y ω) (ENNReal.ofReal p) P ∧
        Integrable (fun ω ↦ (X ω * Y ω) ^ p) P ∧
        ∫ ω, (X ω * Y ω) ^ p ∂P ≤
          (CX ^ ((1 : ℝ) / 2) * CY ^ ((1 : ℝ) / 2)) * (h : ℝ) ^ (p / 2) := by
    obtain ⟨hlp, hb⟩ := memLp_mul_of_memLp_two_mul_vec hp0 hX2 hY2
    have hint : Integrable (fun ω ↦ (X ω * Y ω) ^ p) P := by
      refine (integrable_rpow_of_memLp_abs_vec hp0 hlp).congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [abs_of_nonneg (mul_nonneg (hX_nn ω) (hY_nn ω))]
    have heq : (∫ ω, (X ω * Y ω) ^ p ∂P) = ∫ ω, |X ω * Y ω| ^ p ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [abs_of_nonneg (mul_nonneg (hX_nn ω) (hY_nn ω))])
    refine ⟨hlp, hint, ?_⟩
    rw [heq]; refine hb.trans ?_
    have m1 : (∫ ω, |X ω| ^ (2 * p) ∂P) ^ ((1 : ℝ) / 2) ≤ (CX * (h : ℝ) ^ p) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hXb
        (by norm_num)
    have m2 : (∫ ω, |Y ω| ^ (2 * p) ∂P) ^ ((1 : ℝ) / 2) ≤ CY ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hYb
        (by norm_num)
    exact (mul_le_mul m1 m2
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
      (Real.rpow_nonneg (mul_nonneg hCX (Real.rpow_nonneg hhr_nn p)) _)).trans_eq
      (by rw [sqrt_mul_rpow_eq hCX hhr_nn]; ring)
  have hG_slice (x : Fin d × Fin r × Fin r) (s : ℝ≥0) (hs : s ∈ Set.Ioc 0 T) :
      Integrable (fun ω ↦ G x s ω ^ p) P ∧
        ∫ ω, G x s ω ^ p ∂P ≤ c_single * (h : ℝ) ^ (p / 2) := by
    obtain ⟨hDS2, hDSb2⟩ := hDS_slice s hs
    obtain ⟨hDJk2, hDJkb2⟩ := hDJ_slice x.2.2 s hs
    obtain ⟨hDJj2, hDJjb2⟩ := hDJ_slice x.2.1 s hs
    obtain ⟨hSJk4, hSJkb4⟩ := hSJs_slice4 x.2.2 s hs
    obtain ⟨hSJj4, hSJjb4⟩ := hSJs_slice4 x.2.1 s hs
    obtain ⟨hSJk2, hSJkb2⟩ := hSJs_slice2 x.2.2 s hs
    obtain ⟨hSJj2, hSJjb2⟩ := hSJs_slice2 x.2.1 s hs
    obtain ⟨hSJhatj2, hSJhatjb2⟩ := hSJhat_slice2 x.2.1 s hs
    obtain ⟨hSH2, hSHb2⟩ := hSHs_slice2 x.2.1 x.2.2 s hs
    obtain ⟨hLagp, hLagbp⟩ := hLagH_slice x.2.1 x.2.2 s hs
    have h1_int : (∫ _ : Ω, |(1 : ℝ)| ^ (2 * p) ∂P) ≤ 1 := by simp [probReal_univ]
    obtain ⟨hDSp_m, hDSp_i, hDSp_b⟩ :=
      hcs_helper hK_DS2_nn zero_le_one (hDS_nn s) (fun _ ↦ zero_le_one)
      hDS2 (memLp_const 1) hDSb2 h1_int
    obtain ⟨hDJkp_m, hDJkp_i, hDJkp_b⟩ := hcs_helper hK_DJ2_nn zero_le_one (hDJ_nn x.2.2 s)
      (fun _ ↦ zero_le_one) hDJk2 (memLp_const 1) hDJkb2 h1_int
    obtain ⟨hDJjp_m, hDJjp_i, hDJjp_b⟩ := hcs_helper hK_DJ2_nn zero_le_one (hDJ_nn x.2.1 s)
      (fun _ ↦ zero_le_one) hDJj2 (memLp_const 1) hDJjb2 h1_int
    simp only [mul_one, Real.one_rpow] at hDSp_m hDSp_i hDSp_b hDJkp_m hDJkp_i hDJkp_b
    simp only [mul_one, Real.one_rpow] at hDJjp_m hDJjp_i hDJjp_b
    obtain ⟨hq1a_m, hq1a_i, hq1a_b⟩ := hcs_helper hK_DS2_nn hK_SJ2_nn (hDS_nn s) (hSJs_nn x.2.2 s)
      hDS2 hSJk2 hDSb2 hSJkb2
    obtain ⟨hq1b_m, hq1b_i, hq1b_b⟩ := hcs_helper hK_DS2_nn hK_SJ2_nn (hDS_nn s) (hSJs_nn x.2.1 s)
      hDS2 hSJj2 hDSb2 hSJjb2
    obtain ⟨hq1c_m, hq1c_i, hq1c_b⟩ := hcs_helper hK_DS2_nn hK_SH2_nn (hDS_nn s)
      (hSHs_nn x.2.1 x.2.2 s) hDS2 hSH2 hDSb2 hSHb2
    obtain ⟨hq2a_m, hq2a_i, hq2a_b⟩ := hcs_helper hK_DJ2_nn hK_SJhat2_nn (hDJ_nn x.2.2 s)
      (hSJhat_nn x.2.1 s) hDJk2 hSJhatj2 hDJkb2 hSJhatjb2
    obtain ⟨hq2b_m, hq2b_i, hq2b_b⟩ := hcs_helper hK_DJ2_nn hK_SJ2_nn (hDJ_nn x.2.1 s)
      (hSJs_nn x.2.2 s) hDJj2 hSJk2 hDJjb2 hSJkb2
    -- Quadratic J product `SJ_s k s * SJ_s j s` in L^{2p} from L^{4p}
    obtain ⟨hSJprod2, hSJprodb2⟩ := memLp_mul_of_memLp_two_mul_vec h2p0
      (by simpa only [h22p_eq] using hSJk4) (by simpa only [h22p_eq] using hSJj4)
    have hSJprod_le : ∫ ω, |SJ_s x.2.2 s ω * SJ_s x.2.1 s ω| ^ (2 * p) ∂P ≤ K_SJ4 := by
      rw [h22p_eq] at hSJprodb2
      refine hSJprodb2.trans ?_
      have m1 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hSJkb4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have m2 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hSJjb4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine (mul_le_mul m1 m2
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        (Real.rpow_nonneg hK_SJ4_nn _)).trans_eq ?_
      rw [← Real.rpow_add' hK_SJ4_nn (by norm_num : (1 : ℝ) / 2 + 1 / 2 ≠ 0)]; norm_num
    obtain ⟨hq2c_m, hq2c_i, hq2c_b⟩ := hcs_helper hK_DS2_nn hK_SJ4_nn (hDS_nn s)
      (fun ω ↦ mul_nonneg (hSJs_nn x.2.2 s ω) (hSJs_nn x.2.1 s ω)) hDS2 hSJprod2 hDSb2 hSJprod_le
    have hLag_i : Integrable (fun ω ↦ Lag_H x.2.1 x.2.2 s ω ^ p) P := by
      refine (integrable_rpow_of_memLp_abs_vec hp0 hLagp).congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [abs_of_nonneg (hLagH_nn x.2.1 x.2.2 s ω)]
    have hGlin_lp : MemLp (G_lin x s) (ENNReal.ofReal p) P :=
      ((hDSp_m.add hDJkp_m).add hDJjp_m).add hLagp
    have hGq1_lp : MemLp (G_q1 x s) (ENNReal.ofReal p) P := (hq1a_m.add hq1b_m).add hq1c_m
    have hGq2_lp : MemLp (G_q2 x s) (ENNReal.ofReal p) P := (hq2a_m.add hq2b_m).add hq2c_m
    have hGlin_i : Integrable (fun ω ↦ G_lin x s ω ^ p) P := by
      refine (integrable_rpow_of_memLp_abs_vec hp0 hGlin_lp).congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [abs_of_nonneg (hGlin_nn x s ω)]
    have hGq1_i : Integrable (fun ω ↦ G_q1 x s ω ^ p) P := by
      refine (integrable_rpow_of_memLp_abs_vec hp0 hGq1_lp).congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [abs_of_nonneg (hGq1_nn x s ω)]
    have hGq2_i : Integrable (fun ω ↦ G_q2 x s ω ^ p) P := by
      refine (integrable_rpow_of_memLp_abs_vec hp0 hGq2_lp).congr (.of_forall fun ω ↦ ?_)
      dsimp only; rw [abs_of_nonneg (hGq2_nn x s ω)]
    have hG_i : Integrable (fun ω ↦ G x s ω ^ p) P := by
      refine (integrable_rpow_of_memLp_abs_vec hp0 ((hGlin_lp.add hGq1_lp).add hGq2_lp)).congr
        (.of_forall fun ω ↦ ?_)
      dsimp only [Pi.add_apply]; rw [abs_of_nonneg (hG_nn x s ω)]
    have hlin_b : ∫ ω, G_lin x s ω ^ p ∂P ≤ c_lin * (h : ℝ) ^ (p / 2) := by
      calc ∫ ω, G_lin x s ω ^ p ∂P
          ≤ ∫ ω, (4 : ℝ) ^ (p - 1) *
              (D_S s ω ^ p + D_J x.2.2 s ω ^ p + D_J x.2.1 s ω ^ p +
                Lag_H x.2.1 x.2.2 s ω ^ p) ∂P :=
            integral_mono hGlin_i ((((hDSp_i.add hDJkp_i).add hDJjp_i).add hLag_i).const_mul _)
              fun ω ↦ rpow_add4_le (hDS_nn s ω) (hDJ_nn x.2.2 s ω) (hDJ_nn x.2.1 s ω)
                (hLagH_nn x.2.1 x.2.2 s ω) hp1
        _ = (4 : ℝ) ^ (p - 1) *
              (∫ ω, D_S s ω ^ p ∂P + ∫ ω, D_J x.2.2 s ω ^ p ∂P +
                ∫ ω, D_J x.2.1 s ω ^ p ∂P + ∫ ω, Lag_H x.2.1 x.2.2 s ω ^ p ∂P) := by
            rw [integral_const_mul, integral_add4_eq hDSp_i hDJkp_i hDJjp_i hLag_i]
        _ ≤ c_lin * (h : ℝ) ^ (p / 2) := by
            dsimp [c_lin]
            have hc4 : 0 ≤ (4 : ℝ) ^ (p - 1) := by positivity
            have hadd := add_le_add (add_le_add (add_le_add hDSp_b hDJkp_b) hDJjp_b) hLagbp
            linarith [mul_le_mul_of_nonneg_left hadd hc4]
    have hq1_b : ∫ ω, G_q1 x s ω ^ p ∂P ≤ c_quad1 * (h : ℝ) ^ (p / 2) := by
      calc ∫ ω, G_q1 x s ω ^ p ∂P
          ≤ ∫ ω, (3 : ℝ) ^ (p - 1) *
              ((D_S s ω * SJ_s x.2.2 s ω) ^ p + (D_S s ω * SJ_s x.2.1 s ω) ^ p +
                (D_S s ω * SH_s x.2.1 x.2.2 s ω) ^ p) ∂P :=
            integral_mono hGq1_i (((hq1a_i.add hq1b_i).add hq1c_i).const_mul _) fun ω ↦
              rpow_add3_le (mul_nonneg (hDS_nn s ω) (hSJs_nn x.2.2 s ω))
                (mul_nonneg (hDS_nn s ω) (hSJs_nn x.2.1 s ω))
                (mul_nonneg (hDS_nn s ω) (hSHs_nn x.2.1 x.2.2 s ω)) hp1
        _ = (3 : ℝ) ^ (p - 1) *
              (∫ ω, (D_S s ω * SJ_s x.2.2 s ω) ^ p ∂P +
                ∫ ω, (D_S s ω * SJ_s x.2.1 s ω) ^ p ∂P +
                ∫ ω, (D_S s ω * SH_s x.2.1 x.2.2 s ω) ^ p ∂P) := by
            rw [integral_const_mul, integral_add3_eq hq1a_i hq1b_i hq1c_i]
        _ ≤ c_quad1 * (h : ℝ) ^ (p / 2) := by
            dsimp [c_quad1]
            have hc3 : 0 ≤ (3 : ℝ) ^ (p - 1) := by positivity
            have hadd := add_le_add (add_le_add hq1a_b hq1b_b) hq1c_b
            linarith [mul_le_mul_of_nonneg_left hadd hc3]
    have hq2_b : ∫ ω, G_q2 x s ω ^ p ∂P ≤ c_quad2 * (h : ℝ) ^ (p / 2) := by
      calc ∫ ω, G_q2 x s ω ^ p ∂P
          ≤ ∫ ω, (3 : ℝ) ^ (p - 1) *
              ((D_J x.2.2 s ω * SJ_hat_fl x.2.1 s ω) ^ p +
                (D_J x.2.1 s ω * SJ_s x.2.2 s ω) ^ p +
                (D_S s ω * (SJ_s x.2.2 s ω * SJ_s x.2.1 s ω)) ^ p) ∂P :=
            integral_mono hGq2_i (((hq2a_i.add hq2b_i).add hq2c_i).const_mul _) fun ω ↦
              rpow_add3_le (mul_nonneg (hDJ_nn x.2.2 s ω) (hSJhat_nn x.2.1 s ω))
                (mul_nonneg (hDJ_nn x.2.1 s ω) (hSJs_nn x.2.2 s ω))
                (mul_nonneg (hDS_nn s ω)
                  (mul_nonneg (hSJs_nn x.2.2 s ω) (hSJs_nn x.2.1 s ω))) hp1
        _ = (3 : ℝ) ^ (p - 1) *
              (∫ ω, (D_J x.2.2 s ω * SJ_hat_fl x.2.1 s ω) ^ p ∂P +
                ∫ ω, (D_J x.2.1 s ω * SJ_s x.2.2 s ω) ^ p ∂P +
                ∫ ω, (D_S s ω * (SJ_s x.2.2 s ω * SJ_s x.2.1 s ω)) ^ p ∂P) := by
            rw [integral_const_mul, integral_add3_eq hq2a_i hq2b_i hq2c_i]
        _ ≤ c_quad2 * (h : ℝ) ^ (p / 2) := by
            dsimp [c_quad2]
            have hc3 : 0 ≤ (3 : ℝ) ^ (p - 1) := by positivity
            have hadd := add_le_add (add_le_add hq2a_b hq2b_b) hq2c_b
            linarith [mul_le_mul_of_nonneg_left hadd hc3]
    refine ⟨hG_i, ?_⟩
    calc ∫ ω, G x s ω ^ p ∂P
        ≤ ∫ ω, (3 : ℝ) ^ (p - 1) *
            (G_lin x s ω ^ p + G_q1 x s ω ^ p + G_q2 x s ω ^ p) ∂P :=
          integral_mono hG_i (((hGlin_i.add hGq1_i).add hGq2_i).const_mul _) fun ω ↦
            rpow_add3_le (hGlin_nn x s ω) (hGq1_nn x s ω) (hGq2_nn x s ω) hp1
      _ = (3 : ℝ) ^ (p - 1) *
            (∫ ω, G_lin x s ω ^ p ∂P + ∫ ω, G_q1 x s ω ^ p ∂P + ∫ ω, G_q2 x s ω ^ p ∂P) := by
          rw [integral_const_mul, integral_add3_eq hGlin_i hGq1_i hGq2_i]
      _ ≤ c_single * (h : ℝ) ^ (p / 2) := by
          dsimp [c_single]
          have hc3 : 0 ≤ (3 : ℝ) ^ (p - 1) := by positivity
          have hadd := add_le_add (add_le_add hlin_b hq1_b) hq2_b
          linarith [mul_le_mul_of_nonneg_left hadd hc3]
  have hG_slice_sum : ∀ s ∈ Set.Ioc 0 T,
      ∑ x : Fin d × Fin r × Fin r, ∫ ω, G x s ω ^ p ∂P ≤ c_G * (h : ℝ) ^ (p / 2) := by
    intro s hs
    calc ∑ x : Fin d × Fin r × Fin r, ∫ ω, G x s ω ^ p ∂P
        ≤ ∑ _ : Fin d × Fin r × Fin r, (c_single * (h : ℝ) ^ (p / 2)) :=
          Finset.sum_le_sum fun x _ ↦ (hG_slice x s hs).2
      _ = c_G * (h : ℝ) ^ (p / 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [c_G, N₃]; ring
  have hS_tri (s : ℝ≥0) (ω : Ω) :
      (∑ u : Fin d, |Shat (floorStep h s) ω u - S s ω u|) ≤ D_S s ω := by
    dsimp only [D_S]; refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [abs_sub_comm (S s ω u)]
    simpa using abs_add_le (Shat (floorStep h s) ω u - S (floorStep h s) ω u)
      (S (floorStep h s) ω u - S s ω u)
  have hJ_tri (j : Fin r) (s : ℝ≥0) (ω : Ω) :
      (∑ q : Fin d, |Jhat (floorStep h s) ω q j - J s ω q j|) ≤ D_J j s ω := by
    dsimp only [D_J]; refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [abs_sub_comm (J s ω q j)]
    simpa using abs_add_le (Jhat (floorStep h s) ω q j - J (floorStep h s) ω q j)
      (J (floorStep h s) ω q j - J s ω q j)
  have hG_mono (x : Fin d × Fin r × Fin r) (s : ℝ≥0) (ω : Ω) :
      ((∑ u : Fin d, |Shat (floorStep h s) ω u - S s ω u|) +
        (∑ q : Fin d, |Jhat (floorStep h s) ω q x.2.2 - J s ω q x.2.2|) +
        (∑ q : Fin d, |Jhat (floorStep h s) ω q x.2.1 - J s ω q x.2.1|) +
        (∑ q : Fin d, |H s ω q x.2.1 x.2.2 - H (floorStep h s) ω q x.2.1 x.2.2|) +
        (∑ u : Fin d, |Shat (floorStep h s) ω u - S s ω u|) *
          (∑ q : Fin d, |J s ω q x.2.2|) +
        (∑ u : Fin d, |Shat (floorStep h s) ω u - S s ω u|) *
          (∑ q : Fin d, |J s ω q x.2.1|) +
        (∑ u : Fin d, |Shat (floorStep h s) ω u - S s ω u|) *
          (∑ q : Fin d, |H s ω q x.2.1 x.2.2|) +
        (∑ p' : Fin d, |Jhat (floorStep h s) ω p' x.2.2 - J s ω p' x.2.2|) *
          (∑ q : Fin d, |Jhat (floorStep h s) ω q x.2.1|) +
        (∑ q : Fin d, |Jhat (floorStep h s) ω q x.2.1 - J s ω q x.2.1|) *
          (∑ p' : Fin d, |J s ω p' x.2.2|) +
        (∑ u : Fin d, |Shat (floorStep h s) ω u - S s ω u|) *
          ((∑ p' : Fin d, |J s ω p' x.2.2|) * (∑ q : Fin d, |J s ω q x.2.1|))) ≤ G x s ω := by
    have tS := hS_tri s ω
    have tJk := hJ_tri x.2.2 s ω
    have tJj := hJ_tri x.2.1 s ω
    have m1 := mul_le_mul_of_nonneg_right tS (hSJs_nn x.2.2 s ω)
    have m2 := mul_le_mul_of_nonneg_right tS (hSJs_nn x.2.1 s ω)
    have m3 := mul_le_mul_of_nonneg_right tS (hSHs_nn x.2.1 x.2.2 s ω)
    have m4 := mul_le_mul_of_nonneg_right tJk (hSJhat_nn x.2.1 s ω)
    have m5 := mul_le_mul_of_nonneg_right tJj (hSJs_nn x.2.2 s ω)
    have m6 := mul_le_mul_of_nonneg_right tS
      (mul_nonneg (hSJs_nn x.2.2 s ω) (hSJs_nn x.2.1 s ω))
    dsimp only [G, G_lin, G_q1, G_q2, SJ_s, SJ_hat_fl, SH_s, Lag_H] at m1 m2 m3 m4 m5 m6 ⊢
    linarith
  have hμ_b (x : Fin d × Fin r × Fin r) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |vectorSecondSensitivityDrift a' a'' da' dda θ
          (Shat (floorStep h s) ω) (Jhat (floorStep h s) ω) (Hhat (floorStep h s) ω)
          x.1 x.2.1 x.2.2 -
        vectorSecondSensitivityDrift a' a'' da' dda θ (S s ω) (J s ω) (H s ω)
          x.1 x.2.1 x.2.2| ≤
        L_a * G x s ω + L_a * ∑ z : Fin d × Fin r × Fin r,
          sSup ((fun u ↦ |Hhat u ω z.1 z.2.1 z.2.2 - H u ω z.1 z.2.1 z.2.2|) ''
            Set.Icc 0 s) := by
    filter_upwards [ae_all_iff.mpr fun z : Fin d × Fin r × Fin r ↦
      (hEH_proc z).ae_continuous] with ω hcEH s _
    have hd := abs_vectorSecondDrift_diff_le hLa ha'_bdd ha''_bdd hda'_bdd
      ha'_lip ha''_lip hda'_lip hdda_lip
      (Shat (floorStep h s) ω) (S s ω) (Jhat (floorStep h s) ω) (J s ω)
      (Hhat (floorStep h s) ω) (H s ω) (H (floorStep h s) ω) x.1 x.2.1 x.2.2
    have hH_fl : (∑ q : Fin d,
          |Hhat (floorStep h s) ω q x.2.1 x.2.2 - H (floorStep h s) ω q x.2.1 x.2.2|) ≤
        ∑ z : Fin d × Fin r × Fin r,
          sSup ((fun u ↦ |Hhat u ω z.1 z.2.1 z.2.2 - H u ω z.1 z.2.1 z.2.2|) ''
            Set.Icc 0 s) := by
      refine (Finset.sum_le_sum fun q _ ↦
        le_csSup (isCompact_Icc.image (hcEH (q, x.2.1, x.2.2)).abs).bddAbove
          ⟨floorStep h s, ⟨zero_le, floorStep_le h s⟩, rfl⟩).trans ?_
      exact sum_slice_triple_le_vec
        (f := fun z : Fin d × Fin r × Fin r ↦
          sSup ((fun u ↦ |Hhat u ω z.1 z.2.1 z.2.2 - H u ω z.1 z.2.1 z.2.2|) '' Set.Icc 0 s))
        (fun z ↦ sSup_abs_Icc_nonneg_vec zero_le (hcEH z)) x.2.1 x.2.2
    linarith [mul_le_mul_of_nonneg_left (hG_mono x s ω) hLa,
      mul_le_mul_of_nonneg_left hH_fl hLa]
  have hσ_b (x : Fin d × Fin r × Fin r) (l : Fin m) : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc 0 T,
      |vectorSecondSensitivityDiff b' b'' db' ddb θ
          (Shat (floorStep h s) ω) (Jhat (floorStep h s) ω) (Hhat (floorStep h s) ω)
          x.1 l x.2.1 x.2.2 -
        vectorSecondSensitivityDiff b' b'' db' ddb θ (S s ω) (J s ω) (H s ω)
          x.1 l x.2.1 x.2.2| ≤
        L_b * G x s ω + L_b * ∑ z : Fin d × Fin r × Fin r,
          sSup ((fun u ↦ |Hhat u ω z.1 z.2.1 z.2.2 - H u ω z.1 z.2.1 z.2.2|) ''
            Set.Icc 0 s) := by
    filter_upwards [ae_all_iff.mpr fun z : Fin d × Fin r × Fin r ↦
      (hEH_proc z).ae_continuous] with ω hcEH s _
    have hd := abs_vectorSecondDrift_diff_le
      (a' := fun θ' y i q ↦ b' θ' y i l q)
      (a'' := fun θ' y i p' q ↦ b'' θ' y i l p' q)
      (da' := fun θ' y i q j ↦ db' θ' y i l q j)
      (dda := fun θ' y i j k ↦ ddb θ' y i l j k)
      hLb (fun y i q ↦ hb'_bdd y i l q) (fun y i p' q ↦ hb''_bdd y i l p' q)
      (fun y i q j ↦ hdb'_bdd y i l q j)
      (fun x' y' i q ↦ hb'_lip x' y' i l q) (fun x' y' i p' q ↦ hb''_lip x' y' i l p' q)
      (fun x' y' i q j ↦ hdb'_lip x' y' i l q j) (fun x' y' i j k ↦ hddb_lip x' y' i l j k)
      (Shat (floorStep h s) ω) (S s ω) (Jhat (floorStep h s) ω) (J s ω)
      (Hhat (floorStep h s) ω) (H s ω) (H (floorStep h s) ω) x.1 x.2.1 x.2.2
    simp only [vectorSecondSensitivityDrift_apply, ← vectorSecondSensitivityDiff_apply] at hd
    have hH_fl : (∑ q : Fin d,
          |Hhat (floorStep h s) ω q x.2.1 x.2.2 - H (floorStep h s) ω q x.2.1 x.2.2|) ≤
        ∑ z : Fin d × Fin r × Fin r,
          sSup ((fun u ↦ |Hhat u ω z.1 z.2.1 z.2.2 - H u ω z.1 z.2.1 z.2.2|) ''
            Set.Icc 0 s) := by
      refine (Finset.sum_le_sum fun q _ ↦
        le_csSup (isCompact_Icc.image (hcEH (q, x.2.1, x.2.2)).abs).bddAbove
          ⟨floorStep h s, ⟨zero_le, floorStep_le h s⟩, rfl⟩).trans ?_
      exact sum_slice_triple_le_vec
        (f := fun z : Fin d × Fin r × Fin r ↦
          sSup ((fun u ↦ |Hhat u ω z.1 z.2.1 z.2.2 - H u ω z.1 z.2.1 z.2.2|) '' Set.Icc 0 s))
        (fun z ↦ sSup_abs_Icc_nonneg_vec zero_le (hcEH z)) x.2.1 x.2.2
    linarith [mul_le_mul_of_nonneg_left (hG_mono x s ω) hLb,
      mul_le_mul_of_nonneg_left hH_fl hLb]
  obtain ⟨hmem, hbound⟩ := localized_multiItoSystem_shared_error_bound hW hc hEH_proc
    (fun _ ↦ .of_forall fun _ ↦ sub_self _) T hp hLa hLb hG_nn hG_meas hc_G_nn
    (Real.rpow_nonneg hhr_nn _) (fun x s hs ↦ (hG_slice x s hs).1) hG_slice_sum hμ_b hσ_b
  exact ⟨fun i j k ↦ hmem (i, j, k), hbound⟩

end VectorSecondSensitivityConvergence

end Papers.arxiv_2411_15930

end
end
