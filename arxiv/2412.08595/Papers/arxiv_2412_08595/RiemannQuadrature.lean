module

/- Source paper attribution (adapted work):
   Adapted from: Jaesung R. Park, Jaewook J. Suh, Youngjoon Hong, and Ernest K. Ryu,
   "Numerical Analysis of HiPPO-LegS ODE for Deep State Space Models",
   arXiv:2412.08595 (v2, 2025-06-09), https://arxiv.org/abs/2412.08595v2.
   Copyright (c) 2025 Jaesung R. Park, Jaewook J. Suh, Youngjoon Hong, and Ernest K. Ryu,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.Probability.Renewal.DirectlyRiemannIntegrable
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Riemann Integrability, Weighted Quadrature, and Convergence Rates

This module establishes the Riemann-integrability closure, uniform right-endpoint Riemann-sum
convergence, weighted interpolation-quadrature limits, finite-degree polynomial uniformization,
and $O(1/n)$ bounded-variation and $O(1/n^2)$ $C^2$ quadrature error bounds underlying the
convergence theory for HiPPO-LegS discretizations.

## Main declarations

* `Papers.arxiv_2412_08595.isRiemannIntegrableOn_sq`,
  `Papers.arxiv_2412_08595.isRiemannIntegrableOn_mul`,
  `Papers.arxiv_2412_08595.isRiemannIntegrableOn_of_boundedVariationOn`,
  `Papers.arxiv_2412_08595.tendsto_uniform_right_riemann_sum`,
  `Papers.arxiv_2412_08595.tendsto_ave_right_riemann_sum_zero`
* `Papers.arxiv_2412_08595.tendsto_weighted_riemann_sum_of_continuousOn`,
  `Papers.arxiv_2412_08595.tendsto_weighted_riemann_sum`
* `Papers.arxiv_2412_08595.tendstoUniformlyOn_Icc_of_natDegree_le_of_tendsto`,
  `Papers.arxiv_2412_08595.tendsto_euclidean_quadrature_of_tendstoUniformlyOn`,
  `Papers.arxiv_2412_08595.not_tendsto_quadrature_of_unbounded_endpoint_weight`
* `Papers.arxiv_2412_08595.abs_ave_integral_sub_right_riemann_sum_le_variation`,
  `Papers.arxiv_2412_08595.isBigO_ave_integral_sub_right_riemann_sum_of_boundedVariationOn`,
  `Papers.arxiv_2412_08595.aveTrapezoidal`,
  `Papers.arxiv_2412_08595.aveTrapezoidal_def`,
  `Papers.arxiv_2412_08595.mul_aveTrapezoidal_eq_trapezoidal_integral`,
  `Papers.arxiv_2412_08595.isBigO_aveTrapezoidal_sub_ave_integral_of_boundedVariationOn`,
  `Papers.arxiv_2412_08595.isBigO_aveTrapezoidal_sub_ave_integral_of_contDiffOn_two`

## Source correspondence

Corresponds to `template.tex` (`arXiv:2412.08595v2`):

* Section 4.3:
  - Lemma `\label{lem:converge_condition}`:
    `Papers.arxiv_2412_08595.tendsto_weighted_riemann_sum_of_continuousOn`,
    `Papers.arxiv_2412_08595.tendsto_weighted_riemann_sum`.
  - Corollary `\label{cor:conv_to_quad}`:
    `Papers.arxiv_2412_08595.tendsto_euclidean_quadrature_of_tendstoUniformlyOn`,
    `Papers.arxiv_2412_08595.not_tendsto_quadrature_of_unbounded_endpoint_weight`.
  - Proof of `\label{thm:conv_riemann}` (finite-degree polynomial pointwise-to-uniform
    convergence on $[0, 1]$):
    `Papers.arxiv_2412_08595.tendstoUniformlyOn_Icc_of_natDegree_le_of_tendsto`.
* Section 5:
  - Unlabelled bounded-variation right-endpoint quadrature lemma:
    `Papers.arxiv_2412_08595.abs_ave_integral_sub_right_riemann_sum_le_variation`,
    `Papers.arxiv_2412_08595.isBigO_ave_integral_sub_right_riemann_sum_of_boundedVariationOn`.
  - Composite trapezoidal rule $T(n)$ and its $O(1/n)$ bounded-variation and $O(1/n^2)$ $C^2$
    error bounds: `Papers.arxiv_2412_08595.aveTrapezoidal`,
    `Papers.arxiv_2412_08595.mul_aveTrapezoidal_eq_trapezoidal_integral`,
    `Papers.arxiv_2412_08595.isBigO_aveTrapezoidal_sub_ave_integral_of_boundedVariationOn`,
    `Papers.arxiv_2412_08595.isBigO_aveTrapezoidal_sub_ave_integral_of_contDiffOn_two`.

## Formalization Notes

In `arXiv:2412.08595v2`, Section 4.3: the literal statement only
constrains the interior weights $(\alpha^{(n)}_l)_j = (F^{(n)}(l/n))_j$ for
$1 \le l \le n - 1$, omitting the uniform bound on the endpoint weights $\alpha^{(n)}_0$ and
$\alpha^{(n)}_n$ that is used in its proof. Without an endpoint bound, the quadrature sum can
diverge as $n \to \infty$
(`Papers.arxiv_2412_08595.not_tendsto_quadrature_of_unbounded_endpoint_weight`).
Imposing a uniform bound on the endpoint weights $\alpha^{(n)}_0$ and $\alpha^{(n)}_n$ yields the
intended convergence
(`Papers.arxiv_2412_08595.tendsto_euclidean_quadrature_of_tendstoUniformlyOn`).
-/

@[expose] public section

namespace Papers.arxiv_2412_08595

open Asymptotics BoxIntegral Filter Finset MeasureTheory Polynomial Set
open scoped NNReal ENNReal Topology

/-! ### 1. Riemann Integrability Closure and Uniform Right-Endpoint Riemann Sums -/

section RiemannClosure

/-- The square of a Riemann integrable function on `[a, b]` is Riemann integrable on `[a, b]`. -/
theorem isRiemannIntegrableOn_sq {f : ℝ → ℝ} {a b : ℝ}
    (hf : MeasureTheory.IsRiemannIntegrableOn f a b) :
    MeasureTheory.IsRiemannIntegrableOn (fun x ↦ (f x) ^ 2) a b := by
  by_cases hab : a < b
  · obtain ⟨C, hC0, hC⟩ := hf.exists_bound_Icc hab
    let clampSq : ℝ → ℝ := fun r ↦ (max (-C) (min C r)) ^ 2
    have hLip : LipschitzWith (⟨2 * C, by positivity⟩ : ℝ≥0) clampSq := by
      refine LipschitzWith.of_dist_le_mul fun r s ↦ ?_
      have hclamp_bd : ∀ t : ℝ, |max (-C) (min C t)| ≤ C := fun t ↦
        abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      have hclamp_lip : |max (-C) (min C r) - max (-C) (min C s)| ≤ |r - s| := by
        have h1 : LipschitzWith 1 (fun t : ℝ ↦ min C t) := by
          simpa using (LipschitzWith.const C).min LipschitzWith.id
        have h2 : LipschitzWith 1 (fun t : ℝ ↦ max (-C) (min C t)) := by
          simpa using (LipschitzWith.const (-C)).max h1
        simpa [Real.dist_eq] using h2.dist_le_mul r s
      rw [Real.dist_eq, Real.dist_eq]
      dsimp only [clampSq]
      have hsq : (max (-C) (min C r)) ^ 2 - (max (-C) (min C s)) ^ 2 =
          (max (-C) (min C r) + max (-C) (min C s)) *
            (max (-C) (min C r) - max (-C) (min C s)) := by ring
      rw [hsq, abs_mul]
      have hsum : |max (-C) (min C r) + max (-C) (min C s)| ≤ 2 * C :=
        (abs_add_le _ _).trans (by linarith [hclamp_bd r, hclamp_bd s])
      have hcalc :
          |max (-C) (min C r) + max (-C) (min C s)| *
              |max (-C) (min C r) - max (-C) (min C s)| ≤
            (2 * C) * |r - s| :=
        mul_le_mul hsum hclamp_lip (abs_nonneg _) (by positivity)
      exact hcalc
    exact (hLip.isRiemannIntegrableOn_comp hf).congr fun x hx ↦ by
      dsimp only [clampSq]
      have hfx := abs_le.mp (hC x hx)
      rw [min_eq_right hfx.2, max_eq_right hfx.1]
  · exact MeasureTheory.isRiemannIntegrableOn_of_le _ (not_lt.mp hab)

/-- The pointwise product of two Riemann integrable functions on `[a, b]` is Riemann integrable on
`[a, b]`. -/
theorem isRiemannIntegrableOn_mul {f g : ℝ → ℝ} {a b : ℝ}
    (hf : MeasureTheory.IsRiemannIntegrableOn f a b)
    (hg : MeasureTheory.IsRiemannIntegrableOn g a b) :
    MeasureTheory.IsRiemannIntegrableOn (fun x ↦ f x * g x) a b := by
  have hpol : MeasureTheory.IsRiemannIntegrableOn
      (fun x ↦ (1 / 4 : ℝ) * (((f x + g x) ^ 2) - ((f x - g x) ^ 2))) a b :=
    ((isRiemannIntegrableOn_sq (hf.add hg)).sub (isRiemannIntegrableOn_sq (hf.sub hg))).smul
      (1 / 4 : ℝ)
  exact hpol.congr fun x _ ↦ by ring

/-- Every function of bounded variation on `Set.Icc a b` is Riemann integrable on `[a, b]`. -/
theorem isRiemannIntegrableOn_of_boundedVariationOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : BoundedVariationOn f (Set.Icc a b)) :
    MeasureTheory.IsRiemannIntegrableOn f a b := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hf.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  exact (MeasureTheory.isRiemannIntegrableOn_of_monotoneOn hp).sub
    (MeasureTheory.isRiemannIntegrableOn_of_monotoneOn hq)

private noncomputable def uniformPanelBox (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n)
    (k : Fin n) : Box (Fin 1) where
  lower := fun _ ↦ a + (k : ℝ) * ((b - a) / (n : ℝ))
  upper := fun _ ↦ a + ((k : ℝ) + 1) * ((b - a) / (n : ℝ))
  lower_lt_upper := fun _ ↦ by
    have hstep : (0 : ℝ) < (b - a) / (n : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
    linarith

private lemma uniformPanelBox_injOn (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) :
    Function.Injective (uniformPanelBox a b hab n hn) := by
  intro j k hjk
  have hlow := congr_arg (fun B : Box (Fin 1) ↦ B.lower 0) hjk
  dsimp only [uniformPanelBox] at hlow
  have hstep : (b - a) / (n : ℝ) ≠ 0 := (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)).ne'
  have hcast : ((j : ℕ) : ℝ) = ((k : ℕ) : ℝ) := by
    nlinarith [mul_right_cancel₀ hstep (by linarith : (j : ℝ) * ((b - a) / (n : ℝ)) =
      (k : ℝ) * ((b - a) / (n : ℝ)))]
  exact Fin.ext (Nat.cast_injective hcast)

private lemma uniformPanelBox_le (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n) (k : Fin n) :
    uniformPanelBox a b hab n hn k ≤ TauCeti.BoxIntegral.intervalBox a b hab := by
  rw [Box.le_iff_bounds]
  have hstep : (0 : ℝ) ≤ (b - a) / (n : ℝ) :=
    div_nonneg (sub_nonneg.mpr hab.le) (Nat.cast_nonneg n)
  have hk1 : ((k : ℝ) + 1) ≤ (n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt k.isLt
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp only [TauCeti.BoxIntegral.intervalBox_lower, uniformPanelBox]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hstep)
  · simp only [TauCeti.BoxIntegral.intervalBox_upper, uniformPanelBox]
    have hmul : ((k : ℝ) + 1) * ((b - a) / (n : ℝ)) ≤ (n : ℝ) * ((b - a) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hk1 hstep
    have hnb : (n : ℝ) * ((b - a) / (n : ℝ)) = b - a := by field_simp
    linarith

private lemma uniformPanelBox_pairwiseDisjoint (a b : ℝ) (hab : a < b) (n : ℕ) (hn : 0 < n)
    [DecidableEq (Box (Fin 1))] :
    Set.Pairwise (Finset.univ.image (uniformPanelBox a b hab n hn) : Set (Box (Fin 1)))
      (fun B₁ B₂ ↦ Disjoint (B₁ : Set (Fin 1 → ℝ)) (B₂ : Set (Fin 1 → ℝ))) := by
  rintro B₁ hB₁ B₂ hB₂ hne
  rcases Finset.mem_coe.mp hB₁ |> Finset.mem_image.mp with ⟨j, _, rfl⟩
  rcases Finset.mem_coe.mp hB₂ |> Finset.mem_image.mp with ⟨k, _, rfl⟩
  have hjk : j ≠ k := fun h ↦ hne (congrArg _ h)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 := hx₁ 0
  have h2 := hx₂ 0
  simp only [uniformPanelBox, Set.mem_Ioc] at h1 h2
  have hstep : 0 < (b - a) / (n : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hle : ((j : ℕ) + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hmul : ((j : ℝ) + 1) * ((b - a) / (n : ℝ)) ≤ (k : ℝ) * ((b - a) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hle hstep.le
    linarith
  · have hle : ((k : ℕ) + 1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hmul : ((k : ℝ) + 1) * ((b - a) / (n : ℝ)) ≤ (j : ℝ) * ((b - a) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hle hstep.le
    linarith

private noncomputable def uniformRightTaggedPartition (a b : ℝ) (hab : a < b) (n : ℕ)
    (hn : 0 < n) : TaggedPrepartition (TauCeti.BoxIntegral.intervalBox a b hab) := by
  classical
  let boxes : Finset (Box (Fin 1)) := Finset.univ.image (uniformPanelBox a b hab n hn)
  have hle : ∀ J ∈ boxes, J ≤ TauCeti.BoxIntegral.intervalBox a b hab := by
    intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨k, _, rfl⟩
    exact uniformPanelBox_le a b hab n hn k
  exact
    { boxes := boxes
      le_of_mem' := hle
      pairwiseDisjoint := uniformPanelBox_pairwiseDisjoint a b hab n hn
      tag := fun J ↦ if J ∈ boxes then J.upper else (TauCeti.BoxIntegral.intervalBox a b hab).upper
      tag_mem_Icc := fun J ↦ by
        split_ifs with hJ
        · exact Box.le_iff_Icc.mp (hle J hJ) (Box.upper_mem_Icc J)
        · exact Box.upper_mem_Icc _ }

private lemma uniformRightTaggedPartition_isPartition (a b : ℝ) (hab : a < b) (n : ℕ)
    (hn : 0 < n) : (uniformRightTaggedPartition a b hab n hn).IsPartition := by
  classical
  intro x hx
  have hx0 : a < x 0 ∧ x 0 ≤ b := TauCeti.BoxIntegral.mem_intervalBox.mp hx
  have hstep : 0 < (b - a) / (n : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let kNat : ℕ := Nat.ceil ((x 0 - a) / ((b - a) / (n : ℝ))) - 1
  have hpos_ratio : 0 < (x 0 - a) / ((b - a) / (n : ℝ)) :=
    div_pos (sub_pos.mpr hx0.1) hstep
  have hceil_pos : 1 ≤ Nat.ceil ((x 0 - a) / ((b - a) / (n : ℝ))) :=
    Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpos_ratio)
  have hratio_le_n : (x 0 - a) / ((b - a) / (n : ℝ)) ≤ (n : ℝ) := by
    rw [div_le_iff₀ hstep]
    have hnb : (n : ℝ) * ((b - a) / (n : ℝ)) = b - a := by field_simp
    linarith [hx0.2]
  have hceil_le_n : Nat.ceil ((x 0 - a) / ((b - a) / (n : ℝ))) ≤ n :=
    Nat.ceil_le.mpr hratio_le_n
  have hk_lt : kNat < n := by omega
  let k : Fin n := ⟨kNat, hk_lt⟩
  refine ⟨uniformPanelBox a b hab n hn k, ?_, ?_⟩
  · change uniformPanelBox a b hab n hn k ∈
        Finset.univ.image (uniformPanelBox a b hab n hn)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  · intro i
    rw [Fin.eq_zero i]
    dsimp only [uniformPanelBox, k]
    have hk_add : (kNat : ℝ) + 1 = (Nat.ceil ((x 0 - a) / ((b - a) / (n : ℝ))) : ℝ) := by
      have hk1 : kNat + 1 = Nat.ceil ((x 0 - a) / ((b - a) / (n : ℝ))) := by omega
      exact_mod_cast hk1
    have hlt_ceil : (kNat : ℝ) < (x 0 - a) / ((b - a) / (n : ℝ)) := by
      have hk_nat_lt : kNat < Nat.ceil ((x 0 - a) / ((b - a) / (n : ℝ))) := by omega
      exact (Nat.lt_ceil).mp hk_nat_lt
    have hle_ceil : (x 0 - a) / ((b - a) / (n : ℝ)) ≤ (kNat : ℝ) + 1 := by
      rw [hk_add]
      exact Nat.le_ceil _
    refine ⟨?_, ?_⟩
    · have hmul := (lt_div_iff₀ hstep).mp hlt_ceil
      linarith
    · have hmul := (div_le_iff₀ hstep).mp hle_ceil
      linarith

private lemma uniformRightTaggedPartition_memBaseSet (a b : ℝ) (hab : a < b) (n : ℕ)
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    {r₀ : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ)} (hr₀ : ∀ x, (r₀ x : ℝ) = δ)
    (hmesh : (b - a) / (n : ℝ) ≤ δ) :
    IntegrationParams.Riemann.MemBaseSet (TauCeti.BoxIntegral.intervalBox a b hab) 0 r₀
      (uniformRightTaggedPartition a b hab n hn) := by
  classical
  refine ⟨fun J hJ z hz ↦ ?_, fun _ J hJ ↦ ?_, fun h ↦ Bool.noConfusion h,
    fun h ↦ Bool.noConfusion h⟩
  · have hmem : J ∈ (uniformRightTaggedPartition a b hab n hn).boxes := hJ
    have htag_eq : (uniformRightTaggedPartition a b hab n hn).tag J = J.upper := by
      change (if J ∈ Finset.univ.image (uniformPanelBox a b hab n hn) then J.upper else _) = _
      exact ite_eq_left hmem
    rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
    rw [htag_eq, Metric.mem_closedBall, hr₀, dist_pi_le_iff hδ.le]
    intro i
    rw [Fin.eq_zero i, Real.dist_eq]
    have hz0 := hz.1 0
    have hz1 := hz.2 0
    dsimp only [uniformPanelBox] at hz0 hz1 ⊢
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith
    · linarith
  · have hmem : J ∈ (uniformRightTaggedPartition a b hab n hn).boxes := hJ
    have htag_eq : (uniformRightTaggedPartition a b hab n hn).tag J = J.upper := by
      change (if J ∈ Finset.univ.image (uniformPanelBox a b hab n hn) then J.upper else _) = _
      exact ite_eq_left hmem
    rw [htag_eq]
    exact Box.upper_mem_Icc J

private lemma integralSum_uniformRightTaggedPartition (f : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (n : ℕ) (hn : 0 < n) :
    integralSum (fun x : Fin 1 → ℝ ↦ f (x 0)) BoxAdditiveMap.volume
        (uniformRightTaggedPartition a b hab n hn) =
      ((b - a) / (n : ℝ)) *
        ∑ l ∈ Finset.Icc 1 n, f (a + (l : ℝ) * ((b - a) / (n : ℝ))) := by
  classical
  have hVol : ∀ k : Fin n,
      (volume : Measure (Fin 1 → ℝ)).real
          ((uniformPanelBox a b hab n hn k : Box (Fin 1)) : Set (Fin 1 → ℝ)) =
        (b - a) / (n : ℝ) := by
    intro k
    rw [measureReal_def, Box.volume_apply', Fin.prod_univ_one]
    dsimp only [uniformPanelBox]
    have hdiff : a + ((k : ℝ) + 1) * ((b - a) / (n : ℝ)) -
        (a + (k : ℝ) * ((b - a) / (n : ℝ))) = (b - a) / (n : ℝ) := by ring
    rw [hdiff]
  have hboxes : (uniformRightTaggedPartition a b hab n hn).boxes =
      Finset.univ.image (uniformPanelBox a b hab n hn) := rfl
  have hinj := (uniformPanelBox_injOn a b hab n hn).injOn (s := Set.univ)
  have hsum_fin :
      integralSum (fun x : Fin 1 → ℝ ↦ f (x 0)) BoxAdditiveMap.volume
          (uniformRightTaggedPartition a b hab n hn) =
        ∑ k : Fin n,
          ((b - a) / (n : ℝ)) * f (a + ((k : ℝ) + 1) * ((b - a) / (n : ℝ))) := by
    rw [integralSum, hboxes, Finset.sum_image (fun x _ y _ h ↦ hinj trivial trivial h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmem : uniformPanelBox a b hab n hn k ∈
        (uniformRightTaggedPartition a b hab n hn).boxes :=
      Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have htag_eq : (uniformRightTaggedPartition a b hab n hn).tag
        (uniformPanelBox a b hab n hn k) = (uniformPanelBox a b hab n hn k).upper := by
      change (if uniformPanelBox a b hab n hn k ∈
          Finset.univ.image (uniformPanelBox a b hab n hn) then
          (uniformPanelBox a b hab n hn k).upper else _) = _
      exact ite_eq_left hmem
    simp only [BoxAdditiveMap.volume, BoxAdditiveMap.toSMul_apply, Measure.toBoxAdditive_apply,
      smul_eq_mul]
    rw [hVol k, htag_eq]
    rfl
  rw [hsum_fin, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k ↦ f (a + ((k : ℝ) + 1) * ((b - a) / (n : ℝ))))]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le k), Nat.succ_le_of_lt
      (Finset.mem_range.mp hk)⟩
  · intro k₁ _ k₂ _ h
    exact Nat.succ.inj h
  · intro l hl
    rcases Finset.mem_Icc.mp hl with ⟨hl1, hln⟩
    exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _
    push_cast
    rfl

/-- Uniform right-endpoint Riemann sums of a Riemann integrable function `f` on `[a, b]` (`a < b`)
converge to `∫ s in a..b, f s` as the mesh count `n → ∞`. -/
theorem tendsto_uniform_right_riemann_sum {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : MeasureTheory.IsRiemannIntegrableOn f a b) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((b - a) / (n : ℝ)) * ∑ l ∈ Finset.Icc 1 n, f (a + (l : ℝ) * ((b - a) / (n : ℝ))))
      Filter.atTop (nhds (∫ s in a..b, f s)) := by
  have hInt := (hf hab).hasIntegral
  rw [hf.boxIntegral_eq_intervalIntegral hab] at hInt
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr_cond, hr⟩ := BoxIntegral.hasIntegral_iff.mp hInt (ε / 2) (half_pos hε)
  set δ : ℝ := (r 0 0 : ℝ)
  have hδ : 0 < δ := (r 0 0).2
  have hr₀_eq (x : Fin 1 → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hN_le : (b - a) / δ < (n : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr (le_trans (le_max_left N 1) hn))
  have hmesh : (b - a) / (n : ℝ) ≤ δ := by
    rw [div_le_iff₀ hn_real]
    rw [div_lt_iff₀ hδ] at hN_le
    linarith
  have hbase := uniformRightTaggedPartition_memBaseSet a b hab n hn_pos hδ hr₀_eq hmesh
  have hpart := uniformRightTaggedPartition_isPartition a b hab n hn_pos
  have hdist := hr 0 (uniformRightTaggedPartition a b hab n hn_pos) hbase hpart
  rw [integralSum_uniformRightTaggedPartition f a b hab n hn_pos] at hdist
  exact lt_of_le_of_lt hdist (half_lt_self hε)

/-- Normalized uniform right-endpoint Riemann averages on `[0, t]` (`t > 0`) converge to
`(1 / t) * ∫ s in (0 : ℝ)..t, f s` for any Riemann integrable `f`. -/
theorem tendsto_ave_right_riemann_sum_zero {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : MeasureTheory.IsRiemannIntegrableOn f 0 t) :
    Filter.Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ l ∈ Finset.Icc 1 n, f ((l : ℝ) * (t / (n : ℝ))))
      Filter.atTop (nhds ((1 / t) * ∫ s in (0 : ℝ)..t, f s)) := by
  have hraw := (tendsto_uniform_right_riemann_sum ht hf).const_mul (1 / t)
  refine hraw.congr fun n ↦ ?_
  have hterm :
      ∑ l ∈ Finset.Icc 1 n, f (0 + (l : ℝ) * ((t - 0) / (n : ℝ))) =
        ∑ l ∈ Finset.Icc 1 n, f ((l : ℝ) * (t / (n : ℝ))) := by
    simp only [zero_add, sub_zero]
  rw [hterm]
  have htne : t ≠ 0 := ht.ne'
  simp only [sub_zero]
  field_simp

end RiemannClosure

/-! ### 2. Weighted Riemann Sums with Uniformly Convergent Coefficients -/

section WeightedRiemannSum

/-- Weighted right-endpoint Riemann averages `(1 / n) ∑_{l=1}^n GSeq n (l / n) * f (l * (t / n))`
converge to `(1 / t) * ∫ s in 0..t, G (s / t) * f s` when `G` is continuous on `[0, 1]` and
`GSeq` converges uniformly to `G` on `[0, 1]`. -/
theorem tendsto_weighted_riemann_sum_of_continuousOn {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : MeasureTheory.IsRiemannIntegrableOn f 0 t) {GSeq : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hG : ContinuousOn G (Set.Icc 0 1))
    (hunif : TendstoUniformlyOn GSeq G Filter.atTop (Set.Icc 0 1)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (1 / (n : ℝ)) *
          ∑ l ∈ Finset.Icc 1 n, GSeq n ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ))))
      Filter.atTop (nhds ((1 / t) * ∫ s in (0 : ℝ)..t, G (s / t) * f s)) := by
  have hG_scaled : ContinuousOn (fun s ↦ G (s / t)) (Set.Icc 0 t) := by
    refine hG.comp (continuousOn_id.div_const t) fun s hs ↦ ?_
    exact ⟨div_nonneg hs.1 ht.le, (div_le_one ht).mpr hs.2⟩
  have hGf_riem : MeasureTheory.IsRiemannIntegrableOn (fun s ↦ G (s / t) * f s) 0 t :=
    isRiemannIntegrableOn_mul (MeasureTheory.isRiemannIntegrableOn_of_continuousOn hG_scaled) hf
  have hlim := tendsto_ave_right_riemann_sum_zero ht hGf_riem
  obtain ⟨M, hM0, hM⟩ := hf.exists_bound_Icc ht
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hlim (ε / 2) (half_pos hε)
  have hunif_dist := Metric.tendstoUniformlyOn_iff.mp hunif
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hunif_dist (ε / (2 * (M + 1))) (by positivity))
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ 1) hn)
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h1 :
      dist ((1 / (n : ℝ)) *
          ∑ l ∈ Finset.Icc 1 n, G (((l : ℝ) * (t / (n : ℝ))) / t) * f ((l : ℝ) * (t / (n : ℝ))))
        ((1 / t) * ∫ s in (0 : ℝ)..t, G (s / t) * f s) < ε / 2 := hN₁ n hn₁
  have hG_eq :
      ∑ l ∈ Finset.Icc 1 n, G (((l : ℝ) * (t / (n : ℝ))) / t) * f ((l : ℝ) * (t / (n : ℝ))) =
        ∑ l ∈ Finset.Icc 1 n, G ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ))) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have htne : t ≠ 0 := ht.ne'
    rw [show ((l : ℝ) * (t / (n : ℝ))) / t = (l : ℝ) / (n : ℝ) by field_simp]
  rw [hG_eq] at h1
  have h2 :
      dist
        ((1 / (n : ℝ)) *
          ∑ l ∈ Finset.Icc 1 n, GSeq n ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ))))
        ((1 / (n : ℝ)) *
          ∑ l ∈ Finset.Icc 1 n, G ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ)))) < ε / 2 := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity),
      ← Finset.sum_sub_distrib]
    have hterm_le : ∀ l ∈ Finset.Icc 1 n,
        |GSeq n ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ))) -
            G ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ)))| ≤
          (ε / (2 * (M + 1))) * M := by
      intro l hl
      rcases Finset.mem_Icc.mp hl with ⟨hl1, hln⟩
      have hl_mem_unit : (l : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hn_real.le,
          (div_le_one hn_real).mpr (Nat.cast_le.mpr hln)⟩
      have hl_mem_t : (l : ℝ) * (t / (n : ℝ)) ∈ Set.Icc (0 : ℝ) t := by
        refine ⟨mul_nonneg (Nat.cast_nonneg _) (div_nonneg ht.le hn_real.le), ?_⟩
        rw [mul_div_assoc', div_le_iff₀ hn_real, mul_comm t (n : ℝ)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hln) ht.le
      have hG_close : |GSeq n ((l : ℝ) / (n : ℝ)) - G ((l : ℝ) / (n : ℝ))| <
          ε / (2 * (M + 1)) := by
        rw [← Real.dist_eq, dist_comm]
        exact hN₂ n hn₂ ((l : ℝ) / (n : ℝ)) hl_mem_unit
      rw [← sub_mul, abs_mul]
      exact mul_le_mul hG_close.le (hM _ hl_mem_t) (abs_nonneg _) (by positivity)
    have hsum_le :
        |(∑ l ∈ Finset.Icc 1 n,
            (GSeq n ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ))) -
              G ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ)))))| ≤
          (n : ℝ) * ((ε / (2 * (M + 1))) * M) := by
      calc
        |∑ l ∈ Finset.Icc 1 n,
            (GSeq n ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ))) -
              G ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ))))|
          ≤ ∑ l ∈ Finset.Icc 1 n,
              |GSeq n ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ))) -
                G ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l ∈ Finset.Icc 1 n, ((ε / (2 * (M + 1))) * M) := Finset.sum_le_sum hterm_le
        _ = (n : ℝ) * ((ε / (2 * (M + 1))) * M) := by
            simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    calc
      (1 / (n : ℝ)) * |∑ l ∈ Finset.Icc 1 n,
          (GSeq n ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ))) -
            G ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ))))|
        ≤ (1 / (n : ℝ)) * ((n : ℝ) * ((ε / (2 * (M + 1))) * M)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (ε / 2) * (M / (M + 1)) := by field_simp
      _ < (ε / 2) * 1 := by
          gcongr
          rw [div_lt_one (by linarith)]
          linarith
      _ = ε / 2 := mul_one _
  linarith [dist_triangle
    ((1 / (n : ℝ)) *
      ∑ l ∈ Finset.Icc 1 n, GSeq n ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ))))
    ((1 / (n : ℝ)) *
      ∑ l ∈ Finset.Icc 1 n, G ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ))))
    ((1 / t) * ∫ s in (0 : ℝ)..t, G (s / t) * f s)]

/-- Weighted right-endpoint Riemann averages `(1 / n) ∑_{l=1}^n GSeq n (l / n) * f (l * (t / n))`
converge to `(1 / t) * ∫ s in 0..t, G (s / t) * f s` when each `GSeq n` is continuous on `[0, 1]`
and `GSeq` converges uniformly to `G` on `[0, 1]`. -/
theorem tendsto_weighted_riemann_sum {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf : MeasureTheory.IsRiemannIntegrableOn f 0 t) {GSeq : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (hGSeq : ∀ n, ContinuousOn (GSeq n) (Set.Icc 0 1))
    (hunif : TendstoUniformlyOn GSeq G Filter.atTop (Set.Icc 0 1)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (1 / (n : ℝ)) *
          ∑ l ∈ Finset.Icc 1 n, GSeq n ((l : ℝ) / (n : ℝ)) * f ((l : ℝ) * (t / (n : ℝ))))
      Filter.atTop (nhds ((1 / t) * ∫ s in (0 : ℝ)..t, G (s / t) * f s)) :=
  tendsto_weighted_riemann_sum_of_continuousOn ht hf
    (hunif.continuousOn (Filter.Eventually.of_forall hGSeq).frequently) hunif

end WeightedRiemannSum

/-! ### 3. Polynomial Uniform Convergence, Quadrature Reduction, and Endpoint Counterexample -/

section PolynomialQuadrature

/-- A sequence of real polynomials of uniformly bounded degree `≤ d` that converges pointwise on
`Set.Icc (0 : ℝ) 1` to `G` must converge uniformly on `Set.Icc (0 : ℝ) 1` to a polynomial `Q` of
degree `≤ d` agreeing with `G` on `Set.Icc (0 : ℝ) 1`. -/
theorem tendstoUniformlyOn_Icc_of_natDegree_le_of_tendsto {d : ℕ} {P : ℕ → Polynomial ℝ}
    {G : ℝ → ℝ} (hdeg : ∀ n, (P n).natDegree ≤ d)
    (hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun n ↦ (P n).eval x) Filter.atTop (nhds (G x))) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ d ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, G x = Q.eval x) ∧
      TendstoUniformlyOn (fun n x ↦ (P n).eval x) G Filter.atTop (Set.Icc (0 : ℝ) 1) := by
  let x : Fin (d + 1) → ℝ := fun m ↦ (m : ℝ) / ((d : ℝ) + 1)
  have hx_mem : ∀ m : Fin (d + 1), x m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
    rw [div_le_one (by positivity)]
    have hm : (m : ℕ) ≤ d := Nat.le_of_lt_succ m.isLt
    exact_mod_cast Nat.le_succ_of_le hm
  have hx_inj : Function.Injective x := by
    intro i j hij
    have hden : (d : ℝ) + 1 ≠ 0 := by positivity
    have hij' : (i : ℝ) = (j : ℝ) := by
      dsimp only [x] at hij
      exact (div_left_inj₀ hden).mp hij
    exact Fin.ext (Nat.cast_injective hij')
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.vandermonde x
  have hV_unit : IsUnit V.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hx_inj)
  have hmulVec_eq : ∀ n : ℕ,
      V.mulVec (fun k : Fin (d + 1) ↦ (P n).coeff (k : ℕ)) =
        fun m : Fin (d + 1) ↦ (P n).eval (x m) := by
    intro n
    ext m
    simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, Polynomial.eval_eq_sum_range]
    have hsum_range :
        ∑ k ∈ Finset.range (d + 1), (P n).coeff k * (x m) ^ k =
          ∑ k ∈ Finset.range ((P n).natDegree + 1), (P n).coeff k * (x m) ^ k := by
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hdeg n))) ?_).symm
      intro k _ hnot
      rw [Finset.mem_range] at hnot
      have hcoeff0 : (P n).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_of_not_ge fun hle ↦ hnot (Nat.lt_succ_of_le hle))
      rw [hcoeff0, zero_mul]
    rw [← hsum_range]
    have hsum_fin :
        ∑ k ∈ Finset.range (d + 1), (P n).coeff k * (x m) ^ k =
          ∑ i : Fin (d + 1), (x m) ^ (i : ℕ) * (P n).coeff (i : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    exact hsum_fin.symm
  have hcoeff_eq : ∀ n (k : Fin (d + 1)),
      (P n).coeff (k : ℕ) = ∑ m : Fin (d + 1), V⁻¹ k m * (P n).eval (x m) := by
    intro n k
    have hinv : V⁻¹.mulVec (fun m ↦ (P n).eval (x m)) =
        fun j : Fin (d + 1) ↦ (P n).coeff (j : ℕ) := by
      rw [← hmulVec_eq n, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hV_unit,
        Matrix.one_mulVec]
    have hk := congr_fun hinv k
    simp only [Matrix.mulVec, dotProduct] at hk
    exact hk.symm
  let qCoeff : Fin (d + 1) → ℝ := fun k ↦ ∑ m : Fin (d + 1), V⁻¹ k m * G (x m)
  have hcoeff_tendsto : ∀ k : Fin (d + 1),
      Filter.Tendsto (fun n ↦ (P n).coeff (k : ℕ)) Filter.atTop (nhds (qCoeff k)) := by
    intro k
    have hsum_t :
        Filter.Tendsto (fun n ↦ ∑ m : Fin (d + 1), V⁻¹ k m * (P n).eval (x m))
          Filter.atTop (nhds (∑ m : Fin (d + 1), V⁻¹ k m * G (x m))) :=
      tendsto_finsetSum _ fun m _ ↦
        tendsto_const_nhds.mul (hpt (x m) (hx_mem m))
    exact hsum_t.congr fun n ↦ (hcoeff_eq n k).symm
  let Q : Polynomial ℝ := ∑ k : Fin (d + 1), Polynomial.C (qCoeff k) * Polynomial.X ^ (k : ℕ)
  have hQ_deg : Q.natDegree ≤ d := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun k _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt)
  have hQ_coeff : ∀ k : Fin (d + 1), Q.coeff (k : ℕ) = qCoeff k := by
    intro k
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single k (fun j _ hne ↦ ite_eq_right (fun hval ↦ hne (Fin.ext hval.symm)))
      (fun h ↦ absurd (Finset.mem_univ k) h), ite_eq_left rfl]
  have h_unif_Q :
      TendstoUniformlyOn (fun n y ↦ (P n).eval y) (fun y ↦ Q.eval y)
        Filter.atTop (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hev : ∀ k : Fin (d + 1),
        ∀ᶠ n in Filter.atTop, |(P n).coeff (k : ℕ) - Q.coeff (k : ℕ)| < ε / ((d : ℝ) + 1) := by
      intro k
      have hk := Metric.tendsto_atTop.mp (hcoeff_tendsto k) (ε / ((d : ℝ) + 1)) (by positivity)
      rw [Filter.eventually_atTop]
      obtain ⟨N, hN⟩ := hk
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [hQ_coeff k, ← Real.dist_eq]
      exact hN n hn
    have hev_all : ∀ᶠ n in Filter.atTop,
        ∀ k : Fin (d + 1), |(P n).coeff (k : ℕ) - Q.coeff (k : ℕ)| < ε / ((d : ℝ) + 1) :=
      Filter.eventually_all.mpr hev
    refine hev_all.mono fun n hn y hy ↦ ?_
    rw [Real.dist_eq, abs_sub_comm]
    have hP_eval : (P n).eval y = ∑ k : Fin (d + 1), (P n).coeff (k : ℕ) * y ^ (k : ℕ) := by
      rw [Polynomial.eval_eq_sum_range, Fin.sum_univ_eq_sum_range (fun k ↦ (P n).coeff k * y ^ k)]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (hdeg n))) ?_
      intro k _ hnot
      rw [Finset.mem_range] at hnot
      have hc0 := Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_of_not_ge fun hle ↦ hnot (Nat.lt_succ_of_le hle))
      rw [hc0, zero_mul]
    have hQ_eval : Q.eval y = ∑ k : Fin (d + 1), Q.coeff (k : ℕ) * y ^ (k : ℕ) := by
      rw [Polynomial.eval_eq_sum_range, Fin.sum_univ_eq_sum_range (fun k ↦ Q.coeff k * y ^ k)]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hQ_deg)) ?_
      intro k _ hnot
      rw [Finset.mem_range] at hnot
      have hc0 := Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_of_not_ge fun hle ↦ hnot (Nat.lt_succ_of_le hle))
      rw [hc0, zero_mul]
    rw [hP_eval, hQ_eval, ← Finset.sum_sub_distrib]
    have hy_abs : ∀ k : Fin (d + 1), |y ^ (k : ℕ)| ≤ 1 := fun k ↦ by
      rw [abs_pow, abs_of_nonneg hy.1]
      exact pow_le_one₀ hy.1 hy.2
    calc
      |∑ k : Fin (d + 1), ((P n).coeff (k : ℕ) * y ^ (k : ℕ) - Q.coeff (k : ℕ) * y ^ (k : ℕ))|
        ≤ ∑ k : Fin (d + 1),
            |(P n).coeff (k : ℕ) * y ^ (k : ℕ) - Q.coeff (k : ℕ) * y ^ (k : ℕ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _k : Fin (d + 1), (ε / ((d : ℝ) + 1)) := by
          refine Finset.sum_lt_sum ?_ ⟨0, Finset.mem_univ _, ?_⟩
          · intro k _
            rw [← sub_mul, abs_mul]
            exact ((mul_le_mul_of_nonneg_right (hn k).le (abs_nonneg _)).trans
              (mul_le_of_le_one_right (by positivity) (hy_abs k)))
          · rw [← sub_mul, abs_mul]
            exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (hy_abs 0)) (hn 0)
      _ = ε := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          have hden : (d : ℝ) + 1 ≠ 0 := by positivity
          field_simp
  have hG_eq : ∀ y ∈ Set.Icc (0 : ℝ) 1, G y = Q.eval y := fun y hy ↦
    tendsto_nhds_unique (hpt y hy) (h_unif_Q.tendsto_at hy)
  exact ⟨Q, hQ_deg, hG_eq, h_unif_Q.congr_right fun y hy ↦ (hG_eq y hy).symm⟩

/-- Vector quadrature convergence in `EuclideanSpace ℝ (Fin N)`: if `f` is Riemann integrable on
`[0, T]` (`T > 0`), the interior weights `(alpha n l) j` for `1 ≤ l ≤ n - 1` match
`FSeq n (l / n) j` with `FSeq · · j → G j` uniformly on `[0, 1]` and `G j` continuous on `[0, 1]`,
and the endpoint weights `alpha n 0 j` and `alpha n n j` are uniformly bounded for each `j`, then
the quadrature vectors `cSeq n` converge in `EuclideanSpace ℝ (Fin N)` to the weighted
integrals. -/
theorem tendsto_euclidean_quadrature_of_tendstoUniformlyOn {N : ℕ} {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : MeasureTheory.IsRiemannIntegrableOn f 0 T)
    {alpha : ℕ → ℕ → Fin N → ℝ} {cSeq : ℕ → EuclideanSpace ℝ (Fin N)}
    (hcSeq : ∀ n ≥ 1, ∀ j : Fin N,
      cSeq n j = (1 / (n : ℝ)) * ∑ l ∈ Finset.range (n + 1),
        alpha n l j * f ((l : ℝ) * (T / (n : ℝ))))
    {FSeq : ℕ → ℝ → Fin N → ℝ} {G : Fin N → ℝ → ℝ}
    (hF_interp : ∀ n : ℕ, 2 ≤ n → ∀ l ∈ Finset.Icc 1 (n - 1), ∀ j : Fin N,
      FSeq n ((l : ℝ) / (n : ℝ)) j = alpha n l j)
    (hG_cont : ∀ j : Fin N, ContinuousOn (G j) (Set.Icc 0 1))
    (hF_unif : ∀ j : Fin N,
      TendstoUniformlyOn (fun n x ↦ FSeq n x j) (G j) Filter.atTop (Set.Icc 0 1))
    (h_end_bd : ∀ j : Fin N, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |alpha n 0 j| ≤ C ∧ |alpha n n j| ≤ C) :
    Filter.Tendsto cSeq Filter.atTop
      (nhds (WithLp.toLp 2 fun j : Fin N ↦ (1 / T) * ∫ s in (0 : ℝ)..T, G j (s / T) * f s)) := by
  let target : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun j : Fin N ↦ (1 / T) * ∫ s in (0 : ℝ)..T, G j (s / T) * f s
  have hcoord : ∀ j : Fin N, Filter.Tendsto (fun n ↦ cSeq n j) Filter.atTop (nhds (target j)) := by
    intro j
    have hmain := tendsto_weighted_riemann_sum_of_continuousOn hT hf (hG_cont j) (hF_unif j)
    obtain ⟨C, hC⟩ := h_end_bd j
    obtain ⟨M, hM0, hM⟩ := hf.exists_bound_Icc hT
    have hG1_bd : ∃ MG : ℝ, ∀ᶠ n in Filter.atTop, |FSeq n 1 j| ≤ MG := by
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
        ((Metric.tendstoUniformlyOn_iff.mp (hF_unif j)) 1 zero_lt_one)
      refine ⟨|G j 1| + 1, Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩⟩
      have hdist : dist (G j 1) (FSeq n 1 j) < 1 :=
        hN₀ n hn 1 ⟨zero_le_one, le_rfl⟩
      rw [Real.dist_eq, abs_sub_comm] at hdist
      linarith [abs_sub_abs_le_abs_sub (FSeq n 1 j) (G j 1)]
    obtain ⟨MG, hMG⟩ := hG1_bd
    have hrem : Filter.Tendsto
        (fun n : ℕ ↦ (1 / (n : ℝ)) *
          (alpha n 0 j * f 0 + alpha n n j * f T - FSeq n 1 j * f T))
        Filter.atTop (nhds 0) := by
      have hbound_ev : ∀ᶠ n : ℕ in Filter.atTop,
          |(1 / (n : ℝ)) *
              (alpha n 0 j * f 0 + alpha n n j * f T - FSeq n 1 j * f T)| ≤
            ((2 * max C 0 + max MG 0) * M) / (n : ℝ) := by
        filter_upwards [hMG, Filter.eventually_ge_atTop 1] with n hnMG hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        rw [abs_mul, abs_of_nonneg (by positivity), one_div, inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        have hf0 : |f 0| ≤ M := hM 0 ⟨le_rfl, hT.le⟩
        have hfT : |f T| ≤ M := hM T ⟨hT.le, le_rfl⟩
        have ha0 : |alpha n 0 j| ≤ max C 0 := (hC n hn1).1.trans (le_max_left _ _)
        have han : |alpha n n j| ≤ max C 0 := (hC n hn1).2.trans (le_max_left _ _)
        have hMG' : |FSeq n 1 j| ≤ max MG 0 := hnMG.trans (le_max_left _ _)
        have h1 : |alpha n 0 j * f 0| ≤ max C 0 * M := by
          rw [abs_mul]; exact mul_le_mul ha0 hf0 (abs_nonneg _) (le_max_right _ _)
        have h2 : |alpha n n j * f T| ≤ max C 0 * M := by
          rw [abs_mul]; exact mul_le_mul han hfT (abs_nonneg _) (le_max_right _ _)
        have h3 : |FSeq n 1 j * f T| ≤ max MG 0 * M := by
          rw [abs_mul]; exact mul_le_mul hMG' hfT (abs_nonneg _) (le_max_right _ _)
        have htri : |alpha n 0 j * f 0 + alpha n n j * f T - FSeq n 1 j * f T| ≤
            |alpha n 0 j * f 0| + |alpha n n j * f T| + |FSeq n 1 j * f T| :=
          calc
            |alpha n 0 j * f 0 + alpha n n j * f T - FSeq n 1 j * f T|
              ≤ |alpha n 0 j * f 0 + alpha n n j * f T| + |FSeq n 1 j * f T| :=
                abs_sub _ _
            _ ≤ |alpha n 0 j * f 0| + |alpha n n j * f T| + |FSeq n 1 j * f T| :=
                add_le_add_left (abs_add_le _ _) _
        linarith
      have hzero_rhs :
          Filter.Tendsto (fun n : ℕ ↦ ((2 * max C 0 + max MG 0) * M) / (n : ℝ))
            Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (2 * max C 0 + max MG 0) * M)).div_atTop
          tendsto_natCast_atTop_atTop
      exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hbound_ev) hzero_rhs
    have hsum_ev : ∀ᶠ n : ℕ in Filter.atTop,
        cSeq n j =
          ((1 / (n : ℝ)) *
              ∑ l ∈ Finset.Icc 1 n, FSeq n ((l : ℝ) / (n : ℝ)) j * f ((l : ℝ) * (T / (n : ℝ)))) +
            (1 / (n : ℝ)) *
              (alpha n 0 j * f 0 + alpha n n j * f T - FSeq n 1 j * f T) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
      have hn1 : 1 ≤ n := by omega
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      rw [hcSeq n hn1 j]
      have hsplit_range :
          ∑ l ∈ Finset.range (n + 1), alpha n l j * f ((l : ℝ) * (T / (n : ℝ))) =
            alpha n 0 j * f 0 +
              (∑ l ∈ Finset.Icc 1 (n - 1), alpha n l j * f ((l : ℝ) * (T / (n : ℝ)))) +
              alpha n n j * f T := by
        rw [Finset.sum_range_succ, show ((n : ℝ) * (T / (n : ℝ))) = T by field_simp,
          Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n),
          Nat.cast_zero, zero_mul, ← Finset.Ico_add_one_right_eq_Icc,
          show n - 1 + 1 = n by omega]
      have hsplit_Icc :
          ∑ l ∈ Finset.Icc 1 n, FSeq n ((l : ℝ) / (n : ℝ)) j * f ((l : ℝ) * (T / (n : ℝ))) =
            (∑ l ∈ Finset.Icc 1 (n - 1), alpha n l j * f ((l : ℝ) * (T / (n : ℝ)))) +
              FSeq n 1 j * f T := by
        have hIcc_eq : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc_eq, Finset.sum_insert (by simp; omega), div_self hn_ne,
          show ((n : ℝ) * (T / (n : ℝ))) = T by field_simp]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [hF_interp n hn2 l hl j]
      rw [hsplit_range, hsplit_Icc]
      ring
    simpa [target] using Filter.Tendsto.congr' (EventuallyEq.symm hsum_ev)
      (by simpa using hmain.add hrem)
  have hpi : Filter.Tendsto (fun n ↦ WithLp.ofLp (cSeq n)) Filter.atTop
      (nhds (WithLp.ofLp target)) := tendsto_pi_nhds.mpr hcoord
  exact (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).continuousAt.tendsto.comp hpi

/-- Counterexample showing that omitting the uniform endpoint-weight bound in the quadrature
reduction breaks convergence: with `N = 1`, `T = 1`, `f = 1`, interior weights `alpha n l = 1` for
`1 ≤ l ≤ n - 1` interpolated by the constant degree-`0` polynomial `FSeq n = 1`, and unbounded
left-endpoint weight `alpha n 0 0 = n ^ 2`, the quadrature sum diverges rather than converging to
`(1 / 1) * ∫ s in 0..1, 1 * f s = 1`. -/
theorem not_tendsto_quadrature_of_unbounded_endpoint_weight :
    let f : ℝ → ℝ := fun _ ↦ 1
    let alpha : ℕ → ℕ → Fin 1 → ℝ := fun n l _ ↦ if l = 0 then (n : ℝ) ^ 2 else 1
    let cSeq : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun n ↦ WithLp.toLp 2 fun j ↦
        (1 / (n : ℝ)) * ∑ l ∈ Finset.range (n + 1), alpha n l j * f ((l : ℝ) * (1 / (n : ℝ)))
    let FSeq : ℕ → Polynomial ℝ := fun _ ↦ 1
    let G : Fin 1 → ℝ → ℝ := fun _ _ ↦ 1
    MeasureTheory.IsRiemannIntegrableOn f 0 1 ∧
      (∀ n, (FSeq n).natDegree ≤ 0) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ l ∈ Finset.Icc 1 (n - 1), ∀ j : Fin 1,
        (FSeq n).eval ((l : ℝ) / (n : ℝ)) = alpha n l j) ∧
      (∀ j : Fin 1,
        TendstoUniformlyOn (fun n x ↦ (FSeq n).eval x) (G j) Filter.atTop (Set.Icc 0 1)) ∧
      ¬ Filter.Tendsto cSeq Filter.atTop
          (nhds (WithLp.toLp 2 fun j : Fin 1 ↦ (1 / 1 : ℝ) * ∫ s in (0 : ℝ)..1, G j s * f s)) := by
  dsimp only
  refine ⟨MeasureTheory.isRiemannIntegrableOn_const 1 0 1, fun _ ↦ by simp, ?_, ?_, ?_⟩
  · intro n hn2 l hl j
    rcases Finset.mem_Icc.mp hl with ⟨hl1, _⟩
    have hl0 : l ≠ 0 := by omega
    simp [hl0]
  · intro j
    simp only [Polynomial.eval_one]
    exact tendsto_const_nhds.tendstoUniformlyOn_const (Set.Icc 0 1)
  · intro hlim
    have h0 := (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousAt.tendsto.comp hlim
    have hval : ∀ n : ℕ, 1 ≤ n →
        (WithLp.toLp 2 (fun j : Fin 1 ↦ (1 / (n : ℝ)) * ∑ l ∈ Finset.range (n + 1),
          (if l = 0 then (n : ℝ) ^ 2 else 1) * 1)) 0 = (n : ℝ) + 1 := by
      intro n hn1
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      simp only [mul_one]
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1),
        ite_eq_left rfl]
      have hrest : ∑ l ∈ Finset.Ico 1 (n + 1), (if l = 0 then (n : ℝ) ^ 2 else 1) = (n : ℝ) := by
        have hcongr : ∑ l ∈ Finset.Ico 1 (n + 1), (if l = 0 then (n : ℝ) ^ 2 else 1) =
            ∑ _l ∈ Finset.Ico 1 (n + 1), (1 : ℝ) :=
          Finset.sum_congr rfl fun l hl ↦
            ite_eq_right (by rcases Finset.mem_Ico.mp hl with ⟨h1, _⟩; omega)
        rw [hcongr, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      rw [hrest]
      field_simp
    have htend_rhs : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop
        (nhds ((1 / 1 : ℝ) * ∫ s in (0 : ℝ)..1, (1 : ℝ) * 1)) :=
      h0.congr' ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ hval n hn)
    have hbdd : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    exact not_tendsto_atTop_of_tendsto_nhds htend_rhs hbdd

end PolynomialQuadrature

/-! ### 4. Bounded Variation $O(1/n)$ and $C^2$ $O(1/n^2)$ Quadrature Error Bounds -/

section QuadratureRates

/-- **Bounded-variation right-endpoint quadrature bound**: for `t > 0`, `f` of bounded variation on
`[0, t]`, and `n ≥ 1`,
`|(1 / t) * ∫ s in 0..t, f s - (1 / n) * ∑ i ∈ Finset.Icc 1 n, f (i * (t / n))| ≤ V_0^t(f) / n`. -/
theorem abs_ave_integral_sub_right_riemann_sum_le_variation {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : BoundedVariationOn f (Set.Icc 0 t)) {n : ℕ} (hn : 1 ≤ n) :
    |(1 / t) * (∫ s in (0 : ℝ)..t, f s) -
        (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n, f ((i : ℝ) * (t / (n : ℝ)))| ≤
      (eVariationOn f (Set.Icc 0 t)).toReal / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have htne : t ≠ 0 := ht.ne'
  have hnne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let h : ℝ := t / (n : ℝ)
  have hh_pos : 0 < h := div_pos ht hn_pos
  let x : ℕ → ℝ := fun i ↦ (i : ℝ) * h
  have hx_mono : Monotone x := fun i j hij ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh_pos.le
  have hx_mem : ∀ i ≤ n, x i ∈ Set.Icc (0 : ℝ) t := fun i hi ↦ by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hh_pos.le, ?_⟩
    calc
      (i : ℝ) * h ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh_pos.le
      _ = t := by dsimp only [h]; field_simp
  have hx0 : x 0 = 0 := by simp [x]
  have hxn : x n = t := by dsimp only [x, h]; field_simp
  have hf_int : ∀ i < n, IntervalIntegrable f volume (x i) (x (i + 1)) := fun i hi ↦
    hf.intervalIntegrable (by
      rw [Set.uIcc_of_le (hx_mono (Nat.le_succ i))]
      exact Set.Icc_subset_Icc (hx_mem i hi.le).1 (hx_mem (i + 1) hi).2)
  have hint_split :
      ∫ s in (0 : ℝ)..t, f s = ∑ i ∈ Finset.range n, ∫ s in x i..x (i + 1), f s := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals hf_int
    rw [hx0, hxn] at hadj
    exact hadj.symm
  have hsum_shift :
      (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n, f ((i : ℝ) * h) =
        (1 / t) * ∑ i ∈ Finset.range n, ∫ _s in x i..x (i + 1), f (x (i + 1)) := by
    have hconst_int : ∀ i : ℕ, ∫ _s in x i..x (i + 1), f (x (i + 1)) = h * f (x (i + 1)) :=
      fun i ↦ by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hstep : x (i + 1) - x i = h := by dsimp only [x]; push_cast; ring
        rw [hstep]
    simp_rw [hconst_int, ← Finset.mul_sum]
    have hbij : ∑ i ∈ Finset.range n, f (x (i + 1)) = ∑ i ∈ Finset.Icc 1 n, f ((i : ℝ) * h) := by
      refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le i),
          Nat.succ_le_of_lt (Finset.mem_range.mp hi)⟩
      · intro i₁ _ i₂ _ hi
        exact Nat.succ.inj hi
      · intro l hl
        rcases Finset.mem_Icc.mp hl with ⟨hl1, hln⟩
        exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _
        simp only [x, Nat.cast_add, Nat.cast_one]
    rw [hbij]
    dsimp only [h]
    have hmul_comm :
        ∑ i ∈ Finset.Icc 1 n, f ((i : ℝ) * (t / (n : ℝ))) =
          ∑ x ∈ Finset.Icc 1 n, f (t * (x : ℝ) / (n : ℝ)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring_nf
    rw [hmul_comm]
    field_simp
  rw [hint_split, hsum_shift, ← mul_sub, abs_mul, abs_of_nonneg (by positivity),
    ← Finset.sum_sub_distrib]
  have hpanel : ∀ i ∈ Finset.range n,
      |(∫ s in x i..x (i + 1), f s) - ∫ _s in x i..x (i + 1), f (x (i + 1))| ≤
        h * (eVariationOn f (Set.Icc (x i) (x (i + 1)))).toReal := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hle : x i ≤ x (i + 1) := hx_mono (Nat.le_succ i)
    have hsub_Icc : Set.Icc (x i) (x (i + 1)) ⊆ Set.Icc 0 t :=
      Set.Icc_subset_Icc (hx_mem i hi.le).1 (hx_mem (i + 1) hi).2
    have hbv_i : BoundedVariationOn f (Set.Icc (x i) (x (i + 1))) := hf.mono hsub_Icc
    rw [← intervalIntegral.integral_sub (hf_int i hi) intervalIntegrable_const]
    have hbound_int :
        |∫ s in x i..x (i + 1), (f s - f (x (i + 1)))| ≤
          ∫ _s in x i..x (i + 1), (eVariationOn f (Set.Icc (x i) (x (i + 1)))).toReal := by
      refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
      refine intervalIntegral.integral_mono_on hle ((hf_int i hi).sub intervalIntegrable_const).abs
        intervalIntegrable_const fun s hs ↦ ?_
      rw [← Real.dist_eq]
      exact hbv_i.dist_le hs ⟨hle, le_rfl⟩
    refine hbound_int.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hstep : x (i + 1) - x i = h := by dsimp only [x]; push_cast; ring
    rw [hstep]
  have hsum_var :
      ∑ i ∈ Finset.range n, eVariationOn f (Set.Icc (x i) (x (i + 1))) =
        eVariationOn f (Set.Icc 0 t) := by
    simpa only [hx0, hxn] using eVariationOn.sum' f hx_mono (n := n)
  have hsum_var_toReal :
      ∑ i ∈ Finset.range n, (eVariationOn f (Set.Icc (x i) (x (i + 1)))).toReal =
        (eVariationOn f (Set.Icc 0 t)).toReal := by
    have hne_top : ∀ i ∈ Finset.range n,
        eVariationOn f (Set.Icc (x i) (x (i + 1))) ≠ ⊤ := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      exact hf.mono (Set.Icc_subset_Icc (hx_mem i hi.le).1 (hx_mem (i + 1) hi).2)
    rw [← ENNReal.toReal_sum hne_top, hsum_var]
  calc
    (1 / t) * |∑ i ∈ Finset.range n,
        ((∫ s in x i..x (i + 1), f s) - ∫ _s in x i..x (i + 1), f (x (i + 1)))|
      ≤ (1 / t) * ∑ i ∈ Finset.range n,
          |(∫ s in x i..x (i + 1), f s) - ∫ _s in x i..x (i + 1), f (x (i + 1))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / t) * ∑ i ∈ Finset.range n,
          (h * (eVariationOn f (Set.Icc (x i) (x (i + 1)))).toReal) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpanel) (by positivity)
    _ = (1 / t) *
          (h * ∑ i ∈ Finset.range n, (eVariationOn f (Set.Icc (x i) (x (i + 1)))).toReal) := by
        rw [← Finset.mul_sum]
    _ = (eVariationOn f (Set.Icc 0 t)).toReal / (n : ℝ) := by
        rw [hsum_var_toReal]
        dsimp only [h]
        field_simp

/-- Functions of bounded variation on `[0, t]` (`t > 0`) achieve `O(1 / n)` convergence rate for
the uniform right-endpoint Riemann averages. -/
theorem isBigO_ave_integral_sub_right_riemann_sum_of_boundedVariationOn {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hf : BoundedVariationOn f (Set.Icc 0 t)) :
    (fun n : ℕ ↦ (1 / t) * (∫ s in (0 : ℝ)..t, f s) -
        (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n, f ((i : ℝ) * (t / (n : ℝ)))) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound ((eVariationOn f (Set.Icc 0 t)).toReal) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one hn_pos.le),
    mul_one_div]
  exact abs_ave_integral_sub_right_riemann_sum_le_variation ht hf hn

/-- Normalized composite trapezoidal quadrature `T(n)` on `[0, t]`:
`aveTrapezoidal g t n = (1 / n) * ∑_{l=0}^n g (l * (t / n)) - (1 / (2 * n)) * (g 0 + g t)`. -/
noncomputable def aveTrapezoidal (g : ℝ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ l ∈ Finset.range (n + 1), g ((l : ℝ) * (t / (n : ℝ))) -
    (1 / (2 * (n : ℝ))) * (g 0 + g t)

/-- Definitional unfolding of `Papers.arxiv_2412_08595.aveTrapezoidal`. -/
theorem aveTrapezoidal_def (g : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    aveTrapezoidal g t n =
      (1 / (n : ℝ)) * ∑ l ∈ Finset.range (n + 1), g ((l : ℝ) * (t / (n : ℝ))) -
        (1 / (2 * (n : ℝ))) * (g 0 + g t) := rfl

/-- For `1 ≤ n`, `t * aveTrapezoidal g t n` equals Mathlib's `trapezoidal_integral g n 0 t` (and
`intervalIntegral.compositeTrapezoidal g 0 t n`). -/
theorem mul_aveTrapezoidal_eq_trapezoidal_integral (g : ℝ → ℝ) (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    t * aveTrapezoidal g t n = trapezoidal_integral g n 0 t := by
  have hn_pos : 0 < n := hn
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  rw [← intervalIntegral.compositeTrapezoidal_eq_trapezoidal_integral g 0 t hn_pos,
    intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico g 0 t hn_pos.ne',
    intervalIntegral.trapezoidalStep_def, sub_zero, aveTrapezoidal_def]
  have hsum_range :
      ∑ l ∈ Finset.range (n + 1), g ((l : ℝ) * (t / (n : ℝ))) =
        g 0 + (∑ l ∈ Finset.Ico 1 n, g ((l : ℝ) * (t / (n : ℝ)))) + g t := by
    rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn_pos,
      Nat.cast_zero, zero_mul, show (n : ℝ) * (t / (n : ℝ)) = t by field_simp, add_assoc]
  have hsum_Ico :
      ∑ k ∈ Finset.Ico 1 n, g (intervalIntegral.trapezoidalNode 0 t n k) =
        ∑ l ∈ Finset.Ico 1 n, g ((l : ℝ) * (t / (n : ℝ))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [intervalIntegral.trapezoidalNode_def, intervalIntegral.trapezoidalStep_def,
      zero_add, sub_zero]
  rw [hsum_range, hsum_Ico]
  field_simp
  ring

/-- The normalized composite trapezoidal rule `aveTrapezoidal g t n` approximates
`(1 / t) * ∫ s in 0..t, g s` at rate `O(1 / n)` whenever `g` has bounded variation on `[0, t]`
(`t > 0`). -/
theorem isBigO_aveTrapezoidal_sub_ave_integral_of_boundedVariationOn {g : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hg : BoundedVariationOn g (Set.Icc 0 t)) :
    (fun n : ℕ ↦ aveTrapezoidal g t n - (1 / t) * ∫ s in (0 : ℝ)..t, g s) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  have hright := isBigO_ave_integral_sub_right_riemann_sum_of_boundedVariationOn ht hg
  have hend :
      (fun n : ℕ ↦ (1 / (2 * (n : ℝ))) * (g 0 - g t)) =O[Filter.atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (|g 0 - g t| / 2) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two hn_pos.le)),
      abs_of_nonneg (div_nonneg zero_le_one hn_pos.le)]
    exact le_of_eq (by ring)
  have hcomb :
      (fun n : ℕ ↦
        (1 / (2 * (n : ℝ))) * (g 0 - g t) -
          ((1 / t) * (∫ s in (0 : ℝ)..t, g s) -
            (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n, g ((i : ℝ) * (t / (n : ℝ))))) =O[Filter.atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ)) := hend.sub hright
  refine hcomb.congr' ?_ (Filter.Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnne : (n : ℝ) ≠ 0 := by positivity
  rw [aveTrapezoidal_def, Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n), Nat.cast_zero, zero_mul,
    show (n : ℝ) * (t / (n : ℝ)) = t by field_simp,
    ← Finset.Ico_add_one_right_eq_Icc,
    show ∑ i ∈ Finset.Ico 1 (n + 1), g ((i : ℝ) * (t / (n : ℝ))) =
      (∑ i ∈ Finset.Ico 1 n, g ((i : ℝ) * (t / (n : ℝ)))) + g t from by
      rw [Finset.sum_Ico_succ_top hn, show (n : ℝ) * (t / (n : ℝ)) = t by field_simp]]
  ring

/-- For `g ∈ C^2([0, t])` (`t > 0`), the normalized composite trapezoidal rule
`aveTrapezoidal g t n` converges to `(1 / t) * ∫ s in 0..t, g s` at rate `O(1 / n ^ 2)`. -/
theorem isBigO_aveTrapezoidal_sub_ave_integral_of_contDiffOn_two {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hg : ContDiffOn ℝ 2 g (Set.Icc 0 t)) :
    (fun n : ℕ ↦ aveTrapezoidal g t n - (1 / t) * ∫ s in (0 : ℝ)..t, g s) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) := by
  have huIcc : Set.uIcc (0 : ℝ) t = Set.Icc 0 t := Set.uIcc_of_le ht.le
  have hg_uIcc : ContDiffOn ℝ 2 g (Set.uIcc 0 t) := huIcc ▸ hg
  have hg_cont2 : ContinuousOn (iteratedDerivWithin 2 g (Set.Icc 0 t)) (Set.Icc 0 t) :=
    hg.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc ht)
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht.le) hg_cont2.abs
  let ζ : ℝ := |iteratedDerivWithin 2 g (Set.Icc 0 t) x₀|
  have hζ_nonneg : 0 ≤ ζ := abs_nonneg _
  have hbound_all : ∀ x : ℝ, |iteratedDerivWithin 2 g (Set.uIcc 0 t) x| ≤ ζ := fun x ↦ by
    rw [huIcc]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) t
    · exact hx₀ hx
    · rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure (by rwa [closure_Icc]),
        abs_zero]
      exact hζ_nonneg
  have h_df : DifferentiableOn ℝ g (Set.uIcc 0 t) := hg_uIcc.differentiableOn two_ne_zero
  have h_ddf : DifferentiableOn ℝ (derivWithin g (Set.uIcc 0 t)) (Set.uIcc 0 t) := by
    rw [← iteratedDerivWithin_one]
    exact hg_uIcc.differentiableOn_iteratedDerivWithin (by norm_cast) (uniqueDiffOn_uIcc ht.ne)
  refine Asymptotics.IsBigO.of_bound ((t ^ 2 * ζ) / 12) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < n := hn
  have htrap := trapezoidal_error_le h_df h_ddf hbound_all hn_pos
  have herr_eq : trapezoidal_error g n 0 t =
      t * (aveTrapezoidal g t n - (1 / t) * ∫ s in (0 : ℝ)..t, g s) := by
    rw [trapezoidal_error, mul_sub, mul_aveTrapezoidal_eq_trapezoidal_integral g t hn]
    have htne : t ≠ 0 := ht.ne'
    field_simp
  rw [herr_eq, abs_mul, sub_zero, abs_of_pos ht] at htrap
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg zero_le_one (sq_nonneg (n : ℝ)))]
  rw [show t ^ 3 * ζ / (12 * (n : ℝ) ^ 2) = t * ((t ^ 2 * ζ / 12) * (1 / (n : ℝ) ^ 2)) by ring]
    at htrap
  exact (mul_le_mul_iff_right₀ ht).mp htrap

end QuadratureRates

end Papers.arxiv_2412_08595
