module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08288/README.md.
-/

public import Papers.arxiv_2402_08288.Defs

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.LogSobolev.HolleyStroock
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2402_08288.LowerBoundAux
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Auxiliary Results for Gaussian Mean Estimation Lower Bounds

Supporting definitions and lemmas for Section 2.1 (`main.tex:450-486` and Appendix
`main.tex:1482-1512`) of Abdalla & Mendelson (`arXiv:2402.08288`):

* Support-functional (`supportNorm`) convexity, symmetry, Lipschitz continuity, and Gaussian
  mean-width (`gaussianMeanWidth`) identities under `multivariateGaussian 0 S`.
* Gaussian log-Sobolev variance bound and Paley–Zygmund lower-tail estimate
  (`tail_supportNorm_multivariateGaussian_gt`) for `supportNorm T X` under `X ~ N(0, c • S)`.
* Euclidean ball Gaussian mean width lower bound (`gaussianMeanWidth_sqrt_unitBall_ge`) and
  Gaussian Lipschitz norm concentration (`measureReal_multivariateGaussian_norm_gt_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped RealInnerProductSpace BigOperators ENNReal NNReal Pointwise MatrixOrder

namespace Papers.arxiv_2402_08288

private lemma cfc_sqrt_posSemidef {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt S).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)

private lemma cfc_sqrt_mul_transpose_self {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    CFC.sqrt S * (CFC.sqrt S)ᵀ = S :=
  hS.sqrt_mul_transpose_sqrt

private lemma cfc_sqrt_mul_self {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    CFC.sqrt S * CFC.sqrt S = S := by
  have hHerm : (CFC.sqrt S).IsHermitian := (cfc_sqrt_posSemidef S).isHermitian
  have hRt : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    ext i j
    simpa [Matrix.conjTranspose] using congrFun (congrFun hHerm i) j
  have h := hS.sqrt_mul_transpose_sqrt
  rwa [hRt] at h

private lemma stdGaussian_eq_multivariateGaussian_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    stdGaussian (EuclideanSpace ℝ ι) =
      multivariateGaussian 0 (1 : Matrix ι ι ℝ) := by
  simp [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact h1.add h2

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := integrable_sum_finset s f
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add h1 hsum_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_two_stdGaussian_of_lipschitzWith {d : ℕ} {K : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LipschitzWith K f) :
    MemLp f 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hid : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 γ :=
    IsGaussian.memLp_two_id
  have hdom : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖f 0‖ + (K : ℝ) * ‖x‖) 2 γ :=
    (memLp_const ‖f 0‖).add (hid.norm.const_mul (K : ℝ))
  refine hdom.mono' hf.continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have hd : dist (f x) (f 0) ≤ (K : ℝ) * dist x 0 := hf.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at hd
  have h1 : |f x| - |f 0| ≤ |f x - f 0| := abs_sub_abs_le_abs_sub (f x) (f 0)
  rw [Real.norm_eq_abs]
  linarith

/-! ### 1. Absolute Constants -/

/-- Absolute constant `κ₂ = 1 / (20 √2)` in Theorem
`lemma:lower_bound_gaussianwidth_general_norm` (`main.tex:467`). -/
noncomputable def gaussianMeanLowerConst : ℝ := 1 / (20 * Real.sqrt 2)

/-- Absolute constant `κ₂' = 1 / (480 √2)` in Corollary
`cor:lower_bound_gaussianwidth_general_norm` (`main.tex:482`). -/
noncomputable def gaussianMeanBallConst : ℝ := 1 / (480 * Real.sqrt 2)

lemma gaussianMeanLowerConst_def :
    gaussianMeanLowerConst = 1 / (20 * Real.sqrt 2) := rfl

lemma gaussianMeanBallConst_def :
    gaussianMeanBallConst = 1 / (480 * Real.sqrt 2) := rfl

lemma gaussianMeanLowerConst_pos : 0 < gaussianMeanLowerConst := by
  rw [gaussianMeanLowerConst_def]
  positivity

lemma gaussianMeanBallConst_pos : 0 < gaussianMeanBallConst := by
  rw [gaussianMeanBallConst_def]
  positivity

/-! ### 2. Support Functional and Gaussian Mean Width Properties -/

lemma bddAbove_inner_image_of_isBounded {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT : Bornology.IsBounded T) (x : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun t ↦ ⟪t, x⟫) '' T) := by
  obtain ⟨R, hR⟩ := hT.subset_closedBall 0
  refine ⟨max 0 R * ‖x‖, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have htn : ‖t‖ ≤ max 0 R := (mem_closedBall_zero_iff.mp (hR ht)).trans (le_max_right 0 R)
  calc ⟪t, x⟫ ≤ |⟪t, x⟫| := le_abs_self _
    _ ≤ ‖t‖ * ‖x‖ := abs_real_inner_le_norm t x
    _ ≤ max 0 R * ‖x‖ := mul_le_mul_of_nonneg_right htn (norm_nonneg x)

lemma supportNorm_nonneg_of_origin_symm {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_ne : T.Nonempty) (hT_bdd : Bornology.IsBounded T)
    (hT_sym : ∀ t ∈ T, -t ∈ T) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ supportNorm T x := by
  obtain ⟨t₀, ht₀⟩ := hT_ne
  have hbdd := bddAbove_inner_image_of_isBounded hT_bdd x
  rw [supportNorm_def]
  have h1 : ⟪t₀, x⟫ ≤ sSup ((fun t ↦ ⟪t, x⟫) '' T) := le_csSup hbdd ⟨t₀, ht₀, rfl⟩
  have h2 : ⟪-t₀, x⟫ ≤ sSup ((fun t ↦ ⟪t, x⟫) '' T) := le_csSup hbdd ⟨-t₀, hT_sym t₀ ht₀, rfl⟩
  rw [inner_neg_left] at h2
  linarith

lemma supportNorm_neg_of_symm {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_sym : ∀ t ∈ T, -t ∈ T) (x : EuclideanSpace ℝ (Fin d)) :
    supportNorm T (-x) = supportNorm T x := by
  rw [supportNorm_def, supportNorm_def]
  congr 1
  ext r
  simp only [mem_image, inner_neg_right]
  exact ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨-t, hT_sym t ht, by simp⟩,
    by rintro ⟨t, ht, rfl⟩; exact ⟨-t, hT_sym t ht, by simp⟩⟩

lemma supportNorm_add_le {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_ne : T.Nonempty) (hT_bdd : Bornology.IsBounded T)
    (x y : EuclideanSpace ℝ (Fin d)) :
    supportNorm T (x + y) ≤ supportNorm T x + supportNorm T y := by
  rw [supportNorm_def, supportNorm_def, supportNorm_def]
  refine csSup_le (hT_ne.image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  rw [inner_add_right]
  exact add_le_add
    (le_csSup (bddAbove_inner_image_of_isBounded hT_bdd x) ⟨t, ht, rfl⟩)
    (le_csSup (bddAbove_inner_image_of_isBounded hT_bdd y) ⟨t, ht, rfl⟩)

lemma supportNorm_smul_of_nonneg {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_bdd : Bornology.IsBounded T) {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin d)) :
    supportNorm T (c • x) = c * supportNorm T x := by
  by_cases hT_ne : T.Nonempty
  · have hupper : ∀ (a : ℝ) (y : EuclideanSpace ℝ (Fin d)),
        0 ≤ a → supportNorm T (a • y) ≤ a * supportNorm T y := by
      intro a y ha
      rw [supportNorm_def, supportNorm_def]
      refine csSup_le (hT_ne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [inner_smul_right]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_inner_image_of_isBounded hT_bdd y) ⟨t, ht, rfl⟩) ha
    refine le_antisymm (hupper c x hc) ?_
    by_cases hc0 : c = 0
    · subst hc0
      rw [zero_mul]
      obtain ⟨t₀, ht₀⟩ := hT_ne
      rw [supportNorm_def]
      calc (0 : ℝ) = ⟪t₀, (0 : ℝ) • x⟫ := by simp
        _ ≤ supportNorm T ((0 : ℝ) • x) := by
            rw [supportNorm_def]
            exact le_csSup (bddAbove_inner_image_of_isBounded hT_bdd ((0 : ℝ) • x)) ⟨t₀, ht₀, rfl⟩
    · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have hinv := hupper c⁻¹ (c • x) (inv_nonneg.mpr hc)
      rw [inv_smul_smul₀ hc0] at hinv
      calc c * supportNorm T x ≤ c * (c⁻¹ * supportNorm T (c • x)) :=
            mul_le_mul_of_nonneg_left hinv hc
        _ = supportNorm T (c • x) := by field_simp [hc0]
  · rw [not_nonempty_iff_eq_empty] at hT_ne
    simp [supportNorm_def, hT_ne]

lemma convex_setOf_supportNorm_le {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_bdd : Bornology.IsBounded T) (r : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | supportNorm T x ≤ r} := by
  by_cases hT_ne : T.Nonempty
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    calc supportNorm T (a • x + b • y)
        ≤ supportNorm T (a • x) + supportNorm T (b • y) := supportNorm_add_le hT_ne hT_bdd _ _
      _ = a * supportNorm T x + b * supportNorm T y := by
          rw [supportNorm_smul_of_nonneg hT_bdd ha, supportNorm_smul_of_nonneg hT_bdd hb]
      _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = r := by linear_combination r * hab
  · rw [not_nonempty_iff_eq_empty] at hT_ne
    by_cases hr : 0 ≤ r
    · have huniv : {x : EuclideanSpace ℝ (Fin d) | supportNorm ∅ x ≤ r} = Set.univ := by
        ext x; simp [supportNorm_def, hr]
      rw [hT_ne, huniv]
      exact convex_univ
    · have hemp : {x : EuclideanSpace ℝ (Fin d) | supportNorm ∅ x ≤ r} = ∅ := by
        ext x; simp [supportNorm_def, hr]
      rw [hT_ne, hemp]
      exact convex_empty

lemma lipschitzWith_supportNorm_of_subset_closedBall {d : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ} (hR : 0 ≤ R)
    (hT : T ⊆ Metric.closedBall 0 R) :
    LipschitzWith ⟨R, hR⟩ (supportNorm T) := by
  by_cases hT_ne : T.Nonempty
  · have hT_bdd : Bornology.IsBounded T := Metric.isBounded_closedBall.subset hT
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, abs_le]
    have hstep : ∀ u v : EuclideanSpace ℝ (Fin d),
        supportNorm T u - supportNorm T v ≤ R * dist u v := by
      intro u v
      rw [sub_le_iff_le_add', supportNorm_def]
      refine csSup_le (hT_ne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      have htn : ‖t‖ ≤ R := mem_closedBall_zero_iff.mp (hT ht)
      have heq : ⟪t, u⟫ = ⟪t, v⟫ + ⟪t, u - v⟫ := by
        rw [← inner_add_right, add_sub_cancel]
      rw [heq]
      calc ⟪t, v⟫ + ⟪t, u - v⟫
          ≤ supportNorm T v + |⟪t, u - v⟫| :=
            add_le_add (le_csSup (bddAbove_inner_image_of_isBounded hT_bdd v) ⟨t, ht, rfl⟩)
              (le_abs_self _)
        _ ≤ supportNorm T v + ‖t‖ * ‖u - v‖ := by gcongr; exact abs_real_inner_le_norm t (u - v)
        _ ≤ supportNorm T v + R * dist u v := by
            rw [dist_eq_norm]
            gcongr
    have hyx : supportNorm T y - supportNorm T x ≤ R * dist x y := by
      have h := hstep y x; rwa [dist_comm] at h
    have hxy : supportNorm T x - supportNorm T y ≤ R * dist x y := hstep x y
    change -(R * dist x y) ≤ supportNorm T x - supportNorm T y ∧
      supportNorm T x - supportNorm T y ≤ R * dist x y
    exact ⟨by linarith, hxy⟩
  · rw [not_nonempty_iff_eq_empty] at hT_ne
    refine LipschitzWith.of_dist_le_mul (K := (⟨R, hR⟩ : ℝ≥0)) fun x y ↦ ?_
    simp only [hT_ne, supportNorm_def, Set.image_empty, Real.sSup_empty]
    rw [dist_self]
    exact mul_nonneg hR (dist_nonneg (x := x) (y := y))

lemma measurableSet_setOf_supportNorm_le {d : ℕ} {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_bdd : Bornology.IsBounded T) (r : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | supportNorm T x ≤ r} := by
  obtain ⟨R, hR⟩ := hT_bdd.subset_closedBall 0
  have hsub : T ⊆ Metric.closedBall 0 (max 0 R) :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_right 0 R))
  have hcont := (lipschitzWith_supportNorm_of_subset_closedBall (le_max_left 0 R) hsub).continuous
  exact (isClosed_le hcont continuous_const).measurableSet

lemma supportNorm_unitBall_eq_norm {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    supportNorm (unitBall d) x = ‖x‖ :=
  supportNorm_unitBall x

/-! ### 3. Gaussian Mean Width, Log-Sobolev Variance, and Paley–Zygmund Tail -/

lemma gaussianMeanWidth_image_sqrt_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {T : Set (EuclideanSpace ℝ (Fin d))} (hT_bdd : Bornology.IsBounded T) :
    gaussianMeanWidth ((CFC.sqrt S).toEuclideanLin '' T) =
      ∫ x, supportNorm T x ∂(multivariateGaussian 0 S) := by
  set A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
  have hA_psd : A.PosSemidef := cfc_sqrt_posSemidef S
  have hA_sym : ∀ g t : EuclideanSpace ℝ (Fin d),
      ⟪g, A.toEuclideanLin t⟫ = ⟪A.toEuclideanLin g, t⟫ := by
    intro g t
    exact ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA_psd.isHermitian) g t).symm
  have hpt : ∀ g : EuclideanSpace ℝ (Fin d),
      sSup ((fun y ↦ ⟪g, y⟫) '' (A.toEuclideanLin '' T)) = supportNorm T (A.toEuclideanLin g) := by
    intro g
    rw [supportNorm_def]
    congr 1
    ext r
    simp only [mem_image, exists_exists_and_eq_and]
    exact ⟨by rintro ⟨t, ht, rfl⟩; refine ⟨t, ht, ?_⟩; rw [hA_sym, real_inner_comm],
      by rintro ⟨t, ht, rfl⟩; refine ⟨t, ht, ?_⟩; rw [real_inner_comm, ← hA_sym]⟩
  rw [gaussianMeanWidth_def,
    TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S]
  obtain ⟨R, hR⟩ := hT_bdd.subset_closedBall 0
  have hsub : T ⊆ Metric.closedBall 0 (max 0 R) :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_right 0 R))
  have hclm : Continuous (Matrix.toEuclideanCLM (𝕜 := ℝ) A) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous
  have haes : AEStronglyMeasurable (supportNorm T)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (Matrix.toEuclideanCLM (𝕜 := ℝ) A)) :=
    (lipschitzWith_supportNorm_of_subset_closedBall
      (le_max_left 0 R) hsub).continuous.aestronglyMeasurable
  rw [integral_map hclm.measurable.aemeasurable haes]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  exact hpt g

lemma abs_inner_sqrt_le_gaussianMeanWidth {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_bdd : Bornology.IsBounded T) (hT_sym : ∀ t ∈ T, -t ∈ T)
    {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ T) :
    Real.sqrt (2 / Real.pi) * ‖(CFC.sqrt S).toEuclideanLin t‖ ≤
      gaussianMeanWidth ((CFC.sqrt S).toEuclideanLin '' T) := by
  set A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
  set y : EuclideanSpace ℝ (Fin d) := A.toEuclideanLin t
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hlaw : γ.map (fun g ↦ ⟪g, y⟫) = gaussianReal 0 (‖y‖ ^ 2).toNNReal := by
    have hL : (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪g, y⟫) = (innerSL ℝ y : _ → ℝ) := by
      ext g; exact real_inner_comm y g
    rw [hL]
    have hmap := IsGaussian.map_eq_gaussianReal (μ := γ) (innerSL ℝ y)
    have hvar : Var[innerSL ℝ y; γ] = ‖y‖ ^ 2 := by
      rw [variance_dual_stdGaussian, innerSL_apply_norm]
    have hm : γ[innerSL ℝ y] = 0 := integral_strongDual_stdGaussian (innerSL ℝ y)
    rw [hmap, hm, hvar]
  have habs_int : ∫ g, |⟪g, y⟫| ∂γ = Real.sqrt (2 / Real.pi) * ‖y‖ := by
    have hmeas : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪g, y⟫) :=
      (continuous_id.inner continuous_const).measurable
    have hchg : ∫ g, |⟪g, y⟫| ∂γ = ∫ r : ℝ, |r| ∂(gaussianReal 0 (‖y‖ ^ 2).toNNReal) := by
      rw [← hlaw, integral_map hmeas.aemeasurable continuous_abs.aestronglyMeasurable]
    rw [hchg, TauCeti.Probability.integral_abs_gaussianReal,
      Real.coe_toNNReal (‖y‖ ^ 2) (sq_nonneg ‖y‖)]
    rw [show 2 * ‖y‖ ^ 2 / Real.pi = (2 / Real.pi) * ‖y‖ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg y)]
  have hpt_le : ∀ g : EuclideanSpace ℝ (Fin d),
      |⟪g, y⟫| ≤ supportNorm T (A.toEuclideanLin g) := by
    intro g
    have hA_sym : ∀ u v : EuclideanSpace ℝ (Fin d),
        ⟪u, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin u, v⟫ := by
      intro u v
      exact ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (cfc_sqrt_posSemidef S).isHermitian) u v).symm
    have hbdd := bddAbove_inner_image_of_isBounded hT_bdd (A.toEuclideanLin g)
    rw [abs_le, supportNorm_def]
    refine ⟨?_, ?_⟩
    · have h1 : ⟪-t, A.toEuclideanLin g⟫ ≤ sSup ((fun s ↦ ⟪s, A.toEuclideanLin g⟫) '' T) :=
        le_csSup hbdd ⟨-t, hT_sym t ht, rfl⟩
      rw [inner_neg_left, hA_sym t g, real_inner_comm] at h1
      linarith
    · have h1 : ⟪t, A.toEuclideanLin g⟫ ≤ sSup ((fun s ↦ ⟪s, A.toEuclideanLin g⟫) '' T) :=
        le_csSup hbdd ⟨t, ht, rfl⟩
      rw [hA_sym t g, real_inner_comm] at h1
      exact h1
  obtain ⟨R, hR⟩ := hT_bdd.subset_closedBall 0
  have hsub : T ⊆ Metric.closedBall 0 (max 0 R) :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_right 0 R))
  have hZ_lip : LipschitzWith ⟨max 0 R * opNorm A,
      mul_nonneg (le_max_left 0 R) (opNorm_nonneg A)⟩
      (fun g : EuclideanSpace ℝ (Fin d) ↦ supportNorm T (A.toEuclideanLin g)) := by
    have h1 := lipschitzWith_supportNorm_of_subset_closedBall (le_max_left 0 R) hsub
    have h2 : LipschitzWith ⟨opNorm A, opNorm_nonneg A⟩
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).lipschitzWith
    exact h1.comp h2
  have hZ_int : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      supportNorm T (A.toEuclideanLin g)) γ :=
    (memLp_two_stdGaussian_of_lipschitzWith hZ_lip).integrable one_le_two
  have habs_int_meas : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ |⟪g, y⟫|) γ := by
    have h1 : Integrable (innerSL ℝ y) γ :=
      ((IsGaussian.memLp_two_id (μ := γ)).continuousLinearMap_comp (innerSL ℝ y)).integrable
        one_le_two
    simpa [Real.norm_eq_abs, real_inner_comm] using h1.norm
  rw [gaussianMeanWidth_image_sqrt_eq hT_bdd,
    TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
    integral_map (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable.aemeasurable
      (lipschitzWith_supportNorm_of_subset_closedBall
        (le_max_left 0 R) hsub).continuous.aestronglyMeasurable,
    ← habs_int]
  exact integral_mono habs_int_meas hZ_int hpt_le

lemma tail_supportNorm_multivariateGaussian_gt {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {T : Set (EuclideanSpace ℝ (Fin d))}
    (hT_ne : T.Nonempty) (hT_bdd : Bornology.IsBounded T) (hT_sym : ∀ t ∈ T, -t ∈ T)
    (hW_pos : 0 < gaussianMeanWidth ((CFC.sqrt S).toEuclideanLin '' T))
    {c : ℝ} (hc : 0 < c) :
    (1 / 4 : ℝ) < (multivariateGaussian 0 (c • S)).real
      {w | (1 / 10) * Real.sqrt c * gaussianMeanWidth ((CFC.sqrt S).toEuclideanLin '' T) ≤
        supportNorm T w} := by
  set A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  let Z : EuclideanSpace ℝ (Fin d) → ℝ := fun g ↦ supportNorm T (A.toEuclideanLin g)
  set W : ℝ := gaussianMeanWidth (A.toEuclideanLin '' T)
  have hA_sym : ∀ u v : EuclideanSpace ℝ (Fin d),
      ⟪u, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin u, v⟫ := by
    intro u v
    exact ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (cfc_sqrt_posSemidef S).isHermitian) u v).symm
  obtain ⟨R, hR⟩ := hT_bdd.subset_closedBall 0
  have hsub : T ⊆ Metric.closedBall 0 (max 0 R) :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_right 0 R))
  have hbdd_norm : BddAbove ((fun t ↦ ‖A.toEuclideanLin t‖) '' T) := by
    refine ⟨max 0 R * opNorm A, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have htn : ‖t‖ ≤ max 0 R := (mem_closedBall_zero_iff.mp (hR ht)).trans (le_max_right 0 R)
    calc ‖A.toEuclideanLin t‖ ≤ opNorm A * ‖t‖ := norm_toEuclideanLin_le_opNorm A t
      _ ≤ opNorm A * max 0 R := mul_le_mul_of_nonneg_left htn (opNorm_nonneg A)
      _ = max 0 R * opNorm A := mul_comm _ _
  set L : ℝ := sSup ((fun t ↦ ‖A.toEuclideanLin t‖) '' T)
  have hL_nn : 0 ≤ L := by
    obtain ⟨t₀, ht₀⟩ := hT_ne
    exact (norm_nonneg _).trans (le_csSup hbdd_norm ⟨t₀, ht₀, rfl⟩)
  have hZ_lip : LipschitzWith ⟨L, hL_nn⟩ Z := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, abs_le]
    have hstep : ∀ u v : EuclideanSpace ℝ (Fin d), Z u - Z v ≤ L * dist u v := by
      intro u v
      dsimp only [Z]
      rw [sub_le_iff_le_add', supportNorm_def]
      refine csSup_le (hT_ne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      have heq : ⟪t, A.toEuclideanLin u⟫ = ⟪t, A.toEuclideanLin v⟫ + ⟪A.toEuclideanLin t, u
        - v⟫ := by
        rw [hA_sym t u, hA_sym t v, ← inner_add_right, add_sub_cancel]
      rw [heq]
      calc ⟪t, A.toEuclideanLin v⟫ + ⟪A.toEuclideanLin t, u - v⟫
          ≤ supportNorm T (A.toEuclideanLin v) + |⟪A.toEuclideanLin t, u - v⟫| :=
            add_le_add (le_csSup (bddAbove_inner_image_of_isBounded hT_bdd (A.toEuclideanLin v))
              ⟨t, ht, rfl⟩) (le_abs_self _)
        _ ≤ supportNorm T (A.toEuclideanLin v) + ‖A.toEuclideanLin t‖ * ‖u - v‖ := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ supportNorm T (A.toEuclideanLin v) + L * dist u v := by
            rw [dist_eq_norm]
            gcongr
            exact le_csSup hbdd_norm ⟨t, ht, rfl⟩
    have hyx : Z y - Z x ≤ L * dist x y := by
      have h := hstep y x; rwa [dist_comm] at h
    have hxy : Z x - Z y ≤ L * dist x y := hstep x y
    change -(L * dist x y) ≤ Z x - Z y ∧ Z x - Z y ≤ L * dist x y
    exact ⟨by linarith, hxy⟩
  have hZ_memLp : MemLp Z 2 γ := memLp_two_stdGaussian_of_lipschitzWith hZ_lip
  have hvar_le : Var[Z; γ] ≤ L ^ 2 := by
    dsimp only [γ]
    have h := (logSobolevInequality_stdGaussian
      (EuclideanSpace ℝ (Fin d))).variance_le_of_lipschitzWith zero_le_one hZ_lip
    rw [one_mul] at h
    exact h
  have hL_le : L ≤ Real.sqrt (Real.pi / 2) * W := by
    refine csSup_le (hT_ne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 := abs_inner_sqrt_le_gaussianMeanWidth (S := S) hT_bdd hT_sym ht
    have hpi_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rw [← le_div_iff₀' hpi_pos] at h1
    have hinv : W / Real.sqrt (2 / Real.pi) = Real.sqrt (Real.pi / 2) * W := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_div Real.pi_pos.le]
      field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
    linarith
  have hEZ : ∫ g, Z g ∂γ = W := by
    dsimp only [W, A]
    rw [gaussianMeanWidth_image_sqrt_eq hT_bdd,
      TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
      integral_map (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable.aemeasurable
        (lipschitzWith_supportNorm_of_subset_closedBall
          (le_max_left 0 R) hsub).continuous.aestronglyMeasurable]
    rfl
  have hEZ_sq : ∫ g, Z g ^ 2 ∂γ ≤ (Real.pi / 2 + 1) * W ^ 2 := by
    have hve := variance_eq_sub hZ_memLp
    change Var[Z; γ] = (∫ g, Z g ^ 2 ∂γ) - (∫ g, Z g ∂γ) ^ 2 at hve
    have hLsq : L ^ 2 ≤ (Real.pi / 2) * W ^ 2 := by
      calc L ^ 2 ≤ (Real.sqrt (Real.pi / 2) * W) ^ 2 := by gcongr
        _ = (Real.pi / 2) * W ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hEZ] at hve
    linarith
  have hpz := paley_zygmund_ge hZ_memLp
    (.of_forall fun g ↦ supportNorm_nonneg_of_origin_symm hT_ne hT_bdd hT_sym _)
    (by rw [hEZ]; exact hW_pos) (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1)
  have hEZ_sq_pos : 0 < ∫ g, Z g ^ 2 ∂γ :=
    integral_sq_pos_of_integral_pos hZ_memLp (by rw [hEZ]; exact hW_pos)
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have hpz_gt : (1 / 4 : ℝ) < γ.real {g | (1 / 10) * W ≤ Z g} := by
    have hnum : (1 / 4 : ℝ) * (∫ g, Z g ^ 2 ∂γ) < (1 - 1 / 10) ^ 2 * (∫ g, Z g ∂γ) ^ 2 := by
      rw [hEZ]
      nlinarith [sq_pos_of_pos hW_pos]
    have hdiv : (1 / 4 : ℝ) < ((1 - 1 / 10) ^ 2 * (∫ g, Z g ∂γ) ^ 2) / (∫ g, Z g ^ 2 ∂γ) := by
      rwa [lt_div_iff₀ hEZ_sq_pos]
    rw [hEZ] at hdiv hpz
    exact hdiv.trans_le hpz
  have hmap_law : multivariateGaussian 0 (c • S) =
      γ.map ((Real.sqrt c • A).toEuclideanLin) := by
    have hstd : γ = multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ) :=
      stdGaussian_eq_multivariateGaussian_one (Fin d)
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosDef.one.posSemidef (Real.sqrt c • A) 0
    simp only [map_zero, add_zero, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.transpose_smul, smul_smul, Real.mul_self_sqrt hc.le,
      A, cfc_sqrt_mul_transpose_self hS] at haff
    rw [hstd, haff]
  have hmeas_w : MeasurableSet
      {w : EuclideanSpace ℝ (Fin d) | (1 / 10) * Real.sqrt c * W ≤ supportNorm T w} :=
    isClosed_le continuous_const
      (lipschitzWith_supportNorm_of_subset_closedBall (le_max_left 0 R) hsub).continuous
      |>.measurableSet
  have hmeas_lin : Measurable ((Real.sqrt c • A).toEuclideanLin) :=
    ((Real.sqrt c • A).toEuclideanLin.continuous_of_finiteDimensional).measurable
  rw [hmap_law, measureReal_def, Measure.map_apply hmeas_lin hmeas_w, ← measureReal_def]
  have hpre : ((Real.sqrt c • A).toEuclideanLin) ⁻¹'
      {w | (1 / 10) * Real.sqrt c * W ≤ supportNorm T w} = {g | (1 / 10) * W ≤ Z g} := by
    ext g
    have hsmul_lin : ((Real.sqrt c • A).toEuclideanLin g) = Real.sqrt c • A.toEuclideanLin g := by
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Z, hsmul_lin]
    rw [supportNorm_smul_of_nonneg hT_bdd (Real.sqrt_nonneg c)]
    have hsqc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    constructor
    · intro h
      have h' : Real.sqrt c * ((1 / 10) * W) ≤ Real.sqrt c * supportNorm T
        (A.toEuclideanLin g) := by
        linarith
      exact le_of_mul_le_mul_left h' hsqc_pos
    · intro h
      have h' := mul_le_mul_of_nonneg_left h hsqc_pos.le
      linarith
  rw [hpre]
  exact hpz_gt

/-! ### 4. Euclidean Ball Mean Width and Gaussian Norm Concentration -/

lemma gaussianMeanWidth_sqrt_unitBall_ge {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    (1 / (12 * Real.sqrt 2)) * Real.sqrt S.trace ≤
      gaussianMeanWidth ((CFC.sqrt S).toEuclideanLin '' unitBall d) := by
  by_cases htr0 : S.trace ≤ 0
  · have htr_eq : S.trace = 0 := le_antisymm htr0 hS.trace_nonneg
    rw [htr_eq, Real.sqrt_zero, mul_zero, unitBall_def,
      gaussianMeanWidth_image_sqrt_eq
        (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1))]
    refine integral_nonneg fun x ↦ ?_
    rw [← unitBall_def, supportNorm_unitBall_eq_norm]
    exact norm_nonneg x
  · push Not at htr0
    set A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
    let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
    let b := eigenBasisSorted hS
    let Z : EuclideanSpace ℝ (Fin d) → ℝ := fun g ↦ ‖A.toEuclideanLin g‖ ^ 2
    have hZ_eq : ∀ g : EuclideanSpace ℝ (Fin d),
        Z g = ∑ i : Fin d, orderedEigenvalue S (i.val + 1) * ⟪b i, g⟫ ^ 2 := by
      intro g
      have hsq : Z g = quadForm S g := by
        simp only [Z, quadForm_def]
        have hAA : A * A = S := cfc_sqrt_mul_self hS
        have hsym : ∀ u v : EuclideanSpace ℝ (Fin d),
            ⟪A.toEuclideanLin u, v⟫ = ⟪u, A.toEuclideanLin v⟫ := fun u v ↦
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr (cfc_sqrt_posSemidef S).isHermitian) u v
        calc ‖A.toEuclideanLin g‖ ^ 2 = ⟪A.toEuclideanLin g, A.toEuclideanLin g⟫ :=
              (real_inner_self_eq_norm_sq _).symm
          _ = ⟪g, A.toEuclideanLin (A.toEuclideanLin g)⟫ := hsym g (A.toEuclideanLin g)
          _ = ⟪g, (A * A).toEuclideanLin g⟫ := by rw [toEuclideanLin_mul_apply]
          _ = ⟪g, S.toEuclideanLin g⟫ := by rw [hAA]
      rw [hsq, quadForm_def]
      have hg_exp : g = ∑ i : Fin d, ⟪b i, g⟫ • b i := by
        have h := (b.sum_repr g).symm
        simp_rw [b.repr_apply_apply] at h
        exact h
      have hSg : S.toEuclideanLin g =
          ∑ i : Fin d, (orderedEigenvalue S (i.val + 1) * ⟪b i, g⟫) • b i := by
        conv_lhs => rw [hg_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, eigenBasisSorted_apply hS i, smul_smul, mul_comm]
      rw [hSg, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, real_inner_comm g (b i)]
      ring
    let Φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun x ↦ ∑ i, x i • b i
    have hΦ_meas : Measurable Φ := by fun_prop
    have hmp : MeasurePreserving Φ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) γ :=
      ⟨hΦ_meas, (ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b).symm⟩
    let π := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)
    let Q : (Fin d → ℝ) → ℝ := fun y ↦ ∑ i : Fin d, orderedEigenvalue S (i.val + 1) * y i ^ 2
    have hZQ : ∀ y : Fin d → ℝ, Z (Φ y) = Q y := by
      intro y
      rw [hZ_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : ⟪b i, Φ y⟫ = y i := by
        simp only [Φ, inner_sum, inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hcoord]
    have hlaw_i : ∀ i : Fin d, π.map (fun y : Fin d → ℝ ↦ y i) = gaussianReal 0 1 := fun i ↦
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).map_eq
    have h2mom : ∀ i : Fin d, ∫ y, y i ^ 2 ∂π = 1 := by
      intro i
      have h1 : ∫ y, y i ^ 2 ∂π = ∫ r : ℝ, r ^ 2 ∂(gaussianReal 0 1) := by
        rw [← hlaw_i i, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
      rw [h1, TauCeti.Probability.integral_sq_gaussianReal]
      simp
    have h4mom : ∀ i : Fin d, ∫ y, y i ^ 4 ∂π = 3 := by
      intro i
      have h1 : ∫ y, y i ^ 4 ∂π = ∫ r : ℝ, r ^ 4 ∂(gaussianReal 0 1) := by
        rw [← hlaw_i i, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
      have h2 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
      simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h2
      rw [h1, h2]
    have hi_sq_int : ∀ i : Fin d, Integrable (fun y : Fin d → ℝ ↦ y i ^ 2) π := by
      intro i
      have hbase : Integrable (fun r : ℝ ↦ r ^ 2) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
      rw [← hlaw_i i] at hbase
      exact (integrable_map_measure (continuous_id.pow 2).aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp hbase
    have hcross : ∀ i j : Fin d, i ≠ j → ∫ y, y i ^ 2 * y j ^ 2 ∂π = 1 := by
      intro i j hij
      have hind : IndepFun (fun y : Fin d → ℝ ↦ y i ^ 2) (fun y : Fin d → ℝ ↦ y j ^ 2) π :=
        ((iIndepFun_pi (fun _ ↦ aemeasurable_id)).indepFun hij).comp
          (measurable_id.pow_const 2) (measurable_id.pow_const 2)
      have hmul := hind.integral_mul_eq_mul_integral
        (hi_sq_int i).aestronglyMeasurable (hi_sq_int j).aestronglyMeasurable
      dsimp only [Pi.mul_apply] at hmul
      rw [hmul, h2mom i, h2mom j, one_mul]
    have hQ_int : Integrable Q π :=
      integrable_sum_finset Finset.univ _ fun i _ ↦ (hi_sq_int i).const_mul _
    have hEQ : ∫ y, Q y ∂π = S.trace := by
      rw [integral_sum_finset Finset.univ _ fun i _ ↦ (hi_sq_int i).const_mul _]
      simp_rw [integral_const_mul, h2mom, mul_one]
      exact sum_orderedEigenvalue_eq_trace hS.isHermitian
    have hij_int : ∀ i j : Fin d,
        Integrable (fun y : Fin d → ℝ ↦
          (orderedEigenvalue S (i.val + 1) * orderedEigenvalue S (j.val + 1)) *
            (y i ^ 2 * y j ^ 2)) π := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have h4_norm : Integrable (fun r : ℝ ↦ ‖r‖ ^ 4) (gaussianReal 0 1) :=
          (memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top).integrable_norm_pow (by norm_num)
        have h4_real : Integrable (fun r : ℝ ↦ r ^ 4) (gaussianReal 0 1) := by
          refine h4_norm.congr (.of_forall fun r ↦ ?_)
          dsimp only
          have hsq : r ^ 4 = (r ^ 2) ^ 2 := by ring
          have habs : ‖r‖ ^ 4 = (|r| ^ 2) ^ 2 := by rw [Real.norm_eq_abs]; ring
          rw [hsq, habs, sq_abs]
        rw [← hlaw_i i] at h4_real
        have h4_pow : Integrable (fun y : Fin d → ℝ ↦ y i ^ 4) π :=
          (integrable_map_measure (continuous_id.pow 4).aestronglyMeasurable
            (measurable_pi_apply i).aemeasurable).mp h4_real
        have h4 : Integrable (fun y : Fin d → ℝ ↦ y i ^ 2 * y i ^ 2) π :=
          h4_pow.congr (.of_forall fun y ↦ by ring)
        exact h4.const_mul _
      · have hind : IndepFun (fun y : Fin d → ℝ ↦ y i ^ 2) (fun y : Fin d → ℝ ↦ y j ^ 2) π :=
          ((iIndepFun_pi (fun _ ↦ aemeasurable_id)).indepFun hij).comp
            (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        exact (hind.integrable_mul (hi_sq_int i) (hi_sq_int j)).const_mul _
    have hQ_memLp : MemLp Q 2 π := by
      refine (memLp_two_iff_integrable_sq hQ_int.aestronglyMeasurable).mpr ?_
      have hsq_eq : (fun y : Fin d → ℝ ↦ Q y ^ 2) = fun y ↦
          ∑ i : Fin d, ∑ j : Fin d,
            (orderedEigenvalue S (i.val + 1) * orderedEigenvalue S (j.val + 1)) *
              (y i ^ 2 * y j ^ 2) := by
        ext y
        simp only [Q, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsq_eq]
      exact integrable_sum_finset Finset.univ _ fun i _ ↦
        integrable_sum_finset Finset.univ _ fun j _ ↦ hij_int i j
    have hEQ2_le : ∫ y, Q y ^ 2 ∂π ≤ 3 * S.trace ^ 2 := by
      have hsq_eq : (fun y : Fin d → ℝ ↦ Q y ^ 2) = fun y ↦
          ∑ i : Fin d, ∑ j : Fin d,
            (orderedEigenvalue S (i.val + 1) * orderedEigenvalue S (j.val + 1)) *
              (y i ^ 2 * y j ^ 2) := by
        ext y
        simp only [Q, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsq_eq, integral_sum_finset Finset.univ _ fun i _ ↦
        integrable_sum_finset Finset.univ _ fun j _ ↦ hij_int i j]
      have hterm_le : ∀ i : Fin d,
          (∫ y, ∑ j : Fin d, (orderedEigenvalue S (i.val + 1) * orderedEigenvalue S (j.val + 1)) *
            (y i ^ 2 * y j ^ 2) ∂π) ≤
          3 * orderedEigenvalue S (i.val + 1) *
            (∑ j : Fin d, orderedEigenvalue S (j.val + 1)) := by
        intro i
        rw [integral_sum_finset Finset.univ _ fun j _ ↦ hij_int i j, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [integral_const_mul]
        have hlam_nn : 0 ≤ orderedEigenvalue S (i.val + 1) * orderedEigenvalue S (j.val + 1) :=
          mul_nonneg (orderedEigenvalue_nonneg hS _) (orderedEigenvalue_nonneg hS _)
        by_cases hij : i = j
        · subst hij
          have h4 : ∫ y : Fin d → ℝ, y i ^ 2 * y i ^ 2 ∂π = 3 := by
            have heq4 : (fun y : Fin d → ℝ ↦ y i ^ 2 * y i ^ 2) = fun y ↦ y i ^ 4 := by
              ext y; ring
            rw [heq4, h4mom i]
          rw [h4]
          linarith
        · rw [hcross i j hij, mul_one]
          nlinarith
      have hsum_lam : ∑ i : Fin d, orderedEigenvalue S (i.val + 1) = S.trace :=
        sum_orderedEigenvalue_eq_trace hS.isHermitian
      calc ∑ i : Fin d, ∫ y, ∑ j : Fin d,
            (orderedEigenvalue S (i.val + 1) * orderedEigenvalue S (j.val + 1)) *
              (y i ^ 2 * y j ^ 2) ∂π
          ≤ ∑ i : Fin d, 3 * orderedEigenvalue S (i.val + 1) *
              (∑ j : Fin d, orderedEigenvalue S (j.val + 1)) := Finset.sum_le_sum
                fun i _ ↦ hterm_le i
        _ = 3 * (∑ i : Fin d, orderedEigenvalue S (i.val + 1)) *
              (∑ j : Fin d, orderedEigenvalue S (j.val + 1)) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
        _ = 3 * S.trace ^ 2 := by rw [hsum_lam]; ring
    have hpz := paley_zygmund_ge hQ_memLp
      (.of_forall fun y ↦ Finset.sum_nonneg fun i _ ↦
        mul_nonneg (orderedEigenvalue_nonneg hS _) (sq_nonneg _))
      (by rw [hEQ]; exact htr0) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hEQ2_pos : 0 < ∫ y, Q y ^ 2 ∂π :=
      integral_sq_pos_of_integral_pos hQ_memLp (by rw [hEQ]; exact htr0)
    have hpz_ge : (1 / 12 : ℝ) ≤ π.real {y | (1 / 2) * S.trace ≤ Q y} := by
      have h1 : (1 / 12 : ℝ) * (∫ y, Q y ^ 2 ∂π) ≤ (1 - 1 / 2) ^ 2 * (∫ y, Q y ∂π) ^ 2 := by
        rw [hEQ]
        nlinarith [sq_pos_of_pos htr0]
      have h2 : (1 / 12 : ℝ) ≤ ((1 - 1 / 2) ^ 2 * (∫ y, Q y ∂π) ^ 2) / (∫ y, Q y ^ 2 ∂π) := by
        rwa [le_div_iff₀ hEQ2_pos]
      rw [hEQ] at h2 hpz
      exact h2.trans hpz
    rw [unitBall_def, gaussianMeanWidth_image_sqrt_eq
      (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)),
      TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
      integral_map (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable.aemeasurable
        (lipschitzWith_supportNorm_of_subset_closedBall zero_le_one
          (subset_refl _)).continuous.aestronglyMeasurable]
    simp_rw [← unitBall_def, supportNorm_unitBall_eq_norm]
    have hlip : LipschitzWith ⟨opNorm A, opNorm_nonneg A⟩
        (fun g : EuclideanSpace ℝ (Fin d) ↦ ‖A.toEuclideanLin g‖) := by
      refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
      calc dist ‖A.toEuclideanLin u‖ ‖A.toEuclideanLin v‖
          ≤ dist (A.toEuclideanLin u) (A.toEuclideanLin v) := dist_norm_norm_le _ _
        _ ≤ opNorm A * dist u v := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).lipschitzWith.dist_le_mul u v
    have hchg_γ : ∫ g, ‖A.toEuclideanLin g‖ ∂γ = ∫ y, ‖A.toEuclideanLin (Φ y)‖ ∂π := by
      dsimp only [γ, π]
      rw [ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b,
        integral_map hΦ_meas.aemeasurable hlip.continuous.aestronglyMeasurable]
    change 1 / (12 * Real.sqrt 2) * Real.sqrt S.trace ≤ ∫ g, ‖A.toEuclideanLin g‖ ∂γ
    rw [hchg_γ]
    set E : Set (Fin d → ℝ) := {y | (1 / 2) * S.trace ≤ Q y}
    have hE_meas : MeasurableSet E := (isClosed_le continuous_const (by fun_prop)).measurableSet
    have hint_norm : Integrable (fun y : Fin d → ℝ ↦ ‖A.toEuclideanLin (Φ y)‖) π := by
      have hmem : Integrable (fun g ↦ ‖A.toEuclideanLin g‖) γ :=
        (memLp_two_stdGaussian_of_lipschitzWith hlip).integrable one_le_two
      exact (hmp.integrable_comp hlip.continuous.aestronglyMeasurable).mpr hmem
    have hset_ge : (1 / Real.sqrt 2) * Real.sqrt S.trace * π.real E ≤
        ∫ y in E, ‖A.toEuclideanLin (Φ y)‖ ∂π := by
      calc (1 / Real.sqrt 2) * Real.sqrt S.trace * π.real E
          = ∫ _y in E, ((1 / Real.sqrt 2) * Real.sqrt S.trace) ∂π := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in E, ‖A.toEuclideanLin (Φ y)‖ ∂π := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top π E))
              hint_norm.integrableOn hE_meas fun y hy ↦ ?_
            simp only [E, Set.mem_ofPred_eq] at hy
            have hsq_ge : ((1 / Real.sqrt 2) * Real.sqrt S.trace) ^ 2 ≤
                ‖A.toEuclideanLin (Φ y)‖ ^ 2 := by
              have hqy : Z (Φ y) = Q y := hZQ y
              simp only [Z] at hqy
              rw [hqy, mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num),
                Real.sq_sqrt htr0.le]
              linarith
            nlinarith [norm_nonneg (A.toEuclideanLin (Φ y))]
    have hfull_ge : ∫ y in E, ‖A.toEuclideanLin (Φ y)‖ ∂π ≤
        ∫ y, ‖A.toEuclideanLin (Φ y)‖ ∂π :=
      setIntegral_le_integral hint_norm (.of_forall fun _ ↦ norm_nonneg _)
    calc (1 / (12 * Real.sqrt 2)) * Real.sqrt S.trace
        = (1 / Real.sqrt 2) * Real.sqrt S.trace * (1 / 12) := by ring
      _ ≤ (1 / Real.sqrt 2) * Real.sqrt S.trace * π.real E := by gcongr
      _ ≤ ∫ y in E, ‖A.toEuclideanLin (Φ y)‖ ∂π := hset_ge
      _ ≤ ∫ y, ‖A.toEuclideanLin (Φ y)‖ ∂π := hfull_ge

lemma measureReal_multivariateGaussian_norm_gt_le {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).real {x | 3 * Real.sqrt S.trace < ‖x‖} ≤ Real.exp (-2) := by
  set A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := stdGaussian (EuclideanSpace ℝ (Fin d))
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun g ↦ ‖A.toEuclideanLin g‖
  have hlip : LipschitzWith ⟨opNorm A, opNorm_nonneg A⟩ f := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    calc dist (f u) (f v) ≤ dist (A.toEuclideanLin u) (A.toEuclideanLin v) := dist_norm_norm_le _ _
      _ ≤ opNorm A * dist u v := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).lipschitzWith.dist_le_mul u v
  have hf_memLp : MemLp f 2 γ := memLp_two_stdGaussian_of_lipschitzWith hlip
  have hEf2 : ∫ g, f g ^ 2 ∂γ = S.trace := by
    have hAA : A * A = S := cfc_sqrt_mul_self hS
    have hsym : ∀ u v : EuclideanSpace ℝ (Fin d),
        ⟪A.toEuclideanLin u, v⟫ = ⟪u, A.toEuclideanLin v⟫ := fun u v ↦
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (cfc_sqrt_posSemidef S).isHermitian) u v
    have heq : (fun g ↦ f g ^ 2) = fun g ↦ quadForm S g := by
      ext g
      simp only [f, quadForm_def]
      calc ‖A.toEuclideanLin g‖ ^ 2 = ⟪A.toEuclideanLin g, A.toEuclideanLin g⟫ :=
            (real_inner_self_eq_norm_sq _).symm
        _ = ⟪g, A.toEuclideanLin (A.toEuclideanLin g)⟫ := hsym g (A.toEuclideanLin g)
        _ = ⟪g, (A * A).toEuclideanLin g⟫ := by rw [toEuclideanLin_mul_apply]
        _ = ⟪g, S.toEuclideanLin g⟫ := by rw [hAA]
    rw [heq]
    let b := eigenBasisSorted hS
    let Φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun x ↦ ∑ i, x i • b i
    have hΦ_meas : Measurable Φ := by fun_prop
    have hq_meas : Measurable (quadForm S) := by
      have heq_q : quadForm S = fun u ↦ ⟪u, S.toEuclideanLin u⟫ := funext fun u ↦ quadForm_def S u
      rw [heq_q]
      exact (continuous_id.inner (S.toEuclideanLin.continuous_of_finiteDimensional)).measurable
    have hchg_γ : ∫ g, quadForm S g ∂γ = ∫ y, quadForm S (Φ y) ∂(Measure.pi fun _ : Fin d ↦
        gaussianReal 0 1) := by
      dsimp only [γ]
      rw [ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis b,
        integral_map hΦ_meas.aemeasurable hq_meas.aestronglyMeasurable]
    rw [hchg_γ]
    have hq_coord : ∀ y : Fin d → ℝ,
        quadForm S (Φ y) = ∑ i : Fin d, orderedEigenvalue S (i.val + 1) * y i ^ 2 := by
      intro y
      rw [quadForm_def]
      have hg_exp : Φ y = ∑ i : Fin d, y i • b i := rfl
      have hSg : S.toEuclideanLin (Φ y) =
          ∑ i : Fin d, (orderedEigenvalue S (i.val + 1) * y i) • b i := by
        conv_lhs => rw [hg_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, eigenBasisSorted_apply hS i, smul_smul, mul_comm]
      rw [hSg, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, real_inner_comm]
      have hcoord : ⟪b i, Φ y⟫ = y i := by
        simp only [Φ, inner_sum, inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hcoord]
      ring
    simp_rw [hq_coord]
    let π := Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)
    have hlaw_i : ∀ i : Fin d, π.map (fun y : Fin d → ℝ ↦ y i) = gaussianReal 0 1 := fun i ↦
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).map_eq
    have h2mom : ∀ i : Fin d, ∫ y, y i ^ 2 ∂π = 1 := by
      intro i
      have h1 : ∫ y, y i ^ 2 ∂π = ∫ r : ℝ, r ^ 2 ∂(gaussianReal 0 1) := by
        rw [← hlaw_i i, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
      rw [h1, TauCeti.Probability.integral_sq_gaussianReal]
      simp
    have hi_sq_int : ∀ i : Fin d, Integrable (fun y : Fin d → ℝ ↦ y i ^ 2) π := by
      intro i
      have hbase : Integrable (fun r : ℝ ↦ r ^ 2) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
      rw [← hlaw_i i] at hbase
      exact (integrable_map_measure (continuous_id.pow 2).aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp hbase
    rw [integral_sum_finset Finset.univ _ fun i _ ↦ (hi_sq_int i).const_mul _]
    simp_rw [integral_const_mul, h2mom, mul_one]
    exact sum_orderedEigenvalue_eq_trace hS.isHermitian
  by_cases htr0 : S.trace ≤ 0
  · have htr_eq : S.trace = 0 := le_antisymm htr0 hS.trace_nonneg
    have hfg0 : ∀ᵐ g ∂γ, f g = 0 := by
      have hint0 : ∫ g, f g ^ 2 ∂γ = 0 := hEf2.trans htr_eq
      have hae : (fun g ↦ f g ^ 2) =ᵐ[γ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
          (hf_memLp.integrable_sq)).mp hint0
      filter_upwards [hae] with g hg
      exact sq_eq_zero_iff.mp hg
    have hemp_ae : γ {g | 0 < f g} = 0 := by
      rw [ae_iff] at hfg0
      have hsub : {g | 0 < f g} ⊆ {g | ¬ f g = 0} := fun g hg ↦ ne_of_gt hg
      exact measure_mono_null hsub hfg0
    have hemp : {x : EuclideanSpace ℝ (Fin d) | 3 * Real.sqrt S.trace < ‖x‖} =
        {x | 0 < ‖x‖} := by
      rw [htr_eq, Real.sqrt_zero, mul_zero]
    have hopen0 : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 0 < ‖x‖} :=
      (isOpen_lt (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
        continuous_norm).measurableSet
    rw [hemp, TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
      measureReal_def, Measure.map_apply (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable
        hopen0]
    have hpre0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) A) ⁻¹' {x | 0 < ‖x‖} = {g | 0 < f g} := rfl
    rw [hpre0, hemp_ae, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · push Not at htr0
    have hEf_le : ∫ g, f g ∂γ ≤ Real.sqrt S.trace := by
      have hvar : 0 ≤ Var[f; γ] := variance_nonneg f γ
      rw [variance_eq_sub hf_memLp] at hvar
      change 0 ≤ (∫ g, f g ^ 2 ∂γ) - (∫ g, f g ∂γ) ^ 2 at hvar
      have hnn : 0 ≤ ∫ g, f g ∂γ := integral_nonneg fun _ ↦ norm_nonneg _
      have hsq : (∫ g, f g ∂γ) ^ 2 ≤ Real.sqrt S.trace ^ 2 := by
        rw [Real.sq_sqrt htr0.le]
        linarith
      nlinarith [Real.sqrt_nonneg S.trace]
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      have : S.trace = 0 := by simp [Matrix.trace]
      linarith
    have hopS_le_tr : opNorm S ≤ S.trace := by
      rw [← orderedEigenvalue_one_eq_opNorm hd_pos hS, ← sum_orderedEigenvalue_eq_trace
        hS.isHermitian]
      exact Finset.single_le_sum (fun i _ ↦ orderedEigenvalue_nonneg hS (i.1 + 1))
        (Finset.mem_univ (⟨0, hd_pos⟩ : Fin d))
    have hopA_sq_le : opNorm A ^ 2 ≤ S.trace := by
      have hopA_le : opNorm A ≤ Real.sqrt S.trace := by
        refine opNorm_le_of_forall_quadForm (cfc_sqrt_posSemidef S).isHermitian
          (Real.sqrt_nonneg S.trace) fun u hu ↦ ?_
        rw [mem_unitSphere_iff] at hu
        have hsq : quadForm A u ^ 2 ≤ S.trace := by
          have h1 : |quadForm A u| ≤ ‖u‖ * ‖A.toEuclideanLin u‖ := by
            rw [quadForm_def]
            exact abs_real_inner_le_norm u (A.toEuclideanLin u)
          rw [hu, one_mul] at h1
          have h2 : ‖A.toEuclideanLin u‖ ^ 2 = quadForm S u := by
            simp only [quadForm_def]
            have hAA : A * A = S := cfc_sqrt_mul_self hS
            have hsym : ∀ x y, ⟪A.toEuclideanLin x, y⟫ = ⟪x, A.toEuclideanLin y⟫ :=
              fun x y ↦ (Matrix.isSymmetric_toEuclideanLin_iff.mpr
                (cfc_sqrt_posSemidef S).isHermitian) x y
            calc ‖A.toEuclideanLin u‖ ^ 2 = ⟪A.toEuclideanLin u, A.toEuclideanLin u⟫ :=
                  (real_inner_self_eq_norm_sq _).symm
              _ = ⟪u, A.toEuclideanLin (A.toEuclideanLin u)⟫ := hsym u (A.toEuclideanLin u)
              _ = ⟪u, (A * A).toEuclideanLin u⟫ := by rw [toEuclideanLin_mul_apply]
              _ = ⟪u, S.toEuclideanLin u⟫ := by rw [hAA]
          have h3 : quadForm S u ≤ opNorm S := by
            have h := abs_inner_toEuclideanLin_le_opNorm S u u
            rw [hu, mul_one, mul_one, ← quadForm_def] at h
            exact (le_abs_self _).trans h
          calc quadForm A u ^ 2 = |quadForm A u| ^ 2 := (sq_abs _).symm
            _ ≤ ‖A.toEuclideanLin u‖ ^ 2 := by gcongr
            _ = quadForm S u := h2
            _ ≤ opNorm S := h3
            _ ≤ S.trace := hopS_le_tr
        have hnn : 0 ≤ quadForm A u := quadForm_nonneg_of_posSemidef (cfc_sqrt_posSemidef S) u
        rw [abs_of_nonneg hnn]
        have hsq' : quadForm A u ^ 2 ≤ Real.sqrt S.trace ^ 2 := by
          rw [Real.sq_sqrt htr0.le]; exact hsq
        nlinarith [Real.sqrt_nonneg S.trace]
      calc opNorm A ^ 2 ≤ Real.sqrt S.trace ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (opNorm_nonneg A), abs_of_nonneg (Real.sqrt_nonneg S.trace)]
            exact hopA_le)
        _ = S.trace := Real.sq_sqrt htr0.le
    have hopen_gt : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 3 * Real.sqrt S.trace < ‖x‖} :=
      (isOpen_lt (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦
        3 * Real.sqrt S.trace) continuous_norm).measurableSet
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S, measureReal_def,
      Measure.map_apply (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable hopen_gt,
      ← measureReal_def]
    have hsub_ev : (Matrix.toEuclideanCLM (𝕜 := ℝ) A) ⁻¹' {x | 3 * Real.sqrt S.trace < ‖x‖} ⊆
        {g | 2 * Real.sqrt S.trace ≤ f g - ∫ y, f y ∂γ} := by
      intro g hg
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, f] at hg ⊢
      change 3 * Real.sqrt S.trace < ‖A.toEuclideanLin g‖ at hg
      linarith
    have hconc := measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip
      (by positivity : 0 ≤ 2 * Real.sqrt S.trace)
    have hA_ne : opNorm A ≠ 0 := by
      intro h0
      have hclm0 : Matrix.toEuclideanCLM (𝕜 := ℝ) A = 0 :=
        norm_eq_zero.mp ((opNorm_def A).symm.trans h0)
      have hA0 : A = 0 := by
        ext i j
        have h1 := congr_arg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
          (f (PiLp.single 2 j 1)).ofLp i) hclm0
        change (∑ k : Fin d, A i k * (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin d)).ofLp k) =
          0 at h1
        rw [Finset.sum_eq_single j] at h1
        · simpa [PiLp.single_apply] using h1
        · intro k _ hkj; simp [hkj]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hmul : A * A = S := cfc_sqrt_mul_self hS
      have hS0 : S = 0 := by rw [← hmul, hA0, zero_mul]
      rw [hS0, Matrix.trace_zero] at htr0
      exact lt_irrefl 0 htr0
    have hA_pos : 0 < opNorm A := lt_of_le_of_ne (opNorm_nonneg A) (Ne.symm hA_ne)
    have hexp_le : Real.exp (-(2 * Real.sqrt S.trace) ^ 2 / (2 * (opNorm A : ℝ) ^ 2)) ≤
        Real.exp (-2) := by
      refine Real.exp_le_exp.mpr ?_
      have hden_pos : 0 < 2 * opNorm A ^ 2 := by positivity
      rw [div_le_iff₀ hden_pos]
      have hnum : -(2 * Real.sqrt S.trace) ^ 2 = -4 * S.trace := by
        rw [mul_pow, Real.sq_sqrt htr0.le]; ring
      rw [hnum]
      nlinarith
    exact (measureReal_mono hsub_ev).trans (hconc.trans hexp_le)

end Papers.arxiv_2402_08288
