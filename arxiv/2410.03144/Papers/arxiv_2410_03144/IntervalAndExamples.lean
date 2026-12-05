module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Pasupathi, "Box dimension of fractal
   functions on attractors", arXiv:2410.03144 (v1), https://arxiv.org/abs/2410.03144. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03144.CubeBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Box-Dimension Bounds on Equally Spaced Interval Partitions (Theorem 4.4 and Corollary 4.2)

This module formalizes Theorem 4.4 (`\label{912thm111}`) and Corollary 4.2 of R. Pasupathi,
*"Box dimension of fractal functions on attractors"* (`arXiv:2410.03144v1`), under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2410.03144».scaleMinInf`, `Papers.«arxiv-2410.03144».scaleMinInfSum`:
  minimum pointwise vertical scaling magnitude $\|s_i\|_0 = \inf_{x \in K} |s_i(x)|$ and
  sum $\gamma_0 = \sum_{i \in \iota} \|s_i\|_0$.
- `Papers.«arxiv-2410.03144».boxDim_uniformInterval_fifGraph_bounds`,
  `Papers.«arxiv-2410.03144».boxDim_uniformInterval_fractalInterpFun_bounds`:
  Theorem 4.4 (`\label{912thm111}`), proving
  $1 + \log_N(\gamma_0) \le \underline{\dim}_{\mathrm{B}}(G_{f^*}) \le
  \overline{\dim}_{\mathrm{B}}(G_{f^*}) \le 1 + \log_N(\gamma)$ for equally spaced interval
  partitions when $s_i, q_i \in \mathcal{C}^\eta(K)$, $\gamma_0 > N^{1 - \eta}$, and
  $N(r) / (N^{2 - \eta})^r \to \infty$.
- `Papers.«arxiv-2410.03144».boxDim_uniformInterval_fifGraph_of_bv`,
  `Papers.«arxiv-2410.03144».boxDim_uniformInterval_fractalInterpFun_of_bv`:
  Corollary 4.2 for continuous bounded-variation scaling and offset functions on equally spaced
  interval partitions with non-collinear interpolation points.

## Source correspondence

- `arXiv:2410.03144v1`, Section 4, Theorem 4.4 (`\label{912thm111}`, `boxdimfifa.tex`,
  lines 543–584): `scaleMinInf`, `scaleMinInfSum`, `boxDim_uniformInterval_fifGraph_bounds`,
  `boxDim_uniformInterval_fractalInterpFun_bounds`.
- `arXiv:2410.03144v1`, Section 4, Corollary 4.2 (`boxdimfifa.tex`, lines 586–604):
  `boxDim_uniformInterval_fifGraph_of_bv`, `boxDim_uniformInterval_fractalInterpFun_of_bv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_03144

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped CubeGridScopes ENNReal NNReal Topology

/-! ### Minimum Vertical Scaling Magnitude and 1D Interval Box-Covering Bounds -/

section MinScaleAndIntervalCovering

/-- Minimum pointwise magnitude $\|g\|_0 := \inf_{x \in K} |g(x)|$ of $g \in C(K, \mathbb{R})$. -/
@[expose] noncomputable def scaleMinInf {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    (g : C(K, ℝ)) : ℝ :=
  sInf (Set.range fun x : K ↦ |g x|)

lemma scaleMinInf_def {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} (g : C(K, ℝ)) :
    scaleMinInf g = sInf (Set.range fun x : K ↦ |g x|) := rfl

lemma scaleMinInf_nonneg {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} (g : C(K, ℝ)) :
    0 ≤ scaleMinInf g :=
  Real.sInf_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _)

lemma scaleMinInf_le_abs {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K]
    (g : C(K, ℝ)) (x : K) :
    scaleMinInf g ≤ |g x| :=
  csInf_le (isCompact_range (continuous_abs.comp g.continuous)).bddBelow (Set.mem_range_self x)

lemma scaleMinInf_le_norm {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K]
    [Nonempty K] (g : C(K, ℝ)) :
    scaleMinInf g ≤ ‖g‖ := by
  obtain ⟨x₀⟩ := ‹Nonempty K›
  exact (scaleMinInf_le_abs g x₀).trans
    (by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x₀)

lemma scaleMinInf_eq_abs_of_const {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} [Nonempty K]
    {g : C(K, ℝ)} {c : ℝ} (hg : ∀ x : K, g x = c) :
    scaleMinInf g = |c| := by
  have hr : (Set.range fun x : K ↦ |g x|) = {|c|} := by
    ext t; simp [hg]
  rw [scaleMinInf_def, hr, csInf_singleton]

lemma scaleMinInf_eq_of_const_nonneg {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} [Nonempty K]
    {g : C(K, ℝ)} {c : ℝ} (hc : 0 ≤ c) (hg : ∀ x : K, g x = c) :
    scaleMinInf g = c :=
  (scaleMinInf_eq_abs_of_const hg).trans (abs_of_nonneg hc)

/-- Total minimum vertical scaling sum $\gamma_0 := \sum_{i \in \iota} \|s_i\|_0$. -/
@[expose] noncomputable def scaleMinInfSum {m : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} (s : ι → C(K, ℝ)) : ℝ :=
  ∑ i : ι, scaleMinInf (s i)

lemma scaleMinInfSum_def {m : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} (s : ι → C(K, ℝ)) :
    scaleMinInfSum s = ∑ i : ι, scaleMinInf (s i) := rfl

lemma scaleMinInfSum_nonneg {m : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} (s : ι → C(K, ℝ)) :
    0 ≤ scaleMinInfSum s :=
  Finset.sum_nonneg fun i _ ↦ scaleMinInf_nonneg (s i)

lemma scaleMinInfSum_le_scaleNormSum {m : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K] [Nonempty K] (s : ι → C(K, ℝ)) :
    scaleMinInfSum s ≤ scaleNormSum s :=
  Finset.sum_le_sum fun i _ ↦ scaleMinInf_le_norm (s i)

lemma scaleWeightSumAffine0_le_scaleMinInfSum {m : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} [Nonempty K] (s q : ι → C(K, ℝ)) :
    scaleWeightSumAffine0 s q ≤ scaleMinInfSum s := by
  classical
  rw [scaleWeightSumAffine0_def, scaleMinInfSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h : IsConstMap (s i) ∧ IsAffineOnK K (q i)
  · rcases h.1 with ⟨c, hc⟩
    rw [scaleWeightAffine0_eq_abs_of_const hc h.2, scaleMinInf_eq_abs_of_const hc]
  · rw [scaleWeightAffine0_eq_zero_of_not s q i h]
    exact scaleMinInf_nonneg (s i)

lemma scaleWeightSumConcave0_le_scaleMinInfSum {m : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} [Nonempty K] (s q : ι → C(K, ℝ)) :
    scaleWeightSumConcave0 s q ≤ scaleMinInfSum s := by
  classical
  rw [scaleWeightSumConcave0_def, scaleMinInfSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h : (IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsConcaveOnK K (q i)
  · rcases h.1.1 with ⟨c, hc⟩
    have hc0 : 0 ≤ c := hc (Classical.arbitrary K) ▸ h.1.2 (Classical.arbitrary K)
    rw [scaleWeightConcave0_eq_of_const hc0 hc h.2, scaleMinInf_eq_of_const_nonneg hc0 hc]
  · rw [scaleWeightConcave0_eq_zero_of_not s q i h]
    exact scaleMinInf_nonneg (s i)

lemma scaleWeightSumConvex0_le_scaleMinInfSum {m : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} [Nonempty K] (s q : ι → C(K, ℝ)) :
    scaleWeightSumConvex0 s q ≤ scaleMinInfSum s := by
  classical
  rw [scaleWeightSumConvex0_def, scaleMinInfSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h : (IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsConvexOnK K (q i)
  · rcases h.1.1 with ⟨c, hc⟩
    have hc0 : 0 ≤ c := hc (Classical.arbitrary K) ▸ h.1.2 (Classical.arbitrary K)
    rw [scaleWeightConvex0_eq_of_const hc0 hc h.2, scaleMinInf_eq_of_const_nonneg hc0 hc]
  · rw [scaleWeightConvex0_eq_zero_of_not s q i h]
    exact scaleMinInf_nonneg (s i)

private lemma oscOnPiece_cons_fif_ge {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K] (hK : IsCompact K) (hK_ne : K.Nonempty)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hlc : ∀ i : ι, Continuous (l i)) (hcov : (⋃ i : ι, l i '' K) = K)
    {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K),
      fStar ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = s i x * fStar x + q i x)
    (i : ι) (w : Dynamics.Word ι) :
    scaleMinInf (s i) * oscOnPiece K l w fStar - ‖fStar‖ * oscOnPiece K l w (s i) -
      oscOnPiece K l w (q i) ≤ oscOnPiece K l (i :: w) fStar := by
  have hlK : ∀ j : ι, MapsTo (l j) K K := mapsTo_of_iUnion_image_eq hcov
  rcases exists_mem_ifsCellSub_oscOnPiece_eq hK hK_ne hlc hlK w fStar.continuous with
    ⟨ymin, hymin, ymax, hymax, _, _, hosc_w⟩
  have hmem_max : ⟨l i ymax.1, hlK i ymax.2⟩ ∈ ifsCellSub K l (i :: w) := by
    rw [mem_ifsCellSub_iff, Dynamics.ifsCell_cons]
    exact ⟨ymax.1, mem_ifsCellSub_iff.mp hymax, rfl⟩
  have hmem_min : ⟨l i ymin.1, hlK i ymin.2⟩ ∈ ifsCellSub K l (i :: w) := by
    rw [mem_ifsCellSub_iff, Dynamics.ifsCell_cons]
    exact ⟨ymin.1, hymin, rfl⟩
  have hle_piece := abs_sub_le_oscOnPiece hK hlc hlK fStar.continuous hmem_max hmem_min
  rw [hf i ymax, hf i ymin] at hle_piece
  have hid : (s i ymax * fStar ymax + q i ymax) - (s i ymin * fStar ymin + q i ymin) =
      s i ymax * (fStar ymax - fStar ymin) +
        ((s i ymax - s i ymin) * fStar ymin + (q i ymax - q i ymin)) := by ring
  have hrev : |s i ymax * (fStar ymax - fStar ymin)| -
      |(s i ymax - s i ymin) * fStar ymin + (q i ymax - q i ymin)| ≤
      |(s i ymax * fStar ymax + q i ymax) - (s i ymin * fStar ymin + q i ymin)| := by
    rw [hid]
    have htri := abs_add_le (s i ymax * (fStar ymax - fStar ymin) +
        ((s i ymax - s i ymin) * fStar ymin + (q i ymax - q i ymin)))
      (-((s i ymax - s i ymin) * fStar ymin + (q i ymax - q i ymin)))
    simp only [add_neg_cancel_right, abs_neg] at htri
    linarith
  have hterm1 : scaleMinInf (s i) * oscOnPiece K l w fStar ≤
      |s i ymax * (fStar ymax - fStar ymin)| := by
    rw [abs_mul, ← hosc_w, abs_of_nonneg (oscOnPiece_nonneg hK hK_ne hlc hlK w fStar.continuous)]
    exact mul_le_mul_of_nonneg_right (scaleMinInf_le_abs (s i) ymax)
      (oscOnPiece_nonneg hK hK_ne hlc hlK w fStar.continuous)
  have hterm2 : |(s i ymax - s i ymin) * fStar ymin + (q i ymax - q i ymin)| ≤
      ‖fStar‖ * oscOnPiece K l w (s i) + oscOnPiece K l w (q i) := by
    have hf_le : |fStar ymin| ≤ ‖fStar‖ := by
      simpa only [Real.norm_eq_abs] using fStar.norm_coe_le_norm ymin
    calc |(s i ymax - s i ymin) * fStar ymin + (q i ymax - q i ymin)|
        ≤ |s i ymax - s i ymin| * |fStar ymin| + |q i ymax - q i ymin| := by
          simpa only [abs_mul] using
            abs_add_le ((s i ymax - s i ymin) * fStar ymin) (q i ymax - q i ymin)
      _ ≤ oscOnPiece K l w (s i) * ‖fStar‖ + oscOnPiece K l w (q i) := add_le_add
          (mul_le_mul (abs_sub_le_oscOnPiece hK hlc hlK (s i).continuous hymax hymin) hf_le
            (abs_nonneg _) (oscOnPiece_nonneg hK hK_ne hlc hlK w (s i).continuous))
          (abs_sub_le_oscOnPiece hK hlc hlK (q i).continuous hymax hymin)
      _ = ‖fStar‖ * oscOnPiece K l w (s i) + oscOnPiece K l w (q i) := by ring
  linarith

private lemma totalOsc_succ_fif_ge {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K] (hK : IsCompact K) (hK_ne : K.Nonempty)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hlc : ∀ i : ι, Continuous (l i)) (hcov : (⋃ i : ι, l i '' K) = K)
    {r : ι → ℝ} (hΛ : 1 < ifsLambda r) {η : ℝ}
    {s q : ι → C(K, ℝ)} (hs_osc : ∀ i : ι, MemOscSpace K l r η (s i))
    (hq_osc : ∀ i : ι, MemOscSpace K l r η (q i)) {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K),
      fStar ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = s i x * fStar x + q i x)
    {k : ℕ} (hk : 1 ≤ k) :
    scaleMinInfSum s * totalOsc K l k fStar -
      (∑ i : ι, (‖fStar‖ * oscSeminorm K l r η (s i) + oscSeminorm K l r η (q i))) *
        (Fintype.card ι : ℝ) ^ k * (ifsLambda r) ^ (-(k : ℝ) * η) ≤
      totalOsc K l (k + 1) fStar := by
  rw [totalOsc_succ]
  calc scaleMinInfSum s * totalOsc K l k fStar -
        (∑ i : ι, (‖fStar‖ * oscSeminorm K l r η (s i) + oscSeminorm K l r η (q i))) *
          (Fintype.card ι : ℝ) ^ k * (ifsLambda r) ^ (-(k : ℝ) * η)
      ≤ scaleMinInfSum s * totalOsc K l k fStar -
          ∑ i : ι, (‖fStar‖ * totalOsc K l k (s i) + totalOsc K l k (q i)) := by
        refine sub_le_sub_left ?_ _
        have hrhs : (∑ i : ι, (‖fStar‖ * oscSeminorm K l r η (s i) + oscSeminorm K l r η (q i))) *
            (Fintype.card ι : ℝ) ^ k * (ifsLambda r) ^ (-(k : ℝ) * η) =
            ∑ i : ι, (‖fStar‖ * oscSeminorm K l r η (s i) + oscSeminorm K l r η (q i)) *
              (Fintype.card ι : ℝ) ^ k * (ifsLambda r) ^ (-(k : ℝ) * η) := by
          simp only [Finset.sum_mul]
        rw [hrhs]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc ‖fStar‖ * totalOsc K l k (s i) + totalOsc K l k (q i)
            ≤ ‖fStar‖ * (oscSeminorm K l r η (s i) * (Fintype.card ι : ℝ) ^ k *
                (ifsLambda r) ^ (-(k : ℝ) * η)) +
              oscSeminorm K l r η (q i) * (Fintype.card ι : ℝ) ^ k *
                (ifsLambda r) ^ (-(k : ℝ) * η) :=
              add_le_add (mul_le_mul_of_nonneg_left ((hs_osc i).totalOsc_le_card_mul hΛ hk)
                (norm_nonneg fStar)) ((hq_osc i).totalOsc_le_card_mul hΛ hk)
          _ = (‖fStar‖ * oscSeminorm K l r η (s i) + oscSeminorm K l r η (q i)) *
                (Fintype.card ι : ℝ) ^ k * (ifsLambda r) ^ (-(k : ℝ) * η) := by ring
    _ = ∑ i : ι, (scaleMinInf (s i) * totalOsc K l k fStar -
          ‖fStar‖ * totalOsc K l k (s i) - totalOsc K l k (q i)) := by
        simp only [scaleMinInfSum_def, Finset.sum_mul, Finset.sum_sub_distrib,
          Finset.sum_add_distrib]
        ring
    _ = ∑ i : ι, ∑ w ∈ Dynamics.wordsOfLengthFinset ι k,
          (scaleMinInf (s i) * oscOnPiece K l w fStar -
            ‖fStar‖ * oscOnPiece K l w (s i) - oscOnPiece K l w (q i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [totalOsc_def, Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ i : ι, ∑ w ∈ Dynamics.wordsOfLengthFinset ι k, oscOnPiece K l (i :: w) fStar :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun w _ ↦
          oscOnPiece_cons_fif_ge hK hK_ne hlc hcov hf i w

private lemma diam_cubeBox_dim_one (G : CubeGrid 1) :
    Metric.diam (cubeBox G) = cubeSideLength G 0 := by
  refine le_antisymm
    (Metric.diam_le_of_forall_dist_le (cubeSideLength_pos G 0).le fun x hx y hy ↦ ?_) ?_
  · have hsq : dist x y ^ 2 ≤ (cubeSideLength G 0) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs, cubeSideLength_def]
      have hx0 := hx 0; have hy0 := hy 0
      have habs : |x 0 - y 0| ≤ cubeRightEndpoint G 0 - cubeLeftEndpoint G 0 :=
        abs_sub_le_iff.mpr ⟨by linarith [hx0.2, hy0.1], by linarith [hy0.2, hx0.1]⟩
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact le_of_sq_le_sq hsq (cubeSideLength_pos G 0).le
  · let x₀ := cubeCornerPoint G (fun _ ↦ false)
    let x₁ := cubeCornerPoint G (fun _ ↦ true)
    have hdist : dist x₁ x₀ = cubeSideLength G 0 := by
      have hsq : dist x₁ x₀ ^ 2 = (cubeSideLength G 0) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_one]
        simp [x₀, x₁, Real.dist_eq, cubeSideLength_def]
      exact (sq_eq_sq₀ dist_nonneg (cubeSideLength_pos G 0).le).mp hsq
    exact hdist ▸ Metric.dist_le_diam_of_mem (isCompact_cubeBox G).isBounded
      (cubeCorners_subset_cubeBox G (cubeCornerPoint_mem_cubeCorners G _))
      (cubeCorners_subset_cubeBox G (cubeCornerPoint_mem_cubeCorners G _))

private lemma sub_le_card_mul_of_Icc_subset_biUnion {α : Type*} (T : Finset α)
    (y : α → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ {a b : ℝ}, a ≤ b → Set.Icc a b ⊆ ⋃ c ∈ T, Set.Icc (y c) (y c + δ) →
      b - a ≤ (T.card : ℝ) * δ := by
  classical
  induction hn : T.card generalizing T with
  | zero =>
    intro a b hab hcov
    rw [Finset.card_eq_zero.mp hn] at hcov
    have hmem : a ∈ (∅ : Set ℝ) := by simpa using hcov (left_mem_Icc.mpr hab)
    exact hmem.elim
  | succ n ih =>
    intro a b hab hcov
    rcases mem_iUnion₂.mp (hcov (right_mem_Icc.mpr hab)) with ⟨c₁, hc₁T, hbc₁⟩
    by_cases hyc : y c₁ ≤ a
    · have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      calc b - a ≤ (y c₁ + δ) - y c₁ := by linarith [hbc₁.2]
        _ = 1 * δ := by ring
        _ ≤ ((n + 1 : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_right h1 hδ
    · push Not at hyc
      have hIco : Set.Ico a (y c₁) ⊆ ⋃ c ∈ T.erase c₁, Set.Icc (y c) (y c + δ) := by
        intro t ht
        rcases mem_iUnion₂.mp (hcov ⟨ht.1, ht.2.le.trans hbc₁.1⟩) with ⟨c, hcT, htc⟩
        refine mem_iUnion₂.mpr ⟨c, Finset.mem_erase.mpr ⟨?_, hcT⟩, htc⟩
        rintro rfl
        linarith [ht.2, htc.1]
      have hcl : IsClosed (⋃ c ∈ T.erase c₁, Set.Icc (y c) (y c + δ)) :=
        isClosed_biUnion_finset fun _ _ ↦ isClosed_Icc
      have hyc_mem : y c₁ ∈ ⋃ c ∈ T.erase c₁, Set.Icc (y c) (y c + δ) :=
        hcl.closure_subset_iff.mpr hIco (closure_Ico hyc.ne ▸ right_mem_Icc.mpr hyc.le)
      have hsub_left : Set.Icc a (y c₁) ⊆ ⋃ c ∈ T.erase c₁, Set.Icc (y c) (y c + δ) := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact hyc_mem
        · exact hIco ⟨ht.1, hlt⟩
      have hcard_erase : (T.erase c₁).card = n := by
        rw [Finset.card_erase_of_mem hc₁T, hn]; rfl
      have hleft := ih (T.erase c₁) hcard_erase hyc.le hsub_left
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [hbc₁.2]

private lemma totalOsc_le_three_mul_delta_mul_axisBoxCoverNumber_dim_one
    (G : CubeGrid 1) (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hr : ∀ i : CubeIndex G, ρ₀ ≤ cubeCoordRatio G 0 (i 0))
    (f : C(cubeBox G, ℝ)) (k : ℕ) :
    totalOsc (cubeBox G) (cubeIFSMap G ε) k f ≤
      3 * (cubeMinSide G * ρ₀ ^ k) *
        (axisBoxCoverNumber (cubeMinSide G * ρ₀ ^ k)
          (graphSpaceIsometryEquiv 1 '' graphOf f) : ℝ) := by
  classical
  let K := cubeBox G; let l := cubeIFSMap G ε
  let F := graphSpaceIsometryEquiv 1 '' graphOf f
  have hK : IsCompact K := isCompact_cubeBox G
  have hK_ne : K.Nonempty := cubeBox_nonempty G
  have hlc : ∀ i : CubeIndex G, Continuous (l i) := continuous_cubeIFSMap G ε
  have hlK : ∀ i : CubeIndex G, MapsTo (l i) K K :=
    mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε)
  let δ : ℝ := cubeMinSide G * ρ₀ ^ k
  have hδ : 0 < δ := mul_pos (cubeMinSide_pos G le_rfl) (pow_pos hρ₀ k)
  have hF_bdd : Bornology.IsBounded F :=
    ((isCompact_graphOf hK f.continuous).image (graphSpaceIsometryEquiv 1).continuous).isBounded
  obtain ⟨C, hC_card, hC_cov⟩ := exists_finset_card_eq_axisBoxCoverNumber hδ hF_bdd
  let W : Finset (Dynamics.Word (CubeIndex G)) := Dynamics.wordsOfLengthFinset (CubeIndex G) k
  let hits : (Fin 2 → ℝ) → Dynamics.Word (CubeIndex G) → Prop := fun c w ↦
    ({x : EuclideanSpace ℝ (Fin 1) |
        ∀ u : Fin 1, x u ∈ Set.Icc (c 0) (c 0 + δ)} ∩
      Dynamics.wordMap l w '' K).Nonempty
  have hpiece : ∀ w ∈ W,
      oscOnPiece K l w f ≤ ((C.filter fun c ↦ hits c w).card : ℝ) * δ := by
    intro w _
    rcases exists_mem_ifsCellSub_oscOnPiece_eq hK hK_ne hlc hlK w f.continuous with
      ⟨xmin, hxmin, xmax, hxmax, _, _, hosc_eq⟩
    have hosc_nn := oscOnPiece_nonneg hK hK_ne hlc hlK w f.continuous
    have hconn : IsConnected (ifsCellSub K l w) := by
      have hrange : ifsCellSub K l w = Set.range (wordMapSub hlK w) := by
        ext x; rw [mem_ifsCellSub_iff_exists_wordMap, Set.mem_range]
        exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext hy.symm⟩,
          fun ⟨y, hy⟩ ↦ ⟨y, congr_arg Subtype.val hy.symm⟩⟩
      rw [hrange, ← Set.image_univ]
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK
      have : ConnectedSpace K := Subtype.connectedSpace (isConnected_cubeBox G)
      have hc_sub : Continuous (wordMapSub hlK w) :=
        ((Dynamics.continuous_wordMap hlc w).comp continuous_subtype_val).subtype_mk _
      exact isConnected_univ.image (wordMapSub hlK w) hc_sub.continuousOn
    have hsub_ivl : Set.Icc (f xmin) (f xmax) ⊆
        ⋃ c ∈ C.filter (fun c ↦ hits c w), Set.Icc (c 1) (c 1 + δ) := by
      intro z hz
      rcases hconn.isPreconnected.intermediate_value hxmin hxmax f.continuous.continuousOn hz with
        ⟨x, hxw, rfl⟩
      have hxF : graphSpaceIsometryEquiv 1 (WithLp.toLp 2 (x.1, f x)) ∈ F :=
        mem_image_of_mem _ (toLp_mem_graphOf f x)
      rcases mem_iUnion₂.mp (hC_cov hxF) with ⟨c, hcC, hbox⟩
      have hbox0 := mem_axisBox_iff.mp hbox 0
      have hbox1 := mem_axisBox_iff.mp hbox 1
      rw [graphSpaceIsometryEquiv_toLp] at hbox0 hbox1
      refine mem_iUnion₂.mpr ⟨c, Finset.mem_filter.mpr ⟨hcC, ?_⟩, hbox1⟩
      exact ⟨x.1, fun u ↦ by rw [Subsingleton.elim u 0]; exact hbox0, mem_ifsCellSub_iff.mp hxw⟩
    rw [hosc_eq]
    exact sub_le_card_mul_of_Icc_subset_biUnion _ (fun c ↦ c 1) hδ.le (by linarith) hsub_ivl
  have hsum_swap : (∑ w ∈ W, ((C.filter fun c ↦ hits c w).card : ℝ)) =
      ∑ c ∈ C, ((W.filter fun w ↦ hits c w).card : ℝ) := by
    norm_cast
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hcard_hits : ∀ c ∈ C, (W.filter fun w ↦ hits c w).card ≤ 3 := fun c _ ↦
    card_words_inter_cubeBox_le_three_pow G ε hρ₀
      (fun i u ↦ by rw [Subsingleton.elim u 0]; exact hr i)
      k (fun _ ↦ c 0) _ (Finset.filter_subset _ W) (fun w hw ↦ (Finset.mem_filter.mp hw).2)
  calc totalOsc K l k f
      ≤ ∑ w ∈ W, ((C.filter fun c ↦ hits c w).card : ℝ) * δ := Finset.sum_le_sum hpiece
    _ = (∑ w ∈ W, ((C.filter fun c ↦ hits c w).card : ℝ)) * δ := (Finset.sum_mul _ _ _).symm
    _ = (∑ c ∈ C, ((W.filter fun w ↦ hits c w).card : ℝ)) * δ := by rw [hsum_swap]
    _ ≤ (∑ _c ∈ C, (3 : ℝ)) * δ :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun c hc ↦ by exact_mod_cast hcard_hits c hc)
          hδ.le
    _ = 3 * δ * (axisBoxCoverNumber δ F : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, hC_card]; ring

private lemma uniformInterval_params {N : ℕ} (h2 : 2 ≤ N) (a b : Fin 1 → ℝ)
    (hab : ∀ u : Fin 1, a u < b u) :
    let G := uniformCubeGrid 1 N (by omega) a b hab
    let r : CubeIndex G → ℝ := fun i ↦ cubeCoordRatio G 0 (i 0)
    Fintype.card (CubeIndex G) = N ∧ (∀ i : CubeIndex G, r i = 1 / (N : ℝ)) ∧
      ifsLambda r = (N : ℝ) ∧ ifsLambdaZero r = (N : ℝ) ∧
      cubeMinSide G = b 0 - a 0 ∧ Metric.diam (cubeBox G) = b 0 - a 0 := by
  intro G r
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcard : Fintype.card (CubeIndex G) = N := by
    rw [card_cubeIndex, Fin.prod_univ_one]; rfl
  have hr_eq : ∀ i : CubeIndex G, r i = 1 / (N : ℝ) := fun i ↦
    cubeCoordRatio_uniformCubeGrid 1 N (by omega) a b hab 0 (i 0)
  have hmax : ifsMaxRatio r = 1 / (N : ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [ifsMaxRatio_def, Finset.sup'_le_iff]; intro i _; exact (hr_eq i).le
    · let ⟨i₀⟩ := nonempty_cubeIndex G
      exact (hr_eq i₀).symm.trans_le (le_ifsMaxRatio r i₀)
  have hmin : ifsMinRatio r = 1 / (N : ℝ) := by
    refine le_antisymm ?_ ?_
    · let ⟨i₀⟩ := nonempty_cubeIndex G
      exact (ifsMinRatio_le r i₀).trans (hr_eq i₀).le
    · rw [ifsMinRatio_def, Finset.le_inf'_iff]; intro i _; exact (hr_eq i).ge
  have hΛ : ifsLambda r = (N : ℝ) := by rw [ifsLambda_def, hmax, one_div, inv_inv]
  have hΛ₀ : ifsLambdaZero r = (N : ℝ) := by rw [ifsLambdaZero_def, hmin, one_div, inv_inv]
  have hmin_side : cubeMinSide G = b 0 - a 0 := by
    rw [cubeMinSide_def]
    split_ifs with h
    · simp [Finset.univ_unique, G]
    · exact absurd Finset.univ_nonempty h
  have hdiam : Metric.diam (cubeBox G) = b 0 - a 0 := by
    rw [diam_cubeBox_dim_one]; simp [G]
  exact ⟨hcard, hr_eq, hΛ, hΛ₀, hmin_side, hdiam⟩

private lemma lower_recurrence_geometric_bound {V : ℕ → ℝ} {A B C₀ : ℝ}
    (hB : 0 < B) (hBA : B < A) (hC₀ : 0 ≤ C₀)
    (hrec : ∀ k : ℕ, 1 ≤ k → A * V k - C₀ * B ^ k ≤ V (k + 1))
    {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (d : ℕ) :
    A ^ (r₀ + d) * ((B / A) ^ r₀ * (V r₀ / B ^ r₀ - C₀ / (A * (1 - B / A)))) ≤ V (r₀ + d) := by
  have hA : 0 < A := hB.trans hBA
  set θ : ℝ := B / A
  have hθ0 : 0 ≤ θ := div_nonneg hB.le hA.le
  have hθ1 : θ < 1 := (div_lt_one hA).mpr hBA
  have hstep : ∀ n : ℕ,
      A ^ n * V r₀ - C₀ * ∑ j ∈ Finset.range n, A ^ (n - 1 - j) * B ^ (r₀ + j) ≤ V (r₀ + n) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hrec (r₀ + n) (by omega)
      have hmul := mul_le_mul_of_nonneg_left ih hA.le
      rw [← add_assoc]
      have hsum_eq :
          A * (A ^ n * V r₀ - C₀ * ∑ j ∈ Finset.range n, A ^ (n - 1 - j) * B ^ (r₀ + j)) -
            C₀ * B ^ (r₀ + n) =
          A ^ (n + 1) * V r₀ -
            C₀ * ∑ j ∈ Finset.range (n + 1), A ^ (n - j) * B ^ (r₀ + j) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, mul_sub, ← mul_assoc,
          ← pow_succ', ← mul_assoc, mul_comm A C₀, mul_assoc C₀ A, Finset.mul_sum]
        have hcongr : ∀ j ∈ Finset.range n,
            A * (A ^ (n - 1 - j) * B ^ (r₀ + j)) = A ^ (n - j) * B ^ (r₀ + j) := by
          intro j hj
          have hj_lt : j < n := Finset.mem_range.mp hj
          have hexp : n - j = (n - 1 - j) + 1 := by omega
          rw [hexp, pow_succ']; ring
        rw [Finset.sum_congr rfl hcongr]; ring
      simp only [Nat.add_sub_cancel]
      linarith
  have hsum_bound : ∑ j ∈ Finset.range d, A ^ (d - 1 - j) * B ^ (r₀ + j) ≤
      A ^ (r₀ + d) * ((B / A) ^ r₀ / (A * (1 - θ))) := by
    have hgeom : ∑ j ∈ Finset.range d, θ ^ j ≤ 1 / (1 - θ) := by
      have h1 : (∑ j ∈ Finset.range d, θ ^ j) * (1 - θ) = 1 - θ ^ d := by
        have hg := geom_sum_mul θ d; linarith
      exact (le_div_iff₀ (sub_pos.mpr hθ1)).mpr (by linarith [pow_nonneg hθ0 d])
    have hrewrite : ∑ j ∈ Finset.range d, A ^ (d - 1 - j) * B ^ (r₀ + j) =
        A ^ (r₀ + d) * ((B / A) ^ r₀ / A) * ∑ j ∈ Finset.range d, θ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < d := Finset.mem_range.mp hj
      have hexp : r₀ + d = ((d - 1 - j) + r₀ + j) + 1 := by omega
      dsimp [θ]
      rw [div_pow, div_pow, hexp, pow_succ, pow_add, pow_add, pow_add]
      field_simp [hA.ne']
    rw [hrewrite]
    calc A ^ (r₀ + d) * ((B / A) ^ r₀ / A) * ∑ j ∈ Finset.range d, θ ^ j
        ≤ A ^ (r₀ + d) * ((B / A) ^ r₀ / A) * (1 / (1 - θ)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = A ^ (r₀ + d) * ((B / A) ^ r₀ / (A * (1 - θ))) := by
          rw [div_eq_mul_inv (1 : ℝ), div_eq_mul_inv _ (A * (1 - θ)), mul_inv]; ring
  have halg : A ^ (r₀ + d) * ((B / A) ^ r₀ * (V r₀ / B ^ r₀ - C₀ / (A * (1 - B / A)))) =
      A ^ d * V r₀ - C₀ * (A ^ (r₀ + d) * ((B / A) ^ r₀ / (A * (1 - θ)))) := by
    dsimp [θ]
    rw [div_pow, pow_add]
    field_simp [hA.ne', hB.ne']
  linarith [hstep d, mul_le_mul_of_nonneg_left hsum_bound hC₀]

end MinScaleAndIntervalCovering

/-! ### Section 4.5: Theorem 4.4 and Corollary 4.2 on Equally Spaced Interval Partitions -/

section UniformIntervalDimensions

private lemma iUnion_ifsCell_wordsOfLengthFinset' {X ι : Type*} [Fintype ι]
    {K : Set X} {l : ι → X → X} (hcov : (⋃ i : ι, l i '' K) = K) (k : ℕ) :
    (⋃ w ∈ Dynamics.wordsOfLengthFinset ι k, Dynamics.ifsCell l K w) = K := by
  have himg : ∀ i : ι, l i '' K ⊆ K := fun i ↦ (mapsTo_of_iUnion_image_eq hcov i).image_subset
  induction k with
  | zero => simp [Dynamics.wordsOfLengthFinset_zero]
  | succ k ih =>
    ext x; simp only [mem_iUnion, Dynamics.mem_wordsOfLengthFinset_iff, exists_prop]
    refine ⟨fun ⟨w, _, hx⟩ ↦ Dynamics.ifsCell_subset_of_mapsTo himg w hx, fun hx ↦ ?_⟩
    rcases mem_iUnion.mp (hcov.symm ▸ hx : x ∈ ⋃ i : ι, l i '' K) with ⟨i, y, hyK, rfl⟩
    have hyk : y ∈ ⋃ w ∈ Dynamics.wordsOfLengthFinset ι k, Dynamics.ifsCell l K w := ih.symm ▸ hyK
    simp only [mem_iUnion, Dynamics.mem_wordsOfLengthFinset_iff, exists_prop] at hyk
    rcases hyk with ⟨w, hlen, hyw⟩
    exact ⟨i :: w, by simp [hlen], Dynamics.ifsCell_cons l K i w ▸ mem_image_of_mem (l i) hyw⟩

private lemma axisBoxCoverNumber_graphOf_le' {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) (hK_ne : K.Nonempty)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {r : ι → ℝ} (hr0 : ∀ i : ι, 0 < r i) (hc : ∀ i : ι, IsContractionWith (r i) (l i))
    (hcov : (⋃ i : ι, l i '' K) = K) {f : C(K, ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) (hdiam : ((ifsLambda r)⁻¹) ^ k * Metric.diam K ≤ δ) :
    (axisBoxCoverNumber δ (graphSpaceIsometryEquiv m '' graphOf f) : ℝ) ≤
      totalOsc K l k f / δ + (Fintype.card ι : ℝ) ^ k := by
  classical
  have hlc : ∀ i : ι, Continuous (l i) := fun i ↦ (hc i).continuous
  have hlK : ∀ i : ι, MapsTo (l i) K K := mapsTo_of_iUnion_image_eq hcov
  let F : Set (EuclideanSpace ℝ (Fin (m + 1))) := graphSpaceIsometryEquiv m '' graphOf f
  have hF_bdd : Bornology.IsBounded F :=
    ((isCompact_graphOf hK f.continuous).image (graphSpaceIsometryEquiv m).continuous).isBounded
  have hcoord_box : ∀ w : Dynamics.Word ι, w.length = k → ∃ a₀ : Fin m → ℝ,
      ∀ x ∈ ifsCellSub K l w, ∀ j : Fin m, x.1 j ∈ Icc (a₀ j) (a₀ j + δ) := by
    intro w hw_len; have hcomp_w := isCompact_ifsCellSub hK hlc hlK w
    have hne_w := ifsCellSub_nonempty hK_ne hlK w
    have h1d : ∀ j : Fin m, ∃ aj : ℝ, ∀ x ∈ ifsCellSub K l w, x.1 j ∈ Icc aj (aj + δ) := by
      intro j; let proj : K → ℝ := fun x ↦ x.1 j
      have hcomp_img := hcomp_w.image ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val)
      have hne_img := hne_w.image proj
      rcases hcomp_img.sInf_mem hne_img with ⟨x₁, hx₁, hinf_eq⟩
      rcases hcomp_img.sSup_mem hne_img with ⟨x₂, hx₂, hsup_eq⟩
      refine ⟨proj x₁, fun x hx ↦ ⟨hinf_eq.le.trans
        (csInf_le hcomp_img.bddBelow (mem_image_of_mem proj hx)), ?_⟩⟩
      have hle_sup : proj x ≤ proj x₂ := by
        rw [show proj x₂ = sSup (proj '' ifsCellSub K l w) from hsup_eq]
        exact le_csSup hcomp_img.bddAbove (mem_image_of_mem proj hx)
      rcases mem_ifsCellSub_iff_exists_wordMap.mp hx₁ with ⟨y₁, hy₁⟩
      rcases mem_ifsCellSub_iff_exists_wordMap.mp hx₂ with ⟨y₂, hy₂⟩
      have hmax_nn : 0 ≤ (ifsLambda r)⁻¹ := by
        rw [inv_ifsLambda]; exact (ifsMaxRatio_pos hr0).le
      have hdist_w : dist (Dynamics.wordMap l w y₂.1) (Dynamics.wordMap l w y₁.1) ≤
          ((ifsLambda r)⁻¹) ^ w.length * dist y₂.1 y₁.1 := by
        clear hcomp_w hne_w hcomp_img hne_img hinf_eq hsup_eq hx x hw_len hx₁ hx₂ hy₁ hy₂ hle_sup
        induction w with
        | nil => simp
        | cons i w ih =>
          rw [List.length_cons, pow_succ', Dynamics.wordMap_cons]
          calc dist (l i (Dynamics.wordMap l w y₂.1)) (l i (Dynamics.wordMap l w y₁.1))
              ≤ r i * dist (Dynamics.wordMap l w y₂.1) (Dynamics.wordMap l w y₁.1) :=
                (hc i).dist_le _ _
            _ ≤ (ifsLambda r)⁻¹ * (((ifsLambda r)⁻¹) ^ w.length * dist y₂.1 y₁.1) :=
                mul_le_mul (r_le_inv_ifsLambda r i) ih dist_nonneg hmax_nn
            _ = (ifsLambda r)⁻¹ * ((ifsLambda r)⁻¹) ^ w.length * dist y₂.1 y₁.1 := by ring
      have hdiff : proj x₂ - proj x₁ ≤ δ := by
        calc proj x₂ - proj x₁ ≤ |x₂.1 j - x₁.1 j| := le_abs_self _
          _ ≤ dist x₂.1 x₁.1 := by
              rw [← Real.norm_eq_abs, dist_eq_norm]; exact PiLp.norm_apply_le (x₂.1 - x₁.1) j
          _ = dist (Dynamics.wordMap l w y₂.1) (Dynamics.wordMap l w y₁.1) := by rw [hy₁, hy₂]
          _ ≤ ((ifsLambda r)⁻¹) ^ k * Metric.diam K := by
              rw [← hw_len]
              exact hdist_w.trans
                (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hK.isBounded y₂.2 y₁.2)
                  (pow_nonneg hmax_nn _))
          _ ≤ δ := hdiam
      dsimp [proj] at *; linarith
    choose a₀ ha₀ using h1d; exact ⟨a₀, fun x hx j ↦ ha₀ j x hx⟩
  choose a₀ ha₀ using hcoord_box
  let countW : Dynamics.Word ι → ℕ := fun w ↦ ⌊oscOnPiece K l w f / δ⌋₊ + 1
  let C : Finset (Fin (m + 1) → ℝ) := (Dynamics.wordsOfLengthFinset ι k).biUnion fun w ↦
    if hw : w.length = k then
      (Finset.range (countW w)).image fun n : ℕ ↦
        Fin.snoc (a₀ w hw) (sInf (f '' ifsCellSub K l w) + (n : ℝ) * δ)
    else ∅
  have hF_sub : F ⊆ ⋃ a ∈ C, axisBox a δ := by
    rintro _ ⟨p, ⟨x, rfl⟩, rfl⟩
    have hxK : x.1 ∈ ⋃ w ∈ Dynamics.wordsOfLengthFinset ι k, Dynamics.ifsCell l K w :=
      (iUnion_ifsCell_wordsOfLengthFinset' hcov k).symm ▸ x.2
    simp only [mem_iUnion, exists_prop] at hxK; rcases hxK with ⟨w, hw_mem, hxw⟩
    have hw_len : w.length = k := Dynamics.mem_wordsOfLengthFinset_iff.mp hw_mem
    have hcomp_img := (isCompact_ifsCellSub hK hlc hlK w).image f.continuous
    let zmin : ℝ := sInf (f '' ifsCellSub K l w)
    have hzmin_le : zmin ≤ f x := csInf_le hcomp_img.bddBelow (mem_image_of_mem f hxw)
    have hle_zmax : f x ≤ zmin + oscOnPiece K l w f := by
      have hs := le_csSup hcomp_img.bddAbove (mem_image_of_mem f hxw)
      rw [oscOnPiece_def]; dsimp [zmin]; linarith
    let mw : ℕ := countW w; let n : ℕ := min ⌊(f x - zmin) / δ⌋₊ (mw - 1)
    have hn_mem : n ∈ Finset.range mw := Finset.mem_range.mpr
      (lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one))
    refine mem_iUnion₂.mpr ⟨Fin.snoc (a₀ w hw_len) (zmin + (n : ℝ) * δ),
      Finset.mem_biUnion.mpr ⟨w, hw_mem, ?_⟩, fun idx ↦ ?_⟩
    · simp only [hw_len, ↓reduceDIte]; exact Finset.mem_image_of_mem _ hn_mem
    · rw [graphSpaceIsometryEquiv_toLp]; refine Fin.lastCases ?_ (fun j ↦ ?_) idx
      · simp only [Fin.snoc_last, mem_Icc]
        have hdiv_nn : 0 ≤ (f x - zmin) / δ := div_nonneg (sub_nonneg.mpr hzmin_le) hδ.le
        rcases le_total ⌊(f x - zmin) / δ⌋₊ (mw - 1) with hle | hge
        · have hn_eq : n = ⌊(f x - zmin) / δ⌋₊ := min_eq_left hle
          have h1 := (le_div_iff₀ hδ).mp (hn_eq ▸ Nat.floor_le hdiv_nn : (n : ℝ) ≤ _)
          have h2 := (div_lt_iff₀ hδ).mp (hn_eq ▸ Nat.lt_floor_add_one _ : _ < (n : ℝ) + 1)
          exact ⟨by linarith, by linarith⟩
        · have hn_eq : n = mw - 1 := min_eq_right hge
          have hm1_le : ((mw - 1 : ℕ) : ℝ) ≤ (⌊(f x - zmin) / δ⌋₊ : ℝ) := by exact_mod_cast hge
          have h1 := (le_div_iff₀ hδ).mp (hm1_le.trans (Nat.floor_le hdiv_nn))
          have hcov_osc : oscOnPiece K l w f ≤ (mw : ℝ) * δ :=
            ((div_lt_iff₀ hδ).mp
              (by dsimp [mw, countW]; push_cast; exact Nat.lt_floor_add_one _)).le
          have hm_cast : ((mw - 1 : ℕ) : ℝ) + 1 = (mw : ℝ) := by
            rw [Nat.cast_sub (Nat.succ_pos _), Nat.cast_one, sub_add_cancel]
          rw [hn_eq]
          have htop : zmin + ((mw - 1 : ℕ) : ℝ) * δ + δ = zmin + (mw : ℝ) * δ := by
            calc zmin + ((mw - 1 : ℕ) : ℝ) * δ + δ
                = zmin + (((mw - 1 : ℕ) : ℝ) + 1) * δ := by ring
              _ = zmin + (mw : ℝ) * δ := by rw [hm_cast]
          exact ⟨by linarith, by linarith⟩
      · simp only [Fin.snoc_castSucc]; exact ha₀ w hw_len x hxw j
  have hcard : C.card ≤ ∑ w ∈ Dynamics.wordsOfLengthFinset ι k, countW w := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ ↦ ?_)
    split_ifs with hw
    · exact (Finset.card_image_le (s := Finset.range (countW w))).trans_eq
        (Finset.card_range (countW w))
    · simp
  calc (axisBoxCoverNumber δ F : ℝ)
      ≤ (C.card : ℝ) := Nat.cast_le.mpr (axisBoxCoverNumber_le_card hδ hF_bdd hF_sub)
    _ ≤ ((∑ w ∈ Dynamics.wordsOfLengthFinset ι k, countW w : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ ≤ ∑ w ∈ Dynamics.wordsOfLengthFinset ι k, (oscOnPiece K l w f / δ + 1) := by
        simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_one, countW]
        exact Finset.sum_le_sum fun w _ ↦ add_le_add_left
          (Nat.floor_le (div_nonneg (oscOnPiece_nonneg hK hK_ne hlc hlK w f.continuous) hδ.le)) 1
    _ = totalOsc K l k f / δ + (Fintype.card ι : ℝ) ^ k := by
        simp [Finset.sum_add_distrib, ← Finset.sum_div, totalOsc_def,
          Dynamics.card_wordsOfLengthFinset]

private lemma lowerBoxDim_uniformInterval_fifGraph_ge {N : ℕ} (h2 : 2 ≤ N)
    (G : CubeGrid 1) (hG_sub0 : 2 ≤ G.subdiv 0)
    (ε : ∀ u : Fin 1, Fin (G.subdiv u) → Bool)
    {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1) {D : ℝ} (hD_pos : 0 < D)
    (hcard : Fintype.card (CubeIndex G) = N)
    (hr_eq : ∀ i : CubeIndex G, cubeCoordRatio G 0 (i 0) = 1 / (N : ℝ))
    (hΛ : ifsLambda (fun i : CubeIndex G ↦ cubeCoordRatio G 0 (i 0)) = (N : ℝ))
    (hmin_side : cubeMinSide G = D) (hdiam : Metric.diam (cubeBox G) = D)
    {s q : CubeIndex G → C(cubeBox G, ℝ)}
    (hs_osc : ∀ i, MemOscSpace (cubeBox G) (cubeIFSMap G ε)
      (fun j ↦ cubeCoordRatio G 0 (j 0)) η (s i))
    (hq_osc : ∀ i, MemOscSpace (cubeBox G) (cubeIFSMap G ε)
      (fun j ↦ cubeCoordRatio G 0 (j 0)) η (q i))
    {fStar : C(cubeBox G, ℝ)}
    (hf : ∀ (i : CubeIndex G) (x : cubeBox G),
      fStar ⟨cubeIFSMap G ε i x.1,
        mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε) i x.2⟩ =
        s i x * fStar x + q i x)
    (hγ₀ : (N : ℝ) ^ (1 - η) < scaleMinInfSum s)
    (hlim : Tendsto (fun r : ℕ ↦
      (axisBoxCoverNumber (D / (N : ℝ) ^ r)
        (graphSpaceIsometryEquiv 1 '' graphOf fStar) : ℝ) / ((N : ℝ) ^ (2 - η)) ^ r)
      atTop atTop) :
    ENNReal.ofReal (1 + Real.logb (N : ℝ) (scaleMinInfSum s)) ≤
      Metric.lowerBoxDim (graphOf fStar) := by
  let K := cubeBox G; let l := cubeIFSMap G ε
  let r : CubeIndex G → ℝ := fun i ↦ cubeCoordRatio G 0 (i 0)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN1
  let F : Set (EuclideanSpace ℝ (Fin 2)) := graphSpaceIsometryEquiv 1 '' graphOf fStar
  have hF_ne : F.Nonempty := (nonempty_graphOf fStar (cubeBox_nonempty G)).image _
  have hF_bdd : Bornology.IsBounded F :=
    ((isCompact_graphOf (isCompact_cubeBox G) fStar.continuous).image
      (graphSpaceIsometryEquiv 1).continuous).isBounded
  let V : ℕ → ℝ := fun k ↦ totalOsc K l k fStar * (N : ℝ) ^ k / D
  let C₀ : ℝ := ((N : ℝ) / D) *
    ∑ i : CubeIndex G, (‖fStar‖ * oscSeminorm K l r η (s i) + oscSeminorm K l r η (q i))
  have hC₀_nn : 0 ≤ C₀ := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact add_nonneg (mul_nonneg (norm_nonneg _) (oscSeminorm_nonneg _ _ _ _ _))
      (oscSeminorm_nonneg _ _ _ _ _)
  let A : ℝ := (N : ℝ) * scaleMinInfSum s
  let B : ℝ := (N : ℝ) ^ (2 - η)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hN0 _
  have hBA : B < A := by
    have hB_eq : B = (N : ℝ) * (N : ℝ) ^ (1 - η) := by
      dsimp [B]
      rw [show (2 : ℝ) - η = 1 + (1 - η) by ring, Real.rpow_add hN0, Real.rpow_one]
    rw [hB_eq]
    exact mul_lt_mul_of_pos_left hγ₀ hN0
  have hA_pos : 0 < A := hB_pos.trans hBA
  have hrec : ∀ k : ℕ, 1 ≤ k → A * V k - C₀ * B ^ k ≤ V (k + 1) := fun k hk ↦ by
    have ht := totalOsc_succ_fif_ge (isCompact_cubeBox G) (cubeBox_nonempty G)
      (continuous_cubeIFSMap G ε) (iUnion_cubeIFSMap_cubeBox G ε) (by rw [hΛ]; exact hN1)
      hs_osc hq_osc hf hk
    rw [hcard, hΛ] at ht
    have hmul := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (N : ℝ) ^ (k + 1) / D)
    have hlhs : ((N : ℝ) ^ (k + 1) / D) *
        (scaleMinInfSum s * totalOsc K l k fStar -
          (∑ i : CubeIndex G, (‖fStar‖ * oscSeminorm K l r η (s i) + oscSeminorm K l r η (q i))) *
            (N : ℝ) ^ k * (N : ℝ) ^ (-(k : ℝ) * η)) = A * V k - C₀ * B ^ k := by
      have hpowB : B ^ k = (N : ℝ) ^ k * (N : ℝ) ^ k * (N : ℝ) ^ (-(k : ℝ) * η) := by
        dsimp [B]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_natCast (N : ℝ) k,
          ← Real.rpow_add hN0, ← Real.rpow_add hN0]
        congr 1; ring
      dsimp [A, V, C₀]
      rw [hpowB, pow_succ']
      field_simp [hD_pos.ne']
    have hrhs_eq : ((N : ℝ) ^ (k + 1) / D) * totalOsc K l (k + 1) fStar = V (k + 1) := by
      dsimp [V]; ring
    rw [hlhs, hrhs_eq] at hmul
    exact hmul
  have hcontr : ∀ i, IsContractionWith (r i) (l i) := fun i ↦ by
    have hc := isContractingSimilarity_cubeIFSMap_dim_one G hG_sub0 ε i
    exact ⟨hc.1.le, hc.2.1, fun x y ↦ (hc.2.2 x y).le⟩
  have hV_lim : Tendsto (fun m : ℕ ↦ V m / B ^ m) atTop atTop := by
    have hV_ge_N : ∀ m : ℕ,
        (axisBoxCoverNumber (D / (N : ℝ) ^ m) F : ℝ) - (N : ℝ) ^ m ≤ V m := fun m ↦ by
      have hδm : 0 < D / (N : ℝ) ^ m := div_pos hD_pos (pow_pos hN0 m)
      have hdiam_le : ((ifsLambda r)⁻¹) ^ m * Metric.diam K ≤ D / (N : ℝ) ^ m := by
        rw [hΛ, hdiam, div_eq_mul_inv, inv_pow, mul_comm]
      have hub : (axisBoxCoverNumber (D / (N : ℝ) ^ m) F : ℝ) ≤ V m + (N : ℝ) ^ m := by
        have hub₀ := axisBoxCoverNumber_graphOf_le' (isCompact_cubeBox G) (cubeBox_nonempty G)
          (r := r) (fun i ↦ cubeCoordRatio_pos G 0 (i 0)) hcontr
          (iUnion_cubeIFSMap_cubeBox G ε) (f := fStar) hδm m hdiam_le
        rw [hcard, div_div_eq_mul_div] at hub₀
        exact hub₀
      linarith
    have hN_le_B : ∀ m : ℕ, (N : ℝ) ^ m / B ^ m ≤ 1 := fun m ↦ by
      rw [div_le_one (pow_pos hB_pos m)]
      refine pow_le_pow_left₀ hN0.le ?_ m
      simpa using Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith [hη.2] : (1 : ℝ) ≤ 2 - η)
    refine tendsto_atTop_mono (fun m ↦ ?_) (hlim.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    have hdiv := div_le_div_of_nonneg_right (hV_ge_N m) (pow_pos hB_pos m).le
    rw [sub_div] at hdiv
    linarith [hN_le_B m]
  let thresh : ℝ := C₀ / (A * (1 - B / A))
  obtain ⟨r', hr'⟩ := (tendsto_atTop.mp (hV_lim.comp (tendsto_add_atTop_nat 1)) (thresh + 1)).exists
  set r₀ : ℕ := r' + 1
  have hr₀ : 1 ≤ r₀ := by omega
  generalize hv₀ : V r₀ = v₀
  let C'' : ℝ := (B / A) ^ r₀ * (v₀ / B ^ r₀ - thresh)
  have hr₀_pos : 0 < v₀ / B ^ r₀ - thresh := by
    have h1 : thresh + 1 ≤ v₀ / B ^ r₀ := hv₀ ▸ hr'
    linarith
  have hC''_pos : 0 < C'' := mul_pos (pow_pos (div_pos hB_pos hA_pos) r₀) hr₀_pos
  have hN_ge_geom : ∀ d : ℕ, (C'' / 3) * A ^ (r₀ + d) ≤
      (axisBoxCoverNumber (D * (1 / (N : ℝ)) ^ (r₀ + d)) F : ℝ) := fun d ↦ by
    have hV_ge := hv₀ ▸ lower_recurrence_geometric_bound hB_pos hBA hC₀_nn hrec hr₀ d
    have hosc_le := totalOsc_le_three_mul_delta_mul_axisBoxCoverNumber_dim_one G ε
      (by positivity : (0 : ℝ) < 1 / (N : ℝ)) (fun i ↦ (hr_eq i).ge) fStar (r₀ + d)
    have hδ_eq : cubeMinSide G * (1 / (N : ℝ)) ^ (r₀ + d) = D * (1 / (N : ℝ)) ^ (r₀ + d) := by
      rw [hmin_side]
    rw [hδ_eq] at hosc_le
    set cov := (axisBoxCoverNumber (D * (1 / (N : ℝ)) ^ (r₀ + d)) F : ℝ)
    set vd := V (r₀ + d)
    have hV_le : vd ≤ 3 * cov := by
      dsimp [vd, V]
      rw [div_le_iff₀ hD_pos]
      calc totalOsc K l (r₀ + d) fStar * (N : ℝ) ^ (r₀ + d)
          ≤ (3 * (D * (1 / (N : ℝ)) ^ (r₀ + d)) * cov) * (N : ℝ) ^ (r₀ + d) :=
            mul_le_mul_of_nonneg_right hosc_le (pow_nonneg hN0.le _)
        _ = 3 * cov * D * ((1 / (N : ℝ)) ^ (r₀ + d) * (N : ℝ) ^ (r₀ + d)) := by ring
        _ = 3 * cov * D := by
            rw [← mul_pow, one_div_mul_cancel hN0.ne', one_pow, mul_one]
    have hC''_eq : (C'' / 3) * A ^ (r₀ + d) =
        (A ^ (r₀ + d) * ((B / A) ^ r₀ * (v₀ / B ^ r₀ - thresh))) / 3 := by
      dsimp [C'']; ring
    rw [hC''_eq]
    linarith
  rw [← lowerBoxDim_image_graphSpaceIsometryEquiv 1 (graphOf fStar),
    lowerBoxDim_eq_liminf_axisBoxCoverNumber_pow hF_ne hF_bdd hD_pos
      (by positivity : (0 : ℝ) < 1 / (N : ℝ))
      ((div_lt_one hN0).mpr (by exact_mod_cast h2))]
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hA_gt1 : 1 < A := by
    have hB1 : 1 ≤ B := Real.one_le_rpow hN1.le (by linarith [hη.2] : (0 : ℝ) ≤ 2 - η)
    linarith
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((Real.log (C'' / 3) + (n : ℝ) * Real.log A) /
        Real.log (1 / (D * (1 / (N : ℝ)) ^ n)))) atTop
      (𝓝 (ENNReal.ofReal (1 + Real.logb (N : ℝ) (scaleMinInfSum s)))) := by
    have hlog_eq : Real.log A / Real.log (N : ℝ) = 1 + Real.logb (N : ℝ) (scaleMinInfSum s) := by
      have hγ₀_pos : 0 < scaleMinInfSum s :=
        lt_trans (Real.rpow_pos_of_pos hN0 _) hγ₀
      dsimp [A]
      rw [Real.log_mul hN0.ne' hγ₀_pos.ne', add_div, div_self hlogN_pos.ne', Real.logb]
    rw [← hlog_eq]
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h_ev : (fun n : ℕ ↦ (Real.log (C'' / 3) * (n : ℝ)⁻¹ + Real.log A) /
          (-Real.log D * (n : ℝ)⁻¹ + Real.log (N : ℝ))) =ᶠ[atTop]
        (fun n : ℕ ↦ (Real.log (C'' / 3) + (n : ℝ) * Real.log A) /
          Real.log (1 / (D * (1 / (N : ℝ)) ^ n))) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [one_div, Real.log_inv, Real.log_mul hD_pos.ne' (pow_ne_zero n (by positivity)),
        Real.log_pow, one_div, Real.log_inv]
      have hden_eq : -(Real.log D + (n : ℝ) * -Real.log (N : ℝ)) =
          (n : ℝ) * (-Real.log D * (n : ℝ)⁻¹ + Real.log (N : ℝ)) := by
        field_simp [hn_pos.ne']; ring
      have hnum_eq : Real.log (C'' / 3) + (n : ℝ) * Real.log A =
          (n : ℝ) * (Real.log (C'' / 3) * (n : ℝ)⁻¹ + Real.log A) := by
        field_simp [hn_pos.ne']
      rw [hden_eq, hnum_eq, mul_div_mul_left _ _ hn_pos.ne']
    have hnum : Tendsto (fun n : ℕ ↦ Real.log (C'' / 3) * (n : ℝ)⁻¹ + Real.log A)
        atTop (𝓝 (Real.log (C'' / 3) * 0 + Real.log A)) :=
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _).add
        tendsto_const_nhds
    have hden : Tendsto (fun n : ℕ ↦ -Real.log D * (n : ℝ)⁻¹ + Real.log (N : ℝ))
        atTop (𝓝 (-Real.log D * 0 + Real.log (N : ℝ))) :=
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _).add
        tendsto_const_nhds
    rw [mul_zero, zero_add] at hnum hden
    exact (hnum.div hden hlogN_pos.ne').congr' h_ev
  rw [← hlim_rhs.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  have htend0 : Tendsto (fun n : ℕ ↦ D * (1 / (N : ℝ)) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
      ((div_lt_one hN0).mpr hN1)).const_mul D
  filter_upwards
    [eventually_ge_atTop r₀, htend0.eventually (gt_mem_nhds zero_lt_one)] with n hn hlt1
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = r₀ + d := ⟨n - r₀, by omega⟩
  have hlog_den_pos : 0 < Real.log (1 / (D * (1 / (N : ℝ)) ^ (r₀ + d))) := by
    rw [one_div, Real.log_inv]
    exact neg_pos.mpr (Real.log_neg (mul_pos hD_pos (pow_pos (by positivity) _)) hlt1)
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hlog_den_pos.le)
  calc Real.log (C'' / 3) + ((r₀ + d : ℕ) : ℝ) * Real.log A
      = Real.log ((C'' / 3) * A ^ (r₀ + d)) := by
        rw [Real.log_mul (by positivity) (pow_ne_zero _ hA_pos.ne'), Real.log_pow]
    _ ≤ Real.log (axisBoxCoverNumber (D * (1 / (N : ℝ)) ^ (r₀ + d)) F : ℝ) :=
        Real.log_le_log (by positivity) (hN_ge_geom d)

/-- **Theorem 4.4 (`\label{912thm111}`)**: for an equally spaced $N$-subdivision ($N \ge 2$) of
$[a_0, b_0] \subseteq \mathbb{R}^1$, if $s_i, q_i \in \mathcal{C}^\eta(K)$ with $\eta \in (0, 1]$,
$\gamma_0 = \sum_{i \in \mathcal{N}} \|s_i\|_0 > N^{1 - \eta}$, and
$\lim_{r \to \infty} N(r) / (N^{2 - \eta})^r = \infty$, then
$1 + \log_N(\gamma_0) \le \underline{\dim}_{\mathrm{B}}(G_{f^*}) \le
\overline{\dim}_{\mathrm{B}}(G_{f^*}) \le 1 + \log_N(\gamma)$. -/
theorem boxDim_uniformInterval_fifGraph_bounds {N : ℕ} (h2 : 2 ≤ N)
    (a b : Fin 1 → ℝ) (hab : ∀ u : Fin 1, a u < b u)
    (ε : ∀ u : Fin 1, Fin ((uniformCubeGrid 1 N (by omega) a b hab).subdiv u) → Bool)
    {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    {s q : CubeIndex (uniformCubeGrid 1 N (by omega) a b hab) →
      C(cubeBox (uniformCubeGrid 1 N (by omega) a b hab), ℝ)}
    (hs_osc : ∀ i, MemOscSpace (cubeBox (uniformCubeGrid 1 N (by omega) a b hab))
      (cubeIFSMap (uniformCubeGrid 1 N (by omega) a b hab) ε)
      (fun j ↦ cubeCoordRatio (uniformCubeGrid 1 N (by omega) a b hab) 0 (j 0)) η (s i))
    (hq_osc : ∀ i, MemOscSpace (cubeBox (uniformCubeGrid 1 N (by omega) a b hab))
      (cubeIFSMap (uniformCubeGrid 1 N (by omega) a b hab) ε)
      (fun j ↦ cubeCoordRatio (uniformCubeGrid 1 N (by omega) a b hab) 0 (j 0)) η (q i))
    {fStar : C(cubeBox (uniformCubeGrid 1 N (by omega) a b hab), ℝ)}
    (hf : ∀ (i : CubeIndex (uniformCubeGrid 1 N (by omega) a b hab))
      (x : cubeBox (uniformCubeGrid 1 N (by omega) a b hab)),
      fStar ⟨cubeIFSMap (uniformCubeGrid 1 N (by omega) a b hab) ε i x.1,
        mapsTo_of_iUnion_image_eq
          (iUnion_cubeIFSMap_cubeBox (uniformCubeGrid 1 N (by omega) a b hab) ε) i x.2⟩ =
        s i x * fStar x + q i x)
    (hγ₀ : (N : ℝ) ^ (1 - η) < scaleMinInfSum s)
    (hlim : Tendsto (fun r : ℕ ↦
      (axisBoxCoverNumber
        (Metric.diam (cubeBox (uniformCubeGrid 1 N (by omega) a b hab)) / (N : ℝ) ^ r)
        (graphSpaceIsometryEquiv 1 '' graphOf fStar) : ℝ) / ((N : ℝ) ^ (2 - η)) ^ r)
      atTop atTop) :
    ENNReal.ofReal (1 + Real.logb (N : ℝ) (scaleMinInfSum s)) ≤
        Metric.lowerBoxDim (graphOf fStar) ∧
      Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
      Metric.upperBoxDim (graphOf fStar) ≤
        ENNReal.ofReal (1 + Real.logb (N : ℝ) (scaleNormSum s)) := by
  obtain ⟨hcard, hr_eq, hΛ, _, hmin_side, hdiam⟩ := uniformInterval_params h2 a b hab
  let G := uniformCubeGrid 1 N (by omega) a b hab
  have hG_sub0 : 2 ≤ G.subdiv 0 := h2
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN1
  have hD_pos : 0 < b 0 - a 0 := sub_pos.mpr (hab 0)
  have hη_eff : effectiveHolderExp η = η := min_eq_right hη.2
  have : Nonempty (cubeBox G) := (cubeBox_nonempty G).to_subtype
  have hγ_gt : (Fintype.card (CubeIndex G) : ℝ) /
      (ifsLambda (fun i : CubeIndex G ↦ cubeCoordRatio G 0 (i 0))) ^ (effectiveHolderExp η) <
      scaleNormSum s := by
    rw [hcard, hΛ, hη_eff]
    have hdiv_eq : (N : ℝ) / (N : ℝ) ^ η = (N : ℝ) ^ (1 - η) := by
      rw [Real.rpow_sub hN0, Real.rpow_one]
    rw [hdiv_eq]
    exact hγ₀.trans_le (scaleMinInfSum_le_scaleNormSum s)
  have hupper := upperBoxDim_fifGraph_le_of_gt (isCompact_cubeBox G) (cubeBox_nonempty G)
    (r := fun i : CubeIndex G ↦ cubeCoordRatio G 0 (i 0))
    (fun i ↦ cubeCoordRatio_pos G 0 (i 0))
    (fun i ↦ (cubeCoordRatio_lt_one_iff G 0 (i 0)).mpr hG_sub0)
    (fun i ↦ by
      have hc := isContractingSimilarity_cubeIFSMap_dim_one G hG_sub0 ε i
      exact ⟨hc.1.le, hc.2.1, fun x y ↦ (hc.2.2 x y).le⟩)
    (iUnion_cubeIFSMap_cubeBox G ε) hs_osc hq_osc hf hγ_gt
  rw [hΛ] at hupper
  have hlim' : Tendsto (fun r : ℕ ↦
      (axisBoxCoverNumber ((b 0 - a 0) / (N : ℝ) ^ r)
        (graphSpaceIsometryEquiv 1 '' graphOf fStar) : ℝ) / ((N : ℝ) ^ (2 - η)) ^ r)
      atTop atTop := by
    have h0 := hlim
    rw [hdiam] at h0
    exact h0
  have hlow := lowerBoxDim_uniformInterval_fifGraph_ge h2 G hG_sub0 ε hη hD_pos hcard hr_eq hΛ
    hmin_side hdiam hs_osc hq_osc hf hγ₀ hlim'
  exact ⟨hlow, hupper.2.2.1, hupper.2.2.2⟩

/-- **Theorem 4.4 specialized to `fractalInterpFun`**. -/
theorem boxDim_uniformInterval_fractalInterpFun_bounds {N : ℕ} (h2 : 2 ≤ N)
    (a b : Fin 1 → ℝ) (hab : ∀ u : Fin 1, a u < b u)
    (ε : ∀ u : Fin 1, Fin ((uniformCubeGrid 1 N (by omega) a b hab).subdiv u) → Bool)
    {p : EuclideanSpace ℝ (Fin 1) → ℝ} {η : ℝ} (hη : η ∈ Set.Ioc (0 : ℝ) 1)
    {s q : CubeIndex (uniformCubeGrid 1 N (by omega) a b hab) →
      C(cubeBox (uniformCubeGrid 1 N (by omega) a b hab), ℝ)}
    (hjoin : IsJoinUp (cubeBox (uniformCubeGrid 1 N (by omega) a b hab))
      (cubeIFSMap (uniformCubeGrid 1 N (by omega) a b hab) ε)
      (cubeCorners (uniformCubeGrid 1 N (by omega) a b hab)) p s q)
    (hs : maxScaleNorm s < 1)
    (hs_osc : ∀ i, MemOscSpace (cubeBox (uniformCubeGrid 1 N (by omega) a b hab))
      (cubeIFSMap (uniformCubeGrid 1 N (by omega) a b hab) ε)
      (fun j ↦ cubeCoordRatio (uniformCubeGrid 1 N (by omega) a b hab) 0 (j 0)) η (s i))
    (hq_osc : ∀ i, MemOscSpace (cubeBox (uniformCubeGrid 1 N (by omega) a b hab))
      (cubeIFSMap (uniformCubeGrid 1 N (by omega) a b hab) ε)
      (fun j ↦ cubeCoordRatio (uniformCubeGrid 1 N (by omega) a b hab) 0 (j 0)) η (q i))
    (hγ₀ : (N : ℝ) ^ (1 - η) < scaleMinInfSum s)
    (hlim : let G := uniformCubeGrid 1 N (by omega) a b hab
      let fStar := fractalInterpFun (iUnion_cubeIFSMap_cubeBox G ε)
        (continuous_cubeIFSMap G ε) (fun i ↦ (injective_cubeIFSMap G ε i).injOn)
        (finite_cubeCorners G) (cubeCorners_subset_cubeBox G)
        (by rw [interpNodes_cubeIFSMap_cubeCorners]; exact cubeCorners_subset_cubeGridSet G)
        hjoin (isRBWellDefined_cubeGrid_dim_one G ε hjoin) hs
      Tendsto (fun r : ℕ ↦
        (axisBoxCoverNumber (Metric.diam (cubeBox G) / (N : ℝ) ^ r)
          (graphSpaceIsometryEquiv 1 '' graphOf fStar) : ℝ) / ((N : ℝ) ^ (2 - η)) ^ r)
        atTop atTop) :
    let G := uniformCubeGrid 1 N (by omega) a b hab
    let fStar := fractalInterpFun (iUnion_cubeIFSMap_cubeBox G ε)
      (continuous_cubeIFSMap G ε) (fun i ↦ (injective_cubeIFSMap G ε i).injOn)
      (finite_cubeCorners G) (cubeCorners_subset_cubeBox G)
      (by rw [interpNodes_cubeIFSMap_cubeCorners]; exact cubeCorners_subset_cubeGridSet G)
      hjoin (isRBWellDefined_cubeGrid_dim_one G ε hjoin) hs
    ENNReal.ofReal (1 + Real.logb (N : ℝ) (scaleMinInfSum s)) ≤
        Metric.lowerBoxDim (graphOf fStar) ∧
      Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
      Metric.upperBoxDim (graphOf fStar) ≤
        ENNReal.ofReal (1 + Real.logb (N : ℝ) (scaleNormSum s)) := by
  let G := uniformCubeGrid 1 N (by omega) a b hab
  exact boxDim_uniformInterval_fifGraph_bounds h2 a b hab ε hη hs_osc hq_osc
    (fun i x ↦ fractalInterpFun_functional_eq (iUnion_cubeIFSMap_cubeBox G ε)
      (continuous_cubeIFSMap G ε) (fun j ↦ (injective_cubeIFSMap G ε j).injOn)
      (finite_cubeCorners G) (cubeCorners_subset_cubeBox G)
      (by rw [interpNodes_cubeIFSMap_cubeCorners]; exact cubeCorners_subset_cubeGridSet G)
      hjoin (isRBWellDefined_cubeGrid_dim_one G ε hjoin) hs i x _)
    hγ₀ hlim

/-- **Corollary 4.2**: for an equally spaced $N$-subdivision ($N \ge 2$) of $[a_0, b_0]$ with
continuous bounded-variation scaling and offset functions $s_i, q_i$ and non-collinear
interpolation points ($L \ne 0$), if $\gamma_{1, 0} > 1$, or ($L > 0$ and $\gamma_{2, 0} > 1$),
or ($L < 0$ and $\gamma_{3, 0} > 1$), then
$1 + \log_N(\gamma_0) \le \underline{\dim}_{\mathrm{B}}(G_{f^*}) \le
\overline{\dim}_{\mathrm{B}}(G_{f^*}) \le 1 + \log_N(\gamma)$. -/
theorem boxDim_uniformInterval_fifGraph_of_bv {N : ℕ} (h2 : 2 ≤ N)
    (a b : Fin 1 → ℝ) (hab : ∀ u : Fin 1, a u < b u)
    (ε : ∀ u : Fin 1, Fin ((uniformCubeGrid 1 N (by omega) a b hab).subdiv u) → Bool)
    {s q : CubeIndex (uniformCubeGrid 1 N (by omega) a b hab) →
      C(cubeBox (uniformCubeGrid 1 N (by omega) a b hab), ℝ)}
    (hs_bv : ∀ i, BoundedVariationOn
      (Set.IccExtend
        (cubeLeftEndpoint_le_cubeRightEndpoint (uniformCubeGrid 1 N (by omega) a b hab) 0)
        (s i ∘ cubeIntervalIsometryEquiv (uniformCubeGrid 1 N (by omega) a b hab)))
      (Set.Icc (a 0) (b 0)))
    (hq_bv : ∀ i, BoundedVariationOn
      (Set.IccExtend
        (cubeLeftEndpoint_le_cubeRightEndpoint (uniformCubeGrid 1 N (by omega) a b hab) 0)
        (q i ∘ cubeIntervalIsometryEquiv (uniformCubeGrid 1 N (by omega) a b hab)))
      (Set.Icc (a 0) (b 0)))
    {fStar : C(cubeBox (uniformCubeGrid 1 N (by omega) a b hab), ℝ)}
    (hf : ∀ (i : CubeIndex (uniformCubeGrid 1 N (by omega) a b hab))
      (x : cubeBox (uniformCubeGrid 1 N (by omega) a b hab)),
      fStar ⟨cubeIFSMap (uniformCubeGrid 1 N (by omega) a b hab) ε i x.1,
        mapsTo_of_iUnion_image_eq
          (iUnion_cubeIFSMap_cubeBox (uniformCubeGrid 1 N (by omega) a b hab) ε) i x.2⟩ =
        s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin 1) → ℝ}
    {y₁ y₂ y₃ : cubeBox (uniformCubeGrid 1 N (by omega) a b hab)} {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (hL_ne : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ≠ 0)
    (hnoncol : 1 < scaleWeightSumAffine0 s q ∨
      (0 < p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ∧ 1 < scaleWeightSumConcave0 s q) ∨
      (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0 ∧ 1 < scaleWeightSumConvex0 s q)) :
    ENNReal.ofReal (1 + Real.logb (N : ℝ) (scaleMinInfSum s)) ≤
        Metric.lowerBoxDim (graphOf fStar) ∧
      Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
      Metric.upperBoxDim (graphOf fStar) ≤
        ENNReal.ofReal (1 + Real.logb (N : ℝ) (scaleNormSum s)) := by
  let G := uniformCubeGrid 1 N (by omega) a b hab
  let K := cubeBox G
  have : Nonempty K := (cubeBox_nonempty G).to_subtype
  let r : CubeIndex G → ℝ := fun i ↦ cubeCoordRatio G 0 (i 0)
  obtain ⟨hcard, hr_eq, hΛ, _, hmin_side, hdiam⟩ := uniformInterval_params h2 a b hab
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN1
  have hlogb_eq_one : Real.logb (ifsLambda r) (Fintype.card (CubeIndex G) : ℝ) = 1 := by
    rw [hcard, hΛ, Real.logb_self_eq_one hN1]
  have hs_osc : ∀ i, MemOscSpace K (cubeIFSMap G ε) r 1 (s i) := fun i ↦ by
    rw [← hlogb_eq_one]
    refine (memOscSpace_cubeIFSMap_dim_one_iff_boundedVariationOn_comp G h2 ε (s i)).mpr
      ⟨(s i).continuous, ?_⟩
    simpa only [G, cubeLeftEndpoint_uniformCubeGrid, cubeRightEndpoint_uniformCubeGrid]
      using hs_bv i
  have hq_osc : ∀ i, MemOscSpace K (cubeIFSMap G ε) r 1 (q i) := fun i ↦ by
    rw [← hlogb_eq_one]
    refine (memOscSpace_cubeIFSMap_dim_one_iff_boundedVariationOn_comp G h2 ε (q i)).mpr
      ⟨(q i).continuous, ?_⟩
    simpa only [G, cubeLeftEndpoint_uniformCubeGrid, cubeRightEndpoint_uniformCubeGrid]
      using hq_bv i
  have hsim : ∀ i : CubeIndex G,
      IsSimilarityWith (1 / (N : ℝ)) (cubeIFSMap G ε i) := fun i ↦
    ⟨by positivity, by rw [one_div]; exact inv_lt_one_of_one_lt₀ hN1,
      (isContractingSimilarity_cubeIFSMap_uniformCubeGrid 1 N (by omega) h2 a b hab ε i).dist_eq⟩
  have hlK : ∀ i : CubeIndex G, MapsTo (cubeIFSMap G ε i) K K :=
    mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε)
  set L : ℝ := p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)
  have hD_pos : 0 < Metric.diam K := by rw [hdiam]; exact sub_pos.mpr (hab 0)
  have hL_pos_abs : 0 < |L| := abs_pos.mpr hL_ne
  obtain ⟨γ, hγ1, hγ_le, hosc_tot⟩ : ∃ γ : ℝ, 1 < γ ∧ γ ≤ scaleMinInfSum s ∧
      ∀ k : ℕ, γ ^ k * |L| ≤ totalOsc K (cubeIFSMap G ε) k fStar := by
    rcases hnoncol with h1 | ⟨hL_pos, h2γ⟩ | ⟨hL_neg, h3γ⟩
    · refine ⟨scaleWeightSumAffine0 s q, h1, scaleWeightSumAffine0_le_scaleMinInfSum s q, ?_⟩
      intro k
      rw [scaleWeightSumAffine0_def, ← sum_wordsOfLengthFinset_wordProd _ k, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ ↦ oscOnPiece_fif_ge_of_noncollinear_affine0
        (isCompact_cubeBox G) hsim hlK hf hμ0 hμ1 hy₃ hp₁ hp₂ hp₃ w
    · refine ⟨scaleWeightSumConcave0 s q, h2γ, scaleWeightSumConcave0_le_scaleMinInfSum s q, ?_⟩
      intro k
      rw [scaleWeightSumConcave0_def, ← sum_wordsOfLengthFinset_wordProd _ k, Finset.sum_mul,
        abs_of_pos hL_pos]
      exact Finset.sum_le_sum fun w _ ↦ oscOnPiece_fif_ge_of_noncollinear_concave0
        (isCompact_cubeBox G) hsim hlK hf hμ0 hμ1 hy₃ hp₁ hp₂ hp₃ w
    · refine ⟨scaleWeightSumConvex0 s q, h3γ, scaleWeightSumConvex0_le_scaleMinInfSum s q, ?_⟩
      intro k
      rw [scaleWeightSumConvex0_def, ← sum_wordsOfLengthFinset_wordProd _ k, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ ↦ oscOnPiece_fif_ge_of_noncollinear_convex0
        (isCompact_cubeBox G) hsim hlK hf hμ0 hμ1 hy₃ hp₁ hp₂ hp₃ hL_neg w
  have hγ₀ : (N : ℝ) ^ (1 - (1 : ℝ)) < scaleMinInfSum s := by
    rw [sub_self, Real.rpow_zero]
    exact hγ1.trans_le hγ_le
  have hlim : Tendsto (fun m : ℕ ↦
      (axisBoxCoverNumber (Metric.diam K / (N : ℝ) ^ m)
        (graphSpaceIsometryEquiv 1 '' graphOf fStar) : ℝ) / ((N : ℝ) ^ (2 - (1 : ℝ))) ^ m)
      atTop atTop := by
    have hlow_N : ∀ m : ℕ, (|L| / (3 * Metric.diam K)) * γ ^ m ≤
        (axisBoxCoverNumber (Metric.diam K / (N : ℝ) ^ m)
          (graphSpaceIsometryEquiv 1 '' graphOf fStar) : ℝ) / ((N : ℝ) ^ (2 - (1 : ℝ))) ^ m := by
      intro m
      have hosc := totalOsc_le_three_mul_delta_mul_axisBoxCoverNumber_dim_one G ε
        (by positivity : (0 : ℝ) < 1 / (N : ℝ)) (fun i ↦ (hr_eq i).ge) fStar m
      have hδ_eq : cubeMinSide G * (1 / (N : ℝ)) ^ m = Metric.diam K / (N : ℝ) ^ m := by
        rw [hmin_side, ← hdiam, div_eq_mul_inv, one_mul, inv_pow, div_eq_mul_inv]
      rw [hδ_eq] at hosc
      have hstep : γ ^ m * |L| ≤ 3 * (Metric.diam K / (N : ℝ) ^ m) *
          (axisBoxCoverNumber (Metric.diam K / (N : ℝ) ^ m)
            (graphSpaceIsometryEquiv 1 '' graphOf fStar) : ℝ) := (hosc_tot m).trans hosc
      have h21 : ((N : ℝ) ^ (2 - (1 : ℝ))) ^ m = (N : ℝ) ^ m := by
        rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
      rw [h21, le_div_iff₀ (pow_pos hN0 m), mul_assoc (|L| / (3 * Metric.diam K)),
        div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 3 * Metric.diam K)]
      calc |L| * (γ ^ m * (N : ℝ) ^ m) ≤
            (3 * (Metric.diam K / (N : ℝ) ^ m) *
              (axisBoxCoverNumber (Metric.diam K / (N : ℝ) ^ m)
                (graphSpaceIsometryEquiv 1 '' graphOf fStar) : ℝ)) * (N : ℝ) ^ m := by
            rw [← mul_assoc, mul_comm |L|]
            exact mul_le_mul_of_nonneg_right hstep (pow_nonneg hN0.le m)
        _ = (axisBoxCoverNumber (Metric.diam K / (N : ℝ) ^ m)
              (graphSpaceIsometryEquiv 1 '' graphOf fStar) : ℝ) *
            (3 * Metric.diam K) * (((N : ℝ) ^ m)⁻¹ * (N : ℝ) ^ m) := by
            rw [div_eq_mul_inv]; ring
        _ = (axisBoxCoverNumber (Metric.diam K / (N : ℝ) ^ m)
              (graphSpaceIsometryEquiv 1 '' graphOf fStar) : ℝ) * (3 * Metric.diam K) := by
            rw [inv_mul_cancel₀ (pow_ne_zero m hN0.ne'), mul_one]
    have htend_lhs : Tendsto (fun m : ℕ ↦ (|L| / (3 * Metric.diam K)) * γ ^ m) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hγ1).const_mul_atTop (by positivity)
    exact tendsto_atTop_mono hlow_N htend_lhs
  exact boxDim_uniformInterval_fifGraph_bounds h2 a b hab ε ⟨zero_lt_one, le_rfl⟩ hs_osc hq_osc
    hf hγ₀ hlim

/-- **Corollary 4.2 specialized to `fractalInterpFun`**. -/
theorem boxDim_uniformInterval_fractalInterpFun_of_bv {N : ℕ} (h2 : 2 ≤ N)
    (a b : Fin 1 → ℝ) (hab : ∀ u : Fin 1, a u < b u)
    (ε : ∀ u : Fin 1, Fin ((uniformCubeGrid 1 N (by omega) a b hab).subdiv u) → Bool)
    {p : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s q : CubeIndex (uniformCubeGrid 1 N (by omega) a b hab) →
      C(cubeBox (uniformCubeGrid 1 N (by omega) a b hab), ℝ)}
    (hjoin : IsJoinUp (cubeBox (uniformCubeGrid 1 N (by omega) a b hab))
      (cubeIFSMap (uniformCubeGrid 1 N (by omega) a b hab) ε)
      (cubeCorners (uniformCubeGrid 1 N (by omega) a b hab)) p s q)
    (hs : maxScaleNorm s < 1)
    (hs_bv : ∀ i, BoundedVariationOn
      (Set.IccExtend
        (cubeLeftEndpoint_le_cubeRightEndpoint (uniformCubeGrid 1 N (by omega) a b hab) 0)
        (s i ∘ cubeIntervalIsometryEquiv (uniformCubeGrid 1 N (by omega) a b hab)))
      (Set.Icc (a 0) (b 0)))
    (hq_bv : ∀ i, BoundedVariationOn
      (Set.IccExtend
        (cubeLeftEndpoint_le_cubeRightEndpoint (uniformCubeGrid 1 N (by omega) a b hab) 0)
        (q i ∘ cubeIntervalIsometryEquiv (uniformCubeGrid 1 N (by omega) a b hab)))
      (Set.Icc (a 0) (b 0)))
    {y₁ y₂ y₃ : cubeBox (uniformCubeGrid 1 N (by omega) a b hab)}
    (hy₁ : y₁.1 ∈ cubeGridSet (uniformCubeGrid 1 N (by omega) a b hab))
    (hy₂ : y₂.1 ∈ cubeGridSet (uniformCubeGrid 1 N (by omega) a b hab))
    (hy₃V : y₃.1 ∈ cubeGridSet (uniformCubeGrid 1 N (by omega) a b hab))
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hL_ne : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ≠ 0)
    (hnoncol : 1 < scaleWeightSumAffine0 s q ∨
      (0 < p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) ∧ 1 < scaleWeightSumConcave0 s q) ∨
      (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0 ∧ 1 < scaleWeightSumConvex0 s q)) :
    let G := uniformCubeGrid 1 N (by omega) a b hab
    let fStar := fractalInterpFun (iUnion_cubeIFSMap_cubeBox G ε)
      (continuous_cubeIFSMap G ε) (fun i ↦ (injective_cubeIFSMap G ε i).injOn)
      (finite_cubeCorners G) (cubeCorners_subset_cubeBox G)
      (by rw [interpNodes_cubeIFSMap_cubeCorners]; exact cubeCorners_subset_cubeGridSet G)
      hjoin (isRBWellDefined_cubeGrid_dim_one G ε hjoin) hs
    ENNReal.ofReal (1 + Real.logb (N : ℝ) (scaleMinInfSum s)) ≤
        Metric.lowerBoxDim (graphOf fStar) ∧
      Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
      Metric.upperBoxDim (graphOf fStar) ≤
        ENNReal.ofReal (1 + Real.logb (N : ℝ) (scaleNormSum s)) := by
  let G := uniformCubeGrid 1 N (by omega) a b hab
  have hi := fun (y : cubeBox G) (hy : y.1 ∈ cubeGridSet G) ↦
    fractalInterpFun_eq_on_interpNodes (iUnion_cubeIFSMap_cubeBox G ε)
      (continuous_cubeIFSMap G ε) (fun i ↦ (injective_cubeIFSMap G ε i).injOn)
      (finite_cubeCorners G) (cubeCorners_subset_cubeBox G)
      (by rw [interpNodes_cubeIFSMap_cubeCorners]; exact cubeCorners_subset_cubeGridSet G)
      hjoin (isRBWellDefined_cubeGrid_dim_one G ε hjoin) hs y
      (by rwa [interpNodes_cubeIFSMap_cubeCorners])
  exact boxDim_uniformInterval_fifGraph_of_bv h2 a b hab ε hs_bv hq_bv
    (fun i x ↦ fractalInterpFun_functional_eq (iUnion_cubeIFSMap_cubeBox G ε)
      (continuous_cubeIFSMap G ε) (fun j ↦ (injective_cubeIFSMap G ε j).injOn)
      (finite_cubeCorners G) (cubeCorners_subset_cubeBox G)
      (by rw [interpNodes_cubeIFSMap_cubeCorners]; exact cubeCorners_subset_cubeGridSet G)
      hjoin (isRBWellDefined_cubeGrid_dim_one G ε hjoin) hs i x _)
    hμ0 hμ1 hy₃ (hi y₁ hy₁) (hi y₂ hy₂) (hi y₃ hy₃V) hL_ne hnoncol

end UniformIntervalDimensions

end Papers.arxiv_2410_03144
