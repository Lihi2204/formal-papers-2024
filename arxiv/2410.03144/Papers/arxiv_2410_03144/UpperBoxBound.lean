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


public import Papers.arxiv_2410_03144.FractalInterpolation
public import Papers.arxiv_2410_03144.OscillationSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Upper Box-Dimension Bounds for Fractal Interpolation Functions

This module formalizes Theorem 4.1 (`\label{912thm1}`) of R. Pasupathi, *"Box dimension of
fractal functions on attractors"* (`arXiv:2410.03144v1`), in Lean with standard axioms, proving
that for a fractal interpolation function $f^*$ with $s_i, q_i \in \mathcal{C}^\eta(K)$,
$\dim_{\mathrm{H}}(K) \le \dim_{\mathrm{H}}(G_{f^*}) \le \underline{\dim}_{\mathrm{B}}(G_{f^*})
\le \overline{\dim}_{\mathrm{B}}(G_{f^*}) \le 1 - \eta' + \log_\Lambda N$ when
$\gamma \le N / \Lambda^{\eta'}$ and $\le 1 + \log_\Lambda \gamma$ when
$\gamma > N / \Lambda^{\eta'}$.

## Main declarations

- `Papers.«arxiv-2410.03144».scaleNormSum`, `Papers.«arxiv-2410.03144».effectiveHolderExp`,
  `Papers.«arxiv-2410.03144».upperBoxDim_fifGraph_le_of_le`,
  `Papers.«arxiv-2410.03144».upperBoxDim_fifGraph_le_of_gt`,
  `Papers.«arxiv-2410.03144».upperBoxDim_fractalInterpFun_le_of_le`,
  `Papers.«arxiv-2410.03144».upperBoxDim_fractalInterpFun_le_of_gt`: upper box-counting dimension
  bounds for fractal interpolation graphs when $s_i, q_i \in \mathcal{C}^\eta(K)$.

## Source correspondence

- `arXiv:2410.03144v1`, Section 4, Theorem 4.1 (`\label{912thm1}`, `boxdimfifa.tex`, lines 329–384):
  `scaleNormSum`, `effectiveHolderExp`, `upperBoxDim_fifGraph_le_of_le`,
  `upperBoxDim_fifGraph_le_of_gt`, `upperBoxDim_fractalInterpFun_le_of_le`,
  `upperBoxDim_fractalInterpFun_le_of_gt`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_03144

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Section 4.1: Upper Box-Dimension Bounds (Theorem 4.1) -/

section UpperBoxDimBounds

/-- Total vertical scaling norm sum $\gamma := \sum_{i \in \iota} \|s_i\|_\infty$. -/
noncomputable def scaleNormSum {m : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K] (s : ι → C(K, ℝ)) : ℝ :=
  ∑ i : ι, ‖s i‖

lemma scaleNormSum_def {m : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K] (s : ι → C(K, ℝ)) :
    scaleNormSum s = ∑ i : ι, ‖s i‖ := rfl

lemma scaleNormSum_nonneg {m : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K] (s : ι → C(K, ℝ)) :
    0 ≤ scaleNormSum s := Finset.sum_nonneg fun i _ ↦ norm_nonneg (s i)

lemma norm_le_scaleNormSum {m : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K] (s : ι → C(K, ℝ)) (i : ι) :
    ‖s i‖ ≤ scaleNormSum s := Finset.single_le_sum (fun j _ ↦ norm_nonneg (s j)) (Finset.mem_univ i)

/-- Effective Hölder exponent $\eta' := \min\{1, \eta\}$. -/
def effectiveHolderExp (η : ℝ) : ℝ := min 1 η

lemma effectiveHolderExp_def (η : ℝ) : effectiveHolderExp η = min 1 η := rfl
lemma effectiveHolderExp_le_one (η : ℝ) : effectiveHolderExp η ≤ 1 := min_le_left 1 η
lemma effectiveHolderExp_le (η : ℝ) : effectiveHolderExp η ≤ η := min_le_right 1 η
lemma effectiveHolderExp_nonneg {η : ℝ} (hη : 0 ≤ η) : 0 ≤ effectiveHolderExp η :=
  le_min zero_le_one hη

private lemma iUnion_ifsCell_wordsOfLengthFinset {X ι : Type*} [Fintype ι]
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

private lemma dist_wordMap_le_inv_ifsLambda_pow_of_contraction {m : ℕ} {ι : Type*}
    [Fintype ι] [Nonempty ι] {r : ι → ℝ} (hr0 : ∀ i : ι, 0 < r i)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hc : ∀ i : ι, IsContractionWith (r i) (l i))
    (w : Dynamics.Word ι) (x y : EuclideanSpace ℝ (Fin m)) :
    dist (Dynamics.wordMap l w x) (Dynamics.wordMap l w y) ≤
      ((ifsLambda r)⁻¹) ^ w.length * dist x y := by
  have hmax_nn : 0 ≤ (ifsLambda r)⁻¹ := by rw [inv_ifsLambda]; exact (ifsMaxRatio_pos hr0).le
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.length_cons, pow_succ', Dynamics.wordMap_cons]
    calc dist (l i (Dynamics.wordMap l w x)) (l i (Dynamics.wordMap l w y))
        ≤ r i * dist (Dynamics.wordMap l w x) (Dynamics.wordMap l w y) := (hc i).dist_le _ _
      _ ≤ (ifsLambda r)⁻¹ * (((ifsLambda r)⁻¹) ^ w.length * dist x y) :=
        mul_le_mul (r_le_inv_ifsLambda r i) ih dist_nonneg hmax_nn
      _ = (ifsLambda r)⁻¹ * ((ifsLambda r)⁻¹) ^ w.length * dist x y := by ring

private lemma oscOnPiece_cons_fif_le {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K] (hK : IsCompact K) (hK_ne : K.Nonempty)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hlc : ∀ i : ι, Continuous (l i)) (hcov : (⋃ i : ι, l i '' K) = K)
    {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K),
      fStar ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = s i x * fStar x + q i x)
    (i : ι) (w : Dynamics.Word ι) :
    oscOnPiece K l (i :: w) fStar ≤
      ‖s i‖ * oscOnPiece K l w fStar + ‖fStar‖ * oscOnPiece K l w (s i) +
        oscOnPiece K l w (q i) := by
  have hlK : ∀ j : ι, MapsTo (l j) K K := mapsTo_of_iUnion_image_eq hcov
  refine oscOnPiece_le_of_forall_abs_sub_le hK hK_ne hlc hlK (i :: w) fStar.continuous
    fun x hx x' hx' ↦ ?_
  rw [mem_ifsCellSub_iff, Dynamics.ifsCell_cons] at hx hx'
  rcases hx with ⟨y₀, hy₀, hxy⟩; rcases hx' with ⟨y₀', hy₀', hxy'⟩
  let y : K := ⟨y₀, Dynamics.ifsCell_subset_of_mapsTo (fun j ↦ (hlK j).image_subset) w hy₀⟩
  let y' : K := ⟨y₀', Dynamics.ifsCell_subset_of_mapsTo (fun j ↦ (hlK j).image_subset) w hy₀'⟩
  have hy_sub : y ∈ ifsCellSub K l w := hy₀
  have hy'_sub : y' ∈ ifsCellSub K l w := hy₀'
  rw [show x = ⟨l i y.1, hlK i y.2⟩ from Subtype.ext hxy.symm,
    show x' = ⟨l i y'.1, hlK i y'.2⟩ from Subtype.ext hxy'.symm, hf i y, hf i y']
  have hid : (s i y * fStar y + q i y) - (s i y' * fStar y' + q i y') =
      s i y * (fStar y - fStar y') + (s i y - s i y') * fStar y' + (q i y - q i y') := by ring
  rw [hid]
  have hs_le : |s i y| ≤ ‖s i‖ := by simpa only [Real.norm_eq_abs] using (s i).norm_coe_le_norm y
  have hf_le : |fStar y'| ≤ ‖fStar‖ := by
    simpa only [Real.norm_eq_abs] using fStar.norm_coe_le_norm y'
  calc |s i y * (fStar y - fStar y') + (s i y - s i y') * fStar y' + (q i y - q i y')|
      ≤ |s i y| * |fStar y - fStar y'| + |s i y - s i y'| * |fStar y'| + |q i y - q i y'| := by
        rw [← abs_mul, ← abs_mul]
        exact (abs_add_le _ _).trans
          (add_le_add_left (abs_add_le _ _) (|q i y - q i y'|))
    _ ≤ ‖s i‖ * oscOnPiece K l w fStar + ‖fStar‖ * oscOnPiece K l w (s i) +
          oscOnPiece K l w (q i) := by
        have h1 := mul_le_mul hs_le
          (abs_sub_le_oscOnPiece hK hlc hlK fStar.continuous hy_sub hy'_sub)
          (abs_nonneg _) (norm_nonneg _)
        have h2 := mul_le_mul
          (abs_sub_le_oscOnPiece hK hlc hlK (s i).continuous hy_sub hy'_sub) hf_le
          (abs_nonneg _) (oscOnPiece_nonneg hK hK_ne hlc hlK w (s i).continuous)
        have h3 := abs_sub_le_oscOnPiece hK hlc hlK (q i).continuous hy_sub hy'_sub
        linarith

private lemma totalOsc_succ_fif_le {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K] (hK : IsCompact K) (hK_ne : K.Nonempty)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hlc : ∀ i : ι, Continuous (l i)) (hcov : (⋃ i : ι, l i '' K) = K)
    {r : ι → ℝ} (hΛ : 1 < ifsLambda r) {η : ℝ}
    {s q : ι → C(K, ℝ)} (hs_osc : ∀ i : ι, MemOscSpace K l r η (s i))
    (hq_osc : ∀ i : ι, MemOscSpace K l r η (q i)) {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K),
      fStar ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = s i x * fStar x + q i x)
    {k : ℕ} (hk : 1 ≤ k) :
    totalOsc K l (k + 1) fStar ≤
      scaleNormSum s * totalOsc K l k fStar +
        (∑ i : ι, (‖fStar‖ * oscSeminorm K l r η (s i) + oscSeminorm K l r η (q i))) *
          (Fintype.card ι : ℝ) ^ k * (ifsLambda r) ^ (-(k : ℝ) * η) := by
  rw [totalOsc_succ]
  calc ∑ i : ι, ∑ w ∈ Dynamics.wordsOfLengthFinset ι k, oscOnPiece K l (i :: w) fStar
      ≤ ∑ i : ι, (‖s i‖ * totalOsc K l k fStar + ‖fStar‖ * totalOsc K l k (s i) +
          totalOsc K l k (q i)) := Finset.sum_le_sum fun i _ ↦ by
        calc ∑ w ∈ Dynamics.wordsOfLengthFinset ι k, oscOnPiece K l (i :: w) fStar
            ≤ ∑ w ∈ Dynamics.wordsOfLengthFinset ι k,
                (‖s i‖ * oscOnPiece K l w fStar + ‖fStar‖ * oscOnPiece K l w (s i) +
                  oscOnPiece K l w (q i)) :=
              Finset.sum_le_sum fun w _ ↦ oscOnPiece_cons_fif_le hK hK_ne hlc hcov hf i w
          _ = ‖s i‖ * totalOsc K l k fStar + ‖fStar‖ * totalOsc K l k (s i) +
                totalOsc K l k (q i) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, totalOsc_def]
    _ ≤ scaleNormSum s * totalOsc K l k fStar +
          (∑ i : ι, (‖fStar‖ * oscSeminorm K l r η (s i) + oscSeminorm K l r η (q i))) *
            (Fintype.card ι : ℝ) ^ k * (ifsLambda r) ^ (-(k : ℝ) * η) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, scaleNormSum_def, add_assoc]
        refine add_le_add_right ?_ (scaleNormSum s * totalOsc K l k fStar)
        have hsum_eq : (∑ i : ι, ‖fStar‖ * totalOsc K l k (s i)) +
            ∑ i : ι, totalOsc K l k (q i) =
            ∑ i : ι, (‖fStar‖ * totalOsc K l k (s i) + totalOsc K l k (q i)) :=
          Finset.sum_add_distrib.symm
        have hrhs : (∑ x : ι, ‖fStar‖ * oscSeminorm K l r η (s x) +
            ∑ x : ι, oscSeminorm K l r η (q x)) *
            (Fintype.card ι : ℝ) ^ k * (ifsLambda r) ^ (-(k : ℝ) * η) =
            ∑ i : ι, (‖fStar‖ * oscSeminorm K l r η (s i) + oscSeminorm K l r η (q i)) *
              (Fintype.card ι : ℝ) ^ k * (ifsLambda r) ^ (-(k : ℝ) * η) := by
          simp only [← Finset.sum_add_distrib, Finset.sum_mul]
        rw [hsum_eq, hrhs]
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

private lemma axisBoxCoverNumber_graphOf_le {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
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
      have hdiff : proj x₂ - proj x₁ ≤ δ := by
        calc proj x₂ - proj x₁ ≤ |x₂.1 j - x₁.1 j| := le_abs_self _
          _ ≤ dist x₂.1 x₁.1 := by
              rw [← Real.norm_eq_abs, dist_eq_norm]; exact PiLp.norm_apply_le (x₂.1 - x₁.1) j
          _ = dist (Dynamics.wordMap l w y₂.1) (Dynamics.wordMap l w y₁.1) := by rw [hy₁, hy₂]
          _ ≤ ((ifsLambda r)⁻¹) ^ k * Metric.diam K := by
              rw [← hw_len]
              exact (dist_wordMap_le_inv_ifsLambda_pow_of_contraction hr0 hc w y₂.1 y₁.1).trans
                (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hK.isBounded y₂.2 y₁.2)
                  (pow_nonneg (inv_nonneg.mpr (ifsLambda_pos hr0).le) _))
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
      (iUnion_ifsCell_wordsOfLengthFinset hcov k).symm ▸ x.2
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

private lemma recurrence_bound_of_le {V : ℕ → ℝ} {A B C₀ : ℝ}
    (hV : ∀ n : ℕ, 0 ≤ V n) (hB : 0 ≤ B) (hAB : A ≤ B)
    (hrec : ∀ n : ℕ, V (n + 2) ≤ A * V (n + 1) + C₀ * B ^ (n + 1)) (n : ℕ) :
    V (n + 1) ≤ (V 1 + (n : ℝ) * C₀) * B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc V (n + 2) ≤ A * V (n + 1) + C₀ * B ^ (n + 1) := hrec n
      _ ≤ B * ((V 1 + (n : ℝ) * C₀) * B ^ n) + C₀ * B ^ (n + 1) :=
          add_le_add (mul_le_mul hAB ih (hV (n + 1)) hB) le_rfl
      _ = (V 1 + ((n + 1 : ℕ) : ℝ) * C₀) * B ^ (n + 1) := by push_cast; rw [pow_succ']; ring

private lemma recurrence_bound_of_gt {V : ℕ → ℝ} {A B C₀ : ℝ}
    (hB : 0 < B) (hBA : B < A) (hC₀ : 0 ≤ C₀)
    (hrec : ∀ n : ℕ, V (n + 2) ≤ A * V (n + 1) + C₀ * B ^ (n + 1)) (n : ℕ) :
    V (n + 1) ≤ (V 1 + C₀ / (1 - B / A)) * A ^ n := by
  have hA : 0 < A := hB.trans hBA; set θ : ℝ := B / A
  have hθ0 : 0 ≤ θ := div_nonneg hB.le hA.le
  have hθ1 : θ < 1 := (div_lt_one hA).mpr hBA
  have hsum : ∀ k : ℕ,
      V (k + 1) ≤ (V 1 + C₀ * ∑ j ∈ Finset.range k, θ ^ (j + 1)) * A ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hBpow : B ^ (k + 1) = θ ^ (k + 1) * A ^ (k + 1) := by
        dsimp [θ]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hA.ne')]
      calc V (k + 2) ≤ A * V (k + 1) + C₀ * B ^ (k + 1) := hrec k
        _ ≤ A * ((V 1 + C₀ * ∑ j ∈ Finset.range k, θ ^ (j + 1)) * A ^ k) +
              C₀ * (θ ^ (k + 1) * A ^ (k + 1)) := by
            rw [hBpow]; exact add_le_add (mul_le_mul_of_nonneg_left ih hA.le) le_rfl
        _ = (V 1 + C₀ * ∑ j ∈ Finset.range (k + 1), θ ^ (j + 1)) * A ^ (k + 1) := by
            rw [Finset.sum_range_succ, pow_succ']; ring
  have hgeom : ∑ j ∈ Finset.range n, θ ^ (j + 1) ≤ 1 / (1 - θ) := by
    have h1 : (∑ j ∈ Finset.range (n + 1), θ ^ j) * (1 - θ) = 1 - θ ^ (n + 1) := by
      have hg := geom_sum_mul θ (n + 1); linarith
    have h2 : ∑ j ∈ Finset.range (n + 1), θ ^ j ≤ 1 / (1 - θ) :=
      (le_div_iff₀ (sub_pos.mpr hθ1)).mpr (by linarith [pow_nonneg hθ0 (n + 1)])
    calc ∑ j ∈ Finset.range n, θ ^ (j + 1)
        ≤ ∑ j ∈ Finset.range (n + 1), θ ^ j := by rw [Finset.sum_range_succ']; linarith [pow_zero θ]
      _ ≤ 1 / (1 - θ) := h2
  calc V (n + 1) ≤ (V 1 + C₀ * ∑ j ∈ Finset.range n, θ ^ (j + 1)) * A ^ n := hsum n
    _ ≤ (V 1 + C₀ * (1 / (1 - θ))) * A ^ n := mul_le_mul_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_left hgeom hC₀) (V 1)) (pow_nonneg hA.le n)
    _ = (V 1 + C₀ / (1 - B / A)) * A ^ n := by dsimp [θ]; ring

private lemma tendsto_log_nat_succ_div_atTop_zero :
    Tendsto (fun n : ℕ ↦ Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).comp
      tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)).const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq (fun n ↦ ?_) (fun n ↦ ?_)
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)))
      (by positivity)
  · set x : ℝ := ((n + 1 : ℕ) : ℝ); have hx_pos : 0 < x := by positivity
    have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)
      rw [Real.log_sqrt hx_pos.le] at h1; linarith
    calc Real.log x / x ≤ (2 * Real.sqrt x) / x := div_le_div_of_nonneg_right hlog_le hx_pos.le
      _ = (2 * Real.sqrt x) / (Real.sqrt x * Real.sqrt x) := by rw [Real.mul_self_sqrt hx_pos.le]
      _ = 2 * (Real.sqrt x)⁻¹ := by field_simp [(Real.sqrt_pos.mpr hx_pos).ne']

private lemma upperBoxDim_fifGraph_le_of_branch_bound {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K] (hK : IsCompact K) (hK_ne : K.Nonempty)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {r : ι → ℝ} (hr0 : ∀ i : ι, 0 < r i) (hr1 : ∀ i : ι, r i < 1)
    (hc : ∀ i : ι, IsContractionWith (r i) (l i)) (hcov : (⋃ i : ι, l i '' K) = K)
    {η : ℝ} {s q : ι → C(K, ℝ)}
    (hs_osc : ∀ i : ι, MemOscSpace K l r η (s i))
    (hq_osc : ∀ i : ι, MemOscSpace K l r η (q i)) {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K),
      fStar ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = s i x * fStar x + q i x)
    {G : ℝ} (hG1 : 1 ≤ G)
    (hV_step : 0 < Metric.diam K →
      let Λ : ℝ := ifsLambda r
      let N : ℝ := (Fintype.card ι : ℝ)
      let η' : ℝ := effectiveHolderExp η
      let B : ℝ := N * Λ ^ (1 - η')
      let V : ℕ → ℝ := fun k ↦ totalOsc K l k fStar / (Metric.diam K * Λ⁻¹ ^ k)
      let C₀ : ℝ := (Λ / Metric.diam K) *
        ∑ i : ι, (‖fStar‖ * oscSeminorm K l r η (s i) + oscSeminorm K l r η (q i))
      (∀ k : ℕ, 0 ≤ V k) → 0 ≤ C₀ → 1 ≤ B → (∀ k : ℕ, N ^ k ≤ B ^ k) →
      (∀ n : ℕ, V (n + 2) ≤ (Λ * scaleNormSum s) * V (n + 1) + C₀ * B ^ (n + 1)) →
      ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, V (n + 1) + N ^ (n + 1) ≤ M * ((n + 1 : ℕ) : ℝ) * G ^ (n + 1)) :
    dimH K ≤ dimH (graphOf fStar) ∧
      dimH (graphOf fStar) ≤ Metric.lowerBoxDim (graphOf fStar) ∧
      Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
      Metric.upperBoxDim (graphOf fStar) ≤
        ENNReal.ofReal (Real.log G / Real.log (ifsLambda r)) := by
  refine ⟨dimH_le_dimH_graphOf fStar, Metric.dimH_le_lowerBoxDim _,
    Metric.lowerBoxDim_le_upperBoxDim _, ?_⟩
  by_cases hdiam0 : Metric.diam K = 0
  · have hK_sub : K.Subsingleton := fun x hx y hy ↦
      dist_eq_zero.mp (le_antisymm
        ((Metric.dist_le_diam_of_mem hK.isBounded hx hy).trans_eq hdiam0) dist_nonneg)
    have hG_sub : (graphOf fStar).Subsingleton := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      have hxy : x = y := Subtype.ext (hK_sub x.2 y.2); subst hxy; rfl
    rw [hG_sub.finite.upperBoxDim_eq_zero]; exact zero_le
  · have hdiam : 0 < Metric.diam K := lt_of_le_of_ne Metric.diam_nonneg (Ne.symm hdiam0)
    have hlc : ∀ i : ι, Continuous (l i) := fun i ↦ (hc i).continuous
    have hlK : ∀ i : ι, MapsTo (l i) K K := mapsTo_of_iUnion_image_eq hcov
    let Λ : ℝ := ifsLambda r; let N : ℝ := (Fintype.card ι : ℝ)
    let η' : ℝ := effectiveHolderExp η; let B : ℝ := N * Λ ^ (1 - η')
    let V : ℕ → ℝ := fun k ↦ totalOsc K l k fStar / (Metric.diam K * Λ⁻¹ ^ k)
    let C₀ : ℝ := (Λ / Metric.diam K) *
      ∑ i : ι, (‖fStar‖ * oscSeminorm K l r η (s i) + oscSeminorm K l r η (q i))
    have hΛ1 : 1 < Λ := one_lt_ifsLambda hr0 hr1
    have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ1
    have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := ι))
    have hV_nn : ∀ k : ℕ, 0 ≤ V k := fun k ↦
      div_nonneg (totalOsc_nonneg hK hK_ne hlc hlK k fStar.continuous)
        (mul_nonneg hdiam.le (pow_nonneg (inv_nonneg.mpr hΛ0.le) k))
    have hC₀_nn : 0 ≤ C₀ := mul_nonneg (div_nonneg hΛ0.le hdiam.le) (Finset.sum_nonneg fun i _ ↦
      add_nonneg (mul_nonneg (norm_nonneg _) (oscSeminorm_nonneg K l r η (s i)))
        (oscSeminorm_nonneg K l r η (q i)))
    have hΛ_pow_ge1 : 1 ≤ Λ ^ (1 - η') := Real.one_le_rpow hΛ1.le
      (sub_nonneg.mpr (effectiveHolderExp_le_one η))
    have hB1 : 1 ≤ B := by dsimp [B]; nlinarith
    have hN_le_B : ∀ k : ℕ, N ^ k ≤ B ^ k := fun k ↦ by
      dsimp [B]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) k
    have hrec : ∀ n : ℕ, V (n + 2) ≤ (Λ * scaleNormSum s) * V (n + 1) + C₀ * B ^ (n + 1) := by
      intro n
      have hosc := totalOsc_succ_fif_le hK hK_ne hlc hcov hΛ1 hs_osc hq_osc hf
        (Nat.succ_le_succ (Nat.zero_le n))
      let S : ℝ := ∑ i : ι, (‖fStar‖ * oscSeminorm K l r η (s i) + oscSeminorm K l r η (q i))
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ add_nonneg
        (mul_nonneg (norm_nonneg _) (oscSeminorm_nonneg K l r η (s i)))
        (oscSeminorm_nonneg K l r η (q i))
      let δ1 : ℝ := Metric.diam K * Λ⁻¹ ^ (n + 1)
      have hδ2_eq : Metric.diam K * Λ⁻¹ ^ (n + 2) = δ1 * Λ⁻¹ := by dsimp [δ1]; rw [pow_succ]; ring
      have hdiv_step : ∀ x : ℝ, x / (Metric.diam K * Λ⁻¹ ^ (n + 2)) = Λ * (x / δ1) := fun x ↦ by
        rw [hδ2_eq, div_mul_eq_div_div, div_inv_eq_mul]; ring
      have hpow_inv : (Λ⁻¹ ^ (n + 1))⁻¹ = Λ ^ (((n + 1 : ℕ) : ℝ)) := by
        rw [inv_pow, inv_inv, Real.rpow_natCast]
      have heq1 : Λ * (N ^ (n + 1) * Λ ^ (-((n + 1 : ℕ) : ℝ) * η) / δ1) =
          (Λ / Metric.diam K) * (N ^ (n + 1) * Λ ^ (((n + 1 : ℕ) : ℝ) * (1 - η))) := by
        dsimp [δ1]; rw [div_mul_eq_div_div, div_eq_mul_inv _ (Λ⁻¹ ^ (n + 1)), hpow_inv]
        have hexp : (((n + 1 : ℕ) : ℝ)) * (1 - η) =
            -((n + 1 : ℕ) : ℝ) * η + ((n + 1 : ℕ) : ℝ) := by ring
        rw [hexp, Real.rpow_add hΛ0]; ring
      have hB_pow : B ^ (n + 1) = N ^ (n + 1) * Λ ^ (((n + 1 : ℕ) : ℝ) * (1 - η')) := by
        dsimp [B]; rw [mul_pow, ← Real.rpow_natCast (Λ ^ (1 - η')) (n + 1),
          ← Real.rpow_mul hΛ0.le, mul_comm (1 - η')]
      have hrpow_step : Λ * (N ^ (n + 1) * Λ ^ (-((n + 1 : ℕ) : ℝ) * η) / δ1) ≤
          (Λ / Metric.diam K) * B ^ (n + 1) := by
        rw [heq1, hB_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hΛ1.le (mul_le_mul_of_nonneg_left
            (sub_le_sub_left (effectiveHolderExp_le η) 1) (Nat.cast_nonneg _))) (by positivity))
          (div_nonneg hΛ0.le hdiam.le)
      calc V (n + 2)
          ≤ (scaleNormSum s * totalOsc K l (n + 1) fStar +
              S * N ^ (n + 1) * Λ ^ (-((n + 1 : ℕ) : ℝ) * η)) /
              (Metric.diam K * Λ⁻¹ ^ (n + 2)) :=
            div_le_div_of_nonneg_right hosc
              (mul_nonneg hdiam.le (pow_nonneg (inv_nonneg.mpr hΛ0.le) _))
        _ = (Λ * scaleNormSum s) * V (n + 1) +
              S * (Λ * (N ^ (n + 1) * Λ ^ (-((n + 1 : ℕ) : ℝ) * η) / δ1)) := by
            rw [add_div, hdiv_step, hdiv_step]; dsimp [V, δ1]; ring
        _ ≤ (Λ * scaleNormSum s) * V (n + 1) + S * ((Λ / Metric.diam K) * B ^ (n + 1)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hrpow_step hS_nn) _
        _ = (Λ * scaleNormSum s) * V (n + 1) + C₀ * B ^ (n + 1) := by dsimp [C₀, S]; ring
    obtain ⟨M, hM, hVG⟩ := hV_step hdiam hV_nn hC₀_nn hB1 hN_le_B hrec
    let F : Set (EuclideanSpace ℝ (Fin (m + 1))) := graphSpaceIsometryEquiv m '' graphOf fStar
    have hF_ne : F.Nonempty := (nonempty_graphOf fStar hK_ne).image _
    have hF_bdd : Bornology.IsBounded F :=
      ((isCompact_graphOf hK fStar.continuous).image
        (graphSpaceIsometryEquiv m).continuous).isBounded
    let ρ : ℝ := Λ⁻¹; have hρ0 : 0 < ρ := inv_pos.mpr hΛ0
    have hρ1 : ρ < 1 := inv_lt_one_of_one_lt₀ hΛ1
    have hlogΛ_pos : 0 < Real.log Λ := Real.log_pos hΛ1
    have hneg_log_ρ : -Real.log ρ = Real.log Λ := by dsimp [ρ]; rw [Real.log_inv, neg_neg]
    rw [← upperBoxDim_image_graphSpaceIsometryEquiv m (graphOf fStar)]
    change Metric.upperBoxDim F ≤ _
    rw [upperBoxDim_eq_limsup_axisBoxCoverNumber_pow hF_ne hF_bdd hdiam hρ0 hρ1]
    have h_ev_den : ∀ᶠ n : ℕ in atTop, 0 < Real.log (1 / (Metric.diam K * ρ ^ (n + 1))) := by
      have htend0 : Tendsto (fun n : ℕ ↦ Metric.diam K * ρ ^ (n + 1)) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp
          (tendsto_add_atTop_nat 1)).const_mul (Metric.diam K)
      filter_upwards [htend0.eventually (gt_mem_nhds zero_lt_one)] with n hlt1
      rw [one_div, Real.log_inv]
      exact neg_pos.mpr (Real.log_neg (mul_pos hdiam (pow_pos hρ0 _)) hlt1)
    have h_den_lim :
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / Real.log (1 / (Metric.diam K * ρ ^ (n + 1))))
          atTop (𝓝 ((Real.log Λ)⁻¹)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (-Real.log (Metric.diam K)) * ((n + 1 : ℕ) : ℝ)⁻¹ +
          Real.log Λ) atTop (𝓝 (Real.log Λ)) := by
        have ht := ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
          (tendsto_add_atTop_nat 1)).const_mul (-Real.log (Metric.diam K))
        simpa using ht.add tendsto_const_nhds
      refine (h0.inv₀ hlogΛ_pos.ne').congr' ?_
      filter_upwards [eventually_ge_atTop 0] with n _
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [one_div, Real.log_inv, Real.log_mul hdiam.ne' (pow_ne_zero _ hρ0.ne'),
        Real.log_pow, neg_add,
        show -(((n + 1 : ℕ) : ℝ) * Real.log ρ) = ((n + 1 : ℕ) : ℝ) * (-Real.log ρ) by ring,
        hneg_log_ρ]
      field_simp [hn1_pos.ne']
    let g : ℕ → ℝ := fun n ↦
      (Real.log M + Real.log ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * Real.log G) /
        Real.log (1 / (Metric.diam K * ρ ^ (n + 1)))
    have hg_lim : Tendsto g atTop (𝓝 (Real.log G / Real.log Λ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.log M / Real.log (1 / (Metric.diam K * ρ ^ (n + 1))))
          atTop (𝓝 0) := by
        have hm := (((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
          (tendsto_add_atTop_nat 1)).const_mul (Real.log M)).mul h_den_lim
        simp only [mul_zero, zero_mul] at hm; refine hm.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with n _
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        dsimp only [Function.comp_def]
        field_simp [hn1_pos.ne']
      have h2 : Tendsto (fun n : ℕ ↦
          Real.log ((n + 1 : ℕ) : ℝ) / Real.log (1 / (Metric.diam K * ρ ^ (n + 1))))
          atTop (𝓝 0) := by
        have hm := tendsto_log_nat_succ_div_atTop_zero.mul h_den_lim
        simp only [zero_mul] at hm; refine hm.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with n _
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        field_simp [hn1_pos.ne']
      have h3 : Tendsto (fun n : ℕ ↦
          (((n + 1 : ℕ) : ℝ) * Real.log G) / Real.log (1 / (Metric.diam K * ρ ^ (n + 1))))
          atTop (𝓝 (Real.log G / Real.log Λ)) := by
        have hm := h_den_lim.const_mul (Real.log G)
        rw [← div_eq_mul_inv] at hm; exact hm.congr fun n ↦ by ring
      have hsum := (h1.add h2).add h3; rw [zero_add, zero_add] at hsum
      exact hsum.congr fun n ↦ by dsimp [g]; ring
    have hg_enn : Tendsto (fun n ↦ ENNReal.ofReal (g n)) atTop
        (𝓝 (ENNReal.ofReal (Real.log G / Real.log Λ))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hg_lim
    have hev_le :
        (fun n : ℕ ↦ ENNReal.ofReal
          (Real.log (axisBoxCoverNumber (Metric.diam K * ρ ^ (n + 1)) F : ℝ) /
            Real.log (1 / (Metric.diam K * ρ ^ (n + 1))))) ≤ᶠ[atTop]
          fun n : ℕ ↦ ENNReal.ofReal (g n) := by
      filter_upwards [h_ev_den] with n hden
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hden.le)
      have hδ_pos : 0 < Metric.diam K * ρ ^ (n + 1) := mul_pos hdiam (pow_pos hρ0 _)
      have hcov_n := (axisBoxCoverNumber_graphOf_le hK hK_ne hr0 hc hcov hδ_pos (n + 1)
        (by dsimp [ρ, Λ]; rw [mul_comm])).trans (hVG n)
      have hN_pos : (0 : ℝ) < (axisBoxCoverNumber (Metric.diam K * ρ ^ (n + 1)) F : ℝ) := by
        exact_mod_cast axisBoxCoverNumber_pos hδ_pos hF_ne hF_bdd
      have hG_pos : 0 < G := zero_lt_one.trans_le hG1
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      calc Real.log (axisBoxCoverNumber (Metric.diam K * ρ ^ (n + 1)) F : ℝ)
          ≤ Real.log (M * ((n + 1 : ℕ) : ℝ) * G ^ (n + 1)) := Real.log_le_log hN_pos hcov_n
        _ = Real.log M + Real.log ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * Real.log G := by
            rw [Real.log_mul (mul_pos hM hn1_pos).ne' (pow_ne_zero _ hG_pos.ne'),
              Real.log_mul hM.ne' hn1_pos.ne', Real.log_pow]
    rw [← limsup_nat_add
      (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log (axisBoxCoverNumber (Metric.diam K * ρ ^ k) F : ℝ) /
          Real.log (1 / (Metric.diam K * ρ ^ k)))) 1]
    exact (limsup_le_limsup hev_le).trans_eq hg_enn.limsup_eq

/-- **Theorem 4.1 (Case (i))**: when $s_i, q_i \in \mathcal{C}^\eta(K)$ and
$\gamma = \sum_{i \in \iota} \|s_i\|_\infty \le N / \Lambda^{\eta'}$ with $\eta' = \min\{1, \eta\}$,
$\dim_{\mathrm{H}}(K) \le \dim_{\mathrm{H}}(G_{f^*}) \le \underline{\dim}_{\mathrm{B}}(G_{f^*})
\le \overline{\dim}_{\mathrm{B}}(G_{f^*}) \le 1 - \eta' + \log_\Lambda N$. -/
theorem upperBoxDim_fifGraph_le_of_le {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K] (hK : IsCompact K) (hK_ne : K.Nonempty)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {r : ι → ℝ} (hr0 : ∀ i : ι, 0 < r i) (hr1 : ∀ i : ι, r i < 1)
    (hc : ∀ i : ι, IsContractionWith (r i) (l i)) (hcov : (⋃ i : ι, l i '' K) = K)
    {η : ℝ} {s q : ι → C(K, ℝ)}
    (hs_osc : ∀ i : ι, MemOscSpace K l r η (s i)) (hq_osc : ∀ i : ι, MemOscSpace K l r η (q i))
    {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K),
      fStar ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = s i x * fStar x + q i x)
    (hγ : scaleNormSum s ≤ (Fintype.card ι : ℝ) / (ifsLambda r) ^ (effectiveHolderExp η)) :
    dimH K ≤ dimH (graphOf fStar) ∧ dimH (graphOf fStar) ≤ Metric.lowerBoxDim (graphOf fStar) ∧
      Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
      Metric.upperBoxDim (graphOf fStar) ≤
        ENNReal.ofReal
          (1 - effectiveHolderExp η + Real.logb (ifsLambda r) (Fintype.card ι : ℝ)) := by
  have hΛ1 : 1 < ifsLambda r := one_lt_ifsLambda hr0 hr1
  have hΛ0 : 0 < ifsLambda r := zero_lt_one.trans hΛ1
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := ι))
  have hΛ_pow : 1 ≤ (ifsLambda r) ^ (1 - effectiveHolderExp η) :=
    Real.one_le_rpow hΛ1.le (sub_nonneg.mpr (effectiveHolderExp_le_one η))
  have hG1 : 1 ≤ (Fintype.card ι : ℝ) * (ifsLambda r) ^ (1 - effectiveHolderExp η) := by nlinarith
  have hmain := upperBoxDim_fifGraph_le_of_branch_bound hK hK_ne hr0 hr1 hc hcov hs_osc hq_osc hf
    hG1 fun _ hV_nn hC₀_nn hB1 hN_le_B hrec ↦ by
      have hAB : ifsLambda r * scaleNormSum s ≤
          (Fintype.card ι : ℝ) * (ifsLambda r) ^ (1 - effectiveHolderExp η) := by
        have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hΛ0 (effectiveHolderExp η))).mp hγ
        calc ifsLambda r * scaleNormSum s
            = scaleNormSum s * (ifsLambda r) ^ (effectiveHolderExp η) *
                (ifsLambda r) ^ (1 - effectiveHolderExp η) := by
              rw [mul_assoc, ← Real.rpow_add hΛ0, add_sub_cancel, Real.rpow_one, mul_comm]
          _ ≤ (Fintype.card ι : ℝ) * (ifsLambda r) ^ (1 - effectiveHolderExp η) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hΛ0.le _)
      have hV_bd := recurrence_bound_of_le hV_nn (zero_le_one.trans hB1) hAB hrec
      set B := (Fintype.card ι : ℝ) * (ifsLambda r) ^ (1 - effectiveHolderExp η)
      set V1 := totalOsc K l 1 fStar / (Metric.diam K * (ifsLambda r)⁻¹ ^ 1)
      set C₀ := (ifsLambda r / Metric.diam K) *
        ∑ i : ι, (‖fStar‖ * oscSeminorm K l r η (s i) + oscSeminorm K l r η (q i))
      refine ⟨V1 + C₀ + 1, by linarith [hV_nn 1, hC₀_nn], fun n ↦ ?_⟩
      have hBn_le : B ^ n ≤ B ^ (n + 1) := pow_le_pow_right₀ hB1 (Nat.le_succ n)
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have hn1_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hV1_nn : 0 ≤ V1 := hV_nn 1
      calc _ ≤ (V1 + (n : ℝ) * C₀) * B ^ n + B ^ (n + 1) :=
            add_le_add (hV_bd n) (hN_le_B (n + 1))
        _ ≤ (V1 + ((n + 1 : ℕ) : ℝ) * C₀) * B ^ (n + 1) + B ^ (n + 1) := add_le_add
            (mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_right hn_le hC₀_nn) V1)
              hBn_le (pow_nonneg (zero_le_one.trans hB1) n) (by positivity)) le_rfl
        _ = (V1 + ((n + 1 : ℕ) : ℝ) * C₀ + 1) * B ^ (n + 1) := by ring
        _ ≤ (V1 + C₀ + 1) * ((n + 1 : ℕ) : ℝ) * B ^ (n + 1) := by
            have h1 : V1 + ((n + 1 : ℕ) : ℝ) * C₀ + 1 ≤
                (V1 + C₀ + 1) * ((n + 1 : ℕ) : ℝ) := by nlinarith
            exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (zero_le_one.trans hB1) (n + 1))
  have hlog_eq :
      Real.log ((Fintype.card ι : ℝ) * (ifsLambda r) ^ (1 - effectiveHolderExp η)) /
        Real.log (ifsLambda r) =
      1 - effectiveHolderExp η + Real.logb (ifsLambda r) (Fintype.card ι : ℝ) := by
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hΛ0 _).ne',
      Real.log_rpow hΛ0, add_div, mul_div_cancel_right₀ _ (Real.log_pos hΛ1).ne',
      Real.logb, add_comm]
  rwa [hlog_eq] at hmain

/-- **Theorem 4.1 (Case (ii))**: when $s_i, q_i \in \mathcal{C}^\eta(K)$ and
$\gamma = \sum_{i \in \iota} \|s_i\|_\infty > N / \Lambda^{\eta'}$ with $\eta' = \min\{1, \eta\}$,
$\dim_{\mathrm{H}}(K) \le \dim_{\mathrm{H}}(G_{f^*}) \le \underline{\dim}_{\mathrm{B}}(G_{f^*})
\le \overline{\dim}_{\mathrm{B}}(G_{f^*}) \le 1 + \log_\Lambda \gamma$. -/
theorem upperBoxDim_fifGraph_le_of_gt {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K] (hK : IsCompact K) (hK_ne : K.Nonempty)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {r : ι → ℝ} (hr0 : ∀ i : ι, 0 < r i) (hr1 : ∀ i : ι, r i < 1)
    (hc : ∀ i : ι, IsContractionWith (r i) (l i)) (hcov : (⋃ i : ι, l i '' K) = K)
    {η : ℝ} {s q : ι → C(K, ℝ)}
    (hs_osc : ∀ i : ι, MemOscSpace K l r η (s i)) (hq_osc : ∀ i : ι, MemOscSpace K l r η (q i))
    {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K),
      fStar ⟨l i x.1, mapsTo_of_iUnion_image_eq hcov i x.2⟩ = s i x * fStar x + q i x)
    (hγ : (Fintype.card ι : ℝ) / (ifsLambda r) ^ (effectiveHolderExp η) < scaleNormSum s) :
    dimH K ≤ dimH (graphOf fStar) ∧ dimH (graphOf fStar) ≤ Metric.lowerBoxDim (graphOf fStar) ∧
      Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
      Metric.upperBoxDim (graphOf fStar) ≤
        ENNReal.ofReal (1 + Real.logb (ifsLambda r) (scaleNormSum s)) := by
  have hΛ1 : 1 < ifsLambda r := one_lt_ifsLambda hr0 hr1
  have hΛ0 : 0 < ifsLambda r := zero_lt_one.trans hΛ1
  have hN1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := ι))
  have hΛ_pow : 1 ≤ (ifsLambda r) ^ (1 - effectiveHolderExp η) :=
    Real.one_le_rpow hΛ1.le (sub_nonneg.mpr (effectiveHolderExp_le_one η))
  have hB1 : 1 ≤ (Fintype.card ι : ℝ) * (ifsLambda r) ^ (1 - effectiveHolderExp η) := by nlinarith
  have hBA : (Fintype.card ι : ℝ) * (ifsLambda r) ^ (1 - effectiveHolderExp η) <
      ifsLambda r * scaleNormSum s := by
    have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hΛ0 (effectiveHolderExp η))).mp hγ
    calc (Fintype.card ι : ℝ) * (ifsLambda r) ^ (1 - effectiveHolderExp η)
        < (scaleNormSum s * (ifsLambda r) ^ (effectiveHolderExp η)) *
            (ifsLambda r) ^ (1 - effectiveHolderExp η) :=
          mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hΛ0 _)
      _ = ifsLambda r * scaleNormSum s := by
          rw [mul_assoc, ← Real.rpow_add hΛ0, add_sub_cancel, Real.rpow_one, mul_comm]
  have hG1 : 1 ≤ ifsLambda r * scaleNormSum s := hB1.trans hBA.le
  have hmain := upperBoxDim_fifGraph_le_of_branch_bound hK hK_ne hr0 hr1 hc hcov hs_osc hq_osc hf
    hG1 fun _ hV_nn hC₀_nn _ hN_le_B hrec ↦ by
      have hV_bd := recurrence_bound_of_gt
        (V := fun k ↦ totalOsc K l k fStar / (Metric.diam K * (ifsLambda r)⁻¹ ^ k))
        (zero_lt_one.trans_le hB1) hBA hC₀_nn hrec
      set B := (Fintype.card ι : ℝ) * (ifsLambda r) ^ (1 - effectiveHolderExp η)
      set A := ifsLambda r * scaleNormSum s
      set V1 := totalOsc K l 1 fStar / (Metric.diam K * (ifsLambda r)⁻¹ ^ 1)
      set C₀ := (ifsLambda r / Metric.diam K) *
        ∑ i : ι, (‖fStar‖ * oscSeminorm K l r η (s i) + oscSeminorm K l r η (q i))
      have hθ_lt1 : B / A < 1 := (div_lt_one (zero_lt_one.trans_le hG1)).mpr hBA
      have hdiv_nn : 0 ≤ C₀ / (1 - B / A) := div_nonneg hC₀_nn (sub_nonneg.mpr hθ_lt1.le)
      have hbase_nn : 0 ≤ V1 + C₀ / (1 - B / A) + 1 := by linarith [hV_nn 1]
      refine ⟨V1 + C₀ / (1 - B / A) + 1, by linarith [hV_nn 1], fun n ↦ ?_⟩
      have hAn_le : A ^ n ≤ A ^ (n + 1) := pow_le_pow_right₀ hG1 (Nat.le_succ n)
      have hn1_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      calc _ ≤ (V1 + C₀ / (1 - B / A)) * A ^ n + A ^ (n + 1) := add_le_add (hV_bd n)
            ((hN_le_B (n + 1)).trans (pow_le_pow_left₀ (zero_le_one.trans hB1) hBA.le _))
        _ ≤ (V1 + C₀ / (1 - B / A) + 1) * A ^ (n + 1) := by
            have := mul_le_mul_of_nonneg_left hAn_le (add_nonneg (hV_nn 1) hdiv_nn); linarith
        _ ≤ (V1 + C₀ / (1 - B / A) + 1) * ((n + 1 : ℕ) : ℝ) * A ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg (zero_le_one.trans hG1) (n + 1))
  have hγ_pos : 0 < scaleNormSum s :=
    lt_of_lt_of_le (div_pos (by positivity) (Real.rpow_pos_of_pos hΛ0 _)) hγ.le
  have hlog_eq : Real.log (ifsLambda r * scaleNormSum s) / Real.log (ifsLambda r) =
      1 + Real.logb (ifsLambda r) (scaleNormSum s) := by
    rw [Real.log_mul hΛ0.ne' hγ_pos.ne', add_div, div_self (Real.log_pos hΛ1).ne', Real.logb]
  rwa [hlog_eq] at hmain

/-- **Theorem 4.1 (Case (i)) specialized to `fractalInterpFun`**. -/
theorem upperBoxDim_fractalInterpFun_le_of_le {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {K V₀ : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K] (hK : IsCompact K) (hK_ne : K.Nonempty)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {r : ι → ℝ} (hr0 : ∀ i : ι, 0 < r i) (hr1 : ∀ i : ι, r i < 1)
    (hc : ∀ i : ι, IsContractionWith (r i) (l i)) (hcov : (⋃ i : ι, l i '' K) = K)
    (hl_inj : ∀ i : ι, Set.InjOn (l i) K) (hV₀_fin : V₀.Finite) (hV₀K : V₀ ⊆ K)
    (hV₀V : V₀ ⊆ interpNodes l V₀) {p : EuclideanSpace ℝ (Fin m) → ℝ} {η : ℝ}
    {s q : ι → C(K, ℝ)} (hjoin : IsJoinUp K l V₀ p s q)
    (hwd : IsRBWellDefined K l V₀ p s q) (hs : maxScaleNorm s < 1)
    (hs_osc : ∀ i : ι, MemOscSpace K l r η (s i)) (hq_osc : ∀ i : ι, MemOscSpace K l r η (q i))
    (hγ : scaleNormSum s ≤ (Fintype.card ι : ℝ) / (ifsLambda r) ^ (effectiveHolderExp η)) :
    let fStar := fractalInterpFun hcov (fun i ↦ (hc i).continuous) hl_inj hV₀_fin hV₀K hV₀V
      hjoin hwd hs
    dimH K ≤ dimH (graphOf fStar) ∧ dimH (graphOf fStar) ≤ Metric.lowerBoxDim (graphOf fStar) ∧
      Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
      Metric.upperBoxDim (graphOf fStar) ≤
        ENNReal.ofReal (1 - effectiveHolderExp η + Real.logb (ifsLambda r) (Fintype.card ι : ℝ)) :=
  upperBoxDim_fifGraph_le_of_le hK hK_ne hr0 hr1 hc hcov hs_osc hq_osc
    (fun i x ↦ fractalInterpFun_functional_eq hcov (fun i ↦ (hc i).continuous) hl_inj hV₀_fin
      hV₀K hV₀V hjoin hwd hs i x _) hγ

/-- **Theorem 4.1 (Case (ii)) specialized to `fractalInterpFun`**. -/
theorem upperBoxDim_fractalInterpFun_le_of_gt {m : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    {K V₀ : Set (EuclideanSpace ℝ (Fin m))} [CompactSpace K] (hK : IsCompact K) (hK_ne : K.Nonempty)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {r : ι → ℝ} (hr0 : ∀ i : ι, 0 < r i) (hr1 : ∀ i : ι, r i < 1)
    (hc : ∀ i : ι, IsContractionWith (r i) (l i)) (hcov : (⋃ i : ι, l i '' K) = K)
    (hl_inj : ∀ i : ι, Set.InjOn (l i) K) (hV₀_fin : V₀.Finite) (hV₀K : V₀ ⊆ K)
    (hV₀V : V₀ ⊆ interpNodes l V₀) {p : EuclideanSpace ℝ (Fin m) → ℝ} {η : ℝ}
    {s q : ι → C(K, ℝ)} (hjoin : IsJoinUp K l V₀ p s q)
    (hwd : IsRBWellDefined K l V₀ p s q) (hs : maxScaleNorm s < 1)
    (hs_osc : ∀ i : ι, MemOscSpace K l r η (s i)) (hq_osc : ∀ i : ι, MemOscSpace K l r η (q i))
    (hγ : (Fintype.card ι : ℝ) / (ifsLambda r) ^ (effectiveHolderExp η) < scaleNormSum s) :
    let fStar := fractalInterpFun hcov (fun i ↦ (hc i).continuous) hl_inj hV₀_fin hV₀K hV₀V
      hjoin hwd hs
    dimH K ≤ dimH (graphOf fStar) ∧ dimH (graphOf fStar) ≤ Metric.lowerBoxDim (graphOf fStar) ∧
      Metric.lowerBoxDim (graphOf fStar) ≤ Metric.upperBoxDim (graphOf fStar) ∧
      Metric.upperBoxDim (graphOf fStar) ≤
        ENNReal.ofReal (1 + Real.logb (ifsLambda r) (scaleNormSum s)) :=
  upperBoxDim_fifGraph_le_of_gt hK hK_ne hr0 hr1 hc hcov hs_osc hq_osc
    (fun i x ↦ fractalInterpFun_functional_eq hcov (fun i ↦ (hc i).continuous) hl_inj hV₀_fin
      hV₀K hV₀V hjoin hwd hs i x _) hγ

end UpperBoxDimBounds

end Papers.arxiv_2410_03144
