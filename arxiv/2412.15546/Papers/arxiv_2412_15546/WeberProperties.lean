module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhao-Rong Lai, Xiaotian Wu, Liangda Fang, Ziliang Chen, and Cheng Li,
   "De-singularity Subgradient for the $q$-th-Powered $\ell_p$-Norm Weber Location Problem",
   arXiv:2412.15546 (v2), https://arxiv.org/abs/2412.15546.
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2412_15546.WeberModel

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Analytical Properties of the Weber Location Objective: Convexity, Minimizers, and Gradients

Continuity, convexity, strict convexity, coercivity, compactness of sublevel sets, existence and
uniqueness of global minimizers, differentiability loci, and Fermat's subgradient rule for
`Papers.arxiv_2412_15546.weberCost` on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2412_15546.continuous_weberCost`,
  `Papers.arxiv_2412_15546.convexOn_weberCost`,
  `Papers.arxiv_2412_15546.strictConvexOn_weberCost_of_one_lt_q`,
  `Papers.arxiv_2412_15546.strictConvexOn_weberCost_of_not_collinear`: continuity, convexity, and
  strict convexity under `1 < q` or non-collinearity of the data points.
- `Papers.arxiv_2412_15546.tendsto_weberCost_cocompact`,
  `Papers.arxiv_2412_15546.isCompact_sublevel_weberCost`,
  `Papers.arxiv_2412_15546.exists_isMinOn_weberCost`,
  `Papers.arxiv_2412_15546.existsUnique_isMinOn_weberCost`: coercivity, compact sublevel sets,
  and existence/uniqueness of global minimizers.
- `Papers.arxiv_2412_15546.hasGradientAt_weberCost_of_notMem_singularSet`,
  `Papers.arxiv_2412_15546.hasGradientAt_weberCost_of_notMem_range`,
  `Papers.arxiv_2412_15546.hasGradientAt_weberCost_of_one_lt_q`,
  `Papers.arxiv_2412_15546.isMinOn_weberCost_iff_zero_mem_subdifferential`: gradients outside
  singular sets (and everywhere for `1 < q`) together with Fermat's subgradient rule.

## Source correspondence

- `arXiv:2412.15546v2` (`AAAI_qppnwaws.tex`):
  - Section 3: convexity, strict convexity, coercivity, and
    existence/uniqueness of minimizers.
  - Sections 1 & 3.2: gradients of
    `weberCost` and Fermat's optimality rule in `TauCeti.subdifferential`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2412_15546

/-! ### Continuity, Convexity, Coercivity, and Existence of Minimizers -/

section ObjectiveProperties

private lemma sum_combo_mul_eq {m : ℕ} (ξ f g : Fin m → ℝ) (a b : ℝ) :
    (∑ i : Fin m, ξ i * (a * f i + b * g i)) =
      a * (∑ i : Fin m, ξ i * f i) + b * (∑ i : Fin m, ξ i * g i) := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma combo_sub_eq {d : ℕ} {a b : ℝ} (hab : a + b = 1)
    (u v w : EuclideanSpace ℝ (Fin d)) :
    (a • u + b • v) - w = a • (u - w) + b • (v - w) := by
  calc (a • u + b • v) - w = (a • u + b • v) - (a + b) • w := by rw [hab, one_smul]
    _ = a • (u - w) + b • (v - w) := by rw [add_smul, smul_sub, smul_sub]; abel

private lemma exists_not_sameRay_of_not_collinear {m d : ℕ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)} (hcol : ¬ Collinear ℝ (Set.range x))
    {u v : EuclideanSpace ℝ (Fin d)} (huv : u ≠ v) :
    ∃ i : Fin m, ¬ SameRay ℝ (u - x i) (v - x i) := by
  by_contra! hray
  apply hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨u, v - u, ?_⟩
  rintro _ ⟨i, rfl⟩
  rcases eq_or_ne (u - x i) 0 with hu0 | hu0
  · refine ⟨0, ?_⟩
    rw [zero_smul, vadd_eq_add, zero_add]
    exact (sub_eq_zero.1 hu0).symm
  rcases eq_or_ne (v - x i) 0 with hv0 | hv0
  · refine ⟨1, ?_⟩
    rw [one_smul, vadd_eq_add, sub_add_cancel]
    exact (sub_eq_zero.1 hv0).symm
  obtain ⟨r₁, r₂, -, hr₂, hsmul⟩ := (hray i).exists_pos hu0 hv0
  have hne : r₁ - r₂ ≠ 0 := by
    intro heq
    have hr : r₁ = r₂ := sub_eq_zero.1 heq
    rw [hr] at hsmul
    exact huv (sub_left_inj.1 (smul_right_injective _ hr₂.ne' hsmul))
  refine ⟨-r₂ / (r₁ - r₂), ?_⟩
  rw [vadd_eq_add]
  apply smul_right_injective (EuclideanSpace ℝ (Fin d)) hne
  have h' : r₁ • u - r₁ • x i = r₂ • v - r₂ • x i := by
    simpa only [smul_sub] using hsmul
  calc (r₁ - r₂) • x i = r₁ • x i - r₂ • x i := sub_smul _ _ _
    _ = (r₁ • u - (r₁ • u - r₁ • x i)) - r₂ • x i := by abel
    _ = (r₁ • u - (r₂ • v - r₂ • x i)) - r₂ • x i := by rw [h']
    _ = r₁ • u - r₂ • v := by abel
    _ = (r₁ - r₂) • ((-r₂ / (r₁ - r₂)) • (v - u) + u) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ hne]
        match_scalars <;> ring

/-- `weberCost p q x ξ` is continuous on `EuclideanSpace ℝ (Fin d)` when `0 < p` and `0 < q`. -/
theorem continuous_weberCost {m d : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ) :
    Continuous (weberCost p q x ξ) := by
  have hfn : weberCost p q x ξ = fun y ↦ ∑ i : Fin m, ξ i * lpNorm p (y - x i) ^ q :=
    funext (weberCost_def p q x ξ)
  rw [hfn]
  refine continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul ?_
  exact ((continuous_lpNorm hp).comp (continuous_id.sub continuous_const)).rpow_const fun _ ↦
    Or.inr hq.le

/-- `weberCost p q x ξ` is convex on `Set.univ` when `1 ≤ p`, `1 ≤ q`, and `∀ i, 0 ≤ ξ i`. -/
theorem convexOn_weberCost {m d : ℕ} {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 ≤ ξ i) :
    ConvexOn ℝ Set.univ (weberCost p q x ξ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [weberCost_def, smul_eq_mul]
  calc ∑ i : Fin m, ξ i * lpNorm p ((a • u + b • v) - x i) ^ q
      ≤ ∑ i : Fin m, ξ i * (a * lpNorm p (u - x i) ^ q + b * lpNorm p (v - x i) ^ q) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hξ i)
        rw [combo_sub_eq hab u v (x i)]
        simpa only [smul_eq_mul] using
          (convexOn_lpNorm_rpow hp hq).2 (mem_univ (u - x i)) (mem_univ (v - x i)) ha hb hab
    _ = a * ∑ i : Fin m, ξ i * lpNorm p (u - x i) ^ q +
          b * ∑ i : Fin m, ξ i * lpNorm p (v - x i) ^ q :=
        sum_combo_mul_eq ξ (fun i ↦ lpNorm p (u - x i) ^ q) (fun i ↦ lpNorm p (v - x i) ^ q) a b

/-- `weberCost p q x ξ` is strictly convex on `Set.univ` when `1 < p`, `1 < q`, `0 < m`, and
`∀ i, 0 < ξ i`. -/
theorem strictConvexOn_weberCost_of_one_lt_q {m d : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hm : 0 < m) (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) :
    StrictConvexOn ℝ Set.univ (weberCost p q x ξ) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  simp only [weberCost_def, smul_eq_mul]
  calc ∑ i : Fin m, ξ i * lpNorm p ((a • u + b • v) - x i) ^ q
      < ∑ i : Fin m, ξ i * (a * lpNorm p (u - x i) ^ q + b * lpNorm p (v - x i) ^ q) := by
        refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
        refine mul_lt_mul_of_pos_left ?_ (hξ i)
        rw [combo_sub_eq hab u v (x i)]
        have hne : u - x i ≠ v - x i := fun heq ↦ huv (sub_left_inj.1 heq)
        simpa only [smul_eq_mul] using
          (strictConvexOn_lpNorm_rpow hp hq).2 (mem_univ _) (mem_univ _) hne ha hb hab
    _ = a * ∑ i : Fin m, ξ i * lpNorm p (u - x i) ^ q +
          b * ∑ i : Fin m, ξ i * lpNorm p (v - x i) ^ q :=
        sum_combo_mul_eq ξ (fun i ↦ lpNorm p (u - x i) ^ q) (fun i ↦ lpNorm p (v - x i) ^ q) a b

/-- `weberCost p q x ξ` is strictly convex on `Set.univ` when `1 < p`, `1 ≤ q`,
`∀ i, 0 < ξ i`, and the data points `Set.range x` are not collinear. -/
theorem strictConvexOn_weberCost_of_not_collinear {m d : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 ≤ q)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    (hcol : ¬ Collinear ℝ (Set.range x)) :
    StrictConvexOn ℝ Set.univ (weberCost p q x ξ) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hray⟩ := exists_not_sameRay_of_not_collinear hcol huv
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  simp only [weberCost_def, smul_eq_mul]
  calc ∑ i : Fin m, ξ i * lpNorm p ((a • u + b • v) - x i) ^ q
      < ∑ i : Fin m, ξ i * (a * lpNorm p (u - x i) ^ q + b * lpNorm p (v - x i) ^ q) := by
        refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ _, ?_⟩
        · intro i _
          refine mul_le_mul_of_nonneg_left ?_ (hξ i).le
          rw [combo_sub_eq hab u v (x i)]
          simpa only [smul_eq_mul] using
            (convexOn_lpNorm_rpow hp.le hq).2 (mem_univ _) (mem_univ _) ha.le hb.le hab
        · refine mul_lt_mul_of_pos_left ?_ (hξ i₀)
          rw [combo_sub_eq hab u v (x i₀)]
          have hlt := lpNorm_combo_lt_of_not_sameRay hp ha hb hab hray
          calc lpNorm p (a • (u - x i₀) + b • (v - x i₀)) ^ q
              < (a * lpNorm p (u - x i₀) + b * lpNorm p (v - x i₀)) ^ q :=
                Real.rpow_lt_rpow (lpNorm_nonneg _ _) hlt hq0
            _ ≤ a * lpNorm p (u - x i₀) ^ q + b * lpNorm p (v - x i₀) ^ q := by
                simpa only [smul_eq_mul] using (convexOn_rpow hq).2
                  (mem_Ici.2 (lpNorm_nonneg p (u - x i₀)))
                  (mem_Ici.2 (lpNorm_nonneg p (v - x i₀))) ha.le hb.le hab
    _ = a * ∑ i : Fin m, ξ i * lpNorm p (u - x i) ^ q +
          b * ∑ i : Fin m, ξ i * lpNorm p (v - x i) ^ q :=
        sum_combo_mul_eq ξ (fun i ↦ lpNorm p (u - x i) ^ q) (fun i ↦ lpNorm p (v - x i) ^ q) a b

/-- `weberCost p q x ξ` tends to `+∞` along the `cocompact` filter when `1 ≤ p`, `1 ≤ q`,
`0 < m`, and `∀ i, 0 < ξ i`. -/
theorem tendsto_weberCost_cocompact {m d : ℕ} {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hm : 0 < m)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) :
    Tendsto (weberCost p q x ξ) (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hle : ∀ y : EuclideanSpace ℝ (Fin d),
      ξ i₀ * lpNorm p (y - x i₀) ^ q ≤ weberCost p q x ξ y := fun y ↦ by
    rw [weberCost_def]
    exact Finset.single_le_sum
      (f := fun i ↦ ξ i * lpNorm p (y - x i) ^ q)
      (fun i _ ↦ mul_nonneg (hξ i).le (Real.rpow_nonneg (lpNorm_nonneg _ _) _))
      (Finset.mem_univ i₀)
  have hsub : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x i₀)
      (cocompact (EuclideanSpace ℝ (Fin d))) (cocompact (EuclideanSpace ℝ (Fin d))) :=
    (Homeomorph.subRight (x i₀)).isClosedEmbedding.tendsto_cocompact
  have hnorm : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ lpNorm p (y - x i₀))
      (cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
    (tendsto_lpNorm_cocompact hp).comp hsub
  have hrpow : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ lpNorm p (y - x i₀) ^ q)
      (cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
    (tendsto_rpow_atTop (zero_lt_one.trans_le hq)).comp hnorm
  exact tendsto_atTop_mono hle (hrpow.const_mul_atTop (hξ i₀))

/-- Every sublevel set `{y | weberCost p q x ξ y ≤ C}` is compact when `1 ≤ p`, `1 ≤ q`,
`0 < m`, and `∀ i, 0 < ξ i`. -/
theorem isCompact_sublevel_weberCost {m d : ℕ} {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hm : 0 < m)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) (C : ℝ) :
    IsCompact {y | weberCost p q x ξ y ≤ C} := by
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.1
    ((tendsto_weberCost_cocompact hp hq hm x hξ).eventually (eventually_gt_atTop C))
  have hclosed : IsClosed {y | weberCost p q x ξ y ≤ C} :=
    isClosed_le (continuous_weberCost (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hq) x ξ)
      continuous_const
  refine hK.of_isClosed_subset hclosed fun y hy ↦ ?_
  by_contra hnot
  exact not_lt_of_ge hy (hsub hnot)

/-- `weberCost p q x ξ` attains a global minimum on `EuclideanSpace ℝ (Fin d)` when `1 ≤ p`,
`1 ≤ q`, `0 < m`, and `∀ i, 0 < ξ i`. -/
theorem exists_isMinOn_weberCost {m d : ℕ} {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hm : 0 < m)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) :
    ∃ y, IsMinOn (weberCost p q x ξ) Set.univ y := by
  obtain ⟨y, hy⟩ := (continuous_weberCost (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hq) x ξ)
    |>.exists_forall_le (tendsto_weberCost_cocompact hp hq hm x hξ)
  exact ⟨y, fun z _ ↦ hy z⟩

/-- `weberCost p q x ξ` has a unique global minimizer when `1 < p`, `1 ≤ q`, `0 < m`,
`∀ i, 0 < ξ i`, and either `1 < q` or `Set.range x` is not collinear. -/
theorem existsUnique_isMinOn_weberCost {m d : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 ≤ q) (hm : 0 < m)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    (hcond : 1 < q ∨ ¬ Collinear ℝ (Set.range x)) :
    ∃! y, IsMinOn (weberCost p q x ξ) Set.univ y := by
  obtain ⟨y, hy⟩ := exists_isMinOn_weberCost hp.le hq hm x hξ
  have hsc : StrictConvexOn ℝ Set.univ (weberCost p q x ξ) := by
    rcases hcond with hq1 | hcol
    · exact strictConvexOn_weberCost_of_one_lt_q hp hq1 hm x hξ
    · exact strictConvexOn_weberCost_of_not_collinear hp hq x hξ hcol
  exact ⟨y, hy, fun z hz ↦ hsc.eq_of_isMinOn hz hy (mem_univ z) (mem_univ y)⟩

end ObjectiveProperties

/-! ### Gradients and Subdifferential Optimality -/

section GradientsAndOptimality

private lemma hasGradientAt_weberCost_of_terms {m d : ℕ} {p q : ℝ}
    {x : Fin m → EuclideanSpace ℝ (Fin d)} {ξ : Fin m → ℝ} {y v : EuclideanSpace ℝ (Fin d)}
    {g' : Fin m → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i : Fin m, HasGradientAt (fun z ↦ lpNorm p (z - x i) ^ q) (g' i) y)
    (hv : v = ∑ i : Fin m, ξ i • g' i) :
    HasGradientAt (weberCost p q x ξ) v y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin m, ξ i • lpNorm p (z - x i) ^ q)
      (∑ i : Fin m, ξ i • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (g' i)) y := by
    convert HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      (hg i).hasFDerivAt.const_smul (ξ i) using 1
    ext z
    simp only [Finset.sum_apply, Pi.smul_apply]
  have hfn : weberCost p q x ξ = fun z ↦ ∑ i : Fin m, ξ i • lpNorm p (z - x i) ^ q := by
    ext z
    simp [weberCost_def, smul_eq_mul]
  rw [hfn]
  refine hsum.congr_fderiv ?_
  rw [hv, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]

private lemma sum_smul_termGrad_eq_desingSubgrad {m d : ℕ} (p q : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin m, ξ i • WithLp.toLp 2 fun t : Fin d ↦
      if y t = x i t then 0
      else q * lpNorm p (y - x i) ^ (q - p) * |y t - x i t| ^ (p - 2) * (y t - x i t)) =
      desingSubgrad p q x ξ y := by
  ext t
  rw [WithLp.ofLp_sum, Finset.sum_apply, desingSubgrad_apply]
  rw [← Finset.sum_add_sum_compl (singularPoints x y t)]
  have hzero : ∑ i ∈ singularPoints x y t,
      (ξ i • WithLp.toLp 2 fun t' : Fin d ↦
        if y t' = x i t' then 0
        else
          q * lpNorm p (y - x i) ^ (q - p) * |y t' - x i t'| ^ (p - 2) *
            (y t' - x i t')) t = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [mem_singularPoints_iff] at hi
    simp [hi]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : y t ≠ x i t := by
    simpa [mem_singularPoints_iff] using hi
  simp only [PiLp.smul_apply, smul_eq_mul, hne, ↓reduceIte]
  ring

/-- Away from `singularSet x`, `weberCost p q x ξ` is differentiable with gradient
`weberGrad p q x ξ y` when `1 ≤ p` and `1 ≤ q`. -/
theorem hasGradientAt_weberCost_of_notMem_singularSet {m d : ℕ} {p q : ℝ} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ singularSet x) :
    HasGradientAt (weberCost p q x ξ) (weberGrad p q x ξ y) y := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hconst : weberCost p q x ξ = fun _ ↦ weberCost p q x ξ y := by
      ext z
      rw [Subsingleton.elim z y]
    have hgrad0 : weberGrad p q x ξ y = 0 := Subsingleton.elim _ 0
    rw [hconst, hgrad0]
    exact hasGradientAt_const y (weberCost p q x ξ y)
  · have hd0 : 0 < d := Nat.pos_of_ne_zero hd
    rw [← desingSubgrad_eq_weberGrad_of_notMem p q x ξ hy]
    refine hasGradientAt_weberCost_of_terms (fun i ↦ ?_)
      (sum_smul_termGrad_eq_desingSubgrad p q x ξ y).symm
    have hcoord : ∀ t : Fin d, y t ≠ x i t := fun t ht ↦ hy (mem_singularSet_iff.2 ⟨i, t, ht⟩)
    have hne : (1 < p ∧ y ≠ x i) ∨ (p = 1 ∧ ∀ t, y t ≠ x i t) := by
      rcases hp.eq_or_lt with rfl | hp1
      · exact Or.inr ⟨rfl, hcoord⟩
      · refine Or.inl ⟨hp1, fun h ↦ hcoord ⟨0, hd0⟩ ?_⟩
        exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd0⟩) h
    exact hasGradientAt_lpNorm_rpow_of_ne hp hq hne

/-- Away from the data points `Set.range x`, when `1 < p` and `1 ≤ q`, `weberCost p q x ξ` has
gradient `desingSubgrad p q x ξ y`. -/
theorem hasGradientAt_weberCost_of_notMem_range {m d : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 ≤ q)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ Set.range x) :
    HasGradientAt (weberCost p q x ξ) (desingSubgrad p q x ξ y) y := by
  refine hasGradientAt_weberCost_of_terms (fun i ↦ ?_)
    (sum_smul_termGrad_eq_desingSubgrad p q x ξ y).symm
  have hne : y ≠ x i := fun h ↦ hy ⟨i, h.symm⟩
  exact hasGradientAt_lpNorm_rpow_of_ne hp.le hq (Or.inl ⟨hp, hne⟩)

/-- Everywhere on `EuclideanSpace ℝ (Fin d)`, when `1 < p` and `1 < q`, `weberCost p q x ξ` has
gradient `desingSubgrad p q x ξ y`. -/
theorem hasGradientAt_weberCost_of_one_lt_q {m d : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (weberCost p q x ξ) (desingSubgrad p q x ξ y) y := by
  refine hasGradientAt_weberCost_of_terms (fun i ↦ ?_)
    (sum_smul_termGrad_eq_desingSubgrad p q x ξ y).symm
  rcases eq_or_ne y (x i) with h | hne
  · have hzero : (WithLp.toLp 2 fun t : Fin d ↦
        if y t = x i t then 0
        else q * lpNorm p (y - x i) ^ (q - p) * |y t - x i t| ^ (p - 2) * (y t - x i t)) = 0 := by
      ext t
      simp [h]
    rw [hzero, h]
    exact hasGradientAt_lpNorm_rpow_self_of_one_lt hp.le hq (x i)
  · exact hasGradientAt_lpNorm_rpow_of_ne hp.le hq.le (Or.inl ⟨hp, hne⟩)

/-- Fermat's optimality rule: `y` is a global minimizer of `weberCost p q x ξ` if and only if
`0` belongs to the subdifferential of `(weberCost p q x ξ · : EReal)` at `y`. -/
theorem isMinOn_weberCost_iff_zero_mem_subdifferential {m d : ℕ} (p q : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) (ξ : Fin m → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (weberCost p q x ξ) Set.univ y ↔
      0 ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ (weberCost p q x ξ z : EReal)) y := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply, inner_zero_right, add_zero, isMinOn_iff, mem_univ,
    forall_true_left]

end GradientsAndOptimality

end Papers.arxiv_2412_15546
