module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rotem Assouline, Arnon Chor, Shay Sadovsky,
   "A refinement of the \v{S}id\'ak-Khatri inequality and a strong Gaussian correlation
   conjecture", arXiv:2407.15684, https://arxiv.org/abs/2407.15684. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rotem Assouline, Arnon Chor, and Shay Sadovsky,
"A refinement of the Šidák-Khatri inequality and a strong Gaussian correlation conjecture",
arXiv:2407.15684 (v1), https://arxiv.org/abs/2407.15684. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2407_15684/README.md.
-/

public import PaperLib.Geometry.Convex.LpMinkowski.Basic
public import PaperLib.Probability.GaussianCorrelation.Tehranchi
public import Papers.arxiv_2407_15684.Defs

import PaperLib.Probability.GaussianCorrelation.Anderson

/-!
# Equivalence of Geometric and Probabilistic Strong Gaussian Correlation Conjectures

Formalization of the equivalence between Tehranchi's geometric strong Gaussian correlation
conjecture (`ProbabilityTheory.TehranchiGaussianCorrelationConjecture`) and the probabilistic
strong Gaussian correlation conjecture (`ProbabilityTheory.ProbStrongGaussianCorrelationConjecture`)
from Section 2 of Assouline, Chor, and Sadovsky, *A refinement of the Šidák-Khatri inequality and a
strong Gaussian correlation conjecture* (`arXiv:2407.15684v1`), together with a two-dimensional
polytope witness for `Convex.supportFun` of intersections:

1. **Planar polytope witness for `Convex.supportFun` of intersections**:
   using `Convex.supportFun` ($h_K(u) = \sup_{y \in K} \langle y, u \rangle_{\mathbb{R}}$) from
   `PaperLib.Geometry.Convex.LpMinkowski.Basic`, exhibits compact, convex, origin-symmetric,
   full-dimensional planar rectangles $K = [-1, 1] \times [-2, 2]$ and $T = [-2, 2] \times [-1, 1]$
   with unit direction $u = (1/\sqrt{2}, 1/\sqrt{2})$ satisfying
   $h_{K \cap T}(u) = \sqrt{2} < 3/\sqrt{2} = \min(h_K(u), h_T(u))$.
2. **Equivalence of the geometric and probabilistic conjectures**:
   - *Geometric implies probabilistic* (`tehranchi_implies_probStrong`): expresses any centered
     jointly Gaussian vector in $\mathbb{R}^n$ as a continuous linear image of a standard Gaussian
     vector via `IsGaussian.exists_stdGaussian_map` and pulls back coordinate boxes to closed,
     convex, origin-symmetric intersections of symmetric slabs.
   - *Probabilistic implies geometric* (`probStrong_implies_tehranchi`): represents any nonempty,
     compact, convex, origin-symmetric body $C \subseteq \mathbb{R}^d$ as a countable
     intersection of symmetric slabs $\{z \mid |\langle u_m, z \rangle| \le h_C(u_m)\}$ along a
     dense sequence $(u_m)_{m \in \mathbb{N}}$ via Hahn–Banach separation and continuity of $h_C$,
     uses Minkowski additivity `Convex.supportFun_add` ($h_{A + B} = h_A + h_B$) together with the
     direct slab-intersection identity for $\min(s_i, t_i)$, passes to countable intersections as
     $n \to \infty$, and extends to arbitrary convex origin-symmetric sets by bounded truncation
     and closure regularity.

## Main declarations

- `supportFun_inter_lt_min_fin_two`
- `tehranchi_implies_probStrong`,
  `probStrong_implies_tehranchi`,
  `tehranchiGaussianCorrelationConjecture_iff_probStrongGaussianCorrelationConjecture`

## Source correspondence

- Source file: `Arxiv-Note.tex` (`arXiv:2407.15684v1`)
  - Section 2 support function $h_K(x) = \sup_{y \in K} \langle x, y \rangle$ (line 315):
    `Convex.supportFun`, `Convex.supportFun_add`
    (in `PaperLib.Geometry.Convex.LpMinkowski.Basic`)
  - `\label{prop:equivalent-formulations}` (lines 346–371):
    `tehranchi_implies_probStrong`,
    `probStrong_implies_tehranchi`,
    `tehranchiGaussianCorrelationConjecture_iff_probStrongGaussianCorrelationConjecture`
  - Line 363 support-function note for intersections of origin-symmetric polytopes:
    `supportFun_inter_lt_min_fin_two`

## Formalization Notes

- In `Arxiv-Note.tex` (`arXiv:2407.15684v1`), line 363 (within the
  proof of `\label{prop:equivalent-formulations}`), the argument writes $h_{K \cap T} =
  \min\{h_K, h_T\}$ for origin-symmetric polytopes $K, T \subseteq \mathbb{R}^d$. Pointwise
  equality $h_{K \cap T}(u) = \min(h_K(u), h_T(u))$ does not hold in general even for compact,
  convex, origin-symmetric, full-dimensional polytopes: as witnessed in
  `supportFun_inter_lt_min_fin_two`, for $K = [-1, 1] \times [-2, 2]$,
  $T = [-2, 2] \times [-1, 1]$, and $u = (1/\sqrt{2}, 1/\sqrt{2})$ in $\mathbb{R}^2$, one has
  $h_{K \cap T}(u) = \sqrt{2} < 3/\sqrt{2} = \min(h_K(u), h_T(u))$. The equivalence stated in
  `\label{prop:equivalent-formulations}` nevertheless holds unconditionally
  (`tehranchiGaussianCorrelationConjecture_iff_probStrongGaussianCorrelationConjecture`),
  because the slab intersection identity
  $\{z \mid \forall i,\, |\langle u_i, z \rangle| \le \min(s_i, t_i)\} =
  \{z \mid \forall i,\, |\langle u_i, z \rangle| \le s_i\} \cap
  \{z \mid \forall i,\, |\langle u_i, z \rangle| \le t_i\}$ holds directly without identifying
  $\min(h_K(u_i), h_T(u_i))$ with $h_{K \cap T}(u_i)$.
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2407_15684

/-! ### 1. Planar Polytope Witness for `Convex.supportFun` of Intersections -/

section PolytopeCounterexample

private lemma isCompact_rect_fin_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsCompact {y : EuclideanSpace ℝ (Fin 2) | |y 0| ≤ a ∧ |y 1| ≤ b} := by
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 2) | |y 0| ≤ a ∧ |y 1| ≤ b} :=
    (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous)
      continuous_const).inter
      (isClosed_le (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous)
        continuous_const)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (a + b)).of_isClosed_subset hclosed ?_
  rintro y ⟨hy0, hy1⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  rw [Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  have hsq : |y 0| ^ 2 + |y 1| ^ 2 ≤ (a + b) ^ 2 := by
    nlinarith [abs_nonneg (y 0), abs_nonneg (y 1)]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (add_nonneg ha hb))

private lemma convex_rect_fin_two (a b : ℝ) :
    Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | |y 0| ≤ a ∧ |y 1| ≤ b} := by
  have h0 : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | |y 0| ≤ a} := by
    have heq : {y : EuclideanSpace ℝ (Fin 2) | |y 0| ≤ a} =
        {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc (-a) a} := by
      ext y
      simp [abs_le]
    rw [heq]
    exact (convex_Icc (-a) a).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
  have h1 : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | |y 1| ≤ b} := by
    have heq : {y : EuclideanSpace ℝ (Fin 2) | |y 1| ≤ b} =
        {y : EuclideanSpace ℝ (Fin 2) | y 1 ∈ Icc (-b) b} := by
      ext y
      simp [abs_le]
    rw [heq]
    exact (convex_Icc (-b) b).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  exact h0.inter h1

private lemma interior_nonempty_rect_fin_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (interior {y : EuclideanSpace ℝ (Fin 2) | |y 0| ≤ a ∧ |y 1| ≤ b}).Nonempty := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {y | |y 0| < a ∧ |y 1| < b}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (0 : Fin 2)).continuous)
      continuous_const).inter
      (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous)
        continuous_const)
  have hU_sub : U ⊆ {y : EuclideanSpace ℝ (Fin 2) | |y 0| ≤ a ∧ |y 1| ≤ b} :=
    fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩
  have h0U : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U := by
    change |(0 : ℝ)| < a ∧ |(0 : ℝ)| < b
    simpa only [abs_zero] using ⟨ha, hb⟩
  exact ⟨0, mem_interior.mpr ⟨U, hU_sub, hU_open, h0U⟩⟩

private lemma supportFun_rect_fin_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let R : Set (EuclideanSpace ℝ (Fin 2)) := {y | |y 0| ≤ a ∧ |y 1| ≤ b}
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / √2, 1 / √2]
    Convex.supportFun R u = (a + b) / √2 := by
  intro R u
  have hR_bdd : Bornology.IsBounded R := (isCompact_rect_fin_two a b ha hb).isBounded
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
  have hy₀ : y₀ ∈ R := by
    change |a| ≤ a ∧ |b| ≤ b
    rw [abs_of_nonneg ha, abs_of_nonneg hb]
    exact ⟨le_rfl, le_rfl⟩
  have hR_ne : R.Nonempty := ⟨y₀, hy₀⟩
  have hinv_nn : 0 ≤ 1 / √2 := by positivity
  apply le_antisymm
  · rw [Convex.supportFun_le_iff hR_ne hR_bdd]
    rintro y ⟨hy0, hy1⟩
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, u, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0_le : y 0 ≤ a := (le_abs_self (y 0)).trans hy0
    have h1_le : y 1 ≤ b := (le_abs_self (y 1)).trans hy1
    calc
      (1 / √2) * y 0 + (1 / √2) * y 1
          ≤ (1 / √2) * a + (1 / √2) * b :=
            add_le_add (mul_le_mul_of_nonneg_left h0_le hinv_nn)
              (mul_le_mul_of_nonneg_left h1_le hinv_nn)
      _ = (a + b) / √2 := by ring
  · refine (?_ : (a + b) / √2 = ⟪y₀, u⟫).trans_le (Convex.inner_le_supportFun hR_bdd hy₀ u)
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, u, y₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- **Planar polytope witness for strict sub-minimality of `Convex.supportFun` on intersections**:
for the compact, convex, origin-symmetric, full-dimensional rectangles
`K = {y | |y 0| ≤ 1 ∧ |y 1| ≤ 2}` and `T = {y | |y 0| ≤ 2 ∧ |y 1| ≤ 1}` in
`EuclideanSpace ℝ (Fin 2)` and the unit vector `u = (1 / √2, 1 / √2)`, one has
`Convex.supportFun (K ∩ T) u = √2 < 3 / √2 = min (Convex.supportFun K u) (Convex.supportFun T u)`.
-/
theorem supportFun_inter_lt_min_fin_two :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {y | |y 0| ≤ 1 ∧ |y 1| ≤ 2}
    let T : Set (EuclideanSpace ℝ (Fin 2)) := {y | |y 0| ≤ 2 ∧ |y 1| ≤ 1}
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / √2, 1 / √2]
    IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ (∀ y ∈ K, -y ∈ K) ∧
      IsCompact T ∧ Convex ℝ T ∧ (interior T).Nonempty ∧ (∀ y ∈ T, -y ∈ T) ∧
      ‖u‖ = 1 ∧
      Convex.supportFun K u = 3 / √2 ∧
      Convex.supportFun T u = 3 / √2 ∧
      Convex.supportFun (K ∩ T) u = √2 ∧
      Convex.supportFun (K ∩ T) u < min (Convex.supportFun K u) (Convex.supportFun T u) := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {y | |y 0| ≤ 1 ∧ |y 1| ≤ 2}
  let T : Set (EuclideanSpace ℝ (Fin 2)) := {y | |y 0| ≤ 2 ∧ |y 1| ≤ 1}
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / √2, 1 / √2]
  have hK_sym : ∀ y ∈ K, -y ∈ K := fun y hy ↦ by
    simpa only [K, mem_ofPred_eq, PiLp.neg_apply, abs_neg] using hy
  have hT_sym : ∀ y ∈ T, -y ∈ T := fun y hy ↦ by
    simpa only [T, mem_ofPred_eq, PiLp.neg_apply, abs_neg] using hy
  have hu_norm : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hsq : (1 / √2) ^ 2 + (1 / √2) ^ 2 = 1 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hsq, Real.sqrt_one]
  have hK_supp : Convex.supportFun K u = 3 / √2 := by
    have h := supportFun_rect_fin_two (a := 1) (b := 2) (by norm_num) (by norm_num)
    have hthree : ((1 : ℝ) + 2) / √2 = 3 / √2 := by norm_num
    exact h.trans hthree
  have hT_supp : Convex.supportFun T u = 3 / √2 := by
    have h := supportFun_rect_fin_two (a := 2) (b := 1) (by norm_num) (by norm_num)
    have hthree : ((2 : ℝ) + 1) / √2 = 3 / √2 := by norm_num
    exact h.trans hthree
  have hKT_eq : K ∩ T = {y : EuclideanSpace ℝ (Fin 2) | |y 0| ≤ 1 ∧ |y 1| ≤ 1} := by
    ext y
    simp only [mem_inter_iff, K, T, mem_ofPred_eq]
    exact ⟨fun ⟨⟨h0, _⟩, ⟨_, h1⟩⟩ ↦ ⟨h0, h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨⟨h0, h1.trans (by norm_num)⟩, ⟨h0.trans (by norm_num), h1⟩⟩⟩
  have hKT_supp : Convex.supportFun (K ∩ T) u = √2 := by
    rw [hKT_eq]
    have h := supportFun_rect_fin_two (a := 1) (b := 1) (by norm_num) (by norm_num)
    have htwo : ((1 : ℝ) + 1) / √2 = √2 := by
      have hne : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      rw [div_eq_iff hne, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact h.trans htwo
  have hlt : Convex.supportFun (K ∩ T) u <
      min (Convex.supportFun K u) (Convex.supportFun T u) := by
    rw [hKT_supp, hK_supp, hT_supp, min_self]
    have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    rw [lt_div_iff₀ hpos, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact ⟨isCompact_rect_fin_two 1 2 (by norm_num) (by norm_num), convex_rect_fin_two 1 2,
    interior_nonempty_rect_fin_two (by norm_num) (by norm_num), hK_sym,
    isCompact_rect_fin_two 2 1 (by norm_num) (by norm_num), convex_rect_fin_two 2 1,
    interior_nonempty_rect_fin_two (by norm_num) (by norm_num), hT_sym,
    hu_norm, hK_supp, hT_supp, hKT_supp, hlt⟩

end PolytopeCounterexample

/-! ### 2. Equivalence of Geometric and Probabilistic Strong GCI -/

universe u

section GeometricImpliesProbabilistic

private lemma measurableSet_euclidean_ofReal_abs_le {n : ℕ} (r : Fin n → ℝ≥0∞) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i, ENNReal.ofReal |x i| ≤ r i} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, ENNReal.ofReal |x i| ≤ r i} =
      ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | ENNReal.ofReal |x i| ≤ r i} := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (isClosed_le (ENNReal.continuous_ofReal.comp
      (continuous_abs.comp (EuclideanSpace.proj i).continuous)) continuous_const).measurableSet

private lemma convex_euclidean_ofReal_abs_le {n : ℕ} (r : Fin n → ℝ≥0∞) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i, ENNReal.ofReal |x i| ≤ r i} := by
  intro x hx y hy a b ha hb hab i
  change ENNReal.ofReal |a * x i + b * y i| ≤ r i
  have habs : |a * x i + b * y i| ≤ a * |x i| + b * |y i| := by
    calc
      |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc
    ENNReal.ofReal |a * x i + b * y i|
        ≤ ENNReal.ofReal (a * |x i| + b * |y i|) := ENNReal.ofReal_le_ofReal habs
    _ = ENNReal.ofReal a * ENNReal.ofReal |x i| + ENNReal.ofReal b * ENNReal.ofReal |y i| := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    _ ≤ ENNReal.ofReal a * r i + ENNReal.ofReal b * r i :=
          add_le_add (mul_le_mul_right (hx i) _) (mul_le_mul_right (hy i) _)
    _ = (ENNReal.ofReal a + ENNReal.ofReal b) * r i := (add_mul _ _ _).symm
    _ = r i := by rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]

/-- **Tehranchi's geometric strong Gaussian correlation conjecture implies the probabilistic strong
Gaussian correlation conjecture**: representing any zero-mean jointly Gaussian family as a
continuous linear image of a standard Gaussian vector pulls coordinate threshold boxes back to
origin-symmetric convex intersections of symmetric slabs. -/
theorem tehranchi_implies_probStrong
    (h : TehranchiGaussianCorrelationConjecture) :
    ProbStrongGaussianCorrelationConjecture.{u} := by
  rw [probStrongGaussianCorrelationConjecture_iff_typeZero,
    probStrongGaussianCorrelationConjecture_iff]
  intro Ω _ P n X hX hmean s t
  let Φ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω
  have hΦ : HasGaussianLaw Φ P := hX.toLp_pi 2
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := P.map Φ
  have : IsGaussian μ := hΦ.isGaussian_map
  have hμ_mean : ∫ x, x ∂μ = 0 := by
    ext i
    have hproj := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).integral_comp_id_comm
      (IsGaussian.hasGaussianLaw_id (μ := μ)).integrable
    have hmap : ∫ x, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x ∂μ = 0 := by
      rw [integral_map hΦ.aemeasurable (EuclideanSpace.proj i).continuous.aestronglyMeasurable]
      exact hmean i
    change (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (∫ x, x ∂μ) = 0
    exact hproj.symm.trans hmap
  obtain ⟨L, hL⟩ := IsGaussian.exists_stdGaussian_map μ hμ_mean
  let E₀ := EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))
  let Box : (Fin n → ℝ≥0∞) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun r ↦ {x | ∀ i, ENNReal.ofReal |x i| ≤ r i}
  have hpull : ∀ r : Fin n → ℝ≥0∞,
      P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ r i} = stdGaussian E₀ (L ⁻¹' Box r) := fun r ↦ by
    have hm : MeasurableSet (Box r) := measurableSet_euclidean_ofReal_abs_le r
    have h1 : P {ω | ∀ i, ENNReal.ofReal |X i ω| ≤ r i} = μ (Box r) := by
      rw [Measure.map_apply_of_aemeasurable hΦ.aemeasurable hm]
      rfl
    rw [h1, hL, Measure.map_apply L.continuous.measurable hm]
  let K : Set E₀ := L ⁻¹' Box s
  let T : Set E₀ := L ⁻¹' Box t
  have hK_conv : Convex ℝ K := (convex_euclidean_ofReal_abs_le s).linear_preimage L.toLinearMap
  have hT_conv : Convex ℝ T := (convex_euclidean_ofReal_abs_le t).linear_preimage L.toLinearMap
  have hK_sym : ∀ y ∈ K, -y ∈ K := fun y hy i ↦ by
    simpa only [K, Box, mem_preimage, mem_ofPred_eq, map_neg, PiLp.neg_apply, abs_neg] using hy i
  have hT_sym : ∀ y ∈ T, -y ∈ T := fun y hy i ↦ by
    simpa only [T, Box, mem_preimage, mem_ofPred_eq, map_neg, PiLp.neg_apply, abs_neg] using hy i
  have hKT_inter : K ∩ T = L ⁻¹' Box (fun i ↦ min (s i) (t i)) := by
    ext y
    simp only [K, T, Box, mem_inter_iff, mem_preimage, mem_ofPred_eq, le_min_iff, forall_and]
  have hKT_add : K + T ⊆ L ⁻¹' Box (fun i ↦ s i + t i) := by
    rintro _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩ i
    simp only [map_add, PiLp.add_apply]
    calc
      ENNReal.ofReal |(L y₁) i + (L y₂) i|
          ≤ ENNReal.ofReal (|(L y₁) i| + |(L y₂) i|) :=
            ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ = ENNReal.ofReal |(L y₁) i| + ENNReal.ofReal |(L y₂) i| :=
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ s i + t i := add_le_add (hy₁ i) (hy₂ i)
  rw [hpull s, hpull t, hpull (fun i ↦ s i + t i), hpull (fun i ↦ min (s i) (t i))]
  calc
    stdGaussian E₀ K * stdGaussian E₀ T
        ≤ stdGaussian E₀ (K + T) * stdGaussian E₀ (K ∩ T) :=
          h.stdGaussian_mul_le_add_mul_inter hK_conv hK_sym hT_conv hT_sym
    _ ≤ stdGaussian E₀ (L ⁻¹' Box (fun i ↦ s i + t i)) *
          stdGaussian E₀ (L ⁻¹' Box (fun i ↦ min (s i) (t i))) := by
          rw [hKT_inter]
          exact mul_le_mul' (measure_mono hKT_add) le_rfl

end GeometricImpliesProbabilistic

section ProbabilisticImpliesGeometric

private lemma abs_inner_le_supportFun_of_neg_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (hC_bdd : Bornology.IsBounded C)
    (hC_sym : ∀ y ∈ C, -y ∈ C) {y : E} (hy : y ∈ C) (w : E) :
    |⟪w, y⟫| ≤ Convex.supportFun C w := by
  rw [abs_le]
  refine ⟨?_, by
    rw [real_inner_comm]
    exact Convex.inner_le_supportFun hC_bdd hy w⟩
  have hneg := Convex.inner_le_supportFun hC_bdd (hC_sym y hy) w
  rw [inner_neg_left, real_inner_comm] at hneg
  linarith

private lemma supportFun_nonneg_of_neg_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (hC_ne : C.Nonempty) (hC_bdd : Bornology.IsBounded C)
    (hC_sym : ∀ y ∈ C, -y ∈ C) (w : E) :
    0 ≤ Convex.supportFun C w := by
  obtain ⟨y₀, hy₀⟩ := hC_ne
  exact (abs_nonneg _).trans (abs_inner_le_supportFun_of_neg_mem hC_bdd hC_sym hy₀ w)

private lemma continuous_supportFun_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (hC_ne : C.Nonempty) (hC_bdd : Bornology.IsBounded C) :
    Continuous (Convex.supportFun C) := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hC_bdd
  set R : ℝ := max R₀ 0
  have hstep : ∀ w₁ w₂ : E, Convex.supportFun C w₁ - Convex.supportFun C w₂ ≤ R * ‖w₁ - w₂‖ := by
    intro w₁ w₂
    rw [sub_le_iff_le_add', Convex.supportFun_le_iff hC_ne hC_bdd]
    intro y hy
    have hyR : ‖y‖ ≤ R := (hR₀ y hy).trans (le_max_left R₀ 0)
    have hsplit : ⟪y, w₁⟫ = ⟪y, w₂⟫ + ⟪y, w₁ - w₂⟫ := by
      rw [inner_sub_right]
      ring
    rw [hsplit]
    refine add_le_add (Convex.inner_le_supportFun hC_bdd hy w₂) ?_
    calc
      ⟪y, w₁ - w₂⟫ ≤ ‖y‖ * ‖w₁ - w₂‖ := real_inner_le_norm y (w₁ - w₂)
      _ ≤ R * ‖w₁ - w₂‖ := mul_le_mul_of_nonneg_right hyR (norm_nonneg _)
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal R) fun w₁ w₂ ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal R (le_max_right R₀ 0), abs_sub_le_iff]
  refine ⟨hstep w₁ w₂, ?_⟩
  simpa only [norm_sub_rev] using hstep w₂ w₁

private lemma eq_iInter_dense_slabs_of_isCompact_convex_sym {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u : ℕ → E} (hu : DenseRange u) {C : Set E}
    (hC_ne : C.Nonempty) (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C)
    (hC_sym : ∀ y ∈ C, -y ∈ C) :
    C = ⋂ m : ℕ, {z : E | |⟪u m, z⟫| ≤ Convex.supportFun C (u m)} := by
  have hC_bdd : Bornology.IsBounded C := hC_cpt.isBounded
  ext z
  simp only [mem_iInter, mem_ofPred_eq]
  refine ⟨fun hz m ↦ abs_inner_le_supportFun_of_neg_mem hC_bdd hC_sym hz (u m), fun hz ↦ ?_⟩
  by_contra hz_notMem
  obtain ⟨φ, α, hφz, hφC⟩ := geometric_hahn_banach_point_closed hC_conv hC_cpt.isClosed hz_notMem
  let w₀ : E := (InnerProductSpace.toDual ℝ E).symm φ
  have hw₀_apply : ∀ v : E, ⟪w₀, v⟫ = φ v := fun v ↦
    InnerProductSpace.toDual_symm_apply
  have hsupp_le : Convex.supportFun C w₀ ≤ -α := by
    rw [Convex.supportFun_le_iff hC_ne hC_bdd]
    intro y hy
    have hneg := hφC (-y) (hC_sym y hy)
    rw [map_neg] at hneg
    rw [real_inner_comm]
    linarith [hw₀_apply y]
  have hw₀_lt : Convex.supportFun C w₀ < |⟪w₀, z⟫| := by
    have hlt : -α < |⟪w₀, z⟫| := by
      refine lt_of_lt_of_le ?_ (neg_le_abs _)
      linarith [hw₀_apply z]
    exact hsupp_le.trans_lt hlt
  let U : Set E := {w | Convex.supportFun C w < |⟪w, z⟫|}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_supportFun_of_isBounded hC_ne hC_bdd)
      (continuous_abs.comp (continuous_id.inner continuous_const))
  obtain ⟨m, hm⟩ := hu.exists_mem_open hU_open ⟨w₀, hw₀_lt⟩
  exact not_lt_of_ge (hz m) hm

private lemma stdGaussian_mul_le_add_mul_inter_of_isCompact
    (h0 : ProbStrongGaussianCorrelationConjecture.{0}) (d : ℕ)
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA_ne : A.Nonempty) (hA_cpt : IsCompact A) (hA_conv : Convex ℝ A)
    (hA_sym : ∀ x ∈ A, -x ∈ A)
    (hB_ne : B.Nonempty) (hB_cpt : IsCompact B) (hB_conv : Convex ℝ B)
    (hB_sym : ∀ x ∈ B, -x ∈ B) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) A * stdGaussian (EuclideanSpace ℝ (Fin d)) B ≤
      stdGaussian (EuclideanSpace ℝ (Fin d)) (A + B) *
        stdGaussian (EuclideanSpace ℝ (Fin d)) (A ∩ B) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  have hAB_ne : (A + B).Nonempty := hA_ne.add hB_ne
  have hAB_cpt : IsCompact (A + B) := hA_cpt.add hB_cpt
  have hAB_conv : Convex ℝ (A + B) := hA_conv.add hB_conv
  have hAB_sym : ∀ z ∈ A + B, -z ∈ A + B := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [neg_add]
    exact add_mem_add (hA_sym x hx) (hB_sym y hy)
  let slabSeq : Set E → ℕ → Set E :=
    fun C n ↦ {z : E | ∀ i : Fin n, |⟪u i, z⟫| ≤ Convex.supportFun C (u i)}
  have hslab_closed : ∀ (C : Set E) (n : ℕ), IsClosed (slabSeq C n) := fun C n ↦ by
    have heq : slabSeq C n = ⋂ i : Fin n, {z : E | |⟪u i, z⟫| ≤ Convex.supportFun C (u i)} := by
      ext z
      simp [slabSeq]
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_le (continuous_abs.comp (continuous_const.inner continuous_id)) continuous_const
  have hslab_anti : ∀ C : Set E, Antitone (slabSeq C) :=
    fun _ _ _ hmn _ hz i ↦ hz ⟨i.1, lt_of_lt_of_le i.2 hmn⟩
  have hslab_iInter : ∀ {C : Set E}, C.Nonempty → IsCompact C → Convex ℝ C →
      (∀ y ∈ C, -y ∈ C) → ⋂ n : ℕ, slabSeq C n = C := by
    intro C hne hcpt hconv hsym
    have hreindex : ⋂ n : ℕ, slabSeq C n =
        ⋂ m : ℕ, {z : E | |⟪u m, z⟫| ≤ Convex.supportFun C (u m)} := by
      ext z
      simp only [mem_iInter, slabSeq, mem_ofPred_eq]
      exact ⟨fun h m ↦ h (m + 1) ⟨m, Nat.lt_succ_self m⟩, fun h _ i ↦ h i.1⟩
    exact hreindex.trans
      (eq_iInter_dense_slabs_of_isCompact_convex_sym hu hne hcpt hconv hsym).symm
  have hA_iInter : ⋂ n : ℕ, slabSeq A n = A := hslab_iInter hA_ne hA_cpt hA_conv hA_sym
  have hB_iInter : ⋂ n : ℕ, slabSeq B n = B := hslab_iInter hB_ne hB_cpt hB_conv hB_sym
  have hAB_iInter : ⋂ n : ℕ, slabSeq (A + B) n = A + B :=
    hslab_iInter hAB_ne hAB_cpt hAB_conv hAB_sym
  have hInter_iInter : ⋂ n : ℕ, (slabSeq A n ∩ slabSeq B n) = A ∩ B := by
    rw [Set.iInter_inter_distrib, hA_iInter, hB_iInter]
  have hfin_step : ∀ n : ℕ,
      stdGaussian E (slabSeq A n) * stdGaussian E (slabSeq B n) ≤
        stdGaussian E (slabSeq (A + B) n) * stdGaussian E (slabSeq A n ∩ slabSeq B n) := by
    intro n
    let L : E →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun i : Fin n ↦ innerSL ℝ (u i)
    have hgauss : HasGaussianLaw (fun (z : E) (i : Fin n) ↦ ⟪u i, z⟫) (stdGaussian E) :=
      (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun L
    have hmean : ∀ i : Fin n, ∫ z, ⟪u i, z⟫ ∂(stdGaussian E) = 0 := fun i ↦ by
      have hcomm := (innerSL ℝ (u i)).integral_comp_id_comm
        (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).integrable
      simpa only [innerSL_apply_apply, integral_id_stdGaussian, map_zero] using hcomm
    let s : Fin n → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (Convex.supportFun A (u i))
    let t : Fin n → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (Convex.supportFun B (u i))
    have hs_nn : ∀ i : Fin n, 0 ≤ Convex.supportFun A (u i) := fun i ↦
      supportFun_nonneg_of_neg_mem hA_ne hA_cpt.isBounded hA_sym (u i)
    have ht_nn : ∀ i : Fin n, 0 ≤ Convex.supportFun B (u i) := fun i ↦
      supportFun_nonneg_of_neg_mem hB_ne hB_cpt.isBounded hB_sym (u i)
    have hsetA : {z : E | ∀ i : Fin n, ENNReal.ofReal |⟪u i, z⟫| ≤ s i} = slabSeq A n := by
      ext z
      simp only [s, slabSeq, mem_ofPred_eq]
      exact forall_congr' fun i ↦ ENNReal.ofReal_le_ofReal_iff (hs_nn i)
    have hsetB : {z : E | ∀ i : Fin n, ENNReal.ofReal |⟪u i, z⟫| ≤ t i} = slabSeq B n := by
      ext z
      simp only [t, slabSeq, mem_ofPred_eq]
      exact forall_congr' fun i ↦ ENNReal.ofReal_le_ofReal_iff (ht_nn i)
    have hsetAB : {z : E | ∀ i : Fin n, ENNReal.ofReal |⟪u i, z⟫| ≤ s i + t i} =
        slabSeq (A + B) n := by
      ext z
      simp only [s, t, slabSeq, mem_ofPred_eq]
      refine forall_congr' fun i ↦ ?_
      rw [← ENNReal.ofReal_add (hs_nn i) (ht_nn i),
        ← Convex.supportFun_add hA_ne hA_cpt.isBounded hB_ne hB_cpt.isBounded (u i)]
      exact ENNReal.ofReal_le_ofReal_iff
        (supportFun_nonneg_of_neg_mem hAB_ne hAB_cpt.isBounded hAB_sym (u i))
    have hsetMin : {z : E | ∀ i : Fin n, ENNReal.ofReal |⟪u i, z⟫| ≤ min (s i) (t i)} =
        slabSeq A n ∩ slabSeq B n := by
      rw [← hsetA, ← hsetB]
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, le_min_iff, forall_and]
    have hineq := probStrongGaussianCorrelationConjecture_iff.mp h0
      (stdGaussian E) n (fun i z ↦ ⟪u i, z⟫) hgauss hmean s t
    rwa [hsetA, hsetB, hsetAB, hsetMin] at hineq
  have htA : Tendsto (fun n ↦ stdGaussian E (slabSeq A n)) atTop (𝓝 (stdGaussian E A)) := by
    have h := tendsto_measure_iInter_atTop (μ := stdGaussian E)
      (fun n ↦ (hslab_closed A n).measurableSet.nullMeasurableSet)
      (hslab_anti A) ⟨0, measure_ne_top _ _⟩
    rwa [hA_iInter] at h
  have htB : Tendsto (fun n ↦ stdGaussian E (slabSeq B n)) atTop (𝓝 (stdGaussian E B)) := by
    have h := tendsto_measure_iInter_atTop (μ := stdGaussian E)
      (fun n ↦ (hslab_closed B n).measurableSet.nullMeasurableSet)
      (hslab_anti B) ⟨0, measure_ne_top _ _⟩
    rwa [hB_iInter] at h
  have htAB : Tendsto (fun n ↦ stdGaussian E (slabSeq (A + B) n)) atTop
      (𝓝 (stdGaussian E (A + B))) := by
    have h := tendsto_measure_iInter_atTop (μ := stdGaussian E)
      (fun n ↦ (hslab_closed (A + B) n).measurableSet.nullMeasurableSet)
      (hslab_anti (A + B)) ⟨0, measure_ne_top _ _⟩
    rwa [hAB_iInter] at h
  have htInter : Tendsto (fun n ↦ stdGaussian E (slabSeq A n ∩ slabSeq B n)) atTop
      (𝓝 (stdGaussian E (A ∩ B))) := by
    have h := tendsto_measure_iInter_atTop (μ := stdGaussian E)
      (fun n ↦ ((hslab_closed A n).inter (hslab_closed B n)).measurableSet.nullMeasurableSet)
      (fun m n hmn ↦ Set.inter_subset_inter (hslab_anti A hmn) (hslab_anti B hmn))
      ⟨0, measure_ne_top _ _⟩
    rwa [hInter_iInter] at h
  exact le_of_tendsto_of_tendsto
    (ENNReal.Tendsto.mul htA (Or.inr (measure_ne_top _ _)) htB (Or.inr (measure_ne_top _ _)))
    (ENNReal.Tendsto.mul htAB (Or.inr (measure_ne_top _ _)) htInter (Or.inr (measure_ne_top _ _)))
    (Eventually.of_forall hfin_step)

/-- **The probabilistic strong Gaussian correlation conjecture implies Tehranchi's geometric strong
Gaussian correlation conjecture**: compact convex origin-symmetric sets are approximated from above
by finite symmetric slab intersections along a dense sequence, and general convex origin-symmetric
sets follow by bounded ball truncation and closure regularity. -/
theorem probStrong_implies_tehranchi
    (h : ProbStrongGaussianCorrelationConjecture.{u}) :
    TehranchiGaussianCorrelationConjecture := by
  have h0 : ProbStrongGaussianCorrelationConjecture.{0} :=
    probStrongGaussianCorrelationConjecture_iff_typeZero.mp h
  rw [tehranchiGaussianCorrelationConjecture_iff_forall]
  intro d
  rw [tehranchiGaussianCorrelationConjectureAt_iff]
  intro K T hK_conv hK_sym hT_conv hT_sym
  let E := EuclideanSpace ℝ (Fin d)
  by_cases hK_ne : K.Nonempty
  · by_cases hT_ne : T.Nonempty
    · have h0K : (0 : E) ∈ closure K := by
        obtain ⟨x₀, hx₀⟩ := hK_ne
        refine subset_closure ?_
        have hmid := hK_conv hx₀ (hK_sym x₀ hx₀) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simpa [← smul_add] using hmid
      have h0T : (0 : E) ∈ closure T := by
        obtain ⟨y₀, hy₀⟩ := hT_ne
        refine subset_closure ?_
        have hmid := hT_conv hy₀ (hT_sym y₀ hy₀) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simpa [← smul_add] using hmid
      have hclK_sym : ∀ x ∈ closure K, -x ∈ closure K := closure_neg_mem_of_neg_mem hK_sym
      have hclT_sym : ∀ x ∈ closure T, -x ∈ closure T := closure_neg_mem_of_neg_mem hT_sym
      let Km : ℕ → Set E := fun m ↦ closure K ∩ Metric.closedBall 0 (m : ℝ)
      let Tm : ℕ → Set E := fun m ↦ closure T ∩ Metric.closedBall 0 (m : ℝ)
      have hKm_mono : Monotone Km := fun m n hmn ↦
        Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
      have hTm_mono : Monotone Tm := fun m n hmn ↦
        Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
      have hKm_union : ⋃ m : ℕ, Km m = closure K := by
        refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun x hx ↦ ?_
        obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
        exact mem_iUnion.mpr ⟨m, hx, by simpa [Metric.mem_closedBall, dist_zero_right] using hm⟩
      have hTm_union : ⋃ m : ℕ, Tm m = closure T := by
        refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun x hx ↦ ?_
        obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
        exact mem_iUnion.mpr ⟨m, hx, by simpa [Metric.mem_closedBall, dist_zero_right] using hm⟩
      have hInter_union : ⋃ m : ℕ, (Km m ∩ Tm m) = closure K ∩ closure T := by
        refine Subset.antisymm
          (iUnion_subset fun _ ↦ Set.inter_subset_inter inter_subset_left inter_subset_left) ?_
        rintro x ⟨hxK, hxT⟩
        obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
        have hball : x ∈ Metric.closedBall (0 : E) (m : ℝ) := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hm
        exact mem_iUnion.mpr ⟨m, ⟨hxK, hball⟩, ⟨hxT, hball⟩⟩
      have hAdd_union : ⋃ m : ℕ, (Km m + Tm m) = closure K + closure T := by
        refine Subset.antisymm
          (iUnion_subset fun _ ↦ Set.add_subset_add inter_subset_left inter_subset_left) ?_
        rintro _ ⟨x, hx, y, hy, rfl⟩
        obtain ⟨m, hm⟩ := exists_nat_ge (max ‖x‖ ‖y‖)
        refine mem_iUnion.mpr ⟨m, x, ⟨hx, ?_⟩, y, ⟨hy, ?_⟩, rfl⟩
        · simp only [Metric.mem_closedBall, dist_zero_right]
          exact (le_max_left ‖x‖ ‖y‖).trans hm
        · simp only [Metric.mem_closedBall, dist_zero_right]
          exact (le_max_right ‖x‖ ‖y‖).trans hm
      have hstep : ∀ m : ℕ,
          stdGaussian E (Km m) * stdGaussian E (Tm m) ≤
            stdGaussian E (Km m + Tm m) * stdGaussian E (Km m ∩ Tm m) := by
        intro m
        have h0_ball : (0 : E) ∈ Metric.closedBall (0 : E) (m : ℝ) :=
          Metric.mem_closedBall_self (Nat.cast_nonneg m)
        have hKm_cpt : IsCompact (Km m) :=
          (isCompact_closedBall (0 : E) m).of_isClosed_subset
            (isClosed_closure.inter Metric.isClosed_closedBall) inter_subset_right
        have hTm_cpt : IsCompact (Tm m) :=
          (isCompact_closedBall (0 : E) m).of_isClosed_subset
            (isClosed_closure.inter Metric.isClosed_closedBall) inter_subset_right
        refine stdGaussian_mul_le_add_mul_inter_of_isCompact h0 d
          ⟨0, h0K, h0_ball⟩ hKm_cpt (hK_conv.closure.inter (convex_closedBall 0 m))
          (fun x hx ↦ ⟨hclK_sym x hx.1, by simpa [Metric.mem_closedBall] using hx.2⟩)
          ⟨0, h0T, h0_ball⟩ hTm_cpt (hT_conv.closure.inter (convex_closedBall 0 m))
          (fun x hx ↦ ⟨hclT_sym x hx.1, by simpa [Metric.mem_closedBall] using hx.2⟩)
      have htK : Tendsto (fun m ↦ stdGaussian E (Km m)) atTop
          (𝓝 (stdGaussian E (closure K))) := by
        rw [← hKm_union]
        exact tendsto_measure_iUnion_atTop hKm_mono
      have htT : Tendsto (fun m ↦ stdGaussian E (Tm m)) atTop
          (𝓝 (stdGaussian E (closure T))) := by
        rw [← hTm_union]
        exact tendsto_measure_iUnion_atTop hTm_mono
      have htAdd : Tendsto (fun m ↦ stdGaussian E (Km m + Tm m)) atTop
          (𝓝 (stdGaussian E (closure K + closure T))) := by
        rw [← hAdd_union]
        exact tendsto_measure_iUnion_atTop fun m n hmn ↦
          Set.add_subset_add (hKm_mono hmn) (hTm_mono hmn)
      have htInter : Tendsto (fun m ↦ stdGaussian E (Km m ∩ Tm m)) atTop
          (𝓝 (stdGaussian E (closure K ∩ closure T))) := by
        rw [← hInter_union]
        exact tendsto_measure_iUnion_atTop fun m n hmn ↦
          Set.inter_subset_inter (hKm_mono hmn) (hTm_mono hmn)
      have hcl_ineq : stdGaussian E (closure K) * stdGaussian E (closure T) ≤
          stdGaussian E (closure K + closure T) * stdGaussian E (closure K ∩ closure T) :=
        le_of_tendsto_of_tendsto
          (ENNReal.Tendsto.mul htK (Or.inr (measure_ne_top _ _)) htT (Or.inr (measure_ne_top _ _)))
          (ENNReal.Tendsto.mul htAdd (Or.inr (measure_ne_top _ _))
            htInter (Or.inr (measure_ne_top _ _)))
          (Eventually.of_forall hstep)
      rwa [stdGaussian_closure_eq_of_convex hK_conv,
        stdGaussian_closure_eq_of_convex hT_conv,
        stdGaussian_closure_add_closure_eq_of_convex hK_conv hT_conv,
        stdGaussian_closure_inter_closure_eq_of_convex hK_conv hT_conv] at hcl_ineq
    · rw [Set.not_nonempty_iff_eq_empty.mp hT_ne, measure_empty, mul_zero]
      exact zero_le
  · rw [Set.not_nonempty_iff_eq_empty.mp hK_ne, measure_empty, zero_mul]
    exact zero_le

/-- **Equivalence of Tehranchi's geometric strong Gaussian correlation conjecture and the
probabilistic strong Gaussian correlation conjecture**. -/
theorem tehranchiGaussianCorrelationConjecture_iff_probStrongGaussianCorrelationConjecture :
    TehranchiGaussianCorrelationConjecture ↔ ProbStrongGaussianCorrelationConjecture.{u} :=
  ⟨tehranchi_implies_probStrong, probStrong_implies_tehranchi⟩

end ProbabilisticImpliesGeometric

end Papers.arxiv_2407_15684
