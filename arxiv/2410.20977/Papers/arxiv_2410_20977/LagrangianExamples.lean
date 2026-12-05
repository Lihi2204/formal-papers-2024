module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, The Hung Tran, Monika Syga,
   "Primal-dual algorithm for weakly convex functions under sharpness conditions",
   arXiv:2410.20977, https://arxiv.org/abs/2410.20977v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20977.LagrangianSharpness

import TauCeti.Data.EReal.Operations

/-!
# Section 3.1 (Part 2): Examples of Inf-Sharp and Non-Inf-Sharp Lagrangians

Formalization of the concrete scalar saddle-point examples illustrating sharpness and
inf-sharpness in Subsection 3.1 of Bednarczuk, Tran, and Syga, *Primal-dual algorithm for weakly
convex functions under sharpness conditions* (`arXiv:2410.20977`).

## Main declarations

* `Papers.arxiv_2410_20977.example2K`, `Papers.arxiv_2410_20977.example2_saddlePointSet`,
  `Papers.arxiv_2410_20977.example2_modGapFun`, `Papers.arxiv_2410_20977.example2_isInfSharp`:
  separable convex-concave function $|x| - |y|$ and its global `1`-inf-sharpness.
* `Papers.arxiv_2410_20977.example3L`, `Papers.arxiv_2410_20977.example3_eq_lagrangian`,
  `Papers.arxiv_2410_20977.example3_saddlePointSet`,
  `Papers.arxiv_2410_20977.example3_primal_dual`,
  `Papers.arxiv_2410_20977.example3_modGapFun`,
  `Papers.arxiv_2410_20977.example3_not_isInfSharp`:
  bilinearly coupled Lagrangian $|x| + x y - y^2 / 8$ failing global inf-sharpness.
* `Papers.arxiv_2410_20977.example4L`, `Papers.arxiv_2410_20977.example4_eq_lagrangian`,
  `Papers.arxiv_2410_20977.example4_saddlePointSet`,
  `Papers.arxiv_2410_20977.example4_primal_dual`,
  `Papers.arxiv_2410_20977.example4_modGapFun`,
  `Papers.arxiv_2410_20977.example4_isInfSharp`:
  bilinearly coupled Lagrangian $|x| + x y - |y|$ and its global `1`-inf-sharpness.
* `Papers.arxiv_2410_20977.example5K`, `Papers.arxiv_2410_20977.example5_saddlePointSet`,
  `Papers.arxiv_2410_20977.example5_weaklyConvex_concave`,
  `Papers.arxiv_2410_20977.example5_modGapFun`,
  `Papers.arxiv_2410_20977.example5_modGapFun_ge`,
  `Papers.arxiv_2410_20977.example5_zero_non_saddle`,
  `Papers.arxiv_2410_20977.example5_not_isInfSharp`,
  `Papers.arxiv_2410_20977.example5_local_isInfSharp`:
  weakly convex-concave function $|x| + |x^2 - 1| + x y - |y| - |y^2 - 1|$ with spurious zeros
  of the modified duality gap and local inf-sharpness for every `0 < μ < 1` on `‖z‖ ≤ 1 - μ`.

## Source correspondence

* Example 2 (`\label{ex: Lagrange inf-sharp 1}`, `main.tex:728-741`): `example2K`,
  `example2_convex_concave`, `example2_saddlePointSet`, `example2_modGapFun`,
  `example2_isInfSharp`.
* Example 3 (`\label{exm: inf-sharp 2nd case}`, `main.tex:743-783`): `example3L`,
  `example3_eq_lagrangian`, `example3_saddlePointSet`, `example3_primal_dual`,
  `example3_modGapFun`, `example3_not_isInfSharp`.
* Example 4 (`\label{ex: Lagrange inf-sharp 3}`, `main.tex:784-811`): `example4L`,
  `example4_eq_lagrangian`, `example4_saddlePointSet`, `example4_primal_dual`,
  `example4_modGapFun`, `example4_isInfSharp`.
* Example 5 (`\label{ex: lagrange inf-sharp 4}`, `main.tex:813-833`): `example5K`,
  `example5_saddlePointSet`, `example5_weaklyConvex_concave`, `example5_modGapFun`,
  `example5_modGapFun_ge`, `example5_zero_non_saddle`, `example5_not_isInfSharp`,
  `example5_local_isInfSharp`.

## Formalization Notes

None for these declarations.
-/

@[expose] public section

namespace Papers.arxiv_2410_20977

noncomputable section

open Set

/-! ### Shared Euclidean-product and weak-convexity helpers -/

section Helpers

private lemma modGapFun_of_saddlePointSet_eq_singleton {K : ℝ → ℝ → EReal}
    (hS : saddlePointSet K = {WithLp.toLp 2 (0, 0)}) (z : WithLp 2 (ℝ × ℝ)) :
    modGapFun K z = K z.ofLp.1 0 - K 0 z.ofLp.2 := by
  have hmem : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) ∈ saddlePointSet K := by
    rw [hS]; exact Set.mem_singleton _
  refine le_antisymm ?_ (le_iInf fun s ↦ ?_)
  · exact modGapFun_le z hmem
  · have hs : s.1 = WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) := by
      simpa [hS] using s.2
    rw [hs]

private lemma infDist_singleton_zero (z : WithLp 2 (ℝ × ℝ)) :
    Metric.infDist z {WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))} = ‖z‖ := by
  rw [Metric.infDist_singleton, dist_eq_norm]
  have hz : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) = 0 := rfl
  rw [hz, sub_zero]

private lemma norm_withLp_prod_real_eq (z : WithLp 2 (ℝ × ℝ)) :
    ‖z‖ = √(z.ofLp.1 ^ 2 + z.ofLp.2 ^ 2) := by
  rw [WithLp.prod_norm_eq_of_L2 z, WithLp.ofLp_fst, WithLp.ofLp_snd,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma norm_withLp_prod_real_le_abs_add_abs (z : WithLp 2 (ℝ × ℝ)) :
    ‖z‖ ≤ |z.ofLp.1| + |z.ofLp.2| := by
  rw [norm_withLp_prod_real_eq]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
  nlinarith [sq_abs z.ofLp.1, sq_abs z.ofLp.2, abs_nonneg z.ofLp.1, abs_nonneg z.ofLp.2]

private lemma norm_withLp_toLp_snd_zero (b : ℝ) :
    ‖WithLp.toLp 2 ((0 : ℝ), b)‖ = |b| := by
  rw [norm_withLp_prod_real_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma norm_withLp_toLp_fst_zero (a : ℝ) :
    ‖WithLp.toLp 2 (a, (0 : ℝ))‖ = |a| := by
  rw [norm_withLp_prod_real_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma isRhoWeaklyConvex_coe_add_convexOn {ρ : ℝ} (hρ : 0 ≤ ρ) {h c : ℝ → ℝ}
    (hh : IsRhoWeaklyConvex ρ (fun x ↦ (h x : EReal))) (hc : ConvexOn ℝ Set.univ c) :
    IsRhoWeaklyConvex ρ (fun x ↦ ((h x + c x : ℝ) : EReal)) := by
  rw [isRhoWeaklyConvex_coe_iff_isWeaklyConvex hρ,
    NonsmoothOptimization.isWeaklyConvex_iff] at hh ⊢
  have hadd : (fun x : ℝ ↦ h x + c x + ρ / 2 * ‖x‖ ^ 2) =
      (fun x : ℝ ↦ (h x + ρ / 2 * ‖x‖ ^ 2) + c x) := by
    ext x
    ring
  rw [hadd]
  exact hh.add hc

private lemma convexOn_abs_add_affine (a b : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x| + a * x + b) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : |s * x + t * y| ≤ s * |x| + t * |y| := by
    calc |s * x + t * y| ≤ |s * x| + |t * y| := abs_add_le _ _
      _ = s * |x| + t * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
  have hb : s * b + t * b = b := by linear_combination b * hst
  linarith

private lemma neg_mul_le_abs_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) (x : ℝ) :
    -(x * y) ≤ |x| := by
  have h1 : -(x * y) ≤ |x * y| := neg_le_abs _
  rw [abs_mul] at h1
  nlinarith [abs_nonneg x]

private lemma iInf_abs_add_mul_sub_eq_bot {y : ℝ} (hy : 1 < |y|) (c : ℝ) :
    (⨅ x : ℝ, ((|x| + x * y - c : ℝ) : EReal)) = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro M
  set R : ℝ := max 0 ((-c + |M| + 1) / (|y| - 1))
  set x : ℝ := if 0 ≤ y then -R else R
  have hx_eq : |x| + x * y = (1 - |y|) * R := by
    have hR : 0 ≤ R := le_max_left _ _
    by_cases hys : 0 ≤ y
    · simp only [x, hys, ↓reduceIte, abs_neg, abs_of_nonneg hR, abs_of_nonneg hys]
      ring
    · have hyn : y < 0 := lt_of_not_ge hys
      simp only [x, hys, ↓reduceIte, abs_of_nonneg hR, abs_of_neg hyn]
      ring
  have hbd : (1 - |y|) * R ≤ M - 1 + c := by
    have hden : 0 < |y| - 1 := sub_pos.mpr hy
    have hR : (-c + |M| + 1) / (|y| - 1) ≤ R := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left hR hden.le
    rw [mul_div_cancel₀ _ hden.ne'] at hmul
    linarith [neg_abs_le M]
  refine lt_of_le_of_lt (iInf_le (fun x ↦ ((|x| + x * y - c : ℝ) : EReal)) x) ?_
  rw [EReal.coe_lt_coe_iff]
  linarith

end Helpers

/-! ### Separable convex-concave function `|x| - |y|` -/

section SeparableAbs

/-- Separable saddle function `example2K x y = |x| - |y|` on `ℝ × ℝ`. -/
def example2K (x y : ℝ) : EReal :=
  ((|x| - |y| : ℝ) : EReal)

/-- Definitional formula for `example2K`. -/
theorem example2K_def : example2K = fun x y : ℝ ↦ ((|x| - |y| : ℝ) : EReal) :=
  rfl

/-- Applied formula for `example2K`. -/
@[simp, grind =]
theorem example2K_apply (x y : ℝ) : example2K x y = ((|x| - |y| : ℝ) : EReal) :=
  rfl

/-- `example2K` is convex in the first variable and concave in the second variable. -/
theorem example2_convex_concave :
    (∀ y : ℝ, IsRhoWeaklyConvex 0 (fun x ↦ example2K x y)) ∧
      (∀ x : ℝ, IsRhoWeaklyConvex 0 (fun y ↦ -example2K x y)) := by
  constructor
  · intro y
    have hpos : (fun x : ℝ ↦ example2K x y) =
        fun x ↦ ((|x| + 0 * x + (-|y|) : ℝ) : EReal) := by
      ext x
      simp [example2K_apply, sub_eq_add_neg]
    rw [hpos, isRhoWeaklyConvex_coe_iff_isWeaklyConvex le_rfl,
      NonsmoothOptimization.isWeaklyConvex_iff]
    simpa using convexOn_abs_add_affine 0 (-|y|)
  · intro x
    have hneg : (fun y : ℝ ↦ -example2K x y) =
        fun y : ℝ ↦ ((|y| + 0 * y + (-|x|) : ℝ) : EReal) := by
      ext y
      simp only [example2K_apply, ← EReal.coe_neg]
      congr 1
      ring
    rw [hneg, isRhoWeaklyConvex_coe_iff_isWeaklyConvex le_rfl,
      NonsmoothOptimization.isWeaklyConvex_iff]
    simpa using convexOn_abs_add_affine 0 (-|x|)

/-- The unique saddle point of `example2K` is `(0, 0)`. -/
theorem example2_saddlePointSet :
    saddlePointSet example2K = {WithLp.toLp 2 (0, 0)} := by
  ext z
  rw [mem_saddlePointSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    have h00 := hz 0 0
    simp only [example2K_apply, abs_zero, sub_zero, zero_sub, EReal.coe_le_coe_iff] at h00
    have hx0 : z.ofLp.1 = 0 :=
      abs_eq_zero.mp (by linarith [abs_nonneg z.ofLp.1, abs_nonneg z.ofLp.2])
    have hy0 : z.ofLp.2 = 0 :=
      abs_eq_zero.mp (by linarith [abs_nonneg z.ofLp.1, abs_nonneg z.ofLp.2])
    exact congrArg (WithLp.toLp 2) (Prod.ext hx0 hy0)
  · rintro rfl x y
    simp only [example2K_apply, abs_zero, zero_sub, sub_zero, EReal.coe_le_coe_iff]
    linarith [abs_nonneg x, abs_nonneg y]

/-- Exact formula for the modified duality gap of `example2K`. -/
theorem example2_modGapFun (z : WithLp 2 (ℝ × ℝ)) :
    modGapFun example2K z = ((|z.ofLp.1| + |z.ofLp.2| : ℝ) : EReal) := by
  rw [modGapFun_of_saddlePointSet_eq_singleton example2_saddlePointSet z]
  simp only [example2K_apply, abs_zero, sub_zero, zero_sub, ← EReal.coe_sub]
  congr 1
  ring

/-- `example2K` is globally `1`-inf-sharp. -/
theorem example2_isInfSharp : IsInfSharpLagrangian example2K 1 := by
  refine ⟨?_, one_pos, fun z ↦ ?_⟩
  · rw [example2_saddlePointSet]
    exact Set.singleton_nonempty _
  · rw [example2_saddlePointSet, infDist_singleton_zero, one_mul, example2_modGapFun,
      EReal.coe_le_coe_iff]
    exact norm_withLp_prod_real_le_abs_add_abs z

end SeparableAbs

/-! ### Coupled quadratic-dual Lagrangian `|x| + x y - y² / 8` -/

section CoupledQuadraticDual

/-- Coupled Lagrangian `example3L x y = |x| + x * y - y ^ 2 / 8` on `ℝ × ℝ`. -/
def example3L (x y : ℝ) : EReal :=
  ((|x| + x * y - y ^ 2 / 8 : ℝ) : EReal)

/-- Definitional formula for `example3L`. -/
theorem example3L_def : example3L = fun x y : ℝ ↦ ((|x| + x * y - y ^ 2 / 8 : ℝ) : EReal) :=
  rfl

/-- Applied formula for `example3L`. -/
@[simp, grind =]
theorem example3L_apply (x y : ℝ) : example3L x y = ((|x| + x * y - y ^ 2 / 8 : ℝ) : EReal) :=
  rfl

/-- Fenchel conjugate of `w ↦ 2 * w ^ 2` on `ℝ` is `y ↦ y ^ 2 / 8`. -/
theorem fenchelConjugate_two_mul_sq (y : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun w : ℝ ↦ ((2 * w ^ 2 : ℝ) : EReal)) y =
      ((y ^ 2 / 8 : ℝ) : EReal) := by
  rw [fenchelConjugate_innerₗ_eq_iSup]
  refine le_antisymm (iSup_le fun w ↦ ?_) (le_iSup_of_le (y / 4) ?_)
  · rw [Real.inner_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ 2 * (w - y / 4) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  · rw [Real.inner_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact le_of_eq (by ring)

/-- Representation of `example3L` as the composite Lagrangian for `|·|`, `2 * · ^ 2`, and `id`. -/
theorem example3_eq_lagrangian (x y : ℝ) :
    example3L x y =
      lagrangian (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) (fun y : ℝ ↦ ((2 * y ^ 2 : ℝ) : EReal))
        (ContinuousLinearMap.id ℝ ℝ) x y := by
  rw [lagrangian_of_ne_top (f := fun x : ℝ ↦ ((|x| : ℝ) : EReal)) _ _ (EReal.coe_ne_top _),
    ContinuousLinearMap.id_apply, Real.inner_apply, fenchelConjugate_two_mul_sq, example3L_apply,
    ← EReal.coe_add, ← EReal.coe_sub]

/-- The unique saddle point of `example3L` is `(0, 0)`. -/
theorem example3_saddlePointSet :
    saddlePointSet example3L = {WithLp.toLp 2 (0, 0)} := by
  ext z
  rw [mem_saddlePointSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    have h00 := hz 0 0
    simp only [example3L_apply, abs_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, add_zero, sub_zero, EReal.coe_le_coe_iff] at h00
    have hsq : 0 ≤ z.ofLp.2 ^ 2 / 8 := by positivity
    have hx0 : z.ofLp.1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg z.ofLp.1])
    have hy0 : z.ofLp.2 = 0 := sq_eq_zero_iff.mp (by linarith [abs_nonneg z.ofLp.1])
    exact congrArg (WithLp.toLp 2) (Prod.ext hx0 hy0)
  · rintro rfl x y
    simp only [example3L_apply, abs_zero, zero_mul, add_zero, zero_sub, mul_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, EReal.coe_le_coe_iff]
    have h1 : 0 ≤ y ^ 2 / 8 := by positivity
    linarith [abs_nonneg x]

/-- Primal and dual objectives and optimal dual value for `example3L`. -/
theorem example3_primal_dual :
    (∀ x : ℝ, (⨆ y : ℝ, example3L x y) = ((|x| + 2 * x ^ 2 : ℝ) : EReal)) ∧
      (∀ y : ℝ, (⨅ x : ℝ, example3L x y) = if |y| ≤ 1 then ((-y ^ 2 / 8 : ℝ) : EReal) else ⊥) ∧
      (⨆ y : ℝ, ⨅ x : ℝ, example3L x y) = 0 ∧
      (⨆ y : ℝ, ((-y ^ 2 / 8 : ℝ) : EReal)) = 0 := by
  have hprimal : ∀ x : ℝ, (⨆ y : ℝ, example3L x y) = ((|x| + 2 * x ^ 2 : ℝ) : EReal) := by
    intro x
    refine le_antisymm (iSup_le fun y ↦ ?_) (le_iSup_of_le (4 * x) ?_)
    · rw [example3L_apply, EReal.coe_le_coe_iff]
      have hsq : 0 ≤ (y - 4 * x) ^ 2 / 8 := by positivity
      linarith
    · rw [example3L_apply, EReal.coe_le_coe_iff]
      exact le_of_eq (by ring)
  have hdual : ∀ y : ℝ,
      (⨅ x : ℝ, example3L x y) = if |y| ≤ 1 then ((-y ^ 2 / 8 : ℝ) : EReal) else ⊥ := by
    intro y
    split_ifs with hy
    · refine le_antisymm (iInf_le_of_le 0 ?_) (le_iInf fun x ↦ ?_)
      · simp [example3L_apply, neg_div]
      · rw [example3L_apply, EReal.coe_le_coe_iff]
        linarith [neg_mul_le_abs_of_abs_le_one hy x]
    · simpa [example3L] using iInf_abs_add_mul_sub_eq_bot (lt_of_not_ge hy) (y ^ 2 / 8)
  have hsup1 : (⨆ y : ℝ, ⨅ x : ℝ, example3L x y) = 0 := by
    refine le_antisymm (iSup_le fun y ↦ ?_) (le_iSup_of_le 0 ?_)
    · rw [hdual y]
      split_ifs with hy
      · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
        have : 0 ≤ y ^ 2 / 8 := by positivity
        linarith
      · exact bot_le
    · rw [hdual 0]
      simp
  have hsup2 : (⨆ y : ℝ, ((-y ^ 2 / 8 : ℝ) : EReal)) = 0 := by
    refine le_antisymm (iSup_le fun y ↦ ?_) (le_iSup_of_le 0 ?_)
    · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      have : 0 ≤ y ^ 2 / 8 := by positivity
      linarith
    · simp
  exact ⟨hprimal, hdual, hsup1, hsup2⟩

/-- Exact formula for the modified duality gap of `example3L`. -/
theorem example3_modGapFun (z : WithLp 2 (ℝ × ℝ)) :
    modGapFun example3L z = ((|z.ofLp.1| + z.ofLp.2 ^ 2 / 8 : ℝ) : EReal) := by
  rw [modGapFun_of_saddlePointSet_eq_singleton example3_saddlePointSet z]
  simp only [example3L_apply, abs_zero, mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, ← EReal.coe_sub]
  congr 1
  ring

/-- `example3L` is not globally inf-sharp for any `μ : ℝ`. -/
theorem example3_not_isInfSharp : ¬ ∃ μ : ℝ, IsInfSharpLagrangian example3L μ := by
  rintro ⟨μ, _, hμ, hbound⟩
  have hpt := hbound (WithLp.toLp 2 (0, 4 * μ))
  rw [example3_saddlePointSet, infDist_singleton_zero, norm_withLp_toLp_snd_zero,
    abs_of_pos (by linarith), example3_modGapFun, EReal.coe_le_coe_iff] at hpt
  have h0 : 0 < μ ^ 2 := sq_pos_of_pos hμ
  dsimp at hpt
  linarith

end CoupledQuadraticDual

/-! ### Coupled bounded-domain Lagrangian `|x| + x y - |y|` -/

section CoupledAbs

/-- Coupled Lagrangian `example4L x y = |x| + x * y - |y|` on `ℝ × ℝ`. -/
def example4L (x y : ℝ) : EReal :=
  ((|x| + x * y - |y| : ℝ) : EReal)

/-- Definitional formula for `example4L`. -/
theorem example4L_def : example4L = fun x y : ℝ ↦ ((|x| + x * y - |y| : ℝ) : EReal) :=
  rfl

/-- Applied formula for `example4L`. -/
@[simp, grind =]
theorem example4L_apply (x y : ℝ) : example4L x y = ((|x| + x * y - |y| : ℝ) : EReal) :=
  rfl

/-- Fenchel conjugate of the extended-real indicator of `[-1, 1]` on `ℝ` is `|·|`. -/
theorem fenchelConjugate_indicator_unitBall (y : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun w : ℝ ↦ if |w| ≤ 1 then (0 : EReal) else ⊤) y =
      ((|y| : ℝ) : EReal) := by
  rw [fenchelConjugate_innerₗ_eq_iSup]
  refine le_antisymm (iSup_le fun w ↦ ?_) (le_iSup_of_le (if 0 ≤ y then 1 else -1) ?_)
  · by_cases hw : |w| ≤ 1
    · simp only [hw, ↓reduceIte, sub_zero, Real.inner_apply, EReal.coe_le_coe_iff]
      have h1 : y * w ≤ |y * w| := le_abs_self _
      rw [abs_mul] at h1
      nlinarith [abs_nonneg y]
    · simp only [hw, ↓reduceIte, EReal.sub_top, bot_le]
  · by_cases hy : 0 ≤ y
    · simp only [hy, ↓reduceIte, abs_one, le_refl, sub_zero, Real.inner_apply, mul_one,
        EReal.coe_le_coe_iff]
      exact (abs_of_nonneg hy).le
    · have hyn : y < 0 := lt_of_not_ge hy
      simp only [hy, ↓reduceIte, abs_neg, abs_one, le_refl, sub_zero, Real.inner_apply, mul_neg,
        mul_one, EReal.coe_le_coe_iff]
      exact (abs_of_neg hyn).le

/-- Representation of `example4L` as the composite Lagrangian for `|·|`, the indicator of
`[-1, 1]`, and `id`. -/
theorem example4_eq_lagrangian (x y : ℝ) :
    example4L x y =
      lagrangian (fun x : ℝ ↦ ((|x| : ℝ) : EReal))
        (fun y : ℝ ↦ if |y| ≤ 1 then (0 : EReal) else ⊤)
        (ContinuousLinearMap.id ℝ ℝ) x y := by
  rw [lagrangian_of_ne_top (f := fun x : ℝ ↦ ((|x| : ℝ) : EReal)) _ _ (EReal.coe_ne_top _),
    ContinuousLinearMap.id_apply, Real.inner_apply, fenchelConjugate_indicator_unitBall,
    example4L_apply, ← EReal.coe_add, ← EReal.coe_sub]

/-- The unique saddle point of `example4L` is `(0, 0)`. -/
theorem example4_saddlePointSet :
    saddlePointSet example4L = {WithLp.toLp 2 (0, 0)} := by
  ext z
  rw [mem_saddlePointSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    have h00 := hz 0 0
    simp only [example4L_apply, abs_zero, mul_zero, zero_mul, add_zero, sub_zero,
      zero_sub, EReal.coe_le_coe_iff] at h00
    have hx0 : z.ofLp.1 = 0 :=
      abs_eq_zero.mp (by linarith [abs_nonneg z.ofLp.1, abs_nonneg z.ofLp.2])
    have hy0 : z.ofLp.2 = 0 :=
      abs_eq_zero.mp (by linarith [abs_nonneg z.ofLp.1, abs_nonneg z.ofLp.2])
    exact congrArg (WithLp.toLp 2) (Prod.ext hx0 hy0)
  · rintro rfl x y
    simp only [example4L_apply, abs_zero, zero_mul, add_zero, zero_sub, mul_zero, sub_zero,
      EReal.coe_le_coe_iff]
    linarith [abs_nonneg x, abs_nonneg y]

/-- Primal and dual problems corresponding to `example4L`. -/
theorem example4_primal_dual :
    (∀ x : ℝ, (⨆ y : ℝ, example4L x y) = if |x| ≤ 1 then ((|x| : ℝ) : EReal) else ⊤) ∧
      (∀ y : ℝ, (⨅ x : ℝ, example4L x y) = if |y| ≤ 1 then ((-|y| : ℝ) : EReal) else ⊥) := by
  constructor
  · intro x
    split_ifs with hx
    · refine le_antisymm (iSup_le fun y ↦ ?_) (le_iSup_of_le 0 ?_)
      · rw [example4L_apply, EReal.coe_le_coe_iff]
        have h := neg_mul_le_abs_of_abs_le_one hx (-y)
        rw [abs_neg] at h
        linarith
      · simp [example4L_apply]
    · rw [EReal.eq_top_iff_forall_lt]
      intro M
      have hx1 : 1 < |x| := lt_of_not_ge hx
      set R : ℝ := max 0 ((M + 1 - |x|) / (|x| - 1))
      set y : ℝ := if 0 ≤ x then R else -R
      have hy_eq : x * y - |y| = (|x| - 1) * R := by
        have hR : 0 ≤ R := le_max_left _ _
        by_cases hxs : 0 ≤ x
        · simp only [y, hxs, ↓reduceIte, abs_of_nonneg hR, abs_of_nonneg hxs]
          ring
        · have hxn : x < 0 := lt_of_not_ge hxs
          simp only [y, hxs, ↓reduceIte, abs_neg, abs_of_nonneg hR, abs_of_neg hxn]
          ring
      have hbd : M + 1 - |x| ≤ (|x| - 1) * R := by
        have hden : 0 < |x| - 1 := sub_pos.mpr hx1
        have hR : (M + 1 - |x|) / (|x| - 1) ≤ R := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_left hR hden.le
        rwa [mul_div_cancel₀ _ hden.ne'] at hmul
      refine lt_of_lt_of_le ?_ (le_iSup (fun y ↦ example4L x y) y)
      rw [example4L_apply, EReal.coe_lt_coe_iff]
      linarith
  · intro y
    split_ifs with hy
    · refine le_antisymm (iInf_le_of_le 0 ?_) (le_iInf fun x ↦ ?_)
      · simp [example4L_apply]
      · rw [example4L_apply, EReal.coe_le_coe_iff]
        linarith [neg_mul_le_abs_of_abs_le_one hy x]
    · simpa [example4L] using iInf_abs_add_mul_sub_eq_bot (lt_of_not_ge hy) |y|

/-- Exact formula for the modified duality gap of `example4L`. -/
theorem example4_modGapFun (z : WithLp 2 (ℝ × ℝ)) :
    modGapFun example4L z = ((|z.ofLp.1| + |z.ofLp.2| : ℝ) : EReal) := by
  rw [modGapFun_of_saddlePointSet_eq_singleton example4_saddlePointSet z]
  simp only [example4L_apply, abs_zero, mul_zero, add_zero, sub_zero, ← EReal.coe_sub]
  congr 1
  ring

/-- `example4L` is globally `1`-inf-sharp. -/
theorem example4_isInfSharp : IsInfSharpLagrangian example4L 1 := by
  refine ⟨?_, one_pos, fun z ↦ ?_⟩
  · rw [example4_saddlePointSet]
    exact Set.singleton_nonempty _
  · rw [example4_saddlePointSet, infDist_singleton_zero, one_mul, example4_modGapFun,
      EReal.coe_le_coe_iff]
    exact norm_withLp_prod_real_le_abs_add_abs z

end CoupledAbs

/-! ### Weakly convex-concave function `|x| + |x² - 1| + x y - |y| - |y² - 1|` -/

section WeaklyConvexConcave

/-- Weakly convex-concave saddle function
`example5K x y = |x| + |x ^ 2 - 1| + x * y - |y| - |y ^ 2 - 1|` on `ℝ × ℝ`. -/
def example5K (x y : ℝ) : EReal :=
  ((|x| + |x ^ 2 - 1| + x * y - |y| - |y ^ 2 - 1| : ℝ) : EReal)

/-- Definitional formula for `example5K`. -/
theorem example5K_def :
    example5K = fun x y : ℝ ↦ ((|x| + |x ^ 2 - 1| + x * y - |y| - |y ^ 2 - 1| : ℝ) : EReal) :=
  rfl

/-- Applied formula for `example5K`. -/
@[simp, grind =]
theorem example5K_apply (x y : ℝ) :
    example5K x y = ((|x| + |x ^ 2 - 1| + x * y - |y| - |y ^ 2 - 1| : ℝ) : EReal) :=
  rfl

private lemma one_le_abs_add_abs_sq_sub_one (t : ℝ) : 1 ≤ |t| + |t ^ 2 - 1| := by
  by_cases ht : |t| ≤ 1
  · have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
    rw [abs_of_nonpos (sub_nonpos.mpr hsq)]
    nlinarith [sq_abs t, abs_nonneg t]
  · have h1 : 1 < |t| := lt_of_not_ge ht
    have hsq : 1 < t ^ 2 := by nlinarith [sq_abs t]
    rw [abs_of_pos (sub_pos.mpr hsq)]
    nlinarith

private lemma abs_add_abs_sq_sub_one_eq_one_iff {t : ℝ} :
    |t| + |t ^ 2 - 1| = 1 ↔ t = 0 ∨ t = 1 ∨ t = -1 := by
  constructor
  · intro h
    by_cases ht : |t| ≤ 1
    · have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
      rw [abs_of_nonpos (sub_nonpos.mpr hsq)] at h
      have hfac : |t| * (1 - |t|) = 0 := by nlinarith [sq_abs t]
      rcases mul_eq_zero.mp hfac with h0 | h1
      · left; exact abs_eq_zero.mp h0
      · right; exact abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp (by linarith)
    · have h1 : 1 < |t| := lt_of_not_ge ht
      have hsq : 1 < t ^ 2 := by nlinarith [sq_abs t]
      rw [abs_of_pos (sub_pos.mpr hsq)] at h
      nlinarith
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- The unique saddle point of `example5K` is `(0, 0)`. -/
theorem example5_saddlePointSet :
    saddlePointSet example5K = {WithLp.toLp 2 (0, 0)} := by
  ext z
  rw [mem_saddlePointSet_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    have h00 := hz 0 0
    simp only [example5K_apply, abs_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_sub, abs_neg, abs_one, add_zero, sub_zero, zero_add, zero_mul,
      EReal.coe_le_coe_iff] at h00
    have hx_ge := one_le_abs_add_abs_sq_sub_one z.ofLp.1
    have hy_ge := one_le_abs_add_abs_sq_sub_one z.ofLp.2
    have hx_eq : |z.ofLp.1| + |z.ofLp.1 ^ 2 - 1| = 1 := by linarith
    have hy_eq : |z.ofLp.2| + |z.ofLp.2 ^ 2 - 1| = 1 := by linarith
    have hx_cand := abs_add_abs_sq_sub_one_eq_one_iff.mp hx_eq
    have hy_cand := abs_add_abs_sq_sub_one_eq_one_iff.mp hy_eq
    have h0y := hz 0 z.ofLp.2
    have hx0 := hz z.ofLp.1 0
    simp only [example5K_apply, abs_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_sub, abs_neg, abs_one, zero_add, mul_zero, add_zero, sub_zero,
      EReal.coe_le_coe_iff] at h0y hx0
    have hprod : z.ofLp.1 * z.ofLp.2 = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hx0' | hy0'
    · have hy0'' : z.ofLp.2 = 0 := by
        rcases hy_cand with hy_z | hy_p | hy_n
        · exact hy_z
        · have hbad := hz (-1 / 2) z.ofLp.2
          rw [hy_p, hx0', example5K_apply, example5K_apply, EReal.coe_le_coe_iff] at hbad
          norm_num at hbad
        · have hbad := hz (1 / 2) z.ofLp.2
          rw [hy_n, hx0', example5K_apply, example5K_apply, EReal.coe_le_coe_iff] at hbad
          norm_num at hbad
      exact congrArg (WithLp.toLp 2) (Prod.ext hx0' hy0'')
    · have hx0'' : z.ofLp.1 = 0 := by
        rcases hx_cand with hx_z | hx_p | hx_n
        · exact hx_z
        · have hbad := hz z.ofLp.1 (1 / 2)
          rw [hx_p, hy0', example5K_apply, example5K_apply, EReal.coe_le_coe_iff] at hbad
          norm_num at hbad
        · have hbad := hz z.ofLp.1 (-1 / 2)
          rw [hx_n, hy0', example5K_apply, example5K_apply, EReal.coe_le_coe_iff] at hbad
          norm_num at hbad
      exact congrArg (WithLp.toLp 2) (Prod.ext hx0'' hy0')
  · rintro rfl x y
    simp only [example5K_apply, abs_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_sub, abs_neg, abs_one, zero_add, mul_zero, add_zero, sub_zero,
      EReal.coe_le_coe_iff]
    linarith [one_le_abs_add_abs_sq_sub_one x, one_le_abs_add_abs_sq_sub_one y]

/-- `example5K` is `2`-weakly convex in the first variable and `2`-weakly concave in the second
variable. -/
theorem example5_weaklyConvex_concave :
    (∀ y : ℝ, IsRhoWeaklyConvex 2 (fun x ↦ example5K x y)) ∧
      (∀ x : ℝ, IsRhoWeaklyConvex 2 (fun y ↦ -example5K x y)) := by
  have hbase := example1_isRhoWeaklyConvex (-1) 1
  have hbase' : IsRhoWeaklyConvex 2 (fun t : ℝ ↦ ((|t ^ 2 - 1| : ℝ) : EReal)) := by
    have heq : (fun t : ℝ ↦ ((|t ^ 2 - 1| : ℝ) : EReal)) =
        fun t : ℝ ↦ ((|(t - (-1)) * (t - 1)| : ℝ) : EReal) := by
      ext t
      congr 2
      ring
    rwa [heq]
  constructor
  · intro y
    have hfun : (fun x : ℝ ↦ example5K x y) =
        fun x : ℝ ↦ ((|x ^ 2 - 1| + (|x| + y * x + (-|y| - |y ^ 2 - 1|)) : ℝ) : EReal) := by
      ext x
      simp only [example5K_apply]
      congr 1
      ring
    rw [hfun]
    exact isRhoWeaklyConvex_coe_add_convexOn (by norm_num) hbase'
      (convexOn_abs_add_affine y (-|y| - |y ^ 2 - 1|))
  · intro x
    have hfun : (fun y : ℝ ↦ -example5K x y) =
        fun y : ℝ ↦ ((|y ^ 2 - 1| + (|y| + (-x) * y + (-|x| - |x ^ 2 - 1|)) : ℝ) : EReal) := by
      ext y
      simp only [example5K_apply, ← EReal.coe_neg]
      congr 1
      ring
    rw [hfun]
    exact isRhoWeaklyConvex_coe_add_convexOn (by norm_num) hbase'
      (convexOn_abs_add_affine (-x) (-|x| - |x ^ 2 - 1|))

/-- Exact formula for the modified duality gap of `example5K`. -/
theorem example5_modGapFun (z : WithLp 2 (ℝ × ℝ)) :
    modGapFun example5K z =
      ((|z.ofLp.1| + |z.ofLp.1 ^ 2 - 1| + |z.ofLp.2| + |z.ofLp.2 ^ 2 - 1| - 2 : ℝ) : EReal) := by
  rw [modGapFun_of_saddlePointSet_eq_singleton example5_saddlePointSet z]
  simp only [example5K_apply, abs_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_sub, abs_neg, abs_one, add_zero, sub_zero, zero_mul, zero_add, ← EReal.coe_sub]
  congr 1
  ring

/-- Global linear lower bound `‖z‖ - 2 ≤ modGapFun example5K z`. -/
theorem example5_modGapFun_ge (z : WithLp 2 (ℝ × ℝ)) :
    ((‖z‖ - 2 : ℝ) : EReal) ≤ modGapFun example5K z := by
  rw [example5_modGapFun, EReal.coe_le_coe_iff]
  linarith [norm_withLp_prod_real_le_abs_add_abs z,
    abs_nonneg (z.ofLp.1 ^ 2 - 1), abs_nonneg (z.ofLp.2 ^ 2 - 1)]

/-- Spurious zeros of `modGapFun example5K` outside `saddlePointSet example5K`. -/
theorem example5_zero_non_saddle :
    (WithLp.toLp 2 (0, 1) ∉ saddlePointSet example5K ∧
        modGapFun example5K (WithLp.toLp 2 (0, 1)) = 0) ∧
      (WithLp.toLp 2 (1, 1) ∉ saddlePointSet example5K ∧
        modGapFun example5K (WithLp.toLp 2 (1, 1)) = 0) ∧
      (WithLp.toLp 2 (1, 0) ∉ saddlePointSet example5K ∧
        modGapFun example5K (WithLp.toLp 2 (1, 0)) = 0) := by
  have hne : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → WithLp.toLp 2 (a, b) ∉ saddlePointSet example5K := by
    intro a b hab h
    rw [example5_saddlePointSet, Set.mem_singleton_iff] at h
    have heq := congrArg (fun z : WithLp 2 (ℝ × ℝ) ↦ z.ofLp) h
    rcases hab with ha | hb
    · exact ha (congrArg Prod.fst heq)
    · exact hb (congrArg Prod.snd heq)
  refine ⟨⟨hne 0 1 (Or.inr one_ne_zero), ?_⟩, ⟨hne 1 1 (Or.inl one_ne_zero), ?_⟩,
    ⟨hne 1 0 (Or.inl one_ne_zero), ?_⟩⟩ <;>
    · rw [example5_modGapFun]
      norm_num

/-- `example5K` is not globally inf-sharp for any `μ : ℝ`. -/
theorem example5_not_isInfSharp : ¬ ∃ μ : ℝ, IsInfSharpLagrangian example5K μ := by
  rintro ⟨μ, _, hμ, hbound⟩
  have hpt := hbound (WithLp.toLp 2 (0, 1))
  rw [example5_saddlePointSet, infDist_singleton_zero, norm_withLp_toLp_snd_zero,
    abs_one, mul_one, example5_zero_non_saddle.1.2, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hpt
  linarith

/-- `example5K` is locally `μ`-inf-sharp on `{z | ‖z‖ ≤ 1 - μ}` for every `0 < μ < 1`,
but fails local `1`-inf-sharpness on every open ball around `(0, 0)`. -/
theorem example5_local_isInfSharp :
    (∀ μ : ℝ, 0 < μ → μ < 1 → ∀ z : WithLp 2 (ℝ × ℝ), ‖z‖ ≤ 1 - μ →
        ((μ * Metric.infDist z (saddlePointSet example5K) : ℝ) : EReal) ≤
          modGapFun example5K z) ∧
      ¬ ∃ r : ℝ, 0 < r ∧ ∀ z : WithLp 2 (ℝ × ℝ), ‖z‖ < r →
        ((1 * Metric.infDist z (saddlePointSet example5K) : ℝ) : EReal) ≤
          modGapFun example5K z := by
  constructor
  · intro μ hμ0 hμ1 z hz
    rw [example5_saddlePointSet, infDist_singleton_zero, example5_modGapFun, EReal.coe_le_coe_iff]
    have hnorm_sq : ‖z‖ ^ 2 = z.ofLp.1 ^ 2 + z.ofLp.2 ^ 2 := by
      rw [norm_withLp_prod_real_eq, Real.sq_sqrt (by positivity)]
    have hz_lt1 : ‖z‖ < 1 := by linarith
    have hx_le : z.ofLp.1 ^ 2 ≤ 1 := by
      have : z.ofLp.1 ^ 2 ≤ ‖z‖ ^ 2 := by linarith [sq_nonneg z.ofLp.2]
      nlinarith [norm_nonneg z]
    have hy_le : z.ofLp.2 ^ 2 ≤ 1 := by
      have : z.ofLp.2 ^ 2 ≤ ‖z‖ ^ 2 := by linarith [sq_nonneg z.ofLp.1]
      nlinarith [norm_nonneg z]
    rw [abs_of_nonpos (sub_nonpos.mpr hx_le), abs_of_nonpos (sub_nonpos.mpr hy_le)]
    have hnorm_le := norm_withLp_prod_real_le_abs_add_abs z
    have hquad : μ * ‖z‖ ≤ ‖z‖ - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    linarith
  · rintro ⟨r, hr, hball⟩
    set t : ℝ := min (1 / 2) (r / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hr)
    have ht_lt_r : t < r := (min_le_right _ _).trans_lt (half_lt_self hr)
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have hnorm : ‖WithLp.toLp 2 (t, (0 : ℝ))‖ = t := by
      rw [norm_withLp_toLp_fst_zero, abs_of_pos ht_pos]
    have hpt := hball (WithLp.toLp 2 (t, 0)) (by rwa [hnorm])
    rw [example5_saddlePointSet, infDist_singleton_zero, hnorm, example5_modGapFun,
      EReal.coe_le_coe_iff] at hpt
    have ht_sq_le : t ^ 2 ≤ 1 := by nlinarith
    dsimp at hpt
    rw [abs_of_pos ht_pos, abs_of_nonpos (sub_nonpos.mpr ht_sq_le), abs_zero,
      zero_pow two_ne_zero, zero_sub, abs_neg, abs_one] at hpt
    have hsq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    linarith

end WeaklyConvexConcave

end

end Papers.arxiv_2410_20977

end
