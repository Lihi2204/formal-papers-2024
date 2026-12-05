module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoxi Liu, Mattia Magnabosco, Yicheng Xia,
   "On the existence of $L^p$-Optimal Transport maps for norms on $\mathbb{R}^N$",
   arXiv:2410.22576 (v1), https://arxiv.org/abs/2410.22576v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Convex
public import Papers.arxiv_2410_22576.Defs

/-!
# Section 3: Cylinder-Like Convex Functions and Examples

This module formalizes Section 3 of Guoxi Liu, Mattia Magnabosco, and Yicheng Xia,
*On the existence of $L^p$-Optimal Transport maps for norms on $\mathbb{R}^N$*
(`arXiv:2410.22576v1`, `main.tex` lines 316–550).

## Main declarations

- **Families of cylinder-like functions**: `isCylinderLike_of_isStrictlyConvexNorm`,
  `isCylinderLike_normSeminorm`, `isCylinderLike_seminorm_fin_two`,
  `isCylinderLikeNorm_of_isNormSeminorm_fin_two`, `absInnerSeminorm`, and
  `isCylinderLike_abs_inner`.
- **Closure operations**: `IsCylinderLike.max`, `coordProj`, `coordProjLinearMap`, and
  `IsCylinderLike.comp_coordProj`.
- **Examples and counterexample**: `cylinderNormR3`, `cylinderSeminormR3`,
  `isCylinderLikeNorm_cylinderSeminormR3`, `crystallineSeminorm`,
  `isCylinderLikeNorm_crystallineSeminorm`, `doubleConeNormR3`, `doubleConeSeminormR3`,
  `not_isCylinderLike_doubleConeNormR3`, and `not_isCylinderLikeNorm_doubleConeSeminormR3`.

## Source correspondence

- **Section 3 (`main.tex` lines 355–415, Proposition 3.4 `\label{CylinderLikeFunctionsProp}`)**:
  `isCylinderLike_of_isStrictlyConvexNorm`, `isCylinderLike_seminorm_fin_two`, and
  `isCylinderLike_abs_inner`.
- **Section 3 (`main.tex` lines 417–521, Proposition 3.5 `\label{BuildingCylinderLikeFunctions}`)**:
  `IsCylinderLike.max` and `IsCylinderLike.comp_coordProj`.
- **Section 3 (`main.tex` lines 525–549, Examples 3.6–3.8)**:
  `isCylinderLikeNorm_cylinderSeminormR3` (Example 3.6), `isCylinderLikeNorm_crystallineSeminorm`
  (Example 3.7), and `not_isCylinderLike_doubleConeNormR3` (Example 3.8).

## Formalization Notes

- None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22576

/-! ### Proposition 3.4(i): Strictly Convex Norms on $\mathbb{R}^N$ -/

/-- Every strictly convex norm $p$ on $\mathbb{R}^N$ is cylinder-like. -/
theorem isCylinderLike_of_isStrictlyConvexNorm {N : ℕ} {p : Seminorm ℝ (Euclid N)}
    (hp : IsStrictlyConvexNorm p) :
    IsCylinderLike (fun x : Euclid N ↦ p x) := by
  refine isCylinderLike_of_compl_strictConvexitySet
    (convexOn_univ_seminorm p) (apply_nonneg p) (fun xbar ybar hne heq hcompl ↦ ?_)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlt := hp.strict_combo xbar ybar hne heq (1 / 2) hhalf
  have hfl := (mem_compl_strictConvexitySet_iff (convexOn_univ_seminorm p)).mp hcompl (1 / 2) hhalf
  linarith

/-- Every strictly convex norm $p$ on $\mathbb{R}^N$ is a cylinder-like norm. -/
theorem isCylinderLikeNorm_of_isStrictlyConvexNorm {N : ℕ} {p : Seminorm ℝ (Euclid N)}
    (hp : IsStrictlyConvexNorm p) : IsCylinderLikeNorm p :=
  ⟨hp.isNorm, isCylinderLike_of_isStrictlyConvexNorm hp⟩

/-- The Euclidean norm on $\mathbb{R}^N$ is a strictly convex norm. -/
theorem isStrictlyConvexNorm_normSeminorm {N : ℕ} :
    IsStrictlyConvexNorm (normSeminorm ℝ (Euclid N)) where
  isNorm := isNormSeminorm_iff.mpr (fun _ hx ↦ norm_eq_zero.mp hx)
  strict_combo x y hne heq t ht :=
    norm_combo_lt_of_ne le_rfl heq.symm.le hne ht.1 (by linarith [ht.2]) (by ring)

/-- The Euclidean norm on $\mathbb{R}^N$ is cylinder-like. -/
theorem isCylinderLike_normSeminorm {N : ℕ} :
    IsCylinderLike (fun x : Euclid N ↦ normSeminorm ℝ (Euclid N) x) :=
  isCylinderLike_of_isStrictlyConvexNorm isStrictlyConvexNorm_normSeminorm

/-- The Euclidean norm on $\mathbb{R}^N$ is a cylinder-like norm. -/
theorem isCylinderLikeNorm_normSeminorm {N : ℕ} :
    IsCylinderLikeNorm (normSeminorm ℝ (Euclid N)) :=
  isCylinderLikeNorm_of_isStrictlyConvexNorm isStrictlyConvexNorm_normSeminorm

/-! ### Proposition 3.4(ii): Every Norm on $\mathbb{R}^2$ is Cylinder-Like -/

/-- Along the line $t \mapsto \bar{y} + t\bar{v}$, the function $f(t) = p(\bar{y} + t \bar{v})$
is convex on $\mathbb{R}$. -/
private lemma convexOn_ray_seminorm {N : ℕ} (p : Seminorm ℝ (Euclid N)) (ybar vbar : Euclid N) :
    ConvexOn ℝ univ (fun t : ℝ ↦ p (ybar + t • vbar)) := by
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  have hcomb : ybar + (a * s + b * t) • vbar = a • (ybar + s • vbar) + b • (ybar + t • vbar) := by
    rw [smul_add, smul_add, add_smul, mul_smul, mul_smul]
    calc ybar + (a • s • vbar + b • t • vbar)
        = (a + b) • ybar + (a • s • vbar + b • t • vbar) := by rw [hab, one_smul]
      _ = a • ybar + a • s • vbar + (b • ybar + b • t • vbar) := by rw [add_smul]; abel
  dsimp; rw [hcomb]
  exact (convexOn_univ_seminorm p).2 trivial trivial ha hb hab

/-- If $f : \mathbb{R} \to \mathbb{R}$ is convex and takes the constant value $c$ on $[0, 1]$,
then $c \le f(t)$ for all $t \in \mathbb{R}$. -/
private lemma le_of_convexOn_const_Icc {f : ℝ → ℝ} {c : ℝ}
    (hf : ConvexOn ℝ univ f) (hconst : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f t = c) (t : ℝ) : c ≤ f t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · let a : ℝ := 1 / (1 - t)
    let b : ℝ := -t / (1 - t)
    have h1t : 0 < 1 - t := by linarith
    have ha : 0 < a := div_pos one_pos h1t
    have hb : 0 ≤ b := div_nonneg (by linarith) h1t.le
    have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, ← sub_eq_add_neg, div_self h1t.ne']
    have hcomb : a * t + b * 1 = 0 := by dsimp [a, b]; ring
    have hcvx := hf.2 (x := t) (y := 1) trivial trivial ha.le hb hab
    simp only [smul_eq_mul] at hcvx
    rw [hcomb, hconst 0 le_rfl zero_le_one, hconst 1 zero_le_one le_rfl] at hcvx
    have hac : c - b * c = a * c := by
      calc c - b * c = (a + b) * c - b * c := by rw [hab, one_mul]
        _ = a * c := by ring
    exact le_of_mul_le_mul_left (by linarith) ha
  · rw [hconst 0 le_rfl zero_le_one]
  · rcases le_or_gt t 1 with ht1 | ht1
    · rw [hconst t ht0.le ht1]
    · let a : ℝ := 1 - 1 / t
      let b : ℝ := 1 / t
      have hb : 0 < b := div_pos one_pos ht0
      have ha : 0 ≤ a := sub_nonneg.mpr (div_le_one_of_le₀ ht1.le ht0.le)
      have hab : a + b = 1 := sub_add_cancel 1 (1 / t)
      have hcomb : a * 0 + b * t = 1 := by
        dsimp [a, b]; rw [mul_zero, zero_add, one_div_mul_cancel ht0.ne']
      have hcvx := hf.2 (x := 0) (y := t) trivial trivial ha hb.le hab
      simp only [smul_eq_mul] at hcvx
      rw [hcomb, hconst 1 zero_le_one le_rfl, hconst 0 le_rfl zero_le_one] at hcvx
      have hbc : c - a * c = b * c := by
        calc c - a * c = (a + b) * c - a * c := by rw [hab, one_mul]
          _ = b * c := by ring
      exact le_of_mul_le_mul_left (by linarith) hb

/-- If $f : \mathbb{R} \to \mathbb{R}$ is convex and constant on $[0, 1]$, then $f$ is
non-decreasing on $[1/2, \infty)$. -/
private lemma mono_Ici_half_of_convexOn_const_Icc {f : ℝ → ℝ} {c : ℝ}
    (hf : ConvexOn ℝ univ f) (hconst : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f t = c)
    {s t : ℝ} (hs : 1 / 2 ≤ s) (hst : s ≤ t) : f s ≤ f t := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · have hthalf : 0 < t - 1 / 2 := by linarith
    let θ : ℝ := (s - 1 / 2) / (t - 1 / 2)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hthalf.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hthalf).mpr (by linarith))
    have hcomb : (1 - θ) * (1 / 2 : ℝ) + θ * t = s := by
      have := div_mul_cancel₀ (s - 1 / 2) hthalf.ne'; linarith
    have hcvx := hf.2 (x := (1 / 2 : ℝ)) (y := t) trivial trivial hθ1 hθ0 (by ring)
    simp only [smul_eq_mul] at hcvx
    rw [hcomb, hconst (1 / 2) (by norm_num) (by norm_num)] at hcvx
    have hct : c ≤ f t := le_of_convexOn_const_Icc hf hconst t
    nlinarith

/-- If $f : \mathbb{R} \to \mathbb{R}$ is convex and constant on $[0, 1]$, then $f$ is
non-increasing on $(-\infty, 1/2]$. -/
private lemma antitone_Iic_half_of_convexOn_const_Icc {f : ℝ → ℝ} {c : ℝ}
    (hf : ConvexOn ℝ univ f) (hconst : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f t = c)
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 1 / 2) : f t ≤ f s := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · have hshalf : 0 < 1 / 2 - s := by linarith
    let θ : ℝ := (1 / 2 - t) / (1 / 2 - s)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hshalf.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hshalf).mpr (by linarith))
    have hcomb : (1 - θ) * (1 / 2 : ℝ) + θ * s = t := by
      have := div_mul_cancel₀ (1 / 2 - t) hshalf.ne'; linarith
    have hcvx := hf.2 (x := (1 / 2 : ℝ)) (y := s) trivial trivial hθ1 hθ0 (by ring)
    simp only [smul_eq_mul] at hcvx
    rw [hcomb, hconst (1 / 2) (by norm_num) (by norm_num)] at hcvx
    have hcs : c ≤ f s := le_of_convexOn_const_Icc hf hconst s
    nlinarith

/-- In $\mathbb{R}^2$, if $\bar{x} \neq \bar{y}$ lie on a flat part of the level set of a norm $p$,
then $\bar{y}$ and $\bar{v} = \bar{x} - \bar{y}$ have non-zero determinant
$\Delta = \bar{y}_0 \bar{v}_1 - \bar{y}_1 \bar{v}_0 \neq 0$. -/
private lemma det_fin_two_ne_zero_of_flat_segment {p : Seminorm ℝ (Euclid 2)}
    (hp : IsNormSeminorm p) {xbar ybar : Euclid 2} (hne : xbar ≠ ybar)
    (hconst : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → p (ybar + t • (xbar - ybar)) = p xbar) :
    ybar.ofLp 0 * (xbar - ybar).ofLp 1 - ybar.ofLp 1 * (xbar - ybar).ofLp 0 ≠ 0 := by
  have hp' := isNormSeminorm_iff.mp hp
  intro hdet
  let vbar : Euclid 2 := xbar - ybar
  have hdet' : ybar.ofLp 0 * vbar.ofLp 1 - ybar.ofLp 1 * vbar.ofLp 0 = 0 := hdet
  have hy0 : ybar ≠ 0 := by
    intro hy
    have hpy : p ybar = 0 := by rw [hy, map_zero]
    have hpx : p xbar = 0 := by simpa [hpy] using (hconst 0 le_rfl zero_le_one).symm
    exact hne ((hp' xbar hpx).trans hy.symm)
  have hpy_pos : 0 < p ybar :=
    lt_of_le_of_ne (apply_nonneg p ybar) (fun h ↦ hy0 (hp' ybar h.symm))
  have hsq_pos : 0 < ybar.ofLp 0 ^ 2 + ybar.ofLp 1 ^ 2 := by
    by_contra hle
    have h0 : ybar.ofLp 0 = 0 := by nlinarith [sq_nonneg (ybar.ofLp 0), sq_nonneg (ybar.ofLp 1)]
    have h1 : ybar.ofLp 1 = 0 := by nlinarith [sq_nonneg (ybar.ofLp 0), sq_nonneg (ybar.ofLp 1)]
    exact hy0 (by ext i; fin_cases i <;> assumption)
  let k : ℝ := (ybar.ofLp 0 * vbar.ofLp 0 + ybar.ofLp 1 * vbar.ofLp 1) /
    (ybar.ofLp 0 ^ 2 + ybar.ofLp 1 ^ 2)
  have hv_eq : vbar = k • ybar := by
    ext i; fin_cases i
    · dsimp [k]; rw [div_mul_eq_mul_div, eq_div_iff hsq_pos.ne']
      calc vbar.ofLp 0 * (ybar.ofLp 0 ^ 2 + ybar.ofLp 1 ^ 2)
          = (ybar.ofLp 0 * vbar.ofLp 0 + ybar.ofLp 1 * vbar.ofLp 1) * ybar.ofLp 0 -
            ybar.ofLp 1 * (ybar.ofLp 0 * vbar.ofLp 1 - ybar.ofLp 1 * vbar.ofLp 0) := by ring
        _ = (ybar.ofLp 0 * vbar.ofLp 0 + ybar.ofLp 1 * vbar.ofLp 1) * ybar.ofLp 0 := by
          rw [hdet', mul_zero, sub_zero]
    · dsimp [k]; rw [div_mul_eq_mul_div, eq_div_iff hsq_pos.ne']
      calc vbar.ofLp 1 * (ybar.ofLp 0 ^ 2 + ybar.ofLp 1 ^ 2)
          = (ybar.ofLp 0 * vbar.ofLp 0 + ybar.ofLp 1 * vbar.ofLp 1) * ybar.ofLp 1 +
            ybar.ofLp 0 * (ybar.ofLp 0 * vbar.ofLp 1 - ybar.ofLp 1 * vbar.ofLp 0) := by ring
        _ = (ybar.ofLp 0 * vbar.ofLp 0 + ybar.ofLp 1 * vbar.ofLp 1) * ybar.ofLp 1 := by
          rw [hdet', mul_zero, add_zero]
  have hray : ∀ t : ℝ, p (ybar + t • vbar) = |1 + t * k| * p ybar := fun t ↦ by
    have hlin : ybar + t • vbar = (1 + t * k) • ybar := by
      rw [hv_eq, smul_smul, add_smul, one_smul]
    rw [hlin, map_smul_eq_mul, Real.norm_eq_abs]
  have h0 : p ybar = p xbar := by simpa using hconst 0 le_rfl zero_le_one
  have h1 : |1 + k| * p ybar = p ybar := by
    have h := hconst 1 zero_le_one le_rfl; rw [hray 1, one_mul, ← h0] at h; exact h
  have hhalf : |1 + k / 2| * p ybar = p ybar := by
    have h := hconst (1 / 2) (by norm_num) (by norm_num)
    rw [hray (1 / 2), ← h0] at h; ring_nf at h ⊢; exact h
  have habs1 : |1 + k| = 1 := mul_right_cancel₀ hpy_pos.ne' (h1.trans (one_mul _).symm)
  have habs2 : |1 + k / 2| = 1 := mul_right_cancel₀ hpy_pos.ne' (hhalf.trans (one_mul _).symm)
  have hsq1 : (1 + k) ^ 2 = 1 := by rw [← sq_abs, habs1, one_pow]
  have hsq2 : (1 + k / 2) ^ 2 = 1 := by rw [← sq_abs, habs2, one_pow]
  have hk0 : k = 0 := by nlinarith
  have hv0 : vbar = 0 := by rw [hv_eq, hk0, zero_smul]
  exact hne (sub_eq_zero.mp hv0)

/-- Every norm $p$ on $\mathbb{R}^2$ is cylinder-like. -/
theorem isCylinderLike_seminorm_fin_two {p : Seminorm ℝ (Euclid 2)}
    (hp : IsNormSeminorm p) : IsCylinderLike (fun x : Euclid 2 ↦ p x) := by
  refine isCylinderLike_of_compl_strictConvexitySet
    (convexOn_univ_seminorm p) (apply_nonneg p) (fun xbar ybar hne heq hcompl ↦ ?_)
  let vbar : Euclid 2 := xbar - ybar
  let f : ℝ → ℝ := fun t ↦ p (ybar + t • vbar)
  have hcomb : ∀ t : ℝ, ybar + t • vbar = t • xbar + (1 - t) • ybar := fun t ↦ by
    dsimp [vbar]; rw [smul_sub, sub_smul, one_smul]; abel
  have hconst : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f t = p xbar := by
    intro t ht0 ht1; dsimp [f]
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simp [heq]
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · simp [vbar]
      · have hfl := (mem_compl_strictConvexitySet_iff (convexOn_univ_seminorm p)).mp hcompl t
          ⟨ht0', ht1'⟩
        rw [hcomb t, hfl, heq]; ring
  have hf_cvx : ConvexOn ℝ univ f := convexOn_ray_seminorm p ybar vbar
  let Δ : ℝ := ybar.ofLp 0 * vbar.ofLp 1 - ybar.ofLp 1 * vbar.ofLp 0
  have hΔ : Δ ≠ 0 := det_fin_two_ne_zero_of_flat_segment hp hne hconst
  let L₁ : Euclid 2 → ℝ := fun z ↦ (z.ofLp 0 * vbar.ofLp 1 - z.ofLp 1 * vbar.ofLp 0) / Δ
  let L₂ : Euclid 2 → ℝ := fun z ↦ (ybar.ofLp 0 * z.ofLp 1 - ybar.ofLp 1 * z.ofLp 0) / Δ
  have hL₁_cont : Continuous L₁ := by dsimp [L₁]; fun_prop
  have hL₂_cont : Continuous L₂ := by dsimp [L₂]; fun_prop
  have hdecomp : ∀ z : Euclid 2, L₁ z • ybar + L₂ z • vbar = z := fun z ↦ by
    ext i; fin_cases i <;>
    · dsimp [L₁, L₂, Δ]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]; ring
  have hpf : ∀ z : Euclid 2, 0 < L₁ z → p z = L₁ z * f (L₂ z / L₁ z) := fun z hLz ↦ by
    have hz : z = L₁ z • (ybar + (L₂ z / L₁ z) • vbar) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hLz.ne', hdecomp z]
    conv_lhs => rw [hz]
    rw [map_smul_eq_mul, Real.norm_of_nonneg hLz.le]
  have hL₁_shift : ∀ (z : Euclid 2) (c : ℝ), L₁ (z + c • vbar) = L₁ z := fun z c ↦ by
    dsimp [L₁]; congr 1; ring
  have hL₂_shift : ∀ (z : Euclid 2) (c : ℝ), L₂ (z + c • vbar) = L₂ z + c := fun z c ↦ by
    have hnum : ybar.ofLp 0 * (z.ofLp 1 + c * vbar.ofLp 1) -
        ybar.ofLp 1 * (z.ofLp 0 + c * vbar.ofLp 0) =
        (ybar.ofLp 0 * z.ofLp 1 - ybar.ofLp 1 * z.ofLp 0) + c * Δ := by dsimp [Δ]; ring
    dsimp [L₂]; rw [hnum, add_div, mul_div_cancel_right₀ c hΔ]
  have hL₁_ybar : L₁ ybar = 1 := div_self hΔ
  have hL₂_ybar : L₂ ybar = 0 := by dsimp [L₂]; ring
  have hxbar_eq : xbar = ybar + (1 : ℝ) • vbar := by simp [vbar]
  have hL₁_xbar : L₁ xbar = 1 := by rw [hxbar_eq, hL₁_shift, hL₁_ybar]
  have hL₂_xbar : L₂ xbar = 1 := by rw [hxbar_eq, hL₂_shift, hL₂_ybar, zero_add]
  have hopen_x : IsOpen {x : Euclid 2 | 1 / 2 < L₁ x ∧ 3 / 4 * L₁ x < L₂ x} :=
    (isOpen_lt continuous_const hL₁_cont).inter
      (isOpen_lt (continuous_const.mul hL₁_cont) hL₂_cont)
  have hopen_y : IsOpen {y : Euclid 2 | 1 / 2 < L₁ y ∧ L₂ y < 1 / 4 * L₁ y} :=
    (isOpen_lt continuous_const hL₁_cont).inter
      (isOpen_lt hL₂_cont (continuous_const.mul hL₁_cont))
  obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.isOpen_iff.mp hopen_x xbar
    (by simp [hL₁_xbar, hL₂_xbar]; norm_num)
  obtain ⟨δ₂, hδ₂0, hδ₂⟩ := Metric.isOpen_iff.mp hopen_y ybar
    (by simp [hL₁_ybar, hL₂_ybar]; norm_num)
  refine ⟨1 / 8, by norm_num, min δ₁ δ₂, lt_min hδ₁0 hδ₂0, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨hL₁x, hL₂x⟩ := hδ₁ (Metric.ball_subset_ball (min_le_left _ _) hx)
    have hL₁_pos : 0 < L₁ x := by linarith
    have hsub_eq : x - (1 / 8 : ℝ) • vbar = x + (-1 / 8 : ℝ) • vbar := by
      rw [neg_div, neg_smul, ← sub_eq_add_neg]
    have hL₁_sub : L₁ (x - (1 / 8 : ℝ) • vbar) = L₁ x := by rw [hsub_eq, hL₁_shift]
    have hL₂_sub : L₂ (x - (1 / 8 : ℝ) • vbar) = L₂ x - 1 / 8 := by
      rw [hsub_eq, hL₂_shift]; ring
    rw [hpf (x - (1 / 8 : ℝ) • vbar) (by linarith), hpf x hL₁_pos, hL₁_sub, hL₂_sub]
    refine mul_le_mul_of_nonneg_left
      (mono_Ici_half_of_convexOn_const_Icc hf_cvx hconst ?_ ?_) hL₁_pos.le
    · rw [le_div_iff₀ hL₁_pos]; linarith
    · exact div_le_div_of_nonneg_right (by linarith) hL₁_pos.le
  · obtain ⟨hL₁y, hL₂y⟩ := hδ₂ (Metric.ball_subset_ball (min_le_right _ _) hy)
    have hL₁_pos : 0 < L₁ y := by linarith
    rw [hpf (y + (1 / 8 : ℝ) • vbar) (by rw [hL₁_shift]; linarith), hpf y hL₁_pos,
      hL₁_shift, hL₂_shift]
    refine mul_le_mul_of_nonneg_left
      (antitone_Iic_half_of_convexOn_const_Icc hf_cvx hconst ?_ ?_) hL₁_pos.le
    · exact div_le_div_of_nonneg_right (by linarith) hL₁_pos.le
    · rw [div_le_iff₀ hL₁_pos]; linarith

/-- Every norm $p$ on $\mathbb{R}^2$ is a cylinder-like norm. -/
theorem isCylinderLikeNorm_of_isNormSeminorm_fin_two {p : Seminorm ℝ (Euclid 2)}
    (hp : IsNormSeminorm p) : IsCylinderLikeNorm p :=
  ⟨hp, isCylinderLike_seminorm_fin_two hp⟩

/-! ### Proposition 3.4(iii): Absolute Inner Product with a Vector -/

/-- The seminorm $x \mapsto |\langle v, x \rangle|$ on $\mathbb{R}^N$. -/
def absInnerSeminorm {N : ℕ} (v : Euclid N) : Seminorm ℝ (Euclid N) :=
  (normSeminorm ℝ ℝ).comp (innerSL ℝ v).toLinearMap

theorem absInnerSeminorm_def {N : ℕ} (v : Euclid N) :
    absInnerSeminorm v = (normSeminorm ℝ ℝ).comp (innerSL ℝ v).toLinearMap := by rfl

@[simp, grind =]
theorem absInnerSeminorm_apply {N : ℕ} (v x : Euclid N) :
    absInnerSeminorm v x = |⟪v, x⟫| := by simp [absInnerSeminorm_def]

/-- For any vector $v \in \mathbb{R}^N$, the convex function
$f(x) = |\langle v, x \rangle|$ is cylinder-like. -/
theorem isCylinderLike_abs_inner {N : ℕ} (v : Euclid N) :
    IsCylinderLike (fun x : Euclid N ↦ |⟪v, x⟫|) := by
  have hcvx : ConvexOn ℝ univ (fun x : Euclid N ↦ |⟪v, x⟫|) := by
    simpa [absInnerSeminorm_apply] using convexOn_univ_seminorm (absInnerSeminorm v)
  refine isCylinderLike_of_compl_strictConvexitySet hcvx (fun _ ↦ abs_nonneg _)
    (fun xbar ybar _ heq hcompl ↦ ?_)
  have hhalf := (mem_compl_strictConvexitySet_iff hcvx).mp hcompl (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [inner_add_right, inner_smul_right, inner_smul_right] at hhalf
  have hsq1 : ⟪v, xbar⟫ ^ 2 = ⟪v, ybar⟫ ^ 2 := by rw [← sq_abs, ← sq_abs ⟪v, ybar⟫, heq]
  have hsq2 : ((1 / 2 : ℝ) * ⟪v, xbar⟫ + (1 - 1 / 2 : ℝ) * ⟪v, ybar⟫) ^ 2 = ⟪v, xbar⟫ ^ 2 := by
    have hrhs : (1 / 2 : ℝ) * |⟪v, xbar⟫| + (1 - 1 / 2 : ℝ) * |⟪v, ybar⟫| = |⟪v, xbar⟫| := by
      linarith
    rw [hrhs] at hhalf; rw [← sq_abs, ← sq_abs ⟪v, xbar⟫, hhalf]
  have hsub_zero : ⟪v, xbar - ybar⟫ = 0 := by rw [inner_sub_right]; nlinarith
  refine ⟨1, one_pos, 1, one_pos, fun x _ ↦ ?_, fun y _ ↦ ?_⟩
  · rw [one_smul, inner_sub_right, hsub_zero, sub_zero]
  · rw [one_smul, inner_add_right, hsub_zero, add_zero]

/-! ### Proposition 3.5(i): Pointwise Maximum of Cylinder-Like Convex Functions -/

/-- Swapping $(\bar{x}, \bar{y})$ preserves the cylinder-like local inequality at parameters
$(\epsilon, \delta)$. -/
private lemma cylinderLike_ineq_swap {N : ℕ} {h : Euclid N → ℝ} {xbar ybar : Euclid N} {ε δ : ℝ}
    (hx : ∀ y ∈ Metric.ball ybar δ, h (y - ε • (ybar - xbar)) ≤ h y)
    (hy : ∀ x ∈ Metric.ball xbar δ, h (x + ε • (ybar - xbar)) ≤ h x) :
    (∀ x ∈ Metric.ball xbar δ, h (x - ε • (xbar - ybar)) ≤ h x) ∧
    (∀ y ∈ Metric.ball ybar δ, h (y + ε • (xbar - ybar)) ≤ h y) := by
  have hsub : ybar - xbar = -(xbar - ybar) := (neg_sub xbar ybar).symm
  refine ⟨fun x hx' ↦ ?_, fun y hy' ↦ ?_⟩
  · have h1 : x - ε • (xbar - ybar) = x + ε • (ybar - xbar) := by
      rw [hsub, smul_neg, sub_eq_add_neg]
    rw [h1]; exact hy x hx'
  · have h2 : y + ε • (xbar - ybar) = y - ε • (ybar - xbar) := by
      rw [hsub, smul_neg, sub_neg_eq_add]
    rw [h2]; exact hx y hy'

/-- One-sided monotonicity of the cylinder-like inequality in $\epsilon$ and $\delta$. -/
private lemma cylinderLike_left_ineq_mono {N : ℕ} {f : Euclid N → ℝ}
    (hf : ConvexOn ℝ univ f) {xbar ybar : Euclid N} {ε δ ε' δ' : ℝ}
    (hε'0 : 0 < ε') (hε' : ε' ≤ ε) (hδ' : δ' ≤ δ)
    (hx : ∀ x ∈ Metric.ball xbar δ, f (x - ε • (xbar - ybar)) ≤ f x) :
    ∀ x ∈ Metric.ball xbar δ', f (x - ε' • (xbar - ybar)) ≤ f x := by
  have hε0 : 0 < ε := hε'0.trans_le hε'
  let t : ℝ := ε' / ε
  have ht0 : 0 ≤ t := div_nonneg hε'0.le hε0.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hε0).mpr hε')
  have ht_mul : t * ε = ε' := div_mul_cancel₀ ε' hε0.ne'
  intro x hx'
  have hcomb : (1 - t) • x + t • (x - ε • (xbar - ybar)) = x - ε' • (xbar - ybar) := by
    rw [sub_smul, one_smul, smul_sub, ← smul_assoc, smul_eq_mul, ht_mul]; abel
  have hcvx := hf.2 (x := x) (y := x - ε • (xbar - ybar)) trivial trivial ht1 ht0 (by ring)
  simp only [smul_eq_mul] at hcvx
  rw [hcomb] at hcvx
  have hstep := hx x (Metric.ball_subset_ball hδ' hx')
  nlinarith

/-- If $h = \max(f, g)$ is constant on the segment $[\bar{x}, \bar{y}]$ with
$h(\bar{x}) = h(\bar{y})$ and $f(\bar{y}) < h(\bar{y})$, then $g(\bar{x}) = h(\bar{x})$ and
$g(\bar{y}) = h(\bar{y})$. -/
private lemma max_eq_right_endpoints_of_lt_right {N : ℕ} {f g : Euclid N → ℝ}
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g)
    {xbar ybar : Euclid N} (heq : max (f xbar) (g xbar) = max (f ybar) (g ybar))
    (hcompl : (xbar, ybar) ∈ (strictConvexitySet (fun x ↦ max (f x) (g x)))ᶜ)
    (hfy : f ybar < max (f ybar) (g ybar)) :
    g xbar = max (f xbar) (g xbar) ∧ g ybar = max (f ybar) (g ybar) := by
  let h : Euclid N → ℝ := fun x ↦ max (f x) (g x)
  have hh_cvx : ConvexOn ℝ univ h := hf.sup hg
  have hgy : g ybar = h ybar := by
    rcases max_choice (f ybar) (g ybar) with h1 | h2
    · exact (hfy.ne h1.symm).elim
    · exact h2.symm
  have hseg : Set.EqOn (fun t : ℝ ↦ g (t • xbar + (1 - t) • ybar))
      (fun _ : ℝ ↦ h xbar) (Ioo (0 : ℝ) 1) := fun t ht ↦ by
    have hht : h (t • xbar + (1 - t) • ybar) = h xbar := by
      have h1 := (mem_compl_strictConvexitySet_iff hh_cvx).mp hcompl t ht
      dsimp [h] at h1 ⊢; rw [h1, ← heq]; ring
    have hf_lt : f (t • xbar + (1 - t) • ybar) < h (t • xbar + (1 - t) • ybar) := by
      have hcvx : f (t • xbar + (1 - t) • ybar) ≤ t • f xbar + (1 - t) • f ybar :=
        hf.2 trivial trivial ht.1.le (by linarith [ht.2]) (by ring)
      simp only [smul_eq_mul] at hcvx
      have h1 : t * f xbar ≤ t * h xbar := mul_le_mul_of_nonneg_left (le_max_left _ _) ht.1.le
      have h2 : (1 - t) * f ybar < (1 - t) * h xbar :=
        mul_lt_mul_of_pos_left (hfy.trans_eq heq.symm) (by linarith [ht.2])
      linarith
    rcases max_choice (f (t • xbar + (1 - t) • ybar)) (g (t • xbar + (1 - t) • ybar)) with h1 | h2
    · exact (hf_lt.ne h1.symm).elim
    · exact h2.symm.trans hht
  have hcont_g : Continuous (fun t : ℝ ↦ g (t • xbar + (1 - t) • ybar)) :=
    (continuous_of_convexOn_univ hg).comp ((continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const))
  have hclosure : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
  have hgx_eq : g ((1 : ℝ) • xbar + (1 - 1 : ℝ) • ybar) = h xbar :=
    (hseg.of_subset_closure hcont_g.continuousOn continuousOn_const
      subset_closure Subset.rfl) hclosure
  simp only [one_smul, sub_self, zero_smul, add_zero] at hgx_eq
  exact ⟨hgx_eq, hgy⟩

/-- If $f, g : \mathbb{R}^N \to [0, \infty)$ are cylinder-like convex functions,
$h = \max(f, g)$, $\bar{x} \neq \bar{y}$, $h(\bar{x}) = h(\bar{y})$,
$(\bar{x}, \bar{y}) \in H_h^c$, and $f(\bar{y}) < h(\bar{y})$, then there exist
$\epsilon, \delta > 0$ such that $h(x - \epsilon(\bar{x} - \bar{y})) \le h(x)$ on
$B_\delta(\bar{x})$ and $h(y + \epsilon(\bar{x} - \bar{y})) \le h(y)$ on
$B_\delta(\bar{y})$. -/
private lemma max_cylinderLike_of_lt_right {N : ℕ} {f g : Euclid N → ℝ}
    (hf : IsCylinderLike f) (hg : IsCylinderLike g)
    {xbar ybar : Euclid N} (hne : xbar ≠ ybar)
    (heq : max (f xbar) (g xbar) = max (f ybar) (g ybar))
    (hcompl : (xbar, ybar) ∈ (strictConvexitySet (fun x ↦ max (f x) (g x)))ᶜ)
    (hfy : f ybar < max (f ybar) (g ybar)) :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      (∀ x ∈ Metric.ball xbar δ,
        max (f (x - ε • (xbar - ybar))) (g (x - ε • (xbar - ybar))) ≤ max (f x) (g x)) ∧
      (∀ y ∈ Metric.ball ybar δ,
        max (f (y + ε • (xbar - ybar))) (g (y + ε • (xbar - ybar))) ≤ max (f y) (g y)) := by
  have hf_cont : Continuous f := continuous_of_convexOn_univ hf.convexOn
  have hg_cont : Continuous g := continuous_of_convexOn_univ hg.convexOn
  obtain ⟨hgx, hgy⟩ := max_eq_right_endpoints_of_lt_right hf.convexOn hg.convexOn heq hcompl hfy
  have hg_eq : g xbar = g ybar := hgx.trans (heq.trans hgy.symm)
  obtain ⟨ε₂, hε₂0, δ₂, hδ₂0, hgx_cl, hgy_cl⟩ := hg.exists_eps_delta xbar ybar hne hg_eq
  have hopen_fg : IsOpen {z : Euclid N | f z < g z} := isOpen_lt hf_cont hg_cont
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.isOpen_iff.mp hopen_fg ybar (show f ybar < g ybar by rwa [hgy])
  have hv_pos : 0 < ‖xbar - ybar‖ := norm_sub_pos_iff.mpr hne
  have hEx : ∃ ε₁ > (0 : ℝ), ∃ δ₁ > (0 : ℝ),
      ∀ ε ∈ Ioc (0 : ℝ) (min ε₁ ε₂), ∀ x ∈ Metric.ball xbar (min δ₁ δ₂),
        f (x - ε • (xbar - ybar)) ≤ max (f x) (g x) := by
    rcases lt_or_eq_of_le (le_max_left (f xbar) (g xbar)) with hfx_lt | hfx_eq
    · obtain ⟨ρx, hρx0, hρx⟩ := Metric.isOpen_iff.mp hopen_fg xbar
        (show f xbar < g xbar by rwa [hgx])
      let ε₁ : ℝ := ρx / (2 * ‖xbar - ybar‖)
      have hε₁0 : 0 < ε₁ := div_pos hρx0 (mul_pos two_pos hv_pos)
      refine ⟨ε₁, hε₁0, ρx / 2, half_pos hρx0, fun ε hε x hx ↦ ?_⟩
      have hx_in : x - ε • (xbar - ybar) ∈ Metric.ball xbar ρx := by
        rw [Metric.mem_ball, dist_eq_norm, sub_right_comm]
        have h1 := norm_sub_le (x - xbar) (ε • (xbar - ybar))
        have h2 : ‖x - xbar‖ < ρx / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_left _ _) hx
        have h3 : ‖ε • (xbar - ybar)‖ ≤ ρx / 2 := by
          rw [norm_smul, Real.norm_of_nonneg hε.1.le]
          have hmul := mul_le_mul_of_nonneg_right (hε.2.trans (min_le_left _ _)) hv_pos.le
          have hcancel : ε₁ * ‖xbar - ybar‖ = ρx / 2 := by
            dsimp [ε₁]; rw [div_mul_eq_mul_div, mul_div_mul_right ρx 2 hv_pos.ne']
          linarith
        linarith
      have hg_mono := (cylinderLike_ineq_mono hg.convexOn hε.1
        (hε.2.trans (min_le_right _ _)) (min_le_right _ _) hgx_cl hgy_cl).1 x hx
      exact ((hρx hx_in).le.trans hg_mono).trans (le_max_right _ _)
    · have hxbar_half_lt : f (xbar - (1 / 2 : ℝ) • (xbar - ybar)) < f xbar := by
        have hcomb : xbar - (1 / 2 : ℝ) • (xbar - ybar) =
            (1 / 2 : ℝ) • xbar + (1 / 2 : ℝ) • ybar := by
          calc xbar - (1 / 2 : ℝ) • (xbar - ybar)
              = ((1 : ℝ) - 1 / 2) • xbar + (1 / 2 : ℝ) • ybar := by
                rw [sub_smul, one_smul, smul_sub]; abel
            _ = (1 / 2 : ℝ) • xbar + (1 / 2 : ℝ) • ybar := by norm_num
        rw [hcomb]
        have hcvx : f ((1 / 2 : ℝ) • xbar + (1 / 2 : ℝ) • ybar) ≤
            (1 / 2 : ℝ) • f xbar + (1 / 2 : ℝ) • f ybar :=
          hf.convexOn.2 trivial trivial (by norm_num) (by norm_num) (by norm_num)
        simp only [smul_eq_mul] at hcvx
        linarith [hfy, heq, hfx_eq]
      have hopen_f : IsOpen {z : Euclid N | f (z - (1 / 2 : ℝ) • (xbar - ybar)) < f z} :=
        isOpen_lt (hf_cont.comp (continuous_id.sub continuous_const)) hf_cont
      obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.isOpen_iff.mp hopen_f xbar hxbar_half_lt
      refine ⟨1 / 2, by norm_num, δ₁, hδ₁0, fun ε hε x hx ↦ ?_⟩
      exact (cylinderLike_left_ineq_mono hf.convexOn hε.1 (hε.2.trans (min_le_left _ _))
        (min_le_left _ _) (fun z hz ↦ (hδ₁ hz).le) x hx).trans (le_max_left _ _)
  obtain ⟨ε₁, hε₁0, δ₁, hδ₁0, hfx_bound⟩ := hEx
  let ε_y : ℝ := ρ / (2 * ‖xbar - ybar‖)
  have hε_y0 : 0 < ε_y := div_pos hρ0 (mul_pos two_pos hv_pos)
  let ε : ℝ := min (min ε₁ ε₂) ε_y
  let δ : ℝ := min (min δ₁ δ₂) (ρ / 2)
  have hε0 : 0 < ε := lt_min (lt_min hε₁0 hε₂0) hε_y0
  have hδ0 : 0 < δ := lt_min (lt_min hδ₁0 hδ₂0) (half_pos hρ0)
  have hε_le₂ : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hg_mono := cylinderLike_ineq_mono hg.convexOn hε0 hε_le₂ hδ_le₂ hgx_cl hgy_cl
  refine ⟨ε, hε0, δ, hδ0, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · refine max_le ?_ ((hg_mono.1 x hx).trans (le_max_right _ _))
    exact hfx_bound ε ⟨hε0, min_le_left _ _⟩ x (Metric.ball_subset_ball (min_le_left _ _) hx)
  · have hy_in : y + ε • (xbar - ybar) ∈ Metric.ball ybar ρ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
      have h1 := norm_add_le (y - ybar) (ε • (xbar - ybar))
      have h2 : ‖y - ybar‖ < ρ / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hy
      have h3 : ‖ε • (xbar - ybar)‖ ≤ ρ / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hε0.le]
        have hmul := mul_le_mul_of_nonneg_right (min_le_right (min ε₁ ε₂) ε_y) hv_pos.le
        have hcancel : ε_y * ‖xbar - ybar‖ = ρ / 2 := by
          dsimp [ε_y]; rw [div_mul_eq_mul_div, mul_div_mul_right ρ 2 hv_pos.ne']
        linarith
      linarith
    have hgy_le : g (y + ε • (xbar - ybar)) ≤ max (f y) (g y) :=
      (hg_mono.2 y hy).trans (le_max_right _ _)
    exact max_le ((hρ hy_in).le.trans hgy_le) hgy_le

/-- If $f, g : \mathbb{R}^N \to [0, \infty)$ are cylinder-like convex functions, then so is
$x \mapsto \max(f(x), g(x))$. -/
theorem IsCylinderLike.max {N : ℕ} {f g : Euclid N → ℝ}
    (hf : IsCylinderLike f) (hg : IsCylinderLike g) :
    IsCylinderLike (fun x : Euclid N ↦ Max.max (f x) (g x)) := by
  refine isCylinderLike_of_compl_strictConvexitySet
    (hf.convexOn.sup hg.convexOn) (fun x ↦ le_max_of_le_left (hf.nonneg x))
    (fun xbar ybar hne heq hcompl ↦ ?_)
  rcases lt_or_eq_of_le (le_max_left (f ybar) (g ybar)) with hfy_lt | hfy_eq
  · exact max_cylinderLike_of_lt_right hf hg hne heq hcompl hfy_lt
  · rcases lt_or_eq_of_le (le_max_right (f ybar) (g ybar)) with hgy_lt | hgy_eq
    · obtain ⟨ε, hε, δ, hδ, hx, hy⟩ := max_cylinderLike_of_lt_right hg hf hne
        (by simpa [max_comm] using heq) (by simpa [max_comm] using hcompl)
        (by simpa [max_comm] using hgy_lt)
      exact ⟨ε, hε, δ, hδ, fun x hx' ↦ by simpa [max_comm] using hx x hx',
        fun y hy' ↦ by simpa [max_comm] using hy y hy'⟩
    · rcases lt_or_eq_of_le (le_max_left (f xbar) (g xbar)) with hfx_lt | hfx_eq
      · obtain ⟨ε, hε, δ, hδ, hx, hy⟩ := max_cylinderLike_of_lt_right hf hg hne.symm heq.symm
          (fun h ↦ hcompl (strictConvexitySet_swap h)) hfx_lt
        exact ⟨ε, hε, δ, hδ, cylinderLike_ineq_swap (h := fun z ↦ Max.max (f z) (g z)) hx hy⟩
      · rcases lt_or_eq_of_le (le_max_right (f xbar) (g xbar)) with hgx_lt | hgx_eq
        · have hcompl_swap :
              (ybar, xbar) ∈ (strictConvexitySet (fun x ↦ Max.max (g x) (f x)))ᶜ :=
            fun h ↦ hcompl (strictConvexitySet_swap (by simpa [max_comm] using h))
          obtain ⟨ε, hε, δ, hδ, hx, hy⟩ := max_cylinderLike_of_lt_right hg hf hne.symm
            (by simpa [max_comm] using heq.symm) hcompl_swap (by simpa [max_comm] using hgx_lt)
          have hswap := cylinderLike_ineq_swap (h := fun z ↦ Max.max (g z) (f z)) hx hy
          exact ⟨ε, hε, δ, hδ, fun x hx' ↦ by simpa [max_comm] using hswap.1 x hx',
            fun y hy' ↦ by simpa [max_comm] using hswap.2 y hy'⟩
        · have hf_eq : f xbar = f ybar := hfx_eq.trans (heq.trans hfy_eq.symm)
          have hg_eq : g xbar = g ybar := hgx_eq.trans (heq.trans hgy_eq.symm)
          obtain ⟨ε₁, hε₁0, δ₁, hδ₁0, hfx_cl, hfy_cl⟩ := hf.exists_eps_delta xbar ybar hne hf_eq
          obtain ⟨ε₂, hε₂0, δ₂, hδ₂0, hgx_cl, hgy_cl⟩ := hg.exists_eps_delta xbar ybar hne hg_eq
          let ε : ℝ := min ε₁ ε₂
          let δ : ℝ := min δ₁ δ₂
          have hε0 : 0 < ε := lt_min hε₁0 hε₂0
          have hδ0 : 0 < δ := lt_min hδ₁0 hδ₂0
          have hε_le₁ : ε ≤ ε₁ := min_le_left ε₁ ε₂
          have hδ_le₁ : δ ≤ δ₁ := min_le_left δ₁ δ₂
          have hε_le₂ : ε ≤ ε₂ := min_le_right ε₁ ε₂
          have hδ_le₂ : δ ≤ δ₂ := min_le_right δ₁ δ₂
          have hf_mono := cylinderLike_ineq_mono hf.convexOn hε0 hε_le₁ hδ_le₁ hfx_cl hfy_cl
          have hg_mono := cylinderLike_ineq_mono hg.convexOn hε0 hε_le₂ hδ_le₂ hgx_cl hgy_cl
          refine ⟨ε, hε0, δ, hδ0, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
          · exact max_le ((hf_mono.1 x hx).trans (le_max_left _ _))
              ((hg_mono.1 x hx).trans (le_max_right _ _))
          · exact max_le ((hf_mono.2 y hy).trans (le_max_left _ _))
              ((hg_mono.2 y hy).trans (le_max_right _ _))

/-! ### Proposition 3.5(ii): Composition with Coordinate Projections -/

/-- Projection $p : \mathbb{R}^M \to \mathbb{R}^N$ onto $N$ distinct coordinates of $\mathbb{R}^M$
specified by an injection $\iota : \mathrm{Fin}\;N \hookrightarrow \mathrm{Fin}\;M$. -/
def coordProj {M N : ℕ} (ι : Fin N ↪ Fin M) (x : Euclid M) : Euclid N :=
  WithLp.toLp 2 (fun i : Fin N ↦ x.ofLp (ι i))

theorem coordProj_def {M N : ℕ} (ι : Fin N ↪ Fin M) (x : Euclid M) :
    coordProj ι x = WithLp.toLp 2 (fun i : Fin N ↦ x.ofLp (ι i)) := by rfl

@[simp, grind =]
theorem coordProj_ofLp {M N : ℕ} (ι : Fin N ↪ Fin M) (x : Euclid M) (i : Fin N) :
    (coordProj ι x).ofLp i = x.ofLp (ι i) := by rfl

@[simp]
theorem coordProj_zero {M N : ℕ} (ι : Fin N ↪ Fin M) :
    coordProj ι (0 : Euclid M) = 0 := by rfl

@[simp]
theorem coordProj_add {M N : ℕ} (ι : Fin N ↪ Fin M) (x y : Euclid M) :
    coordProj ι (x + y) = coordProj ι x + coordProj ι y := by rfl

@[simp]
theorem coordProj_sub {M N : ℕ} (ι : Fin N ↪ Fin M) (x y : Euclid M) :
    coordProj ι (x - y) = coordProj ι x - coordProj ι y := by rfl

@[simp]
theorem coordProj_smul {M N : ℕ} (ι : Fin N ↪ Fin M) (c : ℝ) (x : Euclid M) :
    coordProj ι (c • x) = c • coordProj ι x := by rfl

/-- The coordinate projection $p : \mathbb{R}^M \to \mathbb{R}^N$ as a linear map. -/
def coordProjLinearMap {M N : ℕ} (ι : Fin N ↪ Fin M) : Euclid M →ₗ[ℝ] Euclid N where
  toFun := coordProj ι
  map_add' := coordProj_add ι
  map_smul' := coordProj_smul ι

theorem coordProjLinearMap_def {M N : ℕ} (ι : Fin N ↪ Fin M) :
    (coordProjLinearMap ι : Euclid M → Euclid N) = coordProj ι := by rfl

@[simp, grind =]
theorem coordProjLinearMap_apply {M N : ℕ} (ι : Fin N ↪ Fin M) (x : Euclid M) :
    coordProjLinearMap ι x = coordProj ι x := by rfl

/-- Coordinate projection onto $N$ distinct coordinates is norm non-expanding. -/
theorem norm_coordProj_le {M N : ℕ} (ι : Fin N ↪ Fin M) (x : Euclid M) :
    ‖coordProj ι x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hmap : ∑ i : Fin N, ‖(coordProj ι x).ofLp i‖ ^ 2 =
      ∑ j ∈ Finset.univ.map ι, ‖x.ofLp j‖ ^ 2 := by rw [Finset.sum_map]; rfl
  rw [hmap]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)

/-- Coordinate projection onto $N$ distinct coordinates is distance non-expanding. -/
theorem dist_coordProj_le {M N : ℕ} (ι : Fin N ↪ Fin M) (x y : Euclid M) :
    dist (coordProj ι x) (coordProj ι y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← coordProj_sub]; exact norm_coordProj_le ι (x - y)

/-- If $g : \mathbb{R}^N \to [0, \infty)$ is a cylinder-like convex function and
$p : \mathbb{R}^M \to \mathbb{R}^N$ is projection onto any $N$ distinct coordinates of
$\mathbb{R}^M$, then $g \circ p$ is a cylinder-like convex function on $\mathbb{R}^M$. -/
theorem IsCylinderLike.comp_coordProj {M N : ℕ} {g : Euclid N → ℝ}
    (hg : IsCylinderLike g) (ι : Fin N ↪ Fin M) :
    IsCylinderLike (fun x : Euclid M ↦ g (coordProj ι x)) where
  convexOn := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simpa [coordProj_add, coordProj_smul] using
      hg.convexOn.2 (x := coordProj ι x) (y := coordProj ι y) trivial trivial ha hb hab⟩
  nonneg x := hg.nonneg (coordProj ι x)
  exists_eps_delta xbar ybar _ heq := by
    by_cases hne_p : coordProj ι xbar = coordProj ι ybar
    · have hsub_zero : coordProj ι (xbar - ybar) = 0 := by rw [coordProj_sub, hne_p, sub_self]
      refine ⟨1, one_pos, 1, one_pos, fun x _ ↦ ?_, fun y _ ↦ ?_⟩
      · rw [coordProj_sub, coordProj_smul, hsub_zero, smul_zero, sub_zero]
      · rw [coordProj_add, coordProj_smul, hsub_zero, smul_zero, add_zero]
    · obtain ⟨ε, hε0, δ, hδ0, hx, hy⟩ :=
        hg.exists_eps_delta (coordProj ι xbar) (coordProj ι ybar) hne_p heq
      refine ⟨ε, hε0, δ, hδ0, fun x hx' ↦ ?_, fun y hy' ↦ ?_⟩
      · have hxp : coordProj ι x ∈ Metric.ball (coordProj ι xbar) δ :=
          Metric.mem_ball.mpr ((dist_coordProj_le ι x xbar).trans_lt (Metric.mem_ball.mp hx'))
        simpa [coordProj_sub, coordProj_smul] using hx (coordProj ι x) hxp
      · have hyp : coordProj ι y ∈ Metric.ball (coordProj ι ybar) δ :=
          Metric.mem_ball.mpr ((dist_coordProj_le ι y ybar).trans_lt (Metric.mem_ball.mp hy'))
        simpa [coordProj_add, coordProj_smul] using hy (coordProj ι y) hyp

/-! ### Example 3.6: The Cylinder Norm on $\mathbb{R}^3$ -/

/-- The standard unit vector $e_2 = (0, 0, 1) \in \mathbb{R}^3$. -/
def basisZ3 : Euclid 3 :=
  EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

theorem basisZ3_def : basisZ3 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by rfl

@[simp, grind =]
theorem inner_basisZ3 (x : Euclid 3) : ⟪basisZ3, x⟫ = x.ofLp 2 := by
  simp [basisZ3_def, EuclideanSpace.inner_single_left]

@[simp, grind =]
theorem norm_coordProj_castSuccEmb_fin_three (x : Euclid 3) :
    ‖coordProj Fin.castSuccEmb x‖ = Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- The cylinder norm on $\mathbb{R}^3$ defined by
$\|(x_0, x_1, x_2)\| = \max\{\sqrt{x_0^2 + x_1^2}, |x_2|\}$. -/
def cylinderNormR3 (x : Euclid 3) : ℝ :=
  max (Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) |x.ofLp 2|

theorem cylinderNormR3_def :
    cylinderNormR3 =
      fun x : Euclid 3 ↦ max (Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) |x.ofLp 2| := by rfl

@[simp, grind =]
theorem cylinderNormR3_apply (x : Euclid 3) :
    cylinderNormR3 x = max (Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) |x.ofLp 2| := by rfl

/-- The cylinder norm on $\mathbb{R}^3$ bundled as a `Seminorm ℝ (Euclid 3)`. -/
def cylinderSeminormR3 : Seminorm ℝ (Euclid 3) :=
  (normSeminorm ℝ (Euclid 2)).comp (coordProjLinearMap Fin.castSuccEmb) ⊔
    absInnerSeminorm basisZ3

theorem cylinderSeminormR3_def :
    cylinderSeminormR3 =
      (normSeminorm ℝ (Euclid 2)).comp (coordProjLinearMap Fin.castSuccEmb) ⊔
        absInnerSeminorm basisZ3 := by rfl

@[simp, grind =]
theorem cylinderSeminormR3_apply (x : Euclid 3) :
    cylinderSeminormR3 x = cylinderNormR3 x := by
  simp [cylinderSeminormR3_def, Seminorm.sup_apply]

/-- The cylinder norm $\|(x, y, z)\| = \max\{\sqrt{x^2 + y^2}, |z|\}$ on $\mathbb{R}^3$ is
cylinder-like. -/
theorem isCylinderLike_cylinderNormR3 : IsCylinderLike cylinderNormR3 := by
  have heq : cylinderNormR3 = fun x : Euclid 3 ↦
      max (normSeminorm ℝ (Euclid 2) (coordProj Fin.castSuccEmb x)) |⟪basisZ3, x⟫| := by
    ext x; simp
  rw [heq]
  exact ((isCylinderLike_seminorm_fin_two
    isStrictlyConvexNorm_normSeminorm.isNorm).comp_coordProj Fin.castSuccEmb).max
    (isCylinderLike_abs_inner basisZ3)

/-- The cylinder seminorm on $\mathbb{R}^3$ is a norm ($p(x) = 0 \implies x = 0$). -/
theorem isNormSeminorm_cylinderSeminormR3 : IsNormSeminorm cylinderSeminormR3 := by
  rw [isNormSeminorm_iff]; intro x hx
  rw [cylinderSeminormR3_apply, cylinderNormR3_apply] at hx
  have hxy_le : Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ≤ 0 := (le_max_left _ _).trans hx.le
  have hz_le : |x.ofLp 2| ≤ 0 := (le_max_right _ _).trans hx.le
  have hxy_sq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 0 :=
    (Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp
      (le_antisymm hxy_le (Real.sqrt_nonneg _))
  have hx0 : x.ofLp 0 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  have hx1 : x.ofLp 1 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  have hx2 : x.ofLp 2 = 0 := abs_eq_zero.mp (le_antisymm hz_le (abs_nonneg _))
  ext i; fin_cases i <;> assumption

/-- The cylinder norm on $\mathbb{R}^3$ is a cylinder-like norm. -/
theorem isCylinderLikeNorm_cylinderSeminormR3 : IsCylinderLikeNorm cylinderSeminormR3 := by
  refine ⟨isNormSeminorm_cylinderSeminormR3, ?_⟩
  have heq : (fun x : Euclid 3 ↦ cylinderSeminormR3 x) = cylinderNormR3 := by
    ext x; exact cylinderSeminormR3_apply x
  rw [heq]; exact isCylinderLike_cylinderNormR3

/-! ### Example 3.7: Crystalline Norms on $\mathbb{R}^N$ -/

/-- Given a finite set of vectors $V \subseteq \mathbb{R}^N$, the associated crystalline
seminorm is $$\|x\|_V := \sup_{v \in V} |\langle v, x \rangle|.$$ -/
def crystallineSeminorm {N : ℕ} (V : Finset (Euclid N)) : Seminorm ℝ (Euclid N) :=
  V.sup absInnerSeminorm

theorem crystallineSeminorm_def {N : ℕ} (V : Finset (Euclid N)) :
    crystallineSeminorm V = V.sup absInnerSeminorm := by rfl

@[simp, grind =]
theorem crystallineSeminorm_empty {N : ℕ} :
    crystallineSeminorm (∅ : Finset (Euclid N)) = 0 := by
  rw [crystallineSeminorm_def, Finset.sup_empty, Seminorm.bot_eq_zero]

@[simp, grind =]
theorem crystallineSeminorm_singleton {N : ℕ} (v : Euclid N) :
    crystallineSeminorm ({v} : Finset (Euclid N)) = absInnerSeminorm v := by
  simp [crystallineSeminorm_def]

@[simp, grind =]
theorem crystallineSeminorm_insert {N : ℕ} [DecidableEq (Euclid N)]
    (v : Euclid N) (V : Finset (Euclid N)) :
    crystallineSeminorm (insert v V) = absInnerSeminorm v ⊔ crystallineSeminorm V := by
  simp [crystallineSeminorm_def]

/-- Pointwise evaluation of the crystalline seminorm as a finite maximum
$\max_{v \in V} |\langle v, x \rangle|$ for nonempty $V$. -/
theorem crystallineSeminorm_apply_eq_sup' {N : ℕ} {V : Finset (Euclid N)}
    (hV : V.Nonempty) (x : Euclid N) :
    crystallineSeminorm V x = V.sup' hV (fun v ↦ |⟪v, x⟫|) := by
  classical
  induction hV using Finset.Nonempty.cons_induction with
  | singleton v => simp
  | cons v s hvs hs ih =>
    rw [Finset.sup'_cons hs, Finset.cons_eq_insert, crystallineSeminorm_insert,
      Seminorm.sup_apply, absInnerSeminorm_apply, ih]

/-- For every $v \in V$, $|\langle v, x \rangle| \le \|x\|_V$. -/
theorem abs_inner_le_crystallineSeminorm {N : ℕ} {V : Finset (Euclid N)}
    {v : Euclid N} (hv : v ∈ V) (x : Euclid N) :
    |⟪v, x⟫| ≤ crystallineSeminorm V x := by
  have hle : absInnerSeminorm v ≤ crystallineSeminorm V :=
    Finset.le_sup (f := absInnerSeminorm) hv
  simpa using hle x

/-- For any finite set of vectors $V \subseteq \mathbb{R}^N$, the crystalline seminorm
$x \mapsto \|x\|_V$ is cylinder-like. -/
theorem isCylinderLike_crystallineSeminorm {N : ℕ} (V : Finset (Euclid N)) :
    IsCylinderLike (fun x : Euclid N ↦ crystallineSeminorm V x) := by
  classical
  rcases V.eq_empty_or_nonempty with rfl | hV
  · refine ⟨(convexOn_univ_seminorm 0), fun _ ↦ by simp, fun _ _ _ _ ↦ ?_⟩
    exact ⟨1, one_pos, 1, one_pos, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  · induction hV using Finset.Nonempty.cons_induction with
    | singleton v => simpa using isCylinderLike_abs_inner v
    | cons v s _ _ ih =>
      have heq : (fun x : Euclid N ↦ crystallineSeminorm (Finset.cons v s ‹_›) x) =
          fun x : Euclid N ↦ max |⟪v, x⟫| (crystallineSeminorm s x) := by
        ext x; simp [crystallineSeminorm_def, Seminorm.sup_apply]
      rw [heq]; exact (isCylinderLike_abs_inner v).max ih

/-- When $\mathrm{span}_{\mathbb{R}}(V) = \mathbb{R}^N$, the crystalline seminorm $\|x\|_V$ is a
norm on $\mathbb{R}^N$. -/
theorem isNormSeminorm_crystallineSeminorm {N : ℕ} {V : Finset (Euclid N)}
    (hspan : Submodule.span ℝ (V : Set (Euclid N)) = ⊤) :
    IsNormSeminorm (crystallineSeminorm V) := by
  rw [isNormSeminorm_iff]; intro x hx
  have hker : (V : Set (Euclid N)) ⊆ LinearMap.ker (innerSL ℝ x).toLinearMap := fun v hv ↦ by
    have hle := (abs_inner_le_crystallineSeminorm hv x).trans_eq hx
    change ⟪x, v⟫ = 0
    rw [real_inner_comm]
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  have htop : (⊤ : Submodule ℝ (Euclid N)) ≤ LinearMap.ker (innerSL ℝ x).toLinearMap :=
    hspan ▸ Submodule.span_le.mpr hker
  exact inner_self_eq_zero.mp (htop Submodule.mem_top)

/-- Given a finite set of vectors $V \subseteq \mathbb{R}^N$ with
$\mathrm{span}_{\mathbb{R}}(V) = \mathbb{R}^N$, the crystalline norm
$\|x\|_V = \max_{v \in V} |\langle x, v \rangle|$ is a cylinder-like norm on $\mathbb{R}^N$. -/
theorem isCylinderLikeNorm_crystallineSeminorm {N : ℕ} {V : Finset (Euclid N)}
    (hspan : Submodule.span ℝ (V : Set (Euclid N)) = ⊤) :
    IsCylinderLikeNorm (crystallineSeminorm V) :=
  ⟨isNormSeminorm_crystallineSeminorm hspan, isCylinderLike_crystallineSeminorm V⟩

/-! ### Example 3.8: The Double Cone Norm on $\mathbb{R}^3$ is Not Cylinder-Like -/

/-- The double cone norm on $\mathbb{R}^3$ defined by
$\|(x_0, x_1, x_2)\| = \sqrt{x_0^2 + x_1^2} + |x_2|$. -/
def doubleConeNormR3 (x : Euclid 3) : ℝ :=
  Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) + |x.ofLp 2|

theorem doubleConeNormR3_def :
    doubleConeNormR3 =
      fun x : Euclid 3 ↦ Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) + |x.ofLp 2| := by rfl

@[simp, grind =]
theorem doubleConeNormR3_apply (x : Euclid 3) :
    doubleConeNormR3 x = Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) + |x.ofLp 2| := by rfl

/-- The double cone norm on $\mathbb{R}^3$ bundled as a `Seminorm ℝ (Euclid 3)`. -/
def doubleConeSeminormR3 : Seminorm ℝ (Euclid 3) :=
  (normSeminorm ℝ (Euclid 2)).comp (coordProjLinearMap Fin.castSuccEmb) +
    absInnerSeminorm basisZ3

theorem doubleConeSeminormR3_def :
    doubleConeSeminormR3 =
      (normSeminorm ℝ (Euclid 2)).comp (coordProjLinearMap Fin.castSuccEmb) +
        absInnerSeminorm basisZ3 := by rfl

@[simp, grind =]
theorem doubleConeSeminormR3_apply (x : Euclid 3) :
    doubleConeSeminormR3 x = doubleConeNormR3 x := by simp [doubleConeSeminormR3_def]

/-- The double cone seminorm on $\mathbb{R}^3$ is a norm ($p(x) = 0 \implies x = 0$). -/
theorem isNormSeminorm_doubleConeSeminormR3 : IsNormSeminorm doubleConeSeminormR3 := by
  rw [isNormSeminorm_iff]; intro x hx
  rw [doubleConeSeminormR3_apply, doubleConeNormR3_apply] at hx
  have hsqrt_nn : 0 ≤ Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := Real.sqrt_nonneg _
  have habs_nn : 0 ≤ |x.ofLp 2| := abs_nonneg _
  have hxy_sq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 0 :=
    (Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp (by linarith)
  have hx0 : x.ofLp 0 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  have hx1 : x.ofLp 1 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  have hx2 : x.ofLp 2 = 0 := abs_eq_zero.mp (by linarith)
  ext i; fin_cases i <;> assumption

/-- The double cone norm on $\mathbb{R}^3$ is convex on $\mathbb{R}^3$. -/
theorem convexOn_doubleConeNormR3 : ConvexOn ℝ univ doubleConeNormR3 := by
  have heq : (fun x : Euclid 3 ↦ doubleConeSeminormR3 x) = doubleConeNormR3 := by
    ext x; exact doubleConeSeminormR3_apply x
  rw [← heq]; exact convexOn_univ_seminorm doubleConeSeminormR3

/-- The double cone norm $\|(x, y, z)\| = \sqrt{x^2 + y^2} + |z|$ on $\mathbb{R}^3$ is not
cylinder-like, witnessed by $\bar{x} = (2/3, 0, 1/3)$ and $\bar{y} = (1/3, 0, 2/3)$. -/
theorem not_isCylinderLike_doubleConeNormR3 : ¬ IsCylinderLike doubleConeNormR3 := by
  intro hcl
  let xbar : Euclid 3 := WithLp.toLp 2 ![2 / 3, 0, 1 / 3]
  let ybar : Euclid 3 := WithLp.toLp 2 ![1 / 3, 0, 2 / 3]
  have hne : xbar ≠ ybar := fun h ↦ by
    have h0 : xbar.ofLp 0 = ybar.ofLp 0 := congrArg (fun z : Euclid 3 ↦ z.ofLp 0) h
    dsimp [xbar, ybar] at h0; norm_num at h0
  have hxbar_val : doubleConeNormR3 xbar = 1 := by
    dsimp [doubleConeNormR3, xbar]
    have hsq : (2 / 3 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = (2 / 3 : ℝ) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by norm_num), abs_of_pos (by norm_num)]; norm_num
  have hybar_val : doubleConeNormR3 ybar = 1 := by
    dsimp [doubleConeNormR3, ybar]
    have hsq : (1 / 3 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = (1 / 3 : ℝ) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by norm_num), abs_of_pos (by norm_num)]; norm_num
  obtain ⟨ε, hε0, δ, hδ0, hx, _⟩ :=
    hcl.exists_eps_delta xbar ybar hne (hxbar_val.trans hybar_val.symm)
  let η : ℝ := δ / 2
  have hη0 : 0 < η := half_pos hδ0
  let x : Euclid 3 := WithLp.toLp 2 ![2 / 3, η, 1 / 3]
  have hx_mem : x ∈ Metric.ball xbar δ := by
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    dsimp [x, xbar]
    have hsum : |(2 / 3 : ℝ) - 2 / 3| ^ 2 + |η - 0| ^ 2 + |(1 / 3 : ℝ) - 1 / 3| ^ 2 = η ^ 2 := by
      rw [sq_abs, sq_abs, sq_abs]; ring
    rw [hsum, Real.sqrt_sq hη0.le]; dsimp [η]; linarith
  have hineq := hx x hx_mem
  have hx_val : doubleConeNormR3 x = Real.sqrt ((2 / 3 : ℝ) ^ 2 + η ^ 2) + 1 / 3 := by
    dsimp [doubleConeNormR3, x]; rw [abs_of_pos (by norm_num)]
  have hx_shift_val : doubleConeNormR3 (x - ε • (xbar - ybar)) =
      Real.sqrt ((2 / 3 - ε / 3) ^ 2 + η ^ 2) + (1 / 3 + ε / 3) := by
    dsimp [doubleConeNormR3, x, xbar, ybar]
    have h0 : (2 / 3 : ℝ) - ε * (2 / 3 - 1 / 3) = 2 / 3 - ε / 3 := by ring
    have h1 : η - ε * (0 - 0) = η := by ring
    have h2 : (1 / 3 : ℝ) - ε * (1 / 3 - 2 / 3) = 1 / 3 + ε / 3 := by ring
    rw [h0, h1, h2, abs_of_pos (by linarith)]
  rw [hx_val, hx_shift_val] at hineq
  let A : ℝ := Real.sqrt ((2 / 3 - ε / 3) ^ 2 + η ^ 2)
  let B : ℝ := Real.sqrt ((2 / 3 : ℝ) ^ 2 + η ^ 2)
  change A + (1 / 3 + ε / 3) ≤ B + 1 / 3 at hineq
  have hle : A + ε / 3 ≤ B := by linarith
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hA_sq : A ^ 2 = (2 / 3 - ε / 3) ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
  have hB_sq : B ^ 2 = (2 / 3 : ℝ) ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
  have hA_gt : 2 / 3 - ε / 3 < A := by by_contra hge; nlinarith [sq_pos_of_pos hη0]
  nlinarith

/-- The double cone seminorm on $\mathbb{R}^3$ is not a cylinder-like norm. -/
theorem not_isCylinderLikeNorm_doubleConeSeminormR3 :
    ¬ IsCylinderLikeNorm doubleConeSeminormR3 := by
  intro h
  apply not_isCylinderLike_doubleConeNormR3
  have heq : (fun x : Euclid 3 ↦ doubleConeSeminormR3 x) = doubleConeNormR3 := by
    ext x; exact doubleConeSeminormR3_apply x
  rw [← heq]; exact h.isCylinderLike

end Papers.arxiv_2410_22576
