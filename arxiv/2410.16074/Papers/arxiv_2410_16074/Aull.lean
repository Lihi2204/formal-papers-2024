module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zsolt Páles and Amr Zakaria, "On the equality of generalized Bajraktarević means under first-order
differentiability assumptions", arXiv:2410.16074 (v1), https://arxiv.org/abs/2410.16074v1. Original
paper copyright (c) 2024 Zsolt Páles and Amr Zakaria, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Calculus.SymmetricDeriv.Basic
public import PaperLib.Analysis.Real.OpenInterval

import PaperLib.Analysis.Calculus.SymmetricDeriv.Convexity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Aull's Quasi-Mean Value Theorem and Symmetric Integral Limits

Symmetric-derivative analysis and symmetric integral limit identities underlying the affine-weight
step in Zsolt Páles and Amr Zakaria, *On the equality of generalized Bajraktarević means under
first-order differentiability assumptions* (`arXiv:2410.16074v1`).

## Main declarations

* `Papers.arxiv_2410_16074.hasSchwarzDerivAt_of_hasDerivAt_of_hasSymmDerivAt`,
  `Papers.arxiv_2410_16074.aull_quasi_mean_value`,
  `Papers.arxiv_2410_16074.asymmetricTent`,
  `Papers.arxiv_2410_16074.asymmetricTent_quasi_rolle_witness`:
  primitive–Schwarz bridge, Aull's quasi-mean value theorem, and its quasi-Rolle sharpness witness.
* `Papers.arxiv_2410_16074.eqOn_const_Icc_of_continuousOn_hasSymmDerivAt_zero`,
  `Papers.arxiv_2410_16074.exists_const_of_continuousOn_hasSymmDerivAt_zero`,
  `Papers.arxiv_2410_16074.exists_affine_of_contDiffOn_one_hasSymmDerivAt_deriv_zero`:
  constant and affine rigidity under vanishing symmetric derivatives on open intervals.
* `Papers.arxiv_2410_16074.tendsto_integral_inv_sq_div_two`,
  `Papers.arxiv_2410_16074.hasDerivAt_symmIntegralAvg_zero`,
  `Papers.arxiv_2410_16074.tendsto_symm_integral_term1`,
  `Papers.arxiv_2410_16074.tendsto_symm_integral_term2`,
  `Papers.arxiv_2410_16074.tendsto_symm_integral_term3`:
  symmetric integral average derivative at `0` and the three vanishing limits for `1 / r ^ 2`.

## Source correspondence

* `main.tex` (`arXiv:2410.16074v1`):
  * C. E. Aull, *The first symmetric derivative*, Amer. Math. Monthly **74** (1967), 708–711
    (cited in `\label{P3rd}`): `hasSchwarzDerivAt_of_hasDerivAt_of_hasSymmDerivAt`,
    `aull_quasi_mean_value`, `asymmetricTent`, `asymmetricTent_quasi_rolle_witness`,
    `eqOn_const_Icc_of_continuousOn_hasSymmDerivAt_zero`,
    `exists_const_of_continuousOn_hasSymmDerivAt_zero`,
    `exists_affine_of_contDiffOn_one_hasSymmDerivAt_deriv_zero`.
  * `\label{Euv}` and the three symmetric integral limits in `\label{P3rd}`:
    `tendsto_integral_inv_sq_div_two`, `hasDerivAt_symmIntegralAvg_zero`,
    `tendsto_symm_integral_term1`, `tendsto_symm_integral_term2`, `tendsto_symm_integral_term3`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2410_16074

private lemma hasDerivAt_shift_add {f : ℝ → ℝ} {v x t : ℝ} (hf : HasDerivAt f v (x + t)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s)) v t := by
  simpa [Function.comp_def] using hf.scomp t ((hasDerivAt_id t).const_add x)

private lemma hasDerivAt_shift_sub {f : ℝ → ℝ} {v x t : ℝ} (hf : HasDerivAt f v (x - t)) :
    HasDerivAt (fun s : ℝ ↦ f (x - s)) (-v) t := by
  simpa [Function.comp_def] using hf.scomp t ((hasDerivAt_const t x).sub (hasDerivAt_id t))

private lemma hasDerivAt_shift_add_zero {f : ℝ → ℝ} {v x : ℝ} (hf : HasDerivAt f v x) :
    HasDerivAt (fun s : ℝ ↦ f (x + s)) v 0 := hasDerivAt_shift_add (by rwa [add_zero])

private lemma hasDerivAt_shift_sub_zero {f : ℝ → ℝ} {v x : ℝ} (hf : HasDerivAt f v x) :
    HasDerivAt (fun s : ℝ ↦ f (x - s)) (-v) 0 := hasDerivAt_shift_sub (by rwa [sub_zero])

private lemma contDiffOn_one_openInterval {J : Set ℝ} {r : ℝ → ℝ} (hJ : Real.IsOpenInterval J)
    (hr : ContDiffOn ℝ 1 r J) : (∀ w ∈ J, HasDerivAt r (deriv r w) w) ∧ ContinuousOn (deriv r) J :=
  ⟨fun _ hw ↦ ((hr.contDiffAt (hJ.isOpen.mem_nhds hw)).differentiableAt one_ne_zero).hasDerivAt,
    contDiffOn_zero.mp (((contDiffOn_succ_iff_deriv_of_isOpen hJ.isOpen).mp
      ((show (1 : ℕ∞ω) = 0 + 1 from rfl) ▸ hr)).2.2)⟩

/-! ### 1. Primitive–Schwarz Bridge and Aull's Quasi-Mean Value Theorem -/

/-- **Primitive–Schwarz Bridge**: if `F : ℝ → ℝ` has classical first derivative `g y` at every
point `y ∈ (a, b)` and `g` has symmetric derivative `v` at `x ∈ (a, b)`, then `F` has Schwarz
second derivative `v` at `x`. -/
theorem hasSchwarzDerivAt_of_hasDerivAt_of_hasSymmDerivAt {F g : ℝ → ℝ} {a b v x : ℝ}
    (hF : ∀ y ∈ Set.Ioo a b, HasDerivAt F (g y) y) (hg : HasSymmDerivAt g v x)
    (hx : x ∈ Set.Ioo a b) : HasSchwarzDerivAt F v x := by
  rw [hasSchwarzDerivAt_iff_tendsto_nhdsGT, (nhdsGT_basis 0).tendsto_left_iff]
  intro U hU
  obtain ⟨δ₁, hδ₁, hU₁⟩ :=
    (nhdsGT_basis 0).tendsto_left_iff.mp (hasSymmDerivAt_iff_tendsto_nhdsGT.mp hg) U hU
  refine ⟨min δ₁ (min (x - a) (b - x)),
    lt_min hδ₁ (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)), fun h hh ↦ ?_⟩
  have hh0 : 0 < h := hh.1
  have hhδ₁ : h < δ₁ := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hhxa : h < x - a := lt_of_lt_of_le hh.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hhbx : h < b - x := lt_of_lt_of_le hh.2 ((min_le_right _ _).trans (min_le_right _ _))
  let N : ℝ → ℝ := fun t ↦ F (x + t) + F (x - t) - 2 * F x
  let N' : ℝ → ℝ := fun t ↦ g (x + t) - g (x - t)
  have hN_deriv : ∀ t ∈ Set.Icc 0 h, HasDerivAt N (N' t) t := fun t ht ↦ by
    have hd1 := hasDerivAt_shift_add (hF (x + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hd2 := hasDerivAt_shift_sub (hF (x - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    exact ((hd1.add hd2).sub_const (2 * F x)).congr_deriv (by dsimp [N']; ring)
  have hD_deriv : ∀ t ∈ Set.Ioo 0 h, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := fun t _ ↦ by
    simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 t
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope N N' hh0
    (fun t ht ↦ (hN_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hN_deriv t (Ioo_subset_Icc_self ht)) (fun s : ℝ ↦ s ^ 2) (fun s : ℝ ↦ 2 * s)
    (continuousOn_id.pow 2) hD_deriv
  have hN0 : N 0 = 0 := by dsimp [N]; rw [add_zero, sub_zero]; ring
  have hquot_eq : schwarzDiffQuot F x h = symmDiffQuot g x c := by
    rw [schwarzDiffQuot_apply, symmDiffQuot_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hr' : h ^ 2 * (g (x + c) - g (x - c)) = (F (x + h) + F (x - h) - 2 * F x) * (2 * c) := by
      simpa [N, N', hN0] using hratio
    field_simp [hh0.ne', hc.1.ne']; linarith [hr']
  exact hquot_eq ▸ hU₁ ⟨hc.1, hc.2.trans hhδ₁⟩

private lemma exists_le_symmDeriv_Ioo {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b)) (hd : ∀ x ∈ Set.Ioo a b, SymmDifferentiableAt g x) :
    ∃ x₂ ∈ Set.Ioo a b, (g b - g a) / (b - a) ≤ symmDeriv g x₂ := by
  by_contra! hlt
  set m : ℝ := (g b - g a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  let g₀ : ℝ → ℝ := fun t ↦ g (max a (min b t))
  have hg₀_cont : Continuous g₀ :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun _ ↦ ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  let F : ℝ → ℝ := fun x ↦ ∫ t in a..x, g₀ t
  have hF_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt F (g x) x := fun x hx ↦ by
    have heq : g₀ x = g x := by dsimp [g₀]; rw [min_eq_right hx.2, max_eq_right hx.1]
    exact heq ▸ (hg₀_cont.integral_hasStrictDerivAt a x).hasDerivAt
  let Φ : ℝ → ℝ := fun x ↦ m / 2 * x ^ 2 - F x
  have hΦ_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt Φ (m * x - g x) x := fun x hx ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 x
    exact ((hp.const_mul (m / 2)).congr_deriv (by ring)).sub (hF_deriv x hx)
  have hΦ_cont : ContinuousOn Φ (Set.Icc a b) :=
    fun x hx ↦ (hΦ_deriv x hx).continuousAt.continuousWithinAt
  have hΦ_schwarz : ∀ x ∈ Set.Ioo a b, HasSchwarzDerivAt Φ (m - symmDeriv g x) x := fun x hx ↦ by
    have hm_eq : m / 2 * 2 = m := by ring
    have hsq : HasSchwarzDerivAt (fun t : ℝ ↦ t ^ 2) 2 x :=
      HasSchwarzDerivAt.of_hasDerivAt_deriv (f' := fun y : ℝ ↦ 2 * y)
        (Filter.Eventually.of_forall fun y ↦ by simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 y)
        (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ))
    have hq : HasSchwarzDerivAt (fun t : ℝ ↦ m / 2 * t ^ 2) m x := by
      simpa only [smul_eq_mul, hm_eq] using hsq.const_smul (m / 2)
    exact hq.sub (hasSchwarzDerivAt_of_hasDerivAt_of_hasSymmDerivAt
      (fun y hy ↦ hF_deriv y (Ioo_subset_Icc_self hy)) (hd x hx).hasSymmDerivAt hx)
  have hΦ_conv : ConvexOn ℝ (Set.Icc a b) Φ :=
    PaperLib.convexOn_Icc_of_hasSchwarzDerivAt_nonneg hΦ_cont hΦ_schwarz
      fun x hx ↦ (sub_pos.mpr (hlt x hx)).le
  have hsec : ∀ v ∈ Set.Icc a b, a < v → ∀ y ∈ Set.Ioo a v,
      (Φ y - Φ a) / (y - a) ≤ (Φ v - Φ a) / (v - a) ∧
        (Φ v - Φ a) / (v - a) ≤ (Φ v - Φ y) / (v - y) := fun v hv hav y hy ↦ by
    have hadj := (div_le_div_iff₀ (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)).mp
      (hΦ_conv.slope_mono_adjacent (left_mem_Icc.mpr hab.le) hv hy.1 hy.2)
    exact ⟨(div_le_div_iff₀ (sub_pos.mpr hy.1) (sub_pos.mpr hav)).mpr (by nlinarith),
      (div_le_div_iff₀ (sub_pos.mpr hav) (sub_pos.mpr hy.2)).mpr (by nlinarith)⟩
  have hlim_a : ∀ v ∈ Set.Icc a b, a < v → m * a - g a ≤ (Φ v - Φ a) / (v - a) :=
    fun v hv hav ↦ by
      have hs := (hasDerivAt_iff_tendsto_slope.mp (hΦ_deriv a (left_mem_Icc.mpr hab.le))).mono_left
        (nhdsWithin_mono a fun y (hy : y ∈ Set.Ioi a) ↦ Set.mem_compl_singleton_iff.mpr hy.ne')
      refine le_of_tendsto (hs.congr fun y ↦ by rw [slope_def_field]) ?_
      filter_upwards [Ioo_mem_nhdsGT hav] with y hy using (hsec v hv hav y hy).1
  have hb_mem : b ∈ Set.Icc a b := right_mem_Icc.mpr hab.le
  have hlim_b : (Φ b - Φ a) / (b - a) ≤ m * b - g b := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp (hΦ_deriv b hb_mem)).mono_left
      (nhdsWithin_mono b fun y (hy : y ∈ Set.Iio b) ↦ Set.mem_compl_singleton_iff.mpr hy.ne)
    have hs' : Filter.Tendsto (fun y ↦ (Φ b - Φ y) / (b - y)) (𝓝[<] b) (𝓝 (m * b - g b)) :=
      hs.congr fun y ↦ by rw [slope_def_field, ← neg_sub b y, ← neg_sub (Φ b) (Φ y), neg_div_neg_eq]
    refine ge_of_tendsto hs' ?_
    filter_upwards [Ioo_mem_nhdsLT hab] with y hy using (hsec b hb_mem hab y hy).2
  have hchord : (Φ b - Φ a) / (b - a) = m * a - g a := by
    have hm_end : m * a - g a = m * b - g b := by dsimp [m]; field_simp [hba.ne']; ring
    exact le_antisymm (hlim_b.trans_eq hm_end.symm) (hlim_a b hb_mem hab)
  have hΦ_aff : Set.EqOn Φ (fun x ↦ Φ a + (Φ b - Φ a) / (b - a) * (x - a)) (Set.Icc a b) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · simp
    rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · field_simp [hba.ne']; ring
    have hslope : (Φ x - Φ a) / (x - a) = (Φ b - Φ a) / (b - a) :=
      le_antisymm (hsec b hb_mem hab x ⟨hax, hxb⟩).1 (hchord.symm ▸ hlim_a x hx hax)
    change Φ x = Φ a + (Φ b - Φ a) / (b - a) * (x - a)
    rw [← hslope, div_mul_cancel₀ _ (sub_pos.mpr hax).ne']; ring
  have hx₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hz0 := (PaperLib.eqOn_affine_Icc_iff_hasSchwarzDerivAt_zero hab hΦ_cont).mp
    hΦ_aff ((a + b) / 2) hx₀
  linarith [hlt ((a + b) / 2) hx₀, (hΦ_schwarz ((a + b) / 2) hx₀).unique hz0]

/-- **Aull's Quasi-Mean Value Theorem**: if `g : ℝ → ℝ` is continuous on `[a, b]` (`a < b`) and
symmetrically differentiable at every interior point `x ∈ (a, b)`, then there exist
`x₁, x₂ ∈ (a, b)` such that `symmDeriv g x₁ ≤ (g b - g a) / (b - a) ≤ symmDeriv g x₂`. -/
theorem aull_quasi_mean_value {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b)) (hd : ∀ x ∈ Set.Ioo a b, SymmDifferentiableAt g x) :
    ∃ x₁ ∈ Set.Ioo a b, ∃ x₂ ∈ Set.Ioo a b,
      symmDeriv g x₁ ≤ (g b - g a) / (b - a) ∧ (g b - g a) / (b - a) ≤ symmDeriv g x₂ := by
  obtain ⟨x₂, hx₂, hle₂⟩ := exists_le_symmDeriv_Ioo hab hg hd
  obtain ⟨x₁, hx₁, hle₁⟩ := exists_le_symmDeriv_Ioo hab hg.neg
    fun x hx ↦ (hd x hx).hasSymmDerivAt.neg.symmDifferentiableAt
  have hneg_eq : symmDeriv (-g) x₁ = -symmDeriv g x₁ := (hd x₁ hx₁).hasSymmDerivAt.neg.symmDeriv
  have hquot_neg : (-g b - -g a) / (b - a) = -((g b - g a) / (b - a)) := by ring
  rw [Pi.neg_apply, Pi.neg_apply, hquot_neg, hneg_eq] at hle₁
  exact ⟨x₁, hx₁, x₂, hx₂, by linarith, hle₂⟩

/-! ### 2. Quasi-Rolle Sharpness Witness for Aull's Theorem -/

/-- The piecewise-linear asymmetric tent map `x ↦ -x` (`0 ≤ x`) and `x ↦ 3 * x` (`x < 0`), showing
that Aull's quasi-mean value inequality cannot be strengthened to `symmDeriv g x₀ = 0`. -/
noncomputable def asymmetricTent (x : ℝ) : ℝ := if 0 ≤ x then -x else 3 * x

/-- Explicit `if`-`then`-`else` unfolding of `asymmetricTent`. -/
theorem asymmetricTent_def (x : ℝ) : asymmetricTent x = if 0 ≤ x then -x else 3 * x := rfl

@[simp] theorem asymmetricTent_of_nonneg {x : ℝ} (hx : 0 ≤ x) : asymmetricTent x = -x :=
  ite_eq_left hx

@[simp] theorem asymmetricTent_of_neg {x : ℝ} (hx : x < 0) : asymmetricTent x = 3 * x :=
  ite_eq_right (not_le.mpr hx)

/-- Closed-form absolute-value representation `asymmetricTent x = x - 2 * |x|`. -/
theorem asymmetricTent_eq_sub_two_mul_abs (x : ℝ) : asymmetricTent x = x - 2 * |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [asymmetricTent_of_nonneg hx, abs_of_nonneg hx]; ring
  · rw [asymmetricTent_of_neg hx, abs_of_neg hx]; ring

private lemma hasSymmDerivAt_asymmetricTent :
    (∀ x : ℝ, 0 < x → HasSymmDerivAt asymmetricTent (-1) x) ∧
      HasSymmDerivAt asymmetricTent 1 0 ∧
      ∀ x : ℝ, x < 0 → HasSymmDerivAt asymmetricTent 3 x := by
  refine ⟨fun x hx ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · refine ((hasDerivAt_id x).neg.congr_of_eventuallyEq ?_).hasSymmDerivAt
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y) using asymmetricTent_of_nonneg hy.le
  · have habs : HasSymmDerivAt (abs : ℝ → ℝ) 0 0 :=
      HasSymmDerivAt.of_eventually_even
        (Filter.Eventually.of_forall fun h ↦ by simp [abs_neg])
    have hsub := (hasDerivAt_id (0 : ℝ)).hasSymmDerivAt.sub (habs.const_smul 2)
    have hfun : (fun t : ℝ ↦ id t - (2 : ℝ) • |t|) = asymmetricTent := by
      ext t; simp [asymmetricTent_eq_sub_two_mul_abs]
    have hval : (1 : ℝ) - (2 : ℝ) • (0 : ℝ) = 1 := by norm_num
    rwa [hfun, hval] at hsub
  · have h3 : HasDerivAt (fun t : ℝ ↦ 3 * t) 3 x := by
      simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
    refine (h3.congr_of_eventuallyEq ?_).hasSymmDerivAt
    filter_upwards [Iio_mem_nhds hx] with y (hy : y < 0) using asymmetricTent_of_neg hy

/-- **Quasi-Rolle Sharpness Witness**: `asymmetricTent` is globally continuous and everywhere
symmetrically differentiable on `ℝ` with `asymmetricTent (-1 / 3) = asymmetricTent 1`, satisfies
the two-point sign change of Aull's theorem on `(-1 / 3, 1)`, yet has nowhere-vanishing symmetric
derivative on `(-1 / 3, 1)`. -/
theorem asymmetricTent_quasi_rolle_witness :
    Continuous asymmetricTent ∧ asymmetricTent (-1 / 3) = asymmetricTent 1 ∧
      (∀ x : ℝ, SymmDifferentiableAt asymmetricTent x) ∧
      (∃ x₁ ∈ Set.Ioo (-1 / 3 : ℝ) 1, ∃ x₂ ∈ Set.Ioo (-1 / 3 : ℝ) 1,
        symmDeriv asymmetricTent x₁ ≤ 0 ∧ 0 ≤ symmDeriv asymmetricTent x₂) ∧
      ∀ x ∈ Set.Ioo (-1 / 3 : ℝ) 1, symmDeriv asymmetricTent x ≠ 0 := by
  have hcont : Continuous asymmetricTent := by
    rw [funext asymmetricTent_eq_sub_two_mul_abs]
    exact continuous_id.sub (continuous_const.mul continuous_abs)
  have hend : asymmetricTent (-1 / 3) = asymmetricTent 1 := by
    rw [asymmetricTent_of_neg (by norm_num), asymmetricTent_of_nonneg (by norm_num)]; norm_num
  obtain ⟨hpos, hzero, hneg⟩ := hasSymmDerivAt_asymmetricTent
  have hdiff : ∀ x : ℝ, SymmDifferentiableAt asymmetricTent x := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact (hneg x hx).symmDifferentiableAt
    · exact hzero.symmDifferentiableAt
    · exact (hpos x hx).symmDifferentiableAt
  have haull := aull_quasi_mean_value (a := (-1 / 3 : ℝ)) (b := 1) (by norm_num)
    hcont.continuousOn (fun x _ ↦ hdiff x)
  rw [hend, sub_self, zero_div] at haull
  refine ⟨hcont, hend, hdiff, haull, fun x _ ↦ ?_⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [(hneg x hx).symmDeriv]; norm_num
  · rw [hzero.symmDeriv]; norm_num
  · rw [(hpos x hx).symmDeriv]; norm_num

/-! ### 3. Constant and Affine Rigidity on Open Intervals -/

private lemma eq_endpoints_of_continuousOn_hasSymmDerivAt_zero {g : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hg : ContinuousOn g (Set.Icc u v)) (hd : ∀ x ∈ Set.Ioo u v, HasSymmDerivAt g 0 x) :
    g v = g u := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hle₁, hle₂⟩ :=
    aull_quasi_mean_value huv hg fun x hx ↦ (hd x hx).symmDifferentiableAt
  rw [(hd x₁ hx₁).symmDeriv] at hle₁; rw [(hd x₂ hx₂).symmDeriv] at hle₂
  linarith [(div_eq_zero_iff.mp (le_antisymm hle₂ hle₁)).resolve_right (sub_pos.mpr huv).ne']

/-- If `g : ℝ → ℝ` is continuous on `[a, b]` (`a < b`) and has vanishing symmetric derivative at
every interior point `x ∈ (a, b)`, then `g` is constant on `[a, b]`. -/
theorem eqOn_const_Icc_of_continuousOn_hasSymmDerivAt_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Set.Icc a b)) (hd : ∀ x ∈ Set.Ioo a b, HasSymmDerivAt g 0 x) :
    ∀ x ∈ Set.Icc a b, g x = g a := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · exact eq_endpoints_of_continuousOn_hasSymmDerivAt_zero hab hg hd
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rfl
  exact eq_endpoints_of_continuousOn_hasSymmDerivAt_zero hax (hg.mono (Icc_subset_Icc_right hxb.le))
    fun y hy ↦ hd y ⟨hy.1, hy.2.trans hxb⟩

/-- If `g : ℝ → ℝ` is continuous on a nonempty open interval `J` and satisfies
`HasSymmDerivAt g 0 w` at every `w ∈ J`, then `g` is constant on `J`. -/
theorem exists_const_of_continuousOn_hasSymmDerivAt_zero {J : Set ℝ} {g : ℝ → ℝ}
    (hJ : Real.IsOpenInterval J) (hg : ContinuousOn g J) (hd : ∀ w ∈ J, HasSymmDerivAt g 0 w) :
    ∃ c : ℝ, ∀ w ∈ J, g w = c := by
  obtain ⟨w₀, hw₀⟩ := hJ.nonempty
  refine ⟨g w₀, fun w hw ↦ ?_⟩
  rcases lt_trichotomy w w₀ with hlt | rfl | hgt
  · have hsub : Set.Icc w w₀ ⊆ J := hJ.ordConnected.out hw hw₀
    exact (eqOn_const_Icc_of_continuousOn_hasSymmDerivAt_zero hlt (hg.mono hsub)
      (fun y hy ↦ hd y (hsub (Ioo_subset_Icc_self hy))) w₀ (right_mem_Icc.mpr hlt.le)).symm
  · rfl
  · have hsub : Set.Icc w₀ w ⊆ J := hJ.ordConnected.out hw₀ hw
    exact eqOn_const_Icc_of_continuousOn_hasSymmDerivAt_zero hgt (hg.mono hsub)
      (fun y hy ↦ hd y (hsub (Ioo_subset_Icc_self hy))) w (right_mem_Icc.mpr hgt.le)

/-- If `r : ℝ → ℝ` is $C^1$ on a nonempty open interval `J` and its derivative `deriv r` has
vanishing symmetric derivative everywhere on `J`, then `r` is affine on `J`. -/
theorem exists_affine_of_contDiffOn_one_hasSymmDerivAt_deriv_zero {J : Set ℝ} {r : ℝ → ℝ}
    (hJ : Real.IsOpenInterval J) (hr : ContDiffOn ℝ 1 r J)
    (hd : ∀ w ∈ J, HasSymmDerivAt (deriv r) 0 w) :
    ∃ c d : ℝ, ∀ u ∈ J, r u = c * u + d := by
  obtain ⟨hr_deriv, hderiv_cont⟩ := contDiffOn_one_openInterval hJ hr
  obtain ⟨c, hc⟩ := exists_const_of_continuousOn_hasSymmDerivAt_zero hJ hderiv_cont hd
  have hrem_cont : ContinuousOn (fun u ↦ r u - c * u) J :=
    hr.continuousOn.sub (continuousOn_const.mul continuousOn_id)
  have hrem_symm : ∀ u ∈ J, HasSymmDerivAt (fun x ↦ r x - c * x) 0 u := fun u hu ↦ by
    have hdc : HasDerivAt (fun x : ℝ ↦ c * x) c u := by simpa using (hasDerivAt_id u).const_mul c
    exact (((hc u hu ▸ hr_deriv u hu).sub hdc).congr_deriv (sub_self c)).hasSymmDerivAt
  obtain ⟨d, hd_eq⟩ := exists_const_of_continuousOn_hasSymmDerivAt_zero hJ hrem_cont hrem_symm
  exact ⟨c, d, fun u hu ↦ by linarith [hd_eq u hu]⟩

/-! ### 4. Symmetric Integral Limits for `1 / r ^ 2` -/

section SymmIntegralLimits

private noncomputable def symmIntegralAvg (r : ℝ → ℝ) (w t : ℝ) : ℝ :=
  if t = 0 then 1 / r w ^ 2 else (2 * t)⁻¹ * ∫ s in (w - t)..(w + t), 1 / r s ^ 2

private lemma continuousOn_inv_sq {J : Set ℝ} {r : ℝ → ℝ} (hr : ContinuousOn r J)
    (hr_pos : ∀ u ∈ J, 0 < r u) : ContinuousOn (fun s ↦ 1 / r s ^ 2) J :=
  continuousOn_const.div (hr.pow 2) fun u hu ↦ pow_ne_zero 2 (hr_pos u hu).ne'

private lemma integral_symm_eq_sub_primitive {J : Set ℝ} {r : ℝ → ℝ} (hJ : Real.IsOpenInterval J)
    (hr : ContinuousOn r J) (hr_pos : ∀ u ∈ J, 0 < r u) {w : ℝ} (hw : w ∈ J) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (∫ s in (w - t)..(w + t), 1 / r s ^ 2) =
      (∫ s in w..(w + t), 1 / r s ^ 2) - ∫ s in w..(w - t), 1 / r s ^ 2 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ.isOpen w hw
  have hk := continuousOn_inv_sq hr hr_pos
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have hwp : w + t ∈ J := hball (by rwa [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left])
  have hwm : w - t ∈ J :=
    hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg])
  have hint_p :=
    (hk.mono (hJ.ordConnected.uIcc_subset hw hwp)).intervalIntegrable (μ := MeasureTheory.volume)
  have hint_m :=
    (hk.mono (hJ.ordConnected.uIcc_subset hwm hw)).intervalIntegrable (μ := MeasureTheory.volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_m hint_p,
    intervalIntegral.integral_symm (w - t) w]; ring

/-- For positive continuous `r` on a nonempty open interval `J` and `w ∈ J`, the symmetric integral
average `(2 * t)⁻¹ * ∫ s in (w - t)..(w + t), 1 / r s ^ 2` tends to `1 / r w ^ 2` as `t → 0`
(`t ≠ 0`). -/
theorem tendsto_integral_inv_sq_div_two {J : Set ℝ} {r : ℝ → ℝ} (hJ : Real.IsOpenInterval J)
    (hr : ContinuousOn r J) (hr_pos : ∀ u ∈ J, 0 < r u) {w : ℝ} (hw : w ∈ J) :
    Filter.Tendsto (fun t : ℝ ↦ (2 * t)⁻¹ * ∫ s in (w - t)..(w + t), 1 / r s ^ 2)
      (𝓝[≠] 0) (𝓝 (1 / r w ^ 2)) := by
  have hk := continuousOn_inv_sq hr hr_pos
  have hF_deriv : HasDerivAt (fun x ↦ ∫ s in w..x, 1 / r s ^ 2) (1 / r w ^ 2) w :=
    intervalIntegral.integral_hasDerivAt_right
      (hk.mono (hJ.ordConnected.uIcc_subset hw hw)).intervalIntegrable
      (hk.stronglyMeasurableAtFilter hJ.isOpen w hw) (hk.continuousAt (hJ.isOpen.mem_nhds hw))
  refine (hasSymmDerivAt_iff.mp hF_deriv.hasSymmDerivAt).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (integral_symm_eq_sub_primitive hJ hr hr_pos hw)]
    with t ht
  rw [symmDiffQuot_apply, smul_eq_mul, ht]

/-- For positive $C^1$ `r` on a nonempty open interval `J` and `w ∈ J`, the symmetric integral
average `fun t ↦ if t = 0 then 1 / r w ^ 2 else (2 * t)⁻¹ * ∫ s in (w - t)..(w + t), 1 / r s ^ 2`
has classical derivative `0` at `t = 0`. -/
theorem hasDerivAt_symmIntegralAvg_zero {J : Set ℝ} {r : ℝ → ℝ} (hJ : Real.IsOpenInterval J)
    (hr : ContDiffOn ℝ 1 r J) (hr_pos : ∀ u ∈ J, 0 < r u) {w : ℝ} (hw : w ∈ J) :
    HasDerivAt (fun t : ℝ ↦
      if t = 0 then 1 / r w ^ 2 else (2 * t)⁻¹ * ∫ s in (w - t)..(w + t), 1 / r s ^ 2) 0 0 := by
  change HasDerivAt (symmIntegralAvg r w) 0 0
  let k : ℝ → ℝ := fun s ↦ 1 / r s ^ 2
  have hk_cont : ContinuousOn k J := continuousOn_inv_sq hr.continuousOn hr_pos
  have hr_w := (contDiffOn_one_openInterval hJ hr).1 w hw
  have hk_w : DifferentiableAt ℝ k w := by
    have hsq : HasDerivAt (fun s ↦ r s ^ 2) (deriv r w * r w + r w * deriv r w) w := by
      simpa only [sq] using hr_w.fun_mul hr_w
    exact ((hasDerivAt_const w (1 : ℝ)).div hsq (pow_ne_zero 2 (hr_pos w hw).ne')).differentiableAt
  let φ : ℝ → ℝ := fun s ↦ k (w + s) + k (w - s) - 2 * k w
  have hφ0 : φ 0 = 0 := by dsimp [φ]; rw [add_zero, sub_zero]; ring
  have hφ_deriv0 : HasDerivAt φ 0 0 :=
    (((hasDerivAt_shift_add_zero hk_w.hasDerivAt).add
      (hasDerivAt_shift_sub_zero hk_w.hasDerivAt)).sub_const (2 * k w)).congr_deriv (by ring)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hJ.isOpen w hw
  let F : ℝ → ℝ := fun x ↦ ∫ s in w..x, k s
  have hF_deriv : ∀ x ∈ Metric.ball w δ₀, HasDerivAt F (k x) x := fun x hx ↦
    intervalIntegral.integral_hasDerivAt_right
      (hk_cont.mono (hJ.ordConnected.uIcc_subset hw (hball hx))).intervalIntegrable
      (hk_cont.stronglyMeasurableAtFilter hJ.isOpen x (hball hx))
      (hk_cont.continuousAt (hJ.isOpen.mem_nhds (hball hx)))
  let H : ℝ → ℝ := fun t ↦ F (w + t) - F (w - t) - 2 * t * k w
  have hH0 : H 0 = 0 := by dsimp [H, F]; simp
  have hH_deriv : ∀ s : ℝ, |s| < δ₀ → HasDerivAt H (φ s) s := fun s hs ↦ by
    have hp : w + s ∈ Metric.ball w δ₀ := by
      rwa [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
    have hm : w - s ∈ Metric.ball w δ₀ := by
      rwa [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg]
    have hd3 : HasDerivAt (fun u : ℝ ↦ 2 * u * k w) (2 * k w) s := by
      simpa [mul_assoc] using ((hasDerivAt_id s).const_mul (2 : ℝ)).mul_const (k w)
    exact (((hasDerivAt_shift_add (hF_deriv (w + s) hp)).sub
      (hasDerivAt_shift_sub (hF_deriv (w - s) hm))).sub hd3).congr_deriv (by dsimp [φ]; ring)
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff.mp
    ((hφ_deriv0.hasFDerivAt.isLittleO.bound hε).mono fun s hs ↦
      show ‖φ s‖ ≤ ε * ‖s‖ by simpa [hφ0, ContinuousLinearMap.toSpanSingleton_apply] using hs)
  obtain ⟨δ₂, hδ₂, hb₂⟩ :=
    Metric.eventually_nhds_iff.mp (integral_symm_eq_sub_primitive hJ hr.continuousOn hr_pos hw)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 (lt_min hδ₀ (lt_min hδ₁ hδ₂)))]
    with t (ht_ne : t ≠ 0) ht_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht_ball
  have ht0 : |t| < δ₀ := lt_of_lt_of_le ht_ball (min_le_left _ _)
  have ht1 : |t| < δ₁ := lt_of_lt_of_le ht_ball ((min_le_right _ _).trans (min_le_left _ _))
  have ht2 : |t| < δ₂ := lt_of_lt_of_le ht_ball ((min_le_right _ _).trans (min_le_right _ _))
  have habs_le : ∀ s ∈ Set.uIcc 0 t, |s| ≤ |t| := fun s hs ↦ by
    rcases le_total 0 t with h0t | ht0'
    · rw [Set.uIcc_of_le h0t] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h0t]; exact hs.2
    · rw [Set.uIcc_of_ge ht0'] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos ht0']; linarith [hs.1]
  have hH_within : ∀ s ∈ Set.uIcc 0 t, HasDerivWithinAt H (φ s) (Set.uIcc 0 t) s :=
    fun s hs ↦ (hH_deriv s ((habs_le s hs).trans_lt ht0)).hasDerivWithinAt
  have hφ_le : ∀ s ∈ Set.uIcc 0 t, ‖φ s‖ ≤ ε * |t| := fun s hs ↦ by
    have hs1 : dist s 0 < δ₁ := by rw [Real.dist_eq, sub_zero]; exact (habs_le s hs).trans_lt ht1
    exact (hb₁ hs1).trans
      (by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (habs_le s hs) hε.le)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hH_within hφ_le
    (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [hH0, sub_zero, sub_zero] at hmvt
  have hmvt' : ‖H t‖ ≤ ε * |t| * |t| := by rwa [Real.norm_eq_abs] at hmvt
  have hint_eq : (∫ s in (w - t)..(w + t), k s) = F (w + t) - F (w - t) :=
    hb₂ (by rw [Real.dist_eq, sub_zero]; exact ht2)
  have hquot : t⁻¹ • (symmIntegralAvg r w t - symmIntegralAvg r w 0) = (2 * t ^ 2)⁻¹ * H t := by
    rw [smul_eq_mul, show symmIntegralAvg r w t = (2 * t)⁻¹ * ∫ s in (w - t)..(w + t), k s from
      ite_eq_right ht_ne, show symmIntegralAvg r w 0 = 1 / r w ^ 2 from ite_eq_left rfl, hint_eq]
    dsimp [H, k]; field_simp [ht_ne]
  rw [dist_zero_right, zero_add, hquot, norm_mul, norm_inv, norm_mul, Real.norm_ofNat, norm_pow,
    Real.norm_eq_abs]
  calc (2 * |t| ^ 2)⁻¹ * ‖H t‖ ≤ (2 * |t| ^ 2)⁻¹ * (ε * |t| * |t|) :=
        mul_le_mul_of_nonneg_left hmvt' (by positivity)
    _ = ε / 2 := by field_simp [(abs_pos.mpr ht_ne).ne']
    _ < ε := by linarith

/-- First symmetric integral limit from the proof of affine weight regularity:
`(2 * t)⁻¹ * (r (w + t) * r (w - t) / (2 * t) * (∫ s in (w - t)..(w + t), 1 / r s ^ 2) - 1)`
tends to `0` as `t → 0` (`t ≠ 0`). -/
theorem tendsto_symm_integral_term1 {J : Set ℝ} {r : ℝ → ℝ} (hJ : Real.IsOpenInterval J)
    (hr : ContDiffOn ℝ 1 r J) (hr_pos : ∀ u ∈ J, 0 < r u) {w : ℝ} (hw : w ∈ J) :
    Filter.Tendsto (fun t : ℝ ↦ (2 * t)⁻¹ *
      (r (w + t) * r (w - t) / (2 * t) * (∫ s in (w - t)..(w + t), 1 / r s ^ 2) - 1))
      (𝓝[≠] 0) (𝓝 0) := by
  have hQ := hasDerivAt_symmIntegralAvg_zero hJ hr hr_pos hw
  have hr_w := (contDiffOn_one_openInterval hJ hr).1 w hw
  have hprod : HasDerivAt (fun t : ℝ ↦ r (w + t) * r (w - t)) 0 0 :=
    ((hasDerivAt_shift_add_zero hr_w).fun_mul (hasDerivAt_shift_sub_zero hr_w)).congr_deriv
      (by rw [add_zero, sub_zero]; ring)
  let A : ℝ → ℝ := fun t ↦ r (w + t) * r (w - t) * symmIntegralAvg r w t
  have hA_deriv : HasDerivAt A 0 0 := (hprod.fun_mul hQ).congr_deriv (by ring)
  have hA0 : A 0 = 1 := by
    dsimp [A, symmIntegralAvg]; rw [add_zero, sub_zero, ite_eq_left rfl]
    field_simp [(hr_pos w hw).ne']
  have hhalf : Filter.Tendsto (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (t⁻¹ • (A t - A 0))) (𝓝[≠] 0) (𝓝 0) := by
    simpa [zero_add] using (hasDerivAt_iff_tendsto_slope_zero.mp hA_deriv).const_mul (2 : ℝ)⁻¹
  refine hhalf.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [hA0, smul_eq_mul]; dsimp [A, symmIntegralAvg]; rw [ite_eq_right ht]; field_simp [ht]

/-- Second symmetric integral limit from the proof of affine weight regularity:
`(2 * t)⁻¹ * ((-2 * t * deriv r (w + t) + r (w + t)) * r (w + t) / (2 * t) *`
`(∫ s in (w - t)..(w + t), 1 / r s ^ 2) - 1)` tends to `0` as `t → 0` (`t ≠ 0`). -/
theorem tendsto_symm_integral_term2 {J : Set ℝ} {r : ℝ → ℝ} (hJ : Real.IsOpenInterval J)
    (hr : ContDiffOn ℝ 1 r J) (hr_pos : ∀ u ∈ J, 0 < r u) {w : ℝ} (hw : w ∈ J) :
    Filter.Tendsto (fun t : ℝ ↦ (2 * t)⁻¹ *
      ((-2 * t * deriv r (w + t) + r (w + t)) * r (w + t) / (2 * t) *
        (∫ s in (w - t)..(w + t), 1 / r s ^ 2) - 1)) (𝓝[≠] 0) (𝓝 0) := by
  have hQ : HasDerivAt (symmIntegralAvg r w) 0 0 := hasDerivAt_symmIntegralAvg_zero hJ hr hr_pos hw
  obtain ⟨hr_deriv, hderiv_cont_on⟩ := contDiffOn_one_openInterval hJ hr
  have hr_w := hr_deriv w hw
  have hr_p := hasDerivAt_shift_add_zero hr_w
  have hsq_p : HasDerivAt (fun t : ℝ ↦ r (w + t) ^ 2) (2 * r w * deriv r w) 0 := by
    simpa only [sq] using (hr_p.fun_mul hr_p).congr_deriv (by rw [add_zero]; ring)
  have hrw_ne : r w ≠ 0 := (hr_pos w hw).ne'
  let A : ℝ → ℝ := fun t ↦ r (w + t) ^ 2 * symmIntegralAvg r w t
  have hA_deriv : HasDerivAt A (2 * deriv r w / r w) 0 :=
    (hsq_p.fun_mul hQ).congr_deriv (by
      dsimp [symmIntegralAvg]; rw [ite_eq_left rfl]; field_simp [hrw_ne]; ring)
  have hA0 : A 0 = 1 := by
    dsimp [A, symmIntegralAvg]; rw [add_zero, ite_eq_left rfl]; field_simp [hrw_ne]
  have hpart2 : Filter.Tendsto (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (t⁻¹ • (A t - A 0)))
      (𝓝[≠] 0) (𝓝 (deriv r w / r w)) := by
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hA_deriv).const_mul (2 : ℝ)⁻¹
    have hval : (2 : ℝ)⁻¹ * (2 * deriv r w / r w) = deriv r w / r w := by ring
    simpa only [zero_add, hval] using hs
  have hshift : Filter.Tendsto (fun t : ℝ ↦ w + t) (𝓝 0) (𝓝 w) := by
    simpa [add_zero] using tendsto_const_nhds.add (tendsto_id (x := 𝓝 (0 : ℝ)))
  have hpart1_nhds : Filter.Tendsto
      (fun t : ℝ ↦ -(deriv r (w + t) * r (w + t) * symmIntegralAvg r w t))
      (𝓝 0) (𝓝 (-(deriv r w / r w))) := by
    have hlim := (((hderiv_cont_on.continuousAt (hJ.isOpen.mem_nhds hw)).tendsto.comp hshift).mul
      (hr_w.continuousAt.tendsto.comp hshift)).mul hQ.continuousAt.tendsto
    have hval : deriv r w * r w * symmIntegralAvg r w 0 = deriv r w / r w := by
      dsimp [symmIntegralAvg]; rw [ite_eq_left rfl]; field_simp [hrw_ne]
    simpa [Function.comp_def, hval] using hlim.neg
  have hsum : Filter.Tendsto
      (fun t : ℝ ↦ -(deriv r (w + t) * r (w + t) * symmIntegralAvg r w t) +
        (2 : ℝ)⁻¹ * (t⁻¹ • (A t - A 0))) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hpart1_nhds.mono_left nhdsWithin_le_nhds).add hpart2
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [hA0, smul_eq_mul]; dsimp [A, symmIntegralAvg]; rw [ite_eq_right ht]; field_simp [ht]; ring

/-- Third symmetric integral limit from the proof of affine weight regularity:
`(2 * t)⁻¹ * ((2 * t * deriv r (w - t) + r (w - t)) * r (w - t) / (2 * t) *`
`(∫ s in (w - t)..(w + t), 1 / r s ^ 2) - 1)` tends to `0` as `t → 0` (`t ≠ 0`). -/
theorem tendsto_symm_integral_term3 {J : Set ℝ} {r : ℝ → ℝ} (hJ : Real.IsOpenInterval J)
    (hr : ContDiffOn ℝ 1 r J) (hr_pos : ∀ u ∈ J, 0 < r u) {w : ℝ} (hw : w ∈ J) :
    Filter.Tendsto (fun t : ℝ ↦ (2 * t)⁻¹ *
      ((2 * t * deriv r (w - t) + r (w - t)) * r (w - t) / (2 * t) *
        (∫ s in (w - t)..(w + t), 1 / r s ^ 2) - 1)) (𝓝[≠] 0) (𝓝 0) := by
  have hneg_map : Filter.Tendsto (fun t : ℝ ↦ -t) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with t ht using neg_ne_zero.mpr ht⟩
  have hcomp := ((tendsto_symm_integral_term2 hJ hr hr_pos hw).comp hneg_map).neg
  rw [neg_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  dsimp [Function.comp_def]
  rw [sub_neg_eq_add, ← sub_eq_add_neg, intervalIntegral.integral_symm (w - t) (w + t)]
  field_simp [ht]

end SymmIntegralLimits

end Papers.arxiv_2410_16074
