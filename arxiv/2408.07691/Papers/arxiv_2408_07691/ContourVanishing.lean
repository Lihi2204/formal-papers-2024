module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Horning, Adam R. Gerlach, "A family
   of high-order accurate contour integral methods for strongly continuous semigroups",
   arXiv:2408.07691, https://arxiv.org/abs/2408.07691. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Contour Vanishing of Rational Pole-Prefix Bromwich Integrals

This module proves that symmetric vertical contour integrals of rational pole-prefix products
$\prod_{l=0}^k (s_l - (\delta + i u))^{-1} e^{t(\delta + i u)}$ vanish as the truncation
height $R \to +\infty$ whenever $t > 0$ and all poles lie strictly to the right of the vertical
contour ($\mathrm{Re}\,s_l > \delta$). For $k + 1 \ge 2$ this follows from Cauchy's rectangular
integral theorem by shifting the vertical segment to $\mathrm{Re}\,z = \sigma_1 \ll 0$, and for
$k + 1 = 1$ it reduces to the quadratic case via one integration by parts in $u$.

## Main declarations

* `Papers.arxiv_2408_07691.tendsto_intervalIntegral_polePrefix_cexp`: vanishing of
  $\int_{-R}^R \left(\prod_{l=0}^k (s_l - (\delta + i u))^{-1}\right)
  e^{t(\delta + i u)}\,du \to 0$ as $R \to +\infty$ for $t > 0$ and $\mathrm{Re}\,s_l > \delta$.

## Source correspondence

`sn-article.tex` (`arXiv:2408.07691`):
* Section 2.2 & Section 3.2: auxiliary
  Cauchy contour-shift vanishing used in deriving the regularized Bromwich representation.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval

namespace Papers.arxiv_2408_07691

section ContourVanishing

private lemma differentiableOn_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    {U : Set ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a s ha ih =>
    have heq : (fun z ↦ ∏ i ∈ insert a s, f i z) = fun z ↦ f a z * ∏ i ∈ s, f i z := by
      ext z; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma real_prod_le_pow {n : ℕ} (a : Fin n → ℝ) {c : ℝ}
    (ha0 : ∀ i : Fin n, 0 ≤ a i) (hac : ∀ i : Fin n, a i ≤ c) :
    ∏ i : Fin n, a i ≤ c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    have hc0 : 0 ≤ c := le_trans (ha0 0) (hac 0)
    exact mul_le_mul (hac 0) (ih (fun i ↦ a i.succ) (fun i ↦ ha0 i.succ) (fun i ↦ hac i.succ))
      (Finset.prod_nonneg fun i _ ↦ ha0 i.succ) hc0

private lemma integrable_inv_one_add_abs_sq :
    Integrable (fun u : ℝ ↦ ((1 + |u|) ^ 2)⁻¹) volume := by
  have hcont : Continuous (fun u : ℝ ↦ ((1 + |u|) ^ 2)⁻¹) :=
    ((continuous_const.add continuous_abs).pow 2).inv₀ fun u h ↦ by
      dsimp at h
      have hpos : 0 < (1 + |u|) ^ 2 := sq_pos_of_pos (by linarith [abs_nonneg u])
      linarith
  refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (by linarith [abs_nonneg u])))]
  refine inv_anti₀ (by positivity) ?_
  have h1 : (1 + |u|) ^ 2 = 1 + 2 * |u| + |u| ^ 2 := by ring
  rw [h1, sq_abs]
  linarith [abs_nonneg u]

private lemma tendsto_intervalIntegral_prod_inv_sub_cexp {k : ℕ} (s : Fin (k + 2) → ℂ)
    {δ t : ℝ} (ht : 0 < t) (hs : ∀ l : Fin (k + 2), δ < (s l).re) :
    Tendsto
      (fun R : ℝ ↦ ∫ u in (-R)..R,
        (∏ l : Fin (k + 2), (s l - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹) *
          Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
  let P : ℂ → ℂ := fun z ↦ ∏ l : Fin (k + 2), (s l - z)⁻¹
  let g : ℂ → ℂ := fun z ↦ P z * Complex.exp ((t : ℂ) * z)
  let σ_star : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun l : Fin (k + 2) ↦ (s l).re)
  have hσ_star : δ < σ_star := by
    rw [Finset.lt_inf'_iff]; intro l _; exact hs l
  let R_s : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun l : Fin (k + 2) ↦ ‖s l‖)
  have hR_s : 0 ≤ R_s :=
    le_trans (norm_nonneg _) (Finset.le_sup' (fun l ↦ ‖s l‖) (Finset.mem_univ 0))
  have hd_pos : 0 < σ_star - δ := sub_pos.mpr hσ_star
  have hP_diff : DifferentiableOn ℂ P {z : ℂ | z.re < σ_star} := by
    refine differentiableOn_finset_prod Finset.univ _ fun l _ ↦ ?_
    refine (((differentiable_const (s l)).sub differentiable_id).differentiableOn).inv
      fun z hz heq ↦ ?_
    have hre := congrArg Complex.re heq
    simp at hre
    have hl : σ_star ≤ (s l).re := Finset.inf'_le (fun j ↦ (s j).re) (Finset.mem_univ l)
    linarith [show z.re < σ_star from hz]
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | z.re < σ_star} :=
    hP_diff.mul ((differentiable_const (t : ℂ)).mul differentiable_id).cexp.differentiableOn
  let C₁ : ℝ := 1 + (1 + R_s) / (σ_star - δ)
  have hC₁ : 0 < C₁ := by positivity
  have h_fac_le : ∀ (l : Fin (k + 2)) (z : ℂ), z.re ≤ δ →
      ‖(s l - z)⁻¹‖ ≤ (σ_star - δ)⁻¹ ∧ ‖(s l - z)⁻¹‖ ≤ C₁ / (1 + ‖z‖) := by
    intro l z hz
    have hl_re : σ_star ≤ (s l).re := Finset.inf'_le (fun j ↦ (s j).re) (Finset.mem_univ l)
    have hl_norm : ‖s l‖ ≤ R_s := Finset.le_sup' (fun j ↦ ‖s j‖) (Finset.mem_univ l)
    have hlow : σ_star - δ ≤ ‖s l - z‖ := by
      calc σ_star - δ ≤ (s l).re - z.re := by linarith
        _ = (s l - z).re := by simp
        _ ≤ ‖s l - z‖ := Complex.re_le_norm _
    have h_inv1 : ‖(s l - z)⁻¹‖ ≤ (σ_star - δ)⁻¹ := by
      rw [norm_inv]; exact inv_anti₀ hd_pos hlow
    have h_z_le : 1 + ‖z‖ ≤ C₁ * ‖s l - z‖ := by
      have hz_tri : ‖z‖ ≤ ‖s l‖ + ‖s l - z‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (s l) (s l - z)
      calc 1 + ‖z‖ ≤ 1 + R_s + ‖s l - z‖ := by linarith
        _ = (1 + R_s) * 1 + ‖s l - z‖ := by ring
        _ ≤ (1 + R_s) * (‖s l - z‖ / (σ_star - δ)) + ‖s l - z‖ := by
          gcongr
          exact (one_le_div hd_pos).mpr hlow
        _ = C₁ * ‖s l - z‖ := by
          dsimp [C₁]; field_simp [hd_pos.ne']; ring
    have h_inv2 : ‖(s l - z)⁻¹‖ ≤ C₁ / (1 + ‖z‖) := by
      rw [norm_inv, le_div_iff₀ (by positivity)]
      calc ‖s l - z‖⁻¹ * (1 + ‖z‖) ≤ ‖s l - z‖⁻¹ * (C₁ * ‖s l - z‖) :=
            mul_le_mul_of_nonneg_left h_z_le (inv_nonneg.mpr (norm_nonneg _))
        _ = C₁ := by field_simp [(hd_pos.trans_le hlow).ne']
    exact ⟨h_inv1, h_inv2⟩
  let C_P : ℝ := C₁ ^ 2 * ((σ_star - δ)⁻¹) ^ k
  have hC_P : 0 ≤ C_P := by positivity
  have hP_bound : ∀ z : ℂ, z.re ≤ δ → ‖P z‖ ≤ C_P / (1 + ‖z‖) ^ 2 := by
    intro z hz
    dsimp [P]
    rw [norm_prod, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h0 := (h_fac_le 0 z hz).2
    have h1 := (h_fac_le 1 z hz).2
    have hrest : ∏ x : Fin k, ‖(s x.succ.succ - z)⁻¹‖ ≤ ((σ_star - δ)⁻¹) ^ k :=
      real_prod_le_pow _ (fun _ ↦ norm_nonneg _) fun x ↦ (h_fac_le x.succ.succ z hz).1
    have h01 : ‖(s 0 - z)⁻¹‖ * ‖(s 1 - z)⁻¹‖ ≤ C₁ ^ 2 / (1 + ‖z‖) ^ 2 := by
      calc ‖(s 0 - z)⁻¹‖ * ‖(s 1 - z)⁻¹‖
          ≤ (C₁ / (1 + ‖z‖)) * (C₁ / (1 + ‖z‖)) :=
            mul_le_mul h0 h1 (norm_nonneg _) (by positivity)
        _ = C₁ ^ 2 / (1 + ‖z‖) ^ 2 := by rw [div_mul_div_comm, ← sq, ← sq]
    calc ‖(s 0 - z)⁻¹‖ * (‖(s 1 - z)⁻¹‖ * ∏ x : Fin k, ‖(s x.succ.succ - z)⁻¹‖)
        = (‖(s 0 - z)⁻¹‖ * ‖(s 1 - z)⁻¹‖) * ∏ x : Fin k, ‖(s x.succ.succ - z)⁻¹‖ := by ring
      _ ≤ (C₁ ^ 2 / (1 + ‖z‖) ^ 2) * ((σ_star - δ)⁻¹) ^ k :=
          mul_le_mul h01 hrest (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      _ = C_P / (1 + ‖z‖) ^ 2 := by dsimp [C_P]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  let I_abs : ℝ := ∫ u : ℝ, ((1 + |u|) ^ 2)⁻¹
  have hI_abs_nonneg : 0 ≤ I_abs := integral_nonneg fun _ ↦ by positivity
  have h_bot : Tendsto (fun σ₁ : ℝ ↦ Real.exp (σ₁ * t) * (C_P * I_abs)) atBot (𝓝 0) := by
    have hmul : Tendsto (fun σ₁ : ℝ ↦ σ₁ * t) atBot atBot :=
      Tendsto.atBot_mul_const ht tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hmul).mul_const (C_P * I_abs)
  obtain ⟨σ₁_raw, hσ₁_raw⟩ :=
    eventually_atBot.mp (h_bot.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
  let σ₁ : ℝ := min (δ - 1) σ₁_raw
  have hσ₁_lt : σ₁ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hσ₁_tail : Real.exp (σ₁ * t) * (C_P * I_abs) < ε / 2 :=
    hσ₁_raw σ₁ (min_le_right _ _)
  have hrect_tend : Tendsto (fun R : ℝ ↦
      (∫ u in (-R)..R, g ((δ : ℂ) + (u : ℂ) * Complex.I)) -
        ∫ u in (-R)..R, g ((σ₁ : ℂ) + (u : ℂ) * Complex.I)) atTop (𝓝 0) := by
    let M_exp : ℝ := Real.exp (δ * t)
    have hM_exp : 0 ≤ M_exp := (Real.exp_pos _).le
    have htend0 :
        Tendsto (fun R : ℝ ↦ 2 * (M_exp * C_P * (δ - σ₁)) * ((1 + R) ^ 2)⁻¹) atTop (𝓝 0) := by
      have hpow : Tendsto (fun R : ℝ ↦ ((1 + R) ^ 2)⁻¹) atTop (𝓝 0) :=
        Tendsto.inv_tendsto_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_atTop_add_const_left atTop 1 tendsto_id))
      simpa using hpow.const_mul (2 * (M_exp * C_P * (δ - σ₁)))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [sub_zero]
    let z₀ : ℂ := (σ₁ : ℂ) + ((-R : ℝ) : ℂ) * Complex.I
    let w₀ : ℂ := (δ : ℂ) + (R : ℂ) * Complex.I
    have hz₀_re : z₀.re = σ₁ := by simp [z₀]
    have hz₀_im : z₀.im = -R := by simp [z₀]
    have hw₀_re : w₀.re = δ := by simp [w₀]
    have hw₀_im : w₀.im = R := by simp [w₀]
    have hrect_sub : uIcc z₀.re w₀.re ×ℂ uIcc z₀.im w₀.im ⊆ {ζ : ℂ | ζ.re < σ_star} := by
      intro ζ hζ
      have hmem : ζ.re ∈ uIcc σ₁ δ := by simpa [hz₀_re, hw₀_re] using hζ.1
      rw [uIcc_of_le hσ₁_lt.le] at hmem
      exact lt_of_le_of_lt hmem.2 hσ_star
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g z₀ w₀
      (hg_diff.mono hrect_sub)
    rw [hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hrect
    have hid_eq : Complex.I *
        ((∫ u in (-R)..R, g ((δ : ℂ) + (u : ℂ) * Complex.I)) -
          ∫ u in (-R)..R, g ((σ₁ : ℂ) + (u : ℂ) * Complex.I)) =
        (∫ x in σ₁..δ, g ((x : ℂ) + (R : ℂ) * Complex.I)) -
          ∫ x in σ₁..δ, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) := by
      simp only [smul_eq_mul] at hrect
      linear_combination hrect
    have hnorm_eq : ‖(∫ u in (-R)..R, g ((δ : ℂ) + (u : ℂ) * Complex.I)) -
        ∫ u in (-R)..R, g ((σ₁ : ℂ) + (u : ℂ) * Complex.I)‖ =
        ‖(∫ x in σ₁..δ, g ((x : ℂ) + (R : ℂ) * Complex.I)) -
          ∫ x in σ₁..δ, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)‖ := by
      calc _ = ‖Complex.I‖ * ‖(∫ u in (-R)..R, g ((δ : ℂ) + (u : ℂ) * Complex.I)) -
              ∫ u in (-R)..R, g ((σ₁ : ℂ) + (u : ℂ) * Complex.I)‖ := by simp
        _ = ‖Complex.I * ((∫ u in (-R)..R, g ((δ : ℂ) + (u : ℂ) * Complex.I)) -
              ∫ u in (-R)..R, g ((σ₁ : ℂ) + (u : ℂ) * Complex.I))‖ := (norm_mul _ _).symm
        _ = _ := by rw [hid_eq]
    have hhoriz : ∀ y : ℝ, |y| = R →
        ‖∫ x in σ₁..δ, g ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (M_exp * C_P * (δ - σ₁)) * ((1 + R) ^ 2)⁻¹ := by
      intro y hy
      have hconst := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ₁) (b := δ)
        (f := fun x : ℝ ↦ g ((x : ℂ) + (y : ℂ) * Complex.I))
        (C := (M_exp * C_P) * ((1 + R) ^ 2)⁻¹) fun x hx ↦ by
        rw [uIoc_of_le hσ₁_lt.le] at hx
        set ζ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
        have hζ_re : ζ.re = x := by simp [ζ]
        have hζ_im : ζ.im = y := by simp [ζ]
        have hexp_le : ‖Complex.exp ((t : ℂ) * ζ)‖ ≤ M_exp := by
          rw [Complex.norm_exp, show ((t : ℂ) * ζ).re = ζ.re * t by simp [mul_comm], hζ_re]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx.2 ht.le)
        have hR_le : 1 + R ≤ 1 + ‖ζ‖ := by
          have : R ≤ ‖ζ‖ := by rw [← hy, ← hζ_im]; exact Complex.abs_im_le_norm ζ
          linarith
        have hP_le : ‖P ζ‖ ≤ C_P * ((1 + R) ^ 2)⁻¹ := by
          refine (hP_bound ζ (hζ_re ▸ hx.2)).trans ?_
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hR_le 2)) hC_P
        change ‖P ζ * Complex.exp ((t : ℂ) * ζ)‖ ≤ _
        rw [norm_mul]
        calc ‖P ζ‖ * ‖Complex.exp ((t : ℂ) * ζ)‖
            ≤ (C_P * ((1 + R) ^ 2)⁻¹) * M_exp :=
              mul_le_mul hP_le hexp_le (norm_nonneg _) (by positivity)
          _ = M_exp * C_P * ((1 + R) ^ 2)⁻¹ := by ring
      refine hconst.trans_eq ?_
      rw [abs_of_pos (sub_pos.mpr hσ₁_lt)]
      ring
    rw [hnorm_eq]
    calc ‖(∫ x in σ₁..δ, g ((x : ℂ) + (R : ℂ) * Complex.I)) -
            ∫ x in σ₁..δ, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)‖
        ≤ ‖∫ x in σ₁..δ, g ((x : ℂ) + (R : ℂ) * Complex.I)‖ +
            ‖∫ x in σ₁..δ, g ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ ≤ (M_exp * C_P * (δ - σ₁)) * ((1 + R) ^ 2)⁻¹ +
            (M_exp * C_P * (δ - σ₁)) * ((1 + R) ^ 2)⁻¹ :=
          add_le_add (hhoriz R (abs_of_pos hR)) (hhoriz (-R) (by rw [abs_neg, abs_of_pos hR]))
      _ = 2 * (M_exp * C_P * (δ - σ₁)) * ((1 + R) ^ 2)⁻¹ := by ring
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hrect_tend) (ε / 2) (by linarith)
  refine ⟨max N 1, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right N 1) hR)
  have hR_N : N ≤ R := le_trans (le_max_left N 1) hR
  have hdiff_R := hN R hR_N
  rw [dist_zero_right] at hdiff_R ⊢
  have hleft_R : ‖∫ u in (-R)..R, g ((σ₁ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      Real.exp (σ₁ * t) * (C_P * I_abs) := by
    have hpt_u : ∀ u : ℝ,
        ‖g ((σ₁ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          (Real.exp (σ₁ * t) * C_P) * ((1 + |u|) ^ 2)⁻¹ := by
      intro u
      set ζ : ℂ := (σ₁ : ℂ) + (u : ℂ) * Complex.I
      have hζ_re : ζ.re = σ₁ := by simp [ζ]
      have h_im_le : |u| ≤ ‖ζ‖ := by
        have : ζ.im = u := by simp [ζ]
        rw [← this]; exact Complex.abs_im_le_norm ζ
      change ‖P ζ * Complex.exp ((t : ℂ) * ζ)‖ ≤ _
      rw [norm_mul, Complex.norm_exp, show ((t : ℂ) * ζ).re = t * ζ.re by simp, hζ_re,
        mul_comm t σ₁]
      have hP_u : ‖P ζ‖ ≤ C_P * ((1 + |u|) ^ 2)⁻¹ := by
        refine (hP_bound ζ (by linarith)).trans ?_
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)) hC_P
      calc ‖P ζ‖ * Real.exp (σ₁ * t)
          ≤ (C_P * ((1 + |u|) ^ 2)⁻¹) * Real.exp (σ₁ * t) :=
            mul_le_mul_of_nonneg_right hP_u (Real.exp_pos _).le
        _ = (Real.exp (σ₁ * t) * C_P) * ((1 + |u|) ^ 2)⁻¹ := by ring
    have hint_g : Integrable (fun u : ℝ ↦ g ((σ₁ : ℂ) + (u : ℂ) * Complex.I)) volume := by
      refine (integrable_inv_one_add_abs_sq.const_mul (Real.exp (σ₁ * t) * C_P)).mono' ?_
        (Eventually.of_forall hpt_u)
      have hcont : Continuous (fun u : ℝ ↦ (σ₁ : ℂ) + (u : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      refine (hg_diff.continuousOn.comp_continuous hcont fun u ↦ ?_).aestronglyMeasurable
      change ((σ₁ : ℂ) + (u : ℂ) * Complex.I).re < σ_star
      simp [hσ₁_lt.trans hσ_star]
    calc ‖∫ u in (-R)..R, g ((σ₁ : ℂ) + (u : ℂ) * Complex.I)‖
        ≤ ∫ u in (-R)..R, ‖g ((σ₁ : ℂ) + (u : ℂ) * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ u in (-R)..R, (Real.exp (σ₁ * t) * C_P) * ((1 + |u|) ^ 2)⁻¹ :=
          intervalIntegral.integral_mono_on (by linarith) hint_g.norm.intervalIntegrable
            ((integrable_inv_one_add_abs_sq.const_mul _).intervalIntegrable) fun u _ ↦ hpt_u u
      _ ≤ ∫ u : ℝ, (Real.exp (σ₁ * t) * C_P) * ((1 + |u|) ^ 2)⁻¹ := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          exact setIntegral_le_integral (integrable_inv_one_add_abs_sq.const_mul _)
            (Eventually.of_forall fun _ ↦ by positivity)
      _ = Real.exp (σ₁ * t) * (C_P * I_abs) := by
          rw [integral_const_mul]; dsimp [I_abs]; ring
  have htri_R : ‖∫ u in (-R)..R, g ((δ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      ‖(∫ u in (-R)..R, g ((δ : ℂ) + (u : ℂ) * Complex.I)) -
          ∫ u in (-R)..R, g ((σ₁ : ℂ) + (u : ℂ) * Complex.I)‖ +
        ‖∫ u in (-R)..R, g ((σ₁ : ℂ) + (u : ℂ) * Complex.I)‖ := by
    simpa [sub_add_cancel] using norm_add_le
      ((∫ u in (-R)..R, g ((δ : ℂ) + (u : ℂ) * Complex.I)) -
        ∫ u in (-R)..R, g ((σ₁ : ℂ) + (u : ℂ) * Complex.I))
      (∫ u in (-R)..R, g ((σ₁ : ℂ) + (u : ℂ) * Complex.I))
  linarith [htri_R, hdiff_R, hleft_R, hσ₁_tail]

private lemma tendsto_intervalIntegral_inv_sub_cexp (s₀ : ℂ) {δ t : ℝ}
    (ht : 0 < t) (hs₀ : δ < s₀.re) :
    Tendsto
      (fun R : ℝ ↦ ∫ u in (-R)..R,
        (s₀ - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹ *
          Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
  let u_fn : ℝ → ℂ := fun y ↦ (s₀ - ((δ : ℂ) + (y : ℂ) * Complex.I))⁻¹
  let u'_fn : ℝ → ℂ := fun y ↦ Complex.I * ((s₀ - ((δ : ℂ) + (y : ℂ) * Complex.I))⁻¹) ^ 2
  let v_fn : ℝ → ℂ := fun y ↦
    (Complex.I * (t : ℂ))⁻¹ * Complex.exp ((t : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I))
  let v'_fn : ℝ → ℂ := fun y ↦ Complex.exp ((t : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I))
  have hne : ∀ y : ℝ, s₀ - ((δ : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro y heq
    have hre := congrArg Complex.re heq
    simp at hre
    linarith
  have hu_deriv : ∀ y : ℝ, HasDerivAt u_fn (u'_fn y) y := by
    intro y
    have hlin : HasDerivAt (fun x : ℝ ↦ s₀ - ((δ : ℂ) + (x : ℂ) * Complex.I)) (-Complex.I) y := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      convert ((hasDerivAt_const y s₀).sub ((hasDerivAt_const y (δ : ℂ)).add
        (h1.mul_const Complex.I))) using 1
      ring
    convert hlin.inv (hne y) using 1
    dsimp [u'_fn]
    field_simp [hne y]
  have hv_deriv : ∀ y : ℝ, HasDerivAt v_fn (v'_fn y) y := by
    intro y
    have hlin : HasDerivAt (fun x : ℝ ↦ (t : ℂ) * ((δ : ℂ) + (x : ℂ) * Complex.I))
        ((t : ℂ) * Complex.I) y := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      convert ((hasDerivAt_const y (t : ℂ)).mul ((hasDerivAt_const y (δ : ℂ)).add
        (h1.mul_const Complex.I))) using 1
      ring
    have hexp := hlin.cexp
    convert hexp.const_mul ((Complex.I * (t : ℂ))⁻¹) using 1
    dsimp [v'_fn]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [Complex.I_ne_zero, htC]
  have h_ibp : ∀ R : ℝ,
      (∫ y in (-R)..R, u_fn y * v'_fn y) =
        u_fn R * v_fn R - u_fn (-R) * v_fn (-R) -
          (t : ℂ)⁻¹ * ∫ y in (-R)..R,
            (∏ _l : Fin 2, (s₀ - ((δ : ℂ) + (y : ℂ) * Complex.I))⁻¹) *
              Complex.exp ((t : ℂ) * ((δ : ℂ) + (y : ℂ) * Complex.I)) := by
    intro R
    have hu_cont : Continuous u_fn :=
      ((continuous_const.sub (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).inv₀ hne)
    have hv_cont : Continuous v_fn :=
      continuous_const.mul ((continuous_const.mul (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).cexp)
    have hu'_cont : Continuous u'_fn :=
      continuous_const.mul (hu_cont.pow 2)
    have hv'_cont : Continuous v'_fn :=
      (continuous_const.mul (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).cexp
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ hu_deriv y) (fun y _ ↦ hv_deriv y)
      (hu'_cont.intervalIntegrable (-R) R) (hv'_cont.intervalIntegrable (-R) R)
    rw [hparts]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    dsimp [u'_fn, v_fn]
    rw [Fin.prod_univ_two]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [Complex.I_ne_zero, htC]
  have h_dbl := (tendsto_intervalIntegral_prod_inv_sub_cexp (fun _ : Fin 2 ↦ s₀) ht
    (fun _ ↦ hs₀)).const_mul ((t : ℂ)⁻¹)
  simp only [mul_zero] at h_dbl
  have h_bdry : ∀ (sign : ℝ), |sign| = 1 →
      Tendsto (fun R : ℝ ↦ u_fn (sign * R) * v_fn (sign * R)) atTop (𝓝 0) := by
    intro sign hsign
    have htend0 :
        Tendsto (fun R : ℝ ↦ (R - |s₀.im|)⁻¹ * (t⁻¹ * Real.exp (δ * t))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun R : ℝ ↦ R - |s₀.im|) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-|s₀.im|) tendsto_id
      simpa using (Tendsto.inv_tendsto_atTop hsub).mul_const (t⁻¹ * Real.exp (δ * t))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend0
    filter_upwards [eventually_gt_atTop (|s₀.im| + 1)] with R hR
    rw [sub_zero, norm_mul]
    dsimp [u_fn, v_fn]
    rw [norm_inv, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_exp,
      show ((t : ℂ) * ((δ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I)).re = t * δ by simp,
      mul_comm t δ]
    have hR_sub_pos : 0 < R - |s₀.im| := by linarith
    have hden : R - |s₀.im| ≤ ‖s₀ - ((δ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I)‖ := by
      have him : |(s₀ - ((δ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I)).im| ≤
          ‖s₀ - ((δ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
      have him_eq : (s₀ - ((δ : ℂ) + ((sign * R : ℝ) : ℂ) * Complex.I)).im =
          s₀.im - sign * R := by simp
      rw [him_eq, abs_sub_comm] at him
      have htri : |sign * R| - |s₀.im| ≤ |sign * R - s₀.im| :=
        abs_sub_abs_le_abs_sub (sign * R) s₀.im
      have hsr : |sign * R| = R := by
        rw [abs_mul, hsign, one_mul, abs_of_pos (by linarith [abs_nonneg s₀.im])]
      linarith
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hR_sub_pos hden) (by positivity)
  have h1 := h_bdry 1 (abs_of_pos zero_lt_one)
  have h2 := h_bdry (-1) (by norm_num)
  simp only [one_mul, neg_one_mul] at h1 h2
  have h_tot := (h1.sub h2).sub h_dbl
  simp only [sub_zero] at h_tot
  refine h_tot.congr fun R ↦ (h_ibp R).symm

/-- Symmetric vertical contour integrals of rational pole-prefix products vanish as $R \to +\infty$
for $t > 0$ when all poles lie strictly to the right of the vertical line $\mathrm{Re}\,z = \delta$.
-/
theorem tendsto_intervalIntegral_polePrefix_cexp {k : ℕ} (s : Fin (k + 1) → ℂ)
    {δ t : ℝ} (ht : 0 < t) (hs : ∀ l : Fin (k + 1), δ < (s l).re) :
    Tendsto
      (fun R : ℝ ↦ ∫ u in (-R)..R,
        (∏ l : Fin (k + 1), (s l - ((δ : ℂ) + (u : ℂ) * Complex.I))⁻¹) *
          Complex.exp ((t : ℂ) * ((δ : ℂ) + (u : ℂ) * Complex.I)))
      atTop (𝓝 0) := by
  cases k with
  | zero =>
    simpa [Fin.prod_univ_one] using tendsto_intervalIntegral_inv_sub_cexp (s 0) ht (hs 0)
  | succ k =>
    exact tendsto_intervalIntegral_prod_inv_sub_cexp s ht hs

end ContourVanishing

end Papers.arxiv_2408_07691

end
