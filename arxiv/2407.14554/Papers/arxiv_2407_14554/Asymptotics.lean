module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vilma D'Souza, Shantha Kumari Kurumujji,
   Arjun K. Rathie, "On the Distributions of Product and Quotient of two Independent
   $\hat{I}$-function variates", arXiv:2407.14554v1, https://arxiv.org/abs/2407.14554.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14554.VerticalBounds

import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Leading-Term Power Asymptotics for $\hat{I}$-Functions (Section 1, `main.tex:94–96`)

This module formalizes the small-argument and large-argument power-law asymptotics stated in
Section 1 of D'Souza, Kurumujji, and Rathie (`arXiv:2407.14554v1`, lines 94–96):

1. `Papers.«arxiv-2407.14554».hatIFunction_small_zero_asymptotic`: when $j_0 < m$ yields a
   strictly minimal simple pole $\alpha_0 = b_{j_0} / f_{j_0}$ of $\Gamma(b_j - f_j s)$,
   $$\frac{\hat{I}_{p,q}^{m,n}[x \mid P]}{x^{\alpha_0}} \longrightarrow \kappa_0
     \quad \text{as } x \to 0^+.$$
2. `Papers.«arxiv-2407.14554».hatIFunction_large_infty_asymptotic`: when $j_0 < n$ yields a
   strictly maximal simple pole $\beta_0 = (a_{j_0} - 1) / e_{j_0}$ of $\Gamma(1 - a_j + e_j s)$,
   $$\frac{\hat{I}_{p,q}^{m,n}[x \mid P]}{x^{\beta_0}} \longrightarrow \kappa_\infty
     \quad \text{as } x \to +\infty.$$
-/

@[expose] public section

open Complex Real Filter Set Topology MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2407_14554

section Asymptotics

private lemma integrable_exp_neg_mul_abs_asymp {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (u₀ : ℂ)
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) u₀) :
    DifferentiableAt ℂ (fun u ↦ ∏ i ∈ s, f i u) u₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    have hfun : (fun u ↦ ∏ i ∈ insert a s, f i u) = fun u ↦ f a u * ∏ i ∈ s, f i u := by
      ext u; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma log_mul_le_linear {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → A * Real.log (2 + r) ≤ η * r + C := by
  let K : ℝ := A / η + 1
  have hK : 1 ≤ K := by dsimp only [K]; linarith [div_nonneg hA hη.le]
  have hK_pos : 0 < K := by linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  refine ⟨A * Real.log K + 2 * η, by positivity, fun r hr ↦ ?_⟩
  have hlog : Real.log (2 + r) ≤ Real.log K + (2 + r) / K := by
    have hdiv : 2 + r = K * ((2 + r) / K) := (mul_div_cancel₀ (2 + r) hK_pos.ne').symm
    have hsub := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 2 + r) hK_pos)
    have hlog_eq : Real.log (2 + r) = Real.log K + Real.log ((2 + r) / K) := by
      rw [← Real.log_mul hK_pos.ne' (by positivity), ← hdiv]
    linarith
  have hAK : A / K ≤ η := by
    rw [div_le_iff₀ hK_pos]
    dsimp only [K]
    calc A = η * (A / η) := by field_simp [hη.ne']
      _ ≤ η * (A / η + 1) := by linarith
  calc A * Real.log (2 + r) ≤ A * (Real.log K + (2 + r) / K) :=
        mul_le_mul_of_nonneg_left hlog hA
    _ = (A / K) * r + (A * Real.log K + 2 * (A / K)) := by ring
    _ ≤ η * r + (A * Real.log K + 2 * η) := by nlinarith

private lemma verticalIntegrable_mul_cpow {f : ℂ → ℂ} {c x : ℝ}
    (hf : Complex.VerticalIntegrable f c) (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
      f ((c : ℂ) + (t : ℂ) * Complex.I)) volume := by
  refine (hf.norm.const_mul (x ^ (-c))).mono' ?_ (.of_forall fun t ↦ ?_)
  · exact ((continuous_const.cpow (by fun_prop)
      (fun _ ↦ Complex.ofReal_mem_slitPlane.mpr hx)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp

private lemma mellinInv_Gamma_shift {c : ℝ} {α : ℂ} (hc : 0 < c + α.re) {x : ℝ} (hx : 0 < x) :
    mellinInv c (fun u : ℂ ↦ Complex.Gamma (u + α)) x = (x : ℂ) ^ α * Real.exp (-x) := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  simp only [mellinInv, real_smul, smul_eq_mul]
  have hfn : (fun y : ℝ ↦
      (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) *
        Complex.Gamma ((c : ℂ) + (y : ℂ) * Complex.I + α)) =
      fun y : ℝ ↦ (x : ℂ) ^ α *
        ((x : ℂ) ^ (-(((c + α.re : ℝ) : ℂ) + ((y + α.im : ℝ) : ℂ) * Complex.I)) *
          Complex.Gamma (((c + α.re : ℝ) : ℂ) + ((y + α.im : ℝ) : ℂ) * Complex.I)) := by
    ext y
    have harg : (c : ℂ) + (y : ℂ) * Complex.I + α =
        ((c + α.re : ℝ) : ℂ) + ((y + α.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hpow : (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) =
        (x : ℂ) ^ α * (x : ℂ) ^ (-(((c + α.re : ℝ) : ℂ) + ((y + α.im : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.cpow_add _ _ hx_ne]
      congr 1
      apply Complex.ext <;> simp
    rw [harg, hpow, mul_assoc]
  rw [hfn, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add_right_eq_self
      (fun t : ℝ ↦ (x : ℂ) ^ (-(((c + α.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.Gamma (((c + α.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) α.im]
  have hG := Complex.mellinInv_Gamma hc hx
  simp only [mellinInv, real_smul, smul_eq_mul] at hG
  calc ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((x : ℂ) ^ α *
        ∫ t : ℝ, (x : ℂ) ^ (-(((c + α.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.Gamma (((c + α.re : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      = (x : ℂ) ^ α * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ, (x : ℂ) ^ (-(((c + α.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
            Complex.Gamma (((c + α.re : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by ring
    _ = (x : ℂ) ^ α * Real.exp (-x) := by rw [hG]

/-- **Section 1 small-$x$ power asymptotic (`main.tex:94`)**: when `j₀ < m` gives the strictly
minimal simple pole $\alpha_0 = b_{j_0} / f_{j_0}$ of $\Gamma(b_j - f_j s)$ (avoiding upper poles
and denominator branch cuts),
$$\frac{\hat{I}_{p,q}^{m,n}[x \mid P]}{x^{\alpha_0}} \longrightarrow
  \frac{\prod_{j < m, j \ne j_0} \Gamma(b_j - f_j \alpha_0)
    \prod_{j < n} \Gamma(1 - a_j + e_j \alpha_0)}
  {f_{j_0} \prod_{j \ge m} \Gamma^{B_j}(1 - b_j + f_j \alpha_0)
    \prod_{j \ge n} \Gamma^{A_j}(a_j - e_j \alpha_0)}
  \quad \text{as } x \to 0^+.$$ -/
theorem hatIFunction_small_zero_asymptotic {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) (hdelta : 0 < P.delta) {c : ℝ} (hc : P.IsValidAbscissa c)
    (j₀ : Fin q) (hj₀ : j₀.val < m)
    (hmin : ∀ j : Fin q, j.val < m → j ≠ j₀ →
      (P.b j₀ / (P.f j₀ : ℂ)).re < (P.b j / (P.f j : ℂ)).re)
    (hupper : ∀ j : Fin p, j.val < n →
      -(P.b j₀ / (P.f j₀ : ℂ)).re < (1 - (P.a j).re) / P.e j)
    (hden_b : ∀ j : Fin q, m ≤ j.val →
      P.B j = 1 ∨ -(P.b j₀ / (P.f j₀ : ℂ)).re < (1 - (P.b j).re) / P.f j)
    (hden_a : ∀ j : Fin p, n ≤ j.val →
      P.A j = 1 ∨ -(P.a j).re / P.e j < -(P.b j₀ / (P.f j₀ : ℂ)).re) :
    let α₀ : ℂ := P.b j₀ / (P.f j₀ : ℂ)
    let κ₀ : ℂ :=
      ((∏ j ∈ (Finset.univ.filter (fun j : Fin q ↦ j.val < m)).erase j₀,
          Complex.Gamma (P.b j - (P.f j : ℂ) * α₀)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
          Complex.Gamma (1 - P.a j + (P.e j : ℂ) * α₀))) /
      ((P.f j₀ : ℂ) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
          gammaPow (P.B j) (1 - P.b j + (P.f j : ℂ) * α₀)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
          gammaPow (P.A j) (P.a j - (P.e j : ℂ) * α₀)))
    Tendsto (fun x : ℝ ↦ hatIFunction P c x / (x : ℂ) ^ α₀) (𝓝[>] (0 : ℝ)) (𝓝 κ₀) := by
  classical
  intro α₀ κ₀
  let u₀ : ℂ := -α₀
  have hfj₀ : 0 < P.f j₀ := P.hf j₀
  have hfj₀_c : (P.f j₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfj₀.ne'
  have hα₀_re : α₀.re = (P.b j₀).re / P.f j₀ := by
    dsimp only [α₀]; rw [Complex.div_ofReal_re]
  have hu₀_re : u₀.re = -(P.b j₀).re / P.f j₀ := by
    simp only [u₀, neg_re, hα₀_re, neg_div]
  have hu₀_lt_c : u₀.re < c := by rw [hu₀_re]; exact hc.1 j₀ hj₀
  let S_m' : Finset (Fin q) := (Finset.univ.filter (fun j : Fin q ↦ j.val < m)).erase j₀
  let lo_set : Finset ℝ :=
    {u₀.re - min 1 (1 / P.f j₀)} ∪
    S_m'.image (fun j ↦ -(P.b j).re / P.f j) ∪
    (Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val ∧ P.A j ≠ 1)).image
      (fun j ↦ -(P.a j).re / P.e j)
  let hi_set : Finset ℝ :=
    (Finset.univ.filter (fun j : Fin p ↦ j.val < n)).image (fun j ↦ (1 - (P.a j).re) / P.e j) ∪
    (Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val ∧ P.B j ≠ 1)).image
      (fun j ↦ (1 - (P.b j).re) / P.f j)
  have hlo_lt : ∀ r ∈ lo_set, r < min c u₀.re := by
    intro r hr
    simp only [lo_set, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, S_m', Finset.mem_erase] at hr
    rcases hr with (rfl | ⟨j, ⟨hne, hj⟩, rfl⟩) | ⟨j, ⟨hj, hA⟩, rfl⟩
    · have hpos : 0 < min 1 (1 / P.f j₀) := lt_min zero_lt_one (one_div_pos.mpr hfj₀)
      exact lt_min (by linarith) (by linarith)
    · have hmj := hmin j hj hne
      rw [Complex.div_ofReal_re, Complex.div_ofReal_re] at hmj
      have hlt_u' : -(P.b j).re / P.f j < u₀.re := by
        rw [hu₀_re, neg_div, neg_div]
        exact neg_lt_neg hmj
      exact lt_min (hc.1 j hj) hlt_u'
    · exact lt_min ((hc.2.2.2 j hj).resolve_left hA)
        (by rw [show u₀.re = -α₀.re by rfl]; exact (hden_a j hj).resolve_left hA)
  have hhi_gt : ∀ r ∈ hi_set, max c u₀.re < r := by
    intro r hr
    simp only [hi_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hr
    rcases hr with ⟨j, hj, rfl⟩ | ⟨j, ⟨hj, hB⟩, rfl⟩
    · exact max_lt (hc.2.1 j hj) (by rw [show u₀.re = -α₀.re by rfl]; exact hupper j hj)
    · exact max_lt ((hc.2.2.1 j hj).resolve_left hB)
        (by rw [show u₀.re = -α₀.re by rfl]; exact (hden_b j hj).resolve_left hB)
  have hlo_ne : lo_set.Nonempty := ⟨u₀.re - min 1 (1 / P.f j₀), by simp [lo_set]⟩
  let a' : ℝ := (lo_set.max' hlo_ne + min c u₀.re) / 2
  let b' : ℝ := if h : hi_set.Nonempty then (max c u₀.re + hi_set.min' h) / 2 else max c u₀.re + 1
  have ha' : a' < min c u₀.re := by
    dsimp only [a']; linarith [hlo_lt _ (lo_set.max'_mem hlo_ne)]
  have hb' : max c u₀.re < b' := by
    dsimp only [b']; split_ifs with h
    · linarith [hhi_gt _ (hi_set.min'_mem h)]
    · linarith
  have ha'_lt : lo_set.max' hlo_ne < a' := by
    dsimp only [a']
    linarith [hlo_lt _ (lo_set.max'_mem hlo_ne)]
  have ha'_step : u₀.re - min 1 (1 / P.f j₀) < a' :=
    lt_of_le_of_lt (Finset.le_max' lo_set _ (by simp [lo_set])) ha'_lt
  let H : ℂ → ℂ := fun u ↦
    ((Complex.Gamma ((P.f j₀ : ℂ) * (u - u₀) + 1) / (P.f j₀ : ℂ)) *
      (∏ j ∈ S_m', Complex.Gamma (P.b j + (P.f j : ℂ) * u)) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
        Complex.Gamma (1 - P.a j - (P.e j : ℂ) * u))) /
    ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
        gammaPow (P.B j) (1 - P.b j - (P.f j : ℂ) * u)) *
      (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
        gammaPow (P.A j) (P.a j + (P.e j : ℂ) * u)))
  have hH_diff : DifferentiableOn ℂ H {u : ℂ | a' < u.re ∧ u.re < b'} := by
    intro u hu
    have hre_step : 0 < ((P.f j₀ : ℂ) * (u - u₀) + 1).re := by
      simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re, one_re]
      have hmin_le : u₀.re - 1 / P.f j₀ < a' :=
        lt_of_le_of_lt (by linarith [min_le_right (1 : ℝ) (1 / P.f j₀)]) ha'_step
      have h2 := (lt_div_iff₀ hfj₀).mp (by linarith : u₀.re - a' < 1 / P.f j₀)
      nlinarith [hu.1]
    have hpole0 : ∀ k : ℕ, (P.f j₀ : ℂ) * (u - u₀) + 1 ≠ -(k : ℂ) := by
      intro k hk
      have h := congrArg Complex.re hk
      simp only [neg_re, natCast_re] at h
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hH_eq : H = fun u : ℂ ↦
        ((Complex.Gamma ((P.f j₀ : ℂ) * (u - u₀) + 1) / (P.f j₀ : ℂ)) *
          (∏ j ∈ S_m', Complex.Gamma (P.b j + (P.f j : ℂ) * u)) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
            Complex.Gamma (1 - P.a j - (P.e j : ℂ) * u))) *
        ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
            (gammaPow (P.B j) (1 - P.b j - (P.f j : ℂ) * u))⁻¹) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
            (gammaPow (P.A j) (P.a j + (P.e j : ℂ) * u))⁻¹)) := by
      ext v; dsimp only [H]
      rw [div_eq_mul_inv, mul_inv, Finset.prod_inv_distrib, Finset.prod_inv_distrib]
    rw [hH_eq]
    refine ((((((Complex.differentiableAt_Gamma ((P.f j₀ : ℂ) * (u - u₀) + 1) hpole0).comp u
          (by fun_prop)).div_const _).mul
        (differentiableAt_finset_prod _ _ u fun j hj ↦ ?_)).mul
        (differentiableAt_finset_prod _ _ u fun j hj ↦ ?_)).mul
        ((differentiableAt_finset_prod _ _ u fun j hj ↦ ?_).mul
          (differentiableAt_finset_prod _ _ u fun j hj ↦ ?_))).differentiableWithinAt
    · have hmem : -(P.b j).re / P.f j ∈ lo_set := by
        simp only [lo_set, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
      have hle := Finset.le_max' lo_set _ hmem
      have hgt : -(P.b j).re / P.f j < u.re := by linarith [ha'_lt, hu.1]
      rw [div_lt_iff₀ (P.hf j)] at hgt
      refine (Complex.differentiableAt_Gamma (P.b j + (P.f j : ℂ) * u) fun k hk ↦ ?_).comp u
        (by fun_prop)
      have h := congrArg Complex.re hk
      simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, neg_re, natCast_re] at h
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · have hmem : (1 - (P.a j).re) / P.e j ∈ hi_set := by
        simp only [hi_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]; exact Or.inl ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩
      have hne : hi_set.Nonempty := ⟨_, hmem⟩
      have hge := Finset.min'_le hi_set _ hmem
      have hb'_eq : b' = (max c u₀.re + hi_set.min' hne) / 2 := by simp only [b', hne, ↓reduceDIte]
      have hlt : u.re < (1 - (P.a j).re) / P.e j := by
        linarith [hhi_gt _ (hi_set.min'_mem hne), hu.2]
      rw [lt_div_iff₀ (P.he j)] at hlt
      refine (Complex.differentiableAt_Gamma (1 - P.a j - (P.e j : ℂ) * u) fun k hk ↦ ?_).comp u
        (by fun_prop)
      have h := congrArg Complex.re hk
      simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, neg_re,
        natCast_re] at h
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · by_cases hB : P.B j = 1
      · simp only [hB, gammaPow_one]
        exact DifferentiableAt.comp (g := fun z : ℂ ↦ (Complex.Gamma z)⁻¹)
          (f := fun u : ℂ ↦ 1 - P.b j - (P.f j : ℂ) * u) u
          (Complex.differentiable_one_div_Gamma _) (by fun_prop)
      · have hmem : (1 - (P.b j).re) / P.f j ∈ hi_set := by
          simp only [hi_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]; exact Or.inr ⟨j, ⟨(Finset.mem_filter.mp hj).2, hB⟩, rfl⟩
        have hne : hi_set.Nonempty := ⟨_, hmem⟩
        have hge := Finset.min'_le hi_set _ hmem
        have hb'_eq : b' = (max c u₀.re + hi_set.min' hne) / 2 := by
          simp only [b', hne, ↓reduceDIte]
        have hlt : u.re < (1 - (P.b j).re) / P.f j := by
          linarith [hhi_gt _ (hi_set.min'_mem hne), hu.2]
        rw [lt_div_iff₀ (P.hf j)] at hlt
        have hslit : 1 - P.b j - (P.f j : ℂ) * u ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; left
          simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; linarith
        exact (DifferentiableAt.comp (g := gammaPow (P.B j))
          (f := fun u : ℂ ↦ 1 - P.b j - (P.f j : ℂ) * u) u
          ((differentiableOn_gammaPow _).differentiableAt
            (Complex.isOpen_slitPlane.mem_nhds hslit))
          (by fun_prop)).inv (gammaPow_ne_zero hslit)
    · by_cases hA : P.A j = 1
      · simp only [hA, gammaPow_one]
        exact DifferentiableAt.comp (g := fun z : ℂ ↦ (Complex.Gamma z)⁻¹)
          (f := fun u : ℂ ↦ P.a j + (P.e j : ℂ) * u) u
          (Complex.differentiable_one_div_Gamma _) (by fun_prop)
      · have hmem : -(P.a j).re / P.e j ∈ lo_set := by
          simp only [lo_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]; exact Or.inr ⟨j, ⟨(Finset.mem_filter.mp hj).2, hA⟩, rfl⟩
        have hle := Finset.le_max' lo_set _ hmem
        have hgt : -(P.a j).re / P.e j < u.re := by linarith [ha'_lt, hu.1]
        rw [div_lt_iff₀ (P.he j)] at hgt
        have hslit : P.a j + (P.e j : ℂ) * u ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; left
          simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; linarith
        exact (DifferentiableAt.comp (g := gammaPow (P.A j))
          (f := fun u : ℂ ↦ P.a j + (P.e j : ℂ) * u) u
          ((differentiableOn_gammaPow _).differentiableAt
            (Complex.isOpen_slitPlane.mem_nhds hslit))
          (by fun_prop)).inv (gammaPow_ne_zero hslit)
  have hH_u₀ : H u₀ = κ₀ := by
    dsimp only [H, κ₀, S_m']
    have harg0 : (P.f j₀ : ℂ) * (u₀ - u₀) + 1 = 1 := by ring
    have hb_eq : ∀ j : Fin q, P.b j + (P.f j : ℂ) * u₀ = P.b j - (P.f j : ℂ) * α₀ := fun j ↦ by
      dsimp only [u₀]; ring
    have ha_eq : ∀ j : Fin p, 1 - P.a j - (P.e j : ℂ) * u₀ = 1 - P.a j + (P.e j : ℂ) * α₀ :=
      fun j ↦ by dsimp only [u₀]; ring
    have hb'_eq : ∀ j : Fin q, 1 - P.b j - (P.f j : ℂ) * u₀ = 1 - P.b j + (P.f j : ℂ) * α₀ :=
      fun j ↦ by dsimp only [u₀]; ring
    have ha'_eq : ∀ j : Fin p, P.a j + (P.e j : ℂ) * u₀ = P.a j - (P.e j : ℂ) * α₀ := fun j ↦ by
      dsimp only [u₀]; ring
    simp only [harg0, Complex.Gamma_one, one_div, hb_eq, ha_eq, hb'_eq, ha'_eq]
    ring
  have hH_div : ∀ u : ℂ, u ≠ u₀ → H u / (u - u₀) = hatIKernel P (-u) := by
    intro u hu
    have hsub_ne : u - u₀ ≠ 0 := sub_ne_zero.mpr hu
    have hprod_ne : (P.f j₀ : ℂ) * (u - u₀) ≠ 0 := mul_ne_zero hfj₀_c hsub_ne
    have hG1 := Complex.Gamma_add_one ((P.f j₀ : ℂ) * (u - u₀)) hprod_ne
    have harg_b : (P.f j₀ : ℂ) * (u - u₀) = P.b j₀ + (P.f j₀ : ℂ) * u := by
      dsimp only [u₀, α₀]; field_simp [hfj₀_c]; ring
    have hfac0 : Complex.Gamma ((P.f j₀ : ℂ) * (u - u₀) + 1) / (P.f j₀ : ℂ) / (u - u₀) =
        Complex.Gamma (P.b j₀ + (P.f j₀ : ℂ) * u) := by
      rw [hG1, div_div, mul_div_cancel_left₀ _ hprod_ne, harg_b]
    have hj₀_mem : j₀ ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
    have hprod_b : Complex.Gamma (P.b j₀ + (P.f j₀ : ℂ) * u) *
        (∏ j ∈ S_m', Complex.Gamma (P.b j + (P.f j : ℂ) * u)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
          Complex.Gamma (P.b j + (P.f j : ℂ) * u) :=
      Finset.mul_prod_erase (Finset.univ.filter (fun j : Fin q ↦ j.val < m))
        (fun j : Fin q ↦ Complex.Gamma (P.b j + (P.f j : ℂ) * u)) hj₀_mem
    dsimp only [H]
    rw [hatIKernel_neg]
    calc ((Complex.Gamma ((P.f j₀ : ℂ) * (u - u₀) + 1) / (P.f j₀ : ℂ)) *
            (∏ j ∈ S_m', Complex.Gamma (P.b j + (P.f j : ℂ) * u)) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
              Complex.Gamma (1 - P.a j - (P.e j : ℂ) * u))) /
          ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
              gammaPow (P.B j) (1 - P.b j - (P.f j : ℂ) * u)) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
              gammaPow (P.A j) (P.a j + (P.e j : ℂ) * u))) / (u - u₀)
        = (((Complex.Gamma ((P.f j₀ : ℂ) * (u - u₀) + 1) / (P.f j₀ : ℂ) / (u - u₀)) *
              (∏ j ∈ S_m', Complex.Gamma (P.b j + (P.f j : ℂ) * u))) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
              Complex.Gamma (1 - P.a j - (P.e j : ℂ) * u))) /
          ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
              gammaPow (P.B j) (1 - P.b j - (P.f j : ℂ) * u)) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
              gammaPow (P.A j) (P.a j + (P.e j : ℂ) * u))) := by ring
      _ = _ := by rw [hfac0, hprod_b]
  let G : ℂ → ℂ := fun u ↦ H u - κ₀ * Complex.Gamma (u - u₀ + 1)
  let ψ : ℂ → ℂ := dslope G u₀
  have hG_u₀ : G u₀ = 0 := by simp [G, hH_u₀]
  have hG_diff : DifferentiableOn ℂ G {u : ℂ | a' < u.re ∧ u.re < b'} := by
    refine hH_diff.sub (DifferentiableOn.const_mul (fun u hu ↦ ?_) κ₀)
    refine (DifferentiableAt.comp (g := Complex.Gamma)
      (f := fun u : ℂ ↦ u - u₀ + 1) u
      (Complex.differentiableAt_Gamma (u - u₀ + 1) fun k hk ↦ ?_)
      (by fun_prop)).differentiableWithinAt
    have h := congrArg Complex.re hk
    simp only [add_re, sub_re, one_re, neg_re, natCast_re] at h
    have hmin_le : u₀.re - 1 < a' :=
      lt_of_le_of_lt (by linarith [min_le_left (1 : ℝ) (1 / P.f j₀)]) ha'_step
    linarith [hu.1, Nat.cast_nonneg (α := ℝ) k]
  have hstrip_open : IsOpen {u : ℂ | a' < u.re ∧ u.re < b'} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hu₀_mem_strip : u₀ ∈ {u : ℂ | a' < u.re ∧ u.re < b'} :=
    ⟨ha'.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hb'⟩
  have hψ_diff : DifferentiableOn ℂ ψ {u : ℂ | a' < u.re ∧ u.re < b'} :=
    (Complex.differentiableOn_dslope (hstrip_open.mem_nhds hu₀_mem_strip)).mpr hG_diff
  have hψ_eq : ∀ u : ℂ, u ≠ u₀ → ψ u = hatIKernel P (-u) - κ₀ * Complex.Gamma (u - u₀) := by
    intro u hu
    dsimp only [ψ]
    rw [dslope_of_ne _ hu, slope_def_field, hG_u₀, sub_zero]
    dsimp only [G]
    rw [sub_div, hH_div u hu, mul_div_assoc, Complex.Gamma_add_one (u - u₀) (sub_ne_zero.mpr hu),
      mul_div_cancel_left₀ (Complex.Gamma (u - u₀)) (sub_ne_zero.mpr hu)]
  let c' : ℝ := (a' + u₀.re) / 2
  have ha'_c' : a' < c' := by dsimp only [c']; linarith [ha'.trans_le (min_le_right _ _)]
  have hc'_u₀ : c' < u₀.re := by dsimp only [c']; linarith [ha'.trans_le (min_le_right _ _)]
  have hc'_le_c : c' ≤ c := (hc'_u₀.trans hu₀_lt_c).le
  have hψ_exp : ∃ M_ψ > 0, ∀ σ ∈ Icc c' c, ∀ t : ℝ,
      ‖ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        M_ψ * Real.exp (-min (Real.pi * P.delta / 4) (Real.pi / 4) * |t|) := by
    have hb_num : ∀ j : Fin q, ∃ T₀ C_log C₀ : ℝ, 0 ≤ T₀ ∧ 0 ≤ C_log ∧ 0 ≤ C₀ ∧
        ∀ σ ∈ Icc c' c, ∀ t : ℝ, T₀ ≤ |t| →
          let w : ℂ := P.b j + (P.f j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)
          w ∈ Complex.slitPlane ∧
          abs (Real.log ‖Complex.Gamma w‖ + (Real.pi / 2) * P.f j * |t|) ≤
            C_log * Real.log (2 + |t|) + C₀ :=
      fun j ↦ log_norm_Gamma_affine_bound (P.b j) (P.hf j) hc'_le_c
    have ha_num : ∀ j : Fin p, ∃ T₀ C_log C₀ : ℝ, 0 ≤ T₀ ∧ 0 ≤ C_log ∧ 0 ≤ C₀ ∧
        ∀ σ ∈ Icc c' c, ∀ t : ℝ, T₀ ≤ |t| →
          let w : ℂ := (1 - P.a j) - (P.e j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)
          w ∈ Complex.slitPlane ∧
          abs (Real.log ‖Complex.Gamma w‖ + (Real.pi / 2) * P.e j * |t|) ≤
            C_log * Real.log (2 + |t|) + C₀ :=
      fun j ↦ log_norm_Gamma_neg_affine_bound (1 - P.a j) (P.he j) hc'_le_c
    have hb_den : ∀ j : Fin q, ∃ T₀ C_log C₀ : ℝ, 0 ≤ T₀ ∧ 0 ≤ C_log ∧ 0 ≤ C₀ ∧
        ∀ σ ∈ Icc c' c, ∀ t : ℝ, T₀ ≤ |t| →
          let w : ℂ := (1 - P.b j) - (P.f j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)
          w ∈ Complex.slitPlane ∧
          abs (Real.log ‖Complex.Gamma w‖ + (Real.pi / 2) * P.f j * |t|) ≤
            C_log * Real.log (2 + |t|) + C₀ :=
      fun j ↦ log_norm_Gamma_neg_affine_bound (1 - P.b j) (P.hf j) hc'_le_c
    have ha_den : ∀ j : Fin p, ∃ T₀ C_log C₀ : ℝ, 0 ≤ T₀ ∧ 0 ≤ C_log ∧ 0 ≤ C₀ ∧
        ∀ σ ∈ Icc c' c, ∀ t : ℝ, T₀ ≤ |t| →
          let w : ℂ := P.a j + (P.e j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)
          w ∈ Complex.slitPlane ∧
          abs (Real.log ‖Complex.Gamma w‖ + (Real.pi / 2) * P.e j * |t|) ≤
            C_log * Real.log (2 + |t|) + C₀ :=
      fun j ↦ log_norm_Gamma_affine_bound (P.a j) (P.he j) hc'_le_c
    obtain ⟨Tg, Cg_l, Cg_0, hTg, hCg_l, hCg_0, hg_bd⟩ :=
      log_norm_Gamma_affine_bound (-u₀) zero_lt_one hc'_le_c
    choose Tb_n Cb_nl Cb_n0 hTb_n hCb_nl hCb_n0 hb_n using hb_num
    choose Ta_n Ca_nl Ca_n0 hTa_n hCa_nl hCa_n0 ha_n using ha_num
    choose Tb_d Cb_dl Cb_d0 hTb_d hCb_dl hCb_d0 hb_d using hb_den
    choose Ta_d Ca_dl Ca_d0 hTa_d hCa_dl hCa_d0 ha_d using ha_den
    let T_all : ℝ :=
      (∑ i : Fin q, (Tb_n i + Tb_d i)) +
      (∑ i : Fin p, (Ta_n i + Ta_d i)) + Tg + |u₀.im| + 1
    have hT_all : 0 ≤ T_all := by
      dsimp only [T_all]
      have h1 := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ add_nonneg (hTb_n i) (hTb_d i)
      have h2 := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ add_nonneg (hTa_n i) (hTa_d i)
      positivity
    let C_log_tot : ℝ :=
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m), Cb_nl j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n), Ca_nl j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val), P.B j * Cb_dl j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val), P.A j * Ca_dl j)
    have hC_log_tot : 0 ≤ C_log_tot := by
      dsimp only [C_log_tot]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
      · exact Finset.sum_nonneg fun j _ ↦ hCb_nl j
      · exact Finset.sum_nonneg fun j _ ↦ hCa_nl j
      · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.hB j).le (hCb_dl j)
      · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.hA j).le (hCa_dl j)
    let C_0_tot : ℝ :=
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m), Cb_n0 j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n), Ca_n0 j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val), P.B j * Cb_d0 j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val), P.A j * Ca_d0 j)
    have hC_0_tot : 0 ≤ C_0_tot := by
      dsimp only [C_0_tot]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
      · exact Finset.sum_nonneg fun j _ ↦ hCb_n0 j
      · exact Finset.sum_nonneg fun j _ ↦ hCa_n0 j
      · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.hB j).le (hCb_d0 j)
      · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.hA j).le (hCa_d0 j)
    let η₁ : ℝ := Real.pi * P.delta / 4
    have hη₁ : 0 < η₁ := by dsimp only [η₁]; positivity
    let η₂ : ℝ := Real.pi / 4
    have hη₂ : 0 < η₂ := by dsimp only [η₂]; positivity
    let η_ψ : ℝ := min η₁ η₂
    obtain ⟨C_lin₁, _, hlog_lin₁⟩ := log_mul_le_linear hC_log_tot hη₁
    obtain ⟨C_lin₂, _, hlog_lin₂⟩ := log_mul_le_linear hCg_l hη₂
    let f_box : ℝ × ℝ → ℝ := fun q_pt ↦
      ‖ψ ((q_pt.1 : ℂ) + (q_pt.2 : ℂ) * Complex.I)‖ * Real.exp (η_ψ * |q_pt.2|)
    have hf_cont : ContinuousOn f_box (Icc c' c ×ˢ Icc (-T_all) T_all) := by
      rintro ⟨σ, t⟩ ⟨hσ, _⟩
      have hmem_s : (σ : ℂ) + (t : ℂ) * Complex.I ∈ {u : ℂ | a' < u.re ∧ u.re < b'} := by
        simp only [mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]
        exact ⟨ha'_c'.trans_le hσ.1, hσ.2.trans_lt ((le_max_left _ _).trans_lt hb')⟩
      have hdiff : ContinuousAt (fun q_pt : ℝ × ℝ ↦ ψ ((q_pt.1 : ℂ) + (q_pt.2 : ℂ) * Complex.I))
          (σ, t) :=
        ContinuousAt.comp (g := ψ) (f := fun q_pt : ℝ × ℝ ↦ (q_pt.1 : ℂ) + (q_pt.2 : ℂ) * Complex.I)
          (hψ_diff.differentiableAt (hstrip_open.mem_nhds hmem_s)).continuousAt (by fun_prop)
      exact (hdiff.norm.mul (by fun_prop : ContinuousAt
        (fun q_pt : ℝ × ℝ ↦ Real.exp (η_ψ * |q_pt.2|)) (σ, t))).continuousWithinAt
    have hbox_compact : IsCompact (Icc c' c ×ˢ Icc (-T_all) T_all) :=
      isCompact_Icc.prod isCompact_Icc
    have hbox_ne : (Icc c' c ×ˢ Icc (-T_all) T_all).Nonempty :=
      ⟨⟨c', 0⟩, ⟨left_mem_Icc.mpr hc'_le_c, ⟨by linarith, hT_all⟩⟩⟩
    obtain ⟨q_max, _, hq_max⟩ := hbox_compact.exists_isMaxOn hbox_ne hf_cont
    let M_box : ℝ := max (f_box q_max) 1
    let M_tail : ℝ := Real.exp (C_lin₁ + C_0_tot) + ‖κ₀‖ * Real.exp (C_lin₂ + Cg_0)
    refine ⟨max M_box M_tail, lt_max_of_lt_left (lt_max_of_lt_right zero_lt_one), fun σ hσ t ↦ ?_⟩
    by_cases ht_small : |t| ≤ T_all
    · have hmem : (σ, t) ∈ Icc c' c ×ˢ Icc (-T_all) T_all := ⟨hσ, abs_le.mp ht_small⟩
      have h2 : f_box (σ, t) ≤ max M_box M_tail :=
        ((hq_max hmem).trans (le_max_left _ _)).trans (le_max_left _ _)
      calc ‖ψ ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          = f_box (σ, t) * Real.exp (-η_ψ * |t|) := by
            dsimp only [f_box]
            rw [mul_assoc, ← Real.exp_add, show η_ψ * |t| + -η_ψ * |t| = 0 by ring,
              Real.exp_zero, mul_one]
        _ ≤ max M_box M_tail * Real.exp (-η_ψ * |t|) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    · push Not at ht_small
      have hsum_q : 0 ≤ ∑ i : Fin q, (Tb_n i + Tb_d i) :=
        Finset.sum_nonneg fun i _ ↦ add_nonneg (hTb_n i) (hTb_d i)
      have hsum_p : 0 ≤ ∑ i : Fin p, (Ta_n i + Ta_d i) :=
        Finset.sum_nonneg fun i _ ↦ add_nonneg (hTa_n i) (hTa_d i)
      have hu_im : 0 ≤ |u₀.im| := abs_nonneg _
      have hSq_lt : ∑ i : Fin q, (Tb_n i + Tb_d i) < |t| := by
        dsimp only [T_all] at ht_small; linarith
      have hSp_lt : ∑ i : Fin p, (Ta_n i + Ta_d i) < |t| := by
        dsimp only [T_all] at ht_small; linarith
      have hTb_n_le : ∀ j : Fin q, Tb_n j ≤ |t| := fun j ↦
        ((le_add_of_nonneg_right (hTb_d j)).trans
          (Finset.single_le_sum (fun i _ ↦ add_nonneg (hTb_n i) (hTb_d i))
            (Finset.mem_univ j))).trans hSq_lt.le
      have hTa_n_le : ∀ j : Fin p, Ta_n j ≤ |t| := fun j ↦
        ((le_add_of_nonneg_right (hTa_d j)).trans
          (Finset.single_le_sum (fun i _ ↦ add_nonneg (hTa_n i) (hTa_d i))
            (Finset.mem_univ j))).trans hSp_lt.le
      have hTb_d_le : ∀ j : Fin q, Tb_d j ≤ |t| := fun j ↦
        ((le_add_of_nonneg_left (hTb_n j)).trans
          (Finset.single_le_sum (fun i _ ↦ add_nonneg (hTb_n i) (hTb_d i))
            (Finset.mem_univ j))).trans hSq_lt.le
      have hTa_d_le : ∀ j : Fin p, Ta_d j ≤ |t| := fun j ↦
        ((le_add_of_nonneg_left (hTa_n j)).trans
          (Finset.single_le_sum (fun i _ ↦ add_nonneg (hTa_n i) (hTa_d i))
            (Finset.mem_univ j))).trans hSp_lt.le
      have hTg_le : Tg ≤ |t| := by dsimp only [T_all] at ht_small; linarith [abs_nonneg u₀.im]
      let u : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
      have hu_ne : u ≠ u₀ := by
        intro heq
        have him := congrArg Complex.im heq
        simp only [u, add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one, zero_add,
          ofReal_re] at him
        rw [add_zero] at him
        have habs : |t| = |u₀.im| := congrArg abs him
        dsimp only [T_all] at ht_small; linarith
      have hker_bd : ‖hatIKernel P (-u)‖ ≤ Real.exp (C_lin₁ + C_0_tot) * Real.exp (-η₁ * |t|) := by
        have hbn_fac : ∀ j : Fin q,
            ‖Complex.Gamma (P.b j + (P.f j : ℂ) * u)‖ ≤
              Real.exp (-(Real.pi / 2) * P.f j * |t| + Cb_nl j * Real.log (2 + |t|) + Cb_n0 j) := by
          intro j
          obtain ⟨hslit, habs⟩ := hb_n j σ hσ t (hTb_n_le j)
          have hne : Complex.Gamma (P.b j + (P.f j : ℂ) * u) ≠ 0 := by
            rw [← TauCeti.exp_logGamma hslit]; exact Complex.exp_ne_zero _
          rw [← Real.exp_log (norm_pos_iff.mpr hne)]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs).2])
        have han_fac : ∀ j : Fin p,
            ‖Complex.Gamma (1 - P.a j - (P.e j : ℂ) * u)‖ ≤
              Real.exp (-(Real.pi / 2) * P.e j * |t| + Ca_nl j * Real.log (2 + |t|) + Ca_n0 j) := by
          intro j
          obtain ⟨hslit, habs⟩ := ha_n j σ hσ t (hTa_n_le j)
          have hne : Complex.Gamma (1 - P.a j - (P.e j : ℂ) * u) ≠ 0 := by
            rw [← TauCeti.exp_logGamma hslit]; exact Complex.exp_ne_zero _
          rw [← Real.exp_log (norm_pos_iff.mpr hne)]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs).2])
        have hbd_fac : ∀ j : Fin q,
            ‖(gammaPow (P.B j) (1 - P.b j - (P.f j : ℂ) * u))⁻¹‖ ≤
              Real.exp ((Real.pi / 2) * P.B j * P.f j * |t| +
                P.B j * Cb_dl j * Real.log (2 + |t|) + P.B j * Cb_d0 j) := by
          intro j
          obtain ⟨hslit, habs⟩ := hb_d j σ hσ t (hTb_d_le j)
          have hne : Complex.Gamma (1 - P.b j - (P.f j : ℂ) * u) ≠ 0 := by
            rw [← TauCeti.exp_logGamma hslit]; exact Complex.exp_ne_zero _
          rw [norm_inv, norm_gammaPow hslit, Real.rpow_def_of_pos (norm_pos_iff.mpr hne),
            ← Real.exp_neg]
          refine Real.exp_le_exp.mpr ?_
          have hlow : -(Cb_dl j * Real.log (2 + |t|) + Cb_d0 j) - (Real.pi / 2) * P.f j * |t| ≤
              Real.log ‖Complex.Gamma (1 - P.b j - (P.f j : ℂ) * u)‖ := by
            linarith [(abs_le.mp habs).1]
          have hmul := mul_le_mul_of_nonneg_left hlow (P.hB j).le
          nlinarith
        have had_fac : ∀ j : Fin p,
            ‖(gammaPow (P.A j) (P.a j + (P.e j : ℂ) * u))⁻¹‖ ≤
              Real.exp ((Real.pi / 2) * P.A j * P.e j * |t| +
                P.A j * Ca_dl j * Real.log (2 + |t|) + P.A j * Ca_d0 j) := by
          intro j
          obtain ⟨hslit, habs⟩ := ha_d j σ hσ t (hTa_d_le j)
          have hne : Complex.Gamma (P.a j + (P.e j : ℂ) * u) ≠ 0 := by
            rw [← TauCeti.exp_logGamma hslit]; exact Complex.exp_ne_zero _
          rw [norm_inv, norm_gammaPow hslit, Real.rpow_def_of_pos (norm_pos_iff.mpr hne),
            ← Real.exp_neg]
          refine Real.exp_le_exp.mpr ?_
          have hlow : -(Ca_dl j * Real.log (2 + |t|) + Ca_d0 j) - (Real.pi / 2) * P.e j * |t| ≤
              Real.log ‖Complex.Gamma (P.a j + (P.e j : ℂ) * u)‖ := by
            linarith [(abs_le.mp habs).1]
          have hmul := mul_le_mul_of_nonneg_left hlow (P.hA j).le
          nlinarith
        rw [hatIKernel_neg, norm_div, norm_mul, norm_mul, div_eq_mul_inv, mul_inv,
          norm_prod, norm_prod, norm_prod, norm_prod]
        calc ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
                ‖Complex.Gamma (P.b j + (P.f j : ℂ) * u)‖) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
                ‖Complex.Gamma (1 - P.a j - (P.e j : ℂ) * u)‖)) *
              ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
                ‖gammaPow (P.B j) (1 - P.b j - (P.f j : ℂ) * u)‖)⁻¹ *
              (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
                ‖gammaPow (P.A j) (P.a j + (P.e j : ℂ) * u)‖)⁻¹)
            ≤ ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
                Real.exp (-(Real.pi / 2) * P.f j * |t| + Cb_nl j * Real.log (2 + |t|) + Cb_n0 j)) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
                Real.exp (-(Real.pi / 2) * P.e j * |t| + Ca_nl j * Real.log (2 + |t|) + Ca_n0 j))) *
              ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
                Real.exp ((Real.pi / 2) * P.B j * P.f j * |t| +
                  P.B j * Cb_dl j * Real.log (2 + |t|) + P.B j * Cb_d0 j)) *
              (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
                Real.exp ((Real.pi / 2) * P.A j * P.e j * |t| +
                  P.A j * Ca_dl j * Real.log (2 + |t|) + P.A j * Ca_d0 j))) := by
              refine mul_le_mul
                (mul_le_mul
                  (by gcongr with j _; exact hbn_fac j)
                  (by gcongr with j _; exact han_fac j)
                  (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                  (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
                (mul_le_mul
                  (by rw [← Finset.prod_inv_distrib]; gcongr with j _
                      simpa only [norm_inv] using hbd_fac j)
                  (by rw [← Finset.prod_inv_distrib]; gcongr with j _
                      simpa only [norm_inv] using had_fac j)
                  (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
                  (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
                (mul_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
                  (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
                (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
                  (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
          _ = Real.exp (-(Real.pi / 2) * P.delta * |t| +
                C_log_tot * Real.log (2 + |t|) + C_0_tot) := by
              rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sum,
                ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1; rw [P.delta_eq_hatIDelta hP]; dsimp only [C_log_tot, C_0_tot]
              simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
              simp only [mul_assoc]
              simp only [← Finset.mul_sum]; ring
          _ ≤ Real.exp (C_lin₁ + C_0_tot) * Real.exp (-η₁ * |t|) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
              have hlin := hlog_lin₁ |t| (abs_nonneg t)
              have hrate : -(Real.pi / 2) * P.delta * |t| + η₁ * |t| = -η₁ * |t| := by
                dsimp only [η₁]; ring
              linarith
      have hG_bd : ‖Complex.Gamma (u - u₀)‖ ≤ Real.exp (C_lin₂ + Cg_0) * Real.exp (-η₂ * |t|) := by
        obtain ⟨hslit, habs⟩ := hg_bd σ hσ t hTg_le
        have harg : -u₀ + ((1 : ℝ) : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) = u - u₀ := by
          dsimp only [u]; push_cast; ring
        rw [harg] at hslit habs
        have hne : Complex.Gamma (u - u₀) ≠ 0 := by
          rw [← TauCeti.exp_logGamma hslit]; exact Complex.exp_ne_zero _
        rw [← Real.exp_log (norm_pos_iff.mpr hne), ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hlin := hlog_lin₂ |t| (abs_nonneg t)
        have hrate : -(Real.pi / 2) * 1 * |t| + η₂ * |t| = -η₂ * |t| := by
          dsimp only [η₂]; ring
        linarith [(abs_le.mp habs).2]
      have hexp₁_le : Real.exp (-η₁ * |t|) ≤ Real.exp (-η_ψ * |t|) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (abs_nonneg t))
      have hexp₂_le : Real.exp (-η₂ * |t|) ≤ Real.exp (-η_ψ * |t|) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (abs_nonneg t))
      change ‖ψ u‖ ≤ max M_box M_tail * Real.exp (-η_ψ * |t|)
      rw [hψ_eq u hu_ne]
      calc ‖hatIKernel P (-u) - κ₀ * Complex.Gamma (u - u₀)‖
          ≤ ‖hatIKernel P (-u)‖ + ‖κ₀ * Complex.Gamma (u - u₀)‖ := norm_sub_le _ _
        _ ≤ Real.exp (C_lin₁ + C_0_tot) * Real.exp (-η₁ * |t|) +
              ‖κ₀‖ * (Real.exp (C_lin₂ + Cg_0) * Real.exp (-η₂ * |t|)) := by
            rw [norm_mul]; gcongr
        _ ≤ Real.exp (C_lin₁ + C_0_tot) * Real.exp (-η_ψ * |t|) +
              ‖κ₀‖ * (Real.exp (C_lin₂ + Cg_0) * Real.exp (-η_ψ * |t|)) := by gcongr
        _ = M_tail * Real.exp (-η_ψ * |t|) := by dsimp only [M_tail]; ring
        _ ≤ max M_box M_tail * Real.exp (-η_ψ * |t|) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  obtain ⟨M_ψ, hM_ψ_pos, hψ_bd⟩ := hψ_exp
  let η_ψ : ℝ := min (Real.pi * P.delta / 4) (Real.pi / 4)
  have hη_ψ : 0 < η_ψ := lt_min (by positivity) (by positivity)
  have hψ_vi : ∀ σ ∈ Icc c' c, Complex.VerticalIntegrable ψ σ := by
    intro σ hσ
    refine ((integrable_exp_neg_mul_abs_asymp hη_ψ).const_mul M_ψ).mono' ?_
      (.of_forall fun t ↦ hψ_bd σ hσ t)
    have hmem_s : ∀ t : ℝ, (σ : ℂ) + (t : ℂ) * Complex.I ∈ {u : ℂ | a' < u.re ∧ u.re < b'} := by
      intro t
      simp only [Set.mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      exact ⟨ha'_c'.trans_le hσ.1, hσ.2.trans_lt ((le_max_left _ _).trans_lt hb')⟩
    have hcont_line : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact (continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (g := ψ) (f := fun s : ℝ ↦ (σ : ℂ) + (s : ℂ) * Complex.I)
        (hψ_diff.differentiableAt (hstrip_open.mem_nhds (hmem_s t))).continuousAt
        hcont_line.continuousAt).aestronglyMeasurable
  have hψ_shift : ∀ {x : ℝ}, 0 < x → mellinInv c ψ x = mellinInv c' ψ x := by
    intro x hx
    refine MeasureTheory.mellinInv_eq_of_differentiableOn_strip
      ⟨lt_trans ha'_c' (hc'_u₀.trans hu₀_lt_c), (le_max_left c u₀.re).trans_lt hb'⟩
      ⟨ha'_c', (hc'_u₀.trans hu₀_lt_c).trans ((le_max_left c u₀.re).trans_lt hb')⟩
      hx hψ_diff (hψ_vi c (right_mem_Icc.mpr hc'_le_c))
      (hψ_vi c' (left_mem_Icc.mpr hc'_le_c)) fun ε hε ↦ ?_
    have hlim : Tendsto (fun r : ℝ ↦ M_ψ * Real.exp (-η_ψ * r)) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη_ψ))).const_mul M_ψ
      rwa [mul_zero] at h1
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨max T₀ 0, fun t ht σ hσ ↦ ?_⟩
    rw [min_eq_right hc'_le_c, max_eq_left hc'_le_c] at hσ
    have hdist := hT₀ |t| ((le_max_left T₀ 0).trans ht)
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hdist
    exact (hψ_bd σ hσ t).trans hdist.le
  have hG_vi : Complex.VerticalIntegrable (fun u : ℂ ↦ Complex.Gamma (u - u₀)) c := by
    have hne_pole : ∀ n : ℕ, c - u₀.re ≠ -n := by
      intro n h
      linarith [hu₀_lt_c, show (0 : ℝ) ≤ n from n.cast_nonneg]
    have hv := Complex.verticalIntegrable_Gamma hne_pole
    rw [Complex.VerticalIntegrable] at hv ⊢
    have hfn : (fun t : ℝ ↦ Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I - u₀)) =
        fun t : ℝ ↦ Complex.Gamma (((c - u₀.re : ℝ) : ℂ) + ((t - u₀.im : ℝ) : ℂ) * Complex.I) := by
      ext t; congr 1; apply Complex.ext <;> simp
    rw [hfn]
    exact hv.comp_sub_right u₀.im
  have hdecomp : ∀ {x : ℝ}, 0 < x →
      hatIFunction P c x = κ₀ * ((x : ℂ) ^ α₀ * Real.exp (-x)) + mellinInv c' ψ x := by
    intro x hx
    have hline_ne : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * Complex.I ≠ u₀ := by
      intro t heq
      have hre := congrArg Complex.re heq
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at hre
      linarith
    have hint1 : Integrable (fun t : ℝ ↦
        (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
          (κ₀ * Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I - u₀))) volume := by
      have hbase := verticalIntegrable_mul_cpow hG_vi hx
      exact (hbase.const_mul κ₀).congr (.of_forall fun t ↦ by ring)
    have hint2 : Integrable (fun t : ℝ ↦
        (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
          ψ ((c : ℂ) + (t : ℂ) * Complex.I)) volume :=
      verticalIntegrable_mul_cpow (hψ_vi c (right_mem_Icc.mpr hc'_le_c)) hx
    rw [hatIFunction_apply, mellinInv, real_smul]
    change ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
        hatIKernel P (-((c : ℂ) + (t : ℂ) * Complex.I)) = _
    have hcongr : (fun t : ℝ ↦
        (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
          hatIKernel P (-((c : ℂ) + (t : ℂ) * Complex.I))) =
        fun t : ℝ ↦
          (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
            (κ₀ * Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I - u₀)) +
          (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
            ψ ((c : ℂ) + (t : ℂ) * Complex.I) := by
      ext t
      rw [hψ_eq _ (hline_ne t)]
      ring
    rw [hcongr, MeasureTheory.integral_add hint1 hint2, mul_add]
    have h1 : (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
          (κ₀ * Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I - u₀))) =
        κ₀ * ((x : ℂ) ^ α₀ * Real.exp (-x)) := by
      have hpull : (∫ t : ℝ, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
            (κ₀ * Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I - u₀))) =
          κ₀ * ∫ t : ℝ, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
            Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + α₀) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only
        have harg : (c : ℂ) + (t : ℂ) * Complex.I - u₀ =
            (c : ℂ) + (t : ℂ) * Complex.I + α₀ := by dsimp only [u₀]; ring
        rw [harg]; ring
      rw [hpull]
      have hG := mellinInv_Gamma_shift (c := c) (α := α₀)
        (by rw [← neg_neg α₀.re, ← neg_re]; change 0 < c - u₀.re; linarith) hx
      simp only [mellinInv, real_smul, smul_eq_mul] at hG
      calc ((1 / (2 * Real.pi) : ℝ) : ℂ) * (κ₀ *
            ∫ t : ℝ, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
              Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + α₀))
          = κ₀ * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ t : ℝ, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
                Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + α₀)) := by ring
        _ = κ₀ * ((x : ℂ) ^ α₀ * Real.exp (-x)) := by rw [hG]
    have h2 : (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
          ψ ((c : ℂ) + (t : ℂ) * Complex.I)) = mellinInv c' ψ x := by
      rw [← hψ_shift hx]; simp only [mellinInv, real_smul, smul_eq_mul]
    rw [h1, h2]
  let C' : ℝ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖ψ ((c' : ℂ) + (t : ℂ) * Complex.I)‖
  have hrem_tendsto :
      Tendsto (fun x : ℝ ↦ mellinInv c' ψ x / (x : ℂ) ^ α₀) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun x : ℝ ↦ C' * x ^ (-c' - α₀.re)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : 0 < x := hx
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
        Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (Real.rpow_nonneg hx0.le _)),
        div_le_iff₀ (Real.rpow_pos_of_pos hx0 _)]
      calc ‖mellinInv c' ψ x‖
          ≤ (2 * Real.pi)⁻¹ * x ^ (-c') * ∫ t : ℝ, ‖ψ ((c' : ℂ) + (t : ℂ) * Complex.I)‖ :=
            MeasureTheory.norm_mellinInv_le c' ψ hx0
        _ = C' * (x ^ (-c' - α₀.re) * x ^ α₀.re) := by
            rw [← Real.rpow_add hx0]; dsimp only [C']
            have hint : (∫ t : ℝ, ‖ψ ((c' : ℂ) + (t : ℂ) * Complex.I)‖) =
                ∫ t : ℝ, ‖ψ ((c' : ℂ) + Complex.I * (t : ℂ))‖ := by
              congr 1; ext t; rw [mul_comm (t : ℂ) Complex.I]
            rw [hint]; ring
        _ = (C' * x ^ (-c' - α₀.re)) * x ^ α₀.re := by ring
    · have hexp_pos : 0 < -c' - α₀.re := by
        have h1 : u₀.re = -α₀.re := rfl
        linarith
      have h0 : Tendsto (fun x : ℝ ↦ C' * x ^ (-c' - α₀.re)) (𝓝[>] (0 : ℝ))
          (𝓝 (C' * (0 : ℝ) ^ (-c' - α₀.re))) :=
        ((Real.continuousAt_rpow_const (0 : ℝ) (-c' - α₀.re)
          (Or.inr hexp_pos.le)).tendsto.mono_left nhdsWithin_le_nhds).const_mul C'
      rwa [Real.zero_rpow hexp_pos.ne', mul_zero] at h0
  have hmain_tendsto : Tendsto (fun x : ℝ ↦ κ₀ * Real.exp (-x)) (𝓝[>] (0 : ℝ)) (𝓝 κ₀) := by
    have h1 : Tendsto (fun x : ℝ ↦ κ₀ * ((Real.exp (-x) : ℝ) : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 (κ₀ * ((Real.exp (-0) : ℝ) : ℂ))) :=
      ((Complex.continuous_ofReal.continuousAt.comp
        (Real.continuous_exp.continuousAt.comp continuous_neg.continuousAt)).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul κ₀
    simpa using h1
  have hsum_tendsto := (hmain_tendsto.add hrem_tendsto).congr' (f₂ := fun x : ℝ ↦
      hatIFunction P c x / ((x : ℂ) ^ α₀)) (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := hx
    have hx_pow_ne : (x : ℂ) ^ α₀ ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
    rw [hdecomp hx0, add_div]
    congr 1
    rw [mul_left_comm, mul_div_cancel_left₀ _ hx_pow_ne])
  simpa only [add_zero] using hsum_tendsto

/-- **Section 1 large-$x$ power asymptotic (`main.tex:96`)**: when `j₀ < n` gives the strictly
maximal simple pole $\beta_0 = (a_{j_0} - 1) / e_{j_0}$ of $\Gamma(1 - a_j + e_j s)$,
$$\frac{\hat{I}_{p,q}^{m,n}[x \mid P]}{x^{\beta_0}} \longrightarrow
  \frac{\prod_{j < n, j \ne j_0} \Gamma(1 - a_j + e_j \beta_0)
    \prod_{j < m} \Gamma(b_j - f_j \beta_0)}
  {e_{j_0} \prod_{j \ge n} \Gamma^{A_j}(a_j - e_j \beta_0)
    \prod_{j \ge m} \Gamma^{B_j}(1 - b_j + f_j \beta_0)}
  \quad \text{as } x \to +\infty.$$ -/
theorem hatIFunction_large_infty_asymptotic {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) (hdelta : 0 < P.delta) {c : ℝ} (hc : P.IsValidAbscissa c)
    (j₀ : Fin p) (hj₀ : j₀.val < n)
    (hmax : ∀ j : Fin p, j.val < n → j ≠ j₀ →
      ((P.a j - 1) / (P.e j : ℂ)).re < ((P.a j₀ - 1) / (P.e j₀ : ℂ)).re)
    (hlower : ∀ j : Fin q, j.val < m →
      ((P.a j₀ - 1) / (P.e j₀ : ℂ)).re < (P.b j).re / P.f j)
    (hden_b : ∀ j : Fin q, m ≤ j.val →
      P.B j = 1 ∨ ((P.b j).re - 1) / P.f j < ((P.a j₀ - 1) / (P.e j₀ : ℂ)).re)
    (hden_a : ∀ j : Fin p, n ≤ j.val →
      P.A j = 1 ∨ ((P.a j₀ - 1) / (P.e j₀ : ℂ)).re < (P.a j).re / P.e j) :
    let β₀ : ℂ := (P.a j₀ - 1) / (P.e j₀ : ℂ)
    let κ_inf : ℂ :=
      ((∏ j ∈ (Finset.univ.filter (fun j : Fin p ↦ j.val < n)).erase j₀,
          Complex.Gamma (1 - P.a j + (P.e j : ℂ) * β₀)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
          Complex.Gamma (P.b j - (P.f j : ℂ) * β₀))) /
      ((P.e j₀ : ℂ) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
          gammaPow (P.A j) (P.a j - (P.e j : ℂ) * β₀)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
          gammaPow (P.B j) (1 - P.b j + (P.f j : ℂ) * β₀)))
    Tendsto (fun x : ℝ ↦ hatIFunction P c x / (x : ℂ) ^ β₀) atTop (𝓝 κ_inf) := by
  intro β₀ κ_inf
  have hdelta_refl : 0 < P.reflect.delta := by
    rw [P.reflect.delta_eq_hatIDelta hP.reflect]
    rw [P.delta_eq_hatIDelta hP] at hdelta
    simp only [RathieParams.reflect_f, RathieParams.reflect_B, RathieParams.reflect_e,
      RathieParams.reflect_A]
    linarith
  have hc_refl : P.reflect.IsValidAbscissa (-c) := by
    rcases hc with ⟨h1, h2, h3, h4⟩
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · simp only [RathieParams.reflect_b, RathieParams.reflect_f, sub_re, one_re]
      have h := h2 j hj; rw [lt_div_iff₀ (P.he j)] at h; rw [div_lt_iff₀ (P.he j), neg_mul]
      linarith
    · simp only [RathieParams.reflect_a, RathieParams.reflect_e, sub_re, one_re]
      have h := h1 j hj; rw [div_lt_iff₀ (P.hf j)] at h; rw [lt_div_iff₀ (P.hf j), neg_mul]
      linarith
    · simp only [RathieParams.reflect_B, RathieParams.reflect_b, RathieParams.reflect_f,
        sub_re, one_re]
      rcases h4 j hj with hA | hlt
      · exact Or.inl hA
      · right; rw [div_lt_iff₀ (P.he j)] at hlt; rw [lt_div_iff₀ (P.he j), neg_mul]; linarith
    · simp only [RathieParams.reflect_A, RathieParams.reflect_a, RathieParams.reflect_e,
        sub_re, one_re]
      rcases h3 j hj with hB | hlt
      · exact Or.inl hB
      · right; rw [lt_div_iff₀ (P.hf j)] at hlt; rw [div_lt_iff₀ (P.hf j), neg_mul]; linarith
  have hα_eq : P.reflect.b j₀ / (P.reflect.f j₀ : ℂ) = -β₀ := by
    simp only [RathieParams.reflect_b, RathieParams.reflect_f, β₀]; ring
  have h0 := hatIFunction_small_zero_asymptotic hP.reflect hdelta_refl hc_refl j₀ hj₀
    (fun j hj hne ↦ by
      simp only [RathieParams.reflect_b, RathieParams.reflect_f, Complex.div_ofReal_re,
        sub_re, one_re] at *
      have hm := hmax j hj hne
      linarith [hm,
        show (1 - (P.a j₀).re) / P.e j₀ = -(((P.a j₀).re - 1) / P.e j₀) by ring,
        show (1 - (P.a j).re) / P.e j = -(((P.a j).re - 1) / P.e j) by ring])
    (fun j hj ↦ by
      simp only [RathieParams.reflect_b, RathieParams.reflect_f, RathieParams.reflect_a,
        RathieParams.reflect_e, Complex.div_ofReal_re, sub_re, one_re]
      have hl := hlower j hj
      simp only [Complex.div_ofReal_re, sub_re, one_re] at hl
      have h1 : (1 - (1 - (P.b j).re)) / P.f j = (P.b j).re / P.f j := by ring
      have h2 : -((1 - (P.a j₀).re) / P.e j₀) = ((P.a j₀).re - 1) / P.e j₀ := by ring
      rw [h1, h2]; exact hl)
    (fun j hj ↦ by
      rcases hden_a j hj with hA | hlt
      · exact Or.inl hA
      · right
        simp only [RathieParams.reflect_b, RathieParams.reflect_f,
          Complex.div_ofReal_re, sub_re, one_re]
        simp only [Complex.div_ofReal_re, sub_re, one_re] at hlt
        have h1 : (1 - (1 - (P.a j).re)) / P.e j = (P.a j).re / P.e j := by ring
        have h2 : -((1 - (P.a j₀).re) / P.e j₀) = ((P.a j₀).re - 1) / P.e j₀ := by ring
        rw [h1, h2]; exact hlt)
    (fun j hj ↦ by
      rcases hden_b j hj with hB | hlt
      · exact Or.inl hB
      · right
        simp only [RathieParams.reflect_b, RathieParams.reflect_f, RathieParams.reflect_a,
          RathieParams.reflect_e, Complex.div_ofReal_re, sub_re, one_re]
        simp only [Complex.div_ofReal_re, sub_re, one_re] at hlt
        have h1 : -(1 - (P.b j).re) / P.f j = ((P.b j).re - 1) / P.f j := by ring
        have h2 : -((1 - (P.a j₀).re) / P.e j₀) = ((P.a j₀).re - 1) / P.e j₀ := by ring
        rw [h1, h2]; exact hlt)
  dsimp only at h0
  have hκ_eq :
      (((∏ j ∈ (Finset.univ.filter (fun j : Fin p ↦ j.val < n)).erase j₀,
            Complex.Gamma
              (P.reflect.b j - (P.reflect.f j : ℂ) * (P.reflect.b j₀ / (P.reflect.f j₀ : ℂ)))) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
            Complex.Gamma
              (1 - P.reflect.a j +
                (P.reflect.e j : ℂ) * (P.reflect.b j₀ / (P.reflect.f j₀ : ℂ))))) /
        ((P.reflect.f j₀ : ℂ) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
            gammaPow (P.reflect.B j)
              (1 - P.reflect.b j +
                (P.reflect.f j : ℂ) * (P.reflect.b j₀ / (P.reflect.f j₀ : ℂ)))) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
            gammaPow (P.reflect.A j)
              (P.reflect.a j -
                (P.reflect.e j : ℂ) * (P.reflect.b j₀ / (P.reflect.f j₀ : ℂ)))))) =
      κ_inf := by
    rw [hα_eq]
    dsimp only [κ_inf]
    simp only [RathieParams.reflect_a, RathieParams.reflect_e, RathieParams.reflect_A,
      RathieParams.reflect_b, RathieParams.reflect_f, RathieParams.reflect_B]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_; congr 1; ring
      · refine Finset.prod_congr rfl fun j _ ↦ ?_; congr 1; ring
    · congr 1
      · congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_; congr 1; ring
      · refine Finset.prod_congr rfl fun j _ ↦ ?_; congr 1; ring
  rw [hα_eq] at hκ_eq h0
  rw [hκ_eq] at h0
  refine (h0.comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_def]
  have hpow : ((x⁻¹ : ℝ) : ℂ) ^ (-β₀) = (x : ℂ) ^ β₀ := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hx.ne')),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log (inv_nonneg.mpr hx.le), ← Complex.ofReal_log hx.le,
      Real.log_inv, Complex.ofReal_neg, neg_mul_neg]
  rw [hpow, ← hatIFunction_inv P c (inv_pos.mpr hx), inv_inv]

end Asymptotics

end Papers.arxiv_2407_14554
