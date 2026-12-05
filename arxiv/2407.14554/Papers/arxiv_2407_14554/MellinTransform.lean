module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vilma D'Souza, Shantha Kumari Kurumujji,
   Arjun K. Rathie, "On the Distributions of Product and Quotient of two Independent
   $\hat{I}$-function variates", arXiv:2407.14554, https://arxiv.org/abs/2407.14554. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14554.VerticalBounds

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mellin Transforms of $\hat{I}$-Functions and Their Products (Sections 2 & 3)

This module formalizes Sections 2 and 3 of D'Souza, Kurumujji, and Rathie (`arXiv:2407.14554`):

1. **Section 2 — Mellin transform of $\hat{I}_{p,q}^{m,n}[z x^\sigma]$ (Equation `(16)`)**:
   `hasMellin_hatIFunction_rpow` and `mellin_hatIFunction_rpow` prove
   $$\int_0^\infty x^{s-1} \hat{I}_{p,q}^{m,n}[z x^\sigma]\,dx =
     \frac{1}{\sigma z^{s/\sigma}} \theta\left(-\frac{s}{\sigma}\right)$$
   on the open convergence strip where `(P.scaleDiv hσ).IsValidAbscissa s.re`.
2. **Section 3 — Mellin transform of $\hat{I}_1(z_1 x^\sigma) \hat{I}_2(z_2 x^\mu)$
   (Equation `(24)`)**: `prodMellinParams` and `mellin_hatIFunction_rpow_mul` justify the Fubini
   contour-integral interchange and evaluate
   $$\int_0^\infty x^{s-1} \hat{I}_1(z_1 x^\sigma) \hat{I}_2(z_2 x^\mu)\,dx =
     \frac{1}{\sigma z_1^{s/\sigma}} \hat{I}_{q_1+p_2, p_1+q_2}^{n_1+m_2, m_1+n_2}
     \left[z_2 z_1^{-\mu/\sigma}\right].$$

## Main declarations

* `Papers.«arxiv-2407.14554».hasMellin_hatIFunction_rpow`,
  `Papers.«arxiv-2407.14554».mellin_hatIFunction_rpow`: Section 2 Mellin transform of
  `x ↦ hatIFunction P c (z * x ^ σ)`.
* `Papers.«arxiv-2407.14554».prodMellinParams`, `Papers.«arxiv-2407.14554».prodMellinParams_isHatI`,
  `Papers.«arxiv-2407.14554».mellin_hatIFunction_rpow_mul`: Section 3 Mellin transform of the
  product of two scaled $\hat{I}$-functions.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.14554`, Sections 2 and 3):
* Section 2, Equation `(16)` (`\label{hatImt}`): `hasMellin_hatIFunction_rpow`,
  `mellin_hatIFunction_rpow`.
* Section 3, Equations `(17)`--`(24)` (`\label{theta1s1}`, `\label{theta2s2}`, `\label{mtprod}`):
  `prodMellinParams`, `mellin_hatIFunction_rpow_mul`.

## Formalization notes

* In Section 2, Equation `(16)` (`main.tex` line 143), the right-hand side evaluates the
  unreflected kernel $\theta(s/\sigma)$ rather than $\theta(-s/\sigma)$, and line 148 writes the
  upper convergence-strip condition as
  $\mathrm{Re}[s + \sigma \min_{1 \le j \le n}((a_j - 1)/e_j)] > 0$ rather than
  $\mathrm{Re}[s + \sigma \max_{1 \le j \le n}((a_j - 1)/e_j)] < 0$.
* In Section 3, Equation `(24)` (`main.tex` lines 200, 207, 213), the scale argument is printed
  as $z_2 / z_1^{-\mu/\sigma}$ (line 200) and $z_2 z_1^{\mu/\sigma}$ (line 207) rather than
  $z_2 z_1^{-\mu/\sigma}$, and line 213 similarly writes $\min$ and $> 0$ instead of $\max$ and
  $< 0$.
See `README.md#formalization-notes` for details and counterexamples.
-/

@[expose] public section

open Complex Real Filter Set Topology MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2407_14554

/-! ### Section 2: Mellin Transform of $\hat{I}(z x^\sigma)$ -/

section SectionTwo

private lemma scaleDiv_isValidAbscissa_iff {p q m n : ℕ} (P : RathieParams p q m n)
    {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    (P.scaleDiv hσ).IsValidAbscissa c ↔ P.IsValidAbscissa (c / σ) := by
  have hiff : ∀ {x y : ℝ}, 0 < y → (x * σ / y < c ↔ x / y < c / σ) := fun {x y} hy ↦
    (div_lt_iff₀ hy).trans ((lt_div_iff₀ hσ).symm.trans
      (by rw [div_lt_iff₀ hy, div_mul_eq_mul_div]))
  have hiff' : ∀ {x y : ℝ}, 0 < y → (c < x * σ / y ↔ c / σ < x / y) := fun {x y} hy ↦
    (lt_div_iff₀ hy).trans ((div_lt_iff₀ hσ).symm.trans
      (by rw [lt_div_iff₀ hy, div_mul_eq_mul_div]))
  rw [RathieParams.IsValidAbscissa_def, RathieParams.IsValidAbscissa_def]
  simp only [RathieParams.scaleDiv_b, RathieParams.scaleDiv_f, RathieParams.scaleDiv_a,
    RathieParams.scaleDiv_e, RathieParams.scaleDiv_B, RathieParams.scaleDiv_A, div_div_eq_mul_div]
  exact and_congr (forall₂_congr fun j _ ↦ hiff (P.hf j))
    (and_congr (forall₂_congr fun j _ ↦ hiff' (P.he j))
      (and_congr (forall₂_congr fun j _ ↦ or_congr_right (hiff' (P.hf j)))
        (forall₂_congr fun j _ ↦ or_congr_right (hiff (P.he j)))))

private lemma scaleDiv_delta {p q m n : ℕ} (P : RathieParams p q m n) {σ : ℝ} (hσ : 0 < σ) :
    (P.scaleDiv hσ).delta = P.delta / σ := by
  simp only [RathieParams.delta_def, RathieParams.scaleDiv_B, RathieParams.scaleDiv_f,
    RathieParams.scaleDiv_A, RathieParams.scaleDiv_e, div_eq_mul_inv,
    ← mul_assoc, ← Finset.sum_mul]
  ring

private lemma hatIKernel_scaleDiv_neg {p q m n : ℕ} (P : RathieParams p q m n)
    {σ : ℝ} (hσ : 0 < σ) (s : ℂ) :
    hatIKernel (P.scaleDiv hσ) (-s) = hatIKernel P (-s / (σ : ℂ)) := by
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have harg : ∀ r : ℝ, (r / σ : ℝ) * s = (r : ℂ) * (s / (σ : ℂ)) := by
    intro r; push_cast; ring
  have hneg_arg : -s / (σ : ℂ) = -(s / (σ : ℂ)) := neg_div _ _
  rw [hatIKernel_neg, hneg_arg, hatIKernel_neg]
  simp only [RathieParams.scaleDiv_b, RathieParams.scaleDiv_f, RathieParams.scaleDiv_a,
    RathieParams.scaleDiv_e, RathieParams.scaleDiv_B, RathieParams.scaleDiv_A, harg]

/-- **Section 2 — Equation `(16)` (repaired)**: for $\sigma > 0$, $z > 0$, and $s \in \mathbb{C}$
in the open convergence strip where `(P.scaleDiv hσ).IsValidAbscissa s.re`, the Mellin transform
of $x \mapsto \hat{I}_{p,q}^{m,n}[z x^\sigma]$ converges and equals
$$\frac{1}{\sigma z^{s/\sigma}} \theta\left(-\frac{s}{\sigma}\right).$$ -/
theorem hasMellin_hatIFunction_rpow {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) (hdelta : 0 < P.delta) {c : ℝ} (hc : P.IsValidAbscissa c)
    {σ z : ℝ} (hσ : 0 < σ) (hz : 0 < z) {s : ℂ}
    (hs : (P.scaleDiv hσ).IsValidAbscissa s.re) :
    HasMellin (fun x : ℝ ↦ hatIFunction P c (z * x ^ σ)) s
      (((1 / σ : ℝ) : ℂ) * ((z : ℂ) ^ (-s / (σ : ℂ))) * hatIKernel P (-s / (σ : ℂ))) := by
  let Q : RathieParams p q m n := P.scaleDiv hσ
  have hQ_hatI : Q.IsHatI := hP.scaleDiv hσ
  have hQ_delta : 0 < Q.delta := by rw [scaleDiv_delta P hσ]; exact div_pos hdelta hσ
  have hQc : Q.IsValidAbscissa (c * σ) := by
    rw [scaleDiv_isValidAbscissa_iff]
    simpa [mul_div_cancel_right₀ c hσ.ne'] using hc
  let a : ℝ := z ^ (1 / σ)
  have ha : 0 < a := Real.rpow_pos_of_pos hz _
  have hfn_eq : EqOn (fun x : ℝ ↦ hatIFunction P c (z * x ^ σ))
      (fun x : ℝ ↦ (((1 / σ : ℝ) : ℂ) * hatIFunction Q (c * σ) (a * x))) (Ioi 0) := by
    intro x hx
    dsimp only
    have hzx : z * x ^ σ = (a * x) ^ σ := by
      dsimp only [a]
      rw [Real.mul_rpow (Real.rpow_nonneg hz.le _) hx.le, ← Real.rpow_mul hz.le,
        one_div_mul_cancel hσ.ne', Real.rpow_one]
    rw [hzx, hatIFunction_rpow P c hσ (mul_pos ha hx)]
  let lo_set : Finset ℝ :=
    (Finset.univ.filter (fun j : Fin q ↦ j.val < m)).image (fun j ↦ -(Q.b j).re / Q.f j) ∪
    (Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val ∧ Q.A j ≠ 1)).image
      (fun j ↦ -(Q.a j).re / Q.e j)
  let hi_set : Finset ℝ :=
    (Finset.univ.filter (fun j : Fin p ↦ j.val < n)).image (fun j ↦ (1 - (Q.a j).re) / Q.e j) ∪
    (Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val ∧ Q.B j ≠ 1)).image
      (fun j ↦ (1 - (Q.b j).re) / Q.f j)
  have hlo_lt : ∀ r ∈ lo_set, r < min (c * σ) s.re := by
    intro r hr
    simp only [lo_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hr
    rcases hr with ⟨j, hj, rfl⟩ | ⟨j, ⟨hj, hA⟩, rfl⟩
    · exact lt_min (hQc.1 j hj) (hs.1 j hj)
    · exact lt_min ((hQc.2.2.2 j hj).resolve_left hA) ((hs.2.2.2 j hj).resolve_left hA)
  have hhi_gt : ∀ r ∈ hi_set, max (c * σ) s.re < r := by
    intro r hr
    simp only [hi_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hr
    rcases hr with ⟨j, hj, rfl⟩ | ⟨j, ⟨hj, hB⟩, rfl⟩
    · exact max_lt (hQc.2.1 j hj) (hs.2.1 j hj)
    · exact max_lt ((hQc.2.2.1 j hj).resolve_left hB) ((hs.2.2.1 j hj).resolve_left hB)
  let a_strip : ℝ :=
    if h : lo_set.Nonempty then (lo_set.max' h + min (c * σ) s.re) / 2 else min (c * σ) s.re - 1
  let b_strip : ℝ :=
    if h : hi_set.Nonempty then (max (c * σ) s.re + hi_set.min' h) / 2 else max (c * σ) s.re + 1
  have ha_lt : a_strip < min (c * σ) s.re := by
    dsimp only [a_strip]; split_ifs with h
    · linarith [hlo_lt _ (lo_set.max'_mem h)]
    · linarith
  have hb_gt : max (c * σ) s.re < b_strip := by
    dsimp only [b_strip]; split_ifs with h
    · linarith [hhi_gt _ (hi_set.min'_mem h)]
    · linarith
  have hQ_valid_strip : ∀ u_re ∈ Ioo a_strip b_strip, Q.IsValidAbscissa u_re := by
    intro u_re hu_re
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      have hmem : -(Q.b j).re / Q.f j ∈ lo_set := by
        simp only [lo_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]; exact Or.inl ⟨j, hj, rfl⟩
      have hne : lo_set.Nonempty := ⟨_, hmem⟩
      have hle := Finset.le_max' lo_set _ hmem
      have ha_eq : a_strip = (lo_set.max' hne + min (c * σ) s.re) / 2 := by
        simp only [a_strip, hne, ↓reduceDIte]
      linarith [hlo_lt _ (lo_set.max'_mem hne), hu_re.1]
    · intro j hj
      have hmem : (1 - (Q.a j).re) / Q.e j ∈ hi_set := by
        simp only [hi_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]; exact Or.inl ⟨j, hj, rfl⟩
      have hne : hi_set.Nonempty := ⟨_, hmem⟩
      have hge := Finset.min'_le hi_set _ hmem
      have hb_eq : b_strip = (max (c * σ) s.re + hi_set.min' hne) / 2 := by
        simp only [b_strip, hne, ↓reduceDIte]
      linarith [hhi_gt _ (hi_set.min'_mem hne), hu_re.2]
    · intro j hj
      by_cases hB : Q.B j = 1
      · exact Or.inl hB
      · right
        have hmem : (1 - (Q.b j).re) / Q.f j ∈ hi_set := by
          simp only [hi_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]; exact Or.inr ⟨j, ⟨hj, hB⟩, rfl⟩
        have hne : hi_set.Nonempty := ⟨_, hmem⟩
        have hge := Finset.min'_le hi_set _ hmem
        have hb_eq : b_strip = (max (c * σ) s.re + hi_set.min' hne) / 2 := by
          simp only [b_strip, hne, ↓reduceDIte]
        linarith [hhi_gt _ (hi_set.min'_mem hne), hu_re.2]
    · intro j hj
      by_cases hA : Q.A j = 1
      · exact Or.inl hA
      · right
        have hmem : -(Q.a j).re / Q.e j ∈ lo_set := by
          simp only [lo_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]; exact Or.inr ⟨j, ⟨hj, hA⟩, rfl⟩
        have hne : lo_set.Nonempty := ⟨_, hmem⟩
        have hle := Finset.le_max' lo_set _ hmem
        have ha_eq : a_strip = (lo_set.max' hne + min (c * σ) s.re) / 2 := by
          simp only [a_strip, hne, ↓reduceDIte]
        linarith [hlo_lt _ (lo_set.max'_mem hne), hu_re.1]
  have hQ_mellin : HasMellin (hatIFunction Q (c * σ)) s (hatIKernel Q (-s)) :=
    MeasureTheory.hasMellin_mellinInv_of_strip
      ⟨ha_lt.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hb_gt⟩
      (ha_lt.trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt hb_gt)
      (differentiableOn_hatIKernel_neg Q hQ_valid_strip)
      (fun u_re hu_re ↦
        verticalIntegrable_hatIKernel_neg hQ_hatI hQ_delta (hQ_valid_strip u_re hu_re))
      (fun σ₁ σ₂ h₁ h₂ ↦ by
        rcases le_or_gt σ₁ σ₂ with hle | hgt
        · exact tendsto_hatIKernel_neg_horizontal hQ_hatI hQ_delta hle
            fun u_re hu_re ↦ hQ_valid_strip u_re ⟨h₁.trans_le hu_re.1, hu_re.2.trans_lt h₂⟩
        · intro ε hε
          exact ⟨0, fun _ _ u_re hu_re ↦ absurd (hu_re.1.trans hu_re.2) (not_le.mpr hgt)⟩)
  have hscale : HasMellin (fun x : ℝ ↦ hatIFunction Q (c * σ) (a * x)) s
      ((a : ℂ) ^ (-s) * hatIKernel Q (-s)) := by
    refine ⟨?_, ?_⟩
    · rw [MellinConvergent]
      have hconv := hQ_mellin.1
      rw [MellinConvergent] at hconv
      have hconv_comp : IntegrableOn
          (fun t : ℝ ↦ ((a * t : ℝ) : ℂ) ^ (s - 1) • hatIFunction Q (c * σ) (a * t))
          (Ioi 0) volume :=
        (integrableOn_Ioi_comp_mul_left_iff
          (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • hatIFunction Q (c * σ) t) 0 ha).mpr
          (by simpa using hconv)
      refine MeasureTheory.IntegrableOn.congr_fun
        (hconv_comp.const_mul ((a : ℂ) ^ (1 - s))) (fun t ht ↦ ?_) measurableSet_Ioi
      rw [smul_eq_mul, smul_eq_mul, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg ha.le (le_of_lt ht),
        ← mul_assoc, ← mul_assoc,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne'),
        show 1 - s + (s - 1) = 0 by ring, Complex.cpow_zero, one_mul]
    · let g : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ))
        (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • hatIFunction Q (c * σ) x)
      have hset1 : (∫ x : ℝ in Ioi 0,
          ((a * x : ℝ) : ℂ) ^ (s - 1) • hatIFunction Q (c * σ) (a * x)) =
          ∫ x : ℝ, g (a * x) := by
        rw [← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : 0 < x
        · have hax : 0 < a * x := mul_pos ha hx
          simp [g, Set.mem_Ioi, hx, hax]
        · have hax : ¬ (0 < a * x) :=
            not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha.le (not_lt.mp hx))
          simp [g, Set.mem_Ioi, hx, hax]
      have hcomp := MeasureTheory.Measure.integral_comp_mul_left g a
      have hinv_norm : |a⁻¹| = a⁻¹ := abs_of_pos (inv_pos.mpr ha)
      have hset2 : (∫ y : ℝ, g y) = mellin (hatIFunction Q (c * σ)) s :=
        integral_indicator measurableSet_Ioi
      have hcongr : EqOn
          (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • hatIFunction Q (c * σ) (a * x))
          (fun x : ℝ ↦ (a : ℂ) ^ (1 - s) *
            (((a * x : ℝ) : ℂ) ^ (s - 1) • hatIFunction Q (c * σ) (a * x)))
          (Ioi 0) := by
        intro x hx
        simp only [smul_eq_mul, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg ha.le (le_of_lt hx), ← mul_assoc,
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne'),
          show 1 - s + (s - 1) = 0 by ring, Complex.cpow_zero, one_mul]
      rw [mellin, setIntegral_congr_fun measurableSet_Ioi hcongr,
        MeasureTheory.integral_const_mul, hset1, hcomp, hinv_norm,
        hset2, hQ_mellin.2, real_smul, ← mul_assoc, Complex.ofReal_inv,
        ← Complex.cpow_neg_one (a : ℂ),
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne'),
        show 1 - s + (-1 : ℂ) = -s by ring]
  have hapow : ((a : ℂ) ^ (-s)) = (z : ℂ) ^ (-s / (σ : ℂ)) := by
    dsimp only [a]; rw [← Complex.cpow_mul_ofReal_nonneg hz.le]; congr 1; push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent]
    have h1 := hscale.1
    rw [MellinConvergent] at h1
    refine MeasureTheory.IntegrableOn.congr_fun
      (h1.const_mul (((1 / σ : ℝ) : ℂ))) (fun x hx ↦ ?_) measurableSet_Ioi
    have hfx : hatIFunction P c (z * x ^ σ) =
        ((1 / σ : ℝ) : ℂ) * hatIFunction Q (c * σ) (a * x) := hfn_eq hx
    rw [hfx, smul_eq_mul, smul_eq_mul]; ring
  · rw [mellin, setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ by
      have hfx : hatIFunction P c (z * x ^ σ) =
          ((1 / σ : ℝ) : ℂ) * hatIFunction Q (c * σ) (a * x) := hfn_eq hx
      rw [hfx, smul_eq_mul, ← mul_assoc, mul_comm ((x : ℂ) ^ (s - 1)), mul_assoc,
        ← smul_eq_mul (((1 / σ : ℝ) : ℂ))]), MeasureTheory.integral_smul, smul_eq_mul]
    have hm2 : (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (s - 1) * hatIFunction Q (c * σ) (a * x)) =
        mellin (fun x : ℝ ↦ hatIFunction Q (c * σ) (a * x)) s := rfl
    rw [hm2, hscale.2, hapow, hatIKernel_scaleDiv_neg P hσ s, mul_assoc]

/-- Equality form of `hasMellin_hatIFunction_rpow` (Section 2, eq. `(16)` repaired). -/
theorem mellin_hatIFunction_rpow {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) (hdelta : 0 < P.delta) {c : ℝ} (hc : P.IsValidAbscissa c)
    {σ z : ℝ} (hσ : 0 < σ) (hz : 0 < z) {s : ℂ}
    (hs : (P.scaleDiv hσ).IsValidAbscissa s.re) :
    mellin (fun x : ℝ ↦ hatIFunction P c (z * x ^ σ)) s =
      (((1 / σ : ℝ) : ℂ) * ((z : ℂ) ^ (-s / (σ : ℂ))) * hatIKernel P (-s / (σ : ℂ))) :=
  (hasMellin_hatIFunction_rpow hP hdelta hc hσ hz hs).2

end SectionTwo

/-! ### Section 3: Mellin Transform of the Product of Two $\hat{I}$-Functions -/

section SectionThree

/-- Parameter bundle for the Mellin transform of the product
$\hat{I}_{p_1,q_1}^{m_1,n_1}[z_1 x^\sigma] \hat{I}_{p_2,q_2}^{m_2,n_2}[z_2 x^\mu]$ in Section 3
(eq. `(24)`): concatenation of $P_2$ and
$((P_1.\mathrm{shift}(s/\sigma)).\mathrm{reflect}).\mathrm{scaleDiv}(\sigma / \mu)$. -/
noncomputable def prodMellinParams {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    (P₁ : RathieParams p₁ q₁ m₁ n₁) (P₂ : RathieParams p₂ q₂ m₂ n₂)
    {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (s : ℂ) :
    RathieParams (p₂ + q₁) (q₂ + p₁) (m₂ + n₁) (n₂ + m₁) :=
  P₂.concat (((P₁.shift (s / (σ : ℂ))).reflect).scaleDiv (div_pos hσ hμ))

/-- `prodMellinParams` preserves `IsHatI`. -/
theorem prodMellinParams_isHatI {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    {P₁ : RathieParams p₁ q₁ m₁ n₁} {P₂ : RathieParams p₂ q₂ m₂ n₂}
    (hP₁ : P₁.IsHatI) (hP₂ : P₂.IsHatI) {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (s : ℂ) :
    (prodMellinParams P₁ P₂ hσ hμ s).IsHatI :=
  hP₂.concat ((hP₁.shift _).reflect.scaleDiv _)

private lemma prod_blockSplit_lt {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (f₁ : Fin b₁ → ℂ) (f₂ : Fin b₂ → ℂ) :
    (∏ k ∈ Finset.univ.filter (fun k : Fin (b₁ + b₂) ↦ k.val < a₁ + a₂),
      Sum.elim f₁ f₂ (RathieParams.blockSplitEquiv ha₁ ha₂ k)) =
    (∏ i ∈ Finset.univ.filter (fun i : Fin b₁ ↦ i.val < a₁), f₁ i) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin b₂ ↦ j.val < a₂), f₂ j) := by
  let e := RathieParams.blockSplitEquiv ha₁ ha₂
  have hmap : (Finset.univ.filter (fun k : Fin (b₁ + b₂) ↦ k.val < a₁ + a₂)).image e =
      (Finset.univ.filter (fun i : Fin b₁ ↦ i.val < a₁)).image Sum.inl ∪
      (Finset.univ.filter (fun j : Fin b₂ ↦ j.val < a₂)).image Sum.inr := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [RathieParams.blockSplitEquiv_lt_iff ha₁ ha₂] at hk
      cases hx : e k with
      | inl i => rw [hx] at hk; exact Or.inl ⟨i, hk, rfl⟩
      | inr j => rw [hx] at hk; exact Or.inr ⟨j, hk, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · refine ⟨e.symm (Sum.inl i), ?_, e.apply_symm_apply _⟩
        rw [RathieParams.blockSplitEquiv_lt_iff ha₁ ha₂, e.apply_symm_apply]; exact hi
      · refine ⟨e.symm (Sum.inr j), ?_, e.apply_symm_apply _⟩
        rw [RathieParams.blockSplitEquiv_lt_iff ha₁ ha₂, e.apply_symm_apply]; exact hj
  have hdisj : Disjoint
      ((Finset.univ.filter (fun i : Fin b₁ ↦ i.val < a₁)).image Sum.inl)
      ((Finset.univ.filter (fun j : Fin b₂ ↦ j.val < a₂)).image Sum.inr) := by
    rw [Finset.disjoint_left]; simp
  rw [← Finset.prod_image e.injective.injOn, hmap, Finset.prod_union hdisj,
    Finset.prod_image Sum.inl_injective.injOn, Finset.prod_image Sum.inr_injective.injOn]; simp

private lemma prod_blockSplit_ge {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (f₁ : Fin b₁ → ℂ) (f₂ : Fin b₂ → ℂ) :
    (∏ k ∈ Finset.univ.filter (fun k : Fin (b₁ + b₂) ↦ a₁ + a₂ ≤ k.val),
      Sum.elim f₁ f₂ (RathieParams.blockSplitEquiv ha₁ ha₂ k)) =
    (∏ i ∈ Finset.univ.filter (fun i : Fin b₁ ↦ a₁ ≤ i.val), f₁ i) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin b₂ ↦ a₂ ≤ j.val), f₂ j) := by
  let e := RathieParams.blockSplitEquiv ha₁ ha₂
  have hmap : (Finset.univ.filter (fun k : Fin (b₁ + b₂) ↦ a₁ + a₂ ≤ k.val)).image e =
      (Finset.univ.filter (fun i : Fin b₁ ↦ a₁ ≤ i.val)).image Sum.inl ∪
      (Finset.univ.filter (fun j : Fin b₂ ↦ a₂ ≤ j.val)).image Sum.inr := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hnot : ¬ (k.val < a₁ + a₂) := not_lt.mpr hk
      rw [RathieParams.blockSplitEquiv_lt_iff ha₁ ha₂] at hnot
      cases hx : e k with
      | inl i => rw [hx] at hnot; exact Or.inl ⟨i, not_lt.mp hnot, rfl⟩
      | inr j => rw [hx] at hnot; exact Or.inr ⟨j, not_lt.mp hnot, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · refine ⟨e.symm (Sum.inl i), not_lt.mp ?_, e.apply_symm_apply _⟩
        rw [RathieParams.blockSplitEquiv_lt_iff ha₁ ha₂, e.apply_symm_apply]; exact not_lt.mpr hi
      · refine ⟨e.symm (Sum.inr j), not_lt.mp ?_, e.apply_symm_apply _⟩
        rw [RathieParams.blockSplitEquiv_lt_iff ha₁ ha₂, e.apply_symm_apply]; exact not_lt.mpr hj
  have hdisj : Disjoint
      ((Finset.univ.filter (fun i : Fin b₁ ↦ a₁ ≤ i.val)).image Sum.inl)
      ((Finset.univ.filter (fun j : Fin b₂ ↦ a₂ ≤ j.val)).image Sum.inr) := by
    rw [Finset.disjoint_left]; simp
  rw [← Finset.prod_image e.injective.injOn, hmap, Finset.prod_union hdisj,
    Finset.prod_image Sum.inl_injective.injOn, Finset.prod_image Sum.inr_injective.injOn]; simp

/-- Multiplicativity of the reflected Mellin--Barnes kernel under parameter concatenation:
$\theta_{P_1 \oplus P_2}(-u) = \theta_{P_1}(-u) \theta_{P_2}(-u)$. -/
theorem hatIKernel_concat_neg {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    (P₁ : RathieParams p₁ q₁ m₁ n₁) (P₂ : RathieParams p₂ q₂ m₂ n₂) (u : ℂ) :
    hatIKernel (P₁.concat P₂) (-u) = hatIKernel P₁ (-u) * hatIKernel P₂ (-u) := by
  rw [hatIKernel_neg, hatIKernel_neg, hatIKernel_neg, div_mul_div_comm]
  simp only [RathieParams.concat_b, RathieParams.concat_f, RathieParams.concat_a,
    RathieParams.concat_e, RathieParams.concat_B, RathieParams.concat_A]
  have hs1 : ∀ k : Fin (q₁ + q₂),
      Complex.Gamma (Sum.elim P₁.b P₂.b (RathieParams.blockSplitEquiv P₁.hm P₂.hm k) +
        ((Sum.elim P₁.f P₂.f (RathieParams.blockSplitEquiv P₁.hm P₂.hm k) : ℝ) : ℂ) * u) =
      Sum.elim (fun i ↦ Complex.Gamma (P₁.b i + (P₁.f i : ℂ) * u))
        (fun j ↦ Complex.Gamma (P₂.b j + (P₂.f j : ℂ) * u))
        (RathieParams.blockSplitEquiv P₁.hm P₂.hm k) := by
    intro k; cases RathieParams.blockSplitEquiv P₁.hm P₂.hm k <;> simp
  have hs2 : ∀ k : Fin (p₁ + p₂),
      Complex.Gamma (1 - Sum.elim P₁.a P₂.a (RathieParams.blockSplitEquiv P₁.hn P₂.hn k) -
        ((Sum.elim P₁.e P₂.e (RathieParams.blockSplitEquiv P₁.hn P₂.hn k) : ℝ) : ℂ) * u) =
      Sum.elim (fun i ↦ Complex.Gamma (1 - P₁.a i - (P₁.e i : ℂ) * u))
        (fun j ↦ Complex.Gamma (1 - P₂.a j - (P₂.e j : ℂ) * u))
        (RathieParams.blockSplitEquiv P₁.hn P₂.hn k) := by
    intro k; cases RathieParams.blockSplitEquiv P₁.hn P₂.hn k <;> simp
  have hs3 : ∀ k : Fin (q₁ + q₂),
      gammaPow (Sum.elim P₁.B P₂.B (RathieParams.blockSplitEquiv P₁.hm P₂.hm k))
        (1 - Sum.elim P₁.b P₂.b (RathieParams.blockSplitEquiv P₁.hm P₂.hm k) -
          ((Sum.elim P₁.f P₂.f (RathieParams.blockSplitEquiv P₁.hm P₂.hm k) : ℝ) : ℂ) * u) =
      Sum.elim (fun i ↦ gammaPow (P₁.B i) (1 - P₁.b i - (P₁.f i : ℂ) * u))
        (fun j ↦ gammaPow (P₂.B j) (1 - P₂.b j - (P₂.f j : ℂ) * u))
        (RathieParams.blockSplitEquiv P₁.hm P₂.hm k) := by
    intro k; cases RathieParams.blockSplitEquiv P₁.hm P₂.hm k <;> simp
  have hs4 : ∀ k : Fin (p₁ + p₂),
      gammaPow (Sum.elim P₁.A P₂.A (RathieParams.blockSplitEquiv P₁.hn P₂.hn k))
        (Sum.elim P₁.a P₂.a (RathieParams.blockSplitEquiv P₁.hn P₂.hn k) +
          ((Sum.elim P₁.e P₂.e (RathieParams.blockSplitEquiv P₁.hn P₂.hn k) : ℝ) : ℂ) * u) =
      Sum.elim (fun i ↦ gammaPow (P₁.A i) (P₁.a i + (P₁.e i : ℂ) * u))
        (fun j ↦ gammaPow (P₂.A j) (P₂.a j + (P₂.e j : ℂ) * u))
        (RathieParams.blockSplitEquiv P₁.hn P₂.hn k) := by
    intro k; cases RathieParams.blockSplitEquiv P₁.hn P₂.hn k <;> simp
  simp_rw [hs1, hs2, hs3, hs4]
  rw [prod_blockSplit_lt P₁.hm P₂.hm, prod_blockSplit_lt P₁.hn P₂.hn,
    prod_blockSplit_ge P₁.hm P₂.hm, prod_blockSplit_ge P₁.hn P₂.hn]
  ring

private lemma hatIKernel_prodMellinParams_neg {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    (P₁ : RathieParams p₁ q₁ m₁ n₁) (P₂ : RathieParams p₂ q₂ m₂ n₂)
    {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (s u : ℂ) :
    hatIKernel (prodMellinParams P₁ P₂ hσ hμ s) (-u) =
      hatIKernel P₂ (-u) * hatIKernel P₁ (-((s - (μ : ℂ) * u) / (σ : ℂ))) := by
  rw [prodMellinParams, hatIKernel_concat_neg]
  congr 1
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  let Q := ((P₁.shift (s / (σ : ℂ))).reflect).scaleDiv (div_pos hσ hμ)
  have hQ_a : ∀ j : Fin q₁, Q.a j = 1 - (P₁.b j + s / (σ : ℂ) * (P₁.f j : ℂ)) := fun _ ↦ rfl
  have hQ_b : ∀ j : Fin p₁, Q.b j = 1 - (P₁.a j + s / (σ : ℂ) * (P₁.e j : ℂ)) := fun _ ↦ rfl
  have hQ_A : ∀ j : Fin q₁, Q.A j = P₁.B j := fun _ ↦ rfl
  have hQ_B : ∀ j : Fin p₁, Q.B j = P₁.A j := fun _ ↦ rfl
  have hQ_e : ∀ j : Fin q₁, (Q.e j : ℂ) = ((P₁.f j : ℂ) * (μ : ℂ)) / (σ : ℂ) := by
    intro j; change ((P₁.f j / (σ / μ) : ℝ) : ℂ) = _
    rw [div_div_eq_mul_div]; push_cast; ring
  have hQ_f : ∀ j : Fin p₁, (Q.f j : ℂ) = ((P₁.e j : ℂ) * (μ : ℂ)) / (σ : ℂ) := by
    intro j; change ((P₁.e j / (σ / μ) : ℝ) : ℂ) = _
    rw [div_div_eq_mul_div]; push_cast; ring
  have harg1 : ∀ j : Fin q₁, 1 - Q.a j - (Q.e j : ℂ) * u =
      P₁.b j + (P₁.f j : ℂ) * ((s - (μ : ℂ) * u) / (σ : ℂ)) := by
    intro j; rw [hQ_a, hQ_e]; field_simp [hσ_ne]; ring
  have harg2 : ∀ j : Fin p₁, Q.b j + (Q.f j : ℂ) * u =
      1 - P₁.a j - (P₁.e j : ℂ) * ((s - (μ : ℂ) * u) / (σ : ℂ)) := by
    intro j; rw [hQ_b, hQ_f]; field_simp [hσ_ne]; ring
  have harg3 : ∀ j : Fin q₁, Q.a j + (Q.e j : ℂ) * u =
      1 - P₁.b j - (P₁.f j : ℂ) * ((s - (μ : ℂ) * u) / (σ : ℂ)) := by
    intro j; rw [hQ_a, hQ_e]; field_simp [hσ_ne]; ring
  have harg4 : ∀ j : Fin p₁, 1 - Q.b j - (Q.f j : ℂ) * u =
      P₁.a j + (P₁.e j : ℂ) * ((s - (μ : ℂ) * u) / (σ : ℂ)) := by
    intro j; rw [hQ_b, hQ_f]; field_simp [hσ_ne]; ring
  change hatIKernel Q (-u) = _
  rw [hatIKernel_neg, hatIKernel_neg]
  simp_rw [hQ_A, hQ_B, harg1, harg2, harg3, harg4]
  ring

/-- **Section 3 — Equation `(24)` (repaired)**: for $\sigma, \mu, z_1, z_2 > 0$, admissible
abscissae $c_1, c_2$, and any $s \in \mathbb{C}$ such that
`(P₁.scaleDiv hσ).IsValidAbscissa (s.re - μ * c₂)`, the Mellin transform of the product
$\hat{I}_1(z_1 x^\sigma) \hat{I}_2(z_2 x^\mu)$ equals
$$\frac{1}{\sigma z_1^{s/\sigma}} \hat{I}_{q_1+p_2, p_1+q_2}^{n_1+m_2, m_1+n_2}
  \left[z_2 z_1^{-\mu/\sigma}\right].$$ -/
theorem mellin_hatIFunction_rpow_mul {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    {P₁ : RathieParams p₁ q₁ m₁ n₁} {P₂ : RathieParams p₂ q₂ m₂ n₂}
    (hP₁ : P₁.IsHatI) (hP₂ : P₂.IsHatI)
    (hdelta₁ : 0 < P₁.delta) (hdelta₂ : 0 < P₂.delta)
    {c₁ c₂ : ℝ} (hc₁ : P₁.IsValidAbscissa c₁) (hc₂ : P₂.IsValidAbscissa c₂)
    {σ μ z₁ z₂ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    {s : ℂ} (hs : (P₁.scaleDiv hσ).IsValidAbscissa (s.re - μ * c₂)) :
    mellin (fun x : ℝ ↦ hatIFunction P₁ c₁ (z₁ * x ^ σ) * hatIFunction P₂ c₂ (z₂ * x ^ μ)) s =
      (((1 / σ : ℝ) : ℂ) * ((z₁ : ℂ) ^ (-s / (σ : ℂ)))) *
        hatIFunction (prodMellinParams P₁ P₂ hσ hμ s) c₂ (z₂ * z₁ ^ (-μ / σ)) := by
  have hint₂ : Complex.VerticalIntegrable (fun u : ℂ ↦ hatIKernel P₂ (-u)) c₂ :=
    verticalIntegrable_hatIKernel_neg hP₂ hdelta₂ hc₂
  have hconv₁ : MellinConvergent (fun x : ℝ ↦ hatIFunction P₁ c₁ (z₁ * x ^ σ))
      ((s.re - μ * c₂ : ℝ) : ℂ) :=
    (hasMellin_hatIFunction_rpow hP₁ hdelta₁ hc₁ hσ hz₁ (by simpa using hs)).1
  have hhat₁_meas : AEStronglyMeasurable (fun x : ℝ ↦ hatIFunction P₁ c₁ (z₁ * x ^ σ))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hpow_c : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (1 - ((s.re - μ * c₂ : ℝ) : ℂ))) (Ioi 0) :=
      continuousOn_of_forall_continuousAt fun x hx ↦
        Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx.ne')
    refine ((hpow_c.aestronglyMeasurable measurableSet_Ioi).smul
      hconv₁.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change (x : ℂ) ^ (1 - ((s.re - μ * c₂ : ℝ) : ℂ)) •
      ((x : ℂ) ^ (((s.re - μ * c₂ : ℝ) : ℂ) - 1) • hatIFunction P₁ c₁ (z₁ * x ^ σ)) =
      hatIFunction P₁ c₁ (z₁ * x ^ σ)
    rw [smul_smul, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),
      sub_add_sub_cancel', sub_self, Complex.cpow_zero, one_smul]
  let F : ℝ → ℝ → ℂ := fun x t ↦
    (x : ℂ) ^ (s - 1) * hatIFunction P₁ c₁ (z₁ * x ^ σ) *
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (((z₂ * x ^ μ : ℝ) : ℂ) ^ (-((c₂ : ℂ) + (t : ℂ) * Complex.I)) *
        hatIKernel P₂ (-((c₂ : ℂ) + (t : ℂ) * Complex.I)))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hm1 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (s - 1) * hatIFunction P₁ c₁ (z₁ * p.1 ^ σ))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hpows : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1)) (Ioi 0) :=
        continuousOn_of_forall_continuousAt fun x hx ↦
          Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx.ne')
      exact ((hpows.aestronglyMeasurable measurableSet_Ioi).mul hhat₁_meas).comp_fst
    have hm2 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ hatIKernel P₂ (-((c₂ : ℂ) + (p.2 : ℂ) * Complex.I)))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      hint₂.aestronglyMeasurable.comp_snd
    have hcont_pow : ContinuousOn (fun p : ℝ × ℝ ↦
        (((z₂ * p.1 ^ μ : ℝ) : ℂ) ^ (-((c₂ : ℂ) + (p.2 : ℂ) * Complex.I))))
        (Ioi (0 : ℝ) ×ˢ univ) := by
      refine continuousOn_of_forall_continuousAt fun p hp ↦ ?_
      have hp1 : 0 < p.1 := hp.1
      have hpos : 0 < z₂ * p.1 ^ μ := mul_pos hz₂ (Real.rpow_pos_of_pos hp1 _)
      have hbase : ContinuousAt (fun q : ℝ × ℝ ↦ ((z₂ * q.1 ^ μ : ℝ) : ℂ)) p :=
        Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inl hp1.ne')).comp
            continuous_fst.continuousAt))
      have hexp : ContinuousAt (fun q : ℝ × ℝ ↦ -((c₂ : ℂ) + (q.2 : ℂ) * Complex.I)) p := by
        fun_prop
      exact ContinuousAt.cpow hbase hexp (Complex.ofReal_mem_slitPlane.mpr hpos)
    have hvol : ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) =
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioi (0 : ℝ) ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hm_pow : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        (((z₂ * p.1 ^ μ : ℝ) : ℂ) ^ (-((c₂ : ℂ) + (p.2 : ℂ) * Complex.I))))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      rw [hvol]
      exact hcont_pow.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
    exact ((hm1.mul aestronglyMeasurable_const).mul (hm_pow.mul hm2))
  let gx : ℝ → ℝ := fun x ↦ x ^ (s.re - μ * c₂ - 1) * ‖hatIFunction P₁ c₁ (z₁ * x ^ σ)‖
  let gt : ℝ → ℝ := fun t ↦
    (2 * Real.pi)⁻¹ * z₂ ^ (-c₂) * ‖hatIKernel P₂ (-((c₂ : ℂ) + (t : ℂ) * Complex.I))‖
  have hgx_int : IntegrableOn gx (Ioi 0) volume := by
    have hnorm := (mellin_convergent_iff_norm Subset.rfl measurableSet_Ioi hhat₁_meas).1 hconv₁
    simpa [gx, Complex.ofReal_re] using hnorm
  have hgt_int : Integrable gt volume :=
    hint₂.norm.const_mul ((2 * Real.pi)⁻¹ * z₂ ^ (-c₂))
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (hgx_int.mul_prod hgt_int).mono' hF_meas ?_
    have hx_ae : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), 0 < x :=
      ae_restrict_mem measurableSet_Ioi
    filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_fst.ae hx_ae] with p hp
    have hx0 : 0 < p.1 := hp
    have hzx_pos : 0 < z₂ * p.1 ^ μ := mul_pos hz₂ (Real.rpow_pos_of_pos hx0 _)
    dsimp only [Function.uncurry, F, gx, gt]
    rw [norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.sub_re, Complex.one_re,
      Complex.norm_cpow_eq_rpow_re_of_pos hzx_pos,
      Real.mul_rpow hz₂.le (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le]
    have hre_u : (-((c₂ : ℂ) + (p.2 : ℂ) * Complex.I)).re = -c₂ := by simp
    have hnorm_pi : ‖(((1 / (2 * Real.pi) : ℝ) : ℂ))‖ = (2 * Real.pi)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
    rw [hre_u, hnorm_pi]
    have hpow_eq : p.1 ^ (s.re - 1) * (z₂ ^ (-c₂) * p.1 ^ (μ * -c₂)) =
        p.1 ^ (s.re - μ * c₂ - 1) * z₂ ^ (-c₂) := by
      rw [mul_comm (z₂ ^ (-c₂)), ← mul_assoc, ← Real.rpow_add hx0]; congr 2; ring
    have heq_bd : p.1 ^ (s.re - 1) * ‖hatIFunction P₁ c₁ (z₁ * p.1 ^ σ)‖ * (2 * Real.pi)⁻¹ *
          (z₂ ^ (-c₂) * p.1 ^ (μ * -c₂) * ‖hatIKernel P₂ (-((c₂ : ℂ) + (p.2 : ℂ) * Complex.I))‖) =
        p.1 ^ (s.re - μ * c₂ - 1) * ‖hatIFunction P₁ c₁ (z₁ * p.1 ^ σ)‖ *
          ((2 * Real.pi)⁻¹ * z₂ ^ (-c₂) *
            ‖hatIKernel P₂ (-((c₂ : ℂ) + (p.2 : ℂ) * Complex.I))‖) := by
      calc p.1 ^ (s.re - 1) * ‖hatIFunction P₁ c₁ (z₁ * p.1 ^ σ)‖ * (2 * Real.pi)⁻¹ *
            (z₂ ^ (-c₂) * p.1 ^ (μ * -c₂) * ‖hatIKernel P₂ (-((c₂ : ℂ) + (p.2 : ℂ) * Complex.I))‖)
          = (p.1 ^ (s.re - 1) * (z₂ ^ (-c₂) * p.1 ^ (μ * -c₂))) *
              ‖hatIFunction P₁ c₁ (z₁ * p.1 ^ σ)‖ * (2 * Real.pi)⁻¹ *
              ‖hatIKernel P₂ (-((c₂ : ℂ) + (p.2 : ℂ) * Complex.I))‖ := by ring
        _ = _ := by rw [hpow_eq]; ring
    exact le_of_eq heq_bd
  have hlhs : mellin
      (fun x : ℝ ↦ hatIFunction P₁ c₁ (z₁ * x ^ σ) * hatIFunction P₂ c₂ (z₂ * x ^ μ)) s =
      ∫ x : ℝ in Ioi 0, ∫ t : ℝ, F x t := by
    conv_lhs => rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    change (x : ℂ) ^ (s - 1) •
      (hatIFunction P₁ c₁ (z₁ * x ^ σ) * hatIFunction P₂ c₂ (z₂ * x ^ μ)) = ∫ t : ℝ, F x t
    have hF_rw : (∫ t : ℝ, F x t) =
        ((x : ℂ) ^ (s - 1) * hatIFunction P₁ c₁ (z₁ * x ^ σ) *
          ((1 / (2 * Real.pi) : ℝ) : ℂ)) *
          ∫ t : ℝ, (((z₂ * x ^ μ : ℝ) : ℂ) ^ (-((c₂ : ℂ) + (t : ℂ) * Complex.I)) •
            hatIKernel P₂ (-((c₂ : ℂ) + (t : ℂ) * Complex.I))) := by
      rw [← MeasureTheory.integral_const_mul]; rfl
    rw [hF_rw, smul_eq_mul, hatIFunction_apply P₂, mellinInv, real_smul]; ring
  rw [hlhs, MeasureTheory.integral_integral_swap hF_int]
  have hinner : ∀ t : ℝ, (∫ x : ℝ in Ioi 0, F x t) =
      (((1 / σ : ℝ) : ℂ) * ((z₁ : ℂ) ^ (-s / (σ : ℂ)))) *
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (((z₂ * z₁ ^ (-μ / σ) : ℝ) : ℂ) ^ (-((c₂ : ℂ) + (t : ℂ) * Complex.I)) *
            hatIKernel (prodMellinParams P₁ P₂ hσ hμ s)
              (-((c₂ : ℂ) + (t : ℂ) * Complex.I)))) := by
    intro t
    let u : ℂ := (c₂ : ℂ) + (t : ℂ) * Complex.I
    have hsplit : EqOn (fun x : ℝ ↦ F x t)
        (fun x : ℝ ↦
          (((1 / (2 * Real.pi) : ℝ) : ℂ) * (z₂ : ℂ) ^ (-u) * hatIKernel P₂ (-u)) *
            ((x : ℂ) ^ ((s - (μ : ℂ) * u) - 1) • hatIFunction P₁ c₁ (z₁ * x ^ σ))) (Ioi 0) := by
      intro x hx
      have hx0 : 0 < x := hx
      dsimp only [F, u]
      rw [smul_eq_mul, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hz₂.le (Real.rpow_nonneg hx0.le _),
        ← Complex.cpow_mul_ofReal_nonneg hx0.le]
      have hxp : (x : ℂ) ^ (s - 1) * (x : ℂ) ^ ((μ : ℂ) * -((c₂ : ℂ) + (t : ℂ) * Complex.I)) =
          (x : ℂ) ^ (s - (μ : ℂ) * ((c₂ : ℂ) + (t : ℂ) * Complex.I) - 1) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne')]; congr 1; ring
      calc (x : ℂ) ^ (s - 1) * hatIFunction P₁ c₁ (z₁ * x ^ σ) *
            ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ((z₂ : ℂ) ^ (-((c₂ : ℂ) + (t : ℂ) * Complex.I)) *
              (x : ℂ) ^ ((μ : ℂ) * -((c₂ : ℂ) + (t : ℂ) * Complex.I)) *
              hatIKernel P₂ (-((c₂ : ℂ) + (t : ℂ) * Complex.I)))
          = ((1 / (2 * Real.pi) : ℝ) : ℂ) * (z₂ : ℂ) ^ (-((c₂ : ℂ) + (t : ℂ) * Complex.I)) *
              hatIKernel P₂ (-((c₂ : ℂ) + (t : ℂ) * Complex.I)) *
              (((x : ℂ) ^ (s - 1) * (x : ℂ) ^ ((μ : ℂ) * -((c₂ : ℂ) + (t : ℂ) * Complex.I))) *
                hatIFunction P₁ c₁ (z₁ * x ^ σ)) := by ring
        _ = _ := by rw [hxp]
    rw [setIntegral_congr_fun measurableSet_Ioi hsplit, MeasureTheory.integral_const_mul, ← mellin]
    have hs_re : (s - (μ : ℂ) * u).re = s.re - μ * c₂ := by
      simp [u, sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
    have hm1 := mellin_hatIFunction_rpow hP₁ hdelta₁ hc₁ hσ hz₁ (by rwa [hs_re])
    rw [hm1]
    have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    have harg_eq : -(s - (μ : ℂ) * u) / (σ : ℂ) = -((s - (μ : ℂ) * u) / (σ : ℂ)) := by
      field_simp [hσ_ne]
    have hz_comb : (z₂ : ℂ) ^ (-u) * (z₁ : ℂ) ^ (-(s - (μ : ℂ) * u) / (σ : ℂ)) =
        (z₁ : ℂ) ^ (-s / (σ : ℂ)) * (((z₂ * z₁ ^ (-μ / σ) : ℝ) : ℂ) ^ (-u)) := by
      rw [Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hz₂.le (Real.rpow_nonneg hz₁.le _),
        ← Complex.cpow_mul_ofReal_nonneg hz₁.le,
        ← mul_assoc ((z₁ : ℂ) ^ (-s / (σ : ℂ))),
        mul_comm ((z₁ : ℂ) ^ (-s / (σ : ℂ))) ((z₂ : ℂ) ^ (-u)),
        mul_assoc ((z₂ : ℂ) ^ (-u)),
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hz₁.ne')]
      congr 1; congr 1; push_cast; field_simp [hσ_ne]; ring
    rw [hatIKernel_prodMellinParams_neg P₁ P₂ hσ hμ s u]
    calc ((1 / (2 * Real.pi) : ℝ) : ℂ) * (z₂ : ℂ) ^ (-u) * hatIKernel P₂ (-u) *
          (((1 / σ : ℝ) : ℂ) * (z₁ : ℂ) ^ (-(s - (μ : ℂ) * u) / (σ : ℂ)) *
            hatIKernel P₁ (-(s - (μ : ℂ) * u) / (σ : ℂ)))
        = (((1 / σ : ℝ) : ℂ) * ((z₂ : ℂ) ^ (-u) * (z₁ : ℂ) ^ (-(s - (μ : ℂ) * u) / (σ : ℂ)))) *
            (((1 / (2 * Real.pi) : ℝ) : ℂ) *
              (hatIKernel P₂ (-u) * hatIKernel P₁ (-((s - (μ : ℂ) * u) / (σ : ℂ))))) := by
          rw [harg_eq]; ring
      _ = (((1 / σ : ℝ) : ℂ) * ((z₁ : ℂ) ^ (-s / (σ : ℂ)))) *
            (((1 / (2 * Real.pi) : ℝ) : ℂ) *
              (((z₂ * z₁ ^ (-μ / σ) : ℝ) : ℂ) ^ (-u) *
                (hatIKernel P₂ (-u) * hatIKernel P₁ (-((s - (μ : ℂ) * u) / (σ : ℂ)))))) := by
          rw [hz_comb]; ring
  simp_rw [hinner]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    hatIFunction_apply, mellinInv, real_smul]
  rfl

end SectionThree

end Papers.arxiv_2407_14554
