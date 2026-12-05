module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Lassak, "Spherical quadrilateral with
   three right angles and its application for diameter of extreme points of a convex body",
   arXiv:2412.12388, https://arxiv.org/abs/2412.12388. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12388.Lunes

/-!
# Simplex Boundary Reduction and Quadratic Form Bounds (`arXiv:2412.12388` Section 4)

Barycentric 2-simplex boundary-chord reduction and homogeneous quadratic-form inequalities
supporting the regularity and diameter calculation of the regular spherical triangle $T(\delta)$ of
side length $2\varphi(\delta)$ and altitude $\delta$ in Section 4 of Marek Lassak
(`arXiv:2412.12388`).

## Main declarations

- `Papers.arxiv_2412_12388.simplex_boundary_reduction`: any two distinct points on the standard
  2-simplex $\Delta^2$ lie in order along a segment joining two boundary points of $\Delta^2$.
- `Papers.arxiv_2412_12388.boundary_pair_inner_ge_cos_delta`: for $\delta \in (\pi / 2, \pi)$ and
  any two boundary points $u, v \in \partial \Delta^2$, the Gram quadratic form $B$ with
  off-diagonal entry $\cos(2\varphi(\delta))$ is strictly positive on $u$ and $v$ and satisfies
  $\cos\delta \sqrt{B(u, u) B(v, v)} \le B(u, v)$.

## Source correspondence

- `SphericalQuadrilateralJUNE25h++.TEX`, Section 4 (Sharpness of Theorem 2, regular spherical
  triangle $T(\delta)$ diameter argument, lines 536–550), `arXiv:2412.12388` (dated `2025-06-26`).
-/

public section

namespace Papers.arxiv_2412_12388

open Real Set

/-! ### Simplex boundary reduction and quadratic-form inequality -/

private lemma quad_form_boundary_ineq {B s t : ℝ} (hB0 : 0 < B) (hB12 : B < 1 / 2)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : (1 + B) * s * t ≤ B) :
    (1 - B) * (B - (1 + B) * s * t) ^ 2 ≤
      2 * B ^ 2 * (1 - 2 * (1 + B) * s * (1 - s)) * (1 - 2 * (1 + B) * t * (1 - t)) := by
  set A := 1 + B
  have hA_pos : 0 < A := by linarith
  have hM_pos : 0 < 1 - B := by linarith
  have hquarter : ∀ s' t' : ℝ,
      s' ∈ Icc (0 : ℝ) (1 / 2) → t' ∈ Icc (0 : ℝ) (1 / 2) → A * s' * t' ≤ B →
      (1 - B) * (B - A * s' * t') ^ 2 ≤
        2 * B ^ 2 * (1 - 2 * A * s' * (1 - s')) * (1 - 2 * A * t' * (1 - t')) := by
    intro s' t' hs' ht' hst'
    set Y := 1 - 2 * A * t' * (1 - t')
    have hY_ge : (1 - B) / 2 ≤ Y := by
      have h1 : t' * (1 - t') ≤ 1 / 4 := by nlinarith [sq_nonneg (t' - 1 / 2)]
      dsimp only [Y, A]
      nlinarith
    have hY_pos : 0 < Y := by linarith
    set c2 := 4 * A * B ^ 2 * Y - (1 - B) * A ^ 2 * t' ^ 2
    set c1 := -4 * A * B ^ 2 * Y + 2 * (1 - B) * A * B * t'
    set c0 := B ^ 2 * A * (1 - 2 * t') ^ 2
    have hP_eq : ∀ u : ℝ,
        2 * B ^ 2 * (1 - 2 * A * u * (1 - u)) * Y - (1 - B) * (B - A * u * t') ^ 2 =
          c2 * u ^ 2 + c1 * u + c0 := by
      intro u
      dsimp only [c2, c1, c0, Y, A]
      ring
    suffices hnonneg : 0 ≤ c2 * s' ^ 2 + c1 * s' + c0 by
      rw [← hP_eq s'] at hnonneg
      linarith
    have hc0_nn : 0 ≤ c0 := by positivity
    have hP_half : A * (1 / 2) * t' ≤ B → 0 ≤ c2 * (1 / 2) ^ 2 + c1 * (1 / 2) + c0 := by
      intro ht_half
      rw [← hP_eq (1 / 2)]
      have hfac : 2 * B ^ 2 * (1 - 2 * A * (1 / 2) * (1 - 1 / 2)) * Y -
          (1 - B) * (B - A * (1 / 2) * t') ^ 2 =
          (1 - B) * A * t' * (B * (1 - 2 * B) - (A / 4 - 2 * B ^ 2) * t') := by
        dsimp only [Y, A]
        ring
      rw [hfac]
      refine mul_nonneg (mul_nonneg (mul_nonneg hM_pos.le hA_pos.le) ht'.1) ?_
      by_cases hcoef : 0 ≤ A / 4 - 2 * B ^ 2
      · have hle : (A / 4 - 2 * B ^ 2) * t' ≤ (A / 4 - 2 * B ^ 2) * (2 * B / A) := by
          refine mul_le_mul_of_nonneg_left ?_ hcoef
          rw [le_div_iff₀ hA_pos]
          linarith
        have hpos_rem : 0 ≤ B * (1 - 2 * B) - (A / 4 - 2 * B ^ 2) * (2 * B / A) := by
          have hid : B * (1 - 2 * B) - (A / 4 - 2 * B ^ 2) * (2 * B / A) =
              B * ((1 - 2 * B) ^ 2 + B) / (2 * A) := by
            dsimp only [A]
            field_simp [show (1 + B : ℝ) ≠ 0 by linarith]
            ring
          rw [hid]
          exact div_nonneg (mul_nonneg hB0.le (add_nonneg (sq_nonneg _) hB0.le)) (by linarith)
        linarith
      · push Not at hcoef
        have : (A / 4 - 2 * B ^ 2) * t' ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcoef.le ht'.1
        have : 0 ≤ B * (1 - 2 * B) := mul_nonneg hB0.le (by linarith)
        linarith
    by_cases hc2 : c2 ≤ 0
    · by_cases ht0 : t' = 0
      · have hP0 : 0 ≤ c2 * (1 / 2) ^ 2 + c1 * (1 / 2) + c0 :=
          hP_half (by simp [ht0, hB0.le])
        have hconc : c2 * s' ^ 2 + c1 * s' + c0 =
            (1 - 2 * s') * c0 + (2 * s') * (c2 * (1 / 2) ^ 2 + c1 * (1 / 2) + c0) -
              c2 * s' * (1 / 2 - s') := by ring
        rw [hconc]
        have h1 : 0 ≤ (1 - 2 * s') * c0 := mul_nonneg (by linarith [hs'.2]) hc0_nn
        have h2 : 0 ≤ (2 * s') * (c2 * (1 / 2) ^ 2 + c1 * (1 / 2) + c0) :=
          mul_nonneg (by linarith [hs'.1]) hP0
        have h3 : 0 ≤ -c2 * s' * (1 / 2 - s') := by
          have : 0 ≤ (-c2) * s' * (1 / 2 - s') :=
            mul_nonneg (mul_nonneg (neg_nonneg.mpr hc2) hs'.1) (by linarith [hs'.2])
          linarith
        linarith
      · have ht_pos : 0 < t' := lt_of_le_of_ne ht'.1 (Ne.symm ht0)
        set s_hi := min (1 / 2 : ℝ) (B / (A * t'))
        have hs_hi_pos : 0 < s_hi := lt_min (by norm_num) (div_pos hB0 (by positivity))
        have hs_le_shi : s' ≤ s_hi := by
          refine le_min hs'.2 ((le_div_iff₀ (by positivity)).mpr ?_)
          calc s' * (A * t') = A * s' * t' := by ring
            _ ≤ B := hst'
        have hP_shi : 0 ≤ c2 * s_hi ^ 2 + c1 * s_hi + c0 := by
          dsimp only [s_hi]
          rcases min_cases (1 / 2 : ℝ) (B / (A * t')) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1]
            exact hP_half (by have := (le_div_iff₀ (by positivity)).mp h2; linarith)
          · rw [h1, ← hP_eq (B / (A * t'))]
            have hzero : B - A * (B / (A * t')) * t' = 0 := by
              field_simp [hA_pos.ne', ht_pos.ne']; ring
            rw [hzero]
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              mul_zero, sub_zero]
            have hshi_lt : B / (A * t') < 1 / 2 := h2
            have h2B : 0 ≤ 1 - 2 * A * (B / (A * t')) * (1 - B / (A * t')) := by
              have hle14 : (B / (A * t')) * (1 - B / (A * t')) ≤ 1 / 4 := by
                nlinarith [sq_nonneg (B / (A * t') - 1 / 2)]
              dsimp only [A]
              nlinarith
            exact mul_nonneg (mul_nonneg (by positivity) h2B) hY_pos.le
        have hconc : s_hi * (c2 * s' ^ 2 + c1 * s' + c0) =
            (s_hi - s') * c0 + s' * (c2 * s_hi ^ 2 + c1 * s_hi + c0) -
              c2 * s' * (s_hi - s') * s_hi := by ring
        have hprod : 0 ≤ s_hi * (c2 * s' ^ 2 + c1 * s' + c0) := by
          rw [hconc]
          have h1 : 0 ≤ (s_hi - s') * c0 := mul_nonneg (sub_nonneg.mpr hs_le_shi) hc0_nn
          have h2 : 0 ≤ s' * (c2 * s_hi ^ 2 + c1 * s_hi + c0) := mul_nonneg hs'.1 hP_shi
          have h3 : 0 ≤ -c2 * s' * (s_hi - s') * s_hi := by
            have : 0 ≤ (-c2) * s' * (s_hi - s') * s_hi :=
              mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hc2) hs'.1)
                (sub_nonneg.mpr hs_le_shi)) hs_hi_pos.le
            linarith
          linarith
        exact nonneg_of_mul_nonneg_right hprod hs_hi_pos
    · push Not at hc2
      by_cases hc1 : 0 ≤ c1
      · exact add_nonneg (add_nonneg (mul_nonneg hc2.le (sq_nonneg _)) (mul_nonneg hc1 hs'.1))
          hc0_nn
      · push Not at hc1
        by_cases ht0 : t' = 0
        · rw [← hP_eq s']
          have h0 : 2 * B ^ 2 * (1 - 2 * A * s' * (1 - s')) * Y -
              (1 - B) * (B - A * s' * t') ^ 2 = B ^ 2 * A * (1 - 2 * s') ^ 2 := by
            dsimp only [Y, A]
            rw [ht0]
            ring
          rw [h0]
          positivity
        · have ht_pos : 0 < t' := lt_of_le_of_ne ht'.1 (Ne.symm ht0)
          set D := 2 * B * Y - (1 - B) * t'
          have hD_nn : 0 ≤ D := by
            have hc1_eq : c1 = -2 * A * B * D := by dsimp only [c1, D, Y, A]; ring
            rw [hc1_eq] at hc1
            have hpos : 0 < 2 * A * B := by positivity
            nlinarith
          set Q := 4 * B * Y * (1 - 2 * B + 2 * B * t') - t' * (A * (1 - 2 * t') ^ 2 + 1 - B)
          have hAQ : A * Q = 2 * (1 - 2 * B) * D +
              4 * (1 - 2 * B) * (A * t' - B) ^ 2 * (1 - (1 + 2 * B) * t') := by
            dsimp only [Q, D, Y, A]
            ring
          have hQ_nn : 0 ≤ Q := by
            have h12B : 0 < 1 - 2 * B := by linarith
            have h1t : 0 ≤ 1 - (1 + 2 * B) * t' := by nlinarith [ht'.1, ht'.2]
            have hAQ_nn : 0 ≤ A * Q := by
              rw [hAQ]
              positivity
            exact nonneg_of_mul_nonneg_right hAQ_nn hA_pos
          have hdisc : 4 * c2 * c0 - c1 ^ 2 = 4 * A ^ 2 * B ^ 2 * (1 - B) * t' * Q := by
            dsimp only [c2, c1, c0, Q, Y, A]
            ring
          have hdisc_nn : 0 ≤ 4 * c2 * c0 - c1 ^ 2 := by
            rw [hdisc]
            positivity
          have h4c2 : 4 * c2 * (c2 * s' ^ 2 + c1 * s' + c0) =
              (2 * c2 * s' + c1) ^ 2 + (4 * c2 * c0 - c1 ^ 2) := by ring
          have hprod : 0 ≤ 4 * c2 * (c2 * s' ^ 2 + c1 * s' + c0) := by
            rw [h4c2]
            positivity
          exact nonneg_of_mul_nonneg_right hprod (by linarith)
  set s' := min s (1 - s)
  set t' := min t (1 - t)
  have hs'_mem : s' ∈ Icc (0 : ℝ) (1 / 2) := by
    refine ⟨le_min hs.1 (sub_nonneg.mpr hs.2), ?_⟩
    dsimp only [s']
    rcases le_total s (1 - s) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have ht'_mem : t' ∈ Icc (0 : ℝ) (1 / 2) := by
    refine ⟨le_min ht.1 (sub_nonneg.mpr ht.2), ?_⟩
    dsimp only [t']
    rcases le_total t (1 - t) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hs'_le : s' ≤ s := min_le_left _ _
  have ht'_le : t' ≤ t := min_le_left _ _
  have hst' : A * s' * t' ≤ B := by
    calc A * s' * t' ≤ A * s * t := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hs'_le hA_pos.le) ht'_le ht'_mem.1
            (mul_nonneg hA_pos.le hs.1)
      _ ≤ B := hst
  have hs_sym : s' * (1 - s') = s * (1 - s) := by
    rcases le_total s (1 - s) with h | h
    · rw [show s' = s from min_eq_left h]
    · rw [show s' = 1 - s from min_eq_right h]; ring
  have ht_sym : t' * (1 - t') = t * (1 - t) := by
    rcases le_total t (1 - t) with h | h
    · rw [show t' = t from min_eq_left h]
    · rw [show t' = 1 - t from min_eq_right h]; ring
  have hB_le : (B - A * s * t) ^ 2 ≤ (B - A * s' * t') ^ 2 := by
    have h1 : 0 ≤ B - A * s * t := sub_nonneg.mpr hst
    have h2 : B - A * s * t ≤ B - A * s' * t' := by
      have : A * s' * t' ≤ A * s * t :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs'_le hA_pos.le) ht'_le ht'_mem.1
          (mul_nonneg hA_pos.le hs.1)
      linarith
    nlinarith
  have hq := hquarter s' t' hs'_mem ht'_mem hst'
  rw [mul_assoc (2 * A) s', hs_sym, ← mul_assoc (2 * A),
    mul_assoc (2 * A) t', ht_sym, ← mul_assoc (2 * A)] at hq
  have h1 : (1 - B) * (B - A * s * t) ^ 2 ≤ (1 - B) * (B - A * s' * t') ^ 2 :=
    mul_le_mul_of_nonneg_left hB_le hM_pos.le
  linarith

/-- Extending the line through any two distinct points $(u_1, u_2, u_3)$ and $(v_1, v_2, v_3)$ of
the standard 2-simplex $\Delta^2 = \{(x_1, x_2, x_3) \ge 0 \mid x_1 + x_2 + x_3 = 1\}$ expresses
both points as ordered convex combinations along a chord between two boundary points $u', v' \in
\partial \Delta^2$ (each having at least one vanishing coordinate). -/
theorem simplex_boundary_reduction
    {u₁ u₂ u₃ v₁ v₂ v₃ : ℝ}
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hu₃ : 0 ≤ u₃) (hu_sum : u₁ + u₂ + u₃ = 1)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv₃ : 0 ≤ v₃) (hv_sum : v₁ + v₂ + v₃ = 1)
    (hne : u₁ ≠ v₁ ∨ u₂ ≠ v₂ ∨ u₃ ≠ v₃) :
    ∃ (u'₁ u'₂ u'₃ v'₁ v'₂ v'₃ a b : ℝ),
      0 ≤ u'₁ ∧ 0 ≤ u'₂ ∧ 0 ≤ u'₃ ∧ u'₁ + u'₂ + u'₃ = 1 ∧
      (u'₁ = 0 ∨ u'₂ = 0 ∨ u'₃ = 0) ∧
      0 ≤ v'₁ ∧ 0 ≤ v'₂ ∧ 0 ≤ v'₃ ∧ v'₁ + v'₂ + v'₃ = 1 ∧
      (v'₁ = 0 ∨ v'₂ = 0 ∨ v'₃ = 0) ∧
      a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧ a ≤ b ∧
      u₁ = (1 - a) * u'₁ + a * v'₁ ∧ u₂ = (1 - a) * u'₂ + a * v'₂ ∧
      u₃ = (1 - a) * u'₃ + a * v'₃ ∧
      v₁ = (1 - b) * u'₁ + b * v'₁ ∧ v₂ = (1 - b) * u'₂ + b * v'₂ ∧
      v₃ = (1 - b) * u'₃ + b * v'₃ := by
  let d : Fin 3 → ℝ := ![v₁ - u₁, v₂ - u₂, v₃ - u₃]
  let u : Fin 3 → ℝ := ![u₁, u₂, u₃]
  have hd_sum : d 0 + d 1 + d 2 = 0 := by
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  have hd_nz : ∃ i : Fin 3, d i ≠ 0 := by
    rcases hne with h | h | h
    · exact ⟨0, sub_ne_zero.mpr h.symm⟩
    · exact ⟨1, sub_ne_zero.mpr h.symm⟩
    · exact ⟨2, sub_ne_zero.mpr h.symm⟩
  have hpos_ex : ∃ i : Fin 3, 0 < d i := by
    rcases hd_nz with ⟨i0, hi0⟩
    by_contra hall; push Not at hall
    have h0 : d 0 ≤ 0 := hall 0
    have h1 : d 1 ≤ 0 := hall 1
    have h2 : d 2 ≤ 0 := hall 2
    have hsum_neg : d 0 + d 1 + d 2 = 0 := hd_sum
    have : ∀ j : Fin 3, d j = 0 := fun j ↦ by
      fin_cases j <;> dsimp <;> linarith
    exact hi0 (this i0)
  have hneg_ex : ∃ i : Fin 3, d i < 0 := by
    rcases hd_nz with ⟨i0, hi0⟩
    by_contra hall; push Not at hall
    have h0 : 0 ≤ d 0 := hall 0
    have h1 : 0 ≤ d 1 := hall 1
    have h2 : 0 ≤ d 2 := hall 2
    have : ∀ j : Fin 3, d j = 0 := fun j ↦ by
      fin_cases j <;> dsimp <;> linarith
    exact hi0 (this i0)
  have hv_eq : ∀ i : Fin 3, 0 ≤ u i + d i := fun i ↦ by
    fin_cases i
    · simpa [u, d] using hv₁
    · simpa [u, d] using hv₂
    · simpa [u, d] using hv₃
  have hu_nn : ∀ i : Fin 3, 0 ≤ u i := fun i ↦ by
    fin_cases i <;> assumption
  let Spos : Finset (Fin 3) := Finset.univ.filter (fun i ↦ 0 < d i)
  let Sneg : Finset (Fin 3) := Finset.univ.filter (fun i ↦ d i < 0)
  have hSpos_ne : Spos.Nonempty := by
    rcases hpos_ex with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hSneg_ne : Sneg.Nonempty := by
    rcases hneg_ex with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let r : Fin 3 → ℝ := fun i ↦ -u i / d i
  obtain ⟨imin, himin_mem, himin_max⟩ := Spos.exists_max_image r hSpos_ne
  obtain ⟨imax, himax_mem, himax_min⟩ := Sneg.exists_min_image r hSneg_ne
  set tmin := r imin
  set tmax := r imax
  have himin_pos : 0 < d imin := (Finset.mem_filter.mp himin_mem).2
  have himax_neg : d imax < 0 := (Finset.mem_filter.mp himax_mem).2
  have htmin_le0 : tmin ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hu_nn imin))
    himin_pos.le
  have h1_le_tmax : 1 ≤ tmax := by
    dsimp only [tmax, r]
    rw [one_le_div_of_neg himax_neg]
    linarith [hv_eq imax]
  have hlen_pos : 0 < tmax - tmin := by linarith
  have hu'_nn : ∀ i : Fin 3, 0 ≤ u i + tmin * d i := by
    intro i
    rcases lt_trichotomy (d i) 0 with hlt | heq | hgt
    · nlinarith [hu_nn i, htmin_le0]
    · simp [heq, hu_nn i]
    · have hi_mem : i ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
      have hle := himin_max i hi_mem
      have hr : r i ≤ tmin := hle
      have : -u i ≤ tmin * d i := by
        dsimp only [r] at hr
        exact (div_le_iff₀ hgt).mp hr
      linarith
  have hv'_nn : ∀ i : Fin 3, 0 ≤ u i + tmax * d i := by
    intro i
    rcases lt_trichotomy (d i) 0 with hlt | heq | hgt
    · have hi_mem : i ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      have hle := himax_min i hi_mem
      have hr : tmax ≤ r i := hle
      have : tmax * d i ≥ -u i := by
        dsimp only [r] at hr
        have h1 := mul_le_mul_of_nonpos_right hr hlt.le
        have hd_ne : d i ≠ 0 := hlt.ne
        calc tmax * d i ≥ r i * d i := h1
          _ = -u i := by dsimp only [r]; field_simp [hd_ne]
      linarith
    · simp [heq, hu_nn i]
    · nlinarith [hu_nn i, h1_le_tmax]
  have hu'_zero : u imin + tmin * d imin = 0 := by
    dsimp only [tmin, r]
    field_simp [himin_pos.ne']
    ring
  have hv'_zero : u imax + tmax * d imax = 0 := by
    dsimp only [tmax, r]
    field_simp [himax_neg.ne]
    ring
  set a := (0 - tmin) / (tmax - tmin)
  set b := (1 - tmin) / (tmax - tmin)
  have ha_mem : a ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith) hlen_pos.le
    · rw [div_le_one hlen_pos]; linarith
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith) hlen_pos.le
    · rw [div_le_one hlen_pos]; linarith
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hlen_pos.le
  refine ⟨u 0 + tmin * d 0, u 1 + tmin * d 1, u 2 + tmin * d 2,
    u 0 + tmax * d 0, u 1 + tmax * d 1, u 2 + tmax * d 2, a, b,
    hu'_nn 0, hu'_nn 1, hu'_nn 2, ?_, ?_,
    hv'_nn 0, hv'_nn 1, hv'_nn 2, ?_, ?_,
    ha_mem, hb_mem, hab, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : u 0 + u 1 + u 2 = 1 := hu_sum
    calc (u 0 + tmin * d 0) + (u 1 + tmin * d 1) + (u 2 + tmin * d 2)
        = (u 0 + u 1 + u 2) + tmin * (d 0 + d 1 + d 2) := by ring
      _ = 1 := by rw [this, hd_sum]; ring
  · fin_cases imin
    · exact Or.inl hu'_zero
    · exact Or.inr (Or.inl hu'_zero)
    · exact Or.inr (Or.inr hu'_zero)
  · have : u 0 + u 1 + u 2 = 1 := hu_sum
    calc (u 0 + tmax * d 0) + (u 1 + tmax * d 1) + (u 2 + tmax * d 2)
        = (u 0 + u 1 + u 2) + tmax * (d 0 + d 1 + d 2) := by ring
      _ = 1 := by rw [this, hd_sum]; ring
  · fin_cases imax
    · exact Or.inl hv'_zero
    · exact Or.inr (Or.inl hv'_zero)
    · exact Or.inr (Or.inr hv'_zero)
  · dsimp only [a]
    change u₁ = (1 - (0 - tmin) / (tmax - tmin)) * (u₁ + tmin * (v₁ - u₁)) +
      ((0 - tmin) / (tmax - tmin)) * (u₁ + tmax * (v₁ - u₁))
    field_simp [hlen_pos.ne']; ring
  · dsimp only [a]
    change u₂ = (1 - (0 - tmin) / (tmax - tmin)) * (u₂ + tmin * (v₂ - u₂)) +
      ((0 - tmin) / (tmax - tmin)) * (u₂ + tmax * (v₂ - u₂))
    field_simp [hlen_pos.ne']; ring
  · dsimp only [a]
    change u₃ = (1 - (0 - tmin) / (tmax - tmin)) * (u₃ + tmin * (v₃ - u₃)) +
      ((0 - tmin) / (tmax - tmin)) * (u₃ + tmax * (v₃ - u₃))
    field_simp [hlen_pos.ne']; ring
  · dsimp only [b]
    change v₁ = (1 - (1 - tmin) / (tmax - tmin)) * (u₁ + tmin * (v₁ - u₁)) +
      ((1 - tmin) / (tmax - tmin)) * (u₁ + tmax * (v₁ - u₁))
    field_simp [hlen_pos.ne']; ring
  · dsimp only [b]
    change v₂ = (1 - (1 - tmin) / (tmax - tmin)) * (u₂ + tmin * (v₂ - u₂)) +
      ((1 - tmin) / (tmax - tmin)) * (u₂ + tmax * (v₂ - u₂))
    field_simp [hlen_pos.ne']; ring
  · dsimp only [b]
    change v₃ = (1 - (1 - tmin) / (tmax - tmin)) * (u₃ + tmin * (v₃ - u₃)) +
      ((1 - tmin) / (tmax - tmin)) * (u₃ + tmax * (v₃ - u₃))
    field_simp [hlen_pos.ne']; ring

private lemma boundary_same_edge_ineq {c₂ B a₁ a₂ b₁ b₂ : ℝ}
    (hB0 : 0 < B) (hB12 : B < 1 / 2) (hc2 : c₂ = -B)
    (hasum : a₁ + a₂ = 1) (hbsum : b₁ + b₂ = 1)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hlt : (1 - c₂) * (a₁ * b₁ + a₂ * b₂) + c₂ < 0) :
    (1 - B) * ((1 - c₂) * (a₁ * b₁ + a₂ * b₂) + c₂) ^ 2 ≤
      2 * B ^ 2 * ((1 - c₂) * (a₁ ^ 2 + a₂ ^ 2) + c₂) *
        ((1 - c₂) * (b₁ ^ 2 + b₂ ^ 2) + c₂) := by
  set x := a₁ - a₂
  set y := b₁ - b₂
  set p := (1 + c₂) / 2
  set q := (1 - c₂) / 2
  have hp_pos : 0 < p := by dsimp only [p]; linarith
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have h1xy : 0 ≤ 1 + x * y := by
    have hid2 : 1 + x * y = 2 * (a₁ * b₁ + a₂ * b₂) := by
      have : (a₁ + a₂) * (b₁ + b₂) = 1 := by rw [hasum, hbsum, one_mul]
      dsimp only [x, y]; linarith
    rw [hid2]
    have hnn : 0 ≤ a₁ * b₁ + a₂ * b₂ :=
      add_nonneg (mul_nonneg ha₁ hb₁) (mul_nonneg ha₂ hb₂)
    linarith
  have hBu : (1 - c₂) * (a₁ ^ 2 + a₂ ^ 2) + c₂ = p + q * x ^ 2 := by
    have hsq : a₁ ^ 2 + a₂ ^ 2 = (1 + x ^ 2) / 2 := by
      have : (a₁ + a₂) ^ 2 = 1 := by rw [hasum, one_pow]
      dsimp only [x]; linarith
    rw [hsq]; dsimp only [p, q]; ring
  have hBv : (1 - c₂) * (b₁ ^ 2 + b₂ ^ 2) + c₂ = p + q * y ^ 2 := by
    have hsq : b₁ ^ 2 + b₂ ^ 2 = (1 + y ^ 2) / 2 := by
      have : (b₁ + b₂) ^ 2 = 1 := by rw [hbsum, one_pow]
      dsimp only [y]; linarith
    rw [hsq]; dsimp only [p, q]; ring
  have hBuv_e : (1 - c₂) * (a₁ * b₁ + a₂ * b₂) + c₂ = p + q * x * y := by
    have hid2 : a₁ * b₁ + a₂ * b₂ = (1 + x * y) / 2 := by
      have : (a₁ + a₂) * (b₁ + b₂) = 1 := by rw [hasum, hbsum, one_mul]
      dsimp only [x, y]; linarith
    rw [hid2]; dsimp only [p, q]; ring
  have hmid_nn : 0 ≤ p - q * x * y := by
    have hlt2 : p + q * x * y < 0 := hBuv_e ▸ hlt
    linarith [hp_pos]
  have hcs : (p - q * x * y) ^ 2 ≤ (p + q * x ^ 2) * (p + q * y ^ 2) := by
    have hid : (p + q * x ^ 2) * (p + q * y ^ 2) - (p - q * x * y) ^ 2 =
        p * q * (x + y) ^ 2 := by ring
    have hrem : 0 ≤ p * q * (x + y) ^ 2 := by positivity
    linarith
  have hneg_ineq : -(p + q * x * y) ≤ (q - p) * (p - q * x * y) := by
    have hpq1 : p + q = 1 := by dsimp only [p, q]; ring
    have hid : (q - p) * (p - q * x * y) - (-(p + q * x * y)) =
        2 * p * q * (1 + x * y) := by
      calc (q - p) * (p - q * x * y) - (-(p + q * x * y))
          = p * (q - p + (p + q)) + q * ((p + q) - q + p) * x * y := by
              rw [hpq1]; ring
        _ = 2 * p * q * (1 + x * y) := by ring
    have hrem : 0 ≤ 2 * p * q * (1 + x * y) := by positivity
    linarith
  have hsq_b : (p + q * x * y) ^ 2 ≤ B ^ 2 * ((p + q * x ^ 2) * (p + q * y ^ 2)) := by
    have hqpB : q - p = B := by dsimp only [p, q]; linarith
    have h0 : 0 ≤ -(p + q * x * y) := by rw [← hBuv_e]; linarith
    have hle_neg : -(p + q * x * y) ≤ B * (p - q * x * y) := by
      rw [← hqpB]; exact hneg_ineq
    have h1 : (p + q * x * y) ^ 2 ≤ (B * (p - q * x * y)) ^ 2 := by
      calc (p + q * x * y) ^ 2 = (-(p + q * x * y)) ^ 2 := by ring
        _ ≤ (B * (p - q * x * y)) ^ 2 :=
            (sq_le_sq₀ h0 (mul_nonneg hB0.le hmid_nn)).mpr hle_neg
    have h2 : (B * (p - q * x * y)) ^ 2 ≤ B ^ 2 * ((p + q * x ^ 2) * (p + q * y ^ 2)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hcs (sq_nonneg B)
    exact h1.trans h2
  have hB_cmp : (1 - B) * B ^ 2 ≤ 2 * B ^ 2 := by
    have h1B : 1 - B ≤ 2 := by linarith
    exact mul_le_mul_of_nonneg_right h1B (sq_nonneg B)
  have hprod_nn : 0 ≤ (p + q * x ^ 2) * (p + q * y ^ 2) := by
    exact mul_nonneg (add_nonneg hp_pos.le (mul_nonneg hq_pos.le (sq_nonneg x)))
      (add_nonneg hp_pos.le (mul_nonneg hq_pos.le (sq_nonneg y)))
  rw [hBu, hBv, hBuv_e]
  calc (1 - B) * (p + q * x * y) ^ 2
      ≤ (1 - B) * (B ^ 2 * ((p + q * x ^ 2) * (p + q * y ^ 2))) :=
        mul_le_mul_of_nonneg_left hsq_b (by linarith)
    _ = ((1 - B) * B ^ 2) * ((p + q * x ^ 2) * (p + q * y ^ 2)) := by ring
    _ ≤ (2 * B ^ 2) * ((p + q * x ^ 2) * (p + q * y ^ 2)) :=
        mul_le_mul_of_nonneg_right hB_cmp hprod_nn
    _ = 2 * B ^ 2 * (p + q * x ^ 2) * (p + q * y ^ 2) := by ring

private lemma boundary_diff_edge_ineq {c₂ B a₁ a₂ b₁ b₂ : ℝ}
    (hB0 : 0 < B) (hB12 : B < 1 / 2) (hc2 : c₂ = -B)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hasum : a₁ + a₂ = 1)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hbsum : b₁ + b₂ = 1)
    (hlt : (1 - c₂) * (a₁ * b₁) + c₂ < 0) :
    (1 - B) * ((1 - c₂) * (a₁ * b₁) + c₂) ^ 2 ≤
      2 * B ^ 2 * ((1 - c₂) * (a₁ ^ 2 + a₂ ^ 2) + c₂) *
        ((1 - c₂) * (b₁ ^ 2 + b₂ ^ 2) + c₂) := by
  have ha1_le : a₁ ≤ 1 := by linarith
  have hb1_le : b₁ ≤ 1 := by linarith
  have ha2_eq : a₂ = 1 - a₁ := by linarith
  have hb2_eq : b₂ = 1 - b₁ := by linarith
  have h1c : 1 - c₂ = 1 + B := by linarith
  have hst_le : (1 + B) * a₁ * b₁ ≤ B := by
    rw [h1c, hc2] at hlt; linarith
  have hq := quad_form_boundary_ineq hB0 hB12 ⟨ha₁, ha1_le⟩ ⟨hb₁, hb1_le⟩ hst_le
  have hsum_a : a₁ ^ 2 + a₂ ^ 2 = 1 - 2 * a₁ * (1 - a₁) := by rw [ha2_eq]; ring
  have hsum_b : b₁ ^ 2 + b₂ ^ 2 = 1 - 2 * b₁ * (1 - b₁) := by rw [hb2_eq]; ring
  have hbu : (1 - c₂) * (a₁ ^ 2 + a₂ ^ 2) + c₂ = 1 - 2 * (1 + B) * a₁ * (1 - a₁) := by
    rw [hsum_a, h1c, hc2]; ring
  have hbv : (1 - c₂) * (b₁ ^ 2 + b₂ ^ 2) + c₂ = 1 - 2 * (1 + B) * b₁ * (1 - b₁) := by
    rw [hsum_b, h1c, hc2]; ring
  have hbuv : (1 - c₂) * (a₁ * b₁) + c₂ = -(B - (1 + B) * a₁ * b₁) := by
    rw [h1c, hc2]; ring
  rw [hbu, hbv, hbuv, neg_sq]
  linarith

/-- For $\delta \in (\pi / 2, \pi)$ and any two boundary points $u = (u_1, u_2, u_3)$ and
$v = (v_1, v_2, v_3)$ of the standard 2-simplex $\Delta^2$, the Gram bilinear form
$B(x, y) = (1 - \cos(2\varphi(\delta)))(x_1 y_1 + x_2 y_2 + x_3 y_3) + \cos(2\varphi(\delta))$ is
strictly positive on $(u, u)$ and $(v, v)$ and satisfies
$\cos\delta \sqrt{B(u, u) B(v, v)} \le B(u, v)$. -/
theorem boundary_pair_inner_ge_cos_delta {δ : ℝ}
    (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi)
    {u₁ u₂ u₃ v₁ v₂ v₃ : ℝ}
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hu₃ : 0 ≤ u₃) (hu_sum : u₁ + u₂ + u₃ = 1)
    (hu_zero : u₁ = 0 ∨ u₂ = 0 ∨ u₃ = 0)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv₃ : 0 ≤ v₃) (hv_sum : v₁ + v₂ + v₃ = 1)
    (hv_zero : v₁ = 0 ∨ v₂ = 0 ∨ v₃ = 0) :
    let c₂ := Real.cos (2 * phi δ)
    let Buu := (1 - c₂) * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) + c₂
    let Bvv := (1 - c₂) * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) + c₂
    let Buv := (1 - c₂) * (u₁ * v₁ + u₂ * v₂ + u₃ * v₃) + c₂
    0 < Buu ∧ 0 < Bvv ∧ Real.cos δ * Real.sqrt (Buu * Bvv) ≤ Buv := by
  intro c₂ Buu Bvv Buv
  have hφ_mem : phi δ ∈ Ioo (Real.pi / 4) (Real.pi / 3) :=
    image_phi_Ioo ▸ ⟨δ, ⟨hδ0, hδpi⟩, rfl⟩
  have hc2_neg : c₂ < 0 := by
    refine Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hφ_mem.1]) ?_
    linarith [hφ_mem.2]
  have hc2_gt : -1 / 2 < c₂ := by
    have h2pi3 : (-1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
      ring
    rw [h2pi3]
    exact Real.strictAntiOn_cos ⟨by linarith [hφ_mem.1, Real.pi_pos], by linarith [hφ_mem.2]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hφ_mem.2])
  set B := -c₂
  have hB0 : 0 < B := neg_pos.mpr hc2_neg
  have hB12 : B < 1 / 2 := by linarith
  have hcos_eq : Real.cos δ ^ 2 * (1 + c₂) = 2 * c₂ ^ 2 := by
    have h1 : Real.cos (phi δ) * Real.cos δ = c₂ := (cos_two_mul_phi hδ0 hδpi).symm
    have h2 : 2 * Real.cos (phi δ) ^ 2 = 1 + c₂ := by
      have := Real.cos_two_mul (phi δ)
      linarith
    calc Real.cos δ ^ 2 * (1 + c₂) = Real.cos δ ^ 2 * (2 * Real.cos (phi δ) ^ 2) := by rw [h2]
      _ = 2 * (Real.cos (phi δ) * Real.cos δ) ^ 2 := by ring
      _ = 2 * c₂ ^ 2 := by rw [h1]
  have hcos_neg : Real.cos δ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hδ0 (by linarith [Real.pi_pos])
  have hBuu_pos : 0 < Buu := by
    have h13 : 1 / 3 ≤ u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 := by
      nlinarith [sq_nonneg (u₁ - u₂), sq_nonneg (u₂ - u₃), sq_nonneg (u₃ - u₁), hu_sum]
    dsimp only [Buu]
    nlinarith
  have hBvv_pos : 0 < Bvv := by
    have h13 : 1 / 3 ≤ v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 := by
      nlinarith [sq_nonneg (v₁ - v₂), sq_nonneg (v₂ - v₃), sq_nonneg (v₃ - v₁), hv_sum]
    dsimp only [Bvv]
    nlinarith
  refine ⟨hBuu_pos, hBvv_pos, ?_⟩
  by_cases hBuv_nn : 0 ≤ Buv
  · exact (mul_nonpos_of_nonpos_of_nonneg hcos_neg.le (Real.sqrt_nonneg _)).trans hBuv_nn
  · push Not at hBuv_nn
    suffices hsq : (1 - B) * Buv ^ 2 ≤ 2 * B ^ 2 * (Buu * Bvv) by
      have hcsq : Real.cos δ ^ 2 * (Buu * Bvv) = (2 * B ^ 2 / (1 - B)) * (Buu * Bvv) := by
        have hid : 1 + c₂ = 1 - B := by dsimp only [B]; ring
        have hid2 : c₂ ^ 2 = B ^ 2 := by dsimp only [B]; ring
        rw [← hid2, ← hcos_eq, hid]
        field_simp [show (1 - B : ℝ) ≠ 0 by linarith]
      have hsq2 : Buv ^ 2 ≤ Real.cos δ ^ 2 * (Buu * Bvv) := by
        rw [hcsq, div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 - B)]
        linarith
      have hsqrt_sq : (Real.cos δ * Real.sqrt (Buu * Bvv)) ^ 2 = Real.cos δ ^ 2 * (Buu * Bvv) := by
        rw [mul_pow, Real.sq_sqrt (mul_pos hBuu_pos hBvv_pos).le]
      have hneg_le : (-Buv) ^ 2 ≤ (-(Real.cos δ * Real.sqrt (Buu * Bvv))) ^ 2 := by
        simpa [hsqrt_sq] using hsq2
      have h1 : 0 ≤ -Buv := by linarith
      have h2 : 0 ≤ -(Real.cos δ * Real.sqrt (Buu * Bvv)) :=
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hcos_neg.le (Real.sqrt_nonneg _))
      have h3 := (sq_le_sq₀ h1 h2).mp hneg_le
      linarith
    have hc2_eq : c₂ = -B := by dsimp only [B]; ring
    have hfinish_same : ∀ {a₁ a₂ b₁ b₂ : ℝ},
        0 ≤ a₁ → 0 ≤ a₂ → a₁ + a₂ = 1 → 0 ≤ b₁ → 0 ≤ b₂ → b₁ + b₂ = 1 →
        (1 - c₂) * (a₁ ^ 2 + a₂ ^ 2) + c₂ = Buu →
        (1 - c₂) * (b₁ ^ 2 + b₂ ^ 2) + c₂ = Bvv →
        (1 - c₂) * (a₁ * b₁ + a₂ * b₂) + c₂ = Buv →
        (1 - B) * Buv ^ 2 ≤ 2 * B ^ 2 * (Buu * Bvv) := by
      intro a₁ a₂ b₁ b₂ ha₁ ha₂ hasum hb₁ hb₂ hbsum h1 h2 h3
      rw [← h1, ← h2, ← h3, ← mul_assoc]
      exact boundary_same_edge_ineq hB0 hB12 hc2_eq hasum hbsum ha₁ ha₂ hb₁ hb₂ (h3 ▸ hBuv_nn)
    have hfinish_diff : ∀ {a₁ a₂ b₁ b₂ : ℝ},
        0 ≤ a₁ → 0 ≤ a₂ → a₁ + a₂ = 1 → 0 ≤ b₁ → 0 ≤ b₂ → b₁ + b₂ = 1 →
        (1 - c₂) * (a₁ ^ 2 + a₂ ^ 2) + c₂ = Buu →
        (1 - c₂) * (b₁ ^ 2 + b₂ ^ 2) + c₂ = Bvv →
        (1 - c₂) * (a₁ * b₁) + c₂ = Buv →
        (1 - B) * Buv ^ 2 ≤ 2 * B ^ 2 * (Buu * Bvv) := by
      intro a₁ a₂ b₁ b₂ ha₁ ha₂ hasum hb₁ hb₂ hbsum h1 h2 h3
      rw [← h1, ← h2, ← h3, ← mul_assoc]
      simpa [mul_assoc] using
        boundary_diff_edge_ineq hB0 hB12 hc2_eq ha₁ ha₂ hasum hb₁ hb₂ hbsum (h3 ▸ hBuv_nn)
    rcases hu_zero with hu10 | hu20 | hu30 <;> rcases hv_zero with hv10 | hv20 | hv30
    · exact hfinish_same hu₂ hu₃ (by linarith) hv₂ hv₃ (by linarith)
        (by dsimp only [Buu]; rw [hu10]; ring) (by dsimp only [Bvv]; rw [hv10]; ring)
        (by dsimp only [Buv]; rw [hu10, hv10]; ring)
    · exact hfinish_diff hu₃ hu₂ (by linarith) hv₃ hv₁ (by linarith)
        (by dsimp only [Buu]; rw [hu10]; ring) (by dsimp only [Bvv]; rw [hv20]; ring)
        (by dsimp only [Buv]; rw [hu10, hv20]; ring)
    · exact hfinish_diff hu₂ hu₃ (by linarith) hv₂ hv₁ (by linarith)
        (by dsimp only [Buu]; rw [hu10]; ring) (by dsimp only [Bvv]; rw [hv30]; ring)
        (by dsimp only [Buv]; rw [hu10, hv30]; ring)
    · exact hfinish_diff hu₃ hu₁ (by linarith) hv₃ hv₂ (by linarith)
        (by dsimp only [Buu]; rw [hu20]; ring) (by dsimp only [Bvv]; rw [hv10]; ring)
        (by dsimp only [Buv]; rw [hu20, hv10]; ring)
    · exact hfinish_same hu₁ hu₃ (by linarith) hv₁ hv₃ (by linarith)
        (by dsimp only [Buu]; rw [hu20]; ring) (by dsimp only [Bvv]; rw [hv20]; ring)
        (by dsimp only [Buv]; rw [hu20, hv20]; ring)
    · exact hfinish_diff hu₁ hu₃ (by linarith) hv₁ hv₂ (by linarith)
        (by dsimp only [Buu]; rw [hu20]; ring) (by dsimp only [Bvv]; rw [hv30]; ring)
        (by dsimp only [Buv]; rw [hu20, hv30]; ring)
    · exact hfinish_diff hu₂ hu₁ (by linarith) hv₂ hv₃ (by linarith)
        (by dsimp only [Buu]; rw [hu30]; ring) (by dsimp only [Bvv]; rw [hv10]; ring)
        (by dsimp only [Buv]; rw [hu30, hv10]; ring)
    · exact hfinish_diff hu₁ hu₂ (by linarith) hv₁ hv₃ (by linarith)
        (by dsimp only [Buu]; rw [hu30]; ring) (by dsimp only [Bvv]; rw [hv20]; ring)
        (by dsimp only [Buv]; rw [hu30, hv20]; ring)
    · exact hfinish_same hu₁ hu₂ (by linarith) hv₁ hv₂ (by linarith)
        (by dsimp only [Buu]; rw [hu30]; ring) (by dsimp only [Bvv]; rw [hv30]; ring)
        (by dsimp only [Buv]; rw [hu30, hv30]; ring)

end Papers.arxiv_2412_12388
