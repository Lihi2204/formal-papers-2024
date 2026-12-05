module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoshana Abramovich, "On Jensen Functional,
   Convexity and Uniform Convexity", arXiv:2405.15681, https://arxiv.org/abs/2405.15681v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized Jensen Functional and Dragomir's Ratio Bounds

This file formalizes Section 1 (, eq. `(1.1)`) of Shoshana Abramovich,
*On Jensen Functional, Convexity and Uniform Convexity* (`arXiv:2405.15681v1`):
the normalized discrete Jensen functional `jensenFunctional` on a real vector space and
Theorem 1 (`jensenFunctional_bounds_of_ratio`), bounding `J_n(f, x, p)` between
`m * J_n(f, x, q)` and `M * J_n(f, x, q)` where `m = min_i (p_i / q_i)` and
`M = max_i (p_i / q_i)`.
-/

/-
Source paper attribution (adapted work):
- Title: On Jensen Functional, Convexity and Uniform Convexity
- Author: Shoshana Abramovich
- Source: https://arxiv.org/abs/2405.15681v1 (arXiv:2405.15681v1, 2024-05-22)
- Copyright: Copyright (c) 2024 Shoshana Abramovich
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- Warranty disclaimer: Provided "as-is" without warranties of any kind (CC BY 4.0 Section 5).
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
  no endorsement by the original author is implied.
-/

public section

open Finset Set

namespace Papers.arxiv_2405_15681

/-! ### Normalized Jensen Functional -/

section JensenDef

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- The normalized Jensen functional
`J_n(f, x, p) = ∑ i, p i * f (x i) - f (∑ i, p i • x i)`. -/
def jensenFunctional (f : E → ℝ) (x : Fin n → E) (p : Fin n → ℝ) : ℝ :=
  ∑ i, p i * f (x i) - f (∑ i, p i • x i)

theorem jensenFunctional_def (f : E → ℝ) (x : Fin n → E) (p : Fin n → ℝ) :
    jensenFunctional f x p = ∑ i, p i * f (x i) - f (∑ i, p i • x i) := by
  unfold jensenFunctional
  rfl

@[simp]
theorem jensenFunctional_apply (f : E → ℝ) (x : Fin n → E) (p : Fin n → ℝ) :
    jensenFunctional f x p = ∑ i, p i * f (x i) - f (∑ i, p i • x i) := by
  unfold jensenFunctional
  rfl

theorem jensenFunctional_real_apply (f : ℝ → ℝ) (x p : Fin n → ℝ) :
    jensenFunctional f x p = ∑ i, p i * f (x i) - f (∑ i, p i * x i) := by
  simp [jensenFunctional, smul_eq_mul]

/-- The normalized Jensen functional is invariant under simultaneous permutation of points and
weights. -/
theorem jensenFunctional_comp_perm (f : E → ℝ) (x : Fin n → E) (p : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) :
    jensenFunctional f (x ∘ π) (p ∘ π) = jensenFunctional f x p := by
  simp only [jensenFunctional, Function.comp_apply]
  rw [Equiv.sum_comp π (fun i ↦ p i * f (x i)), Equiv.sum_comp π (fun i ↦ p i • x i)]

/-- Nonnegativity of the normalized Jensen functional for a convex function on a convex set. -/
theorem jensenFunctional_nonneg {C : Set E} {f : E → ℝ} (hf : ConvexOn ℝ C f)
    {x : Fin n → E} {p : Fin n → ℝ} (hx : ∀ i, x i ∈ C) (hp₀ : ∀ i, 0 ≤ p i)
    (hp₁ : ∑ i, p i = 1) :
    0 ≤ jensenFunctional f x p := by
  have h := hf.map_sum_le (fun i _ ↦ hp₀ i) hp₁ (fun i _ ↦ hx i)
  simp only [smul_eq_mul] at h
  linarith [jensenFunctional_def f x p]

/-- Two-point expansion of the normalized Jensen functional. -/
theorem jensenFunctional_fin2 (f : E → ℝ) (x : Fin 2 → E) (p : Fin 2 → ℝ) :
    jensenFunctional f x p =
      p 0 * f (x 0) + p 1 * f (x 1) - f (p 0 • x 0 + p 1 • x 1) := by
  simp [jensenFunctional, Fin.sum_univ_two]

end JensenDef

/-! ### Theorem 1: Dragomir's Ratio Bounds (, eq. `(1.1)`) -/

section Theorem1

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} [NeZero n]

/-- The minimum weight ratio `m = min_i (p_i / q_i)`. -/
noncomputable def ratioMin (p q : Fin n → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i ↦ p i / q i

/-- The maximum weight ratio `M = max_i (p_i / q_i)`. -/
noncomputable def ratioMax (p q : Fin n → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun i ↦ p i / q i

theorem ratioMin_le (p q : Fin n → ℝ) (i : Fin n) : ratioMin p q ≤ p i / q i :=
  inf'_le _ (mem_univ i)

theorem le_ratioMax (p q : Fin n → ℝ) (i : Fin n) : p i / q i ≤ ratioMax p q :=
  le_sup' (fun j ↦ p j / q j) (mem_univ i)

theorem le_ratioMin {p q : Fin n → ℝ} {c : ℝ} (h : ∀ i, c ≤ p i / q i) : c ≤ ratioMin p q :=
  (le_inf'_iff univ_nonempty _).mpr fun i _ ↦ h i

theorem ratioMax_le {p q : Fin n → ℝ} {c : ℝ} (h : ∀ i, p i / q i ≤ c) : ratioMax p q ≤ c :=
  (sup'_le_iff univ_nonempty _).mpr fun i _ ↦ h i

theorem ratioMin_nonneg {p q : Fin n → ℝ} (hp₀ : ∀ i, 0 ≤ p i) (hq₀ : ∀ i, 0 < q i) :
    0 ≤ ratioMin p q := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun j ↦ p j / q j)
  rw [ratioMin, hi]
  exact div_nonneg (hp₀ i) (hq₀ i).le

theorem ratioMin_le_one {p q : Fin n → ℝ} (hq₀ : ∀ i, 0 < q i)
    (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1) :
    ratioMin p q ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hterm : ∀ i, q i < p i := fun i ↦ by
    simpa using (lt_div_iff₀ (hq₀ i)).mp (hlt.trans_le (ratioMin_le p q i))
  have hsum : ∑ i, q i < ∑ i, p i :=
    sum_lt_sum (fun i _ ↦ (hterm i).le) ⟨⟨0, NeZero.pos n⟩, mem_univ _, hterm _⟩
  linarith

theorem one_le_ratioMax {p q : Fin n → ℝ} (hq₀ : ∀ i, 0 < q i)
    (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1) :
    1 ≤ ratioMax p q := by
  by_contra hlt
  push Not at hlt
  have hterm : ∀ i, p i < q i := fun i ↦ by
    simpa using (div_lt_iff₀ (hq₀ i)).mp ((le_ratioMax p q i).trans_lt hlt)
  have hsum : ∑ i, p i < ∑ i, q i :=
    sum_lt_sum (fun i _ ↦ (hterm i).le) ⟨⟨0, NeZero.pos n⟩, mem_univ _, hterm _⟩
  linarith

/-- Lower inequality of Theorem 1 (, eq. `(1.1)`):
`m * J_n(f, x, q) ≤ J_n(f, x, p)`. -/
theorem jensenFunctional_ge_ratioMin_mul {C : Set E} {f : E → ℝ} (hf : ConvexOn ℝ C f)
    {x : Fin n → E} {p q : Fin n → ℝ} (hx : ∀ i, x i ∈ C)
    (hp₀ : ∀ i, 0 ≤ p i) (hq₀ : ∀ i, 0 < q i) (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1) :
    ratioMin p q * jensenFunctional f x q ≤ jensenFunctional f x p := by
  set m : ℝ := ratioMin p q
  have hm_le1 : m ≤ 1 := ratioMin_le_one hq₀ hp₁ hq₁
  have hdiff_nonneg : ∀ i, 0 ≤ p i - m * q i := fun i ↦ by
    have := (le_div_iff₀ (hq₀ i)).mp (ratioMin_le p q i)
    linarith
  by_cases hm1 : m = 1
  · have hpq : p = q := by
      ext i
      have hge : q i ≤ p i := by
        have := hdiff_nonneg i
        rw [hm1, one_mul] at this
        linarith
      by_contra hne
      have hlt : q i < p i := lt_of_le_of_ne hge (Ne.symm hne)
      have hsum_lt : ∑ j, q j < ∑ j, p j :=
        sum_lt_sum (fun j _ ↦ by have := hdiff_nonneg j; rw [hm1, one_mul] at this; linarith)
          ⟨i, mem_univ i, hlt⟩
      linarith
    rw [hm1, one_mul, hpq]
  · have hm_lt1 : m < 1 := lt_of_le_of_ne hm_le1 hm1
    have h1m_pos : 0 < 1 - m := sub_pos.mpr hm_lt1
    have hm_nonneg : 0 ≤ m := ratioMin_nonneg hp₀ hq₀
    let w : Fin n → ℝ := fun i ↦ (p i - m * q i) / (1 - m)
    have hw₀ : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg (hdiff_nonneg i) h1m_pos.le
    have hw₁ : ∑ i, w i = 1 := by
      simp_rw [w, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, ← mul_sum, hp₁, hq₁, mul_one]
      exact mul_inv_cancel₀ h1m_pos.ne'
    have hxw_mem : ∑ i, w i • x i ∈ C := hf.1.sum_mem (fun i _ ↦ hw₀ i) hw₁ (fun i _ ↦ hx i)
    have hxq_mem : ∑ i, q i • x i ∈ C :=
      hf.1.sum_mem (fun i _ ↦ (hq₀ i).le) hq₁ (fun i _ ↦ hx i)
    have hcomb_x : (1 - m) • (∑ i, w i • x i) + m • (∑ i, q i • x i) = ∑ i, p i • x i := by
      rw [smul_sum, smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      dsimp [w]
      field_simp [h1m_pos.ne']
      ring
    have hconv1 := hf.2 hxw_mem hxq_mem h1m_pos.le hm_nonneg (sub_add_cancel 1 m)
    rw [hcomb_x, smul_eq_mul, smul_eq_mul] at hconv1
    have hconv2 := hf.map_sum_le (fun i _ ↦ hw₀ i) hw₁ (fun i _ ↦ hx i)
    simp only [smul_eq_mul] at hconv2
    have hmul := mul_le_mul_of_nonneg_left hconv2 h1m_pos.le
    have hsum_wf : (1 - m) * ∑ i, w i * f (x i) = ∑ i, (p i - m * q i) * f (x i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      dsimp [w]
      field_simp [h1m_pos.ne']
    rw [hsum_wf] at hmul
    simp only [jensenFunctional, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum] at hmul ⊢
    linarith

/-- Upper inequality of Theorem 1 (, eq. `(1.1)`):
`J_n(f, x, p) ≤ M * J_n(f, x, q)`. -/
theorem jensenFunctional_le_ratioMax_mul {C : Set E} {f : E → ℝ} (hf : ConvexOn ℝ C f)
    {x : Fin n → E} {p q : Fin n → ℝ} (hx : ∀ i, x i ∈ C)
    (hp₀ : ∀ i, 0 ≤ p i) (hq₀ : ∀ i, 0 < q i) (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1) :
    jensenFunctional f x p ≤ ratioMax p q * jensenFunctional f x q := by
  set M : ℝ := ratioMax p q
  have h1_leM : 1 ≤ M := one_le_ratioMax hq₀ hp₁ hq₁
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one h1_leM
  have hdiff_nonneg : ∀ i, 0 ≤ M * q i - p i := fun i ↦ by
    have := (div_le_iff₀ (hq₀ i)).mp (le_ratioMax p q i)
    linarith
  by_cases hM1 : M = 1
  · have hpq : p = q := by
      ext i
      have hle : p i ≤ q i := by
        have := hdiff_nonneg i
        rw [hM1, one_mul] at this
        linarith
      by_contra hne
      have hlt : p i < q i := lt_of_le_of_ne hle hne
      have hsum_lt : ∑ j, p j < ∑ j, q j :=
        sum_lt_sum (fun j _ ↦ by have := hdiff_nonneg j; rw [hM1, one_mul] at this; linarith)
          ⟨i, mem_univ i, hlt⟩
      linarith
    rw [hM1, one_mul, hpq]
  · have h1_ltM : 1 < M := lt_of_le_of_ne h1_leM (Ne.symm hM1)
    have hM1_pos : 0 < M - 1 := sub_pos.mpr h1_ltM
    let w : Fin n → ℝ := fun i ↦ (M * q i - p i) / (M - 1)
    have hw₀ : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg (hdiff_nonneg i) hM1_pos.le
    have hw₁ : ∑ i, w i = 1 := by
      simp_rw [w, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, ← mul_sum, hp₁, hq₁, mul_one]
      exact mul_inv_cancel₀ hM1_pos.ne'
    have hxw_mem : ∑ i, w i • x i ∈ C := hf.1.sum_mem (fun i _ ↦ hw₀ i) hw₁ (fun i _ ↦ hx i)
    have hxp_mem : ∑ i, p i • x i ∈ C := hf.1.sum_mem (fun i _ ↦ hp₀ i) hp₁ (fun i _ ↦ hx i)
    have ha : 0 ≤ (M - 1) / M := div_nonneg hM1_pos.le hM_pos.le
    have hb : 0 ≤ 1 / M := div_nonneg zero_le_one hM_pos.le
    have hab : (M - 1) / M + 1 / M = 1 := by
      rw [← add_div, sub_add_cancel, div_self hM_pos.ne']
    have hcomb_x :
        ((M - 1) / M) • (∑ i, w i • x i) + (1 / M) • (∑ i, p i • x i) = ∑ i, q i • x i := by
      rw [smul_sum, smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      dsimp [w]
      field_simp [hM_pos.ne', hM1_pos.ne']
      ring
    have hconv1 := hf.2 hxw_mem hxp_mem ha hb hab
    rw [hcomb_x, smul_eq_mul, smul_eq_mul] at hconv1
    have hconv2 := hf.map_sum_le (fun i _ ↦ hw₀ i) hw₁ (fun i _ ↦ hx i)
    simp only [smul_eq_mul] at hconv2
    have hmul := mul_le_mul_of_nonneg_left hconv2 ha
    have hsum_wf : ((M - 1) / M) * ∑ i, w i * f (x i) =
        (1 / M) * ∑ i, (M * q i - p i) * f (x i) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      dsimp [w]
      field_simp [hM_pos.ne', hM1_pos.ne']
    rw [hsum_wf] at hmul
    have hfinal := mul_le_mul_of_nonneg_left (by linarith : f (∑ i, q i • x i) ≤
      (1 / M) * ∑ i, (M * q i - p i) * f (x i) + (1 / M) * f (∑ i, p i • x i)) hM_pos.le
    have h1 : M * ((1 / M) * ∑ i, (M * q i - p i) * f (x i) + (1 / M) * f (∑ i, p i • x i)) =
        ∑ i, (M * q i - p i) * f (x i) + f (∑ i, p i • x i) := by
      field_simp [hM_pos.ne']
    rw [h1] at hfinal
    simp only [jensenFunctional, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum] at hfinal ⊢
    linarith

/-- Theorem 1 (, eq. `(1.1)`): Dragomir's two-sided comparison bounds for the
normalized Jensen functional. -/
theorem jensenFunctional_bounds_of_ratio {C : Set E} {f : E → ℝ} (hf : ConvexOn ℝ C f)
    {x : Fin n → E} {p q : Fin n → ℝ} (hx : ∀ i, x i ∈ C)
    (hp₀ : ∀ i, 0 ≤ p i) (hq₀ : ∀ i, 0 < q i) (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1) :
    ratioMin p q * jensenFunctional f x q ≤ jensenFunctional f x p ∧
      jensenFunctional f x p ≤ ratioMax p q * jensenFunctional f x q :=
  ⟨jensenFunctional_ge_ratioMin_mul hf hx hp₀ hq₀ hp₁ hq₁,
   jensenFunctional_le_ratioMax_mul hf hx hp₀ hq₀ hp₁ hq₁⟩

end Theorem1

end Papers.arxiv_2405_15681
