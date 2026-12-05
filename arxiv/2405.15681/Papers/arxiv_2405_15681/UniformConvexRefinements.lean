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

public import PaperLib.Analysis.Convex.UniformConvexJensen
public import Papers.arxiv_2405_15681.RearrangementBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniform Convexity Refinements of the Jensen Functional

This file formalizes Section 3 (, , , ,
, , , , eqs. `(1.3)`, `(3.1)`–`(3.16)`) of
Shoshana Abramovich, *On Jensen Functional, Convexity and Uniform Convexity*
(`arXiv:2405.15681v1`):
- `uniformConvexOn_iff_generalized` (Definition 1, );
- `uniformConvexOn_adjacent_modulus_le_jensenFunctional`, `quadratic_adjacent_modulus_eq_fin2`,
  and `quadratic_adjacent_modulus_lt_fin3` (Remark 2  & Theorem 3 ,
  eq. `(1.3)`);
- `uniformConvexOn_first_order_lower_bound` and `uniformConvexOn_jensen_modulus_lower_bound`
  (Remark 3, , eqs. `(3.1)`–`(3.2)`);
- `uniformConvexOn_jensen_ratio_lower_bound`, `uniformConvexOn_jensen_ratio_upper_bound`,
  `uniformConvexOn_jensen_ratio_fin2_lower`, `uniformConvexOn_jensen_ratio_fin2_upper`,
  `uniformConvexOn_midpoint_fin2_lower`, `uniformConvexOn_midpoint_fin2_upper`,
  `quadratic_theorem7_lower_eq`, and `quadratic_theorem7_upper_eq`
  (Theorem 7, , eqs. `(3.3)`–`(3.8)`);
- `uniformConvexOn_jensen_ratio_adjacent_bound` (Theorem 8, , eq. `(3.9)`);
- `generalized_uniformConvexOn_two_point_ratio_bound`,
  `generalized_uniformConvexOn_two_point_midpoint_bound`,
  `generalized_uniformConvexOn_quarter_three_quarters_bound`, and `remark4_comparison`
  (Theorem 9 , eqs. `(3.12)`–`(3.14)`, & Remark 4 ).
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

/-! ### Definition 1, Remark 2, and Theorem 3 -/

section Def1AndTheorem3

/-- Definition 1: `UniformConvexOn I Φ f` on `I ⊆ ℝ` is equivalent to
generalized `Φ`-uniform convexity `f(tx + (1-t)y) + t(1-t)Φ(|x - y|) ≤ t f(x) + (1-t) f(y)`
for all `x, y ∈ I` and `t ∈ [0, 1]` on a convex set `I`. -/
theorem uniformConvexOn_iff_generalized {I : Set ℝ} {Φ f : ℝ → ℝ} :
    UniformConvexOn I Φ f ↔
      Convex ℝ I ∧
        ∀ x ∈ I, ∀ y ∈ I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          f (t * x + (1 - t) * y) + t * (1 - t) * Φ |x - y| ≤ t * f x + (1 - t) * f y := by
  constructor
  · rintro ⟨hI, huc⟩
    refine ⟨hI, fun x hx y hy t ht ↦ ?_⟩
    have h := huc hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
    simp only [smul_eq_mul, Real.norm_eq_abs] at h
    linarith
  · rintro ⟨hI, hgen⟩
    refine ⟨hI, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    have ha_le1 : a ≤ 1 := by linarith
    subst hb_eq
    have h := hgen x hx y hy a ⟨ha, ha_le1⟩
    simp only [smul_eq_mul, Real.norm_eq_abs]
    linarith

/-- Theorem 3 (, eq. `(1.3)`): Sayyari's adjacent-difference lower bound for
`J_n(f, x, p)` when `f` is `Φ`-uniformly convex on `I` with nonnegative monotone modulus `Φ`. -/
theorem uniformConvexOn_adjacent_modulus_le_jensenFunctional {n : ℕ} {I : Set ℝ} {Φ f : ℝ → ℝ}
    (hf : UniformConvexOn I Φ f) (hΦ_nonneg : ∀ r, 0 ≤ r → 0 ≤ Φ r)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) {x p : Fin n → ℝ} (hx : ∀ i, x i ∈ I)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (π : Equiv.Perm (Fin n))
    (hπ_mono : Monotone (x ∘ π)) :
    ∑ i : Fin (n - 1),
        p (π ⟨i.1, Nat.lt_of_lt_pred i.2⟩) * p (π ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) *
          Φ (x (π ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) - x (π ⟨i.1, Nat.lt_of_lt_pred i.2⟩)) ≤
      jensenFunctional f x p := by
  rw [jensenFunctional_real_apply]
  exact Convex.UniformConvexOn.adjacent_modulus_sum_le_of_perm hf hΦ_nonneg hΦ_mono π hx hπ_mono
    hp₀ hp₁

/-- Quadratic sharpness for `n = 2` (`main.tex` line 230): for `f(t) = Φ(t) = t^2` and `n = 2`,
equality holds in `(1.3)` for all weights `p_0 + p_1 = 1` and points `x_0 ≤ x_1`. -/
theorem quadratic_adjacent_modulus_eq_fin2 {x p : Fin 2 → ℝ} (hp₁ : ∑ i, p i = 1) :
    p 0 * p 1 * (x 1 - x 0) ^ 2 = jensenFunctional (fun t ↦ t ^ 2) x p := by
  simp only [jensenFunctional_real_apply, Fin.sum_univ_two]
  have hp1_eq : p 1 = 1 - p 0 := by
    simp only [Fin.sum_univ_two] at hp₁
    linarith
  rw [hp1_eq]
  ring

/-- Quadratic strictness for `n = 3` (`main.tex` line 231): for `f(t) = Φ(t) = t^2`, `n = 3`,
`p_i > 0`, `∑ p_i = 1`, and `x_0 < x_1 < x_2`, strict inequality holds in `(1.3)`. -/
theorem quadratic_adjacent_modulus_lt_fin3 {x p : Fin 3 → ℝ}
    (hx01 : x 0 < x 1) (hx12 : x 1 < x 2)
    (hp₀ : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1) :
    p 0 * p 1 * (x 1 - x 0) ^ 2 + p 1 * p 2 * (x 2 - x 1) ^ 2 <
      jensenFunctional (fun t ↦ t ^ 2) x p := by
  simp only [jensenFunctional_real_apply, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three] at hp₁
  have hp2_eq : p 2 = 1 - p 0 - p 1 := by linarith
  have hdiff :
      (p 0 * x 0 ^ 2 + p 1 * x 1 ^ 2 + p 2 * x 2 ^ 2 - (p 0 * x 0 + p 1 * x 1 + p 2 * x 2) ^ 2) -
        (p 0 * p 1 * (x 1 - x 0) ^ 2 + p 1 * p 2 * (x 2 - x 1) ^ 2) =
      p 0 * p 2 * (x 2 - x 0) ^ 2 := by
    rw [hp2_eq]
    ring
  have hx02 : 0 < x 2 - x 0 := sub_pos.mpr (hx01.trans hx12)
  have hpos : 0 < p 0 * p 2 * (x 2 - x 0) ^ 2 :=
    mul_pos (mul_pos (hp₀ 0) (hp₀ 2)) (sq_pos_of_pos hx02)
  linarith

end Def1AndTheorem3

/-! ### Remark 3: First-Order and Jensen Modulus Inequalities (,
eqs. `(3.1)`–`(3.2)`) -/

section Remark3

/-- Remark 3, eq. `(3.1)`: first-order lower bound
`f(x) + f'(x)(y - x) + Φ(|y - x|) ≤ f(y)` for differentiable `Φ`-uniformly convex `f`. -/
theorem uniformConvexOn_first_order_lower_bound {I : Set ℝ} {Φ f : ℝ → ℝ}
    (hf : UniformConvexOn I Φ f) (hΦ0 : Φ 0 ≤ 0) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    {f' : ℝ} (hf' : HasDerivWithinAt f f' I x) :
    f x + f' * (y - x) + Φ |y - x| ≤ f y :=
  Convex.UniformConvexOn.add_deriv_mul_add_le hf hΦ0 hx hy hf'

/-- Remark 3, eq. `(3.2)`: discrete Jensen modulus lower bound
`∑ p_i Φ(|x_i - x̄_p|) ≤ J_n(f, x, p)`. -/
theorem uniformConvexOn_jensen_modulus_lower_bound {n : ℕ} {I : Set ℝ} {Φ f : ℝ → ℝ}
    (hf : UniformConvexOn I Φ f) (hΦ0 : Φ 0 ≤ 0) (hf_diff : DifferentiableOn ℝ f I)
    {x p : Fin n → ℝ} (hx : ∀ i, x i ∈ I) (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) :
    ∑ i, p i * Φ |x i - ∑ j, p j * x j| ≤ jensenFunctional f x p := by
  rw [jensenFunctional_real_apply]
  simpa using Convex.UniformConvexOn.sum_mul_modulus_real_le hf hΦ0 hf_diff
    (t := univ) (fun i _ ↦ hp₀ i) hp₁ (fun i _ ↦ hx i)

end Remark3

/-! ### Theorem 7: Uniformly Convex Ratio Bounds (, eqs. `(3.3)`–`(3.8)`) -/

section Theorem7

/-- Theorem 7, eq. `(3.3)`: lower refinement of Theorem 1 for differentiable
`Φ`-uniformly convex `f`. -/
theorem uniformConvexOn_jensen_ratio_lower_bound {n : ℕ} [NeZero n] {I : Set ℝ} {Φ f : ℝ → ℝ}
    (hf : UniformConvexOn I Φ f) (hΦ0 : Φ 0 ≤ 0) (hf_diff : DifferentiableOn ℝ f I)
    {x p q : Fin n → ℝ} (hx : ∀ i, x i ∈ I)
    (hp₀ : ∀ i, 0 ≤ p i) (hq₀ : ∀ i, 0 < q i) (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1) :
    let m : ℝ := ratioMin p q
    let xp : ℝ := ∑ j, p j * x j
    let xq : ℝ := ∑ j, q j * x j
    m * Φ |xq - xp| + ∑ i, (p i - m * q i) * Φ |x i - xp| ≤
      jensenFunctional f x p - m * jensenFunctional f x q := by
  intro m xp xq
  have hm_nonneg : 0 ≤ m := ratioMin_nonneg hp₀ hq₀
  have hdiff_nonneg : ∀ i, 0 ≤ p i - m * q i := fun i ↦ by
    have := (le_div_iff₀ (hq₀ i)).mp (ratioMin_le p q i)
    linarith
  have hxq_mem : xq ∈ I := hf.1.sum_mem (fun i _ ↦ (hq₀ i).le) hq₁ (fun i _ ↦ hx i)
  let y : Fin (n + 1) → ℝ := Fin.snoc x xq
  let d : Fin (n + 1) → ℝ := Fin.snoc (fun i ↦ p i - m * q i) m
  have hy_mem : ∀ k, y k ∈ I :=
    Fin.lastCases (by simpa [y] using hxq_mem) (fun i ↦ by simpa [y] using hx i)
  have hd₀ : ∀ k, 0 ≤ d k :=
    Fin.lastCases (by simpa [d] using hm_nonneg) (fun i ↦ by simpa [d] using hdiff_nonneg i)
  have hd₁ : ∑ k, d k = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [d, Fin.snoc_castSucc, Fin.snoc_last, sum_sub_distrib, ← mul_sum, hp₁, hq₁, mul_one]
    ring
  have hdy : ∑ k, d k * y k = xp := by
    rw [Fin.sum_univ_castSucc]
    simp only [y, d, Fin.snoc_castSucc, Fin.snoc_last, sub_mul, sum_sub_distrib, mul_assoc,
      ← mul_sum]
    dsimp [xp, xq]
    ring
  have h32 := uniformConvexOn_jensen_modulus_lower_bound hf hΦ0 hf_diff hy_mem hd₀ hd₁
  rw [jensenFunctional_real_apply, hdy, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h32
  simp only [y, d, Fin.snoc_castSucc, Fin.snoc_last, sub_mul, sum_sub_distrib, mul_assoc,
    ← mul_sum] at h32
  rw [jensenFunctional_real_apply, jensenFunctional_real_apply]
  simp_rw [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  dsimp [xp, xq] at h32 ⊢
  linarith

/-- Theorem 7, eq. `(3.4)`: upper refinement of Theorem 1 for differentiable
`Φ`-uniformly convex `f`. -/
theorem uniformConvexOn_jensen_ratio_upper_bound {n : ℕ} [NeZero n] {I : Set ℝ} {Φ f : ℝ → ℝ}
    (hf : UniformConvexOn I Φ f) (hΦ0 : Φ 0 ≤ 0) (hf_diff : DifferentiableOn ℝ f I)
    {x p q : Fin n → ℝ} (hx : ∀ i, x i ∈ I)
    (hp₀ : ∀ i, 0 ≤ p i) (hq₀ : ∀ i, 0 < q i) (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1) :
    let M : ℝ := ratioMax p q
    let xp : ℝ := ∑ j, p j * x j
    let xq : ℝ := ∑ j, q j * x j
    ∑ i, (M * q i - p i) * Φ |x i - xq| + Φ |xq - xp| ≤
      M * jensenFunctional f x q - jensenFunctional f x p := by
  intro M xp xq
  have hM_ge1 : 1 ≤ M := one_le_ratioMax hq₀ hp₁ hq₁
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hdiff_nonneg : ∀ i, 0 ≤ q i - p i / M := fun i ↦ by
    have hle : p i ≤ M * q i := (div_le_iff₀ (hq₀ i)).mp (le_ratioMax p q i)
    rw [sub_nonneg, div_le_iff₀ hM_pos, mul_comm]
    exact hle
  have hxp_mem : xp ∈ I := hf.1.sum_mem (fun i _ ↦ hp₀ i) hp₁ (fun i _ ↦ hx i)
  let z : Fin (n + 1) → ℝ := Fin.snoc x xp
  let r : Fin (n + 1) → ℝ := Fin.snoc (fun i ↦ q i - p i / M) (1 / M)
  have hz_mem : ∀ k, z k ∈ I :=
    Fin.lastCases (by simpa [z] using hxp_mem) (fun i ↦ by simpa [z] using hx i)
  have hr₀ : ∀ k, 0 ≤ r k :=
    Fin.lastCases (by simpa [r] using div_nonneg zero_le_one hM_pos.le)
      (fun i ↦ by simpa [r] using hdiff_nonneg i)
  have hr₁ : ∑ k, r k = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [r, Fin.snoc_castSucc, Fin.snoc_last, sum_sub_distrib, div_eq_mul_inv, ← sum_mul,
      hp₁, hq₁]
    field_simp [hM_pos.ne']
    ring
  have hrz : ∑ k, r k * z k = xq := by
    rw [Fin.sum_univ_castSucc]
    simp only [z, r, Fin.snoc_castSucc, Fin.snoc_last, sub_mul, sum_sub_distrib, div_eq_mul_inv]
    have hmul : ∑ i, p i * M⁻¹ * x i = M⁻¹ * xp := by
      have : ∀ i, p i * M⁻¹ * x i = M⁻¹ * (p i * x i) := fun i ↦ by ring
      simp_rw [this, ← mul_sum]
      rfl
    rw [hmul]
    dsimp [xp, xq]
    ring
  have h32 := uniformConvexOn_jensen_modulus_lower_bound hf hΦ0 hf_diff hz_mem hr₀ hr₁
  rw [jensenFunctional_real_apply, hrz, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h32
  simp only [z, r, Fin.snoc_castSucc, Fin.snoc_last] at h32
  have hmul := mul_le_mul_of_nonneg_left h32 hM_pos.le
  have h_lhs :
      M * (∑ i, (q i - p i / M) * Φ |x i - xq| + (1 / M) * Φ |xp - xq|) =
        ∑ i, (M * q i - p i) * Φ |x i - xq| + Φ |xq - xp| := by
    rw [mul_add, mul_sum, abs_sub_comm xp xq]
    congr 1
    · refine sum_congr rfl fun i _ ↦ ?_
      field_simp [hM_pos.ne']
    · field_simp [hM_pos.ne']
  have h_rhs :
      M * (∑ i, (q i - p i / M) * f (x i) + (1 / M) * f xp - f xq) =
        M * jensenFunctional f x q - jensenFunctional f x p := by
    rw [jensenFunctional_real_apply, jensenFunctional_real_apply]
    simp_rw [sub_mul, sum_sub_distrib, div_eq_mul_inv]
    have hsum_p : ∑ i, p i * M⁻¹ * f (x i) = M⁻¹ * ∑ i, p i * f (x i) := by
      have : ∀ i, p i * M⁻¹ * f (x i) = (p i * f (x i)) * M⁻¹ := fun i ↦ by ring
      simp_rw [this, ← sum_mul, mul_comm _ M⁻¹]
    rw [hsum_p]
    dsimp [xp, xq]
    field_simp [hM_pos.ne']
    ring
  rw [h_lhs, h_rhs] at hmul
  exact hmul

/-- Theorem 7, eq. `(3.5)`: `n = 2` lower specialization when
`p_0 / q_0 ≤ p_1 / q_1`. -/
theorem uniformConvexOn_jensen_ratio_fin2_lower {I : Set ℝ} {Φ f : ℝ → ℝ}
    (hf : UniformConvexOn I Φ f) (hΦ0 : Φ 0 ≤ 0) (hf_diff : DifferentiableOn ℝ f I)
    {x p q : Fin 2 → ℝ} (hx : ∀ i, x i ∈ I)
    (hp₀ : ∀ i, 0 ≤ p i) (hq₀ : ∀ i, 0 < q i) (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1)
    (hm_eq : p 0 / q 0 ≤ p 1 / q 1) :
    let m : ℝ := p 0 / q 0
    let xp : ℝ := ∑ j, p j * x j
    let xq : ℝ := ∑ j, q j * x j
    m * Φ |xq - xp| + (1 - m) * Φ (p 0 * |x 1 - x 0|) ≤
      jensenFunctional f x p - m * jensenFunctional f x q := by
  intro m xp xq
  have hm_val : ratioMin p q = m := by
    apply le_antisymm (ratioMin_le p q 0)
    refine le_ratioMin fun i ↦ ?_
    fin_cases i
    · exact le_rfl
    · exact hm_eq
  have h33 := uniformConvexOn_jensen_ratio_lower_bound hf hΦ0 hf_diff hx hp₀ hq₀ hp₁ hq₁
  change ratioMin p q * Φ |xq - xp| + ∑ i, (p i - ratioMin p q * q i) * Φ |x i - xp| ≤
    jensenFunctional f x p - ratioMin p q * jensenFunctional f x q at h33
  rw [hm_val, Fin.sum_univ_two] at h33
  have h0 : p 0 - m * q 0 = 0 := by
    dsimp [m]
    field_simp [(hq₀ 0).ne']
    ring
  have hp1_eq : p 1 = 1 - p 0 := by
    simp only [Fin.sum_univ_two] at hp₁
    linarith
  have hq1_eq : q 1 = 1 - q 0 := by
    simp only [Fin.sum_univ_two] at hq₁
    linarith
  have hcoeff : p 1 - m * q 1 = 1 - m := by
    rw [hp1_eq, hq1_eq]
    dsimp [m]
    field_simp [(hq₀ 0).ne']
    ring
  have habs1 : |x 1 - xp| = p 0 * |x 1 - x 0| := by
    have hdiff : x 1 - xp = p 0 * (x 1 - x 0) := by
      dsimp [xp]
      rw [Fin.sum_univ_two, hp1_eq]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg (hp₀ 0)]
  rw [h0, zero_mul, zero_add, hcoeff, habs1] at h33
  exact h33

/-- Theorem 7, eq. `(3.6)`: `n = 2` upper specialization when
`p_0 / q_0 ≤ p_1 / q_1`. -/
theorem uniformConvexOn_jensen_ratio_fin2_upper {I : Set ℝ} {Φ f : ℝ → ℝ}
    (hf : UniformConvexOn I Φ f) (hΦ0 : Φ 0 ≤ 0) (hf_diff : DifferentiableOn ℝ f I)
    {x p q : Fin 2 → ℝ} (hx : ∀ i, x i ∈ I)
    (hp₀ : ∀ i, 0 ≤ p i) (hq₀ : ∀ i, 0 < q i) (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1)
    (hM_eq : p 0 / q 0 ≤ p 1 / q 1) :
    let M : ℝ := p 1 / q 1
    let xp : ℝ := ∑ j, p j * x j
    let xq : ℝ := ∑ j, q j * x j
    (M * q 0 - p 0) * Φ |q 1 * (x 1 - x 0)| + Φ |xq - xp| ≤
      M * jensenFunctional f x q - jensenFunctional f x p := by
  intro M xp xq
  have hM_val : ratioMax p q = M := by
    apply le_antisymm _ (le_ratioMax p q 1)
    refine ratioMax_le fun i ↦ ?_
    fin_cases i
    · exact hM_eq
    · exact le_rfl
  have h34 := uniformConvexOn_jensen_ratio_upper_bound hf hΦ0 hf_diff hx hp₀ hq₀ hp₁ hq₁
  change ∑ i, (ratioMax p q * q i - p i) * Φ |x i - xq| + Φ |xq - xp| ≤
    ratioMax p q * jensenFunctional f x q - jensenFunctional f x p at h34
  rw [hM_val, Fin.sum_univ_two] at h34
  have h1 : M * q 1 - p 1 = 0 := by
    dsimp [M]
    field_simp [(hq₀ 1).ne']
    ring
  have hq1_eq : q 1 = 1 - q 0 := by
    simp only [Fin.sum_univ_two] at hq₁
    linarith
  have habs0 : |x 0 - xq| = |q 1 * (x 1 - x 0)| := by
    have hdiff : x 0 - xq = -(q 1 * (x 1 - x 0)) := by
      dsimp [xq]
      rw [Fin.sum_univ_two, hq1_eq]
      ring
    rw [hdiff, abs_neg]
  rw [h1, zero_mul, add_zero, habs0] at h34
  exact h34

/-- Theorem 7, eq. `(3.7)`: midpoint specialization (`q_0 = q_1 = 1/2`)
refining the lower inequality of Theorem 5. -/
theorem uniformConvexOn_midpoint_fin2_lower {I : Set ℝ} {Φ f : ℝ → ℝ}
    (hf : UniformConvexOn I Φ f) (hΦ0 : Φ 0 ≤ 0) (hf_diff : DifferentiableOn ℝ f I)
    {x p : Fin 2 → ℝ} (hx : ∀ i, x i ∈ I)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hp01 : p 0 ≤ p 1) :
    let xp : ℝ := ∑ j, p j * x j
    2 * p 0 * Φ |(x 0 + x 1) / 2 - xp| + (1 - 2 * p 0) * Φ (p 0 * |x 1 - x 0|) ≤
      jensenFunctional f x p - 2 * p 0 * ((f (x 0) + f (x 1)) / 2 - f ((x 0 + x 1) / 2)) := by
  intro xp
  let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hq₀ : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> simp [q]
  have hq₁ : ∑ i, q i = 1 := by simp [Fin.sum_univ_two, q]; norm_num
  have hm_eq : p 0 / q 0 ≤ p 1 / q 1 := by
    simp [q]
    linarith
  have h35 := uniformConvexOn_jensen_ratio_fin2_lower hf hΦ0 hf_diff hx hp₀ hq₀ hp₁ hq₁ hm_eq
  dsimp only at h35
  have hm_val : p 0 / q 0 = 2 * p 0 := by simp [q]; ring
  have hxq_val : ∑ j, q j * x j = (x 0 + x 1) / 2 := by
    simp [Fin.sum_univ_two, q]
    ring
  have hJq_val : jensenFunctional f x q = (f (x 0) + f (x 1)) / 2 - f ((x 0 + x 1) / 2) := by
    simp only [jensenFunctional_real_apply, Fin.sum_univ_two, q, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 1
    · ring
    · congr 1
      ring
  rw [hm_val, hxq_val, hJq_val] at h35
  exact h35

/-- Theorem 7, eq. `(3.8)`: midpoint specialization (`q_0 = q_1 = 1/2`)
refining the upper inequality of Theorem 5. -/
theorem uniformConvexOn_midpoint_fin2_upper {I : Set ℝ} {Φ f : ℝ → ℝ}
    (hf : UniformConvexOn I Φ f) (hΦ0 : Φ 0 ≤ 0) (hf_diff : DifferentiableOn ℝ f I)
    {x p : Fin 2 → ℝ} (hx : ∀ i, x i ∈ I)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hp01 : p 0 ≤ p 1) :
    let xp : ℝ := ∑ j, p j * x j
    (p 1 - p 0) * Φ |(x 1 - x 0) / 2| + Φ |(x 0 + x 1) / 2 - xp| ≤
      2 * p 1 * ((f (x 0) + f (x 1)) / 2 - f ((x 0 + x 1) / 2)) - jensenFunctional f x p := by
  intro xp
  let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hq₀ : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> simp [q]
  have hq₁ : ∑ i, q i = 1 := by simp [Fin.sum_univ_two, q]; norm_num
  have hM_eq : p 0 / q 0 ≤ p 1 / q 1 := by
    simp [q]
    linarith
  have h36 := uniformConvexOn_jensen_ratio_fin2_upper hf hΦ0 hf_diff hx hp₀ hq₀ hp₁ hq₁ hM_eq
  change (p 1 / q 1 * q 0 - p 0) * Φ |q 1 * (x 1 - x 0)| + Φ |∑ j, q j * x j - xp| ≤
    (p 1 / q 1) * jensenFunctional f x q - jensenFunctional f x p at h36
  have hM_val : p 1 / q 1 = 2 * p 1 := by simp [q]; ring
  have hcoeff : p 1 / q 1 * q 0 - p 0 = p 1 - p 0 := by simp [q]
  have harg : q 1 * (x 1 - x 0) = (x 1 - x 0) / 2 := by simp [q]; ring
  have hxq_val : ∑ j, q j * x j = (x 0 + x 1) / 2 := by
    simp [Fin.sum_univ_two, q]
    ring
  have hJq_val : jensenFunctional f x q = (f (x 0) + f (x 1)) / 2 - f ((x 0 + x 1) / 2) := by
    simp only [jensenFunctional_real_apply, Fin.sum_univ_two, q, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 1
    · ring
    · congr 1
      ring
  rw [hcoeff, hM_val, harg, hxq_val, hJq_val] at h36
  exact h36

/-- Quadratic equality in `(3.3)` (`main.tex` lines 456–458): for `f(t) = Φ(t) = t^2`, equality
holds identically in `(3.3)` for all `n ≥ 1` and all probability weights `p, q`. -/
theorem quadratic_theorem7_lower_eq {n : ℕ} (m : ℝ) {x p q : Fin n → ℝ}
    (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1) :
    let xp : ℝ := ∑ j, p j * x j
    let xq : ℝ := ∑ j, q j * x j
    m * |xq - xp| ^ 2 + ∑ i, (p i - m * q i) * |x i - xp| ^ 2 =
      jensenFunctional (fun t ↦ t ^ 2) x p - m * jensenFunctional (fun t ↦ t ^ 2) x q := by
  intro xp xq
  simp_rw [sq_abs]
  have hid_p : ∑ i, p i * (x i - xp) ^ 2 = jensenFunctional (fun t ↦ t ^ 2) x p := by
    rw [jensenFunctional_real_apply]
    have h1 : ∀ i, p i * (x i - xp) ^ 2 = p i * x i ^ 2 - 2 * xp * (p i * x i) + xp ^ 2 * p i :=
      fun i ↦ by ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp₁, mul_one]
    dsimp [xp]
    ring
  have hid_q : ∑ i, q i * (x i - xq) ^ 2 = jensenFunctional (fun t ↦ t ^ 2) x q := by
    rw [jensenFunctional_real_apply]
    have h1 : ∀ i, q i * (x i - xq) ^ 2 = q i * x i ^ 2 - 2 * xq * (q i * x i) + xq ^ 2 * q i :=
      fun i ↦ by ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hq₁, mul_one]
    dsimp [xq]
    ring
  have hshift :
      ∑ i, q i * (x i - xp) ^ 2 = ∑ i, q i * (x i - xq) ^ 2 + (xq - xp) ^ 2 := by
    have h1 : ∀ i, q i * (x i - xp) ^ 2 =
        q i * (x i - xq) ^ 2 + 2 * (xq - xp) * (q i * (x i - xq)) + (xq - xp) ^ 2 * q i :=
      fun i ↦ by ring
    have hzero : ∑ i, q i * (x i - xq) = 0 := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hq₁, one_mul]
      dsimp [xq]
      ring
    simp_rw [h1, sum_add_distrib, ← mul_sum, hzero, hq₁]
    ring
  simp_rw [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  rw [hid_p, hshift, hid_q]
  ring

/-- Quadratic equality in `(3.4)` (`main.tex` lines 456–458): for `f(t) = Φ(t) = t^2`, equality
holds identically in `(3.4)` for all `n ≥ 1` and all probability weights `p, q`. -/
theorem quadratic_theorem7_upper_eq {n : ℕ} (M : ℝ) {x p q : Fin n → ℝ}
    (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1) :
    let xp : ℝ := ∑ j, p j * x j
    let xq : ℝ := ∑ j, q j * x j
    ∑ i, (M * q i - p i) * |x i - xq| ^ 2 + |xq - xp| ^ 2 =
      M * jensenFunctional (fun t ↦ t ^ 2) x q - jensenFunctional (fun t ↦ t ^ 2) x p := by
  intro xp xq
  simp_rw [sq_abs]
  have hid_p : ∑ i, p i * (x i - xp) ^ 2 = jensenFunctional (fun t ↦ t ^ 2) x p := by
    rw [jensenFunctional_real_apply]
    have h1 : ∀ i, p i * (x i - xp) ^ 2 = p i * x i ^ 2 - 2 * xp * (p i * x i) + xp ^ 2 * p i :=
      fun i ↦ by ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp₁, mul_one]
    dsimp [xp]
    ring
  have hid_q : ∑ i, q i * (x i - xq) ^ 2 = jensenFunctional (fun t ↦ t ^ 2) x q := by
    rw [jensenFunctional_real_apply]
    have h1 : ∀ i, q i * (x i - xq) ^ 2 = q i * x i ^ 2 - 2 * xq * (q i * x i) + xq ^ 2 * q i :=
      fun i ↦ by ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hq₁, mul_one]
    dsimp [xq]
    ring
  have hshift :
      ∑ i, p i * (x i - xq) ^ 2 = ∑ i, p i * (x i - xp) ^ 2 + (xq - xp) ^ 2 := by
    have h1 : ∀ i, p i * (x i - xq) ^ 2 =
        p i * (x i - xp) ^ 2 + 2 * (xp - xq) * (p i * (x i - xp)) + (xq - xp) ^ 2 * p i :=
      fun i ↦ by ring
    have hzero : ∑ i, p i * (x i - xp) = 0 := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hp₁, one_mul]
      dsimp [xp]
      ring
    simp_rw [h1, sum_add_distrib, ← mul_sum, hzero, hp₁]
    ring
  simp_rw [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  rw [hid_q, hshift, hid_p]
  ring

end Theorem7

/-! ### Theorem 8: Adjacent-Difference Refinement via Theorem 3 (, eq. `(3.9)`) -/

section Theorem8

/-- Insertion of a point `z` at position `k.1 + 1` in `x : Fin n → ℝ` (for `k : Fin (n - 1)`). -/
def insertMeanPoint {n : ℕ} (x : Fin n → ℝ) (k : Fin (n - 1)) (z : ℝ) : Fin (n + 1) → ℝ :=
  fun j ↦
    if hj1 : j.1 ≤ k.1 then x ⟨j.1, by omega⟩
    else if hj2 : j.1 = k.1 + 1 then z
    else x ⟨j.1 - 1, by omega⟩

/-- Insertion of weight `m` at position `k.1 + 1` into `p - m q` (for `k : Fin (n - 1)`). -/
def insertMeanWeight {n : ℕ} (p q : Fin n → ℝ) (m : ℝ) (k : Fin (n - 1)) : Fin (n + 1) → ℝ :=
  fun j ↦
    if hj1 : j.1 ≤ k.1 then p ⟨j.1, by omega⟩ - m * q ⟨j.1, by omega⟩
    else if hj2 : j.1 = k.1 + 1 then m
    else p ⟨j.1 - 1, by omega⟩ - m * q ⟨j.1 - 1, by omega⟩

private lemma insertMeanPoint_of_le {n : ℕ} (x : Fin n → ℝ) (k : Fin (n - 1)) (z : ℝ)
    {j : Fin (n + 1)} (hj : j.1 ≤ k.1) :
    insertMeanPoint x k z j = x ⟨j.1, by omega⟩ :=
  dite_eq_left_of_eq_true (eq_true hj)

private lemma insertMeanPoint_of_eq {n : ℕ} (x : Fin n → ℝ) (k : Fin (n - 1)) (z : ℝ)
    {j : Fin (n + 1)} (hj : j.1 = k.1 + 1) :
    insertMeanPoint x k z j = z := by
  have h1 : ¬ (j.1 ≤ k.1) := by omega
  unfold insertMeanPoint
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true hj)]

private lemma insertMeanPoint_of_gt {n : ℕ} (x : Fin n → ℝ) (k : Fin (n - 1)) (z : ℝ)
    {j : Fin (n + 1)} (hj : k.1 + 1 < j.1) :
    insertMeanPoint x k z j = x ⟨j.1 - 1, by omega⟩ := by
  have h1 : ¬ (j.1 ≤ k.1) := by omega
  have h2 : ¬ (j.1 = k.1 + 1) := by omega
  unfold insertMeanPoint
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

private lemma insertMeanWeight_of_le {n : ℕ} (p q : Fin n → ℝ) (m : ℝ) (k : Fin (n - 1))
    {j : Fin (n + 1)} (hj : j.1 ≤ k.1) :
    insertMeanWeight p q m k j = p ⟨j.1, by omega⟩ - m * q ⟨j.1, by omega⟩ :=
  dite_eq_left_of_eq_true (eq_true hj)

private lemma insertMeanWeight_of_eq {n : ℕ} (p q : Fin n → ℝ) (m : ℝ) (k : Fin (n - 1))
    {j : Fin (n + 1)} (hj : j.1 = k.1 + 1) :
    insertMeanWeight p q m k j = m := by
  have h1 : ¬ (j.1 ≤ k.1) := by omega
  unfold insertMeanWeight
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true hj)]

private lemma insertMeanWeight_of_gt {n : ℕ} (p q : Fin n → ℝ) (m : ℝ) (k : Fin (n - 1))
    {j : Fin (n + 1)} (hj : k.1 + 1 < j.1) :
    insertMeanWeight p q m k j = p ⟨j.1 - 1, by omega⟩ - m * q ⟨j.1 - 1, by omega⟩ := by
  have h1 : ¬ (j.1 ≤ k.1) := by omega
  have h2 : ¬ (j.1 = k.1 + 1) := by omega
  unfold insertMeanWeight
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

/-- Theorem 8 (, eq. `(3.9)`): adjacent-difference lower bound on
`J_n(f, x, p) - m J_n(f, x, q)` obtained by inserting `x̄_q` between `x_k` and `x_{k+1}` in
Theorem 3. -/
theorem uniformConvexOn_jensen_ratio_adjacent_bound {n : ℕ} [NeZero n] {I : Set ℝ} {Φ f : ℝ → ℝ}
    (hf : UniformConvexOn I Φ f) (hΦ_nonneg : ∀ r, 0 ≤ r → 0 ≤ Φ r)
    (hΦ_mono : MonotoneOn Φ (Set.Ici 0)) {x p q : Fin n → ℝ} (hx : ∀ i, x i ∈ I)
    (hx_mono : Monotone x) (hp₀ : ∀ i, 0 ≤ p i) (hq₀ : ∀ i, 0 < q i)
    (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1) (k : Fin (n - 1))
    (hk_lo : x ⟨k.1, Nat.lt_of_lt_pred k.2⟩ ≤ ∑ j, q j * x j)
    (hk_hi : ∑ j, q j * x j ≤ x ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩) :
    let m : ℝ := ratioMin p q
    let xq : ℝ := ∑ j, q j * x j
    (∑ i ∈ univ.erase k,
        (p ⟨i.1, Nat.lt_of_lt_pred i.2⟩ - m * q ⟨i.1, Nat.lt_of_lt_pred i.2⟩) *
          (p ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ - m * q ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) *
          Φ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ - x ⟨i.1, Nat.lt_of_lt_pred i.2⟩)) +
      m * (p ⟨k.1, Nat.lt_of_lt_pred k.2⟩ - m * q ⟨k.1, Nat.lt_of_lt_pred k.2⟩) *
        Φ (xq - x ⟨k.1, Nat.lt_of_lt_pred k.2⟩) +
      m * (p ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ - m * q ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩) *
        Φ (x ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ - xq) ≤
      jensenFunctional f x p - m * jensenFunctional f x q := by
  intro m xq
  have hm_nonneg : 0 ≤ m := ratioMin_nonneg hp₀ hq₀
  have hdiff_nonneg : ∀ i, 0 ≤ p i - m * q i := fun i ↦ by
    have := (le_div_iff₀ (hq₀ i)).mp (ratioMin_le p q i)
    linarith
  have hxq_mem : xq ∈ I := hf.1.sum_mem (fun i _ ↦ (hq₀ i).le) hq₁ (fun i _ ↦ hx i)
  let y : Fin (n + 1) → ℝ := insertMeanPoint x k xq
  let d : Fin (n + 1) → ℝ := insertMeanWeight p q m k
  have hy_mem : ∀ j, y j ∈ I := by
    intro j
    dsimp [y, insertMeanPoint]
    split_ifs
    · exact hx _
    · exact hxq_mem
    · exact hx _
  have hd₀ : ∀ j, 0 ≤ d j := by
    intro j
    dsimp [d, insertMeanWeight]
    split_ifs
    · exact hdiff_nonneg _
    · exact hm_nonneg
    · exact hdiff_nonneg _
  have hy_mono : Monotone y := by
    intro a b hab
    have hab' : a.1 ≤ b.1 := hab
    dsimp [y, insertMeanPoint]
    split_ifs with ha1 ha2 hb1 hb2 hb1' hb2'
    · exact hx_mono (Fin.mk_le_mk.mpr hab')
    · exact (hx_mono (Fin.mk_le_mk.mpr (by omega : a.1 ≤ k.1))).trans hk_lo
    · exact hx_mono (Fin.mk_le_mk.mpr (by omega : a.1 ≤ b.1 - 1))
    · omega
    · exact le_rfl
    · exact hk_hi.trans (hx_mono (Fin.mk_le_mk.mpr (by omega : k.1 + 1 ≤ b.1 - 1)))
    · omega
    · omega
    · exact hx_mono (Fin.mk_le_mk.mpr (by omega : a.1 - 1 ≤ b.1 - 1))
  let idxIns : Fin (n + 1) := ⟨k.1 + 1, by have := k.2; omega⟩
  have hsum_ins : ∀ w : Fin (n + 1) → ℝ,
      ∑ j : Fin (n + 1), w j =
        w idxIns + ∑ i : Fin n, w (if i.1 ≤ k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩) := by
    intro w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxIns)]
    congr 1
    symm
    refine Finset.sum_bij (s := univ) (t := univ.erase idxIns)
      (f := fun i : Fin n ↦ w (if i.1 ≤ k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩))
      (g := w)
      (fun (i : Fin n) _ ↦ if i.1 ≤ k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩)
      ?_ ?_ ?_ ?_
    · intro i _
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h
      have := congrArg Fin.val h
      dsimp [idxIns] at this
      split_ifs at this <;> dsimp at this <;> omega
    · intro i₁ _ i₂ _ h
      have := congrArg Fin.val h
      split_ifs at this <;> dsimp at this <;> ext <;> omega
    · intro j hj
      have hne : j.1 ≠ k.1 + 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      by_cases hle : j.1 ≤ k.1
      · refine ⟨⟨j.1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only [hle, ↓reduceIte]
      · refine ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        have hnot : ¬ j.1 - 1 ≤ k.1 := by omega
        simp only [hnot, ↓reduceIte]
        ext
        dsimp
        omega
    · intro _ _
      rfl
  have hd₁ : ∑ j, d j = 1 := by
    rw [hsum_ins d]
    have hins : d idxIns = m := insertMeanWeight_of_eq p q m k rfl
    have hrest : ∀ i : Fin n,
        d (if i.1 ≤ k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩) = p i - m * q i := by
      intro i
      by_cases hik : i.1 ≤ k.1
      · simp only [hik, ↓reduceIte]
        exact insertMeanWeight_of_le p q m k hik
      · have hgt : k.1 + 1 < i.1 + 1 := by omega
        simp only [hik, ↓reduceIte]
        dsimp [d]
        rw [insertMeanWeight_of_gt p q m k hgt]
        simp only [Nat.add_sub_cancel]
    simp_rw [hins, hrest, sum_sub_distrib, ← mul_sum, hp₁, hq₁, mul_one]
    ring
  have hth3 := uniformConvexOn_adjacent_modulus_le_jensenFunctional hf hΦ_nonneg hΦ_mono hy_mem hd₀
    hd₁ (Equiv.refl _) hy_mono
  have hJ_eq :
      jensenFunctional f y d = jensenFunctional f x p - m * jensenFunctional f x q := by
    rw [jensenFunctional_real_apply, jensenFunctional_real_apply, jensenFunctional_real_apply,
      hsum_ins (fun j ↦ d j * f (y j)), hsum_ins (fun j ↦ d j * y j)]
    have hins_f : d idxIns * f (y idxIns) = m * f xq := by
      dsimp [d, y]
      rw [insertMeanWeight_of_eq p q m k rfl, insertMeanPoint_of_eq x k xq rfl]
    have hins_x : d idxIns * y idxIns = m * xq := by
      dsimp [d, y]
      rw [insertMeanWeight_of_eq p q m k rfl, insertMeanPoint_of_eq x k xq rfl]
    have hrest_f : ∀ i : Fin n,
        d (if i.1 ≤ k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩) *
          f (y (if i.1 ≤ k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩)) =
        (p i - m * q i) * f (x i) := by
      intro i
      by_cases hik : i.1 ≤ k.1
      · simp only [hik, ↓reduceIte]
        dsimp [d, y]
        rw [insertMeanWeight_of_le p q m k hik, insertMeanPoint_of_le x k xq hik]
      · have hgt : k.1 + 1 < i.1 + 1 := by omega
        simp only [hik, ↓reduceIte]
        dsimp [d, y]
        rw [insertMeanWeight_of_gt p q m k hgt, insertMeanPoint_of_gt x k xq hgt]
        simp only [Nat.add_sub_cancel]
    have hrest_x : ∀ i : Fin n,
        d (if i.1 ≤ k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩) *
          y (if i.1 ≤ k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩) =
        (p i - m * q i) * x i := by
      intro i
      by_cases hik : i.1 ≤ k.1
      · simp only [hik, ↓reduceIte]
        dsimp [d, y]
        rw [insertMeanWeight_of_le p q m k hik, insertMeanPoint_of_le x k xq hik]
      · have hgt : k.1 + 1 < i.1 + 1 := by omega
        simp only [hik, ↓reduceIte]
        dsimp [d, y]
        rw [insertMeanWeight_of_gt p q m k hgt, insertMeanPoint_of_gt x k xq hgt]
        simp only [Nat.add_sub_cancel]
    simp_rw [hins_f, hins_x, hrest_f, hrest_x, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    have harg : m * xq + (∑ i, p i * x i - m * ∑ i, q i * x i) = ∑ i, p i * x i := by
      dsimp [xq]
      ring
    rw [harg]
    ring
  let idxL : Fin n := ⟨k.1, by have := k.2; omega⟩
  let idxR : Fin n := ⟨k.1 + 1, by have := k.2; omega⟩
  have hadj_eq :
      ∑ j : Fin n, d ⟨j.1, by omega⟩ * d ⟨j.1 + 1, by omega⟩ *
        Φ (y ⟨j.1 + 1, by omega⟩ - y ⟨j.1, by omega⟩) =
      (∑ i ∈ univ.erase k,
          (p ⟨i.1, Nat.lt_of_lt_pred i.2⟩ - m * q ⟨i.1, Nat.lt_of_lt_pred i.2⟩) *
            (p ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ - m * q ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) *
            Φ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ - x ⟨i.1, Nat.lt_of_lt_pred i.2⟩)) +
        m * (p ⟨k.1, Nat.lt_of_lt_pred k.2⟩ - m * q ⟨k.1, Nat.lt_of_lt_pred k.2⟩) *
          Φ (xq - x ⟨k.1, Nat.lt_of_lt_pred k.2⟩) +
        m * (p ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ - m * q ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩) *
          Φ (x ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ - xq) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxL)]
    have hRL_ne : idxR ≠ idxL := by
      intro h
      have := congrArg Fin.val h
      dsimp [idxR, idxL] at this
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hRL_ne, Finset.mem_univ idxR⟩)]
    have hL_term :
        d ⟨idxL.1, by omega⟩ * d ⟨idxL.1 + 1, by omega⟩ *
          Φ (y ⟨idxL.1 + 1, by omega⟩ - y ⟨idxL.1, by omega⟩) =
        m * (p ⟨k.1, Nat.lt_of_lt_pred k.2⟩ - m * q ⟨k.1, Nat.lt_of_lt_pred k.2⟩) *
          Φ (xq - x ⟨k.1, Nat.lt_of_lt_pred k.2⟩) := by
      dsimp [d, y]
      rw [insertMeanWeight_of_le p q m k le_rfl, insertMeanWeight_of_eq p q m k rfl,
        insertMeanPoint_of_eq x k xq rfl, insertMeanPoint_of_le x k xq le_rfl]
      ring
    have hR_term :
        d ⟨idxR.1, by omega⟩ * d ⟨idxR.1 + 1, by omega⟩ *
          Φ (y ⟨idxR.1 + 1, by omega⟩ - y ⟨idxR.1, by omega⟩) =
        m * (p ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ - m * q ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩) *
          Φ (x ⟨k.1 + 1, Nat.add_lt_of_lt_sub k.2⟩ - xq) := by
      have hgt : k.1 + 1 < idxR.1 + 1 := by dsimp [idxR]; omega
      dsimp [d, y]
      rw [insertMeanWeight_of_eq p q m k rfl, insertMeanWeight_of_gt p q m k hgt,
        insertMeanPoint_of_gt x k xq hgt, insertMeanPoint_of_eq x k xq rfl]
      simp only [idxR, Nat.add_sub_cancel]
    let mapIdx : Fin n → Fin (n - 1) :=
      fun j ↦ if hlt : j.1 < k.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by omega⟩
    have hrest_sum :
        ∑ j ∈ (univ.erase idxL).erase idxR,
          d ⟨j.1, by omega⟩ * d ⟨j.1 + 1, by omega⟩ *
            Φ (y ⟨j.1 + 1, by omega⟩ - y ⟨j.1, by omega⟩) =
        ∑ i ∈ univ.erase k,
          (p ⟨i.1, Nat.lt_of_lt_pred i.2⟩ - m * q ⟨i.1, Nat.lt_of_lt_pred i.2⟩) *
            (p ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ - m * q ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) *
            Φ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ - x ⟨i.1, Nat.lt_of_lt_pred i.2⟩) := by
      refine Finset.sum_bij
        (s := (univ.erase idxL).erase idxR) (t := univ.erase k)
        (f := fun j ↦ d ⟨j.1, by omega⟩ * d ⟨j.1 + 1, by omega⟩ *
          Φ (y ⟨j.1 + 1, by omega⟩ - y ⟨j.1, by omega⟩))
        (g := fun i ↦
          (p ⟨i.1, Nat.lt_of_lt_pred i.2⟩ - m * q ⟨i.1, Nat.lt_of_lt_pred i.2⟩) *
            (p ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ - m * q ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) *
            Φ (x ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ - x ⟨i.1, Nat.lt_of_lt_pred i.2⟩))
        (fun j _ ↦ mapIdx j)
        ?_ ?_ ?_ ?_
      · intro j hj
        have hjR : j ≠ idxR := (Finset.mem_erase.mp hj).1
        have hjL : j ≠ idxL := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hneR : j.1 ≠ k.1 + 1 := fun h ↦ hjR (Fin.ext h)
        have hneL : j.1 ≠ k.1 := fun h ↦ hjL (Fin.ext h)
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro h
        have := congrArg Fin.val h
        dsimp [mapIdx] at this
        split_ifs at this <;> dsimp at this <;> omega
      · intro j₁ hj₁ j₂ hj₂ h
        have hj₁R : j₁ ≠ idxR := (Finset.mem_erase.mp hj₁).1
        have hj₁L : j₁ ≠ idxL := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₁).2).1
        have hj₂R : j₂ ≠ idxR := (Finset.mem_erase.mp hj₂).1
        have hj₂L : j₂ ≠ idxL := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1
        have hne₁R : j₁.1 ≠ k.1 + 1 := fun e ↦ hj₁R (Fin.ext e)
        have hne₁L : j₁.1 ≠ k.1 := fun e ↦ hj₁L (Fin.ext e)
        have hne₂R : j₂.1 ≠ k.1 + 1 := fun e ↦ hj₂R (Fin.ext e)
        have hne₂L : j₂.1 ≠ k.1 := fun e ↦ hj₂L (Fin.ext e)
        have := congrArg Fin.val h
        dsimp [mapIdx] at this
        split_ifs at this <;> dsimp at this <;> ext <;> omega
      · intro i hi
        have hik : i.1 ≠ k.1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        by_cases hlt : i.1 < k.1
        · have hj_mem : (⟨i.1, by omega⟩ : Fin n) ∈ (univ.erase idxL).erase idxR := by
            rw [Finset.mem_erase, Finset.mem_erase]
            refine ⟨?_, ?_, Finset.mem_univ _⟩ <;> intro h <;>
              have := congrArg Fin.val h <;> dsimp [idxR, idxL] at this <;> omega
          refine ⟨⟨i.1, by omega⟩, hj_mem, ?_⟩
          dsimp [mapIdx]
          rw [dite_eq_left_of_eq_true (eq_true hlt)]
        · have hj_mem : (⟨i.1 + 1, by omega⟩ : Fin n) ∈ (univ.erase idxL).erase idxR := by
            rw [Finset.mem_erase, Finset.mem_erase]
            refine ⟨?_, ?_, Finset.mem_univ _⟩ <;> intro h <;>
              have := congrArg Fin.val h <;> dsimp [idxR, idxL] at this <;> omega
          refine ⟨⟨i.1 + 1, by omega⟩, hj_mem, ?_⟩
          have hnot : ¬ (i.1 + 1 < k.1) := by omega
          dsimp [mapIdx]
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
      · intro j hj
        have hjR : j ≠ idxR := (Finset.mem_erase.mp hj).1
        have hjL : j ≠ idxL := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hneR : j.1 ≠ k.1 + 1 := fun e ↦ hjR (Fin.ext e)
        have hneL : j.1 ≠ k.1 := fun e ↦ hjL (Fin.ext e)
        by_cases hlt : j.1 < k.1
        · have h1 : j.1 ≤ k.1 := hlt.le
          have h2 : j.1 + 1 ≤ k.1 := by omega
          have hmap : mapIdx j = ⟨j.1, by omega⟩ := by
            dsimp [mapIdx]
            exact dite_eq_left_of_eq_true (eq_true hlt)
          simp only [hmap]
          dsimp [d, y]
          rw [insertMeanWeight_of_le p q m k (j := ⟨j.1, by omega⟩) h1,
            insertMeanWeight_of_le p q m k (j := ⟨j.1 + 1, by omega⟩) h2,
            insertMeanPoint_of_le x k xq (j := ⟨j.1, by omega⟩) h1,
            insertMeanPoint_of_le x k xq (j := ⟨j.1 + 1, by omega⟩) h2]
        · have hgt1 : k.1 + 1 < j.1 := by omega
          have hgt2 : k.1 + 1 < j.1 + 1 := by omega
          have hsub : j.1 + 1 - 1 = (j.1 - 1) + 1 := by omega
          have hmap : mapIdx j = ⟨j.1 - 1, by omega⟩ := by
            dsimp [mapIdx]
            exact dite_eq_right_of_eq_false (eq_false hlt)
          simp only [hmap]
          dsimp [d, y]
          rw [insertMeanWeight_of_gt p q m k (j := ⟨j.1, by omega⟩) hgt1,
            insertMeanWeight_of_gt p q m k (j := ⟨j.1 + 1, by omega⟩) hgt2,
            insertMeanPoint_of_gt x k xq (j := ⟨j.1, by omega⟩) hgt1,
            insertMeanPoint_of_gt x k xq (j := ⟨j.1 + 1, by omega⟩) hgt2]
          simp only [hsub]
    rw [hL_term, hR_term, hrest_sum]
    ring
  simp only [Equiv.refl_apply] at hth3
  exact hadj_eq ▸ hJ_eq ▸ hth3

end Theorem8

/-! ### Theorem 9 and Remark 4: Two-Point Refinements via Definition 1 -/

section Theorem9AndRemark4

/-- Theorem 9, eq. `(3.12)`: two-point refinement of the lower bound in
Theorem 5 for generalized `Φ`-uniformly convex `f`. -/
theorem generalized_uniformConvexOn_two_point_ratio_bound {I : Set ℝ} {Φ f : ℝ → ℝ}
    (hf : UniformConvexOn I Φ f) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    {p0 p1 q0 q1 : ℝ} (hp0 : 0 ≤ p0) (_hp1 : 0 ≤ p1) (hq0 : 0 < q0) (hq1 : 0 < q1)
    (hp₁ : p0 + p1 = 1) (hq₁ : q0 + q1 = 1) (hm_le : p0 / q0 ≤ p1 / q1) :
    let m : ℝ := p0 / q0
    m * (1 - m) * Φ (q0 * |b - a|) ≤
      p0 * f a + p1 * f b - f (p0 * a + p1 * b) -
        m * (q0 * f a + q1 * f b - f (q0 * a + q1 * b)) := by
  intro m
  have hm_nonneg : 0 ≤ m := div_nonneg hp0 hq0.le
  have hm_le1 : m ≤ 1 := by
    by_contra hgt
    push Not at hgt
    linarith [(lt_div_iff₀ hq0).mp hgt, (lt_div_iff₀ hq1).mp (hgt.trans_le hm_le)]
  have hd2_nonneg : 0 ≤ p1 - m * q1 := by
    have := (le_div_iff₀ hq1).mp hm_le
    linarith
  have hd_sum : m + (p1 - m * q1) = 1 := by
    have hp1_eq : p1 = 1 - p0 := by linarith
    have hq1_eq : q1 = 1 - q0 := by linarith
    rw [hp1_eq, hq1_eq]
    dsimp [m]
    field_simp [hq0.ne']
    ring
  have hd2_eq : p1 - m * q1 = 1 - m := by linarith
  have hy1_mem : q0 * a + q1 * b ∈ I := by
    simpa [smul_eq_mul] using hf.1 ha hb hq0.le hq1.le hq₁
  have hcomb : m • (q0 * a + q1 * b) + (p1 - m * q1) • b = p0 * a + p1 * b := by
    rw [smul_eq_mul, smul_eq_mul]
    have hm_q0 : m * q0 = p0 := div_mul_cancel₀ p0 hq0.ne'
    calc
      m * (q0 * a + q1 * b) + (p1 - m * q1) * b = (m * q0) * a + p1 * b := by ring
      _ = p0 * a + p1 * b := by rw [hm_q0]
  have hdiff : |(q0 * a + q1 * b) - b| = q0 * |b - a| := by
    have h1 : (q0 * a + q1 * b) - b = -(q0 * (b - a)) := by
      have hq1_eq : q1 = 1 - q0 := by linarith
      rw [hq1_eq]
      ring
    rw [h1, abs_neg, abs_mul, abs_of_pos hq0]
  have huc := hf.2 hy1_mem hb hm_nonneg hd2_nonneg hd_sum
  rw [hcomb, Real.norm_eq_abs, hdiff, hd2_eq, smul_eq_mul, smul_eq_mul] at huc
  have hrewrite :
      p0 * f a + p1 * f b - f (p0 * a + p1 * b) -
        m * (q0 * f a + q1 * f b - f (q0 * a + q1 * b)) =
      m * f (q0 * a + q1 * b) + (1 - m) * f b - f (p0 * a + p1 * b) := by
    have hm_q0 : m * q0 = p0 := div_mul_cancel₀ p0 hq0.ne'
    calc
      p0 * f a + p1 * f b - f (p0 * a + p1 * b) -
          m * (q0 * f a + q1 * f b - f (q0 * a + q1 * b)) =
        (p0 - m * q0) * f a + m * f (q0 * a + q1 * b) + (p1 - m * q1) * f b -
          f (p0 * a + p1 * b) := by ring
      _ = m * f (q0 * a + q1 * b) + (1 - m) * f b - f (p0 * a + p1 * b) := by
        rw [hm_q0, sub_self, zero_mul, zero_add, hd2_eq]
  rw [hrewrite]
  linarith

/-- Theorem 9, eq. `(3.13)`: midpoint specialization (`q_0 = q_1 = 1/2`). -/
theorem generalized_uniformConvexOn_two_point_midpoint_bound {I : Set ℝ} {Φ f : ℝ → ℝ}
    (hf : UniformConvexOn I Φ f) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    {p0 p1 : ℝ} (hp0 : 0 ≤ p0) (hp₁ : p0 + p1 = 1) (hp01 : p0 ≤ p1) :
    2 * p0 * (1 - 2 * p0) * Φ (|b - a| / 2) ≤
      p0 * f a + p1 * f b - f (p0 * a + p1 * b) -
        2 * p0 * ((f a + f b) / 2 - f ((a + b) / 2)) := by
  have h312 := generalized_uniformConvexOn_two_point_ratio_bound hf ha hb hp0 (hp0.trans hp01)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) hp₁ (by norm_num)
    (by linarith)
  dsimp only at h312
  have hm_val : p0 / (1 / 2 : ℝ) = 2 * p0 := by ring
  have harg : (1 / 2 : ℝ) * |b - a| = |b - a| / 2 := by ring
  have hmid : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  have hfmid : (1 / 2 : ℝ) * f a + (1 / 2 : ℝ) * f b = (f a + f b) / 2 := by ring
  rw [hm_val, harg, hmid, hfmid] at h312
  exact h312

/-- Theorem 9, eq. `(3.14)`: optimal choice `p_0 = 1/4, p_1 = 3/4` maximizing
`2 p_0 (1 - 2 p_0)` at `1/4`. -/
theorem generalized_uniformConvexOn_quarter_three_quarters_bound {I : Set ℝ} {Φ f : ℝ → ℝ}
    (hf : UniformConvexOn I Φ f) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    (1 / 4 : ℝ) * Φ (|b - a| / 2) ≤
      (1 / 4 : ℝ) * f a + (3 / 4 : ℝ) * f b - f ((1 / 4 : ℝ) * a + (3 / 4 : ℝ) * b) -
        (1 / 2 : ℝ) * ((f a + f b) / 2 - f ((a + b) / 2)) := by
  have h313 := generalized_uniformConvexOn_two_point_midpoint_bound hf ha hb
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) + 3 / 4 = 1)
    (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
  norm_num at h313
  exact h313

/-- Remark 4: when `Φ(r) / r^2` is increasing on `(0, ∞)` (with `Φ(0) = 0`),
the `(3.7)` lower bound `Φ(|b - a| / 4)` at `(p_0, p_1) = (1/4, 3/4)` is dominated by the
`(3.14)` lower bound `(1 / 4) * Φ(|b - a| / 2)`. -/
theorem remark4_comparison {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 0)
    (hΦ_ratio_mono : MonotoneOn (fun r ↦ Φ r / r ^ 2) (Set.Ioi 0)) (a b : ℝ) :
    (1 / 2 : ℝ) * Φ |(a + b) / 2 - ((1 / 4 : ℝ) * a + (3 / 4 : ℝ) * b)| +
        (1 - 2 * (1 / 4 : ℝ)) * Φ ((1 / 4 : ℝ) * |b - a|) ≤
      (1 / 4 : ℝ) * Φ (|b - a| / 2) := by
  have habs1 : |(a + b) / 2 - ((1 / 4 : ℝ) * a + (3 / 4 : ℝ) * b)| = |b - a| / 4 := by
    have h1 : (a + b) / 2 - ((1 / 4 : ℝ) * a + (3 / 4 : ℝ) * b) = -(1 / 4 : ℝ) * (b - a) := by
      ring
    rw [h1, abs_mul, abs_neg]
    norm_num
    ring
  have harg2 : (1 / 4 : ℝ) * |b - a| = |b - a| / 4 := by ring
  rw [habs1, harg2]
  have hsum :
      (1 / 2 : ℝ) * Φ (|b - a| / 4) + (1 - 2 * (1 / 4 : ℝ)) * Φ (|b - a| / 4) =
        Φ (|b - a| / 4) := by ring
  rw [hsum]
  by_cases hab : a = b
  · subst hab
    simp [hΦ0]
  · have hpos : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))
    have hr1 : 0 < |b - a| / 4 := by linarith
    have hr2 : 0 < |b - a| / 2 := by linarith
    have hle : |b - a| / 4 ≤ |b - a| / 2 := by linarith
    have hmono := hΦ_ratio_mono hr1 hr2 hle
    dsimp only at hmono
    rw [div_le_div_iff₀ (sq_pos_of_pos hr1) (sq_pos_of_pos hr2)] at hmono
    have hsq : (|b - a| / 2) ^ 2 = 4 * (|b - a| / 4) ^ 2 := by ring
    rw [hsq] at hmono
    nlinarith [sq_pos_of_pos hr1]

end Theorem9AndRemark4

end Papers.arxiv_2405_15681
