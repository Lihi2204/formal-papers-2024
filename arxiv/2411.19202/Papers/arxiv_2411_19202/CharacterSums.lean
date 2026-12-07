module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Zsuzsa Weiner, "Points
   below a parabola in affine planes of prime order", arXiv:2411.19202,
   https://arxiv.org/abs/2411.19202, DOI: https://doi.org/10.36045/j.bbms.241203. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Character Sums Modulo a Prime

This module formalizes the character sum definitions and bounds from Section 2 of Sam Adriaensen
and Zsuzsa Weiner, *"Points below a parabola in affine planes of prime order"*
(arXiv:2411.19202v2), under standard Lean axioms:

- Canonical integer representative `nu`, sets `nonZeroSquares` and `nonSquares`, and real-valued
  quadratic characters `quadChar` and `quadCharInt` on `ZMod p` and `ℤ`.
- The Pólya–Vinogradov inequality (`polya_vinogradov_bound`, `Res:PolyaVinogradov`).
- The Sárközy–Sokolovskiĭ–Csikvári lower bound (`csikvari_lower_bound`, `Res:Csikvari`).
-/

@[expose] public section

namespace Papers.arxiv_2411_19202

open scoped BigOperators

section Definitions

/-- Canonical integer representative `ν(x) ∈ {0, ..., p - 1}` of an element `x ∈ ZMod p`. -/
def nu (p : ℕ) (x : ZMod p) : ℕ := x.val

/-- Unfolding lemma for `nu`. -/
theorem nu_def (p : ℕ) (x : ZMod p) : nu p x = x.val := rfl

variable (p : ℕ) [Fact p.Prime]

@[simp]
theorem nu_zero : nu p 0 = 0 := ZMod.val_zero

@[simp]
theorem nu_one (hp : 1 < p) : nu p 1 = 1 := by
  have hp1 : Fact (1 < p) := ⟨hp⟩
  exact ZMod.val_one p

/-- The canonical representative `nu p x` is strictly less than `p`. -/
theorem nu_lt (x : ZMod p) : nu p x < p := ZMod.val_lt x

/-- Canonical representative of `-x` for nonzero `x : ZMod p`. -/
theorem nu_neg {x : ZMod p} (hx : x ≠ 0) : nu p (-x) = p - nu p x := by
  rw [nu_def, nu_def, ZMod.neg_val']
  have hpos : 0 < x.val := ZMod.val_pos.mpr hx
  have hlt : x.val < p := ZMod.val_lt x
  exact Nat.mod_eq_of_lt (by omega)

/-- Canonical representative of `x + 1` when `x + 1 ≠ 0`. -/
theorem nu_add_one {x : ZMod p} (hx : x + 1 ≠ 0) : nu p (x + 1) = nu p x + 1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h1 : (1 : ZMod p).val = 1 := nu_one p hp
  have hxlt : x.val < p := ZMod.val_lt x
  rw [nu_def, nu_def, ZMod.val_add, h1]
  have hlt : x.val + 1 < p := by
    by_contra! hge
    have heq : x.val + 1 = p := by omega
    apply hx
    have hcast : x = ((x.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val x).symm
    rw [hcast, ← Nat.cast_one, ← Nat.cast_add, heq, ZMod.natCast_self]
  exact Nat.mod_eq_of_lt hlt

/-- The finset `Q` of nonzero squares in `ZMod p`. -/
def nonZeroSquares : Finset (ZMod p) :=
  Finset.univ.filter fun x ↦ x ≠ 0 ∧ IsSquare x

@[simp]
theorem mem_nonZeroSquares {x : ZMod p} :
    x ∈ nonZeroSquares p ↔ x ≠ 0 ∧ IsSquare x := by
  simp [nonZeroSquares]

/-- The finset `N` of non-squares in `ZMod p`. -/
def nonSquares : Finset (ZMod p) :=
  Finset.univ.filter fun x ↦ ¬ IsSquare x

@[simp]
theorem mem_nonSquares {x : ZMod p} :
    x ∈ nonSquares p ↔ ¬ IsSquare x := by
  simp [nonSquares]

/-- The sets `nonZeroSquares p` and `nonSquares p` are disjoint. -/
theorem disjoint_nonZeroSquares_nonSquares :
    Disjoint (nonZeroSquares p) (nonSquares p) := by
  rw [Finset.disjoint_left]
  intro x hxQ hxN
  exact (mem_nonSquares p).mp hxN ((mem_nonZeroSquares p).mp hxQ).2

/-- The union of `nonZeroSquares p` and `nonSquares p` is `(ZMod p) \ {0}`. -/
theorem nonZeroSquares_union_nonSquares :
    nonZeroSquares p ∪ nonSquares p = Finset.univ.erase 0 := by
  ext x
  simp only [Finset.mem_union, mem_nonZeroSquares, mem_nonSquares, Finset.mem_erase,
    Finset.mem_univ, and_true]
  by_cases hx : x = 0
  · subst hx; simp
  · simp [hx, em]

/-- The real-valued quadratic character `χ : ZMod p → ℝ`. -/
def quadChar (x : ZMod p) : ℝ :=
  (quadraticChar (ZMod p) x : ℝ)

/-- Unfolding lemma for `quadChar`. -/
theorem quadChar_def (x : ZMod p) : quadChar p x = (quadraticChar (ZMod p) x : ℝ) := rfl

@[simp]
theorem quadChar_zero : quadChar p 0 = 0 := by
  simp [quadChar]

@[simp]
theorem quadChar_one : quadChar p 1 = 1 := by
  simp [quadChar]

/-- Multiplicativity of `quadChar`. -/
theorem quadChar_mul (x y : ZMod p) :
    quadChar p (x * y) = quadChar p x * quadChar p y := by
  simp only [quadChar_def, map_mul, Int.cast_mul]

/-- `quadChar p x = 1` iff `x` is a nonzero square. -/
theorem quadChar_eq_one_iff {x : ZMod p} (hx : x ≠ 0) :
    quadChar p x = 1 ↔ IsSquare x := by
  rw [quadChar_def, Int.cast_eq_one, quadraticChar_one_iff_isSquare hx]

/-- `quadChar p x = -1` iff `x` is not a square. -/
theorem quadChar_eq_neg_one_iff {x : ZMod p} :
    quadChar p x = -1 ↔ ¬ IsSquare x := by
  rw [quadChar_def, ← quadraticChar_neg_one_iff_not_isSquare]
  exact_mod_cast Iff.rfl

/-- For nonzero `x`, `quadChar p x ^ 2 = 1`. -/
theorem quadChar_sq_eq_one {x : ZMod p} (hx : x ≠ 0) :
    quadChar p x ^ 2 = 1 := by
  rw [quadChar_def]
  exact_mod_cast quadraticChar_sq_one hx

/-- `|quadChar p x| ≤ 1` for all `x : ZMod p`. -/
theorem abs_quadChar_le_one (x : ZMod p) : |quadChar p x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · have h := quadChar_sq_eq_one p hx
    nlinarith [abs_nonneg (quadChar p x), sq_abs (quadChar p x)]

/-- The sum of `quadChar p` over all of `ZMod p` vanishes for odd primes `p > 2`. -/
theorem sum_quadChar (hp : 2 < p) : ∑ x : ZMod p, quadChar p x = 0 := by
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  simp only [quadChar_def]
  exact_mod_cast quadraticChar_sum_zero hrc

/-- Number of nonzero squares equals number of nonsquares for an odd prime `p > 2`. -/
theorem card_nonZeroSquares_eq_card_nonSquares (hp : 2 < p) :
    (nonZeroSquares p).card = (nonSquares p).card := by
  have hsum : ∑ x : ZMod p, quadChar p x = 0 := sum_quadChar p hp
  have huniv : (Finset.univ : Finset (ZMod p)) =
      insert 0 (nonZeroSquares p ∪ nonSquares p) := by
    rw [nonZeroSquares_union_nonSquares, Finset.insert_erase (Finset.mem_univ 0)]
  rw [huniv, Finset.sum_insert (by simp), quadChar_zero, zero_add,
    Finset.sum_union (disjoint_nonZeroSquares_nonSquares p)] at hsum
  have hQ : ∑ x ∈ nonZeroSquares p, quadChar p x = (nonZeroSquares p).card := by
    rw [Finset.sum_congr rfl fun x hx ↦ (quadChar_eq_one_iff p ((mem_nonZeroSquares p).mp hx).1).mpr
      ((mem_nonZeroSquares p).mp hx).2]
    simp
  have hN : ∑ x ∈ nonSquares p, quadChar p x = -((nonSquares p).card : ℝ) := by
    rw [Finset.sum_congr rfl fun x hx ↦
      (quadChar_eq_neg_one_iff p).mpr ((mem_nonSquares p).mp hx)]
    simp
  rw [hQ, hN] at hsum
  have hcast : ((nonZeroSquares p).card : ℝ) = ((nonSquares p).card : ℝ) := by linarith
  exact Nat.cast_injective hcast

/-- Cardinality of `nonZeroSquares p` is `(p - 1) / 2` for an odd prime `p > 2`. -/
theorem card_nonZeroSquares (hp : 2 < p) :
    (nonZeroSquares p).card = (p - 1) / 2 := by
  have h1 := card_nonZeroSquares_eq_card_nonSquares p hp
  have h2 : (nonZeroSquares p ∪ nonSquares p).card = p - 1 := by
    rw [nonZeroSquares_union_nonSquares, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, ZMod.card]
  rw [Finset.card_union_of_disjoint (disjoint_nonZeroSquares_nonSquares p)] at h2
  omega

/-- Cardinality of `nonSquares p` is `(p - 1) / 2` for an odd prime `p > 2`. -/
theorem card_nonSquares (hp : 2 < p) :
    (nonSquares p).card = (p - 1) / 2 := by
  rw [← card_nonZeroSquares_eq_card_nonSquares p hp, card_nonZeroSquares p hp]

/-- The quadratic character lifted to `ℤ` via `n ↦ (n : ZMod p)`. -/
def quadCharInt (n : ℤ) : ℝ :=
  quadChar p (n : ZMod p)

/-- Unfolding lemma for `quadCharInt`. -/
theorem quadCharInt_def (n : ℤ) : quadCharInt p n = quadChar p (n : ZMod p) := rfl

/-- Periodicity of `quadCharInt` with period `p`. -/
theorem quadCharInt_periodic (n : ℤ) : quadCharInt p (n + p) = quadCharInt p n := by
  simp [quadCharInt]

/-- Value of `quadCharInt` on a natural number. -/
theorem quadCharInt_natCast (n : ℕ) : quadCharInt p n = quadChar p n := by
  simp [quadCharInt]

end Definitions

section AuxiliaryTrig

private lemma norm_exp_I_mul_sub_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ 2 * Real.pi) :
    ‖Complex.exp (Complex.I * θ) - 1‖ = 2 * Real.sin (θ / 2) := by
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsq : ‖Complex.exp (Complex.I * θ) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_comm Complex.I]
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at this
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    linear_combination hsc - 2 * hcos
  nlinarith [norm_nonneg (Complex.exp (Complex.I * θ) - 1)]

private lemma norm_exp_two_pi_div (p : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))‖ = 1 := by
  have harg : 2 * Real.pi * Complex.I / (p : ℂ) =
      Complex.I * Complex.ofReal (2 * Real.pi / (p : ℝ)) := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_I_mul_ofReal]

private lemma one_div_sin_le {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2) :
    1 / Real.sin θ ≤ 1 / θ + (1 - 2 / Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  rw [div_le_iff₀ hsin_pos, add_mul, div_mul_eq_mul_div, ← mul_le_mul_iff_of_pos_right hθ0,
    add_mul, div_mul_cancel₀ _ hθ0.ne']
  have hc_pos : 0 < 1 - 2 / Real.pi := by
    have : 2 < Real.pi := by linarith [Real.pi_gt_three]
    rw [sub_pos, div_lt_one hpi]; exact this
  set c : ℝ := 1 - 2 / Real.pi
  set f : ℝ → ℝ := fun t ↦ Real.sin t * (1 + c * t) - t
  set f' : ℝ → ℝ := fun t ↦ Real.cos t * (1 + c * t) + c * Real.sin t - 1
  set f'' : ℝ → ℝ := fun t ↦ -Real.sin t * (1 + c * t) + 2 * c * Real.cos t
  have hf_deriv : ∀ t, HasDerivAt f (f' t) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ 1 + c * s) c t := by
      simpa using (hasDerivAt_id t |>.const_mul c).const_add 1
    have h2 : HasDerivAt (fun s ↦ Real.sin s * (1 + c * s))
        (Real.cos t * (1 + c * t) + Real.sin t * c) t :=
      (Real.hasDerivAt_sin t).mul h1
    exact (h2.sub (hasDerivAt_id t)).congr_deriv (by
      change Real.cos t * (1 + c * t) + Real.sin t * c - 1 =
        Real.cos t * (1 + c * t) + c * Real.sin t - 1
      ring)
  have hf'_deriv : ∀ t, HasDerivAt f' (f'' t) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ 1 + c * s) c t := by
      simpa using (hasDerivAt_id t |>.const_mul c).const_add 1
    have h2 : HasDerivAt (fun s ↦ Real.cos s * (1 + c * s))
        (-Real.sin t * (1 + c * t) + Real.cos t * c) t :=
      (Real.hasDerivAt_cos t).mul h1
    have h3 : HasDerivAt (fun s ↦ c * Real.sin s) (c * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul c
    convert (h2.add h3).sub_const 1 using 1
    dsimp [f'']; ring
  have hf''_deriv : ∀ t, HasDerivAt f'' (-Real.cos t * (1 + c * t) - 3 * c * Real.sin t) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ 1 + c * s) c t := by
      simpa using (hasDerivAt_id t |>.const_mul c).const_add 1
    have h2 : HasDerivAt (fun s ↦ -Real.sin s * (1 + c * s))
        (-Real.cos t * (1 + c * t) + -Real.sin t * c) t :=
      (Real.hasDerivAt_sin t).neg.mul h1
    have h3 : HasDerivAt (fun s ↦ 2 * c * Real.cos s) (2 * c * -Real.sin t) t :=
      (Real.hasDerivAt_cos t).const_mul (2 * c)
    convert h2.add h3 using 1
    ring
  have hf''_anti : AntitoneOn f'' (Set.Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
    · exact ((Real.continuous_sin.neg.mul
        (continuous_const.add (continuous_const.mul continuous_id))).add
        (continuous_const.mul Real.continuous_cos)).continuousOn
    · intro t _; exact (hf''_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf''_deriv t).deriv]
      have hcos : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2.le⟩
      have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2])
      have h1ct : 0 ≤ 1 + c * t := by nlinarith [ht.1]
      nlinarith
  have hf''0 : 0 ≤ f'' 0 := by simp [f'', hc_pos.le]
  have hf''pi : f'' (Real.pi / 2) ≤ 0 := by
    simp only [f'', Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero, add_zero, neg_one_mul]
    nlinarith
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    ((Real.continuous_sin.neg.mul (continuous_const.add (continuous_const.mul continuous_id))).add
      (continuous_const.mul Real.continuous_cos)).continuousOn ⟨hf''pi, hf''0⟩
  have hf'0 : f' 0 = 0 := by simp [f']
  have hf_diff : Differentiable ℝ f := fun t ↦ (hf_deriv t).differentiableAt
  have hf'_diff : Differentiable ℝ f' := fun t ↦ (hf'_deriv t).differentiableAt
  have hf'_nonneg : ∀ t ∈ Set.Icc 0 θ₀, 0 ≤ f' t := by
    have hmono : MonotoneOn f' (Set.Icc 0 θ₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ₀) hf'_diff.continuous.continuousOn
        hf'_diff.differentiableOn ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hf'_deriv t).deriv, ← hθ₀_eq]
      exact hf''_anti ⟨ht.1.le, ht.2.le.trans hθ₀_mem.2⟩ hθ₀_mem ht.2.le
    intro t ht
    rw [← hf'0]
    exact hmono ⟨le_rfl, hθ₀_mem.1⟩ ht ht.1
  have hf0 : f 0 = 0 := by simp [f]
  have hf_le_θ₀ : ∀ t ∈ Set.Icc 0 θ₀, 0 ≤ f t := by
    have hmono : MonotoneOn f (Set.Icc 0 θ₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ₀) hf_diff.continuous.continuousOn
        hf_diff.differentiableOn ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hf_deriv t).deriv]
      exact hf'_nonneg t ⟨ht.1.le, ht.2.le⟩
    intro t ht
    rw [← hf0]
    exact hmono ⟨le_rfl, hθ₀_mem.1⟩ ht ht.1
  have hfpi : f (Real.pi / 2) = 0 := by
    simp only [f, c, Real.sin_pi_div_two, one_mul]
    field_simp
    ring
  have hf'_anti : AntitoneOn f' (Set.Icc θ₀ (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc θ₀ (Real.pi / 2)) hf'_diff.continuous.continuousOn
      hf'_diff.differentiableOn ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hf'_deriv t).deriv, ← hθ₀_eq]
    exact hf''_anti hθ₀_mem ⟨hθ₀_mem.1.trans ht.1.le, ht.2.le⟩ ht.1.le
  suffices hgoal : 0 ≤ f θ by
    change 0 ≤ Real.sin θ * (1 + c * θ) - θ at hgoal
    linarith
  by_cases hθ_le : θ ≤ θ₀
  · exact hf_le_θ₀ θ ⟨hθ0.le, hθ_le⟩
  · push Not at hθ_le
    by_contra! hneg
    have hfθ₀ : 0 ≤ f θ₀ := hf_le_θ₀ θ₀ ⟨hθ₀_mem.1, le_rfl⟩
    obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_deriv_eq_slope f hθ_le
      hf_diff.continuous.continuousOn hf_diff.differentiableOn
    rw [(hf_deriv ξ₁).deriv] at hξ₁_eq
    have hf'ξ₁ : f' ξ₁ < 0 := by
      rw [hξ₁_eq]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_deriv_eq_slope f
      (show θ < Real.pi / 2 by
        rcases eq_or_lt_of_le hθpi with rfl | hlt
        · linarith [hfpi]
        · exact hlt)
      hf_diff.continuous.continuousOn hf_diff.differentiableOn
    rw [(hf_deriv ξ₂).deriv] at hξ₂_eq
    have hf'ξ₂ : 0 < f' ξ₂ := by
      rw [hξ₂_eq]
      exact div_pos (by linarith [hfpi]) (by linarith [hξ₂_mem.1, hξ₂_mem.2])
    have hanti := hf'_anti ⟨hξ₁_mem.1.le, hξ₁_mem.2.le.trans hθpi⟩
      ⟨hθ_le.le.trans hξ₂_mem.1.le, hξ₂_mem.2.le⟩
      (hξ₁_mem.2.le.trans hξ₂_mem.1.le)
    linarith

end AuxiliaryTrig

section PolyaVinogradov

private lemma sum_Icc_interval_reduction {p : ℕ} [Fact p.Prime] (a b : ℤ) (hp : 2 < p) :
    ∃ (u : ZMod p) (r : ℕ), r < p ∧
      ∑ x ∈ Finset.Icc a b, quadCharInt p x = ∑ j ∈ Finset.range r, quadChar p (u + j) := by
  refine ⟨(a : ZMod p), ?_⟩
  by_cases hab : b < a
  · refine ⟨0, (Fact.out : p.Prime).pos, ?_⟩
    rw [Finset.Icc_eq_empty_of_lt hab]
    simp
  push Not at hab
  set n : ℕ := (b + 1 - a).toNat
  have hn : (n : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by omega)
  have hIcc : ∑ x ∈ Finset.Icc a b, quadCharInt p x =
      ∑ j ∈ Finset.range n, quadChar p ((a : ZMod p) + j) := by
    symm
    refine Finset.sum_bij (fun (j : ℕ) _ ↦ a + (j : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j₁ _ j₂ _ h
      exact Int.ofNat.inj (add_left_cancel h)
    · intro x hx
      rw [Finset.mem_Icc] at hx
      refine ⟨(x - a).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      omega
    · intro j _
      simp [quadCharInt]
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨n % p, Nat.mod_lt n hp_pos, ?_⟩
  rw [hIcc]
  have hdiv : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
  nth_rewrite 1 [hdiv]
  rw [Finset.sum_range_add]
  have hzero : ∑ j ∈ Finset.range (p * (n / p)), quadChar p ((a : ZMod p) + j) = 0 := by
    induction (n / p) with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
      have hblock : ∑ j ∈ Finset.range p, quadChar p ((a : ZMod p) + ↑(p * k + j)) =
          ∑ x : ZMod p, quadChar p x := by
        refine Finset.sum_bij (fun (j : ℕ) _ ↦ (a : ZMod p) + (j : ZMod p)) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ h
          rw [Finset.mem_range] at hj₁ hj₂
          have h' : (j₁ : ZMod p) = (j₂ : ZMod p) := add_left_cancel h
          have hmod := (ZMod.natCast_eq_natCast_iff' j₁ j₂ p).mp h'
          rw [Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod
          exact hmod
        · intro y _
          refine ⟨(y - (a : ZMod p)).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
          rw [ZMod.natCast_zmod_val, add_sub_cancel]
        · intro j _
          push_cast
          simp
      rw [hblock, sum_quadChar p hp]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  simp

private lemma polya_vinogradov_p_ge_five {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (u : ZMod p) (r : ℕ) (_hr : r < p) :
    |∑ j ∈ Finset.range r, quadChar p (u + j)| ≤ Real.sqrt p * Real.log p := by
  have hp : 2 < p := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  set χ : MulChar (ZMod p) ℂ :=
    MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)
  have hχ_apply : ∀ a : ZMod p, χ a = (quadraticChar (ZMod p) a : ℂ) := fun _ ↦ rfl
  have hχ_quad : χ.IsQuadratic := by
    intro a
    rcases quadraticChar_isQuadratic (ZMod p) a with h0 | h1 | hm1
    · left; rw [hχ_apply, h0, Int.cast_zero]
    · right; left; rw [hχ_apply, h1, Int.cast_one]
    · right; right; rw [hχ_apply, hm1, Int.cast_neg, Int.cast_one]
  have hχ_ne_one : χ ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hrc
    intro h1
    have hval : χ a = (1 : MulChar (ZMod p) ℂ) a := by rw [h1]
    rw [hχ_apply, ha, Int.cast_neg, Int.cast_one, MulChar.one_apply a.isUnit] at hval
    norm_num at hval
  let ψ : AddChar (ZMod p) ℂ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive (ZMod p)
  let g : ℂ := gaussSum χ ψ
  have hg_sq : g ^ 2 = χ (-1) * p := by
    simpa [g, ZMod.card] using gaussSum_sq hχ_ne_one hχ_quad hψ
  have hg_norm : ‖g‖ = Real.sqrt p := by
    have hsq : ‖g‖ ^ 2 = Real.sqrt p ^ 2 := by
      rw [← norm_pow, hg_sq, norm_mul, Real.sq_sqrt hp_pos.le]
      rcases hχ_quad (-1) with h0 | h1 | hm1
      · have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [h0, zero_mul] at hg_sq
        exact absurd (sq_eq_zero_iff.mp hg_sq) fun hg0 ↦
          gaussSum_ne_zero_of_nontrivial (by simpa [ZMod.card] using this) hχ_ne_one hψ hg0
      · simp [h1]
      · simp [hm1]
    nlinarith [norm_nonneg g, Real.sqrt_nonneg p]
  have hgauss_expand : ∀ y : ZMod p, χ y * g = ∑ t : ZMod p, χ t * ψ (t * y) := by
    intro y
    by_cases hy : y = 0
    · subst hy
      simp only [MulChar.map_zero, zero_mul, mul_zero, AddChar.map_zero_eq_one, mul_one]
      exact (MulChar.sum_eq_zero_of_ne_one hχ_ne_one).symm
    · let uy : (ZMod p)ˣ := Units.mk0 y hy
      have hms : χ y * gaussSum χ (AddChar.mulShift ψ y) = gaussSum χ ψ :=
        gaussSum_mulShift χ ψ uy
      have hχy_sq : χ y * χ y = 1 := by
        rcases hχ_quad y with h0 | h1 | hm1
        · rw [hχ_apply, Int.cast_eq_zero, quadraticChar_eq_zero_iff] at h0
          exact absurd h0 hy
        · simp [h1]
        · simp [hm1]
      calc χ y * g = χ y * (χ y * gaussSum χ (AddChar.mulShift ψ y)) := by rw [hms]
        _ = (χ y * χ y) * gaussSum χ (AddChar.mulShift ψ y) := by ring
        _ = gaussSum χ (AddChar.mulShift ψ y) := by rw [hχy_sq, one_mul]
        _ = ∑ t : ZMod p, χ t * ψ (t * y) := by
          simp only [gaussSum, AddChar.mulShift_apply, mul_comm y]
  have hsum_eq : (∑ j ∈ Finset.range r, χ (u + j)) * g =
      ∑ t ∈ Finset.univ.erase 0, χ t * ψ (t * u) * (∑ j ∈ Finset.range r, (ψ t) ^ j) := by
    rw [Finset.sum_mul]
    simp_rw [hgauss_expand]
    rw [Finset.sum_comm]
    have hzero_term : (∑ j ∈ Finset.range r, χ 0 * ψ (0 * (u + j))) = 0 := by
      simp [MulChar.map_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), hzero_term, zero_add]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hψ_arg : ψ (t * (u + j)) = ψ (t * u) * (ψ t) ^ j := by
      rw [mul_add, AddChar.map_add_eq_mul]
      congr 1
      have : t * (j : ZMod p) = j • t := by simp [nsmul_eq_mul, mul_comm]
      rw [this, AddChar.map_nsmul_eq_pow]
    rw [hψ_arg]
    ring
  have hcast_sum : (∑ j ∈ Finset.range r, χ (u + j)) =
      ((∑ j ∈ Finset.range r, quadChar p (u + j) : ℝ) : ℂ) := by
    simp only [hχ_apply, quadChar_def, Complex.ofReal_sum, Complex.ofReal_intCast]
  have hnorm_lhs : ‖(∑ j ∈ Finset.range r, χ (u + j)) * g‖ =
      |∑ j ∈ Finset.range r, quadChar p (u + j)| * Real.sqrt p := by
    rw [norm_mul, hg_norm, hcast_sum, Complex.norm_real, Real.norm_eq_abs]
  set ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ₀_prim : IsPrimitiveRoot ζ₀ p := Complex.isPrimitiveRoot_exp p (by omega)
  have hψ1_pow : ψ 1 ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨k, hk_lt, hk_eq⟩ := hζ₀_prim.eq_pow_of_pow_eq_one hψ1_pow
  have hk_ne : k ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hk_eq
    have hψ_ne_one : ψ ≠ 1 := fun h1 ↦ by
      have hprim := hψ
      rw [h1] at hprim
      exact hprim one_ne_zero (by simp)
    exact (AddChar.zmod_char_ne_one_iff p ψ).mp hψ_ne_one hk_eq.symm
  have hk_zmod_ne : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk_ne) hk_lt
  have hψ_val : ∀ t : ZMod p, ψ t = ζ₀ ^ ((k : ZMod p) * t).val := by
    intro t
    have ht : t = t.val • (1 : ZMod p) := by simp [nsmul_eq_mul]
    rw [ht, AddChar.map_nsmul_eq_pow, ← hk_eq, ← pow_mul]
    have hpow_mod : ζ₀ ^ (k * t.val) = ζ₀ ^ ((k * t.val) % p) :=
      pow_eq_pow_mod (k * t.val) hζ₀_prim.pow_eq_one
    rw [hpow_mod]
    congr 1
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt, ← ht]
  have hnorm_rhs : ‖∑ t ∈ Finset.univ.erase 0, χ t * ψ (t * u) *
      (∑ j ∈ Finset.range r, (ψ t) ^ j)‖ ≤
      ∑ s ∈ Finset.univ.erase (0 : ZMod p), 2 / ‖ζ₀ ^ s.val - 1‖ := by
    calc _ ≤ ∑ t ∈ Finset.univ.erase 0, ‖χ t * ψ (t * u) *
            (∑ j ∈ Finset.range r, (ψ t) ^ j)‖ := norm_sum_le _ _
      _ = ∑ t ∈ Finset.univ.erase 0, ‖∑ j ∈ Finset.range r, (ψ t) ^ j‖ := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
        have hχt : ‖χ t‖ = 1 := by
          rcases hχ_quad t with h0 | h1 | hm1
          · rw [hχ_apply, Int.cast_eq_zero, quadraticChar_eq_zero_iff] at h0
            exact absurd h0 ht0
          · simp [h1]
          · simp [hm1]
        have hψtu : ‖ψ (t * u)‖ = 1 := by
          rw [hψ_val, norm_pow, norm_exp_two_pi_div, one_pow]
        rw [norm_mul, norm_mul, hχt, hψtu, one_mul, one_mul]
      _ ≤ ∑ t ∈ Finset.univ.erase 0, 2 / ‖ζ₀ ^ ((k : ZMod p) * t).val - 1‖ := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
        have hs0 : (k : ZMod p) * t ≠ 0 := mul_ne_zero hk_zmod_ne ht0
        have hs_pos : 0 < ((k : ZMod p) * t).val := ZMod.val_pos.mpr hs0
        have hs_lt : ((k : ZMod p) * t).val < p := ZMod.val_lt _
        have hne1 : ζ₀ ^ ((k : ZMod p) * t).val ≠ 1 :=
          hζ₀_prim.pow_ne_one_of_pos_of_lt hs_pos.ne' hs_lt
        rw [hψ_val, geom_sum_eq hne1, norm_div]
        gcongr
        have hpow_norm : ‖(ζ₀ ^ ((k : ZMod p) * t).val) ^ r‖ = 1 := by
          rw [norm_pow, norm_pow, norm_exp_two_pi_div, one_pow, one_pow]
        calc ‖(ζ₀ ^ ((k : ZMod p) * t).val) ^ r - 1‖
            ≤ ‖(ζ₀ ^ ((k : ZMod p) * t).val) ^ r‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [hpow_norm, norm_one]; norm_num
      _ = ∑ s ∈ Finset.univ.erase (0 : ZMod p), 2 / ‖ζ₀ ^ s.val - 1‖ := by
        refine Finset.sum_bij (fun t _ ↦ (k : ZMod p) * t) ?_ ?_ ?_ ?_
        · intro t ht
          rw [Finset.mem_erase] at ht ⊢
          exact ⟨mul_ne_zero hk_zmod_ne ht.1, Finset.mem_univ _⟩
        · intro t₁ _ t₂ _ h
          exact mul_left_cancel₀ hk_zmod_ne h
        · intro s hs
          refine ⟨(k : ZMod p)⁻¹ * s, ?_, ?_⟩
          · rw [Finset.mem_erase] at hs ⊢
            exact ⟨mul_ne_zero (inv_ne_zero hk_zmod_ne) hs.1, Finset.mem_univ _⟩
          · rw [← mul_assoc, mul_inv_cancel₀ hk_zmod_ne, one_mul]
        · intro _ _; rfl
  set M : ℕ := (p - 1) / 2
  have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
  have hp_eq : p = 2 * M + 1 := by omega
  have hpair : ∑ s ∈ Finset.univ.erase (0 : ZMod p), 2 / ‖ζ₀ ^ s.val - 1‖ =
      ∑ m ∈ Finset.Icc 1 M, 2 / Real.sin (Real.pi * m / p) := by
    have h1 : ∀ s ∈ Finset.univ.erase (0 : ZMod p),
        2 / ‖ζ₀ ^ s.val - 1‖ = 1 / Real.sin (Real.pi * s.val / p) := by
      intro s hs
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
      have hs_lt : s.val < p := ZMod.val_lt s
      have hexp : ζ₀ ^ s.val = Complex.exp (Complex.I * ((2 * Real.pi * s.val / p : ℝ) : ℂ)) := by
        dsimp [ζ₀]
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hexp, norm_exp_I_mul_sub_one (by positivity) (by
        rw [div_le_iff₀ hp_pos]
        have : (s.val : ℝ) ≤ p := Nat.cast_le.mpr hs_lt.le
        nlinarith [Real.pi_pos])]
      have hdiv : 2 * Real.pi * (s.val : ℝ) / p / 2 = Real.pi * s.val / p := by ring
      rw [hdiv]
      ring
    rw [Finset.sum_congr rfl h1]
    have hbij : ∑ s ∈ Finset.univ.erase (0 : ZMod p), 1 / Real.sin (Real.pi * s.val / p) =
        ∑ m ∈ Finset.Icc 1 (2 * M), 1 / Real.sin (Real.pi * m / p) := by
      refine Finset.sum_bij (fun s _ ↦ s.val) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_Icc]
        have hs0 := (Finset.mem_erase.mp hs).1
        have hlt := ZMod.val_lt s
        exact ⟨ZMod.val_pos.mpr hs0, by omega⟩
      · intro s₁ _ s₂ _ h
        exact ZMod.val_injective p h
      · intro m hm
        rw [Finset.mem_Icc] at hm
        refine ⟨(m : ZMod p), ?_, ?_⟩
        · rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      · intro _ _; rfl
    rw [hbij]
    have hsplit : Finset.Icc 1 (2 * M) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (2 * M) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (2 * M)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      rw [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hrefl : ∑ m ∈ Finset.Icc (M + 1) (2 * M), 1 / Real.sin (Real.pi * m / p) =
        ∑ m ∈ Finset.Icc 1 M, 1 / Real.sin (Real.pi * m / p) := by
      refine Finset.sum_bij (fun m _ ↦ p - m) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        refine ⟨p - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_Icc] at hm
        have hcast : ((p - m : ℕ) : ℝ) = (p : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
        rw [hcast]
        have harg : Real.pi * ((p : ℝ) - (m : ℝ)) / p = Real.pi - Real.pi * m / p := by
          field_simp
        rw [harg, Real.sin_pi_sub]
    rw [hrefl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hbound_sin : ∑ m ∈ Finset.Icc 1 M, 2 / Real.sin (Real.pi * m / p) ≤
      (2 * p / Real.pi) * (1 + Real.log M) + 2 * M * (1 - 2 / Real.pi) := by
    have hterm : ∀ m ∈ Finset.Icc 1 M,
        2 / Real.sin (Real.pi * m / p) ≤
          (2 * p / Real.pi) * (m : ℝ)⁻¹ + 2 * (1 - 2 / Real.pi) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hθ0 : 0 < Real.pi * m / p := by positivity
      have hθpi : Real.pi * m / p ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hp_pos two_pos]
        have : (2 * m : ℝ) ≤ p := by exact_mod_cast (show 2 * m ≤ p by omega)
        nlinarith [Real.pi_pos]
      have h1 := one_div_sin_le hθ0 hθpi
      have h2 : 2 / Real.sin (Real.pi * m / p) = 2 * (1 / Real.sin (Real.pi * m / p)) := by ring
      rw [h2]
      calc 2 * (1 / Real.sin (Real.pi * m / p))
          ≤ 2 * (1 / (Real.pi * m / p) + (1 - 2 / Real.pi)) := by linarith
        _ = (2 * p / Real.pi) * (m : ℝ)⁻¹ + 2 * (1 - 2 / Real.pi) := by
          field_simp
    calc ∑ m ∈ Finset.Icc 1 M, 2 / Real.sin (Real.pi * m / p)
        ≤ ∑ m ∈ Finset.Icc 1 M, ((2 * p / Real.pi) * (m : ℝ)⁻¹ + 2 * (1 - 2 / Real.pi)) :=
          Finset.sum_le_sum hterm
      _ = (2 * p / Real.pi) * (∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹) +
            ∑ _m ∈ Finset.Icc 1 M, 2 * (1 - 2 / Real.pi) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (2 * p / Real.pi) * (1 + Real.log M) + 2 * M * (1 - 2 / Real.pi) := by
          have hharm := harmonic_le_one_add_log M
          rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hharm
          simp only [Rat.cast_inv, Rat.cast_natCast] at hharm
          have hcard : (Finset.Icc 1 M).card = M := by simp
          simp only [Finset.sum_const, hcard, nsmul_eq_mul]
          have h2p : 0 ≤ 2 * p / Real.pi := by positivity
          nlinarith
  have hlogM : Real.log M ≤ Real.log p - Real.log 2 := by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hM_le : (M : ℝ) ≤ p / 2 := by
      rw [le_div_iff₀ two_pos]
      have : (M : ℝ) * 2 ≤ (p : ℝ) := by exact_mod_cast (show M * 2 ≤ p by omega)
      linarith
    calc Real.log M ≤ Real.log (p / 2) := Real.log_le_log hM_pos hM_le
      _ = Real.log p - Real.log 2 := Real.log_div hp_pos.ne' two_ne_zero
  have hfinal_bound :
      (2 * p / Real.pi) * (1 + Real.log M) + 2 * M * (1 - 2 / Real.pi) ≤ p * Real.log p := by
    have h2p : 0 ≤ 2 * p / Real.pi := by positivity
    have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hc_pos : 0 ≤ 1 - 2 / Real.pi := by rw [sub_nonneg, div_le_one hpi_pos]; linarith
    have h2M : 2 * (M : ℝ) ≤ p := by exact_mod_cast (show 2 * M ≤ p by omega)
    have hlog2 : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog5 : 1.6 < Real.log 5 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      have hexp1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h16 : (1.6 : ℝ) = 8 / 5 := by norm_num
      rw [h16]
      have hpow : Real.exp (8 / 5 : ℝ) ^ 5 = Real.exp 8 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hexp8 : Real.exp 8 < (5 : ℝ) ^ 5 := by
        have hexp_eq : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
        have hpow8 : Real.exp 1 ^ 8 ≤ (2.72 : ℝ) ^ 8 :=
          pow_le_pow_left₀ (Real.exp_nonneg 1) hexp1.le 8
        rw [hexp_eq]
        linarith [show (2.72 : ℝ) ^ 8 < (5 : ℝ) ^ 5 by norm_num]
      by_contra! hge
      have hpow5 : (5 : ℝ) ^ 5 ≤ Real.exp (8 / 5 : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hge 5
      linarith
    have hlogp : 1.6 < Real.log p :=
      hlog5.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hp5))
    have hterm1 : (2 * p / Real.pi) * (1 + Real.log M) ≤
        (p : ℝ) * ((2 / Real.pi) * (1 + Real.log p - Real.log 2)) := by
      have : (2 * p / Real.pi) * (1 + Real.log M) ≤
          (2 * p / Real.pi) * (1 + Real.log p - Real.log 2) := by nlinarith
      linarith [show (2 * (p : ℝ) / Real.pi) * (1 + Real.log p - Real.log 2) =
        (p : ℝ) * ((2 / Real.pi) * (1 + Real.log p - Real.log 2)) by ring]
    have hterm2 : 2 * (M : ℝ) * (1 - 2 / Real.pi) ≤ (p : ℝ) * (1 - 2 / Real.pi) := by nlinarith
    suffices hcoeff : (2 / Real.pi) * (1 + Real.log p - Real.log 2) + (1 - 2 / Real.pi) ≤
        Real.log p by
      nlinarith
    rw [← mul_le_mul_iff_of_pos_left hpi_pos]
    have hlhs : Real.pi * ((2 / Real.pi) * (1 + Real.log p - Real.log 2) + (1 - 2 / Real.pi)) =
        2 * (1 + Real.log p - Real.log 2) + (Real.pi - 2) := by
      field_simp
    rw [hlhs]
    nlinarith
  have hcombined : |∑ j ∈ Finset.range r, quadChar p (u + j)| * Real.sqrt p ≤ p * Real.log p := by
    calc |∑ j ∈ Finset.range r, quadChar p (u + j)| * Real.sqrt p
        = ‖(∑ j ∈ Finset.range r, χ (u + j)) * g‖ := hnorm_lhs.symm
      _ = ‖∑ t ∈ Finset.univ.erase 0, χ t * ψ (t * u) *
            (∑ j ∈ Finset.range r, (ψ t) ^ j)‖ := by rw [hsum_eq]
      _ ≤ ∑ s ∈ Finset.univ.erase (0 : ZMod p), 2 / ‖ζ₀ ^ s.val - 1‖ := hnorm_rhs
      _ = ∑ m ∈ Finset.Icc 1 M, 2 / Real.sin (Real.pi * m / p) := hpair
      _ ≤ (2 * p / Real.pi) * (1 + Real.log M) + 2 * M * (1 - 2 / Real.pi) := hbound_sin
      _ ≤ p * Real.log p := hfinal_bound
  have hcombined' : |∑ j ∈ Finset.range r, quadChar p (u + j)| * Real.sqrt p ≤
      (Real.sqrt p * Real.log p) * Real.sqrt p := by
    have hsq : Real.sqrt p * Real.log p * Real.sqrt p = p * Real.log p := by
      calc Real.sqrt p * Real.log p * Real.sqrt p
          = (Real.sqrt p * Real.sqrt p) * Real.log p := by ring
        _ = p * Real.log p := by rw [Real.mul_self_sqrt hp_pos.le]
    linarith
  exact le_of_mul_le_mul_right hcombined' hsqrt_pos

private lemma polya_vinogradov_p_eq_three {p : ℕ} [Fact p.Prime] (hp3 : p = 3)
    (u : ZMod p) (r : ℕ) (hr : r < p) :
    |∑ j ∈ Finset.range r, quadChar p (u + j)| ≤ Real.sqrt p * Real.log p := by
  subst hp3
  have habs_le_one : |∑ j ∈ Finset.range r, quadChar 3 (u + j)| ≤ 1 := by
    interval_cases r
    · simp
    · simp only [Finset.sum_range_one]
      exact abs_quadChar_le_one 3 _
    · have h0 : quadChar 3 0 = 0 := quadChar_zero 3
      have h1 : quadChar 3 1 = 1 := quadChar_one 3
      have h2 : quadChar 3 2 = -1 := by
        rw [quadChar_eq_neg_one_iff 3]
        rintro ⟨⟨v, hv⟩, hr2⟩
        interval_cases v <;> cases hr2
      have h21 : (2 : ZMod 3) + 1 = 0 := rfl
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
        zero_add, add_zero]
      rcases u with ⟨v, hv⟩
      interval_cases v
      · change |quadChar 3 0 + quadChar 3 1| ≤ 1
        rw [h0, h1]; norm_num
      · change |quadChar 3 1 + quadChar 3 2| ≤ 1
        rw [h1, h2]; norm_num
      · change |quadChar 3 2 + quadChar 3 (2 + 1)| ≤ 1
        rw [h21, h2, h0]; norm_num
  have hlog3 : 1 < Real.log (3 : ℕ) := by
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3, ← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hsqrt3 : 1 < Real.sqrt (3 : ℕ) := by
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3, Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : 1 ≤ Real.sqrt (3 : ℕ) * Real.log (3 : ℕ) := by
    nlinarith
  linarith

/-- **Pólya–Vinogradov inequality** (`Res:PolyaVinogradov`): For any odd prime `p > 2` and any
integers `a, b : ℤ`, `|∑ x ∈ Finset.Icc a b, quadCharInt p x| ≤ Real.sqrt p * Real.log p`. -/
theorem polya_vinogradov_bound {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a b : ℤ) :
    |∑ x ∈ Finset.Icc a b, quadCharInt p x| ≤ Real.sqrt p * Real.log p := by
  obtain ⟨u, r, hr, heq⟩ := sum_Icc_interval_reduction a b hp
  rw [heq]
  by_cases hp3 : p = 3
  · exact polya_vinogradov_p_eq_three hp3 u r hr
  · have hp4 : p ≠ 4 := by
      rintro rfl
      exact absurd (Fact.out : Nat.Prime 4) (by decide)
    exact polya_vinogradov_p_ge_five (by omega) u r hr

end PolyaVinogradov

section Csikvari

/-- **Sárközy–Sokolovskiĭ–Csikvári lower bound** (`Res:Csikvari`): For any odd prime `p > 2`,
there exists `b : ZMod p` such that
`(1 / (2 * Real.pi)) * Real.sqrt p ≤ |∑ x ∈ Finset.Icc (1 : ℤ) b.val, quadCharInt p x|`. -/
theorem csikvari_lower_bound {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    ∃ b : ZMod p, (1 / (2 * Real.pi)) * Real.sqrt p ≤
      |∑ x ∈ Finset.Icc (1 : ℤ) b.val, quadCharInt p x| := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  set χ : MulChar (ZMod p) ℂ :=
    MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom ℂ)
  have hχ_apply : ∀ a : ZMod p, χ a = (quadraticChar (ZMod p) a : ℂ) := fun _ ↦ rfl
  have hχ_quad : χ.IsQuadratic := by
    intro a
    rcases quadraticChar_isQuadratic (ZMod p) a with h0 | h1 | hm1
    · left; rw [hχ_apply, h0, Int.cast_zero]
    · right; left; rw [hχ_apply, h1, Int.cast_one]
    · right; right; rw [hχ_apply, hm1, Int.cast_neg, Int.cast_one]
  have hχ_ne_one : χ ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one' hrc
    intro h1
    have hval : χ a = (1 : MulChar (ZMod p) ℂ) a := by rw [h1]
    rw [hχ_apply, ha, Int.cast_neg, Int.cast_one, MulChar.one_apply a.isUnit] at hval
    norm_num at hval
  let ψ : AddChar (ZMod p) ℂ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)
  have hψ : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive (ZMod p)
  let g : ℂ := gaussSum χ ψ
  have hg_sq : g ^ 2 = χ (-1) * p := by
    simpa [g, ZMod.card] using gaussSum_sq hχ_ne_one hχ_quad hψ
  have hg_norm : ‖g‖ = Real.sqrt p := by
    have hsq : ‖g‖ ^ 2 = Real.sqrt p ^ 2 := by
      rw [← norm_pow, hg_sq, norm_mul, Real.sq_sqrt hp_pos.le]
      rcases hχ_quad (-1) with h0 | h1 | hm1
      · have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [h0, zero_mul] at hg_sq
        exact absurd (sq_eq_zero_iff.mp hg_sq) fun hg0 ↦
          gaussSum_ne_zero_of_nontrivial (by simpa [ZMod.card] using this) hχ_ne_one hψ hg0
      · simp [h1]
      · simp [hm1]
    nlinarith [norm_nonneg g, Real.sqrt_nonneg p]
  let S : Fin p → ℂ := fun b ↦ ∑ x ∈ Finset.range b.val, χ x
  let Shat : ZMod p → ℂ := fun t ↦ ∑ b : Fin p, S b * ψ (-t * (b.val : ZMod p))
  have hparseval : ∑ t : ZMod p, ‖Shat t‖ ^ 2 = (p : ℝ) * ∑ b : Fin p, ‖S b‖ ^ 2 := by
    have hcomplex : ∑ t : ZMod p, Shat t * star (Shat t) =
        (p : ℂ) * ∑ b : Fin p, S b * star (S b) := by
      simp only [Shat, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.sum_comm]
      have hinner : ∀ b₂ : Fin p,
          ∑ t : ZMod p, S b₂ * ψ (-t * (b₂.val : ZMod p)) *
            (star (ψ (-t * (b₁.val : ZMod p))) * star (S b₁)) =
          if b₁ = b₂ then (p : ℂ) * (S b₁ * star (S b₁)) else 0 := by
        intro b₂
        have hterm : ∀ t : ZMod p,
            S b₂ * ψ (-t * (b₂.val : ZMod p)) *
              (star (ψ (-t * (b₁.val : ZMod p))) * star (S b₁)) =
            (S b₂ * star (S b₁)) * ψ (t * ((b₁.val : ZMod p) - (b₂.val : ZMod p))) := by
          intro t
          have hstar : star (ψ (-t * (b₁.val : ZMod p))) = ψ (t * (b₁.val : ZMod p)) := by
            have hneg : -t * (b₁.val : ZMod p) = -(t * (b₁.val : ZMod p)) := by ring
            rw [hneg, ← starRingEnd_apply, AddChar.map_neg_eq_conj, starRingEnd_self_apply]
          rw [hstar]
          have hprod : ψ (-t * (b₂.val : ZMod p)) * ψ (t * (b₁.val : ZMod p)) =
              ψ (t * ((b₁.val : ZMod p) - (b₂.val : ZMod p))) := by
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
          linear_combination star (S b₁) * S b₂ * hprod
        simp_rw [hterm, ← Finset.mul_sum]
        rw [AddChar.sum_mulShift _ hψ]
        by_cases hb : b₁ = b₂
        · subst hb
          simp only [sub_self, ite_true, ZMod.card]
          ring
        · have hne : (b₁.val : ZMod p) - (b₂.val : ZMod p) ≠ 0 := by
            rw [sub_ne_zero]
            intro hcast
            have hv := congr_arg ZMod.val hcast
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt b₁.isLt,
              ZMod.val_natCast, Nat.mod_eq_of_lt b₂.isLt] at hv
            exact hb (Fin.ext hv)
          simp [hb, hne]
      rw [Finset.sum_congr rfl fun b₂ _ ↦ hinner b₂, Finset.sum_ite_eq]
      simp
    have hre := congr_arg Complex.re hcomplex
    have hre_lhs : (∑ t : ZMod p, Shat t * star (Shat t)).re = ∑ t : ZMod p, ‖Shat t‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hre_rhs : ((p : ℂ) * ∑ b : Fin p, S b * star (S b)).re =
        (p : ℝ) * ∑ b : Fin p, ‖S b‖ ^ 2 := by
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      congr 1
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    linarith
  have hshat_formula : ∀ t : ZMod p, t ≠ 0 →
      ‖Shat t‖ ^ 2 = (p : ℝ) / ‖ψ (-t) - 1‖ ^ 2 := by
    intro t ht
    set ζ : ℂ := ψ (-t)
    have hζ_ne_one : ζ ≠ 1 := by
      rw [Ne, AddChar.IsPrimitive.zmod_char_eq_one_iff p hψ (-t)]
      exact neg_ne_zero.mpr ht
    have hζ_pow_p : ζ ^ p = 1 := by
      dsimp [ζ]
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        AddChar.map_zero_eq_one]
    have hshat_eq : Shat t =
        -(ζ / (ζ - 1)) * gaussSum χ (AddChar.mulShift ψ (-t)) := by
      have hswap : Shat t =
          ∑ x ∈ Finset.range p, χ x * ∑ b ∈ Finset.Ico (x + 1) p, ζ ^ b := by
        dsimp [Shat, S]
        have h1 : ∀ b : Fin p, (∑ x ∈ Finset.range b.val, χ x) * ψ (-t * (b.val : ZMod p)) =
            ∑ x ∈ Finset.range b.val, χ x * ζ ^ b.val := by
          intro b
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          congr 1
          have harg : -t * (b.val : ZMod p) = b.val • (-t) := by simp [nsmul_eq_mul, mul_comm]
          rw [harg, AddChar.map_nsmul_eq_pow]
        simp_rw [h1]
        rw [Fin.sum_univ_eq_sum_range (fun b ↦ ∑ x ∈ Finset.range b, χ (x : ZMod p) * ζ ^ b) p]
        calc ∑ b ∈ Finset.range p, ∑ x ∈ Finset.range b, χ x * ζ ^ b
            = ∑ x ∈ Finset.range p, ∑ b ∈ Finset.Ico (x + 1) p, χ x * ζ ^ b := by
              rw [Finset.sum_sigma', Finset.sum_sigma']
              refine Finset.sum_bij (fun (ab : Σ _ : ℕ, ℕ) _ ↦ (⟨ab.2, ab.1⟩ : Σ _ : ℕ, ℕ))
                ?_ ?_ ?_ ?_
              · intro ab hab
                simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hab ⊢
                exact ⟨Nat.lt_trans hab.2 hab.1, ⟨Nat.succ_le_of_lt hab.2, hab.1⟩⟩
              · intro ab₁ _ ab₂ _ h
                cases ab₁; cases ab₂; simp only [Sigma.mk.inj_iff] at h
                obtain ⟨rfl, h2⟩ := h; obtain rfl := eq_of_heq h2; rfl
              · intro ba hba
                simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hba ⊢
                exact ⟨⟨ba.2, ba.1⟩, ⟨hba.2.2, hba.2.1⟩, rfl⟩
              · intro _ _; rfl
          _ = ∑ x ∈ Finset.range p, χ x * ∑ b ∈ Finset.Ico (x + 1) p, ζ ^ b := by
              refine Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hswap]
      have hgeom : ∀ x ∈ Finset.range p,
          ∑ b ∈ Finset.Ico (x + 1) p, ζ ^ b = (1 - ζ * ζ ^ x) / (ζ - 1) := by
        intro x hx
        rw [Finset.mem_range] at hx
        rw [geom_sum_Ico hζ_ne_one (by omega), hζ_pow_p, pow_succ']
      rw [Finset.sum_congr rfl fun x hx ↦ by rw [hgeom x hx]]
      have hsplit : ∑ x ∈ Finset.range p, χ x * ((1 - ζ * ζ ^ x) / (ζ - 1)) =
          (1 / (ζ - 1)) * (∑ x ∈ Finset.range p, χ x) -
            (ζ / (ζ - 1)) * (∑ x ∈ Finset.range p, χ x * ζ ^ x) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsplit]
      have hsum_zero : ∑ x ∈ Finset.range p, χ x = 0 := by
        have hbij : ∑ x ∈ Finset.range p, χ x = ∑ y : ZMod p, χ y := by
          refine Finset.sum_bij (fun (x : ℕ) _ ↦ (x : ZMod p)) ?_ ?_ ?_ ?_
          · intro x _; exact Finset.mem_univ _
          · intro x₁ hx₁ x₂ hx₂ h
            rw [Finset.mem_range] at hx₁ hx₂
            have hv := congr_arg ZMod.val h
            rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hx₁,
              ZMod.val_natCast, Nat.mod_eq_of_lt hx₂] at hv
          · intro y _
            exact ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ZMod.natCast_zmod_val y⟩
          · intro _ _; rfl
        rw [hbij]
        exact MulChar.sum_eq_zero_of_ne_one hχ_ne_one
      have hgs : ∑ x ∈ Finset.range p, χ x * ζ ^ x =
          gaussSum χ (AddChar.mulShift ψ (-t)) := by
        dsimp [gaussSum]
        refine Finset.sum_bij (fun (x : ℕ) _ ↦ (x : ZMod p)) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ h
          rw [Finset.mem_range] at hx₁ hx₂
          have hv := congr_arg ZMod.val h
          rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hx₁,
            ZMod.val_natCast, Nat.mod_eq_of_lt hx₂] at hv
        · intro y _
          exact ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ZMod.natCast_zmod_val y⟩
        · intro x _
          have harg : (-t) * (x : ZMod p) = x • (-t) := by simp [nsmul_eq_mul, mul_comm]
          rw [harg, AddChar.map_nsmul_eq_pow]
      rw [hsum_zero, mul_zero, zero_sub, hgs, neg_mul]
    rw [hshat_eq, norm_mul, norm_neg, norm_div]
    have hζ_norm : ‖ζ‖ = 1 := by
      have h1 : ‖ζ‖ ^ p = 1 := by rw [← norm_pow, hζ_pow_p, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by omega)).mp h1
    have hgs_norm : ‖gaussSum χ (AddChar.mulShift ψ (-t))‖ = Real.sqrt p := by
      let ut : (ZMod p)ˣ := Units.mk0 (-t) (neg_ne_zero.mpr ht)
      have hms := gaussSum_mulShift χ ψ ut
      have hχt : ‖χ (-t)‖ = 1 := by
        rcases hχ_quad (-t) with h0 | h1 | hm1
        · rw [hχ_apply, Int.cast_eq_zero, quadraticChar_eq_zero_iff] at h0
          exact absurd h0 (neg_ne_zero.mpr ht)
        · simp [h1]
        · simp [hm1]
      have hprod : ‖χ (-t)‖ * ‖gaussSum χ (AddChar.mulShift ψ (-t))‖ = Real.sqrt p := by
        rw [← norm_mul, ← hg_norm]
        exact congr_arg norm hms
      rwa [hχt, one_mul] at hprod
    rw [hζ_norm, hgs_norm, mul_pow, div_pow, one_pow, Real.sq_sqrt hp_pos.le]
    ring
  set ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ₀_prim : IsPrimitiveRoot ζ₀ p := Complex.isPrimitiveRoot_exp p (by omega)
  have hψ1_pow : ψ 1 ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨k, hk_lt, hk_eq⟩ := hζ₀_prim.eq_pow_of_pow_eq_one hψ1_pow
  have hk_ne : k ≠ 0 := by
    rintro rfl; rw [pow_zero] at hk_eq
    have hψ_ne_one : ψ ≠ 1 := fun h1 ↦ by
      have hprim := hψ
      rw [h1] at hprim
      exact hprim one_ne_zero (by simp)
    exact (AddChar.zmod_char_ne_one_iff p ψ).mp hψ_ne_one hk_eq.symm
  have hk_zmod_ne : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk_ne) hk_lt
  have hψ_pow : ∀ a : ZMod p, ψ a = ζ₀ ^ ((k : ZMod p) * a).val := by
    intro a
    have ht : a = a.val • (1 : ZMod p) := by simp [nsmul_eq_mul]
    rw [ht, AddChar.map_nsmul_eq_pow, ← hk_eq, ← pow_mul,
      pow_eq_pow_mod (k * a.val) hζ₀_prim.pow_eq_one]
    congr 1
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt, ← ht]
  let t₁ : ZMod p := -(k : ZMod p)⁻¹
  let t₂ : ZMod p := (k : ZMod p)⁻¹
  have ht₁_ne : t₁ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hk_zmod_ne)
  have ht₂_ne : t₂ ≠ 0 := inv_ne_zero hk_zmod_ne
  have ht₁_ne_t₂ : t₁ ≠ t₂ := by
    intro h
    have h2 : (2 : ZMod p) * (k : ZMod p)⁻¹ = 0 := by
      have : t₂ - t₁ = 0 := sub_eq_zero.mpr h.symm
      dsimp [t₁, t₂] at this
      linear_combination this
    rcases mul_eq_zero.mp h2 with h20 | hk0
    · have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
      have := Nat.le_of_dvd two_pos hdvd
      omega
    · exact inv_ne_zero hk_zmod_ne hk0
  have h1val : (1 : ZMod p).val = 1 := nu_one p (by omega)
  have hψ_t₁ : ψ (-t₁) = Complex.exp (Complex.I * ((2 * Real.pi / p : ℝ) : ℂ)) := by
    rw [hψ_pow]
    have harg : (k : ZMod p) * (-t₁) = 1 := by
      dsimp [t₁]; rw [neg_neg, mul_inv_cancel₀ hk_zmod_ne]
    rw [harg, h1val, pow_one]
    dsimp [ζ₀]; congr 1; push_cast; ring
  have hψ_t₂ : ψ (-t₂) = Complex.exp (Complex.I * ((2 * Real.pi * (p - 1 : ℕ) / p : ℝ) : ℂ)) := by
    rw [hψ_pow]
    have harg : (k : ZMod p) * (-t₂) = -1 := by
      dsimp [t₂]; rw [mul_neg, mul_inv_cancel₀ hk_zmod_ne]
    have hval_neg1 : (-1 : ZMod p).val = p - 1 := by
      rw [ZMod.neg_val', h1val, Nat.mod_eq_of_lt (by omega)]
    rw [harg, hval_neg1]
    dsimp [ζ₀]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hp3_real : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hnorm_t₁ : ‖ψ (-t₁) - 1‖ ≤ 2 * (Real.pi / p) := by
    rw [hψ_t₁, norm_exp_I_mul_sub_one (by positivity) (by
      rw [div_le_iff₀ hp_pos]; nlinarith [Real.pi_pos])]
    have hdiv : 2 * Real.pi / (p : ℝ) / 2 = Real.pi / p := by ring
    rw [hdiv]
    have hsin : Real.sin (Real.pi / p) ≤ Real.pi / p :=
      (Real.sin_lt (by positivity)).le
    linarith
  have hnorm_t₂ : ‖ψ (-t₂) - 1‖ ≤ 2 * (Real.pi / p) := by
    rw [hψ_t₂, norm_exp_I_mul_sub_one (by positivity) (by
      rw [div_le_iff₀ hp_pos]
      have hp1_le : p - 1 ≤ p := Nat.sub_le p 1
      have : ((p - 1 : ℕ) : ℝ) ≤ p := Nat.cast_le.mpr hp1_le
      nlinarith [Real.pi_pos])]
    have hp1 : 1 ≤ p := by omega
    rw [Nat.cast_sub hp1, Nat.cast_one]
    have harg : 2 * Real.pi * ((p : ℝ) - 1) / p / 2 = Real.pi - Real.pi / p := by field_simp
    rw [harg, Real.sin_pi_sub]
    have hsin : Real.sin (Real.pi / p) ≤ Real.pi / p :=
      (Real.sin_lt (by positivity)).le
    linarith
  have hshat_t₁_ge : (p : ℝ) ^ 3 / (4 * Real.pi ^ 2) ≤ ‖Shat t₁‖ ^ 2 := by
    rw [hshat_formula t₁ ht₁_ne]
    have hψt1_ne : ψ (-t₁) ≠ 1 := by
      rw [Ne, AddChar.IsPrimitive.zmod_char_eq_one_iff p hψ]
      exact neg_ne_zero.mpr ht₁_ne
    have hpos1 : 0 < ‖ψ (-t₁) - 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hψt1_ne))
    have hsq : ‖ψ (-t₁) - 1‖ ^ 2 ≤ (2 * (Real.pi / p)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_t₁ 2
    calc (p : ℝ) ^ 3 / (4 * Real.pi ^ 2)
        = (p : ℝ) / (2 * (Real.pi / p)) ^ 2 := by field_simp; ring
      _ ≤ (p : ℝ) / ‖ψ (-t₁) - 1‖ ^ 2 := div_le_div_of_nonneg_left hp_pos.le hpos1 hsq
  have hshat_t₂_ge : (p : ℝ) ^ 3 / (4 * Real.pi ^ 2) ≤ ‖Shat t₂‖ ^ 2 := by
    rw [hshat_formula t₂ ht₂_ne]
    have hψt2_ne : ψ (-t₂) ≠ 1 := by
      rw [Ne, AddChar.IsPrimitive.zmod_char_eq_one_iff p hψ]
      exact neg_ne_zero.mpr ht₂_ne
    have hpos2 : 0 < ‖ψ (-t₂) - 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hψt2_ne))
    have hsq : ‖ψ (-t₂) - 1‖ ^ 2 ≤ (2 * (Real.pi / p)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_t₂ 2
    calc (p : ℝ) ^ 3 / (4 * Real.pi ^ 2)
        = (p : ℝ) / (2 * (Real.pi / p)) ^ 2 := by field_simp; ring
      _ ≤ (p : ℝ) / ‖ψ (-t₂) - 1‖ ^ 2 := div_le_div_of_nonneg_left hp_pos.le hpos2 hsq
  have hsum_shat_ge : (p : ℝ) ^ 3 / (2 * Real.pi ^ 2) ≤ ∑ t : ZMod p, ‖Shat t‖ ^ 2 := by
    have hpair_le : ‖Shat t₁‖ ^ 2 + ‖Shat t₂‖ ^ 2 ≤ ∑ t : ZMod p, ‖Shat t‖ ^ 2 := by
      have hsub : ({t₁, t₂} : Finset (ZMod p)) ⊆ Finset.univ := Finset.subset_univ _
      calc ‖Shat t₁‖ ^ 2 + ‖Shat t₂‖ ^ 2
          = ∑ t ∈ ({t₁, t₂} : Finset (ZMod p)), ‖Shat t‖ ^ 2 := by
              rw [Finset.sum_pair ht₁_ne_t₂]
        _ ≤ ∑ t : ZMod p, ‖Shat t‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have htwice : (p : ℝ) ^ 3 / (2 * Real.pi ^ 2) =
        (p : ℝ) ^ 3 / (4 * Real.pi ^ 2) + (p : ℝ) ^ 3 / (4 * Real.pi ^ 2) := by ring
    linarith [htwice, hpair_le, hshat_t₁_ge, hshat_t₂_ge]
  have hsum_S_ge : (p : ℝ) ^ 2 / (2 * Real.pi ^ 2) ≤ ∑ b : Fin p, ‖S b‖ ^ 2 := by
    rw [hparseval] at hsum_shat_ge
    have h1 : (p : ℝ) * ((p : ℝ) ^ 2 / (2 * Real.pi ^ 2)) = (p : ℝ) ^ 3 / (2 * Real.pi ^ 2) := by
      ring
    rw [← h1] at hsum_shat_ge
    exact le_of_mul_le_mul_left hsum_shat_ge hp_pos
  have hexists_b : ∃ b : Fin p, (p : ℝ) / (4 * Real.pi ^ 2) ≤ ‖S b‖ ^ 2 := by
    by_contra! hall
    have hlt : ∑ b : Fin p, ‖S b‖ ^ 2 < ∑ _b : Fin p, (p : ℝ) / (4 * Real.pi ^ 2) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ ↦ hall b
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have h1 : (p : ℝ) * ((p : ℝ) / (4 * Real.pi ^ 2)) = (p : ℝ) ^ 2 / (4 * Real.pi ^ 2) := by ring
    rw [h1] at hlt
    have hpos_num : 0 < (p : ℝ) ^ 2 := sq_pos_of_pos hp_pos
    have hpos_den : 0 < 4 * Real.pi ^ 2 := by positivity
    have hhalf : (p : ℝ) ^ 2 / (4 * Real.pi ^ 2) < (p : ℝ) ^ 2 / (2 * Real.pi ^ 2) := by
      rw [div_lt_div_iff₀ hpos_den (by positivity)]
      nlinarith
    linarith
  obtain ⟨b, hb⟩ := hexists_b
  have hb_ne_zero : b ≠ 0 := by
    rintro rfl
    have hS0 : S 0 = 0 := by simp [S]
    rw [hS0, norm_zero, zero_pow two_ne_zero] at hb
    have : 0 < (p : ℝ) / (4 * Real.pi ^ 2) := by positivity
    linarith
  have hb_pos : 1 ≤ b.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hb_ne_zero)
  let b₀ : ZMod p := ((b.val - 1 : ℕ) : ZMod p)
  have hb₀_val : b₀.val = b.val - 1 := by
    dsimp [b₀]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hSb_eq : ‖S b‖ = |∑ x ∈ Finset.Icc (1 : ℤ) b₀.val, quadCharInt p x| := by
    have hS_cast : S b = ((∑ x ∈ Finset.Icc (1 : ℤ) b₀.val, quadCharInt p x : ℝ) : ℂ) := by
      dsimp [S]
      rw [hb₀_val]
      have hrange : Finset.range b.val = insert 0 (Finset.Ico 1 b.val) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hχ0 : χ (0 : ℕ) = 0 := by simp [MulChar.map_zero]
      rw [hrange, Finset.sum_insert (by simp), hχ0, zero_add]
      have hIcc : ∑ x ∈ Finset.Icc (1 : ℤ) (b.val - 1 : ℕ), quadCharInt p x =
          ∑ k ∈ Finset.Ico 1 b.val, quadChar p k := by
        symm
        refine Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ)) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_Ico] at hk
          rw [Finset.mem_Icc]
          omega
        · intro k₁ _ k₂ _ h
          exact Int.ofNat.inj h
        · intro x hx
          rw [Finset.mem_Icc] at hx
          refine ⟨x.toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _
          simp [quadCharInt]
      rw [hIcc]
      simp [hχ_apply, quadChar_def]
    rw [hS_cast, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨b₀, ?_⟩
  rw [← hSb_eq]
  have hsq_lhs : ((1 / (2 * Real.pi)) * Real.sqrt p) ^ 2 = (p : ℝ) / (4 * Real.pi ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hp_pos.le]
    ring
  rw [← hsq_lhs] at hb
  nlinarith [norm_nonneg (S b), show 0 ≤ (1 / (2 * Real.pi)) * Real.sqrt p by positivity]

end Csikvari

end Papers.arxiv_2411_19202
