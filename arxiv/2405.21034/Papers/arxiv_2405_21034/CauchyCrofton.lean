module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_21034.PolygonGeodesics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.Path.Variation

/-!
# Cauchy Support-Function Integral and Radial Variation Bound

This module establishes the planar Cauchy perimeter inequality for compact convex sets inside a
closed disk `closedBall s r`: any compact convex set `K ⊆ closedBall s r` admits a continuous
closed boundary tour in `K` covering `frontier K` of length at most `2 * π * r` when anchored on
`frontier K`, and at most `2 * r + 2 * π * r` when anchored at an arbitrary point `p ∈ K`.

## Main results
* `integral_abs_dirProj`: planar Cauchy projection integral `4 ‖v‖`.
* `cauchy_radial_ptwise_sum_le`: pointwise `4 r` directional variation bound along a convex radial
  curve.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped ENNReal Real unitInterval

public section
/-! ### Part 1: Cauchy Support-Function Perimeter Bound for Compact Convex Planar Sets -/

private lemma integral_abs_cos_two_pi (α : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * π), |Real.cos (φ - α)| = 4 := by
  have h2pi : 0 < 2 * π := by positivity
  let k : ℤ := Int.floor (α / (2 * π))
  let β : ℝ := α - (k : ℝ) * (2 * π)
  have hcongr_shift : EqOn (fun φ ↦ |Real.cos (φ - α)|) (fun φ ↦ |Real.cos (φ - β)|)
      (uIcc 0 (2 * π)) := fun φ _ ↦ by
    dsimp only
    have hper : Function.Periodic Real.cos (2 * π) := Real.cos_add_two_pi
    have h1 : φ - α = (φ - β) + ((-k : ℤ) : ℝ) * (2 * π) := by
      dsimp only [β]; push_cast; ring
    rw [h1, hper.int_mul (-k) (φ - β)]
  rw [intervalIntegral.integral_congr hcongr_shift]
  have hcont : Continuous (fun φ : ℝ ↦ |Real.cos φ|) := Real.continuous_cos.abs
  have hcont_β : Continuous (fun φ : ℝ ↦ |Real.cos (φ - β)|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont_β.intervalIntegrable 0 β)
    (hcont_β.intervalIntegrable β (2 * π))]
  have hpart1 :
      ∫ φ in (0 : ℝ)..β, |Real.cos (φ - β)| = ∫ ψ in (2 * π - β)..(2 * π), |Real.cos ψ| := by
    have heq : EqOn (fun φ ↦ |Real.cos (φ - β)|)
        (fun φ ↦ |Real.cos (φ + (2 * π - β))|) (uIcc 0 β) := fun φ _ ↦ by
      dsimp only
      rw [show φ + (2 * π - β) = (φ - β) + 2 * π by ring, Real.cos_add_two_pi]
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_comp_add_right (fun ψ ↦ |Real.cos ψ|) (2 * π - β)]
    congr 1 <;> ring
  have hpart2 :
      ∫ φ in β..(2 * π), |Real.cos (φ - β)| = ∫ ψ in (0 : ℝ)..(2 * π - β), |Real.cos ψ| := by
    rw [intervalIntegral.integral_comp_sub_right (fun ψ ↦ |Real.cos ψ|) β, sub_self]
  rw [hpart1, hpart2, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (2 * π - β))
      (hcont.intervalIntegrable (2 * π - β) (2 * π)),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (π / 2))
      ((hcont.intervalIntegrable (π / 2) (3 * π / 2)).trans
        (hcont.intervalIntegrable (3 * π / 2) (2 * π))),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (π / 2)
      (3 * π / 2))
      (hcont.intervalIntegrable (3 * π / 2) (2 * π))]
  have hI1 : ∫ φ in (0 : ℝ)..(π / 2), |Real.cos φ| = 1 := by
    rw [intervalIntegral.integral_congr (g := Real.cos) fun φ hφ ↦ by
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩),
      integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have hI2 : ∫ φ in (π / 2)..(3 * π / 2), |Real.cos φ| = 2 := by
    rw [intervalIntegral.integral_congr (g := fun φ ↦ -Real.cos φ) fun φ hφ ↦ by
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
      refine abs_of_nonpos ?_
      rw [show Real.cos φ = -Real.cos (φ - π) by rw [Real.cos_sub_pi]; ring]
      linarith [Real.cos_nonneg_of_mem_Icc (x := φ - π) ⟨by linarith [hφ.1], by linarith [hφ.2]⟩],
      intervalIntegral.integral_neg, integral_cos,
      show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    ring
  have hI3 : ∫ φ in (3 * π / 2)..(2 * π), |Real.cos φ| = 1 := by
    rw [intervalIntegral.integral_congr (g := Real.cos) fun φ hφ ↦ by
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
      refine abs_of_nonneg ?_
      rw [show φ = (φ - 2 * π) + 2 * π by ring, Real.cos_add_two_pi]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2, Real.pi_pos]⟩,
      integral_cos, Real.sin_two_pi, show 3 * π / 2 = π / 2 + π by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
    ring
  rw [hI1, hI2, hI3]; norm_num

/-- Directional projection of `z : ℂ` onto the unit direction `(cos φ, sin φ)`. -/
noncomputable def dirProj (φ : ℝ) (z : ℂ) : ℝ :=
  z.re * Real.cos φ + z.im * Real.sin φ

/-- `dirProj · z` is continuous in the angle `φ`. -/
@[fun_prop]
theorem continuous_dirProj (z : ℂ) : Continuous fun φ ↦ dirProj φ z := by
  unfold dirProj; fun_prop

private lemma dirProj_add (φ : ℝ) (x y : ℂ) : dirProj φ (x + y) = dirProj φ x + dirProj φ y := by
  simp only [dirProj, Complex.add_re, Complex.add_im]; ring

private lemma dirProj_sub (φ : ℝ) (x y : ℂ) : dirProj φ (x - y) = dirProj φ x - dirProj φ y := by
  simp only [dirProj, Complex.sub_re, Complex.sub_im]; ring

private lemma dirProj_smul (φ t : ℝ) (z : ℂ) : dirProj φ (t • z) = t * dirProj φ z := by
  simp only [dirProj, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring

private lemma abs_dirProj_le_norm (φ : ℝ) (z : ℂ) : |dirProj φ z| ≤ ‖z‖ := by
  by_cases hz : z = 0
  · subst hz; simp [dirProj]
  · have hre : z.re = ‖z‖ * Real.cos z.arg := by
      have := Complex.cos_arg hz; field_simp [norm_ne_zero_iff.mpr hz] at this ⊢; linarith
    have him : z.im = ‖z‖ * Real.sin z.arg := by
      have := Complex.sin_arg z; field_simp [norm_ne_zero_iff.mpr hz] at this ⊢; linarith
    have heq : dirProj φ z = ‖z‖ * Real.cos (φ - z.arg) := by
      dsimp only [dirProj]; rw [hre, him, Real.cos_sub]; ring
    rw [heq, abs_mul, abs_of_nonneg (norm_nonneg z)]
    calc ‖z‖ * |Real.cos (φ - z.arg)| ≤ ‖z‖ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (norm_nonneg z)
      _ = ‖z‖ := mul_one _

/-- Planar Cauchy projection integral: `∫_0^{2π} |dirProj φ v| dφ = 4 ‖v‖`. -/
theorem integral_abs_dirProj (v : ℂ) :
    ∫ φ in (0 : ℝ)..(2 * π), |dirProj φ v| = 4 * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp [dirProj]
  · have hre : v.re = ‖v‖ * Real.cos v.arg := by
      have := Complex.cos_arg hv; field_simp [norm_ne_zero_iff.mpr hv] at this ⊢; linarith
    have him : v.im = ‖v‖ * Real.sin v.arg := by
      have := Complex.sin_arg v; field_simp [norm_ne_zero_iff.mpr hv] at this ⊢; linarith
    have heq : ∀ φ : ℝ, |dirProj φ v| = ‖v‖ * |Real.cos (φ - v.arg)| := fun φ ↦ by
      have h1 : dirProj φ v = ‖v‖ * Real.cos (φ - v.arg) := by
        dsimp only [dirProj]; rw [hre, him, Real.cos_sub]; ring
      rw [h1, abs_mul, abs_of_nonneg (norm_nonneg v)]
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul, integral_abs_cos_two_pi, mul_comm]

private lemma sum_abs_diff_quasiconcave {m : ℕ} (a : Fin (m + 1) → ℝ)
    (hqc : ∀ i j k : Fin (m + 1), i ≤ j → j ≤ k → min (a i) (a k) ≤ a j) :
    ∃ M : ℝ, (∀ i, a i ≤ M) ∧ (∃ i, a i = M) ∧
      (∑ i : Fin m, |a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩|) =
        (M - a ⟨0, Nat.zero_lt_succ m⟩) + (M - a ⟨m, Nat.lt_succ_self m⟩) := by
  obtain ⟨im, -, him⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1))) a
    Finset.univ_nonempty
  refine ⟨a im, fun i ↦ him i (Finset.mem_univ i), ⟨im, rfl⟩, ?_⟩
  have hup : ∀ i : Fin m, i.val < im.val →
      a ⟨i.val, by omega⟩ ≤ a ⟨i.val + 1, by omega⟩ := by
    intro i hi
    have h1 := hqc ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ im
      (show i.val ≤ i.val + 1 by omega) (show i.val + 1 ≤ im.val by omega)
    have hle : a ⟨i.val, by omega⟩ ≤ a im := him _ (Finset.mem_univ _)
    rwa [min_eq_left hle] at h1
  have hdn : ∀ i : Fin m, im.val ≤ i.val →
      a ⟨i.val + 1, by omega⟩ ≤ a ⟨i.val, by omega⟩ := by
    intro i hi
    have h1 := hqc im ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
      (show im.val ≤ i.val from hi) (show i.val ≤ i.val + 1 by omega)
    have hle : a ⟨i.val + 1, by omega⟩ ≤ a im := him _ (Finset.mem_univ _)
    rwa [min_eq_right hle] at h1
  let f : ℕ → ℝ := fun i ↦ if h : i < m then |a ⟨i + 1, by omega⟩ - a ⟨i, by omega⟩| else 0
  have htel_up : ∀ d : ℕ, (hd : d ≤ im.val) →
      (∑ i ∈ Finset.range d, f i) =
        a ⟨d, by have := im.isLt; omega⟩ - a ⟨0, Nat.zero_lt_succ m⟩ := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hdm : d < m := by have := im.isLt; omega
      have hup_d := hup ⟨d, hdm⟩ (show d < im.val by omega)
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [f, hdm, ↓reduceDIte]
      rw [abs_of_nonneg (sub_nonneg.mpr hup_d)]
      ring
  have htel_dn : ∀ d : ℕ, (hd : im.val + d ≤ m) →
      (∑ i ∈ Finset.Ico im.val (im.val + d), f i) = a im - a ⟨im.val + d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      have heq : (⟨im.val + 0, by have := im.isLt; omega⟩ : Fin (m + 1)) = im := Fin.ext (by simp)
      rw [heq]; simp
    | succ d ih =>
      intro hd
      have hico : Finset.Ico im.val (im.val + (d + 1)) =
          insert (im.val + d) (Finset.Ico im.val (im.val + d)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hdm : im.val + d < m := by omega
      have hdn_d := hdn ⟨im.val + d, hdm⟩ (show im.val ≤ im.val + d by omega)
      rw [hico, Finset.sum_insert (by simp), ih (by omega)]
      simp only [f, hdm, ↓reduceDIte]
      rw [abs_of_nonpos (sub_nonpos.mpr hdn_d)]
      have hfin : (⟨im.val + d + 1, by omega⟩ : Fin (m + 1)) = ⟨im.val + (d + 1), by omega⟩ :=
        Fin.ext (Nat.add_assoc im.val d 1)
      rw [hfin]; ring
  have hpart : (Finset.range m) = Finset.range im.val ∪ Finset.Ico im.val m := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; have := im.isLt; omega
  have hdisj : Disjoint (Finset.range im.val) (Finset.Ico im.val m) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp at h1 h2; omega
  have hsum : (∑ i : Fin m, |a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩|) =
      ∑ i ∈ Finset.range m, f i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [f, i.isLt, ↓reduceDIte]
  rw [hsum, hpart, Finset.sum_union hdisj, htel_up im.val le_rfl]
  have hm_eq : im.val + (m - im.val) = m := by have := im.isLt; omega
  have h2 : ∑ i ∈ Finset.Ico im.val m, f i = a im - a ⟨m, Nat.lt_succ_self m⟩ := by
    have h := htel_dn (m - im.val) (by omega)
    have hfin : (⟨im.val + (m - im.val), by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
      Fin.ext hm_eq
    have hIco : Finset.Ico im.val (im.val + (m - im.val)) = Finset.Ico im.val m := by rw [hm_eq]
    rw [hfin, hIco] at h; exact h
  rw [h2]

private lemma sum_abs_diff_quasiconvex {m : ℕ} (a : Fin (m + 1) → ℝ)
    (hqv : ∀ i j k : Fin (m + 1), i ≤ j → j ≤ k → a j ≤ max (a i) (a k)) :
    ∃ L : ℝ, (∀ i, L ≤ a i) ∧ (∃ i, a i = L) ∧
      (∑ i : Fin m, |a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩|) =
        (a ⟨0, Nat.zero_lt_succ m⟩ - L) + (a ⟨m, Nat.lt_succ_self m⟩ - L) := by
  have hqc : ∀ i j k : Fin (m + 1), i ≤ j → j ≤ k → min (-a i) (-a k) ≤ -a j := by
    intro i j k hij hjk
    have := hqv i j k hij hjk
    rw [le_max_iff] at this
    rcases this with h | h <;>
      exact le_trans (by first | exact min_le_left _ _ | exact min_le_right _ _)
      (neg_le_neg h)
  obtain ⟨M, hM, ⟨im, him⟩, hsum⟩ := sum_abs_diff_quasiconcave (fun i ↦ -a i) hqc
  refine ⟨-M, fun i ↦ by linarith [hM i], ⟨im, by linarith⟩, ?_⟩
  have hcongr : (∑ i : Fin m, |a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩|) =
      ∑ i : Fin m, |(-a ⟨i.val + 1, by omega⟩) - (-a ⟨i.val, by omega⟩)| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (-a ⟨i.val + 1, by omega⟩) - (-a ⟨i.val, by omega⟩) =
      -(a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) by ring, abs_neg]
  rw [hcongr, hsum]; ring

/-- Unit complex vector `(cos θ, sin θ)` at polar angle `θ`. -/
noncomputable def unitVec (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

/-- Real part of `unitVec θ`. -/
theorem unitVec_re (θ : ℝ) : (unitVec θ).re = Real.cos θ := by rfl

/-- Imaginary part of `unitVec θ`. -/
theorem unitVec_im (θ : ℝ) : (unitVec θ).im = Real.sin θ := by rfl

/-- `unitVec θ` has Euclidean norm `1`. -/
theorem norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [unitVec, Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma dirProj_unitVec (φ θ : ℝ) : dirProj φ (unitVec θ) = Real.cos (θ - φ) := by
  simp only [dirProj, unitVec, Real.cos_sub]

/-- `unitVec` is `2π`-periodic. -/
theorem unitVec_periodic : Function.Periodic unitVec (2 * π) := fun θ ↦ by
  apply Complex.ext <;> simp [unitVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `unitVec` is continuous. -/
theorem continuous_unitVec : Continuous unitVec := by
  have heq : unitVec = fun θ ↦ (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    funext θ; apply Complex.ext <;>
      simp only [unitVec, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
  rw [heq]; fun_prop

private lemma finset_union_orderEmb_sum_eq {fφ : ℝ → ℝ} {a₂ : ℝ} {P₁ P₂ : Finset ℝ}
    (ha₂_P₁ : a₂ ∈ P₁) (ha₂_P₂ : a₂ ∈ P₂)
    (hP₁_sub : ∀ x ∈ P₁, x ≤ a₂) (hP₂_sub : ∀ x ∈ P₂, a₂ ≤ x)
    (hP₁_card : 2 ≤ P₁.card) (hP₂_card : 2 ≤ P₂.card) :
    let e₁ : Fin P₁.card ↪o ℝ := P₁.orderEmbOfFin rfl
    let e₂ : Fin P₂.card ↪o ℝ := P₂.orderEmbOfFin rfl
    let Q : Finset ℝ := P₁ ∪ P₂
    let eQ : Fin Q.card ↪o ℝ := Q.orderEmbOfFin rfl
    (∑ j : Fin (Q.card - 1),
      |fφ (eQ ⟨j.val + 1, by
          have : 2 ≤ Q.card := le_trans hP₁_card (Finset.card_le_card Finset.subset_union_left)
          omega⟩) -
        fφ (eQ ⟨j.val, by
          have : 2 ≤ Q.card := le_trans hP₁_card (Finset.card_le_card Finset.subset_union_left)
          omega⟩)|) =
    (∑ j : Fin (P₁.card - 1),
      |fφ (e₁ ⟨j.val + 1, by omega⟩) - fφ (e₁ ⟨j.val, by omega⟩)|) +
    (∑ j : Fin (P₂.card - 1),
      |fφ (e₂ ⟨j.val + 1, by omega⟩) - fφ (e₂ ⟨j.val, by omega⟩)|) := by
  classical
  intro e₁ e₂ Q eQ
  have hQ_card : 2 ≤ Q.card := le_trans hP₁_card (Finset.card_le_card Finset.subset_union_left)
  have he₁_last : e₁ ⟨P₁.card - 1, by omega⟩ = a₂ := by
    apply le_antisymm
    · exact hP₁_sub _ (Finset.orderEmbOfFin_mem P₁ rfl _)
    · obtain ⟨j, hj⟩ : ∃ j, e₁ j = a₂ := by
        have : a₂ ∈ Set.range e₁ := by rw [Finset.range_orderEmbOfFin]; exact ha₂_P₁
        exact this
      rw [← hj]; exact e₁.monotone (show j.val ≤ P₁.card - 1 by have := j.isLt; omega)
  have hP₁P₂ : P₁ ∩ P₂ = {a₂} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (hP₁_sub x h1) (hP₂_sub x h2), fun h ↦ h ▸ ⟨ha₂_P₁, ha₂_P₂⟩⟩
  have hQcard_eq : Q.card = P₁.card + P₂.card - 1 := by
    have h1 := Finset.card_union_add_card_inter P₁ P₂
    rw [hP₁P₂, Finset.card_singleton] at h1
    dsimp only [Q]; omega
  have heQ_lt : ∀ j : Fin P₁.card, eQ ⟨j.val, by omega⟩ = e₁ j := by
    have hmono1 : StrictMono (fun j : Fin P₁.card ↦ eQ ⟨j.val, by omega⟩) :=
      fun a b hab ↦ eQ.strictMono (by simpa using hab)
    have hrange : Set.range (fun j : Fin P₁.card ↦ eQ ⟨j.val, by omega⟩) = Set.range e₁ := by
      rw [Finset.range_orderEmbOfFin]
      ext x; simp only [Set.mem_range]; constructor
      · rintro ⟨j, rfl⟩
        have hjQ := Finset.orderEmbOfFin_mem Q rfl ⟨j.val, by omega⟩
        by_contra hx1
        have hx2 : eQ ⟨j.val, by omega⟩ ∈ P₂ := (Finset.mem_union.mp hjQ).resolve_left hx1
        have hx_gt : a₂ < eQ ⟨j.val, by omega⟩ :=
          lt_of_le_of_ne (hP₂_sub _ hx2) (fun h ↦ hx1 (h ▸ ha₂_P₁))
        have hlt_all : ∀ y ∈ P₁, y < eQ ⟨j.val, by omega⟩ := fun y hy ↦
          lt_of_le_of_lt (hP₁_sub y hy) hx_gt
        have hcard_lt : P₁.card ≤ j.val := by
          have hinj : ∀ y ∈ P₁, ∃ l : Fin Q.card, eQ l = y ∧ l.val < j.val := fun y hy ↦ by
            obtain ⟨l, hl⟩ : ∃ l : Fin Q.card, eQ l = y := by
              have : y ∈ Set.range eQ := by
                rw [Finset.range_orderEmbOfFin]; exact Finset.mem_union_left _ hy
              exact this
            exact ⟨l, hl, eQ.strictMono.lt_iff_lt.mp (hl.symm ▸ hlt_all y hy)⟩
          have hsub : P₁ ⊆ (Finset.range j.val).image
              (fun k ↦ if hk : k < Q.card then eQ ⟨k, hk⟩ else 0) := by
            intro y hy
            obtain ⟨l, hl, hlj⟩ := hinj y hy
            exact Finset.mem_image.mpr ⟨l.val, Finset.mem_range.mpr hlj,
              by simp only [l.isLt, ↓reduceDIte]; exact hl⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        exact absurd hcard_lt (not_le.mpr j.isLt)
      · intro hx1
        have hxQ : x ∈ Q := Finset.mem_union_left _ hx1
        obtain ⟨l, hl⟩ : ∃ l : Fin Q.card, eQ l = x := by
          have : x ∈ Set.range eQ := by rw [Finset.range_orderEmbOfFin]; exact hxQ
          exact this
        have hl_lt : l.val < P₁.card := by
          have hsub : (Finset.Iic l).image eQ ⊆ P₁ := by
            intro y hy
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
            have hkQ := Finset.orderEmbOfFin_mem Q rfl k
            have hle : eQ k ≤ a₂ :=
              (eQ.monotone (Finset.mem_Iic.mp hk)).trans (hl.le.trans (hP₁_sub x hx1))
            rcases Finset.mem_union.mp hkQ with h1 | h2
            · exact h1
            · have heq : eQ k = a₂ := le_antisymm hle (hP₂_sub _ h2)
              rw [heq]; exact ha₂_P₁
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ eQ.injective] at hcard
          have hIic : (Finset.Iic l).card = l.val + 1 := by rw [Fin.card_Iic]
          omega
        exact ⟨⟨l.val, hl_lt⟩, hl⟩
    exact fun j ↦ congrFun ((hmono1.range_inj_of_wellFoundedLT e₁.strictMono).mp hrange) j
  have heQ_ge : ∀ k : Fin P₂.card, eQ ⟨P₁.card - 1 + k.val, by omega⟩ = e₂ k := by
    have hmono2 : StrictMono (fun k : Fin P₂.card ↦ eQ ⟨P₁.card - 1 + k.val, by omega⟩) :=
      fun a b hab ↦ eQ.strictMono (Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp hab; omega))
    have hrange : Set.range (fun k : Fin P₂.card ↦ eQ ⟨P₁.card - 1 + k.val, by omega⟩) =
        Set.range e₂ := by
      rw [Finset.range_orderEmbOfFin]
      ext x; simp only [Set.mem_range]; constructor
      · rintro ⟨k, rfl⟩
        have hkQ := Finset.orderEmbOfFin_mem Q rfl ⟨P₁.card - 1 + k.val, by omega⟩
        have hge : a₂ ≤ eQ ⟨P₁.card - 1 + k.val, by omega⟩ := by
          rw [← he₁_last, ← heQ_lt ⟨P₁.card - 1, by omega⟩]
          exact eQ.monotone (show P₁.card - 1 ≤ P₁.card - 1 + k.val by omega)
        rcases Finset.mem_union.mp hkQ with h1 | h2
        · have heq : eQ ⟨P₁.card - 1 + k.val, by omega⟩ = a₂ :=
            le_antisymm (hP₁_sub _ h1) hge
          rw [heq]; exact ha₂_P₂
        · exact h2
      · intro hx2
        have hxQ : x ∈ Q := Finset.mem_union_right _ hx2
        obtain ⟨l, hl⟩ : ∃ l : Fin Q.card, eQ l = x := by
          have : x ∈ Set.range eQ := by rw [Finset.range_orderEmbOfFin]; exact hxQ
          exact this
        have hl_ge : P₁.card - 1 ≤ l.val := by
          have hle : eQ ⟨P₁.card - 1, by omega⟩ ≤ eQ l := by
            rw [heQ_lt ⟨P₁.card - 1, by omega⟩, he₁_last, hl]; exact hP₂_sub x hx2
          exact eQ.le_iff_le.mp hle
        refine ⟨⟨l.val - (P₁.card - 1), by omega⟩, ?_⟩
        have : (⟨P₁.card - 1 + (l.val - (P₁.card - 1)), by omega⟩ : Fin Q.card) = l :=
          Fin.ext (by change P₁.card - 1 + (l.val - (P₁.card - 1)) = l.val; omega)
        rw [this, hl]
    exact fun k ↦ congrFun ((hmono2.range_inj_of_wellFoundedLT e₂.strictMono).mp hrange) k
  let fq : ℕ → ℝ := fun j ↦
    if h : j + 1 < Q.card then |fφ (eQ ⟨j + 1, h⟩) - fφ (eQ ⟨j, by omega⟩)| else 0
  have hLHS : (∑ j : Fin (Q.card - 1),
        |fφ (eQ ⟨j.val + 1, by omega⟩) - fφ (eQ ⟨j.val, by omega⟩)|) =
      ∑ j ∈ Finset.range (P₁.card - 1 + (P₂.card - 1)), fq j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_bij (fun j _ ↦ ⟨j.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ ↦ ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun j _ ↦ ?_)
    dsimp only [fq]; simp only [show j.val + 1 < Q.card by omega, ↓reduceDIte]
  rw [hLHS, Finset.sum_range_add]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [fq]
    simp only [show j.val + 1 < Q.card by omega, ↓reduceDIte]
    rw [heQ_lt ⟨j.val + 1, by omega⟩, heQ_lt ⟨j.val, by omega⟩]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [fq]
    simp only [show P₁.card - 1 + j.val + 1 < Q.card by omega, ↓reduceDIte]
    have h1 : (⟨P₁.card - 1 + j.val + 1, by omega⟩ : Fin Q.card) =
        ⟨P₁.card - 1 + (j.val + 1), by omega⟩ := Fin.ext (by simp; omega)
    rw [h1, heQ_ge ⟨j.val + 1, by omega⟩, heQ_ge ⟨j.val, by omega⟩]

/-- Pointwise Cauchy variation bound for a radial boundary parametrization in `closedBall s r`. -/
theorem cauchy_radial_ptwise_sum_le {K : Set ℂ} {s c : ℂ} {r θ₀ : ℝ}
    (hKball : K ⊆ closedBall s r) (ρ : ℝ → ℝ) (hρ_nn : ∀ θ, 0 ≤ ρ θ)
    (hβ_mem : ∀ θ, c + ρ θ • unitVec θ ∈ K) (hρ_per : Function.Periodic ρ (2 * π))
    (hray_inter : ∀ {θ₁ θ₂ θ₃ : ℝ}, θ₁ < θ₂ → θ₂ < θ₃ → θ₃ - θ₁ < π →
      ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ tq : ℝ, 0 < tq ∧ tq ≤ ρ θ₂ ∧
        c + tq • unitVec θ₂ =
          lam • (c + ρ θ₁ • unitVec θ₁) + (1 - lam) • (c + ρ θ₃ • unitVec θ₃))
    {m : ℕ} {u : ℕ → ℝ} (hu_mono : StrictMonoOn u (Iic m))
    (hu_mem : ∀ i ∈ Iic m, u i ∈ Icc θ₀ (θ₀ + 2 * π)) (φ : ℝ) :
    (∑ i ∈ Finset.range m,
      |dirProj φ ((c + ρ (u (i + 1)) • unitVec (u (i + 1))) -
        (c + ρ (u i) • unitVec (u i)))|) ≤ 4 * r := by
  let β : ℝ → ℂ := fun θ ↦ c + ρ θ • unitVec θ
  have hβ_per : Function.Periodic β (2 * π) := fun θ ↦ by
    dsimp only [β]; rw [hρ_per θ, unitVec_periodic θ]
  let fφ : ℝ → ℝ := fun θ ↦ dirProj φ (β θ)
  have hfφ_per : Function.Periodic fφ (2 * π) := fun θ ↦ by
    dsimp only [fφ]; rw [hβ_per θ]
  have hpos_half : ∀ {k : ℕ} (t : Fin (k + 1) → ℝ), StrictMono t →
      (∀ j, 0 ≤ Real.cos (t j - φ)) →
      t ⟨k, Nat.lt_succ_self k⟩ - t ⟨0, Nat.zero_lt_succ k⟩ ≤ π →
      ∃ M : ℝ, (∀ j, fφ (t j) ≤ M) ∧ (∃ j, fφ (t j) = M) ∧
        (∑ j : Fin k, |fφ (t ⟨j.val + 1, by omega⟩) - fφ (t ⟨j.val, by omega⟩)|) =
          (M - fφ (t ⟨0, Nat.zero_lt_succ k⟩)) + (M - fφ (t ⟨k, Nat.lt_succ_self k⟩)) := by
    intro k t ht_mono ht_cos ht_span
    refine sum_abs_diff_quasiconcave (fun j ↦ fφ (t j)) fun i j l hij hjl ↦ ?_
    rcases eq_or_lt_of_le hij with rfl | hlt1
    · exact min_le_left _ _
    rcases eq_or_lt_of_le hjl with rfl | hlt2
    · exact min_le_right _ _
    have h12 : t i < t j := ht_mono hlt1
    have h23 : t j < t l := ht_mono hlt2
    have h13_le : t l - t i ≤ π := by
      have h0i : t ⟨0, Nat.zero_lt_succ k⟩ ≤ t i := ht_mono.monotone (Nat.zero_le _)
      have hlk : t l ≤ t ⟨k, Nat.lt_succ_self k⟩ :=
        ht_mono.monotone (show l.val ≤ k by have := l.isLt; omega)
      linarith
    rcases eq_or_lt_of_le h13_le with h13_eq | h13_lt
    · -- `t l - t i = π` with `cos(t i - φ) ≥ 0` and `cos(t l - φ) ≥ 0` forces both cosines `= 0`!
      have hcos_opp : Real.cos (t l - φ) = -Real.cos (t i - φ) := by
        rw [show t l - φ = (t i - φ) + π by linarith, Real.cos_add_pi]
      have hci : Real.cos (t i - φ) = 0 := by linarith [ht_cos i, ht_cos l]
      have hfi : fφ (t i) = dirProj φ c := by
        simp only [fφ, β, dirProj_add, dirProj_smul, dirProj_unitVec, hci, mul_zero, add_zero]
      have hfj : dirProj φ c ≤ fφ (t j) := by
        simp only [fφ, β, dirProj_add, dirProj_smul, dirProj_unitVec]
        linarith [mul_nonneg (hρ_nn (t j)) (ht_cos j)]
      exact le_trans (min_le_left _ _) (by linarith)
    · obtain ⟨lam, hlam0, hlam1, tq, _, htq_le, hcomb⟩ := hray_inter h12 h23 h13_lt
      have hproj_q : dirProj φ (c + tq • unitVec (t j)) =
          lam * fφ (t i) + (1 - lam) * fφ (t l) := by
        rw [hcomb, dirProj_add, dirProj_smul, dirProj_smul]
      have hproj_le : dirProj φ (c + tq • unitVec (t j)) ≤ fφ (t j) := by
        simp only [fφ, β, dirProj_add, dirProj_smul, dirProj_unitVec]
        have := mul_le_mul_of_nonneg_right htq_le (ht_cos j)
        linarith
      have hmin_le : min (fφ (t i)) (fφ (t l)) ≤ lam * fφ (t i) + (1 - lam) * fφ (t l) := by
        have h1 := min_le_left (fφ (t i)) (fφ (t l))
        have h2 := min_le_right (fφ (t i)) (fφ (t l))
        nlinarith
      linarith
  have hneg_half : ∀ {k : ℕ} (t : Fin (k + 1) → ℝ), StrictMono t →
      (∀ j, Real.cos (t j - φ) ≤ 0) →
      t ⟨k, Nat.lt_succ_self k⟩ - t ⟨0, Nat.zero_lt_succ k⟩ ≤ π →
      ∃ L : ℝ, (∀ j, L ≤ fφ (t j)) ∧ (∃ j, fφ (t j) = L) ∧
        (∑ j : Fin k, |fφ (t ⟨j.val + 1, by omega⟩) - fφ (t ⟨j.val, by omega⟩)|) =
          (fφ (t ⟨0, Nat.zero_lt_succ k⟩) - L) + (fφ (t ⟨k, Nat.lt_succ_self k⟩) - L) := by
    intro k t ht_mono ht_cos ht_span
    refine sum_abs_diff_quasiconvex (fun j ↦ fφ (t j)) fun i j l hij hjl ↦ ?_
    rcases eq_or_lt_of_le hij with rfl | hlt1
    · exact le_max_left _ _
    rcases eq_or_lt_of_le hjl with rfl | hlt2
    · exact le_max_right _ _
    have h12 : t i < t j := ht_mono hlt1
    have h23 : t j < t l := ht_mono hlt2
    have h13_le : t l - t i ≤ π := by
      have h0i : t ⟨0, Nat.zero_lt_succ k⟩ ≤ t i := ht_mono.monotone (Nat.zero_le _)
      have hlk : t l ≤ t ⟨k, Nat.lt_succ_self k⟩ :=
        ht_mono.monotone (show l.val ≤ k by have := l.isLt; omega)
      linarith
    rcases eq_or_lt_of_le h13_le with h13_eq | h13_lt
    · have hcos_opp : Real.cos (t l - φ) = -Real.cos (t i - φ) := by
        rw [show t l - φ = (t i - φ) + π by linarith, Real.cos_add_pi]
      have hci : Real.cos (t i - φ) = 0 := by linarith [ht_cos i, ht_cos l]
      have hfi : fφ (t i) = dirProj φ c := by
        simp only [fφ, β, dirProj_add, dirProj_smul, dirProj_unitVec, hci, mul_zero, add_zero]
      have hfj : fφ (t j) ≤ dirProj φ c := by
        simp only [fφ, β, dirProj_add, dirProj_smul, dirProj_unitVec]
        linarith [mul_nonpos_of_nonneg_of_nonpos (hρ_nn (t j)) (ht_cos j)]
      exact le_trans (by linarith) (le_max_left _ _)
    · obtain ⟨lam, hlam0, hlam1, tq, _, htq_le, hcomb⟩ := hray_inter h12 h23 h13_lt
      have hproj_q : dirProj φ (c + tq • unitVec (t j)) =
          lam * fφ (t i) + (1 - lam) * fφ (t l) := by
        rw [hcomb, dirProj_add, dirProj_smul, dirProj_smul]
      have hproj_ge : fφ (t j) ≤ dirProj φ (c + tq • unitVec (t j)) := by
        simp only [fφ, β, dirProj_add, dirProj_smul, dirProj_unitVec]
        have := mul_le_mul_of_nonpos_right htq_le (ht_cos j)
        linarith
      have hmax_ge : lam * fφ (t i) + (1 - lam) * fφ (t l) ≤ max (fφ (t i)) (fφ (t l)) := by
        have h1 := le_max_left (fφ (t i)) (fφ (t l))
        have h2 := le_max_right (fφ (t i)) (fφ (t l))
        nlinarith
      linarith
  classical
  let a₁ : ℝ := φ - π / 2
  let a₂ : ℝ := φ + π / 2
  let a₃ : ℝ := φ + 3 * π / 2
  let wrap : ℝ → ℝ := fun x ↦ x - (Int.floor ((x - a₁) / (2 * π)) : ℝ) * (2 * π)
  have hwrap_mem : ∀ x, a₁ ≤ wrap x ∧ wrap x < a₃ := fun x ↦ by
    have h2pi : 0 < 2 * π := by positivity
    have h1 := Int.floor_le ((x - a₁) / (2 * π))
    have h2 := Int.lt_floor_add_one ((x - a₁) / (2 * π))
    dsimp only [wrap, a₁, a₃]
    have hmul1 : (Int.floor ((x - (φ - π / 2)) / (2 * π)) : ℝ) * (2 * π) ≤
        x - (φ - π / 2) := (le_div_iff₀ h2pi).mp h1
    have hmul2 : x - (φ - π / 2) <
        ((Int.floor ((x - (φ - π / 2)) / (2 * π)) : ℝ) + 1) * (2 * π) :=
      (div_lt_iff₀ h2pi).mp h2
    exact ⟨by linarith, by linarith⟩
  have hwrap_fφ : ∀ x, fφ (wrap x) = fφ x := fun x ↦ by
    dsimp only [wrap]
    have h1 : x - (Int.floor ((x - a₁) / (2 * π)) : ℝ) * (2 * π) =
        x + ((-Int.floor ((x - a₁) / (2 * π)) : ℤ) : ℝ) * (2 * π) := by push_cast; ring
    rw [h1, hfφ_per.int_mul (-Int.floor ((x - a₁) / (2 * π))) x]
  let U : Finset ℝ := (Finset.Iic m).image (fun i ↦ wrap (u i))
  let P₁ : Finset ℝ := {a₁, a₂} ∪ U.filter (· ≤ a₂)
  let P₂ : Finset ℝ := {a₂, a₃} ∪ U.filter (a₂ ≤ ·)
  have hP₁_sub : ∀ x ∈ P₁, a₁ ≤ x ∧ x ≤ a₂ := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl <;> exact ⟨by dsimp only [a₁, a₂]; linarith [Real.pi_pos],
        by dsimp only [a₁, a₂]; linarith [Real.pi_pos]⟩
    · obtain ⟨hxU, hle⟩ := Finset.mem_filter.mp h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxU
      exact ⟨(hwrap_mem _).1, hle⟩
  have hP₂_sub : ∀ x ∈ P₂, a₂ ≤ x ∧ x ≤ a₃ := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl <;> exact ⟨by dsimp only [a₂, a₃]; linarith [Real.pi_pos],
        by dsimp only [a₂, a₃]; linarith [Real.pi_pos]⟩
    · obtain ⟨hxU, hge⟩ := Finset.mem_filter.mp h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxU
      exact ⟨hge, (hwrap_mem _).2.le⟩
  have ha₁_P₁ : a₁ ∈ P₁ := Finset.mem_union_left _ (by simp)
  have ha₂_P₁ : a₂ ∈ P₁ := Finset.mem_union_left _ (by simp)
  have ha₂_P₂ : a₂ ∈ P₂ := Finset.mem_union_left _ (by simp)
  have ha₃_P₂ : a₃ ∈ P₂ := Finset.mem_union_left _ (by simp)
  have hP₁_card : 2 ≤ P₁.card := by
    have hsub : ({a₁, a₂} : Finset ℝ) ⊆ P₁ := Finset.subset_union_left
    have hne : a₁ ≠ a₂ := by dsimp only [a₁, a₂]; linarith [Real.pi_pos]
    have hc2 : ({a₁, a₂} : Finset ℝ).card = 2 := Finset.card_pair hne
    exact hc2 ▸ Finset.card_le_card hsub
  have hP₂_card : 2 ≤ P₂.card := by
    have hsub : ({a₂, a₃} : Finset ℝ) ⊆ P₂ := Finset.subset_union_left
    have hne : a₂ ≠ a₃ := by dsimp only [a₂, a₃]; linarith [Real.pi_pos]
    have hc2 : ({a₂, a₃} : Finset ℝ).card = 2 := Finset.card_pair hne
    exact hc2 ▸ Finset.card_le_card hsub
  let e₁ : Fin P₁.card ↪o ℝ := P₁.orderEmbOfFin rfl
  let e₂ : Fin P₂.card ↪o ℝ := P₂.orderEmbOfFin rfl
  have he₁_0 : e₁ ⟨0, by omega⟩ = a₁ := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ : ∃ j, e₁ j = a₁ := by
        have : a₁ ∈ Set.range e₁ := by rw [Finset.range_orderEmbOfFin]; exact ha₁_P₁
        exact this
      rw [← hj]; exact e₁.monotone (show (0 : ℕ) ≤ j.val from Nat.zero_le _)
    · exact (hP₁_sub _ (Finset.orderEmbOfFin_mem P₁ rfl _)).1
  have he₁_last : e₁ ⟨P₁.card - 1, by omega⟩ = a₂ := by
    apply le_antisymm
    · exact (hP₁_sub _ (Finset.orderEmbOfFin_mem P₁ rfl _)).2
    · obtain ⟨j, hj⟩ : ∃ j, e₁ j = a₂ := by
        have : a₂ ∈ Set.range e₁ := by rw [Finset.range_orderEmbOfFin]; exact ha₂_P₁
        exact this
      rw [← hj]; exact e₁.monotone (show j.val ≤ P₁.card - 1 by have := j.isLt; omega)
  have he₂_0 : e₂ ⟨0, by omega⟩ = a₂ := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ : ∃ j, e₂ j = a₂ := by
        have : a₂ ∈ Set.range e₂ := by rw [Finset.range_orderEmbOfFin]; exact ha₂_P₂
        exact this
      rw [← hj]; exact e₂.monotone (show (0 : ℕ) ≤ j.val from Nat.zero_le _)
    · exact (hP₂_sub _ (Finset.orderEmbOfFin_mem P₂ rfl _)).1
  have he₂_last : e₂ ⟨P₂.card - 1, by omega⟩ = a₃ := by
    apply le_antisymm
    · exact (hP₂_sub _ (Finset.orderEmbOfFin_mem P₂ rfl _)).2
    · obtain ⟨j, hj⟩ : ∃ j, e₂ j = a₃ := by
        have : a₃ ∈ Set.range e₂ := by rw [Finset.range_orderEmbOfFin]; exact ha₃_P₂
        exact this
      rw [← hj]; exact e₂.monotone (show j.val ≤ P₂.card - 1 by have := j.isLt; omega)
  let t₁ : Fin ((P₁.card - 1) + 1) → ℝ := fun j ↦ e₁ ⟨j.val, by omega⟩
  let t₂ : Fin ((P₂.card - 1) + 1) → ℝ := fun j ↦ e₂ ⟨j.val, by omega⟩
  obtain ⟨M, _, ⟨jM, hjM⟩, hsum₁⟩ := hpos_half t₁
    (fun a b hab ↦ e₁.strictMono (by simpa using hab))
    (fun j ↦ by
      have hm := hP₁_sub _ (Finset.orderEmbOfFin_mem P₁ rfl ⟨j.val, by omega⟩)
      exact Real.cos_nonneg_of_mem_Icc ⟨by dsimp only [a₁] at hm; linarith,
        by dsimp only [a₂] at hm; linarith⟩)
    (by dsimp only [t₁]; rw [he₁_last, he₁_0]; dsimp only [a₁, a₂]; linarith)
  obtain ⟨L, _, ⟨jL, hjL⟩, hsum₂⟩ := hneg_half t₂
    (fun a b hab ↦ e₂.strictMono (by simpa using hab))
    (fun j ↦ by
      have hm := hP₂_sub _ (Finset.orderEmbOfFin_mem P₂ rfl ⟨j.val, by omega⟩)
      have h1 : Real.cos (t₂ j - φ) = -Real.cos (t₂ j - φ - π) := by
        rw [Real.cos_sub_pi]; ring
      rw [h1]
      have hnn : 0 ≤ Real.cos (t₂ j - φ - π) := Real.cos_nonneg_of_mem_Icc
        ⟨by dsimp only [a₂] at hm; linarith, by dsimp only [a₃] at hm; linarith⟩
      linarith)
    (by dsimp only [t₂]; rw [he₂_last, he₂_0]; dsimp only [a₂, a₃]; linarith)
  have hfa1 : fφ a₁ = dirProj φ c := by
    simp only [fφ, β, dirProj_add, dirProj_smul, dirProj_unitVec, a₁,
      show φ - π / 2 - φ = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two, mul_zero,
      add_zero]
  have hfa2 : fφ a₂ = dirProj φ c := by
    simp only [fφ, β, dirProj_add, dirProj_smul, dirProj_unitVec, a₂,
      show φ + π / 2 - φ = π / 2 by ring, Real.cos_pi_div_two, mul_zero, add_zero]
  have hfa3 : fφ a₃ = dirProj φ c := by
    rw [show a₃ = a₁ + 2 * π by dsimp only [a₁, a₃]; ring, hfφ_per a₁, hfa1]
  have hML : M - L ≤ 2 * r := by
    rw [← hjM, ← hjL]
    dsimp only [fφ]
    rw [← dirProj_sub]
    calc dirProj φ (β (t₁ jM) - β (t₂ jL))
        ≤ |dirProj φ (β (t₁ jM) - β (t₂ jL))| := le_abs_self _
      _ ≤ ‖β (t₁ jM) - β (t₂ jL)‖ := abs_dirProj_le_norm φ _
      _ = dist (β (t₁ jM)) (β (t₂ jL)) := (dist_eq_norm _ _).symm
      _ ≤ dist (β (t₁ jM)) s + dist s (β (t₂ jL)) := dist_triangle _ _ _
      _ = dist (β (t₁ jM)) s + dist (β (t₂ jL)) s := by rw [dist_comm s]
      _ ≤ r + r := add_le_add (Metric.mem_closedBall.mp (hKball (hβ_mem _)))
          (Metric.mem_closedBall.mp (hKball (hβ_mem _)))
      _ = 2 * r := by ring
  have hsum12_le :
      (∑ j : Fin (P₁.card - 1), |fφ (t₁ ⟨j.val + 1, by omega⟩) - fφ (t₁ ⟨j.val, by omega⟩)|) +
      (∑ j : Fin (P₂.card - 1), |fφ (t₂ ⟨j.val + 1, by omega⟩) - fφ (t₂ ⟨j.val, by omega⟩)|) ≤
      4 * r := by
    rw [hsum₁, hsum₂]
    dsimp only [t₁, t₂]
    rw [he₁_0, he₁_last, he₂_0, he₂_last, hfa1, hfa2, hfa3]
    linarith
  let Q : Finset ℝ := P₁ ∪ P₂
  have hQ_sub : ∀ x ∈ Q, a₁ ≤ x ∧ x ≤ a₃ := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with h1 | h2
    · have := hP₁_sub x h1
      exact ⟨this.1, this.2.trans (show a₂ ≤ a₃ by dsimp only [a₂, a₃]; linarith [Real.pi_pos])⟩
    · have := hP₂_sub x h2
      exact ⟨(show a₁ ≤ a₂ by dsimp only [a₁, a₂]; linarith [Real.pi_pos]).trans this.1, this.2⟩
  have hQ_card : 2 ≤ Q.card := le_trans hP₁_card (Finset.card_le_card Finset.subset_union_left)
  let eQ : Fin Q.card ↪o ℝ := Q.orderEmbOfFin rfl
  have hQ_sum_eq : (∑ j : Fin (Q.card - 1),
        |fφ (eQ ⟨j.val + 1, by omega⟩) - fφ (eQ ⟨j.val, by omega⟩)|) =
      (∑ j : Fin (P₁.card - 1), |fφ (t₁ ⟨j.val + 1, by omega⟩) - fφ (t₁ ⟨j.val, by omega⟩)|) +
      (∑ j : Fin (P₂.card - 1), |fφ (t₂ ⟨j.val + 1, by omega⟩) - fφ (t₂ ⟨j.val, by omega⟩)|) :=
    finset_union_orderEmb_sum_eq ha₂_P₁ ha₂_P₂ (fun x hx ↦ (hP₁_sub x hx).2)
      (fun x hx ↦ (hP₂_sub x hx).1) hP₁_card hP₂_card
  have heQ_0 : eQ ⟨0, by omega⟩ = a₁ := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ : ∃ j, eQ j = a₁ := by
        have : a₁ ∈ Set.range eQ := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_union_left _ ha₁_P₁
        exact this
      rw [← hj]; exact eQ.monotone (show (0 : ℕ) ≤ j.val from Nat.zero_le _)
    · exact (hQ_sub _ (Finset.orderEmbOfFin_mem Q rfl _)).1
  have heQ_last : eQ ⟨Q.card - 1, by omega⟩ = a₃ := by
    apply le_antisymm
    · exact (hQ_sub _ (Finset.orderEmbOfFin_mem Q rfl _)).2
    · obtain ⟨j, hj⟩ : ∃ j, eQ j = a₃ := by
        have : a₃ ∈ Set.range eQ := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_union_right _ ha₃_P₂
        exact this
      rw [← hj]; exact eQ.monotone (show j.val ≤ Q.card - 1 by have := j.isLt; omega)
  have hqidx_ex : ∀ i : Fin (m + 1), ∃ j : Fin Q.card, eQ j = wrap (u i.val) := fun i ↦ by
    have hwU : wrap (u i.val) ∈ U :=
      Finset.mem_image.mpr ⟨i.val, Finset.mem_Iic.mpr (by omega), rfl⟩
    have hwQ : wrap (u i.val) ∈ Q := by
      by_cases hle : wrap (u i.val) ≤ a₂
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwU, hle⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hwU, (not_le.mp hle).le⟩))
    have : wrap (u i.val) ∈ Set.range eQ := by rw [Finset.range_orderEmbOfFin]; exact hwQ
    exact this
  choose qidx hqidx using hqidx_ex
  let stepQ : ℕ → ℝ := fun j ↦
    if h : j + 1 < Q.card then |fφ (eQ ⟨j + 1, h⟩) - fφ (eQ ⟨j, by omega⟩)| else 0
  have hstepQ_nn : ∀ j, 0 ≤ stepQ j := fun j ↦ by
    dsimp only [stepQ]; split_ifs <;> [exact abs_nonneg _; exact le_rfl]
  have htel_Q : ∀ a b : Fin Q.card, a ≤ b →
      |fφ (eQ b) - fφ (eQ a)| ≤ ∑ j ∈ Finset.Ico a.val b.val, stepQ j := by
    intro a b hab
    obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d := ⟨b.val - a.val, by omega⟩
    induction d generalizing b with
    | zero =>
      have hba : b = a := Fin.ext (by omega); subst hba; simp
    | succ d ih =>
      have hblt := b.isLt
      let b' : Fin Q.card := ⟨a.val + d, by omega⟩
      have hico : Finset.Ico a.val b.val =
          insert (a.val + d) (Finset.Ico a.val (a.val + d)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp)]
      have htri : |fφ (eQ b) - fφ (eQ a)| ≤
          |fφ (eQ b) - fφ (eQ b')| + |fφ (eQ b') - fφ (eQ a)| := by
        have := abs_add_le (fφ (eQ b) - fφ (eQ b')) (fφ (eQ b') - fφ (eQ a))
        simpa [sub_add_sub_cancel] using this
      have hih := ih b' (show a.val ≤ a.val + d by omega) rfl
      have hstep : stepQ (a.val + d) = |fφ (eQ b) - fφ (eQ b')| := by
        have hlt : a.val + d + 1 < Q.card := by omega
        dsimp only [stepQ]; simp only [hlt, ↓reduceDIte]
        have hbeq : (⟨a.val + d + 1, hlt⟩ : Fin Q.card) = b :=
          Fin.ext (by change a.val + d + 1 = b.val; omega)
        rw [hbeq]
      linarith
  let kfl : ℕ → ℤ := fun i ↦ Int.floor ((u i - a₁) / (2 * π))
  have hkfl_mono : ∀ i j : ℕ, i ≤ j → j ≤ m → kfl i ≤ kfl j := fun i j hij hjm ↦ by
    have hle : u i ≤ u j := hu_mono.monotoneOn (by simp; omega) (by simp; omega) hij
    exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hkfl_span : kfl m ≤ kfl 0 + 1 := by
    have h0 := hu_mem 0 (by simp)
    have hm := hu_mem m (by simp)
    have hdiff : (u m - a₁) / (2 * π) ≤ (u 0 - a₁) / (2 * π) + 1 := by
      have h2pi : 0 < 2 * π := by positivity
      rw [div_le_iff₀ h2pi]
      have : (u 0 - a₁) / (2 * π) * (2 * π) = u 0 - a₁ := div_mul_cancel₀ _ h2pi.ne'
      linarith [h0.1, hm.2]
    calc kfl m = Int.floor ((u m - a₁) / (2 * π)) := rfl
      _ ≤ Int.floor ((u 0 - a₁) / (2 * π) + 1) := Int.floor_mono hdiff
      _ = kfl 0 + 1 := Int.floor_add_one _
  let arc : Fin m → Finset ℕ := fun i ↦
    if kfl i.val = kfl (i.val + 1) then
      Finset.Ico (qidx ⟨i.val, by omega⟩).val (qidx ⟨i.val + 1, by omega⟩).val
    else
      Finset.Ico (qidx ⟨i.val, by omega⟩).val (Q.card - 1) ∪
        Finset.range (qidx ⟨i.val + 1, by omega⟩).val
  have hstep_le_arc : ∀ i : Fin m,
      |dirProj φ (β (u (i.val + 1)) - β (u i.val))| ≤ ∑ j ∈ arc i, stepQ j := by
    intro i
    rw [dirProj_sub]
    change |fφ (u (i.val + 1)) - fφ (u i.val)| ≤ _
    rw [← hwrap_fφ (u (i.val + 1)), ← hwrap_fφ (u i.val),
      ← hqidx ⟨i.val + 1, by omega⟩, ← hqidx ⟨i.val, by omega⟩]
    dsimp only [arc]
    split_ifs with heq
    · have hlt : wrap (u i.val) < wrap (u (i.val + 1)) := by
        have h1 : u i.val < u (i.val + 1) :=
          hu_mono (Nat.le_of_lt i.isLt) (Nat.succ_le_of_lt i.isLt) (Nat.lt_succ_self _)
        dsimp only [wrap]; dsimp only [kfl] at heq; rw [heq]; linarith
      have hqle : qidx ⟨i.val, by omega⟩ ≤ qidx ⟨i.val + 1, by omega⟩ :=
        eQ.le_iff_le.mp (by rw [hqidx, hqidx]; exact hlt.le)
      exact htel_Q _ _ hqle
    · -- Wrapped step: go from `qidx i` up to `Q.card - 1` (`a₃`), then `0` (`a₁`) up to `qidx
      -- (i+1)`.
      have hdisj_w : Disjoint (Finset.Ico (qidx ⟨i.val, by omega⟩).val (Q.card - 1))
          (Finset.range (qidx ⟨i.val + 1, by omega⟩).val) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_Ico, Finset.mem_range] at h1 h2
        have hkf1 : kfl (i.val + 1) = kfl i.val + 1 := by
          have h1' := hkfl_mono i.val (i.val + 1) (Nat.le_succ _) (by omega)
          have h2' := hkfl_mono 0 i.val (Nat.zero_le _) (by omega)
          have h3' := hkfl_mono (i.val + 1) m (by omega) le_rfl
          omega
        have hle_wrap : wrap (u (i.val + 1)) ≤ wrap (u i.val) := by
          have h0 := hu_mem 0 (by simp)
          have hm := hu_mem m (by simp)
          have hi0 : u 0 ≤ u i.val :=
            hu_mono.monotoneOn (Nat.zero_le m) (Nat.le_of_lt i.isLt) (Nat.zero_le _)
          have him' : u (i.val + 1) ≤ u m :=
            hu_mono.monotoneOn (Nat.succ_le_of_lt i.isLt) (Set.mem_Iic.mpr le_rfl)
              (Nat.succ_le_of_lt i.isLt)
          have hdiff : u (i.val + 1) - u i.val ≤ 2 * π := by linarith [h0.1, hm.2]
          dsimp only [wrap]; dsimp only [kfl] at hkf1; rw [hkf1]; push_cast; linarith
        have hqle : qidx ⟨i.val + 1, by omega⟩ ≤ qidx ⟨i.val, by omega⟩ :=
          eQ.le_iff_le.mp (by rw [hqidx, hqidx]; exact hle_wrap)
        exact absurd (lt_of_le_of_lt h1.1 h2) (not_lt.mpr hqle)
      rw [Finset.sum_union hdisj_w]
      have htri : |fφ (eQ (qidx ⟨i.val + 1, by omega⟩)) - fφ (eQ (qidx ⟨i.val, by omega⟩))| ≤
          |fφ (eQ (qidx ⟨i.val + 1, by omega⟩)) - fφ (eQ ⟨0, by omega⟩)| +
          |fφ (eQ ⟨Q.card - 1, by omega⟩) - fφ (eQ (qidx ⟨i.val, by omega⟩))| := by
        rw [heQ_0, heQ_last, hfa1, hfa3]
        have := abs_add_le (fφ (eQ (qidx ⟨i.val + 1, by omega⟩)) - dirProj φ c)
          (dirProj φ c - fφ (eQ (qidx ⟨i.val, by omega⟩)))
        simpa [sub_add_sub_cancel] using this
      have h1 := htel_Q ⟨0, by omega⟩ (qidx ⟨i.val + 1, by omega⟩) (Nat.zero_le _)
      have h2 := htel_Q (qidx ⟨i.val, by omega⟩) ⟨Q.card - 1, by omega⟩
        (show (qidx ⟨i.val, by omega⟩).val ≤ Q.card - 1 by
          have := (qidx ⟨i.val, by omega⟩).isLt; omega)
      have hrng : Finset.Ico 0 (qidx ⟨i.val + 1, by omega⟩).val =
          Finset.range (qidx ⟨i.val + 1, by omega⟩).val := by
        ext k; simp
      rw [hrng] at h1
      linarith
  have harc_sub : ∀ i : Fin m, arc i ⊆ Finset.range (Q.card - 1) := by
    intro i j hj
    have hq_lt' : ∀ idx : Fin (m + 1), (qidx idx).val < Q.card - 1 := fun idx ↦ by
      have hlt : eQ (qidx idx) < eQ ⟨Q.card - 1, by omega⟩ := by
        rw [hqidx, heQ_last]; exact (hwrap_mem _).2
      exact eQ.strictMono.lt_iff_lt.mp hlt
    dsimp only [arc] at hj
    split_ifs at hj
    · simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
      have := hq_lt' ⟨i.val + 1, by omega⟩; omega
    · rcases Finset.mem_union.mp hj with h1 | h2
      · simp only [Finset.mem_Ico, Finset.mem_range] at h1 ⊢; exact h1.2
      · simp only [Finset.mem_range] at h2 ⊢
        have := hq_lt' ⟨i.val + 1, by omega⟩; omega
  have harc_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set _) arc := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    have hlt_disj : ∀ a b : Fin m, a.val < b.val → Disjoint (arc a) (arc b) := by
      intro a b hab'
      rw [Finset.disjoint_left]; intro j hja hjb
      have hsame_le : ∀ p q : Fin (m + 1), p.val ≤ q.val → kfl p.val = kfl q.val →
          qidx p ≤ qidx q := fun p q hpq hkf ↦ by
        have hle : u p.val ≤ u q.val := hu_mono.monotoneOn (by simp; omega) (by simp; omega) hpq
        exact eQ.le_iff_le.mp (by
          rw [hqidx, hqidx]; dsimp only [wrap]; dsimp only [kfl] at hkf; rw [hkf]; linarith)
      have hdiff_le : ∀ p q : Fin (m + 1), p.val ≤ q.val → kfl q.val = kfl p.val + 1 →
          qidx q ≤ qidx p := fun p q hpq hkf ↦ by
        have h0 := hu_mem 0 (by simp); have hm := hu_mem m (by simp)
        have h1 := hu_mono.monotoneOn (by simp) (by simp; omega) (Nat.zero_le p.val)
        have h2 := hu_mono.monotoneOn (by simp; omega) (by simp) (show q.val ≤ m by omega)
        have hle : wrap (u q.val) ≤ wrap (u p.val) := by
          dsimp only [wrap]; dsimp only [kfl] at hkf; rw [hkf]; push_cast; linarith [h0.1, hm.2]
        exact eQ.le_iff_le.mp (by rw [hqidx, hqidx]; exact hle)
      have h0a := hkfl_mono 0 a.val (Nat.zero_le _) (by omega)
      have ha1 := hkfl_mono a.val (a.val + 1) (Nat.le_succ _) (by omega)
      have ha1b := hkfl_mono (a.val + 1) b.val (by omega) (by omega)
      have hb1 := hkfl_mono b.val (b.val + 1) (Nat.le_succ _) (by omega)
      have hb1m := hkfl_mono (b.val + 1) m (by omega) le_rfl
      dsimp only [arc] at hja hjb
      split_ifs at hja hjb with hka hkb hkb
      · simp only [Finset.mem_Ico] at hja hjb
        by_cases hmid : kfl (a.val + 1) = kfl b.val
        · have h1 := hsame_le ⟨a.val + 1, by omega⟩ ⟨b.val, by omega⟩ (by dsimp only; omega) hmid
          exact absurd (lt_of_lt_of_le hja.2 h1) (not_lt.mpr hjb.1)
        · have hstep : kfl (b.val + 1) = kfl a.val + 1 := by omega
          have h1 := hdiff_le ⟨a.val, by omega⟩ ⟨b.val + 1, by omega⟩ (by dsimp only; omega) hstep
          exact absurd (lt_of_lt_of_le hjb.2 h1) (not_lt.mpr hja.1)
      · -- `a` non-wrap, `b` wraps: `kfl a = kfl (a+1) = kfl b` and `kfl (b+1) = kfl a + 1`.
        have h1 := hsame_le ⟨a.val + 1, by omega⟩ ⟨b.val, by omega⟩
          (by dsimp only; omega) (by dsimp only; omega)
        have h2 := hdiff_le ⟨a.val, by omega⟩ ⟨b.val + 1, by omega⟩
          (by dsimp only; omega) (by dsimp only; omega)
        simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_range] at hja hjb
        rcases hjb with hjb1 | hjb2
        · exact absurd (lt_of_lt_of_le hja.2 h1) (not_lt.mpr hjb1.1)
        · exact absurd (lt_of_lt_of_le hjb2 h2) (not_lt.mpr hja.1)
      · -- `a` wraps, `b` non-wrap: `kfl (a+1) = kfl b = kfl (b+1) = kfl a + 1`.
        have h1 := hsame_le ⟨a.val + 1, by omega⟩ ⟨b.val, by omega⟩
          (by dsimp only; omega) (by dsimp only; omega)
        have h2 := hdiff_le ⟨a.val, by omega⟩ ⟨b.val + 1, by omega⟩
          (by dsimp only; omega) (by dsimp only; omega)
        simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_range] at hja hjb
        rcases hja with hja1 | hja2
        · exact absurd (lt_of_lt_of_le hjb.2 h2) (not_lt.mpr hja1.1)
        · exact absurd (lt_of_lt_of_le hja2 h1) (not_lt.mpr hjb.1)
      · -- Impossible for BOTH `a` and `b` to wrap (`kfl m ≤ kfl 0 + 1`)!
        omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
    · exact hlt_disj a b hlt
    · exact (hlt_disj b a hlt).symm
  calc (∑ i ∈ Finset.range m, |dirProj φ (β (u (i + 1)) - β (u i))|)
      = ∑ i : Fin m, |dirProj φ (β (u (i.val + 1)) - β (u i.val))| :=
          (Fin.sum_univ_eq_sum_range _ m).symm
    _ ≤ ∑ i : Fin m, ∑ j ∈ arc i, stepQ j := Finset.sum_le_sum fun i _ ↦ hstep_le_arc i
    _ = ∑ j ∈ Finset.univ.biUnion arc, stepQ j := (Finset.sum_biUnion harc_disj).symm
    _ ≤ ∑ j ∈ Finset.range (Q.card - 1), stepQ j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.biUnion_subset.mpr fun i _ ↦ harc_sub i) (fun j _ _ ↦ hstepQ_nn j)
    _ = ∑ j : Fin (Q.card - 1),
          |fφ (eQ ⟨j.val + 1, by omega⟩) - fφ (eQ ⟨j.val, by omega⟩)| := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [stepQ]; simp only [show j.val + 1 < Q.card by omega, ↓reduceDIte]
    _ ≤ 4 * r := hQ_sum_eq.le.trans hsum12_le

end

end Papers.arxiv_2405_21034
