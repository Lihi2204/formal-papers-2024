module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Knapp, Chi Hoi Yip, "Upper Bounds on
   Polynomial Root Separation", arXiv:2410.01126, https://arxiv.org/abs/2410.01126, DOI:
   https://doi.org/10.1017/S0004972724001199. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.GaussCircle.JacobiTwoSquares
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2410_01126.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.Separable
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Optimality of the Exponent in Theorem 1.2

Gauss's circle lattice-point bound and explicit Gaussian-integer polynomial families demonstrating
that the `n ^ (-1/2) * M(f) ^ (1/(n - 1))` and `n ^ (-1/2) * M(g) ^ (1/n)` dependencies in
Theorem 1.2 of `arXiv:2410.01126` (Knapp and Yip, *Upper Bounds on Polynomial Root Separation*)
are optimal up to the leading constant factor.

## Main declarations

* `Papers.«arxiv-2410.01126».gaussCircleCount_bounds`: Gauss's circle lattice-point bounds
  `π (r - √2)^2 ≤ G(r) ≤ π (r + √2)^2` for `r ≥ √2`.
* `Papers.«arxiv-2410.01126».exists_optimalExponent_complex_family`: existence of `n` distinct
  Gaussian integers `α` giving `f_t(X) = ∏ (X - t α_j) ∈ ℂ[X]` with
  `sep(f_t) ≥ (1 / (1.6 √n)) M(f_t)^(1/(n - 1))` for all `t ≥ 1`.
* `Papers.«arxiv-2410.01126».exists_optimalExponent_real_family`: existence of a
  conjugation-closed set of `n` distinct nonzero Gaussian integers `β` with a nonreal
  minimum-modulus element giving `g_t(X) = ∏ (X - t β_j) ∈ ℝ[X]` with
  `sep(g_t) ≥ (1 / (1.7 √n)) M(g_t)^(1/n)` for all `t ≥ 1`.

## Source correspondence

* `upper_bounds_on_polynomial_root_separation.tex`
  (`arXiv:2410.01126`, Section 2):
  - Line 195: `gaussCircleCount_bounds`.
  - Lines 197–202: `exists_optimalExponent_complex_family`.
  - Lines 204–212: `exists_optimalExponent_real_family`.

-/

public section

noncomputable section

namespace Papers.arxiv_2410_01126

open Polynomial

/-! ### Gauss's circle lattice-point bound -/

private def unitSquare (n : GaussianInt) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹'
    (Set.Ico (n.re : ℝ) ((n.re : ℝ) + 1) ×ˢ Set.Ico (n.im : ℝ) ((n.im : ℝ) + 1))

private lemma mem_unitSquare_iff {n : GaussianInt} {z : ℂ} :
    z ∈ unitSquare n ↔
      (n.re : ℝ) ≤ z.re ∧ z.re < (n.re : ℝ) + 1 ∧
        (n.im : ℝ) ≤ z.im ∧ z.im < (n.im : ℝ) + 1 := by
  simp [unitSquare, Complex.measurableEquivRealProd_apply, Set.mem_prod, Set.mem_Ico, and_assoc]

private lemma unitSquare_measurableSet (n : GaussianInt) : MeasurableSet (unitSquare n) :=
  (measurableSet_Ico.prod measurableSet_Ico).preimage Complex.measurableEquivRealProd.measurable

private lemma volume_unitSquare (n : GaussianInt) :
    MeasureTheory.volume (unitSquare n) = 1 := by
  rw [unitSquare, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ico]
  simp

private lemma disjoint_unitSquare {m n : GaussianInt} (hmn : m ≠ n) :
    Disjoint (unitSquare m) (unitSquare n) := by
  rw [Set.disjoint_left]
  intro z hzm hzn
  rw [mem_unitSquare_iff] at hzm hzn
  have hre : m.re = n.re := by
    have h1 : m.re < n.re + 1 := by exact_mod_cast (by linarith : (m.re : ℝ) < (n.re : ℝ) + 1)
    have h2 : n.re < m.re + 1 := by exact_mod_cast (by linarith : (n.re : ℝ) < (m.re : ℝ) + 1)
    omega
  have him : m.im = n.im := by
    have h1 : m.im < n.im + 1 := by exact_mod_cast (by linarith : (m.im : ℝ) < (n.im : ℝ) + 1)
    have h2 : n.im < m.im + 1 := by exact_mod_cast (by linarith : (n.im : ℝ) < (m.im : ℝ) + 1)
    omega
  exact hmn (Zsqrtd.ext_iff.mpr ⟨hre, him⟩)

private lemma mem_unitSquare_floor (z : ℂ) :
    z ∈ unitSquare ⟨⌊z.re⌋, ⌊z.im⌋⟩ := by
  rw [mem_unitSquare_iff]
  exact ⟨Int.floor_le z.re, Int.lt_floor_add_one z.re,
    Int.floor_le z.im, Int.lt_floor_add_one z.im⟩

private lemma norm_sub_lt_sqrt_two_of_mem_unitSquare {n : GaussianInt} {z : ℂ}
    (hz : z ∈ unitSquare n) : ‖z - (n : ℂ)‖ < Real.sqrt 2 := by
  rw [mem_unitSquare_iff] at hz
  have hre0 : 0 ≤ (z - (n : ℂ)).re := by
    rw [Complex.sub_re, ← GaussianInt.intCast_re]; linarith
  have hre1 : (z - (n : ℂ)).re < 1 := by
    rw [Complex.sub_re, ← GaussianInt.intCast_re]; linarith
  have him0 : 0 ≤ (z - (n : ℂ)).im := by
    rw [Complex.sub_im, ← GaussianInt.intCast_im]; linarith
  have him1 : (z - (n : ℂ)).im < 1 := by
    rw [Complex.sub_im, ← GaussianInt.intCast_im]; linarith
  have hsq : ‖z - (n : ℂ)‖ ^ 2 < (Real.sqrt 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.sq_sqrt (by norm_num)]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) hsq

private lemma complex_volume_ball_eq_ofReal {R : ℝ} (hR : 0 ≤ R) :
    MeasureTheory.volume (Metric.ball (0 : ℂ) R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hR 2, ENNReal.ofReal_mul Real.pi_pos.le,
    mul_comm (ENNReal.ofReal Real.pi), ENNReal.coe_nnreal_eq]
  congr 1

private lemma normBallFinset_card_bounds {r : ℝ} (hr : Real.sqrt 2 ≤ r) :
    Real.pi * (r - Real.sqrt 2) ^ 2 ≤ ((GaussianInt.normBallFinset (r ^ 2)).card : ℝ) ∧
      ((GaussianInt.normBallFinset (r ^ 2)).card : ℝ) ≤ Real.pi * (r + Real.sqrt 2) ^ 2 := by
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg 2).trans hr
  set S : Finset GaussianInt := GaussianInt.normBallFinset (r ^ 2)
  let U : Set ℂ := ⋃ n ∈ S, unitSquare n
  have hvolU : MeasureTheory.volume U = (S.card : ENNReal) := by
    rw [MeasureTheory.measure_biUnion_finset
      (fun _ _ _ _ hne ↦ disjoint_unitSquare hne) (fun _ _ ↦ unitSquare_measurableSet _)]
    simp [volume_unitSquare]
  have hsub_upper : U ⊆ Metric.ball (0 : ℂ) (r + Real.sqrt 2) := by
    intro z hz
    simp only [U, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨n, hnS, hzn⟩ := hz
    have hn_norm_sq : ‖(n : ℂ)‖ ^ 2 ≤ r ^ 2 := by
      rw [← GaussianInt.norm_eq_norm_sq]
      exact (GaussianInt.mem_normBallFinset.mp hnS)
    have hn_norm : ‖(n : ℂ)‖ ≤ r := le_of_sq_le_sq hn_norm_sq hr0
    have hdiff : ‖z - (n : ℂ)‖ < Real.sqrt 2 := norm_sub_lt_sqrt_two_of_mem_unitSquare hzn
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖z‖ = ‖(n : ℂ) + (z - (n : ℂ))‖ := by ring_nf
      _ ≤ ‖(n : ℂ)‖ + ‖z - (n : ℂ)‖ := norm_add_le _ _
      _ < r + Real.sqrt 2 := add_lt_add_of_le_of_lt hn_norm hdiff
  have hsub_lower : Metric.ball (0 : ℂ) (r - Real.sqrt 2) ⊆ U := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    let n : GaussianInt := ⟨⌊z.re⌋, ⌊z.im⌋⟩
    have hzn : z ∈ unitSquare n := mem_unitSquare_floor z
    have hdiff : ‖(n : ℂ) - z‖ < Real.sqrt 2 := by
      rw [norm_sub_rev]
      exact norm_sub_lt_sqrt_two_of_mem_unitSquare hzn
    have hn_norm : ‖(n : ℂ)‖ < r := by
      calc
        ‖(n : ℂ)‖ = ‖z + ((n : ℂ) - z)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖(n : ℂ) - z‖ := norm_add_le _ _
        _ < (r - Real.sqrt 2) + Real.sqrt 2 := add_lt_add hz hdiff
        _ = r := by ring
    have hnS : n ∈ S := by
      rw [GaussianInt.mem_normBallFinset, GaussianInt.norm_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hn_norm.le 2
    exact Set.mem_biUnion hnS hzn
  have hupper_enn : (S.card : ENNReal) ≤ ENNReal.ofReal (Real.pi * (r + Real.sqrt 2) ^ 2) := by
    rw [← hvolU, ← complex_volume_ball_eq_ofReal (by positivity)]
    exact MeasureTheory.measure_mono hsub_upper
  have hlower_enn : ENNReal.ofReal (Real.pi * (r - Real.sqrt 2) ^ 2) ≤ (S.card : ENNReal) := by
    rw [← hvolU, ← complex_volume_ball_eq_ofReal (sub_nonneg.mpr hr)]
    exact MeasureTheory.measure_mono hsub_lower
  rw [← ENNReal.ofReal_natCast S.card] at hupper_enn hlower_enn
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hlower_enn,
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hupper_enn⟩

/-- Number of Gaussian integers `z` with `‖z‖ ≤ r` (`G(r)` in Section 2). -/
@[expose]
def gaussCircleCount (r : ℝ) : ℕ :=
  if 0 ≤ r then (GaussianInt.normBallFinset (r ^ 2)).card else 0

/-- **Gauss's circle lattice-point bound** (`arXiv:2410.01126`, Section 2, line 195):
for every `r ≥ √2`, `π (r - √2)^2 ≤ G(r) ≤ π (r + √2)^2`. -/
theorem gaussCircleCount_bounds {r : ℝ} (hr : Real.sqrt 2 ≤ r) :
    Real.pi * (r - Real.sqrt 2) ^ 2 ≤ (gaussCircleCount r : ℝ) ∧
      (gaussCircleCount r : ℝ) ≤ Real.pi * (r + Real.sqrt 2) ^ 2 := by
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg 2).trans hr
  have hcount :
      (gaussCircleCount r : ℝ) = ((GaussianInt.normBallFinset (r ^ 2)).card : ℝ) := by
    simp [gaussCircleCount, hr0]
  rw [hcount]
  exact normBallFinset_card_bounds hr

/-! ### Common helpers for Gaussian-integer polynomial families -/

private lemma mahlerMeasure_prod_X_sub_C {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    mahlerMeasure (∏ j ∈ s, (X - C (z j))) = ∏ j ∈ s, max 1 ‖z j‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mahlerMeasure_def]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, mahlerMeasure_def, mahlerMeasure_mul,
        mahlerMeasure_X_sub_C, ← mahlerMeasure_def, ih]

private lemma one_le_norm_of_ne_zero_gaussianInt {u : GaussianInt} (hu : u ≠ 0) :
    1 ≤ ‖(u : ℂ)‖ := by
  have hpos : (0 : ℤ) < u.norm := GaussianInt.norm_pos.mpr hu
  have h1 : (1 : ℝ) ≤ ‖(u : ℂ)‖ ^ 2 := by
    rw [← GaussianInt.norm_eq_norm_sq]
    exact_mod_cast (by omega : (1 : ℤ) ≤ u.norm)
  nlinarith [norm_nonneg (u : ℂ)]

private lemma one_le_norm_sub_gaussianInt {u v : GaussianInt} (huv : u ≠ v) :
    1 ≤ ‖(u : ℂ) - (v : ℂ)‖ := by
  have hsub : u - v ≠ 0 := sub_ne_zero.mpr huv
  rw [← GaussianInt.toComplex_sub]
  exact one_le_norm_of_ne_zero_gaussianInt hsub

private lemma sep_prod_scaled_gaussianInt_ge {n : ℕ} (hn : 2 ≤ n)
    {γ : Fin n → GaussianInt} (hinj : Function.Injective γ) {t : ℝ} (ht : 1 ≤ t) :
    t ≤ sep (∏ j : Fin n, (X - C ((t : ℂ) * (γ j : ℂ)))) := by
  set p : ℂ[X] := ∏ j : Fin n, (X - C ((t : ℂ) * (γ j : ℂ)))
  have ht0 : t ≠ 0 := by linarith
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  have hz_inj : Function.Injective (fun j : Fin n ↦ (t : ℂ) * (γ j : ℂ)) :=
    (mul_right_injective₀ htC).comp fun _ _ h ↦ hinj (GaussianInt.toComplex_inj.mp h)
  have hp_sep : p.Separable := Polynomial.separable_prod_X_sub_C_iff.mpr hz_inj
  have hp_deg : p.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic Finset.univ _ fun _ _ ↦ monic_X_sub_C _]
    simp_rw [natDegree_X_sub_C]
    simp
  have hp_card : 2 ≤ (p.rootSet ℂ).ncard := by
    have hsplits : (p.map (algebraMap ℂ ℂ)).Splits := IsAlgClosed.splits _
    rw [Set.ncard_eq_toFinset_card' (p.rootSet ℂ), Set.toFinset_card,
      Polynomial.card_rootSet_eq_natDegree hp_sep hsplits, hp_deg]
    exact hn
  have hroot : ∀ w : ℂ, p.IsRoot w ↔ ∃ j : Fin n, w = (t : ℂ) * (γ j : ℂ) := by
    intro w
    dsimp only [p]
    rw [IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero]
  rw [sep_def, Polynomial.le_rootSeparation_iff hp_card]
  intro w₁ w₂ hw₁ hw₂ hne
  obtain ⟨j₁, rfl⟩ := (hroot w₁).mp hw₁
  obtain ⟨j₂, rfl⟩ := (hroot w₂).mp hw₂
  have hjk : j₁ ≠ j₂ := fun h ↦ hne (by rw [h])
  have hdiff : 1 ≤ ‖(γ j₁ : ℂ) - (γ j₂ : ℂ)‖ :=
    one_le_norm_sub_gaussianInt fun h ↦ hjk (hinj h)
  rw [show (t : ℂ) * (γ j₁ : ℂ) - (t : ℂ) * (γ j₂ : ℂ) =
    (t : ℂ) * ((γ j₁ : ℂ) - (γ j₂ : ℂ)) by ring, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_right (by linarith) hdiff

private lemma max_one_norm_scaled_le {z : GaussianInt} (hz : z ≠ 0) {R t : ℝ} (ht : 1 ≤ t)
    (hR : ‖(z : ℂ)‖ ≤ R) : max 1 ‖(t : ℂ) * (z : ℂ)‖ ≤ t * R := by
  have ht0 : 0 ≤ t := by linarith
  have h1 : 1 ≤ ‖(z : ℂ)‖ := one_le_norm_of_ne_zero_gaussianInt hz
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
  have hge1 : 1 ≤ t * ‖(z : ℂ)‖ := by
    calc
      (1 : ℝ) ≤ t := ht
      _ = t * 1 := (mul_one t).symm
      _ ≤ t * ‖(z : ℂ)‖ := mul_le_mul_of_nonneg_left h1 ht0
  rw [max_eq_right hge1]
  exact mul_le_mul_of_nonneg_left hR ht0

private lemma sep_ge_of_mahler_le_pow {p : ℂ[X]} {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 0 < m)
    (hM : mahlerMeasure p ≤ (c * sep p) ^ m) :
    (1 / c) * mahlerMeasure p ^ (1 / (m : ℝ)) ≤ sep p := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsep0 : 0 ≤ sep p := Polynomial.rootSeparation_nonneg _
  have hrpow : mahlerMeasure p ^ (1 / (m : ℝ)) ≤ ((c * sep p) ^ m) ^ (1 / (m : ℝ)) :=
    Real.rpow_le_rpow (Polynomial.mahlerMeasure_nonneg _) hM (by positivity)
  have hrpow_rhs : ((c * sep p) ^ m) ^ (1 / (m : ℝ)) = c * sep p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hc.le hsep0),
      mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  rw [hrpow_rhs] at hrpow
  calc
    (1 / c) * mahlerMeasure p ^ (1 / (m : ℝ)) ≤ (1 / c) * (c * sep p) :=
      mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = sep p := by field_simp [hc.ne']

/-! ### Complex optimality family `f_t` (Section 2, lines 197–202) -/

private lemma complex_radius_le {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt ((n : ℝ) / Real.pi) + Real.sqrt 2 ≤ 1.6 * Real.sqrt n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi : (1 / Real.pi : ℝ) ≤ 0.36 :=
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hsqrt_inv : Real.sqrt (1 / Real.pi) ≤ 0.6 := by
    have hsq : Real.sqrt (1 / Real.pi) ^ 2 ≤ (0.6 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have h1 : Real.sqrt ((n : ℝ) / Real.pi) = Real.sqrt n * Real.sqrt (1 / Real.pi) := by
    rw [div_eq_mul_one_div, Real.sqrt_mul (Nat.cast_nonneg n)]
  have h2 : Real.sqrt 2 ≤ Real.sqrt n := Real.sqrt_le_sqrt hnR
  have hmul : Real.sqrt n * Real.sqrt (1 / Real.pi) ≤ Real.sqrt n * 0.6 :=
    mul_le_mul_of_nonneg_left hsqrt_inv (Real.sqrt_nonneg n)
  rw [h1]
  linarith

private lemma exists_fin_inj_zero_in_finset {n : ℕ} (hn : 1 ≤ n)
    {S : Finset GaussianInt} (h0 : (0 : GaussianInt) ∈ S) (hcard : n ≤ S.card) :
    ∃ α : Fin n → GaussianInt,
      Function.Injective α ∧ α ⟨0, by omega⟩ = 0 ∧ ∀ j : Fin n, α j ∈ S := by
  have hS'_card : n - 1 ≤ (S.erase 0).card := by rw [Finset.card_erase_of_mem h0]; omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hS'_card
  let e : Fin (n - 1) ≃ T := (Finset.equivFinOfCardEq hT_card).symm
  let α : Fin n → GaussianInt := fun j ↦
    if h : j.val = 0 then 0 else (e ⟨j.val - 1, by omega⟩ : GaussianInt)
  have hα_zero : ∀ j : Fin n, j.val = 0 → α j = 0 := fun j hj ↦ by
    dsimp only [α]; exact dite_eq_left hj
  have hα_pos : ∀ j : Fin n, (hj : j.val ≠ 0) →
      α j = (e ⟨j.val - 1, by omega⟩ : GaussianInt) := fun j hj ↦ by
    dsimp only [α]; exact dite_eq_right hj
  have hα_mem_erase : ∀ j : Fin n, j.val ≠ 0 → α j ∈ S.erase 0 := fun j hj ↦ by
    rw [hα_pos j hj]; exact hT_sub (e ⟨j.val - 1, by omega⟩).2
  refine ⟨α, ?_, hα_zero ⟨0, by omega⟩ rfl, fun j ↦ ?_⟩
  · intro j k hjk
    by_cases hj : j.val = 0 <;> by_cases hk : k.val = 0
    · exact Fin.ext (by omega)
    · rw [hα_zero j hj] at hjk
      exact absurd (hjk ▸ hα_mem_erase k hk) (Finset.notMem_erase 0 S)
    · rw [hα_zero k hk] at hjk
      exact absurd (hjk.symm ▸ hα_mem_erase j hj) (Finset.notMem_erase 0 S)
    · rw [hα_pos j hj, hα_pos k hk] at hjk
      have heq : e ⟨j.val - 1, by omega⟩ = e ⟨k.val - 1, by omega⟩ := Subtype.ext hjk
      have hidx : j.val - 1 = k.val - 1 := congrArg Fin.val (e.injective heq)
      exact Fin.ext (by omega)
  · by_cases hj : j.val = 0
    · rw [hα_zero j hj]; exact h0
    · exact Finset.erase_subset 0 S (hα_mem_erase j hj)

private lemma complex_family_of_param {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    (hR_le : R ≤ 1.6 * Real.sqrt n) {α : Fin n → GaussianInt} (hα_inj : Function.Injective α)
    (hα_0 : α ⟨0, by omega⟩ = 0) (hα_norm : ∀ j : Fin n, ‖(α j : ℂ)‖ ≤ R) (t : ℝ) (ht : 1 ≤ t) :
    let f_t : ℂ[X] := ∏ j : Fin n, (X - C ((t : ℂ) * (α j : ℂ)))
    f_t.Monic ∧ f_t.Separable ∧ f_t.natDegree = n ∧
      mahlerMeasure f_t ≤ (1.6 * sep f_t * Real.sqrt n) ^ (n - 1) ∧
      (1 / (1.6 * Real.sqrt n)) * mahlerMeasure f_t ^ (1 / ((n : ℝ) - 1)) ≤ sep f_t := by
  dsimp only
  set f_t : ℂ[X] := ∏ j : Fin n, (X - C ((t : ℂ) * (α j : ℂ)))
  have ht0 : 0 ≤ t := by linarith
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hz_inj : Function.Injective (fun j : Fin n ↦ (t : ℂ) * (α j : ℂ)) :=
    (mul_right_injective₀ htC).comp fun _ _ h ↦ hα_inj (GaussianInt.toComplex_inj.mp h)
  have hf_monic : f_t.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hf_sep : f_t.Separable := Polynomial.separable_prod_X_sub_C_iff.mpr hz_inj
  have hf_deg : f_t.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic Finset.univ _ fun _ _ ↦ monic_X_sub_C _]
    simp_rw [natDegree_X_sub_C]; simp
  have hsep_ge : t ≤ sep f_t := sep_prod_scaled_gaussianInt_ge hn hα_inj ht
  let j0 : Fin n := ⟨0, by omega⟩
  have hM_le_tR : mahlerMeasure f_t ≤ (t * R) ^ (n - 1) := by
    rw [mahlerMeasure_prod_X_sub_C Finset.univ _,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
    have hj0_term : max 1 ‖(t : ℂ) * (α j0 : ℂ)‖ = 1 := by
      change max 1 ‖(t : ℂ) * (α ⟨0, by omega⟩ : ℂ)‖ = 1
      rw [hα_0]; simp
    rw [hj0_term, one_mul]
    have hprod_le : (∏ j ∈ Finset.univ.erase j0, max 1 ‖(t : ℂ) * (α j : ℂ)‖) ≤
        ∏ _j ∈ Finset.univ.erase j0, (t * R) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦
        max_one_norm_scaled_le (fun h ↦ (Finset.mem_erase.mp hj).1 (hα_inj (h.trans hα_0.symm)))
          ht (hα_norm j)
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ,
      Fintype.card_fin] at hprod_le
    exact hprod_le
  have htR_le : t * R ≤ 1.6 * sep f_t * Real.sqrt n := by
    calc
      t * R ≤ t * (1.6 * Real.sqrt n) := mul_le_mul_of_nonneg_left hR_le ht0
      _ ≤ sep f_t * (1.6 * Real.sqrt n) := mul_le_mul_of_nonneg_right hsep_ge (by positivity)
      _ = 1.6 * sep f_t * Real.sqrt n := by ring
  have hM_le : mahlerMeasure f_t ≤ (1.6 * sep f_t * Real.sqrt n) ^ (n - 1) :=
    hM_le_tR.trans (pow_le_pow_left₀ (mul_nonneg ht0 hR) htR_le (n - 1))
  have hC_pos : 0 < 1.6 * Real.sqrt n := by
    have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hsep_lower :
      (1 / (1.6 * Real.sqrt n)) * mahlerMeasure f_t ^ (1 / ((n : ℝ) - 1)) ≤ sep f_t := by
    have hpow := sep_ge_of_mahler_le_pow hC_pos (by omega : 0 < n - 1)
      (by
        rw [show 1.6 * Real.sqrt n * sep f_t = 1.6 * sep f_t * Real.sqrt n by ring]
        exact hM_le)
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hpow
    exact hpow
  exact ⟨hf_monic, hf_sep, hf_deg, hM_le, hsep_lower⟩

/-- **Complex optimality family `f_t`** (`arXiv:2410.01126`, Section 2, lines 197–202):
for every `n ≥ 2`, there exist `n` distinct Gaussian integers `α` with `α 0 = 0` and
`‖α j‖ ≤ √(n / π) + √2` such that for every `t ≥ 1`, `f_t(X) = ∏ (X - t α_j) ∈ ℂ[X]` is monic,
separable, of degree `n`, and satisfies `M(f_t) ≤ (1.6 * sep(f_t) * √n)^(n - 1)` and
`(1 / (1.6 * √n)) * M(f_t)^(1/(n - 1)) ≤ sep(f_t)`. -/
theorem exists_optimalExponent_complex_family {n : ℕ} (hn : 2 ≤ n) :
    ∃ α : Fin n → GaussianInt,
      Function.Injective α ∧
      α ⟨0, by omega⟩ = 0 ∧
      (∀ j : Fin n, ‖(α j : ℂ)‖ ≤ Real.sqrt ((n : ℝ) / Real.pi) + Real.sqrt 2) ∧
      ∀ t : ℝ, 1 ≤ t →
        let f_t : ℂ[X] := ∏ j : Fin n, (X - C ((t : ℂ) * (α j : ℂ)))
        f_t.Monic ∧ f_t.Separable ∧ f_t.natDegree = n ∧
          mahlerMeasure f_t ≤ (1.6 * sep f_t * Real.sqrt n) ^ (n - 1) ∧
          (1 / (1.6 * Real.sqrt n)) * mahlerMeasure f_t ^ (1 / ((n : ℝ) - 1)) ≤ sep f_t := by
  classical
  set R : ℝ := Real.sqrt ((n : ℝ) / Real.pi) + Real.sqrt 2
  have hR_ge : Real.sqrt 2 ≤ R := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hR_nonneg : 0 ≤ R := (Real.sqrt_nonneg 2).trans hR_ge
  have hgauss := (normBallFinset_card_bounds hR_ge).1
  have hpi_sq : Real.pi * (R - Real.sqrt 2) ^ 2 = (n : ℝ) := by
    have hdiff : R - Real.sqrt 2 = Real.sqrt ((n : ℝ) / Real.pi) := by simp [R]
    rw [hdiff, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg n) Real.pi_pos.le),
      mul_div_cancel₀ _ Real.pi_pos.ne']
  rw [hpi_sq] at hgauss
  set S : Finset GaussianInt := GaussianInt.normBallFinset (R ^ 2)
  have hn_le_S : n ≤ S.card := by exact_mod_cast hgauss
  have h0_mem : (0 : GaussianInt) ∈ S := GaussianInt.zero_mem_normBallFinset (sq_nonneg R)
  obtain ⟨α, hα_inj, hα_0, hα_mem_S⟩ :=
    exists_fin_inj_zero_in_finset (by omega : 1 ≤ n) h0_mem hn_le_S
  have hα_norm : ∀ j : Fin n, ‖(α j : ℂ)‖ ≤ R := by
    intro j
    have hsq : ‖(α j : ℂ)‖ ^ 2 ≤ R ^ 2 := by
      rw [← GaussianInt.norm_eq_norm_sq]
      exact GaussianInt.mem_normBallFinset.mp (hα_mem_S j)
    exact le_of_sq_le_sq hsq hR_nonneg
  exact ⟨α, hα_inj, hα_0, hα_norm, fun t ht ↦
    complex_family_of_param hn hR_nonneg (complex_radius_le hn) hα_inj hα_0 hα_norm t ht⟩

/-! ### Real optimality family `g_t` (Section 2, lines 204–212) -/

private lemma real_radius_le {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt ((n + 1 : ℝ) / Real.pi) + Real.sqrt 2 ≤ 1.7 * Real.sqrt n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hratio : ((n : ℝ) + 1) / Real.pi ≤ 0.49 * (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ 0.49 * (2 * Real.pi) := by linarith [Real.pi_gt_d4]
    have hpi : 3 / (2 * Real.pi) ≤ 0.49 := (div_le_iff₀ (by positivity)).mpr h3
    have hn1 : (n : ℝ) + 1 ≤ (3 / 2 : ℝ) * n := by linarith
    calc
      ((n : ℝ) + 1) / Real.pi ≤ ((3 / 2 : ℝ) * n) / Real.pi :=
        div_le_div_of_nonneg_right hn1 Real.pi_pos.le
      _ = (3 / (2 * Real.pi)) * n := by ring
      _ ≤ 0.49 * n := mul_le_mul_of_nonneg_right hpi (Nat.cast_nonneg n)
  have hsqrt1 : Real.sqrt (((n : ℝ) + 1) / Real.pi) ≤ 0.7 * Real.sqrt n := by
    calc
      Real.sqrt (((n : ℝ) + 1) / Real.pi) ≤ Real.sqrt (0.49 * n) := Real.sqrt_le_sqrt hratio
      _ = Real.sqrt 0.49 * Real.sqrt n := Real.sqrt_mul (by norm_num) n
      _ = 0.7 * Real.sqrt n := by
        rw [show (0.49 : ℝ) = 0.7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt2 : Real.sqrt 2 ≤ Real.sqrt n := Real.sqrt_le_sqrt hnR
  linarith

private lemma exists_star_closed_gaussianInt_subset {n : ℕ} (hn : 2 ≤ n)
    {R : ℝ} (hR : Real.sqrt 2 ≤ R) {S : Finset GaussianInt}
    (hS_def : S = (GaussianInt.normBallFinset (R ^ 2)).erase 0) (hn_le : n ≤ S.card) :
    ∃ T : Finset GaussianInt,
      T ⊆ S ∧ T.card = n ∧ (⟨0, 1⟩ : GaussianInt) ∈ T ∧ ∀ z ∈ T, star z ∈ T := by
  have hR_sq : (1 : ℝ) ≤ R ^ 2 := by
    have h2 : (2 : ℝ) ≤ R ^ 2 := by
      calc
        (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hR 2
    linarith
  have hmem1 : ∀ {z : GaussianInt}, z ≠ 0 → z.norm = 1 → z ∈ S := fun hz hnorm ↦ by
    rw [hS_def, Finset.mem_erase, GaussianInt.mem_normBallFinset]
    exact ⟨hz, by rw [hnorm]; exact_mod_cast hR_sq⟩
  have hi_mem : (⟨0, 1⟩ : GaussianInt) ∈ S := hmem1 (by decide) (by simp [Zsqrtd.norm_def])
  have hmi_mem : (⟨0, -1⟩ : GaussianInt) ∈ S := hmem1 (by decide) (by simp [Zsqrtd.norm_def])
  have h1_mem : (⟨1, 0⟩ : GaussianInt) ∈ S := hmem1 (by decide) (by simp [Zsqrtd.norm_def])
  have hS_star : ∀ z ∈ S, star z ∈ S := by
    intro z hz
    rw [hS_def, Finset.mem_erase, GaussianInt.mem_normBallFinset] at hz ⊢
    exact ⟨fun h ↦ hz.1 (by simpa [h] using (star_star z).symm),
      by rw [Zsqrtd.norm_conj]; exact hz.2⟩
  let seed : Finset GaussianInt :=
    if n % 2 = 0 then {⟨0, 1⟩, ⟨0, -1⟩} else {⟨1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩}
  have hseed : seed ⊆ S ∧ (⟨0, 1⟩ : GaussianInt) ∈ seed ∧ (∀ z ∈ seed, star z ∈ seed) ∧
      seed.card ≤ n ∧ (n - seed.card) % 2 = 0 := by
    by_cases hpar : n % 2 = 0
    · have hseed_eq : seed = {⟨0, 1⟩, ⟨0, -1⟩} :=
        ite_eq_left_iff.mpr fun h ↦ absurd hpar h
      rw [hseed_eq]
      refine ⟨fun z hz ↦ ?_, by simp, fun z hz ↦ ?_, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> [right; left] <;> simp
      · rw [Finset.card_pair (by decide)]; exact hn
      · rw [Finset.card_pair (by decide)]; omega
    · have hseed_eq : seed = {⟨1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩} :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hpar
      rw [hseed_eq]
      refine ⟨fun z hz ↦ ?_, by simp, fun z hz ↦ ?_, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl
        · left; simp
        · right; right; simp
        · right; left; simp
      · rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]; omega
      · rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]; omega
  rcases hseed with ⟨hseed_sub, hseed_i, hseed_star, hseed_le, hseed_mod⟩
  set k : ℕ := (n - seed.card) / 2
  have hk_eq : seed.card + 2 * k = n := by omega
  set S' : Finset GaussianInt := S \ seed
  have hS'_card : 2 * k ≤ S'.card := by rw [Finset.card_sdiff_of_subset hseed_sub]; omega
  have hS'_star : ∀ z ∈ S', star z ∈ S' := fun z hz ↦ by
    rw [Finset.mem_sdiff] at hz ⊢
    exact ⟨hS_star z hz.1, fun h ↦ hz.2 (by simpa [star_star] using hseed_star (star z) h)⟩
  set S_R : Finset GaussianInt := S'.filter (fun z ↦ z.im = 0)
  set S_pos : Finset GaussianInt := S'.filter (fun z ↦ 0 < z.im)
  set S_neg : Finset GaussianInt := S'.filter (fun z ↦ z.im < 0)
  have hS_neg_eq : S_neg = S_pos.image star := by
    ext z; simp only [S_neg, S_pos, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hz, him⟩
      exact ⟨star z, ⟨hS'_star z hz, by simpa using neg_pos.mpr him⟩, star_star z⟩
    · rintro ⟨w, ⟨hw, hwim⟩, rfl⟩; exact ⟨hS'_star w hw, by simpa using neg_neg_of_pos hwim⟩
  have hS_neg_card : S_neg.card = S_pos.card := by
    rw [hS_neg_eq, Finset.card_image_of_injective _ star_injective]
  have hdisj_pn : Disjoint S_pos S_neg := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    simp only [S_pos, S_neg, Finset.mem_filter] at hz1 hz2; omega
  have hdisj_rp : Disjoint S_R (S_pos ∪ S_neg) := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    simp only [S_R, S_pos, S_neg, Finset.mem_union, Finset.mem_filter] at hz1 hz2
    rcases hz2 with ⟨_, hp⟩ | ⟨_, hn'⟩ <;> omega
  have hS'_eq : S_R ∪ (S_pos ∪ S_neg) = S' := by
    ext z; simp only [S_R, S_pos, S_neg, Finset.mem_union, Finset.mem_filter]
    refine ⟨by rintro (⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz, fun hz ↦ ?_⟩
    rcases lt_trichotomy z.im 0 with him | him | him
    · exact Or.inr (Or.inr ⟨hz, him⟩)
    · exact Or.inl ⟨hz, him⟩
    · exact Or.inr (Or.inl ⟨hz, him⟩)
  have hS'_part : S_R.card + 2 * S_pos.card = S'.card := by
    rw [← hS'_eq, Finset.card_union_of_disjoint hdisj_rp,
      Finset.card_union_of_disjoint hdisj_pn, hS_neg_card]; omega
  set m : ℕ := min k S_pos.card
  set r : ℕ := 2 * (k - m)
  have hr_le_R : r ≤ S_R.card := by
    rcases le_total k S_pos.card with hle | hle
    · have hm_eq : m = k := min_eq_left hle; dsimp only [r]; rw [hm_eq]; omega
    · have hm_eq : m = S_pos.card := min_eq_right hle; dsimp only [r]; rw [hm_eq]; omega
  obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq (min_le_right k S_pos.card)
  obtain ⟨Q, hQ_sub, hQ_card⟩ := Finset.exists_subset_card_eq hr_le_R
  have hPstar_sub_neg : P.image star ⊆ S_neg := by
    rw [hS_neg_eq]; exact Finset.image_subset_image hP_sub
  have hdisj_PP : Disjoint P (P.image star) := hdisj_pn.mono hP_sub hPstar_sub_neg
  have hdisj_QPP : Disjoint Q (P ∪ P.image star) :=
    hdisj_rp.mono hQ_sub (Finset.union_subset (hP_sub.trans Finset.subset_union_left)
      (hPstar_sub_neg.trans Finset.subset_union_right))
  have hQPP_sub_S' : Q ∪ (P ∪ P.image star) ⊆ S' :=
    Finset.union_subset (hQ_sub.trans (Finset.filter_subset _ _))
      (Finset.union_subset (hP_sub.trans (Finset.filter_subset _ _))
        (hPstar_sub_neg.trans (Finset.filter_subset _ _)))
  have hdisj_seed : Disjoint seed (Q ∪ (P ∪ P.image star)) :=
    Finset.disjoint_left.mpr fun _ hzs hzrest ↦ (Finset.mem_sdiff.mp (hQPP_sub_S' hzrest)).2 hzs
  refine ⟨seed ∪ (Q ∪ (P ∪ P.image star)),
    Finset.union_subset hseed_sub (hQPP_sub_S'.trans Finset.sdiff_subset), ?_,
    Finset.mem_union_left _ hseed_i, fun z hz ↦ ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj_seed, Finset.card_union_of_disjoint hdisj_QPP,
      Finset.card_union_of_disjoint hdisj_PP, Finset.card_image_of_injective _ star_injective,
      hQ_card, hP_card]; omega
  · simp only [Finset.mem_union] at hz
    rcases hz with hz | hz | hz | hz
    · exact Finset.mem_union_left _ (hseed_star z hz)
    · have hzR := hQ_sub hz; simp only [S_R, Finset.mem_filter] at hzR
      rw [show star z = z from by rw [Zsqrtd.ext_iff]; simp [hzR.2]]
      exact Finset.mem_union_right _ (Finset.mem_union_left _ hz)
    · exact Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)))
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      rw [star_star]
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ hw))

private lemma exists_star_closed_gaussianInt_inj {n : ℕ} (hn : 2 ≤ n)
    {R : ℝ} (hR : Real.sqrt 2 ≤ R) {S : Finset GaussianInt}
    (hS_def : S = (GaussianInt.normBallFinset (R ^ 2)).erase 0) (hn_le : n ≤ S.card) :
    ∃ (β : Fin n → GaussianInt) (σ : Equiv.Perm (Fin n)),
      Function.Injective β ∧ (∀ j : Fin n, β j ∈ S) ∧
      (∃ ji : Fin n, β ji = ⟨0, 1⟩) ∧ (∀ j : Fin n, β (σ j) = star (β j)) := by
  obtain ⟨T, hT_sub, hT_card, hi_mem, hT_star⟩ :=
    exists_star_closed_gaussianInt_subset hn hR hS_def hn_le
  let e : Fin n ≃ T := (Finset.equivFinOfCardEq hT_card).symm
  let starEquiv : Equiv.Perm T :=
    { toFun := fun z ↦ ⟨star z.1, hT_star z.1 z.2⟩
      invFun := fun z ↦ ⟨star z.1, hT_star z.1 z.2⟩
      left_inv := fun z ↦ Subtype.ext (star_star z.1)
      right_inv := fun z ↦ Subtype.ext (star_star z.1) }
  refine ⟨fun j ↦ (e j : GaussianInt), (e.trans starEquiv).trans e.symm,
    Subtype.coe_injective.comp e.injective, fun j ↦ hT_sub (e j).2,
    ⟨e.symm ⟨⟨0, 1⟩, hi_mem⟩, congrArg Subtype.val (e.apply_symm_apply ⟨⟨0, 1⟩, hi_mem⟩)⟩,
    fun j ↦ ?_⟩
  change (e (e.symm (starEquiv (e j))) : GaussianInt) = star (e j : GaussianInt)
  exact congrArg Subtype.val (e.apply_symm_apply (starEquiv (e j)))

private lemma real_family_of_param {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    (hR_le : R ≤ 1.7 * Real.sqrt n) {β : Fin n → GaussianInt}
    (hβ_inj : Function.Injective β) (hβ_ne : ∀ j : Fin n, β j ≠ 0)
    (hβ_norm : ∀ j : Fin n, ‖(β j : ℂ)‖ ≤ R)
    {σ : Equiv.Perm (Fin n)} (hσ : ∀ j : Fin n, β (σ j) = star (β j))
    (hji : ∃ j : Fin n, (β j : ℂ).im ≠ 0 ∧ ∀ k : Fin n, ‖(β j : ℂ)‖ ≤ ‖(β k : ℂ)‖)
    (t : ℝ) (ht : 1 ≤ t) :
    ∃ g_t : ℝ[X],
      g_t.map (algebraMap ℝ ℂ) = ∏ j : Fin n, (X - C ((t : ℂ) * (β j : ℂ))) ∧
      g_t.Monic ∧ g_t.Separable ∧ g_t.natDegree = n ∧
      (∃ z ∈ (g_t.map (algebraMap ℝ ℂ)).rootSet ℂ,
        z.im ≠ 0 ∧ ∀ w ∈ (g_t.map (algebraMap ℝ ℂ)).rootSet ℂ, ‖z‖ ≤ ‖w‖) ∧
      mahlerMeasure (g_t.map (algebraMap ℝ ℂ)) ≤
        (1.7 * Real.sqrt n * sep (g_t.map (algebraMap ℝ ℂ))) ^ n ∧
      (1 / (1.7 * Real.sqrt n)) *
          mahlerMeasure (g_t.map (algebraMap ℝ ℂ)) ^ (1 / (n : ℝ)) ≤
        sep (g_t.map (algebraMap ℝ ℂ)) := by
  set pC : ℂ[X] := ∏ j : Fin n, (X - C ((t : ℂ) * (β j : ℂ)))
  have hpC_conj : pC.map (starRingEnd ℂ) = pC := by
    dsimp only [pC]; rw [Polynomial.map_prod]
    have hterm : ∀ j : Fin n,
        (X - C ((t : ℂ) * (β j : ℂ))).map (starRingEnd ℂ) =
          X - C ((t : ℂ) * (β (σ j) : ℂ)) := fun j ↦ by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_mul,
        Complex.conj_ofReal, ← GaussianInt.toComplex_star, ← hσ j]
    simp_rw [hterm]; exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  have hcoeff_im : ∀ k : ℕ, (pC.coeff k).im = 0 := fun k ↦ by
    rw [← Complex.conj_eq_iff_im, ← Polynomial.coeff_map, hpC_conj]
  let g_t : ℝ[X] := ∑ k ∈ Finset.range (pC.natDegree + 1), C (pC.coeff k).re * X ^ k
  have hg_map : g_t.map (algebraMap ℝ ℂ) = pC := by
    dsimp only [g_t]; rw [Polynomial.map_sum]
    simp_rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Complex.coe_algebraMap]
    simp_rw [fun k : ℕ ↦
      (Complex.ext rfl (hcoeff_im k).symm : ((pC.coeff k).re : ℂ) = pC.coeff k)]
    exact (Polynomial.as_sum_range_C_mul_X_pow pC).symm
  have ht0 : 0 ≤ t := by linarith
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hz_inj : Function.Injective (fun j : Fin n ↦ (t : ℂ) * (β j : ℂ)) :=
    (mul_right_injective₀ htC).comp fun _ _ h ↦ hβ_inj (GaussianInt.toComplex_inj.mp h)
  have hpC_monic : pC.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hpC_ne : pC ≠ 0 := hpC_monic.ne_zero
  have hpC_deg : pC.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic Finset.univ _ fun _ _ ↦ monic_X_sub_C _]
    simp_rw [natDegree_X_sub_C]; simp
  have hroot_pC : ∀ w : ℂ, w ∈ pC.rootSet ℂ ↔ ∃ k : Fin n, w = (t : ℂ) * (β k : ℂ) := by
    intro w
    rw [mem_rootSet_of_ne hpC_ne, aeval_def, Algebra.algebraMap_self, eval₂_id]
    dsimp only [pC]; rw [eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero]
  obtain ⟨ji, hji_im, hji_min⟩ := hji
  have hmin_root : ∃ z ∈ pC.rootSet ℂ, z.im ≠ 0 ∧ ∀ w ∈ pC.rootSet ℂ, ‖z‖ ≤ ‖w‖ := by
    refine ⟨(t : ℂ) * (β ji : ℂ), (hroot_pC _).mpr ⟨ji, rfl⟩, ?_, fun w hw ↦ ?_⟩
    · rw [show ((t : ℂ) * (β ji : ℂ)).im = t * (β ji : ℂ).im by simp]
      exact mul_ne_zero (by linarith) hji_im
    · obtain ⟨k, rfl⟩ := (hroot_pC w).mp hw
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_left (hji_min k) ht0
  have hsep_ge : t ≤ sep pC := sep_prod_scaled_gaussianInt_ge hn hβ_inj ht
  have hM_le_tR : mahlerMeasure pC ≤ (t * R) ^ n := by
    rw [mahlerMeasure_prod_X_sub_C Finset.univ _]
    have hprod_le : (∏ j : Fin n, max 1 ‖(t : ℂ) * (β j : ℂ)‖) ≤ ∏ _j : Fin n, (t * R) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
        max_one_norm_scaled_le (hβ_ne j) ht (hβ_norm j)
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod_le
  have htR_le : t * R ≤ 1.7 * Real.sqrt n * sep pC := by
    calc
      t * R ≤ t * (1.7 * Real.sqrt n) := mul_le_mul_of_nonneg_left hR_le ht0
      _ ≤ sep pC * (1.7 * Real.sqrt n) := mul_le_mul_of_nonneg_right hsep_ge (by positivity)
      _ = 1.7 * Real.sqrt n * sep pC := by ring
  have hM_le : mahlerMeasure pC ≤ (1.7 * Real.sqrt n * sep pC) ^ n :=
    hM_le_tR.trans (pow_le_pow_left₀ (mul_nonneg ht0 hR) htR_le n)
  have hC_pos : 0 < 1.7 * Real.sqrt n := by
    have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
    positivity
  refine ⟨g_t, hg_map, Polynomial.monic_map_iff.mp (hg_map ▸ hpC_monic),
    (separable_map (algebraMap ℝ ℂ)).mp
      (hg_map ▸ Polynomial.separable_prod_X_sub_C_iff.mpr hz_inj),
    by rw [← natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hg_map, hpC_deg],
    by simpa only [hg_map] using hmin_root, by simpa only [hg_map] using hM_le, ?_⟩
  simpa only [hg_map] using sep_ge_of_mahler_le_pow hC_pos (by omega : 0 < n) hM_le

/-- **Real nonreal-minimum-modulus optimality family `g_t`** (`arXiv:2410.01126`, Section 2,
lines 204–212): for every `n ≥ 2`, there exist `n` distinct nonzero Gaussian integers `β` with
`‖β j‖ ≤ √((n + 1) / π) + √2`, closed under complex conjugation, and attaining minimum modulus
at a nonreal element, such that for every `t ≥ 1`, `g_t(X) = ∏ (X - t β_j) ∈ ℝ[X]` is monic,
separable, of degree `n`, has a nonreal root of minimum absolute value, and satisfies
`M(g_t) ≤ (1.7 * √n * sep(g_t))^n` and `(1 / (1.7 * √n)) * M(g_t)^(1/n) ≤ sep(g_t)`. -/
theorem exists_optimalExponent_real_family {n : ℕ} (hn : 2 ≤ n) :
    ∃ β : Fin n → GaussianInt,
      Function.Injective β ∧
      (∀ j : Fin n, 0 < ‖(β j : ℂ)‖ ∧
        ‖(β j : ℂ)‖ ≤ Real.sqrt ((n + 1 : ℝ) / Real.pi) + Real.sqrt 2) ∧
      (∀ z ∈ Set.range (fun j : Fin n ↦ (β j : ℂ)),
        star z ∈ Set.range (fun j : Fin n ↦ (β j : ℂ))) ∧
      (∃ j : Fin n, (β j : ℂ).im ≠ 0 ∧ ∀ k : Fin n, ‖(β j : ℂ)‖ ≤ ‖(β k : ℂ)‖) ∧
      ∀ t : ℝ, 1 ≤ t →
        ∃ g_t : ℝ[X],
          g_t.map (algebraMap ℝ ℂ) = ∏ j : Fin n, (X - C ((t : ℂ) * (β j : ℂ))) ∧
          g_t.Monic ∧ g_t.Separable ∧ g_t.natDegree = n ∧
          (∃ z ∈ (g_t.map (algebraMap ℝ ℂ)).rootSet ℂ,
            z.im ≠ 0 ∧ ∀ w ∈ (g_t.map (algebraMap ℝ ℂ)).rootSet ℂ, ‖z‖ ≤ ‖w‖) ∧
          mahlerMeasure (g_t.map (algebraMap ℝ ℂ)) ≤
            (1.7 * Real.sqrt n * sep (g_t.map (algebraMap ℝ ℂ))) ^ n ∧
          (1 / (1.7 * Real.sqrt n)) *
              mahlerMeasure (g_t.map (algebraMap ℝ ℂ)) ^ (1 / (n : ℝ)) ≤
            sep (g_t.map (algebraMap ℝ ℂ)) := by
  classical
  set R : ℝ := Real.sqrt ((n + 1 : ℝ) / Real.pi) + Real.sqrt 2
  have hR_ge : Real.sqrt 2 ≤ R := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hR_nonneg : 0 ≤ R := (Real.sqrt_nonneg 2).trans hR_ge
  have hgauss := (normBallFinset_card_bounds hR_ge).1
  have hpi_sq : Real.pi * (R - Real.sqrt 2) ^ 2 = (n + 1 : ℝ) := by
    have hdiff : R - Real.sqrt 2 = Real.sqrt ((n + 1 : ℝ) / Real.pi) := by simp [R]
    rw [hdiff, Real.sq_sqrt (div_nonneg (by positivity) Real.pi_pos.le),
      mul_div_cancel₀ _ Real.pi_pos.ne']
  rw [hpi_sq] at hgauss
  set B : Finset GaussianInt := GaussianInt.normBallFinset (R ^ 2)
  set S : Finset GaussianInt := B.erase 0
  have hn1_le_B : n + 1 ≤ B.card := by exact_mod_cast hgauss
  have h0_mem : (0 : GaussianInt) ∈ B := GaussianInt.zero_mem_normBallFinset (sq_nonneg R)
  have hn_le_S : n ≤ S.card := by
    rw [Finset.card_erase_of_mem h0_mem]
    omega
  obtain ⟨β, σ, hβ_inj, hβ_mem_S, ⟨ji, hji_eq⟩, hσ⟩ :=
    exists_star_closed_gaussianInt_inj hn hR_ge rfl hn_le_S
  have hβ_ne : ∀ j : Fin n, β j ≠ 0 := fun j ↦ (Finset.mem_erase.mp (hβ_mem_S j)).1
  have hβ_norm_le : ∀ j : Fin n, ‖(β j : ℂ)‖ ≤ R := by
    intro j
    have hsq : ‖(β j : ℂ)‖ ^ 2 ≤ R ^ 2 := by
      rw [← GaussianInt.norm_eq_norm_sq]
      exact GaussianInt.mem_normBallFinset.mp (Finset.erase_subset 0 B (hβ_mem_S j))
    exact le_of_sq_le_sq hsq hR_nonneg
  have hβ_bounds : ∀ j : Fin n, 0 < ‖(β j : ℂ)‖ ∧ ‖(β j : ℂ)‖ ≤ R := fun j ↦
    ⟨lt_of_lt_of_le (by norm_num) (one_le_norm_of_ne_zero_gaussianInt (hβ_ne j)),
      hβ_norm_le j⟩
  have hβ_star_range :
      ∀ z ∈ Set.range (fun j : Fin n ↦ (β j : ℂ)),
        star z ∈ Set.range (fun j : Fin n ↦ (β j : ℂ)) := by
    rintro z ⟨j, rfl⟩
    refine ⟨σ j, ?_⟩
    dsimp only
    rw [hσ j, GaussianInt.toComplex_star]
    rfl
  have hβ_min_nonreal :
      ∃ j : Fin n, (β j : ℂ).im ≠ 0 ∧ ∀ k : Fin n, ‖(β j : ℂ)‖ ≤ ‖(β k : ℂ)‖ := by
    refine ⟨ji, ?_, ?_⟩
    · rw [hji_eq]
      simp [GaussianInt.toComplex_def']
    · intro k
      have h1 : ‖(β ji : ℂ)‖ = 1 := by
        rw [hji_eq]
        simp [GaussianInt.toComplex_def']
      rw [h1]
      exact one_le_norm_of_ne_zero_gaussianInt (hβ_ne k)
  exact ⟨β, hβ_inj, hβ_bounds, hβ_star_range, hβ_min_nonreal, fun t ht ↦
    real_family_of_param hn hR_nonneg (real_radius_le hn) hβ_inj hβ_ne hβ_norm_le hσ
      hβ_min_nonreal t ht⟩

end Papers.arxiv_2410_01126

end
