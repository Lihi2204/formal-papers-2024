module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Ditkowski, Anne Le Blanc, Chi-Wang Shu,
   "Error Inhibiting Methods for Finite Elements", arXiv:2407.03338 (v1),
   https://arxiv.org/abs/2407.03338v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2407_03338.Defs
public import Papers.arxiv_2407_03338.PseudoFourier

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Symbol Taylor Expansions and Semi-Discrete Mode Evolution (`arXiv:2407.03338v1`)

Asymptotic symbol expansions, optimality characterization of
`c = -4 / 13`, semi-discrete periodic BFD time evolution `pseudoFourierModeSol` via the matrix
exponential, ODE uniqueness, exact eigenmode and two-mode decompositions, and
zero/conjugate-frequency symmetry for Adi Ditkowski, Anne Le Blanc, and Chi-Wang Shu,
*Error Inhibiting Methods for Finite Elements* (`arXiv:2407.03338v1`). All results are proved
under standard Lean axioms.

## Source correspondence

* `16_05_2024.tex` (`arXiv:2407.03338v1`, Appendix A):
  - Lines 1967–1980: `bfdSymbol1_taylor_isBigO`,
    `bfdSymbol2_taylor_isBigO`, `bfdSymbol1_sixth_order_at_optimal`, `bfdSymbol1_fifth_order_iff`.
  - Lines 1984–1991: `pseudoFourierModeSol`, `hasDerivAt_pseudoFourierModeSol`,
    `eq_pseudoFourierModeSol_of_hasDerivAt`, `pseudoFourierModeSol_eq_eigen_decomp`,
    `pseudoFourierModeSol_eq_modal_decomp`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Asymptotics Filter Matrix Set
open Real (cos sin sqrt)
open Complex (I)
open scoped Topology

namespace Papers.arxiv_2407_03338

/-! ### 1. Elementary Trigonometric Taylor Bounds & Symbol Expansions -/

section SymbolTaylor

private lemma pow_isBigO_pow_of_tendsto_zero {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l (𝓝 0)) {m n : ℕ} (hnm : n ≤ m) :
    (fun x ↦ f x ^ m) =O[l] (fun x ↦ f x ^ n) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hf.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with x hx
  have hx' : |f x| < 1 := by simpa [Real.dist_eq] using hx
  simp only [Real.norm_eq_abs, one_mul, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg _) hx'.le hnm

private lemma scale_div_hsq_isBigO {F : ℝ → ℝ} {k : ℕ} (ω : ℝ)
    (hF : F =O[𝓝 0] (fun x ↦ x ^ (k + 2))) :
    (fun h : ℝ ↦ (1 / h ^ 2) * F (h * ω)) =O[𝓝[≠] 0] (fun h ↦ h ^ k) := by
  have ht : Tendsto (fun h : ℝ ↦ h * ω) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hsc : (fun h : ℝ ↦ (h * ω) ^ (k + 2)) =O[𝓝[≠] 0] (fun h ↦ h ^ (k + 2)) :=
    ((isBigO_refl (fun h : ℝ ↦ h ^ (k + 2)) (𝓝[≠] 0)).const_mul_left (ω ^ (k + 2))).congr'
      (Eventually.of_forall fun h ↦ by ring) EventuallyEq.rfl
  refine ((isBigO_refl (fun h : ℝ ↦ 1 / h ^ 2) (𝓝[≠] 0)).mul
    ((hF.comp_tendsto ht).trans hsc)).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := hh
  rw [one_mul, show (1 / h ^ 2) * h ^ (k + 2) = h ^ k by rw [pow_add]; field_simp [hh0]]

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := fun x hx ↦ by
  have hant : AntitoneOn (fun y ↦ -f y) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun y _ ↦ (hd y).neg.continuousAt.continuousWithinAt)
      (fun y _ ↦ (hd y).neg.hasDerivWithinAt)
      (fun y hy ↦ by linarith [hpos y (interior_subset hy)])
  simpa only [h0, neg_zero, neg_nonpos] using hant (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx

private lemma trig_taylor_bounds_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (0 ≤ x - sin x) ∧ (0 ≤ cos x - (1 - x ^ 2 / 2)) ∧ (0 ≤ sin x - (x - x ^ 3 / 6)) ∧
    (0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - cos x) ∧
    (0 ≤ cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800)) := by
  have dp (n : ℕ) (c y : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ n / c) (n * y ^ (n - 1) / c) y :=
    (hasDerivAt_pow n y).div_const c
  have hid (y : ℝ) : HasDerivAt (fun t : ℝ ↦ t) 1 y := hasDerivAt_id y
  have h1 : ∀ y, 0 ≤ y → 0 ≤ y - sin y := nonneg_of_hasDerivAt_nonneg (by simp)
    (fun y ↦ (hid y).fun_sub (Real.hasDerivAt_sin y)) (fun y _ ↦ by linarith [Real.cos_le_one y])
  have h2 : ∀ y, 0 ≤ y → 0 ≤ cos y - (1 - y ^ 2 / 2) := nonneg_of_hasDerivAt_nonneg (by simp)
    (fun y ↦ (Real.hasDerivAt_cos y).fun_sub ((hasDerivAt_const y 1).fun_sub (dp 2 2 y)))
    (fun y hy ↦ by norm_num; linarith [h1 y hy])
  have h3 : ∀ y, 0 ≤ y → 0 ≤ sin y - (y - y ^ 3 / 6) := nonneg_of_hasDerivAt_nonneg (by simp)
    (fun y ↦ (Real.hasDerivAt_sin y).fun_sub ((hid y).fun_sub (dp 3 6 y)))
    (fun y hy ↦ by norm_num; linarith [h2 y hy])
  have h4 : ∀ y, 0 ≤ y → 0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24) - cos y :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun y ↦ (((hasDerivAt_const y 1).fun_sub (dp 2 2 y)).fun_add (dp 4 24 y)).fun_sub
        (Real.hasDerivAt_cos y)) (fun y hy ↦ by norm_num; linarith [h3 y hy])
  have h5 : ∀ y, 0 ≤ y → 0 ≤ (y - y ^ 3 / 6 + y ^ 5 / 120) - sin y :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun y ↦ (((hid y).fun_sub (dp 3 6 y)).fun_add (dp 5 120 y)).fun_sub
        (Real.hasDerivAt_sin y)) (fun y hy ↦ by norm_num; linarith [h4 y hy])
  have h6 : ∀ y, 0 ≤ y → 0 ≤ cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun y ↦ (Real.hasDerivAt_cos y).fun_sub ((((hasDerivAt_const y 1).fun_sub
        (dp 2 2 y)).fun_add (dp 4 24 y)).fun_sub (dp 6 720 y)))
      (fun y hy ↦ by norm_num; linarith [h5 y hy])
  have h7 : ∀ y, 0 ≤ y → 0 ≤ sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040) :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun y ↦ (Real.hasDerivAt_sin y).fun_sub ((((hid y).fun_sub
        (dp 3 6 y)).fun_add (dp 5 120 y)).fun_sub (dp 7 5040 y)))
      (fun y hy ↦ by norm_num; linarith [h6 y hy])
  have h8 : ∀ y, 0 ≤ y → 0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) - cos y :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun y ↦ (((((hasDerivAt_const y 1).fun_sub (dp 2 2 y)).fun_add
        (dp 4 24 y)).fun_sub (dp 6 720 y)).fun_add (dp 8 40320 y)).fun_sub
        (Real.hasDerivAt_cos y)) (fun y hy ↦ by norm_num; linarith [h7 y hy])
  have h9 : ∀ y, 0 ≤ y →
      0 ≤ (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880) - sin y :=
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun y ↦ (((((hid y).fun_sub (dp 3 6 y)).fun_add
        (dp 5 120 y)).fun_sub (dp 7 5040 y)).fun_add (dp 9 362880 y)).fun_sub
        (Real.hasDerivAt_sin y)) (fun y hy ↦ by norm_num; linarith [h8 y hy])
  have h10 : ∀ y, 0 ≤ y → 0 ≤ cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 +
      y ^ 8 / 40320 - y ^ 10 / 3628800) := nonneg_of_hasDerivAt_nonneg (by simp)
    (fun y ↦ (Real.hasDerivAt_cos y).fun_sub ((((((hasDerivAt_const y 1).fun_sub
      (dp 2 2 y)).fun_add (dp 4 24 y)).fun_sub (dp 6 720 y)).fun_add
      (dp 8 40320 y)).fun_sub (dp 10 3628800 y)))
    (fun y hy ↦ by norm_num; linarith [h9 y hy])
  exact ⟨h1 x hx, h2 x hx, h3 x hx, h8 x hx, h10 x hx⟩

private lemma one_sub_cos_isBigO : (fun x : ℝ ↦ 1 - cos x) =O[𝓝 0] (fun x ↦ x ^ 2) := by
  refine IsBigO.of_bound (1 / 2) (Eventually.of_forall fun x ↦ ?_)
  have h2 := (trig_taylor_bounds_nonneg (abs_nonneg x)).2.1
  rw [Real.cos_abs, sq_abs] at h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.cos_le_one x]),
    abs_of_nonneg (sq_nonneg x)]; linarith

private lemma one_sub_cos_pows_isBigO :
    ((fun x : ℝ ↦ (1 - cos x) - (x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 - x ^ 8 / 40320))
      =O[𝓝 0] (fun x ↦ x ^ 10)) ∧
    ((fun x : ℝ ↦ (1 - cos x) ^ 2 - (x ^ 4 / 4 - x ^ 6 / 24 + x ^ 8 / 320))
      =O[𝓝 0] (fun x ↦ x ^ 10)) ∧
    ((fun x : ℝ ↦ (1 - cos x) ^ 3 - (x ^ 6 / 8 - x ^ 8 / 32))
      =O[𝓝 0] (fun x ↦ x ^ 10)) ∧
    ((fun x : ℝ ↦ (1 - cos x) ^ 4 - x ^ 8 / 16) =O[𝓝 0] (fun x ↦ x ^ 10)) := by
  let u : ℝ → ℝ := fun x ↦ 1 - cos x
  let p : ℝ → ℝ := fun x ↦ x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 - x ^ 8 / 40320
  let q2 : ℝ → ℝ := fun x ↦ x ^ 4 / 4 - x ^ 6 / 24 + x ^ 8 / 320
  have hp_le {m n : ℕ} (h : n ≤ m) : (fun x : ℝ ↦ x ^ m) =O[𝓝 0] (fun x ↦ x ^ n) :=
    pow_isBigO_pow_of_tendsto_zero (f := fun x : ℝ ↦ x) tendsto_id h
  have h1_of (g : ℝ → ℝ) (hg : Continuous g) : g =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
    hg.continuousAt.isBigO_one ℝ
  have hdiff : (fun x ↦ u x - p x) =O[𝓝 0] (fun x ↦ x ^ 10) := by
    refine IsBigO.of_bound (1 / 3628800) (Eventually.of_forall fun x ↦ ?_)
    have h := trig_taylor_bounds_nonneg (abs_nonneg x)
    rw [Real.cos_abs, sq_abs, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring,
      show |x| ^ 6 = (|x| ^ 2) ^ 3 by ring, show |x| ^ 8 = (|x| ^ 2) ^ 4 by ring, sq_abs] at h
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_le]
    exact ⟨by dsimp [u, p]; linarith [h.2.2.2.2], by dsimp [u, p]; linarith [h.2.2.2.1]⟩
  have hpoly10 (a b c d : ℝ) :
      (fun x : ℝ ↦ a * x ^ 10 + b * x ^ 12 + c * x ^ 14 + d * x ^ 16) =O[𝓝 0] (fun x ↦ x ^ 10) :=
    ((((hp_le le_rfl).const_mul_left a).add ((hp_le (by norm_num)).const_mul_left b)).add
      ((hp_le (by norm_num)).const_mul_left c)).add ((hp_le (by norm_num)).const_mul_left d)
  have h2 : (fun x ↦ u x ^ 2 - q2 x) =O[𝓝 0] (fun x ↦ x ^ 10) := by
    have ha : (fun x ↦ (u x - p x) * (u x + p x)) =O[𝓝 0] (fun x ↦ x ^ 10) := by
      simpa only [mul_one] using hdiff.mul (h1_of _ (by dsimp [u, p]; fun_prop))
    have hb : (fun x ↦ p x ^ 2 - q2 x) =O[𝓝 0] (fun x ↦ x ^ 10) := by
      convert hpoly10 (-(17 / 120960)) (29 / 7257600) (-(1 / 14515200)) (1 / 1625702400) using 1
      ext x; dsimp [p, q2]; ring
    convert ha.add hb using 1; ext x; ring
  have h3 : (fun x ↦ u x ^ 3 - (x ^ 6 / 8 - x ^ 8 / 32)) =O[𝓝 0] (fun x ↦ x ^ 10) := by
    have ha : (fun x ↦ u x * (u x ^ 2 - q2 x)) =O[𝓝 0] (fun x ↦ x ^ 10) := by
      simpa only [one_mul] using (h1_of u (by dsimp [u]; fun_prop)).mul h2
    have hb : (fun x ↦ (u x - p x) * q2 x) =O[𝓝 0] (fun x ↦ x ^ 10) := by
      simpa only [mul_one] using hdiff.mul (h1_of q2 (by dsimp [q2]; fun_prop))
    have hc : (fun x ↦ p x * q2 x - (x ^ 6 / 8 - x ^ 8 / 32)) =O[𝓝 0] (fun x ↦ x ^ 10) := by
      convert hpoly10 (7 / 1920) (-(47 / 241920)) (13 / 2419200) (-(1 / 12902400)) using 1
      ext x; dsimp [p, q2]; ring
    convert (ha.add hb).add hc using 1; ext x; ring
  have h4 : (fun x ↦ u x ^ 4 - x ^ 8 / 16) =O[𝓝 0] (fun x ↦ x ^ 10) := by
    have ha : (fun x ↦ (u x ^ 2 - q2 x) * (u x ^ 2 + q2 x)) =O[𝓝 0] (fun x ↦ x ^ 10) := by
      simpa only [mul_one] using h2.mul (h1_of _ (by dsimp [u, q2]; fun_prop))
    have hb : (fun x ↦ q2 x ^ 2 - x ^ 8 / 16) =O[𝓝 0] (fun x ↦ x ^ 10) := by
      convert hpoly10 (-(1 / 48)) (19 / 5760) (-(1 / 3840)) (1 / 102400) using 1
      ext x; dsimp [q2]; ring
    convert ha.add hb using 1; ext x; ring
  exact ⟨hdiff, h2, h3, h4⟩

private def deltaPoly4 (c u : ℝ) : ℝ :=
  8 * (2 - c) + (3 * c - 4) * u - u ^ 2 / 2 + (3 * c - 4) / (16 * (2 - c)) * u ^ 3 -
    (9 * c ^ 2 - 26 * c + 20) / (128 * (2 - c) ^ 2) * u ^ 4

/-- Quadratic polynomial identity for `bfdDelta 1 c x ^ 2` in terms of `1 - cos x`. -/
theorem bfdDelta_sq_eq_quad (c x : ℝ) :
    bfdDelta 1 c x ^ 2 = (16 - 8 * c) ^ 2 + (-128 + 160 * c - 48 * c ^ 2) * (1 - cos x) +
      (9 * c ^ 2 - 16 * c) * (1 - cos x) ^ 2 := by
  have hc2 : cos (x / 2) ^ 2 = (1 + cos x) / 2 := by
    rw [show cos x = cos (2 * (x / 2)) by ring_nf, Real.cos_two_mul]; ring
  have hs2 : sin (x / 2) ^ 2 = (1 - cos x) / 2 := by linarith [Real.sin_sq_add_cos_sq (x / 2)]
  rw [bfdDelta_def, Real.sq_sqrt (by positivity), bfdOmega_def]
  simp only [one_mul]; rw [mul_pow, neg_sq, hc2,
    show sin (x / 2) ^ 6 = (sin (x / 2) ^ 2) ^ 3 by ring, hs2]; ring

/-- Scaling identity `bfdDelta h c ω = bfdDelta 1 c (h * ω)`. -/
theorem bfdDelta_scale_eq (h c ω : ℝ) : bfdDelta h c ω = bfdDelta 1 c (h * ω) := by
  simp only [bfdDelta_def, bfdOmega_def, one_mul]

private lemma bfdDelta_poly4_isBigO {c : ℝ} (hc : c < 2) :
    (fun x : ℝ ↦ bfdDelta 1 c x - deltaPoly4 c (1 - cos x)) =O[𝓝 0] (fun x ↦ x ^ 10) := by
  have hb : 0 < 2 - c := sub_pos.mpr hc
  let u : ℝ → ℝ := fun x ↦ 1 - cos x
  have hP_pos : ∀ᶠ x in 𝓝 0, 4 * (2 - c) ≤ deltaPoly4 c (u x) := by
    have hcont : Continuous (fun x : ℝ ↦ deltaPoly4 c (u x)) := by
      dsimp only [u]; unfold deltaPoly4; fun_prop
    exact ((show deltaPoly4 c (u 0) = 8 * (2 - c) by simp [u, deltaPoly4]) ▸
      hcont.tendsto 0).eventually (Ici_mem_nhds (by linarith))
  let rem : ℝ → ℝ := fun y ↦ (256 * (2 - c) ^ 2 * (3 * c - 4) * (9 * c ^ 2 - 30 * c + 28) -
      64 * (2 - c) ^ 2 * (27 * c ^ 2 - 76 * c + 56) * y +
      16 * (2 - c) * (3 * c - 4) * (9 * c ^ 2 - 26 * c + 20) * y ^ 2 -
      (9 * c ^ 2 - 26 * c + 20) ^ 2 * y ^ 3) / (16384 * (2 - c) ^ 4)
  have hdiff_sq : (fun x ↦ bfdDelta 1 c x ^ 2 - deltaPoly4 c (u x) ^ 2) =O[𝓝 0]
      (fun x ↦ x ^ 10) := by
    have hsq (x : ℝ) : bfdDelta 1 c x ^ 2 - deltaPoly4 c (u x) ^ 2 = u x ^ 5 * rem (u x) := by
      rw [bfdDelta_sq_eq_quad]; dsimp only [u, rem]; unfold deltaPoly4; field_simp [hb.ne']; ring
    simp_rw [hsq]
    have hu5 : (fun x ↦ u x ^ 5) =O[𝓝 0] (fun x ↦ x ^ 10) := by
      simpa only [show ∀ x : ℝ, (x ^ 2) ^ 5 = x ^ 10 from fun x ↦ by ring] using
        one_sub_cos_isBigO.pow 5
    have hrem : (fun x ↦ rem (u x)) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
      (by dsimp [rem, u]; fun_prop : Continuous fun x ↦ rem (u x)).continuousAt.isBigO_one ℝ
    simpa only [mul_one] using hu5.mul hrem
  obtain ⟨C, hC⟩ := hdiff_sq.bound
  refine IsBigO.of_bound (max C 0 / (4 * (2 - c))) ?_
  filter_upwards [hC, hP_pos] with x hx hPx
  have hΔ0 : 0 ≤ bfdDelta 1 c x := by rw [bfdDelta_def]; exact Real.sqrt_nonneg _
  have hsum_pos : 0 < bfdDelta 1 c x + deltaPoly4 c (u x) := by linarith
  have hdiv : |bfdDelta 1 c x - deltaPoly4 c (u x)| =
      |bfdDelta 1 c x ^ 2 - deltaPoly4 c (u x) ^ 2| / (bfdDelta 1 c x + deltaPoly4 c (u x)) := by
    rw [show bfdDelta 1 c x ^ 2 - deltaPoly4 c (u x) ^ 2 =
      (bfdDelta 1 c x - deltaPoly4 c (u x)) * (bfdDelta 1 c x + deltaPoly4 c (u x)) by ring,
      abs_mul, abs_of_pos hsum_pos, mul_div_cancel_right₀ _ hsum_pos.ne']
  rw [Real.norm_eq_abs, hdiv]; rw [Real.norm_eq_abs] at hx
  have hx' := hx.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
  calc |bfdDelta 1 c x ^ 2 - deltaPoly4 c (u x) ^ 2| / (bfdDelta 1 c x + deltaPoly4 c (u x))
      ≤ (max C 0 * ‖x ^ 10‖) / (4 * (2 - c)) :=
        div_le_div₀ (by positivity) hx' (by positivity) (by linarith)
    _ = max C 0 / (4 * (2 - c)) * ‖x ^ 10‖ := by ring

/-- Eighth-order Taylor expansion of the principal BFD symbol $\hat{Q}_1(h, c, \omega)$
as $h \to 0$. -/
theorem bfdSymbol1_taylor_isBigO {c : ℝ} (hc : c < 2) (ω : ℝ) :
    (fun h : ℝ ↦ bfdSymbol1 h c ω - (-(ω ^ 2) +
      (4 + 13 * c) * ω ^ 6 * h ^ 4 / (2880 * (2 - c)) -
      (4 + 38 * c + c ^ 2) * ω ^ 8 * h ^ 6 / (64512 * (2 - c) ^ 2)))
      =O[𝓝[≠] 0] (fun h ↦ h ^ 8) := by
  have hbn : 2 - c ≠ 0 := (sub_pos.mpr hc).ne'
  obtain ⟨hu1, hu2, hu3, hu4⟩ := one_sub_cos_pows_isBigO
  have hbr : (fun x : ℝ ↦ (2 / 3 : ℝ) * (-(15 + cos x) + (5 + 3 * cos x) * c + bfdDelta 1 c x) -
      (-x ^ 2 + (4 + 13 * c) * x ^ 6 / (2880 * (2 - c)) -
        (4 + 38 * c + c ^ 2) * x ^ 8 / (64512 * (2 - c) ^ 2))) =O[𝓝 0] (fun x ↦ x ^ 10) := by
    have hcomb := ((((bfdDelta_poly4_isBigO hc).add
      (hu1.const_mul_left (1 - 3 * c + (3 * c - 4)))).sub (hu2.const_mul_left (1 / 2))).add
      (hu3.const_mul_left ((3 * c - 4) / (16 * (2 - c))))).sub
      (hu4.const_mul_left ((9 * c ^ 2 - 26 * c + 20) / (128 * (2 - c) ^ 2)))
    convert hcomb.const_mul_left (2 / 3 : ℝ) using 1
    ext x; unfold deltaPoly4; field_simp [hbn]; ring
  refine (scale_div_hsq_isBigO (k := 8) ω hbr).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := hh
  rw [bfdSymbol1_def, bfdDelta_scale_eq h c ω]; field_simp [hh0, hbn]

/-- Fourth-order Taylor expansion of the parasitic BFD symbol $\hat{Q}_2(h, c, \omega)$
as $h \to 0$. -/
theorem bfdSymbol2_taylor_isBigO {c : ℝ} (hc : c < 2) (ω : ℝ) :
    (fun h : ℝ ↦ bfdSymbol2 h c ω - (-32 * (2 - c) / (3 * h ^ 2) +
      (5 - 6 * c) * ω ^ 2 / 3 - (1 - 3 * c) * ω ^ 4 * h ^ 2 / 18))
      =O[𝓝[≠] 0] (fun h ↦ h ^ 4) := by
  have hbn : 2 - c ≠ 0 := (sub_pos.mpr hc).ne'
  have hp6 {k : ℕ} (hk : 6 ≤ k) : (fun x : ℝ ↦ x ^ k) =O[𝓝 0] (fun x ↦ x ^ 6) :=
    pow_isBigO_pow_of_tendsto_zero (f := fun x : ℝ ↦ x) tendsto_id hk
  obtain ⟨hu1, hu2, _, _⟩ := one_sub_cos_pows_isBigO
  have hu3 : (fun x : ℝ ↦ (1 - cos x) ^ 3) =O[𝓝 0] (fun x ↦ x ^ 6) := by
    simpa only [show ∀ x : ℝ, (x ^ 2) ^ 3 = x ^ 6 from fun x ↦ by ring] using
      one_sub_cos_isBigO.pow 3
  have hu4_8 : (fun x : ℝ ↦ (1 - cos x) ^ 4) =O[𝓝 0] (fun x ↦ x ^ 8) := by
    simpa only [show ∀ x : ℝ, (x ^ 2) ^ 4 = x ^ 8 from fun x ↦ by ring] using
      one_sub_cos_isBigO.pow 4
  have hu4 := hu4_8.trans (hp6 (by norm_num : 6 ≤ 8))
  have hu1_6 : (fun x : ℝ ↦ (1 - cos x) - (x ^ 2 / 2 - x ^ 4 / 24)) =O[𝓝 0] (fun x ↦ x ^ 6) := by
    have hrem := ((hp6 le_rfl).const_mul_left (1 / 720)).sub
      ((hp6 (by norm_num : 6 ≤ 8)).const_mul_left (1 / 40320))
    convert (hu1.trans (hp6 (by norm_num : 6 ≤ 10))).add hrem using 1; ext x; ring
  have hu2_6 : (fun x : ℝ ↦ (1 - cos x) ^ 2 - x ^ 4 / 4) =O[𝓝 0] (fun x ↦ x ^ 6) := by
    have hrem := ((hp6 le_rfl).const_mul_left (-(1 / 24))).add
      ((hp6 (by norm_num : 6 ≤ 8)).const_mul_left (1 / 320))
    convert (hu2.trans (hp6 (by norm_num : 6 ≤ 10))).add hrem using 1; ext x; ring
  have hbr : (fun x : ℝ ↦ (2 / 3 : ℝ) * (-(15 + cos x) + (5 + 3 * cos x) * c - bfdDelta 1 c x) -
      (-32 * (2 - c) / 3 + (5 - 6 * c) * x ^ 2 / 3 - (1 - 3 * c) * x ^ 4 / 18))
      =O[𝓝 0] (fun x ↦ x ^ 6) := by
    have hcomb := (((((bfdDelta_poly4_isBigO hc).trans (hp6 (by norm_num : 6 ≤ 10))).neg_left.add
      (hu1_6.const_mul_left (1 - 3 * c - (3 * c - 4)))).add (hu2_6.const_mul_left (1 / 2))).sub
      (hu3.const_mul_left ((3 * c - 4) / (16 * (2 - c))))).add
      (hu4.const_mul_left ((9 * c ^ 2 - 26 * c + 20) / (128 * (2 - c) ^ 2)))
    convert hcomb.const_mul_left (2 / 3 : ℝ) using 1
    ext x; unfold deltaPoly4; field_simp [hbn]; ring
  refine (scale_div_hsq_isBigO (k := 4) ω hbr).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := hh
  rw [bfdSymbol2_def, bfdDelta_scale_eq h c ω]; field_simp [hh0]

/-- At $c = -4 / 13$, the principal symbol error $\hat{Q}_1(h, -4/13, \omega) - (-\omega^2)$
is $O(h^6)$ as $h \to 0$. -/
theorem bfdSymbol1_sixth_order_at_optimal (ω : ℝ) :
    (fun h : ℝ ↦ bfdSymbol1 h (-4 / 13) ω - (-(ω ^ 2))) =O[𝓝[≠] 0] (fun h ↦ h ^ 6) := by
  have ht : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h8 := (bfdSymbol1_taylor_isBigO (c := -4 / 13) (by norm_num) ω).trans
    (pow_isBigO_pow_of_tendsto_zero ht (by norm_num : 6 ≤ 8))
  have h6term := (isBigO_refl (fun h : ℝ ↦ h ^ 6) (𝓝[≠] 0)).const_mul_left
    (-((4 + 38 * (-4 / 13 : ℝ) + (-4 / 13 : ℝ) ^ 2) * ω ^ 8 /
      (64512 * (2 - (-4 / 13 : ℝ)) ^ 2)))
  convert h8.add h6term using 1; ext h; ring

/-- Exact characterization of fifth-order symbol accuracy: for $c < 2$ and $\omega \ne 0$,
$\hat{Q}_1(h, c, \omega) = -\omega^2 + O(h^5)$ as $h \to 0$ if and only if $c = -4 / 13$. -/
theorem bfdSymbol1_fifth_order_iff {c ω : ℝ} (hc : c < 2) (hω : ω ≠ 0) :
    (fun h : ℝ ↦ bfdSymbol1 h c ω - (-(ω ^ 2))) =O[𝓝[≠] 0] (fun h ↦ h ^ 5) ↔
      c = -4 / 13 := by
  have ht : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h6_5 := pow_isBigO_pow_of_tendsto_zero ht (by norm_num : 5 ≤ 6)
  constructor
  · intro hO5; set K : ℝ := (4 + 13 * c) * ω ^ 6 / (2880 * (2 - c))
    have h8 := (bfdSymbol1_taylor_isBigO hc ω).trans
      (pow_isBigO_pow_of_tendsto_zero ht (by norm_num : 5 ≤ 8))
    have h6term := h6_5.const_mul_left ((4 + 38 * c + c ^ 2) * ω ^ 8 / (64512 * (2 - c) ^ 2))
    have hK4 : (fun h : ℝ ↦ K * h ^ 4) =O[𝓝[≠] 0] (fun h ↦ h ^ 5) := by
      convert (hO5.sub h8).add h6term using 1; ext h; dsimp [K]; ring
    have hK0 : K = 0 := by
      by_contra hKne; obtain ⟨C, hC⟩ := hK4.bound
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
      obtain ⟨δ, hδ, hball⟩ := hC
      have hC0 : 0 ≤ C := by
        have hx := hball (y := δ / 2) (by
          rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith) (half_pos hδ).ne'
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hx
        exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hx)
          (abs_pos.mpr (pow_ne_zero 5 (half_pos hδ).ne'))
      set h := min (δ / 2) (|K| / (2 * (C + 1)))
      have hh_pos : 0 < h := lt_min (half_pos hδ) (div_pos (abs_pos.mpr hKne) (by linarith))
      have hx := hball (y := h) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)) hh_pos.ne'
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_pos hh_pos] at hx
      have hle : |K| ≤ C * h := by nlinarith [pow_pos hh_pos 4, show h ^ 5 = h ^ 4 * h by ring]
      have h1 : C * h ≤ (C / (2 * (C + 1))) * |K| := by
        have := mul_le_mul_of_nonneg_left (min_le_right (δ / 2) (|K| / (2 * (C + 1)))) hC0
        linarith [show C * (|K| / (2 * (C + 1))) = (C / (2 * (C + 1))) * |K| by ring]
      have hfrac : C / (2 * (C + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
      nlinarith [abs_pos.mpr hKne]
    have hnum : (4 + 13 * c) * ω ^ 6 = 0 :=
      (div_eq_zero_iff.mp hK0).resolve_right (mul_ne_zero (by norm_num) (sub_pos.mpr hc).ne')
    linarith [(mul_eq_zero.mp hnum).resolve_right (pow_ne_zero 6 hω)]
  · rintro rfl; exact (bfdSymbol1_sixth_order_at_optimal ω).trans h6_5

end SymbolTaylor

/-! ### 2. Semi-Discrete Mode Solution, ODE Uniqueness & Exact Eigenmode Decomposition -/

section ModeSolution

/-- Semi-discrete periodic BFD solution initialized at `E_ω`: `v(t) = exp(t Q_N) E_ω`. -/
def pseudoFourierModeSol (N : ℕ) [NeZero N] (c : ℝ) (ω : ℤ) (t : ℝ) : ZMod N × Fin 2 → ℂ :=
  NormedSpace.exp (t • ((bfdPeriodicMatrix N (bfdStep N) c).map Complex.ofReal)) *ᵥ
    pseudoFourierMode N ω

theorem pseudoFourierModeSol_def (N : ℕ) [NeZero N] (c : ℝ) (ω : ℤ) (t : ℝ) :
    pseudoFourierModeSol N c ω t =
      NormedSpace.exp (t • ((bfdPeriodicMatrix N (bfdStep N) c).map Complex.ofReal)) *ᵥ
        pseudoFourierMode N ω := by rfl

@[simp, grind =]
theorem pseudoFourierModeSol_apply (N : ℕ) [NeZero N] (c : ℝ) (ω : ℤ) (t : ℝ)
    (p : ZMod N × Fin 2) :
    pseudoFourierModeSol N c ω t p =
      (NormedSpace.exp (t • ((bfdPeriodicMatrix N (bfdStep N) c).map Complex.ofReal)) *ᵥ
        pseudoFourierMode N ω) p := by rfl

/-- Initial condition: `pseudoFourierModeSol N c ω 0 = pseudoFourierMode N ω`. -/
@[simp, grind =]
theorem pseudoFourierModeSol_zero (N : ℕ) [NeZero N] (c : ℝ) (ω : ℤ) :
    pseudoFourierModeSol N c ω 0 = pseudoFourierMode N ω := by simp [pseudoFourierModeSol]

section MatrixExpODE

private lemma hasDerivAt_matrixExp_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (i j : ι) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • M) i j)
      ((NormedSpace.exp (t • M) * M) i j) t := by
  open scoped Matrix.Norms.Operator in
  have hexp : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • M))
      (NormedSpace.exp (t • M) * M) t := hasDerivAt_exp_smul_const M t
  let evalIJ : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact open scoped Matrix.Norms.Operator in
    evalIJ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hexp

private lemma hasDerivAt_matrixExp_smul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v₀ : ι → ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • M) *ᵥ v₀)
      (M *ᵥ (NormedSpace.exp (t • M) *ᵥ v₀)) t := by
  rw [Matrix.mulVec_mulVec, hasDerivAt_pi]; intro i
  have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (hasDerivAt_matrixExp_entry M i j t).mul_const (v₀ j)
  rw [((Commute.refl M).smul_left t).exp_left] at hsum
  exact hsum

private lemma eq_matrixExp_smul_mulVec_of_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {v : ℝ → (ι → ℂ)}
    (hd : ∀ τ : ℝ, HasDerivAt v (M *ᵥ v τ) τ) (t : ℝ) :
    v t = NormedSpace.exp (t • M) *ᵥ v 0 := by
  let w : ℝ → (ι → ℂ) := fun τ ↦ NormedSpace.exp ((-τ) • M) *ᵥ v τ
  have hw_deriv (τ : ℝ) : HasDerivAt w 0 τ := by
    rw [hasDerivAt_pi]; intro i
    have hE (j : ι) : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • M) i j)
        (-((NormedSpace.exp ((-τ) • M) * M) i j)) τ := by
      have hc := (hasDerivAt_matrixExp_entry M i j (-τ)).scomp τ (hasDerivAt_neg τ)
      simpa only [Function.comp_def, neg_smul, neg_one_smul, one_smul] using hc
    have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hE j).fun_mul (hasDerivAt_pi.mp (hd τ) j)
    have hzero : (∑ j : ι, (-((NormedSpace.exp ((-τ) • M) * M) i j) * v τ j +
        NormedSpace.exp ((-τ) • M) i j * (M *ᵥ v τ) j)) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ j : ι, -((NormedSpace.exp ((-τ) • M) * M) i j) * v τ j) =
          -(((NormedSpace.exp ((-τ) • M) * M) *ᵥ v τ) i) := by
        simp only [neg_mul, Finset.sum_neg_distrib]; rfl
      rw [h1, show (∑ j : ι, NormedSpace.exp ((-τ) • M) i j * (M *ᵥ v τ) j) =
        (NormedSpace.exp ((-τ) • M) *ᵥ (M *ᵥ v τ)) i from rfl, Matrix.mulVec_mulVec, neg_add_cancel]
    rwa [hzero] at hsum
  have hmul := congrArg (NormedSpace.exp (t • M) *ᵥ ·) (is_const_of_deriv_eq_zero
    (fun τ ↦ (hw_deriv τ).differentiableAt) (fun τ ↦ (hw_deriv τ).deriv) t 0)
  have hinv : NormedSpace.exp (t • M) * NormedSpace.exp ((-t) • M) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl M).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  dsimp only [w] at hmul
  rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, neg_zero, zero_smul, NormedSpace.exp_zero,
    Matrix.one_mulVec] at hmul

end MatrixExpODE

/-- Time-derivative equation: `d/dt (pseudoFourierModeSol N c ω t) = Q (v t)`. -/
theorem hasDerivAt_pseudoFourierModeSol (N : ℕ) [NeZero N] (c : ℝ) (ω : ℤ) (t : ℝ) :
    HasDerivAt (fun τ ↦ pseudoFourierModeSol N c ω τ)
      (pseudoFourierStencil N c (pseudoFourierModeSol N c ω t)) t := by
  rw [pseudoFourierStencil_eq_bfdPeriodicMatrix_map]
  exact hasDerivAt_matrixExp_smul_mulVec _ _ t

/-- Uniqueness of the semi-discrete mode ODE solution. -/
theorem eq_pseudoFourierModeSol_of_hasDerivAt (N : ℕ) [NeZero N] (c : ℝ) (ω : ℤ)
    {v : ℝ → (ZMod N × Fin 2 → ℂ)} (h0 : v 0 = pseudoFourierMode N ω)
    (hd : ∀ τ : ℝ, HasDerivAt v (pseudoFourierStencil N c (v τ)) τ) :
    v = pseudoFourierModeSol N c ω := by
  ext t p
  have heq := eq_matrixExp_smul_mulVec_of_hasDerivAt
    ((bfdPeriodicMatrix N (bfdStep N) c).map Complex.ofReal)
    (fun τ ↦ by simpa [pseudoFourierStencil_eq_bfdPeriodicMatrix_map] using hd τ) t
  rw [h0] at heq; exact congrFun heq p

/-- At $\omega = 0$, the constant mode `E_0` is stationary under `pseudoFourierModeSol`
(`c ≤ 2`). -/
theorem pseudoFourierModeSol_freq_zero (N : ℕ) [NeZero N] {c : ℝ} (hc : c ≤ 2) (t : ℝ) :
    pseudoFourierModeSol N c 0 t = pseudoFourierMode N 0 := by
  let w : ℝ → (ZMod N × Fin 2 → ℂ) := fun _ ↦ pseudoFourierMode N 0
  have hwd (τ : ℝ) : HasDerivAt w (pseudoFourierStencil N c (w τ)) τ := by
    simpa only [w, (pseudoFourierStencil_mode_zero hc).1] using
      hasDerivAt_const τ (pseudoFourierMode N 0)
  exact (congrFun (eq_pseudoFourierModeSol_of_hasDerivAt N c 0 rfl hwd) t).symm

/-- Conjugation symmetry: `pseudoFourierModeSol N c (-ω) t = star (pseudoFourierModeSol N c ω t)`.
-/
theorem pseudoFourierModeSol_neg_freq_conj (N : ℕ) [NeZero N] (c : ℝ) (ω : ℤ) (t : ℝ) :
    pseudoFourierModeSol N c (-ω) t = fun p ↦ star (pseudoFourierModeSol N c ω t p) := by
  let w : ℝ → (ZMod N × Fin 2 → ℂ) := fun τ p ↦ star (pseudoFourierModeSol N c ω τ p)
  have h0 : w 0 = pseudoFourierMode N (-ω) := by
    ext p
    simp only [w, pseudoFourierModeSol_zero, pseudoFourierMode_apply, pseudoFourierRawMode_apply]
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [mul_assoc]
  have hreal (u : ZMod N × Fin 2 → ℂ) :
      pseudoFourierStencil N c (fun p ↦ star (u p)) =
        fun p ↦ star (pseudoFourierStencil N c u p) := by
    rw [pseudoFourierStencil_eq_bfdPeriodicMatrix_map,
      pseudoFourierStencil_eq_bfdPeriodicMatrix_map]
    ext p
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.star_def, map_sum, map_mul,
      Complex.conj_ofReal]
  have hwd (τ : ℝ) : HasDerivAt w (pseudoFourierStencil N c (w τ)) τ := by
    rw [hreal, hasDerivAt_pi]; intro p
    exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_pi.mp (hasDerivAt_pseudoFourierModeSol N c ω τ) p)
  exact (congrFun (eq_pseudoFourierModeSol_of_hasDerivAt N c (-ω) h0 hwd) t).symm

private lemma eigen_alpha_beta_props {N : ℕ} {ω : ℤ}
    (hω0 : 0 < ω) (hωN : ω < N) {c : ℝ} (hc : c ≠ 0) :
    let h := bfdStep N
    pseudoFourierAlpha1 h c ω ≠ 0 ∧ pseudoFourierAlpha2 h c ω ≠ 0 ∧
      pseudoFourierBeta1 h c ω = -I * bfdRatio1 h c ω * pseudoFourierAlpha1 h c ω ∧
      pseudoFourierBeta2 h c ω = -I * bfdRatio2 h c ω * pseudoFourierAlpha2 h c ω ∧
      pseudoFourierAlpha1 h c ω * pseudoFourierBeta2 h c ω -
        pseudoFourierAlpha2 h c ω * pseudoFourierBeta1 h c ω ≠ 0 := by
  intro h; obtain ⟨hr2_ne, hr_diff⟩ := bfdRatio2_ne_zero_and_bfdRatio1_ne_bfdRatio2 hω0 hωN hc
  have hα1 : pseudoFourierAlpha1 h c ω ≠ 0 := by
    rw [pseudoFourierAlpha1_def]
    exact Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
  have hα2 : pseudoFourierAlpha2 h c ω ≠ 0 := by
    rw [pseudoFourierAlpha2_def]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (div_ne_zero hr2_ne (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hr2_ne))))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have hβ1 : pseudoFourierBeta1 h c ω = -I * bfdRatio1 h c ω * pseudoFourierAlpha1 h c ω := by
    have hr := (pseudoFourierAlpha1_beta1_norm_and_ratio h c ω).2
    linear_combination (-I * ((div_eq_iff hα1).mp hr) + pseudoFourierBeta1 h c ω * Complex.I_sq)
  have hβ2 : pseudoFourierBeta2 h c ω = -I * bfdRatio2 h c ω * pseudoFourierAlpha2 h c ω := by
    have hr := (pseudoFourierAlpha2_beta2_norm_and_ratio hr2_ne).2
    linear_combination (-I * ((div_eq_iff hα2).mp hr) + pseudoFourierBeta2 h c ω * Complex.I_sq)
  have hdet : pseudoFourierAlpha1 h c ω * pseudoFourierBeta2 h c ω -
      pseudoFourierAlpha2 h c ω * pseudoFourierBeta1 h c ω ≠ 0 := by
    rw [hβ1, hβ2, show pseudoFourierAlpha1 h c ω *
        (-I * bfdRatio2 h c ω * pseudoFourierAlpha2 h c ω) -
        pseudoFourierAlpha2 h c ω * (-I * bfdRatio1 h c ω * pseudoFourierAlpha1 h c ω) =
        I * pseudoFourierAlpha1 h c ω * pseudoFourierAlpha2 h c ω *
          (bfdRatio1 h c ω - bfdRatio2 h c ω) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hα1) hα2)
      (sub_ne_zero.mpr hr_diff)
  exact ⟨hα1, hα2, hβ1, hβ2, hdet⟩

private lemma hasDerivAt_cexp_real_mul (q : ℂ) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * q)) (q * Complex.exp ((τ : ℂ) * q)) τ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * q) q τ := by
    simpa only [id_eq, Complex.ofReal_one, one_mul] using
      ((hasDerivAt_id τ).ofReal_comp).mul_const q
  simpa only [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp ((τ : ℂ) * q)).comp τ h1

/-- Exact eigenmode decomposition of `pseudoFourierModeSol` for `0 < ω < N` and `c ≠ 0`. -/
theorem pseudoFourierModeSol_eq_eigen_decomp {N : ℕ} [NeZero N] {ω : ℤ}
    (hω0 : 0 < ω) (hωN : ω < N) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    let h := bfdStep N
    let α₁ := pseudoFourierAlpha1 h c ω; let β₁ := pseudoFourierBeta1 h c ω
    let α₂ := pseudoFourierAlpha2 h c ω; let β₂ := pseudoFourierBeta2 h c ω
    let det := α₁ * β₂ - α₂ * β₁
    pseudoFourierModeSol N c ω t =
      ((β₂ / det) * Complex.exp ((t : ℂ) * (bfdSymbol1 h c ω : ℂ))) •
        pseudoFourierEigenvec1 N c ω +
      ((-β₁ / det) * Complex.exp ((t : ℂ) * (bfdSymbol2 h c ω : ℂ))) •
        pseudoFourierEigenvec2 N c ω := by
  intro h α₁ β₁ α₂ β₂ det; obtain ⟨_, _, _, _, hdet⟩ := eigen_alpha_beta_props hω0 hωN hc
  let a₁ : ℂ := β₂ / det; let a₂ : ℂ := -β₁ / det
  let w : ℝ → (ZMod N × Fin 2 → ℂ) := fun τ ↦
    (a₁ * Complex.exp ((τ : ℂ) * (bfdSymbol1 h c ω : ℂ))) • pseudoFourierEigenvec1 N c ω +
      (a₂ * Complex.exp ((τ : ℂ) * (bfdSymbol2 h c ω : ℂ))) • pseudoFourierEigenvec2 N c ω
  have hw0 : w 0 = pseudoFourierMode N ω := by
    have h1 : a₁ * α₁ + a₂ * α₂ = 1 := by
      dsimp only [a₁, a₂, det]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        div_eq_one_iff_eq hdet]; ring
    have h2 : a₁ * β₁ + a₂ * β₂ = 0 := by
      dsimp only [a₁, a₂, det]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        div_eq_zero_iff]; left; ring
    ext p; simp only [w, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, pseudoFourierEigenvec1_def, pseudoFourierEigenvec2_def]
    linear_combination h1 * pseudoFourierMode N ω p +
      h2 * pseudoFourierMode N (bfdPartnerFreq N ω) p
  have hwd (τ : ℝ) : HasDerivAt w (pseudoFourierStencil N c (w τ)) τ := by
    have hd1 := ((hasDerivAt_cexp_real_mul (bfdSymbol1 h c ω : ℂ) τ).const_mul a₁).smul_const
      (pseudoFourierEigenvec1 N c ω)
    have hd2 := ((hasDerivAt_cexp_real_mul (bfdSymbol2 h c ω : ℂ) τ).const_mul a₂).smul_const
      (pseudoFourierEigenvec2 N c ω)
    convert hd1.fun_add hd2 using 1
    simp only [w, map_add, map_smul, pseudoFourierStencil_eigenvec1 hω0 hωN hc,
      pseudoFourierStencil_eigenvec2 hω0 hωN hc, smul_smul]; congr 2 <;> ring
  exact (congrFun (eq_pseudoFourierModeSol_of_hasDerivAt N c ω hw0 hwd) t).symm

/-- Explicit two-mode formula for `pseudoFourierModeSol` when `0 < ω < N` and `c ≠ 0`. -/
theorem pseudoFourierModeSol_eq_modal_decomp {N : ℕ} [NeZero N] {ω : ℤ}
    (hω0 : 0 < ω) (hωN : ω < N) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    let h := bfdStep N; let Ω := bfdOmega h c ω; let Δ := bfdDelta h c ω
    let A : ℝ := ((Δ - Ω) / (2 * Δ)) * Real.exp (t * bfdSymbol1 h c ω) +
      ((Δ + Ω) / (2 * Δ)) * Real.exp (t * bfdSymbol2 h c ω)
    let B : ℝ := (8 * c * sin (h * ω / 4) ^ 5 * cos (h * ω / 4) / Δ) *
      (Real.exp (t * bfdSymbol1 h c ω) - Real.exp (t * bfdSymbol2 h c ω))
    pseudoFourierModeSol N c ω t = fun p ↦
      (A : ℂ) * pseudoFourierMode N ω p +
        (B : ℂ) * pseudoFourierMode N (bfdPartnerFreq N ω) p := by
  intro h Ω Δ A B; rw [pseudoFourierModeSol_eq_eigen_decomp hω0 hωN hc t]
  obtain ⟨hα1, hα2, hβ1, hβ2, _⟩ := eigen_alpha_beta_props hω0 hωN hc
  have hΔpos : 0 < Δ := bfdDelta_pos_of_mode hω0 hωN hc
  have hΔne : Δ ≠ 0 := hΔpos.ne'
  set α₁ := pseudoFourierAlpha1 h c ω; set β₁ := pseudoFourierBeta1 h c ω
  set α₂ := pseudoFourierAlpha2 h c ω; set β₂ := pseudoFourierBeta2 h c ω
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (hω0.trans hωN)
  have hωr : (0 : ℝ) < (ω : ℝ) := by exact_mod_cast hω0
  have hθ_pos : 0 < h * ω / 4 := by dsimp only [h]; rw [bfdStep_def]; positivity
  have hθ_lt : h * ω / 4 < Real.pi / 2 := by
    dsimp only [h]; rw [bfdStep_def, show (2 * Real.pi / (N : ℝ)) * (ω : ℝ) / 4 =
      (Real.pi / 2) * ((ω : ℝ) / (N : ℝ)) by ring]
    nlinarith [Real.pi_pos, (div_lt_one hNpos).mpr (show (ω : ℝ) < N by exact_mod_cast hωN)]
  have hs_ne : sin (h * ω / 4) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])).ne'
  have hc_ne : cos (h * ω / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩).ne'
  set m12 : ℝ := 16 * c * sin (h * ω / 4) * cos (h * ω / 4) ^ 5
  have hm12 : m12 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) hs_ne) (pow_ne_zero 5 hc_ne)
  set ρ₁ : ℝ := (Ω + Δ) / m12; set ρ₂ : ℝ := (Ω - Δ) / m12
  have hβ1' : β₁ = (ρ₁ : ℂ) * α₁ := by
    rw [hβ1, bfdRatio1_def]; linear_combination -((ρ₁ : ℂ) * α₁) * Complex.I_sq
  have hβ2' : β₂ = (ρ₂ : ℂ) * α₂ := by
    rw [hβ2, bfdRatio2_def]; linear_combination -((ρ₂ : ℂ) * α₂) * Complex.I_sq
  have hρdiff : ρ₂ - ρ₁ = -(2 * Δ / m12) := by dsimp [ρ₁, ρ₂]; field_simp [hm12]; ring
  have hρdiff_ne : ρ₂ - ρ₁ ≠ 0 := by
    rw [hρdiff]; exact neg_ne_zero.mpr (div_ne_zero (by positivity) hm12)
  have hdet_eq : α₁ * β₂ - α₂ * β₁ = ((ρ₂ - ρ₁ : ℝ) : ℂ) * (α₁ * α₂) := by
    rw [hβ1', hβ2']; push_cast; ring
  have hc1 : β₂ / (α₁ * β₂ - α₂ * β₁) * α₁ = (((Δ - Ω) / (2 * Δ) : ℝ) : ℂ) := by
    rw [hdet_eq, hβ2']
    have hreal : ρ₂ / (ρ₂ - ρ₁) = (Δ - Ω) / (2 * Δ) := by
      rw [hρdiff]; dsimp [ρ₂]; field_simp [hm12, hΔne]; ring
    rw [← hreal]; push_cast
    have hρc : ((ρ₂ - ρ₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρdiff_ne
    field_simp [hα1, hα2, hρc]
  have hc2 : -β₁ / (α₁ * β₂ - α₂ * β₁) * α₂ = (((Δ + Ω) / (2 * Δ) : ℝ) : ℂ) := by
    rw [hdet_eq, hβ1']
    have hreal : -ρ₁ / (ρ₂ - ρ₁) = (Δ + Ω) / (2 * Δ) := by
      rw [hρdiff]; dsimp [ρ₁]; field_simp [hm12, hΔne]; ring
    rw [← hreal]; push_cast
    have hρc : ((ρ₂ - ρ₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρdiff_ne
    field_simp [hα1, hα2, hρc]
  have hb1 : β₂ / (α₁ * β₂ - α₂ * β₁) * β₁ =
      (((8 * c * sin (h * ω / 4) ^ 5 * cos (h * ω / 4) / Δ : ℝ)) : ℂ) := by
    rw [hdet_eq, hβ1', hβ2']
    have hΔsq : Δ ^ 2 - Ω ^ 2 = 4 * c ^ 2 * (2 * sin (h * ω / 4) * cos (h * ω / 4)) ^ 6 := by
      dsimp only [Δ, Ω]; rw [bfdDelta_def, Real.sq_sqrt (by positivity),
        show h * (ω : ℝ) / 2 = 2 * (h * ω / 4) by ring, Real.sin_two_mul]; ring
    have hreal : ρ₂ * ρ₁ / (ρ₂ - ρ₁) = 8 * c * sin (h * ω / 4) ^ 5 * cos (h * ω / 4) / Δ := by
      rw [hρdiff]; dsimp only [ρ₁, ρ₂]; field_simp [hm12, hΔne]
      have h1 : -((Ω - Δ) * (Ω + Δ)) = Δ ^ 2 - Ω ^ 2 := by ring
      rw [h1, hΔsq]; dsimp only [m12]; ring
    rw [← hreal]; push_cast
    have hρc : ((ρ₂ - ρ₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρdiff_ne
    field_simp [hα1, hα2, hρc]
  have hb2 : -β₁ / (α₁ * β₂ - α₂ * β₁) * β₂ =
      -(((8 * c * sin (h * ω / 4) ^ 5 * cos (h * ω / 4) / Δ : ℝ)) : ℂ) := by rw [← hb1]; ring
  ext p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pseudoFourierEigenvec1_def,
    pseudoFourierEigenvec2_def]
  change (β₂ / (α₁ * β₂ - α₂ * β₁) * Complex.exp ((t : ℂ) * (bfdSymbol1 h c ω : ℂ))) *
      (α₁ * pseudoFourierMode N ω p + β₁ * pseudoFourierMode N (bfdPartnerFreq N ω) p) +
    (-β₁ / (α₁ * β₂ - α₂ * β₁) * Complex.exp ((t : ℂ) * (bfdSymbol2 h c ω : ℂ))) *
      (α₂ * pseudoFourierMode N ω p + β₂ * pseudoFourierMode N (bfdPartnerFreq N ω) p) =
    (A : ℂ) * pseudoFourierMode N ω p + (B : ℂ) * pseudoFourierMode N (bfdPartnerFreq N ω) p
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  have hA : (A : ℂ) = (β₂ / (α₁ * β₂ - α₂ * β₁) * α₁) * (Real.exp (t * bfdSymbol1 h c ω) : ℂ) +
      (-β₁ / (α₁ * β₂ - α₂ * β₁) * α₂) * (Real.exp (t * bfdSymbol2 h c ω) : ℂ) := by
    rw [hc1, hc2]; dsimp only [A]; push_cast; ring
  have hB : (B : ℂ) = (β₂ / (α₁ * β₂ - α₂ * β₁) * β₁) * (Real.exp (t * bfdSymbol1 h c ω) : ℂ) +
      (-β₁ / (α₁ * β₂ - α₂ * β₁) * β₂) * (Real.exp (t * bfdSymbol2 h c ω) : ℂ) := by
    rw [hb1, hb2]; dsimp only [B]; push_cast; ring
  rw [hA, hB]; ring

private lemma rawMode_shift_succ {N : ℕ} [NeZero N] (ω : ℤ) (j : ZMod N) (s : Fin 2) :
    pseudoFourierRawMode N ω (j + 1, s) =
      Complex.exp (I * (ω : ℂ) * (bfdStep N : ℂ)) * pseudoFourierRawMode N ω (j, s) := by
  have hdvd : (N : ℤ) ∣ (((j + 1).val : ℤ) - ((j.val : ℤ) + 1)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
  obtain ⟨q, hq⟩ := hdvd
  have hval : ((j + 1).val : ℝ) = (j.val : ℝ) + 1 + (q : ℝ) * (N : ℝ) := by
    have h1 : ((j + 1).val : ℤ) = (j.val : ℤ) + 1 + q * (N : ℤ) := by linarith
    exact_mod_cast h1
  have hcoord : pseudoFourierNodeCoord N (j + 1, s) =
      pseudoFourierNodeCoord N (j, s) + bfdStep N + (q : ℝ) * (2 * Real.pi) := by
    rw [pseudoFourierNodeCoord_apply, pseudoFourierNodeCoord_apply, bfdBlockNode_def,
      bfdBlockNode_def, bfdCellCenter_def, bfdCellCenter_def, hval]
    have hstep := bfdStep_mul_natCast N; linear_combination (q : ℝ) * hstep
  rw [pseudoFourierRawMode_apply, pseudoFourierRawMode_apply, hcoord, ← Complex.exp_add]
  have hexp : I * (ω : ℂ) * ((pseudoFourierNodeCoord N (j, s) + bfdStep N +
      (q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      (I * (ω : ℂ) * (bfdStep N : ℂ) + I * (ω : ℂ) * (pseudoFourierNodeCoord N (j, s) : ℂ)) +
      ((ω * q : ℤ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma pseudoFourierStencil_zero_mode (N : ℕ) [NeZero N] (ω : ℤ) :
    pseudoFourierStencil N 0 (pseudoFourierMode N ω) =
      (((2 / (3 * bfdStep N ^ 2)) * (-(15 + cos (bfdStep N * ω)) +
        16 * cos (bfdStep N * ω / 2)) : ℝ) : ℂ) • pseudoFourierMode N ω := by
  set h := bfdStep N
  let e1 : ℂ := Complex.exp (I * (ω : ℂ) * (h : ℂ))
  let em1 : ℂ := Complex.exp (-(I * (ω : ℂ) * (h : ℂ)))
  let eh : ℂ := Complex.exp (I * (ω : ℂ) * ((h : ℂ) / 2))
  let emh : ℂ := Complex.exp (-(I * (ω : ℂ) * ((h : ℂ) / 2)))
  have hplus (j : ZMod N) (s : Fin 2) :
      pseudoFourierRawMode N ω (j + 1, s) = e1 * pseudoFourierRawMode N ω (j, s) :=
    rawMode_shift_succ ω j s
  have hminus (j : ZMod N) (s : Fin 2) :
      pseudoFourierRawMode N ω (j - 1, s) = em1 * pseudoFourierRawMode N ω (j, s) := by
    have := hplus (j - 1) s; rw [sub_add_cancel] at this
    rw [this, ← mul_assoc]; dsimp only [em1, e1]
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have h01 (j : ZMod N) :
      pseudoFourierRawMode N ω (j, 1) = eh * pseudoFourierRawMode N ω (j, 0) := by
    rw [pseudoFourierRawMode_apply, pseudoFourierRawMode_apply, pseudoFourierNodeCoord_apply,
      pseudoFourierNodeCoord_apply, bfdBlockNode_one, bfdBlockNode_zero]; dsimp only [eh]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h10 (j : ZMod N) :
      pseudoFourierRawMode N ω (j, 0) = emh * pseudoFourierRawMode N ω (j, 1) := by
    rw [h01, ← mul_assoc]; dsimp only [emh, eh]
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hcos_id (θ : ℝ) :
      Complex.exp (I * (θ : ℂ)) + Complex.exp (-(I * (θ : ℂ))) = 2 * (cos θ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, mul_comm (θ : ℂ) I]; ring
  have hcomb (z : ℂ) : (1 / (3 * (h : ℂ) ^ 2)) *
      (-(em1 * z) + 16 * (emh * z) - 30 * z + 16 * (eh * z) - e1 * z) =
      (((2 / (3 * h ^ 2)) * (-(15 + cos (h * ω)) + 16 * cos (h * ω / 2)) : ℝ) : ℂ) * z := by
    have h1 : e1 + em1 = 2 * (cos (h * ω) : ℂ) := by
      dsimp only [e1, em1]
      rw [show I * (ω : ℂ) * (h : ℂ) = I * ((h * ω : ℝ) : ℂ) by push_cast; ring]
      exact hcos_id (h * ω)
    have h2 : eh + emh = 2 * (cos (h * ω / 2) : ℂ) := by
      dsimp only [eh, emh]
      rw [show I * (ω : ℂ) * ((h : ℂ) / 2) = I * ((h * ω / 2 : ℝ) : ℂ) by push_cast; ring]
      exact hcos_id (h * ω / 2)
    have hlin : -(em1 * z) + 16 * (emh * z) - 30 * z + 16 * (eh * z) - e1 * z =
        (-(e1 + em1) + 16 * (eh + emh) - 30) * z := by ring
    rw [hlin, h1, h2]; push_cast; ring
  have hraw (p : ZMod N × Fin 2) :
      pseudoFourierStencil N 0 (pseudoFourierRawMode N ω) p =
        (((2 / (3 * h ^ 2)) * (-(15 + cos (h * ω)) + 16 * cos (h * ω / 2)) : ℝ) : ℂ) *
          pseudoFourierRawMode N ω p := by
    rcases p with ⟨j, b⟩; rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
    · rw [pseudoFourierStencil_apply_zero, hminus j 0, hminus j 1, hplus j 0, h01 j]
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      have hh : em1 * eh = emh := by dsimp [em1, eh, emh]; rw [← Complex.exp_add]; congr 1; ring
      rw [← mul_assoc em1 eh, hh]; exact hcomb _
    · rw [pseudoFourierStencil_apply_one, hminus j 1, hplus j 0, hplus j 1, h10 j]
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      have hh : e1 * emh = eh := by dsimp [e1, emh, eh]; rw [← Complex.exp_add]; congr 1; ring
      rw [← mul_assoc e1 emh, hh]; exact hcomb _
  rw [show pseudoFourierMode N ω = ((sqrt (2 * Real.pi) : ℂ)⁻¹) • pseudoFourierRawMode N ω by
    ext p; simp [pseudoFourierMode_apply, div_eq_inv_mul], map_smul]
  ext p; simp only [Pi.smul_apply, smul_eq_mul, hraw p]; ring

/-- At `c = 0`, every Fourier mode `E_ω` evolves as a single exponential with the symmetric
5-point stencil multiplier. -/
theorem pseudoFourierModeSol_zero_param_exact (N : ℕ) [NeZero N] (ω : ℤ) (t : ℝ) :
    pseudoFourierModeSol N 0 ω t =
      Complex.exp ((t : ℂ) * (((2 / (3 * bfdStep N ^ 2)) *
        (-(15 + cos (bfdStep N * ω)) + 16 * cos (bfdStep N * ω / 2)) : ℝ) : ℂ)) •
        pseudoFourierMode N ω := by
  let μ : ℂ := (((2 / (3 * bfdStep N ^ 2)) *
    (-(15 + cos (bfdStep N * ω)) + 16 * cos (bfdStep N * ω / 2)) : ℝ) : ℂ)
  let w : ℝ → (ZMod N × Fin 2 → ℂ) := fun τ ↦ Complex.exp ((τ : ℂ) * μ) • pseudoFourierMode N ω
  have hwd (τ : ℝ) : HasDerivAt w (pseudoFourierStencil N 0 (w τ)) τ := by
    convert (hasDerivAt_cexp_real_mul μ τ).smul_const (pseudoFourierMode N ω) using 1
    dsimp only [w]; rw [map_smul, pseudoFourierStencil_zero_mode, smul_smul, mul_comm]
  exact (congrFun (eq_pseudoFourierModeSol_of_hasDerivAt N 0 ω (by simp [w]) hwd) t).symm

/-- At `c = 0`, for resolved frequencies `0 ≤ ω` with `2 * ω ≤ N`, the exact multiplier agrees
with the principal symbol `bfdSymbol1 (bfdStep N) 0 ω`. -/
theorem pseudoFourierModeSol_zero_param {N : ℕ} [NeZero N] {ω : ℤ}
    (hω0 : 0 ≤ ω) (hωN : 2 * ω ≤ N) (t : ℝ) :
    pseudoFourierModeSol N 0 ω t =
      Complex.exp ((t : ℂ) * (bfdSymbol1 (bfdStep N) 0 ω : ℂ)) • pseudoFourierMode N ω := by
  rw [pseudoFourierModeSol_zero_param_exact]; congr 3; set h := bfdStep N
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hωr : 0 ≤ (ω : ℝ) := by exact_mod_cast hω0
  have harg0 : 0 ≤ h * ω / 2 := by dsimp only [h]; rw [bfdStep_def]; positivity
  have hcos_nonneg : 0 ≤ cos (h * ω / 2) := by
    refine Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ?_⟩
    dsimp only [h]; rw [bfdStep_def, show (2 * Real.pi / (N : ℝ)) * (ω : ℝ) / 2 =
      (Real.pi / 2) * (2 * (ω : ℝ) / (N : ℝ)) by ring]
    nlinarith [Real.pi_pos, (div_le_one hNpos).mpr (show 2 * (ω : ℝ) ≤ N by exact_mod_cast hωN)]
  have hΔ : bfdDelta h 0 ω = 16 * cos (h * ω / 2) := by
    rw [bfdDelta_def, bfdOmega_def, show (-cos (h * ↑ω / 2) * (16 - (7 + cos (h * ↑ω)) * 0)) ^ 2 +
      4 * 0 ^ 2 * sin (h * ↑ω / 2) ^ 6 = (16 * cos (h * ↑ω / 2)) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  rw [bfdSymbol1_def, hΔ]; push_cast; ring

end ModeSolution

end Papers.arxiv_2407_03338
