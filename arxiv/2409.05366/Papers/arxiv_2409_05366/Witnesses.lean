module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyu Liu, Wenlong Yang, "Asymptotic
   symmetry of solutions for reaction-diffusion equations via elliptic geometry",
   arXiv:2409.05366 (v1), https://arxiv.org/abs/2409.05366. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2409_05366.EllipticGeometry
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Intended-domain witnesses and sequence-convergence counterexamples

This module constructs an explicit strictly increasing, non-stationary positive radial solution of
the Dirichlet reaction-diffusion problem on `B_1(0) × (0, ∞)` for every dimension `N ≥ 2`, along
with two counterexamples on genuine carriers for the sequence-convergence lemma in the appendix of
Liu and Yang (`arXiv:2409.05366v1`), all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_05366.hemisphereProfile`, `Papers.arxiv_2409_05366.witnessSol`,
  `Papers.arxiv_2409_05366.clamp02`, `Papers.arxiv_2409_05366.witnessNonlinearity`,
  `Papers.arxiv_2409_05366.satisfiesF1_witnessNonlinearity`,
  `Papers.arxiv_2409_05366.satisfiesF2_witnessNonlinearity`,
  `Papers.arxiv_2409_05366.satisfiesF3_witnessNonlinearity`,
  `Papers.arxiv_2409_05366.isReactionDiffusionSolution_witnessSol`,
  `Papers.arxiv_2409_05366.witnessSol_pos_and_bounded`, and
  `Papers.arxiv_2409_05366.omegaLimitSet_witnessSol`: radial witness for `\label{main_theorem}`.
* `Papers.arxiv_2409_05366.oscPosNonlinearity`, `Papers.arxiv_2409_05366.oscNegNonlinearity`,
  `Papers.arxiv_2409_05366.counterexample_no_full_seq_convergence`, and
  `Papers.arxiv_2409_05366.counterexample_no_subseq_convergence_on_neg_u`: counterexamples for
  `\label{Convergence_of_sequences}`.

## Source correspondence

* `isReactionDiffusionSolution_witnessSol`, `witnessSol_pos_and_bounded`,
  `omegaLimitSet_witnessSol`: `\label{main_problem}`,
  `\label{main_theorem}` in `arXiv:2409.05366v1`.
* `counterexample_no_full_seq_convergence`, `counterexample_no_subseq_convergence_on_neg_u`:
  `\label{Convergence_of_sequences}` in `arXiv:2409.05366v1`.

## Formalization Notes

In `arXiv:2409.05366v1`, `\label{Convergence_of_sequences}` claims full-sequence uniform
convergence `f_k → f_∞` on `(0, 1) × [-M, M] × [1 - ε₀, 1 + ε₀]`; Ascoli-Arzelà gives convergence
only along a subsequence (`counterexample_no_full_seq_convergence`), and `(F2)` holds only for
`u > 0`, restricting subsequential convergence to compact subsets of
`(0, 1) × (0, M] × [1 - ε₀, 1 + ε₀]` (`counterexample_no_subseq_convergence_on_neg_u`).
-/

public section
noncomputable section
namespace Papers.arxiv_2409_05366

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### Part 1: Concrete Non-Degenerate Intended-Domain Witness for All `N ≥ 2` -/

/-- Conformal hemisphere profile `(1 - ‖x‖^2) (1 + ‖x‖^2)^{-N/2}` on `ℝ^N`. -/
def hemisphereProfile (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 - ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2))

theorem hemisphereProfile_def (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    hemisphereProfile N x = (1 - ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2)) := by rfl

/-- Strictly increasing non-stationary positive radial witness solution on `B_1(0) × (0, ∞)`. -/
def witnessSol (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) : ℝ :=
  (2 - (1 / 2 : ℝ) * Real.exp (-t)) * hemisphereProfile N x

theorem witnessSol_def (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    witnessSol N x t = (2 - (1 / 2 : ℝ) * Real.exp (-t)) * hemisphereProfile N x := by rfl

/-- Clamping function onto `[0, 2]`. -/
def clamp02 (v : ℝ) : ℝ := min (max v 0) 2

theorem clamp02_def (v : ℝ) : clamp02 v = min (max v 0) 2 := by rfl

/-- Reaction nonlinearity paired with `witnessSol N`. -/
def witnessNonlinearity (N : ℕ) (r s t : ℝ) : ℝ :=
  (1 + r ^ 2) ^ (-(((N : ℝ) + 2) / 2)) * ((1 / 2 : ℝ) * Real.exp (-t) * (1 - r ^ 4) +
    (N : ℝ) * ((N : ℝ) + 2) * clamp02 ((1 + r ^ 2) ^ (((N : ℝ) - 2) / 2) * s))

theorem witnessNonlinearity_def (N : ℕ) (r s t : ℝ) :
    witnessNonlinearity N r s t = (1 + r ^ 2) ^ (-(((N : ℝ) + 2) / 2)) *
      ((1 / 2 : ℝ) * Real.exp (-t) * (1 - r ^ 4) +
        (N : ℝ) * ((N : ℝ) + 2) * clamp02 ((1 + r ^ 2) ^ (((N : ℝ) - 2) / 2) * s)) := by rfl

private lemma clamp02_nonneg (v : ℝ) : 0 ≤ clamp02 v := le_min (le_max_right v 0) (by norm_num)
private lemma clamp02_le_two (v : ℝ) : clamp02 v ≤ 2 := min_le_right (max v 0) 2
private lemma clamp02_eq_self {v : ℝ} (h0 : 0 ≤ v) (h2 : v ≤ 2) : clamp02 v = v := by
  rw [clamp02, max_eq_left h0, min_eq_left h2]
private lemma clamp02_eq_two {v : ℝ} (h2 : 2 ≤ v) : clamp02 v = 2 := by
  rw [clamp02, max_eq_left (by linarith), min_eq_right h2]
private lemma cayley_le_one (r : ℝ) : (1 - r ^ 2) / (1 + r ^ 2) ≤ 1 :=
  (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg r])
private lemma one_add_sq_rpow_neg_le_one {p : ℝ} (hp : p ≤ 0) (r : ℝ) : (1 + r ^ 2) ^ p ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) hp
private lemma rpow_pos_mul_rpow_neg_cancel {x : ℝ} (hx : 0 < x) (p : ℝ) :
    x ^ p * x ^ (-p) = 1 := by rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]

private lemma abs_min_sub_min_le (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (a - b))] using
    abs_min_sub_min_le_max a c b c
private lemma abs_clamp02_sub_le (a b : ℝ) : |clamp02 a - clamp02 b| ≤ |a - b| :=
  (abs_min_sub_min_le (max a 0) (max b 0) 2).trans (abs_max_sub_max_le_abs a b 0)
private lemma mul_rpow_neg_cancel_left {x : ℝ} (hx : 0 < x) (p y : ℝ) :
    x ^ p * (x ^ (-p) * y) = y := by rw [← mul_assoc, rpow_pos_mul_rpow_neg_cancel hx p, one_mul]
private lemma self_le_rpow_of_le_one {d α : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1) : d ≤ d ^ α := by
  rcases eq_or_lt_of_le hd0 with rfl | hpos
  · rw [Real.zero_rpow hα0.ne']
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hd1 hα1

private lemma abs_sub_le_of_hasDerivAt_le {s : Set ℝ} (hs : Convex ℝ s) (f f' : ℝ → ℝ) (C : ℝ)
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (hC : ∀ x ∈ s, |f' x| ≤ C)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : |f x - f y| ≤ C * |x - y| := by
  simpa only [Real.norm_eq_abs] using hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ (hf z hz).hasDerivWithinAt)
    (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hC z hz) hy hx

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ Ma Mb dA dB : ℝ} (ha : |a₂| ≤ Ma) (hb : |b₁| ≤ Mb)
    (hda : |a₁ - a₂| ≤ dA) (hdb : |b₁ - b₂| ≤ dB) (hMa : 0 ≤ Ma) :
    |a₁ * b₁ - a₂ * b₂| ≤ dA * Mb + Ma * dB := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hda hb (abs_nonneg _) ((abs_nonneg _).trans hda))
    (mul_le_mul ha hdb (abs_nonneg _) hMa)

private lemma abs_one_add_sq_rpow_sub_le (p : ℝ) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Icc 0 1) (hr₂ : r₂ ∈ Set.Icc 0 1) :
    |(1 + r₁ ^ 2) ^ p - (1 + r₂ ^ 2) ^ p| ≤ (2 * |p| * 2 ^ |p - 1|) * |r₁ - r₂| := by
  refine abs_sub_le_of_hasDerivAt_le (convex_Icc 0 1) (fun r ↦ (1 + r ^ 2) ^ p)
    (fun r ↦ p * (1 + r ^ 2) ^ (p - 1) * (2 * r)) (2 * |p| * 2 ^ |p - 1|) (fun r _ ↦
      (Real.hasStrictDerivAt_rpow_const_of_ne (by positivity) p).hasDerivAt.comp r
        (((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow 2 r)).congr_deriv (by ring)))
    (fun r hr ↦ ?_) hr₁ hr₂
  have hpow := (Real.rpow_le_rpow_of_exponent_le (by nlinarith : 1 ≤ 1 + r ^ 2)
    (le_abs_self (p - 1))).trans
    (Real.rpow_le_rpow (by positivity) (by nlinarith [hr.1, hr.2] : 1 + r ^ 2 ≤ 2) (abs_nonneg _))
  have hr_abs : |2 * r| ≤ 2 := by rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2]
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + r ^ 2) ^ (p - 1))]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hpow (abs_nonneg p)) hr_abs (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

private lemma abs_clamp02_weight_sub_le {N : ℕ} (hN : 2 ≤ N) {u r₁ r₂ : ℝ} (hu : 0 < u)
    (hr₁ : r₁ ∈ Set.Icc 0 1) (hr₂ : r₂ ∈ Set.Icc 0 1) :
    |clamp02 ((1 + r₁ ^ 2) ^ (((N : ℝ) - 2) / 2) * u) -
        clamp02 ((1 + r₂ ^ 2) ^ (((N : ℝ) - 2) / 2) * u)| ≤
      (4 * |((N : ℝ) - 2) / 2| * 2 ^ |((N : ℝ) - 2) / 2 - 1|) * |r₁ - r₂| := by
  set p : ℝ := ((N : ℝ) - 2) / 2
  have hp0 : 0 ≤ p := by dsimp [p]; linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN]
  by_cases hu2 : 2 ≤ u
  · have hge : ∀ r : ℝ, 2 ≤ (1 + r ^ 2) ^ p * u := fun r ↦ by
      nlinarith [Real.one_le_rpow (by nlinarith : 1 ≤ 1 + r ^ 2) hp0]
    rw [clamp02_eq_two (hge r₁), clamp02_eq_two (hge r₂), sub_self, abs_zero]; positivity
  · push Not at hu2
    refine (abs_clamp02_sub_le _ _).trans ?_
    rw [← sub_mul, abs_mul, abs_of_pos hu, mul_comm]
    exact (mul_le_mul hu2.le (abs_one_add_sq_rpow_sub_le p hr₁ hr₂) (abs_nonneg _)
      (by norm_num)).trans_eq (by ring)

private lemma abs_conformal_clamp_diff_le (N : ℕ) (r a b : ℝ) {d : ℝ} (hab : |a - b| ≤ d)
    (hd : 0 ≤ d) :
    (1 + r ^ 2) ^ (-(((N : ℝ) + 2) / 2)) *
      |clamp02 ((1 + r ^ 2) ^ (((N : ℝ) - 2) / 2) * a) -
        clamp02 ((1 + r ^ 2) ^ (((N : ℝ) - 2) / 2) * b)| ≤ d := by
  set h : ℝ := (1 + r ^ 2) ^ (-(((N : ℝ) + 2) / 2)); set w : ℝ := (1 + r ^ 2) ^ (((N : ℝ) - 2) / 2)
  have hhw : h * w ≤ 1 := by
    rw [← Real.rpow_add (by positivity : 0 < 1 + r ^ 2),
      show -(((N : ℝ) + 2) / 2) + ((N : ℝ) - 2) / 2 = -2 by ring]
    exact one_add_sq_rpow_neg_le_one (by norm_num) r
  have hc : |clamp02 (w * a) - clamp02 (w * b)| ≤ w * d := (abs_clamp02_sub_le _ _).trans <| by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w)]
    exact mul_le_mul_of_nonneg_left hab (by positivity)
  exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ h)).trans <| by
    rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right hhw hd).trans_eq (one_mul _)

private lemma abs_cN_conformal_clamp_sub_le (N : ℕ) (r a b : ℝ) {d : ℝ} (hab : |a - b| ≤ d)
    (hd : 0 ≤ d) :
    |(N : ℝ) * ((N : ℝ) + 2) * ((1 + r ^ 2) ^ (-(((N : ℝ) + 2) / 2)) *
      (clamp02 ((1 + r ^ 2) ^ (((N : ℝ) - 2) / 2) * a) -
        clamp02 ((1 + r ^ 2) ^ (((N : ℝ) - 2) / 2) * b)))| ≤ (N : ℝ) * ((N : ℝ) + 2) * d := by
  have hcN : 0 ≤ (N : ℝ) * ((N : ℝ) + 2) := by positivity
  rw [abs_mul ((N : ℝ) * ((N : ℝ) + 2)), abs_of_nonneg hcN, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (1 + r ^ 2) ^ (-(((N : ℝ) + 2) / 2)))]
  exact mul_le_mul_of_nonneg_left (abs_conformal_clamp_diff_le N r a b hab hd) hcN

private lemma satisfiesF2_of_conformal_decomp {N : ℕ} (hN : 2 ≤ N) (f : ℝ → ℝ → ℝ → ℝ)
    (θ : ℝ → ℝ) (m : ℝ → ℝ → ℝ) {Mθ Lθ Mm Lm : ℝ}
    (hMθ : 0 ≤ Mθ) (hLθ : 0 ≤ Lθ) (hMm : 0 ≤ Mm) (hLm : 0 ≤ Lm)
    (hf : ∀ u > 0, ∀ r ∈ Set.Ioo 0 1, ∀ t ≥ 0, f r u t = (1 + r ^ 2) ^ (-(((N : ℝ) + 2) / 2)) *
      ((N : ℝ) * ((N : ℝ) + 2) * clamp02 ((1 + r ^ 2) ^ (((N : ℝ) - 2) / 2) * u) + θ t * m r u))
    (hθ_bd : ∀ t ≥ 0, |θ t| ≤ Mθ) (hθ_lip : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, |θ t₁ - θ t₂| ≤ Lθ * |t₁ - t₂|)
    (hm_bd : ∀ u > 0, ∀ r ∈ Set.Ioo 0 1, |m r u| ≤ Mm)
    (hm_lip : ∀ u > 0, ∀ r₁ ∈ Set.Ioo 0 1, ∀ r₂ ∈ Set.Ioo 0 1,
      |m r₁ u - m r₂ u| ≤ Lm * |r₁ - r₂|) : SatisfiesF2 f := by
  set q : ℝ := -(((N : ℝ) + 2) / 2); set p : ℝ := ((N : ℝ) - 2) / 2
  set Lh : ℝ := 2 * |q| * 2 ^ |q - 1|; set Lc : ℝ := 4 * |p| * 2 ^ |p - 1|
  set cN : ℝ := (N : ℝ) * ((N : ℝ) + 2); have hcN : 0 ≤ cN := by dsimp [cN]; positivity
  set K_r : ℝ := Lh * (2 * cN + Mθ * Mm) + (cN * Lc + Mθ * Lm); set K_t : ℝ := Lθ * Mm
  have hKr : 0 ≤ K_r := by dsimp [K_r, Lh, Lc, cN]; positivity
  have hKt : 0 ≤ K_t := by dsimp [K_t]; positivity
  refine ⟨1 / 2, 1, K_r + 2 * K_t, by norm_num, by norm_num, by norm_num, by positivity, ?_⟩
  intro τ _ u hu r₁ hr₁ r₂ hr₂ t₁ ht₁ t₂ ht₂
  have ht₁0 : 0 ≤ t₁ := (le_max_left 0 (τ - 1)).trans ht₁.1
  have ht₂0 : 0 ≤ t₂ := (le_max_left 0 (τ - 1)).trans ht₂.1
  have hr₁c : r₁ ∈ Set.Icc 0 1 := ⟨hr₁.1.le, hr₁.2.le⟩
  have hr₂c : r₂ ∈ Set.Icc 0 1 := ⟨hr₂.1.le, hr₂.2.le⟩
  set B : ℝ → ℝ → ℝ := fun r t ↦ cN * clamp02 ((1 + r ^ 2) ^ p * u) + θ t * m r u
  have hh₂ : |(1 + r₂ ^ 2) ^ q| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact one_add_sq_rpow_neg_le_one (by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) N]) r₂
  have hB₁ : |B r₁ t₁| ≤ 2 * cN + Mθ * Mm := (abs_add_le _ _).trans <| add_le_add
    (by rw [abs_mul cN, abs_of_nonneg hcN, abs_of_nonneg (clamp02_nonneg _)]
        nlinarith [clamp02_le_two ((1 + r₁ ^ 2) ^ p * u)])
    (by rw [abs_mul]; exact mul_le_mul (hθ_bd t₁ ht₁0) (hm_bd u hu r₁ hr₁) (abs_nonneg _) hMθ)
  have hR_lip := abs_mul_sub_mul_le (hθ_bd t₂ ht₂0) (hm_bd u hu r₁ hr₁) (hθ_lip t₁ ht₁0 t₂ ht₂0)
    (hm_lip u hu r₁ hr₁ r₂ hr₂) hMθ
  have hdB : |B r₁ t₁ - B r₂ t₂| ≤ (cN * Lc + Mθ * Lm) * |r₁ - r₂| + K_t * |t₁ - t₂| := by
    have hc_lip : |cN * (clamp02 ((1 + r₁ ^ 2) ^ p * u) - clamp02 ((1 + r₂ ^ 2) ^ p * u))| ≤
        cN * (Lc * |r₁ - r₂|) := by
      rw [abs_mul cN, abs_of_nonneg hcN]
      exact mul_le_mul_of_nonneg_left (abs_clamp02_weight_sub_le hN hu hr₁c hr₂c) hcN
    rw [show B r₁ t₁ - B r₂ t₂ = cN * (clamp02 ((1 + r₁ ^ 2) ^ p * u) -
      clamp02 ((1 + r₂ ^ 2) ^ p * u)) + (θ t₁ * m r₁ u - θ t₂ * m r₂ u) by dsimp [B]; ring]
    have htri := abs_add_le (cN * (clamp02 ((1 + r₁ ^ 2) ^ p * u) -
      clamp02 ((1 + r₂ ^ 2) ^ p * u))) (θ t₁ * m r₁ u - θ t₂ * m r₂ u)
    dsimp [K_t]; linarith
  have htot : |f r₁ u t₁ - f r₂ u t₂| ≤ K_r * |r₁ - r₂| + K_t * |t₁ - t₂| := by
    rw [hf u hu r₁ hr₁ t₁ ht₁0, hf u hu r₂ hr₂ t₂ ht₂0]
    have hp := abs_mul_sub_mul_le hh₂ hB₁ (abs_one_add_sq_rpow_sub_le q hr₁c hr₂c) hdB zero_le_one
    linarith [show Lh * |r₁ - r₂| * (2 * cN + Mθ * Mm) +
      1 * ((cN * Lc + Mθ * Lm) * |r₁ - r₂| + K_t * |t₁ - t₂|) =
      K_r * |r₁ - r₂| + K_t * |t₁ - t₂| by dsimp [K_r]; ring]
  have hr_pow := self_le_rpow_of_le_one (d := |r₁ - r₂|) (α := 1 / 2) (abs_nonneg _)
    (abs_le.2 ⟨by linarith [hr₁.1, hr₂.2], by linarith [hr₁.2, hr₂.1]⟩) (by norm_num) (by norm_num)
  have hdt2 : |t₁ - t₂| ≤ 2 := abs_le.2 ⟨by linarith [(le_max_right 0 (τ - 1)).trans ht₁.1, ht₂.2],
    by linarith [ht₁.2, (le_max_right 0 (τ - 1)).trans ht₂.1]⟩
  have ht_pow : |t₁ - t₂| ≤ 2 * |t₁ - t₂| ^ ((1 / 2 : ℝ) / 2) := by
    have hhalf := (self_le_rpow_of_le_one (d := |t₁ - t₂| / 2) (α := (1 / 2 : ℝ) / 2)
      (by positivity) (by linarith) (by norm_num) (by norm_num)).trans
      (Real.rpow_le_rpow (y := |t₁ - t₂|) (by positivity)
        (by linarith [abs_nonneg (t₁ - t₂)]) (by norm_num))
    linarith
  have h1 : 0 ≤ |r₁ - r₂| ^ (1 / 2 : ℝ) := by positivity
  have h2 : 0 ≤ |t₁ - t₂| ^ ((1 / 2 : ℝ) / 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hr_pow hKr, mul_le_mul_of_nonneg_left ht_pow hKt]

/-- Condition `(F1)` holds for `witnessNonlinearity N`. -/
theorem satisfiesF1_witnessNonlinearity {N : ℕ} : SatisfiesF1 (witnessNonlinearity N) :=
  fun _ _ ↦ ⟨(N : ℝ) * ((N : ℝ) + 2), by positivity, fun r _ u₁ _ u₂ _ t _ ↦ by
    rw [show witnessNonlinearity N r u₁ t - witnessNonlinearity N r u₂ t =
      (N : ℝ) * ((N : ℝ) + 2) * ((1 + r ^ 2) ^ (-(((N : ℝ) + 2) / 2)) *
        (clamp02 ((1 + r ^ 2) ^ (((N : ℝ) - 2) / 2) * u₁) -
          clamp02 ((1 + r ^ 2) ^ (((N : ℝ) - 2) / 2) * u₂))) by
      simp only [witnessNonlinearity_def]; ring]
    exact abs_cN_conformal_clamp_sub_le N r u₁ u₂ le_rfl (abs_nonneg _)⟩

/-- Condition `(F2)` holds for `witnessNonlinearity N` whenever `2 ≤ N`. -/
theorem satisfiesF2_witnessNonlinearity {N : ℕ} (hN : 2 ≤ N) :
    SatisfiesF2 (witnessNonlinearity N) := by
  refine satisfiesF2_of_conformal_decomp hN (witnessNonlinearity N)
    (fun t ↦ (1 / 2 : ℝ) * Real.exp (-t)) (fun r _ ↦ 1 - r ^ 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_le_one
    (by norm_num : (0 : ℝ) ≤ 4) (fun _ _ _ _ _ _ ↦ by simp only [witnessNonlinearity_def]; ring)
    (fun t ht ↦ by
      rw [abs_of_pos (by positivity)]; linarith [Real.exp_le_one_iff.2 (by linarith : -t ≤ 0)])
    (fun t₁ ht₁ t₂ ht₂ ↦ ?_)
    (fun _ _ r hr ↦ by
      rw [abs_of_nonneg (by linarith [pow_le_one₀ (n := 4) hr.1.le hr.2.le])]
      linarith [pow_nonneg hr.1.le 4])
    (fun _ _ r₁ hr₁ r₂ hr₂ ↦ ?_)
  · have h := abs_sub_le_of_hasDerivAt_le (convex_Ici 0) (fun t ↦ Real.exp (-t))
      (fun t ↦ Real.exp (-t) * -1) 1 (fun t _ ↦ (hasDerivAt_id t).neg.exp)
      (fun t (ht : 0 ≤ t) ↦ by
        rw [mul_neg_one, abs_neg, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 (by linarith)) ht₁ ht₂
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  · rw [show (1 - r₁ ^ 4) - (1 - r₂ ^ 4) = -(r₁ - r₂) * ((r₁ + r₂) * (r₁ ^ 2 + r₂ ^ 2)) by ring,
      abs_mul, abs_neg, mul_comm,
      abs_of_nonneg (mul_nonneg (by linarith [hr₁.1, hr₂.1]) (by positivity))]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2, sq_nonneg r₁, sq_nonneg r₂]) (abs_nonneg _)

/-- Condition `(F3)` holds for `witnessNonlinearity N`. -/
theorem satisfiesF3_witnessNonlinearity {N : ℕ} : SatisfiesF3 N (witnessNonlinearity N) := by
  intro t _ u _ r₁ hr₁ r₂ _ hr₁₂
  have heval : ∀ r : ℝ, (1 + r ^ 2) ^ (((N : ℝ) + 2) / 2) *
      witnessNonlinearity N r ((1 + r ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * u) t =
      (1 / 2 : ℝ) * Real.exp (-t) * (1 - r ^ 4) + (N : ℝ) * ((N : ℝ) + 2) * clamp02 u := fun r ↦ by
    rw [witnessNonlinearity_def, mul_rpow_neg_cancel_left (by positivity) _ _,
      mul_rpow_neg_cancel_left (by positivity) _ _]
  rw [heval r₂, heval r₁]; nlinarith [pow_le_pow_left₀ hr₁.1.le hr₁₂ 4, Real.exp_pos (-t)]

private lemma contDiff_hemisphereProfile (N : ℕ) (m : ℕ) : ContDiff ℝ m (hemisphereProfile N) :=
  (contDiff_const.sub (contDiff_norm_sq ℝ)).mul
    ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun _ ↦ by positivity)

private lemma hasDerivAt_one_add_rpow {s : ℝ} (hs : 0 < 1 + s) (q : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t) ^ q) (q * (1 + s) ^ (q - 1)) s :=
  ((Real.hasStrictDerivAt_rpow_const_of_ne hs.ne' q).hasDerivAt.comp s
    (((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).congr_deriv (by ring))).congr_deriv
    (mul_one _)

private lemma gradient_and_laplacian_hemisphereProfile (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    ∇ (hemisphereProfile N) x =
        (2 * (2 * (-((N : ℝ) / 2)) * (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2) - 1) -
          (-((N : ℝ) / 2) + 1) * (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2)))) • x ∧
      Δ (hemisphereProfile N) x = -(N : ℝ) * ((N : ℝ) + 2) * (1 - ‖x‖ ^ 2) *
        (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) + 4) / 2)) := by
  set p : ℝ := -((N : ℝ) / 2); set r2 : ℝ := 1 + ‖x‖ ^ 2; have hr2_pos : 0 < r2 := by positivity
  set G : ℝ → ℝ := fun s ↦ 2 * (1 + s) ^ p - (1 + s) ^ (p + 1)
  have hcomp : hemisphereProfile N = G ∘ fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2 := by
    ext y; simp only [Function.comp_apply, hemisphereProfile_def, G, p]
    rw [Real.rpow_add_one (by positivity : (1 + ‖y‖ ^ 2) ≠ 0)]; ring
  have h1s : ContDiffAt ℝ 2 (fun s : ℝ ↦ 1 + s) (‖x‖ ^ 2) := contDiffAt_const.add contDiffAt_id
  have hG_cd : ContDiffAt ℝ 2 G (‖x‖ ^ 2) :=
    (contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hr2_pos.ne').comp _ h1s)).sub
      ((Real.contDiffAt_rpow_const_of_ne hr2_pos.ne').comp _ h1s)
  have hG_hd : ∀ s : ℝ, 0 < 1 + s →
      HasDerivAt G (2 * p * (1 + s) ^ (p - 1) - (p + 1) * (1 + s) ^ p) s := fun s hs ↦
    (((hasDerivAt_one_add_rpow hs p).const_mul 2).sub
      (hasDerivAt_one_add_rpow hs (p + 1))).congr_deriv (by rw [add_sub_cancel_right]; ring)
  have hG_d1 : deriv G =ᶠ[𝓝 (‖x‖ ^ 2)]
      fun s ↦ 2 * p * (1 + s) ^ (p - 1) - (p + 1) * (1 + s) ^ p := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
      hr2_pos] with s hs using (hG_hd s hs).deriv
  have hG_d2 : deriv (deriv G) (‖x‖ ^ 2) =
      2 * p * (p - 1) * r2 ^ (p - 2) - (p + 1) * p * r2 ^ (p - 1) := by
    rw [hG_d1.deriv_eq]
    exact ((((hasDerivAt_one_add_rpow hr2_pos (p - 1)).const_mul (2 * p)).sub
      ((hasDerivAt_one_add_rpow hr2_pos p).const_mul (p + 1))).congr_deriv
        (by dsimp [r2]; ring_nf)).deriv
  have hgrad_q : HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    convert TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin N)) 2 0 x using 1
    ext y; ring
  refine ⟨?_, ?_⟩
  · have hgrad := HasDerivAt.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2)
      (hG_hd (‖x‖ ^ 2) hr2_pos) hgrad_q
    rw [hcomp, hgrad.gradient, smul_smul]; congr 1; ring
  · rw [hcomp, ContDiffAt.laplacian_comp (F := G)
      (q := fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖ ^ 2) hG_cd (contDiff_norm_sq ℝ).contDiffAt,
      hG_d2, hG_d1.eq_of_nhds, TauCeti.laplacian_norm_sq, hgrad_q.gradient, norm_smul]
    simp only [finrank_euclideanSpace_fin, Real.norm_ofNat]
    have hp1 : r2 ^ (p - 1) = r2 * r2 ^ (p - 2) := by
      rw [mul_comm, ← Real.rpow_add_one hr2_pos.ne']; congr 1; ring
    have hp0 : r2 ^ p = r2 ^ 2 * r2 ^ (p - 2) := by
      rw [mul_comm, ← Real.rpow_natCast r2 2, ← Real.rpow_add hr2_pos]; congr 1; ring
    change _ * (2 * ‖x‖) ^ 2 + (2 * p * r2 ^ (p - 1) - (p + 1) * r2 ^ p) * (2 * (N : ℝ)) =
      -(N : ℝ) * ((N : ℝ) + 2) * (1 - ‖x‖ ^ 2) * r2 ^ (-(((N : ℝ) + 4) / 2))
    rw [hp1, hp0, show p - 2 = -(((N : ℝ) + 4) / 2) by dsimp [p]; ring,
      show ‖x‖ ^ 2 = r2 - 1 by dsimp [r2]; ring]
    dsimp [p]; ring

private lemma isParabolicC21On_mul_hemisphereProfile {N : ℕ} {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) :
    IsParabolicC21On (Metric.ball 0 1) (Set.Ioi 0) (fun x t ↦ a t * hemisphereProfile N x) := by
  have ht : IsParabolicC21On (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) (Set.Ioi 0)
      (fun _ t ↦ a t) := by
    refine ⟨(ha.continuous.comp continuous_snd).continuousOn, fun _ _ _ _ ↦ contDiffAt_const,
      fun _ _ t _ ↦ ha.differentiable one_ne_zero t,
      (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ))).congr
        (fun p _ ↦ fderiv_const_apply (a p.2)), ?_,
      ((ha.continuous_deriv le_rfl).comp continuous_snd).continuousOn⟩
    refine (continuousOn_const (c :=
      (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ))).congr fun p _ ↦ ?_
    have h0 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin N) ↦ a p.2) =
        fun _ ↦ (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) := by ext y v; simp [fderiv_const_apply]
    rw [h0, fderiv_const_apply]
  convert ht.mul_spatial (fun x _ ↦ (contDiff_hemisphereProfile N 2).contDiffAt) using 1
  ext x t; exact mul_comm _ _

private lemma hemisphereProfile_bounds {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    (x ∈ Metric.ball 0 1 → 0 < hemisphereProfile N x ∧ hemisphereProfile N x ≤ 1) ∧
      (x ∈ Metric.closedBall 0 1 → 0 ≤ hemisphereProfile N x ∧ hemisphereProfile N x ≤ 1) ∧
      (x ∈ Metric.sphere 0 1 → hemisphereProfile N x = 0) := by
  have hpow_pos : 0 < (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2)) := by positivity
  have hpow_le := one_add_sq_rpow_neg_le_one (by linarith [Nat.cast_nonneg (α := ℝ) N] :
    -((N : ℝ) / 2) ≤ 0) ‖x‖
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ by simp [hemisphereProfile_def,
    mem_sphere_zero_iff_norm.1 hx]⟩
  · have hnorm : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    exact ⟨by rw [hemisphereProfile_def]; exact mul_pos (by nlinarith [norm_nonneg x]) hpow_pos,
      by rw [hemisphereProfile_def]; nlinarith [sq_nonneg ‖x‖]⟩
  · have hnorm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    refine ⟨?_, by rw [hemisphereProfile_def]; nlinarith [sq_nonneg ‖x‖]⟩
    rw [hemisphereProfile_def]; exact mul_nonneg (by nlinarith [norm_nonneg x]) hpow_pos.le

private lemma conformalWeight_mul_hemisphereProfile (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    (1 + ‖x‖ ^ 2) ^ (((N : ℝ) - 2) / 2) * hemisphereProfile N x =
      (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := by
  rw [hemisphereProfile_def, mul_left_comm, ← Real.rpow_add (by positivity : 0 < 1 + ‖x‖ ^ 2),
    show ((N : ℝ) - 2) / 2 + -((N : ℝ) / 2) = -1 by ring, Real.rpow_neg_one, div_eq_mul_inv]
private lemma deriv_witnessSol_time (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    deriv (witnessSol N x) t = (1 / 2 : ℝ) * Real.exp (-t) * hemisphereProfile N x :=
  ((((hasDerivAt_const t (2 : ℝ)).sub (((hasDerivAt_id t).neg.exp).const_mul
    (1 / 2 : ℝ))).congr_deriv (by dsimp; ring)).mul_const (hemisphereProfile N x)).deriv

/-- `witnessSol N` solves the Dirichlet reaction-diffusion problem with `witnessNonlinearity N`. -/
theorem isReactionDiffusionSolution_witnessSol {N : ℕ} :
    IsReactionDiffusionSolution (witnessNonlinearity N) (witnessSol N) := by
  have ha_cd : ContDiff ℝ 1 (fun t : ℝ ↦ 2 - (1 / 2 : ℝ) * Real.exp (-t)) :=
    contDiff_const.sub (contDiff_const.mul (Real.contDiff_exp.comp contDiff_id.neg))
  refine ⟨isParabolicC21On_mul_hemisphereProfile ha_cd, ((ha_cd.continuous.comp continuous_snd).mul
    ((contDiff_hemisphereProfile N 2).continuous.comp continuous_fst)).continuousOn,
    fun x hx t ht ↦ ?_, fun x hx _ _ ↦ by simp [witnessSol_def, hemisphereProfile_bounds.2.2 hx]⟩
  set a : ℝ := 2 - (1 / 2 : ℝ) * Real.exp (-t); have hr2 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hlap_u : Δ (fun y ↦ witnessSol N y t) x =
      a * (-(N : ℝ) * ((N : ℝ) + 2) * (1 - ‖x‖ ^ 2) *
        (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) + 4) / 2))) := by
    change Δ (fun y ↦ a * hemisphereProfile N y) x = _
    rw [(contDiffAt_const (c := a)).laplacian_fun_mul (contDiff_hemisphereProfile N 2).contDiffAt,
      (gradient_and_laplacian_hemisphereProfile N x).2]; simp
  have hnorm : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  have ha0 : 0 ≤ 2 - (1 / 2 : ℝ) * Real.exp (-t) := by
    linarith [Real.exp_le_one_iff.2 (by linarith : -t ≤ 0)]
  have hq0 : 0 ≤ (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := div_nonneg (by nlinarith [norm_nonneg x]) hr2.le
  have hclamp : clamp02 ((1 + ‖x‖ ^ 2) ^ (((N : ℝ) - 2) / 2) * witnessSol N x t) =
      a * ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) := by
    rw [witnessSol_def, mul_left_comm, conformalWeight_mul_hemisphereProfile]
    exact clamp02_eq_self (mul_nonneg ha0 hq0) (by nlinarith [cayley_le_one ‖x‖, Real.exp_pos (-t)])
  have hp_exp : (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) + 2) / 2)) * (1 + ‖x‖ ^ 2) =
      (1 + ‖x‖ ^ 2) ^ (-((N : ℝ) / 2)) := by rw [← Real.rpow_add_one hr2.ne']; congr 1; ring
  have hp_lap : (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) + 2) / 2)) / (1 + ‖x‖ ^ 2) =
      (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) + 4) / 2)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hr2]; congr 1; ring
  rw [deriv_witnessSol_time, hlap_u, witnessNonlinearity_def, hclamp, hemisphereProfile_def,
    show 1 - ‖x‖ ^ 4 = (1 - ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) by ring, ← hp_exp, ← hp_lap]
  dsimp [a]; ring

private lemma norm_gradient_hemisphereProfile_le (N : ℕ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.ball 0 1) : ‖∇ (hemisphereProfile N) x‖ ≤ 4 * (N : ℝ) + 2 := by
  rw [(gradient_and_laplacian_hemisphereProfile N x).1, norm_smul, Real.norm_eq_abs]
  set p : ℝ := -((N : ℝ) / 2)
  have hp1_le := one_add_sq_rpow_neg_le_one
    (by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) N] : p - 1 ≤ 0) ‖x‖
  have hp0_le := one_add_sq_rpow_neg_le_one
    (by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) N] : p ≤ 0) ‖x‖
  have h1 : |2 * p * (1 + ‖x‖ ^ 2) ^ (p - 1)| ≤ (N : ℝ) := by
    rw [show 2 * p = -(N : ℝ) by dsimp [p]; ring, abs_mul (-(N : ℝ)), abs_neg,
      abs_of_nonneg (Nat.cast_nonneg N), abs_of_pos (by positivity)]; nlinarith
  have h2 : |(p + 1) * (1 + ‖x‖ ^ 2) ^ p| ≤ (N : ℝ) + 1 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (1 + ‖x‖ ^ 2) ^ p)]
    have habs : |p + 1| ≤ (N : ℝ) + 1 := by
      dsimp [p]; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) N]
    nlinarith [abs_nonneg (p + 1)]
  have hc_le : |2 * (2 * p * (1 + ‖x‖ ^ 2) ^ (p - 1) - (p + 1) * (1 + ‖x‖ ^ 2) ^ p)| ≤
      4 * (N : ℝ) + 2 := by
    rw [abs_mul, abs_of_pos two_pos]
    linarith [abs_sub (2 * p * (1 + ‖x‖ ^ 2) ^ (p - 1)) ((p + 1) * (1 + ‖x‖ ^ 2) ^ p)]
  exact (mul_le_mul hc_le (mem_ball_zero_iff.1 hx).le (norm_nonneg x) (by positivity)).trans_eq
    (mul_one _)

/-- Positivity, uniform boundedness, strict non-stationarity, and spatial gradient bound of
`witnessSol N`. -/
theorem witnessSol_pos_and_bounded {N : ℕ} :
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0, 0 < witnessSol N x t) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t ≥ 0,
        |witnessSol N x t| ≤ 2) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
        0 < deriv (witnessSol N x) t ∧ deriv (witnessSol N x) t ≤ 1 / 2) ∧
      (∃ B_grad ≥ 0, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
        ‖∇ (fun y ↦ witnessSol N y t) x‖ ≤ B_grad) := by
  refine ⟨fun x hx t ht ↦ mul_pos (by linarith [Real.exp_lt_one_iff.2 (by linarith : -t < 0)])
      (hemisphereProfile_bounds.1 hx).1,
    fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_,
    ⟨2 * (4 * (N : ℝ) + 2), by positivity, fun x hx t ht ↦ ?_⟩⟩
  · have hh := hemisphereProfile_bounds.2.1 hx
    rw [witnessSol_def, abs_of_nonneg (mul_nonneg
      (by linarith [Real.exp_le_one_iff.2 (by linarith : -t ≤ 0)]) hh.1)]
    nlinarith [Real.exp_le_one_iff.2 (by linarith : -t ≤ 0), Real.exp_pos (-t)]
  · have hh := hemisphereProfile_bounds.1 hx; rw [deriv_witnessSol_time]
    exact ⟨mul_pos (by positivity) hh.1,
      by nlinarith [Real.exp_le_one_iff.2 (by linarith : -t ≤ 0), Real.exp_pos (-t)]⟩
  · set a : ℝ := 2 - (1 / 2 : ℝ) * Real.exp (-t)
    have hgrad_smul : ∇ (fun y ↦ witnessSol N y t) x = a • ∇ (hemisphereProfile N) x := by
      have hd := (contDiff_hemisphereProfile N 2).contDiffAt.differentiableAt (x := x) (by norm_num)
      apply (toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
      rw [toDual_gradient, show (fun y ↦ witnessSol N y t) = fun y ↦ a * hemisphereProfile N y
        from rfl, fderiv_const_mul hd a, map_smul, toDual_gradient]
    have ha_le : |a| ≤ 2 := by
      rw [abs_of_nonneg (by dsimp [a]; linarith [Real.exp_le_one_iff.2 (by linarith : -t ≤ 0)])]
      dsimp [a]; linarith [Real.exp_pos (-t)]
    rw [hgrad_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ha_le (norm_gradient_hemisphereProfile_le N hx) (norm_nonneg _) (by norm_num)

/-- The `ω`-limit set of `witnessSol N` contains `2 * hemisphereProfile N` with value `2` at `0`. -/
theorem omegaLimitSet_witnessSol {N : ℕ} :
    (fun x ↦ 2 * hemisphereProfile N x) ∈ omegaLimitSet (witnessSol N) ∧
      (fun x : EuclideanSpace ℝ (Fin N) ↦ 2 * hemisphereProfile N x) 0 = 2 ∧
      (fun x : EuclideanSpace ℝ (Fin N) ↦ 2 * hemisphereProfile N x) 0 ≠ 0 := by
  have h0 : (fun x : EuclideanSpace ℝ (Fin N) ↦ 2 * hemisphereProfile N x) 0 = 2 := by
    simp [hemisphereProfile_def]
  refine ⟨⟨(continuous_const.mul (contDiff_hemisphereProfile N 2).continuous).continuousOn,
    fun x hx ↦ by simp [hemisphereProfile_bounds.2.2 hx],
    fun k : ℕ ↦ (k : ℝ), tendsto_natCast_atTop_atTop,
    Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_⟩, h0, by rw [h0]; norm_num⟩
  have hexp0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * Real.exp (-(k : ℝ))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul (1 / 2 : ℝ))
  filter_upwards [(Metric.tendsto_nhds.1 hexp0) ε hε] with k hk x hx
  rw [Real.dist_eq, sub_zero] at hk; have hh := hemisphereProfile_bounds.2.1 hx
  rw [Real.dist_eq, show 2 * hemisphereProfile N x - witnessSol N x (k : ℝ) =
    (1 / 2 : ℝ) * Real.exp (-(k : ℝ)) * hemisphereProfile N x by simp only [witnessSol_def]; ring,
    abs_mul, abs_of_nonneg hh.1]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh.2 (abs_nonneg _)) (by linarith)

/-! ### Part 2: Counterexamples on Genuine Carriers for `\label{Convergence_of_sequences}` -/

/-- Reaction nonlinearity with slowly oscillating time dependence away from the stationary
solution curve, refuting full-sequence convergence of `f_k` without subsequence extraction. -/
def oscPosNonlinearity (N : ℕ) (r s t : ℝ) : ℝ :=
  (1 + r ^ 2) ^ (-(((N : ℝ) + 2) / 2)) *
    ((N : ℝ) * ((N : ℝ) + 2) * clamp02 ((1 + r ^ 2) ^ (((N : ℝ) - 2) / 2) * max s 0) +
      (1 + Real.sin (Real.log (max t 0 + 1))) *
        max 0 ((1 - r ^ 2) / (1 + r ^ 2) - clamp02 ((1 + r ^ 2) ^ (((N : ℝ) - 2) / 2) * max s 0)))

theorem oscPosNonlinearity_def (N : ℕ) (r s t : ℝ) :
    oscPosNonlinearity N r s t = (1 + r ^ 2) ^ (-(((N : ℝ) + 2) / 2)) *
      ((N : ℝ) * ((N : ℝ) + 2) * clamp02 ((1 + r ^ 2) ^ (((N : ℝ) - 2) / 2) * max s 0) +
        (1 + Real.sin (Real.log (max t 0 + 1))) * max 0 ((1 - r ^ 2) / (1 + r ^ 2) -
          clamp02 ((1 + r ^ 2) ^ (((N : ℝ) - 2) / 2) * max s 0))) := by rfl

private lemma satisfiesF1_oscPosNonlinearity {N : ℕ} : SatisfiesF1 (oscPosNonlinearity N) := by
  intro _ _
  refine ⟨(N : ℝ) * ((N : ℝ) + 2) + 2, by positivity, fun r _ u₁ _ u₂ _ t _ ↦ ?_⟩
  set h : ℝ := (1 + r ^ 2) ^ (-(((N : ℝ) + 2) / 2)); set w : ℝ := (1 + r ^ 2) ^ (((N : ℝ) - 2) / 2)
  set q : ℝ := (1 - r ^ 2) / (1 + r ^ 2); set θ : ℝ := 1 + Real.sin (Real.log (max t 0 + 1))
  set c₁ : ℝ := clamp02 (w * max u₁ 0); set c₂ : ℝ := clamp02 (w * max u₂ 0)
  have hc_h := abs_conformal_clamp_diff_le N r (max u₁ 0) (max u₂ 0)
    (abs_max_sub_max_le_abs u₁ u₂ 0) (abs_nonneg _)
  have h1 := abs_cN_conformal_clamp_sub_le N r (max u₁ 0) (max u₂ 0)
    (abs_max_sub_max_le_abs u₁ u₂ 0) (abs_nonneg _)
  have hm_sub : |max (q - c₁) 0 - max (q - c₂) 0| ≤ |c₁ - c₂| := by
    simpa only [show (q - c₁) - (q - c₂) = -(c₁ - c₂) by ring, abs_neg] using
      abs_max_sub_max_le_abs (q - c₁) (q - c₂) 0
  have hθ : |θ| ≤ 2 := by
    rw [abs_of_nonneg (by dsimp [θ]; linarith [Real.neg_one_le_sin (Real.log (max t 0 + 1))])]
    dsimp [θ]; linarith [Real.sin_le_one (Real.log (max t 0 + 1))]
  have h2 : |θ * (h * (max (q - c₁) 0 - max (q - c₂) 0))| ≤ 2 * |u₁ - u₂| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h)]
    exact mul_le_mul hθ ((mul_le_mul_of_nonneg_left hm_sub (by positivity)).trans hc_h)
      (by positivity) (by norm_num)
  rw [show oscPosNonlinearity N r u₁ t - oscPosNonlinearity N r u₂ t =
      (N : ℝ) * ((N : ℝ) + 2) * (h * (c₁ - c₂)) + θ * (h * (max (q - c₁) 0 - max (q - c₂) 0)) by
    simp only [oscPosNonlinearity_def, h, w, q, c₁, c₂, θ, max_comm (0 : ℝ)]; ring]
  linarith [abs_add_le ((N : ℝ) * ((N : ℝ) + 2) * (h * (c₁ - c₂)))
    (θ * (h * (max (q - c₁) 0 - max (q - c₂) 0)))]

private lemma satisfiesF2_oscPosNonlinearity {N : ℕ} (hN : 2 ≤ N) :
    SatisfiesF2 (oscPosNonlinearity N) := by
  set p : ℝ := ((N : ℝ) - 2) / 2; set Lc : ℝ := 4 * |p| * 2 ^ |p - 1|
  refine satisfiesF2_of_conformal_decomp hN (oscPosNonlinearity N)
    (fun t ↦ 1 + Real.sin (Real.log (t + 1)))
    (fun r u ↦ max 0 ((1 - r ^ 2) / (1 + r ^ 2) - clamp02 ((1 + r ^ 2) ^ p * u)))
    (by norm_num : (0 : ℝ) ≤ 2) zero_le_one zero_le_one (by dsimp [Lc]; positivity : 0 ≤ 4 + Lc)
    (fun u hu _ _ t ht ↦ by simp [oscPosNonlinearity_def, max_eq_left hu.le, max_eq_left ht, p])
    (fun t _ ↦ by
      rw [abs_of_nonneg (by linarith [Real.neg_one_le_sin (Real.log (t + 1))])]
      linarith [Real.sin_le_one (Real.log (t + 1))])
    (fun t₁ ht₁ t₂ ht₂ ↦ ?_)
    (fun u _ r _ ↦ by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one
        (by linarith [cayley_le_one r, clamp02_nonneg ((1 + r ^ 2) ^ p * u)]))
    (fun u hu r₁ hr₁ r₂ hr₂ ↦ ?_)
  · simpa only [add_sub_add_left_eq_sub] using abs_sub_le_of_hasDerivAt_le (convex_Ici 0)
      (fun t ↦ Real.sin (Real.log (t + 1)))
      (fun t ↦ Real.cos (Real.log (t + 1)) * ((1 : ℝ) / (t + 1))) 1
      (fun t (ht : 0 ≤ t) ↦ (((hasDerivAt_id t).add_const (1 : ℝ)).log (by dsimp; linarith)).sin)
      (fun t (ht : 0 ≤ t) ↦ by
        have hdiv : (1 : ℝ) / (t + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        rw [abs_mul, abs_of_pos (div_pos one_pos (by linarith : 0 < t + 1))]
        nlinarith [Real.abs_cos_le_one (Real.log (t + 1)),
          abs_nonneg (Real.cos (Real.log (t + 1)))]) ht₁ ht₂
  · have hcay_lip : |(1 - r₁ ^ 2) / (1 + r₁ ^ 2) - (1 - r₂ ^ 2) / (1 + r₂ ^ 2)| ≤
        4 * |r₁ - r₂| := by
      have hd₁ : 0 < 1 + r₁ ^ 2 := by positivity
      have hd₂ : 0 < 1 + r₂ ^ 2 := by positivity
      rw [show (1 - r₁ ^ 2) / (1 + r₁ ^ 2) - (1 - r₂ ^ 2) / (1 + r₂ ^ 2) =
        -(r₁ - r₂) * (2 * (r₁ + r₂) / ((1 + r₁ ^ 2) * (1 + r₂ ^ 2))) by
          field_simp [hd₁.ne', hd₂.ne']; ring, abs_mul, abs_neg, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_of_nonneg (div_nonneg (by linarith [hr₁.1, hr₂.1]) (by positivity)),
        div_le_iff₀ (mul_pos hd₁ hd₂)]
      nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2, sq_nonneg r₁, sq_nonneg r₂]
    have h2 := abs_max_sub_max_le_abs
      ((1 - r₁ ^ 2) / (1 + r₁ ^ 2) - clamp02 ((1 + r₁ ^ 2) ^ p * u))
      ((1 - r₂ ^ 2) / (1 + r₂ ^ 2) - clamp02 ((1 + r₂ ^ 2) ^ p * u)) 0
    simp only [max_comm _ (0 : ℝ)] at h2
    rw [show ((1 - r₁ ^ 2) / (1 + r₁ ^ 2) - clamp02 ((1 + r₁ ^ 2) ^ p * u)) -
      ((1 - r₂ ^ 2) / (1 + r₂ ^ 2) - clamp02 ((1 + r₂ ^ 2) ^ p * u)) =
      ((1 - r₁ ^ 2) / (1 + r₁ ^ 2) - (1 - r₂ ^ 2) / (1 + r₂ ^ 2)) -
        (clamp02 ((1 + r₁ ^ 2) ^ p * u) - clamp02 ((1 + r₂ ^ 2) ^ p * u)) by ring] at h2
    exact h2.trans ((abs_sub _ _).trans
      (by linarith [abs_clamp02_weight_sub_le hN hu ⟨hr₁.1.le, hr₁.2.le⟩ ⟨hr₂.1.le, hr₂.2.le⟩]))

private lemma satisfiesF3_oscPosNonlinearity {N : ℕ} : SatisfiesF3 N (oscPosNonlinearity N) := by
  intro t _ u hu r₁ hr₁ r₂ _ hr₁₂
  have heval : ∀ r : ℝ, (1 + r ^ 2) ^ (((N : ℝ) + 2) / 2) *
      oscPosNonlinearity N r ((1 + r ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * u) t =
      (N : ℝ) * ((N : ℝ) + 2) * clamp02 u + (1 + Real.sin (Real.log (max t 0 + 1))) *
        max 0 ((1 - r ^ 2) / (1 + r ^ 2) - clamp02 u) := fun r ↦ by
    rw [oscPosNonlinearity_def, max_eq_left (by positivity),
      mul_rpow_neg_cancel_left (by positivity) _ _, mul_rpow_neg_cancel_left (by positivity) _ _]
  rw [heval r₂, heval r₁]
  have hcay : (1 - r₂ ^ 2) / (1 + r₂ ^ 2) ≤ (1 - r₁ ^ 2) / (1 + r₁ ^ 2) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).2
      (by nlinarith [pow_le_pow_left₀ hr₁.1.le hr₁₂ 2])
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (max_le_max_left 0 (sub_le_sub_right hcay (clamp02 u)))
    (by linarith [Real.neg_one_le_sin (Real.log (max t 0 + 1))])) _

private lemma clamp02_weight_hemisphereProfile {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.ball 0 1) :
    clamp02 ((1 + ‖x‖ ^ 2) ^ (((N : ℝ) - 2) / 2) * hemisphereProfile N x) =
      (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := by
  have hnorm : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  rw [conformalWeight_mul_hemisphereProfile]
  exact clamp02_eq_self (div_nonneg (by nlinarith [norm_nonneg x]) (by positivity))
    ((cayley_le_one ‖x‖).trans (by norm_num))

private lemma base_clamp_on_hemisphereProfile {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Metric.ball 0 1) :
    (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) + 2) / 2)) * ((N : ℝ) * ((N : ℝ) + 2) *
      clamp02 ((1 + ‖x‖ ^ 2) ^ (((N : ℝ) - 2) / 2) * hemisphereProfile N x)) =
      (N : ℝ) * ((N : ℝ) + 2) * (1 - ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) + 4) / 2)) := by
  have hr2 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hdiv : (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) = (1 - ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  rw [clamp02_weight_hemisphereProfile hx, hdiv,
    show (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) + 2) / 2)) * ((N : ℝ) * ((N : ℝ) + 2) *
      ((1 - ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ))) = (N : ℝ) * ((N : ℝ) + 2) * (1 - ‖x‖ ^ 2) *
        ((1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) + 2) / 2)) * (1 + ‖x‖ ^ 2) ^ (-1 : ℝ)) by ring,
    ← Real.rpow_add hr2]
  congr 2; ring

private lemma stationary_hemisphereProfile_isSolution {N : ℕ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ t > 0,
      f ‖x‖ (hemisphereProfile N x) t =
        (N : ℝ) * ((N : ℝ) + 2) * (1 - ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) + 4) / 2))) :
    IsReactionDiffusionSolution f (fun x _ ↦ hemisphereProfile N x) := by
  refine ⟨by simpa only [one_mul] using
      isParabolicC21On_mul_hemisphereProfile (N := N) (contDiff_const (c := (1 : ℝ))),
    ((contDiff_hemisphereProfile N 2).continuous.comp continuous_fst).continuousOn,
    fun x hx t ht ↦ ?_, fun x hx _ _ ↦ hemisphereProfile_bounds.2.2 hx⟩
  rw [deriv_const, (gradient_and_laplacian_hemisphereProfile N x).2, hf x hx t ht]; ring

private lemma isReactionDiffusionSolution_oscPosNonlinearity {N : ℕ} :
    IsReactionDiffusionSolution (oscPosNonlinearity N) (fun x _ ↦ hemisphereProfile N x) := by
  refine stationary_hemisphereProfile_isSolution fun x hx _ _ ↦ ?_
  have hm0 : max 0 ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) -
      clamp02 ((1 + ‖x‖ ^ 2) ^ (((N : ℝ) - 2) / 2) * hemisphereProfile N x)) = 0 := by
    rw [clamp02_weight_hemisphereProfile hx, sub_self, max_self]
  rw [oscPosNonlinearity_def, max_eq_left (hemisphereProfile_bounds.1 hx).1.le, hm0, mul_zero,
    add_zero]
  exact base_clamp_on_hemisphereProfile hx

private lemma tendstoUniformlyOn_const_seq (N : ℕ) (t_seq : ℕ → ℝ) :
    TendstoUniformlyOn (fun (k : ℕ) x ↦ (fun y (_ : ℝ) ↦ hemisphereProfile N y) x (t_seq k))
      (hemisphereProfile N) atTop (Metric.closedBall 0 1) :=
  Metric.tendstoUniformlyOn_iff.2 fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hε

private lemma stationary_hemisphereProfile_standing {N : ℕ} :
    (∀ x ∈ Metric.ball 0 1, ∀ t > 0, 0 < (fun y (_ : ℝ) ↦ hemisphereProfile N y) x t) ∧
      ((∀ x ∈ Metric.closedBall 0 1, ∀ t ≥ 0, |(fun y (_ : ℝ) ↦ hemisphereProfile N y) x t| ≤ 1) ∧
        (fun y (_ : ℝ) ↦ hemisphereProfile N y) 0 1 = 1) ∧
      (∀ x ∈ Metric.ball 0 1, ∀ t > 0, 0 ≤ deriv ((fun y (_ : ℝ) ↦ hemisphereProfile N y) x) t ∧
        deriv ((fun y (_ : ℝ) ↦ hemisphereProfile N y) x) t ≤ 1) ∧
      (∃ B_grad ≥ 0, ∀ x ∈ Metric.ball 0 1, ∀ t > 0,
        ‖∇ (fun y ↦ (fun z (_ : ℝ) ↦ hemisphereProfile N z) y t) x‖ ≤ B_grad) ∧
      hemisphereProfile N ∈ omegaLimitSet (fun x _ ↦ hemisphereProfile N x) :=
  ⟨fun x hx _ _ ↦ (hemisphereProfile_bounds.1 hx).1,
    ⟨fun x hx _ _ ↦ abs_le.2 ⟨by linarith [(hemisphereProfile_bounds.2.1 hx).1],
      (hemisphereProfile_bounds.2.1 hx).2⟩, by simp [hemisphereProfile_def]⟩,
    fun x _ t _ ↦ by rw [deriv_const]; norm_num,
    ⟨4 * (N : ℝ) + 2, by positivity, fun x hx _ _ ↦ norm_gradient_hemisphereProfile_le N hx⟩,
    ⟨(contDiff_hemisphereProfile N 2).continuous.continuousOn,
      fun x hx ↦ hemisphereProfile_bounds.2.2 hx, fun k : ℕ ↦ (k : ℝ), tendsto_natCast_atTop_atTop,
      tendstoUniformlyOn_const_seq N (fun k : ℕ ↦ (k : ℝ))⟩⟩

/-- Counterexample showing that under all standing assumptions of `\label{main_theorem}` (with
exact supremum `M = 1`), the shifted nonlinearities `f_k` along `t_seq → ∞` need not converge as
`k → ∞` without passing to a subsequence, even at an interior point `(r, s, t)` with `s ∈ (0, M)`.
-/
theorem counterexample_no_full_seq_convergence {N : ℕ} (hN : 2 ≤ N) :
    SatisfiesF1 (oscPosNonlinearity N) ∧ SatisfiesF2 (oscPosNonlinearity N) ∧
      SatisfiesF3 N (oscPosNonlinearity N) ∧
      IsReactionDiffusionSolution (oscPosNonlinearity N) (fun x _ ↦ hemisphereProfile N x) ∧
      (∀ x ∈ Metric.ball 0 1, ∀ t > 0, 0 < (fun y (_ : ℝ) ↦ hemisphereProfile N y) x t) ∧
      ((∀ x ∈ Metric.closedBall 0 1, ∀ t ≥ 0, |(fun y (_ : ℝ) ↦ hemisphereProfile N y) x t| ≤ 1) ∧
        (fun y (_ : ℝ) ↦ hemisphereProfile N y) 0 1 = 1) ∧
      (∀ x ∈ Metric.ball 0 1, ∀ t > 0, 0 ≤ deriv ((fun y (_ : ℝ) ↦ hemisphereProfile N y) x) t ∧
        deriv ((fun y (_ : ℝ) ↦ hemisphereProfile N y) x) t ≤ 1) ∧
      (∃ B_grad ≥ 0, ∀ x ∈ Metric.ball 0 1, ∀ t > 0,
        ‖∇ (fun y ↦ (fun z (_ : ℝ) ↦ hemisphereProfile N z) y t) x‖ ≤ B_grad) ∧
      hemisphereProfile N ∈ omegaLimitSet (fun x _ ↦ hemisphereProfile N x) ∧
      Tendsto (fun k : ℕ ↦ Real.exp ((k : ℝ) * Real.pi / 2) - 1) atTop atTop ∧
      TendstoUniformlyOn (fun (k : ℕ) x ↦ (fun y (_ : ℝ) ↦ hemisphereProfile N y) x
        (Real.exp ((k : ℝ) * Real.pi / 2) - 1)) (hemisphereProfile N) atTop (closedBall 0 1) ∧
      ∃ s₀ ∈ Set.Ioo (0 : ℝ) 1,
        (¬ ∃ L_lim : ℝ, Tendsto (fun k : ℕ ↦
          oscPosNonlinearity N (1 / 2) s₀ (1 + (Real.exp ((k : ℝ) * Real.pi / 2) - 1) - 1))
          atTop (𝓝 L_lim)) ∧
        ∀ ε₀ > 0, ∀ f_inf : ℝ → ℝ → ℝ → ℝ, ¬ TendstoUniformlyOn
          (fun (k : ℕ) (p : ℝ × ℝ × ℝ) ↦ oscPosNonlinearity N p.1 p.2.1
            (p.2.2 + (Real.exp ((k : ℝ) * Real.pi / 2) - 1) - 1))
          (fun p ↦ f_inf p.1 p.2.1 p.2.2) atTop
          (Set.Ioo 0 1 ×ˢ (Set.Ioo 0 1 ×ˢ Set.Icc (1 - ε₀) (1 + ε₀))) := by
  have hst := stationary_hemisphereProfile_standing (N := N)
  have ht_top : Tendsto (fun k : ℕ ↦ Real.exp ((k : ℝ) * Real.pi / 2) - 1) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-1) ((Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < Real.pi / 2))).congr
      fun _ ↦ by dsimp; rw [mul_div_assoc])).congr fun _ ↦ (sub_eq_add_neg _ _).symm
  refine ⟨satisfiesF1_oscPosNonlinearity, satisfiesF2_oscPosNonlinearity hN,
    satisfiesF3_oscPosNonlinearity, isReactionDiffusionSolution_oscPosNonlinearity,
    hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2, ht_top,
    tendstoUniformlyOn_const_seq N (fun k : ℕ ↦ Real.exp ((k : ℝ) * Real.pi / 2) - 1), ?_⟩
  set p : ℝ := ((N : ℝ) - 2) / 2; set s₀ : ℝ := (1 / 5 : ℝ) * (5 / 4 : ℝ) ^ (-p)
  have hs₀_mem : s₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    have hp_le := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 5 / 4)
      (by dsimp [p]; linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN] : -p ≤ 0)
    exact ⟨by dsimp [s₀]; positivity, by dsimp [s₀]; linarith⟩
  have heval_k : ∀ k : ℕ,
      oscPosNonlinearity N (1 / 2) s₀ (1 + (Real.exp ((k : ℝ) * Real.pi / 2) - 1) - 1) =
        (5 / 4 : ℝ) ^ (-(((N : ℝ) + 2) / 2)) * ((N : ℝ) * ((N : ℝ) + 2) * (1 / 5) +
          (1 + Real.sin ((k : ℝ) * Real.pi / 2)) * (2 / 5)) := fun k ↦ by
    have htk0 : 0 ≤ Real.exp ((k : ℝ) * Real.pi / 2) - 1 := by
      linarith [Real.one_le_exp (by positivity : 0 ≤ (k : ℝ) * Real.pi / 2)]
    have hws : (5 / 4 : ℝ) ^ p * max s₀ 0 = 1 / 5 := by
      rw [max_eq_left hs₀_mem.1.le]; dsimp [s₀]
      rw [mul_left_comm, rpow_pos_mul_rpow_neg_cancel (by norm_num : (0 : ℝ) < 5 / 4) p, mul_one]
    rw [show 1 + (Real.exp ((k : ℝ) * Real.pi / 2) - 1) - 1 =
        Real.exp ((k : ℝ) * Real.pi / 2) - 1 by ring, oscPosNonlinearity_def,
      show (1 - (1 / 2 : ℝ) ^ 2) / (1 + (1 / 2 : ℝ) ^ 2) = 3 / 5 by norm_num,
      show (1 + (1 / 2 : ℝ) ^ 2) = 5 / 4 by norm_num, show ((N : ℝ) - 2) / 2 = p from rfl, hws,
      clamp02_eq_self (by norm_num) (by norm_num), max_eq_left htk0, sub_add_cancel, Real.log_exp,
      show (3 : ℝ) / 5 - 1 / 5 = 2 / 5 by norm_num, max_eq_right (by norm_num : (0 : ℝ) ≤ 2 / 5)]
  have hno_lim : ¬ ∃ L_lim : ℝ, Tendsto (fun k : ℕ ↦
      oscPosNonlinearity N (1 / 2) s₀ (1 + (Real.exp ((k : ℝ) * Real.pi / 2) - 1) - 1))
      atTop (𝓝 L_lim) := by
    rintro ⟨L_lim, hL⟩; set h54 : ℝ := (5 / 4 : ℝ) ^ (-(((N : ℝ) + 2) / 2))
    have hsub : ∀ (a : ℕ) (v : ℝ), (∀ m : ℕ, Real.sin (((4 * m + a : ℕ) : ℝ) * Real.pi / 2) = v) →
        h54 * ((N : ℝ) * ((N : ℝ) + 2) * (1 / 5) + (1 + v) * (2 / 5)) = L_lim := fun a v hv ↦ by
      have hsm : StrictMono (fun m : ℕ ↦ 4 * m + a) := fun _ _ hab ↦ by dsimp only; omega
      exact tendsto_nhds_unique tendsto_const_nhds <|
        (hL.comp hsm.tendsto_atTop).congr fun m ↦ by dsimp; rw [heval_k, hv]
    have h1 := hsub 1 1 fun m ↦ by
      rw [show (((4 * m + 1 : ℕ) : ℝ) * Real.pi / 2) = Real.pi / 2 + m * (2 * Real.pi) by
        push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    have h3 := hsub 3 (-1) fun m ↦ by
      rw [show (((4 * m + 3 : ℕ) : ℝ) * Real.pi / 2) = Real.pi / 2 + Real.pi + m * (2 * Real.pi) by
        push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    have hpos : 0 < h54 := by positivity
    nlinarith
  refine ⟨s₀, hs₀_mem, hno_lim, fun ε₀ hε₀ f_inf hunif ↦ hno_lim ⟨f_inf (1 / 2) s₀ 1, ?_⟩⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hunif) ε hε] with k hk
  simpa only [dist_comm] using hk ((1 / 2 : ℝ), s₀, (1 : ℝ))
    ⟨⟨by norm_num, by norm_num⟩, hs₀_mem, ⟨by linarith, by linarith⟩⟩

/-- Reaction nonlinearity supported on negative state values `s < 0` with chirped time oscillation,
refuting uniform convergence of any subsequence of `f_k` on `(0, 1) × [-M, M] × [1 - ε₀, 1 + ε₀]`.
-/
def oscNegNonlinearity (N : ℕ) (r s t : ℝ) : ℝ :=
  (1 + r ^ 2) ^ (-(((N : ℝ) + 2) / 2)) *
    ((N : ℝ) * ((N : ℝ) + 2) * clamp02 ((1 + r ^ 2) ^ (((N : ℝ) - 2) / 2) * max s 0)) +
    Real.sin ((max t 0) ^ 2) * max (-1) (min s 0)

theorem oscNegNonlinearity_def (N : ℕ) (r s t : ℝ) :
    oscNegNonlinearity N r s t = (1 + r ^ 2) ^ (-(((N : ℝ) + 2) / 2)) *
      ((N : ℝ) * ((N : ℝ) + 2) * clamp02 ((1 + r ^ 2) ^ (((N : ℝ) - 2) / 2) * max s 0)) +
      Real.sin ((max t 0) ^ 2) * max (-1) (min s 0) := by rfl

private lemma satisfiesF1_oscNegNonlinearity {N : ℕ} : SatisfiesF1 (oscNegNonlinearity N) := by
  intro _ _
  refine ⟨(N : ℝ) * ((N : ℝ) + 2) + 1, by positivity, fun r _ u₁ _ u₂ _ t _ ↦ ?_⟩
  set h : ℝ := (1 + r ^ 2) ^ (-(((N : ℝ) + 2) / 2)); set w : ℝ := (1 + r ^ 2) ^ (((N : ℝ) - 2) / 2)
  have h1 := abs_cN_conformal_clamp_sub_le N r (max u₁ 0) (max u₂ 0)
    (abs_max_sub_max_le_abs u₁ u₂ 0) (abs_nonneg _)
  have hcl_neg : |max (-1) (min u₁ 0) - max (-1) (min u₂ 0)| ≤ |u₁ - u₂| := by
    simpa only [max_comm (-1 : ℝ)] using
      (abs_max_sub_max_le_abs (min u₁ 0) (min u₂ 0) (-1)).trans (abs_min_sub_min_le u₁ u₂ 0)
  have h2 : |Real.sin ((max t 0) ^ 2) * (max (-1) (min u₁ 0) - max (-1) (min u₂ 0))| ≤
      |u₁ - u₂| := by
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) hcl_neg (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  rw [show oscNegNonlinearity N r u₁ t - oscNegNonlinearity N r u₂ t =
      (N : ℝ) * ((N : ℝ) + 2) * (h * (clamp02 (w * max u₁ 0) - clamp02 (w * max u₂ 0))) +
        Real.sin ((max t 0) ^ 2) * (max (-1) (min u₁ 0) - max (-1) (min u₂ 0)) by
    simp only [oscNegNonlinearity_def, h, w]; ring]
  linarith [abs_add_le ((N : ℝ) * ((N : ℝ) + 2) * (h * (clamp02 (w * max u₁ 0) -
    clamp02 (w * max u₂ 0))))
    (Real.sin ((max t 0) ^ 2) * (max (-1) (min u₁ 0) - max (-1) (min u₂ 0)))]

private lemma satisfiesF2_oscNegNonlinearity {N : ℕ} (hN : 2 ≤ N) :
    SatisfiesF2 (oscNegNonlinearity N) :=
  satisfiesF2_of_conformal_decomp hN (oscNegNonlinearity N) (fun _ ↦ 0) (fun _ _ ↦ 0)
    (Mθ := 0) (Lθ := 0) (Mm := 0) (Lm := 0) le_rfl le_rfl le_rfl le_rfl
    (fun _ hu _ _ _ _ ↦ by simp [oscNegNonlinearity_def, max_eq_left hu.le, min_eq_right hu.le])
    (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ _ _ ↦ by simp)
private lemma satisfiesF3_oscNegNonlinearity {N : ℕ} : SatisfiesF3 N (oscNegNonlinearity N) := by
  intro t _ u hu r₁ _ r₂ _ _
  have heval : ∀ r : ℝ, (1 + r ^ 2) ^ (((N : ℝ) + 2) / 2) *
      oscNegNonlinearity N r ((1 + r ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * u) t =
      (N : ℝ) * ((N : ℝ) + 2) * clamp02 u := fun r ↦ by
    have hs : 0 ≤ (1 + r ^ 2) ^ (-(((N : ℝ) - 2) / 2)) * u := by positivity
    rw [oscNegNonlinearity_def, min_eq_right hs, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
      mul_zero, add_zero, max_eq_left hs, mul_rpow_neg_cancel_left (by positivity) _ _,
      mul_rpow_neg_cancel_left (by positivity) _ _]
  rw [heval r₂, heval r₁]
private lemma isReactionDiffusionSolution_oscNegNonlinearity {N : ℕ} :
    IsReactionDiffusionSolution (oscNegNonlinearity N) (fun x _ ↦ hemisphereProfile N x) := by
  refine stationary_hemisphereProfile_isSolution fun x hx _ _ ↦ ?_
  have hh := (hemisphereProfile_bounds.1 hx).1.le
  rw [oscNegNonlinearity_def, min_eq_right hh, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
    mul_zero, add_zero, max_eq_left hh]
  exact base_clamp_on_hemisphereProfile hx

/-- Counterexample showing that under all standing assumptions of `\label{main_theorem}` (with
exact supremum `M = 1`), NO subsequence of `f_k` converges uniformly on
`(0, 1) × [-M, M] × [1 - ε₀, 1 + ε₀]`. -/
theorem counterexample_no_subseq_convergence_on_neg_u {N : ℕ} (hN : 2 ≤ N) :
    SatisfiesF1 (oscNegNonlinearity N) ∧ SatisfiesF2 (oscNegNonlinearity N) ∧
      SatisfiesF3 N (oscNegNonlinearity N) ∧
      IsReactionDiffusionSolution (oscNegNonlinearity N) (fun x _ ↦ hemisphereProfile N x) ∧
      (∀ x ∈ Metric.ball 0 1, ∀ t > 0, 0 < (fun y (_ : ℝ) ↦ hemisphereProfile N y) x t) ∧
      ((∀ x ∈ Metric.closedBall 0 1, ∀ t ≥ 0, |(fun y (_ : ℝ) ↦ hemisphereProfile N y) x t| ≤ 1) ∧
        (fun y (_ : ℝ) ↦ hemisphereProfile N y) 0 1 = 1) ∧
      (∀ x ∈ Metric.ball 0 1, ∀ t > 0, 0 ≤ deriv ((fun y (_ : ℝ) ↦ hemisphereProfile N y) x) t ∧
        deriv ((fun y (_ : ℝ) ↦ hemisphereProfile N y) x) t ≤ 1) ∧
      (∃ B_grad ≥ 0, ∀ x ∈ Metric.ball 0 1, ∀ t > 0,
        ‖∇ (fun y ↦ (fun z (_ : ℝ) ↦ hemisphereProfile N z) y t) x‖ ≤ B_grad) ∧
      hemisphereProfile N ∈ omegaLimitSet (fun x _ ↦ hemisphereProfile N x) ∧
      Tendsto (fun k : ℕ ↦ Real.sqrt (2 * Real.pi * (k : ℝ)) + 1) atTop atTop ∧
      TendstoUniformlyOn (fun (k : ℕ) x ↦ (fun y (_ : ℝ) ↦ hemisphereProfile N y) x
        (Real.sqrt (2 * Real.pi * (k : ℝ)) + 1)) (hemisphereProfile N) atTop (closedBall 0 1) ∧
      ∀ ε₀ > 0, ∀ σ : ℕ → ℕ, StrictMono σ → ∀ f_inf : ℝ → ℝ → ℝ → ℝ,
        ¬ TendstoUniformlyOn (fun (j : ℕ) (p : ℝ × ℝ × ℝ) ↦ oscNegNonlinearity N p.1 p.2.1
          (p.2.2 + (Real.sqrt (2 * Real.pi * (σ j : ℝ)) + 1) - 1))
          (fun p ↦ f_inf p.1 p.2.1 p.2.2) atTop
          (Set.Ioo 0 1 ×ˢ (Set.Icc (-1) 1 ×ˢ Set.Icc (1 - ε₀) (1 + ε₀))) := by
  have hst := stationary_hemisphereProfile_standing (N := N)
  set t_seq : ℕ → ℝ := fun k ↦ Real.sqrt (2 * Real.pi * (k : ℝ)) + 1
  have ht_top : Tendsto t_seq atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 ((Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2 * Real.pi))).congr
      fun _ ↦ by dsimp; rw [mul_comm])
  refine ⟨satisfiesF1_oscNegNonlinearity, satisfiesF2_oscNegNonlinearity hN,
    satisfiesF3_oscNegNonlinearity, isReactionDiffusionSolution_oscNegNonlinearity,
    hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2, ht_top,
    tendstoUniformlyOn_const_seq N t_seq, fun ε₀ hε₀ σ hσ f_inf hunif ↦ ?_⟩
  set I_t : Set ℝ := Set.Icc (1 - ε₀) (1 + ε₀); set g₁ : ℝ → ℝ := fun t ↦ f_inf (1 / 2) (-1 / 2) t
  set F₁ : ℕ → ℝ → ℝ := fun j t ↦ oscNegNonlinearity N (1 / 2) (-1 / 2) (t + t_seq (σ j) - 1)
  have hunif₁ : TendstoUniformlyOn F₁ g₁ atTop I_t := Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
    ((Metric.tendstoUniformlyOn_iff.1 hunif) ε hε).mono fun _ hj t ht ↦
      hj ((1 / 2 : ℝ), (-1 / 2 : ℝ), t)
        ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ht⟩
  have hcl0 : clamp02 ((1 + (1 / 2 : ℝ) ^ 2) ^ (((N : ℝ) - 2) / 2) * max (-1 / 2 : ℝ) 0) = 0 := by
    rw [max_eq_right (by norm_num), mul_zero]; exact clamp02_eq_self le_rfl (by norm_num)
  have hF₁_eq : ∀ j t, F₁ j t = -(1 / 2 : ℝ) * Real.sin ((max (t + t_seq (σ j) - 1) 0) ^ 2) :=
    fun j t ↦ by
      dsimp only [F₁]; rw [oscNegNonlinearity_def, hcl0, mul_zero, mul_zero, zero_add,
        show max (-1 : ℝ) (min (-1 / 2 : ℝ) 0) = -1 / 2 by norm_num]; ring
  have hF₁_cont : ∀ j : ℕ, Continuous (F₁ j) := fun j ↦ by
    rw [funext (hF₁_eq j)]
    exact continuous_const.mul (Real.continuous_sin.comp
      ((((continuous_id.add continuous_const).sub continuous_const).max continuous_const).pow 2))
  have hg₁_cont : ContinuousOn g₁ I_t :=
    hunif₁.continuousOn (Eventually.of_forall fun j ↦ (hF₁_cont j).continuousOn).frequently
  have h1_mem : (1 : ℝ) ∈ I_t := ⟨by linarith, by linarith⟩
  obtain ⟨δ₁, hδ₁, hcont₁⟩ := Metric.continuousWithinAt_iff.1 (hg₁_cont 1 h1_mem) (1 / 16)
    (by norm_num)
  set δ : ℝ := min ε₀ (δ₁ / 2); have hδ : 0 < δ := by positivity
  obtain ⟨j, hj_unif, hj_big⟩ := (((Metric.tendstoUniformlyOn_iff.1 hunif₁) (1 / 16)
    (by norm_num)).and ((ht_top.comp hσ.tendsto_atTop).eventually_gt_atTop
      (max 1 (Real.pi / δ)))).exists
  set A : ℝ := t_seq (σ j)
  have hA1 : 1 < A := lt_of_le_of_lt (le_max_left _ _) hj_big
  have hAδ : Real.pi / δ < A := lt_of_le_of_lt (le_max_right _ _) hj_big
  have hosc_lt : ∀ c ∈ Set.Icc (0 : ℝ) Real.pi,
      |F₁ j (1 + Real.sqrt (A ^ 2 + c) - A) - F₁ j 1| < 3 / 16 := fun c hc ↦ by
    have hge : A ≤ Real.sqrt (A ^ 2 + c) :=
      (Real.sqrt_sq (by linarith : 0 ≤ A)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [hc.1]))
    have hsq : Real.sqrt (A ^ 2 + c) ^ 2 = A ^ 2 + c :=
      Real.sq_sqrt (add_nonneg (sq_nonneg A) hc.1)
    have hle_div : Real.sqrt (A ^ 2 + c) - A ≤ Real.pi / (2 * A) :=
      (le_div_iff₀ (by linarith)).2 (by nlinarith [hc.2])
    have hpi_lt : Real.pi / (2 * A) < δ :=
      (div_lt_iff₀ (by linarith)).2 (by nlinarith [(div_lt_iff₀ hδ).1 hAδ, Real.pi_pos])
    set t_c : ℝ := 1 + Real.sqrt (A ^ 2 + c) - A; have hδ_ε : δ ≤ ε₀ := min_le_left _ _
    have htc_mem : t_c ∈ I_t := ⟨by change 1 - ε₀ ≤ 1 + Real.sqrt (A ^ 2 + c) - A; linarith,
      by change 1 + Real.sqrt (A ^ 2 + c) - A ≤ 1 + ε₀; linarith⟩
    have hdist_c : dist t_c 1 < δ₁ := by
      rw [Real.dist_eq, show t_c - 1 = Real.sqrt (A ^ 2 + c) - A by dsimp [t_c]; ring,
        abs_of_nonneg (by linarith)]; linarith [min_le_right ε₀ (δ₁ / 2)]
    have h1 : |F₁ j t_c - g₁ t_c| < 1 / 16 := by
      have hju := hj_unif t_c htc_mem; rwa [dist_comm, Real.dist_eq] at hju
    have h2 : |g₁ t_c - g₁ 1| < 1 / 16 := by simpa only [Real.dist_eq] using hcont₁ htc_mem hdist_c
    have h3 : |g₁ 1 - F₁ j 1| < 1 / 16 := by simpa only [Real.dist_eq] using hj_unif 1 h1_mem
    linarith [abs_sub_le (F₁ j t_c) (g₁ t_c) (F₁ j 1), abs_sub_le (g₁ t_c) (g₁ 1) (F₁ j 1)]
  have hF0 : F₁ j 1 = -(1 / 2 : ℝ) * Real.sin (A ^ 2) := by
    rw [hF₁_eq, show 1 + t_seq (σ j) - 1 = A by dsimp [A]; ring, max_eq_left (by linarith)]
  have hb_sin := hosc_lt Real.pi ⟨Real.pi_pos.le, le_rfl⟩
  rw [hF₁_eq, show 1 + Real.sqrt (A ^ 2 + Real.pi) - A + t_seq (σ j) - 1 =
      Real.sqrt (A ^ 2 + Real.pi) by dsimp [A]; ring, max_eq_left (by positivity),
    Real.sq_sqrt (by positivity), Real.sin_add_pi, hF0,
    show -(1 / 2 : ℝ) * -Real.sin (A ^ 2) - -(1 / 2 : ℝ) * Real.sin (A ^ 2) =
      Real.sin (A ^ 2) by ring] at hb_sin
  have hb_cos := hosc_lt (Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [hF₁_eq, show 1 + Real.sqrt (A ^ 2 + Real.pi / 2) - A + t_seq (σ j) - 1 =
      Real.sqrt (A ^ 2 + Real.pi / 2) by dsimp [A]; ring, max_eq_left (by positivity),
    Real.sq_sqrt (by positivity), Real.sin_add_pi_div_two, hF0,
    show -(1 / 2 : ℝ) * Real.cos (A ^ 2) - -(1 / 2 : ℝ) * Real.sin (A ^ 2) =
      -(1 / 2 : ℝ) * (Real.cos (A ^ 2) - Real.sin (A ^ 2)) by ring, abs_mul,
    abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), neg_neg] at hb_cos
  have hcos_lt : |Real.cos (A ^ 2)| < 9 / 16 := by
    have htri := abs_add_le (Real.cos (A ^ 2) - Real.sin (A ^ 2)) (Real.sin (A ^ 2))
    rw [sub_add_cancel] at htri; linarith
  have hsq_lt : Real.sin (A ^ 2) ^ 2 + Real.cos (A ^ 2) ^ 2 < 1 := by
    rw [← sq_abs (Real.sin _), ← sq_abs (Real.cos _)]
    nlinarith [abs_nonneg (Real.sin (A ^ 2)), abs_nonneg (Real.cos (A ^ 2))]
  linarith [Real.sin_sq_add_cos_sq (A ^ 2)]

end Papers.arxiv_2409_05366
