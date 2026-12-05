module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, "A Geometric
   Application of Soliton Surfaces associated with the Betchov-Da Rios Equation using an
   Extended Darboux Frame Field in $E^{4}$", arXiv:2406.05139 (v1),
   https://arxiv.org/abs/2406.05139. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.TripleCross
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Analysis.Calculus.IntervalIntegral.Inverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Smooth Rotating-Curve Betchov–Da Rios Soliton Surface in $\mathbb{R}^4$

This module constructs and verifies under standard Lean axioms a genuine smooth rotating-curve
soliton surface $\Omega_{\mathrm{rot}} : U \subset \mathbb{R}^2 \to \mathbb{R}^4$ of the
Betchov–Da Rios equation whose extended Darboux frame of the second kind satisfies
$\kappa_g^2 \equiv 0$, $\kappa_n(0, 0) = -1$, $\tau_g^1(0, 0) = 1$, $a_{23}(0, 0) = 0$, and
$a_{34}(0, 0) = 1$:

1. **One-dimensional quadrature profile on $(-1/2, 1/2)$**: auxiliary functions `rotQ`, `rotF`,
   `rotH`, `rotG`, and `rotY`, proving positivity, smoothness (`ContDiffOn ℝ ∞`), derivative
   relations, and exact power cancellations `rotY s ^ 3 * rotF s = rotG s` and
   `deriv rotG s * rotY s = s`.
2. **Smooth arc-length inversion `rotS`**: local inverse `rotS : ℝ → ℝ` on
   `Set.Ioo (-rotatingDelta) rotatingDelta` constructed via
   `TauCeti.exists_contDiff_inverse_intervalIntegral` and bootstrapped from $C^1$ to $C^\infty$
   via `contDiffOn_succ_iff_deriv_of_isOpen`.
3. **Three-dimensional base curve and Frenet system**: unit-speed base curve
   $\gamma(u) = (\mathrm{rotX}(u), \mathrm{rotYCoord}(u), \mathrm{rotZCoord}(u))$ in $\mathbb{R}^3$
   and its positively oriented orthonormal frame $\{\mathbf{t}, \mathbf{n}, \mathbf{b}\}$.
4. **Four-dimensional rotating soliton surface and ambient ruled hypersurface**: orthogonal plane
   rotation `rot4`, the surface `rotatingSoliton`, its extended Darboux frame
   `{rotatingT, rotatingE, rotatingD, rotatingN}`, satisfaction of the Betchov–Da Rios equation on
   `rotatingDomain`, exact evaluations at `rotatingOrigin = (0, 0)`, and the smooth immersed
   ambient ruled hypersurface `rotatingHypersurface` in $\mathbb{R}^4$ orthogonal to `rotatingN`.

## Main declarations

* `Papers.arxiv_2406_05139.rotQ`, `rotF`, `rotH`, `rotG`, `rotY`, `rotatingDelta`, `rotS`.
* `Papers.arxiv_2406_05139.rotPhi`, `rotX`, `rotYCoord`, `rotZCoord`, `vecT3`, `vecN3`, `vecB3`.
* `Papers.arxiv_2406_05139.rot4`, `rotatingDomain`, `rotatingOrigin`, `rotatingSoliton`,
  `rotatingT`, `rotatingE`, `rotatingD`, `rotatingN`, `rotatingKappaN`, `rotatingKappaG2`,
  `rotatingTauG1`, `rotatingSoliton_betchovDaRios`.
* `Papers.arxiv_2406_05139.rotatingHypersurfaceDomain`, `rotatingHypersurface`,
  `injective_fderiv_rotatingHypersurface`, `inner_fderiv_rotatingHypersurface_rotatingN`.

## Source correspondence

* Section 4 curvature-ellipse point-classification analysis (`arXiv:2406.05139v1`, Theorem 9, case
  $\kappa_g^2 = 0$): witnesses a genuine smooth Betchov–Da Rios soliton surface on an immersed
  hypersurface of $\mathbb{R}^4$ where $\kappa_g^2 = 0$ identically while $a_{34}(0, 0) = 1 > 0$
  and $(\kappa_n \tau_g^1)(0, 0) = -1 < 0$ have opposite signs, producing $K(0, 0) = -1 < 0$,
  $\Delta(0, 0) = 0$, and $\mathrm{rank}\,A(0, 0) = 1$ (an inflection point of real type rather
  than a non-degenerate parabolic point).

## Formalization Notes

See `README.md#formalization-notes` for the $\kappa_g^2 = 0$ curvature-ellipse classification
branch witnessed at `rotatingOrigin` on `rotatingSoliton`.
-/

@[expose] public section

open WithLp
open scoped ContDiff Matrix Real RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2406_05139

/-! ### Private real-analysis and Euclidean calculus helpers -/

private lemma one_sub_sq_gt_three_fourths {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    3 / 4 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]

private lemma one_sub_two_sq_gt_half {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    1 / 2 < 1 - 2 * s ^ 2 := by nlinarith [hs.1, hs.2]

private lemma uIcc_zero_subset_Ioo {a b u : ℝ} (ha : a < 0) (hb : 0 < b)
    (hu : u ∈ Set.Ioo a b) : Set.uIcc 0 u ⊆ Set.Ioo a b := by
  intro r hr; rw [Set.mem_uIcc] at hr
  rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

private lemma hasDerivAt_and_contDiffOn_integral_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (ha : a < 0) (hb : 0 < b) (hf : ContDiffOn ℝ ∞ f (Set.Ioo a b)) :
    (∀ u ∈ Set.Ioo a b, HasDerivAt (fun x ↦ ∫ r in (0 : ℝ)..x, f r) (f u) u) ∧
      ContDiffOn ℝ ∞ (fun x ↦ ∫ r in (0 : ℝ)..x, f r) (Set.Ioo a b) := by
  have hfc : ContinuousOn f (Set.Ioo a b) := hf.continuousOn
  have hd : ∀ u ∈ Set.Ioo a b, HasDerivAt (fun x ↦ ∫ r in (0 : ℝ)..x, f r) (f u) u := fun u hu ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hfc.mono (uIcc_zero_subset_Ioo ha hb hu)).intervalIntegrable)
      (hfc.stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (hfc.continuousAt (isOpen_Ioo.mem_nhds hu))
  refine ⟨hd, contDiffOn_infty.2 fun k ↦ ?_⟩
  cases k with
  | zero => exact contDiffOn_zero.2 fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one]
    exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2
      ⟨fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt, fun hω ↦ by simp at hω,
        (hf.of_le (by simp)).congr fun u hu ↦ (hd u hu).deriv⟩

private lemma integral_pos_of_pos_on_Icc {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hpos : ∀ t ∈ Set.Icc a b, 0 < f t) :
    0 < ∫ r in a..b, f r := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hab.le) hf
  have hfi : IntervalIntegrable f MeasureTheory.volume a b :=
    (hf.mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
  have hle := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hfi hmin
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith [mul_pos (sub_pos.2 hab) (hpos t₀ ht₀)]

private lemma eq_sum_single_fin4 (x₀ x₁ x₂ x₃ : ℝ) :
    (toLp 2 ![x₀, x₁, x₂, x₃] : EuclideanSpace ℝ (Fin 4)) =
      x₀ • PiLp.single 2 0 1 + x₁ • PiLp.single 2 1 1 +
        x₂ • PiLp.single 2 2 1 + x₃ • PiLp.single 2 3 1 := by ext i; fin_cases i <;> simp

private lemma eq_sum_single_fin3 (x₀ x₁ x₂ : ℝ) :
    (toLp 2 ![x₀, x₁, x₂] : EuclideanSpace ℝ (Fin 3)) =
      x₀ • PiLp.single 2 0 1 + x₁ • PiLp.single 2 1 1 + x₂ • PiLp.single 2 2 1 := by
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_toLp_fin4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t)
    (h₂ : HasDerivAt f₂ d₂ t) (h₃ : HasDerivAt f₃ d₃ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s, f₃ s] : EuclideanSpace ℝ (Fin 4)))
      (toLp 2 ![d₀, d₁, d₂, d₃]) t := by
  have hfun : (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s, f₃ s] : EuclideanSpace ℝ (Fin 4))) =
      fun s ↦ f₀ s • PiLp.single 2 0 1 + f₁ s • PiLp.single 2 1 1 +
        f₂ s • PiLp.single 2 2 1 + f₃ s • PiLp.single 2 3 1 :=
    funext fun s ↦ eq_sum_single_fin4 (f₀ s) (f₁ s) (f₂ s) (f₃ s)
  rw [hfun, eq_sum_single_fin4 d₀ d₁ d₂ d₃]
  exact (((h₀.smul_const _).add (h₁.smul_const _)).add (h₂.smul_const _)).add (h₃.smul_const _)

private lemma hasDerivAt_toLp_fin3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3)))
      (toLp 2 ![d₀, d₁, d₂]) t := by
  have hfun : (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3))) =
      fun s ↦ f₀ s • PiLp.single 2 0 1 + f₁ s • PiLp.single 2 1 1 + f₂ s • PiLp.single 2 2 1 :=
    funext fun s ↦ eq_sum_single_fin3 (f₀ s) (f₁ s) (f₂ s)
  rw [hfun, eq_sum_single_fin3 d₀ d₁ d₂]
  exact ((h₀.smul_const _).add (h₁.smul_const _)).add (h₂.smul_const _)

private lemma contDiffOn_toLp_fin4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f₀ f₁ f₂ f₃ : E → ℝ}
    (h₀ : ContDiffOn ℝ ∞ f₀ U) (h₁ : ContDiffOn ℝ ∞ f₁ U)
    (h₂ : ContDiffOn ℝ ∞ f₂ U) (h₃ : ContDiffOn ℝ ∞ f₃ U) :
    ContDiffOn ℝ ∞
      (fun x ↦ (toLp 2 ![f₀ x, f₁ x, f₂ x, f₃ x] : EuclideanSpace ℝ (Fin 4))) U := by
  have hfun : (fun x ↦ (toLp 2 ![f₀ x, f₁ x, f₂ x, f₃ x] : EuclideanSpace ℝ (Fin 4))) =
      fun x ↦ f₀ x • PiLp.single 2 0 1 + f₁ x • PiLp.single 2 1 1 +
        f₂ x • PiLp.single 2 2 1 + f₃ x • PiLp.single 2 3 1 :=
    funext fun x ↦ eq_sum_single_fin4 (f₀ x) (f₁ x) (f₂ x) (f₃ x)
  rw [hfun]
  exact (((h₀.smul contDiffOn_const).add (h₁.smul contDiffOn_const)).add
    (h₂.smul contDiffOn_const)).add (h₃.smul contDiffOn_const)

private lemma contDiff_coord_fin2 (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).contDiff

private lemma contDiff_coord_fin3 (i : Fin 3) :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q i) :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).contDiff

private lemma inner_fin4_eq (x y : EuclideanSpace ℝ (Fin 4)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma det3_fn (a b c : Fin 3 → ℝ) :
    Matrix.det ![a, b, c] = a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 +
      a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0 :=
  Matrix.det_fin_three (Matrix.of ![a, b, c])

/-! ### 1. One-dimensional quadrature functions on `Set.Ioo (-1 / 2 : ℝ) (1 / 2)` -/

/-- Radical profile $q(s) = \sqrt{1 - s^2}$ for the rotating-curve soliton construction. -/
def rotQ (s : ℝ) : ℝ := √(1 - s ^ 2)
theorem rotQ_def (s : ℝ) : rotQ s = √(1 - s ^ 2) := rfl
@[simp, grind =] theorem rotQ_zero : rotQ 0 = 1 := by simp [rotQ]
/-- Strict positivity and exact square of `rotQ` on $(-1/2, 1/2)$. -/
theorem rotQ_pos {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) : 0 < rotQ s :=
  Real.sqrt_pos.2 (by linarith [one_sub_sq_gt_three_fourths hs])
theorem rotQ_ne_zero {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) : rotQ s ≠ 0 :=
  (rotQ_pos hs).ne'
theorem sq_rotQ {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) : rotQ s ^ 2 = 1 - s ^ 2 :=
  Real.sq_sqrt (by linarith [one_sub_sq_gt_three_fourths hs])

/-- Exact derivative `rotQ' s = -s / rotQ s` and smoothness on $(-1/2, 1/2)$. -/
theorem hasDerivAt_rotQ {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt rotQ (-s / rotQ s) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * s) s :=
    (show (0 : ℝ) - ↑(2 : ℕ) * s ^ (2 - 1) = -2 * s by norm_num) ▸
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s))
  have hd : HasDerivAt rotQ ((-2 * s) / (2 * rotQ s)) s :=
    h1.sqrt (by linarith [one_sub_sq_gt_three_fourths hs])
  exact (show (-2 * s) / (2 * rotQ s) = -s / rotQ s by have := rotQ_ne_zero hs; field_simp) ▸ hd
theorem contDiffOn_rotQ : ContDiffOn ℝ ∞ rotQ (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := fun s hs ↦
  (((contDiff_const.sub (contDiff_id.pow 2)).contDiffAt).sqrt
    (by dsimp; linarith [one_sub_sq_gt_three_fourths hs])).contDiffWithinAt

/-- Rational-radical torsion factor $F(s) = (1 - 2 s^2) / q(s)^7$ on $(-1/2, 1/2)$. -/
def rotF (s : ℝ) : ℝ := (1 - 2 * s ^ 2) / rotQ s ^ 7
theorem rotF_def (s : ℝ) : rotF s = (1 - 2 * s ^ 2) / rotQ s ^ 7 := rfl
@[simp, grind =] theorem rotF_zero : rotF 0 = 1 := by simp [rotF]
/-- Strict positivity and smoothness of `rotF` on $(-1/2, 1/2)$. -/
theorem rotF_pos {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) : 0 < rotF s :=
  div_pos (by linarith [one_sub_two_sq_gt_half hs]) (pow_pos (rotQ_pos hs) 7)
theorem rotF_ne_zero {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) : rotF s ≠ 0 :=
  (rotF_pos hs).ne'
theorem contDiffOn_rotF : ContDiffOn ℝ ∞ rotF (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
  (contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_id.pow 2))).div
    (contDiffOn_rotQ.pow 7) fun _ hs ↦ pow_ne_zero 7 (rotQ_ne_zero hs)

/-- Quadrature function $H(s) = 1 + \frac{4}{3} \int_0^s t\,F(t)^{1/3}\,dt$. -/
def rotH (s : ℝ) : ℝ := 1 + (4 / 3 : ℝ) * ∫ t in (0 : ℝ)..s, t * rotF t ^ ((1 : ℝ) / 3)
theorem rotH_def (s : ℝ) :
    rotH s = 1 + (4 / 3 : ℝ) * ∫ t in (0 : ℝ)..s, t * rotF t ^ ((1 : ℝ) / 3) := rfl
@[simp, grind =] theorem rotH_zero : rotH 0 = 1 := by simp [rotH]

/-- Even-sign quadrature lower bound `1 ≤ rotH s` on $(-1/2, 1/2)$. -/
theorem one_le_rotH {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) : 1 ≤ rotH s := by
  have hint : 0 ≤ ∫ t in (0 : ℝ)..s, t * rotF t ^ ((1 : ℝ) / 3) := by
    rcases le_total 0 s with hs0 | hs0
    · refine intervalIntegral.integral_nonneg hs0 fun t ht ↦ ?_
      have htm : t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩
      exact mul_nonneg ht.1 (Real.rpow_nonneg (rotF_pos htm).le _)
    · have hpos : 0 ≤ ∫ t in s..0, (-t) * rotF t ^ ((1 : ℝ) / 3) := by
        refine intervalIntegral.integral_nonneg hs0 fun t ht ↦ ?_
        have htm : t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
          ⟨by linarith [hs.1, ht.1], by linarith [ht.2]⟩
        exact mul_nonneg (by linarith [ht.2]) (Real.rpow_nonneg (rotF_pos htm).le _)
      have h1 : (fun t : ℝ ↦ (-t) * rotF t ^ ((1 : ℝ) / 3)) =
          fun t ↦ -(t * rotF t ^ ((1 : ℝ) / 3)) := funext fun _ ↦ by ring
      rw [h1, intervalIntegral.integral_neg, intervalIntegral.integral_symm, neg_neg] at hpos
      exact hpos
  rw [rotH_def]; linarith
theorem rotH_pos {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) : 0 < rotH s :=
  lt_of_lt_of_le zero_lt_one (one_le_rotH hs)
theorem rotH_ne_zero {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) : rotH s ≠ 0 :=
  (rotH_pos hs).ne'
private lemma contDiffOn_rotH_integrand :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ t * rotF t ^ ((1 : ℝ) / 3)) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
  contDiffOn_id.mul (contDiffOn_rotF.rpow_const_of_ne fun _ ht ↦ rotF_ne_zero ht)

/-- Exact derivative and smoothness of `rotH` on $(-1/2, 1/2)$. -/
theorem hasDerivAt_rotH {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt rotH ((4 / 3 : ℝ) * s * rotF s ^ ((1 : ℝ) / 3)) s := by
  have hd : HasDerivAt rotH ((4 / 3 : ℝ) * (s * rotF s ^ ((1 : ℝ) / 3))) s :=
    (((hasDerivAt_and_contDiffOn_integral_Ioo (by norm_num) (by norm_num)
      contDiffOn_rotH_integrand).1 s hs).const_mul (4 / 3 : ℝ)).const_add 1
  exact (show (4 / 3 : ℝ) * (s * rotF s ^ ((1 : ℝ) / 3)) =
    (4 / 3 : ℝ) * s * rotF s ^ ((1 : ℝ) / 3) by ring) ▸ hd
theorem contDiffOn_rotH : ContDiffOn ℝ ∞ rotH (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
  contDiffOn_const.add (contDiffOn_const.mul
    (hasDerivAt_and_contDiffOn_integral_Ioo (by norm_num) (by norm_num)
      contDiffOn_rotH_integrand).2)

/-- Radial profile $G(s) = H(s)^{3/4}$ governing the $x$-coordinate of the rotating base curve. -/
def rotG (s : ℝ) : ℝ := rotH s ^ ((3 : ℝ) / 4)
theorem rotG_def (s : ℝ) : rotG s = rotH s ^ ((3 : ℝ) / 4) := rfl
@[simp, grind =] theorem rotG_zero : rotG 0 = 1 := by simp [rotG]
/-- Lower bound `1 ≤ rotG s` and smoothness on $(-1/2, 1/2)$. -/
theorem one_le_rotG {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) : 1 ≤ rotG s :=
  Real.one_le_rpow (one_le_rotH hs) (by positivity)
theorem rotG_pos {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) : 0 < rotG s :=
  lt_of_lt_of_le zero_lt_one (one_le_rotG hs)
theorem contDiffOn_rotG : ContDiffOn ℝ ∞ rotG (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
  contDiffOn_rotH.rpow_const_of_ne fun _ hs ↦ rotH_ne_zero hs

/-- Speed factor $Y(s) = H(s)^{1/4} F(s)^{-1/3}$ satisfying $s'(u) = Y(s(u))$. -/
def rotY (s : ℝ) : ℝ := rotH s ^ ((1 : ℝ) / 4) * rotF s ^ (-(1 : ℝ) / 3)
theorem rotY_def (s : ℝ) : rotY s = rotH s ^ ((1 : ℝ) / 4) * rotF s ^ (-(1 : ℝ) / 3) := rfl
@[simp, grind =] theorem rotY_zero : rotY 0 = 1 := by simp [rotY]
/-- Strict positivity and smoothness of `rotY` on $(-1/2, 1/2)$. -/
theorem rotY_pos {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) : 0 < rotY s :=
  mul_pos (Real.rpow_pos_of_pos (rotH_pos hs) _) (Real.rpow_pos_of_pos (rotF_pos hs) _)
theorem rotY_ne_zero {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) : rotY s ≠ 0 :=
  (rotY_pos hs).ne'
theorem contDiffOn_rotY : ContDiffOn ℝ ∞ rotY (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
  (contDiffOn_rotH.rpow_const_of_ne fun _ hs ↦ rotH_ne_zero hs).mul
    (contDiffOn_rotF.rpow_const_of_ne fun _ hs ↦ rotF_ne_zero hs)

/-- Exact algebraic identity `rotY s ^ 3 * rotF s = rotG s` on $(-1/2, 1/2)$. -/
theorem rotY_cube_mul_rotF {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    rotY s ^ 3 * rotF s = rotG s := by
  rw [rotY_def, rotG_def, mul_pow]
  have hH : (rotH s ^ ((1 : ℝ) / 4)) ^ (3 : ℕ) = rotH s ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (rotH_pos hs).le]; norm_num
  have hF : (rotF s ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) * rotF s = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (rotF_pos hs).le]
    rw [show -(1 : ℝ) / 3 * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
      inv_mul_cancel₀ (rotF_ne_zero hs)]
  rw [mul_assoc, hH, hF, mul_one]

/-- Exact derivative of `rotG` and identity `deriv rotG s * rotY s = s` on $(-1/2, 1/2)$. -/
theorem hasDerivAt_rotG {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt rotG (s * rotH s ^ (-(1 : ℝ) / 4) * rotF s ^ ((1 : ℝ) / 3)) s := by
  have hd : HasDerivAt rotG (((4 / 3 : ℝ) * s * rotF s ^ ((1 : ℝ) / 3)) * ((3 : ℝ) / 4) *
      rotH s ^ ((3 : ℝ) / 4 - 1)) s :=
    (hasDerivAt_rotH hs).rpow_const (p := (3 : ℝ) / 4) (Or.inl (rotH_ne_zero hs))
  have heq : ((4 / 3 : ℝ) * s * rotF s ^ ((1 : ℝ) / 3)) * ((3 : ℝ) / 4) *
      rotH s ^ ((3 : ℝ) / 4 - 1) = s * rotH s ^ (-(1 : ℝ) / 4) * rotF s ^ ((1 : ℝ) / 3) := by
    rw [show (3 : ℝ) / 4 - 1 = -(1 : ℝ) / 4 by norm_num]; ring
  exact heq ▸ hd
theorem deriv_rotG_mul_rotY {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    deriv rotG s * rotY s = s := by
  rw [(hasDerivAt_rotG hs).deriv, rotY_def]
  have hH : rotH s ^ (-(1 : ℝ) / 4) * rotH s ^ ((1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add (rotH_pos hs)]; norm_num
  have hF : rotF s ^ ((1 : ℝ) / 3) * rotF s ^ (-(1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add (rotF_pos hs)]; norm_num
  calc s * rotH s ^ (-(1 : ℝ) / 4) * rotF s ^ ((1 : ℝ) / 3) *
        (rotH s ^ ((1 : ℝ) / 4) * rotF s ^ (-(1 : ℝ) / 3))
      = s * (rotH s ^ (-(1 : ℝ) / 4) * rotH s ^ ((1 : ℝ) / 4)) *
          (rotF s ^ ((1 : ℝ) / 3) * rotF s ^ (-(1 : ℝ) / 3)) := by ring
    _ = s := by rw [hH, hF]; ring

/-! ### 2. Smooth 1D inversion `rotS` on `Set.Ioo (-rotatingDelta) rotatingDelta` -/

private lemma Icc_third_subset_Ioo_half :
    Set.Icc (-1 / 3 : ℝ) (1 / 3) ⊆ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
  fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
private lemma continuousOn_inv_rotY_Icc :
    ContinuousOn (fun r : ℝ ↦ (rotY r)⁻¹) (Set.Icc (-1 / 3 : ℝ) (1 / 3)) :=
  (contDiffOn_rotY.continuousOn.mono Icc_third_subset_Ioo_half).inv₀
    fun _ hr ↦ rotY_ne_zero (Icc_third_subset_Ioo_half hr)
private lemma inv_rotY_pos_Icc : ∀ r ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3), 0 < (rotY r)⁻¹ :=
  fun _ hr ↦ inv_pos.2 (rotY_pos (Icc_third_subset_Ioo_half hr))

/-- Existence of a globally $C^1$ strictly increasing inverse to $\int_{-1/3}^t Y(r)^{-1}\,dr$ on
$[-1/3, 1/3]$. -/
theorem rotInvExists :
    ∃ ψ : ℝ → ℝ, StrictMono ψ ∧ ContDiff ℝ 1 ψ ∧
      (∀ t ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3), ψ (∫ r in (-1 / 3 : ℝ)..t, (rotY r)⁻¹) = t) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) (∫ r in (-1 / 3 : ℝ)..(1 / 3), (rotY r)⁻¹),
        ψ s ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3) ∧
          (∫ r in (-1 / 3 : ℝ)..ψ s, (rotY r)⁻¹) = s ∧ HasDerivAt ψ ((rotY (ψ s))⁻¹)⁻¹ s :=
  TauCeti.exists_contDiff_inverse_intervalIntegral (by norm_num)
    continuousOn_inv_rotY_Icc inv_rotY_pos_Icc

/-- Chosen $C^1$ inverse function $\psi$ and endpoint integrals $c_0, c_1 > 0$. -/
def rotPsi : ℝ → ℝ := rotInvExists.choose
/-- Lower accumulated integral $c_0 = \int_{-1/3}^0 Y(r)^{-1}\,dr > 0$. -/
def rotC0 : ℝ := ∫ r in (-1 / 3 : ℝ)..0, (rotY r)⁻¹
/-- Upper accumulated integral $c_1 = \int_0^{1/3} Y(r)^{-1}\,dr > 0$. -/
def rotC1 : ℝ := ∫ r in (0 : ℝ)..(1 / 3), (rotY r)⁻¹
private lemma rotC0_pos : 0 < rotC0 :=
  integral_pos_of_pos_on_Icc (by norm_num)
    (continuousOn_inv_rotY_Icc.mono fun _ hr ↦ ⟨hr.1, by linarith [hr.2]⟩)
    fun r hr ↦ inv_rotY_pos_Icc r ⟨hr.1, by linarith [hr.2]⟩
private lemma rotC1_pos : 0 < rotC1 :=
  integral_pos_of_pos_on_Icc (by norm_num)
    (continuousOn_inv_rotY_Icc.mono fun _ hr ↦ ⟨by linarith [hr.1], hr.2⟩)
    fun r hr ↦ inv_rotY_pos_Icc r ⟨by linarith [hr.1], hr.2⟩
private lemma rotC0_add_rotC1 : rotC0 + rotC1 = ∫ r in (-1 / 3 : ℝ)..(1 / 3), (rotY r)⁻¹ := by
  have hi0 : IntervalIntegrable (fun r : ℝ ↦ (rotY r)⁻¹) MeasureTheory.volume (-1 / 3) 0 :=
    (continuousOn_inv_rotY_Icc.mono fun r hr ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hr; exact ⟨hr.1, by linarith [hr.2]⟩).intervalIntegrable
  have hi1 : IntervalIntegrable (fun r : ℝ ↦ (rotY r)⁻¹) MeasureTheory.volume 0 (1 / 3) :=
    (continuousOn_inv_rotY_Icc.mono fun r hr ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hr; exact ⟨by linarith [hr.1], hr.2⟩).intervalIntegrable
  exact intervalIntegral.integral_add_adjacent_intervals hi0 hi1

/-- Positive half-width $\delta > 0$ and smooth reparametrization $s(u)$. -/
def rotatingDelta : ℝ := min rotC0 rotC1 / 2
theorem rotatingDelta_pos : 0 < rotatingDelta := half_pos (lt_min rotC0_pos rotC1_pos)
/-- Smooth reparametrization $s(u)$ solving $s'(u) = Y(s(u))$ with $s(0) = 0$. -/
def rotS (u : ℝ) : ℝ := rotPsi (u + rotC0)
theorem rotS_def (u : ℝ) : rotS u = rotPsi (u + rotC0) := rfl
private lemma add_rotC0_mem_Icc {u : ℝ} (hu : u ∈ Set.Ioo (-rotatingDelta) rotatingDelta) :
    u + rotC0 ∈ Set.Icc (0 : ℝ) (∫ r in (-1 / 3 : ℝ)..(1 / 3), (rotY r)⁻¹) := by
  have hd0 : rotatingDelta ≤ rotC0 / 2 :=
    div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
  have hd1 : rotatingDelta ≤ rotC1 / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  exact ⟨by linarith [hu.1, rotC0_pos], by rw [← rotC0_add_rotC1]; linarith [hu.2, rotC1_pos]⟩
@[simp, grind =] theorem rotS_zero : rotS 0 = 0 := by
  rw [rotS_def, zero_add, rotPsi]; exact rotInvExists.choose_spec.2.2.1 0 ⟨by norm_num, by norm_num⟩
theorem rotS_mem_Icc {u : ℝ} (hu : u ∈ Set.Ioo (-rotatingDelta) rotatingDelta) :
    rotS u ∈ Set.Icc (-1 / 3 : ℝ) (1 / 3) := by
  rw [rotS_def, rotPsi]; exact (rotInvExists.choose_spec.2.2.2 (u + rotC0) (add_rotC0_mem_Icc hu)).1
theorem rotS_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (-rotatingDelta) rotatingDelta) :
    rotS u ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := Icc_third_subset_Ioo_half (rotS_mem_Icc hu)

/-- Differential equation `HasDerivAt rotS (rotY (rotS u)) u` on `(-rotatingDelta, rotatingDelta)`.
-/
theorem hasDerivAt_rotS {u : ℝ} (hu : u ∈ Set.Ioo (-rotatingDelta) rotatingDelta) :
    HasDerivAt rotS (rotY (rotS u)) u := by
  have hdψ : HasDerivAt rotPsi ((rotY (rotS u))⁻¹)⁻¹ (u + rotC0) :=
    (rotInvExists.choose_spec.2.2.2 (u + rotC0) (add_rotC0_mem_Icc hu)).2.2
  rw [inv_inv] at hdψ
  have hd : HasDerivAt rotS (rotY (rotS u) * 1) u :=
    hdψ.comp u ((hasDerivAt_id' u).add_const rotC0)
  simpa only [mul_one] using hd
theorem deriv_rotS {u : ℝ} (hu : u ∈ Set.Ioo (-rotatingDelta) rotatingDelta) :
    deriv rotS u = rotY (rotS u) := (hasDerivAt_rotS hu).deriv
@[simp] theorem deriv_rotS_zero : deriv rotS 0 = 1 := by
  rw [deriv_rotS ⟨by linarith [rotatingDelta_pos], rotatingDelta_pos⟩, rotS_zero, rotY_zero]

private lemma contDiffOn_rotS_nat (k : ℕ) :
    ContDiffOn ℝ k rotS (Set.Ioo (-rotatingDelta) rotatingDelta) := by
  induction k with
  | zero =>
    have hψ : Continuous rotPsi := rotInvExists.choose_spec.2.1.continuous
    exact contDiffOn_zero.2 (hψ.comp (continuous_id.add continuous_const)).continuousOn
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one]
    exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2
      ⟨fun u hu ↦ (hasDerivAt_rotS hu).differentiableAt.differentiableWithinAt,
        fun hω ↦ by simp at hω,
        ((contDiffOn_rotY.of_le (by simp)).comp ih fun _ hu ↦ rotS_mem_Ioo hu).congr
          fun u hu ↦ deriv_rotS hu⟩

/-- Smoothness (`ContDiffOn ℝ ∞`) of `rotS` on `Set.Ioo (-rotatingDelta) rotatingDelta`. -/
theorem contDiffOn_rotS : ContDiffOn ℝ ∞ rotS (Set.Ioo (-rotatingDelta) rotatingDelta) :=
  contDiffOn_infty.2 contDiffOn_rotS_nat

/-! ### 3. 3D base curve and moving Frenet frame -/

/-- Polar angle function $\varphi(s) = q(s)^{-1} - 1$ for the 3D base curve. -/
def rotPhi (s : ℝ) : ℝ := (rotQ s)⁻¹ - 1
theorem rotPhi_def (s : ℝ) : rotPhi s = (rotQ s)⁻¹ - 1 := rfl
@[simp, grind =] theorem rotPhi_zero : rotPhi 0 = 0 := by simp [rotPhi]

/-- Exact derivative `rotPhi' s = s / rotQ s ^ 3` on $(-1/2, 1/2)$. -/
theorem hasDerivAt_rotPhi {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt rotPhi (s / rotQ s ^ 3) s := by
  have hq := rotQ_ne_zero hs
  have hd : HasDerivAt rotPhi (-(-s / rotQ s) / rotQ s ^ 2) s :=
    ((hasDerivAt_rotQ hs).fun_inv hq).sub_const 1
  exact (show -(-s / rotQ s) / rotQ s ^ 2 = s / rotQ s ^ 3 by field_simp) ▸ hd
theorem deriv_rotPhi {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    deriv rotPhi s = s / rotQ s ^ 3 := (hasDerivAt_rotPhi hs).deriv

/-- Smoothness (`ContDiffOn ℝ ∞`) of `rotPhi` on $(-1/2, 1/2)$. -/
theorem contDiffOn_rotPhi : ContDiffOn ℝ ∞ rotPhi (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
  (contDiffOn_rotQ.inv fun _ hs ↦ rotQ_ne_zero hs).sub contDiffOn_const

/-- First coordinate $x(u) = G(s(u))$ of the 3D rotating base curve. -/
def rotX (u : ℝ) : ℝ := rotG (rotS u)
theorem rotX_def (u : ℝ) : rotX u = rotG (rotS u) := rfl
@[simp, grind =] theorem rotX_zero : rotX 0 = 1 := by simp [rotX]

/-- Lower bound `1 ≤ rotX u` and positivity on `Set.Ioo (-rotatingDelta) rotatingDelta`. -/
theorem one_le_rotX {u : ℝ} (hu : u ∈ Set.Ioo (-rotatingDelta) rotatingDelta) : 1 ≤ rotX u :=
  one_le_rotG (rotS_mem_Ioo hu)
theorem rotX_pos {u : ℝ} (hu : u ∈ Set.Ioo (-rotatingDelta) rotatingDelta) : 0 < rotX u :=
  rotG_pos (rotS_mem_Ioo hu)
theorem rotX_ne_zero {u : ℝ} (hu : u ∈ Set.Ioo (-rotatingDelta) rotatingDelta) : rotX u ≠ 0 :=
  (rotX_pos hu).ne'

/-- Exact derivative `rotX' u = rotS u` on `Set.Ioo (-rotatingDelta) rotatingDelta`. -/
theorem hasDerivAt_rotX {u : ℝ} (hu : u ∈ Set.Ioo (-rotatingDelta) rotatingDelta) :
    HasDerivAt rotX (rotS u) u := by
  have hs := rotS_mem_Ioo hu
  have hd : HasDerivAt rotX (deriv rotG (rotS u) * rotY (rotS u)) u := by
    rw [(hasDerivAt_rotG hs).deriv]; exact (hasDerivAt_rotG hs).comp u (hasDerivAt_rotS hu)
  exact (deriv_rotG_mul_rotY hs) ▸ hd
theorem deriv_rotX {u : ℝ} (hu : u ∈ Set.Ioo (-rotatingDelta) rotatingDelta) :
    deriv rotX u = rotS u := (hasDerivAt_rotX hu).deriv

/-- Smoothness (`ContDiffOn ℝ ∞`) of `rotX` on `Set.Ioo (-rotatingDelta) rotatingDelta`. -/
theorem contDiffOn_rotX : ContDiffOn ℝ ∞ rotX (Set.Ioo (-rotatingDelta) rotatingDelta) :=
  contDiffOn_rotG.comp contDiffOn_rotS fun _ hu ↦ rotS_mem_Ioo hu

/-- Second coordinate $y(u) = \int_0^u q(s(r)) \cos(\varphi(s(r)))\,dr$ of the 3D base curve. -/
def rotYCoord (u : ℝ) : ℝ := ∫ r in (0 : ℝ)..u, rotQ (rotS r) * Real.cos (rotPhi (rotS r))
theorem rotYCoord_def (u : ℝ) :
    rotYCoord u = ∫ r in (0 : ℝ)..u, rotQ (rotS r) * Real.cos (rotPhi (rotS r)) := rfl
@[simp, grind =] theorem rotYCoord_zero : rotYCoord 0 = 0 := by simp [rotYCoord]

/-- Third coordinate $z(u) = \int_0^u q(s(r)) \sin(\varphi(s(r)))\,dr$ of the 3D base curve. -/
def rotZCoord (u : ℝ) : ℝ := ∫ r in (0 : ℝ)..u, rotQ (rotS r) * Real.sin (rotPhi (rotS r))
theorem rotZCoord_def (u : ℝ) :
    rotZCoord u = ∫ r in (0 : ℝ)..u, rotQ (rotS r) * Real.sin (rotPhi (rotS r)) := rfl
@[simp, grind =] theorem rotZCoord_zero : rotZCoord 0 = 0 := by simp [rotZCoord]

private lemma contDiffOn_rotYCoord_integrand :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ rotQ (rotS r) * Real.cos (rotPhi (rotS r)))
      (Set.Ioo (-rotatingDelta) rotatingDelta) :=
  (contDiffOn_rotQ.comp contDiffOn_rotS fun _ hr ↦ rotS_mem_Ioo hr).mul
    (Real.contDiff_cos.comp_contDiffOn
      (contDiffOn_rotPhi.comp contDiffOn_rotS fun _ hr ↦ rotS_mem_Ioo hr))

private lemma contDiffOn_rotZCoord_integrand :
    ContDiffOn ℝ ∞ (fun r : ℝ ↦ rotQ (rotS r) * Real.sin (rotPhi (rotS r)))
      (Set.Ioo (-rotatingDelta) rotatingDelta) :=
  (contDiffOn_rotQ.comp contDiffOn_rotS fun _ hr ↦ rotS_mem_Ioo hr).mul
    (Real.contDiff_sin.comp_contDiffOn
      (contDiffOn_rotPhi.comp contDiffOn_rotS fun _ hr ↦ rotS_mem_Ioo hr))

/-- Exact derivatives and smoothness of `rotYCoord` and `rotZCoord`. -/
theorem hasDerivAt_rotYCoord {u : ℝ} (hu : u ∈ Set.Ioo (-rotatingDelta) rotatingDelta) :
    HasDerivAt rotYCoord (rotQ (rotS u) * Real.cos (rotPhi (rotS u))) u :=
  (hasDerivAt_and_contDiffOn_integral_Ioo (by linarith [rotatingDelta_pos]) rotatingDelta_pos
    contDiffOn_rotYCoord_integrand).1 u hu
theorem deriv_rotYCoord {u : ℝ} (hu : u ∈ Set.Ioo (-rotatingDelta) rotatingDelta) :
    deriv rotYCoord u = rotQ (rotS u) * Real.cos (rotPhi (rotS u)) :=
  (hasDerivAt_rotYCoord hu).deriv
theorem contDiffOn_rotYCoord : ContDiffOn ℝ ∞ rotYCoord (Set.Ioo (-rotatingDelta) rotatingDelta) :=
  (hasDerivAt_and_contDiffOn_integral_Ioo (by linarith [rotatingDelta_pos]) rotatingDelta_pos
    contDiffOn_rotYCoord_integrand).2
theorem hasDerivAt_rotZCoord {u : ℝ} (hu : u ∈ Set.Ioo (-rotatingDelta) rotatingDelta) :
    HasDerivAt rotZCoord (rotQ (rotS u) * Real.sin (rotPhi (rotS u))) u :=
  (hasDerivAt_and_contDiffOn_integral_Ioo (by linarith [rotatingDelta_pos]) rotatingDelta_pos
    contDiffOn_rotZCoord_integrand).1 u hu
theorem deriv_rotZCoord {u : ℝ} (hu : u ∈ Set.Ioo (-rotatingDelta) rotatingDelta) :
    deriv rotZCoord u = rotQ (rotS u) * Real.sin (rotPhi (rotS u)) :=
  (hasDerivAt_rotZCoord hu).deriv
theorem contDiffOn_rotZCoord : ContDiffOn ℝ ∞ rotZCoord (Set.Ioo (-rotatingDelta) rotatingDelta) :=
  (hasDerivAt_and_contDiffOn_integral_Ioo (by linarith [rotatingDelta_pos]) rotatingDelta_pos
    contDiffOn_rotZCoord_integrand).2

/-- Cylindrical basis vectors $\mathbf{e}_1, \mathbf{e}_r(s), \mathbf{e}_\theta(s)$ in
$\mathbb{R}^3$. -/
def e13 : Fin 3 → ℝ := ![1, 0, 0]
/-- Cylindrical radial vector $\mathbf{e}_r(s) = (0, \cos \varphi(s), \sin \varphi(s))$. -/
def er3 (s : ℝ) : Fin 3 → ℝ := ![0, Real.cos (rotPhi s), Real.sin (rotPhi s)]
/-- Cylindrical azimuthal vector $\mathbf{e}_\theta(s) = (0, -\sin \varphi(s), \cos \varphi(s))$. -/
def eθ3 (s : ℝ) : Fin 3 → ℝ := ![0, -Real.sin (rotPhi s), Real.cos (rotPhi s)]

theorem e13_def : e13 = ![1, 0, 0] := rfl
theorem er3_def (s : ℝ) : er3 s = ![0, Real.cos (rotPhi s), Real.sin (rotPhi s)] := rfl
theorem eθ3_def (s : ℝ) : eθ3 s = ![0, -Real.sin (rotPhi s), Real.cos (rotPhi s)] := rfl

private def cyl3 (s a₁ a₂ a₃ : ℝ) : Fin 3 → ℝ := a₁ • e13 + a₂ • er3 s + a₃ • eθ3 s

private lemma dotProduct_cyl3 (s a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    cyl3 s a₁ a₂ a₃ ⬝ᵥ cyl3 s b₁ b₂ b₃ = a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by
  rw [dotProduct, Fin.sum_univ_three]
  simp only [cyl3, e13, er3, eθ3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  calc _ = a₁ * b₁ + (a₂ * b₂ + a₃ * b₃) * (Real.cos (rotPhi s) ^ 2 + Real.sin (rotPhi s) ^ 2) := by
          ring
    _ = a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by rw [Real.cos_sq_add_sin_sq]; ring

/-- Unit tangent vector $\mathbf{t}(s) = s\,\mathbf{e}_1 + q(s)\,\mathbf{e}_r(s)$. -/
def vecT3 (s : ℝ) : Fin 3 → ℝ := s • e13 + rotQ s • er3 s
/-- Principal normal $\mathbf{n}(s) = q(s)^2\mathbf{e}_1 - s q(s)\mathbf{e}_r(s) +
s\mathbf{e}_\theta(s)$. -/
def vecN3 (s : ℝ) : Fin 3 → ℝ := rotQ s ^ 2 • e13 - (s * rotQ s) • er3 s + s • eθ3 s
/-- Binormal $\mathbf{b}(s) = s q(s)\mathbf{e}_1 - s^2\mathbf{e}_r(s) -
q(s)\mathbf{e}_\theta(s)$. -/
def vecB3 (s : ℝ) : Fin 3 → ℝ := (s * rotQ s) • e13 - s ^ 2 • er3 s - rotQ s • eθ3 s

theorem vecT3_def (s : ℝ) : vecT3 s = s • e13 + rotQ s • er3 s := rfl
theorem vecN3_def (s : ℝ) : vecN3 s = rotQ s ^ 2 • e13 - (s * rotQ s) • er3 s + s • eθ3 s := rfl
theorem vecB3_def (s : ℝ) : vecB3 s = (s * rotQ s) • e13 - s ^ 2 • er3 s - rotQ s • eθ3 s := rfl

private lemma vecT3_eq_cyl3 (s : ℝ) : vecT3 s = cyl3 s s (rotQ s) 0 := by ext i; simp [vecT3, cyl3]
private lemma vecN3_eq_cyl3 (s : ℝ) : vecN3 s = cyl3 s (rotQ s ^ 2) (-s * rotQ s) s := by
  ext i; simp [vecN3, cyl3]; ring
private lemma vecB3_eq_cyl3 (s : ℝ) : vecB3 s = cyl3 s (s * rotQ s) (-s ^ 2) (-rotQ s) := by
  ext i; simp [vecB3, cyl3]; ring

@[simp, grind =] theorem vecT3_zero : vecT3 0 = ![0, 1, 0] := by
  ext i; fin_cases i <;> simp [vecT3, e13, er3]
@[simp, grind =] theorem vecN3_zero : vecN3 0 = ![1, 0, 0] := by
  ext i; fin_cases i <;> simp [vecN3, e13, er3, eθ3]
@[simp, grind =] theorem vecB3_zero : vecB3 0 = ![0, 0, -1] := by
  ext i; fin_cases i <;> simp [vecB3, e13, er3, eθ3]

/-- Orthonormality and orientation of `{vecT3, vecN3, vecB3}` on $(-1/2, 1/2)$. -/
theorem dotProduct_vecT3_self {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    vecT3 s ⬝ᵥ vecT3 s = 1 := by
  rw [vecT3_eq_cyl3, dotProduct_cyl3]; have hq := sq_rotQ hs; nlinarith [hq]

theorem dotProduct_vecN3_self {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    vecN3 s ⬝ᵥ vecN3 s = 1 := by
  rw [vecN3_eq_cyl3, dotProduct_cyl3]
  calc _ = (rotQ s ^ 2) ^ 2 + s ^ 2 * rotQ s ^ 2 + s ^ 2 := by ring
    _ = 1 := by rw [sq_rotQ hs]; ring

theorem dotProduct_vecB3_self {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    vecB3 s ⬝ᵥ vecB3 s = 1 := by
  rw [vecB3_eq_cyl3, dotProduct_cyl3]
  calc _ = s ^ 2 * rotQ s ^ 2 + s ^ 4 + rotQ s ^ 2 := by ring
    _ = 1 := by rw [sq_rotQ hs]; ring

@[simp] theorem dotProduct_vecT3_vecN3 (s : ℝ) : vecT3 s ⬝ᵥ vecN3 s = 0 := by
  rw [vecT3_eq_cyl3, vecN3_eq_cyl3, dotProduct_cyl3]; ring

@[simp] theorem dotProduct_vecT3_vecB3 (s : ℝ) : vecT3 s ⬝ᵥ vecB3 s = 0 := by
  rw [vecT3_eq_cyl3, vecB3_eq_cyl3, dotProduct_cyl3]; ring

theorem dotProduct_vecN3_vecB3 {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    vecN3 s ⬝ᵥ vecB3 s = 0 := by
  rw [vecN3_eq_cyl3, vecB3_eq_cyl3, dotProduct_cyl3]
  calc _ = s * rotQ s * (rotQ s ^ 2 + s ^ 2 - 1) := by ring
    _ = 0 := by rw [sq_rotQ hs]; ring

/-- Positive orientation `Matrix.det ![vecT3 s, vecN3 s, vecB3 s] = 1` on $(-1/2, 1/2)$. -/
theorem det_vecT3_vecN3_vecB3 {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    Matrix.det ![vecT3 s, vecN3 s, vecB3 s] = 1 := by
  rw [det3_fn]
  simp only [vecT3, vecN3, vecB3, e13, er3, eθ3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc _ = (s ^ 2 * rotQ s ^ 2 + s ^ 4 + (rotQ s ^ 2) ^ 2 + s ^ 2 * rotQ s ^ 2) *
          (Real.cos (rotPhi s) ^ 2 + Real.sin (rotPhi s) ^ 2) := by ring
    _ = 1 := by rw [Real.cos_sq_add_sin_sq, sq_rotQ hs]; ring

/-- Signed orientation `Matrix.det ![-vecN3 s, vecT3 s, -vecB3 s] = -1` on $(-1/2, 1/2)$. -/
theorem det_neg_vecN3_vecT3_neg_vecB3 {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    Matrix.det ![-vecN3 s, vecT3 s, -vecB3 s] = -1 := by
  have h1 := det_vecT3_vecN3_vecB3 hs; rw [det3_fn] at h1 ⊢; simp only [Pi.neg_apply]; linarith

private lemma hasDerivAt_er3 {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) (i : Fin 3) :
    HasDerivAt (fun x ↦ er3 x i) ((s / rotQ s ^ 3) * eθ3 s i) s := by
  fin_cases i
  · simpa [er3, eθ3] using hasDerivAt_const s (0 : ℝ)
  · exact (show -Real.sin (rotPhi s) * (s / rotQ s ^ 3) = (s / rotQ s ^ 3) * eθ3 s 1 by
      simp [eθ3]; ring) ▸ ((Real.hasDerivAt_cos (rotPhi s)).comp s (hasDerivAt_rotPhi hs))
  · exact (show Real.cos (rotPhi s) * (s / rotQ s ^ 3) = (s / rotQ s ^ 3) * eθ3 s 2 by
      simp [eθ3]; ring) ▸ ((Real.hasDerivAt_sin (rotPhi s)).comp s (hasDerivAt_rotPhi hs))

private lemma hasDerivAt_eθ3 {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) (i : Fin 3) :
    HasDerivAt (fun x ↦ eθ3 x i) (-(s / rotQ s ^ 3) * er3 s i) s := by
  fin_cases i
  · simpa [er3, eθ3] using hasDerivAt_const s (0 : ℝ)
  · exact (show -(Real.cos (rotPhi s) * (s / rotQ s ^ 3)) = -(s / rotQ s ^ 3) * er3 s 1 by
      simp [er3]; ring) ▸ ((Real.hasDerivAt_sin (rotPhi s)).comp s (hasDerivAt_rotPhi hs)).fun_neg
  · exact (show -Real.sin (rotPhi s) * (s / rotQ s ^ 3) = -(s / rotQ s ^ 3) * er3 s 2 by
      simp [er3]; ring) ▸ ((Real.hasDerivAt_cos (rotPhi s)).comp s (hasDerivAt_rotPhi hs))

private lemma hasDerivAt_cyl3 {f₁ f₂ f₃ : ℝ → ℝ} {d₁ d₂ d₃ s : ℝ}
    (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    (h₁ : HasDerivAt f₁ d₁ s) (h₂ : HasDerivAt f₂ d₂ s) (h₃ : HasDerivAt f₃ d₃ s) :
    HasDerivAt (fun x ↦ cyl3 x (f₁ x) (f₂ x) (f₃ x))
      (cyl3 s d₁ (d₂ - (s / rotQ s ^ 3) * f₃ s) (d₃ + (s / rotQ s ^ 3) * f₂ s)) s := by
  rw [hasDerivAt_pi]; intro i
  have hd := ((h₁.mul_const (e13 i)).add (h₂.mul (hasDerivAt_er3 hs i))).add
    (h₃.mul (hasDerivAt_eθ3 hs i))
  exact (show (d₁ * e13 i + (d₂ * er3 s i + f₂ s * ((s / rotQ s ^ 3) * eθ3 s i))) +
      (d₃ * eθ3 s i + f₃ s * (-(s / rotQ s ^ 3) * er3 s i)) =
      cyl3 s d₁ (d₂ - (s / rotQ s ^ 3) * f₃ s) (d₃ + (s / rotQ s ^ 3) * f₂ s) i by
    simp only [cyl3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) ▸ hd

private lemma hasDerivAt_mul_rotQ {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt (fun x ↦ x * rotQ x) (rotQ s - s ^ 2 / rotQ s) s :=
  (show 1 * rotQ s + s * (-s / rotQ s) = rotQ s - s ^ 2 / rotQ s by
    have := rotQ_ne_zero hs; field_simp; ring) ▸ ((hasDerivAt_id' s).mul (hasDerivAt_rotQ hs))

/-- First Frenet derivative in $s$: `vecT3' s = (rotQ s ^ 2)⁻¹ • vecN3 s` on $(-1/2, 1/2)$. -/
theorem hasDerivAt_vecT3 {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt vecT3 ((rotQ s ^ 2)⁻¹ • vecN3 s) s := by
  rw [funext vecT3_eq_cyl3]
  have hd := hasDerivAt_cyl3 hs (hasDerivAt_id' s) (hasDerivAt_rotQ hs) (hasDerivAt_const s 0)
  have heq : cyl3 s 1 (-s / rotQ s - s / rotQ s ^ 3 * 0) (0 + s / rotQ s ^ 3 * rotQ s) =
      (rotQ s ^ 2)⁻¹ • vecN3 s := by
    have := rotQ_ne_zero hs; rw [vecN3_eq_cyl3]; ext i
    simp only [cyl3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  exact heq ▸ hd

/-- Second Frenet derivative in $s$:
`vecN3' s = -(rotQ s ^ 2)⁻¹ • vecT3 s - (rotQ s ^ 4 * rotF s) • vecB3 s` on $(-1/2, 1/2)$. -/
theorem hasDerivAt_vecN3 {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt vecN3 (-(rotQ s ^ 2)⁻¹ • vecT3 s - (rotQ s ^ 4 * rotF s) • vecB3 s) s := by
  rw [show vecN3 = fun x ↦ cyl3 x (rotQ x ^ 2) (-(x * rotQ x)) x from
    funext fun x ↦ by rw [vecN3_eq_cyl3]; congr 1; ring]
  have hq0 := rotQ_ne_zero hs; have hq2 := sq_rotQ hs
  have hd_q2 : HasDerivAt (fun x ↦ rotQ x ^ 2) (-2 * s) s :=
    (show ↑(2 : ℕ) * rotQ s ^ (2 - 1) * (-s / rotQ s) = -2 * s by field_simp; ring) ▸
      ((hasDerivAt_rotQ hs).pow 2)
  have hd := hasDerivAt_cyl3 hs hd_q2 (hasDerivAt_mul_rotQ hs).fun_neg (hasDerivAt_id' s)
  have heq : cyl3 s (-2 * s) (-(rotQ s - s ^ 2 / rotQ s) - s / rotQ s ^ 3 * s)
      (1 + s / rotQ s ^ 3 * -(s * rotQ s)) =
      -(rotQ s ^ 2)⁻¹ • vecT3 s - (rotQ s ^ 4 * rotF s) • vecB3 s := by
    have hc1 : -2 * s = -((rotQ s ^ 2)⁻¹ * s) - rotQ s ^ 4 * rotF s * (s * rotQ s) := by
      rw [rotF_def]; field_simp; rw [hq2]; ring
    have hc2 : -(rotQ s - s ^ 2 / rotQ s) - s / rotQ s ^ 3 * s =
        -((rotQ s ^ 2)⁻¹ * rotQ s) - rotQ s ^ 4 * rotF s * (-s ^ 2) := by
      rw [rotF_def]; field_simp; rw [hq2]; ring
    have hc3 : 1 + s / rotQ s ^ 3 * -(s * rotQ s) = -(rotQ s ^ 4 * rotF s * (-rotQ s)) := by
      rw [rotF_def]; field_simp; rw [hq2]; ring
    rw [vecT3_eq_cyl3, vecB3_eq_cyl3]; ext i
    simp only [cyl3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hc1, hc2, hc3]; ring
  exact heq ▸ hd

/-- Third Frenet derivative in $s$: `vecB3' s = (rotQ s ^ 4 * rotF s) • vecN3 s` on $(-1/2, 1/2)$.
-/
theorem hasDerivAt_vecB3 {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt vecB3 ((rotQ s ^ 4 * rotF s) • vecN3 s) s := by
  rw [funext vecB3_eq_cyl3]
  have hq0 := rotQ_ne_zero hs; have hq2 := sq_rotQ hs
  have hd_ns2 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-2 * s) s :=
    (show -(↑(2 : ℕ) * s ^ (2 - 1)) = -2 * s by norm_num) ▸ ((hasDerivAt_pow 2 s).fun_neg)
  have hd := hasDerivAt_cyl3 hs (hasDerivAt_mul_rotQ hs) hd_ns2 (hasDerivAt_rotQ hs).fun_neg
  have heq : cyl3 s (rotQ s - s ^ 2 / rotQ s) (-2 * s - s / rotQ s ^ 3 * -rotQ s)
      (-(-s / rotQ s) + s / rotQ s ^ 3 * -s ^ 2) = (rotQ s ^ 4 * rotF s) • vecN3 s := by
    have hc1 : rotQ s - s ^ 2 / rotQ s = rotQ s ^ 4 * rotF s * rotQ s ^ 2 := by
      rw [rotF_def]; field_simp; rw [hq2]; ring
    have hc2 : -2 * s - s / rotQ s ^ 3 * -rotQ s = rotQ s ^ 4 * rotF s * (-s * rotQ s) := by
      rw [rotF_def]; field_simp; rw [hq2]; ring
    have hc3 : -(-s / rotQ s) + s / rotQ s ^ 3 * -s ^ 2 = rotQ s ^ 4 * rotF s * s := by
      rw [rotF_def]; field_simp; rw [hq2]; ring
    rw [vecN3_eq_cyl3]; ext i
    simp only [cyl3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hc1, hc2, hc3]; ring
  exact heq ▸ hd

private lemma contDiffOn_er3_coord (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun s ↦ er3 s i) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
  fin_cases i
  · exact contDiffOn_const
  · exact Real.contDiff_cos.comp_contDiffOn contDiffOn_rotPhi
  · exact Real.contDiff_sin.comp_contDiffOn contDiffOn_rotPhi

private lemma contDiffOn_eθ3_coord (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun s ↦ eθ3 s i) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
  fin_cases i
  · exact contDiffOn_const
  · exact (Real.contDiff_sin.comp_contDiffOn contDiffOn_rotPhi).neg
  · exact Real.contDiff_cos.comp_contDiffOn contDiffOn_rotPhi

private lemma contDiffOn_vecT3_coord (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun s ↦ vecT3 s i) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
  (contDiffOn_id.mul contDiffOn_const).add (contDiffOn_rotQ.mul (contDiffOn_er3_coord i))

private lemma contDiffOn_vecN3_coord (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun s ↦ vecN3 s i) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
  (((contDiffOn_rotQ.pow 2).mul contDiffOn_const).sub
    ((contDiffOn_id.mul contDiffOn_rotQ).mul (contDiffOn_er3_coord i))).add
    (contDiffOn_id.mul (contDiffOn_eθ3_coord i))

private lemma contDiffOn_vecB3_coord (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun s ↦ vecB3 s i) (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
  (((contDiffOn_id.mul contDiffOn_rotQ).mul contDiffOn_const).sub
    ((contDiffOn_id.pow 2).mul (contDiffOn_er3_coord i))).sub
    (contDiffOn_rotQ.mul (contDiffOn_eθ3_coord i))

/-! ### 4. 4D rotating soliton surface, ED² frame, Betchov–Da Rios PDE, and ruled hypersurface -/

/-- Orthogonal rotation in the $(x_0, x_3)$-plane of $\mathbb{R}^4$ mapping $(w_0, w_1, w_2, w_3)$
to $(\cos v\,w_0 - \sin v\,w_3,\,w_1,\,w_2,\,\sin v\,w_0 + \cos v\,w_3)$. -/
def rot4 (v : ℝ) (w : Fin 3 → ℝ) (w3 : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![Real.cos v * w 0 - Real.sin v * w3, w 1, w 2, Real.sin v * w 0 + Real.cos v * w3]

theorem rot4_def (v : ℝ) (w : Fin 3 → ℝ) (w3 : ℝ) :
    rot4 v w w3 = toLp 2
      ![Real.cos v * w 0 - Real.sin v * w3, w 1, w 2, Real.sin v * w 0 + Real.cos v * w3] := rfl

@[simp, grind =] theorem rot4_zero_coord (v : ℝ) (w : Fin 3 → ℝ) (w3 : ℝ) :
    rot4 v w w3 0 = Real.cos v * w 0 - Real.sin v * w3 := rfl
@[simp, grind =] theorem rot4_one_coord (v : ℝ) (w : Fin 3 → ℝ) (w3 : ℝ) :
    rot4 v w w3 1 = w 1 := rfl
@[simp, grind =] theorem rot4_two_coord (v : ℝ) (w : Fin 3 → ℝ) (w3 : ℝ) :
    rot4 v w w3 2 = w 2 := rfl
@[simp, grind =] theorem rot4_three_coord (v : ℝ) (w : Fin 3 → ℝ) (w3 : ℝ) :
    rot4 v w w3 3 = Real.sin v * w 0 + Real.cos v * w3 := rfl

theorem rot4_smul (v c : ℝ) (w : Fin 3 → ℝ) (w3 : ℝ) :
    rot4 v (c • w) (c * w3) = c • rot4 v w w3 := by ext i; fin_cases i <;> simp [rot4] <;> ring

/-- Isometric inner-product preservation `⟪rot4 v a a3, rot4 v b b3⟫ = a ⬝ᵥ b + a3 * b3`. -/
theorem inner_rot4 (v : ℝ) (a b : Fin 3 → ℝ) (a3 b3 : ℝ) :
    ⟪rot4 v a a3, rot4 v b b3⟫ = a ⬝ᵥ b + a3 * b3 := by
  rw [inner_fin4_eq, dotProduct, Fin.sum_univ_three]
  simp only [rot4_zero_coord, rot4_one_coord, rot4_two_coord, rot4_three_coord]
  calc _ = (Real.cos v ^ 2 + Real.sin v ^ 2) * (a 0 * b 0 + a3 * b3) + a 1 * b 1 + a 2 * b 2 := by
          ring
    _ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a3 * b3 := by rw [Real.cos_sq_add_sin_sq]; ring

/-- Key ternary cross-product identity for three rotated spatial vectors:
`tripleCross (rot4 v a 0) (rot4 v b 0) (rot4 v c 0) = rot4 v 0 (-det ![a, b, c])`. -/
theorem tripleCross_rot4 (v : ℝ) (a b c : Fin 3 → ℝ) :
    toLp 2 (Matrix.tripleCross (ofLp (rot4 v a 0)) (ofLp (rot4 v b 0)) (ofLp (rot4 v c 0))) =
      rot4 v 0 (-Matrix.det ![a, b, c]) := by
  ext i; fin_cases i
  · change Matrix.tripleCross _ _ _ 0 = _
    rw [Matrix.tripleCross_zero, det3_fn, det3_fn]; simp [rot4]; ring
  · change Matrix.tripleCross _ _ _ 1 = _
    rw [Matrix.tripleCross_one, det3_fn]; simp [rot4]; ring
  · change Matrix.tripleCross _ _ _ 2 = _
    rw [Matrix.tripleCross_two, det3_fn]; simp [rot4]; ring
  · change Matrix.tripleCross _ _ _ 3 = _
    rw [Matrix.tripleCross_three, det3_fn, det3_fn]; simp [rot4]; ring

private lemma hasDerivAt_rot4_u (v : ℝ) (w : ℝ → Fin 3 → ℝ) (w' : Fin 3 → ℝ)
    (w3 : ℝ → ℝ) (w3' u : ℝ)
    (hw0 : HasDerivAt (fun x ↦ w x 0) (w' 0) u) (hw1 : HasDerivAt (fun x ↦ w x 1) (w' 1) u)
    (hw2 : HasDerivAt (fun x ↦ w x 2) (w' 2) u) (hw3 : HasDerivAt w3 w3' u) :
    HasDerivAt (fun x ↦ rot4 v (w x) (w3 x)) (rot4 v w' w3') u :=
  hasDerivAt_toLp_fin4
    ((hw0.const_mul (Real.cos v)).sub (hw3.const_mul (Real.sin v))) hw1 hw2
    ((hw0.const_mul (Real.sin v)).add (hw3.const_mul (Real.cos v)))

private lemma hasDerivAt_rot4_v (v : ℝ) (w : Fin 3 → ℝ) (w3 : ℝ) :
    HasDerivAt (fun t ↦ rot4 t w w3) (rot4 v ((-w3) • e13) (w 0)) v := by
  have hvec : rot4 v ((-w3) • e13) (w 0) = toLp 2
      ![(-Real.sin v) * w 0 - Real.cos v * w3, 0, 0, Real.cos v * w 0 + (-Real.sin v) * w3] := by
    ext i; fin_cases i <;> simp [rot4, e13] <;> ring
  rw [hvec]
  exact hasDerivAt_toLp_fin4
    (((Real.hasDerivAt_cos v).mul_const (w 0)).sub ((Real.hasDerivAt_sin v).mul_const w3))
    (hasDerivAt_const v (w 1)) (hasDerivAt_const v (w 2))
    (((Real.hasDerivAt_sin v).mul_const (w 0)).add ((Real.hasDerivAt_cos v).mul_const w3))

/-- Open strip domain `rotatingDomain = {p | p 0 ∈ (-rotatingDelta, rotatingDelta)}` in
$\mathbb{R}^2$. -/
def rotatingDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Ioo (-rotatingDelta) rotatingDelta}

theorem rotatingDomain_def :
    rotatingDomain = {p | p 0 ∈ Set.Ioo (-rotatingDelta) rotatingDelta} := rfl
@[simp, grind =] theorem mem_rotatingDomain {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rotatingDomain ↔ p 0 ∈ Set.Ioo (-rotatingDelta) rotatingDelta := Iff.rfl

/-- Openness of `rotatingDomain`. -/
theorem isOpen_rotatingDomain : IsOpen rotatingDomain :=
  isOpen_Ioo.preimage (contDiff_coord_fin2 0).continuous

/-- Basepoint `rotatingOrigin = (0, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def rotatingOrigin : EuclideanSpace ℝ (Fin 2) := toLp 2 ![0, 0]

theorem rotatingOrigin_def : rotatingOrigin = toLp 2 ![0, 0] := rfl
@[simp, grind =] theorem rotatingOrigin_zero : rotatingOrigin 0 = 0 := rfl
@[simp, grind =] theorem rotatingOrigin_one : rotatingOrigin 1 = 0 := rfl

/-- Membership `rotatingOrigin ∈ rotatingDomain`. -/
theorem rotatingOrigin_mem_rotatingDomain : rotatingOrigin ∈ rotatingDomain :=
  ⟨by simp [rotatingDelta_pos], by simp [rotatingDelta_pos]⟩

/-- Smooth rotating-curve Betchov–Da Rios soliton surface
$\Omega_{\mathrm{rot}}(u, v) = (\cos v\,x(u),\,y(u),\,z(u),\,\sin v\,x(u))$ in $\mathbb{R}^4$. -/
def rotatingSoliton (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  rot4 (p 1) ![rotX (p 0), rotYCoord (p 0), rotZCoord (p 0)] 0
/-- Extended Darboux unit tangent field `rotatingT` of `rotatingSoliton`. -/
def rotatingT (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  rot4 (p 1) (vecT3 (rotS (p 0))) 0
/-- Extended Darboux hypersurface unit normal field `rotatingN` of `rotatingSoliton`. -/
def rotatingN (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  rot4 (p 1) (-vecN3 (rotS (p 0))) 0
/-- Extended Darboux Gram–Schmidt normal field `rotatingE` of `rotatingSoliton`. -/
def rotatingE (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  rot4 (p 1) (-vecB3 (rotS (p 0))) 0
/-- Extended Darboux binormal field `rotatingD` of `rotatingSoliton`. -/
def rotatingD (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  toLp 2 ![-Real.sin (p 1), 0, 0, Real.cos (p 1)]
/-- Normal curvature $\kappa_n(u, v) = -Y(s(u)) / q(s(u))^2$ of `rotatingSoliton`. -/
def rotatingKappaN (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -rotY (rotS (p 0)) / rotQ (rotS (p 0)) ^ 2
/-- Second-order geodesic curvature $\kappa_g^2(u, v) = 0$ of `rotatingSoliton`. -/
def rotatingKappaG2 (_ : EuclideanSpace ℝ (Fin 2)) : ℝ := 0
/-- First-order geodesic torsion $\tau_g^1(u, v) = Y(s(u))\,q(s(u))^4\,F(s(u))$ of
`rotatingSoliton`. -/
def rotatingTauG1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  rotY (rotS (p 0)) * rotQ (rotS (p 0)) ^ 4 * rotF (rotS (p 0))

theorem rotatingSoliton_def (p : EuclideanSpace ℝ (Fin 2)) :
    rotatingSoliton p = rot4 (p 1) ![rotX (p 0), rotYCoord (p 0), rotZCoord (p 0)] 0 := rfl
theorem rotatingT_def (p : EuclideanSpace ℝ (Fin 2)) :
    rotatingT p = rot4 (p 1) (vecT3 (rotS (p 0))) 0 := rfl
theorem rotatingN_def (p : EuclideanSpace ℝ (Fin 2)) :
    rotatingN p = rot4 (p 1) (-vecN3 (rotS (p 0))) 0 := rfl
theorem rotatingE_def (p : EuclideanSpace ℝ (Fin 2)) :
    rotatingE p = rot4 (p 1) (-vecB3 (rotS (p 0))) 0 := rfl
theorem rotatingD_def (p : EuclideanSpace ℝ (Fin 2)) :
    rotatingD p = toLp 2 ![-Real.sin (p 1), 0, 0, Real.cos (p 1)] := rfl
theorem rotatingD_eq_rot4 (p : EuclideanSpace ℝ (Fin 2)) : rotatingD p = rot4 (p 1) 0 1 := by
  ext i; fin_cases i <;> simp [rotatingD, rot4]

@[simp, grind =] theorem rotatingKappaN_apply (p : EuclideanSpace ℝ (Fin 2)) :
    rotatingKappaN p = -rotY (rotS (p 0)) / rotQ (rotS (p 0)) ^ 2 := rfl
@[simp, grind =] theorem rotatingKappaG2_apply (p : EuclideanSpace ℝ (Fin 2)) :
    rotatingKappaG2 p = 0 := rfl
@[simp, grind =] theorem rotatingTauG1_apply (p : EuclideanSpace ℝ (Fin 2)) :
    rotatingTauG1 p = rotY (rotS (p 0)) * rotQ (rotS (p 0)) ^ 4 * rotF (rotS (p 0)) := rfl

private lemma contDiffOn_rot4_zero (w : ℝ → Fin 3 → ℝ)
    (hw : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun u ↦ w u i) (Set.Ioo (-rotatingDelta) rotatingDelta)) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ rot4 (p 1) (w (p 0)) 0) rotatingDomain := by
  have cu : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) rotatingDomain :=
    (contDiff_coord_fin2 0).contDiffOn
  have cv : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) rotatingDomain :=
    (contDiff_coord_fin2 1).contDiffOn
  have cw (i : Fin 3) : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ w (p 0) i)
      rotatingDomain := (hw i).comp cu fun _ hp ↦ hp
  exact contDiffOn_toLp_fin4
    (((Real.contDiff_cos.comp_contDiffOn cv).mul (cw 0)).sub
      ((Real.contDiff_sin.comp_contDiffOn cv).mul contDiffOn_const))
    (cw 1) (cw 2)
    (((Real.contDiff_sin.comp_contDiffOn cv).mul (cw 0)).add
      ((Real.contDiff_cos.comp_contDiffOn cv).mul contDiffOn_const))

/-- Smoothness (`ContDiffOn ℝ ∞`) of `rotatingSoliton` and its frame/invariants on
`rotatingDomain`. -/
theorem contDiffOn_rotatingSoliton : ContDiffOn ℝ ∞ rotatingSoliton rotatingDomain := by
  refine contDiffOn_rot4_zero (fun u ↦ ![rotX u, rotYCoord u, rotZCoord u]) fun i ↦ ?_
  fin_cases i
  · exact contDiffOn_rotX
  · exact contDiffOn_rotYCoord
  · exact contDiffOn_rotZCoord
theorem contDiffOn_rotatingT : ContDiffOn ℝ ∞ rotatingT rotatingDomain :=
  contDiffOn_rot4_zero (fun u ↦ vecT3 (rotS u)) fun i ↦
    (contDiffOn_vecT3_coord i).comp contDiffOn_rotS fun _ hu ↦ rotS_mem_Ioo hu
theorem contDiffOn_rotatingN : ContDiffOn ℝ ∞ rotatingN rotatingDomain :=
  contDiffOn_rot4_zero (fun u ↦ -vecN3 (rotS u)) fun i ↦
    ((contDiffOn_vecN3_coord i).comp contDiffOn_rotS fun _ hu ↦ rotS_mem_Ioo hu).neg
theorem contDiffOn_rotatingE : ContDiffOn ℝ ∞ rotatingE rotatingDomain :=
  contDiffOn_rot4_zero (fun u ↦ -vecB3 (rotS u)) fun i ↦
    ((contDiffOn_vecB3_coord i).comp contDiffOn_rotS fun _ hu ↦ rotS_mem_Ioo hu).neg
theorem contDiffOn_rotatingD : ContDiffOn ℝ ∞ rotatingD rotatingDomain := by
  have cv : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) rotatingDomain :=
    (contDiff_coord_fin2 1).contDiffOn
  exact contDiffOn_toLp_fin4 (Real.contDiff_sin.comp_contDiffOn cv).neg
    contDiffOn_const contDiffOn_const (Real.contDiff_cos.comp_contDiffOn cv)
theorem contDiffOn_rotatingKappaN : ContDiffOn ℝ ∞ rotatingKappaN rotatingDomain := by
  have cs : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ rotS (p 0)) rotatingDomain :=
    contDiffOn_rotS.comp (contDiff_coord_fin2 0).contDiffOn fun _ hp ↦ hp
  exact (contDiffOn_rotY.comp cs fun _ hp ↦ rotS_mem_Ioo hp).neg.div
    ((contDiffOn_rotQ.comp cs fun _ hp ↦ rotS_mem_Ioo hp).pow 2)
    fun _ hp ↦ pow_ne_zero 2 (rotQ_ne_zero (rotS_mem_Ioo hp))
theorem contDiffOn_rotatingTauG1 : ContDiffOn ℝ ∞ rotatingTauG1 rotatingDomain := by
  have cs : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ rotS (p 0)) rotatingDomain :=
    contDiffOn_rotS.comp (contDiff_coord_fin2 0).contDiffOn fun _ hp ↦ hp
  exact ((contDiffOn_rotY.comp cs fun _ hp ↦ rotS_mem_Ioo hp).mul
    ((contDiffOn_rotQ.comp cs fun _ hp ↦ rotS_mem_Ioo hp).pow 4)).mul
    (contDiffOn_rotF.comp cs fun _ hp ↦ rotS_mem_Ioo hp)

private lemma norm_eq_one_of_inner_self {x : EuclideanSpace ℝ (Fin 4)} (h : ⟪x, x⟫ = 1) :
    ‖x‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp (by rw [h, one_pow])

/-- Orthonormality and orientation of `{rotatingT, rotatingE, rotatingD, rotatingN}`. -/
theorem norm_rotatingT {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    ‖rotatingT p‖ = 1 :=
  norm_eq_one_of_inner_self (by
    rw [rotatingT_def, inner_rot4, dotProduct_vecT3_self (rotS_mem_Ioo hp), mul_zero, add_zero])
theorem norm_rotatingN {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    ‖rotatingN p‖ = 1 :=
  norm_eq_one_of_inner_self (by
    rw [rotatingN_def, inner_rot4, neg_dotProduct_neg, dotProduct_vecN3_self (rotS_mem_Ioo hp),
      mul_zero, add_zero])
theorem norm_rotatingE {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    ‖rotatingE p‖ = 1 :=
  norm_eq_one_of_inner_self (by
    rw [rotatingE_def, inner_rot4, neg_dotProduct_neg, dotProduct_vecB3_self (rotS_mem_Ioo hp),
      mul_zero, add_zero])
@[simp] theorem norm_rotatingD (p : EuclideanSpace ℝ (Fin 2)) : ‖rotatingD p‖ = 1 :=
  norm_eq_one_of_inner_self (by
    rw [rotatingD_eq_rot4, inner_rot4, zero_dotProduct, zero_add, mul_one])
@[simp] theorem inner_rotatingT_rotatingE (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotatingT p, rotatingE p⟫ = 0 := by
  rw [rotatingT_def, rotatingE_def, inner_rot4, dotProduct_neg, dotProduct_vecT3_vecB3, neg_zero,
    mul_zero, add_zero]
@[simp] theorem inner_rotatingT_rotatingD (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotatingT p, rotatingD p⟫ = 0 := by
  rw [rotatingT_def, rotatingD_eq_rot4, inner_rot4, dotProduct_zero, zero_mul, add_zero]
@[simp] theorem inner_rotatingT_rotatingN (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotatingT p, rotatingN p⟫ = 0 := by
  rw [rotatingT_def, rotatingN_def, inner_rot4, dotProduct_neg, dotProduct_vecT3_vecN3, neg_zero,
    mul_zero, add_zero]
@[simp] theorem inner_rotatingE_rotatingD (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotatingE p, rotatingD p⟫ = 0 := by
  rw [rotatingE_def, rotatingD_eq_rot4, inner_rot4, dotProduct_zero, zero_mul, add_zero]
theorem inner_rotatingE_rotatingN {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    ⟪rotatingE p, rotatingN p⟫ = 0 := by
  rw [rotatingE_def, rotatingN_def, inner_rot4, neg_dotProduct_neg, dotProduct_comm,
    dotProduct_vecN3_vecB3 (rotS_mem_Ioo hp), mul_zero, add_zero]
@[simp] theorem inner_rotatingD_rotatingN (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotatingD p, rotatingN p⟫ = 0 := by
  rw [rotatingD_eq_rot4, rotatingN_def, inner_rot4, zero_dotProduct, mul_zero, add_zero]

/-- Ternary cross-product identity `rotatingD = N × T × E` on `rotatingDomain`. -/
theorem rotatingD_eq_tripleCross {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    rotatingD p = toLp 2
      (Matrix.tripleCross (ofLp (rotatingN p)) (ofLp (rotatingT p)) (ofLp (rotatingE p))) := by
  rw [rotatingN_def, rotatingT_def, rotatingE_def, tripleCross_rot4,
    det_neg_vecN3_vecT3_neg_vecB3 (rotS_mem_Ioo hp), neg_neg, ← rotatingD_eq_rot4]

/-- Strict sign bounds `rotatingKappaN p < 0` and `0 < rotatingTauG1 p` on `rotatingDomain`. -/
theorem rotatingKappaN_neg {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    rotatingKappaN p < 0 :=
  div_neg_of_neg_of_pos (neg_lt_zero.2 (rotY_pos (rotS_mem_Ioo hp)))
    (pow_pos (rotQ_pos (rotS_mem_Ioo hp)) 2)
theorem rotatingKappaN_ne_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    rotatingKappaN p ≠ 0 := (rotatingKappaN_neg hp).ne
theorem rotatingTauG1_pos {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    0 < rotatingTauG1 p :=
  mul_pos (mul_pos (rotY_pos (rotS_mem_Ioo hp)) (pow_pos (rotQ_pos (rotS_mem_Ioo hp)) 4))
    (rotF_pos (rotS_mem_Ioo hp))
theorem rotatingTauG1_ne_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    rotatingTauG1 p ≠ 0 := (rotatingTauG1_pos hp).ne'

/-- Exact `HasDerivAt` of `rotatingSoliton` along the $u$-slice on `rotatingDomain`. -/
theorem hasDerivAt_rotatingSoliton_u {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    HasDerivAt (fun u ↦ rotatingSoliton (toLp 2 ![u, p 1])) (rotatingT p) (p 0) := by
  have hd := hasDerivAt_rot4_u (p 1) (fun u ↦ ![rotX u, rotYCoord u, rotZCoord u])
    ![rotS (p 0), rotQ (rotS (p 0)) * Real.cos (rotPhi (rotS (p 0))),
      rotQ (rotS (p 0)) * Real.sin (rotPhi (rotS (p 0)))]
    (fun _ ↦ 0) 0 (p 0) (hasDerivAt_rotX hp) (hasDerivAt_rotYCoord hp)
    (hasDerivAt_rotZCoord hp) (hasDerivAt_const (p 0) 0)
  have heq : rot4 (p 1) ![rotS (p 0), rotQ (rotS (p 0)) * Real.cos (rotPhi (rotS (p 0))),
      rotQ (rotS (p 0)) * Real.sin (rotPhi (rotS (p 0)))] 0 = rotatingT p := by
    ext i; fin_cases i <;> simp [rotatingT, rot4, vecT3, e13, er3]
  exact heq ▸ hd
theorem deriv_rotatingSoliton_u {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    deriv (fun u ↦ rotatingSoliton (toLp 2 ![u, p 1])) (p 0) = rotatingT p :=
  (hasDerivAt_rotatingSoliton_u hp).deriv

private lemma hasDerivAt_rot4_s {f : ℝ → Fin 3 → ℝ} {d : Fin 3 → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain)
    (hf : HasDerivAt f d (rotS (p 0))) :
    HasDerivAt (fun u ↦ rot4 (p 1) (f (rotS u)) 0)
      (rot4 (p 1) (rotY (rotS (p 0)) • d) 0) (p 0) := by
  have hc (i : Fin 3) : HasDerivAt (fun u ↦ f (rotS u) i) ((rotY (rotS (p 0)) • d) i) (p 0) := by
    have hi : HasDerivAt (fun u ↦ f (rotS u) i) (d i * rotY (rotS (p 0))) (p 0) :=
      (hasDerivAt_pi.1 hf i).comp (p 0) (hasDerivAt_rotS hp)
    exact (show d i * rotY (rotS (p 0)) = (rotY (rotS (p 0)) • d) i from mul_comm _ _) ▸ hi
  exact hasDerivAt_rot4_u (p 1) (fun u ↦ f (rotS u)) (rotY (rotS (p 0)) • d)
    (fun _ ↦ 0) 0 (p 0) (hc 0) (hc 1) (hc 2) (hasDerivAt_const (p 0) 0)

/-- Extended Darboux $u$-slice derivatives of `rotatingT`, `rotatingE`, `rotatingD`, `rotatingN`. -/
theorem hasDerivAt_rotatingT_u {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    HasDerivAt (fun u ↦ rotatingT (toLp 2 ![u, p 1])) (rotatingKappaN p • rotatingN p) (p 0) := by
  have hd := hasDerivAt_rot4_s hp (hasDerivAt_vecT3 (rotS_mem_Ioo hp))
  have heq : rot4 (p 1) (rotY (rotS (p 0)) • (rotQ (rotS (p 0)) ^ 2)⁻¹ • vecN3 (rotS (p 0))) 0 =
      rotatingKappaN p • rotatingN p := by
    ext i; fin_cases i <;> simp [rotatingKappaN, rotatingN, rot4] <;> ring
  exact heq ▸ hd
theorem deriv_rotatingT_u {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    deriv (fun u ↦ rotatingT (toLp 2 ![u, p 1])) (p 0) = rotatingKappaN p • rotatingN p :=
  (hasDerivAt_rotatingT_u hp).deriv

/-- Second $u$-slice derivative $\Omega_{uu} = \kappa_n N$ on `rotatingDomain`. -/
theorem deriv2_rotatingSoliton_u {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    deriv (fun u ↦ deriv (fun s ↦ rotatingSoliton (toLp 2 ![s, p 1])) u) (p 0) =
      rotatingKappaN p • rotatingN p := by
  have hev : (fun u ↦ deriv (fun s ↦ rotatingSoliton (toLp 2 ![s, p 1])) u) =ᶠ[𝓝 (p 0)]
      fun u ↦ rotatingT (toLp 2 ![u, p 1]) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with u hu
    exact deriv_rotatingSoliton_u (p := toLp 2 ![u, p 1]) hu
  rw [hev.deriv_eq]; exact deriv_rotatingT_u hp
theorem inner_deriv2_rotatingSoliton_u_rotatingN {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ rotatingDomain) :
    ⟪deriv (fun u ↦ deriv (fun s ↦ rotatingSoliton (toLp 2 ![s, p 1])) u) (p 0), rotatingN p⟫ =
      rotatingKappaN p := by
  rw [deriv2_rotatingSoliton_u hp, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_rotatingN hp, one_pow, mul_one]

theorem hasDerivAt_rotatingE_u {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    HasDerivAt (fun u ↦ rotatingE (toLp 2 ![u, p 1])) (rotatingTauG1 p • rotatingN p) (p 0) := by
  have hd := hasDerivAt_rot4_s hp (hasDerivAt_vecB3 (rotS_mem_Ioo hp)).fun_neg
  have heq : rot4 (p 1) (rotY (rotS (p 0)) •
      -((rotQ (rotS (p 0)) ^ 4 * rotF (rotS (p 0))) • vecN3 (rotS (p 0)))) 0 =
      rotatingTauG1 p • rotatingN p := by
    ext i; fin_cases i <;> simp [rotatingTauG1, rotatingN, rot4] <;> ring
  exact heq ▸ hd
theorem deriv_rotatingE_u {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    deriv (fun u ↦ rotatingE (toLp 2 ![u, p 1])) (p 0) = rotatingTauG1 p • rotatingN p :=
  (hasDerivAt_rotatingE_u hp).deriv

/-- Vanishing of $\kappa_g^2 = \langle E_u, D \rangle = 0$ on `rotatingDomain`. -/
theorem inner_deriv_rotatingE_u_rotatingD {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ rotatingDomain) :
    ⟪deriv (fun u ↦ rotatingE (toLp 2 ![u, p 1])) (p 0), rotatingD p⟫ = 0 := by
  rw [deriv_rotatingE_u hp, real_inner_smul_left, real_inner_comm, inner_rotatingD_rotatingN,
    mul_zero]
theorem inner_deriv_rotatingE_u_rotatingN {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ rotatingDomain) :
    ⟪deriv (fun u ↦ rotatingE (toLp 2 ![u, p 1])) (p 0), rotatingN p⟫ = rotatingTauG1 p := by
  rw [deriv_rotatingE_u hp, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_rotatingN hp,
    one_pow, mul_one]
@[simp] theorem deriv_rotatingD_u (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun u ↦ rotatingD (toLp 2 ![u, p 1])) (p 0) = 0 := by
  rw [show (fun u ↦ rotatingD (toLp 2 ![u, p 1])) = fun _ ↦ rotatingD p from
    funext fun _ ↦ by ext i; fin_cases i <;> rfl, deriv_const]

theorem hasDerivAt_rotatingN_u {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    HasDerivAt (fun u ↦ rotatingN (toLp 2 ![u, p 1]))
      (-rotatingKappaN p • rotatingT p - rotatingTauG1 p • rotatingE p) (p 0) := by
  have hd := hasDerivAt_rot4_s hp (hasDerivAt_vecN3 (rotS_mem_Ioo hp)).fun_neg
  have heq : rot4 (p 1) (rotY (rotS (p 0)) •
      -(-(rotQ (rotS (p 0)) ^ 2)⁻¹ • vecT3 (rotS (p 0)) -
        (rotQ (rotS (p 0)) ^ 4 * rotF (rotS (p 0))) • vecB3 (rotS (p 0)))) 0 =
      -rotatingKappaN p • rotatingT p - rotatingTauG1 p • rotatingE p := by
    ext i; fin_cases i <;> simp [rotatingKappaN, rotatingTauG1, rotatingT, rotatingE, rot4] <;> ring
  exact heq ▸ hd
theorem deriv_rotatingN_u {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    deriv (fun u ↦ rotatingN (toLp 2 ![u, p 1])) (p 0) =
      -rotatingKappaN p • rotatingT p - rotatingTauG1 p • rotatingE p :=
  (hasDerivAt_rotatingN_u hp).deriv

/-- Third $u$-slice derivative decomposition
$\Omega_{uuu} = -\kappa_n^2 T - \kappa_n \tau_g^1 E + (\kappa_n)_u N$ on `rotatingDomain`. -/
theorem deriv3_rotatingSoliton_u {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    deriv (fun u ↦ deriv (fun w ↦ deriv (fun s ↦ rotatingSoliton (toLp 2 ![s, p 1])) w) u) (p 0) =
      (-(rotatingKappaN p ^ 2)) • rotatingT p +
        (-rotatingKappaN p * rotatingTauG1 p) • rotatingE p +
        deriv (fun u ↦ rotatingKappaN (toLp 2 ![u, p 1])) (p 0) • rotatingN p := by
  have hev :
      (fun u ↦ deriv (fun w ↦ deriv (fun s ↦ rotatingSoliton (toLp 2 ![s, p 1])) w) u) =ᶠ[𝓝 (p 0)]
        fun u ↦ rotatingKappaN (toLp 2 ![u, p 1]) • rotatingN (toLp 2 ![u, p 1]) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with u hu
    exact deriv2_rotatingSoliton_u (p := toLp 2 ![u, p 1]) hu
  have hp_eq : toLp 2 ![p 0, p 1] = p := by ext i; fin_cases i <;> rfl
  have cslice : ContDiffAt ℝ ∞ (fun u ↦ (toLp 2 ![u, p 1] : EuclideanSpace ℝ (Fin 2))) (p 0) := by
    rw [show (fun u ↦ (toLp 2 ![u, p 1] : EuclideanSpace ℝ (Fin 2))) =
      fun u ↦ u • PiLp.single 2 0 1 + p 1 • PiLp.single 2 1 1 from
        funext fun _ ↦ by ext i; fin_cases i <;> simp]
    exact (contDiffAt_id.smul contDiffAt_const).add contDiffAt_const
  have ckn : ContDiffAt ℝ ∞ rotatingKappaN (toLp 2 ![p 0, p 1]) := by
    rw [hp_eq]; exact contDiffOn_rotatingKappaN.contDiffAt (isOpen_rotatingDomain.mem_nhds hp)
  have dkn := (ckn.comp (p 0) cslice).differentiableAt (by simp)
  change DifferentiableAt ℝ (fun u ↦ rotatingKappaN (toLp 2 ![u, p 1])) (p 0) at dkn
  have hd := dkn.hasDerivAt.fun_smul (hasDerivAt_rotatingN_u hp)
  rw [hev.deriv_eq, hd.deriv, hp_eq]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Orthogonality of $\Omega_{uuu}$ to `rotatingD` on `rotatingDomain`. -/
theorem inner_deriv3_rotatingSoliton_u_rotatingD {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ rotatingDomain) :
    ⟪deriv (fun u ↦ deriv (fun w ↦ deriv (fun s ↦ rotatingSoliton (toLp 2 ![s, p 1])) w) u) (p 0),
      rotatingD p⟫ = 0 := by
  rw [deriv3_rotatingSoliton_u hp, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, inner_rotatingT_rotatingD,
    inner_rotatingE_rotatingD, real_inner_comm (rotatingD p) (rotatingN p),
    inner_rotatingD_rotatingN]
  ring

private lemma rotatingSoliton_jerk_proj_eq {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ rotatingDomain) :
    let d3 :=
      deriv (fun u ↦ deriv (fun w ↦ deriv (fun s ↦ rotatingSoliton (toLp 2 ![s, p 1])) w) u) (p 0)
    d3 - ⟪d3, rotatingN p⟫ • rotatingN p - ⟪d3, rotatingT p⟫ • rotatingT p =
      (-rotatingKappaN p * rotatingTauG1 p) • rotatingE p := by
  dsimp only; rw [deriv3_rotatingSoliton_u hp]
  have hTT : ⟪rotatingT p, rotatingT p⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rotatingT hp, one_pow]
  have hNN : ⟪rotatingN p, rotatingN p⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rotatingN hp, one_pow]
  simp only [inner_add_left, real_inner_smul_left, inner_rotatingT_rotatingN,
    inner_rotatingE_rotatingN hp, hNN, hTT,
    show ⟪rotatingE p, rotatingT p⟫ = 0 by rw [real_inner_comm]; exact inner_rotatingT_rotatingE p,
    show ⟪rotatingN p, rotatingT p⟫ = 0 by rw [real_inner_comm]; exact inner_rotatingT_rotatingN p,
    mul_zero, mul_one, add_zero, zero_add]
  abel

/-- Non-vanishing of the Gram–Schmidt normal component of $\Omega_{uuu}$ on `rotatingDomain`. -/
theorem rotatingSoliton_jerk_proj_ne_zero {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ rotatingDomain) :
    let d3 :=
      deriv (fun u ↦ deriv (fun w ↦ deriv (fun s ↦ rotatingSoliton (toLp 2 ![s, p 1])) w) u) (p 0)
    d3 - ⟪d3, rotatingN p⟫ • rotatingN p - ⟪d3, rotatingT p⟫ • rotatingT p ≠ 0 := by
  dsimp only; rw [rotatingSoliton_jerk_proj_eq hp]
  have hpos := mul_pos (neg_pos.2 (rotatingKappaN_neg hp)) (rotatingTauG1_pos hp)
  exact smul_ne_zero hpos.ne' fun h0 ↦ by
    have hn := norm_rotatingE hp; rw [h0, norm_zero] at hn; norm_num at hn

/-- Exact Gram–Schmidt identity recovering `rotatingE` on `rotatingDomain`. -/
theorem rotatingE_eq_gramSchmidt {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    let d3 :=
      deriv (fun u ↦ deriv (fun w ↦ deriv (fun s ↦ rotatingSoliton (toLp 2 ![s, p 1])) w) u) (p 0)
    let proj := d3 - ⟪d3, rotatingN p⟫ • rotatingN p - ⟪d3, rotatingT p⟫ • rotatingT p
    ‖proj‖⁻¹ • proj = rotatingE p := by
  dsimp only; rw [rotatingSoliton_jerk_proj_eq hp]
  have hpos := mul_pos (neg_pos.2 (rotatingKappaN_neg hp)) (rotatingTauG1_pos hp)
  rw [norm_smul, norm_rotatingE hp, mul_one, Real.norm_of_nonneg hpos.le, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul]

/-- Exact `HasDerivAt` of `rotatingSoliton` along the $v$-slice. -/
theorem hasDerivAt_rotatingSoliton_v (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun v ↦ rotatingSoliton (toLp 2 ![p 0, v])) (rotX (p 0) • rotatingD p) (p 1) := by
  have hd : HasDerivAt (fun v ↦ rotatingSoliton (toLp 2 ![p 0, v]))
      (rot4 (p 1) ((-0 : ℝ) • e13) (rotX (p 0))) (p 1) :=
    hasDerivAt_rot4_v (p 1) ![rotX (p 0), rotYCoord (p 0), rotZCoord (p 0)] 0
  have heq : rot4 (p 1) ((-0 : ℝ) • e13) (rotX (p 0)) = rotX (p 0) • rotatingD p := by
    ext i; fin_cases i <;> simp [rot4, rotatingD, e13] <;> ring
  exact heq ▸ hd
theorem deriv_rotatingSoliton_v (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun v ↦ rotatingSoliton (toLp 2 ![p 0, v])) (p 1) = rotX (p 0) • rotatingD p :=
  (hasDerivAt_rotatingSoliton_v p).deriv
private lemma kappaN_sq_mul_tauG1_eq_rotX {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ rotatingDomain) : rotatingKappaN p ^ 2 * rotatingTauG1 p = rotX (p 0) := by
  have hs := rotS_mem_Ioo hp; have := rotQ_ne_zero hs
  rw [rotatingKappaN_apply, rotatingTauG1_apply, rotX_def, ← rotY_cube_mul_rotF hs]; field_simp

/-- **Betchov–Da Rios equation for `rotatingSoliton`**:
$\Omega_v = \Omega_u \times \Omega_{uu} \times \Omega_{uuu}$ on `rotatingDomain`. -/
theorem rotatingSoliton_betchovDaRios {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rotatingDomain) :
    deriv (fun v ↦ rotatingSoliton (toLp 2 ![p 0, v])) (p 1) =
      toLp 2 (Matrix.tripleCross
        (ofLp (deriv (fun s ↦ rotatingSoliton (toLp 2 ![s, p 1])) (p 0)))
        (ofLp (deriv (fun u ↦ deriv (fun s ↦ rotatingSoliton (toLp 2 ![s, p 1])) u) (p 0)))
        (ofLp (deriv (fun u ↦ deriv (fun w ↦
          deriv (fun s ↦ rotatingSoliton (toLp 2 ![s, p 1])) w) u) (p 0)))) := by
  rw [deriv_rotatingSoliton_v, deriv_rotatingSoliton_u hp, deriv2_rotatingSoliton_u hp,
    deriv3_rotatingSoliton_u hp]
  set cT := -(rotatingKappaN p ^ 2)
  set cE := -rotatingKappaN p * rotatingTauG1 p
  set cN := deriv (fun u ↦ rotatingKappaN (toLp 2 ![u, p 1])) (p 0)
  have hcr : Matrix.tripleCross (ofLp (rotatingT p)) (ofLp (rotatingKappaN p • rotatingN p))
      (ofLp (cT • rotatingT p + cE • rotatingE p + cN • rotatingN p)) =
      (rotatingKappaN p ^ 2 * rotatingTauG1 p) •
        Matrix.tripleCross (ofLp (rotatingN p)) (ofLp (rotatingT p)) (ofLp (rotatingE p)) := by
    change Matrix.tripleCross (ofLp (rotatingT p)) (rotatingKappaN p • ofLp (rotatingN p))
        (cT • ofLp (rotatingT p) + cE • ofLp (rotatingE p) + cN • ofLp (rotatingN p)) = _
    rw [Matrix.tripleCross_add_right, Matrix.tripleCross_add_right,
      Matrix.tripleCross_smul_mid, Matrix.tripleCross_smul_right, Matrix.tripleCross_self_outer,
      Matrix.tripleCross_smul_mid, Matrix.tripleCross_smul_right,
      Matrix.tripleCross_swap_left (ofLp (rotatingT p)),
      Matrix.tripleCross_smul_mid, Matrix.tripleCross_smul_right, Matrix.tripleCross_self_right]
    simp only [cE, smul_zero, zero_add, add_zero]
    ext i; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  have htoLp : toLp 2 ((rotatingKappaN p ^ 2 * rotatingTauG1 p) •
      Matrix.tripleCross (ofLp (rotatingN p)) (ofLp (rotatingT p)) (ofLp (rotatingE p))) =
      (rotatingKappaN p ^ 2 * rotatingTauG1 p) • toLp 2
        (Matrix.tripleCross (ofLp (rotatingN p)) (ofLp (rotatingT p)) (ofLp (rotatingE p))) := rfl
  rw [hcr, htoLp, ← rotatingD_eq_tripleCross hp, kappaN_sq_mul_tauG1_eq_rotX hp]

/-- Exact `HasDerivAt` and `deriv` of `rotatingD` along the $v$-slice. -/
theorem hasDerivAt_rotatingD_v (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun v ↦ rotatingD (toLp 2 ![p 0, v]))
      (toLp 2 ![-Real.cos (p 1), 0, 0, -Real.sin (p 1)]) (p 1) := by
  have hd : HasDerivAt (fun v ↦ rot4 v 0 1) (rot4 (p 1) ((-1 : ℝ) • e13) 0) (p 1) :=
    hasDerivAt_rot4_v (p 1) 0 1
  rw [show (fun v ↦ rotatingD (toLp 2 ![p 0, v])) = fun v ↦ rot4 v 0 1 from
    funext fun v ↦ rotatingD_eq_rot4 (toLp 2 ![p 0, v])]
  have heq : rot4 (p 1) ((-1 : ℝ) • e13) 0 = toLp 2 ![-Real.cos (p 1), 0, 0, -Real.sin (p 1)] := by
    ext i; fin_cases i <;> simp [rot4, e13]
  exact heq ▸ hd
theorem deriv_rotatingD_v (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun v ↦ rotatingD (toLp 2 ![p 0, v])) (p 1) =
      toLp 2 ![-Real.cos (p 1), 0, 0, -Real.sin (p 1)] := (hasDerivAt_rotatingD_v p).deriv
theorem deriv_rotatingD_v_eq_neg_rot4 (p : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun v ↦ rotatingD (toLp 2 ![p 0, v])) (p 1) = -rot4 (p 1) e13 0 := by
  rw [deriv_rotatingD_v]; ext i; fin_cases i <;> simp [rot4, e13]

/-! #### Exact evaluations at `rotatingOrigin = (0, 0)` -/

@[simp] theorem rotatingSoliton_rotatingOrigin :
    rotatingSoliton rotatingOrigin = toLp 2 ![1, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [rotatingSoliton, rot4]
@[simp] theorem rotatingT_rotatingOrigin : rotatingT rotatingOrigin = toLp 2 ![0, 1, 0, 0] := by
  ext i; fin_cases i <;> simp [rotatingT, rot4]
@[simp] theorem rotatingE_rotatingOrigin : rotatingE rotatingOrigin = toLp 2 ![0, 0, 1, 0] := by
  ext i; fin_cases i <;> simp [rotatingE, rot4]
@[simp] theorem rotatingD_rotatingOrigin : rotatingD rotatingOrigin = toLp 2 ![0, 0, 0, 1] := by
  ext i; fin_cases i <;> simp [rotatingD]
@[simp] theorem rotatingN_rotatingOrigin : rotatingN rotatingOrigin = toLp 2 ![-1, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [rotatingN, rot4]
/-- Evaluation $\kappa_n(0, 0) = -1$ at `rotatingOrigin`. -/
theorem rotatingKappaN_rotatingOrigin : rotatingKappaN rotatingOrigin = -1 := by
  simp [rotatingKappaN]
/-- Evaluation $\tau_g^1(0, 0) = 1$ at `rotatingOrigin`. -/
theorem rotatingTauG1_rotatingOrigin : rotatingTauG1 rotatingOrigin = 1 := by
  simp [rotatingTauG1]
@[simp] theorem rotatingKappaG2_rotatingOrigin : rotatingKappaG2 rotatingOrigin = 0 := rfl
/-- Evaluation $D_v(0, 0) = (-1, 0, 0, 0)$ at `rotatingOrigin`. -/
theorem deriv_rotatingD_v_rotatingOrigin :
    deriv (fun v ↦ rotatingD (toLp 2 ![rotatingOrigin 0, v])) (rotatingOrigin 1) =
      toLp 2 ![-1, 0, 0, 0] := by rw [deriv_rotatingD_v]; ext i; fin_cases i <;> simp

/-- Vanishing of $-a_{23}(0, 0) = \langle D_v(0, 0), E(0, 0) \rangle = 0$ at `rotatingOrigin`. -/
theorem inner_deriv_rotatingD_v_rotatingE_rotatingOrigin :
    ⟪deriv (fun v ↦ rotatingD (toLp 2 ![rotatingOrigin 0, v])) (rotatingOrigin 1),
      rotatingE rotatingOrigin⟫ = 0 := by
  rw [deriv_rotatingD_v_rotatingOrigin, rotatingE_rotatingOrigin, inner_fin4_eq]; norm_num

/-- Exact evaluation $a_{34}(0, 0) = \langle D_v(0, 0), N(0, 0) \rangle = 1$ at `rotatingOrigin`,
opposite in sign to $(\kappa_n \tau_g^1)(0, 0) = -1$. -/
theorem inner_deriv_rotatingD_v_rotatingN_rotatingOrigin :
    ⟪deriv (fun v ↦ rotatingD (toLp 2 ![rotatingOrigin 0, v])) (rotatingOrigin 1),
      rotatingN rotatingOrigin⟫ = 1 := by
  rw [deriv_rotatingD_v_rotatingOrigin, rotatingN_rotatingOrigin, inner_fin4_eq]; norm_num

/-! #### Smooth ambient ruled hypersurface in $\mathbb{R}^4$ -/

/-- Open domain `{q | q 0 ∈ (-rotatingDelta, rotatingDelta)}` in $\mathbb{R}^3$. -/
def rotatingHypersurfaceDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 ∈ Set.Ioo (-rotatingDelta) rotatingDelta}
theorem rotatingHypersurfaceDomain_def :
    rotatingHypersurfaceDomain = {q | q 0 ∈ Set.Ioo (-rotatingDelta) rotatingDelta} := rfl
@[simp, grind =] theorem mem_rotatingHypersurfaceDomain {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ rotatingHypersurfaceDomain ↔ q 0 ∈ Set.Ioo (-rotatingDelta) rotatingDelta := Iff.rfl
/-- Openness of `rotatingHypersurfaceDomain`. -/
theorem isOpen_rotatingHypersurfaceDomain : IsOpen rotatingHypersurfaceDomain :=
  isOpen_Ioo.preimage (contDiff_coord_fin3 0).continuous

/-- Smooth ambient ruled hypersurface
$\Psi(u, w, v) = \mathrm{rot}_4(v, \gamma(u) + w\,\mathbf{b}(s(u)), 0)$ in $\mathbb{R}^4$. -/
def rotatingHypersurface (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  rot4 (q 2) (![rotX (q 0), rotYCoord (q 0), rotZCoord (q 0)] + q 1 • vecB3 (rotS (q 0))) 0
theorem rotatingHypersurface_def (q : EuclideanSpace ℝ (Fin 3)) :
    rotatingHypersurface q =
      rot4 (q 2) (![rotX (q 0), rotYCoord (q 0), rotZCoord (q 0)] + q 1 • vecB3 (rotS (q 0))) 0 :=
  rfl
/-- Embedding identity `rotatingHypersurface (p 0, 0, p 1) = rotatingSoliton p`. -/
@[simp] theorem rotatingSoliton_eq_rotatingHypersurface (p : EuclideanSpace ℝ (Fin 2)) :
    rotatingHypersurface (toLp 2 ![p 0, 0, p 1]) = rotatingSoliton p := by
  simp [rotatingHypersurface, rotatingSoliton]

/-- Smoothness (`ContDiffOn ℝ ∞`) of `rotatingHypersurface` on `rotatingHypersurfaceDomain`. -/
theorem contDiffOn_rotatingHypersurface :
    ContDiffOn ℝ ∞ rotatingHypersurface rotatingHypersurfaceDomain := by
  have c0 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) rotatingHypersurfaceDomain :=
    (contDiff_coord_fin3 0).contDiffOn
  have c1 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) rotatingHypersurfaceDomain :=
    (contDiff_coord_fin3 1).contDiffOn
  have c2 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) rotatingHypersurfaceDomain :=
    (contDiff_coord_fin3 2).contDiffOn
  have cs := contDiffOn_rotS.comp c0 fun _ hq ↦ hq
  have cB (i : Fin 3) := (contDiffOn_vecB3_coord i).comp cs fun _ hq ↦ rotS_mem_Ioo hq
  have cw0 := (contDiffOn_rotX.comp c0 fun _ hq ↦ hq).add (c1.mul (cB 0))
  have cw1 := (contDiffOn_rotYCoord.comp c0 fun _ hq ↦ hq).add (c1.mul (cB 1))
  have cw2 := (contDiffOn_rotZCoord.comp c0 fun _ hq ↦ hq).add (c1.mul (cB 2))
  exact contDiffOn_toLp_fin4
    (((Real.contDiff_cos.comp_contDiffOn c2).mul cw0).sub
      ((Real.contDiff_sin.comp_contDiffOn c2).mul contDiffOn_const)) cw1 cw2
    (((Real.contDiff_sin.comp_contDiffOn c2).mul cw0).add
      ((Real.contDiff_cos.comp_contDiffOn c2).mul contDiffOn_const))

private lemma differentiableAt_rotatingHypersurface {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ rotatingDomain) :
    DifferentiableAt ℝ rotatingHypersurface (toLp 2 ![p 0, 0, p 1]) :=
  (contDiffOn_rotatingHypersurface.contDiffAt
    (isOpen_rotatingHypersurfaceDomain.mem_nhds hp)).differentiableAt (by simp)

/-- Action of `fderiv ℝ rotatingHypersurface (p 0, 0, p 1)` on the standard basis of
$\mathbb{R}^3$. -/
theorem fderiv_rotatingHypersurface_basis {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ rotatingDomain) :
    fderiv ℝ rotatingHypersurface (toLp 2 ![p 0, 0, p 1]) (EuclideanSpace.single 0 1) =
        rotatingT p ∧
      fderiv ℝ rotatingHypersurface (toLp 2 ![p 0, 0, p 1]) (EuclideanSpace.single 1 1) =
        -rotatingE p ∧
      fderiv ℝ rotatingHypersurface (toLp 2 ![p 0, 0, p 1]) (EuclideanSpace.single 2 1) =
        rotX (p 0) • rotatingD p := by
  have hdf := (differentiableAt_rotatingHypersurface hp).hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · have hc0 := (show (toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 0 1 by
      ext i; fin_cases i <;> simp) ▸ hasDerivAt_toLp_fin3 (hasDerivAt_id' (p 0))
        (hasDerivAt_const (p 0) 0) (hasDerivAt_const (p 0) (p 1))
    have hcomp := hdf.comp_hasDerivAt (p 0) hc0
    change HasDerivAt (fun t ↦ rotatingHypersurface (toLp 2 ![t, 0, p 1])) _ (p 0) at hcomp
    have heq : (fun t ↦ rotatingHypersurface (toLp 2 ![t, 0, p 1])) =
        fun t ↦ rotatingSoliton (toLp 2 ![t, p 1]) :=
      funext fun t ↦ rotatingSoliton_eq_rotatingHypersurface (toLp 2 ![t, p 1])
    rw [heq] at hcomp; exact hcomp.unique (hasDerivAt_rotatingSoliton_u hp)
  · have hc1 := (show (toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 1 1 by
      ext i; fin_cases i <;> simp) ▸ hasDerivAt_toLp_fin3 (hasDerivAt_const (0 : ℝ) (p 0))
        (hasDerivAt_id' (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (p 1))
    have hcomp := hdf.comp_hasDerivAt (0 : ℝ) hc1
    change HasDerivAt (fun t ↦ rotatingHypersurface (toLp 2 ![p 0, t, p 1])) _ 0 at hcomp
    have hlin : (fun t : ℝ ↦ rotatingHypersurface (toLp 2 ![p 0, t, p 1])) =
        fun t ↦ rotatingSoliton p + t • (-rotatingE p) := funext fun t ↦ by
      ext i; fin_cases i <;> simp [rotatingHypersurface, rotatingSoliton, rotatingE, rot4] <;> ring
    rw [hlin] at hcomp
    have hd_lin :=
      ((hasDerivAt_id' (0 : ℝ)).smul_const (-rotatingE p)).const_add (rotatingSoliton p)
    exact hcomp.unique (by simpa using hd_lin)
  · have hc2 := (show (toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 1 by
      ext i; fin_cases i <;> simp) ▸ hasDerivAt_toLp_fin3 (hasDerivAt_const (p 1) (p 0))
        (hasDerivAt_const (p 1) 0) (hasDerivAt_id' (p 1))
    have hcomp := hdf.comp_hasDerivAt (p 1) hc2
    change HasDerivAt (fun t ↦ rotatingHypersurface (toLp 2 ![p 0, 0, t])) _ (p 1) at hcomp
    have heq : (fun t ↦ rotatingHypersurface (toLp 2 ![p 0, 0, t])) =
        fun t ↦ rotatingSoliton (toLp 2 ![p 0, t]) :=
      funext fun t ↦ rotatingSoliton_eq_rotatingHypersurface (toLp 2 ![p 0, t])
    rw [heq] at hcomp; exact hcomp.unique (hasDerivAt_rotatingSoliton_v p)

/-- Explicit linear expansion of `fderiv ℝ rotatingHypersurface (p 0, 0, p 1)`. -/
theorem fderiv_rotatingHypersurface_apply {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ rotatingDomain) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ rotatingHypersurface (toLp 2 ![p 0, 0, p 1]) v =
      v 0 • rotatingT p - v 1 • rotatingE p + (v 2 * rotX (p 0)) • rotatingD p := by
  obtain ⟨h0, h1, h2⟩ := fderiv_rotatingHypersurface_basis hp
  conv_lhs => rw [show v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
    v 2 • EuclideanSpace.single 2 1 by ext i; fin_cases i <;> simp]
  rw [map_add, map_add, map_smul, map_smul, map_smul, h0, h1, h2, smul_neg, ← sub_eq_add_neg,
    smul_smul]

/-- Immersion property: `fderiv ℝ rotatingHypersurface (p 0, 0, p 1)` is injective on
`rotatingDomain`. -/
theorem injective_fderiv_rotatingHypersurface {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ rotatingDomain) :
    Function.Injective (fderiv ℝ rotatingHypersurface (toLp 2 ![p 0, 0, p 1])) := by
  intro u w huw; set v := u - w
  have hv : fderiv ℝ rotatingHypersurface (toLp 2 ![p 0, 0, p 1]) v = 0 := by
    rw [map_sub, huw, sub_self]
  rw [fderiv_rotatingHypersurface_apply hp v] at hv
  have hTT : ⟪rotatingT p, rotatingT p⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rotatingT hp, one_pow]
  have hEE : ⟪rotatingE p, rotatingE p⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rotatingE hp, one_pow]
  have hDD : ⟪rotatingD p, rotatingD p⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_rotatingD p, one_pow]
  have hv0 : v 0 = 0 := by
    have h := congr_arg (fun z ↦ ⟪z, rotatingT p⟫) hv
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_zero_left, hTT,
      real_inner_comm (rotatingT p) (rotatingE p), inner_rotatingT_rotatingE,
      real_inner_comm (rotatingT p) (rotatingD p), inner_rotatingT_rotatingD] at h; linarith
  have hv1 : v 1 = 0 := by
    have h := congr_arg (fun z ↦ ⟪z, rotatingE p⟫) hv
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_zero_left, hEE,
      inner_rotatingT_rotatingE, real_inner_comm (rotatingE p) (rotatingD p),
      inner_rotatingE_rotatingD] at h; linarith
  have hv2 : v 2 = 0 := by
    have h := congr_arg (fun z ↦ ⟪z, rotatingD p⟫) hv
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_zero_left, hDD,
      inner_rotatingT_rotatingD, inner_rotatingE_rotatingD, mul_zero, sub_zero, zero_add,
      mul_one] at h
    exact (mul_eq_zero.mp h).resolve_right (rotX_ne_zero hp)
  exact sub_eq_zero.mp (by ext i; fin_cases i <;> assumption)

/-- Normal orthogonality: `rotatingN p` is orthogonal to the tangent hyperplane of
`rotatingHypersurface` at `(p 0, 0, p 1)` for every `p ∈ rotatingDomain`. -/
theorem inner_fderiv_rotatingHypersurface_rotatingN {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ rotatingDomain) (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪fderiv ℝ rotatingHypersurface (toLp 2 ![p 0, 0, p 1]) v, rotatingN p⟫ = 0 := by
  rw [fderiv_rotatingHypersurface_apply hp v, inner_add_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    inner_rotatingT_rotatingN, inner_rotatingE_rotatingN hp, inner_rotatingD_rotatingN]
  ring

end Papers.arxiv_2406_05139
