module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "On a planar random motion with asymptotically correlated components", arXiv:2408.01825,
   https://arxiv.org/abs/2408.01825. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2408_01825.InteriorCharFunc
public import Papers.arxiv_2408_01825.PoissonThinning
public import Papers.arxiv_2408_01825.Process
public import Papers.arxiv_2408_01825.TelegraphLaw

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Characteristic Function and Distributional Law of the Poisson–Uniform 1D Telegraph Path

Evaluates the exponential simplex series `∑' n, μ^n simplexIter (i r) n t` via term-by-term
differentiation and second-order ODE uniqueness, establishing that the characteristic function and
pushforward law of `(poissonUniformLaw mu t, telegraph1DPath v t)` coincide with Kac's exact
one-dimensional telegraph distribution `telegraphLaw mu v t`.

## Main declarations

* `Papers.arxiv_2408_01825.half_simplexSeriesAux_add_neg`:
  power-series representation of `telegraphChfFactor` via iterated simplex integrals.
* `Papers.arxiv_2408_01825.charFun_map_telegraph1DPath`,
  `Papers.arxiv_2408_01825.map_telegraph1DPath_eq_telegraphLaw`: characteristic function identity
  and distributional equivalence for Kac's 1D telegraph process.

## Source correspondence

* `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`, Section 2,
  Theorem 2 `\label{thm:decomp}`): `charFun_map_telegraph1DPath`,
  `map_telegraph1DPath_eq_telegraphLaw`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_01825

/-! ### 1. Power-series evaluation of `simplexIter` and 1D telegraph characteristic function -/

/-- Exponential generating series `∑' n, μ^n simplexIter (i r) n t` for the alternating path
integral conditioned on a fixed initial sign. -/
def simplexSeriesAux (mu r t : ℝ) : ℂ :=
  ∑' n : ℕ, (mu : ℂ) ^ n * simplexIter (Complex.I * r) n t

/-- Definitional unfolding of `simplexSeriesAux`. -/
theorem simplexSeriesAux_def (mu r t : ℝ) :
    simplexSeriesAux mu r t = ∑' n : ℕ, (mu : ℂ) ^ n * simplexIter (Complex.I * r) n t := by
  unfold simplexSeriesAux; rfl

private def simplexDerivSeries (mu r t : ℝ) : ℂ :=
  ∑' n : ℕ, (mu : ℂ) ^ n * (Complex.I * r * (-1 : ℂ) ^ n * simplexIter (Complex.I * r) n t)

private lemma norm_simplexSeriesAux_term_le (mu r t : ℝ) (n : ℕ) :
    ‖(mu : ℂ) ^ n * simplexIter (Complex.I * r) n t‖ ≤ (|mu| * |t|) ^ n / (n.factorial : ℝ) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (norm_simplexIter_le_abs n t) (by positivity)

/-- Summability of norms in `simplexSeriesAux`. -/
theorem summable_norm_simplexSeriesAux (mu r t : ℝ) :
    Summable fun n : ℕ ↦ ‖(mu : ℂ) ^ n * simplexIter (Complex.I * r) n t‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_simplexSeriesAux_term_le mu r t)
    (Real.summable_pow_div_factorial (|mu| * |t|))

private lemma summable_simplexSeriesAux (mu r t : ℝ) :
    Summable fun n : ℕ ↦ (mu : ℂ) ^ n * simplexIter (Complex.I * r) n t :=
  (summable_norm_simplexSeriesAux mu r t).of_norm

private lemma summable_simplexDerivSeries (mu r t : ℝ) :
    Summable fun n : ℕ ↦
      (mu : ℂ) ^ n * (Complex.I * r * (-1 : ℂ) ^ n * simplexIter (Complex.I * r) n t) := by
  have heq : (fun n : ℕ ↦
      (mu : ℂ) ^ n * (Complex.I * r * (-1 : ℂ) ^ n * simplexIter (Complex.I * r) n t)) =
      fun n : ℕ ↦ Complex.I * r * (((-mu : ℝ) : ℂ) ^ n * simplexIter (Complex.I * r) n t) := by
    ext n; push_cast; ring
  rw [heq]; exact Summable.mul_left _ (summable_simplexSeriesAux (-mu) r t)

private lemma simplexSeriesAux_zero (mu r : ℝ) : simplexSeriesAux mu r 0 = 1 := by
  rw [simplexSeriesAux, tsum_eq_single 0]
  · simp [simplexIter_zero]
  · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp [simplexIter_succ]

private lemma simplexDerivSeries_zero (mu r : ℝ) : simplexDerivSeries mu r 0 = Complex.I * r := by
  rw [simplexDerivSeries, tsum_eq_single 0]
  · simp [simplexIter_zero]
  · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp [simplexIter_succ]

private lemma hasDerivAt_simplexSeriesAux_and_deriv (mu r : ℝ) {R : ℝ} (hR : 0 < R) :
    (∀ s ∈ Ioo (-R) R, HasDerivAt (simplexSeriesAux mu r)
      (simplexDerivSeries mu r s + (mu : ℂ) * simplexSeriesAux mu r s) s) ∧
    (∀ s ∈ Ioo (-R) R, HasDerivAt (simplexDerivSeries mu r)
      ((Complex.I * r) ^ 2 * simplexSeriesAux mu r s -
        (mu : ℂ) * simplexDerivSeries mu r s) s) := by
  let f : ℕ → ℝ → ℂ := fun n s ↦ (mu : ℂ) ^ n * simplexIter (Complex.I * r) n s
  let f' : ℕ → ℝ → ℂ := fun n s ↦
    match n with
    | 0 => Complex.I * r * Complex.exp (Complex.I * r * s)
    | m + 1 => (mu : ℂ) ^ (m + 1) *
        (Complex.I * r * (-1 : ℂ) ^ (m + 1) * simplexIter (Complex.I * r) (m + 1) s +
          simplexIter (Complex.I * r) m s)
  let g : ℕ → ℝ → ℂ := fun n s ↦
    (mu : ℂ) ^ n * (Complex.I * r * (-1 : ℂ) ^ n * simplexIter (Complex.I * r) n s)
  let g' : ℕ → ℝ → ℂ := fun n s ↦
    match n with
    | 0 => (Complex.I * r) ^ 2 * Complex.exp (Complex.I * r * s)
    | m + 1 => (mu : ℂ) ^ (m + 1) * (Complex.I * r * (-1 : ℂ) ^ (m + 1)) *
        (Complex.I * r * (-1 : ℂ) ^ (m + 1) * simplexIter (Complex.I * r) (m + 1) s +
          simplexIter (Complex.I * r) m s)
  have hf_deriv : ∀ n s, HasDerivAt (f n) (f' n s) s := by
    intro n s; cases n with
    | zero =>
        have hfn : f 0 = fun u : ℝ ↦ Complex.exp (Complex.I * r * u) :=
          funext fun u ↦ by simp [f, simplexIter_zero]
        have hin : HasDerivAt (fun u : ℝ ↦ Complex.I * (r : ℂ) * (u : ℂ)) (Complex.I * r) s := by
          simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (Complex.I * r)
        rw [hfn]; simpa [f', Function.comp_def, mul_comm] using
          (Complex.hasDerivAt_exp (Complex.I * r * s)).comp s hin
    | succ m =>
        exact (hasDerivAt_simplexIter_succ (Complex.I * r) m s).const_mul ((mu : ℂ) ^ (m + 1))
  have hg_deriv : ∀ n s, HasDerivAt (g n) (g' n s) s := by
    intro n s; cases n with
    | zero =>
        have hfn : g 0 = fun u : ℝ ↦ (Complex.I * r) * Complex.exp (Complex.I * r * u) :=
          funext fun u ↦ by simp [g, simplexIter_zero]
        have hin : HasDerivAt (fun u : ℝ ↦ Complex.I * (r : ℂ) * (u : ℂ)) (Complex.I * r) s := by
          simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (Complex.I * r)
        rw [hfn]; refine (((Complex.hasDerivAt_exp (Complex.I * r * s)).comp s hin).const_mul
          (Complex.I * r)).congr_deriv ?_; dsimp only [g']; ring
    | succ m =>
        have hfn : g (m + 1) = fun u : ℝ ↦
            ((mu : ℂ) ^ (m + 1) * (Complex.I * r * (-1 : ℂ) ^ (m + 1))) *
              simplexIter (Complex.I * r) (m + 1) u :=
          funext fun u ↦ by simp only [g]; ring
        rw [hfn]; exact (hasDerivAt_simplexIter_succ (Complex.I * r) m s).const_mul _
  let u1 : ℕ → ℝ := fun n ↦
    match n with
    | 0 => |r|
    | m + 1 => |mu| ^ (m + 1) * (|r| * R ^ (m + 1) / ((m + 1).factorial : ℝ) +
        R ^ m / (m.factorial : ℝ))
  have hu1_sum : Summable u1 := by
    rw [← summable_nat_add_iff 1]
    have h1 : Summable fun m : ℕ ↦ |r| * ((|mu| * R) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
      ((Real.summable_pow_div_factorial (|mu| * R)).comp_injective
        (add_left_injective 1)).mul_left _
    have h2 : Summable fun m : ℕ ↦ |mu| * ((|mu| * R) ^ m / (m.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial (|mu| * R)).mul_left _
    refine Summable.of_nonneg_of_le (fun m ↦ by dsimp only [u1]; positivity) (fun m ↦ ?_)
      (h1.add h2)
    dsimp only [u1]; rw [mul_pow, pow_succ']; ring_nf; exact le_rfl
  have hnorm_c : ∀ m : ℕ, ‖Complex.I * (r : ℂ) * (-1 : ℂ) ^ (m + 1)‖ = |r| := fun m ↦ by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, norm_neg, norm_one, one_pow,
      one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hbound1 : ∀ n s, s ∈ Ioo (-R) R → ‖f' n s‖ ≤ u1 n := by
    intro n s hs; have hs_abs : |s| ≤ R := (abs_lt.mpr hs).le; cases n with
    | zero =>
        dsimp only [f', u1]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          show Complex.I * (r : ℂ) * (s : ℂ) = ((r * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    | succ m =>
        dsimp only [f', u1]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ‖Complex.I * r * (-1 : ℂ) ^ (m + 1) * simplexIter (Complex.I * r) (m + 1) s +
                simplexIter (Complex.I * r) m s‖
            ≤ ‖Complex.I * r * (-1 : ℂ) ^ (m + 1) * simplexIter (Complex.I * r) (m + 1) s‖ +
                ‖simplexIter (Complex.I * r) m s‖ := norm_add_le _ _
          _ ≤ |r| * R ^ (m + 1) / ((m + 1).factorial : ℝ) + R ^ m / (m.factorial : ℝ) := by
              rw [norm_mul, hnorm_c, mul_div_assoc]
              exact add_le_add
                (mul_le_mul_of_nonneg_left ((norm_simplexIter_le_abs (m + 1) s).trans
                  (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hs_abs _)
                    (Nat.cast_nonneg _))) (abs_nonneg _))
                ((norm_simplexIter_le_abs m s).trans
                  (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hs_abs _)
                    (Nat.cast_nonneg _)))
  have hbound2 : ∀ n s, s ∈ Ioo (-R) R → ‖g' n s‖ ≤ |r| * u1 n := by
    intro n s hs; have h1 := hbound1 n s hs; cases n with
    | zero =>
        dsimp only [g', f', u1] at h1 ⊢
        rw [sq, mul_assoc, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    | succ m =>
        have hg_eq : g' (m + 1) s = (Complex.I * r * (-1 : ℂ) ^ (m + 1)) * f' (m + 1) s := by
          dsimp only [g', f']; ring
        rw [hg_eq, norm_mul, hnorm_c]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have h0_mem : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR, hR⟩
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hd := hasDerivAt_tsum_of_isPreconnected hu1_sum isOpen_Ioo isPreconnected_Ioo
      (fun n y _ ↦ hf_deriv n y) hbound1 h0_mem (summable_simplexSeriesAux mu r 0) hs
    have hsum1 : Summable (f' · s) := Summable.of_norm_bounded hu1_sum fun n ↦ hbound1 n s hs
    have ha : Summable fun m : ℕ ↦ (mu : ℂ) ^ (m + 1) *
        (Complex.I * r * (-1 : ℂ) ^ (m + 1) * simplexIter (Complex.I * r) (m + 1) s) :=
      (summable_simplexDerivSeries mu r s).comp_injective (add_left_injective 1)
    have hb : Summable fun m : ℕ ↦ (mu : ℂ) * f m s :=
      Summable.mul_left _ (summable_simplexSeriesAux mu r s)
    have hsplit : (∑' n : ℕ, f' n s) =
        simplexDerivSeries mu r s + (mu : ℂ) * simplexSeriesAux mu r s := by
      rw [hsum1.tsum_eq_zero_add,
        show (∑' m : ℕ, f' (m + 1) s) = (∑' m : ℕ, (mu : ℂ) ^ (m + 1) *
            (Complex.I * r * (-1 : ℂ) ^ (m + 1) * simplexIter (Complex.I * r) (m + 1) s)) +
          (∑' m : ℕ, (mu : ℂ) * f m s) by
          rw [← ha.tsum_add hb]; congr 1 with m; dsimp only [f', f]; ring,
        tsum_mul_left, ← add_assoc,
        show f' 0 s = (mu : ℂ) ^ 0 *
            (Complex.I * r * (-1 : ℂ) ^ 0 * simplexIter (Complex.I * r) 0 s) by
          simp [f', simplexIter_zero],
        ← (summable_simplexDerivSeries mu r s).tsum_eq_zero_add]
      rfl
    rwa [hsplit] at hd
  · have hd := hasDerivAt_tsum_of_isPreconnected (hu1_sum.mul_left _) isOpen_Ioo isPreconnected_Ioo
      (fun n y _ ↦ hg_deriv n y) hbound2 h0_mem (summable_simplexDerivSeries mu r 0) hs
    have hsum2 : Summable (g' · s) :=
      Summable.of_norm_bounded (hu1_sum.mul_left _) fun n ↦ hbound2 n s hs
    have ha : Summable fun m : ℕ ↦ (Complex.I * r) ^ 2 * f (m + 1) s :=
      Summable.mul_left _ ((summable_simplexSeriesAux mu r s).comp_injective (add_left_injective 1))
    have hb : Summable fun m : ℕ ↦ (-(mu : ℂ)) * g m s :=
      Summable.mul_left _ (summable_simplexDerivSeries mu r s)
    have hsplit : (∑' n : ℕ, g' n s) =
        (Complex.I * r) ^ 2 * simplexSeriesAux mu r s - (mu : ℂ) * simplexDerivSeries mu r s := by
      have hsum_f : Summable fun m : ℕ ↦ (Complex.I * r) ^ 2 * f m s :=
        Summable.mul_left _ (summable_simplexSeriesAux mu r s)
      rw [hsum2.tsum_eq_zero_add,
        show (∑' m : ℕ, g' (m + 1) s) = (∑' m : ℕ, (Complex.I * r) ^ 2 * f (m + 1) s) +
          (∑' m : ℕ, (-(mu : ℂ)) * g m s) by
          rw [← ha.tsum_add hb]; congr 1 with m; dsimp only [g', f, g]
          have hneg1 : ((-1 : ℂ) ^ (m + 1)) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
          calc (mu : ℂ) ^ (m + 1) * (Complex.I * r * (-1 : ℂ) ^ (m + 1)) *
                (Complex.I * r * (-1 : ℂ) ^ (m + 1) * simplexIter (Complex.I * r) (m + 1) s +
                  simplexIter (Complex.I * r) m s)
              = (Complex.I * r) ^ 2 * ((-1 : ℂ) ^ (m + 1)) ^ 2 *
                  ((mu : ℂ) ^ (m + 1) * simplexIter (Complex.I * r) (m + 1) s) +
                (-(mu : ℂ)) * ((mu : ℂ) ^ m *
                  (Complex.I * r * (-1 : ℂ) ^ m * simplexIter (Complex.I * r) m s)) := by
                rw [pow_succ', pow_succ' (-1 : ℂ)]; ring
            _ = (Complex.I * r) ^ 2 * f (m + 1) s + (-(mu : ℂ)) * g m s := by
                dsimp only [f, g]; rw [hneg1]; ring,
        tsum_mul_left, ← add_assoc,
        show g' 0 s = (Complex.I * r) ^ 2 * f 0 s by simp [g', f, simplexIter_zero]]
      have h0_shift := hsum_f.tsum_eq_zero_add
      rw [← tsum_mul_left, ← h0_shift]
      simp only [simplexSeriesAux, simplexDerivSeries, f, g, sub_eq_add_neg, tsum_mul_left]
      ring
    rwa [hsplit] at hd

private def chfKernel (z : ℂ) (τ : ℝ) : ℂ :=
  if z = 0 then (τ : ℂ) else Complex.sinh (z * τ) / z

private lemma hasDerivAt_chfKernel (z : ℂ) (τ : ℝ) :
    HasDerivAt (chfKernel z) (Complex.cosh (z * τ)) τ := by
  by_cases hz : z = 0
  · subst hz; have hfn : chfKernel 0 = fun s : ℝ ↦ (s : ℂ) := funext fun s ↦ by simp [chfKernel]
    rw [hfn]; simpa using (hasDerivAt_id τ).ofReal_comp
  · have hfn : chfKernel z = fun s : ℝ ↦ Complex.sinh (z * s) / z :=
      funext fun s ↦ by simp [chfKernel, hz]
    have hin : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z τ := by
      simpa using ((hasDerivAt_id τ).ofReal_comp).const_mul z
    rw [hfn]; refine (((Complex.hasDerivAt_sinh (z * τ)).comp τ hin).div_const z).congr_deriv ?_
    field_simp [hz]

private lemma uniqueness_second_order {z : ℂ} {W W' : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hW : ∀ s ∈ Ioo (-R) R, HasDerivAt W (W' s) s)
    (hW' : ∀ s ∈ Ioo (-R) R, HasDerivAt W' (z ^ 2 * W s) s)
    (h0 : W 0 = 0) (h0' : W' 0 = 0) {t : ℝ} (ht : t ∈ Ioo (-R) R) : W t = 0 := by
  let Φ : ℝ → ℂ := fun s ↦ Complex.cosh (z * (t - s)) * W s + chfKernel z (t - s) * W' s
  have hΦ_deriv : ∀ s ∈ Ioo (-R) R, HasDerivAt Φ 0 s := by
    intro s hs
    have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) s := (hasDerivAt_id s).const_sub t
    have h1 : HasDerivAt (fun u : ℝ ↦ Complex.cosh (z * (t - u)))
        (-(z ^ 2 * chfKernel z (t - s))) s := by
      have hin : HasDerivAt (fun u : ℝ ↦ z * ((t : ℂ) - (u : ℂ))) (-z) s := by
        simpa using (((Complex.ofRealCLM.hasDerivAt (x := s)).const_sub (t : ℂ)).const_mul z)
      have hc := (Complex.hasDerivAt_cosh (z * ((t : ℂ) - (s : ℂ)))).comp s hin
      refine hc.congr_deriv ?_
      by_cases hz : z = 0
      · subst hz; simp
      · simp only [chfKernel, hz, ↓reduceIte]
        rw [show z * ((t - s : ℝ) : ℂ) = z * ((t : ℂ) - (s : ℂ)) by push_cast; ring]
        field_simp [hz]
    have h2 : HasDerivAt (fun u : ℝ ↦ chfKernel z (t - u))
        (-Complex.cosh (z * (t - s))) s := by
      have hc := (hasDerivAt_chfKernel z (t - s)).scomp s hsub
      simpa [Function.comp_def] using hc
    refine ((h1.mul (hW s hs)).add (h2.mul (hW' s hs))).congr_deriv ?_; ring
  have hconst : Φ t = Φ 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hΦ_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hΦ_deriv s hs).deriv) ht ⟨neg_lt_zero.mpr hR, hR⟩
  simpa [Φ, chfKernel, h0, h0'] using hconst

/-- Symmetric average of `simplexSeriesAux mu (±r) t` equals
`telegraphChfFactor mu (√(mu^2 - r^2)) t`. -/
theorem half_simplexSeriesAux_add_neg (mu r t : ℝ) :
    (1 / 2 : ℂ) * (simplexSeriesAux mu r t + simplexSeriesAux mu (-r) t) =
      telegraphChfFactor (mu : ℂ) (Complex.sqrt ((mu : ℂ) ^ 2 - (r : ℂ) ^ 2)) t := by
  let R : ℝ := |t| + 1
  have hR : 0 < R := by positivity
  have ht_mem : t ∈ Ioo (-R) R := abs_lt.mp (by dsimp only [R]; linarith [abs_nonneg t])
  let z : ℂ := Complex.sqrt ((mu : ℂ) ^ 2 - (r : ℂ) ^ 2)
  have hz2 : z ^ 2 = (mu : ℂ) ^ 2 - (r : ℂ) ^ 2 := Complex.sq_sqrt _
  let U : ℝ → ℂ := fun s ↦ (1 / 2 : ℂ) * (simplexSeriesAux mu r s + simplexSeriesAux mu (-r) s)
  let U' : ℝ → ℂ := fun s ↦
    (1 / 2 : ℂ) * ((simplexDerivSeries mu r s + (mu : ℂ) * simplexSeriesAux mu r s) +
      (simplexDerivSeries mu (-r) s + (mu : ℂ) * simplexSeriesAux mu (-r) s))
  let H : ℝ → ℂ := telegraphChfFactor (mu : ℂ) z
  let H' : ℝ → ℂ := fun s ↦ z * Complex.sinh (z * s) + (mu : ℂ) * Complex.cosh (z * s)
  obtain ⟨hS1, hD1⟩ := hasDerivAt_simplexSeriesAux_and_deriv mu r hR
  obtain ⟨hS2, hD2⟩ := hasDerivAt_simplexSeriesAux_and_deriv mu (-r) hR
  have hU_deriv : ∀ s ∈ Ioo (-R) R, HasDerivAt U (U' s) s := fun s hs ↦
    ((hS1 s hs).add (hS2 s hs)).const_mul (1 / 2 : ℂ)
  have hU'_deriv : ∀ s ∈ Ioo (-R) R, HasDerivAt U' (z ^ 2 * U s) s := by
    intro s hs
    refine (((hD1 s hs).add ((hS1 s hs).const_mul (mu : ℂ)) |>.add
      ((hD2 s hs).add ((hS2 s hs).const_mul (mu : ℂ)))).const_mul (1 / 2 : ℂ)).congr_deriv ?_
    dsimp only [U]; rw [hz2]; push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (1 / 2 : ℂ) *
          ((((Complex.I * (r : ℂ)) ^ 2 * simplexSeriesAux mu r s -
              (mu : ℂ) * simplexDerivSeries mu r s) +
            (mu : ℂ) * (simplexDerivSeries mu r s + (mu : ℂ) * simplexSeriesAux mu r s)) +
          (((Complex.I * -(r : ℂ)) ^ 2 * simplexSeriesAux mu (-r) s -
              (mu : ℂ) * simplexDerivSeries mu (-r) s) +
            (mu : ℂ) * (simplexDerivSeries mu (-r) s + (mu : ℂ) * simplexSeriesAux mu (-r) s)))
        = ((mu : ℂ) ^ 2 + Complex.I ^ 2 * (r : ℂ) ^ 2) *
            ((1 / 2 : ℂ) * (simplexSeriesAux mu r s + simplexSeriesAux mu (-r) s)) := by ring
      _ = ((mu : ℂ) ^ 2 - (r : ℂ) ^ 2) *
            ((1 / 2 : ℂ) * (simplexSeriesAux mu r s + simplexSeriesAux mu (-r) s)) := by
          rw [hI2]; ring
  have hH_deriv : ∀ s : ℝ, HasDerivAt H (H' s) s := by
    intro s
    have hin : HasDerivAt (fun u : ℝ ↦ z * (u : ℂ)) z s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul z
    by_cases hz : z = 0
    · have hH0 : H = fun u : ℝ ↦ Complex.cosh (z * u) + (mu : ℂ) * (u : ℂ) :=
        funext fun u ↦ by simp [H, telegraphChfFactor_def, hz]
      rw [hH0]; refine (((Complex.hasDerivAt_cosh (z * s)).comp s hin).add
        (((hasDerivAt_id s).ofReal_comp).const_mul (mu : ℂ))).congr_deriv ?_
      dsimp only [H']; rw [hz]; simp
    · have hHnz : H = fun u : ℝ ↦
          (1 / 2 : ℂ) * ((1 + (mu : ℂ) / z) * Complex.exp (z * u) +
            (1 - (mu : ℂ) / z) * Complex.exp (-z * u)) :=
        funext fun u ↦ telegraphChfFactor_eq_div hz u
      have hin_neg : HasDerivAt (fun u : ℝ ↦ -z * (u : ℂ)) (-z) s := by
        simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (-z)
      rw [hHnz]; refine ((((Complex.hasDerivAt_exp (z * s)).comp s hin).const_mul
          (1 + (mu : ℂ) / z) |>.add (((Complex.hasDerivAt_exp (-z * s)).comp s hin_neg).const_mul
          (1 - (mu : ℂ) / z))).const_mul (1 / 2 : ℂ)).congr_deriv ?_
      dsimp only [H']; simp only [Complex.sinh, Complex.cosh]; field_simp [hz]; ring
  have hH'_deriv : ∀ s : ℝ, HasDerivAt H' (z ^ 2 * H s) s := by
    intro s
    have hin : HasDerivAt (fun u : ℝ ↦ z * (u : ℂ)) z s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul z
    refine ((((Complex.hasDerivAt_sinh (z * s)).comp s hin).const_mul z).add
      (((Complex.hasDerivAt_cosh (z * s)).comp s hin).const_mul (mu : ℂ))).congr_deriv ?_
    by_cases hz : z = 0
    · dsimp only [H]; simp [telegraphChfFactor_def, hz]
    · dsimp only [H]; rw [telegraphChfFactor_eq_div hz]; simp only [Complex.sinh, Complex.cosh]
      field_simp [hz]; ring
  exact sub_eq_zero.mp (uniqueness_second_order hR
    (fun s hs ↦ (hU_deriv s hs).sub (hH_deriv s))
    (fun s hs ↦ ((hU'_deriv s hs).sub (hH'_deriv s)).congr_deriv
      (by dsimp only [Pi.sub_apply]; ring))
    (by simp [U, H, simplexSeriesAux_zero, telegraphChfFactor_def]; norm_num)
    (by dsimp only [U', H']; rw [simplexSeriesAux_zero, simplexSeriesAux_zero,
          simplexDerivSeries_zero, simplexDerivSeries_zero]
        push_cast; simp only [Complex.sinh_zero, mul_zero, Complex.cosh_zero, mul_one, zero_add]
        ring)
    ht_mem)

/-! ### 2. Measurability, projection, and 1D telegraph characteristic function -/

/-- Finite-prefix projection of `Measure.infinitePi` onto `Fin n`. -/
theorem infinitePi_map_fin {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ₀).map (fun u : ℕ → α ↦ fun k : Fin n ↦ u k.val) =
      Measure.pi fun _ : Fin n ↦ μ₀ := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun u : ℕ → α ↦ fun k : Fin n ↦ u k.val) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let r : ℕ → Set α := fun i ↦ if h : i < n then s ⟨i, h⟩ else Set.univ
  have hpre : (fun u : ℕ → α ↦ fun k : Fin n ↦ u k.val) ⁻¹' (Set.univ.pi s) =
      ((Finset.range n : Finset ℕ) : Set ℕ).pi r := by
    ext u; simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, r, Finset.mem_coe,
      Finset.mem_range]
    exact ⟨fun h i hi ↦ by simp only [hi, ↓reduceDIte]; exact h ⟨i, hi⟩,
      fun h k ↦ by have hk := h k.1 k.2; simp only [k.2, ↓reduceDIte] at hk; exact hk⟩
  rw [hpre, Measure.infinitePi_pi (fun _ : ℕ ↦ μ₀) (s := Finset.range n) (t := r)
    (fun i _ ↦ by
      dsimp only [r]
      split_ifs with h
      · exact hs ⟨i, h⟩
      · exact MeasurableSet.univ)]
  exact (Finset.prod_bij (fun k _ ↦ k.val) (fun k _ ↦ Finset.mem_range.mpr k.2)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
    fun k _ ↦ by dsimp only [r]; simp [k.2]).symm

/-- Measurability of `x ↦ ∫ s in 0..t, (-1)^(I.filter (p x · s)).card`. -/
theorem measurable_intervalIntegral_card {α ι : Type*} [MeasurableSpace α]
    (I : Finset ι) (p : α → ι → ℝ → Prop)
    (hp : ∀ i : ι, MeasurableSet {q : α × ℝ | p q.1 i q.2})
    [∀ x s, DecidablePred (fun i ↦ p x i s)] (t : ℝ) :
    Measurable fun x : α ↦
      ∫ s in (0 : ℝ)..t, (-1 : ℝ) ^ (I.filter fun i ↦ p x i s).card := by
  classical
  have hpair : Measurable fun q : α × ℝ ↦
      (-1 : ℝ) ^ (∑ i ∈ I, if p q.1 i q.2 then (1 : ℕ) else 0) :=
    (Measurable.of_discrete (f := fun m : ℕ ↦ (-1 : ℝ) ^ m)).comp
      (Finset.measurable_sum _ fun i _ ↦ Measurable.ite (hp i) measurable_const measurable_const)
  have heq : (fun x : α ↦ ∫ s in (0 : ℝ)..t, (-1 : ℝ) ^ (I.filter fun i ↦ p x i s).card) =
      fun x : α ↦
        (∫ s in Ioc 0 t, (-1 : ℝ) ^ (∑ i ∈ I, if p x i s then (1 : ℕ) else 0)) -
        (∫ s in Ioc t 0, (-1 : ℝ) ^ (∑ i ∈ I, if p x i s then (1 : ℕ) else 0)) := by
    ext x; simp only [intervalIntegral, Finset.card_filter]
  rw [heq]
  have h1 : Measurable fun x : α ↦
      ∫ s in Ioc 0 t, (-1 : ℝ) ^ (∑ i ∈ I, if p x i s then (1 : ℕ) else 0) :=
    (hpair.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 t))).measurable
  have h2 : Measurable fun x : α ↦
      ∫ s in Ioc t 0, (-1 : ℝ) ^ (∑ i ∈ I, if p x i s then (1 : ℕ) else 0) :=
    (hpair.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc t 0))).measurable
  exact h1.sub h2

/-- Reindexing a filter on `Finset.range n` to `Fin n`. -/
theorem card_range_filter_eq_fin_filter (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range n).filter p).card =
      (Finset.univ.filter fun i : Fin n ↦ p i.val).card :=
  (Finset.card_bij (fun i _ ↦ i.val)
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr i.2, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp (Finset.mem_filter.mp hm).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩, rfl⟩)).symm

/-- Bochner integrability of `x ↦ exp(i f(x))` on any finite measure space. -/
theorem integrable_cexp_ofReal_mul_I {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) :
    Integrable (fun x ↦ Complex.exp ((f x : ℂ) * Complex.I)) μ :=
  Integrable.of_bound
    (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_ofReal.comp hf).mul measurable_const)).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun x ↦ (Complex.norm_exp_ofReal_mul_I (f x)).le)

/-- Measurability of `telegraph1DPath v t`. -/
theorem measurable_telegraph1DPath (v t : ℝ) : Measurable (telegraph1DPath v t) := by
  have huncurry : Measurable fun p : (Bool × ℕ) × (ℕ → ℝ) ↦
      telegraph1DPath v t (p.1.1, p.1.2, p.2) := by
    refine measurable_from_prod_countable_right fun ⟨b, n⟩ ↦ ?_
    have heq : (fun u : ℕ → ℝ ↦ telegraph1DPath v t (b, n, u)) = fun u ↦ (v * signVal b) *
        ∫ s in (0 : ℝ)..t, (-1 : ℝ) ^ ((Finset.range n).filter fun k ↦ u k ≤ s).card := by
      ext u; simp only [telegraph1DPath_def, intervalIntegral.integral_const_mul]; ring
    rw [heq]; refine measurable_const.mul ?_
    convert measurable_intervalIntegral_card (Finset.range n) (fun (u : ℕ → ℝ) k s ↦ u k ≤ s)
      (fun k ↦ measurableSet_le ((measurable_pi_apply k).comp measurable_fst) measurable_snd) t
  exact huncurry.comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))

/-- **Theorem 1 (`charFun` of the Poisson–Uniform 1D telegraph path)**: for `0 ≤ mu`, `0 < t`,
and `v θ : ℝ`, the characteristic function of `(poissonUniformLaw mu t).map (telegraph1DPath v t)`
equals `exp(-mu t) * telegraphChfFactor mu (√(mu^2 - (θ v)^2)) t`. -/
theorem charFun_map_telegraph1DPath {mu : ℝ} (v : ℝ) {t : ℝ} (hmu : 0 ≤ mu) (ht : 0 < t)
    (θ : ℝ) :
    charFun ((poissonUniformLaw mu t).map (telegraph1DPath v t)) θ =
      Complex.exp (-(mu : ℂ) * t) *
        telegraphChfFactor (mu : ℂ) (Complex.sqrt ((mu : ℂ) ^ 2 - ((θ : ℂ) * v) ^ 2)) t := by
  have _ : IsProbabilityMeasure (poissonUniformLaw mu t) :=
    isProbabilityMeasure_poissonUniformLaw mu ht
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 t) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure ht
  have _ : IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • (Measure.count : Measure Bool)) := by
    refine ⟨?_⟩
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool,
      smul_eq_mul, Nat.cast_ofNat, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  rw [MeasureTheory.charFun_apply_real,
    integral_map (measurable_telegraph1DPath v t).aemeasurable
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((θ : ℂ) * x * Complex.I)).aestronglyMeasurable]
  let g : Bool × ℕ × (ℕ → ℝ) → ℂ := fun x ↦
    Complex.exp ((θ : ℂ) * telegraph1DPath v t x * Complex.I)
  have hg_eq : g = fun x ↦ Complex.exp (((telegraph1DPath v t x * θ : ℝ) : ℂ) * Complex.I) := by
    ext x; simp only [g]; congr 1; push_cast; ring
  have hg_int : Integrable g (poissonUniformLaw mu t) := by
    rw [hg_eq]
    exact integrable_cexp_ofReal_mul_I ((measurable_telegraph1DPath v t).mul measurable_const)
  change ∫ x, g x ∂(poissonUniformLaw mu t) = _
  rw [poissonUniformLaw_def, MeasureTheory.integral_prod (fun x ↦ g x) hg_int]
  have hinner_b : ∀ b : Bool,
      (∫ p : ℕ × (ℕ → ℝ), g (b, p) ∂((poissonMeasure (mu * t).toNNReal).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 t))) =
      Complex.exp (-(mu : ℂ) * t) * simplexSeriesAux mu (θ * v * signVal b) t := by
    intro b
    have hg_b : Integrable (fun p : ℕ × (ℕ → ℝ) ↦ g (b, p))
        ((poissonMeasure (mu * t).toNNReal).prod
          (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 t)) := by
      have hg_beq : (fun p : ℕ × (ℕ → ℝ) ↦ g (b, p)) =
          fun p ↦ Complex.exp (((telegraph1DPath v t (b, p) * θ : ℝ) : ℂ) * Complex.I) := by
        ext p; simp only [g]; congr 1; push_cast; ring
      rw [hg_beq]
      exact integrable_cexp_ofReal_mul_I
        (((measurable_telegraph1DPath v t).comp (measurable_const.prodMk measurable_id)).mul
          measurable_const)
    rw [MeasureTheory.integral_prod (fun p ↦ g (b, p)) hg_b]
    have hinner_n : ∀ n : ℕ,
        (∫ u : ℕ → ℝ, g (b, n, u)
          ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 t)) =
        ((n.factorial : ℂ) / (t : ℂ) ^ n) * simplexIter (Complex.I * (θ * v * signVal b)) n t := by
      intro n
      let res : (ℕ → ℝ) → (Fin n → ℝ) := fun u k ↦ u k.val
      have hres_meas : Measurable res := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.val
      let hfin : (Fin n → ℝ) → ℂ := fun w ↦ Complex.exp ((Complex.I * (θ * v * signVal b)) *
        ∫ s in (0 : ℝ)..t, (-1 : ℝ) ^ (Finset.univ.filter fun k : Fin n ↦ w k ≤ s).card)
      have hcomp : (fun u : ℕ → ℝ ↦ g (b, n, u)) = fun u ↦ hfin (res u) := by
        ext u; dsimp only [g, hfin, res]
        simp only [telegraph1DPath_def, intervalIntegral.integral_const_mul]
        have hint : (∫ s in (0 : ℝ)..t,
            (-1 : ℝ) ^ ((Finset.range n).filter fun k ↦ u k ≤ s).card) =
            ∫ s in (0 : ℝ)..t, (-1 : ℝ) ^ (Finset.univ.filter fun k : Fin n ↦ u k.val ≤ s).card :=
          intervalIntegral.integral_congr fun s _ ↦ by
            rw [card_range_filter_eq_fin_filter n (fun k ↦ u k ≤ s)]
        rw [hint]; congr 1; push_cast; ring
      have hfin_meas : Measurable hfin := by
        refine Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.measurable_ofReal.comp ?_))
        convert measurable_intervalIntegral_card Finset.univ (fun (w : Fin n → ℝ) k s ↦ w k ≤ s)
          (fun k ↦ measurableSet_le ((measurable_pi_apply k).comp measurable_fst) measurable_snd) t
      rw [hcomp, ← integral_map hres_meas.aemeasurable hfin_meas.aestronglyMeasurable]
      have hpi_fin := infinitePi_map_fin (TauCeti.Probability.uniformMeasure 0 t) n
      change (∫ w : Fin n → ℝ, hfin w ∂((Measure.infinitePi _).map res)) = _
      rw [show (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 t).map res =
          Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 t from hpi_fin]
      exact integral_cexp_finPathIntegral_pi_uniform (Complex.I * (θ * v * signVal b)) n ht
    simp_rw [hinner_n]
    rw [integral_poissonMeasure, Real.coe_toNNReal (mu * t) (mul_nonneg hmu ht.le)]
    have hterm : ∀ n : ℕ,
        (Real.exp (-(mu * t)) * (mu * t) ^ n / (n.factorial : ℝ)) •
          (((n.factorial : ℂ) / (t : ℂ) ^ n) * simplexIter (Complex.I * (θ * v * signVal b)) n t) =
        Complex.exp (-(mu : ℂ) * t) *
          ((mu : ℂ) ^ n * simplexIter (Complex.I * ((θ * v * signVal b : ℝ) : ℂ)) n t) := by
      intro n; rw [Complex.real_smul]; push_cast
      have hfac : ((n.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      rw [show -((mu : ℂ) * (t : ℂ)) = -(mu : ℂ) * (t : ℂ) by ring]
      field_simp [hfac, htC]; ring
    simp_rw [hterm]; rw [tsum_mul_left, simplexSeriesAux]
  simp_rw [hinner_b]
  rw [integral_smul_measure, integral_fintype (Integrable.of_finite)]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, Fintype.sum_bool,
    Complex.real_smul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    signVal_true, signVal_false, mul_one, mul_neg]
  push_cast
  rw [show (1 / 2 : ℂ) * (Complex.exp (-(mu : ℂ) * t) * simplexSeriesAux mu (θ * v) t +
      Complex.exp (-(mu : ℂ) * t) * simplexSeriesAux mu (-(θ * v)) t) =
    Complex.exp (-(mu : ℂ) * t) *
      ((1 / 2 : ℂ) * (simplexSeriesAux mu (θ * v) t + simplexSeriesAux mu (-(θ * v)) t)) by ring,
    half_simplexSeriesAux_add_neg, show ((θ * v : ℝ) : ℂ) = (θ : ℂ) * v by push_cast; rfl]

/-- **Theorem 2 (`map_telegraph1DPath_eq_telegraphLaw`)**: for `0 ≤ mu`, `0 < v`, and `0 < t`,
the pushforward of `poissonUniformLaw mu t` under `telegraph1DPath v t` equals Kac's exact 1D
telegraph law `telegraphLaw mu v t`. -/
theorem map_telegraph1DPath_eq_telegraphLaw {mu v t : ℝ} (hmu : 0 ≤ mu) (hv : 0 < v)
    (ht : 0 < t) :
    (poissonUniformLaw mu t).map (telegraph1DPath v t) = telegraphLaw mu v t := by
  have _ : IsProbabilityMeasure (poissonUniformLaw mu t) :=
    isProbabilityMeasure_poissonUniformLaw mu ht
  have _ : IsProbabilityMeasure ((poissonUniformLaw mu t).map (telegraph1DPath v t)) :=
    ⟨by rw [Measure.map_apply (measurable_telegraph1DPath v t) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (telegraphLaw mu v t) := isProbabilityMeasure_telegraphLaw hmu hv ht
  refine Measure.ext_of_charFun (funext fun θ ↦ ?_)
  rw [charFun_map_telegraph1DPath v hmu ht θ, charFun_telegraphLaw hmu hv ht θ]

end Papers.arxiv_2408_01825

end
