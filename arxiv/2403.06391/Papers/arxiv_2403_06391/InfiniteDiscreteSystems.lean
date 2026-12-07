module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Towards verifications of
   Krylov complexity", arXiv:2403.06391 (v2), https://arxiv.org/abs/2403.06391v2, DOI:
   https://doi.org/10.1093/ptep/ptae073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06391.WightmanMoments
public import PaperLib.Analysis.OrthogonalPolynomials.Charlier
public import PaperLib.Analysis.OrthogonalPolynomials.CharlierPoisson

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Infinite Discrete Systems: Meixner and Charlier

Formalizes Section 6.1 of Ryu Sasaki, *Towards verifications of Krylov
complexity* (`arXiv:2403.06391v2`), under standard Lean axioms:

1. **Charlier system (`\eqref{Cmu}`)**: birth-death rates `B(x) = a`, `D(x) = x`, three-term
   recurrence and difference equation, orthonormal eigenbasis `charlierHilbertBasis ha` on
   `lp (fun _ : ℕ ↦ ℂ) 2` (completeness via entire power-series vanishing at `z = 1`), exact
   tridiagonal matrix elements of `\eta(x) = x`, diagonal Hamiltonian action on `\psi_n`, exact
   Wightman Krylov moments `\eqref{Cmu}`, closed-form Boltzmann evaluation, strict
   `0 < \mu_2 < 1`, and Lanczos stopping at `\mathcal{O}_2`.
2. **Meixner system (`\eqref{Mmu}`)**: birth-death rates `B(x) = c / (1 - c) * (x + b)`,
   `D(x) = x / (1 - c)` (`0 < c < 1`, `0 < b`), self-duality, three-term recurrence, difference
   equation, discrete orthogonality against the negative-binomial weight, orthonormal eigenbasis
   `meixnerHilbertBasis` on `lp (fun _ : ℕ ↦ ℂ) 2` (completeness via analytic power series on
   `ball 0 (1 / √c)`), tridiagonal matrix elements of `\eta(x) = x`, diagonal Hamiltonian action,
   exact Wightman Krylov moments `\eqref{Mmu}`, closed-form Boltzmann evaluation, strict
   `0 < \mu_2 < 1`, and Lanczos stopping at `\mathcal{O}_2`.

## Source correspondence

- `main.tex` `\label{sec:MeiChar}`: equations `\eqref{Mmu}` and `\eqref{Cmu}`
  (`arXiv:2403.06391v2`).

## Formalization Notes

None.
-/

noncomputable section

open Complex Finset Matrix Polynomial Filter Topology
open scoped ComplexConjugate InnerProductSpace ENNReal lp Nat NNReal

namespace Papers.arxiv_2403_06391

public section

section SharedInfiniteDiscrete

/-- Formal birth-death Hamiltonian difference action on `ℕ → ℂ`:
`(H f)(x) = (B x + D x) f(x) - √(B x D(x + 1)) f(x + 1) - √(B(x - 1) D x) f(x - 1)`. -/
def bdHamAction (B D : ℕ → ℝ) (f : ℕ → ℂ) (x : ℕ) : ℂ :=
  ((B x + D x : ℝ) : ℂ) * f x -
    ((Real.sqrt (B x * D (x + 1)) : ℝ) : ℂ) * f (x + 1) -
    if 1 ≤ x then ((Real.sqrt (B (x - 1) * D x) : ℝ) : ℂ) * f (x - 1) else 0
lemma bdHamAction_def (B D : ℕ → ℝ) (f : ℕ → ℂ) (x : ℕ) :
    bdHamAction B D f x = ((B x + D x : ℝ) : ℂ) * f x -
      ((Real.sqrt (B x * D (x + 1)) : ℝ) : ℂ) * f (x + 1) -
      if 1 ≤ x then ((Real.sqrt (B (x - 1) * D x) : ℝ) : ℂ) * f (x - 1) else 0 := by rfl

private lemma bdHamAction_eigenvec_of_diffEq {B D w : ℕ → ℝ} (d E : ℕ → ℝ) (P : ℕ → ℕ → ℝ)
    (hB_nn : ∀ x, 0 ≤ B x) (hD_nn : ∀ x, 0 ≤ D x) (hD0 : D 0 = 0)
    (hw_step : ∀ x, D (x + 1) * w (x + 1) = B x * w x)
    (hdiff : ∀ n x, B x * (P n x - P n (x + 1)) + D x * (P n x - P n (x - 1)) = E n * P n x)
    (n x : ℕ) :
    bdHamAction B D (fun y ↦ ((Real.sqrt (w y) * P n y * d n : ℝ) : ℂ)) x =
      (E n : ℂ) * ((Real.sqrt (w x) * P n x * d n : ℝ) : ℂ) := by
  have h1 : Real.sqrt (B x * D (x + 1)) * Real.sqrt (w (x + 1)) = B x * Real.sqrt (w x) := by
    rw [← Real.sqrt_mul (mul_nonneg (hB_nn x) (hD_nn (x + 1))), mul_assoc, hw_step x,
      ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg (B x)), Real.sqrt_sq (hB_nn x)]
  rw [bdHamAction_def]
  have hdiff_c : ((B x + D x : ℝ) : ℂ) * ((Real.sqrt (w x) * P n x * d n : ℝ) : ℂ) -
      ((Real.sqrt (B x * D (x + 1)) : ℝ) : ℂ) *
        ((Real.sqrt (w (x + 1)) * P n (x + 1) * d n : ℝ) : ℂ) -
      (if 1 ≤ x then ((Real.sqrt (B (x - 1) * D x) : ℝ) : ℂ) *
        ((Real.sqrt (w (x - 1)) * P n (x - 1) * d n : ℝ) : ℂ) else 0) =
      ((Real.sqrt (w x) * d n *
        (B x * (P n x - P n (x + 1)) + D x * (P n x - P n (x - 1))) : ℝ) : ℂ) := by
    by_cases hx : 1 ≤ x
    · simp only [hx, ↓reduceIte]
      have hx1 : (x - 1) + 1 = x := by omega
      have hstep' : D x * w x = B (x - 1) * w (x - 1) := by simpa [hx1] using hw_step (x - 1)
      have h2 : Real.sqrt (B (x - 1) * D x) * Real.sqrt (w (x - 1)) = D x * Real.sqrt (w x) := by
        rw [← Real.sqrt_mul (mul_nonneg (hB_nn (x - 1)) (hD_nn x)), mul_right_comm, ← hstep',
          mul_right_comm, ← sq, Real.sqrt_mul (sq_nonneg (D x)), Real.sqrt_sq (hD_nn x)]
      norm_cast; linear_combination -(P n (x + 1) * d n) * h1 - (P n (x - 1) * d n) * h2
    · have hx0 : x = 0 := by omega
      subst hx0
      simp only [show ¬(1 ≤ (0 : ℕ)) by omega, ↓reduceIte, sub_zero, hD0, zero_mul, add_zero]
      norm_cast; linear_combination -(P n 1 * d n) * h1
  rw [hdiff_c, hdiff n x]; push_cast; ring

private lemma mul_sqrt_div_self {x y : ℝ} (hx : 0 < x) :
    x * Real.sqrt (y / x) = Real.sqrt (x * y) := by
  rw [show x * Real.sqrt (y / x) = Real.sqrt (x ^ 2) * Real.sqrt (y / x) by
      rw [Real.sqrt_sq hx.le], ← Real.sqrt_mul (sq_nonneg x)]
  congr 1; field_simp [hx.ne']

private lemma orthonormal_of_hasSum_weight {v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2} {w d : ℕ → ℝ}
    {P : ℕ → ℝ → ℝ} (hw_pos : ∀ x, 0 < w x) (hd_pos : ∀ n, 0 < d n)
    (hv_apply : ∀ n x, v n x = ((Real.sqrt (w x) * P n (x : ℝ) * d n : ℝ) : ℂ))
    (hhas : ∀ m n : ℕ, HasSum (fun x : ℕ ↦ w x * P m (x : ℝ) * P n (x : ℝ))
      (if m = n then (d n ^ 2)⁻¹ else 0)) : Orthonormal ℂ v := by
  refine orthonormal_iff_ite.mpr fun m n ↦ ?_
  have hreal := (hhas m n).mul_right (d m * d n)
  have hval : (if m = n then (d n ^ 2)⁻¹ else 0) * (d m * d n) =
      if m = n then (1 : ℝ) else 0 := by
    by_cases hmn : m = n
    · subst hmn; simp [← sq, inv_mul_cancel₀ (pow_ne_zero 2 (hd_pos m).ne')]
    · simp [hmn]
  rw [hval] at hreal
  refine (lp.hasSum_inner (𝕜 := ℂ) (v m) (v n)).unique
    ((Complex.ofRealCLM.hasSum hreal).congr_fun (fun x ↦ ?_) |>.trans_eq ?_)
  · rw [RCLike.inner_apply, hv_apply m x, hv_apply n x, Complex.conj_ofReal,
      Complex.ofRealCLM_apply, ← Complex.ofReal_mul]
    congr 1
    rw [show Real.sqrt (w x) * P n (x : ℝ) * d n * (Real.sqrt (w x) * P m (x : ℝ) * d m) =
        Real.sqrt (w x) * Real.sqrt (w x) * (P m (x : ℝ) * P n (x : ℝ) * (d m * d n)) by ring,
      Real.mul_self_sqrt (hw_pos x).le]
    ring
  · by_cases hmn : m = n <;> simp [hmn]

private lemma lp_orthogonal_eq_zero_of_analytic_weight {w d : ℕ → ℝ} {P : ℕ → ℝ[X]}
    {r₀ : ℝ≥0} (hr₀ : 1 < r₀) (hw_pos : ∀ x, 0 < w x) (hd_ne : ∀ n, d n ≠ 0)
    (hP_deg : ∀ n, (P n).natDegree = n ∧ (P n).leadingCoeff ≠ 0)
    (hw_sum : Summable fun x : ℕ ↦ w x * (r₀ : ℝ) ^ (2 * x))
    {f : lp (fun _ : ℕ ↦ ℂ) 2}
    (hf : ∀ n : ℕ, HasSum (fun x : ℕ ↦ starRingEnd ℂ (f x) *
        Complex.ofReal (Real.sqrt (w x) * (P n).eval (x : ℝ) * d n)) 0) : f = 0 := by
  let u : ℕ → ℂ := fun x ↦ starRingEnd ℂ (f x) * Complex.ofReal (Real.sqrt (w x))
  have hf_sum : Summable fun x : ℕ ↦ ‖f x‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_gen_iff (by norm_num)).1 f.2
  have hu_r0 : Summable fun x : ℕ ↦ ‖u x‖ * (r₀ : ℝ) ^ x := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r₀.2 _))
      (fun x ↦ ?_) ((hf_sum.add hw_sum).div_const 2)
    have hux : ‖u x‖ * (r₀ : ℝ) ^ x = ‖f x‖ * (Real.sqrt (w x) * (r₀ : ℝ) ^ x) := by
      simp only [u, norm_mul, ← Complex.star_def, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr (hw_pos x))]; ring
    have hsq : (Real.sqrt (w x) * (r₀ : ℝ) ^ x) ^ 2 = w x * (r₀ : ℝ) ^ (2 * x) := by
      rw [mul_pow, Real.sq_sqrt (hw_pos x).le, ← pow_mul, mul_comm x 2]
    rw [hux]; nlinarith [sq_nonneg (‖f x‖ - Real.sqrt (w x) * (r₀ : ℝ) ^ x), hsq]
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ u
  let G : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum u
  have hr₀_pos : (0 : ℝ≥0∞) < (r₀ : ℝ≥0∞) := by exact_mod_cast (zero_lt_one.trans hr₀)
  have hr₀_le : (r₀ : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable (hu_r0.congr fun x ↦ by
    dsimp only [p]; rw [FormalMultilinearSeries.ofScalars_norm])
  have hp_ball : HasFPowerSeriesOnBall G p 0 (r₀ : ℝ≥0∞) :=
    (p.hasFPowerSeriesOnBall (hr₀_pos.trans_le hr₀_le)).mono hr₀_pos hr₀_le
  have h1_lt : ‖(1 : ℂ)‖ₑ < (r₀ : ℝ≥0∞) := by
    simpa only [eNorm_one] using show (1 : ℝ≥0∞) < (r₀ : ℝ≥0∞) from by exact_mod_cast hr₀
  have hu_pow_sum : ∀ m : ℕ, Summable fun x : ℕ ↦ u x * (x : ℂ) ^ m := fun m ↦ by
    have hr_gt : (1 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀
    refine Summable.of_norm_bounded_eventually hu_r0 ?_; rw [Nat.cofinite_eq_atTop]
    filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt m hr_gt).eventually_lt
      tendsto_const_nhds one_pos] with x hx
    simpa [norm_mul, norm_pow, Complex.norm_natCast] using mul_le_mul_of_nonneg_left
      ((div_le_one (pow_pos (zero_lt_one.trans hr_gt) x)).mp hx.le) (norm_nonneg (u x))
  have hP_tsum : ∀ n : ℕ, ∑' x : ℕ, u x * Complex.ofReal ((P n).eval (x : ℝ)) = 0 := fun n ↦ by
    have hmul : (∑' x : ℕ, u x * Complex.ofReal ((P n).eval (x : ℝ))) * Complex.ofReal (d n) =
        0 := by
      rw [← tsum_mul_right]
      exact (tsum_congr fun x ↦ by simp only [u, Complex.ofReal_mul]; ring).trans (hf n).tsum_eq
    exact (mul_eq_zero.mp hmul).resolve_right (Complex.ofReal_ne_zero.mpr (hd_ne n))
  have hpow_tsum : ∀ k : ℕ, ∑' x : ℕ, u x * (x : ℂ) ^ k = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hsum_j : ∀ x : ℕ, u x * Complex.ofReal ((P k).eval (x : ℝ)) =
          ∑ j ∈ range (k + 1), Complex.ofReal ((P k).coeff j) * (u x * (x : ℂ) ^ j) := fun x ↦ by
        rw [Polynomial.eval_eq_sum_range, (hP_deg k).1]
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_natCast, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hPk_tsum : ∑' x : ℕ, u x * Complex.ofReal ((P k).eval (x : ℝ)) =
          ∑ j ∈ range (k + 1), Complex.ofReal ((P k).coeff j) *
            (∑' x : ℕ, u x * (x : ℂ) ^ j) := by
        simp_rw [hsum_j]; rw [Summable.tsum_finsetSum fun j _ ↦ (hu_pow_sum j).mul_left _]
        exact Finset.sum_congr rfl fun j _ ↦ tsum_mul_left
      rw [hP_tsum k, Finset.sum_range_succ] at hPk_tsum
      have hlow : ∑ j ∈ range k, Complex.ofReal ((P k).coeff j) *
          (∑' x : ℕ, u x * (x : ℂ) ^ j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj), mul_zero]
      have hlead : (P k).coeff k = (P k).leadingCoeff := by rw [leadingCoeff, (hP_deg k).1]
      rw [hlow, zero_add, hlead] at hPk_tsum
      exact (mul_eq_zero.mp hPk_tsum.symm).resolve_left (Complex.ofReal_ne_zero.mpr (hP_deg k).2)
  have hderiv : ∀ n : ℕ, iteratedDeriv n G 1 = 0 := fun n ↦ by
    rw [hp_ball.iteratedDeriv_eq_tsum_descFactorial_mul_pow h1_lt n]
    have hdesc : ∀ x : ℕ, (x.descFactorial n : ℂ) * u x * (1 : ℂ) ^ (x - n) =
        ∑ j ∈ range ((descPochhammer ℂ n).natDegree + 1),
          ((descPochhammer ℂ n).coeff j : ℂ) * (u x * (x : ℂ) ^ j) := fun x ↦ by
      rw [one_pow, mul_one, ← descPochhammer_eval_eq_descFactorial, Polynomial.eval_eq_sum_range,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hdesc]; rw [Summable.tsum_finsetSum fun j _ ↦ (hu_pow_sum j).mul_left _]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [tsum_mul_left, hpow_tsum j, mul_zero]
  have hG_an1 : AnalyticAt ℂ G 1 :=
    hp_ball.analyticOnNhd 1 (Metric.mem_eball.mpr (by simpa only [edist_zero_right] using h1_lt))
  have hev1 : G =ᶠ[𝓝 1] 0 := analyticOrderAt_eq_top.mp <| ENat.eq_top_iff_forall_ge.mpr fun n ↦
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hG_an1).mpr fun i _ ↦ hderiv i
  have heq_ball : Set.EqOn G 0 (Metric.eball (0 : ℂ) (r₀ : ℝ≥0∞)) :=
    hp_ball.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (by rw [Metric.eball_coe]; exact (convex_ball (0 : ℂ) (r₀ : ℝ)).isPreconnected)
      (Metric.mem_eball.mpr (by simpa only [edist_zero_right] using h1_lt)) hev1
  have hp0 : p = 0 := hp_ball.hasFPowerSeriesAt.eq_zero_of_eventually
    (Filter.eventually_of_mem (Metric.eball_mem_nhds 0 hr₀_pos) fun z hz ↦ heq_ball hz)
  ext x; rw [lp.coeFn_zero, Pi.zero_apply]
  have hux : u x = 0 := (FormalMultilinearSeries.ofScalars_eq_zero ℂ x).mp
    ((congr_fun hp0 x).trans (FormalMultilinearSeries.zero_apply x))
  exact (starRingEnd ℂ).injective <| by
    rw [map_zero]; exact (mul_eq_zero.mp hux).resolve_right
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hw_pos x)).ne')

private lemma orthogonal_eq_bot_of_analytic_weight {v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2}
    {w d : ℕ → ℝ} {P : ℕ → ℝ[X]} {r₀ : ℝ≥0} (hr₀ : 1 < r₀)
    (hw_pos : ∀ x, 0 < w x) (hd_ne : ∀ n, d n ≠ 0)
    (hP_deg : ∀ n, (P n).natDegree = n ∧ (P n).leadingCoeff ≠ 0)
    (hw_sum : Summable fun x : ℕ ↦ w x * (r₀ : ℝ) ^ (2 * x))
    (hv_apply : ∀ n x, v n x = Complex.ofReal (Real.sqrt (w x) * (P n).eval (x : ℝ) * d n)) :
    (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  refine lp_orthogonal_eq_zero_of_analytic_weight hr₀ hw_pos hd_ne hP_deg hw_sum fun n ↦ ?_
  have horth : ⟪v n, f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span (Set.mem_range_self n))
  have hconj : ⟪f, v n⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hsum := lp.hasSum_inner (𝕜 := ℂ) f (v n); rw [hconj] at hsum
  exact hsum.congr_fun fun x ↦ by rw [RCLike.inner_apply, hv_apply n x, mul_comm]

private lemma tridiagVec_lp_apply_of_threeTerm (e : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
    {P : ℕ → ℝ → ℝ} {w d A B_rec C off : ℕ → ℝ}
    (he_apply : ∀ n x, e n x = ((Real.sqrt (w x) * P n (x : ℝ) * d n : ℝ) : ℂ))
    (hd_pos : ∀ n, 0 < d n) (hC0 : C 0 = 0)
    (h3term : ∀ n x, (x : ℝ) * P n (x : ℝ) =
      A n * P (n + 1) (x : ℝ) + B_rec n * P n (x : ℝ) + C n * P (n - 1) (x : ℝ))
    (hoff_A : ∀ n, off n = A n * (d n / d (n + 1)))
    (hoff_C : ∀ n, off n = C (n + 1) * (d (n + 1) / d n)) (n x : ℕ) :
    tridiagVec e B_rec off n x = ((x : ℝ) : ℂ) * e n x := by
  have hact : tridiagVec e B_rec off n x =
      (off n : ℂ) * e (n + 1) x + (B_rec n : ℂ) * e n x +
        if 1 ≤ n then (off (n - 1) : ℂ) * e (n - 1) x else 0 := by
    rw [tridiagVec_def, lp.coeFn_add, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul]
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceIte, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · simp only [hn, ↓reduceIte, add_zero, lp.coeFn_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply]
  rw [hact, he_apply n x, he_apply (n + 1) x]
  have hd1 : d (n + 1) ≠ 0 := (hd_pos (n + 1)).ne'
  have hrec := h3term n x
  have hA_term : A n * (d n / d (n + 1)) * (Real.sqrt (w x) * P (n + 1) (x : ℝ) * d (n + 1)) =
      Real.sqrt (w x) * d n * (A n * P (n + 1) (x : ℝ)) := by field_simp [hd1]
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceIte]; rw [he_apply (n - 1) x]
    have hd_prev : d (n - 1) ≠ 0 := (hd_pos (n - 1)).ne'
    have hoff_prev : off (n - 1) = C n * (d n / d (n - 1)) := by
      simpa [show (n - 1) + 1 = n by omega] using hoff_C (n - 1)
    have hC_term : C n * (d n / d (n - 1)) *
        (Real.sqrt (w x) * P (n - 1) (x : ℝ) * d (n - 1)) =
        Real.sqrt (w x) * d n * (C n * P (n - 1) (x : ℝ)) := by field_simp [hd_prev]
    rw [hoff_A n, hoff_prev]; norm_cast; rw [hA_term, hC_term]
    linear_combination -(Real.sqrt (w x) * d n * hrec)
  · have hn0 : n = 0 := by omega
    subst hn0
    simp only [show ¬(1 ≤ (0 : ℕ)) by omega, ↓reduceIte, add_zero, hC0, zero_mul] at hrec ⊢
    rw [hoff_A 0]; norm_cast; rw [hA_term]; linear_combination -(Real.sqrt (w x) * d 0 * hrec)

private lemma tridiag_eta_matrix_element_of_threeTerm
    (e : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
    {P : ℕ → ℝ → ℝ} {w d A B_rec C off : ℕ → ℝ}
    (he_apply : ∀ n x, e n x = ((Real.sqrt (w x) * P n (x : ℝ) * d n : ℝ) : ℂ))
    (hd_pos : ∀ n, 0 < d n) (hC0 : C 0 = 0)
    (h3term : ∀ n x, (x : ℝ) * P n (x : ℝ) =
      A n * P (n + 1) (x : ℝ) + B_rec n * P n (x : ℝ) + C n * P (n - 1) (x : ℝ))
    (hoff_A : ∀ n, off n = A n * (d n / d (n + 1)))
    (hoff_C : ∀ n, off n = C (n + 1) * (d (n + 1) / d n)) (m n : ℕ) :
    HasSum (fun x : ℕ ↦ starRingEnd ℂ (e m x) * ((x : ℝ) : ℂ) * e n x)
      (coreMat (tridiagCore B_rec off) m n) ∧
    (∑' x : ℕ, starRingEnd ℂ (e m x) * ((x : ℝ) : ℂ) * e n x) =
      if m = n then (B_rec n : ℂ)
      else if m = n + 1 then ((A n * (d n / d (n + 1)) : ℝ) : ℂ)
      else if n = m + 1 then ((C n * (d n / d (n - 1)) : ℝ) : ℂ) else 0 := by
  have hhas : HasSum (fun x : ℕ ↦ starRingEnd ℂ (e m x) * ((x : ℝ) : ℂ) * e n x)
      (coreMat (tridiagCore B_rec off) m n) := by
    rw [← inner_basis_tridiagVec e B_rec off m n]
    refine (lp.hasSum_inner (𝕜 := ℂ) (e m) (tridiagVec e B_rec off n)).congr_fun fun x ↦ ?_
    rw [RCLike.inner_apply, tridiagVec_lp_apply_of_threeTerm e he_apply hd_pos hC0 h3term
      hoff_A hoff_C n x]; ring
  refine ⟨hhas, ?_⟩; rw [hhas.tsum_eq]
  obtain ⟨hd, hsub, hsup, hoff0⟩ :=
    (isTridiagCoreMat_iff (tridiagCore B_rec off) B_rec off).mp (tridiagCore_isTridiagCoreMat _ _)
  by_cases h0 : m = n; · subst h0; simp [hd m]
  by_cases h1 : m = n + 1; · subst h1; simp [hsub n, hoff_A n]
  by_cases h2 : n = m + 1; · subst h2; simp [h1, hsup m, hoff_C m]
  simp [h0, h1, h2, hoff0 m n h0 h1 h2]

private lemma summable_exp_neg_mul_nat_pow {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    Summable fun n : ℕ ↦ Real.exp (-β * (n : ℝ)) * (n : ℝ) ^ k := by
  have hq : Real.exp (-β / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one (Real.exp_pos _).le hq)
    ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt k
    (Real.one_lt_exp_iff.mpr (half_pos hβ))).eventually_lt tendsto_const_nhds one_pos] with n hn
  have hle : (n : ℝ) ^ k ≤ (Real.exp (β / 2)) ^ n :=
    (div_le_one (pow_pos (Real.exp_pos _) n)).mp hn.le
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq <| by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

private lemma hasSum_exp_neg_geom {β : ℝ} (hβ : 0 < β) :
    HasSum (fun n : ℕ ↦ Real.exp (-β * (n : ℝ))) (1 - Real.exp (-β))⁻¹ :=
  (hasSum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr hβ))).congr_fun fun n ↦ by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma hasSum_exp_neg_mul_succ {β : ℝ} (hβ : 0 < β) :
    HasSum (fun n : ℕ ↦ Real.exp (-β * (n : ℝ)) * ((n : ℝ) + 1)) ((1 - Real.exp (-β)) ^ 2)⁻¹ := by
  have hg := hasSum_exp_neg_geom hβ
  have hg_norm : Summable fun n : ℕ ↦ ‖Real.exp (-β * (n : ℝ))‖ :=
    hg.summable.congr fun n ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).symm
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hg_norm hg_norm
  rw [hg.tsum_eq, ← mul_inv, ← sq] at hcauchy; refine hcauchy.congr_fun fun n ↦ ?_
  have hterm : ∀ k ∈ range (n + 1),
      Real.exp (-β * (k : ℝ)) * Real.exp (-β * ((n - k : ℕ) : ℝ)) = Real.exp (-β * (n : ℝ)) :=
    fun k hk ↦ by rw [← Real.exp_add, Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))];
                  congr 1; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_comm]

private lemma hasSum_exp_neg_mul_succ_add_two {β : ℝ} (hβ : 0 < β) :
    HasSum (fun n : ℕ ↦ Real.exp (-β * (n : ℝ)) * (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      (2 / (1 - Real.exp (-β)) ^ 3) := by
  have hg := hasSum_exp_neg_geom hβ; have hs := hasSum_exp_neg_mul_succ hβ
  have hcauchy := (hasSum_sum_range_mul_of_summable_norm
    (hs.summable.congr fun n ↦ (Real.norm_of_nonneg (by positivity)).symm)
    (hg.summable.congr fun n ↦ (Real.norm_of_nonneg (Real.exp_pos _).le).symm)).mul_left 2
  rw [hs.tsum_eq, hg.tsum_eq, show 2 * (((1 - Real.exp (-β)) ^ 2)⁻¹ * (1 - Real.exp (-β))⁻¹) =
      2 / (1 - Real.exp (-β)) ^ 3 by rw [div_eq_mul_inv, ← mul_inv, ← pow_succ]] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  have hsum_nat : ∑ k ∈ range (n + 1), ((k : ℝ) + 1) = ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 := by
    induction n with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hterm : ∀ k ∈ range (n + 1),
      Real.exp (-β * (k : ℝ)) * ((k : ℝ) + 1) * Real.exp (-β * ((n - k : ℕ) : ℝ)) =
        Real.exp (-β * (n : ℝ)) * ((k : ℝ) + 1) := fun k hk ↦ by
    rw [mul_right_comm, ← Real.exp_add, Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))]
    congr 2; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_nat]; ring

private lemma krylovMoment_linearE_core (e : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2))
    (η_phys : ℕ → lp (fun _ : ℕ ↦ ℂ) 2)
    {β factor : ℝ} (hβ : 0 < β) (hfactor : 0 < factor)
    {E B_rec off A C sumTerm : ℕ → ℝ} {Rm1 : ℝ[X]}
    (hη_phys : ∀ l n : ℕ, ⟪e l, η_phys n⟫_ℂ = coreMat (tridiagCore B_rec off) l n)
    (hE : ∀ n, E n = (n : ℝ))
    (hoff_sq : ∀ n, off n ^ 2 = A n * C (n + 1)) (hR_diag : ∀ n, B_rec n = -Rm1.eval (E n))
    (hB_sum : Summable fun n : ℕ ↦ Real.exp (-β * E n) * B_rec n ^ 2)
    (hAC_sum : ∀ k : ℕ, Summable fun n : ℕ ↦
      Real.exp (-β * (E n + E (n + 1)) / 2) * (A n * C (n + 1)) * (1 : ℝ) ^ (2 * k))
    (hAC_eq : ∀ n : ℕ, Real.exp (-β * (E n + E (n + 1)) / 2) * (A n * C (n + 1)) =
      factor * sumTerm n) (hsumTerm_pos : 0 < ∑' n : ℕ, sumTerm n) (hB_nz : B_rec 0 ≠ 0) :
    let Hc := diagCore fun k ↦ (E k : ℂ)
    let ηc := tridiagCore B_rec off
    let Z := boltzmannZ β E
    let μ₂ : ℝ := (2 * factor / (Z * coreWightmanNormSq β E Z ηc)) * ∑' n : ℕ, sumTerm n
    Z = (1 - Real.exp (-β))⁻¹ ∧ 0 < Z ∧
    (∃ hM_eta, let D_eta := boltzmannMatrixHS e β E (coreMat ηc) hM_eta
      D_eta.IsHilbertSchmidt ∧
      Z * coreWightmanNormSq β E Z ηc =
        (ContinuousLinearMap.adjoint D_eta ∘L D_eta).operatorTrace.re ∧
      ∀ l n : ℕ, ⟪e l, D_eta (e n)⟫_ℂ =
        ((Real.exp (-β * (E l + E n) / 4) : ℝ) : ℂ) * ⟪e l, η_phys n⟫_ℂ) ∧
    coreLiouvillePow Hc 2 ηc = ηc ∘ₗ Polynomial.aeval Hc (1 : ℝ[X]) +
      coreLiouville Hc ηc ∘ₗ Polynomial.aeval Hc (0 : ℝ[X]) + Polynomial.aeval Hc Rm1 ∧
    (∀ m : ℕ, 1 ≤ m →
      coreWightmanMoment β E Z Hc ηc (2 * m) = μ₂ ∧
      coreWightmanMoment β E Z Hc ηc (2 * m - 1) = 0) ∧
    (0 < μ₂ ∧ μ₂ < 1) ∧
    coreLanczosB β E Z Hc ηc 1 ^ 2 = μ₂ ∧ coreLanczosB β E Z Hc ηc 2 ^ 2 = 1 - μ₂ ∧
    coreLanczosB β E Z Hc ηc 1 ≠ 0 ∧ coreLanczosB β E Z Hc ηc 2 ≠ 0 ∧
    coreLanczosB β E Z Hc ηc 3 = 0 ∧
    (∀ n ≥ 3, coreLanczosO β E Z Hc ηc n = 0 ∧
      coreLanczosW β E Z Hc ηc n = 0 ∧ coreLanczosB β E Z Hc ηc (n + 1) = 0) ∧
    (∀ k : ℕ, coreWightmanInner β E Z (coreLanczosO β E Z Hc ηc k)
      (coreLiouville Hc (coreLanczosO β E Z Hc ηc k)) = 0) := by
  intro Hc ηc Z μ₂
  have hE_sum : Summable fun n : ℕ ↦ Real.exp (-β * E n) :=
    (hasSum_exp_neg_geom hβ).summable.congr fun n ↦ by rw [hE n]
  have hZ_eq : Z = (1 - Real.exp (-β))⁻¹ := by
    dsimp only [Z]; rw [boltzmannZ_def]
    exact (tsum_congr fun n ↦ by rw [hE n]).trans (hasSum_exp_neg_geom hβ).tsum_eq
  have hex := krylovMoment_wightman_exact e η_phys (E := E) (B := B_rec) (off := off)
    (A := A) (C := C) (ap := fun _ ↦ 1) (am := fun _ ↦ -1) (R0 := 1) (R1 := 0) (Rm1 := Rm1)
    hη_phys ⟨0, Or.inl hB_nz⟩ hoff_sq (fun _ ↦ by simp) (fun _ ↦ by simp)
    (fun n ↦ by simp only [hE]; push_cast; ring)
    (fun n hn ↦ by simp only [hE]; rw [Nat.cast_sub hn]; push_cast; ring)
    (fun _ ↦ by ring) (fun n ↦ by simpa using hR_diag n) hE_sum hB_sum hAC_sum
  rcases hex with ⟨hM_eta, _, hZ_pos, _, hD_eta_HS, _, hD_phys, _, hL_all, ⟨hZ_tr, hZ_norm⟩,
    hmom_all⟩
  have htwocom := hL_all 2; rw [commPolyA_two, commPolyB_two, commPolyC_two] at htwocom
  have hμ_sum_eq : (2 / (Z * coreWightmanNormSq β E Z ηc)) *
      ∑' n : ℕ, Real.exp (-β * (E n + E (n + 1)) / 2) * (A n * C (n + 1)) * (1 : ℝ) ^ 2 = μ₂ := by
    simp_rw [one_pow, mul_one, hAC_eq, tsum_mul_left]; dsimp only [μ₂]; ring
  have hmom : ∀ m : ℕ, 1 ≤ m →
      coreWightmanMoment β E Z Hc ηc (2 * m) = μ₂ ∧
      coreWightmanMoment β E Z Hc ηc (2 * m - 1) = 0 := fun m hm ↦ by
    obtain ⟨_, heven, _, hodd⟩ := hmom_all m hm
    exact ⟨by rw [heven, ← hμ_sum_eq]; congr 1; exact tsum_congr fun n ↦ by simp, hodd⟩
  have hnum_pos : 0 < 2 * factor * ∑' n : ℕ, sumTerm n := by
    rw [mul_assoc]; exact mul_pos two_pos (mul_pos hfactor hsumTerm_pos)
  have hB_tsum_pos : 0 < ∑' n : ℕ, Real.exp (-β * E n) * B_rec n ^ 2 :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (sq_pos_iff.mpr hB_nz))
      (hB_sum.le_tsum 0 fun _ _ ↦ by positivity)
  have hAC0 : Summable fun n : ℕ ↦ Real.exp (-β * (E n + E (n + 1)) / 2) * (A n * C (n + 1)) :=
    (hAC_sum 0).congr fun n ↦ by simp only [mul_zero, pow_zero, mul_one]
  have hZ_norm_split : Z * coreWightmanNormSq β E Z ηc =
      (∑' n : ℕ, Real.exp (-β * E n) * B_rec n ^ 2) + 2 * factor * ∑' n : ℕ, sumTerm n := by
    rw [hZ_norm]; simp_rw [mul_assoc (2 : ℝ)]
    rw [hB_sum.tsum_add (hAC0.mul_left 2), tsum_mul_left]; simp_rw [hAC_eq, tsum_mul_left]
  have hden_pos : 0 < Z * coreWightmanNormSq β E Z ηc := by rw [hZ_norm_split]; positivity
  have hμ_pos : 0 < μ₂ := by
    dsimp only [μ₂]; rw [div_mul_eq_mul_div]; exact div_pos hnum_pos hden_pos
  have hμ_lt : μ₂ < 1 := by
    dsimp only [μ₂]; rw [div_mul_eq_mul_div, div_lt_one hden_pos, hZ_norm_split]; linarith
  have hstop := wightman_geometric_stopping hZ_pos one_pos hB_sum
    (fun k _ ↦ (hAC_sum k).congr fun n ↦ by rw [hE n, hE (n + 1), hoff_sq n]; push_cast; ring)
    (fun m hm _ ↦ by simpa using (hmom m hm).1) (fun m hm _ ↦ (hmom m hm).2) ⟨0, Or.inl hB_nz⟩
  obtain ⟨hb1_sq, hcase1, _⟩ := hstop
  obtain ⟨hb1_pos, hb2_sq, hb2_pos, hb3_zero, _, _, hstop_ge3, hdiag_zero⟩ :=
    hcase1 ⟨hμ_pos, by simpa using hμ_lt⟩
  exact ⟨hZ_eq, hZ_pos, ⟨hM_eta, hD_eta_HS, hZ_tr, hD_phys⟩, htwocom, hmom, ⟨hμ_pos, hμ_lt⟩,
    hb1_sq, by simpa using hb2_sq, sq_pos_iff.mp hb1_pos, sq_pos_iff.mp hb2_pos, hb3_zero,
    hstop_ge3, hdiag_zero⟩

end SharedInfiniteDiscrete

section Charlier

/-- Charlier birth rate `B(x) = a` (`\eqref{Cmu}`). -/
def charlierB (a : ℝ) (_ : ℕ) : ℝ := a
lemma charlierB_def (a : ℝ) (x : ℕ) : charlierB a x = a := by rfl

/-- Charlier death rate `D(x) = x` (`\eqref{Cmu}`). -/
def charlierD (x : ℕ) : ℝ := (x : ℝ)
lemma charlierD_def (x : ℕ) : charlierD x = (x : ℝ) := by rfl

/-- Charlier sinusoidal coordinate `\eta(x) = x`. -/
def charlierEta (x : ℕ) : ℝ := (x : ℝ)
lemma charlierEta_def (x : ℕ) : charlierEta x = (x : ℝ) := by rfl

/-- Charlier energy eigenvalue `\mathcal{E}(n) = n`. -/
def charlierE (n : ℕ) : ℝ := (n : ℝ)
lemma charlierE_def (n : ℕ) : charlierE n = (n : ℝ) := by rfl

/-- Charlier forward three-term coefficient `A_n = -a` (`\eqref{Cmu}`). -/
def charlierA (a : ℝ) (_ : ℕ) : ℝ := -a
lemma charlierA_def (a : ℝ) (n : ℕ) : charlierA a n = -a := by rfl

/-- Charlier diagonal three-term coefficient `B_n = n + a`. -/
def charlierBRec (a : ℝ) (n : ℕ) : ℝ := (n : ℝ) + a
lemma charlierBRec_def (a : ℝ) (n : ℕ) : charlierBRec a n = (n : ℝ) + a := by rfl

/-- Charlier backward three-term coefficient `C_n = -n` (`\eqref{Cmu}`). -/
def charlierC (n : ℕ) : ℝ := -(n : ℝ)
lemma charlierC_def (n : ℕ) : charlierC n = -(n : ℝ) := by rfl

/-- Charlier Poisson stationary weight `w(x) = a^x / x! * exp(-a)`. -/
def charlierW (a : ℝ) (x : ℕ) : ℝ := a ^ x / (x.factorial : ℝ) * Real.exp (-a)
lemma charlierW_def (a : ℝ) (x : ℕ) :
    charlierW a x = a ^ x / (x.factorial : ℝ) * Real.exp (-a) := by rfl

/-- Charlier eigenbasis normalization constant `d_n = \sqrt{a^n / n!}`. -/
def charlierDN (a : ℝ) (n : ℕ) : ℝ := Real.sqrt (a ^ n / (n.factorial : ℝ))
lemma charlierDN_def (a : ℝ) (n : ℕ) :
    charlierDN a n = Real.sqrt (a ^ n / (n.factorial : ℝ)) := by rfl

/-- Charlier eigenpolynomial `P_n(x) = C_n(x; a)`. -/
def charlierP (a : ℝ) (n : ℕ) (x : ℝ) : ℝ := (Polynomial.charlierPoly ℝ a n).eval x
lemma charlierP_def (a : ℝ) (n : ℕ) (x : ℝ) :
    charlierP a n x = (Polynomial.charlierPoly ℝ a n).eval x := by rfl

/-- Symmetric off-diagonal matrix element `off_n = A_n d_n / d_{n+1}` for Charlier. -/
def charlierOff (a : ℝ) (n : ℕ) : ℝ := charlierA a n * (charlierDN a n / charlierDN a (n + 1))
lemma charlierOff_def (a : ℝ) (n : ℕ) :
    charlierOff a n = charlierA a n * (charlierDN a n / charlierDN a (n + 1)) := by rfl

/-- Three-term recurrence for Charlier polynomials:
`x P_n(x) = A_n P_{n+1}(x) + (n + a) P_n(x) + C_n P_{n-1}(x)`. -/
theorem charlierP_threeTerm {a : ℝ} (ha : a ≠ 0) (n : ℕ) (x : ℝ) :
    x * charlierP a n x = charlierA a n * charlierP a (n + 1) x +
      charlierBRec a n * charlierP a n x + charlierC n * charlierP a (n - 1) x := by
  rw [charlierP_def, charlierP_def, charlierP_def, charlierA_def, charlierBRec_def, charlierC_def]
  rcases n with _ | m
  · have h0 := congrArg (eval x) (Polynomial.charlierPoly_one_add_X_sub_mul_zero ℝ ha)
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero,
      Nat.cast_zero, zero_add, neg_zero, zero_mul, add_zero] at h0 ⊢
    linear_combination h0
  · have h1 := congrArg (eval x)
      (Polynomial.charlierPoly_three_term_of_one_le ℝ ha (Nat.succ_pos m))
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero] at h1
    linear_combination h1

/-- Difference-operator eigenvalue equation for Charlier polynomials on `ℕ`
via Charlier self-duality `C_n(x; a) = C_x(n; a)`. -/
theorem charlierP_diffEq {a : ℝ} (ha : a ≠ 0) (n x : ℕ) :
    charlierB a x * (charlierP a n (x : ℝ) - charlierP a n ((x + 1 : ℕ) : ℝ)) +
      charlierD x * (charlierP a n (x : ℝ) - charlierP a n ((x - 1 : ℕ) : ℝ)) =
      charlierE n * charlierP a n (x : ℝ) := by
  have h3 := charlierP_threeTerm ha x (n : ℝ)
  simp only [charlierP_def, charlierA_def, charlierBRec_def, charlierC_def] at h3 ⊢
  rw [Polynomial.eval_natCast_charlierPoly_symm ℝ a x n,
    Polynomial.eval_natCast_charlierPoly_symm ℝ a (x + 1) n,
    Polynomial.eval_natCast_charlierPoly_symm ℝ a (x - 1) n] at h3
  rw [charlierB_def, charlierD_def, charlierE_def]; linear_combination -h3

/-- Detailed balance for the Charlier Poisson weight: `D(x + 1) w(x + 1) = B(x) w(x)`. -/
theorem charlier_detailed_balance (a : ℝ) (x : ℕ) :
    charlierD (x + 1) * charlierW a (x + 1) = charlierB a x * charlierW a x := by
  rw [charlierD_def, charlierW_def, charlierB_def, charlierW_def, Nat.factorial_succ, pow_succ']
  have hx1 : ((x + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hxf : (x.factorial : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hx1, hxf]

/-- Normalized total mass `∑' x, charlierW a x = 1` for `a ≠ 0`. -/
theorem hasSum_charlierW {a : ℝ} (ha : a ≠ 0) : HasSum (charlierW a) 1 := by
  have h := Polynomial.hasSum_charlierPoly_mul_poisson_real ha 0 0
  simp only [Polynomial.charlierPoly_zero, eval_one, one_mul, ↓reduceIte, Nat.factorial_zero,
    Nat.cast_one, pow_zero, div_one] at h
  exact h.congr_fun fun x ↦ (charlierW_def a x).symm

private lemma charlierW_pos {a : ℝ} (ha : 0 < a) (x : ℕ) : 0 < charlierW a x := by
  rw [charlierW_def]; positivity

private lemma charlierDN_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < charlierDN a n := by
  rw [charlierDN_def]; exact Real.sqrt_pos.mpr (by positivity)

private lemma charlierOff_eq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    charlierOff a n = -Real.sqrt (a * ((n : ℝ) + 1)) := by
  rw [charlierOff_def, charlierA_def, charlierDN_def, charlierDN_def,
    ← Real.sqrt_div (by positivity), ← mul_sqrt_div_self ha, ← neg_mul]; congr 2
  rw [Nat.factorial_succ, pow_succ']; push_cast
  field_simp [ha.ne', show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity, show (n.factorial : ℝ) ≠ 0 by
    positivity]

private lemma charlierOff_eq_C {a : ℝ} (ha : 0 < a) (n : ℕ) :
    charlierOff a n = charlierC (n + 1) * (charlierDN a (n + 1) / charlierDN a n) := by
  rw [charlierOff_eq ha n, charlierC_def, charlierDN_def, charlierDN_def,
    ← Real.sqrt_div (by positivity)]
  have hn1 : 0 < ((n : ℝ) + 1) := by positivity
  push_cast; rw [mul_comm a ((n : ℝ) + 1), ← mul_sqrt_div_self hn1, ← neg_mul]; congr 2
  rw [Nat.factorial_succ, pow_succ']; push_cast
  field_simp [ha.ne', hn1.ne', show (n.factorial : ℝ) ≠ 0 by positivity]

private lemma charlierOff_sq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    charlierOff a n ^ 2 = charlierA a n * charlierC (n + 1) := by
  rw [charlierOff_eq ha n, neg_sq, Real.sq_sqrt (by positivity), charlierA_def, charlierC_def]
  push_cast; ring

/-- Square-summability of the Charlier eigenfunctions in `\ell^2(\mathbb{N}, \mathbb{C})`. -/
lemma charlierEigvecLp_mem {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (fun x : ℕ ↦ ((Real.sqrt (charlierW a x) * charlierP a n (x : ℝ) * charlierDN a n : ℝ) : ℂ)) ∈
      lp (fun _ : ℕ ↦ ℂ) 2 :=
  (memℓp_gen_iff (by norm_num)).2 <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine ((Polynomial.hasSum_charlierPoly_mul_poisson_real ha.ne' n n).mul_right
      (charlierDN a n ^ 2)).summable.congr fun x ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
      Real.sq_sqrt (charlierW_pos ha x).le, charlierW_def, charlierP_def]; ring

/-- The `n`-th Charlier orthonormal eigenvector `\psi_n \in \ell^2(\mathbb{N}, \mathbb{C})`. -/
def charlierEigvecLp {a : ℝ} (ha : 0 < a) (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun x : ℕ ↦ ((Real.sqrt (charlierW a x) * charlierP a n (x : ℝ) * charlierDN a n : ℝ) : ℂ),
    charlierEigvecLp_mem ha n⟩
lemma charlierEigvecLp_def {a : ℝ} (ha : 0 < a) (n : ℕ) :
    charlierEigvecLp ha n = ⟨fun x : ℕ ↦
        ((Real.sqrt (charlierW a x) * charlierP a n (x : ℝ) * charlierDN a n : ℝ) : ℂ),
      charlierEigvecLp_mem ha n⟩ := by rfl
@[simp] lemma charlierEigvecLp_apply {a : ℝ} (ha : 0 < a) (n x : ℕ) :
    charlierEigvecLp ha n x =
      ((Real.sqrt (charlierW a x) * charlierP a n (x : ℝ) * charlierDN a n : ℝ) : ℂ) := by rfl

/-- Orthonormality of the Charlier eigenbasis vectors in `\ell^2(\mathbb{N}, \mathbb{C})`. -/
theorem orthonormal_charlierEigvecLp {a : ℝ} (ha : 0 < a) :
    Orthonormal ℂ (charlierEigvecLp ha) := by
  refine orthonormal_of_hasSum_weight (charlierW_pos ha) (charlierDN_pos ha)
    (charlierEigvecLp_apply ha) fun m n ↦ ?_
  have hhas := Polynomial.hasSum_charlierPoly_mul_poisson_real ha.ne' m n
  rw [show (if m = n then (m.factorial : ℝ) / a ^ m else 0) =
      if m = n then (charlierDN a n ^ 2)⁻¹ else 0 by
    by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte, charlierDN_def]; rw [Real.sq_sqrt (by positivity), inv_div]
    · simp [hmn]] at hhas
  exact hhas.congr_fun fun x ↦ by rw [charlierW_def, charlierP_def, charlierP_def]; ring

/-- Completeness of the Charlier eigenbasis vectors in `\ell^2(\mathbb{N}, \mathbb{C})`. -/
theorem charlierEigvecLp_orthogonal_eq_bot {a : ℝ} (ha : 0 < a) :
    (Submodule.span ℂ (Set.range (charlierEigvecLp ha)))ᗮ = ⊥ := by
  refine orthogonal_eq_bot_of_analytic_weight (v := charlierEigvecLp ha)
    (w := charlierW a) (d := charlierDN a) (P := Polynomial.charlierPoly ℝ a)
    (r₀ := 2) (by norm_num) (charlierW_pos ha) (fun n ↦ (charlierDN_pos ha n).ne')
    (fun n ↦ ⟨Polynomial.natDegree_charlierPoly ℝ ha.ne' n, by
      rw [Polynomial.leadingCoeff_charlierPoly ℝ ha.ne' n]
      exact pow_ne_zero n (neg_ne_zero.mpr (inv_ne_zero ha.ne'))⟩)
    ?_ (fun n x ↦ by rw [charlierEigvecLp_apply, charlierP_def])
  refine ((Real.summable_pow_div_factorial (4 * a)).mul_right (Real.exp (-a))).congr fun x ↦ ?_
  rw [charlierW_def, NNReal.coe_ofNat, mul_pow,
    show (4 : ℝ) ^ x = (2 : ℝ) ^ (2 * x) by rw [pow_mul]; norm_num]; ring

/-- Orthonormal Hilbert basis of `\ell^2(\mathbb{N}, \mathbb{C})` formed by the Charlier
eigenfunctions `\psi_n(x) = \sqrt{w(x)} C_n(x; a) d_n`. -/
def charlierHilbertBasis {a : ℝ} (ha : 0 < a) :
    HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_charlierEigvecLp ha)
    (charlierEigvecLp_orthogonal_eq_bot ha)
lemma charlierHilbertBasis_def {a : ℝ} (ha : 0 < a) :
    charlierHilbertBasis ha = HilbertBasis.mkOfOrthogonalEqBot
      (orthonormal_charlierEigvecLp ha) (charlierEigvecLp_orthogonal_eq_bot ha) := by rfl
@[simp] lemma charlierHilbertBasis_apply {a : ℝ} (ha : 0 < a) (n x : ℕ) :
    charlierHilbertBasis ha n x =
      ((Real.sqrt (charlierW a x) * charlierP a n (x : ℝ) * charlierDN a n : ℝ) : ℂ) := by
  rw [charlierHilbertBasis_def, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact charlierEigvecLp_apply ha n x

/-- Diagonal eigenvalue action of the Charlier birth-death Hamiltonian on
`charlierHilbertBasis`. -/
theorem bdHamAction_charlierHilbertBasis {a : ℝ} (ha : 0 < a) (n x : ℕ) :
    bdHamAction (charlierB a) charlierD (charlierHilbertBasis ha n) x =
      (charlierE n : ℂ) * charlierHilbertBasis ha n x := by
  rw [show (⇑(charlierHilbertBasis ha n) : ℕ → ℂ) = fun y ↦
      ((Real.sqrt (charlierW a y) * charlierP a n (y : ℝ) * charlierDN a n : ℝ) : ℂ) from
      funext (charlierHilbertBasis_apply ha n)]
  exact bdHamAction_eigenvec_of_diffEq (charlierDN a) charlierE (fun m y ↦ charlierP a m (y : ℝ))
    (fun _ ↦ by rw [charlierB_def]; exact ha.le)
    (fun y ↦ by rw [charlierD_def]; exact Nat.cast_nonneg y) (by simp [charlierD_def])
    (charlier_detailed_balance a) (charlierP_diffEq ha.ne') n x

/-- Exact tridiagonal matrix elements of `\eta(x) = x` in the Charlier eigenbasis (`HasSum` form
and explicit `A_n, B_n, C_n` expressions). -/
theorem hasSum_charlier_eta_matrix_element {a : ℝ} (ha : 0 < a) (m n : ℕ) :
    HasSum (fun x : ℕ ↦
      starRingEnd ℂ (charlierHilbertBasis ha m x) * ((x : ℝ) : ℂ) *
        charlierHilbertBasis ha n x)
      (coreMat (tridiagCore (charlierBRec a) (charlierOff a)) m n) ∧
    (∑' x : ℕ, starRingEnd ℂ (charlierHilbertBasis ha m x) * ((x : ℝ) : ℂ) *
        charlierHilbertBasis ha n x) =
      if m = n then (charlierBRec a n : ℂ)
      else if m = n + 1 then
        ((charlierA a n * (charlierDN a n / charlierDN a (n + 1)) : ℝ) : ℂ)
      else if n = m + 1 then
        ((charlierC n * (charlierDN a n / charlierDN a (n - 1)) : ℝ) : ℂ) else 0 :=
  tridiag_eta_matrix_element_of_threeTerm (charlierHilbertBasis ha)
    (charlierHilbertBasis_apply ha) (charlierDN_pos ha) (by simp [charlierC_def])
    (charlierP_threeTerm ha.ne') (fun k ↦ by rw [charlierOff_def]) (charlierOff_eq_C ha) m n

/-- Closed-form Charlier partition function `Z = (1 - e^{-\beta})^{-1}`. -/
theorem charlier_boltzmannZ_eq {β : ℝ} (hβ : 0 < β) :
    boltzmannZ β charlierE = (1 - Real.exp (-β))⁻¹ :=
  boltzmannZ_def β charlierE ▸ (tsum_congr fun n ↦ by rw [charlierE_def]).trans
    (hasSum_exp_neg_geom hβ).tsum_eq

/-- Closed-form evaluation of the Charlier Boltzmann sum in `\eqref{Cmu}`:
`\sum_{n=0}^{\infty} e^{-\beta(2n+1)/2}(n+1) = e^{-\beta/2} / (1 - e^{-\beta})^2`. -/
theorem charlier_boltzmannSum_eq {β : ℝ} (hβ : 0 < β) :
    ∑' n : ℕ, Real.exp (-β * (2 * (n : ℝ) + 1) / 2) * ((n : ℝ) + 1) =
      Real.exp (-β / 2) / (1 - Real.exp (-β)) ^ 2 := by
  rw [div_eq_mul_inv]
  exact (tsum_congr fun n ↦ by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring).trans
    ((hasSum_exp_neg_mul_succ hβ).mul_left (Real.exp (-β / 2))).tsum_eq

/-- Exact Charlier Wightman Krylov moments (`\eqref{Cmu}`), closed-form evaluation, strict
`0 < \mu_2 < 1`, and Lanczos stopping at `\mathcal{O}_2` (`b_1 \ne 0`, `b_2 \ne 0`, `b_3 = 0`). -/
theorem krylovMoment_charlier {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    let e := charlierHilbertBasis ha
    let E := charlierE
    let B_rec := charlierBRec a
    let off := charlierOff a
    let H_core := diagCore fun k ↦ (E k : ℂ)
    let η_core := tridiagCore B_rec off
    let η_phys := tridiagVec e B_rec off
    let Z := boltzmannZ β E
    let μ₂ : ℝ := (2 * a / (Z * coreWightmanNormSq β E Z η_core)) *
      ∑' n : ℕ, Real.exp (-β * (2 * (n : ℝ) + 1) / 2) * ((n : ℝ) + 1)
    let O := coreLanczosO β E Z H_core η_core; let W := coreLanczosW β E Z H_core η_core
    let b := coreLanczosB β E Z H_core η_core
    Z = (1 - Real.exp (-β))⁻¹ ∧ 0 < Z ∧
    (∀ n x : ℕ, bdHamAction (charlierB a) charlierD (e n) x = (E n : ℂ) * e n x) ∧
    (∀ n x : ℕ, η_phys n x = ((charlierEta x : ℝ) : ℂ) * e n x) ∧
    (∀ m n : ℕ, HasSum (fun x : ℕ ↦
        starRingEnd ℂ (e m x) * ((charlierEta x : ℝ) : ℂ) * e n x) ⟪e m, η_phys n⟫_ℂ ∧
      ⟪e m, η_phys n⟫_ℂ = coreMat η_core m n) ∧
    (∃ hM_eta, let D_eta := boltzmannMatrixHS e β E (coreMat η_core) hM_eta
      D_eta.IsHilbertSchmidt ∧
      Z * coreWightmanNormSq β E Z η_core =
        (ContinuousLinearMap.adjoint D_eta ∘L D_eta).operatorTrace.re ∧
      ∀ l n : ℕ, ⟪e l, D_eta (e n)⟫_ℂ =
        ((Real.exp (-β * (E l + E n) / 4) : ℝ) : ℂ) * ⟪e l, η_phys n⟫_ℂ) ∧
    coreLiouvillePow H_core 2 η_core = η_core ∘ₗ Polynomial.aeval H_core (1 : ℝ[X]) +
      coreLiouville H_core η_core ∘ₗ Polynomial.aeval H_core (0 : ℝ[X]) +
      Polynomial.aeval H_core (C (-a) - X) ∧
    (∀ m : ℕ, 1 ≤ m →
      coreWightmanMoment β E Z H_core η_core (2 * m) = μ₂ ∧
      coreWightmanMoment β E Z H_core η_core (2 * m - 1) = 0) ∧
    μ₂ = (2 * a / (Z * coreWightmanNormSq β E Z η_core)) *
      (Real.exp (-β / 2) / (1 - Real.exp (-β)) ^ 2) ∧
    (0 < μ₂ ∧ μ₂ < 1) ∧
    b 1 ^ 2 = μ₂ ∧ b 2 ^ 2 = 1 - μ₂ ∧ b 1 ≠ 0 ∧ b 2 ≠ 0 ∧ b 3 = 0 ∧
    (∀ n ≥ 3, O n = 0 ∧ W n = 0 ∧ b (n + 1) = 0) ∧
    (∀ k : ℕ, coreWightmanInner β E Z (O k) (coreLiouville H_core (O k)) = 0) := by
  intro e E B_rec off H_core η_core η_phys Z μ₂ O W b
  have hB_sum : Summable fun n : ℕ ↦ Real.exp (-β * E n) * B_rec n ^ 2 := by
    refine (((summable_exp_neg_mul_nat_pow hβ 2).add
      ((summable_exp_neg_mul_nat_pow hβ 1).mul_left (2 * a))).add
      ((summable_exp_neg_mul_nat_pow hβ 0).mul_left (a ^ 2))).congr fun n ↦ ?_
    simp only [E, charlierE_def, B_rec, charlierBRec_def, pow_zero, pow_one, mul_one]; ring
  have hAC_sum : ∀ k : ℕ, Summable fun n : ℕ ↦
      Real.exp (-β * (E n + E (n + 1)) / 2) * (charlierA a n * charlierC (n + 1)) *
        (1 : ℝ) ^ (2 * k) := fun _ ↦ by
    refine (((summable_exp_neg_mul_nat_pow hβ 1).add
      (summable_exp_neg_mul_nat_pow hβ 0)).mul_left (a * Real.exp (-β / 2))).congr fun n ↦ ?_
    simp only [E, charlierE_def, charlierA_def, charlierC_def, one_pow, mul_one, pow_zero, pow_one]
    push_cast; rw [show -β * ((n : ℝ) + ((n : ℝ) + 1)) / 2 = -β / 2 + -β * (n : ℝ) by ring,
      Real.exp_add]; ring
  have hsumTerm_pos : 0 < ∑' n : ℕ, Real.exp (-β * (2 * (n : ℝ) + 1) / 2) * ((n : ℝ) + 1) := by
    rw [charlier_boltzmannSum_eq hβ]
    have h1q : 0 < 1 - Real.exp (-β) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ))
    positivity
  have hη_phys : ∀ l n : ℕ, ⟪e l, η_phys n⟫_ℂ = coreMat (tridiagCore B_rec off) l n :=
    inner_basis_tridiagVec e B_rec off
  rcases krylovMoment_linearE_core e η_phys hβ ha (E := E) (B_rec := B_rec) (off := off)
      (A := charlierA a) (C := charlierC) (Rm1 := C (-a) - X)
      (sumTerm := fun n : ℕ ↦ Real.exp (-β * (2 * (n : ℝ) + 1) / 2) * ((n : ℝ) + 1))
      hη_phys charlierE_def (charlierOff_sq ha)
      (fun n ↦ by simp [E, charlierE_def, B_rec, charlierBRec_def]) hB_sum hAC_sum
      (fun n ↦ by simp only [E, charlierE_def, charlierA_def, charlierC_def]; push_cast; ring_nf)
      hsumTerm_pos (by simp [B_rec, charlierBRec_def, ha.ne']) with
    ⟨hZ_eq, hZ_pos, hHS, htwocom, hmom, hμ_bnd, hb1_sq, hb2_sq, hb1_ne, hb2_ne,
      hb3_zero, hstop_ge3, hdiag_zero⟩
  refine ⟨hZ_eq, hZ_pos, bdHamAction_charlierHilbertBasis ha, fun n x ↦ by
      rw [charlierEta_def]
      exact tridiagVec_lp_apply_of_threeTerm e (charlierHilbertBasis_apply ha) (charlierDN_pos ha)
        (by simp [charlierC_def]) (charlierP_threeTerm ha.ne') (fun k ↦ by rw [charlierOff_def])
        (charlierOff_eq_C ha) n x,
    fun m n ↦ ⟨by simpa only [charlierEta_def, hη_phys m n] using
      (hasSum_charlier_eta_matrix_element ha m n).1, hη_phys m n⟩,
    hHS, htwocom, hmom, by dsimp only [μ₂]; rw [charlier_boltzmannSum_eq hβ],
    hμ_bnd, hb1_sq, hb2_sq, hb1_ne, hb2_ne, hb3_zero, hstop_ge3, hdiag_zero⟩

end Charlier

section Meixner

/-- Meixner birth rate `B(x) = c / (1 - c) * (x + b)` (`\eqref{Mmu}`). -/
def meixnerB (c b : ℝ) (x : ℕ) : ℝ := c / (1 - c) * ((x : ℝ) + b)
lemma meixnerB_def (c b : ℝ) (x : ℕ) : meixnerB c b x = c / (1 - c) * ((x : ℝ) + b) := by rfl

/-- Meixner death rate `D(x) = x / (1 - c)` (`\eqref{Mmu}`). -/
def meixnerD (c : ℝ) (x : ℕ) : ℝ := (x : ℝ) / (1 - c)
lemma meixnerD_def (c : ℝ) (x : ℕ) : meixnerD c x = (x : ℝ) / (1 - c) := by rfl

/-- Meixner sinusoidal coordinate `\eta(x) = x`. -/
def meixnerEta (x : ℕ) : ℝ := (x : ℝ)
lemma meixnerEta_def (x : ℕ) : meixnerEta x = (x : ℝ) := by rfl

/-- Meixner energy eigenvalue `\mathcal{E}(n) = n`. -/
def meixnerE (n : ℕ) : ℝ := (n : ℝ)
lemma meixnerE_def (n : ℕ) : meixnerE n = (n : ℝ) := by rfl

/-- Meixner forward three-term coefficient `A_n = -c / (1 - c) * (n + b)` (`\eqref{Mmu}`). -/
def meixnerA (c b : ℝ) (n : ℕ) : ℝ := -(c / (1 - c)) * ((n : ℝ) + b)
lemma meixnerA_def (c b : ℝ) (n : ℕ) :
    meixnerA c b n = -(c / (1 - c)) * ((n : ℝ) + b) := by rfl

/-- Meixner diagonal three-term coefficient `B_n = (c (n + b) + n) / (1 - c)`. -/
def meixnerBRec (c b : ℝ) (n : ℕ) : ℝ := (c * ((n : ℝ) + b) + (n : ℝ)) / (1 - c)
lemma meixnerBRec_def (c b : ℝ) (n : ℕ) :
    meixnerBRec c b n = (c * ((n : ℝ) + b) + (n : ℝ)) / (1 - c) := by rfl

/-- Meixner backward three-term coefficient `C_n = -n / (1 - c)` (`\eqref{Mmu}`). -/
def meixnerC (c : ℝ) (n : ℕ) : ℝ := -((n : ℝ) / (1 - c))
lemma meixnerC_def (c : ℝ) (n : ℕ) : meixnerC c n = -((n : ℝ) / (1 - c)) := by rfl

/-- Meixner negative-binomial stationary weight `w(x) = (1 - c)^b c^x (b)_x / x!`. -/
def meixnerW (c b : ℝ) (x : ℕ) : ℝ :=
  (1 - c) ^ b * c ^ x * (ascPochhammer ℝ x).eval b / (x.factorial : ℝ)
lemma meixnerW_def (c b : ℝ) (x : ℕ) :
    meixnerW c b x =
      (1 - c) ^ b * c ^ x * (ascPochhammer ℝ x).eval b / (x.factorial : ℝ) := by rfl

/-- Meixner eigenbasis normalization constant `d_n = \sqrt{c^n (b)_n / n!}`. -/
def meixnerDN (c b : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (c ^ n * (ascPochhammer ℝ n).eval b / (n.factorial : ℝ))
lemma meixnerDN_def (c b : ℝ) (n : ℕ) :
    meixnerDN c b n = Real.sqrt (c ^ n * (ascPochhammer ℝ n).eval b / (n.factorial : ℝ)) := by rfl

/-- Meixner hypergeometric eigenfunction `P_n(x) = ₂F₁(-n, -x; b; 1 - c⁻¹)`. -/
def meixnerP (c b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Hypergeometric.terminatingGeneralized n ![-(n : ℝ), -x] ![b] (1 - c⁻¹)
lemma meixnerP_def (c b : ℝ) (n : ℕ) (x : ℝ) :
    meixnerP c b n x =
      Hypergeometric.terminatingGeneralized n ![-(n : ℝ), -x] ![b] (1 - c⁻¹) := by rfl

/-- Univariate polynomial realizing `meixnerP c b n` in `ℝ[X]`. -/
def meixnerPoly (c b : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1),
    C (((ascPochhammer ℝ k).eval (-(n : ℝ)) * (1 - c⁻¹) ^ k) /
      ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval b)) * (ascPochhammer ℝ k).comp (-X)
lemma meixnerPoly_def (c b : ℝ) (n : ℕ) :
    meixnerPoly c b n = ∑ k ∈ range (n + 1),
      C (((ascPochhammer ℝ k).eval (-(n : ℝ)) * (1 - c⁻¹) ^ k) /
        ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval b)) *
        (ascPochhammer ℝ k).comp (-X) := by rfl

/-- Symmetric off-diagonal matrix element `off_n = A_n d_n / d_{n+1}` for Meixner. -/
def meixnerOff (c b : ℝ) (n : ℕ) : ℝ :=
  meixnerA c b n * (meixnerDN c b n / meixnerDN c b (n + 1))
lemma meixnerOff_def (c b : ℝ) (n : ℕ) :
    meixnerOff c b n = meixnerA c b n * (meixnerDN c b n / meixnerDN c b (n + 1)) := by rfl

private lemma ascPochhammer_eval_pos_real {b : ℝ} (hb : 0 < b) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval b := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

private lemma ascPochhammer_succ_eval_left_real (k : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (k + 1)).eval a = a * (ascPochhammer ℝ k).eval (a + 1) := by
  have hprod : ∀ m x, (ascPochhammer ℝ m).eval x = ∏ j ∈ range m, (x + j) := fun m x ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]
  rw [hprod, hprod, prod_range_succ']
  simp only [Nat.cast_zero, add_zero, mul_comm]; congr 1
  exact prod_congr rfl fun j _ ↦ by push_cast; ring

private lemma eval_meixnerPoly_eq (c b x : ℝ) (n : ℕ) :
    (meixnerPoly c b n).eval x = meixnerP c b n x := by
  rw [meixnerPoly_def, meixnerP_def, Hypergeometric.terminatingGeneralized_def,
    ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coe_evalRingHom, eval_mul, eval_C, eval_comp, eval_neg, eval_X,
    Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma natDegree_meixnerPoly {c b : ℝ} (hc1 : c ≠ 1) (hb : 0 < b) (n : ℕ) :
    (meixnerPoly c b n).natDegree = n ∧ (meixnerPoly c b n).leadingCoeff ≠ 0 := by
  have hnat_comp (k : ℕ) : ((ascPochhammer ℝ k).comp (-X)).natDegree = k := by
    rw [natDegree_comp, ascPochhammer_natDegree, natDegree_neg, natDegree_X, mul_one]
  have hlc_comp (k : ℕ) : ((ascPochhammer ℝ k).comp (-X)).leadingCoeff = (-1 : ℝ) ^ k := by
    rw [leadingCoeff_comp (by rw [natDegree_neg, natDegree_X]; exact Nat.one_ne_zero),
      (monic_ascPochhammer ℝ k).leadingCoeff, one_mul, leadingCoeff_neg, leadingCoeff_X,
      ascPochhammer_natDegree]
  have hdeg_le : (meixnerPoly c b n).degree ≤ n := by
    rw [meixnerPoly_def]
    refine (degree_sum_le (range (n + 1)) _).trans (Finset.sup_le fun k hk ↦ ?_)
    have hne : (ascPochhammer ℝ k).comp (-X) ≠ 0 := fun h0 ↦ by
      have h := hlc_comp k; rw [h0, leadingCoeff_zero] at h
      exact pow_ne_zero k (by norm_num) h.symm
    refine (degree_mul_le _ _).trans ?_; rw [degree_eq_natDegree hne, hnat_comp]
    exact (add_le_add degree_C_le le_rfl).trans
      (by simpa using WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (mem_range.mp hk)))
  have hcoeff_n : (meixnerPoly c b n).coeff n = (1 - c⁻¹) ^ n / (ascPochhammer ℝ n).eval b := by
    rw [meixnerPoly_def, finsetSum_coeff, Finset.sum_eq_single n]
    · rw [coeff_C_mul, show ((ascPochhammer ℝ n).comp (-X)).coeff n = (-1 : ℝ) ^ n by
          have h := hlc_comp n; rwa [leadingCoeff, hnat_comp] at h,
        ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_self]
      have hneg : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      field_simp [show (n.factorial : ℝ) ≠ 0 by positivity,
        (ascPochhammer_eval_pos_real hb n).ne']
      linear_combination (1 - c⁻¹) ^ n * hneg
    · intro k hk hkn
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
        (by rw [hnat_comp]; exact lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hkn),
        mul_zero]
    · simp
  have h1c : 1 - c⁻¹ ≠ 0 := fun h ↦
    hc1 (inv_injective ((show c⁻¹ = 1 by linarith).trans inv_one.symm))
  have hcoeff_ne : (meixnerPoly c b n).coeff n ≠ 0 := by
    rw [hcoeff_n]; exact div_ne_zero (pow_ne_zero n h1c) (ascPochhammer_eval_pos_real hb n).ne'
  have hnat : (meixnerPoly c b n).natDegree = n :=
    natDegree_eq_of_degree_eq_some (le_antisymm hdeg_le (le_degree_of_ne_zero hcoeff_ne))
  exact ⟨hnat, by rwa [leadingCoeff, hnat]⟩

private lemma meixnerP_symm_of_le (c b : ℝ) {n m : ℕ} (hnm : n ≤ m) :
    meixnerP c b n (m : ℝ) = meixnerP c b m (n : ℝ) := by
  have hswap : (![-(m : ℝ), -(n : ℝ)] : Fin 2 → ℝ) =
      ![-(n : ℝ), -(m : ℝ)] ∘ Equiv.swap 0 1 := by funext j; fin_cases j <;> rfl
  rw [meixnerP_def, meixnerP_def,
    Hypergeometric.terminatingGeneralized_eq_sum_range_of_le
      (a := ![-(n : ℝ), -(m : ℝ)]) (i₀ := 0) ![b] (1 - c⁻¹) rfl hnm,
    Hypergeometric.terminatingGeneralized_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [hswap, Hypergeometric.generalizedCoeff_comp_perm_upper]

/-- Self-duality of Meixner polynomials at natural-number arguments:
`meixnerP c b n m = meixnerP c b m n`. -/
theorem meixnerP_symm (c b : ℝ) (n m : ℕ) :
    meixnerP c b n (m : ℝ) = meixnerP c b m (n : ℝ) := by
  rcases le_total n m with h | h
  · exact meixnerP_symm_of_le c b h
  · exact (meixnerP_symm_of_le c b h).symm

private lemma meixner_coeff_expand (c b : ℝ) (n : ℕ) (x : ℝ) (k : ℕ) :
    Hypergeometric.generalizedCoeff ![-(n : ℝ), -x] ![b] (1 - c⁻¹) k =
      ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (1 - c⁻¹) ^ k /
        ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval b)) * (ascPochhammer ℝ k).eval (-x) := by
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Three-term recurrence for Meixner polynomials:
`x P_n(x) = A_n P_{n+1}(x) + B_n P_n(x) + C_n P_{n-1}(x)`. -/
theorem meixnerP_threeTerm {c b : ℝ} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hb : 0 < b) (n : ℕ) (x : ℝ) :
    x * meixnerP c b n x = meixnerA c b n * meixnerP c b (n + 1) x +
      meixnerBRec c b n * meixnerP c b n x + meixnerC c n * meixnerP c b (n - 1) x := by
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  rw [show meixnerBRec c b n = -(meixnerA c b n + meixnerC c n) by
    rw [meixnerBRec_def, meixnerA_def, meixnerC_def]; field_simp [h1c]; ring]
  suffices h : x * meixnerP c b n x =
      meixnerA c b n * (meixnerP c b (n + 1) x - meixnerP c b n x) +
        meixnerC c n * (meixnerP c b (n - 1) x - meixnerP c b n x) by linear_combination h
  by_cases hn0 : n = 0
  · subst hn0
    have hP0 : meixnerP c b 0 x = 1 := by
      rw [meixnerP_def, Hypergeometric.terminatingGeneralized_zero]
    have hP1 : meixnerP c b 1 x = 1 + (1 - c⁻¹) * x / b := by
      rw [meixnerP_def, Hypergeometric.terminatingGeneralized_def, sum_range_succ, sum_range_one,
        Hypergeometric.generalizedCoeff_zero, meixner_coeff_expand]
      simp only [ascPochhammer_one, eval_X, pow_one, Nat.factorial_one, Nat.cast_one, one_mul]
      field_simp [hb.ne']
    rw [hP0, hP1, meixnerA_def, meixnerC_def]
    simp only [Nat.cast_zero, zero_add, zero_div, neg_zero, zero_mul, add_zero]
    field_simp [hc0, h1c, hb.ne']; ring
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  let d : ℕ → ℕ → ℝ := fun r k ↦
    (ascPochhammer ℝ k).eval (-(r : ℝ)) * (1 - c⁻¹) ^ k /
      ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval b)
  have hP_eq : ∀ r ≤ n + 1, meixnerP c b r x =
      ∑ k ∈ range (n + 2), d r k * (ascPochhammer ℝ k).eval (-x) := fun r hr ↦ by
    rw [meixnerP_def, Hypergeometric.terminatingGeneralized_eq_sum_range_of_le
      (a := ![-(r : ℝ), -x]) (i₀ := 0) ![b] (1 - c⁻¹) (by simp) hr]
    exact sum_congr rfl fun k _ ↦ meixner_coeff_expand c b r x k
  have hLHS : x * meixnerP c b n x = ∑ k ∈ range (n + 2),
      ((k : ℝ) * d n k - (if k = 0 then 0 else d n (k - 1))) * (ascPochhammer ℝ k).eval (-x) := by
    rw [hP_eq n (Nat.le_succ n), mul_sum, sum_congr rfl (fun k _ ↦ by
        rw [show x * (d n k * (ascPochhammer ℝ k).eval (-x)) = (k : ℝ) * d n k *
            (ascPochhammer ℝ k).eval (-x) - d n k * (ascPochhammer ℝ (k + 1)).eval (-x) by
          rw [ascPochhammer_succ_eval k (-x)]; ring]),
      sum_sub_distrib, show ∑ k ∈ range (n + 2), d n k * (ascPochhammer ℝ (k + 1)).eval (-x) =
        ∑ k ∈ range (n + 2), (if k = 0 then 0 else d n (k - 1)) *
          (ascPochhammer ℝ k).eval (-x) by
        rw [sum_range_succ, show d n (n + 1) = 0 by
            dsimp only [d]; rw [ascPochhammer_eval_neg_natCast_of_lt (Nat.lt_succ_self n),
              zero_mul, zero_div], zero_mul, add_zero]
        symm; rw [sum_range_succ']; simp only [↓reduceIte, zero_mul, add_zero]
        exact sum_congr rfl fun k _ ↦ by simp,
      ← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  have hA_term : meixnerA c b n * (meixnerP c b (n + 1) x - meixnerP c b n x) =
      ∑ k ∈ range (n + 2), (if k = 0 then 0 else (c / (1 - c)) * ((n : ℝ) + b) * (k : ℝ) *
        (ascPochhammer ℝ (k - 1)).eval (-(n : ℝ)) * (1 - c⁻¹) ^ k /
        ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval b)) * (ascPochhammer ℝ k).eval (-x) := by
    rw [hP_eq (n + 1) le_rfl, hP_eq n (Nat.le_succ n), ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rcases k with _ | m
    · simp [d]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hdiff : (ascPochhammer ℝ (m + 1)).eval (-(n : ℝ) - 1) -
          (ascPochhammer ℝ (m + 1)).eval (-(n : ℝ)) =
          -((m + 1 : ℕ) : ℝ) * (ascPochhammer ℝ m).eval (-(n : ℝ)) := by
        rw [ascPochhammer_succ_eval_left_real m (-(n : ℝ) - 1),
          show -(n : ℝ) - 1 + 1 = -(n : ℝ) by ring, ascPochhammer_succ_eval m (-(n : ℝ))]
        push_cast; ring
      dsimp only [d]; rw [meixnerA_def, show -((n + 1 : ℕ) : ℝ) = -(n : ℝ) - 1 by push_cast; ring,
        ← sub_mul, ← sub_div, ← sub_mul, hdiff]; ring
  have hC_term : meixnerC c n * (meixnerP c b (n - 1) x - meixnerP c b n x) =
      ∑ k ∈ range (n + 2), (if k = 0 then 0 else (1 / (1 - c)) * (k : ℝ) *
        (ascPochhammer ℝ k).eval (-(n : ℝ)) * (1 - c⁻¹) ^ k /
        ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval b)) * (ascPochhammer ℝ k).eval (-x) := by
    rw [hP_eq (n - 1) (by omega), hP_eq n (Nat.le_succ n), ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rcases k with _ | m
    · simp [d]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hdiff : (ascPochhammer ℝ (m + 1)).eval (-((n - 1 : ℕ) : ℝ)) -
          (ascPochhammer ℝ (m + 1)).eval (-(n : ℝ)) =
          ((m + 1 : ℕ) : ℝ) * (ascPochhammer ℝ m).eval (-(n : ℝ) + 1) := by
        rw [show (-((n - 1 : ℕ) : ℝ)) = -(n : ℝ) + 1 by rw [Nat.cast_sub hn1]; push_cast; ring,
          ascPochhammer_succ_eval m (-(n : ℝ) + 1),
          ascPochhammer_succ_eval_left_real m (-(n : ℝ))]
        push_cast; ring
      dsimp only [d]; rw [meixnerC_def, ← sub_mul, ← sub_div, ← sub_mul, hdiff,
        ascPochhammer_succ_eval_left_real m (-(n : ℝ))]
      push_cast; ring
  rw [hLHS, hA_term, hC_term, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rcases k with _ | m
  · simp [d]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    dsimp only [d]
    rw [pow_succ']; field_simp [hc0, h1c, (ascPochhammer_eval_pos_real hb m).ne',
      (ascPochhammer_eval_pos_real hb (m + 1)).ne',
      show (m.factorial : ℝ) ≠ 0 by positivity, show ((m + 1).factorial : ℝ) ≠ 0 by positivity]
    rw [Nat.factorial_succ, ascPochhammer_succ_eval m b, ascPochhammer_succ_eval m (-(n : ℝ))]
    push_cast; ring

/-- Difference-operator eigenvalue equation for Meixner polynomials on `ℕ`. -/
theorem meixnerP_diffEq {c b : ℝ} (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hb : 0 < b) (n x : ℕ) :
    meixnerB c b x * (meixnerP c b n (x : ℝ) - meixnerP c b n ((x + 1 : ℕ) : ℝ)) +
      meixnerD c x * (meixnerP c b n (x : ℝ) - meixnerP c b n ((x - 1 : ℕ) : ℝ)) =
      meixnerE n * meixnerP c b n (x : ℝ) := by
  have h3 := meixnerP_threeTerm hc0 hc1 hb x (n : ℝ)
  rw [meixnerP_symm c b x n, meixnerP_symm c b (x + 1) n, meixnerP_symm c b (x - 1) n] at h3
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  rw [meixnerE_def, show meixnerB c b x * (meixnerP c b n (x : ℝ) -
        meixnerP c b n ((x + 1 : ℕ) : ℝ)) =
      meixnerA c b x * (meixnerP c b n ((x + 1 : ℕ) : ℝ) - meixnerP c b n (x : ℝ)) by
        rw [meixnerB_def, meixnerA_def]; ring,
    show meixnerD c x * (meixnerP c b n (x : ℝ) - meixnerP c b n ((x - 1 : ℕ) : ℝ)) =
      meixnerC c x * (meixnerP c b n ((x - 1 : ℕ) : ℝ) - meixnerP c b n (x : ℝ)) by
        rw [meixnerD_def, meixnerC_def]; ring]
  rw [show meixnerBRec c b x = -(meixnerA c b x + meixnerC c x) by
    rw [meixnerBRec_def, meixnerA_def, meixnerC_def]; field_simp [h1c]; ring] at h3
  linear_combination -h3

/-- Detailed balance for the Meixner weight: `D(x + 1) w(x + 1) = B(x) w(x)`. -/
theorem meixner_detailed_balance {c b : ℝ} (hc1 : c ≠ 1) (x : ℕ) :
    meixnerD c (x + 1) * meixnerW c b (x + 1) = meixnerB c b x * meixnerW c b x := by
  rw [meixnerD_def, meixnerW_def, meixnerB_def, meixnerW_def, Nat.factorial_succ, pow_succ',
    ascPochhammer_succ_eval]
  have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  have hx1 : ((x + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hxf : (x.factorial : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [h1c, hx1, hxf]; ring

/-- Normalized total mass `∑' x, meixnerW c b x = 1` for `0 < c < 1`. -/
theorem hasSum_meixnerW {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (b : ℝ) :
    HasSum (meixnerW c b) 1 := by
  let w : ℂ := (-c : ℂ)
  have hw_eball : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    simpa [w, abs_of_pos hc0] using hc1
  have hbin : HasSum (fun k : ℕ ↦ Ring.choose (-b : ℂ) k * w ^ k) ((1 + w) ^ (-b : ℂ)) := by
    simpa [_root_.binomialSeries, FormalMultilinearSeries.coeff_ofScalars, mul_comm] using
      (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (-b : ℂ))).hasSum hw_eball
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hascC : ∀ m : ℕ, (ascPochhammer ℂ m).eval (b : ℂ) =
      Complex.ofReal ((ascPochhammer ℝ m).eval b) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring
  have hre : HasSum (fun k : ℕ ↦ c ^ k * (ascPochhammer ℝ k).eval b / (k.factorial : ℝ))
      ((1 - c) ^ (-b)) := by
    have hr := Complex.hasSum_re hbin
    rw [show ((1 + w) ^ (-b : ℂ)).re = (1 - c) ^ (-b) by
      rw [show (1 + w : ℂ) = (((1 - c : ℝ) : ℂ)) by simp [w]; ring,
        show (-b : ℂ) = ((-b : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow h1c.le, Complex.ofReal_re]] at hr
    refine hr.congr_fun fun k ↦ ?_
    have hneg : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hch_eq : Ring.choose (-b : ℂ) k =
        (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (b : ℂ) / (k.factorial : ℂ) := by
      have hdesc : (descPochhammer ℤ k).smeval (-b : ℂ) = (descPochhammer ℂ k).eval (-b : ℂ) := by
        rw [← eval₂_smulOneHom_eq_smeval, ← eval_map, descPochhammer_map]
      have hch := Ring.descPochhammer_eq_factorial_smul_choose (-b : ℂ) k
      rw [hdesc, nsmul_eq_mul] at hch
      have hasc := ascPochhammer_eval_neg_eq_descPochhammer ℂ (-b : ℂ) k; rw [neg_neg] at hasc
      rw [eq_div_iff hkf, mul_comm, ← hch, hasc, ← mul_assoc, hneg, one_mul]
    have hterm : Ring.choose (-b : ℂ) k * w ^ k =
        Complex.ofReal (c ^ k * (ascPochhammer ℝ k).eval b / (k.factorial : ℝ)) := by
      rw [hch_eq, show w = (-1 : ℂ) * (c : ℂ) by simp [w], mul_pow, hascC k]
      push_cast; field_simp [hkf]
      linear_combination Complex.ofReal ((ascPochhammer ℝ k).eval b) * (c : ℂ) ^ k * hneg
    rw [hterm, Complex.ofReal_re]
  have hmul := hre.mul_left ((1 - c) ^ b)
  rw [← Real.rpow_add h1c, add_neg_cancel, Real.rpow_zero] at hmul
  exact hmul.congr_fun fun x ↦ by rw [meixnerW_def]; ring

private lemma meixnerW_pos {c b : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b) (x : ℕ) :
    0 < meixnerW c b x := by
  rw [meixnerW_def]; have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hpoch := ascPochhammer_eval_pos_real hb x; positivity

private lemma meixnerDN_pos {c b : ℝ} (hc0 : 0 < c) (hb : 0 < b) (n : ℕ) :
    0 < meixnerDN c b n := by
  rw [meixnerDN_def]; have hpoch := ascPochhammer_eval_pos_real hb n
  exact Real.sqrt_pos.mpr (by positivity)

private lemma summable_meixnerW_mul_pow {c b r : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b)
    (hr0 : 0 < r) (hr : c * r < 1) : Summable fun x : ℕ ↦ meixnerW c b x * r ^ x := by
  refine summable_of_ratio_test_tendsto_lt_one (l := c * r) hr
    (Eventually.of_forall fun x ↦ (mul_pos (meixnerW_pos hc0 hc1 hb x) (pow_pos hr0 x)).ne') ?_
  have hlim : Tendsto (fun x : ℕ ↦ (b + (x : ℝ)) / ((x : ℝ) + 1)) atTop (𝓝 1) := by
    rw [show (fun x : ℕ ↦ (b + (x : ℝ)) / ((x : ℝ) + 1)) =
        fun x : ℕ ↦ 1 + (b - 1) / ((x : ℝ) + 1) from funext fun x ↦ by
      have hx1 : (x : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hx1]; ring]
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  have hcr := hlim.const_mul (c * r); rw [mul_one] at hcr; refine hcr.congr' ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_pos (meixnerW_pos hc0 hc1 hb x) (pow_pos hr0 x)).le,
    Real.norm_of_nonneg (mul_pos (meixnerW_pos hc0 hc1 hb (x + 1)) (pow_pos hr0 (x + 1))).le,
    meixnerW_def, meixnerW_def, Nat.factorial_succ, pow_succ', pow_succ', ascPochhammer_succ_eval]
  push_cast; field_simp [(sub_pos.mpr hc1).ne', hc0.ne', hr0.ne',
    (ascPochhammer_eval_pos_real hb x).ne', show ((x + 1 : ℕ) : ℝ) ≠ 0 by positivity,
    show (x.factorial : ℝ) ≠ 0 by positivity]

private lemma summable_meixnerW_mul_poly {c b : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b)
    (Q : ℝ[X]) : Summable fun x : ℕ ↦ meixnerW c b x * Q.eval (x : ℝ) := by
  let ρ : ℝ := (1 + c⁻¹) / 2
  have hρ1 : 1 < ρ := by dsimp only [ρ]; linarith [one_lt_inv₀ hc0 |>.mpr hc1]
  have hcρ : c * ρ < 1 := by
    dsimp only [ρ]; rw [mul_div_assoc', mul_add, mul_one, mul_inv_cancel₀ hc0.ne']; linarith
  have hwρ := summable_meixnerW_mul_pow hc0 hc1 hb (by positivity) hcρ
  have hpow : ∀ k : ℕ, Summable fun x : ℕ ↦ meixnerW c b x * (x : ℝ) ^ k := fun k ↦ by
    refine Summable.of_norm_bounded_eventually hwρ ?_; rw [Nat.cofinite_eq_atTop]
    filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt k hρ1).eventually_lt
      tendsto_const_nhds one_pos] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (meixnerW_pos hc0 hc1 hb x).le (by positivity))]
    exact mul_le_mul_of_nonneg_left ((div_le_one (pow_pos (by positivity) x)).mp hx.le)
      (meixnerW_pos hc0 hc1 hb x).le
  simp_rw [show ∀ x : ℕ, meixnerW c b x * Q.eval (x : ℝ) =
      ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * (meixnerW c b x * (x : ℝ) ^ j) from fun x ↦ by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring]
  exact summable_sum fun j _ ↦ (hpow j).mul_left (Q.coeff j)

private lemma meixner_abel_summation_range {c b : ℝ} (hc1 : c ≠ 1) (f g : ℕ → ℝ) (M : ℕ) :
    let w := meixnerW c b; let B := meixnerB c b; let D := meixnerD c
    let L : (ℕ → ℝ) → ℕ → ℝ := fun h x ↦ B x * (h x - h (x + 1)) + D x * (h x - h (x - 1))
    ∑ x ∈ range (M + 1), (w x * f x * L g x - w x * L f x * g x) =
      -(w M * B M * (f M * g (M + 1) - f (M + 1) * g M)) := by
  intro w B D L
  let J : ℕ → ℝ := fun x ↦ w x * B x * (f x * g (x + 1) - f (x + 1) * g x)
  have hterm : ∀ x : ℕ, w x * f x * L g x - w x * L f x * g x =
      (if x = 0 then 0 else J (x - 1)) - J x := fun x ↦ by
    have hD0 : D 0 = 0 := by simp [D, meixnerD_def]
    rcases x with _ | k
    · simp only [↓reduceIte, hD0, L, J]; ring
    · have hbal := meixner_detailed_balance (b := b) hc1 k
      dsimp only [w, B, D, L, J]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      linear_combination (f k * g (k + 1) - f (k + 1) * g k) * hbal
  simp_rw [hterm]
  induction M with
  | zero => simp [J]
  | succ M ih => rw [Finset.sum_range_succ, ih]; simp [J]; ring

/-- Discrete orthogonality of Meixner polynomials against the negative-binomial weight:
`\sum_{x=0}^\infty w(x) P_m(x) P_n(x) = \delta_{m,n} d_n^{-2}`. -/
theorem hasSum_meixnerP_mul_weight {c b : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b)
    (m n : ℕ) :
    HasSum (fun x : ℕ ↦ meixnerW c b x * meixnerP c b m (x : ℝ) * meixnerP c b n (x : ℝ))
      (if m = n then (meixnerDN c b n ^ 2)⁻¹ else 0) := by
  have h1c : 1 - c ≠ 0 := (sub_pos.mpr hc1).ne'
  let T : ℕ → ℕ → ℕ → ℝ :=
    fun p q x ↦ meixnerW c b x * meixnerP c b p (x : ℝ) * meixnerP c b q (x : ℝ)
  have hsumm_mn : ∀ p q : ℕ, Summable (T p q) := fun p q ↦
    (summable_meixnerW_mul_poly hc0 hc1 hb (meixnerPoly c b p * meixnerPoly c b q)).congr
      fun x ↦ by simp only [T, eval_mul, eval_meixnerPoly_eq, mul_assoc]
  have horth_ne : ∀ p q : ℕ, p ≠ q → ∑' x : ℕ, T p q x = 0 := by
    intro p q hpq
    let QJ : ℝ[X] := C (c / (1 - c)) * (X + C b) *
      (meixnerPoly c b p * (meixnerPoly c b q).comp (X + 1) -
        (meixnerPoly c b p).comp (X + 1) * meixnerPoly c b q)
    have hJ_zero : Tendsto (fun M : ℕ ↦ -(meixnerW c b M * meixnerB c b M *
        (meixnerP c b p (M : ℝ) * meixnerP c b q ((M + 1 : ℕ) : ℝ) -
          meixnerP c b p ((M + 1 : ℕ) : ℝ) * meixnerP c b q (M : ℝ)))) atTop (𝓝 0) := by
      simpa only [neg_zero] using
        ((summable_meixnerW_mul_poly hc0 hc1 hb QJ).tendsto_atTop_zero.neg).congr'
          (Eventually.of_forall fun M ↦ by
            simp only [QJ, meixnerB_def, eval_mul, eval_sub, eval_add, eval_C, eval_X, eval_comp,
              eval_one, eval_meixnerPoly_eq, ← Nat.cast_add_one]; ring)
    have hpart : ∀ M : ℕ, ∑ x ∈ range (M + 1), (((q : ℝ) - (p : ℝ)) * T p q x) =
        -(meixnerW c b M * meixnerB c b M *
          (meixnerP c b p (M : ℝ) * meixnerP c b q ((M + 1 : ℕ) : ℝ) -
            meixnerP c b p ((M + 1 : ℕ) : ℝ) * meixnerP c b q (M : ℝ))) := fun M ↦ by
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (meixner_abel_summation_range
        hc1.ne (fun x ↦ meixnerP c b p (x : ℝ)) (fun x ↦ meixnerP c b q (x : ℝ)) M)
      have hLq := meixnerP_diffEq hc0.ne' hc1.ne hb q x
      have hLp := meixnerP_diffEq hc0.ne' hc1.ne hb p x
      rw [meixnerE_def] at hLq hLp; dsimp only [T]; rw [hLq, hLp]; ring
    have hshift : Tendsto (fun M : ℕ ↦ ∑ x ∈ range (M + 1), (((q : ℝ) - (p : ℝ)) * T p q x))
        atTop (𝓝 (((q : ℝ) - (p : ℝ)) * ∑' x : ℕ, T p q x)) := by
      simpa [tsum_mul_left] using (tendsto_add_atTop_iff_nat 1).mpr
        ((hsumm_mn p q).mul_left ((q : ℝ) - (p : ℝ))).hasSum.tendsto_sum_nat
    exact (mul_eq_zero.mp (tendsto_nhds_unique hshift
      (hJ_zero.congr fun M ↦ (hpart M).symm))).resolve_left
      (sub_ne_zero.mpr (Nat.cast_injective.ne hpq.symm))
  have hnorm_sq : ∀ k : ℕ, ∑' x : ℕ, T k k x = (meixnerDN c b k ^ 2)⁻¹ := fun k ↦ by
    induction k with
    | zero =>
      simp_rw [T, show ∀ x : ℕ, meixnerP c b 0 (x : ℝ) = 1 from fun x ↦ by
        rw [meixnerP_def, Hypergeometric.terminatingGeneralized_zero], mul_one,
        (hasSum_meixnerW hc0 hc1 b).tsum_eq, meixnerDN_def]; norm_num
    | succ k ih =>
      have h3sum (r q : ℕ) : ∑' x : ℕ, (x : ℝ) * T r q x =
          meixnerA c b r * ∑' x : ℕ, T (r + 1) q x + meixnerBRec c b r * ∑' x : ℕ, T r q x +
            meixnerC c r * ∑' x : ℕ, T (r - 1) q x := by
        simp_rw [show ∀ x : ℕ, (x : ℝ) * T r q x = meixnerA c b r * T (r + 1) q x +
            meixnerBRec c b r * T r q x + meixnerC c r * T (r - 1) q x from fun x ↦ by
          have hrec := meixnerP_threeTerm hc0.ne' hc1.ne hb r (x : ℝ)
          dsimp only [T]; linear_combination (meixnerW c b x * meixnerP c b q (x : ℝ)) * hrec]
        rw [(((hsumm_mn (r + 1) q).mul_left _).add ((hsumm_mn r q).mul_left _)).tsum_add
            ((hsumm_mn (r - 1) q).mul_left _),
          ((hsumm_mn (r + 1) q).mul_left _).tsum_add ((hsumm_mn r q).mul_left _),
          tsum_mul_left, tsum_mul_left, tsum_mul_left]
      have heq : ∑' x : ℕ, (x : ℝ) * T k (k + 1) x = ∑' x : ℕ, (x : ℝ) * T (k + 1) k x :=
        tsum_congr fun x ↦ by simp only [T]; ring
      rw [h3sum k (k + 1), h3sum (k + 1) k, Nat.add_sub_cancel, horth_ne k (k + 1) (by omega),
        horth_ne (k - 1) (k + 1) (by omega), horth_ne (k + 2) k (by omega),
        horth_ne (k + 1) k (by omega), ih] at heq
      rw [eq_div_of_mul_eq (by
          rw [meixnerA_def]
          exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hc0.ne' h1c)) (by positivity))
          (show (∑' x : ℕ, T (k + 1) (k + 1) x) * meixnerA c b k =
            meixnerC c (k + 1) * (meixnerDN c b k ^ 2)⁻¹ by linarith),
        meixnerC_def, meixnerA_def, meixnerDN_def, meixnerDN_def,
        Real.sq_sqrt (by have := ascPochhammer_eval_pos_real hb k; positivity),
        Real.sq_sqrt (by have := ascPochhammer_eval_pos_real hb (k + 1); positivity),
        Nat.factorial_succ, pow_succ', ascPochhammer_succ_eval]
      push_cast; field_simp [hc0.ne', h1c, (ascPochhammer_eval_pos_real hb k).ne',
        show (k.factorial : ℝ) ≠ 0 by positivity, show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]; ring
  by_cases hmn : m = n
  · subst hmn; simpa [T, hnorm_sq m] using (hsumm_mn m m).hasSum
  · simpa [T, hmn, horth_ne m n hmn] using (hsumm_mn m n).hasSum

private lemma meixnerOff_eq {c b : ℝ} (hc0 : 0 < c) (hb : 0 < b) (n : ℕ) :
    meixnerOff c b n = -(1 - c)⁻¹ * Real.sqrt (c * ((n : ℝ) + 1) * ((n : ℝ) + b)) := by
  rw [meixnerOff_def, meixnerA_def, meixnerDN_def, meixnerDN_def,
    ← Real.sqrt_div (by have := ascPochhammer_eval_pos_real hb n; positivity),
    show c * ((n : ℝ) + 1) * ((n : ℝ) + b) = c * ((n : ℝ) + b) * ((n : ℝ) + 1) by ring,
    ← mul_sqrt_div_self (mul_pos hc0 (show 0 < (n : ℝ) + b by positivity)),
    show -(c / (1 - c)) * ((n : ℝ) + b) = -(1 - c)⁻¹ * (c * ((n : ℝ) + b)) by ring, mul_assoc]
  congr 3; rw [Nat.factorial_succ, pow_succ', ascPochhammer_succ_eval]; push_cast
  field_simp [hc0.ne', (ascPochhammer_eval_pos_real hb n).ne',
    show (n.factorial : ℝ) ≠ 0 by positivity]; ring

private lemma meixnerOff_eq_C {c b : ℝ} (hc0 : 0 < c) (hb : 0 < b) (n : ℕ) :
    meixnerOff c b n = meixnerC c (n + 1) * (meixnerDN c b (n + 1) / meixnerDN c b n) := by
  rw [meixnerOff_eq hc0 hb n, meixnerC_def, meixnerDN_def, meixnerDN_def,
    ← Real.sqrt_div (by have := ascPochhammer_eval_pos_real hb (n + 1); positivity)]; push_cast
  rw [show c * ((n : ℝ) + 1) * ((n : ℝ) + b) = ((n : ℝ) + 1) * (c * ((n : ℝ) + b)) by ring,
    ← mul_sqrt_div_self (show 0 < (n : ℝ) + 1 by positivity),
    show -(((n : ℝ) + 1) / (1 - c)) = -(1 - c)⁻¹ * ((n : ℝ) + 1) by ring, mul_assoc]
  congr 3; rw [Nat.factorial_succ, pow_succ', ascPochhammer_succ_eval]; push_cast
  field_simp [hc0.ne', (ascPochhammer_eval_pos_real hb n).ne',
    show (n.factorial : ℝ) ≠ 0 by positivity]; ring

private lemma meixnerOff_sq {c b : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b) (n : ℕ) :
    meixnerOff c b n ^ 2 = meixnerA c b n * meixnerC c (n + 1) := by
  rw [meixnerOff_eq hc0 hb n, mul_pow, neg_sq, inv_pow,
    Real.sq_sqrt (by positivity), meixnerA_def, meixnerC_def]
  push_cast; field_simp [(sub_pos.mpr hc1).ne']

/-- Square-summability of the Meixner eigenfunctions in `\ell^2(\mathbb{N}, \mathbb{C})`. -/
lemma meixnerEigvecLp_mem {c b : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b) (n : ℕ) :
    (fun x : ℕ ↦
        ((Real.sqrt (meixnerW c b x) * meixnerP c b n (x : ℝ) * meixnerDN c b n : ℝ) : ℂ)) ∈
      lp (fun _ : ℕ ↦ ℂ) 2 :=
  (memℓp_gen_iff (by norm_num)).2 <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine ((hasSum_meixnerP_mul_weight hc0 hc1 hb n n).mul_right
      (meixnerDN c b n ^ 2)).summable.congr fun x ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
      Real.sq_sqrt (meixnerW_pos hc0 hc1 hb x).le]; ring

/-- The `n`-th Meixner orthonormal eigenvector `\psi_n \in \ell^2(\mathbb{N}, \mathbb{C})`. -/
def meixnerEigvecLp {c b : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b) (n : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun x : ℕ ↦ ((Real.sqrt (meixnerW c b x) * meixnerP c b n (x : ℝ) * meixnerDN c b n : ℝ) : ℂ),
    meixnerEigvecLp_mem hc0 hc1 hb n⟩
lemma meixnerEigvecLp_def {c b : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b) (n : ℕ) :
    meixnerEigvecLp hc0 hc1 hb n = ⟨fun x : ℕ ↦
        ((Real.sqrt (meixnerW c b x) * meixnerP c b n (x : ℝ) * meixnerDN c b n : ℝ) : ℂ),
      meixnerEigvecLp_mem hc0 hc1 hb n⟩ := by rfl
@[simp] lemma meixnerEigvecLp_apply {c b : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b) (n x : ℕ) :
    meixnerEigvecLp hc0 hc1 hb n x =
      ((Real.sqrt (meixnerW c b x) * meixnerP c b n (x : ℝ) * meixnerDN c b n : ℝ) : ℂ) := by rfl

/-- Orthonormality of the Meixner eigenbasis vectors in `\ell^2(\mathbb{N}, \mathbb{C})`. -/
theorem orthonormal_meixnerEigvecLp {c b : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b) :
    Orthonormal ℂ (meixnerEigvecLp hc0 hc1 hb) :=
  orthonormal_of_hasSum_weight (meixnerW_pos hc0 hc1 hb) (meixnerDN_pos hc0 hb)
    (meixnerEigvecLp_apply hc0 hc1 hb) (hasSum_meixnerP_mul_weight hc0 hc1 hb)

/-- Completeness of the Meixner eigenbasis vectors in `\ell^2(\mathbb{N}, \mathbb{C})`. -/
theorem meixnerEigvecLp_orthogonal_eq_bot {c b : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b) :
    (Submodule.span ℂ (Set.range (meixnerEigvecLp hc0 hc1 hb)))ᗮ = ⊥ := by
  have hinv_gt : 1 < 1 / Real.sqrt c := (one_lt_div (Real.sqrt_pos.mpr hc0)).mpr <| by
    simpa using (Real.sqrt_lt' one_pos).mpr (by simpa using hc1)
  let r₀ : ℝ≥0 := ⟨(1 + 1 / Real.sqrt c) / 2, by positivity⟩
  have hr₀_gt : 1 < r₀ := by change (1 : ℝ) < (1 + 1 / Real.sqrt c) / 2; linarith
  have hcr₀ : c * (r₀ : ℝ) ^ 2 < 1 := by
    have hr_sq : (r₀ : ℝ) ^ 2 < (1 / Real.sqrt c) ^ 2 :=
      sq_lt_sq' (by linarith [NNReal.coe_nonneg r₀, Real.sqrt_nonneg c])
        (by change (1 + 1 / Real.sqrt c) / 2 < 1 / Real.sqrt c; linarith)
    nlinarith [show c * (1 / Real.sqrt c) ^ 2 = 1 by
      rw [div_pow, one_pow, Real.sq_sqrt hc0.le, mul_one_div_cancel hc0.ne']]
  refine orthogonal_eq_bot_of_analytic_weight (v := meixnerEigvecLp hc0 hc1 hb)
    (w := meixnerW c b) (d := meixnerDN c b) (P := meixnerPoly c b) hr₀_gt
    (meixnerW_pos hc0 hc1 hb) (fun n ↦ (meixnerDN_pos hc0 hb n).ne')
    (natDegree_meixnerPoly hc1.ne hb) ?_ (fun n x ↦ by rw [meixnerEigvecLp_apply,
      eval_meixnerPoly_eq])
  refine (summable_meixnerW_mul_pow hc0 hc1 hb
    (pow_pos (NNReal.coe_pos.mpr (zero_lt_one.trans hr₀_gt)) 2) hcr₀).congr fun x ↦ ?_
  rw [← pow_mul, mul_comm 2 x, pow_mul]

/-- Orthonormal Hilbert basis of `\ell^2(\mathbb{N}, \mathbb{C})` formed by the Meixner
eigenfunctions `\psi_n(x) = \sqrt{w(x)} P_n(x) d_n`. -/
def meixnerHilbertBasis {c b : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b) :
    HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_meixnerEigvecLp hc0 hc1 hb)
    (meixnerEigvecLp_orthogonal_eq_bot hc0 hc1 hb)
lemma meixnerHilbertBasis_def {c b : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b) :
    meixnerHilbertBasis hc0 hc1 hb = HilbertBasis.mkOfOrthogonalEqBot
      (orthonormal_meixnerEigvecLp hc0 hc1 hb)
      (meixnerEigvecLp_orthogonal_eq_bot hc0 hc1 hb) := by rfl
@[simp] lemma meixnerHilbertBasis_apply {c b : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b)
    (n x : ℕ) : meixnerHilbertBasis hc0 hc1 hb n x =
      ((Real.sqrt (meixnerW c b x) * meixnerP c b n (x : ℝ) * meixnerDN c b n : ℝ) : ℂ) := by
  rw [meixnerHilbertBasis_def, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact meixnerEigvecLp_apply hc0 hc1 hb n x

/-- Diagonal eigenvalue action of the Meixner birth-death Hamiltonian on `meixnerHilbertBasis`. -/
theorem bdHamAction_meixnerHilbertBasis {c b : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b)
    (n x : ℕ) :
    bdHamAction (meixnerB c b) (meixnerD c) (meixnerHilbertBasis hc0 hc1 hb n) x =
      (meixnerE n : ℂ) * meixnerHilbertBasis hc0 hc1 hb n x := by
  rw [show (⇑(meixnerHilbertBasis hc0 hc1 hb n) : ℕ → ℂ) = fun y ↦
      ((Real.sqrt (meixnerW c b y) * meixnerP c b n (y : ℝ) * meixnerDN c b n : ℝ) : ℂ) from
      funext (meixnerHilbertBasis_apply hc0 hc1 hb n)]
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  exact bdHamAction_eigenvec_of_diffEq (meixnerDN c b) meixnerE (fun m y ↦ meixnerP c b m (y : ℝ))
    (fun y ↦ by rw [meixnerB_def]; positivity) (fun y ↦ by rw [meixnerD_def]; positivity)
    (by simp [meixnerD_def]) (meixner_detailed_balance hc1.ne)
    (meixnerP_diffEq hc0.ne' hc1.ne hb) n x

/-- Exact tridiagonal matrix elements of `\eta(x) = x` in the Meixner eigenbasis (`HasSum` form
and explicit `A_n, B_n, C_n` expressions). -/
theorem hasSum_meixner_eta_matrix_element {c b : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b)
    (m n : ℕ) :
    HasSum (fun x : ℕ ↦
      starRingEnd ℂ (meixnerHilbertBasis hc0 hc1 hb m x) * ((x : ℝ) : ℂ) *
        meixnerHilbertBasis hc0 hc1 hb n x)
      (coreMat (tridiagCore (meixnerBRec c b) (meixnerOff c b)) m n) ∧
    (∑' x : ℕ, starRingEnd ℂ (meixnerHilbertBasis hc0 hc1 hb m x) * ((x : ℝ) : ℂ) *
        meixnerHilbertBasis hc0 hc1 hb n x) =
      if m = n then (meixnerBRec c b n : ℂ)
      else if m = n + 1 then
        ((meixnerA c b n * (meixnerDN c b n / meixnerDN c b (n + 1)) : ℝ) : ℂ)
      else if n = m + 1 then
        ((meixnerC c n * (meixnerDN c b n / meixnerDN c b (n - 1)) : ℝ) : ℂ) else 0 :=
  tridiag_eta_matrix_element_of_threeTerm (meixnerHilbertBasis hc0 hc1 hb)
    (meixnerHilbertBasis_apply hc0 hc1 hb) (meixnerDN_pos hc0 hb) (by simp [meixnerC_def])
    (meixnerP_threeTerm hc0.ne' hc1.ne hb) (fun _ ↦ by rw [meixnerOff_def])
    (meixnerOff_eq_C hc0 hb) m n

/-- Closed-form Meixner partition function `Z = (1 - e^{-\beta})^{-1}`. -/
theorem meixner_boltzmannZ_eq {β : ℝ} (hβ : 0 < β) :
    boltzmannZ β meixnerE = (1 - Real.exp (-β))⁻¹ :=
  boltzmannZ_def β meixnerE ▸ (tsum_congr fun n ↦ by rw [meixnerE_def]).trans
    (hasSum_exp_neg_geom hβ).tsum_eq

/-- Closed-form evaluation of the Meixner Boltzmann sum in `\eqref{Mmu}`:
`\sum_{n=0}^{\infty} e^{-\beta(2n+1)/2}(n+1)(n+b) =
  e^{-\beta/2}(b + (2 - b)e^{-\beta}) / (1 - e^{-\beta})^3`. -/
theorem meixner_boltzmannSum_eq {β : ℝ} (hβ : 0 < β) (b : ℝ) :
    ∑' n : ℕ, Real.exp (-β * (2 * (n : ℝ) + 1) / 2) * ((n : ℝ) + 1) * ((n : ℝ) + b) =
      Real.exp (-β / 2) * (b + (2 - b) * Real.exp (-β)) / (1 - Real.exp (-β)) ^ 3 := by
  have h1q : 1 - Real.exp (-β) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ))).ne'
  rw [show Real.exp (-β / 2) * (b + (2 - b) * Real.exp (-β)) / (1 - Real.exp (-β)) ^ 3 =
      Real.exp (-β / 2) * (2 / (1 - Real.exp (-β)) ^ 3 +
        (b - 2) * ((1 - Real.exp (-β)) ^ 2)⁻¹) by field_simp [h1q]; ring]
  refine (tsum_congr fun n ↦ ?_).trans (((hasSum_exp_neg_mul_succ_add_two hβ).add
    ((hasSum_exp_neg_mul_succ hβ).mul_left (b - 2))).mul_left (Real.exp (-β / 2))).tsum_eq
  rw [show -β * (2 * (n : ℝ) + 1) / 2 = -β / 2 + -β * (n : ℝ) by ring, Real.exp_add]; ring

/-- Exact Meixner Wightman Krylov moments (`\eqref{Mmu}`), closed-form evaluation, strict
`0 < \mu_2 < 1`, and Lanczos stopping at `\mathcal{O}_2` (`b_1 \ne 0`, `b_2 \ne 0`, `b_3 = 0`). -/
theorem krylovMoment_meixner {c b β : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hb : 0 < b) (hβ : 0 < β) :
    let e := meixnerHilbertBasis hc0 hc1 hb
    let E := meixnerE
    let B_rec := meixnerBRec c b
    let off := meixnerOff c b
    let H_core := diagCore fun k ↦ (E k : ℂ)
    let η_core := tridiagCore B_rec off
    let η_phys := tridiagVec e B_rec off
    let Z := boltzmannZ β E
    let μ₂ : ℝ := (2 * c / ((1 - c) ^ 2 * Z * coreWightmanNormSq β E Z η_core)) *
      ∑' n : ℕ, Real.exp (-β * (2 * (n : ℝ) + 1) / 2) * ((n : ℝ) + 1) * ((n : ℝ) + b)
    let lb := coreLanczosB β E Z H_core η_core
    let O := coreLanczosO β E Z H_core η_core
    let W := coreLanczosW β E Z H_core η_core
    Z = (1 - Real.exp (-β))⁻¹ ∧ 0 < Z ∧
    (∀ n x : ℕ, bdHamAction (meixnerB c b) (meixnerD c) (e n) x = (E n : ℂ) * e n x) ∧
    (∀ n x : ℕ, η_phys n x = ((meixnerEta x : ℝ) : ℂ) * e n x) ∧
    (∀ m n : ℕ, HasSum (fun x : ℕ ↦
        starRingEnd ℂ (e m x) * ((meixnerEta x : ℝ) : ℂ) * e n x) ⟪e m, η_phys n⟫_ℂ ∧
      ⟪e m, η_phys n⟫_ℂ = coreMat η_core m n) ∧
    (∃ hM_eta, let D_eta := boltzmannMatrixHS e β E (coreMat η_core) hM_eta
      D_eta.IsHilbertSchmidt ∧
      Z * coreWightmanNormSq β E Z η_core =
        (ContinuousLinearMap.adjoint D_eta ∘L D_eta).operatorTrace.re ∧
      ∀ l n : ℕ, ⟪e l, D_eta (e n)⟫_ℂ =
        ((Real.exp (-β * (E l + E n) / 4) : ℝ) : ℂ) * ⟪e l, η_phys n⟫_ℂ) ∧
    coreLiouvillePow H_core 2 η_core =
      η_core ∘ₗ Polynomial.aeval H_core (1 : ℝ[X]) +
        coreLiouville H_core η_core ∘ₗ Polynomial.aeval H_core (0 : ℝ[X]) +
        Polynomial.aeval H_core (C (-(c * b / (1 - c))) - C ((c + 1) / (1 - c)) * X) ∧
    (∀ m : ℕ, 1 ≤ m →
      coreWightmanMoment β E Z H_core η_core (2 * m) = μ₂ ∧
      coreWightmanMoment β E Z H_core η_core (2 * m - 1) = 0) ∧
    μ₂ = (2 * c / ((1 - c) ^ 2 * Z * coreWightmanNormSq β E Z η_core)) *
      (Real.exp (-β / 2) * (b + (2 - b) * Real.exp (-β)) / (1 - Real.exp (-β)) ^ 3) ∧
    (0 < μ₂ ∧ μ₂ < 1) ∧
    lb 1 ^ 2 = μ₂ ∧ lb 2 ^ 2 = 1 - μ₂ ∧ lb 1 ≠ 0 ∧ lb 2 ≠ 0 ∧ lb 3 = 0 ∧
    (∀ n ≥ 3, O n = 0 ∧ W n = 0 ∧ lb (n + 1) = 0) ∧
    (∀ k : ℕ, coreWightmanInner β E Z (O k) (coreLiouville H_core (O k)) = 0) := by
  intro e E B_rec off H_core η_core η_phys Z μ₂ lb O W
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hB_sum : Summable fun n : ℕ ↦ Real.exp (-β * E n) * B_rec n ^ 2 := by
    refine ((((summable_exp_neg_mul_nat_pow hβ 2).mul_left (((c + 1) / (1 - c)) ^ 2)).add
      ((summable_exp_neg_mul_nat_pow hβ 1).mul_left
        (2 * ((c + 1) / (1 - c)) * (c * b / (1 - c))))).add
      ((summable_exp_neg_mul_nat_pow hβ 0).mul_left ((c * b / (1 - c)) ^ 2))).congr fun n ↦ ?_
    simp only [E, meixnerE_def, B_rec, meixnerBRec_def, pow_zero, pow_one, mul_one]
    field_simp [h1c.ne']; ring
  have hAC_sum : ∀ k : ℕ, Summable fun n : ℕ ↦
      Real.exp (-β * (E n + E (n + 1)) / 2) * (meixnerA c b n * meixnerC c (n + 1)) *
        (1 : ℝ) ^ (2 * k) := fun _ ↦ by
    refine ((((summable_exp_neg_mul_nat_pow hβ 2).add
      ((summable_exp_neg_mul_nat_pow hβ 1).mul_left (1 + b))).add
      ((summable_exp_neg_mul_nat_pow hβ 0).mul_left b)).mul_left
      (c / (1 - c) ^ 2 * Real.exp (-β / 2))).congr fun n ↦ ?_
    simp only [E, meixnerE_def, meixnerA_def, meixnerC_def, one_pow, mul_one, pow_zero, pow_one]
    push_cast; rw [show -β * ((n : ℝ) + ((n : ℝ) + 1)) / 2 = -β / 2 + -β * (n : ℝ) by ring,
      Real.exp_add]; field_simp [h1c.ne']; ring
  have hsumTerm_pos :
      0 < ∑' n : ℕ, Real.exp (-β * (2 * (n : ℝ) + 1) / 2) * ((n : ℝ) + 1) * ((n : ℝ) + b) := by
    rw [meixner_boltzmannSum_eq hβ b]
    have hq_pos := Real.exp_pos (-β); have hq_lt : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr hβ)
    have hlin : 0 < b + (2 - b) * Real.exp (-β) := by nlinarith
    have h1q : 0 < 1 - Real.exp (-β) := sub_pos.mpr hq_lt; positivity
  let Rm1 : ℝ[X] := C (-(c * b / (1 - c))) - C ((c + 1) / (1 - c)) * X
  have hη_phys : ∀ l n : ℕ, ⟪e l, η_phys n⟫_ℂ = coreMat (tridiagCore B_rec off) l n :=
    inner_basis_tridiagVec e B_rec off
  rcases krylovMoment_linearE_core e η_phys hβ (div_pos hc0 (sq_pos_of_pos h1c)) (E := E)
      (B_rec := B_rec) (off := off) (A := meixnerA c b) (C := meixnerC c) (Rm1 := Rm1)
      (sumTerm := fun n ↦ Real.exp (-β * (2 * (n : ℝ) + 1) / 2) * ((n : ℝ) + 1) * ((n : ℝ) + b))
      hη_phys meixnerE_def (meixnerOff_sq hc0 hc1 hb)
      (fun n ↦ by simp only [E, meixnerE_def, B_rec, meixnerBRec_def, Rm1, eval_sub, eval_mul,
                    eval_C, eval_X]; field_simp [h1c.ne']; ring)
      hB_sum hAC_sum (fun n ↦ by
        simp only [E, meixnerE_def, meixnerA_def, meixnerC_def]
        push_cast; rw [show (n : ℝ) + ((n : ℝ) + 1) = 2 * (n : ℝ) + 1 by ring]
        field_simp [h1c.ne'])
      hsumTerm_pos (by simp only [B_rec, meixnerBRec_def, Nat.cast_zero, zero_add, add_zero]
                       exact (div_pos (mul_pos hc0 hb) h1c).ne') with
    ⟨hZ_eq, hZ_pos, hHS, htwocom, hmom, hμ_bnd, hb1_sq, hb2_sq, hb1_ne, hb2_ne,
      hb3_zero, hstop_ge3, hdiag_zero⟩
  rw [show (2 * (c / (1 - c) ^ 2) / (Z * coreWightmanNormSq β E Z η_core)) *
      ∑' n : ℕ, Real.exp (-β * (2 * (n : ℝ) + 1) / 2) * ((n : ℝ) + 1) * ((n : ℝ) + b) = μ₂ by
    dsimp only [μ₂]; simp only [div_eq_mul_inv, mul_inv]; ring] at hmom hμ_bnd hb1_sq hb2_sq
  refine ⟨hZ_eq, hZ_pos, bdHamAction_meixnerHilbertBasis hc0 hc1 hb, fun n x ↦ by
      rw [meixnerEta_def]; exact tridiagVec_lp_apply_of_threeTerm e
        (meixnerHilbertBasis_apply hc0 hc1 hb) (meixnerDN_pos hc0 hb) (by simp [meixnerC_def])
        (meixnerP_threeTerm hc0.ne' hc1.ne hb) (fun _ ↦ by rw [meixnerOff_def])
        (meixnerOff_eq_C hc0 hb) n x,
    fun m n ↦ ⟨by simpa only [meixnerEta_def, hη_phys m n] using
      (hasSum_meixner_eta_matrix_element hc0 hc1 hb m n).1, hη_phys m n⟩,
    hHS, htwocom, hmom, by dsimp only [μ₂]; rw [meixner_boltzmannSum_eq hβ b],
    hμ_bnd, hb1_sq, hb2_sq, hb1_ne, hb2_ne, hb3_zero, hstop_ge3, hdiag_zero⟩
end Meixner
end
end Papers.arxiv_2403_06391
