module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Existence of a
   solution to the scattering problem for the ultrahyperbolic equation", arXiv:2410.20093 (v1),
   https://arxiv.org/abs/2410.20093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2410_20093.AuxiliaryLemmas
public import Papers.arxiv_2410_20093.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2410_20093.AuxiliaryDecay

/-!
# Near-Zero Counterexample to Unweighted Lemma 4 Decay

Explicit counterexample showing that the unweighted bound `|∂^k V(r)| ≤ C_{ℓ, k} |r|^{-ℓ}` in
Section 4, Lemma 4 of Maxim N. Demchenko, *Existence of a solution to the scattering problem for
the ultrahyperbolic equation*, `arXiv:2410.20093v1`, fails near `r = 0` for `ℓ = k = 0` (under
standard Lean axioms).

## Main declarations

* `Papers.«arxiv-2410.20093».counterexampleDecayFun`: smooth function
  `f(p) = (1 + p^2)^{-ε / 2}` (`0 < ε ≤ 1 / 2`) satisfying all hypotheses of Lemma 4.
* `Papers.«arxiv-2410.20093».not_lemma_V_eps_high_order_decay_near_zero`: proof that
  `counterexampleDecayFun ε` is `C^∞`, vanishes at `±∞`, satisfies all derivative decay bounds
  `‖∂^k f(p)‖ ≤ C_k (1 + |p|)^{-k - ε}`, and yet `regularInvFourier (counterexampleDecayFun ε)` is
  unbounded near `r = 0` (having a strictly positive `r^{ε - 1}` lower bound as `r → 0⁺`).

## Source correspondence

Section 4 of `main.tex` (`arXiv:2410.20093v1`):
* Section 4, Lemma 4 (`\label{lemma-V-eps-high-order-decay}`, eq. `(\ref{V-est-super})`, lines
  674–692): `counterexampleDecayFun`, `not_lemma_V_eps_high_order_decay_near_zero`.
-/

public section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped Real

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Papers.arxiv_2410_20093

/-! ### Explicit Near-Zero Counterexample for Lemma 4 -/

/-- Explicit smooth counterexample `f(p) = (1 + p^2)^{-ε / 2}` for Lemma 4 near `r = 0`. -/
noncomputable def counterexampleDecayFun (ε : ℝ) (p : ℝ) : ℂ :=
  ((1 + p ^ 2 : ℝ) ^ (-ε / 2) : ℝ)

/-- Definitional formula for `counterexampleDecayFun`. -/
theorem counterexampleDecayFun_def (ε p : ℝ) :
    counterexampleDecayFun ε p = ((1 + p ^ 2 : ℝ) ^ (-ε / 2) : ℝ) := by rfl

private lemma counterexampleDecayFun_smooth (ε : ℝ) :
    ContDiff ℝ ∞ (counterexampleDecayFun ε) := by
  have hbase : ContDiff ℝ ∞ (fun p : ℝ ↦ (1 + p ^ 2 : ℝ)) := contDiff_const.add (contDiff_id.pow 2)
  have hrpow : ContDiff ℝ ∞ (fun p : ℝ ↦ (1 + p ^ 2 : ℝ) ^ (-ε / 2)) :=
    hbase.rpow_const_of_ne fun p ↦ (by positivity : (1 + p ^ 2 : ℝ) ≠ 0)
  exact Complex.ofRealCLM.contDiff.comp hrpow

private lemma counterexampleDecayFun_tendsto (ε : ℝ) (hε : 0 < ε) :
    Tendsto (counterexampleDecayFun ε) atTop (𝓝 0) ∧
      Tendsto (counterexampleDecayFun ε) atBot (𝓝 0) := by
  have h_le : ∀ p : ℝ, ‖counterexampleDecayFun ε p‖ ≤ 2 ^ ε / (1 + |p|) ^ ε := fun p ↦ by
    rw [counterexampleDecayFun_def, Complex.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hsq : (1 + |p|) ^ 2 ≤ 2 * (1 + p ^ 2) := by
      have := sq_nonneg (|p| - 1)
      nlinarith [sq_abs p]
    have hpow : (1 + |p|) ^ ε ≤ (2 * (1 + p ^ 2)) ^ (ε / 2) := by
      calc (1 + |p|) ^ ε = ((1 + |p|) ^ 2) ^ (ε / 2) := by
            rw [← Real.rpow_natCast (1 + |p|) 2, ← Real.rpow_mul (by positivity)]
            congr 1; ring
        _ ≤ (2 * (1 + p ^ 2)) ^ (ε / 2) :=
            Real.rpow_le_rpow (by positivity) hsq (by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
    have h2 : (2 : ℝ) ^ (ε / 2) ≤ 2 ^ ε :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [show -ε / 2 = -(ε / 2) by ring, Real.rpow_neg (by positivity), le_div_iff₀ (by positivity)]
    calc ((1 + p ^ 2) ^ (ε / 2))⁻¹ * (1 + |p|) ^ ε
        ≤ ((1 + p ^ 2) ^ (ε / 2))⁻¹ * ((2 : ℝ) ^ (ε / 2) * (1 + p ^ 2) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 : ℝ) ^ (ε / 2) := by field_simp [Real.rpow_pos_of_pos (by positivity) _ |>.ne']
      _ ≤ 2 ^ ε := h2
  exact tendsto_of_rpow_decay hε h_le

private lemma exists_poly_iteratedDeriv_counterexample (ε : ℝ) (k : ℕ) :
    ∃ (P : Polynomial ℝ), P.natDegree ≤ k ∧
      ∀ p : ℝ, iteratedDeriv k (fun q : ℝ ↦ (1 + q ^ 2 : ℝ) ^ (-ε / 2)) p =
        P.eval p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - (k : ℝ)) := by
  induction k with
  | zero =>
    refine ⟨1, by simp, fun p ↦ ?_⟩
    simp [iteratedDeriv_zero]
  | succ k ih =>
    obtain ⟨P, hdeg, hP⟩ := ih
    let Q : Polynomial ℝ :=
      Polynomial.derivative P * (1 + Polynomial.X ^ 2) +
        Polynomial.C (-ε - 2 * (k : ℝ)) * Polynomial.X * P
    have hQ_deg : Q.natDegree ≤ k + 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rcases eq_or_ne k 0 with rfl | hk
        · have hP0 : P.natDegree = 0 := Nat.le_zero.mp hdeg
          rw [Polynomial.natDegree_eq_zero] at hP0
          obtain ⟨c, rfl⟩ := hP0
          simp
        · refine (Polynomial.natDegree_mul_le).trans ?_
          have h1 : (Polynomial.derivative P).natDegree ≤ k - 1 :=
            Nat.le_trans (Polynomial.natDegree_derivative_le P) (Nat.sub_le_sub_right hdeg 1)
          have h2 : (1 + Polynomial.X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by
            compute_degree!
          omega
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have h3 : (Polynomial.C (-ε - 2 * (k : ℝ)) * Polynomial.X).natDegree ≤ 1 := by
          compute_degree!
        omega
    refine ⟨Q, hQ_deg, fun p ↦ ?_⟩
    have hfun : iteratedDeriv k (fun q : ℝ ↦ (1 + q ^ 2 : ℝ) ^ (-ε / 2)) =
        fun q : ℝ ↦ P.eval q * (1 + q ^ 2 : ℝ) ^ (-ε / 2 - (k : ℝ)) := funext hP
    rw [iteratedDeriv_succ, hfun]
    have hbase_pos : 0 < 1 + p ^ 2 := by positivity
    have hd_rpow : HasDerivAt (fun q : ℝ ↦ (1 + q ^ 2 : ℝ) ^ (-ε / 2 - (k : ℝ)))
        ((-ε / 2 - (k : ℝ)) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - (k : ℝ) - 1) * (2 * p)) p := by
      have h1 : HasDerivAt (fun q : ℝ ↦ (1 + q ^ 2 : ℝ)) (2 * p) p := by
        simpa using ((hasDerivAt_id p).pow 2).const_add 1
      exact (h1.rpow_const (Or.inl hbase_pos.ne')).congr_deriv (by ring)
    have hd_poly : HasDerivAt (fun q : ℝ ↦ P.eval q) ((Polynomial.derivative P).eval p) p :=
      Polynomial.hasDerivAt P p
    have hd_prod := hd_poly.mul hd_rpow
    change deriv ((fun q : ℝ ↦ P.eval q) *
      (fun q : ℝ ↦ (1 + q ^ 2 : ℝ) ^ (-ε / 2 - (k : ℝ)))) p = _
    rw [hd_prod.deriv]
    have hpow_split : (1 + p ^ 2 : ℝ) ^ (-ε / 2 - (k : ℝ)) =
        (1 + p ^ 2 : ℝ) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - ((k + 1 : ℕ) : ℝ)) := by
      symm
      calc (1 + p ^ 2 : ℝ) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - ((k + 1 : ℕ) : ℝ))
          = (1 + p ^ 2 : ℝ) ^ (1 : ℝ) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - ((k + 1 : ℕ) : ℝ)) := by
            rw [Real.rpow_one]
        _ = (1 + p ^ 2 : ℝ) ^ (-ε / 2 - (k : ℝ)) := by
            rw [← Real.rpow_add hbase_pos]; congr 1; push_cast; ring
    have hexp_eq : -ε / 2 - (k : ℝ) - 1 = -ε / 2 - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp_eq, hpow_split]
    dsimp only [Q]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    ring

private lemma counterexampleDecayFun_deriv_bound (ε : ℝ) (hε₀ : 0 < ε) :
    ∃ C : ℕ → ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p : ℝ,
      ‖iteratedDeriv k (counterexampleDecayFun ε) p‖ ≤ C k / (1 + |p|) ^ ((k : ℝ) + ε) := by
  have hreal_comm (k : ℕ) :
      iteratedDeriv k (counterexampleDecayFun ε) =
        fun p : ℝ ↦ ((iteratedDeriv k (fun q : ℝ ↦ (1 + q ^ 2 : ℝ) ^ (-ε / 2)) p : ℝ) : ℂ) := by
    funext p
    induction k generalizing p with
    | zero => simp [iteratedDeriv_zero, counterexampleDecayFun]
    | succ k ih =>
      have hev : iteratedDeriv k (counterexampleDecayFun ε) =
          fun q : ℝ ↦ ((iteratedDeriv k (fun s : ℝ ↦ (1 + s ^ 2 : ℝ) ^ (-ε / 2)) q : ℝ) : ℂ) :=
        funext ih
      have hcd :
          DifferentiableAt ℝ (iteratedDeriv k (fun s : ℝ ↦ (1 + s ^ 2 : ℝ) ^ (-ε / 2))) p := by
        have hbase : ContDiff ℝ ∞ (fun s : ℝ ↦ (1 + s ^ 2 : ℝ) ^ (-ε / 2)) :=
          (contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne fun q ↦ by positivity
        exact hbase.differentiable_iteratedDeriv k (by exact_mod_cast WithTop.coe_lt_top k) p
      rw [iteratedDeriv_succ, hev, iteratedDeriv_succ, hcd.hasDerivAt.ofReal_comp.deriv]
  have hpoly_bound : ∀ k : ℕ, ∃ B ≥ 0, ∀ p : ℝ,
      ‖iteratedDeriv k (counterexampleDecayFun ε) p‖ ≤ B / (1 + |p|) ^ ((k : ℝ) + ε) := fun k ↦ by
    obtain ⟨P, hdeg, hP⟩ := exists_poly_iteratedDeriv_counterexample ε k
    let M : ℝ := ∑ i ∈ Finset.range (k + 1), |P.coeff i|
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hP_le : ∀ p : ℝ, |P.eval p| ≤ M * (1 + |p|) ^ k := fun p ↦ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
      calc |∑ i ∈ Finset.range (k + 1), P.coeff i * p ^ i|
          ≤ ∑ i ∈ Finset.range (k + 1), |P.coeff i * p ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range (k + 1), |P.coeff i| * |p| ^ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [abs_mul, abs_pow]
        _ ≤ ∑ i ∈ Finset.range (k + 1), |P.coeff i| * (1 + |p|) ^ k := by
            refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact (pow_le_pow_left₀ (abs_nonneg p) (by linarith) i).trans
              (pow_le_pow_right₀ (by linarith [abs_nonneg p])
                (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
        _ = M * (1 + |p|) ^ k := (Finset.sum_mul _ _ _).symm
    let B : ℝ := M * 2 ^ (ε / 2 + (k : ℝ))
    have hB : 0 ≤ B := mul_nonneg hM (by positivity)
    refine ⟨B, hB, fun p ↦ ?_⟩
    rw [hreal_comm k, Complex.norm_real, Real.norm_eq_abs, hP p, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hsq : (1 + |p|) ^ 2 ≤ 2 * (1 + p ^ 2) := by
      have := sq_nonneg (|p| - 1)
      nlinarith [sq_abs p]
    have hden : (1 + p ^ 2 : ℝ) ^ (-ε / 2 - (k : ℝ)) ≤
        2 ^ (ε / 2 + (k : ℝ)) * (1 + |p|) ^ (-ε - 2 * (k : ℝ)) := by
      have hexp_pos : 0 < ε / 2 + (k : ℝ) := by positivity
      have hpow : (1 + |p|) ^ (ε + 2 * (k : ℝ)) ≤
          (2 * (1 + p ^ 2)) ^ (ε / 2 + (k : ℝ)) := by
        calc (1 + |p|) ^ (ε + 2 * (k : ℝ))
            = ((1 + |p|) ^ 2) ^ (ε / 2 + (k : ℝ)) := by
              rw [← Real.rpow_natCast (1 + |p|) 2, ← Real.rpow_mul (by positivity)]
              congr 1; ring
          _ ≤ (2 * (1 + p ^ 2)) ^ (ε / 2 + (k : ℝ)) :=
              Real.rpow_le_rpow (by positivity) hsq hexp_pos.le
      rw [Real.mul_rpow (by positivity) (by positivity)] at hpow
      rw [show -ε / 2 - (k : ℝ) = -(ε / 2 + (k : ℝ)) by ring, Real.rpow_neg (by positivity),
        show -ε - 2 * (k : ℝ) = -(ε + 2 * (k : ℝ)) by ring, Real.rpow_neg (by positivity)]
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have hpos_den : 0 < (1 + |p|) ^ (ε + 2 * (k : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
      calc (1 : ℝ) = ((1 + |p|) ^ (ε + 2 * (k : ℝ))) * ((1 + |p|) ^ (ε + 2 * (k : ℝ)))⁻¹ :=
            (mul_inv_cancel₀ hpos_den.ne').symm
        _ ≤ (2 ^ (ε / 2 + (k : ℝ)) * (1 + p ^ 2) ^ (ε / 2 + (k : ℝ))) *
              ((1 + |p|) ^ (ε + 2 * (k : ℝ)))⁻¹ :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (2 ^ (ε / 2 + (k : ℝ)) * ((1 + |p|) ^ (ε + 2 * (k : ℝ)))⁻¹) *
              (1 + p ^ 2) ^ (ε / 2 + (k : ℝ)) := by ring
    calc |P.eval p| * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - (k : ℝ))
        ≤ (M * (1 + |p|) ^ k) * (2 ^ (ε / 2 + (k : ℝ)) * (1 + |p|) ^ (-ε - 2 * (k : ℝ))) :=
          mul_le_mul (hP_le p) hden (by positivity) (by positivity)
      _ = B * ((1 + |p|) ^ (k : ℝ) * (1 + |p|) ^ (-ε - 2 * (k : ℝ))) := by
          dsimp only [B]; rw [Real.rpow_natCast]; ring
      _ = B / (1 + |p|) ^ ((k : ℝ) + ε) := by
          rw [← Real.rpow_add (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
          congr 2; ring
  choose C _ hCb using hpoly_bound
  exact ⟨C, fun k _ p ↦ hCb k p⟩

private lemma counterexampleDecayFun_re_and_tail {ε : ℝ} (hε₀ : 0 < ε) :
    (∀ p : ℝ, deriv (counterexampleDecayFun ε) p =
      ((-ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1) : ℝ) : ℂ)) ∧
    Integrable (deriv (counterexampleDecayFun ε)) volume ∧
    (∀ r : ℝ, 0 < r →
      (regularInvFourier (counterexampleDecayFun ε) r).re =
        (Real.pi)⁻¹ * (r⁻¹ * ∫ p in Ioi (0 : ℝ),
          Real.sin (p * r) * (ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)))) ∧
    (∀ r : ℝ, 0 < r → r ≤ 1 →
      0 ≤ ∫ p in Ioi (2 * Real.pi / r),
        Real.sin (p * r) * (ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1))) := by
  have hsm := counterexampleDecayFun_smooth ε
  obtain ⟨C, hC⟩ := counterexampleDecayFun_deriv_bound ε hε₀
  have hdf_eq : ∀ p : ℝ, deriv (counterexampleDecayFun ε) p =
      ((-ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1) : ℝ) : ℂ) := fun p ↦ by
    have hd_base : HasDerivAt (fun q : ℝ ↦ (1 + q ^ 2 : ℝ) ^ (-ε / 2))
        ((-ε / 2) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1) * (2 * p)) p := by
      have h1 : HasDerivAt (fun q : ℝ ↦ (1 + q ^ 2 : ℝ)) (2 * p) p := by
        simpa using ((hasDerivAt_id p).pow 2).const_add 1
      exact (h1.rpow_const (Or.inl (by positivity))).congr_deriv (by ring)
    have hdC : HasDerivAt (fun q : ℝ ↦ (((1 + q ^ 2 : ℝ) ^ (-ε / 2) : ℝ) : ℂ))
        (((-ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1) : ℝ) : ℂ)) p := by
      refine hd_base.ofReal_comp.congr_deriv ?_
      push_cast; ring
    rw [show counterexampleDecayFun ε =
        fun q : ℝ ↦ (((1 + q ^ 2 : ℝ) ^ (-ε / 2) : ℝ) : ℂ) from
      funext (counterexampleDecayFun_def ε), hdC.deriv]
  have hdf_int : Integrable (deriv (counterexampleDecayFun ε)) volume :=
    integrable_of_rpow_bound hε₀
      ((hsm.continuous_iteratedDeriv 1 (by simp)).congr
        (fun p ↦ by rw [iteratedDeriv_one])).aestronglyMeasurable
      (fun p ↦ by simpa [iteratedDeriv_one] using hC 1 le_rfl p)
  have hg_odd : ∀ r : ℝ, 0 < r →
      (∫ p : ℝ, Real.sin (p * r) * (ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1))) =
        2 * ∫ p in Ioi (0 : ℝ), Real.sin (p * r) * (ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)) := by
    intro r hr
    let g : ℝ → ℝ := fun p ↦ Real.sin (p * r) * (ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1))
    have hg_cont : Continuous g := by
      have hrpow : Continuous fun p : ℝ ↦ (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1) :=
        (continuous_const.add (continuous_id.pow 2)).rpow_const fun p ↦
          Or.inl (by positivity : (1 + p ^ 2 : ℝ) ≠ 0)
      exact (Real.continuous_sin.comp (continuous_id.mul continuous_const)).mul
        ((continuous_const.mul continuous_id).mul hrpow)
    have hg_int : Integrable g volume := by
      refine hdf_int.norm.mono' hg_cont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
      dsimp only [g]
      rw [hdf_eq p, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        show |ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)| =
          |-ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)| by
          rw [show -ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1) =
            -(ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)) by ring, abs_neg]]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
    have hg_even : ∀ p : ℝ, g (-p) = g p := fun p ↦ by
      dsimp only [g]; rw [neg_mul, Real.sin_neg]; ring
    have hiic : (∫ p in Iic (0 : ℝ), g p) = ∫ p in Ioi (0 : ℝ), g p := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic.symm, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi]
      have h1 : (Iio (0 : ℝ)).indicator g = fun p ↦ (Ioi (0 : ℝ)).indicator g (-p) := by
        funext p; by_cases hp : p < 0
        · rw [indicator_of_mem hp, indicator_of_mem (neg_pos.mpr hp), hg_even]
        · rw [indicator_of_notMem hp, indicator_of_notMem (by simp [not_lt.mp hp])]
      rw [h1, integral_neg_eq_self ((Ioi (0 : ℝ)).indicator g)]
    rw [← integral_add_compl measurableSet_Ioi hg_int, compl_Ioi, hiic]; ring
  have hre_formula : ∀ r : ℝ, 0 < r →
      (regularInvFourier (counterexampleDecayFun ε) r).re =
        (Real.pi)⁻¹ * (r⁻¹ * ∫ p in Ioi (0 : ℝ),
          Real.sin (p * r) * (ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1))) := fun r hr ↦ by
    have hint := integrable_cexp_mul_decay hdf_int r
    have him_int : (∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) *
          deriv (counterexampleDecayFun ε) p).im =
        ∫ p : ℝ, Real.sin (p * r) * (-ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)) := by
      rw [show (∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) *
          deriv (counterexampleDecayFun ε) p).im =
          Complex.imCLM (∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) *
            deriv (counterexampleDecayFun ε) p) from rfl,
        ← Complex.imCLM.integral_comp_comm hint]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only
      rw [Complex.imCLM_apply, hdf_eq p, Complex.mul_im,
        show Complex.I * (p : ℂ) * (r : ℂ) = ((p * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    have hmulI : (regularInvFourier (counterexampleDecayFun ε) r).re =
        (2 * Real.pi)⁻¹ * (r⁻¹ * -(∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) *
          deriv (counterexampleDecayFun ε) p).im) := by
      rw [regularInvFourier_of_ne_zero _ hr.ne', invFourierLine_def,
        show Complex.I / (r : ℂ) = (((r⁻¹ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hmulI, him_int, ← integral_neg, show (fun p : ℝ ↦
        -(Real.sin (p * r) * (-ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)))) =
        fun p : ℝ ↦ Real.sin (p * r) * (ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)) from
      funext fun p ↦ by ring, hg_odd r hr]
    ring
  have hlower_tail : ∀ r : ℝ, 0 < r → r ≤ 1 →
      0 ≤ ∫ p in Ioi (2 * Real.pi / r),
        Real.sin (p * r) * (ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)) := by
    intro r hr hr1
    let Φ : ℝ → ℝ := fun p ↦ ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)
    let Φ' : ℝ → ℝ := fun p ↦
      ε * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 2) * (1 - (1 + ε) * p ^ 2)
    have hΦ_deriv : ∀ p : ℝ, HasDerivAt Φ (Φ' p) p := fun p ↦ by
      have hp : 0 < 1 + p ^ 2 := by positivity
      have hd1 : HasDerivAt (fun q : ℝ ↦ (1 + q ^ 2 : ℝ) ^ (-ε / 2 - 1))
          ((-ε / 2 - 1) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 2) * (2 * p)) p := by
        have h1 : HasDerivAt (fun q : ℝ ↦ (1 + q ^ 2 : ℝ)) (2 * p) p := by
          simpa using ((hasDerivAt_id p).pow 2).const_add 1
        refine (h1.rpow_const (Or.inl hp.ne')).congr_deriv ?_
        rw [show -ε / 2 - 1 - 1 = -ε / 2 - 2 by ring]; ring
      have hd2 := ((hasDerivAt_id p).const_mul ε).mul hd1
      refine hd2.congr_deriv ?_
      have hpow : (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1) =
          (1 + p ^ 2 : ℝ) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 2) := by
        calc (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)
            = (1 + p ^ 2 : ℝ) ^ (1 : ℝ) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 2) := by
              rw [← Real.rpow_add hp]; congr 1; ring
          _ = (1 + p ^ 2 : ℝ) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 2) := by rw [Real.rpow_one]
      dsimp only [Φ, Φ', id]
      rw [hpow]; ring
    have hΦ_le : ∀ p : ℝ, 1 ≤ p → Φ' p ≤ 0 := fun p hp ↦ by
      dsimp only [Φ']
      have hsq : 1 ≤ p ^ 2 := one_le_pow₀ hp
      have hneg : 1 - (1 + ε) * p ^ 2 ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hε₀.le (Real.rpow_nonneg (by positivity) _)) hneg
    have hΦ_tend : Tendsto Φ atTop (𝓝 0) := by
      have h0 : ∀ p : ℝ, ‖(Φ p : ℂ)‖ ≤ C 1 / (1 + |p|) ^ ((1 : ℕ) + ε) := fun p ↦ by
        have h1 := hC 1 le_rfl p
        rw [iteratedDeriv_one, hdf_eq p] at h1
        simpa [Φ, Complex.norm_real, Real.norm_eq_abs, neg_mul] using h1
      have htC := (tendsto_of_rpow_decay (by positivity : 0 < (1 : ℕ) + ε) h0).1
      exact (Complex.continuous_re.continuousAt.tendsto.comp htC).congr fun p ↦ rfl
    have ha : 1 ≤ 2 * Real.pi / r :=
      (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ 2 * Real.pi).trans
        (le_div_self (by positivity) hr hr1)
    have hΦ'_neg : IntegrableOn (fun p ↦ -Φ' p) (Ioi (2 * Real.pi / r)) volume := by
      have hpos_r : (0 : ℝ) < 1 + (2 * Real.pi / r) ^ 2 := by positivity
      have hcont : ContinuousAt (fun p ↦ -Φ p) (2 * Real.pi / r) :=
        ((continuousAt_id.const_mul ε).mul
          (((continuousAt_const.add (continuousAt_id.pow 2)).rpow_const
            (Or.inl hpos_r.ne')))).neg
      exact integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt
        (fun p _ ↦ (hΦ_deriv p).neg) (fun p hp ↦ neg_nonneg.mpr (hΦ_le p (ha.trans hp.le)))
        (by simpa using hΦ_tend.neg)
    have hΦ'_int : IntegrableOn Φ' (Ioi (2 * Real.pi / r)) volume := by
      simpa using hΦ'_neg.neg
    have h_sin_int :
        IntegrableOn (fun p ↦ Real.sin (p * r) * Φ p) (Ioi (2 * Real.pi / r)) volume := by
      have h1 : Integrable (fun p : ℝ ↦ Real.sin (p * r) * Φ p) volume := by
        refine hdf_int.norm.mono'
          ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).mul
            ((continuous_const.mul continuous_id).mul
              ((continuous_const.add (continuous_id.pow 2)).rpow_const
                fun p : ℝ ↦ Or.inl (by positivity : (1 + p ^ 2 : ℝ) ≠ 0)))).aestronglyMeasurable
          (.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, hdf_eq p, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans_eq ?_
        rw [show -ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1) = -(Φ p) by dsimp only [Φ]; ring,
          abs_neg]
      exact h1.integrableOn
    have h_cos_int :
        IntegrableOn (fun p ↦ Real.cos (p * r) * Φ' p) (Ioi (2 * Real.pi / r)) volume :=
      hΦ'_int.norm.mono'
        ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable.mul
          hΦ'_int.1)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun p _ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
    have h_ibp_R : ∀ R : ℝ, 2 * Real.pi / r ≤ R →
        (∫ p in (2 * Real.pi / r)..R, Real.sin (p * r) * Φ p) =
          r⁻¹ * Φ (2 * Real.pi / r) - (Real.cos (R * r) / r) * Φ R +
            r⁻¹ * ∫ p in (2 * Real.pi / r)..R, Real.cos (p * r) * Φ' p := fun R hR ↦ by
      let ant : ℝ → ℝ := fun p ↦ -(Real.cos (p * r) / r) * Φ p
      have hant_d : ∀ p : ℝ, HasDerivAt ant
          (Real.sin (p * r) * Φ p - (Real.cos (p * r) / r) * Φ' p) p := fun p ↦ by
        have hd_cos : HasDerivAt (fun q : ℝ ↦ -(Real.cos (q * r) / r)) (Real.sin (p * r)) p := by
          have hd1 := ((hasDerivAt_id p).mul_const r).cos
          refine ((hd1.div_const r).neg).congr_deriv ?_
          dsimp only [id]; field_simp [hr.ne']
        have hmul := hd_cos.mul (hΦ_deriv p)
        exact hmul.congr_deriv (by ring)
      have hi1 : IntervalIntegrable (fun p ↦ Real.sin (p * r) * Φ p) volume
          (2 * Real.pi / r) R :=
        ⟨h_sin_int.mono_set Ioc_subset_Ioi_self,
          by rw [Set.Ioc_eq_empty (not_lt.mpr hR)]; exact integrableOn_empty⟩
      have hi2 : IntervalIntegrable (fun p ↦ (Real.cos (p * r) / r) * Φ' p) volume
          (2 * Real.pi / r) R := by
        have h1 : IntegrableOn (fun p ↦ r⁻¹ * (Real.cos (p * r) * Φ' p))
            (Ioi (2 * Real.pi / r)) volume := h_cos_int.const_mul r⁻¹
        have h2 : IntegrableOn (fun p ↦ (Real.cos (p * r) / r) * Φ' p)
            (Ioi (2 * Real.pi / r)) volume :=
          h1.congr_fun (fun p _ ↦ by ring) measurableSet_Ioi
        exact ⟨h2.mono_set Ioc_subset_Ioi_self,
          by rw [Set.Ioc_eq_empty (not_lt.mpr hR)]; exact integrableOn_empty⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ ↦ hant_d p) (hi1.sub hi2)
      rw [intervalIntegral.integral_sub hi1 hi2] at hftc
      have hcos_2pi : Real.cos (2 * Real.pi / r * r) = 1 := by
        rw [div_mul_cancel₀ _ hr.ne', Real.cos_two_pi]
      have h_pull : (∫ p in (2 * Real.pi / r)..R, (Real.cos (p * r) / r) * Φ' p) =
          r⁻¹ * ∫ p in (2 * Real.pi / r)..R, Real.cos (p * r) * Φ' p := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun p _ ↦ ?_; ring
      dsimp only [ant] at hftc
      rw [hcos_2pi, h_pull, show -(1 / r) = -r⁻¹ by ring] at hftc
      have hterm2 : -(Real.cos (R * r) / r) * Φ R = -((Real.cos (R * r) / r) * Φ R) := by ring
      linarith
    have h_tend_sin : Tendsto (fun R : ℝ ↦ ∫ p in (2 * Real.pi / r)..R, Real.sin (p * r) * Φ p)
        atTop (𝓝 (∫ p in Ioi (2 * Real.pi / r), Real.sin (p * r) * Φ p)) :=
      intervalIntegral_tendsto_integral_Ioi (2 * Real.pi / r) h_sin_int tendsto_id
    have h_tend_cos : Tendsto (fun R : ℝ ↦ ∫ p in (2 * Real.pi / r)..R, Real.cos (p * r) * Φ' p)
        atTop (𝓝 (∫ p in Ioi (2 * Real.pi / r), Real.cos (p * r) * Φ' p)) :=
      intervalIntegral_tendsto_integral_Ioi (2 * Real.pi / r) h_cos_int tendsto_id
    have h_tend_bdy : Tendsto (fun R : ℝ ↦ (Real.cos (R * r) / r) * Φ R) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun R ↦ ?_) (by simpa using (hΦ_tend.norm.const_mul r⁻¹))
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hr,
        show |Real.cos (R * r)| / r * |Φ R| = r⁻¹ * (|Real.cos (R * r)| * |Φ R|) by ring]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)) (by positivity)
    have h_tend_rhs : Tendsto (fun R : ℝ ↦
        r⁻¹ * Φ (2 * Real.pi / r) - (Real.cos (R * r) / r) * Φ R +
          r⁻¹ * ∫ p in (2 * Real.pi / r)..R, Real.cos (p * r) * Φ' p)
        atTop (𝓝 (r⁻¹ * Φ (2 * Real.pi / r) - 0 +
          r⁻¹ * ∫ p in Ioi (2 * Real.pi / r), Real.cos (p * r) * Φ' p)) :=
      ((tendsto_const_nhds.sub h_tend_bdy).add (tendsto_const_nhds.mul h_tend_cos))
    have h_ibp_lim : (∫ p in Ioi (2 * Real.pi / r), Real.sin (p * r) * Φ p) =
        r⁻¹ * Φ (2 * Real.pi / r) +
          r⁻¹ * ∫ p in Ioi (2 * Real.pi / r), Real.cos (p * r) * Φ' p := by
      have h1 := tendsto_nhds_unique h_tend_sin (h_tend_rhs.congr'
        (eventually_atTop.mpr ⟨2 * Real.pi / r, fun R hR ↦ (h_ibp_R R hR).symm⟩))
      linarith
    have h_abs_cos :
        |∫ p in Ioi (2 * Real.pi / r), Real.cos (p * r) * Φ' p| ≤ Φ (2 * Real.pi / r) := by
      have hle1 : |∫ p in Ioi (2 * Real.pi / r), Real.cos (p * r) * Φ' p| ≤
          ∫ p in Ioi (2 * Real.pi / r), |Real.cos (p * r) * Φ' p| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun p ↦ Real.cos (p * r) * Φ' p) (μ := volume.restrict (Ioi (2 * Real.pi / r)))
      have hle2 : (∫ p in Ioi (2 * Real.pi / r), |Real.cos (p * r) * Φ' p|) ≤
          ∫ p in Ioi (2 * Real.pi / r), -Φ' p := by
        refine setIntegral_mono_on (h_cos_int.norm) hΦ'_neg measurableSet_Ioi fun p hp ↦ ?_
        rw [abs_mul, abs_of_nonpos (hΦ_le p (ha.trans hp.le))]
        exact mul_le_of_le_one_left (neg_nonneg.mpr (hΦ_le p (ha.trans hp.le)))
          (Real.abs_cos_le_one _)
      have h_ftc_neg : (∫ p in Ioi (2 * Real.pi / r), -Φ' p) = Φ (2 * Real.pi / r) := by
        have ht : Tendsto (fun R : ℝ ↦ ∫ p in (2 * Real.pi / r)..R, -Φ' p)
            atTop (𝓝 (∫ p in Ioi (2 * Real.pi / r), -Φ' p)) :=
          intervalIntegral_tendsto_integral_Ioi (2 * Real.pi / r) hΦ'_neg tendsto_id
        have h_eval : ∀ R : ℝ, 2 * Real.pi / r ≤ R →
            (∫ p in (2 * Real.pi / r)..R, -Φ' p) = Φ (2 * Real.pi / r) - Φ R := fun R hR ↦ by
          have hi : IntervalIntegrable (fun p ↦ -Φ' p) volume (2 * Real.pi / r) R :=
            ⟨hΦ'_neg.mono_set Ioc_subset_Ioi_self,
              by rw [Set.Ioc_eq_empty (not_lt.mpr hR)]; exact integrableOn_empty⟩
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun p _ ↦ (hΦ_deriv p).neg) hi
          simp only [Pi.neg_apply] at hftc
          linarith
        have h_lim2 : Tendsto (fun R : ℝ ↦ Φ (2 * Real.pi / r) - Φ R) atTop
            (𝓝 (Φ (2 * Real.pi / r) - 0)) := tendsto_const_nhds.sub hΦ_tend
        have h_eq := tendsto_nhds_unique ht (h_lim2.congr'
          (eventually_atTop.mpr ⟨2 * Real.pi / r, fun R hR ↦ (h_eval R hR).symm⟩))
        linarith
      exact (hle1.trans hle2).trans_eq h_ftc_neg
    rw [h_ibp_lim]
    have hge : -(Φ (2 * Real.pi / r)) ≤ ∫ p in Ioi (2 * Real.pi / r), Real.cos (p * r) * Φ' p :=
      (abs_le.mp h_abs_cos).1
    nlinarith [inv_nonneg.mpr hr.le]
  exact ⟨hdf_eq, hdf_int, hre_formula, hlower_tail⟩

/-- Positive lower bound on `r^{1 - ε} ‖regularInvFourier (counterexampleDecayFun ε) r‖` as
`r → 0⁺`, proving the Lemma 4 statement `|V(r)| ≤ C |r|^{-0}` cannot hold near `0`. -/
theorem not_lemma_V_eps_high_order_decay_near_zero {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    ContDiff ℝ ∞ (counterexampleDecayFun ε) ∧
      Tendsto (counterexampleDecayFun ε) atTop (𝓝 0) ∧
      Tendsto (counterexampleDecayFun ε) atBot (𝓝 0) ∧
      (∃ C : ℕ → ℝ, ∀ k : ℕ, 1 ≤ k → ∀ p : ℝ,
        ‖iteratedDeriv k (counterexampleDecayFun ε) p‖ ≤ C k / (1 + |p|) ^ ((k : ℝ) + ε)) ∧
      ¬ ∃ D ≥ 0, ∀ r : ℝ, r ≠ 0 → ‖regularInvFourier (counterexampleDecayFun ε) r‖ ≤ D := by
  have hsm := counterexampleDecayFun_smooth ε
  obtain ⟨htop, hbot⟩ := counterexampleDecayFun_tendsto ε hε₀
  obtain ⟨C, hC⟩ := counterexampleDecayFun_deriv_bound ε hε₀
  obtain ⟨hdf_eq, hdf_int, hre_formula, hlower_tail⟩ := counterexampleDecayFun_re_and_tail hε₀
  refine ⟨hsm, htop, hbot, ⟨C, hC⟩, ?_⟩
  rintro ⟨D, _, hDb⟩
  have hmain_lb : ∃ c0 > 0, ∃ r0 > 0, ∀ r : ℝ, 0 < r → r ≤ r0 →
      c0 * r ^ (ε - 1) ≤ (regularInvFourier (counterexampleDecayFun ε) r).re := by
    let c_base : ℝ := ε * (1 - (2 : ℝ) ^ (-ε / 2)) * (2 / Real.pi) * (2 : ℝ) ^ (-ε / 2 - 1)
    let c_low : ℝ := (1 - (2 : ℝ) ^ (-ε / 2)) * (2 / Real.pi) * (2 : ℝ) ^ (-ε / 2 - 1) *
      (1 - (2 / Real.pi) ^ ε)
    have h2pi_lt1 : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    have hc_low : 0 < c_low := by
      have h2pow_lt1 : (2 : ℝ) ^ (-ε / 2) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hpow_lt1 : (2 / Real.pi) ^ ε < 1 :=
        Real.rpow_lt_one (by positivity) h2pi_lt1 hε₀
      have hsub1 : 0 < 1 - (2 : ℝ) ^ (-ε / 2) := sub_pos.mpr h2pow_lt1
      have hsub2 : 0 < 1 - (2 / Real.pi) ^ ε := sub_pos.mpr hpow_lt1
      positivity
    let c0 : ℝ := (Real.pi)⁻¹ * (c_low / 2)
    let r0 : ℝ := min 1 (c_low / 2)
    refine ⟨c0, by positivity, r0, by positivity, fun r hr hr0 ↦ ?_⟩
    have hr1 : r ≤ 1 := hr0.trans (min_le_left _ _)
    have hr_clow : r ≤ c_low / 2 := hr0.trans (min_le_right _ _)
    rw [hre_formula r hr]
    let Φ : ℝ → ℝ := fun p ↦ ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)
    let g : ℝ → ℝ := fun p ↦ Real.sin (p * r) * Φ p
    have hΦ_cont : Continuous Φ :=
      (continuous_const.mul continuous_id).mul
        ((continuous_const.add (continuous_id.pow 2)).rpow_const
          fun p : ℝ ↦ Or.inl (by positivity : (1 + p ^ 2 : ℝ) ≠ 0))
    have hg_cont : Continuous g :=
      (Real.continuous_sin.comp (continuous_id.mul continuous_const)).mul hΦ_cont
    have hg_int : Integrable g volume := by
      refine (Integrable.norm hdf_int).mono' hg_cont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
      dsimp only [g, Φ]
      rw [Real.norm_eq_abs, hdf_eq p, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans_eq ?_
      rw [show -ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1) =
        -(ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)) by ring, abs_neg]
    have hsplit : (∫ p in Ioi (0 : ℝ), g p) =
        (∫ p in Ioc 0 (2 * Real.pi / r), g p) + ∫ p in Ioi (2 * Real.pi / r), g p := by
      have h2pi_r : 0 < 2 * Real.pi / r := div_pos (by positivity) hr
      rw [← Ioc_union_Ioi_eq_Ioi h2pi_r.le, setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn]
    have hperiod_eq : (∫ p in Ioc 0 (2 * Real.pi / r), g p) =
        ∫ u in Ioc 0 (Real.pi / r), Real.sin (u * r) * (Φ u - Φ (u + Real.pi / r)) := by
      have hpi_r : 0 < Real.pi / r := div_pos Real.pi_pos hr
      have h2pi_eq : 2 * Real.pi / r = Real.pi / r + Real.pi / r := by ring
      have hsplit1 : (∫ p in Ioc 0 (2 * Real.pi / r), g p) =
          (∫ p in Ioc 0 (Real.pi / r), g p) +
            ∫ p in Ioc (Real.pi / r) (2 * Real.pi / r), g p := by
        rw [h2pi_eq, ← Ioc_union_Ioc_eq_Ioc hpi_r.le (by linarith),
          setIntegral_union (disjoint_iff_inter_eq_empty.mpr
            (by ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false,
              iff_false, not_and, and_imp]; intros; linarith))
            measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn]
      have hshift : (∫ p in Ioc (Real.pi / r) (2 * Real.pi / r), g p) =
          ∫ u in Ioc 0 (Real.pi / r), g (u + Real.pi / r) := by
        have h_ind_eq : (Ioc (Real.pi / r) (2 * Real.pi / r)).indicator g =
            fun p : ℝ ↦ (Ioc 0 (Real.pi / r)).indicator (fun u ↦ g (u + Real.pi / r))
              (p - Real.pi / r) := by
          ext p
          simp only [Set.indicator_apply, Set.mem_Ioc]
          split_ifs with h1 h2 h2
          · rw [sub_add_cancel]
          · exfalso; apply h2; exact ⟨by linarith [h1.1], by linarith [h1.2, h2pi_eq]⟩
          · exfalso; apply h1; exact ⟨by linarith [h2.1], by linarith [h2.2, h2pi_eq]⟩
          · rfl
        rw [← integral_indicator measurableSet_Ioc, h_ind_eq,
          integral_sub_right_eq_self
            (fun u : ℝ ↦ (Ioc 0 (Real.pi / r)).indicator (fun t ↦ g (t + Real.pi / r)) u)
            (Real.pi / r),
          integral_indicator measurableSet_Ioc]
      rw [hsplit1, hshift,
        ← integral_add hg_int.integrableOn (hg_int.comp_add_right (Real.pi / r)).integrableOn]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      dsimp only [Pi.add_apply, g]
      rw [show (u + Real.pi / r) * r = u * r + Real.pi by rw [add_mul, div_mul_cancel₀ _ hr.ne'],
        Real.sin_add_pi]; ring
    have hΦ_anti : AntitoneOn Φ (Ici 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 1) hΦ_cont.continuousOn
        (fun p _ ↦ ?_) fun p hp ↦ ?_
      · have hp_pos : 0 < 1 + p ^ 2 := by positivity
        have hd1 : HasDerivAt (fun q : ℝ ↦ (1 + q ^ 2 : ℝ) ^ (-ε / 2 - 1))
            ((-ε / 2 - 1) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 2) * (2 * p)) p := by
          have h1 : HasDerivAt (fun q : ℝ ↦ (1 + q ^ 2 : ℝ)) (2 * p) p := by
            simpa using ((hasDerivAt_id p).pow 2).const_add 1
          exact (h1.rpow_const (Or.inl hp_pos.ne')).congr_deriv (by ring)
        have hd2 := (((hasDerivAt_id p).const_mul ε).mul hd1).congr_of_eventuallyEq
          (f := Φ) (.of_forall fun _ ↦ rfl)
        exact hd2.differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hp
        have hp_pos : 0 < 1 + p ^ 2 := by positivity
        have hd1 : HasDerivAt (fun q : ℝ ↦ (1 + q ^ 2 : ℝ) ^ (-ε / 2 - 1))
            ((-ε / 2 - 1) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 2) * (2 * p)) p := by
          have h1 : HasDerivAt (fun q : ℝ ↦ (1 + q ^ 2 : ℝ)) (2 * p) p := by
            simpa using ((hasDerivAt_id p).pow 2).const_add 1
          exact (h1.rpow_const (Or.inl hp_pos.ne')).congr_deriv (by ring)
        have hd2 := (((hasDerivAt_id p).const_mul ε).mul hd1).congr_of_eventuallyEq
          (f := Φ) (.of_forall fun _ ↦ rfl)
        have hpow : (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1) =
            (1 + p ^ 2 : ℝ) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 2) := by
          calc (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)
              = (1 + p ^ 2 : ℝ) ^ (1 : ℝ) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 2) := by
                rw [← Real.rpow_add hp_pos]; congr 1; ring
            _ = (1 + p ^ 2 : ℝ) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 2) := by rw [Real.rpow_one]
        rw [hd2.deriv]
        have hsq : 1 ≤ p ^ 2 := one_le_pow₀ hp.le
        have hneg : 1 - (1 + ε) * p ^ 2 ≤ 0 := by nlinarith
        have heq : ε * 1 * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1) +
            ε * id p * ((-ε / 2 - 1) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 2) * (2 * p)) =
            ε * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 2) * (1 - (1 + ε) * p ^ 2) := by
          simp only [id_eq, mul_one]; rw [hpow]; ring
        rw [heq]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hε₀.le (Real.rpow_nonneg (by positivity) _)) hneg
    have h_int_diff : Integrable (fun u : ℝ ↦ Real.sin (u * r) * (Φ u - Φ (u + Real.pi / r)))
        volume := by
      have h1 : Integrable g volume := hg_int
      have h2 : Integrable (fun u : ℝ ↦ Real.sin (u * r) * Φ (u + Real.pi / r)) volume := by
        refine ((Integrable.norm hdf_int).comp_add_right (Real.pi / r)).mono'
          ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).mul
            (hΦ_cont.comp (continuous_id.add continuous_const))).aestronglyMeasurable
          (.of_forall fun u ↦ ?_)
        rw [Real.norm_eq_abs, hdf_eq (u + Real.pi / r), Complex.norm_real, Real.norm_eq_abs,
          abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans_eq ?_
        rw [show -ε * (u + Real.pi / r) * (1 + (u + Real.pi / r) ^ 2 : ℝ) ^ (-ε / 2 - 1) =
          -(Φ (u + Real.pi / r)) by dsimp only [Φ]; ring, abs_neg]
      exact (h1.sub h2).congr (.of_forall fun u ↦ by dsimp only [Pi.sub_apply, g]; ring)
    have hpi_r_ge1 : 1 ≤ Real.pi / r :=
      (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ Real.pi).trans (le_div_self (by positivity) hr hr1)
    have hsplit_01 : (∫ u in Ioc 0 (Real.pi / r), Real.sin (u * r) * (Φ u - Φ (u + Real.pi / r))) =
        (∫ u in Ioc (0 : ℝ) 1, Real.sin (u * r) * (Φ u - Φ (u + Real.pi / r))) +
          ∫ u in Ioc 1 (Real.pi / r), Real.sin (u * r) * (Φ u - Φ (u + Real.pi / r)) := by
      rw [← Ioc_union_Ioc_eq_Ioc zero_le_one hpi_r_ge1,
        setIntegral_union (disjoint_iff_inter_eq_empty.mpr
          (by ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false,
            iff_false, not_and, and_imp]; intros; linarith))
          measurableSet_Ioc h_int_diff.integrableOn h_int_diff.integrableOn]
    have h_01_ge : -(r ^ (1 + ε)) ≤
        ∫ u in Ioc (0 : ℝ) 1, Real.sin (u * r) * (Φ u - Φ (u + Real.pi / r)) := by
      have h_le : (∫ u in Ioc (0 : ℝ) 1, Real.sin (u * r) * (Φ (u + Real.pi / r) - Φ u)) ≤
          ∫ u in Ioc (0 : ℝ) 1, r ^ (1 + ε) := by
        refine setIntegral_mono_on
          ((h_int_diff.neg).integrableOn.congr_fun (fun u _ ↦ by dsimp; ring) measurableSet_Ioc)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu ↦ ?_
        have hu0 : 0 ≤ u := hu.1.le
        have hu1 : u ≤ 1 := hu.2
        have hsin_nn : 0 ≤ Real.sin (u * r) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hu0 hr.le)
            (by nlinarith [Real.two_le_pi])
        have hΦu_nn : 0 ≤ Φ u :=
          mul_nonneg (mul_nonneg hε₀.le hu0) (Real.rpow_nonneg (by positivity) _)
        have hΦ_shift : Φ (u + Real.pi / r) ≤ Φ (Real.pi / r) :=
          hΦ_anti hpi_r_ge1 (le_add_of_nonneg_of_le hu0 hpi_r_ge1) (le_add_of_nonneg_left hu0)
        have hΦ_pi_le : Φ (Real.pi / r) ≤ r ^ (1 + ε) := by
          dsimp only [Φ]
          have hpi_pos : 0 < Real.pi / r := div_pos Real.pi_pos hr
          have h1_le : (Real.pi / r) ^ (2 : ℕ) ≤ 1 + (Real.pi / r) ^ 2 := by linarith
          have hrpow_le : (1 + (Real.pi / r) ^ 2 : ℝ) ^ (-ε / 2 - 1) ≤
              (Real.pi / r) ^ (-ε - 2) := by
            have hneg : ε / 2 + 1 > 0 := by positivity
            have hle_p : ((Real.pi / r) ^ (2 : ℕ)) ^ (ε / 2 + 1) ≤
                (1 + (Real.pi / r) ^ 2 : ℝ) ^ (ε / 2 + 1) :=
              Real.rpow_le_rpow (by positivity) h1_le hneg.le
            have hp2 : ((Real.pi / r) ^ (2 : ℕ)) ^ (ε / 2 + 1) = (Real.pi / r) ^ (ε + 2) := by
              rw [← Real.rpow_natCast (Real.pi / r) 2, ← Real.rpow_mul hpi_pos.le]
              congr 1; ring
            rw [hp2] at hle_p
            rw [show -ε / 2 - 1 = -(ε / 2 + 1) by ring, Real.rpow_neg (by positivity),
              show -ε - 2 = -(ε + 2) by ring, Real.rpow_neg hpi_pos.le,
              inv_le_inv₀ (by positivity) (by positivity)]
            exact hle_p
          calc ε * (Real.pi / r) * (1 + (Real.pi / r) ^ 2 : ℝ) ^ (-ε / 2 - 1)
              ≤ 1 * (Real.pi / r) * (Real.pi / r) ^ (-ε - 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hpi_pos.le) hrpow_le
                  (Real.rpow_nonneg (by positivity) _) (by positivity)
            _ = (Real.pi / r) ^ (-1 - ε) := by
                rw [one_mul, show (-1 - ε : ℝ) = 1 + (-ε - 2) by ring, Real.rpow_add hpi_pos,
                  Real.rpow_one]
            _ = (Real.pi) ^ (-1 - ε) * r ^ (1 + ε) := by
                rw [div_eq_mul_inv, Real.mul_rpow Real.pi_pos.le (inv_nonneg.mpr hr.le),
                  Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
                congr 2; ring
            _ ≤ 1 * r ^ (1 + ε) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
                exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi])
                  (by linarith)
            _ = r ^ (1 + ε) := one_mul _
        calc Real.sin (u * r) * (Φ (u + Real.pi / r) - Φ u)
            ≤ Real.sin (u * r) * Φ (u + Real.pi / r) :=
              mul_le_mul_of_nonneg_left (by linarith) hsin_nn
          _ ≤ 1 * Φ (Real.pi / r) :=
              mul_le_mul (Real.sin_le_one _) hΦ_shift
                (mul_nonneg (mul_nonneg hε₀.le (by linarith)) (Real.rpow_nonneg (by positivity) _))
                zero_le_one
          _ ≤ r ^ (1 + ε) := by linarith
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, one_smul] at h_le
      have hneg_eq : (∫ u in Ioc (0 : ℝ) 1, Real.sin (u * r) * (Φ (u + Real.pi / r) - Φ u)) =
          -(∫ u in Ioc (0 : ℝ) 1, Real.sin (u * r) * (Φ u - Φ (u + Real.pi / r))) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by ring
      linarith
    have h_sub_Ioc : Ioc (r⁻¹) (Real.pi / (2 * r)) ⊆ Ioc 1 (Real.pi / r) := by
      intro p ⟨hp1, hp2⟩
      exact ⟨(one_le_inv₀ hr |>.mpr hr1).trans_lt hp1,
        hp2.trans (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith))⟩
    have h_nonneg_Ioc1 : ∀ p ∈ Ioc 1 (Real.pi / r),
        0 ≤ Real.sin (p * r) * (Φ p - Φ (p + Real.pi / r)) := fun p ⟨hp1, hpr⟩ ↦ by
      have hpr1 : 0 ≤ p * r := mul_nonneg (by linarith) hr.le
      have hpr2 : p * r ≤ Real.pi := (mul_le_mul_of_nonneg_right hpr hr.le).trans_eq
        (div_mul_cancel₀ _ hr.ne')
      have hpi_r_pos : 0 < Real.pi / r := div_pos Real.pi_pos hr
      have hΦ_ge : Φ (p + Real.pi / r) ≤ Φ p :=
        hΦ_anti hp1.le (le_add_of_le_of_nonneg hp1.le hpi_r_pos.le)
          (le_add_of_nonneg_right hpi_r_pos.le)
      exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpr1 hpr2) (sub_nonneg.mpr hΦ_ge)
    have h_sub_le : (∫ p in Ioc (r⁻¹) (Real.pi / (2 * r)),
          Real.sin (p * r) * (Φ p - Φ (p + Real.pi / r))) ≤
        ∫ p in Ioc 1 (Real.pi / r), Real.sin (p * r) * (Φ p - Φ (p + Real.pi / r)) :=
      setIntegral_mono_set h_int_diff.integrableOn (ae_restrict_of_forall_mem measurableSet_Ioc
        h_nonneg_Ioc1) h_sub_Ioc.eventuallySubset
    have h_ab : r⁻¹ ≤ Real.pi / (2 * r) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hr (by positivity)]
      nlinarith [Real.two_le_pi]
    have h_notMem0 : (0 : ℝ) ∉ Set.uIcc r⁻¹ (Real.pi / (2 * r)) := fun h0 ↦ by
      rw [Set.uIcc_of_le h_ab] at h0
      linarith [inv_pos.mpr hr, h0.1]
    have h_low_fun : (∫ p in Ioc (r⁻¹) (Real.pi / (2 * r)),
          c_base * p ^ (-1 - ε)) ≤
        ∫ p in Ioc (r⁻¹) (Real.pi / (2 * r)),
          Real.sin (p * r) * (Φ p - Φ (p + Real.pi / r)) := by
      have h_int_lhs : IntegrableOn
          (fun p : ℝ ↦ c_base * p ^ (-1 - ε))
          (Ioc (r⁻¹) (Real.pi / (2 * r))) volume :=
        ((intervalIntegral.intervalIntegrable_rpow (Or.inr h_notMem0) :
          IntervalIntegrable (fun p : ℝ ↦ p ^ (-1 - ε)) volume (r⁻¹) (Real.pi / (2 * r))).const_mul
            _).1
      refine setIntegral_mono_on h_int_lhs h_int_diff.integrableOn measurableSet_Ioc fun p hp ↦ ?_
      have hp_ge1 : 1 ≤ p := (one_le_inv₀ hr |>.mpr hr1).trans hp.1.le
      have hp_pos : 0 < p := by linarith
      have hpr_pos : 0 ≤ p * r := by positivity
      have hpr_le : p * r ≤ Real.pi / 2 := by
        calc p * r ≤ (Real.pi / (2 * r)) * r := mul_le_mul_of_nonneg_right hp.2 hr.le
          _ = Real.pi / 2 := by field_simp [hr.ne']
      have hsin : 2 / Real.pi ≤ Real.sin (p * r) := by
        have h1 : 1 ≤ p * r := by
          calc (1 : ℝ) = r⁻¹ * r := (inv_mul_cancel₀ hr.ne').symm
            _ ≤ p * r := mul_le_mul_of_nonneg_right hp.1.le hr.le
        exact (le_mul_of_one_le_right (by positivity) h1).trans (Real.mul_le_sin hpr_pos hpr_le)
      have h2p_le : 2 * p ≤ p + Real.pi / r := by
        have h1 : p ≤ Real.pi / r :=
          hp.2.trans (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith))
        linarith
      have hΦ_2p : Φ (2 * p) ≤ (2 : ℝ) ^ (-ε / 2) * Φ p := by
        dsimp only [Φ]
        have hsq2 : 2 * (1 + p ^ 2) ≤ 1 + (2 * p) ^ 2 := by nlinarith [one_le_pow₀ (n := 2) hp_ge1]
        have hneg : ε / 2 + 1 > 0 := by positivity
        have hle_pos : (2 * (1 + p ^ 2 : ℝ)) ^ (ε / 2 + 1) ≤
            (1 + (2 * p) ^ 2 : ℝ) ^ (ε / 2 + 1) :=
          Real.rpow_le_rpow (by positivity) hsq2 hneg.le
        rw [Real.mul_rpow (by positivity) (by positivity)] at hle_pos
        have hrpow_2p : (1 + (2 * p) ^ 2 : ℝ) ^ (-ε / 2 - 1) ≤
            (2 : ℝ) ^ (-ε / 2 - 1) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1) := by
          rw [show -ε / 2 - 1 = -(ε / 2 + 1) by ring, Real.rpow_neg (by positivity),
            Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← mul_inv,
            inv_le_inv₀ (by positivity) (by positivity)]
          exact hle_pos
        have h2pow_eq : (2 : ℝ) * (2 : ℝ) ^ (-ε / 2 - 1) = (2 : ℝ) ^ (-ε / 2) := by
          calc (2 : ℝ) * (2 : ℝ) ^ (-ε / 2 - 1)
              = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-ε / 2 - 1) := by rw [Real.rpow_one]
            _ = (2 : ℝ) ^ (1 + (-ε / 2 - 1)) :=
                (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
            _ = (2 : ℝ) ^ (-ε / 2) := by congr 1; ring
        calc ε * (2 * p) * (1 + (2 * p) ^ 2 : ℝ) ^ (-ε / 2 - 1)
            ≤ ε * (2 * p) * ((2 : ℝ) ^ (-ε / 2 - 1) * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)) :=
              mul_le_mul_of_nonneg_left hrpow_2p (by positivity)
          _ = ((2 : ℝ) * (2 : ℝ) ^ (-ε / 2 - 1)) * (ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)) := by
              ring
          _ = (2 : ℝ) ^ (-ε / 2) * (ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)) := by
              rw [h2pow_eq]
      have hΦ_diff : (1 - (2 : ℝ) ^ (-ε / 2)) * Φ p ≤ Φ p - Φ (p + Real.pi / r) := by
        have h1_2p : 1 ≤ 2 * p := by linarith
        have hanti := hΦ_anti h1_2p (h1_2p.trans h2p_le) h2p_le
        have h1 : Φ (p + Real.pi / r) ≤ (2 : ℝ) ^ (-ε / 2) * Φ p := hanti.trans hΦ_2p
        linarith [show (1 - (2 : ℝ) ^ (-ε / 2)) * Φ p = Φ p - (2 : ℝ) ^ (-ε / 2) * Φ p by ring]
      have h1p2 : 1 + p ^ 2 ≤ 2 * p ^ 2 := by nlinarith [one_le_pow₀ (n := 2) hp_ge1]
      have hrpow_lb : (2 : ℝ) ^ (-ε / 2 - 1) * p ^ (-ε - 2) ≤ (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1) := by
        have hneg : ε / 2 + 1 > 0 := by positivity
        have hle_pos : (1 + p ^ 2 : ℝ) ^ (ε / 2 + 1) ≤ (2 * p ^ 2 : ℝ) ^ (ε / 2 + 1) :=
          Real.rpow_le_rpow (by positivity) h1p2 hneg.le
        rw [Real.mul_rpow (by positivity) (by positivity)] at hle_pos
        have hp2_eq : (p ^ (2 : ℕ) : ℝ) ^ (ε / 2 + 1) = p ^ (ε + 2) := by
          rw [← Real.rpow_natCast p 2, ← Real.rpow_mul hp_pos.le]
          congr 1; ring
        rw [hp2_eq] at hle_pos
        rw [show -ε / 2 - 1 = -(ε / 2 + 1) by ring, Real.rpow_neg (by positivity),
          Real.rpow_neg (by positivity), show -ε - 2 = -(ε + 2) by ring,
          Real.rpow_neg hp_pos.le, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
        exact hle_pos
      have hp_rpow : p * p ^ (-ε - 2) = p ^ (-1 - ε) := by
        calc p * p ^ (-ε - 2) = p ^ (1 : ℝ) * p ^ (-ε - 2) := by rw [Real.rpow_one]
          _ = p ^ (-1 - ε) := by rw [← Real.rpow_add hp_pos]; congr 1; ring
      have hΦ_lb : ε * (2 : ℝ) ^ (-ε / 2 - 1) * p ^ (-1 - ε) ≤ Φ p := by
        dsimp only [Φ]
        calc ε * (2 : ℝ) ^ (-ε / 2 - 1) * p ^ (-1 - ε)
            = ε * (p * ((2 : ℝ) ^ (-ε / 2 - 1) * p ^ (-ε - 2))) := by rw [← hp_rpow]; ring
          _ ≤ ε * (p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_lb hp_pos.le) hε₀.le
          _ = ε * p * (1 + p ^ 2 : ℝ) ^ (-ε / 2 - 1) := by ring
      have hsub1_nn : 0 ≤ 1 - (2 : ℝ) ^ (-ε / 2) :=
        sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
      calc c_base * p ^ (-1 - ε)
          = (2 / Real.pi) * ((1 - (2 : ℝ) ^ (-ε / 2)) *
              (ε * (2 : ℝ) ^ (-ε / 2 - 1) * p ^ (-1 - ε))) := by
            dsimp only [c_base]; ring
        _ ≤ Real.sin (p * r) * (Φ p - Φ (p + Real.pi / r)) := by
            refine mul_le_mul hsin ((mul_le_mul_of_nonneg_left hΦ_lb hsub1_nn).trans hΦ_diff)
              (mul_nonneg hsub1_nn (mul_nonneg (mul_nonneg hε₀.le (Real.rpow_nonneg zero_le_two _))
                (Real.rpow_nonneg hp_pos.le _)))
              (Real.sin_nonneg_of_nonneg_of_le_pi hpr_pos (by linarith [Real.pi_pos]))
    have h_eval_lhs : (∫ p in Ioc (r⁻¹) (Real.pi / (2 * r)), c_base * p ^ (-1 - ε)) =
        c_low * r ^ ε := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le h_ab,
        integral_rpow (Or.inr ⟨by linarith, h_notMem0⟩)]
      have h_pi2r : (Real.pi / (2 * r)) ^ (-ε) = (2 / Real.pi) ^ ε * r ^ ε := by
        calc (Real.pi / (2 * r)) ^ (-ε)
            = ((2 / Real.pi)⁻¹ * r⁻¹) ^ (-ε) := by congr 1; field_simp
          _ = ((2 / Real.pi)⁻¹) ^ (-ε) * (r⁻¹) ^ (-ε) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (2 / Real.pi) ^ ε * r ^ ε := by
              rw [Real.inv_rpow (by positivity), Real.inv_rpow hr.le,
                Real.rpow_neg (by positivity), Real.rpow_neg hr.le, inv_inv, inv_inv]
      have h_rinv : (r⁻¹) ^ (-ε) = r ^ ε := by
        rw [Real.rpow_neg (inv_nonneg.mpr hr.le), Real.inv_rpow hr.le, inv_inv]
      rw [show -1 - ε + 1 = -ε by ring, h_pi2r, h_rinv]
      dsimp only [c_low, c_base]
      rw [← mul_div_assoc]
      have hnum : ε * (1 - (2 : ℝ) ^ (-ε / 2)) * (2 / Real.pi) * (2 : ℝ) ^ (-ε / 2 - 1) *
          ((2 / Real.pi) ^ ε * r ^ ε - r ^ ε) =
          ((1 - (2 : ℝ) ^ (-ε / 2)) * (2 / Real.pi) * (2 : ℝ) ^ (-ε / 2 - 1) *
            (1 - (2 / Real.pi) ^ ε) * r ^ ε) * (-ε) := by ring
      rw [hnum, mul_div_cancel_right₀ _ (neg_ne_zero.mpr hε₀.ne')]
    have htail := hlower_tail r hr hr1
    have hr_pow_le : r ^ (1 + ε) ≤ (c_low / 2) * r ^ ε := by
      calc r ^ (1 + ε) = r ^ (1 : ℝ) * r ^ ε := Real.rpow_add hr 1 ε
        _ = r * r ^ ε := by rw [Real.rpow_one]
        _ ≤ (c_low / 2) * r ^ ε := mul_le_mul_of_nonneg_right hr_clow (Real.rpow_nonneg hr.le _)
    have h_total_ge : (c_low / 2) * r ^ ε ≤ ∫ p in Ioi (0 : ℝ), g p := by
      rw [hsplit, hperiod_eq, hsplit_01]
      have h_Ioc1_ge : c_low * r ^ ε ≤
          ∫ p in Ioc 1 (Real.pi / r), Real.sin (p * r) * (Φ p - Φ (p + Real.pi / r)) := by
        calc c_low * r ^ ε = ∫ p in Ioc (r⁻¹) (Real.pi / (2 * r)), c_base * p ^ (-1 - ε) :=
              h_eval_lhs.symm
          _ ≤ ∫ p in Ioc 1 (Real.pi / r), Real.sin (p * r) * (Φ p - Φ (p + Real.pi / r)) :=
              h_low_fun.trans h_sub_le
      linarith
    have hmul_out : c0 * r ^ (ε - 1) =
        (Real.pi)⁻¹ * (r⁻¹ * ((c_low / 2) * r ^ ε)) := by
      dsimp only [c0]
      rw [show ε - 1 = ε + (-1 : ℝ) by ring, Real.rpow_add hr, Real.rpow_neg_one]; ring
    rw [hmul_out]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_total_ge (inv_nonneg.mpr hr.le))
      (inv_nonneg.mpr Real.pi_pos.le)
  obtain ⟨c0, hc0_pos, r0, hr0_pos, hc0_lb⟩ := hmain_lb
  have h1mε : 0 < 1 - ε := by linarith
  have h_tend_atTop : Tendsto (fun n : ℕ ↦ c0 * (((n : ℝ) + 1)⁻¹) ^ (ε - 1)) atTop atTop := by
    have h_eq : (fun n : ℕ ↦ c0 * (((n : ℝ) + 1)⁻¹) ^ (ε - 1)) =
        fun n : ℕ ↦ c0 * ((n : ℝ) + 1) ^ (1 - ε) := by
      funext n
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]; congr 2; ring
    rw [h_eq]
    exact Filter.Tendsto.const_mul_atTop hc0_pos
      ((tendsto_rpow_atTop h1mε).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have h_ev_r0 : ∀ᶠ n : ℕ in atTop, (((n : ℝ) + 1)⁻¹) ≤ r0 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (r0⁻¹)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hn1 : r0⁻¹ < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [inv_eq_one_div] at hn1 ⊢
    have h1 : 1 ≤ ((n : ℝ) + 1) * r0 := (div_le_iff₀ hr0_pos).mp hn1.le
    exact (div_le_iff₀ hpos_n).mpr (by linarith)
  obtain ⟨n, hn, hrn_le⟩ := ((h_tend_atTop.eventually_gt_atTop D).and h_ev_r0).exists
  let rn : ℝ := ((n : ℝ) + 1)⁻¹
  have hrn_pos : 0 < rn := by dsimp only [rn]; positivity
  have h1 := hc0_lb rn hrn_pos hrn_le
  have h2 : (regularInvFourier (counterexampleDecayFun ε) rn).re ≤
      ‖regularInvFourier (counterexampleDecayFun ε) rn‖ :=
    Complex.re_le_norm _
  have h3 := hDb rn hrn_pos.ne'
  linarith

end Papers.arxiv_2410_20093
