module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   "Certain subclass of harmonic functions associated with univalent functions",
   arXiv:2406.13311, https://arxiv.org/abs/2406.13311. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13311.Defs
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Hypergeometric Functions and Harmonic Polynomials in $\Omega_{\mathcal{H}}^0(\lambda)$

This module formalizes Subsection 2.4 (Lemma 2.1, Theorem 2.8, and Theorem 2.9) of Dash and
Prajapat (`arXiv:2406.13311v1`), using standard Lean axioms:

- Gauss's hypergeometric evaluation at $z = 1$ (`gaussValueAtOne`, equations (2.11)–(2.12)).
- Lemma 2.1 (`\label{l9}`, Ponnusamy–Rønning 1998): evaluation of
  $\sum_{n=0}^\infty \frac{(n+1)(a)_n(b)_n}{n!(c)_n} = \left(\frac{ab}{c-a-b-1} + 1\right)
  F(a, b; c; 1)$ for $c - a - b - 1 > 0$.
- Theorem 2.8 (`\label{th9}`): sufficient conditions (2.13)–(2.15) for the hypergeometric
  harmonic mappings $f_4, f_5, f_6$ (`hypergeomHarmonicF4`, `hypergeomHarmonicF5`,
  `hypergeomHarmonicF6`) to belong to $\Omega_{\mathcal{H}}^0(\lambda)$, with the integral
  representation of $f_4$ and Taylor coefficient formulas for $f_4, f_5, f_6$.
- Theorem 2.9 (`\label{th10}`): the Pochhammer reduction at $a = b = -s$ and sufficient
  conditions (2.16)–(2.18) for the harmonic polynomials $p_1, p_2, p_3$ (`harmonicPolyP1`,
  `harmonicPolyP2`, `harmonicPolyP3`) to belong to $\Omega_{\mathcal{H}}^0(\lambda)$.
- Erratum counterexample and joint non-vacuity witness for the literal $n = 0$ lower
  index printed for $p_2(z)$ in (2.19) (`harmonicPolyP2LiteralZeroIndex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_13311

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### Gaussian hypergeometric series (2.11) and Gauss's formula (2.12) -/

/-- The right-hand side of Gauss's hypergeometric summation formula at $z = 1$,
$\frac{\Gamma(c)\Gamma(c-a-b)}{\Gamma(c-a)\Gamma(c-b)}$. -/
def gaussValueAtOne (a b c : ℝ) : ℝ :=
  Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))

theorem gaussValueAtOne_def :
    gaussValueAtOne = fun a b c ↦
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by rfl

@[simp, grind =]
theorem gaussValueAtOne_apply (a b c : ℝ) :
    gaussValueAtOne a b c =
      Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by rfl

/-- Gauss's summation formula in `HasSum` form: for $c \notin \mathbb{Z}_{\le 0}$ and
$c - a - b > 0$, $\sum_{n=0}^\infty \frac{(a)_n(b)_n}{n!(c)_n} = \mathrm{gaussValueAtOne}(a,b,c)$.
-/
theorem hasSum_ordinaryHypergeometricCoefficient_eq_gaussValueAtOne {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b) :
    HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n) (gaussValueAtOne a b c) :=
  Real.hasSum_ordinaryHypergeometricCoefficient hc hcab

/-- Gauss's summation formula at $z = 1$: for $c \notin \mathbb{Z}_{\le 0}$ and $c - a - b > 0$,
${}_2F_1(a, b; c; 1) = \frac{\Gamma(c)\Gamma(c-a-b)}{\Gamma(c-a)\Gamma(c-b)}$. -/
theorem ordinaryHypergeometric_one_eq_gaussValueAtOne {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b) :
    ordinaryHypergeometric a b c (1 : ℝ) = gaussValueAtOne a b c := by
  rw [ordinaryHypergeometric_eq_tsum]
  simpa only [one_pow, smul_eq_mul, mul_one, gaussValueAtOne_apply] using
    Real.tsum_ordinaryHypergeometricCoefficient hc hcab

private lemma ascPochhammer_eval_ofReal (x : ℝ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (x : ℂ) = (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) := by
  rw [← ascPochhammer_map (algebraMap ℝ ℂ) n]
  exact Polynomial.eval_map_apply (algebraMap ℝ ℂ) x

private lemma ordinaryHypergeometricCoefficient_ofReal (a b c : ℝ) (n : ℕ) :
    ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) (c : ℂ) n =
      ((ordinaryHypergeometricCoefficient a b c n : ℝ) : ℂ) := by
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_ofReal]
  push_cast
  rfl

private lemma ordinaryHypergeometricCoefficient_nonneg_of_pos {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    0 ≤ ordinaryHypergeometricCoefficient a b c n := by
  simp only [ordinaryHypergeometricCoefficient]
  have h1 := ascPochhammer_pos n a ha
  have h2 := ascPochhammer_pos n b hb
  have h3 := ascPochhammer_pos n c hc
  positivity

private lemma add_natCast_ne_zero_of_pos {c : ℝ} (hc : 0 < c) (n : ℕ) : c + (n : ℝ) ≠ 0 := by
  positivity

/-! ### Lemma 2.1 (`\label{l9}`, Ponnusamy–Rønning 1998) -/

private lemma succ_mul_ordinaryHypergeometricCoefficient_succ (a b : ℝ) {c : ℝ} (hc0 : c ≠ 0)
    (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * ordinaryHypergeometricCoefficient a b c (n + 1) =
      (a * b / c) * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) n := by
  have heval (x : ℝ) : (ascPochhammer ℝ (n + 1)).eval x = x * (ascPochhammer ℝ n).eval (x + 1) := by
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  simp only [ordinaryHypergeometricCoefficient, heval, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_inv, mul_inv]
  field_simp [hc0, hn1]

private lemma mul_gaussValueAtOne_add_one {a b c : ℝ} (hc0 : c ≠ 0) (hcab : 0 < c - a - b - 1) :
    (a * b / c) * gaussValueAtOne (a + 1) (b + 1) (c + 1) =
      (a * b / (c - a - b - 1)) * gaussValueAtOne a b c := by
  simp only [gaussValueAtOne_apply]
  have h1 : c + 1 - (a + 1) - (b + 1) = c - a - b - 1 := by ring
  have h2 : c + 1 - (a + 1) = c - a := by ring
  have h3 : c + 1 - (b + 1) = c - b := by ring
  have hG : Real.Gamma (c - a - b) = (c - a - b - 1) * Real.Gamma (c - a - b - 1) := by
    conv_lhs => rw [show c - a - b = (c - a - b - 1) + 1 by ring]
    exact Real.Gamma_add_one hcab.ne'
  rw [h1, h2, h3, Real.Gamma_add_one hc0, hG]
  field_simp [hc0, hcab.ne']

/-- Shifted hypergeometric identity: for $c \notin \mathbb{Z}_{\le 0}$ and $c - a - b - 1 > 0$,
$\sum_{n=0}^\infty n \frac{(a)_n(b)_n}{n!(c)_n} = \frac{ab}{c - a - b - 1} F(a, b; c; 1)$. -/
theorem hasSum_nat_mul_ordinaryHypergeometricCoefficient {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b - 1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ordinaryHypergeometricCoefficient a b c n)
      ((a * b / (c - a - b - 1)) * gaussValueAtOne a b c) := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    have h := hc (n + 1)
    push_cast at h
    simpa [add_assoc, add_comm, add_left_comm] using h
  have hshift :
      HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ordinaryHypergeometricCoefficient a b c (n + 1))
        ((a * b / (c - a - b - 1)) * gaussValueAtOne a b c) := by
    rw [← mul_gaussValueAtOne_add_one hc0 hcab]
    exact ((hasSum_ordinaryHypergeometricCoefficient_eq_gaussValueAtOne hc1 (by linarith)).mul_left
      (a * b / c)).congr_fun fun n ↦ succ_mul_ordinaryHypergeometricCoefficient_succ a b hc0 n
  rw [← hasSum_nat_add_iff' 1]
  simpa using hshift

/-- **Lemma 2.1 (`\label{l9}`, Ponnusamy–Rønning 1998, `HasSum` form):**
For $c \notin \mathbb{Z}_{\le 0}$ and $c - a - b - 1 > 0$,
$\sum_{n=0}^\infty \frac{(n+1)(a)_n(b)_n}{n!(c)_n} = \left(\frac{ab}{c-a-b-1} + 1\right)
F(a, b; c; 1)$. -/
theorem hasSum_succ_mul_ordinaryHypergeometricCoefficient {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b - 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ordinaryHypergeometricCoefficient a b c n)
      ((a * b / (c - a - b - 1) + 1) * gaussValueAtOne a b c) := by
  have hadd := (hasSum_nat_mul_ordinaryHypergeometricCoefficient hc hcab).add
    (hasSum_ordinaryHypergeometricCoefficient_eq_gaussValueAtOne (a := a) (b := b) hc (by linarith))
  rw [show (a * b / (c - a - b - 1)) * gaussValueAtOne a b c + gaussValueAtOne a b c =
    (a * b / (c - a - b - 1) + 1) * gaussValueAtOne a b c by ring] at hadd
  exact hadd.congr_fun fun n ↦ by push_cast; ring

/-- **Lemma 2.1 (`\label{l9}`, `tsum` form in terms of `gaussValueAtOne`):** -/
theorem tsum_succ_mul_ordinaryHypergeometricCoefficient {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < c - a - b - 1) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ordinaryHypergeometricCoefficient a b c n) =
      (a * b / (c - a - b - 1) + 1) * gaussValueAtOne a b c :=
  (hasSum_succ_mul_ordinaryHypergeometricCoefficient hc hcab).tsum_eq

/-- **Lemma 2.1 (`\label{l9}`, positive-parameter form in terms of $F(a, b; c; 1)$):**
For any $a, b, c > 0$ with $c - a - b - 1 > 0$,
$\sum_{n=0}^\infty \frac{(n+1)(a)_n(b)_n}{n!(c)_n} = \left(\frac{ab}{c-a-b-1} + 1\right)
F(a, b; c; 1)$. -/
theorem tsum_succ_mul_ordinaryHypergeometricCoefficient_eq_mul_one {a b c : ℝ}
    (_ha : 0 < a) (_hb : 0 < b) (hc : 0 < c) (hcab : 0 < c - a - b - 1) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ordinaryHypergeometricCoefficient a b c n) =
      (a * b / (c - a - b - 1) + 1) * ordinaryHypergeometric a b c (1 : ℝ) := by
  have hc' := add_natCast_ne_zero_of_pos hc
  rw [tsum_succ_mul_ordinaryHypergeometricCoefficient hc' hcab,
    ordinaryHypergeometric_one_eq_gaussValueAtOne hc' (by linarith)]

/-! ### Power-series sufficiency helper for $f(z) = z + \overline{g(z)}$ -/

private lemma hasDerivAt_tsum_pow_add_two {c : ℕ → ℂ}
    (hc : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖c n‖)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, c n * w ^ (n + 2))
      (∑' n : ℕ, c n * ((n + 2 : ℕ) : ℂ) * z ^ (n + 1)) z := by
  let u : ℕ → ℝ := fun n ↦ ((n + 2 : ℕ) : ℝ) * ‖c n‖
  have hu : Summable u := Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ by
      have hle : ((n + 2 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      dsimp only [u]; nlinarith [norm_nonneg (c n)]) (hc.mul_left 2)
  exact hasDerivAt_tsum_of_isPreconnected (t := ball (0 : ℂ) 1) (y₀ := (0 : ℂ))
    (g := fun n w ↦ c n * w ^ (n + 2))
    (g' := fun n w ↦ c n * ((n + 2 : ℕ) : ℂ) * w ^ (n + 1)) hu isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected
    (fun n w _ ↦ ((hasDerivAt_pow (n + 2) w).const_mul (c n)).congr_deriv
      (by rw [show n + 2 - 1 = n + 1 by omega]; ring))
    (fun n w hw ↦ by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have hpow : ‖w‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg w) hw1.le
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      dsimp only [u]
      calc
        ‖c n‖ * ((n + 2 : ℕ) : ℝ) * ‖w‖ ^ (n + 1)
            = ((n + 2 : ℕ) : ℝ) * ‖c n‖ * ‖w‖ ^ (n + 1) := by ring
        _ ≤ ((n + 2 : ℕ) : ℝ) * ‖c n‖ * 1 := by gcongr
        _ = ((n + 2 : ℕ) : ℝ) * ‖c n‖ := mul_one _)
    (mem_ball_self one_pos) (by simp [summable_zero]) hz

private lemma inOmegaHarmonicZero_of_coanalytic_tsum {lam : ℝ} {g : ℂ → ℂ} {c : ℕ → ℂ}
    (hlam : 0 < lam) (hc : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖c n‖))
    (hsum_lt : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖c n‖) < lam)
    (hg : ∀ z ∈ ball (0 : ℂ) 1, g z = ∑' n : ℕ, c n * z ^ (n + 2)) :
    InOmegaHarmonicZero lam (fun z ↦ z + conj (g z)) := by
  have hS_deriv (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      HasDerivAt g (∑' n : ℕ, c n * ((n + 2 : ℕ) : ℂ) * z ^ (n + 1)) z :=
    (hasDerivAt_tsum_pow_add_two hc hz).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hg w hw)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    fun z hz ↦ (hS_deriv z hz).differentiableAt.differentiableWithinAt
  have hg0 : g 0 = 0 := by rw [hg 0 (mem_ball_self one_pos)]; simp
  have hdg0 : deriv g 0 = 0 := by rw [(hS_deriv 0 (mem_ball_self one_pos)).deriv]; simp
  change InOmegaHarmonicZero lam (fun z ↦ id z + conj (g z))
  rw [inOmegaHarmonicZero_add_conj_iff differentiableOn_id hg_diff hg0]
  refine ⟨hlam, isNormalizedAnalytic_id, hdg0, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsum_c : Summable (fun n : ℕ ↦ ‖c n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith [norm_nonneg (c n)]) hc
  have hsum_t1 : Summable (fun n : ℕ ↦ c n * z ^ (n + 2)) :=
    Summable.of_norm_bounded hsum_c fun n ↦ by
      rw [norm_mul, norm_pow]
      have hpow : ‖z‖ ^ (n + 2) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1.le
      nlinarith [norm_nonneg (c n)]
  have hsum_u : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖c n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
      have hle : ((n + 2 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith [norm_nonneg (c n)]) (hc.mul_left 2)
  have hsum_t2 : Summable (fun n : ℕ ↦ c n * ((n + 2 : ℕ) : ℂ) * z ^ (n + 1)) :=
    Summable.of_norm_bounded hsum_u fun n ↦ by
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have hpow : ‖z‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1.le
      calc
        ‖c n‖ * ((n + 2 : ℕ) : ℝ) * ‖z‖ ^ (n + 1)
            = ((n + 2 : ℕ) : ℝ) * ‖c n‖ * ‖z‖ ^ (n + 1) := by ring
        _ ≤ ((n + 2 : ℕ) : ℝ) * ‖c n‖ * 1 := by gcongr
        _ = ((n + 2 : ℕ) : ℝ) * ‖c n‖ := mul_one _
  have hdiff_eq : g z - z * deriv g z =
      ∑' n : ℕ, -(((n + 1 : ℕ) : ℂ) * c n * z ^ (n + 2)) := by
    rw [hg z hz, (hS_deriv z hz).deriv, ← tsum_mul_left,
      ← Summable.tsum_sub hsum_t1 (hsum_t2.mul_left z)]
    exact tsum_congr fun n ↦ by push_cast; ring
  have hterm_le (n : ℕ) :
      ‖-(((n + 1 : ℕ) : ℂ) * c n * z ^ (n + 2))‖ ≤ ((n + 1 : ℕ) : ℝ) * ‖c n‖ := by
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    have hpow : ‖z‖ ^ (n + 2) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1.le
    calc
      ((n + 1 : ℕ) : ℝ) * ‖c n‖ * ‖z‖ ^ (n + 2)
          ≤ ((n + 1 : ℕ) : ℝ) * ‖c n‖ * 1 := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) * ‖c n‖ := mul_one _
  have hsum_norm : Summable (fun n : ℕ ↦ ‖-(((n + 1 : ℕ) : ℂ) * c n * z ^ (n + 2))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hc
  have hbound : ‖g z - z * deriv g z‖ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖c n‖ :=
    hdiff_eq ▸ (norm_tsum_le_tsum_norm hsum_norm).trans
      (Summable.tsum_le_tsum hterm_le hsum_norm hc)
  have hid : ‖id z - z * deriv id z‖ = 0 := by simp [deriv_id']
  linarith

/-! ### Theorem 2.8 (`\label{th9}`): Hypergeometric harmonic functions $f_4, f_5, f_6$ -/

/-- The harmonic mapping
$f_4(z) = z + \overline{\eta z \int_0^z F(a, b; c; \tau)\,d\tau}
= z + \overline{\eta \sum_{n=0}^\infty \frac{(a)_n(b)_n}{(c)_n (n+1)!} z^{n+2}}$. -/
def hypergeomHarmonicF4 (a b c : ℝ) (η : ℂ) (z : ℂ) : ℂ :=
  z + conj (η * ∑' n : ℕ,
    ((ordinaryHypergeometricCoefficient a b c n / (n + 1 : ℝ) : ℝ) : ℂ) * z ^ (n + 2))

theorem hypergeomHarmonicF4_def (a b c : ℝ) (η : ℂ) :
    hypergeomHarmonicF4 a b c η = fun z ↦
      z + conj (η * ∑' n : ℕ,
        ((ordinaryHypergeometricCoefficient a b c n / (n + 1 : ℝ) : ℝ) : ℂ) * z ^ (n + 2)) := by
  rfl

@[simp, grind =]
theorem hypergeomHarmonicF4_apply (a b c : ℝ) (η z : ℂ) :
    hypergeomHarmonicF4 a b c η z =
      z + conj (η * ∑' n : ℕ,
        ((ordinaryHypergeometricCoefficient a b c n / (n + 1 : ℝ) : ℝ) : ℂ) * z ^ (n + 2)) := by
  rfl

/-- The harmonic mapping $f_5(z) = z + \overline{\eta z (F(a, b; c; z) - 1)}$. -/
def hypergeomHarmonicF5 (a b c : ℝ) (η : ℂ) (z : ℂ) : ℂ :=
  z + conj (η * z * (ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) z - 1))

theorem hypergeomHarmonicF5_def (a b c : ℝ) (η : ℂ) :
    hypergeomHarmonicF5 a b c η = fun z ↦
      z + conj (η * z * (ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) z - 1)) := by rfl

@[simp, grind =]
theorem hypergeomHarmonicF5_apply (a b c : ℝ) (η z : ℂ) :
    hypergeomHarmonicF5 a b c η z =
      z + conj (η * z * (ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) z - 1)) := by rfl

/-- The harmonic mapping $f_6(z) = z + \overline{\eta z^2 F(a, b; c; z)}$. -/
def hypergeomHarmonicF6 (a b c : ℝ) (η : ℂ) (z : ℂ) : ℂ :=
  z + conj (η * z ^ 2 * ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) z)

theorem hypergeomHarmonicF6_def (a b c : ℝ) (η : ℂ) :
    hypergeomHarmonicF6 a b c η = fun z ↦
      z + conj (η * z ^ 2 * ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) z) := by rfl

@[simp, grind =]
theorem hypergeomHarmonicF6_apply (a b c : ℝ) (η z : ℂ) :
    hypergeomHarmonicF6 a b c η z =
      z + conj (η * z ^ 2 * ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) z) := by rfl

private lemma summable_norm_ordinaryHypergeometricCoefficient_mul_pow (a b c : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) (c : ℂ) n‖ * r ^ n) :=
  by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ (a : ℂ) (b : ℂ) (c : ℂ)
  have hmem : (r : ℂ) ∈ Metric.eball (0 : ℂ)
      (ordinaryHypergeometricSeries ℂ (a : ℂ) (b : ℂ) (c : ℂ)).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_real, Real.norm_of_nonneg hr0]
      exact ENNReal.ofReal_lt_one.mpr hr1)
  refine ((ordinaryHypergeometricSeries ℂ (a : ℂ) (b : ℂ) (c : ℂ)).summable_norm_apply
    hmem).congr fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow, norm_real,
    Real.norm_of_nonneg hr0]

private lemma differentiableOn_ordinaryHypergeometric_ball (a b c : ℝ) :
    DifferentiableOn ℂ (ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ)) (ball (0 : ℂ) 1) := by
  intro w hw
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ (a : ℂ) (b : ℂ) (c : ℂ)
  have hw_eb : w ∈ Metric.eball (0 : ℂ)
      (ordinaryHypergeometricSeries ℂ (a : ℂ) (b : ℂ) (c : ℂ)).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact ENNReal.ofReal_lt_one.mpr (mem_ball_zero_iff.mp hw))
  have hfps := (ordinaryHypergeometricSeries ℂ (a : ℂ) (b : ℂ) (c : ℂ)).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hrad)
  exact (hfps.analyticAt_of_mem hw_eb).differentiableAt.differentiableWithinAt

private lemma hasDerivAt_hypergeomPrimitive (a b c : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ,
        ((ordinaryHypergeometricCoefficient a b c n / (n + 1 : ℝ) : ℝ) : ℂ) * w ^ (n + 1))
      (ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) z) z := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set R : ℝ := (‖z‖ + 1) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith [norm_nonneg z]
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hzR : z ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; dsimp only [R]; linarith
  have hu := summable_norm_ordinaryHypergeometricCoefficient_mul_pow a b c hR0.le hR1
  have hd := hasDerivAt_tsum_of_isPreconnected (t := ball (0 : ℂ) R) (y₀ := (0 : ℂ)) hu
    isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (g := fun n w ↦
      ((ordinaryHypergeometricCoefficient a b c n / (n + 1 : ℝ) : ℝ) : ℂ) * w ^ (n + 1))
    (g' := fun n w ↦ ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) (c : ℂ) n * w ^ n)
    (fun n w _ ↦ by
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      refine ((hasDerivAt_pow (n + 1) w).const_mul _).congr_deriv ?_
      rw [Nat.add_sub_cancel, ordinaryHypergeometricCoefficient_ofReal]
      push_cast; field_simp [hn1])
    (fun n w hw ↦ by
      rw [norm_mul, norm_pow]
      have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
      gcongr)
    (mem_ball_self hR0) (by simp [summable_zero]) hzR
  rwa [(hasSum_ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) hz1).tsum_eq] at hd

/-- Integral representation of $f_4$ on the unit disc: for every $z \in \mathbb{D}$,
$f_4(z) = z + \overline{\eta z \int_0^1 z \, F(a, b; c; \tau z)\,d\tau}$. -/
theorem hypergeomHarmonicF4_eq_integral_on_ball (a b c : ℝ) (η : ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    hypergeomHarmonicF4 a b c η z =
      z + conj (η * z * ∫ τ in (0 : ℝ)..1,
        z * ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) ((τ : ℂ) * z)) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let G : ℂ → ℂ := fun w ↦ ∑' n : ℕ,
    ((ordinaryHypergeometricCoefficient a b c n / (n + 1 : ℝ) : ℝ) : ℂ) * w ^ (n + 1)
  have hτ_mem : ∀ τ ∈ uIcc (0 : ℝ) 1, (τ : ℂ) * z ∈ ball (0 : ℂ) 1 := by
    intro τ hτ
    rw [uIcc_of_le zero_le_one] at hτ
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) hτ.2).trans_lt hz1
  have hφ_deriv : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ G ((t : ℂ) * z))
        (z * ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) ((τ : ℂ) * z)) τ := by
    intro τ hτ
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * z) z τ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const z
    have h2 : HasFDerivAt G _ ((τ : ℂ) * z) :=
      (hasDerivAt_hypergeomPrimitive a b c (hτ_mem τ hτ)).hasFDerivAt.restrictScalars ℝ
    refine (h2.comp_hasDerivAt τ h1).congr_deriv ?_
    simp
  have hint : IntervalIntegrable
      (fun τ : ℝ ↦ z * ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) ((τ : ℂ) * z))
      MeasureTheory.volume 0 1 :=
    (continuousOn_const.mul ((differentiableOn_ordinaryHypergeometric_ball a b c).continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn hτ_mem)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hint
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul] at hftc
  have hG0 : G 0 = 0 := by simp [G]
  rw [hftc, hG0, sub_zero, hypergeomHarmonicF4_apply]
  congr 2
  dsimp only [G]
  rw [mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

private lemma coanalyticPart_eq_tsum_pow_add_two {g : ℂ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ (n + 2)) (g z))
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    ∀ n : ℕ, 2 ≤ n →
      taylorCoeffZero (harmonicCoanalyticPart (fun z ↦ z + conj (g z))) n = c (n - 2) := by
  have hg0 : g 0 = 0 := by simpa using (hsum 0 (mem_ball_self one_pos)).tsum_eq.symm
  have hEq : EqOn (harmonicCoanalyticPart (fun z ↦ z + conj (g z))) g (ball (0 : ℂ) 1) :=
    fun z hz ↦ harmonicCoanalyticPart_eq_of_add_conj differentiableOn_id hg_diff hg0
      (fun _ _ ↦ rfl) hz
  let a : ℕ → ℂ := fun m ↦ if 2 ≤ m then c (m - 2) else 0
  have ha_sum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ a m * z ^ m)
      (harmonicCoanalyticPart (fun w ↦ w + conj (g w)) z) := by
    intro z hz
    rw [hEq hz, ← hasSum_nat_add_iff' 2]
    have hfin : ∑ i ∈ Finset.range 2, a i * z ^ i = 0 := by simp [Finset.sum_range_succ, a]
    rw [hfin, sub_zero]
    exact (hsum z hz).congr_fun fun n ↦ by simp [a]
  intro n hn
  rw [taylorCoeffZero_eq_of_hasSum_on_ball ha_sum n]
  simp [a, hn]

/-- Taylor coefficients $I_n = \eta \frac{(a)_{n-2}(b)_{n-2}}{(c)_{n-2}(n-1)!}$ ($n \ge 2$) of
the co-analytic part of $f_4$. -/
theorem taylorCoeffZero_coanalyticPart_hypergeomHarmonicF4 (a b c : ℝ) (η : ℂ) {n : ℕ}
    (hn : 2 ≤ n) :
    taylorCoeffZero (harmonicCoanalyticPart (hypergeomHarmonicF4 a b c η)) n =
      η * ((ordinaryHypergeometricCoefficient a b c (n - 2) / ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
  let coef : ℕ → ℂ := fun k ↦
    η * ((ordinaryHypergeometricCoefficient a b c k / (k + 1 : ℝ) : ℝ) : ℂ)
  let G : ℂ → ℂ := fun w ↦ ∑' k : ℕ,
    ((ordinaryHypergeometricCoefficient a b c k / (k + 1 : ℝ) : ℝ) : ℂ) * w ^ (k + 1)
  let g : ℂ → ℂ := fun z ↦ η * ∑' k : ℕ,
    ((ordinaryHypergeometricCoefficient a b c k / (k + 1 : ℝ) : ℝ) : ℂ) * z ^ (k + 2)
  have hg_eq : ∀ z : ℂ, g z = η * z * G z := fun z ↦ by
    dsimp only [g, G]
    rw [mul_assoc]
    congr 1
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  have hsum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ coef k * z ^ (k + 2)) (g z) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hnorm : Summable (fun k : ℕ ↦
        ‖((ordinaryHypergeometricCoefficient a b c k / (k + 1 : ℝ) : ℝ) : ℂ) * z ^ (k + 2)‖) := by
      have h0 := summable_norm_ordinaryHypergeometricCoefficient_mul_pow a b c (norm_nonneg z) hz1
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h0
      rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have h1 : |ordinaryHypergeometricCoefficient a b c k| / ((k : ℝ) + 1) ≤
          ‖ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) (c : ℂ) k‖ := by
        rw [ordinaryHypergeometricCoefficient_ofReal, norm_real, Real.norm_eq_abs]
        exact div_le_self (abs_nonneg _) (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)
      have hpow : ‖z‖ ^ (k + 2) ≤ ‖z‖ ^ k := by
        rw [pow_add]
        exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) k)
          (pow_le_one₀ (norm_nonneg z) hz1.le)
      exact mul_le_mul h1 hpow (pow_nonneg (norm_nonneg z) (k + 2)) (norm_nonneg _)
    exact (hnorm.of_norm.hasSum.mul_left η).congr_fun fun k ↦ by dsimp only [coef]; ring
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := by
    have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
      fun z hz ↦ (hasDerivAt_hypergeomPrimitive a b c hz).differentiableAt.differentiableWithinAt
    have hmul : DifferentiableOn ℂ (fun z ↦ η * z * G z) (ball (0 : ℂ) 1) :=
      ((differentiableOn_const η).mul differentiableOn_id).mul hG_diff
    exact hmul.congr fun z _ ↦ hg_eq z
  have hcoef := coanalyticPart_eq_tsum_pow_add_two hsum hg_diff n hn
  rw [hypergeomHarmonicF4_def]
  have hsub : ((n - 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) + 1 := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this]; push_cast; ring
  rw [hsub]
  exact hcoef

/-- Taylor coefficients $J_n = \eta \frac{(a)_{n-1}(b)_{n-1}}{(c)_{n-1}(n-1)!}$ ($n \ge 2$) of
the co-analytic part of $f_5$. -/
theorem taylorCoeffZero_coanalyticPart_hypergeomHarmonicF5 (a b c : ℝ) (η : ℂ) {n : ℕ}
    (hn : 2 ≤ n) :
    taylorCoeffZero (harmonicCoanalyticPart (hypergeomHarmonicF5 a b c η)) n =
      η * ((ordinaryHypergeometricCoefficient a b c (n - 1) : ℝ) : ℂ) := by
  let coef : ℕ → ℂ := fun k ↦ η * ((ordinaryHypergeometricCoefficient a b c (k + 1) : ℝ) : ℂ)
  let g : ℂ → ℂ := fun z ↦ η * z * (ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) z - 1)
  have hsum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ coef k * z ^ (k + 2)) (g z) := by
    intro z hz
    have hs := hasSum_ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (mem_ball_zero_iff.mp hz)
    have hs1 := (hasSum_nat_add_iff' 1).mpr hs
    have h0 : ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) (c : ℂ) 0 = 1 := by
      simp [ordinaryHypergeometricCoefficient]
    simp only [Finset.sum_range_one, h0, pow_zero, mul_one] at hs1
    exact (hs1.mul_left (η * z)).congr_fun fun k ↦ by
      dsimp only [coef]; rw [ordinaryHypergeometricCoefficient_ofReal]; ring
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    ((differentiableOn_const η).mul differentiableOn_id).mul
      ((differentiableOn_ordinaryHypergeometric_ball a b c).sub (differentiableOn_const 1))
  have hcoef := coanalyticPart_eq_tsum_pow_add_two hsum hg_diff n hn
  have hsub : n - 2 + 1 = n - 1 := by omega
  rw [hypergeomHarmonicF5_def]
  simpa only [coef, hsub] using hcoef

/-- Taylor coefficients $H_n = \eta \frac{(a)_{n-2}(b)_{n-2}}{(c)_{n-2}(n-2)!}$ ($n \ge 2$) of
the co-analytic part of $f_6$. -/
theorem taylorCoeffZero_coanalyticPart_hypergeomHarmonicF6 (a b c : ℝ) (η : ℂ) {n : ℕ}
    (hn : 2 ≤ n) :
    taylorCoeffZero (harmonicCoanalyticPart (hypergeomHarmonicF6 a b c η)) n =
      η * ((ordinaryHypergeometricCoefficient a b c (n - 2) : ℝ) : ℂ) := by
  let coef : ℕ → ℂ := fun k ↦ η * ((ordinaryHypergeometricCoefficient a b c k : ℝ) : ℂ)
  let g : ℂ → ℂ := fun z ↦ η * z ^ 2 * ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) z
  have hsum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ coef k * z ^ (k + 2)) (g z) := by
    intro z hz
    have hs := hasSum_ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (mem_ball_zero_iff.mp hz)
    exact (hs.mul_left (η * z ^ 2)).congr_fun fun k ↦ by
      dsimp only [coef]; rw [ordinaryHypergeometricCoefficient_ofReal]; ring
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    ((differentiableOn_const η).mul (differentiableOn_id.pow 2)).mul
      (differentiableOn_ordinaryHypergeometric_ball a b c)
  have hcoef := coanalyticPart_eq_tsum_pow_add_two hsum hg_diff n hn
  rw [hypergeomHarmonicF6_def]
  exact hcoef

private lemma inOmegaHarmonicZero_hypergeomHarmonicF4_of_nonneg {a b c lam : ℝ} {η : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hnonneg : ∀ n : ℕ, 0 ≤ ordinaryHypergeometricCoefficient a b c n)
    (hcab : 0 < c - a - b) (hlam : 0 < lam)
    (hcond : ‖η‖ * gaussValueAtOne a b c < lam) :
    InOmegaHarmonicZero lam (hypergeomHarmonicF4 a b c η) := by
  let coef : ℕ → ℂ := fun n ↦
    η * ((ordinaryHypergeometricCoefficient a b c n / (n + 1 : ℝ) : ℝ) : ℂ)
  have hhs : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖coef n‖)
      (‖η‖ * gaussValueAtOne a b c) := by
    refine ((hasSum_ordinaryHypergeometricCoefficient_eq_gaussValueAtOne hc hcab).mul_left
      ‖η‖).congr_fun fun n ↦ ?_
    dsimp only [coef]
    rw [norm_mul, norm_real, Real.norm_of_nonneg (div_nonneg (hnonneg n) (by positivity))]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [hn1]
  rw [hypergeomHarmonicF4_def]
  exact inOmegaHarmonicZero_of_coanalytic_tsum hlam hhs.summable (by rwa [hhs.tsum_eq])
    fun z _ ↦ by rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by dsimp only [coef]; ring

private lemma inOmegaHarmonicZero_hypergeomHarmonicF5_of_nonneg {a b c lam : ℝ} {η : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hnonneg : ∀ n : ℕ, 0 ≤ ordinaryHypergeometricCoefficient a b c n)
    (hcab : 0 < c - a - b - 1) (hlam : 0 < lam)
    (hcond : ‖η‖ * ((a * b / (c - a - b - 1)) * gaussValueAtOne a b c) < lam) :
    InOmegaHarmonicZero lam (hypergeomHarmonicF5 a b c η) := by
  let coef : ℕ → ℂ := fun n ↦ η * ((ordinaryHypergeometricCoefficient a b c (n + 1) : ℝ) : ℂ)
  have hhs : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖coef n‖)
      (‖η‖ * ((a * b / (c - a - b - 1)) * gaussValueAtOne a b c)) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr
      (hasSum_nat_mul_ordinaryHypergeometricCoefficient hc hcab)
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at hshift
    exact (hshift.mul_left ‖η‖).congr_fun fun n ↦ by
      dsimp only [coef]; rw [norm_mul, norm_real, Real.norm_of_nonneg (hnonneg (n + 1))]; ring
  rw [hypergeomHarmonicF5_def]
  exact inOmegaHarmonicZero_of_coanalytic_tsum hlam hhs.summable (by rwa [hhs.tsum_eq])
    fun z hz ↦ by
      have hs := hasSum_ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (mem_ball_zero_iff.mp hz)
      have hs1 := (hasSum_nat_add_iff' 1).mpr hs
      have h0 : ordinaryHypergeometricCoefficient (a : ℂ) (b : ℂ) (c : ℂ) 0 = 1 := by
        simp [ordinaryHypergeometricCoefficient]
      simp only [Finset.sum_range_one, h0, pow_zero, mul_one] at hs1
      rw [← (hs1.mul_left (η * z)).tsum_eq]
      exact tsum_congr fun n ↦ by
        dsimp only [coef]; rw [ordinaryHypergeometricCoefficient_ofReal]; ring

private lemma inOmegaHarmonicZero_hypergeomHarmonicF6_of_nonneg {a b c lam : ℝ} {η : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hnonneg : ∀ n : ℕ, 0 ≤ ordinaryHypergeometricCoefficient a b c n)
    (hcab : 0 < c - a - b - 1) (hlam : 0 < lam)
    (hcond : ‖η‖ * ((a * b / (c - a - b - 1) + 1) * gaussValueAtOne a b c) < lam) :
    InOmegaHarmonicZero lam (hypergeomHarmonicF6 a b c η) := by
  let coef : ℕ → ℂ := fun n ↦ η * ((ordinaryHypergeometricCoefficient a b c n : ℝ) : ℂ)
  have hhs : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖coef n‖)
      (‖η‖ * ((a * b / (c - a - b - 1) + 1) * gaussValueAtOne a b c)) :=
    ((hasSum_succ_mul_ordinaryHypergeometricCoefficient hc hcab).mul_left ‖η‖).congr_fun fun n ↦ by
      dsimp only [coef]; rw [norm_mul, norm_real, Real.norm_of_nonneg (hnonneg n)]; ring
  rw [hypergeomHarmonicF6_def]
  exact inOmegaHarmonicZero_of_coanalytic_tsum hlam hhs.summable (by rwa [hhs.tsum_eq])
    fun z hz ↦ by
      have hs := hasSum_ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (mem_ball_zero_iff.mp hz)
      rw [← (hs.mul_left (η * z ^ 2)).tsum_eq]
      exact tsum_congr fun n ↦ by
        dsimp only [coef]; rw [ordinaryHypergeometricCoefficient_ofReal]; ring

/-- **Theorem 2.8(a) (`\label{th9}`, condition (2.13)):**
For $a, b, c > 0$ with $c - a - b - 1 > 0$, $\lambda > 0$, and $\eta \in \mathbb{D}$, if
$|\eta| F(a, b; c; 1) < \lambda$, then $f_4 \in \Omega_{\mathcal{H}}^0(\lambda)$. -/
theorem inOmegaHarmonicZero_hypergeomHarmonicF4 {a b c lam : ℝ} {η : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcab : 0 < c - a - b - 1) (hlam : 0 < lam)
    (_hη : η ∈ ball (0 : ℂ) 1) (hcond : ‖η‖ * gaussValueAtOne a b c < lam) :
    InOmegaHarmonicZero lam (hypergeomHarmonicF4 a b c η) :=
  inOmegaHarmonicZero_hypergeomHarmonicF4_of_nonneg (add_natCast_ne_zero_of_pos hc)
    (ordinaryHypergeometricCoefficient_nonneg_of_pos ha hb hc) (by linarith) hlam hcond

/-- **Theorem 2.8(a) (`\label{th9}`, literal divided form of (2.13) for $\eta \ne 0$):** -/
theorem inOmegaHarmonicZero_hypergeomHarmonicF4_of_lt_div {a b c lam : ℝ} {η : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcab : 0 < c - a - b - 1) (hlam : 0 < lam)
    (hη : η ∈ ball (0 : ℂ) 1) (hη0 : η ≠ 0) (hcond : gaussValueAtOne a b c < lam / ‖η‖) :
    InOmegaHarmonicZero lam (hypergeomHarmonicF4 a b c η) :=
  inOmegaHarmonicZero_hypergeomHarmonicF4 ha hb hc hcab hlam hη
    (by rwa [lt_div_iff₀ (norm_pos_iff.mpr hη0), mul_comm] at hcond)

/-- **Theorem 2.8(b) (`\label{th9}`, condition (2.14)):**
For $a, b, c > 0$ with $c - a - b - 1 > 0$, $\lambda > 0$, and $\eta \in \mathbb{D}$, if
$|\eta| \frac{ab}{c - a - b - 1} F(a, b; c; 1) < \lambda$, then
$f_5 \in \Omega_{\mathcal{H}}^0(\lambda)$. -/
theorem inOmegaHarmonicZero_hypergeomHarmonicF5 {a b c lam : ℝ} {η : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcab : 0 < c - a - b - 1) (hlam : 0 < lam)
    (_hη : η ∈ ball (0 : ℂ) 1)
    (hcond : ‖η‖ * ((a * b / (c - a - b - 1)) * gaussValueAtOne a b c) < lam) :
    InOmegaHarmonicZero lam (hypergeomHarmonicF5 a b c η) :=
  inOmegaHarmonicZero_hypergeomHarmonicF5_of_nonneg (add_natCast_ne_zero_of_pos hc)
    (ordinaryHypergeometricCoefficient_nonneg_of_pos ha hb hc) hcab hlam hcond

/-- **Theorem 2.8(b) (`\label{th9}`, literal divided form of (2.14) for $\eta \ne 0$):** -/
theorem inOmegaHarmonicZero_hypergeomHarmonicF5_of_lt_div {a b c lam : ℝ} {η : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcab : 0 < c - a - b - 1) (hlam : 0 < lam)
    (hη : η ∈ ball (0 : ℂ) 1) (hη0 : η ≠ 0)
    (hcond : (a * b / (c - a - b - 1)) * gaussValueAtOne a b c < lam / ‖η‖) :
    InOmegaHarmonicZero lam (hypergeomHarmonicF5 a b c η) :=
  inOmegaHarmonicZero_hypergeomHarmonicF5 ha hb hc hcab hlam hη
    (by rwa [lt_div_iff₀ (norm_pos_iff.mpr hη0), mul_comm] at hcond)

/-- **Theorem 2.8(c) (`\label{th9}`, condition (2.15)):**
For $a, b, c > 0$ with $c - a - b - 1 > 0$, $\lambda > 0$, and $\eta \in \mathbb{D}$, if
$|\eta| \left(\frac{ab}{c - a - b - 1} + 1\right) F(a, b; c; 1) < \lambda$, then
$f_6 \in \Omega_{\mathcal{H}}^0(\lambda)$. -/
theorem inOmegaHarmonicZero_hypergeomHarmonicF6 {a b c lam : ℝ} {η : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcab : 0 < c - a - b - 1) (hlam : 0 < lam)
    (_hη : η ∈ ball (0 : ℂ) 1)
    (hcond : ‖η‖ * ((a * b / (c - a - b - 1) + 1) * gaussValueAtOne a b c) < lam) :
    InOmegaHarmonicZero lam (hypergeomHarmonicF6 a b c η) :=
  inOmegaHarmonicZero_hypergeomHarmonicF6_of_nonneg (add_natCast_ne_zero_of_pos hc)
    (ordinaryHypergeometricCoefficient_nonneg_of_pos ha hb hc) hcab hlam hcond

/-- **Theorem 2.8(c) (`\label{th9}`, literal divided form of (2.15) for $\eta \ne 0$):** -/
theorem inOmegaHarmonicZero_hypergeomHarmonicF6_of_lt_div {a b c lam : ℝ} {η : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcab : 0 < c - a - b - 1) (hlam : 0 < lam)
    (hη : η ∈ ball (0 : ℂ) 1) (hη0 : η ≠ 0)
    (hcond : (a * b / (c - a - b - 1) + 1) * gaussValueAtOne a b c < lam / ‖η‖) :
    InOmegaHarmonicZero lam (hypergeomHarmonicF6 a b c η) :=
  inOmegaHarmonicZero_hypergeomHarmonicF6 ha hb hc hcab hlam hη
    (by rwa [lt_div_iff₀ (norm_pos_iff.mpr hη0), mul_comm] at hcond)

/-! ### Theorem 2.9 (`\label{th10}`): Harmonic polynomials $p_1, p_2, p_3$ and erratum -/

/-- Pochhammer identity at a non-positive integer: for $n \le s$,
$(-s)_n = (-1)^n \frac{s!}{(s-n)!}$. -/
theorem ascPochhammer_eval_neg_natCast_eq_div_factorial {s n : ℕ} (hn : n ≤ s) :
    (ascPochhammer ℝ n).eval (-(s : ℝ)) =
      (-1 : ℝ) ^ n * (s.factorial : ℝ) / ((s - n).factorial : ℝ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  have hfac : ((s - n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnat : s.descFactorial n * (s - n).factorial = s.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm n.factorial,
      Nat.choose_mul_factorial_mul_factorial hn]
  have hdesc : (s.descFactorial n : ℝ) * ((s - n).factorial : ℝ) = (s.factorial : ℝ) := by
    exact_mod_cast hnat
  rw [eq_div_iff hfac, mul_assoc, hdesc]

/-- Hypergeometric coefficient specialization at $a = b = -s$: for $n \le s$,
$\frac{(-s)_n (-s)_n}{n! (c)_n} = \binom{s}{n} \frac{(s - n + 1)_n}{(c)_n}$. -/
theorem ordinaryHypergeometricCoefficient_neg_natCast_self {s n : ℕ} (c : ℝ) (hn : n ≤ s) :
    ordinaryHypergeometricCoefficient (-(s : ℝ)) (-(s : ℝ)) c n =
      (s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
        (ascPochhammer ℝ n).eval c := by
  simp only [ordinaryHypergeometricCoefficient]
  rw [ascPochhammer_eval_neg_eq_descPochhammer]
  have hchoose : (s.choose n : ℝ) = (descPochhammer ℝ n).eval (s : ℝ) / (n.factorial : ℝ) :=
    Nat.cast_choose_eq_descPochhammer_div ℝ s n
  have hasc : (descPochhammer ℝ n).eval (s : ℝ) =
      (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) := by
    rw [descPochhammer_eval_eq_ascPochhammer]
    congr 1; rw [Nat.cast_add, Nat.cast_sub hn, Nat.cast_one]
  have hsign : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by rw [← mul_pow]; norm_num
  rw [hchoose, ← hasc]
  calc
    (n.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ n * (descPochhammer ℝ n).eval (s : ℝ)) *
        ((-1 : ℝ) ^ n * (descPochhammer ℝ n).eval (s : ℝ)) * ((ascPochhammer ℝ n).eval c)⁻¹
        = (((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n)) *
            (((descPochhammer ℝ n).eval (s : ℝ) / (n.factorial : ℝ)) *
              (descPochhammer ℝ n).eval (s : ℝ) / (ascPochhammer ℝ n).eval c) := by
          simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [hsign, one_mul]

private lemma ordinaryHypergeometricCoefficient_neg_natCast_self_eq_zero {s n : ℕ} (c : ℝ)
    (hn : s < n) : ordinaryHypergeometricCoefficient (-(s : ℝ)) (-(s : ℝ)) c n = 0 := by
  simp [ordinaryHypergeometricCoefficient, ascPochhammer_eval_neg_natCast_of_lt hn]

private lemma ordinaryHypergeometricCoefficient_neg_natCast_self_nonneg (s : ℕ) {c : ℝ}
    (hc : 0 < c) (n : ℕ) :
    0 ≤ ordinaryHypergeometricCoefficient (-(s : ℝ)) (-(s : ℝ)) c n := by
  by_cases hn : n ≤ s
  · rw [ordinaryHypergeometricCoefficient_neg_natCast_self c hn]
    have h1 := ascPochhammer_pos n ((s - n + 1 : ℕ) : ℝ) (by positivity)
    have h2 := ascPochhammer_pos n c hc
    positivity
  · rw [ordinaryHypergeometricCoefficient_neg_natCast_self_eq_zero c (Nat.lt_of_not_ge hn)]

/-- The harmonic polynomial
$p_1(z) = z + \overline{\eta \sum_{n=0}^s \binom{s}{n} \frac{(s-n+1)_n}{(c)_n}
\frac{z^{n+2}}{n+1}}$. -/
def harmonicPolyP1 (s : ℕ) (c : ℝ) (η : ℂ) (z : ℂ) : ℂ :=
  z + conj (η * ∑ n ∈ Finset.range (s + 1),
    (((s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
      (ascPochhammer ℝ n).eval c : ℝ) : ℂ) * (z ^ (n + 2) / ((n + 1 : ℕ) : ℂ)))

theorem harmonicPolyP1_def (s : ℕ) (c : ℝ) (η : ℂ) :
    harmonicPolyP1 s c η = fun z ↦
      z + conj (η * ∑ n ∈ Finset.range (s + 1),
        (((s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
          (ascPochhammer ℝ n).eval c : ℝ) : ℂ) * (z ^ (n + 2) / ((n + 1 : ℕ) : ℂ))) := by rfl

@[simp, grind =]
theorem harmonicPolyP1_apply (s : ℕ) (c : ℝ) (η z : ℂ) :
    harmonicPolyP1 s c η z =
      z + conj (η * ∑ n ∈ Finset.range (s + 1),
        (((s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
          (ascPochhammer ℝ n).eval c : ℝ) : ℂ) * (z ^ (n + 2) / ((n + 1 : ℕ) : ℂ))) := by rfl

/-- The harmonic polynomial
$p_2(z) = z + \overline{\eta \sum_{n=1}^s \binom{s}{n} \frac{(s-n+1)_n}{(c)_n} z^{n+1}}$
(matching $f_5$ specialized at $a = b = -s$). -/
def harmonicPolyP2 (s : ℕ) (c : ℝ) (η : ℂ) (z : ℂ) : ℂ :=
  z + conj (η * ∑ n ∈ Finset.Icc 1 s,
    (((s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
      (ascPochhammer ℝ n).eval c : ℝ) : ℂ) * z ^ (n + 1))

theorem harmonicPolyP2_def (s : ℕ) (c : ℝ) (η : ℂ) :
    harmonicPolyP2 s c η = fun z ↦
      z + conj (η * ∑ n ∈ Finset.Icc 1 s,
        (((s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
          (ascPochhammer ℝ n).eval c : ℝ) : ℂ) * z ^ (n + 1)) := by rfl

@[simp, grind =]
theorem harmonicPolyP2_apply (s : ℕ) (c : ℝ) (η z : ℂ) :
    harmonicPolyP2 s c η z =
      z + conj (η * ∑ n ∈ Finset.Icc 1 s,
        (((s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
          (ascPochhammer ℝ n).eval c : ℝ) : ℂ) * z ^ (n + 1)) := by rfl

/-- The literal $n = 0$ summation printed for $p_2(z)$ in (2.19),
$z + \overline{\eta \sum_{n=0}^s \binom{s}{n} \frac{(s-n+1)_n}{(c)_n} z^{n+1}}$. -/
def harmonicPolyP2LiteralZeroIndex (s : ℕ) (c : ℝ) (η : ℂ) (z : ℂ) : ℂ :=
  z + conj (η * ∑ n ∈ Finset.range (s + 1),
    (((s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
      (ascPochhammer ℝ n).eval c : ℝ) : ℂ) * z ^ (n + 1))

theorem harmonicPolyP2LiteralZeroIndex_def (s : ℕ) (c : ℝ) (η : ℂ) :
    harmonicPolyP2LiteralZeroIndex s c η = fun z ↦
      z + conj (η * ∑ n ∈ Finset.range (s + 1),
        (((s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
          (ascPochhammer ℝ n).eval c : ℝ) : ℂ) * z ^ (n + 1)) := by rfl

@[simp, grind =]
theorem harmonicPolyP2LiteralZeroIndex_apply (s : ℕ) (c : ℝ) (η z : ℂ) :
    harmonicPolyP2LiteralZeroIndex s c η z =
      z + conj (η * ∑ n ∈ Finset.range (s + 1),
        (((s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
          (ascPochhammer ℝ n).eval c : ℝ) : ℂ) * z ^ (n + 1)) := by rfl

/-- The harmonic polynomial
$p_3(z) = z + \overline{\eta \sum_{n=0}^s \binom{s}{n} \frac{(s-n+1)_n}{(c)_n} z^{n+2}}$. -/
def harmonicPolyP3 (s : ℕ) (c : ℝ) (η : ℂ) (z : ℂ) : ℂ :=
  z + conj (η * ∑ n ∈ Finset.range (s + 1),
    (((s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
      (ascPochhammer ℝ n).eval c : ℝ) : ℂ) * z ^ (n + 2))

theorem harmonicPolyP3_def (s : ℕ) (c : ℝ) (η : ℂ) :
    harmonicPolyP3 s c η = fun z ↦
      z + conj (η * ∑ n ∈ Finset.range (s + 1),
        (((s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
          (ascPochhammer ℝ n).eval c : ℝ) : ℂ) * z ^ (n + 2)) := by rfl

@[simp, grind =]
theorem harmonicPolyP3_apply (s : ℕ) (c : ℝ) (η z : ℂ) :
    harmonicPolyP3 s c η z =
      z + conj (η * ∑ n ∈ Finset.range (s + 1),
        (((s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
          (ascPochhammer ℝ n).eval c : ℝ) : ℂ) * z ^ (n + 2)) := by rfl

private lemma ordinaryHypergeometric_neg_natCast_self_eq_sum (s : ℕ) (c : ℝ) (z : ℂ) :
    ordinaryHypergeometric ((-(s : ℝ) : ℝ) : ℂ) ((-(s : ℝ) : ℝ) : ℂ) (c : ℂ) z =
      ∑ n ∈ Finset.range (s + 1),
        ((ordinaryHypergeometricCoefficient (-(s : ℝ)) (-(s : ℝ)) c n : ℝ) : ℂ) * z ^ n := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range (s + 1))]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_eq_mul, ← ordinaryHypergeometricCoefficient_ofReal]
  · intro n hn
    have hlt : s < n := Nat.lt_of_not_ge (fun h ↦ hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
    simp [smul_eq_mul, ascPochhammer_eval_ofReal, ascPochhammer_eval_neg_natCast_of_lt hlt]

/-- Reduction of $p_1$ to $f_4$ at $a = b = -s$. -/
theorem harmonicPolyP1_eq_hypergeomHarmonicF4 (s : ℕ) (c : ℝ) (η : ℂ) :
    harmonicPolyP1 s c η = hypergeomHarmonicF4 (-(s : ℝ)) (-(s : ℝ)) c η := by
  ext z
  simp only [harmonicPolyP1_apply, hypergeomHarmonicF4_apply]
  congr 3
  symm
  rw [tsum_eq_sum (s := Finset.range (s + 1))]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [ordinaryHypergeometricCoefficient_neg_natCast_self c
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
    push_cast; ring
  · intro n hn
    rw [ordinaryHypergeometricCoefficient_neg_natCast_self_eq_zero c
      (Nat.lt_of_not_ge (fun h ↦ hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))))]
    simp

/-- Reduction of $p_2$ to $f_5$ at $a = b = -s$. -/
theorem harmonicPolyP2_eq_hypergeomHarmonicF5 (s : ℕ) (c : ℝ) (η : ℂ) :
    harmonicPolyP2 s c η = hypergeomHarmonicF5 (-(s : ℝ)) (-(s : ℝ)) c η := by
  ext z
  simp only [harmonicPolyP2_apply, hypergeomHarmonicF5_apply]
  congr 2
  have hsplit : ∑ n ∈ Finset.range (s + 1),
      ((ordinaryHypergeometricCoefficient (-(s : ℝ)) (-(s : ℝ)) c n : ℝ) : ℂ) * z ^ n =
      1 + ∑ n ∈ Finset.Icc 1 s,
        ((ordinaryHypergeometricCoefficient (-(s : ℝ)) (-(s : ℝ)) c n : ℝ) : ℂ) * z ^ n := by
    have hset : Finset.range (s + 1) = insert 0 (Finset.Icc 1 s) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp)]
    simp [ordinaryHypergeometricCoefficient]
  rw [ordinaryHypergeometric_neg_natCast_self_eq_sum, hsplit, add_sub_cancel_left,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [ordinaryHypergeometricCoefficient_neg_natCast_self c (Finset.mem_Icc.mp hn).2]
  ring

/-- Reduction of $p_3$ to $f_6$ at $a = b = -s$. -/
theorem harmonicPolyP3_eq_hypergeomHarmonicF6 (s : ℕ) (c : ℝ) (η : ℂ) :
    harmonicPolyP3 s c η = hypergeomHarmonicF6 (-(s : ℝ)) (-(s : ℝ)) c η := by
  ext z
  simp only [harmonicPolyP3_apply, hypergeomHarmonicF6_apply]
  congr 2
  rw [ordinaryHypergeometric_neg_natCast_self_eq_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [ordinaryHypergeometricCoefficient_neg_natCast_self c
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
  ring

private lemma gaussValueAtOne_neg_natCast_self (s : ℕ) (c : ℝ) :
    gaussValueAtOne (-(s : ℝ)) (-(s : ℝ)) c =
      Real.Gamma c * Real.Gamma (c + 2 * (s : ℝ)) / (Real.Gamma (c + (s : ℝ))) ^ 2 := by
  simp only [gaussValueAtOne_apply]
  rw [show c - -(s : ℝ) - -(s : ℝ) = c + 2 * (s : ℝ) by ring,
    show c - -(s : ℝ) = c + (s : ℝ) by ring, sq]

/-- **Theorem 2.9(a) (`\label{th10}`, condition (2.16)):**
For $s \in \mathbb{N}$, $c > 0$, $\lambda > 0$, and $\eta \in \mathbb{D}$, if
$\Gamma(c)\Gamma(c + 2s) < \lambda (\Gamma(c + s))^2$, then
$p_1 \in \Omega_{\mathcal{H}}^0(\lambda)$. -/
theorem inOmegaHarmonicZero_harmonicPolyP1 {s : ℕ} {c lam : ℝ} {η : ℂ}
    (hc : 0 < c) (hlam : 0 < lam) (hη : η ∈ ball (0 : ℂ) 1)
    (hcond : Real.Gamma c * Real.Gamma (c + 2 * (s : ℝ)) < lam * (Real.Gamma (c + (s : ℝ))) ^ 2) :
    InOmegaHarmonicZero lam (harmonicPolyP1 s c η) := by
  rw [harmonicPolyP1_eq_hypergeomHarmonicF4]
  have hGc := Real.Gamma_pos_of_pos hc
  have hGcs := Real.Gamma_pos_of_pos (by positivity : 0 < c + (s : ℝ))
  have hGc2s := Real.Gamma_pos_of_pos (by positivity : 0 < c + 2 * (s : ℝ))
  have hG_pos : 0 < gaussValueAtOne (-(s : ℝ)) (-(s : ℝ)) c := by
    rw [gaussValueAtOne_neg_natCast_self]; positivity
  have hG_lt : gaussValueAtOne (-(s : ℝ)) (-(s : ℝ)) c < lam := by
    rw [gaussValueAtOne_neg_natCast_self, div_lt_iff₀ (sq_pos_of_pos hGcs)]; exact hcond
  have hη1 : ‖η‖ < 1 := mem_ball_zero_iff.mp hη
  refine inOmegaHarmonicZero_hypergeomHarmonicF4_of_nonneg (add_natCast_ne_zero_of_pos hc)
    (ordinaryHypergeometricCoefficient_neg_natCast_self_nonneg s hc)
    (by linarith [Nat.cast_nonneg (α := ℝ) s]) hlam ?_
  calc
    ‖η‖ * gaussValueAtOne (-(s : ℝ)) (-(s : ℝ)) c
        ≤ 1 * gaussValueAtOne (-(s : ℝ)) (-(s : ℝ)) c := by gcongr
    _ < lam := by rwa [one_mul]

/-- **Theorem 2.9(b) (`\label{th10}`, condition (2.17)):**
For $s \in \mathbb{N}$, $c > 0$ with $1 < c + 2s$, $\lambda > 0$, and $\eta \in \mathbb{D}$, if
$s^2 \Gamma(c)\Gamma(c + 2s) < \lambda (c + 2s - 1) (\Gamma(c + s))^2$, then
$p_2 \in \Omega_{\mathcal{H}}^0(\lambda)$. -/
theorem inOmegaHarmonicZero_harmonicPolyP2 {s : ℕ} {c lam : ℝ} {η : ℂ}
    (hc : 0 < c) (hc2s : 1 < c + 2 * (s : ℝ)) (hlam : 0 < lam) (hη : η ∈ ball (0 : ℂ) 1)
    (hcond : (s : ℝ) ^ 2 * (Real.Gamma c * Real.Gamma (c + 2 * (s : ℝ))) <
      lam * (c + 2 * (s : ℝ) - 1) * (Real.Gamma (c + (s : ℝ))) ^ 2) :
    InOmegaHarmonicZero lam (harmonicPolyP2 s c η) := by
  rw [harmonicPolyP2_eq_hypergeomHarmonicF5]
  have hcab : 0 < c - -(s : ℝ) - -(s : ℝ) - 1 := by linarith
  have hGc := Real.Gamma_pos_of_pos hc
  have hGcs := Real.Gamma_pos_of_pos (by positivity : 0 < c + (s : ℝ))
  have hGc2s := Real.Gamma_pos_of_pos (by positivity : 0 < c + 2 * (s : ℝ))
  have hdenom : 0 < (c + 2 * (s : ℝ) - 1) * (Real.Gamma (c + (s : ℝ))) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos hGcs)
  have hval_eq :
      (-(s : ℝ) * -(s : ℝ) / (c - -(s : ℝ) - -(s : ℝ) - 1)) *
        gaussValueAtOne (-(s : ℝ)) (-(s : ℝ)) c =
      (s : ℝ) ^ 2 * (Real.Gamma c * Real.Gamma (c + 2 * (s : ℝ))) /
        ((c + 2 * (s : ℝ) - 1) * (Real.Gamma (c + (s : ℝ))) ^ 2) := by
    rw [gaussValueAtOne_neg_natCast_self,
      show c - -(s : ℝ) - -(s : ℝ) - 1 = c + 2 * (s : ℝ) - 1 by ring]
    field_simp [hGcs.ne', show c + 2 * (s : ℝ) - 1 ≠ 0 by linarith]
  have hval_nonneg : 0 ≤ (-(s : ℝ) * -(s : ℝ) / (c - -(s : ℝ) - -(s : ℝ) - 1)) *
      gaussValueAtOne (-(s : ℝ)) (-(s : ℝ)) c := by rw [hval_eq]; positivity
  have hval_lt : (-(s : ℝ) * -(s : ℝ) / (c - -(s : ℝ) - -(s : ℝ) - 1)) *
      gaussValueAtOne (-(s : ℝ)) (-(s : ℝ)) c < lam := by
    rw [hval_eq, div_lt_iff₀ hdenom]; linarith
  have hη1 : ‖η‖ < 1 := mem_ball_zero_iff.mp hη
  refine inOmegaHarmonicZero_hypergeomHarmonicF5_of_nonneg (add_natCast_ne_zero_of_pos hc)
    (ordinaryHypergeometricCoefficient_neg_natCast_self_nonneg s hc) hcab hlam ?_
  calc
    ‖η‖ * ((-(s : ℝ) * -(s : ℝ) / (c - -(s : ℝ) - -(s : ℝ) - 1)) *
        gaussValueAtOne (-(s : ℝ)) (-(s : ℝ)) c)
        ≤ 1 * ((-(s : ℝ) * -(s : ℝ) / (c - -(s : ℝ) - -(s : ℝ) - 1)) *
            gaussValueAtOne (-(s : ℝ)) (-(s : ℝ)) c) := by gcongr
    _ < lam := by rwa [one_mul]

/-- **Theorem 2.9(c) (`\label{th10}`, condition (2.18)):**
For $s \in \mathbb{N}$, $c > 0$ with $1 < c + 2s$, $\lambda > 0$, and $\eta \in \mathbb{D}$, if
$(c + s^2 + 2s - 1) \Gamma(c)\Gamma(c + 2s) < \lambda (c + 2s - 1) (\Gamma(c + s))^2$, then
$p_3 \in \Omega_{\mathcal{H}}^0(\lambda)$. -/
theorem inOmegaHarmonicZero_harmonicPolyP3 {s : ℕ} {c lam : ℝ} {η : ℂ}
    (hc : 0 < c) (hc2s : 1 < c + 2 * (s : ℝ)) (hlam : 0 < lam) (hη : η ∈ ball (0 : ℂ) 1)
    (hcond : (c + (s : ℝ) ^ 2 + 2 * (s : ℝ) - 1) * (Real.Gamma c * Real.Gamma (c + 2 * (s : ℝ))) <
      lam * (c + 2 * (s : ℝ) - 1) * (Real.Gamma (c + (s : ℝ))) ^ 2) :
    InOmegaHarmonicZero lam (harmonicPolyP3 s c η) := by
  rw [harmonicPolyP3_eq_hypergeomHarmonicF6]
  have hcab : 0 < c - -(s : ℝ) - -(s : ℝ) - 1 := by linarith
  have hGc := Real.Gamma_pos_of_pos hc
  have hGcs := Real.Gamma_pos_of_pos (by positivity : 0 < c + (s : ℝ))
  have hGc2s := Real.Gamma_pos_of_pos (by positivity : 0 < c + 2 * (s : ℝ))
  have hdenom : 0 < (c + 2 * (s : ℝ) - 1) * (Real.Gamma (c + (s : ℝ))) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_pos hGcs)
  have hval_eq :
      (-(s : ℝ) * -(s : ℝ) / (c - -(s : ℝ) - -(s : ℝ) - 1) + 1) *
        gaussValueAtOne (-(s : ℝ)) (-(s : ℝ)) c =
      (c + (s : ℝ) ^ 2 + 2 * (s : ℝ) - 1) * (Real.Gamma c * Real.Gamma (c + 2 * (s : ℝ))) /
        ((c + 2 * (s : ℝ) - 1) * (Real.Gamma (c + (s : ℝ))) ^ 2) := by
    rw [gaussValueAtOne_neg_natCast_self,
      show c - -(s : ℝ) - -(s : ℝ) - 1 = c + 2 * (s : ℝ) - 1 by ring]
    have hne : c + 2 * (s : ℝ) - 1 ≠ 0 := by linarith
    rw [div_add_one hne, div_mul_div_comm]
    congr 1; ring
  have hval_nonneg : 0 ≤ (-(s : ℝ) * -(s : ℝ) / (c - -(s : ℝ) - -(s : ℝ) - 1) + 1) *
      gaussValueAtOne (-(s : ℝ)) (-(s : ℝ)) c := by
    rw [hval_eq]; have : 0 < c + (s : ℝ) ^ 2 + 2 * (s : ℝ) - 1 := by nlinarith
    positivity
  have hval_lt : (-(s : ℝ) * -(s : ℝ) / (c - -(s : ℝ) - -(s : ℝ) - 1) + 1) *
      gaussValueAtOne (-(s : ℝ)) (-(s : ℝ)) c < lam := by
    rw [hval_eq, div_lt_iff₀ hdenom]; linarith
  have hη1 : ‖η‖ < 1 := mem_ball_zero_iff.mp hη
  refine inOmegaHarmonicZero_hypergeomHarmonicF6_of_nonneg (add_natCast_ne_zero_of_pos hc)
    (ordinaryHypergeometricCoefficient_neg_natCast_self_nonneg s hc) hcab hlam ?_
  calc
    ‖η‖ * ((-(s : ℝ) * -(s : ℝ) / (c - -(s : ℝ) - -(s : ℝ) - 1) + 1) *
        gaussValueAtOne (-(s : ℝ)) (-(s : ℝ)) c)
        ≤ 1 * ((-(s : ℝ) * -(s : ℝ) / (c - -(s : ℝ) - -(s : ℝ) - 1) + 1) *
            gaussValueAtOne (-(s : ℝ)) (-(s : ℝ)) c) := by gcongr
    _ < lam := by rwa [one_mul]

/-- **Erratum counterexample for the literal $n = 0$ lower index in (2.19):**
For any $s \in \mathbb{N}$, $c > 0$, $\lambda > 0$, and $\eta \in \mathbb{D} \setminus \{0\}$,
the literal $n = 0$ summation `harmonicPolyP2LiteralZeroIndex s c η` has co-analytic derivative
$\bar{\eta} \ne 0$ at the origin and hence does not belong to $\Omega_{\mathcal{H}}^0(\lambda)$.
-/
theorem not_inOmegaHarmonicZero_harmonicPolyP2LiteralZeroIndex {s : ℕ} {c lam : ℝ} {η : ℂ}
    (_hc : 0 < c) (_hlam : 0 < lam) (_hη : η ∈ ball (0 : ℂ) 1) (hη0 : η ≠ 0) :
    ¬ InOmegaHarmonicZero lam (harmonicPolyP2LiteralZeroIndex s c η) := by
  let g : ℂ → ℂ := fun z ↦ η * ∑ n ∈ Finset.range (s + 1),
    (((s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
      (ascPochhammer ℝ n).eval c : ℝ) : ℂ) * z ^ (n + 1)
  have hg_deriv : HasDerivAt g
      (η * ∑ n ∈ Finset.range (s + 1),
        (((s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
          (ascPochhammer ℝ n).eval c : ℝ) : ℂ) * (((n + 1 : ℕ) : ℂ) * (0 : ℂ) ^ n)) 0 := by
    have hsum := HasDerivAt.fun_sum (u := Finset.range (s + 1)) (x := (0 : ℂ)) fun n _ ↦ by
      simpa only [Nat.add_sub_cancel] using (hasDerivAt_pow (n + 1) (0 : ℂ)).const_mul
        ((((s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
          (ascPochhammer ℝ n).eval c : ℝ) : ℂ))
    exact hsum.const_mul η
  have hdg0 : deriv g 0 = η := by
    rw [hg_deriv.deriv]
    have hsplit : Finset.range (s + 1) = insert 0 (Finset.Icc 1 s) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hrest : ∑ n ∈ Finset.Icc 1 s,
        (((s.choose n : ℝ) * (ascPochhammer ℝ n).eval ((s - n + 1 : ℕ) : ℝ) /
          (ascPochhammer ℝ n).eval c : ℝ) : ℂ) * (((n + 1 : ℕ) : ℂ) * (0 : ℂ) ^ n) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
        simp [zero_pow hn0]
    rw [hrest, add_zero]
    simp
  intro hmem
  rw [harmonicPolyP2LiteralZeroIndex_def] at hmem
  have hbar0 : planarWirtingerDerivBar (fun z ↦ id z + conj (g z)) 0 = 0 :=
    ((inOmegaHarmonicZero_iff.mp hmem).2.1).planarWirtingerDerivBar_zero
  rw [planarWirtingerDerivBar_add_conj differentiableAt_id hg_deriv.differentiableAt, hdg0,
    map_eq_zero] at hbar0
  exact hη0 hbar0

/-- Joint non-vacuity witness for Theorem 2.9(b) and the literal $n = 0$ counterexample:
there exist $s \ge 1$, $c > 0$, $\lambda > 0$, and $\eta \in \mathbb{D} \setminus \{0\}$
satisfying condition (2.17) such that `harmonicPolyP2 s c η` belongs to
$\Omega_{\mathcal{H}}^0(\lambda)$ while `harmonicPolyP2LiteralZeroIndex s c η` does not. -/
theorem exists_counterexample_harmonicPolyP2LiteralZeroIndex :
    ∃ (s : ℕ) (c lam : ℝ) (η : ℂ),
      1 ≤ s ∧ 0 < c ∧ 0 < lam ∧ η ∈ ball (0 : ℂ) 1 ∧ η ≠ 0 ∧
      (s : ℝ) ^ 2 * (Real.Gamma c * Real.Gamma (c + 2 * (s : ℝ))) <
        lam * (c + 2 * (s : ℝ) - 1) * (Real.Gamma (c + (s : ℝ))) ^ 2 ∧
      InOmegaHarmonicZero lam (harmonicPolyP2 s c η) ∧
      ¬ InOmegaHarmonicZero lam (harmonicPolyP2LiteralZeroIndex s c η) := by
  have hη : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hcond : ((1 : ℕ) : ℝ) ^ 2 * (Real.Gamma 3 * Real.Gamma (3 + 2 * ((1 : ℕ) : ℝ))) <
      (1 / 2 : ℝ) * (3 + 2 * ((1 : ℕ) : ℝ) - 1) * (Real.Gamma (3 + ((1 : ℕ) : ℝ))) ^ 2 := by
    have h3 : Real.Gamma (3 : ℝ) = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have h4 : Real.Gamma (4 : ℝ) = 6 := by
      rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have h5 : Real.Gamma (5 : ℝ) = 24 := by
      rw [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [show (3 : ℝ) + 2 * ((1 : ℕ) : ℝ) = 5 by norm_num,
      show (3 : ℝ) + ((1 : ℕ) : ℝ) = 4 by norm_num, h3, h4, h5]
    norm_num
  exact ⟨1, 3, 1 / 2, (1 / 2 : ℂ), le_rfl, by norm_num, by norm_num, hη, by norm_num, hcond,
    inOmegaHarmonicZero_harmonicPolyP2 (by norm_num) (by norm_num) (by norm_num) hη hcond,
    not_inOmegaHarmonicZero_harmonicPolyP2LiteralZeroIndex (by norm_num) (by norm_num) hη
      (by norm_num)⟩

end Papers.arxiv_2406_13311

end
