module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Hamil, B. C. Lütfüoğlu, M. Merad,
   "Dunkl-Schrodinger Equation in Higher Dimension", arXiv:2409.12653 (v1),
   https://arxiv.org/abs/2409.12653, DOI: https://doi.org/10.1088/1402-4896/ada9b2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Real Confluent Hypergeometric ODE and Generalized Laguerre Reduction

Bridges `SpecialFunctions.confluentHypergeometric` (`₁F₁`) over `ℝ` to `Complex.kummerM`
from `PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer` and to
`Polynomial.genLaguerre` from `PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre`,
yielding Kummer's real second-order ODE and the polynomial truncation identity when `a = -n`.

## Main declarations

* `Papers.arxiv_2409_12653.confluentHypergeometric_eq_kummerM_re`: real/complex bridge.
* `Papers.arxiv_2409_12653.contDiff_confluentHypergeometric_real`,
  `Papers.arxiv_2409_12653.hasDerivAt_confluentHypergeometric_real`,
  `Papers.arxiv_2409_12653.confluentHypergeometric_ode_real`: smoothness, first derivative,
  and Kummer's differential equation over `ℝ`.
* `Papers.arxiv_2409_12653.confluentHypergeometric_neg_nat_eq_genLaguerre`: exact identity
  `₁F₁ (-n) b x = (n ! / (b)_n) * L_n^{(b - 1)}(x)` when `(b)_n ≠ 0`.

## Source correspondence

Used in Sections 3 and 4 of `main.tex` (arXiv:2409.12653v1),
Eqs. (`pot3`, `main.tex:479`) and (`main.tex:613-622`), where the confluent hypergeometric
function reduces to generalized Laguerre polynomials when the upper parameter is `-n`.
-/

public section

noncomputable section

open Finset Filter
open scoped Nat Topology

namespace Papers.arxiv_2409_12653

section RealKummerBridge

private lemma hasDerivAt_ofReal_comp {F : ℂ → ℂ} {F' : ℂ} {x : ℝ}
    (hF : HasDerivAt F F' (x : ℂ)) :
    HasDerivAt (fun t : ℝ ↦ (F (t : ℂ)).re) F'.re x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ F (t : ℂ)) F' x := hF.comp_ofReal
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1

private lemma complex_hb_of_real_hb {b : ℝ} (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -b) :
    ∀ n : ℕ, (b : ℂ) + (n : ℂ) ≠ 0 := by
  intro n hn
  have hre := congrArg Complex.re hn
  simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
  exact hb n (by linarith)

private lemma ascPochhammer_eval_ofReal (n : ℕ) (r : ℝ) :
    (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (r : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih]
    push_cast
    rfl

private lemma coeff_real_eq (a b : ℝ) (n : ℕ) :
    SpecialFunctions.confluentHypergeometricCoefficient a b n =
      (n !⁻¹ : ℝ) * (ascPochhammer ℝ n).eval a * ((ascPochhammer ℝ n).eval b)⁻¹ := rfl

/-- On `ℝ`, when `b ∉ -ℕ`, `(SpecialFunctions.confluentHypergeometric a b x : ℂ)` equals
`Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ)`. -/
theorem confluentHypergeometric_ofReal_eq_kummerM (a : ℝ) {b : ℝ}
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -b) (x : ℝ) :
    ((SpecialFunctions.confluentHypergeometric a b x : ℝ) : ℂ) =
      Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ) := by
  have hs := SpecialFunctions.summable_confluentHypergeometric (𝔸 := ℝ) a b hb x
  have hsum : HasSum (fun n : ℕ ↦
      SpecialFunctions.confluentHypergeometricCoefficient a b n • x ^ n)
      (SpecialFunctions.confluentHypergeometric a b x) := by
    rw [SpecialFunctions.confluentHypergeometric_eq_tsum]
    exact hs.hasSum
  have hcmap := Complex.ofRealCLM.hasSum hsum
  have hk := Complex.hasSum_kummerM (a : ℂ) (complex_hb_of_real_hb hb) (x : ℂ)
  refine hcmap.unique (hk.congr_fun fun n ↦ ?_)
  rw [Complex.ofRealCLM_apply, smul_eq_mul, coeff_real_eq]
  push_cast
  rw [ascPochhammer_eval_ofReal, ascPochhammer_eval_ofReal]
  ring

/-- Real part of `Complex.kummerM` equals `SpecialFunctions.confluentHypergeometric` on `ℝ`. -/
theorem confluentHypergeometric_eq_kummerM_re (a : ℝ) {b : ℝ}
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -b) (x : ℝ) :
    SpecialFunctions.confluentHypergeometric a b x =
      (Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ)).re := by
  have h := congrArg Complex.re (confluentHypergeometric_ofReal_eq_kummerM a hb x)
  simpa using h

/-- For `b ∉ -ℕ`, `x ↦ ₁F₁ a b x` is `C^∞` on `ℝ`. -/
theorem contDiff_confluentHypergeometric_real (a : ℝ) {b : ℝ}
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -b) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ SpecialFunctions.confluentHypergeometric a b x) := by
  have heq : (fun x : ℝ ↦ SpecialFunctions.confluentHypergeometric a b x) =
      fun x : ℝ ↦ Complex.reCLM (Complex.kummerM (a : ℂ) (b : ℂ) (Complex.ofRealCLM x)) := by
    ext x; exact confluentHypergeometric_eq_kummerM_re a hb x
  rw [heq]
  have hcomp : AnalyticOnNhd ℝ
      (fun x : ℝ ↦ Complex.kummerM (a : ℂ) (b : ℂ) (Complex.ofRealCLM x)) Set.univ := by
    intro x _
    have ha := Complex.analyticOnNhd_kummerM (a : ℂ) (complex_hb_of_real_hb hb)
      (x : ℂ) (Set.mem_univ _)
    exact (ha.restrictScalars).comp (Complex.ofRealCLM.analyticAt x)
  exact Complex.reCLM.contDiff.comp (contDiffOn_univ.mp (hcomp.contDiffOn uniqueDiffOn_univ))

/-- Derivative formula over `ℝ`: for `b ∉ -ℕ`,
`d/dx ₁F₁(a; b; x) = (a / b) * ₁F₁(a + 1; b + 1; x)`. -/
theorem hasDerivAt_confluentHypergeometric_real (a : ℝ) {b : ℝ}
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -b) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ SpecialFunctions.confluentHypergeometric a b t)
      (a / b * SpecialFunctions.confluentHypergeometric (a + 1) (b + 1) x) x := by
  have hb1 : ∀ kn : ℕ, (kn : ℝ) ≠ -(b + 1) := fun kn h ↦
    hb (kn + 1) (by push_cast; linarith)
  have heq : (fun t : ℝ ↦ SpecialFunctions.confluentHypergeometric a b t) =
      fun t : ℝ ↦ (Complex.kummerM (a : ℂ) (b : ℂ) (t : ℂ)).re :=
    funext (confluentHypergeometric_eq_kummerM_re a hb)
  rw [heq]
  have hd := hasDerivAt_ofReal_comp
    (Complex.hasDerivAt_kummerM (a : ℂ) (complex_hb_of_real_hb hb) (x : ℂ))
  refine hd.congr_deriv ?_
  have hk1 := confluentHypergeometric_ofReal_eq_kummerM (a + 1) hb1 x
  push_cast at hk1
  rw [← hk1]
  have hof : (((a / b * SpecialFunctions.confluentHypergeometric (a + 1) (b + 1) x : ℝ) : ℂ)).re =
      a / b * SpecialFunctions.confluentHypergeometric (a + 1) (b + 1) x := Complex.ofReal_re _
  rw [← hof]
  congr 1
  push_cast
  ring

/-- Derivative expression for `₁F₁ a b` over `ℝ`. -/
theorem deriv_confluentHypergeometric_real (a : ℝ) {b : ℝ}
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -b) (x : ℝ) :
    deriv (fun t : ℝ ↦ SpecialFunctions.confluentHypergeometric a b t) x =
      a / b * SpecialFunctions.confluentHypergeometric (a + 1) (b + 1) x :=
  (hasDerivAt_confluentHypergeometric_real a hb x).deriv

/-- **Kummer's confluent hypergeometric ODE over `ℝ`**: for any `a : ℝ`, `b ∉ -ℕ`, and `x : ℝ`,
`x * (₁F₁ a b)''(x) + (b - x) * (₁F₁ a b)'(x) - a * ₁F₁ a b x = 0`. -/
theorem confluentHypergeometric_ode_real (a : ℝ) {b : ℝ}
    (hb : ∀ kn : ℕ, (kn : ℝ) ≠ -b) (x : ℝ) :
    x * deriv (deriv (fun t : ℝ ↦ SpecialFunctions.confluentHypergeometric a b t)) x +
        (b - x) * deriv (fun t : ℝ ↦ SpecialFunctions.confluentHypergeometric a b t) x -
        a * SpecialFunctions.confluentHypergeometric a b x = 0 := by
  have hb1 : ∀ kn : ℕ, (kn : ℝ) ≠ -(b + 1) := fun kn h ↦
    hb (kn + 1) (by push_cast; linarith)
  have hb2 : ∀ kn : ℕ, (kn : ℝ) ≠ -(b + 2) := fun kn h ↦
    hb (kn + 2) (by push_cast; linarith)
  have hd1 : deriv (fun t : ℝ ↦ SpecialFunctions.confluentHypergeometric a b t) =
      fun t : ℝ ↦ a / b * SpecialFunctions.confluentHypergeometric (a + 1) (b + 1) t :=
    funext (deriv_confluentHypergeometric_real a hb)
  have hd2 : deriv (deriv (fun t : ℝ ↦ SpecialFunctions.confluentHypergeometric a b t)) x =
      a / b * ((a + 1) / (b + 1) *
        SpecialFunctions.confluentHypergeometric (a + 2) (b + 2) x) := by
    rw [hd1, deriv_const_mul _
      (hasDerivAt_confluentHypergeometric_real (a + 1) hb1 x).differentiableAt,
      deriv_confluentHypergeometric_real (a + 1) hb1 x]
    rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring]
  have hcode := Complex.kummerM_ode (a : ℂ) (complex_hb_of_real_hb hb) (x : ℂ)
  have hck1 : deriv (Complex.kummerM (a : ℂ) (b : ℂ)) =
      fun z : ℂ ↦ (a : ℂ) / (b : ℂ) * Complex.kummerM ((a : ℂ) + 1) ((b : ℂ) + 1) z :=
    funext (Complex.deriv_kummerM (a : ℂ) (complex_hb_of_real_hb hb))
  have hcd_diff : DifferentiableAt ℂ (Complex.kummerM ((a : ℂ) + 1) ((b : ℂ) + 1)) (x : ℂ) := by
    have hd := Complex.hasDerivAt_kummerM (a + 1) (complex_hb_of_real_hb hb1) (x : ℂ)
    push_cast at hd
    exact hd.differentiableAt
  have hck2 : deriv (deriv (Complex.kummerM (a : ℂ) (b : ℂ))) (x : ℂ) =
      (a : ℂ) / (b : ℂ) * (((a : ℂ) + 1) / ((b : ℂ) + 1) *
        Complex.kummerM ((a : ℂ) + 2) ((b : ℂ) + 2) (x : ℂ)) := by
    rw [hck1, deriv_const_mul _ hcd_diff]
    have hd := Complex.deriv_kummerM (a + 1) (complex_hb_of_real_hb hb1) (x : ℂ)
    push_cast at hd
    rw [hd, show (a : ℂ) + 1 + 1 = (a : ℂ) + 2 by ring,
      show (b : ℂ) + 1 + 1 = (b : ℂ) + 2 by ring]
  rw [hck2, hck1] at hcode
  have h0 := confluentHypergeometric_ofReal_eq_kummerM a hb x
  have h1 := confluentHypergeometric_ofReal_eq_kummerM (a + 1) hb1 x
  have h2 := confluentHypergeometric_ofReal_eq_kummerM (a + 2) hb2 x
  push_cast at h1 h2
  dsimp only at hcode
  rw [← h0, ← h1, ← h2] at hcode
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_div]
    at hcode
  rw [hd2, deriv_confluentHypergeometric_real a hb x]
  exact_mod_cast hcode

end RealKummerBridge

section NegativeIntLaguerre

private lemma ascPochhammer_eval_neg_nat_real (n k : ℕ) :
    (ascPochhammer ℝ k).eval (-(n : ℝ)) =
      if k ≤ n then (-1 : ℝ) ^ k * (n ! : ℝ) / ((n - k)! : ℝ) else 0 := by
  induction k with
  | zero =>
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp [div_self hn_ne]
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih]
    by_cases hk : k + 1 ≤ n
    · rw [ite_eq_left (Nat.le_of_succ_le hk), ite_eq_left hk]
      have hfac1 : ((n - (k + 1))! : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (n - (k + 1)).factorial_ne_zero
      have hsub_ne : ((n - (k + 1) : ℕ) : ℝ) + 1 ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (n - (k + 1))
      rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        show -(n : ℝ) + (k : ℝ) = -(((n - (k + 1) : ℕ) : ℝ) + 1) by
          rw [Nat.cast_sub hk]; push_cast; ring, pow_succ]
      push_cast; field_simp [hfac1, hsub_ne]
    · rw [ite_eq_right hk]
      by_cases hk' : k ≤ n
      · obtain rfl : k = n := by omega
        simp
      · simp [ite_eq_right hk']

private lemma ascPochhammer_eval_add_nat (b : ℝ) (k m : ℕ) :
    (ascPochhammer ℝ (k + m)).eval b =
      (ascPochhammer ℝ k).eval b * (ascPochhammer ℝ m).eval (b + (k : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show k + (m + 1) = (k + m) + 1 by omega, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ih]
    push_cast
    ring

private lemma factorial_mul_choose_eq_ascPochhammer_real (r : ℝ) (m : ℕ) :
    (m ! : ℝ) * Ring.choose (r + (m : ℝ) - 1) m = (ascPochhammer ℝ m).eval r := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    have hsucc : (ascPochhammer ℝ (m + 1)).eval r = r * (ascPochhammer ℝ m).eval (r + 1) := by
      have hev := ascPochhammer_eval_add_nat r 1 m
      rw [add_comm 1 m] at hev
      simpa [ascPochhammer_one, add_comm (1 : ℝ) r] using hev
    rw [hsucc, ← ih (r + 1)]
    have hch := Ring.choose_smul_choose (r + ((m + 1 : ℕ) : ℝ) - 1) (show m ≤ m + 1 by omega)
    rw [show m + 1 - m = 1 by omega, Nat.choose_succ_self_right, Ring.choose_one_right,
      nsmul_eq_mul] at hch
    have hr1 : r + ((m + 1 : ℕ) : ℝ) - 1 - (m : ℝ) = r := by push_cast; ring
    have hr2 : r + ((m + 1 : ℕ) : ℝ) - 1 = (r + 1) + (m : ℝ) - 1 := by push_cast; ring
    rw [hr1] at hch
    rw [← hr2, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (m ! : ℝ) * hch

private lemma ring_choose_eq_ascPochhammer_div_real (b : ℝ) {n k : ℕ} (hk : k ≤ n)
    (hb : ∀ j < n, b + (j : ℝ) ≠ 0) :
    Ring.choose (b - 1 + (n : ℝ)) (n - k) / (ascPochhammer ℝ n).eval b =
      1 / (((n - k)! : ℝ) * (ascPochhammer ℝ k).eval b) := by
  have hfc : (((n - k)! : ℝ) * Ring.choose (b - 1 + (n : ℝ)) (n - k)) =
      (ascPochhammer ℝ (n - k)).eval (b + (k : ℝ)) := by
    rw [show b - 1 + (n : ℝ) = (b + (k : ℝ)) + ((n - k : ℕ) : ℝ) - 1 by
      rw [Nat.cast_sub hk]; ring]
    exact factorial_mul_choose_eq_ascPochhammer_real (b + (k : ℝ)) (n - k)
  have hsplit := ascPochhammer_eval_add_nat b k (n - k)
  rw [Nat.add_sub_of_le hk] at hsplit
  have hb_ne : ∀ m ≤ n, (ascPochhammer ℝ m).eval b ≠ 0 := fun m hm ↦ by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, hj, hjb⟩
    exact hb j (lt_of_lt_of_le hj hm) (by linear_combination hjb)
  rw [div_eq_div_iff (hb_ne n le_rfl)
    (mul_ne_zero (Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero) (hb_ne k hk)),
    one_mul, hsplit, ← hfc]
  ring

/-- **Polynomial truncation / generalized Laguerre reduction**: when `a = -(n : ℝ)` and
`b + j ≠ 0` for all `j < n`, Kummer's confluent hypergeometric function equals a scaled
generalized Laguerre polynomial:
`₁F₁ (-n) b x = (n ! / (b)_n) * L_n^{(b - 1)}(x)`. -/
theorem confluentHypergeometric_neg_nat_eq_genLaguerre {b : ℝ}
    (n : ℕ) (hb : ∀ j < n, b + (j : ℝ) ≠ 0) (x : ℝ) :
    SpecialFunctions.confluentHypergeometric (-(n : ℝ)) b x =
      (n ! : ℝ) / (ascPochhammer ℝ n).eval b *
        (Polynomial.genLaguerre ℝ (b - 1) n).eval x := by
  rw [SpecialFunctions.confluentHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_sum (s := range (n + 1))]
  · rw [Polynomial.genLaguerre_def, Polynomial.eval_finsetSum, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [smul_eq_mul, coeff_real_eq, ascPochhammer_eval_neg_nat_real, ite_eq_left hkn]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hch := ring_choose_eq_ascPochhammer_div_real b hkn hb
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hnk_ne : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
    have hpn_ne : (ascPochhammer ℝ n).eval b ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, hj, hjb⟩; exact hb j hj (by linear_combination hjb)
    have hpk_ne : (ascPochhammer ℝ k).eval b ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, hj, hjb⟩; exact hb j (lt_of_lt_of_le hj hkn) (by linear_combination hjb)
    calc
      (k !⁻¹ : ℝ) * ((-1 : ℝ) ^ k * (n ! : ℝ) / ((n - k)! : ℝ)) *
          ((ascPochhammer ℝ k).eval b)⁻¹ * x ^ k
        = ((-1 : ℝ) ^ k * (n ! : ℝ) / (k ! : ℝ)) *
            (1 / (((n - k)! : ℝ) * (ascPochhammer ℝ k).eval b)) * x ^ k := by
          field_simp [hk_ne, hnk_ne, hpk_ne]
      _ = ((-1 : ℝ) ^ k * (n ! : ℝ) / (k ! : ℝ)) *
            (Ring.choose (b - 1 + (n : ℝ)) (n - k) /
              (ascPochhammer ℝ n).eval b) * x ^ k := by
          rw [hch]
      _ = (n ! : ℝ) / (ascPochhammer ℝ n).eval b *
            ((-1 : ℝ) ^ k * Ring.choose (b - 1 + (n : ℝ)) (n - k) / (k ! : ℝ) * x ^ k) := by
          field_simp [hk_ne, hpn_ne]
  · intro k hk
    rw [mem_range, not_lt] at hk
    rw [smul_eq_mul, coeff_real_eq, ascPochhammer_eval_neg_nat_real,
      ite_eq_right (by omega : ¬ k ≤ n)]
    ring

end NegativeIntLaguerre

end Papers.arxiv_2409_12653
