module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Curcio, G. Dattoli, E. Di Palma, P.
   Natalini, P. E. Ricci, "Nearly cosine series and generalized trigonometric functions",
   arXiv:2410.22850 (v2), https://arxiv.org/abs/2410.22850. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22850.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Power-Umbral Generalized Cosine `os_m^{(ν)}` (Section 3, Eqs 16–18)

Formalization of the power-umbral generalized cosine function `os_m^{(ν)}` in Section 3
(`main.tex:312-334`) of Curcio, Dattoli, Di Palma, Natalini, and Ricci (`arXiv:2410.22850v2`):

1. Borel/Laplace representation `nearlyCosPower_eq_borel_integral` (Eq 16).
2. Eq (17) erratum disproof (`eq17_literal_disproof`; missing `r!`).
3. Global `m = 1, ν = 2` identity `nearlyCosPower_one_two_eq` refuting unrestricted Eq (18)
   (`eq18_unrestricted_disproof`, `not_integrable_nearlyCosPower_one_two`).
4. Repaired Beta–`₂F₁` cosine representation `nearlyCosPower_eq_cos_integral` and improper
   integral `tendsto_integral_nearlyCosPower_atTop` for `0 < m` and `1 / 2 < ν < m + 1`.

## Source correspondence & errata

* `main.tex` (`arXiv:2410.22850v2`):
  `\label{GrindEQ__16_}` (`nearlyCosPowerBorelKernel`, `nearlyCosPower_eq_borel_integral`),
  `\label{GrindEQ__17_}` (`eq17LiteralRHS`, `eq17_literal_disproof`; omits `r!`),
  `\label{GrindEQ__18_}` (`nearlyCosPower_one_two_eq`, `eq18_unrestricted_disproof`,
  `nearlyCosPowerWeight`, `nearlyCosPower_eq_cos_integral`,
  `tendsto_integral_nearlyCosPower_atTop`, `tendsto_integral_nearlyCosPower_one_atTop`; omits
  `1 / 2 < ν < m + 1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22850

open Filter Finset MeasureTheory Polynomial Topology
open scoped Asymptotics Interval Nat

/-! ### 1. Private Helpers -/

private lemma ascPochhammer_eval_add_mul' {R : Type*} [CommSemiring R] (a : R) (m n : ℕ) :
    (ascPochhammer R (m + n)).eval a =
      (ascPochhammer R m).eval a * (ascPochhammer R n).eval (a + (m : R)) := by
  have hm : (X + (m : R[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ R) := by simp
  rw [← ascPochhammer_mul, eval_mul, hm, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_eval_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by linarith)

private lemma ascPochhammer_eval_mono_left {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (ascPochhammer ℝ n).eval a ≤ (ascPochhammer ℝ n).eval b := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity) ((ascPochhammer_eval_nonneg ha k).trans ih)

private lemma ascPochhammer_eval_nat_div_factorial_le {N : ℕ} (hN : 1 ≤ N) (r : ℕ) :
    (ascPochhammer ℝ r).eval (N : ℝ) / (r ! : ℝ) ≤ (N : ℝ) ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hstep : ((N : ℝ) + k) / ((k : ℝ) + 1) ≤ N :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, mul_comm (k + 1), Nat.cast_mul,
      mul_div_mul_comm, pow_succ]
    push_cast; exact mul_le_mul ih hstep (by positivity) (by positivity)

private lemma abs_ascPochhammer_eval_two_mul_ge {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) :
    ∃ K : ℕ, 0 < |(ascPochhammer ℝ (2 * K)).eval (1 + m)| ∧ ∀ n : ℕ,
      |(ascPochhammer ℝ (2 * K)).eval (1 + m)| * (n ! : ℝ) ≤
        |(ascPochhammer ℝ (2 * (K + n))).eval (1 + m)| := by
  obtain ⟨K, hK⟩ := exists_nat_gt (-m)
  refine ⟨K, abs_pos.mpr (by rw [add_comm 1 m]; exact ascPochhammer_eval_add_one_ne_zero hm _),
    fun n ↦ ?_⟩
  have hbase0 : (0 : ℝ) ≤ 1 + m + ((2 * K : ℕ) : ℝ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) K]
  have hge : (n ! : ℝ) ≤ |(ascPochhammer ℝ (2 * n)).eval (1 + m + ((2 * K : ℕ) : ℝ))| := by
    rw [abs_of_nonneg (ascPochhammer_eval_nonneg hbase0 _)]
    calc (n ! : ℝ) ≤ ((2 * n)! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
      _ = (ascPochhammer ℝ (2 * n)).eval 1 := (ascPochhammer_eval_one ℝ (2 * n)).symm
      _ ≤ _ := ascPochhammer_eval_mono_left zero_le_one (by push_cast; linarith) (2 * n)
  rw [show 2 * (K + n) = 2 * K + 2 * n by ring, ascPochhammer_eval_add_mul', abs_mul]
  exact mul_le_mul_of_nonneg_left hge (abs_nonneg _)

private lemma tsum_le_sum_range_of_pair_nonpos {f : ℕ → ℝ} (hf : Summable f) (n : ℕ)
    (hpair : ∀ k : ℕ, f (2 * k + n) + f (2 * k + n + 1) ≤ 0) :
    ∑' r : ℕ, f r ≤ ∑ r ∈ range n, f r := by
  let g : ℕ → ℝ := fun r ↦ f (r + n)
  have hshift := (hasSum_nat_add_iff' n).mpr hf.hasSum
  have hs : Summable g := (summable_nat_add_iff n).mpr hf
  have he : Summable fun k : ℕ ↦ g (2 * k) := hs.comp_injective fun _ _ h ↦ by omega
  have ho : Summable fun k : ℕ ↦ g (2 * k + 1) := hs.comp_injective fun _ _ h ↦ by omega
  have hle : ∑' r : ℕ, g r ≤ 0 := by
    rw [← tsum_even_add_odd he ho, ← he.tsum_add ho]
    exact tsum_nonpos fun k ↦ by simpa [g, Nat.add_assoc, Nat.add_comm 1 n] using hpair k
  exact sub_nonpos.mp (hshift.tsum_eq.symm ▸ hle)

private lemma sum_range_le_tsum_of_pair_nonneg {f : ℕ → ℝ} (hf : Summable f) (n : ℕ)
    (hpair : ∀ k : ℕ, 0 ≤ f (2 * k + n) + f (2 * k + n + 1)) :
    ∑ r ∈ range n, f r ≤ ∑' r : ℕ, f r := by
  have h := tsum_le_sum_range_of_pair_nonpos hf.neg n fun k ↦ by linarith [hpair k]
  rwa [tsum_neg, sum_neg_distrib, neg_le_neg_iff] at h

private lemma add_one_add_natCast_ne_zero_of_gt_neg_one {m : ℝ} (hm : -1 < m) (k : ℕ) :
    m + 1 + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma add_natCast_ne_zero_of_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : a + (n : ℝ) ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma gamma_add_nat_eq_of_pos {d : ℝ} (hd : 0 < d) (n : ℕ) :
    Real.Gamma (d + (n : ℝ)) = (ascPochhammer ℝ n).eval d * Real.Gamma d :=
  (div_eq_iff (Real.Gamma_pos_of_pos hd).ne').mp
    (Real.Gamma_add_nat_div_Gamma_eq d fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma neg_one_pow_even {n : ℕ} (hn : n % 2 = 0) : (-1 : ℝ) ^ n = 1 := by
  rw [show n = 2 * (n / 2) by omega, pow_mul]; norm_num

private lemma neg_one_pow_odd {n : ℕ} (hn : n % 2 = 1) : (-1 : ℝ) ^ n = -1 := by
  rw [show n = 2 * (n / 2) + 1 by omega, pow_add, pow_mul]; norm_num

/-! ### 2. Power-Umbral Cosine: Borel Integral and Eqs (16)–(18) -/

/-- Borel/Laplace kernel in the integral representation (Eq 16) of `nearlyCosPower`:
`∑' r, (-1) ^ r * (s * x ^ 2) ^ r / (r! * (1 + m)_{2r})`. -/
def nearlyCosPowerBorelKernel (m s x : ℝ) : ℝ :=
  ∑' r : ℕ, (-1 : ℝ) ^ r * (s * x ^ 2) ^ r /
    ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m))

/-- Defining series formula for `nearlyCosPowerBorelKernel`. -/
theorem nearlyCosPowerBorelKernel_def (m s x : ℝ) :
    nearlyCosPowerBorelKernel m s x =
      ∑' r : ℕ, (-1 : ℝ) ^ r * (s * x ^ 2) ^ r /
        ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m)) := by rfl

private lemma summable_norm_nearlyCosPowerBorelKernel {m : ℝ}
    (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (s x : ℝ) :
    Summable fun r : ℕ ↦ ‖(-1 : ℝ) ^ r * (s * x ^ 2) ^ r /
      ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m))‖ := by
  obtain ⟨K, _, hKge⟩ := abs_ascPochhammer_eval_two_mul_ge hm
  set cK := |(ascPochhammer ℝ (2 * K)).eval (1 + m)|
  have hmaj : Summable fun n : ℕ ↦ cK⁻¹ * (|s * x ^ 2| ^ K * (|s * x ^ 2| ^ n / (n ! : ℝ))) :=
    ((Real.summable_pow_div_factorial |s * x ^ 2|).mul_left _).mul_left _
  rw [← summable_nat_add_iff K]
  refine Summable.of_norm_bounded hmaj fun n ↦ ?_
  have hden : cK * (n ! : ℝ) ≤
      ((K + n)! : ℝ) * |(ascPochhammer ℝ (2 * (K + n))).eval (1 + m)| :=
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos (K + n))).trans
      (mul_le_mul_of_nonneg_left (hKge n) (by positivity))
  rw [Nat.add_comm n K, norm_norm, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_pow,
    abs_of_nonneg (a := ((K + n)! : ℝ)) (Nat.cast_nonneg _), pow_add,
    mul_comm (|s * x ^ 2| ^ K) (|s * x ^ 2| ^ n)]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq (by ring)

/-- Convergence of the defining series of `nearlyCosPowerBorelKernel m s x` when `m + 1 ∉ -ℕ`. -/
theorem hasSum_nearlyCosPowerBorelKernel {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0)
    (s x : ℝ) :
    HasSum
      (fun r : ℕ ↦ (-1 : ℝ) ^ r * (s * x ^ 2) ^ r /
        ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m)))
      (nearlyCosPowerBorelKernel m s x) := by
  rw [nearlyCosPowerBorelKernel_def]
  exact (summable_norm_nearlyCosPowerBorelKernel hm s x).of_norm.hasSum

/-- **Eq (16)**: Borel/Laplace integral representation of `nearlyCosPower m ν x` for `0 < ν` and
`m + 1 ∉ -ℕ`. -/
theorem nearlyCosPower_eq_borel_integral {m ν : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0)
    (hν : 0 < ν) (x : ℝ) :
    nearlyCosPower m ν x = (Real.Gamma ν)⁻¹ *
      ∫ s in Set.Ioi (0 : ℝ), s ^ (ν - 1) * Real.exp (-s) * nearlyCosPowerBorelKernel m s x := by
  let coeff : ℕ → ℝ := fun r ↦
    (-1 : ℝ) ^ r * (x ^ 2) ^ r / ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m))
  let F : ℕ → ℝ → ℝ := fun r s ↦ s ^ (ν - 1) * Real.exp (-s) *
    ((-1 : ℝ) ^ r * (s * x ^ 2) ^ r / ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m)))
  have hF_eq : ∀ (r : ℕ) {s : ℝ}, 0 < s →
      F r s = coeff r * (Real.exp (-s) * s ^ ((ν + (r : ℝ)) - 1)) := fun r {s} hs ↦ by
    dsimp only [F, coeff]; rw [mul_pow, ← show s ^ (ν - 1) * s ^ r = s ^ ((ν + (r : ℝ)) - 1) by
      rw [← Real.rpow_natCast s r, ← Real.rpow_add hs]; congr 1; ring]; ring
  have hF_int : ∀ r : ℕ, Integrable (F r) (volume.restrict (Set.Ioi 0)) := fun r ↦
    ((Real.GammaIntegral_convergent (by positivity : 0 < ν + r)).const_mul (coeff r)).congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using (hF_eq r hs).symm)
  have hF_eval : ∀ r : ℕ, ∫ s in Set.Ioi (0 : ℝ), F r s = coeff r * Real.Gamma (ν + r) :=
    fun r ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ hF_eq r hs,
        MeasureTheory.integral_const_mul, ← Real.Gamma_eq_integral (by positivity)]
  have hF_norm : ∀ r : ℕ, ∫ s in Set.Ioi (0 : ℝ), ‖F r s‖ = |coeff r| * Real.Gamma (ν + r) :=
    fun r ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
          rw [hF_eq r hs, Real.norm_eq_abs, abs_mul,
            abs_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hs _))],
        MeasureTheory.integral_const_mul, ← Real.Gamma_eq_integral (by positivity)]
  obtain ⟨K, hKpos, hKge⟩ := abs_ascPochhammer_eval_two_mul_ge hm
  set N : ℕ := ⌈ν⌉₊ + 1; set cK := |(ascPochhammer ℝ (2 * K)).eval (1 + m)|
  have hF_sum : Summable fun r : ℕ ↦ ∫ s in Set.Ioi (0 : ℝ), ‖F r s‖ := by
    rw [← summable_nat_add_iff K]
    refine Summable.of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial ((N : ℝ) * x ^ 2)).mul_left
        (Real.Gamma ν * cK⁻¹ * ((N : ℝ) * x ^ 2) ^ K))
    rw [Nat.add_comm n K, hF_norm (K + n), gamma_add_nat_eq_of_pos hν (K + n)]
    have hpoch_le : (ascPochhammer ℝ (K + n)).eval ν / ((K + n)! : ℝ) ≤ (N : ℝ) ^ (K + n) :=
      (div_le_div_of_nonneg_right (ascPochhammer_eval_mono_left hν.le
        ((Nat.le_ceil ν).trans (by exact_mod_cast Nat.le_succ _)) (K + n))
        (by positivity)).trans (ascPochhammer_eval_nat_div_factorial_le (by omega) (K + n))
    have hden_ge := hKge n; have hden_pos : 0 < cK * (n ! : ℝ) := mul_pos hKpos (by positivity)
    dsimp only [coeff]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (a := (x ^ 2) ^ (K + n)) (by positivity), abs_mul,
      abs_of_nonneg (a := ((K + n)! : ℝ)) (Nat.cast_nonneg _),
      show (x ^ 2) ^ (K + n) / (((K + n)! : ℝ) *
          |(ascPochhammer ℝ (2 * (K + n))).eval (1 + m)|) *
          ((ascPochhammer ℝ (K + n)).eval ν * Real.Gamma ν) =
        Real.Gamma ν * ((ascPochhammer ℝ (K + n)).eval ν / ((K + n)! : ℝ)) *
          (x ^ 2) ^ (K + n) / |(ascPochhammer ℝ (2 * (K + n))).eval (1 + m)| by ring]
    exact (by gcongr : _ ≤ Real.Gamma ν * (N : ℝ) ^ (K + n) *
      (x ^ 2) ^ (K + n) / (cK * (n ! : ℝ))).trans_eq
      (by rw [pow_add, pow_add, mul_pow, mul_pow]; ring)
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpt : ∫ s in Set.Ioi (0 : ℝ), s ^ (ν - 1) * Real.exp (-s) *
      nearlyCosPowerBorelKernel m s x = ∫ s in Set.Ioi (0 : ℝ), ∑' r : ℕ, F r s :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
      rw [← ((hasSum_nearlyCosPowerBorelKernel hm s x).mul_left _).tsum_eq]
  rw [hpt, ← htsum]
  refine (hasSum_nearlyCosPower hm ν x).unique
    (((Summable.of_norm_bounded hF_sum fun r ↦ norm_integral_le_integral_norm _).hasSum.mul_left
      (Real.Gamma ν)⁻¹).congr_fun fun r ↦ ?_)
  dsimp only [coeff] at hF_eval
  rw [hF_eval r, gamma_add_nat_eq_of_pos hν r, pow_mul]; field_simp [(Real.Gamma_pos_of_pos hν).ne']

/-- Literal RHS of Eq (17) (`main.tex:327`), which omits `r!` in the denominator. -/
def eq17LiteralRHS (m ν x : ℝ) : ℝ :=
  ∑' r : ℕ, (-1 : ℝ) ^ r * (ascPochhammer ℝ r).eval ν /
    (ascPochhammer ℝ (2 * r)).eval (1 + m) * x ^ (2 * r)

/-- Defining formula for `eq17LiteralRHS`. -/
theorem eq17LiteralRHS_def (m ν x : ℝ) :
    eq17LiteralRHS m ν x =
      ∑' r : ℕ, (-1 : ℝ) ^ r * (ascPochhammer ℝ r).eval ν /
        (ascPochhammer ℝ (2 * r)).eval (1 + m) * x ^ (2 * r) := by rfl

/-- **Eq (17) Erratum Disproof (`main.tex:327`)**: omitting `r!` in the denominator yields a
distinct series; at `m = 0, ν = 2, x = 1`, `eq17LiteralRHS 0 2 1 ≥ 13 / 60 > 1 / 8 ≥
nearlyCosPower 0 2 1`. -/
theorem eq17_literal_disproof : eq17LiteralRHS 0 2 1 ≠ nearlyCosPower 0 2 1 := by
  let a : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ r * (ascPochhammer ℝ r).eval (2 : ℝ) /
    ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + 0)) * (1 : ℝ) ^ (2 * r)
  let b : ℕ → ℝ := fun r ↦ (-1 : ℝ) ^ r * (ascPochhammer ℝ r).eval (2 : ℝ) /
    (ascPochhammer ℝ (2 * r)).eval (1 + 0) * (1 : ℝ) ^ (2 * r)
  have h2 : ∀ r : ℕ, (ascPochhammer ℝ r).eval (2 : ℝ) = ((r + 1)! : ℝ) := fun r ↦ by
    simpa [Nat.add_comm 1 r, one_add_one_eq_two] using factorial_mul_ascPochhammer ℝ 1 r
  have ha_eq : ∀ r : ℕ, a r = (-1 : ℝ) ^ r * ((r : ℝ) + 1) / ((2 * r)! : ℝ) := fun r ↦ by
    dsimp only [a]; rw [add_zero, ascPochhammer_eval_one, h2 r, one_pow, mul_one,
      Nat.factorial_succ]; push_cast; field_simp [Nat.cast_ne_zero.mpr r.factorial_ne_zero]
  have hb_eq : ∀ r : ℕ, b r = (-1 : ℝ) ^ r * ((r + 1)! : ℝ) / ((2 * r)! : ℝ) := fun r ↦ by
    dsimp only [b]; rw [add_zero, ascPochhammer_eval_one, h2 r, one_pow, mul_one]
  have hdec : ∀ r : ℕ, (r + 2) * (2 * r)! ≤ (2 * (r + 1))! := fun r ↦ by
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, Nat.factorial_succ (2 * r + 1),
      Nat.factorial_succ (2 * r), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hnat : ∀ r : ℕ, (r + 1)! * 2 ^ r ≤ 2 * (2 * r)! := by
    intro r; induction r with
    | zero => norm_num
    | succ k ih =>
      rcases k with _ | j
      · norm_num [Nat.factorial]
      · have hfac : (2 * (j + 1 + 1))! = (2 * j + 4) * (2 * j + 3) * (2 * (j + 1))! := by
          rw [show 2 * (j + 1 + 1) = (2 * j + 2) + 1 + 1 by ring,
            Nat.factorial_succ (2 * j + 2 + 1), Nat.factorial_succ (2 * j + 2),
            show 2 * (j + 1) = 2 * j + 2 by ring]; ring
        calc ((j + 1 + 1) + 1)! * 2 ^ (j + 1 + 1)
            = (j + 3) * 2 * ((j + 2)! * 2 ^ (j + 1)) := by
                rw [Nat.factorial_succ (j + 2), pow_succ]; ring
          _ ≤ (2 * j + 4) * (2 * j + 3) * (2 * (2 * (j + 1))!) :=
              Nat.mul_le_mul (by nlinarith) ih
          _ = 2 * (2 * (j + 1 + 1))! := by rw [hfac]; ring
  have ha_sum : HasSum a (nearlyCosPower 0 2 1) :=
    hasSum_nearlyCosPower (add_one_add_natCast_ne_zero_of_gt_neg_one (m := 0) (by norm_num)) 2 1
  have hncp_le : nearlyCosPower 0 2 1 ≤ 1 / 8 := by
    rw [← ha_sum.tsum_eq]
    refine (tsum_le_sum_range_of_pair_nonpos ha_sum.summable 3 fun k ↦ ?_).trans_eq ?_
    · set r := 2 * k + 3
      have hle : ((r : ℝ) + 1 + 1) / ((2 * (r + 1))! : ℝ) ≤ ((r : ℝ) + 1) / ((2 * r)! : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast show (r + 1 + 1) * (2 * r)! ≤ (r + 1) * (2 * (r + 1))! from
          (hdec r).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))
      rw [ha_eq r, ha_eq (r + 1), neg_one_pow_odd (by omega), neg_one_pow_even (by omega),
        neg_one_mul, one_mul, neg_div]; push_cast; linarith
    · simp only [sum_range_succ, range_zero, sum_empty, zero_add, ha_eq]; norm_num [Nat.factorial]
  have hb_sum : Summable b := by
    refine Summable.of_norm_bounded (summable_geometric_two.mul_left 2) fun r ↦ ?_
    rw [Real.norm_eq_abs, hb_eq, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (a := ((r + 1)! : ℝ)) (Nat.cast_nonneg _),
      abs_of_nonneg (a := ((2 * r)! : ℝ)) (Nat.cast_nonneg _),
      show (2 : ℝ) * (1 / 2 : ℝ) ^ r = 2 / (2 : ℝ) ^ r by rw [one_div, inv_pow, div_eq_mul_inv],
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hnat r
  have hrhs_ge : 13 / 60 ≤ eq17LiteralRHS 0 2 1 := by
    rw [eq17LiteralRHS_def]
    refine le_trans ?_ (sum_range_le_tsum_of_pair_nonneg hb_sum 4 fun k ↦ ?_)
    · simp only [sum_range_succ, range_zero, sum_empty, zero_add, hb_eq]; norm_num [Nat.factorial]
    · set r := 2 * k + 4
      have hratio : ((r + 1 + 1)! : ℝ) / ((2 * (r + 1))! : ℝ) ≤
          ((r + 1)! : ℝ) / ((2 * r)! : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast show (r + 1 + 1)! * (2 * r)! ≤ (r + 1)! * (2 * (r + 1))! by
          rw [Nat.factorial_succ (r + 1)]
          calc (r + 1 + 1) * (r + 1)! * (2 * r)! = (r + 1)! * ((r + 2) * (2 * r)!) := by ring
            _ ≤ (r + 1)! * (2 * (r + 1))! := Nat.mul_le_mul_left _ (hdec r)
      rw [hb_eq r, hb_eq (r + 1), neg_one_pow_even (by omega), neg_one_pow_odd (by omega),
        one_mul, neg_one_mul, neg_div]; linarith
  linarith

/-- Explicit evaluation of `nearlyCos 1 x` as `(if x = 0 then 1 else Real.sin x / x)`. -/
theorem nearlyCos_one_eq (x : ℝ) : nearlyCos 1 x = if x = 0 then 1 else Real.sin x / x := by
  by_cases hx : x = 0
  · subst hx; simp [nearlyCos_zero_arg]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, eq_div_iff hx, mul_comm]
    refine ((hasSum_nearlyCos
      (add_one_add_natCast_ne_zero_of_gt_neg_one (m := 1) (by norm_num)) x).mul_left x).unique
      ((Real.hasSum_sin x).congr_fun fun r ↦ ?_)
    have hden : (ascPochhammer ℝ (2 * r)).eval (1 + (1 : ℝ)) = ((2 * r + 1)! : ℝ) := by
      simpa [Nat.add_comm 1 (2 * r), Nat.factorial_succ] using
        factorial_mul_ascPochhammer ℝ 1 (2 * r)
    rw [hden, pow_succ]; ring

/-- Global identity `nearlyCosPower 1 2 x = (nearlyCos 1 x + Real.cos x) / 2` on all `x : ℝ`. -/
theorem nearlyCosPower_one_two_eq (x : ℝ) :
    nearlyCosPower 1 2 x = (nearlyCos 1 x + Real.cos x) / 2 := by
  have hm := add_one_add_natCast_ne_zero_of_gt_neg_one (m := (1 : ℝ)) (by norm_num)
  refine (hasSum_nearlyCosPower hm 2 x).unique
    ((((hasSum_nearlyCos hm x).add (Real.hasSum_cos x)).div_const 2).congr_fun fun r ↦ ?_)
  have h2 : (ascPochhammer ℝ r).eval (2 : ℝ) = ((r + 1 : ℕ) : ℝ) * (r ! : ℝ) := by
    simpa [Nat.add_comm 1 r, Nat.factorial_succ, one_add_one_eq_two] using
      factorial_mul_ascPochhammer ℝ 1 r
  have hden : (ascPochhammer ℝ (2 * r)).eval (1 + (1 : ℝ)) = ((2 * r + 1)! : ℝ) := by
    simpa [Nat.add_comm 1 (2 * r), Nat.factorial_succ] using
      factorial_mul_ascPochhammer ℝ 1 (2 * r)
  rw [h2, hden, Nat.factorial_succ (2 * r)]; push_cast
  field_simp [Nat.cast_ne_zero.mpr r.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (2 * r).factorial_ne_zero]; ring

/-- For `x ≠ 0`, `nearlyCosPower 1 2 x = (Real.sin x / x + Real.cos x) / 2`. -/
theorem nearlyCosPower_one_two_eq_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    nearlyCosPower 1 2 x = (Real.sin x / x + Real.cos x) / 2 := by
  rw [nearlyCosPower_one_two_eq, nearlyCos_one_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

private lemma integral_nearlyCosPower_one_two (R : ℝ) :
    ∫ x in (-R)..R, nearlyCosPower 1 2 x =
      (1 / 2 : ℝ) * (∫ x in (-R)..R, Real.sin x / x) + Real.sin R := by
  have hm := add_one_add_natCast_ne_zero_of_gt_neg_one (m := (1 : ℝ)) (by norm_num)
  have hae : (fun x : ℝ ↦ Real.sin x / x) =ᵐ[volume] nearlyCos 1 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    have hx0 : x ≠ 0 := hx
    rw [nearlyCos_one_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hx0]
  calc ∫ x in (-R)..R, nearlyCosPower 1 2 x
      = ∫ x in (-R)..R, (nearlyCos 1 x + Real.cos x) / 2 :=
        intervalIntegral.integral_congr fun x _ ↦ nearlyCosPower_one_two_eq x
    _ = ((∫ x in (-R)..R, nearlyCos 1 x) + ∫ x in (-R)..R, Real.cos x) / 2 := by
        simp_rw [div_eq_mul_inv, intervalIntegral.integral_mul_const]
        rw [intervalIntegral.integral_add ((continuous_nearlyCos hm).intervalIntegrable _ _)
          (Real.continuous_cos.intervalIntegrable _ _)]
    _ = (1 / 2 : ℝ) * (∫ x in (-R)..R, Real.sin x / x) + Real.sin R := by
        rw [intervalIntegral.integral_congr_ae (hae.symm.mono fun _ hx _ ↦ hx), integral_cos,
          Real.sin_neg]; ring

/-- **Eq (18) Unrestricted Disproof (`main.tex:332`)**: at `m = 1, ν = 2` (`ν = m + 1`), the
symmetric integrals `∫ x in -R..R, nearlyCosPower 1 2 x` fail to converge as `R → ∞`. -/
theorem eq18_unrestricted_disproof :
    ¬ ∃ I : ℝ, Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, nearlyCosPower 1 2 x) atTop (𝓝 I) := by
  rintro ⟨I, hI⟩
  have hdir := TauCeti.Contour.tendsto_integral_sin_mul_div_neg_self_atTop one_pos
  simp only [one_mul] at hdir
  have hsin : Tendsto Real.sin atTop (𝓝 (I - Real.pi / 2)) :=
    ((hI.sub (hdir.const_mul (1 / 2 : ℝ))).congr fun R ↦ by
      rw [integral_nearlyCosPower_one_two R]; ring).trans_eq (by ring_nf)
  have hseq1 : Tendsto (fun k : ℕ ↦ 2 * Real.pi * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have hlim0 : Tendsto (fun k : ℕ ↦ Real.sin (2 * Real.pi * (k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k ↦ by
      rw [show 2 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_int_mul_pi]
  have hlim1 : Tendsto (fun k : ℕ ↦ Real.sin (2 * Real.pi * (k : ℝ) + Real.pi / 2)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun k ↦ by
      rw [Real.sin_add_pi_div_two, show 2 * Real.pi * (k : ℝ) = (k : ℤ) * (2 * Real.pi) by
        push_cast; ring, Real.cos_int_mul_two_pi]
  linarith [tendsto_nhds_unique (hsin.comp hseq1) hlim0,
    tendsto_nhds_unique (hsin.comp (tendsto_atTop_add_const_right _ (Real.pi / 2) hseq1)) hlim1]

/-- Non-integrability of `nearlyCosPower 1 2` on `ℝ` (`ν = m + 1` boundary). -/
theorem not_integrable_nearlyCosPower_one_two : ¬ Integrable (nearlyCosPower 1 2) := fun hint ↦
  eq18_unrestricted_disproof ⟨∫ x : ℝ, nearlyCosPower 1 2 x,
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id⟩

/-- Weight density in the Fourier-cosine integral representation of `nearlyCosPower m ν`:
`Γ(m + 1) / (2 ^ (m - 1) * Γ(ν) * Γ(m + 1 - ν)) * (1 - t ^ 2) ^ (m - ν) *`
`₂F₁((m + 2) / 2 - ν, (m + 1) / 2 - ν; m + 1 - ν; 1 - t ^ 2)`. -/
def nearlyCosPowerWeight (m ν t : ℝ) : ℝ :=
  Real.Gamma (m + 1) / (2 ^ (m - 1) * Real.Gamma ν * Real.Gamma (m + 1 - ν)) *
    (1 - t ^ 2) ^ (m - ν) *
    ordinaryHypergeometric ((m + 2) / 2 - ν) ((m + 1) / 2 - ν) (m + 1 - ν) (1 - t ^ 2)

/-- Defining formula for `nearlyCosPowerWeight`. -/
theorem nearlyCosPowerWeight_def (m ν t : ℝ) :
    nearlyCosPowerWeight m ν t =
      Real.Gamma (m + 1) / (2 ^ (m - 1) * Real.Gamma ν * Real.Gamma (m + 1 - ν)) *
        (1 - t ^ 2) ^ (m - ν) *
        ordinaryHypergeometric ((m + 2) / 2 - ν) ((m + 1) / 2 - ν) (m + 1 - ν)
          (1 - t ^ 2) := by rfl

/-- Boundary check at `m = 1, ν = 1`: `nearlyCosPowerWeight 1 1 t = 1` for all `t : ℝ`. -/
theorem nearlyCosPowerWeight_one_one (t : ℝ) : nearlyCosPowerWeight 1 1 t = 1 := by
  rw [nearlyCosPowerWeight_def, show ((1 + 1 : ℝ) / 2 - 1) = 0 by norm_num,
    ordinaryHypergeometric, ordinaryHypergeometric_sum_eq,
    tsum_eq_single 0 fun n hn ↦ by simp [ascPochhammer_ne_zero_eval_zero ℝ hn], sub_self,
    Real.rpow_zero, show (1 : ℝ) + 1 - 1 = 1 by norm_num, Real.Gamma_one,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
  simp

private lemma integral_sq_pow_one_sub_sq_rpow (r : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∫ t in (0 : ℝ)..1, t ^ (2 * r) * (1 - t ^ 2) ^ (β - 1) =
      2⁻¹ * ProbabilityTheory.beta ((r : ℝ) + 1 / 2) β := by
  have him : (fun t : ℝ ↦ t ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨sq_pos_of_pos ht.1, by nlinarith [ht.1, ht.2]⟩
    · intro hu; refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu.1, ?_⟩, Real.sq_sqrt hu.1.le⟩
      rw [Real.sqrt_lt' one_pos]; linarith [hu.2]
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioo (0 : ℝ) 1)
    measurableSet_Ioo (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt)
    (fun _ hx _ hy hxy ↦ (sq_eq_sq₀ hx.1.le hy.1.le).mp hxy)
    (fun u ↦ u ^ (((r : ℝ) + 1 / 2) - 1) * (1 - u) ^ (β - 1))
  rw [him] at hsub
  have hlhs : ∫ t in Set.Ioo (0 : ℝ) 1,
      |2 * t| • ((t ^ 2) ^ (((r : ℝ) + 1 / 2) - 1) * (1 - t ^ 2) ^ (β - 1)) =
      2 * ∫ t in (0 : ℝ)..1, t ^ (2 * r) * (1 - t ^ 2) ^ (β - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hpow : t * (t ^ 2) ^ (((r : ℝ) + 1 / 2) - 1) = t ^ (2 * r) := by
      rw [← Real.rpow_two t, ← Real.rpow_mul ht.1.le, show t * t ^ (2 * (((r : ℝ) + 1 / 2) - 1)) =
        t ^ (1 : ℝ) * t ^ (2 * (((r : ℝ) + 1 / 2) - 1)) by rw [Real.rpow_one],
        ← Real.rpow_add ht.1, show (1 : ℝ) + 2 * (((r : ℝ) + 1 / 2) - 1) = ((2 * r : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_natCast]
    rw [smul_eq_mul, abs_of_pos (mul_pos two_pos ht.1), ← hpow]; ring
  rw [hlhs, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) hβ] at hsub
  linarith

private lemma integrableOn_one_sub_sq_rpow_Ioo {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (β - 1)) (Set.Ioo 0 1) :=
  (TauCeti.integrableOn_Ioo_one_sub_sq_rpow hβ).mono_set
    (Set.Ioo_subset_Ioo (by norm_num : (-1 : ℝ) ≤ 0) le_rfl)

private lemma integrableOn_one_sub_sq_rpow_Ioc {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (β - 1)) (Set.Ioc 0 1) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]; exact integrableOn_one_sub_sq_rpow_Ioo hβ

private lemma abs_ordinaryHypergeometric_le_tsum {a b c u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hsum : Summable fun n : ℕ ↦ |ordinaryHypergeometricCoefficient a b c n|) :
    |ordinaryHypergeometric a b c u| ≤
      ∑' n : ℕ, |ordinaryHypergeometricCoefficient a b c n| := by
  have hle : ∀ n : ℕ, ‖ordinaryHypergeometricCoefficient a b c n • u ^ n‖ ≤
      |ordinaryHypergeometricCoefficient a b c n| := fun n ↦ by
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu0]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu0 hu1)
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  have hterm := Summable.of_norm_bounded hsum hle
  exact (norm_tsum_le_tsum_norm hterm.norm).trans (hterm.norm.tsum_le_tsum hle hsum)

private lemma integrableOn_nearlyCosPowerWeight {m ν : ℝ} (hm : 0 < m) (hν1 : 1 / 2 < ν)
    (hν2 : ν < m + 1) : IntegrableOn (nearlyCosPowerWeight m ν) (Set.Ioc 0 1) := by
  set a := (m + 2) / 2 - ν; set b := (m + 1) / 2 - ν; set c := m + 1 - ν
  set C₀ := Real.Gamma (m + 1) / (2 ^ (m - 1) * Real.Gamma ν * Real.Gamma c)
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hsum := Real.summable_ordinaryHypergeometricCoefficient (a := a) (b := b) (c := c)
    (add_natCast_ne_zero_of_pos hc_pos) (by dsimp [a, b, c]; linarith)
  have hcont_F : ContinuousOn (fun t : ℝ ↦ ordinaryHypergeometric a b c (1 - t ^ 2))
      (Set.Ioo 0 1) := continuousOn_of_forall_continuousAt fun t ht ↦ by
    have hz : ‖1 - t ^ 2‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (by nlinarith [ht.1, ht.2])]; nlinarith [ht.1, ht.2]
    exact ((hasDerivAt_ordinaryHypergeometric a b
      (add_natCast_ne_zero_of_pos hc_pos) hz).continuousAt).comp
      (f := fun s : ℝ ↦ 1 - s ^ 2) (by fun_prop : Continuous fun s : ℝ ↦ 1 - s ^ 2).continuousAt
  have hcont_w : ContinuousOn (nearlyCosPowerWeight m ν) (Set.Ioo 0 1) := by
    rw [funext (nearlyCosPowerWeight_def m ν)]
    exact (continuousOn_const.mul ((continuous_const.sub
      (continuous_pow 2)).continuousOn.rpow_const fun t ht ↦
      Or.inl (by dsimp; nlinarith [ht.1, ht.2]))).mul hcont_F
  have hw_ae : AEStronglyMeasurable (nearlyCosPowerWeight m ν) (volume.restrict (Set.Ioc 0 1)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont_w.aestronglyMeasurable measurableSet_Ioo
  refine ((integrableOn_one_sub_sq_rpow_Ioc hc_pos).const_mul
    (|C₀| * ∑' n : ℕ, |ordinaryHypergeometricCoefficient a b c n|)).mono' hw_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have h1t : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr (by nlinarith [ht.1, ht.2])
  have hF_le := abs_ordinaryHypergeometric_le_tsum h1t (by nlinarith [ht.1, ht.2]) hsum
  rw [Real.norm_eq_abs, nearlyCosPowerWeight_def, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg h1t _)]
  exact (mul_le_mul_of_nonneg_left hF_le (by positivity)).trans_eq
    (by dsimp only [c, C₀]; ring_nf)

private lemma integral_nearlyCosPowerWeight_mul_pow {m ν : ℝ} (hm : 0 < m) (hν1 : 1 / 2 < ν)
    (hν2 : ν < m + 1) (r : ℕ) :
    ∫ t in (0 : ℝ)..1, nearlyCosPowerWeight m ν t * t ^ (2 * r) =
      (ascPochhammer ℝ r).eval ν * ((2 * r)! : ℝ) /
        ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m)) := by
  set a := (m + 2) / 2 - ν; set b := (m + 1) / 2 - ν; set c := m + 1 - ν
  set C₀ := Real.Gamma (m + 1) / (2 ^ (m - 1) * Real.Gamma ν * Real.Gamma c)
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hsum_coeff := Real.summable_ordinaryHypergeometricCoefficient
    (a := a) (b := b) (c := c) (add_natCast_ne_zero_of_pos hc_pos) (by dsimp [a, b, c]; linarith)
  let F : ℕ → ℝ → ℝ := fun n t ↦
    ordinaryHypergeometricCoefficient a b c n * (t ^ (2 * r) * (1 - t ^ 2) ^ (c - 1 + n))
  have hbase_on := integrableOn_one_sub_sq_rpow_Ioo hc_pos
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioo 0 1)) := fun n ↦ by
    refine (hbase_on.mul_continuousOn_of_subset (by fun_prop : ContinuousOn (fun t : ℝ ↦
      ordinaryHypergeometricCoefficient a b c n * (t ^ (2 * r) * (1 - t ^ 2) ^ n))
      (Set.Icc 0 1)) measurableSet_Ioo isCompact_Icc Set.Ioo_subset_Icc_self).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp only [F]; rw [Real.rpow_add (by nlinarith [ht.1, ht.2]), Real.rpow_natCast]; ring
  have hF_norm : Summable fun n : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖ := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hsum_coeff.mul_right (∫ t in Set.Ioo (0 : ℝ) 1, (1 - t ^ 2) ^ (c - 1)))
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on (hF_int n).norm (hbase_on.const_mul _) measurableSet_Ioo
      fun t ht ↦ ?_
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hpow_le : t ^ (2 * r) * (1 - t ^ 2) ^ n ≤ 1 :=
      (mul_le_mul (pow_le_one₀ ht.1.le ht.2.le) (pow_le_one₀ h1t.le (by nlinarith [ht.1]))
        (by positivity) zero_le_one).trans_eq (mul_one _)
    dsimp only [F]
    rw [Real.rpow_add h1t, Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_of_pos
      (mul_pos (pow_pos ht.1 _) (mul_pos (Real.rpow_pos_of_pos h1t _) (pow_pos h1t _)))]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.rpow_nonneg h1t.le _)
      hpow_le |>.trans_eq' (by ring)) (abs_nonneg _)).trans_eq (by ring)
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm
  have hpt : ∫ t in Set.Ioo (0 : ℝ) 1, nearlyCosPowerWeight m ν t * t ^ (2 * r) =
      C₀ * ∫ t in Set.Ioo (0 : ℝ) 1, ∑' n : ℕ, F n t := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsum_t : Summable fun n : ℕ ↦
        ordinaryHypergeometricCoefficient a b c n * (1 - t ^ 2) ^ n :=
      Summable.of_norm_bounded hsum_coeff fun n ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos h1t]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h1t.le (by nlinarith [ht.1]))
    rw [nearlyCosPowerWeight_def, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
    simp_rw [smul_eq_mul]
    rw [show m - ν = c - 1 by dsimp [c]; ring,
      show C₀ * (1 - t ^ 2) ^ (c - 1) * (∑' n : ℕ, _) * t ^ (2 * r) =
        C₀ * ((t ^ (2 * r) * (1 - t ^ 2) ^ (c - 1)) * (∑' n : ℕ, _)) by ring,
      ← hsum_t.tsum_mul_left]
    congr 1; exact tsum_congr fun n ↦ by
      dsimp only [F]; rw [Real.rpow_add h1t, Real.rpow_natCast]; ring
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hpt, ← htsum]
  set c' := (r : ℝ) + 1 / 2 + c
  have hc'_pos : 0 < c' := by dsimp [c', c]; positivity
  have hGc := (Real.Gamma_pos_of_pos hc_pos).ne'
  have hGc' := (Real.Gamma_pos_of_pos hc'_pos).ne'
  have hterm : ∀ n : ℕ, ∫ t in Set.Ioo (0 : ℝ) 1, F n t =
      2⁻¹ * (Real.Gamma ((r : ℝ) + 1 / 2) * Real.Gamma c / Real.Gamma c') *
        ordinaryHypergeometricCoefficient a b c' n := fun n ↦ by
    have hF_n : ∫ t in Set.Ioo (0 : ℝ) 1, F n t = ordinaryHypergeometricCoefficient a b c n *
        ∫ t in (0 : ℝ)..1, t ^ (2 * r) * (1 - t ^ 2) ^ ((c + (n : ℝ)) - 1) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        dsimp only [F]; rw [show c - 1 + (n : ℝ) = c + (n : ℝ) - 1 by ring]
    rw [hF_n, integral_sq_pow_one_sub_sq_rpow r (by positivity), ProbabilityTheory.beta,
      show (r : ℝ) + 1 / 2 + (c + (n : ℝ)) = c' + (n : ℝ) by dsimp [c']; ring]
    simp only [ordinaryHypergeometricCoefficient, gamma_add_nat_eq_of_pos hc_pos,
      gamma_add_nat_eq_of_pos hc'_pos]
    field_simp [hGc, hGc', (ascPochhammer_pos n c hc_pos).ne',
      (ascPochhammer_pos n c' hc'_pos).ne']
  simp_rw [hterm]
  rw [tsum_mul_left, Real.tsum_ordinaryHypergeometricCoefficient
    (add_natCast_ne_zero_of_pos hc'_pos) (by dsimp [c', a, b, c]; linarith),
    show c' - a - b = ν + (r : ℝ) by dsimp [c', a, b, c]; ring,
    show c' - a = (m + 1) / 2 + (r : ℝ) by dsimp [c', a, c]; ring,
    show c' - b = (m + 2) / 2 + (r : ℝ) by dsimp [c', b, c]; ring]
  have hdup := Real.Gamma_mul_Gamma_add_half ((m + 1) / 2 + (r : ℝ))
  rw [show (m + 1) / 2 + (r : ℝ) + 1 / 2 = (m + 2) / 2 + (r : ℝ) by ring,
    show 2 * ((m + 1) / 2 + (r : ℝ)) = m + 1 + ((2 * r : ℕ) : ℝ) by push_cast; ring,
    show 1 - (m + 1 + ((2 * r : ℕ) : ℝ)) = -m - 2 * (r : ℝ) by push_cast; ring] at hdup
  have h2_pow : (2 : ℝ) ^ (m - 1) * (4 : ℝ) ^ r * (2 : ℝ) ^ (-m - 2 * (r : ℝ)) = 2⁻¹ := by
    rw [show (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * (r : ℝ)) by
        rw [← Real.rpow_natCast, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul zero_le_two],
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      show m - 1 + 2 * (r : ℝ) + (-m - 2 * (r : ℝ)) = -1 by ring, Real.rpow_neg_one]
  have hpm1_ne := (ascPochhammer_pos (2 * r) (1 + m) (by linarith)).ne'
  have hrfac_ne : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  dsimp only [C₀]
  rw [gamma_add_nat_eq_of_pos (by linarith : 0 < ν) r, Real.Gamma_nat_add_half_eq_factorial r,
    hdup, add_comm m 1, gamma_add_nat_eq_of_pos (by linarith : 0 < 1 + m) (2 * r)]
  calc _ = 2⁻¹ / ((2 : ℝ) ^ (m - 1) * (4 : ℝ) ^ r * (2 : ℝ) ^ (-m - 2 * (r : ℝ))) *
          ((ascPochhammer ℝ r).eval ν * ((2 * r)! : ℝ) /
            ((r ! : ℝ) * (ascPochhammer ℝ (2 * r)).eval (1 + m))) := by
        field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < ν)).ne', hGc, hGc',
          (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + m)).ne',
          (Real.sqrt_pos.mpr Real.pi_pos).ne', hrfac_ne, hpm1_ne,
          (by positivity : (4 : ℝ) ^ r ≠ 0), (Real.rpow_pos_of_pos two_pos _).ne']
    _ = _ := by rw [h2_pow]; field_simp [hrfac_ne, hpm1_ne]

/-- **Eq (18) Repaired Cosine-Integral Representation**: for `0 < m` and `1 / 2 < ν < m + 1`,
`nearlyCosPower m ν x = ∫ t in 0..1, nearlyCosPowerWeight m ν t * Real.cos (x * t)`. -/
theorem nearlyCosPower_eq_cos_integral {m ν : ℝ} (hm : 0 < m) (hν1 : 1 / 2 < ν)
    (hν2 : ν < m + 1) (x : ℝ) :
    nearlyCosPower m ν x =
      ∫ t in (0 : ℝ)..1, nearlyCosPowerWeight m ν t * Real.cos (x * t) := by
  have hw_int := integrableOn_nearlyCosPowerWeight hm hν1 hν2
  let G : ℕ → ℝ → ℝ := fun r t ↦
    nearlyCosPowerWeight m ν t * ((-1 : ℝ) ^ r * (x * t) ^ (2 * r) / ((2 * r)! : ℝ))
  have hG_bd : ∀ (r : ℕ) {t : ℝ}, t ∈ Set.Ioc (0 : ℝ) 1 →
      ‖G r t‖ ≤ (|x| ^ (2 * r) / ((2 * r)! : ℝ)) * ‖nearlyCosPowerWeight m ν t‖ := fun r {t} ht ↦ by
    have hpow : |x * t| ^ (2 * r) ≤ |x| ^ (2 * r) := by
      rw [abs_mul, mul_pow]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (abs_nonneg t) (by rw [abs_of_pos ht.1]; exact ht.2))
    dsimp only [G]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_pow, abs_of_nonneg (a := ((2 * r)! : ℝ)) (Nat.cast_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hpow (by positivity)) (abs_nonneg _)
  have hG_int : ∀ r : ℕ, Integrable (G r) (volume.restrict (Set.Ioc 0 1)) := fun r ↦
    (hw_int.norm.const_mul _).mono' (hw_int.aestronglyMeasurable.mul (by fun_prop))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hG_bd r ht)
  have hpow_sum : Summable fun r : ℕ ↦ |x| ^ (2 * r) / ((2 * r)! : ℝ) :=
    (Real.summable_pow_div_factorial |x|).comp_injective fun _ _ h ↦ by omega
  have hG_sum : Summable fun r : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ‖G r t‖ := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (hpow_sum.mul_right (∫ t in Set.Ioc (0 : ℝ) 1, ‖nearlyCosPowerWeight m ν t‖))
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_mono_on (hG_int r).norm (hw_int.norm.const_mul _) measurableSet_Ioc
      fun t ht ↦ hG_bd r ht
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum
  have hpt : ∫ t in (0 : ℝ)..1, nearlyCosPowerWeight m ν t * Real.cos (x * t) =
      ∫ t in Set.Ioc (0 : ℝ) 1, ∑' r : ℕ, G r t := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
      (((Real.hasSum_cos (x * t)).mul_left (nearlyCosPowerWeight m ν t)).tsum_eq).symm
  rw [hpt, ← htsum]
  refine (hasSum_nearlyCosPower (add_one_add_natCast_ne_zero_of_gt_neg_one (m := m)
    (by linarith)) ν x).unique ((Summable.of_norm_bounded hG_sum fun r ↦
      norm_integral_le_integral_norm _).hasSum.congr_fun fun r ↦ ?_)
  have hG_r : ∫ t in Set.Ioc (0 : ℝ) 1, G r t =
      ((-1 : ℝ) ^ r * x ^ (2 * r) / ((2 * r)! : ℝ)) *
        ∫ t in (0 : ℝ)..1, nearlyCosPowerWeight m ν t * t ^ (2 * r) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by dsimp only [G]; rw [mul_pow]; ring
  rw [hG_r, integral_nearlyCosPowerWeight_mul_pow hm hν1 hν2 r]
  field_simp [Nat.cast_ne_zero.mpr r.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (2 * r).factorial_ne_zero,
    (ascPochhammer_pos (2 * r) (1 + m) (by linarith)).ne']

private lemma bernoulli_one_sub_pow_le (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    1 - (1 - u) ^ n ≤ (n : ℝ) * u := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1u : 0 ≤ 1 - u := by linarith
    rw [pow_succ, Nat.cast_succ]
    nlinarith [pow_nonneg h1u k, pow_le_one₀ (n := k) h1u (by linarith)]

private lemma one_sub_pow_rpow_le {A B θ : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hAB : A ≤ B)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) : A ≤ B ^ θ := by
  rcases eq_or_lt_of_le hA0 with rfl | hApos
  · exact Real.rpow_nonneg (hA0.trans hAB) _
  · calc A = A ^ (1 - θ) * A ^ θ := by rw [← Real.rpow_add hApos, sub_add_cancel, Real.rpow_one]
      _ ≤ 1 * B ^ θ := mul_le_mul (Real.rpow_le_one hA0 hA1 (by linarith))
          (Real.rpow_le_rpow hA0 hAB hθ0.le) (by positivity) zero_le_one
      _ = B ^ θ := one_mul _

private lemma isEquivalent_ordinaryHypergeometricCoefficient' {a b c : ℝ}
    (ha : ∀ k : ℕ, a ≠ -(k : ℝ)) (hb : ∀ k : ℕ, b ≠ -(k : ℝ)) (hc : ∀ k : ℕ, c + (k : ℝ) ≠ 0) :
    (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n) ~[atTop]
      fun n : ℕ ↦ (Real.Gamma c / (Real.Gamma a * Real.Gamma b)) *
        (n : ℝ) ^ (a + b - c - 1) := by
  have hc' : ∀ k : ℕ, c ≠ -(k : ℝ) := fun k hk ↦ hc k (by linear_combination hk)
  have hquot := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦
      Real.Gamma c / (Real.Gamma a * Real.Gamma b))).mul
    (((Real.isEquivalent_Gamma_natCast_add_one_add (a - 1)).mul
      (Real.isEquivalent_Gamma_natCast_add_one_add (b - 1))).div
      ((Real.isEquivalent_Gamma_natCast_add_one_add 0).mul
        (Real.isEquivalent_Gamma_natCast_add_one_add (c - 1))))
  refine (hquot.congr_left (.of_forall fun n ↦ ?_)).congr_right ?_
  · have hGcn : Real.Gamma (c + n) ≠ 0 :=
      Real.Gamma_ne_zero fun k hk ↦ hc (n + k) (by push_cast; linear_combination hk)
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [show Real.Gamma ((n : ℝ) + 1 + 0) = (n ! : ℝ) by
        rw [add_zero, Real.Gamma_nat_eq_factorial],
      show (n : ℝ) + 1 + (a - 1) = a + n by ring, show (n : ℝ) + 1 + (b - 1) = b + n by ring,
      show (n : ℝ) + 1 + (c - 1) = c + n by ring, ordinaryHypergeometricCoefficient,
      ← Real.Gamma_add_nat_div_Gamma_eq a ha, ← Real.Gamma_add_nat_div_Gamma_eq b hb,
      ← Real.Gamma_add_nat_div_Gamma_eq c hc']
    field_simp [Real.Gamma_ne_zero ha, Real.Gamma_ne_zero hb, Real.Gamma_ne_zero hc', hGcn,
      Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    simp only [Pi.mul_apply, Pi.div_apply, Real.rpow_zero, one_mul]; congr 1
    rw [show (n : ℝ) ^ (a - 1) * (n ! : ℝ) * ((n : ℝ) ^ (b - 1) * (n ! : ℝ)) /
        ((n ! : ℝ) * ((n : ℝ) ^ (c - 1) * (n ! : ℝ))) =
        (n : ℝ) ^ (a - 1) * (n : ℝ) ^ (b - 1) / (n : ℝ) ^ (c - 1) by field_simp [hfac],
      ← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
    congr 1; ring

private lemma summable_abs_ordinaryHypergeometricCoefficient_mul_rpow {a b c θ : ℝ}
    (hc : ∀ k : ℕ, c + (k : ℝ) ≠ 0) (hθ : θ < c - a - b) :
    Summable fun n : ℕ ↦ |ordinaryHypergeometricCoefficient a b c n| * (n : ℝ) ^ θ := by
  by_cases hab : (∃ k : ℕ, a = -(k : ℝ)) ∨ ∃ k : ℕ, b = -(k : ℝ)
  · rcases hab with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
      refine summable_of_ne_finset_zero (s := range (k + 1)) fun n hn ↦ by
        have hkn : k < n := by rw [mem_range, not_lt] at hn; omega
        simp [ordinaryHypergeometricCoefficient, ascPochhammer_eval_neg_natCast_of_lt hkn]
  push Not at hab
  have hsum := (Real.summable_nat_rpow.mpr (by linarith : θ + a + b - c - 1 < -1)).mul_left
    (Real.Gamma c / (Real.Gamma a * Real.Gamma b))
  refine summable_of_isBigO_nat hsum
    (((isEquivalent_ordinaryHypergeometricCoefficient' hab.1 hab.2 hc).isBigO.norm_left.mul
      (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ θ) atTop)).trans
      (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩))
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [one_mul, mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)),
    show a + b - c - 1 + θ = θ + a + b - c - 1 by ring]

private lemma integrableOn_nearlyCosPowerWeight_sub_zero_div {m ν : ℝ} (hm : 0 < m)
    (hν1 : 1 / 2 < ν) (hν2 : ν < m + 1) :
    IntegrableOn (fun t : ℝ ↦ (nearlyCosPowerWeight m ν t - nearlyCosPowerWeight m ν 0) / t)
      (Set.Ioc 0 1) := by
  set a := (m + 2) / 2 - ν; set b := (m + 1) / 2 - ν; set c := m + 1 - ν
  set C₀ := Real.Gamma (m + 1) / (2 ^ (m - 1) * Real.Gamma ν * Real.Gamma (m + 1 - ν))
  set w0 := nearlyCosPowerWeight m ν 0
  have hw_int := integrableOn_nearlyCosPowerWeight hm hν1 hν2
  have hg_ae : AEStronglyMeasurable (fun t : ℝ ↦ (nearlyCosPowerWeight m ν t - w0) / t)
      (volume.restrict (Set.Ioc 0 1)) := by
    simp_rw [div_eq_mul_inv]
    exact ((hw_int.aestronglyMeasurable).sub aestronglyMeasurable_const).mul
      measurable_id.inv.aestronglyMeasurable
  have hright_on : IntegrableOn (fun t : ℝ ↦ (nearlyCosPowerWeight m ν t - w0) / t)
      (Set.Ioc (1 / 2) 1) := by
    refine (((hw_int.mono_set (Set.Ioc_subset_Ioc_left (by norm_num))).norm.add
      (integrableOn_const (C := |w0|) (hs := measure_Ioc_lt_top.ne))).const_mul 2).mono'
      (hg_ae.mono_set (Set.Ioc_subset_Ioc_left (by norm_num))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := by linarith [ht.1]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0, div_eq_mul_inv, mul_comm]
    exact mul_le_mul ((inv_le_comm₀ ht0 (by norm_num)).mpr (by linarith [ht.1]))
      ((abs_sub _ _).trans_eq (by simp [Real.norm_eq_abs])) (abs_nonneg _) (by positivity)
  have hleft_on : IntegrableOn (fun t : ℝ ↦ (nearlyCosPowerWeight m ν t - w0) / t)
      (Set.Ioc 0 (1 / 2)) := by
    set θ := min (1 / 2 : ℝ) ((ν - 1 / 2) / 2)
    have hθ0 : 0 < θ := lt_min (by norm_num) (by linarith)
    have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hc_ne : ∀ k : ℕ, c + (k : ℝ) ≠ 0 := add_natCast_ne_zero_of_pos (by dsimp [c]; linarith)
    let u := ordinaryHypergeometricCoefficient a b c
    have hsum_abs := Real.summable_ordinaryHypergeometricCoefficient
      (a := a) (b := b) (c := c) hc_ne (by dsimp [a, b, c]; linarith)
    have hsum_θ := summable_abs_ordinaryHypergeometricCoefficient_mul_rpow (a := a) (b := b)
      (c := c) (θ := θ) hc_ne ((min_le_right _ _).trans_lt
        (show (ν - 1 / 2) / 2 < c - a - b by dsimp [a, b, c]; linarith))
    set M_F := ∑' n : ℕ, |u n|; set M_θ := ∑' n : ℕ, |u n| * (n : ℝ) ^ θ
    set K := |m - ν| * max ((3 / 4 : ℝ) ^ (m - ν - 1)) 1
    have hK_bd : ∀ y ∈ Set.Icc (3 / 4 : ℝ) 1, |y ^ (m - ν) - 1| ≤ K * (1 - y) := fun y hy ↦ by
      have hmvt : ‖(1 : ℝ) ^ (m - ν) - y ^ (m - ν)‖ ≤ K * (1 - y) :=
        norm_image_sub_le_of_norm_deriv_le_segment' (fun v hv ↦
          (Real.hasDerivAt_rpow_const (p := m - ν)
            (Or.inl (by linarith [hy.1, hv.1]))).hasDerivWithinAt)
          (fun v hv ↦ by
            have hv0 : 0 < v := by linarith [hy.1, hv.1]
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv0 _)]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rcases le_total (m - ν - 1) 0 with hp | hp
            · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (hy.1.trans hv.1) hp).trans
                (le_max_left _ _)
            · exact (Real.rpow_le_one hv0.le hv.2.le hp).trans (le_max_right _ _)) 1 ⟨hy.2, le_rfl⟩
      rwa [Real.one_rpow, Real.norm_eq_abs, abs_sub_comm] at hmvt
    have hF_diff : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        |ordinaryHypergeometric a b c (1 - t ^ 2) - ordinaryHypergeometric a b c 1| / t ≤
          M_θ * t ^ (2 * θ - 1) := fun t ht ↦ by
      have h1t : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr (by nlinarith [ht.1, ht.2])
      have h1t1 : 1 - t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hst : Summable fun n : ℕ ↦ u n * (1 - t ^ 2) ^ n :=
        Summable.of_norm_bounded hsum_abs fun n ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h1t]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h1t h1t1)
      have hs1 : Summable fun n : ℕ ↦ u n * (1 : ℝ) ^ n := by simpa using hsum_abs.of_abs
      simp_rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, smul_eq_mul]
      rw [← hst.tsum_sub hs1]
      have hle_sum : |∑' n : ℕ, (u n * (1 - t ^ 2) ^ n - u n * (1 : ℝ) ^ n)| ≤
          ∑' n : ℕ, |u n| * (n : ℝ) ^ θ * t ^ (2 * θ) := by
        refine (norm_tsum_le_tsum_norm (hst.sub hs1).norm).trans
          ((hst.sub hs1).norm.tsum_le_tsum (fun n ↦ ?_) (hsum_θ.mul_right (t ^ (2 * θ))))
        rw [Real.norm_eq_abs, one_pow, mul_one, ← mul_sub_one, abs_mul, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ h1t h1t1)), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hrp := one_sub_pow_rpow_le (sub_nonneg.mpr (pow_le_one₀ h1t h1t1))
          (by linarith [pow_nonneg h1t n])
          (bernoulli_one_sub_pow_le (t ^ 2) (sq_nonneg t) (by nlinarith [ht.1, ht.2]) n) hθ0 hθ1
        refine hrp.trans_eq ?_
        rw [Real.mul_rpow (Nat.cast_nonneg n) (sq_nonneg t)]
        congr 1; rw [← Real.rpow_two t, ← Real.rpow_mul ht.1.le]
      refine (div_le_div_of_nonneg_right hle_sum ht.1.le).trans_eq ?_
      rw [tsum_mul_right, mul_div_assoc,
        show t ^ (2 * θ) / t = t ^ (2 * θ) / t ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub ht.1]
    have hpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (2 * θ - 1)) (Set.Ioc 0 (1 / 2)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine ((integrableOn_const (C := |C₀| * K * M_F) (hs := measure_Ioc_lt_top.ne)).add
      (hpow_int.const_mul (|C₀| * M_θ))).mono'
      (hg_ae.mono_set (Set.Ioc_subset_Ioc_right (by norm_num))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1 : t ≤ 1 := by linarith [ht.2]
    have h1 : |(1 - t ^ 2) ^ (m - ν) - 1| / t ≤ K :=
      ((div_le_iff₀ ht.1).mpr ((hK_bd (1 - t ^ 2)
        ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1]⟩).trans_eq (by ring))).trans
        (mul_le_of_le_one_right (by positivity) ht1)
    have hF_bd := abs_ordinaryHypergeometric_le_tsum (a := a) (b := b) (c := c) (u := 1 - t ^ 2)
      (by nlinarith [ht.1, ht1]) (by nlinarith [ht.1]) hsum_abs
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1, show nearlyCosPowerWeight m ν t - w0 =
      C₀ * ((1 - t ^ 2) ^ (m - ν) - 1) * ordinaryHypergeometric a b c (1 - t ^ 2) +
        C₀ * (ordinaryHypergeometric a b c (1 - t ^ 2) - ordinaryHypergeometric a b c 1) by
      dsimp only [w0]; rw [nearlyCosPowerWeight_def, nearlyCosPowerWeight_def]; norm_num; ring]
    refine ((div_le_div_of_nonneg_right (abs_add_le _ _) ht.1.le).trans_eq (add_div _ _ _)).trans
      (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, mul_div_right_comm, mul_div_assoc, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul h1 hF_bd (abs_nonneg _) (by positivity))
        (abs_nonneg _)).trans_eq (by dsimp only; ring)
    · rw [abs_mul, mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left (hF_diff t ⟨ht.1, ht1⟩) (abs_nonneg _)).trans_eq
        (by dsimp only; ring)
  rw [← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  exact hleft_on.union hright_on

private lemma tendsto_integral_sin_mul_zero_of_integrableOn {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioc 0 1)) :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..1, g t * Real.sin (R * t)) atTop (𝓝 0) := by
  let G : ℝ → ℂ := fun t ↦ ((Set.indicator (Set.Ioc 0 1) g t : ℝ) : ℂ)
  have hG_int : Integrable G :=
    Complex.ofRealCLM.integrable_comp (hg.integrable_indicator measurableSet_Ioc)
  have hneg : Tendsto (fun R : ℝ ↦ -R / (2 * Real.pi)) atTop (cocompact ℝ) :=
    ((tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const (by positivity)).mono_right
      (le_sup_left.trans atBot_atTop_le_cocompact)
  have him : Tendsto
      (fun R : ℝ ↦ (∫ v : ℝ, Real.fourierChar (-(v * (-R / (2 * Real.pi)))) • G v).im)
      atTop (𝓝 0) := by
    simpa only [Complex.zero_im, Function.comp_def] using
      (Complex.continuous_im.tendsto 0).comp
        ((Real.tendsto_integral_exp_smul_cocompact G).comp hneg)
  refine him.congr fun R ↦ ?_
  have hint_c : Integrable (fun v : ℝ ↦ Real.fourierChar (-(v * (-R / (2 * Real.pi)))) • G v) :=
    hG_int.norm.mono' ((by simp only [Real.fourierChar_apply]; fun_prop : Continuous fun v : ℝ ↦
      (Real.fourierChar (-(v * (-R / (2 * Real.pi)))) : ℂ)).aestronglyMeasurable.mul
      hG_int.aestronglyMeasurable) (.of_forall fun v ↦ by
      rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul])
  rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_c,
    intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine MeasureTheory.integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only [Complex.imCLM_apply, G]
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    show 2 * Real.pi * -(v * (-R / (2 * Real.pi))) = R * v by field_simp [Real.pi_ne_zero],
    Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re]
  by_cases hv : v ∈ Set.Ioc (0 : ℝ) 1 <;> simp [hv, mul_comm]

/-- **Eq (18) Sharp Repaired Improper Integral (`main.tex:332`)**: for `0 < m` and
`1 / 2 < ν < m + 1`,
`∫ x in -R..R, nearlyCosPower m ν x → m * (Γ(ν - 1 / 2) / Γ(ν)) * √π` as `R → ∞`. -/
theorem tendsto_integral_nearlyCosPower_atTop {m ν : ℝ} (hm : 0 < m) (hν1 : 1 / 2 < ν)
    (hν2 : ν < m + 1) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, nearlyCosPower m ν x) atTop
      (𝓝 (m * (Real.Gamma (ν - 1 / 2) / Real.Gamma ν) * Real.sqrt Real.pi)) := by
  set a := (m + 2) / 2 - ν; set b := (m + 1) / 2 - ν; set c := m + 1 - ν
  set w0 := nearlyCosPowerWeight m ν 0
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hw0_val : w0 = m * (Real.Gamma (ν - 1 / 2) / Real.Gamma ν) / Real.sqrt Real.pi := by
    dsimp only [w0]; rw [nearlyCosPowerWeight_def, zero_pow two_ne_zero, sub_zero, Real.one_rpow,
      mul_one, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
    simp_rw [smul_eq_mul, one_pow, mul_one]
    rw [Real.tsum_ordinaryHypergeometricCoefficient (add_natCast_ne_zero_of_pos hc_pos)
      (by dsimp [a, b, c]; linarith), show c - a - b = ν - 1 / 2 by dsimp [a, b, c]; ring,
      show c - a = m / 2 by dsimp [a, c]; ring, show c - b = (m + 1) / 2 by dsimp [b, c]; ring]
    have hdup := Real.Gamma_mul_Gamma_add_half (m / 2)
    rw [show m / 2 + 1 / 2 = (m + 1) / 2 by ring, show 2 * (m / 2) = m by ring] at hdup
    have h2 : (2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (1 - m) = 1 := by
      rw [← Real.rpow_add two_pos, show m - 1 + (1 - m) = 0 by ring, Real.rpow_zero]
    rw [Real.Gamma_add_one hm.ne', hdup]
    field_simp [(Real.Gamma_pos_of_pos hm).ne', (Real.Gamma_pos_of_pos hc_pos).ne',
      (Real.Gamma_pos_of_pos (by linarith : 0 < ν)).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.rpow_pos_of_pos two_pos (m - 1)).ne', (Real.rpow_pos_of_pos two_pos (1 - m)).ne']
    dsimp only [c]
    calc Real.Gamma (m + 1 - ν) * Real.Gamma ((ν * 2 - 1) / 2)
        = (2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (1 - m) *
            (Real.Gamma (m + 1 - ν) * Real.Gamma ((ν * 2 - 1) / 2)) := by rw [h2, one_mul]
      _ = _ := by ring
  have hw_int := integrableOn_nearlyCosPowerWeight hm hν1 hν2
  have hg_int := integrableOn_nearlyCosPowerWeight_sub_zero_div hm hν1 hν2
  have hfubini : ∀ {R : ℝ}, 0 < R → ∫ x in (-R)..R, nearlyCosPower m ν x =
      2 * ∫ t in (0 : ℝ)..1, nearlyCosPowerWeight m ν t * (Real.sin (R * t) / t) := fun {R} _ ↦ by
    let F : ℝ → ℝ → ℝ := fun x t ↦ nearlyCosPowerWeight m ν t * Real.cos (x * t)
    have hF_int : Integrable (Function.uncurry F)
        ((volume.restrict (Set.uIoc (-R) R)).prod (volume.restrict (Set.Ioc 0 1))) := by
      refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mul_prod
        hw_int.norm).mono' (((hw_int.aestronglyMeasurable).comp_snd).mul (by fun_prop :
          Continuous fun p : ℝ × ℝ ↦ Real.cos (p.1 * p.2)).aestronglyMeasurable) ?_
      filter_upwards with p
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, one_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have hinner : ∀ t : ℝ, 0 < t →
        ∫ x in (-R)..R, F x t = 2 * (nearlyCosPowerWeight m ν t * (Real.sin (R * t) / t)) :=
      fun t ht ↦ by
        have hc := intervalIntegral.integral_comp_mul_right Real.cos ht.ne' (a := -R) (b := R)
        rw [integral_cos, neg_mul, Real.sin_neg, smul_eq_mul] at hc
        rw [show (fun x ↦ F x t) = fun x ↦ nearlyCosPowerWeight m ν t * Real.cos (x * t) from rfl,
          intervalIntegral.integral_const_mul, hc]; ring
    rw [intervalIntegral.integral_congr fun x _ ↦ by
          rw [nearlyCosPower_eq_cos_integral hm hν1 hν2 x,
            intervalIntegral.integral_of_le zero_le_one],
      MeasureTheory.intervalIntegral_integral_swap hF_int,
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hinner t ht.1,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_const_mul]
  have hsplit : ∀ {R : ℝ}, 0 < R →
      2 * ∫ t in (0 : ℝ)..1, nearlyCosPowerWeight m ν t * (Real.sin (R * t) / t) =
        2 * w0 * (∫ u in (0 : ℝ)..R, Real.sin u / u) +
          2 * ∫ t in (0 : ℝ)..1, ((nearlyCosPowerWeight m ν t - w0) / t) * Real.sin (R * t) := by
    intro R hR
    have hii1 : IntervalIntegrable
        (fun t : ℝ ↦ ((nearlyCosPowerWeight m ν t - w0) / t) * Real.sin (R * t)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hg_int.norm.mono' (hg_int.aestronglyMeasurable.mul (by fun_prop)) (.of_forall fun _ ↦
          by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
             exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)))
    have hii2 : IntervalIntegrable (fun t : ℝ ↦ w0 * (Real.sin (R * t) / t)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrableOn_const (C := |w0| * R) (hs := measure_Ioc_lt_top.ne)).mono'
        (by fun_prop : Measurable fun t : ℝ ↦ w0 * (Real.sin (R * t) / t)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ht.1, ← mul_div_assoc, div_le_iff₀ ht.1]
      exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)).trans_eq
        (by rw [abs_mul, abs_of_pos hR, abs_of_pos ht.1]; ring)
    have hpt : ∫ t in (0 : ℝ)..1, nearlyCosPowerWeight m ν t * (Real.sin (R * t) / t) =
        (∫ t in (0 : ℝ)..1, ((nearlyCosPowerWeight m ν t - w0) / t) * Real.sin (R * t)) +
          ∫ t in (0 : ℝ)..1, w0 * (Real.sin (R * t) / t) := by
      rw [← intervalIntegral.integral_add hii1 hii2]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        by_cases ht0 : t = 0 <;> [simp [ht0]; (field_simp [ht0]; ring)]
    have hsub : ∫ t in (0 : ℝ)..1, w0 * (Real.sin (R * t) / t) =
        w0 * ∫ u in (0 : ℝ)..R, Real.sin u / u := by
      rw [intervalIntegral.integral_const_mul]; congr 1
      have hc := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u / u) hR.ne'
        (a := (0 : ℝ)) (b := 1)
      rw [mul_zero, mul_one] at hc
      rw [show (fun t : ℝ ↦ Real.sin (R * t) / t) = fun t ↦ R * (Real.sin (R * t) / (R * t))
        from funext fun t ↦ by field_simp [hR.ne'], intervalIntegral.integral_const_mul, hc,
        smul_eq_mul, mul_inv_cancel_left₀ hR.ne']
    rw [hpt, hsub]; ring
  have hmain : Tendsto (fun R : ℝ ↦ 2 * w0 * ∫ u in (0 : ℝ)..R, Real.sin u / u) atTop
      (𝓝 (m * (Real.Gamma (ν - 1 / 2) / Real.Gamma ν) * Real.sqrt Real.pi)) := by
    have hlim := TauCeti.Contour.tendsto_integral_sin_div_atTop.const_mul (2 * w0)
    have hval : 2 * w0 * (Real.pi / 2) =
        m * (Real.Gamma (ν - 1 / 2) / Real.Gamma ν) * √Real.pi := by
      rw [hw0_val]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
      rw [Real.sq_sqrt Real.pi_pos.le]
    rwa [hval] at hlim
  have hrem : Tendsto (fun R : ℝ ↦ 2 * ∫ t in (0 : ℝ)..1,
      ((nearlyCosPowerWeight m ν t - w0) / t) * Real.sin (R * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_integral_sin_mul_zero_of_integrableOn hg_int).const_mul 2
  refine ((hmain.add hrem).congr' ?_).trans (by simp only [add_zero]; exact tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [hfubini hR, hsplit hR]

/-- Corollary recovering Eq (7) (`I_m = m * π`) from repaired Eq (18) at `ν = 1`. -/
theorem tendsto_integral_nearlyCosPower_one_atTop {m : ℝ} (hm : 0 < m) :
    Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, nearlyCos m x) atTop (𝓝 (m * Real.pi)) := by
  have h := tendsto_integral_nearlyCosPower_atTop hm (ν := 1) (by norm_num) (by linarith)
  simp only [nearlyCosPower_one_param] at h
  have hval : m * (Real.Gamma (1 - 1 / 2) / Real.Gamma 1) * √Real.pi = m * Real.pi := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq, Real.Gamma_one, div_one,
      mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]
  rwa [hval] at h

end Papers.arxiv_2410_22850

end
