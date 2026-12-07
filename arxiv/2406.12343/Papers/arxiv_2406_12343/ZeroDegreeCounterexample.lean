module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Rakshit, Shashank K. Shukla, Akshay
   S. Rane, "A note on improvement by iteration for the approximate solutions of second kind
   Fredholm integral equations with Green's kernels", arXiv:2406.12343v2,
   https://arxiv.org/abs/2406.12343, DOI: https://doi.org/10.1007/s41478-025-00882-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12343.NonGaussAndDirichletWitness
public import Papers.arxiv_2406_12343.ZeroDegreeSuperconvergence

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Counterexample to Proposition 3 at `r = 0` for `C^1` Inputs

Proposition 3 (`\label{p3}`, `GR-AR-SS_F.tex`, line 696) of Rakshit, Shukla, and Rane
(`arXiv:2406.12343v2`) asserts that for all $r \ge 0$, if $x \in C^{2r+1}([0, 1])$, then
$$\lVert K (I - P_n) K (I - P_n) x \rVert_\infty =
  \begin{cases} O(h^{2r+3}) & r \ge 1, \\ O(h^4) & r = 0. \end{cases}$$
At $r = 0$, the literal hypothesis $x \in C^{2r+1}([0, 1]) = C^1([0, 1])$ is insufficient: its
proof (line 753) restricts to $x \in C^2([0, 1])$.

This module constructs an explicit $C^1([0, 1])$ lacunary cosine series
$$x(t) := \sum_{k=0}^\infty \frac{2^{-(k+1)}}{M_k} \cos(2\pi M_k t), \qquad
  M_k := 2^{4^{k+1}},$$
and evaluates $K_{\mathrm{Dir}} (I - P_{n, 0}) K_{\mathrm{Dir}} (I - P_{n, 0}) x$ along
$n = M_m$ at $s = \frac{1}{2}$ for the genuine non-$C^1$ Dirichlet Sturm--Liouville Green's kernel
`(dirichletGreenLower, dirichletGreenUpper)`, proving under all standing assumptions and standard
Lean axioms that
$$\bigl\lVert K_{\mathrm{Dir}} (I - P_{n, 0}) K_{\mathrm{Dir}} (I - P_{n, 0}) x \bigr\rVert_\infty
  \neq O(h^4).$$

## Main declarations

* `Papers.arxiv_2406_12343.counterexampleInput`: lacunary cosine series $x \in C([0, 1])$.
* `Papers.arxiv_2406_12343.contDiffOn_one_counterexampleInput`: $x \in C^1([0, 1])$.
* `Papers.arxiv_2406_12343.proposition3_r_zero_counterexample`: standard-Lean-axioms disproof
  showing that `counterexampleInput` and the non-$C^1$ Dirichlet Green's kernel violate the literal
  `r = 0`, `C^1([0, 1])` statement of Proposition 3.
* `Papers.arxiv_2406_12343.not_forall_contDiffOn_one_isBigO_iterated_zero`: universal refutation
  of the literal `r = 0`, `C^1([0, 1])` claim over `IsGreenKernel 3` kernels whose Fredholm
  operator does not have eigenvalue `1`.

## Source correspondence

* `GR-AR-SS_F.tex` (`arXiv:2406.12343v2`), Section 3 (`\label{p3}`,
  line 696 vs. line 753).

## Formalization Notes

* `\label{p3}` (`GR-AR-SS_F.tex`, line 696) reads $x \in C^1([0, 1])$ at $r = 0$, whereas the true
  hypothesis (used on line 753 and in downstream Theorem 5 `\label{t5}`, line 788) is
  $x \in C^2([0, 1])$.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2406_12343

private abbrev LpIcc01 : Type := Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))

/-! ### 1. Lacunary cosine series `counterexampleInput ∈ C^1([0, 1])` -/

private def freqPow (k : ℕ) : ℕ := 2 ^ (4 ^ (k + 1))

private lemma freqPow_pos (k : ℕ) : 0 < freqPow k := by
  dsimp [freqPow]; positivity

private lemma freqPow_even (k : ℕ) : ∃ p : ℕ, 0 < p ∧ freqPow k = 2 * p := by
  have hexp : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨2 ^ (4 ^ (k + 1) - 1), by positivity, ?_⟩
  calc freqPow k = 2 ^ (4 ^ (k + 1)) := rfl
    _ = 2 ^ (4 ^ (k + 1) - 1 + 1) := by rw [Nat.sub_add_cancel hexp]
    _ = 2 * 2 ^ (4 ^ (k + 1) - 1) := by rw [pow_succ, mul_comm]

private lemma freqPow_mono : Monotone freqPow := fun _ _ h ↦
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ h))

private lemma freqPow_pow_four_le {k m : ℕ} (hkm : k < m) :
    (freqPow k : ℝ) ^ 4 ≤ (freqPow m : ℝ) := by
  have hexp : 4 * 4 ^ (k + 1) ≤ 4 ^ (m + 1) := by
    calc 4 * 4 ^ (k + 1) = 4 ^ (k + 1) * 4 := mul_comm _ _
      _ = 4 ^ (k + 2) := (pow_succ 4 (k + 1)).symm
      _ ≤ 4 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnat : (freqPow k) ^ 4 ≤ freqPow m := by
    dsimp [freqPow]
    rw [← Nat.pow_mul, Nat.mul_comm]
    exact Nat.pow_le_pow_right (by norm_num) hexp
  exact_mod_cast hnat

private lemma two_mul_four_pow_ge (m : ℕ) (hm : 1 ≤ m) : m + 1 ≤ 2 * 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
      calc k + 1 + 1 ≤ 4 * (k + 1) := by omega
        _ ≤ 4 * (2 * 4 ^ k) := Nat.mul_le_mul_left 4 ih
        _ = 2 * 4 ^ (k + 1) := by rw [pow_succ']; ring

private lemma freqPow_div_two_pow_ge (m : ℕ) (hm : 1 ≤ m) :
    (freqPow (m - 1) : ℝ) * (2 ^ (4 ^ m) : ℝ) * (2 ^ (m + 1) : ℝ) ≤ (freqPow m : ℝ) := by
  have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm
  have hexp : 4 ^ m + 4 ^ m + (m + 1) ≤ 4 ^ (m + 1) := by
    have h1 := two_mul_four_pow_ge m hm
    calc 4 ^ m + 4 ^ m + (m + 1) ≤ 4 ^ m + 4 ^ m + 2 * 4 ^ m := by omega
      _ = 4 * 4 ^ m := by ring
      _ = 4 ^ (m + 1) := (pow_succ' 4 m).symm
  have hnat : freqPow (m - 1) * 2 ^ (4 ^ m) * 2 ^ (m + 1) ≤ freqPow m := by
    dsimp [freqPow]
    rw [hm_eq, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by norm_num) hexp
  exact_mod_cast hnat

private def termCoeff (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (k + 1) / (freqPow k : ℝ)

private def cosMode (M : ℕ) (t : ℝ) : ℝ := Real.cos (2 * Real.pi * (M : ℝ) * t)

private def cosModeC (M : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun s ↦ cosMode M s.1, by dsimp [cosMode]; fun_prop⟩

private def xTerm (k : ℕ) (t : ℝ) : ℝ := termCoeff k * cosMode (freqPow k) t

private def xTermC (k : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun s ↦ xTerm k s.1, by dsimp [xTerm, cosMode]; fun_prop⟩

private lemma hasDerivAt_xTerm (k : ℕ) (t : ℝ) :
    HasDerivAt (xTerm k)
      (-((2 : ℝ)⁻¹ ^ (k + 1) * (2 * Real.pi) *
        Real.sin (2 * Real.pi * (freqPow k : ℝ) * t))) t := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * (freqPow k : ℝ) * y)
      (2 * Real.pi * (freqPow k : ℝ)) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi * (freqPow k : ℝ))
  have hcos : HasDerivAt (cosMode (freqPow k))
      (-Real.sin (2 * Real.pi * (freqPow k : ℝ) * t) * (2 * Real.pi * (freqPow k : ℝ))) t :=
    (Real.hasDerivAt_cos _).comp t hlin
  have hfreq_ne : (freqPow k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (freqPow_pos k).ne'
  refine (hcos.const_mul (termCoeff k)).congr_deriv ?_
  dsimp [termCoeff]; field_simp [hfreq_ne]

private lemma xTerm_norm_le (k : ℕ) (t : ℝ) : |xTerm k t| ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
  have hfreq_ge : (1 : ℝ) ≤ (freqPow k : ℝ) := by exact_mod_cast freqPow_pos k
  have hcoeff : |termCoeff k| ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by
    rw [termCoeff, abs_div, abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
    exact div_le_self (by positivity) hfreq_ge
  rw [xTerm, abs_mul]
  exact (mul_le_mul hcoeff (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq
    (mul_one _)

private lemma summable_half_pow_succ : Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) := by
  simpa [one_div, inv_pow, Function.comp_def] using
    summable_geometric_two.comp_injective Nat.succ_injective

private lemma summable_xTerm (t : ℝ) : Summable fun k ↦ xTerm k t :=
  .of_norm_bounded summable_half_pow_succ fun k ↦ by
    simpa [Real.norm_eq_abs] using xTerm_norm_le k t

private lemma contDiff_xSeriesFun :
    ContDiff ℝ 1 (fun t : ℝ ↦
      ∑' k : ℕ, ((2 : ℝ)⁻¹ ^ (k + 1) / (2 ^ (4 ^ (k + 1)) : ℝ)) *
        Real.cos (2 * Real.pi * (2 ^ (4 ^ (k + 1)) : ℝ) * t)) := by
  let v : ℕ → ℕ → ℝ := fun _ k ↦ 2 * Real.pi * (2 : ℝ)⁻¹ ^ (k + 1)
  have hcd : ∀ k : ℕ, ContDiff ℝ 1 (xTerm k) := fun k ↦ by
    change ContDiff ℝ 1
      (fun t : ℝ ↦ termCoeff k * Real.cos (2 * Real.pi * (freqPow k : ℝ) * t))
    fun_prop
  have hts : ContDiff ℝ 1 (fun t : ℝ ↦ ∑' k : ℕ, xTerm k t) := by
    refine contDiff_tsum (v := v) hcd
      (fun j _ ↦ summable_half_pow_succ.mul_left _) fun k i y hk ↦ ?_
    have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hk_nat : k ≤ 1 := by exact_mod_cast hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_nat with rfl | rfl
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (xTerm_norm_le i y).trans (le_mul_of_one_le_left (by positivity) hpi)
    · rw [norm_iteratedFDeriv_one]
      have hf : HasFDerivAt (xTerm i)
          (ContinuousLinearMap.toSpanSingleton ℝ
            (-((2 : ℝ)⁻¹ ^ (i + 1) * (2 * Real.pi) *
              Real.sin (2 * Real.pi * (freqPow i : ℝ) * y)))) y :=
        (hasDerivAt_xTerm i y).hasFDerivAt
      rw [hf.fderiv, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, abs_neg,
        abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (by linarith [Real.pi_pos])]
      have hsin := Real.abs_sin_le_one (2 * Real.pi * (freqPow i : ℝ) * y)
      calc (2 : ℝ)⁻¹ ^ (i + 1) * (2 * Real.pi) *
            |Real.sin (2 * Real.pi * (freqPow i : ℝ) * y)|
          ≤ (2 : ℝ)⁻¹ ^ (i + 1) * (2 * Real.pi) * 1 := by gcongr
        _ = v 1 i := by dsimp [v]; ring
  have hfun : (fun t : ℝ ↦ ∑' k : ℕ, xTerm k t) =
      fun t : ℝ ↦ ∑' k : ℕ, ((2 : ℝ)⁻¹ ^ (k + 1) / (2 ^ (4 ^ (k + 1)) : ℝ)) *
        Real.cos (2 * Real.pi * (2 ^ (4 ^ (k + 1)) : ℝ) * t) := funext fun t ↦
    tsum_congr fun k ↦ by
      dsimp [xTerm, termCoeff, cosMode, freqPow]; push_cast; rfl
  exact hfun ▸ hts

/-- Lacunary cosine series counterexample input
`x(t) = ∑' k, 2^{-(k+1)} / 2^{4^{k+1}} * cos(2 * π * 2^{4^{k+1}} * t)` in `C([0, 1], ℝ)`. -/
def counterexampleInput : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun s ↦ ∑' k : ℕ, ((2 : ℝ)⁻¹ ^ (k + 1) / (2 ^ (4 ^ (k + 1)) : ℝ)) *
      Real.cos (2 * Real.pi * (2 ^ (4 ^ (k + 1)) : ℝ) * s.1),
    contDiff_xSeriesFun.continuous.comp continuous_subtype_val⟩

/-- Definitional formula for `Papers.arxiv_2406_12343.counterexampleInput`. -/
theorem counterexampleInput_def :
    (counterexampleInput : Set.Icc (0 : ℝ) 1 → ℝ) =
      fun s ↦ ∑' k : ℕ, ((2 : ℝ)⁻¹ ^ (k + 1) / (2 ^ (4 ^ (k + 1)) : ℝ)) *
        Real.cos (2 * Real.pi * (2 ^ (4 ^ (k + 1)) : ℝ) * s.1) := by
  rfl

/-- Evaluation formula for `Papers.arxiv_2406_12343.counterexampleInput`. -/
@[simp, grind =]
theorem counterexampleInput_apply (s : Set.Icc (0 : ℝ) 1) :
    counterexampleInput s =
      ∑' k : ℕ, ((2 : ℝ)⁻¹ ^ (k + 1) / (2 ^ (4 ^ (k + 1)) : ℝ)) *
        Real.cos (2 * Real.pi * (2 ^ (4 ^ (k + 1)) : ℝ) * s.1) := by
  rfl

private lemma counterexampleInput_apply_xTerm (s : Set.Icc (0 : ℝ) 1) :
    counterexampleInput s = ∑' k : ℕ, xTerm k s.1 := by
  rw [counterexampleInput_apply]
  refine tsum_congr fun k ↦ ?_
  dsimp [xTerm, termCoeff, cosMode, freqPow]; push_cast; rfl

/-- `counterexampleInput` belongs to `C^1([0, 1])`. -/
theorem contDiffOn_one_counterexampleInput :
    ContDiffOn ℝ 1 (Set.IccExtend zero_le_one counterexampleInput) (Set.Icc (0 : ℝ) 1) :=
  contDiff_xSeriesFun.contDiffOn.congr fun t ht ↦ by
    rw [Set.IccExtend_of_mem zero_le_one counterexampleInput ht, counterexampleInput_apply]

/-! ### 2. Exact action of `K_Dir (I - P_{n,0}) K_Dir (I - P_{n,0})` on `cos(2π n t)` -/

private lemma integral_dirichletGreen_neg_secondDeriv_eq {g g' g'' : ℝ → ℝ}
    (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t)
    (hg'_cont : ContinuousOn g' (Set.Icc (0 : ℝ) 1))
    (hg''_cont : ContinuousOn g'' (Set.Icc (0 : ℝ) 1))
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1,
      greenGlue dirichletGreenLower dirichletGreenUpper (s, t) * (-g'' t)) = g s := by
  have hint_κ : ContinuousOn
      (fun t ↦ greenGlue dirichletGreenLower dirichletGreenUpper (s, t)) (Set.Icc (0 : ℝ) 1) :=
    (isGreenKernel_dirichletGreen 0).continuousOn_greenGlue.comp
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hs, ht⟩
  have hint_all : IntervalIntegrable
      (fun t ↦ greenGlue dirichletGreenLower dirichletGreenUpper (s, t) * (-g'' t)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((hint_κ.mul hg''_cont.neg).integrableOn_Icc)
  have hs01 : Set.uIcc 0 s ⊆ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right hs.2
  have hs11 : Set.uIcc s 1 ⊆ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hs.2, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_left hs.1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set hs01) (hint_all.mono_set hs11)]
  have hlow_eq : (∫ t in (0 : ℝ)..s,
        greenGlue dirichletGreenLower dirichletGreenUpper (s, t) * (-g'' t)) =
      -(1 - s) * ∫ t in (0 : ℝ)..s, t * g'' t := by
    have heq : Set.EqOn
        (fun t ↦ greenGlue dirichletGreenLower dirichletGreenUpper (s, t) * (-g'' t))
        (fun t ↦ -(1 - s) * (t * g'' t)) (Set.uIcc 0 s) := fun t ht ↦ by
      dsimp only
      rw [Set.uIcc_of_le hs.1] at ht
      rw [greenGlue_of_snd_le_fst ht.2, dirichletGreenLower_apply]; ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
  have hupp_eq : (∫ t in s..1,
        greenGlue dirichletGreenLower dirichletGreenUpper (s, t) * (-g'' t)) =
      -s * ∫ t in s..1, (1 - t) * g'' t := by
    have heq : Set.EqOn
        (fun t ↦ greenGlue dirichletGreenLower dirichletGreenUpper (s, t) * (-g'' t))
        (fun t ↦ -s * ((1 - t) * g'' t)) (Set.uIcc s 1) := fun t ht ↦ by
      dsimp only
      rw [Set.uIcc_of_le hs.2] at ht
      have hmem : (s, t) ∈ upperTriangle := ⟨hs.1, ht.1, ht.2⟩
      rw [(isGreenKernel_dirichletGreen 0).greenGlue_of_mem_upperTriangle hmem,
        dirichletGreenUpper_apply]; ring
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
  have hsub0s : Set.uIcc 0 s ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
  have hsubs1 : Set.uIcc s 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le hs.2]; exact Set.Icc_subset_Icc_left hs.1
  have hibp1 : (∫ t in (0 : ℝ)..s, t * g'' t) = s * g' s - 0 * g' 0 - ∫ t in (0 : ℝ)..s, 1 * g' t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ hasDerivAt_id' t) (fun t ht ↦ hg' t (hsub0s ht))
      (Continuous.intervalIntegrable continuous_const _ _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        ((hg''_cont.mono (Set.Icc_subset_Icc_right hs.2)).integrableOn_Icc))
  have hftc1 : (∫ t in (0 : ℝ)..s, 1 * g' t) = g s - g 0 := by
    simp_rw [one_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hg t (hsub0s ht))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        ((hg'_cont.mono (Set.Icc_subset_Icc_right hs.2)).integrableOn_Icc))
  have hibp2 : (∫ t in s..1, (1 - t) * g'' t) =
      (1 - 1) * g' 1 - (1 - s) * g' s - ∫ t in s..1, (-1) * g' t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ ↦ by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t))
      (fun t ht ↦ hg' t (hsubs1 ht))
      (Continuous.intervalIntegrable continuous_const _ _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
        ((hg''_cont.mono (Set.Icc_subset_Icc_left hs.1)).integrableOn_Icc))
  have hftc2 : (∫ t in s..1, (-1) * g' t) = -(g 1 - g s) := by
    simp_rw [neg_one_mul]
    rw [intervalIntegral.integral_neg]
    congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hg t (hsubs1 ht))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
        ((hg'_cont.mono (Set.Icc_subset_Icc_left hs.1)).integrableOn_Icc))
  rw [hlow_eq, hupp_eq, hibp1, hftc1, hibp2, hftc2, hg0, hg1]
  ring

private lemma cosMode_midpoint {n : ℕ} (hn : 0 < n) (k : Fin n) :
    cosMode n (uniformMidpoint n k) = -1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [cosMode, uniformMidpoint_def, uniformGridNode_def, uniformGridNode_def]
  have harg : 2 * Real.pi * (n : ℝ) *
      (((k.val : ℝ) / (n : ℝ) + ((k.val + 1 : ℕ) : ℝ) / (n : ℝ)) / 2) =
      (k.val : ℤ) * (2 * Real.pi) + Real.pi := by
    push_cast; field_simp [hn_ne]; ring
  rw [harg, Real.cos_int_mul_two_pi_add_pi]

private lemma ae_sub_proj_zero_cosModeC {n : ℕ} (hn : 0 < n) :
    ((continuousToLpInftyIcc (cosModeC n) -
        piecewiseInterpProj n 0 (continuousToLpInftyIcc (cosModeC n)) : LpIcc01) : ℝ → ℝ)
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun t ↦ 1 + cosMode n t := by
  refine ae_restrict_Icc_of_forall_subinterval hn fun j ↦ ?_
  have hmem : ∀ᵐ t ∂(volume.restrict (uniformSubinterval n j)), t ∈ uniformSubinterval n j :=
    ae_restrict_mem (by rw [uniformSubinterval_def]; exact measurableSet_Icc)
  filter_upwards [ae_eq_sub_piecewiseInterpProj_zero j (cosModeC n), hmem] with t ht ht_mem
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := uniformSubinterval_subset_Icc n j ht_mem
  have hm_icc : uniformMidpoint n j ∈ Set.Icc (0 : ℝ) 1 :=
    uniformSubinterval_subset_Icc n j (uniformMidpoint_mem_uniformSubinterval n j)
  rw [ht, Set.IccExtend_of_mem zero_le_one _ ht_icc,
    Set.IccExtend_of_mem zero_le_one _ hm_icc]
  change cosMode n t - cosMode n (uniformMidpoint n j) = 1 + cosMode n t
  rw [cosMode_midpoint hn j]; ring

private lemma greenFredholm_sub_proj_cosMode_eval {n : ℕ} (hn : 0 < n) (s : Set.Icc (0 : ℝ) 1) :
    greenFredholmFromLpCLM dirichletGreenLower dirichletGreenUpper (isGreenKernel_dirichletGreen 0)
        (continuousToLpInftyIcc (cosModeC n) -
          piecewiseInterpProj n 0 (continuousToLpInftyIcc (cosModeC n))) s =
      s.1 * (1 - s.1) / 2 +
        (cosMode n s.1 - 1) / (2 * Real.pi * (n : ℝ)) ^ 2 := by
  let u := continuousToLpInftyIcc (cosModeC n) -
    piecewiseInterpProj n 0 (continuousToLpInftyIcc (cosModeC n))
  rw [greenFredholmFromLpCLM_apply, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hint_ae : (∫ t in (0 : ℝ)..1,
        greenGlue dirichletGreenLower dirichletGreenUpper (s.1, t) * u t) =
      ∫ t in (0 : ℝ)..1,
        greenGlue dirichletGreenLower dirichletGreenUpper (s.1, t) * (1 + cosMode n t) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (ae_sub_proj_zero_cosModeC hn)]
      with t ht ht_mem
    rw [ht ht_mem]
  rw [hint_ae]
  let c : ℝ := 2 * Real.pi * (n : ℝ)
  have hc_ne : c ≠ 0 := by
    dsimp [c]; have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; positivity
  let g : ℝ → ℝ := fun t ↦ t * (1 - t) / 2 + (cosMode n t - 1) / c ^ 2
  let g' : ℝ → ℝ := fun t ↦ (1 - 2 * t) / 2 - Real.sin (c * t) / c
  let g'' : ℝ → ℝ := fun t ↦ -(1 + cosMode n t)
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
    have hq : HasDerivAt (fun y : ℝ ↦ y * (1 - y) / 2) ((1 - 2 * t) / 2) t := by
      have h1 := (hasDerivAt_id' t).fun_mul
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t))
      exact (h1.div_const 2).congr_deriv (by ring)
    have hlin : HasDerivAt (fun y : ℝ ↦ c * y) c t := by
      simpa using (hasDerivAt_id' t).const_mul c
    have hcos : HasDerivAt (fun y : ℝ ↦ (cosMode n y - 1) / c ^ 2)
        (-(Real.sin (c * t) / c)) t := by
      have h1 := ((Real.hasDerivAt_cos (c * t)).comp t hlin).sub_const (1 : ℝ)
      refine (h1.div_const (c ^ 2)).congr_deriv ?_
      field_simp [hc_ne]
    exact hq.fun_add hcos
  have hg' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t := fun t _ ↦ by
    have hq : HasDerivAt (fun y : ℝ ↦ (1 - 2 * y) / 2) (-1) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub
        ((hasDerivAt_id' t).const_mul 2)).div_const 2
      exact h1.congr_deriv (by ring)
    have hlin : HasDerivAt (fun y : ℝ ↦ c * y) c t := by
      simpa using (hasDerivAt_id' t).const_mul c
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (c * y) / c) (cosMode n t) t := by
      have h1 := ((Real.hasDerivAt_sin (c * t)).comp t hlin).div_const c
      refine h1.congr_deriv ?_
      change Real.cos (c * t) * c / c = cosMode n t
      rw [mul_div_cancel_right₀ _ hc_ne]; rfl
    exact (hq.fun_sub hsin).congr_deriv (by dsimp [g'']; ring)
  have hg0 : g 0 = 0 := by simp [g, cosMode]
  have hg1 : g 1 = 0 := by
    have hcos1 : cosMode n 1 = 1 := by
      rw [cosMode, mul_one,
        show 2 * Real.pi * (n : ℝ) = (n : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_int_mul_two_pi]
    simp [g, hcos1]
  have hres := integral_dirichletGreen_neg_secondDeriv_eq hg hg'
    (by dsimp [g']; fun_prop) (by dsimp [g'', cosMode]; fun_prop) hg0 hg1 s.2
  have hg''_eq : (fun t ↦ greenGlue dirichletGreenLower dirichletGreenUpper (s.1, t) * (-g'' t)) =
      fun t ↦ greenGlue dirichletGreenLower dirichletGreenUpper (s.1, t) * (1 + cosMode n t) := by
    ext t; dsimp [g'']; ring
  rw [hg''_eq] at hres
  exact hres

private lemma intervalIntegral_sub_uniformMidpoint_sq {n : ℕ} (hn : 0 < n) (k : Fin n) :
    (∫ t in (uniformGridNode n k.val)..(uniformGridNode n (k.val + 1)),
      (t - uniformMidpoint n k) ^ 2) = (meshStep n) ^ 3 / 12 := by
  let a := uniformGridNode n k.val
  let b := uniformGridNode n (k.val + 1)
  let m := uniformMidpoint n k
  have hder : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun y ↦ (y - m) ^ 3 / 3) ((t - m) ^ 2) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ y - m) 1 t := (hasDerivAt_id' t).sub_const m
    have hcub := hlin.fun_mul (hlin.fun_mul hlin)
    have hcub' : HasDerivAt (fun y : ℝ ↦ (y - m) ^ 3 / 3) ((t - m) ^ 2) t := by
      refine (hcub.div_const 3).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by ring) |>.congr_deriv ?_
      ring
    exact hcub'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((by fun_prop : Continuous fun t ↦ (t - m) ^ 2).intervalIntegrable a b)
  rw [hftc]
  have hm_eq : m = a + meshStep n / 2 := uniformMidpoint_eq_add_half_meshStep n k
  have hba : b - a = meshStep n := uniformGridNode_succ_sub hn k.val
  have hbm : b - m = meshStep n / 2 := by linarith
  have ham : a - m = -(meshStep n / 2) := by linarith
  change (b - m) ^ 3 / 3 - (a - m) ^ 3 / 3 = (meshStep n) ^ 3 / 12
  rw [hbm, ham]; ring

private lemma sum_range_two_mul_add_one (p : ℕ) :
    ∑ j ∈ Finset.range p, (2 * (j : ℝ) + 1) = (p : ℝ) ^ 2 := by
  induction p with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring

private lemma greenFredholm_sub_proj_quad_eval_half {p : ℕ} (hp : 0 < p) :
    let n := 2 * p
    let qC : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun s ↦ s.1 * (1 - s.1) / 2, by fun_prop⟩
    greenFredholmFromLpCLM dirichletGreenLower dirichletGreenUpper (isGreenKernel_dirichletGreen 0)
        (continuousToLpInftyIcc qC - piecewiseInterpProj n 0 (continuousToLpInftyIcc qC))
        ⟨1 / 2, by norm_num, by norm_num⟩ =
      (meshStep n) ^ 2 / 192 := by
  intro n qC
  have hn : 0 < n := Nat.mul_pos (by norm_num) hp
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hs_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let u := continuousToLpInftyIcc qC - piecewiseInterpProj n 0 (continuousToLpInftyIcc qC)
  rw [greenFredholmFromLpCLM_apply, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hint : IntervalIntegrable
      (fun t ↦ greenGlue dirichletGreenLower dirichletGreenUpper (1 / 2, t) * u t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (integrableOn_greenGlue_mul_lp (isGreenKernel_dirichletGreen 0) u hs_mem)
  rw [intervalIntegral_eq_sum_uniformGridNode hn hint]
  let fTerm : ℕ → ℝ := fun k ↦
    if k < p then
      (1 / 4 - 3 / 4 * ((2 * (k : ℝ) + 1) / (2 * (n : ℝ)))) * ((meshStep n) ^ 3 / 12)
    else
      (1 / 4 - 3 / 4 * (1 - (2 * (k : ℝ) + 1) / (2 * (n : ℝ)))) * ((meshStep n) ^ 3 / 12)
  have hcell : ∀ k : Fin n,
      (∫ t in (uniformGridNode n k.val)..(uniformGridNode n (k.val + 1)),
        greenGlue dirichletGreenLower dirichletGreenUpper (1 / 2, t) * u t) =
      fTerm k.val := fun k ↦ by
    let a := uniformGridNode n k.val
    let b := uniformGridNode n (k.val + 1)
    let m := uniformMidpoint n k
    have hab : a ≤ b := (uniformGridNode_lt_succ hn k.val).le
    have hsub_ab : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [← uniformSubinterval_def]; exact uniformSubinterval_subset_Icc n k
    have hm_ab : m ∈ Set.Icc a b :=
      mem_uniformSubinterval_iff.mp (uniformMidpoint_mem_uniformSubinterval n k)
    have hm_val : m = (2 * (k.val : ℝ) + 1) / (2 * (n : ℝ)) := by
      rw [show m = uniformMidpoint n k from rfl, uniformMidpoint_def, uniformGridNode_def,
        uniformGridNode_def]
      push_cast; field_simp [hn_ne]; ring
    have hae_cell : (∫ t in a..b,
          greenGlue dirichletGreenLower dirichletGreenUpper (1 / 2, t) * u t) =
        ∫ t in a..b, greenGlue dirichletGreenLower dirichletGreenUpper (1 / 2, t) *
          (t * (1 - t) / 2 - m * (1 - m) / 2) := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← uniformSubinterval_def]
      refine integral_congr_ae ?_
      have hmem : ∀ᵐ t ∂(volume.restrict (uniformSubinterval n k)), t ∈ uniformSubinterval n k :=
        ae_restrict_mem (by rw [uniformSubinterval_def]; exact measurableSet_Icc)
      filter_upwards [ae_eq_sub_piecewiseInterpProj_zero k qC, hmem] with t ht ht_mem
      rw [uniformSubinterval_def] at ht_mem
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := hsub_ab ht_mem
      have hm_icc : m ∈ Set.Icc (0 : ℝ) 1 := hsub_ab hm_ab
      rw [ht, Set.IccExtend_of_mem zero_le_one _ ht_icc,
        Set.IccExtend_of_mem zero_le_one _ hm_icc]
      rfl
    rw [hae_cell]
    have h1 : (∫ t in a..b, (t - m)) = 0 := by
      simpa using intervalIntegral_sub_uniformMidpoint_pow_odd_eq_zero n 0 k
    have h2 : (∫ t in a..b, (t - m) ^ 2) = (meshStep n) ^ 3 / 12 :=
      intervalIntegral_sub_uniformMidpoint_sq hn k
    have h3 : (∫ t in a..b, (t - m) ^ 3) = 0 :=
      intervalIntegral_sub_uniformMidpoint_cube_eq_zero n k
    rcases lt_or_ge k.val p with hlt | hge
    · have hb_half : b ≤ 1 / 2 := by
        dsimp [b]
        rw [uniformGridNode_def, div_le_iff₀ (by positivity)]
        have hle_n : (2 : ℝ) * ((k.val : ℝ) + 1) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : 2 * (k.val + 1) ≤ n)
        push_cast; linarith
      have heq_κ : Set.EqOn
          (fun t ↦ greenGlue dirichletGreenLower dirichletGreenUpper (1 / 2, t) *
            (t * (1 - t) / 2 - m * (1 - m) / 2))
          (fun t ↦ (m / 2 * (1 / 2 - m)) * (t - m) +
            (1 / 4 - 3 / 4 * m) * (t - m) ^ 2 + (-1 / 4) * (t - m) ^ 3)
          (Set.uIcc a b) := fun t ht ↦ by
        dsimp only
        rw [Set.uIcc_of_le hab] at ht
        rw [greenGlue_of_snd_le_fst (ht.2.trans hb_half), dirichletGreenLower_apply]; ring
      rw [intervalIntegral.integral_congr heq_κ]
      have hi1 : IntervalIntegrable (fun t ↦ (m / 2 * (1 / 2 - m)) * (t - m)) volume a b :=
        (by fun_prop : Continuous fun t ↦ (m / 2 * (1 / 2 - m)) * (t - m)).intervalIntegrable a b
      have hi2 : IntervalIntegrable (fun t ↦ (1 / 4 - 3 / 4 * m) * (t - m) ^ 2) volume a b :=
        (by fun_prop :
          Continuous fun t ↦ (1 / 4 - 3 / 4 * m) * (t - m) ^ 2).intervalIntegrable a b
      have hi3 : IntervalIntegrable (fun t ↦ (-1 / 4 : ℝ) * (t - m) ^ 3) volume a b :=
        (by fun_prop : Continuous fun t ↦ (-1 / 4 : ℝ) * (t - m) ^ 3).intervalIntegrable a b
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, h1, h2, h3, mul_zero, mul_zero, zero_add, add_zero]
      simp [fTerm, hlt, hm_val]
    · have ha_half : 1 / 2 ≤ a := by
        dsimp [a]
        rw [uniformGridNode_def, le_div_iff₀ (by positivity)]
        have hle_n : (n : ℝ) ≤ 2 * (k.val : ℝ) := by
          exact_mod_cast (by omega : n ≤ 2 * k.val)
        linarith
      have heq_κ : Set.EqOn
          (fun t ↦ greenGlue dirichletGreenLower dirichletGreenUpper (1 / 2, t) *
            (t * (1 - t) / 2 - m * (1 - m) / 2))
          (fun t ↦ ((1 - m) / 2 * (1 / 2 - m)) * (t - m) +
            (1 / 4 - 3 / 4 * (1 - m)) * (t - m) ^ 2 + (1 / 4) * (t - m) ^ 3)
          (Set.uIcc a b) := fun t ht ↦ by
        dsimp only
        rw [Set.uIcc_of_le hab] at ht
        have hmem_ut : (1 / 2, t) ∈ upperTriangle :=
          ⟨by norm_num, ha_half.trans ht.1, (hsub_ab ht).2⟩
        rw [(isGreenKernel_dirichletGreen 0).greenGlue_of_mem_upperTriangle hmem_ut,
          dirichletGreenUpper_apply]; ring
      rw [intervalIntegral.integral_congr heq_κ]
      have hi1 : IntervalIntegrable
          (fun t ↦ ((1 - m) / 2 * (1 / 2 - m)) * (t - m)) volume a b :=
        (by fun_prop :
          Continuous fun t ↦ ((1 - m) / 2 * (1 / 2 - m)) * (t - m)).intervalIntegrable a b
      have hi2 : IntervalIntegrable
          (fun t ↦ (1 / 4 - 3 / 4 * (1 - m)) * (t - m) ^ 2) volume a b :=
        (by fun_prop :
          Continuous fun t ↦ (1 / 4 - 3 / 4 * (1 - m)) * (t - m) ^ 2).intervalIntegrable a b
      have hi3 : IntervalIntegrable (fun t ↦ (1 / 4 : ℝ) * (t - m) ^ 3) volume a b :=
        (by fun_prop : Continuous fun t ↦ (1 / 4 : ℝ) * (t - m) ^ 3).intervalIntegrable a b
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, h1, h2, h3, mul_zero, mul_zero, zero_add, add_zero]
      simp [fTerm, not_lt.mpr hge, hm_val]
  simp_rw [hcell, Fin.sum_univ_eq_sum_range fTerm n]
  rw [show n = p + p by omega, Finset.sum_range_add]
  have hsum1 : (∑ j ∈ Finset.range p, fTerm j) = ((p : ℝ) / 16) * ((meshStep n) ^ 3 / 12) := by
    have hcongr : ∑ j ∈ Finset.range p, fTerm j =
        ∑ j ∈ Finset.range p,
          ((1 / 4 : ℝ) * ((meshStep n) ^ 3 / 12) -
            (3 / 4 * ((meshStep n) ^ 3 / 12) / (2 * (n : ℝ))) * (2 * (j : ℝ) + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < p := Finset.mem_range.mp hj
      simp only [fTerm, hj_lt, ↓reduceIte]; ring
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, sum_range_two_mul_add_one p]
    have hn_p : (n : ℝ) = 2 * (p : ℝ) := by dsimp [n]; push_cast; ring
    rw [hn_p]; field_simp [hp_ne]; ring
  have hsum2 : (∑ j ∈ Finset.range p, fTerm (p + j)) =
      ((p : ℝ) / 16) * ((meshStep n) ^ 3 / 12) := by
    have hcongr : ∑ j ∈ Finset.range p, fTerm (p + j) =
        ∑ j ∈ Finset.range p,
          (((-1 / 2 + 3 / 4 * ((p : ℝ) / (n : ℝ))) * ((meshStep n) ^ 3 / 12)) +
            (3 / 4 * ((meshStep n) ^ 3 / 12) / (2 * (n : ℝ))) * (2 * (j : ℝ) + 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hge : ¬ p + j < p := by omega
      simp only [fTerm, hge, ↓reduceIte]
      push_cast; ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, sum_range_two_mul_add_one p]
    have hn_p : (n : ℝ) = 2 * (p : ℝ) := by dsimp [n]; push_cast; ring
    rw [hn_p]; field_simp [hp_ne]; ring
  rw [hsum1, hsum2]
  simp only [n, meshStep_def]
  push_cast
  field_simp [hp_ne]
  ring

private lemma sub_piecewiseInterpProj_zero_const_one (n : ℕ) (hn : 0 < n) :
    continuousToLpInftyIcc (ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℝ)) -
      piecewiseInterpProj n 0
        (continuousToLpInftyIcc (ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℝ))) = 0 := by
  apply Lp.ext
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (continuousToLpInftyIcc (ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℝ)) -
        piecewiseInterpProj n 0
          (continuousToLpInftyIcc (ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℝ)))) t =
        (0 : ℝ) := by
    refine ae_restrict_Icc_of_forall_subinterval hn fun j ↦ ?_
    filter_upwards [ae_eq_sub_piecewiseInterpProj_zero j
      (ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℝ))] with t ht
    rw [ht]; simp [Set.IccExtend_apply]
  filter_upwards [hae, Lp.coeFn_zero ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))] with t ht hz
  rw [ht, hz, Pi.zero_apply]

private lemma greenFredholm_iterated_cosMode_eval_half {p : ℕ} (hp : 0 < p) :
    let n := 2 * p
    (1 / 192 : ℝ) * (meshStep n) ^ 2 ≤
      greenFredholmFromLpCLM dirichletGreenLower dirichletGreenUpper
        (isGreenKernel_dirichletGreen 0)
        ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
          (greenFredholmLpEndCLM dirichletGreenLower dirichletGreenUpper
            (isGreenKernel_dirichletGreen 0)
            ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
              (continuousToLpInftyIcc (cosModeC n)))))
        ⟨1 / 2, by norm_num, by norm_num⟩ := by
  intro n
  have hn : 0 < n := Nat.mul_pos (by norm_num) hp
  let qC : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun s ↦ s.1 * (1 - s.1) / 2, by fun_prop⟩
  let w := greenFredholmFromLpCLM dirichletGreenLower dirichletGreenUpper
    (isGreenKernel_dirichletGreen 0)
    ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
      (continuousToLpInftyIcc (cosModeC n)))
  let c : ℝ := (2 * Real.pi * (n : ℝ)) ^ 2
  have hc_pos : 0 < c := by
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp [c]; positivity
  have hw_eq : w = qC + c⁻¹ • (cosModeC n - ContinuousMap.const _ 1) := by
    ext s
    have h := greenFredholm_sub_proj_cosMode_eval hn s
    change greenFredholmFromLpCLM dirichletGreenLower dirichletGreenUpper
        (isGreenKernel_dirichletGreen 0)
        (continuousToLpInftyIcc (cosModeC n) -
          piecewiseInterpProj n 0 (continuousToLpInftyIcc (cosModeC n))) s =
      s.1 * (1 - s.1) / 2 + ((2 * Real.pi * (n : ℝ)) ^ 2)⁻¹ * (cosMode n s.1 - 1)
    rw [h, div_eq_inv_mul]; ring
  have hconst : (ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
      (continuousToLpInftyIcc (ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℝ))) = 0 :=
    sub_piecewiseInterpProj_zero_const_one n hn
  have h1 : (ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
      (continuousToLpInftyIcc w) =
      (ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0) (continuousToLpInftyIcc qC) +
      c⁻¹ • (ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
        (continuousToLpInftyIcc (cosModeC n)) := by
    have hmap : continuousToLpInftyIcc (qC + c⁻¹ • (cosModeC n - ContinuousMap.const _ 1)) =
        continuousToLpInftyIcc qC + c⁻¹ • (continuousToLpInftyIcc (cosModeC n) -
          continuousToLpInftyIcc (ContinuousMap.const _ 1)) := by
      rw [map_add, map_smul, map_sub]
    rw [hw_eq, hmap, map_add, map_smul, map_sub, hconst, sub_zero]
  have hw_eval : greenFredholmLpEndCLM dirichletGreenLower dirichletGreenUpper
      (isGreenKernel_dirichletGreen 0)
      ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
        (continuousToLpInftyIcc (cosModeC n))) = continuousToLpInftyIcc w :=
    greenFredholmLpEndCLM_apply _ _ _ _
  rw [hw_eval, h1, map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  have hq_eval := greenFredholm_sub_proj_quad_eval_half hp
  have hw_half : w ⟨1 / 2, by norm_num, by norm_num⟩ = 1 / 8 := by
    rw [hw_eq, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      ContinuousMap.const_apply]
    have harg : 2 * Real.pi * (n : ℝ) * (1 / 2 : ℝ) = (p : ℤ) * (2 * Real.pi) := by
      dsimp [n]; push_cast; ring
    have hcos : cosMode n (1 / 2) = 1 := by
      rw [cosMode, harg, Real.cos_int_mul_two_pi]
    change (1 / 2 : ℝ) * (1 - 1 / 2) / 2 + c⁻¹ * (cosMode n (1 / 2) - 1) = 1 / 8
    rw [hcos]; norm_num
  have hq_eq : greenFredholmFromLpCLM dirichletGreenLower dirichletGreenUpper
      (isGreenKernel_dirichletGreen 0)
      ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0) (continuousToLpInftyIcc qC))
      ⟨1 / 2, by norm_num, by norm_num⟩ = (meshStep n) ^ 2 / 192 := by
    simpa using hq_eval
  have hw_nn : 0 ≤ c⁻¹ * w ⟨1 / 2, by norm_num, by norm_num⟩ := by
    rw [hw_half]; positivity
  change _ + c⁻¹ * w ⟨1 / 2, by norm_num, by norm_num⟩ ≥ _
  rw [hq_eq]
  linarith

/-! ### 3. Bounds on the prefix `k < m` and tail `k > m`, and main refutation -/

private def iteratedZeroOp (n : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (greenFredholmFromLpCLM dirichletGreenLower dirichletGreenUpper
      (isGreenKernel_dirichletGreen 0)).comp
    ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0).comp
      ((greenFredholmLpEndCLM dirichletGreenLower dirichletGreenUpper
          (isGreenKernel_dirichletGreen 0)).comp
        ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0).comp
          continuousToLpInftyIcc.toContinuousLinearMap)))

private lemma iteratedZeroOp_apply (n : ℕ) (y : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    iteratedZeroOp n y =
      greenFredholmFromLpCLM dirichletGreenLower dirichletGreenUpper
        (isGreenKernel_dirichletGreen 0)
        ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
          (greenFredholmLpEndCLM dirichletGreenLower dirichletGreenUpper
            (isGreenKernel_dirichletGreen 0)
            ((ContinuousLinearMap.id ℝ LpIcc01 - piecewiseInterpProj n 0)
              (continuousToLpInftyIcc y)))) :=
  rfl

private lemma cNormIcc_two_xTerm_le (k : ℕ) :
    cNormIcc 2 (Set.IccExtend zero_le_one (xTermC k)) ≤
      64 * (2 : ℝ)⁻¹ ^ (k + 1) * (freqPow k : ℝ) := by
  let xExt := Set.IccExtend zero_le_one (xTermC k)
  have hfreq_ge : (1 : ℝ) ≤ (freqPow k : ℝ) := by exact_mod_cast freqPow_pos k
  have hpi4 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  have hcc : ∀ t ∈ Set.Icc (0 : ℝ) 1, xExt t = xTerm k t := fun t ht ↦ by
    dsimp [xExt]
    rw [Set.IccExtend_of_mem zero_le_one _ ht]; rfl
  have hcc_eq : Set.EqOn xExt (xTerm k) (Set.Icc (0 : ℝ) 1) := fun t ht ↦ hcc t ht
  have hd1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      derivWithin xExt (Set.Icc (0 : ℝ) 1) t =
        -((2 : ℝ)⁻¹ ^ (k + 1) * (2 * Real.pi) *
          Real.sin (2 * Real.pi * (freqPow k : ℝ) * t)) := fun t ht ↦ by
    have hd_orig : HasDerivWithinAt (xTerm k)
        (-((2 : ℝ)⁻¹ ^ (k + 1) * (2 * Real.pi) *
          Real.sin (2 * Real.pi * (freqPow k : ℝ) * t))) (Set.Icc (0 : ℝ) 1) t :=
      (hasDerivAt_xTerm k t).hasDerivWithinAt
    exact (hd_orig.congr hcc_eq (hcc t ht)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hd2_at : ∀ t : ℝ, HasDerivAt
      (fun y : ℝ ↦ -((2 : ℝ)⁻¹ ^ (k + 1) * (2 * Real.pi) *
        Real.sin (2 * Real.pi * (freqPow k : ℝ) * y)))
      (-((2 : ℝ)⁻¹ ^ (k + 1) * (2 * Real.pi) ^ 2 * (freqPow k : ℝ) *
        cosMode (freqPow k) t)) t := fun t ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * (freqPow k : ℝ) * y)
        (2 * Real.pi * (freqPow k : ℝ)) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi * (freqPow k : ℝ))
    have hsin := (Real.hasDerivAt_sin (2 * Real.pi * (freqPow k : ℝ) * t)).comp t hlin
    exact ((hsin.const_mul ((2 : ℝ)⁻¹ ^ (k + 1) * (2 * Real.pi))).neg).congr_deriv
      (by dsimp [cosMode]; ring)
  refine cNormIcc_le_of_forall fun i hi ↦ ?_
  refine derivSupNormIcc_le_of_forall fun t ht ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [iteratedDerivWithin_zero, show Set.IccExtend zero_le_one (xTermC k) t = xTerm k t from
      hcc t ht]
    calc |xTerm k t| ≤ (2 : ℝ)⁻¹ ^ (k + 1) := xTerm_norm_le k t
      _ ≤ 64 * (2 : ℝ)⁻¹ ^ (k + 1) * (freqPow k : ℝ) := by
          have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
          nlinarith
  · rw [iteratedDerivWithin_one, hd1 t ht, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (by positivity), abs_of_pos (by linarith [Real.pi_pos])]
    have hsin := Real.abs_sin_le_one (2 * Real.pi * (freqPow k : ℝ) * t)
    calc (2 : ℝ)⁻¹ ^ (k + 1) * (2 * Real.pi) * |Real.sin _|
        ≤ (2 : ℝ)⁻¹ ^ (k + 1) * 8 * 1 := by gcongr
      _ ≤ 64 * (2 : ℝ)⁻¹ ^ (k + 1) * (freqPow k : ℝ) := by
          have : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
          nlinarith
  · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hd_within : HasDerivWithinAt (derivWithin xExt (Set.Icc (0 : ℝ) 1))
        (-((2 : ℝ)⁻¹ ^ (k + 1) * (2 * Real.pi) ^ 2 * (freqPow k : ℝ) *
          cosMode (freqPow k) t)) (Set.Icc (0 : ℝ) 1) t :=
      ((hd2_at t).hasDerivWithinAt).congr hd1 (hd1 t ht)
    rw [hd_within.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht), abs_neg, abs_mul, abs_mul,
      abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _)]
    have hcos : |cosMode (freqPow k) t| ≤ 1 := Real.abs_cos_le_one _
    have hsq : (2 * Real.pi) ^ 2 ≤ 64 := by nlinarith [Real.pi_pos]
    calc (2 : ℝ)⁻¹ ^ (k + 1) * (2 * Real.pi) ^ 2 * (freqPow k : ℝ) * |cosMode (freqPow k) t|
        ≤ (2 : ℝ)⁻¹ ^ (k + 1) * 64 * (freqPow k : ℝ) * 1 := by gcongr
      _ = 64 * (2 : ℝ)⁻¹ ^ (k + 1) * (freqPow k : ℝ) := by ring

private lemma norm_iteratedZeroOp_prefix_le {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n) :
    ‖iteratedZeroOp n (∑ k ∈ Finset.range m, xTermC k)‖ ≤
      22 * (greenConstC13 dirichletGreenLower dirichletGreenUpper) ^ 2 * 64 *
        (freqPow (m - 1) : ℝ) * (meshStep n) ^ 4 := by
  let C13 := greenConstC13 dirichletGreenLower dirichletGreenUpper
  have hC13 : 0 ≤ C13 := greenConstC13_nonneg _ _
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  have hterm : ∀ k ∈ Finset.range m,
      ‖iteratedZeroOp n (xTermC k)‖ ≤
        22 * C13 ^ 2 * 64 * (freqPow (m - 1) : ℝ) * (meshStep n) ^ 4 *
          (2 : ℝ)⁻¹ ^ (k + 1) := fun k hk ↦ by
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hcd : ContDiffOn ℝ 2 (Set.IccExtend zero_le_one (xTermC k)) (Set.Icc (0 : ℝ) 1) := by
      have hs : ContDiff ℝ 2
          (fun t : ℝ ↦ termCoeff k * Real.cos (2 * Real.pi * (freqPow k : ℝ) * t)) := by
        fun_prop
      exact hs.contDiffOn.congr fun t ht ↦ by
        rw [Set.IccExtend_of_mem zero_le_one _ ht]; rfl
    have hbd := norm_greenFredholmFromLpCLM_iterated_sub_piecewiseInterpProj_zero_le
      (isGreenKernel_dirichletGreen 3) le_rfl hn hcd
    have hc_le := cNormIcc_two_xTerm_le k
    have hfreq_le : (freqPow k : ℝ) ≤ (freqPow (m - 1) : ℝ) := by
      exact_mod_cast freqPow_mono (by omega : k ≤ m - 1)
    rw [iteratedZeroOp_apply]
    calc ‖greenFredholmFromLpCLM dirichletGreenLower dirichletGreenUpper
            (isGreenKernel_dirichletGreen 0) _‖
        ≤ 22 * C13 ^ 2 * cNormIcc 2 (Set.IccExtend zero_le_one (xTermC k)) * (meshStep n) ^ 4 :=
          hbd
      _ ≤ 22 * C13 ^ 2 * (64 * (2 : ℝ)⁻¹ ^ (k + 1) * (freqPow k : ℝ)) * (meshStep n) ^ 4 := by
          gcongr
      _ ≤ 22 * C13 ^ 2 * (64 * (2 : ℝ)⁻¹ ^ (k + 1) * (freqPow (m - 1) : ℝ)) *
            (meshStep n) ^ 4 := by gcongr
      _ = 22 * C13 ^ 2 * 64 * (freqPow (m - 1) : ℝ) * (meshStep n) ^ 4 *
            (2 : ℝ)⁻¹ ^ (k + 1) := by ring
  have hsum_half : (∑ k ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (k + 1)) ≤ 1 := by
    clear hm hn hterm
    induction m with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ']
        have hshift : (∑ i ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (i + 1 + 1)) =
            (2 : ℝ)⁻¹ * ∑ i ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (i + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ']
        rw [hshift, pow_one]
        linarith
  calc ‖iteratedZeroOp n (∑ k ∈ Finset.range m, xTermC k)‖
      = ‖∑ k ∈ Finset.range m, iteratedZeroOp n (xTermC k)‖ := by rw [map_sum]
    _ ≤ ∑ k ∈ Finset.range m, ‖iteratedZeroOp n (xTermC k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range m,
          (22 * C13 ^ 2 * 64 * (freqPow (m - 1) : ℝ) * (meshStep n) ^ 4) *
            (2 : ℝ)⁻¹ ^ (k + 1) := Finset.sum_le_sum hterm
    _ = (22 * C13 ^ 2 * 64 * (freqPow (m - 1) : ℝ) * (meshStep n) ^ 4) *
          ∑ k ∈ Finset.range m, (2 : ℝ)⁻¹ ^ (k + 1) := (Finset.mul_sum _ _ _).symm
    _ ≤ (22 * C13 ^ 2 * 64 * (freqPow (m - 1) : ℝ) * (meshStep n) ^ 4) * 1 :=
        mul_le_mul_of_nonneg_left hsum_half (by positivity)
    _ = 22 * C13 ^ 2 * 64 * (freqPow (m - 1) : ℝ) * (meshStep n) ^ 4 := mul_one _

private lemma norm_greenFredholmFromLpCLM_dirichletGreen_le (u : LpIcc01) :
    ‖greenFredholmFromLpCLM dirichletGreenLower dirichletGreenUpper
      (isGreenKernel_dirichletGreen 0) u‖ ≤ ‖u‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun s ↦ ?_
  rw [greenFredholmFromLpCLM_apply]
  have hle := norm_setIntegral_Icc_le_of_ae_lp_le zero_le_one le_rfl le_rfl u
    (f := fun t ↦ greenGlue dirichletGreenLower dirichletGreenUpper (s.1, t))
    (fun t ht ↦ by
      have hnn := greenGlue_dirichletGreen_nonneg s.2 ht
      rw [abs_of_nonneg hnn, greenGlue_def]
      split_ifs
      · rw [dirichletGreenLower_apply]; nlinarith [s.2.1, s.2.2, ht.1, ht.2]
      · rw [dirichletGreenUpper_apply]; nlinarith [s.2.1, s.2.2, ht.1, ht.2])
    zero_le_one
  simpa using hle

private lemma norm_iteratedZeroOp_le (n : ℕ) (y : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ‖iteratedZeroOp n y‖ ≤ 4 * ‖y‖ := by
  rw [iteratedZeroOp_apply]
  let P := piecewiseInterpProj n 0
  have hP : ‖ContinuousLinearMap.id ℝ LpIcc01 - P‖ ≤ 2 := by
    calc ‖ContinuousLinearMap.id ℝ LpIcc01 - P‖
        ≤ ‖ContinuousLinearMap.id ℝ LpIcc01‖ + ‖P‖ := norm_sub_le _ _
      _ ≤ 1 + refLebesgueConst 0 :=
          add_le_add ContinuousLinearMap.norm_id_le (norm_piecewiseInterpProj_le n 0)
      _ = 2 := by rw [refLebesgueConst_zero]; norm_num
  let u₁ := (ContinuousLinearMap.id ℝ LpIcc01 - P) (continuousToLpInftyIcc y)
  have hu₁ : ‖u₁‖ ≤ 2 * ‖y‖ :=
    ((ContinuousLinearMap.id ℝ LpIcc01 - P).le_opNorm _).trans
      (by rw [norm_continuousToLpInftyIcc]; exact mul_le_mul_of_nonneg_right hP (norm_nonneg y))
  let w := greenFredholmFromLpCLM dirichletGreenLower dirichletGreenUpper
    (isGreenKernel_dirichletGreen 0) u₁
  have hw : ‖w‖ ≤ 2 * ‖y‖ :=
    (norm_greenFredholmFromLpCLM_dirichletGreen_le u₁).trans hu₁
  let u₂ := (ContinuousLinearMap.id ℝ LpIcc01 - P)
    (greenFredholmLpEndCLM dirichletGreenLower dirichletGreenUpper
      (isGreenKernel_dirichletGreen 0) u₁)
  have hu₂ : ‖u₂‖ ≤ 4 * ‖y‖ := by
    have hK : ‖greenFredholmLpEndCLM dirichletGreenLower dirichletGreenUpper
        (isGreenKernel_dirichletGreen 0) u₁‖ ≤ 2 * ‖y‖ := by
      rw [greenFredholmLpEndCLM_apply, norm_continuousToLpInftyIcc]; exact hw
    calc ‖u₂‖ ≤ ‖ContinuousLinearMap.id ℝ LpIcc01 - P‖ * ‖_‖ :=
            (ContinuousLinearMap.id ℝ LpIcc01 - P).le_opNorm _
      _ ≤ 2 * (2 * ‖y‖) := mul_le_mul hP hK (norm_nonneg _) (by norm_num)
      _ = 4 * ‖y‖ := by ring
  exact (norm_greenFredholmFromLpCLM_dirichletGreen_le u₂).trans hu₂

private lemma norm_tail_le (m : ℕ) :
    ‖counterexampleInput - ∑ k ∈ Finset.range (m + 1), xTermC k‖ ≤
      (2 : ℝ)⁻¹ ^ (m + 1) * (meshStep (freqPow m)) ^ 4 := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
  have hs_eq : (counterexampleInput - ∑ k ∈ Finset.range (m + 1), xTermC k) s =
      ∑' k : ℕ, xTerm (k + (m + 1)) s.1 := by
    rw [ContinuousMap.sub_apply, counterexampleInput_apply_xTerm]
    have hsum_val : (∑ k ∈ Finset.range (m + 1), xTermC k) s =
        ∑ k ∈ Finset.range (m + 1), xTerm k s.1 := by
      simp [xTermC]
    rw [hsum_val, ← (summable_xTerm s.1).sum_add_tsum_nat_add (m + 1)]
    ring
  rw [hs_eq, Real.norm_eq_abs]
  have hbound_k : ∀ k : ℕ, ‖xTerm (k + (m + 1)) s.1‖ ≤
      ((2 : ℝ)⁻¹ ^ (m + 2) / (freqPow (m + 1) : ℝ)) * (2 : ℝ)⁻¹ ^ k := fun k ↦ by
    rw [Real.norm_eq_abs, xTerm, termCoeff, abs_mul, abs_div,
      abs_of_nonneg (by positivity), abs_of_nonneg (Nat.cast_nonneg _)]
    have hfreq_le : (freqPow (m + 1) : ℝ) ≤ (freqPow (k + (m + 1)) : ℝ) := by
      exact_mod_cast freqPow_mono (Nat.le_add_left (m + 1) k)
    have hfreq_pos : (0 : ℝ) < (freqPow (m + 1) : ℝ) := by exact_mod_cast freqPow_pos (m + 1)
    have hdiv_le : (2 : ℝ)⁻¹ ^ (k + (m + 1) + 1) / (freqPow (k + (m + 1)) : ℝ) ≤
        (2 : ℝ)⁻¹ ^ (k + (m + 1) + 1) / (freqPow (m + 1) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hfreq_pos hfreq_le
    calc ((2 : ℝ)⁻¹ ^ (k + (m + 1) + 1) / (freqPow (k + (m + 1)) : ℝ)) *
          |cosMode (freqPow (k + (m + 1))) s.1|
        ≤ ((2 : ℝ)⁻¹ ^ (k + (m + 1) + 1) / (freqPow (m + 1) : ℝ)) * 1 :=
          mul_le_mul hdiv_le (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = ((2 : ℝ)⁻¹ ^ (m + 2) / (freqPow (m + 1) : ℝ)) * (2 : ℝ)⁻¹ ^ k := by
          rw [mul_one, show k + (m + 1) + 1 = (m + 2) + k by omega, pow_add]; ring
  have htsum_rhs : HasSum (fun k : ℕ ↦ ((2 : ℝ)⁻¹ ^ (m + 2) / (freqPow (m + 1) : ℝ)) *
      (2 : ℝ)⁻¹ ^ k) (((2 : ℝ)⁻¹ ^ (m + 2) / (freqPow (m + 1) : ℝ)) * 2) := by
    simpa [one_div] using
      hasSum_geometric_two.mul_left ((2 : ℝ)⁻¹ ^ (m + 2) / (freqPow (m + 1) : ℝ))
  have hnorm_tsum : ‖∑' k : ℕ, xTerm (k + (m + 1)) s.1‖ ≤
      ((2 : ℝ)⁻¹ ^ (m + 2) / (freqPow (m + 1) : ℝ)) * 2 :=
    norm_tsum_le_tsum_norm
      ((summable_xTerm s.1).norm.comp_injective (add_left_injective (m + 1)))
      |>.trans ((Summable.tsum_le_tsum hbound_k
        ((summable_xTerm s.1).norm.comp_injective (add_left_injective (m + 1)))
        htsum_rhs.summable).trans_eq htsum_rhs.tsum_eq)
  have hfreq4 : (freqPow m : ℝ) ^ 4 ≤ (freqPow (m + 1) : ℝ) :=
    freqPow_pow_four_le (Nat.lt_succ_self m)
  have hfreq4_pos : (0 : ℝ) < (freqPow m : ℝ) ^ 4 := by
    have : 0 < (freqPow m : ℝ) := by exact_mod_cast freqPow_pos m
    positivity
  calc |∑' k : ℕ, xTerm (k + (m + 1)) s.1|
      ≤ ((2 : ℝ)⁻¹ ^ (m + 2) / (freqPow (m + 1) : ℝ)) * 2 := by
        simpa [Real.norm_eq_abs] using hnorm_tsum
    _ = (2 : ℝ)⁻¹ ^ (m + 1) / (freqPow (m + 1) : ℝ) := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]; ring
    _ ≤ (2 : ℝ)⁻¹ ^ (m + 1) / (freqPow m : ℝ) ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) hfreq4_pos hfreq4
    _ = (2 : ℝ)⁻¹ ^ (m + 1) * (meshStep (freqPow m)) ^ 4 := by
        simp only [meshStep_def, inv_pow, div_eq_mul_inv]

/-- **Counterexample to literal Proposition 3 (`\label{p3}`, `GR-AR-SS_F.tex:696`) at `r = 0`,
`x ∈ C^1([0, 1])`:** under all standing assumptions on `(dirichletGreenLower, dirichletGreenUpper)`
(genuine non-$C^1$ Green's kernel of arbitrary smoothness `α` on each triangle whose Fredholm
operator does not have eigenvalue `1`), `counterexampleInput` belongs to `C^1([0, 1])`, yet
`‖K (I - P_{n,0}) K (I - P_{n,0}) x‖_∞` is not `O(h^4)`. -/
theorem proposition3_r_zero_counterexample :
    (∀ α : ℕ, IsGreenKernel α dirichletGreenLower dirichletGreenUpper) ∧
      ¬ ContDiffOn ℝ 1 (greenGlue dirichletGreenLower dirichletGreenUpper)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
      ¬ Module.End.HasEigenvalue
        (greenFredholmCLM dirichletGreenLower dirichletGreenUpper
          (isGreenKernel_dirichletGreen 0) : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1 ∧
      ContDiffOn ℝ 1 (Set.IccExtend zero_le_one counterexampleInput) (Set.Icc (0 : ℝ) 1) ∧
      ¬ ((fun n ↦ ‖greenFredholmFromLpCLM dirichletGreenLower dirichletGreenUpper
            (isGreenKernel_dirichletGreen 0)
            ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
                piecewiseInterpProj n 0)
              (greenFredholmLpEndCLM dirichletGreenLower dirichletGreenUpper
                (isGreenKernel_dirichletGreen 0)
                ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
                    piecewiseInterpProj n 0)
                  (continuousToLpInftyIcc counterexampleInput))))‖) =O[atTop]
          fun n ↦ (meshStep n) ^ 4) := by
  refine ⟨isGreenKernel_dirichletGreen, not_contDiffOn_one_dirichletGreenGlue,
    not_hasEigenvalue_one_dirichletGreen, contDiffOn_one_counterexampleInput, ?_⟩
  intro hbigO
  obtain ⟨C₀, hC₀⟩ := hbigO.bound
  rw [eventually_atTop] at hC₀
  obtain ⟨N₀, hN₀⟩ := hC₀
  let C : ℝ := max C₀ 1
  let K₀ : ℝ := 22 * (greenConstC13 dirichletGreenLower dirichletGreenUpper) ^ 2 * 64
  have hK₀ : 0 ≤ K₀ := by
    have := greenConstC13_nonneg dirichletGreenLower dirichletGreenUpper
    positivity
  let m : ℕ := max (max N₀ 1) (Nat.ceil (192 * (K₀ + C + 4)) + 1)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmN : N₀ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hmB : Nat.ceil (192 * (K₀ + C + 4)) + 1 ≤ m := le_max_right _ _
  let n : ℕ := freqPow m
  have hmn : m ≤ n := by
    have h1 : m ≤ 2 ^ m := (Nat.lt_pow_self Nat.one_lt_two (n := m)).le
    have h2 : m ≤ 4 ^ (m + 1) := by
      have := two_mul_four_pow_ge m hm1
      omega
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
  have hnN : N₀ ≤ n := hmN.trans hmn
  have hn_pos : 0 < n := freqPow_pos m
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hh_pos : 0 < meshStep n := meshStep_pos hn_pos
  have hfull_bd : ‖iteratedZeroOp n counterexampleInput‖ ≤ C * (meshStep n) ^ 4 := by
    have hb := hN₀ n hnN
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (meshStep_nonneg n) 4)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (pow_nonneg hh_pos.le 4))
  let xPre : C(Set.Icc (0 : ℝ) 1, ℝ) := ∑ k ∈ Finset.range m, xTermC k
  let xTail : C(Set.Icc (0 : ℝ) 1, ℝ) := counterexampleInput - ∑ k ∈ Finset.range (m + 1), xTermC k
  have hx_split : counterexampleInput = xPre + xTermC m + xTail := by
    dsimp [xPre, xTail]
    rw [Finset.sum_range_succ]; abel
  have hpre_bd : ‖iteratedZeroOp n xPre‖ ≤
      K₀ * (freqPow (m - 1) : ℝ) * (meshStep n) ^ 4 := norm_iteratedZeroOp_prefix_le hm1 hn_pos
  have htail_bd : ‖iteratedZeroOp n xTail‖ ≤ 2 * (meshStep n) ^ 4 := by
    have h1 := (norm_iteratedZeroOp_le n xTail).trans
      (mul_le_mul_of_nonneg_left (norm_tail_le m) (by norm_num))
    have hhalf : 4 * (2 : ℝ)⁻¹ ^ (m + 1) ≤ 2 := by
      have h2m : (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 / 2 := by
        rw [inv_pow]
        have : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
          have : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
          exact_mod_cast this
        rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]
        exact this
      linarith
    calc ‖iteratedZeroOp n xTail‖
        ≤ (4 * (2 : ℝ)⁻¹ ^ (m + 1)) * (meshStep n) ^ 4 := by linarith
      _ ≤ 2 * (meshStep n) ^ 4 :=
          mul_le_mul_of_nonneg_right hhalf (pow_nonneg hh_pos.le 4)
  have hmain_lb : (1 / 192 : ℝ) * (2 : ℝ)⁻¹ ^ (m + 1) * (meshStep n) ^ 3 ≤
      ‖iteratedZeroOp n (xTermC m)‖ := by
    obtain ⟨p, hp, hnp⟩ := freqPow_even m
    have hxm_eq : xTermC m = termCoeff m • cosModeC n := by
      ext s; rfl
    have heval := greenFredholm_iterated_cosMode_eval_half hp
    rw [← hnp] at heval
    change (1 / 192 : ℝ) * (meshStep n) ^ 2 ≤ iteratedZeroOp n (cosModeC n)
      ⟨1 / 2, by norm_num, by norm_num⟩ at heval
    have hterm_pos : 0 ≤ termCoeff m := by dsimp [termCoeff]; positivity
    have hval_pt : (1 / 192 : ℝ) * termCoeff m * (meshStep n) ^ 2 ≤
        |iteratedZeroOp n (xTermC m) ⟨1 / 2, by norm_num, by norm_num⟩| := by
      rw [hxm_eq, map_smul, ContinuousMap.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hterm_pos]
      have hnonneg : 0 ≤ iteratedZeroOp n (cosModeC n) ⟨1 / 2, by norm_num, by norm_num⟩ :=
        le_trans (by positivity) heval
      rw [abs_of_nonneg hnonneg]
      nlinarith
    have h1 := ContinuousMap.norm_coe_le_norm (iteratedZeroOp n (xTermC m))
      ⟨1 / 2, by norm_num, by norm_num⟩
    rw [Real.norm_eq_abs] at h1
    have hcoeff_h : termCoeff m * (meshStep n) ^ 2 = (2 : ℝ)⁻¹ ^ (m + 1) * (meshStep n) ^ 3 := by
      dsimp [termCoeff]
      rw [meshStep_def, inv_eq_one_div, div_eq_mul_inv]
      ring
    have h_lb : (1 / 192 : ℝ) * (2 : ℝ)⁻¹ ^ (m + 1) * (meshStep n) ^ 3 =
        (1 / 192 : ℝ) * termCoeff m * (meshStep n) ^ 2 := by
      rw [mul_assoc, ← hcoeff_h]; ring
    linarith [hval_pt.trans h1, h_lb]
  have htri : ‖iteratedZeroOp n (xTermC m)‖ ≤
      ‖iteratedZeroOp n counterexampleInput‖ + ‖iteratedZeroOp n xPre‖ +
        ‖iteratedZeroOp n xTail‖ := by
    have heq : iteratedZeroOp n (xTermC m) =
        iteratedZeroOp n counterexampleInput - iteratedZeroOp n xPre - iteratedZeroOp n xTail := by
      rw [hx_split, map_add, map_add]; abel
    rw [heq]
    calc ‖iteratedZeroOp n counterexampleInput - iteratedZeroOp n xPre - iteratedZeroOp n xTail‖
        ≤ ‖iteratedZeroOp n counterexampleInput - iteratedZeroOp n xPre‖ +
            ‖iteratedZeroOp n xTail‖ := norm_sub_le _ _
      _ ≤ (‖iteratedZeroOp n counterexampleInput‖ + ‖iteratedZeroOp n xPre‖) +
            ‖iteratedZeroOp n xTail‖ := add_le_add (norm_sub_le _ _) le_rfl
  have hcomb : (1 / 192 : ℝ) * (2 : ℝ)⁻¹ ^ (m + 1) * (meshStep n) ^ 3 ≤
      (C + K₀ * (freqPow (m - 1) : ℝ) + 2) * (meshStep n) ^ 4 := by
    calc (1 / 192 : ℝ) * (2 : ℝ)⁻¹ ^ (m + 1) * (meshStep n) ^ 3
        ≤ ‖iteratedZeroOp n (xTermC m)‖ := hmain_lb
      _ ≤ _ := htri
      _ ≤ C * (meshStep n) ^ 4 + K₀ * (freqPow (m - 1) : ℝ) * (meshStep n) ^ 4 +
            2 * (meshStep n) ^ 4 := add_le_add (add_le_add hfull_bd hpre_bd) htail_bd
      _ = _ := by ring
  have hmult : (1 / 192 : ℝ) * ((n : ℝ) / (2 ^ (m + 1) : ℝ)) ≤
      C + K₀ * (freqPow (m - 1) : ℝ) + 2 := by
    have hpow4_pos : 0 < (meshStep n) ^ 4 := pow_pos hh_pos 4
    have hlhs : (1 / 192 : ℝ) * (2 : ℝ)⁻¹ ^ (m + 1) * (meshStep n) ^ 3 =
        (1 / 192 : ℝ) * ((n : ℝ) / (2 ^ (m + 1) : ℝ)) * (meshStep n) ^ 4 := by
      rw [meshStep_def, inv_pow]; field_simp [hn_rpos.ne']
    rw [hlhs] at hcomb
    exact le_of_mul_le_mul_right hcomb hpow4_pos
  have hfreq_div : (freqPow (m - 1) : ℝ) * (2 ^ (4 ^ m) : ℝ) ≤ (n : ℝ) / (2 ^ (m + 1) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact freqPow_div_two_pow_ge m hm1
  have hgap : (192 * (K₀ + C + 4) : ℝ) < (2 ^ (4 ^ m) : ℝ) := by
    have hm_lt_pow : (m : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast Nat.lt_pow_self Nat.one_lt_two
    have hpow_le : (2 ^ m : ℝ) ≤ (2 ^ (4 ^ m) : ℝ) := by
      have hm_le_4 : m ≤ 4 ^ m := by
        have := two_mul_four_pow_ge m hm1
        have hlt := Nat.lt_pow_self (show 1 < 4 by norm_num) (n := m)
        exact hlt.le
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hm_le_4
    have hceil : 192 * (K₀ + C + 4) < (m : ℝ) := by
      have h1 : 192 * (K₀ + C + 4) ≤ (Nat.ceil (192 * (K₀ + C + 4)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (192 * (K₀ + C + 4)) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hmB
      linarith
    linarith
  have hfm_ge : (1 : ℝ) ≤ (freqPow (m - 1) : ℝ) := by exact_mod_cast freqPow_pos (m - 1)
  have hlhs_big : K₀ * (freqPow (m - 1) : ℝ) + C + 4 <
      (1 / 192 : ℝ) * ((freqPow (m - 1) : ℝ) * (2 ^ (4 ^ m) : ℝ)) := by
    have h1 : K₀ + C + 4 < (1 / 192 : ℝ) * (2 ^ (4 ^ m) : ℝ) := by linarith
    have h2 : (freqPow (m - 1) : ℝ) * (K₀ + C + 4) <
        (freqPow (m - 1) : ℝ) * ((1 / 192 : ℝ) * (2 ^ (4 ^ m) : ℝ)) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    have hC4_nn : 0 ≤ C + 4 := by have : 1 ≤ C := le_max_right C₀ 1; linarith
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hfreq_div (by norm_num : (0 : ℝ) ≤ 1 / 192)]

/-- Universal refutation of the literal `r = 0`, `C^1([0, 1])` statement of Proposition 3
(`\label{p3}`, `GR-AR-SS_F.tex:696`). -/
theorem not_forall_contDiffOn_one_isBigO_iterated_zero :
    ¬ ∀ (κ₁ κ₂ : ℝ × ℝ → ℝ) (hκ : IsGreenKernel 3 κ₁ κ₂)
        (_ : ¬ Module.End.HasEigenvalue
          (greenFredholmCLM κ₁ κ₂ hκ.of_ge : Module.End ℝ (C(Set.Icc (0 : ℝ) 1, ℝ))) 1)
        (x : C(Set.Icc (0 : ℝ) 1, ℝ)),
        ContDiffOn ℝ 1 (Set.IccExtend zero_le_one x) (Set.Icc (0 : ℝ) 1) →
        (fun n ↦ ‖greenFredholmFromLpCLM κ₁ κ₂ hκ.of_ge
          ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
              piecewiseInterpProj n 0)
            (greenFredholmLpEndCLM κ₁ κ₂ hκ.of_ge
              ((ContinuousLinearMap.id ℝ (Lp ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) -
                  piecewiseInterpProj n 0)
                (continuousToLpInftyIcc x))))‖) =O[atTop]
          fun n ↦ (meshStep n) ^ 4 := by
  intro hall
  obtain ⟨hker, _, heig, hc1, hnot⟩ := proposition3_r_zero_counterexample
  exact hnot (hall dirichletGreenLower dirichletGreenUpper (hker 3) heig counterexampleInput hc1)

end Papers.arxiv_2406_12343
