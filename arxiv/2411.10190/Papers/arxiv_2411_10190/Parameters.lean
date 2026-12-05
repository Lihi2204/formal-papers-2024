module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Burkart, Alastair N. Fletcher, Daniel
   A. Nicks, "Interpolating quasiregular power mappings", arXiv:2411.10190,
   https://arxiv.org/abs/2411.10190, DOI: https://doi.org/10.1090/tran/9529. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Parameter Sequences and Growth Estimates for Quasiregular Power Mappings

Formalizes the degree, coefficient, and radius sequences, nested ring radii, and inductive
parameter constructions from Sections 4 and 5 of *Interpolating quasiregular power mappings* by
Jack Burkart, Alastair N. Fletcher, and Daniel A. Nicks (`arXiv:2411.10190`).

## Main declarations

- **Section 4 degrees, coefficients, radii, and covering bounds**:
  `hollowDeg`, `odd_hollowDeg`, `hollowCoeff`, `hollowRadius`, `hollowOuterRadius`,
  `hollowCoeff_succ`, `hollowRadius_succ`, `hollowCoeff_eq_prod`, `hollowCoeff_pos`,
  `hollowRadius_pos`, `two_lt_hollowRadius`, `hollowRadius_succ_ge`, `hollowRadius_cube_le`,
  `sixteen_mul_hollowRadius_lt`, `four_mul_hollowRadius_lt_quarter`, `tendsto_hollowRadius`,
  `hollowOuterRadius_lt`, `hollowCoeff_mul_hollowRadius_pow`,
  `hollowCoeff_mul_hollowOuterRadius_pow`, `hollow_ak_bound`, `hollow_bk_lower`,
  `hollow_bk_upper`, `hollow_vk_inner`, `hollow_vk_outer`.
- **Nested ring radii for $\Gamma_{k, n}$ and $\Gamma_k$**:
  `hollowRadialPow`, `hollowRadialInv`, `gammaInner`, `gammaOuter`, `gammaInner_pos`,
  `gammaOuter_pos`, `gammaInner_lt_gammaOuter`, `gammaInner_strictMono`, `gammaInner_mono`,
  `gammaOuter_strictAnti`, `gammaOuter_anti`, `gammaInner_mem_V`, `gammaOuter_mem_V`,
  `hollowRadialPow_gammaInner`, `hollowRadialPow_gammaOuter`, `log_gammaOuter_div_gammaInner`,
  `gammaRadius`, `tendsto_gammaInner`, `tendsto_gammaOuter`, `gammaInner_lt_gammaRadius`,
  `gammaRadius_lt_gammaOuter`, `gammaRadius_mem_V`, `hollowRadialPow_gammaRadius`,
  `tendsto_gammaRadius`.
- **Section 5 growth sequences and parameter constructions**:
  `growthR`, `growthS`, `growthC`, `growthModR`, `growthModS`, `growthR_eq_formula`,
  `growthS_eq_formula`, `growthC_mul_R_pow`, `growthC_mul_S_pow`, `growthR_lt_growthS`,
  `growthS_le_growthR_succ`, `tendsto_growthR_of_tendsto_prod`,
  `log_log_growthModR_div_log_growthR`, `exists_fast_growth_params`, `exists_slow_growth_params`.

## Source correspondence

Formalizes the sequence foundations in `BFN_interp.tex`:
- Section 4 (`\eqref{eq:d_n}`, `\eqref{eq:parameters}`, lines 423–433):
  `hollowDeg`, `hollowCoeff`, `hollowRadius`, `hollowOuterRadius`, `hollowCoeff_succ`,
  `hollowRadius_succ`, `hollowCoeff_eq_prod`.
- Lemma (`\label{lem:formula2}`, lines 465–486): `hollowRadius_succ_ge`,
  `hollowRadius_cube_le`, `tendsto_hollowRadius`.
- Covering bounds for Lemmas (`\label{lem:akcovering}`,
  lines 499–571): `hollowOuterRadius_lt`, `hollow_ak_bound`, `hollow_bk_lower`,
  `hollow_bk_upper`, `hollow_vk_inner`, `hollow_vk_outer`.
- Lemma (`\label{lem:gammak}`, lines 573–626): `gammaInner`, `gammaOuter`,
  `log_gammaOuter_div_gammaInner`, `gammaRadius`, `tendsto_gammaInner`, `tendsto_gammaOuter`,
  `hollowRadialPow_gammaRadius`, `tendsto_gammaRadius`.
- Section 5 setup & Lemma (`\label{lem:formulas}`, lines 764–795):
  `growthR`, `growthS`, `growthC`, `growthModR`, `growthModS`, `growthR_eq_formula`,
  `growthS_eq_formula`, `growthC_mul_R_pow`, `growthC_mul_S_pow`,
  `tendsto_growthR_of_tendsto_prod`.
- Theorem (`\eqref{eq:biggrowth}`, `\eqref{eq:slowgrowth}`, lines 798–833):
  `log_log_growthModR_div_log_growthR`, `exists_fast_growth_params`, `exists_slow_growth_params`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_10190

open Filter Topology

/-! ### Elementary auxiliary inequalities -/

private lemma exp_one_third_lt_three_halves : Real.exp (1 / 3 : ℝ) < 3 / 2 := by
  have h1 : Real.exp 1 < (3 / 2 : ℝ) ^ 3 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp (1 / 3 : ℝ) ^ 3 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) (hpow.symm ▸ h1)

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have h1 : Real.exp 1 < (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (hpow.symm ▸ h1)

private lemma four_lt_exp_three : (4 : ℝ) < Real.exp 3 := by
  linarith [Real.add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0)]

private lemma sum_two_mul_three_pow_Icc (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, 2 * 3 ^ (j - 1)) + 1 = 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]; simp only [Nat.add_sub_cancel]
    have hpow : 3 ^ (m + 1) = 3 ^ m + 2 * 3 ^ m := by ring
    omega

private lemma sum_inv_three_pow_lt_half (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, ((3 : ℝ) ^ j)⁻¹ < 1 / 2 := by
  have heq : ∑ j ∈ Finset.Icc 1 n, ((3 : ℝ) ^ j)⁻¹ = (1 - (3 : ℝ)⁻¹ ^ n) / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, pow_succ, mul_inv, ← inv_pow]; ring
  rw [heq]; linarith [show (0 : ℝ) < (3 : ℝ)⁻¹ ^ n by positivity]

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  calc Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [Real.sq_sqrt hx.le]
    _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * Real.sqrt x := by linarith

private lemma zpow_sum_eq_prod {α : Type*} (s : Finset α) {a : ℝ} (ha : a ≠ 0) (f : α → ℤ) :
    a ^ (∑ x ∈ s, f x) = ∏ x ∈ s, a ^ f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add₀ ha, ih]

/-! ### Section 4: Degrees, coefficients, radii, and covering bounds -/

/-- The degree sequence $d_n = 3^n$ used in the quasiregular power-map interpolations. -/
def hollowDeg (n : ℕ) : ℕ := 3 ^ n

/-- Unfolding identity for `hollowDeg`. -/
theorem hollowDeg_def (n : ℕ) : hollowDeg n = 3 ^ n := rfl

@[simp] theorem hollowDeg_zero : hollowDeg 0 = 1 := rfl
@[simp] theorem hollowDeg_one : hollowDeg 1 = 3 := rfl

/-- Step recurrence $d_{n+1} = 3 d_n$ for the degree sequence. -/
theorem hollowDeg_succ (n : ℕ) : hollowDeg (n + 1) = 3 * hollowDeg n := by
  simp [hollowDeg, pow_succ, mul_comm]

/-- Positivity of the degree sequence $d_n = 3^n$. -/
theorem hollowDeg_pos (n : ℕ) : 0 < hollowDeg n := by unfold hollowDeg; positivity

private lemma three_le_hollowDeg {n : ℕ} (hn : 1 ≤ n) : 3 ≤ hollowDeg n := by
  simpa [hollowDeg] using Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) hn

private lemma nine_le_hollowDeg_succ {k : ℕ} (hk : 1 ≤ k) : 9 ≤ hollowDeg (k + 1) := by
  simpa [hollowDeg] using Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) (by omega : 2 ≤ k + 1)

/-- Every degree $d_n = 3^n$ is odd. -/
theorem odd_hollowDeg (n : ℕ) : Odd (hollowDeg n) := by
  unfold hollowDeg; exact (by decide : Odd (3 : ℕ)).pow

mutual
  /-- Scaling coefficient sequence $c_n$ for the nested-ring quasiregular map with initial
  radius $R_1$, initialized with $c_0 = c_1 = 1$ and $c_{n+1} = c_n R_n^{-2 d_n}$ for $n \ge 1$. -/
  noncomputable def hollowCoeff (R₁ : ℝ) : ℕ → ℝ
    | 0 => 1
    | 1 => 1
    | n + 2 => hollowCoeff R₁ (n + 1) * hollowRadius R₁ (n + 1) ^ (-(2 * (hollowDeg (n + 1) : ℤ)))

  /-- Radius sequence $R_n$ for the nested-ring quasiregular map with initial radius $R_1$,
  initialized with $R_0 = 1$, $R_1 = R_1$, and $R_{n+1} = c_{n+1} (2 R_n)^{d_{n+1}}$ for
  $n \ge 1$. -/
  noncomputable def hollowRadius (R₁ : ℝ) : ℕ → ℝ
    | 0 => 1
    | 1 => R₁
    | n + 2 => hollowCoeff R₁ (n + 1) * hollowRadius R₁ (n + 1) ^ (-(2 * (hollowDeg (n + 1) : ℤ))) *
        (2 * hollowRadius R₁ (n + 1)) ^ hollowDeg (n + 2)
end

@[simp] theorem hollowCoeff_zero (R₁ : ℝ) : hollowCoeff R₁ 0 = 1 := rfl
@[simp] theorem hollowCoeff_one (R₁ : ℝ) : hollowCoeff R₁ 1 = 1 := rfl
@[simp] theorem hollowRadius_zero (R₁ : ℝ) : hollowRadius R₁ 0 = 1 := rfl
@[simp] theorem hollowRadius_one (R₁ : ℝ) : hollowRadius R₁ 1 = R₁ := rfl

/-- Exact coefficient recurrence $c_{n+1} = c_n R_n^{-2 d_n}$ for all $n \ge 1$. -/
theorem hollowCoeff_succ (R₁ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    hollowCoeff R₁ (n + 1) = hollowCoeff R₁ n * hollowRadius R₁ n ^ (-(2 * (hollowDeg n : ℤ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Exact radius recurrence $R_{n+1} = c_{n+1} (2 R_n)^{d_{n+1}}$ for all $n \ge 1$. -/
theorem hollowRadius_succ (R₁ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    hollowRadius R₁ (n + 1) =
      hollowCoeff R₁ (n + 1) * (2 * hollowRadius R₁ n) ^ hollowDeg (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Product formula $c_{n+1} = \prod_{j=1}^n R_j^{-2 d_j}$ for all $n \in \mathbb{N}$. -/
theorem hollowCoeff_eq_prod (R₁ : ℝ) (n : ℕ) :
    hollowCoeff R₁ (n + 1) =
      ∏ j ∈ Finset.Icc 1 n, hollowRadius R₁ j ^ (-(2 * (hollowDeg j : ℤ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.le_add_left 1 n), ← ih,
      hollowCoeff_succ R₁ (Nat.le_add_left 1 n)]

/-- Outer interpolation radius $S_n = e^{1 / d_n} R_n$. -/
noncomputable def hollowOuterRadius (R₁ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (1 / (hollowDeg n : ℝ)) * hollowRadius R₁ n

/-- Unfolding identity for `hollowOuterRadius`. -/
theorem hollowOuterRadius_def (R₁ : ℝ) (n : ℕ) :
    hollowOuterRadius R₁ n = Real.exp (1 / (hollowDeg n : ℝ)) * hollowRadius R₁ n := rfl

private lemma hollowCoeff_and_radius_pos {R₁ : ℝ} (hR₁ : 2 < R₁) (n : ℕ) :
    0 < hollowCoeff R₁ n ∧ 0 < hollowRadius R₁ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | m
    · exact ⟨by simp, by simpa using lt_trans (by norm_num : (0 : ℝ) < 2) hR₁⟩
    · have hm : 1 ≤ m + 1 := Nat.le_add_left 1 m
      have hc' : 0 < hollowCoeff R₁ (m + 2) := by
        rw [hollowCoeff_succ R₁ hm]; exact mul_pos ih.1 (zpow_pos ih.2 _)
      have hR' : 0 < hollowRadius R₁ (m + 2) := by
        rw [hollowRadius_succ R₁ hm]; exact mul_pos hc' (pow_pos (mul_pos (by norm_num) ih.2) _)
      exact ⟨hc', hR'⟩

/-- Every scaling coefficient $c_n$ is strictly positive when $R_1 > 2$. -/
theorem hollowCoeff_pos {R₁ : ℝ} (hR₁ : 2 < R₁) (n : ℕ) : 0 < hollowCoeff R₁ n :=
  (hollowCoeff_and_radius_pos hR₁ n).1

/-- Every radius $R_n$ is strictly positive when $R_1 > 2$. -/
theorem hollowRadius_pos {R₁ : ℝ} (hR₁ : 2 < R₁) (n : ℕ) : 0 < hollowRadius R₁ n :=
  (hollowCoeff_and_radius_pos hR₁ n).2

private lemma hollowRadius_split {R₁ : ℝ} (hR₁ : 2 < R₁) {n : ℕ} (hn : 1 ≤ n) :
    hollowRadius R₁ (n + 1) = 2 ^ hollowDeg (n + 1) * hollowRadius R₁ n ^ (hollowDeg n : ℤ) *
        ∏ j ∈ Finset.Icc 1 (n - 1), hollowRadius R₁ j ^ (-(2 * (hollowDeg j : ℤ))) := by
  have hRn_pos := hollowRadius_pos hR₁ n
  rw [hollowRadius_succ R₁ hn, hollowCoeff_eq_prod R₁ n, mul_pow]
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
  have hcancel : hollowRadius R₁ n ^ (-(2 * (hollowDeg n : ℤ))) *
      hollowRadius R₁ n ^ hollowDeg (n + 1) = hollowRadius R₁ n ^ (hollowDeg n : ℤ) := by
    rw [← zpow_natCast (hollowRadius R₁ n) (hollowDeg (n + 1)), ← zpow_add₀ hRn_pos.ne']
    congr 1; rw [hollowDeg_succ]; push_cast; ring
  calc hollowRadius R₁ n ^ (-(2 * (hollowDeg n : ℤ))) *
        (∏ j ∈ Finset.Icc 1 (n - 1), hollowRadius R₁ j ^ (-(2 * (hollowDeg j : ℤ)))) *
        (2 ^ hollowDeg (n + 1) * hollowRadius R₁ n ^ hollowDeg (n + 1)) =
        2 ^ hollowDeg (n + 1) * (hollowRadius R₁ n ^ (-(2 * (hollowDeg n : ℤ))) *
          hollowRadius R₁ n ^ hollowDeg (n + 1)) *
          ∏ j ∈ Finset.Icc 1 (n - 1), hollowRadius R₁ j ^ (-(2 * (hollowDeg j : ℤ))) := by ring
    _ = _ := by rw [hcancel]

private lemma hollowRadius_growth_induction {R₁ : ℝ} (hR₁ : 2 < R₁) :
    ∀ n ≥ 1, 2 < hollowRadius R₁ n ∧
      2 ^ hollowDeg (n + 1) * hollowRadius R₁ n ^ hollowDeg (n - 1) ≤ hollowRadius R₁ (n + 1) ∧
      hollowRadius R₁ n ^ 3 ≤ hollowRadius R₁ (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have hR2 : hollowRadius R₁ 2 = 2 ^ hollowDeg 2 * R₁ ^ hollowDeg 1 := by
        rw [hollowRadius_split hR₁ le_rfl]; simp [hollowRadius_one]
      have hge : 2 ^ hollowDeg 2 * hollowRadius R₁ 1 ^ hollowDeg 0 ≤ hollowRadius R₁ 2 := by
        rw [hollowRadius_one, hR2]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith) (by decide : hollowDeg 0 ≤ hollowDeg 1)) (by positivity)
      have hcube : hollowRadius R₁ 1 ^ 3 ≤ hollowRadius R₁ 2 := by
        rw [hollowRadius_one, hR2, hollowDeg_one]
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ hollowDeg 2 := one_le_pow₀ (by norm_num)
        nlinarith [pow_pos (by linarith : (0 : ℝ) < R₁) 3]
      exact ⟨by simpa using hR₁, hge, hcube⟩
    · have hm_ge : 1 ≤ n - 1 := by omega
      have hsub_add : n - 1 + 1 = n := by omega
      have hprev := ih (n - 1) (by omega) hm_ge
      have h2lt : 2 < hollowRadius R₁ n := by
        have hcube_prev : hollowRadius R₁ (n - 1) ^ 3 ≤ hollowRadius R₁ n := by
          simpa [hsub_add] using hprev.2.2
        have : (2 : ℝ) ^ 3 < hollowRadius R₁ (n - 1) ^ 3 :=
          pow_lt_pow_left₀ hprev.1 (by positivity) (by decide)
        linarith
      have hRn_pos : 0 < hollowRadius R₁ n := by linarith
      have hR_mono : ∀ a b, 1 ≤ a → a ≤ b → b ≤ n → hollowRadius R₁ a ≤ hollowRadius R₁ b := by
        intro a b ha hab hbn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
        induction k with
        | zero => simp
        | succ k ihk =>
          have hstep := ih (a + k) (by omega) (by omega)
          have h1le : 1 ≤ hollowRadius R₁ (a + k) := by linarith [hstep.1]
          have hle1 : hollowRadius R₁ (a + k) ≤ hollowRadius R₁ (a + k) ^ 3 := by
            nlinarith [sq_nonneg (hollowRadius R₁ (a + k))]
          exact le_trans (ihk (by omega)) (le_trans hle1 hstep.2.2)
      have hterm_ge : ∀ j ∈ Finset.Icc 1 (n - 1),
          hollowRadius R₁ n ^ (-(2 * (hollowDeg (j - 1) : ℤ))) ≤
            hollowRadius R₁ j ^ (-(2 * (hollowDeg j : ℤ))) := by
        intro j hj; have hj_mem := Finset.mem_Icc.mp hj
        have hcube_j : hollowRadius R₁ j ^ 3 ≤ hollowRadius R₁ n :=
          le_trans (ih j (Nat.lt_of_le_of_lt hj_mem.2 (Nat.sub_lt (by omega) zero_lt_one))
            hj_mem.1).2.2 (hR_mono (j + 1) n (by omega) (by omega) le_rfl)
        have hdj : hollowDeg j = 3 * hollowDeg (j - 1) := by
          have hj1 : j = j - 1 + 1 := by omega
          conv_lhs => rw [hj1, hollowDeg_succ]
        have hrew : hollowRadius R₁ j ^ (-(2 * (hollowDeg j : ℤ))) =
            (hollowRadius R₁ j ^ 3) ^ (-(2 * (hollowDeg (j - 1) : ℤ))) := by
          rw [← zpow_natCast (hollowRadius R₁ j) 3, ← zpow_mul]; congr 1; rw [hdj]; push_cast; ring
        have hRj_pos := hollowRadius_pos hR₁ j
        rw [hrew, zpow_neg, zpow_neg]; norm_cast
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hcube_j _)
      have hprod_ge := Finset.prod_le_prod₀ (fun j _ ↦ (zpow_pos hRn_pos _).le) hterm_ge
      have hprod_zpow : ∏ j ∈ Finset.Icc 1 (n - 1),
          hollowRadius R₁ n ^ (-(2 * (hollowDeg (j - 1) : ℤ))) = hollowRadius R₁ n ^
            (-(∑ j ∈ Finset.Icc 1 (n - 1), (2 * (hollowDeg (j - 1) : ℤ)))) := by
        rw [← Finset.sum_neg_distrib, zpow_sum_eq_prod _ hRn_pos.ne']
      have hsum_int : (∑ j ∈ Finset.Icc 1 (n - 1), (2 * (hollowDeg (j - 1) : ℤ))) =
          (hollowDeg (n - 1) : ℤ) - 1 := by
        have hnat : (∑ j ∈ Finset.Icc 1 (n - 1), 2 * hollowDeg (j - 1)) + 1 =
            hollowDeg (n - 1) := by simpa [hollowDeg] using sum_two_mul_three_pow_Icc (n - 1)
        have hcast : ((∑ j ∈ Finset.Icc 1 (n - 1), 2 * hollowDeg (j - 1)) + 1 : ℤ) =
            (hollowDeg (n - 1) : ℤ) := by exact_mod_cast hnat
        push_cast at hcast; linarith
      have hge : 2 ^ hollowDeg (n + 1) * hollowRadius R₁ n ^ hollowDeg (n - 1) ≤
          hollowRadius R₁ (n + 1) := by
        rw [hollowRadius_split hR₁ hn]
        have hdn : hollowDeg n = 3 * hollowDeg (n - 1) := by
          conv_lhs => rw [← hsub_add, hollowDeg_succ]
        have hpow_le : hollowRadius R₁ n ^ hollowDeg (n - 1) ≤
            hollowRadius R₁ n ^ (hollowDeg n : ℤ) * hollowRadius R₁ n ^
              (-(∑ j ∈ Finset.Icc 1 (n - 1), (2 * (hollowDeg (j - 1) : ℤ)))) := by
          rw [hsum_int, ← zpow_add₀ hRn_pos.ne', ← zpow_natCast]
          exact zpow_le_zpow_right₀ (by linarith) (by rw [hdn]; push_cast; linarith)
        calc 2 ^ hollowDeg (n + 1) * hollowRadius R₁ n ^ hollowDeg (n - 1) ≤
              2 ^ hollowDeg (n + 1) * (hollowRadius R₁ n ^ (hollowDeg n : ℤ) *
                hollowRadius R₁ n ^
                  (-(∑ j ∈ Finset.Icc 1 (n - 1), (2 * (hollowDeg (j - 1) : ℤ))))) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = 2 ^ hollowDeg (n + 1) * hollowRadius R₁ n ^ (hollowDeg n : ℤ) *
                ∏ j ∈ Finset.Icc 1 (n - 1),
                  hollowRadius R₁ n ^ (-(2 * (hollowDeg (j - 1) : ℤ))) := by
            rw [hprod_zpow, mul_assoc]
          _ ≤ _ := mul_le_mul_of_nonneg_left hprod_ge (by positivity)
      have hcube : hollowRadius R₁ n ^ 3 ≤ hollowRadius R₁ (n + 1) := by
        have hpow3 : hollowRadius R₁ n ^ 3 ≤ hollowRadius R₁ n ^ hollowDeg (n - 1) :=
          pow_le_pow_right₀ (by linarith) (three_le_hollowDeg hm_ge)
        have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ hollowDeg (n + 1) := one_le_pow₀ (by norm_num)
        nlinarith [pow_pos hRn_pos (hollowDeg (n - 1))]
      exact ⟨h2lt, hge, hcube⟩

/-- For $R_1 > 2$ and every $n \ge 1$, the radius satisfies $R_n > 2$. -/
theorem two_lt_hollowRadius {R₁ : ℝ} (hR₁ : 2 < R₁) {n : ℕ} (hn : 1 ≤ n) :
    2 < hollowRadius R₁ n := (hollowRadius_growth_induction hR₁ n hn).1

/-- Inductive lower bound $R_{n+1} \ge 2^{d_{n+1}} R_n^{d_{n-1}}$ for all $n \ge 1$ when
$R_1 > 2$. -/
theorem hollowRadius_succ_ge {R₁ : ℝ} (hR₁ : 2 < R₁) {n : ℕ} (hn : 1 ≤ n) :
    2 ^ hollowDeg (n + 1) * hollowRadius R₁ n ^ hollowDeg (n - 1) ≤ hollowRadius R₁ (n + 1) :=
  (hollowRadius_growth_induction hR₁ n hn).2.1

/-- Super-cubic growth $R_n^3 \le R_{n+1}$ for all $n \ge 1$ when $R_1 > 2$. -/
theorem hollowRadius_cube_le {R₁ : ℝ} (hR₁ : 2 < R₁) {n : ℕ} (hn : 1 ≤ n) :
    hollowRadius R₁ n ^ 3 ≤ hollowRadius R₁ (n + 1) :=
  (hollowRadius_growth_induction hR₁ n hn).2.2

/-- Strict geometric separation $16 R_n < R_{n+1}$ for all $n \ge 1$ when $R_1 > 2$. -/
theorem sixteen_mul_hollowRadius_lt {R₁ : ℝ} (hR₁ : 2 < R₁) {n : ℕ} (hn : 1 ≤ n) :
    16 * hollowRadius R₁ n < hollowRadius R₁ (n + 1) := by
  have hge := hollowRadius_succ_ge hR₁ hn; have hR := two_lt_hollowRadius hR₁ hn
  have h2pow : (512 : ℝ) ≤ (2 : ℝ) ^ hollowDeg (n + 1) :=
    le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (nine_le_hollowDeg_succ hn))
  have hRpow : hollowRadius R₁ n ≤ hollowRadius R₁ n ^ hollowDeg (n - 1) := by
    simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ hollowRadius R₁ n)
      (hollowDeg_pos (n - 1))
  nlinarith

/-- Strict ring separation $4 R_n < \frac{1}{4} R_{n+1}$ for all $n \ge 1$ when $R_1 > 2$. -/
theorem four_mul_hollowRadius_lt_quarter {R₁ : ℝ} (hR₁ : 2 < R₁) {n : ℕ} (hn : 1 ≤ n) :
    4 * hollowRadius R₁ n < (1 / 4) * hollowRadius R₁ (n + 1) := by
  linarith [sixteen_mul_hollowRadius_lt hR₁ hn]

/-- The radius sequence $R_n$ diverges to $+\infty$ as $n \to \infty$ when $R_1 > 2$. -/
theorem tendsto_hollowRadius {R₁ : ℝ} (hR₁ : 2 < R₁) : Tendsto (hollowRadius R₁) atTop atTop := by
  have hbound : ∀ n ≥ 1, (2 : ℝ) ^ n ≤ hollowRadius R₁ n := by
    intro n hn; induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn0
      · simpa [hollowRadius_one] using hR₁.le
      · have hprev := ih hn0; have hstep := sixteen_mul_hollowRadius_lt hR₁ hn0
        have hpos := hollowRadius_pos hR₁ n; rw [pow_succ']; linarith
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, hbound⟩)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

/-- For $R_1 > 2$ and every $n \ge 1$, the outer interpolation radius satisfies
$R_n < S_n < \frac{3}{2} R_n$. -/
theorem hollowOuterRadius_lt {R₁ : ℝ} (hR₁ : 2 < R₁) {n : ℕ} (hn : 1 ≤ n) :
    hollowRadius R₁ n < hollowOuterRadius R₁ n ∧
      hollowOuterRadius R₁ n < (3 / 2) * hollowRadius R₁ n := by
  have hR := hollowRadius_pos hR₁ n
  have hd_ge : (3 : ℝ) ≤ (hollowDeg n : ℝ) := by exact_mod_cast three_le_hollowDeg hn
  have hpos_inv : 0 < 1 / (hollowDeg n : ℝ) := by positivity
  have hinv_le : 1 / (hollowDeg n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hd_ge
  rw [hollowOuterRadius_def]
  exact ⟨by nlinarith [Real.one_lt_exp_iff.mpr hpos_inv],
    by nlinarith [lt_of_le_of_lt (Real.exp_le_exp.mpr hinv_le) exp_one_third_lt_three_halves]⟩

/-- Continuity matching identity $c_k R_k^{d_k} = c_{k+1} R_k^{d_{k+1}}$ for all $k \ge 1$
when $R_1 > 2$. -/
theorem hollowCoeff_mul_hollowRadius_pow {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    hollowCoeff R₁ k * hollowRadius R₁ k ^ hollowDeg k =
      hollowCoeff R₁ (k + 1) * hollowRadius R₁ k ^ hollowDeg (k + 1) := by
  have hR_pos := hollowRadius_pos hR₁ k
  rw [hollowCoeff_succ R₁ hk, mul_assoc]; congr 1
  rw [← zpow_natCast (hollowRadius R₁ k) (hollowDeg k),
    ← zpow_natCast (hollowRadius R₁ k) (hollowDeg (k + 1)), ← zpow_add₀ hR_pos.ne']
  congr 1; rw [hollowDeg_succ]; push_cast; ring

/-- Outer-boundary matching identity $c_{k+1} S_k^{d_{k+1}} = c_k R_k^{d_k} e^3$ for all
$k \ge 1$ when $R_1 > 2$. -/
theorem hollowCoeff_mul_hollowOuterRadius_pow {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    hollowCoeff R₁ (k + 1) * hollowOuterRadius R₁ k ^ hollowDeg (k + 1) =
      hollowCoeff R₁ k * hollowRadius R₁ k ^ hollowDeg k * Real.exp 3 := by
  have hd_ne : (hollowDeg k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hollowDeg_pos k).ne'
  rw [hollowOuterRadius_def, mul_pow, ← Real.exp_nat_mul, hollowDeg_succ]
  have hexp3 : ((3 * hollowDeg k : ℕ) : ℝ) * (1 / (hollowDeg k : ℝ)) = 3 := by
    push_cast; field_simp [hd_ne]
  rw [hexp3, ← hollowDeg_succ, hollowCoeff_mul_hollowRadius_pow hR₁ hk]; ring

/-- Covering estimate $4 R_k < c_k R_k^{d_k} e^3$ for all $k \ge 1$ when $R_1 > 2$. -/
theorem hollow_ak_bound {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    4 * hollowRadius R₁ k < hollowCoeff R₁ k * hollowRadius R₁ k ^ hollowDeg k * Real.exp 3 := by
  have hR_gt := two_lt_hollowRadius hR₁ hk; have hge := hollowRadius_succ_ge hR₁ hk
  have hR_succ : hollowRadius R₁ (k + 1) =
      hollowCoeff R₁ (k + 1) * hollowRadius R₁ k ^ hollowDeg (k + 1) * 2 ^ hollowDeg (k + 1) := by
    rw [hollowRadius_succ R₁ hk, mul_pow]; ring
  have hmid : hollowRadius R₁ k ^ hollowDeg (k - 1) ≤
      hollowCoeff R₁ (k + 1) * hollowRadius R₁ k ^ hollowDeg (k + 1) :=
    le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < (2 : ℝ) ^ hollowDeg (k + 1))
  have hR_le : hollowRadius R₁ k ≤ hollowRadius R₁ k ^ hollowDeg (k - 1) := by
    simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ hollowRadius R₁ k)
      (hollowDeg_pos (k - 1))
  rw [hollowCoeff_mul_hollowRadius_pow hR₁ hk]; nlinarith [four_lt_exp_three, Real.exp_pos 3]

private lemma hollowCoeff_mul_scaled_radius_pow (R₁ a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    hollowCoeff R₁ (k + 1) * (a * hollowRadius R₁ k) ^ hollowDeg (k + 1) =
      (a / 2) ^ hollowDeg (k + 1) * hollowRadius R₁ (k + 1) := by
  rw [hollowRadius_succ R₁ hk,
    show a * hollowRadius R₁ k = (a / 2) * (2 * hollowRadius R₁ k) by ring, mul_pow]; ring

/-- Lower boundary estimate $4 R_{k+1} < c_{k+1} (4 R_k)^{d_{k+1}}$ for all $k \ge 1$ when
$R_1 > 2$. -/
theorem hollow_bk_lower {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    4 * hollowRadius R₁ (k + 1) <
      hollowCoeff R₁ (k + 1) * (4 * hollowRadius R₁ k) ^ hollowDeg (k + 1) := by
  have hR_pos := hollowRadius_pos hR₁ (k + 1); rw [hollowCoeff_mul_scaled_radius_pow R₁ 4 hk]
  have h4lt : (4 : ℝ) < (4 / 2 : ℝ) ^ hollowDeg (k + 1) :=
    lt_of_lt_of_le (by norm_num : (4 : ℝ) < (4 / 2 : ℝ) ^ 9)
      (pow_le_pow_right₀ (by norm_num) (nine_le_hollowDeg_succ hk))
  nlinarith

/-- Upper boundary estimate $c_{k+1} (\frac{1}{4} R_{k+1})^{d_{k+1}} < \frac{1}{4} R_{k+2}$
for all $k \ge 1$ when $R_1 > 2$. -/
theorem hollow_bk_upper {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    hollowCoeff R₁ (k + 1) * ((1 / 4) * hollowRadius R₁ (k + 1)) ^ hollowDeg (k + 1) <
      (1 / 4) * hollowRadius R₁ (k + 2) := by
  have hk1 : 1 ≤ k + 1 := by omega
  have hR_pos := hollowRadius_pos hR₁ (k + 2)
  have hR2 : hollowRadius R₁ (k + 2) = hollowCoeff R₁ (k + 2) *
      hollowRadius R₁ (k + 1) ^ hollowDeg (k + 2) * 2 ^ hollowDeg (k + 2) := by
    rw [hollowRadius_succ R₁ hk1, mul_pow]; ring
  have hlhs : hollowCoeff R₁ (k + 1) * ((1 / 4) * hollowRadius R₁ (k + 1)) ^ hollowDeg (k + 1) =
      (1 / 4 : ℝ) ^ hollowDeg (k + 1) * (1 / 2 : ℝ) ^ hollowDeg (k + 2) *
        hollowRadius R₁ (k + 2) := by
    rw [mul_pow, ← mul_assoc, mul_comm (hollowCoeff R₁ (k + 1)), mul_assoc,
      hollowCoeff_mul_hollowRadius_pow hR₁ hk1, hR2]
    have hinv : (1 / 2 : ℝ) ^ hollowDeg (k + 2) * (2 : ℝ) ^ hollowDeg (k + 2) = 1 := by
      rw [← mul_pow]; norm_num
    calc (1 / 4 : ℝ) ^ hollowDeg (k + 1) *
          (hollowCoeff R₁ (k + 2) * hollowRadius R₁ (k + 1) ^ hollowDeg (k + 2)) =
          (1 / 4 : ℝ) ^ hollowDeg (k + 1) *
            (hollowCoeff R₁ (k + 2) * hollowRadius R₁ (k + 1) ^ hollowDeg (k + 2)) *
            ((1 / 2 : ℝ) ^ hollowDeg (k + 2) * (2 : ℝ) ^ hollowDeg (k + 2)) := by rw [hinv, mul_one]
      _ = _ := by ring
  rw [hlhs]
  have hq : (1 / 4 : ℝ) ^ hollowDeg (k + 1) ≤ 1 / 4 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      (hollowDeg_pos (k + 1))
  have hh : (1 / 2 : ℝ) ^ hollowDeg (k + 2) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (hollowDeg_pos (k + 2)).ne'
  have hprod_lt : (1 / 4 : ℝ) ^ hollowDeg (k + 1) * (1 / 2 : ℝ) ^ hollowDeg (k + 2) < 1 / 4 := by
    nlinarith [show (0 : ℝ) < (1 / 4 : ℝ) ^ hollowDeg (k + 1) by positivity]
  nlinarith

/-- Image bounds for the inner boundary of $V_k$:
$4 R_k < c_{k+1} (\frac{3}{2} R_k)^{d_{k+1}} < \frac{1}{4} R_{k+1}$ for all $k \ge 1$ when
$R_1 > 2$. -/
theorem hollow_vk_inner {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    4 * hollowRadius R₁ k <
        hollowCoeff R₁ (k + 1) * ((3 / 2) * hollowRadius R₁ k) ^ hollowDeg (k + 1) ∧
      hollowCoeff R₁ (k + 1) * ((3 / 2) * hollowRadius R₁ k) ^ hollowDeg (k + 1) <
        (1 / 4) * hollowRadius R₁ (k + 1) := by
  have hR_pos := hollowRadius_pos hR₁ (k + 1); have hRk_gt := two_lt_hollowRadius hR₁ hk
  rw [hollowCoeff_mul_scaled_radius_pow R₁ (3 / 2) hk, show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num]
  have hd_ge := nine_le_hollowDeg_succ hk
  constructor
  · have hmul : (3 / 2 : ℝ) ^ hollowDeg (k + 1) * hollowRadius R₁ k ^ hollowDeg (k - 1) ≤
        (3 / 4 : ℝ) ^ hollowDeg (k + 1) * hollowRadius R₁ (k + 1) := by
      have h32 : (3 / 2 : ℝ) ^ hollowDeg (k + 1) =
          (3 / 4 : ℝ) ^ hollowDeg (k + 1) * (2 : ℝ) ^ hollowDeg (k + 1) := by
        rw [← mul_pow]; norm_num
      rw [h32, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hollowRadius_succ_ge hR₁ hk) (by positivity)
    have h4lt : (4 : ℝ) < (3 / 2 : ℝ) ^ hollowDeg (k + 1) :=
      lt_of_lt_of_le (by norm_num : (4 : ℝ) < (3 / 2 : ℝ) ^ 9)
        (pow_le_pow_right₀ (by norm_num) hd_ge)
    have hRk_le : hollowRadius R₁ k ≤ hollowRadius R₁ k ^ hollowDeg (k - 1) := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ hollowRadius R₁ k)
        (hollowDeg_pos (k - 1))
    nlinarith
  · have hlt : (3 / 4 : ℝ) ^ hollowDeg (k + 1) < 1 / 4 :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd_ge) (by norm_num)
    nlinarith

/-- Image bounds for the outer boundary of $V_k$:
$4 R_{k+1} < c_{k+1} (\frac{5}{2} R_k)^{d_{k+1}} < \frac{1}{4} R_{k+2}$ for all $k \ge 1$ when
$R_1 > 2$. -/
theorem hollow_vk_outer {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    4 * hollowRadius R₁ (k + 1) <
        hollowCoeff R₁ (k + 1) * ((5 / 2) * hollowRadius R₁ k) ^ hollowDeg (k + 1) ∧
      hollowCoeff R₁ (k + 1) * ((5 / 2) * hollowRadius R₁ k) ^ hollowDeg (k + 1) <
        (1 / 4) * hollowRadius R₁ (k + 2) := by
  have hR_pos := hollowRadius_pos hR₁ (k + 1); have hRk_pos := hollowRadius_pos hR₁ k
  have hc_pos := hollowCoeff_pos hR₁ (k + 1)
  constructor
  · rw [hollowCoeff_mul_scaled_radius_pow R₁ (5 / 2) hk, show (5 / 2 : ℝ) / 2 = 5 / 4 by norm_num]
    have h4lt : (4 : ℝ) < (5 / 4 : ℝ) ^ hollowDeg (k + 1) :=
      lt_of_lt_of_le (by norm_num : (4 : ℝ) < (5 / 4 : ℝ) ^ 9)
        (pow_le_pow_right₀ (by norm_num) (nine_le_hollowDeg_succ hk))
    nlinarith
  · have hlt : (5 / 2 : ℝ) * hollowRadius R₁ k < (1 / 4) * hollowRadius R₁ (k + 1) := by
      linarith [four_mul_hollowRadius_lt_quarter hR₁ hk]
    exact lt_trans (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hlt (by positivity) (hollowDeg_pos (k + 1)).ne') hc_pos)
      (hollow_bk_upper hR₁ hk)

/-! ### Nested ring radii for $\Gamma_{k, n}$ and $\Gamma_k$ -/

/-- Radial power map $r \mapsto c_{k+1} r^{d_{k+1}}$ describing the action of the map on $V_k$. -/
noncomputable def hollowRadialPow (R₁ : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  hollowCoeff R₁ (k + 1) * r ^ hollowDeg (k + 1)

/-- Unfolding identity for `hollowRadialPow`. -/
theorem hollowRadialPow_def (R₁ : ℝ) (k : ℕ) (r : ℝ) :
    hollowRadialPow R₁ k r = hollowCoeff R₁ (k + 1) * r ^ hollowDeg (k + 1) := rfl

/-- Inverse radial map $s \mapsto (s / c_{k+1})^{1 / d_{k+1}}$ on $[0, \infty)$. -/
noncomputable def hollowRadialInv (R₁ : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  (s / hollowCoeff R₁ (k + 1)) ^ ((hollowDeg (k + 1) : ℝ)⁻¹)

/-- Unfolding identity for `hollowRadialInv`. -/
theorem hollowRadialInv_def (R₁ : ℝ) (k : ℕ) (s : ℝ) :
    hollowRadialInv R₁ k s = (s / hollowCoeff R₁ (k + 1)) ^ ((hollowDeg (k + 1) : ℝ)⁻¹) := rfl

/-- Right inverse property `hollowRadialPow R₁ k (hollowRadialInv R₁ k s) = s` for $s \ge 0$
when $R_1 > 2$. -/
theorem hollowRadialPow_hollowRadialInv {R₁ : ℝ} (hR₁ : 2 < R₁) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    hollowRadialPow R₁ k (hollowRadialInv R₁ k s) = s := by
  have hc := hollowCoeff_pos hR₁ (k + 1)
  have hd : (hollowDeg (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hollowDeg_pos (k + 1)).ne'
  rw [hollowRadialPow_def, hollowRadialInv_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (div_nonneg hs hc.le), inv_mul_cancel₀ hd, Real.rpow_one]
  exact mul_div_cancel₀ _ hc.ne'

/-- Left inverse property `hollowRadialInv R₁ k (hollowRadialPow R₁ k r) = r` for $r \ge 0$
when $R_1 > 2$. -/
theorem hollowRadialInv_hollowRadialPow {R₁ : ℝ} (hR₁ : 2 < R₁) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    hollowRadialInv R₁ k (hollowRadialPow R₁ k r) = r := by
  have hc := hollowCoeff_pos hR₁ (k + 1)
  have hd : (hollowDeg (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hollowDeg_pos (k + 1)).ne'
  rw [hollowRadialInv_def, hollowRadialPow_def, mul_div_cancel_left₀ _ hc.ne',
    ← Real.rpow_natCast, ← Real.rpow_mul hr, mul_inv_cancel₀ hd, Real.rpow_one]

/-- Strict monotonicity of `hollowRadialInv R₁ k` on $[0, \infty)$ when $R_1 > 2$. -/
theorem hollowRadialInv_lt_hollowRadialInv {R₁ : ℝ} (hR₁ : 2 < R₁) (k : ℕ) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) : hollowRadialInv R₁ k s₁ < hollowRadialInv R₁ k s₂ := by
  have hc := hollowCoeff_pos hR₁ (k + 1)
  have hd_pos : 0 < ((hollowDeg (k + 1) : ℝ)⁻¹) :=
    inv_pos.mpr (Nat.cast_pos.mpr (hollowDeg_pos (k + 1)))
  rw [hollowRadialInv_def, hollowRadialInv_def]
  exact Real.rpow_lt_rpow (div_nonneg hs₁ hc.le) (div_lt_div_of_pos_right hlt hc) hd_pos

/-- Inner radius of the nested round ring $\Gamma_{k, n}$. -/
noncomputable def gammaInner (R₁ : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => (3 / 2) * hollowRadius R₁ k
  | n + 1 => hollowRadialInv R₁ k (gammaInner R₁ (k + 1) n)

/-- Outer radius of the nested round ring $\Gamma_{k, n}$. -/
noncomputable def gammaOuter (R₁ : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => (5 / 2) * hollowRadius R₁ k
  | n + 1 => hollowRadialInv R₁ k (gammaOuter R₁ (k + 1) n)

@[simp] theorem gammaInner_zero (R₁ : ℝ) (k : ℕ) :
    gammaInner R₁ k 0 = (3 / 2) * hollowRadius R₁ k := rfl
@[simp] theorem gammaInner_succ (R₁ : ℝ) (k n : ℕ) :
    gammaInner R₁ k (n + 1) = hollowRadialInv R₁ k (gammaInner R₁ (k + 1) n) := rfl
@[simp] theorem gammaOuter_zero (R₁ : ℝ) (k : ℕ) :
    gammaOuter R₁ k 0 = (5 / 2) * hollowRadius R₁ k := rfl
@[simp] theorem gammaOuter_succ (R₁ : ℝ) (k n : ℕ) :
    gammaOuter R₁ k (n + 1) = hollowRadialInv R₁ k (gammaOuter R₁ (k + 1) n) := rfl

/-- Positivity of the inner ring radii `gammaInner R₁ k n` when $R_1 > 2$. -/
theorem gammaInner_pos {R₁ : ℝ} (hR₁ : 2 < R₁) (k n : ℕ) : 0 < gammaInner R₁ k n := by
  induction n generalizing k with
  | zero => rw [gammaInner_zero]; exact mul_pos (by norm_num) (hollowRadius_pos hR₁ k)
  | succ _ ih =>
    rw [gammaInner_succ, hollowRadialInv_def]
    exact Real.rpow_pos_of_pos (div_pos (ih (k + 1)) (hollowCoeff_pos hR₁ (k + 1))) _

/-- Positivity of the outer ring radii `gammaOuter R₁ k n` when $R_1 > 2$. -/
theorem gammaOuter_pos {R₁ : ℝ} (hR₁ : 2 < R₁) (k n : ℕ) : 0 < gammaOuter R₁ k n := by
  induction n generalizing k with
  | zero => rw [gammaOuter_zero]; exact mul_pos (by norm_num) (hollowRadius_pos hR₁ k)
  | succ _ ih =>
    rw [gammaOuter_succ, hollowRadialInv_def]
    exact Real.rpow_pos_of_pos (div_pos (ih (k + 1)) (hollowCoeff_pos hR₁ (k + 1))) _

/-- Strict ordering `gammaInner R₁ k n < gammaOuter R₁ k n` for all $k, n$ when $R_1 > 2$. -/
theorem gammaInner_lt_gammaOuter {R₁ : ℝ} (hR₁ : 2 < R₁) (k n : ℕ) :
    gammaInner R₁ k n < gammaOuter R₁ k n := by
  induction n generalizing k with
  | zero => rw [gammaInner_zero, gammaOuter_zero]; linarith [hollowRadius_pos hR₁ k]
  | succ n ih =>
    rw [gammaInner_succ, gammaOuter_succ]
    exact hollowRadialInv_lt_hollowRadialInv hR₁ k (gammaInner_pos hR₁ (k + 1) n).le (ih (k + 1))

/-- Action of the radial power map on inner ring radii:
`hollowRadialPow R₁ k (gammaInner R₁ k (n + 1)) = gammaInner R₁ (k + 1) n`. -/
theorem hollowRadialPow_gammaInner {R₁ : ℝ} (hR₁ : 2 < R₁) (k n : ℕ) :
    hollowRadialPow R₁ k (gammaInner R₁ k (n + 1)) = gammaInner R₁ (k + 1) n := by
  rw [gammaInner_succ]
  exact hollowRadialPow_hollowRadialInv hR₁ k (gammaInner_pos hR₁ (k + 1) n).le

/-- Action of the radial power map on outer ring radii:
`hollowRadialPow R₁ k (gammaOuter R₁ k (n + 1)) = gammaOuter R₁ (k + 1) n`. -/
theorem hollowRadialPow_gammaOuter {R₁ : ℝ} (hR₁ : 2 < R₁) (k n : ℕ) :
    hollowRadialPow R₁ k (gammaOuter R₁ k (n + 1)) = gammaOuter R₁ (k + 1) n := by
  rw [gammaOuter_succ]
  exact hollowRadialPow_hollowRadialInv hR₁ k (gammaOuter_pos hR₁ (k + 1) n).le

/-- Strict step increase of `gammaInner R₁ k` for $k \ge 1$ when $R_1 > 2$. -/
theorem gammaInner_lt_succ {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    gammaInner R₁ k n < gammaInner R₁ k (n + 1) := by
  induction n generalizing k with
  | zero =>
    rw [gammaInner_zero, gammaInner_succ, gammaInner_zero]
    have hlt : hollowRadialPow R₁ k ((3 / 2) * hollowRadius R₁ k) <
        (3 / 2) * hollowRadius R₁ (k + 1) := by
      rw [hollowRadialPow_def]; linarith [(hollow_vk_inner hR₁ hk).2, hollowRadius_pos hR₁ (k + 1)]
    have hpos : 0 ≤ hollowRadialPow R₁ k ((3 / 2) * hollowRadius R₁ k) := by
      rw [hollowRadialPow_def]; exact mul_nonneg (hollowCoeff_pos hR₁ (k + 1)).le
        (pow_nonneg (mul_nonneg (by norm_num) (hollowRadius_pos hR₁ k).le) _)
    calc (3 / 2) * hollowRadius R₁ k =
          hollowRadialInv R₁ k (hollowRadialPow R₁ k ((3 / 2) * hollowRadius R₁ k)) :=
        (hollowRadialInv_hollowRadialPow hR₁ k
          (mul_nonneg (by norm_num) (hollowRadius_pos hR₁ k).le)).symm
      _ < hollowRadialInv R₁ k ((3 / 2) * hollowRadius R₁ (k + 1)) :=
        hollowRadialInv_lt_hollowRadialInv hR₁ k hpos hlt
  | succ n ih =>
    rw [gammaInner_succ, gammaInner_succ]
    exact hollowRadialInv_lt_hollowRadialInv hR₁ k (gammaInner_pos hR₁ (k + 1) n).le (ih (by omega))

/-- Strict monotonicity of `gammaInner R₁ k` for $k \ge 1$ when $R_1 > 2$. -/
theorem gammaInner_strictMono {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    StrictMono (gammaInner R₁ k) := strictMono_nat_of_lt_succ (gammaInner_lt_succ hR₁ hk)

/-- Monotonicity of `gammaInner R₁ k` for $k \ge 1$ when $R_1 > 2$. -/
theorem gammaInner_mono {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    Monotone (gammaInner R₁ k) := (gammaInner_strictMono hR₁ hk).monotone

/-- Strict step decrease of `gammaOuter R₁ k` for $k \ge 1$ when $R_1 > 2$. -/
theorem gammaOuter_succ_lt {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    gammaOuter R₁ k (n + 1) < gammaOuter R₁ k n := by
  induction n generalizing k with
  | zero =>
    rw [gammaOuter_succ, gammaOuter_zero, gammaOuter_zero]
    have hlt : (5 / 2) * hollowRadius R₁ (k + 1) <
        hollowRadialPow R₁ k ((5 / 2) * hollowRadius R₁ k) := by
      rw [hollowRadialPow_def]; linarith [(hollow_vk_outer hR₁ hk).1, hollowRadius_pos hR₁ (k + 1)]
    calc hollowRadialInv R₁ k ((5 / 2) * hollowRadius R₁ (k + 1)) <
          hollowRadialInv R₁ k (hollowRadialPow R₁ k ((5 / 2) * hollowRadius R₁ k)) :=
        hollowRadialInv_lt_hollowRadialInv hR₁ k
          (mul_nonneg (by norm_num) (hollowRadius_pos hR₁ (k + 1)).le) hlt
      _ = (5 / 2) * hollowRadius R₁ k := hollowRadialInv_hollowRadialPow hR₁ k
        (mul_nonneg (by norm_num) (hollowRadius_pos hR₁ k).le)
  | succ n ih =>
    rw [gammaOuter_succ, gammaOuter_succ]
    exact hollowRadialInv_lt_hollowRadialInv hR₁ k (gammaOuter_pos hR₁ (k + 1) (n + 1)).le
      (ih (by omega))

/-- Strict antitonicity of `gammaOuter R₁ k` for $k \ge 1$ when $R_1 > 2$. -/
theorem gammaOuter_strictAnti {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    StrictAnti (gammaOuter R₁ k) := strictAnti_nat_of_succ_lt (gammaOuter_succ_lt hR₁ hk)

/-- Antitonicity of `gammaOuter R₁ k` for $k \ge 1$ when $R_1 > 2$. -/
theorem gammaOuter_anti {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    Antitone (gammaOuter R₁ k) := (gammaOuter_strictAnti hR₁ hk).antitone

/-- Containment of the inner ring radius in $[\frac{3}{2} R_k, \frac{5}{2} R_k)$ for $k \ge 1$
when $R_1 > 2$. -/
theorem gammaInner_mem_V {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (3 / 2) * hollowRadius R₁ k ≤ gammaInner R₁ k n ∧
      gammaInner R₁ k n < (5 / 2) * hollowRadius R₁ k :=
  ⟨by simpa [gammaInner_zero] using gammaInner_mono hR₁ hk (Nat.zero_le n),
    lt_of_lt_of_le (gammaInner_lt_gammaOuter hR₁ k n)
      (by simpa [gammaOuter_zero] using gammaOuter_anti hR₁ hk (Nat.zero_le n))⟩

/-- Containment of the outer ring radius in $(\frac{3}{2} R_k, \frac{5}{2} R_k]$ for $k \ge 1$
when $R_1 > 2$. -/
theorem gammaOuter_mem_V {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (3 / 2) * hollowRadius R₁ k < gammaOuter R₁ k n ∧
      gammaOuter R₁ k n ≤ (5 / 2) * hollowRadius R₁ k :=
  ⟨lt_of_le_of_lt (by simpa [gammaInner_zero] using gammaInner_mono hR₁ hk (Nat.zero_le n))
      (gammaInner_lt_gammaOuter hR₁ k n),
    by simpa [gammaOuter_zero] using gammaOuter_anti hR₁ hk (Nat.zero_le n)⟩

/-- Strict interior containment of `gammaInner R₁ k n` in $(\frac{3}{2} R_k, \frac{5}{2} R_k)$
for $k \ge 1$ and $n \ge 1$ when $R_1 > 2$. -/
theorem gammaInner_mem_V_strict {R₁ : ℝ} (hR₁ : 2 < R₁) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (3 / 2) * hollowRadius R₁ k < gammaInner R₁ k n ∧
      gammaInner R₁ k n < (5 / 2) * hollowRadius R₁ k :=
  ⟨by simpa [gammaInner_zero] using gammaInner_strictMono hR₁ hk hn,
    (gammaInner_mem_V hR₁ hk n).2⟩

/-- Strict interior containment of `gammaOuter R₁ k n` in $(\frac{3}{2} R_k, \frac{5}{2} R_k)$
for $k \ge 1$ and $n \ge 1$ when $R_1 > 2$. -/
theorem gammaOuter_mem_V_strict {R₁ : ℝ} (hR₁ : 2 < R₁) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (3 / 2) * hollowRadius R₁ k < gammaOuter R₁ k n ∧
      gammaOuter R₁ k n < (5 / 2) * hollowRadius R₁ k :=
  ⟨(gammaOuter_mem_V hR₁ hk n).1, by simpa [gammaOuter_zero] using gammaOuter_strictAnti hR₁ hk hn⟩

/-- Modulus formula for the nested round rings $\Gamma_{k, n}$:
$\log(\mathrm{gammaOuter}_{k,n} / \mathrm{gammaInner}_{k,n}) =
\log(5/3) / \prod_{j=1}^n d_{k+j}$ when $R_1 > 2$. -/
theorem log_gammaOuter_div_gammaInner {R₁ : ℝ} (hR₁ : 2 < R₁) (k n : ℕ) :
    Real.log (gammaOuter R₁ k n / gammaInner R₁ k n) =
      Real.log (5 / 3) / ∏ j ∈ Finset.Icc 1 n, (hollowDeg (k + j) : ℝ) := by
  induction n generalizing k with
  | zero =>
    have hR : hollowRadius R₁ k ≠ 0 := (hollowRadius_pos hR₁ k).ne'
    simp only [gammaOuter_zero, gammaInner_zero, Finset.Icc_eq_empty (by decide : ¬1 ≤ 0),
      Finset.prod_empty, div_one]; congr 1; field_simp [hR]
  | succ n ih =>
    have ha := gammaOuter_pos hR₁ (k + 1) n; have hb := gammaInner_pos hR₁ (k + 1) n
    have hc := hollowCoeff_pos hR₁ (k + 1)
    have hdiv : gammaOuter R₁ k (n + 1) / gammaInner R₁ k (n + 1) =
        (gammaOuter R₁ (k + 1) n / gammaInner R₁ (k + 1) n) ^ ((hollowDeg (k + 1) : ℝ)⁻¹) := by
      rw [gammaOuter_succ, gammaInner_succ, hollowRadialInv_def, hollowRadialInv_def,
        ← Real.div_rpow (div_nonneg ha.le hc.le) (div_nonneg hb.le hc.le),
        div_div_div_cancel_right₀ hc.ne']
    rw [hdiv, Real.log_rpow (div_pos ha hb), ih (k + 1)]
    have hprod : ∏ j ∈ Finset.Icc 1 (n + 1), (hollowDeg (k + j) : ℝ) =
        (hollowDeg (k + 1) : ℝ) * ∏ j ∈ Finset.Icc 1 n, (hollowDeg (k + 1 + j) : ℝ) := by
      have hIcc : Finset.Icc 1 (n + 1) = insert 1 ((Finset.Icc 1 n).map (addRightEmbedding 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, addRightEmbedding_apply]
        constructor
        · intro hx; rcases eq_or_lt_of_le hx.1 with rfl | _
          · exact Or.inl rfl
          · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨a, ha', rfl⟩) <;> omega
      have hnotmem : 1 ∉ (Finset.Icc 1 n).map (addRightEmbedding 1) := by
        simp only [Finset.mem_map, Finset.mem_Icc, addRightEmbedding_apply]; rintro ⟨a, _, h⟩; omega
      rw [hIcc, Finset.prod_insert hnotmem, Finset.prod_map]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [addRightEmbedding_apply]; congr 2; omega
    rw [hprod]; ring

/-- Limiting sphere radius $t_k = \sup_n \mathrm{gammaInner}_{k, n}$ of $\Gamma_k$. -/
noncomputable def gammaRadius (R₁ : ℝ) (k : ℕ) : ℝ := ⨆ n, gammaInner R₁ k n

/-- Unfolding identity for `gammaRadius`. -/
theorem gammaRadius_def (R₁ : ℝ) (k : ℕ) : gammaRadius R₁ k = ⨆ n, gammaInner R₁ k n := rfl

private lemma bddAbove_gammaInner {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    BddAbove (Set.range (gammaInner R₁ k)) :=
  ⟨(5 / 2) * hollowRadius R₁ k, by rintro _ ⟨n, rfl⟩; exact (gammaInner_mem_V hR₁ hk n).2.le⟩

/-- Convergence of the inner ring radii to `gammaRadius R₁ k` for $k \ge 1$ when $R_1 > 2$. -/
theorem tendsto_gammaInner {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (gammaInner R₁ k) atTop (𝓝 (gammaRadius R₁ k)) := by
  rw [gammaRadius_def]
  exact tendsto_atTop_ciSup (gammaInner_mono hR₁ hk) (bddAbove_gammaInner hR₁ hk)

/-- Strict inequality `gammaInner R₁ k n < gammaRadius R₁ k` for all $n$ and $k \ge 1$ when
$R_1 > 2$. -/
theorem gammaInner_lt_gammaRadius {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    gammaInner R₁ k n < gammaRadius R₁ k := by
  rw [gammaRadius_def]
  exact lt_of_lt_of_le (gammaInner_lt_succ hR₁ hk n) (le_ciSup (bddAbove_gammaInner hR₁ hk) (n + 1))

/-- Strict inequality `gammaRadius R₁ k < gammaOuter R₁ k n` for all $n$ and $k \ge 1$ when
$R_1 > 2$. -/
theorem gammaRadius_lt_gammaOuter {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    gammaRadius R₁ k < gammaOuter R₁ k n := by
  have hle : gammaRadius R₁ k ≤ gammaOuter R₁ k (n + 1) := by
    rw [gammaRadius_def]; refine ciSup_le fun m ↦ ?_
    have h1 := gammaInner_mono hR₁ hk (le_max_left m (n + 1))
    have h2 := gammaInner_lt_gammaOuter hR₁ k (max m (n + 1))
    have h3 := gammaOuter_anti hR₁ hk (le_max_right m (n + 1))
    linarith
  exact lt_of_le_of_lt hle (gammaOuter_succ_lt hR₁ hk n)

/-- Strict containment $\frac{3}{2} R_k < t_k < \frac{5}{2} R_k$ for $k \ge 1$ when $R_1 > 2$. -/
theorem gammaRadius_mem_V {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    (3 / 2) * hollowRadius R₁ k < gammaRadius R₁ k ∧
      gammaRadius R₁ k < (5 / 2) * hollowRadius R₁ k :=
  ⟨by simpa [gammaInner_zero] using gammaInner_lt_gammaRadius hR₁ hk 0,
    by simpa [gammaOuter_zero] using gammaRadius_lt_gammaOuter hR₁ hk 0⟩

/-- Convergence of the outer ring radii to `gammaRadius R₁ k` for $k \ge 1$ when $R_1 > 2$. -/
theorem tendsto_gammaOuter {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (gammaOuter R₁ k) atTop (𝓝 (gammaRadius R₁ k)) := by
  have hlog_tendsto :
      Tendsto (fun n ↦ Real.log (gammaOuter R₁ k n / gammaInner R₁ k n)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ Real.log (5 / 3) * (3 : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3⁻¹)
        (by norm_num)).const_mul (Real.log (5 / 3))
    refine squeeze_zero (fun n ↦ Real.log_nonneg ((one_le_div (gammaInner_pos hR₁ k n)).mpr
      (gammaInner_lt_gammaOuter hR₁ k n).le)) (fun n ↦ ?_) hupper
    rw [log_gammaOuter_div_gammaInner hR₁ k n]
    have hprod_ge : (3 : ℝ) ^ n ≤ ∏ j ∈ Finset.Icc 1 n, (hollowDeg (k + j) : ℝ) := by
      have hbase : (3 : ℝ) ^ n = ∏ _j ∈ Finset.Icc 1 n, (3 : ℝ) := by simp
      rw [hbase]; refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j hj ↦ ?_
      exact_mod_cast three_le_hollowDeg (by have := (Finset.mem_Icc.mp hj).1; omega)
    rw [inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by positivity) hprod_ge
  have hratio : Tendsto (fun n ↦ gammaOuter R₁ k n / gammaInner R₁ k n) atTop (𝓝 1) := by
    have hexp := (Real.continuous_exp.tendsto 0).comp hlog_tendsto
    rw [Real.exp_zero] at hexp
    exact hexp.congr fun n ↦
      Real.exp_log (div_pos (gammaOuter_pos hR₁ k n) (gammaInner_pos hR₁ k n))
  have hmul := hratio.mul (tendsto_gammaInner hR₁ hk)
  rw [one_mul] at hmul; exact hmul.congr fun n ↦ div_mul_cancel₀ _ (gammaInner_pos hR₁ k n).ne'

/-- Forward invariance `hollowRadialPow R₁ k (gammaRadius R₁ k) = gammaRadius R₁ (k + 1)` for
$k \ge 1$ when $R_1 > 2$. -/
theorem hollowRadialPow_gammaRadius {R₁ : ℝ} (hR₁ : 2 < R₁) {k : ℕ} (hk : 1 ≤ k) :
    hollowRadialPow R₁ k (gammaRadius R₁ k) = gammaRadius R₁ (k + 1) := by
  have hcont : Continuous (hollowRadialPow R₁ k) := by unfold hollowRadialPow; fun_prop
  have h1 := (hcont.tendsto _).comp ((tendsto_gammaInner hR₁ hk).comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun n ↦ hollowRadialPow R₁ k (gammaInner R₁ k (n + 1))) atTop
      (𝓝 (gammaRadius R₁ (k + 1))) :=
    (tendsto_gammaInner hR₁ (by omega : 1 ≤ k + 1)).congr
      fun n ↦ (hollowRadialPow_gammaInner hR₁ k n).symm
  exact tendsto_nhds_unique h1 h2

/-- Divergence of the limiting sphere radii $t_k \to \infty$ as $k \to \infty$ when $R_1 > 2$. -/
theorem tendsto_gammaRadius {R₁ : ℝ} (hR₁ : 2 < R₁) : Tendsto (gammaRadius R₁) atTop atTop :=
  tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, fun k hk ↦
    by linarith [(gammaRadius_mem_V hR₁ hk).1, hollowRadius_pos hR₁ k]⟩) (tendsto_hollowRadius hR₁)

/-! ### Section 5: Growth sequences and parameter constructions -/

/-- Radius sequence $R_n$ associated with multipliers $\lambda : \mathbb{N} \to \mathbb{R}$,
with $R_0 = R_1 = 1$ and $R_{n+1} = \lambda_n e^{1/d_n} R_n$ for $n \ge 1$. -/
noncomputable def growthR (lam : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => lam (n + 1) * Real.exp (1 / (hollowDeg (n + 1) : ℝ)) * growthR lam (n + 1)

/-- Outer interpolation radius sequence $S_n = e^{1/d_n} R_n$ for the growth construction. -/
noncomputable def growthS (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.exp (1 / (hollowDeg n : ℝ)) * growthR lam n

/-- Scaling coefficient sequence $C_n$ for the growth construction, with $C_0 = C_1 = 1$ and
$C_{n+1} = C_n R_{n+1}^{-2 d_{n+1}}$ for $n \ge 1$. -/
noncomputable def growthC (lam : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => growthC lam (n + 1) * growthR lam (n + 2) ^ (-(2 * (hollowDeg (n + 2) : ℤ)))

/-- Maximum modulus formula $M(R_{n+1}, f) = (\prod_{j=1}^n \lambda_j^{d_{j+1}}) e^{3n}$. -/
noncomputable def growthModR (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.Icc 1 n, lam j ^ hollowDeg (j + 1)) * Real.exp (3 * (n : ℝ))

/-- Maximum modulus formula $M(S_{n+1}, f) = (\prod_{j=1}^n \lambda_j^{d_{j+1}}) e^{3(n+1)}$. -/
noncomputable def growthModS (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.Icc 1 n, lam j ^ hollowDeg (j + 1)) * Real.exp (3 * ((n + 1 : ℕ) : ℝ))

@[simp] theorem growthR_zero (lam : ℕ → ℝ) : growthR lam 0 = 1 := rfl
@[simp] theorem growthR_one (lam : ℕ → ℝ) : growthR lam 1 = 1 := rfl
@[simp] theorem growthC_zero (lam : ℕ → ℝ) : growthC lam 0 = 1 := rfl
@[simp] theorem growthC_one (lam : ℕ → ℝ) : growthC lam 1 = 1 := rfl

/-- Unfolding identity for `growthS`. -/
theorem growthS_def (lam : ℕ → ℝ) (n : ℕ) :
    growthS lam n = Real.exp (1 / (hollowDeg n : ℝ)) * growthR lam n := rfl

/-- Exact step recurrence $R_{n+1} = \lambda_n S_n$ for all $n \ge 1$. -/
theorem growthR_succ (lam : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    growthR lam (n + 1) = lam n * growthS lam n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [growthR, growthS, mul_assoc]

/-- Exact step recurrence $C_{n+1} = C_n R_{n+1}^{-2 d_{n+1}}$ for all $n \in \mathbb{N}$. -/
theorem growthC_succ (lam : ℕ → ℝ) (n : ℕ) :
    growthC lam (n + 1) =
      growthC lam n * growthR lam (n + 1) ^ (-(2 * (hollowDeg (n + 1) : ℤ))) := by
  cases n with | zero => simp [growthC, growthR] | succ _ => rfl

/-- Unfolding identity for `growthModR`. -/
theorem growthModR_def (lam : ℕ → ℝ) (n : ℕ) :
    growthModR lam n =
      (∏ j ∈ Finset.Icc 1 n, lam j ^ hollowDeg (j + 1)) * Real.exp (3 * (n : ℝ)) := rfl

/-- Unfolding identity for `growthModS`. -/
theorem growthModS_def (lam : ℕ → ℝ) (n : ℕ) :
    growthModS lam n =
      (∏ j ∈ Finset.Icc 1 n, lam j ^ hollowDeg (j + 1)) * Real.exp (3 * ((n + 1 : ℕ) : ℝ)) := rfl

/-- Lower bound $1 \le R_n$ whenever $\lambda_j \ge 1$ for all $j \ge 1$. -/
theorem one_le_growthR {lam : ℕ → ℝ} (hlam : ∀ j ≥ 1, 1 ≤ lam j) (n : ℕ) : 1 ≤ growthR lam n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | m
    · simp
    · rw [growthR_succ lam (Nat.le_add_left 1 m), growthS_def]
      exact one_le_mul_of_one_le_of_one_le (hlam (m + 1) (Nat.le_add_left 1 m))
        (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) ih)

/-- Positivity of $R_n$ whenever $\lambda_j \ge 1$ for all $j \ge 1$. -/
theorem growthR_pos {lam : ℕ → ℝ} (hlam : ∀ j ≥ 1, 1 ≤ lam j) (n : ℕ) : 0 < growthR lam n :=
  lt_of_lt_of_le zero_lt_one (one_le_growthR hlam n)

/-- Positivity of $S_n$ whenever $\lambda_j \ge 1$ for all $j \ge 1$. -/
theorem growthS_pos {lam : ℕ → ℝ} (hlam : ∀ j ≥ 1, 1 ≤ lam j) (n : ℕ) : 0 < growthS lam n := by
  rw [growthS_def]; exact mul_pos (Real.exp_pos _) (growthR_pos hlam n)

/-- Positivity of $C_n$ whenever $\lambda_j \ge 1$ for all $j \ge 1$. -/
theorem growthC_pos {lam : ℕ → ℝ} (hlam : ∀ j ≥ 1, 1 ≤ lam j) (n : ℕ) : 0 < growthC lam n := by
  induction n with
  | zero => simp
  | succ n ih => rw [growthC_succ]; exact mul_pos ih (zpow_pos (growthR_pos hlam (n + 1)) _)

/-- Closed-form radius formula $R_{n+1} = (\prod_{j=1}^n \lambda_j) \exp(\sum_{j=1}^n d_j^{-1})$
for all $n \in \mathbb{N}$. -/
theorem growthR_eq_formula (lam : ℕ → ℝ) (n : ℕ) :
    growthR lam (n + 1) =
      (∏ j ∈ Finset.Icc 1 n, lam j) * Real.exp (∑ j ∈ Finset.Icc 1 n, (hollowDeg j : ℝ)⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [growthR_succ lam (Nat.le_add_left 1 n), growthS_def, ih,
      Finset.prod_Icc_succ_top (Nat.le_add_left 1 n),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Real.exp_add, one_div]; ring

/-- Closed-form outer radius formula
$S_{n+1} = (\prod_{j=1}^n \lambda_j) \exp(\sum_{j=1}^{n+1} d_j^{-1})$ for all $n \in \mathbb{N}$. -/
theorem growthS_eq_formula (lam : ℕ → ℝ) (n : ℕ) :
    growthS lam (n + 1) =
      (∏ j ∈ Finset.Icc 1 n, lam j) *
        Real.exp (∑ j ∈ Finset.Icc 1 (n + 1), (hollowDeg j : ℝ)⁻¹) := by
  rw [growthS_def, growthR_eq_formula, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n),
    Real.exp_add, one_div]; ring

private lemma growthC_mul_R_and_S_pow {lam : ℕ → ℝ} (hlam : ∀ j ≥ 1, 1 ≤ lam j) (n : ℕ) :
    growthC lam n * growthR lam (n + 1) ^ hollowDeg (n + 1) = growthModR lam n ∧
      growthC lam (n + 1) * growthS lam (n + 1) ^ hollowDeg (n + 2) = growthModS lam n := by
  have hstep_S : ∀ m, growthC lam m * growthR lam (m + 1) ^ hollowDeg (m + 1) = growthModR lam m →
      growthC lam (m + 1) * growthS lam (m + 1) ^ hollowDeg (m + 2) = growthModS lam m := by
    intro m hm; have hR_pos := growthR_pos hlam (m + 1)
    have hd_ne : (hollowDeg (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hollowDeg_pos (m + 1)).ne'
    have hexp3 : Real.exp (1 / (hollowDeg (m + 1) : ℝ)) ^ hollowDeg (m + 2) = Real.exp 3 := by
      rw [← Real.exp_nat_mul, hollowDeg_succ]; congr 1; push_cast; field_simp [hd_ne]
    have hcancel : growthR lam (m + 1) ^ (-(2 * (hollowDeg (m + 1) : ℤ))) *
        growthR lam (m + 1) ^ hollowDeg (m + 2) = growthR lam (m + 1) ^ hollowDeg (m + 1) := by
      rw [← zpow_natCast (growthR lam (m + 1)) (hollowDeg (m + 2)), ← zpow_add₀ hR_pos.ne',
        ← zpow_natCast (growthR lam (m + 1)) (hollowDeg (m + 1))]
      congr 1; have hdeg : hollowDeg (m + 2) = 3 * hollowDeg (m + 1) := hollowDeg_succ (m + 1)
      rw [hdeg]; push_cast; ring
    calc growthC lam (m + 1) * growthS lam (m + 1) ^ hollowDeg (m + 2) =
          growthC lam m * (growthR lam (m + 1) ^ (-(2 * (hollowDeg (m + 1) : ℤ))) *
            growthR lam (m + 1) ^ hollowDeg (m + 2)) *
            Real.exp (1 / (hollowDeg (m + 1) : ℝ)) ^ hollowDeg (m + 2) := by
          rw [growthC_succ, growthS_def, mul_pow]; ring
      _ = growthC lam m * growthR lam (m + 1) ^ hollowDeg (m + 1) * Real.exp 3 := by
        rw [hcancel, hexp3]
      _ = growthModR lam m * Real.exp 3 := by rw [hm]
      _ = growthModS lam m := by
        rw [growthModR_def, growthModS_def, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  induction n with
  | zero =>
    have hR0 : growthC lam 0 * growthR lam 1 ^ hollowDeg 1 = growthModR lam 0 := by
      simp [growthModR_def]
    exact ⟨hR0, hstep_S 0 hR0⟩
  | succ n ih =>
    have hRn : growthC lam (n + 1) * growthR lam (n + 2) ^ hollowDeg (n + 2) =
        growthModR lam (n + 1) := by
      rw [growthR_succ lam (Nat.le_add_left 1 n), mul_pow, mul_left_comm (growthC lam (n + 1)),
        ih.2, growthModS_def, growthModR_def, Finset.prod_Icc_succ_top (Nat.le_add_left 1 n)]; ring
    exact ⟨hRn, hstep_S (n + 1) hRn⟩

/-- Maximum modulus identity on the sphere of radius $R_{n+1}$:
$C_n R_{n+1}^{d_{n+1}} = (\prod_{j=1}^n \lambda_j^{d_{j+1}}) e^{3n}$ for all $n \in \mathbb{N}$
whenever $\lambda_j \ge 1$ for all $j \ge 1$. -/
theorem growthC_mul_R_pow {lam : ℕ → ℝ} (hlam : ∀ j ≥ 1, 1 ≤ lam j) (n : ℕ) :
    growthC lam n * growthR lam (n + 1) ^ hollowDeg (n + 1) = growthModR lam n :=
  (growthC_mul_R_and_S_pow hlam n).1

/-- Maximum modulus identity on the sphere of radius $S_{n+1}$:
$C_{n+1} S_{n+1}^{d_{n+2}} = (\prod_{j=1}^n \lambda_j^{d_{j+1}}) e^{3(n+1)}$ for all
$n \in \mathbb{N}$ whenever $\lambda_j \ge 1$ for all $j \ge 1$. -/
theorem growthC_mul_S_pow {lam : ℕ → ℝ} (hlam : ∀ j ≥ 1, 1 ≤ lam j) (n : ℕ) :
    growthC lam (n + 1) * growthS lam (n + 1) ^ hollowDeg (n + 2) = growthModS lam n :=
  (growthC_mul_R_and_S_pow hlam n).2

/-- Strict inequality $R_n < S_n$ whenever $\lambda_j \ge 1$ for all $j \ge 1$. -/
theorem growthR_lt_growthS {lam : ℕ → ℝ} (hlam : ∀ j ≥ 1, 1 ≤ lam j) (n : ℕ) :
    growthR lam n < growthS lam n := by
  rw [growthS_def]
  have h1 := Real.one_lt_exp_iff.mpr (one_div_pos.mpr (Nat.cast_pos.mpr (hollowDeg_pos n)))
  nlinarith [growthR_pos hlam n]

/-- Non-strict ordering $S_n \le R_{n+1}$ for all $n \ge 1$ whenever $\lambda_j \ge 1$ for all
$j \ge 1$. -/
theorem growthS_le_growthR_succ {lam : ℕ → ℝ} (hlam : ∀ j ≥ 1, 1 ≤ lam j) {n : ℕ} (hn : 1 ≤ n) :
    growthS lam n ≤ growthR lam (n + 1) := by
  rw [growthR_succ lam hn]; nlinarith [growthS_pos hlam n, hlam n hn]

/-- Divergence of $R_n \to \infty$ whenever $\lambda_j \ge 1$ for all $j \ge 1$ and
$\prod_{j=1}^n \lambda_j \to \infty$. -/
theorem tendsto_growthR_of_tendsto_prod {lam : ℕ → ℝ} (hlam : ∀ j ≥ 1, 1 ≤ lam j)
    (hprod : Tendsto (fun n ↦ ∏ j ∈ Finset.Icc 1 n, lam j) atTop atTop) :
    Tendsto (growthR lam) atTop atTop := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_atTop_mono (fun n ↦ ?_) hprod; rw [growthR_eq_formula]
  have hp : 0 ≤ ∏ j ∈ Finset.Icc 1 n, lam j :=
    Finset.prod_nonneg fun j hj ↦ by linarith [hlam j (Finset.mem_Icc.mp hj).1]
  have he : 1 ≤ Real.exp (∑ j ∈ Finset.Icc 1 n, (hollowDeg j : ℝ)⁻¹) :=
    Real.one_le_exp (Finset.sum_nonneg fun _ _ ↦ by positivity)
  nlinarith

/-- Double-logarithmic growth ratio formula for all $n \in \mathbb{N}$ whenever $\lambda_j \ge 1$
for all $j \ge 1$:
$$\frac{\log\log M(R_{n+1}, f)}{\log R_{n+1}} =
\frac{\log\left(\sum_{j=1}^n 3^{j+1}\log\lambda_j + 3n\right)}
{\sum_{j=1}^n \log\lambda_j + \sum_{j=1}^n 3^{-j}}.$$ -/
theorem log_log_growthModR_div_log_growthR {lam : ℕ → ℝ} (hlam : ∀ j ≥ 1, 1 ≤ lam j) (n : ℕ) :
    Real.log (Real.log (growthModR lam n)) / Real.log (growthR lam (n + 1)) =
      Real.log ((∑ j ∈ Finset.Icc 1 n, (3 : ℝ) ^ (j + 1) * Real.log (lam j)) + 3 * (n : ℝ)) /
        ((∑ j ∈ Finset.Icc 1 n, Real.log (lam j)) +
          ∑ j ∈ Finset.Icc 1 n, (3 : ℝ) ^ (-(j : ℤ))) := by
  have hlam_ne : ∀ j ∈ Finset.Icc 1 n, lam j ≠ 0 :=
    fun j hj ↦ by linarith [hlam j (Finset.mem_Icc.mp hj).1]
  have hlogM : Real.log (growthModR lam n) =
      (∑ j ∈ Finset.Icc 1 n, (3 : ℝ) ^ (j + 1) * Real.log (lam j)) + 3 * (n : ℝ) := by
    have hprod_ne : (∏ j ∈ Finset.Icc 1 n, lam j ^ hollowDeg (j + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero _ (hlam_ne j hj)
    rw [growthModR_def, Real.log_mul hprod_ne (Real.exp_ne_zero _), Real.log_exp,
      Real.log_prod (fun j hj ↦ pow_ne_zero _ (hlam_ne j hj))]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.log_pow, hollowDeg]; push_cast; rfl
  have hlogR : Real.log (growthR lam (n + 1)) =
      (∑ j ∈ Finset.Icc 1 n, Real.log (lam j)) + ∑ j ∈ Finset.Icc 1 n, (3 : ℝ) ^ (-(j : ℤ)) := by
    have hprod_ne : (∏ j ∈ Finset.Icc 1 n, lam j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hlam_ne
    rw [growthR_eq_formula, Real.log_mul hprod_ne (Real.exp_ne_zero _), Real.log_exp,
      Real.log_prod hlam_ne]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hollowDeg, zpow_neg, zpow_natCast]; push_cast; rfl
  rw [hlogM, hlogR]

private noncomputable def fastConst : ℝ := 2 * Real.exp (-(1 / 2 : ℝ))

private lemma one_lt_fastConst : 1 < fastConst := by
  unfold fastConst; have hexp := Real.exp_pos (1 / 2 : ℝ)
  rw [Real.exp_neg]; field_simp [hexp.ne']; linarith [exp_half_lt_two]

private lemma fastConst_lt_two : fastConst < 2 := by
  unfold fastConst; linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 2 : ℝ) < 0)]

private noncomputable def fastIdx (η : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (fastIdx η k + 1)
      (Nat.ceil (Real.exp (max 0 (η (k + 1)) * ((k : ℝ) * Real.log fastConst + 1 / 2))))

private lemma strictMono_fastIdx (η : ℕ → ℝ) : StrictMono (fastIdx η) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private noncomputable def fastLam (η : ℕ → ℝ) (j : ℕ) : ℝ := by
  classical
  exact if ∃ k ≥ 1, j = fastIdx η k + 1 then fastConst else 1

private lemma one_le_fastLam (η : ℕ → ℝ) (j : ℕ) : 1 ≤ fastLam η j := by
  classical
  unfold fastLam; split_ifs; exacts [one_lt_fastConst.le, le_rfl]

private lemma prod_fastLam_eq (η : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∏ j ∈ Finset.Icc 1 (fastIdx η m), fastLam η j = fastConst ^ (m - 1) := by
  classical
  have hmono := strictMono_fastIdx η
  let S : Finset ℕ := (Finset.Icc 1 (m - 1)).image (fun k ↦ fastIdx η k + 1)
  have hsub : S ⊆ Finset.Icc 1 (fastIdx η m) := by
    intro j hj; rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk ⊢; have hlt := hmono (by omega : k < m); omega
  have hmem_iff : ∀ j ∈ Finset.Icc 1 (fastIdx η m), (∃ k ≥ 1, j = fastIdx η k + 1) ↔ j ∈ S := by
    intro j hj; rw [Finset.mem_Icc] at hj
    constructor
    · rintro ⟨k, hk1, rfl⟩
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, ?_⟩, rfl⟩
      by_contra hgt; have hidx := hmono.monotone (by omega : m ≤ k); omega
    · intro hjS; rcases Finset.mem_image.mp hjS with ⟨k, hk, rfl⟩
      exact ⟨k, (Finset.mem_Icc.mp hk).1, rfl⟩
  have hprod_eq : ∏ j ∈ Finset.Icc 1 (fastIdx η m), fastLam η j = ∏ _j ∈ S, fastConst := by
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      unfold fastLam; split_ifs with h; · rfl
      · exact absurd ((hmem_iff j (hsub hj)).mpr hj) h
    · intro j hj hjS; unfold fastLam; split_ifs with h
      · exact absurd ((hmem_iff j hj).mp h) hjS
      · rfl
  rw [hprod_eq, Finset.prod_const]; congr 1
  have hinj : Function.Injective (fun k ↦ fastIdx η k + 1) :=
    fun _ _ h ↦ hmono.injective (Nat.succ.inj h)
  rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]; omega

private lemma tendsto_prod_fastLam (η : ℕ → ℝ) :
    Tendsto (fun n ↦ ∏ j ∈ Finset.Icc 1 n, fastLam η j) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt one_lt_fastConst)) B
  refine ⟨fastIdx η (m + 1), fun n hn ↦ ?_⟩
  have hle : ∏ j ∈ Finset.Icc 1 (fastIdx η (m + 1)), fastLam η j ≤
      ∏ j ∈ Finset.Icc 1 n, fastLam η j :=
    Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.Icc_subset_Icc_right hn)
      (fun j _ ↦ by linarith [one_le_fastLam η j]) fun j _ _ ↦ one_le_fastLam η j
  rw [prod_fastLam_eq η (Nat.le_add_left 1 m), Nat.add_sub_cancel] at hle
  exact le_trans (hm m le_rfl) hle

/-- Existence of parameter sequences achieving arbitrarily fast double-logarithmic growth along a
subsequence $r_k = R_{\mathrm{idx}(k)+1} < 2^k$. -/
theorem exists_fast_growth_params (η : ℕ → ℝ) :
    ∃ (lam : ℕ → ℝ) (idx : ℕ → ℕ),
      (∀ n ≥ 1, 1 ≤ lam n) ∧
      Tendsto (fun n ↦ ∏ j ∈ Finset.Icc 1 n, lam j) atTop atTop ∧
      StrictMono idx ∧ (∀ k ≥ 1, 1 ≤ idx k) ∧
      Tendsto (fun k ↦ growthR lam (idx k + 1)) atTop atTop ∧
      (∀ k ≥ 1, growthR lam (idx k + 1) < (2 : ℝ) ^ k) ∧
      (∀ k ≥ 1, η k ≤ Real.log (Real.log (growthModR lam (idx k))) /
        Real.log (growthR lam (idx k + 1))) := by
  refine ⟨fastLam η, fastIdx η, fun n _ ↦ one_le_fastLam η n, tendsto_prod_fastLam η,
    strictMono_fastIdx η, ?_, ?_, ?_, ?_⟩
  · intro k hk; have h0 : 0 < fastIdx η k := by simpa [fastIdx] using strictMono_fastIdx η hk
    omega
  · exact (tendsto_growthR_of_tendsto_prod (fun n _ ↦ one_le_fastLam η n)
      (tendsto_prod_fastLam η)).comp
      ((tendsto_add_atTop_nat 1).comp (strictMono_fastIdx η).tendsto_atTop)
  · intro k hk; rw [growthR_eq_formula, prod_fastLam_eq η hk]
    have hsum_lt : ∑ j ∈ Finset.Icc 1 (fastIdx η k), (hollowDeg j : ℝ)⁻¹ < 1 / 2 := by
      simpa [hollowDeg] using sum_inv_three_pow_lt_half (fastIdx η k)
    have hexp_lt := lt_trans (Real.exp_lt_exp.mpr hsum_lt) exp_half_lt_two
    have hc_le : fastConst ^ (k - 1) ≤ (2 : ℝ) ^ (k - 1) :=
      pow_le_pow_left₀ (by linarith [one_lt_fastConst]) fastConst_lt_two.le _
    have hc_pos : 0 < fastConst ^ (k - 1) := pow_pos (by linarith [one_lt_fastConst]) _
    have h2eq : (2 : ℝ) ^ (k - 1) * 2 = (2 : ℝ) ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
    calc fastConst ^ (k - 1) * Real.exp (∑ j ∈ Finset.Icc 1 (fastIdx η k), (hollowDeg j : ℝ)⁻¹) <
          fastConst ^ (k - 1) * 2 := mul_lt_mul_of_pos_left hexp_lt hc_pos
      _ ≤ (2 : ℝ) ^ (k - 1) * 2 := by linarith
      _ = (2 : ℝ) ^ k := h2eq
  · intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hidx_ge1 : 1 ≤ fastIdx η (m + 1) := by
      have : 0 < fastIdx η (m + 1) := by simp [fastIdx]
      omega
    rw [log_log_growthModR_div_log_growthR (fun n _ ↦ one_le_fastLam η n)]
    set D : ℝ := (m : ℝ) * Real.log fastConst + 1 / 2
    have hlogc_pos : 0 < Real.log fastConst := Real.log_pos one_lt_fastConst
    have hD_pos : 0 < D := by positivity
    have hden_pos : 0 < (∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)), Real.log (fastLam η j)) +
        ∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)), (3 : ℝ) ^ (-(j : ℤ)) := by
      have hs1 : 0 ≤ ∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)), Real.log (fastLam η j) :=
        Finset.sum_nonneg fun j _ ↦ Real.log_nonneg (one_le_fastLam η j)
      have hs2 : 0 < ∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)), (3 : ℝ) ^ (-(j : ℤ)) :=
        Finset.sum_pos (fun _ _ ↦ zpow_pos (by norm_num) _) (Finset.nonempty_Icc.mpr hidx_ge1)
      linarith
    have hsum_log : ∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)), Real.log (fastLam η j) =
        (m : ℝ) * Real.log fastConst := by
      have hne : ∀ j ∈ Finset.Icc 1 (fastIdx η (m + 1)), fastLam η j ≠ 0 :=
        fun j _ ↦ by linarith [one_le_fastLam η j]
      rw [← Real.log_prod hne, prod_fastLam_eq η (Nat.le_add_left 1 m), Nat.add_sub_cancel,
        Real.log_pow]
    have hsum_geo : ∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)), (3 : ℝ) ^ (-(j : ℤ)) < 1 / 2 := by
      convert sum_inv_three_pow_lt_half (fastIdx η (m + 1)) using 2 with j
      rw [zpow_neg, zpow_natCast]
    have hden_le : (∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)), Real.log (fastLam η j)) +
        ∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)), (3 : ℝ) ^ (-(j : ℤ)) ≤ D := by
      rw [hsum_log]
      change (m : ℝ) * Real.log fastConst +
        ∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)), (3 : ℝ) ^ (-(j : ℤ)) ≤
        (m : ℝ) * Real.log fastConst + 1 / 2
      linarith [hsum_geo]
    have hceil_le : Real.exp (max 0 (η (m + 1)) * D) ≤ (fastIdx η (m + 1) : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
    have hnum_arg : Real.exp (max 0 (η (m + 1)) * D) ≤
        (∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)), (3 : ℝ) ^ (j + 1) * Real.log (fastLam η j)) +
          3 * (fastIdx η (m + 1) : ℝ) := by
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)),
          (3 : ℝ) ^ (j + 1) * Real.log (fastLam η j) :=
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg (by positivity) (Real.log_nonneg (one_le_fastLam η j))
      linarith [Nat.cast_nonneg (α := ℝ) (fastIdx η (m + 1))]
    have hnum_ge : max 0 (η (m + 1)) * D ≤
        Real.log ((∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)),
            (3 : ℝ) ^ (j + 1) * Real.log (fastLam η j)) + 3 * (fastIdx η (m + 1) : ℝ)) := by
      rw [← Real.log_exp (max 0 (η (m + 1)) * D)]; exact Real.log_le_log (Real.exp_pos _) hnum_arg
    have hA_nn : 0 ≤ max 0 (η (m + 1)) * D := mul_nonneg (le_max_left _ _) hD_pos.le
    calc η (m + 1) ≤ max 0 (η (m + 1)) := le_max_right _ _
      _ = (max 0 (η (m + 1)) * D) / D := by field_simp [hD_pos.ne']
      _ ≤ (max 0 (η (m + 1)) * D) /
            ((∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)), Real.log (fastLam η j)) +
              ∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)), (3 : ℝ) ^ (-(j : ℤ))) :=
        div_le_div_of_nonneg_left hA_nn hden_pos hden_le
      _ ≤ Real.log ((∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)),
              (3 : ℝ) ^ (j + 1) * Real.log (fastLam η j)) + 3 * (fastIdx η (m + 1) : ℝ)) /
          ((∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)), Real.log (fastLam η j)) +
            ∑ j ∈ Finset.Icc 1 (fastIdx η (m + 1)), (3 : ℝ) ^ (-(j : ℤ))) :=
        div_le_div_of_nonneg_right hnum_ge hden_pos.le

private noncomputable def slowState (ε : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | n + 1 =>
    let S := (slowState ε n).2
    let y := max 1 (max (S + 3 * ((n + 1 : ℕ) : ℝ)) (8 * (3 : ℝ) ^ (n + 2) / (ε (n + 2)) ^ 2))
    (y, S + (3 : ℝ) ^ (n + 2) * y)

private noncomputable def slowLogLam (ε : ℕ → ℝ) (n : ℕ) : ℝ := (slowState ε n).1

private lemma one_le_slowLogLam (ε : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ slowLogLam ε n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact le_max_left _ _

private lemma slowState_snd_eq (ε : ℕ → ℝ) (n : ℕ) :
    (slowState ε n).2 = ∑ j ∈ Finset.Icc 1 n, (3 : ℝ) ^ (j + 1) * slowLogLam ε j := by
  induction n with
  | zero => simp [slowState]
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ← ih]; rfl

/-- Existence of parameter sequences achieving arbitrarily slow double-logarithmic growth at
every radius $R_k$ ($k \ge 2$). -/
theorem exists_slow_growth_params (ε : ℕ → ℝ) (hε : ∀ k ≥ 2, 0 < ε k) :
    ∃ lam : ℕ → ℝ,
      (∀ n ≥ 1, 1 ≤ lam n) ∧
      Tendsto (fun n ↦ ∏ j ∈ Finset.Icc 1 n, lam j) atTop atTop ∧
      (∀ k ≥ 2, Real.log (Real.log (growthModR lam (k - 1))) / Real.log (growthR lam k) ≤ ε k) := by
  let lam : ℕ → ℝ := fun n ↦ Real.exp (slowLogLam ε n)
  have hlam : ∀ n ≥ 1, 1 ≤ lam n := fun n hn ↦
    Real.one_le_exp (by linarith [one_le_slowLogLam ε hn])
  refine ⟨lam, hlam, ?_, ?_⟩
  · have hge : ∀ n : ℕ, Real.exp (n : ℝ) ≤ ∏ j ∈ Finset.Icc 1 n, lam j := by
      intro n; have hprod : ∏ j ∈ Finset.Icc 1 n, lam j =
          Real.exp (∑ j ∈ Finset.Icc 1 n, slowLogLam ε j) := by simp only [lam, ← Real.exp_sum]
      rw [hprod]; apply Real.exp_le_exp.mpr
      calc (n : ℝ) = ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ) := by simp
        _ ≤ ∑ j ∈ Finset.Icc 1 n, slowLogLam ε j :=
          Finset.sum_le_sum fun j hj ↦ one_le_slowLogLam ε (Finset.mem_Icc.mp hj).1
    exact tendsto_atTop_mono hge (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
  · intro k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    rw [show m + 2 - 1 = m + 1 by omega, log_log_growthModR_div_log_growthR hlam]
    simp only [lam, Real.log_exp]
    set S : ℝ := (slowState ε m).2; set y : ℝ := slowLogLam ε (m + 1)
    set A : ℝ := S + 3 * ((m + 1 : ℕ) : ℝ); set C : ℝ := (3 : ℝ) ^ (m + 2); set e : ℝ := ε (m + 2)
    have he_pos : 0 < e := hε (m + 2) (by omega)
    have hC_ge1 : 1 ≤ C := one_le_pow₀ (by norm_num)
    have hy_ge1 : 1 ≤ y := one_le_slowLogLam ε hm1
    have hy_pos : 0 < y := by linarith
    have hA_le_y : A ≤ y := le_trans (le_max_left _ _) (le_max_right _ _)
    have hbound_y : 8 * C / e ^ 2 ≤ y := le_trans (le_max_right _ _) (le_max_right _ _)
    have hnum_eq : (∑ j ∈ Finset.Icc 1 (m + 1), (3 : ℝ) ^ (j + 1) * slowLogLam ε j) +
        3 * ((m + 1 : ℕ) : ℝ) = A + C * y := by
      rw [Finset.sum_Icc_succ_top hm1, ← slowState_snd_eq]; ring
    have hS_nn : 0 ≤ S := by
      change 0 ≤ (slowState ε m).2; rw [slowState_snd_eq]
      exact Finset.sum_nonneg fun j hj ↦
        mul_nonneg (by positivity) (by linarith [one_le_slowLogLam ε (Finset.mem_Icc.mp hj).1])
    have hA_nn : 0 ≤ A := by positivity
    have hAC_pos : 0 < A + C * y := by positivity
    have hAC_le : A + C * y ≤ 2 * C * y := by nlinarith
    have hlog_le := le_trans (Real.log_le_log hAC_pos hAC_le) (log_le_two_mul_sqrt (by positivity))
    have hsqrt_le : 2 * Real.sqrt (2 * C * y) ≤ e * y := by
      have hsq : (2 * Real.sqrt (2 * C * y)) ^ 2 ≤ (e * y) ^ 2 := by
        have h1 : (2 * Real.sqrt (2 * C * y)) ^ 2 = 8 * C * y := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        have h2 : 8 * C ≤ y * e ^ 2 := (div_le_iff₀ (pow_pos he_pos 2)).mp hbound_y
        rw [h1]; nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hden_ge : y ≤ (∑ j ∈ Finset.Icc 1 (m + 1), slowLogLam ε j) +
        ∑ j ∈ Finset.Icc 1 (m + 1), (3 : ℝ) ^ (-(j : ℤ)) := by
      rw [Finset.sum_Icc_succ_top hm1]
      have hs1 : 0 ≤ ∑ j ∈ Finset.Icc 1 m, slowLogLam ε j :=
        Finset.sum_nonneg fun j hj ↦ by linarith [one_le_slowLogLam ε (Finset.mem_Icc.mp hj).1]
      have hs2 : 0 ≤ ∑ j ∈ Finset.Icc 1 (m + 1), (3 : ℝ) ^ (-(j : ℤ)) :=
        Finset.sum_nonneg fun _ _ ↦ (zpow_pos (by norm_num) _).le
      linarith
    have hden_pos : 0 < (∑ j ∈ Finset.Icc 1 (m + 1), slowLogLam ε j) +
        ∑ j ∈ Finset.Icc 1 (m + 1), (3 : ℝ) ^ (-(j : ℤ)) := by linarith
    rw [hnum_eq, div_le_iff₀ hden_pos]
    have hle_ey : Real.log (A + C * y) ≤ e * y := le_trans hlog_le hsqrt_le
    nlinarith

end Papers.arxiv_2411_10190
