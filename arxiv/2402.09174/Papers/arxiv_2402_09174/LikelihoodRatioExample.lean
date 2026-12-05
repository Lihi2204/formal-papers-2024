module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Kundu, Shovan Chowdhury, Bidhan
   Modok, "Stochastic Comparisons of Random Extremes from non-identical Random Variables",
   arXiv:2402.09174, https://arxiv.org/abs/2402.09174. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09174.LikelihoodRatioOrder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 3.2 (Example 6): Shifted Weibull Likelihood Ratio Comparison of Random Minima

Formalizes Example 6 (`\label{figure2.1}`,
`manuscript_revised__1_.tex`, lines 401–440) illustrating Theorem 3.5 of
Amarjit Kundu, Shovan Chowdhury, and Bidhan Modok, *"Stochastic Comparisons of Random Extremes
from Non-Identical Random Variables"* (`arXiv:2402.09174`):

- Baseline Weibull survival function $\bar F(u) = e^{-0.2 u^{0.6}}$ (`example6Survival`) and
  hazard rate $r(u) = 0.12 u^{-0.4}$ (`example6Hazard`) with derivative verification
  `hasDerivAt_example6Survival`.
- Location-shifted minimum survival functions $\bar F_{1:n}(x) = \prod_{i=1}^n \bar F(x - \alpha_i)$
  and $\bar G_{1:n}(x) = \prod_{i=1}^n \bar F(x - \beta_i)$ and densities $f_{1:n}(x)$,
  $g_{1:n}(x)$ for $(\alpha_1, \dots, \alpha_5) = (0.05, 0.15, 0.25, 0.35, 0.45)$ and
  $(\beta_1, \dots, \beta_5) = (0.1, 0.2, 0.3, 0.4, 0.5)$.
- Analytical proof of all three graphical properties in Figures 2.1–2.3:
  1. `example6_ratio_monotone_in_n` (Figure 2.1): $n \mapsto g_{1:n}(x) / f_{1:n}(x)$ is
     increasing on $\{1, \dots, 5\}$ for all $x > 0.5$;
  2. `example6_self_likelihoodRatioGe` (Figure 2.2): $X_{1:n_1} \ge_{lr} X_{1:n_2}$ on
     $(0.5, \infty)$ for $1 \le n_1 \le n_2 \le 5$;
  3. `example6_component_likelihoodRatioGe` (Figure 2.1): $X_{1:n} \ge_{lr} Y_{1:n}$ on
     $(0.5, \infty)$ for $n \in \{1, \dots, 5\}$;
  4. `example6_randomMin_likelihoodRatioGe` (Figure 2.3): $X_{1:N} \ge_{lr} Y_{1:N}$ on
     $(0.5, \infty)$ for the random sample size $N$ with $p(3) = 1/5$, $p(4) = 2/5$, $p(5) = 2/5$.
-/

public section

namespace Papers.arxiv_2402_09174

open MeasureTheory ProbabilityTheory Set Filter Real

/-! ## Example 6 (`\label{figure2.1}`, lines 401–440) -/

/-- The baseline Weibull survival function $\bar F(u) = e^{-0.2 u^{0.6}}$ of Example 6
(`manuscript_revised__1_.tex`, line 402). -/
noncomputable def example6Survival (u : ℝ) : ℝ :=
  Real.exp (-0.2 * u ^ (0.6 : ℝ))

theorem example6Survival_def (u : ℝ) :
    example6Survival u = Real.exp (-0.2 * u ^ (0.6 : ℝ)) := by rfl

@[simp]
theorem example6Survival_apply (u : ℝ) :
    example6Survival u = Real.exp (-0.2 * u ^ (0.6 : ℝ)) := by rfl

/-- The baseline Weibull hazard rate $r(u) = 0.12 u^{-0.4}$ corresponding to
$\bar F(u) = e^{-0.2 u^{0.6}}$ in Example 6 (`manuscript_revised__1_.tex`, line 402). -/
noncomputable def example6Hazard (u : ℝ) : ℝ :=
  0.12 * u ^ (-0.4 : ℝ)

theorem example6Hazard_def (u : ℝ) :
    example6Hazard u = 0.12 * u ^ (-0.4 : ℝ) := by rfl

@[simp]
theorem example6Hazard_apply (u : ℝ) :
    example6Hazard u = 0.12 * u ^ (-0.4 : ℝ) := by rfl

/-- The location shift parameters $\alpha_i = 0.1 i - 0.05$ of Example 6, so that
$(\alpha_1, \dots, \alpha_5) = (0.05, 0.15, 0.25, 0.35, 0.45)$ (`manuscript_revised__1_.tex`,
line 405). -/
noncomputable def example6Alpha (i : ℕ) : ℝ :=
  0.1 * (i : ℝ) - 0.05

theorem example6Alpha_def (i : ℕ) :
    example6Alpha i = 0.1 * (i : ℝ) - 0.05 := by rfl

@[simp]
theorem example6Alpha_apply (i : ℕ) :
    example6Alpha i = 0.1 * (i : ℝ) - 0.05 := by rfl

/-- The location shift parameters $\beta_i = 0.1 i$ of Example 6, so that
$(\beta_1, \dots, \beta_5) = (0.1, 0.2, 0.3, 0.4, 0.5)$ (`manuscript_revised__1_.tex`,
line 407). -/
noncomputable def example6Beta (i : ℕ) : ℝ :=
  0.1 * (i : ℝ)

theorem example6Beta_def (i : ℕ) :
    example6Beta i = 0.1 * (i : ℝ) := by rfl

@[simp]
theorem example6Beta_apply (i : ℕ) :
    example6Beta i = 0.1 * (i : ℝ) := by rfl

/-- The sample-minimum survival function $\bar F_{1:n}(x) = \prod_{i=1}^n \bar F(x - \alpha_i)$ of
Example 6 (`manuscript_revised__1_.tex`, line 408). -/
noncomputable def example6SurvivalF (n : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 n, example6Survival (x - example6Alpha i)

theorem example6SurvivalF_def (n : ℕ) (x : ℝ) :
    example6SurvivalF n x = ∏ i ∈ Finset.Icc 1 n, example6Survival (x - example6Alpha i) := by rfl

@[simp]
theorem example6SurvivalF_apply (n : ℕ) (x : ℝ) :
    example6SurvivalF n x = ∏ i ∈ Finset.Icc 1 n, example6Survival (x - example6Alpha i) := by rfl

/-- The sample-minimum survival function $\bar G_{1:n}(x) = \prod_{i=1}^n \bar F(x - \beta_i)$ of
Example 6 (`manuscript_revised__1_.tex`, line 409). -/
noncomputable def example6SurvivalG (n : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 n, example6Survival (x - example6Beta i)

theorem example6SurvivalG_def (n : ℕ) (x : ℝ) :
    example6SurvivalG n x = ∏ i ∈ Finset.Icc 1 n, example6Survival (x - example6Beta i) := by rfl

@[simp]
theorem example6SurvivalG_apply (n : ℕ) (x : ℝ) :
    example6SurvivalG n x = ∏ i ∈ Finset.Icc 1 n, example6Survival (x - example6Beta i) := by rfl

/-- The sample-minimum density function
$f_{1:n}(x) = \left(\sum_{i=1}^n r(x - \alpha_i)\right) \bar F_{1:n}(x)$ of Example 6
(`manuscript_revised__1_.tex`, lines 408–412). -/
noncomputable def example6DensityF (n : ℕ) (x : ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 n, example6Hazard (x - example6Alpha i)) * example6SurvivalF n x

theorem example6DensityF_def (n : ℕ) (x : ℝ) :
    example6DensityF n x =
      (∑ i ∈ Finset.Icc 1 n, example6Hazard (x - example6Alpha i)) * example6SurvivalF n x := by
  rfl

@[simp]
theorem example6DensityF_apply (n : ℕ) (x : ℝ) :
    example6DensityF n x =
      (∑ i ∈ Finset.Icc 1 n, example6Hazard (x - example6Alpha i)) * example6SurvivalF n x := by
  rfl

/-- The sample-minimum density function
$g_{1:n}(x) = \left(\sum_{i=1}^n r(x - \beta_i)\right) \bar G_{1:n}(x)$ of Example 6
(`manuscript_revised__1_.tex`, lines 408–412). -/
noncomputable def example6DensityG (n : ℕ) (x : ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 n, example6Hazard (x - example6Beta i)) * example6SurvivalG n x

theorem example6DensityG_def (n : ℕ) (x : ℝ) :
    example6DensityG n x =
      (∑ i ∈ Finset.Icc 1 n, example6Hazard (x - example6Beta i)) * example6SurvivalG n x := by
  rfl

@[simp]
theorem example6DensityG_apply (n : ℕ) (x : ℝ) :
    example6DensityG n x =
      (∑ i ∈ Finset.Icc 1 n, example6Hazard (x - example6Beta i)) * example6SurvivalG n x := by
  rfl

/-- The random-sample-size probability mass function $p(3) = 1/5$, $p(4) = 2/5$, $p(5) = 2/5$ of
Example 6 (`manuscript_revised__1_.tex`, lines 414–418). -/
noncomputable def example6PMF (n : ℕ) : ℝ :=
  if n = 3 then 1 / 5 else if n = 4 then 2 / 5 else if n = 5 then 2 / 5 else 0

theorem example6PMF_def (n : ℕ) :
    example6PMF n =
      if n = 3 then 1 / 5 else if n = 4 then 2 / 5 else if n = 5 then 2 / 5 else 0 := by rfl

@[simp]
theorem example6PMF_apply (n : ℕ) :
    example6PMF n =
      if n = 3 then 1 / 5 else if n = 4 then 2 / 5 else if n = 5 then 2 / 5 else 0 := by rfl

/-- The derivative of $\bar F(u) = e^{-0.2 u^{0.6}}$ on $(0, \infty)$ is
$-r(u) \bar F(u) = -0.12 u^{-0.4} e^{-0.2 u^{0.6}}$. -/
theorem hasDerivAt_example6Survival {u : ℝ} (hu : 0 < u) :
    HasDerivAt example6Survival (-example6Hazard u * example6Survival u) u := by
  unfold example6Survival
  rw [example6Hazard_apply]
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (0.6 : ℝ)) ((0.6 : ℝ) * u ^ ((0.6 : ℝ) - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu))
  have h2 : HasDerivAt (fun t : ℝ ↦ (-0.2 : ℝ) * t ^ (0.6 : ℝ))
      ((-0.2 : ℝ) * ((0.6 : ℝ) * u ^ ((0.6 : ℝ) - 1))) u := h1.const_mul (-0.2)
  have h3 := h2.exp
  convert h3 using 1
  have hexp : (0.6 : ℝ) - 1 = -0.4 := by norm_num
  rw [hexp]
  ring

private theorem example6_sub_pos {i : ℕ} (hi : i ≤ 5) {x : ℝ} (hx : x ∈ Set.Ioi (0.5 : ℝ)) :
    0 < x - example6Beta i ∧ 0 < x - example6Alpha i ∧
      x - example6Beta i ≤ x - example6Alpha i := by
  rw [Set.mem_Ioi] at hx
  rw [example6Beta_apply, example6Alpha_apply]
  have hi_le : (i : ℝ) ≤ 5 := by exact_mod_cast hi
  refine ⟨by linarith, by linarith, by linarith⟩

theorem example6SurvivalF_pos (n : ℕ) (x : ℝ) : 0 < example6SurvivalF n x := by
  rw [example6SurvivalF_apply]
  exact Finset.prod_pos fun i _ ↦ Real.exp_pos _

theorem example6SurvivalG_pos (n : ℕ) (x : ℝ) : 0 < example6SurvivalG n x := by
  rw [example6SurvivalG_apply]
  exact Finset.prod_pos fun i _ ↦ Real.exp_pos _

private theorem example6Hazard_alpha_pos {i : ℕ} (hi : i ≤ 5) {x : ℝ}
    (hx : x ∈ Set.Ioi (0.5 : ℝ)) : 0 < example6Hazard (x - example6Alpha i) := by
  rw [example6Hazard_apply]
  have hpos := (example6_sub_pos hi hx).2.1
  positivity

private theorem example6Hazard_beta_pos {i : ℕ} (hi : i ≤ 5) {x : ℝ}
    (hx : x ∈ Set.Ioi (0.5 : ℝ)) : 0 < example6Hazard (x - example6Beta i) := by
  rw [example6Hazard_apply]
  have hpos := (example6_sub_pos hi hx).1
  positivity

theorem example6DensityF_pos {n : ℕ} (hn : n ∈ Set.Icc 1 5) {x : ℝ}
    (hx : x ∈ Set.Ioi (0.5 : ℝ)) : 0 < example6DensityF n x := by
  rw [example6DensityF_apply]
  refine mul_pos ?_ (example6SurvivalF_pos n x)
  refine Finset.sum_pos (fun i hi ↦ ?_) (Finset.nonempty_Icc.mpr hn.1)
  exact example6Hazard_alpha_pos (le_trans (Finset.mem_Icc.mp hi).2 hn.2) hx

theorem example6DensityG_pos {n : ℕ} (hn : n ∈ Set.Icc 1 5) {x : ℝ}
    (hx : x ∈ Set.Ioi (0.5 : ℝ)) : 0 < example6DensityG n x := by
  rw [example6DensityG_apply]
  refine mul_pos ?_ (example6SurvivalG_pos n x)
  refine Finset.sum_pos (fun i hi ↦ ?_) (Finset.nonempty_Icc.mpr hn.1)
  exact example6Hazard_beta_pos (le_trans (Finset.mem_Icc.mp hi).2 hn.2) hx

private theorem example6Hazard_cross_le_in_index {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 5)
    {x : ℝ} (hx : x ∈ Set.Ioi (0.5 : ℝ)) :
    example6Hazard (x - example6Beta i) * example6Hazard (x - example6Alpha j) ≤
      example6Hazard (x - example6Alpha i) * example6Hazard (x - example6Beta j) := by
  have hi : i ≤ 5 := le_trans hij hj
  have hpos_i := example6_sub_pos hi hx
  have hpos_j := example6_sub_pos hj hx
  simp only [example6Hazard_apply]
  have h_mul1 :
      (x - example6Beta i) ^ (-0.4 : ℝ) * (x - example6Alpha j) ^ (-0.4 : ℝ) =
        ((x - example6Beta i) * (x - example6Alpha j)) ^ (-0.4 : ℝ) :=
    (Real.mul_rpow (le_of_lt hpos_i.1) (le_of_lt hpos_j.2.1)).symm
  have h_mul2 :
      (x - example6Alpha i) ^ (-0.4 : ℝ) * (x - example6Beta j) ^ (-0.4 : ℝ) =
        ((x - example6Alpha i) * (x - example6Beta j)) ^ (-0.4 : ℝ) :=
    (Real.mul_rpow (le_of_lt hpos_i.2.1) (le_of_lt hpos_j.1)).symm
  have h_base_le :
      (x - example6Alpha i) * (x - example6Beta j) ≤
        (x - example6Beta i) * (x - example6Alpha j) := by
    simp only [example6Alpha_apply, example6Beta_apply]
    have hij_r : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    nlinarith
  have h_rpow :
      ((x - example6Beta i) * (x - example6Alpha j)) ^ (-0.4 : ℝ) ≤
        ((x - example6Alpha i) * (x - example6Beta j)) ^ (-0.4 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hpos_i.2.1 hpos_j.1) h_base_le (by norm_num)
  calc 0.12 * (x - example6Beta i) ^ (-0.4 : ℝ) * (0.12 * (x - example6Alpha j) ^ (-0.4 : ℝ))
      = (0.12 * 0.12) * (((x - example6Beta i) * (x - example6Alpha j)) ^ (-0.4 : ℝ)) := by
        rw [← h_mul1]; ring
    _ ≤ (0.12 * 0.12) * (((x - example6Alpha i) * (x - example6Beta j)) ^ (-0.4 : ℝ)) :=
        mul_le_mul_of_nonneg_left h_rpow (by norm_num)
    _ = 0.12 * (x - example6Alpha i) ^ (-0.4 : ℝ) * (0.12 * (x - example6Beta j) ^ (-0.4 : ℝ)) := by
        rw [← h_mul2]; ring

private theorem example6Survival_alpha_le_beta {i : ℕ} (hi : i ≤ 5) {x : ℝ}
    (hx : x ∈ Set.Ioi (0.5 : ℝ)) :
    example6Survival (x - example6Alpha i) ≤ example6Survival (x - example6Beta i) := by
  have hpos := example6_sub_pos hi hx
  simp only [example6Survival_apply]
  apply Real.exp_le_exp.mpr
  have hrpow : (x - example6Beta i) ^ (0.6 : ℝ) ≤ (x - example6Alpha i) ^ (0.6 : ℝ) :=
    Real.rpow_le_rpow (le_of_lt hpos.1) hpos.2.2 (by norm_num)
  linarith

/-- **Example 6, Property 1 (Figure 2.1, `manuscript_revised__1_.tex`, line 411)**:
For every $x > 0.5$, $n \mapsto g_{1:n}(x) / f_{1:n}(x)$ is increasing (`MonotoneOn`) on
$\{1, 2, 3, 4, 5\}$. -/
theorem example6_ratio_monotone_in_n {x : ℝ} (hx : x ∈ Set.Ioi (0.5 : ℝ)) :
    MonotoneOn (fun n ↦ example6DensityG n x / example6DensityF n x) (Set.Icc 1 5) := by
  intro n₁ hn₁ n₂ hn₂ hle
  rw [div_le_div_iff₀ (example6DensityF_pos hn₁ hx) (example6DensityF_pos hn₂ hx)]
  simp only [example6DensityF_apply, example6DensityG_apply]
  have h_haz :
      (∑ i ∈ Finset.Icc 1 n₁, example6Hazard (x - example6Beta i)) *
          (∑ j ∈ Finset.Icc 1 n₂, example6Hazard (x - example6Alpha j)) ≤
        (∑ j ∈ Finset.Icc 1 n₂, example6Hazard (x - example6Beta j)) *
          (∑ i ∈ Finset.Icc 1 n₁, example6Hazard (x - example6Alpha i)) := by
    induction n₂, hle using Nat.le_induction with
    | base => linarith
    | succ k hk ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      rw [Finset.sum_Icc_succ_top hk1, Finset.sum_Icc_succ_top hk1]
      have h_ih := ih ⟨le_trans hn₁.1 hk, le_trans (Nat.le_succ k) hn₂.2⟩
      have h_step :
          (∑ i ∈ Finset.Icc 1 n₁, example6Hazard (x - example6Beta i)) *
              example6Hazard (x - example6Alpha (k + 1)) ≤
            example6Hazard (x - example6Beta (k + 1)) *
              (∑ i ∈ Finset.Icc 1 n₁, example6Hazard (x - example6Alpha i)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ k + 1 := le_trans (Finset.mem_Icc.mp hi).2 (le_trans hk (Nat.le_succ k))
        have hcross := example6Hazard_cross_le_in_index hi_le hn₂.2 hx
        linarith
      linarith
  have h_surv :
      example6SurvivalG n₁ x * example6SurvivalF n₂ x ≤
        example6SurvivalG n₂ x * example6SurvivalF n₁ x := by
    clear h_haz
    induction n₂, hle using Nat.le_induction with
    | base => linarith
    | succ k hk ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      simp only [example6SurvivalF_apply, example6SurvivalG_apply] at ih ⊢
      rw [Finset.prod_Icc_succ_top hk1, Finset.prod_Icc_succ_top hk1]
      have h_ih := ih ⟨le_trans hn₁.1 hk, le_trans (Nat.le_succ k) hn₂.2⟩
      have h_step := example6Survival_alpha_le_beta hn₂.2 hx
      have h_pos1 : 0 ≤ example6Survival (x - example6Alpha (k + 1)) :=
        le_of_lt (Real.exp_pos _)
      have h_pos2 :
          0 ≤ (∏ i ∈ Finset.Icc 1 k, example6Survival (x - example6Beta i)) *
            (∏ i ∈ Finset.Icc 1 n₁, example6Survival (x - example6Alpha i)) :=
        mul_nonneg (le_of_lt (example6SurvivalG_pos k x))
          (le_of_lt (example6SurvivalF_pos n₁ x))
      calc (∏ i ∈ Finset.Icc 1 n₁, example6Survival (x - example6Beta i)) *
            ((∏ i ∈ Finset.Icc 1 k, example6Survival (x - example6Alpha i)) *
              example6Survival (x - example6Alpha (k + 1)))
          = ((∏ i ∈ Finset.Icc 1 n₁, example6Survival (x - example6Beta i)) *
              (∏ i ∈ Finset.Icc 1 k, example6Survival (x - example6Alpha i))) *
              example6Survival (x - example6Alpha (k + 1)) := by ring
        _ ≤ ((∏ i ∈ Finset.Icc 1 k, example6Survival (x - example6Beta i)) *
              (∏ i ∈ Finset.Icc 1 n₁, example6Survival (x - example6Alpha i))) *
              example6Survival (x - example6Beta (k + 1)) :=
            mul_le_mul h_ih h_step h_pos1 h_pos2
        _ = (∏ i ∈ Finset.Icc 1 k, example6Survival (x - example6Beta i)) *
              example6Survival (x - example6Beta (k + 1)) *
              (∏ i ∈ Finset.Icc 1 n₁, example6Survival (x - example6Alpha i)) := by ring
  have h_haz_nn :
      0 ≤ (∑ i ∈ Finset.Icc 1 n₁, example6Hazard (x - example6Beta i)) *
        (∑ j ∈ Finset.Icc 1 n₂, example6Hazard (x - example6Alpha j)) :=
    mul_nonneg
      (Finset.sum_nonneg fun i hi ↦ le_of_lt
        (example6Hazard_beta_pos (le_trans (Finset.mem_Icc.mp hi).2 hn₁.2) hx))
      (Finset.sum_nonneg fun j hj ↦ le_of_lt
        (example6Hazard_alpha_pos (le_trans (Finset.mem_Icc.mp hj).2 hn₂.2) hx))
  have h_surv_nn : 0 ≤ example6SurvivalG n₂ x * example6SurvivalF n₁ x :=
    mul_nonneg (le_of_lt (example6SurvivalG_pos n₂ x)) (le_of_lt (example6SurvivalF_pos n₁ x))
  have h_prod := mul_le_mul h_haz h_surv
    (mul_nonneg (le_of_lt (example6SurvivalG_pos n₁ x)) (le_of_lt (example6SurvivalF_pos n₂ x)))
    (le_trans h_haz_nn h_haz)
  linarith

/-- **Example 6, Property 2 (Figure 2.2, `manuscript_revised__1_.tex`, lines 411–412)**:
For $1 \le n_1 \le n_2 \le 5$, $X_{1:n_1} \ge_{lr} X_{1:n_2}$ on $(0.5, \infty)$
(`LikelihoodRatioLeOn (example6DensityF n₂) (example6DensityF n₁) (Set.Ioi 0.5)`). -/
theorem example6_self_likelihoodRatioGe {n₁ n₂ : ℕ} (hn₁ : n₁ ∈ Set.Icc 1 5)
    (hn₂ : n₂ ∈ Set.Icc 1 5) (hle : n₁ ≤ n₂) :
    LikelihoodRatioLeOn (example6DensityF n₂) (example6DensityF n₁) (Set.Ioi (0.5 : ℝ)) := by
  rw [likelihoodRatioLeOn_iff]
  refine ⟨fun x hx ↦ le_of_lt (example6DensityF_pos hn₂ hx),
    fun x hx ↦ le_of_lt (example6DensityF_pos hn₁ hx), fun x₁ hx₁ x₂ hx₂ hx ↦ ?_⟩
  simp only [example6DensityF_apply]
  have h_haz :
      (∑ j ∈ Finset.Icc 1 n₂, example6Hazard (x₂ - example6Alpha j)) *
          (∑ i ∈ Finset.Icc 1 n₁, example6Hazard (x₁ - example6Alpha i)) ≤
        (∑ j ∈ Finset.Icc 1 n₂, example6Hazard (x₁ - example6Alpha j)) *
          (∑ i ∈ Finset.Icc 1 n₁, example6Hazard (x₂ - example6Alpha i)) := by
    induction n₂, hle using Nat.le_induction with
    | base => linarith
    | succ k hk ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      rw [Finset.sum_Icc_succ_top hk1, Finset.sum_Icc_succ_top hk1]
      have h_ih := ih ⟨le_trans hn₁.1 hk, le_trans (Nat.le_succ k) hn₂.2⟩
      have h_step :
          example6Hazard (x₂ - example6Alpha (k + 1)) *
              (∑ i ∈ Finset.Icc 1 n₁, example6Hazard (x₁ - example6Alpha i)) ≤
            example6Hazard (x₁ - example6Alpha (k + 1)) *
              (∑ i ∈ Finset.Icc 1 n₁, example6Hazard (x₂ - example6Alpha i)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ k + 1 := le_trans (Finset.mem_Icc.mp hi).2 (le_trans hk (Nat.le_succ k))
        have hi5 : i ≤ 5 := le_trans hi_le hn₂.2
        have hpos_i1 := (example6_sub_pos hi5 hx₁).2.1
        have hpos_i2 := (example6_sub_pos hi5 hx₂).2.1
        have hpos_k1 := (example6_sub_pos hn₂.2 hx₁).2.1
        have hpos_k2 := (example6_sub_pos hn₂.2 hx₂).2.1
        simp only [example6Hazard_apply]
        have h_mul1 :
            (x₂ - example6Alpha (k + 1)) ^ (-0.4 : ℝ) * (x₁ - example6Alpha i) ^ (-0.4 : ℝ) =
              ((x₂ - example6Alpha (k + 1)) * (x₁ - example6Alpha i)) ^ (-0.4 : ℝ) :=
          (Real.mul_rpow (le_of_lt hpos_k2) (le_of_lt hpos_i1)).symm
        have h_mul2 :
            (x₁ - example6Alpha (k + 1)) ^ (-0.4 : ℝ) * (x₂ - example6Alpha i) ^ (-0.4 : ℝ) =
              ((x₁ - example6Alpha (k + 1)) * (x₂ - example6Alpha i)) ^ (-0.4 : ℝ) :=
          (Real.mul_rpow (le_of_lt hpos_k1) (le_of_lt hpos_i2)).symm
        have h_base :
            (x₁ - example6Alpha (k + 1)) * (x₂ - example6Alpha i) ≤
              (x₂ - example6Alpha (k + 1)) * (x₁ - example6Alpha i) := by
          simp only [example6Alpha_apply]
          have hi_r : (i : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hi_le
          nlinarith
        have h_rpow :
            ((x₂ - example6Alpha (k + 1)) * (x₁ - example6Alpha i)) ^ (-0.4 : ℝ) ≤
              ((x₁ - example6Alpha (k + 1)) * (x₂ - example6Alpha i)) ^ (-0.4 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hpos_k1 hpos_i2) h_base (by norm_num)
        calc 0.12 * (x₂ - example6Alpha (k + 1)) ^ (-0.4 : ℝ) *
              (0.12 * (x₁ - example6Alpha i) ^ (-0.4 : ℝ))
            = (0.12 * 0.12) *
                (((x₂ - example6Alpha (k + 1)) * (x₁ - example6Alpha i)) ^ (-0.4 : ℝ)) := by
              rw [← h_mul1]; ring
          _ ≤ (0.12 * 0.12) *
                (((x₁ - example6Alpha (k + 1)) * (x₂ - example6Alpha i)) ^ (-0.4 : ℝ)) :=
              mul_le_mul_of_nonneg_left h_rpow (by norm_num)
          _ = 0.12 * (x₁ - example6Alpha (k + 1)) ^ (-0.4 : ℝ) *
                (0.12 * (x₂ - example6Alpha i) ^ (-0.4 : ℝ)) := by
              rw [← h_mul2]; ring
      linarith
  have h_surv :
      example6SurvivalF n₂ x₂ * example6SurvivalF n₁ x₁ ≤
        example6SurvivalF n₂ x₁ * example6SurvivalF n₁ x₂ := by
    clear h_haz
    induction n₂, hle using Nat.le_induction with
    | base => linarith
    | succ k hk ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      simp only [example6SurvivalF_apply] at ih ⊢
      rw [Finset.prod_Icc_succ_top hk1, Finset.prod_Icc_succ_top hk1]
      have h_ih := ih ⟨le_trans hn₁.1 hk, le_trans (Nat.le_succ k) hn₂.2⟩
      have h_step :
          example6Survival (x₂ - example6Alpha (k + 1)) ≤
            example6Survival (x₁ - example6Alpha (k + 1)) := by
        simp only [example6Survival_apply]
        apply Real.exp_le_exp.mpr
        have hpos1 := (example6_sub_pos hn₂.2 hx₁).2.1
        have hrpow :
            (x₁ - example6Alpha (k + 1)) ^ (0.6 : ℝ) ≤
              (x₂ - example6Alpha (k + 1)) ^ (0.6 : ℝ) :=
          Real.rpow_le_rpow (le_of_lt hpos1) (by linarith) (by norm_num)
        linarith
      have h_pos1 : 0 ≤ example6Survival (x₂ - example6Alpha (k + 1)) :=
        le_of_lt (Real.exp_pos _)
      have h_pos2 :
          0 ≤ (∏ i ∈ Finset.Icc 1 k, example6Survival (x₁ - example6Alpha i)) *
            (∏ i ∈ Finset.Icc 1 n₁, example6Survival (x₂ - example6Alpha i)) :=
        mul_nonneg (le_of_lt (example6SurvivalF_pos k x₁))
          (le_of_lt (example6SurvivalF_pos n₁ x₂))
      calc (∏ i ∈ Finset.Icc 1 k, example6Survival (x₂ - example6Alpha i)) *
            example6Survival (x₂ - example6Alpha (k + 1)) *
            (∏ i ∈ Finset.Icc 1 n₁, example6Survival (x₁ - example6Alpha i))
          = ((∏ i ∈ Finset.Icc 1 k, example6Survival (x₂ - example6Alpha i)) *
              (∏ i ∈ Finset.Icc 1 n₁, example6Survival (x₁ - example6Alpha i))) *
              example6Survival (x₂ - example6Alpha (k + 1)) := by ring
        _ ≤ ((∏ i ∈ Finset.Icc 1 k, example6Survival (x₁ - example6Alpha i)) *
              (∏ i ∈ Finset.Icc 1 n₁, example6Survival (x₂ - example6Alpha i))) *
              example6Survival (x₁ - example6Alpha (k + 1)) :=
            mul_le_mul h_ih h_step h_pos1 h_pos2
        _ = (∏ i ∈ Finset.Icc 1 k, example6Survival (x₁ - example6Alpha i)) *
              example6Survival (x₁ - example6Alpha (k + 1)) *
              (∏ i ∈ Finset.Icc 1 n₁, example6Survival (x₂ - example6Alpha i)) := by ring
  have h_haz_nn :
      0 ≤ (∑ j ∈ Finset.Icc 1 n₂, example6Hazard (x₁ - example6Alpha j)) *
        (∑ i ∈ Finset.Icc 1 n₁, example6Hazard (x₂ - example6Alpha i)) :=
    mul_nonneg
      (Finset.sum_nonneg fun j hj ↦ le_of_lt
        (example6Hazard_alpha_pos (le_trans (Finset.mem_Icc.mp hj).2 hn₂.2) hx₁))
      (Finset.sum_nonneg fun i hi ↦ le_of_lt
        (example6Hazard_alpha_pos (le_trans (Finset.mem_Icc.mp hi).2 hn₁.2) hx₂))
  have h_prod := mul_le_mul h_haz h_surv
    (mul_nonneg (le_of_lt (example6SurvivalF_pos n₂ x₂)) (le_of_lt (example6SurvivalF_pos n₁ x₁)))
    h_haz_nn
  linarith

private theorem chebyshev_sum_hazard_le (n : ℕ) (hn : n ≤ 5) {x : ℝ}
    (hx : x ∈ Set.Ioi (0.5 : ℝ)) :
    (∑ i ∈ Finset.Icc 1 n,
        example6Hazard (x - example6Alpha i) * (x - example6Alpha i)⁻¹) *
      (∑ j ∈ Finset.Icc 1 n, example6Hazard (x - example6Beta j)) ≤
    (∑ i ∈ Finset.Icc 1 n,
        example6Hazard (x - example6Beta i) * (x - example6Beta i)⁻¹) *
      (∑ j ∈ Finset.Icc 1 n, example6Hazard (x - example6Alpha j)) := by
  let S := Finset.Icc 1 n
  let u : ℕ → ℝ := fun i ↦ example6Hazard (x - example6Alpha i)
  let v : ℕ → ℝ := fun i ↦ example6Hazard (x - example6Beta i)
  let w : ℕ → ℝ := fun i ↦ (x - example6Alpha i)⁻¹
  let z : ℕ → ℝ := fun i ↦ (x - example6Beta i)⁻¹
  have h_step1 :
      (∑ i ∈ S, u i * w i) * (∑ j ∈ S, v j) ≤ (∑ i ∈ S, v i * w i) * (∑ j ∈ S, u j) := by
    have h_nonneg :
        0 ≤ ∑ i ∈ S, ∑ j ∈ S, (v i * u j - v j * u i) * (w i - w j) := by
      refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
      have hi5 : i ≤ 5 := le_trans (Finset.mem_Icc.mp hi).2 hn
      have hj5 : j ≤ 5 := le_trans (Finset.mem_Icc.mp hj).2 hn
      have hpos_i := example6_sub_pos hi5 hx
      have hpos_j := example6_sub_pos hj5 hx
      rcases le_total i j with hij | hji
      · have h_vu : v i * u j - v j * u i ≤ 0 := by
          have h1 := example6Hazard_cross_le_in_index hij hj5 hx
          dsimp [u, v]
          linarith
        have h_w : w i - w j ≤ 0 := by
          dsimp [w]
          have h_le : x - example6Alpha j ≤ x - example6Alpha i := by
            simp only [example6Alpha_apply]
            have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
            linarith
          have := (inv_le_inv₀ hpos_i.2.1 hpos_j.2.1).mpr h_le
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos h_vu h_w
      · have h_vu : 0 ≤ v i * u j - v j * u i := by
          have h1 := example6Hazard_cross_le_in_index hji hi5 hx
          dsimp [u, v]
          linarith
        have h_w : 0 ≤ w i - w j := by
          dsimp [w]
          have h_le : x - example6Alpha i ≤ x - example6Alpha j := by
            simp only [example6Alpha_apply]
            have : (j : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hji
            linarith
          have := (inv_le_inv₀ hpos_j.2.1 hpos_i.2.1).mpr h_le
          linarith
        exact mul_nonneg h_vu h_w
    have h_id :
        (∑ i ∈ S, ∑ j ∈ S, (v i * u j - v j * u i) * (w i - w j)) =
          2 * ((∑ i ∈ S, v i * w i) * (∑ j ∈ S, u j) -
            (∑ i ∈ S, u i * w i) * (∑ j ∈ S, v j)) := by
      have h_split :
          (∑ i ∈ S, ∑ j ∈ S, (v i * u j - v j * u i) * (w i - w j)) =
            (∑ i ∈ S, ∑ j ∈ S, (v i * w i * u j - u i * w i * v j)) +
              (∑ i ∈ S, ∑ j ∈ S, (v j * w j * u i - u j * w j * v i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have h_comm :
          (∑ i ∈ S, ∑ j ∈ S, (v j * w j * u i - u j * w j * v i)) =
            (∑ i ∈ S, ∑ j ∈ S, (v i * w i * u j - u i * w i * v j)) := by
        rw [Finset.sum_comm]
      have h_one :
          (∑ i ∈ S, ∑ j ∈ S, (v i * w i * u j - u i * w i * v j)) =
            (∑ i ∈ S, v i * w i) * (∑ j ∈ S, u j) -
              (∑ i ∈ S, u i * w i) * (∑ j ∈ S, v j) := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      linarith
    linarith
  have h_step2 :
      (∑ i ∈ S, v i * w i) * (∑ j ∈ S, u j) ≤ (∑ i ∈ S, v i * z i) * (∑ j ∈ S, u j) := by
    refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ ?_)
      (Finset.sum_nonneg fun j hj ↦ le_of_lt
        (example6Hazard_alpha_pos (le_trans (Finset.mem_Icc.mp hj).2 hn) hx))
    have hi5 : i ≤ 5 := le_trans (Finset.mem_Icc.mp hi).2 hn
    have hpos_i := example6_sub_pos hi5 hx
    have hwz : w i ≤ z i := (inv_le_inv₀ hpos_i.2.1 hpos_i.1).mpr hpos_i.2.2
    exact mul_le_mul_of_nonneg_left hwz (le_of_lt (example6Hazard_beta_pos hi5 hx))
  exact le_trans h_step1 h_step2

/-- **Example 6, Property 3 (Figure 2.1, `manuscript_revised__1_.tex`, line 411)**:
For each $n \in \{1, 2, 3, 4, 5\}$, $X_{1:n} \ge_{lr} Y_{1:n}$ on $(0.5, \infty)$
(`LikelihoodRatioLeOn (example6DensityG n) (example6DensityF n) (Set.Ioi 0.5)`). -/
theorem example6_component_likelihoodRatioGe {n : ℕ} (hn : n ∈ Set.Icc 1 5) :
    LikelihoodRatioLeOn (example6DensityG n) (example6DensityF n) (Set.Ioi (0.5 : ℝ)) := by
  rw [likelihoodRatioGeOn_iff_antitoneOn_div (fun x hx ↦ example6DensityF_pos hn hx)
    (fun x hx ↦ example6DensityG_pos hn hx)]
  have h_surv_anti :
      AntitoneOn (fun x ↦ example6SurvivalG n x / example6SurvivalF n x) (Set.Ioi (0.5 : ℝ)) := by
    intro x₁ hx₁ x₂ hx₂ hx
    dsimp only
    simp only [example6SurvivalF_apply, example6SurvivalG_apply, example6Survival_apply,
      ← Real.exp_sum, ← Real.exp_sub, ← Finset.sum_sub_distrib]
    apply Real.exp_le_exp.mpr
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi5 : i ≤ 5 := le_trans (Finset.mem_Icc.mp hi).2 hn.2
    let φ : ℝ → ℝ := fun x ↦
      (x - example6Alpha i) ^ (0.6 : ℝ) - (x - example6Beta i) ^ (0.6 : ℝ)
    have hφ_deriv : ∀ x ∈ Set.Ioi (0.5 : ℝ),
        HasDerivAt φ
          ((0.6 : ℝ) * (x - example6Alpha i) ^ (-0.4 : ℝ) -
            (0.6 : ℝ) * (x - example6Beta i) ^ (-0.4 : ℝ)) x := by
      intro x hx'
      have hpos := example6_sub_pos hi5 hx'
      have h1 : HasDerivAt (fun t : ℝ ↦ (t - example6Alpha i) ^ (0.6 : ℝ))
          (1 * (0.6 : ℝ) * (x - example6Alpha i) ^ ((0.6 : ℝ) - 1)) x :=
        (hasDerivAt_id x |>.sub_const (example6Alpha i)).rpow_const (Or.inl (ne_of_gt hpos.2.1))
      have h2 : HasDerivAt (fun t : ℝ ↦ (t - example6Beta i) ^ (0.6 : ℝ))
          (1 * (0.6 : ℝ) * (x - example6Beta i) ^ ((0.6 : ℝ) - 1)) x :=
        (hasDerivAt_id x |>.sub_const (example6Beta i)).rpow_const (Or.inl (ne_of_gt hpos.1))
      have hexp : (0.6 : ℝ) - 1 = -0.4 := by norm_num
      rw [hexp, one_mul] at h1 h2
      exact h1.sub h2
    have hφ_anti : AntitoneOn φ (Set.Ioi (0.5 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi (0.5 : ℝ))
        (fun x hx' ↦ (hφ_deriv x hx').continuousAt.continuousWithinAt)
        (fun x hx' ↦
          (hφ_deriv x (by rwa [interior_Ioi] at hx')).differentiableAt.differentiableWithinAt)
        fun x hx' ↦ ?_
      rw [interior_Ioi] at hx'
      rw [(hφ_deriv x hx').deriv]
      have hpos := example6_sub_pos hi5 hx'
      have hrpow :
          (x - example6Alpha i) ^ (-0.4 : ℝ) ≤ (x - example6Beta i) ^ (-0.4 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hpos.1 hpos.2.2 (by norm_num)
      linarith
    have hφ_le := hφ_anti hx₁ hx₂ hx
    dsimp [φ] at hφ_le
    linarith
  let U : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.Icc 1 n, example6Hazard (x - example6Alpha i)
  let V : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.Icc 1 n, example6Hazard (x - example6Beta i)
  have h_haz_anti : AntitoneOn (fun x ↦ V x / U x) (Set.Ioi (0.5 : ℝ)) := by
    let U' : ℝ → ℝ := fun x ↦ (-0.4 : ℝ) *
      ∑ i ∈ Finset.Icc 1 n, example6Hazard (x - example6Alpha i) * (x - example6Alpha i)⁻¹
    let V' : ℝ → ℝ := fun x ↦ (-0.4 : ℝ) *
      ∑ i ∈ Finset.Icc 1 n, example6Hazard (x - example6Beta i) * (x - example6Beta i)⁻¹
    have hU_pos : ∀ x ∈ Set.Ioi (0.5 : ℝ), 0 < U x := fun x hx ↦
      Finset.sum_pos
        (fun i hi ↦ example6Hazard_alpha_pos (le_trans (Finset.mem_Icc.mp hi).2 hn.2) hx)
        (Finset.nonempty_Icc.mpr hn.1)
    have h_deriv : ∀ x ∈ Set.Ioi (0.5 : ℝ),
        HasDerivAt (fun t ↦ V t / U t) ((V' x * U x - V x * U' x) / (U x) ^ 2) x := by
      intro x hx
      have hU_d : HasDerivAt U (U' x) x := by
        dsimp [U, U']
        rw [Finset.mul_sum]
        refine HasDerivAt.fun_sum fun i hi ↦ ?_
        have hi5 : i ≤ 5 := le_trans (Finset.mem_Icc.mp hi).2 hn.2
        have hpos := (example6_sub_pos hi5 hx).2.1
        have h1 : HasDerivAt (fun t : ℝ ↦ (t - example6Alpha i) ^ (-0.4 : ℝ))
            (1 * (-0.4 : ℝ) * (x - example6Alpha i) ^ ((-0.4 : ℝ) - 1)) x :=
          (hasDerivAt_id x |>.sub_const (example6Alpha i)).rpow_const (Or.inl (ne_of_gt hpos))
        have h2 := h1.const_mul (0.12 : ℝ)
        simp only [example6Hazard_apply]
        convert h2 using 1
        rw [Real.rpow_sub_one (ne_of_gt hpos)]
        ring
      have hV_d : HasDerivAt V (V' x) x := by
        dsimp [V, V']
        rw [Finset.mul_sum]
        refine HasDerivAt.fun_sum fun i hi ↦ ?_
        have hi5 : i ≤ 5 := le_trans (Finset.mem_Icc.mp hi).2 hn.2
        have hpos := (example6_sub_pos hi5 hx).1
        have h1 : HasDerivAt (fun t : ℝ ↦ (t - example6Beta i) ^ (-0.4 : ℝ))
            (1 * (-0.4 : ℝ) * (x - example6Beta i) ^ ((-0.4 : ℝ) - 1)) x :=
          (hasDerivAt_id x |>.sub_const (example6Beta i)).rpow_const (Or.inl (ne_of_gt hpos))
        have h2 := h1.const_mul (0.12 : ℝ)
        simp only [example6Hazard_apply]
        convert h2 using 1
        rw [Real.rpow_sub_one (ne_of_gt hpos)]
        ring
      exact hV_d.div hU_d (ne_of_gt (hU_pos x hx))
    refine antitoneOn_of_deriv_nonpos (convex_Ioi (0.5 : ℝ))
      (fun x hx' ↦ (h_deriv x hx').continuousAt.continuousWithinAt)
      (fun x hx' ↦
        (h_deriv x (by rwa [interior_Ioi] at hx')).differentiableAt.differentiableWithinAt)
      fun x hx' ↦ ?_
    rw [interior_Ioi] at hx'
    rw [(h_deriv x hx').deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg (U x))
    have h_cheb := chebyshev_sum_hazard_le n hn.2 hx'
    dsimp [U, V, U', V']
    linarith
  intro x₁ hx₁ x₂ hx₂ hx
  dsimp only
  simp only [example6DensityF_apply, example6DensityG_apply, mul_div_mul_comm]
  exact mul_le_mul (h_haz_anti hx₁ hx₂ hx) (h_surv_anti hx₁ hx₂ hx)
    (div_nonneg (le_of_lt (example6SurvivalG_pos n x₂)) (le_of_lt (example6SurvivalF_pos n x₂)))
    (div_nonneg
      (Finset.sum_nonneg fun i hi ↦ le_of_lt
        (example6Hazard_beta_pos (le_trans (Finset.mem_Icc.mp hi).2 hn.2) hx₁))
      (Finset.sum_nonneg fun i hi ↦ le_of_lt
        (example6Hazard_alpha_pos (le_trans (Finset.mem_Icc.mp hi).2 hn.2) hx₁)))

/-- Explicit finite-sum evaluation of `randomMixtureFun H example6PMF x` matching equation
(lines 420–421) of `manuscript_revised__1_.tex`. -/
theorem randomMixtureFun_example6PMF (H : ℕ → ℝ → ℝ) (x : ℝ) :
    randomMixtureFun H example6PMF x =
      H 3 x * (1 / 5) + H 4 x * (2 / 5) + H 5 x * (2 / 5) := by
  rw [randomMixtureFun_apply]
  have h_supp : ∀ n ∉ ({3, 4, 5} : Finset ℕ),
      (if 1 ≤ n then H n x * example6PMF n else 0) = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [example6PMF_apply, hn.1, hn.2.1, hn.2.2]
  rw [tsum_eq_sum h_supp]
  simp [example6PMF_apply]
  ring

private theorem summable_example6PMF (H : ℕ → ℝ → ℝ) (x : ℝ) :
    Summable (fun n : ℕ ↦ if 1 ≤ n then H n x * example6PMF n else 0) := by
  refine summable_of_ne_finset_zero (s := ({3, 4, 5} : Finset ℕ)) fun n hn ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  simp [example6PMF_apply, hn.1, hn.2.1, hn.2.2]

/-- **Example 6, Main Conclusion (Figure 2.3, `manuscript_revised__1_.tex`, lines 419–422)**:
By Theorem 3.5, the random-sample-size minimum satisfies
$X_{1:N} \ge_{lr} Y_{1:N}$ on $(0.5, \infty)$. -/
theorem example6_randomMin_likelihoodRatioGe :
    LikelihoodRatioLeOn
      (randomMixtureFun example6DensityG example6PMF)
      (randomMixtureFun example6DensityF example6PMF)
      (Set.Ioi (0.5 : ℝ)) := by
  refine theorem3_5_randomMin_likelihoodRatioGe_on_set (M := Set.Icc 1 5)
    (fun n hn ↦ mem_posNatSet.mpr hn.1)
    (fun n hn x hx ↦ example6DensityF_pos hn hx)
    (fun n hn x hx ↦ le_of_lt (example6DensityG_pos hn hx))
    (fun n _ ↦ by unfold example6PMF; split_ifs <;> norm_num)
    (fun n _ hnM ↦ by
      unfold example6PMF
      split_ifs with h3 h4 h5
      · exfalso; exact hnM ⟨by omega, by omega⟩
      · exfalso; exact hnM ⟨by omega, by omega⟩
      · exfalso; exact hnM ⟨by omega, by omega⟩
      · rfl)
    ⟨3, ⟨by omega, by omega⟩, by simp [example6PMF_apply]⟩
    (fun x _ ↦ summable_example6PMF example6DensityF x)
    (fun x _ ↦ summable_example6PMF example6DensityG x)
    (fun x hx ↦ example6_ratio_monotone_in_n hx)
    (fun n₁ hn₁ n₂ hn₂ hle ↦ example6_self_likelihoodRatioGe hn₁ hn₂ hle)
    (fun n hn ↦ example6_component_likelihoodRatioGe hn)

end Papers.arxiv_2402_09174
