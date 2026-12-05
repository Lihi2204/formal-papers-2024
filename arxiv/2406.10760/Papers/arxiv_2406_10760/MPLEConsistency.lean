module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Kuo Chen, Arnab Sen, Qiang Wu, "Joint
   parameter estimations for spin glasses", arXiv:2406.10760, https://arxiv.org/abs/2406.10760.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10760.Defs

import Papers.arxiv_2406_10760.CavityConcentration
import Papers.arxiv_2406_10760.MPLEExistence
import Papers.arxiv_2406_10760.Pseudolikelihood
import Mathlib.Analysis.Calculus.MeanValue

/-!
# $\sqrt{N}$-Consistency of the Maximum Pseudolikelihood Estimator (Section 2.3 and Theorem 1.1)

Formalization of Section 2.3 and the complete Theorem 1.1 (`thm:exs-cons`) of `arXiv:2406.10760`:

- **Lemma 2.5 (`lem:T_n_restricted_lb`)**: `exists_restricted_dispersion_ge_half`, restricting
  the empirical local-field dispersion lower bound from $\widetilde{T}_V(\beta, h \mid \sigma)
  \ge c$ to bounded local fields $I_M(\sigma) = \{i \in V : |m_i(\sigma)| \le M\}$.
- **Locally uniform Hessian curvature bound (`eq:mineig_bd2`, `eq:mineig_uni_bd`)**:
  `negHessian_quad_ge_restricted_dispersion`, bounding the quadratic form of the negative Hessian
  $H(\beta, h \mid \sigma)$ uniformly on closed Euclidean balls around $(\beta_0, h_0)$.
- **Deterministic Delta-method bound (`eq:lem1.2-2`)**:
  `mple_error_bound_of_negHessian_quad_ge` and `mple_error_bound_deterministic`, relating the
  truncated estimation error $\min(\|(\hat{\beta} - \beta_0, \hat{h} - h_0)\|_2, r)$ to the
  score norm $\sqrt{S(\beta_0, h_0 \mid \sigma)^2 + Q(\beta_0, h_0 \mid \sigma)^2}$.
- **Uniform finite-volume MPLE existence and $\sqrt{N}$-consistency bound**:
  `prob_mple_error_gt_le_of_norm_le`.
- **Theorem 1.1 (`thm:exs-cons`)**: `thm_exs_cons_joint` and `thm_exs_cons`, combining
  asymptotic existence of the unique MPLE with $\sqrt{N}$-consistency.

## Main declarations

- `Papers.arxiv_2406_10760.exists_restricted_dispersion_ge_half`
- `Papers.arxiv_2406_10760.negHessian_quad_ge_restricted_dispersion`
- `Papers.arxiv_2406_10760.mple_error_bound_of_negHessian_quad_ge`
- `Papers.arxiv_2406_10760.mple_error_bound_deterministic`
- `Papers.arxiv_2406_10760.prob_mple_error_gt_le_of_norm_le`
- `Papers.arxiv_2406_10760.thm_exs_cons_joint`
- `Papers.arxiv_2406_10760.thm_exs_cons`

## Source correspondence

In `main.tex` (`arXiv:2406.10760`):
- Section 1.2 (`\label{thm:exs-cons}`, lines 165–193): `thm_exs_cons`, `thm_exs_cons_joint`.
- Section 2.3 (`\label{lem:T_n_restricted_lb}`, lines 1104–1128):
  `exists_restricted_dispersion_ge_half`.
- Section 2.3 (`\label{eq:mineig_bd2}`, lines 1150–1178):
  `negHessian_quad_ge_restricted_dispersion`.
- Section 2.3 (`\label{eq:lem1.2-2}`, lines 1180–1226):
  `mple_error_bound_of_negHessian_quad_ge`, `mple_error_bound_deterministic`,
  `prob_mple_error_gt_le_of_norm_le`, `thm_exs_cons`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2406_10760

/-! ### 1. Lemma 2.5: Restricted Local-Field Dispersion Lower Bound -/

section Lemma25

private lemma cosh_le_cosh_of_abs_le {x y : ℝ} (hxy : |x| ≤ y) :
    Real.cosh x ≤ Real.cosh y := by
  have ha : 0 ≤ |x| := abs_nonneg x
  rw [← Real.cosh_abs x, Real.cosh_eq, Real.cosh_eq]
  have hdiff : (Real.exp y + Real.exp (-y)) - (Real.exp |x| + Real.exp (-|x|)) =
      (Real.exp y - Real.exp |x|) * (1 - Real.exp (-(y + |x|))) := by
    rw [mul_sub, mul_one, sub_mul, ← Real.exp_add, ← Real.exp_add]
    have h1 : y + -(y + |x|) = -|x| := by ring
    have h2 : |x| + -(y + |x|) = -y := by ring
    rw [h1, h2]
    ring
  have h1 : 0 ≤ Real.exp y - Real.exp |x| := sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)
  have h2 : 0 ≤ 1 - Real.exp (-(y + |x|)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h3 : 0 ≤ (Real.exp y - Real.exp |x|) * (1 - Real.exp (-(y + |x|))) := mul_nonneg h1 h2
  linarith

private lemma inv_cosh_sq_le_of_abs_le {x y : ℝ} (hxy : |x| ≤ y) :
    (Real.cosh y)⁻¹ ^ 2 ≤ (Real.cosh x)⁻¹ ^ 2 :=
  pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos _).le)
    (inv_anti₀ (Real.cosh_pos x) (cosh_le_cosh_of_abs_le hxy)) 2

private lemma unweightedTN_le_two_mul_norm_sq {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (σ : V → Bool) :
    unweightedTN J σ ≤ 2 * ‖J‖ ^ 2 := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [unweightedTN_def]; simp [Fintype.card_eq_zero]
  · set N : ℝ := (Fintype.card V : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    set m := localField J σ; set mbar := localFieldMean J σ
    have hsum_m : (∑ i : V, m i) = N * mbar := by
      simp only [mbar, localFieldMean_def, m, N]; field_simp [hN_pos.ne']
    have hdev : ∑ i : V, (m i - mbar) ^ 2 ≤ ∑ i : V, m i ^ 2 := by
      have h1 : (∑ i : V, (m i - mbar) ^ 2) = (∑ i : V, m i ^ 2) - N * mbar ^ 2 := by
        have ht : ∀ i : V, (m i - mbar) ^ 2 = m i ^ 2 - 2 * mbar * m i + mbar ^ 2 := fun _ ↦ by ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_m]; dsimp only [N]; ring
      nlinarith [sq_nonneg mbar]
    rw [unweightedTN_eq_two_div_sum_sq_sub_mean]
    calc (2 / N) * ∑ i : V, (m i - mbar) ^ 2
        ≤ (2 / N) * (N * ‖J‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_trans hdev (sum_localField_sq_le J σ)) (by positivity)
      _ = 2 * ‖J‖ ^ 2 := by field_simp [hN_pos.ne']

/-- **Lemma 2.5 (`lem:T_n_restricted_lb`)**: For any $\beta > 0$, $h \in \mathbb{R}$, $M_J \in
\mathbb{R}$, and $c > 0$, there exists $M > 0$ depending only on $\beta, h, M_J, c$ such that for
every finite vertex type $V$, coupling matrix $J$ with $\|J\| \le M_J$, and spin configuration
$\sigma$ with $\widetilde{T}_V(\beta, h \mid \sigma) \ge c$, the unweighted empirical dispersion
restricted to $I_M(\sigma) = \{i \in V : |m_i(\sigma)| \le M\}$ is at least $c / 2$. -/
theorem exists_restricted_dispersion_ge_half {β h M_J c : ℝ}
    (hβ : 0 < β) (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}
        (_hJnorm : ‖J‖ ≤ M_J) (σ : V → Bool),
        c ≤ tildeTN J σ β h →
        c / 2 ≤ (1 / (Fintype.card V : ℝ) ^ 2) *
          ∑ i ∈ Finset.univ.filter (fun i : V ↦ |localField J σ i| ≤ M),
            ∑ j ∈ Finset.univ.filter (fun j : V ↦ |localField J σ j| ≤ M),
              (localField J σ i - localField J σ j) ^ 2 := by
  let u : ℝ := max 1 (Real.log (16 * M_J ^ 2 / c + 1))
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let M : ℝ := (u + |h|) / β
  have hM_pos : 0 < M := div_pos (by linarith [abs_nonneg h]) hβ
  have hβM : β * M - |h| = u := by dsimp only [M]; field_simp [hβ.ne']; ring
  have htail_const : 2 * (Real.cosh (β * M - |h|))⁻¹ ^ 2 * M_J ^ 2 ≤ c / 2 := by
    rw [hβM]
    have hexp_ge : 16 * M_J ^ 2 / c ≤ Real.exp u := by
      have h1 : 16 * M_J ^ 2 / c + 1 ≤ Real.exp u := by
        rw [← Real.exp_log (by positivity : 0 < 16 * M_J ^ 2 / c + 1)]
        exact Real.exp_le_exp.mpr (le_max_right _ _)
      linarith
    have hexp_le_sq : Real.exp u ≤ (Real.exp u) ^ 2 := by
      nlinarith [Real.one_le_exp hu_pos.le, Real.exp_pos u]
    have hsq_le : (Real.exp u) ^ 2 ≤ 4 * (Real.cosh u) ^ 2 := by
      have h1 : Real.exp u ≤ 2 * Real.cosh u := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-u)]
      linarith [pow_le_pow_left₀ (Real.exp_pos u).le h1 2]
    have h16 : 16 * M_J ^ 2 ≤ c * (4 * (Real.cosh u) ^ 2) := by
      have h1 : 16 * M_J ^ 2 ≤ Real.exp u * c := (div_le_iff₀ hc).mp hexp_ge
      nlinarith
    have hcosh_sq_pos : 0 < (Real.cosh u) ^ 2 := sq_pos_of_pos (Real.cosh_pos u)
    rw [inv_pow, mul_comm (2 : ℝ), mul_assoc, ← div_eq_inv_mul, div_le_iff₀ hcosh_sq_pos]
    linarith
  refine ⟨M, hM_pos, fun {V} _ _ {J} hJnorm σ hT ↦ ?_⟩
  set N : ℝ := (Fintype.card V : ℝ)
  set I_M : Finset V := Finset.univ.filter fun i : V ↦ |localField J σ i| ≤ M
  have hsech_out : ∀ i : V, M < |localField J σ i| →
      sechSq J σ β h i ≤ (Real.cosh (β * M - |h|))⁻¹ ^ 2 := fun i hi ↦ by
    rw [sechSq_apply]
    have htri : β * M - |h| ≤ |β * localField J σ i + h| := by
      have h1 := abs_sub_abs_le_abs_sub (β * localField J σ i) (-h)
      rw [abs_mul, abs_of_pos hβ, abs_neg, sub_neg_eq_add] at h1; nlinarith
    have habs : abs (β * M - |h|) ≤ |β * localField J σ i + h| := by
      rwa [abs_of_nonneg (by linarith)]
    have hle := inv_cosh_sq_le_of_abs_le (x := β * M - |h|) (y := |β * localField J σ i + h|) habs
    rwa [Real.cosh_abs] at hle
  have hpt : ∀ i j : V,
      sechSq J σ β h i * sechSq J σ β h j * (localField J σ i - localField J σ j) ^ 2 ≤
        (if i ∈ I_M ∧ j ∈ I_M then (localField J σ i - localField J σ j) ^ 2 else 0) +
          (Real.cosh (β * M - |h|))⁻¹ ^ 2 * (localField J σ i - localField J σ j) ^ 2 := by
    intro i j
    by_cases hij : i ∈ I_M ∧ j ∈ I_M
    · simp only [hij, and_self, ↓reduceIte]
      have hprod : sechSq J σ β h i * sechSq J σ β h j ≤ 1 := by
        nlinarith [sechSq_le_one J σ β h i, sechSq_le_one J σ β h j,
          (sechSq_pos J σ β h i).le, (sechSq_pos J σ β h j).le]
      nlinarith [sq_nonneg (localField J σ i - localField J σ j),
        sq_nonneg (Real.cosh (β * M - |h|))⁻¹]
    · simp only [hij, ↓reduceIte, zero_add]
      have hout : M < |localField J σ i| ∨ M < |localField J σ j| := by
        by_contra hall; push Not at hall
        exact hij ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall.2⟩⟩
      have hprod : sechSq J σ β h i * sechSq J σ β h j ≤ (Real.cosh (β * M - |h|))⁻¹ ^ 2 := by
        rcases hout with hi | hj
        · nlinarith [hsech_out i hi, sechSq_le_one J σ β h j,
            (sechSq_pos J σ β h j).le, (sechSq_pos J σ β h i).le]
        · nlinarith [hsech_out j hj, sechSq_le_one J σ β h i,
            (sechSq_pos J σ β h i).le, (sechSq_pos J σ β h j).le]
      exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
  have hsum_ite :
      (∑ i : V, ∑ j : V,
        if i ∈ I_M ∧ j ∈ I_M then (localField J σ i - localField J σ j) ^ 2 else 0) =
      ∑ i ∈ I_M, ∑ j ∈ I_M, (localField J σ i - localField J σ j) ^ 2 := by
    calc (∑ i : V, ∑ j : V,
            if i ∈ I_M ∧ j ∈ I_M then (localField J σ i - localField J σ j) ^ 2 else 0)
        = ∑ i : V, if i ∈ I_M then
            ∑ j ∈ I_M, (localField J σ i - localField J σ j) ^ 2 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi : i ∈ I_M <;> simp [hi, Finset.sum_ite_mem]
      _ = ∑ i ∈ I_M, ∑ j ∈ I_M, (localField J σ i - localField J σ j) ^ 2 := by
          simp [Finset.sum_ite_mem]
  have hT_le : tildeTN J σ β h ≤
      (1 / N ^ 2) * (∑ i ∈ I_M, ∑ j ∈ I_M, (localField J σ i - localField J σ j) ^ 2) +
        (Real.cosh (β * M - |h|))⁻¹ ^ 2 * unweightedTN J σ := by
    rw [tildeTN_def, unweightedTN_def]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hpt i j
    simp only [Finset.sum_add_distrib, hsum_ite, ← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / N ^ 2)
    linarith
  have hunw : unweightedTN J σ ≤ 2 * M_J ^ 2 := by
    linarith [unweightedTN_le_two_mul_norm_sq J σ,
      pow_le_pow_left₀ (norm_nonneg J) hJnorm 2]
  have hrem : (Real.cosh (β * M - |h|))⁻¹ ^ 2 * unweightedTN J σ ≤ c / 2 :=
    le_trans (mul_le_mul_of_nonneg_left hunw (sq_nonneg _)) (by linarith)
  linarith

end Lemma25

/-! ### 2. Locally Uniform Negative-Hessian Curvature Bound -/

section HessianCurvature

/-- Locally uniform minimum-eigenvalue / quadratic-form lower bound for the negative Hessian
$H(\beta, h \mid \sigma)$ (`eq:mineig_bd2`, `eq:mineig_uni_bd`, lines 1150–1178): on any nonempty
finite vertex set $V$ with $\|J\| \le M_J$, for every $M \in \mathbb{R}$, $r \ge 0$, every
$(\beta, h)$ in the closed Euclidean ball of radius $r$ around $(\beta_0, h_0)$, and every
$(u, v) \in \mathbb{R}^2$, the quadratic form $(u, v) H(\beta, h \mid \sigma) (u, v)^T$ is bounded
below by $\frac{\eta}{|V|} \bigl(\sum_{i, j \in I_M(\sigma)} (m_i - m_j)^2\bigr) (u^2 + v^2)$
with $\eta = \mathrm{sech}^4((|\beta_0| + r) M + |h_0| + r) / (2(1 + M_J^2))$. -/
theorem negHessian_quad_ge_restricted_dispersion {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {J : Matrix V V ℝ} {M_J : ℝ} (hJnorm : ‖J‖ ≤ M_J) (σ : V → Bool)
    {β₀ h₀ β h M r : ℝ} (hr : 0 ≤ r)
    (hball : (β - β₀) ^ 2 + (h - h₀) ^ 2 ≤ r ^ 2) (u v : ℝ) :
    (((Real.cosh ((|β₀| + r) * M + |h₀| + r))⁻¹ ^ 4 / (2 * (1 + M_J ^ 2))) /
        (Fintype.card V : ℝ)) *
      (∑ i ∈ Finset.univ.filter (fun i : V ↦ |localField J σ i| ≤ M),
        ∑ j ∈ Finset.univ.filter (fun j : V ↦ |localField J σ j| ≤ M),
          (localField J σ i - localField J σ j) ^ 2) *
      (u ^ 2 + v ^ 2) ≤
    u ^ 2 * negHessian J σ β h 0 0 +
      2 * u * v * negHessian J σ β h 0 1 +
      v ^ 2 * negHessian J σ β h 1 1 := by
  set N : ℝ := (Fintype.card V : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set I_M : Finset V := Finset.univ.filter fun i : V ↦ |localField J σ i| ≤ M
  set R : ℝ := (|β₀| + r) * M + |h₀| + r
  have hβ_abs : |β| ≤ |β₀| + r := by
    have h1 : |β - β₀| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (h - h₀)]) hr
    linarith [abs_sub_abs_le_abs_sub β β₀]
  have hh_abs : |h| ≤ |h₀| + r := by
    have h1 : |h - h₀| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (β - β₀)]) hr
    linarith [abs_sub_abs_le_abs_sub h h₀]
  have hsech_lb : ∀ i ∈ I_M, (Real.cosh R)⁻¹ ^ 2 ≤ sechSq J σ β h i := fun i hi ↦ by
    rw [sechSq_apply]
    have hmi : |localField J σ i| ≤ M := (Finset.mem_filter.mp hi).2
    have harg : |β * localField J σ i + h| ≤ R := by
      have hm := mul_le_mul hβ_abs hmi (abs_nonneg _) (by linarith [abs_nonneg β₀])
      have ht := abs_add_le (β * localField J σ i) h; rw [abs_mul] at ht
      dsimp only [R]; linarith
    exact inv_cosh_sq_le_of_abs_le harg
  have hdet_lb : (1 / 2 : ℝ) * (Real.cosh R)⁻¹ ^ 4 *
      (∑ i ∈ I_M, ∑ j ∈ I_M, (localField J σ i - localField J σ j) ^ 2) ≤
      (negHessian J σ β h).det := by
    rw [det_negHessian_eq, tildeTN_def]
    have hcancel : (N ^ 2 / 2) * ((1 / N ^ 2) *
        ∑ i : V, ∑ j : V, sechSq J σ β h i * sechSq J σ β h j *
          (localField J σ i - localField J σ j) ^ 2) =
        (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          sechSq J σ β h i * sechSq J σ β h j * (localField J σ i - localField J σ j) ^ 2 := by
      field_simp [hN_pos.ne']
    rw [hcancel, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnn : ∀ i j : V, 0 ≤ sechSq J σ β h i * sechSq J σ β h j *
        (localField J σ i - localField J σ j) ^ 2 := fun i j ↦
      mul_nonneg (mul_nonneg (sechSq_pos J σ β h i).le (sechSq_pos J σ β h j).le) (sq_nonneg _)
    calc (Real.cosh R)⁻¹ ^ 4 * ∑ i ∈ I_M, ∑ j ∈ I_M, (localField J σ i - localField J σ j) ^ 2
        = ∑ i ∈ I_M, ∑ j ∈ I_M, ((Real.cosh R)⁻¹ ^ 2 * (Real.cosh R)⁻¹ ^ 2) *
            (localField J σ i - localField J σ j) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ i ∈ I_M, ∑ j ∈ I_M,
            sechSq J σ β h i * sechSq J σ β h j * (localField J σ i - localField J σ j) ^ 2 :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hsech_lb i hi) (hsech_lb j hj) (sq_nonneg _) (sechSq_pos J σ β h i).le)
              (sq_nonneg _)
      _ ≤ ∑ i : V, ∑ j : V,
            sechSq J σ β h i * sechSq J σ β h j * (localField J σ i - localField J σ j) ^ 2 :=
          le_trans (Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I_M) fun j _ _ ↦ hnn i j)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I_M) fun i _ _ ↦
              Finset.sum_nonneg fun j _ ↦ hnn i j)
  have htr_pos : 0 < Matrix.trace (negHessian J σ β h) := by
    rw [Matrix.trace_fin_two, negHessian_zero_zero, negHessian_one_one]
    have h00 : 0 ≤ ∑ i : V, localField J σ i ^ 2 * sechSq J σ β h i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sechSq_pos J σ β h i).le
    have h11 : 0 < ∑ i : V, sechSq J σ β h i :=
      Finset.sum_pos (fun i _ ↦ sechSq_pos J σ β h i) Finset.univ_nonempty
    linarith
  have htr_le : Matrix.trace (negHessian J σ β h) ≤ N * (1 + M_J ^ 2) := by
    rw [Matrix.trace_fin_two, negHessian_zero_zero, negHessian_one_one]
    have h00 : ∑ i : V, localField J σ i ^ 2 * sechSq J σ β h i ≤ N * M_J ^ 2 := by
      calc ∑ i : V, localField J σ i ^ 2 * sechSq J σ β h i
          ≤ ∑ i : V, localField J σ i ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            nlinarith [sechSq_le_one J σ β h i, sq_nonneg (localField J σ i)]
        _ ≤ N * ‖J‖ ^ 2 := sum_localField_sq_le J σ
        _ ≤ N * M_J ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg J) hJnorm 2) hN_pos.le
    have h11 : ∑ i : V, sechSq J σ β h i ≤ N := by
      calc ∑ i : V, sechSq J σ β h i
          ≤ ∑ _ : V, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ sechSq_le_one J σ β h i
        _ = N := by simp [N]
    linarith
  have hratio : (((Real.cosh R)⁻¹ ^ 4 / (2 * (1 + M_J ^ 2))) / N) *
      (∑ i ∈ I_M, ∑ j ∈ I_M, (localField J σ i - localField J σ j) ^ 2) ≤
      (negHessian J σ β h).det / Matrix.trace (negHessian J σ β h) := by
    have hsum_nn : 0 ≤ ∑ i ∈ I_M, ∑ j ∈ I_M, (localField J σ i - localField J σ j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hdet_nn : 0 ≤ (negHessian J σ β h).det := le_trans (by positivity) hdet_lb
    have hlhs : (((Real.cosh R)⁻¹ ^ 4 / (2 * (1 + M_J ^ 2))) / N) *
          (∑ i ∈ I_M, ∑ j ∈ I_M, (localField J σ i - localField J σ j) ^ 2) =
        ((1 / 2 : ℝ) * (Real.cosh R)⁻¹ ^ 4 *
          (∑ i ∈ I_M, ∑ j ∈ I_M, (localField J σ i - localField J σ j) ^ 2)) /
          (N * (1 + M_J ^ 2)) := by
      have hden : 1 + M_J ^ 2 ≠ 0 := by positivity
      field_simp [hN_pos.ne', hden]
    rw [hlhs]; exact div_le_div₀ hdet_nn hdet_lb htr_pos htr_le
  exact le_trans (mul_le_mul_of_nonneg_right hratio (by positivity : 0 ≤ u ^ 2 + v ^ 2))
    (negHessian_quad_ge_det_div_trace J σ β h u v)

end HessianCurvature

/-! ### 3. Deterministic Delta-Method Error Bound -/

section DeterministicDeltaMethod

/-- General deterministic Delta-method bound (`eq:lem1.2-2`, lines 1180–1226): if $p =
(\hat{\beta}, \hat{h})$ solves $(S, Q) = (0, 0)$ and the negative Hessian quadratic form is
uniformly bounded below by $\alpha (u^2 + v^2)$ on the closed Euclidean ball of radius $r > 0$
around $(\beta_0, h_0)$, then
$$\min\bigl(\|(\hat{\beta} - \beta_0, \hat{h} - h_0)\|_2,\, r\bigr) \cdot \alpha \le
\sqrt{S(\beta_0, h_0 \mid \sigma)^2 + Q(\beta_0, h_0 \mid \sigma)^2}.$$ -/
theorem mple_error_bound_of_negHessian_quad_ge {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (σ : V → Bool) {β₀ h₀ r α : ℝ} (hr : 0 < r)
    {p : ℝ × ℝ} (hS : scoreBeta J σ p.1 p.2 = 0) (hQ : scoreField J σ p.1 p.2 = 0)
    (hquad : ∀ β h : ℝ, (β - β₀) ^ 2 + (h - h₀) ^ 2 ≤ r ^ 2 → ∀ u v : ℝ,
      α * (u ^ 2 + v ^ 2) ≤
        u ^ 2 * negHessian J σ β h 0 0 +
          2 * u * v * negHessian J σ β h 0 1 +
          v ^ 2 * negHessian J σ β h 1 1) :
    min (Real.sqrt ((p.1 - β₀) ^ 2 + (p.2 - h₀) ^ 2)) r * α ≤
      Real.sqrt (scoreBeta J σ β₀ h₀ ^ 2 + scoreField J σ β₀ h₀ ^ 2) := by
  set u : ℝ := p.1 - β₀
  set v : ℝ := p.2 - h₀
  set Y : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (u ^ 2 + v ^ 2)) with hY0 | hY_pos
  · have hY0' : Y = 0 := hY0.symm
    rw [hY0', min_eq_left hr.le, zero_mul]; exact Real.sqrt_nonneg _
  · have hY_sq : Y ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
    let t₀ : ℝ := min 1 (r / Y)
    have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (div_pos hr hY_pos)
    have ht₀_le_one : t₀ ≤ 1 := min_le_left _ _
    have ht₀_mul : t₀ * Y = min Y r := by
      dsimp only [t₀]
      rw [min_mul_of_nonneg _ _ hY_pos.le, one_mul, div_mul_cancel₀ _ hY_pos.ne']
    have ht₀_Y_le : t₀ * Y ≤ r := by rw [ht₀_mul]; exact min_le_right _ _
    let g : ℝ → ℝ := fun t ↦
      -(u * scoreBeta J σ (β₀ + t * u) (h₀ + t * v) +
        v * scoreField J σ (β₀ + t * u) (h₀ + t * v))
    let g' : ℝ → ℝ := fun t ↦
      u ^ 2 * negHessian J σ (β₀ + t * u) (h₀ + t * v) 0 0 +
        2 * u * v * negHessian J σ (β₀ + t * u) (h₀ + t * v) 0 1 +
        v ^ 2 * negHessian J σ (β₀ + t * u) (h₀ + t * v) 1 1
    have hg_d : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦
      ((hasDerivAt_score_line J σ β₀ h₀ u v t).neg).congr_deriv (neg_neg _)
    have hg_cont : Continuous g := Differentiable.continuous fun t ↦ (hg_d t).differentiableAt
    have hg'_nn : ∀ t : ℝ, 0 ≤ g' t := fun t ↦ by
      dsimp only [g']
      rw [negHessian_quad_eq_sum_sq]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sechSq_pos _ _ _ _ _).le (sq_nonneg _)
    have hstep1 : t₀ * (α * Y ^ 2) ≤ g t₀ - g 0 := by
      obtain ⟨c₁, hc₁, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht₀_pos hg_cont.continuousOn
        fun t _ ↦ hg_d t
      have hball_c₁ : ((β₀ + c₁ * u) - β₀) ^ 2 + ((h₀ + c₁ * v) - h₀) ^ 2 ≤ r ^ 2 := by
        have hrew : ((β₀ + c₁ * u) - β₀) ^ 2 + ((h₀ + c₁ * v) - h₀) ^ 2 = (c₁ * Y) ^ 2 := by
          rw [add_sub_cancel_left, add_sub_cancel_left, mul_pow, mul_pow, ← mul_add, ← hY_sq]
          ring
        rw [hrew]
        exact pow_le_pow_left₀ (mul_nonneg hc₁.1.le hY_pos.le)
          (le_trans (mul_le_mul_of_nonneg_right hc₁.2.le hY_pos.le) ht₀_Y_le) 2
      have hgc₁ : α * Y ^ 2 ≤ g' c₁ := by
        rw [hY_sq]; exact hquad (β₀ + c₁ * u) (h₀ + c₁ * v) hball_c₁ u v
      have hdiv : (g t₀ - g 0) / t₀ = g' c₁ := by simpa [sub_zero] using hslope.symm
      rw [← hdiv, le_div_iff₀ ht₀_pos] at hgc₁
      linarith
    have hstep2 : 0 ≤ g 1 - g t₀ := by
      rcases eq_or_lt_of_le ht₀_le_one with ht1 | ht1
      · rw [ht1, sub_self]
      · obtain ⟨c₂, _, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht1 hg_cont.continuousOn
          fun t _ ↦ hg_d t
        have h1 : 0 ≤ (g 1 - g t₀) / (1 - t₀) := by rw [← hslope]; exact hg'_nn c₂
        exact (div_nonneg_iff.mp h1).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    have hg1 : g 1 = 0 := by
      have hp1 : β₀ + 1 * u = p.1 := by dsimp only [u]; ring
      have hp2 : h₀ + 1 * v = p.2 := by dsimp only [v]; ring
      dsimp only [g]; rw [hp1, hp2, hS, hQ]; ring
    have hg0 : g 0 = -(u * scoreBeta J σ β₀ h₀ + v * scoreField J σ β₀ h₀) := by simp [g]
    have hcs : u * scoreBeta J σ β₀ h₀ + v * scoreField J σ β₀ h₀ ≤
        Y * Real.sqrt (scoreBeta J σ β₀ h₀ ^ 2 + scoreField J σ β₀ h₀ ^ 2) := by
      set S₀ := scoreBeta J σ β₀ h₀
      set Q₀ := scoreField J σ β₀ h₀
      have hsq : (u * S₀ + v * Q₀) ^ 2 ≤ (Y * Real.sqrt (S₀ ^ 2 + Q₀ ^ 2)) ^ 2 := by
        rw [mul_pow, hY_sq, Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (u * Q₀ - v * S₀)]
      exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq hsq (by positivity))
    have hcomb : (min Y r * α) * Y ≤
        Real.sqrt (scoreBeta J σ β₀ h₀ ^ 2 + scoreField J σ β₀ h₀ ^ 2) * Y := by
      have hmul : (min Y r * α) * Y = t₀ * (α * Y ^ 2) := by rw [← ht₀_mul]; ring
      rw [hmul]
      linarith [hg1, hg0]
    exact le_of_mul_le_mul_right hcomb hY_pos

/-- Deterministic Delta-method bound specialized to the restricted local-field dispersion
`I_M(σ) = {i ∈ V : |m_i(σ)| ≤ M}` (`eq:lem1.2-2`, lines 1180–1226). -/
theorem mple_error_bound_deterministic {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {J : Matrix V V ℝ} {M_J : ℝ} (hJnorm : ‖J‖ ≤ M_J) (σ : V → Bool)
    {β₀ h₀ M r c : ℝ} (hr : 0 < r)
    {p : ℝ × ℝ} (hS : scoreBeta J σ p.1 p.2 = 0) (hQ : scoreField J σ p.1 p.2 = 0)
    (hdisp : c / 2 ≤ (1 / (Fintype.card V : ℝ) ^ 2) *
      ∑ i ∈ Finset.univ.filter (fun i : V ↦ |localField J σ i| ≤ M),
        ∑ j ∈ Finset.univ.filter (fun j : V ↦ |localField J σ j| ≤ M),
          (localField J σ i - localField J σ j) ^ 2) :
    min (Real.sqrt ((p.1 - β₀) ^ 2 + (p.2 - h₀) ^ 2)) r *
      (((Real.cosh ((|β₀| + r) * M + |h₀| + r))⁻¹ ^ 4 / (2 * (1 + M_J ^ 2))) * (c / 2) *
        (Fintype.card V : ℝ)) ≤
      Real.sqrt (scoreBeta J σ β₀ h₀ ^ 2 + scoreField J σ β₀ h₀ ^ 2) := by
  set N : ℝ := (Fintype.card V : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set η : ℝ := (Real.cosh ((|β₀| + r) * M + |h₀| + r))⁻¹ ^ 4 / (2 * (1 + M_J ^ 2))
  have hη_nn : 0 ≤ η := by dsimp only [η]; positivity
  refine mple_error_bound_of_negHessian_quad_ge J σ hr hS hQ fun β h hball u v ↦ ?_
  have hcurv := negHessian_quad_ge_restricted_dispersion (M := M) hJnorm σ hr.le hball u v
  have hsum_lb : (c / 2) * N ^ 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i : V ↦ |localField J σ i| ≤ M),
        ∑ j ∈ Finset.univ.filter (fun j : V ↦ |localField J σ j| ≤ M),
          (localField J σ i - localField J σ j) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdisp (sq_nonneg N)
    have hcancel : N ^ 2 * (1 / N ^ 2) = 1 := by field_simp [hN_pos.ne']
    rw [← mul_assoc, hcancel, one_mul] at hmul; linarith
  have hcoef : η * (c / 2) * N ≤
      (η / N) * ∑ i ∈ Finset.univ.filter (fun i : V ↦ |localField J σ i| ≤ M),
        ∑ j ∈ Finset.univ.filter (fun j : V ↦ |localField J σ j| ≤ M),
          (localField J σ i - localField J σ j) ^ 2 := by
    have heq : η * (c / 2) * N = (η / N) * ((c / 2) * N ^ 2) := by field_simp [hN_pos.ne']
    rw [heq]; exact mul_le_mul_of_nonneg_left hsum_lb (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ u ^ 2 + v ^ 2)) hcurv

end DeterministicDeltaMethod

/-! ### 4. Uniform Finite-$N$ Existence + $\sqrt{N}$-Consistency Bound and Theorem 1.1 -/

section Theorem11

/-- **Uniform finite-volume MPLE existence and $\sqrt{N}$-consistency tail bound** (Section 2.3):
for any $\beta_0 > 0$, $h_0 \in \mathbb{R}$, $M_J \ge 0$, and $c > 0$, there exists a constant
$A_{\mathrm{cons}} > 0$ depending only on $\beta_0, h_0, M_J, c$ such that for every nonempty
finite vertex type $V$, every symmetric zero-diagonal coupling $J$ with $\|J\| \le M_J$, and every
$L \in (0, \sqrt{|V|})$,
$$P_{\beta_0, h_0}\!\left(\neg \exists p,\ \mathrm{IsMPLE}(J, \sigma, p) \;\lor\;
\|(\hat{\beta}(\sigma) - \beta_0, \hat{h}(\sigma) - h_0)\|_2 > \frac{L}{\sqrt{|V|}}\right)
\le 2\, P_{\beta_0, h_0}(\widetilde{T}_V < c) + \frac{A_{\mathrm{cons}}}{|V|} +
\frac{A_{\mathrm{cons}}}{L^2}.$$ -/
theorem prob_mple_error_gt_le_of_norm_le {β₀ h₀ M_J c : ℝ}
    (hβ₀ : 0 < β₀) (hM : 0 ≤ M_J) (hc : 0 < c) :
    ∃ A_cons : ℝ, 0 < A_cons ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {J : Matrix V V ℝ}
        (_hJsymm : J.IsSymm) (_hJdiag : ∀ k, J k k = 0) (_hJnorm : ‖J‖ ≤ M_J)
        {L : ℝ} (_hL_pos : 0 < L) (_hL_lt : L < Real.sqrt (Fintype.card V : ℝ)),
        (spinGlassGibbsMeasure J β₀ h₀).real
            {σ | ¬ (∃ p : ℝ × ℝ, IsMPLE J σ p) ∨
              L / Real.sqrt (Fintype.card V : ℝ) <
                Real.sqrt (((mple J σ).1 - β₀) ^ 2 + ((mple J σ).2 - h₀) ^ 2)} ≤
          2 * (spinGlassGibbsMeasure J β₀ h₀).real {σ | tildeTN J σ β₀ h₀ < c} +
            A_cons / (Fintype.card V : ℝ) + A_cons / L ^ 2 := by
  obtain ⟨M, _, hM_disp⟩ := exists_restricted_dispersion_ge_half (h := h₀) (M_J := M_J) hβ₀ hc
  obtain ⟨C_ex, hC_ex_pos, hEx_bd⟩ := prob_not_exists_isMPLE_le_of_norm_le (h₀ := h₀) hβ₀ hM hc
  obtain ⟨C_S, hC_S_pos, hS_bd⟩ := spinGlassExpect_scoreBeta_sq_le hβ₀ hM
  obtain ⟨C_Q, hC_Q_pos, hQ_bd⟩ := spinGlassExpect_scoreField_sq_le hβ₀ hM
  let η : ℝ := (Real.cosh ((|β₀| + 1) * M + |h₀| + 1))⁻¹ ^ 4 / (2 * (1 + M_J ^ 2))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  let κ : ℝ := η * (c / 2)
  have hκ_pos : 0 < κ := by dsimp only [κ]; positivity
  let C_sc : ℝ := (C_S + C_Q) / κ ^ 2
  have hC_sc_pos : 0 < C_sc := by dsimp only [C_sc]; positivity
  let A_cons : ℝ := max C_ex C_sc
  have hA_pos : 0 < A_cons := lt_of_lt_of_le hC_ex_pos (le_max_left _ _)
  refine ⟨A_cons, hA_pos, fun {V} _ _ _ {J} hJsymm hJdiag hJnorm {L} hL_pos hL_lt ↦ ?_⟩
  set N : ℝ := (Fintype.card V : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  set μ := spinGlassGibbsMeasure J β₀ h₀
  set E₁ : Set (V → Bool) := {σ | ¬ ∃ p : ℝ × ℝ, IsMPLE J σ p}
  set E₂ : Set (V → Bool) := {σ | tildeTN J σ β₀ h₀ < c}
  set E₃ : Set (V → Bool) :=
    {σ | (κ * L) ^ 2 * N < scoreBeta J σ β₀ h₀ ^ 2 + scoreField J σ β₀ h₀ ^ 2}
  have hsub : {σ : V → Bool | ¬ (∃ p : ℝ × ℝ, IsMPLE J σ p) ∨
        L / Real.sqrt N < Real.sqrt (((mple J σ).1 - β₀) ^ 2 + ((mple J σ).2 - h₀) ^ 2)} ⊆
      E₁ ∪ E₂ ∪ E₃ := by
    intro σ hσ
    by_cases hno : ¬ ∃ p : ℝ × ℝ, IsMPLE J σ p
    · exact Or.inl (Or.inl hno)
    · have hex : ∃ p : ℝ × ℝ, IsMPLE J σ p := not_not.mp hno
      have herr : L / Real.sqrt N <
          Real.sqrt (((mple J σ).1 - β₀) ^ 2 + ((mple J σ).2 - h₀) ^ 2) :=
        hσ.resolve_left hno
      by_cases hT : tildeTN J σ β₀ h₀ < c
      · exact Or.inl (Or.inr hT)
      · right; push Not at hT
        have hmple_spec := (isMPLE_iff J σ (mple J σ)).mp (isMPLE_mple hex)
        have hdisp := hM_disp hJnorm σ hT
        have hdet := mple_error_bound_deterministic (β₀ := β₀) (h₀ := h₀) hJnorm σ zero_lt_one
          hmple_spec.1.1 hmple_spec.1.2 hdisp
        have hL_div_lt : L / Real.sqrt N < 1 := (div_lt_one hrtN_pos).mpr hL_lt
        have hmin_gt : L / Real.sqrt N <
            min (Real.sqrt (((mple J σ).1 - β₀) ^ 2 + ((mple J σ).2 - h₀) ^ 2)) 1 :=
          lt_min herr hL_div_lt
        have hκN_pos : 0 < κ * N := mul_pos hκ_pos hN_pos
        have hlt_rt : (κ * L) * Real.sqrt N <
            Real.sqrt (scoreBeta J σ β₀ h₀ ^ 2 + scoreField J σ β₀ h₀ ^ 2) := by
          have h1 : (L / Real.sqrt N) * (κ * N) <
              min (Real.sqrt (((mple J σ).1 - β₀) ^ 2 + ((mple J σ).2 - h₀) ^ 2)) 1 * (κ * N) :=
            mul_lt_mul_of_pos_right hmin_gt hκN_pos
          have h2 : (L / Real.sqrt N) * (κ * N) = (κ * L) * Real.sqrt N := by
            have hsqN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
            field_simp [hrtN_pos.ne']; nlinarith
          have h3 : min (Real.sqrt (((mple J σ).1 - β₀) ^ 2 + ((mple J σ).2 - h₀) ^ 2)) 1 *
              (κ * N) ≤ Real.sqrt (scoreBeta J σ β₀ h₀ ^ 2 + scoreField J σ β₀ h₀ ^ 2) := by
            simpa only [κ, η, mul_assoc] using hdet
          linarith
        have hsq := pow_lt_pow_left₀ hlt_rt (by positivity) two_ne_zero
        rw [mul_pow, Real.sq_sqrt hN_pos.le, Real.sq_sqrt (by positivity)] at hsq
        exact hsq
  have hE₁_bd : μ.real E₁ ≤ μ.real E₂ + A_cons / N := by
    have h1 := hEx_bd hJsymm hJdiag hJnorm
    have h2 : C_ex / N ≤ A_cons / N := div_le_div_of_nonneg_right (le_max_left _ _) hN_pos.le
    linarith
  have hE₃_bd : μ.real E₃ ≤ A_cons / L ^ 2 := by
    have hmarkov : ((κ * L) ^ 2 * N) * μ.real E₃ ≤
        spinGlassExpect J β₀ h₀ (fun σ ↦ scoreBeta J σ β₀ h₀ ^ 2) +
          spinGlassExpect J β₀ h₀ (fun σ ↦ scoreField J σ β₀ h₀ ^ 2) := by
      rw [spinGlassExpect_eq_integral, spinGlassExpect_eq_integral,
        ← integral_add Integrable.of_finite Integrable.of_finite]
      calc ((κ * L) ^ 2 * N) * μ.real E₃
          = ∫ _ in E₃, ((κ * L) ^ 2 * N) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ σ in E₃, (scoreBeta J σ β₀ h₀ ^ 2 + scoreField J σ β₀ h₀ ^ 2) ∂μ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
              Integrable.of_finite.integrableOn MeasurableSet.of_discrete fun σ hσ ↦ le_of_lt hσ
        _ ≤ ∫ σ, (scoreBeta J σ β₀ h₀ ^ 2 + scoreField J σ β₀ h₀ ^ 2) ∂μ :=
            setIntegral_le_integral Integrable.of_finite
              (Filter.Eventually.of_forall fun _ ↦ by positivity)
    have hmom : spinGlassExpect J β₀ h₀ (fun σ ↦ scoreBeta J σ β₀ h₀ ^ 2) +
          spinGlassExpect J β₀ h₀ (fun σ ↦ scoreField J σ β₀ h₀ ^ 2) ≤ (C_S + C_Q) * N := by
      linarith [hS_bd hJsymm hJdiag hJnorm h₀, hQ_bd hJsymm hJdiag hJnorm h₀]
    have hle1 : μ.real E₃ ≤ C_sc / L ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hL_pos)]
      have htot := le_trans hmarkov hmom
      have hrew : ((κ * L) ^ 2 * N) * μ.real E₃ = (μ.real E₃ * L ^ 2) * (κ ^ 2 * N) := by ring
      have hrew2 : (C_S + C_Q) * N = C_sc * (κ ^ 2 * N) := by
        dsimp only [C_sc]; field_simp [hκ_pos.ne']
      rw [hrew, hrew2] at htot
      exact le_of_mul_le_mul_right htot (by positivity)
    exact le_trans hle1 (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg L))
  have hunion : μ.real (E₁ ∪ E₂ ∪ E₃) ≤ μ.real E₁ + μ.real E₂ + μ.real E₃ :=
    le_trans (measureReal_union_le (E₁ ∪ E₂) E₃) (by linarith [measureReal_union_le (μ := μ) E₁ E₂])
  exact le_trans (measureReal_mono hsub) (by linarith)

/-- Joint high-probability existence and $\sqrt{N}$-consistency form of **Theorem 1.1
(`thm:exs-cons`)**: for every $\varepsilon > 0$, there exists $L \ge 0$ such that eventually along
`l`, with probability at least $1 - \varepsilon$, the unique MPLE exists and lies within Euclidean
distance $L / \sqrt{|V_n|}$ of $(\beta_0, h_0)$. -/
theorem thm_exs_cons_joint {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {J : ∀ n, Matrix (V n) (V n) ℝ} {β₀ h₀ : ℝ} (hβ₀ : 0 < β₀)
    (hJsymm : ∀ᶠ n in l, (J n).IsSymm)
    (hJdiag : ∀ᶠ n in l, ∀ k, J n k k = 0)
    (hJnorm : ∃ M : ℝ, ∀ᶠ n in l, ‖J n‖ ≤ M)
    (hcard : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) l atTop)
    (htilde : IsBoundedAwayInProb (fun n ↦ spinGlassGibbsMeasure (J n) β₀ h₀) l
      (fun n σ ↦ tildeTN (J n) σ β₀ h₀) (fun _ _ ↦ 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧
      ∀ᶠ n in l, 1 - ε ≤ (spinGlassGibbsMeasure (J n) β₀ h₀).real
        {σ | (∃ p : ℝ × ℝ, IsMPLE (J n) σ p) ∧
          Real.sqrt (((mple (J n) σ).1 - β₀) ^ 2 + ((mple (J n) σ).2 - h₀) ^ 2) ≤
            L / Real.sqrt (Fintype.card (V n) : ℝ)} := by
  obtain ⟨M, hM_ev⟩ := hJnorm
  intro ε hε
  obtain ⟨c, hc_pos, hc_ev⟩ := (isBoundedAwayInProb_iff _ _ _ _).mp htilde (ε / 4) (by positivity)
  obtain ⟨A_cons, hA_pos, hcons⟩ :=
    prob_mple_error_gt_le_of_norm_le (h₀ := h₀) hβ₀ (le_max_right M 0) hc_pos
  let L : ℝ := Real.sqrt (4 * A_cons / ε) + 1
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hN_ev : ∀ᶠ n in l,
      max (max 1 (L ^ 2 + 1)) (4 * A_cons / ε) ≤ (Fintype.card (V n) : ℝ) :=
    hcard.eventually (Filter.eventually_ge_atTop _)
  refine ⟨L, hL_pos.le, ?_⟩
  filter_upwards [hJsymm, hJdiag, hM_ev, hc_ev, hN_ev] with n hsymm hdiag hnorm htc hN
  set N : ℝ := (Fintype.card (V n) : ℝ)
  have hN_ge_one : 1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN_ge_one
  have : Nonempty (V n) := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hN_pos)
  have hL_lt : L < Real.sqrt N := by
    have hL2 : L ^ 2 < N := by
      linarith [le_trans (le_max_right 1 (L ^ 2 + 1)) (le_trans (le_max_left _ _) hN)]
    rw [← Real.sqrt_sq hL_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg L) hL2
  set μ := spinGlassGibbsMeasure (J n) β₀ h₀
  have hT_bd : μ.real {σ | tildeTN (J n) σ β₀ h₀ < c} ≤ ε / 4 := by
    have hset : {σ : V n → Bool | (0 : ℝ) ≤ 1 ∧ c * 1 ≤ tildeTN (J n) σ β₀ h₀} =
        {σ : V n → Bool | c ≤ tildeTN (J n) σ β₀ h₀} := by ext σ; simp
    rw [hset] at htc
    have hc1 := probReal_compl_eq_one_sub₀ (μ := μ) (s := {σ | c ≤ tildeTN (J n) σ β₀ h₀})
      MeasurableSet.of_discrete.nullMeasurableSet
    have hceq : ({σ : V n → Bool | c ≤ tildeTN (J n) σ β₀ h₀})ᶜ =
        {σ : V n → Bool | tildeTN (J n) σ β₀ h₀ < c} := by ext σ; simp [not_le]
    rw [hceq] at hc1; linarith
  have hA_N : A_cons / N ≤ ε / 4 := by
    rw [div_le_iff₀ hN_pos]
    have h1 : 4 * A_cons / ε ≤ N := le_trans (le_max_right _ _) hN
    linarith [(div_le_iff₀ hε).mp h1]
  have hA_L : A_cons / L ^ 2 ≤ ε / 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]
    have h1 : 4 * A_cons / ε < L ^ 2 := by
      have hsq := pow_lt_pow_left₀ (by dsimp only [L]; linarith : Real.sqrt (4 * A_cons / ε) < L)
        (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hsq
    linarith [(div_lt_iff₀ hε).mp h1]
  have hbad := hcons hsymm hdiag (le_trans hnorm (le_max_left M 0)) hL_pos hL_lt
  have hbad_le : μ.real {σ | ¬ (∃ p : ℝ × ℝ, IsMPLE (J n) σ p) ∨
      L / Real.sqrt N < Real.sqrt (((mple (J n) σ).1 - β₀) ^ 2 + ((mple (J n) σ).2 - h₀) ^ 2)} ≤
      ε := by
    linarith
  have hcompl :
      ({σ : V n → Bool | (∃ p : ℝ × ℝ, IsMPLE (J n) σ p) ∧
        Real.sqrt (((mple (J n) σ).1 - β₀) ^ 2 + ((mple (J n) σ).2 - h₀) ^ 2) ≤
          L / Real.sqrt N})ᶜ =
      {σ : V n → Bool | ¬ (∃ p : ℝ × ℝ, IsMPLE (J n) σ p) ∨
        L / Real.sqrt N <
          Real.sqrt (((mple (J n) σ).1 - β₀) ^ 2 + ((mple (J n) σ).2 - h₀) ^ 2)} := by
    ext σ; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le]
  have hprob := probReal_compl_eq_one_sub₀ (μ := μ)
    (s := {σ : V n → Bool | (∃ p : ℝ × ℝ, IsMPLE (J n) σ p) ∧
      Real.sqrt (((mple (J n) σ).1 - β₀) ^ 2 + ((mple (J n) σ).2 - h₀) ^ 2) ≤ L / Real.sqrt N})
    MeasurableSet.of_discrete.nullMeasurableSet
  rw [hcompl] at hprob
  linarith

/-- **Theorem 1.1 (`thm:exs-cons`, existence and $\sqrt{N}$-consistency of MPLE)**: for fixed
$\beta_0 > 0$ and $h_0 \in \mathbb{R}$, along any filter `l` of finite symmetric zero-diagonal
coupling matrices $J_n$ with $\|J_n\| = O(1)$, $|V_n| \to \infty$, and
$\widetilde{T}_{V_n}(\beta_0, h_0 \mid \tau) = \Omega_p(1)$, the unique MPLE
$(\hat{\beta}(\tau), \hat{h}(\tau))$ exists with $P_{\beta_0, h_0}$-probability tending to $1$
and satisfies $\|(\hat{\beta}(\tau) - \beta_0, \hat{h}(\tau) - h_0)\|_2 = O_p(|V_n|^{-1/2})$. -/
theorem thm_exs_cons {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    {J : ∀ n, Matrix (V n) (V n) ℝ} {β₀ h₀ : ℝ} (hβ₀ : 0 < β₀)
    (hJsymm : ∀ᶠ n in l, (J n).IsSymm)
    (hJdiag : ∀ᶠ n in l, ∀ k, J n k k = 0)
    (hJnorm : ∃ M : ℝ, ∀ᶠ n in l, ‖J n‖ ≤ M)
    (hcard : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) l atTop)
    (htilde : IsBoundedAwayInProb (fun n ↦ spinGlassGibbsMeasure (J n) β₀ h₀) l
      (fun n σ ↦ tildeTN (J n) σ β₀ h₀) (fun _ _ ↦ 1)) :
    Tendsto (fun n ↦ (spinGlassGibbsMeasure (J n) β₀ h₀).real
        {σ | ∃ p : ℝ × ℝ, IsMPLE (J n) σ p}) l (𝓝 1) ∧
    IsTightRatio (fun n ↦ spinGlassGibbsMeasure (J n) β₀ h₀) l
      (fun n σ ↦ Real.sqrt (((mple (J n) σ).1 - β₀) ^ 2 + ((mple (J n) σ).2 - h₀) ^ 2))
      (fun n _ ↦ 1 / Real.sqrt (Fintype.card (V n) : ℝ)) := by
  refine ⟨tendsto_prob_exists_isMPLE_one hβ₀ hJsymm hJdiag hJnorm hcard htilde, ?_⟩
  rw [isTightRatio_iff]
  intro ε hε
  obtain ⟨L, hL_nn, hEv⟩ := thm_exs_cons_joint hβ₀ hJsymm hJdiag hJnorm hcard htilde ε hε
  refine ⟨L, hL_nn, hEv.mono fun n hn ↦ ?_⟩
  refine le_trans hn (measureReal_mono fun σ hσ ↦ ?_)
  exact ⟨Real.sqrt_nonneg _, by simpa only [mul_one_div] using hσ.2⟩

end Theorem11

end Papers.arxiv_2406_10760
