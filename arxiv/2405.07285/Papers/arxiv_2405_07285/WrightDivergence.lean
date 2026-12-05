module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganbileg Bat-Ochir, Khongorzul Dorjgotov,
   Uuganbayar Zunderiya, "Solutions of time fractional anomalous diffusion equations with
   coefficients depending on both time and space variables", arXiv:2405.07285 (arXiv:2405.07285v1),
   https://arxiv.org/abs/2405.07285v1, DOI: https://doi.org/10.1007/s13540-026-00565-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FoxH.WrightSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Generalized Wright Divergence Counterexamples for `arXiv:2405.07285v1`

Constructs genuine-carrier counterexamples on `Real.foxWrightCoeff` under standard Lean axioms
documenting two special-function convergence hypotheses in Bat-Ochir, Dorjgotov, and Zunderiya
(`arXiv:2405.07285v1`):

1. **Shift-parameter index vs. scaling-weight index (`main.tex:187`, Lemma 1)**: replacing
   $\Delta = \sum_{j=1}^q \beta_j - \sum_{i=1}^p \alpha_i > -1$ by the printed shift-parameter sum
   $\sum_{j=1}^q B_j - \sum_{i=1}^p A_i > -1$ allows ${}_2\Psi_1$ series with positive weights
   $\alpha_i > 0, \beta_j > 0$ that diverge at every $x \ne 0$.
2. **Sign of scaling weights (`main.tex:85-86`, `\label{ub3}` and `main.tex:186-214`, Lemma 1)**:
   allowing negative scaling weights $\alpha_i \in \mathbb{R} \setminus \{0\}$ allows a
   Liouville-type parameter $\theta \in (0, 1]$ for which all Gamma poles are avoided and both
   $\Delta > -1$ and $\sum B_j - \sum A_i > -1$ hold, yet ${}_2\Psi_1$ diverges at every $x \ne 0$.

## Main declarations

* `Papers.arxiv_2405_07285.not_summable_foxWright_of_shift_delta_pos_counterexample`: explicit
  ${}_2\Psi_1$ parameter tuple with $\alpha_i > 0, \beta_j > 0$ and $\sum B_j - \sum A_i = 3 > -1$
  whose series diverges for all $x \ne 0$.
* `Papers.arxiv_2405_07285.negWeightTheta`: Liouville-type positive real parameter
  $\theta = \sum_{n=0}^\infty 2^{-f(n)} \in (0, 1]$ witnessing super-exponential proximity to
  negative integers along powers of $2$.
* `Papers.arxiv_2405_07285.not_summable_foxWright_of_neg_weight_counterexample`: explicit
  ${}_2\Psi_1$ parameter tuple with $\alpha_2 = -\theta < 0$, pole-free Gamma factors,
  $\Delta = \theta > -1$, and $\sum B_j - \sum A_i = \theta > -1$ whose series diverges for all
  $x \ne 0$.

## Source correspondence

* `main.tex` (`arXiv:2405.07285v1`):
  * `\label{ub3}` (`main.tex:78-86`): `negWeightTheta`,
    `not_summable_foxWright_of_neg_weight_counterexample`.
  * `\label{le3}` (`main.tex:186-214`):
    `not_summable_foxWright_of_shift_delta_pos_counterexample`.

## Formalization Notes

* Documented in `README.md#formalization-notes` under items 1 and 5.
-/

public section

open scoped Real

namespace Papers.arxiv_2405_07285

private lemma foxWrightTerm_shift_delta_counterexample_eq (x : ℝ) (k : ℕ) :
    Real.foxWrightCoeff ![(1, 1), (1, 2)] ![(5, 1)] k * x ^ k =
      ((2 * k).factorial : ℝ) / ((k + 4).factorial : ℝ) * x ^ k := by
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h1 : (1 : ℝ) + 1 * (k : ℝ) = (k : ℝ) + 1 := by ring
  have h2 : (1 : ℝ) + 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) + 1 := by push_cast; ring
  have h3 : (5 : ℝ) + 1 * (k : ℝ) = ((k + 4 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [Real.foxWrightCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h1, h2, h3, Real.Gamma_nat_eq_factorial k, Real.Gamma_nat_eq_factorial (2 * k),
    Real.Gamma_nat_eq_factorial (k + 4)]
  field_simp [hfac]

/-- Counterexample showing that the printed shift-parameter inequality
$\sum_j B_j - \sum_i A_i > -1$ does not guarantee convergence of ${}_p\Psi_q$: for
$p = 2, q = 1, A = ![1, 1], \alpha = ![1, 2], B = ![5], \beta = ![1]$, one has
$(\sum B_j) - (\sum A_i) = 3 > -1$, $\alpha_i > 0$, $\beta_j > 0$, $B_0 = 5 > 0$, and
$A_0 = \alpha_0 = 1$, yet $\Delta = -2 < -1$ and the series diverges at every $x \ne 0$. -/
theorem not_summable_foxWright_of_shift_delta_pos_counterexample :
    ((∑ j : Fin 1, (![5] : Fin 1 → ℝ) j) - (∑ i : Fin 2, (![1, 1] : Fin 2 → ℝ) i) = 3) ∧
      ((∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i) ∧
        (∀ j : Fin 1, 0 < (![1] : Fin 1 → ℝ) j)) ∧
      ((![5] : Fin 1 → ℝ) 0 = 5 ∧ (![1, 1] : Fin 2 → ℝ) 0 = 1 ∧
        (![1, 2] : Fin 2 → ℝ) 0 = 1) ∧
      Real.foxWrightIndex ![(1, 1), (1, 2)] ![(5, 1)] = -2 ∧
      ∀ x : ℝ, x ≠ 0 →
        ¬ Summable (fun k : ℕ ↦ Real.foxWrightCoeff ![(1, 1), (1, 2)] ![(5, 1)] k * x ^ k) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · rw [Fin.sum_univ_one, Fin.sum_univ_two]; norm_num
  · intro i; fin_cases i <;> norm_num
  · intro j; fin_cases j; norm_num
  · rw [Real.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_two]; norm_num
  · intro x hx hs
    have hx_pos : 0 < |x| := abs_pos.mpr hx
    let N : ℕ := ⌈|x|⁻¹⌉₊ + 1
    have hNx : 1 ≤ (N : ℝ) * |x| := by
      have hceil : |x|⁻¹ ≤ (N : ℝ) := by
        dsimp [N]; push_cast; linarith [Nat.le_ceil |x|⁻¹]
      have hmul := mul_le_mul_of_nonneg_right hceil hx_pos.le
      rwa [inv_mul_cancel₀ hx_pos.ne'] at hmul
    let t : ℕ → ℝ := fun k ↦ ((2 * k).factorial : ℝ) / ((k + 4).factorial : ℝ) * |x| ^ k
    have ht_eq : ∀ k : ℕ,
        ‖Real.foxWrightCoeff ![(1, 1), (1, 2)] ![(5, 1)] k * x ^ k‖ = t k := by
      intro k
      rw [foxWrightTerm_shift_delta_counterexample_eq, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (by positivity)]
    have ht_step : ∀ k : ℕ, N ≤ k → t k ≤ t (k + 1) := by
      intro k hk
      have hk_ge : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hkx : 1 ≤ (k : ℝ) * |x| := hNx.trans (mul_le_mul_of_nonneg_right hk_ge hx_pos.le)
      have h2k : ((2 * (k + 1)).factorial : ℝ) =
          ((2 * k + 2 : ℝ) * (2 * k + 1)) * ((2 * k).factorial : ℝ) := by
        have hnat : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        exact_mod_cast hnat.trans (Nat.mul_assoc _ _ _).symm
      have hk4 : ((k + 1 + 4).factorial : ℝ) = (k + 5 : ℝ) * ((k + 4).factorial : ℝ) := by
        have hnat : (k + 1 + 4).factorial = (k + 5) * (k + 4).factorial := by
          rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.factorial_succ]
        exact_mod_cast hnat
      have hratio : 1 ≤ ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) / ((k : ℝ) + 5) * |x| := by
        have hquad : (k : ℝ) ≤ ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) / ((k : ℝ) + 5) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        exact hkx.trans (mul_le_mul_of_nonneg_right hquad hx_pos.le)
      have hrew : t (k + 1) =
          (((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) / ((k : ℝ) + 5) * |x|) * t k := by
        have hk5_ne : (k : ℝ) + 5 ≠ 0 := by positivity
        have hfac4_ne : ((k + 4).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (k + 4).factorial_ne_zero
        dsimp [t]; rw [h2k, hk4, pow_succ]
        field_simp [hk5_ne, hfac4_ne]
      rw [hrew]
      exact le_mul_of_one_le_left (by dsimp [t]; positivity) hratio
    have ht_mono : ∀ m : ℕ, t N ≤ t (N + m) := by
      intro m; induction m with
      | zero => simp
      | succ m ih => exact ih.trans (ht_step (N + m) (Nat.le_add_right N m))
    have htN_pos : 0 < t N := by dsimp [t]; positivity
    have hlim : Filter.Tendsto (fun m : ℕ ↦ t (N + m)) Filter.atTop (nhds 0) := by
      have h0 := (hs.tendsto_atTop_zero.norm).comp (Filter.tendsto_add_atTop_nat N)
      rw [norm_zero] at h0
      refine h0.congr fun m ↦ ?_
      dsimp only [Function.comp_def]
      rw [Nat.add_comm m N]
      exact ht_eq (N + m)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds htN_pos))
    linarith [ht_mono M, hM M le_rfl]

private def negWeightGap (n : ℕ) : ℕ :=
  1 + (n + 1) ^ (2 ^ n) * (2 ^ n + 1).factorial * (2 ^ n).factorial

private def negWeightLiouvilleExp : ℕ → ℕ
  | 0 => 1
  | n + 1 => negWeightLiouvilleExp n + 1 + negWeightGap (negWeightLiouvilleExp n)

private lemma negWeightGap_pos (m : ℕ) : 2 ≤ negWeightGap m := by
  dsimp [negWeightGap]
  have h1 : 1 ≤ (m + 1) ^ (2 ^ m) := one_le_pow₀ (by omega)
  have h2 : 1 ≤ (m + 1) ^ (2 ^ m) * (2 ^ m + 1).factorial * (2 ^ m).factorial :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.factorial_pos _)) (Nat.factorial_pos _)
  omega

private lemma negWeightLiouvilleExp_step (n : ℕ) :
    negWeightLiouvilleExp n + 2 ≤ negWeightLiouvilleExp (n + 1) := by
  have := negWeightGap_pos (negWeightLiouvilleExp n)
  dsimp [negWeightLiouvilleExp]; omega

private lemma negWeightLiouvilleExp_mono : StrictMono negWeightLiouvilleExp :=
  strictMono_nat_of_lt_succ fun n ↦ by linarith [negWeightLiouvilleExp_step n]

private lemma add_one_le_negWeightLiouvilleExp (n : ℕ) :
    n + 1 ≤ negWeightLiouvilleExp n := by
  induction n with
  | zero => simp [negWeightLiouvilleExp]
  | succ n ih => linarith [negWeightLiouvilleExp_step n]

private lemma summable_negWeightSeries :
    Summable fun n : ℕ ↦ ((2 : ℝ) ^ negWeightLiouvilleExp n)⁻¹ := by
  have hgeom : Summable fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ (n + 1) :=
    (summable_geometric_two.comp_injective Nat.succ_injective)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
  rw [one_div, inv_pow]
  exact inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num) (add_one_le_negWeightLiouvilleExp n))

/-- Explicit Liouville-type positive parameter
$\theta = \sum_{n=0}^\infty 2^{-f(n)} \in (0, 1]$ used to witness divergence of ${}_2\Psi_1$ when
$\alpha_2 = -\theta < 0$. -/
noncomputable def negWeightTheta : ℝ :=
  ∑' n : ℕ, ((2 : ℝ) ^ negWeightLiouvilleExp n)⁻¹

private lemma negWeightTheta_pos_and_le_one : 0 < negWeightTheta ∧ negWeightTheta ≤ 1 := by
  refine ⟨summable_negWeightSeries.tsum_pos (fun _ ↦ by positivity) 0 (by positivity), ?_⟩
  have hgeom : Summable fun n : ℕ ↦ ((1 / 2 : ℝ)) ^ (n + 1) :=
    (summable_geometric_two.comp_injective Nat.succ_injective)
  calc negWeightTheta
      ≤ ∑' n : ℕ, ((1 / 2 : ℝ)) ^ (n + 1) :=
        summable_negWeightSeries.tsum_le_tsum (fun n ↦ by
          rw [one_div, inv_pow]
          exact inv_anti₀ (by positivity)
            (pow_le_pow_right₀ (by norm_num) (add_one_le_negWeightLiouvilleExp n))) hgeom
    _ = ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := tsum_congr fun n ↦ by rw [pow_succ, mul_comm]
    _ = (1 / 2 : ℝ) * (∑' n : ℕ, (1 / 2 : ℝ) ^ n) := tsum_mul_left
    _ = 1 := by rw [tsum_geometric_two]; norm_num

private lemma negWeightTheta_decomp (N : ℕ) :
    ∃ (M : ℕ) (ε : ℝ),
      M ≤ 2 ^ negWeightLiouvilleExp N ∧
      0 < ε ∧
      ε ≤ ((2 : ℝ) ^ negWeightGap (negWeightLiouvilleExp N))⁻¹ ∧
      (2 : ℝ) ^ negWeightLiouvilleExp N * negWeightTheta = (M : ℝ) + ε := by
  let eN := negWeightLiouvilleExp N
  let K : ℕ := 2 ^ eN
  let M : ℕ := ∑ i ∈ Finset.range (N + 1), 2 ^ (eN - negWeightLiouvilleExp i)
  let tail : ℝ := ∑' m : ℕ, ((2 : ℝ) ^ negWeightLiouvilleExp (N + 1 + m))⁻¹
  let ε : ℝ := (K : ℝ) * tail
  have hsplit := summable_negWeightSeries.sum_add_tsum_nat_add (N + 1)
  have hK_eq : (K : ℝ) = (2 : ℝ) ^ eN := by dsimp [K]; push_cast; rfl
  have hhead : (K : ℝ) * (∑ i ∈ Finset.range (N + 1), ((2 : ℝ) ^ negWeightLiouvilleExp i)⁻¹) =
      (M : ℝ) := by
    rw [hK_eq]; dsimp [M]
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : negWeightLiouvilleExp i ≤ eN := by
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) with rfl | hlt
      · exact le_rfl
      · exact (negWeightLiouvilleExp_mono hlt).le
    have hpow : (2 : ℝ) ^ eN =
        (2 : ℝ) ^ (eN - negWeightLiouvilleExp i) * (2 : ℝ) ^ negWeightLiouvilleExp i := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_inv_cancel_right₀ (by positivity)]
    push_cast; rfl
  have hdecomp : (2 : ℝ) ^ eN * negWeightTheta = (M : ℝ) + ε := by
    rw [← hK_eq, negWeightTheta, ← hsplit, mul_add, hhead]
    dsimp [ε, tail]
    have htsum : (∑' i : ℕ, ((2 : ℝ) ^ negWeightLiouvilleExp (i + (N + 1)))⁻¹) =
        ∑' m : ℕ, ((2 : ℝ) ^ negWeightLiouvilleExp (N + 1 + m))⁻¹ :=
      tsum_congr fun m ↦ by rw [Nat.add_comm m (N + 1)]
    rw [htsum]
  have htail_sum : Summable fun m : ℕ ↦ ((2 : ℝ) ^ negWeightLiouvilleExp (N + 1 + m))⁻¹ := by
    have hsub : Summable (fun m : ℕ ↦ ((2 : ℝ) ^ negWeightLiouvilleExp (m + (N + 1)))⁻¹) :=
      summable_negWeightSeries.comp_injective (add_left_injective (N + 1))
    exact hsub.congr fun m ↦ by rw [Nat.add_comm m (N + 1)]
  have hε_pos : 0 < ε :=
    mul_pos (by rw [hK_eq]; positivity)
      (htail_sum.tsum_pos (fun _ ↦ by positivity) 0 (by positivity))
  have hε_bound : ε ≤ ((2 : ℝ) ^ negWeightGap eN)⁻¹ := by
    have hstep_m : ∀ m : ℕ,
        negWeightLiouvilleExp (N + 1) + m ≤ negWeightLiouvilleExp (N + 1 + m) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hst := negWeightLiouvilleExp_step (N + 1 + m)
        rw [show N + 1 + (m + 1) = N + 1 + m + 1 by omega]; omega
    have hgeom : Summable fun m : ℕ ↦
        ((2 : ℝ) ^ negWeightLiouvilleExp (N + 1))⁻¹ * (1 / 2 : ℝ) ^ m :=
      summable_geometric_two.mul_left _
    have htail_le : tail ≤ 2 * ((2 : ℝ) ^ negWeightLiouvilleExp (N + 1))⁻¹ := by
      calc tail
          ≤ ∑' m : ℕ, ((2 : ℝ) ^ negWeightLiouvilleExp (N + 1))⁻¹ * (1 / 2 : ℝ) ^ m :=
            htail_sum.tsum_le_tsum (fun m ↦ by
              rw [one_div, inv_pow, ← mul_inv, ← pow_add]
              exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hstep_m m))) hgeom
        _ = ((2 : ℝ) ^ negWeightLiouvilleExp (N + 1))⁻¹ * (∑' m : ℕ, (1 / 2 : ℝ) ^ m) :=
            tsum_mul_left
        _ = 2 * ((2 : ℝ) ^ negWeightLiouvilleExp (N + 1))⁻¹ := by
            rw [tsum_geometric_two]; ring
    have hexp : negWeightLiouvilleExp (N + 1) = eN + 1 + negWeightGap eN := rfl
    calc ε ≤ (2 : ℝ) ^ eN * (2 * ((2 : ℝ) ^ negWeightLiouvilleExp (N + 1))⁻¹) := by
          dsimp [ε]; rw [hK_eq]; exact mul_le_mul_of_nonneg_left htail_le (by positivity)
      _ = ((2 : ℝ) ^ negWeightGap eN)⁻¹ := by
          rw [hexp, pow_add, pow_add, pow_one, mul_inv, mul_inv]
          have hne : (2 : ℝ) ^ eN ≠ 0 := by positivity
          field_simp [hne]
  have hM_le : M ≤ 2 ^ eN := by
    have hlt : (M : ℝ) < (K : ℝ) + 1 := by
      have hmul := mul_le_mul_of_nonneg_left negWeightTheta_pos_and_le_one.2
        (by positivity : (0 : ℝ) ≤ 2 ^ eN)
      linarith [hdecomp, hK_eq, hε_pos]
    have hnat : M < K + 1 := by exact_mod_cast hlt
    omega
  exact ⟨M, ε, hM_le, hε_pos, hε_bound, hdecomp⟩

private lemma abs_Gamma_neg_nat_sub_ge (M : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    |Real.Gamma (1 - ε)| ≤
      ε * ((M + 1).factorial : ℝ) * |Real.Gamma (-(M : ℝ) - ε)| := by
  have hshift : ∀ m : ℕ,
      Real.Gamma (1 - ε) =
        (∏ j ∈ Finset.range (m + 1), ((j : ℝ) - (m : ℝ) - ε)) *
          Real.Gamma (-(m : ℝ) - ε) := by
    intro m; induction m with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.prod_singleton, Nat.cast_zero,
        sub_zero, neg_zero, zero_sub]
      have hne0 : -ε ≠ 0 := by linarith
      have hG := Real.Gamma_add_one (s := -ε) hne0
      rw [show -ε + 1 = 1 - ε by ring] at hG
      exact hG
    | succ m ih =>
      have hnem : -(((m + 1 : ℕ) : ℝ)) - ε ≠ 0 := by push_cast; linarith
      have hG := Real.Gamma_add_one (s := -(((m + 1 : ℕ) : ℝ)) - ε) hnem
      have harg : -(((m + 1 : ℕ) : ℝ)) - ε + 1 = -(m : ℝ) - ε := by push_cast; ring
      rw [harg] at hG
      have hprod :
          (∏ k ∈ Finset.range (m + 1), (((k + 1 : ℕ) : ℝ) - (((m + 1 : ℕ) : ℝ)) - ε)) =
            ∏ j ∈ Finset.range (m + 1), ((j : ℝ) - (m : ℝ) - ε) :=
        Finset.prod_congr rfl fun k _ ↦ by push_cast; ring
      rw [ih, hG, Finset.prod_range_succ' _ (m + 1), hprod]
      push_cast; ring
  have habs := congrArg abs (hshift M)
  rw [abs_mul, Finset.abs_prod] at habs
  have hprod_le :
      (∏ j ∈ Finset.range (M + 1), |(j : ℝ) - (M : ℝ) - ε|) ≤
        ε * ((M + 1).factorial : ℝ) := by
    rw [Finset.prod_range_succ]
    have hlast : |(M : ℝ) - (M : ℝ) - ε| = ε := by
      rw [sub_self, zero_sub, abs_neg, abs_of_pos hε0]
    rw [hlast, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hε0.le
    rw [← Finset.prod_range_reflect]
    have hrec : ∀ k : ℕ, k ≤ M →
        (∏ i ∈ Finset.range k, |((M - 1 - i : ℕ) : ℝ) - (M : ℝ) - ε|) ≤
          ((k + 1).factorial : ℝ) := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        have hkM : k < M := hk
        have hsub : ((M - 1 - k : ℕ) : ℝ) - (M : ℝ) - ε = -(((k + 1 : ℕ) : ℝ) + ε) := by
          rw [show M - 1 - k = M - (k + 1) by omega, Nat.cast_sub hkM]; push_cast; ring
        have hterm : |((M - 1 - k : ℕ) : ℝ) - (M : ℝ) - ε| ≤ ((k + 2 : ℕ) : ℝ) := by
          rw [hsub, abs_neg, abs_of_pos (by positivity)]; push_cast; linarith
        have hfac : ((k + 1 + 1).factorial : ℝ) =
            ((k + 1).factorial : ℝ) * ((k + 2 : ℕ) : ℝ) := by
          rw [show k + 1 + 1 = (k + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
        rw [Finset.prod_range_succ, hfac]
        exact mul_le_mul (ih (by omega)) hterm (abs_nonneg _) (by positivity)
    exact hrec M le_rfl
  exact habs.le.trans (mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _))

/-- Counterexample showing that allowing negative scaling weights
$\alpha_i \in \mathbb{R} \setminus \{0\}$ falsifies global convergence of ${}_p\Psi_q$ and the
generalized Wright operator lemma even when all upper Gamma poles are avoided and both
$\Delta = \sum \beta_j - \sum \alpha_i > -1$ and $\sum B_j - \sum A_i > -1$ hold: for
$p = 2, q = 1, A = ![1, -\theta], \alpha = ![1, -\theta], B = ![1], \beta = ![1]$ with
$\theta = \mathrm{negWeightTheta} > 0$, all Gamma arguments avoid $-\mathbb{N}$,
$\Delta = \theta > -1$, and $(\sum B_j) - (\sum A_i) = \theta > -1$, yet the series diverges at
every $x \ne 0$. -/
theorem not_summable_foxWright_of_neg_weight_counterexample :
    (∀ i : Fin 2, (![1, -negWeightTheta] : Fin 2 → ℝ) i ≠ 0) ∧
      (∀ j : Fin 1, (![1] : Fin 1 → ℝ) j > 0) ∧
      (∀ (i : Fin 2) (k r : ℕ),
        (![1, -negWeightTheta] : Fin 2 → ℝ) i +
          (![1, -negWeightTheta] : Fin 2 → ℝ) i * (k : ℝ) ≠ -(r : ℝ)) ∧
      Real.foxWrightIndex ![(1, 1), (-negWeightTheta, -negWeightTheta)] ![(1, 1)] > -1 ∧
      -1 < (∑ j : Fin 1, (![1] : Fin 1 → ℝ) j) -
        (∑ i : Fin 2, (![1, -negWeightTheta] : Fin 2 → ℝ) i) ∧
      ∀ x : ℝ, x ≠ 0 →
        ¬ Summable (fun k : ℕ ↦
          Real.foxWrightCoeff ![(1, 1), (-negWeightTheta, -negWeightTheta)] ![(1, 1)] k *
            x ^ k) := by
  have hθ := negWeightTheta_pos_and_le_one
  refine ⟨?_, fun j ↦ by fin_cases j; norm_num, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · norm_num
    · simp [hθ.1.ne']
  · intro i k r
    fin_cases i
    · change (1 : ℝ) + 1 * (k : ℝ) ≠ -(r : ℝ)
      linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) r]
    · change -negWeightTheta + -negWeightTheta * (k : ℝ) ≠ -(r : ℝ)
      intro hEq
      have hmul_eq : negWeightTheta * ((k + 1 : ℕ) : ℝ) = (r : ℝ) := by push_cast; linarith
      obtain ⟨M, ε, _, hε0, hε_bd, hdec⟩ := negWeightTheta_decomp (k + 1)
      let e1 := negWeightLiouvilleExp (k + 1)
      let K : ℕ := 2 ^ e1
      have hD_ge : k + 1 < negWeightGap e1 := by
        have hk_le_e1 : k + 2 ≤ e1 := add_one_le_negWeightLiouvilleExp (k + 1)
        have hpow_ge : e1 + 1 ≤ (e1 + 1) ^ (2 ^ e1) :=
          le_self_pow₀ (by omega) (Nat.pos_of_ne_zero (by positivity)).ne'
        have hprod_ge : e1 + 1 ≤ (e1 + 1) ^ (2 ^ e1) * (2 ^ e1 + 1).factorial *
            (2 ^ e1).factorial :=
          hpow_ge.trans (by
            have := Nat.mul_le_mul (Nat.factorial_pos (2 ^ e1 + 1)) (Nat.factorial_pos (2 ^ e1))
            nlinarith)
        dsimp [negWeightGap]; omega
      have hkε_lt : ((k + 1 : ℕ) : ℝ) * ε < 1 := by
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hε_bd (Nat.cast_nonneg (k + 1))) ?_
        rw [← div_eq_mul_inv, div_lt_one (by positivity)]
        exact (Nat.cast_lt.mpr hD_ge).trans (by exact_mod_cast Nat.lt_two_pow_self)
      have hkε_pos : 0 < ((k + 1 : ℕ) : ℝ) * ε := by positivity
      have hkε_int : ((k + 1 : ℕ) : ℝ) * ε = ((K * r : ℕ) : ℝ) - (((k + 1) * M : ℕ) : ℝ) := by
        have hKr : ((K * r : ℕ) : ℝ) = (K : ℝ) * (negWeightTheta * ((k + 1 : ℕ) : ℝ)) := by
          rw [Nat.cast_mul, ← hmul_eq]
        have hK_eq : (K : ℝ) = (2 : ℝ) ^ e1 := by dsimp [K]; push_cast; rfl
        rw [hKr, hK_eq, ← mul_assoc, hdec]; push_cast; ring
      have hnat_gt : (k + 1) * M < K * r := by
        exact_mod_cast (by linarith : (((k + 1) * M : ℕ) : ℝ) < ((K * r : ℕ) : ℝ))
      have hreal_ge : (((k + 1) * M : ℕ) : ℝ) + 1 ≤ ((K * r : ℕ) : ℝ) := by
        exact_mod_cast (hnat_gt : (k + 1) * M + 1 ≤ K * r)
      linarith
  · rw [Real.foxWrightIndex_def, Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hθ.1]
  · rw [Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hθ.1]
  · intro x hx hs
    have hx_pos : 0 < |x| := abs_pos.mpr hx
    have hlim_zero := hs.tendsto_atTop_zero.norm
    rw [norm_zero] at hlim_zero
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      (hlim_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have hcont : ContinuousAt Real.Gamma 1 := by
      have hc1 : DifferentiableAt ℂ Complex.Gamma ((1 : ℝ) : ℂ) :=
        Complex.differentiableAt_Gamma ((1 : ℝ) : ℂ) fun m hm ↦ by
          have hre := congrArg Complex.re hm
          simp only [Complex.ofReal_one, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
      have hcC : ContinuousAt (fun y : ℝ ↦ Complex.Gamma (y : ℂ)) 1 :=
        ContinuousAt.comp (f := Complex.ofReal) (g := Complex.Gamma)
          hc1.continuousAt Complex.continuous_ofReal.continuousAt
      have heq : Real.Gamma = fun y : ℝ ↦ (Complex.Gamma (y : ℂ)).re := by
        ext y; rw [Complex.Gamma_ofReal, Complex.ofReal_re]
      rw [heq]
      exact ContinuousAt.comp (g := Complex.re) Complex.continuous_re.continuousAt hcC
    have hG_nhds : ∀ᶠ y in nhds (1 : ℝ), 1 / 2 < |Real.Gamma y| := by
      have hG1 : (1 / 2 : ℝ) < ‖Real.Gamma 1‖ := by
        rw [Real.norm_eq_abs, Real.Gamma_one]; norm_num
      exact (hcont.norm).eventually (lt_mem_nhds hG1)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hG_nhds
    let N : ℕ := max K₀ (max ⌈|x|⁻¹⌉₊ (⌈δ⁻¹⌉₊ + 1))
    obtain ⟨M, ε, hM_le, hε0, hε_bd, hdec⟩ := negWeightTheta_decomp N
    let eN := negWeightLiouvilleExp N
    let K : ℕ := 2 ^ eN
    let D : ℕ := negWeightGap eN
    have heN_ge : N + 1 ≤ eN := add_one_le_negWeightLiouvilleExp N
    have hK_ge_two : 2 ≤ K := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ eN := Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ eN)
    have hD_pos : 0 < (D : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) (negWeightGap_pos eN))
    have hε_le_invD : ε ≤ ((D : ℝ))⁻¹ :=
      hε_bd.trans (inv_anti₀ hD_pos (by exact_mod_cast le_of_lt Nat.lt_two_pow_self))
    have hD_ge_N : N + 2 ≤ D := by
      have h1 : eN + 1 ≤ (eN + 1) ^ K := le_self_pow₀ (by omega) (by omega : K ≠ 0)
      have h2 : eN + 1 ≤ (eN + 1) ^ K * (K + 1).factorial * K.factorial :=
        h1.trans (by
          have := Nat.mul_le_mul (Nat.factorial_pos (K + 1)) (Nat.factorial_pos K)
          nlinarith)
      dsimp [D, negWeightGap, K] at h2 ⊢; omega
    have hε_lt_δ : ε < δ := by
      have hN_ge : ⌈δ⁻¹⌉₊ + 1 ≤ N := (le_max_right _ _).trans (le_max_right _ _)
      have hδ_le_D : δ⁻¹ < (D : ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : ⌈δ⁻¹⌉₊ < D))
      exact hε_le_invD.trans_lt ((inv_lt_comm₀ hD_pos hδ_pos).mpr hδ_le_D)
    have hε_lt_one : ε < 1 := by
      have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast negWeightGap_pos eN
      exact hε_le_invD.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
    have hG_half : 1 / 2 < |Real.Gamma (1 - ε)| :=
      hδ_ball (by
        rw [Real.dist_eq, show (1 - ε) - 1 = -ε by ring, abs_neg, abs_of_pos hε0]
        exact hε_lt_δ)
    have hG_bound := abs_Gamma_neg_nat_sub_ge M hε0 hε_lt_one
    have hM_fac : ((M + 1).factorial : ℝ) ≤ ((K + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.succ_le_succ hM_le)
    have heNx : 1 ≤ ((eN + 1 : ℕ) : ℝ) * |x| := by
      have hN_ge : ⌈|x|⁻¹⌉₊ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
      have hceil : |x|⁻¹ ≤ ((eN + 1 : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈|x|⁻¹⌉₊ ≤ eN + 1))
      have hmul := mul_le_mul_of_nonneg_right hceil hx_pos.le
      rwa [inv_mul_cancel₀ hx_pos.ne'] at hmul
    let k : ℕ := K - 1
    have hk_succ : k + 1 = K := Nat.sub_add_cancel (by omega)
    have hk_ge_K₀ : K₀ ≤ k := by
      have := le_max_left K₀ (max ⌈|x|⁻¹⌉₊ (⌈δ⁻¹⌉₊ + 1))
      have : eN < K := Nat.lt_two_pow_self
      omega
    have hterm_eq :
        ‖Real.foxWrightCoeff ![(1, 1), (-negWeightTheta, -negWeightTheta)] ![(1, 1)] k *
            x ^ k‖ =
          |Real.Gamma (-(M : ℝ) - ε)| / (k.factorial : ℝ) * |x| ^ k := by
      rw [Real.foxWrightCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have harg : -negWeightTheta + -negWeightTheta * (k : ℝ) = -(M : ℝ) - ε := by
        have hkK : (1 : ℝ) + (k : ℝ) = (K : ℝ) := by exact_mod_cast (by omega : 1 + k = K)
        have hK_eq : (K : ℝ) = (2 : ℝ) ^ eN := by dsimp [K]; push_cast; rfl
        calc -negWeightTheta + -negWeightTheta * (k : ℝ)
            = -(((K : ℝ) * negWeightTheta)) := by rw [← hkK]; ring
          _ = -(M : ℝ) - ε := by rw [hK_eq, hdec]; ring
      have hG1 : Real.Gamma (1 + 1 * (k : ℝ)) ≠ 0 := by
        rw [one_mul, add_comm, Real.Gamma_nat_eq_factorial k]
        exact Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hfac_abs : |(k.factorial : ℝ)| = (k.factorial : ℝ) :=
        abs_of_pos (Nat.cast_pos.mpr k.factorial_pos)
      rw [harg, mul_div_mul_left _ _ hG1, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hfac_abs]
    have hk_fac_le : (k.factorial : ℝ) ≤ (K.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : k ≤ K)
    have hε_prod_le :
        ε * ((M + 1).factorial : ℝ) * (k.factorial : ℝ) ≤ (((eN + 1 : ℕ) : ℝ) ^ K)⁻¹ := by
      have hprod_le_D :
          ((eN + 1 : ℕ) : ℝ) ^ K * ((M + 1).factorial : ℝ) * (k.factorial : ℝ) ≤ (D : ℝ) := by
        have h1 := mul_le_mul hM_fac hk_fac_le (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((eN + 1 : ℕ) : ℝ) ^ K)
        have hD_cast : (D : ℝ) =
            1 + ((eN + 1 : ℕ) : ℝ) ^ K * ((K + 1).factorial : ℝ) * (K.factorial : ℝ) := by
          dsimp [D, negWeightGap, K]; push_cast; ring
        linarith
      have h3 := mul_le_mul_of_nonneg_right hε_le_invD
        (by positivity : (0 : ℝ) ≤ ((M + 1).factorial : ℝ) * (k.factorial : ℝ))
      rw [mul_assoc]; refine h3.trans ?_
      rw [← div_eq_inv_mul, div_le_iff₀ hD_pos]
      have hne : ((eN + 1 : ℕ) : ℝ) ^ K ≠ 0 := by positivity
      calc ((M + 1).factorial : ℝ) * (k.factorial : ℝ)
          = (((eN + 1 : ℕ) : ℝ) ^ K)⁻¹ *
              (((eN + 1 : ℕ) : ℝ) ^ K * ((M + 1).factorial : ℝ) * (k.factorial : ℝ)) := by
            field_simp [hne]
        _ ≤ (((eN + 1 : ℕ) : ℝ) ^ K)⁻¹ * (D : ℝ) :=
            mul_le_mul_of_nonneg_left hprod_le_D (by positivity)
    have hpow_ge_one : 1 ≤ ((eN + 1 : ℕ) : ℝ) ^ K * |x| ^ k := by
      rw [hk_succ.symm, pow_succ, mul_right_comm, ← mul_pow]
      have hN1 : (1 : ℝ) ≤ ((eN + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos eN
      calc (1 : ℝ) ≤ (((eN + 1 : ℕ) : ℝ) * |x|) ^ k * 1 := by simpa using one_le_pow₀ heNx
        _ ≤ (((eN + 1 : ℕ) : ℝ) * |x|) ^ k * ((eN + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hN1 (by positivity)
    have hterm_ge :
        |Real.Gamma (1 - ε)| ≤
          ‖Real.foxWrightCoeff ![(1, 1), (-negWeightTheta, -negWeightTheta)] ![(1, 1)] k *
            x ^ k‖ := by
      rw [hterm_eq, div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr k.factorial_pos)]
      calc |Real.Gamma (1 - ε)| * (k.factorial : ℝ)
          ≤ (ε * ((M + 1).factorial : ℝ) * |Real.Gamma (-(M : ℝ) - ε)|) * (k.factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hG_bound (by positivity)
        _ = (ε * ((M + 1).factorial : ℝ) * (k.factorial : ℝ)) * |Real.Gamma (-(M : ℝ) - ε)| := by
            ring
        _ ≤ (((eN + 1 : ℕ) : ℝ) ^ K)⁻¹ * |Real.Gamma (-(M : ℝ) - ε)| :=
            mul_le_mul_of_nonneg_right hε_prod_le (abs_nonneg _)
        _ ≤ (((eN + 1 : ℕ) : ℝ) ^ K)⁻¹ *
              (((eN + 1 : ℕ) : ℝ) ^ K * |x| ^ k) * |Real.Gamma (-(M : ℝ) - ε)| := by
            have := mul_le_mul_of_nonneg_left hpow_ge_one
              (by positivity : (0 : ℝ) ≤ (((eN + 1 : ℕ) : ℝ) ^ K)⁻¹)
            rw [mul_one] at this
            exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ = |Real.Gamma (-(M : ℝ) - ε)| * |x| ^ k := by
            have hne : ((eN + 1 : ℕ) : ℝ) ^ K ≠ 0 := by positivity
            rw [inv_mul_cancel_left₀ hne, mul_comm]
    linarith [hK₀ k hk_ge_K₀, hG_half, hterm_ge]

end Papers.arxiv_2405_07285
