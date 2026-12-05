module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Zhong, Per Johansson, Junni L. Zhang,
   "A Two-stage Inference Procedure for Sample Local Average Treatment Effects in Randomized
   Experiments", arXiv:2409.13300 (v1), https://arxiv.org/abs/2409.13300. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13300.Defs
import Papers.arxiv_2409_13300.FiellerEfficiency
import Papers.arxiv_2409_13300.Lemmas
import PaperLib.Probability.Cdf.QuantileConvergence
import PaperLib.Probability.Distributions.TruncatedGaussianQuantiles
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance

/-!
# Intended-Domain Satisfiability and Finite-Sample Errata Witnesses

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `joint_satisfiability_witness`: an explicit non-degenerate sequence jointly inhabiting all
   standing assumptions and regularity conditions (`Condition1`, `Condition3`, `NonDegenerateVarA`,
   `NonDegenerateResidualVarA`, `Condition2`) with `ℝ_A^2 = 9 / 10`.
2. `errata_condition3_without_nondegenerate_varA`: a non-degenerate sequence satisfying
   `Condition3` verbatim and `0 < popVarA` everywhere, yet violating `NonDegenerateVarA` and
   `Condition2`.
3. `errata_regTwoStage_l512_denominator_discrepancy`: a non-degenerate balanced `Fin 6` sample
   showing that using the `|τ̂_{Wald|x}|` denominator differs strictly from `regWaldCI` and
   `regTwoStageSet`.
4. `errata_efficiency_strict_lt_fails_at_vHatA_zero`: a non-degenerate `Fin 40` sample with
   `0 < V_W`, `0 < V_W^{ReM}`, `0 < V_W^†`, first-stage rejection and `g < 1` in all three
   designs, yet `V̂_A = 0` forces `wald = farSet = {1}`, refuting strict length `<`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2409_13300

/-! ### 1. Gaussian Chebyshev Quantile Bounds and Asymptotic Helpers -/

private lemma one_sub_cdf_gaussianReal_le {c : ℝ} (hc : 0 < c) :
    1 - cdf (gaussianReal 0 1) c ≤ 1 / c ^ 2 := by
  have hcheb := meas_ge_le_variance_div_sq (memLp_id_gaussianReal (μ := 0) (v := 1) 2) hc
  have hm : (gaussianReal 0 1)[id] = 0 := integral_id_gaussianReal
  have hv : Var[id; gaussianReal 0 1] = 1 := variance_id_gaussianReal
  rw [hm, hv] at hcheb
  simp only [sub_zero, id_eq] at hcheb
  have hreal : (gaussianReal 0 1).real {x : ℝ | c ≤ |x|} ≤ 1 / c ^ 2 := by
    rw [Measure.real_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hsub : Set.Ioi c ⊆ {x : ℝ | c ≤ |x|} := fun x hx ↦
    le_trans (Set.mem_Ioi.mp hx).le (le_abs_self x)
  have htail : 1 - cdf (gaussianReal 0 1) c = (gaussianReal 0 1).real (Set.Ioi c) := by
    rw [cdf_eq_real, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  rw [htail]
  exact (measureReal_mono hsub).trans hreal

private lemma stdNormalUpperQuantile_lt_of_inv_sq_lt {α c : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc : 0 < c) (hlt : 1 / c ^ 2 < α) : stdNormalUpperQuantile α < c := by
  have hcdf : cdf (gaussianReal 0 1) (stdNormalUpperQuantile α) < cdf (gaussianReal 0 1) c := by
    rw [cdf_gaussianReal_stdNormalUpperQuantile hα0 hα1]
    linarith [one_sub_cdf_gaussianReal_le hc]
  by_contra! hge
  exact hcdf.not_ge (monotone_cdf (gaussianReal 0 1) hge)

private lemma stdNormalUpperQuantile_pos_of_lt_half {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    0 < stdNormalUpperQuantile α := by
  rw [stdNormalUpperQuantile_apply, ← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩
    (by linarith)

private lemma tendsto_inv_nat_add_two :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)

private lemma tendsto_linear_ratio_nat_add_two {a b : ℝ} (hb : b ≠ 0) :
    Tendsto (fun n : ℕ ↦ a * ((n + 2 : ℕ) : ℝ) / (b * ((n + 2 : ℕ) : ℝ) - 1))
      atTop (𝓝 (a / b)) := by
  have hlim : Tendsto (fun n : ℕ ↦ a / (b - 1 / ((n + 2 : ℕ) : ℝ))) atTop (𝓝 (a / (b - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_inv_nat_add_two) (by simpa)
  rw [sub_zero] at hlim
  refine hlim.congr' (.of_forall fun n ↦ ?_)
  have hm : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  field_simp [hm.ne']

private lemma matrix_one_posDef : (!![(1 : ℝ)]).PosDef := by
  have heq : !![(1 : ℝ)] = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b; fin_cases a; fin_cases b; simp
  rw [heq]
  exact Matrix.PosDef.one

private lemma norm_euclideanSpace_fin1 (c : ℝ) :
    ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ c)‖ = |c| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma sum_fin4_prod {n : ℕ} (g : Fin 4 → ℝ) :
    (∑ p : Fin 4 × Fin (n + 2), g p.1) = ((n + 2 : ℕ) : ℝ) * (g 0 + g 1 + g 2 + g 3) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sum_fin2_prod_block {n : ℕ} (g : Fin 2 → ℝ) :
    (∑ p : Fin 2 × Fin (n + 2), g p.1) = ((n + 2 : ℕ) : ℝ) * (g 0 + g 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sum_fin2_prod_support2 {n : ℕ} (f : Fin 2 × Fin (n + 2) → ℝ)
    (hf : ∀ (b : Fin 2) (j : Fin (n + 2)), ¬ (b = 0 ∧ j.val < 2) → f (b, j) = 0) :
    (∑ p : Fin 2 × Fin (n + 2), f p) = f (0, 0) + f (0, 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have h1 : (∑ j : Fin (n + 2), f (1, j)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hf 1 j (by simp)
  have h0 : (∑ j : Fin (n + 2), f (0, j)) = f (0, 0) + f (0, 1) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : (∑ k : Fin n, f (0, k.succ.succ)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hf 0 k.succ.succ (by
        simp only [Fin.val_succ, not_and, not_lt]; intro _; omega)
    simp only [Fin.succ_zero_eq_one, hrest, add_zero]
  rw [h1, add_zero, h0]

/-! ### 2. Intended-Domain Joint Satisfiability Witness -/

/-- Explicit non-degenerate finite-population sequence on `Fin 4 × Fin (n + 2)` with `K = 1`
covariate jointly inhabiting all standing assumptions (`Assumption1`, `ExclusionRestriction`,
`IsCenteredCovariates`) and regularity conditions (`Condition1`, `Condition3`, `NonDegenerateVarA`,
`NonDegenerateResidualVarA`, `Condition2`), with `0 < popVarA` and `popR2A = 9 / 10`. -/
theorem joint_satisfiability_witness :
    let ι : ℕ → Type := fun n ↦ Fin 4 × Fin (n + 2)
    let n₁ : ℕ → ℕ := fun n ↦ 2 * (n + 2)
    let x : ∀ n, ι n → EuclideanSpace ℝ (Fin 1) := fun _ p ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ if p.1 = 0 ∨ p.1 = 2 then 1 else -1)
    let W₁ : ∀ n, ι n → Bool := fun _ p ↦ decide (p.1 = 0 ∨ p.1 = 1)
    let W₀ : ∀ n, ι n → Bool := fun _ _ ↦ false
    let Y₁ : ∀ n, ι n → ℝ := fun _ p ↦ ![2, 0, 1, -1] p.1
    let Y₀ : ∀ n, ι n → ℝ := fun _ p ↦ ![0, 0, 1, -1] p.1
    Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop ∧
      (∀ n, n₁ n ≤ Fintype.card (ι n)) ∧
      (∀ n, Assumption1 (W₁ n) (W₀ n)) ∧
      (∀ n, ExclusionRestriction (W₁ n) (W₀ n) (Y₁ n) (Y₀ n)) ∧
      (∀ n, IsCenteredCovariates (x n)) ∧
      Condition1 W₁ W₀ ∧
      Condition3 n₁ x Y₁ Y₀ W₁ W₀ ∧
      NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀ ∧
      NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀ ∧
      Condition2 n₁ Y₁ Y₀ W₁ W₀ ∧
      (∀ n, 0 < popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) ∧
      (∀ n, popR2A (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) = 9 / 10) := by
  intro ι n₁ x W₁ W₀ Y₁ Y₀
  have hcard : ∀ n, Fintype.card (ι n) = 4 * (n + 2) := fun n ↦ by
    simp [ι, Fintype.card_prod]
  have hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop := by
    simp_rw [hcard]
    exact tendsto_atTop_mono (fun n ↦ by omega : ∀ n, n + 2 ≤ 4 * (n + 2))
      (tendsto_add_atTop_nat 2)
  have hle : ∀ n, n₁ n ≤ Fintype.card (ι n) := fun n ↦ by
    rw [hcard]; dsimp only [n₁]; omega
  have hA1 : ∀ n, Assumption1 (W₁ n) (W₀ n) := fun n ↦ by
    rw [Assumption1_def]
    refine ⟨⟨(0, 0), by simp [W₁, W₀]⟩, fun i ↦ Bool.false_le _⟩
  have hER : ∀ n, ExclusionRestriction (W₁ n) (W₀ n) (Y₁ n) (Y₀ n) := fun n ↦ by
    rw [ExclusionRestriction_def]
    rintro ⟨b, j⟩ hp
    fin_cases b <;> simp [W₁, W₀, Y₁, Y₀] at hp ⊢
  have hcent : ∀ n, IsCenteredCovariates (x n) := fun n ↦ by
    rw [IsCenteredCovariates_def]; intro k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [fpMean_def, hcard]
    have hs : (∑ p : ι n, x n p 0) = 0 := by
      rw [show (fun p : ι n ↦ x n p 0) =
          fun p : Fin 4 × Fin (n + 2) ↦ (if p.1 = 0 ∨ p.1 = 2 then (1 : ℝ) else -1) from rfl,
        sum_fin4_prod (fun b ↦ if b = 0 ∨ b = 2 then (1 : ℝ) else -1)]
      norm_num
    rw [hs, zero_div]
  have htauW : ∀ n, tauW (W₁ n) (W₀ n) = 1 / 2 := fun n ↦ by
    rw [tauW_def, fpMean_def, fpMean_def, hcard]
    have hs1 : (∑ p : ι n, wReal (W₁ n) p) = 2 * ((n + 2 : ℕ) : ℝ) := by
      simp_rw [wReal_apply]
      rw [sum_fin4_prod (fun b ↦ if decide (b = 0 ∨ b = 1) = true then (1 : ℝ) else 0)]
      norm_num; ring
    have hs0 : (∑ p : ι n, wReal (W₀ n) p) = 0 := by
      simp [wReal_apply, W₀]
    rw [hs1, hs0, Nat.cast_mul]
    have hm : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    push_cast; field_simp [hm.ne']; ring
  have hc1 : Condition1 W₁ W₀ := by
    rw [Condition1_def]
    exact ⟨1 / 2, by norm_num, .of_forall fun n ↦ by rw [htauW n]⟩
  have hlate : ∀ n, complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) = 1 := fun n ↦ by
    rw [complierLATE_def, htauW n, tauY_def, fpMean_def, fpMean_def, hcard]
    have hy1 : (∑ p : ι n, Y₁ n p) = 2 * ((n + 2 : ℕ) : ℝ) := by
      rw [sum_fin4_prod (fun b ↦ (![2, 0, 1, -1] : Fin 4 → ℝ) b)]
      norm_num; ring
    have hy0 : (∑ p : ι n, Y₀ n p) = 0 := by
      rw [sum_fin4_prod (fun b ↦ (![0, 0, 1, -1] : Fin 4 → ℝ) b)]; norm_num
    rw [hy1, hy0, Nat.cast_mul]
    have hm : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    push_cast; field_simp [hm.ne']; ring
  have hA1_val : ∀ n (p : ι n),
      adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) p =
        (![1, -1, 1, -1] : Fin 4 → ℝ) p.1 := fun n ⟨b, j⟩ ↦ by
    rw [adjPot_apply, hlate n, wReal_apply]
    fin_cases b <;> simp [Y₁, W₁]; norm_num
  have hA0_val : ∀ n (p : ι n),
      adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) p =
        (![0, 0, 1, -1] : Fin 4 → ℝ) p.1 := fun n ⟨b, j⟩ ↦ by
    rw [adjPot_apply, hlate n, wReal_apply]
    fin_cases b <;> simp [Y₀, W₀]
  have hx_val : ∀ n (p : ι n), x n p 0 = (![1, -1, 1, -1] : Fin 4 → ℝ) p.1 := fun n ⟨b, j⟩ ↦ by
    fin_cases b <;> simp [x]
  have hmA1 : ∀ n,
      fpMean (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) = 0 := fun n ↦ by
    rw [fpMean_def]; simp_rw [hA1_val n]
    rw [sum_fin4_prod (fun b ↦ (![1, -1, 1, -1] : Fin 4 → ℝ) b)]; norm_num
  have hmA0 : ∀ n,
      fpMean (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) = 0 := fun n ↦ by
    rw [fpMean_def]; simp_rw [hA0_val n]
    rw [sum_fin4_prod (fun b ↦ (![0, 0, 1, -1] : Fin 4 → ℝ) b)]; norm_num
  have hmdiff : ∀ n,
      fpMean (fun p ↦ adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) p -
        adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) p) = 0 := fun n ↦ by
    rw [fpMean_sub, hmA1 n, hmA0 n, sub_zero]
  have hmX : ∀ n, fpMean (fun p ↦ x n p 0) = 0 := fun n ↦
    (IsCenteredCovariates_def (x n)).mp (hcent n) 0
  have hvA1 : ∀ n,
      fpVar (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) =
        4 * ((n + 2 : ℕ) : ℝ) / (4 * ((n + 2 : ℕ) : ℝ) - 1) := fun n ↦ by
    rw [fpVar_eq_sum_sq, hmA1 n, hcard]
    simp_rw [sub_zero, hA1_val n]
    rw [sum_fin4_prod (fun b ↦ (![1, -1, 1, -1] : Fin 4 → ℝ) b ^ 2)]; push_cast; ring
  have hvA0 : ∀ n,
      fpVar (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) =
        2 * ((n + 2 : ℕ) : ℝ) / (4 * ((n + 2 : ℕ) : ℝ) - 1) := fun n ↦ by
    rw [fpVar_eq_sum_sq, hmA0 n, hcard]
    simp_rw [sub_zero, hA0_val n]
    rw [sum_fin4_prod (fun b ↦ (![0, 0, 1, -1] : Fin 4 → ℝ) b ^ 2)]; push_cast; ring
  have hvAdiff : ∀ n,
      fpVar (fun p ↦ adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) p -
        adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) p) =
        2 * ((n + 2 : ℕ) : ℝ) / (4 * ((n + 2 : ℕ) : ℝ) - 1) := fun n ↦ by
    rw [fpVar_eq_sum_sq, hmdiff n, hcard]
    simp_rw [sub_zero, hA1_val n, hA0_val n]
    rw [sum_fin4_prod (fun b ↦ ((![1, -1, 1, -1] : Fin 4 → ℝ) b - ![0, 0, 1, -1] b) ^ 2)]
    push_cast; ring
  have hcovXX : ∀ n, covMatrixX (x n) 0 0 =
      4 * ((n + 2 : ℕ) : ℝ) / (4 * ((n + 2 : ℕ) : ℝ) - 1) := fun n ↦ by
    rw [covMatrixX_apply, fpCov_def, hmX n, hcard]
    simp_rw [sub_zero, hx_val n]
    rw [sum_fin4_prod (fun b ↦ (![1, -1, 1, -1] : Fin 4 → ℝ) b * ![1, -1, 1, -1] b)]
    push_cast; ring
  have hcovA1X : ∀ n,
      fpCovQX (adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) 0 =
        4 * ((n + 2 : ℕ) : ℝ) / (4 * ((n + 2 : ℕ) : ℝ) - 1) := fun n ↦ by
    rw [fpCovQX_apply, fpCov_def, hmA1 n, hmX n, hcard]
    simp_rw [sub_zero, hA1_val n, hx_val n]
    rw [sum_fin4_prod (fun b ↦ (![1, -1, 1, -1] : Fin 4 → ℝ) b * ![1, -1, 1, -1] b)]
    push_cast; ring
  have hcovA0X : ∀ n,
      fpCovQX (adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n) 0 =
        2 * ((n + 2 : ℕ) : ℝ) / (4 * ((n + 2 : ℕ) : ℝ) - 1) := fun n ↦ by
    rw [fpCovQX_apply, fpCov_def, hmA0 n, hmX n, hcard]
    simp_rw [sub_zero, hA0_val n, hx_val n]
    rw [sum_fin4_prod (fun b ↦ (![0, 0, 1, -1] : Fin 4 → ℝ) b * ![1, -1, 1, -1] b)]
    push_cast; ring
  have hcovAdiffX : ∀ n,
      fpCovQX (fun p ↦ adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) p -
        adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) p) (x n) 0 =
        2 * ((n + 2 : ℕ) : ℝ) / (4 * ((n + 2 : ℕ) : ℝ) - 1) := fun n ↦ by
    rw [fpCovQX_apply, fpCov_def, hmdiff n, hmX n, hcard]
    simp_rw [sub_zero, hA1_val n, hA0_val n, hx_val n]
    rw [sum_fin4_prod (fun b ↦ ((![1, -1, 1, -1] : Fin 4 → ℝ) b - ![0, 0, 1, -1] b) *
      ![1, -1, 1, -1] b)]
    push_cast; ring
  have hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_)
    dsimp only [n₁]; rw [hcard]; push_cast
    have hm : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    field_simp [hm.ne']; norm_num
  have hmax_bd : ∀ (u : ∀ n, ι n → ℝ), (∀ n p, u n p ^ 2 ≤ 1) →
      Tendsto (fun n ↦ fpMaxSq (u n) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 0) := by
    intro u hu
    refine squeeze_zero' (.of_forall fun n ↦ div_nonneg (fpMaxSq_nonneg _) (Nat.cast_nonneg _))
      (.of_forall fun n ↦ ?_) tendsto_inv_nat_add_two
    rw [hcard, Nat.cast_mul]
    have hm : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    refine div_le_div₀ (by positivity) ((fpMaxSq_le_iff zero_le_one).mpr (hu n))
      hm (by push_cast; linarith)
  have hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀ :=
    { prop_limit := ⟨1 / 2, by norm_num, hprop⟩
      var_A₁_limit := ⟨1, by
        simp_rw [hvA1]
        simpa [show (4 : ℝ) / 4 = 1 by norm_num] using
          tendsto_linear_ratio_nat_add_two (a := 4) (b := 4) (by norm_num)⟩
      var_A₀_limit := ⟨1 / 2, by
        simp_rw [hvA0]
        simpa [show (2 : ℝ) / 4 = 1 / 2 by norm_num] using
          tendsto_linear_ratio_nat_add_two (a := 2) (b := 4) (by norm_num)⟩
      var_Adiff_limit := ⟨1 / 2, by
        simp_rw [hvAdiff]
        simpa [show (2 : ℝ) / 4 = 1 / 2 by norm_num] using
          tendsto_linear_ratio_nat_add_two (a := 2) (b := 4) (by norm_num)⟩
      cov_X_limit := ⟨!![1], matrix_one_posDef, by
        refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
        obtain rfl : a = 0 := Subsingleton.elim _ _
        obtain rfl : b = 0 := Subsingleton.elim _ _
        simp_rw [hcovXX]
        simpa [show (4 : ℝ) / 4 = 1 by norm_num] using
          tendsto_linear_ratio_nat_add_two (a := 4) (b := 4) (by norm_num)⟩
      cov_A₁X_limit := ⟨fun _ ↦ 1, by
        refine tendsto_pi_nhds.mpr fun k ↦ ?_
        obtain rfl : k = 0 := Subsingleton.elim _ _
        simp_rw [hcovA1X]
        simpa [show (4 : ℝ) / 4 = 1 by norm_num] using
          tendsto_linear_ratio_nat_add_two (a := 4) (b := 4) (by norm_num)⟩
      cov_A₀X_limit := ⟨fun _ ↦ 1 / 2, by
        refine tendsto_pi_nhds.mpr fun k ↦ ?_
        obtain rfl : k = 0 := Subsingleton.elim _ _
        simp_rw [hcovA0X]
        simpa [show (2 : ℝ) / 4 = 1 / 2 by norm_num] using
          tendsto_linear_ratio_nat_add_two (a := 2) (b := 4) (by norm_num)⟩
      max_A₁_decay := hmax_bd _ fun n ⟨b, _⟩ ↦ by
        rw [hmA1 n, sub_zero, hA1_val n]; fin_cases b <;> norm_num
      max_A₀_decay := hmax_bd _ fun n ⟨b, _⟩ ↦ by
        rw [hmA0 n, sub_zero, hA0_val n]; fin_cases b <;> norm_num
      max_X_decay := hmax_bd _ fun n p ↦ by
        dsimp only [x]; rw [norm_euclideanSpace_fin1]; split_ifs <;> norm_num }
  have hpopA : ∀ n, popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) =
      5 / (2 * (4 * ((n + 2 : ℕ) : ℝ) - 1)) := fun n ↦ by
    rw [popVarA_def, neymanVar_def, hvA1 n, hvA0 n, hvAdiff n, hcard]
    dsimp only [n₁]
    have hsub : 4 * (n + 2) - 2 * (n + 2) = 2 * (n + 2) := by omega
    rw [hsub]; push_cast
    have hmpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hm : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hden : 0 < 4 * ((n + 2 : ℕ) : ℝ) - 1 := by linarith
    field_simp [hmpos.ne', hden.ne']; ring
  have hcovX_inv : ∀ n, (covMatrixX (x n))⁻¹ 0 0 =
      (4 * ((n + 2 : ℕ) : ℝ) - 1) / (4 * ((n + 2 : ℕ) : ℝ)) := fun n ↦ by
    have hmul : (Matrix.of fun (_ _ : Fin 1) ↦
        (4 * ((n + 2 : ℕ) : ℝ) - 1) / (4 * ((n + 2 : ℕ) : ℝ))) * covMatrixX (x n) = 1 := by
      ext a b
      obtain rfl : a = 0 := Subsingleton.elim _ _
      obtain rfl : b = 0 := Subsingleton.elim _ _
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply, ↓reduceIte]
      rw [hcovXX n]
      have hmpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hm : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
      have hden : 0 < 4 * ((n + 2 : ℕ) : ℝ) - 1 := by linarith
      field_simp [hmpos.ne', hden.ne']
    rw [Matrix.inv_eq_left_inv hmul]; simp
  have hpopAx : ∀ n, popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) =
      9 / (4 * (4 * ((n + 2 : ℕ) : ℝ) - 1)) := fun n ↦ by
    rw [popVarAx_def, fpVarProj_def, fpVarProj_def, fpVarProj_def]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hcovX_inv n, hcovA1X n, hcovA0X n,
      hcovAdiffX n, hcard]
    dsimp only [n₁]
    have hsub : 4 * (n + 2) - 2 * (n + 2) = 2 * (n + 2) := by omega
    rw [hsub]; push_cast
    have hmpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hm : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hden : 0 < 4 * ((n + 2 : ℕ) : ℝ) - 1 := by linarith
    field_simp [hmpos.ne', hden.ne']; ring
  have hndA : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀ := by
    rw [NonDegenerateVarA_def]
    refine ⟨2, by norm_num, .of_forall fun n ↦ ?_⟩
    rw [hcard, hpopA n, Nat.cast_mul, Nat.cast_ofNat]
    have hm : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hden : 0 < 4 * ((n + 2 : ℕ) : ℝ) - 1 := by linarith
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  have hndRes : NonDegenerateResidualVarA n₁ x Y₁ Y₀ W₁ W₀ := by
    rw [NonDegenerateResidualVarA_def]
    refine ⟨1 / 5, by norm_num, .of_forall fun n ↦ ?_⟩
    rw [hcard, hpopA n, hpopAx n, Nat.cast_mul, Nat.cast_ofNat]
    have hm : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hden : 0 < 4 * ((n + 2 : ℕ) : ℝ) - 1 := by linarith
    have hsimp : 4 * ((n + 2 : ℕ) : ℝ) *
        (5 / (2 * (4 * ((n + 2 : ℕ) : ℝ) - 1)) - 9 / (4 * (4 * ((n + 2 : ℕ) : ℝ) - 1))) =
        ((n + 2 : ℕ) : ℝ) / (4 * ((n + 2 : ℕ) : ℝ) - 1) := by
      field_simp [hden.ne']; ring
    rw [hsimp, le_div_iff₀ hden]
    linarith
  have hc2 : Condition2 n₁ Y₁ Y₀ W₁ W₀ := hc3.toCondition2 hndA hnN hle
  have hpop_pos : ∀ n, 0 < popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) := fun n ↦ by
    rw [hpopA n]
    have hm : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hden : 0 < 4 * ((n + 2 : ℕ) : ℝ) - 1 := by linarith
    positivity
  have hr2_eq : ∀ n, popR2A (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) = 9 / 10 := fun n ↦ by
    rw [popR2A_def, hpopAx n, hpopA n]
    have hm : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hden : 0 < 4 * ((n + 2 : ℕ) : ℝ) - 1 := by linarith
    field_simp [hden.ne']; norm_num
  exact ⟨hnN, hle, hA1, hER, hcent, hc1, hc3, hndA, hndRes, hc2, hpop_pos, hr2_eq⟩

/-! ### 3. Errata Disproof 1: Condition 3 Without Non-Degenerate Limiting Variance -/

/-- Counterexample on `Fin 2 × Fin (n + 2)` proving that `Condition3` (even with `0 < popVarA`
for every `n`, `Assumption1`, `ExclusionRestriction`, and `IsCenteredCovariates`) does not
imply `NonDegenerateVarA` or `Condition2` without the non-degenerate limiting variance guard. -/
theorem errata_condition3_without_nondegenerate_varA :
    let ι : ℕ → Type := fun n ↦ Fin 2 × Fin (n + 2)
    let n₁ : ℕ → ℕ := fun n ↦ n + 2
    let x : ∀ n, ι n → EuclideanSpace ℝ (Fin 1) := fun _ p ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ if p.1 = 0 then 1 else -1)
    let W₁ : ∀ n, ι n → Bool := fun _ p ↦ decide (p.1 = 0 ∧ p.2.val < 2)
    let W₀ : ∀ n, ι n → Bool := fun _ _ ↦ false
    let Y₁ : ∀ n, ι n → ℝ := fun _ p ↦
      if p.1 = 0 ∧ p.2.val = 0 then 1 else if p.1 = 0 ∧ p.2.val = 1 then -1 else 0
    let Y₀ : ∀ n, ι n → ℝ := fun _ _ ↦ 0
    Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop ∧
      (∀ n, n₁ n ≤ Fintype.card (ι n)) ∧
      (∀ n, Assumption1 (W₁ n) (W₀ n)) ∧
      (∀ n, ExclusionRestriction (W₁ n) (W₀ n) (Y₁ n) (Y₀ n)) ∧
      (∀ n, IsCenteredCovariates (x n)) ∧
      (∀ n, 0 < popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) ∧
      Condition3 n₁ x Y₁ Y₀ W₁ W₀ ∧
      ¬ NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀ ∧
      ¬ Condition2 n₁ Y₁ Y₀ W₁ W₀ := by
  intro ι n₁ x W₁ W₀ Y₁ Y₀
  have hcard : ∀ n, Fintype.card (ι n) = 2 * (n + 2) := fun n ↦ by
    simp [ι, Fintype.card_prod]
  have hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop := by
    simp_rw [hcard]
    exact tendsto_atTop_mono (fun n ↦ by omega : ∀ n, n + 2 ≤ 2 * (n + 2))
      (tendsto_add_atTop_nat 2)
  have hle : ∀ n, n₁ n ≤ Fintype.card (ι n) := fun n ↦ by
    rw [hcard]; dsimp only [n₁]; omega
  have hA1 : ∀ n, Assumption1 (W₁ n) (W₀ n) := fun n ↦ by
    rw [Assumption1_def]
    refine ⟨⟨(0, 0), by simp [W₁, W₀]⟩, fun i ↦ Bool.false_le _⟩
  have hER : ∀ n, ExclusionRestriction (W₁ n) (W₀ n) (Y₁ n) (Y₀ n) := fun n ↦ by
    rw [ExclusionRestriction_def]
    rintro ⟨b, j⟩ hp
    have hnot : ¬ (b = 0 ∧ j.val < 2) := by
      intro h; simp [W₁, W₀, h] at hp; omega
    have h1 : ¬ (b = 0 ∧ j = 0) := fun ⟨hb, hj⟩ ↦ hnot ⟨hb, by simp [hj]⟩
    have h2 : ¬ (b = 0 ∧ j.val = 1) := fun ⟨hb, hj⟩ ↦ hnot ⟨hb, by omega⟩
    simp [Y₁, Y₀, h1, h2]
  have hcent : ∀ n, IsCenteredCovariates (x n) := fun n ↦ by
    rw [IsCenteredCovariates_def]; intro k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [fpMean_def, hcard]
    have hs : (∑ p : ι n, x n p 0) = 0 := by
      rw [show (fun p : ι n ↦ x n p 0) =
          fun p : Fin 2 × Fin (n + 2) ↦ (if p.1 = 0 then (1 : ℝ) else -1) from rfl,
        sum_fin2_prod_block (fun b ↦ if b = 0 then (1 : ℝ) else -1)]
      norm_num
    rw [hs, zero_div]
  have htauY : ∀ n, tauY (Y₁ n) (Y₀ n) = 0 := fun n ↦ by
    rw [tauY_def, fpMean_def, fpMean_def, hcard]
    have hs1 : (∑ p : ι n, Y₁ n p) = 0 := by
      rw [sum_fin2_prod_support2 (Y₁ n) fun b j hnot ↦ by
        have h1 : ¬ (b = 0 ∧ j = 0) := fun ⟨hb, hj⟩ ↦ hnot ⟨hb, by simp [hj]⟩
        have h2 : ¬ (b = 0 ∧ j.val = 1) := fun ⟨hb, hj⟩ ↦ hnot ⟨hb, by omega⟩
        simp [Y₁, h1, h2]]
      simp [Y₁]
    have hs0 : (∑ p : ι n, Y₀ n p) = 0 := by simp [Y₀]
    rw [hs1, hs0, zero_div, sub_zero]
  have hlate : ∀ n, complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) = 0 := fun n ↦ by
    rw [complierLATE_def, htauY n, zero_div]
  have hA1_eq : ∀ n,
      adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) = Y₁ n := fun n ↦ by
    ext p; rw [adjPot_apply, hlate n, zero_mul, sub_zero]
  have hA0_eq : ∀ n,
      adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) = 0 := fun n ↦ by
    ext p; rw [adjPot_apply, hlate n, zero_mul, sub_zero]; rfl
  have hmY1 : ∀ n, fpMean (Y₁ n) = 0 := fun n ↦ by
    rw [fpMean_def]
    have hs1 : (∑ p : ι n, Y₁ n p) = 0 := by
      rw [sum_fin2_prod_support2 (Y₁ n) fun b j hnot ↦ by
        have h1 : ¬ (b = 0 ∧ j = 0) := fun ⟨hb, hj⟩ ↦ hnot ⟨hb, by simp [hj]⟩
        have h2 : ¬ (b = 0 ∧ j.val = 1) := fun ⟨hb, hj⟩ ↦ hnot ⟨hb, by omega⟩
        simp [Y₁, h1, h2]]
      simp [Y₁]
    rw [hs1, zero_div]
  have hvY1 : ∀ n, fpVar (Y₁ n) = 2 / (2 * ((n + 2 : ℕ) : ℝ) - 1) := fun n ↦ by
    rw [fpVar_eq_sum_sq, hmY1 n, hcard]
    simp_rw [sub_zero]
    rw [sum_fin2_prod_support2 (fun p ↦ Y₁ n p ^ 2) fun b j hnot ↦ by
      have h1 : ¬ (b = 0 ∧ j = 0) := fun ⟨hb, hj⟩ ↦ hnot ⟨hb, by simp [hj]⟩
      have h2 : ¬ (b = 0 ∧ j.val = 1) := fun ⟨hb, hj⟩ ↦ hnot ⟨hb, by omega⟩
      simp [Y₁, h1, h2]]
    simp [Y₁]; ring
  have hcovY1X : ∀ n, fpCovQX (Y₁ n) (x n) 0 = 0 := fun n ↦ by
    rw [fpCovQX_apply, fpCov_def, hmY1 n, (IsCenteredCovariates_def (x n)).mp (hcent n) 0]
    simp_rw [sub_zero]
    rw [sum_fin2_prod_support2 (fun p ↦ Y₁ n p * x n p 0) fun b j hnot ↦ by
      have h1 : ¬ (b = 0 ∧ j = 0) := fun ⟨hb, hj⟩ ↦ hnot ⟨hb, by simp [hj]⟩
      have h2 : ¬ (b = 0 ∧ j.val = 1) := fun ⟨hb, hj⟩ ↦ hnot ⟨hb, by omega⟩
      simp [Y₁, h1, h2]]
    simp [Y₁, x]
  have hx_val : ∀ n (p : ι n), x n p 0 = if p.1 = 0 then (1 : ℝ) else -1 := fun _ _ ↦ rfl
  have hcovXX : ∀ n, covMatrixX (x n) 0 0 =
      2 * ((n + 2 : ℕ) : ℝ) / (2 * ((n + 2 : ℕ) : ℝ) - 1) := fun n ↦ by
    rw [covMatrixX_apply, fpCov_def, (IsCenteredCovariates_def (x n)).mp (hcent n) 0, hcard]
    simp_rw [sub_zero, hx_val n]
    rw [sum_fin2_prod_block (fun b ↦ (if b = 0 then (1 : ℝ) else -1) *
      (if b = 0 then (1 : ℝ) else -1))]
    push_cast; ring
  have hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_)
    dsimp only [n₁]; rw [hcard]; push_cast
    have hm : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    field_simp [hm.ne']
  have hvar_to_zero : Tendsto (fun n ↦ 2 / (2 * ((n + 2 : ℕ) : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)).const_mul_atTop
        two_pos |>.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
  have hmax_bd : ∀ (u : ∀ n, ι n → ℝ), (∀ n p, u n p ^ 2 ≤ 1) →
      Tendsto (fun n ↦ fpMaxSq (u n) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 0) := by
    intro u hu
    refine squeeze_zero' (.of_forall fun n ↦ div_nonneg (fpMaxSq_nonneg _) (Nat.cast_nonneg _))
      (.of_forall fun n ↦ ?_) tendsto_inv_nat_add_two
    rw [hcard, Nat.cast_mul]
    have hm : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    refine div_le_div₀ (by positivity) ((fpMaxSq_le_iff zero_le_one).mpr (hu n))
      hm (by push_cast; linarith)
  have hc3 : Condition3 n₁ x Y₁ Y₀ W₁ W₀ :=
    { prop_limit := ⟨1 / 2, by norm_num, hprop⟩
      var_A₁_limit := ⟨0, by simp_rw [hA1_eq, hvY1]; exact hvar_to_zero⟩
      var_A₀_limit := ⟨0, by
        simp_rw [hA0_eq, fpVar_def, fpCov_def, fpMean_def]; simp⟩
      var_Adiff_limit := ⟨0, by
        simp_rw [hA1_eq, hA0_eq, Pi.zero_apply, sub_zero, hvY1]; exact hvar_to_zero⟩
      cov_X_limit := ⟨!![1], matrix_one_posDef, by
        refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
        obtain rfl : a = 0 := Subsingleton.elim _ _
        obtain rfl : b = 0 := Subsingleton.elim _ _
        simp_rw [hcovXX]
        simpa [show (2 : ℝ) / 2 = 1 by norm_num] using
          tendsto_linear_ratio_nat_add_two (a := 2) (b := 2) (by norm_num)⟩
      cov_A₁X_limit := ⟨fun _ ↦ 0, by
        refine tendsto_pi_nhds.mpr fun k ↦ ?_
        obtain rfl : k = 0 := Subsingleton.elim _ _
        simp_rw [hA1_eq, hcovY1X]; exact tendsto_const_nhds⟩
      cov_A₀X_limit := ⟨fun _ ↦ 0, by
        refine tendsto_pi_nhds.mpr fun k ↦ ?_
        obtain rfl : k = 0 := Subsingleton.elim _ _
        simp_rw [hA0_eq, fpCovQX_apply, fpCov_def, fpMean_def]; simp⟩
      max_A₁_decay := hmax_bd _ fun n p ↦ by
        rw [hA1_eq n, hmY1 n, sub_zero]; dsimp only [Y₁]; split_ifs <;> norm_num
      max_A₀_decay := hmax_bd _ fun n p ↦ by
        rw [hA0_eq n]; simp [fpMean_def]
      max_X_decay := hmax_bd _ fun n p ↦ by
        dsimp only [x]; rw [norm_euclideanSpace_fin1]; split_ifs <;> norm_num }
  have hpopA : ∀ n, popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) =
      1 / (((n + 2 : ℕ) : ℝ) * (2 * ((n + 2 : ℕ) : ℝ) - 1)) := fun n ↦ by
    rw [popVarA_def, neymanVar_def, hA1_eq n, hA0_eq n, hcard]
    dsimp only [n₁]
    have hv0 : fpVar (0 : ι n → ℝ) = 0 := by simp [fpVar_def, fpCov_def, fpMean_def]
    have hdiff : (fun i : ι n ↦ Y₁ n i - (0 : ι n → ℝ) i) = Y₁ n := by ext; simp
    rw [hv0, zero_div, add_zero, hdiff, hvY1 n]; push_cast
    have hmpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hm : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hden : 0 < 2 * ((n + 2 : ℕ) : ℝ) - 1 := by linarith
    field_simp [hmpos.ne', hden.ne']; ring
  have hpop_pos : ∀ n, 0 < popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) := fun n ↦ by
    rw [hpopA n]
    have hm : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hden : 0 < 2 * ((n + 2 : ℕ) : ℝ) - 1 := by linarith
    positivity
  have hnot_nd : ¬ NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀ := by
    rw [NonDegenerateVarA_def]
    rintro ⟨δ, hδ, hev⟩
    have hNvar : Tendsto (fun n ↦
        (Fintype.card (ι n) : ℝ) * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
        atTop (𝓝 0) := by
      refine hvar_to_zero.congr' (.of_forall fun n ↦ ?_)
      dsimp only
      rw [hcard, hpopA n, Nat.cast_mul]
      have hmpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hm : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
      have hden : 0 < 2 * ((n + 2 : ℕ) : ℝ) - 1 := by linarith
      field_simp [hmpos.ne', hden.ne']; norm_num
    have hle0 : δ ≤ 0 := ge_of_tendsto hNvar hev
    linarith
  have hnot_c2 : ¬ Condition2 n₁ Y₁ Y₀ W₁ W₀ := by
    intro hc2
    have hlind0 := hc2.lindeberg_true
    have hmax1 : ∀ n, fpMaxSq (fun i ↦ Y₁ n i - fpMean (Y₁ n)) = 1 := fun n ↦ by
      refine le_antisymm ((fpMaxSq_le_iff zero_le_one).mpr fun p ↦ ?_) ?_
      · rw [hmY1 n, sub_zero]; dsimp only [Y₁]; split_ifs <;> norm_num
      · have hs := sq_le_fpMaxSq (fun p ↦ Y₁ n p - fpMean (Y₁ n)) (0, 0)
        rw [hmY1 n] at hs ⊢
        have hval : (Y₁ n (0, 0) - 0) ^ 2 = 1 := by simp [Y₁]
        exact hval ▸ hs
    have hlind2 : Tendsto (fun n ↦
        let A₁ := adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
        fpMaxSq (fun i ↦ A₁ i - fpMean A₁) /
          (((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 *
            popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) atTop (𝓝 2) := by
      have hlim : Tendsto (fun n : ℕ ↦ 2 - 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 (2 - 0)) :=
        tendsto_const_nhds.sub tendsto_inv_nat_add_two
      rw [sub_zero] at hlim
      refine hlim.congr' (.of_forall fun n ↦ ?_)
      dsimp only
      rw [hA1_eq n, hmax1 n, hpopA n, hcard]
      dsimp only [n₁]
      have hmin : min (n + 2) (2 * (n + 2) - (n + 2)) = n + 2 := by omega
      rw [hmin]
      have hmpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hm : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
      have hden : 0 < 2 * ((n + 2 : ℕ) : ℝ) - 1 := by linarith
      field_simp [hmpos.ne', hden.ne']
    have heq20 : (2 : ℝ) = 0 := tendsto_nhds_unique hlind2 hlind0
    norm_num at heq20
  exact ⟨hnN, hle, hA1, hER, hcent, hpop_pos, hc3, hnot_nd, hnot_c2⟩

/-! ### 4. Errata Disproof 2: Displayed `|τ̂_{Wald|x}|` Denominator Discrepancy (`Fin 6`) -/

private def fin6Ginv : Matrix (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
  Matrix.fromBlocks (Matrix.of fun r c ↦ (![![1 / 3, -(1 / 3)], ![-(1 / 3), 2 / 3]]) r c) 0 0
    (Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1 / 2) (Matrix.of fun _ _ ↦ -(1 / 2))
      (Matrix.of fun _ _ ↦ -(1 / 2)) (Matrix.of fun _ _ ↦ 1))

private lemma fin6_gram_left_inv :
    let Z : Fin 6 → Bool := ![true, true, true, false, false, false]
    let x : Fin 6 → EuclideanSpace ℝ (Fin 1) := fun i ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ ![(-1 : ℝ), 0, 1, -1, 0, 1] i)
    fin6Ginv * gramMatrix (interactionDesign Z x) = 1 := by
  intro Z x
  ext r c; rcases r with (r | (r | r)) <;> rcases c with (c | (c | c)) <;>
    fin_cases r <;> fin_cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.isValue, fin6Ginv, gramMatrix_apply, Fin.sum_univ_six, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply, interactionDesign_apply_inl_zero,
      interactionDesign_apply_inl_one, interactionDesign_apply_inr_inl,
      interactionDesign_apply_inr_inr, Z, x] <;> norm_num

/-- Non-degenerate balanced `Fin 6` witness showing that using `|τ̂_{Wald|x}|` in the displayed
standard-error denominator yields a strictly different interval from `regWaldCI` and
`regTwoStageSet` (which use `|τ̂_{W|x}|`). -/
theorem errata_regTwoStage_l512_denominator_discrepancy :
    let Z : Fin 6 → Bool := ![true, true, true, false, false, false]
    let x : Fin 6 → EuclideanSpace ℝ (Fin 1) := fun i ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ ![(-1 : ℝ), 0, 1, -1, 0, 1] i)
    let W₁ : Fin 6 → Bool := ![true, true, false, false, false, false]
    let W₀ : Fin 6 → Bool := ![false, false, false, false, false, false]
    let Y₁ : Fin 6 → ℝ := ![2, 6, 0, 0, 0, 0]
    let Y₀ : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 0]
    let pPlus : ℝ := 1 / 10
    let α : ℝ := 1 / 10
    let γ : ℝ := 1 / 10
    let Yobs := obsValue Z Y₁ Y₀
    let Wobs := obsValue Z (wReal W₁) (wReal W₀)
    let τHat := tauHatWaldReg Z x Y₁ Y₀ W₁ W₀
    let vY := regVarEst 0 Z x Yobs
    let vW := regVarEst 0 Z x Wobs
    let cYW := regCovEst 0 Z x Yobs Wobs
    let l512Set := waldInterval τHat
      (√(vY - 2 * τHat * cYW + τHat ^ 2 * vW) / |τHat|)
      (stdNormalUpperQuantile (α / 2))
    Assumption1 W₁ W₀ ∧
      ExclusionRestriction W₁ W₀ Y₁ Y₀ ∧
      IsCenteredCovariates x ∧
      pPlus ∈ Ioo (0 : ℝ) 1 ∧
      α ∈ Ioo (0 : ℝ) 1 ∧
      γ ∈ Ioo (0 : ℝ) 1 ∧
      IsUnit (gramMatrix (interactionDesign Z x)).det ∧
      stdNormalUpperQuantile γ < regTestStat 0 Z x W₁ W₀ pPlus ∧
      regTwoStageSet 0 Z x Y₁ Y₀ W₁ W₀ pPlus α γ = regWaldCI 0 Z x Y₁ Y₀ W₁ W₀ α ∧
      l512Set ≠ regWaldCI 0 Z x Y₁ Y₀ W₁ W₀ α ∧
      l512Set ≠ regTwoStageSet 0 Z x Y₁ Y₀ W₁ W₀ pPlus α γ := by
  intro Z x W₁ W₀ Y₁ Y₀ pPlus α γ Yobs Wobs τHat vY vW cYW l512Set
  let X := interactionDesign Z x
  have hmul : fin6Ginv * gramMatrix X = 1 := fin6_gram_left_inv
  have hunit : IsUnit (gramMatrix X).det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hdet
    exact zero_ne_one hdet
  have hGinv : (gramMatrix X)⁻¹ = fin6Ginv := Matrix.inv_eq_left_inv hmul
  have hA1 : Assumption1 W₁ W₀ := by
    rw [Assumption1_def]; refine ⟨⟨0, by decide⟩, fun i ↦ by fin_cases i <;> decide⟩
  have hER : ExclusionRestriction W₁ W₀ Y₁ Y₀ := by
    rw [ExclusionRestriction_def]; intro i hi
    fin_cases i <;> simp [W₁, W₀, Y₁, Y₀] at hi ⊢
  have hcent : IsCenteredCovariates x := by
    rw [IsCenteredCovariates_def]; intro k; fin_cases k
    rw [fpMean_def, Fin.sum_univ_six]; norm_num [x]
  have hproj_eq : ∀ i : Fin 6,
      X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ Pi.single (Sum.inl (1 : Fin 2)) (1 : ℝ)) =
        if (i : ℕ) < 3 then 1 / 3 else -(1 / 3) := fun i ↦ by
    rw [hGinv]; fin_cases i <;>
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, Pi.single_apply, fin6Ginv, X, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.zero_apply, interactionDesign_apply_inl_zero,
        interactionDesign_apply_inl_one, interactionDesign_apply_inr_inl,
        interactionDesign_apply_inr_inr, Z, x] <;> norm_num
  have hestW : multipleOlsEstimate X Wobs = Sum.elim ![0, 2 / 3] (Sum.elim ![0] ![-(1 / 2)]) := by
    ext c; rw [multipleOlsEstimate_apply, hGinv]; rcases c with (c | (c | c)) <;> fin_cases c <;>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, Matrix.transpose_apply, Fin.sum_univ_six, fin6Ginv, X,
        Wobs, obsValue_apply, wReal_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply,
        interactionDesign_apply_inl_zero, interactionDesign_apply_inl_one,
        interactionDesign_apply_inr_inl, interactionDesign_apply_inr_inr, Z, x, W₁, W₀] <;>
      norm_num
  have hestY : multipleOlsEstimate X Yobs = Sum.elim ![0, 8 / 3] (Sum.elim ![0] ![-1]) := by
    ext c; rw [multipleOlsEstimate_apply, hGinv]; rcases c with (c | (c | c)) <;> fin_cases c <;>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, Matrix.transpose_apply, Fin.sum_univ_six, fin6Ginv, X,
        Yobs, obsValue_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply,
        interactionDesign_apply_inl_zero, interactionDesign_apply_inl_one,
        interactionDesign_apply_inr_inl, interactionDesign_apply_inr_inr, Z, x, Y₁, Y₀] <;>
      norm_num
  have hregW : regEst Z x Wobs = 2 / 3 := by rw [regEst_def, hestW]; norm_num
  have hregY : regEst Z x Yobs = 8 / 3 := by rw [regEst_def, hestY]; norm_num
  have hτHat : τHat = 4 := by
    dsimp only [τHat]; rw [tauHatWaldReg_def, hregY, hregW]; norm_num
  have hresW : multipleOlsResidual X Wobs = ![-(1 / 6), 1 / 3, -(1 / 6), 0, 0, 0] := by
    ext i; rw [multipleOlsResidual_apply, hestW]; fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, X, Wobs, obsValue_apply, wReal_apply,
        interactionDesign_apply_inl_zero, interactionDesign_apply_inl_one,
        interactionDesign_apply_inr_inl, interactionDesign_apply_inr_inr, Z, x, W₁, W₀] <;>
      norm_num
  have hvW_eq : vW = 1 / 54 := by
    dsimp only [vW]; rw [regVarEst_def]
    have h1 : hcCovMatrix 0 X Wobs (Sum.inl 1) (Sum.inl 1) =
        Pi.single (Sum.inl (1 : Fin 2)) (1 : ℝ) ⬝ᵥ
          (hcCovMatrix 0 X Wobs *ᵥ Pi.single (Sum.inl 1) 1) := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [h1, hcCovMatrix_quadForm_eq]
    have hsum : (∑ i : Fin 6, hcWeight 0 X i * multipleOlsResidual X Wobs i ^ 2 *
        (X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ Pi.single (Sum.inl 1) 1)) ^ 2) =
        ∑ i : Fin 6, 1 * (![-(1 / 6), 1 / 3, -(1 / 6), 0, 0, 0] : Fin 6 → ℝ) i ^ 2 *
          (if (i : ℕ) < 3 then (1 / 3 : ℝ) else -(1 / 3)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcWeight_zero, hresW, hproj_eq i]
    rw [hsum, Fin.sum_univ_six]; norm_num
  let Aobs := obsValue Z (adjPot Y₁ W₁ 4) (adjPot Y₀ W₀ 4)
  have hestA : multipleOlsEstimate X Aobs = Sum.elim ![0, 0] (Sum.elim ![0] ![1]) := by
    ext c; rw [multipleOlsEstimate_apply, hGinv]; rcases c with (c | (c | c)) <;> fin_cases c <;>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, Matrix.transpose_apply, Fin.sum_univ_six, fin6Ginv, X,
        Aobs, obsValue_apply, adjPot_apply, wReal_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.zero_apply, interactionDesign_apply_inl_zero,
        interactionDesign_apply_inl_one, interactionDesign_apply_inr_inl,
        interactionDesign_apply_inr_inr, Z, x, Y₁, Y₀, W₁, W₀] <;> norm_num
  have hresA : multipleOlsResidual X Aobs = ![-1, 2, -1, 0, 0, 0] := by
    ext i; rw [multipleOlsResidual_apply, hestA]; fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, X, Aobs, obsValue_apply, adjPot_apply, wReal_apply,
        interactionDesign_apply_inl_zero, interactionDesign_apply_inl_one,
        interactionDesign_apply_inr_inl, interactionDesign_apply_inr_inr, Z, x, Y₁, Y₀, W₁, W₀] <;>
      norm_num
  have hvA_eq : vY - 2 * τHat * cYW + τHat ^ 2 * vW = 2 / 3 := by
    dsimp only [vY, cYW, vW]
    rw [hτHat, ← regVarEst_adjPot_eq 0 Z x Y₁ Y₀ W₁ W₀ 4]
    change regVarEst 0 Z x Aobs = 2 / 3
    rw [regVarEst_def]
    have h1 : hcCovMatrix 0 X Aobs (Sum.inl 1) (Sum.inl 1) =
        Pi.single (Sum.inl (1 : Fin 2)) (1 : ℝ) ⬝ᵥ
          (hcCovMatrix 0 X Aobs *ᵥ Pi.single (Sum.inl 1) 1) := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [h1, hcCovMatrix_quadForm_eq]
    have hsum : (∑ i : Fin 6, hcWeight 0 X i * multipleOlsResidual X Aobs i ^ 2 *
        (X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ Pi.single (Sum.inl 1) 1)) ^ 2) =
        ∑ i : Fin 6, 1 * (![-1, 2, -1, 0, 0, 0] : Fin 6 → ℝ) i ^ 2 *
          (if (i : ℕ) < 3 then (1 / 3 : ℝ) else -(1 / 3)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcWeight_zero, hresA, hproj_eq i]
    rw [hsum, Fin.sum_univ_six]; norm_num
  have hzγ : stdNormalUpperQuantile γ < 4 :=
    stdNormalUpperQuantile_lt_of_inv_sq_lt (by norm_num [γ]) (by norm_num [γ]) (by norm_num)
      (by norm_num [γ])
  have hTgt : stdNormalUpperQuantile γ < regTestStat 0 Z x W₁ W₀ pPlus := by
    rw [regTestStat_def]; change stdNormalUpperQuantile γ < (regEst Z x Wobs - pPlus) / √vW
    rw [hregW, hvW_eq]
    have hlt4 : (4 : ℝ) < (2 / 3 - 1 / 10) / √(1 / 54) := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      have hsq : 4 ^ 2 * (1 / 54 : ℝ) < (2 / 3 - 1 / 10) ^ 2 := by norm_num
      calc √(4 ^ 2) * √(1 / 54) = √(4 ^ 2 * (1 / 54)) := (Real.sqrt_mul (by norm_num) _).symm
        _ < √((2 / 3 - 1 / 10) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
        _ = 2 / 3 - 1 / 10 := Real.sqrt_sq (by norm_num)
    exact hzγ.trans hlt4
  have htwo : regTwoStageSet 0 Z x Y₁ Y₀ W₁ W₀ pPlus α γ = regWaldCI 0 Z x Y₁ Y₀ W₁ W₀ α := by
    have hcond : pPlus + stdNormalUpperQuantile γ * √vW < regEst Z x Wobs :=
      (regTwoStage_cond_iff_testStat_gt 0 Z x W₁ W₀
        (by change 0 < vW; rw [hvW_eq]; norm_num)).mpr hTgt
    rw [regTwoStageSet_def]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot
  have hneq : l512Set ≠ regWaldCI 0 Z x Y₁ Y₀ W₁ W₀ α := by
    intro heq
    have hzα : 0 < stdNormalUpperQuantile (α / 2) :=
      stdNormalUpperQuantile_pos_of_lt_half (by norm_num [α]) (by norm_num [α])
    have hrad : 0 < stdNormalUpperQuantile (α / 2) * √(2 / 3) :=
      mul_pos hzα (Real.sqrt_pos.mpr (by norm_num))
    have hmem : τHat + stdNormalUpperQuantile (α / 2) * (√(2 / 3) / (2 / 3)) ∈
        regWaldCI 0 Z x Y₁ Y₀ W₁ W₀ α := by
      rw [regWaldCI_def, mem_waldInterval]
      change τHat - stdNormalUpperQuantile (α / 2) *
          (√(max 0 (vY - 2 * τHat * cYW + τHat ^ 2 * vW)) / |regEst Z x Wobs|) ≤ _ ∧ _
      rw [hvA_eq, hregW, max_eq_right (by norm_num), abs_of_pos (by norm_num)]
      exact ⟨by linarith, le_rfl⟩
    rw [← heq] at hmem
    dsimp only [l512Set] at hmem
    rw [mem_waldInterval, hvA_eq, hτHat, abs_of_pos (by norm_num)] at hmem
    linarith
  refine ⟨hA1, hER, hcent, by norm_num [pPlus], by norm_num [α], by norm_num [γ], hunit, hTgt,
    htwo, hneq, fun h ↦ hneq (h.trans htwo)⟩

/-! ### 5. Errata Disproof 3: Efficiency Strict `<` Fails at `V̂_A = 0` (`Fin 40`) -/

private lemma sum_fin40_int_cast (g : Fin 40 → ℤ) (s : ℤ) (h : ∑ i : Fin 40, g i = s) :
    (∑ i : Fin 40, (g i : ℝ)) = (s : ℝ) := by
  rw [← Int.cast_sum, h]

private lemma sum_filter_fin40_int_cast (p : Fin 40 → Bool) (g : Fin 40 → ℤ) (s : ℤ)
    (h : ∑ i : Fin 40, (if p i then g i else 0) = s) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ p i = true), (g i : ℝ)) = (s : ℝ) := by
  rw [Finset.sum_filter]
  have heq : (∑ i : Fin 40, if p i = true then (g i : ℝ) else 0) =
      ∑ i : Fin 40, ((if p i then g i else 0 : ℤ) : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases p i <;> simp
  rw [heq, ← Int.cast_sum, h]

private def fin40Z : Fin 40 → Bool := fun i ↦ decide (i.val < 20)
private def fin40W1 : Fin 40 → Bool := fun i ↦ decide (i.val < 18)
private def fin40xInt : Fin 40 → ℤ := fun i ↦ if i.val % 2 = 0 then 1 else -1

private lemma fin40_card_true :
    (Finset.univ.filter fun i : Fin 40 ↦ fin40Z i = true).card = 20 := by decide

private lemma fin40_card_false :
    (Finset.univ.filter fun i : Fin 40 ↦ fin40Z i = false).card = 20 := by decide

private lemma fin40_sum_x : (∑ i : Fin 40, fin40xInt i) = 0 := by decide

private lemma fin40_sum_w1 :
    (∑ i : Fin 40, if fin40W1 i then (1 : ℤ) else 0) = 18 := by decide

private lemma fin40_sum_z1 :
    (∑ i : Fin 40, if fin40Z i then (1 : ℤ) else 0) = 20 := by decide

private lemma fin40_sum_z_w1 :
    (∑ i : Fin 40, if fin40Z i then (if fin40W1 i then (1 : ℤ) else 0) else 0) = 18 := by
  decide

private lemma fin40_sum_z_x :
    (∑ i : Fin 40, if fin40Z i then fin40xInt i else 0) = 0 := by decide

private lemma fin40_sum_nz_x :
    (∑ i : Fin 40, if !fin40Z i then fin40xInt i else 0) = 0 := by decide

private lemma fin40_sum_x_sq :
    (∑ i : Fin 40, fin40xInt i * fin40xInt i) = 40 := by decide

private lemma fin40_sum_z_x_sq :
    (∑ i : Fin 40, if fin40Z i then fin40xInt i * fin40xInt i else 0) = 20 := by decide

private lemma fin40_sum_z_w1_dev_sq :
    (∑ i : Fin 40, if fin40Z i then (if fin40W1 i then (1 : ℤ) else -9) ^ 2 else 0) = 180 := by
  decide

private lemma fin40_sum_z_w1_dev_x :
    (∑ i : Fin 40,
      if fin40Z i then (if fin40W1 i then (1 : ℤ) else -9) * fin40xInt i else 0) = 0 := by
  decide

private lemma fin40_sum_x_zw1 :
    (∑ i : Fin 40,
      fin40xInt i * (if fin40Z i && fin40W1 i then (1 : ℤ) else 0)) = 0 := by decide

private lemma fin40_sum_z_x_zw1 :
    (∑ i : Fin 40,
      if fin40Z i then fin40xInt i * (if fin40Z i && fin40W1 i then (1 : ℤ) else 0) else 0) =
      0 := by decide

private lemma fin40_sum_zw1 :
    (∑ i : Fin 40, if fin40Z i && fin40W1 i then (1 : ℤ) else 0) = 18 := by decide

private lemma fin40_sum_res_sq :
    (∑ i : Fin 40, (if fin40Z i then (if fin40W1 i then (1 : ℤ) else -9) else 0) ^ 2) = 180 := by
  decide

private def fin40G : Matrix (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
  Matrix.fromBlocks (Matrix.of fun r c ↦ (![![40, 20], ![20, 20]]) r c) 0 0
    (Matrix.fromBlocks (Matrix.of fun _ _ ↦ 40) (Matrix.of fun _ _ ↦ 20)
      (Matrix.of fun _ _ ↦ 20) (Matrix.of fun _ _ ↦ 20))

private def fin40Ginv : Matrix (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 2 ⊕ (Fin 1 ⊕ Fin 1)) ℝ :=
  Matrix.fromBlocks (Matrix.of fun r c ↦ (![![1 / 20, -(1 / 20)], ![-(1 / 20), 1 / 10]]) r c) 0 0
    (Matrix.fromBlocks (Matrix.of fun _ _ ↦ 1 / 20) (Matrix.of fun _ _ ↦ -(1 / 20))
      (Matrix.of fun _ _ ↦ -(1 / 20)) (Matrix.of fun _ _ ↦ 1 / 10))

private lemma fin40_gram_left_inv :
    let Z : Fin 40 → Bool := fun i ↦ decide (i.val < 20)
    let x : Fin 40 → EuclideanSpace ℝ (Fin 1) := fun i ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ if i.val % 2 = 0 then 1 else -1)
    fin40Ginv * gramMatrix (interactionDesign Z x) = 1 := by
  intro Z x
  let X := interactionDesign Z x
  have hZ_eq : Z = fin40Z := rfl
  have hx_eq : ∀ i : Fin 40, x i 0 = (fin40xInt i : ℝ) := fun i ↦ by
    dsimp only [x, fin40xInt]; split_ifs <;> norm_num
  have hsum_z1 : (∑ i : Fin 40, if Z i then (1 : ℝ) else 0) = 20 := by
    have hz : ∀ i : Fin 40, (if Z i then (1 : ℝ) else 0) =
        ((if fin40Z i then (1 : ℤ) else 0 : ℤ) : ℝ) := fun i ↦ by
      rw [hZ_eq]; cases fin40Z i <;> norm_num
    simp_rw [hz]; exact sum_fin40_int_cast _ 20 fin40_sum_z1
  have hsum_x : (∑ i : Fin 40, x i 0) = 0 := by
    simp_rw [hx_eq]; rw [sum_fin40_int_cast _ 0 fin40_sum_x]; norm_num
  have hsum_zx : (∑ i : Fin 40, if Z i then x i 0 else 0) = 0 := by
    have hzx : ∀ i : Fin 40, (if Z i then x i 0 else 0) =
        ((if fin40Z i then fin40xInt i else 0 : ℤ) : ℝ) := fun i ↦ by
      rw [hZ_eq]; cases fin40Z i <;> simp [hx_eq i]
    simp_rw [hzx]; rw [sum_fin40_int_cast _ 0 fin40_sum_z_x]; norm_num
  have hsum_xx : (∑ i : Fin 40, x i 0 * x i 0) = 40 := by
    have hxx : ∀ i : Fin 40, x i 0 * x i 0 = ((fin40xInt i * fin40xInt i : ℤ) : ℝ) :=
      fun i ↦ by rw [hx_eq i, ← Int.cast_mul]
    simp_rw [hxx]; exact sum_fin40_int_cast _ 40 fin40_sum_x_sq
  have hsum_zxx : (∑ i : Fin 40, if Z i then x i 0 * x i 0 else 0) = 20 := by
    have hzxx : ∀ i : Fin 40, (if Z i then x i 0 * x i 0 else 0) =
        ((if fin40Z i then fin40xInt i * fin40xInt i else 0 : ℤ) : ℝ) := fun i ↦ by
      rw [hZ_eq]; cases fin40Z i <;> simp [hx_eq i]
    simp_rw [hzxx]; exact sum_fin40_int_cast _ 20 fin40_sum_z_x_sq
  have hgram : gramMatrix X = fin40G := by
    ext r c; rw [gramMatrix_apply]
    rcases r with (r | (r | r)) <;> rcases c with (c | (c | c))
    · revert r c
      refine Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
      · simp [X, interactionDesign_apply_inl_zero, fin40G]
      · simp only [X, interactionDesign_apply_inl_zero, interactionDesign_apply_inl_one, one_mul]
        rw [hsum_z1]; norm_num [fin40G]
      · simp only [X, interactionDesign_apply_inl_one, interactionDesign_apply_inl_zero, mul_one]
        rw [hsum_z1]; norm_num [fin40G]
      · simp only [X, interactionDesign_apply_inl_one]
        simp_rw [show ∀ i : Fin 40, (if Z i then (1 : ℝ) else 0) * (if Z i then 1 else 0) =
            if Z i then 1 else 0 from fun i ↦ by cases Z i <;> norm_num]
        rw [hsum_z1]; norm_num [fin40G]
    · obtain rfl : c = 0 := Subsingleton.elim _ _
      revert r
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simp only [X, interactionDesign_apply_inl_zero, interactionDesign_apply_inr_inl, one_mul]
        rw [hsum_x]; norm_num [fin40G]
      · simp only [X, interactionDesign_apply_inl_one, interactionDesign_apply_inr_inl]
        simp_rw [show ∀ i : Fin 40, (if Z i then (1 : ℝ) else 0) * x i 0 =
            if Z i then x i 0 else 0 from fun i ↦ by cases Z i <;> simp]
        rw [hsum_zx]; norm_num [fin40G]
    · obtain rfl : c = 0 := Subsingleton.elim _ _
      revert r
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simp only [X, interactionDesign_apply_inl_zero, interactionDesign_apply_inr_inr, one_mul]
        rw [hsum_zx]; norm_num [fin40G]
      · simp only [X, interactionDesign_apply_inl_one, interactionDesign_apply_inr_inr]
        simp_rw [show ∀ i : Fin 40, (if Z i then (1 : ℝ) else 0) * (if Z i then x i 0 else 0) =
            if Z i then x i 0 else 0 from fun i ↦ by cases Z i <;> simp]
        rw [hsum_zx]; norm_num [fin40G]
    · obtain rfl : r = 0 := Subsingleton.elim _ _
      revert c
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simp only [X, interactionDesign_apply_inr_inl, interactionDesign_apply_inl_zero, mul_one]
        rw [hsum_x]; norm_num [fin40G]
      · simp only [X, interactionDesign_apply_inr_inl, interactionDesign_apply_inl_one]
        simp_rw [show ∀ i : Fin 40, x i 0 * (if Z i then (1 : ℝ) else 0) =
            if Z i then x i 0 else 0 from fun i ↦ by cases Z i <;> simp]
        rw [hsum_zx]; norm_num [fin40G]
    · obtain rfl : r = 0 := Subsingleton.elim _ _; obtain rfl : c = 0 := Subsingleton.elim _ _
      simp only [X, interactionDesign_apply_inr_inl]
      rw [hsum_xx]; norm_num [fin40G]
    · obtain rfl : r = 0 := Subsingleton.elim _ _; obtain rfl : c = 0 := Subsingleton.elim _ _
      simp only [X, interactionDesign_apply_inr_inl, interactionDesign_apply_inr_inr]
      simp_rw [show ∀ i : Fin 40, x i 0 * (if Z i then x i 0 else 0) =
          if Z i then x i 0 * x i 0 else 0 from fun i ↦ by cases Z i <;> simp]
      rw [hsum_zxx]; norm_num [fin40G]
    · obtain rfl : r = 0 := Subsingleton.elim _ _
      revert c
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · simp only [X, interactionDesign_apply_inr_inr, interactionDesign_apply_inl_zero, mul_one]
        rw [hsum_zx]; norm_num [fin40G]
      · simp only [X, interactionDesign_apply_inr_inr, interactionDesign_apply_inl_one]
        simp_rw [show ∀ i : Fin 40, (if Z i then x i 0 else 0) * (if Z i then (1 : ℝ) else 0) =
            if Z i then x i 0 else 0 from fun i ↦ by cases Z i <;> simp]
        rw [hsum_zx]; norm_num [fin40G]
    · obtain rfl : r = 0 := Subsingleton.elim _ _; obtain rfl : c = 0 := Subsingleton.elim _ _
      simp only [X, interactionDesign_apply_inr_inr, interactionDesign_apply_inr_inl]
      simp_rw [show ∀ i : Fin 40, (if Z i then x i 0 else 0) * x i 0 =
          if Z i then x i 0 * x i 0 else 0 from fun i ↦ by cases Z i <;> simp]
      rw [hsum_zxx]; norm_num [fin40G]
    · obtain rfl : r = 0 := Subsingleton.elim _ _; obtain rfl : c = 0 := Subsingleton.elim _ _
      simp only [X, interactionDesign_apply_inr_inr]
      simp_rw [show ∀ i : Fin 40, (if Z i then x i 0 else 0) * (if Z i then x i 0 else 0) =
          if Z i then x i 0 * x i 0 else 0 from fun i ↦ by cases Z i <;> simp]
      rw [hsum_zxx]; norm_num [fin40G]
  rw [hgram]
  ext r c; rcases r with (r | (r | r)) <;> rcases c with (c | (c | c)) <;>
    fin_cases r <;> fin_cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.isValue, fin40Ginv, fin40G, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply,
      Matrix.one_apply] <;> norm_num

private lemma farSet_eq_singleton_one {τHatW vW z : ℝ} (hz : z ^ 2 * vW < τHatW ^ 2) :
    farSet τHatW τHatW vW vW vW z = {1} := by
  ext t
  rw [mem_farSet, Set.mem_singleton_iff]
  have h1 : (τHatW - t * τHatW) ^ 2 = (1 - t) ^ 2 * τHatW ^ 2 := by ring
  have h2 : z ^ 2 * (vW - 2 * t * vW + t ^ 2 * vW) = (1 - t) ^ 2 * (z ^ 2 * vW) := by ring
  rw [h1, h2]
  constructor
  · intro hle
    have hdiff : (1 - t) ^ 2 * (τHatW ^ 2 - z ^ 2 * vW) ≤ 0 := by linarith
    have hpos : 0 < τHatW ^ 2 - z ^ 2 * vW := sub_pos.mpr hz
    have hsq0 : (1 - t) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hdiff hpos
    have h1t : 1 - t = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    linarith
  · rintro rfl; norm_num

private lemma waldInterval_one_zero (z : ℝ) : waldInterval 1 0 z = {1} := by
  rw [waldInterval_def, mul_zero, sub_zero, add_zero, Set.Icc_self]

/-- Non-degenerate `Fin 40` finite sample (`n₁ = 20`, `n₀ = 20`, `K = 1`) with `0 < V_W`,
`0 < V_W^{ReM}`, `0 < V_W^†`, first-stage rejection and `g < 1` in CRE, ReM (for all `a > 0`),
and regression adjustment, yet `Y₁ = wReal W₁`, `Y₀ = wReal W₀` gives `V̂_A = 0` and forces both
Wald and FAR confidence sets to equal `{1}`, refuting strict `Metric.ediam` inequality `<`. -/
theorem errata_efficiency_strict_lt_fails_at_vHatA_zero :
    let n₁ : ℕ := 20
    let Z : Fin 40 → Bool := fun i ↦ decide (i.val < 20)
    let x : Fin 40 → EuclideanSpace ℝ (Fin 1) := fun i ↦
      WithLp.toLp 2 (fun _ : Fin 1 ↦ if i.val % 2 = 0 then 1 else -1)
    let W₁ : Fin 40 → Bool := fun i ↦ decide (i.val < 18)
    let W₀ : Fin 40 → Bool := fun _ ↦ false
    let Y₁ : Fin 40 → ℝ := wReal W₁
    let Y₀ : Fin 40 → ℝ := wReal W₀
    let α : ℝ := 1 / 20
    let γ : ℝ := 1 / 20
    let pPlus : ℝ := 1 / 100
    let w₁ := wReal W₁
    let w₀ := wReal W₀
    let Yobs := obsValue Z Y₁ Y₀
    let Wobs := obsValue Z w₁ w₀
    let τCre := tauHatWald Z Y₁ Y₀ W₁ W₀
    let τReg := tauHatWaldReg Z x Y₁ Y₀ W₁ W₀
    n₁ < Fintype.card (Fin 40) ∧
      IsCenteredCovariates x ∧
      Assumption1 W₁ W₀ ∧
      ExclusionRestriction W₁ W₀ Y₁ Y₀ ∧
      IsUnit (gramMatrix (interactionDesign Z x)).det ∧
      complierLATE Y₁ Y₀ W₁ W₀ = 1 ∧
      0 < creVarEst n₁ Z w₁ w₀ ∧
      0 < remVarEst n₁ Z x w₁ w₀ ∧
      0 < regVarEst 0 Z x Wobs ∧
      creVarEst n₁ Z Y₁ Y₀ - 2 * τCre * creCovEst n₁ Z Y₁ Y₀ w₁ w₀ +
        τCre ^ 2 * creVarEst n₁ Z w₁ w₀ = 0 ∧
      remVarEst n₁ Z x Y₁ Y₀ - 2 * τCre * remCovEst n₁ Z x Y₁ Y₀ w₁ w₀ +
        τCre ^ 2 * remVarEst n₁ Z x w₁ w₀ = 0 ∧
      regVarEst 0 Z x Yobs - 2 * τReg * regCovEst 0 Z x Yobs Wobs +
        τReg ^ 2 * regVarEst 0 Z x Wobs = 0 ∧
      stdNormalUpperQuantile γ < creTestStat n₁ Z W₁ W₀ pPlus ∧
      stdNormalUpperQuantile γ < regTestStat 0 Z x W₁ W₀ pPlus ∧
      stdNormalUpperQuantile (α / 2) ^ 2 * creVarEst n₁ Z w₁ w₀ /
        fpDiffInMeans Z w₁ w₀ ^ 2 < 1 ∧
      stdNormalUpperQuantile (α / 2) ^ 2 * regVarEst 0 Z x Wobs /
        regEst Z x Wobs ^ 2 < 1 ∧
      creWaldCI n₁ Z Y₁ Y₀ W₁ W₀ α = {1} ∧
      creFarSet n₁ Z Y₁ Y₀ W₁ W₀ α = {1} ∧
      ¬ (Metric.ediam (creTwoStageSet n₁ Z Y₁ Y₀ W₁ W₀ pPlus α γ) <
        Metric.ediam (creFarSet n₁ Z Y₁ Y₀ W₁ W₀ α)) ∧
      regWaldCI 0 Z x Y₁ Y₀ W₁ W₀ α = {1} ∧
      regFarSet 0 Z x Y₁ Y₀ W₁ W₀ α = {1} ∧
      ¬ (Metric.ediam (regTwoStageSet 0 Z x Y₁ Y₀ W₁ W₀ pPlus α γ) <
        Metric.ediam (regFarSet 0 Z x Y₁ Y₀ W₁ W₀ α)) ∧
      (∀ a : ℝ, 0 < a →
        truncGaussianMixQuantile 1 a (2 * γ) (remR2W n₁ Z x W₁ W₀) <
          remTestStat n₁ Z x W₁ W₀ pPlus ∧
        truncGaussianMixQuantile 1 a α (remR2Star n₁ Z x Y₁ Y₀ W₁ W₀) ^ 2 *
          remVarEst n₁ Z x w₁ w₀ / fpDiffInMeans Z w₁ w₀ ^ 2 < 1 ∧
        remWaldCI n₁ Z x Y₁ Y₀ W₁ W₀ a α = {1} ∧
        remFarSet n₁ Z x Y₁ Y₀ W₁ W₀ a α = {1} ∧
        ¬ (Metric.ediam (remTwoStageSet n₁ Z x Y₁ Y₀ W₁ W₀ a pPlus α γ) <
          Metric.ediam (remFarSet n₁ Z x Y₁ Y₀ W₁ W₀ a α))) := by
  intro n₁ Z x W₁ W₀ Y₁ Y₀ α γ pPlus w₁ w₀ Yobs Wobs τCre τReg
  let X := interactionDesign Z x
  have hZ_eq : Z = fin40Z := rfl
  have hW1_eq : W₁ = fin40W1 := rfl
  have hmul : fin40Ginv * gramMatrix X = 1 := fin40_gram_left_inv
  have hunit : IsUnit (gramMatrix X).det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hdet
    exact zero_ne_one hdet
  have hGinv : (gramMatrix X)⁻¹ = fin40Ginv := Matrix.inv_eq_left_inv hmul
  have hcent : IsCenteredCovariates x := by
    rw [IsCenteredCovariates_def]; intro k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [fpMean_def]
    have hx_int : ∀ i : Fin 40, x i 0 = (fin40xInt i : ℝ) := fun i ↦ by
      dsimp only [x, fin40xInt]; split_ifs <;> norm_num
    simp_rw [hx_int]
    rw [sum_fin40_int_cast fin40xInt 0 fin40_sum_x]; norm_num
  have hA1 : Assumption1 W₁ W₀ := by
    rw [Assumption1_def]; refine ⟨⟨0, by decide⟩, fun i ↦ Bool.false_le _⟩
  have hER : ExclusionRestriction W₁ W₀ Y₁ Y₀ := by
    rw [ExclusionRestriction_def]; intro i hi
    dsimp only [Y₁, Y₀]; rw [wReal_apply, wReal_apply, hi]
  have hlate : complierLATE Y₁ Y₀ W₁ W₀ = 1 := by
    rw [complierLATE_def]
    have htw : tauW W₁ W₀ = 9 / 20 := by
      rw [tauW_def, fpMean_def, fpMean_def]
      have hw1 : ∀ i : Fin 40, wReal W₁ i = ((if fin40W1 i then (1 : ℤ) else 0 : ℤ) : ℝ) :=
        fun i ↦ by rw [wReal_apply, hW1_eq]; cases fin40W1 i <;> norm_num
      have hw0 : (∑ i : Fin 40, wReal W₀ i) = 0 := by
        simp [wReal_apply, W₀]
      simp_rw [hw1]
      rw [sum_fin40_int_cast _ 18 fin40_sum_w1, hw0]
      norm_num
    have hty : tauY Y₁ Y₀ = tauW W₁ W₀ := by rw [tauY_def, tauW_def]
    rw [hty, htw]; norm_num
  have hcardT : (armSet Z true).card = 20 := by
    rw [armSet_def]; exact fin40_card_true
  have hcardF : (armSet Z false).card = 20 := by
    rw [armSet_def]; exact fin40_card_false
  have harmW1 : armMean Z w₁ true = 9 / 10 := by
    rw [armMean_def, hcardT, armSet_def, hZ_eq]
    have hw1 : ∀ i : Fin 40, w₁ i = ((if fin40W1 i then (1 : ℤ) else 0 : ℤ) : ℝ) := fun i ↦ by
      dsimp only [w₁]; rw [wReal_apply, hW1_eq]; cases fin40W1 i <;> norm_num
    simp_rw [hw1]
    rw [sum_filter_fin40_int_cast fin40Z (fun i ↦ if fin40W1 i then (1 : ℤ) else 0) 18
      fin40_sum_z_w1]
    norm_num
  have harmW0 : armMean Z w₀ false = 0 := by
    rw [armMean_def]; simp [w₀, wReal_apply, W₀]
  have hτW_cre : fpDiffInMeans Z w₁ w₀ = 9 / 10 := by
    rw [fpDiffInMeans_def, harmW1, harmW0, sub_zero]
  have hvW_cre : creVarEst n₁ Z w₁ w₀ = 9 / 1900 := by
    rw [creVarEst_def, creCovEst_def, ← armVar_def, ← armVar_def]
    have hv1 : armVar Z w₁ true = 9 / 95 := by
      rw [armVar_eq_sum_sq, hcardT, harmW1, armSet_def, hZ_eq]
      have hsq : ∀ i : Fin 40, (w₁ i - 9 / 10) ^ 2 =
          (((if fin40W1 i then (1 : ℤ) else -9) ^ 2 : ℤ) : ℝ) / 100 := fun i ↦ by
        dsimp only [w₁]; rw [wReal_apply, hW1_eq]; cases fin40W1 i <;> norm_num
      simp_rw [hsq, ← sum_div]
      rw [sum_filter_fin40_int_cast fin40Z
        (fun i ↦ (if fin40W1 i then (1 : ℤ) else -9) ^ 2) 180 fin40_sum_z_w1_dev_sq]
      norm_num
    have hv0 : armVar Z w₀ false = 0 := by
      rw [armVar_eq_sum_sq, harmW0]; simp [w₀, wReal_apply, W₀]
    rw [hv1, hv0]; norm_num [n₁]
  have harmX_mean : ∀ z : Bool, armMean Z (fun i ↦ x i 0) z = 0 := fun z ↦ by
    rw [armMean_def, armSet_def]
    have hx_int : ∀ i : Fin 40, x i 0 = (fin40xInt i : ℝ) := fun i ↦ by
      dsimp only [x, fin40xInt]; split_ifs <;> norm_num
    simp_rw [hx_int]
    cases z
    · rw [show (Finset.univ.filter fun i : Fin 40 ↦ Z i = false) =
          Finset.univ.filter (fun i : Fin 40 ↦ (!fin40Z i) = true) by ext i; simp [Z, fin40Z]]
      rw [sum_filter_fin40_int_cast (fun i ↦ !fin40Z i) fin40xInt 0 fin40_sum_nz_x,
        Int.cast_zero, zero_div]
    · rw [hZ_eq, sum_filter_fin40_int_cast fin40Z fin40xInt 0 fin40_sum_z_x, Int.cast_zero,
        zero_div]
  have hcovQX1 : armCovQX Z w₁ x true = 0 := by
    ext k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [armCovQX_apply, armCov_def, harmW1, harmX_mean true, hcardT, armSet_def, hZ_eq]
    have hprod : ∀ i : Fin 40, (w₁ i - 9 / 10) * (x i 0 - 0) =
        (((if fin40W1 i then (1 : ℤ) else -9) * fin40xInt i : ℤ) : ℝ) / 10 := fun i ↦ by
      dsimp only [w₁, x, fin40xInt]; rw [wReal_apply, hW1_eq]
      cases fin40W1 i <;> split_ifs <;> norm_num
    simp_rw [hprod, ← sum_div]
    rw [sum_filter_fin40_int_cast fin40Z
      (fun i ↦ (if fin40W1 i then (1 : ℤ) else -9) * fin40xInt i) 0 fin40_sum_z_w1_dev_x]
    norm_num
  have hcovQX0 : armCovQX Z w₀ x false = 0 := by
    ext k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [armCovQX_apply, armCov_def, harmW0, harmX_mean false]
    simp [w₀, wReal_apply, W₀]
  have hvW_rem : remVarEst n₁ Z x w₁ w₀ = 9 / 1900 := by
    rw [remVarEst_def, remCovEst_def, ← creVarEst_def, hvW_cre]
    have hdq : (fun k ↦ armCovQX Z w₁ x true k - armCovQX Z w₀ x false k) = 0 := by
      ext k; rw [hcovQX1, hcovQX0]; simp
    rw [hdq, Matrix.mulVec_zero, dotProduct_zero, zero_div, sub_zero]
  have hr2W_eq : remR2W n₁ Z x W₁ W₀ = 0 := by
    rw [remR2W_def, remProjVarEst_def, remProjCovEst_def]
    have h1 : armCovQX Z (wReal W₁) x true = 0 := hcovQX1
    have h0 : armCovQX Z (wReal W₀) x false = 0 := hcovQX0
    rw [h1, h0]; simp
  have hestW_reg : multipleOlsEstimate X Wobs = Sum.elim ![0, 9 / 10] (Sum.elim ![0] ![0]) := by
    have hx_eq : ∀ i : Fin 40, x i 0 = (fin40xInt i : ℝ) := fun i ↦ by
      dsimp only [x, fin40xInt]; split_ifs <;> norm_num
    have hWint : ∀ i : Fin 40,
        Wobs i = ((if fin40Z i && fin40W1 i then (1 : ℤ) else 0 : ℤ) : ℝ) := fun i ↦ by
      dsimp only [Wobs, w₁, w₀]; rw [obsValue_apply, wReal_apply, wReal_apply, hZ_eq, hW1_eq]
      cases fin40Z i <;> cases fin40W1 i <;> norm_num
    have hXW : Xᵀ *ᵥ Wobs = Sum.elim ![18, 18] (Sum.elim ![0] ![0]) := by
      ext c; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rcases c with (c | (c | c))
      · revert c
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · simp only [X, interactionDesign_apply_inl_zero, one_mul, Sum.elim_inl]
          simp_rw [hWint]; rw [sum_fin40_int_cast _ 18 fin40_sum_zw1]; norm_num
        · simp only [X, interactionDesign_apply_inl_one, Sum.elim_inl]
          have hterm : ∀ i : Fin 40, (if Z i then (1 : ℝ) else 0) * Wobs i =
              ((if fin40Z i then (if fin40W1 i then (1 : ℤ) else 0) else 0 : ℤ) : ℝ) :=
            fun i ↦ by
              rw [hWint i, hZ_eq]; cases fin40Z i <;> cases fin40W1 i <;> norm_num
          simp_rw [hterm]; rw [sum_fin40_int_cast _ 18 fin40_sum_z_w1]; norm_num
      · obtain rfl : c = 0 := Subsingleton.elim _ _
        simp only [X, interactionDesign_apply_inr_inl, Sum.elim_inr, Sum.elim_inl]
        have hterm : ∀ i : Fin 40, x i 0 * Wobs i =
            ((fin40xInt i * (if fin40Z i && fin40W1 i then (1 : ℤ) else 0) : ℤ) : ℝ) :=
          fun i ↦ by rw [hx_eq i, hWint i, ← Int.cast_mul]
        simp_rw [hterm]; rw [sum_fin40_int_cast _ 0 fin40_sum_x_zw1]; norm_num
      · obtain rfl : c = 0 := Subsingleton.elim _ _
        simp only [X, interactionDesign_apply_inr_inr, Sum.elim_inr]
        have hterm : ∀ i : Fin 40, (if Z i then x i 0 else 0) * Wobs i =
            ((if fin40Z i then fin40xInt i * (if fin40Z i && fin40W1 i then (1 : ℤ) else 0)
              else 0 : ℤ) : ℝ) := fun i ↦ by
          rw [hWint i, hZ_eq]; cases fin40Z i <;> simp [hx_eq i]
        simp_rw [hterm]; rw [sum_fin40_int_cast _ 0 fin40_sum_z_x_zw1]; norm_num
    rw [multipleOlsEstimate_def, hGinv, hXW]
    ext c; rcases c with (c | (c | c)) <;> fin_cases c <;>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, fin40Ginv, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr] <;> norm_num
  have hregW : regEst Z x Wobs = 9 / 10 := by
    rw [regEst_def, hestW_reg]; norm_num
  have hproj_eq : ∀ i : Fin 40,
      X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ Pi.single (Sum.inl (1 : Fin 2)) (1 : ℝ)) =
        if Z i then 1 / 20 else -(1 / 20) := fun i ↦ by
    have hv_eq : fin40Ginv *ᵥ Pi.single (Sum.inl (1 : Fin 2)) (1 : ℝ) =
        Sum.elim ![-(1 / 20), 1 / 10] (Sum.elim ![0] ![0]) := by
      ext c; rcases c with (c | (c | c)) <;> fin_cases c <;>
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
          Fin.sum_univ_one, Fin.isValue, Pi.single_apply, fin40Ginv, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr] <;> norm_num
    rw [hGinv, hv_eq]
    simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
      X, interactionDesign_apply_inl_zero, interactionDesign_apply_inl_one,
      interactionDesign_apply_inr_inl, interactionDesign_apply_inr_inr, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    cases Z i <;> norm_num
  have hresW_eq : ∀ i : Fin 40,
      multipleOlsResidual X Wobs i =
        ((if fin40Z i then (if fin40W1 i then (1 : ℤ) else -9) else 0 : ℤ) : ℝ) / 10 := fun i ↦ by
    rw [multipleOlsResidual_apply, hestW_reg]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.isValue, X, Wobs, obsValue_apply, w₁, w₀, wReal_apply, interactionDesign_apply_inl_zero,
      interactionDesign_apply_inl_one, interactionDesign_apply_inr_inl,
      interactionDesign_apply_inr_inr, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hZ_eq, hW1_eq]
    cases fin40Z i <;> cases fin40W1 i <;> norm_num
  have hvW_reg : regVarEst 0 Z x Wobs = 9 / 2000 := by
    rw [regVarEst_def]
    have h1 : hcCovMatrix 0 X Wobs (Sum.inl 1) (Sum.inl 1) =
        Pi.single (Sum.inl (1 : Fin 2)) (1 : ℝ) ⬝ᵥ
          (hcCovMatrix 0 X Wobs *ᵥ Pi.single (Sum.inl 1) 1) := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [h1, hcCovMatrix_quadForm_eq]
    have hterm : ∀ i : Fin 40, hcWeight 0 X i * multipleOlsResidual X Wobs i ^ 2 *
        (X i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ Pi.single (Sum.inl 1) 1)) ^ 2 =
        (((if fin40Z i then (if fin40W1 i then (1 : ℤ) else -9) else 0 : ℤ) ^ 2 : ℤ) : ℝ) /
          40000 := fun i ↦ by
      rw [hcWeight_zero, hresW_eq i, hproj_eq i, hZ_eq]
      cases fin40Z i <;> cases fin40W1 i <;> norm_num
    simp_rw [hterm, ← sum_div]
    rw [sum_fin40_int_cast _ 180 fin40_sum_res_sq]
    norm_num
  have hzα : stdNormalUpperQuantile (α / 2) < 8 :=
    stdNormalUpperQuantile_lt_of_inv_sq_lt (by norm_num [α]) (by norm_num [α]) (by norm_num)
      (by norm_num [α])
  have hzγ : stdNormalUpperQuantile γ < 8 :=
    stdNormalUpperQuantile_lt_of_inv_sq_lt (by norm_num [γ]) (by norm_num [γ]) (by norm_num)
      (by norm_num [γ])
  have hzα_pos : 0 < stdNormalUpperQuantile (α / 2) :=
    stdNormalUpperQuantile_pos_of_lt_half (by norm_num [α]) (by norm_num [α])
  have h8_cre : (8 : ℝ) < (9 / 10 - 1 / 100) / √(9 / 1900) := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    have hsq : 8 ^ 2 * (9 / 1900 : ℝ) < (9 / 10 - 1 / 100) ^ 2 := by norm_num
    calc √(8 ^ 2) * √(9 / 1900) = √(8 ^ 2 * (9 / 1900)) := (Real.sqrt_mul (by norm_num) _).symm
      _ < √((9 / 10 - 1 / 100) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
      _ = 9 / 10 - 1 / 100 := Real.sqrt_sq (by norm_num)
  have h8_reg : (8 : ℝ) < (9 / 10 - 1 / 100) / √(9 / 2000) := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    have hsq : 8 ^ 2 * (9 / 2000 : ℝ) < (9 / 10 - 1 / 100) ^ 2 := by norm_num
    calc √(8 ^ 2) * √(9 / 2000) = √(8 ^ 2 * (9 / 2000)) := (Real.sqrt_mul (by norm_num) _).symm
      _ < √((9 / 10 - 1 / 100) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
      _ = 9 / 10 - 1 / 100 := Real.sqrt_sq (by norm_num)
  have hTcre : stdNormalUpperQuantile γ < creTestStat n₁ Z W₁ W₀ pPlus := by
    rw [creTestStat_def]
    change stdNormalUpperQuantile γ < (fpDiffInMeans Z w₁ w₀ - pPlus) / √(creVarEst n₁ Z w₁ w₀)
    rw [hτW_cre, hvW_cre]
    exact hzγ.trans h8_cre
  have hTreg : stdNormalUpperQuantile γ < regTestStat 0 Z x W₁ W₀ pPlus := by
    rw [regTestStat_def]
    change stdNormalUpperQuantile γ < (regEst Z x Wobs - pPlus) / √(regVarEst 0 Z x Wobs)
    rw [hregW, hvW_reg]
    exact hzγ.trans h8_reg
  have hg_cre : stdNormalUpperQuantile (α / 2) ^ 2 * creVarEst n₁ Z w₁ w₀ /
      fpDiffInMeans Z w₁ w₀ ^ 2 < 1 := by
    rw [hvW_cre, hτW_cre]
    have hpow : stdNormalUpperQuantile (α / 2) ^ 2 < 8 ^ 2 :=
      pow_lt_pow_left₀ hzα hzα_pos.le (by norm_num)
    calc stdNormalUpperQuantile (α / 2) ^ 2 * (9 / 1900) / (9 / 10) ^ 2
        < 8 ^ 2 * (9 / 1900) / (9 / 10) ^ 2 :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hpow (by norm_num)) (by norm_num)
      _ < 1 := by norm_num
  have hg_reg : stdNormalUpperQuantile (α / 2) ^ 2 * regVarEst 0 Z x Wobs /
      regEst Z x Wobs ^ 2 < 1 := by
    rw [hvW_reg, hregW]
    have hpow : stdNormalUpperQuantile (α / 2) ^ 2 < 8 ^ 2 :=
      pow_lt_pow_left₀ hzα hzα_pos.le (by norm_num)
    calc stdNormalUpperQuantile (α / 2) ^ 2 * (9 / 2000) / (9 / 10) ^ 2
        < 8 ^ 2 * (9 / 2000) / (9 / 10) ^ 2 :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hpow (by norm_num)) (by norm_num)
      _ < 1 := by norm_num
  have hτCre_eq : τCre = 1 := by
    dsimp only [τCre]; rw [tauHatWald_def]
    change fpDiffInMeans Z w₁ w₀ / fpDiffInMeans Z w₁ w₀ = 1
    rw [hτW_cre]; norm_num
  have hτReg_eq : τReg = 1 := by
    dsimp only [τReg]; rw [tauHatWaldReg_def]; change regEst Z x Wobs / regEst Z x Wobs = 1
    rw [hregW]; norm_num
  have hvA_cre0 : creVarEst n₁ Z Y₁ Y₀ - 2 * τCre * creCovEst n₁ Z Y₁ Y₀ w₁ w₀ +
      τCre ^ 2 * creVarEst n₁ Z w₁ w₀ = 0 := by
    rw [hτCre_eq]
    change creVarEst n₁ Z w₁ w₀ - 2 * 1 * creCovEst n₁ Z w₁ w₀ w₁ w₀ +
      1 ^ 2 * creVarEst n₁ Z w₁ w₀ = 0
    rw [← creVarEst_def]; ring
  have hvA_rem0 : remVarEst n₁ Z x Y₁ Y₀ - 2 * τCre * remCovEst n₁ Z x Y₁ Y₀ w₁ w₀ +
      τCre ^ 2 * remVarEst n₁ Z x w₁ w₀ = 0 := by
    rw [hτCre_eq]
    change remVarEst n₁ Z x w₁ w₀ - 2 * 1 * remCovEst n₁ Z x w₁ w₀ w₁ w₀ +
      1 ^ 2 * remVarEst n₁ Z x w₁ w₀ = 0
    rw [← remVarEst_def]; ring
  have hvA_reg0 : regVarEst 0 Z x Yobs - 2 * τReg * regCovEst 0 Z x Yobs Wobs +
      τReg ^ 2 * regVarEst 0 Z x Wobs = 0 := by
    rw [hτReg_eq]
    change regVarEst 0 Z x Wobs - 2 * 1 * regCovEst 0 Z x Wobs Wobs +
      1 ^ 2 * regVarEst 0 Z x Wobs = 0
    rw [regCovEst_def, regVarEst_def, hcCrossCovMatrix_self]; ring
  have hcreW : creWaldCI n₁ Z Y₁ Y₀ W₁ W₀ α = {1} := by
    rw [creWaldCI_def]
    change waldInterval τCre (√(max 0 _) / |fpDiffInMeans Z w₁ w₀|) _ = {1}
    rw [hvA_cre0, max_self, Real.sqrt_zero, zero_div, hτCre_eq, waldInterval_one_zero]
  have hcreF : creFarSet n₁ Z Y₁ Y₀ W₁ W₀ α = {1} := by
    rw [creFarSet_def]
    change farSet (fpDiffInMeans Z w₁ w₀) (fpDiffInMeans Z w₁ w₀) (creVarEst n₁ Z w₁ w₀)
        (creCovEst n₁ Z w₁ w₀ w₁ w₀) (creVarEst n₁ Z w₁ w₀) (stdNormalUpperQuantile (α / 2)) = {1}
    rw [← creVarEst_def]
    exact farSet_eq_singleton_one ((div_lt_one (by rw [hτW_cre]; norm_num)).mp hg_cre)
  have hcre_nlt : ¬ (Metric.ediam (creTwoStageSet n₁ Z Y₁ Y₀ W₁ W₀ pPlus α γ) <
      Metric.ediam (creFarSet n₁ Z Y₁ Y₀ W₁ W₀ α)) := by
    have hcond : pPlus + stdNormalUpperQuantile γ * √(creVarEst n₁ Z w₁ w₀) <
        fpDiffInMeans Z w₁ w₀ :=
      (creTwoStage_cond_iff_testStat_gt n₁ Z W₁ W₀ (by rw [hvW_cre]; norm_num)).mpr hTcre
    rw [creTwoStageSet_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot, hcreW, hcreF]
    exact lt_irrefl _
  have hregW_ci : regWaldCI 0 Z x Y₁ Y₀ W₁ W₀ α = {1} := by
    rw [regWaldCI_def]
    change waldInterval τReg (√(max 0 _) / |regEst Z x Wobs|) _ = {1}
    rw [hvA_reg0, max_self, Real.sqrt_zero, zero_div, hτReg_eq, waldInterval_one_zero]
  have hregF : regFarSet 0 Z x Y₁ Y₀ W₁ W₀ α = {1} := by
    rw [regFarSet_def]
    change farSet (regEst Z x Wobs) (regEst Z x Wobs) (regVarEst 0 Z x Wobs)
        (regCovEst 0 Z x Wobs Wobs) (regVarEst 0 Z x Wobs) (stdNormalUpperQuantile (α / 2)) = {1}
    rw [regCovEst_def, hcCrossCovMatrix_self, ← regVarEst_def]
    exact farSet_eq_singleton_one ((div_lt_one (by rw [hregW]; norm_num)).mp hg_reg)
  have hreg_nlt : ¬ (Metric.ediam (regTwoStageSet 0 Z x Y₁ Y₀ W₁ W₀ pPlus α γ) <
      Metric.ediam (regFarSet 0 Z x Y₁ Y₀ W₁ W₀ α)) := by
    have hcond : pPlus + stdNormalUpperQuantile γ * √(regVarEst 0 Z x Wobs) <
        regEst Z x Wobs :=
      (regTwoStage_cond_iff_testStat_gt 0 Z x W₁ W₀ (by rw [hvW_reg]; norm_num)).mpr hTreg
    rw [regTwoStageSet_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot, hregW_ci, hregF]
    exact lt_irrefl _
  refine ⟨by norm_num [n₁], hcent, hA1, hER, hunit, hlate, by rw [hvW_cre]; norm_num,
    by rw [hvW_rem]; norm_num, by rw [hvW_reg]; norm_num, hvA_cre0, hvA_rem0, hvA_reg0,
    hTcre, hTreg, hg_cre, hg_reg, hcreW, hcreF, hcre_nlt, hregW_ci, hregF, hreg_nlt, ?_⟩
  intro a ha
  have hTrem : truncGaussianMixQuantile 1 a (2 * γ) (remR2W n₁ Z x W₁ W₀) <
      remTestStat n₁ Z x W₁ W₀ pPlus := by
    have hrho : remR2W n₁ Z x W₁ W₀ ∈ Icc (0 : ℝ) 1 := by
      rw [hr2W_eq]; exact ⟨le_rfl, zero_le_one⟩
    have hq_le : truncGaussianMixQuantile 1 a (2 * γ) (remR2W n₁ Z x W₁ W₀) ≤
        stdNormalUpperQuantile γ := by
      have hmin : min γ (1 - γ) = γ := min_eq_left (by norm_num [γ])
      have habs := abs_truncGaussianMixQuantile_two_mul_le (K := 1) (a := a) (γ := γ)
        one_pos ha (by norm_num [γ]) (by norm_num [γ]) hrho
      rw [hmin] at habs
      exact (le_abs_self _).trans habs
    have hstat : remTestStat n₁ Z x W₁ W₀ pPlus = (9 / 10 - 1 / 100) / √(9 / 1900) := by
      rw [remTestStat_def]
      change (fpDiffInMeans Z w₁ w₀ - pPlus) / √(max 0 (remVarEst n₁ Z x w₁ w₀)) = _
      rw [hτW_cre, hvW_rem, max_eq_right (by norm_num)]
    rw [hstat]
    exact (hq_le.trans_lt hzγ).trans h8_cre
  have hg_rem : truncGaussianMixQuantile 1 a α (remR2Star n₁ Z x Y₁ Y₀ W₁ W₀) ^ 2 *
      remVarEst n₁ Z x w₁ w₀ / fpDiffInMeans Z w₁ w₀ ^ 2 < 1 := by
    have hrho := (remR2Star_mem_Icc n₁ Z x Y₁ Y₀ W₁ W₀).1
    have hq_pos := truncGaussianMixQuantile_pos (α := α) one_pos ha (by norm_num [α])
      (by norm_num [α]) hrho
    have hq_le : truncGaussianMixQuantile 1 a α (remR2Star n₁ Z x Y₁ Y₀ W₁ W₀) ≤
        stdNormalUpperQuantile (α / 2) := by
      rw [stdNormalUpperQuantile_apply]
      exact truncGaussianMixQuantile_le_stdNormal one_pos ha (by norm_num [α]) (by norm_num [α])
        hrho
    have hpow : truncGaussianMixQuantile 1 a α (remR2Star n₁ Z x Y₁ Y₀ W₁ W₀) ^ 2 ≤
        stdNormalUpperQuantile (α / 2) ^ 2 :=
      pow_le_pow_left₀ hq_pos.le hq_le 2
    calc truncGaussianMixQuantile 1 a α (remR2Star n₁ Z x Y₁ Y₀ W₁ W₀) ^ 2 *
            remVarEst n₁ Z x w₁ w₀ / fpDiffInMeans Z w₁ w₀ ^ 2
        ≤ stdNormalUpperQuantile (α / 2) ^ 2 * remVarEst n₁ Z x w₁ w₀ /
            fpDiffInMeans Z w₁ w₀ ^ 2 := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow ?_) (sq_nonneg _)
          rw [hvW_rem]; norm_num
      _ < 1 := by rw [hvW_rem, ← hvW_cre]; exact hg_cre
  have hremW : remWaldCI n₁ Z x Y₁ Y₀ W₁ W₀ a α = {1} := by
    rw [remWaldCI_def]
    change waldInterval τCre (√(max 0 _) / |fpDiffInMeans Z w₁ w₀|) _ = {1}
    rw [hvA_rem0, max_self, Real.sqrt_zero, zero_div, hτCre_eq, waldInterval_one_zero]
  have hremF : remFarSet n₁ Z x Y₁ Y₀ W₁ W₀ a α = {1} := by
    rw [remFarSet_def]
    change farSet (fpDiffInMeans Z w₁ w₀) (fpDiffInMeans Z w₁ w₀) (remVarEst n₁ Z x w₁ w₀)
        (remCovEst n₁ Z x w₁ w₀ w₁ w₀) (remVarEst n₁ Z x w₁ w₀)
        (truncGaussianMixQuantile 1 a α (remR2Star n₁ Z x Y₁ Y₀ W₁ W₀)) = {1}
    rw [← remVarEst_def]
    exact farSet_eq_singleton_one ((div_lt_one (by rw [hτW_cre]; norm_num)).mp hg_rem)
  have hrem_nlt : ¬ (Metric.ediam (remTwoStageSet n₁ Z x Y₁ Y₀ W₁ W₀ a pPlus α γ) <
      Metric.ediam (remFarSet n₁ Z x Y₁ Y₀ W₁ W₀ a α)) := by
    have hcond : pPlus + truncGaussianMixQuantile 1 a (2 * γ) (remR2W n₁ Z x W₁ W₀) *
          √(max 0 (remVarEst n₁ Z x w₁ w₀)) < fpDiffInMeans Z w₁ w₀ :=
      (remTwoStage_cond_iff_testStat_gt n₁ Z x W₁ W₀ (by rw [hvW_rem]; norm_num)).mpr hTrem
    rw [remTwoStageSet_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hcond hnot, hremW, hremF]
    exact lt_irrefl _
  exact ⟨hTrem, hg_rem, hremW, hremF, hrem_nlt⟩

end Papers.arxiv_2409_13300

end

end
