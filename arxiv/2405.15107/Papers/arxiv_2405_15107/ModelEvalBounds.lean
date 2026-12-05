module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuetian Luo, Rina Foygel Barber, "Is
   Algorithmic Stability Testable? A Unified Framework under Computational Constraints",
   arXiv:2405.15107 (v1), https://arxiv.org/abs/2405.15107. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15107.RandomizedBounds
public import Papers.arxiv_2405_15107.ModelPerturbation
public import Papers.arxiv_2405_15107.BinomialPower

/-!
# Power Upper Bounds and Sample-Splitting Realization for Black-Box Models

Power upper bounds for assumption-free valid black-box stability tests with black-box models under
computational training budget $B_{\mathrm{train}}$ and evaluation budget $B_{\mathrm{eval}}$, plus
the concrete sample-splitting binomial `BlackBoxModelTest` realization, from Yuetian Luo and Rina
Foygel Barber, *Is Algorithmic Stability Testable? A Unified Framework under Computational
Constraints* (`arXiv:2405.15107v1`).

## Main declarations

- `thm_limits_evaluate_black_box_model_eval`, `thm_limits_evaluate_black_box_model`,
  `thm_limits_evaluate_black_box_model_infinite`.
- `binomModelBudget`, `binomModelStep`, `binomModelDecide`, `binomBlackBoxModelTest`,
  `binomBlackBoxModelTest_output_eq`, `binomBlackBoxModelTest_isModelAssumpFreeValid`,
  `binomBlackBoxModelTest_power`.

## Source correspondence

`arXiv:2405.15107v1` (`alg_stability_comp.tex`):
- Appendix A (`\label{def:black-box-test-black-box-model}`,
  `\eqref{ineq:power-bound-black-box-model}`,
  lines 561–639) and Appendix G (`\label{sec:proof-theorem2}`, lines 886–921):
  `thm_limits_evaluate_black_box_model_eval`, `thm_limits_evaluate_black_box_model`,
  `thm_limits_evaluate_black_box_model_infinite`, `binomBlackBoxModelTest`,
  `binomBlackBoxModelTest_isModelAssumpFreeValid`, `binomBlackBoxModelTest_power`.

## Formalization Notes

Assumes seedwise permutation symmetry (`Algorithm.IsSymmetric`) in `IsModelAssumpFreeValid`, and
uses the repaired fold count `splitCount` under `binomModelBudget` to respect both
$B_{\mathrm{train}}$ and $B_{\mathrm{eval}}$; see `README.md#formalization-notes` and standard Lean
axioms.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2405_15107

/-! ### 1. Black-Box-Model Power Bounds under Training and Evaluation Budgets -/

private lemma measurableSet_eventAvoidXEval {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] {B_train B_eval : ℝ}
    (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y) {N_ℓ N_u : ℕ} (x : X) :
    MeasurableSet {ω : TestSample X Y N_ℓ N_u | eventAvoidXEval T A ω x} := by
  have h1 := measurableSet_forall_lt_some (T.measurable_roundCount (N_ℓ := N_ℓ) (N_u := N_u) A)
    (T.measurable_queryAt (N_ℓ := N_ℓ) (N_u := N_u) A)
    (measurable_fst (measurableSet_sigma_forall_ne (α := X × Y) measurable_fst x))
  have h2 := measurableSet_forall_lt_some (T.measurable_roundCount (N_ℓ := N_ℓ) (N_u := N_u) A)
    (T.measurable_evalQueryAt (N_ℓ := N_ℓ) (N_u := N_u) A)
    (measurableSet_sigma_forall_ne (α := X) measurable_id x)
  convert h1.inter h2 using 1
  ext ω; simp [eventAvoidXEval_iff]

private lemma exists_hitFinset_eventAvoidXEval {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {B_train B_eval : ℝ} (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval)
    (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    ∃ H : Finset X, (∀ x : X, ¬ eventAvoidXEval T A ω x → x ∈ H) ∧
      (H.card : ℝ) ≤ B_train + B_eval := by
  classical
  let trainSet : ℕ → Finset X := fun r ↦
    match T.queryAt A r ω with
    | some (D, _) => Finset.univ.image (fun i : Fin D.1 ↦ (D.2 i).1)
    | none => ∅
  let evalSet : ℕ → Finset X := fun r ↦
    match T.evalQueryAt A r ω with
    | some U => Finset.univ.image (fun j : Fin U.1 ↦ U.2 j)
    | none => ∅
  let R := Finset.range (T.roundCount A ω)
  let H : Finset X := R.biUnion (fun r ↦ trainSet r ∪ evalSet r)
  refine ⟨H, fun x hx ↦ ?_, ?_⟩
  · rw [eventAvoidXEval_iff] at hx
    push Not at hx
    by_cases h1 : ∃ r < T.roundCount A ω, ∃ D ξ, T.queryAt A r ω = some (D, ξ) ∧
        ∃ i : Fin D.1, (D.2 i).1 = x
    · rcases h1 with ⟨r, hr, D, ξ, hq, i, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr, Finset.mem_union_left _
        (by simp only [trainSet, hq]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
    · push Not at h1
      obtain ⟨r, hr, U, hq, j, rfl⟩ := hx h1
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr, Finset.mem_union_right _
        (by simp only [evalSet, hq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)⟩
  · have hnat : H.card ≤ ∑ r ∈ R,
        ((match T.queryAt A r ω with | some (D, _) => D.1 | none => 0) +
         (match T.evalQueryAt A r ω with | some U => U.1 | none => 0)) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ ↦ ?_)
      refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
      · dsimp only [trainSet]
        cases T.queryAt A r ω with
        | none => simp
        | some _ => exact Finset.card_image_le.trans (by simp)
      · dsimp only [evalSet]
        cases T.evalQueryAt A r ω with
        | none => simp
        | some _ => exact Finset.card_image_le.trans (by simp)
    refine ((Nat.cast_le.mpr hnat).trans ?_).trans
      (T.sum_train_and_eval_size_le_budget hBt hBe A ω R fun r hr ↦ Finset.mem_range.mp hr)
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Nat.cast_add]
    exact add_le_add (by cases T.queryAt A r ω <;> simp) (by cases T.evalQueryAt A r ω <;> simp)

/-- Power upper bound due to limited combined training and model-evaluation budget
$B_{\mathrm{train}} + B_{\mathrm{eval}}$ for black-box tests with black-box models: when
$(B_{\mathrm{train}} + B_{\mathrm{eval}}) / |\mathcal{X}| < 1$, any assumption-free valid
`BlackBoxModelTest` satisfies $\mathbb{P}_P\{\hat{T} = 1\} \le
\alpha ((1 - \delta^*_\epsilon) / (1 - \delta))^{(N_\ell + N_u) / (n + 1)} /
(1 - (B_{\mathrm{train}} + B_{\mathrm{eval}}) / |\mathcal{X}|)$. -/
theorem thm_limits_evaluate_black_box_model_eval {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass X]
    {B_train B_eval : ℝ} (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval)
    (hcard : cardRatio (B_train + B_eval) X < 1)
    (T : BlackBoxModelTest X Y B_train B_eval)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsModelAssumpFreeValid T n hn ε δ α) (N_ℓ N_u : ℕ) :
    modelTestPower T A P N_ℓ N_u ≤
      α * (((1 - instabilityProb A P hn ε) / (1 - δ)) ^
        (((N_ℓ + N_u : ℕ) : ℝ) / ((n : ℝ) + 1)) / (1 - cardRatio (B_train + B_eval) X)) := by
  have : Nonempty X := (nonempty_of_isProbabilityMeasure P).map Prod.fst
  rw [modelTestPower_def, ← mul_div_assoc]
  exact measureReal_le_of_exists_hitFinset (testMeasure P N_ℓ N_u)
    ((T.measurable_output A) (measurableSet_singleton true))
    (fun x ↦ measurableSet_eventAvoidXEval T A x) hcard
    (fun ω _ ↦ exists_hitFinset_eventAvoidXEval hBt hBe T A ω)
    (fun x ↦ lem_X_eval T hn hδ hstab hT x)

/-- Unified four-term power upper bound for assumption-free valid black-box tests with black-box
models under training budget $B_{\mathrm{train}} \ge 0$ and evaluation budget
$B_{\mathrm{eval}} \ge 0$: the rejection probability is bounded by $\alpha$ times the minimum of
the three transparent-model bounds and the evaluation-constrained $\mathcal{X}$-space bound. -/
theorem thm_limits_evaluate_black_box_model {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {B_train B_eval : ℝ} (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval)
    (T : BlackBoxModelTest X Y B_train B_eval)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1) (hα : 0 < α)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsModelAssumpFreeValid T n hn ε δ α) (N_ℓ N_u : ℕ) :
    ENNReal.ofReal (modelTestPower T A P N_ℓ N_u) ≤
      ENNReal.ofReal α * min
        (ENNReal.ofReal
          (((1 - instabilityProb A P hn ε) / (1 - δ)) ^ (B_train / (n : ℝ))))
        (min
          (ennrealDivOrTop
            (((1 - instabilityProb A P hn ε) / (1 - δ)) ^ ((N_ℓ : ℝ) / (n : ℝ)))
            (1 - min (cardRatio B_train Y) 1))
          (min
            ((ennrealDivOrTop (1 - instabilityProb A P hn ε)
                (1 - min (δ + 1 / (n : ℝ)) 1)) ^ (((N_ℓ + N_u : ℕ) : ℝ) / (n : ℝ)) /
              ENNReal.ofReal (1 - min (cardRatio B_train X) 1))
            (ennrealDivOrTop
              (((1 - instabilityProb A P hn ε) / (1 - δ)) ^
                (((N_ℓ + N_u : ℕ) : ℝ) / ((n : ℝ) + 1)))
              (1 - min (cardRatio (B_train + B_eval) X) 1)))) := by
  obtain ⟨hcomp, hstat⟩ := thm_limits_evaluate_random hBt T.toBlackBoxTest hn hδ hα hstab
    hT.toBlackBoxTest N_ℓ N_u
  rw [toBlackBoxTest_testPower_eq] at hcomp hstat
  have h1_δ : 0 < 1 - δ := sub_pos.mpr hδ
  have h1_star : 0 < 1 - instabilityProb A P hn ε :=
    by linarith [(isAlgStable_iff A P hn ε δ |>.mp hstab).2]
  have hcomp_enn : ENNReal.ofReal (modelTestPower T A P N_ℓ N_u) ≤
      ENNReal.ofReal α * ENNReal.ofReal
        (((1 - instabilityProb A P hn ε) / (1 - δ)) ^ (B_train / (n : ℝ))) := by
    rw [← ENNReal.ofReal_mul hα.le]
    exact ENNReal.ofReal_le_ofReal hcomp
  have hY_enn := hstat.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) bot_le)
  have hX_enn := hstat.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) bot_le)
  have heval_enn := ofReal_le_mul_ennrealDivOrTop hα
    (Real.rpow_pos_of_pos (div_pos h1_star h1_δ) _)
    fun hcX ↦ thm_limits_evaluate_black_box_model_eval hBt hBe hcX T hn hδ hstab hT N_ℓ N_u
  exact le_mul_min_ennreal hcomp_enn
    (le_mul_min_ennreal hY_enn (le_mul_min_ennreal hX_enn heval_enn))

/-- Unlimited-budget specialization for black-box tests with black-box models when both
$\mathcal{X}$ and $\mathcal{Y}$ are infinite: for any $(\epsilon, \delta)$-stable
$(\mathcal{A}, P, n)$ with $\delta < 1$,
$\mathbb{P}_P\{\hat{T} = 1\} \le
\alpha ((1 - \delta^*_\epsilon) / (1 - \delta))^{\min(N_\ell / n, (N_\ell + N_u) / (n + 1))}$. -/
theorem thm_limits_evaluate_black_box_model_infinite {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [Infinite X] [Infinite Y]
    {B_train B_eval : ℝ} (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval)
    (T : BlackBoxModelTest X Y B_train B_eval)
    {A : Algorithm X Y} {P : Measure (X × Y)} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {ε δ α : ℝ} (hδ : δ < 1)
    (hstab : IsAlgStable A P hn ε δ)
    (hT : IsModelAssumpFreeValid T n hn ε δ α) (N_ℓ N_u : ℕ) :
    modelTestPower T A P N_ℓ N_u ≤
      α * ((1 - instabilityProb A P hn ε) / (1 - δ)) ^
        min ((N_ℓ : ℝ) / (n : ℝ)) (((N_ℓ + N_u : ℕ) : ℝ) / ((n : ℝ) + 1)) := by
  have h1 := thm_limits_evaluate_random_infinite_Y hBt T.toBlackBoxTest hn hδ hstab
    hT.toBlackBoxTest N_ℓ N_u
  rw [toBlackBoxTest_testPower_eq] at h1
  have h2 := thm_limits_evaluate_black_box_model_eval hBt hBe
    (by rw [cardRatio_of_infinite]; exact zero_lt_one) T hn hδ hstab hT N_ℓ N_u
  rw [cardRatio_of_infinite, sub_zero, div_one] at h2
  rcases le_total ((N_ℓ : ℝ) / (n : ℝ)) (((N_ℓ + N_u : ℕ) : ℝ) / ((n : ℝ) + 1)) with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

/-! ### 2. Sample-Splitting Binomial Realization for Black-Box Models -/

/-- Effective training budget combining $B_{\mathrm{train}}$ and the evaluation constraint
$(2n - 1)(B_{\mathrm{eval}} / 2)$ when running the sample-splitting binomial test on black-box
models using two $1$-point evaluations per fold. -/
@[expose] noncomputable def binomModelBudget (n : ℕ) (B_train B_eval : ℝ) : ℝ :=
  min B_train ((2 * (n : ℝ) - 1) * (B_eval / 2))

theorem binomModelBudget_def (n : ℕ) (B_train B_eval : ℝ) :
    binomModelBudget n B_train B_eval = min B_train ((2 * (n : ℝ) - 1) * (B_eval / 2)) := rfl

/-- Nonnegativity of `binomModelBudget` whenever $1 \le n$, $0 \le B_{\mathrm{train}}$, and
$0 \le B_{\mathrm{eval}}$. -/
theorem binomModelBudget_nonneg {n : ℕ} (hn : 1 ≤ n) {B_train B_eval : ℝ}
    (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval) :
    0 ≤ binomModelBudget n B_train B_eval := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [binomModelBudget_def]
  exact le_min hBt (mul_nonneg (by linarith) (by linarith))

/-- Training budget feasibility $K (2n - 1) \le B_{\mathrm{train}}$ under `binomModelBudget`. -/
theorem binomModelBudget_train_le {n : ℕ} (hn : 1 ≤ n) {B_train B_eval : ℝ}
    (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval) (N_ℓ N_u : ℕ) :
    ((splitCount n (binomModelBudget n B_train B_eval) N_ℓ N_u * (2 * n - 1) : ℕ) : ℝ) ≤
      B_train :=
  (splitCount_mul_train_le hn (binomModelBudget_nonneg hn hBt hBe) N_ℓ N_u).trans
    (by rw [binomModelBudget_def]; exact min_le_left _ _)

/-- Evaluation budget feasibility $2 K \le B_{\mathrm{eval}}$ under `binomModelBudget`. -/
theorem binomModelBudget_eval_le {n : ℕ} (hn : 1 ≤ n) {B_train B_eval : ℝ}
    (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval) (N_ℓ N_u : ℕ) :
    ((2 * splitCount n (binomModelBudget n B_train B_eval) N_ℓ N_u : ℕ) : ℝ) ≤ B_eval := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hB' := binomModelBudget_nonneg hn hBt hBe
  have hle1 : (splitCount n (binomModelBudget n B_train B_eval) N_ℓ N_u : ℝ) ≤
      binomModelBudget n B_train B_eval / (2 * (n : ℝ) - 1) :=
    (Nat.floor_le (kappaEff_nonneg hn hB' N_ℓ N_u)).trans (min_le_left _ _)
  have hle2 : binomModelBudget n B_train B_eval / (2 * (n : ℝ) - 1) ≤ B_eval / 2 := by
    rw [div_le_iff₀ hpos, mul_comm, binomModelBudget_def]
    exact min_le_right _ _
  have hle := hle1.trans hle2
  push_cast
  linarith

private noncomputable def binomModelEvalData {X Y : Type*} (n : ℕ) (hn : 1 ≤ n) (B' : ℝ)
    (hB' : 0 ≤ B') {N_ℓ N_u : ℕ} (r : ℕ) (hr : r < 2 * splitCount n B' N_ℓ N_u)
    (ω : TestSample X Y N_ℓ N_u) : UnlabeledDataset X :=
  ⟨1, fun _ : Fin 1 ↦ pooledFeature ω ⟨splitCount n B' N_ℓ N_u * n + r / 2, by
    have hdiv : r / 2 < splitCount n B' N_ℓ N_u := by omega
    have := splitCount_mul_add_one_le_total hn hB' N_ℓ N_u; nlinarith⟩⟩

private def evalOutZero (v : Σ k : ℕ, Fin k → ℝ) : ℝ :=
  if hk : 0 < v.1 then v.2 ⟨0, hk⟩ else 0

private lemma measurable_evalOutZero : Measurable evalOutZero := by
  intro s hs
  rw [MeasurableSpace.measurableSet_iInf]
  intro k
  let mk_k : (Fin k → ℝ) → Σ m : ℕ, Fin m → ℝ := @Sigma.mk ℕ (fun m : ℕ ↦ Fin m → ℝ) k
  change MeasurableSet ((fun f : Fin k → ℝ ↦ evalOutZero (mk_k f)) ⁻¹' s)
  by_cases hk : 0 < k
  · have heq : (fun f : Fin k → ℝ ↦ evalOutZero (mk_k f)) = fun f ↦ f ⟨0, hk⟩ := by
      funext f; simp [evalOutZero, mk_k, hk]
    rw [heq]
    exact (measurable_pi_apply (⟨0, hk⟩ : Fin k)) hs
  · have heq : (fun f : Fin k → ℝ ↦ evalOutZero (mk_k f)) = fun _ ↦ (0 : ℝ) := by
      funext f; simp [evalOutZero, mk_k, hk]
    rw [heq]
    exact (measurable_const : Measurable (fun _ : Fin k → ℝ ↦ (0 : ℝ))) hs

/-- Stagewise query rule of the sample-splitting binomial test for black-box models, querying one
training dataset and a singleton evaluation dataset in each of the $2K$ rounds. -/
noncomputable def binomModelStep {X Y : Type*} (n : ℕ) (hn : 1 ≤ n) (B' : ℝ) (hB' : 0 ≤ B') :
    ModelStepRule X Y :=
  fun {N_ℓ N_u} r ω _ ↦
    if hr : r < 2 * splitCount n B' N_ℓ N_u then
      some (binomStepData n hn B' hB' r hr ω, binomModelEvalData n hn B' hB' r hr ω,
        ω.2.2.2 (r / 2))
    else
      none

/-- Stopping decision rule of the sample-splitting binomial test for black-box models, comparing
recorded singleton evaluation outputs across completed pairs of rounds against the randomized
binomial cutoff. -/
noncomputable def binomModelDecide {X Y : Type*} (n : ℕ) (B' : ℝ)
    (ε δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    ModelDecideRule X Y :=
  fun {N_ℓ N_u} r ω log ↦
    let K := splitCount n B' N_ℓ N_u
    let B : ℕ := ∑ k : Fin K,
      if hk : 2 * k.1 + 1 < r then
        if ε < |evalOutZero (log.evalOut ⟨2 * k.1, by omega⟩) -
            evalOutZero (log.evalOut ⟨2 * k.1 + 1, hk⟩)|
        then 1 else 0
      else 0
    decide (B < binomCutoffK K δ α hδ0 hδ1 hα0 hα1 ∨
      (B = binomCutoffK K δ α hδ0 hδ1 hα0 hα1 ∧
        (ω.2.2.1 : ℝ) ≤ binomCutoffA K δ α hδ0 hδ1 hα0 hα1))

private theorem measurable_binomStepData' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B' : ℝ) (hB' : 0 ≤ B')
    {N_ℓ N_u : ℕ} (r : ℕ) (hr : r < 2 * splitCount n B' N_ℓ N_u) :
    Measurable (binomStepData n hn B' hB' r hr (X := X) (Y := Y)) := by
  have hsig (m : ℕ) : Measurable (fun v : Fin m → X × Y ↦ (⟨m, v⟩ : LabeledDataset X Y)) :=
    fun s hs ↦ (@MeasurableSpace.measurableSet_iInf (LabeledDataset X Y) ℕ
      (fun k ↦ (inferInstance : MeasurableSpace (Fin k → X × Y)).map (Sigma.mk k)) s).mp hs m
  have hdiv : r / 2 < splitCount n B' N_ℓ N_u := by omega
  have hK : splitCount n B' N_ℓ N_u * n ≤ N_ℓ := splitCount_mul_le_labeled hn hB' N_ℓ N_u
  have hidx1 (j : Fin n) : (r / 2) * n + j.1 < N_ℓ := by have := j.2; nlinarith
  have hidx2 (j : Fin (n - 1)) : (r / 2) * n + j.1 < N_ℓ := by
    have hj : j.1 < n := by omega
    nlinarith
  have h1 : Measurable (fun ω : TestSample X Y N_ℓ N_u ↦
      (⟨n, fun j : Fin n ↦ ω.1 ⟨(r / 2) * n + j.1, hidx1 j⟩⟩ : LabeledDataset X Y)) :=
    (hsig n).comp (Measurable.of_eval fun j : Fin n ↦
      (measurable_pi_apply (⟨(r / 2) * n + j.1, hidx1 j⟩ : Fin N_ℓ)).comp measurable_fst)
  have h2 : Measurable (fun ω : TestSample X Y N_ℓ N_u ↦
      (⟨n - 1, fun j : Fin (n - 1) ↦ ω.1 ⟨(r / 2) * n + j.1, hidx2 j⟩⟩ : LabeledDataset X Y)) :=
    (hsig (n - 1)).comp (Measurable.of_eval fun j : Fin (n - 1) ↦
      (measurable_pi_apply (⟨(r / 2) * n + j.1, hidx2 j⟩ : Fin N_ℓ)).comp measurable_fst)
  exact Measurable.ite (p := fun _ ↦ r % 2 = 0) (MeasurableSet.const (r % 2 = 0)) h1 h2

private theorem measurable_binomModelEvalData {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (n : ℕ) (hn : 1 ≤ n) (B' : ℝ) (hB' : 0 ≤ B')
    {N_ℓ N_u : ℕ} (r : ℕ) (hr : r < 2 * splitCount n B' N_ℓ N_u) :
    Measurable (binomModelEvalData n hn B' hB' r hr (X := X) (Y := Y)) := by
  have hsig : Measurable (fun v : Fin 1 → X ↦ (⟨1, v⟩ : UnlabeledDataset X)) :=
    fun s hs ↦ (@MeasurableSpace.measurableSet_iInf (UnlabeledDataset X) ℕ
      (fun k ↦ (inferInstance : MeasurableSpace (Fin k → X)).map (Sigma.mk k)) s).mp hs 1
  exact hsig.comp (Measurable.of_eval fun _ : Fin 1 ↦ measurable_pooledFeature _)

private theorem measurable_binomModelStep {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B' : ℝ) (hB' : 0 ≤ B') {N_ℓ N_u : ℕ} (r : ℕ) :
    Measurable (fun p : TestSample X Y N_ℓ N_u × ModelQueryLog X Y r ↦
      binomModelStep n hn B' hB' r p.1 p.2) := by
  by_cases hr : r < 2 * splitCount n B' N_ℓ N_u
  · have heq : (fun p : TestSample X Y N_ℓ N_u × ModelQueryLog X Y r ↦
        binomModelStep n hn B' hB' r p.1 p.2) =
        fun p ↦ some (binomStepData n hn B' hB' r hr p.1,
          binomModelEvalData n hn B' hB' r hr p.1, p.1.2.2.2 (r / 2)) := by
      funext p; simp [binomModelStep, hr]
    rw [heq]
    exact Option.measurable_some.comp
      (((measurable_binomStepData' n hn B' hB' r hr).prodMk
        ((measurable_binomModelEvalData n hn B' hB' r hr).prodMk
          ((measurable_pi_apply (r / 2)).comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp measurable_fst)
  · have heq : (fun p : TestSample X Y N_ℓ N_u × ModelQueryLog X Y r ↦
        binomModelStep n hn B' hB' r p.1 p.2) = fun _ ↦ none := by
      funext p; simp [binomModelStep, hr]
    rw [heq]; exact measurable_const

private theorem measurable_binomModelDecide {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (B' : ℝ) (ε δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    {N_ℓ N_u : ℕ} (r : ℕ) :
    Measurable (fun p : TestSample X Y N_ℓ N_u × ModelQueryLog X Y r ↦
      binomModelDecide n B' ε δ α hδ0 hδ1 hα0 hα1 r p.1 p.2) := by
  let Dom := TestSample X Y N_ℓ N_u × ModelQueryLog X Y r
  let K := splitCount n B' N_ℓ N_u
  let k₀ := binomCutoffK K δ α hδ0 hδ1 hα0 hα1
  let a₀ := binomCutoffA K δ α hδ0 hδ1 hα0 hα1
  have htup : Measurable (fun p : Dom ↦ p.2.toTuple) :=
    (comap_measurable (ModelQueryLog.toTuple (X := X) (Y := Y) (r := r))).comp measurable_snd
  have heval (i : Fin r) : Measurable (fun p : Dom ↦ evalOutZero (p.2.evalOut i)) :=
    measurable_evalOutZero.comp ((measurable_pi_apply i).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp htup))))
  let B_fn : Dom → ℕ := fun p ↦ ∑ k : Fin K,
    if hk : 2 * k.1 + 1 < r then
      if ε < |evalOutZero (p.2.evalOut ⟨2 * k.1, by omega⟩) -
          evalOutZero (p.2.evalOut ⟨2 * k.1 + 1, hk⟩)|
      then 1 else 0
    else 0
  have hB_meas : Measurable B_fn := by
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    by_cases hk : 2 * k.1 + 1 < r
    · have hterm : (fun p : Dom ↦
          if hk' : 2 * k.1 + 1 < r then
            if ε < |evalOutZero (p.2.evalOut ⟨2 * k.1, by omega⟩) -
                evalOutZero (p.2.evalOut ⟨2 * k.1 + 1, hk'⟩)|
            then (1 : ℕ) else 0
          else 0) =
          fun p ↦ if ε < ‖evalOutZero (p.2.evalOut ⟨2 * k.1, by omega⟩) -
              evalOutZero (p.2.evalOut ⟨2 * k.1 + 1, hk⟩)‖ then 1 else 0 := by
        funext p; simp [hk, Real.norm_eq_abs]
      rw [hterm]
      exact Measurable.ite
        (measurableSet_lt measurable_const
          (((heval ⟨2 * k.1, by omega⟩).sub (heval ⟨2 * k.1 + 1, hk⟩)).norm))
        measurable_const measurable_const
    · have hterm : (fun p : Dom ↦
          if hk' : 2 * k.1 + 1 < r then
            if ε < |evalOutZero (p.2.evalOut ⟨2 * k.1, by omega⟩) -
                evalOutZero (p.2.evalOut ⟨2 * k.1 + 1, hk'⟩)|
            then (1 : ℕ) else 0
          else 0) = fun _ ↦ 0 := by
        funext p; simp [hk]
      rw [hterm]; exact measurable_const
  have hζ_meas : Measurable (fun p : Dom ↦ (p.1.2.2.1 : ℝ)) :=
    measurable_subtype_coe.comp
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp measurable_fst)
  have hset : MeasurableSet {p : Dom | B_fn p < k₀ ∨ (B_fn p = k₀ ∧ (p.1.2.2.1 : ℝ) ≤ a₀)} :=
    (hB_meas (measurableSet_Iio (a := k₀))).union
      ((hB_meas (measurableSet_singleton k₀)).inter (hζ_meas measurableSet_Iic))
  refine measurable_to_bool ?_
  convert hset using 1
  ext p
  change (binomModelDecide n B' ε δ α hδ0 hδ1 hα0 hα1 r p.1 p.2 = true) ↔ _
  simp only [binomModelDecide, decide_eq_true_eq]
  rfl

private noncomputable def binomExpectedModelLog {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (n : ℕ) (hn : 1 ≤ n) (B' : ℝ) (hB' : 0 ≤ B')
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    (r : ℕ) → ModelQueryLog X Y r
  | 0 => ModelQueryLog.empty
  | r + 1 =>
    if hr : r < 2 * splitCount n B' N_ℓ N_u then
      let D := binomStepData n hn B' hB' r hr ω
      let U := binomModelEvalData n hn B' hB' r hr ω
      let ξ := ω.2.2.2 (r / 2)
      (binomExpectedModelLog n hn B' hB' A ω r).snoc D U
        ⟨U.1, fun j ↦ A.run D.1 D.2 ξ (U.2 j)⟩ ξ
    else
      (binomExpectedModelLog n hn B' hB' A ω r).snoc ⟨0, Fin.elim0⟩ ⟨0, Fin.elim0⟩
        ⟨0, Fin.elim0⟩ ⟨0, le_rfl, zero_le_one⟩

private theorem binomExpectedModelLog_budgets {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (n : ℕ) (hn : 1 ≤ n) (B' : ℝ) (hB' : 0 ≤ B')
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u)
    {r : ℕ} (hr : r ≤ 2 * splitCount n B' N_ℓ N_u) :
    (binomExpectedModelLog n hn B' hB' A ω r).trainBudgetUsed =
        (r / 2) * (2 * n - 1) + (r % 2) * n ∧
      (binomExpectedModelLog n hn B' hB' A ω r).evalBudgetUsed = r := by
  induction r with
  | zero => simp [binomExpectedModelLog]
  | succ r ih =>
    have hr' : r < 2 * splitCount n B' N_ℓ N_u := Nat.lt_of_succ_le hr
    obtain ⟨iht, ihe⟩ := ih (Nat.le_of_succ_le hr)
    simp only [binomExpectedModelLog, dite_eq_left hr', ModelQueryLog.trainBudgetUsed_snoc,
      ModelQueryLog.evalBudgetUsed_snoc, iht, ihe]
    refine ⟨?_, by simp [binomModelEvalData]⟩
    rw [binomStepData_def]
    by_cases hmod : r % 2 = 0
    · rw [ite_eq_left hmod]
      have hdiv : (r + 1) / 2 = r / 2 := by omega
      have hmod' : (r + 1) % 2 = 1 := by omega
      rw [hdiv, hmod', hmod]; dsimp only; omega
    · rw [ite_eq_right hmod]
      have hdiv : (r + 1) / 2 = r / 2 + 1 := by omega
      have hmod1 : r % 2 = 1 := by omega
      have hmod' : (r + 1) % 2 = 0 := by omega
      rw [hdiv, hmod', hmod1, Nat.add_mul, one_mul, zero_mul, add_zero, one_mul]
      dsimp only; omega

private theorem binomExpectedModelLog_budgets_le {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (n : ℕ) (hn : 1 ≤ n) {B_train B_eval : ℝ}
    (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u)
    {r : ℕ} (hr : r < 2 * splitCount n (binomModelBudget n B_train B_eval) N_ℓ N_u) :
    ((binomExpectedModelLog n hn (binomModelBudget n B_train B_eval)
        (binomModelBudget_nonneg hn hBt hBe) A ω r).trainBudgetUsed +
      (binomStepData n hn (binomModelBudget n B_train B_eval)
        (binomModelBudget_nonneg hn hBt hBe) r hr ω).1 : ℝ) ≤ B_train ∧
    ((binomExpectedModelLog n hn (binomModelBudget n B_train B_eval)
        (binomModelBudget_nonneg hn hBt hBe) A ω r).evalBudgetUsed +
      (binomModelEvalData n hn (binomModelBudget n B_train B_eval)
        (binomModelBudget_nonneg hn hBt hBe) r hr ω).1 : ℝ) ≤ B_eval := by
  let B' := binomModelBudget n B_train B_eval
  let hB' := binomModelBudget_nonneg hn hBt hBe
  obtain ⟨ht1, he1⟩ := binomExpectedModelLog_budgets n hn B' hB' A ω (Nat.succ_le_of_lt hr)
  have ht_eq : (binomExpectedModelLog n hn B' hB' A ω r).trainBudgetUsed +
      (binomStepData n hn B' hB' r hr ω).1 =
      (binomExpectedModelLog n hn B' hB' A ω (r + 1)).trainBudgetUsed := by
    dsimp only [binomExpectedModelLog]
    rw [dite_eq_left hr, ModelQueryLog.trainBudgetUsed_snoc]
  have he_eq : (binomExpectedModelLog n hn B' hB' A ω r).evalBudgetUsed +
      (binomModelEvalData n hn B' hB' r hr ω).1 =
      (binomExpectedModelLog n hn B' hB' A ω (r + 1)).evalBudgetUsed := by
    dsimp only [binomExpectedModelLog]
    rw [dite_eq_left hr, ModelQueryLog.evalBudgetUsed_snoc]
  change ((binomExpectedModelLog n hn B' hB' A ω r).trainBudgetUsed +
      (binomStepData n hn B' hB' r hr ω).1 : ℝ) ≤ B_train ∧
    ((binomExpectedModelLog n hn B' hB' A ω r).evalBudgetUsed +
      (binomModelEvalData n hn B' hB' r hr ω).1 : ℝ) ≤ B_eval
  rw [← Nat.cast_add, ht_eq, ht1, ← Nat.cast_add, he_eq, he1]
  refine ⟨?_, ?_⟩
  · have hrB : r < 2 * splitCount n B' N_ℓ N_u := hr
    have hnat : ((r + 1) / 2) * (2 * n - 1) + ((r + 1) % 2) * n ≤
        splitCount n B' N_ℓ N_u * (2 * n - 1) := by
      by_cases hmod : (r + 1) % 2 = 0
      · rw [hmod, zero_mul, add_zero]
        exact Nat.mul_le_mul_right _ (by omega)
      · have hmod1 : (r + 1) % 2 = 1 := by omega
        rw [hmod1, one_mul]
        calc ((r + 1) / 2) * (2 * n - 1) + n
            ≤ ((r + 1) / 2) * (2 * n - 1) + (2 * n - 1) := Nat.add_le_add_left (by omega) _
          _ = ((r + 1) / 2 + 1) * (2 * n - 1) := by rw [Nat.add_mul, one_mul]
          _ ≤ splitCount n B' N_ℓ N_u * (2 * n - 1) := Nat.mul_le_mul_right _ (by omega)
    exact (Nat.cast_le.mpr hnat).trans (binomModelBudget_train_le hn hBt hBe N_ℓ N_u)
  · exact (Nat.cast_le.mpr (Nat.succ_le_of_lt hr)).trans
      (binomModelBudget_eval_le hn hBt hBe N_ℓ N_u)

private theorem binomExpectedModelLog_evalOutZero {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (n : ℕ) (hn : 1 ≤ n) (B' : ℝ) (hB' : 0 ≤ B')
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u)
    {m : ℕ} (hm : m ≤ 2 * splitCount n B' N_ℓ N_u) (i : Fin m) :
    evalOutZero ((binomExpectedModelLog n hn B' hB' A ω m).evalOut i) =
      A.run (binomStepData n hn B' hB' i.1 (by omega) ω).1
        (binomStepData n hn B' hB' i.1 (by omega) ω).2 (ω.2.2.2 (i.1 / 2))
        (pooledFeature ω ⟨splitCount n B' N_ℓ N_u * n + i.1 / 2, by
          have hdiv : i.1 / 2 < splitCount n B' N_ℓ N_u := by omega
          have := splitCount_mul_add_one_le_total hn hB' N_ℓ N_u; nlinarith⟩) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    have hm' : m < 2 * splitCount n B' N_ℓ N_u := Nat.lt_of_succ_le hm
    simp only [binomExpectedModelLog, dite_eq_left hm']
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [ModelQueryLog.snoc_evalOut_last]
      dsimp only [evalOutZero, binomModelEvalData]
      rw [dite_eq_left zero_lt_one]
      simp only [Fin.val_last]
    · rw [ModelQueryLog.snoc_evalOut_castSucc]
      exact ih (Nat.le_of_succ_le hm) j

private theorem modelStepTrace_binom_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) {B_train B_eval : ℝ} (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval)
    (ε δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u)
    {r : ℕ} (hr : r ≤ 2 * splitCount n (binomModelBudget n B_train B_eval) N_ℓ N_u) :
    let B' := binomModelBudget n B_train B_eval
    let hB' := binomModelBudget_nonneg hn hBt hBe
    modelStepTrace B_train B_eval (binomModelStep n hn B' hB')
      (binomModelDecide n B' ε δ α hδ0 hδ1 hα0 hα1) A ω r =
      Sum.inl (binomExpectedModelLog n hn B' hB' A ω r) := by
  let B' := binomModelBudget n B_train B_eval
  let hB' := binomModelBudget_nonneg hn hBt hBe
  induction r with
  | zero =>
    change modelStepTrace B_train B_eval (binomModelStep n hn B' hB')
      (binomModelDecide n B' ε δ α hδ0 hδ1 hα0 hα1) A ω 0 = Sum.inl ModelQueryLog.empty
    rw [modelStepTrace_zero]
  | succ r ih =>
    have hr' : r < 2 * splitCount n B' N_ℓ N_u := Nat.lt_of_succ_le hr
    change modelStepTrace B_train B_eval (binomModelStep n hn B' hB')
      (binomModelDecide n B' ε δ α hδ0 hδ1 hα0 hα1) A ω (r + 1) =
      Sum.inl (binomExpectedModelLog n hn B' hB' A ω (r + 1))
    rw [modelStepTrace_succ, ih (Nat.le_of_succ_le hr)]
    dsimp only [binomModelStep]
    rw [dite_eq_left hr']
    dsimp only
    rw [ite_eq_left (binomExpectedModelLog_budgets_le n hn hBt hBe A ω hr')]
    simp only [binomExpectedModelLog, dite_eq_left hr']
    rfl

private theorem modelStepTrace_binom_stop {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) {B_train B_eval : ℝ} (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval)
    (ε δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    let B' := binomModelBudget n B_train B_eval
    let hB' := binomModelBudget_nonneg hn hBt hBe
    let K := splitCount n B' N_ℓ N_u
    modelStepTrace B_train B_eval (binomModelStep n hn B' hB')
      (binomModelDecide n B' ε δ α hδ0 hδ1 hα0 hα1) A ω (2 * K + 1) =
      Sum.inr (binomModelDecide n B' ε δ α hδ0 hδ1 hα0 hα1 (2 * K) ω
        (binomExpectedModelLog n hn B' hB' A ω (2 * K))) := by
  let B' := binomModelBudget n B_train B_eval
  let hB' := binomModelBudget_nonneg hn hBt hBe
  let K := splitCount n B' N_ℓ N_u
  change modelStepTrace B_train B_eval (binomModelStep n hn B' hB')
    (binomModelDecide n B' ε δ α hδ0 hδ1 hα0 hα1) A ω (2 * K + 1) = _
  rw [modelStepTrace_succ, modelStepTrace_binom_le n hn hBt hBe ε δ α hδ0 hδ1 hα0 hα1 A ω le_rfl]
  dsimp only [binomModelStep]
  rw [dite_eq_right (lt_irrefl _)]

private theorem binomModel_terminates {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) {B_train B_eval : ℝ} (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval)
    (ε δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    let B' := binomModelBudget n B_train B_eval
    let hB' := binomModelBudget_nonneg hn hBt hBe
    ∃ r : ℕ, (modelStepTrace B_train B_eval (binomModelStep n hn B' hB')
      (binomModelDecide n B' ε δ α hδ0 hδ1 hα0 hα1) A ω r).isRight :=
  ⟨2 * splitCount n (binomModelBudget n B_train B_eval) N_ℓ N_u + 1, by
    rw [modelStepTrace_binom_stop n hn hBt hBe ε δ α hδ0 hδ1 hα0 hα1 A ω]; rfl⟩

/-- The sample-splitting binomial test $\widehat{T}_{\mathrm{Binom}}$ realized as a
`BlackBoxModelTest` under computational training budget $B_{\mathrm{train}}$ and model-evaluation
budget $B_{\mathrm{eval}}$. -/
noncomputable def binomBlackBoxModelTest {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train B_eval : ℝ) (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval)
    (ε δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    BlackBoxModelTest X Y B_train B_eval where
  step := binomModelStep n hn (binomModelBudget n B_train B_eval)
    (binomModelBudget_nonneg hn hBt hBe)
  decide := binomModelDecide n (binomModelBudget n B_train B_eval) ε δ α hδ0 hδ1 hα0 hα1
  terminates := fun A ω ↦
    binomModel_terminates n hn hBt hBe ε δ α hδ0 hδ1 hα0 hα1 A ω
  measurable_step := fun r ↦
    measurable_binomModelStep n hn (binomModelBudget n B_train B_eval)
      (binomModelBudget_nonneg hn hBt hBe) r
  measurable_decide := fun r ↦
    measurable_binomModelDecide n (binomModelBudget n B_train B_eval) ε δ α hδ0 hδ1 hα0 hα1 r

/-- Pointwise equivalence between the binary output of `binomBlackBoxModelTest` and the output of
`binomBlackBoxTest` run at effective budget `binomModelBudget n B_train B_eval`. -/
theorem binomBlackBoxModelTest_output_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train B_eval : ℝ) (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval)
    (ε δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    (binomBlackBoxModelTest n hn B_train B_eval hBt hBe ε δ α hδ0 hδ1 hα0 hα1).output A ω =
      (binomBlackBoxTest n hn (binomModelBudget n B_train B_eval)
        (binomModelBudget_nonneg hn hBt hBe) ε δ α hδ0 hδ1 hα0 hα1).output A ω := by
  let B' := binomModelBudget n B_train B_eval
  let hB' := binomModelBudget_nonneg hn hBt hBe
  let K := splitCount n B' N_ℓ N_u
  let T : BlackBoxModelTest X Y B_train B_eval :=
    binomBlackBoxModelTest n hn B_train B_eval hBt hBe ε δ α hδ0 hδ1 hα0 hα1
  have hfind : Nat.find (T.terminates A ω) = 2 * K + 1 := by
    refine le_antisymm
      (Nat.find_le (by
        change (modelStepTrace B_train B_eval (binomModelStep n hn B' hB')
          (binomModelDecide n B' ε δ α hδ0 hδ1 hα0 hα1) A ω (2 * K + 1)).isRight
        rw [modelStepTrace_binom_stop n hn hBt hBe ε δ α hδ0 hδ1 hα0 hα1 A ω]; rfl)) ?_
    by_contra hlt
    have hle : Nat.find (T.terminates A ω) ≤ 2 * K := by omega
    have hspec := Nat.find_spec (T.terminates A ω)
    change (modelStepTrace B_train B_eval (binomModelStep n hn B' hB')
      (binomModelDecide n B' ε δ α hδ0 hδ1 hα0 hα1) A ω (Nat.find (T.terminates A ω))).isRight
      at hspec
    rw [modelStepTrace_binom_le n hn hBt hBe ε δ α hδ0 hδ1 hα0 hα1 A ω hle] at hspec
    simp at hspec
  change T.output A ω = _
  rw [BlackBoxModelTest.output_def, hfind]
  change sumBool (modelStepTrace B_train B_eval (binomModelStep n hn B' hB')
    (binomModelDecide n B' ε δ α hδ0 hδ1 hα0 hα1) A ω (2 * K + 1)) = _
  rw [modelStepTrace_binom_stop n hn hBt hBe ε δ α hδ0 hδ1 hα0 hα1 A ω]
  rw [sumBool_inr, binomBlackBoxTest_output_eq]
  dsimp only [binomModelDecide]
  have hsum : (∑ k : Fin K,
      if hk : 2 * k.1 + 1 < 2 * K then
        if ε < |evalOutZero
            ((binomExpectedModelLog n hn B' hB' A ω (2 * K)).evalOut ⟨2 * k.1, by omega⟩) -
            evalOutZero
            ((binomExpectedModelLog n hn B' hB' A ω (2 * K)).evalOut ⟨2 * k.1 + 1, hk⟩)|
        then 1 else 0
      else 0) = binomCount A n hn B' hB' ε ω := by
    rw [binomCount_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : 2 * k.1 + 1 < 2 * K := by have := k.2; omega
    simp only [hk, ↓reduceDIte]
    have hm1 := binomExpectedModelLog_evalOutZero n hn B' hB' A ω le_rfl ⟨2 * k.1, by omega⟩
    have hm2 := binomExpectedModelLog_evalOutZero n hn B' hB' A ω le_rfl ⟨2 * k.1 + 1, hk⟩
    have hdiv1 : (2 * k.1) / 2 = k.1 := by omega
    have hdiv2 : (2 * k.1 + 1) / 2 = k.1 := by omega
    have hmod1 : (2 * k.1) % 2 = 0 := by omega
    have hmod2 : ¬ ((2 * k.1 + 1) % 2 = 0) := by omega
    have hd1 : binomStepData n hn B' hB' (2 * k.1) (by omega) ω =
        ⟨n, fun j : Fin n ↦ ω.1 ⟨k.1 * n + j.1, by
          have := splitCount_mul_le_labeled hn hB' N_ℓ N_u
          have := k.2; have := j.2; nlinarith⟩⟩ := by
      rw [binomStepData_def, ite_eq_left hmod1]; simp only [hdiv1]
    have hd2 : binomStepData n hn B' hB' (2 * k.1 + 1) hk ω =
        ⟨n - 1, fun j : Fin (n - 1) ↦ ω.1 ⟨k.1 * n + j.1, by
          have := splitCount_mul_le_labeled hn hB' N_ℓ N_u
          have := k.2; have hj : j.1 < n := by omega
          nlinarith⟩⟩ := by
      rw [binomStepData_def, ite_eq_right hmod2]; simp only [hdiv2]
    rw [hm1, hm2, hd1, hd2]
    simp only [hdiv1, hdiv2]
  rw [hsum]

/-- Equality of rejection probabilities between `binomBlackBoxModelTest` and `binomBlackBoxTest`
at effective budget `binomModelBudget n B_train B_eval`. -/
theorem binomBlackBoxModelTest_modelTestPower_eq {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (n : ℕ) (hn : 1 ≤ n) (B_train B_eval : ℝ)
    (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval)
    (ε δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (A : Algorithm X Y) (P : Measure (X × Y)) (N_ℓ N_u : ℕ) :
    modelTestPower (binomBlackBoxModelTest n hn B_train B_eval hBt hBe ε δ α hδ0 hδ1 hα0 hα1)
        A P N_ℓ N_u =
      testPower (binomBlackBoxTest n hn (binomModelBudget n B_train B_eval)
        (binomModelBudget_nonneg hn hBt hBe) ε δ α hδ0 hδ1 hα0 hα1) A P N_ℓ N_u := by
  rw [modelTestPower_def, testPower_def]
  simp only [binomBlackBoxModelTest_output_eq]

/-- Assumption-free validity of `binomBlackBoxModelTest` at level $\alpha$ over all symmetric
algorithms and probability distributions. -/
theorem binomBlackBoxModelTest_isModelAssumpFreeValid {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (n : ℕ) (hn : 1 ≤ n) (B_train B_eval : ℝ)
    (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval)
    (ε δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    IsModelAssumpFreeValid (X := X) (Y := Y)
      (binomBlackBoxModelTest n hn B_train B_eval hBt hBe ε δ α hδ0 hδ1 hα0 hα1) n hn ε δ α := by
  rw [isModelAssumpFreeValid_iff]
  intro P _ A hsym huns N_ℓ N_u
  rw [binomBlackBoxModelTest_modelTestPower_eq]
  exact binomBlackBoxTest_isAssumpFreeValid n hn (binomModelBudget n B_train B_eval)
    (binomModelBudget_nonneg hn hBt hBe) ε δ α hδ0 hδ1 hα0 hα1 P A hsym huns N_ℓ N_u

/-- Exact power formula for `binomBlackBoxModelTest`: when the effective fold count $K \ge 1$ and
$\delta < 1 - \alpha^{1/K}$, the rejection probability equals
$\alpha ((1 - \delta^*_\epsilon) / (1 - \delta))^K$. -/
theorem binomBlackBoxModelTest_power {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train B_eval : ℝ) (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval)
    (ε δ α : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (A : Algorithm X Y) (P : Measure (X × Y)) [IsProbabilityMeasure P] (N_ℓ N_u : ℕ)
    (hK : 1 ≤ splitCount n (binomModelBudget n B_train B_eval) N_ℓ N_u)
    (hδ_lt : δ < 1 - α ^ (1 / (splitCount n (binomModelBudget n B_train B_eval) N_ℓ N_u : ℝ))) :
    modelTestPower (binomBlackBoxModelTest n hn B_train B_eval hBt hBe ε δ α hδ0 hδ1 hα0 hα1)
        A P N_ℓ N_u =
      α * ((1 - instabilityProb A P hn ε) / (1 - δ)) ^
        (splitCount n (binomModelBudget n B_train B_eval) N_ℓ N_u) := by
  rw [binomBlackBoxModelTest_modelTestPower_eq]
  exact prop_test_power n hn (binomModelBudget n B_train B_eval)
    (binomModelBudget_nonneg hn hBt hBe) ε δ α hδ0 hδ1 hα0 hα1 A P N_ℓ N_u hK hδ_lt

end Papers.arxiv_2405_15107
