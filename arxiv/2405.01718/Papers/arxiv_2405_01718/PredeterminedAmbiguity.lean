module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_01718.Defs

/-!
# Robust CVaR Optimization with Predetermined Radon–Nikodym Ambiguity Sets

Formalization of Section 3 and Section 3.A (*Radon–Nikodym Derivative*) of
Xinyi Ni and Lifeng Lai, *Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk* (`arXiv:2405.01718v1`):

1. **Boundedness and dual attainment (`\eqref{eq:ori_prob}`, `\eqref{eq:dual_prob}`)**: uniform
   $\max(M, 0) / (1 - \gamma)$ bounds on all value functions and `IsGreatest` attainment of the
   inner dual maximum over $\mathcal{U}_{\mathrm{CVaR}}$ on trajectory and finite spaces.
2. **General single-supremum envelope reduction (`\eqref{eq:single_max}`) and $\varphi$-divergence
   bridges (`\eqref{eq:pp_dis}`)**: exact reduction of `kernelRobustCVaRPolicyVal` and
   `kernelRobustCVaROptVal` to `envelopePolicyVal` and `envelopeOptVal` over
   $\bigcup_{\tilde{P} \in \mathcal{P}}
   \mathrm{rnKernelAmbiguitySet}\,\tilde{P}\,(\mathrm{fun}\ \_ \_\ \mapsto \alpha^{-1})$, and
   characterizations of `klKernelAmbiguitySet` and `rnKernelAmbiguitySet` via `phiAmbiguitySet`.
3. **Section 3.A Radon–Nikodym ambiguity (`\eqref{eq:rn_prob}`, `\eqref{eq:cvar_prob}`)**: exact
   kernel composition `biUnion_rnKernelAmbiguitySet_eq`, envelope equivalence for
   `\eqref{eq:rn_prob}`, and trajectory reduction to $\mathrm{CVaR}_{\alpha / K}$ across
   $\alpha \in (0, 1]$.

## Main declarations

* `abs_cvarPolicyVal_le`, `abs_cvarOptVal_le`,
  `abs_robustCVaRPolicyVal_le`, `abs_robustCVaROptVal_le`,
  `abs_dualTrajRobustCVaRPolicyVal_le`,
  `abs_dualTrajRobustCVaROptVal_le`,
  `abs_envelopePolicyVal_le`, `abs_envelopeOptVal_le`,
  `abs_kernelRobustCVaRPolicyVal_le`,
  `abs_kernelRobustCVaROptVal_le`,
  `isGreatest_traj_rnRiskBudget_discountedReturn`,
  `isGreatest_sum_mul_finRnAmbiguitySet_of_mem_Ioc`,
  `isGreatest_finRnAmbiguitySet_finCVaR_of_mem_Ioc`.
* `kernelRobustCVaRPolicyVal_eq_envelopePolicyVal_biUnion`,
  `kernelRobustCVaRPolicyVal_eq_envelopePolicyVal_of_biUnion_eq`,
  `kernelRobustCVaROptVal_eq_envelopeOptVal_of_biUnion_eq`,
  `kernelRobustCVaRPolicyVal_le_envelopePolicyVal_of_subset`,
  `kernelRobustCVaROptVal_le_envelopeOptVal_of_subset`,
  `klKernelAmbiguitySet_eq_phiAmbiguitySet_inter`,
  `rnKernelAmbiguitySet_const_eq_phiAmbiguitySet_inter`.
* `biUnion_rnKernelAmbiguitySet_eq`,
  `kernelRobustCVaRPolicyVal_rnKernelAmbiguitySet_eq_envelopePolicyVal`,
  `kernelRobustCVaROptVal_rnKernelAmbiguitySet_eq_envelopeOptVal`,
  `sSup_rnRiskBudget_discountedReturn_eq_cvarPolicyVal`,
  `sSup_rnRiskBudget_div_integral_eq_cvarPolicyVal`,
  `sInf_sSup_rnRiskBudget_eq_cvarOptVal`.

## Source correspondence

* Section 3: `\eqref{eq:pp_dis}`, `\eqref{eq:ori_prob}`,
  `\eqref{eq:dual_prob}`, `\eqref{eq:single_max}`, Section 3.A `\eqref{eq:rn_prob}`, and
  `\eqref{eq:cvar_prob}`.
-/

public section

open Filter MeasureTheory Set InformationTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_01718

universe u

/-! ### 1. Finiteness, Boundedness, and Attainment for Eq. (2) and Eq. (3) -/

section BoundednessAndAttainment

variable {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable S] [Countable A]

/-- Uniform bound on expected $\gamma$-discounted return under any probability measure $Q$ on
trajectories when stage costs satisfy $|C(x, a)| \le M$ and $0 \le \gamma < 1$. -/
lemma abs_integral_discountedReturn_le {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    (Q : Measure (ℕ → S × A)) [IsProbabilityMeasure Q] :
    |∫ ω, MDP.discountedReturn C γ ω ∂Q| ≤ max M 0 / (1 - γ) := by
  set B : ℝ := max M 0 / (1 - γ)
  have hZ_meas : Measurable (MDP.discountedReturn C γ) :=
    MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ hC
  have hZ_bdd : ∀ ω, |MDP.discountedReturn C γ ω| ≤ B :=
    MDP.abs_discountedReturn_le hγ₀ hγ₁ hC
  have hZ_int : Integrable (MDP.discountedReturn C γ) Q :=
    (integrable_exp_mul_of_measurable_of_bdd Q 1 hZ_meas ⟨B, hZ_bdd⟩).1
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hle := integral_mono (integrable_const (-B)) hZ_int fun ω ↦ (abs_le.mp (hZ_bdd ω)).1
    simpa using hle
  · have hle := integral_mono hZ_int (integrable_const B) fun ω ↦ (abs_le.mp (hZ_bdd ω)).2
    simpa using hle

private lemma abs_csSup_le_of_nonempty {s : Set ℝ} {B : ℝ} (hne : s.Nonempty)
    (hB : ∀ y ∈ s, |y| ≤ B) : |sSup s| ≤ B := by
  rcases hne with ⟨y₀, hy₀⟩
  rw [abs_le]
  exact ⟨(abs_le.mp (hB y₀ hy₀)).1.trans (le_csSup ⟨B, fun y hy ↦ (abs_le.mp (hB y hy)).2⟩ hy₀),
    csSup_le ⟨y₀, hy₀⟩ fun y hy ↦ (abs_le.mp (hB y hy)).2⟩

private lemma abs_csInf_le_of_nonempty {s : Set ℝ} {B : ℝ} (hne : s.Nonempty)
    (hB : ∀ y ∈ s, |y| ≤ B) : |sInf s| ≤ B := by
  rcases hne with ⟨y₀, hy₀⟩
  rw [abs_le]
  exact ⟨le_csInf ⟨y₀, hy₀⟩ fun y hy ↦ (abs_le.mp (hB y hy)).1,
    (csInf_le ⟨-B, fun y hy ↦ (abs_le.mp (hB y hy)).1⟩ hy₀).trans (abs_le.mp (hB y₀ hy₀)).2⟩

/-- Pointwise monotonicity of `sInf (Set.range _)` for functions bounded below. -/
lemma csInf_range_le_csInf_range {ι : Type*} {f g : ι → ℝ} {B : ℝ}
    (hf : ∀ i, -B ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    sInf (Set.range f) ≤ sInf (Set.range g) := by
  by_cases hι : Nonempty ι
  swap
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    rw [Set.range_eq_empty, Set.range_eq_empty]
  refine le_csInf (Set.range_nonempty g) ?_
  rintro _ ⟨i, rfl⟩
  have hbdd : BddBelow (Set.range f) := ⟨-B, by rintro _ ⟨j, rfl⟩; exact hf j⟩
  exact (csInf_le hbdd ⟨i, rfl⟩).trans (hfg i)

/-- Uniform bound on nominal trajectory $\mathrm{CVaR}_\alpha$ policy evaluation. -/
theorem abs_cvarPolicyVal_le (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    |cvarPolicyVal P C γ α π x₀| ≤ max M 0 / (1 - γ) := by
  rw [cvarPolicyVal_apply, rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget hα
    (MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ hC)
    ⟨max M 0 / (1 - γ), MDP.abs_discountedReturn_le hγ₀ hγ₁ hC⟩]
  refine abs_csSup_le_of_nonempty
    ⟨_, ⟨MDP.trajMeasure P π x₀,
      self_mem_rnRiskBudget _ (one_le_inv₀ hα.1 |>.mpr hα.2), rfl⟩⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩; let _ : IsProbabilityMeasure Q := hQ.1
  exact abs_integral_discountedReturn_le hγ₀ hγ₁ hC Q

/-- Uniform bound on optimal nominal trajectory $\mathrm{CVaR}_\alpha$. -/
theorem abs_cvarOptVal_le [Nonempty A] (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    |cvarOptVal P C γ α x₀| ≤ max M 0 / (1 - γ) := by
  have : Nonempty (MDP.HistoryPolicy S A) := ⟨fun _ _ ↦ PMF.pure (Classical.arbitrary A)⟩
  rw [cvarOptVal_apply]; refine abs_csInf_le_of_nonempty (Set.range_nonempty _) ?_
  rintro _ ⟨π, rfl⟩; exact abs_cvarPolicyVal_le P hγ₀ hγ₁ hC hα π x₀

/-- Uniform bound on trajectory-level robust $\mathrm{CVaR}_\alpha$ policy evaluation. -/
theorem abs_robustCVaRPolicyVal_le {Pcal : Set (S → A → PMF S)} (hP : Pcal.Nonempty)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    |robustCVaRPolicyVal Pcal C γ α π x₀| ≤ max M 0 / (1 - γ) := by
  rw [robustCVaRPolicyVal_apply]; refine abs_csSup_le_of_nonempty (hP.image _) ?_
  rintro _ ⟨Ptilde, _, rfl⟩; dsimp only
  rw [← cvarPolicyVal_apply]; exact abs_cvarPolicyVal_le Ptilde hγ₀ hγ₁ hC hα π x₀

/-- Uniform bound on optimal trajectory-level robust $\mathrm{CVaR}_\alpha$ value. -/
theorem abs_robustCVaROptVal_le [Nonempty A] {Pcal : Set (S → A → PMF S)} (hP : Pcal.Nonempty)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    |robustCVaROptVal Pcal C γ α x₀| ≤ max M 0 / (1 - γ) := by
  have : Nonempty (MDP.HistoryPolicy S A) := ⟨fun _ _ ↦ PMF.pure (Classical.arbitrary A)⟩
  rw [robustCVaROptVal_apply]; refine abs_csInf_le_of_nonempty (Set.range_nonempty _) ?_
  rintro _ ⟨π, rfl⟩; exact abs_robustCVaRPolicyVal_le hP hγ₀ hγ₁ hC hα π x₀

/-- Uniform bound on trajectory-level dual robust $\mathrm{CVaR}_\alpha$ policy evaluation. -/
theorem abs_dualTrajRobustCVaRPolicyVal_le {Pcal : Set (S → A → PMF S)} (hP : Pcal.Nonempty)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    |dualTrajRobustCVaRPolicyVal Pcal C γ α π x₀| ≤ max M 0 / (1 - γ) := by
  rw [dualTrajRobustCVaRPolicyVal_eq_robustCVaRPolicyVal Pcal hγ₀ hγ₁ hC hα π x₀]
  exact abs_robustCVaRPolicyVal_le hP hγ₀ hγ₁ hC hα π x₀

/-- Uniform bound on trajectory-level dual robust $\mathrm{CVaR}_\alpha$ optimal value. -/
theorem abs_dualTrajRobustCVaROptVal_le [Nonempty A] {Pcal : Set (S → A → PMF S)}
    (hP : Pcal.Nonempty) {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x a, |C x a| ≤ M) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    |dualTrajRobustCVaROptVal Pcal C γ α x₀| ≤ max M 0 / (1 - γ) := by
  rw [dualTrajRobustCVaROptVal_eq_robustCVaROptVal Pcal hγ₀ hγ₁ hC hα x₀]
  exact abs_robustCVaROptVal_le hP hγ₀ hγ₁ hC hα x₀

/-- Uniform bound on single-supremum envelope policy evaluation (`\eqref{eq:single_max}`). -/
theorem abs_envelopePolicyVal_le {Qcal : Set (S → A → PMF S)} (hQ : Qcal.Nonempty)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    (π : MDP.HistoryPolicy S A) (x₀ : S) :
    |envelopePolicyVal Qcal C γ π x₀| ≤ max M 0 / (1 - γ) := by
  rw [envelopePolicyVal_apply]; refine abs_csSup_le_of_nonempty (hQ.image _) ?_
  rintro _ ⟨Q, _, rfl⟩; exact abs_integral_discountedReturn_le hγ₀ hγ₁ hC (MDP.trajMeasure Q π x₀)

/-- Uniform bound on single-supremum envelope optimal value (`\eqref{eq:single_max}`). -/
theorem abs_envelopeOptVal_le [Nonempty A] {Qcal : Set (S → A → PMF S)} (hQ : Qcal.Nonempty)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M) (x₀ : S) :
    |envelopeOptVal Qcal C γ x₀| ≤ max M 0 / (1 - γ) := by
  have : Nonempty (MDP.HistoryPolicy S A) := ⟨fun _ _ ↦ PMF.pure (Classical.arbitrary A)⟩
  rw [envelopeOptVal_apply]; refine abs_csInf_le_of_nonempty (Set.range_nonempty _) ?_
  rintro _ ⟨π, rfl⟩; exact abs_envelopePolicyVal_le hQ hγ₀ hγ₁ hC π x₀

/-- Uniform bound on kernel-level dual robust $\mathrm{CVaR}_\alpha$ policy evaluation. -/
theorem abs_kernelRobustCVaRPolicyVal_le {Pcal : Set (S → A → PMF S)} (hP : Pcal.Nonempty)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    |kernelRobustCVaRPolicyVal Pcal C γ α π x₀| ≤ max M 0 / (1 - γ) := by
  rw [kernelRobustCVaRPolicyVal_apply]; refine abs_csSup_le_of_nonempty (hP.image _) ?_
  rintro _ ⟨Ptilde, _, rfl⟩; dsimp only
  rw [← envelopePolicyVal_apply]
  exact abs_envelopePolicyVal_le
    ⟨Ptilde, self_mem_rnKernelAmbiguitySet fun _ _ ↦ one_le_inv₀ hα.1 |>.mpr hα.2⟩
    hγ₀ hγ₁ hC π x₀

/-- Uniform bound on kernel-level dual robust $\mathrm{CVaR}_\alpha$ optimal value. -/
theorem abs_kernelRobustCVaROptVal_le [Nonempty A] {Pcal : Set (S → A → PMF S)}
    (hP : Pcal.Nonempty) {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hC : ∀ x a, |C x a| ≤ M) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    |kernelRobustCVaROptVal Pcal C γ α x₀| ≤ max M 0 / (1 - γ) := by
  have : Nonempty (MDP.HistoryPolicy S A) := ⟨fun _ _ ↦ PMF.pure (Classical.arbitrary A)⟩
  rw [kernelRobustCVaROptVal_apply]; refine abs_csInf_le_of_nonempty (Set.range_nonempty _) ?_
  rintro _ ⟨π, rfl⟩; exact abs_kernelRobustCVaRPolicyVal_le hP hγ₀ hγ₁ hC hα π x₀

/-- **Attainment (`IsGreatest`) of the inner trajectory-level dual maximum over
$\mathcal{U}_{\mathrm{CVaR}}$** in `\eqref{eq:dual_prob}` across all $\alpha \in (0, 1]$. -/
theorem isGreatest_traj_rnRiskBudget_discountedReturn (Ptilde : S → A → PMF S)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    IsGreatest ((fun Q : Measure (ℕ → S × A) ↦ ∫ ω, MDP.discountedReturn C γ ω ∂Q) ''
      rnRiskBudget (MDP.trajMeasure Ptilde π x₀) α⁻¹)
      (cvarPolicyVal Ptilde C γ α π x₀) := by
  have hZ_meas : Measurable (MDP.discountedReturn C γ) :=
    MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ hC
  have hZ_bdd : ∃ B, ∀ ω, |MDP.discountedReturn C γ ω| ≤ B :=
    ⟨max M 0 / (1 - γ), MDP.abs_discountedReturn_le hγ₀ hγ₁ hC⟩
  rw [cvarPolicyVal_apply]
  rcases hα.2.eq_or_lt with rfl | hα_lt
  · have hint := rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget
      (P := MDP.trajMeasure Ptilde π x₀) (α := 1) ⟨zero_lt_one, le_rfl⟩ hZ_meas hZ_bdd
    rw [inv_one, rnRiskBudget_one, Set.image_singleton] at hint ⊢
    rw [hint, csSup_singleton]; exact isGreatest_singleton
  · exact isGreatest_integral_rnRiskBudget ⟨hα.1, hα_lt⟩ hZ_meas hZ_bdd

/-- **Attainment (`IsGreatest`) of the discrete Radon–Nikodym dual maximum over
`finRnAmbiguitySet p α⁻¹`** for all $\alpha \in (0, 1]$. -/
theorem isGreatest_sum_mul_finRnAmbiguitySet_of_mem_Ioc {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (Z : Ω → ℝ) :
    IsGreatest ((fun q : Ω → ℝ ↦ ∑ ω, q ω * Z ω) '' finRnAmbiguitySet p α⁻¹)
      (finCVaR p (1 - α) Z) := by
  rcases hα.2.eq_or_lt with rfl | hα_lt
  · rw [inv_one, finRnAmbiguitySet_one hp, Set.image_singleton, sub_self,
      finCVaR_of_nonpos p le_rfl Z]
    exact isGreatest_singleton
  · exact isGreatest_sum_mul_finRnAmbiguitySet hp ⟨hα.1, hα_lt⟩ Z

/-- **Attainment (`IsGreatest`) of the finite-state robust $\mathrm{CVaR}$ maximum over
`finRnAmbiguitySet p K`** for all $1 \le K$ and $\alpha \in (0, 1]$ with $\alpha < K$. -/
theorem isGreatest_finRnAmbiguitySet_finCVaR_of_mem_Ioc {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {K α : ℝ} (hK : 1 ≤ K) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hαK : α < K) (Z : Ω → ℝ) :
    IsGreatest ((fun ptilde : Ω → ℝ ↦ finCVaR ptilde (1 - α) Z) '' finRnAmbiguitySet p K)
      (finCVaR p (1 - α / K) Z) := by
  rcases hα.2.eq_or_lt with rfl | hα_lt
  · have hK_pos : 0 < K := zero_lt_one.trans hαK
    have h1K : 1 / K ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos zero_lt_one hK_pos, (div_lt_one hK_pos).mpr hαK⟩
    have hcongr : ((fun ptilde : Ω → ℝ ↦ finCVaR ptilde (1 - 1) Z) '' finRnAmbiguitySet p K) =
        ((fun ptilde : Ω → ℝ ↦ ∑ ω, ptilde ω * Z ω) '' finRnAmbiguitySet p (1 / K)⁻¹) := by
      rw [one_div, inv_inv]
      ext y; simp only [Set.mem_image, sub_self]
      refine exists_congr fun q ↦ and_congr_right fun _ ↦ ?_
      rw [finCVaR_of_nonpos q le_rfl Z]
    rw [hcongr]; exact isGreatest_sum_mul_finRnAmbiguitySet hp h1K Z
  · exact isGreatest_finRnAmbiguitySet_finCVaR hp hK ⟨hα.1, hα_lt⟩ Z

end BoundednessAndAttainment

/-! ### 2. General Single-Max Envelope Reduction (Eq. (4)) -/

section SingleMaxEnvelopeReduction

variable {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable S] [Countable A]

/-- **General single-supremum envelope reduction (`\eqref{eq:single_max}`)** for policy
evaluation: `kernelRobustCVaRPolicyVal` over $\mathcal{P}$ coincides with `envelopePolicyVal` over
$\bigcup_{\tilde{P} \in \mathcal{P}}
\mathrm{rnKernelAmbiguitySet}\,\tilde{P}\,(\mathrm{fun}\ \_ \_\ \mapsto \alpha^{-1})$. -/
theorem kernelRobustCVaRPolicyVal_eq_envelopePolicyVal_biUnion
    (Pcal : Set (S → A → PMF S)) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    kernelRobustCVaRPolicyVal Pcal C γ α π x₀ =
      envelopePolicyVal
        (⋃ Ptilde ∈ Pcal, rnKernelAmbiguitySet Ptilde (fun _ _ ↦ α⁻¹)) C γ π x₀ := by
  by_cases hP : Pcal.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hP; subst hP
    simp [kernelRobustCVaRPolicyVal_apply, envelopePolicyVal_apply]
  set f : (S → A → PMF S) → ℝ := fun Q ↦
    ∫ ω, MDP.discountedReturn C γ ω ∂MDP.trajMeasure Q π x₀
  set U : Set (S → A → PMF S) :=
    ⋃ Ptilde ∈ Pcal, rnKernelAmbiguitySet Ptilde (fun _ _ ↦ α⁻¹)
  have h1α : 1 ≤ α⁻¹ := one_le_inv₀ hα.1 |>.mpr hα.2
  have hU_ne : U.Nonempty := by
    obtain ⟨P₀, hP₀⟩ := hP
    exact ⟨P₀, Set.mem_biUnion hP₀ (self_mem_rnKernelAmbiguitySet fun _ _ ↦ h1α)⟩
  have hB : ∀ Q : S → A → PMF S, f Q ≤ max M 0 / (1 - γ) := fun Q ↦
    (le_abs_self _).trans (abs_integral_discountedReturn_le hγ₀ hγ₁ hC (MDP.trajMeasure Q π x₀))
  have hU_bdd : BddAbove (f '' U) := ⟨max M 0 / (1 - γ), by rintro _ ⟨Q, _, rfl⟩; exact hB Q⟩
  have houter_bdd : BddAbove ((fun Ptilde : S → A → PMF S ↦
      sSup (f '' rnKernelAmbiguitySet Ptilde (fun _ _ ↦ α⁻¹))) '' Pcal) :=
    ⟨max M 0 / (1 - γ), by
      rintro _ ⟨Ptilde, _, rfl⟩
      refine csSup_le ⟨f Ptilde, ⟨Ptilde,
        self_mem_rnKernelAmbiguitySet fun _ _ ↦ h1α, rfl⟩⟩ ?_
      rintro _ ⟨Q, _, rfl⟩; exact hB Q⟩
  rw [kernelRobustCVaRPolicyVal_apply, envelopePolicyVal_apply]
  refine le_antisymm (csSup_le (hP.image _) ?_) (csSup_le (hU_ne.image f) ?_)
  · rintro _ ⟨Ptilde, hPt, rfl⟩
    refine csSup_le ⟨f Ptilde, ⟨Ptilde,
      self_mem_rnKernelAmbiguitySet fun _ _ ↦ h1α, rfl⟩⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩; exact le_csSup hU_bdd ⟨Q, Set.mem_biUnion hPt hQ, rfl⟩
  · rintro _ ⟨Q, hQ_mem, rfl⟩
    rw [Set.mem_iUnion₂] at hQ_mem; obtain ⟨Ptilde, hPt, hQ⟩ := hQ_mem
    have hPt_bdd : BddAbove (f '' rnKernelAmbiguitySet Ptilde (fun _ _ ↦ α⁻¹)) :=
      ⟨max M 0 / (1 - γ), by rintro _ ⟨Q', _, rfl⟩; exact hB Q'⟩
    exact (le_csSup hPt_bdd ⟨Q, hQ, rfl⟩).trans (le_csSup houter_bdd ⟨Ptilde, hPt, rfl⟩)

/-- **General single-supremum envelope reduction (`\eqref{eq:single_max}`)** under an explicit
envelope identity. -/
theorem kernelRobustCVaRPolicyVal_eq_envelopePolicyVal_of_biUnion_eq
    {Pcal Qcal : Set (S → A → PMF S)} {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hU : (⋃ Ptilde ∈ Pcal, rnKernelAmbiguitySet Ptilde (fun _ _ ↦ α⁻¹)) = Qcal)
    (π : MDP.HistoryPolicy S A) (x₀ : S) :
    kernelRobustCVaRPolicyVal Pcal C γ α π x₀ = envelopePolicyVal Qcal C γ π x₀ := by
  rw [kernelRobustCVaRPolicyVal_eq_envelopePolicyVal_biUnion Pcal hγ₀ hγ₁ hC hα π x₀, hU]

/-- **Optimal-value single-supremum envelope reduction (`\eqref{eq:single_max}`)**. -/
theorem kernelRobustCVaROptVal_eq_envelopeOptVal_of_biUnion_eq
    {Pcal Qcal : Set (S → A → PMF S)} {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hU : (⋃ Ptilde ∈ Pcal, rnKernelAmbiguitySet Ptilde (fun _ _ ↦ α⁻¹)) = Qcal)
    (x₀ : S) :
    kernelRobustCVaROptVal Pcal C γ α x₀ = envelopeOptVal Qcal C γ x₀ := by
  rw [kernelRobustCVaROptVal_apply, envelopeOptVal_apply]
  congr 1; ext y; simp only [Set.mem_range]
  exact exists_congr fun π ↦ by
    rw [kernelRobustCVaRPolicyVal_eq_envelopePolicyVal_of_biUnion_eq hγ₀ hγ₁ hC hα hU π x₀]

/-- **Envelope upper-bound relaxation for policy evaluation (`\eqref{eq:single_max}`)**. -/
theorem kernelRobustCVaRPolicyVal_le_envelopePolicyVal_of_subset
    {Pcal Qcal : Set (S → A → PMF S)} (hP : Pcal.Nonempty)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hsub : (⋃ Ptilde ∈ Pcal, rnKernelAmbiguitySet Ptilde (fun _ _ ↦ α⁻¹)) ⊆ Qcal)
    (π : MDP.HistoryPolicy S A) (x₀ : S) :
    kernelRobustCVaRPolicyVal Pcal C γ α π x₀ ≤ envelopePolicyVal Qcal C γ π x₀ := by
  rw [kernelRobustCVaRPolicyVal_eq_envelopePolicyVal_biUnion Pcal hγ₀ hγ₁ hC hα π x₀,
    envelopePolicyVal_apply, envelopePolicyVal_apply]
  obtain ⟨P₀, hP₀⟩ := hP
  have hU_ne : (⋃ Ptilde ∈ Pcal, rnKernelAmbiguitySet Ptilde (fun _ _ ↦ α⁻¹)).Nonempty :=
    ⟨P₀, Set.mem_biUnion hP₀
      (self_mem_rnKernelAmbiguitySet fun _ _ ↦ one_le_inv₀ hα.1 |>.mpr hα.2)⟩
  have hQ_bdd : BddAbove ((fun Q : S → A → PMF S ↦
      ∫ ω, MDP.discountedReturn C γ ω ∂MDP.trajMeasure Q π x₀) '' Qcal) :=
    ⟨max M 0 / (1 - γ), by
      rintro _ ⟨Q, _, rfl⟩
      exact (le_abs_self _).trans
        (abs_integral_discountedReturn_le hγ₀ hγ₁ hC (MDP.trajMeasure Q π x₀))⟩
  exact csSup_le_csSup hQ_bdd (hU_ne.image _) (Set.image_mono hsub)

/-- **Envelope upper-bound relaxation for optimal values (`\eqref{eq:single_max}`)**. -/
theorem kernelRobustCVaROptVal_le_envelopeOptVal_of_subset
    {Pcal Qcal : Set (S → A → PMF S)} (hP : Pcal.Nonempty)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hsub : (⋃ Ptilde ∈ Pcal, rnKernelAmbiguitySet Ptilde (fun _ _ ↦ α⁻¹)) ⊆ Qcal)
    (x₀ : S) :
    kernelRobustCVaROptVal Pcal C γ α x₀ ≤ envelopeOptVal Qcal C γ x₀ := by
  rw [kernelRobustCVaROptVal_apply, envelopeOptVal_apply]
  exact csInf_range_le_csInf_range
    (fun π ↦ (abs_le.mp (abs_kernelRobustCVaRPolicyVal_le hP hγ₀ hγ₁ hC hα π x₀)).1)
    (fun π ↦ kernelRobustCVaRPolicyVal_le_envelopePolicyVal_of_subset hP hγ₀ hγ₁ hC hα hsub π x₀)

end SingleMaxEnvelopeReduction

/-! ### 3. Section 3.A: Radon–Nikodym Derivative Ambiguity (Eq. (5) and CVaR Reduction) -/

section RadonNikodymAmbiguity

private noncomputable def convexCombPMF {S : Type*} (p q : PMF S) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : PMF S :=
  ⟨fun x' ↦ ENNReal.ofReal a * p x' + ENNReal.ofReal b * q x', by
    have hsum : (∑' x', (ENNReal.ofReal a * p x' + ENNReal.ofReal b * q x')) = 1 := by
      rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        p.tsum_coe, q.tsum_coe, mul_one, mul_one, ← ENNReal.ofReal_add ha hb,
        hab, ENNReal.ofReal_one]
    exact hsum ▸ CompleteLattice.summable.hasSum⟩

@[simp]
private lemma convexCombPMF_toReal_apply {S : Type*} (p q : PMF S) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x' : S) :
    (convexCombPMF p q ha hb hab x').toReal = a * (p x').toReal + b * (q x').toReal := by
  change (ENNReal.ofReal a * p x' + ENNReal.ofReal b * q x').toReal = _
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (p.apply_ne_top x'))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (q.apply_ne_top x')),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

/-- **Exact composition of Radon–Nikodym transition-kernel ambiguity sets**: for any transition
kernel $P : S \to A \to \mathrm{PMF}(S)$, budget $K : S \to A \to \mathbb{R}$ with
$1 \le K(x, a)$ everywhere, and $\alpha \in (0, 1]$,
$$\bigcup_{\tilde{P} \in \mathrm{rnKernelAmbiguitySet}\,P\,K}
\mathrm{rnKernelAmbiguitySet}\,\tilde{P}\,(\mathrm{fun}\ \_ \_\ \mapsto \alpha^{-1}) =
\mathrm{rnKernelAmbiguitySet}\,P\,(\mathrm{fun}\ x\ a \mapsto K(x, a) / \alpha).$$ -/
theorem biUnion_rnKernelAmbiguitySet_eq {S A : Type*} (P : S → A → PMF S)
    {K : S → A → ℝ} (hK : ∀ x a, 1 ≤ K x a) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (⋃ Ptilde ∈ rnKernelAmbiguitySet P K, rnKernelAmbiguitySet Ptilde (fun _ _ ↦ α⁻¹)) =
      rnKernelAmbiguitySet P (fun x a ↦ K x a / α) := by
  ext Q
  simp only [Set.mem_iUnion₂, mem_rnKernelAmbiguitySet_iff]
  refine ⟨?_, fun hQ ↦ ?_⟩
  · rintro ⟨Ptilde, hPt, hQPt⟩ x a x'
    calc (Q x a x').toReal
        ≤ α⁻¹ * (Ptilde x a x').toReal := hQPt x a x'
      _ ≤ α⁻¹ * (K x a * (P x a x').toReal) :=
          mul_le_mul_of_nonneg_left (hPt x a x') (inv_nonneg.mpr hα.1.le)
      _ = (K x a / α) * (P x a x').toReal := by rw [div_eq_inv_mul, mul_assoc]
  · classical
    let Ptilde : S → A → PMF S := fun x a ↦
      if hlt : α < K x a then
        convexCombPMF (P x a) (Q x a)
          (div_nonneg (mul_nonneg (zero_le_one.trans (hK x a)) (sub_nonneg.mpr hα.2))
            (sub_pos.mpr hlt).le)
          (div_nonneg (mul_nonneg hα.1.le (sub_nonneg.mpr (hK x a))) (sub_pos.mpr hlt).le)
          (by
            rw [← add_div, show K x a * (1 - α) + α * (K x a - 1) = K x a - α by ring,
              div_self (sub_pos.mpr hlt).ne'])
      else Q x a
    refine ⟨Ptilde, fun x a x' ↦ ?_, fun x a x' ↦ ?_⟩
    · dsimp only [Ptilde]
      split_ifs with hlt
      · rw [convexCombPMF_toReal_apply]
        set p := (P x a x').toReal; set q := (Q x a x').toReal
        have hdiff : 0 < K x a - α := sub_pos.mpr hlt
        have hK1 : 0 ≤ K x a - 1 := sub_nonneg.mpr (hK x a)
        have hqp : α * q ≤ K x a * p := by
          have h1 := mul_le_mul_of_nonneg_left (hQ x a x') hα.1.le
          rwa [← mul_assoc, mul_div_cancel₀ _ hα.1.ne'] at h1
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hdiff]
        nlinarith
      · have hK_eq1 : K x a = 1 := le_antisymm (not_lt.mp hlt |>.trans hα.2) (hK x a)
        have hα_eq1 : α = 1 := le_antisymm hα.2 ((hK x a).trans (not_lt.mp hlt))
        simpa [hK_eq1, hα_eq1] using hQ x a x'
    · dsimp only [Ptilde]
      split_ifs with hlt
      · rw [convexCombPMF_toReal_apply]
        set p := (P x a x').toReal; set q := (Q x a x').toReal
        have hdiff : 0 < K x a - α := sub_pos.mpr hlt
        have hα1 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
        have hqp : α * q ≤ K x a * p := by
          have h1 := mul_le_mul_of_nonneg_left (hQ x a x') hα.1.le
          rwa [← mul_assoc, mul_div_cancel₀ _ hα.1.ne'] at h1
        have hdiv : α * q ≤
            K x a * (1 - α) / (K x a - α) * p + α * (K x a - 1) / (K x a - α) * q := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hdiff]
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hα.1.le)
        rwa [inv_mul_cancel_left₀ hα.1.ne'] at hmul
      · exact le_mul_of_one_le_left ENNReal.toReal_nonneg (one_le_inv₀ hα.1 |>.mpr hα.2)

variable {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable S] [Countable A]

/-- **Section 3.A Radon–Nikodym policy envelope reduction (`\eqref{eq:rn_prob}`)**. -/
theorem kernelRobustCVaRPolicyVal_rnKernelAmbiguitySet_eq_envelopePolicyVal
    (P : S → A → PMF S) {K : S → A → ℝ} (hK : ∀ x a, 1 ≤ K x a)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    kernelRobustCVaRPolicyVal (rnKernelAmbiguitySet P K) C γ α π x₀ =
      envelopePolicyVal (rnKernelAmbiguitySet P (fun x a ↦ K x a / α)) C γ π x₀ :=
  kernelRobustCVaRPolicyVal_eq_envelopePolicyVal_of_biUnion_eq hγ₀ hγ₁ hC hα
    (biUnion_rnKernelAmbiguitySet_eq P hK hα) π x₀

/-- **Section 3.A Radon–Nikodym optimal-value envelope reduction (`\eqref{eq:rn_prob}`)**. -/
theorem kernelRobustCVaROptVal_rnKernelAmbiguitySet_eq_envelopeOptVal
    (P : S → A → PMF S) {K : S → A → ℝ} (hK : ∀ x a, 1 ≤ K x a)
    {C : S → A → ℝ} {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    kernelRobustCVaROptVal (rnKernelAmbiguitySet P K) C γ α x₀ =
      envelopeOptVal (rnKernelAmbiguitySet P (fun x a ↦ K x a / α)) C γ x₀ :=
  kernelRobustCVaROptVal_eq_envelopeOptVal_of_biUnion_eq hγ₀ hγ₁ hC hα
    (biUnion_rnKernelAmbiguitySet_eq P hK hα) x₀

/-- **Trajectory-level Radon–Nikodym robust $\mathrm{CVaR}_\alpha$ reduction to
$\mathrm{CVaR}_{\alpha / K}$ (`\eqref{eq:cvar_prob}`)** for policy evaluation across all
$\alpha \in (0, 1]$. -/
theorem sSup_rnRiskBudget_discountedReturn_eq_cvarPolicyVal
    (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {K α : ℝ} (hK : 1 ≤ K) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (π : MDP.HistoryPolicy S A) (x₀ : S) :
    sSup ((fun Ptilde : Measure (ℕ → S × A) ↦
      rvExpectedShortfall Ptilde (1 - α) (MDP.discountedReturn C γ)) ''
        rnRiskBudget (MDP.trajMeasure P π x₀) K) =
      cvarPolicyVal P C γ (α / K) π x₀ := by
  have hZ_meas : Measurable (MDP.discountedReturn C γ) :=
    MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ hC
  have hZ_bdd : ∃ B, ∀ ω, |MDP.discountedReturn C γ ω| ≤ B :=
    ⟨max M 0 / (1 - γ), MDP.abs_discountedReturn_le hγ₀ hγ₁ hC⟩
  rw [cvarPolicyVal_apply]
  rcases hα.2.eq_or_lt with rfl | hα_lt
  · have himg : ((fun Ptilde : Measure (ℕ → S × A) ↦
        rvExpectedShortfall Ptilde (1 - 1) (MDP.discountedReturn C γ)) ''
          rnRiskBudget (MDP.trajMeasure P π x₀) K) =
        ((fun Q : Measure (ℕ → S × A) ↦ ∫ ω, MDP.discountedReturn C γ ω ∂Q) ''
          rnRiskBudget (MDP.trajMeasure P π x₀) K) := by
      ext v; simp only [Set.mem_image]
      refine exists_congr fun Q ↦ and_congr_right fun hQ ↦ ?_
      let _ : IsProbabilityMeasure Q := hQ.1
      let _ : IsProbabilityMeasure (Q.map (MDP.discountedReturn C γ)) :=
        (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
      rw [sub_self, rvExpectedShortfall_apply, expectedShortfall_zero]
      exact (integral_map hZ_meas.aemeasurable aestronglyMeasurable_id).symm ▸ Iff.rfl
    have hK_pos : 0 < K := zero_lt_one.trans_le hK
    have h1K : 1 / K ∈ Set.Ioc (0 : ℝ) 1 := ⟨one_div_pos.mpr hK_pos, (div_le_one hK_pos).mpr hK⟩
    have hKinv : K = (1 / K)⁻¹ := by simp
    rw [himg]; nth_rw 1 [hKinv]
    exact (rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget (P := MDP.trajMeasure P π x₀)
      h1K hZ_meas hZ_bdd).symm
  · exact sSup_rnRiskBudget_rvExpectedShortfall_eq hK ⟨hα.1, hα_lt⟩ hZ_meas hZ_bdd

/-- **Trajectory-level single-supremum Radon–Nikodym dual equivalence with
$\mathrm{CVaR}_{\alpha / K}$ (`\eqref{eq:rn_prob}` and `\eqref{eq:cvar_prob}`)**. -/
theorem sSup_rnRiskBudget_div_integral_eq_cvarPolicyVal
    (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    (K : ℝ) {α : ℝ} (hα : 0 < α) (hαK : α ≤ K)
    (π : MDP.HistoryPolicy S A) (x₀ : S) :
    sSup ((fun Q : Measure (ℕ → S × A) ↦ ∫ ω, MDP.discountedReturn C γ ω ∂Q) ''
      rnRiskBudget (MDP.trajMeasure P π x₀) (K / α)) =
      cvarPolicyVal P C γ (α / K) π x₀ := by
  have hK_pos : 0 < K := hα.trans_le hαK
  have hαK_Ioc : α / K ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos hα hK_pos, (div_le_one hK_pos).mpr hαK⟩
  rw [cvarPolicyVal_apply, ← inv_div α K]
  exact (rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget hαK_Ioc
    (MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ hC)
    ⟨max M 0 / (1 - γ), MDP.abs_discountedReturn_le hγ₀ hγ₁ hC⟩).symm

/-- **Optimal-value trajectory-level Radon–Nikodym robust $\mathrm{CVaR}_\alpha$ reduction to
$\mathrm{cvarOptVal}$ at confidence level $\alpha / K$ (`\eqref{eq:cvar_prob}`)** across all
$\alpha \in (0, 1]$. -/
theorem sInf_sSup_rnRiskBudget_eq_cvarOptVal
    (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {K α : ℝ} (hK : 1 ≤ K) (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    sInf (Set.range fun π : MDP.HistoryPolicy S A ↦
      sSup ((fun Ptilde : Measure (ℕ → S × A) ↦
        rvExpectedShortfall Ptilde (1 - α) (MDP.discountedReturn C γ)) ''
          rnRiskBudget (MDP.trajMeasure P π x₀) K)) =
      cvarOptVal P C γ (α / K) x₀ := by
  rw [cvarOptVal_apply]
  congr 1; ext y; simp only [Set.mem_range]
  exact exists_congr fun π ↦ by
    rw [sSup_rnRiskBudget_discountedReturn_eq_cvarPolicyVal P hγ₀ hγ₁ hC hK hα π x₀]

end RadonNikodymAmbiguity

/-! ### 4. $\varphi$-Divergence Ambiguity Bridges (Eq. (1)) -/

section PhiDivergenceBridges

/-- **Equation (1) (`\eqref{eq:pp_dis}`) $\varphi$-divergence bridge for KL ambiguity**:
`klKernelAmbiguitySet P K` equals the rectangular `phiAmbiguitySet` for `InformationTheory.klFun`
intersected with absolute continuity relative to `P`. -/
theorem klKernelAmbiguitySet_eq_phiAmbiguitySet_inter {S A : Type*} [Finite S]
    (P : S → A → PMF S) (K : S → A → ℝ) :
    klKernelAmbiguitySet P K =
      phiAmbiguitySet P InformationTheory.klFun K ∩
        {Q | ∀ x a x', P x a x' = 0 → Q x a x' = 0} := by
  let _ : Fintype S := Fintype.ofFinite S
  ext Q
  refine ⟨fun hQ ↦ ⟨klKernelAmbiguitySet_subset_phiAmbiguitySet P K hQ, fun x a x' hp0 ↦
      (mem_klKernelAmbiguitySet_iff_fintype.mp hQ x a).1 x' hp0⟩, ?_⟩
  rintro ⟨hphi, _⟩
  exact (phiAmbiguitySet_klFun_eq_klKernelAmbiguitySet P K).subset hphi

/-- **Equation (1) (`\eqref{eq:pp_dis}`) $\varphi$-divergence bridge for Radon–Nikodym ambiguity**:
with $\varphi_K(u) = \max(u - K, 0)$ and radius $0$, `rnKernelAmbiguitySet P (fun _ _ ↦ K)`
equals `phiAmbiguitySet P (fun u ↦ max (u - K) 0) (fun _ _ ↦ 0)` intersected with absolute
continuity relative to `P`. -/
theorem rnKernelAmbiguitySet_const_eq_phiAmbiguitySet_inter {S A : Type*} [Finite S]
    (P : S → A → PMF S) (K : ℝ) :
    rnKernelAmbiguitySet P (fun _ _ ↦ K) =
      phiAmbiguitySet P (fun u ↦ max (u - K) 0) (fun _ _ ↦ 0) ∩
        {Q | ∀ x a x', P x a x' = 0 → Q x a x' = 0} := by
  let _ : Fintype S := Fintype.ofFinite S
  set φ : ℝ → ℝ := fun u ↦ max (u - K) 0
  ext Q
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_rnKernelAmbiguitySet_iff,
    mem_phiAmbiguitySet_iff]
  by_cases hK : 1 ≤ K
  · have hconv : ConvexOn ℝ (Set.Ioi 0) φ :=
      ((convexOn_id (convex_Ioi (0 : ℝ))).sub (concaveOn_const K (convex_Ioi 0))).sup
        (convexOn_const 0 (convex_Ioi 0))
    have hφ1 : φ 1 = 0 := max_eq_right (sub_nonpos.mpr hK)
    have hcont0 : Tendsto φ (nhdsWithin 0 (Set.Ioi 0)) (nhds (φ 0)) := by
      have hcont : Continuous φ := by fun_prop
      exact (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    constructor
    · intro hQ
      have hac : ∀ x a x', P x a x' = 0 → Q x a x' = 0 := fun x a x' hp0 ↦ by
        have hle := hQ x a x'
        rw [hp0, ENNReal.toReal_zero, mul_zero] at hle
        exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle ENNReal.toReal_nonneg)
          |>.resolve_right ((Q x a).apply_ne_top x')
      refine ⟨fun x a ↦ ⟨le_rfl, ?_⟩, hac⟩
      rw [phiDivergence_eq_ofReal_sum_of_ac hconv hφ1 hcont0 (hac x a)]
      refine ENNReal.ofReal_le_ofReal (Finset.sum_eq_zero fun x' _ ↦ ?_).le
      by_cases hp0 : P x a x' = 0
      · simp [hp0]
      · have hp_pos : 0 < (P x a x').toReal := ENNReal.toReal_pos hp0 ((P x a).apply_ne_top x')
        have hdiv : (Q x a x').toReal / (P x a x').toReal - K ≤ 0 :=
          sub_nonpos.mpr ((div_le_iff₀ hp_pos).mpr (hQ x a x'))
        simp [hp0, φ, max_eq_right hdiv]
    · rintro ⟨hphi, hac⟩ x a x'
      by_cases hp0 : P x a x' = 0
      · simp [hp0, hac x a x' hp0]
      · have hp_pos : 0 < (P x a x').toReal := ENNReal.toReal_pos hp0 ((P x a).apply_ne_top x')
        have hle := (hphi x a).2
        rw [phiDivergence_eq_ofReal_sum_of_ac hconv hφ1 hcont0 (hac x a), ENNReal.ofReal_zero,
          nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
        have hnonneg : ∀ y : S, 0 ≤ if P x a y = 0 then 0
            else (P x a y).toReal * φ ((Q x a y).toReal / (P x a y).toReal) := fun y ↦ by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _)
        have hsum0 : (∑ y : S, if P x a y = 0 then 0
            else (P x a y).toReal * φ ((Q x a y).toReal / (P x a y).toReal)) = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun y _ ↦ hnonneg y)
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnonneg y).mp hsum0 x'
          (Finset.mem_univ x')
        rw [ite_eq_right hp0] at hterm0
        have hmax0 : max ((Q x a x').toReal / (P x a x').toReal - K) 0 = 0 :=
          (mul_eq_zero.mp hterm0).resolve_left hp_pos.ne'
        exact (div_le_iff₀ hp_pos).mp (sub_nonpos.mp ((le_max_left _ _).trans_eq hmax0))
  · replace hK : K < 1 := lt_of_not_ge hK
    constructor
    · intro hQ
      have hfalse : ∀ (x : S) (a : A), False := fun x a ↦ by
        have hq1 : (∑ x' : S, (Q x a x').toReal) = 1 := by
          simpa only [PMF.toProbDist_apply] using (Q x a).isProbDist_toProbDist.sum_eq_one
        have hp1 : (∑ x' : S, (P x a x').toReal) = 1 := by
          simpa only [PMF.toProbDist_apply] using (P x a).isProbDist_toProbDist.sum_eq_one
        have hsum : (1 : ℝ) ≤ K := by
          calc (1 : ℝ) = ∑ x' : S, (Q x a x').toReal := hq1.symm
            _ ≤ ∑ x' : S, K * (P x a x').toReal := Finset.sum_le_sum fun x' _ ↦ hQ x a x'
            _ = K * ∑ x' : S, (P x a x').toReal := by rw [← Finset.mul_sum]
            _ = K := by rw [hp1, mul_one]
        linarith
      exact ⟨fun x a ↦ False.elim (hfalse x a), fun x a _ _ ↦ False.elim (hfalse x a)⟩
    · rintro ⟨hphi, _⟩ x a x'
      exfalso
      have hφ1 : φ 1 = 1 - K := max_eq_left (sub_nonneg.mpr hK.le)
      have hsub_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (φ 1 - φ t) / (1 - t) ≤ 1 := fun t ht ↦ by
        have h1t : 0 < 1 - t := sub_pos.mpr ht.2
        rw [div_le_one h1t, hφ1]
        have : t - K ≤ φ t := le_max_left _ _
        linarith
      have hsub : InformationTheory.fDivSubgrad φ = 1 := by
        rw [InformationTheory.fDivSubgrad_def]
        refine le_antisymm ?_ ?_
        · refine csSup_le ⟨(φ 1 - φ (1 / 2)) / (1 - 1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩,
            rfl⟩ ?_
          rintro _ ⟨t, ht, rfl⟩
          exact hsub_le t ht
        · let t₀ : ℝ := (max 0 K + 1) / 2
          have ht₀_mem : t₀ ∈ Set.Ioo (0 : ℝ) 1 := by
            have hmax_lt : max 0 K < 1 := max_lt zero_lt_one hK
            have hmax_nn : 0 ≤ max 0 K := le_max_left 0 K
            exact ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
          have ht₀_ge : K ≤ t₀ := by
            have h1 : K ≤ max 0 K := le_max_right 0 K
            have h2 : max 0 K < 1 := max_lt zero_lt_one hK
            dsimp [t₀]; linarith
          have hval : (φ 1 - φ t₀) / (1 - t₀) = 1 := by
            have hφt₀ : φ t₀ = t₀ - K := max_eq_left (sub_nonneg.mpr ht₀_ge)
            rw [hφ1, hφt₀]
            have hne : (1 : ℝ) - t₀ ≠ 0 := (sub_pos.mpr ht₀_mem.2).ne'
            field_simp [hne]; ring
          refine le_csSup ⟨1, ?_⟩ ⟨t₀, ht₀_mem, hval⟩
          rintro _ ⟨t, ht, rfl⟩
          exact hsub_le t ht
      have hlb : ∀ t : ℝ, ENNReal.ofReal (1 - K) ≤ InformationTheory.fDivIntegrand φ t := fun t ↦ by
        rw [InformationTheory.fDivIntegrand_def, hsub, InformationTheory.fDivShifted_def]
        split_ifs with ht
        · refine ENNReal.ofReal_le_ofReal ?_
          have : t - K ≤ φ t := le_max_left _ _
          linarith
        · refine le_iSup_of_le ⟨1 / 2, by norm_num, by norm_num⟩ (ENNReal.ofReal_le_ofReal ?_)
          have : (1 / 2 : ℝ) - K ≤ φ (1 / 2) := le_max_left _ _
          linarith
      let _mS : MeasurableSpace S := ⊤
      have hge : ENNReal.ofReal (1 - K) ≤ phiDivergence φ (Q x a) (P x a) := by
        calc ENNReal.ofReal (1 - K)
            = ∫⁻ _, ENNReal.ofReal (1 - K) ∂(P x a).toMeasure := by
                simp [lintegral_const, measure_univ]
          _ ≤ ∫⁻ y, InformationTheory.fDivIntegrand φ
                (((Q x a).toMeasure.rnDeriv (P x a).toMeasure y).toReal) ∂(P x a).toMeasure :=
                lintegral_mono fun _ ↦ hlb _
          _ ≤ phiDivergence φ (Q x a) (P x a) := by
                rw [phiDivergence_def, InformationTheory.csiszarFDiv_def]
                exact le_self_add
      have h0 : ENNReal.ofReal (1 - K) ≤ 0 := by
        simpa [ENNReal.ofReal_zero] using hge.trans (hphi x a).2
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hK)).not_ge h0

end PhiDivergenceBridges

end Papers.arxiv_2405_01718
