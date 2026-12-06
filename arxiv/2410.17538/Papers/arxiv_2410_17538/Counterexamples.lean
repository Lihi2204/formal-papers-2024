module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Tianyi Chen, Na Li, Kai Wang, Bo
   Dai, "Primal-Dual Spectral Representation for Off-policy Evaluation", arXiv:2410.17538 (v1),
   https://arxiv.org/abs/2410.17538. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2410_17538.SpectralRepresentation
public import Papers.arxiv_2410_17538.TechnicalLemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexamples for Documented Source Discrepancies

Genuine-carrier counterexamples witnessing all seven mathematical errata documented in
`README.md#formalization-notes` for `arXiv:2410.17538v1` under standard Lean axioms:

* `simulation_lemma_prefactor_counterexample` (`sections/A5-technical.tex:155, 169`)
* `I_sub_saTransition_singular` and `regularized_minimax_counterexample`
  (`sections/A2-representation.tex:73-81`)
* `hoeffding_wrong_log_counterexample` and `bernstein_two_sided_wrong_log_counterexample`
  (`sections/A5-technical.tex:43, 51`; `sections/A4-analysis.tex:104`)
* `continuous_density_scaling_counterexample` (`sections/A3-RepLearn.tex:60-64, 82, 224`)
* `dataset_error_missing_saddle_counterexample` (`sections/A4-analysis.tex:67-95`)
* `statistical_error_missing_uniform_convergence_counterexample`
  (`sections/A4-analysis.tex:101-127`)
* `contrastive_ols_fast_rate_counterexample` (`sections/A3-RepLearn.tex:31, 71-73`)
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2410_17538

/-! ### Private Helpers -/

private lemma half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
private lemma half_lt_one : (1 / 2 : ℝ) < 1 := by norm_num

private lemma integral_count_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) : ∫ x, f x ∂Measure.count = ∑ x : α, f x := by
  rw [integral_fintype Integrable.of_finite]; simp [Measure.real]

private lemma integral_count_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (f : α × β → ℝ) :
    ∫ p, f p ∂(Measure.count.prod Measure.count) = ∑ x : α, ∑ y : β, f (x, y) := by
  rw [integral_prod _ Integrable.of_finite]; simp_rw [integral_count_eq_sum]

private lemma integral_count_prod_prod_eq_sum {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [MeasurableSpace δ] [MeasurableSingletonClass δ] (f : (α × β) × (γ × δ) → ℝ) :
    ∫ p, f p ∂((Measure.count.prod Measure.count).prod (Measure.count.prod Measure.count)) =
      ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f ((a, b), (c, d)) := by
  rw [integral_prod _ Integrable.of_finite]; simp_rw [integral_count_prod_eq_sum]

private lemma isProbDensity_count {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : α → ℝ} (hnn : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    IsProbDensity Measure.count p :=
  ⟨Measurable.of_discrete, hnn, by rw [integral_count_eq_sum, hsum]⟩

private lemma isTransitionDensity_count {S A : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {P : S × A → S → ℝ} (hnn : ∀ sa s', 0 ≤ P sa s') (hsum : ∀ sa, ∑ s', P sa s' = 1) :
    IsTransitionDensity Measure.count P :=
  ⟨Measurable.of_discrete, fun sa ↦ isProbDensity_count (hnn sa) (hsum sa)⟩

private lemma isPolicyDensity_count {S A : Type*} [Fintype A] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Countable S] [MeasurableSpace A] [MeasurableSingletonClass A]
    {π : S → A → ℝ} (hnn : ∀ s a, 0 ≤ π s a) (hsum : ∀ s, ∑ a, π s a = 1) :
    IsPolicyDensity Measure.count π :=
  ⟨Measurable.of_discrete, fun s ↦ isProbDensity_count (hnn s) (hsum s)⟩

private lemma sum_const_fin {n : ℕ} (c : ℝ) : ∑ _ : Fin n, c = (n : ℝ) * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_ne_const {n : ℕ} (s : Fin n) (c : ℝ) :
    ∑ x : Fin n, (if x ≠ s then c else 0) = ((n - 1 : ℕ) : ℝ) * c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), ite_eq_right (not_not.mpr rfl), zero_add,
    Finset.sum_congr rfl (fun _ hx ↦ ite_eq_left (Finset.ne_of_mem_erase hx)), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_ite_eq_const {n : ℕ} (s : Fin n) (a b : ℝ) :
    ∑ x : Fin n, (if x = s then a else b) = a + ((n - 1 : ℕ) : ℝ) * b := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), ite_eq_left rfl,
    Finset.sum_congr rfl (fun _ hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx)), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma count_prod_eq_count {α β : Type*} [Countable α] [Countable β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] :
    (Measure.count : Measure α).prod (Measure.count : Measure β) = Measure.count :=
  Measure.ext_of_singleton fun ⟨a, b⟩ ↦ by
    rw [Measure.count_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.count_singleton, Measure.count_singleton, mul_one]

private lemma csSup_image_eq {α : Type*} {s : Set α} {f : α → ℝ} {a : α} {v : ℝ}
    (ha : a ∈ s) (hle : ∀ x ∈ s, f x ≤ v) (hfa : f a = v) : sSup (f '' s) = v :=
  csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨a, ha, rfl⟩⟩
    (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx) fun _ hw ↦ ⟨_, ⟨a, ha, rfl⟩, hfa.symm ▸ hw⟩

private lemma csInf_image_eq {α : Type*} {s : Set α} {f : α → ℝ} {a : α} {v : ℝ}
    (ha : a ∈ s) (hge : ∀ x ∈ s, v ≤ f x) (hfa : f a = v) : sInf (f '' s) = v :=
  csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, ⟨a, ha, rfl⟩⟩
    (by rintro _ ⟨x, hx, rfl⟩; exact hge x hx) fun _ hw ↦ ⟨_, ⟨a, ha, rfl⟩, hfa.symm ▸ hw⟩

private lemma inner_single_apply {n : ℕ} (i : Fin n) (v : FeatureVec n) :
    ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ = v i := by
  rw [real_inner_comm]; simpa using EuclideanSpace.inner_single_right i (1 : ℝ) v

/-! ### Erratum 1: Simulation Lemma Prefactor Mismatch (`A5-technical.tex:155, 169`) -/

/-- **Erratum 1 counterexample**: on a 2-state (`Bool`), 1-action (`Unit`) MDP with $\gamma = 1/2$,
the normalized `policyValue` difference is $1/2$, disagreeing with the unnormalized prefactor
$\gamma / (1 - \gamma) = 1$ stated in `sections/A5-technical.tex` (lines 155 and 169). -/
theorem simulation_lemma_prefactor_counterexample :
    ∃ (P hP : Bool × Unit → Bool → ℝ) (r : Bool × Unit → ℝ) (μ₀ : Bool → ℝ)
      (π : Bool → Unit → ℝ),
      IsTransitionDensity Measure.count P ∧ IsTransitionDensity Measure.count hP ∧
      IsBoundedReward r ∧ IsProbDensity Measure.count μ₀ ∧ IsPolicyDensity Measure.count π ∧
      policyValue Measure.count Measure.count hP r μ₀ (1 / 2) π -
        policyValue Measure.count Measure.count P r μ₀ (1 / 2) π = 1 / 2 ∧
      unnormalizedPolicyValue Measure.count Measure.count hP r μ₀ (1 / 2) π -
        unnormalizedPolicyValue Measure.count Measure.count P r μ₀ (1 / 2) π = 1 ∧
      let simInt := ∫ sa, saOccupancy Measure.count Measure.count P μ₀ (1 / 2) π sa *
        ((∫ s', hP sa s' * vValue Measure.count Measure.count hP r (1 / 2) π s' ∂Measure.count) -
          (∫ s', P sa s' * vValue Measure.count Measure.count hP r (1 / 2) π s' ∂Measure.count))
        ∂(Measure.count.prod Measure.count)
      policyValue Measure.count Measure.count hP r μ₀ (1 / 2) π -
        policyValue Measure.count Measure.count P r μ₀ (1 / 2) π ≠
          ((1 / 2 : ℝ) / (1 - 1 / 2)) * simInt := by
  let P : Bool × Unit → Bool → ℝ := fun _ s' ↦ if s' then 1 else 0
  let hP : Bool × Unit → Bool → ℝ := fun _ s' ↦ if s' then 0 else 1
  let r : Bool × Unit → ℝ := fun sa ↦ if sa.1 then 0 else 1
  let μ₀ : Bool → ℝ := fun s ↦ if s then 1 else 0; let π : Bool → Unit → ℝ := fun _ _ ↦ 1
  have hP_tr := isTransitionDensity_count (P := P)
    (fun _ s' ↦ by cases s' <;> norm_num [P]) (fun _ ↦ by simp [P])
  have hhP_tr := isTransitionDensity_count (P := hP)
    (fun _ s' ↦ by cases s' <;> norm_num [hP]) (fun _ ↦ by simp [hP])
  have hr : IsBoundedReward r := ⟨Measurable.of_discrete, fun ⟨s, _⟩ ↦ by cases s <;> norm_num [r]⟩
  have hμ₀ := isProbDensity_count (p := μ₀) (fun s ↦ by cases s <;> norm_num [μ₀]) (by simp [μ₀])
  have hπ := isPolicyDensity_count (π := π) (fun _ _ ↦ by norm_num [π]) (fun _ ↦ by simp [π])
  have hQP_t : qValue Measure.count Measure.count P r (1 / 2) π (true, ()) = 0 := by
    have hb := qValue_bellman hP_tr hr half_nonneg half_lt_one hπ (true, ())
    rw [integral_count_prod_eq_sum] at hb; simp only [Fintype.sum_bool, Fintype.sum_unique,
      saTransitionDensity_apply, P, r, π, ↓reduceIte, Bool.false_eq_true, mul_one, zero_mul,
      one_mul, add_zero, zero_add] at hb; linarith
  have hQhP_f : qValue Measure.count Measure.count hP r (1 / 2) π (false, ()) = 2 := by
    have hb := qValue_bellman hhP_tr hr half_nonneg half_lt_one hπ (false, ())
    rw [integral_count_prod_eq_sum] at hb; simp only [Fintype.sum_bool, Fintype.sum_unique,
      saTransitionDensity_apply, hP, r, π, ↓reduceIte, Bool.false_eq_true, mul_one, zero_mul,
      one_mul, zero_add] at hb; linarith
  have hQhP_t : qValue Measure.count Measure.count hP r (1 / 2) π (true, ()) = 1 := by
    have hb := qValue_bellman hhP_tr hr half_nonneg half_lt_one hπ (true, ())
    rw [integral_count_prod_eq_sum] at hb; simp only [Fintype.sum_bool, Fintype.sum_unique,
      saTransitionDensity_apply, hP, r, π, ↓reduceIte, Bool.false_eq_true, mul_one, zero_mul,
      one_mul, zero_add, hQhP_f] at hb; linarith
  have hUP : unnormalizedPolicyValue Measure.count Measure.count P r μ₀ (1 / 2) π = 0 := by
    rw [unnormalizedPolicyValue_eq_sa_integral hP_tr hr hμ₀ half_nonneg half_lt_one hπ,
      integral_count_prod_eq_sum]; simp only [Fintype.sum_bool, Fintype.sum_unique, μ₀, π,
      ↓reduceIte, Bool.false_eq_true, mul_one, zero_mul, mul_zero, add_zero, hQP_t]
  have hUhP : unnormalizedPolicyValue Measure.count Measure.count hP r μ₀ (1 / 2) π = 1 := by
    rw [unnormalizedPolicyValue_eq_sa_integral hhP_tr hr hμ₀ half_nonneg half_lt_one hπ,
      integral_count_prod_eq_sum]; simp only [Fintype.sum_bool, Fintype.sum_unique, μ₀, π,
      ↓reduceIte, Bool.false_eq_true, mul_one, zero_mul, add_zero, hQhP_t]
  have hsim := simulation_lemma_unnormalized hP_tr hhP_tr hr hμ₀ half_nonneg half_lt_one hπ
  refine ⟨P, hP, r, μ₀, π, hP_tr, hhP_tr, hr, hμ₀, hπ,
    by simp only [policyValue_eq_one_sub_mul_unnormalized, hUP, hUhP]; norm_num, by linarith,
    by dsimp only; rw [← hsim, policyValue_eq_one_sub_mul_unnormalized,
         policyValue_eq_one_sub_mul_unnormalized, hUP, hUhP]; norm_num⟩

/-! ### Erratum 2: Regularized Minimax Lemma (`A2-representation.tex:73-81`) -/

/-- **Erratum 2a (singularity of $\mathcal{I} - \mathcal{P}^\pi$)**: for any transition density `P`
and policy `π` on a nonempty state-action space, the nonzero constant function $1$ lies in the
kernel of $\mathcal{I} - \mathcal{P}^\pi$, so $(\mathcal{I} - \mathcal{P}^\pi)^{-1}$
(`sections/A2-representation.tex`, line 76) does not exist. -/
theorem I_sub_saTransition_singular {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty (S × A)] {νS : Measure S} {νA : Measure A} [SigmaFinite νA]
    {P : S × A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hπ : IsPolicyDensity νA π) :
    let c : S × A → ℝ := fun _ ↦ 1
    c ≠ 0 ∧ ∀ sa, c sa - ∫ sa', saTransitionDensity P π sa sa' * c sa' ∂(νS.prod νA) = 0 := by
  refine ⟨fun h ↦ by obtain ⟨sa₀⟩ := ‹Nonempty (S × A)›; simpa using congrFun h sa₀, fun sa ↦ by
    simp only [mul_one, (saTransitionDensity_isProbDensity hP hπ sa).integral_eq_one, sub_self]⟩

/-- **Erratum 2b (failure of unamended regularized minimax duality)**: on `S = Unit`, `A = Bool`,
$d = 2$, $\gamma = 1/2$, $f(t) = (t - 1)^2 / 2$, $\lambda = 1$, all standing assumptions hold, yet
both unconstrained and nonnegative-cone minimax values equal $1/2 \ne 3/8 =
\rho_P(\pi) - \lambda D_f(d_P^\pi \| d_P^{\pi_b})$, and the saddle dual parameter
$\omega_{\mathrm{reg}}^\star$ yields $\langle \mu^\pi(\cdot, \mathrm{true}),
\omega_{\mathrm{reg}}^\star \rangle = 1 \ne 3/2 = \zeta(\cdot, \mathrm{true})$. -/
theorem regularized_minimax_counterexample :
    ∃ (P : Unit × Bool → Unit → ℝ) (r : Unit × Bool → ℝ) (μ₀ : Unit → ℝ)
      (π πb : Unit → Bool → ℝ) (φ μPi : Unit × Bool → FeatureVec 2) (μ : Unit → FeatureVec 2)
      (θr ω₀ : FeatureVec 2),
      let νS : Measure Unit := Measure.count
      let νA : Measure Bool := Measure.count
      let γ : ℝ := 1 / 2
      let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2 / 2
      let regLam : ℝ := 1
      let qPib := stateOccupancy νS νA P μ₀ γ πb
      let dPi := saOccupancy νS νA P μ₀ γ π
      let dPib := saOccupancy νS νA P μ₀ γ πb
      let Lreg := regularizedSpectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi regLam f
      let Ωpos : Set (FeatureVec 2) := {ωd | ∀ sa, 0 ≤ ⟪μPi sa, ωd⟫_ℝ}
      IsTransitionDensity νS P ∧ IsBoundedReward r ∧ IsProbDensity νS μ₀ ∧
      IsPolicyDensity νA π ∧ IsPolicyDensity νA πb ∧
      IsNaiveSpectralRep P qPib φ μ ∧ IsPrimalDualSpectralRep P π πb qPib φ μPi ∧
      HasLowRankReward r φ θr ∧ HasInitialRepresentation μ₀ qPib μ ∧
      HasConcentratability dPi dPib (3 / 2) ∧
      (∀ sa, stationaryCorrectionRatio dPi dPib sa = ⟪μPi sa, ω₀⟫_ℝ) ∧
      policyValue νS νA P r μ₀ γ π - regLam * ∫ sa, dPib sa *
        f (stationaryCorrectionRatio dPi dPib sa) ∂(νS.prod νA) = 3 / 8 ∧
      sInf ((fun θQ ↦ sSup (Lreg θQ '' Set.univ)) '' Set.univ) = 1 / 2 ∧
      sInf ((fun θQ ↦ sSup (Lreg θQ '' Ωpos)) '' Set.univ) = 1 / 2 ∧
      (∃ ωReg ∈ Ωpos, (∀ θQ, Lreg (WithLp.toLp 2 ![1, 0]) ωReg ≤ Lreg θQ ωReg) ∧
        (∀ ωd, Lreg (WithLp.toLp 2 ![1, 0]) ωd ≤ Lreg (WithLp.toLp 2 ![1, 0]) ωReg) ∧
        ⟪μPi ((), true), ωReg⟫_ℝ = 1 ∧
        stationaryCorrectionRatio dPi dPib ((), true) = 3 / 2) := by
  let P : Unit × Bool → Unit → ℝ := fun _ _ ↦ 1; let r : Unit × Bool → ℝ := fun _ ↦ 1 / 2
  let μ₀ : Unit → ℝ := fun _ ↦ 1; let π : Unit → Bool → ℝ := fun _ a ↦ if a then 3 / 4 else 1 / 4
  let πb : Unit → Bool → ℝ := fun _ _ ↦ 1 / 2; let e0 : FeatureVec 2 := WithLp.toLp 2 ![1, 0]
  let φ : Unit × Bool → FeatureVec 2 := fun _ ↦ e0; let μ : Unit → FeatureVec 2 := fun _ ↦ e0
  let μPi : Unit × Bool → FeatureVec 2 := fun sa ↦
    WithLp.toLp 2 (if sa.2 then ![3 / 2, 1] else ![1 / 2, 1])
  let θr : FeatureVec 2 := WithLp.toLp 2 ![1 / 2, 0]; let ω₀ : FeatureVec 2 := e0
  have hP := isTransitionDensity_count (P := P) (fun _ _ ↦ by norm_num [P]) (fun _ ↦ by simp [P])
  have hr : IsBoundedReward r := ⟨Measurable.of_discrete, fun _ ↦ by norm_num [r]⟩
  have hμ₀ := isProbDensity_count (p := μ₀) (fun _ ↦ by norm_num [μ₀]) (by simp [μ₀])
  have hπ := isPolicyDensity_count (π := π)
    (fun _ a ↦ by cases a <;> norm_num [π]) (fun _ ↦ by simp [π]; norm_num)
  have hπb := isPolicyDensity_count (π := πb) (fun _ _ ↦ by norm_num [πb]) (fun _ ↦ by simp [πb])
  have hd_of : ∀ (q : Unit → Bool → ℝ), IsPolicyDensity Measure.count q →
      ∀ a, saOccupancy Measure.count Measure.count P μ₀ (1 / 2) q ((), a) = q () a := by
    intro q hq a
    have hb := saOccupancy_bellman_of_integrable hP hμ₀ half_nonneg half_lt_one hq
      (s' := ()) Integrable.of_finite a
    have hsum := (isProbDensity_saOccupancy hP hμ₀ half_nonneg half_lt_one hq).integral_eq_one
    rw [integral_count_prod_eq_sum] at hb hsum; simp only [P, μ₀, saTransitionDensity_apply,
      one_mul, Fintype.sum_unique, Fintype.sum_bool] at hb hsum
    rw [← add_mul, hsum, one_mul] at hb; linarith
  have hdPi_eq := hd_of π hπ; have hdPib_eq := hd_of πb hπb
  have hqPib_eq : stateOccupancy Measure.count Measure.count P μ₀ (1 / 2) πb () = 1 := by
    have h := hdPib_eq true; rw [saOccupancy_apply] at h; simp only [πb] at h; linarith
  have hζ_t : stationaryCorrectionRatio (saOccupancy Measure.count Measure.count P μ₀ (1 / 2) π)
      (saOccupancy Measure.count Measure.count P μ₀ (1 / 2) πb) ((), true) = 3 / 2 := by
    rw [stationaryCorrectionRatio_apply, hdPi_eq true, hdPib_eq true]; norm_num [π, πb]
  have hζ_f : stationaryCorrectionRatio (saOccupancy Measure.count Measure.count P μ₀ (1 / 2) π)
      (saOccupancy Measure.count Measure.count P μ₀ (1 / 2) πb) ((), false) = 1 / 2 := by
    rw [stationaryCorrectionRatio_apply, hdPi_eq false, hdPib_eq false]; norm_num [π, πb]
  have he0 (v : FeatureVec 2) : ⟪e0, v⟫_ℝ = v 0 := by
    simp [e0, PiLp.inner_apply, Fin.sum_univ_two]
  have hμt (v : FeatureVec 2) : ⟪μPi ((), true), v⟫_ℝ = (3 / 2) * v 0 + v 1 := by
    simp [μPi, PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hμf (v : FeatureVec 2) : ⟪μPi ((), false), v⟫_ℝ = (1 / 2) * v 0 + v 1 := by
    simp [μPi, PiLp.inner_apply, Fin.sum_univ_two]; ring
  set Lreg := regularizedSpectralDICELagrangian Measure.count Measure.count P r μ₀ (1 / 2) π πb
    φ μPi 1 (fun t ↦ (t - 1) ^ 2 / 2)
  have hLreg_eval : ∀ θQ ωd : FeatureVec 2, Lreg θQ ωd =
      1 / 2 + (1 / 8) * (1 - θQ 0) ^ 2 -
        (1 / 4) * ((((3 / 2) * ωd 0 + ωd 1) - (1 + (1 - θQ 0) / 2)) ^ 2 +
          (((1 / 2) * ωd 0 + ωd 1) - (1 + (1 - θQ 0) / 2)) ^ 2) := fun θQ ωd ↦ by
    rw [show Lreg θQ ωd = _ from regularizedSpectralDICELagrangian_def ..,
      spectralDICELagrangian_def, integral_count_prod_eq_sum, integral_count_prod_prod_eq_sum,
      integral_count_prod_eq_sum]
    simp only [Fintype.sum_unique, Fintype.sum_bool, φ, he0, hμt, hμf, hdPib_eq,
      saTransitionDensity_apply, P, r, μ₀, π, πb, ↓reduceIte, Bool.false_eq_true]; ring
  have hLreg_le : ∀ θQ ωd : FeatureVec 2, Lreg θQ ωd ≤ 1 / 2 + (1 / 8) * (1 - θQ 0) ^ 2 :=
    fun θQ ωd ↦ by rw [hLreg_eval]; nlinarith [sq_nonneg ((3 / 2) * ωd 0 + ωd 1 -
      (1 + (1 - θQ 0) / 2)), sq_nonneg ((1 / 2) * ωd 0 + ωd 1 - (1 + (1 - θQ 0) / 2))]
  have hLreg_e0_le : ∀ ωd, Lreg e0 ωd ≤ 1 / 2 := fun ωd ↦
    (hLreg_le e0 ωd).trans_eq (by change 1 / 2 + (1 / 8) * (1 - 1) ^ 2 = 1 / 2; norm_num)
  have hsup_univ : ∀ θQ : FeatureVec 2,
      sSup (Lreg θQ '' Set.univ) = 1 / 2 + (1 / 8) * (1 - θQ 0) ^ 2 := fun θQ ↦
    csSup_image_eq (a := (WithLp.toLp 2 ![0, 1 + (1 - θQ 0) / 2] : FeatureVec 2)) (Set.mem_univ _)
      (fun ωd _ ↦ hLreg_le θQ ωd) (by rw [hLreg_eval]; change 1 / 2 + _ - (1 / 4) *
        ((_ * 0 + (1 + (1 - θQ 0) / 2) - _) ^ 2 + (_ * 0 + (1 + (1 - θQ 0) / 2) - _) ^ 2) = _; ring)
  let ωReg : FeatureVec 2 := WithLp.toLp 2 ![0, 1]
  have hLreg_ωReg : ∀ θQ : FeatureVec 2, Lreg θQ ωReg = 1 / 2 := fun θQ ↦ by
    rw [hLreg_eval]; change 1 / 2 + (1 / 8) * (1 - θQ 0) ^ 2 - (1 / 4) * (((3 / 2) * 0 + 1 -
      (1 + (1 - θQ 0) / 2)) ^ 2 + ((1 / 2) * 0 + 1 - (1 + (1 - θQ 0) / 2)) ^ 2) = 1 / 2; ring
  set Ωpos : Set (FeatureVec 2) := {ωd | ∀ sa, 0 ≤ ⟪μPi sa, ωd⟫_ℝ}
  have hωReg_mem : ωReg ∈ Ωpos := fun ⟨⟨⟩, a⟩ ↦ by
    cases a <;> [rw [hμf]; rw [hμt]] <;> norm_num [ωReg]
  refine ⟨P, r, μ₀, π, πb, φ, μPi, μ, θr, ω₀, hP, hr, hμ₀, hπ, hπb,
    ⟨Measurable.of_discrete, Measurable.of_discrete, fun _ ⟨⟩ ↦ by
      dsimp only [φ, μ]; rw [hqPib_eq, one_smul, he0]; norm_num [P, e0]⟩,
    ⟨Measurable.of_discrete, Measurable.of_discrete, fun _ ⟨⟨⟩, a'⟩ ↦ by
      dsimp only [φ]; rw [saTransitionDensity_apply, hqPib_eq, inner_smul_right, he0]
      cases a' <;> norm_num [P, π, πb, μPi]⟩,
    fun _ ↦ by dsimp only [φ]; rw [he0]; norm_num [r, θr],
    ⟨ω₀, fun ⟨⟩ ↦ by dsimp only [μ]; rw [hqPib_eq, one_mul, he0]; norm_num [μ₀, ω₀, e0]⟩,
    ⟨by norm_num, fun ⟨⟨⟩, a⟩ ↦ by rw [hdPi_eq a, hdPib_eq a]; cases a <;> norm_num [π, πb]⟩,
    fun ⟨⟨⟩, a⟩ ↦ by cases a <;> [rw [hζ_f, hμf]; rw [hζ_t, hμt]] <;> norm_num [ω₀, e0],
    by rw [policyValue_eq_occupancy_reward hP hr hμ₀ half_nonneg half_lt_one hπ,
        integral_count_prod_eq_sum, integral_count_prod_eq_sum]
       simp only [Fintype.sum_unique, Fintype.sum_bool, hdPi_eq, hdPib_eq, hζ_t, hζ_f, r, π, πb,
        ↓reduceIte, Bool.false_eq_true]; norm_num,
    csInf_image_eq (a := e0) (Set.mem_univ _)
      (fun θQ _ ↦ by rw [hsup_univ]; nlinarith [sq_nonneg (1 - θQ 0)])
      (by rw [hsup_univ]; change 1 / 2 + (1 / 8) * (1 - 1) ^ 2 = 1 / 2; norm_num),
    csInf_image_eq (a := e0) (Set.mem_univ _)
      (fun θQ _ ↦ (hLreg_ωReg θQ).symm.le.trans (le_csSup
        ⟨_, by rintro _ ⟨ωd, _, rfl⟩; exact hLreg_le θQ ωd⟩ ⟨ωReg, hωReg_mem, rfl⟩))
      (csSup_image_eq hωReg_mem (fun ωd _ ↦ hLreg_e0_le ωd) (hLreg_ωReg e0)),
    ⟨ωReg, hωReg_mem, fun θQ ↦ by change Lreg e0 ωReg ≤ Lreg θQ ωReg; rw [hLreg_ωReg, hLreg_ωReg],
      fun ωd ↦ by change Lreg e0 ωd ≤ Lreg e0 ωReg; rw [hLreg_ωReg]; exact hLreg_e0_le ωd,
      by rw [hμt]; norm_num [ωReg], hζ_t⟩⟩

/-! ### Erratum 3: Hoeffding & Two-Sided Bernstein Log Constants (`A5-technical.tex:43, 51`) -/

private lemma iIndepFun_fin_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Fin 1 → Ω → ℝ) : iIndepFun X P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S _ _; rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · rw [show S = {i} from Finset.ext fun j ↦
      ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim j i),
        fun hj ↦ Finset.mem_singleton.mp hj ▸ hi⟩]; simp

private noncomputable def rademacherMeasure : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
private def rademacherX : Fin 1 → Bool → ℝ := fun _ b ↦ if b then 1 else -1

private lemma isProbabilityMeasure_rademacher : IsProbabilityMeasure rademacherMeasure := ⟨by
  rw [rademacherMeasure, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card]
  simp [ENNReal.inv_mul_cancel]⟩

private lemma rademacherX_mean (i : Fin 1) : rademacherMeasure[rademacherX i] = 0 := by
  dsimp only [rademacherMeasure]; rw [integral_smul_measure, integral_count_eq_sum]
  simp [rademacherX]

/-- **Erratum 3a (Hoeffding $\log(1 / (2\delta))$ quantile)**: for $N = 1$ symmetric Rademacher
variable on `Bool` ($X_0 \in [-1, 1]$, $\mu = 0$) and $\delta = 2/5 \in (0, 1)$, we have
$1/(2\delta) = 5/4 > 1$ ($\log(1/(2\delta)) > 0$, no negative square-root totalization) and
$2\sqrt{\log(5/4)/2} < 1$, giving probability $0 < 3/5 = 1 - \delta$
(`sections/A5-technical.tex`, line 43; `sections/A4-analysis.tex`, line 104). -/
theorem hoeffding_wrong_log_counterexample :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (X : Fin 1 → Bool → ℝ),
      iIndepFun X P ∧ (∀ i, Measurable (X i)) ∧
      (∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ i, P[X i] = 0) ∧
      let δ : ℝ := 2 / 5
      0 < δ ∧ δ < 1 ∧ 0 < Real.log (1 / (2 * δ)) ∧
      P.real {ω | |((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, X i ω - 0| ≤
        (1 - (-1)) * Real.sqrt (Real.log (1 / (2 * δ)) / (2 * (1 : ℕ)))} < 1 - δ := by
  have : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacher
  have hlog_pos : 0 < Real.log (1 / (2 * (2 / 5 : ℝ))) := Real.log_pos (by norm_num)
  have hlog_le : Real.log (1 / (2 * (2 / 5 : ℝ))) ≤ 1 / 4 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (2 * (2 / 5)) by norm_num)]
  have hsqrt : Real.sqrt (Real.log (1 / (2 * (2 / 5 : ℝ))) / (2 * (1 : ℕ))) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith
  refine ⟨rademacherMeasure, inferInstance, rademacherX, iIndepFun_fin_one rademacherX,
    fun _ ↦ Measurable.of_discrete,
    fun _ ↦ Eventually.of_forall fun b ↦ by cases b <;> norm_num [rademacherX],
    rademacherX_mean, by norm_num, by norm_num, hlog_pos, ?_⟩
  rw [show {ω : Bool | |((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, rademacherX i ω - 0| ≤
      (1 - (-1)) * Real.sqrt (Real.log (1 / (2 * (2 / 5 : ℝ))) / (2 * (1 : ℕ)))} = ∅ from
    Set.ext fun b ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one, inv_one,
        one_mul, sub_zero]
      rw [show |rademacherX 0 b| = 1 by cases b <;> norm_num [rademacherX]]
      linarith, measureReal_empty]; norm_num

/-- **Erratum 3b (two-sided Bernstein $\log(1 / \delta)$ quantile)**: for $N = 1$ symmetric
Rademacher variable on `Bool` ($\mu = 0$, $\sigma = 1$, $B = 1$) and $\delta = 9/10 \in (0, 1)$,
the two-sided bound with $\log(1/\delta)$ has radius $< 1$, giving probability
$0 < 1/10 = 1 - \delta$ (`sections/A5-technical.tex`, line 51). -/
theorem bernstein_two_sided_wrong_log_counterexample :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (X : Fin 1 → Bool → ℝ),
      iIndepFun X P ∧ (∀ i, Measurable (X i)) ∧ (∀ i, P[X i] = 0) ∧
      (∀ i, ∫ ω, (X i ω - 0) ^ 2 ∂P ≤ (1 : ℝ) ^ 2) ∧
      (∀ i, ∀ᵐ ω ∂P, |X i ω - 0| ≤ (1 : ℝ)) ∧
      let δ : ℝ := 9 / 10
      0 < δ ∧ δ < 1 ∧
      P.real {ω | |((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, X i ω - 0| ≤
        1 * Real.sqrt (2 * Real.log (1 / δ) / (1 : ℕ)) +
          1 * Real.log (1 / δ) / (3 * (1 : ℕ))} < 1 - δ := by
  have : IsProbabilityMeasure rademacherMeasure := isProbabilityMeasure_rademacher
  have hlog : Real.log (1 / (9 / 10 : ℝ)) ≤ 1 / 9 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (9 / 10) by norm_num)]
  have hsqrt : Real.sqrt (2 * Real.log (1 / (9 / 10 : ℝ)) / (1 : ℕ)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  refine ⟨rademacherMeasure, inferInstance, rademacherX, iIndepFun_fin_one rademacherX,
    fun _ ↦ Measurable.of_discrete, rademacherX_mean,
    fun _ ↦ by dsimp only [rademacherMeasure]; rw [integral_smul_measure, integral_count_eq_sum]
               simp [rademacherX],
    fun _ ↦ Eventually.of_forall fun b ↦ by cases b <;> norm_num [rademacherX],
    by norm_num, by norm_num, ?_⟩
  rw [show {ω : Bool | |((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, rademacherX i ω - 0| ≤
      1 * Real.sqrt (2 * Real.log (1 / (9 / 10 : ℝ)) / (1 : ℕ)) +
        1 * Real.log (1 / (9 / 10 : ℝ)) / (3 * (1 : ℕ))} = ∅ from Set.ext fun b ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul, sub_zero]
    rw [show |rademacherX 0 b| = 1 by cases b <;> norm_num [rademacherX]]; linarith,
    measureReal_empty]; norm_num

/-! ### Erratum 4: Continuous Bounded-Interval Density Scaling (`A3-RepLearn.tex:60-64, 82, 224`) -/

/-- **Erratum 4 counterexample**: on $S = [0, 1/4]$ with Lebesgue reference measure and rank-2
spectral representation ($d = 2$), a valid discounted MDP satisfies all standing assumptions
(low-rank MDP, Assumptions 1–3, `HasOLSRegularity` with $C_P = 1/2$, $C_{\mathrm{cov}} = 5/3$,
and `HasNCERegularity` with $C_d = 1$), yet both $f^\star(sa_0, sa_0) \le \sqrt{C_{\mathrm{cov}}}$
(`sections/A3-RepLearn.tex`, line 63) and $P^\pi(sa_0 \mid sa_0) / d^{\pi_b}(sa_0) \le C_d$
(`sections/A3-RepLearn.tex`, line 224) fail. -/
theorem continuous_density_scaling_counterexample :
    let S := Set.Icc (0 : ℝ) (1 / 4)
    let νS : Measure S := Measure.comap Subtype.val volume
    let νA : Measure Unit := Measure.count
    ∃ (P : S × Unit → S → ℝ) (r : S × Unit → ℝ) (μ₀ : S → ℝ) (π : S → Unit → ℝ)
      (φ μPi : S × Unit → FeatureVec 2) (μ : S → FeatureVec 2) (θr : FeatureVec 2)
      (F : Finset ((S × Unit → FeatureVec 2) × (S × Unit → FeatureVec 2))) (sa₀ : S × Unit),
      let qPib := stateOccupancy νS νA P μ₀ (1 / 2) π
      let dPib := saOccupancy νS νA P μ₀ (1 / 2) π
      let Ppi := saTransitionDensity P π
      IsTransitionDensity νS P ∧ IsBoundedReward r ∧ IsProbDensity νS μ₀ ∧
      IsPolicyDensity νA π ∧
      IsNaiveSpectralRep P qPib φ μ ∧ IsPrimalDualSpectralRep P π π qPib φ μPi ∧
      HasLowRankReward r φ θr ∧ HasInitialRepresentation μ₀ qPib μ ∧
      HasConcentratability dPib dPib 1 ∧ IsRealizableFamily νS νA dPib F (φ, μPi) ∧
      HasOLSRegularity Ppi dPib (1 / 2) (5 / 3) ∧ HasNCERegularity dPib 1 ∧
      Real.sqrt (5 / 3) < Real.sqrt (dPib sa₀ / dPib sa₀) * Ppi sa₀ sa₀ ∧
      (1 : ℝ) < Ppi sa₀ sa₀ / dPib sa₀ := by
  intro S νS νA
  have hνS_eq : νS Set.univ = ENNReal.ofReal (1 / 4) := by
    rw [Measure.comap_apply _ Subtype.val_injective (fun _ hs ↦ measurableSet_Icc.subtype_image hs)
      _ MeasurableSet.univ]
    simp only [Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, Real.volume_Icc,
      sub_zero]
  have : IsFiniteMeasure νS := ⟨hνS_eq.trans_lt ENNReal.ofReal_lt_top⟩
  have : SigmaFinite νS := inferInstance
  let P : S × Unit → S → ℝ := fun _ s' ↦ if (s' : ℝ) ≤ 1 / 8 then 6 else 2
  let r : S × Unit → ℝ := fun _ ↦ 1
  let μ₀ : S → ℝ := fun _ ↦ 4; let π : S × Unit → ℝ := fun _ ↦ 1
  let πf : S → Unit → ℝ := fun _ _ ↦ 1
  have hr : IsBoundedReward r := ⟨measurable_const, fun _ ↦ by norm_num [r]⟩
  have hμ₀ : IsProbDensity νS μ₀ := ⟨measurable_const, fun _ ↦ by norm_num [μ₀], by
    simp only [μ₀, integral_const, smul_eq_mul, Measure.real, hνS_eq,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num⟩
  have hP_int : ∀ sa, ∫ s' : S, P sa s' ∂νS = 1 := fun _ ↦ by
    rw [integral_subtype_comap (μ := volume) measurableSet_Icc
      (fun x : ℝ ↦ if x ≤ 1 / 8 then (6 : ℝ) else 2)]
    have hu : Set.Icc (0 : ℝ) (1 / 4) = Set.Icc (0 : ℝ) (1 / 8) ∪ Set.Ioc (1 / 8) (1 / 4) :=
      Set.ext fun x ↦ ⟨fun ⟨h0, h4⟩ ↦ if h8 : x ≤ 1 / 8 then Or.inl ⟨h0, h8⟩ else
          Or.inr ⟨lt_of_not_ge h8, h4⟩,
        fun h ↦ h.elim (fun ⟨h0, h8⟩ ↦ ⟨h0, by linarith⟩) (fun ⟨h8, h4⟩ ↦ ⟨by linarith, h4⟩)⟩
    have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) (1 / 8))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (1 / 8 : ℝ) (1 / 4))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 / 8)) (Set.Ioc (1 / 8) (1 / 4)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
    have h1 : IntegrableOn (fun x : ℝ ↦ if x ≤ 1 / 8 then (6 : ℝ) else 2) (Set.Icc 0 (1 / 8))
        volume := IntegrableOn.congr_fun (integrable_const 6)
      (fun _ hx ↦ (ite_eq_left hx.2).symm) measurableSet_Icc
    have h2 : IntegrableOn (fun x : ℝ ↦ if x ≤ 1 / 8 then (6 : ℝ) else 2) (Set.Ioc (1 / 8) (1 / 4))
        volume := IntegrableOn.congr_fun (integrable_const 2)
      (fun _ hx ↦ (ite_eq_right (not_le.mpr hx.1)).symm) measurableSet_Ioc
    rw [hu, setIntegral_union hdisj measurableSet_Ioc h1 h2,
      setIntegral_congr_fun measurableSet_Icc (fun _ hx ↦ ite_eq_left hx.2),
      setIntegral_congr_fun measurableSet_Ioc (fun _ hx ↦ ite_eq_right (not_le.mpr hx.1)),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real, Measure.real,
      Real.volume_Icc, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hP_meas : Measurable (Function.uncurry P) :=
    Measurable.ite (measurableSet_le (measurable_subtype_coe.comp measurable_snd) measurable_const)
      measurable_const measurable_const
  have hP : IsTransitionDensity νS P :=
    ⟨hP_meas, fun sa ↦ ⟨hP_meas.comp ((measurable_const (a := sa)).prodMk measurable_id),
      fun _ ↦ by dsimp [P]; split_ifs <;> norm_num, hP_int sa⟩⟩
  have hπ : IsPolicyDensity νA πf :=
    ⟨measurable_const, fun _ ↦ isProbDensity_count (fun _ ↦ by norm_num [πf]) (by simp [πf])⟩
  have hd_eq : ∀ s : S, saOccupancy νS νA P μ₀ (1 / 2) πf (s, ()) =
      if (s : ℝ) ≤ 1 / 8 then 5 else 3 := fun s ↦ by
    have hsa := isProbDensity_saOccupancy hP hμ₀ half_nonneg half_lt_one hπ
    have hint : Integrable (fun sa ↦ saOccupancy νS νA P μ₀ (1 / 2) πf sa * P sa s) (νS.prod νA) :=
      hsa.integrable_mul_of_bdd (hP_meas.comp (measurable_id.prodMk measurable_const)) (B := 6)
        fun _ ↦ by dsimp [P]; split_ifs <;> norm_num
    rw [saOccupancy_bellman_of_integrable hP hμ₀ half_nonneg half_lt_one hπ hint ()]
    simp only [saTransitionDensity_apply, P, πf, mul_one, integral_mul_const, hsa.integral_eq_one,
      one_mul, μ₀]; split_ifs <;> norm_num
  have hq_eq : ∀ s : S, stateOccupancy νS νA P μ₀ (1 / 2) πf s =
      if (s : ℝ) ≤ 1 / 8 then 5 else 3 := fun s ↦ by
    have h := hd_eq s
    rw [saOccupancy_apply] at h; simpa [πf] using h
  let φ : S × Unit → FeatureVec 2 := fun _ ↦ WithLp.toLp 2 ![1, 0]
  let μ : S → FeatureVec 2 := fun s' ↦
    if (s' : ℝ) ≤ 1 / 8 then WithLp.toLp 2 ![6 / 5, 4 / 5] else WithLp.toLp 2 ![2 / 3, 4 / 3]
  let μPi : S × Unit → FeatureVec 2 := primalDualDualFeature πf πf μ
  let θr : FeatureVec 2 := WithLp.toLp 2 ![1, 0]
  let ω₀ : FeatureVec 2 := WithLp.toLp 2 ![0, 1]
  let F : Finset ((S × Unit → FeatureVec 2) × (S × Unit → FeatureVec 2)) := {(φ, μPi)}
  have hμ_meas : Measurable μ := Measurable.ite
    (measurableSet_le measurable_subtype_coe measurable_const) measurable_const measurable_const
  have hnaive : IsNaiveSpectralRep P (stateOccupancy νS νA P μ₀ (1 / 2) πf) φ μ :=
    ⟨measurable_const, hμ_meas, fun _ s' ↦ by
      rw [inner_smul_right, hq_eq s']
      dsimp only [φ, μ]
      by_cases hs : (s' : ℝ) ≤ 1 / 8
      · simp only [hs, ↓reduceIte, P, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
      · simp only [hs, ↓reduceIte, P, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num⟩
  have hPD : IsPrimalDualSpectralRep P πf πf (stateOccupancy νS νA P μ₀ (1 / 2) πf) φ μPi :=
    isPrimalDualSpectralRep_of_isNaiveSpectralRep hnaive measurable_const measurable_const
      (fun _ _ h ↦ by simp [πf] at h)
  have hlowR : HasLowRankReward r φ θr := fun _ ↦ by
    dsimp only [φ, θr, r]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hinit : HasInitialRepresentation μ₀ (stateOccupancy νS νA P μ₀ (1 / 2) πf) μ :=
    ⟨ω₀, fun s ↦ by
      rw [hq_eq s]; dsimp only [μ, ω₀, μ₀]
      by_cases hs : (s : ℝ) ≤ 1 / 8
      · simp only [hs, ↓reduceIte, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
      · simp only [hs, ↓reduceIte, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num⟩
  have hF : IsRealizableFamily νS νA (saOccupancy νS νA P μ₀ (1 / 2) πf) F (φ, μPi) :=
    ⟨Finset.mem_singleton_self _, fun rep hrep ↦ by
      rw [Finset.mem_singleton.mp hrep]
      refine ⟨hPD.1, hPD.2.1, fun sa ↦ ?_⟩
      have hcand : candidateSATransition (saOccupancy νS νA P μ₀ (1 / 2) πf) (φ, μPi) sa =
          saTransitionDensity P πf sa := funext fun sa' ↦ by
        rw [candidateSATransition_apply, hPD.2.2 sa sa', ← saOccupancy_apply, inner_smul_right]
      rw [hcand]; exact saTransitionDensity_isProbDensity hP hπ sa⟩
  let sa₀ : S × Unit := (⟨0, by norm_num, by norm_num⟩, ())
  have hd0 : saOccupancy νS νA P μ₀ (1 / 2) πf sa₀ = 5 := by
    simpa [sa₀] using hd_eq ⟨0, by norm_num, by norm_num⟩
  have hP0 : saTransitionDensity P πf sa₀ sa₀ = 6 := by simp [saTransitionDensity_apply, P, πf, sa₀]
  refine ⟨P, r, μ₀, πf, φ, μPi, μ, θr, F, sa₀, hP, hr, hμ₀, hπ, hnaive, hPD, hlowR, hinit,
    ⟨by norm_num, fun _ ↦ by linarith⟩, hF,
    ⟨by norm_num, by norm_num,
      fun _ _ ↦ by simp only [saTransitionDensity_apply, P, πf, mul_one]; split_ifs <;> norm_num,
      fun ⟨s, _⟩ ↦ by rw [hd_eq]; split_ifs <;> norm_num,
      fun ⟨s, _⟩ ⟨s', _⟩ ↦ by rw [hd_eq, hd_eq]; split_ifs <;> norm_num⟩,
    ⟨by norm_num, fun ⟨s, _⟩ ↦ by rw [hd_eq]; split_ifs <;> norm_num⟩,
    by rw [hd0, hP0, div_self (by norm_num), Real.sqrt_one, one_mul, Real.sqrt_lt' (by norm_num)]
       norm_num, by rw [hd0, hP0]; norm_num⟩

/-! ### Erratum 5: Missing Candidate Saddle in `thm:complexity_dataset_error` (`A4-analysis.tex`) -/

/-- **Erratum 5 counterexample**: on `S = Bool`, `A = Unit`, $d = 3$, $\gamma = 1/2$, all
standing assumptions hold (low-rank MDP, Assumptions 1–3 with $\mathcal{F} =
\{\mathrm{rep}^\star, \widehat{\mathrm{rep}}\}$ and $C_\infty^\pi = 1$), yet candidate
$(\hat{\phi}, \hat{\mu}^\pi) \in \mathcal{F}$ satisfies $\hat{P}^\pi = P^\pi$ identically
($\xi = 0$) while $\bar{\rho} = 1/2$ on the finite-supremum unconstrained domain and
$\bar{\rho} = 1/4$ on Remark 1's domain $\Theta(\hat{\phi}) \times \Omega_+(\hat{\mu}^\pi)$,
whereas $\rho_{\hat{P}}(\pi) = 3/4$. -/
theorem dataset_error_missing_saddle_counterexample :
    ∃ (P : Bool × Unit → Bool → ℝ) (r : Bool × Unit → ℝ) (μ₀ : Bool → ℝ)
      (π : Bool → Unit → ℝ) (φStar μPiStar : Bool × Unit → FeatureVec 3)
      (μStar : Bool → FeatureVec 3) (θr : FeatureVec 3)
      (F : Finset ((Bool × Unit → FeatureVec 3) × (Bool × Unit → FeatureVec 3)))
      (φHat μPiHat : Bool × Unit → FeatureVec 3),
      let νS : Measure Bool := Measure.count
      let νA : Measure Unit := Measure.count
      let γ : ℝ := 1 / 2
      let qPib := stateOccupancy νS νA P μ₀ γ π
      let dPib := saOccupancy νS νA P μ₀ γ π
      let Lbar := spectralDICELagrangian νS νA P r μ₀ γ π π φHat μPiHat
      let Θ : Set (FeatureVec 3) :=
        {θ | ∀ sa, 0 ≤ ⟪φHat sa, θ⟫_ℝ ∧ ⟪φHat sa, θ⟫_ℝ ≤ 1 / (1 - γ)}
      let Ωpos : Set (FeatureVec 3) :=
        {ω | ∀ sa, 0 ≤ ⟪μPiHat sa, ω⟫_ℝ ∧ ⟪μPiHat sa, ω⟫_ℝ ≤ 1}
      IsTransitionDensity νS P ∧ IsBoundedReward r ∧ IsProbDensity νS μ₀ ∧
      IsPolicyDensity νA π ∧ HasConcentratability dPib dPib 1 ∧
      IsNaiveSpectralRep P qPib φStar μStar ∧
      IsPrimalDualSpectralRep P π π qPib φStar μPiStar ∧
      HasLowRankReward r φStar θr ∧ HasInitialRepresentation μ₀ qPib μStar ∧
      IsRealizableFamily νS νA dPib F (φStar, μPiStar) ∧ (φHat, μPiHat) ∈ F ∧
      IsPrimalDualSpectralRep P π π qPib φHat μPiHat ∧
      (∀ sa sa', candidateSATransition dPib (φHat, μPiHat) sa sa' =
        saTransitionDensity P π sa sa') ∧
      policyValue νS νA P r μ₀ γ π = 3 / 4 ∧
      (∀ θ : FeatureVec 3, BddAbove (Lbar θ '' Set.univ) ↔ θ 0 = 1) ∧
      (∀ θ : FeatureVec 3, BddAbove (Lbar θ '' Set.univ) →
        |sSup (Lbar θ '' Set.univ) - policyValue νS νA P r μ₀ γ π| = 1 / 4) ∧
      sInf ((fun θ ↦ sSup (Lbar θ '' Ωpos)) '' Θ) = 1 / 4 ∧
      |sInf ((fun θ ↦ sSup (Lbar θ '' Ωpos)) '' Θ) - policyValue νS νA P r μ₀ γ π| = 1 / 2 := by
  let P : Bool × Unit → Bool → ℝ := fun _ _ ↦ 1 / 2
  let r : Bool × Unit → ℝ := fun sa ↦ if sa.1 then 1 else 0
  let μ₀ : Bool → ℝ := fun s ↦ if s then 1 else 0; let π : Bool → Unit → ℝ := fun _ _ ↦ 1
  let φStar : Bool × Unit → FeatureVec 3 :=
    fun sa ↦ WithLp.toLp 2 (if sa.1 then ![1, 0, 0] else ![0, 1, 0])
  let μStar : Bool → FeatureVec 3 :=
    fun s ↦ WithLp.toLp 2 (if s then ![2 / 3, 2 / 3, 4 / 3] else ![2, 2, 0])
  let μPiStar : Bool × Unit → FeatureVec 3 := primalDualDualFeature π π μStar
  let θr : FeatureVec 3 := WithLp.toLp 2 ![1, 0, 0]
  let ω₀ : FeatureVec 3 := WithLp.toLp 2 ![0, 0, 1]
  let e1 : FeatureVec 3 := WithLp.toLp 2 ![1, 0, 0]
  let φHat : Bool × Unit → FeatureVec 3 := fun _ ↦ e1
  let μPiHat : Bool × Unit → FeatureVec 3 :=
    fun sa ↦ WithLp.toLp 2 ![if sa.1 then 2 / 3 else 2, 0, 0]
  let F : Finset ((Bool × Unit → FeatureVec 3) × (Bool × Unit → FeatureVec 3)) :=
    {(φStar, μPiStar), (φHat, μPiHat)}
  have hP := isTransitionDensity_count (P := P) (fun _ _ ↦ by norm_num [P]) (fun _ ↦ by simp [P])
  have hr : IsBoundedReward r := ⟨Measurable.of_discrete, fun ⟨s, _⟩ ↦ by cases s <;> norm_num [r]⟩
  have hμ₀ := isProbDensity_count (p := μ₀) (fun s ↦ by cases s <;> norm_num [μ₀]) (by simp [μ₀])
  have hπ := isPolicyDensity_count (π := π) (fun _ _ ↦ by norm_num [π]) (fun _ ↦ by simp [π])
  have hd_eq : ∀ s : Bool, saOccupancy Measure.count Measure.count P μ₀ (1 / 2) π (s, ()) =
      if s then 3 / 4 else 1 / 4 := fun s ↦ by
    have hb := saOccupancy_bellman_of_integrable hP hμ₀ half_nonneg half_lt_one hπ
      (s' := s) Integrable.of_finite ()
    have hsum := (isProbDensity_saOccupancy hP hμ₀ half_nonneg half_lt_one hπ).integral_eq_one
    rw [integral_count_prod_eq_sum] at hb hsum; simp only [P, μ₀, π, saTransitionDensity_apply,
      mul_one, Fintype.sum_unique, Fintype.sum_bool] at hb hsum
    cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at hb ⊢ <;> linarith
  have hq_eq : ∀ s : Bool, stateOccupancy Measure.count Measure.count P μ₀ (1 / 2) π s =
      if s then 3 / 4 else 1 / 4 := fun s ↦ by
    have h := hd_eq s; rw [saOccupancy_apply] at h; simpa [π] using h
  have he1 (v : FeatureVec 3) : ⟪e1, v⟫_ℝ = v 0 := by
    simp [e1, PiLp.inner_apply, Fin.sum_univ_three]
  have hμt (v : FeatureVec 3) : ⟪μPiHat (true, ()), v⟫_ℝ = (2 / 3) * v 0 := by
    simp [μPiHat, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hμf (v : FeatureVec 3) : ⟪μPiHat (false, ()), v⟫_ℝ = 2 * v 0 := by
    simp [μPiHat, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hnaiveStar :
      IsNaiveSpectralRep P (stateOccupancy Measure.count Measure.count P μ₀ (1 / 2) π) φStar
        μStar := ⟨Measurable.of_discrete, Measurable.of_discrete, fun ⟨s, _⟩ s' ↦ by
    rw [inner_smul_right, hq_eq s']
    cases s <;> cases s' <;>
      simp [P, φStar, μStar, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩
  have hPDStar : IsPrimalDualSpectralRep P π π
      (stateOccupancy Measure.count Measure.count P μ₀ (1 / 2) π) φStar μPiStar :=
    isPrimalDualSpectralRep_of_isNaiveSpectralRep hnaiveStar Measurable.of_discrete
      Measurable.of_discrete (fun _ _ h ↦ by simp [π] at h)
  have hlowR : HasLowRankReward r φStar θr := fun ⟨s, _⟩ ↦ by
    cases s <;> simp only [r, φStar, θr, ↓reduceIte, Bool.false_eq_true, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> norm_num
  have hinit : HasInitialRepresentation μ₀
      (stateOccupancy Measure.count Measure.count P μ₀ (1 / 2) π) μStar := ⟨ω₀, fun s ↦ by
    rw [hq_eq s]; cases s <;> simp [μ₀, μStar, ω₀, PiLp.inner_apply, Fin.sum_univ_three]⟩
  have hPhat_eq : ∀ sa sa', candidateSATransition
      (saOccupancy Measure.count Measure.count P μ₀ (1 / 2) π) (φHat, μPiHat) sa sa' =
      saTransitionDensity P π sa sa' := fun _ ⟨s', ⟨⟩⟩ ↦ by
    dsimp only [φHat]; rw [candidateSATransition_apply, saTransitionDensity_apply, he1, hd_eq s']
    cases s' <;> norm_num [P, π, μPiHat]
  have hPDHat : IsPrimalDualSpectralRep P π π
      (stateOccupancy Measure.count Measure.count P μ₀ (1 / 2) π) φHat μPiHat :=
    ⟨Measurable.of_discrete, Measurable.of_discrete, fun sa sa' ↦ by
      rw [← hPhat_eq sa sa', candidateSATransition_apply, ← saOccupancy_apply, inner_smul_right]⟩
  have hreal : IsRealizableFamily Measure.count Measure.count
      (saOccupancy Measure.count Measure.count P μ₀ (1 / 2) π) F (φStar, μPiStar) :=
    ⟨Finset.mem_insert_self _ _, fun rep hrep ↦ by
      rcases Finset.mem_insert.mp hrep with rfl | h2
      · refine ⟨hPDStar.1, hPDStar.2.1, fun sa ↦ ?_⟩
        have hcand : candidateSATransition (saOccupancy Measure.count Measure.count P μ₀ (1 / 2) π)
            (φStar, μPiStar) sa = saTransitionDensity P π sa := funext fun sa' ↦ by
          rw [candidateSATransition_apply, hPDStar.2.2 sa sa', ← saOccupancy_apply,
            inner_smul_right]
        rw [hcand]; exact saTransitionDensity_isProbDensity hP hπ sa
      · rw [Finset.mem_singleton.mp h2]
        refine ⟨hPDHat.1, hPDHat.2.1, fun sa ↦ ?_⟩
        rw [show candidateSATransition (saOccupancy Measure.count Measure.count P μ₀ (1 / 2) π)
            (φHat, μPiHat) sa = saTransitionDensity P π sa from funext (hPhat_eq sa)]
        exact saTransitionDensity_isProbDensity hP hπ sa⟩
  have hrho : policyValue Measure.count Measure.count P r μ₀ (1 / 2) π = 3 / 4 := by
    rw [policyValue_eq_occupancy_reward hP hr hμ₀ half_nonneg half_lt_one hπ,
      integral_count_prod_eq_sum]
    simp only [Fintype.sum_bool, Fintype.sum_unique, hd_eq, r, ↓reduceIte, Bool.false_eq_true,
      mul_one, mul_zero, add_zero]
  set Lbar := spectralDICELagrangian Measure.count Measure.count P r μ₀ (1 / 2) π π φHat μPiHat
  have hLbar : ∀ θ ω : FeatureVec 3, Lbar θ ω = (1 / 2) * θ 0 + (1 / 2) * ω 0 * (1 - θ 0) :=
    fun θ ω ↦ by
      rw [show Lbar θ ω = _ from spectralDICELagrangian_def .., integral_count_prod_eq_sum,
        integral_count_prod_prod_eq_sum]
      simp only [Fintype.sum_unique, Fintype.sum_bool, φHat, he1, hμt, hμf, hd_eq,
        saTransitionDensity_apply, P, r, μ₀, π, ↓reduceIte, Bool.false_eq_true]; ring
  have hbdd_iff : ∀ θ : FeatureVec 3, BddAbove (Lbar θ '' Set.univ) ↔ θ 0 = 1 := fun θ ↦
    ⟨fun ⟨M, hM⟩ ↦ by_contra fun hne ↦ by
      have hne' : (1 / 2 : ℝ) * (1 - θ 0) ≠ 0 := fun h0 ↦ hne (by linarith)
      let ω : FeatureVec 3 :=
        WithLp.toLp 2 ![(M + 1 - (1 / 2) * θ 0) / ((1 / 2) * (1 - θ 0)), 0, 0]
      have hle := hM ⟨ω, Set.mem_univ _, rfl⟩; rw [hLbar] at hle
      change (1 / 2) * θ 0 + (1 / 2) * ((M + 1 - (1 / 2) * θ 0) / ((1 / 2) * (1 - θ 0))) *
        (1 - θ 0) ≤ M at hle
      have : (1 / 2) * ((M + 1 - (1 / 2) * θ 0) / ((1 / 2) * (1 - θ 0))) * (1 - θ 0) =
          M + 1 - (1 / 2) * θ 0 := by field_simp [hne']
      linarith, fun h1 ↦ ⟨1 / 2, by rintro _ ⟨ω, _, rfl⟩; rw [hLbar, h1]; norm_num⟩⟩
  set Θ : Set (FeatureVec 3) :=
    {θ | ∀ sa, 0 ≤ ⟪φHat sa, θ⟫_ℝ ∧ ⟪φHat sa, θ⟫_ℝ ≤ 1 / (1 - (1 / 2 : ℝ))}
  set Ωpos : Set (FeatureVec 3) := {ω | ∀ sa, 0 ≤ ⟪μPiHat sa, ω⟫_ℝ ∧ ⟪μPiHat sa, ω⟫_ℝ ≤ 1}
  have hΩ_iff : ∀ ω : FeatureVec 3, ω ∈ Ωpos ↔ 0 ≤ ω 0 ∧ ω 0 ≤ 1 / 2 := fun ω ↦
    ⟨fun h ↦ by have hf := h (false, ()); rw [hμf] at hf; exact ⟨by linarith, by linarith⟩,
    fun ⟨h0, h1⟩ ⟨s, ⟨⟩⟩ ↦ by cases s <;> [rw [hμf]; rw [hμt]] <;> constructor <;> linarith⟩
  have hΘ_iff : ∀ θ : FeatureVec 3, θ ∈ Θ ↔ 0 ≤ θ 0 ∧ θ 0 ≤ 2 := fun θ ↦
    ⟨fun h ↦ by have ht := h (true, ()); dsimp only [φHat] at ht; rw [he1] at ht
                exact ⟨ht.1, by linarith⟩,
    fun ⟨h0, h2⟩ _ ↦ by dsimp only [φHat]; rw [he1]; exact ⟨h0, by linarith⟩⟩
  have hsup_pos : ∀ θ ∈ Θ, sSup (Lbar θ '' Ωpos) = (1 / 2) * θ 0 + (1 / 4) * max (1 - θ 0) 0 := by
    intro θ _; rcases le_total (1 - θ 0) 0 with h | h
    · exact csSup_image_eq ((hΩ_iff 0).mpr (by simp))
        (fun ω hω ↦ by obtain ⟨_, _⟩ := (hΩ_iff ω).mp hω; rw [hLbar, max_eq_right h]; nlinarith)
        (by rw [hLbar, max_eq_right h]; simp)
    · exact csSup_image_eq (a := (WithLp.toLp 2 ![1 / 2, 0, 0] : FeatureVec 3))
        ((hΩ_iff _).mpr ⟨by norm_num, by norm_num⟩)
        (fun ω hω ↦ by obtain ⟨_, _⟩ := (hΩ_iff ω).mp hω; rw [hLbar, max_eq_left h]; nlinarith)
        (by rw [hLbar, max_eq_left h]
            change (1 / 2) * θ 0 + (1 / 2) * (1 / 2) * (1 - θ 0) = _; ring)
  have hinf_pos : sInf ((fun θ ↦ sSup (Lbar θ '' Ωpos)) '' Θ) = 1 / 4 :=
    csInf_image_eq (a := (0 : FeatureVec 3)) ((hΘ_iff 0).mpr (by simp))
      (fun θ hθ ↦ by rw [hsup_pos θ hθ]; obtain ⟨_, _⟩ := (hΘ_iff θ).mp hθ
                     rcases le_total (1 - θ 0) 0 with h | h <;>
                       [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith)
      (by rw [hsup_pos 0 ((hΘ_iff 0).mpr (by simp))]; norm_num)
  refine ⟨P, r, μ₀, π, φStar, μPiStar, μStar, θr, F, φHat, μPiHat, hP, hr, hμ₀, hπ,
    ⟨by norm_num, fun _ ↦ by linarith⟩, hnaiveStar, hPDStar, hlowR, hinit, hreal,
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hPDHat, hPhat_eq, hrho, hbdd_iff,
    fun θ hθ ↦ ?_, hinf_pos, by rw [hinf_pos, hrho]; norm_num⟩
  have h1 := (hbdd_iff θ).mp hθ
  have hsup : sSup (Lbar θ '' Set.univ) = 1 / 2 := csSup_image_eq (a := (0 : FeatureVec 3))
    (Set.mem_univ _) (fun ω _ ↦ by rw [hLbar, h1]; norm_num) (by rw [hLbar, h1]; norm_num)
  change |sSup (Lbar θ '' Set.univ) - policyValue Measure.count Measure.count P r μ₀ (1 / 2) π| = _
  rw [hsup, hrho]; norm_num

/-! ### Erratum 6: Missing Uniform Convergence in `thm:complexity_statistical_error` -/

/-- **Erratum 6 counterexample**: on a 200-state (`Fin 200`), 1-action (`Unit`), $d = 200$ uniform
MDP with $\gamma = 1/2$, $r \equiv 1$, all standing assumptions hold (low-rank MDP, Assumptions 1–3
with $|\mathcal{F}| = 1$ and $C_\infty^\pi = 1$, $\bar{\rho} = \rho_P(\pi) = 1$), $N = 3$ i.i.d.
transitions from $d^{\pi_b} \otimes P^\pi$, and $\delta = 1/2$, yet with probability at least
$191/200 > 1/2 = \delta$ the empirical minimax estimator satisfies $|\hat{\rho} - \bar{\rho}| \ge
397/400$, refuting even the repaired single-point Hoeffding bound
$(C_\infty^\pi / (1 - \gamma))\sqrt{\log(2/\delta)/(2N)}$ (`sections/A4-analysis.tex`,
lines 101–127). -/
theorem statistical_error_missing_uniform_convergence_counterexample :
    let S := Fin 200; let A := Unit; let νS : Measure S := Measure.count
    let νA : Measure A := Measure.count; let γ : ℝ := 1 / 2
    let P : S × A → S → ℝ := fun _ _ ↦ 1 / 200; let r : S × A → ℝ := fun _ ↦ 1
    let μ₀ : S → ℝ := fun _ ↦ 1 / 200; let π : S → A → ℝ := fun _ _ ↦ 1
    let φHat : S × A → FeatureVec 200 := fun sa ↦ EuclideanSpace.single sa.1 1
    let μPiHat : S × A → FeatureVec 200 := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 200 ↦ (1 : ℝ))
    let qPib := stateOccupancy νS νA P μ₀ γ π
    let dPib := saOccupancy νS νA P μ₀ γ π
    let Θ : Set (FeatureVec 200) := {θ | ∀ sa, 0 ≤ ⟪φHat sa, θ⟫_ℝ ∧ ⟪φHat sa, θ⟫_ℝ ≤ 1 / (1 - γ)}
    let Ωpos : Set (FeatureVec 200) := {ω | ∀ sa, 0 ≤ ⟪μPiHat sa, ω⟫_ℝ ∧ ⟪μPiHat sa, ω⟫_ℝ ≤ 1}
    let Lbar := spectralDICELagrangian νS νA P r μ₀ γ π π φHat μPiHat
    let μStep : Measure ((S × A) × (S × A)) := densityMeasure ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ dPib p.1 * saTransitionDensity P π p.1 p.2)
    let μSeq : Measure (Fin 3 → (S × A) × (S × A)) := Measure.pi (fun _ : Fin 3 ↦ μStep)
    let Lhat (D : Fin 3 → (S × A) × (S × A)) (θ ω : FeatureVec 200) : ℝ :=
      (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φHat sa, θ⟫_ℝ ∂(νS.prod νA) +
        (3 : ℝ)⁻¹ * ∑ i : Fin 3, ⟪μPiHat (D i).1, ω⟫_ℝ *
          (r (D i).1 + γ * ⟪φHat (D i).2, θ⟫_ℝ - ⟪φHat (D i).1, θ⟫_ℝ)
    let barRho := sInf ((fun θ ↦ sSup (Lbar θ '' Ωpos)) '' Θ)
    let hatRho (D : Fin 3 → (S × A) × (S × A)) := sInf ((fun θ ↦ sSup (Lhat D θ '' Ωpos)) '' Θ)
    ∃ (μ : S → FeatureVec 200) (θr : FeatureVec 200),
      IsTransitionDensity νS P ∧ IsBoundedReward r ∧ IsProbDensity νS μ₀ ∧
      IsPolicyDensity νA π ∧ HasConcentratability dPib dPib 1 ∧
      IsNaiveSpectralRep P qPib φHat μ ∧
      IsPrimalDualSpectralRep P π π qPib φHat μPiHat ∧
      HasLowRankReward r φHat θr ∧ HasInitialRepresentation μ₀ qPib μ ∧
      IsRealizableFamily νS νA dPib {(φHat, μPiHat)} (φHat, μPiHat) ∧
      IsProbabilityMeasure μStep ∧ IsProbabilityMeasure μSeq ∧
      barRho = 1 ∧ policyValue νS νA P r μ₀ γ π = 1 ∧
      let δ : ℝ := 1 / 2
      μSeq.real {D | |hatRho D - barRho| ≤
        (1 / (1 - γ)) * Real.sqrt (Real.log (2 / δ) / (2 * (3 : ℕ)))} < 1 - δ := by
  intro S A νS νA γ P r μ₀ π φHat μPiHat qPib dPib Θ Ωpos Lbar μStep μSeq Lhat barRho hatRho
  have hP := isTransitionDensity_count (P := P) (fun _ _ ↦ by norm_num [P]) (fun _ ↦ by simp [P, S])
  have hr : IsBoundedReward r := ⟨Measurable.of_discrete, fun _ ↦ by norm_num [r]⟩
  have hμ₀ := isProbDensity_count (p := μ₀) (fun _ ↦ by norm_num [μ₀]) (by simp [μ₀, S])
  have hπ := isPolicyDensity_count (π := π) (fun _ _ ↦ by norm_num [π]) (fun _ ↦ by simp [π])
  have hd_eq : ∀ sa, dPib sa = 1 / 200 := fun ⟨s, ⟨⟩⟩ ↦ by
    rw [show dPib (s, ()) = _ from saOccupancy_bellman_of_integrable hP hμ₀ half_nonneg half_lt_one
      hπ (s' := s) Integrable.of_finite ()]
    simp only [saTransitionDensity_apply, P, π, mul_one, integral_mul_const,
      (isProbDensity_saOccupancy hP hμ₀ half_nonneg half_lt_one hπ).integral_eq_one, one_mul, μ₀]
    norm_num
  have hq_eq : ∀ s, qPib s = 1 / 200 := fun s ↦ by
    have h := hd_eq (s, ()); dsimp only [dPib, qPib] at h ⊢
    rw [saOccupancy_apply] at h; simpa [π] using h
  have hinner_φ : ∀ sa (θ : FeatureVec 200), ⟪φHat sa, θ⟫_ℝ = θ sa.1 :=
    fun sa θ ↦ inner_single_apply sa.1 θ
  have hinner_μ : ∀ ω : FeatureVec 200, ⟪WithLp.toLp 2 (fun _ : Fin 200 ↦ (1 : ℝ)), ω⟫_ℝ =
      ∑ j : Fin 200, ω j := fun ω ↦ by simp [PiLp.inner_apply]
  have hcand : ∀ sa sa', candidateSATransition dPib (φHat, μPiHat) sa sa' =
      saTransitionDensity P π sa sa' := fun sa sa' ↦ by
    rw [candidateSATransition_apply, saTransitionDensity_apply, hd_eq sa', hinner_φ]
  have hrho : policyValue νS νA P r μ₀ γ π = 1 := by
    rw [policyValue_eq_occupancy_reward hP hr hμ₀ half_nonneg half_lt_one hπ]
    simpa [r] using (isProbDensity_saOccupancy hP hμ₀ half_nonneg half_lt_one hπ).integral_eq_one
  have hbarRho : barRho = 1 := by
    have hsup_eq : ∀ θ ∈ Θ, sSup (Lbar θ '' Ωpos) = 1 := fun θ hθ ↦ by
      have hhi : ∑ s : Fin 200, θ s ≤ 400 :=
        (Finset.sum_le_sum fun s _ ↦ show θ s ≤ 2 by
          have h := (hθ (s, ())).2; rw [hinner_φ] at h; norm_num [γ] at h; exact h).trans_eq
          (by rw [sum_const_fin]; norm_num)
      have hL : ∀ ω : FeatureVec 200, Lbar θ ω =
          (1 / 2) * ((200 : ℝ)⁻¹ * ∑ s : Fin 200, θ s) +
            (∑ j : Fin 200, ω j) * (1 - (1 / 2) * ((200 : ℝ)⁻¹ * ∑ s : Fin 200, θ s)) := fun ω ↦ by
        rw [show Lbar θ ω = _ from spectralDICELagrangian_def .., integral_count_prod_eq_sum,
          integral_count_prod_prod_eq_sum]
        simp_rw [show ∀ sa, saOccupancy νS νA P μ₀ γ π sa = 1 / 200 from hd_eq]
        simp only [Fintype.sum_unique, μPiHat, hinner_φ, hinner_μ, saTransitionDensity_apply,
          P, r, μ₀, π, mul_one, γ]
        have hinner : ∀ x : Fin 200, ∑ y : Fin 200, (1 / 200 : ℝ) * (1 / 200) *
            ((∑ j : Fin 200, ω j) * (1 + 1 / 2 * θ y - θ x)) =
            (1 / 200 : ℝ) * (∑ j : Fin 200, ω j) *
              (1 + (1 / 2) * ((200 : ℝ)⁻¹ * ∑ y, θ y) - θ x) := fun x ↦ by
          simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, sum_const_fin]; norm_num; ring
        change (1 - 1 / 2) * ∑ x : Fin 200, (1 / 200 : ℝ) * θ x +
          ∑ x : Fin 200, ∑ y : Fin 200, (1 / 200 : ℝ) * (1 / 200) *
            ((∑ j : Fin 200, ω j) * (1 + 1 / 2 * θ y - θ x)) = _
        simp_rw [hinner, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_const_fin]; norm_num; ring
      let ω1 : FeatureVec 200 := WithLp.toLp 2 (fun j : Fin 200 ↦ if j = 0 then (1 : ℝ) else 0)
      have hω1_sum : ∑ j : Fin 200, ω1 j = 1 := by simp [ω1]
      exact csSup_image_eq (a := ω1)
        (fun _ ↦ by dsimp only [μPiHat]; rw [hinner_μ, hω1_sum]; norm_num)
        (fun ω hω ↦ by
          rw [hL]; have h := (hω (0, ())).2; dsimp only [μPiHat] at h; rw [hinner_μ] at h
          nlinarith) (by rw [hL, hω1_sum]; ring)
    exact csInf_image_eq (a := (0 : FeatureVec 200)) (fun sa ↦ by rw [hinner_φ]; norm_num [γ])
      (fun θ hθ ↦ (hsup_eq θ hθ).symm.le) (hsup_eq 0 fun sa ↦ by rw [hinner_φ]; norm_num [γ])
  have hprob_step : IsProbabilityMeasure μStep :=
    (show IsProbDensity ((νS.prod νA).prod (νS.prod νA))
        (fun p ↦ dPib p.1 * saTransitionDensity P π p.1 p.2) from
      ⟨Measurable.of_discrete,
        fun _ ↦ by dsimp only; rw [hd_eq, saTransitionDensity_apply]; norm_num [P, π], by
          rw [integral_count_prod_prod_eq_sum]; simp [hd_eq, saTransitionDensity_apply, P, π, S]⟩)
      |>.isProbabilityMeasure
  have hprob_seq : IsProbabilityMeasure μSeq := inferInstance
  have hcard_slice : ∀ (f : Fin 200 → (S × A) × (S × A)) (T : Set ((S × A) × (S × A))),
      Function.Injective f → (Set.toFinite T).toFinset = Finset.univ.image f →
      μStep T = ENNReal.ofReal (1 / 200) := fun f T hinj hfin ↦ by
    rw [show μStep = _ from densityMeasure_def .., withDensity_apply _ MeasurableSet.of_discrete]
    simp_rw [show ∀ p : (S × A) × (S × A),
      ENNReal.ofReal (dPib p.1 * saTransitionDensity P π p.1 p.2) = ENNReal.ofReal (1 / 40000) from
        fun _ ↦ by rw [hd_eq, saTransitionDensity_apply]; norm_num [P, π], setLIntegral_const]
    rw [show (νS.prod νA).prod (νS.prod νA) = Measure.count from by
        rw [show νS.prod νA = (Measure.count : Measure (S × A)) from count_prod_eq_count,
          count_prod_eq_count],
      Measure.count_apply_finite T (Set.toFinite T), hfin, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin, mul_comm, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]; norm_num
  have hbad_pair : ∀ i j : Fin 3, μSeq {D | (D i).2.1 = (D j).1.1} = ENNReal.ofReal (1 / 200) := by
    intro i j; by_cases hij : i = j
    · subst hij
      rw [show {D : Fin 3 → (S × A) × (S × A) | (D i).2.1 = (D i).1.1} =
          (fun D ↦ D i) ⁻¹' {p | p.2.1 = p.1.1} from rfl,
        (measurePreserving_eval (fun _ : Fin 3 ↦ μStep) i).measure_preimage
          MeasurableSet.of_discrete.nullMeasurableSet]
      exact hcard_slice (fun s : Fin 200 ↦ ((s, ()), (s, ()))) _ (fun _ _ h ↦ by simpa using h)
        (by ext ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩⟩; simp [eq_comm])
    · let box (s : Fin 200) : Set (Fin 3 → (S × A) × (S × A)) := Set.univ.pi fun k : Fin 3 ↦
        if k = i then {p | p.2.1 = s} else if k = j then {p | p.1.1 = s} else Set.univ
      have hunion : {D : Fin 3 → (S × A) × (S × A) | (D i).2.1 = (D j).1.1} = ⋃ s, box s :=
        Set.ext fun D ↦ by
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, box, Set.mem_univ_pi]
          refine ⟨fun h ↦ ⟨(D i).2.1, fun k ↦ by
              split_ifs with hki hkj
              · subst hki; rfl
              · subst hkj; exact h.symm
              · trivial⟩, fun ⟨s, hs⟩ ↦ by
              have hi := hs i; have hj := hs j
              simp only [↓reduceIte, Ne.symm hij, Set.mem_ofPred_eq] at hi hj
              exact hi.trans hj.symm⟩
      have hdisj : Pairwise (Function.onFun Disjoint box) := fun s1 s2 hne ↦
        Set.disjoint_left.mpr fun D h1 h2 ↦ by
          have a1 := h1 i (Set.mem_univ i); have a2 := h2 i (Set.mem_univ i)
          simp only [↓reduceIte, Set.mem_ofPred_eq] at a1 a2; exact hne (a1.symm.trans a2)
      have hpiece : ∀ s : Fin 200, μSeq (box s) = ENNReal.ofReal (1 / 40000) := fun s ↦ by
        have hm2 := hcard_slice (fun s1 : Fin 200 ↦ ((s1, ()), (s, ()))) {p | p.2.1 = s}
          (fun _ _ h ↦ by simpa using h) (by ext ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩⟩; simp [eq_comm])
        have hm1 := hcard_slice (fun s2 : Fin 200 ↦ ((s, ()), (s2, ()))) {p | p.1.1 = s}
          (fun _ _ h ↦ by simpa using h) (by ext ⟨⟨_, ⟨⟩⟩, ⟨_, ⟨⟩⟩⟩; simp [eq_comm])
        rw [show μSeq (box s) = _ from Measure.pi_pi ..,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        simp only [↓reduceIte, Ne.symm hij, hm1, hm2]
        rw [Finset.prod_eq_one fun k hk ↦ by
            simp only [Finset.mem_erase] at hk; simp [hk.1, hk.2.1],
          mul_one, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      rw [hunion, measure_iUnion hdisj (fun _ ↦ MeasurableSet.of_discrete), tsum_fintype]
      simp_rw [hpiece]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]; norm_num
  have hgood_err : ∀ D : Fin 3 → (S × A) × (S × A), (∀ i j : Fin 3, (D i).2.1 ≠ (D j).1.1) →
      397 / 400 ≤ |hatRho D - barRho| := fun D hD ↦ by
    let θD : FeatureVec 200 :=
      WithLp.toLp 2 (fun s : Fin 200 ↦ if ∃ j : Fin 3, s = (D j).1.1 then (1 : ℝ) else 0)
    have hθD_mem : θD ∈ Θ := fun sa ↦ by rw [hinner_φ]; dsimp [θD]; split_ifs <;> norm_num [γ]
    have h0Ω : (0 : FeatureVec 200) ∈ Ωpos := fun _ ↦ by dsimp only [μPiHat]; rw [hinner_μ]; simp
    have hsup_nn : ∀ θ ∈ Θ, 0 ≤ sSup (Lhat D θ '' Ωpos) := fun θ hθ ↦ by
      have hbdd : BddAbove (Lhat D θ '' Ωpos) := ⟨4, by
        rintro _ ⟨ω, hω, rfl⟩
        have hs : ∑ s : Fin 200, ⟪φHat (s, ()), θ⟫_ℝ ≤ 400 :=
          (Finset.sum_le_sum fun s _ ↦ show ⟪φHat (s, ()), θ⟫_ℝ ≤ 2 by
            have := (hθ (s, ())).2; norm_num [γ] at this; exact this).trans_eq
            (by rw [sum_const_fin]; norm_num)
        have havg : (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φHat sa, θ⟫_ℝ ∂(νS.prod νA) ≤ 1 := by
          rw [integral_count_prod_eq_sum]; simp only [Fintype.sum_unique, μ₀, π, mul_one,
            ← Finset.mul_sum]; dsimp only [γ]; linarith
        have hsum_le : ∑ i : Fin 3, ⟪μPiHat (D i).1, ω⟫_ℝ *
            (r (D i).1 + γ * ⟪φHat (D i).2, θ⟫_ℝ - ⟪φHat (D i).1, θ⟫_ℝ) ≤ 9 :=
          (Finset.sum_le_sum (g := fun _ : Fin 3 ↦ (3 : ℝ)) fun i _ ↦ by
            have h1 := hθ (D i).1; have h2 := hθ (D i).2; have hw := hω (D i).1
            norm_num [r, γ] at h1 h2 ⊢; nlinarith).trans_eq (by simp; norm_num)
        exact (add_le_add havg (mul_le_mul_of_nonneg_left hsum_le (by norm_num))).trans_eq
          (by norm_num)⟩
      refine le_trans ?_ (le_csSup hbdd ⟨0, h0Ω, rfl⟩); dsimp only [Lhat]
      simp only [inner_zero_right, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
      rw [integral_count_prod_eq_sum]; simp only [Fintype.sum_unique, μ₀, π, mul_one,
        ← Finset.mul_sum]
      have : 0 ≤ ∑ s : Fin 200, ⟪φHat (s, ()), θ⟫_ℝ := Finset.sum_nonneg fun s _ ↦ (hθ (s, ())).1
      dsimp only [γ]; positivity
    have hle1 : hatRho D ≤ sSup (Lhat D θD '' Ωpos) :=
      csInf_le ⟨0, by rintro _ ⟨θ, hθ, rfl⟩; exact hsup_nn θ hθ⟩ ⟨θD, hθD_mem, rfl⟩
    have hle2 : sSup (Lhat D θD '' Ωpos) ≤ 3 / 400 := csSup_le ⟨_, ⟨0, h0Ω, rfl⟩⟩ (by
      rintro _ ⟨ω, _, rfl⟩
      have hbell : ∀ i : Fin 3,
          r (D i).1 + γ * ⟪φHat (D i).2, θD⟫_ℝ - ⟪φHat (D i).1, θD⟫_ℝ = 0 := fun i ↦ by
        rw [hinner_φ, hinner_φ, show θD (D i).1.1 = 1 by dsimp [θD]; rw [ite_eq_left ⟨i, rfl⟩],
          show θD (D i).2.1 = 0 by simp [θD, fun j ↦ hD i j]]; norm_num [r, γ]
      have hsum_θ : ∑ s : Fin 200, θD s ≤ 3 := calc
        ∑ s : Fin 200, θD s
          = ((Finset.univ.filter (fun s : Fin 200 ↦ ∃ j : Fin 3, s = (D j).1.1)).card : ℝ) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
            exact Finset.sum_congr rfl fun s _ ↦ by simp [θD]
        _ ≤ ((Finset.univ.image (fun j : Fin 3 ↦ (D j).1.1)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card fun s hs ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hs ⊢
              rcases hs with ⟨j, rfl⟩; exact ⟨j, rfl⟩
        _ ≤ 3 := by
            exact_mod_cast (Finset.card_image_le (f := fun j : Fin 3 ↦ (D j).1.1)).trans (by simp)
      dsimp only [Lhat]; simp_rw [hbell, mul_zero, Finset.sum_const_zero, mul_zero, add_zero]
      rw [integral_count_prod_eq_sum]; simp only [Fintype.sum_unique, hinner_φ, μ₀, π, mul_one,
        ← Finset.mul_sum]; dsimp only [γ]; linarith)
    have hhat_nn : 0 ≤ hatRho D :=
      le_csInf ⟨_, ⟨θD, hθD_mem, rfl⟩⟩ (by rintro _ ⟨θ, hθ, rfl⟩; exact hsup_nn θ hθ)
    rw [hbarRho, abs_of_nonpos (by linarith)]; linarith
  have hbound_lt : (1 / (1 - γ)) * Real.sqrt (Real.log (2 / (1 / 2 : ℝ)) / (2 * (3 : ℕ))) <
      397 / 400 := by
    rw [show (2 : ℝ) / (1 / 2) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow,
      show (1 : ℝ) / (1 - γ) = 2 by norm_num [γ]]
    have : Real.sqrt ((2 : ℕ) * Real.log 2 / (2 * (3 : ℕ))) < 397 / 800 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith [Real.log_two_lt_d9]
    linarith
  let μ : S → FeatureVec 200 := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 200 ↦ (1 : ℝ))
  let θr : FeatureVec 200 := WithLp.toLp 2 (fun _ : Fin 200 ↦ (1 : ℝ))
  let ω₀ : FeatureVec 200 := EuclideanSpace.single 0 (1 : ℝ)
  have hnaive : IsNaiveSpectralRep P qPib φHat μ :=
    ⟨Measurable.of_discrete, Measurable.of_discrete, fun sa s' ↦ by
      rw [inner_smul_right, hq_eq s', hinner_φ]; norm_num [P, μ]⟩
  have hlowR : HasLowRankReward r φHat θr := fun sa ↦ by
    rw [hinner_φ]
  have hinit : HasInitialRepresentation μ₀ qPib μ := ⟨ω₀, fun s ↦ by
    rw [hq_eq s, real_inner_comm, show ω₀ = EuclideanSpace.single 0 (1 : ℝ) from rfl,
      inner_single_apply]; norm_num [μ₀, μ]⟩
  refine ⟨μ, θr, hP, hr, hμ₀, hπ, ⟨by norm_num, fun _ ↦ by linarith⟩, hnaive,
    ⟨Measurable.of_discrete, Measurable.of_discrete, fun sa sa' ↦ by
      rw [← hcand sa sa', candidateSATransition_apply, ← saOccupancy_apply, inner_smul_right]⟩,
    hlowR, hinit,
    ⟨Finset.mem_singleton_self _, fun rep hrep ↦ by
      rw [Finset.mem_singleton.mp hrep]; exact ⟨Measurable.of_discrete, Measurable.of_discrete,
        fun sa ↦ by rw [show candidateSATransition dPib (φHat, μPiHat) sa =
          saTransitionDensity P π sa from funext (hcand sa)]
                    exact saTransitionDensity_isProbDensity hP hπ sa⟩⟩,
    hprob_step, hprob_seq, hbarRho, hrho, ?_⟩
  have hsub : {D | |hatRho D - barRho| ≤
      (1 / (1 - γ)) * Real.sqrt (Real.log (2 / (1 / 2 : ℝ)) / (2 * (3 : ℕ)))} ⊆
      ⋃ p : Fin 3 × Fin 3, {D | (D p.1).2.1 = (D p.2).1.1} := fun D hD ↦ by
    by_contra hnot; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, Prod.exists] at hnot
    dsimp only [Set.mem_ofPred_eq] at hD; linarith [hgood_err D hnot]
  have hunion_le : μSeq.real (⋃ p : Fin 3 × Fin 3, {D | (D p.1).2.1 = (D p.2).1.1}) ≤ 9 / 200 := by
    have h1 := measure_iUnion_fintype_le μSeq
      (fun p : Fin 3 × Fin 3 ↦ {D : Fin 3 → (S × A) × (S × A) | (D p.1).2.1 = (D p.2).1.1})
    simp_rw [hbad_pair] at h1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at h1
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (by norm_num)] at h3; norm_num at h3; exact h3
  exact (measureReal_mono hsub).trans_lt (hunion_le.trans_lt (by norm_num))

/-! ### Erratum 7: Contrastive OLS Objective vs Fast-Rate PAC Bound (`A3-RepLearn.tex`) -/

/-- **Erratum 7 counterexample**: on a 400-state (`Fin 400`), 1-action (`Unit`), $d = 400$ MDP
with $\gamma = 1/2$, uniform $d^{\pi_b} \equiv 1/400$, and $P^\star(s' \mid s) = 1/4$ if $s' = s$
else $3 / (4 \cdot 399)$, all standing assumptions hold (low-rank MDP, Assumptions 1–3,
`HasOLSRegularity` with $C_P = 532$, $C_{\mathrm{cov}} = 1$, $d^{\pi_b} \le 1$, $P^\star \le 1$,
`IsRealizableFamily` with $|\mathcal{F}| = 2$). Yet at $N = 1$, $\delta = 1/2$, with probability
$1197/1600 > 1/2 = \delta$, contrastive OLS ERM selects the uniform
candidate whose $L^2$ error exceeds $9801 / 400 > C_{\mathrm{reg}}(0, \sqrt{C_{\mathrm{cov}}})
\log(|\mathcal{F}|/\delta)/N$, refuting Eq. (22) (`eq:OLS_replearn_pac`,
`sections/A3-RepLearn.tex`, lines 31 and 71–73). -/
theorem contrastive_ols_fast_rate_counterexample :
    (let S := Fin 400; let A := Unit; let νS : Measure S := Measure.count
    let νA : Measure A := Measure.count; let γ : ℝ := 1 / 2
    let PStar : S × A → S → ℝ := fun sa s' ↦ if s' = sa.1 then 1 / 4 else 3 / (4 * 399)
    let r : S × A → ℝ := fun _ ↦ 1
    let μ₀ : S → ℝ := fun _ ↦ 1 / 400; let π : S → A → ℝ := fun _ _ ↦ 1
    let qPib := stateOccupancy νS νA PStar μ₀ γ π
    let dPib := saOccupancy νS νA PStar μ₀ γ π
    let repStar : (S × A → FeatureVec 400) × (S × A → FeatureVec 400) :=
      (fun sa ↦ EuclideanSpace.single sa.1 1,
       fun sa' ↦ WithLp.toLp 2 (fun s : Fin 400 ↦ if sa'.1 = s then (100 : ℝ) else 300 / 399))
    let repUnif : (S × A → FeatureVec 400) × (S × A → FeatureVec 400) :=
      (fun sa ↦ EuclideanSpace.single sa.1 1,
       fun _ ↦ WithLp.toLp 2 (fun _ : Fin 400 ↦ (1 : ℝ)))
    let F : Finset ((S × A → FeatureVec 400) × (S × A → FeatureVec 400)) := {repStar, repUnif}
    let fOf (rep : (S × A → FeatureVec 400) × (S × A → FeatureVec 400)) (p : (S × A) × (S × A)) :
        ℝ := Real.sqrt (dPib p.1 * dPib p.2) * ⟪rep.1 p.1, rep.2 p.2⟫_ℝ
    let empOLS (rep : (S × A → FeatureVec 400) × (S × A → FeatureVec 400))
        (z : (S × A) × (S × A) × (S × A)) : ℝ :=
      ⟪rep.1 z.1, rep.2 z.2.2⟫_ℝ ^ 2 - 2 * ⟪rep.1 z.1, rep.2 z.2.1⟫_ℝ
    let νSA := νS.prod νA
    let μSamp : Measure ((S × A) × (S × A) × (S × A)) := densityMeasure (νSA.prod (νSA.prod νSA))
      (fun z ↦ dPib z.1 * saTransitionDensity PStar π z.1 z.2.1 * dPib z.2.2)
    ∃ (μ : S → FeatureVec 400) (θr : FeatureVec 400),
      IsTransitionDensity νS PStar ∧ IsBoundedReward r ∧ IsProbDensity νS μ₀ ∧
      IsPolicyDensity νA π ∧
      IsNaiveSpectralRep PStar qPib repStar.1 μ ∧
      IsPrimalDualSpectralRep PStar π π qPib repStar.1 repStar.2 ∧
      HasLowRankReward r repStar.1 θr ∧ HasInitialRepresentation μ₀ qPib μ ∧
      HasConcentratability dPib dPib 1 ∧
      (∀ sa, dPib sa ≤ 1) ∧ (∀ sa sa', saTransitionDensity PStar π sa sa' ≤ 1) ∧
      (∀ rep ∈ F, ∀ sa sa', candidateSATransition dPib rep sa sa' ≤ 1) ∧
      HasOLSRegularity (saTransitionDensity PStar π) dPib 532 1 ∧
      IsRealizableFamily νS νA dPib F repStar ∧ F.card = 2 ∧ IsProbabilityMeasure μSamp ∧
      let δ : ℝ := 1 / 2
      1197 / 1600 ≤ μSamp.real {z | ∃ repHat ∈ F, (∀ rep ∈ F, empOLS repHat z ≤ empOLS rep z) ∧
        cRegOLS 0 (Real.sqrt 1) * (Real.log ((F.card : ℝ) / δ) / (1 : ℕ)) <
          ∫ p, (fOf repStar p - fOf repHat p) ^ 2 ∂(νSA.prod νSA)} ∧
      (1 : ℝ) - δ < 1197 / 1600) := by
  intro S A νS νA γ PStar r μ₀ π qPib dPib repStar repUnif F fOf empOLS νSA μSamp
  have hP_sum : ∀ sa : S × A, ∑ s' : Fin 400, PStar sa s' = 1 := fun _ ↦ by
    dsimp only [PStar]; rw [sum_ite_eq_const]; norm_num
  have hP := isTransitionDensity_count (P := PStar)
    (fun _ _ ↦ by dsimp [PStar]; split_ifs <;> norm_num) hP_sum
  have hr : IsBoundedReward r := ⟨Measurable.of_discrete, fun _ ↦ by norm_num [r]⟩
  have hμ₀ := isProbDensity_count (p := μ₀) (fun _ ↦ by norm_num [μ₀]) (by simp [μ₀, S])
  have hπ := isPolicyDensity_count (π := π) (fun _ _ ↦ by norm_num [π]) (fun _ ↦ by simp [π])
  have hd_eq : ∀ sa, dPib sa = 1 / 400 := fun ⟨s, ⟨⟩⟩ ↦ by
    have hb := saOccupancy_bellman_of_integrable hP hμ₀ half_nonneg half_lt_one hπ
      (s' := s) Integrable.of_finite ()
    have hsum := (isProbDensity_saOccupancy hP hμ₀ half_nonneg half_lt_one hπ).integral_eq_one
    rw [integral_count_prod_eq_sum] at hb hsum
    simp only [Fintype.sum_unique, saTransitionDensity_apply, π, mul_one] at hb hsum
    have hconv : ∑ x : Fin 400, dPib (x, ()) * PStar (x, ()) s =
        (1 / 4) * dPib (s, ()) + (3 / (4 * 399)) * (1 - dPib (s, ())) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
      have h1 : dPib (s, ()) * PStar (s, ()) s = (1 / 4) * dPib (s, ()) := by simp [PStar]; ring
      have h2 : ∑ x ∈ Finset.univ.erase s, dPib (x, ()) * PStar (x, ()) s =
          (3 / (4 * 399)) * ∑ x ∈ Finset.univ.erase s, dPib (x, ()) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx ↦ by
          dsimp only [PStar]; rw [ite_eq_right (Finset.ne_of_mem_erase hx).symm]; ring
      linarith [Finset.add_sum_erase Finset.univ (fun x : Fin 400 ↦ dPib (x, ()))
        (Finset.mem_univ s), h1, h2]
    rw [hconv] at hb; dsimp only [γ, μ₀, π] at hb; linarith
  have hq_eq : ∀ s, qPib s = 1 / 400 := fun s ↦ by
    have h := hd_eq (s, ()); dsimp only [dPib, qPib] at h ⊢
    rw [saOccupancy_apply] at h; simpa [π] using h
  have hinner_star : ∀ sa sa', ⟪repStar.1 sa, repStar.2 sa'⟫_ℝ =
      if sa'.1 = sa.1 then 100 else 300 / 399 :=
    fun sa sa' ↦ inner_single_apply sa.1 (repStar.2 sa')
  have hinner_unif : ∀ sa sa', ⟪repUnif.1 sa, repUnif.2 sa'⟫_ℝ = 1 :=
    fun sa sa' ↦ inner_single_apply sa.1 (repUnif.2 sa')
  have hF_card : F.card = 2 := Finset.card_pair fun h ↦ by
    have h0 := congrArg (fun p ↦ ⟪p.1 (0, ()), p.2 (0, ())⟫_ℝ) h
    rw [hinner_star, hinner_unif] at h0; norm_num at h0
  have hreal : IsRealizableFamily νS νA dPib F repStar :=
    ⟨Finset.mem_insert_self _ _, fun rep hrep ↦ by
      rcases Finset.mem_insert.mp hrep with rfl | h2
      · refine ⟨Measurable.of_discrete, Measurable.of_discrete, fun sa ↦ ?_⟩
        rw [show candidateSATransition dPib repStar sa = saTransitionDensity PStar π sa from
          funext fun ⟨s', ⟨⟩⟩ ↦ by
            rw [candidateSATransition_apply, saTransitionDensity_apply, hd_eq, hinner_star]
            dsimp [PStar, π]; split_ifs <;> norm_num]
        exact saTransitionDensity_isProbDensity hP hπ sa
      · rw [Finset.mem_singleton.mp h2]
        exact ⟨Measurable.of_discrete, Measurable.of_discrete, fun sa ↦
          ⟨Measurable.of_discrete,
            fun _ ↦ by rw [candidateSATransition_apply, hd_eq, hinner_unif]; norm_num, by
              rw [integral_count_prod_eq_sum]
              simp [candidateSATransition_apply, hd_eq, hinner_unif, S]⟩⟩⟩
  have hdens_nn : ∀ z : (S × A) × (S × A) × (S × A),
      0 ≤ dPib z.1 * saTransitionDensity PStar π z.1 z.2.1 * dPib z.2.2 := fun z ↦ by
    rw [hd_eq, hd_eq, saTransitionDensity_apply]; dsimp only [PStar, π]; split_ifs <;> norm_num
  have hprob_samp : IsProbabilityMeasure μSamp :=
    (show IsProbDensity (νSA.prod (νSA.prod νSA))
        (fun z ↦ dPib z.1 * saTransitionDensity PStar π z.1 z.2.1 * dPib z.2.2) from
      ⟨Measurable.of_discrete, hdens_nn, by
        rw [integral_prod _ Integrable.of_finite]
        have h1 : ∀ a : S × A, ∫ b : (S × A) × (S × A),
            dPib a * saTransitionDensity PStar π a b.1 * dPib b.2 ∂(νSA.prod νSA) = 1 / 400 := by
          intro a; rw [integral_count_prod_prod_eq_sum]
          simp only [Fintype.sum_unique, hd_eq, saTransitionDensity_apply, π, mul_one]
          change ∑ x : Fin 400, ∑ _y : Fin 400, (1 / 400 : ℝ) * PStar a x * (1 / 400) = 1 / 400
          simp_rw [sum_const_fin, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hP_sum]; norm_num
        simp_rw [h1]; rw [integral_count_prod_eq_sum]
        change ∑ _s : Fin 400, ∑ _a : Unit, (1 / 400 : ℝ) = 1
        simp only [Fintype.sum_unique, sum_const_fin]; norm_num⟩).isProbabilityMeasure
  have hL2_ge : 9801 / 400 ≤ ∫ p, (fOf repStar p - fOf repUnif p) ^ 2 ∂(νSA.prod νSA) := by
    rw [integral_count_prod_prod_eq_sum]; simp only [Fintype.sum_unique]
    calc (9801 / 400 : ℝ) = ∑ _s : Fin 400, (99 / 400 : ℝ) ^ 2 := by rw [sum_const_fin]; norm_num
      _ ≤ _ := Finset.sum_le_sum fun s _ ↦ le_trans (by
          dsimp only [fOf]; rw [hd_eq, hinner_star, hinner_unif, Real.sqrt_mul_self (by norm_num)]
          norm_num) (Finset.single_le_sum (f := fun s' : Fin 400 ↦
            (fOf repStar ((s, ()), (s', ())) - fOf repUnif ((s, ()), (s', ()))) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s))
  have hpac_lt : cRegOLS 0 (Real.sqrt 1) * (Real.log ((F.card : ℝ) / (1 / 2 : ℝ)) / (1 : ℕ)) <
      9801 / 400 := by
    rw [hF_card, Real.sqrt_one, cRegOLS_def,
      show ((2 : ℕ) : ℝ) / (1 / 2) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  let Ebad : Set ((S × A) × (S × A) × (S × A)) := {z | z.2.1.1 ≠ z.1.1 ∧ z.2.2.1 ≠ z.1.1}
  have hEbad_sub : Ebad ⊆ {z | ∃ repHat ∈ F, (∀ rep ∈ F, empOLS repHat z ≤ empOLS rep z) ∧
      cRegOLS 0 (Real.sqrt 1) * (Real.log ((F.card : ℝ) / (1 / 2 : ℝ)) / (1 : ℕ)) <
        ∫ p, (fOf repStar p - fOf repHat p) ^ 2 ∂(νSA.prod νSA)} := fun z ⟨h1, h2⟩ ↦
    ⟨repUnif, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun rep hrep ↦ by
      rcases Finset.mem_insert.mp hrep with rfl | hr2
      · dsimp only [empOLS]
        rw [hinner_unif, hinner_star, hinner_star, ite_eq_right h2, ite_eq_right h1]; norm_num
      · rw [Finset.mem_singleton.mp hr2], hpac_lt.trans_le hL2_ge⟩
  have hEbad_prob : μSamp.real Ebad = 1197 / 1600 := by
    rw [Measure.real, show μSamp = _ from densityMeasure_def ..,
      withDensity_apply _ MeasurableSet.of_discrete,
      ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ hdens_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg MeasurableSet.of_discrete fun z _ ↦ hdens_nn z),
      ← integral_indicator MeasurableSet.of_discrete, integral_prod _ Integrable.of_finite]
    have hrow : ∀ a : S × A, ∫ b : (S × A) × (S × A), Ebad.indicator
        (fun z ↦ dPib z.1 * saTransitionDensity PStar π z.1 z.2.1 * dPib z.2.2) (a, b)
        ∂(νSA.prod νSA) = (1 / 400) * (3 / 4) * (399 / 400) := fun ⟨s, ⟨⟩⟩ ↦ by
      rw [integral_count_prod_prod_eq_sum]; simp only [Fintype.sum_unique]
      have hterm : ∀ s' sT : Fin 400, Ebad.indicator
          (fun z ↦ dPib z.1 * saTransitionDensity PStar π z.1 z.2.1 * dPib z.2.2)
          ((s, ()), (s', ()), (sT, ())) =
          if s' ≠ s then (if sT ≠ s then (1 / 400) * (3 / (4 * 399)) * (1 / 400) else 0) else 0 :=
        fun s' sT ↦ by
          rw [Set.indicator_apply]; dsimp only [Ebad, Set.mem_ofPred_eq]
          by_cases h1 : s' ≠ s <;> by_cases h2 : sT ≠ s
          · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2, hd_eq, hd_eq,
              saTransitionDensity_apply]; dsimp only [PStar, π]; rw [ite_eq_right h1, mul_one]
          · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_left h1, ite_eq_right h2]
          · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1]
          · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1]
      change ∑ s' : Fin 400, ∑ sT : Fin 400, Ebad.indicator
        (fun z ↦ dPib z.1 * saTransitionDensity PStar π z.1 z.2.1 * dPib z.2.2)
        ((s, ()), (s', ()), (sT, ())) = _
      simp_rw [hterm, Finset.sum_ite_irrel, Finset.sum_const_zero, sum_ne_const]; norm_num
    simp_rw [hrow]; rw [integral_count_prod_eq_sum]
    change ∑ _s : Fin 400, ∑ _a : Unit, ((1 / 400 : ℝ) * (3 / 4) * (399 / 400)) = 1197 / 1600
    simp only [Fintype.sum_unique, sum_const_fin]; norm_num
  let μ : S → FeatureVec 400 := fun s ↦ repStar.2 (s, ())
  let θr : FeatureVec 400 := WithLp.toLp 2 (fun _ : Fin 400 ↦ (1 : ℝ))
  let ω₀ : FeatureVec 400 := WithLp.toLp 2 (fun _ : Fin 400 ↦ (1 / 400 : ℝ))
  have hnaive : IsNaiveSpectralRep PStar qPib repStar.1 μ :=
    ⟨Measurable.of_discrete, Measurable.of_discrete, fun sa s' ↦ by
      rw [inner_smul_right, hq_eq s',
        show ⟪repStar.1 sa, μ s'⟫_ℝ = ⟪repStar.1 sa, repStar.2 (s', ())⟫_ℝ from rfl, hinner_star]
      dsimp only [PStar]; split_ifs <;> norm_num⟩
  have hPD : IsPrimalDualSpectralRep PStar π π qPib repStar.1 repStar.2 :=
    ⟨Measurable.of_discrete, Measurable.of_discrete, fun sa sa' ↦ by
      rw [saTransitionDensity_apply, inner_smul_right, hq_eq sa'.1, hinner_star]
      dsimp only [PStar, π]; split_ifs <;> norm_num⟩
  have hlowR : HasLowRankReward r repStar.1 θr := fun sa ↦ by
    rw [show ⟪repStar.1 sa, θr⟫_ℝ = θr sa.1 from inner_single_apply sa.1 θr]
  have hinit : HasInitialRepresentation μ₀ qPib μ := ⟨ω₀, fun s ↦ by
    rw [hq_eq s, show ⟪μ s, ω₀⟫_ℝ = 1 by
      simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change ∑ t : Fin 400, (1 / 400 : ℝ) * (if s = t then (100 : ℝ) else 300 / 399) = 1
      rw [← Finset.mul_sum, show ∑ t : Fin 400, (if s = t then (100 : ℝ) else 300 / 399) =
          ∑ t : Fin 400, (if t = s then (100 : ℝ) else 300 / 399) from
        Finset.sum_congr rfl fun t _ ↦ by simp only [eq_comm], sum_ite_eq_const]
      norm_num]
    norm_num [μ₀]⟩
  refine ⟨μ, θr, hP, hr, hμ₀, hπ, hnaive, hPD, hlowR, hinit, ⟨by norm_num, fun _ ↦ by linarith⟩,
    fun _ ↦ by rw [hd_eq]; norm_num,
    fun _ _ ↦ by rw [saTransitionDensity_apply]; dsimp [PStar, π]; split_ifs <;> norm_num,
    fun rep hrep sa sa' ↦ by
      rcases Finset.mem_insert.mp hrep with rfl | h2
      · rw [candidateSATransition_apply, hd_eq, hinner_star]; split_ifs <;> norm_num
      · rw [Finset.mem_singleton.mp h2, candidateSATransition_apply, hd_eq, hinner_unif]; norm_num,
    ⟨by norm_num, by norm_num,
      fun _ _ ↦ by rw [saTransitionDensity_apply]; dsimp [PStar, π]; split_ifs <;> norm_num,
      fun _ ↦ by rw [hd_eq]; norm_num, fun _ _ ↦ by rw [hd_eq, hd_eq]; norm_num⟩,
    hreal, hF_card, hprob_samp, ?_, by norm_num⟩
  rw [← hEbad_prob]; exact measureReal_mono hEbad_sub

end Papers.arxiv_2410_17538
