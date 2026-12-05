module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Javad Lavaei, "Prevailing
   against Adversarial Noncentral Disturbances: Exact Recovery of Linear Systems with the
   $l_1$-norm Estimator", arXiv:2410.03218 (v1), https://arxiv.org/abs/2410.03218, DOI:
   https://doi.org/10.23919/ACC63710.2025.11107807. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2410_03218.Model

/-!
# Martingale Concentration and Fixed-Direction Tail Bounds (`Lemmas 3 and 4`)

This module establishes the adapted Azuma–Hoeffding concentration inequalities for the attack
counts `|𝒦_T|` and `N_T`, the lower tail bound for the zero-disturbance sum
`∑_{w_t^i = 0} |y^T x_t|` (`Lemma 3`, `as245`), the backward MGF peeling bound for the signed
attack sum `∑_{w_t^i ≠ 0} (y^T x_t) · sgn(w_t^i)`, and the fixed-direction positivity theorem
(`Lemma 4`, `fixedy`).

## Main declarations

* `Papers.arxiv_2410_03218.adapted_mgf_prod_le` and
  `Papers.arxiv_2410_03218.adapted_sum_ge_le`: backward MGF induction and Azuma–Hoeffding tail
  bound for adapted sequences.
* `Papers.arxiv_2410_03218.attack_set_card_tail` and
  `Papers.arxiv_2410_03218.attack_then_idle_count_tail`: concentration bounds for `|𝒦_T|` and
  `N_T` (`eq. imp3`).
* `Papers.arxiv_2410_03218.lower_sum_zero_attack_bound`: lower tail bound on
  `∑_{w_t^i = 0} |y^T x_t|` (`Lemma 3`, `as245`, `eq. 4and3`).
* `Papers.arxiv_2410_03218.signed_sum_lower_tail`: lower tail bound on
  `∑_{w_t^i ≠ 0} (y^T x_t) · sgn(w_t^i)` (`eqs. convert`, `subgparam`, `imp2`).
* `Papers.arxiv_2410_03218.fixed_y_zVar_sum_pos`: high-probability positivity of
  `∑_{t=0}^{T-1} z_t^i(y)` for fixed `(y, i)` (`Lemma 4`, `fixedy`, `eq. ffbound`).

## Source correspondence

* Lemma 3 (`as245`, `eq. 4and3`) and Lemma 4 (`fixedy`, `eqs. ffbound`, `convert`, `befconvert`,
  `subgparam`, `imp2`, `25`, `finalbound`, `imp3`) in `ACC.tex`
  (arXiv:2410.03218v1).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_03218

section AdaptedMartingaleConcentration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- Backward MGF induction for an adapted sequence `(Y_k)_{k < n}` with respect to a filtration
`𝒢 : Filtration ℕ mΩ`. -/
theorem adapted_mgf_prod_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (n : ℕ) (Y : ℕ → Ω → ℝ) (η : ℕ → ℝ)
    (hmeas : ∀ k < n, Measurable[𝒢 (k + 1)] (Y k))
    (hbound : ∀ k < n, ∃ B : ℝ, ∀ ω, |Y k ω| ≤ B)
    (hmgf : ∀ k < n, ∀ᵐ ω₀ ∂(μ.trim (𝒢.le k)),
      ∀ θ : ℝ, ∫ ω, Real.exp (θ * Y k ω) ∂(condExpKernel μ (𝒢 k) ω₀) ≤
        Real.exp (θ ^ 2 * (η k) ^ 2))
    (θ : ℝ) :
    ∫ ω, Real.exp (θ * ∑ k ∈ Finset.range n, Y k ω) ∂μ ≤
      Real.exp (θ ^ 2 * ∑ k ∈ Finset.range n, (η k) ^ 2) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hmeas_n : ∀ k < n, Measurable[𝒢 (k + 1)] (Y k) :=
      fun k hk ↦ hmeas k (Nat.lt_succ_of_lt hk)
    have hbound_n : ∀ k < n, ∃ B : ℝ, ∀ ω, |Y k ω| ≤ B :=
      fun k hk ↦ hbound k (Nat.lt_succ_of_lt hk)
    have hmgf_n : ∀ k < n, ∀ᵐ ω₀ ∂(μ.trim (𝒢.le k)),
        ∀ θ : ℝ, ∫ ω, Real.exp (θ * Y k ω) ∂(condExpKernel μ (𝒢 k) ω₀) ≤
          Real.exp (θ ^ 2 * (η k) ^ 2) :=
      fun k hk ↦ hmgf k (Nat.lt_succ_of_lt hk)
    set S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n, Y k ω
    have hS_meas : Measurable[𝒢 n] S := by
      refine Finset.measurable_sum (Finset.range n) fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      exact (hmeas_n k hk).mono (𝒢.mono (Nat.succ_le_of_lt hk)) le_rfl
    have hS_bound : ∃ B_S : ℝ, 0 ≤ B_S ∧ ∀ ω, |S ω| ≤ B_S := by
      suffices ∀ m : ℕ, (∀ k < m, ∃ B : ℝ, ∀ ω, |Y k ω| ≤ B) →
          ∃ B_S : ℝ, 0 ≤ B_S ∧ ∀ ω, |∑ k ∈ Finset.range m, Y k ω| ≤ B_S from
        this n hbound_n
      intro m
      induction m with
      | zero => intro _; exact ⟨0, le_rfl, fun _ ↦ by simp⟩
      | succ m ihm =>
        intro hb
        obtain ⟨B₁, hB₁_nonneg, hB₁⟩ := ihm (fun k hk ↦ hb k (Nat.lt_succ_of_lt hk))
        obtain ⟨B₂, hB₂⟩ := hb m (Nat.lt_succ_self m)
        refine ⟨B₁ + max B₂ 0, by linarith [le_max_right B₂ 0], fun ω ↦ ?_⟩
        rw [Finset.sum_range_succ]
        exact (abs_add_le _ _).trans
          (add_le_add (hB₁ ω) ((hB₂ ω).trans (le_max_left B₂ 0)))
    obtain ⟨B_S, hBS_nonneg, hBS⟩ := hS_bound
    obtain ⟨B_n, hBn⟩ := hbound n (Nat.lt_succ_self n)
    have hBn_pos : 0 ≤ max B_n 0 := le_max_right B_n 0
    have hYn_meas : Measurable (Y n) :=
      (hmeas n (Nat.lt_succ_self n)).mono (𝒢.le (n + 1)) le_rfl
    set f : Ω → ℝ := fun ω ↦ Real.exp (θ * S ω)
    set g : Ω → ℝ := fun ω ↦ Real.exp (θ * Y n ω)
    have hf_sm : StronglyMeasurable[𝒢 n] f :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul hS_meas)).stronglyMeasurable
    have hf_int : Integrable f μ := by
      refine Integrable.of_bound (hf_sm.mono (𝒢.le n)).aestronglyMeasurable
        (Real.exp (|θ| * B_S)) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.mpr
      calc
        θ * S ω ≤ |θ * S ω| := le_abs_self _
        _ = |θ| * |S ω| := abs_mul _ _
        _ ≤ |θ| * B_S := mul_le_mul_of_nonneg_left (hBS ω) (abs_nonneg _)
    have hg_meas : Measurable g :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hYn_meas)
    have hg_int : Integrable g μ := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable
        (Real.exp (|θ| * max B_n 0)) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.mpr
      calc
        θ * Y n ω ≤ |θ * Y n ω| := le_abs_self _
        _ = |θ| * |Y n ω| := abs_mul _ _
        _ ≤ |θ| * max B_n 0 :=
            mul_le_mul_of_nonneg_left ((hBn ω).trans (le_max_left _ _)) (abs_nonneg _)
    have hfg_int : Integrable (f * g) μ := by
      refine Integrable.of_bound ((hf_sm.mono (𝒢.le n)).aestronglyMeasurable.mul
        hg_meas.aestronglyMeasurable)
        (Real.exp (|θ| * B_S) * Real.exp (|θ| * max B_n 0)) (ae_of_all _ fun ω ↦ ?_)
      rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
      refine mul_le_mul ?_ ?_ (Real.exp_nonneg _) (Real.exp_nonneg _)
      · apply Real.exp_le_exp.mpr
        calc
          θ * S ω ≤ |θ * S ω| := le_abs_self _
          _ = |θ| * |S ω| := abs_mul _ _
          _ ≤ |θ| * B_S := mul_le_mul_of_nonneg_left (hBS ω) (abs_nonneg _)
      · apply Real.exp_le_exp.mpr
        calc
          θ * Y n ω ≤ |θ * Y n ω| := le_abs_self _
          _ = |θ| * |Y n ω| := abs_mul _ _
          _ ≤ |θ| * max B_n 0 :=
              mul_le_mul_of_nonneg_left ((hBn ω).trans (le_max_left _ _)) (abs_nonneg _)
    have hfg_eq : (fun ω ↦ Real.exp (θ * ∑ k ∈ Finset.range (n + 1), Y k ω)) = f * g := by
      ext ω
      simp only [f, g, S, Pi.mul_apply, Finset.sum_range_succ, mul_add, Real.exp_add]
    have hpull : μ[f * g | 𝒢 n] =ᵐ[μ] f * μ[g | 𝒢 n] :=
      condExp_mul_of_stronglyMeasurable_left hf_sm hfg_int hg_int
    have hkern : μ[g | 𝒢 n] =ᵐ[μ] fun ω₀ ↦ ∫ ω, g ω ∂(condExpKernel μ (𝒢 n) ω₀) :=
      condExp_ae_eq_integral_condExpKernel (𝒢.le n) hg_int
    have hae_bound : ∀ᵐ ω₀ ∂μ,
        ∫ ω, g ω ∂(condExpKernel μ (𝒢 n) ω₀) ≤ Real.exp (θ ^ 2 * (η n) ^ 2) :=
      ae_of_ae_trim (𝒢.le n) (by
        filter_upwards [hmgf n (Nat.lt_succ_self n)] with ω₀ hω₀
        exact hω₀ θ)
    have hce_le : μ[f * g | 𝒢 n] ≤ᵐ[μ] fun ω₀ ↦ f ω₀ * Real.exp (θ ^ 2 * (η n) ^ 2) := by
      filter_upwards [hpull, hkern, hae_bound] with ω₀ h1 h2 h3
      rw [h1, Pi.mul_apply, h2]
      exact mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
    calc
      ∫ ω, Real.exp (θ * ∑ k ∈ Finset.range (n + 1), Y k ω) ∂μ
        = ∫ ω, (f * g) ω ∂μ := by rw [hfg_eq]
      _ = ∫ ω, μ[f * g | 𝒢 n] ω ∂μ := (integral_condExp (𝒢.le n)).symm
      _ ≤ ∫ ω, f ω * Real.exp (θ ^ 2 * (η n) ^ 2) ∂μ :=
          integral_mono_ae integrable_condExp (hf_int.mul_const _) hce_le
      _ = (∫ ω, f ω ∂μ) * Real.exp (θ ^ 2 * (η n) ^ 2) := integral_mul_const _ _
      _ ≤ Real.exp (θ ^ 2 * ∑ k ∈ Finset.range n, (η k) ^ 2) * Real.exp (θ ^ 2 * (η n) ^ 2) :=
          mul_le_mul_of_nonneg_right (ih hmeas_n hbound_n hmgf_n) (Real.exp_nonneg _)
      _ = Real.exp (θ ^ 2 * ∑ k ∈ Finset.range (n + 1), (η k) ^ 2) := by
          rw [← Real.exp_add, Finset.sum_range_succ, mul_add]

/-- Azuma–Hoeffding tail inequality derived from `adapted_mgf_prod_le`. -/
theorem adapted_sum_ge_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (n : ℕ) (Y : ℕ → Ω → ℝ) (η : ℕ → ℝ)
    (hmeas : ∀ k < n, Measurable[𝒢 (k + 1)] (Y k))
    (hbound : ∀ k < n, ∃ B : ℝ, ∀ ω, |Y k ω| ≤ B)
    (hmgf : ∀ k < n, ∀ᵐ ω₀ ∂(μ.trim (𝒢.le k)),
      ∀ θ : ℝ, ∫ ω, Real.exp (θ * Y k ω) ∂(condExpKernel μ (𝒢 k) ω₀) ≤
        Real.exp (θ ^ 2 * (η k) ^ 2))
    {V s : ℝ} (hV : 0 < V) (hV_ge : ∑ k ∈ Finset.range n, (η k) ^ 2 ≤ V) (hs : 0 ≤ s) :
    μ.real {ω | s ≤ ∑ k ∈ Finset.range n, Y k ω} ≤ Real.exp (-s ^ 2 / (4 * V)) := by
  set θ : ℝ := s / (2 * V)
  have hθ_nonneg : 0 ≤ θ := div_nonneg hs (by positivity)
  have hS_meas : Measurable (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω) := by
    refine Finset.measurable_sum (Finset.range n) fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact (hmeas k hk).mono (𝒢.le (k + 1)) le_rfl
  have hS_bound : ∃ B_S : ℝ, 0 ≤ B_S ∧ ∀ ω, |∑ k ∈ Finset.range n, Y k ω| ≤ B_S := by
    suffices ∀ m : ℕ, (∀ k < m, ∃ B : ℝ, ∀ ω, |Y k ω| ≤ B) →
        ∃ B_S : ℝ, 0 ≤ B_S ∧ ∀ ω, |∑ k ∈ Finset.range m, Y k ω| ≤ B_S from
      this n hbound
    intro m
    induction m with
    | zero => intro _; exact ⟨0, le_rfl, fun _ ↦ by simp⟩
    | succ m ihm =>
      intro hb
      obtain ⟨B₁, hB₁_nonneg, hB₁⟩ := ihm (fun k hk ↦ hb k (Nat.lt_succ_of_lt hk))
      obtain ⟨B₂, hB₂⟩ := hb m (Nat.lt_succ_self m)
      refine ⟨B₁ + max B₂ 0, by linarith [le_max_right B₂ 0], fun ω ↦ ?_⟩
      rw [Finset.sum_range_succ]
      exact (abs_add_le _ _).trans (add_le_add (hB₁ ω) ((hB₂ ω).trans (le_max_left B₂ 0)))
  obtain ⟨B_S, _, hBS⟩ := hS_bound
  have hint : Integrable (fun ω ↦ Real.exp (θ * ∑ k ∈ Finset.range n, Y k ω)) μ := by
    refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_const.mul hS_meas)).aestronglyMeasurable
      (Real.exp (θ * B_S)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hBS ω)) hθ_nonneg
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    hint (Real.exp (θ * s))
  have hsub : {ω | s ≤ ∑ k ∈ Finset.range n, Y k ω} ⊆
      {ω | Real.exp (θ * s) ≤ Real.exp (θ * ∑ k ∈ Finset.range n, Y k ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ_nonneg)
  have hmgf_bound : ∫ ω, Real.exp (θ * ∑ k ∈ Finset.range n, Y k ω) ∂μ ≤ Real.exp (θ ^ 2 * V) := by
    refine (adapted_mgf_prod_le 𝒢 n Y η hmeas hbound hmgf θ).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_left hV_ge (sq_nonneg θ)
  have hprod : Real.exp (θ * s) * μ.real {ω | s ≤ ∑ k ∈ Finset.range n, Y k ω} ≤
      Real.exp (θ ^ 2 * V) := by
    have hmeas_le := measureReal_mono (μ := μ) hsub
    calc
      Real.exp (θ * s) * μ.real {ω | s ≤ ∑ k ∈ Finset.range n, Y k ω}
        ≤ Real.exp (θ * s) *
            μ.real {ω | Real.exp (θ * s) ≤ Real.exp (θ * ∑ k ∈ Finset.range n, Y k ω)} :=
          mul_le_mul_of_nonneg_left hmeas_le (Real.exp_nonneg _)
      _ ≤ ∫ ω, Real.exp (θ * ∑ k ∈ Finset.range n, Y k ω) ∂μ := hmarkov
      _ ≤ Real.exp (θ ^ 2 * V) := hmgf_bound
  calc
    μ.real {ω | s ≤ ∑ k ∈ Finset.range n, Y k ω}
      = Real.exp (-(θ * s)) * (Real.exp (θ * s) *
          μ.real {ω | s ≤ ∑ k ∈ Finset.range n, Y k ω}) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(θ * s)) * Real.exp (θ ^ 2 * V) := by gcongr
    _ = Real.exp (θ ^ 2 * V - θ * s) := by rw [← Real.exp_add]; ring_nf
    _ = Real.exp (-s ^ 2 / (4 * V)) := by
        congr 1
        simp only [θ]
        field_simp [hV.ne']
        ring

omit [StandardBorelSpace Ω] in
/-- Hoeffding's MGF lemma for a bounded mean-zero random variable taking values in `[a, b]`. -/
lemma cond_mgf_le_of_mem_Icc {ν : Measure Ω} [IsProbabilityMeasure ν]
    {Y : Ω → ℝ} (hY_meas : Measurable Y) {a b : ℝ} (hab : a ≤ b)
    (hY_mem : ∀ ω, Y ω ∈ Set.Icc a b) (hY_mean : ∫ ω, Y ω ∂ν = 0) (θ : ℝ) :
    ∫ ω, Real.exp (θ * Y ω) ∂ν ≤ Real.exp (θ ^ 2 * ((b - a) / 2) ^ 2) := by
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hY_meas.aemeasurable
    (ae_of_all _ hY_mem) hY_mean
  have hmgf := hsub.mgf_le θ
  rw [mgf] at hmgf
  refine hmgf.trans (Real.exp_le_exp.mpr ?_)
  have hba : (‖b - a‖₊ : ℝ) = b - a := by
    rw [coe_nnNorm, Real.norm_of_nonneg (sub_nonneg.mpr hab)]
  simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, hba]
  nlinarith [sq_nonneg θ, sq_nonneg ((b - a) / 2)]

end AdaptedMartingaleConcentration

section AttackCountConcentration

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {d : ℕ}

/-- Upper tail bound for the number of attacks `|𝒦_T|` (`eq. imp3`):
`ℙ(|𝒦_T| ≥ 2 p T) ≤ exp(-p^2 T / 4)`. -/
theorem attack_set_card_tail {ℱ : Filtration ℕ mΩ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (hw_adapt : ∀ t, Measurable[ℱ (t + 1)] (w t))
    {p : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hp : HasProbabilisticAttack ℱ w p μ) (T : ℕ) :
    μ.real {ω | 2 * p * (T : ℝ) ≤ ((attackSet w T ω).card : ℝ)} ≤
      Real.exp (-p ^ 2 * (T : ℝ) / 4) := by
  by_cases hT0 : T = 0
  · subst hT0
    simp
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
  let E : ℕ → Set Ω := fun k ↦ {ω | w k ω ≠ 0}
  have hE_meas : ∀ k : ℕ, MeasurableSet[ℱ (k + 1)] (E k) := fun k ↦
    (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl.preimage (hw_adapt k)
  let Y : ℕ → Ω → ℝ := fun k ω ↦ (E k).indicator (fun _ ↦ (1 : ℝ)) ω - p
  have hY_meas : ∀ k < T, Measurable[ℱ (k + 1)] (Y k) := fun k _ ↦
    ((measurable_const.indicator (hE_meas k)).sub measurable_const)
  have hY_bound : ∀ k < T, ∃ B : ℝ, ∀ ω, |Y k ω| ≤ B := by
    intro k _
    refine ⟨1, fun ω ↦ ?_⟩
    simp only [Y, Set.indicator_apply]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hp.1, hp.2.1]
  have hY_mgf : ∀ k < T, ∀ᵐ ω₀ ∂(μ.trim (ℱ.le k)),
      ∀ θ : ℝ, ∫ ω, Real.exp (θ * Y k ω) ∂(condExpKernel μ (ℱ k) ω₀) ≤
        Real.exp (θ ^ 2 * (1 : ℝ) ^ 2) := by
    intro k _
    filter_upwards [hp.2.2 k] with ω₀ hω₀ θ
    have hE0_meas : MeasurableSet {ω | w k ω = 0} :=
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).preimage (hw k)
    have hcompl : E k = {ω | w k ω = 0}ᶜ := by ext ω; simp [E]
    have hprob_Ek : (condExpKernel μ (ℱ k) ω₀).real (E k) = p := by
      have hcs := measureReal_add_measureReal_compl (μ := condExpKernel μ (ℱ k) ω₀) hE0_meas
      rw [probReal_univ, hω₀, ← hcompl] at hcs
      linarith
    have hmean : ∫ ω, Y k ω ∂(condExpKernel μ (ℱ k) ω₀) = 0 := by
      have hint1 : Integrable (fun ω ↦ (E k).indicator (fun _ ↦ (1 : ℝ)) ω)
          (condExpKernel μ (ℱ k) ω₀) :=
        (integrable_const (1 : ℝ)).indicator (hE0_meas.compl)
      rw [integral_sub hint1 (integrable_const p),
        integral_indicator_const (1 : ℝ) (by rw [hcompl]; exact hE0_meas.compl),
        smul_eq_mul, mul_one, hprob_Ek, integral_const, probReal_univ, one_smul, sub_self]
    have hmem : ∀ ω, Y k ω ∈ Set.Icc (-p) (1 - p) := by
      intro ω
      simp only [Y, Set.indicator_apply, Set.mem_Icc]
      split_ifs <;> constructor <;> linarith
    refine (cond_mgf_le_of_mem_Icc ((measurable_const.indicator hE0_meas.compl).sub
      measurable_const) (by linarith) hmem hmean θ).trans (Real.exp_le_exp.mpr ?_)
    have hdiff : ((1 - p - -p) / 2) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      have : (1 - p - -p) / 2 = 1 / 2 := by ring
      rw [this]; norm_num
    exact mul_le_mul_of_nonneg_left hdiff (sq_nonneg θ)
  have hsum_eq : ∀ ω, ((attackSet w T ω).card : ℝ) - p * (T : ℝ) =
      ∑ k ∈ Finset.range T, Y k ω := by
    intro ω
    simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_comm (T : ℝ) p]
    congr 1
    rw [card_attackSet_eq_sum]
  have hset : {ω | 2 * p * (T : ℝ) ≤ ((attackSet w T ω).card : ℝ)} =
      {ω | p * (T : ℝ) ≤ ∑ k ∈ Finset.range T, Y k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← hsum_eq ω]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine (adapted_sum_ge_le ℱ T Y (fun _ ↦ 1) hY_meas hY_bound hY_mgf hT_pos
    (by simp) (mul_nonneg hp.1.le hT_pos.le)).trans (Real.exp_le_exp.mpr ?_)
  have : -(p * (T : ℝ)) ^ 2 / (4 * (T : ℝ)) = -p ^ 2 * (T : ℝ) / 4 := by
    field_simp [hT_pos.ne']
  rw [this]

/-- Conditional probability of the two-step attack-then-idle event `{w_{2k+1} = 0 ∧ w_{2k} ≠ 0}`
given `ℱ_{2k}` equals `p (1 - p)` almost surely. -/
lemma odd_attack_then_idle_prob {ℱ : Filtration ℕ mΩ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (hw_adapt : ∀ t, Measurable[ℱ (t + 1)] (w t))
    {p : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hp : HasProbabilisticAttack ℱ w p μ) (k : ℕ) :
    ∀ᵐ ω₀ ∂(μ.trim (ℱ.le (2 * k))),
      (condExpKernel μ (ℱ (2 * k)) ω₀).real
        {ω | w (2 * k + 1) ω = 0 ∧ w (2 * k) ω ≠ 0} = p * (1 - p) := by
  let A : Set Ω := {ω | w (2 * k) ω ≠ 0}
  let B : Set Ω := {ω | w (2 * k + 1) ω = 0}
  have hA_adapt : MeasurableSet[ℱ (2 * k + 1)] A :=
    (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl.preimage (hw_adapt (2 * k))
  have hA_meas : MeasurableSet A := ℱ.le (2 * k + 1) A hA_adapt
  have hB_meas : MeasurableSet B :=
    (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).preimage (hw (2 * k + 1))
  have hAB_meas : MeasurableSet (A ∩ B) := hA_meas.inter hB_meas
  have h1 : (fun ω₀ ↦ (condExpKernel μ (ℱ (2 * k)) ω₀).real (A ∩ B)) =ᵐ[μ]
      μ⟦A ∩ B | ℱ (2 * k)⟧ :=
    condExpKernel_ae_eq_condExp (ℱ.le (2 * k)) hAB_meas
  have h2 : μ⟦A ∩ B | ℱ (2 * k)⟧ =ᵐ[μ] μ[μ⟦A ∩ B | ℱ (2 * k + 1)⟧ | ℱ (2 * k)] :=
    (condExp_condExp_of_le (ℱ.mono (Nat.le_succ (2 * k))) (ℱ.le (2 * k + 1))).symm
  have h3 : μ⟦A ∩ B | ℱ (2 * k + 1)⟧ =ᵐ[μ] A.indicator (fun _ ↦ 1 - p) := by
    have h_ind : (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) =
        A.indicator (fun _ ↦ (1 : ℝ)) * B.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp only [Pi.mul_apply, Set.indicator_apply, Set.mem_inter_iff]
      by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]
    have hA_sm : StronglyMeasurable[ℱ (2 * k + 1)] (A.indicator (fun _ ↦ (1 : ℝ))) :=
      stronglyMeasurable_const.indicator hA_adapt
    have hAB_int :
        Integrable (A.indicator (fun _ ↦ (1 : ℝ)) * B.indicator (fun _ ↦ (1 : ℝ))) μ := by
      rw [← h_ind]
      exact (integrable_const (1 : ℝ)).indicator hAB_meas
    have hpull := condExp_mul_of_stronglyMeasurable_left hA_sm hAB_int
      ((integrable_const (1 : ℝ)).indicator hB_meas)
    have hB_ce : μ⟦B | ℱ (2 * k + 1)⟧ =ᵐ[μ] fun _ ↦ 1 - p := by
      filter_upwards [(condExpKernel_ae_eq_condExp (ℱ.le (2 * k + 1)) hB_meas).symm,
        ae_of_ae_trim (ℱ.le (2 * k + 1)) (hp.2.2 (2 * k + 1))] with ω₀ hω1 hω2
      rw [hω1, hω2]
    filter_upwards [hpull, hB_ce] with ω₀ hω1 hω2
    rw [h_ind, hω1, Pi.mul_apply, hω2]
    simp [Set.indicator_apply]
  have h4 : μ[μ⟦A ∩ B | ℱ (2 * k + 1)⟧ | ℱ (2 * k)] =ᵐ[μ]
      μ[A.indicator (fun _ ↦ 1 - p) | ℱ (2 * k)] :=
    condExp_congr_ae h3
  have h5 : μ[A.indicator (fun _ ↦ 1 - p) | ℱ (2 * k)] =ᵐ[μ] fun _ ↦ p * (1 - p) := by
    have h_eq : A.indicator (fun _ ↦ 1 - p) = (1 - p) • A.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [Set.indicator_apply]
    have hA_ce : μ⟦A | ℱ (2 * k)⟧ =ᵐ[μ] fun _ ↦ p := by
      have hA0 : {ω | w (2 * k) ω = 0} = Aᶜ := by ext ω; simp [A]
      filter_upwards [(condExpKernel_ae_eq_condExp (ℱ.le (2 * k)) hA_meas).symm,
        ae_of_ae_trim (ℱ.le (2 * k)) (hp.2.2 (2 * k))] with ω₀ hω1 hω2
      have hcs := measureReal_add_measureReal_compl (μ := condExpKernel μ (ℱ (2 * k)) ω₀) hA_meas
      rw [probReal_univ, ← hA0, hω2] at hcs
      rw [hω1]
      linarith
    filter_upwards [condExp_smul (1 - p) (A.indicator (fun _ ↦ (1 : ℝ))) (ℱ (2 * k)), hA_ce] with
      ω₀ hω1 hω2
    rw [h_eq, hω1, Pi.smul_apply, hω2, smul_eq_mul, mul_comm]
  have hset_eq : {ω | w (2 * k + 1) ω = 0 ∧ w (2 * k) ω ≠ 0} = A ∩ B := by
    ext ω; simp [A, B, and_comm]
  rw [hset_eq]
  exact StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable (ℱ.le (2 * k))
    ((measurable_condExpKernel hAB_meas).ennreal_toReal.stronglyMeasurable)
    stronglyMeasurable_const (h1.trans (h2.trans (h4.trans h5)))

/-- Lower tail bound for `N_T` (`eq. imp3`): for `T ≥ 4`,
`ℙ(N_T ≤ p (1 - p) T / 8) ≤ exp(-p^2 (1 - p)^2 T / 16)`. -/
theorem attack_then_idle_count_tail {ℱ : Filtration ℕ mΩ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (hw_adapt : ∀ t, Measurable[ℱ (t + 1)] (w t))
    {p : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hp : HasProbabilisticAttack ℱ w p μ) {T : ℕ} (hT : 4 ≤ T) :
    μ.real {ω | (attackThenIdleCount w T ω : ℝ) ≤ p * (1 - p) * (T : ℝ) / 8} ≤
      Real.exp (-p ^ 2 * (1 - p) ^ 2 * (T : ℝ) / 16) := by
  let m : ℕ := T / 2
  have hm_ge : (T : ℝ) / 4 ≤ (m : ℝ) := by
    have h1 : T ≤ 2 * m + 1 := by omega
    have h2 : (T : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast h1
    have h4 : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hm_pos : 0 < (m : ℝ) := by
    have : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun k ↦ ℱ (2 * k)
      mono' := fun _ _ hij ↦ ℱ.mono (Nat.mul_le_mul_left 2 hij)
      le' := fun k ↦ ℱ.le (2 * k) }
  let E : ℕ → Set Ω := fun k ↦ {ω | w (2 * k + 1) ω = 0 ∧ w (2 * k) ω ≠ 0}
  have hE_adapt : ∀ k : ℕ, MeasurableSet[𝒢 (k + 1)] (E k) := by
    intro k
    have h1 : MeasurableSet[ℱ (2 * k + 2)] {ω | w (2 * k + 1) ω = 0} :=
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).preimage (hw_adapt (2 * k + 1))
    have h2 : MeasurableSet[ℱ (2 * k + 2)] {ω | w (2 * k) ω ≠ 0} :=
      ℱ.mono (by omega : 2 * k + 1 ≤ 2 * k + 2) _
        ((measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl.preimage (hw_adapt (2 * k)))
    exact h1.inter h2
  let Y : ℕ → Ω → ℝ := fun k ω ↦ p * (1 - p) - (E k).indicator (fun _ ↦ (1 : ℝ)) ω
  have hY_meas : ∀ k < m, Measurable[𝒢 (k + 1)] (Y k) := fun k _ ↦
    measurable_const.sub (measurable_const.indicator (hE_adapt k))
  have hY_bound : ∀ k < m, ∃ B : ℝ, ∀ ω, |Y k ω| ≤ B := by
    intro k _
    refine ⟨1, fun ω ↦ ?_⟩
    simp only [Y, Set.indicator_apply]
    have hp1 : 0 ≤ p * (1 - p) := mul_nonneg hp.1.le (by linarith [hp.2.1])
    have hp2 : p * (1 - p) ≤ 1 := by nlinarith [hp.1, hp.2.1]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hY_mgf : ∀ k < m, ∀ᵐ ω₀ ∂(μ.trim (𝒢.le k)),
      ∀ θ : ℝ, ∫ ω, Real.exp (θ * Y k ω) ∂(condExpKernel μ (𝒢 k) ω₀) ≤
        Real.exp (θ ^ 2 * (1 / 2 : ℝ) ^ 2) := by
    intro k _
    filter_upwards [odd_attack_then_idle_prob hw hw_adapt hp k] with ω₀ hω₀ θ
    have hEk_meas : MeasurableSet (E k) :=
      ((measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).preimage (hw (2 * k + 1))).inter
        ((measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl.preimage (hw (2 * k)))
    have hmean : ∫ ω, Y k ω ∂(condExpKernel μ (𝒢 k) ω₀) = 0 := by
      have hint1 : Integrable (fun ω ↦ (E k).indicator (fun _ ↦ (1 : ℝ)) ω)
          (condExpKernel μ (𝒢 k) ω₀) :=
        (integrable_const (1 : ℝ)).indicator hEk_meas
      rw [integral_sub (integrable_const _) hint1, integral_const, probReal_univ, one_smul,
        integral_indicator_const (1 : ℝ) hEk_meas, smul_eq_mul, mul_one]
      change p * (1 - p) - (condExpKernel μ (ℱ (2 * k)) ω₀).real (E k) = 0
      rw [hω₀, sub_self]
    have hmem : ∀ ω, Y k ω ∈ Set.Icc (p * (1 - p) - 1) (p * (1 - p)) := by
      intro ω
      simp only [Y, Set.indicator_apply, Set.mem_Icc]
      split_ifs <;> constructor <;> linarith
    refine (cond_mgf_le_of_mem_Icc (measurable_const.sub (measurable_const.indicator hEk_meas))
      (by linarith) hmem hmean θ).trans (Real.exp_le_exp.mpr ?_)
    have hdiff : ((p * (1 - p) - (p * (1 - p) - 1)) / 2) ^ 2 = (1 / 2 : ℝ) ^ 2 := by ring
    rw [hdiff]
  have hNT_ge : ∀ ω, ∑ k ∈ Finset.range m, (E k).indicator (fun _ ↦ (1 : ℝ)) ω ≤
      (attackThenIdleCount w T ω : ℝ) := by
    intro ω
    have hcard_le : ((Finset.range m).filter fun k ↦ ω ∈ E k).card ≤ attackThenIdleCount w T ω := by
      rw [attackThenIdleCount_def]
      refine Finset.card_le_card_of_injOn (fun k ↦ 2 * k + 1) ?_ ?_
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, E,
          Set.mem_ofPred_eq] at hk ⊢
        refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        simpa [Nat.add_sub_cancel] using hk.2
      · intro k₁ _ k₂ _ h_eq
        dsimp only at h_eq
        omega
    have hsum_card : ∑ k ∈ Finset.range m, (E k).indicator (fun _ ↦ (1 : ℝ)) ω =
        (((Finset.range m).filter fun k ↦ ω ∈ E k).card : ℝ) := by
      simp only [Finset.card_filter, Nat.cast_sum, Set.indicator_apply, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
    rw [hsum_card]
    exact Nat.cast_le.mpr hcard_le
  have hsub : {ω | (attackThenIdleCount w T ω : ℝ) ≤ p * (1 - p) * (T : ℝ) / 8} ⊆
      {ω | (m : ℝ) * p * (1 - p) / 2 ≤ ∑ k ∈ Finset.range m, Y k ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 := hNT_ge ω
    have hsumY : ∑ k ∈ Finset.range m, Y k ω =
        (m : ℝ) * (p * (1 - p)) - ∑ k ∈ Finset.range m, (E k).indicator (fun _ ↦ (1 : ℝ)) ω := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsumY]
    have hp1p : 0 ≤ p * (1 - p) := mul_nonneg hp.1.le (by linarith [hp.2.1])
    have hm_mul : p * (1 - p) * (T : ℝ) / 8 ≤ (m : ℝ) * p * (1 - p) / 2 := by
      nlinarith
    linarith
  have hV : ∑ k ∈ Finset.range m, ((1 / 2 : ℝ) ^ 2) = (m : ℝ) / 4 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hs_nonneg : 0 ≤ (m : ℝ) * p * (1 - p) / 2 := by
    have hp1p : 0 ≤ p * (1 - p) := mul_nonneg hp.1.le (by linarith [hp.2.1])
    nlinarith
  have hV_pos : 0 < (m : ℝ) / 4 := by linarith
  refine (measureReal_mono (μ := μ) hsub).trans ?_
  refine (adapted_sum_ge_le 𝒢 m Y (fun _ ↦ 1 / 2) hY_meas hY_bound hY_mgf
    hV_pos (le_of_eq hV) hs_nonneg).trans (Real.exp_le_exp.mpr ?_)
  have h_exp_le : -((m : ℝ) * p * (1 - p) / 2) ^ 2 / (4 * ((m : ℝ) / 4)) ≤
      -p ^ 2 * (1 - p) ^ 2 * (T : ℝ) / 16 := by
    have h_eq : -((m : ℝ) * p * (1 - p) / 2) ^ 2 / (4 * ((m : ℝ) / 4)) =
        -(m : ℝ) * p ^ 2 * (1 - p) ^ 2 / 4 := by
      field_simp [hm_pos.ne']
      ring
    rw [h_eq]
    have hsq_nonneg : 0 ≤ p ^ 2 * (1 - p) ^ 2 := by positivity
    nlinarith
  exact h_exp_le

end AttackCountConcentration

end Papers.arxiv_2410_03218
