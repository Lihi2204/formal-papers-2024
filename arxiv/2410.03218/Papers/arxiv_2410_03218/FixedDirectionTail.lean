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

public import Papers.arxiv_2410_03218.Concentration

/-!
# Fixed-Direction Lower Tail Bounds (`Lemma 3`)

This module establishes conditional Azuma–Hoeffding helpers for sub-martingale increments and
proves the high-probability lower tail bound for the zero-disturbance sum
`∑_{w_t^i = 0} |y^T x_t|` (`Lemma 3`, `as245`, `eq. 4and3`).

## Main declarations

* `Papers.arxiv_2410_03218.adapted_sum_ge_le_of_nonpos_mean`: one-sided Azuma–Hoeffding tail
  bound for adapted sequences with nonpositive conditional expectation.
* `Papers.arxiv_2410_03218.ae_eq_const_condExpKernel`: almost-sure constancy of bounded
  `m`-measurable random variables under `condExpKernel μ m`.
* `Papers.arxiv_2410_03218.cond_trunc_abs_inner_ge`: single-step truncated conditional
  lower bound on `𝔼[min(|⟪y, a + W⟫|, M) · 𝟏_{W ≠ 0}]`.
* `Papers.arxiv_2410_03218.lower_sum_zero_attack_bound`: lower tail bound on
  `∑_{w_t^i = 0} |y^T x_t|` (`Lemma 3`, `as245`, `eq. 4and3`).

## Source correspondence

* Lemma 3 (`as245`, `eq. 4and3`) in `ACC.tex`
  (arXiv:2410.03218v1).

## Formalization Notes

* Under unconditional Assumption 2 (`maxnorm`) and attack-conditioned Assumption 4 (`nondg`), the
  `p`-independent bound in Lemma 3 (`eq. (12)`, `ACC.tex:481`) does not hold uniformly as
  `p → 0^+` (`not_unconditional_zero_attack_linear_lower_bound` in `ErrataCounterexample.lean`);
  `lower_sum_zero_attack_bound` tracks the explicit powers of `p` (`README.md#formalization-notes`
  §1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_03218

section ConditionalHelpers

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- One-sided Azuma–Hoeffding inequality for an adapted sequence whose conditional expectations
are nonpositive (`∫ Y_k dκ_k ≤ 0`) and whose values lie in `[a_k, a_k + r_k]`. -/
theorem adapted_sum_ge_le_of_nonpos_mean {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ mΩ) (n : ℕ) (Y : ℕ → Ω → ℝ) (r : ℕ → ℝ)
    (hmeas : ∀ k < n, Measurable[𝒢 (k + 1)] (Y k))
    (hbound : ∀ k < n, ∃ B : ℝ, ∀ ω, |Y k ω| ≤ B)
    (hstep : ∀ k < n, ∀ᵐ ω₀ ∂(μ.trim (𝒢.le k)),
      ∃ a : ℝ, (∀ ω, Y k ω ∈ Set.Icc a (a + r k)) ∧
        ∫ ω, Y k ω ∂(condExpKernel μ (𝒢 k) ω₀) ≤ 0)
    {V s : ℝ} (hV : 0 < V) (hV_ge : ∑ k ∈ Finset.range n, (r k / 2) ^ 2 ≤ V) (hs : 0 ≤ s) :
    μ.real {ω | s ≤ ∑ k ∈ Finset.range n, Y k ω} ≤ Real.exp (-s ^ 2 / (4 * V)) := by
  set θ : ℝ := s / (2 * V)
  have hθ : 0 ≤ θ := div_nonneg hs (by positivity)
  have hmgf_θ : ∀ k < n, ∀ᵐ ω₀ ∂(μ.trim (𝒢.le k)),
      ∫ ω, Real.exp (θ * Y k ω) ∂(condExpKernel μ (𝒢 k) ω₀) ≤
        Real.exp (θ ^ 2 * (r k / 2) ^ 2) := by
    intro k hk
    filter_upwards [hstep k hk] with ω₀ ⟨a, hmem, hmean_le⟩
    set ν := condExpKernel μ (𝒢 k) ω₀
    obtain ⟨B, hB⟩ := hbound k hk
    have hYk_meas : Measurable (Y k) := (hmeas k hk).mono (𝒢.le (k + 1)) le_rfl
    have hint_Y : Integrable (Y k) ν :=
      Integrable.of_bound hYk_meas.aestronglyMeasurable (max B 0)
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact (hB ω).trans (le_max_left _ _))
    have hint1 : Integrable (fun ω ↦ Real.exp (θ * Y k ω)) ν := by
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul hYk_meas)).aestronglyMeasurable
        (Real.exp (|θ| * max B 0)) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.mpr
      calc
        θ * Y k ω ≤ |θ * Y k ω| := le_abs_self _
        _ = |θ| * |Y k ω| := abs_mul _ _
        _ ≤ |θ| * max B 0 :=
            mul_le_mul_of_nonneg_left ((hB ω).trans (le_max_left _ _)) (abs_nonneg _)
    have hr_nonneg : 0 ≤ r k := by
      obtain ⟨h1, h2⟩ := hmem ω₀
      linarith
    set m₀ : ℝ := ∫ ω, Y k ω ∂ν
    have hmean0 : ∫ ω, (Y k ω - m₀) ∂ν = 0 := by
      rw [integral_sub hint_Y (integrable_const m₀), integral_const, probReal_univ, one_smul,
        sub_self]
    have hmem0 : ∀ ω, Y k ω - m₀ ∈ Set.Icc (a - m₀) (a - m₀ + r k) := by
      intro ω
      obtain ⟨h1, h2⟩ := hmem ω
      exact ⟨by linarith, by linarith⟩
    have hpt : ∀ ω, Real.exp (θ * Y k ω) ≤ Real.exp (θ * (Y k ω - m₀)) := by
      intro ω
      apply Real.exp_le_exp.mpr
      have : θ * m₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ hmean_le
      linarith [show θ * (Y k ω - m₀) = θ * Y k ω - θ * m₀ by ring]
    have hint2 : Integrable (fun ω ↦ Real.exp (θ * (Y k ω - m₀))) ν := by
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (hYk_meas.sub measurable_const))).aestronglyMeasurable
        (Real.exp (|θ| * (max B 0 + |m₀|))) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.mpr
      calc
        θ * (Y k ω - m₀) ≤ |θ * (Y k ω - m₀)| := le_abs_self _
        _ = |θ| * |Y k ω - m₀| := abs_mul _ _
        _ ≤ |θ| * (max B 0 + |m₀|) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            linarith [abs_sub (Y k ω) m₀, hB ω, le_max_left B 0]
    calc
      ∫ ω, Real.exp (θ * Y k ω) ∂ν ≤ ∫ ω, Real.exp (θ * (Y k ω - m₀)) ∂ν :=
        integral_mono hint1 hint2 hpt
      _ ≤ Real.exp (θ ^ 2 * ((a - m₀ + r k - (a - m₀)) / 2) ^ 2) :=
        cond_mgf_le_of_mem_Icc (hYk_meas.sub measurable_const) (by linarith) hmem0 hmean0 θ
      _ = Real.exp (θ ^ 2 * (r k / 2) ^ 2) := by ring_nf
  have hsum_bound : ∀ m : ℕ, (∀ k < m, ∃ B : ℝ, ∀ ω, |Y k ω| ≤ B) →
      ∃ B_S : ℝ, 0 ≤ B_S ∧ ∀ ω, |∑ k ∈ Finset.range m, Y k ω| ≤ B_S := by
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
  have hmgf_prod : ∀ m ≤ n,
      ∫ ω, Real.exp (θ * ∑ k ∈ Finset.range m, Y k ω) ∂μ ≤
        Real.exp (θ ^ 2 * ∑ k ∈ Finset.range m, (r k / 2) ^ 2) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ihm =>
      intro hm
      have hm_lt : m < n := Nat.lt_of_succ_le hm
      have hmeas_m : ∀ k < m, Measurable[𝒢 (k + 1)] (Y k) :=
        fun k hk ↦ hmeas k (Nat.lt_trans hk hm_lt)
      have hbound_m : ∀ k < m, ∃ B : ℝ, ∀ ω, |Y k ω| ≤ B :=
        fun k hk ↦ hbound k (Nat.lt_trans hk hm_lt)
      set S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range m, Y k ω
      have hS_meas : Measurable[𝒢 m] S := by
        refine Finset.measurable_sum (Finset.range m) fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        exact (hmeas_m k hk).mono (𝒢.mono (Nat.succ_le_of_lt hk)) le_rfl
      obtain ⟨B_S, _, hBS⟩ := hsum_bound m hbound_m
      obtain ⟨B_m, hBm⟩ := hbound m hm_lt
      have hYm_meas : Measurable (Y m) := (hmeas m hm_lt).mono (𝒢.le (m + 1)) le_rfl
      set f : Ω → ℝ := fun ω ↦ Real.exp (θ * S ω)
      set g : Ω → ℝ := fun ω ↦ Real.exp (θ * Y m ω)
      have hf_sm : StronglyMeasurable[𝒢 m] f :=
        (Real.continuous_exp.measurable.comp (measurable_const.mul hS_meas)).stronglyMeasurable
      have hf_int : Integrable f μ := by
        refine Integrable.of_bound (hf_sm.mono (𝒢.le m)).aestronglyMeasurable
          (Real.exp (|θ| * B_S)) (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        apply Real.exp_le_exp.mpr
        calc
          θ * S ω ≤ |θ * S ω| := le_abs_self _
          _ = |θ| * |S ω| := abs_mul _ _
          _ ≤ |θ| * B_S := mul_le_mul_of_nonneg_left (hBS ω) (abs_nonneg _)
      have hg_meas : Measurable g :=
        Real.continuous_exp.measurable.comp (measurable_const.mul hYm_meas)
      have hg_int : Integrable g μ := by
        refine Integrable.of_bound hg_meas.aestronglyMeasurable
          (Real.exp (|θ| * max B_m 0)) (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        apply Real.exp_le_exp.mpr
        calc
          θ * Y m ω ≤ |θ * Y m ω| := le_abs_self _
          _ = |θ| * |Y m ω| := abs_mul _ _
          _ ≤ |θ| * max B_m 0 :=
              mul_le_mul_of_nonneg_left ((hBm ω).trans (le_max_left _ _)) (abs_nonneg _)
      have hfg_int : Integrable (f * g) μ := by
        refine Integrable.of_bound ((hf_sm.mono (𝒢.le m)).aestronglyMeasurable.mul
          hg_meas.aestronglyMeasurable)
          (Real.exp (|θ| * B_S) * Real.exp (|θ| * max B_m 0)) (ae_of_all _ fun ω ↦ ?_)
        rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
        refine mul_le_mul ?_ ?_ (Real.exp_nonneg _) (Real.exp_nonneg _)
        · apply Real.exp_le_exp.mpr
          calc
            θ * S ω ≤ |θ * S ω| := le_abs_self _
            _ = |θ| * |S ω| := abs_mul _ _
            _ ≤ |θ| * B_S := mul_le_mul_of_nonneg_left (hBS ω) (abs_nonneg _)
        · apply Real.exp_le_exp.mpr
          calc
            θ * Y m ω ≤ |θ * Y m ω| := le_abs_self _
            _ = |θ| * |Y m ω| := abs_mul _ _
            _ ≤ |θ| * max B_m 0 :=
                mul_le_mul_of_nonneg_left ((hBm ω).trans (le_max_left _ _)) (abs_nonneg _)
      have hfg_eq : (fun ω ↦ Real.exp (θ * ∑ k ∈ Finset.range (m + 1), Y k ω)) = f * g := by
        ext ω
        simp only [f, g, S, Pi.mul_apply, Finset.sum_range_succ, mul_add, Real.exp_add]
      have hpull : μ[f * g | 𝒢 m] =ᵐ[μ] f * μ[g | 𝒢 m] :=
        condExp_mul_of_stronglyMeasurable_left hf_sm hfg_int hg_int
      have hkern : μ[g | 𝒢 m] =ᵐ[μ] fun ω₀ ↦ ∫ ω, g ω ∂(condExpKernel μ (𝒢 m) ω₀) :=
        condExp_ae_eq_integral_condExpKernel (𝒢.le m) hg_int
      have hae_bound : ∀ᵐ ω₀ ∂μ,
          ∫ ω, g ω ∂(condExpKernel μ (𝒢 m) ω₀) ≤ Real.exp (θ ^ 2 * (r m / 2) ^ 2) :=
        ae_of_ae_trim (𝒢.le m) (hmgf_θ m hm_lt)
      have hce_le : μ[f * g | 𝒢 m] ≤ᵐ[μ] fun ω₀ ↦ f ω₀ * Real.exp (θ ^ 2 * (r m / 2) ^ 2) := by
        filter_upwards [hpull, hkern, hae_bound] with ω₀ h1 h2 h3
        rw [h1, Pi.mul_apply, h2]
        exact mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)
      calc
        ∫ ω, Real.exp (θ * ∑ k ∈ Finset.range (m + 1), Y k ω) ∂μ
          = ∫ ω, (f * g) ω ∂μ := by rw [hfg_eq]
        _ = ∫ ω, μ[f * g | 𝒢 m] ω ∂μ := (integral_condExp (𝒢.le m)).symm
        _ ≤ ∫ ω, f ω * Real.exp (θ ^ 2 * (r m / 2) ^ 2) ∂μ :=
            integral_mono_ae integrable_condExp (hf_int.mul_const _) hce_le
        _ = (∫ ω, f ω ∂μ) * Real.exp (θ ^ 2 * (r m / 2) ^ 2) := integral_mul_const _ _
        _ ≤ Real.exp (θ ^ 2 * ∑ k ∈ Finset.range m, (r k / 2) ^ 2) *
              Real.exp (θ ^ 2 * (r m / 2) ^ 2) :=
            mul_le_mul_of_nonneg_right (ihm (Nat.le_of_succ_le hm)) (Real.exp_nonneg _)
        _ = Real.exp (θ ^ 2 * ∑ k ∈ Finset.range (m + 1), (r k / 2) ^ 2) := by
            rw [← Real.exp_add, Finset.sum_range_succ, mul_add]
  have hS_meas : Measurable (fun ω ↦ ∑ k ∈ Finset.range n, Y k ω) := by
    refine Finset.measurable_sum (Finset.range n) fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    exact (hmeas k hk).mono (𝒢.le (k + 1)) le_rfl
  obtain ⟨B_S, _, hBS⟩ := hsum_bound n hbound
  have hint : Integrable (fun ω ↦ Real.exp (θ * ∑ k ∈ Finset.range n, Y k ω)) μ := by
    refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_const.mul hS_meas)).aestronglyMeasurable
      (Real.exp (θ * B_S)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hBS ω)) hθ
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    hint (Real.exp (θ * s))
  have hsub : {ω | s ≤ ∑ k ∈ Finset.range n, Y k ω} ⊆
      {ω | Real.exp (θ * s) ≤ Real.exp (θ * ∑ k ∈ Finset.range n, Y k ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ)
  have hmgf_bound : ∫ ω, Real.exp (θ * ∑ k ∈ Finset.range n, Y k ω) ∂μ ≤ Real.exp (θ ^ 2 * V) := by
    refine (hmgf_prod n le_rfl).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_left hV_ge (sq_nonneg θ)
  have hprod : Real.exp (θ * s) * μ.real {ω | s ≤ ∑ k ∈ Finset.range n, Y k ω} ≤
      Real.exp (θ ^ 2 * V) := by
    calc
      Real.exp (θ * s) * μ.real {ω | s ≤ ∑ k ∈ Finset.range n, Y k ω}
        ≤ Real.exp (θ * s) *
            μ.real {ω | Real.exp (θ * s) ≤ Real.exp (θ * ∑ k ∈ Finset.range n, Y k ω)} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)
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

end ConditionalHelpers

section ConstCondExpKernel

/-- Any bounded `m`-measurable function `X : Ω → ℝ` is almost surely constant equal to `X ω₀`
under `condExpKernel μ m ω₀` for `μ.trim hm`-almost every `ω₀`. -/
lemma ae_eq_const_condExpKernel {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {X : Ω → ℝ} (hX : Measurable[m] X)
    {B : ℝ} (hB : ∀ ω, |X ω| ≤ B) :
    ∀ᵐ ω₀ ∂(μ.trim hm), ∀ᵐ ω ∂(condExpKernel μ m ω₀), X ω = X ω₀ := by
  have hX_meas : Measurable[mΩ] X := hX.mono hm le_rfl
  have hint1 : Integrable X μ :=
    Integrable.of_bound hX_meas.aestronglyMeasurable (max B 0)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact (hB ω).trans (le_max_left _ _))
  have hint2 : Integrable (fun ω ↦ X ω ^ 2) μ :=
    Integrable.of_bound (hX_meas.pow_const 2).aestronglyMeasurable ((max B 0) ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hB ω).trans (le_max_left _ _)) 2)
  have hce1 : μ[X | m] =ᵐ[μ] X :=
    (condExp_of_stronglyMeasurable hm hX.stronglyMeasurable hint1).eventuallyEq
  have hce2 : μ[fun ω ↦ X ω ^ 2 | m] =ᵐ[μ] fun ω ↦ X ω ^ 2 :=
    (condExp_of_stronglyMeasurable hm (hX.pow_const 2).stronglyMeasurable hint2).eventuallyEq
  have hk1 := condExp_ae_eq_integral_condExpKernel hm hint1
  have hk2 := condExp_ae_eq_integral_condExpKernel hm hint2
  have hae_mu : ∀ᵐ ω₀ ∂μ, ∀ᵐ ω ∂(condExpKernel μ m ω₀), X ω = X ω₀ := by
    filter_upwards [hce1, hce2, hk1, hk2] with ω₀ h1 h2 h3 h4
    set ν := condExpKernel μ m ω₀
    have hint1_ν : Integrable X ν :=
      Integrable.of_bound hX_meas.aestronglyMeasurable (max B 0)
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact (hB ω).trans (le_max_left _ _))
    have hint2_ν : Integrable (fun ω ↦ X ω ^ 2) ν :=
      Integrable.of_bound (hX_meas.pow_const 2).aestronglyMeasurable ((max B 0) ^ 2)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hB ω).trans (le_max_left _ _)) 2)
    have hfun : (fun ω ↦ (X ω - X ω₀) ^ 2) =
        ((fun ω ↦ X ω ^ 2) - (fun ω ↦ 2 * X ω₀ * X ω)) + (fun _ ↦ X ω₀ ^ 2) := by
      ext ω; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have hint_diff : Integrable (fun ω ↦ (X ω - X ω₀) ^ 2) ν := by
      rw [hfun]
      exact (hint2_ν.sub (hint1_ν.const_mul (2 * X ω₀))).add (integrable_const _)
    have hzero : ∫ ω, (X ω - X ω₀) ^ 2 ∂ν = 0 := by
      rw [hfun]
      refine (integral_add (hint2_ν.sub (hint1_ν.const_mul (2 * X ω₀)))
        (integrable_const _)).trans ?_
      simp only [Pi.sub_apply]
      rw [integral_sub hint2_ν (hint1_ν.const_mul (2 * X ω₀)), integral_const_mul,
        integral_const, probReal_univ, one_smul, ← h4, h2, ← h3, h1]
      ring
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hint_diff).mp hzero
    filter_upwards [hae0] with ω hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  have hmeas_set : MeasurableSet[m] {ω₀ | ∀ᵐ ω ∂(condExpKernel μ m ω₀), X ω = X ω₀} := by
    have heq : {ω₀ | ∀ᵐ ω ∂(condExpKernel μ m ω₀), X ω = X ω₀} =
        {ω₀ | ∫ ω, (X ω - X ω₀) ^ 2 ∂(condExpKernel μ m ω₀) = 0} := by
      ext ω₀
      simp only [Set.mem_ofPred_eq]
      set ν := condExpKernel μ m ω₀
      have hint_diff : Integrable (fun ω ↦ (X ω - X ω₀) ^ 2) ν :=
        Integrable.of_bound ((hX_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
          ((max B 0 + |X ω₀|) ^ 2)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            linarith [abs_sub (X ω) (X ω₀), hB ω, le_max_left B 0])
      constructor
      · intro h
        have hzero_ae : (fun ω ↦ (X ω - X ω₀) ^ 2) =ᵐ[ν] 0 :=
          h.mono fun ω hω ↦ by simp [hω]
        rw [integral_congr_ae hzero_ae]
        exact integral_zero _ _
      · intro h
        have hae0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hint_diff).mp h
        exact hae0.mono fun ω hω ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
    rw [heq]
    have hsm : StronglyMeasurable[m] (fun ω₀ ↦ ∫ ω, (X ω - X ω₀) ^ 2 ∂(condExpKernel μ m ω₀)) := by
      have : (fun ω₀ ↦ ∫ ω, (X ω - X ω₀) ^ 2 ∂(condExpKernel μ m ω₀)) =
          ((fun ω₀ ↦ ∫ ω, X ω ^ 2 ∂(condExpKernel μ m ω₀)) -
            (fun ω₀ ↦ 2 * X ω₀ * ∫ ω, X ω ∂(condExpKernel μ m ω₀))) +
            (fun ω₀ ↦ X ω₀ ^ 2) := by
        ext ω₀
        simp only [Pi.add_apply, Pi.sub_apply]
        set ν := condExpKernel μ m ω₀
        have hint1_ν : Integrable X ν :=
          Integrable.of_bound hX_meas.aestronglyMeasurable (max B 0)
            (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact (hB ω).trans (le_max_left _ _))
        have hint2_ν : Integrable (fun ω ↦ X ω ^ 2) ν :=
          Integrable.of_bound (hX_meas.pow_const 2).aestronglyMeasurable ((max B 0) ^ 2)
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) ((hB ω).trans (le_max_left _ _)) 2)
        have hfun : (fun ω ↦ (X ω - X ω₀) ^ 2) =
            ((fun ω ↦ X ω ^ 2) - (fun ω ↦ 2 * X ω₀ * X ω)) + (fun _ ↦ X ω₀ ^ 2) := by
          ext ω; simp only [Pi.add_apply, Pi.sub_apply]; ring
        rw [hfun]
        refine (integral_add (hint2_ν.sub (hint1_ν.const_mul (2 * X ω₀)))
          (integrable_const _)).trans ?_
        simp only [Pi.sub_apply]
        rw [integral_sub hint2_ν (hint1_ν.const_mul (2 * X ω₀)), integral_const_mul,
          integral_const, probReal_univ, one_smul]
      rw [this]
      exact (((hX_meas.pow_const 2).stronglyMeasurable.integral_condExpKernel).sub
        ((stronglyMeasurable_const.mul hX.stronglyMeasurable).mul
          (hX_meas.stronglyMeasurable.integral_condExpKernel))).add
        (hX.pow_const 2).stronglyMeasurable
    exact (measurableSet_singleton (0 : ℝ)).preimage hsm.measurable
  have hcompl_eq :
      {ω₀ | ¬ ∀ᵐ ω ∂(condExpKernel μ m ω₀), X ω = X ω₀} =
        {ω₀ | ∀ᵐ ω ∂(condExpKernel μ m ω₀), X ω = X ω₀}ᶜ := rfl
  rw [ae_iff, hcompl_eq, trim_measurableSet_eq hm hmeas_set.compl, ← hcompl_eq, ← ae_iff]
  exact hae_mu

end ConstCondExpKernel

section ZeroAttackLowerBound

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {d : ℕ}

omit [StandardBorelSpace Ω] in
/-- Tail bound for a scalar sub-Gaussian variable `U` with `IsSubgaussian U ν` and
`psi2Norm U ν ≤ σ_w`: `ν.real {ω | s ≤ |U ω|} ≤ 2 * exp(-s^2 / (2 * σ_w)^2)`. -/
private lemma subgaussian_abs_ge_le_two_sigma {ν : Measure Ω} [IsProbabilityMeasure ν]
    {U : Ω → ℝ} (hU : IsSubgaussian U ν) {σ_w s : ℝ} (hσ : 0 < σ_w)
    (hpsi : psi2Norm U ν ≤ σ_w) (hs : 0 < s) :
    ν.real {ω | s ≤ |U ω|} ≤ 2 * Real.exp (-s ^ 2 / (2 * σ_w) ^ 2) := by
  have hc : 2 * σ_w ∈ SubgaussianSet U ν :=
    mem_subgaussianSet_of_gt hU (by linarith)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    hc.2.2.1 (Real.exp ((s / (2 * σ_w)) ^ 2))
  have hsub : {ω | s ≤ |U ω|} ⊆
      {ω | Real.exp ((s / (2 * σ_w)) ^ 2) ≤ Real.exp ((U ω / (2 * σ_w)) ^ 2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    apply Real.exp_le_exp.mpr
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_right
      (sq_le_sq.mpr (by rw [abs_of_pos hs]; exact hω)) (sq_nonneg _)
  have hprod : Real.exp ((s / (2 * σ_w)) ^ 2) * ν.real {ω | s ≤ |U ω|} ≤ 2 := by
    calc
      Real.exp ((s / (2 * σ_w)) ^ 2) * ν.real {ω | s ≤ |U ω|}
        ≤ Real.exp ((s / (2 * σ_w)) ^ 2) *
            ν.real {ω | Real.exp ((s / (2 * σ_w)) ^ 2) ≤ Real.exp ((U ω / (2 * σ_w)) ^ 2)} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)
      _ ≤ ∫ ω, Real.exp ((U ω / (2 * σ_w)) ^ 2) ∂ν := hmarkov
      _ ≤ 2 := hc.2.2.2
  calc
    ν.real {ω | s ≤ |U ω|}
      = Real.exp (-(s / (2 * σ_w)) ^ 2) *
          (Real.exp ((s / (2 * σ_w)) ^ 2) * ν.real {ω | s ≤ |U ω|}) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(s / (2 * σ_w)) ^ 2) * 2 := by gcongr
    _ = 2 * Real.exp (-s ^ 2 / (2 * σ_w) ^ 2) := by
        rw [mul_comm]; congr 1; rw [div_pow, neg_div]

omit [StandardBorelSpace Ω] in
/-- Single-step conditional lower bound on `𝔼[min(|⟪y, a + W⟫|, M) · 𝟏_{W ≠ 0}]` under
Assumptions 2, 3, and 4 using rational truncation at `M = 70000 σ_w^3 / (p^3 λ^2)`. -/
lemma cond_trunc_abs_inner_ge {ν : Measure Ω} [IsProbabilityMeasure ν]
    {W : Ω → EuclideanSpace ℝ (Fin d)} (hW_meas : Measurable W)
    {p σ_w lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hσ : 0 < σ_w) (hlam : 0 < lam)
    (hp_null : ν.real {ω | W ω = 0} = 1 - p)
    (hW_subg : IsSubgaussianVec W ν) (hW_norm : vecPsi2Norm W ν ≤ σ_w)
    (a y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hnd_a : p * lam ^ 2 * ‖y‖ ^ 2 ≤ ∫ ω in {ω | W ω ≠ 0}, (inner ℝ y (a + W ω)) ^ 2 ∂ν)
    (hnd_0 : p * lam ^ 2 * ‖y‖ ^ 2 ≤ ∫ ω in {ω | W ω ≠ 0}, (inner ℝ y (0 + W ω)) ^ 2 ∂ν) :
    let M : ℝ := 70000 * σ_w ^ 3 / (p ^ 3 * lam ^ 2)
    p ^ 4 * lam ^ 4 / (140000 * σ_w ^ 3) ≤
      ∫ ω, min |inner ℝ y (a + W ω)| M *
        ({ω | W ω ≠ 0}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂ν := by
  intro M
  have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
  have hE0_meas : MeasurableSet {ω | W ω = 0} :=
    (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).preimage hW_meas
  have hE_meas : MeasurableSet {ω | W ω ≠ 0} := hE0_meas.compl
  have hprob_E : ν.real {ω | W ω ≠ 0} = p := by
    have hcs := measureReal_add_measureReal_compl (μ := ν) hE0_meas
    have hcompl : {ω | W ω = 0}ᶜ = {ω | W ω ≠ 0} := by ext ω; simp
    rw [probReal_univ, hp_null, hcompl] at hcs
    linarith
  have hproj_subg : IsSubgaussian (fun ω ↦ inner ℝ y (W ω)) ν := by
    have heq : (fun ω ↦ inner ℝ y (W ω)) = fun ω ↦ inner ℝ (W ω) y := by
      ext ω; exact real_inner_comm _ _
    rw [heq]; exact hW_subg y
  have hproj_psi2 : psi2Norm (fun ω ↦ inner ℝ y (W ω)) ν ≤ σ_w := by
    have heq : (fun ω ↦ inner ℝ y (W ω)) = fun ω ↦ inner ℝ (W ω) y := by
      ext ω; exact real_inner_comm _ _
    rw [heq]; exact (psi2Norm_inner_le_vecPsi2Norm hW_subg hy_norm.le).trans hW_norm
  have hmom2 := integral_abs_pow_le hproj_subg (p := 2) (by decide)
  have hmom4 := integral_abs_pow_le hproj_subg (p := 4) (by decide)
  have hsq_le_18 : ∫ ω, (inner ℝ y (W ω)) ^ 2 ∂ν ≤ 18 * σ_w ^ 2 := by
    have heq : (fun ω ↦ (inner ℝ y (W ω)) ^ 2) = fun ω ↦ |inner ℝ y (W ω)| ^ 2 := by
      ext ω; exact (sq_abs _).symm
    rw [heq]
    have hsqrt2 : Real.sqrt (2 : ℕ) ^ 2 = 2 := by norm_num
    calc
      ∫ ω, |inner ℝ y (W ω)| ^ 2 ∂ν
        ≤ (3 * Real.sqrt (2 : ℕ) * psi2Norm (fun ω ↦ inner ℝ y (W ω)) ν) ^ 2 := hmom2.2
      _ ≤ (3 * Real.sqrt (2 : ℕ) * σ_w) ^ 2 := by
          have h3s : 0 ≤ 3 * Real.sqrt (2 : ℕ) :=
            mul_nonneg zero_le_three (Real.sqrt_nonneg _)
          exact pow_le_pow_left₀ (mul_nonneg h3s (psi2Norm_nonneg _ _))
            (mul_le_mul_of_nonneg_left hproj_psi2 h3s) 2
      _ = 9 * (Real.sqrt (2 : ℕ) ^ 2) * σ_w ^ 2 := by ring
      _ = 18 * σ_w ^ 2 := by rw [hsqrt2]; ring
  have hplam2_le : p * lam ^ 2 ≤ 18 * σ_w ^ 2 := by
    rw [hy_norm, one_pow, mul_one] at hnd_0
    have h0_eq : (fun ω ↦ (inner ℝ y (0 + W ω)) ^ 2) = fun ω ↦ (inner ℝ y (W ω)) ^ 2 := by
      ext ω; simp
    rw [h0_eq] at hnd_0
    have hint_sq : Integrable (fun ω ↦ (inner ℝ y (W ω)) ^ 2) ν := by
      convert hmom2.1 using 2 with ω
      exact (sq_abs _).symm
    have hset_le : ∫ ω in {ω | W ω ≠ 0}, (inner ℝ y (W ω)) ^ 2 ∂ν ≤
        ∫ ω, (inner ℝ y (W ω)) ^ 2 ∂ν :=
      setIntegral_le_integral hint_sq (ae_of_all _ fun ω ↦ sq_nonneg (inner ℝ y (W ω)))
    linarith
  have hM_pos : 0 < M := by simp only [M]; positivity
  have hM_ge : 3888 * (σ_w / p) ≤ M := by
    have hp2_le_p : p ^ 2 ≤ p := by nlinarith
    have h70 : 0 ≤ 70000 * σ_w ^ 3 := by positivity
    have h1 : p * lam ^ 2 * (3888 * (σ_w / p)) ≤ 70000 * σ_w ^ 3 / p ^ 2 := by
      have : p * lam ^ 2 * (3888 * (σ_w / p)) = 3888 * (p * lam ^ 2) * σ_w / p := by
        field_simp [hp0.ne']
      rw [this]
      have hnum : 3888 * (p * lam ^ 2) * σ_w ≤ 70000 * σ_w ^ 3 := by nlinarith [sq_nonneg σ_w]
      calc
        3888 * (p * lam ^ 2) * σ_w / p ≤ (70000 * σ_w ^ 3) / p :=
          div_le_div_of_nonneg_right hnum hp0.le
        _ ≤ 70000 * σ_w ^ 3 / p ^ 2 := by
          rw [div_le_div_iff₀ hp0 (sq_pos_of_pos hp0)]
          nlinarith
    rw [show M = (70000 * σ_w ^ 3 / p ^ 2) / (p * lam ^ 2) by
      simp only [M]; field_simp [hp0.ne', hlam.ne']]
    rw [le_div_iff₀ (mul_pos hp0 (sq_pos_of_pos hlam))]
    linarith
  let Z : Ω → ℝ := fun ω ↦ min |inner ℝ y (a + W ω)| M *
    ({ω | W ω ≠ 0}.indicator (fun _ ↦ (1 : ℝ)) ω)
  have hZ_meas : Measurable Z := by
    have h1 : Measurable (fun ω ↦ |inner ℝ y (a + W ω)|) :=
      continuous_abs.measurable.comp
        ((continuous_const (y := y)).inner continuous_id |>.measurable.comp
          (measurable_const.add hW_meas))
    exact (h1.min measurable_const).mul (measurable_const.indicator hE_meas)
  have hZ_nonneg : ∀ ω, 0 ≤ Z ω := by
    intro ω
    simp only [Z, Set.indicator_apply]
    split_ifs
    · exact mul_nonneg (le_min (abs_nonneg _) hM_pos.le) zero_le_one
    · simp
  have hZ_int : Integrable Z ν := by
    refine Integrable.of_bound hZ_meas.aestronglyMeasurable M (ae_of_all (μ := ν) fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hZ_nonneg ω)]
    simp only [Z, Set.indicator_apply]
    split_ifs
    · simp
    · linarith
  by_cases ha_large : 24 * σ_w / p ≤ |inner ℝ y a|
  · -- Case 1: large mean `|⟪y, a⟫| ≥ 24 σ_w / p`
    let B_set : Set Ω := {ω | 12 * σ_w / p ≤ |inner ℝ y (W ω)|}
    let G_set : Set Ω := {ω | W ω ≠ 0} \ B_set
    have hB_meas : MeasurableSet B_set := by
      dsimp only [B_set]
      exact measurableSet_Ici.preimage
        ((Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).measurable.comp hW_meas).norm
    have hG_meas : MeasurableSet G_set := hE_meas.diff hB_meas
    have hB_prob : ν.real B_set ≤ p / 2 := by
      have ht_pos : 0 < 12 * σ_w / p := by positivity
      have hhoeff := subgaussian_abs_ge_le_two_sigma hproj_subg hσ hproj_psi2 ht_pos
      have hdiv : -(12 * σ_w / p) ^ 2 / (2 * σ_w) ^ 2 = -36 / p ^ 2 := by
        field_simp [hσ.ne', hp0.ne']
        ring
      rw [hdiv] at hhoeff
      have hexp_bound : 2 * Real.exp (-36 / p ^ 2) ≤ p / 2 := by
        have h1 : 4 / p ≤ Real.exp (36 / p ^ 2) := by
          have hadd := Real.add_one_le_exp (36 / p ^ 2)
          have hp2_lt : p ^ 2 < p := by nlinarith
          have h4 : 4 / p < 36 / p ^ 2 := by
            rw [div_lt_div_iff₀ hp0 (sq_pos_of_pos hp0)]
            nlinarith
          linarith
        rw [show -36 / p ^ 2 = -(36 / p ^ 2) by ring, Real.exp_neg]
        calc
          2 * (Real.exp (36 / p ^ 2))⁻¹ ≤ 2 * (4 / p)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) zero_le_two
          _ = p / 2 := by field_simp [hp0.ne']; ring
      exact hhoeff.trans hexp_bound
    have hG_prob : p / 2 ≤ ν.real G_set := by
      have hunion : {ω | W ω ≠ 0} ⊆ G_set ∪ B_set := fun ω hω ↦ by
        by_cases hB : ω ∈ B_set
        · exact Or.inr hB
        · exact Or.inl ⟨hω, hB⟩
      have hsub_le := measureReal_mono (μ := ν) hunion
      have hunion_le := measureReal_union_le (μ := ν) G_set B_set
      linarith
    have hZ_on_G : ∀ ω ∈ G_set, 12 * σ_w / p ≤ Z ω := by
      intro ω ⟨hE, hnotB⟩
      simp only [B_set, Set.mem_ofPred_eq, not_le] at hnotB
      simp only [Z, Set.indicator_of_mem hE, mul_one, le_min_iff]
      refine ⟨?_, ?_⟩
      · have hrev : |inner ℝ y a| - |inner ℝ y (W ω)| ≤ |inner ℝ y (a + W ω)| := by
          rw [inner_add_right]
          exact abs_sub_abs_le_abs_add _ _
        have h12 : 24 * σ_w / p - 12 * σ_w / p = 12 * σ_w / p := by ring
        linarith only [ha_large, hnotB, hrev, h12]
      · have : 12 * σ_w / p ≤ 3888 * (σ_w / p) := by
          have : 0 ≤ σ_w / p := by positivity
          linarith [show 12 * σ_w / p = 12 * (σ_w / p) by ring]
        linarith
    have hint_G : 6 * σ_w ≤ ∫ ω, Z ω ∂ν := by
      have hset_le : ∫ ω in G_set, Z ω ∂ν ≤ ∫ ω, Z ω ∂ν :=
        setIntegral_le_integral hZ_int (ae_of_all _ hZ_nonneg)
      have hconst_le : ∫ _ in G_set, (12 * σ_w / p) ∂ν ≤ ∫ ω in G_set, Z ω ∂ν :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν G_set))
          hZ_int.integrableOn hG_meas hZ_on_G
      rw [setIntegral_const, smul_eq_mul] at hconst_le
      have heq6 : (p / 2) * (12 * σ_w / p) = 6 * σ_w := by field_simp [hp0.ne']; ring
      have hprod : 6 * σ_w ≤ ν.real G_set * (12 * σ_w / p) := by
        rw [← heq6]
        exact mul_le_mul_of_nonneg_right hG_prob (by positivity)
      linarith
    have hgoal_le : p ^ 4 * lam ^ 4 / (140000 * σ_w ^ 3) ≤ 6 * σ_w := by
      rw [div_le_iff₀ (by positivity)]
      have hp2 : p ^ 2 ≤ 1 := by nlinarith
      have hplam4 : p ^ 2 * lam ^ 4 ≤ 324 * σ_w ^ 4 := by
        calc
          p ^ 2 * lam ^ 4 = (p * lam ^ 2) ^ 2 := by ring
          _ ≤ (18 * σ_w ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hplam2_le 2
          _ = 324 * σ_w ^ 4 := by ring
      have hp4lam4 : p ^ 4 * lam ^ 4 ≤ 324 * σ_w ^ 4 := by
        calc
          p ^ 4 * lam ^ 4 = p ^ 2 * (p ^ 2 * lam ^ 4) := by ring
          _ ≤ 1 * (324 * σ_w ^ 4) := mul_le_mul hp2 hplam4 (by positivity) zero_le_one
          _ = 324 * σ_w ^ 4 := one_mul _
      have hσ4 : 324 * σ_w ^ 4 ≤ 6 * σ_w * (140000 * σ_w ^ 3) := by
        have : 6 * σ_w * (140000 * σ_w ^ 3) = 840000 * σ_w ^ 4 := by ring
        rw [this]
        linarith only [pow_nonneg hσ.le 4]
      linarith only [hp4lam4, hσ4]
    linarith
  · -- Case 2: moderate mean `|⟪y, a⟫| < 24 σ_w / p`
    push Not at ha_large
    let U : Ω → ℝ := fun ω ↦ inner ℝ y (a + W ω)
    have hU_meas : Measurable U :=
      (continuous_const.inner continuous_id).measurable.comp (measurable_const.add hW_meas)
    have hU_abs_le : ∀ ω, |U ω| ≤ 24 * σ_w / p + |inner ℝ y (W ω)| := by
      intro ω
      simp only [U, inner_add_right]
      exact (abs_add_le _ _).trans (add_le_add_left ha_large.le _)
    have hU4_pt : ∀ ω, U ω ^ 4 ≤ 8 * ((24 * σ_w / p) ^ 4 + |inner ℝ y (W ω)| ^ 4) := by
      intro ω
      have habs : U ω ^ 4 = |U ω| ^ 4 := by
        have h1 : U ω ^ 4 = (U ω ^ 2) ^ 2 := by ring
        have h2 : |U ω| ^ 4 = (|U ω| ^ 2) ^ 2 := by ring
        rw [h1, h2, sq_abs]
      rw [habs]
      have h1 : |U ω| ≤ 24 * σ_w / p + |inner ℝ y (W ω)| := hU_abs_le ω
      have hpow : |U ω| ^ 4 ≤ (24 * σ_w / p + |inner ℝ y (W ω)|) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 4
      have h8 : (24 * σ_w / p + |inner ℝ y (W ω)|) ^ 4 ≤
          8 * ((24 * σ_w / p) ^ 4 + |inner ℝ y (W ω)| ^ 4) := by
        set u := 24 * σ_w / p
        set v := |inner ℝ y (W ω)|
        have hid1 : (u + v) ^ 2 + (u - v) ^ 2 = 2 * (u ^ 2 + v ^ 2) := by ring
        have hsq1 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by linarith only [sq_nonneg (u - v), hid1]
        have hid2 : (u ^ 2 + v ^ 2) ^ 2 + (u ^ 2 - v ^ 2) ^ 2 = 2 * (u ^ 4 + v ^ 4) := by ring
        have hsq2 : (u ^ 2 + v ^ 2) ^ 2 ≤ 2 * (u ^ 4 + v ^ 4) := by
          linarith only [sq_nonneg (u ^ 2 - v ^ 2), hid2]
        calc
          (u + v) ^ 4 = ((u + v) ^ 2) ^ 2 := by ring
          _ ≤ (2 * (u ^ 2 + v ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq1 2
          _ = 4 * (u ^ 2 + v ^ 2) ^ 2 := by ring
          _ ≤ 4 * (2 * (u ^ 4 + v ^ 4)) := by linarith only [hsq2]
          _ = 8 * (u ^ 4 + v ^ 4) := by ring
      linarith only [hpow, h8]
    have hU4_int : Integrable (fun ω ↦ U ω ^ 4) ν := by
      refine ((integrable_const ((24 * σ_w / p) ^ 4)).add hmom4.1).const_mul 8 |>.mono'
        (hU_meas.pow_const 4).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact hU4_pt ω
    have hU2_int : Integrable (fun ω ↦ U ω ^ 2) ν := by
      refine ((integrable_const (1 : ℝ)).add hU4_int).mono'
        (hU_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (U ω), sq_nonneg (U ω ^ 2 - 1)]
    have hU4_bound : ∫ ω, U ω ^ 4 ∂ν ≤ 2664576 * σ_w ^ 4 / p ^ 4 := by
      have hmom4_le : ∫ ω, |inner ℝ y (W ω)| ^ 4 ∂ν ≤ 1296 * σ_w ^ 4 := by
        have hsqrt4 : Real.sqrt (4 : ℕ) = 2 := by
          rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        have h4 := hmom4.2
        rw [hsqrt4] at h4
        calc
          ∫ ω, |inner ℝ y (W ω)| ^ 4 ∂ν
            ≤ (3 * 2 * psi2Norm (fun ω ↦ inner ℝ y (W ω)) ν) ^ 4 := h4
          _ ≤ (3 * 2 * σ_w) ^ 4 :=
              pow_le_pow_left₀ (mul_nonneg (by norm_num) (psi2Norm_nonneg _ _))
                (mul_le_mul_of_nonneg_left hproj_psi2 (by norm_num)) 4
          _ = 1296 * σ_w ^ 4 := by ring
      have hp4_le : 1296 * σ_w ^ 4 ≤ 1296 * σ_w ^ 4 / p ^ 4 := by
        calc
          1296 * σ_w ^ 4 = (1296 * σ_w ^ 4) / 1 := (div_one _).symm
          _ ≤ (1296 * σ_w ^ 4) / p ^ 4 :=
              div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg hσ.le 4))
                (pow_pos hp0 4) (pow_le_one₀ hp0.le hp1.le)
      calc
        ∫ ω, U ω ^ 4 ∂ν
          ≤ ∫ ω, 8 * ((24 * σ_w / p) ^ 4 + |inner ℝ y (W ω)| ^ 4) ∂ν :=
            integral_mono hU4_int
              (((integrable_const _).add hmom4.1).const_mul 8) hU4_pt
        _ = 8 * ((24 * σ_w / p) ^ 4 + ∫ ω, |inner ℝ y (W ω)| ^ 4 ∂ν) := by
            rw [integral_const_mul,
              integral_add (integrable_const _) hmom4.1, integral_const, probReal_univ, one_smul]
        _ ≤ 8 * ((24 * σ_w / p) ^ 4 + 1296 * σ_w ^ 4 / p ^ 4) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl (hmom4_le.trans hp4_le)) (by norm_num)
        _ = 2664576 * σ_w ^ 4 / p ^ 4 := by ring
    let H_set : Set Ω := {ω | M < |U ω|}
    have hH_meas : MeasurableSet H_set := measurableSet_Ioi.preimage hU_meas.norm
    have htail_sq : ∫ ω in H_set, U ω ^ 2 ∂ν ≤ p * lam ^ 2 / 2 := by
      have hpt_H : ∀ ω ∈ H_set, U ω ^ 2 ≤ U ω ^ 4 / M ^ 2 := by
        intro ω hω
        simp only [H_set, Set.mem_ofPred_eq] at hω
        rw [le_div_iff₀ (sq_pos_of_pos hM_pos)]
        have hsq_M : M ^ 2 ≤ U ω ^ 2 := by
          calc
            M ^ 2 = M * M := sq M
            _ ≤ |U ω| * |U ω| := mul_le_mul hω.le hω.le hM_pos.le (abs_nonneg _)
            _ = |U ω| ^ 2 := (sq |U ω|).symm
            _ = U ω ^ 2 := sq_abs (U ω)
        have h4 : U ω ^ 4 = U ω ^ 2 * U ω ^ 2 := by ring
        rw [h4]
        exact mul_le_mul_of_nonneg_left hsq_M (sq_nonneg _)
      have hint_set : ∫ ω in H_set, U ω ^ 4 / M ^ 2 ∂ν ≤ ∫ ω, U ω ^ 4 / M ^ 2 ∂ν :=
        setIntegral_le_integral (hU4_int.div_const _) (ae_of_all _ fun _ ↦ by positivity)
      calc
        ∫ ω in H_set, U ω ^ 2 ∂ν
          ≤ ∫ ω in H_set, U ω ^ 4 / M ^ 2 ∂ν :=
            setIntegral_mono_on hU2_int.integrableOn (hU4_int.div_const _).integrableOn
              hH_meas hpt_H
        _ ≤ ∫ ω, U ω ^ 4 / M ^ 2 ∂ν := hint_set
        _ = (∫ ω, U ω ^ 4 ∂ν) / M ^ 2 := integral_div _ _
        _ ≤ (2664576 * σ_w ^ 4 / p ^ 4) / M ^ 2 :=
            div_le_div_of_nonneg_right hU4_bound (sq_nonneg _)
        _ ≤ p * lam ^ 2 / 2 := by
            have hident : (2664576 * σ_w ^ 4 / p ^ 4) / M ^ 2 =
                (2664576 / 4900000000) * (p * lam ^ 2 / σ_w ^ 2) * (p * lam ^ 2) := by
              simp only [M]
              field_simp [hp0.ne', hlam.ne', hσ.ne']
              ring
            rw [hident]
            have hratio : p * lam ^ 2 / σ_w ^ 2 ≤ 18 := by
              rw [div_le_iff₀ (sq_pos_of_pos hσ)]
              exact hplam2_le
            have hpl_nonneg : 0 ≤ p * lam ^ 2 := by positivity
            nlinarith only [hratio, hpl_nonneg]
    have hmain_sq : p * lam ^ 2 / 2 ≤ ∫ ω in {ω | W ω ≠ 0} \ H_set, U ω ^ 2 ∂ν := by
      have hunion_eq : {ω | W ω ≠ 0} = ({ω | W ω ≠ 0} \ H_set) ∪ ({ω | W ω ≠ 0} ∩ H_set) :=
        (Set.sdiff_union_inter _ _).symm
      have hdisj : Disjoint ({ω | W ω ≠ 0} \ H_set) ({ω | W ω ≠ 0} ∩ H_set) :=
        disjoint_sdiff_self_left.mono_right Set.inter_subset_right
      have hsplit : ∫ ω in {ω | W ω ≠ 0}, U ω ^ 2 ∂ν =
          (∫ ω in {ω | W ω ≠ 0} \ H_set, U ω ^ 2 ∂ν) +
            (∫ ω in {ω | W ω ≠ 0} ∩ H_set, U ω ^ 2 ∂ν) := by
        conv_lhs => rw [hunion_eq]
        exact setIntegral_union hdisj (hE_meas.inter hH_meas)
          (hU2_int.integrableOn.mono_set Set.sdiff_subset)
          (hU2_int.integrableOn.mono_set Set.inter_subset_left)
      have hinter_le : ∫ ω in {ω | W ω ≠ 0} ∩ H_set, U ω ^ 2 ∂ν ≤ ∫ ω in H_set, U ω ^ 2 ∂ν :=
        setIntegral_mono_set hU2_int.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
          Set.inter_subset_right.eventuallySubset
      rw [hy_norm, one_pow, mul_one] at hnd_a
      linarith
    have hMZ_ge : ∫ ω in {ω | W ω ≠ 0} \ H_set, U ω ^ 2 ∂ν ≤ M * ∫ ω, Z ω ∂ν := by
      have hpt_Z : ∀ ω ∈ {ω | W ω ≠ 0} \ H_set, U ω ^ 2 ≤ M * Z ω := by
        intro ω ⟨hE, hnotH⟩
        simp only [H_set, Set.mem_ofPred_eq, not_lt] at hnotH
        have hmin : min |inner ℝ y (a + W ω)| M = |U ω| := min_eq_left hnotH
        simp only [Z, Set.indicator_of_mem hE, mul_one, hmin]
        calc
          U ω ^ 2 = |U ω| * |U ω| := by rw [← sq_abs, sq]
          _ ≤ M * |U ω| := mul_le_mul_of_nonneg_right hnotH (abs_nonneg _)
      calc
        ∫ ω in {ω | W ω ≠ 0} \ H_set, U ω ^ 2 ∂ν
          ≤ ∫ ω in {ω | W ω ≠ 0} \ H_set, M * Z ω ∂ν :=
            setIntegral_mono_on hU2_int.integrableOn (hZ_int.const_mul M).integrableOn
              (hE_meas.diff hH_meas) hpt_Z
        _ = M * ∫ ω in {ω | W ω ≠ 0} \ H_set, Z ω ∂ν := integral_const_mul _ _
        _ ≤ M * ∫ ω, Z ω ∂ν :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hZ_int (ae_of_all _ hZ_nonneg)) hM_pos.le
    have hdiv_M : (p * lam ^ 2 / 2) / M ≤ ∫ ω, Z ω ∂ν := by
      rw [div_le_iff₀ hM_pos]
      linarith
    have heq_M : (p * lam ^ 2 / 2) / M = p ^ 4 * lam ^ 4 / (140000 * σ_w ^ 3) := by
      simp only [M]
      field_simp [hp0.ne', hlam.ne', hσ.ne']
      ring
    rwa [heq_M] at hdiv_M

/-- **Lemma 3** (`as245`, `eq. 4and3`): for `T ≥ 4`, `y ∈ 𝕊^{d-1}`, and `i : Fin d`, under
Assumptions 2, 3, and 4, the zero-disturbance sum `∑_{w_t^i = 0} |⟪y, x_t⟫|` satisfies
`ℙ(∑_{w_t^i = 0} |⟪y, x_t⟫| ≤ c_0 T) ≤ exp(-c_1 p^{14} (1 - p)^2 λ^{12} T / σ_w^{12})`. -/
theorem lower_sum_zero_attack_bound (A_star : Matrix (Fin d) (Fin d) ℝ)
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (hw_adapt : ∀ t, Measurable[(canonicalFiltration hx0 hw) (t + 1)] (w t))
    {p σ_w lam : ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hpsi2 : HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w σ_w μ)
    (hp : HasProbabilisticAttack (canonicalFiltration hx0 hw) w p μ)
    (hnd : IsNonDegenerateAttack (canonicalFiltration hx0 hw) w p lam μ)
    (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (i : Fin d) {T : ℕ} (hT : 4 ≤ T) :
    μ.real {ω | ∑ t ∈ (Finset.range T).filter fun t ↦ w t ω i = 0,
      |inner ℝ y (stateSeq A_star x0 w t ω)| ≤
        p ^ 4 * (1 - p) * lam ^ 4 / (1120000 * σ_w ^ 3) * (T : ℝ)} ≤
      Real.exp (-p ^ 14 * (1 - p) ^ 2 * lam ^ 12 /
        (16 * 9800000000 ^ 2 * σ_w ^ 12) * (T : ℝ)) := by
  let ℱ := canonicalFiltration hx0 hw
  let m : ℕ := T / 2
  have hm_ge : (T : ℝ) / 4 ≤ (m : ℝ) := by
    have h1 : T ≤ 2 * m + 1 := by omega
    have h2 : (T : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast h1
    have h4 : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hm_pos : 0 < (m : ℝ) := by
    have : (4 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  let M : ℝ := 70000 * σ_w ^ 3 / (p ^ 3 * lam ^ 2)
  have hM_pos : 0 < M := by
    have := hpsi2.1; have := hp.1; have := hnd.1
    simp only [M]; positivity
  let μ₀ : ℝ := (1 - p) * (p ^ 4 * lam ^ 4 / (140000 * σ_w ^ 3))
  have hμ₀_pos : 0 < μ₀ := by
    have := hpsi2.1; have := hp.1; have := hp.2.1; have := hnd.1
    simp only [μ₀]; positivity
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun k ↦ ℱ (2 * k)
      mono' := fun _ _ hij ↦ ℱ.mono (Nat.mul_le_mul_left 2 hij)
      le' := fun k ↦ ℱ.le (2 * k) }
  let U : ℕ → Ω → ℝ := fun k ω ↦
    min |inner ℝ y (stateSeq A_star x0 w (2 * k + 1) ω)| M *
      ({ω' | w (2 * k + 1) ω' = 0 ∧ w (2 * k) ω' ≠ 0}.indicator (fun _ ↦ (1 : ℝ)) ω)
  have hU_adapt : ∀ k : ℕ, Measurable[𝒢 (k + 1)] (U k) := by
    intro k
    have hx_m : Measurable[ℱ (2 * k + 2)] (stateSeq A_star x0 w (2 * k + 1)) :=
      (stateSeq_measurable A_star hx0 hw (2 * k + 1)).mono
        (ℱ.mono (by omega : 2 * k + 1 ≤ 2 * k + 2)) le_rfl
    have h1 : Measurable[ℱ (2 * k + 2)]
        (fun ω ↦ |inner ℝ y (stateSeq A_star x0 w (2 * k + 1) ω)|) :=
      continuous_abs.measurable.comp
        ((continuous_const (y := y)).inner continuous_id |>.measurable.comp hx_m)
    have hev_m : MeasurableSet[ℱ (2 * k + 2)]
        {ω' | w (2 * k + 1) ω' = 0 ∧ w (2 * k) ω' ≠ 0} :=
      ((measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).preimage
        (hw_adapt (2 * k + 1))).inter
        (ℱ.mono (by omega : 2 * k + 1 ≤ 2 * k + 2) _
          ((measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl.preimage
            (hw_adapt (2 * k))))
    exact (h1.min measurable_const).mul (measurable_const.indicator hev_m)
  have hU_mem : ∀ k ω, U k ω ∈ Set.Icc 0 M := by
    intro k ω
    simp only [U, Set.indicator_apply, Set.mem_Icc]
    split_ifs
    · exact ⟨mul_nonneg (le_min (abs_nonneg _) hM_pos.le) zero_le_one, by simp⟩
    · simp [hM_pos.le]
  let Y : ℕ → Ω → ℝ := fun k ω ↦ μ₀ - U k ω
  have hY_meas : ∀ k < m, Measurable[𝒢 (k + 1)] (Y k) := fun k _ ↦
    measurable_const.sub (hU_adapt k)
  have hY_bound : ∀ k < m, ∃ B : ℝ, ∀ ω, |Y k ω| ≤ B := by
    intro k _
    refine ⟨|μ₀| + M, fun ω ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hU_mem k ω
    rw [abs_le]
    constructor <;> linarith [neg_abs_le μ₀, le_abs_self μ₀]
  have hY_step : ∀ k < m, ∀ᵐ ω₀ ∂(μ.trim (𝒢.le k)),
      ∃ a : ℝ, (∀ ω, Y k ω ∈ Set.Icc a (a + M)) ∧
        ∫ ω, Y k ω ∂(condExpKernel μ (𝒢 k) ω₀) ≤ 0 := by
    intro k _
    let E0 : Set Ω := {ω' | w (2 * k + 1) ω' = 0}
    let E1 : Set Ω := {ω' | w (2 * k) ω' ≠ 0}
    let Zk : Ω → ℝ := fun ω ↦
      min |inner ℝ y (stateSeq A_star x0 w (2 * k + 1) ω)| M *
        (E1.indicator (fun _ ↦ (1 : ℝ)) ω)
    have hZk_adapt : Measurable[ℱ (2 * k + 1)] Zk := by
      have hx_m := stateSeq_measurable A_star hx0 hw (2 * k + 1)
      have h1 : Measurable[ℱ (2 * k + 1)]
          (fun ω ↦ |inner ℝ y (stateSeq A_star x0 w (2 * k + 1) ω)|) :=
        continuous_abs.measurable.comp
          ((continuous_const (y := y)).inner continuous_id |>.measurable.comp hx_m)
      have hE1_m : MeasurableSet[ℱ (2 * k + 1)] E1 :=
        (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl.preimage (hw_adapt (2 * k))
      exact (h1.min measurable_const).mul (measurable_const.indicator hE1_m)
    have hZk_meas : Measurable[mΩ] Zk := hZk_adapt.mono (ℱ.le (2 * k + 1)) le_rfl
    have hE0_meas : MeasurableSet E0 :=
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).preimage (hw (2 * k + 1))
    have hUk_eq : U k = Zk * E0.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp only [U, Zk, E0, E1, Pi.mul_apply, Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases h0 : w (2 * k + 1) ω = 0 <;> by_cases h1 : w (2 * k) ω ≠ 0 <;> simp [h0, h1]
    have hUk_meas : Measurable[mΩ] (U k) := (hU_adapt k).mono (𝒢.le (k + 1)) le_rfl
    have hUk_int : Integrable (U k) μ :=
      Integrable.of_bound hUk_meas.aestronglyMeasurable M
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (hU_mem k ω).1]
          exact (hU_mem k ω).2)
    have hZk_int : Integrable Zk μ :=
      Integrable.of_bound hZk_meas.aestronglyMeasurable M
        (ae_of_all _ fun ω ↦ by
          have h0 : 0 ≤ Zk ω := by
            simp only [Zk, Set.indicator_apply]
            split_ifs
            · exact mul_nonneg (le_min (abs_nonneg _) hM_pos.le) zero_le_one
            · simp
          rw [Real.norm_of_nonneg h0]
          simp only [Zk, Set.indicator_apply]
          split_ifs
          · simp
          · linarith)
    have hpull := condExp_mul_of_stronglyMeasurable_left hZk_adapt.stronglyMeasurable
      (by rwa [← hUk_eq]) ((integrable_const (1 : ℝ)).indicator hE0_meas)
    have hE0_ce : μ⟦E0 | ℱ (2 * k + 1)⟧ =ᵐ[μ] fun _ ↦ 1 - p := by
      filter_upwards [(condExpKernel_ae_eq_condExp (ℱ.le (2 * k + 1)) hE0_meas).symm,
        ae_of_ae_trim (ℱ.le (2 * k + 1)) (hp.2.2 (2 * k + 1))] with ω₀ h1 h2
      rw [h1, h2]
    have hce_step1 : μ[U k | ℱ (2 * k + 1)] =ᵐ[μ] fun ω ↦ (1 - p) * Zk ω := by
      filter_upwards [hpull, hE0_ce] with ω h1 h2
      rw [hUk_eq, h1, Pi.mul_apply, h2, mul_comm]
    have hce_step2 : μ[U k | ℱ (2 * k)] =ᵐ[μ] fun ω ↦ (1 - p) * μ[Zk | ℱ (2 * k)] ω := by
      have htower := condExp_condExp_of_le (μ := μ) (ℱ.mono (Nat.le_succ (2 * k)))
        (ℱ.le (2 * k + 1)) (f := U k)
      have hcongr := condExp_congr_ae (m := ℱ (2 * k)) hce_step1
      have hsmul := condExp_smul (μ := μ) (1 - p) Zk (ℱ (2 * k))
      have hsmul_eq : ((1 - p) • Zk) = fun ω ↦ (1 - p) * Zk ω := rfl
      filter_upwards [htower, hcongr, hsmul] with ω h1 h2 h3
      rw [← h1, h2, ← hsmul_eq, h3, Pi.smul_apply, smul_eq_mul]
    let aFn : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      Matrix.toEuclideanLin A_star (stateSeq A_star x0 w (2 * k) ω)
    have haFn_adapt : Measurable[ℱ (2 * k)] aFn :=
      (Matrix.toEuclideanLin A_star).toContinuousLinearMap.continuous.measurable.comp
        (stateSeq_measurable A_star hx0 hw (2 * k))
    have haFn_const : ∀ᵐ ω₀ ∂(μ.trim (ℱ.le (2 * k))),
        ∀ᵐ ω ∂(condExpKernel μ (ℱ (2 * k)) ω₀), aFn ω = aFn ω₀ := by
      have hcoord : ∀ j : Fin d, ∀ᵐ ω₀ ∂(μ.trim (ℱ.le (2 * k))),
          ∀ᵐ ω ∂(condExpKernel μ (ℱ (2 * k)) ω₀), aFn ω j = aFn ω₀ j := by
        intro j
        let Xj : Ω → ℝ := fun ω ↦ Real.arctan (aFn ω j)
        have hXj_m : Measurable[ℱ (2 * k)] Xj :=
          Real.continuous_arctan.measurable.comp
            (((EuclideanSpace.proj j).continuous.measurable).comp haFn_adapt)
        have hXj_b : ∀ ω, |Xj ω| ≤ Real.pi / 2 := fun ω ↦
          abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan (aFn ω j)],
            (Real.arctan_lt_pi_div_two (aFn ω j)).le⟩
        filter_upwards [ae_eq_const_condExpKernel (ℱ.le (2 * k)) hXj_m hXj_b] with ω₀ hω₀
        filter_upwards [hω₀] with ω hω
        exact Real.arctan_injective hω
      have hcoord' := ae_all_iff.mpr hcoord
      filter_upwards [hcoord'] with ω₀ hω₀
      have hω₀' := ae_all_iff.mpr hω₀
      filter_upwards [hω₀'] with ω hω
      ext j
      exact hω j
    have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
    have hnd_all_x : ∀ᵐ ω₀ ∂(μ.trim (ℱ.le (2 * k))),
        ∀ x : EuclideanSpace ℝ (Fin d),
          p * lam ^ 2 * ‖y‖ ^ 2 ≤
            ∫ ω in {ω | w (2 * k) ω ≠ 0},
              (inner ℝ y (x + w (2 * k) ω)) ^ 2 ∂(condExpKernel μ (ℱ (2 * k)) ω₀) := by
      have hq : ∀ q : ℚ, ∀ᵐ ω₀ ∂(μ.trim (ℱ.le (2 * k))),
          p * lam ^ 2 * ‖y‖ ^ 2 ≤
            ∫ ω in {ω | w (2 * k) ω ≠ 0},
              (inner ℝ y (((q : ℝ) • y) + w (2 * k) ω)) ^ 2 ∂(condExpKernel μ (ℱ (2 * k)) ω₀) :=
        fun q ↦ hnd.2 (2 * k) ((q : ℝ) • y) y
      have hq' := ae_all_iff.mpr hq
      filter_upwards [hq', hpsi2.2.2.2 (2 * k)] with ω₀ hq_ω₀ ⟨hsubg_ω₀, _⟩ x
      set ν := condExpKernel μ (ℱ (2 * k)) ω₀
      let E : Set Ω := {ω | w (2 * k) ω ≠ 0}
      have hproj_s : IsSubgaussian (fun ω ↦ inner ℝ y (w (2 * k) ω)) ν := by
        have heq : (fun ω ↦ inner ℝ y (w (2 * k) ω)) = fun ω ↦ inner ℝ (w (2 * k) ω) y := by
          ext ω; exact real_inner_comm _ _
        rw [heq]; exact hsubg_ω₀ y
      have hmom1 := integral_abs_pow_le hproj_s (p := 1) le_rfl
      have hmom2 := integral_abs_pow_le hproj_s (p := 2) (by decide)
      have hint1 : Integrable (fun ω ↦ inner ℝ y (w (2 * k) ω)) ν := by
        have h1 := hmom1.1
        simp only [pow_one, ← Real.norm_eq_abs] at h1
        exact ⟨hproj_s.aestronglyMeasurable, by simpa [HasFiniteIntegral] using h1.2⟩
      have hint2 : Integrable (fun ω ↦ (inner ℝ y (w (2 * k) ω)) ^ 2) ν := by
        convert hmom2.1 using 2 with ω
        exact (sq_abs _).symm
      let A_c : ℝ := ν.real E
      let B_c : ℝ := 2 * ∫ ω in E, inner ℝ y (w (2 * k) ω) ∂ν
      let C_c : ℝ := ∫ ω in E, (inner ℝ y (w (2 * k) ω)) ^ 2 ∂ν
      have hquad : ∀ v : EuclideanSpace ℝ (Fin d),
          ∫ ω in E, (inner ℝ y (v + w (2 * k) ω)) ^ 2 ∂ν =
            A_c * (inner ℝ y v) ^ 2 + B_c * (inner ℝ y v) + C_c := by
        intro v
        have hpt : (fun ω ↦ (inner ℝ y (v + w (2 * k) ω)) ^ 2) =
            ((fun _ ↦ (inner ℝ y v) ^ 2) +
              (fun ω ↦ (2 * inner ℝ y v) * inner ℝ y (w (2 * k) ω))) +
              (fun ω ↦ (inner ℝ y (w (2 * k) ω)) ^ 2) := by
          ext ω
          simp only [Pi.add_apply, inner_add_right]
          ring
        rw [hpt]
        refine (integral_add ((integrableOn_const (hs := measure_ne_top ν E)).add
          (hint1.integrableOn.const_mul _)) hint2.integrableOn).trans ?_
        have h12 := integral_add (μ := ν.restrict E)
          (integrableOn_const (C := inner ℝ y v ^ 2) (hs := measure_ne_top ν E))
          (hint1.integrableOn.const_mul (2 * inner ℝ y v))
        simp only [Pi.add_apply]
        rw [h12, setIntegral_const, smul_eq_mul, integral_const_mul]
        simp only [A_c, B_c, C_c]
        ring
      have hcont : Continuous (fun r : ℝ ↦ A_c * r ^ 2 + B_c * r + C_c) := by fun_prop
      have h_all_r : ∀ r : ℝ, p * lam ^ 2 * ‖y‖ ^ 2 ≤ A_c * r ^ 2 + B_c * r + C_c := by
        intro r
        refine Rat.denseRange_cast.induction_on r
          (isClosed_le continuous_const hcont) (fun q ↦ ?_)
        have hq_i := hq_ω₀ q
        rw [hquad ((q : ℝ) • y)] at hq_i
        have hinner_q : inner ℝ y ((q : ℝ) • y) = (q : ℝ) := by
          rw [inner_smul_right, real_inner_self_eq_norm_sq, hy_norm, one_pow, mul_one]
        rwa [hinner_q] at hq_i
      rw [hquad x]
      exact h_all_r (inner ℝ y x)
    have hae_Zk_kern : ∀ᵐ ω₀ ∂(μ.trim (ℱ.le (2 * k))),
        p ^ 4 * lam ^ 4 / (140000 * σ_w ^ 3) ≤
          ∫ ω, Zk ω ∂(condExpKernel μ (ℱ (2 * k)) ω₀) := by
      filter_upwards [hp.2.2 (2 * k), hpsi2.2.2.2 (2 * k), haFn_const, hnd_all_x] with
        ω₀ hp_ω₀ ⟨hsubg_ω₀, hnorm_ω₀⟩ ha_ω₀ hnd_ω₀
      set ν := condExpKernel μ (ℱ (2 * k)) ω₀
      have hbase := cond_trunc_abs_inner_ge (hw (2 * k)) hp.1 hp.2.1 hpsi2.1 hnd.1
        hp_ω₀ hsubg_ω₀ hnorm_ω₀ (aFn ω₀) y hy (hnd_ω₀ (aFn ω₀)) (hnd_ω₀ 0)
      let Z_const : Ω → ℝ := fun ω ↦
        min |inner ℝ y (aFn ω₀ + w (2 * k) ω)| M *
          (E1.indicator (fun _ ↦ (1 : ℝ)) ω)
      have hae_eq : Z_const =ᵐ[ν] Zk := by
        filter_upwards [ha_ω₀] with ω hω
        simp only [Z_const, Zk, stateSeq_succ, aFn, hω]
      calc
        p ^ 4 * lam ^ 4 / (140000 * σ_w ^ 3) ≤ ∫ ω, Z_const ω ∂ν := hbase
        _ = ∫ ω, Zk ω ∂ν := integral_congr_ae hae_eq
    have hae_Uk_kern : ∀ᵐ ω₀ ∂(μ.trim (ℱ.le (2 * k))),
        μ₀ ≤ ∫ ω, U k ω ∂(condExpKernel μ (ℱ (2 * k)) ω₀) := by
      have hk_U := condExp_ae_eq_integral_condExpKernel (ℱ.le (2 * k)) hUk_int
      have hk_Z := condExp_ae_eq_integral_condExpKernel (ℱ.le (2 * k)) hZk_int
      have hae_mu : ∀ᵐ ω₀ ∂μ, μ₀ ≤ ∫ ω, U k ω ∂(condExpKernel μ (ℱ (2 * k)) ω₀) := by
        filter_upwards [hk_U, hk_Z, hce_step2, ae_of_ae_trim (ℱ.le (2 * k)) hae_Zk_kern] with
          ω₀ h1 h2 h3 h4
        rw [← h1, h3, h2]
        simp only [μ₀]
        exact mul_le_mul_of_nonneg_left h4 (by linarith [hp.2.1])
      have hmeas_set : MeasurableSet[ℱ (2 * k)]
          {ω₀ | μ₀ ≤ ∫ ω, U k ω ∂(condExpKernel μ (ℱ (2 * k)) ω₀)} :=
        measurableSet_Ici.preimage
          (hUk_meas.stronglyMeasurable.integral_condExpKernel).measurable
      have hcompl_eq :
          {ω₀ | ¬ μ₀ ≤ ∫ ω, U k ω ∂(condExpKernel μ (ℱ (2 * k)) ω₀)} =
            {ω₀ | μ₀ ≤ ∫ ω, U k ω ∂(condExpKernel μ (ℱ (2 * k)) ω₀)}ᶜ := rfl
      rw [ae_iff, hcompl_eq, trim_measurableSet_eq (ℱ.le (2 * k)) hmeas_set.compl,
        ← hcompl_eq, ← ae_iff]
      exact hae_mu
    filter_upwards [hae_Uk_kern] with ω₀ hω₀
    refine ⟨μ₀ - M, fun ω ↦ ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hU_mem k ω
      simp only [Y, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · set ν := condExpKernel μ (𝒢 k) ω₀
      have hUk_int_ν : Integrable (U k) ν :=
        Integrable.of_bound hUk_meas.aestronglyMeasurable M
          (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hU_mem k ω).1]; exact (hU_mem k ω).2)
      simp only [Y]
      rw [integral_sub (integrable_const μ₀) hUk_int_ν, integral_const, probReal_univ, one_smul]
      change μ₀ - ∫ ω, U k ω ∂(condExpKernel μ (ℱ (2 * k)) ω₀) ≤ 0
      linarith
  have hsum_le : ∀ ω, ∑ k ∈ Finset.range m, U k ω ≤
      ∑ t ∈ (Finset.range T).filter fun t ↦ w t ω i = 0,
        |inner ℝ y (stateSeq A_star x0 w t ω)| := by
    intro ω
    have hinj : ∀ k ∈ Finset.range m, 2 * k + 1 ∈ Finset.range T := by
      intro k hk
      rw [Finset.mem_range] at hk ⊢
      omega
    calc
      ∑ k ∈ Finset.range m, U k ω
        ≤ ∑ k ∈ Finset.range m,
            if w (2 * k + 1) ω i = 0 then
              |inner ℝ y (stateSeq A_star x0 w (2 * k + 1) ω)|
            else 0 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          simp only [U, Set.indicator_apply, Set.mem_ofPred_eq]
          split_ifs with hcond hwi
          · simp
          · exfalso
            apply hwi
            have hw0 : w (2 * k + 1) ω = 0 := hcond.1
            simp [hw0]
          · simp
          · simp
      _ = ∑ k ∈ Finset.range m,
            (fun t ↦ if w t ω i = 0 then
              |inner ℝ y (stateSeq A_star x0 w t ω)| else 0) (2 * k + 1) := rfl
      _ ≤ ∑ t ∈ Finset.range T,
            (if w t ω i = 0 then
              |inner ℝ y (stateSeq A_star x0 w t ω)| else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hinj)
            (fun t _ _ ↦ by split_ifs <;> positivity)
          |>.trans_eq' (Finset.sum_image (fun k₁ _ k₂ _ h ↦ by omega))
      _ = ∑ t ∈ (Finset.range T).filter fun t ↦ w t ω i = 0,
            |inner ℝ y (stateSeq A_star x0 w t ω)| := by
          rw [Finset.sum_filter]
  have hsub : {ω | ∑ t ∈ (Finset.range T).filter fun t ↦ w t ω i = 0,
      |inner ℝ y (stateSeq A_star x0 w t ω)| ≤
        p ^ 4 * (1 - p) * lam ^ 4 / (1120000 * σ_w ^ 3) * (T : ℝ)} ⊆
      {ω | (m : ℝ) * μ₀ / 2 ≤ ∑ k ∈ Finset.range m, Y k ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 := hsum_le ω
    have hsumY : ∑ k ∈ Finset.range m, Y k ω =
        (m : ℝ) * μ₀ - ∑ k ∈ Finset.range m, U k ω := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsumY]
    have hm_mul : p ^ 4 * (1 - p) * lam ^ 4 / (1120000 * σ_w ^ 3) * (T : ℝ) ≤
        (m : ℝ) * μ₀ / 2 := by
      have heq_μ : μ₀ / 2 = 4 * (p ^ 4 * (1 - p) * lam ^ 4 / (1120000 * σ_w ^ 3)) := by
        simp only [μ₀]; ring
      calc
        p ^ 4 * (1 - p) * lam ^ 4 / (1120000 * σ_w ^ 3) * (T : ℝ)
          = (4 * (p ^ 4 * (1 - p) * lam ^ 4 / (1120000 * σ_w ^ 3))) * ((T : ℝ) / 4) := by ring
        _ ≤ (μ₀ / 2) * (m : ℝ) := by
            rw [← heq_μ]
            exact mul_le_mul_of_nonneg_left hm_ge (by positivity)
        _ = (m : ℝ) * μ₀ / 2 := by ring
    linarith
  have hV : ∑ k ∈ Finset.range m, (M / 2) ^ 2 = (m : ℝ) * (M / 2) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hV_pos : 0 < (m : ℝ) * (M / 2) ^ 2 := by positivity
  have hs_nonneg : 0 ≤ (m : ℝ) * μ₀ / 2 := by positivity
  refine (measureReal_mono (μ := μ) hsub).trans ?_
  refine (adapted_sum_ge_le_of_nonpos_mean 𝒢 m Y (fun _ ↦ M) hY_meas hY_bound hY_step
    hV_pos (le_of_eq hV) hs_nonneg).trans (Real.exp_le_exp.mpr ?_)
  have h_exp_eq : -((m : ℝ) * μ₀ / 2) ^ 2 / (4 * ((m : ℝ) * (M / 2) ^ 2)) =
      -(m : ℝ) * (μ₀ / M) ^ 2 / 4 := by
    field_simp [hm_pos.ne', hM_pos.ne']
  rw [h_exp_eq]
  have hratio : μ₀ / M = p ^ 7 * (1 - p) * lam ^ 6 / (9800000000 * σ_w ^ 6) := by
    have := hpsi2.1; have := hp.1; have := hnd.1
    simp only [μ₀, M]
    field_simp
    ring
  rw [hratio]
  have hcoef_nonneg : 0 ≤ (p ^ 7 * (1 - p) * lam ^ 6 / (9800000000 * σ_w ^ 6)) ^ 2 := sq_nonneg _
  have h_id : -p ^ 14 * (1 - p) ^ 2 * lam ^ 12 /
      (16 * 9800000000 ^ 2 * σ_w ^ 12) * (T : ℝ) =
      -((T : ℝ) / 4) * (p ^ 7 * (1 - p) * lam ^ 6 / (9800000000 * σ_w ^ 6)) ^ 2 / 4 := by
    ring
  rw [h_id]
  nlinarith

end ZeroAttackLowerBound

end Papers.arxiv_2410_03218
