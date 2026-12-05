module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Garg, Albert S. Berahas, Michał
   Dereziński, "Second-order Information Promotes Mini-Batch Robustness in Variance-Reduced
   Gradients", arXiv:2404.14758, https://arxiv.org/abs/2404.14758. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14758.SubmartingaleSetup
public import PaperLib.Probability.Martingale.Concentration

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Freedman MGF, Master Tail Bound, and Freedman's Inequality (`arxiv-2404.14758`)

Formalizes the martingale concentration toolkit from Sections 4.3–4.4 and Appendix A.5 of
`arXiv:2404.14758`:

1. `lemma_freedman_mgf` (Lemma 13, `\ref{Freedman_mgf}`): exponential moment bound
   $\mathbb{E}[e^{\theta X}] \le \exp\left(\frac{e^{\theta R} - \theta R - 1}{R^2}
   \mathbb{E}[X^2]\right)$ for $\mathbb{E}[X] \le 0$ and $X \le R$ a.s.
2. `theorem_master_tail_bound` and `theorem_master_tail_bound_sInf`
   (Theorem 7, `\ref{master_tail_bound}`): anytime-valid exponential test-supermartingale tail
   bound for adapted sequences.
3. `theorem3_freedman` and `theorem3_freedman_le` (Theorem 3, `\ref{Freedman}`): Freedman's
   inequality for supermartingales, derived from
   `MeasureTheory.Supermartingale.measureReal_exists_ge_and_predictableQuadVariation_le`.
4. `lemma9_submartingale_setup` (Lemma 9, `\ref{submartingale_setup}`): supermartingale,
   increment, and per-step conditional second-moment bounds on `logErrorProcess` under the
   `96^2 ln^2` parameter regime, plus `submartingale_setup_pqv` for the cumulative predictable
   quadratic variation bound `≤ 11 / (40 * L)` used in Theorem 4 (`\ref{freedman_concentration}`).
5. `supermartingale_cond_of_measurableSet_zero` and `cond_measureReal_freedman_le`: transfer of
   supermartingale, predictable quadratic variation, and Freedman bounds to conditional probability
   measures `μ[|A]` when `A ∈ ℱ k` and `M m = 0` on `A` for `m ≤ k`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2404_14758

section FreedmanMGF

private noncomputable def freedmanMgfKernel (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (u * x)

private lemma freedmanMgfKernel_nonneg (x : ℝ) : 0 ≤ freedmanMgfKernel x := by
  refine intervalIntegral.integral_nonneg zero_le_one fun u hu ↦ ?_
  exact mul_nonneg (sub_nonneg.mpr hu.2) (Real.exp_pos _).le

private lemma freedmanMgfKernel_mono {x y : ℝ} (hxy : x ≤ y) :
    freedmanMgfKernel x ≤ freedmanMgfKernel y := by
  have hcont : ∀ z : ℝ, Continuous (fun u : ℝ ↦ (1 - u) * Real.exp (u * z)) := fun z ↦
    (continuous_const.sub continuous_id).mul (Real.continuous_exp.comp (continuous_id.mul
      continuous_const))
  refine intervalIntegral.integral_mono_on zero_le_one
    ((hcont x).intervalIntegrable _ _) ((hcont y).intervalIntegrable _ _) fun u hu ↦ ?_
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hux : u * x ≤ u * y := mul_le_mul_of_nonneg_left hxy hu.1
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hux) h1u

private lemma sq_mul_freedmanMgfKernel (x : ℝ) :
    x ^ 2 * freedmanMgfKernel x = Real.exp x - x - 1 := by
  let K : ℝ → ℝ := fun u ↦ (x * (1 - u) + 1) * Real.exp (u * x)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt K (x ^ 2 * ((1 - u) * Real.exp (u * x))) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ x * (1 - t) + 1) (-x) u :=
      ((((hasDerivAt_id u).const_sub (1 : ℝ)).const_mul x).add_const 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * x)) (Real.exp (u * x) * x) u :=
      (((hasDerivAt_id u).mul_const x).exp).congr_deriv (by simp [mul_comm])
    have hmul := h1.mul h2
    refine hmul.congr_deriv ?_
    ring
  have hcont : Continuous (fun u : ℝ ↦ x ^ 2 * ((1 - u) * Real.exp (u * x))) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hftc
  have hK1 : K 1 = Real.exp x := by simp [K]
  have hK0 : K 0 = x + 1 := by simp [K]
  rw [hK1, hK0] at hftc
  change x ^ 2 * freedmanMgfKernel x = Real.exp x - (x + 1) at hftc
  linarith

/-- Exponential MGF bound: if `𝔼[X] ≤ 0`, `X ≤ R` a.s., and `X ∈ L²`, then
`𝔼[exp(θ X)] ≤ exp(((exp(θ R) - θ R - 1) / R^2) * 𝔼[X^2])` for every `θ ≥ 0` and `R > 0`. -/
theorem lemma_freedman_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {θ R : ℝ}
    (hθ : 0 ≤ θ) (hR : 0 < R)
    (hX_ub : ∀ᵐ ω ∂μ, X ω ≤ R)
    (hX_mean : ∫ ω, X ω ∂μ ≤ 0)
    (hX_L2 : MemLp X 2 μ) :
    Integrable (fun ω ↦ Real.exp (θ * X ω)) μ ∧
      ∫ ω, Real.exp (θ * X ω) ∂μ ≤
        Real.exp (((Real.exp (θ * R) - θ * R - 1) / R ^ 2) * ∫ ω, X ω ^ 2 ∂μ) := by
  have hX_int : Integrable X μ :=
    memLp_one_iff_integrable.mp (hX_L2.mono_exponent one_le_two)
  have hX2_int : Integrable (fun ω ↦ X ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hX_L2.integrable_norm_pow (by norm_num)
  have hexp_int : Integrable (fun ω ↦ Real.exp (θ * X ω)) μ := by
    refine Integrable.of_bound
      (Real.continuous_exp.comp_aestronglyMeasurable (hX_int.aestronglyMeasurable.const_mul θ))
      (Real.exp (θ * R)) ?_
    filter_upwards [hX_ub] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hω hθ
  refine ⟨hexp_int, ?_⟩
  rcases eq_or_lt_of_le hθ with rfl | _
  · simp [integral_const, probReal_univ]
  · set C : ℝ := (Real.exp (θ * R) - θ * R - 1) / R ^ 2
    have hC_eq : C = θ ^ 2 * freedmanMgfKernel (θ * R) := by
      have hker := sq_mul_freedmanMgfKernel (θ * R)
      dsimp [C]
      rw [← hker, mul_pow]
      field_simp [hR.ne']
    have hC_nn : 0 ≤ C := by
      rw [hC_eq]
      exact mul_nonneg (sq_nonneg θ) (freedmanMgfKernel_nonneg _)
    have hpt : (fun ω ↦ Real.exp (θ * X ω)) ≤ᵐ[μ] fun ω ↦ 1 + θ * X ω + C * X ω ^ 2 := by
      filter_upwards [hX_ub] with ω hω
      have hθx : θ * X ω ≤ θ * R := mul_le_mul_of_nonneg_left hω hθ
      have hmono := freedmanMgfKernel_mono hθx
      have hsq : (θ * X ω) ^ 2 * freedmanMgfKernel (θ * X ω) ≤
          (θ * X ω) ^ 2 * freedmanMgfKernel (θ * R) :=
        mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
      rw [sq_mul_freedmanMgfKernel] at hsq
      have hrhs : (θ * X ω) ^ 2 * freedmanMgfKernel (θ * R) = C * X ω ^ 2 := by
        rw [hC_eq]; ring
      linarith
    have hrhs_int : Integrable (fun ω ↦ 1 + θ * X ω + C * X ω ^ 2) μ :=
      ((integrable_const (1 : ℝ)).add (hX_int.const_mul θ)).add (hX2_int.const_mul C)
    have hint_le := integral_mono_ae hexp_int hrhs_int hpt
    rw [integral_add (f := fun ω ↦ 1 + θ * X ω) (g := fun ω ↦ C * X ω ^ 2)
        ((integrable_const (1 : ℝ)).add (hX_int.const_mul θ)) (hX2_int.const_mul C),
      integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ θ * X ω)
        (integrable_const (1 : ℝ)) (hX_int.const_mul θ),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hint_le
    have hθ_mean : θ * ∫ ω, X ω ∂μ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ hX_mean
    have hlin : ∫ ω, Real.exp (θ * X ω) ∂μ ≤ C * ∫ ω, X ω ^ 2 ∂μ + 1 := by linarith
    exact hlin.trans (Real.add_one_le_exp _)

end FreedmanMGF

section MasterTailAndFreedman

/-- Anytime-valid master tail bound for adapted sequences: for a fixed `θ > 0` satisfying
`𝔼[exp(θ (Y_{k+1} - Y_k)) | ℱ_k] ≤ exp(g(θ) V_k)` a.s., the exponential process
`exp(θ (Y_k - Y_0) - g(θ) ∑_{i < k} V_i)` is a supermartingale, yielding the crossing bound
`exp(-λ θ + g(θ) σ^2)`. -/
theorem theorem_master_tail_bound {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Y V : ℕ → Ω → ℝ}
    (hY : StronglyAdapted ℱ Y) (hV : ∀ k, StronglyMeasurable[ℱ k] (V k))
    (hV_nn : ∀ k, 0 ≤ᵐ[μ] V k) {g : ℝ → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hg_nn : 0 ≤ g θ)
    (hmgf_int : ∀ k, Integrable (fun ω ↦ Real.exp (θ * (Y (k + 1) ω - Y k ω))) μ)
    (hmgf : ∀ k, μ[fun ω ↦ Real.exp (θ * (Y (k + 1) ω - Y k ω)) | ℱ k] ≤ᵐ[μ]
      fun ω ↦ Real.exp (g θ * V k ω))
    (lam sigmaSq : ℝ) :
    μ.real {ω | ∃ k : ℕ, Y 0 ω + lam ≤ Y k ω ∧ ∑ i ∈ Finset.range k, V i ω ≤ sigmaSq} ≤
      Real.exp (-lam * θ + g θ * sigmaSq) := by
  let Z : ℕ → Ω → ℝ := fun k ω ↦
    Real.exp (θ * (Y k ω - Y 0 ω) - g θ * ∑ i ∈ Finset.range k, V i ω)
  have hZ_adp : StronglyAdapted ℱ Z := fun k ↦ by
    have hsum : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ i ∈ Finset.range k, V i ω) := by
      have hfn : (fun ω ↦ ∑ i ∈ Finset.range k, V i ω) = ∑ i ∈ Finset.range k, V i := by
        ext ω; simp
      rw [hfn]
      exact Finset.stronglyMeasurable_sum (Finset.range k) fun i hi ↦
        (hV i).mono (ℱ.mono (Finset.mem_range.mp hi).le)
    have harg : StronglyMeasurable[ℱ k]
        (fun ω ↦ θ * (Y k ω - Y 0 ω) - g θ * ∑ i ∈ Finset.range k, V i ω) :=
      (((hY k).sub ((hY 0).mono (ℱ.mono (Nat.zero_le k)))).const_mul θ).sub
        (hsum.const_mul (g θ))
    exact Real.continuous_exp.comp_stronglyMeasurable harg
  have hZ_step : ∀ k, Integrable (Z k) μ ∧
      (k = 0 ∨ μ[Z k | ℱ (k - 1)] ≤ᵐ[μ] Z (k - 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [Z], Or.inl rfl⟩
    | succ k ih =>
      have hZk_int := ih.1
      let W : Ω → ℝ := fun ω ↦ Z k ω * Real.exp (-g θ * V k ω)
      let G : Ω → ℝ := fun ω ↦ Real.exp (θ * (Y (k + 1) ω - Y k ω))
      have hZ_eq : Z (k + 1) = fun ω ↦ W ω * G ω := by
        ext ω
        simp only [Z, W, G, Finset.sum_range_succ, ← Real.exp_add]
        congr 1
        ring
      have hW_meas : StronglyMeasurable[ℱ k] W :=
        (hZ_adp k).mul (Real.continuous_exp.comp_stronglyMeasurable ((hV k).const_mul (-g θ)))
      have hW_int : Integrable W μ := by
        refine Integrable.mono' hZk_int ((hW_meas.mono (ℱ.le k)).aestronglyMeasurable) ?_
        filter_upwards [hV_nn k] with ω hVω
        have hW_nn : 0 ≤ W ω := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        have hexp_le : Real.exp (-g θ * V k ω) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg_nn) hVω)
        rw [Real.norm_of_nonneg hW_nn]
        exact mul_le_of_le_one_right (Real.exp_pos _).le hexp_le
      have hWm_bound : ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal (min (W ω) m * G ω) ∂μ ≤
          ENNReal.ofReal (∫ ω, Z k ω ∂μ) := fun m ↦ by
        let Wm : Ω → ℝ := fun ω ↦ min (W ω) (m : ℝ)
        have hWm_meas : StronglyMeasurable[ℱ k] Wm := by
          let _ : MeasurableSpace Ω := ℱ k
          exact (hW_meas.measurable.min measurable_const).stronglyMeasurable
        have hWm_nn : ∀ ω, 0 ≤ Wm ω := fun ω ↦
          le_min (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Nat.cast_nonneg m)
        have hWmG_int : Integrable (fun ω ↦ Wm ω * G ω) μ := by
          refine ((hmgf_int k).const_mul (m : ℝ)).mono'
            (((hWm_meas.mono (ℱ.le k)).aestronglyMeasurable).mul
              (hmgf_int k).aestronglyMeasurable) ?_
          filter_upwards with ω
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hWm_nn ω),
            abs_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
        have hpull : μ[Wm * G | ℱ k] =ᵐ[μ] Wm * μ[G | ℱ k] :=
          condExp_mul_of_stronglyMeasurable_left hWm_meas hWmG_int (hmgf_int k)
        have hint_pull : ∫ ω, Wm ω * G ω ∂μ = ∫ ω, Wm ω * μ[G | ℱ k] ω ∂μ := by
          calc
            ∫ ω, Wm ω * G ω ∂μ = ∫ ω, μ[Wm * G | ℱ k] ω ∂μ :=
              (integral_condExp (ℱ.le k)).symm
            _ = ∫ ω, Wm ω * μ[G | ℱ k] ω ∂μ := integral_congr_ae hpull
        have hG_ce_nn : 0 ≤ᵐ[μ] μ[G | ℱ k] :=
          condExp_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        have hpt_le : (fun ω ↦ Wm ω * μ[G | ℱ k] ω) ≤ᵐ[μ] Z k := by
          filter_upwards [hG_ce_nn, hmgf k] with ω hce_nn hce_le
          have h1 : Wm ω * μ[G | ℱ k] ω ≤ W ω * μ[G | ℱ k] ω :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hce_nn
          have h2 : W ω * μ[G | ℱ k] ω ≤ W ω * Real.exp (g θ * V k ω) :=
            mul_le_mul_of_nonneg_left hce_le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          have hW_eq : W ω * Real.exp (g θ * V k ω) = Z k ω := by
            dsimp [W]
            rw [mul_assoc, ← Real.exp_add]
            simp
          exact h1.trans (h2.trans_eq hW_eq)
        have hint_Wm_le : ∫ ω, Wm ω * G ω ∂μ ≤ ∫ ω, Z k ω ∂μ := by
          rw [hint_pull]
          exact integral_mono_ae (integrable_condExp.congr hpull) hZk_int hpt_le
        have heq_lint := ofReal_integral_eq_lintegral_ofReal hWmG_int
          (ae_of_all _ fun ω ↦ mul_nonneg (hWm_nn ω) (Real.exp_pos _).le)
        rw [← heq_lint]
        exact ENNReal.ofReal_le_ofReal hint_Wm_le
      have hmono_seq : Monotone (fun m : ℕ ↦ fun ω ↦
          ENNReal.ofReal (min (W ω) (m : ℝ) * G ω)) := by
        intro m₁ m₂ hm ω
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        exact min_le_min le_rfl (Nat.cast_le.mpr hm)
      have htend : ∀ ω, Tendsto (fun m : ℕ ↦ ENNReal.ofReal (min (W ω) (m : ℝ) * G ω))
          atTop (nhds (ENNReal.ofReal (Z (k + 1) ω))) := fun ω ↦ by
        rw [hZ_eq]
        obtain ⟨N, hN⟩ := exists_nat_ge (W ω)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
        have hle : W ω ≤ (m : ℝ) := hN.trans (Nat.cast_le.mpr hm)
        simp [min_eq_left hle]
      have hmeas_seq : ∀ m : ℕ, Measurable (fun ω ↦
          ENNReal.ofReal (min (W ω) (m : ℝ) * G ω)) := fun m ↦ by
        have hWm : Measurable (fun ω ↦ min (W ω) (m : ℝ)) :=
          (hW_meas.mono (ℱ.le k)).measurable.min measurable_const
        have hG_meas : Measurable G := Real.continuous_exp.measurable.comp
          ((((hY (k + 1)).mono (ℱ.le (k + 1))).sub
            ((hY k).mono (ℱ.le k))).measurable.const_mul θ)
        exact (hWm.mul hG_meas).ennreal_ofReal
      have hlint_tend := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
        (fun m ↦ (hmeas_seq m).aemeasurable) (ae_of_all μ fun ω m₁ m₂ hm ↦ hmono_seq hm ω)
        (ae_of_all μ htend)
      have hlint_le : ∫⁻ ω, ENNReal.ofReal (Z (k + 1) ω) ∂μ ≤
          ENNReal.ofReal (∫ ω, Z k ω ∂μ) :=
        le_of_tendsto hlint_tend (Eventually.of_forall hWm_bound)
      have hZ_succ_meas : AEStronglyMeasurable (Z (k + 1)) μ :=
        ((hZ_adp (k + 1)).mono (ℱ.le (k + 1))).aestronglyMeasurable
      have hZ_succ_int : Integrable (Z (k + 1)) μ :=
        ⟨hZ_succ_meas, (hasFiniteIntegral_iff_ofReal (ae_of_all μ fun _ ↦
          (Real.exp_pos _).le)).mpr (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩
      refine ⟨hZ_succ_int, Or.inr ?_⟩
      simp only [Nat.add_sub_cancel]
      have hpull : μ[W * G | ℱ k] =ᵐ[μ] W * μ[G | ℱ k] :=
        condExp_mul_of_stronglyMeasurable_left hW_meas
          (hZ_succ_int.congr (ae_of_all μ fun ω ↦ by rw [hZ_eq]; rfl)) (hmgf_int k)
      rw [hZ_eq]
      filter_upwards [hpull, hmgf k] with ω h1 h2
      change μ[W * G | ℱ k] ω ≤ Z k ω
      rw [h1, Pi.mul_apply]
      have hW_nn : 0 ≤ W ω := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hW_eq : W ω * Real.exp (g θ * V k ω) = Z k ω := by
        dsimp [W]; rw [mul_assoc, ← Real.exp_add]; simp
      exact (mul_le_mul_of_nonneg_left h2 hW_nn).trans_eq hW_eq
  have hZ_sm : Supermartingale Z ℱ μ :=
    supermartingale_nat hZ_adp (fun k ↦ (hZ_step k).1) fun k ↦ by
      rcases (hZ_step (k + 1)).2 with h0 | hle
      · omega
      · simpa only [Nat.add_sub_cancel] using hle
  have hZ0_int : ∫ ω, Z 0 ω ∂μ ≤ 1 := by
    have hZ0_eq : Z 0 = fun _ ↦ (1 : ℝ) := by ext ω; simp [Z]
    rw [hZ0_eq, integral_const, probReal_univ, one_smul]
  set l : ℝ := Real.exp (lam * θ - g θ * sigmaSq)
  have hl_pos : 0 < l := Real.exp_pos _
  have hsub : {ω | ∃ k : ℕ, Y 0 ω + lam ≤ Y k ω ∧ ∑ i ∈ Finset.range k, V i ω ≤ sigmaSq} ⊆
      {ω | ∃ k : ℕ, l ≤ Z k ω} := by
    rintro ω ⟨k, hYk, hVk⟩
    refine ⟨k, ?_⟩
    dsimp only [Z, l]
    rw [Real.exp_le_exp]
    have h1 : lam * θ ≤ θ * (Y k ω - Y 0 ω) := by
      have := mul_le_mul_of_nonneg_left (by linarith : lam ≤ Y k ω - Y 0 ω) hθ.le
      linarith
    have h2 : g θ * ∑ i ∈ Finset.range k, V i ω ≤ g θ * sigmaSq :=
      mul_le_mul_of_nonneg_left hVk hg_nn
    linarith
  have hville := hZ_sm.measureReal_exists_ge_le_inv
    (fun k ↦ ae_of_all _ fun ω ↦ (Real.exp_pos _).le) hZ0_int hl_pos
  refine (measureReal_mono hsub).trans (hville.trans_eq ?_)
  dsimp only [l]
  rw [one_div, ← Real.exp_neg]
  congr 1
  ring

/-- Infimum form of the anytime-valid adapted-sequence master tail bound over `θ > 0`. -/
theorem theorem_master_tail_bound_sInf {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Y V : ℕ → Ω → ℝ}
    (hY : StronglyAdapted ℱ Y) (hV : ∀ k, StronglyMeasurable[ℱ k] (V k))
    (hV_nn : ∀ k, 0 ≤ᵐ[μ] V k) {g : ℝ → ℝ}
    (hg_nn : ∀ θ, 0 < θ → 0 ≤ g θ)
    (hmgf_int : ∀ θ, 0 < θ → ∀ k, Integrable (fun ω ↦ Real.exp (θ * (Y (k + 1) ω - Y k ω))) μ)
    (hmgf : ∀ θ, 0 < θ → ∀ k, μ[fun ω ↦ Real.exp (θ * (Y (k + 1) ω - Y k ω)) | ℱ k] ≤ᵐ[μ]
      fun ω ↦ Real.exp (g θ * V k ω))
    (lam sigmaSq : ℝ) :
    μ.real {ω | ∃ k : ℕ, Y 0 ω + lam ≤ Y k ω ∧ ∑ i ∈ Finset.range k, V i ω ≤ sigmaSq} ≤
      sInf ((fun θ ↦ Real.exp (-lam * θ + g θ * sigmaSq)) '' Set.Ioi 0) := by
  refine le_csInf ⟨Real.exp (-lam * 1 + g 1 * sigmaSq), 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact theorem_master_tail_bound hY hV hV_nn hθ (hg_nn θ hθ) (hmgf_int θ hθ) (hmgf θ hθ)
    lam sigmaSq

private lemma shift_supermartingale {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ} (hY : Supermartingale Y ℱ μ) :
    Supermartingale (fun t ω ↦ Y t ω - Y 0 ω) ℱ μ := by
  let M : ℕ → Ω → ℝ := fun t ω ↦ Y t ω - Y 0 ω
  have hM_adp : StronglyAdapted ℱ M := fun t ↦
    (hY.stronglyMeasurable t).sub ((hY.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le t)))
  have hM_int : ∀ t, Integrable (M t) μ := fun t ↦ (hY.integrable t).sub (hY.integrable 0)
  refine supermartingale_nat hM_adp hM_int fun k ↦ ?_
  have hsub0 := condExp_sub (hY.integrable (k + 1)) (hY.integrable 0) (ℱ k)
  have hY0 : μ[Y 0 | ℱ k] = Y 0 :=
    condExp_of_stronglyMeasurable (ℱ.le k)
      ((hY.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le k))) (hY.integrable 0)
  filter_upwards [hsub0, hY.condExp_ae_le (Nat.le_succ k)] with ω hs0 hle
  change μ[fun ω' ↦ Y (k + 1) ω' - Y 0 ω' | ℱ k] ω ≤ Y k ω - Y 0 ω
  rw [show (fun ω' ↦ Y (k + 1) ω' - Y 0 ω') = Y (k + 1) - Y 0 from rfl, hs0, Pi.sub_apply, hY0]
  linarith

private lemma memLp_two_of_bdd_inc {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ}
    (hM : StronglyAdapted ℱ M) (hM0 : ∀ ω, M 0 ω = 0) {R : ℝ}
    (hinc : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R) (t : ℕ) :
    MemLp (M t) 2 μ := by
  have hbdd : ∀ k, ∀ᵐ ω ∂μ, |M k ω| ≤ k * R := fun k ↦ by
    induction k with
    | zero =>
      filter_upwards with ω
      simp [hM0 ω]
    | succ j ih =>
      filter_upwards [ih, hinc j] with ω h1 h2
      have htri : |M (j + 1) ω| ≤ |M j ω| + |M (j + 1) ω - M j ω| := by
        simpa only [add_sub_cancel] using abs_add_le (M j ω) (M (j + 1) ω - M j ω)
      push_cast
      linarith
  refine MemLp.of_bound ((hM t).mono (ℱ.le t)).aestronglyMeasurable (t * R) ?_
  filter_upwards [hbdd t] with ω hω
  simpa only [Real.norm_eq_abs] using hω

/-- Weak-inequality Freedman concentration bound for discrete-time supermartingales with bounded
increments `|Y_{t+1} - Y_t| ≤ R`. -/
theorem theorem3_freedman_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ}
    (hY : Supermartingale Y ℱ μ) {R : ℝ} (hR : 0 < R)
    (hinc : ∀ k, ∀ᵐ ω ∂μ, |Y (k + 1) ω - Y k ω| ≤ R)
    {lam sigmaSq : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < sigmaSq) :
    μ.real {ω | ∃ t : ℕ, Y 0 ω + lam ≤ Y t ω ∧ predictableQuadVariation Y ℱ μ t ω ≤ sigmaSq} ≤
      Real.exp (-(1 / 4 : ℝ) * min (lam ^ 2 / sigmaSq) (lam / R)) := by
  let M : ℕ → Ω → ℝ := fun t ω ↦ Y t ω - Y 0 ω
  have hM : Supermartingale M ℱ μ := shift_supermartingale hY
  have hM0 : M 0 =ᵐ[μ] 0 := ae_of_all _ fun ω ↦ sub_self (Y 0 ω)
  have hinc_M : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ R := fun k ↦ by
    filter_upwards [hinc k] with ω hω
    simpa only [M, sub_sub_sub_cancel_right] using hω
  have hinc_ub : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ R := fun k ↦ by
    filter_upwards [hinc_M k] with ω hω
    exact (le_abs_self _).trans hω
  have hL2 : ∀ t, MemLp (M t) 2 μ :=
    memLp_two_of_bdd_inc hM.stronglyAdapted (fun ω ↦ sub_self (Y 0 ω)) hinc_M
  have hpqv_eq : ∀ t ω, predictableQuadVariation M ℱ μ t ω = predictableQuadVariation Y ℱ μ t ω :=
    fun t ω ↦ by
      simp only [predictableQuadVariation_def, M, sub_sub_sub_cancel_right]
  have hfreed := hM.measureReal_exists_ge_and_predictableQuadVariation_le hM0 hL2 hR.le hinc_ub
    hlam hσ
  have hset_eq : {ω | ∃ t : ℕ, Y 0 ω + lam ≤ Y t ω ∧ predictableQuadVariation Y ℱ μ t ω ≤ sigmaSq} =
      {ω | ∃ t : ℕ, lam ≤ M t ω ∧ predictableQuadVariation M ℱ μ t ω ≤ sigmaSq} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hpqv_eq, M]
    constructor <;> rintro ⟨t, ht1, ht2⟩ <;> exact ⟨t, by linarith, ht2⟩
  rw [hset_eq]
  refine hfreed.trans (Real.exp_le_exp.mpr ?_)
  set m : ℝ := min (lam ^ 2 / sigmaSq) (lam / R)
  have hm1 : m * sigmaSq ≤ lam ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (min_le_left (lam ^ 2 / sigmaSq) (lam / R)) hσ.le
    rwa [div_mul_cancel₀ _ hσ.ne'] at h
  have hm2 : m * (R * lam / 3) ≤ lam ^ 2 / 3 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (lam ^ 2 / sigmaSq) (lam / R)) hR.le
    rw [div_mul_cancel₀ _ hR.ne'] at h
    have h3 := mul_le_mul_of_nonneg_right h (div_nonneg hlam (by norm_num : (0 : ℝ) ≤ 3))
    linarith
  have hden : 0 < 2 * (sigmaSq + R * lam / 3) := by positivity
  have hmul : m * (2 * (sigmaSq + R * lam / 3)) ≤ 4 * lam ^ 2 := by
    calc
      m * (2 * (sigmaSq + R * lam / 3)) = 2 * (m * sigmaSq) + 2 * (m * (R * lam / 3)) := by ring
      _ ≤ 2 * lam ^ 2 + 2 * (lam ^ 2 / 3) := by linarith [hm1, hm2]
      _ ≤ 4 * lam ^ 2 := by linarith [sq_nonneg lam]
  have hdiv : (1 / 4 : ℝ) * m ≤ lam ^ 2 / (2 * (sigmaSq + R * lam / 3)) := by
    rw [le_div_iff₀ hden]
    linarith
  rw [neg_div]
  calc
    -(lam ^ 2 / (2 * (sigmaSq + R * lam / 3))) ≤ -((1 / 4 : ℝ) * m) := neg_le_neg hdiv
    _ = -(1 / 4 : ℝ) * m := by ring

/-- Freedman's inequality for discrete-time supermartingales with bounded increments
`|Y_{t+1} - Y_t| ≤ R` in strict crossing form `Y_t > Y_0 + λ`. -/
theorem theorem3_freedman {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {Y : ℕ → Ω → ℝ}
    (hY : Supermartingale Y ℱ μ) {R : ℝ} (hR : 0 < R)
    (hinc : ∀ k, ∀ᵐ ω ∂μ, |Y (k + 1) ω - Y k ω| ≤ R)
    {lam sigmaSq : ℝ} (hlam : 0 ≤ lam) (hσ : 0 < sigmaSq) :
    μ.real {ω | ∃ t : ℕ, Y 0 ω + lam < Y t ω ∧ predictableQuadVariation Y ℱ μ t ω ≤ sigmaSq} ≤
      Real.exp (-(1 / 4 : ℝ) * min (lam ^ 2 / sigmaSq) (lam / R)) := by
  have hsub : {ω | ∃ t : ℕ, Y 0 ω + lam < Y t ω ∧ predictableQuadVariation Y ℱ μ t ω ≤ sigmaSq} ⊆
      {ω | ∃ t : ℕ, Y 0 ω + lam ≤ Y t ω ∧ predictableQuadVariation Y ℱ μ t ω ≤ sigmaSq} := by
    rintro ω ⟨t, ht1, ht2⟩
    exact ⟨t, ht1.le, ht2⟩
  exact (measureReal_mono hsub).trans (theorem3_freedman_le hY hR hinc hlam hσ)

end MasterTailAndFreedman

section SubmartingaleSetupAndCond

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} [NeZero n]

private lemma log_one_add_le_pade {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t * (2 + t) / (2 * (1 + t)) := by
  have hd_log : ∀ x ∈ Set.uIcc 0 t, HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) ((1 + x)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le ht, Set.mem_Icc] at hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 x :=
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (by ring)
    exact (h1.log hx1.ne').congr_deriv (by field_simp [hx1.ne'])
  have hd_rat : ∀ x ∈ Set.uIcc 0 t,
      HasDerivAt (fun z : ℝ ↦ z / 2 - (2 + 2 * z)⁻¹) (1 / 2 + 1 / (2 * (1 + x) ^ 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le ht, Set.mem_Icc] at hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hx2 : 0 < 2 + 2 * x := by linarith [hx.1]
    have hlin : HasDerivAt (fun z : ℝ ↦ 2 + 2 * z) 2 x :=
      ((hasDerivAt_const x (2 : ℝ)).add ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
    refine (((hasDerivAt_id x).div_const 2).sub (hlin.inv hx2.ne')).congr_deriv ?_
    field_simp [hx1.ne', hx2.ne']
    ring
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (1 + x)⁻¹) MeasureTheory.volume 0 t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht ?_
    exact (continuousOn_const.add continuousOn_id).inv₀ fun x hx ↦ by
      rw [Set.mem_Icc] at hx; dsimp; linarith [hx.1]
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ 1 / 2 + 1 / (2 * (1 + x) ^ 2))
      MeasureTheory.volume 0 t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht (continuousOn_const.add ?_)
    exact continuousOn_const.div
      (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).pow 2))
      fun x hx ↦ by
        rw [Set.mem_Icc] at hx; dsimp; positivity [show 0 < 1 + x by linarith [hx.1]]
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log hint1
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_rat hint2
  have hmono : ∫ x in (0 : ℝ)..t, (1 + x)⁻¹ ≤
      ∫ x in (0 : ℝ)..t, (1 / 2 + 1 / (2 * (1 + x) ^ 2)) := by
    refine intervalIntegral.integral_mono_on ht hint1 hint2 fun x hx ↦ ?_
    rw [Set.mem_Icc] at hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    rw [← sub_nonneg]
    have hrew : 1 / 2 + 1 / (2 * (1 + x) ^ 2) - (1 + x)⁻¹ = x ^ 2 / (2 * (1 + x) ^ 2) := by
      field_simp [hx1.ne']
      ring
    rw [hrew]
    positivity
  rw [hftc1, hftc2] at hmono
  simp only [add_zero, Real.log_one, sub_zero, zero_div, mul_zero] at hmono
  refine hmono.trans_eq ?_
  have ht1 : 1 + t ≠ 0 := by linarith
  have ht2 : 2 + 2 * t ≠ 0 := by linarith
  field_simp
  ring

private lemma pade_le_log_one_add {y : ℝ} (hy : 0 ≤ y) :
    2 * y / (2 + y) ≤ Real.log (1 + y) := by
  have hd_log : ∀ x ∈ Set.uIcc 0 y, HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) ((1 + x)⁻¹) x := by
    intro x hx
    rw [Set.uIcc_of_le hy, Set.mem_Icc] at hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 x :=
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (by ring)
    exact (h1.log hx1.ne').congr_deriv (by field_simp [hx1.ne'])
  have hd_rat : ∀ x ∈ Set.uIcc 0 y,
      HasDerivAt (fun z : ℝ ↦ -4 * (2 + z)⁻¹) (4 / (2 + x) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hy, Set.mem_Icc] at hx
    have hx2 : 0 < 2 + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun z : ℝ ↦ 2 + z) 1 x :=
      ((hasDerivAt_const x (2 : ℝ)).add (hasDerivAt_id x)).congr_deriv (by ring)
    exact ((h1.inv hx2.ne').const_mul (-4)).congr_deriv (by ring)
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ 4 / (2 + x) ^ 2) MeasureTheory.volume 0 y := by
    refine ContinuousOn.intervalIntegrable_of_Icc hy ?_
    exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      fun x hx ↦ by
        rw [Set.mem_Icc] at hx; dsimp; positivity [show 0 < 2 + x by linarith [hx.1]]
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (1 + x)⁻¹) MeasureTheory.volume 0 y := by
    refine ContinuousOn.intervalIntegrable_of_Icc hy ?_
    exact (continuousOn_const.add continuousOn_id).inv₀ fun x hx ↦ by
      rw [Set.mem_Icc] at hx; dsimp; linarith [hx.1]
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_rat hint1
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log hint2
  have hmono : ∫ x in (0 : ℝ)..y, (4 / (2 + x) ^ 2) ≤ ∫ x in (0 : ℝ)..y, (1 + x)⁻¹ := by
    refine intervalIntegral.integral_mono_on hy hint1 hint2 fun x hx ↦ ?_
    rw [Set.mem_Icc] at hx
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hx2 : 0 < 2 + x := by linarith [hx.1]
    rw [← sub_nonneg]
    have hrew : (1 + x)⁻¹ - 4 / (2 + x) ^ 2 = x ^ 2 / ((1 + x) * (2 + x) ^ 2) := by
      field_simp [hx1.ne', hx2.ne']
      ring
    rw [hrew]
    positivity
  rw [hftc1, hftc2] at hmono
  simp only [add_zero, Real.log_one, sub_zero] at hmono
  refine (le_of_eq ?_).trans hmono
  have hy2 : 2 + y ≠ 0 := by linarith
  field_simp
  ring

private lemma sq_log_one_add_le_log_one_add_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.log (1 + t) ^ 2 ≤ Real.log (1 + t ^ 2) := by
  have hnn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  have hub := log_one_add_le_pade ht0
  have hlb := pade_le_log_one_add (sq_nonneg t)
  have hsq : Real.log (1 + t) ^ 2 ≤ (t * (2 + t) / (2 * (1 + t))) ^ 2 :=
    pow_le_pow_left₀ hnn hub 2
  have hrat : (t * (2 + t) / (2 * (1 + t))) ^ 2 ≤ 2 * t ^ 2 / (2 + t ^ 2) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hfac : 0 ≤ t ^ 3 * (2 - t ^ 2) * (4 + t) := by
      have h2 : 0 ≤ 2 - t ^ 2 := by nlinarith
      positivity
    have hdiff : 2 * t ^ 2 * (2 * (1 + t)) ^ 2 - (t * (2 + t)) ^ 2 * (2 + t ^ 2) =
        t ^ 3 * (2 - t ^ 2) * (4 + t) := by ring
    linarith [hfac, hdiff]
  exact hsq.trans (hrat.trans hlb)

private lemma sq_log_le_log_one_add_four_sq {u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 2) :
    Real.log u ^ 2 ≤ Real.log (1 + 4 * (u - 1) ^ 2) := by
  have hu_pos : 0 < u := by linarith
  rcases le_or_gt 1 u with h1 | h1
  · set t := u - 1
    have ht0 : 0 ≤ t := sub_nonneg.mpr h1
    have ht1 : t ≤ 1 := by linarith
    have hu_eq : u = 1 + t := by ring
    rw [hu_eq]
    refine (sq_log_one_add_le_log_one_add_sq ht0 ht1).trans ?_
    exact Real.log_le_log (by positivity) (by nlinarith [sq_nonneg t])
  · set t := 2 * (1 - u)
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 := by linarith
    have hnp : Real.log u ≤ 0 := Real.log_nonpos hu_pos.le h1.le
    have huinv_le : u⁻¹ ≤ 1 + t := by
      rw [inv_le_iff_one_le_mul₀ hu_pos]
      dsimp [t]
      nlinarith
    have hlog_inv : -Real.log u ≤ Real.log (1 + t) := by
      rw [← Real.log_inv]
      exact Real.log_le_log (inv_pos.mpr hu_pos) huinv_le
    have hsq : Real.log u ^ 2 ≤ Real.log (1 + t) ^ 2 := by
      rw [← neg_sq (Real.log u)]
      exact pow_le_pow_left₀ (neg_nonneg.mpr hnp) hlog_inv 2
    refine hsq.trans ((sq_log_one_add_le_log_one_add_sq ht0 ht1).trans_eq ?_)
    congr 1
    dsimp [t]
    ring

/-- Under the `96^2 ln^2` gradient-noise parameter regime, the drift-compensated clamped log-error
process `logErrorProcess` is a `Supermartingale` on `epochFiltration`, satisfies the one-step
increment bounds `M_{k+1} - M_k ≤ ln(1 + s)` and `|M_{k+1} - M_k| ≤ ln(1 + s) + stepDrift n b δ`,
and satisfies the per-step conditional second-moment bound
`𝔼_k[(M_{k+1} - M_k)^2] ≤ ln(1 + 320 η β / (γ √α)) + (2 s stepDrift + stepDrift^2)`. -/
theorem lemma9_submartingale_setup (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b)
    {alpha beta gamma eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma) (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    (hn_cond : (96 : ℝ) ^ 2 * beta ^ 2 *
      (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 2 * P.kappa / gamma < (n : ℝ))
    (hb_cond : (b : ℝ) < gamma * (n : ℝ) /
      ((96 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 2))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (i : ℕ) :
    let ω_bv := Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma))
    let L := Real.log ((n : ℝ) / ((b : ℝ) * delta))
    let s := 96 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b * L
    Supermartingale (logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i)
        (epochFiltration n b tMax) (epochMeasure n b tMax) ∧
      (∀ (k : ℕ) (ω : EpochSample n b tMax),
          logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i (k + 1) ω -
          logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i k ω ≤ Real.log (1 + s)) ∧
      (∀ (k : ℕ) (ω : EpochSample n b tMax),
          |logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i (k + 1) ω -
          logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i k ω| ≤
          Real.log (1 + s) + stepDrift n b delta) ∧
      (∀ (k : ℕ) (ω : EpochSample n b tMax),
          (epochMeasure n b tMax)[fun ω' ↦
              (logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i (k + 1) ω' -
                logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i k ω') ^ 2 |
              epochFiltration n b tMax k] ω ≤
            Real.log (1 + 320 * eta * (beta / (gamma * Real.sqrt alpha))) +
              (2 * s * stepDrift n b delta + stepDrift n b delta ^ 2)) := by
  intro ω_bv L s
  have hL_pos : 0 < L := by linarith
  have hα : 1 ≤ alpha := hH.1
  have hM_nn : 0 ≤ noiseParamM P b := by
    have hκ_nn : 0 ≤ P.kappa := P.kappa_pos.le
    rw [noiseParamM_def]; split_ifs <;> positivity
  have hs_nn : 0 ≤ s := by dsimp [s, ω_bv]; positivity
  refine ⟨supermartingale_logErrorProcess P hxStar hb hH heps0 heps heta0 heta1 hη_eq hbeta hγ
      hδ0 hδ1 hlog hn_kap hn_cond hb_cond hxtilde i,
    fun k ω ↦ logErrorProcess_sub_prev_le P xStar Hhat eta xtilde alpha gamma delta s hs_nn hδ0.le
      i k ω,
    fun k ω ↦ abs_logErrorProcess_sub_prev_le P xStar Hhat eta xtilde alpha gamma delta s hs_nn
      hδ0.le i k ω,
    fun k ω ↦ ?_⟩
  set d := stepDrift n b delta
  have hd_nn : 0 ≤ d := stepDrift_nonneg n b hδ0.le
  have hrhs_nn : 0 ≤ Real.log (1 + 320 * eta * (beta / (gamma * Real.sqrt alpha))) +
      (2 * s * d + d ^ 2) := by
    have hterm_nn : 0 ≤ 320 * eta * (beta / (gamma * Real.sqrt alpha)) := by positivity
    exact add_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  revert ω
  rw [← ae_iff_forall_epochMeasure]
  have hdiff_eq : (fun ω' : EpochSample n b tMax ↦
        (logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i (k + 1) ω' -
          logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i k ω') ^ 2) =
      fun ω' ↦ logStepInc P xStar Hhat eta xtilde alpha gamma delta s i k ω' ^ 2 := by
    ext ω'
    rw [logErrorProcess_succ, add_sub_cancel_left]
  rw [hdiff_eq]
  rcases lt_or_ge k tMax with hk | hk
  · classical
    let Ψ : EpochSample n b tMax → Batch n b → ℝ := fun ω' β0 ↦
      if stepActive P xStar Hhat eta xtilde alpha gamma i k ω' then
        let xk := innerIterate P Hhat eta xtilde ω' k
        let Ek := stepCondMean P xStar Hhat eta xtilde b xk
        let normNext := P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar)
        (Real.log (clampedRatio s Ek normNext) - d) ^ 2
      else 0
    have hΨ_meas : ∀ β0 : Batch n b,
        StronglyMeasurable[epochFiltration n b tMax k] (fun ω' ↦ Ψ ω' β0) := fun β0 ↦ by
      let _ : MeasurableSpace (EpochSample n b tMax) := epochFiltration n b tMax k
      have hact : MeasurableSet
          {ω' : EpochSample n b tMax |
            stepActive P xStar Hhat eta xtilde alpha gamma i k ω'} :=
        measurableSet_stepActive P xStar Hhat eta xtilde alpha gamma i k
      have hxk : StronglyMeasurable[epochFiltration n b tMax k]
          (fun ω' : EpochSample n b tMax ↦ innerIterate P Hhat eta xtilde ω' k) :=
        stronglyMeasurable_innerIterate P Hhat eta xtilde b tMax k
      have hEk : StronglyMeasurable[epochFiltration n b tMax k]
          (fun ω' : EpochSample n b tMax ↦
            stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω' k)) :=
        (continuous_stepCondMean P xStar Hhat eta xtilde b).comp_stronglyMeasurable hxk
      have hnext : StronglyMeasurable[epochFiltration n b tMax k]
          (fun ω' : EpochSample n b tMax ↦
            P.localNorm xStar (svrnStep P Hhat eta xtilde β0
              (innerIterate P Hhat eta xtilde ω' k) - xStar)) :=
        ((continuous_localNorm_sub P xStar).comp
          (continuous_svrnStep P Hhat eta xtilde β0)).comp_stronglyMeasurable hxk
      have hmeas_body : Measurable
          (fun ω' : EpochSample n b tMax ↦
            (Real.log (clampedRatio s
              (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω' k))
              (P.localNorm xStar (svrnStep P Hhat eta xtilde β0
                (innerIterate P Hhat eta xtilde ω' k) - xStar))) - d) ^ 2) :=
        ((Real.measurable_log.comp
          (measurable_const.max (measurable_const.min (hnext.measurable.div hEk.measurable)))).sub
          measurable_const).pow_const 2
      have heq : (fun ω' ↦ Ψ ω' β0) =
          {ω' : EpochSample n b tMax |
              stepActive P xStar Hhat eta xtilde alpha gamma i k ω'}.indicator
            (fun ω' : EpochSample n b tMax ↦ (Real.log (clampedRatio s
              (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω' k))
              (P.localNorm xStar (svrnStep P Hhat eta xtilde β0
                (innerIterate P Hhat eta xtilde ω' k) - xStar))) - d) ^ 2) := by
        ext ω'
        by_cases h : stepActive P xStar Hhat eta xtilde alpha gamma i k ω' <;> simp [Ψ, h]
      rw [heq]
      exact hmeas_body.stronglyMeasurable.indicator hact
    have hce := condExp_epochFiltration_step hk Ψ hΨ_meas
    have hsplit : (fun ω' : EpochSample n b tMax ↦ Ψ ω' (ω' ⟨k, hk⟩)) =
        fun ω' ↦ logStepInc P xStar Hhat eta xtilde alpha gamma delta s i k ω' ^ 2 := by
      ext ω'
      change Ψ ω' (ω' ⟨k, hk⟩) =
        (if stepActive P xStar Hhat eta xtilde alpha gamma i k ω' then
          Real.log (clampedRatio s
            (stepCondMean P xStar Hhat eta xtilde b (innerIterate P Hhat eta xtilde ω' k))
            (P.localNorm xStar (innerIterate P Hhat eta xtilde ω' (k + 1) - xStar))) - d
        else 0) ^ 2
      dsimp [Ψ, d]
      rw [innerIterate_succ_of_lt _ _ _ _ _ hk]
      split_ifs <;> simp
    rw [hsplit] at hce
    filter_upwards [hce] with ω' hω'
    rw [hω']
    by_cases hact : stepActive P xStar Hhat eta xtilde alpha gamma i k ω'
    · simp only [Ψ, hact, ↓reduceIte]
      set xk := innerIterate P Hhat eta xtilde ω' k
      set Ek := stepCondMean P xStar Hhat eta xtilde b xk
      have hEk_pos : 0 < Ek := hact.2.2.2
      obtain ⟨hxt_hi, hxt_lo⟩ := stepActive_bounds P xStar Hhat eta xtilde alpha gamma hn_kap hact
      obtain ⟨⟨_, hs1⟩, _⟩ := lemma8_high_prob_pointwise P hxStar hb hH heps0 heps heta0 heta1
        hη_eq hbeta hγ hlog hn_cond hb_cond hxtilde hxt_hi hxt_lo
      have hqb := lemma7_quadratic_bound P hxStar hb hH heps0 heps heta0 heta1 hη_eq hγ
        hxtilde hxt_hi hxt_lo
      change ∫ β0 : Batch n b,
          (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar) - Ek) ^ 2
            ∂(uniformBatch n b) ≤ 80 * eta * (beta / (gamma * Real.sqrt alpha)) * Ek ^ 2 at hqb
      let X : Batch n b → ℝ := fun β0 ↦
        4 * (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar) - Ek) ^ 2 / Ek ^ 2
      have hX_nn : ∀ β0 : Batch n b, 0 ≤ X β0 := fun β0 ↦ by dsimp [X]; positivity
      have hpt_sq : ∀ β0 : Batch n b,
          (Real.log (clampedRatio s Ek
              (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar))) - d) ^ 2 ≤
            Real.log (1 + X β0) + (2 * s * d + d ^ 2) := fun β0 ↦ by
        set y := P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar)
        set u := clampedRatio s Ek y
        have hu1 : 1 / 2 ≤ u := by
          have h12 : (1 / 2 : ℝ) ≤ (1 + s)⁻¹ := by
            rw [le_inv_comm₀ (by norm_num) (by linarith)]
            linarith
          exact h12.trans (clampedRatio_inv_le Ek y)
        have hu2 : u ≤ 2 := (clampedRatio_le hs_nn Ek y).trans (by linarith)
        have hlog_sq := sq_log_le_log_one_add_four_sq hu1 hu2
        have hclamp_diff : (u - 1) ^ 2 ≤ (y / Ek - 1) ^ 2 := by
          rw [← sq_abs (u - 1), ← sq_abs (y / Ek - 1)]
          exact sq_le_sq.mpr (by
            rw [abs_abs, abs_abs]; exact clampedRatio_sub_one_abs_le hs_nn Ek y)
        have hy_diff : 4 * (y / Ek - 1) ^ 2 = X β0 := by
          dsimp [X, y]
          have hE0 : Ek ≠ 0 := hEk_pos.ne'
          field_simp
        have hlog_x : Real.log (1 + 4 * (u - 1) ^ 2) ≤ Real.log (1 + X β0) := by
          refine Real.log_le_log (by positivity) ?_
          linarith [hclamp_diff, hy_diff]
        have hlog_abs : |Real.log u| ≤ s := by
          have h1 := abs_log_clampedRatio_le hs_nn Ek y
          have h2 : Real.log (1 + s) ≤ s := by
            have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + s)
            linarith
          exact h1.trans h2
        have hneg : -Real.log u ≤ s := (neg_le_abs _).trans hlog_abs
        have hcross : -(2 * Real.log u * d) ≤ 2 * s * d := by
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hneg (by norm_num : (0 : ℝ) ≤ 2)) hd_nn
          linarith [hm]
        calc
          (Real.log u - d) ^ 2 = Real.log u ^ 2 + -(2 * Real.log u * d) + d ^ 2 := by ring
          _ ≤ Real.log (1 + X β0) + 2 * s * d + d ^ 2 :=
              add_le_add (add_le_add (hlog_sq.trans hlog_x) hcross) le_rfl
          _ = Real.log (1 + X β0) + (2 * s * d + d ^ 2) := by ring
      have hm := integral_mono (Integrable.of_finite (μ := uniformBatch n b))
        (Integrable.of_finite (μ := uniformBatch n b)) hpt_sq
      rw [integral_add Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
        one_smul] at hm
      set mX := ∫ β0 : Batch n b, X β0 ∂(uniformBatch n b)
      have hmX_nn : 0 ≤ mX := integral_nonneg hX_nn
      have hjensen : ∫ β0 : Batch n b, Real.log (1 + X β0) ∂(uniformBatch n b) ≤
          Real.log (1 + mX) := by
        have hpt_log : ∀ β0 : Batch n b,
            Real.log (1 + X β0) - Real.log (1 + mX) ≤ (1 + X β0) / (1 + mX) - 1 := fun β0 ↦ by
          have hpos1 : 0 < 1 + X β0 := by linarith [hX_nn β0]
          have hpos2 : 0 < 1 + mX := by linarith
          rw [← Real.log_div hpos1.ne' hpos2.ne']
          exact Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        have hjm := integral_mono (Integrable.of_finite (μ := uniformBatch n b))
          (Integrable.of_finite (μ := uniformBatch n b)) hpt_log
        rw [integral_sub Integrable.of_finite (integrable_const _),
          integral_sub Integrable.of_finite (integrable_const _), integral_div,
          integral_add (integrable_const _) Integrable.of_finite] at hjm
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hjm
        change (∫ β0 : Batch n b, Real.log (1 + X β0) ∂(uniformBatch n b)) - Real.log (1 + mX) ≤
            (1 + mX) / (1 + mX) - 1 at hjm
        rw [div_self (by linarith : 1 + mX ≠ 0), sub_self] at hjm
        linarith
      have hmX_le : mX ≤ 320 * eta * (beta / (gamma * Real.sqrt alpha)) := by
        have hrew : X = fun β0 : Batch n b ↦ (4 / Ek ^ 2) *
            (P.localNorm xStar (svrnStep P Hhat eta xtilde β0 xk - xStar) - Ek) ^ 2 := by
          ext β0; dsimp [X]; ring
        dsimp [mX]
        rw [hrew, integral_const_mul]
        have hm1 := mul_le_mul_of_nonneg_left hqb (by positivity : 0 ≤ 4 / Ek ^ 2)
        refine hm1.trans_eq ?_
        have hE0 : Ek ≠ 0 := hEk_pos.ne'
        field_simp
        ring
      have hlog_mX : Real.log (1 + mX) ≤
          Real.log (1 + 320 * eta * (beta / (gamma * Real.sqrt alpha))) :=
        Real.log_le_log (by linarith) (by linarith)
      exact hm.trans (add_le_add (hjensen.trans hlog_mX) le_rfl)
    · simp only [Ψ, hact, ↓reduceIte, integral_zero]
      exact hrhs_nn
  · have hzero : (fun ω' : EpochSample n b tMax ↦
          logStepInc P xStar Hhat eta xtilde (b := b) (tMax := tMax)
            alpha gamma delta s i k ω' ^ 2) = 0 := by
      classical
      ext ω'
      have hnot : ¬ stepActive P xStar Hhat eta xtilde alpha gamma i k ω' := by
        rw [stepActive_iff]; exact fun h ↦ not_lt.mpr hk h.1
      change (if stepActive P xStar Hhat eta xtilde alpha gamma i k ω' then _ else 0) ^ 2 = 0
      simp [hnot]
    rw [hzero, condExp_zero]
    exact ae_of_all _ fun _ ↦ hrhs_nn

/-- Under the martingale concentration parameter regime (`4 ≤ L`, `1280 β² L ≤ γ`,
`800² β² L⁴ κ / γ ≤ n`, and `b ≤ γ n / (800² β² L⁴)`), the clamped log-error process
`logErrorProcess` is a `Supermartingale` on `epochFiltration`, has one-step increment bounds
`≤ Real.log (1 + s)` above and `|Δ| ≤ Real.log (1 + s) + stepDrift n b δ` in absolute value,
and has cumulative predictable quadratic variation uniformly bounded by `11 / (40 * L)` where
`s ≤ 3 / (25 * L)`. -/
theorem submartingale_setup_pqv (P : FiniteSumProblem ι n)
    {xStar xtilde : EuclideanSpace ℝ ι} (hxStar : IsMinOn P.obj Set.univ xStar)
    {b tMax : ℕ} (hb : 0 < b) (hbn : b ≤ n) (htMax : (tMax : ℝ) * (b : ℝ) ≤ (n : ℝ))
    {alpha beta gamma eps0 eta delta : ℝ} {Hhat : Matrix ι ι ℝ}
    (hH : IsHessianApprox P alpha xtilde Hhat)
    (heps0 : 0 ≤ eps0) (heps : eps0 < 1 / (8 * Real.exp 2 * Real.sqrt alpha))
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1 / (4 * Real.sqrt alpha))
    (hη_eq : eta = (b : ℝ) * Real.sqrt alpha * beta / (n : ℝ))
    (hbeta : 0 < beta) (hγ : 0 < gamma) (hδ0 : 0 < delta) (hδ1 : delta ≤ 1)
    (hlog : 4 ≤ Real.log ((n : ℝ) / ((b : ℝ) * delta)))
    (hγ_lower : 1280 * beta ^ 2 * Real.log ((n : ℝ) / ((b : ℝ) * delta)) ≤ gamma)
    (hn_kap : P.kappa * alpha ^ 2 * gamma / (n : ℝ) ≤ 1)
    (hn_freedman : (800 : ℝ) ^ 2 * beta ^ 2 *
      (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4 * P.kappa / gamma ≤ (n : ℝ))
    (hb_freedman : (b : ℝ) ≤ gamma * (n : ℝ) /
      ((800 : ℝ) ^ 2 * beta ^ 2 * (Real.log ((n : ℝ) / ((b : ℝ) * delta))) ^ 4))
    (hxtilde : xtilde ∈ localNeighborhood P xStar (eps0 * eta))
    (i : ℕ) :
    let ω_bv := Real.sqrt ((n : ℝ) / (P.kappa * alpha ^ 2 * gamma))
    let L := Real.log ((n : ℝ) / ((b : ℝ) * delta))
    let s := 96 * eta * ω_bv * Real.sqrt alpha * noiseParamM P b * L
    Supermartingale (logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i)
        (epochFiltration n b tMax) (epochMeasure n b tMax) ∧
      (∀ (k : ℕ) (ω : EpochSample n b tMax),
          logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i (k + 1) ω -
          logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i k ω ≤ Real.log (1 + s)) ∧
      (∀ (k : ℕ) (ω : EpochSample n b tMax),
          |logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i (k + 1) ω -
          logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i k ω| ≤
          Real.log (1 + s) + stepDrift n b delta) ∧
      (∀ (m : ℕ) (ω : EpochSample n b tMax), s ≤ 3 / (25 * L) ∧
        predictableQuadVariation
            (logErrorProcess P xStar Hhat eta xtilde alpha gamma delta s i)
            (epochFiltration n b tMax) (epochMeasure n b tMax) m ω ≤ 11 / (40 * L)) := by
  intro ω_bv L s
  have hL_pos : 0 < L := by linarith
  have hL_sq_lt : (96 : ℝ) ^ 2 * L ^ 2 < (800 : ℝ) ^ 2 * L ^ 4 := by
    have hL2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    have hL4 : L ^ 2 ≤ L ^ 4 := by nlinarith
    have h1 : (96 : ℝ) ^ 2 * L ^ 2 < (800 : ℝ) ^ 2 * L ^ 2 := by nlinarith
    have h2 : (800 : ℝ) ^ 2 * L ^ 2 ≤ (800 : ℝ) ^ 2 * L ^ 4 := by nlinarith
    linarith
  have hn_cond : (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 * P.kappa / gamma < (n : ℝ) := by
    have hnum_lt : (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 * P.kappa <
        (800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4 * P.kappa := by
      have hpos : 0 < beta ^ 2 * P.kappa := mul_pos (sq_pos_of_pos hbeta) P.kappa_pos
      calc
        (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 * P.kappa
            = ((96 : ℝ) ^ 2 * L ^ 2) * (beta ^ 2 * P.kappa) := by ring
        _ < ((800 : ℝ) ^ 2 * L ^ 4) * (beta ^ 2 * P.kappa) :=
            mul_lt_mul_of_pos_right hL_sq_lt hpos
        _ = (800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4 * P.kappa := by ring
    exact (div_lt_div_of_pos_right hnum_lt hγ).trans_le hn_freedman
  have hb_cond : (b : ℝ) < gamma * (n : ℝ) / ((96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2) := by
    have hb_pos : 0 < (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 := by positivity
    have hbig : (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 < (800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4 := by
      calc
        (96 : ℝ) ^ 2 * beta ^ 2 * L ^ 2 = ((96 : ℝ) ^ 2 * L ^ 2) * beta ^ 2 := by ring
        _ < ((800 : ℝ) ^ 2 * L ^ 4) * beta ^ 2 :=
            mul_lt_mul_of_pos_right hL_sq_lt (sq_pos_of_pos hbeta)
        _ = (800 : ℝ) ^ 2 * beta ^ 2 * L ^ 4 := by ring
    exact hb_freedman.trans_lt (div_lt_div_of_pos_left (mul_pos hγ P.n_pos) hb_pos hbig)
  have hl9 := lemma9_submartingale_setup (tMax := tMax) P hxStar hb hH heps0 heps heta0 heta1
    hη_eq hbeta hγ hδ0 hδ1 hlog hn_kap hn_cond hb_cond hxtilde i
  exact ⟨hl9.1, hl9.2.1, hl9.2.2.1, fun m ω ↦
    predictableQuadVariation_logErrorProcess_le P hxStar hb hbn htMax hH heps0 heps
      heta0 heta1 hη_eq hbeta hγ hδ0 hlog hγ_lower hn_kap hn_freedman hb_freedman hxtilde i m ω⟩

omit [Nonempty ι] in
private lemma condExp_cond_ae_eq {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ m₀) {A : Set Ω} (hA : MeasurableSet[m] A) (hA_ne : μ A ≠ 0)
    {f : Ω → ℝ} (hf : Integrable f μ) :
    μ[f | m] =ᵐ[μ[|A]] (μ[|A])[f | m] := by
  have : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure hA_ne
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (hf.restrict.smul_measure
      (ENNReal.inv_ne_top.mpr hA_ne))
    (fun s _ _ ↦ (integrable_condExp.restrict.smul_measure
      (ENNReal.inv_ne_top.mpr hA_ne)).integrableOn)
    (fun s hs _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
  have hres : (μ[|A]).restrict s = (μ A)⁻¹ • μ.restrict (s ∩ A) := by
    rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict (hm _ hs),
      inter_comm]
  rw [hres, integral_smul_measure, integral_smul_measure,
    setIntegral_condExp hm hf (hs.inter hA)]

/-- Conditioning a supermartingale on an `ℱ k`-measurable event `A` on which `M m = 0` for all
`m ≤ k` preserves the supermartingale property and reduces `predictableQuadVariation` a.e. -/
theorem supermartingale_cond_of_measurableSet_zero {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m₀} {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ μ) (hL2 : ∀ m, MemLp (M m) 2 μ) {k : ℕ} {A : Set Ω}
    (hA : MeasurableSet[ℱ k] A) (hA_ne : μ A ≠ 0)
    (hM_zero : ∀ m ≤ k, ∀ ω ∈ A, M m ω = 0) :
    Supermartingale M ℱ (μ[|A]) ∧
      ∀ m, predictableQuadVariation M ℱ (μ[|A]) m ≤ᵐ[μ[|A]] predictableQuadVariation M ℱ μ m := by
  have : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure hA_ne
  have hM_int : ∀ m, Integrable (M m) (μ[|A]) := fun m ↦
    (hM.integrable m).restrict.smul_measure (ENNReal.inv_ne_top.mpr hA_ne)
  have hM_ae0 : ∀ m ≤ k, M m =ᵐ[μ[|A]] 0 := fun m hm ↦ by
    filter_upwards [ae_cond_mem (ℱ.le k A hA)] with ω hω
    exact hM_zero m hm ω hω
  have hM_sm : Supermartingale M ℱ (μ[|A]) := by
    refine supermartingale_nat hM.stronglyAdapted hM_int fun m ↦ ?_
    rcases lt_or_ge m k with hmk | hkm
    · have hm1 : M (m + 1) =ᵐ[μ[|A]] 0 := hM_ae0 (m + 1) hmk
      have hm0 : M m =ᵐ[μ[|A]] 0 := hM_ae0 m hmk.le
      have hce0 : (μ[|A])[M (m + 1) | ℱ m] =ᵐ[μ[|A]] 0 :=
        (condExp_congr_ae hm1).trans (by rw [condExp_zero])
      filter_upwards [hce0, hm0] with ω h1 h2
      rw [h1, h2]
    · have hA_m : MeasurableSet[ℱ m] A := ℱ.mono hkm A hA
      have hce_eq := condExp_cond_ae_eq (ℱ.le m) hA_m hA_ne (hM.integrable (m + 1))
      have hle_cond : μ[M (m + 1) | ℱ m] ≤ᵐ[μ[|A]] M m :=
        cond_absolutelyContinuous (hM.condExp_ae_le (Nat.le_succ m))
      filter_upwards [hce_eq, hle_cond] with ω h1 h2
      exact h1.symm.le.trans h2
  refine ⟨hM_sm, fun m ↦ ?_⟩
  have hterm : ∀ j, (μ[|A])[fun ω' ↦ ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] ≤ᵐ[μ[|A]]
      μ[fun ω' ↦ ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] := fun j ↦ by
    rcases lt_or_ge j k with hjk | hkj
    · have hdiff0 : (fun ω' ↦ ‖M (j + 1) ω' - M j ω'‖ ^ 2) =ᵐ[μ[|A]] 0 := by
        filter_upwards [hM_ae0 (j + 1) hjk, hM_ae0 j hjk.le] with ω h1 h2
        simp [h1, h2]
      have hce0 : (μ[|A])[fun ω' ↦ ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] =ᵐ[μ[|A]] 0 :=
        (condExp_congr_ae hdiff0).trans (by rw [condExp_zero])
      have hce_nn : 0 ≤ᵐ[μ[|A]] μ[fun ω' ↦ ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] :=
        cond_absolutelyContinuous (condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _))
      filter_upwards [hce0, hce_nn] with ω h1 h2
      exact h1.le.trans h2
    · have hA_j : MeasurableSet[ℱ j] A := ℱ.mono hkj A hA
      have hsq_int : Integrable (fun ω' ↦ ‖M (j + 1) ω' - M j ω'‖ ^ 2) μ :=
        ((hL2 (j + 1)).sub (hL2 j)).integrable_norm_pow (by norm_num)
      exact (condExp_cond_ae_eq (ℱ.le j) hA_j hA_ne hsq_int).symm.le
  filter_upwards [ae_all_iff.mpr hterm] with ω hω
  simp only [predictableQuadVariation_def]
  exact Finset.sum_le_sum fun j _ ↦ hω j

/-- Freedman crossing bound transferred onto the conditional probability measure `μ[|A]` when
`A ∈ ℱ k`, `M m = 0` on `A` for `m ≤ k`, and `predictableQuadVariation M ℱ μ m ω ≤ v` everywhere.
-/
theorem cond_measureReal_freedman_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m₀} {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ μ) (hL2 : ∀ m, MemLp (M m) 2 μ)
    {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ j ω, M (j + 1) ω - M j ω ≤ b)
    {k : ℕ} {A : Set Ω} (hA : MeasurableSet[ℱ k] A) (hA_ne : μ A ≠ 0)
    (hM_zero : ∀ m ≤ k, ∀ ω ∈ A, M m ω = 0)
    {ε v : ℝ} (hε : 0 ≤ ε) (hv : 0 < v)
    (hPQV_le : ∀ m ω, predictableQuadVariation M ℱ μ m ω ≤ v) :
    (μ[|A]).real {ω | ∃ m : ℕ, ε ≤ M m ω} ≤ Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  have : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure hA_ne
  obtain ⟨hM_cond, hPQV_cond⟩ := supermartingale_cond_of_measurableSet_zero hM hL2 hA hA_ne hM_zero
  have hM0_cond : M 0 =ᵐ[μ[|A]] 0 := by
    filter_upwards [ae_cond_mem (ℱ.le k A hA)] with ω hω
    exact hM_zero 0 (Nat.zero_le k) ω hω
  have hL2_cond : ∀ m, MemLp (M m) 2 (μ[|A]) := fun m ↦ by
    have h2 : MemLp (M m) 2 ((μ A)⁻¹ • μ.restrict A) :=
      ((hL2 m).restrict A).smul_measure (ENNReal.inv_ne_top.mpr hA_ne)
    simpa only [ProbabilityTheory.cond] using h2
  have hfreed := hM_cond.measureReal_exists_ge_and_predictableQuadVariation_le hM0_cond hL2_cond
    hb0 (fun j ↦ ae_of_all _ (hb j)) hε hv
  have hae_sub : {ω | ∃ m : ℕ, ε ≤ M m ω} ≤ᵐ[μ[|A]]
      {ω | ∃ m : ℕ, ε ≤ M m ω ∧ predictableQuadVariation M ℱ (μ[|A]) m ω ≤ v} := by
    filter_upwards [ae_all_iff.mpr hPQV_cond] with ω hω
    rintro ⟨m, hm⟩
    exact ⟨m, hm, (hω m).trans (hPQV_le m ω)⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)).trans hfreed

end SubmartingaleSetupAndCond

end Papers.arxiv_2404_14758
