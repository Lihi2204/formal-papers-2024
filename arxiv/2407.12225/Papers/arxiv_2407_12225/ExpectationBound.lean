module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarpour, Zishun Liu, Yongxin Chen,
   "Probabilistic Reachability Analysis of Stochastic Control Systems", arXiv:2407.12225 (v2),
   https://arxiv.org/abs/2407.12225v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.DiniDeriv
public import Papers.arxiv_2407_12225.SystemRates

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.MultiDriverIto
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Expectation Bound on Stochastic Deviation (`arXiv:2407.12225v2`, Section IV-A)

Section IV-A (`\eqref{eq: dV_t Ito}`–`\eqref{eq:HBP}`): local-martingale supermartingale
expectation lemma, quadratic Itô formula for `‖X_t - x_t‖^2`, incremental expectation bound,
upper right Dini derivative bound `\eqref{eq: dE}`, squared deviation expectation bound
`\eqref{eq: E-bound}`, and Markov tail bound `\eqref{eq:HBP}`.

## Main declarations

* `Papers.arxiv_2407_12225.multiLocalIto_finset_sum`: finite-sum linearity of
  `multiLocalItoIntegral` up to `P`-indistinguishability.
* `Papers.arxiv_2407_12225.integrable_and_integral_le_of_le_add_multiLocalItoIntegral`:
  nonnegative local-martingale supermartingale expectation bound.
* `Papers.arxiv_2407_12225.coord_sub_sde_ae`: coordinatewise SDE of `X_t - x_t`.
* `Papers.arxiv_2407_12225.norm_sq_sub_traj_ito_ae`: quadratic Itô formula `\eqref{eq: dV_t Ito}`.
* `Papers.arxiv_2407_12225.integrable_norm_sq_sub_traj`,
  `Papers.arxiv_2407_12225.expectation_norm_sq_sub_le`: `\eqref{eq: E-bound}`.
* `Papers.arxiv_2407_12225.expectation_norm_sq_sub_add_le`,
  `Papers.arxiv_2407_12225.diniUpper_expectation_norm_sq_le`: `\eqref{eq: dE}`.
* `Papers.arxiv_2407_12225.prob_norm_sub_le_sqrt_markov`: `\eqref{eq:HBP}`.

## Source correspondence

* `main.tex` (`arXiv:2407.12225v2`, Section IV-A):
  * `\eqref{eq: dV_t Ito}`: `norm_sq_sub_traj_ito_ae`.
  * `\eqref{eq: dE}`: `diniUpper_expectation_norm_sq_le`.
  * `\eqref{eq: E-bound}`: `expectation_norm_sq_sub_le`.
  * `\eqref{eq:HBP}`: `prob_norm_sub_le_sqrt_markov`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise Topology

namespace Papers.arxiv_2407_12225

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev IocVol (T : ℝ≥0) := nnvolume.restrict (Set.Ioc 0 T)

private lemma isPred_det {Ω E : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    [NormedAddCommGroup E] (z : ℝ≥0 → E) (hz : Continuous z) :
    IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ z s) :=
  (show StronglyAdapted ℱ (fun s (_ : Ω) ↦ z s) from
    fun _ ↦ stronglyMeasurable_const).isStronglyPredictable_of_continuous fun _ ↦ hz

private lemma sm_norm_sq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ}
    {X : ℝ≥0 → Ω → Euc n} (hX : IsStronglyPredictable ℱ X) {x : ℝ≥0 → Euc n} (hx : Continuous x) :
    StronglyMeasurable (fun q : ℝ≥0 × Ω ↦ ‖X q.1 q.2 - x q.1‖ ^ 2) :=
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  ((continuous_norm.pow 2).comp_stronglyMeasurable (hX.sub (isPred_det x hx))).mono
    ℱ.predictable_le_prod

private lemma isPred_sub_det {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {n : ℕ}
    {X : ℝ≥0 → Ω → Euc n} (hX : IsStronglyPredictable ℱ X) {x : ℝ≥0 → Euc n} (hx : Continuous x) :
    IsStronglyPredictable ℱ (fun s ω ↦ X s ω - x s) := hX.sub (isPred_det x hx)

private lemma isPred_clm {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Z : ℝ≥0 → Ω → E} (hZ : IsStronglyPredictable ℱ Z) (L : E →L[ℝ] F) :
    IsStronglyPredictable ℱ (fun s ω ↦ L (Z s ω)) :=
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; L.continuous.comp_stronglyMeasurable hZ

/-- Finite-sum linearity of `multiLocalItoIntegral` up to `P`-indistinguishability. -/
theorem multiLocalIto_finset_sum {κ ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (s : Finset κ) {H : κ → ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ k ∈ s, ∀ j, LocallyBrownianIntegrable ℱ P (H k j)) :
    multiLocalItoIntegral hB (fun j t ω ↦ ∑ k ∈ s, H k j t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ k ∈ s, multiLocalItoIntegral hB (H k) t ω := by
  classical
  have hloc (s' : Finset κ) (hs' : ∀ k ∈ s', ∀ j, LocallyBrownianIntegrable ℱ P (H k j)) (j : ι) :
      LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ k ∈ s', H k j t ω) := by
    induction s' using Finset.induction_on with
    | empty => simpa using (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)
        (ξ := fun _ ↦ (0 : ℝ))).mpr stronglyMeasurable_zero
    | insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]; exact (hs' a (Finset.mem_insert_self a u) j).add
        (ih fun k hk ↦ hs' k (Finset.mem_insert_of_mem hk))
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [ae_all_iff.mpr fun j ↦
      (hB.coord_isFilteredPreBrownianReal j).localItoIntegral_zero_indist (hc j)] with ω hω t
    simp only [Finset.sum_empty, multiLocalItoIntegral_apply]
    exact Finset.sum_eq_zero fun j _ ↦ hω j t
  | insert a s' ha ih =>
    have hadd : multiLocalItoIntegral hB (fun j t ω ↦ H a j t ω + ∑ k ∈ s', H k j t ω) ≡ᵐ[P]
        fun t ω ↦ multiLocalItoIntegral hB (H a) t ω +
          multiLocalItoIntegral hB (fun j t ω ↦ ∑ k ∈ s', H k j t ω) t ω := by
      filter_upwards [ae_all_iff.mpr fun j ↦
        (hB.coord_isFilteredPreBrownianReal j).localItoIntegral_add_indist (hc j)
          (hH a (Finset.mem_insert_self a s') j)
          (hloc s' (fun k hk ↦ hH k (Finset.mem_insert_of_mem hk)) j)] with ω hω t
      simp only [multiLocalItoIntegral_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hω j t
    filter_upwards [hadd, ih fun k hk ↦ hH k (Finset.mem_insert_of_mem hk)] with ω h1 h2 t
    simp_rw [Finset.sum_insert ha]; rw [h1 t, h2 t]

/-- Nonnegative local-martingale supermartingale expectation bound. -/
theorem integrable_and_integral_le_of_le_add_multiLocalItoIntegral {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun s ↦ W j s ω))
    {Y : ℝ≥0 → Ω → ℝ} (hY_pred : IsStronglyPredictable ℱ Y)
    (hY_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Y s ω)) {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ j, LocallyBrownianIntegrable ℱ P (H j)) {t : ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ᵐ ω ∂P, ∀ s ≤ t, 0 ≤ Y s ω ∧ Y s ω ≤ C + multiLocalItoIntegral hW H s ω) :
    Integrable (Y t) P ∧ ∫ ω, Y t ω ∂P ≤ C := by
  classical
  have := hW.isProbabilityMeasure
  choose τ hτ_loc _ _ hτ_bi using fun j ↦ (hH j).exists_isLocalizingSequence_brownianIntegrable
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun k ω ↦ Finset.univ.inf fun j ↦ τ j k ω
  have hlt {k : ℕ} {ω : Ω} {a : WithTop ℝ≥0} : a < σ k ω ↔ a < ⊤ ∧ ∀ j, a < τ j k ω := by
    by_cases ha : a = ⊤
    · subst ha; simp [not_top_lt]
    · simp only [ha, lt_top_iff_ne_top, ne_eq, not_false_eq_true, true_and]
      refine ⟨fun h j ↦ h.trans_le (Finset.inf_le (Finset.mem_univ j)), fun h ↦ ?_⟩
      by_cases hne : (Finset.univ : Finset ι).Nonempty
      · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j ↦ τ j k ω) hne
        have hinf : σ k ω = τ j₀ k ω := le_antisymm (Finset.inf_le (Finset.mem_univ j₀))
          (Finset.le_inf fun j _ ↦ hj₀ j (Finset.mem_univ j))
        exact hinf.symm ▸ h j₀
      · simp [σ, Finset.not_nonempty_iff_eq_empty.mp hne, lt_top_iff_ne_top.mpr ha]
  have hσ_stop (k : ℕ) : IsStoppingTime ℱ (σ k) := fun s ↦ by
    rw [show {ω | σ k ω ≤ (s : WithTop ℝ≥0)} = ⋃ j, {ω | τ j k ω ≤ (s : WithTop ℝ≥0)} by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h ↦ by_contra fun hno ↦ (hlt.mpr ⟨WithTop.coe_lt_top s,
        fun j ↦ lt_of_not_ge fun hj ↦ hno ⟨j, hj⟩⟩).not_ge h,
        fun ⟨j, hj⟩ ↦ (Finset.inf_le (Finset.mem_univ j)).trans hj⟩]
    exact MeasurableSet.iUnion fun j ↦ (hτ_loc j).isStoppingTime k s
  have hσ_top : ∀ᵐ ω ∂P, Tendsto (fun k ↦ σ k ω) atTop (𝓝 ⊤) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hτ_loc j).tendsto_top] with ω hω
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun _ h ↦ absurd h not_top_lt⟩
    filter_upwards [Filter.eventually_all.mpr fun j ↦ (tendsto_order.mp (hω j)).1 a ha]
      with k hk using hlt.mpr ⟨ha, hk⟩
  have hHσ (k : ℕ) (j : ι) : BrownianIntegrable ℱ P
      (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ σ k ω then H j s ω else 0) := by
    rw [show (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ σ k ω then H j s ω else 0) =
        fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ σ k ω then
          (if (s : WithTop ℝ≥0) ≤ τ j k ω then H j s ω else 0) else 0 by
      ext s ω; by_cases h : (s : WithTop ℝ≥0) ≤ σ k ω
      · rw [ite_eq_left h, ite_eq_left h,
          ite_eq_left (h.trans (Finset.inf_le (Finset.mem_univ j)))]
      · rw [ite_eq_right h, ite_eq_right h]]
    exact (hτ_bi j k).ite_le (hσ_stop k)
  let Yk (k : ℕ) : Ω → ℝ := stoppedProcess Y (σ k) t
  have hYk_m (k : ℕ) : StronglyMeasurable (Yk k) :=
    ((hY_pred.isStronglyProgressive.stoppedProcess (hσ_stop k)).stronglyAdapted t).mono (ℱ.le t)
  have hYk_lint (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (Yk k ω) ∂P ≤ ENNReal.ofReal C := by
    let Mk := indepMultiIto hW (fun j s ω ↦ if (s : WithTop ℝ≥0) ≤ σ k ω then H j s ω else 0) t
    have hMk : Integrable Mk P := (hW.martingale_indepMultiIto hc (hHσ k)).integrable t
    have hle_k : ∀ᵐ ω ∂P, 0 ≤ Yk k ω ∧ Yk k ω ≤ C + Mk ω := by
      filter_upwards [hle, (hW.stoppedProcess_multiLocalItoIntegral_indist hc hH
        (hσ_stop k)).ae_eq_eval t, (hW.multiLocalItoIntegral_eq_indepMultiIto_indist hc
        (hHσ k)).ae_eq_eval t] with ω hω hstop hloc
      have hM : stoppedProcess (multiLocalItoIntegral hW H) (σ k) t ω = Mk ω := hstop.trans hloc
      rcases le_or_gt (t : WithTop ℝ≥0) (σ k ω) with ht | ht
      · rw [show Yk k ω = Y t ω from stoppedProcess_eq_of_le ht,
          stoppedProcess_eq_of_le ht] at *; exact hM ▸ hω t le_rfl
      · lift σ k ω to ℝ≥0 using ne_top_of_lt ht with s hs
        have hY : Yk k ω = Y s ω := by
          dsimp only [Yk, stoppedProcess]; rw [← hs, min_eq_right ht.le]; rfl
        have hMs : stoppedProcess (multiLocalItoIntegral hW H) (σ k) t ω =
            multiLocalItoIntegral hW H s ω := by
          dsimp only [stoppedProcess]; rw [← hs, min_eq_right ht.le]; rfl
        rw [hY, ← hM, hMs]; exact hω s (WithTop.coe_le_coe.mp ht.le)
    have hCM : Integrable (fun ω ↦ C + Mk ω) P := (integrable_const C).add hMk
    have hYk_i : Integrable (Yk k) P := hCM.mono' (hYk_m k).aestronglyMeasurable
      (hle_k.mono fun ω ⟨h0, hle'⟩ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hle')
    rw [← ofReal_integral_eq_lintegral_ofReal hYk_i (hle_k.mono fun _ h ↦ h.1)]
    refine ENNReal.ofReal_le_ofReal
      ((integral_mono_ae hYk_i hCM (hle_k.mono fun _ h ↦ h.2)).trans_eq
        (by change ∫ ω, ((fun _ ↦ C) ω + Mk ω) ∂P = C
            rw [integral_add (integrable_const C) hMk, integral_const, probReal_univ, smul_eq_mul,
              one_mul, hW.integral_indepMultiIto_eq_zero hc (hHσ k) t, add_zero]))
  have hlim : ∀ᵐ ω ∂P, ENNReal.ofReal (Y t ω) = liminf (fun k ↦ ENNReal.ofReal (Yk k ω)) atTop := by
    filter_upwards [hσ_top, hY_cont] with ω htop _
    refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
    filter_upwards [(tendsto_order.mp htop).1 (t : WithTop ℝ≥0) (WithTop.coe_lt_top t)] with k hk
    dsimp only [Yk]; rw [stoppedProcess_eq_of_le hk.le]
  have hfatou : ∫⁻ ω, ENNReal.ofReal (Y t ω) ∂P ≤ ENNReal.ofReal C :=
    (lintegral_congr_ae hlim).trans_le <| (lintegral_liminf_le' fun k ↦
      (hYk_m k).measurable.ennreal_ofReal.aemeasurable).trans <|
      (liminf_le_liminf (Eventually.of_forall hYk_lint)).trans_eq (liminf_const _)
  have hnn : ∀ᵐ ω ∂P, 0 ≤ Y t ω := hle.mono fun ω hω ↦ (hω t le_rfl).1
  have hint : Integrable (Y t) P :=
    ⟨((hY_pred.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr <| (lintegral_congr_ae (hnn.mono fun _ h ↦
        Real.eNorm_eq_ofReal h)).trans_le hfatou |>.trans_lt ENNReal.ofReal_lt_top⟩
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hC).mp
    ((ofReal_integral_eq_lintegral_ofReal hint hnn).symm ▸ hfatou)⟩

private lemma ae_drift_int {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P} {f : Euc n → Euc p → ℝ≥0 → Euc n}
    {g : ℝ≥0 → Euc n → Matrix (Fin n) (Fin m) ℝ} {u : ℝ≥0 → Euc p} {x₀ : Euc n}
    {X : ℝ≥0 → Ω → Euc n} (hX : IsStochTrajectory hW f g u x₀ X) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ f (X s ω) (u s) s) (Set.Iic T) nnvolume := by
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦ hX.ae_integrableOn_drift N] with ω hω T
  obtain ⟨N, hTN⟩ := exists_nat_ge T; exact (hω N).mono_set (Set.Iic_subset_Iic.mpr hTN)

private lemma ae_quad_drift_int {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P} {f : Euc n → Euc p → ℝ≥0 → Euc n}
    {g : ℝ≥0 → Euc n → Matrix (Fin n) (Fin m) ℝ} {u : ℝ≥0 → Euc p} {x₀ : Euc n}
    {x : ℝ≥0 → Euc n} {X : ℝ≥0 → Ω → Euc n} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ 2 * ⟪X s ω - x s, f (X s ω) (u s) s - f (x s) (u s) s⟫_ℝ +
        Matrix.trace ((g s (X s ω))ᵀ * g s (X s ω))) (Set.Iic T) nnvolume := by
  filter_upwards [hX.ae_continuous, ae_drift_int hX, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    (hX.locallyBrownianIntegrable_diffusion i j).ae_integrableOn_sq] with ω hcX hdrift hgsq
  have hd : IntegrableOn (fun s ↦ f (X s ω) (u s) s - f (x s) (u s) s) (Set.Icc 0 T) nnvolume := by
    rw [IntegrableOn, nnvolume_restrict_Icc_eq_Iic]; exact (hdrift T).sub (hx.integrableOn T)
  have hcZ := (hcX.sub hx.continuous).continuousOn (s := Set.Icc 0 T)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcZ.norm
  have h1 : IntegrableOn (fun s ↦ 2 * ⟪X s ω - x s, f (X s ω) (u s) s - f (x s) (u s) s⟫_ℝ)
      (Set.Iic T) nnvolume := by
    rw [IntegrableOn, ← nnvolume_restrict_Icc_eq_Iic, ← IntegrableOn]
    refine (hd.norm.const_mul (2 * max M 0)).mono'
      (((hcZ.aestronglyMeasurable measurableSet_Icc).inner hd.aestronglyMeasurable).const_mul 2)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    have hMs : ‖X s ω - x s‖ ≤ max M 0 :=
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM s hs)).trans (le_max_left M 0)
    nlinarith [abs_real_inner_le_norm (X s ω - x s) (f (X s ω) (u s) s - f (x s) (u s) s),
      norm_nonneg (f (X s ω) (u s) s - f (x s) (u s) s)]
  have h2 : IntegrableOn (fun s ↦ Matrix.trace ((g s (X s ω))ᵀ * g s (X s ω)))
      (Set.Iic T) nnvolume := by
    simp_rw [trace_transpose_mul_self_eq_sum_sq]; rw [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hgsq i j T
  exact h1.add h2

/-- Coordinatewise integral SDE representation of the deviation `X t - x t`. -/
theorem coord_sub_sde_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory f u x₀ x) (hX : IsStochTrajectory hW f g u x₀ X) (i : Fin n) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (X t ω - x t).ofLp i = (X 0 ω - x 0).ofLp i +
      multiLocalItoIntegral hW (fun j s ω' ↦ g s (X s ω') i j) t ω +
      ∫ s in Set.Iic t, (f (X s ω) (u s) s - f (x s) (u s) s).ofLp i ∂nnvolume := by
  let proj : StrongDual ℝ (Euc n) := EuclideanSpace.proj (𝕜 := ℝ) i
  filter_upwards [hX.ae_eq_sde, hX.X_zero_ae_eq, ae_drift_int hX] with ω hsde h0 hdrift t
  have hsub := integral_sub (proj.integrable_comp (hdrift t).integrable)
    (proj.integrable_comp (hx.integrableOn t).integrable)
  simp only [proj, EuclideanSpace.coe_proj] at hsub
  rw [show ∫ s in Set.Iic t, (f (X s ω) (u s) s - f (x s) (u s) s).ofLp i ∂nnvolume = _ from hsub,
    show (X t ω - x t).ofLp i = (X t ω).ofLp i - (x t).ofLp i from rfl,
    show (X 0 ω - x 0).ofLp i = 0 by simp [h0, hx.init_eq], hsde t i, hx.ofLp_eq_add_integral t i]
  ring

/-- Equation `\eqref{eq: dV_t Ito}`: quadratic Itô formula for `V_t = ‖X_t - x_t‖ ^ 2`. -/
theorem norm_sq_sub_traj_ito_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsDetTrajectory f u x₀ x) (hX : IsStochTrajectory hW f g u x₀ X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ‖X t ω - x t‖ ^ 2 = multiLocalItoIntegral hW
      (fun j s ω' ↦ 2 * ∑ i : Fin n, (X s ω' - x s).ofLp i * g s (X s ω') i j) t ω +
      ∫ s in Set.Iic t, (2 * ⟪X s ω - x s, f (X s ω) (u s) s - f (x s) (u s) s⟫_ℝ +
        Matrix.trace ((g s (X s ω))ᵀ * g s (X s ω))) ∂nnvolume := by
  have := hW.isProbabilityMeasure
  have hZ_pred := isPred_sub_det hX.isStronglyPredictable hx.continuous
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω - x s) :=
    hX.ae_continuous.mono fun _ h ↦ h.sub hx.continuous
  have hZi_ito (i : Fin n) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ((X t ω - x t).ofLp i) ^ 2 =
      multiLocalItoIntegral hW (fun j s ω' ↦ 2 * (X s ω' - x s).ofLp i * g s (X s ω') i j) t ω +
      ∫ s in Set.Iic t, (2 * (X s ω - x s).ofLp i * (f (X s ω) (u s) s - f (x s) (u s) s).ofLp i +
        ∑ j : Fin m, (g s (X s ω) i j) ^ 2) ∂nnvolume := by
    let proj : StrongDual ℝ (Euc n) := EuclideanSpace.proj (𝕜 := ℝ) i
    have hito := hW.ito_formula_contDiff_predictable_all_time hX.continuous_driver
      (contDiff_id.pow 2 : ContDiff ℝ 2 (fun z : ℝ ↦ z ^ 2)) (isPred_clm hZ_pred proj)
      (hZ_cont.mono fun _ hω ↦ proj.continuous.comp hω)
      (fun j ↦ hX.locallyBrownianIntegrable_diffusion i j)
      (fun T ↦ hX.ae_integrableOn_drift T |>.mono fun ω hω ↦
        proj.integrable_comp (hω.sub (hx.integrableOn T)).integrable) (coord_sub_sde_ae hx hX i)
    have hd1 : deriv (fun z : ℝ ↦ z ^ 2) = fun z ↦ 2 * z := by ext z; simp
    have hd2 : deriv (fun z : ℝ ↦ 2 * z) = fun _ ↦ (2 : ℝ) := by ext z; simp
    filter_upwards [hito, hX.X_zero_ae_eq] with ω hω h0 t
    have ht := hω t; simp only [id_eq, hd1, hd2, proj, EuclideanSpace.coe_proj, Pi.sub_apply] at ht
    rw [show ((X 0 ω - x 0).ofLp i) ^ 2 = 0 by simp [h0, hx.init_eq], sub_zero] at ht
    simpa only [mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] using ht
  have hH_loc (i : Fin n) (j : Fin m) : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ 2 * (X s ω - x s).ofLp i * g s (X s ω) i j) :=
    (((hX.locallyBrownianIntegrable_diffusion i j).mul_continuous_predictable
      (isPred_clm hZ_pred (EuclideanSpace.proj (𝕜 := ℝ) i))
      (hZ_cont.mono fun _ hω ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hω)).const_mul 2
      ).congr_prod ((isPred_clm hZ_pred (EuclideanSpace.proj (𝕜 := ℝ) i) |>.const_mul 2).mul
        (hX.locallyBrownianIntegrable_diffusion i j).isStronglyPredictable)
        (fun _ ↦ .of_forall fun _ ↦ by simp [mul_assoc])
  have hsum_ito := multiLocalIto_finset_sum hW hX.continuous_driver Finset.univ
    (H := fun (i : Fin n) (j : Fin m) s ω ↦ 2 * (X s ω - x s).ofLp i * g s (X s ω) i j)
    (fun i _ j ↦ hH_loc i j)
  have hterm_int : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ i : Fin n, IntegrableOn (fun s ↦ 2 * (X s ω - x s).ofLp i *
      (f (X s ω) (u s) s - f (x s) (u s) s).ofLp i + ∑ j : Fin m, (g s (X s ω) i j) ^ 2)
      (Set.Iic t) nnvolume := by
    filter_upwards [hZ_cont, ae_drift_int hX, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      (hX.locallyBrownianIntegrable_diffusion i j).ae_integrableOn_sq] with ω hcZ hdrift hgsq t i
    have hmul := integrableOn_mul_continuousOn_Iic ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
      ((hdrift t).sub (hx.integrableOn t)).integrable) ((continuous_const (y := (2 : ℝ))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hcZ)).continuousOn
    have hsq : IntegrableOn (fun s ↦ ∑ j : Fin m, (g s (X s ω) i j) ^ 2) (Set.Iic t) nnvolume := by
      rw [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]
      exact integrable_finsetSum Finset.univ fun j _ ↦ hgsq i j t
    exact (hmul.congr_fun (fun s _ ↦ by simp [EuclideanSpace.coe_proj]; ring)
      measurableSet_Iic).add hsq
  filter_upwards [ae_all_iff.mpr hZi_ito, hsum_ito, hterm_int] with ω hZi hsum hint t
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, hZi _ t, Finset.sum_add_distrib]
  have hM : (∑ i : Fin n, multiLocalItoIntegral hW (fun j s ω' ↦ 2 * (X s ω' - x s).ofLp i *
        g s (X s ω') i j) t ω) = multiLocalItoIntegral hW
      (fun j s ω' ↦ 2 * ∑ i : Fin n, (X s ω' - x s).ofLp i * g s (X s ω') i j) t ω := by
    rw [← hsum t]; exact congrArg (fun H ↦ multiLocalItoIntegral hW H t ω)
      (by ext j s ω'; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring)
  have hD : (∑ i : Fin n, ∫ s in Set.Iic t, (2 * (X s ω - x s).ofLp i *
        (f (X s ω) (u s) s - f (x s) (u s) s).ofLp i + ∑ j : Fin m, (g s (X s ω) i j) ^ 2)
        ∂nnvolume) = ∫ s in Set.Iic t, (2 * ⟪X s ω - x s, f (X s ω) (u s) s - f (x s) (u s) s⟫_ℝ +
        Matrix.trace ((g s (X s ω))ᵀ * g s (X s ω))) ∂nnvolume := by
    rw [← integral_finsetSum Finset.univ fun i _ ↦ (hint t i).integrable]
    refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    rw [Finset.sum_add_distrib, trace_transpose_mul_self_eq_sum_sq, PiLp.inner_apply,
      Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply]; ring
  rw [hM, hD]

private lemma lbi_norm_sq_diff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredIndepPreBrownian ℱ W P} {f : Euc n → Euc p → ℝ≥0 → Euc n}
    {g : ℝ≥0 → Euc n → Matrix (Fin n) (Fin m) ℝ} {u : ℝ≥0 → Euc p} {x₀ : Euc n}
    {x : ℝ≥0 → Euc n} {X : ℝ≥0 → Ω → Euc n} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) (j : Fin m) : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ 2 * ∑ i : Fin n, (X s ω - x s).ofLp i * g s (X s ω) i j) := by
  classical
  have := hW.isProbabilityMeasure
  have hZ_pred := isPred_sub_det hX.isStronglyPredictable hx.continuous
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω - x s) :=
    hX.ae_continuous.mono fun _ h ↦ h.sub hx.continuous
  have hsum : ∀ s : Finset (Fin n), LocallyBrownianIntegrable ℱ P
      (fun t ω ↦ ∑ i ∈ s, (X t ω - x t).ofLp i * g t (X t ω) i j) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)
        (ξ := fun _ ↦ (0 : ℝ))).mpr stronglyMeasurable_zero
    | insert i s' hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ((hX.locallyBrownianIntegrable_diffusion i j).mul_continuous_predictable
        (isPred_clm hZ_pred (EuclideanSpace.proj (𝕜 := ℝ) i))
        (hZ_cont.mono fun _ hω ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hω)).add ih
  have h2 := (hsum Finset.univ).const_mul 2
  exact h2.congr_prod h2.isStronglyPredictable (fun _ ↦ .of_forall fun _ ↦ rfl)

private lemma int_and_exp_norm_sq_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {f : Euc n → Euc p → ℝ≥0 → Euc n}
    {g : ℝ≥0 → Euc n → Matrix (Fin n) (Fin m) ℝ} {𝒰 : Set (Euc p)} {c σ : ℝ≥0 → ℝ}
    (hA : HasBoundedSystemRates f g 𝒰 c σ) {u : ℝ≥0 → Euc p} (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {x₀ : Euc n} {x : ℝ≥0 → Euc n} {X : ℝ≥0 → Ω → Euc n} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) (t : ℝ≥0) :
    Integrable (fun ω ↦ ‖X t ω - x t‖ ^ 2) P ∧
      ∫ ω, ‖X t ω - x t‖ ^ 2 ∂P ≤ (n : ℝ) * varianceFactor c σ t := by
  by_cases hn : n = 0
  · subst hn
    have h0 : (fun ω ↦ ‖X t ω - x t‖ ^ 2) = 0 := by ext ω; simp [Subsingleton.elim (X t ω) (x t)]
    simp [h0]
  · have : NeZero n := ⟨hn⟩
    let V : ℝ≥0 → Ω → ℝ := fun s ω ↦ ‖X s ω - x s‖ ^ 2
    let H : Fin m → ℝ≥0 → Ω → ℝ :=
      fun j s ω ↦ 2 * ∑ i : Fin n, (X s ω - x s).ofLp i * g s (X s ω) i j
    let b : ℝ≥0 → Ω → ℝ := fun s ω ↦ 2 * ⟪X s ω - x s, f (X s ω) (u s) s - f (x s) (u s) s⟫_ℝ +
      Matrix.trace ((g s (X s ω))ᵀ * g s (X s ω))
    have hV_pred : IsStronglyPredictable ℱ V :=
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      (continuous_norm.pow 2).comp_stronglyMeasurable
        (isPred_sub_det hX.isStronglyPredictable hx.continuous)
    have hV_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ V s ω) :=
      hX.ae_continuous.mono fun _ hω ↦ (hω.sub hx.continuous).norm.pow 2
    have hH_loc := lbi_norm_sq_diff hx hX
    have hV_exp := hW.exp_integral_mul_semimartingale_all_time hX.continuous_driver
      (c := fun s ↦ -2 * c s) (fun S ↦ (hA.integrable_c S).const_mul (-2))
      (fun s ↦ (hV_pred.stronglyAdapted s).measurable) hV_cont hH_loc
      (ae_quad_drift_int hx hX) <| by
        filter_upwards [norm_sq_sub_traj_ito_ae hW hx hX, hX.X_zero_ae_eq] with ω hω h0 s
        rw [show V 0 ω = 0 by simp [V, h0, hx.init_eq], zero_add]; exact hω s
    let α : ℝ≥0 → ℝ := fun s ↦ Real.exp (-2 * rateIntegral c s)
    have hα_eq (s : ℝ≥0) : Real.exp (∫ r in Set.Iic s, -2 * c r ∂nnvolume) = α s := by
      rw [integral_const_mul, ← rateIntegral_def]
    have hα_cont : Continuous α :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_rateIntegral hA.integrable_c))
    let Y : ℝ≥0 → Ω → ℝ := fun s ω ↦ α s * V s ω
    let C : ℝ := ∫ s in Set.Iic t, (n : ℝ) * (σ s) ^ 2 * α s ∂nnvolume
    have hRHS_int : IntegrableOn (fun v ↦ (n : ℝ) * (σ v) ^ 2 * α v) (Set.Iic t) nnvolume :=
      IntegrableOn.congr_fun ((integrableOn_sigma_sq_mul_exp_neg_rateIntegral hA.integrable_c
        hA.integrable_sigma_sq t).const_mul (n : ℝ)) (fun v _ ↦ by dsimp only [α]; ring)
        measurableSet_Iic
    have hY_le : ∀ᵐ ω ∂P, ∀ s ≤ t, 0 ≤ Y s ω ∧
        Y s ω ≤ C + multiLocalItoIntegral hW (fun j s ω ↦ α s * H j s ω) s ω := by
      filter_upwards [hV_exp, hX.X_zero_ae_eq, hV_cont, ae_quad_drift_int hx hX t]
        with ω hω h0 hcV hbt s hst
      refine ⟨mul_nonneg (Real.exp_nonneg _) (sq_nonneg _), ?_⟩
      have hs := hω s; rw [show V 0 ω = 0 by simp [V, h0, hx.init_eq], sub_zero] at hs
      rw [hα_eq s, show (fun j r ω' ↦ Real.exp (∫ v in Set.Iic r, -2 * c v ∂nnvolume) * H j r ω') =
        fun j r ω' ↦ α r * H j r ω' by ext j r ω'; rw [hα_eq r]] at hs
      have hsub : Set.Iic s ⊆ Set.Iic t := Set.Iic_subset_Iic.mpr hst
      have h1 : IntegrableOn (fun r ↦ -2 * c r * (α r * V r ω)) (Set.Iic s) nnvolume :=
        IntegrableOn.congr_fun ((integrableOn_mul_continuousOn_Iic
          ((hA.integrable_c t).mono_set hsub) (hα_cont.mul hcV).continuousOn).const_mul (-2))
          (fun _ _ ↦ by dsimp [Pi.mul_apply]; ring) measurableSet_Iic
      have h2 : IntegrableOn (fun r ↦ α r * b r ω) (Set.Iic s) nnvolume :=
        (integrableOn_mul_continuousOn_Iic (hbt.mono_set hsub) hα_cont.continuousOn).congr_fun
          (fun _ _ ↦ by ring) measurableSet_Iic
      have hLHS_int : IntegrableOn (fun r ↦ Real.exp (∫ v in Set.Iic r, -2 * c v ∂nnvolume) *
            ((-2 * c r) * V r ω + b r ω)) (Set.Iic s) nnvolume :=
        (h1.add h2).congr_fun (fun r _ ↦ by dsimp [Pi.add_apply]; rw [hα_eq r]; ring)
          measurableSet_Iic
      have hint_le : (∫ r in Set.Iic s, Real.exp (∫ v in Set.Iic r, -2 * c v ∂nnvolume) *
          ((-2 * c r) * V r ω + b r ω) ∂nnvolume) ≤ C :=
        (setIntegral_mono_on hLHS_int (hRHS_int.mono_set hsub) measurableSet_Iic fun v _ ↦ by
          rw [hα_eq v]
          have h1 := mul_le_mul_of_nonneg_left
            (hA.inner_drift_sub_le (t := v) (hu_mem v) (X v ω) (x v)) zero_le_two
          have h2 := hA.trace_transpose_mul_le v (X v ω)
          have hle_b : (-2 * c v) * V v ω + b v ω ≤ (n : ℝ) * (σ v) ^ 2 := by
            dsimp only [V, b]; linarith
          exact (mul_le_mul_of_nonneg_left hle_b (Real.exp_nonneg _)).trans_eq (mul_comm _ _)).trans
            (setIntegral_mono_set hRHS_int (Eventually.of_forall fun _ ↦ by positivity)
              (Eventually.of_forall hsub))
      change Y s ω = _ at hs; linarith
    have hY_pred : IsStronglyPredictable ℱ Y := (isPred_det α hα_cont).mul hV_pred
    obtain ⟨hYt_int, hYt_le⟩ := integrable_and_integral_le_of_le_add_multiLocalItoIntegral hW
      hX.continuous_driver hY_pred
      (hV_cont.mono fun _ h ↦ hα_cont.mul h)
      (fun j ↦ locallyBrownianIntegrable_mul_continuous hα_cont (hH_loc j))
      (integral_nonneg fun s ↦ by positivity) hY_le
    have hV_eq : (fun ω ↦ ‖X t ω - x t‖ ^ 2) = fun ω ↦ Real.exp (2 * rateIntegral c t) * Y t ω := by
      ext ω; dsimp only [Y, α, V]; rw [← mul_assoc, ← Real.exp_add,
        show 2 * rateIntegral c t + -2 * rateIntegral c t = 0 by ring, Real.exp_zero, one_mul]
    have hC_eq : Real.exp (2 * rateIntegral c t) * C = (n : ℝ) * varianceFactor c σ t := by
      dsimp only [C, α]
      rw [varianceFactor_def, show (∫ s in Set.Iic t, (n : ℝ) * (σ s) ^ 2 *
          Real.exp (-2 * rateIntegral c s) ∂nnvolume) = (n : ℝ) * ∫ s in Set.Iic t,
          (σ s) ^ 2 * Real.exp (-2 * rateIntegral c s) ∂nnvolume by
        simp_rw [mul_assoc]; exact integral_const_mul _ _]
      ring
    rw [hV_eq]; refine ⟨hYt_int.const_mul _, ?_⟩; rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hYt_le (Real.exp_nonneg _)).trans_eq hC_eq

/-- Integrability of the squared stochastic deviation `ω ↦ ‖X t ω - x t‖ ^ 2`. -/
theorem integrable_norm_sq_sub_traj {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ} (hA : HasBoundedSystemRates f g 𝒰 c σ)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) (t : ℝ≥0) :
    Integrable (fun ω ↦ ‖X t ω - x t‖ ^ 2) P := (int_and_exp_norm_sq_sub_le hW hA hu_mem hx hX t).1

/-- Equation `\eqref{eq: E-bound}`: `\mathbb{E}[\|X_t - x_t\|^2] \le n \Psi_t`. -/
theorem expectation_norm_sq_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ} (hA : HasBoundedSystemRates f g 𝒰 c σ)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) (t : ℝ≥0) :
    ∫ ω, ‖X t ω - x t‖ ^ 2 ∂P ≤ (n : ℝ) * varianceFactor c σ t :=
  (int_and_exp_norm_sq_sub_le hW hA hu_mem hx hX t).2

private lemma integrableOn_abs_c_vf {c σ : ℝ≥0 → ℝ} (hc : ∀ T, IntegrableOn c (Set.Iic T) nnvolume)
    (hσ : ∀ T, IntegrableOn (fun s ↦ (σ s) ^ 2) (Set.Iic T) nnvolume) (n : ℕ) (T : ℝ≥0) :
    IntegrableOn (fun s ↦ 2 * |c s| * ((n : ℝ) * varianceFactor c σ s)) (Set.Iic T) nnvolume :=
  IntegrableOn.congr_fun ((integrableOn_mul_continuousOn_Iic (hc T).norm
    (continuous_varianceFactor hc hσ).continuousOn).const_mul (2 * (n : ℝ)))
    (fun _ _ ↦ by rw [Real.norm_eq_abs]; ring) measurableSet_Iic

private lemma bi_norm_sq_sub_diff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {f : Euc n → Euc p → ℝ≥0 → Euc n}
    {g : ℝ≥0 → Euc n → Matrix (Fin n) (Fin m) ℝ} {𝒰 : Set (Euc p)} {c σ : ℝ≥0 → ℝ}
    (hA : HasBoundedSystemRates f g 𝒰 c σ) {u : ℝ≥0 → Euc p} (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {x₀ : Euc n} {x : ℝ≥0 → Euc n} {X : ℝ≥0 → Ω → Euc n} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) (j : Fin m) : BrownianIntegrable ℱ P
      (fun s ω ↦ 2 * ∑ i : Fin n, (X s ω - x s).ofLp i * g s (X s ω) i j) := by
  have := hW.isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ 2 * ∑ i : Fin n, (X s ω - x s).ofLp i * g s (X s ω) i j
  have hH_loc := lbi_norm_sq_diff hx hX j; refine ⟨hH_loc.isStronglyPredictable, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hm : AEStronglyMeasurable (Function.uncurry H) ((IocVol T).prod P) :=
    (hH_loc.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  have hV_sm := sm_norm_sq_sub hX.isStronglyPredictable hx.continuous
  have hσ_sm : AEStronglyMeasurable (fun q : ℝ≥0 × Ω ↦ (σ q.1) ^ 2) ((IocVol T).prod P) :=
    ((hA.integrable_sigma_sq T).aestronglyMeasurable.mono_measure
      (by rw [nnvolume_restrict_Iic_eq_Ioc])).comp_fst
  calc ∫⁻ q : ℝ≥0 × Ω, ‖H q.1 q.2 ^ 2‖ₑ ∂((IocVol T).prod P)
    _ ≤ ∫⁻ q : ℝ≥0 × Ω, ENNReal.ofReal (4 * (σ q.1) ^ 2 * ‖X q.1 q.2 - x q.1‖ ^ 2)
          ∂((IocVol T).prod P) := lintegral_mono fun ⟨s, ω⟩ ↦ by
        rw [Real.eNorm_eq_ofReal (sq_nonneg _)]; refine ENNReal.ofReal_le_ofReal ?_
        have hsingle := Finset.single_le_sum (f := fun k : Fin m ↦
            (∑ i : Fin n, (X s ω - x s).ofLp i * g s (X s ω) i k) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        dsimp only [H]; rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
        nlinarith [hsingle.trans (hA.sum_mulVec_diffusion_sq_le s (X s ω) (X s ω - x s))]
    _ = ∫⁻ s, ∫⁻ ω, ENNReal.ofReal (4 * (σ s) ^ 2 * ‖X s ω - x s‖ ^ 2) ∂P ∂(IocVol T) :=
        lintegral_prod _ ((aestronglyMeasurable_const.mul hσ_sm).mul
          hV_sm.aestronglyMeasurable).aemeasurable.ennreal_ofReal
    _ ≤ ∫⁻ s, ENNReal.ofReal (4 * (n : ℝ) * ((σ s) ^ 2 * varianceFactor c σ s)) ∂(IocVol T) :=
        lintegral_mono fun s ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_norm_sq_sub_traj hW hA hu_mem
            hx hX s).const_mul _) (Eventually.of_forall fun _ ↦ by positivity), integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (by
            nlinarith [expectation_norm_sq_sub_le hW hA hu_mem hx hX s, sq_nonneg (σ s)])
    _ < ∞ := by
        have hint : IntegrableOn (fun s ↦ 4 * (n : ℝ) * ((σ s) ^ 2 * varianceFactor c σ s))
            (Set.Iic T) nnvolume := (integrableOn_mul_continuousOn_Iic (hA.integrable_sigma_sq T)
          (continuous_varianceFactor hA.integrable_c hA.integrable_sigma_sq).continuousOn
          ).const_mul _
        rw [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc] at hint
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (.of_forall fun s ↦ mul_nonneg (by positivity)
            (mul_nonneg (sq_nonneg _) (varianceFactor_nonneg c σ s)))]
        exact ENNReal.ofReal_lt_top

/-- Incremental expectation bound for `‖X_t - x_t‖^2` on `[t, t + h]`. -/
theorem expectation_norm_sq_sub_add_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ} (hA : HasBoundedSystemRates f g 𝒰 c σ)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) (t h : ℝ≥0) :
    ∫ ω, ‖X (t + h) ω - x (t + h)‖ ^ 2 ∂P - ∫ ω, ‖X t ω - x t‖ ^ 2 ∂P ≤ ∫ s in Set.Ioc t (t + h),
      (2 * c s * (∫ ω, ‖X s ω - x s‖ ^ 2 ∂P) + (n : ℝ) * (σ s) ^ 2) ∂nnvolume := by
  by_cases hn : n = 0
  · subst hn; have h0 : ∀ s ω, ‖X s ω - x s‖ ^ 2 = 0 := fun s ω ↦ by
      simp [Subsingleton.elim (X s ω) (x s)]
    simp [h0]
  · have : NeZero n := ⟨hn⟩; have := hW.isProbabilityMeasure
    let V : ℝ≥0 → Ω → ℝ := fun s ω ↦ ‖X s ω - x s‖ ^ 2
    let H : Fin m → ℝ≥0 → Ω → ℝ :=
      fun j s ω ↦ 2 * ∑ i : Fin n, (X s ω - x s).ofLp i * g s (X s ω) i j
    let b : ℝ≥0 → Ω → ℝ := fun s ω ↦ 2 * ⟪X s ω - x s, f (X s ω) (u s) s - f (x s) (u s) s⟫_ℝ +
      Matrix.trace ((g s (X s ω))ᵀ * g s (X s ω))
    let T := t + h; have hH_bi := bi_norm_sq_sub_diff hW hA hu_mem hx hX
    have hM_ind := hW.multiLocalItoIntegral_eq_indepMultiIto_indist hX.continuous_driver hH_bi
    have hM_int (s : ℝ≥0) : Integrable (multiLocalItoIntegral hW H s) P :=
      ((hW.martingale_indepMultiIto hX.continuous_driver hH_bi).integrable s).congr
        (hM_ind.ae_eq_eval s).symm
    have hM_0 (s : ℝ≥0) : ∫ ω, multiLocalItoIntegral hW H s ω ∂P = 0 :=
      (integral_congr_ae (hM_ind.ae_eq_eval s)).trans
        (hW.integral_indepMultiIto_eq_zero hX.continuous_driver hH_bi s)
    let μI := nnvolume.restrict (Set.Ioc t T)
    let U : ℝ≥0 → Ω → ℝ := fun s ω ↦ 2 * c s * V s ω + (n : ℝ) * (σ s) ^ 2
    have hμI : μI ≤ nnvolume.restrict (Set.Iic T) := by
      rw [nnvolume_restrict_Iic_eq_Ioc]
      exact Measure.restrict_mono_set _ (Set.Ioc_subset_Ioc_left zero_le)
    have h1_m : AEStronglyMeasurable (fun q : ℝ≥0 × Ω ↦ 2 * c q.1 * V q.1 q.2) (μI.prod P) :=
      (aestronglyMeasurable_const.mul ((hA.integrable_c T).aestronglyMeasurable.mono_measure
        hμI).comp_fst).mul
        (sm_norm_sq_sub hX.isStronglyPredictable hx.continuous).aestronglyMeasurable
    have hU_prod : Integrable (Function.uncurry U) (μI.prod P) := by
      refine ⟨h1_m.add (aestronglyMeasurable_const.mul ((hA.integrable_sigma_sq
        T).aestronglyMeasurable.mono_measure hμI).comp_fst), hasFiniteIntegral_iff_eNorm.mpr ?_⟩
      have h1_lt : ∫⁻ q : ℝ≥0 × Ω, ‖2 * c q.1 * V q.1 q.2‖ₑ ∂(μI.prod P) < ∞ :=
        calc ∫⁻ q : ℝ≥0 × Ω, ‖2 * c q.1 * V q.1 q.2‖ₑ ∂(μI.prod P)
          _ = ∫⁻ s, ∫⁻ ω, ENNReal.ofReal (2 * |c s| * V s ω) ∂P ∂μI := by
              rw [lintegral_prod _ h1_m.eNorm]
              refine lintegral_congr fun s ↦ lintegral_congr fun ω ↦ ?_
              rw [← eNorm_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos,
                abs_of_nonneg (sq_nonneg (‖X s ω - x s‖)), Real.eNorm_eq_ofReal (by positivity)]
          _ ≤ ∫⁻ s, ENNReal.ofReal (2 * |c s| * ((n : ℝ) * varianceFactor c σ s)) ∂μI :=
              lintegral_mono fun s ↦ by
                rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_norm_sq_sub_traj hW hA
                  hu_mem hx hX s).const_mul _) (Eventually.of_forall fun _ ↦ by positivity),
                  integral_const_mul]
                exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                  (expectation_norm_sq_sub_le hW hA hu_mem hx hX s)
                  (mul_nonneg zero_le_two (abs_nonneg _)))
          _ < ∞ := by
              have hint := (integrableOn_abs_c_vf hA.integrable_c hA.integrable_sigma_sq n
                T).integrable.mono_measure hμI
              rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun s ↦
                mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
                  (mul_nonneg (Nat.cast_nonneg n) (varianceFactor_nonneg c σ s)))]
              exact ENNReal.ofReal_lt_top
      exact ((lintegral_mono fun q ↦ eNorm_add_le _ _).trans_eq
        (lintegral_add_left' h1_m.eNorm _)).trans_lt (ENNReal.add_lt_top.mpr ⟨h1_lt,
          (((hA.integrable_sigma_sq T).const_mul (n : ℝ)).mono_measure hμI
            |>.comp_fst (ν := P)).hasFiniteIntegral⟩)
    have hLHS_le : ∀ᵐ ω ∂P, (V T ω - V t ω) -
        (multiLocalItoIntegral hW H T ω - multiLocalItoIntegral hW H t ω) ≤
          ∫ s in Set.Ioc t T, U s ω ∂nnvolume := by
      filter_upwards [norm_sq_sub_traj_ito_ae hW hx hX, ae_quad_drift_int hx hX T,
        hU_prod.prod_left_ae] with ω hito hbω hUω
      have hb_ioc : IntegrableOn (fun s ↦ b s ω) (Set.Ioc 0 T) nnvolume := by
        rwa [IntegrableOn, ← nnvolume_restrict_Iic_eq_Ioc]
      have hsplit : ∫ s in Set.Iic T, b s ω ∂nnvolume - ∫ s in Set.Iic t, b s ω ∂nnvolume =
          ∫ s in Set.Ioc t T, b s ω ∂nnvolume := by
        rw [nnvolume_restrict_Iic_eq_Ioc, nnvolume_restrict_Iic_eq_Ioc,
          ← Set.Ioc_union_Ioc_eq_Ioc zero_le le_self_add,
          setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
            (hb_ioc.mono_set (Set.Ioc_subset_Ioc_right le_self_add))
            (hb_ioc.mono_set (Set.Ioc_subset_Ioc_left zero_le))]; ring
      rw [show (V T ω - V t ω) - (multiLocalItoIntegral hW H T ω - multiLocalItoIntegral hW H t ω) =
          ∫ s in Set.Ioc t T, b s ω ∂nnvolume by
        have hT := hito T; have ht := hito t; dsimp only [V, H, b]; linarith]
      refine setIntegral_mono
        (hbω.mono_set (fun _ hs ↦ hs.2 : Set.Ioc t T ⊆ Set.Iic T)) hUω fun s ↦ ?_
      have h1 := hA.inner_drift_sub_le (t := s) (hu_mem s) (X s ω) (x s)
      have h2 := hA.trace_transpose_mul_le s (X s ω); dsimp only [b, U, V]; linarith
    have hVt := integrable_norm_sq_sub_traj hW hA hu_mem hx hX t
    have hVT := integrable_norm_sq_sub_traj hW hA hu_mem hx hX T
    have hLHS_int : ∫ ω, ((V T ω - V t ω) - (multiLocalItoIntegral hW H T ω -
          multiLocalItoIntegral hW H t ω)) ∂P = ∫ ω, V T ω ∂P - ∫ ω, V t ω ∂P := by
      have h := integral_sub (hVT.sub hVt) ((hM_int T).sub (hM_int t))
      change ∫ ω, ((V T ω - V t ω) - (multiLocalItoIntegral hW H T ω -
          multiLocalItoIntegral hW H t ω)) ∂P = ∫ ω, (V T ω - V t ω) ∂P -
          ∫ ω, (multiLocalItoIntegral hW H T ω - multiLocalItoIntegral hW H t ω) ∂P at h
      rw [h, integral_sub hVT hVt, integral_sub (hM_int T) (hM_int t), hM_0 T, hM_0 t,
        sub_zero, sub_zero]
    have hRHS_int : ∫ ω, (∫ s in Set.Ioc t T, U s ω ∂nnvolume) ∂P =
        ∫ s in Set.Ioc t T, (2 * c s * (∫ ω, V s ω ∂P) + (n : ℝ) * (σ s) ^ 2) ∂nnvolume := by
      have hswap := integral_integral_swap hU_prod
      change (∫ s in Set.Ioc t T, ∫ ω, U s ω ∂P ∂nnvolume) =
        ∫ ω, ∫ s in Set.Ioc t T, U s ω ∂nnvolume ∂P at hswap
      rw [← hswap]; refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [integral_add ((integrable_norm_sq_sub_traj hW hA hu_mem hx hX s).const_mul (2 * c s))
        (integrable_const _), integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    calc ∫ ω, V T ω ∂P - ∫ ω, V t ω ∂P
      _ = ∫ ω, ((V T ω - V t ω) - (multiLocalItoIntegral hW H T ω -
            multiLocalItoIntegral hW H t ω)) ∂P := hLHS_int.symm
      _ ≤ ∫ ω, (∫ s in Set.Ioc t T, U s ω ∂nnvolume) ∂P := integral_mono_ae
          ((hVT.sub hVt).sub ((hM_int T).sub (hM_int t))) hU_prod.integral_prod_right hLHS_le
      _ = ∫ s in Set.Ioc t T,
            (2 * c s * (∫ ω, V s ω ∂P) + (n : ℝ) * (σ s) ^ 2) ∂nnvolume := hRHS_int

private lemma setIntegral_Ioc_nnvolume_eq {g : ℝ≥0 → ℝ} {a b : ℝ≥0} (hab : a ≤ b) :
    ∫ s in Set.Ioc a b, g s ∂nnvolume = ∫ r in (a : ℝ)..(b : ℝ), g r.toNNReal := by
  have hinter : Set.Ioc (a : ℝ) (b : ℝ) ∩ Set.Ici 0 = Set.Ioc (a : ℝ) (b : ℝ) :=
    Set.inter_eq_left.mpr fun _ hr ↦ a.coe_nonneg.trans hr.1.le
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab),
    ← show ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (a : ℝ) (b : ℝ) = Set.Ioc a b from rfl,
    show (fun s : ℝ≥0 ↦ g s) = fun s : ℝ≥0 ↦ g (s : ℝ).toNNReal from by ext s; simp,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map (fun r : ℝ ↦ g r.toNNReal)
      (Set.Ioc (a : ℝ) (b : ℝ)), map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    hinter]

/-- Equation `\eqref{eq: dE}`: upper right Dini derivative bound on `\mathbb{E}[\|X_t-x_t\|^2]`. -/
theorem diniUpper_expectation_norm_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ} (hA : HasBoundedSystemRates f g 𝒰 c σ)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) {t : ℝ≥0}
    (hc_cont : ContinuousWithinAt c (Set.Ici t) t)
    (hσ_cont : ContinuousWithinAt σ (Set.Ici t) t) :
    Real.upperRightDini (fun r : ℝ ↦ ∫ ω, ‖X r.toNNReal ω - x r.toNNReal‖ ^ 2 ∂P) (t : ℝ) ≤
      ((2 * c t * (∫ ω, ‖X t ω - x t‖ ^ 2 ∂P) + (n : ℝ) * (σ t) ^ 2 : ℝ) : EReal) := by
  have := hW.isProbabilityMeasure
  let E_fn : ℝ → ℝ := fun r ↦ ∫ ω, ‖X r.toNNReal ω - x r.toNNReal‖ ^ 2 ∂P
  let T : ℝ≥0 := t + 1; have htT : (t : ℝ) < (T : ℝ) := by exact_mod_cast lt_add_one t
  let G : ℝ → ℝ := fun r ↦ 2 * c r.toNNReal * E_fn r + (n : ℝ) * (σ r.toNNReal) ^ 2
  have hG_Icc : IntegrableOn G (Set.Icc 0 (T : ℝ)) volume := by
    have h1 : IntegrableOn (fun s ↦ 2 * c s * (∫ ω, ‖X s ω - x s‖ ^ 2 ∂P)) (Set.Iic T) nnvolume :=
      (integrableOn_abs_c_vf hA.integrable_c hA.integrable_sigma_sq n T).mono'
        ((aestronglyMeasurable_const.mul (hA.integrable_c T).aestronglyMeasurable).mul
          ((sm_norm_sq_sub hX.isStronglyPredictable hx.continuous).integral_prod_right'
            (ν := P)).aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos,
            abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (expectation_norm_sq_sub_le hW hA hu_mem hx hX s)
            (mul_nonneg zero_le_two (abs_nonneg _)))
    exact (integrableOn_Iic_nnvolume_iff_Icc_volume (E := ℝ)
      (g := fun s ↦ 2 * c s * (∫ ω, ‖X s ω - x s‖ ^ 2 ∂P) + (n : ℝ) * (σ s) ^ 2) T).mp
      (h1.add ((hA.integrable_sigma_sq T).const_mul (n : ℝ)))
  have hadd_Ioc : ∀ {y : ℝ}, (t : ℝ) < y → y ≤ (T : ℝ) →
      E_fn y - E_fn (t : ℝ) ≤ ∫ r in (t : ℝ)..y, G r := fun {y} hy _ ↦ by
    let hk : ℝ≥0 := (y - (t : ℝ)).toNNReal
    have hy_eq : y.toNNReal = t + hk := NNReal.coe_injective <| by
      simp only [NNReal.coe_add, hk, Real.coe_toNNReal _ (t.coe_nonneg.trans hy.le),
        Real.coe_toNNReal _ (sub_nonneg.mpr hy.le)]; ring
    rw [show E_fn y - E_fn (t : ℝ) = ∫ ω, ‖X (t + hk) ω - x (t + hk)‖ ^ 2 ∂P -
      ∫ ω, ‖X t ω - x t‖ ^ 2 ∂P by simp [E_fn, hy_eq]]
    refine (expectation_norm_sq_sub_add_le hW hA hu_mem hx hX t hk).trans_eq ?_
    rw [setIntegral_Ioc_nnvolume_eq (le_self_add : t ≤ t + hk),
      show (t + hk : ℝ≥0) = y from by rw [← hy_eq, Real.coe_toNNReal _ (t.coe_nonneg.trans hy.le)]]
  have hE_right : Tendsto E_fn (𝓝[>] (t : ℝ)) (𝓝 (E_fn (t : ℝ))) := by
    rw [tendsto_iff_seq_tendsto]; intro y hy
    have hy_gt : ∀ᶠ k in atTop, (t : ℝ) < y k := hy.eventually self_mem_nhdsWithin
    have hy_lim : Tendsto y atTop (𝓝 (t : ℝ)) := hy.mono_right nhdsWithin_le_nhds
    have hy_le : ∀ᶠ k in atTop, y k ≤ (T : ℝ) :=
      (hy_lim.eventually (Iio_mem_nhds htT)).mono fun _ h ↦ h.le
    have hupper : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, E_fn (y k) ≤ E_fn (t : ℝ) + ε := fun ε hε ↦ by
      let b_fun : ℝ → ℝ := fun s ↦ 2 * |c s.toNNReal| * ((n : ℝ) * varianceFactor c σ s.toNNReal) +
        (n : ℝ) * (σ s.toNNReal) ^ 2
      have hB : IntervalIntegrable b_fun volume 0 (T : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le T.coe_nonneg).mpr
          ((integrableOn_Iic_nnvolume_iff_Icc_volume (E := ℝ) T).mp
            ((integrableOn_abs_c_vf hA.integrable_c hA.integrable_sigma_sq n T).add
              ((hA.integrable_sigma_sq T).const_mul (n : ℝ))))
      have hB_c : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, b_fun s) (Set.Icc 0 (T : ℝ)) :=
        (intervalIntegral.continuousOn_primitive_interval' hB left_mem_uIcc).mono
          (by rw [uIcc_of_le T.coe_nonneg])
      have hB_sub := ((hB_c (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr le_self_add⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hy_lim, by filter_upwards [hy_gt, hy_le] with k h1 h2
                                                exact ⟨t.coe_nonneg.trans h1.le, h2⟩⟩)).sub_const
        (∫ s in (0 : ℝ)..(t : ℝ), b_fun s)
      rw [sub_self] at hB_sub
      filter_upwards [hy_gt, hy_le, hB_sub.eventually (Iio_mem_nhds hε)] with k hk1 hk2 hke
      have hle_G := hadd_Ioc hk1 hk2
      have hGb : ∫ r in (t : ℝ)..(y k), G r ≤ ∫ r in (t : ℝ)..(y k), b_fun r :=
        intervalIntegral.integral_mono_on hk1.le ((intervalIntegrable_iff_integrableOn_Icc_of_le
          hk1.le).mpr (hG_Icc.mono_set (Set.Icc_subset_Icc t.coe_nonneg hk2))) (hB.mono_set (by
            rw [uIcc_of_le hk1.le, uIcc_of_le T.coe_nonneg]
            exact Set.Icc_subset_Icc t.coe_nonneg hk2)) fun r _ ↦ by
          dsimp only [G, b_fun]
          nlinarith [mul_le_mul (le_abs_self (c r.toNNReal)) (expectation_norm_sq_sub_le hW hA
            hu_mem hx hX r.toNNReal) (integral_nonneg fun _ ↦ sq_nonneg _) (abs_nonneg _)]
      have hsub_b : ∫ r in (t : ℝ)..(y k), b_fun r =
          (∫ s in (0 : ℝ)..(y k), b_fun s) - ∫ s in (0 : ℝ)..(t : ℝ), b_fun s :=
        (intervalIntegral.integral_interval_sub_left (hB.mono_set (by
            rw [uIcc_of_le (t.coe_nonneg.trans hk1.le), uIcc_of_le T.coe_nonneg]
            exact Set.Icc_subset_Icc_right hk2)) (hB.mono_set (by
            rw [uIcc_of_le t.coe_nonneg, uIcc_of_le T.coe_nonneg]
            exact Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr le_self_add)))).symm
      dsimp only [Function.comp_apply] at hke; linarith
    have hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, E_fn (t : ℝ) - ε ≤ E_fn (y k) := fun ε hε ↦ by
      by_contra hnot; rw [Filter.not_eventually] at hnot
      obtain ⟨φ, hφ_m, hφ⟩ :=
        Filter.extraction_of_frequently_atTop (hnot.mono fun _ hk ↦ not_le.mp hk)
      have hlim : ∀ᵐ ω ∂P, ENNReal.ofReal (‖X t ω - x t‖ ^ 2) = liminf (fun k ↦
          ENNReal.ofReal (‖X (y (φ k)).toNNReal ω - x (y (φ k)).toNNReal‖ ^ 2)) atTop := by
        filter_upwards [hX.ae_continuous.mono fun _ hω ↦ (hω.sub hx.continuous).norm.pow 2]
          with ω hω
        have hy_nn : Tendsto (fun k ↦ (y (φ k)).toNNReal) atTop (𝓝 t) := by
          have h1 := (continuous_real_toNNReal.tendsto (t : ℝ)).comp
            (hy_lim.comp hφ_m.tendsto_atTop)
          rwa [Real.toNNReal_coe] at h1
        exact ((ENNReal.continuous_ofReal.tendsto _).comp
          ((hω.tendsto t).comp hy_nn)).liminf_eq.symm
      have hfatou : ENNReal.ofReal (E_fn (t : ℝ)) ≤ ENNReal.ofReal (E_fn (t : ℝ) - ε) :=
        calc ENNReal.ofReal (E_fn (t : ℝ))
          _ = ∫⁻ ω, ENNReal.ofReal (‖X t ω - x t‖ ^ 2) ∂P := by
              simpa only [E_fn, Real.toNNReal_coe] using ofReal_integral_eq_lintegral_ofReal
                (integrable_norm_sq_sub_traj hW hA hu_mem hx hX t)
                (Eventually.of_forall fun _ ↦ sq_nonneg _)
          _ ≤ liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal
                (‖X (y (φ k)).toNNReal ω - x (y (φ k)).toNNReal‖ ^ 2) ∂P) atTop :=
              (lintegral_congr_ae hlim).trans_le <| lintegral_liminf_le' fun k ↦
                (integrable_norm_sq_sub_traj hW hA hu_mem hx hX
                  (y (φ k)).toNNReal).aemeasurable.ennreal_ofReal
          _ = liminf (fun k ↦ ENNReal.ofReal (E_fn (y (φ k)))) atTop :=
              congrArg (fun f ↦ liminf f atTop) (funext fun k ↦ (ofReal_integral_eq_lintegral_ofReal
                (integrable_norm_sq_sub_traj hW hA hu_mem hx hX (y (φ k)).toNNReal)
                (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm)
          _ ≤ ENNReal.ofReal (E_fn (t : ℝ) - ε) := (liminf_le_liminf
              (Eventually.of_forall fun k ↦ ENNReal.ofReal_le_ofReal (hφ k).le)).trans_eq
              (liminf_const _)
      have hEt : 0 < E_fn (t : ℝ) := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _)
        fun h0 ↦ by
          have : 0 ≤ E_fn (y (φ 0)) := integral_nonneg fun _ ↦ sq_nonneg _
          linarith [hφ 0, h0]
      exact (not_lt.mpr hfatou) ((ENNReal.ofReal_lt_ofReal_iff hEt).mpr (by linarith))
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hupper (ε / 2) (half_pos hε), hlower (ε / 2) (half_pos hε)] with k h1 h2
    rw [Function.comp_apply, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hG_right : ContinuousWithinAt G (Set.Ici (t : ℝ)) (t : ℝ) := by
    have hmaps : Set.MapsTo Real.toNNReal (Set.Ici (t : ℝ)) (Set.Ici t) := fun r hr ↦ by
      change (t : ℝ) ≤ r.toNNReal; rw [Real.coe_toNNReal r (t.coe_nonneg.trans hr)]; exact hr
    have hE_r : ContinuousWithinAt E_fn (Set.Ici (t : ℝ)) (t : ℝ) := by
      rw [ContinuousWithinAt, show Set.Ici (t : ℝ) = insert (t : ℝ) (Set.Ioi (t : ℝ)) by
        ext; simp [le_iff_lt_or_eq, or_comm], nhdsWithin_insert]
      exact tendsto_sup.mpr ⟨tendsto_pure_nhds E_fn (t : ℝ), hE_right⟩
    exact ((continuousWithinAt_const.mul ((show ContinuousWithinAt c (Set.Ici t)
      (t : ℝ).toNNReal from by simpa using hc_cont).comp
      continuous_real_toNNReal.continuousWithinAt hmaps)).mul hE_r).add
      (continuousWithinAt_const.mul (((show ContinuousWithinAt σ (Set.Ici t) (t : ℝ).toNNReal
        from by simpa using hσ_cont).comp
        continuous_real_toNNReal.continuousWithinAt hmaps).pow 2))
  have hG0t : IntervalIntegrable G volume 0 (t : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).mpr
      (hG_Icc.mono_set (Set.Icc_subset_Icc_right htT.le))
  have hslope_G : Tendsto (fun y : ℝ ↦ ((∫ r in (0 : ℝ)..y, G r) - ∫ r in (0 : ℝ)..(t : ℝ), G r) /
      (y - (t : ℝ))) (𝓝[>] (t : ℝ)) (𝓝 (G (t : ℝ))) := by
    have hds := hasDerivWithinAt_iff_tendsto_slope.mp
      (intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Ici (t : ℝ)) hG0t
        ⟨Set.Ioo (t : ℝ) (T : ℝ), Ioo_mem_nhdsGT htT, (hG_Icc.mono_set
          fun r (hr : r ∈ Set.Ioo (t : ℝ) (T : ℝ)) ↦
            ⟨t.coe_nonneg.trans hr.1.le, hr.2.le⟩).aestronglyMeasurable⟩
        (hG_right.mono Ioi_subset_Ici_self))
    rw [show Set.Ici (t : ℝ) \ {(t : ℝ)} = Set.Ioi (t : ℝ) by ext y; simp] at hds
    exact hds.congr fun y ↦ by simp [slope_def_field]
  have hslope_le : ∀ᶠ y in 𝓝[>] (t : ℝ), slope E_fn (t : ℝ) y ≤
      ((∫ r in (0 : ℝ)..y, G r) - ∫ r in (0 : ℝ)..(t : ℝ), G r) / (y - (t : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsGT htT] with y ⟨hy_gt, hy_lt⟩
    rw [slope, vsub_eq_sub, smul_eq_mul, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right ((hadd_Ioc hy_gt hy_lt.le).trans_eq
      (intervalIntegral.integral_interval_sub_left ((intervalIntegrable_iff_integrableOn_Icc_of_le
        (t.coe_nonneg.trans hy_gt.le)).mpr (hG_Icc.mono_set (Set.Icc_subset_Icc_right hy_lt.le)))
        hG0t).symm) (sub_nonneg.mpr hy_gt.le)
  rw [show G (t : ℝ) = 2 * c t * (∫ ω, ‖X t ω - x t‖ ^ 2 ∂P) + (n : ℝ) * (σ t) ^ 2 by
    simp [G, E_fn]] at hslope_G
  rw [Real.upperRightDini_def]
  exact (Filter.limsup_le_limsup (hslope_le.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h)).trans_eq
    (EReal.tendsto_coe.mpr hslope_G).limsup_eq

/-- Case-1 counterexample to `\eqref{eq: dE}` (`main.tex:326-328`, `arXiv:2407.12225v2`) when `c`
is integrable (`HasBoundedSystemRates`) without right-continuity at `t = 1`: on
`MultiWienerSpace (Fin 1)` with `c t = if t = 1 then -1 else 0`, `σ ≡ 1`, `f(x, u, t) = c_t x`,
`g ≡ 1`, `x ≡ 0`, and `X_t = W_t`, `E[‖X_t - x_t‖²] = t`, so the upper right Dini derivative at
`t = 1` is `1`, strictly exceeding `2 c_1 E[V_1] + 1 · σ_1² = -1`. -/
theorem diniUpper_expectation_norm_sq_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 1 → ℝ≥0 → Ω → ℝ) (hW : IsFilteredIndepPreBrownian ℱ W P)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) → ℝ≥0 → EuclideanSpace ℝ (Fin 1))
      (g : ℝ≥0 → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (c σ : ℝ≥0 → ℝ) (x : ℝ≥0 → EuclideanSpace ℝ (Fin 1))
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)),
      HasBoundedSystemRates f g Set.univ c σ ∧
        IsDetTrajectory f (fun _ ↦ 0) 0 x ∧
        IsStochTrajectory hW f g (fun _ ↦ 0) 0 X ∧
        ¬ (Real.upperRightDini (fun r : ℝ ↦ ∫ ω, ‖X r.toNNReal ω - x r.toNNReal‖ ^ 2 ∂P) 1 ≤
          ((2 * c 1 * (∫ ω, ‖X 1 ω - x 1‖ ^ 2 ∂P) + (1 : ℝ) * (σ 1) ^ 2 : ℝ) : EReal)) := by
  let P_meas : Measure (MultiWienerSpace (Fin 1)) := multiWienerMeasure (Fin 1)
  let ℱ := multiWienerFiltration (Fin 1)
  let W : Fin 1 → ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ := multiWienerCoord
  let hW := isFilteredIndepPreBrownian_multiWiener (Fin 1)
  let c : ℝ≥0 → ℝ := fun t ↦ if t = 1 then -1 else 0
  let σ : ℝ≥0 → ℝ := fun _ ↦ 1
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 0) → ℝ≥0 →
      EuclideanSpace ℝ (Fin 1) := fun z _ t ↦ c t • z
  let g : ℝ≥0 → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let x : ℝ≥0 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let X : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ multiWienerCoord 0 t ω • e₀
  have hc_ae : c =ᵐ[nnvolume] fun _ ↦ (0 : ℝ) := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun t (ht : c t ≠ 0) ↦ ?_)
      ((Set.finite_singleton (1 : ℝ≥0)).measure_zero nnvolume)
    dsimp only [c] at ht
    split_ifs at ht with h
    · exact h
    · exact absurd rfl ht
  have hdiff : ∀ z (u : EuclideanSpace ℝ (Fin 0)) (_ : u ∈ Set.univ) (t : ℝ≥0),
      DifferentiableAt ℝ (fun w ↦ f w u t) z :=
    fun z _ _ t ↦ (differentiableAt_id (𝕜 := ℝ)).const_smul (c t)
  have hc_int : ∀ T : ℝ≥0, IntegrableOn c (Set.Iic T) nnvolume := fun T ↦
    (integrableOn_zero (μ := nnvolume) (s := Set.Iic T)).congr
      (ae_restrict_of_ae hc_ae.symm)
  have hσ_int : ∀ T : ℝ≥0, IntegrableOn σ (Set.Iic T) nnvolume := fun T ↦
    integrableOn_const (hs := by rw [nnvolume_Iic]; exact ENNReal.coe_ne_top)
  have hA : HasBoundedSystemRates f g Set.univ c σ := by
    refine ⟨hdiff, hc_int, hσ_int, fun T ↦ by simp [σ, hσ_int T], fun t u hu x ↦ ?_,
      fun t z ↦ ?_⟩
    · refine (lemma_matrix_measure (fun z v hv ↦ hdiff z v hv t)).mpr (fun z₁ z₂ v _ ↦ ?_) x u hu
      dsimp only [f]
      rw [← smul_sub, real_inner_smul_right, real_inner_self_eq_norm_sq]
    · simp [g, σ]
  have hx : IsDetTrajectory f (fun _ ↦ 0) 0 x := by
    rw [isDetTrajectory_iff]
    refine ⟨rfl, continuous_const, fun T ↦ ?_, fun t ↦ ?_⟩
    · simp [f, x]
    · simp [f, x]
  have hc_drv : ∀ j : Fin 1, ∀ᵐ ω ∂P_meas, Continuous (fun t ↦ W j t ω) :=
    fun j ↦ Eventually.of_forall (continuous_multiWienerCoord j)
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦
    (continuous_multiWienerCoord 0 ω).smul continuous_const
  have hX_adap : StronglyAdapted ℱ X := fun t ↦
    (adapted_multiWienerCoord (κ := Fin 1) 0 t).stronglyMeasurable.smul_const e₀
  have hcoord_lbi (i j : Fin 1) :
      LocallyBrownianIntegrable ℱ P_meas (fun s ω ↦ g s (X s ω) i j) := by
    rw [show (fun s ω ↦ g s (X s ω) i j) = fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j from rfl]
    exact (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P_meas)
      (ξ := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j)).mpr stronglyMeasurable_const
  have hint_drift (ω : MultiWienerSpace (Fin 1)) (T : ℝ≥0) :
      IntegrableOn (fun s ↦ f (X s ω) 0 s) (Set.Iic T) nnvolume := by
    refine (integrableOn_zero (μ := nnvolume) (s := Set.Iic T)).congr ?_
    filter_upwards [ae_restrict_of_ae hc_ae] with s hs
    simp [f, hs]
  have hito_eq : ∀ᵐ ω ∂P_meas, ∀ t : ℝ≥0,
      multiLocalItoIntegral hW (fun j s ω' ↦ g s (X s ω') 0 j) t ω = W 0 t ω := by
    have hind := (hW.coord_isFilteredPreBrownianReal 0).localItoIntegral_const_indist
      (hc_drv 0) (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ ↦ (1 : ℝ)))
    filter_upwards [hind.ae_eq] with ω hω t
    rw [multiLocalItoIntegral_apply, Fin.sum_univ_one,
      show (fun s ω' ↦ g s (X s ω') 0 0) = fun _ _ ↦ (1 : ℝ) from rfl,
      congr_fun hω t, multiWienerCoord_zero, sub_zero, one_mul]
  have hX : IsStochTrajectory hW f g (fun _ ↦ 0) 0 X := by
    refine ⟨hc_drv, hX_adap.isStronglyPredictable_of_continuous hX_cont,
      Eventually.of_forall hX_cont, hcoord_lbi, fun T ↦ Eventually.of_forall fun ω ↦ hint_drift ω T,
      ?_⟩
    filter_upwards [hito_eq] with ω hω t i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have hdrift_zero : ∫ s in Set.Iic t, (f (X s ω) 0 s).ofLp 0 ∂nnvolume = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae hc_ae] with s hs
      simp [f, hs]
    have hX0 : (X t ω).ofLp 0 = W 0 t ω := by simp [X, e₀, W]
    rw [hX0, hω t, hdrift_zero, PiLp.zero_apply, zero_add, add_zero]
  have hE_eq : ∀ s : ℝ≥0, ∫ ω, ‖X s ω - x s‖ ^ 2 ∂P_meas = (s : ℝ) := fun s ↦ by
    have hnorm : ∀ ω : MultiWienerSpace (Fin 1),
        ‖X s ω - x s‖ ^ 2 = (multiWienerCoord 0 s ω - multiWienerCoord 0 0 ω) ^ 2 := fun ω ↦ by
      simp [X, x, e₀, norm_smul, multiWienerCoord_zero]
    simp_rw [hnorm]
    have hm := integral_pow_two_mul_sub_multiWienerCoord (κ := Fin 1) 0 (zero_le : 0 ≤ s) 1
    simpa using hm
  have hE1 : ∫ ω, ‖X 1 ω - x 1‖ ^ 2 ∂P_meas = 1 := by simpa using hE_eq 1
  have hslope_eq : ∀ y ∈ Set.Ioi (1 : ℝ),
      slope (fun r : ℝ ↦ ∫ ω, ‖X r.toNNReal ω - x r.toNNReal‖ ^ 2 ∂P_meas) 1 y = 1 := by
    intro y (hy : (1 : ℝ) < y)
    have hy0 : 0 ≤ y := zero_le_one.trans hy.le
    rw [slope, vsub_eq_sub, smul_eq_mul, ← div_eq_inv_mul,
      show (1 : ℝ).toNNReal = 1 from Real.toNNReal_one,
      hE_eq y.toNNReal, hE1, Real.coe_toNNReal y hy0, div_self (sub_ne_zero.mpr hy.ne')]
  have hlim_slope :
      Tendsto (fun y : ℝ ↦
        (slope (fun r : ℝ ↦ ∫ ω, ‖X r.toNNReal ω - x r.toNNReal‖ ^ 2 ∂P_meas) 1 y : EReal))
        (𝓝[>] (1 : ℝ)) (𝓝 (1 : EReal)) :=
    (EReal.tendsto_coe.mpr tendsto_const_nhds).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ congrArg _ (hslope_eq y hy).symm)
  have hdini :
      Real.upperRightDini (fun r : ℝ ↦ ∫ ω, ‖X r.toNNReal ω - x r.toNNReal‖ ^ 2 ∂P_meas) 1 =
        (1 : EReal) := by
    rw [Real.upperRightDini_def]
    exact hlim_slope.limsup_eq
  refine ⟨MultiWienerSpace (Fin 1), inferInstance, P_meas, ℱ, W, hW, f, g, c, σ, x, X,
    hA, hx, hX, ?_⟩
  rw [hdini, hE1]
  norm_num [c, σ]
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-- Equation `\eqref{eq:HBP}`: Markov-inequality probabilistic reachability bound. -/
theorem prob_norm_sub_le_sqrt_markov {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {n p m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {𝒰 : Set (EuclideanSpace ℝ (Fin p))} {c σ : ℝ≥0 → ℝ} (hA : HasBoundedSystemRates f g 𝒰 c σ)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin p)} (hu_mem : ∀ τ, u τ ∈ 𝒰)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hx : IsDetTrajectory f u x₀ x)
    (hX : IsStochTrajectory hW f g u x₀ X) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (t : ℝ≥0) :
    P.real {ω | ‖X t ω - x t‖ ≤ Real.sqrt ((n : ℝ) / δ * varianceFactor c σ t)} ≥ 1 - δ := by
  have := hW.isProbabilityMeasure
  have hX_m : Measurable (X t) :=
    ((hX.isStronglyPredictable.stronglyAdapted t).mono (ℱ.le t)).measurable
  have hV_int := integrable_norm_sq_sub_traj hW hA hu_mem hx hX t
  have hV_exp := expectation_norm_sq_sub_le hW hA hu_mem hx hX t
  let a : ℝ := (n : ℝ) / δ * varianceFactor c σ t
  have ha_nn : 0 ≤ a :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg n) hδ.1.le) (varianceFactor_nonneg c σ t)
  let S : Set Ω := {ω | a < ‖X t ω - x t‖ ^ 2}
  have hS_m : MeasurableSet S :=
    measurableSet_lt measurable_const ((hX_m.sub_const (x t)).norm.pow_const 2)
  rw [show {ω | ‖X t ω - x t‖ ≤ Real.sqrt a} = Sᶜ by
    ext ω; simp only [Set.mem_compl_iff, S, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun h ↦ (sq_le_sq' (by linarith [norm_nonneg (X t ω - x t)]) h).trans_eq
      (Real.sq_sqrt ha_nn), Real.le_sqrt_of_sq_le⟩, measureReal_compl hS_m, probReal_univ]
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · have ha0' : a = 0 := ha0.symm
    have hzero : ∫ ω, ‖X t ω - x t‖ ^ 2 ∂P = 0 := le_antisymm (hV_exp.trans <| by
      have : (n : ℝ) * varianceFactor c σ t = δ * a := by dsimp only [a]; field_simp [hδ.1.ne']
      rw [this, ha0', mul_zero]) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hP0 : P S = 0 := measure_mono_null (fun ω (hω : a < ‖X t ω - x t‖ ^ 2) ↦ by
      simp only [Set.mem_ofPred_eq]; rw [ha0'] at hω; exact hω.ne')
      (ae_iff.mp ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hV_int).mp hzero))
    simp [Measure.real, hP0]; linarith [hδ.1]
  · have hnt : (n : ℝ) * varianceFactor c σ t = a * δ := by dsimp only [a]; field_simp [hδ.1.ne']
    have hM := (mul_le_mul_of_nonneg_left (measureReal_mono (fun ω (hω : ω ∈ S) ↦
        (show a < ‖X t ω - x t‖ ^ 2 from hω).le) (measure_ne_top P _)) ha_pos.le).trans
      ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) hV_int a).trans
        (hV_exp.trans_eq hnt))
    linarith [le_of_mul_le_mul_left hM ha_pos]

end Papers.arxiv_2407_12225
end
