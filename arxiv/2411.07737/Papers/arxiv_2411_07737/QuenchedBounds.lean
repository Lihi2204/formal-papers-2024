module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Zhiyanov, A. V. Shklyaev, "On
   Asymptotic Behavior of Extinction Moment of Critical Bisexual Branching Process in Random
   Environment", arXiv:2411.07737, https://arxiv.org/abs/2411.07737. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2411_07737.Auxiliary
public import Papers.arxiv_2411_07737.Model
public import Papers.arxiv_2411_07737.QuenchedStep

/-!
# Quenched Bochner Moment, Expectation, Residual, and Shifted-Start Bounds

Completes the Bochner-integral, `condDistrib`, and `condExp` formulations of Lemmas 4, 5, and 6
(`lemma:step-bound`, `lemma:bbpre-expectation`, `lemma:residual-bound`) and proves the
shifted-start extinction probability bound (`eq:extinction-second`) from `arXiv:2411.07737v1`.

Main declarations:
- `integral_bbpreEnv_succ_le_g_mul`, `integral_bbpreEnv_succ_le`, `integral_bbpreEnv_le`,
  `condDistrib_integral_bbpreEnv_succ_le`, `condDistrib_integral_bbpreEnv_le`,
  `condExp_bbpre_succ_le`
- `measureReal_bbpreEnv_add_pos_and_le_of_le`, `measureReal_bbpreEnv_add_pos_and_le`
- `integrable_bbpreResidualEnv_rpow`, `integral_bbpreResidualEnv_rpow_le`,
  `condDistrib_integral_bbpreResidualEnv_rpow_le`, `condExp_bbpreResidual_rpow_le`
- `bbpreEnv_sub_mul_exp_eq_sum_Ico`, `bbpreEnv_sub_mul_exp_eq_sum`,
  `integrable_bbpreEnv_sub_mul_exp_rpow`, `integral_bbpreEnv_sub_mul_exp_rpow_le`,
  `condDistrib_integral_bbpreEnv_sub_mul_exp_rpow_le`, `condExp_bbpre_sub_mul_exp_rpow_le`

Source correspondence (`arXiv:2411.07737v1`):
- `lemma:step-bound`: `integral_bbpreResidualEnv_rpow_le`,
  `condDistrib_integral_bbpreResidualEnv_rpow_le`, `condExp_bbpreResidual_rpow_le`
- `lemma:bbpre-expectation`: `integral_bbpreEnv_succ_le`, `integral_bbpreEnv_le`,
  `condDistrib_integral_bbpreEnv_succ_le`, `condExp_bbpre_succ_le`
- `lemma:residual-bound`: `bbpreEnv_sub_mul_exp_eq_sum`, `integral_bbpreEnv_sub_mul_exp_rpow_le`,
  `condDistrib_integral_bbpreEnv_sub_mul_exp_rpow_le`, `condExp_bbpre_sub_mul_exp_rpow_le`
- `eq:extinction-second`: `measureReal_bbpreEnv_add_pos_and_le`

Source discrepancies:
- `lemma:step-bound` and `lemma:residual-bound` (`arXiv:2411.07737v1`) require `1 / 2 ≤ α < 1`
  (`1 < 1 + δ ≤ 2`) and carry `2 * zetaFn lam rho κ α (e i)` rather than `zetaFn ... (e i)`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

namespace Papers.arxiv_2411_07737

/-- Quenched one-step expectation bound `∫ o, N_{n+1} ∂P_e ≤ g(E φ, E μ, e n) * ∫ o, N_n ∂P_e`. -/
theorem integral_bbpreEnv_succ_le_g_mul {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L)
    {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ} {α β : ℝ}
    (hg : HasLipApproxMating L g lam rho α) (hβ : 1 < β)
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (e : ℕ → ℝ) (N n : ℕ)
    (he : ∀ i ≤ n,
      Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ (e i)) ∧
        Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ (e i))) :
    ∫ o, (bbpreEnv L e N (n + 1) o : ℝ) ∂(offspringProductMeasure κ e) ≤
      g (condMeanFst κ (e n)) (condMeanSnd κ (e n)) (e n) *
        ∫ o, (bbpreEnv L e N n o : ℝ) ∂(offspringProductMeasure κ e) := by
  let P_e := offspringProductMeasure κ e
  have hint_n := integrable_bbpreEnv hL hg hβ e N n fun i hi ↦ he i hi.le
  have hint_succ := integrable_bbpreEnv hL hg hβ e N (n + 1)
    fun i hi ↦ he i (Nat.lt_succ_iff.mp hi)
  have h_enn : ENNReal.ofReal (∫ o, (bbpreEnv L e N (n + 1) o : ℝ) ∂P_e) ≤
      ENNReal.ofReal (g (condMeanFst κ (e n)) (condMeanSnd κ (e n)) (e n) *
        ∫ o, (bbpreEnv L e N n o : ℝ) ∂P_e) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_succ
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _),
      ENNReal.ofReal_mul (hg.g_nonneg _ _ _ (condMeanFst_nonneg κ _) (condMeanSnd_nonneg κ _)),
      ofReal_integral_eq_lintegral_ofReal hint_n
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
    exact lintegral_bbpreEnv_succ_le hL hg hβ e N n (he n le_rfl).1 (he n le_rfl).2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (hg.g_nonneg _ _ _ (condMeanFst_nonneg κ _) (condMeanSnd_nonneg κ _))
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _))).mp h_enn

/-- Lemma 5 (`lemma:bbpre-expectation`), quenched `offspringProductMeasure κ e` step bound:
`∫ o, N_{n+1} ∂P_e ≤ exp(xiFn g κ (e n)) * ∫ o, N_n ∂P_e`. -/
theorem integral_bbpreEnv_succ_le {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L)
    {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ} {α β : ℝ}
    (hg : HasLipApproxMating L g lam rho α) (hβ : 1 < β)
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (e : ℕ → ℝ) (N n : ℕ)
    (he : ∀ i ≤ n,
      Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ (e i)) ∧
        Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ (e i))) :
    ∫ o, (bbpreEnv L e N (n + 1) o : ℝ) ∂(offspringProductMeasure κ e) ≤
      Real.exp (xiFn g κ (e n)) *
        ∫ o, (bbpreEnv L e N n o : ℝ) ∂(offspringProductMeasure κ e) := by
  have hg_le : g (condMeanFst κ (e n)) (condMeanSnd κ (e n)) (e n) ≤
      Real.exp (xiFn g κ (e n)) := by
    rw [xiFn_apply]
    rcases eq_or_lt_of_le
        (hg.g_nonneg _ _ (e n) (condMeanFst_nonneg κ _) (condMeanSnd_nonneg κ _)) with h0 | hpos
    · rw [← h0]; exact (Real.exp_pos _).le
    · exact (Real.exp_log hpos).symm.le
  exact (integral_bbpreEnv_succ_le_g_mul hL hg hβ e N n he).trans
    (mul_le_mul_of_nonneg_right hg_le (integral_nonneg fun _ ↦ Nat.cast_nonneg _))

/-- Iterated quenched expectation bound (Lemma 5 iterated):
`∫ o, (bbpreEnv L e N n o : ℝ) ∂P_e ≤ (N : ℝ) * Real.exp (rwWalkEnv g κ e n)`. -/
theorem integral_bbpreEnv_le {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L)
    {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ} {α β : ℝ}
    (hg : HasLipApproxMating L g lam rho α) (hβ : 1 < β)
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (e : ℕ → ℝ) (N n : ℕ)
    (he : ∀ i < n,
      Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ (e i)) ∧
        Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ (e i))) :
    ∫ o, (bbpreEnv L e N n o : ℝ) ∂(offspringProductMeasure κ e) ≤
      (N : ℝ) * Real.exp (rwWalkEnv g κ e n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih fun i hi ↦ he i (Nat.lt_succ_of_lt hi)
    have hstep := integral_bbpreEnv_succ_le hL hg hβ e N n fun i hi ↦ he i (Nat.lt_succ_iff.mpr hi)
    calc
      ∫ o, (bbpreEnv L e N (n + 1) o : ℝ) ∂(offspringProductMeasure κ e)
        ≤ Real.exp (xiFn g κ (e n)) *
            ∫ o, (bbpreEnv L e N n o : ℝ) ∂(offspringProductMeasure κ e) := hstep
      _ ≤ Real.exp (xiFn g κ (e n)) * ((N : ℝ) * Real.exp (rwWalkEnv g κ e n)) :=
            mul_le_mul_of_nonneg_left hprev (Real.exp_pos _).le
      _ = (N : ℝ) * Real.exp (rwWalkEnv g κ e (n + 1)) := by rw [rwWalkEnv_succ, Real.exp_add]; ring

/-- Almost sure `condDistrib` form of Lemma 5 (`lemma:bbpre-expectation`) under `IsBBPRE`. -/
theorem condDistrib_integral_bbpreEnv_succ_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : ℕ → Ω → ℝ} {F M : ℕ → ℕ → Ω → ℕ}
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (hP : IsBBPRE P η F M κ)
    {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L) {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α β : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (N n : ℕ) :
    ∀ᵐ e ∂(P.map (envSeq η)),
      ∫ o, (bbpreEnv L e N (n + 1) o : ℝ) ∂(condDistrib (offspringArray F M) (envSeq η) P e) ≤
        Real.exp (xiFn g κ (e n)) *
          ∫ o, (bbpreEnv L e N n o : ℝ) ∂(condDistrib (offspringArray F M) (envSeq η) P e) := by
  filter_upwards [hP.condDistrib_offspring, hP.ae_forall_env hC5.ae_integrable_rpow] with
    e he_law he_mom
  rw [he_law]
  exact integral_bbpreEnv_succ_le hL hg hC5.one_lt_beta e N n fun i _ ↦ he_mom i

/-- Almost sure `condDistrib` iterated form of Lemma 5 under `IsBBPRE`. -/
theorem condDistrib_integral_bbpreEnv_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : ℕ → Ω → ℝ} {F M : ℕ → ℕ → Ω → ℕ}
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (hP : IsBBPRE P η F M κ)
    {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L) {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α β : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (N n : ℕ) :
    ∀ᵐ e ∂(P.map (envSeq η)),
      ∫ o, (bbpreEnv L e N n o : ℝ) ∂(condDistrib (offspringArray F M) (envSeq η) P e) ≤
        (N : ℝ) * Real.exp (rwWalkEnv g κ e n) := by
  filter_upwards [hP.condDistrib_offspring, hP.ae_forall_env hC5.ae_integrable_rpow] with
    e he_law he_mom
  rw [he_law]
  exact integral_bbpreEnv_le hL hg hC5.one_lt_beta e N n fun i _ ↦ he_mom i

/-- Conditional expectation corollary of Lemma 5 under `P` when `N_n` and `N_{n+1}` are
`P`-integrable: `E[N_{n+1} | η] ≤ exp(ξ_n) * E[N_n | η]` `P`-a.e. -/
theorem condExp_bbpre_succ_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : ℕ → Ω → ℝ} {F M : ℕ → ℕ → Ω → ℕ}
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (hP : IsBBPRE P η F M κ)
    {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α β : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (hC5 : HasFiniteOffspringMoments P η κ β) (N n : ℕ)
    (h_int_n : Integrable (fun ω ↦ (bbpre L F M η N n ω : ℝ)) P)
    (h_int_succ : Integrable (fun ω ↦ (bbpre L F M η N (n + 1) ω : ℝ)) P) :
    P[fun ω ↦ (bbpre L F M η N (n + 1) ω : ℝ) | envSigma η] ≤ᵐ[P]
      fun ω ↦ Real.exp (xi g κ η n ω) *
        P[fun ω ↦ (bbpre L F M η N n ω : ℝ) | envSigma η] ω := by
  have hm_n : StronglyMeasurable (Function.uncurry fun e o ↦ (bbpreEnv L e N n o : ℝ)) :=
    (measurable_from_top.comp (bbpreEnv_uncurry_measurable hL_meas N n)).stronglyMeasurable
  have hm_succ :
      StronglyMeasurable (Function.uncurry fun e o ↦ (bbpreEnv L e N (n + 1) o : ℝ)) :=
    (measurable_from_top.comp (bbpreEnv_uncurry_measurable hL_meas N (n + 1))).stronglyMeasurable
  have heq_n : (fun ω ↦ (bbpre L F M η N n ω : ℝ)) =
      fun ω ↦ (bbpreEnv L (envSeq η ω) N n (offspringArray F M ω) : ℝ) :=
    funext fun ω ↦ by rw [bbpre_eq_bbpreEnv]
  have heq_succ : (fun ω ↦ (bbpre L F M η N (n + 1) ω : ℝ)) =
      fun ω ↦ (bbpreEnv L (envSeq η ω) N (n + 1) (offspringArray F M ω) : ℝ) :=
    funext fun ω ↦ by rw [bbpre_eq_bbpreEnv]
  have hcond_n := hP.condExp_ae_eq_integral_offspringProduct hm_n (heq_n ▸ h_int_n)
  have hcond_succ := hP.condExp_ae_eq_integral_offspringProduct hm_succ (heq_succ ▸ h_int_succ)
  rw [← heq_n] at hcond_n
  rw [← heq_succ] at hcond_succ
  filter_upwards [hcond_n, hcond_succ, hP.ae_forall_eta hC5.ae_integrable_rpow] with
    ω hω_n hω_succ hω_mom
  rw [hω_succ, hω_n, xi_apply, ← envSeq_apply η ω n]
  exact integral_bbpreEnv_succ_le hL hg hC5.one_lt_beta (envSeq η ω) N n fun i _ ↦
    by simpa only [envSeq_apply] using hω_mom i

/-- Shifted-start extinction bound for each `i ≤ k`:
`P_e.real {o | 0 < N_{t + k}(o) ∧ N_t(o) ≤ M₀} ≤ M₀ * exp(S_{t + i}(e) - S_t(e))`. -/
theorem measureReal_bbpreEnv_add_pos_and_le_of_le {L : ℕ → ℕ → ℝ → ℕ}
    (hL : IsSuperadditiveMating L) {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ} {α β : ℝ}
    (hg : HasLipApproxMating L g lam rho α) (hβ : 1 < β)
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (e : ℕ → ℝ) (N t k M₀ i : ℕ) (hik : i ≤ k)
    (he : ∀ j < t + i,
      Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ (e j)) ∧
        Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ (e j))) :
    (offspringProductMeasure κ e).real
        {o | 0 < bbpreEnv L e N (t + k) o ∧ bbpreEnv L e N t o ≤ M₀} ≤
      (M₀ : ℝ) * Real.exp (rwWalkEnv g κ e (t + i) - rwWalkEnv g κ e t) := by
  let P_e := offspringProductMeasure κ e
  have hsub_pos :
      {o : ℕ → ℕ → ℕ × ℕ | 0 < bbpreEnv L e N (t + k) o ∧ bbpreEnv L e N t o ≤ M₀} ⊆
        (shiftOffspring t) ⁻¹' {o' | (1 : ℝ) ≤ (bbpreEnv L (shiftEnv t e) M₀ i o' : ℝ)} := by
    intro o ⟨hpos, hle⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hpos_i : 0 < bbpreEnv L e N (t + i) o :=
      Nat.pos_of_ne_zero fun h0 ↦ hpos.ne'
        (bbpreEnv_eq_zero_of_le hg.L_zero_zero_eq_zero e (Nat.add_le_add_left hik t) h0)
    have h1 : 1 ≤ bbpreEnv L (shiftEnv t e) M₀ i (shiftOffspring t o) :=
      Nat.succ_le_of_lt (lt_of_lt_of_le (bbpreEnv_add L e N t i o ▸ hpos_i)
        (bbpreEnv_mono_init hL (shiftEnv t e) hle i (shiftOffspring t o)))
    exact_mod_cast h1
  have hS_meas : MeasurableSet
      {o' : ℕ → ℕ → ℕ × ℕ | (1 : ℝ) ≤ (bbpreEnv L (shiftEnv t e) M₀ i o' : ℝ)} :=
    measurableSet_le measurable_const
      (measurable_from_top.comp (bbpreEnv_measurable' L (shiftEnv t e) M₀ i))
  have hreal_mono :
      P_e.real {o | 0 < bbpreEnv L e N (t + k) o ∧ bbpreEnv L e N t o ≤ M₀} ≤
        (offspringProductMeasure κ (shiftEnv t e)).real
          {o' | (1 : ℝ) ≤ (bbpreEnv L (shiftEnv t e) M₀ i o' : ℝ)} := by
    calc
      P_e.real {o | 0 < bbpreEnv L e N (t + k) o ∧ bbpreEnv L e N t o ≤ M₀}
        ≤ P_e.real ((shiftOffspring t) ⁻¹'
            {o' | (1 : ℝ) ≤ (bbpreEnv L (shiftEnv t e) M₀ i o' : ℝ)}) :=
            measureReal_mono hsub_pos
      _ = (P_e.map (shiftOffspring t)).real
            {o' | (1 : ℝ) ≤ (bbpreEnv L (shiftEnv t e) M₀ i o' : ℝ)} :=
            (map_measureReal_apply (measurable_shiftOffspring t) hS_meas).symm
      _ = (offspringProductMeasure κ (shiftEnv t e)).real
            {o' | (1 : ℝ) ≤ (bbpreEnv L (shiftEnv t e) M₀ i o' : ℝ)} := by
            rw [offspringProductMeasure_map_shift]
  have he_shift : ∀ j < i,
      Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ (shiftEnv t e j)) ∧
        Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ (shiftEnv t e j)) := fun j hj ↦ by
    rw [shiftEnv_apply]; exact he (t + j) (Nat.add_lt_add_left hj t)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := offspringProductMeasure κ (shiftEnv t e))
    (f := fun o' ↦ (bbpreEnv L (shiftEnv t e) M₀ i o' : ℝ))
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    (integrable_bbpreEnv hL hg hβ (shiftEnv t e) M₀ i he_shift) 1
  rw [one_mul] at hmarkov
  have hbound := integral_bbpreEnv_le hL hg hβ (shiftEnv t e) M₀ i he_shift
  rw [rwWalkEnv_shiftEnv] at hbound
  exact hreal_mono.trans (hmarkov.trans hbound)

/-- Shifted-start extinction bound for Lemma 8 (`eq:extinction-second`):
`P_e.real {o | 0 < N_{t + k}(o) ∧ N_t(o) ≤ M₀} ≤ M₀ * exp(min_{i ≤ k} (S_{t + i}(e) - S_t(e)))`. -/
theorem measureReal_bbpreEnv_add_pos_and_le {L : ℕ → ℕ → ℝ → ℕ}
    (hL : IsSuperadditiveMating L) {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ} {α β : ℝ}
    (hg : HasLipApproxMating L g lam rho α) (hβ : 1 < β)
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (e : ℕ → ℝ) (N t k M₀ : ℕ)
    (he : ∀ j < t + k,
      Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ (e j)) ∧
        Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ (e j))) :
    (offspringProductMeasure κ e).real
        {o | 0 < bbpreEnv L e N (t + k) o ∧ bbpreEnv L e N t o ≤ M₀} ≤
      (M₀ : ℝ) * Real.exp ((Finset.Iic k).inf' ⟨0, mem_Iic.mpr (Nat.zero_le k)⟩
        (fun i ↦ rwWalkEnv g κ e (t + i) - rwWalkEnv g κ e t)) := by
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_inf'
    (⟨0, mem_Iic.mpr (Nat.zero_le k)⟩ : (Finset.Iic k).Nonempty)
    (fun i ↦ rwWalkEnv g κ e (t + i) - rwWalkEnv g κ e t)
  rw [hi₀_eq]
  have hi₀_le : i₀ ≤ k := mem_Iic.mp hi₀_mem
  exact measureReal_bbpreEnv_add_pos_and_le_of_le hL hg hβ e N t k M₀ i₀ hi₀_le
    fun j hj ↦ he j (hj.trans_le (Nat.add_le_add_left hi₀_le t))

/-! ### Lemma 4 (Part II): Bochner-Integral Quenched Residual Bound -/

/-- Quenched integrability of `|bbpreResidualEnv L g κ e N n o| ^ α⁻¹` under
`offspringProductMeasure κ e` (combining Lemma 4 Part I and `integrable_bbpreEnv`). -/
theorem integrable_bbpreResidualEnv_rpow {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L)
    {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ} {α β : ℝ}
    (hg : HasLipApproxMating L g lam rho α) (hα_half : 1 / 2 ≤ α) (hβ : 1 < β)
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (e : ℕ → ℝ) (N n : ℕ)
    (hg_pos : 0 < g (condMeanFst κ (e n)) (condMeanSnd κ (e n)) (e n))
    (he_beta : ∀ i < n,
      Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ (e i)) ∧
        Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ (e i)))
    (he1 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ α⁻¹) (κ (e n)))
    (he2 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ α⁻¹) (κ (e n))) :
    Integrable (fun o ↦ |bbpreResidualEnv L g κ e N n o| ^ α⁻¹)
      (offspringProductMeasure κ e) := by
  let P_e := offspringProductMeasure κ e
  have hint_n := integrable_bbpreEnv hL hg hβ e N n he_beta
  have hlin_n : ∫⁻ o, (bbpreEnv L e N n o : ℝ≥0∞) ∂P_e < ⊤ := by
    have hfin := (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)).mp hint_n.hasFiniteIntegral
    simpa only [ENNReal.ofReal_natCast] using hfin
  have h_lt_top : ∫⁻ o, ENNReal.ofReal (|bbpreResidualEnv L g κ e N n o| ^ α⁻¹) ∂P_e < ⊤ :=
    (lintegral_bbpreResidualEnv_rpow_le hg hα_half e N n hg_pos he1 he2).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlin_n)
  have hmeas_res : Measurable (bbpreResidualEnv L g κ e N n) := by
    rw [bbpreResidualEnv_def]
    exact (measurable_from_top.comp (bbpreEnv_measurable' L e N (n + 1))).sub
      ((measurable_from_top.comp (bbpreEnv_measurable' L e N n)).mul_const _)
  have hmeas : AEStronglyMeasurable (fun o ↦ |bbpreResidualEnv L g κ e N n o| ^ α⁻¹) P_e :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr (inv_nonneg.mpr hg.alpha_pos.le)).measurable.comp
      hmeas_res).aestronglyMeasurable
  exact ⟨hmeas, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mpr h_lt_top⟩

/-- Lemma 4 (`lemma:step-bound`), Bochner-integral quenched form (repaired with `1 / 2 ≤ α`
and `exp (2 * zetaFn ...)`). -/
theorem integral_bbpreResidualEnv_rpow_le {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L)
    {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ} {α β : ℝ}
    (hg : HasLipApproxMating L g lam rho α) (hα_half : 1 / 2 ≤ α) (hβ : 1 < β)
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (e : ℕ → ℝ) (N n : ℕ)
    (hg_pos : 0 < g (condMeanFst κ (e n)) (condMeanSnd κ (e n)) (e n))
    (he_beta : ∀ i < n,
      Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ (e i)) ∧
        Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ (e i)))
    (he1 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ α⁻¹) (κ (e n)))
    (he2 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ α⁻¹) (κ (e n))) :
    ∫ o, |bbpreResidualEnv L g κ e N n o| ^ α⁻¹ ∂(offspringProductMeasure κ e) ≤
      stepBoundConst α * Real.exp (2 * zetaFn lam rho κ α (e n)) *
        ∫ o, (bbpreEnv L e N n o : ℝ) ∂(offspringProductMeasure κ e) := by
  let P_e := offspringProductMeasure κ e
  have hint_res := integrable_bbpreResidualEnv_rpow hL hg hα_half hβ e N n hg_pos he_beta he1 he2
  have hint_n := integrable_bbpreEnv hL hg hβ e N n he_beta
  let C := stepBoundConst α * Real.exp (2 * zetaFn lam rho κ α (e n))
  have hC_nn : 0 ≤ C := mul_nonneg (stepBoundConst_pos α).le (Real.exp_pos _).le
  have h_enn : ENNReal.ofReal (∫ o, |bbpreResidualEnv L g κ e N n o| ^ α⁻¹ ∂P_e) ≤
      ENNReal.ofReal (C * ∫ o, (bbpreEnv L e N n o : ℝ) ∂P_e) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_res
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_mul hC_nn,
      ofReal_integral_eq_lintegral_ofReal hint_n
        (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
    exact lintegral_bbpreResidualEnv_rpow_le hg hα_half e N n hg_pos he1 he2
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC_nn (integral_nonneg fun _ ↦ Nat.cast_nonneg _))).mp h_enn

/-- Almost sure `condDistrib` form of Lemma 4 (`lemma:step-bound`) under `IsBBPRE`. -/
theorem condDistrib_integral_bbpreResidualEnv_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℕ → Ω → ℝ} {F M : ℕ → ℕ → Ω → ℕ}
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (hP : IsBBPRE P η F M κ)
    {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L) {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α β : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (hα_half : 1 / 2 ≤ α) (hC5 : HasFiniteOffspringMoments P η κ β)
    (hEnv : HasFiniteEnvMoments P η lam rho g κ α β) (N n : ℕ) :
    ∀ᵐ e ∂(P.map (envSeq η)),
      ∫ o, |bbpreResidualEnv L g κ e N n o| ^ α⁻¹
          ∂(condDistrib (offspringArray F M) (envSeq η) P e) ≤
        stepBoundConst α * Real.exp (2 * zetaFn lam rho κ α (e n)) *
          ∫ o, (bbpreEnv L e N n o : ℝ)
            ∂(condDistrib (offspringArray F M) (envSeq η) P e) := by
  filter_upwards [hP.condDistrib_offspring, hP.ae_forall_env hEnv.ae_g_pos,
    hP.ae_forall_env hC5.ae_integrable_rpow,
    hP.ae_forall_env hEnv.ae_integrable_inv_alpha] with e he_law hg_pos he_beta he_inv
  rw [he_law]
  exact integral_bbpreResidualEnv_rpow_le hL hg hα_half hC5.one_lt_beta e N n (hg_pos n)
    (fun i _ ↦ he_beta i) (he_inv n).1 (he_inv n).2

/-- Conditional expectation corollary of Lemma 4 under `P` when `|R_n| ^ α⁻¹` and `N_n` are
`P`-integrable. -/
theorem condExp_bbpreResidual_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : ℕ → Ω → ℝ} {F M : ℕ → ℕ → Ω → ℕ}
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (hP : IsBBPRE P η F M κ)
    {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α β : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (hα_half : 1 / 2 ≤ α) (hC5 : HasFiniteOffspringMoments P η κ β)
    (hEnv : HasFiniteEnvMoments P η lam rho g κ α β) (N n : ℕ)
    (h_int_n : Integrable (fun ω ↦ (bbpre L F M η N n ω : ℝ)) P)
    (h_int_res : Integrable (fun ω ↦ |bbpreResidual L F M η g κ N n ω| ^ α⁻¹) P) :
    P[fun ω ↦ |bbpreResidual L F M η g κ N n ω| ^ α⁻¹ | envSigma η] ≤ᵐ[P]
      fun ω ↦ stepBoundConst α * Real.exp (2 * zeta lam rho κ α η n ω) *
        P[fun ω ↦ (bbpre L F M η N n ω : ℝ) | envSigma η] ω := by
  have hm_n : StronglyMeasurable (Function.uncurry fun e o ↦ (bbpreEnv L e N n o : ℝ)) :=
    (measurable_from_top.comp (bbpreEnv_uncurry_measurable hL_meas N n)).stronglyMeasurable
  have hm_res : StronglyMeasurable
      (Function.uncurry fun e o ↦ |bbpreResidualEnv L g κ e N n o| ^ α⁻¹) := by
    have hres_u : Measurable
        (fun p : (ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ) ↦ bbpreResidualEnv L g κ p.1 N n p.2) := by
      simp_rw [bbpreResidualEnv_apply]
      exact (measurable_from_top.comp (bbpreEnv_uncurry_measurable hL_meas N (n + 1))).sub
        ((measurable_from_top.comp (bbpreEnv_uncurry_measurable hL_meas N n)).mul
          (Real.measurable_exp.comp
            ((hg.measurable_xiFn hL_meas κ).comp
              ((measurable_pi_apply n).comp measurable_fst))))
    exact ((continuous_abs.rpow_const fun _ ↦
      Or.inr (inv_nonneg.mpr hg.alpha_pos.le)).measurable.comp hres_u).stronglyMeasurable
  have heq_n : (fun ω ↦ (bbpre L F M η N n ω : ℝ)) =
      fun ω ↦ (bbpreEnv L (envSeq η ω) N n (offspringArray F M ω) : ℝ) :=
    funext fun ω ↦ by rw [bbpre_eq_bbpreEnv]
  have heq_res : (fun ω ↦ |bbpreResidual L F M η g κ N n ω| ^ α⁻¹) =
      fun ω ↦ |bbpreResidualEnv L g κ (envSeq η ω) N n (offspringArray F M ω)| ^ α⁻¹ :=
    funext fun ω ↦ by rw [bbpreResidual_eq_bbpreResidualEnv]
  have hcond_n := hP.condExp_ae_eq_integral_offspringProduct hm_n (heq_n ▸ h_int_n)
  have hcond_res := hP.condExp_ae_eq_integral_offspringProduct hm_res (heq_res ▸ h_int_res)
  rw [← heq_n] at hcond_n
  rw [← heq_res] at hcond_res
  filter_upwards [hcond_n, hcond_res, hP.ae_forall_eta hEnv.ae_g_pos,
    hP.ae_forall_eta hC5.ae_integrable_rpow,
    hP.ae_forall_eta hEnv.ae_integrable_inv_alpha] with ω hω_n hω_res hg_pos hβ_ω hinv_ω
  rw [hω_res, hω_n, zeta_apply, ← envSeq_apply η ω n]
  exact integral_bbpreResidualEnv_rpow_le hL hg hα_half hC5.one_lt_beta (envSeq η ω) N n
    (by simpa only [envSeq_apply] using hg_pos n)
    (fun i _ ↦ by simpa only [envSeq_apply] using hβ_ω i)
    (by simpa only [envSeq_apply] using (hinv_ω n).1)
    (by simpa only [envSeq_apply] using (hinv_ω n).2)

/-! ### Lemma 6 (`lemma:residual-bound`): Accumulated Residual Bound -/

/-- Shifted telescoping decomposition (`k ≤ n`):
`N_n - N_k exp(S_n - S_k) = ∑_{i ∈ Ico k n} R_i exp(S_n - S_{i + 1})`. -/
theorem bbpreEnv_sub_mul_exp_eq_sum_Ico (L : ℕ → ℕ → ℝ → ℕ) (g : ℝ → ℝ → ℝ → ℝ)
    (κ : Kernel ℝ (ℕ × ℕ)) (e : ℕ → ℝ) (N : ℕ) {k n : ℕ} (hkn : k ≤ n)
    (o : ℕ → ℕ → ℕ × ℕ) :
    (bbpreEnv L e N n o : ℝ) -
        (bbpreEnv L e N k o : ℝ) * Real.exp (rwWalkEnv g κ e n - rwWalkEnv g κ e k) =
      ∑ i ∈ Ico k n, bbpreResidualEnv L g κ e N i o *
        Real.exp (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  clear hkn
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : k + (d + 1) = (k + d) + 1 := by omega
    rw [hstep, sum_Ico_succ_top (Nat.le_add_right k d)]
    have hmul : ∑ i ∈ Ico k (k + d),
        bbpreResidualEnv L g κ e N i o *
          Real.exp (rwWalkEnv g κ e (k + d + 1) - rwWalkEnv g κ e (i + 1)) =
        (∑ i ∈ Ico k (k + d), bbpreResidualEnv L g κ e N i o *
          Real.exp (rwWalkEnv g κ e (k + d) - rwWalkEnv g κ e (i + 1))) *
          Real.exp (xiFn g κ (e (k + d))) := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [rwWalkEnv_succ, mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hmul, ← ih, sub_self, Real.exp_zero, mul_one, bbpreResidualEnv_apply,
      rwWalkEnv_succ]
    have hexp : Real.exp (rwWalkEnv g κ e (k + d) + xiFn g κ (e (k + d)) - rwWalkEnv g κ e k) =
        Real.exp (rwWalkEnv g κ e (k + d) - rwWalkEnv g κ e k) *
          Real.exp (xiFn g κ (e (k + d))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring

/-- Telescoping decomposition from generation `0`:
`(bbpreEnv L e N n o : ℝ) - N * exp(S_n(e)) = ∑_{i < n} R_i * exp(S_n(e) - S_{i + 1}(e))`. -/
theorem bbpreEnv_sub_mul_exp_eq_sum (L : ℕ → ℕ → ℝ → ℕ) (g : ℝ → ℝ → ℝ → ℝ)
    (κ : Kernel ℝ (ℕ × ℕ)) (e : ℕ → ℝ) (N n : ℕ) (o : ℕ → ℕ → ℕ × ℕ) :
    (bbpreEnv L e N n o : ℝ) - (N : ℝ) * Real.exp (rwWalkEnv g κ e n) =
      ∑ i ∈ range n, bbpreResidualEnv L g κ e N i o *
        Real.exp (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1)) := by
  simpa [Nat.Ico_zero_eq_range] using bbpreEnv_sub_mul_exp_eq_sum_Ico L g κ e N (Nat.zero_le n) o

/-- Quenched integrability of `|(bbpreEnv L e N n o : ℝ) - N * exp(S_n(e))| ^ α⁻¹` under
`offspringProductMeasure κ e`. -/
theorem integrable_bbpreEnv_sub_mul_exp_rpow {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L)
    {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ} {α β : ℝ}
    (hg : HasLipApproxMating L g lam rho α) (hα_half : 1 / 2 ≤ α) (hβ : 1 < β)
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (e : ℕ → ℝ) (N n : ℕ)
    (hg_pos : ∀ i < n, 0 < g (condMeanFst κ (e i)) (condMeanSnd κ (e i)) (e i))
    (he_beta : ∀ i < n,
      Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ (e i)) ∧
        Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ (e i)))
    (he_inv : ∀ i < n,
      Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ α⁻¹) (κ (e i)) ∧
        Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ α⁻¹) (κ (e i))) :
    Integrable (fun o ↦ |(bbpreEnv L e N n o : ℝ) - (N : ℝ) * Real.exp (rwWalkEnv g κ e n)| ^ α⁻¹)
      (offspringProductMeasure κ e) := by
  have heq : (fun o ↦ |(bbpreEnv L e N n o : ℝ) - (N : ℝ) * Real.exp (rwWalkEnv g κ e n)| ^ α⁻¹) =
      fun o ↦ |∑ i ∈ range n, bbpreResidualEnv L g κ e N i o *
        Real.exp (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))| ^ α⁻¹ :=
    funext fun o ↦ by rw [bbpreEnv_sub_mul_exp_eq_sum]
  rw [heq]
  have hq_ge : 1 ≤ α⁻¹ := ((one_lt_inv₀ hg.alpha_pos).mpr hg.alpha_lt_one).le
  refine integrable_abs_sum_rpow hq_ge (fun i _ ↦ ?_) (fun i hi ↦ ?_)
  · have hmeas_res : Measurable (bbpreResidualEnv L g κ e N i) := by
      rw [bbpreResidualEnv_def]
      exact (measurable_from_top.comp (bbpreEnv_measurable' L e N (i + 1))).sub
        ((measurable_from_top.comp (bbpreEnv_measurable' L e N i)).mul_const _)
    exact (hmeas_res.mul_const _).aemeasurable
  · have hi_lt : i < n := mem_range.mp hi
    have hres_int := integrable_bbpreResidualEnv_rpow hL hg hα_half hβ e N i (hg_pos i hi_lt)
      (fun j hj ↦ he_beta j (hj.trans hi_lt)) (he_inv i hi_lt).1 (he_inv i hi_lt).2
    have hfun : (fun o ↦ |bbpreResidualEnv L g κ e N i o *
        Real.exp (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))| ^ α⁻¹) =
        fun o ↦ (Real.exp (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))) ^ α⁻¹ *
          |bbpreResidualEnv L g κ e N i o| ^ α⁻¹ := by
      ext o
      rw [abs_mul, abs_of_pos (Real.exp_pos _),
        Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, mul_comm]
    rw [hfun]
    exact hres_int.const_mul _

/-- Lemma 6 (`lemma:residual-bound`), quenched `offspringProductMeasure κ e` form (repaired with
`1 / 2 ≤ α` and `2 * zetaFn ... (e i)`). -/
theorem integral_bbpreEnv_sub_mul_exp_rpow_le {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L)
    {g : ℝ → ℝ → ℝ → ℝ} {lam rho : ℝ → ℝ} {α β : ℝ}
    (hg : HasLipApproxMating L g lam rho α) (hα_half : 1 / 2 ≤ α) (hβ : 1 < β)
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (e : ℕ → ℝ) (N n : ℕ)
    (hg_pos : ∀ i < n, 0 < g (condMeanFst κ (e i)) (condMeanSnd κ (e i)) (e i))
    (he_beta : ∀ i < n,
      Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ β) (κ (e i)) ∧
        Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ β) (κ (e i)))
    (he_inv : ∀ i < n,
      Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ α⁻¹) (κ (e i)) ∧
        Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ) ^ α⁻¹) (κ (e i))) :
    ∫ o, |(bbpreEnv L e N n o : ℝ) - (N : ℝ) * Real.exp (rwWalkEnv g κ e n)| ^ α⁻¹
        ∂(offspringProductMeasure κ e) ≤
      stepBoundConst α * (n : ℝ) ^ (α⁻¹ - 1) * (N : ℝ) * Real.exp (rwWalkEnv g κ e n) *
        ∑ i ∈ range n, Real.exp (2 * zetaFn lam rho κ α (e i) - xiFn g κ (e i) +
          (α⁻¹ - 1) * (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))) := by
  let P_e := offspringProductMeasure κ e
  have hq_ge : 1 ≤ α⁻¹ := ((one_lt_inv₀ hg.alpha_pos).mpr hg.alpha_lt_one).le
  have hint_lhs := integrable_bbpreEnv_sub_mul_exp_rpow hL hg hα_half hβ e N n hg_pos he_beta he_inv
  have hterm_int : ∀ i ∈ range n,
      Integrable (fun o ↦ Real.exp (α⁻¹ * (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))) *
        |bbpreResidualEnv L g κ e N i o| ^ α⁻¹) P_e := fun i hi ↦ by
    have hi_lt : i < n := mem_range.mp hi
    exact (integrable_bbpreResidualEnv_rpow hL hg hα_half hβ e N i (hg_pos i hi_lt)
      (fun j hj ↦ he_beta j (hj.trans hi_lt)) (he_inv i hi_lt).1 (he_inv i hi_lt).2).const_mul _
  have hpt : ∀ o : ℕ → ℕ → ℕ × ℕ,
      |(bbpreEnv L e N n o : ℝ) - (N : ℝ) * Real.exp (rwWalkEnv g κ e n)| ^ α⁻¹ ≤
        (n : ℝ) ^ (α⁻¹ - 1) * ∑ i ∈ range n,
          Real.exp (α⁻¹ * (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))) *
            |bbpreResidualEnv L g κ e N i o| ^ α⁻¹ := fun o ↦ by
    rw [bbpreEnv_sub_mul_exp_eq_sum]
    calc
      |∑ i ∈ range n, bbpreResidualEnv L g κ e N i o *
            Real.exp (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))| ^ α⁻¹
        ≤ (∑ i ∈ range n, |bbpreResidualEnv L g κ e N i o *
            Real.exp (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))|) ^ α⁻¹ :=
            Real.rpow_le_rpow (abs_nonneg _) (abs_sum_le_sum_abs _ _) (zero_le_one.trans hq_ge)
      _ ≤ (n : ℝ) ^ (α⁻¹ - 1) * ∑ i ∈ range n,
            |bbpreResidualEnv L g κ e N i o *
              Real.exp (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))| ^ α⁻¹ :=
            sum_range_rpow_le n _ hq_ge fun _ _ ↦ abs_nonneg _
      _ = (n : ℝ) ^ (α⁻¹ - 1) * ∑ i ∈ range n,
            Real.exp (α⁻¹ * (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))) *
              |bbpreResidualEnv L g κ e N i o| ^ α⁻¹ := by
            congr 1
            refine sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_of_pos (Real.exp_pos _),
              Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, mul_comm,
              ← Real.exp_mul, mul_comm _ α⁻¹]
  have h1 : ∫ o, |(bbpreEnv L e N n o : ℝ) - (N : ℝ) * Real.exp (rwWalkEnv g κ e n)| ^ α⁻¹ ∂P_e ≤
      (n : ℝ) ^ (α⁻¹ - 1) * ∑ i ∈ range n,
        Real.exp (α⁻¹ * (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))) *
          ∫ o, |bbpreResidualEnv L g κ e N i o| ^ α⁻¹ ∂P_e := by
    refine (integral_mono hint_lhs ((integrable_finsetSum _ hterm_int).const_mul _) hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ hterm_int]
    congr 1
    exact sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hsum_le :
      ∑ i ∈ range n, Real.exp (α⁻¹ * (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))) *
          ∫ o, |bbpreResidualEnv L g κ e N i o| ^ α⁻¹ ∂P_e ≤
        ∑ i ∈ range n, stepBoundConst α * (N : ℝ) * Real.exp (rwWalkEnv g κ e n) *
          Real.exp (2 * zetaFn lam rho κ α (e i) - xiFn g κ (e i) +
            (α⁻¹ - 1) * (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))) := by
    refine sum_le_sum fun i hi ↦ ?_
    have hi_lt : i < n := mem_range.mp hi
    have h4 := integral_bbpreResidualEnv_rpow_le hL hg hα_half hβ e N i (hg_pos i hi_lt)
      (fun j hj ↦ he_beta j (hj.trans hi_lt)) (he_inv i hi_lt).1 (he_inv i hi_lt).2
    have h5 := integral_bbpreEnv_le hL hg hβ e N i fun j hj ↦ he_beta j (hj.trans hi_lt)
    have h45 : ∫ o, |bbpreResidualEnv L g κ e N i o| ^ α⁻¹ ∂P_e ≤
        stepBoundConst α * Real.exp (2 * zetaFn lam rho κ α (e i)) *
          ((N : ℝ) * Real.exp (rwWalkEnv g κ e i)) :=
      h4.trans (mul_le_mul_of_nonneg_left h5
        (mul_nonneg (stepBoundConst_pos α).le (Real.exp_pos _).le))
    have hexp : Real.exp (α⁻¹ * (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))) *
          (stepBoundConst α * Real.exp (2 * zetaFn lam rho κ α (e i)) *
            ((N : ℝ) * Real.exp (rwWalkEnv g κ e i))) =
        stepBoundConst α * (N : ℝ) * Real.exp (rwWalkEnv g κ e n) *
          Real.exp (2 * zetaFn lam rho κ α (e i) - xiFn g κ (e i) +
            (α⁻¹ - 1) * (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))) := by
      have hlhs :
          Real.exp (α⁻¹ * (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))) *
            (stepBoundConst α * Real.exp (2 * zetaFn lam rho κ α (e i)) *
              ((N : ℝ) * Real.exp (rwWalkEnv g κ e i))) =
          stepBoundConst α * (N : ℝ) *
            (Real.exp (α⁻¹ * (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))) *
              Real.exp (2 * zetaFn lam rho κ α (e i)) * Real.exp (rwWalkEnv g κ e i)) := by ring
      rw [hlhs, ← Real.exp_add, ← Real.exp_add, mul_assoc (stepBoundConst α * (N : ℝ)),
        ← Real.exp_add]
      congr 2
      rw [rwWalkEnv_succ]
      ring
    exact (mul_le_mul_of_nonneg_left h45 (Real.exp_pos _).le).trans_eq hexp
  calc
    ∫ o, |(bbpreEnv L e N n o : ℝ) - (N : ℝ) * Real.exp (rwWalkEnv g κ e n)| ^ α⁻¹ ∂P_e
      ≤ (n : ℝ) ^ (α⁻¹ - 1) * ∑ i ∈ range n,
          stepBoundConst α * (N : ℝ) * Real.exp (rwWalkEnv g κ e n) *
            Real.exp (2 * zetaFn lam rho κ α (e i) - xiFn g κ (e i) +
              (α⁻¹ - 1) * (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))) :=
          h1.trans (mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    _ = stepBoundConst α * (n : ℝ) ^ (α⁻¹ - 1) * (N : ℝ) * Real.exp (rwWalkEnv g κ e n) *
          ∑ i ∈ range n, Real.exp (2 * zetaFn lam rho κ α (e i) - xiFn g κ (e i) +
            (α⁻¹ - 1) * (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))) := by
          rw [← mul_sum]; ring

/-- Almost sure `condDistrib` form of Lemma 6 (`lemma:residual-bound`) under `IsBBPRE`. -/
theorem condDistrib_integral_bbpreEnv_sub_mul_exp_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℕ → Ω → ℝ} {F M : ℕ → ℕ → Ω → ℕ}
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (hP : IsBBPRE P η F M κ)
    {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L) {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α β : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (hα_half : 1 / 2 ≤ α) (hC5 : HasFiniteOffspringMoments P η κ β)
    (hEnv : HasFiniteEnvMoments P η lam rho g κ α β) (N n : ℕ) :
    ∀ᵐ e ∂(P.map (envSeq η)),
      ∫ o, |(bbpreEnv L e N n o : ℝ) - (N : ℝ) * Real.exp (rwWalkEnv g κ e n)| ^ α⁻¹
          ∂(condDistrib (offspringArray F M) (envSeq η) P e) ≤
        stepBoundConst α * (n : ℝ) ^ (α⁻¹ - 1) * (N : ℝ) * Real.exp (rwWalkEnv g κ e n) *
          ∑ i ∈ range n, Real.exp (2 * zetaFn lam rho κ α (e i) - xiFn g κ (e i) +
            (α⁻¹ - 1) * (rwWalkEnv g κ e n - rwWalkEnv g κ e (i + 1))) := by
  filter_upwards [hP.condDistrib_offspring, hP.ae_forall_env hEnv.ae_g_pos,
    hP.ae_forall_env hC5.ae_integrable_rpow,
    hP.ae_forall_env hEnv.ae_integrable_inv_alpha] with e he_law hg_pos he_beta he_inv
  rw [he_law]
  exact integral_bbpreEnv_sub_mul_exp_rpow_le hL hg hα_half hC5.one_lt_beta e N n
    (fun i _ ↦ hg_pos i) (fun i _ ↦ he_beta i) (fun i _ ↦ he_inv i)

/-- Conditional expectation corollary of Lemma 6 under `P` when `|N_n - N e^{S_n}| ^ α⁻¹` is
`P`-integrable. -/
theorem condExp_bbpre_sub_mul_exp_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : ℕ → Ω → ℝ} {F M : ℕ → ℕ → Ω → ℕ}
    {κ : Kernel ℝ (ℕ × ℕ)} [IsMarkovKernel κ] (hP : IsBBPRE P η F M κ)
    {L : ℕ → ℕ → ℝ → ℕ} (hL : IsSuperadditiveMating L)
    (hL_meas : ∀ x y : ℕ, Measurable (fun z ↦ L x y z)) {g : ℝ → ℝ → ℝ → ℝ}
    {lam rho : ℝ → ℝ} {α β : ℝ} (hg : HasLipApproxMating L g lam rho α)
    (hα_half : 1 / 2 ≤ α) (hC5 : HasFiniteOffspringMoments P η κ β)
    (hEnv : HasFiniteEnvMoments P η lam rho g κ α β) (N n : ℕ)
    (h_int : Integrable (fun ω ↦
      |(bbpre L F M η N n ω : ℝ) - (N : ℝ) * Real.exp (rwWalk (xi g κ η) n ω)| ^ α⁻¹) P) :
    P[fun ω ↦ |(bbpre L F M η N n ω : ℝ) -
        (N : ℝ) * Real.exp (rwWalk (xi g κ η) n ω)| ^ α⁻¹ | envSigma η] ≤ᵐ[P]
      fun ω ↦ stepBoundConst α * (n : ℝ) ^ (α⁻¹ - 1) * (N : ℝ) *
        Real.exp (rwWalk (xi g κ η) n ω) *
          ∑ i ∈ range n, Real.exp (2 * zeta lam rho κ α η i ω - xi g κ η i ω +
            (α⁻¹ - 1) * (rwWalk (xi g κ η) n ω - rwWalk (xi g κ η) (i + 1) ω)) := by
  have hm : StronglyMeasurable (Function.uncurry fun e o ↦
      |(bbpreEnv L e N n o : ℝ) - (N : ℝ) * Real.exp (rwWalkEnv g κ e n)| ^ α⁻¹) := by
    have hdiff : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℕ → ℕ × ℕ) ↦
        (bbpreEnv L p.1 N n p.2 : ℝ) - (N : ℝ) * Real.exp (rwWalkEnv g κ p.1 n)) :=
      (measurable_from_top.comp (bbpreEnv_uncurry_measurable hL_meas N n)).sub
        ((Real.measurable_exp.comp
          ((hg.measurable_rwWalkEnv hL_meas κ n).comp measurable_fst)).const_mul _)
    exact ((continuous_abs.rpow_const fun _ ↦
      Or.inr (inv_nonneg.mpr hg.alpha_pos.le)).measurable.comp hdiff).stronglyMeasurable
  have heq : (fun ω ↦ |(bbpre L F M η N n ω : ℝ) -
        (N : ℝ) * Real.exp (rwWalk (xi g κ η) n ω)| ^ α⁻¹) =
      fun ω ↦ |(bbpreEnv L (envSeq η ω) N n (offspringArray F M ω) : ℝ) -
        (N : ℝ) * Real.exp (rwWalkEnv g κ (envSeq η ω) n)| ^ α⁻¹ :=
    funext fun ω ↦ by rw [bbpre_eq_bbpreEnv, rwWalk_eq_rwWalkEnv]
  have hcond := hP.condExp_ae_eq_integral_offspringProduct hm (heq ▸ h_int)
  rw [← heq] at hcond
  filter_upwards [hcond, hP.ae_forall_eta hEnv.ae_g_pos, hP.ae_forall_eta hC5.ae_integrable_rpow,
    hP.ae_forall_eta hEnv.ae_integrable_inv_alpha] with ω hω hg_pos hβ_ω hinv_ω
  rw [hω]
  simp_rw [zeta_apply, xi_apply, rwWalk_eq_rwWalkEnv]
  simpa only [envSeq_apply] using
    integral_bbpreEnv_sub_mul_exp_rpow_le hL hg hα_half hC5.one_lt_beta (envSeq η ω) N n
      (fun i _ ↦ by simpa only [envSeq_apply] using hg_pos i)
      (fun i _ ↦ by simpa only [envSeq_apply] using hβ_ω i)
      (fun i _ ↦ by simpa only [envSeq_apply] using hinv_ω i)

end Papers.arxiv_2411_07737

end
