module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Micheli, Anastasios Tsiamis, John
   Lygeros, "Data-Driven Distributionally Robust System Level Synthesis", arXiv:2405.18142 (v1),
   https://arxiv.org/abs/2405.18142. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18142.Defs

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Distribution Shift Decomposition (`arXiv:2405.18142v1`, Section III & Appendices A–B)

This module formalizes the characterization of the 1-Wasserstein distribution shift between the
nominal empirical predictive distribution $\bar{\mathbb{P}}_\pi^{\hat{\mathcal{M}}}$ and the actual
closed-loop distribution $\mathbb{P}_\pi^{\mathcal{M}}$ from Section III and Appendices A–B of
Micheli, Tsiamis, and Lygeros (`arXiv:2405.18142v1`):

- **Lemma 1 (`model_mismatch_bound`)**: bounds the Wasserstein distance between
  $\bar{\mathbb{P}}_\pi^{\hat{\mathcal{M}}}$ and $\bar{\mathbb{P}}_\pi^{\mathcal{M}}$ via the
  diagonal empirical coupling and exact resolvent residual identity.
- **Remark 2 (`planned_sub_collected_eq_of_old_controller`)**: expresses the trajectory residual
  $\Phi \hat{\mathbf{w}}^i - [\mathbf{x}^i; \mathbf{u}^i]$ as
  $(\Phi - \Phi^{\mathrm{old}}) \hat{\mathbf{w}}^i$ when data were collected under a causal linear
  controller with nominal SLS response $\Phi^{\mathrm{old}}$.
- **Lemma 2 (`disturbance_uncertainty_bound`)**: bounds the Wasserstein distance
  between $\bar{\mathbb{P}}_\pi^{\mathcal{M}}$ and $\mathbb{P}_\pi^{\mathcal{M}}$ by
  $\|R_\Phi \Phi Z\|_1 \, d_W(\bar{\mathbb{P}}_{\mathbf{w}}, \mathbb{P}_{\mathbf{w}})$, excluding
  the first $n$ columns of $R_\Phi \Phi$ via the deterministic shared initial condition $x_0$.
- **Theorem 1 (`distribution_shift_bound`)**: combines the Wasserstein
  triangle inequality (`eq:Triangle_inequality`), Lemma 1, and Lemma 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_18142

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

/-! ### 1. Exact empirical coupling bound and Lemma 1 (Model mismatch) -/

private lemma finset_sum_meas_apply {α ι : Type*} [MeasurableSpace α]
    (u : Finset ι) (m : ι → Measure α) (s : Set α) :
    (∑ i ∈ u, m i) s = ∑ i ∈ u, m i s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp [Finset.sum_insert hjt, ih]

private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂(∑ i ∈ s, m i) = ∑ i ∈ s, ∫⁻ a, f a ∂(m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt, lintegral_add_measure, ih, Finset.sum_insert hjt]

/-- Every uniform empirical distribution on `L1Space ι` has finite first moment. -/
theorem hasFiniteMoment_empirical {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (y : Fin N → L1Space ι) :
    TauCeti.HasFiniteMoment 1
      (TauCeti.Probability.empiricalMeasureOfFintype y : Measure (L1Space ι)) := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top one_ne_zero ENNReal.one_ne_top 0]
  simp only [ENNReal.toReal_one, ENNReal.rpow_one]
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, lintegral_finset_sum_meas]
  refine ne_of_lt (ENNReal.sum_lt_top.mpr fun i _ ↦ ?_)
  rw [lintegral_smul_measure,
    lintegral_dirac' _ (f := fun a : L1Space ι ↦ edist 0 a) (measurable_const.edist measurable_id)]
  simp only [edist_dist, Fintype.card_fin, smul_eq_mul]
  exact ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (by exact_mod_cast NeZero.pos N)) ENNReal.ofReal_lt_top

/-- Upper bound on the 1-Wasserstein distance (`wassersteinEDist 1`) between two uniform empirical
distributions over `Fin N` via the paired Dirac coupling (`eq:lemma1`,
`sections/appendix.tex`, lines 4–10). -/
theorem wassersteinEDist_empirical_le_avg {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (y₁ y₂ : Fin N → L1Space ι) :
    TauCeti.wassersteinEDist 1
      (TauCeti.Probability.empiricalMeasureOfFintype y₁ : Measure (L1Space ι))
      (TauCeti.Probability.empiricalMeasureOfFintype y₂ : Measure (L1Space ι)) ≤
      ENNReal.ofReal ((1 / (N : ℝ)) * ∑ i : Fin N, ‖y₁ i - y₂ i‖) := by
  let w : ℝ≥0∞ := ((N : ℕ) : ℝ≥0∞)⁻¹
  let π : Measure (L1Space ι × L1Space ι) :=
    ∑ i : Fin N, w • Measure.dirac (y₁ i, y₂ i)
  have hcoupl : TauCeti.IsCoupling π
      (TauCeti.Probability.empiricalMeasureOfFintype y₁ : Measure (L1Space ι))
      (TauCeti.Probability.empiricalMeasureOfFintype y₂ : Measure (L1Space ι)) := by
    refine ⟨?_, ?_⟩
    · ext s hs
      rw [Measure.fst_apply hs, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
      dsimp only [π]
      rw [finset_sum_meas_apply, finset_sum_meas_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs]
      by_cases hy : y₁ i ∈ s <;> simp [w, Fintype.card_fin, hy]
    · ext s hs
      rw [Measure.snd_apply hs, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
      dsimp only [π]
      rw [finset_sum_meas_apply, finset_sum_meas_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurable_snd hs), Measure.dirac_apply' _ hs]
      by_cases hy : y₂ i ∈ s <;> simp [w, Fintype.card_fin, hy]
  refine (TauCeti.wassersteinEDist_le hcoupl 1).trans ?_
  rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
  dsimp only [π]
  rw [lintegral_finset_sum_meas]
  have hterm :
      (∑ i : Fin N, ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂(w • Measure.dirac (y₁ i, y₂ i))) =
        w * ∑ i : Fin N, edist (y₁ i) (y₂ i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eNorm_eq_self]
    rw [lintegral_smul_measure, lintegral_dirac' _ measurable_edist]
    rfl
  rw [hterm]
  have hsum_eq :
      (∑ i : Fin N, edist (y₁ i) (y₂ i)) =
        ENNReal.ofReal (∑ i : Fin N, ‖y₁ i - y₂ i‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ norm_nonneg _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [edist_dist, dist_eq_norm]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hw_eq : w = ENNReal.ofReal ((N : ℝ)⁻¹) := by
    dsimp only [w]
    rw [ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast]
  rw [hsum_eq, hw_eq, one_div, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg N))]

/-- Real-valued empirical 1-Wasserstein coupling bound (`eq:lemma1`, `sections/appendix.tex`,
lines 4–10). -/
theorem wassersteinDist1_empirical_le_avg {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (y₁ y₂ : Fin N → L1Space ι) :
    wassersteinDist1
      (TauCeti.Probability.empiricalMeasureOfFintype y₁ : Measure (L1Space ι))
      (TauCeti.Probability.empiricalMeasureOfFintype y₂ : Measure (L1Space ι)) ≤
      (1 / (N : ℝ)) * ∑ i : Fin N, ‖y₁ i - y₂ i‖ := by
  rw [wassersteinDist1_def]
  have hnn : 0 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, ‖y₁ i - y₂ i‖ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  exact ENNReal.toReal_le_of_le_ofReal hnn (wassersteinEDist_empirical_le_avg y₁ y₂)

/-- Exact relation between true and reconstructed disturbance samples
$\mathbf{w}^i = \hat{\mathbf{w}}^i + Z \Delta\mathcal{M} [\mathbf{x}^i; \mathbf{u}^i]$
(`sections/appendix.tex`, line 16). -/
theorem trueDisturbance_eq_reconstructed_add_mismatch {T n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (x_i : Fin (T + 1) → Fin n → ℝ)
    (u_i : Fin (T + 1) → Fin m → ℝ) (w_i : Fin T → Fin n → ℝ)
    (hdyn : x_i 0 = x₀ ∧
      ∀ k : Fin T, x_i k.succ = A *ᵥ x_i k.castSucc + B *ᵥ u_i k.castSucc + w_i k) :
    stackDisturbance x₀ w_i =
      reconstructedDisturbance T A_hat B_hat x_i u_i +
        (Matrix.blockDownshift T (Fin n) ℝ * modelMismatchMatrix T A B A_hat B_hat) *ᵥ
          stackStateInput x_i u_i := by
  have hbatch := (ltiDynamics_iff_batch A B x₀ x_i u_i w_i).mp hdyn
  set Z := Matrix.blockDownshift T (Fin n) ℝ
  have hΔ :
      (Z * modelMismatchMatrix T A B A_hat B_hat) *ᵥ stackStateInput x_i u_i =
        Z *ᵥ (batchStateMatrix T A_hat *ᵥ Matrix.stackVec x_i) -
          Z *ᵥ (batchStateMatrix T A *ᵥ Matrix.stackVec x_i) +
        (Z *ᵥ (batchInputMatrix T B_hat *ᵥ Matrix.stackVec u_i) -
          Z *ᵥ (batchInputMatrix T B *ᵥ Matrix.stackVec u_i)) := by
    rw [← mulVec_mulVec, modelMismatchMatrix_eq_sub, sub_mulVec, batchModelMatrix_def,
      batchModelMatrix_def, stackStateInput_def, Matrix.fromCols_mulVec, Matrix.fromCols_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, mulVec_sub, mulVec_add]
    abel
  ext p
  have hp := congrFun hbatch p
  have hΔp := congrFun hΔ p
  have hrec := congrFun (reconstructedDisturbance_def T A_hat B_hat x_i u_i) p
  simp only [Pi.add_apply, Pi.sub_apply] at hp hΔp hrec ⊢
  linarith

/-- Pointwise residual identity between predicted and empirical closed-loop trajectories:
$\hat{\mathbf{y}}^i - \mathbf{y}_{\mathrm{cl}}^i =
R_\Phi \Phi Z \Delta\mathcal{M} (\Phi \hat{\mathbf{w}}^i - [\mathbf{x}^i; \mathbf{u}^i])$
(`sections/appendix.tex`, lines 15–18). -/
theorem predicted_sub_empiricalClosedLoop_eq {T n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hΦx : Φ_x.IsBlockLowerTriangular) (hΦu : Φ_u.IsBlockLowerTriangular)
    (x₀ : Fin n → ℝ) (x_i : Fin (T + 1) → Fin n → ℝ)
    (u_i : Fin (T + 1) → Fin m → ℝ) (w_i : Fin T → Fin n → ℝ)
    (hdyn : x_i 0 = x₀ ∧
      ∀ k : Fin T, x_i k.succ = A *ᵥ x_i k.castSucc + B *ᵥ u_i k.castSucc + w_i k) :
    predictedTrajectory A_hat B_hat Φ_x Φ_u x_i u_i -
      empiricalClosedLoopTrajectory T A B A_hat B_hat Φ_x Φ_u (stackDisturbance x₀ w_i) =
      (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
        Matrix.blockDownshift T (Fin n) ℝ * modelMismatchMatrix T A B A_hat B_hat) *ᵥ
        (predictedTrajectory A_hat B_hat Φ_x Φ_u x_i u_i - stackStateInput x_i u_i) := by
  set RΦ := slsResolvent T A B A_hat B_hat Φ_x Φ_u
  set Φ := slsResponse Φ_x Φ_u
  set Z := Matrix.blockDownshift T (Fin n) ℝ
  set ΔM := modelMismatchMatrix T A B A_hat B_hat
  set what := reconstructedDisturbance T A_hat B_hat x_i u_i
  set xu := stackStateInput x_i u_i
  have hw := trueDisturbance_eq_reconstructed_add_mismatch A B A_hat B_hat x₀ x_i u_i w_i hdyn
  have h1sub := one_sub_slsResolvent_eq A B A_hat B_hat hΦx hΦu
  rw [predictedTrajectory_def, empiricalClosedLoopTrajectory_def, hw]
  have hterm1 : (RΦ * Φ) *ᵥ what = RΦ *ᵥ (Φ *ᵥ what) :=
    (mulVec_mulVec what RΦ Φ).symm
  have hterm2 : (RΦ * Φ) *ᵥ ((Z * ΔM) *ᵥ xu) = (RΦ * Φ * Z * ΔM) *ᵥ xu := by
    rw [mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  calc
    Φ *ᵥ what - (RΦ * Φ) *ᵥ (what + (Z * ΔM) *ᵥ xu)
        = (1 - RΦ) *ᵥ (Φ *ᵥ what) - (RΦ * Φ * Z * ΔM) *ᵥ xu := by
            rw [mulVec_add, hterm1, hterm2, sub_mulVec, one_mulVec]
            abel
    _ = (RΦ * (Φ * Z * ΔM)) *ᵥ (Φ *ᵥ what) - (RΦ * Φ * Z * ΔM) *ᵥ xu := by
          rw [h1sub]
    _ = (RΦ * Φ * Z * ΔM) *ᵥ (Φ *ᵥ what - xu) := by
          have hassoc : RΦ * (Φ * Z * ΔM) = RΦ * Φ * Z * ΔM := by
            simp only [Matrix.mul_assoc]
          rw [hassoc, ← mulVec_sub]

/-- **Lemma 1 (Model mismatch, `sections/SLS_distribution_shift.tex`,
lines 61–69)**: upper bound on the 1-Wasserstein distance between the empirical predictive
distribution $\bar{\mathbb{P}}_\pi^{\hat{\mathcal{M}}}$ and the empirical closed-loop distribution
$\bar{\mathbb{P}}_\pi^{\mathcal{M}}$. -/
theorem model_mismatch_bound {N T n m : ℕ} [NeZero N]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hΦx : Φ_x.IsBlockLowerTriangular) (hΦu : Φ_u.IsBlockLowerTriangular)
    (x₀ : Fin n → ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (w_sample : Fin N → Fin T → Fin n → ℝ)
    (hdyn : ∀ i : Fin N, x_sample i 0 = x₀ ∧
      ∀ k : Fin T,
        x_sample i k.succ =
          A *ᵥ x_sample i k.castSucc + B *ᵥ u_sample i k.castSucc + w_sample i k) :
    wassersteinDist1
      (predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample)
      (empiricalClosedLoopLaw A B A_hat B_hat Φ_x Φ_u
        (fun i ↦ stackDisturbance x₀ (w_sample i))) ≤
      (1 / (N : ℝ)) * ∑ i : Fin N,
        ‖toL1 ((slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
          Matrix.blockDownshift T (Fin n) ℝ * modelMismatchMatrix T A B A_hat B_hat) *ᵥ
          (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i) -
            stackStateInput (x_sample i) (u_sample i)))‖ := by
  rw [predictiveEmpiricalLaw_def, empiricalClosedLoopLaw_def]
  refine (wassersteinDist1_empirical_le_avg _ _).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hres := predicted_sub_empiricalClosedLoop_eq A B A_hat B_hat hΦx hΦu
    x₀ (x_sample i) (u_sample i) (w_sample i) (hdyn i)
  have htoL1 :
      toL1 (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i)) -
        toL1 (empiricalClosedLoopTrajectory T A B A_hat B_hat Φ_x Φ_u
          (stackDisturbance x₀ (w_sample i))) =
      toL1 (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i) -
        empiricalClosedLoopTrajectory T A B A_hat B_hat Φ_x Φ_u
          (stackDisturbance x₀ (w_sample i))) := by
    ext p
    rfl
  rw [htoL1, hres]

/-- **Remark 2 (`sections/SLS_distribution_shift.tex`, lines 47–55)**: if a collected trajectory
$(\mathbf{x}^i, \mathbf{u}^i)$ was generated under a causal linear state-feedback controller
$\mathcal{K}^{\mathrm{old}} = \Phi_u^{\mathrm{old}} (\Phi_x^{\mathrm{old}})^{-1}$ where
$(\Phi_x^{\mathrm{old}}, \Phi_u^{\mathrm{old}})$ satisfies nominal SLS achievability on
$(\hat{A}, \hat{B})$, then
$\Phi \hat{\mathbf{w}}^i - [\mathbf{x}^i; \mathbf{u}^i] =
(\Phi - \Phi^{\mathrm{old}}) \hat{\mathbf{w}}^i$. -/
theorem planned_sub_collected_eq_of_old_controller {T n m : ℕ}
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    {Φ_x_old : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u_old : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hOld : IsNominalSLSAchievable T A_hat B_hat Φ_x_old Φ_u_old)
    (x_i : Fin (T + 1) → Fin n → ℝ) (u_i : Fin (T + 1) → Fin m → ℝ)
    (hpol_old : Matrix.stackVec u_i = (Φ_u_old * Φ_x_old⁻¹) *ᵥ Matrix.stackVec x_i) :
    predictedTrajectory A_hat B_hat Φ_x Φ_u x_i u_i - stackStateInput x_i u_i =
      (slsResponse Φ_x Φ_u - slsResponse Φ_x_old Φ_u_old) *ᵥ
        reconstructedDisturbance T A_hat B_hat x_i u_i := by
  have huOld : IsUnit Φ_x_old :=
    (Matrix.sls_feedback_of_achievable T A_hat B_hat (1 : Matrix (Fin n) (Fin n) ℝ) hOld).1
  have hdetOld : IsUnit Φ_x_old.det := (isUnit_iff_isUnit_det _).mp huOld
  set Z := Matrix.blockDownshift T (Fin n) ℝ
  set K_old := Φ_u_old * Φ_x_old⁻¹
  have hKΦ : K_old * Φ_x_old = Φ_u_old := by
    simp only [K_old, Matrix.mul_assoc, nonsing_inv_mul _ hdetOld, Matrix.mul_one]
  have hleft_inv :
      Φ_x_old * (1 - Z * batchStateMatrix T A_hat - Z * batchInputMatrix T B_hat * K_old) = 1 := by
    have hright_inv :
        (1 - Z * batchStateMatrix T A_hat - Z * batchInputMatrix T B_hat * K_old) * Φ_x_old =
          1 := by
      calc
        (1 - Z * batchStateMatrix T A_hat - Z * batchInputMatrix T B_hat * K_old) * Φ_x_old
            = (1 - Z * batchStateMatrix T A_hat) * Φ_x_old -
                Z * batchInputMatrix T B_hat * (K_old * Φ_x_old) := by
                  rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (1 - Z * batchStateMatrix T A_hat) * Φ_x_old -
              Z * batchInputMatrix T B_hat * Φ_u_old := by rw [hKΦ]
        _ = 1 := hOld.2.2
    exact mul_eq_one_comm.mp hright_inv
  have hwhat_eq :
      reconstructedDisturbance T A_hat B_hat x_i u_i =
        (1 - Z * batchStateMatrix T A_hat - Z * batchInputMatrix T B_hat * K_old) *ᵥ
          Matrix.stackVec x_i := by
    rw [reconstructedDisturbance_def, hpol_old]
    simp only [Z, sub_mulVec, one_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hx_eq : Φ_x_old *ᵥ reconstructedDisturbance T A_hat B_hat x_i u_i = Matrix.stackVec x_i := by
    rw [hwhat_eq, mulVec_mulVec, hleft_inv, one_mulVec]
  have hu_eq : Φ_u_old *ᵥ reconstructedDisturbance T A_hat B_hat x_i u_i = Matrix.stackVec u_i := by
    rw [hpol_old, ← hx_eq, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hdetOld,
      Matrix.mul_one]
  have hold_xu :
      slsResponse Φ_x_old Φ_u_old *ᵥ reconstructedDisturbance T A_hat B_hat x_i u_i =
        stackStateInput x_i u_i := by
    rw [slsResponse_mulVec, hx_eq, hu_eq, stackStateInput_def]
  rw [predictedTrajectory_def, ← hold_xu, sub_mulVec]

/-! ### 2. Column-exclusion identity and Lemma 2 (Disturbance distribution uncertainty) -/

/-- For any vector $\delta$ on `StateIdx T n` with zero initial block ($\delta(0, j) = 0$),
$Z Z^\top \delta = \delta$ (`sections/appendix.tex`, line 38). -/
theorem blockDownshift_mul_transpose_mulVec_of_zero_init {T n : ℕ}
    {δ : StateIdx T n → ℝ} (hδ : ∀ j : Fin n, δ (0, j) = 0) :
    Matrix.blockDownshift T (Fin n) ℝ *ᵥ ((Matrix.blockDownshift T (Fin n) ℝ)ᵀ *ᵥ δ) = δ := by
  set Z := Matrix.blockDownshift T (Fin n) ℝ
  set v := Zᵀ *ᵥ δ
  have hZT : ∀ (τ : Fin T) (j : Fin n), v (τ.castSucc, j) = δ (τ.succ, j) := by
    intro τ j
    simp only [v, Z, mulVec, dotProduct, transpose_apply, Matrix.blockDownshift_apply,
      Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single τ.succ]
    · simp [Fin.val_succ, Fin.val_castSucc, Matrix.one_apply]
    · intro s _ hs
      have hne : s.val ≠ τ.val + 1 := by
        intro hval
        apply hs
        exact Fin.ext (by simpa [Fin.val_succ] using hval)
      simp [Fin.val_castSucc, hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ τ.succ))
  change Z *ᵥ v = δ
  ext ⟨t, i⟩
  refine Fin.cases ?_ ?_ t
  · simp [Z, mulVec, dotProduct, hδ i]
  · intro τ
    rw [mulVec, dotProduct]
    simp only [Z, Matrix.blockDownshift_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single τ.castSucc]
    · simp only [Fin.val_succ, Fin.val_castSucc, ↓reduceIte, Matrix.one_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      exact hZT τ i
    · intro s _ hs
      have hne : τ.val ≠ s.val := fun hval ↦
        hs (Fin.ext (by simpa [Fin.val_castSucc] using hval.symm))
      simp [Fin.val_succ, hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ τ.castSucc))

/-- `Zᵀ` has induced $\ell_1$ norm at most $1$, so $\|Z^\top v\|_1 \le \|v\|_1$. -/
theorem norm_toL1_blockDownshift_transpose_mulVec_le {T n : ℕ} (v : StateIdx T n → ℝ) :
    ‖toL1 ((Matrix.blockDownshift T (Fin n) ℝ)ᵀ *ᵥ v)‖ ≤ ‖toL1 v‖ := by
  have hnorm : ((Matrix.blockDownshift T (Fin n) ℝ)ᵀ).l1OpNorm ≤ 1 := by
    rw [l1OpNorm_le_iff zero_le_one]
    rintro ⟨t, j⟩
    simp only [transpose_apply, Matrix.blockDownshift_apply, Fintype.sum_prod_type]
    refine Fin.cases ?_ ?_ t
    · simp
    · intro τ
      rw [Finset.sum_eq_single τ.castSucc]
      · rw [Finset.sum_eq_single j]
        · simp [Fin.val_succ, Fin.val_castSucc]
        · intro k _ hkj
          simp [Fin.val_succ, Fin.val_castSucc, Ne.symm hkj]
        · intro hj
          exact False.elim (hj (Finset.mem_univ j))
      · intro s _ hs
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : τ.val ≠ s.val := fun hval ↦
          hs (Fin.ext (by simpa [Fin.val_castSucc] using hval.symm))
        simp [Fin.val_succ, hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ τ.castSucc))
  exact (norm_toL1_mulVec_le _ v).trans (mul_le_of_le_one_left (norm_nonneg _) hnorm)

/-- Extended-real 1-Wasserstein pushforward bound excluding the first $n$ columns of $R_\Phi \Phi$
when both disturbance distributions share the deterministic initial condition $x_0$
(`sections/appendix.tex`, lines 28–38). -/
theorem wassersteinEDist_closedLoop_le_mul {T n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x₀ : Fin n → ℝ)
    {P₁ P₂ : Measure (L1Space (StateIdx T n))}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁ : ∀ᵐ w ∂P₁, ∀ j : Fin n, (WithLp.ofLp w : StateIdx T n → ℝ) (0, j) = x₀ j)
    (hP₂ : ∀ᵐ w ∂P₂, ∀ j : Fin n, (WithLp.ofLp w : StateIdx T n → ℝ) (0, j) = x₀ j) :
    TauCeti.wassersteinEDist 1
      (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u P₁)
      (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u P₂) ≤
      ENNReal.ofReal ((slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
        Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm) *
        TauCeti.wassersteinEDist 1 P₁ P₂ := by
  set M := slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u
  set Z := Matrix.blockDownshift T (Fin n) ℝ
  let w₀ : StateIdx T n → ℝ := stackDisturbance x₀ 0
  let F : L1Space (StateIdx T n) → L1Space (TrajIdx T n m) :=
    fun w ↦ toL1 (M *ᵥ w₀ + (M * Z) *ᵥ (Zᵀ *ᵥ ((WithLp.ofLp w : StateIdx T n → ℝ) - w₀)))
  let K : ℝ≥0 := ⟨(M * Z).l1OpNorm, Matrix.l1OpNorm_nonneg (M * Z)⟩
  have hLip : LipschitzWith K F := by
    refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff :
        F w₁ - F w₂ =
          toL1 ((M * Z) *ᵥ (Zᵀ *ᵥ (WithLp.ofLp (w₁ - w₂) : StateIdx T n → ℝ))) := by
      ext p
      have hsub_v :
          ((WithLp.ofLp w₁ : StateIdx T n → ℝ) - w₀) -
            ((WithLp.ofLp w₂ : StateIdx T n → ℝ) - w₀) =
            (WithLp.ofLp (w₁ - w₂) : StateIdx T n → ℝ) := by
        ext q
        simp
      have hlin :
          (M *ᵥ w₀ + (M * Z) *ᵥ (Zᵀ *ᵥ ((WithLp.ofLp w₁ : StateIdx T n → ℝ) - w₀))) -
            (M *ᵥ w₀ + (M * Z) *ᵥ (Zᵀ *ᵥ ((WithLp.ofLp w₂ : StateIdx T n → ℝ) - w₀))) =
            (M * Z) *ᵥ (Zᵀ *ᵥ (WithLp.ofLp (w₁ - w₂) : StateIdx T n → ℝ)) := by
        rw [add_sub_add_left_eq_sub, ← mulVec_sub, ← mulVec_sub, hsub_v]
      exact congrFun hlin p
    rw [hdiff]
    exact (norm_toL1_mulVec_le (M * Z) _).trans
      (mul_le_mul_of_nonneg_left (norm_toL1_blockDownshift_transpose_mulVec_le _)
        (Matrix.l1OpNorm_nonneg _))
  have hF_meas : Measurable F := hLip.continuous.measurable
  have hF_eq : ∀ w : L1Space (StateIdx T n),
      (∀ j : Fin n, (WithLp.ofLp w : StateIdx T n → ℝ) (0, j) = x₀ j) →
        F w = matrixToL1CLM M w := by
    intro w hw0
    have hδ0 : ∀ j : Fin n, ((WithLp.ofLp w : StateIdx T n → ℝ) - w₀) (0, j) = 0 := by
      intro j
      simp [w₀, hw0 j]
    have hZZT := blockDownshift_mul_transpose_mulVec_of_zero_init hδ0
    have hvec :
        M *ᵥ w₀ + (M * Z) *ᵥ (Zᵀ *ᵥ ((WithLp.ofLp w : StateIdx T n → ℝ) - w₀)) =
          M *ᵥ (WithLp.ofLp w : StateIdx T n → ℝ) := by
      rw [← mulVec_mulVec _ M Z, hZZT, ← mulVec_add, add_sub_cancel]
    have hclm : matrixToL1CLM M w = toL1 (M *ᵥ (WithLp.ofLp w : StateIdx T n → ℝ)) := by
      simpa using matrixToL1CLM_apply M (WithLp.ofLp w)
    dsimp only [F]
    rw [hvec, hclm]
  have hmap₁ : P₁.map F = closedLoopLaw T A B A_hat B_hat Φ_x Φ_u P₁ := by
    rw [closedLoopLaw_def]
    exact Measure.map_congr (hP₁.mono hF_eq)
  have hmap₂ : P₂.map F = closedLoopLaw T A B A_hat B_hat Φ_x Φ_u P₂ := by
    rw [closedLoopLaw_def]
    exact Measure.map_congr (hP₂.mono hF_eq)
  rw [← hmap₁, ← hmap₂]
  have hle := TauCeti.wassersteinEDist_map_le_mul (p := 1) measurable_edist hF_meas hLip P₁ P₂
  have hK : (K : ℝ≥0∞) = ENNReal.ofReal ((M * Z).l1OpNorm) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (Matrix.l1OpNorm_nonneg (M * Z))]
    rfl
  simpa only [hK, M, Z, Matrix.mul_assoc] using hle

/-- **Lemma 2 (Disturbance distribution uncertainty,
`sections/SLS_distribution_shift.tex`, lines 71–76)**: upper bound on the 1-Wasserstein distance
between the empirical closed-loop distribution $\bar{\mathbb{P}}_\pi^{\mathcal{M}}$ and the true
closed-loop distribution $\mathbb{P}_\pi^{\mathcal{M}}$. -/
theorem disturbance_uncertainty_bound {N T n m : ℕ} [NeZero N]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x₀ : Fin n → ℝ)
    (w_sample : Fin N → Fin T → Fin n → ℝ)
    (P_w : Measure (L1Space (NoiseIdx T n))) [IsProbabilityMeasure P_w]
    (hMom : TauCeti.HasFiniteMoment 1 (liftedDisturbanceLaw x₀ P_w)) :
    wassersteinDist1
      (empiricalClosedLoopLaw A B A_hat B_hat Φ_x Φ_u
        (fun i ↦ stackDisturbance x₀ (w_sample i)))
      (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u (liftedDisturbanceLaw x₀ P_w)) ≤
      (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
        Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm *
        wassersteinDist1
          (trueEmpiricalDisturbanceLaw (fun i ↦ stackDisturbance x₀ (w_sample i)))
          (liftedDisturbanceLaw x₀ P_w) := by
  set P_emp_w := trueEmpiricalDisturbanceLaw (fun i ↦ stackDisturbance x₀ (w_sample i))
    with hP_emp_w_def
  set P_bw := liftedDisturbanceLaw x₀ P_w with hP_bw_def
  set C := (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
    Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm
  have hemp_cl_eq :
      empiricalClosedLoopLaw A B A_hat B_hat Φ_x Φ_u
        (fun i ↦ stackDisturbance x₀ (w_sample i)) =
        closedLoopLaw T A B A_hat B_hat Φ_x Φ_u P_emp_w := by
    let f := matrixToL1CLM (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u)
    have hf_meas : Measurable f := f.continuous.measurable
    ext s hs
    rw [empiricalClosedLoopLaw_def, closedLoopLaw_def, Measure.map_apply hf_meas hs,
      hP_emp_w_def, trueEmpiricalDisturbanceLaw_def,
      TauCeti.Probability.empiricalMeasureOfFintype_apply hs,
      TauCeti.Probability.empiricalMeasureOfFintype_apply (hf_meas hs)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfi :
        f (toL1 (stackDisturbance x₀ (w_sample i))) =
          toL1 (empiricalClosedLoopTrajectory T A B A_hat B_hat Φ_x Φ_u
            (stackDisturbance x₀ (w_sample i))) := by
      simp [f, matrixToL1CLM_apply, empiricalClosedLoopTrajectory_def]
    by_cases hmem : toL1 (stackDisturbance x₀ (w_sample i)) ∈ f ⁻¹' s
    · have hmem' :
          toL1 (empiricalClosedLoopTrajectory T A B A_hat B_hat Φ_x Φ_u
            (stackDisturbance x₀ (w_sample i))) ∈ s := by
        rwa [Set.mem_preimage, hfi] at hmem
      simp [hmem, hmem']
    · have hmem' :
          toL1 (empiricalClosedLoopTrajectory T A B A_hat B_hat Φ_x Φ_u
            (stackDisturbance x₀ (w_sample i))) ∉ s := by
        rwa [Set.mem_preimage, hfi] at hmem
      simp [hmem, hmem']
  have hae₁ : ∀ᵐ w ∂P_emp_w,
      ∀ j : Fin n, (WithLp.ofLp w : StateIdx T n → ℝ) (0, j) = x₀ j := by
    rw [ae_iff]
    have hsub :
        {w : L1Space (StateIdx T n) |
          ¬∀ j : Fin n, (WithLp.ofLp w : StateIdx T n → ℝ) (0, j) = x₀ j} ⊆
          (Set.range fun i : Fin N ↦ toL1 (stackDisturbance x₀ (w_sample i)))ᶜ := by
      rintro w hw ⟨i, rfl⟩
      exact hw fun j ↦ stackDisturbance_zero x₀ (w_sample i) j
    refine measure_mono_null hsub ?_
    have hmeas_compl :
        MeasurableSet ((Set.range fun i : Fin N ↦ toL1 (stackDisturbance x₀ (w_sample i)))ᶜ) :=
      (Set.finite_range _).isClosed.measurableSet.compl
    rw [hP_emp_w_def, trueEmpiricalDisturbanceLaw_def,
      TauCeti.Probability.empiricalMeasureOfFintype_apply hmeas_compl]
    simp
  have hae₂ : ∀ᵐ w ∂P_bw,
      ∀ j : Fin n, (WithLp.ofLp w : StateIdx T n → ℝ) (0, j) = x₀ j := by
    rw [ae_iff]
    have hmeas_set :
        MeasurableSet
          {w : L1Space (StateIdx T n) |
            ∀ j : Fin n, (WithLp.ofLp w : StateIdx T n → ℝ) (0, j) = x₀ j} := by
      have heq :
          {w : L1Space (StateIdx T n) |
            ∀ j : Fin n, (WithLp.ofLp w : StateIdx T n → ℝ) (0, j) = x₀ j} =
            ⋂ j : Fin n,
              {w : L1Space (StateIdx T n) |
                (WithLp.ofLp w : StateIdx T n → ℝ) (0, j) = x₀ j} := by
        ext w
        simp
      rw [heq]
      refine MeasurableSet.iInter fun j ↦ isClosed_eq ?_ continuous_const |>.measurableSet
      exact (continuous_apply (0, j)).comp (PiLp.continuous_ofLp 1 _)
    have hcompl_eq :
        {w : L1Space (StateIdx T n) |
          ¬∀ j : Fin n, (WithLp.ofLp w : StateIdx T n → ℝ) (0, j) = x₀ j} =
        {w : L1Space (StateIdx T n) |
          ∀ j : Fin n, (WithLp.ofLp w : StateIdx T n → ℝ) (0, j) = x₀ j}ᶜ := rfl
    rw [hcompl_eq, hP_bw_def, liftedDisturbanceLaw_def,
      Measure.map_apply (isometry_prependInitL1 x₀).continuous.measurable hmeas_set.compl]
    have hpre :
        prependInitL1 x₀ ⁻¹'
          {w : L1Space (StateIdx T n) |
            ∀ j : Fin n, (WithLp.ofLp w : StateIdx T n → ℝ) (0, j) = x₀ j}ᶜ = ∅ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_not]
      intro j
      exact prependInitL1_zero x₀ w j
    simp [hpre]
  have hed := wassersteinEDist_closedLoop_le_mul A B A_hat B_hat Φ_x Φ_u x₀ hae₁ hae₂
  rw [← hemp_cl_eq] at hed
  have hMom_emp : TauCeti.HasFiniteMoment 1 P_emp_w := by
    rw [hP_emp_w_def, trueEmpiricalDisturbanceLaw_def]
    exact hasFiniteMoment_empirical _
  have hne_top : TauCeti.wassersteinEDist 1 P_emp_w P_bw ≠ ⊤ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hMom).mp hMom_emp
  have hprod_ne_top : ENNReal.ofReal C * TauCeti.wassersteinEDist 1 P_emp_w P_bw ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_top
  rw [wassersteinDist1_def, wassersteinDist1_def]
  exact (ENNReal.toReal_mono hprod_ne_top hed).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Matrix.l1OpNorm_nonneg _)])

/-! ### 3. Triangle inequality and Theorem 1 (Distribution Shift) -/

/-- Real-valued 1-Wasserstein triangle inequality decomposing the shift between
$\bar{\mathbb{P}}_\pi^{\hat{\mathcal{M}}}$ and $\mathbb{P}_\pi^{\mathcal{M}}$ through
$\bar{\mathbb{P}}_\pi^{\mathcal{M}}$ (`eq:Triangle_inequality`,
`sections/SLS_distribution_shift.tex`, lines 16–18). -/
theorem wassersteinDist1_predictive_closedLoop_le_add {N T n m : ℕ} [NeZero N]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    (Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ)
    (Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ)
    (x₀ : Fin n → ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (w_sample : Fin N → Fin T → Fin n → ℝ)
    (P_w : Measure (L1Space (NoiseIdx T n))) [IsProbabilityMeasure P_w]
    (hMom : TauCeti.HasFiniteMoment 1 (liftedDisturbanceLaw x₀ P_w)) :
    wassersteinDist1
      (predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample)
      (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u (liftedDisturbanceLaw x₀ P_w)) ≤
      wassersteinDist1
        (predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample)
        (empiricalClosedLoopLaw A B A_hat B_hat Φ_x Φ_u
          (fun i ↦ stackDisturbance x₀ (w_sample i))) +
      wassersteinDist1
        (empiricalClosedLoopLaw A B A_hat B_hat Φ_x Φ_u
          (fun i ↦ stackDisturbance x₀ (w_sample i)))
        (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u (liftedDisturbanceLaw x₀ P_w)) := by
  set P₁ := predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample with hP₁_def
  set P₂ := empiricalClosedLoopLaw A B A_hat B_hat Φ_x Φ_u
    (fun i ↦ stackDisturbance x₀ (w_sample i)) with hP₂_def
  set P₃ := closedLoopLaw T A B A_hat B_hat Φ_x Φ_u (liftedDisturbanceLaw x₀ P_w) with hP₃_def
  have htri := TauCeti.wassersteinEDist_triangle measurable_edist le_rfl P₁ P₂ P₃
  have hMom₁ : TauCeti.HasFiniteMoment 1 P₁ := by
    rw [hP₁_def, predictiveEmpiricalLaw_def]
    exact hasFiniteMoment_empirical _
  have hMom₂ : TauCeti.HasFiniteMoment 1 P₂ := by
    rw [hP₂_def, empiricalClosedLoopLaw_def]
    exact hasFiniteMoment_empirical _
  let hCLM := matrixToL1CLM (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u)
  have hMom₃ : TauCeti.HasFiniteMoment 1 P₃ := by
    rw [hP₃_def, closedLoopLaw_def]
    exact hMom.map (fun y ↦ measurable_const.edist measurable_id)
      hCLM.continuous.measurable hCLM.lipschitzWith
  have h12_ne_top : TauCeti.wassersteinEDist 1 P₁ P₂ ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hMom₁).mp hMom₂
  have h23_ne_top : TauCeti.wassersteinEDist 1 P₂ P₃ ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hMom₂).mp hMom₃
  rw [wassersteinDist1_def, wassersteinDist1_def, wassersteinDist1_def,
    ← ENNReal.toReal_add h12_ne_top h23_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h12_ne_top, h23_ne_top⟩) htri

/-- **Theorem 1 (Distribution Shift,
`sections/SLS_distribution_shift.tex`, lines 31–42)**: upper bound on the 1-Wasserstein distance
between the nominal empirical predictive distribution $\bar{\mathbb{P}}_\pi^{\hat{\mathcal{M}}}$ and
the true closed-loop distribution $\mathbb{P}_\pi^{\mathcal{M}}$. -/
theorem distribution_shift_bound {N T n m : ℕ} [NeZero N]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (A_hat : Matrix (Fin n) (Fin n) ℝ) (B_hat : Matrix (Fin n) (Fin m) ℝ)
    {Φ_x : Matrix (StateIdx T n) (StateIdx T n) ℝ}
    {Φ_u : Matrix (InputIdx T m) (StateIdx T n) ℝ}
    (hΦx : Φ_x.IsBlockLowerTriangular) (hΦu : Φ_u.IsBlockLowerTriangular)
    (x₀ : Fin n → ℝ)
    (x_sample : Fin N → Fin (T + 1) → Fin n → ℝ)
    (u_sample : Fin N → Fin (T + 1) → Fin m → ℝ)
    (w_sample : Fin N → Fin T → Fin n → ℝ)
    (hdyn : ∀ i : Fin N, x_sample i 0 = x₀ ∧
      ∀ k : Fin T,
        x_sample i k.succ =
          A *ᵥ x_sample i k.castSucc + B *ᵥ u_sample i k.castSucc + w_sample i k)
    (P_w : Measure (L1Space (NoiseIdx T n))) [IsProbabilityMeasure P_w]
    (hMom : TauCeti.HasFiniteMoment 1 (liftedDisturbanceLaw x₀ P_w)) :
    wassersteinDist1
      (predictiveEmpiricalLaw A_hat B_hat Φ_x Φ_u x_sample u_sample)
      (closedLoopLaw T A B A_hat B_hat Φ_x Φ_u (liftedDisturbanceLaw x₀ P_w)) ≤
      (1 / (N : ℝ)) * ∑ i : Fin N,
        ‖toL1 ((slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
          Matrix.blockDownshift T (Fin n) ℝ * modelMismatchMatrix T A B A_hat B_hat) *ᵥ
          (predictedTrajectory A_hat B_hat Φ_x Φ_u (x_sample i) (u_sample i) -
            stackStateInput (x_sample i) (u_sample i)))‖ +
      (slsResolvent T A B A_hat B_hat Φ_x Φ_u * slsResponse Φ_x Φ_u *
        Matrix.blockDownshift T (Fin n) ℝ).l1OpNorm *
        wassersteinDist1
          (trueEmpiricalDisturbanceLaw (fun i ↦ stackDisturbance x₀ (w_sample i)))
          (liftedDisturbanceLaw x₀ P_w) :=
  (wassersteinDist1_predictive_closedLoop_le_add A B A_hat B_hat Φ_x Φ_u
    x₀ x_sample u_sample w_sample P_w hMom).trans
    (add_le_add
      (model_mismatch_bound A B A_hat B_hat hΦx hΦu x₀ x_sample u_sample w_sample hdyn)
      (disturbance_uncertainty_bound A B A_hat B_hat Φ_x Φ_u x₀ w_sample P_w hMom))

end Papers.arxiv_2405_18142
