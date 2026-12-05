module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19553.SmcSystem
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# SMC Unnormalized Weight Moments and Schweizer MSE Comparison

Formalizes path-prefix conditioning on `smcTrajectory`, unbiasedness of the unnormalized
weighted measure `\nu_k^N` (`integral_nuN_eq`), the exact one-step second-moment recursion
(`integral_nuN_sq_succ`), the initial variance formula (`variance_nuN_zero`), and Schweizer's MSE
comparison lemma (`mse_etaN_le_centered`, `Lemma \ref{l:2.2}`).

## Main declarations

- `Papers.arxiv_2405_19553.truncatePath`: constant extension of finite-horizon particle paths.
- `Papers.arxiv_2405_19553.integral_nuN_eq`: unbiasedness `𝔼[ν_k^N(f)] = μ_k(f)`.
- `Papers.arxiv_2405_19553.integral_nuN_sq_succ`: one-step second-moment recursion for `ν_k^N`.
- `Papers.arxiv_2405_19553.variance_nuN_zero`: initial variance `(1/N) Var_{μ_0}(f)`.
- `Papers.arxiv_2405_19553.mse_etaN_le_centered` (`Lemma \ref{l:2.2}`): centered MSE bound for
  `η_k^N` via `ν_k^N`.

## Source correspondence

- `main.tex` (`arXiv:2405.19553v1`), Lemma `l:2.2`
  (`\cite[Lemma 2.2]{schweizer}`, line 1014).

## Formalization notes

- In `Lemma \ref{l:2.2}` (`main.tex` line 1014), the right-hand side writes `Var(\nu_n^N(f))`
  without centering `f` by `\mu_n(f)`; `mse_etaN_le_centered` states the sharp centered form using
  `Var(\nu_n^N(f - \mu_n(f)))`, and `mse_etaN_le_of_integral_eq_zero` states the zero-mean
  specialization. See `Counterexamples.lean` and `README.md`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Preorder
open PaperLib.ProbabilityTheory (kellererTrajectoryMeasure markovHistoryKernel_apply
  map_frestrictLe_kellererTrajectoryMeasure_compProd map_eval_zero_kellererTrajectoryMeasure)
open scoped ENNReal BigOperators

namespace Papers.arxiv_2405_19553

section SmcTrajectoryMoments

variable {E : Type*} [MeasurableSpace E]

omit [MeasurableSpace E] in
/-- Extend a finite-horizon particle path `Finset.Iic k → Fin N → E` constantly after `k`. -/
def truncatePath {N : ℕ} (k : ℕ) (x : Finset.Iic k → Fin N → E) : ℕ → Fin N → E :=
  fun j ↦ if hj : j ≤ k then x ⟨j, Finset.mem_Iic.mpr hj⟩ else x ⟨k, Finset.mem_Iic.mpr le_rfl⟩

private lemma measurable_truncatePath {N : ℕ} (k : ℕ) :
    Measurable (truncatePath (E := E) (N := N) k) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  dsimp [truncatePath]
  split_ifs <;> exact measurable_pi_apply _

omit [MeasurableSpace E] in
lemma etaN_truncatePath {N : ℕ} {j k : ℕ} (hjk : j ≤ k) (f : E → ℝ)
    (ω : ℕ → Fin N → E) :
    etaN j f (truncatePath k (frestrictLe k ω)) = etaN j f ω := by
  simp [etaN_def, truncatePath, hjk, frestrictLe]

omit [MeasurableSpace E] in
lemma phiWeight_truncatePath {steps N : ℕ} (gBar : Fin steps → E → ℝ) {j k : ℕ}
    (hjk : j ≤ k + 1) (ω : ℕ → Fin N → E) :
    phiWeight gBar j (truncatePath k (frestrictLe k ω)) = phiWeight gBar j ω := by
  induction j with
  | zero => simp [phiWeight_zero]
  | succ j ih =>
    have hle : j ≤ k + 1 := Nat.le_of_succ_le hjk
    have hjk' : j ≤ k := Nat.lt_succ_iff.mp hjk
    by_cases hj : j < steps
    · rw [phiWeight_succ gBar hj, phiWeight_succ gBar hj, ih hle, etaN_truncatePath hjk']
    · rw [phiWeight_succ_of_not_lt gBar hj, phiWeight_succ_of_not_lt gBar hj, ih hle]

omit [MeasurableSpace E] in
lemma nuN_truncatePath {steps N : ℕ} (gBar : Fin steps → E → ℝ) {j k : ℕ}
    (hjk : j ≤ k) (f : E → ℝ) (ω : ℕ → Fin N → E) :
    nuN gBar j f (truncatePath k (frestrictLe k ω)) = nuN gBar j f ω := by
  rw [nuN_def, nuN_def, phiWeight_truncatePath gBar (Nat.le_succ_of_le hjk),
    etaN_truncatePath hjk]

private lemma integral_smcTrajectory_prefix_mul {steps N : ℕ} [NeZero N] (μ₀ : Measure E)
    [IsProbabilityMeasure μ₀] (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {gBar : Fin steps → E → ℝ} (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (hg_meas : ∀ j, Measurable (gBar j)) (k : ℕ)
    {F : (ℕ → Fin N → E) → ℝ} {G : (Fin N → E) → ℝ}
    (hF_bm : IsBoundedMeasurable F)
    (hF_dep : ∀ ω, F (truncatePath k (frestrictLe k ω)) = F ω)
    (hG_bm : IsBoundedMeasurable G) :
    ∫ ω, F ω * G (ω (k + 1)) ∂(smcTrajectory (N := N) μ₀ P hg_nn hg_meas) =
      ∫ ω, F ω * ∫ y, G y ∂(smcStepSeq (N := N) P hg_nn hg_meas k (ω k))
        ∂(smcTrajectory (N := N) μ₀ P hg_nn hg_meas) := by
  let traj := smcTrajectory (N := N) μ₀ P hg_nn hg_meas
  let F' : (Finset.Iic k → Fin N → E) → ℝ := F ∘ truncatePath k
  have hF'_bm : IsBoundedMeasurable F' :=
    ⟨hF_bm.measurable.comp (measurable_truncatePath k),
      by rcases hF_bm.exists_abs_le with ⟨M, hM⟩; exact ⟨M, fun x ↦ hM (truncatePath k x)⟩⟩
  have hH_bm : IsBoundedMeasurable (fun p : (Finset.Iic k → Fin N → E) × (Fin N → E) ↦
      F' p.1 * G p.2) := by
    refine IsBoundedMeasurable.mul ?_ ?_
    · refine ⟨hF'_bm.measurable.comp measurable_fst, ?_⟩
      rcases hF'_bm.exists_abs_le with ⟨M, hM⟩; exact ⟨M, fun p ↦ hM p.1⟩
    · refine ⟨hG_bm.measurable.comp measurable_snd, ?_⟩
      rcases hG_bm.exists_abs_le with ⟨M, hM⟩; exact ⟨M, fun p ↦ hM p.2⟩
  have hstep1 : ∫ ω, F ω * G (ω (k + 1)) ∂traj =
      ∫ p : (Finset.Iic k → Fin N → E) × (Fin N → E), F' p.1 * G p.2
        ∂(traj.map (fun ω ↦ (frestrictLe k ω, ω (k + 1)))) := by
    rw [integral_map ((measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))).aemeasurable
      hH_bm.measurable.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp [F']
    rw [hF_dep]
  have hcomp := map_frestrictLe_kellererTrajectoryMeasure_compProd
    (Measure.pi (fun _ : Fin N ↦ μ₀)) (smcStepSeq (N := N) P hg_nn hg_meas) k
  have hstep2 : ∫ p : (Finset.Iic k → Fin N → E) × (Fin N → E), F' p.1 * G p.2
      ∂(traj.map (fun ω ↦ (frestrictLe k ω, ω (k + 1)))) =
      ∫ x : Finset.Iic k → Fin N → E,
        F' x * ∫ y, G y ∂(smcStepSeq (N := N) P hg_nn hg_meas k
          (x ⟨k, Finset.mem_Iic.mpr le_rfl⟩)) ∂(traj.map (frestrictLe k)) := by
    rw [show traj = kellererTrajectoryMeasure (Measure.pi (fun _ : Fin N ↦ μ₀))
        (smcStepSeq (N := N) P hg_nn hg_meas) from smcTrajectory_def μ₀ P hg_nn hg_meas,
      ← hcomp, Measure.integral_compProd]
    · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [markovHistoryKernel_apply, integral_const_mul]
    · rw [hcomp]
      exact hH_bm.integrable_finite
  have hG_int_bm : IsBoundedMeasurable (fun x : Finset.Iic k → Fin N → E ↦
      F' x * ∫ y, G y ∂(smcStepSeq (N := N) P hg_nn hg_meas k
        (x ⟨k, Finset.mem_Iic.mpr le_rfl⟩))) := by
    refine hF'_bm.mul ⟨?_, ?_⟩
    · have hm : Measurable (fun z : Fin N → E ↦
          ∫ y, G y ∂(smcStepSeq (N := N) P hg_nn hg_meas k z)) :=
        (hG_bm.measurable.stronglyMeasurable.integral_kernel).measurable
      exact hm.comp (measurable_pi_apply (⟨k, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic k))
    · rcases hG_bm.exists_abs_le with ⟨M, hM⟩
      refine ⟨M, fun x ↦ ?_⟩
      simpa [markovStepOp_apply] using
        abs_markovStepOp_le (smcStepSeq (N := N) P hg_nn hg_meas k) hM _
  rw [hstep1, hstep2, integral_map (measurable_frestrictLe k).aemeasurable
    hG_int_bm.measurable.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [F', Function.comp_apply]
  rw [hF_dep]
  rfl

/-- One-step martingale identity for `F * nuN (k + 1) f` when `F` is `ℱ_k`-measurable. -/
lemma integral_prefix_mul_nuN_succ {steps N : ℕ} [NeZero N] (μ₀ : Measure E)
    [IsProbabilityMeasure μ₀] (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {gBar : Fin steps → E → ℝ} (hg_bm : ∀ j, IsBoundedMeasurable (gBar j))
    (hg_nn : ∀ j x, 0 ≤ gBar j x) {k : ℕ} (hk : k < steps)
    {F : (ℕ → Fin N → E) → ℝ} (hF_bm : IsBoundedMeasurable F)
    (hF_dep : ∀ ω, F (truncatePath k (frestrictLe k ω)) = F ω)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    ∫ ω, F ω * nuN gBar (k + 1) f ω
        ∂(smcTrajectory (N := N) μ₀ P hg_nn (fun j ↦ (hg_bm j).measurable)) =
      ∫ ω, F ω * nuN gBar k (qStep (gBar ⟨k, hk⟩) (P ⟨k + 1, Nat.succ_lt_succ hk⟩) f) ω
        ∂(smcTrajectory (N := N) μ₀ P hg_nn (fun j ↦ (hg_bm j).measurable)) := by
  let hg_meas := fun j ↦ (hg_bm j).measurable
  let F₁ : (ℕ → Fin N → E) → ℝ := fun ω ↦ F ω * phiWeight gBar (k + 1) ω
  have hF₁_bm : IsBoundedMeasurable F₁ := hF_bm.mul (isBoundedMeasurable_phiWeight hg_bm (k + 1))
  have hF₁_dep : ∀ ω, F₁ (truncatePath k (frestrictLe k ω)) = F₁ ω := fun ω ↦ by
    dsimp [F₁]
    rw [hF_dep, phiWeight_truncatePath gBar le_rfl]
  let G₁ : (Fin N → E) → ℝ := fun y ↦ (∑ i : Fin N, f (y i)) / N
  have hG₁_bm : IsBoundedMeasurable G₁ := by
    refine ⟨(Finset.measurable_sum Finset.univ fun i _ ↦
      hf.measurable.comp (measurable_pi_apply i)).div_const _, ?_⟩
    rcases hf.exists_abs_le with ⟨M, hM⟩
    refine ⟨M, fun y ↦ ?_⟩
    have := abs_etaN_le (N := N) 0 hM (fun _ ↦ y)
    simpa [etaN_def] using this
  have hL : (fun ω ↦ F ω * nuN gBar (k + 1) f ω) = fun ω ↦ F₁ ω * G₁ (ω (k + 1)) := by
    ext ω
    dsimp [F₁, G₁]
    rw [nuN_def, etaN_def, mul_assoc]
  rw [hL, integral_smcTrajectory_prefix_mul μ₀ P hg_nn hg_meas k hF₁_bm hF₁_dep hG₁_bm]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  have hcoord : ∫ y : Fin N → E, G₁ y ∂(smcStepSeq (N := N) P hg_nn hg_meas k (ω k)) =
      ∫ z, f z ∂(smcOneParticleMeasure (gBar ⟨k, hk⟩) (P ⟨k + 1, Nat.succ_lt_succ hk⟩) (ω k)) := by
    rw [smcStepSeq_of_lt P hg_nn hg_meas hk]
    dsimp [G₁]
    have hsum_int : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun y : Fin N → E ↦ f (y i))
          (smcStepKernel (hg_nn ⟨k, hk⟩) (hg_meas ⟨k, hk⟩)
            (P ⟨k + 1, Nat.succ_lt_succ hk⟩) (ω k)) := by
      intro i _
      exact ⟨(hf.measurable.comp (measurable_pi_apply i)).aestronglyMeasurable,
        by
          rcases hf.exists_abs_le with ⟨M, hM⟩
          exact (HasFiniteIntegral.of_bounded (ae_of_all _ fun y ↦ by simpa using hM (y i)))⟩
    rw [integral_div, integral_finsetSum _ hsum_int]
    have hterm : ∀ i : Fin N, ∫ y : Fin N → E, f (y i)
        ∂(smcStepKernel (hg_nn ⟨k, hk⟩) (hg_meas ⟨k, hk⟩)
          (P ⟨k + 1, Nat.succ_lt_succ hk⟩) (ω k)) =
        ∫ z, f z ∂(smcOneParticleMeasure (gBar ⟨k, hk⟩)
          (P ⟨k + 1, Nat.succ_lt_succ hk⟩) (ω k)) := fun i ↦
      integral_smcStepKernel_coord (hg_nn ⟨k, hk⟩) (hg_meas ⟨k, hk⟩)
        (P ⟨k + 1, Nat.succ_lt_succ hk⟩) (ω k) i hf
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp [hN]
  rw [hcoord, integral_smcOneParticleMeasure (hg_nn ⟨k, hk⟩) _ _ hf]
  dsimp only [F₁]
  have hid := sum_resampleWeight_mul_eq_etaN_qStep (hg_nn ⟨k, hk⟩)
    (P ⟨k + 1, Nat.succ_lt_succ hk⟩) f (ω k)
  calc F ω * phiWeight gBar (k + 1) ω *
        ∑ j : Fin N, resampleWeight (gBar ⟨k, hk⟩) (ω k) j *
          ∫ z, f z ∂(P ⟨k + 1, Nat.succ_lt_succ hk⟩ (ω k j))
      = F ω * (phiWeight gBar k ω * (etaN k (gBar ⟨k, hk⟩) ω *
          ∑ j : Fin N, resampleWeight (gBar ⟨k, hk⟩) (ω k) j *
            ∫ z, f z ∂(P ⟨k + 1, Nat.succ_lt_succ hk⟩ (ω k j)))) := by
          rw [phiWeight_succ gBar hk]
          ring
    _ = F ω * (phiWeight gBar k ω *
          etaN k (qStep (gBar ⟨k, hk⟩) (P ⟨k + 1, Nat.succ_lt_succ hk⟩) f) ω) := by
          rw [show etaN k (gBar ⟨k, hk⟩) ω *
              ∑ j : Fin N, resampleWeight (gBar ⟨k, hk⟩) (ω k) j *
                ∫ z, f z ∂(P ⟨k + 1, Nat.succ_lt_succ hk⟩ (ω k j)) =
            etaN k (qStep (gBar ⟨k, hk⟩) (P ⟨k + 1, Nat.succ_lt_succ hk⟩) f) ω from by
            simpa [etaN_def, qStep_apply] using hid]
    _ = F ω * nuN gBar k (qStep (gBar ⟨k, hk⟩) (P ⟨k + 1, Nat.succ_lt_succ hk⟩) f) ω := by
          rw [nuN_def]

lemma integral_nuN_succ {steps N : ℕ} [NeZero N] (μ₀ : Measure E) [IsProbabilityMeasure μ₀]
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {gBar : Fin steps → E → ℝ} (hg_bm : ∀ j, IsBoundedMeasurable (gBar j))
    (hg_nn : ∀ j x, 0 ≤ gBar j x) {k : ℕ} (hk : k < steps) {f : E → ℝ}
    (hf : IsBoundedMeasurable f) :
    ∫ ω, nuN gBar (k + 1) f ω
        ∂(smcTrajectory (N := N) μ₀ P hg_nn (fun j ↦ (hg_bm j).measurable)) =
      ∫ ω, nuN gBar k (qStep (gBar ⟨k, hk⟩) (P ⟨k + 1, Nat.succ_lt_succ hk⟩) f) ω
        ∂(smcTrajectory (N := N) μ₀ P hg_nn (fun j ↦ (hg_bm j).measurable)) := by
  simpa using integral_prefix_mul_nuN_succ μ₀ P hg_bm hg_nn hk
    (isBoundedMeasurable_const (1 : ℝ)) (fun _ ↦ rfl) hf

lemma integral_nuN_eq_integral_qOp {steps N : ℕ} [NeZero N] (μ₀ : Measure E)
    [IsProbabilityMeasure μ₀] (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {gBar : Fin steps → E → ℝ} (hg_bm : ∀ j, IsBoundedMeasurable (gBar j))
    (hg_nn : ∀ j x, 0 ≤ gBar j x) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ steps) {f : E → ℝ}
    (hf : IsBoundedMeasurable f) :
    ∫ ω, nuN gBar k f ω
        ∂(smcTrajectory (N := N) μ₀ P hg_nn (fun i ↦ (hg_bm i).measurable)) =
      ∫ ω, nuN gBar j (qOp gBar P j k f) ω
        ∂(smcTrajectory (N := N) μ₀ P hg_nn (fun i ↦ (hg_bm i).measurable)) := by
  induction k, hjk using Nat.le_induction generalizing f with
  | base => simp
  | succ m hm ih =>
    have hm_lt : m < steps := hk
    have hqbm : IsBoundedMeasurable
        (qStep (gBar ⟨m, hm_lt⟩) (P ⟨m + 1, Nat.succ_lt_succ hm_lt⟩) f) :=
      isBoundedMeasurable_qStep (hg_bm ⟨m, hm_lt⟩) _ hf
    rw [integral_nuN_succ μ₀ P hg_bm hg_nn hm_lt hf,
      ih (Nat.le_of_lt hm_lt) hqbm,
      ← qOp_succ_left_helper gBar P hm hm_lt f]
where
  qOp_succ_left_helper (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
      {j m : ℕ} (hjm : j ≤ m) (hm : m < steps) (f : E → ℝ) :
      qOp gBar P j (m + 1) f =
        qOp gBar P j m (qStep (gBar ⟨m, hm⟩) (P ⟨m + 1, Nat.succ_lt_succ hm⟩) f) := by
    rw [← qOp_comp gBar P hjm (Nat.le_succ m) hm f,
      qOp_succ_left gBar P (Nat.lt_succ_self m) hm f, qOp_self]

lemma integral_nuN_zero_eq {steps N : ℕ} [NeZero N] (μ₀ : Measure E)
    [IsProbabilityMeasure μ₀] (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {gBar : Fin steps → E → ℝ} (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (hg_meas : ∀ j, Measurable (gBar j)) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    ∫ ω, nuN gBar 0 f ω ∂(smcTrajectory (N := N) μ₀ P hg_nn hg_meas) = ∫ x, f x ∂μ₀ := by
  let traj := smcTrajectory (N := N) μ₀ P hg_nn hg_meas
  have hL : (fun ω ↦ nuN gBar 0 f ω) = fun ω ↦ (∑ i : Fin N, f (ω 0 i)) / N := by
    ext ω
    rw [nuN_def, phiWeight_zero, one_mul, etaN_def]
  have hpi : traj.map (fun ω ↦ ω 0) = Measure.pi (fun _ : Fin N ↦ μ₀) := by
    dsimp only [traj]
    rw [smcTrajectory_def]
    exact map_eval_zero_kellererTrajectoryMeasure _ _
  have hint_pi : ∫ ω, (∑ i : Fin N, f (ω 0 i)) / N ∂traj =
      ∫ ξ : Fin N → E, (∑ i : Fin N, f (ξ i)) / N ∂(Measure.pi (fun _ : Fin N ↦ μ₀)) := by
    rw [← hpi, integral_map (measurable_pi_apply 0).aemeasurable]
    exact ((Finset.measurable_sum Finset.univ fun i _ ↦
      hf.measurable.comp (measurable_pi_apply i)).div_const _).aestronglyMeasurable
  rw [hL, hint_pi, integral_div]
  have hsum_int : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ξ : Fin N → E ↦ f (ξ i)) (Measure.pi (fun _ : Fin N ↦ μ₀)) := by
    intro i _
    rcases hf.exists_abs_le with ⟨M, hM⟩
    exact ⟨(hf.measurable.comp (measurable_pi_apply i)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ fun ξ ↦ by simpa using hM (ξ i))⟩
  rw [integral_finsetSum _ hsum_int]
  have hcoord : ∀ i : Fin N, ∫ ξ : Fin N → E, f (ξ i) ∂(Measure.pi (fun _ : Fin N ↦ μ₀)) =
      ∫ x, f x ∂μ₀ := fun i ↦ by
    have heval : (Measure.pi (fun _ : Fin N ↦ μ₀)).map (Function.eval i) = μ₀ :=
      (measurePreserving_eval _ i).map_eq
    calc ∫ ξ : Fin N → E, f (ξ i) ∂(Measure.pi (fun _ : Fin N ↦ μ₀))
        = ∫ x, f x ∂((Measure.pi (fun _ : Fin N ↦ μ₀)).map (Function.eval i)) :=
          (integral_map (measurable_pi_apply i).aemeasurable
            hf.measurable.aestronglyMeasurable).symm
      _ = ∫ x, f x ∂μ₀ := by rw [heval]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hN]

/-- Exact unbiasedness: if `μ_{j+1}` has density `gBar j` over `μ_j` and is `P_{j+1}`-invariant
(so `μ_j(qStep g_j P_{j+1} h) = μ_{j+1}(h)`), then `𝔼[nuN k f] = μ_k(f)`. -/
theorem integral_nuN_eq {steps N : ℕ} [NeZero N] (μ : Fin (steps + 1) → Measure E)
    [∀ k, IsProbabilityMeasure (μ k)] (P : Fin (steps + 1) → Kernel E E)
    [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ}
    (hg_bm : ∀ j, IsBoundedMeasurable (gBar j)) (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (hq_step : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, qStep (gBar j) (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h x ∂(μ j.castSucc) =
        ∫ x, h x ∂(μ j.succ))
    {k : ℕ} (hk : k ≤ steps) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    ∫ ω, nuN gBar k f ω
        ∂(smcTrajectory (N := N) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)) =
      ∫ x, f x ∂(μ ⟨k, Nat.lt_succ_of_le hk⟩) := by
  rw [integral_nuN_eq_integral_qOp (μ 0) P hg_bm hg_nn (Nat.zero_le k) hk hf,
    integral_nuN_zero_eq (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)
      (isBoundedMeasurable_qOp hg_bm P 0 k hf)]
  exact integral_qOp_eq μ P hg_bm hq_step 0 k (Nat.zero_le k) hk f hf
where
  integral_qOp_eq (μ : Fin (steps + 1) → Measure E) (P : Fin (steps + 1) → Kernel E E)
      [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ}
      (hg_bm : ∀ j, IsBoundedMeasurable (gBar j))
      (hq_step : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
        ∫ x, qStep (gBar j) (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h x ∂(μ j.castSucc) =
          ∫ x, h x ∂(μ j.succ))
      (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ steps) (h : E → ℝ) (hh : IsBoundedMeasurable h) :
      ∫ x, qOp gBar P j k h x ∂(μ ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩) =
        ∫ x, h x ∂(μ ⟨k, Nat.lt_succ_of_le hk⟩) := by
    induction k, hjk using Nat.le_induction generalizing h with
    | base => simp
    | succ m hm ih =>
      have hm_lt : m < steps := hk
      have hqm : IsBoundedMeasurable
          (qStep (gBar ⟨m, hm_lt⟩) (P ⟨m + 1, Nat.succ_lt_succ hm_lt⟩) h) :=
        isBoundedMeasurable_qStep (hg_bm ⟨m, hm_lt⟩) _ hh
      rw [← qOp_comp gBar P hm (Nat.le_succ m) hk h,
        qOp_succ_left gBar P (Nat.lt_succ_self m) hk h, qOp_self,
        ih (le_of_lt hm_lt) _ hqm]
      exact hq_step ⟨m, hm_lt⟩ h hh

/-- Exact one-step second-moment recursion for `nuN`:
`𝔼[nuN (k+1) f ^ 2] - 𝔼[nuN k (q_{k,k+1} f) ^ 2]
  = (1 / N) * 𝔼[nuN k (q_{k,k+1} 1) * nuN k (q_{k,k+1} (f^2)) - nuN k (q_{k,k+1} f) ^ 2]`. -/
theorem integral_nuN_sq_succ {steps N : ℕ} [NeZero N] (μ₀ : Measure E)
    [IsProbabilityMeasure μ₀] (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {gBar : Fin steps → E → ℝ} (hg_bm : ∀ j, IsBoundedMeasurable (gBar j))
    (hg_nn : ∀ j x, 0 ≤ gBar j x) {k : ℕ} (hk : k < steps) {f : E → ℝ}
    (hf : IsBoundedMeasurable f) :
    ∫ ω, (nuN gBar (k + 1) f ω) ^ 2
        ∂(smcTrajectory (N := N) μ₀ P hg_nn (fun i ↦ (hg_bm i).measurable)) -
      ∫ ω, (nuN gBar k (qStep (gBar ⟨k, hk⟩) (P ⟨k + 1, Nat.succ_lt_succ hk⟩) f) ω) ^ 2
        ∂(smcTrajectory (N := N) μ₀ P hg_nn (fun i ↦ (hg_bm i).measurable)) =
      ((1 : ℝ) / N) * ∫ ω,
        (nuN gBar k (qStep (gBar ⟨k, hk⟩) (P ⟨k + 1, Nat.succ_lt_succ hk⟩) 1) ω *
          nuN gBar k (qStep (gBar ⟨k, hk⟩) (P ⟨k + 1, Nat.succ_lt_succ hk⟩)
            (fun y ↦ f y ^ 2)) ω -
          (nuN gBar k (qStep (gBar ⟨k, hk⟩) (P ⟨k + 1, Nat.succ_lt_succ hk⟩) f) ω) ^ 2)
        ∂(smcTrajectory (N := N) μ₀ P hg_nn (fun i ↦ (hg_bm i).measurable)) := by
  let hg_meas := fun i ↦ (hg_bm i).measurable
  let traj := smcTrajectory (N := N) μ₀ P hg_nn hg_meas
  let g := gBar ⟨k, hk⟩
  let Pk1 := P ⟨k + 1, Nat.succ_lt_succ hk⟩
  let F₂ : (ℕ → Fin N → E) → ℝ := fun ω ↦ (phiWeight gBar (k + 1) ω) ^ 2
  have hF₂_bm : IsBoundedMeasurable F₂ := (isBoundedMeasurable_phiWeight hg_bm (k + 1)).pow 2
  have hF₂_dep : ∀ ω, F₂ (truncatePath k (frestrictLe k ω)) = F₂ ω := fun ω ↦ by
    dsimp [F₂]
    rw [phiWeight_truncatePath gBar le_rfl]
  let G₂ : (Fin N → E) → ℝ := fun y ↦ ((∑ i : Fin N, f (y i)) / N) ^ 2
  have hG₂_bm : IsBoundedMeasurable G₂ := by
    have hη := isBoundedMeasurable_etaN (N := N) 0 hf
    rcases hf.exists_abs_le with ⟨M, hM⟩
    refine ⟨((Finset.measurable_sum Finset.univ fun i _ ↦
      hf.measurable.comp (measurable_pi_apply i)).div_const _).pow_const 2, M ^ 2, fun y ↦ ?_⟩
    have hbd := abs_etaN_le (N := N) 0 hM (fun _ ↦ y)
    have hbd' : |(∑ i : Fin N, f (y i)) / N| ≤ M := by simpa [etaN_def] using hbd
    dsimp [G₂]
    rw [abs_pow]
    nlinarith [abs_nonneg ((∑ i : Fin N, f (y i)) / N)]
  have hL : (fun ω ↦ (nuN gBar (k + 1) f ω) ^ 2) = fun ω ↦ F₂ ω * G₂ (ω (k + 1)) := by
    ext ω
    dsimp [F₂, G₂]
    rw [nuN_def, etaN_def, mul_pow]
  have hstep := integral_smcTrajectory_prefix_mul μ₀ P hg_nn hg_meas k hF₂_bm hF₂_dep hG₂_bm
  have hcoord : ∀ ξ : Fin N → E,
      ∫ y : Fin N → E, G₂ y ∂(smcStepSeq (N := N) P hg_nn hg_meas k ξ) =
        ((1 : ℝ) / N) * ∫ z, f z ^ 2 ∂(smcOneParticleMeasure g Pk1 ξ) +
          (1 - (1 : ℝ) / N) * (∫ z, f z ∂(smcOneParticleMeasure g Pk1 ξ)) ^ 2 := fun ξ ↦ by
    rw [smcStepSeq_of_lt P hg_nn hg_meas hk]
    let κξ := smcStepKernel (hg_nn ⟨k, hk⟩) (hg_meas ⟨k, hk⟩) Pk1 ξ
    let μ₁ := smcOneParticleMeasure g Pk1 ξ
    have hf2 : IsBoundedMeasurable (fun z ↦ f z ^ 2) := hf.pow 2
    have hG₂_eq : G₂ = fun y ↦ (∑ i : Fin N, ∑ j : Fin N, f (y i) * f (y j)) / (N : ℝ) ^ 2 := by
      ext y
      dsimp [G₂]
      rw [div_pow, sq (∑ i : Fin N, f (y i)), Finset.sum_mul_sum]
    have hij_int : ∀ i j : Fin N, Integrable (fun y : Fin N → E ↦ f (y i) * f (y j)) κξ := by
      intro i j
      rcases hf.exists_abs_le with ⟨M, hM⟩
      refine ⟨((hf.measurable.comp (measurable_pi_apply i)).mul
        (hf.measurable.comp (measurable_pi_apply j))).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := M * M) (ae_of_all _ fun y ↦ ?_)⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM (y i)) (hM (y j)) (abs_nonneg _) (le_trans (abs_nonneg _) (hM (y i)))
    have hsum_int : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun y : Fin N → E ↦ ∑ j : Fin N, f (y i) * f (y j)) κξ := fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hij_int i j
    rw [hG₂_eq, integral_div, integral_finsetSum _ hsum_int]
    have hrow : ∀ i : Fin N, ∫ y : Fin N → E, (∑ j : Fin N, f (y i) * f (y j)) ∂κξ =
        (∫ z, f z ^ 2 ∂μ₁) + ((N : ℝ) - 1) * (∫ z, f z ∂μ₁) ^ 2 := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ hij_int i j,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hdiag : ∫ y : Fin N → E, f (y i) * f (y i) ∂κξ = ∫ z, f z ^ 2 ∂μ₁ := by
        simpa [sq] using integral_smcStepKernel_coord (hg_nn ⟨k, hk⟩) (hg_meas ⟨k, hk⟩) Pk1 ξ i hf2
      have hoff : ∀ j ∈ Finset.univ.erase i,
          ∫ y : Fin N → E, f (y i) * f (y j) ∂κξ = (∫ z, f z ∂μ₁) ^ 2 := fun j hj ↦ by
        rw [integral_smcStepKernel_coord_mul (hg_nn ⟨k, hk⟩) (hg_meas ⟨k, hk⟩) Pk1 ξ
          (Finset.ne_of_mem_erase hj).symm hf hf, sq]
      rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (NeZero.pos N), Nat.cast_one]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp [hN]
    ring
  have hmain : ∫ ω, (nuN gBar (k + 1) f ω) ^ 2 ∂traj =
      ((1 : ℝ) / N) * ∫ ω, (nuN gBar k (qStep g Pk1 1) ω *
        nuN gBar k (qStep g Pk1 (fun y ↦ f y ^ 2)) ω) ∂traj +
      (1 - (1 : ℝ) / N) * ∫ ω, (nuN gBar k (qStep g Pk1 f) ω) ^ 2 ∂traj := by
    rw [hL, hstep]
    have hpt : ∀ ω, F₂ ω * ∫ y, G₂ y ∂(smcStepSeq (N := N) P hg_nn hg_meas k (ω k)) =
        ((1 : ℝ) / N) * (nuN gBar k (qStep g Pk1 1) ω *
          nuN gBar k (qStep g Pk1 (fun y ↦ f y ^ 2)) ω) +
        (1 - (1 : ℝ) / N) * (nuN gBar k (qStep g Pk1 f) ω) ^ 2 := fun ω ↦ by
      rw [hcoord]
      dsimp only [F₂]
      rw [phiWeight_succ gBar hk]
      have hid1 : etaN k g ω * ∫ z, f z ^ 2 ∂(smcOneParticleMeasure g Pk1 (ω k)) =
          etaN k (qStep g Pk1 (fun y ↦ f y ^ 2)) ω := by
        have hf2' : IsBoundedMeasurable (fun y ↦ f y ^ 2) := hf.pow 2
        rw [integral_smcOneParticleMeasure (hg_nn ⟨k, hk⟩) _ _ hf2']
        simpa [etaN_def, qStep_apply] using
          sum_resampleWeight_mul_eq_etaN_qStep (hg_nn ⟨k, hk⟩) Pk1 (fun y ↦ f y ^ 2) (ω k)
      have hid2 : etaN k g ω * ∫ z, f z ∂(smcOneParticleMeasure g Pk1 (ω k)) =
          etaN k (qStep g Pk1 f) ω := by
        rw [integral_smcOneParticleMeasure (hg_nn ⟨k, hk⟩) _ _ hf]
        simpa [etaN_def, qStep_apply] using
          sum_resampleWeight_mul_eq_etaN_qStep (hg_nn ⟨k, hk⟩) Pk1 f (ω k)
      have hq1 : etaN k (qStep g Pk1 1) ω = etaN k g ω := by
        congr 1; ext x; exact qStep_one g Pk1 x
      rw [nuN_def, nuN_def, nuN_def, hq1]
      calc (phiWeight gBar k ω * etaN k g ω) ^ 2 *
            ((1 / (N : ℝ)) * ∫ z, f z ^ 2 ∂(smcOneParticleMeasure g Pk1 (ω k)) +
              (1 - 1 / (N : ℝ)) * (∫ z, f z ∂(smcOneParticleMeasure g Pk1 (ω k))) ^ 2)
          = (1 / (N : ℝ)) * ((phiWeight gBar k ω * etaN k g ω) *
              (phiWeight gBar k ω *
                (etaN k g ω * ∫ z, f z ^ 2 ∂(smcOneParticleMeasure g Pk1 (ω k))))) +
            (1 - 1 / (N : ℝ)) *
              (phiWeight gBar k ω * (etaN k g ω *
                ∫ z, f z ∂(smcOneParticleMeasure g Pk1 (ω k)))) ^ 2 := by ring
        _ = (1 / (N : ℝ)) * ((phiWeight gBar k ω * etaN k g ω) *
              (phiWeight gBar k ω * etaN k (qStep g Pk1 (fun y ↦ f y ^ 2)) ω)) +
            (1 - 1 / (N : ℝ)) *
              (phiWeight gBar k ω * etaN k (qStep g Pk1 f) ω) ^ 2 := by rw [hid1, hid2]
    simp_rw [hpt]
    have hf2' : IsBoundedMeasurable (fun y ↦ f y ^ 2) := hf.pow 2
    have hbmA : IsBoundedMeasurable (fun ω ↦ nuN (N := N) gBar k (qStep g Pk1 1) ω *
        nuN (N := N) gBar k (qStep g Pk1 (fun y ↦ f y ^ 2)) ω) :=
      (isBoundedMeasurable_nuN (N := N) hg_bm k (isBoundedMeasurable_qStep (hg_bm ⟨k, hk⟩) _
        (isBoundedMeasurable_const 1))).mul
        (isBoundedMeasurable_nuN (N := N) hg_bm k
          (isBoundedMeasurable_qStep (hg_bm ⟨k, hk⟩) _ hf2'))
    have hbmB : IsBoundedMeasurable (fun ω ↦ (nuN (N := N) gBar k (qStep g Pk1 f) ω) ^ 2) :=
      (isBoundedMeasurable_nuN (N := N) hg_bm k
        (isBoundedMeasurable_qStep (hg_bm ⟨k, hk⟩) _ hf)).pow 2
    rw [integral_add ((hbmA.integrable_finite).const_mul _) ((hbmB.integrable_finite).const_mul _),
      integral_const_mul, integral_const_mul]
  have hf2' : IsBoundedMeasurable (fun y ↦ f y ^ 2) := hf.pow 2
  have hbmA : IsBoundedMeasurable (fun ω ↦ nuN (N := N) gBar k (qStep g Pk1 1) ω *
      nuN (N := N) gBar k (qStep g Pk1 (fun y ↦ f y ^ 2)) ω) :=
    (isBoundedMeasurable_nuN (N := N) hg_bm k (isBoundedMeasurable_qStep (hg_bm ⟨k, hk⟩) _
      (isBoundedMeasurable_const 1))).mul
      (isBoundedMeasurable_nuN (N := N) hg_bm k (isBoundedMeasurable_qStep (hg_bm ⟨k, hk⟩) _ hf2'))
  have hbmB : IsBoundedMeasurable (fun ω ↦ (nuN (N := N) gBar k (qStep g Pk1 f) ω) ^ 2) :=
    (isBoundedMeasurable_nuN (N := N) hg_bm k
      (isBoundedMeasurable_qStep (hg_bm ⟨k, hk⟩) _ hf)).pow 2
  rw [hmain, integral_sub hbmA.integrable_finite hbmB.integrable_finite]
  ring

/-- Shifted product expectation identity (`𝔼[nuN k (q_{k,k+1} 1) * nuN k (q_{k,k+1} h)] =
𝔼[nuN (k+1) 1 * nuN (k+1) h]`), used to index the intermediate variance terms in Theorem 2.1. -/
lemma integral_nuN_one_mul_nuN_succ {steps N : ℕ} [NeZero N] (μ₀ : Measure E)
    [IsProbabilityMeasure μ₀] (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {gBar : Fin steps → E → ℝ} (hg_bm : ∀ j, IsBoundedMeasurable (gBar j))
    (hg_nn : ∀ j x, 0 ≤ gBar j x) {k : ℕ} (hk : k < steps) {h : E → ℝ}
    (hh : IsBoundedMeasurable h) :
    ∫ ω, nuN gBar (k + 1) 1 ω * nuN gBar (k + 1) h ω
        ∂(smcTrajectory (N := N) μ₀ P hg_nn (fun i ↦ (hg_bm i).measurable)) =
      ∫ ω, nuN gBar k (qStep (gBar ⟨k, hk⟩) (P ⟨k + 1, Nat.succ_lt_succ hk⟩) 1) ω *
        nuN gBar k (qStep (gBar ⟨k, hk⟩) (P ⟨k + 1, Nat.succ_lt_succ hk⟩) h) ω
        ∂(smcTrajectory (N := N) μ₀ P hg_nn (fun i ↦ (hg_bm i).measurable)) := by
  have hbmF : IsBoundedMeasurable (nuN (N := N) gBar (k + 1) 1) :=
    isBoundedMeasurable_nuN hg_bm (k + 1) (isBoundedMeasurable_const 1)
  have hdepF : ∀ ω, nuN (N := N) gBar (k + 1) 1 (truncatePath k (frestrictLe k ω)) =
      nuN (N := N) gBar (k + 1) 1 ω := fun ω ↦ by
    rw [nuN_one, nuN_one, phiWeight_truncatePath gBar le_rfl]
  rw [integral_prefix_mul_nuN_succ μ₀ P hg_bm hg_nn hk hbmF hdepF hh]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  have hq1 : nuN gBar k (qStep (gBar ⟨k, hk⟩) (P ⟨k + 1, Nat.succ_lt_succ hk⟩) 1) ω =
      nuN gBar (k + 1) 1 ω := by
    rw [nuN_one, phiWeight_succ gBar hk, nuN_def]
    congr 2; ext x; exact qStep_one _ _ x
  rw [hq1]

/-- Initial variance formula under i.i.d. initialization `μ₀^⊗N`:
`Var(nuN 0 f) = (1 / N) * Var_{μ₀}(f)`. -/
lemma variance_nuN_zero {steps N : ℕ} [NeZero N] (μ₀ : Measure E) [IsProbabilityMeasure μ₀]
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)]
    {gBar : Fin steps → E → ℝ} (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (hg_meas : ∀ j, Measurable (gBar j)) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    variance (nuN gBar 0 f) (smcTrajectory (N := N) μ₀ P hg_nn hg_meas) =
      ((1 : ℝ) / N) * variance f μ₀ := by
  let traj := smcTrajectory (N := N) μ₀ P hg_nn hg_meas
  have hpi : traj.map (fun ω ↦ ω 0) = Measure.pi (fun _ : Fin N ↦ μ₀) := by
    dsimp only [traj]
    rw [smcTrajectory_def]
    exact map_eval_zero_kellererTrajectoryMeasure _ _
  have hmean : ∫ ω, nuN gBar 0 f ω ∂traj = ∫ x, f x ∂μ₀ :=
    integral_nuN_zero_eq μ₀ P hg_nn hg_meas hf
  have hsq : ∫ ω, (nuN gBar 0 f ω) ^ 2 ∂traj =
      ((1 : ℝ) / N) * ∫ x, f x ^ 2 ∂μ₀ + (1 - (1 : ℝ) / N) * (∫ x, f x ∂μ₀) ^ 2 := by
    have hL : (fun ω ↦ (nuN gBar 0 f ω) ^ 2) = fun ω ↦ ((∑ i : Fin N, f (ω 0 i)) / N) ^ 2 := by
      ext ω; rw [nuN_def, phiWeight_zero, one_mul, etaN_def]
    have hint_pi : ∫ ω, ((∑ i : Fin N, f (ω 0 i)) / N) ^ 2 ∂traj =
        ∫ ξ : Fin N → E, ((∑ i : Fin N, f (ξ i)) / N) ^ 2 ∂(Measure.pi (fun _ : Fin N ↦ μ₀)) := by
      rw [← hpi, integral_map (measurable_pi_apply 0).aemeasurable]
      exact (((Finset.measurable_sum Finset.univ fun i _ ↦
        hf.measurable.comp (measurable_pi_apply i)).div_const _).pow_const 2).aestronglyMeasurable
    rw [hL, hint_pi]
    have hpi_eq : (fun ξ : Fin N → E ↦ ((∑ i : Fin N, f (ξ i)) / N) ^ 2) =
        fun ξ ↦ (∑ i : Fin N, ∑ j : Fin N, f (ξ i) * f (ξ j)) / (N : ℝ) ^ 2 := by
      ext ξ; rw [div_pow, sq (∑ i : Fin N, f (ξ i)), Finset.sum_mul_sum]
    have hij_int : ∀ i j : Fin N,
        Integrable (fun ξ : Fin N → E ↦ f (ξ i) * f (ξ j)) (Measure.pi (fun _ : Fin N ↦ μ₀)) := by
      intro i j
      rcases hf.exists_abs_le with ⟨M, hM⟩
      refine ⟨((hf.measurable.comp (measurable_pi_apply i)).mul
        (hf.measurable.comp (measurable_pi_apply j))).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := M * M) (ae_of_all _ fun ξ ↦ ?_)⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM (ξ i)) (hM (ξ j)) (abs_nonneg _) (le_trans (abs_nonneg _) (hM (ξ i)))
    have hsum_int : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        Integrable (fun ξ : Fin N → E ↦ ∑ j : Fin N, f (ξ i) * f (ξ j))
          (Measure.pi (fun _ : Fin N ↦ μ₀)) := fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hij_int i j
    rw [hpi_eq, integral_div, integral_finsetSum _ hsum_int]
    have hrow : ∀ i : Fin N,
        ∫ ξ : Fin N → E, (∑ j : Fin N, f (ξ i) * f (ξ j)) ∂(Measure.pi (fun _ : Fin N ↦ μ₀)) =
        (∫ x, f x ^ 2 ∂μ₀) + ((N : ℝ) - 1) * (∫ x, f x ∂μ₀) ^ 2 := fun i ↦ by
      rw [integral_finsetSum _ fun j _ ↦ hij_int i j,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hdiag : ∫ ξ : Fin N → E, f (ξ i) * f (ξ i) ∂(Measure.pi (fun _ : Fin N ↦ μ₀)) =
          ∫ x, f x ^ 2 ∂μ₀ := by
        have heval : (Measure.pi (fun _ : Fin N ↦ μ₀)).map (Function.eval i) = μ₀ :=
          (measurePreserving_eval _ i).map_eq
        have hff : Measurable (fun x : E ↦ f x * f x) := hf.measurable.mul hf.measurable
        have him : ∫ x, f x * f x ∂((Measure.pi (fun _ : Fin N ↦ μ₀)).map (Function.eval i)) =
            ∫ ξ : Fin N → E, f (ξ i) * f (ξ i) ∂(Measure.pi (fun _ : Fin N ↦ μ₀)) :=
          integral_map (measurable_pi_apply i).aemeasurable hff.aestronglyMeasurable
        rw [← him, heval]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      have hoff : ∀ j ∈ Finset.univ.erase i,
          ∫ ξ : Fin N → E, f (ξ i) * f (ξ j) ∂(Measure.pi (fun _ : Fin N ↦ μ₀)) =
          (∫ x, f x ∂μ₀) ^ 2 := fun j hj ↦ by
        have hij := (Finset.ne_of_mem_erase hj).symm
        let φ : (Fin N → E) → E × E := fun ξ ↦ (ξ i, ξ j)
        have hφ_meas : Measurable φ := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
        have hmap : (Measure.pi (fun _ : Fin N ↦ μ₀)).map φ = μ₀.prod μ₀ := by
          refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
          rw [Measure.map_apply hφ_meas (hs.prod ht)]
          have hpre : φ ⁻¹' (s ×ˢ t) =
              Set.univ.pi (fun k : Fin N ↦
                if k = i then s else if k = j then t else Set.univ) := by
            ext y; simp only [φ, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
            constructor
            · rintro ⟨h1, h2⟩ k; split_ifs with hki hkj
              · subst hki; exact h1
              · subst hkj; exact h2
              · trivial
            · intro h; refine ⟨by simpa using h i, by have h' := h j; simpa [hij.symm] using h'⟩
          rw [hpre, Measure.pi_pi,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) _
              (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
          simp only [ite_true, hij.symm, ite_false]
          have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
              μ₀ (if k = i then s else if k = j then t else Set.univ)) = 1 := by
            refine Finset.prod_eq_one fun k hk ↦ ?_
            simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
              (Finset.mem_erase.mp hk).1, measure_univ]
          rw [hrest, mul_one]
        have hint_prod : ∫ p : E × E, f p.1 * f p.2
            ∂((Measure.pi (fun _ : Fin N ↦ μ₀)).map φ) =
            ∫ ξ : Fin N → E, f (ξ i) * f (ξ j) ∂(Measure.pi (fun _ : Fin N ↦ μ₀)) :=
          integral_map hφ_meas.aemeasurable
            ((hf.measurable.comp measurable_fst).mul
              (hf.measurable.comp measurable_snd)).aestronglyMeasurable
        rw [← hint_prod, hmap, integral_prod_mul, sq]
      rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (NeZero.pos N), Nat.cast_one]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    field_simp [hN]
  have hnu_mem : MemLp (nuN (N := N) gBar 0 f) 2 traj := by
    have h0_bm : IsBoundedMeasurable (nuN (N := N) gBar 0 f) := by
      have heq : nuN (N := N) gBar 0 f = etaN 0 f := by
        ext ω; rw [nuN_def, phiWeight_zero, one_mul]
      rw [heq]
      exact isBoundedMeasurable_etaN 0 hf
    exact memLp_two_of_isBoundedMeasurable h0_bm
  have hf_mem : MemLp f 2 μ₀ := memLp_two_of_isBoundedMeasurable hf
  rw [variance_eq_sub hnu_mem, variance_eq_sub hf_mem]
  simp only [Pi.pow_apply]
  rw [hsq, hmean]
  ring

/-- **Schweizer Lemma 2.2** (sharp centered form, `Lemma \ref{l:2.2}`):
for bounded measurable `f`, `𝔼[(η_k^N(f) - μ_k(f))^2] ≤ 2 Var(ν_k^N(f - μ_k(f))) +
2 M^2 Var(ν_k^N(1))` whenever `|f x - μ_k(f)| ≤ M` pointwise.
Note: `main.tex` line 1014 omits `- μ_n(f)` inside `Var(ν_n^N(·))`; see `README.md`. -/
theorem mse_etaN_le_centered {steps N : ℕ} [NeZero N] (μ : Fin (steps + 1) → Measure E)
    [∀ k, IsProbabilityMeasure (μ k)] (P : Fin (steps + 1) → Kernel E E)
    [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ}
    (hg_bm : ∀ j, IsBoundedMeasurable (gBar j)) (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (hq_step : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, qStep (gBar j) (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h x ∂(μ j.castSucc) =
        ∫ x, h x ∂(μ j.succ))
    {k : ℕ} (hk : k ≤ steps) {f : E → ℝ} (hf : IsBoundedMeasurable f) {M : ℝ}
    (hM : ∀ x, |f x - ∫ y, f y ∂(μ ⟨k, Nat.lt_succ_of_le hk⟩)| ≤ M) :
    ∫ ω, (etaN k f ω - ∫ y, f y ∂(μ ⟨k, Nat.lt_succ_of_le hk⟩)) ^ 2
        ∂(smcTrajectory (N := N) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)) ≤
      2 * variance (nuN gBar k (fun x ↦ f x - ∫ y, f y ∂(μ ⟨k, Nat.lt_succ_of_le hk⟩)))
          (smcTrajectory (N := N) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)) +
        2 * M ^ 2 * variance (nuN gBar k 1)
          (smcTrajectory (N := N) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)) := by
  let hg_meas := fun i ↦ (hg_bm i).measurable
  let traj := smcTrajectory (N := N) (μ 0) P hg_nn hg_meas
  let μk := μ ⟨k, Nat.lt_succ_of_le hk⟩
  let m : ℝ := ∫ y, f y ∂μk
  let h : E → ℝ := fun x ↦ f x - m
  have hh_bm : IsBoundedMeasurable h := hf.sub (isBoundedMeasurable_const m)
  have hpt : ∀ ω, (etaN k f ω - m) ^ 2 ≤
      2 * (nuN gBar k h ω) ^ 2 + 2 * M ^ 2 * (1 - nuN gBar k 1 ω) ^ 2 := fun ω ↦ by
    have hid := etaN_sub_eq_nuN_add (N := N) gBar k f m ω
    have hη_le : |etaN k f ω - m| ≤ M := by
      have heq : etaN k f ω - m = etaN k h ω := by
        dsimp only [h]
        rw [etaN_sub, etaN_const]
      rw [heq]
      exact abs_etaN_le (N := N) k hM ω
    have hsq_le : (etaN k f ω - m) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (etaN k f ω - m)]
      exact pow_le_pow_left₀ (abs_nonneg _) hη_le 2
    have h2 : (nuN gBar k h ω + (1 - nuN gBar k 1 ω) * (etaN k f ω - m)) ^ 2 ≤
        2 * (nuN gBar k h ω) ^ 2 + 2 * ((1 - nuN gBar k 1 ω) * (etaN k f ω - m)) ^ 2 := by
      nlinarith [sq_nonneg (nuN gBar k h ω - (1 - nuN gBar k 1 ω) * (etaN k f ω - m))]
    calc (etaN k f ω - m) ^ 2
        = (nuN gBar k h ω + (1 - nuN gBar k 1 ω) * (etaN k f ω - m)) ^ 2 := by rw [← hid]
      _ ≤ 2 * (nuN gBar k h ω) ^ 2 + 2 * ((1 - nuN gBar k 1 ω) * (etaN k f ω - m)) ^ 2 := h2
      _ = 2 * (nuN gBar k h ω) ^ 2 + 2 * (etaN k f ω - m) ^ 2 * (1 - nuN gBar k 1 ω) ^ 2 := by
          ring
      _ ≤ 2 * (nuN gBar k h ω) ^ 2 + 2 * M ^ 2 * (1 - nuN gBar k 1 ω) ^ 2 := by
          gcongr
  have hbm_lhs : IsBoundedMeasurable (fun ω ↦ (etaN k f ω - m) ^ 2) :=
    ((isBoundedMeasurable_etaN (N := N) k hf).sub (isBoundedMeasurable_const m)).pow 2
  have hbm_nu_h : IsBoundedMeasurable (nuN (N := N) gBar k h) :=
    isBoundedMeasurable_nuN hg_bm k hh_bm
  have hbm_nu_1 : IsBoundedMeasurable (nuN (N := N) gBar k 1) :=
    isBoundedMeasurable_nuN hg_bm k (isBoundedMeasurable_const 1)
  have hbm_r1 : IsBoundedMeasurable (fun ω ↦ 2 * (nuN gBar k h ω) ^ 2) :=
    (hbm_nu_h.pow 2).const_mul 2
  have hbm_r2 : IsBoundedMeasurable (fun ω ↦ 2 * M ^ 2 * (1 - nuN gBar k 1 ω) ^ 2) :=
    (((isBoundedMeasurable_const 1).sub hbm_nu_1).pow 2).const_mul (2 * M ^ 2)
  have eh : ∫ ω, nuN gBar k h ω ∂traj = 0 := by
    rw [integral_nuN_eq μ P hg_bm hg_nn hq_step hk hh_bm]
    dsimp [h]
    rw [integral_sub hf.integrable_finite (integrable_const m), integral_const, probReal_univ,
      one_smul, sub_self]
  have e1 : ∫ ω, nuN gBar k 1 ω ∂traj = 1 := by
    simpa [integral_const] using
      integral_nuN_eq (N := N) μ P hg_bm hg_nn hq_step hk
        (f := (1 : E → ℝ)) (isBoundedMeasurable_const 1)
  have hvar_h : variance (nuN gBar k h) traj = ∫ ω, (nuN gBar k h ω) ^ 2 ∂traj :=
    variance_of_integral_eq_zero hbm_nu_h.measurable.aemeasurable eh
  have hvar_1 : variance (nuN gBar k 1) traj = ∫ ω, (1 - nuN gBar k 1 ω) ^ 2 ∂traj := by
    rw [variance_eq_integral hbm_nu_1.measurable.aemeasurable, e1]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  calc ∫ ω, (etaN k f ω - m) ^ 2 ∂traj
      ≤ ∫ ω, (2 * (nuN gBar k h ω) ^ 2 + 2 * M ^ 2 * (1 - nuN gBar k 1 ω) ^ 2) ∂traj :=
        integral_mono_ae hbm_lhs.integrable_finite (hbm_r1.add hbm_r2).integrable_finite
          (ae_of_all _ hpt)
    _ = 2 * ∫ ω, (nuN gBar k h ω) ^ 2 ∂traj +
          2 * M ^ 2 * ∫ ω, (1 - nuN gBar k 1 ω) ^ 2 ∂traj := by
        rw [integral_add hbm_r1.integrable_finite hbm_r2.integrable_finite,
          integral_const_mul, integral_const_mul]
    _ = 2 * variance (nuN gBar k h) traj + 2 * M ^ 2 * variance (nuN gBar k 1) traj := by
        rw [hvar_h, hvar_1]

/-- Uncentered variant of `Lemma \ref{l:2.2}` replacing `Var(ν_k^N(f - μ_k(f)))` by
`𝔼[ν_k^N(f)^2]` or `Var(ν_k^N(f))` when `∫ f ∂μ_k = 0`. -/
theorem mse_etaN_le_of_integral_eq_zero {steps N : ℕ} [NeZero N] (μ : Fin (steps + 1) → Measure E)
    [∀ k, IsProbabilityMeasure (μ k)] (P : Fin (steps + 1) → Kernel E E)
    [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ}
    (hg_bm : ∀ j, IsBoundedMeasurable (gBar j)) (hg_nn : ∀ j x, 0 ≤ gBar j x)
    (hq_step : ∀ (j : Fin steps) (h : E → ℝ), IsBoundedMeasurable h →
      ∫ x, qStep (gBar j) (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) h x ∂(μ j.castSucc) =
        ∫ x, h x ∂(μ j.succ))
    {k : ℕ} (hk : k ≤ steps) {f : E → ℝ} (hf : IsBoundedMeasurable f)
    (hmean : ∫ y, f y ∂(μ ⟨k, Nat.lt_succ_of_le hk⟩) = 0) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    ∫ ω, (etaN k f ω) ^ 2
        ∂(smcTrajectory (N := N) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)) ≤
      2 * variance (nuN gBar k f)
          (smcTrajectory (N := N) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)) +
        2 * M ^ 2 * variance (nuN gBar k 1)
          (smcTrajectory (N := N) (μ 0) P hg_nn (fun i ↦ (hg_bm i).measurable)) := by
  simpa [hmean] using mse_etaN_le_centered μ P hg_bm hg_nn hq_step hk hf
    (by simpa [hmean] using hM)

end SmcTrajectoryMoments

end Papers.arxiv_2405_19553
