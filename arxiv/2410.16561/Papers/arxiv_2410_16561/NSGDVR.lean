module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Sun, Xinwang Liu, Kun Yuan, "Revisiting
   Gradient Normalization and Clipping for Nonconvex SGD under Heavy-Tailed Noise: Necessity,
   Sufficiency, and Acceleration", arXiv:2410.16561 (v1), https://arxiv.org/abs/2410.16561.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_16561/README.md.
-/

public import Papers.arxiv_2410_16561.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2410_16561.Lemmas
import PaperLib.Probability.Martingale.HilbertMomentBound
import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import TauCeti.Probability.Independence.CondExp
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-!
# Convergence Rate of NSGD-VR (`arXiv:2410.16561v1`, Theorem 2)

Proves `theorem_th2_nsgdvr` for NSGD-VR under heavy-tailed
noise and individual smoothness using standard Lean axioms.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2410_16561

section ErrorDecomposition
variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def nsgdvrErr (gF : E → Ξ → E) (gf : E → E) (γ θ : ℝ) (w0 : E)
    (z : ℕ → Ξ) (t : ℕ) : E :=
  nsgdvrM gF γ θ w0 z t - gf (nsgdvrW gF γ θ w0 z t)

private def nsgdvrDelta (gF : E → Ξ → E) (gf : E → E) (γ θ : ℝ) (w0 : E)
    (z : ℕ → Ξ) (k : ℕ) : E :=
  gF (nsgdvrW gF γ θ w0 z (k + 1)) (z (k + 1)) - gf (nsgdvrW gF γ θ w0 z (k + 1))

private def nsgdvrSHat (gF : E → Ξ → E) (gf : E → E) (γ θ : ℝ) (w0 : E)
    (z : ℕ → Ξ) (k : ℕ) : E :=
  (gf (nsgdvrW gF γ θ w0 z k) - gf (nsgdvrW gF γ θ w0 z (k + 1))) +
    (gF (nsgdvrW gF γ θ w0 z (k + 1)) (z (k + 1)) - gF (nsgdvrW gF γ θ w0 z k) (z (k + 1)))

private lemma nsgdvrErr_zero (gF : E → Ξ → E) (gf : E → E) (γ θ : ℝ) (w0 : E) (z : ℕ → Ξ) :
    nsgdvrErr gF gf γ θ w0 z 0 = -gf w0 := by
  simp [nsgdvrErr, nsgdvrM_zero, nsgdvrW_zero]

private lemma nsgdvrErr_succ (gF : E → Ξ → E) (gf : E → E) (γ θ : ℝ) (w0 : E)
    (z : ℕ → Ξ) (k : ℕ) :
    nsgdvrErr gF gf γ θ w0 z (k + 1) = θ • nsgdvrErr gF gf γ θ w0 z k +
      θ • nsgdvrSHat gF gf γ θ w0 z k + (1 - θ) • nsgdvrDelta gF gf γ θ w0 z k := by
  simp only [nsgdvrErr, nsgdvrSHat, nsgdvrDelta, nsgdvrM_succ, smul_sub, smul_add, sub_smul,
    one_smul]; abel

private lemma nsgdvrErr_eq (gF : E → Ξ → E) (gf : E → E) (γ θ : ℝ) (w0 : E)
    (z : ℕ → Ξ) (t : ℕ) :
    nsgdvrErr gF gf γ θ w0 z t = θ ^ t • nsgdvrErr gF gf γ θ w0 z 0 +
      θ • ∑ j ∈ Finset.range t, θ ^ (t - 1 - j) • nsgdvrSHat gF gf γ θ w0 z j +
      (1 - θ) • ∑ j ∈ Finset.range t, θ ^ (t - 1 - j) • nsgdvrDelta gF gf γ θ w0 z j := by
  induction t with
  | zero => simp
  | succ k ih =>
    have hsum (X : ℕ → E) : θ • (∑ j ∈ Finset.range k, θ ^ (k - 1 - j) • X j) + X k =
        ∑ j ∈ Finset.range (k + 1), θ ^ (k + 1 - 1 - j) • X j := by
      rw [Finset.smul_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
        one_smul]
      refine congrArg (· + X k) (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [smul_smul, ← pow_succ']; congr 2; have := Finset.mem_range.1 hj; omega
    rw [nsgdvrErr_succ, ih, smul_add, smul_add, smul_smul, ← pow_succ',
      ← hsum (nsgdvrSHat gF gf γ θ w0 z), ← hsum (nsgdvrDelta gF gf γ θ w0 z),
      smul_comm θ (1 - θ)]
    simp only [smul_add]; abel
end ErrorDecomposition

section BasicTrajectoryBounds
variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [mΞ : MeasurableSpace Ξ] {D : Measure Ξ} {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ}
  {gf : E → E} {w0 : E} {L B γ θ : ℝ}

private lemma norm_nsgdvrSHat_le (hGlob : IsGlobalSmoothObjective f gf gF D L)
    (hIndiv : IsIndivSmoothObjective F gF f gf D w0 L B) (hγ : 0 ≤ γ) (z : ℕ → Ξ) (k : ℕ) :
    ‖nsgdvrSHat gF gf γ θ w0 z k‖ ≤ 2 * L * γ := by
  have h1 := (hGlob.hasLipschitzGrad.lipschitz (nsgdvrW gF γ θ w0 z k)
    (nsgdvrW gF γ θ w0 z (k + 1))).trans_eq (by rw [norm_sub_rev])
  have h2 := (hIndiv.hasLipschitzGrad_indiv (z (k + 1))).lipschitz
    (nsgdvrW gF γ θ w0 z (k + 1)) (nsgdvrW gF γ θ w0 z k)
  have hstep : ‖nsgdvrW gF γ θ w0 z (k + 1) - nsgdvrW gF γ θ w0 z k‖ ≤ γ := by
    simp_rw [nsgdvrW_eq]; exact norm_normalizedMomentumW_succ_sub_le _ hγ w0 z k
  exact (norm_add_le _ _).trans <| (add_le_add h1 h2).trans <| by nlinarith [hIndiv.L_pos]

private lemma norm_gf_nsgdvrW_le (hGlob : IsGlobalSmoothObjective f gf gF D L)
    (hγ : 0 ≤ γ) (z : ℕ → Ξ) (k : ℕ) :
    ‖gf (nsgdvrW gF γ θ w0 z k)‖ ≤ ‖gf w0‖ + L * (γ * k) := by
  have hw : ‖nsgdvrW gF γ θ w0 z k - w0‖ ≤ γ * k := by
    rw [nsgdvrW_eq]; exact norm_normalizedMomentumW_sub_init_le _ hγ w0 z k
  have hlip := hGlob.hasLipschitzGrad.lipschitz (nsgdvrW gF γ θ w0 z k) w0
  have htri := norm_add_le (gf w0) (gf (nsgdvrW gF γ θ w0 z k) - gf w0)
  rw [add_sub_cancel] at htri; nlinarith [hGlob.L_pos]

private lemma ae_bound_gF_traj {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (hIndiv : IsIndivSmoothObjective F gF f gf D w0 L B) {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ t, Measurable (ξ t)) (hξ_law : ∀ t, μ.map (ξ t) = D) {u : Ω → E} {R : ℝ}
    (hu : ∀ ω, ‖u ω - w0‖ ≤ R) (j : ℕ) :
    ∀ᵐ ω ∂μ, ‖gF (u ω) (ξ j ω)‖ ≤ B + L * R := by
  filter_upwards [ae_of_ae_map (hξ_meas j).aemeasurable
    (by rw [hξ_law j]; exact hIndiv.ae_bound_init)] with ω hω
  have hlip := (hIndiv.hasLipschitzGrad_indiv (ξ j ω)).lipschitz (u ω) w0
  have htri := norm_add_le (gF w0 (ξ j ω)) (gF (u ω) (ξ j ω) - gF w0 (ξ j ω))
  rw [add_sub_cancel] at htri; nlinarith [hIndiv.L_pos, hu ω]

private lemma sum_geom_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) :=
  (le_div_iff₀ (sub_pos.2 hr1)).2 <| by rw [geom_sum_mul_neg r n]; linarith [pow_nonneg hr0 n]
end BasicTrajectoryBounds

section ProbabilityPipeline
variable {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [mΞ : MeasurableSpace Ξ] {D : Measure Ξ} {F : E → Ξ → ℝ}
  {gF : E → Ξ → E} {f : E → ℝ} {gf : E → E} {w0 : E} {σ p L B γ θ : ℝ}

private lemma integrable_nsgdvr_traj (hGlob : IsGlobalSmoothObjective f gf gF D L)
    (hIndiv : IsIndivSmoothObjective F gF f gf D w0 L B) {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ t, Measurable (ξ t)) (hξ_law : ∀ t, μ.map (ξ t) = D) (hγ : 0 ≤ γ) (t : ℕ) :
    Integrable (fun ω ↦ f (nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) t)) μ ∧
      Integrable (fun ω ↦ ‖gf (nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) t)‖) μ ∧
      Integrable (fun ω ↦ ‖nsgdvrM gF γ θ w0 (fun s ↦ ξ s ω) t -
        gf (nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) t)‖) μ := by
  have hstepM := measurable_nsgdvrStepM hGlob.stronglyMeasurable_gF θ
  have hw_meas (k : ℕ) : Measurable (fun ω ↦ nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) k) := by
    simpa [nsgdvrW_eq] using (measurable_normalizedMomentumW hstepM γ w0 hξ_meas k).mono
      ((dataFiltration ξ hξ_meas).le k) le_rfl
  have hm_meas (k : ℕ) : Measurable (fun ω ↦ nsgdvrM gF γ θ w0 (fun s ↦ ξ s ω) k) := by
    simpa [nsgdvrM_eq] using (measurable_normalizedMomentumM hstepM γ w0 hξ_meas k).mono
      ((dataFiltration ξ hξ_meas).le k) le_rfl
  have hw_dist (k : ℕ) (ω : Ω) : ‖nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) k - w0‖ ≤ γ * k := by
    rw [nsgdvrW_eq]; exact norm_normalizedMomentumW_sub_init_le _ hγ w0 _ k
  have hf_int : Integrable (fun ω ↦ f (nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) t)) μ := by
    let fMin := sInf (Set.range f); let fMax := f w0 + ‖gf w0‖ * (γ * t) + L / 2 * (γ * t) ^ 2
    refine Integrable.of_bound (hGlob.hasLipschitzGrad.continuous.measurable.comp
      (hw_meas t)).aestronglyMeasurable (max |fMin| |fMax|) (Filter.Eventually.of_forall fun ω ↦
      ?_)
    have hlo : fMin ≤ f (nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) t) :=
      csInf_le hIndiv.bddBelow_f ⟨nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) t, rfl⟩
    have hup0 := hGlob.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq w0
      (nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) t)
    have hin : ⟪gf w0, nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) t - w0⟫_ℝ ≤ ‖gf w0‖ * (γ * t) :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hw_dist t ω) (norm_nonneg _)))
    have hup : f (nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) t) ≤ fMax := by
      dsimp only [fMax]; nlinarith [hGlob.L_pos, pow_le_pow_left₀ (norm_nonneg _) (hw_dist t ω) 2]
    rw [Real.norm_eq_abs, abs_le]; constructor <;>
      linarith [neg_abs_le fMin, le_abs_self fMax, le_max_left |fMin| |fMax|,
        le_max_right |fMin| |fMax|]
  have hgf_int : Integrable (fun ω ↦ ‖gf (nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) t)‖) μ :=
    Integrable.of_bound (hGlob.hasLipschitzGrad.continuous_grad.measurable.comp
      (hw_meas t)).norm.aestronglyMeasurable (‖gf w0‖ + L * (γ * t))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_gf_nsgdvrW_le hGlob hγ _ t)
  have hm_ae_bdd : ∀ k : ℕ, ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖nsgdvrM gF γ θ w0 (fun s ↦ ξ s ω) k‖ ≤ C := by
    intro k; induction k with
    | zero => exact ⟨0, Filter.Eventually.of_forall fun ω ↦ by simp [nsgdvrM_zero]⟩
    | succ j ih =>
      obtain ⟨C, hC⟩ := ih
      refine ⟨|θ| * C + (B + L * (γ * (j + 1 : ℕ))) + |θ| * (B + L * (γ * j)), ?_⟩
      filter_upwards [hC, ae_bound_gF_traj hIndiv hξ_meas hξ_law (hw_dist (j + 1)) (j + 1),
        ae_bound_gF_traj hIndiv hξ_meas hξ_law (hw_dist j) (j + 1)] with ω hω hω1 hω2
      rw [nsgdvrM_succ]; refine (norm_sub_le _ _).trans ?_
      have ht1 := norm_add_le (θ • nsgdvrM gF γ θ w0 (fun s ↦ ξ s ω) j)
        (gF (nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) (j + 1)) (ξ (j + 1) ω))
      simp only [norm_smul, Real.norm_eq_abs] at ht1 ⊢; nlinarith [abs_nonneg θ]
  obtain ⟨Cm, hCm⟩ := hm_ae_bdd t
  refine ⟨hf_int, hgf_int, Integrable.of_bound ((hm_meas t).sub
    (hGlob.hasLipschitzGrad.continuous_grad.measurable.comp
      (hw_meas t))).norm.aestronglyMeasurable (Cm + (‖gf w0‖ + L * (γ * t))) ?_⟩
  filter_upwards [hCm] with ω hω; rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le _ _).trans (add_le_add hω (norm_gf_nsgdvrW_le hGlob hγ _ t))

variable [CompleteSpace E] [IsProbabilityMeasure D]

private lemma isMartingaleDifference_sHat (hGlob : IsGlobalSmoothObjective f gf gF D L)
    (hIndiv : IsIndivSmoothObjective F gF f gf D w0 L B) {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ t, Measurable (ξ t)) (hξ_ind : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D) (hγ : 0 ≤ γ) :
    IsMartingaleDifference (fun k ω ↦ nsgdvrSHat gF gf γ θ w0 (fun s ↦ ξ s ω) k)
      (dataFiltration ξ hξ_meas) μ := by
  let ℱ := dataFiltration ξ hξ_meas
  have hstepM := measurable_nsgdvrStepM hGlob.stronglyMeasurable_gF θ
  have hsm_gf : StronglyMeasurable gf := hGlob.hasLipschitzGrad.continuous_grad.stronglyMeasurable
  have hw_k (k : ℕ) : Measurable[ℱ k] (fun ω ↦ nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) k) := by
    simp_rw [nsgdvrW_eq]; exact measurable_normalizedMomentumW hstepM γ w0 hξ_meas k
  have hw_succ (k : ℕ) :
      Measurable[ℱ k] (fun ω ↦ nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) (k + 1)) := by
    simp_rw [nsgdvrW_eq]; exact measurable_normalizedMomentumW_succ hstepM γ w0 hξ_meas k
  have hsm_S (k : ℕ) : StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ nsgdvrSHat gF gf γ θ w0 (fun s ↦ ξ s ω) k) := by
    have hk0 := (hw_k k).mono (ℱ.mono (Nat.le_succ k)) le_rfl
    have hk1 := (hw_succ k).mono (ℱ.mono (Nat.le_succ k)) le_rfl
    have hξ1 := measurable_succ_dataFiltration ξ hξ_meas k
    exact ((hsm_gf.comp_measurable hk0).sub (hsm_gf.comp_measurable hk1)).add
      ((hGlob.stronglyMeasurable_gF.comp_measurable (hk1.prodMk hξ1)).sub
        (hGlob.stronglyMeasurable_gF.comp_measurable (hk0.prodMk hξ1)))
  have hint_S (k : ℕ) : Integrable (fun ω ↦ nsgdvrSHat gF gf γ θ w0 (fun s ↦ ξ s ω) k) μ :=
    Integrable.of_bound ((hsm_S k).mono (ℱ.le (k + 1))).aestronglyMeasurable (2 * L * γ)
      (Filter.Eventually.of_forall fun ω ↦ norm_nsgdvrSHat_le hGlob hIndiv hγ _ k)
  refine isMartingaleDifference_iff.mpr ⟨hsm_S, hint_S, fun k ↦ ?_⟩
  let X : Ω → E × E := fun ω ↦
    (nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) k, nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) (k + 1))
  let φ : (E × E) × Ξ → E := fun q ↦ (gf q.1.1 - gf q.1.2) + (gF q.1.2 q.2 - gF q.1.1 q.2)
  have hφ_sm : StronglyMeasurable φ := ((hsm_gf.comp_measurable measurable_fst.fst).sub
    (hsm_gf.comp_measurable measurable_fst.snd)).add
      ((hGlob.stronglyMeasurable_gF.comp_measurable (measurable_fst.snd.prodMk measurable_snd)).sub
        (hGlob.stronglyMeasurable_gF.comp_measurable (measurable_fst.fst.prodMk measurable_snd)))
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le k)
    ((hw_k k).prodMk (hw_succ k)) (hξ_meas (k + 1))
    (indep_succ_dataFiltration hξ_meas hξ_ind k) hφ_sm (hint_S k)
  rw [hξ_law (k + 1)] at hce
  change μ[fun ω ↦ φ (X ω, ξ (k + 1) ω) | ℱ k] =ᵐ[μ] 0
  filter_upwards [hce] with ω hω; rw [hω]
  change ∫ z, ((gf (X ω).1 - gf (X ω).2) + (gF (X ω).2 z - gF (X ω).1 z)) ∂D = 0
  have hgF_sub : Integrable (fun z ↦ gF (X ω).2 z - gF (X ω).1 z) D :=
    (hIndiv.integrable_gF _).sub (hIndiv.integrable_gF _)
  rw [integral_add (integrable_const _) hgF_sub,
    integral_sub (hIndiv.integrable_gF _) (hIndiv.integrable_gF _),
    hIndiv.expectation_gF, hIndiv.expectation_gF, integral_const]; simp

private lemma isMartingaleDifference_delta_and_moment (hHT : IsHeavyTailedNoise gF gf D σ p)
    (hGlob : IsGlobalSmoothObjective f gf gF D L)
    (hIndiv : IsIndivSmoothObjective F gF f gf D w0 L B) {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ t, Measurable (ξ t)) (hξ_ind : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D) (hγ : 0 ≤ γ) :
    IsMartingaleDifference (fun k ω ↦ nsgdvrDelta gF gf γ θ w0 (fun s ↦ ξ s ω) k)
      (dataFiltration ξ hξ_meas) μ ∧
      (∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂μ, ‖nsgdvrDelta gF gf γ θ w0 (fun s ↦ ξ s ω) k‖ ≤ C) ∧
      (∀ k : ℕ, Integrable (fun ω ↦ ‖nsgdvrDelta gF gf γ θ w0 (fun s ↦ ξ s ω) k‖ ^ p) μ ∧
        ∫ ω, ‖nsgdvrDelta gF gf γ θ w0 (fun s ↦ ξ s ω) k‖ ^ p ∂μ ≤ σ ^ p) := by
  let ℱ := dataFiltration ξ hξ_meas
  have hB_pos := hIndiv.B_pos; have hL_pos := hIndiv.L_pos
  have hp_pos : 0 < p := lt_trans zero_lt_one hHT.one_lt_p
  have hstepM := measurable_nsgdvrStepM hGlob.stronglyMeasurable_gF θ
  have hsm_gf : StronglyMeasurable gf := hGlob.hasLipschitzGrad.continuous_grad.stronglyMeasurable
  have hw_succ (k : ℕ) :
      Measurable[ℱ k] (fun ω ↦ nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) (k + 1)) := by
    simp_rw [nsgdvrW_eq]; exact measurable_normalizedMomentumW_succ hstepM γ w0 hξ_meas k
  have hsm_delta (k : ℕ) : StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ nsgdvrDelta gF gf γ θ w0 (fun s ↦ ξ s ω) k) :=
    (hGlob.stronglyMeasurable_gF.comp_measurable (((hw_succ k).mono (ℱ.mono (Nat.le_succ k))
      le_rfl).prodMk (measurable_succ_dataFiltration ξ hξ_meas k))).sub
        (hsm_gf.comp_measurable ((hw_succ k).mono (ℱ.mono (Nat.le_succ k)) le_rfl))
  have h_ae_bdd (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ ω ∂μ, ‖nsgdvrDelta gF gf γ θ w0 (fun s ↦ ξ s ω) k‖ ≤ C := by
    have hw_dist (ω : Ω) :
        ‖nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) (k + 1) - w0‖ ≤ γ * (k + 1 : ℕ) := by
      rw [nsgdvrW_eq]; exact norm_normalizedMomentumW_sub_init_le _ hγ w0 _ (k + 1)
    refine ⟨B + L * (γ * (k + 1 : ℕ)) + (‖gf w0‖ + L * (γ * (k + 1 : ℕ))), by positivity, ?_⟩
    filter_upwards [ae_bound_gF_traj hIndiv hξ_meas hξ_law hw_dist (k + 1)] with ω hω
    exact (norm_sub_le _ _).trans (add_le_add hω (norm_gf_nsgdvrW_le hGlob hγ _ (k + 1)))
  have hint_delta (k : ℕ) : Integrable (fun ω ↦ nsgdvrDelta gF gf γ θ w0 (fun s ↦ ξ s ω) k) μ :=
    let ⟨C, _, hC⟩ := h_ae_bdd k
    Integrable.of_bound ((hsm_delta k).mono (ℱ.le (k + 1))).aestronglyMeasurable C hC
  refine ⟨isMartingaleDifference_iff.mpr ⟨hsm_delta, hint_delta, fun k ↦ ?_⟩, h_ae_bdd, fun k ↦ ?_⟩
  · let φ : E × Ξ → E := fun q ↦ gF q.1 q.2 - gf q.1
    have hφ_sm : StronglyMeasurable φ :=
      hGlob.stronglyMeasurable_gF.sub (hsm_gf.comp_measurable measurable_fst)
    have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le k)
      (hw_succ k) (hξ_meas (k + 1)) (indep_succ_dataFiltration hξ_meas hξ_ind k) hφ_sm
      (hint_delta k)
    rw [hξ_law (k + 1)] at hce
    change μ[fun ω ↦ φ (nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) (k + 1), ξ (k + 1) ω) | ℱ k] =ᵐ[μ] 0
    filter_upwards [hce] with ω hω; rw [hω]
    change ∫ z, (gF (nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) (k + 1)) z -
      gf (nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) (k + 1))) ∂D = 0
    rw [integral_sub (hIndiv.integrable_gF _) (integrable_const _), hIndiv.expectation_gF,
      integral_const]; simp
  · obtain ⟨C, _, hC⟩ := h_ae_bdd k
    have hint_p : Integrable (fun ω ↦ ‖nsgdvrDelta gF gf γ θ w0 (fun s ↦ ξ s ω) k‖ ^ p) μ :=
      Integrable.of_bound ((continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le
        ).comp_stronglyMeasurable ((hsm_delta k).mono (ℱ.le (k + 1)))).aestronglyMeasurable
        (C ^ p) (by filter_upwards [hC] with ω hω; rw [Real.norm_of_nonneg (by positivity)]
                    exact Real.rpow_le_rpow (norm_nonneg _) hω hp_pos.le)
    let X : Ω → E := fun ω ↦ nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) (k + 1)
    have hX_m : Measurable X := (hw_succ k).mono (ℱ.le k) le_rfl
    have hprod : μ.map (fun ω ↦ (X ω, ξ (k + 1) ω)) = (μ.map X).prod D := by
      simpa only [Measure.restrict_univ, hξ_law (k + 1)] using
        TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep (ℱ.le k) (hw_succ k)
          (hξ_meas (k + 1)) (indep_succ_dataFiltration hξ_meas hξ_ind k) MeasurableSet.univ
    let ψ : E × Ξ → ℝ := fun q ↦ ‖gF q.1 q.2 - gf q.1‖ ^ p
    have hψ_sm : StronglyMeasurable ψ := (continuous_norm.rpow_const fun _ ↦
      Or.inr hp_pos.le).comp_stronglyMeasurable
        (hGlob.stronglyMeasurable_gF.sub (hsm_gf.comp_measurable measurable_fst))
    have hψ_int : Integrable ψ ((μ.map X).prod D) := by
      rw [← hprod, integrable_map_measure hψ_sm.aestronglyMeasurable
        (hX_m.prodMk (hξ_meas (k + 1))).aemeasurable]; exact hint_p
    have hν_prob : IsProbabilityMeasure (μ.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX_m.aemeasurable).mpr inferInstance
    refine ⟨hint_p, (integral_map (hX_m.prodMk (hξ_meas (k + 1))).aemeasurable
      hψ_sm.aestronglyMeasurable).symm.trans_le ?_⟩
    rw [hprod, integral_prod ψ hψ_int]
    exact (integral_mono hψ_int.integral_prod_left (integrable_const _)
      fun u ↦ hHT.moment_bound u).trans_eq (by simp)

private lemma integral_norm_sHat_weightedSum_le (hGlob : IsGlobalSmoothObjective f gf gF D L)
    (hIndiv : IsIndivSmoothObjective F gF f gf D w0 L B) {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ t, Measurable (ξ t)) (hξ_ind : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D) (hγ : 0 ≤ γ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (t : ℕ) :
    ∫ ω, ‖∑ j ∈ Finset.range t, θ ^ (t - 1 - j) •
        nsgdvrSHat gF gf γ θ w0 (fun s ↦ ξ s ω) j‖ ∂μ ≤ 2 * L * γ / Real.sqrt (1 - θ) := by
  let S : ℕ → Ω → E := fun j ω ↦ nsgdvrSHat gF gf γ θ w0 (fun s ↦ ξ s ω) j
  let w : ℕ → Ω → ℝ := fun j _ ↦ θ ^ (t - 1 - j)
  let Z : Ω → E := weightedNoiseSum w S t
  have hS_md := isMartingaleDifference_sHat (θ := θ) hGlob hIndiv hξ_meas hξ_ind hξ_law hγ
  have hw_sm : StronglyAdapted (dataFiltration ξ hξ_meas) w := fun _ ↦ stronglyMeasurable_const
  have hS_sm (j : ℕ) : StronglyMeasurable (S j) :=
    (hS_md.stronglyMeasurable_succ j).mono ((dataFiltration ξ hξ_meas).le (j + 1))
  have hw_L2 (j : ℕ) : MemLp (fun ω ↦ w j ω • S j ω) 2 μ :=
    MemLp.of_bound (stronglyMeasurable_const.smul (hS_sm j)).aestronglyMeasurable
      (|θ ^ (t - 1 - j)| * (2 * L * γ)) (Filter.Eventually.of_forall fun ω ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_nsgdvrSHat_le hGlob hIndiv hγ _ j) (abs_nonneg _))
  have hZ_L2 : MemLp Z 2 μ := memLp_weightedNoiseSum hw_L2 t
  have hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ (2 : ℝ)) μ := by
    simpa only [Real.rpow_two] using hZ_L2.integrable_norm_pow (p := 2) (by decide)
  have hjensen := (convexOn_rpow one_le_two).map_integral_le
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).continuousOn) isClosed_Ici
    (Filter.Eventually.of_forall fun ω ↦ norm_nonneg (Z ω))
    (hZ_L2.integrable one_le_two).norm hZ_sq
  simp only [Real.rpow_two] at hjensen
  have hpyth := hS_md.integral_norm_weightedNoiseSum_sq_eq hw_sm hw_L2 t
  simp only [w, integral_const_mul] at hpyth
  have hS_sq (j : ℕ) : ∫ ω, ‖S j ω‖ ^ 2 ∂μ ≤ (2 * L * γ) ^ 2 := by
    have hint := (MemLp.of_bound (μ := μ) (hS_sm j).aestronglyMeasurable (2 * L * γ)
      (Filter.Eventually.of_forall fun ω ↦ norm_nsgdvrSHat_le hGlob hIndiv hγ _ j)
      ).integrable_norm_pow (p := 2) (by decide)
    simpa using integral_mono hint (integrable_const _) fun ω ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_nsgdvrSHat_le hGlob hIndiv hγ _ j) 2
  have hsum_w : ∑ j ∈ Finset.range t, (θ ^ (t - 1 - j)) ^ 2 ≤ 1 / (1 - θ) := by
    rw [show ∑ j ∈ Finset.range t, (θ ^ (t - 1 - j)) ^ 2 = ∑ k ∈ Finset.range t, (θ ^ 2) ^ k by
      rw [Finset.sum_range_reflect (fun k ↦ (θ ^ k) ^ 2) t]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul, ← pow_mul, mul_comm]]
    exact (sum_geom_le_inv_one_sub (sq_nonneg θ) (by nlinarith) t).trans
      (one_div_le_one_div_of_le (sub_pos.2 hθ1) (by nlinarith))
  have hsq_bound : (∫ ω, ‖Z ω‖ ∂μ) ^ 2 ≤ (2 * L * γ) ^ 2 / (1 - θ) :=
    hjensen.trans <| hpyth.le.trans <|
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hS_sq j) (sq_nonneg _)).trans <|
      (Finset.sum_mul _ _ _).symm.le.trans <|
      (mul_le_mul_of_nonneg_right hsum_w (sq_nonneg _)).trans_eq (by ring)
  have hsqrt := Real.sqrt_le_sqrt hsq_bound; have hL_pos := hIndiv.L_pos
  rw [Real.sqrt_sq (integral_nonneg fun ω ↦ norm_nonneg _), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (by positivity)] at hsqrt
  simpa only [Z, weightedNoiseSum_def, w, S] using hsqrt

private lemma mul_integral_norm_delta_weightedSum_le (hHT : IsHeavyTailedNoise gF gf D σ p)
    (hGlob : IsGlobalSmoothObjective f gf gF D L)
    (hIndiv : IsIndivSmoothObjective F gF f gf D w0 L B) {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ t, Measurable (ξ t)) (hξ_ind : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D) (hγ : 0 ≤ γ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (t : ℕ) :
    (1 - θ) * ∫ ω, ‖∑ j ∈ Finset.range t, θ ^ (t - 1 - j) •
        nsgdvrDelta gF gf γ θ w0 (fun s ↦ ξ s ω) j‖ ∂μ ≤ 2 * (1 - θ) ^ ((p - 1) / p) * σ := by
  let Δp : ℕ → Ω → E := fun j ω ↦ nsgdvrDelta gF gf γ θ w0 (fun s ↦ ξ s ω) j
  let w : ℕ → Ω → ℝ := fun j _ ↦ θ ^ (t - 1 - j)
  let Z : Ω → E := weightedNoiseSum w Δp t
  obtain ⟨hΔ_md, hΔ_bdd, hΔ_mom⟩ :=
    isMartingaleDifference_delta_and_moment hHT hGlob hIndiv hξ_meas hξ_ind hξ_law hγ
  have hσ_pos := hHT.sigma_pos; have hp_pos : 0 < p := lt_trans zero_lt_one hHT.one_lt_p
  have h1m_pos : 0 < 1 - θ := sub_pos.2 hθ1
  have hZ_eq : Z = fun ω ↦ ∑ j ∈ Finset.range t, (θ ^ (t - 1 - j) : ℝ) • Δp j ω :=
    funext fun ω ↦ weightedNoiseSum_def w Δp t ω
  have hZ_sm : StronglyMeasurable Z := hZ_eq ▸ Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
    (stronglyMeasurable_const (b := (θ ^ (t - 1 - j) : ℝ))).smul
      ((hΔ_md.stronglyMeasurable_succ j).mono ((dataFiltration ξ hξ_meas).le (j + 1)))
  have hZ_norm_int : Integrable (fun ω ↦ ‖Z ω‖) μ :=
    hZ_eq ▸ (integrable_finsetSum _ fun j _ ↦ (hΔ_md.integrable j).smul _).norm
  choose C hC using hΔ_bdd
  have hZ_pow_int : Integrable (fun ω ↦ ‖Z ω‖ ^ p) μ := by
    refine Integrable.of_bound ((continuous_norm.rpow_const fun _ ↦
      Or.inr hp_pos.le).comp_stronglyMeasurable hZ_sm).aestronglyMeasurable
      ((∑ j ∈ Finset.range t, |θ ^ (t - 1 - j)| * C j) ^ p) ?_
    filter_upwards [ae_all_iff.mpr fun j ↦ (hC j).2] with ω hω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    simp only [Z, weightedNoiseSum_def]
    refine Real.rpow_le_rpow (norm_nonneg _) ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ ?_)) hp_pos.le
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hω j) (abs_nonneg _)
  have hjensen := (convexOn_rpow hHT.one_lt_p.le).map_integral_le
    ((continuous_id.rpow_const fun _ ↦ Or.inr hp_pos.le).continuousOn) isClosed_Ici
    (Filter.Eventually.of_forall fun ω ↦ norm_nonneg (Z ω)) hZ_norm_int hZ_pow_int
  have hvbe := hΔ_md.integral_norm_deterministic_weightedNoiseSum_rpow_le
    hHT.one_lt_p hHT.p_le_two (T := t) (fun j ↦ θ ^ (t - 1 - j)) fun k _ ↦ (hΔ_mom k).1
  have hsum_w : ∑ j ∈ Finset.range t, |θ ^ (t - 1 - j)| ^ p ≤ 1 / (1 - θ) := by
    rw [show ∑ j ∈ Finset.range t, |θ ^ (t - 1 - j)| ^ p = ∑ k ∈ Finset.range t, (θ ^ p) ^ k by
      rw [Finset.sum_range_reflect (fun k ↦ |θ ^ k| ^ p) t]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [abs_of_nonneg (pow_nonneg hθ0 k), ← Real.rpow_natCast, ← Real.rpow_mul hθ0, mul_comm,
          Real.rpow_mul hθ0, Real.rpow_natCast]]
    have hθp_le : θ ^ p ≤ θ := (eq_or_lt_of_le hθ0).elim
      (fun h ↦ by simp [← h, hp_pos.ne'])
      (fun h ↦ by simpa using Real.rpow_le_rpow_of_exponent_ge h hθ1.le hHT.one_lt_p.le)
    exact (sum_geom_le_inv_one_sub (Real.rpow_nonneg hθ0 p)
      (Real.rpow_lt_one hθ0 hθ1 hp_pos) t).trans (one_div_le_one_div_of_le h1m_pos (by linarith))
  have hpow_le : (∫ ω, ‖Z ω‖ ∂μ) ^ p ≤ (2 : ℝ) ^ (2 - p) * σ ^ p / (1 - θ) := by
    refine hjensen.trans (hvbe.trans ?_)
    calc (2 : ℝ) ^ (2 - p) * ∑ k ∈ Finset.range t, |θ ^ (t - 1 - k)| ^ p * ∫ ω, ‖Δp k ω‖ ^ p ∂μ
        ≤ (2 : ℝ) ^ (2 - p) * (∑ k ∈ Finset.range t, |θ ^ (t - 1 - k)| ^ p) * σ ^ p := by
            rw [mul_assoc, Finset.sum_mul]; gcongr; exact (hΔ_mom _).2
      _ ≤ (2 : ℝ) ^ (2 - p) * (1 / (1 - θ)) * σ ^ p := by gcongr
      _ = (2 : ℝ) ^ (2 - p) * σ ^ p / (1 - θ) := by ring
  have hint_nn : 0 ≤ ∫ ω, ‖Z ω‖ ∂μ := integral_nonneg fun ω ↦ norm_nonneg _
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn p) hpow_le
    (one_div_nonneg.2 hp_pos.le)
  rw [← Real.rpow_mul hint_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    Real.div_rpow (by positivity) h1m_pos.le, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hσ_pos.le, mul_one_div_cancel hp_pos.ne',
    Real.rpow_one, mul_one_div] at hrpow
  have h2le : (2 : ℝ) ^ ((2 - p) / p) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two
      ((div_le_one hp_pos).2 (by linarith [hHT.one_lt_p]))
  refine (mul_le_mul_of_nonneg_left (by simpa only [Z, weightedNoiseSum_def, w] using hrpow)
    h1m_pos.le).trans ?_
  rw [show (1 - θ) * ((2 : ℝ) ^ ((2 - p) / p) * σ / (1 - θ) ^ (1 / p)) =
      (2 : ℝ) ^ ((2 - p) / p) * ((1 - θ) ^ (1 : ℝ) / (1 - θ) ^ (1 / p)) * σ by
      rw [Real.rpow_one]; ring,
    ← Real.rpow_sub h1m_pos, show (1 : ℝ) - 1 / p = (p - 1) / p by field_simp [hp_pos.ne']]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le (by positivity)) hσ_pos.le

private lemma nsgdvr_general_rate_bound (hHT : IsHeavyTailedNoise gF gf D σ p)
    (hIndiv : IsIndivSmoothObjective F gF f gf D w0 L B) {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ t, Measurable (ξ t)) (hξ_ind : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D) (hγ : 0 < γ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {T : ℕ}
    (hT : 1 ≤ T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gf (nsgdvrW gF γ θ w0 (fun s ↦ ξ s ω) t)‖ ∂μ ≤
      (f w0 - sInf (Set.range f)) / (γ * T) + L * γ / 2 +
        θ * (4 * L * γ / Real.sqrt (1 - θ)) + 2 * θ * ‖gf w0‖ / ((1 - θ) * T) +
        4 * (1 - θ) ^ ((p - 1) / p) * σ := by
  have hGlob := hIndiv.toIsGlobalSmoothObjective
  have htraj (t : ℕ) := integrable_nsgdvr_traj (θ := θ) hGlob hIndiv hξ_meas hξ_law hγ.le t
  have htele := telescoping_normalized_descent_expectation hGlob.hasLipschitzGrad
    (fun w ↦ csInf_le hIndiv.bddBelow_f ⟨w, rfl⟩) (nsgdvrStepM gF θ) w0 ξ hγ hT
    (fun t _ ↦ by simp_rw [← nsgdvrW_eq]; exact (htraj t).1)
    (fun t _ ↦ by simp_rw [← nsgdvrW_eq]; exact (htraj t).2.1)
    (fun t _ ↦ by simp_rw [← nsgdvrW_eq, ← nsgdvrM_eq]; exact (htraj t).2.2)
  simp_rw [← nsgdvrW_eq, ← nsgdvrM_eq] at htele
  have hS_md := isMartingaleDifference_sHat (θ := θ) hGlob hIndiv hξ_meas hξ_ind hξ_law hγ.le
  obtain ⟨hΔ_md, _, _⟩ :=
    isMartingaleDifference_delta_and_moment hHT hGlob hIndiv hξ_meas hξ_ind hξ_law hγ.le
  have herr_step (t : ℕ) :
      ∫ ω, ‖nsgdvrErr gF gf γ θ w0 (fun s ↦ ξ s ω) t‖ ∂μ ≤
        θ ^ t * ‖gf w0‖ + θ * (2 * L * γ / Real.sqrt (1 - θ)) +
          2 * (1 - θ) ^ ((p - 1) / p) * σ := by
    let fS : Ω → ℝ := fun ω ↦ θ * ‖∑ j ∈ Finset.range t, θ ^ (t - 1 - j) •
      nsgdvrSHat gF gf γ θ w0 (fun s ↦ ξ s ω) j‖
    let fD : Ω → ℝ := fun ω ↦ (1 - θ) * ‖∑ j ∈ Finset.range t, θ ^ (t - 1 - j) •
      nsgdvrDelta gF gf γ θ w0 (fun s ↦ ξ s ω) j‖
    have hfS_int : Integrable fS μ :=
      (integrable_finsetSum _ fun j _ ↦ (hS_md.integrable j).smul _).norm.const_mul θ
    have hfD_int : Integrable fD μ :=
      (integrable_finsetSum _ fun j _ ↦ (hΔ_md.integrable j).smul _).norm.const_mul (1 - θ)
    have hpt (ω : Ω) : ‖nsgdvrErr gF gf γ θ w0 (fun s ↦ ξ s ω) t‖ ≤
        θ ^ t * ‖gf w0‖ + (fS ω + fD ω) := by
      rw [nsgdvrErr_eq, add_assoc]
      refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
      · rw [norm_smul, nsgdvrErr_zero, norm_neg, Real.norm_of_nonneg (pow_nonneg hθ0 t)]
      · rw [norm_smul, Real.norm_of_nonneg hθ0]
      · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hθ1.le)]
    have hrhs_int : Integrable (fun ω ↦ θ ^ t * ‖gf w0‖ + (fS ω + fD ω)) μ :=
      (integrable_const _).add (hfS_int.add hfD_int)
    have hmono := integral_mono (htraj t).2.2 hrhs_int hpt
    rw [integral_add (f := fun _ ↦ θ ^ t * ‖gf w0‖) (g := fun ω ↦ fS ω + fD ω)
        (integrable_const _) (hfS_int.add hfD_int),
      integral_add (f := fS) (g := fD) hfS_int hfD_int, integral_const, smul_eq_mul,
      probReal_univ, one_mul] at hmono
    simp only [fS, fD, integral_const_mul] at hmono; dsimp only [nsgdvrErr]
    linarith [mul_le_mul_of_nonneg_left (integral_norm_sHat_weightedSum_le hGlob hIndiv hξ_meas
        hξ_ind hξ_law hγ.le hθ0 hθ1 t) hθ0,
      mul_integral_norm_delta_weightedSum_le hHT hGlob hIndiv hξ_meas hξ_ind hξ_law hγ.le
        hθ0 hθ1 t]
  have hgeom : ∑ t ∈ Finset.Icc 1 T, θ ^ t ≤ θ / (1 - θ) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range]
    simp_rw [add_comm 1, pow_succ', ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_geom_le_inv_one_sub hθ0 hθ1 T) hθ0).trans_eq (by ring)
  have h1 : ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖nsgdvrErr gF gf γ θ w0 (fun s ↦ ξ s ω) t‖ ∂μ ≤
      θ / (1 - θ) * ‖gf w0‖ +
        (T : ℝ) * (θ * (2 * L * γ / Real.sqrt (1 - θ)) + 2 * (1 - θ) ^ ((p - 1) / p) * σ) := by
    refine (Finset.sum_le_sum fun t _ ↦ herr_step t).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul, nsmul_eq_mul]
    nlinarith [norm_nonneg (gf w0)]
  have h2T : (2 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖nsgdvrErr gF gf γ θ w0 (fun s ↦ ξ s ω) t‖ ∂μ ≤
      θ * (4 * L * γ / Real.sqrt (1 - θ)) + 2 * θ * ‖gf w0‖ / ((1 - θ) * T) +
        4 * (1 - θ) ^ ((p - 1) / p) * σ :=
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
      (by field_simp [(Nat.cast_pos.2 hT).ne']; ring)
  dsimp only [nsgdvrErr] at h2T; linarith
end ProbabilityPipeline

/-- Convergence rate of Normalized SGD with Variance Reduction (`\label{alg2}`, Theorem 2,
`\label{th2}` of `arXiv:2410.16561v1`) under heavy-tailed noise and individual
smoothness. -/
theorem theorem_th2_nsgdvr
    {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [mΞ : MeasurableSpace Ξ] {D : Measure Ξ} [IsProbabilityMeasure D]
    {F : E → Ξ → ℝ} {gF : E → Ξ → E} {f : E → ℝ} {gf : E → E}
    {w0 : E} {σ p L B : ℝ}
    (hHT : IsHeavyTailedNoise gF gf D σ p)
    (hIndiv : IsIndivSmoothObjective F gF f gf D w0 L B)
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ t, Measurable (ξ t))
    (hξ_ind : iIndepFun ξ μ) (hξ_law : ∀ t, μ.map (ξ t) = D)
    {T : ℕ} (hT : 1 ≤ T) :
    let oneSubTheta := min (1 / (σ ^ (p / (2 * p - 1)) * (T : ℝ) ^ (p / (2 * p - 1)))) 1
    let θ := 1 - oneSubTheta
    let γ := oneSubTheta ^ (1 / 4 : ℝ) / (L * Real.sqrt T)
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gf (nsgdvrW gF γ θ w0 (fun k ↦ ξ k ω) t)‖ ∂μ ≤
      (2 * ‖gf w0‖ * σ ^ (p / (2 * p - 1)) +
          4 * (B / L + 1) ^ ((2 - p) / 2) * σ ^ (p / (2 * p - 1)) +
          4 * (B / L + 1) ^ ((2 - p) / 2) * σ ^ (p / (4 * (2 * p - 1)))) /
          (T : ℝ) ^ ((p - 1) / (2 * p - 1)) +
        (L * (f w0 - sInf (Set.range f)) + 5) * σ ^ (p / (4 * (2 * p - 1))) /
          (T : ℝ) ^ ((p - 1) / (2 * p - 1)) +
        (L * (f w0 - sInf (Set.range f)) + 4 * (B / L + 1) ^ ((2 - p) / 2) + 5) /
          Real.sqrt T +
        2 * ‖gf w0‖ / (T : ℝ) := by
  intro oneSubTheta θ γ
  have hσ_pos := hHT.sigma_pos; have hp1 := hHT.one_lt_p; have hp2 := hHT.p_le_two
  have hL_pos := hIndiv.L_pos; have hB_pos := hIndiv.B_pos
  have hT_one : (1 : ℝ) ≤ T := Nat.one_le_cast.2 hT; have hT_pos : (0 : ℝ) < T := by linarith
  have hsqrtT_pos := Real.sqrt_pos.2 hT_pos; have h2p1_pos : 0 < 2 * p - 1 := by linarith
  have hΔ_nn := sub_nonneg.2 (csInf_le hIndiv.bddBelow_f ⟨w0, rfl⟩)
  have hBL_ge : 1 ≤ (B / L + 1) ^ ((2 - p) / 2) :=
    Real.one_le_rpow (le_add_of_nonneg_left (div_nonneg hB_pos.le hL_pos.le)) (by linarith)
  have host_pos : 0 < oneSubTheta := lt_min (by positivity) zero_lt_one
  have hθ0 : 0 ≤ θ := sub_nonneg.2 (min_le_right _ _); have hθ1 : θ < 1 := sub_lt_self _ host_pos
  have hγ_pos : 0 < γ := div_pos (Real.rpow_pos_of_pos host_pos _) (mul_pos hL_pos hsqrtT_pos)
  have hgen := nsgdvr_general_rate_bound hHT hIndiv hξ_meas hξ_ind hξ_law hγ_pos hθ0 hθ1 hT
  rw [show 1 - θ = oneSubTheta by dsimp only [θ]; ring] at hgen
  set Δ := f w0 - sInf (Set.range f); set C := (B / L + 1) ^ ((2 - p) / 2)
  have hC_nn : 0 ≤ C := by positivity
  by_cases hcase : 1 ≤ σ ^ (p / (2 * p - 1)) * (T : ℝ) ^ (p / (2 * p - 1))
  · have host_eq : oneSubTheta = 1 / (σ ^ (p / (2 * p - 1)) * (T : ℝ) ^ (p / (2 * p - 1))) :=
      min_eq_left ((div_le_one (by positivity)).2 hcase)
    have hterm_comb : Δ / (γ * T) + L * γ / 2 + θ * (4 * L * γ / Real.sqrt oneSubTheta) ≤
        (L * Δ + 5) * σ ^ (p / (4 * (2 * p - 1))) / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := by
      have hcomb_eq : Δ / (γ * T) + 5 * L * γ / Real.sqrt oneSubTheta =
          (L * Δ + 5) * (1 / (oneSubTheta ^ (1 / 4 : ℝ) * Real.sqrt T)) := by
        dsimp only [γ]; rw [Real.sqrt_eq_rpow oneSubTheta, show oneSubTheta ^ (1 / 2 : ℝ) =
          oneSubTheta ^ (1 / 4 : ℝ) * oneSubTheta ^ (1 / 4 : ℝ) by
            rw [← Real.rpow_add host_pos]; norm_num]
        nth_rw 2 [(Real.mul_self_sqrt hT_pos.le).symm]
        field_simp [hL_pos.ne', hsqrtT_pos.ne', (Real.rpow_pos_of_pos host_pos _).ne']
      have hfac : 1 / (oneSubTheta ^ (1 / 4 : ℝ) * Real.sqrt T) ≤
          σ ^ (p / (4 * (2 * p - 1))) / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := by
        rw [host_eq, Real.div_rpow zero_le_one (by positivity), Real.one_rpow, one_div_mul_eq_div,
          one_div_div, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hσ_pos.le,
          ← Real.rpow_mul hT_pos.le,
          show p / (2 * p - 1) * (1 / 4 : ℝ) = p / (4 * (2 * p - 1)) by
            field_simp [h2p1_pos.ne'],
          Real.sqrt_eq_rpow T, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc,
          ← Real.rpow_add hT_pos]
        refine mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hT_one ?_) (by positivity)
        rw [show p / (4 * (2 * p - 1)) + (p - 1) / (2 * p - 1) =
            (5 * p - 4) / (4 * (2 * p - 1)) by field_simp [h2p1_pos.ne']; ring,
          div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have h1 : L * γ / 2 ≤ L * γ / Real.sqrt oneSubTheta := div_le_div_of_nonneg_left
        (by positivity) (Real.sqrt_pos.2 host_pos)
        ((Real.sqrt_le_one.2 (min_le_right _ _)).trans (by norm_num))
      refine le_trans (add_le_add (add_le_add le_rfl h1)
        (mul_le_of_le_one_left (by positivity) hθ1.le)) ?_
      rw [show Δ / (γ * T) + L * γ / Real.sqrt oneSubTheta + 4 * L * γ / Real.sqrt oneSubTheta =
          Δ / (γ * T) + 5 * L * γ / Real.sqrt oneSubTheta by ring, hcomb_eq]
      exact (mul_le_mul_of_nonneg_left hfac (by positivity)).trans_eq (by ring)
    have hterm_w0 : 2 * θ * ‖gf w0‖ / (oneSubTheta * T) ≤
        2 * ‖gf w0‖ * σ ^ (p / (2 * p - 1)) / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := by
      have hTp : oneSubTheta * T = (T : ℝ) ^ ((p - 1) / (2 * p - 1)) / σ ^ (p / (2 * p - 1)) := by
        rw [host_eq, one_div_mul_eq_div, div_eq_div_iff (by positivity) (by positivity),
          mul_left_comm, ← Real.rpow_add hT_pos, ← add_div, show p - 1 + p = 2 * p - 1 by ring,
          div_self h2p1_pos.ne', Real.rpow_one, mul_comm]
      exact (div_le_div_of_nonneg_right (show 2 * θ * ‖gf w0‖ ≤ 2 * ‖gf w0‖ by
        nlinarith [norm_nonneg (gf w0), hθ1.le]) (by positivity)).trans_eq
        (by rw [hTp, div_div_eq_mul_div])
    have hterm_sig : 4 * oneSubTheta ^ ((p - 1) / p) * σ ≤
        4 * C * σ ^ (p / (2 * p - 1)) / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) := by
      rw [host_eq, one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by positivity)
        (by positivity), ← Real.rpow_mul hσ_pos.le, ← Real.rpow_mul hT_pos.le,
        show p / (2 * p - 1) * ((p - 1) / p) = (p - 1) / (2 * p - 1) by
          field_simp [(lt_trans zero_lt_one hp1).ne', h2p1_pos.ne'],
        mul_inv_rev, mul_assoc 4, mul_assoc _ _ σ, ← Real.rpow_neg hσ_pos.le, inv_mul_eq_div]
      nth_rw 2 [← Real.rpow_one σ]
      rw [← Real.rpow_add hσ_pos, ← sub_eq_neg_add, one_sub_div h2p1_pos.ne',
        show 2 * p - 1 - (p - 1) = p by ring]
      exact (mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ 4 * C) (by positivity)).trans_eq
        (by ring)
    have hrem : 0 ≤ 4 * C * σ ^ (p / (4 * (2 * p - 1))) / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) +
        (L * Δ + 4 * C + 5) / Real.sqrt T + 2 * ‖gf w0‖ / (T : ℝ) := by positivity
    rw [add_div, add_div]; linarith
  · have hlt : σ ^ (p / (2 * p - 1)) * (T : ℝ) ^ (p / (2 * p - 1)) < 1 := lt_of_not_ge hcase
    have host_eq : oneSubTheta = 1 := min_eq_right ((le_div_iff₀ (by positivity)).2 (by
      simpa using hlt.le))
    have hθ_eq : θ = 0 := by dsimp only [θ]; rw [host_eq, sub_self]
    have hγ_eq : γ = 1 / (L * Real.sqrt T) := by dsimp only [γ]; rw [host_eq, Real.one_rpow]
    have hσT_lt : σ * (T : ℝ) < 1 := by
      by_contra! hge; rw [← Real.mul_rpow hσ_pos.le hT_pos.le] at hlt
      linarith [Real.one_le_rpow hge (show 0 ≤ p / (2 * p - 1) by positivity)]
    have hσ_le : σ ≤ 1 / Real.sqrt T := ((le_div_iff₀ hT_pos).2 hσT_lt.le).trans
      (one_div_le_one_div_of_le hsqrtT_pos ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq
        (Real.sqrt_sq hT_pos.le)))
    conv_rhs at hgen =>
      rw [hθ_eq, host_eq, hγ_eq]
      simp only [zero_mul, mul_zero, zero_div, add_zero, Real.one_rpow, mul_one]
    have hΔ_term : Δ / (1 / (L * Real.sqrt T) * (T : ℝ)) = L * Δ / Real.sqrt T := by
      nth_rw 2 [(Real.mul_self_sqrt hT_pos.le).symm]; field_simp [hL_pos.ne', hsqrtT_pos.ne']
    have hLγ_term : L * (1 / (L * Real.sqrt T)) / 2 ≤ 1 / Real.sqrt T := by
      rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) hsqrtT_pos]
      nlinarith [mul_pos hL_pos hsqrtT_pos]
    have h4σ : 4 * σ ≤ 4 / Real.sqrt T := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hσ_le (by norm_num : (0 : ℝ) ≤ 4)
    have hrem : 0 ≤ (2 * ‖gf w0‖ * σ ^ (p / (2 * p - 1)) + 4 * C * σ ^ (p / (2 * p - 1)) +
        4 * C * σ ^ (p / (4 * (2 * p - 1)))) / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) +
        (L * Δ + 5) * σ ^ (p / (4 * (2 * p - 1))) / (T : ℝ) ^ ((p - 1) / (2 * p - 1)) +
        2 * ‖gf w0‖ / (T : ℝ) := by positivity
    have hC_term : L * Δ / Real.sqrt T + 1 / Real.sqrt T + 4 / Real.sqrt T ≤
        (L * Δ + 4 * C + 5) / Real.sqrt T := by
      rw [← add_div, ← add_div, add_assoc, show (1 : ℝ) + 4 = 5 by norm_num]
      exact div_le_div_of_nonneg_right (by linarith) hsqrtT_pos.le
    linarith
end Papers.arxiv_2410_16561
end
