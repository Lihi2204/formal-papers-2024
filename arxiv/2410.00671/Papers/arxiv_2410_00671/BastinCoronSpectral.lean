module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, "New Lyapunov functions for
   systems with source terms", arXiv:2410.00671, https://arxiv.org/abs/2410.00671. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00671.BastinCoronLyapunov

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Instability Regimes for the Closed-Loop Bastin--Coron System

This module formalizes the spectral non-stabilizability results for the closed-loop Bastin--Coron
$2 \times 2$ hyperbolic balance system in Martin Gugat, *New Lyapunov functions for systems with
source terms* (`arXiv:2410.00671`):

- **Section 2, Proposition 1**:
  - `HyperbolicBalance.bastinCoron_non_stabilizable_of_large_source_Icc`: when $\mathcal{M} > 0$,
    $L > 0$, and $\mathcal{M} L \ge \pi$, no feedback gain $k \in [-1, 1]$ can exponentially
    stabilize the closed-loop system (`¬ IsExponentiallyStableBastinCoron hL M k`), proved via
    explicit stationary modes ($\sigma = 0$ at $k = 1, \mathcal{M} L = \pi$) and exponentially
    growing spatial eigenmodes ($\sigma > 0$).
- **Section 5, Remark (Theorem 2.4 of Bastin--Coron, $|k| \ge 1$ instability)**:
  - `HyperbolicBalance.bastinCoron_zero_source_unstable_of_abs_ge_one`: when $\mathcal{M} = 0$, the
    closed-loop transport system is not exponentially stable for any $|k| \ge 1$.
  - `HyperbolicBalance.bastinCoron_joukowsky_real_unstable`: for $\mathcal{M} > 0$, $k < -1$, and
    $\frac{k - 1}{k + 1} < 2\mathcal{M} L$, Joukowsky's spectral parameterization
    $s = \frac{1}{2}(R + \mathcal{M}^2 / R)$, $\mu = \frac{1}{2}(R - \mathcal{M}^2 / R)$ yields
    an explicit exponentially growing real eigenmode with $\sigma > \mathcal{M} > 0$.

## Source correspondence

- `main.tex`:
  - Section 2, Proposition 1:
    `bastinCoron_non_stabilizable_of_large_source_Icc`, `bastinCoron_joukowsky_real_unstable`.
  - Section 5, Remark (`\label{linearweights}`, Theorem 2.4 of Bastin--Coron):
    `bastinCoron_zero_source_unstable_of_abs_ge_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2410_00671.HyperbolicBalance

/-! ### 1. Eigenmode Solutions and Non-Decay Criterion -/

private lemma restrict_Ioo_eq_Ioc'' (L : ℝ) :
    volume.restrict (Set.Ioo (0 : ℝ) L) = volume.restrict (Set.Ioc (0 : ℝ) L) :=
  Measure.restrict_congr_set (s := Set.Ioo 0 L) (t := Set.Ioc 0 L) MeasureTheory.Ioo_ae_eq_Ioc

private lemma eqOn_Ioo_zero_of_ae_eq {L : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioo 0 L))
    (hae : f =ᵐ[volume.restrict (Set.Ioo 0 L)] 0) :
    Set.EqOn f 0 (Set.Ioo 0 L) := by
  intro x hx
  by_contra hne
  have hpos : 0 < |f x| := abs_pos.mpr hne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hf x hx (|f x| / 2) (half_pos hpos)
  set a := max 0 (x - δ / 2)
  set b := min L (x + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    refine ⟨⟨lt_trans hx.1 hx.2, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hsub : Set.Ioo a b ⊆ Set.Ioo 0 L := fun y hy ↦
    ⟨lt_of_le_of_lt (le_max_left _ _) hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
  have hvol : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hae_ab : f =ᵐ[volume.restrict (Set.Ioo a b)] 0 :=
    ae_restrict_of_ae_restrict_of_subset hsub hae
  have hne_ab : ∀ y ∈ Set.Ioo a b, f y ≠ 0 := by
    intro y hy hfy
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : x - δ / 2 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
      have h2 : y < x + δ / 2 := lt_of_lt_of_le hy.2 (min_le_right _ _)
      constructor <;> linarith
    have hlt := hδ y (hsub hy) hdist
    rw [hfy, Real.dist_eq, zero_sub, abs_neg] at hlt
    linarith
  have hempty : ({y | f y ≠ 0} ∩ Set.Ioo a b) = Set.Ioo a b :=
    Set.inter_eq_right.mpr hne_ab
  have hzero_vol : volume (Set.Ioo a b) = 0 := by
    have hcompl : volume.restrict (Set.Ioo a b) {y | f y ≠ 0} = 0 := hae_ab
    rw [Measure.restrict_apply' measurableSet_Ioo] at hcompl
    rwa [← hempty]
  exact hvol.ne' hzero_vol

private lemma not_exponentiallyStable_of_nondecay_classical {L M k : ℝ} (hL : 0 < L)
    {δPos δNeg : ℝ → ℝ → ℝ} (hsol : IsClassicalBastinCoronSol L M k δPos δNeg)
    (hnondec : ∀ t : ℝ, 0 ≤ t →
      ‖classicalBastinCoronTrajectory hsol 0‖ ≤ ‖classicalBastinCoronTrajectory hsol t‖)
    (hne0 : δPos 0 0 ≠ 0 ∨ δNeg 0 0 ≠ 0) :
    ¬ IsExponentiallyStableBastinCoron hL M k := by
  intro hstab
  obtain ⟨C, γ, hC, hγ, hdec⟩ := hstab.classical_decay hsol
  have hpos0 : 0 < ‖classicalBastinCoronTrajectory hsol 0‖ := by
    by_contra! hle
    have hz : classicalBastinCoronTrajectory hsol 0 = 0 :=
      norm_le_zero_iff.mp hle
    have hcont1 : ContinuousOn (δPos 0) (Set.Icc 0 L) :=
      hsol.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨le_rfl, hx⟩
    have hcont2 : ContinuousOn (δNeg 0) (Set.Icc 0 L) :=
      hsol.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨le_rfl, hx⟩
    have hae1 : δPos 0 =ᵐ[volume.restrict (Set.Ioo 0 L)] 0 := by
      have h1 := coeFn_toBastinCoronState_fst (δPos 0) (δNeg 0)
        (hsol.memLp_fst le_rfl) (hsol.memLp_snd le_rfl)
      have htraj : classicalBastinCoronTrajectory hsol 0 =
          toBastinCoronState (δPos 0) (δNeg 0) (hsol.memLp_fst le_rfl) (hsol.memLp_snd le_rfl) :=
        classicalBastinCoronTrajectory_of_nonneg hsol le_rfl _ _
      rw [← htraj, hz, WithLp.ofLp_zero, Prod.fst_zero] at h1
      rw [restrict_Ioo_eq_Ioc'' L]
      filter_upwards [h1, Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioc 0 L))] with y hy1 hy2
      exact hy1.symm.trans hy2
    have hae2 : δNeg 0 =ᵐ[volume.restrict (Set.Ioo 0 L)] 0 := by
      have h1 := coeFn_toBastinCoronState_snd (δPos 0) (δNeg 0)
        (hsol.memLp_fst le_rfl) (hsol.memLp_snd le_rfl)
      have htraj : classicalBastinCoronTrajectory hsol 0 =
          toBastinCoronState (δPos 0) (δNeg 0) (hsol.memLp_fst le_rfl) (hsol.memLp_snd le_rfl) :=
        classicalBastinCoronTrajectory_of_nonneg hsol le_rfl _ _
      rw [← htraj, hz, WithLp.ofLp_zero, Prod.snd_zero] at h1
      rw [restrict_Ioo_eq_Ioc'' L]
      filter_upwards [h1, Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioc 0 L))] with y hy1 hy2
      exact hy1.symm.trans hy2
    have heq1 : Set.EqOn (δPos 0) 0 (Set.Icc 0 L) :=
      (eqOn_Ioo_zero_of_ae_eq (hcont1.mono Set.Ioo_subset_Icc_self) hae1).of_subset_closure
        hcont1 continuousOn_const Set.Ioo_subset_Icc_self (by rw [closure_Ioo hL.ne])
    have heq2 : Set.EqOn (δNeg 0) 0 (Set.Icc 0 L) :=
      (eqOn_Ioo_zero_of_ae_eq (hcont2.mono Set.Ioo_subset_Icc_self) hae2).of_subset_closure
        hcont2 continuousOn_const Set.Ioo_subset_Icc_self (by rw [closure_Ioo hL.ne])
    rcases hne0 with h1 | h2
    · exact h1 (heq1 ⟨le_rfl, hL.le⟩)
    · exact h2 (heq2 ⟨le_rfl, hL.le⟩)
  have hlim : Tendsto
      (fun t : ℝ ↦ C * Real.exp (-γ * t) * ‖classicalBastinCoronTrajectory hsol 0‖)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -γ * t) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-γ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using (tendsto_const_nhds.mul h2).mul_const ‖classicalBastinCoronTrajectory hsol 0‖
  have hev := hlim.eventually (Iio_mem_nhds hpos0)
  obtain ⟨t, ht_nonneg, ht_lt⟩ := (Filter.Eventually.and (eventually_ge_atTop (0 : ℝ)) hev).exists
  have h1 := hnondec t ht_nonneg
  have h2 := hdec t ht_nonneg
  linarith

private noncomputable def bcTrigF (M k σ x : ℝ) : ℝ :=
  let ω := Real.sqrt (M ^ 2 - σ ^ 2);
  (M + k * σ) * Real.sin (ω * x) - k * ω * Real.cos (ω * x)

private noncomputable def bcTrigG (M k σ x : ℝ) : ℝ :=
  let ω := Real.sqrt (M ^ 2 - σ ^ 2);
  -(σ + k * M) * Real.sin (ω * x) - ω * Real.cos (ω * x)

private lemma isClassicalBastinCoronSol_of_trigMode {L M k σ : ℝ}
    (hL : 0 < L) (hσ_nonneg : 0 ≤ σ) (hσ_lt : σ < M)
    (hbcL : bcTrigF M k σ L = bcTrigG M k σ L) :
    IsClassicalBastinCoronSol L M k
      (fun t x ↦ Real.exp (σ * t) * bcTrigF M k σ x)
      (fun t x ↦ Real.exp (σ * t) * bcTrigG M k σ x) := by
  set ω := Real.sqrt (M ^ 2 - σ ^ 2)
  have hM_pos : 0 < M := lt_of_le_of_lt hσ_nonneg hσ_lt
  have hω_sq : ω ^ 2 = M ^ 2 - σ ^ 2 := by
    dsimp only [ω]; exact Real.sq_sqrt (by nlinarith)
  have hf_deriv : ∀ x : ℝ, HasDerivAt (bcTrigF M k σ)
      ((M + k * σ) * ω * Real.cos (ω * x) + k * ω ^ 2 * Real.sin (ω * x)) x := by
    intro x
    have hfn : bcTrigF M k σ =
      fun y ↦ (M + k * σ) * Real.sin (ω * y) - k * ω * Real.cos (ω * y) := by
      ext y; dsimp only [bcTrigF, ω]
    rw [hfn]
    have hsin : HasDerivAt (fun y ↦ Real.sin (ω * y)) (Real.cos (ω * x) * ω) x :=
      (Real.hasDerivAt_sin (ω * x)).comp x (by simpa using (hasDerivAt_id x).const_mul ω)
    have hcos : HasDerivAt (fun y ↦ Real.cos (ω * y)) (-Real.sin (ω * x) * ω) x :=
      (Real.hasDerivAt_cos (ω * x)).comp x (by simpa using (hasDerivAt_id x).const_mul ω)
    exact ((hsin.const_mul (M + k * σ)).sub (hcos.const_mul (k * ω))).congr_deriv
      (by dsimp only [ω]; ring)
  have hg_deriv : ∀ x : ℝ, HasDerivAt (bcTrigG M k σ)
      (-(σ + k * M) * ω * Real.cos (ω * x) + ω ^ 2 * Real.sin (ω * x)) x := by
    intro x
    have hfn : bcTrigG M k σ = fun y ↦ -(σ + k * M) * Real.sin (ω * y) - ω * Real.cos (ω * y) := by
      ext y; dsimp only [bcTrigG, ω]
    rw [hfn]
    have hsin : HasDerivAt (fun y ↦ Real.sin (ω * y)) (Real.cos (ω * x) * ω) x :=
      (Real.hasDerivAt_sin (ω * x)).comp x (by simpa using (hasDerivAt_id x).const_mul ω)
    have hcos : HasDerivAt (fun y ↦ Real.cos (ω * y)) (-Real.sin (ω * x) * ω) x :=
      (Real.hasDerivAt_cos (ω * x)).comp x (by simpa using (hasDerivAt_id x).const_mul ω)
    exact ((hsin.const_mul (-(σ + k * M))).sub (hcos.const_mul ω)).congr_deriv
      (by dsimp only [ω]; ring)
  have hode_fg : ∀ x : ℝ,
      deriv (bcTrigF M k σ) x + σ * bcTrigF M k σ x + M * bcTrigG M k σ x = 0 ∧
      -deriv (bcTrigG M k σ) x + σ * bcTrigG M k σ x + M * bcTrigF M k σ x = 0 := by
    intro x
    rw [(hf_deriv x).deriv, (hg_deriv x).deriv]
    unfold bcTrigF bcTrigG
    dsimp only [ω]
    refine ⟨?_, ?_⟩
    · calc ((M + k * σ) * Real.sqrt (M ^ 2 - σ ^ 2) * Real.cos (Real.sqrt (M ^ 2 - σ ^ 2) * x) +
              k * Real.sqrt (M ^ 2 - σ ^ 2) ^ 2 * Real.sin (Real.sqrt (M ^ 2 - σ ^ 2) * x)) +
            σ * ((M + k * σ) * Real.sin (Real.sqrt (M ^ 2 - σ ^ 2) * x) -
              k * Real.sqrt (M ^ 2 - σ ^ 2) * Real.cos (Real.sqrt (M ^ 2 - σ ^ 2) * x)) +
            M * (-(σ + k * M) * Real.sin (Real.sqrt (M ^ 2 - σ ^ 2) * x) -
              Real.sqrt (M ^ 2 - σ ^ 2) * Real.cos (Real.sqrt (M ^ 2 - σ ^ 2) * x))
          = (Real.sqrt (M ^ 2 - σ ^ 2) ^ 2 - (M ^ 2 - σ ^ 2)) *
              (k * Real.sin (Real.sqrt (M ^ 2 - σ ^ 2) * x)) := by ring
        _ = 0 := by rw [hω_sq]; ring
    · calc -(-(σ + k * M) * Real.sqrt (M ^ 2 - σ ^ 2) * Real.cos (Real.sqrt (M ^ 2 - σ ^ 2) * x) +
              Real.sqrt (M ^ 2 - σ ^ 2) ^ 2 * Real.sin (Real.sqrt (M ^ 2 - σ ^ 2) * x)) +
            σ * (-(σ + k * M) * Real.sin (Real.sqrt (M ^ 2 - σ ^ 2) * x) -
              Real.sqrt (M ^ 2 - σ ^ 2) * Real.cos (Real.sqrt (M ^ 2 - σ ^ 2) * x)) +
            M * ((M + k * σ) * Real.sin (Real.sqrt (M ^ 2 - σ ^ 2) * x) -
              k * Real.sqrt (M ^ 2 - σ ^ 2) * Real.cos (Real.sqrt (M ^ 2 - σ ^ 2) * x))
          = -(Real.sqrt (M ^ 2 - σ ^ 2) ^ 2 - (M ^ 2 - σ ^ 2)) *
              Real.sin (Real.sqrt (M ^ 2 - σ ^ 2) * x) := by ring
        _ = 0 := by rw [hω_sq]; ring
  have hf_smooth : ContDiff ℝ 1 (bcTrigF M k σ) := by unfold bcTrigF; fun_prop
  have hg_smooth : ContDiff ℝ 1 (bcTrigG M k σ) := by unfold bcTrigG; fun_prop
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
      (hf_smooth.comp contDiff_snd)).contDiffOn
  · exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
      (hg_smooth.comp contDiff_snd)).contDiffOn
  · intro t _ x hx
    refine ⟨?_, ?_⟩
    · have hdt : HasDerivAt (fun s ↦ Real.exp (σ * s) * bcTrigF M k σ x)
          (σ * Real.exp (σ * t) * bcTrigF M k σ x) t := by
        simpa using (((hasDerivAt_id t).const_mul σ).exp.mul_const
          (bcTrigF M k σ x)).congr_deriv (by dsimp; ring)
      have hdx : HasDerivAt (fun y ↦ Real.exp (σ * t) * bcTrigF M k σ y)
          (Real.exp (σ * t) * deriv (bcTrigF M k σ) x) x := by
        rw [(hf_deriv x).deriv]; exact (hf_deriv x).const_mul (Real.exp (σ * t))
      rw [hdx.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx)]
      refine hdt.hasDerivWithinAt.congr_deriv ?_
      rw [← sub_eq_zero]
      linear_combination Real.exp (σ * t) * (hode_fg x).1
    · have hdt : HasDerivAt (fun s ↦ Real.exp (σ * s) * bcTrigG M k σ x)
          (σ * Real.exp (σ * t) * bcTrigG M k σ x) t := by
        simpa using (((hasDerivAt_id t).const_mul σ).exp.mul_const
          (bcTrigG M k σ x)).congr_deriv (by dsimp; ring)
      have hdx : HasDerivAt (fun y ↦ Real.exp (σ * t) * bcTrigG M k σ y)
          (Real.exp (σ * t) * deriv (bcTrigG M k σ) x) x := by
        rw [(hg_deriv x).deriv]; exact (hg_deriv x).const_mul (Real.exp (σ * t))
      rw [hdx.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx)]
      refine hdt.hasDerivWithinAt.congr_deriv ?_
      rw [← sub_eq_zero]
      linear_combination Real.exp (σ * t) * (hode_fg x).2
  · intro t _
    refine ⟨?_, congrArg (Real.exp (σ * t) * ·) hbcL.symm⟩
    unfold bcTrigF bcTrigG
    simp only [mul_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_sub]
    ring

private lemma trajectory_norm_exp_scale {L M k σ : ℝ} (_hL : 0 < L) (hσ : 0 ≤ σ)
    {f g : ℝ → ℝ}
    (hsol : IsClassicalBastinCoronSol L M k
      (fun t x ↦ Real.exp (σ * t) * f x) (fun t x ↦ Real.exp (σ * t) * g x))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖classicalBastinCoronTrajectory hsol 0‖ ≤ ‖classicalBastinCoronTrajectory hsol t‖ := by
  let x0 := toBastinCoronState
    (fun x ↦ Real.exp (σ * 0) * f x) (fun x ↦ Real.exp (σ * 0) * g x)
    (hsol.memLp_fst le_rfl) (hsol.memLp_snd le_rfl)
  let xt := toBastinCoronState
    (fun x ↦ Real.exp (σ * t) * f x) (fun x ↦ Real.exp (σ * t) * g x)
    (hsol.memLp_fst ht) (hsol.memLp_snd ht)
  have h1 : classicalBastinCoronTrajectory hsol t =
      Real.exp (σ * t) • classicalBastinCoronTrajectory hsol 0 := by
    rw [classicalBastinCoronTrajectory_of_nonneg hsol ht (hsol.memLp_fst ht) (hsol.memLp_snd ht),
      classicalBastinCoronTrajectory_of_nonneg hsol le_rfl (hsol.memLp_fst le_rfl)
        (hsol.memLp_snd le_rfl)]
    change xt = Real.exp (σ * t) • x0
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [coeFn_toBastinCoronState_fst
            (fun x ↦ Real.exp (σ * t) * f x) (fun x ↦ Real.exp (σ * t) * g x)
            (hsol.memLp_fst ht) (hsol.memLp_snd ht),
          Lp.coeFn_smul (Real.exp (σ * t)) x0.ofLp.1,
          coeFn_toBastinCoronState_fst
            (fun x ↦ Real.exp (σ * 0) * f x) (fun x ↦ Real.exp (σ * 0) * g x)
            (hsol.memLp_fst le_rfl) (hsol.memLp_snd le_rfl)]
          with y h1 h2 h3
      rw [h1, WithLp.ofLp_smul]
      dsimp only [Prod.smul_def]
      rw [h2, Pi.smul_apply, smul_eq_mul, h3]; simp
    · apply Lp.ext
      filter_upwards [coeFn_toBastinCoronState_snd
            (fun x ↦ Real.exp (σ * t) * f x) (fun x ↦ Real.exp (σ * t) * g x)
            (hsol.memLp_fst ht) (hsol.memLp_snd ht),
          Lp.coeFn_smul (Real.exp (σ * t)) x0.ofLp.2,
          coeFn_toBastinCoronState_snd
            (fun x ↦ Real.exp (σ * 0) * f x) (fun x ↦ Real.exp (σ * 0) * g x)
            (hsol.memLp_fst le_rfl) (hsol.memLp_snd le_rfl)]
          with y h1 h2 h3
      rw [h1, WithLp.ofLp_smul]
      dsimp only [Prod.smul_def]
      rw [h2, Pi.smul_apply, smul_eq_mul, h3]; simp
  rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hσ ht))

/-! ### 2. Section 2 Proposition 1: $\mathcal{M} L \ge \pi$ -/

private lemma bastinCoron_unstable_k_one {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hML : Real.pi ≤ M * L) :
    ¬ IsExponentiallyStableBastinCoron hL M 1 := by
  have hpiL_le : Real.pi / L ≤ M := (div_le_iff₀ hL).mpr hML
  have hsub_nonneg : 0 ≤ M ^ 2 - (Real.pi / L) ^ 2 := by nlinarith [div_pos Real.pi_pos hL]
  set σ := Real.sqrt (M ^ 2 - (Real.pi / L) ^ 2)
  have hσ_nonneg : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ_lt : σ < M := by
    rw [Real.sqrt_lt' hM]
    have : 0 < (Real.pi / L) ^ 2 := sq_pos_of_pos (div_pos Real.pi_pos hL)
    linarith
  have hω_eq : Real.sqrt (M ^ 2 - σ ^ 2) * L = Real.pi := by
    have hsq : σ ^ 2 = M ^ 2 - (Real.pi / L) ^ 2 := Real.sq_sqrt hsub_nonneg
    have hsub : M ^ 2 - σ ^ 2 = (Real.pi / L) ^ 2 := by linarith
    rw [hsub, Real.sqrt_sq (div_nonneg Real.pi_pos.le hL.le)]
    exact div_mul_cancel₀ Real.pi hL.ne'
  have hbcL : bcTrigF M 1 σ L = bcTrigG M 1 σ L := by
    dsimp only [bcTrigF, bcTrigG]
    rw [hω_eq, Real.sin_pi]
    ring
  let hsol := isClassicalBastinCoronSol_of_trigMode hL hσ_nonneg hσ_lt hbcL
  refine not_exponentiallyStable_of_nondecay_classical hL hsol
    (fun t ht ↦ trajectory_norm_exp_scale hL hσ_nonneg hsol ht) (Or.inr ?_)
  dsimp only [bcTrigG]
  simp only [mul_zero, Real.exp_zero, one_mul, Real.sin_zero, Real.cos_zero, zero_sub]
  have hω_pos : 0 < Real.sqrt (M ^ 2 - σ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  linarith

private lemma bastinCoron_unstable_k_neg_one {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hML : Real.pi ≤ M * L) :
    ¬ IsExponentiallyStableBastinCoron hL M (-1) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2L_lt : Real.pi / (2 * L) < M := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hsub_pos : 0 < M ^ 2 - (Real.pi / (2 * L)) ^ 2 := by
    nlinarith [div_pos hpi_pos (by positivity : 0 < 2 * L)]
  set σ := Real.sqrt (M ^ 2 - (Real.pi / (2 * L)) ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hsub_pos
  have hσ_lt : σ < M := by
    rw [Real.sqrt_lt' hM]
    have : 0 < (Real.pi / (2 * L)) ^ 2 := sq_pos_of_pos (div_pos hpi_pos (by positivity))
    linarith
  have hω_eq : Real.sqrt (M ^ 2 - σ ^ 2) * L = Real.pi / 2 := by
    have hsq : σ ^ 2 = M ^ 2 - (Real.pi / (2 * L)) ^ 2 := Real.sq_sqrt hsub_pos.le
    have hsub : M ^ 2 - σ ^ 2 = (Real.pi / (2 * L)) ^ 2 := by linarith
    rw [hsub, Real.sqrt_sq (div_nonneg hpi_pos.le (by positivity))]
    field_simp [hL.ne']
  have hbcL : bcTrigF M (-1) σ L = bcTrigG M (-1) σ L := by
    dsimp only [bcTrigF, bcTrigG]
    rw [hω_eq, Real.cos_pi_div_two]
    ring
  let hsol := isClassicalBastinCoronSol_of_trigMode hL hσ_pos.le hσ_lt hbcL
  refine not_exponentiallyStable_of_nondecay_classical hL hsol
    (fun t ht ↦ trajectory_norm_exp_scale hL hσ_pos.le hsol ht) (Or.inr ?_)
  dsimp only [bcTrigG]
  simp only [mul_zero, Real.exp_zero, one_mul, Real.sin_zero, Real.cos_zero, zero_sub]
  have hω_pos : 0 < Real.sqrt (M ^ 2 - σ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  linarith

private lemma bastinCoron_unstable_k_Ioo {L M k : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hML : Real.pi ≤ M * L) (hk_lo : -1 < k) (hk_hi : k < 1) :
    ¬ IsExponentiallyStableBastinCoron hL M k := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpiL_le : Real.pi / L ≤ M := (div_le_iff₀ hL).mpr hML
  have hpi2L_lt : Real.pi / (2 * L) < M := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  set σ₁ := Real.sqrt (M ^ 2 - (Real.pi / L) ^ 2)
  set σh := Real.sqrt (M ^ 2 - (Real.pi / (2 * L)) ^ 2)
  have hσ₁_nonneg : 0 ≤ σ₁ := Real.sqrt_nonneg _
  have hσ₁_lt_σh : σ₁ < σh := by
    rw [Real.sqrt_lt_sqrt_iff (by nlinarith [div_pos hpi_pos hL])]
    have h1 : (Real.pi / (2 * L)) ^ 2 < (Real.pi / L) ^ 2 := by
      apply sq_lt_sq'
      · linarith [div_pos hpi_pos hL, div_pos hpi_pos (by positivity : 0 < 2 * L)]
      · rw [div_lt_div_iff₀ (by positivity) hL]; nlinarith
    linarith
  have hσh_pos : 0 < σh := lt_of_le_of_lt hσ₁_nonneg hσ₁_lt_σh
  have hσh_lt_M : σh < M := by
    rw [Real.sqrt_lt' hM]
    have : 0 < (Real.pi / (2 * L)) ^ 2 :=
      sq_pos_of_pos (div_pos hpi_pos (by positivity))
    linarith
  have hω₁_eq : Real.sqrt (M ^ 2 - σ₁ ^ 2) * L = Real.pi := by
    have hsq : σ₁ ^ 2 = M ^ 2 - (Real.pi / L) ^ 2 :=
      Real.sq_sqrt (by nlinarith [div_pos hpi_pos hL])
    have hsub : M ^ 2 - σ₁ ^ 2 = (Real.pi / L) ^ 2 := by linarith
    rw [hsub, Real.sqrt_sq (div_nonneg hpi_pos.le hL.le)]
    exact div_mul_cancel₀ Real.pi hL.ne'
  have hωh_eq : Real.sqrt (M ^ 2 - σh ^ 2) * L = Real.pi / 2 := by
    have hsq : σh ^ 2 = M ^ 2 - (Real.pi / (2 * L)) ^ 2 :=
      Real.sq_sqrt (by nlinarith [div_pos hpi_pos (by positivity : 0 < 2 * L)])
    have hsub : M ^ 2 - σh ^ 2 = (Real.pi / (2 * L)) ^ 2 := by linarith
    rw [hsub, Real.sqrt_sq (div_nonneg hpi_pos.le (by positivity))]
    field_simp [hL.ne']
  let H : ℝ → ℝ := fun s ↦
    Real.sqrt ((M + s) / (M - s)) * Real.tan (Real.sqrt (M ^ 2 - s ^ 2) * L) -
      (k - 1) / (k + 1)
  have hk_den : 0 < k + 1 := by linarith
  have hk_frac_lt : (k - 1) / (k + 1) < 0 := div_neg_of_neg_of_pos (by linarith) hk_den
  have hH₁ : 0 < H σ₁ := by
    dsimp [H]
    rw [hω₁_eq, Real.tan_pi, mul_zero, zero_sub]
    linarith
  have hH_lim : Tendsto H (𝓝[<] σh) atBot := by
    have hω_cont : ContinuousAt (fun s : ℝ ↦ Real.sqrt (M ^ 2 - s ^ 2) * L) σh :=
      ((continuous_const.sub (continuous_id.pow 2)).sqrt.mul continuous_const).continuousAt
    have hcos_tendsto : Tendsto (fun s : ℝ ↦ Real.cos (Real.sqrt (M ^ 2 - s ^ 2) * L))
        (𝓝[<] σh) (𝓝[<] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc := (Real.continuous_cos.continuousAt.comp hω_cont).tendsto
        rw [Function.comp_apply, hωh_eq, Real.cos_pi_div_two] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hσ₁_lt_σh] with s hs
        have hs0 : 0 ≤ s := le_trans hσ₁_nonneg hs.1.le
        have hs_lt_M : s < M := lt_trans hs.2 hσh_lt_M
        have hlo : Real.pi / 2 < Real.sqrt (M ^ 2 - s ^ 2) * L := by
          rw [← hωh_eq]
          exact mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith [hs.2])) hL
        have hhi : Real.sqrt (M ^ 2 - s ^ 2) * L < Real.pi := by
          rw [← hω₁_eq]
          exact mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith [hs.1])) hL
        exact Real.cos_neg_of_pi_div_two_lt_of_lt hlo (by linarith)
    have hinv_cos : Tendsto (fun s : ℝ ↦ (Real.cos (Real.sqrt (M ^ 2 - s ^ 2) * L))⁻¹)
        (𝓝[<] σh) atBot :=
      tendsto_inv_nhdsLT_zero.comp hcos_tendsto
    have hnum_cont : ContinuousAt
        (fun s : ℝ ↦ Real.sqrt ((M + s) / (M - s)) * Real.sin (Real.sqrt (M ^ 2 - s ^ 2) * L))
        σh := by
      have h1 : ContinuousAt (fun s : ℝ ↦ (M + s) / (M - s)) σh :=
        (continuous_const.add continuous_id).continuousAt.div
          (continuous_const.sub continuous_id).continuousAt (by linarith)
      exact h1.sqrt.mul (Real.continuous_sin.continuousAt.comp hω_cont)
    have hnum_pos :
        0 < Real.sqrt ((M + σh) / (M - σh)) * Real.sin (Real.sqrt (M ^ 2 - σh ^ 2) * L) := by
      rw [hωh_eq, Real.sin_pi_div_two, mul_one]
      exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
    have hprod_tendsto : Tendsto
        (fun s : ℝ ↦ Real.sqrt ((M + s) / (M - s)) * Real.tan (Real.sqrt (M ^ 2 - s ^ 2) * L))
        (𝓝[<] σh) atBot := by
      have heq : (fun s : ℝ ↦ Real.sqrt ((M + s) / (M - s)) *
            Real.tan (Real.sqrt (M ^ 2 - s ^ 2) * L)) =
          fun s ↦ (Real.sqrt ((M + s) / (M - s)) * Real.sin (Real.sqrt (M ^ 2 - s ^ 2) * L)) *
            (Real.cos (Real.sqrt (M ^ 2 - s ^ 2) * L))⁻¹ := by
        ext s; simp [Real.tan_eq_sin_div_cos, div_eq_mul_inv, mul_assoc]
      rw [heq]
      exact Tendsto.pos_mul_atBot hnum_pos (hnum_cont.tendsto.mono_left nhdsWithin_le_nhds) hinv_cos
    simpa [H, sub_eq_add_neg] using hprod_tendsto.atBot_add tendsto_const_nhds
  obtain ⟨σ₂, hσ₂_mem, hH₂⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT hσ₁_lt_σh)
      (hH_lim.eventually (Filter.eventually_lt_atBot 0))).exists
  have hσ₁_lt_σ₂ : σ₁ < σ₂ := hσ₂_mem.1
  have hσ₂_lt_M : σ₂ < M := lt_trans hσ₂_mem.2 hσh_lt_M
  have hcos_ne : ∀ s ∈ Icc σ₁ σ₂, Real.cos (Real.sqrt (M ^ 2 - s ^ 2) * L) ≠ 0 := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans hσ₁_nonneg hs.1
    have hs_lt_M : s < M := lt_of_le_of_lt hs.2 hσ₂_lt_M
    have hlo : Real.pi / 2 < Real.sqrt (M ^ 2 - s ^ 2) * L := by
      rw [← hωh_eq]
      exact mul_lt_mul_of_pos_right
        (Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith [lt_of_le_of_lt hs.2 hσ₂_mem.2])) hL
    have hhi : Real.sqrt (M ^ 2 - s ^ 2) * L ≤ Real.pi := by
      rw [← hω₁_eq]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith [hs.1, hs0])) hL.le
    exact (Real.cos_neg_of_pi_div_two_lt_of_lt hlo (by linarith)).ne
  have hH_cont : ContinuousOn H (Icc σ₁ σ₂) := by
    intro s hs
    dsimp [H]
    have hs_lt : s < M := lt_of_le_of_lt hs.2 hσ₂_lt_M
    have h1 : ContinuousAt (fun r : ℝ ↦ (M + r) / (M - r)) s :=
      (continuous_const.add continuous_id).continuousAt.div
        (continuous_const.sub continuous_id).continuousAt (by linarith)
    have hω_cont : ContinuousAt (fun r : ℝ ↦ Real.sqrt (M ^ 2 - r ^ 2)) s :=
      ((continuous_const.sub (continuous_id.pow 2)).sqrt).continuousAt
    have harg_cont : ContinuousAt (fun r : ℝ ↦ Real.sqrt (M ^ 2 - r ^ 2) * L) s :=
      hω_cont.mul continuousAt_const
    have htan_cont : ContinuousAt (fun r : ℝ ↦ Real.tan (Real.sqrt (M ^ 2 - r ^ 2) * L)) s := by
      have htan_eq : (fun r : ℝ ↦ Real.tan (Real.sqrt (M ^ 2 - r ^ 2) * L)) =
          fun r ↦ Real.sin (Real.sqrt (M ^ 2 - r ^ 2) * L) /
            Real.cos (Real.sqrt (M ^ 2 - r ^ 2) * L) :=
        funext fun r ↦ Real.tan_eq_sin_div_cos _
      rw [htan_eq]
      exact (Real.continuous_sin.continuousAt.comp harg_cont).div
        (Real.continuous_cos.continuousAt.comp harg_cont) (hcos_ne s hs)
    exact ((h1.sqrt.mul htan_cont).sub continuousAt_const).continuousWithinAt
  obtain ⟨σ, hσ_mem, hσ_root⟩ := intermediate_value_Icc' hσ₁_lt_σ₂.le hH_cont ⟨hH₂.le, hH₁.le⟩
  have hσ_pos : 0 < σ := by
    rcases lt_or_eq_of_le (le_trans hσ₁_nonneg hσ_mem.1) with hpos | heq
    · exact hpos
    · exfalso
      have hσ₁_zero : σ₁ = 0 := le_antisymm (heq ▸ hσ_mem.1) hσ₁_nonneg
      rw [← heq, ← hσ₁_zero] at hσ_root
      linarith
  have hσ_lt : σ < M := lt_of_le_of_lt hσ_mem.2 hσ₂_lt_M
  have hω_pos : 0 < Real.sqrt (M ^ 2 - σ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hbcL : bcTrigF M k σ L = bcTrigG M k σ L := by
    unfold bcTrigF bcTrigG
    set ω := Real.sqrt (M ^ 2 - σ ^ 2)
    have hcos_σ := hcos_ne σ hσ_mem
    have hsq1 : (σ + M) / ω = Real.sqrt ((M + σ) / (M - σ)) := by
      have hfac : M ^ 2 - σ ^ 2 = (M + σ) * (M - σ) := by ring
      dsimp only [ω]
      rw [hfac, Real.sqrt_mul (by linarith), Real.sqrt_div (by linarith)]
      have hms_pos : 0 < Real.sqrt (M + σ) := Real.sqrt_pos.mpr (by linarith)
      have hms_sq : Real.sqrt (M + σ) ^ 2 = M + σ := Real.sq_sqrt (by linarith)
      field_simp [hms_pos.ne', (Real.sqrt_pos.mpr (by linarith : 0 < M - σ)).ne']
      linarith
    have hroot' : ((σ + M) / ω) * (Real.sin (ω * L) / Real.cos (ω * L)) = (k - 1) / (k + 1) := by
      have h0 : H σ = 0 := hσ_root
      dsimp [H] at h0
      rw [← hsq1, Real.tan_eq_sin_div_cos] at h0
      linarith
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hω_pos.ne' hcos_σ) hk_den.ne'] at hroot'
    rw [← sub_eq_zero]
    linear_combination hroot'
  let hsol := isClassicalBastinCoronSol_of_trigMode hL hσ_pos.le hσ_lt hbcL
  refine not_exponentiallyStable_of_nondecay_classical hL hsol
    (fun t ht ↦ trajectory_norm_exp_scale hL hσ_pos.le hsol ht) (Or.inr ?_)
  unfold bcTrigG
  simp only [mul_zero, Real.exp_zero, one_mul, Real.sin_zero, Real.cos_zero, zero_sub]
  linarith

/-- **Proposition 1**: if $\mathcal{M} > 0$, $L > 0$, and
$\mathcal{M} L \ge \pi$, then no feedback gain $k \in [-1, 1]$ can exponentially stabilize the
closed-loop Bastin--Coron system (`\eqref{bastincoron1}`, `\eqref{bastincoron2}`,
`\eqref{riemannfeedback0}`, `\eqref{rb15062018a}`). -/
theorem bastinCoron_non_stabilizable_of_large_source_Icc {L M k : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hML : Real.pi ≤ M * L) (hk : k ∈ Set.Icc (-1 : ℝ) 1) :
    ¬ IsExponentiallyStableBastinCoron hL M k := by
  rcases eq_or_lt_of_le hk.1 with rfl | hk_lo
  · exact bastinCoron_unstable_k_neg_one hL hM hML
  · rcases eq_or_lt_of_le hk.2 with rfl | hk_hi
    · exact bastinCoron_unstable_k_one hL hM hML
    · exact bastinCoron_unstable_k_Ioo hL hM hML hk_lo hk_hi

/-! ### 3. Section 5 Remark (`|k| ≥ 1` at $\mathcal{M} = 0$) & Joukowsky Real Eigenmodes -/

/-- **Section 5 Remark (Theorem 2.4 of Bastin--Coron)**: when $\mathcal{M} = 0$, the closed-loop
transport system is not exponentially stable for any $|k| \ge 1$. -/
theorem bastinCoron_zero_source_unstable_of_abs_ge_one {L k : ℝ} (hL : 0 < L) (hk : 1 ≤ |k|) :
    ¬ IsExponentiallyStableBastinCoron hL 0 k := by
  rcases eq_or_lt_of_le hk with hk_eq | hk_gt
  · have hk2 : (1 + 2 * (0 : ℝ) * L) / (1 - 2 * (0 : ℝ) * L) ≤ k ^ 2 := by
      have : k ^ 2 = 1 := by rw [← sq_abs, ← hk_eq]; norm_num
      rw [this]; norm_num
    exact (bastinCoron_affine_instability hL le_rfl (by norm_num) hk2).2
  · let σ : ℝ := Real.log |k| / (2 * L)
    let τ : ℝ := if 0 < k then 0 else Real.pi / (2 * L)
    have hσ_pos : 0 < σ := div_pos (Real.log_pos hk_gt) (by positivity)
    let δPos : ℝ → ℝ → ℝ := fun t x ↦ k * Real.exp (σ * (t - x)) * Real.cos (τ * (t - x))
    let δNeg : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (σ * (t + x)) * Real.cos (τ * (t + x))
    have hsol : IsClassicalBastinCoronSol L 0 k δPos δNeg := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [δPos]; fun_prop
      · dsimp [δNeg]; fun_prop
      · intro t _ x hx
        refine ⟨?_, ?_⟩
        · have hdt : HasDerivAt (fun s ↦ δPos s x)
              (k * (σ * Real.exp (σ * (t - x)) * Real.cos (τ * (t - x)) -
                Real.exp (σ * (t - x)) * (Real.sin (τ * (t - x)) * τ))) t := by
            have he : HasDerivAt (fun s ↦ Real.exp (σ * (s - x)))
                (σ * Real.exp (σ * (t - x))) t := by
              simpa [Function.comp_def] using
                (((hasDerivAt_id t).sub_const x).const_mul σ).exp.congr_deriv (by dsimp; ring)
            have hc : HasDerivAt (fun s ↦ Real.cos (τ * (s - x)))
                (-Real.sin (τ * (t - x)) * τ) t := by
              simpa [Function.comp_def] using
                ((Real.hasDerivAt_cos (τ * (t - x))).comp t
                  (((hasDerivAt_id t).sub_const x).const_mul τ)).congr_deriv (by ring)
            have hfn : (fun s ↦ δPos s x) =
                fun s ↦ k * ((fun r ↦ Real.exp (σ * (r - x))) *
                  (fun r ↦ Real.cos (τ * (r - x)))) s := by
              ext s; dsimp [δPos, Pi.mul_apply]; ring
            rw [hfn]
            exact ((he.mul hc).const_mul k).congr_deriv (by ring)
          have hdx : HasDerivAt (fun y ↦ δPos t y)
              (k * (-σ * Real.exp (σ * (t - x)) * Real.cos (τ * (t - x)) +
                Real.exp (σ * (t - x)) * (Real.sin (τ * (t - x)) * τ))) x := by
            have he : HasDerivAt (fun y ↦ Real.exp (σ * (t - y)))
                (-σ * Real.exp (σ * (t - x))) x := by
              simpa [Function.comp_def] using
                (((hasDerivAt_const x t).sub (hasDerivAt_id x)).const_mul σ).exp.congr_deriv
                  (by dsimp; ring)
            have hc : HasDerivAt (fun y ↦ Real.cos (τ * (t - y)))
                (Real.sin (τ * (t - x)) * τ) x := by
              simpa [Function.comp_def] using
                ((Real.hasDerivAt_cos (τ * (t - x))).comp x
                  (((hasDerivAt_const x t).sub (hasDerivAt_id x)).const_mul τ)).congr_deriv
                  (by ring)
            have hfn : (fun y ↦ δPos t y) =
                fun y ↦ k * ((fun r ↦ Real.exp (σ * (t - r))) *
                  (fun r ↦ Real.cos (τ * (t - r)))) y := by
              ext y; dsimp [δPos, Pi.mul_apply]; ring
            rw [hfn]
            exact ((he.mul hc).const_mul k).congr_deriv (by ring)
          rw [hdx.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx)]
          refine hdt.hasDerivWithinAt.congr_deriv ?_; ring
        · have hdt : HasDerivAt (fun s ↦ δNeg s x)
              (σ * Real.exp (σ * (t + x)) * Real.cos (τ * (t + x)) -
                Real.exp (σ * (t + x)) * (Real.sin (τ * (t + x)) * τ)) t := by
            have he : HasDerivAt (fun s ↦ Real.exp (σ * (s + x)))
                (σ * Real.exp (σ * (t + x))) t := by
              simpa [Function.comp_def] using
                (((hasDerivAt_id t).add_const x).const_mul σ).exp.congr_deriv (by dsimp; ring)
            have hc : HasDerivAt (fun s ↦ Real.cos (τ * (s + x)))
                (-Real.sin (τ * (t + x)) * τ) t := by
              simpa [Function.comp_def] using
                ((Real.hasDerivAt_cos (τ * (t + x))).comp t
                  (((hasDerivAt_id t).add_const x).const_mul τ)).congr_deriv (by ring)
            have hfn : (fun s ↦ δNeg s x) =
                (fun r ↦ Real.exp (σ * (r + x))) * (fun r ↦ Real.cos (τ * (r + x))) := by
              ext s; dsimp [δNeg, Pi.mul_apply]
            rw [hfn]
            exact (he.mul hc).congr_deriv (by ring)
          have hdx : HasDerivAt (fun y ↦ δNeg t y)
              (σ * Real.exp (σ * (t + x)) * Real.cos (τ * (t + x)) -
                Real.exp (σ * (t + x)) * (Real.sin (τ * (t + x)) * τ)) x := by
            have he : HasDerivAt (fun y ↦ Real.exp (σ * (t + y)))
                (σ * Real.exp (σ * (t + x))) x := by
              simpa [Function.comp_def] using
                (((hasDerivAt_id x).const_add t).const_mul σ).exp.congr_deriv (by dsimp; ring)
            have hc : HasDerivAt (fun y ↦ Real.cos (τ * (t + y)))
                (-Real.sin (τ * (t + x)) * τ) x := by
              simpa [Function.comp_def] using
                ((Real.hasDerivAt_cos (τ * (t + x))).comp x
                  (((hasDerivAt_id x).const_add t).const_mul τ)).congr_deriv (by ring)
            have hfn : (fun y ↦ δNeg t y) =
                (fun r ↦ Real.exp (σ * (t + r))) * (fun r ↦ Real.cos (τ * (t + r))) := by
              ext y; dsimp [δNeg, Pi.mul_apply]
            rw [hfn]
            exact (he.mul hc).congr_deriv (by ring)
          rw [hdx.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx)]
          refine hdt.hasDerivWithinAt.congr_deriv ?_; ring
      · intro t _
        refine ⟨by dsimp [δPos, δNeg]; simp [mul_assoc], ?_⟩
        dsimp [δPos, δNeg]
        have hexp_L : Real.exp (σ * (t + L)) = |k| * Real.exp (σ * (t - L)) := by
          have hexp2 : Real.exp (2 * σ * L) = |k| := by
            rw [show 2 * σ * L = Real.log |k| from by dsimp [σ]; field_simp [hL.ne'],
              Real.exp_log (by linarith)]
          calc Real.exp (σ * (t + L))
              = Real.exp (2 * σ * L) * Real.exp (σ * (t - L)) := by
                rw [← Real.exp_add]; congr 1; ring
            _ = |k| * Real.exp (σ * (t - L)) := by rw [hexp2]
        rw [hexp_L]
        by_cases hk_pos : 0 < k
        · have hτ0 : τ = 0 := by simp [τ, hk_pos]
          rw [hτ0, abs_of_pos hk_pos]
          simp
        · have hk_neg : k < 0 := by
            have hk_ne : k ≠ 0 := by intro h0; rw [h0, abs_zero] at hk_gt; linarith
            exact lt_of_le_of_ne (le_of_not_gt hk_pos) hk_ne
          have hτpi : τ = Real.pi / (2 * L) := by simp [τ, hk_pos]
          rw [hτpi, abs_of_neg hk_neg]
          have harg1 : (Real.pi / (2 * L)) * (t + L) = (Real.pi / (2 * L)) * t + Real.pi / 2 := by
            field_simp [hL.ne']
          have harg2 : (Real.pi / (2 * L)) * (t - L) = (Real.pi / (2 * L)) * t - Real.pi / 2 := by
            field_simp [hL.ne']
          rw [harg1, harg2, Real.cos_add_pi_div_two, Real.cos_sub_pi_div_two]
          ring
    intro hstab
    obtain ⟨C, γ, hC, hγ, hdec⟩ := hstab.classical_decay hsol
    have hpos0 : 0 < ‖classicalBastinCoronTrajectory hsol 0‖ := by
      by_contra! hle
      have hz : classicalBastinCoronTrajectory hsol 0 = 0 := norm_le_zero_iff.mp hle
      have hcont2 : ContinuousOn (δNeg 0) (Set.Icc 0 L) :=
        hsol.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hx ↦ ⟨le_rfl, hx⟩
      have hae2 : δNeg 0 =ᵐ[volume.restrict (Set.Ioo 0 L)] 0 := by
        have h1 := coeFn_toBastinCoronState_snd (δPos 0) (δNeg 0)
          (hsol.memLp_fst le_rfl) (hsol.memLp_snd le_rfl)
        have htraj : classicalBastinCoronTrajectory hsol 0 =
            toBastinCoronState (δPos 0) (δNeg 0) (hsol.memLp_fst le_rfl) (hsol.memLp_snd le_rfl) :=
          classicalBastinCoronTrajectory_of_nonneg hsol le_rfl _ _
        rw [← htraj, hz, WithLp.ofLp_zero, Prod.snd_zero] at h1
        rw [restrict_Ioo_eq_Ioc'' L]
        filter_upwards [h1, Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioc 0 L))] with y hy1 hy2
        exact hy1.symm.trans hy2
      have heq2 : Set.EqOn (δNeg 0) 0 (Set.Icc 0 L) :=
        (eqOn_Ioo_zero_of_ae_eq (hcont2.mono Set.Ioo_subset_Icc_self) hae2).of_subset_closure
          hcont2 continuousOn_const Set.Ioo_subset_Icc_self (by rw [closure_Ioo hL.ne])
      have h0 : δNeg 0 0 = 0 := heq2 ⟨le_rfl, hL.le⟩
      dsimp [δNeg] at h0; simp at h0
    have hperiod : ∀ n : ℕ,
        ‖classicalBastinCoronTrajectory hsol 0‖ ≤
          ‖classicalBastinCoronTrajectory hsol (4 * L * (n : ℝ))‖ := by
      intro n
      set tn : ℝ := 4 * L * (n : ℝ)
      have htn : 0 ≤ tn := by positivity
      have hcos_pos : ∀ y : ℝ, Real.cos (τ * (tn - y)) = Real.cos (τ * (0 - y)) := by
        intro y
        by_cases hk_pos : 0 < k
        · simp [τ, hk_pos]
        · have hτpi : τ = Real.pi / (2 * L) := by simp [τ, hk_pos]
          rw [hτpi]
          have harg : (Real.pi / (2 * L)) * (tn - y) =
              (Real.pi / (2 * L)) * (0 - y) + (n : ℝ) * (2 * Real.pi) := by
            dsimp [tn]; field_simp [hL.ne']; ring
          rw [harg, Real.cos_add_nat_mul_two_pi]
      have hcos_neg : ∀ y : ℝ, Real.cos (τ * (tn + y)) = Real.cos (τ * (0 + y)) := by
        intro y
        by_cases hk_pos : 0 < k
        · simp [τ, hk_pos]
        · have hτpi : τ = Real.pi / (2 * L) := by simp [τ, hk_pos]
          rw [hτpi]
          have harg : (Real.pi / (2 * L)) * (tn + y) =
              (Real.pi / (2 * L)) * (0 + y) + (n : ℝ) * (2 * Real.pi) := by
            dsimp [tn]; field_simp [hL.ne']; ring
          rw [harg, Real.cos_add_nat_mul_two_pi]
      let x0 := toBastinCoronState (δPos 0) (δNeg 0) (hsol.memLp_fst le_rfl) (hsol.memLp_snd le_rfl)
      let xtn := toBastinCoronState (δPos tn) (δNeg tn) (hsol.memLp_fst htn) (hsol.memLp_snd htn)
      have hscale : classicalBastinCoronTrajectory hsol tn =
          Real.exp (σ * tn) • classicalBastinCoronTrajectory hsol 0 := by
        rw [classicalBastinCoronTrajectory_of_nonneg hsol htn (hsol.memLp_fst htn)
          (hsol.memLp_snd htn),
          classicalBastinCoronTrajectory_of_nonneg hsol le_rfl (hsol.memLp_fst le_rfl)
            (hsol.memLp_snd le_rfl)]
        change xtn = Real.exp (σ * tn) • x0
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · apply Lp.ext
          filter_upwards [coeFn_toBastinCoronState_fst (δPos tn) (δNeg tn)
                (hsol.memLp_fst htn) (hsol.memLp_snd htn),
              Lp.coeFn_smul (Real.exp (σ * tn)) x0.ofLp.1,
              coeFn_toBastinCoronState_fst (δPos 0) (δNeg 0)
                (hsol.memLp_fst le_rfl) (hsol.memLp_snd le_rfl)] with y h1 h2 h3
          rw [h1, WithLp.ofLp_smul]
          dsimp only [Prod.smul_def]
          rw [h2, Pi.smul_apply, smul_eq_mul, h3]
          dsimp [δPos]; rw [hcos_pos y]
          have hexp : Real.exp (σ * (tn - y)) = Real.exp (σ * tn) * Real.exp (σ * (0 - y)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
        · apply Lp.ext
          filter_upwards [coeFn_toBastinCoronState_snd (δPos tn) (δNeg tn)
                (hsol.memLp_fst htn) (hsol.memLp_snd htn),
              Lp.coeFn_smul (Real.exp (σ * tn)) x0.ofLp.2,
              coeFn_toBastinCoronState_snd (δPos 0) (δNeg 0)
                (hsol.memLp_fst le_rfl) (hsol.memLp_snd le_rfl)] with y h1 h2 h3
          rw [h1, WithLp.ofLp_smul]
          dsimp only [Prod.smul_def]
          rw [h2, Pi.smul_apply, smul_eq_mul, h3]
          dsimp [δNeg]; rw [hcos_neg y]
          have hexp : Real.exp (σ * (tn + y)) = Real.exp (σ * tn) * Real.exp (σ * (0 + y)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hσ_pos.le htn))
    have hlim : Tendsto
        (fun n : ℕ ↦
          C * Real.exp (-γ * (4 * L * (n : ℝ))) * ‖classicalBastinCoronTrajectory hsol 0‖)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ -γ * (4 * L * (n : ℝ))) atTop atBot := by
        have hlin : Tendsto (fun n : ℕ ↦ (-γ * (4 * L)) * (n : ℝ)) atTop atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by nlinarith) tendsto_natCast_atTop_atTop
        simpa [mul_assoc] using hlin
      have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-γ * (4 * L * (n : ℝ)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp h1
      simpa using (tendsto_const_nhds.mul h2).mul_const ‖classicalBastinCoronTrajectory hsol 0‖
    obtain ⟨n, hn⟩ := (hlim.eventually (Iio_mem_nhds hpos0)).exists
    have h1 := hperiod n
    have h2 := hdec (4 * L * (n : ℝ)) (by positivity)
    linarith

/-- **Joukowsky real-mode instability for $k < -1$**: when $\mathcal{M} > 0$, $k < -1$, and
$\frac{k - 1}{k + 1} < 2\mathcal{M} L$, Joukowsky's parameterization
$s = \frac{1}{2}(R + \mathcal{M}^2 / R)$, $\mu = \frac{1}{2}(R - \mathcal{M}^2 / R)$ for
$R \in (\mathcal{M}, -k\mathcal{M})$ produces an explicit real exponentially growing eigenmode
with growth rate $s > \mathcal{M} > 0$. -/
theorem bastinCoron_joukowsky_real_unstable {L M k : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hk : k < -1) (hML : (k - 1) / (k + 1) < 2 * M * L) :
    ¬ IsExponentiallyStableBastinCoron hL M k := by
  have hk_neg : k < 0 := by linarith
  have hkp1_neg : k + 1 < 0 := by linarith
  have hkm1_neg : k - 1 < 0 := by linarith
  have hright_gt : M < -k * M := by nlinarith
  let q : ℝ → ℝ := fun R ↦ Real.exp ((R - M ^ 2 / R) * L) - (M + k * R) / (R + k * M)
  have hq_cont : ContinuousOn q (Ioo M (-k * M)) := by
    intro R hR
    dsimp [q]
    have hR_pos : 0 < R := lt_trans hM hR.1
    have hden_neg : R + k * M < 0 := by linarith [hR.2]
    have h1 : ContinuousAt (fun r : ℝ ↦ Real.exp ((r - M ^ 2 / r) * L)) R :=
      Real.continuous_exp.continuousAt.comp
        ((continuousAt_id.sub (continuousAt_const.div continuousAt_id hR_pos.ne')).mul
          continuousAt_const)
    have h2 : ContinuousAt (fun r : ℝ ↦ (M + k * r) / (r + k * M)) R :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
        (continuousAt_id.add continuousAt_const) hden_neg.ne
    exact (h1.sub h2).continuousWithinAt
  have hq_lim_right : Tendsto q (𝓝[<] (-k * M)) atBot := by
    have hnum_neg : M + k * (-k * M) < 0 := by nlinarith
    have hden_tendsto : Tendsto (fun R : ℝ ↦ R + k * M) (𝓝[<] (-k * M)) (𝓝[<] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun R : ℝ ↦ R + k * M) (-k * M) :=
          continuousAt_id.add continuousAt_const
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with R hR
        change R + k * M < 0
        have : R < -k * M := hR
        linarith
    have hinv_tendsto : Tendsto (fun R : ℝ ↦ (R + k * M)⁻¹) (𝓝[<] (-k * M)) atBot :=
      tendsto_inv_nhdsLT_zero.comp hden_tendsto
    have hnum_tendsto : Tendsto (fun R : ℝ ↦ M + k * R) (𝓝[<] (-k * M)) (𝓝 (M + k * (-k * M))) := by
      have hc : ContinuousAt (fun R : ℝ ↦ M + k * R) (-k * M) :=
        continuousAt_const.add (continuousAt_const.mul continuousAt_id)
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hdiv_tendsto : Tendsto (fun R : ℝ ↦ (M + k * R) / (R + k * M)) (𝓝[<] (-k * M)) atTop := by
      simp_rw [div_eq_mul_inv]
      exact Tendsto.neg_mul_atBot hnum_neg hnum_tendsto hinv_tendsto
    have hexp_tendsto : Tendsto (fun R : ℝ ↦ Real.exp ((R - M ^ 2 / R) * L))
        (𝓝[<] (-k * M)) (𝓝 (Real.exp ((-k * M - M ^ 2 / (-k * M)) * L))) := by
      have hne_rk : -k * M ≠ 0 := by nlinarith
      have hc : ContinuousAt (fun R : ℝ ↦ Real.exp ((R - M ^ 2 / R) * L)) (-k * M) :=
        Real.continuous_exp.continuousAt.comp
          ((continuousAt_id.sub (continuousAt_const.div continuousAt_id hne_rk)).mul
            continuousAt_const)
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa [q, sub_eq_add_neg] using
      hexp_tendsto.add_atBot (Filter.tendsto_neg_atTop_atBot.comp hdiv_tendsto)
  have hq_deriv_M : HasDerivAt (fun R : ℝ ↦ Real.exp ((R - M ^ 2 / R) * L) -
      (M + k * R) / (R + k * M)) (2 * L - (k - 1) / (M * (k + 1))) M := by
    have h1 : HasDerivAt (fun R : ℝ ↦ Real.exp ((R - M ^ 2 / R) * L)) (2 * L) M := by
      have hi : HasDerivAt (fun R : ℝ ↦ (R - M ^ 2 / R) * L) (2 * L) M := by
        have hdiv := (hasDerivAt_id M).inv hM.ne'
        have hm2 := (hdiv.const_mul (M ^ 2)).congr_deriv (by dsimp)
        exact (((hasDerivAt_id M).sub hm2).mul_const L).congr_deriv (by
          field_simp [hM.ne']; norm_num)
      have he := hi.exp
      have hexp0 : Real.exp ((M - M ^ 2 / M) * L) = 1 := by
        have : M - M ^ 2 / M = 0 := by field_simp [hM.ne']; ring
        rw [this, zero_mul, Real.exp_zero]
      rw [hexp0, one_mul] at he
      exact he
    have h2 : HasDerivAt (fun R : ℝ ↦ (M + k * R) / (R + k * M))
        ((k - 1) / (M * (k + 1))) M := by
      have hnum : HasDerivAt (fun R : ℝ ↦ M + k * R) k M := by
        simpa using ((hasDerivAt_id M).const_mul k).const_add M
      have hden : HasDerivAt (fun R : ℝ ↦ R + k * M) 1 M := by
        simpa using (hasDerivAt_id M).add_const (k * M)
      have hden_ne : M + k * M ≠ 0 := by
        have : M + k * M = M * (k + 1) := by ring
        rw [this]; exact mul_ne_zero hM.ne' hkp1_neg.ne
      have h1pk_ne : 1 + k ≠ 0 := by linarith
      exact (hnum.div hden hden_ne).congr_deriv (by
        field_simp [hM.ne', hkp1_neg.ne, h1pk_ne]; ring)
    exact h1.sub h2
  have hderiv_pos : 0 < 2 * L - (k - 1) / (M * (k + 1)) := by
    have h1 : (k - 1) / (M * (k + 1)) < 2 * L := by
      rw [mul_comm M (k + 1), ← div_div, div_lt_iff₀ hM]
      linarith
    linarith
  have hq_M_zero : Real.exp ((M - M ^ 2 / M) * L) - (M + k * M) / (M + k * M) = 0 := by
    have h1 : M - M ^ 2 / M = 0 := by field_simp [hM.ne']; ring
    have hden_ne : M + k * M ≠ 0 := by
      have : M + k * M = M * (k + 1) := by ring
      rw [this]; exact mul_ne_zero hM.ne' hkp1_neg.ne
    rw [h1, zero_mul, Real.exp_zero, div_self hden_ne, sub_self]
  have hev_pos : ∀ᶠ R in 𝓝[>] M, 0 < q R := by
    have hlim_slope : Tendsto (slope (fun R : ℝ ↦ Real.exp ((R - M ^ 2 / R) * L) -
        (M + k * R) / (R + k * M)) M) (𝓝[>] M) (𝓝 (2 * L - (k - 1) / (M * (k + 1)))) :=
      hq_deriv_M.tendsto_slope.mono_left (nhdsWithin_mono M fun _ hx ↦ ne_of_gt hx)
    have hev_s := hlim_slope.eventually (Ioi_mem_nhds hderiv_pos)
    filter_upwards [self_mem_nhdsWithin, hev_s] with R hR hs
    rw [slope_def_field, hq_M_zero, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hR)] at hs
    exact hs
  obtain ⟨R₁, hR₁_mem, hqR₁⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hright_gt) hev_pos).exists
  have hev_neg : ∀ᶠ R in 𝓝[<] (-k * M), q R < 0 :=
    hq_lim_right.eventually (Filter.eventually_lt_atBot 0)
  obtain ⟨R₂, hR₂_mem, hqR₂⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hR₁_mem.2) hev_neg).exists
  have hR₁_lt_R₂ : R₁ < R₂ := hR₂_mem.1
  have hsub_Icc : Icc R₁ R₂ ⊆ Ioo M (-k * M) := fun r hr ↦
    ⟨lt_of_lt_of_le hR₁_mem.1 hr.1, lt_of_le_of_lt hr.2 hR₂_mem.2⟩
  obtain ⟨R, hR_mem, hqR⟩ := intermediate_value_Icc' hR₁_lt_R₂.le
    (hq_cont.mono hsub_Icc) ⟨hqR₂.le, hqR₁.le⟩
  have hR_Ioo : R ∈ Ioo M (-k * M) := hsub_Icc hR_mem
  have hR_pos : 0 < R := lt_trans hM hR_Ioo.1
  have hden_ne : R + k * M ≠ 0 := (by linarith [hR_Ioo.2] : R + k * M < 0).ne
  let s : ℝ := (R + M ^ 2 / R) / 2
  let μ : ℝ := (R - M ^ 2 / R) / 2
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs2_sub_μ2 : s ^ 2 - μ ^ 2 = M ^ 2 := by
    dsimp [s, μ]; field_simp [hR_pos.ne']; ring
  have hspμ : s + μ = R := by dsimp [s, μ]; ring
  have hsmμ : s - μ = M ^ 2 / R := by dsimp [s, μ]; ring
  let c₁ : ℝ := s + μ + k * M
  let c₂ : ℝ := -(s - μ + k * M)
  let f : ℝ → ℝ := fun x ↦ c₁ * (s - μ) * Real.exp (μ * x) + c₂ * (s + μ) * Real.exp (-μ * x)
  let g : ℝ → ℝ := fun x ↦ -c₁ * M * Real.exp (μ * x) - c₂ * M * Real.exp (-μ * x)
  let δPos : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (s * t) * f x
  let δNeg : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (s * t) * g x
  have hbcL_fg : g L = f L := by
    have hexp_eq : Real.exp (2 * μ * L) = (M + k * R) / (R + k * M) := by
      have : 2 * μ * L = (R - M ^ 2 / R) * L := by dsimp [μ]; ring
      rw [this]; linarith [show q R = 0 from hqR]
    have hexp_mul : Real.exp (μ * L) * Real.exp (-μ * L) = 1 := by rw [← Real.exp_add]; simp
    have hexp_sq : Real.exp (μ * L) * Real.exp (μ * L) = Real.exp (2 * μ * L) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : (R + k * M) * Real.exp (2 * μ * L) = M + k * R := by
      simpa [mul_comm] using (eq_div_iff hden_ne).mp hexp_eq
    have hscaled : (g L - f L) * Real.exp (μ * L) =
        -(M * (R + M) / R) * ((R + k * M) * Real.exp (2 * μ * L) - (M + k * R)) := by
      calc (g L - f L) * Real.exp (μ * L)
          = -(M * (R + M) / R) * ((R + k * M) * (Real.exp (μ * L) * Real.exp (μ * L)) -
              (M + k * R) * (Real.exp (μ * L) * Real.exp (-μ * L))) := by
            dsimp [f, g, c₁, c₂]; rw [hspμ, hsmμ]; field_simp [hR_pos.ne']; ring
        _ = -(M * (R + M) / R) * ((R + k * M) * Real.exp (2 * μ * L) - (M + k * R)) := by
            rw [hexp_sq, hexp_mul, mul_one]
    rw [h1, sub_self, mul_zero] at hscaled
    exact sub_eq_zero.mp ((mul_eq_zero.mp hscaled).resolve_right (Real.exp_pos _).ne')
  have hsol : IsClassicalBastinCoronSol L M k δPos δNeg := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [δPos, f]; fun_prop
    · dsimp [δNeg, g]; fun_prop
    · intro t _ x hx
      refine ⟨?_, ?_⟩
      · have hdt : HasDerivAt (fun τ ↦ δPos τ x) (s * Real.exp (s * t) * f x) t := by
          simpa using (((hasDerivAt_id t).const_mul s).exp.mul_const (f x)).congr_deriv
            (by dsimp; ring)
        have hdx : HasDerivAt (fun y ↦ δPos t y)
            (Real.exp (s * t) * (c₁ * (s - μ) * (μ * Real.exp (μ * x)) +
              c₂ * (s + μ) * (-μ * Real.exp (-μ * x)))) x := by
          have h1 : HasDerivAt (fun y ↦ c₁ * (s - μ) * Real.exp (μ * y))
              (c₁ * (s - μ) * (μ * Real.exp (μ * x))) x :=
            (((hasDerivAt_id x).const_mul μ).exp.const_mul (c₁ * (s - μ))).congr_deriv
              (by dsimp; ring)
          have h2 : HasDerivAt (fun y ↦ c₂ * (s + μ) * Real.exp (-μ * y))
              (c₂ * (s + μ) * (-μ * Real.exp (-μ * x))) x :=
            (((hasDerivAt_id x).const_mul (-μ)).exp.const_mul (c₂ * (s + μ))).congr_deriv
              (by dsimp; ring)
          simpa [δPos, f, Pi.add_apply, Pi.mul_apply] using
            (h1.add h2).const_mul (Real.exp (s * t))
        rw [hdx.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx)]
        refine hdt.hasDerivWithinAt.congr_deriv ?_
        dsimp [f, g]
        calc s * Real.exp (s * t) *
              (c₁ * (s - μ) * Real.exp (μ * x) + c₂ * (s + μ) * Real.exp (-μ * x))
            = -(Real.exp (s * t) * (c₁ * (s - μ) * (μ * Real.exp (μ * x)) +
                c₂ * (s + μ) * (-μ * Real.exp (-μ * x)))) -
              M * (Real.exp (s * t) *
                (-c₁ * M * Real.exp (μ * x) - c₂ * M * Real.exp (-μ * x))) +
              (s ^ 2 - μ ^ 2 - M ^ 2) * Real.exp (s * t) *
                (c₁ * Real.exp (μ * x) + c₂ * Real.exp (-μ * x)) := by ring
          _ = -(Real.exp (s * t) * (c₁ * (s - μ) * (μ * Real.exp (μ * x)) +
                c₂ * (s + μ) * (-μ * Real.exp (-μ * x)))) -
              M * (Real.exp (s * t) *
                (-c₁ * M * Real.exp (μ * x) - c₂ * M * Real.exp (-μ * x))) := by
              rw [hs2_sub_μ2]; ring
      · have hdt : HasDerivAt (fun τ ↦ δNeg τ x) (s * Real.exp (s * t) * g x) t := by
          simpa using (((hasDerivAt_id t).const_mul s).exp.mul_const (g x)).congr_deriv
            (by dsimp; ring)
        have hdx : HasDerivAt (fun y ↦ δNeg t y)
            (Real.exp (s * t) * (-c₁ * M * (μ * Real.exp (μ * x)) -
              c₂ * M * (-μ * Real.exp (-μ * x)))) x := by
          have h1 : HasDerivAt (fun y ↦ -c₁ * M * Real.exp (μ * y))
              (-c₁ * M * (μ * Real.exp (μ * x))) x :=
            (((hasDerivAt_id x).const_mul μ).exp.const_mul (-c₁ * M)).congr_deriv
              (by dsimp; ring)
          have h2 : HasDerivAt (fun y ↦ c₂ * M * Real.exp (-μ * y))
              (c₂ * M * (-μ * Real.exp (-μ * x))) x :=
            (((hasDerivAt_id x).const_mul (-μ)).exp.const_mul (c₂ * M)).congr_deriv
              (by dsimp; ring)
          simpa [δNeg, g, Pi.sub_apply, Pi.mul_apply] using
            (h1.sub h2).const_mul (Real.exp (s * t))
        rw [hdx.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx)]
        refine hdt.hasDerivWithinAt.congr_deriv ?_
        dsimp [f, g]; ring
    · intro t _
      refine ⟨?_, congrArg (Real.exp (s * t) * ·) hbcL_fg⟩
      dsimp [δPos, δNeg, f, g, c₁, c₂]
      rw [hspμ, hsmμ]
      simp only [mul_zero, Real.exp_zero, mul_one]
      field_simp [hR_pos.ne']; ring
  refine not_exponentiallyStable_of_nondecay_classical hL hsol
    (fun t ht ↦ trajectory_norm_exp_scale hL hs_pos.le hsol ht) (Or.inr ?_)
  have hval : δNeg 0 0 = -2 * M * μ := by
    dsimp [δNeg, g, c₁, c₂]
    simp only [mul_zero, Real.exp_zero, one_mul, mul_one]
    ring
  rw [hval]
  have hμ_pos : 0 < μ := by
    dsimp [μ]
    have : M ^ 2 / R < R := (div_lt_iff₀ hR_pos).mpr (by nlinarith [hR_Ioo.1])
    linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) hM.ne') hμ_pos.ne'

end HyperbolicBalance
end arxiv_2410_00671
end Papers
