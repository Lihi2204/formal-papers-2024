module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Fernandez, Matteo Tanzi,
   "Feedback-delay dependence of the stability of cluster periodic orbits in populations of
   degrade-and-fire oscillators with common activator", arXiv:2405.07752 (v1),
   https://arxiv.org/abs/2405.07752v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Papers.arxiv_2405_07752.GlobalExistence

/-!
# Finite-Dimensional Well-Posedness, Claim 2.1, and `(DOMAINFN)` (Section 2.2.1)

This module formalizes finite-dimensional well-posedness for Section 2.2.1 of Bastien Fernandez
and Matteo Tanzi, *Feedback-delay dependence of the stability of cluster periodic orbits in
populations of degrade-and-fire oscillators with common activator* (`arXiv:2405.07752v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07752.bwdLinearProfile`, `Papers.arxiv_2405_07752.bwdThreshold`,
  `Papers.arxiv_2405_07752.bwdLinearProfile_nonneg`: backward variation-of-constants profile
  `(BCKVC)` and threshold `A_{x⁰}(τ)`.
* `Papers.arxiv_2405_07752.finDimTrajX`, `Papers.arxiv_2405_07752.finDimTrajA`: canonical
  finite-dimensional trajectory determined by `(x₀, A₀)`.
* `Papers.arxiv_2405_07752.claim_finite_dim`,
  `Papers.arxiv_2405_07752.claim_finite_dim_of_domainFN`: Claim 2.1 (`CLAIMFINITEDIM`) on
  `[0, 2τ - min x⁰]` and its specialization under `(DOMAINFN)`.
* `Papers.arxiv_2405_07752.counterexample_claim_finite_dim_interval_tau`: genuine
  two-trajectory counterexample demonstrating that Claim 2.1 fails with Lipschitz constant `K`
  taken on `[0, τ]` instead of `[0, 2τ - min x⁰]`.

## Formalization Notes

* In Claim 2.1 (`arXiv:2405.07752v1`), `K` is defined as the Lipschitz constant of `(BCKVC)` on
  `[0, τ]`, whereas `A(t - τ)` for `t ∈ [min x⁰ - τ, 0)` evaluates `(BCKVC)` on
  `[τ, 2τ - min x⁰] ⊆ [0, 2τ - min x⁰]`; see `Papers/arxiv_2405_07752/README.md` (`## Formalization
  Notes`).
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral
open scoped Topology NNReal

private theorem meanConc_sub_const {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (c : ℝ) :
    meanConc (fun i ↦ v i - c) = meanConc v - c := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [meanConc_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; field_simp [hN']

private theorem meanConc_add_const {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (c : ℝ) :
    meanConc (fun i ↦ v i + c) = meanConc v + c := by
  simpa [sub_neg_eq_add] using meanConc_sub_const hN v (-c)

/-! ### Backward Variation-of-Constants Profile and Finite-Dimensional Well-Posedness -/

/-- Backward-time linear-decay activator profile `s ↦ ϕ_{m⁰ - ·}^s(A₀)` corresponding to
equation `(BCKVC)` with `m(-u) = m⁰ + u`. -/
noncomputable def bwdLinearProfile {N : ℕ} (β : ℝ) (x₀ : Fin N → ℝ) (A₀ : ℝ) (s : ℝ) : ℝ :=
  phiFlow β (fun u ↦ meanConc x₀ - u) s A₀

theorem bwdLinearProfile_def {N : ℕ} (β : ℝ) (x₀ : Fin N → ℝ) (A₀ : ℝ) (s : ℝ) :
    bwdLinearProfile β x₀ A₀ s = phiFlow β (fun u ↦ meanConc x₀ - u) s A₀ := by rfl

@[simp]
theorem bwdLinearProfile_zero {N : ℕ} (β : ℝ) (x₀ : Fin N → ℝ) (A₀ : ℝ) :
    bwdLinearProfile β x₀ A₀ 0 = A₀ := by simp [bwdLinearProfile]

theorem bwdLinearProfile_neg_eq {N : ℕ} (β : ℝ) (x₀ : Fin N → ℝ) (A₀ t : ℝ) :
    bwdLinearProfile β x₀ A₀ (-t) =
      (A₀ - ∫ s in (0 : ℝ)..t, Real.exp (-β * s) * (meanConc x₀ + s)) * Real.exp (β * t) := by
  rw [bwdLinearProfile, phiFlow_neg_eq_bwd]; simp [sub_neg_eq_add]

/-- Threshold `A_{x⁰}(τ) := ∫₀^τ e^{-β s} (m⁰ + s) ds` ensuring non-negativity of the backward
activator profile on `[-τ, 0]`. -/
noncomputable def bwdThreshold {N : ℕ} (β τ : ℝ) (x₀ : Fin N → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..τ, Real.exp (-β * s) * (meanConc x₀ + s)

theorem bwdThreshold_def {N : ℕ} (β τ : ℝ) (x₀ : Fin N → ℝ) :
    bwdThreshold β τ x₀ = ∫ s in (0 : ℝ)..τ, Real.exp (-β * s) * (meanConc x₀ + s) := by rfl

/-- If `0 ≤ τ`, `x₀ ≥ 0`, and `bwdThreshold β τ x₀ ≤ A₀`, then `bwdLinearProfile β x₀ A₀` is
non-negative on `[-τ, 0]`. -/
theorem bwdLinearProfile_nonneg {N : ℕ} {β τ A₀ : ℝ} {x₀ : Fin N → ℝ}
    (_hτ : 0 ≤ τ) (hx₀ : ∀ i, 0 ≤ x₀ i) (hA₀ : bwdThreshold β τ x₀ ≤ A₀) :
    ∀ s ∈ Icc (-τ) 0, 0 ≤ bwdLinearProfile β x₀ A₀ s := fun s hs ↦ by
  rw [show s = -(-s) by ring, bwdLinearProfile_neg_eq]
  refine mul_nonneg (sub_nonneg.mpr ?_) (Real.exp_nonneg _)
  let g := fun u : ℝ ↦ Real.exp (-β * u) * (meanConc x₀ + u)
  have hcont : Continuous g := (Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).mul (continuous_const.add continuous_id)
  have hsplit := integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) 0 (-s))
    (hcont.intervalIntegrable (μ := volume) (-s) τ)
  have htail : 0 ≤ ∫ u in (-s)..τ, g u := integral_nonneg (by linarith [hs.1]) fun u hu ↦
    mul_nonneg (Real.exp_nonneg _) (by linarith [meanConc_nonneg hx₀, hu.1, hs.2])
  rw [bwdThreshold_def, ← hsplit] at hA₀; linarith

/-- Canonical finite-dimensional repressor trajectory determined solely by `(x₀, A₀)` via
`bwdLinearProfile`. -/
noncomputable def finDimTrajX (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A₀ : ℝ) : ℝ → Fin N → ℝ :=
  dfTrajX R β ν τ x₀ (bwdLinearProfile β x₀ A₀)

theorem finDimTrajX_def (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A₀ : ℝ) :
    finDimTrajX R β ν τ x₀ A₀ = dfTrajX R β ν τ x₀ (bwdLinearProfile β x₀ A₀) := by rfl

/-- Canonical finite-dimensional activator trajectory determined solely by `(x₀, A₀)` via
`bwdLinearProfile`. -/
noncomputable def finDimTrajA (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A₀ : ℝ) : ℝ → ℝ :=
  dfTrajA R β ν τ x₀ (bwdLinearProfile β x₀ A₀)

theorem finDimTrajA_def (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A₀ : ℝ) :
    finDimTrajA R β ν τ x₀ A₀ = dfTrajA R β ν τ x₀ (bwdLinearProfile β x₀ A₀) := by rfl

private theorem traj_seg_repr {R β ν τ : ℝ} {N : ℕ} {x_init : Fin N → ℝ} {A_hist : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ} (htraj : IsDFTrajectory R β ν τ x_init A_hist x A)
    (hR : 0 < R) (hν : 0 ≤ ν) (i : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    (t ≤ firingSeq R ν τ (x_init i) A 0 ∧ x t i + t = firingSeq R ν τ (x_init i) A 0) ∨
      ∃ k : ℕ, firingSeq R ν τ (x_init i) A k < t ∧
        t ≤ firingSeq R ν τ (x_init i) A (k + 1) ∧
        x t i + t = firingSeq R ν τ (x_init i) A (k + 1) := by
  have hx₀ : 0 ≤ x_init i := by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i
  by_cases hle : t ≤ x_init i
  · left; have hxb := htraj.x_before_first i t ht hle
    exact ⟨by simpa using hle, by simp only [firingSeq_zero]; linarith⟩
  · classical
    push Not at hle; right
    have hex : ∃ m : ℕ, t ≤ firingSeq R ν τ (x_init i) A m :=
      (Tendsto.eventually_ge_atTop (tendsto_firingSeq_atTop hR hν hx₀ htraj.A_nonneg) t).exists
    have hm_pos : 0 < Nat.find hex := by
      by_contra h0; have hspec := Nat.find_spec hex
      rw [Nat.eq_zero_of_not_pos h0, firingSeq_zero] at hspec; linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hgt : firingSeq R ν τ (x_init i) A k < t := not_le.mp (Nat.find_min hex (by omega))
    have hle' : t ≤ firingSeq R ν τ (x_init i) A (k + 1) := by
      rw [← Nat.succ_eq_add_one, ← hk]; exact Nat.find_spec hex
    exact ⟨k, hgt, hle', by linarith [htraj.x_between_firings i k t hgt hle']⟩

private theorem traj_add_time_mono {R β ν τ : ℝ} {N : ℕ} {x_init : Fin N → ℝ} {A_hist : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ} (htraj : IsDFTrajectory R β ν τ x_init A_hist x A)
    (hR : 0 < R) (hν : 0 ≤ ν) (i : Fin N) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    x s i + s ≤ x T i + T := by
  have hx₀ : 0 ≤ x_init i := by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i
  have hmono := (firingSeq_strictMono hR hν hx₀ htraj.A_nonneg).monotone
  rcases traj_seg_repr htraj hR hν i hs with ⟨hs0, hEqS⟩ | ⟨k₁, _, _, hEqS⟩ <;>
    rcases traj_seg_repr htraj hR hν i (hs.trans hsT) with ⟨hT0, hEqT⟩ | ⟨k₂, _, _, hEqT⟩
  · linarith
  · linarith [hmono (Nat.zero_le (k₂ + 1))]
  · linarith [hmono (Nat.zero_le k₁)]
  · have hk : k₁ ≤ k₂ := by
      by_contra hlt; push Not at hlt; linarith [hmono (Nat.succ_le_of_lt hlt)]
    linarith [hmono (Nat.succ_le_succ hk)]

private theorem traj_no_firing_rel {R β ν τ : ℝ} {N : ℕ} {x_init : Fin N → ℝ} {A_hist : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ} (htraj : IsDFTrajectory R β ν τ x_init A_hist x A)
    (hR : 0 < R) (hν : 0 ≤ ν) (i : Fin N) {s T : ℝ} (hs : 0 ≤ s) (hsT : s < T)
    (hno : ∀ u ∈ Ioo s T, x u i ≠ 0) :
    (x s i ≠ 0 → x s i = x T i + (T - s)) ∧
      (x s i = 0 → R + ν * A (s - τ) = x T i + (T - s)) := by
  constructor
  · intro hxs; rcases traj_seg_repr htraj hR hν i hs with ⟨hs0, hEqS⟩ | ⟨k, hk_lt, hk_le, hEqS⟩
    · have hs_lt : s < firingSeq R ν τ (x_init i) A 0 :=
        lt_of_le_of_ne hs0 fun heq ↦ hxs (heq ▸ htraj.x_at_firingSeq hR hν i 0)
      have hTF : T ≤ firingSeq R ν τ (x_init i) A 0 := by
        by_contra hgt; exact hno _ ⟨hs_lt, not_le.mp hgt⟩ (htraj.x_at_firingSeq hR hν i 0)
      have hTX := htraj.x_before_first i T (hs.trans hsT.le) (by simpa using hTF)
      simp only [firingSeq_zero] at hEqS; linarith
    · have hs_lt : s < firingSeq R ν τ (x_init i) A (k + 1) :=
        lt_of_le_of_ne hk_le fun heq ↦ hxs (heq ▸ htraj.x_at_firingSeq hR hν i (k + 1))
      have hTF : T ≤ firingSeq R ν τ (x_init i) A (k + 1) := by
        by_contra hgt; exact hno _ ⟨hs_lt, not_le.mp hgt⟩ (htraj.x_at_firingSeq hR hν i (k + 1))
      linarith [htraj.x_between_firings i k T (hk_lt.trans hsT) hTF]
  · intro hxs0; obtain ⟨k, rfl⟩ := (htraj.x_eq_zero_iff_exists_firingSeq hR hν i hs).mp hxs0
    have hstep := firingSeq_step_ge_R hR.le hν
      (by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i) htraj.A_nonneg k
    have hTF : T ≤ firingSeq R ν τ (x_init i) A (k + 1) := by
      by_contra hgt
      exact hno _ ⟨by linarith, not_le.mp hgt⟩ (htraj.x_at_firingSeq hR hν i (k + 1))
    have hTX := htraj.x_between_firings i k T hsT hTF; rw [firingSeq_succ] at hTX; linarith

private theorem traj_A_evol_shift {R β ν τ : ℝ} {N : ℕ} {x_init : Fin N → ℝ} {A_hist : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ} (htraj : IsDFTrajectory R β ν τ x_init A_hist x A)
    {s₀ d : ℝ} (hs₀ : 0 ≤ s₀) (hd : 0 ≤ d) :
    A (s₀ + d) = phiFlow β (fun u ↦ meanConc (x (s₀ + u))) d (A s₀) := by
  have h1 := htraj.mean_integrable s₀ hs₀
  have h2 : IntervalIntegrable (fun s ↦ Real.exp (β * s) * meanConc (x s)) volume s₀ (s₀ + d) :=
    (htraj.mean_integrable (s₀ + d) (by linarith)).mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left hs₀)
  rw [htraj.evol_A (s₀ + d) (by linarith), phiFlow_add (A 0) h1 h2, ← htraj.evol_A s₀ hs₀]

private theorem traj_bwd_formula {R β ν τ : ℝ} {N : ℕ} {x_init : Fin N → ℝ} {A_hist : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ} (htraj : IsDFTrajectory R β ν τ x_init A_hist x A)
    {s₀ T : ℝ} (hs₀ : 0 ≤ s₀) (hsT : s₀ ≤ T) :
    A s₀ = (A T - ∫ v in (0 : ℝ)..(T - s₀), Real.exp (-β * v) * meanConc (x (T - v))) *
      Real.exp (β * (T - s₀)) := by
  let d := T - s₀
  have hAT : A T = (A s₀ + ∫ u in (0 : ℝ)..d, Real.exp (β * u) * meanConc (x (s₀ + u))) *
      Real.exp (-β * d) := by
    have h := traj_A_evol_shift htraj hs₀ (sub_nonneg.mpr hsT)
    rw [show s₀ + (T - s₀) = T by ring] at h; rw [h, phiFlow_def]
  have hexp : Real.exp (-β * d) * Real.exp (β * d) = 1 := by rw [← Real.exp_add]; simp
  have hId : ∫ u in (0 : ℝ)..d, Real.exp (β * u) * meanConc (x (s₀ + u)) =
      (∫ v in (0 : ℝ)..d, Real.exp (-β * v) * meanConc (x (T - v))) * Real.exp (β * d) := by
    rw [← intervalIntegral.integral_mul_const]
    have hsub := integral_comp_sub_left
      (fun v ↦ Real.exp (-β * v) * meanConc (x (T - v)) * Real.exp (β * d)) d (a := 0) (b := d)
    simp only [sub_zero, sub_self] at hsub; rw [← hsub]; refine integral_congr fun u _ ↦ ?_
    have he1 : Real.exp (-β * (d - u)) * Real.exp (β * d) = Real.exp (β * u) := by
      rw [← Real.exp_add]; ring_nf
    rw [show T - (d - u) = s₀ + u by dsimp [d]; ring, ← he1]; ring
  change A s₀ = (A T - ∫ v in (0 : ℝ)..d, Real.exp (-β * v) * meanConc (x (T - v))) *
    Real.exp (β * d)
  rw [sub_mul, ← hId, hAT, mul_assoc, hexp, mul_one]; ring

private theorem traj_bwdLinearProfile_le {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    {x_init : Fin N → ℝ} {A_hist : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν τ x_init A_hist x A) (hR : 0 < R) (hν : 0 ≤ ν)
    {s₀ T : ℝ} (hs₀ : 0 ≤ s₀) (hsT : s₀ ≤ T) :
    bwdLinearProfile β (x T) (A T) (s₀ - T) ≤ A s₀ := by
  have hd : 0 ≤ T - s₀ := sub_nonneg.mpr hsT
  rw [show s₀ - T = -(T - s₀) by ring, bwdLinearProfile_neg_eq, traj_bwd_formula htraj hs₀ hsT]
  refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (Real.exp_nonneg _)
  have hint1 : IntervalIntegrable (fun v ↦ Real.exp (-β * v) * meanConc (x (T - v)))
      volume 0 (T - s₀) := by
    have hc := (htraj.mean_integrable T (hs₀.trans hsT)).mono_set (by
      rw [uIcc_of_le hsT, uIcc_of_le (hs₀.trans hsT)]; exact Icc_subset_Icc_left hs₀)
    have hcomp := (hc.comp_sub_left T).const_mul (Real.exp (-β * T))
    simp only [sub_self] at hcomp; refine hcomp.symm.congr fun v _ ↦ ?_
    have hexp : Real.exp (-β * T) * Real.exp (β * (T - v)) = Real.exp (-β * v) := by
      rw [← Real.exp_add]; ring_nf
    rw [← hexp]; ring
  have hint2 : IntervalIntegrable (fun v ↦ Real.exp (-β * v) * (meanConc (x T) + v))
      volume 0 (T - s₀) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.add continuous_id)).intervalIntegrable _ _
  refine integral_mono_on hd hint1 hint2 fun v hv ↦ mul_le_mul_of_nonneg_left ?_
    (Real.exp_nonneg _)
  rw [← meanConc_add_const hN, meanConc_def, meanConc_def,
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hN)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  linarith [traj_add_time_mono htraj hR hν i (s := T - v) (T := T)
    (by linarith [hv.2]) (by linarith [hv.1])]

private theorem traj_bwdLinearProfile_eq {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    {x_init : Fin N → ℝ} {A_hist : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν τ x_init A_hist x A) (hR : 0 < R) (hν : 0 ≤ ν)
    {s₀ T : ℝ} (hs₀ : 0 ≤ s₀) (hsT : s₀ ≤ T) (hno : ∀ j, ∀ u ∈ Ioo s₀ T, x u j ≠ 0) :
    A s₀ = bwdLinearProfile β (x T) (A T) (s₀ - T) := by
  rw [show s₀ - T = -(T - s₀) by ring, bwdLinearProfile_neg_eq, traj_bwd_formula htraj hs₀ hsT]
  congr 2; refine integral_congr_ae ?_
  have hae : ∀ᵐ v ∂volume, v ≠ T - s₀ :=
    ae_iff.mpr (by simp only [ne_eq, Decidable.not_not]; exact measure_singleton _)
  filter_upwards [hae] with v hv huv
  rw [uIoc_of_le (sub_nonneg.mpr hsT)] at huv
  have hmem : T - v ∈ Ioo s₀ T := ⟨by linarith [lt_of_le_of_ne huv.2 hv], by linarith [huv.1]⟩
  have hx_eq : x (T - v) = fun i ↦ x T i + v := funext fun i ↦ by
    have hrel := (traj_no_firing_rel htraj hR hν i (by linarith [hmem.1]) hmem.2
      (fun u hu ↦ hno i u ⟨hmem.1.trans hu.1, hu.2⟩)).1 (hno i _ hmem)
    linarith
  rw [hx_eq, meanConc_add_const hN]

private theorem traj_exists_last_firing {R β ν τ : ℝ} {N : ℕ}
    {x_init : Fin N → ℝ} {A_hist : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν τ x_init A_hist x A) (hR : 0 < R) (hν : 0 ≤ ν)
    {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (hex : ∃ i : Fin N, ∃ t ∈ Ico a b, x t i = 0) :
    ∃ tstar ∈ Ico a b, (∃ j : Fin N, x tstar j = 0) ∧
      (∀ j : Fin N, ∀ u ∈ Ioo tstar b, x u j ≠ 0) := by
  classical
  let K := Nat.floor (b / R) + 1
  let S := ((Finset.univ ×ˢ Finset.range K).image
    (fun p : Fin N × ℕ ↦ firingSeq R ν τ (x_init p.1) A p.2)).filter (fun t ↦ a ≤ t ∧ t < b)
  have hmem_iff : ∀ t, t ∈ S ↔ t ∈ Ico a b ∧ ∃ j : Fin N, x t j = 0 := fun t ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      Finset.mem_range, true_and, Prod.exists, mem_Ico]
    constructor
    · rintro ⟨⟨j, k, _, rfl⟩, ht1, ht2⟩; exact ⟨⟨ht1, ht2⟩, j, htraj.x_at_firingSeq hR hν j k⟩
    · rintro ⟨⟨ht1, ht2⟩, j, hzero⟩
      obtain ⟨k, rfl⟩ := (htraj.x_eq_zero_iff_exists_firingSeq hR hν j (ha.trans ht1)).mp hzero
      have hx₀ : 0 ≤ x_init j := by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl j
      have hkR : (k : ℝ) * R < b := by
        linarith [firingSeq_ge_add_mul_R hR.le hν hx₀ htraj.A_nonneg k]
      have hk_lt : k < K := by
        have h1 : (k : ℝ) < b / R := (lt_div_iff₀ hR).mpr hkR
        have h2 : (b / R) < (K : ℝ) := by dsimp [K]; push_cast; exact Nat.lt_floor_add_one (b / R)
        exact_mod_cast h1.trans h2
      exact ⟨⟨j, k, hk_lt, rfl⟩, ht1, ht2⟩
  obtain ⟨i₀, t₀, ht₀_mem, ht₀_zero⟩ := hex
  have hS_ne : S.Nonempty := ⟨t₀, (hmem_iff t₀).mpr ⟨ht₀_mem, i₀, ht₀_zero⟩⟩
  let tstar := S.max' hS_ne
  obtain ⟨ht_ico, hj_zero⟩ := (hmem_iff tstar).mp (Finset.max'_mem S hS_ne)
  refine ⟨tstar, ht_ico, hj_zero, fun j u hu hzero ↦ ?_⟩
  have hu_mem : u ∈ S := (hmem_iff u).mpr ⟨⟨ht_ico.1.trans hu.1.le, hu.2⟩, j, hzero⟩
  linarith [Finset.le_max' S u hu_mem, hu.1]

private theorem claim_finite_dim_of_no_firing {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hτR : τ < R)
    {x_init x₀ : Fin N → ℝ} {A_hist A_past : ℝ → ℝ} {x_past : ℝ → Fin N → ℝ} {A₀ : ℝ}
    (htraj : IsDFTrajectory R β ν τ x_init A_hist x_past A_past)
    (hx₀_eq : x_past (2 * τ) = x₀) (hA₀_eq : A_past (2 * τ) = A₀)
    (hno_fn : minConc hN x₀ < τ →
      ∀ i, ∀ t ∈ Ico (2 * τ + minConc hN x₀ - τ) (2 * τ), x_past t i ≠ 0) :
    (minConc hN x₀ < τ →
      (∀ i, ∀ t ∈ Ico (2 * τ + minConc hN x₀ - τ) (2 * τ), x_past t i ≠ 0) ∧
      (∀ i, x₀ i < τ → A_past (2 * τ + x₀ i - τ) = bwdLinearProfile β x₀ A₀ (x₀ i - τ))) ∧
    (∀ t, 0 ≤ t → x_past (t + 2 * τ) = finDimTrajX R β ν τ x₀ A₀ t ∧
      A_past (t + 2 * τ) = finDimTrajA R β ν τ x₀ A₀ t ∧
      (∀ i, 0 ≤ finDimTrajX R β ν τ x₀ A₀ t i) ∧ 0 ≤ finDimTrajA R β ν τ x₀ A₀ t) := by
  have hx₀_nn : ∀ i, 0 ≤ x₀ i := fun i ↦ hx₀_eq ▸ htraj.x_nonneg (2 * τ) (by linarith) i
  have hpart1 : minConc hN x₀ < τ →
      (∀ i, ∀ t ∈ Ico (2 * τ + minConc hN x₀ - τ) (2 * τ), x_past t i ≠ 0) ∧
      (∀ i, x₀ i < τ → A_past (2 * τ + x₀ i - τ) = bwdLinearProfile β x₀ A₀ (x₀ i - τ)) := by
    intro hlt; have hno := hno_fn hlt; refine ⟨hno, fun i hxi ↦ ?_⟩
    have hmin_i := minConc_le hN x₀ i; have hmin_nn := (le_minConc_iff hN).mpr hx₀_nn
    have heq := traj_bwdLinearProfile_eq hN htraj hR hν (s₀ := 2 * τ + x₀ i - τ) (T := 2 * τ)
      (by linarith) (by linarith) (fun j u hu ↦ hno j u ⟨by linarith [hu.1], hu.2⟩)
    rw [hx₀_eq, hA₀_eq] at heq
    simpa [show 2 * τ + x₀ i - τ - 2 * τ = x₀ i - τ by ring] using heq
  refine ⟨hpart1, fun t ht ↦ ?_⟩
  have hsh : IsDFTrajectory R β ν τ x₀ (fun s ↦ A_past (s + 2 * τ))
      (fun u ↦ x_past (u + 2 * τ)) (fun s ↦ A_past (s + 2 * τ)) := by
    simpa [hx₀_eq] using htraj.shift hR hν hτ (t₀ := 2 * τ) (by linarith)
  obtain ⟨hx_sh, hA_sh⟩ := hsh.eq_dfTraj hN hR hν hτ
  have hA1_nn : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_past (s + 2 * τ) := fun s hs ↦
    htraj.A_nonneg (s + 2 * τ) (by linarith [hs.1])
  have h0_eq : A_past (0 + 2 * τ) = bwdLinearProfile β x₀ A₀ 0 := by simp [hA₀_eq]
  have hlt_eq : ∀ i, x₀ i < τ →
      A_past (x₀ i - τ + 2 * τ) = bwdLinearProfile β x₀ A₀ (x₀ i - τ) := fun i hxi ↦ by
    simpa [show x₀ i - τ + 2 * τ = 2 * τ + x₀ i - τ by ring] using
      (hpart1 ((minConc_le hN x₀ i).trans_lt hxi)).2 i hxi
  obtain ⟨hcong_x, hcong_A⟩ := dfTraj_congr_of_lt_tau (β := β) hN hR hν hτ hτR hx₀_nn hA1_nn
    h0_eq hlt_eq
  have hx_t := (hx_sh t ht).trans (hcong_x t ht)
  have hA_t := (hA_sh t (by linarith)).trans (hcong_A t ht)
  exact ⟨hx_t, hA_t,
    fun i ↦ by rw [finDimTrajX_def, ← hx_t]; exact htraj.x_nonneg _ (by linarith) i,
    by rw [finDimTrajA_def, ← hA_t]; exact htraj.A_nonneg _ (by linarith)⟩

/-- **Claim 2.1 (`CLAIMFINITEDIM`)**: Given any trajectory `(x_past, A_past)` evolving from
`t = -2τ` (represented on `[0, +∞)` with `x_past(2τ) = x₀` and `A_past(2τ) = A₀`), if either
`τ ≤ minConc hN x₀`, or `minConc hN x₀ < τ`, `bwdThreshold β τ x₀ ≤ A₀`, and
`maxConc hN x₀ < R + ν A₀ + (ν K + 1) minConc hN x₀ - (2 ν K + 1) τ` where `K` is a Lipschitz
constant of `s ↦ bwdLinearProfile β x₀ A₀ (-s)` on `[0, 2τ - minConc hN x₀]`, then no firing
occurs in `[2τ + minConc hN x₀ - τ, 2τ)` when `minConc hN x₀ < τ`, and the forward trajectory
`(x_past(t + 2τ), A_past(t + 2τ))` equals `(finDimTrajX, finDimTrajA)` and remains in
`(ℝ⁺)^{N+1}` for all `t ≥ 0`. -/
theorem claim_finite_dim {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hτR : τ < R)
    {x_init x₀ : Fin N → ℝ} {A_hist A_past : ℝ → ℝ} {x_past : ℝ → Fin N → ℝ} {A₀ : ℝ}
    (htraj : IsDFTrajectory R β ν τ x_init A_hist x_past A_past)
    (hx₀_eq : x_past (2 * τ) = x₀) (hA₀_eq : A_past (2 * τ) = A₀) {K : ℝ≥0}
    (hcond : τ ≤ minConc hN x₀ ∨
      (minConc hN x₀ < τ ∧ bwdThreshold β τ x₀ ≤ A₀ ∧
        LipschitzOnWith K (fun s ↦ bwdLinearProfile β x₀ A₀ (-s))
          (Icc 0 (2 * τ - minConc hN x₀)) ∧
        maxConc hN x₀ <
          R + ν * A₀ + (ν * (K : ℝ) + 1) * minConc hN x₀ - (2 * ν * (K : ℝ) + 1) * τ)) :
    (minConc hN x₀ < τ →
      (∀ i, ∀ t ∈ Ico (2 * τ + minConc hN x₀ - τ) (2 * τ), x_past t i ≠ 0) ∧
      (∀ i, x₀ i < τ → A_past (2 * τ + x₀ i - τ) = bwdLinearProfile β x₀ A₀ (x₀ i - τ))) ∧
    (∀ t, 0 ≤ t →
      x_past (t + 2 * τ) = finDimTrajX R β ν τ x₀ A₀ t ∧
      A_past (t + 2 * τ) = finDimTrajA R β ν τ x₀ A₀ t ∧
      (∀ i, 0 ≤ finDimTrajX R β ν τ x₀ A₀ t i) ∧
      0 ≤ finDimTrajA R β ν τ x₀ A₀ t) := by
  refine claim_finite_dim_of_no_firing hN hR hν hτ hτR htraj hx₀_eq hA₀_eq fun hlt ↦ ?_
  have hx₀_nn : ∀ i, 0 ≤ x₀ i := fun i ↦ hx₀_eq ▸ htraj.x_nonneg (2 * τ) (by linarith) i
  have hmin_nn : 0 ≤ minConc hN x₀ := (le_minConc_iff hN).mpr hx₀_nn
  rcases hcond with hge | ⟨_, _, hLip, hmax_lt⟩
  · linarith
  · by_contra hex; push Not at hex
    obtain ⟨tstar, ht_ico, ⟨j, hj0⟩, hlast⟩ :=
      traj_exists_last_firing htraj hR hν (by linarith) (by linarith) hex
    have hrel := (traj_no_firing_rel htraj hR hν j (by linarith [ht_ico.1]) ht_ico.2
      (hlast j)).2 hj0
    rw [hx₀_eq] at hrel; have hmax_j := le_maxConc hN x₀ j
    have hbwd := traj_bwdLinearProfile_le hN htraj hR hν
      (s₀ := tstar - τ) (T := 2 * τ) (by linarith [ht_ico.1]) (by linarith [ht_ico.2])
    rw [hx₀_eq, hA₀_eq] at hbwd; let d := 3 * τ - tstar
    have hd_mem : d ∈ Icc 0 (2 * τ - minConc hN x₀) :=
      ⟨by dsimp [d]; linarith [ht_ico.2], by dsimp [d]; linarith [ht_ico.1]⟩
    have hdist := hLip.dist_le_mul d hd_mem 0 ⟨le_rfl, by linarith⟩
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hd_mem.1, neg_zero,
      bwdLinearProfile_zero] at hdist
    have h1 : A₀ - (K : ℝ) * d ≤ bwdLinearProfile β x₀ A₀ (-d) := by
      linarith [(abs_le.mp hdist).1]
    have h2 : (K : ℝ) * d ≤ (K : ℝ) * (2 * τ - minConc hN x₀) :=
      mul_le_mul_of_nonneg_left hd_mem.2 K.coe_nonneg
    rw [show tstar - τ - 2 * τ = -d by dsimp [d]; ring] at hbwd
    have hνA := mul_le_mul_of_nonneg_left (show A₀ - (K : ℝ) * (2 * τ - minConc hN x₀) ≤
      A_past (tstar - τ) by linarith) hν
    linarith [ht_ico.1]

/-- Specialization of Claim 2.1 under the stronger Lipschitz-free condition `(DOMAINFN)`:
`maxConc hN x₀ + minConc hN x₀ < R - τ` and `bwdThreshold β τ x₀ ≤ A₀`
(or `τ ≤ minConc hN x₀`). -/
theorem claim_finite_dim_of_domainFN {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hτR : τ < R)
    {x_init x₀ : Fin N → ℝ} {A_hist A_past : ℝ → ℝ} {x_past : ℝ → Fin N → ℝ} {A₀ : ℝ}
    (htraj : IsDFTrajectory R β ν τ x_init A_hist x_past A_past)
    (hx₀_eq : x_past (2 * τ) = x₀) (hA₀_eq : A_past (2 * τ) = A₀)
    (hdom : τ ≤ minConc hN x₀ ∨
      (maxConc hN x₀ + minConc hN x₀ < R - τ ∧ bwdThreshold β τ x₀ ≤ A₀)) :
    (minConc hN x₀ < τ →
      (∀ i, ∀ t ∈ Ico (2 * τ + minConc hN x₀ - τ) (2 * τ), x_past t i ≠ 0) ∧
      (∀ i, x₀ i < τ → A_past (2 * τ + x₀ i - τ) = bwdLinearProfile β x₀ A₀ (x₀ i - τ))) ∧
    (∀ t, 0 ≤ t →
      x_past (t + 2 * τ) = finDimTrajX R β ν τ x₀ A₀ t ∧
      A_past (t + 2 * τ) = finDimTrajA R β ν τ x₀ A₀ t ∧
      (∀ i, 0 ≤ finDimTrajX R β ν τ x₀ A₀ t i) ∧
      0 ≤ finDimTrajA R β ν τ x₀ A₀ t) := by
  refine claim_finite_dim_of_no_firing hN hR hν hτ hτR htraj hx₀_eq hA₀_eq fun hlt ↦ ?_
  have hx₀_nn : ∀ i, 0 ≤ x₀ i := fun i ↦ hx₀_eq ▸ htraj.x_nonneg (2 * τ) (by linarith) i
  have hmin_nn : 0 ≤ minConc hN x₀ := (le_minConc_iff hN).mpr hx₀_nn
  rcases hdom with hge | ⟨hsum_lt, _⟩
  · linarith
  · by_contra hex; push Not at hex
    obtain ⟨tstar, ht_ico, ⟨j, hj0⟩, hlast⟩ :=
      traj_exists_last_firing htraj hR hν (by linarith) (by linarith) hex
    have hrel := (traj_no_firing_rel htraj hR hν j (by linarith [ht_ico.1]) ht_ico.2
      (hlast j)).2 hj0
    rw [hx₀_eq] at hrel; have hmax_j := le_maxConc hN x₀ j
    have hA_nn : 0 ≤ A_past (tstar - τ) := htraj.A_nonneg (tstar - τ) (by linarith [ht_ico.1])
    linarith [mul_nonneg hν hA_nn, ht_ico.1]

/-! ### Counterexample to Claim 2.1 with `[0, τ]` Lipschitz Constant -/

private theorem exp_quartic_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x ∧
      Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 16 := by
  refine ⟨by simpa [Finset.sum_range_succ, Nat.factorial] using
    Real.sum_le_exp_of_nonneg hx0 5, ?_⟩
  have h := Real.exp_bound' hx0 hx1 (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h ⊢; linarith [pow_nonneg hx0 4]

private theorem exp_inv_quartic_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 16)⁻¹ ≤ Real.exp (-x) ∧
      Real.exp (-x) ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24)⁻¹ := by
  have he := exp_quartic_bounds hx0 hx1
  have hden : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by positivity
  rw [Real.exp_neg]; exact ⟨inv_anti₀ (Real.exp_pos _) he.2, inv_anti₀ hden he.1⟩

private theorem phiFlow_bwd_cancel {β : ℝ} (c t A : ℝ) :
    phiFlow β (fun u ↦ c - u) (-t) (phiFlow β (fun u ↦ c + t - u) t A) = A := by
  have hc : Continuous (fun u ↦ Real.exp (β * u) * ((c + t) - u)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.sub continuous_id)
  have h := phiFlow_add (β := β) (m := fun u ↦ (c + t) - u) (t₁ := t) (t₂ := -t) A
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  rw [add_neg_cancel, phiFlow_zero] at h
  have heq : (fun s ↦ (c + t) - (t + s)) = fun u ↦ c - u := funext fun s ↦ by ring
  rw [heq] at h; exact h.symm

private theorem fin20_sum_two_special (f : Fin 20 → ℝ) (c0 c1 crest : ℝ)
    (h0 : f ⟨0, by decide⟩ = c0) (h1 : f ⟨1, by decide⟩ = c1)
    (hr : ∀ i : Fin 20, i.1 ≠ 0 → i.1 ≠ 1 → f i = crest) :
    ∑ i : Fin 20, f i = c0 + c1 + 18 * crest := by
  let i0 : Fin 20 := ⟨0, by decide⟩; let i1 : Fin 20 := ⟨1, by decide⟩
  let rest := Finset.univ.filter (fun j : Fin 20 ↦ j.1 ≠ 0 ∧ j.1 ≠ 1)
  have hi0_not : i0 ∉ insert i1 rest := by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or, i0, i1,
      rest, Fin.ext_iff]; omega
  have hi1_not : i1 ∉ rest := by simp [i1, rest]
  have hpart : (Finset.univ : Finset (Fin 20)) = insert i0 (insert i1 rest) := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
      true_iff, i0, i1, rest, Fin.ext_iff]; omega
  have hc : rest.card = 18 := by
    have hcard := Finset.card_univ (α := Fin 20)
    rw [hpart, Finset.card_insert_of_notMem hi0_not,
      Finset.card_insert_of_notMem hi1_not] at hcard
    simp only [Fintype.card_fin] at hcard; omega
  have hfilt : ∑ i ∈ rest, f i = 18 * crest := by
    have heq : ∀ i ∈ rest, f i = crest := fun i hi ↦ by
      simp only [rest, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hr i hi.1 hi.2
    rw [Finset.sum_congr rfl heq, Finset.sum_const, hc, nsmul_eq_mul]; norm_num
  rw [hpart, Finset.sum_insert hi0_not, Finset.sum_insert hi1_not, hfilt, h0, h1]; ring

private noncomputable def ceInit2 : Fin 20 → ℝ := fun i ↦
  if i.1 = 0 then 16 / 5 else if i.1 = 1 then 321 / 200 else 37 / 10

private noncomputable def ceX2 : ℝ → Fin 20 → ℝ :=
  dfTrajX 2 (1 / 5) (9 / 70) (8 / 5) ceInit2 (fun _ ↦ 1)

private noncomputable def ceA2 : ℝ → ℝ :=
  dfTrajA 2 (1 / 5) (9 / 70) (8 / 5) ceInit2 (fun _ ↦ 1)

private theorem ce2_traj :
    IsDFTrajectory 2 (1 / 5) (9 / 70) (8 / 5) ceInit2 (fun _ ↦ 1) ceX2 ceA2 :=
  isDFTrajectory_dfTraj (by decide) (by norm_num) (by norm_num) (by norm_num)
    (fun i ↦ by dsimp [ceInit2]; split_ifs <;> norm_num) (fun _ _ ↦ by norm_num)

private theorem ce2_in_box :
    (∀ t, 0 ≤ t → ∀ i, ceX2 t i ∈ Icc 0 (2 + (9 / 70) * (2 / (1 / 5 - 9 / 70)))) ∧
      (∀ s, -(8 / 5) ≤ s → ceA2 s ∈ Icc 0 (2 / (1 / 5 - 9 / 70))) :=
  dfTraj_in_box (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i ↦ by dsimp [ceInit2]; split_ifs <;> constructor <;> norm_num)
    (fun _ _ ↦ by constructor <;> norm_num)

private theorem ce2_mean_init : meanConc ceInit2 = 14281 / 4000 := by
  rw [meanConc_def, fin20_sum_two_special ceInit2 (16 / 5) (321 / 200) (37 / 10)
    (by simp [ceInit2]) (by simp [ceInit2]) (fun i hi0 hi1 ↦ by simp [ceInit2, hi0, hi1])]
  norm_num

private theorem ce2_A_on_first {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 321 / 200) :
    ceA2 t = phiFlow (1 / 5) (fun u ↦ (14281 / 4000 : ℝ) - u) t 1 := by
  rw [ce2_traj.evol_A t ht0, ce2_traj.init_A 0 ⟨by norm_num, le_rfl⟩, phiFlow_def, phiFlow_def]
  congr 2; refine integral_congr fun s hs ↦ ?_; rw [uIcc_of_le ht0] at hs
  have hxs : ceX2 s = fun i ↦ ceInit2 i - s := funext fun i ↦ by
    refine ce2_traj.x_before_first i s hs.1 ?_; dsimp [ceInit2]; split_ifs <;> linarith [hs.2]
  rw [hxs, meanConc_sub_const (by decide : 0 < 20), ce2_mean_init]

private theorem ce2_A_bounds :
    (1016 / 1000 ≤ ceA2 (1 / 200) ∧ ceA2 (1 / 200) ≤ 1018 / 1000) ∧
      (4465 / 1000 ≤ ceA2 (321 / 200) ∧ ceA2 (321 / 200) ≤ 4471 / 1000) := by
  have he_s0 := exp_inv_quartic_bounds (x := 1 / 1000) (by norm_num) (by norm_num)
  have he_ts := exp_inv_quartic_bounds (x := 321 / 1000) (by norm_num) (by norm_num)
  constructor
  · rw [ce2_A_on_first (by norm_num) (by norm_num), phiFlow_affine (by norm_num),
      show -(1 / 5 : ℝ) * (1 / 200) = -(1 / 1000 : ℝ) by norm_num]
    norm_num at he_s0; constructor <;> linarith
  · rw [ce2_A_on_first (by norm_num) le_rfl, phiFlow_affine (by norm_num),
      show -(1 / 5 : ℝ) * (321 / 200) = -(321 / 1000 : ℝ) by norm_num]
    norm_num at he_ts; constructor <;> linarith

private theorem ce2_x0_vals :
    ceX2 (16 / 5) ⟨0, by decide⟩ = 0 ∧
      ceX2 (16 / 5) ⟨1, by decide⟩ = (2 + (9 / 70) * ceA2 (1 / 200)) - 319 / 200 ∧
      (∀ i : Fin 20, i.1 ≠ 0 → i.1 ≠ 1 → ceX2 (16 / 5) i = 1 / 2) ∧
      535 / 1000 ≤ ceX2 (16 / 5) ⟨1, by decide⟩ ∧
      ceX2 (16 / 5) ⟨1, by decide⟩ ≤ 536 / 1000 := by
  have hAs0 := ce2_A_bounds.1
  have h0 : ceX2 (16 / 5) ⟨0, by decide⟩ = 0 := by
    have h := ce2_traj.x_before_first ⟨0, by decide⟩ (16 / 5) (by norm_num) (by simp [ceInit2])
    have h0' : ceInit2 ⟨0, by decide⟩ = 16 / 5 := by simp [ceInit2]
    linarith
  have hF0 : firingSeq 2 (9 / 70) (8 / 5) (ceInit2 ⟨1, by decide⟩) ceA2 0 = 321 / 200 := by
    simp [firingSeq_zero, ceInit2]
  have hF1 : firingSeq 2 (9 / 70) (8 / 5) (ceInit2 ⟨1, by decide⟩) ceA2 1 =
      321 / 200 + (2 + (9 / 70) * ceA2 (1 / 200)) := by
    rw [firingSeq_succ, hF0, show (321 / 200 : ℝ) - 8 / 5 = 1 / 200 by norm_num]; ring
  have h1 : ceX2 (16 / 5) ⟨1, by decide⟩ = (2 + (9 / 70) * ceA2 (1 / 200)) - 319 / 200 := by
    have h := ce2_traj.x_between_firings ⟨1, by decide⟩ 0 (16 / 5)
      (by rw [hF0]; norm_num) (by rw [hF1]; linarith [hAs0.1])
    rw [h, hF1]; ring
  have hr : ∀ i : Fin 20, i.1 ≠ 0 → i.1 ≠ 1 → ceX2 (16 / 5) i = 1 / 2 := fun i hi0 hi1 ↦ by
    have hxi : ceInit2 i = 37 / 10 := by dsimp [ceInit2]; simp [hi0, hi1]
    have h := ce2_traj.x_before_first i (16 / 5) (by norm_num) (by rw [hxi]; norm_num)
    rw [h, hxi]; norm_num
  exact ⟨h0, h1, hr, by linarith [hAs0.1], by linarith [hAs0.2]⟩

private theorem ce2_x0_stats :
    minConc (by decide : 0 < 20) (ceX2 (16 / 5)) = 0 ∧
      maxConc (by decide : 0 < 20) (ceX2 (16 / 5)) = ceX2 (16 / 5) ⟨1, by decide⟩ ∧
      476 / 1000 ≤ meanConc (ceX2 (16 / 5)) ∧ meanConc (ceX2 (16 / 5)) ≤ 477 / 1000 := by
  have hN : (0 : ℕ) < 20 := by decide
  obtain ⟨h0, _, hr, hb1, hb2⟩ := ce2_x0_vals
  have hmin : minConc hN (ceX2 (16 / 5)) = 0 :=
    le_antisymm ((minConc_le hN (ceX2 (16 / 5)) ⟨0, by decide⟩).trans h0.le)
      ((le_minConc_iff hN).mpr fun i ↦ ce2_traj.x_nonneg (16 / 5) (by norm_num) i)
  have hmax : maxConc hN (ceX2 (16 / 5)) = ceX2 (16 / 5) ⟨1, by decide⟩ := by
    refine le_antisymm ((maxConc_le_iff hN).mpr fun i ↦ ?_)
      (le_maxConc hN (ceX2 (16 / 5)) ⟨1, by decide⟩)
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by decide⟩ := Fin.ext hi0; rw [hi, h0]; linarith
    · by_cases hi1 : i.1 = 1
      · have hi : i = ⟨1, by decide⟩ := Fin.ext hi1; rw [hi]
      · rw [hr i hi0 hi1]; linarith
  have hm : meanConc (ceX2 (16 / 5)) = (ceX2 (16 / 5) ⟨1, by decide⟩ + 9) / 20 := by
    rw [meanConc_def, fin20_sum_two_special (ceX2 (16 / 5)) 0 (ceX2 (16 / 5) ⟨1, by decide⟩)
      (1 / 2) h0 rfl hr]; norm_num
  exact ⟨hmin, hmax, by rw [hm]; linarith, by rw [hm]; linarith⟩

private theorem ce2_A0_eq :
    ceA2 (16 / 5) = phiFlow (1 / 5) (fun u ↦ (meanConc (ceX2 (16 / 5)) + 319 / 200) - u)
      (319 / 200) (ceA2 (321 / 200)) := by
  have hno : ∀ j, ∀ u ∈ Ioo (321 / 200 : ℝ) (16 / 5), ceX2 u j ≠ 0 := fun j u hu ↦ by
    by_cases hj1 : j.1 = 1
    · have hj : j = ⟨1, by decide⟩ := Fin.ext hj1; subst hj
      have hF0 : firingSeq 2 (9 / 70) (8 / 5) (ceInit2 ⟨1, by decide⟩) ceA2 0 = 321 / 200 := by
        simp [firingSeq_zero, ceInit2]
      have hF1 : firingSeq 2 (9 / 70) (8 / 5) (ceInit2 ⟨1, by decide⟩) ceA2 1 =
          321 / 200 + (2 + (9 / 70) * ceA2 (1 / 200)) := by
        rw [firingSeq_succ, hF0, show (321 / 200 : ℝ) - 8 / 5 = 1 / 200 by norm_num]; ring
      have hxu := ce2_traj.x_between_firings ⟨1, by decide⟩ 0 u (hF0 ▸ hu.1)
        (by rw [hF1]; linarith [hu.2, ce2_A_bounds.1.1])
      rw [hxu, hF1]; linarith [hu.2, ce2_A_bounds.1.1]
    · have hle_in : (16 / 5 : ℝ) ≤ ceInit2 j := by
        dsimp [ceInit2]; by_cases h0 : j.1 = 0 <;> simp [h0, hj1]; norm_num
      have hxu := ce2_traj.x_before_first j u (by linarith [hu.1]) (hu.2.le.trans hle_in)
      rw [hxu]; linarith [hu.2]
  have h_sh := traj_A_evol_shift ce2_traj (s₀ := 321 / 200) (d := 319 / 200)
    (by norm_num) (by norm_num)
  rw [show (321 / 200 + 319 / 200 : ℝ) = 16 / 5 by norm_num] at h_sh
  rw [h_sh, phiFlow_def, phiFlow_def]; congr 2; refine integral_congr_ae ?_
  have hae : ∀ᵐ u ∂volume, u ≠ (319 / 200 : ℝ) :=
    ae_iff.mpr (by simp only [ne_eq, Decidable.not_not]; exact measure_singleton _)
  filter_upwards [hae] with u hu hu_mem
  rw [uIoc_of_le (by norm_num)] at hu_mem
  have hmem : 321 / 200 + u ∈ Ioo (321 / 200 : ℝ) (16 / 5) :=
    ⟨by linarith [hu_mem.1], by linarith [lt_of_le_of_ne hu_mem.2 hu]⟩
  have hx_eq : ceX2 (321 / 200 + u) = fun i ↦ ceX2 (16 / 5) i + (319 / 200 - u) :=
    funext fun i ↦ by
      have hrel := (traj_no_firing_rel ce2_traj (by norm_num) (by norm_num) i
        (by linarith [hu_mem.1]) hmem.2 (fun w hw ↦ hno i w ⟨hmem.1.trans hw.1, hw.2⟩)).1
        (hno i _ hmem); linarith
  rw [hx_eq, meanConc_add_const (by decide : 0 < 20)]; ring_nf

private theorem ce2_A0_bounds :
    4925 / 1000 ≤ ceA2 (16 / 5) ∧ ceA2 (16 / 5) ≤ 4937 / 1000 := by
  have hAts := ce2_A_bounds.2; have hm0 := ce2_x0_stats.2.2
  rw [ce2_A0_eq, phiFlow_affine (by norm_num),
    show -(1 / 5 : ℝ) * (319 / 200) = -(319 / 1000 : ℝ) by norm_num]
  have he_d1 := exp_inv_quartic_bounds (x := 319 / 1000) (by norm_num) (by norm_num)
  norm_num at he_d1
  have he_nn : 0 ≤ Real.exp (-(319 / 1000)) := (Real.exp_pos _).le
  have h1mc_nn : 0 ≤ 1 - Real.exp (-(319 / 1000)) := by linarith
  have hlo_A := mul_le_mul_of_nonneg_right hAts.1 he_nn
  have hhi_A := mul_le_mul_of_nonneg_right hAts.2 he_nn
  have hlo_m : (7071 / 200 : ℝ) * (1 - Real.exp (-(319 / 1000))) ≤
      ((meanConc (ceX2 (16 / 5)) + 319 / 200) / (1 / 5) + 1 / (1 / 5 : ℝ) ^ 2) *
        (1 - Real.exp (-(319 / 1000))) := mul_le_mul_of_nonneg_right (by linarith [hm0.1]) h1mc_nn
  have hhi_m : ((meanConc (ceX2 (16 / 5)) + 319 / 200) / (1 / 5) + 1 / (1 / 5 : ℝ) ^ 2) *
      (1 - Real.exp (-(319 / 1000))) ≤ (884 / 25 : ℝ) * (1 - Real.exp (-(319 / 1000))) :=
    mul_le_mul_of_nonneg_right (by linarith [hm0.2]) h1mc_nn
  have h_e1 : (7267 / 10000 : ℝ) ≤ Real.exp (-(319 / 1000)) := by linarith [he_d1.1]
  have h_e2 : Real.exp (-(319 / 1000)) ≤ 7269 / 10000 := by linarith [he_d1.2]
  constructor
  · have h1 : (4925 / 1000 : ℝ) ≤ 4465 / 1000 * Real.exp (-(319 / 1000)) +
        7071 / 200 * (1 - Real.exp (-(319 / 1000))) - 319 / 200 / (1 / 5) := by linarith [h_e2]
    linarith [h1, hlo_A, hlo_m]
  · have h2 : (4471 / 1000 : ℝ) * Real.exp (-(319 / 1000)) +
        884 / 25 * (1 - Real.exp (-(319 / 1000))) - 319 / 200 / (1 / 5) ≤ 4937 / 1000 := by
      linarith [h_e1]
    linarith [h2, hhi_A, hhi_m]

private theorem ce2_A_at_ts :
    ceA2 (321 / 200) =
      phiFlow (1 / 5) (fun s ↦ (14281 / 4000 - 8 / 5) - s) (1 / 200) (ceA2 (8 / 5)) := by
  have h_sh := traj_A_evol_shift ce2_traj (s₀ := 8 / 5) (d := 1 / 200) (by norm_num) (by norm_num)
  rw [show (8 / 5 + 1 / 200 : ℝ) = 321 / 200 by norm_num] at h_sh
  rw [h_sh]; simp only [phiFlow_def]
  refine congrArg (· * Real.exp (-(1 / 5 : ℝ) * (1 / 200)))
    (congrArg (_ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_))
  rw [uIcc_of_le (by norm_num)] at hs
  have hxs : ceX2 (8 / 5 + s) = fun i ↦ ceInit2 i - (8 / 5 + s) := funext fun i ↦ by
    refine ce2_traj.x_before_first i (8 / 5 + s) (by linarith [hs.1]) ?_
    dsimp [ceInit2]; split_ifs <;> linarith [hs.2]
  rw [hxs, meanConc_sub_const (by decide : 0 < 20), ce2_mean_init]
  rw [show 14281 / 4000 - (8 / 5 + s) = 14281 / 4000 - 8 / 5 - s by ring]

private theorem ce_strict_lt_of_eq {a1 a2 c1 c2 e : ℝ} (he : 0 < e)
    (hterm : c1 * (1 - e) < c2 * (1 - e))
    (heq : a2 * e + c1 * (1 - e) - 1 / 200 / (1 / 5) =
      a1 * e + c2 * (1 - e) - 1 / 200 / (1 / 5)) : a1 < a2 :=
  (mul_lt_mul_iff_left₀ he).mp (by linarith)

private noncomputable def ceX0 : Fin 20 → ℝ := ceX2 (16 / 5)
private noncomputable def ceA0 : ℝ := ceA2 (16 / 5)

private noncomputable def ceAInit1Val : ℝ := bwdLinearProfile (1 / 5) ceX0 ceA0 (-(16 / 5))
private noncomputable def ceInit1 : Fin 20 → ℝ := fun i ↦ ceX0 i + 16 / 5
private noncomputable def ceX1 : ℝ → Fin 20 → ℝ :=
  dfTrajX 2 (1 / 5) (9 / 70) (8 / 5) ceInit1 (fun _ ↦ ceAInit1Val)
private noncomputable def ceA1 : ℝ → ℝ :=
  dfTrajA 2 (1 / 5) (9 / 70) (8 / 5) ceInit1 (fun _ ↦ ceAInit1Val)

private theorem ce1_init_bounds :
    (1 / 2 ≤ ceAInit1Val ∧ ceAInit1Val ≤ 28) ∧
      (∀ i, ceInit1 i ∈ Icc 0 (2 + (9 / 70) * (2 / (1 / 5 - 9 / 70)))) := by
  have hN : (0 : ℕ) < 20 := by decide
  have he_2tau := exp_quartic_bounds (x := 16 / 25) (by norm_num) (by norm_num)
  have hx0_vals := ce2_x0_vals; have hx0_stats := ce2_x0_stats
  have hA0_bounds := ce2_A0_bounds; have hm0_bounds := hx0_stats.2.2
  refine ⟨?_, fun i ↦ ?_⟩
  · dsimp [ceAInit1Val, ceX0, ceA0]
    rw [bwdLinearProfile_def, phiFlow_bwd_affine (by norm_num),
      show (1 / 5 : ℝ) * (16 / 5) = 16 / 25 by norm_num]
    have h1 := he_2tau.1; have h2 := he_2tau.2; norm_num at h1 h2
    have he_nn : 0 ≤ Real.exp (16 / 25) := (Real.exp_pos _).le
    have hlo_A := mul_le_mul_of_nonneg_right hA0_bounds.1 he_nn
    have hhi_A := mul_le_mul_of_nonneg_right hA0_bounds.2 he_nn
    have he1_nn : 0 ≤ Real.exp (16 / 25) - 1 := by linarith
    have hlo_m := mul_le_mul_of_nonneg_right (by linarith [hm0_bounds.1] :
      (476 / 1000 : ℝ) / (1 / 5) + 1 / (1 / 5) ^ 2 ≤
        meanConc (ceX2 (16 / 5)) / (1 / 5) + 1 / (1 / 5) ^ 2) he1_nn
    have hhi_m := mul_le_mul_of_nonneg_right (by linarith [hm0_bounds.2] :
      meanConc (ceX2 (16 / 5)) / (1 / 5) + 1 / (1 / 5) ^ 2 ≤
        (477 / 1000 : ℝ) / (1 / 5) + 1 / (1 / 5) ^ 2) he1_nn
    constructor <;> linarith
  · have hle_max : ceX0 i ≤ ceX0 ⟨1, by decide⟩ := by
      change ceX2 (16 / 5) i ≤ ceX2 (16 / 5) ⟨1, by decide⟩
      rw [← hx0_stats.2.1]; exact le_maxConc hN (ceX2 (16 / 5)) i
    have hnn : 0 ≤ ceX0 i := ce2_traj.x_nonneg (16 / 5) (by norm_num) i
    dsimp [ceInit1, ceX0] at *; constructor <;> linarith [hx0_vals.2.2.2.2]

private theorem ce1_traj :
    IsDFTrajectory 2 (1 / 5) (9 / 70) (8 / 5) ceInit1 (fun _ ↦ ceAInit1Val) ceX1 ceA1 :=
  isDFTrajectory_dfTraj (by decide) (by norm_num) (by norm_num) (by norm_num)
    (fun i ↦ (ce1_init_bounds.2 i).1)
    (fun _ _ ↦ by linarith [ce1_init_bounds.1.1])

private theorem ce1_in_box :
    (∀ t, 0 ≤ t → ∀ i, ceX1 t i ∈ Icc 0 (2 + (9 / 70) * (2 / (1 / 5 - 9 / 70)))) ∧
      (∀ s, -(8 / 5) ≤ s → ceA1 s ∈ Icc 0 (2 / (1 / 5 - 9 / 70))) :=
  dfTraj_in_box (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ce1_init_bounds.2 (fun _ _ ↦ ⟨by linarith [ce1_init_bounds.1.1],
      by linarith [ce1_init_bounds.1.2]⟩)

private theorem ce1_before {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (16 / 5)) :
    ceX1 t = fun i ↦ ceX0 i + (16 / 5 - t) := funext fun i ↦ by
  have h := ce1_traj.x_before_first i t ht.1 (by
    dsimp [ceInit1, ceX0]; linarith [ht.2, ce2_traj.x_nonneg (16 / 5) (by norm_num) i])
  dsimp [ceInit1] at h; linarith

private theorem ce1_at_2tau :
    ceX1 (2 * (8 / 5)) = ceX0 ∧ ceA1 (2 * (8 / 5)) = ceA0 := by
  have hN : (0 : ℕ) < 20 := by decide
  refine ⟨?_, ?_⟩
  · rw [show (2 * (8 / 5) : ℝ) = 16 / 5 by norm_num, ce1_before ⟨by norm_num, le_rfl⟩]
    ext i; ring
  · rw [show (2 * (8 / 5) : ℝ) = 16 / 5 by norm_num,
      ce1_traj.evol_A (16 / 5) (by norm_num), ce1_traj.init_A 0 ⟨by norm_num, le_rfl⟩]
    dsimp [ceAInit1Val]
    have hc : Continuous (fun s ↦ Real.exp ((1 / 5) * s) * (meanConc ceX0 - s)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.sub continuous_id)
    have hcoc := phiFlow_add (β := 1 / 5) (m := fun s ↦ meanConc ceX0 - s) (t₁ := -(16 / 5))
      (t₂ := 16 / 5) ceA0 (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    rw [neg_add_cancel, phiFlow_zero] at hcoc; rw [bwdLinearProfile_def]
    have h_eq : phiFlow (1 / 5) (fun s ↦ meanConc (ceX1 s)) (16 / 5)
          (phiFlow (1 / 5) (fun u ↦ meanConc ceX0 - u) (-(16 / 5)) ceA0) =
        phiFlow (1 / 5) (fun s ↦ meanConc ceX0 - (-(16 / 5) + s)) (16 / 5)
          (phiFlow (1 / 5) (fun s ↦ meanConc ceX0 - s) (-(16 / 5)) ceA0) := by
      simp only [phiFlow_def]; refine congrArg (· * Real.exp (-(1 / 5 : ℝ) * (16 / 5)))
        (congrArg (_ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_))
      rw [uIcc_of_le (by norm_num)] at hs
      rw [ce1_before hs, meanConc_add_const hN]; ring_nf
    exact h_eq.trans hcoc.symm

private theorem ce1_thr_and_lip :
    bwdThreshold (1 / 5) (8 / 5) ceX0 ≤ ceA0 ∧
      ∃ K_τ : ℝ≥0,
        LipschitzOnWith K_τ (fun s ↦ bwdLinearProfile (1 / 5) ceX0 ceA0 (-s)) (Icc 0 (8 / 5)) ∧
        (∀ K' : ℝ≥0,
          LipschitzOnWith K' (fun s ↦ bwdLinearProfile (1 / 5) ceX0 ceA0 (-s)) (Icc 0 (8 / 5)) →
          K_τ ≤ K') ∧
        maxConc (by decide : 0 < 20) ceX0 <
          2 + (9 / 70) * ceA0 + ((9 / 70) * (K_τ : ℝ) + 1) * minConc (by decide : 0 < 20) ceX0 -
            (2 * (9 / 70) * (K_τ : ℝ) + 1) * (8 / 5) := by
  have he_tau := exp_quartic_bounds (x := 8 / 25) (by norm_num) (by norm_num)
  have hx0_vals := ce2_x0_vals; have hx0_stats := ce2_x0_stats
  have hA0_bounds := ce2_A0_bounds; have hm0_bounds := hx0_stats.2.2
  have hthr_le : bwdThreshold (1 / 5) (8 / 5) ceX0 ≤ ceA0 := by
    have hg_tau : 0 ≤ bwdLinearProfile (1 / 5) ceX0 ceA0 (-(8 / 5)) := by
      rw [bwdLinearProfile_def, phiFlow_bwd_affine (by norm_num),
        show (1 / 5 : ℝ) * (8 / 5) = 8 / 25 by norm_num]
      have h1 := he_tau.1; have h2 := he_tau.2; norm_num at h1 h2
      have h_a := mul_le_mul_of_nonneg_right hA0_bounds.1 (Real.exp_pos (8 / 25)).le
      have h_m := mul_le_mul_of_nonneg_right (by linarith [hm0_bounds.2] :
          meanConc (ceX2 (16 / 5)) / (1 / 5) + 1 / (1 / 5 : ℝ) ^ 2 ≤
            (477 / 1000 : ℝ) / (1 / 5) + 1 / (1 / 5) ^ 2)
        (sub_nonneg.mpr (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 8 / 25)))
      dsimp [ceX0, ceA0] at *; linarith
    rw [bwdLinearProfile_neg_eq, ← bwdThreshold_def] at hg_tau
    linarith [nonneg_of_mul_nonneg_left hg_tau (Real.exp_pos ((1 / 5) * (8 / 5)))]
  let K_val : ℝ := (5 + meanConc ceX0 - (1 / 5) * ceA0) * Real.exp ((1 / 5) * (8 / 5)) - 5
  have hK_bounds : 118 / 100 ≤ K_val ∧ K_val ≤ 1187 / 1000 := by
    dsimp [K_val, ceX0, ceA0]; rw [show (1 / 5 : ℝ) * (8 / 5) = 8 / 25 by norm_num]
    have h1 := he_tau.1; have h2 := he_tau.2; norm_num at h1 h2
    have h_lo := mul_le_mul_of_nonneg_right (by linarith [hm0_bounds.1, hA0_bounds.2] :
        (5 + 476 / 1000 - (1 / 5) * (4937 / 1000) : ℝ) ≤
          5 + meanConc (ceX2 (16 / 5)) - (1 / 5) * ceA2 (16 / 5))
      (Real.exp_pos (8 / 25)).le
    have h_hi := mul_le_mul_of_nonneg_right (by linarith [hm0_bounds.2, hA0_bounds.1] :
        5 + meanConc (ceX2 (16 / 5)) - (1 / 5) * ceA2 (16 / 5) ≤
          (5 + 477 / 1000 - (1 / 5) * (4925 / 1000) : ℝ))
      (Real.exp_pos (8 / 25)).le
    constructor <;> linarith
  let K_τ : ℝ≥0 := ⟨K_val, by linarith [hK_bounds.1]⟩
  have hg_deriv : ∀ s : ℝ, HasDerivAt (fun u ↦ bwdLinearProfile (1 / 5) ceX0 ceA0 (-u))
      (((1 / 5) * ceA0 - meanConc ceX0 - 5) * Real.exp ((1 / 5) * s) + 5) s := fun s ↦ by
    have hfn : (fun u ↦ bwdLinearProfile (1 / 5) ceX0 ceA0 (-u)) = fun u ↦
        ceA0 * Real.exp ((1 / 5) * u) - (meanConc ceX0 / (1 / 5) + 1 / (1 / 5) ^ 2) *
          (Real.exp ((1 / 5) * u) - 1) + u / (1 / 5) :=
      funext fun u ↦ by rw [bwdLinearProfile_def, phiFlow_bwd_affine (by norm_num)]
    have hde : HasDerivAt (fun u ↦ Real.exp ((1 / 5) * u))
        (Real.exp ((1 / 5) * s) * (1 / 5)) s :=
      ((hasDerivAt_id' s).const_mul (1 / 5)).exp.congr_deriv (by ring)
    rw [hfn]; refine (((hde.const_mul ceA0).sub ((hde.sub (hasDerivAt_const s (1 : ℝ))).const_mul
        (meanConc ceX0 / (1 / 5) + 1 / (1 / 5) ^ 2))).add
      ((hasDerivAt_id' s).div_const (1 / 5))).congr_deriv (by ring)
  have hLip : LipschitzOnWith K_τ
      (fun s ↦ bwdLinearProfile (1 / 5) ceX0 ceA0 (-s)) (Icc 0 (8 / 5)) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc 0 (8 / 5))
      (fun s _ ↦ (hg_deriv s).hasDerivWithinAt) fun s hs ↦ ?_
    change ‖((1 / 5) * ceA0 - meanConc ceX0 - 5) * Real.exp ((1 / 5) * s) + 5‖ ≤ K_val
    rw [Real.norm_eq_abs, abs_le]
    have hC_neg : (1 / 5 : ℝ) * ceA0 - meanConc ceX0 - 5 ≤ 0 := by
      dsimp [ceX0, ceA0]; linarith [hA0_bounds.2, hm0_bounds.1]
    have hlo_e := mul_le_mul_of_nonpos_left
      (Real.exp_le_exp.mpr (show (1 / 5 : ℝ) * s ≤ (1 / 5) * (8 / 5) by linarith [hs.2])) hC_neg
    have hhi_e : ((1 / 5) * ceA0 - meanConc ceX0 - 5) * Real.exp ((1 / 5) * s) ≤
        ((1 / 5) * ceA0 - meanConc ceX0 - 5) * 1 :=
      mul_le_mul_of_nonpos_left (Real.one_le_exp (mul_nonneg (by norm_num) hs.1)) hC_neg
    have h0_le : (1 / 5 : ℝ) * ceA0 - meanConc ceX0 ≤ K_val := by
      dsimp [ceX0, ceA0] at *; linarith [hA0_bounds.2, hm0_bounds.1, hK_bounds.1]
    have hK_eq : K_val = -(((1 / 5) * ceA0 - meanConc ceX0 - 5) *
        Real.exp ((1 / 5) * (8 / 5)) + 5) := by dsimp [K_val]; ring
    exact ⟨by linarith [hlo_e, hK_eq], by linarith [hhi_e, h0_le]⟩
  have hLip_min : ∀ K' : ℝ≥0,
      LipschitzOnWith K' (fun s ↦ bwdLinearProfile (1 / 5) ceX0 ceA0 (-s)) (Icc 0 (8 / 5)) →
      K_τ ≤ K' := fun K' hK' ↦ by
    change K_val ≤ (K' : ℝ); let g := fun u ↦ bwdLinearProfile (1 / 5) ceX0 ceA0 (-u)
    have hderiv_tau : HasDerivWithinAt g (-K_val) (Icc 0 (8 / 5)) (8 / 5) :=
      ((hg_deriv (8 / 5)).hasDerivWithinAt).congr_deriv (by dsimp [K_val]; ring)
    have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv_tau).norm
    have hev : ∀ᶠ u in 𝓝[Icc 0 (8 / 5) \ {8 / 5}] (8 / 5), ‖slope g (8 / 5) u‖ ≤ (K' : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [slope_def_field, Real.norm_eq_abs, abs_div, ← Real.dist_eq, ← Real.dist_eq]
      exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hu.2))).mpr
        (hK'.dist_le_mul u hu.1 (8 / 5) (right_mem_Icc.mpr (by norm_num)))
    have hnebot : (𝓝[Icc (0 : ℝ) (8 / 5) \ {8 / 5}] (8 / 5)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]; refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU
      let u := max (0 : ℝ) (8 / 5 - δ / 2)
      have hu_lt : u < 8 / 5 := max_lt (by norm_num) (by linarith)
      refine ⟨u, hball ?_, ⟨⟨le_max_left _ _, hu_lt.le⟩, hu_lt.ne⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (8 / 5 - δ / 2)], by linarith⟩
    have hle := le_of_tendsto htend hev
    rwa [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith [hK_bounds.1])] at hle
  have hmax_lt : maxConc (by decide : 0 < 20) ceX0 < 2 + (9 / 70) * ceA0 +
      ((9 / 70) * (K_τ : ℝ) + 1) * minConc (by decide : 0 < 20) ceX0 -
      (2 * (9 / 70) * (K_τ : ℝ) + 1) * (8 / 5) := by
    dsimp [ceX0, ceA0]; rw [hx0_stats.2.1, hx0_stats.1]; change ceX2 (16 / 5) ⟨1, by decide⟩ <
      2 + (9 / 70) * ceA2 (16 / 5) + ((9 / 70) * K_val + 1) * 0 -
        (2 * (9 / 70) * K_val + 1) * (8 / 5)
    linarith [hx0_vals.2.2.2.2, hA0_bounds.1, hK_bounds.2]
  exact ⟨hthr_le, K_τ, hLip, hLip_min, hmax_lt⟩

private theorem ce1_diff : ceX1 (2 * (8 / 5) + 1 / 100) ≠ ceX2 (2 * (8 / 5) + 1 / 100) := by
  intro heq
  have hN : (0 : ℕ) < 20 := by decide
  have hx0_vals := ce2_x0_vals; have hm0_bounds := ce2_x0_stats.2.2
  have hx_sh1 := ce1_traj.shift (by norm_num) (by norm_num) (by norm_num) (t₀ := 16 / 5)
    (by norm_num)
  have hx_sh2 := ce2_traj.shift (by norm_num) (by norm_num) (by norm_num) (t₀ := 16 / 5)
    (by norm_num)
  have hx1_raw : ceX1 (16 / 5) = ceX0 := by
    rw [← ce1_at_2tau.1]; exact congrArg ceX1 (by norm_num)
  have hA1_raw : ceA1 (16 / 5) = ceA0 := by
    rw [← ce1_at_2tau.2]; exact congrArg ceA1 (by norm_num)
  rw [hx1_raw] at hx_sh1; have hx2_0 : ceX2 (16 / 5) ⟨0, by decide⟩ = 0 := hx0_vals.1
  have hx1_0 : ceX0 ⟨0, by decide⟩ = 0 := hx0_vals.1
  have h1 := hx_sh1.x_between_firings ⟨0, by decide⟩ 0 (1 / 100) (by rw [hx1_0]; norm_num) (by
    rw [firingSeq_succ, firingSeq_zero, hx1_0, zero_add, zero_sub,
      show (-(8 / 5) + 16 / 5 : ℝ) = 8 / 5 by norm_num]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 70)
      (ce1_traj.A_nonneg (8 / 5) (by norm_num))])
  have h2 := hx_sh2.x_between_firings ⟨0, by decide⟩ 0 (1 / 100) (by rw [hx2_0]; norm_num) (by
    rw [firingSeq_succ, firingSeq_zero, hx2_0, zero_add, zero_sub,
      show (-(8 / 5) + 16 / 5 : ℝ) = 8 / 5 by norm_num]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 70)
      (ce2_traj.A_nonneg (8 / 5) (by norm_num))])
  have hcoord : ceX1 (1 / 100 + 16 / 5) ⟨0, by decide⟩ =
      ceX2 (1 / 100 + 16 / 5) ⟨0, by decide⟩ := by
    have h' := congrFun heq ⟨0, by decide⟩
    rwa [show (2 * (8 / 5) + 1 / 100 : ℝ) = 1 / 100 + 16 / 5 by norm_num] at h'
  rw [h1, h2] at hcoord
  simp only [firingSeq_succ, firingSeq_zero, hx1_0, hx2_0, zero_add, zero_sub,
    show -(8 / 5 : ℝ) + 16 / 5 = 8 / 5 by norm_num] at hcoord
  have hA1_ts_eq : ceA1 (321 / 200) = ceA2 (321 / 200) := by
    have h_b := traj_bwdLinearProfile_eq hN ce1_traj (by norm_num) (by norm_num)
      (s₀ := 321 / 200) (T := 16 / 5) (by norm_num) (by norm_num) (fun j u hu ↦ by
        rw [ce1_before ⟨by linarith [hu.1], hu.2.le⟩]
        dsimp [ceX0]; linarith [ce2_traj.x_nonneg (16 / 5) (by norm_num) j, hu.2])
    rw [hx1_raw, hA1_raw, show (321 / 200 : ℝ) - 16 / 5 = -(319 / 200) by norm_num] at h_b
    have h_ts2 : ceA0 = phiFlow (1 / 5)
        (fun u ↦ meanConc ceX0 + 319 / 200 - u) (319 / 200) (ceA2 (321 / 200)) := ce2_A0_eq
    rw [h_b, bwdLinearProfile_def, h_ts2, phiFlow_bwd_cancel]
  have hA_lt : ceA1 (8 / 5) < ceA2 (8 / 5) := by
    have h1_ts : ceA1 (321 / 200) =
        phiFlow (1 / 5) (fun s ↦ (meanConc ceX0 + 8 / 5) - s) (1 / 200) (ceA1 (8 / 5)) := by
      have h_sh := traj_A_evol_shift ce1_traj (s₀ := 8 / 5) (d := 1 / 200)
        (by norm_num) (by norm_num)
      rw [show (8 / 5 + 1 / 200 : ℝ) = 321 / 200 by norm_num] at h_sh
      rw [h_sh]; simp only [phiFlow_def]
      refine congrArg (· * Real.exp (-(1 / 5 : ℝ) * (1 / 200)))
        (congrArg (_ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_))
      rw [uIcc_of_le (by norm_num)] at hs
      rw [ce1_before ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        meanConc_add_const hN, show meanConc ceX0 + (16 / 5 - (8 / 5 + s)) =
          meanConc ceX0 + 8 / 5 - s by ring]
    rw [hA1_ts_eq, ce2_A_at_ts, phiFlow_affine (by norm_num),
      phiFlow_affine (by norm_num)] at h1_ts
    have hm_lt : (14281 / 4000 - 8 / 5 : ℝ) / (1 / 5) + 1 / (1 / 5) ^ 2 <
        (meanConc ceX0 + 8 / 5) / (1 / 5) + 1 / (1 / 5) ^ 2 := by
      dsimp [ceX0]; linarith [hm0_bounds.1]
    have h_term := mul_lt_mul_of_pos_right hm_lt
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 5 : ℝ) * (1 / 200) < 0)))
    exact ce_strict_lt_of_eq (Real.exp_pos _) h_term h1_ts
  have hcoord' : (2 + 9 / 70 * ceA1 (8 / 5) - 1 / 100 : ℝ) =
      2 + 9 / 70 * ceA2 (8 / 5) - 1 / 100 := hcoord
  exact hA_lt.ne (mul_left_cancel₀ (by norm_num : (9 / 70 : ℝ) ≠ 0)
    (add_left_cancel (sub_left_inj.mp hcoord')))

/-- Genuine two-trajectory counterexample demonstrating that Claim 2.1 fails if `K` is taken to be
the minimal Lipschitz constant of `s ↦ bwdLinearProfile β x₀ A₀ (-s)` on `[0, τ]` rather than
`[0, 2τ - minConc hN x₀]`: two trajectories in `Q` arrive at the exact same state `(x₀, A₀)` at
`t = 0` (shifted `2τ`) satisfying all standing assumptions and the `[0, τ]` Claim 2.1 condition,
yet diverge immediately after `t = 0`. -/
theorem counterexample_claim_finite_dim_interval_tau :
    let N : ℕ := 20
    let hN : 0 < N := by decide
    let R : ℝ := 2
    let β : ℝ := 1 / 5
    let ν : ℝ := 9 / 70
    let τ : ℝ := 8 / 5
    0 < R ∧ 0 < β ∧ 0 < ν ∧ ν < β / (1 + β * R) ∧ 0 < τ ∧ τ < R ∧
    0 < R + ν * (1 + β * τ - Real.exp (β * τ)) / β ^ 2 ∧ ν * Real.exp (β * τ) < β ∧
    ∃ (x_init₁ x_init₂ x₀ : Fin N → ℝ) (A_hist₁ A_hist₂ A_past₁ A_past₂ : ℝ → ℝ)
      (x_past₁ x_past₂ : ℝ → Fin N → ℝ) (A₀ : ℝ) (K_τ : ℝ≥0),
      IsDFTrajectory R β ν τ x_init₁ A_hist₁ x_past₁ A_past₁ ∧
      IsDFTrajectory R β ν τ x_init₂ A_hist₂ x_past₂ A_past₂ ∧
      (∀ t, 0 ≤ t → ∀ i, x_past₁ t i ∈ Icc 0 (R + ν * (R / (β - ν))) ∧
        x_past₂ t i ∈ Icc 0 (R + ν * (R / (β - ν)))) ∧
      (∀ s, -τ ≤ s → A_past₁ s ∈ Icc 0 (R / (β - ν)) ∧
        A_past₂ s ∈ Icc 0 (R / (β - ν))) ∧
      x_past₁ (2 * τ) = x₀ ∧ x_past₂ (2 * τ) = x₀ ∧
      A_past₁ (2 * τ) = A₀ ∧ A_past₂ (2 * τ) = A₀ ∧
      minConc hN x₀ < τ ∧ bwdThreshold β τ x₀ ≤ A₀ ∧
      LipschitzOnWith K_τ (fun s ↦ bwdLinearProfile β x₀ A₀ (-s)) (Icc 0 τ) ∧
      (∀ K' : ℝ≥0,
        LipschitzOnWith K' (fun s ↦ bwdLinearProfile β x₀ A₀ (-s)) (Icc 0 τ) → K_τ ≤ K') ∧
      maxConc hN x₀ <
        R + ν * A₀ + (ν * (K_τ : ℝ) + 1) * minConc hN x₀ - (2 * ν * (K_τ : ℝ) + 1) * τ ∧
      x_past₁ (2 * τ + 1 / 100) ≠ x_past₂ (2 * τ + 1 / 100) := by
  dsimp only
  have he_tau := exp_quartic_bounds (x := 8 / 25) (by norm_num) (by norm_num)
  obtain ⟨hthr_le, K_τ, hLip, hLip_min, hmax_lt⟩ := ce1_thr_and_lip
  have hx2_at_2tau : ceX2 (2 * (8 / 5)) = ceX0 := congrArg ceX2 (by norm_num)
  have hA2_at_2tau : ceA2 (2 * (8 / 5)) = ceA0 := congrArg ceA2 (by norm_num)
  have hmin_lt : minConc (by decide : 0 < 20) ceX0 < (8 / 5 : ℝ) := by
    change minConc (by decide : 0 < 20) (ceX2 (16 / 5)) < 8 / 5
    rw [ce2_x0_stats.1]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [show (1 / 5 : ℝ) * (8 / 5) = 8 / 25 by norm_num]; have h2 := he_tau.2
    norm_num at h2 ⊢; linarith
  · rw [show (1 / 5 : ℝ) * (8 / 5) = 8 / 25 by norm_num]; have h2 := he_tau.2
    norm_num at h2 ⊢; linarith
  exact ⟨ceInit1, ceInit2, ceX0, fun _ ↦ ceAInit1Val, fun _ ↦ 1, ceA1, ceA2, ceX1, ceX2,
    ceA0, K_τ, ce1_traj, ce2_traj, fun t ht i ↦ ⟨ce1_in_box.1 t ht i, ce2_in_box.1 t ht i⟩,
    fun s hs ↦ ⟨ce1_in_box.2 s hs, ce2_in_box.2 s hs⟩, ce1_at_2tau.1, hx2_at_2tau,
    ce1_at_2tau.2, hA2_at_2tau, hmin_lt, hthr_le, hLip, hLip_min, hmax_lt, ce1_diff⟩

end Papers.arxiv_2405_07752
