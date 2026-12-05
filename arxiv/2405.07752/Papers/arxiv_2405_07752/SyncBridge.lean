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
public import Papers.arxiv_2405_07752.Basic
public import Papers.arxiv_2405_07752.SyncMap

/-!
# Synchronized Return-Map Iteration, `N = 1` Bridge, and Fixed Point (Section 3)

This module formalizes finite-dimensional return-map iteration, the exact identification of the
`N = 1` trajectory and finite-dimensional return maps with `syncReturnMap` and global attraction
to `syncAFP`, fixed-point invariance of `(0, syncAFP)` for every `N ≥ 1`, and shared no-firing /
prefix-supremum / exponential helpers used across Sections 3 and 4 of Bastien Fernandez and Matteo
Tanzi, *Feedback-delay dependence of the stability of cluster periodic orbits in populations of
degrade-and-fire oscillators with common activator* (`arXiv:2405.07752v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2405_07752.finDimReturnMapIter`: `n`-fold iteration of the finite-dimensional
  return map `F_N = (finDimReturnMapX, finDimReturnMapA)`.
* `Papers.arxiv_2405_07752.traj_bwdLinearProfile_of_no_firing`: backward linear-profile
  reconstruction on `[s₀, T]` in the absence of intermediate firings.
* `Papers.arxiv_2405_07752.finDimReturnMap_fin1_eq_syncReturnMap`,
  `Papers.arxiv_2405_07752.finDimReturnMapIter_fin1_eq`,
  `Papers.arxiv_2405_07752.tendsto_finDimReturnMapIter_fin1`,
  `Papers.arxiv_2405_07752.returnMapIter_fin1_eq`: exact `N = 1` reduction to `syncReturnMap`.
* `Papers.arxiv_2405_07752.finDimReturnMap_syncFP`,
  `Papers.arxiv_2405_07752.returnMapTraj_syncFP`: fixed-point invariance of `(0, syncAFP)` for
  every `N ≥ 1`.
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral Topology
open scoped NNReal

/-! ### 1. Finite-Dimensional Return Map Iteration and Shared Helpers -/

/-- `n`-fold iteration of the finite-dimensional return map `F_N = (finDimReturnMapX,
finDimReturnMapA)` on `(Fin N → ℝ) × ℝ`. -/
noncomputable def finDimReturnMapIter (R β ν τ : ℝ) {N : ℕ} (n : ℕ)
    (p : (Fin N → ℝ) × ℝ) : (Fin N → ℝ) × ℝ :=
  (fun q ↦ (finDimReturnMapX R β ν τ q.1 q.2, finDimReturnMapA R β ν τ q.1 q.2))^[n] p

theorem finDimReturnMapIter_def (R β ν τ : ℝ) {N : ℕ} (n : ℕ)
    (p : (Fin N → ℝ) × ℝ) :
    finDimReturnMapIter R β ν τ n p =
      (fun q ↦ (finDimReturnMapX R β ν τ q.1 q.2,
        finDimReturnMapA R β ν τ q.1 q.2))^[n] p := by
  rfl

@[simp]
theorem finDimReturnMapIter_zero (R β ν τ : ℝ) {N : ℕ} (p : (Fin N → ℝ) × ℝ) :
    finDimReturnMapIter R β ν τ 0 p = p := by
  rfl

@[simp]
theorem finDimReturnMapIter_succ (R β ν τ : ℝ) {N : ℕ} (n : ℕ)
    (p : (Fin N → ℝ) × ℝ) :
    finDimReturnMapIter R β ν τ (n + 1) p =
      (finDimReturnMapX R β ν τ (finDimReturnMapIter R β ν τ n p).1
          (finDimReturnMapIter R β ν τ n p).2,
        finDimReturnMapA R β ν τ (finDimReturnMapIter R β ν τ n p).1
          (finDimReturnMapIter R β ν τ n p).2) := by
  rw [finDimReturnMapIter_def, Function.iterate_succ_apply']; rfl

theorem bwdLinearProfile_zero_vec (N : ℕ) (β A s : ℝ) :
    bwdLinearProfile β (0 : Fin N → ℝ) A s = phiFlow β (fun u ↦ -u) s A := by
  rw [bwdLinearProfile_def, meanConc_zero]; simp only [zero_sub]

theorem bwdThreshold_zero_vec (N : ℕ) (β : ℝ) (hβ : β ≠ 0) (τ : ℝ) :
    bwdThreshold β τ (0 : Fin N → ℝ) = syncA0 β τ := by
  rw [bwdThreshold_def, meanConc_zero, ← bwdThreshold_fin1_zero hβ τ, bwdThreshold_def,
    meanConc_zero]

theorem exp_neg_le_one_sub_add_sq {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (t - 1 + Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      rw [show (fun s : ℝ ↦ s ^ 2 / 2) = fun s ↦ s * s / 2 from funext fun s ↦ by ring]
      exact (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2).congr_deriv (by simp)
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      (hasDerivAt_neg t).exp.congr_deriv (by ring)
    exact ((h1.add h2).sub h3).congr_deriv (by ring)
  have hf_mono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f]; fun_prop)
      (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
        rw [(hf_deriv t).deriv]; linarith [Real.add_one_le_exp (-t)]
  have h0 := hf_mono self_mem_Ici hu hu
  dsimp [f] at h0; norm_num at h0; linarith

theorem le_prefixSupNorm_of_last_zero {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ}
    (hx_last : x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0) (hx_nn : ∀ i, 0 ≤ x i) :
    (∀ i : Fin N, x i ≤ prefixSupNorm (N - 1) (Nat.sub_le N 1) x) ∧
      maxConc hN x ≤ prefixSupNorm (N - 1) (Nat.sub_le N 1) x ∧
      minConc hN x = 0 ∧ meanConc x ≤ prefixSupNorm (N - 1) (Nat.sub_le N 1) x := by
  have hle : ∀ i : Fin N, x i ≤ prefixSupNorm (N - 1) (Nat.sub_le N 1) x := fun i ↦ by
    by_cases hi : i.1 < N - 1
    · have ha := abs_le_prefixSupNorm (Nat.sub_le N 1) x ⟨i.1, hi⟩
      rw [show Fin.castLE (Nat.sub_le N 1) ⟨i.1, hi⟩ = i from Fin.ext rfl] at ha
      exact (le_abs_self _).trans ha
    · rw [show i = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ from
        Fin.ext (Nat.le_antisymm (Nat.le_pred_of_lt i.isLt) (not_lt.mp hi)), hx_last]
      exact prefixSupNorm_nonneg _ _ _
  exact ⟨hle, (maxConc_le_iff hN).mpr hle,
    le_antisymm ((minConc_le hN x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩).trans hx_last.le)
      ((le_minConc_iff hN).mpr hx_nn), meanConc_le_of_forall_le hN hle⟩

/-- On any interval `(s₀, T)` without oscillator firings along an `IsDFTrajectory`, `A s₀`
equals `bwdLinearProfile β (x T) (A T) (s₀ - T)`. -/
theorem traj_bwdLinearProfile_of_no_firing {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    {x_init : Fin N → ℝ} {A_hist : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν τ x_init A_hist x A) (hR : 0 < R) (hν : 0 ≤ ν)
    {s₀ T : ℝ} (hs₀ : 0 ≤ s₀) (hsT : s₀ ≤ T) (hno : ∀ j, ∀ u ∈ Ioo s₀ T, x u j ≠ 0) :
    A s₀ = bwdLinearProfile β (x T) (A T) (s₀ - T) := by
  rcases eq_or_lt_of_le hsT with rfl | hlt
  · simp
  let d := T - s₀; have hd : 0 < d := sub_pos.mpr hlt
  have h2 : IntervalIntegrable (fun s ↦ Real.exp (β * s) * meanConc (x s)) volume s₀ T :=
    (htraj.mean_integrable T (hs₀.trans hsT)).mono_set (by
      rw [uIcc_of_le hsT, uIcc_of_le (hs₀.trans hsT)]; exact Icc_subset_Icc_left hs₀)
  have hevol : A T = phiFlow β (fun u ↦ meanConc (x (s₀ + u))) d (A s₀) := by
    have h := htraj.evol_A T (hs₀.trans hsT)
    rw [show T = s₀ + d by dsimp [d]; ring] at h ⊢
    rw [h, phiFlow_add (A 0) (htraj.mean_integrable s₀ hs₀) (by simpa [d] using h2),
      ← htraj.evol_A s₀ hs₀]
  have hx_seg : ∀ u ∈ Ioo 0 d, ∀ i : Fin N, x (s₀ + u) i = x T i + (d - u) := fun u hu i ↦ by
    have hx₀_nn : 0 ≤ x_init i := by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i
    by_cases hTx : T ≤ x_init i
    · have h1' := htraj.x_before_first i T (hs₀.trans hsT) hTx
      have h2' := htraj.x_before_first i (s₀ + u) (by linarith [hu.1])
        (by dsimp [d] at *; linarith [hu.2])
      dsimp [d]; linarith
    · classical
      push Not at hTx
      have hex : ∃ m : ℕ, T ≤ firingSeq R ν τ (x_init i) A m :=
        (Tendsto.eventually_ge_atTop (tendsto_firingSeq_atTop hR hν hx₀_nn htraj.A_nonneg)
          T).exists
      have hm_pos : 0 < Nat.find hex := by
        by_contra h0; have hspec := Nat.find_spec hex
        rw [Nat.eq_zero_of_not_pos h0, firingSeq_zero] at hspec; linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hk_lt : firingSeq R ν τ (x_init i) A k < T := not_le.mp (Nat.find_min hex (by omega))
      have hk_le : T ≤ firingSeq R ν τ (x_init i) A (k + 1) := by
        rw [← Nat.succ_eq_add_one, ← hk]; exact Nat.find_spec hex
      have hk_le_s0 : firingSeq R ν τ (x_init i) A k ≤ s₀ := by
        by_contra hgt; push Not at hgt
        exact hno i _ ⟨hgt, hk_lt⟩ (htraj.x_at_firingSeq hR hν i k)
      have hxbT := htraj.x_between_firings i k T (hk_le_s0.trans_lt hlt) hk_le
      have hxbu := htraj.x_between_firings i k (s₀ + u) (by linarith [hu.1])
        (by dsimp [d] at *; linarith [hu.2])
      dsimp [d]; linarith
  have hmean : ∀ u ∈ Ioo 0 d, meanConc (x (s₀ + u)) = (meanConc (x T) + d) - u := fun u hu ↦ by
    rw [meanConc_def, meanConc_def,
      show ∑ i : Fin N, x (s₀ + u) i = (∑ i : Fin N, x T i) + (N : ℝ) * (d - u) by
        simp_rw [hx_seg u hu, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]]
    field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring
  have hevol_aff : A T = phiFlow β (fun u ↦ (meanConc (x T) + d) - u) d (A s₀) := by
    rw [hevol, phiFlow_def, phiFlow_def]; congr 2; refine integral_congr_ae ?_
    have hae : ∀ᵐ u ∂volume, u ≠ 0 ∧ u ≠ d :=
      (ae_iff.mpr (by simp only [ne_eq, Decidable.not_not]; exact measure_singleton _)).and
        (ae_iff.mpr (by simp only [ne_eq, Decidable.not_not]; exact measure_singleton _))
    filter_upwards [hae] with u hu huv
    rw [uIoc_of_le hd.le] at huv; rw [hmean u ⟨huv.1, lt_of_le_of_ne huv.2 hu.2⟩]
  have hc : Continuous (fun u ↦ Real.exp (β * u) * ((meanConc (x T) + d) - u)) := by fun_prop
  have hcoc := phiFlow_add (β := β) (m := fun u ↦ (meanConc (x T) + d) - u) (t₁ := d)
    (t₂ := -d) (A s₀) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  rw [add_neg_cancel, phiFlow_zero,
    show (fun s ↦ (meanConc (x T) + d) - (d + s)) = fun u ↦ meanConc (x T) - u from
      funext fun s ↦ by ring, ← hevol_aff] at hcoc
  rw [show s₀ - T = -d by dsimp [d]; ring, bwdLinearProfile_def, hcoc]

/-! ### 2. Exact `N = 1` Reduction and Synchronized Fixed Point -/

theorem finDimTraj_zero_vec_eq_sync {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) {A : ℝ} (hA : syncA0 β τ ≤ A) :
    let tR := finDimReturnTime R β ν τ (0 : Fin N → ℝ) A
    finDimReturnMapX R β ν τ (0 : Fin N → ℝ) A = 0 ∧
      finDimReturnMapA R β ν τ (0 : Fin N → ℝ) A = syncReturnMap R β ν τ A ∧
      tR = syncR R β ν τ + syncNu β ν τ * A ∧
      ∀ s ∈ Icc (-τ) 0, ∀ t, 0 ≤ t → t ≤ tR →
        (0 < t → ∀ i, finDimTrajX R β ν τ (0 : Fin N → ℝ) A t i = tR - t) ∧
        finDimTrajA R β ν τ (0 : Fin N → ℝ) A tR = syncReturnMap R β ν τ A := by
  have hzeroX : finDimReturnMapX R β ν τ (0 : Fin N → ℝ) A = 0 := by
    ext i; rw [finDimReturnMapX_of_le_tau R β ν τ (0 : Fin N → ℝ) A (i := i) (by simp [hτ])]; simp
  let A_init := bwdLinearProfile β (0 : Fin N → ℝ) A
  let x_traj := finDimTrajX R β ν τ (0 : Fin N → ℝ) A
  let A_traj := finDimTrajA R β ν τ (0 : Fin N → ℝ) A
  let tR := finDimReturnTime R β ν τ (0 : Fin N → ℝ) A
  have htR_eq_def : tR = R + ν * A_init (-τ) := by dsimp [tR, A_init]; rw [finDimReturnTime_def]
  have htR_eq_sync : tR = syncR R β ν τ + syncNu β ν τ * A := by
    dsimp [tR]; rw [finDimReturnTime_def,
      show bwdLinearProfile β (0 : Fin N → ℝ) A (-τ) =
        bwdLinearProfile β (0 : Fin 1 → ℝ) A (-τ) by
        rw [bwdLinearProfile_zero_vec, bwdLinearProfile_zero_vec],
      sync_reset_eq hβ.ne' A]
  have hAi_nn : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s := bwdLinearProfile_nonneg hτ (fun _ ↦ le_rfl)
    (by rwa [bwdThreshold_zero_vec N β hβ.ne' τ])
  have htraj : IsDFTrajectory R β ν τ (0 : Fin N → ℝ) A_init x_traj A_traj := by
    rw [show x_traj = dfTrajX R β ν τ (0 : Fin N → ℝ) A_init from finDimTrajX_def _ _ _ _ _ _,
      show A_traj = dfTrajA R β ν τ (0 : Fin N → ℝ) A_init from finDimTrajA_def _ _ _ _ _ _]
    exact isDFTrajectory_dfTraj hN hR hν hτ (fun _ ↦ le_rfl) hAi_nn
  have htR_pos : 0 < tR := by
    rw [htR_eq_def]; linarith [mul_nonneg hν (hAi_nn (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩)]
  have hF0 : ∀ i : Fin N, firingSeq R ν τ ((0 : Fin N → ℝ) i) A_traj 0 = 0 := fun _ ↦ by simp
  have hF1 : ∀ i : Fin N, firingSeq R ν τ ((0 : Fin N → ℝ) i) A_traj 1 = tR := fun i ↦ by
    rw [firingSeq_succ, hF0 i, zero_add, zero_sub,
      htraj.init_A (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩, htR_eq_def]
  have hx_seg : ∀ t, 0 < t → t ≤ tR → ∀ i : Fin N, x_traj t i = tR - t := fun t ht0 htR i ↦ by
    have hxb := htraj.x_between_firings i 0 t (hF0 i ▸ ht0) (hF1 i ▸ htR); rwa [hF1 i] at hxb
  have hmean_eq : ∀ s ∈ Ioc (0 : ℝ) tR, meanConc (x_traj s) = tR - s := fun s hs ↦ by
    rw [meanConc_def, show ∑ i : Fin N, x_traj s i = (N : ℝ) * (tR - s) by
      simp [hx_seg s hs.1 hs.2]; ring]
    field_simp [Nat.cast_ne_zero.mpr hN.ne']
  have hA0_eq : A_traj 0 = A := by
    rw [htraj.init_A 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩]; exact bwdLinearProfile_zero _ _ _
  have hint_eq : ∫ s in (0 : ℝ)..tR, Real.exp (β * s) * meanConc (x_traj s) =
      ∫ s in (0 : ℝ)..tR, Real.exp (β * s) * (tR - s) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le htR_pos.le] at hs; rw [hmean_eq s hs])
  have hAtR : A_traj tR = syncReturnMap R β ν τ A := by
    rw [htraj.evol_A tR htR_pos.le, hA0_eq, phiFlow_def, hint_eq, ← phiFlow_def,
      phiFlow_affine hβ.ne' tR tR A, htR_eq_sync, syncReturnMap_def]
    field_simp [hβ.ne']; ring
  exact ⟨hzeroX, (finDimReturnMapA_def R β ν τ (0 : Fin N → ℝ) A).symm ▸ hAtR, htR_eq_sync,
    fun _ _ t _ htR ↦ ⟨fun ht0 ↦ hx_seg t ht0 htR, hAtR⟩⟩

/-- For `N = 1` and `A₀(τ) ≤ A`, `finDimReturnMap` agrees identically with `syncReturnMap`. -/
theorem finDimReturnMap_fin1_eq_syncReturnMap {R β ν τ A : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hA : syncA0 β τ ≤ A) :
    finDimReturnMapX R β ν τ (0 : Fin 1 → ℝ) A = 0 ∧
      finDimReturnMapA R β ν τ (0 : Fin 1 → ℝ) A = syncReturnMap R β ν τ A :=
  ⟨(finDimTraj_zero_vec_eq_sync (by decide : 0 < 1) hR hβ hν hτ hA).1,
   (finDimTraj_zero_vec_eq_sync (by decide : 0 < 1) hR hβ hν hτ hA).2.1⟩

private theorem syncReturnMap_mem_Ici {R β ν τ A : ℝ}
    (hβ : 0 < β) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hτR : τ < R) (hcond : condSync R β ν τ)
    (hA : syncA0 β τ ≤ A) : syncA0 β τ ≤ syncReturnMap R β ν τ A := by
  by_cases hle : A ≤ syncATau R β ν τ
  · rcases eq_or_lt_of_le hA with rfl | hlt
    · exact (syncA0_lt_syncReturnMap_syncA0 hβ hτ hτR).le
    · exact ((syncA0_lt_syncReturnMap_syncA0 hβ hτ hτR).trans (syncReturnMap_strictMonoOn
        hβ hν hcond (syncA0_lt_syncATau hβ hτ hτR hcond).le hle hlt)).le
  · push Not at hle; exact (syncReturnMap_lt_of_ge_syncATau hβ hν hτ hτR hcond hle.le).1.le

/-- For `N = 1`, `0 ≤ τ < R`, `condSync`, and `A₀(τ) ≤ A`, every iterate of
`finDimReturnMapIter` stays at `x = 0` and tracks `(syncReturnMap R β ν τ)^[n] A`. -/
theorem finDimReturnMapIter_fin1_eq {R β ν τ A : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hτR : τ < R)
    (hcond : condSync R β ν τ) (hA : syncA0 β τ ≤ A) :
    ∀ n : ℕ,
      (finDimReturnMapIter R β ν τ n ((0 : Fin 1 → ℝ), A)).1 = 0 ∧
        (finDimReturnMapIter R β ν τ n ((0 : Fin 1 → ℝ), A)).2 =
          (syncReturnMap R β ν τ)^[n] A := by
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    have hAn : syncA0 β τ ≤ (finDimReturnMapIter R β ν τ n ((0 : Fin 1 → ℝ), A)).2 := by
      rw [ih.2]; clear ih; induction n with
      | zero => simpa using hA
      | succ k hk =>
        rw [Function.iterate_succ_apply']; exact syncReturnMap_mem_Ici hβ hν hτ hτR hcond hk
    have hstep := finDimReturnMap_fin1_eq_syncReturnMap hR hβ hν hτ hAn
    rw [finDimReturnMapIter_succ]
    refine ⟨by dsimp only; rw [ih.1]; exact hstep.1,
      by dsimp only; rw [ih.1, hstep.2, ih.2, Function.iterate_succ_apply']⟩

/-- For `N = 1` under `condSync` and `0 ≤ τ < R`, `finDimReturnMapIter` attracts every
`A ∈ Ici (syncA0 β τ)` globally to `(0, syncAFP R β ν τ)`. -/
theorem tendsto_finDimReturnMapIter_fin1 {R β ν τ A : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hτ : 0 ≤ τ) (hτR : τ < R)
    (hcond : condSync R β ν τ) (hA : A ∈ Ici (syncA0 β τ)) :
    (∀ n : ℕ, (finDimReturnMapIter R β ν τ n ((0 : Fin 1 → ℝ), A)).1 = 0) ∧
      Tendsto (fun n ↦ (finDimReturnMapIter R β ν τ n ((0 : Fin 1 → ℝ), A)).2)
        atTop (𝓝 (syncAFP R β ν τ)) := by
  refine ⟨fun n ↦ (finDimReturnMapIter_fin1_eq hR hβ hν.le hτ hτR hcond hA n).1, ?_⟩
  rw [show (fun n ↦ (finDimReturnMapIter R β ν τ n ((0 : Fin 1 → ℝ), A)).2) =
      fun n ↦ (syncReturnMap R β ν τ)^[n] A from
    funext fun n ↦ (finDimReturnMapIter_fin1_eq hR hβ hν.le hτ hτR hcond hA n).2]
  exact tendsto_syncReturnMap_iterate hβ hν hτ hτR hcond hA

private theorem returnMapTraj_zero_vec_eq {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hτR : τ < R)
    {A : ℝ} (hA : syncA0 β τ ≤ A) :
    returnMapTrajX R β ν τ (0 : Fin N → ℝ) (bwdLinearProfile β (0 : Fin N → ℝ) A) = 0 ∧
      ∀ s ∈ Icc (-τ) 0,
        returnMapTrajA R β ν τ (0 : Fin N → ℝ) (bwdLinearProfile β (0 : Fin N → ℝ) A) s =
          bwdLinearProfile β (0 : Fin N → ℝ) (syncReturnMap R β ν τ A) s := by
  let A_init := bwdLinearProfile β (0 : Fin N → ℝ) A
  let x_traj := dfTrajX R β ν τ (0 : Fin N → ℝ) A_init
  let A_traj := dfTrajA R β ν τ (0 : Fin N → ℝ) A_init
  let tR := returnTime R ν τ A_init
  have hAi_nn : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s := bwdLinearProfile_nonneg hτ (fun _ ↦ le_rfl)
    (by rwa [bwdThreshold_zero_vec N β hβ.ne' τ])
  have htraj := isDFTrajectory_dfTraj (β := β) (x₀ := (0 : Fin N → ℝ)) hN hR hν hτ
    (fun _ ↦ le_rfl) hAi_nn
  have htR_ge : R ≤ tR := by
    dsimp [tR]; rw [returnTime_def]
    linarith [mul_nonneg hν (hAi_nn (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩)]
  have hbridge := finDimTraj_zero_vec_eq_sync hN hR hβ hν hτ hA
  have htR_eq : tR = finDimReturnTime R β ν τ (0 : Fin N → ℝ) A := by
    dsimp [tR]; rw [returnTime_def, finDimReturnTime_def]
  have htR_def : tR = R + ν * A_traj (-τ) := by
    dsimp [tR, A_traj]; rw [returnTime_def, dfTrajA_of_nonpos _ _ _ _ _ _ (neg_nonpos.mpr hτ)]
  have hF0 : ∀ i : Fin N, firingSeq R ν τ ((0 : Fin N → ℝ) i) A_traj 0 = 0 := fun _ ↦ by simp
  have hF1 : ∀ i : Fin N, firingSeq R ν τ ((0 : Fin N → ℝ) i) A_traj 1 = tR := fun i ↦ by
    rw [firingSeq_succ, hF0 i, zero_add, zero_sub, ← htR_def]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · ext i; rw [returnMapTrajX_def]; change x_traj tR i = 0; rw [← hF1 i]
    exact htraj.x_at_firingSeq hR hν i 1
  · rw [returnMapTrajA_apply]; change A_traj (tR + s) = _
    have hs₀_nn : 0 ≤ tR + s := by linarith [htR_ge, hs.1]
    have hno : ∀ j : Fin N, ∀ u ∈ Ioo (tR + s) tR, x_traj u j ≠ 0 := fun j u hu hzero ↦ by
      obtain ⟨k, hk⟩ :=
        (htraj.x_eq_zero_iff_exists_firingSeq hR hν j (hs₀_nn.trans hu.1.le)).mp hzero
      cases k with
      | zero => rw [hk, firingSeq_zero, Pi.zero_apply] at hu; linarith [hu.1, hs₀_nn]
      | succ k =>
        have hle := (firingSeq_strictMono hR hν (show (0 : ℝ) ≤ (0 : Fin N → ℝ) j from le_rfl)
          htraj.A_nonneg).monotone (Nat.succ_le_succ (Nat.zero_le k))
        rw [hF1 j] at hle; linarith [hu.2, hk]
    have hb := traj_bwdLinearProfile_of_no_firing hN htraj hR hν hs₀_nn (by linarith [hs.2]) hno
    have hx_tR : x_traj tR = 0 := funext fun i ↦ by
      have ha := htraj.x_at_firingSeq hR hν i 1
      change x_traj (firingSeq R ν τ ((0 : Fin N → ℝ) i) A_traj 1) i = 0 at ha; rwa [hF1 i] at ha
    have hA_tR : A_traj tR = syncReturnMap R β ν τ A := by
      dsimp [A_traj]; rw [← finDimTrajA_def, htR_eq, ← finDimReturnMapA_def]; exact hbridge.2.1
    change dfTrajA R β ν τ (0 : Fin N → ℝ) A_init (tR + s) = _
    rw [hb]; change bwdLinearProfile β (x_traj tR) (A_traj tR) (tR + s - tR) = _
    rw [hx_tR, hA_tR, show tR + s - tR = s by ring]

theorem returnMapTraj_congr_on_Icc {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hτR : τ < R)
    {x₀ : Fin N → ℝ} {A₁ A₂ : ℝ → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i)
    (hA₁ : ∀ s ∈ Icc (-τ) 0, 0 ≤ A₁ s) (h0 : A₁ 0 = A₂ 0)
    (hlt : ∀ i, x₀ i < τ → A₁ (x₀ i - τ) = A₂ (x₀ i - τ)) (hmτ : A₁ (-τ) = A₂ (-τ)) :
    returnMapTrajX R β ν τ x₀ A₁ = returnMapTrajX R β ν τ x₀ A₂ ∧
      ∀ s ∈ Icc (-τ) 0, returnMapTrajA R β ν τ x₀ A₁ s = returnMapTrajA R β ν τ x₀ A₂ s := by
  have htR_eq : returnTime R ν τ A₁ = returnTime R ν τ A₂ := by
    rw [returnTime_def, returnTime_def, hmτ]
  obtain ⟨hcx, hcA⟩ := dfTraj_congr_of_lt_tau (β := β) hN hR hν hτ hτR hx₀ hA₁ h0 hlt
  have htR_pos : 0 ≤ returnTime R ν τ A₁ :=
    (returnTime_pos hR hν (hA₁ (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩)).le
  refine ⟨by rw [returnMapTrajX_def, returnMapTrajX_def, ← htR_eq]; exact hcx _ htR_pos,
    fun s hs ↦ ?_⟩
  rw [returnMapTrajA_apply, returnMapTrajA_apply, ← htR_eq]
  exact hcA _ (by
    rw [returnTime_def]; linarith [mul_nonneg hν (hA₁ (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩), hs.1])

/-- For `N = 1`, `0 ≤ τ < R`, `condSync`, and `A₀(τ) ≤ A`, the full trajectory return-map
iterates `returnMapIter` agree on `x` and on `[-τ, 0]` with `finDimReturnMapIter` and
`(syncReturnMap R β ν τ)^[n] A`. -/
theorem returnMapIter_fin1_eq {R β ν τ A : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hτR : τ < R)
    (hcond : condSync R β ν τ) (hA : syncA0 β τ ≤ A) :
    ∀ n : ℕ,
      (returnMapIter R β ν τ n ((0 : Fin 1 → ℝ), bwdLinearProfile β (0 : Fin 1 → ℝ) A)).1 = 0 ∧
        (∀ s ∈ Icc (-τ) 0,
          (returnMapIter R β ν τ n ((0 : Fin 1 → ℝ), bwdLinearProfile β (0 : Fin 1 → ℝ) A)).2 s =
            bwdLinearProfile β (0 : Fin 1 → ℝ) ((syncReturnMap R β ν τ)^[n] A) s) ∧
        (returnMapIter R β ν τ n ((0 : Fin 1 → ℝ), bwdLinearProfile β (0 : Fin 1 → ℝ) A)).2 0 =
          (finDimReturnMapIter R β ν τ n ((0 : Fin 1 → ℝ), A)).2 := by
  intro n
  have hAn : ∀ k : ℕ, syncA0 β τ ≤ (syncReturnMap R β ν τ)^[k] A := fun k ↦ by
    induction k with
    | zero => simpa using hA
    | succ k hk =>
      rw [Function.iterate_succ_apply']; exact syncReturnMap_mem_Ici hβ hν hτ hτR hcond hk
  have hmain : ∀ k : ℕ,
      (returnMapIter R β ν τ k ((0 : Fin 1 → ℝ), bwdLinearProfile β (0 : Fin 1 → ℝ) A)).1 = 0 ∧
        ∀ s ∈ Icc (-τ) 0,
          (returnMapIter R β ν τ k ((0 : Fin 1 → ℝ), bwdLinearProfile β (0 : Fin 1 → ℝ) A)).2 s =
            bwdLinearProfile β (0 : Fin 1 → ℝ) ((syncReturnMap R β ν τ)^[k] A) s := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      let pn := returnMapIter R β ν τ k ((0 : Fin 1 → ℝ), bwdLinearProfile β (0 : Fin 1 → ℝ) A)
      let B_k := bwdLinearProfile β (0 : Fin 1 → ℝ) ((syncReturnMap R β ν τ)^[k] A)
      have hB_nn : ∀ s ∈ Icc (-τ) 0, 0 ≤ B_k s := bwdLinearProfile_nonneg hτ (fun _ ↦ le_rfl)
        (by rw [bwdThreshold_fin1_zero hβ.ne' τ]; exact hAn k)
      have hcong := returnMapTraj_congr_on_Icc (β := β) (by decide : 0 < 1) hR hν hτ hτR
        (x₀ := (0 : Fin 1 → ℝ)) (A₁ := pn.2) (A₂ := B_k) (fun _ ↦ le_rfl)
        (fun s hs ↦ by rw [ih.2 s hs]; exact hB_nn s hs)
        (ih.2 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩)
        (fun i _ ↦ by
          have h0 : (0 : Fin 1 → ℝ) i = 0 := rfl
          rw [h0, zero_sub]; exact ih.2 (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩)
        (ih.2 (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩)
      have hstep := returnMapTraj_zero_vec_eq (by decide : 0 < 1) hR hβ hν hτ hτR (hAn k)
      rw [returnMapIter_succ]
      refine ⟨by dsimp only; rw [ih.1, hcong.1, hstep.1], fun s hs ↦ by
        dsimp only; rw [ih.1, hcong.2 s hs, hstep.2 s hs, Function.iterate_succ_apply']⟩
  refine ⟨(hmain n).1, (hmain n).2, ?_⟩
  rw [(hmain n).2 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩, bwdLinearProfile_zero,
    (finDimReturnMapIter_fin1_eq hR hβ hν hτ hτR hcond hA n).2]

/-- `(0, syncAFP)` is a fixed point of `finDimReturnMap` for every `N ≥ 1`. -/
theorem finDimReturnMap_syncFP {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hτ : 0 ≤ τ) (hτR : τ < R)
    (hcond : condSync R β ν τ) :
    finDimReturnMapX R β ν τ (0 : Fin N → ℝ) (syncAFP R β ν τ) = 0 ∧
      finDimReturnMapA R β ν τ (0 : Fin N → ℝ) (syncAFP R β ν τ) = syncAFP R β ν τ := by
  have hbridge := finDimTraj_zero_vec_eq_sync hN hR hβ hν.le hτ
    (syncAFP_mem_Ioo hβ hν hτ hτR hcond).1.le
  exact ⟨hbridge.1, hbridge.2.1.trans (syncAFP_eq hβ hν hτ hτR hcond)⟩

/-- `(0, bwdLinearProfile β 0 (syncAFP))` is a fixed point of the trajectory return map
`(returnMapTrajX, returnMapTrajA)` on `[-τ, 0]` for every `N ≥ 1`. -/
theorem returnMapTraj_syncFP {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hτ : 0 ≤ τ) (hτR : τ < R)
    (hcond : condSync R β ν τ) :
    returnMapTrajX R β ν τ (0 : Fin N → ℝ)
        (bwdLinearProfile β (0 : Fin N → ℝ) (syncAFP R β ν τ)) = 0 ∧
      ∀ s ∈ Icc (-τ) 0,
        returnMapTrajA R β ν τ (0 : Fin N → ℝ)
            (bwdLinearProfile β (0 : Fin N → ℝ) (syncAFP R β ν τ)) s =
          bwdLinearProfile β (0 : Fin N → ℝ) (syncAFP R β ν τ) s := by
  have hstep := returnMapTraj_zero_vec_eq hN hR hβ hν.le hτ hτR
    (syncAFP_mem_Ioo hβ hν hτ hτR hcond).1.le
  exact ⟨hstep.1, fun s hs ↦ by rw [hstep.2 s hs, syncAFP_eq hβ hν hτ hτR hcond]⟩

end Papers.arxiv_2405_07752
