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

public import Papers.arxiv_2405_07752.SyncBridge

/-!
# Instability of the Synchronized Periodic Orbit at Zero Delay (Section 3.2)

This module formalizes Proposition 3.1(i) (`MAINRES` (i)) from Section 3.2 of Bastien Fernandez and
Matteo Tanzi, *Feedback-delay dependence of the stability of cluster periodic orbits in populations
of degrade-and-fire oscillators with common activator* (`arXiv:2405.07752v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2405_07752.prop_sync_unstable_tau_zero`: Proposition 3.1(i) (`MAINRES` (i)),
  instability of `(0, ..., 0, syncAFP)` in `(ℝ⁺)^N` at `τ = 0` for every `N ≥ 2`.
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral Topology
open scoped NNReal

/-! ### Proposition 3.1(i) (`MAINRES` (i)): Instability at `τ = 0` for Every `N ≥ 2` -/

private theorem twoCluster_step_tau_zero {R β ν y A : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β)
    (hy_pos : 0 < y) (hy_lt : y < R) (hA : A ∈ Icc 0 (aMax R β ν)) :
    let x : Fin N → ℝ := fun i ↦ if i.1 = 0 then y else 0
    let c : ℝ := ((N - 1 : ℝ) / N) * (R + ν * A) + y / N
    (∀ i : Fin N, i.1 ≠ 0 → finDimReturnMapX R β ν 0 x A i = 0) ∧
      finDimReturnMapX R β ν 0 x A ⟨0, by omega⟩ =
        y + ν * (((c - β * A) / β + 1 / β ^ 2) * (1 - Real.exp (-β * y)) - y / β) ∧
      finDimReturnMapA R β ν 0 x A ∈ Icc 0 (aMax R β ν) := by
  intro x c
  have hN_pos : 0 < N := by omega
  let A_init := bwdLinearProfile β x A
  let x_traj := finDimTrajX R β ν 0 x A; let A_traj := finDimTrajA R β ν 0 x A
  have hx_Q : ∀ i : Fin N, x i ∈ Icc 0 (R + ν * aMax R β ν) := fun i ↦ by
    have hmax_nn := (aMax_pos hR hνβ).le
    dsimp [x]; split_ifs
    · exact ⟨hy_pos.le, by linarith [mul_nonneg hν.le hmax_nn]⟩
    · exact ⟨le_rfl, by linarith [mul_nonneg hν.le hmax_nn]⟩
  have hA_Q : ∀ s ∈ Icc (-0 : ℝ) 0, A_init s ∈ Icc 0 (aMax R β ν) := fun s hs ↦ by
    obtain rfl : s = 0 := le_antisymm hs.2 (by linarith [hs.1])
    dsimp [A_init]; rw [bwdLinearProfile_zero]; exact hA
  have htraj : IsDFTrajectory R β ν 0 x A_init x_traj A_traj := by
    rw [show x_traj = dfTrajX R β ν 0 x A_init from finDimTrajX_def _ _ _ _ _ _,
      show A_traj = dfTrajA R β ν 0 x A_init from finDimTrajA_def _ _ _ _ _ _]
    exact isDFTrajectory_dfTraj hN_pos hR hν.le le_rfl
      (fun i ↦ (hx_Q i).1) (fun s hs ↦ (hA_Q s (by simpa using hs)).1)
  have hbox := dfTraj_mem_box hN_pos hR hν hνβ le_rfl hx_Q (fun s hs ↦ hA_Q s (by simpa using hs))
  have hretA_mem : finDimReturnMapA R β ν 0 x A ∈ Icc 0 (aMax R β ν) := by
    rw [finDimReturnMapA_def, finDimTrajA_def]; refine hbox.2 _ ?_
    rw [finDimReturnTime_def, neg_zero, bwdLinearProfile_zero]; linarith [mul_nonneg hν.le hA.1]
  have hA0_eq : A_traj 0 = A := by
    rw [htraj.init_A 0 ⟨neg_nonpos.mpr le_rfl, le_rfl⟩]; exact bwdLinearProfile_zero _ _ _
  have hmean_eq : ∀ s ∈ Ioc (0 : ℝ) y, meanConc (x_traj s) = c - s := fun s hs ↦ by
    have h0 : x_traj s ⟨0, hN_pos⟩ = y - s := by
      have hx0 : x ⟨0, hN_pos⟩ = y := by simp [x]
      exact (htraj.x_before_first ⟨0, hN_pos⟩ s hs.1.le (hx0 ▸ hs.2)).trans (by rw [hx0])
    have hrest : ∀ i : Fin N, i ≠ ⟨0, hN_pos⟩ → x_traj s i = R + ν * A - s := fun i hne ↦ by
      have hi0 : i.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
      have hxi : x i = 0 := by simp [x, hi0]
      have hF0 : firingSeq R ν 0 (x i) A_traj 0 = 0 := by rw [firingSeq_zero, hxi]
      have hF1 : firingSeq R ν 0 (x i) A_traj 1 = R + ν * A := by
        rw [firingSeq_succ, hF0, zero_add, sub_zero, hA0_eq]
      have hxb := htraj.x_between_firings i 0 s (by rw [hF0]; exact hs.1)
        (by rw [hF1]; linarith [hs.2, mul_nonneg hν.le hA.1])
      rwa [hF1] at hxb
    have hsum_erase := Finset.add_sum_erase Finset.univ (fun i : Fin N ↦ x_traj s i)
      (Finset.mem_univ ⟨0, hN_pos⟩)
    have hsum_rest : ∑ i ∈ Finset.univ.erase ⟨0, hN_pos⟩, x_traj s i =
        ((N - 1 : ℕ) : ℝ) * (R + ν * A - s) := by
      rw [Finset.sum_congr rfl fun i hi ↦ hrest i (Finset.mem_erase.mp hi).1, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [meanConc_def, ← hsum_erase, h0, hsum_rest, Nat.cast_sub (by omega), Nat.cast_one]
    dsimp [c]; field_simp [Nat.cast_ne_zero.mpr hN_pos.ne']; ring
  have hint_eq : ∫ s in (0 : ℝ)..y, Real.exp (β * s) * meanConc (x_traj s) =
      ∫ s in (0 : ℝ)..y, Real.exp (β * s) * (c - s) :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le hy_pos.le] at hs; rw [hmean_eq s hs])
  have hAy : finDimTrajA R β ν 0 x A y =
      A * Real.exp (-β * y) + (c / β + 1 / β ^ 2) * (1 - Real.exp (-β * y)) - y / β := by
    change A_traj y = _
    rw [htraj.evol_A y hy_pos.le, hA0_eq, phiFlow_def, hint_eq, ← phiFlow_def,
      phiFlow_affine hβ.ne' c y A]
  refine ⟨fun i hi0 ↦ ?_, ?_, hretA_mem⟩
  · have hxi : x i = 0 := by simp [x, hi0]
    rw [finDimReturnMapX_of_le_tau R β ν 0 x A (i := i) (by rw [hxi]), hxi]; simp
  · rw [finDimReturnMapX_apply, neg_zero, bwdLinearProfile_zero,
      show x ⟨0, hN_pos⟩ = y by simp [x], sub_zero, hAy]
    field_simp [hβ.ne']; ring

private theorem twoCluster_prefixSupNorm {N : ℕ} (hN : 2 ≤ N) {y : ℝ} (hy : 0 ≤ y) :
    prefixSupNorm (N - 1) (Nat.sub_le N 1) (fun i : Fin N ↦ if i.1 = 0 then y else 0) = y := by
  let x : Fin N → ℝ := fun i ↦ if i.1 = 0 then y else 0
  refine le_antisymm ((prefixSupNorm_le_iff _ hy).mpr fun i ↦ by
    dsimp [x]; split_ifs <;> simp [abs_of_nonneg hy, hy]) ?_
  simpa [x, abs_of_nonneg hy] using abs_le_prefixSupNorm (Nat.sub_le N 1) x ⟨0, by omega⟩

private theorem returnMapTraj_tau_zero_eq {R β ν : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ} (hx₀_Q : ∀ i, x₀ i ∈ Icc 0 (R + ν * aMax R β ν))
    (hA0_mem : A_init 0 ∈ Icc 0 (aMax R β ν))
    (hx₀_last : x₀ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0) (hmax_lt : maxConc hN x₀ < R) :
    returnMapTrajX R β ν 0 x₀ A_init = finDimReturnMapX R β ν 0 x₀ (A_init 0) ∧
      returnMapTrajA R β ν 0 x₀ A_init 0 = finDimReturnMapA R β ν 0 x₀ (A_init 0) := by
  have hνβ : ν < β := condOrder_lt_beta hR hβ hcond
  have hcong := returnMapTraj_congr_on_Icc (β := β) hN hR hν.le le_rfl hR (fun i ↦ (hx₀_Q i).1)
    (fun s hs ↦ by obtain rfl : s = 0 := le_antisymm hs.2 (by linarith [hs.1]); exact hA0_mem.1)
    (bwdLinearProfile_zero β x₀ (A_init 0)).symm (fun i hxi ↦ by linarith [(hx₀_Q i).1])
    (by rw [neg_zero]; exact (bwdLinearProfile_zero β x₀ (A_init 0)).symm)
  have hbwd_Q : ∀ s ∈ Icc (-0 : ℝ) 0, bwdLinearProfile β x₀ (A_init 0) s ∈ Icc 0 (aMax R β ν) :=
    fun s hs ↦ by obtain rfl : s = 0 := le_antisymm hs.2 (by linarith [hs.1]); simpa using hA0_mem
  have hbwd_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
      (bwdLinearProfile β x₀ (A_init 0)) (Icc (-0 : ℝ) 0) := fun s hs t ht ↦ by
    obtain rfl : s = 0 := le_antisymm hs.2 (by linarith [hs.1])
    obtain rfl : t = 0 := le_antisymm ht.2 (by linarith [ht.1]); simp
  have hmax_rt : maxConc hN x₀ < finDimReturnTime R β ν 0 x₀ (A_init 0) := by
    rw [finDimReturnTime_def, neg_zero, bwdLinearProfile_zero]
    linarith [mul_nonneg hν.le hA0_mem.1]
  have hfd := finDimReturnMap_eq_traj_of_no_firing hN hR hν hνβ hcond le_rfl
    hx₀_Q hbwd_Q hbwd_lip hx₀_last hmax_rt
  exact ⟨hcong.1.trans hfd.1, (hcong.2 0 ⟨neg_nonpos.mpr le_rfl, le_rfl⟩).trans hfd.2⟩

private theorem twoCluster_grow_tau_zero {R β ν y A : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β)
    (hA_FP_lt : syncAFP R β ν 0 < R / (2 * β - ν))
    {δ₀ : ℝ} (hδ₀_R : δ₀ < R / 2)
    (hδ₀_β : δ₀ ≤ ((1 / 2) * (R + ν * syncAFP R β ν 0) - β * syncAFP R β ν 0) / (2 * β))
    (hδ₀_C : δ₀ ≤ ((1 / 2) * (R + ν * syncAFP R β ν 0) - β * syncAFP R β ν 0) /
      (4 * (((2 * R + ν * aMax R β ν) * β + 1) / 2)))
    (hy_pos : 0 < y) (hy_δ : y < δ₀) (hA_δ : |A - syncAFP R β ν 0| < δ₀)
    (hδ₀_FP : δ₀ ≤ syncAFP R β ν 0) (hδ₀_aMax : δ₀ ≤ aMax R β ν - syncAFP R β ν 0) :
    let α := (1 / 2) * (R + ν * syncAFP R β ν 0) - β * syncAFP R β ν 0
    let x : Fin N → ℝ := fun i ↦ if i.1 = 0 then y else 0
    (∀ i : Fin N, i.1 ≠ 0 → finDimReturnMapX R β ν 0 x A i = 0) ∧
      (1 + ν * α / 4) * y ≤ finDimReturnMapX R β ν 0 x A ⟨0, by omega⟩ ∧
      finDimReturnMapA R β ν 0 x A ∈ Icc 0 (aMax R β ν) := by
  intro α x; let A_FP := syncAFP R β ν 0
  let C₀ := ((2 * R + ν * aMax R β ν) * β + 1) / 2
  have hA_mem : A ∈ Icc 0 (aMax R β ν) := by rw [abs_lt] at hA_δ; exact ⟨by linarith, by linarith⟩
  have hy_R : y < R := hy_δ.trans (hδ₀_R.trans (by linarith))
  have htc := twoCluster_step_tau_zero hN hR hβ hν hνβ hy_pos hy_R hA_mem
  refine ⟨htc.1, ?_, htc.2.2⟩
  let c : ℝ := ((N - 1 : ℝ) / N) * (R + ν * A) + y / N
  have hN_half : (1 / 2 : ℝ) ≤ (N - 1 : ℝ) / N := by
    rw [le_div_iff₀ (by positivity)]; linarith [show (2 : ℝ) ≤ N from by exact_mod_cast hN]
  have hc_le : c ≤ 2 * R + ν * aMax R β ν := by
    have hN1 : (N - 1 : ℝ) / N ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hyN : y / N ≤ R := (div_le_self hy_pos.le (by exact_mod_cast (by omega : 1 ≤ N))).trans
      hy_R.le
    dsimp [c]; nlinarith [mul_nonneg hν.le hA_mem.1, hA_mem.2]
  have hα_pos : 0 < α := by
    have h1 := (lt_div_iff₀ (by linarith)).mp hA_FP_lt; dsimp [α, A_FP]; linarith
  have hcA_ge : α / 2 ≤ c - β * A := by
    have h1 : (1 / 2) * (R + ν * A) ≤ c := by
      dsimp [c]; linarith [mul_le_mul_of_nonneg_right hN_half
        (by linarith [mul_nonneg hν.le hA_mem.1] : 0 ≤ R + ν * A),
        div_nonneg hy_pos.le (Nat.cast_nonneg N)]
    have h2 : β * δ₀ ≤ α / 2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * β)).mp hδ₀_β
      dsimp [α, A_FP]; linarith
    have h3 : (β - ν / 2) * (A - A_FP) ≤ β * δ₀ := by
      nlinarith [(abs_lt.mp hA_δ).2, show 0 < β - ν / 2 by linarith]
    dsimp [α, A_FP] at *; linarith
  have hcoef_pos : 0 < (c - β * A) / β + 1 / β ^ 2 :=
    by linarith [div_le_div_of_nonneg_right hcA_ge hβ.le,
      show 0 < (α / 2) / β + 1 / β ^ 2 by positivity]
  have hexp_lo : β * y - (β * y) ^ 2 / 2 ≤ 1 - Real.exp (-β * y) := by
    have h1 := exp_neg_le_one_sub_add_sq (mul_nonneg hβ.le hy_pos.le)
    rw [show -(β * y) = -β * y by ring] at h1; linarith
  have hterm_lo : (c - β * A) * y - ((c - β * A) / β + 1 / β ^ 2) * ((β * y) ^ 2 / 2) ≤
      ((c - β * A) / β + 1 / β ^ 2) * (1 - Real.exp (-β * y)) - y / β := by
    have hmul := mul_le_mul_of_nonneg_left hexp_lo hcoef_pos.le
    have halg : ((c - β * A) / β + 1 / β ^ 2) * (β * y - (β * y) ^ 2 / 2) - y / β =
        (c - β * A) * y - ((c - β * A) / β + 1 / β ^ 2) * ((β * y) ^ 2 / 2) := by
      field_simp [hβ.ne']; ring
    linarith
  have hquad_le : ((c - β * A) / β + 1 / β ^ 2) * ((β * y) ^ 2 / 2) ≤ C₀ * y ^ 2 := by
    have h1 : (c - β * A) / β + 1 / β ^ 2 ≤ (2 * R + ν * aMax R β ν) / β + 1 / β ^ 2 := by
      linarith [div_le_div_of_nonneg_right (by linarith [mul_nonneg hβ.le hA_mem.1] :
        c - β * A ≤ 2 * R + ν * aMax R β ν) hβ.le]
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq
      (by dsimp [C₀]; field_simp [hβ.ne'])
  have hC₀_pos : 0 < C₀ := by have := aMax_pos hR hνβ; dsimp [C₀]; positivity
  have hC₀y : C₀ * y ≤ α / 4 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 4 * C₀)).mp hδ₀_C
    have h2 : C₀ * y ≤ C₀ * δ₀ := mul_le_mul_of_nonneg_left hy_δ.le hC₀_pos.le
    dsimp [α, A_FP] at h1 ⊢; linarith
  have hdiff_ge : (α / 4) * y ≤
      ((c - β * A) / β + 1 / β ^ 2) * (1 - Real.exp (-β * y)) - y / β := by
    have hyc := mul_le_mul_of_nonneg_right hcA_ge hy_pos.le
    have hquad_y : C₀ * y ^ 2 ≤ (α / 4) * y := by nlinarith
    linarith
  rw [htc.2.1]; linarith [mul_le_mul_of_nonneg_left hdiff_ge hν.le]

private theorem twoCluster_orbit_tau_zero {R β ν y₀ δ₀ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β) (hcondO : condOrder R β ν)
    (hFP_lt_half : syncAFP R β ν 0 < R / (2 * β - ν))
    (hδ₀_R : δ₀ < R / 2) (hδ₀_FP : δ₀ ≤ syncAFP R β ν 0)
    (hδ₀_aMax : δ₀ ≤ aMax R β ν - syncAFP R β ν 0)
    (hδ₀_β : δ₀ ≤ ((1 / 2) * (R + ν * syncAFP R β ν 0) - β * syncAFP R β ν 0) / (2 * β))
    (hδ₀_C : δ₀ ≤ ((1 / 2) * (R + ν * syncAFP R β ν 0) - β * syncAFP R β ν 0) /
      (4 * (((2 * R + ν * aMax R β ν) * β + 1) / 2)))
    (hy₀_pos : 0 < y₀) (m : ℕ)
    (hm : ∀ k < m,
      prefixSupNorm (N - 1) (Nat.sub_le N 1)
          (finDimReturnMapIter R β ν 0 k
            (fun i : Fin N ↦ if i.1 = 0 then y₀ else 0, syncAFP R β ν 0)).1 < δ₀ ∧
        |(finDimReturnMapIter R β ν 0 k
            (fun i : Fin N ↦ if i.1 = 0 then y₀ else 0, syncAFP R β ν 0)).2 -
          syncAFP R β ν 0| < δ₀) :
    let hN_pos : 0 < N := by omega
    let x₀ : Fin N → ℝ := fun i ↦ if i.1 = 0 then y₀ else 0
    let A_FP := syncAFP R β ν 0
    let α := (1 / 2) * (R + ν * A_FP) - β * A_FP
    let pm := finDimReturnMapIter R β ν 0 m (x₀, A_FP)
    let qm := returnMapIter R β ν 0 m (x₀, fun _ ↦ A_FP)
    (∀ i : Fin N, i.1 ≠ 0 → pm.1 i = 0) ∧
      (1 + ν * α / 4) ^ m * y₀ ≤ pm.1 ⟨0, hN_pos⟩ ∧
      pm.2 ∈ Icc 0 (aMax R β ν) ∧ qm.1 = pm.1 ∧ qm.2 0 = pm.2 := by
  intro hN_pos x₀ A_FP α
  have hcondS : condSync R β ν 0 := (condSync_zero R β ν).mpr ⟨hR, hνβ⟩
  have hFP_pos : 0 < A_FP := syncAFP_pos hβ hν le_rfl hR hcondS
  have hFP_lt_aMax : A_FP < aMax R β ν := by
    simpa [aMax_def] using syncAFP_lt_aMax hβ hν le_rfl hR hcondS
  have hα_pos : 0 < α := by
    have h1 := (lt_div_iff₀ (by linarith)).mp hFP_lt_half; dsimp [α, A_FP]; linarith
  suffices h : ∀ k ≤ m,
      let pk := finDimReturnMapIter R β ν 0 k (x₀, A_FP)
      let qk := returnMapIter R β ν 0 k (x₀, fun _ ↦ A_FP)
      (∀ i : Fin N, i.1 ≠ 0 → pk.1 i = 0) ∧
        (1 + ν * α / 4) ^ k * y₀ ≤ pk.1 ⟨0, hN_pos⟩ ∧
        pk.2 ∈ Icc 0 (aMax R β ν) ∧ qk.1 = pk.1 ∧ qk.2 0 = pk.2 from h m le_rfl
  intro k hk; induction k with
  | zero => exact ⟨fun i hi0 ↦ by simp [x₀, hi0], by simp [x₀],
      by rw [finDimReturnMapIter_zero]; exact ⟨hFP_pos.le, hFP_lt_aMax.le⟩,
      by simp, by simp⟩
  | succ k ih =>
    have ihk := ih (Nat.le_of_lt hk)
    let pk := finDimReturnMapIter R β ν 0 k (x₀, A_FP)
    let qk := returnMapIter R β ν 0 k (x₀, fun _ ↦ A_FP)
    have hyk_pos : 0 < pk.1 ⟨0, hN_pos⟩ :=
      lt_of_lt_of_le (mul_pos (pow_pos (by positivity) k) hy₀_pos) ihk.2.1
    have hpk_form : pk.1 = fun i ↦ if i.1 = 0 then pk.1 ⟨0, hN_pos⟩ else 0 := by
      ext i; split_ifs with hi0
      · exact congrArg pk.1 (Fin.ext hi0)
      · exact ihk.1 i hi0
    have hnorm : prefixSupNorm (N - 1) (Nat.sub_le N 1) pk.1 = pk.1 ⟨0, hN_pos⟩ := by
      rw [hpk_form, twoCluster_prefixSupNorm hN hyk_pos.le]; dsimp only; simp only [ite_true]
    have hkm := hm k hk
    have hsg := twoCluster_grow_tau_zero hN hR hβ hν hνβ hFP_lt_half hδ₀_R hδ₀_β hδ₀_C hyk_pos
      (hnorm ▸ hkm.1) hkm.2 hδ₀_FP hδ₀_aMax
    have hpk_Q : ∀ i, pk.1 i ∈ Icc 0 (R + ν * aMax R β ν) := fun i ↦ by
      rw [hpk_form]; dsimp only; split_ifs <;>
        exact ⟨by positivity, by linarith [mul_nonneg hν.le (aMax_pos hR hνβ).le]⟩
    have hpk_max : maxConc hN_pos pk.1 < R := by
      rw [maxConc_def, Finset.sup'_lt_iff]; intro i _
      rw [hpk_form]; dsimp only; split_ifs <;> linarith [hnorm ▸ hkm.1, hδ₀_R]
    have htr := returnMapTraj_tau_zero_eq (x₀ := pk.1) (A_init := qk.2) hN_pos hR hβ hν hcondO
      hpk_Q (by dsimp [qk, pk]; rw [ihk.2.2.2.2]; exact ihk.2.2.1)
      (ihk.1 ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ (by dsimp only; omega)) hpk_max
    rw [finDimReturnMapIter_succ, returnMapIter_succ]
    refine ⟨by dsimp only; rw [hpk_form]; exact hsg.1, ?_,
      by dsimp only; rw [hpk_form]; exact hsg.2.2,
      by dsimp only; rw [ihk.2.2.2.1, ← ihk.2.2.2.2]; exact htr.1,
      by dsimp only; rw [ihk.2.2.2.1, ← ihk.2.2.2.2]; exact htr.2⟩
    dsimp only; rw [hpk_form, show (1 + ν * α / 4) ^ (k + 1) * y₀ =
      (1 + ν * α / 4) * ((1 + ν * α / 4) ^ k * y₀) by ring]
    exact le_trans (mul_le_mul_of_nonneg_left ihk.2.1 (by positivity)) hsg.2.1

/-- **Proposition 3.1(i) (`MAINRES` (i))**: at `τ = 0`, for every `N ≥ 2`, the synchronized fixed
point `(0, ..., 0, syncAFP R β ν 0)` is unstable in `(ℝ⁺)^N`, both for `finDimReturnMapIter` and
for the continuous-time trajectory return map `returnMapIter` along the 2-cluster perturbation
`(y, 0, ..., 0, syncAFP R β ν 0)`. -/
theorem prop_sync_unstable_tau_zero {R β ν : ℝ} {N : ℕ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcondS : condSync R β ν 0)
    (hcondO : condOrder R β ν) (hN : 2 ≤ N) :
    let hN_pos : 0 < N := by omega
    let A_FP := syncAFP R β ν 0
    ∃ δ₀ > 0, δ₀ < R / 2 ∧
      ∀ ε > 0, ∃ (x₀ : Fin N → ℝ) (A₀ : ℝ),
        x₀ ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ = 0 ∧
        (∀ i, 0 ≤ x₀ i) ∧ 0 ≤ A₀ ∧
        (∀ i, x₀ i ∈ Icc 0 (R + ν * aMax R β ν)) ∧ A₀ ∈ Icc 0 (aMax R β ν) ∧
        maxConc hN_pos x₀ + minConc hN_pos x₀ < R - 0 ∧
        bwdThreshold β 0 x₀ ≤ A₀ ∧
        prefixSupNorm (N - 1) (Nat.sub_le N 1) x₀ < ε ∧ |A₀ - A_FP| < ε ∧
        ∃ n : ℕ,
          (δ₀ ≤ prefixSupNorm (N - 1) (Nat.sub_le N 1)
              (finDimReturnMapIter R β ν 0 n (x₀, A₀)).1 ∨
            δ₀ ≤ |(finDimReturnMapIter R β ν 0 n (x₀, A₀)).2 - A_FP|) ∧
          (δ₀ ≤ prefixSupNorm (N - 1) (Nat.sub_le N 1)
              (returnMapIter R β ν 0 n (x₀, fun _ ↦ A₀)).1 ∨
            δ₀ ≤ |(returnMapIter R β ν 0 n (x₀, fun _ ↦ A₀)).2 0 - A_FP|) := by
  intro hN_pos A_FP
  have hνβ : ν < β := (condSync_zero R β ν).mp hcondS |>.2
  have hFP_pos : 0 < A_FP := syncAFP_pos hβ hν le_rfl hR hcondS
  have hFP_lt_aMax : A_FP < aMax R β ν := by
    simpa [aMax_def] using syncAFP_lt_aMax hβ hν le_rfl hR hcondS
  have hFP_lt_half : A_FP < R / (2 * β - ν) := syncAFP_zero_lt_half hR hβ hν hνβ
  let α : ℝ := (1 / 2) * (R + ν * A_FP) - β * A_FP
  have hα_pos : 0 < α := by
    have h1 := (lt_div_iff₀ (by linarith)).mp hFP_lt_half; dsimp [α]; linarith
  let C₀ : ℝ := ((2 * R + ν * aMax R β ν) * β + 1) / 2
  have hC₀_pos : 0 < C₀ := by have ha := aMax_pos hR hνβ; dsimp [C₀]; positivity
  let δ₀ : ℝ := min (R / 4) (min (min A_FP (aMax R β ν - A_FP))
    (min (α / (2 * β)) (α / (4 * C₀))))
  have hδ₀_pos : 0 < δ₀ := by
    have : 0 < aMax R β ν - A_FP := sub_pos.mpr hFP_lt_aMax; dsimp [δ₀]; positivity
  have hδ₀_R : δ₀ < R / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hδ₀_FP : δ₀ ≤ A_FP := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₀_aMax : δ₀ ≤ aMax R β ν - A_FP :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ₀_β : δ₀ ≤ α / (2 * β) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₀_C : δ₀ ≤ α / (4 * C₀) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ₀, hδ₀_pos, hδ₀_R, fun ε hε ↦ ?_⟩
  let y₀ : ℝ := min (ε / 2) (δ₀ / 2)
  have hy₀_pos : 0 < y₀ := by dsimp [y₀]; positivity
  have hy₀_R : y₀ < R := (min_le_right _ _).trans_lt (by linarith)
  let x₀ : Fin N → ℝ := fun i ↦ if i.1 = 0 then y₀ else 0
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩
  have hx₀_last : x₀ iLast = 0 := by dsimp [x₀, iLast]; simp [show N - 1 ≠ 0 by omega]
  have hx₀_nn : ∀ i, 0 ≤ x₀ i := fun i ↦ by dsimp [x₀]; split_ifs <;> linarith
  have hx₀_Q : ∀ i, x₀ i ∈ Icc 0 (R + ν * aMax R β ν) := fun i ↦
    ⟨hx₀_nn i, by have ha_nn := (aMax_pos hR hνβ).le; dsimp [x₀]; split_ifs <;>
      linarith [mul_nonneg hν.le ha_nn]⟩
  have hmax_lt_R : maxConc hN_pos x₀ < R := by
    rw [maxConc_def, Finset.sup'_lt_iff]; intro i _; dsimp [x₀]; split_ifs <;> linarith
  have hmin0 : minConc hN_pos x₀ = 0 := le_antisymm
    ((minConc_le hN_pos x₀ iLast).trans hx₀_last.le) ((le_minConc_iff hN_pos).mpr hx₀_nn)
  refine ⟨x₀, A_FP, hx₀_last, hx₀_nn, hFP_pos.le, hx₀_Q, ⟨hFP_pos.le, hFP_lt_aMax.le⟩,
    by rw [hmin0, add_zero, sub_zero]; exact hmax_lt_R,
    by rw [bwdThreshold_def, intervalIntegral.integral_same]; exact hFP_pos.le,
    by rw [twoCluster_prefixSupNorm hN hy₀_pos.le]
       exact (min_le_left _ _).trans_lt (by linarith),
    by simpa using hε, ?_⟩
  have hex_fin : ∃ n : ℕ,
      δ₀ ≤ prefixSupNorm (N - 1) (Nat.sub_le N 1)
          (finDimReturnMapIter R β ν 0 n (x₀, A_FP)).1 ∨
        δ₀ ≤ |(finDimReturnMapIter R β ν 0 n (x₀, A_FP)).2 - A_FP| := by
    by_contra hall; push Not at hall
    have htend : Tendsto (fun n : ℕ ↦ (1 + ν * α / 4) ^ n * y₀) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt
        (by linarith [mul_pos hν hα_pos])).atTop_mul_const hy₀_pos
    obtain ⟨n, hn⟩ := (Tendsto.eventually_ge_atTop htend δ₀).exists
    have hin := twoCluster_orbit_tau_zero hN hR hβ hν hνβ hcondO hFP_lt_half hδ₀_R hδ₀_FP
      hδ₀_aMax hδ₀_β hδ₀_C hy₀_pos n fun k _ ↦ hall k
    have hyn_pos : 0 < (finDimReturnMapIter R β ν 0 n (x₀, A_FP)).1 ⟨0, hN_pos⟩ :=
      lt_of_lt_of_le (mul_pos (pow_pos (by positivity) n) hy₀_pos) hin.2.1
    have hpn_form : (finDimReturnMapIter R β ν 0 n (x₀, A_FP)).1 = fun i ↦
        if i.1 = 0 then (finDimReturnMapIter R β ν 0 n (x₀, A_FP)).1 ⟨0, hN_pos⟩ else 0 := by
      ext i; split_ifs with hi0
      · exact congrArg (finDimReturnMapIter R β ν 0 n (x₀, A_FP)).1 (Fin.ext hi0)
      · exact hin.1 i hi0
    have hnorm : prefixSupNorm (N - 1) (Nat.sub_le N 1)
        (finDimReturnMapIter R β ν 0 n (x₀, A_FP)).1 =
        (finDimReturnMapIter R β ν 0 n (x₀, A_FP)).1 ⟨0, hN_pos⟩ := by
      rw [hpn_form, twoCluster_prefixSupNorm hN hyn_pos.le]; dsimp only; simp only [ite_true]
    linarith [(hall n).1, hnorm, hin.2.1, hn]
  classical
  let n := Nat.find hex_fin
  have hagree := twoCluster_orbit_tau_zero hN hR hβ hν hνβ hcondO hFP_lt_half hδ₀_R hδ₀_FP
    hδ₀_aMax hδ₀_β hδ₀_C hy₀_pos n fun k hk ↦ by
    have hk_not := Nat.find_min hex_fin hk; push Not at hk_not; exact hk_not
  refine ⟨n, Nat.find_spec hex_fin, ?_⟩
  rw [hagree.2.2.2.1, hagree.2.2.2.2]
  exact Nat.find_spec hex_fin

end Papers.arxiv_2405_07752
