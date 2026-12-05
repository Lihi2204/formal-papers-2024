module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Fernandez, Matteo Tanzi,
   "Feedback-delay dependence of the stability of cluster periodic orbits in populations of
   degrade-and-fire oscillators with common activator", arXiv:2405.07752,
   https://arxiv.org/abs/2405.07752v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Papers.arxiv_2405_07752.PartSyncDefs
public import Papers.arxiv_2405_07752.SyncBridge

/-!
# Stability Criterion for Partially Synchronized Orbits (Section 4.3)

This module formalizes Lemma 4.2 (`STABCRIT`) of Bastien Fernandez
and Matteo Tanzi, *Feedback-delay dependence of the stability of cluster periodic orbits in
populations of degrade-and-fire oscillators with common activator* (`arXiv:2405.07752v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07752.IsPartSyncFixedPoint.A_eq_bwdLinearProfile_of_no_firing`: backward
  linear-profile reconstruction of `AFP|_{[-τ, 0]}` when no firing occurs in `[T_FP - τ, T_FP]`.
* `Papers.arxiv_2405_07752.meanConc_clusterExpand_le_max`,
  `Papers.arxiv_2405_07752.smearEmbed`, `Papers.arxiv_2405_07752.smearProj`,
  `Papers.arxiv_2405_07752.clusterExpand_smearEmbed`,
  `Papers.arxiv_2405_07752.returnMapClusterIter_smearEmbed`,
  `Papers.arxiv_2405_07752.supNormShiftDiff_zero_tau`: smearing embeddings and helpers.
* `Papers.arxiv_2405_07752.lemma_stabcrit`,
  `Papers.arxiv_2405_07752.lemma_stabcrit_of_oneStep`: Lemma 4.2 (`STABCRIT`).

## Source correspondence

* Section 4.3 (`STABCRIT`, lines 487–578): `lemma_stabcrit`, `lemma_stabcrit_of_oneStep`.
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral Topology
open scoped NNReal

/-! ### 1. Backward Profile Reconstruction, Mean Bounds, and Smearing Embeddings -/

private theorem returnMapTrajA_eq_bwdLinearProfile_of_max_lt {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν) (hτ : 0 ≤ τ)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    (hx₀_Q : ∀ i, x₀ i ∈ Icc 0 (R + ν * aMax R β ν))
    (hA_Q : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν))
    (hA_lip : LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A_init (Icc (-τ) 0))
    (hx₀_last : x₀ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hno : maxConc hN x₀ < returnTime R ν τ A_init - τ) :
    ∀ s ∈ Icc (-τ) 0,
      returnMapTrajA R β ν τ x₀ A_init s =
        bwdLinearProfile β (returnMapTrajX R β ν τ x₀ A_init)
          (returnMapTrajA R β ν τ x₀ A_init 0) s := by
  have hνβ := condOrder_lt_beta hR hβ hcond
  have hLipNN : Real.toNNReal (β * aMax R β ν) =
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR hνβ).le⟩ :=
    Real.toNNReal_of_nonneg (mul_nonneg hβ.le (aMax_pos hR hνβ).le)
  let x := dfTrajX R β ν τ x₀ A_init
  let A := dfTrajA R β ν τ x₀ A_init
  let tR := returnTime R ν τ A_init
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ
    (fun i ↦ (hx₀_Q i).1) (fun s hs ↦ (hA_Q s hs).1)
  have hord := firingMap_order_preserved hN hR hν hνβ hcond hτ htraj hx₀_Q hA_Q
    (hLipNN ▸ hA_lip) hx₀_last (by rw [← returnTime_def]; linarith)
  intro s hs
  have hs₀_nn : 0 ≤ tR + s := by
    have h0 : 0 ≤ maxConc hN x₀ := (hx₀_Q ⟨0, hN⟩).1.trans (le_maxConc hN x₀ ⟨0, hN⟩)
    linarith [hs.1]
  have hno_u : ∀ j : Fin N, ∀ u ∈ Ioo (tR + s) tR, x u j ≠ 0 := fun j u hu hzero ↦ by
    obtain ⟨k, hk⟩ :=
      (htraj.x_eq_zero_iff_exists_firingSeq hR hν.le j (hs₀_nn.trans hu.1.le)).mp hzero
    cases k with
    | zero =>
      rw [hk, firingSeq_zero] at hu
      linarith [le_maxConc hN x₀ j, hs.1, hu.1]
    | succ k =>
      have hge := (firingSeq_strictMono hR hν.le (hx₀_Q j).1 htraj.A_nonneg).monotone
        (Nat.succ_le_succ (Nat.zero_le k))
      have h1 := (hord.1 j).2.1
      rw [← returnTime_def] at h1
      linarith [hu.2, hk]
  have hb := traj_bwdLinearProfile_of_no_firing hN htraj hR hν.le hs₀_nn (by linarith [hs.2]) hno_u
  simpa [returnMapTrajA_apply, returnMapTrajX_def, x, A, tR, add_sub_cancel_left] using hb

/-- When no oscillator fires on `[T_FP - τ, T_FP]` along the periodic orbit of a partially
synchronized fixed point, `AFP` coincides on `[-τ, 0]` with `bwdLinearProfile`. -/
theorem IsPartSyncFixedPoint.A_eq_bwdLinearProfile_of_no_firing {R β ν τ : ℝ} {N K : ℕ}
    {hK : 0 < K} {c : ClusterDist N K} {yFP : Fin K → ℝ} {AFP : ℝ → ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν) (hτ : 0 ≤ τ)
    (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP)
    (hno_fire : yFP ⟨0, hK⟩ < returnTime R ν τ AFP - τ) :
    ∀ s ∈ Icc (-τ) 0, AFP s = bwdLinearProfile β (clusterExpand c yFP) (AFP 0) s := by
  have hN := c.N_pos hK
  have hmax : maxConc hN (clusterExpand c yFP) < returnTime R ν τ AFP - τ := by
    rw [maxConc_clusterExpand hK, hFP.maxConc_eq]; exact hno_fire
  have hb := returnMapTrajA_eq_bwdLinearProfile_of_max_lt hN hR hβ hν hcond hτ
    (clusterExpand_mem_Icc hFP.y_mem_box) hFP.A_mem_box hFP.A_lip
    (by rw [clusterExpand_last hK hN, hFP.last_zero]) hmax
  have h1 := returnMapClusterIter_eq_returnMapIter (β := β) hK hR hν.le hτ c
    hFP.y_nonneg hFP.A_nonneg_init 1
  have hx_eq : returnMapTrajX R β ν τ (clusterExpand c yFP) AFP = clusterExpand c yFP := by
    simpa [returnMapIter_succ, returnMapClusterIter_succ, hFP.fixed_y] using h1.1
  have hA0 : returnMapTrajA R β ν τ (clusterExpand c yFP) AFP 0 = AFP 0 := by
    simpa [returnMapClusterA_def] using hFP.fixed_A 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩
  intro s hs
  have hAs : returnMapTrajA R β ν τ (clusterExpand c yFP) AFP s = AFP s := by
    simpa [returnMapClusterA_def] using hFP.fixed_A s hs
  have h := hb s hs
  rwa [hAs, hx_eq, hA0] at h

theorem meanConc_clusterExpand_le_max {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    (y : Fin K → ℝ) : meanConc (clusterExpand c y) ≤ maxConc hK y :=
  meanConc_le_of_forall_le (c.N_pos hK) fun i ↦ by
    rw [clusterExpand_apply]; exact le_maxConc hK y (clusterAssign c i)

/-- Embed a `K`-cluster vector `y` (vanishing at `K - 1`) into a finer `K'`-cluster space
(`K < K'`) by setting coordinates `≥ K - 1` to `0`. -/
def smearEmbed {K K' : ℕ} (_hKlt : K < K') (y : Fin K → ℝ) (j : Fin K') : ℝ :=
  if hj : j.1 < K - 1 then y ⟨j.1, by omega⟩ else 0

theorem smearEmbed_def {K K' : ℕ} (hKlt : K < K') (y : Fin K → ℝ) (j : Fin K') :
    smearEmbed hKlt y j = if hj : j.1 < K - 1 then y ⟨j.1, by omega⟩ else 0 := by rfl

theorem smearEmbed_of_lt {K K' : ℕ} (hKlt : K < K') (y : Fin K → ℝ) {j : Fin K'}
    (hj : j.1 < K - 1) : smearEmbed hKlt y j = y ⟨j.1, by omega⟩ := by
  rw [smearEmbed_def]; simp [hj]

theorem smearEmbed_of_ge {K K' : ℕ} (hKlt : K < K') (y : Fin K → ℝ) {j : Fin K'}
    (hj : K - 1 ≤ j.1) : smearEmbed hKlt y j = 0 := by
  rw [smearEmbed_def, dite_eq_right_iff]; exact fun h ↦ absurd h (not_lt.mpr hj)

theorem smearEmbed_nonneg {K K' : ℕ} (hKlt : K < K') {y : Fin K → ℝ}
    (hy : ∀ k, 0 ≤ y k) (j : Fin K') : 0 ≤ smearEmbed hKlt y j := by
  rw [smearEmbed_def]; split_ifs
  · exact hy _
  · exact le_rfl

/-- Project a smeared `K'`-cluster vector `y'` back to `Fin K → ℝ` by preserving coordinates
`< K - 1` and setting coordinate `K - 1` to `0`. -/
def smearProj {K K' : ℕ} (hKlt : K < K') (y' : Fin K' → ℝ) (k : Fin K) : ℝ :=
  if k.1 < K - 1 then y' ⟨k.1, k.isLt.trans hKlt⟩ else 0

theorem smearProj_def {K K' : ℕ} (hKlt : K < K') (y' : Fin K' → ℝ) (k : Fin K) :
    smearProj hKlt y' k = if k.1 < K - 1 then y' ⟨k.1, k.isLt.trans hKlt⟩ else 0 := by rfl

theorem smearProj_last {K K' : ℕ} (hK : 0 < K) (hKlt : K < K') (y' : Fin K' → ℝ) :
    smearProj hKlt y' ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0 := by
  rw [smearProj_def]; simp

theorem smearProj_nonneg {K K' : ℕ} (hKlt : K < K') {y' : Fin K' → ℝ}
    (hy' : ∀ k, 0 ≤ y' k) (k : Fin K) : 0 ≤ smearProj hKlt y' k := by
  rw [smearProj_def]; split_ifs
  · exact hy' _
  · exact le_rfl

theorem clusterExpand_smearEmbed {N K K' : ℕ} (hK : 0 < K)
    {c : ClusterDist N K} {c' : ClusterDist N K'} (hsm : IsSmearing c c')
    {y : Fin K → ℝ} (hy : y ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0) :
    clusterExpand c' (smearEmbed hsm.lt y) = clusterExpand c y := by
  ext i; rw [clusterExpand_apply, clusterExpand_apply]
  by_cases hi : (clusterAssign c i).1 < K - 1
  · rw [clusterAssign_eq_of_isSmearing_lt hsm hi, smearEmbed_of_lt hsm.lt y hi]
  · have hge := clusterAssign_ge_of_isSmearing_ge hsm (Nat.le_of_not_lt hi)
    rw [smearEmbed_of_ge hsm.lt y hge,
      show clusterAssign c i = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ from Fin.ext (by dsimp; omega),
      hy]

theorem returnMapClusterIter_smearEmbed {N K K' : ℕ} (hK : 0 < K)
    {R β ν τ : ℝ} (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    {c : ClusterDist N K} {c' : ClusterDist N K'} (hsm : IsSmearing c c')
    {y : Fin K → ℝ} {A_init : ℝ → ℝ}
    (hy_nn : ∀ k, 0 ≤ y k) (hy_last : y ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0)
    (hA_nn : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) (n : ℕ) :
    clusterExpand c' (returnMapClusterIter c' R β ν τ n (smearEmbed hsm.lt y, A_init)).1 =
      clusterExpand c (returnMapClusterIter c R β ν τ n (y, A_init)).1 ∧
    (returnMapClusterIter c' R β ν τ n (smearEmbed hsm.lt y, A_init)).2 =
      (returnMapClusterIter c R β ν τ n (y, A_init)).2 := by
  have h1 := returnMapClusterIter_eq_returnMapIter (β := β) (hK.trans hsm.lt) hR hν hτ c'
    (smearEmbed_nonneg hsm.lt hy_nn) hA_nn n
  have h2 := returnMapClusterIter_eq_returnMapIter (β := β) hK hR hν hτ c hy_nn hA_nn n
  rw [clusterExpand_smearEmbed hK hsm hy_last] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1⟩

/-- At `τ = 0`, `Icc (-0) 0 = {0}`, so `supNormShiftDiff A 0 A' 0 0 = |A 0 - A' 0|`. -/
theorem supNormShiftDiff_zero_tau (A A' : ℝ → ℝ) :
    supNormShiftDiff A 0 A' 0 0 = |A 0 - A' 0| := by
  simp [supNormShiftDiff_def, supNormOn_def]

/-! ### 2. Lemma 4.2 (`STABCRIT`): Stability Criterion for `τ > 0` -/

private noncomputable def smearAmp {K K' : ℕ} (hKlt : K < K') (y : Fin K' → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, Nat.sub_pos_of_lt hKlt⟩, Finset.mem_univ _⟩
    (fun j : Fin (K' - K) ↦ y ⟨K - 1 + j.1, by omega⟩)

private noncomputable def subDist {K K' : ℕ} (hKlt : K < K') (τ : ℝ)
    (yFP : Fin K → ℝ) (AFP : ℝ → ℝ) (y : Fin K' → ℝ) (A : ℝ → ℝ) : ℝ :=
  max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
        (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans hKlt⟩ - yFP k))
      (supNormShiftDiff A 0 AFP 0 τ)

private theorem smearAmp_nonneg {K K' : ℕ} (hKlt : K < K') {y : Fin K' → ℝ}
    (hy : ∀ k, 0 ≤ y k) : 0 ≤ smearAmp hKlt y :=
  (hy _).trans (Finset.le_sup' (f := fun j : Fin (K' - K) ↦ y ⟨K - 1 + j.1, by omega⟩)
    (Finset.mem_univ ⟨0, Nat.sub_pos_of_lt hKlt⟩))

private theorem subDist_nonneg {K K' : ℕ} (hKlt : K < K') (τ : ℝ)
    (yFP : Fin K → ℝ) (AFP : ℝ → ℝ) (y : Fin K' → ℝ) (A : ℝ → ℝ) :
    0 ≤ subDist hKlt τ yFP AFP y A :=
  (prefixSupNorm_nonneg _ _ _).trans (le_max_left _ _)

private theorem returnMapClusterIter_add {N K : ℕ} (c : ClusterDist N K) (R β ν τ : ℝ)
    (m n : ℕ) (p : (Fin K → ℝ) × (ℝ → ℝ)) :
    returnMapClusterIter c R β ν τ (n + m) p =
      returnMapClusterIter c R β ν τ m (returnMapClusterIter c R β ν τ n p) := by
  rw [returnMapClusterIter_def, returnMapClusterIter_def, returnMapClusterIter_def,
    add_comm, Function.iterate_add_apply]

private theorem smear_box_of_near {R β ν τ : ℝ} {N K K' : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} {c' : ClusterDist N K'} (hsm : IsSmearing c c')
    {yFP : Fin K → ℝ} {AFP : ℝ → ℝ}
    (hν : 0 < ν) (hτ : 0 ≤ τ) (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP)
    {s_max : ℝ} (hs_max : ∀ s ∈ Icc (-τ) 0, AFP s ≤ AFP s_max)
    {δ : ℝ} (hδ_A : δ ≤ aMax R β ν - AFP s_max)
    (hδ_y : δ ≤ R + ν * aMax R β ν - yFP ⟨0, hK⟩)
    (hδ_T : (1 + ν) * δ < returnTime R ν τ AFP - τ - yFP ⟨0, hK⟩)
    {y : Fin K' → ℝ} {A : ℝ → ℝ}
    (hlast : y ⟨K' - 1, Nat.sub_lt (hK.trans hsm.lt) Nat.one_pos⟩ = 0)
    (hy : ∀ k, 0 ≤ y k) (hA : ∀ s ∈ Icc (-τ) 0, 0 ≤ A s)
    (hLip : LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A (Icc (-τ) 0))
    (hd : subDist hsm.lt τ yFP AFP y A ≤ δ) (hs : smearAmp hsm.lt y ≤ δ) :
    (∀ k', y k' ∈ Icc 0 (R + ν * aMax R β ν)) ∧
      (∀ s ∈ Icc (-τ) 0, A s ∈ Icc 0 (aMax R β ν)) ∧
      maxConc (hK.trans hsm.lt) y ≤ yFP ⟨0, hK⟩ + δ ∧
      returnTime R ν τ AFP - ν * δ ≤ returnTime R ν τ A ∧
      maxConc (hK.trans hsm.lt) y < returnTime R ν τ A - τ := by
  have hcont : ContinuousOn (fun s ↦ A (0 + s) - AFP (0 + s)) (Icc (-τ) 0) := by
    simpa only [zero_add] using continuousOn_sub_of_lipschitzOnWith hLip hFP.A_lip
  have hpre : prefixSupNorm (K - 1) (Nat.sub_le K 1)
      (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k) ≤ δ :=
    (le_max_left _ _).trans hd
  have hsup : supNormShiftDiff A 0 AFP 0 τ ≤ δ := (le_max_right _ _).trans hd
  have hy_ub : ∀ k' : Fin K', y k' ≤ yFP ⟨0, hK⟩ + δ := fun k' ↦ by
    by_cases h1 : k'.1 < K - 1
    · have ha := abs_le_prefixSupNorm (Nat.sub_le K 1)
        (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k) ⟨k'.1, h1⟩
      simp only [Fin.castLE_mk] at ha
      have hfp := hFP.strictAnti.antitone
        (show (⟨0, hK⟩ : Fin K) ≤ ⟨k'.1, by omega⟩ from Nat.zero_le _)
      linarith [(le_abs_self _).trans (ha.trans hpre)]
    · by_cases h2 : k'.1 < K' - 1
      · let j : Fin (K' - K) := ⟨k'.1 - (K - 1), by omega⟩
        have hle := Finset.le_sup' (f := fun j : Fin (K' - K) ↦ y ⟨K - 1 + j.1, by omega⟩)
          (Finset.mem_univ j)
        rw [show (⟨K - 1 + j.1, by omega⟩ : Fin K') = k' from Fin.ext (by dsimp [j]; omega)] at hle
        linarith [hFP.y_nonneg ⟨0, hK⟩, hle.trans hs]
      · rw [show k' = ⟨K' - 1, Nat.sub_lt (hK.trans hsm.lt) Nat.one_pos⟩ from
          Fin.ext (by dsimp; omega), hlast]
        linarith [hFP.y_nonneg ⟨0, hK⟩, (smearAmp_nonneg hsm.lt hy).trans hs]
  have hA_box : ∀ s ∈ Icc (-τ) 0, A s ∈ Icc 0 (aMax R β ν) := fun s hs' ↦ by
    have ha := abs_le_supNormShiftDiff hcont hs'; simp only [zero_add] at ha
    exact ⟨hA s hs', by linarith [(le_abs_self _).trans (ha.trans hsup), hs_max s hs']⟩
  have hrt_ge : returnTime R ν τ AFP - ν * δ ≤ returnTime R ν τ A := by
    have ha := abs_le_supNormShiftDiff hcont ⟨le_rfl, neg_nonpos.mpr hτ⟩
    simp only [zero_add] at ha; rw [abs_sub_comm] at ha
    rw [returnTime_def, returnTime_def]
    linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ha.trans hsup)) hν.le]
  have hmax_le : maxConc (hK.trans hsm.lt) y ≤ yFP ⟨0, hK⟩ + δ := (maxConc_le_iff _).mpr hy_ub
  exact ⟨fun k' ↦ ⟨hy k', by linarith [hy_ub k', hδ_y]⟩, hA_box, hmax_le, hrt_ge, by linarith⟩

private theorem smear_step_regularity {R β ν τ : ℝ} {N K K' : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} {c' : ClusterDist N K'} (hsm : IsSmearing c c')
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν) (hτ : 0 ≤ τ)
    {y : Fin K' → ℝ} {A : ℝ → ℝ}
    (hlast : y ⟨K' - 1, Nat.sub_lt (hK.trans hsm.lt) Nat.one_pos⟩ = 0)
    (hy_Q : ∀ k', y k' ∈ Icc 0 (R + ν * aMax R β ν))
    (hA_Q : ∀ s ∈ Icc (-τ) 0, A s ∈ Icc 0 (aMax R β ν))
    (hLip : LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A (Icc (-τ) 0))
    (hno : maxConc (hK.trans hsm.lt) y < returnTime R ν τ A - τ) :
    let y' := returnMapClusterY c' R β ν τ y A
    let A' := returnMapClusterA c' R β ν τ y A
    y' ⟨K' - 1, Nat.sub_lt (hK.trans hsm.lt) Nat.one_pos⟩ = 0 ∧
      (∀ k', 0 ≤ y' k') ∧ (∀ s ∈ Icc (-τ) 0, 0 ≤ A' s) ∧
      LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A' (Icc (-τ) 0) ∧
      (∀ s ∈ Icc (-τ) 0, A' s = bwdLinearProfile β (clusterExpand c' y') (A' 0) s) ∧
      (smearAmp hsm.lt y ≤ τ → smearAmp hsm.lt y' ≤ 2 * smearAmp hsm.lt y) := by
  intro y' A'
  have hN := c.N_pos hK; have hK' := hK.trans hsm.lt
  have hνβ := condOrder_lt_beta hR hβ hcond; have ha_pos := aMax_pos hR hνβ
  have hLipNN : Real.toNNReal (β * aMax R β ν) = ⟨β * aMax R β ν, mul_nonneg hβ.le ha_pos.le⟩ :=
    Real.toNNReal_of_nonneg (mul_nonneg hβ.le ha_pos.le)
  have hx_Q := clusterExpand_mem_Icc (c := c') hy_Q
  have hx_last : clusterExpand c' y ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 := by
    rw [clusterExpand_last hK' hN, hlast]
  have hmax_x : maxConc hN (clusterExpand c' y) < returnTime R ν τ A - τ := by
    rw [maxConc_clusterExpand hK']; exact hno
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ
    (fun i ↦ (hx_Q i).1) (fun s hs ↦ (hA_Q s hs).1)
  have hord := firingMap_order_preserved hN hR hν hνβ hcond hτ htraj hx_Q hA_Q
    (hLipNN ▸ hLip) hx_last (by rw [← returnTime_def]; linarith)
  have htR_nn := (returnTime_pos hR hν.le (hA_Q (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩).1).le
  have h1 := returnMapClusterIter_eq_returnMapIter (β := β) hK' hR hν.le hτ c'
    (fun k' ↦ (hy_Q k').1) (fun s hs ↦ (hA_Q s hs).1) 1
  have hx'_eq : returnMapTrajX R β ν τ (clusterExpand c' y) A = clusterExpand c' y' := by
    simpa [returnMapIter_succ, returnMapClusterIter_succ, y'] using h1.1
  have hbwd := returnMapTrajA_eq_bwdLinearProfile_of_max_lt hN hR hβ hν hcond hτ
    hx_Q hA_Q hLip hx_last hmax_x
  refine ⟨?_, fun k' ↦ ?_, fun s hs ↦ ?_, ?_, fun s hs ↦ ?_, fun hs_tau ↦ ?_⟩
  · dsimp only [y']; rw [returnMapClusterY_apply, returnMapTrajX_def, returnTime_def]
    exact (hord.2.2.2.2.1 (clusterRep c' ⟨K' - 1, Nat.sub_lt hK' Nat.one_pos⟩)).mpr
      (by simpa [clusterExpand_clusterRep] using hlast)
  · dsimp only [y']; rw [returnMapClusterY_apply, returnMapTrajX_def]
    exact htraj.x_nonneg _ htR_nn _
  · dsimp only [A']; rw [returnMapClusterA_apply]
    exact htraj.A_nonneg _ (by linarith [hs.1, htR_nn])
  · dsimp only [A']; rw [returnMapClusterA_def, hLipNN]
    exact returnMapTrajA_lipschitzOnWith hN hR hν hνβ hτ hx_Q hA_Q (hLipNN ▸ hLip)
  · simpa [A', returnMapClusterA_def, hx'_eq] using hbwd s hs
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    let k' : Fin K' := ⟨K - 1 + j.1, by omega⟩
    have hz_nn : 0 ≤ y k' := (hy_Q k').1
    have hz_le : y k' ≤ smearAmp hsm.lt y :=
      Finset.le_sup' (f := fun j : Fin (K' - K) ↦ y ⟨K - 1 + j.1, by omega⟩) (Finset.mem_univ j)
    have hform := hord.2.1 (clusterRep c' k')
    rw [clusterExpand_clusterRep, ← returnTime_def, ← returnMapTrajX_def,
      ← returnMapClusterY_apply] at hform
    have hA_ev : dfTrajA R β ν τ (clusterExpand c' y) A (y k' - τ) = A (y k' - τ) :=
      htraj.init_A _ ⟨by linarith, by linarith [hz_le.trans hs_tau]⟩
    have hdl := (hLipNN ▸ hLip).dist_le_mul (y k' - τ)
      ⟨by linarith, by linarith [hz_le.trans hs_tau]⟩ (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩
    change |A (y k' - τ) - A (-τ)| ≤ (β * aMax R β ν) * |(y k' - τ) - (-τ)| at hdl
    rw [show y k' - τ - -τ = y k' by ring, abs_of_nonneg hz_nn] at hdl
    have hcond_lt := condOrder_mul_aMax_lt_one hR hβ hcond
    change returnMapClusterY c' R β ν τ y A k' ≤ 2 * smearAmp hsm.lt y
    rw [hform, hA_ev]
    nlinarith [(le_abs_self _).trans hdl, mul_le_mul_of_nonneg_left hdl hν.le]

private theorem smear_amp_contract_step {R β ν τ : ℝ} {N K K' : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} {c' : ClusterDist N K'} (hsm : IsSmearing c c')
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν) (hτ : 0 ≤ τ)
    {yFP : Fin K → ℝ} {AFP : ℝ → ℝ} (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP)
    {y : Fin K' → ℝ} {A : ℝ → ℝ}
    (hlast : y ⟨K' - 1, Nat.sub_lt (hK.trans hsm.lt) Nat.one_pos⟩ = 0)
    (hy_Q : ∀ k', y k' ∈ Icc 0 (R + ν * aMax R β ν))
    (hA_Q : ∀ s ∈ Icc (-τ) 0, A s ∈ Icc 0 (aMax R β ν))
    (hLip : LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A (Icc (-τ) 0))
    (hmax : maxConc (hK.trans hsm.lt) y < returnTime R ν τ A)
    (hA_bwd : ∀ s ∈ Icc (-τ) 0, A s = bwdLinearProfile β (clusterExpand c' y) (A 0) s)
    (hs_tau : smearAmp hsm.lt y ≤ τ)
    {α : ℝ} (hα_def : α = -(meanConc (clusterExpand c yFP) + τ - β * AFP (-τ)))
    (hnear : (1 + β) * subDist hsm.lt τ yFP AFP y A +
      (1 + β ^ 2 * aMax R β ν) * smearAmp hsm.lt y ≤ α / 2) :
    smearAmp hsm.lt (returnMapClusterY c' R β ν τ y A) ≤
      (1 - ν * α / 2) * smearAmp hsm.lt y := by
  have hN := c.N_pos hK; have hK' := hK.trans hsm.lt
  have hνβ := condOrder_lt_beta hR hβ hcond; have ha_pos := aMax_pos hR hνβ
  have hLipNN : Real.toNNReal (β * aMax R β ν) = ⟨β * aMax R β ν, mul_nonneg hβ.le ha_pos.le⟩ :=
    Real.toNNReal_of_nonneg (mul_nonneg hβ.le ha_pos.le)
  have hx_Q := clusterExpand_mem_Icc (c := c') hy_Q
  have hx_last : clusterExpand c' y ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 := by
    rw [clusterExpand_last hK' hN, hlast]
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ
    (fun i ↦ (hx_Q i).1) (fun s hs ↦ (hA_Q s hs).1)
  have hord := firingMap_order_preserved hN hR hν hνβ hcond hτ htraj hx_Q hA_Q
    (hLipNN ▸ hLip) hx_last (by rw [← returnTime_def, maxConc_clusterExpand hK']; exact hmax)
  have hγ_nn : 0 ≤ 1 - ν * α / 2 := by
    have h1 : α ≤ β * aMax R β ν := by
      have hm_nn := meanConc_nonneg (clusterExpand_nonneg (c := c) hFP.y_nonneg)
      have hA_le := (hFP.A_mem_box (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩).2
      nlinarith
    have h2 := condOrder_mul_aMax_lt_one hR hβ hcond
    nlinarith [mul_le_mul_of_nonneg_left h1 hν.le]
  have hm_diff : |meanConc (clusterExpand c' y) - meanConc (clusterExpand c yFP)| ≤
      subDist hsm.lt τ yFP AFP y A + smearAmp hsm.lt y := by
    have h1 := abs_meanConc_sub_le hN (clusterExpand c' y) (clusterExpand c yFP)
    have hnorm : ‖clusterExpand c' y - clusterExpand c yFP‖ ≤
        prefixSupNorm (N - 1) (Nat.sub_le N 1) (clusterExpand c' y - clusterExpand c yFP) := by
      refine (pi_norm_le_iff_of_nonneg (prefixSupNorm_nonneg _ _ _)).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs]
      by_cases hi : i.1 < N - 1
      · simpa [Fin.castLE] using abs_le_prefixSupNorm (Nat.sub_le N 1)
          (clusterExpand c' y - clusterExpand c yFP) ⟨i.1, hi⟩
      · have heq : i = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        rw [heq, Pi.sub_apply, hx_last, clusterExpand_last hK hN, hFP.last_zero, sub_zero, abs_zero]
        exact prefixSupNorm_nonneg _ _ _
    have hps := prefixSupNorm_clusterExpand_sub_of_isSmearing_nonneg hK hsm
      (fun k' ↦ (hy_Q k').1) hlast hFP.last_zero
    have hle_sum : max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
          (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k)) (smearAmp hsm.lt y) ≤
        subDist hsm.lt τ yFP AFP y A + smearAmp hsm.lt y :=
      max_le (by
          have hml : prefixSupNorm (K - 1) (Nat.sub_le K 1)
              (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k) ≤
              subDist hsm.lt τ yFP AFP y A := le_max_left _ _
          linarith [smearAmp_nonneg hsm.lt (fun k' ↦ (hy_Q k').1)])
        (by linarith [subDist_nonneg hsm.lt τ yFP AFP y A])
    exact (h1.trans hnorm).trans (by rw [hps]; exact hle_sum)
  have hcont : ContinuousOn (fun s ↦ A (0 + s) - AFP (0 + s)) (Icc (-τ) 0) := by
    simpa only [zero_add] using continuousOn_sub_of_lipschitzOnWith hLip hFP.A_lip
  have hAm_diff : |A (-τ) - AFP (-τ)| ≤ subDist hsm.lt τ yFP AFP y A := by
    have ha := abs_le_supNormShiftDiff hcont ⟨le_rfl, neg_nonpos.mpr hτ⟩
    simp only [zero_add] at ha; exact ha.trans (le_max_right _ _)
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  let k' : Fin K' := ⟨K - 1 + j.1, by omega⟩
  let z := y k'
  have hz_nn : 0 ≤ z := (hy_Q k').1
  have hz_le : z ≤ smearAmp hsm.lt y :=
    Finset.le_sup' (f := fun j : Fin (K' - K) ↦ y ⟨K - 1 + j.1, by omega⟩) (Finset.mem_univ j)
  have hform := hord.2.1 (clusterRep c' k')
  rw [clusterExpand_clusterRep, ← returnTime_def, ← returnMapTrajX_def,
    ← returnMapClusterY_apply] at hform
  rw [hform]
  rcases eq_or_lt_of_le hz_nn with hz0 | hz_pos
  · have hA0 : dfTrajA R β ν τ (clusterExpand c' y) A (y k' - τ) = A (-τ) := by
      rw [show y k' = 0 from hz0.symm, zero_sub]
      exact htraj.init_A (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩
    rw [hA0, show y k' = 0 from hz0.symm, sub_self, mul_zero, add_zero]
    exact mul_nonneg hγ_nn (smearAmp_nonneg hsm.lt (fun k' ↦ (hy_Q k').1))
  · have hA_ev : dfTrajA R β ν τ (clusterExpand c' y) A (z - τ) = A (z - τ) :=
      htraj.init_A _ ⟨by linarith, by linarith [hz_le.trans hs_tau]⟩
    let B : ℝ → ℝ := bwdLinearProfile β (clusterExpand c' y) (A 0)
    have hB_deriv : ∀ u : ℝ, HasDerivAt B ((meanConc (clusterExpand c' y) - u) - β * B u) u :=
      fun u ↦ by
        rw [show B = fun w ↦ phiFlow β (fun v ↦ meanConc (clusterExpand c' y) - v) w (A 0) from
          funext (bwdLinearProfile_def β (clusterExpand c' y) (A 0))]
        have hint : IntervalIntegrable (fun v ↦ Real.exp (β * v) *
            (meanConc (clusterExpand c' y) - v)) volume 0 u :=
          (by fun_prop : Continuous fun v ↦ Real.exp (β * v) *
            (meanConc (clusterExpand c' y) - v)).intervalIntegrable 0 u
        exact hasDerivAt_phiFlow_of_continuousOn hint isOpen_univ (mem_univ u)
          (continuous_const.sub continuous_id).continuousOn
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope B
      (fun u ↦ (meanConc (clusterExpand c' y) - u) - β * B u) (by linarith : -τ < z - τ)
      (fun u _ ↦ (hB_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hB_deriv u)
    have hξ_Icc : ξ ∈ Icc (-τ) 0 := ⟨hξ_mem.1.le, by linarith [hξ_mem.2, hz_le.trans hs_tau]⟩
    have hdl := (hLipNN ▸ hLip).dist_le_mul ξ hξ_Icc (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩
    change |A ξ - A (-τ)| ≤ (β * aMax R β ν) * |ξ - (-τ)| at hdl
    rw [show |ξ - (-τ)| = ξ - (-τ) from abs_of_nonneg (by linarith [hξ_mem.1])] at hdl
    have hAξ_diff : |A ξ - AFP (-τ)| ≤ (β * aMax R β ν) * smearAmp hsm.lt y +
        subDist hsm.lt τ yFP AFP y A := by
      have htri := abs_sub_le (A ξ) (A (-τ)) (AFP (-τ))
      have hξ_le : ξ - -τ ≤ smearAmp hsm.lt y := by linarith [hξ_mem.2, hz_le]
      nlinarith [mul_le_mul_of_nonneg_left hξ_le (mul_nonneg hβ.le ha_pos.le)]
    have hslope_le : (meanConc (clusterExpand c' y) - ξ) - β * B ξ ≤ -(α / 2) := by
      dsimp only [B]; rw [← hA_bwd ξ hξ_Icc]
      have h1 : meanConc (clusterExpand c' y) - meanConc (clusterExpand c yFP) ≤
          subDist hsm.lt τ yFP AFP y A + smearAmp hsm.lt y := (le_abs_self _).trans hm_diff
      have h2 : AFP (-τ) - A ξ ≤ (β * aMax R β ν) * smearAmp hsm.lt y +
          subDist hsm.lt τ yFP AFP y A := by
        rw [abs_sub_comm] at hAξ_diff; exact (le_abs_self _).trans hAξ_diff
      nlinarith [hξ_mem.1, mul_le_mul_of_nonneg_left h2 hβ.le]
    have hdiff_eq : A (z - τ) - A (-τ) = z * ((meanConc (clusterExpand c' y) - ξ) - β * B ξ) := by
      rw [hA_bwd (z - τ) ⟨by linarith, by linarith [hz_le.trans hs_tau]⟩,
        hA_bwd (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩]
      have hden : (z - τ) - (-τ) = z := by ring
      rw [hden, eq_div_iff hz_pos.ne'] at hξ_eq; linarith
    change z + ν * (dfTrajA R β ν τ (clusterExpand c' y) A (z - τ) - A (-τ)) ≤ _
    rw [hA_ev, hdiff_eq]
    have h1 : z + ν * (z * ((meanConc (clusterExpand c' y) - ξ) - β * B ξ)) ≤
        (1 - ν * α / 2) * z := by
      nlinarith [mul_le_mul_of_nonneg_left hslope_le (mul_nonneg hν.le hz_pos.le)]
    exact h1.trans (mul_le_mul_of_nonneg_left hz_le hγ_nn)

private theorem smear_block_lip_dist {R β ν τ : ℝ} {N K K' : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} {c' : ClusterDist N K'} (hsm : IsSmearing c c')
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν) (hτ : 0 < τ) (hτR : τ < R)
    {yFP : Fin K → ℝ} {AFP : ℝ → ℝ} (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP)
    {ε₁ C₂_sub γ₀ : ℝ} (hC₂_sub : 0 < C₂_sub) (hγ₀ : γ₀ ∈ Ioo (0 : ℝ) 1)
    (hsub_iter : ∀ ε ∈ Ioo 0 ε₁, ∀ (y : Fin K → ℝ) (A_init : ℝ → ℝ),
      y ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0 → (∀ k, 0 ≤ y k) →
      (∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) →
      LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A_init (Icc (-τ) 0) →
      max (prefixSupNorm (K - 1) (Nat.sub_le K 1) (y - yFP))
          (supNormShiftDiff A_init 0 AFP 0 τ) ≤ ε →
      ∀ n : ℕ, max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
            ((returnMapClusterIter c R β ν τ n (y, A_init)).1 - yFP))
          (supNormShiftDiff (returnMapClusterIter c R β ν τ n (y, A_init)).2 0 AFP 0 τ) ≤
        C₂_sub * γ₀ ^ n * ε)
    {s_max : ℝ} (hs_max : ∀ s ∈ Icc (-τ) 0, AFP s ≤ AFP s_max)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_A : δ ≤ aMax R β ν - AFP s_max)
    (hδ_y : δ ≤ R + ν * aMax R β ν - yFP ⟨0, hK⟩)
    (hδ_T : (1 + ν) * δ < returnTime R ν τ AFP - τ - yFP ⟨0, hK⟩)
    {y₀ : Fin K' → ℝ} {A₀ : ℝ → ℝ} {B : ℝ} (hB_pos : 0 < B) (hB_lt : B < ε₁)
    (hB_box : C₂_sub * B ≤ δ) (hd₀ : subDist hsm.lt τ yFP AFP y₀ A₀ ≤ B)
    {j : ℕ} (hj_pos : 0 < j)
    (hgood : ∀ r < j,
      let pr := returnMapClusterIter c' R β ν τ r (y₀, A₀)
      pr.1 ⟨K' - 1, Nat.sub_lt (hK.trans hsm.lt) Nat.one_pos⟩ = 0 ∧
      (∀ k', 0 ≤ pr.1 k') ∧ (∀ s ∈ Icc (-τ) 0, 0 ≤ pr.2 s) ∧
      LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) pr.2 (Icc (-τ) 0) ∧
      subDist hsm.lt τ yFP AFP pr.1 pr.2 ≤ δ ∧ smearAmp hsm.lt pr.1 ≤ δ)
    (hj_last : (returnMapClusterIter c' R β ν τ j (y₀, A₀)).1
      ⟨K' - 1, Nat.sub_lt (hK.trans hsm.lt) Nat.one_pos⟩ = 0)
    (hj_lip : LipschitzOnWith (Real.toNNReal (β * aMax R β ν))
      (returnMapClusterIter c' R β ν τ j (y₀, A₀)).2 (Icc (-τ) 0)) :
    let L := max 1 (lipContConst R β ν τ)
    let pj := returnMapClusterIter c' R β ν τ j (y₀, A₀)
    subDist hsm.lt τ yFP AFP pj.1 pj.2 ≤ C₂_sub * γ₀ ^ j * B + L ^ j * smearAmp hsm.lt y₀ := by
  intro L pj
  have hN := c.N_pos hK; have hK' := hK.trans hsm.lt
  have hνβ := condOrder_lt_beta hR hβ hcond; have ha_pos := aMax_pos hR hνβ
  have hLipNN : Real.toNNReal (β * aMax R β ν) = ⟨β * aMax R β ν, mul_nonneg hβ.le ha_pos.le⟩ :=
    Real.toNNReal_of_nonneg (mul_nonneg hβ.le ha_pos.le)
  have h0 := hgood 0 hj_pos
  rw [returnMapClusterIter_zero] at h0
  dsimp only at h0
  let y_p := smearProj hsm.lt y₀
  have hyp_last : y_p ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0 := smearProj_last hK hsm.lt y₀
  have hyp_nn : ∀ k, 0 ≤ y_p k := smearProj_nonneg hsm.lt h0.2.1
  have hyp_dist : max (prefixSupNorm (K - 1) (Nat.sub_le K 1) (y_p - yFP))
      (supNormShiftDiff A₀ 0 AFP 0 τ) ≤ B := by
    have hpre_eq : prefixSupNorm (K - 1) (Nat.sub_le K 1) (y_p - yFP) =
        prefixSupNorm (K - 1) (Nat.sub_le K 1)
          (fun k : Fin K ↦ y₀ ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k) := by
      rw [prefixSupNorm_def, prefixSupNorm_def]; congr 1; ext i
      simp [y_p, smearProj_def, i.isLt]
    rwa [hpre_eq]
  have hsub_all := hsub_iter B ⟨hB_pos, hB_lt⟩ y_p A₀ hyp_last hyp_nn h0.2.2.1 h0.2.2.2.1 hyp_dist
  have hsub_box_step : ∀ {y_s : Fin K → ℝ} {A_s : ℝ → ℝ},
      y_s ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0 → (∀ k, 0 ≤ y_s k) →
      (∀ s ∈ Icc (-τ) 0, 0 ≤ A_s s) →
      LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A_s (Icc (-τ) 0) →
      max (prefixSupNorm (K - 1) (Nat.sub_le K 1) (y_s - yFP))
        (supNormShiftDiff A_s 0 AFP 0 τ) ≤ δ →
      (∀ k, y_s k ∈ Icc 0 (R + ν * aMax R β ν)) ∧
        (∀ s ∈ Icc (-τ) 0, A_s s ∈ Icc 0 (aMax R β ν)) ∧
        maxConc hK y_s ≤ yFP ⟨0, hK⟩ + δ ∧
        returnTime R ν τ AFP - ν * δ ≤ returnTime R ν τ A_s := by
    intro y_s A_s hyl hyn hAn hAl hds
    have hse_last : smearEmbed hsm.lt y_s ⟨K' - 1, Nat.sub_lt hK' Nat.one_pos⟩ = 0 :=
      smearEmbed_of_ge hsm.lt y_s (Nat.sub_le_sub_right hsm.lt.le 1)
    have hse_amp : smearAmp hsm.lt (smearEmbed hsm.lt y_s) = 0 :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
          rw [smearEmbed_of_ge hsm.lt y_s (by dsimp; omega)])
        (smearAmp_nonneg hsm.lt (smearEmbed_nonneg hsm.lt hyn))
    have hse_pre : prefixSupNorm (K - 1) (Nat.sub_le K 1)
        (fun k : Fin K ↦ smearEmbed hsm.lt y_s ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k) =
        prefixSupNorm (K - 1) (Nat.sub_le K 1) (y_s - yFP) := by
      rw [prefixSupNorm_def, prefixSupNorm_def]; congr 1; ext i
      simp only [Pi.sub_apply]
      rw [smearEmbed_of_lt hsm.lt y_s (by simp)]
    have hbo := smear_box_of_near hsm hν hτ.le hFP hs_max hδ_A hδ_y hδ_T hse_last
      (smearEmbed_nonneg hsm.lt hyn) hAn hAl (by simpa [subDist, hse_pre] using hds)
      (by rw [hse_amp]; exact hδ_pos.le)
    refine ⟨fun k ↦ ?_, hbo.2.1, ?_, hbo.2.2.2.1⟩
    · by_cases hk : k.1 < K - 1
      · have hmem := hbo.1 ⟨k.1, k.isLt.trans hsm.lt⟩
        rwa [smearEmbed_of_lt hsm.lt y_s (j := ⟨k.1, k.isLt.trans hsm.lt⟩) hk] at hmem
      · have heq : k = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        rw [heq, hyl]; exact ⟨le_rfl, by linarith [hFP.y_nonneg ⟨0, hK⟩, hδ_y, hδ_pos]⟩
    · have hmc : maxConc hK y_s = maxConc hK' (smearEmbed hsm.lt y_s) := by
        rw [← maxConc_clusterExpand hK c y_s,
          ← maxConc_clusterExpand hK' c' (smearEmbed hsm.lt y_s),
          clusterExpand_smearEmbed hK hsm hyl]
      rw [hmc]; exact hbo.2.2.1
  have hsub_reg : ∀ r : ℕ,
      let qr := returnMapClusterIter c R β ν τ r (y_p, A₀)
      qr.1 ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0 ∧ (∀ k, 0 ≤ qr.1 k) ∧
      (∀ s ∈ Icc (-τ) 0, 0 ≤ qr.2 s) ∧
      LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) qr.2 (Icc (-τ) 0) ∧
      (∀ k, qr.1 k ∈ Icc 0 (R + ν * aMax R β ν)) ∧
      (∀ s ∈ Icc (-τ) 0, qr.2 s ∈ Icc 0 (aMax R β ν)) ∧
      maxConc hK qr.1 ≤ yFP ⟨0, hK⟩ + δ ∧
      returnTime R ν τ AFP - ν * δ ≤ returnTime R ν τ qr.2 := by
    intro r
    have hqr_d : ∀ r : ℕ, max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
          ((returnMapClusterIter c R β ν τ r (y_p, A₀)).1 - yFP))
        (supNormShiftDiff (returnMapClusterIter c R β ν τ r (y_p, A₀)).2 0 AFP 0 τ) ≤ δ := fun r ↦
      (hsub_all r).trans (le_trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hC₂_sub.le (pow_le_one₀ hγ₀.1.le hγ₀.2.le)) hB_pos.le) hB_box)
    induction r with
    | zero =>
      rw [returnMapClusterIter_zero]
      have hbo := hsub_box_step hyp_last hyp_nn h0.2.2.1 h0.2.2.2.1 (by simpa using hqr_d 0)
      exact ⟨hyp_last, hyp_nn, h0.2.2.1, h0.2.2.2.1, hbo.1, hbo.2.1, hbo.2.2.1, hbo.2.2.2⟩
    | succ r ih =>
      obtain ⟨ih_l, ih_y, ih_A, ih_lip, ih_yQ, ih_AQ, ih_max, ih_rt⟩ := ih
      let qr := returnMapClusterIter c R β ν τ r (y_p, A₀)
      have hx_Q := clusterExpand_mem_Icc (c := c) ih_yQ
      have hx_last : clusterExpand c qr.1 ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 := by
        rw [clusterExpand_last hK hN, ih_l]
      have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ.le
        (fun i ↦ (hx_Q i).1) (fun s hs ↦ (ih_AQ s hs).1)
      have hord := firingMap_order_preserved hN hR hν hνβ hcond hτ.le htraj hx_Q ih_AQ
        (hLipNN ▸ ih_lip) hx_last
        (by rw [← returnTime_def, maxConc_clusterExpand hK]; linarith)
      have htR_nn := (returnTime_pos hR hν.le (ih_AQ (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.le⟩).1).le
      have hl' : (returnMapClusterIter c R β ν τ (r + 1) (y_p, A₀)).1
          ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0 := by
        rw [returnMapClusterIter_succ]; dsimp only
        rw [returnMapClusterY_apply, returnMapTrajX_def, returnTime_def]
        exact (hord.2.2.2.2.1 (clusterRep c ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩)).mpr
          (by simpa [clusterExpand_clusterRep] using ih_l)
      have hy' : ∀ k, 0 ≤ (returnMapClusterIter c R β ν τ (r + 1) (y_p, A₀)).1 k := fun k ↦ by
        rw [returnMapClusterIter_succ]; dsimp only
        rw [returnMapClusterY_apply, returnMapTrajX_def]
        exact htraj.x_nonneg _ htR_nn _
      have hA' : ∀ s ∈ Icc (-τ) 0,
          0 ≤ (returnMapClusterIter c R β ν τ (r + 1) (y_p, A₀)).2 s := fun s hs ↦ by
        rw [returnMapClusterIter_succ]; dsimp only; rw [returnMapClusterA_apply]
        exact htraj.A_nonneg _ (by linarith [hs.1, htR_nn])
      have hlip' : LipschitzOnWith (Real.toNNReal (β * aMax R β ν))
          (returnMapClusterIter c R β ν τ (r + 1) (y_p, A₀)).2 (Icc (-τ) 0) := by
        rw [returnMapClusterIter_succ]; dsimp only; rw [returnMapClusterA_def, hLipNN]
        exact returnMapTrajA_lipschitzOnWith hN hR hν hνβ hτ.le hx_Q ih_AQ (hLipNN ▸ ih_lip)
      have hbo := hsub_box_step hl' hy' hA' hlip' (hqr_d (r + 1))
      exact ⟨hl', hy', hA', hlip', hbo.1, hbo.2.1, hbo.2.2.1, hbo.2.2.2⟩
  have hlip_ind : ∀ r ≤ j,
      let pr := returnMapClusterIter c' R β ν τ r (y₀, A₀)
      let qr := returnMapClusterIter c R β ν τ r (y_p, A₀)
      max (prefixSupNorm (N - 1) (Nat.sub_le N 1) (clusterExpand c' pr.1 - clusterExpand c qr.1))
          (supNormShiftDiff pr.2 0 qr.2 0 τ) ≤ L ^ r * smearAmp hsm.lt y₀ := by
    intro r hr; induction r with
    | zero =>
      dsimp only
      rw [pow_zero, one_mul, returnMapClusterIter_zero, returnMapClusterIter_zero]
      have hps := prefixSupNorm_clusterExpand_sub_of_isSmearing_nonneg hK hsm h0.2.1 h0.1 hyp_last
      have hpre0 : prefixSupNorm (K - 1) (Nat.sub_le K 1)
          (fun k : Fin K ↦ y₀ ⟨k.1, k.isLt.trans hsm.lt⟩ - y_p k) = 0 :=
        le_antisymm ((prefixSupNorm_le_iff _ le_rfl).mpr fun i ↦ by
          simp [y_p, smearProj_def, i.isLt]) (prefixSupNorm_nonneg _ _ _)
      have hA0 : supNormShiftDiff A₀ 0 A₀ 0 τ = 0 :=
        le_antisymm ((supNormShiftDiff_le_iff hτ.le (by simpa using continuousOn_const)).mpr
          fun _ _ ↦ by simp) (supNormShiftDiff_nonneg _ _ _ _ _)
      dsimp only at hps ⊢
      rw [hps, hpre0, hA0]
      change max (max 0 (smearAmp hsm.lt y₀)) 0 ≤ smearAmp hsm.lt y₀
      rw [max_eq_right (smearAmp_nonneg hsm.lt h0.2.1),
        max_eq_left (smearAmp_nonneg hsm.lt h0.2.1)]
    | succ r ih =>
      have hrj : r < j := hr
      have hpr := hgood r hrj
      have hqr := hsub_reg r
      have hpr_box := smear_box_of_near hsm hν hτ.le hFP hs_max hδ_A hδ_y hδ_T
        hpr.1 hpr.2.1 hpr.2.2.1 hpr.2.2.2.1 hpr.2.2.2.2.1 hpr.2.2.2.2.2
      let pr := returnMapClusterIter c' R β ν τ r (y₀, A₀)
      let qr := returnMapClusterIter c R β ν τ r (y_p, A₀)
      have hp1 := returnMapClusterIter_eq_returnMapIter (β := β) hK' hR hν.le hτ.le c'
        hpr.2.1 hpr.2.2.1 1
      have hq1 := returnMapClusterIter_eq_returnMapIter (β := β) hK hR hν.le hτ.le c
        hqr.2.1 hqr.2.2.1 1
      have hpx : clusterExpand c' (returnMapClusterIter c' R β ν τ (r + 1) (y₀, A₀)).1 =
          returnMapTrajX R β ν τ (clusterExpand c' pr.1) pr.2 := by
        rw [returnMapClusterIter_succ]
        simpa [returnMapIter_succ, returnMapClusterIter_succ, pr] using hp1.1.symm
      have hqx : clusterExpand c (returnMapClusterIter c R β ν τ (r + 1) (y_p, A₀)).1 =
          returnMapTrajX R β ν τ (clusterExpand c qr.1) qr.2 := by
        rw [returnMapClusterIter_succ]
        simpa [returnMapIter_succ, returnMapClusterIter_succ, qr] using hq1.1.symm
      have hpA : (returnMapClusterIter c' R β ν τ (r + 1) (y₀, A₀)).2 =
          returnMapTrajA R β ν τ (clusterExpand c' pr.1) pr.2 := by
        rw [returnMapClusterIter_succ]; exact returnMapClusterA_def _ _ _ _ _ _ _
      have hqA : (returnMapClusterIter c R β ν τ (r + 1) (y_p, A₀)).2 =
          returnMapTrajA R β ν τ (clusterExpand c qr.1) qr.2 := by
        rw [returnMapClusterIter_succ]; exact returnMapClusterA_def _ _ _ _ _ _ _
      have hlip_step := lemma_return_map_lipschitz_returnMapTrajA hR hβ hν hcond hτ hτR hN
        (clusterExpand c' pr.1) (clusterExpand c qr.1) pr.2 qr.2
        (clusterExpand_mem_Icc hpr_box.1) (clusterExpand_mem_Icc hqr.2.2.2.2.1)
        (by rw [clusterExpand_last hK' hN, hpr.1]) (by rw [clusterExpand_last hK hN, hqr.1])
        hpr_box.2.1 hqr.2.2.2.2.2.1 (hLipNN ▸ hpr.2.2.2.1) (hLipNN ▸ hqr.2.2.2.1)
        (lt_min (by rw [maxConc_clusterExpand hK']; linarith [hpr_box.2.2.1, hpr_box.2.2.2.1])
          (by rw [maxConc_clusterExpand hK']; linarith [hpr_box.2.2.1, hqr.2.2.2.2.2.2.2]))
        (lt_min (by rw [maxConc_clusterExpand hK]; linarith [hqr.2.2.2.2.2.2.1, hpr_box.2.2.2.1])
          (by rw [maxConc_clusterExpand hK]; linarith [hqr.2.2.2.2.2.2.1, hqr.2.2.2.2.2.2.2]))
      dsimp only; rw [hpx, hqx, hpA, hqA]
      have hL_ge : lipContConst R β ν τ ≤ L := le_max_right _ _
      have hL_nn : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
      have hih := ih hrj.le
      calc _ ≤ lipContConst R β ν τ * max (prefixSupNorm (N - 1) (Nat.sub_le N 1)
              (clusterExpand c' pr.1 - clusterExpand c qr.1))
              (supNormShiftDiff pr.2 0 qr.2 0 τ) := hlip_step
        _ ≤ L * (L ^ r * smearAmp hsm.lt y₀) :=
            mul_le_mul hL_ge hih ((prefixSupNorm_nonneg _ _ _).trans (le_max_left _ _)) hL_nn
        _ = L ^ (r + 1) * smearAmp hsm.lt y₀ := by rw [pow_succ', mul_assoc]
  have hqj := hsub_reg j
  have hΔj := hlip_ind j le_rfl
  let qj := returnMapClusterIter c R β ν τ j (y_p, A₀)
  have hΔ_x : prefixSupNorm (K - 1) (Nat.sub_le K 1)
      (fun k : Fin K ↦ pj.1 ⟨k.1, k.isLt.trans hsm.lt⟩ - qj.1 k) ≤
      L ^ j * smearAmp hsm.lt y₀ := by
    have hps := prefixSupNorm_clusterExpand_sub_of_isSmearing hK hsm hj_last hqj.1
    exact ((le_max_left _ _).trans_eq hps.symm).trans ((le_max_left _ _).trans hΔj)
  have hpre_tri : prefixSupNorm (K - 1) (Nat.sub_le K 1)
      (fun k : Fin K ↦ pj.1 ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k) ≤
      C₂_sub * γ₀ ^ j * B + L ^ j * smearAmp hsm.lt y₀ := by
    have htri := prefixSupNorm_triangle (K - 1) (Nat.sub_le K 1)
      (fun k : Fin K ↦ pj.1 ⟨k.1, k.isLt.trans hsm.lt⟩) qj.1 yFP
    have h1 := (le_max_left _ _).trans (hsub_all j)
    have h1' : prefixSupNorm (K - 1) (Nat.sub_le K 1) (qj.1 - yFP) ≤ C₂_sub * γ₀ ^ j * B := h1
    change prefixSupNorm (K - 1) (Nat.sub_le K 1)
        ((fun k : Fin K ↦ pj.1 ⟨k.1, k.isLt.trans hsm.lt⟩) - yFP) ≤ _
    exact htri.trans (by
      change prefixSupNorm (K - 1) (Nat.sub_le K 1)
          (fun k : Fin K ↦ pj.1 ⟨k.1, k.isLt.trans hsm.lt⟩ - qj.1 k) +
          prefixSupNorm (K - 1) (Nat.sub_le K 1) (qj.1 - yFP) ≤ _
      linarith [hΔ_x, h1'])
  have hA_tri : supNormShiftDiff pj.2 0 AFP 0 τ ≤
      C₂_sub * γ₀ ^ j * B + L ^ j * smearAmp hsm.lt y₀ := by
    have hc1 : ContinuousOn (fun s ↦ pj.2 (0 + s) - qj.2 (0 + s)) (Icc (-τ) 0) := by
      simpa only [zero_add] using continuousOn_sub_of_lipschitzOnWith hj_lip hqj.2.2.2.1
    have hc2 : ContinuousOn (fun s ↦ qj.2 (0 + s) - AFP (0 + s)) (Icc (-τ) 0) := by
      simpa only [zero_add] using continuousOn_sub_of_lipschitzOnWith hqj.2.2.2.1 hFP.A_lip
    have htri := supNormShiftDiff_triangle hτ.le hc1 hc2
    have h1 := (le_max_right _ _).trans (hsub_all j)
    have h2 := (le_max_right _ _).trans hΔj
    linarith
  exact max_le hpre_tri hA_tri

/-- **Lemma 4.2 (`STABCRIT`)**: under `(CONDORDER)`, `0 < τ < R`, subspace exponential stability,
no firing in `[T_FP - τ, T_FP]`, and negative activator derivative `Ȧ^{FP}(-τ) < 0`, a partially
synchronized fixed point is exponentially stable with respect to small perturbations smearing
cluster `K - 1`. -/
theorem lemma_stabcrit {R β ν τ : ℝ} {N K : ℕ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    (hτ : 0 < τ) (hτR : τ < R) (hK : 0 < K) (_hKN : K < N)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) (AFP : ℝ → ℝ)
    (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP)
    (hno_fire : yFP ⟨0, hK⟩ < returnTime R ν τ AFP - τ)
    (hderiv : meanConc (clusterExpand c yFP) + τ - β * AFP (-τ) < 0)
    (hexp : IsExpStableInSubspace R β ν τ hK c yFP AFP) :
    IsExpStableSmearing R β ν τ hK c yFP AFP := by
  obtain ⟨ε₁, hε₁, C₂_sub, hC₂_sub, γ₀, hγ₀, hsub_iter⟩ :=
    (isExpStableInSubspace_iff hK c yFP AFP).mp hexp
  have hνβ := condOrder_lt_beta hR hβ hcond; have ha_pos := aMax_pos hR hνβ
  obtain ⟨s_max, hs_max_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (neg_nonpos.mpr hτ.le)) hFP.A_lip.continuousOn
  have hδ_A : 0 < aMax R β ν - AFP s_max :=
    sub_pos.mpr (hFP.A_lt_aMax hR hβ hν hνβ hτ.le hτR s_max hs_max_mem)
  have hδ_y : 0 < R + ν * aMax R β ν - yFP ⟨0, hK⟩ := by
    have hle : returnTime R ν τ AFP ≤ R + ν * aMax R β ν := by
      rw [returnTime_def]
      linarith [mul_le_mul_of_nonneg_left
        (hFP.A_mem_box (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.le⟩).2 hν.le]
    exact sub_pos.mpr (hFP.max_lt_returnTime.trans_le hle)
  have hδ_T : 0 < (returnTime R ν τ AFP - τ - yFP ⟨0, hK⟩) / (2 * (1 + ν)) :=
    div_pos (sub_pos.mpr hno_fire) (by positivity)
  let α := -(meanConc (clusterExpand c yFP) + τ - β * AFP (-τ))
  have hα : 0 < α := by dsimp [α]; linarith
  have hα_lt : ν * α < 1 := by
    have h1 : α ≤ β * aMax R β ν := by
      have hm_nn := meanConc_nonneg (clusterExpand_nonneg (c := c) hFP.y_nonneg)
      have hA_le := (hFP.A_mem_box (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.le⟩).2
      dsimp [α]; nlinarith
    exact (mul_le_mul_of_nonneg_left h1 hν.le).trans_lt (condOrder_mul_aMax_lt_one hR hβ hcond)
  let γ₃ := 1 - ν * α / 2
  have hγ₃_pos : 0 < γ₃ := by dsimp [γ₃]; linarith
  have hγ₃_lt : γ₃ < 1 := by dsimp [γ₃]; nlinarith
  have htend : Tendsto (fun n : ℕ ↦ C₂_sub * γ₀ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀.1.le hγ₀.2).const_mul C₂_sub
  obtain ⟨m₀, hm₀⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists
  let m := max 1 m₀
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.one_pos (le_max_left 1 m₀)
  have hm_bound : C₂_sub * γ₀ ^ m ≤ 1 / 4 := by
    have hle : γ₀ ^ m ≤ γ₀ ^ m₀ := pow_le_pow_of_le_one hγ₀.1.le hγ₀.2.le (le_max_right 1 m₀)
    exact (mul_le_mul_of_nonneg_left hle hC₂_sub.le).trans hm₀.le
  let L := max 1 (lipContConst R β ν τ)
  have hL_ge : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge
  let r_m := (1 / 2 : ℝ) ^ (1 / (m : ℝ))
  have hrm_pos : 0 < r_m := Real.rpow_pos_of_pos (by norm_num) _
  have hrm_lt : r_m < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (div_pos one_pos (Nat.cast_pos.mpr hm_pos))
  have hrm_pow : r_m ^ m = 1 / 2 := by
    dsimp [r_m]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [one_div_mul_cancel (Nat.cast_ne_zero.mpr hm_pos.ne'), Real.rpow_one]
  let θ := max γ₃ r_m
  have hθ_pos : 0 < θ := hγ₃_pos.trans_le (le_max_left _ _)
  have hθ_lt : θ < 1 := max_lt hγ₃_lt hrm_lt
  have hθ_pow : 1 / 2 ≤ θ ^ m := by
    rw [← hrm_pow]; exact pow_le_pow_left₀ hrm_pos.le (le_max_right _ _) m
  let C₁ := max 1 (8 * L ^ m / γ₃)
  have hC₁_ge : 1 ≤ C₁ := le_max_left _ _
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge
  let D := max 1 ((C₂_sub + 1) / θ ^ m)
  have hD_ge : 1 ≤ D := le_max_left _ _
  have hD_pos : 0 < D := zero_lt_one.trans_le hD_ge
  let C₂ := max D (2 / γ₃)
  have hC₂_pos : 0 < C₂ := hD_pos.trans_le (le_max_left _ _)
  let K_s := (1 + β) + (1 + β ^ 2 * aMax R β ν)
  have hKs_pos : 0 < K_s := by dsimp [K_s]; positivity
  let δ := min (min (aMax R β ν - AFP s_max) (R + ν * aMax R β ν - yFP ⟨0, hK⟩))
    (min ((returnTime R ν τ AFP - τ - yFP ⟨0, hK⟩) / (2 * (1 + ν)))
      (min τ (α / (2 * K_s))))
  have hδ_pos : 0 < δ := by
    dsimp [δ]; refine lt_min (lt_min hδ_A hδ_y) (lt_min hδ_T (lt_min hτ (by positivity)))
  have hδ_A_le : δ ≤ aMax R β ν - AFP s_max := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_y_le : δ ≤ R + ν * aMax R β ν - yFP ⟨0, hK⟩ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_T_lt : (1 + ν) * δ < returnTime R ν τ AFP - τ - yFP ⟨0, hK⟩ := by
    have h1 : δ ≤ (returnTime R ν τ AFP - τ - yFP ⟨0, hK⟩) / (2 * (1 + ν)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * (1 + ν))).mp h1
    linarith [sub_pos.mpr hno_fire]
  have hδ_tau : δ ≤ τ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_alpha : K_s * δ ≤ α / 2 := by
    have h1 : δ ≤ α / (2 * K_s) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * K_s)).mp h1]
  let M_scale := max (max D (2 / γ₃)) (max (C₂_sub * D) C₂_sub)
  have hMs_pos : 0 < M_scale := (hD_pos.trans_le (le_max_left _ _)).trans_le (le_max_left _ _)
  let ε₀ := min (ε₁ / D) (δ / M_scale)
  have hε₀ : 0 < ε₀ := lt_min (div_pos hε₁ hD_pos) (div_pos hδ_pos hMs_pos)
  rw [isExpStableSmearing_iff]
  refine ⟨ε₀, hε₀, C₁, hC₁_pos, C₂, hC₂_pos, θ, ⟨hθ_pos, hθ_lt⟩, ?_⟩
  intro ε hε K' c' hsm y A_init hlast hy hA hLip hdist
  have hK' := hK.trans hsm.lt
  have hd0 : subDist hsm.lt τ yFP AFP y A_init ≤ ε :=
    max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hdist))
      ((le_max_right _ _).trans hdist)
  have hs0 : smearAmp hsm.lt y ≤ ε / C₁ := (le_div_iff₀' hC₁_pos).mpr
    ((le_max_right _ _).trans ((le_max_left _ _).trans hdist))
  have hDε_lt : D * ε < ε₁ := by
    have h1 : ε < ε₁ / D := hε.2.trans_le (min_le_left _ _)
    rwa [lt_div_iff₀' hD_pos] at h1
  have hMsε_le : M_scale * ε ≤ δ := by
    have h1 : ε ≤ δ / M_scale := hε.2.le.trans (min_le_right _ _)
    rwa [le_div_iff₀' hMs_pos] at h1
  have hDε_le : D * ε ≤ δ := (mul_le_mul_of_nonneg_right
    ((le_max_left D (2 / γ₃)).trans (le_max_left _ _)) hε.1.le).trans hMsε_le
  have hC₂Dε_le : C₂_sub * (D * ε) ≤ δ := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      ((le_max_left (C₂_sub * D) C₂_sub).trans (le_max_right _ _)) hε.1.le).trans hMsε_le
  have hC₂ε_le : C₂_sub * ε ≤ δ := (mul_le_mul_of_nonneg_right
    ((le_max_right (C₂_sub * D) C₂_sub).trans (le_max_right _ _)) hε.1.le).trans hMsε_le
  have h2γ₃ε_le : (2 / γ₃) * (ε / C₁) ≤ δ := by
    have h1 : ε / C₁ ≤ ε := div_le_self hε.1.le hC₁_ge
    have h2 : (2 / γ₃) * (ε / C₁) ≤ (2 / γ₃) * ε :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num) hγ₃_pos.le)
    exact h2.trans ((mul_le_mul_of_nonneg_right
      ((le_max_right D (2 / γ₃)).trans (le_max_left _ _)) hε.1.le).trans hMsε_le)
  have hL_ratio : L ^ m * ((2 / γ₃) * (ε / C₁)) ≤ (1 / 4) * ε := by
    have hC1_ge' : 8 * L ^ m / γ₃ ≤ C₁ := le_max_right _ _
    have h1 : 8 * L ^ m / γ₃ * (ε / C₁) ≤ ε := by
      calc 8 * L ^ m / γ₃ * (ε / C₁) ≤ C₁ * (ε / C₁) :=
            mul_le_mul_of_nonneg_right hC1_ge' (div_nonneg hε.1.le hC₁_pos.le)
        _ = ε := mul_div_cancel₀ ε hC₁_pos.ne'
    have h2 : L ^ m * ((2 / γ₃) * (ε / C₁)) = (1 / 4) * (8 * L ^ m / γ₃ * (ε / C₁)) := by ring
    rw [h2]; linarith
  have hind : ∀ k : ℕ,
      let pk := returnMapClusterIter c' R β ν τ k (y, A_init)
      pk.1 ⟨K' - 1, Nat.sub_lt hK' Nat.one_pos⟩ = 0 ∧ (∀ i, 0 ≤ pk.1 i) ∧
      (∀ s ∈ Icc (-τ) 0, 0 ≤ pk.2 s) ∧
      LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) pk.2 (Icc (-τ) 0) ∧
      (1 ≤ k → ∀ s ∈ Icc (-τ) 0, pk.2 s = bwdLinearProfile β (clusterExpand c' pk.1) (pk.2 0) s) ∧
      subDist hsm.lt τ yFP AFP pk.1 pk.2 ≤ D * θ ^ k * ε ∧
      smearAmp hsm.lt pk.1 ≤ (2 / γ₃) * γ₃ ^ k * (ε / C₁) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | k'
      · rw [returnMapClusterIter_zero, pow_zero, pow_zero, mul_one, mul_one]
        refine ⟨hlast, hy, hA, hLip, fun h1 ↦ absurd h1 (by omega),
          hd0.trans (le_mul_of_one_le_left hε.1.le hD_ge),
          hs0.trans (le_mul_of_one_le_left (div_nonneg hε.1.le hC₁_pos.le)
            ((one_le_div hγ₃_pos).mpr (by linarith)))⟩
      · have ihp := ih k' (Nat.lt_succ_self k')
        let pk' := returnMapClusterIter c' R β ν τ k' (y, A_init)
        have hd_k' : subDist hsm.lt τ yFP AFP pk'.1 pk'.2 ≤ δ :=
          ihp.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hD_pos.le
            (pow_le_one₀ hθ_pos.le hθ_lt.le)) hε.1.le).trans hDε_le)
        have hs_k' : smearAmp hsm.lt pk'.1 ≤ δ :=
          ihp.2.2.2.2.2.2.trans ((mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right (div_nonneg (by norm_num) hγ₃_pos.le)
              (pow_le_one₀ hγ₃_pos.le hγ₃_lt.le))
            (div_nonneg hε.1.le hC₁_pos.le)).trans h2γ₃ε_le)
        have hbox' := smear_box_of_near hsm hν hτ.le hFP (fun s hs ↦ hs_max hs)
          hδ_A_le hδ_y_le hδ_T_lt ihp.1 ihp.2.1 ihp.2.2.1 ihp.2.2.2.1 hd_k' hs_k'
        have hreg := smear_step_regularity (hK := hK) hsm hR hβ hν hcond hτ.le ihp.1 hbox'.1
          hbox'.2.1 ihp.2.2.2.1 hbox'.2.2.2.2
        have hgood_all : ∀ r < k' + 1,
            let pr := returnMapClusterIter c' R β ν τ r (y, A_init)
            pr.1 ⟨K' - 1, Nat.sub_lt hK' Nat.one_pos⟩ = 0 ∧ (∀ i, 0 ≤ pr.1 i) ∧
            (∀ s ∈ Icc (-τ) 0, 0 ≤ pr.2 s) ∧
            LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) pr.2 (Icc (-τ) 0) ∧
            subDist hsm.lt τ yFP AFP pr.1 pr.2 ≤ δ ∧ smearAmp hsm.lt pr.1 ≤ δ := fun r hr ↦ by
          have ihr := ih r hr
          exact ⟨ihr.1, ihr.2.1, ihr.2.2.1, ihr.2.2.2.1,
            ihr.2.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hD_pos.le
              (pow_le_one₀ hθ_pos.le hθ_lt.le)) hε.1.le).trans hDε_le),
            ihr.2.2.2.2.2.2.trans ((mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right (div_nonneg (by norm_num) hγ₃_pos.le)
                (pow_le_one₀ hγ₃_pos.le hγ₃_lt.le))
              (div_nonneg hε.1.le hC₁_pos.le)).trans h2γ₃ε_le)⟩
        have hs_next : smearAmp hsm.lt (returnMapClusterIter c' R β ν τ (k' + 1) (y, A_init)).1 ≤
            (2 / γ₃) * γ₃ ^ (k' + 1) * (ε / C₁) := by
          rw [returnMapClusterIter_succ]
          rcases k' with _ | k''
          · rw [returnMapClusterIter_zero] at hreg ⊢
            have hs0_tau : smearAmp hsm.lt (y, A_init).1 ≤ τ := by
              dsimp only [pk'] at hs_k'
              rw [returnMapClusterIter_zero] at hs_k'
              exact hs_k'.trans hδ_tau
            have h2 := hreg.2.2.2.2.2 hs0_tau
            rw [pow_one, show (2 / γ₃) * γ₃ = 2 from div_mul_cancel₀ 2 hγ₃_pos.ne']
            exact h2.trans (mul_le_mul_of_nonneg_left hs0 (by norm_num))
          · have hnear : (1 + β) * subDist hsm.lt τ yFP AFP pk'.1 pk'.2 +
                (1 + β ^ 2 * aMax R β ν) * smearAmp hsm.lt pk'.1 ≤ α / 2 := by
              have h1 : (1 + β) * subDist hsm.lt τ yFP AFP pk'.1 pk'.2 ≤ (1 + β) * δ :=
                mul_le_mul_of_nonneg_left hd_k' (by positivity)
              have h2 : (1 + β ^ 2 * aMax R β ν) * smearAmp hsm.lt pk'.1 ≤
                  (1 + β ^ 2 * aMax R β ν) * δ :=
                mul_le_mul_of_nonneg_left hs_k' (by positivity)
              dsimp [K_s] at hδ_alpha; linarith
            have hc := smear_amp_contract_step hsm hR hβ hν hcond hτ.le hFP ihp.1 hbox'.1 hbox'.2.1
              ihp.2.2.2.1 (by linarith [hbox'.2.2.2.2])
              (ihp.2.2.2.2.1 (Nat.succ_le_succ (Nat.zero_le _))) (hs_k'.trans hδ_tau) rfl hnear
            have hle := hc.trans (mul_le_mul_of_nonneg_left ihp.2.2.2.2.2.2 hγ₃_pos.le)
            dsimp only
            calc smearAmp hsm.lt (returnMapClusterY c' R β ν τ pk'.1 pk'.2)
                ≤ (1 - ν * α / 2) * ((2 / γ₃) * γ₃ ^ (k'' + 1) * (ε / C₁)) := hle
              _ = (2 / γ₃) * γ₃ ^ (k'' + 1 + 1) * (ε / C₁) := by
                  dsimp only [γ₃]; rw [pow_succ]; ring
        have hd_next : subDist hsm.lt τ yFP AFP
            (returnMapClusterIter c' R β ν τ (k' + 1) (y, A_init)).1
            (returnMapClusterIter c' R β ν τ (k' + 1) (y, A_init)).2 ≤ D * θ ^ (k' + 1) * ε := by
          by_cases hlt_m : k' + 1 < m
          · have hbl := smear_block_lip_dist hsm hR hβ hν hcond hτ hτR hFP hC₂_sub hγ₀ hsub_iter
              (fun s hs ↦ hs_max hs) hδ_pos hδ_A_le hδ_y_le hδ_T_lt hε.1
              (hε.2.trans_le ((min_le_left _ _).trans (div_le_self hε₁.le hD_ge))) hC₂ε_le hd0
              (Nat.succ_pos k') hgood_all (by rw [returnMapClusterIter_succ]; exact hreg.1)
              (by rw [returnMapClusterIter_succ]; exact hreg.2.2.2.1)
            change subDist hsm.lt τ yFP AFP
                (returnMapClusterIter c' R β ν τ (k' + 1) (y, A_init)).1
                (returnMapClusterIter c' R β ν τ (k' + 1) (y, A_init)).2 ≤
                C₂_sub * γ₀ ^ (k' + 1) * ε + L ^ (k' + 1) * smearAmp hsm.lt y at hbl
            have hL_le : L ^ (k' + 1) * smearAmp hsm.lt y ≤ (1 / 4) * ε := by
              have h1 : L ^ (k' + 1) ≤ L ^ m := pow_le_pow_right₀ hL_ge hlt_m.le
              have h2 : smearAmp hsm.lt y ≤ (2 / γ₃) * (ε / C₁) :=
                hs0.trans (le_mul_of_one_le_left (div_nonneg hε.1.le hC₁_pos.le)
                  ((one_le_div hγ₃_pos).mpr (by linarith)))
              exact (mul_le_mul h1 h2 (smearAmp_nonneg hsm.lt hy) (pow_nonneg hL_pos.le m)).trans
                hL_ratio
            have hC_le : C₂_sub * γ₀ ^ (k' + 1) * ε ≤ C₂_sub * ε :=
              mul_le_mul_of_nonneg_right
                (mul_le_of_le_one_right hC₂_sub.le (pow_le_one₀ hγ₀.1.le hγ₀.2.le)) hε.1.le
            have hD_th : (C₂_sub + 1) * ε ≤ D * θ ^ (k' + 1) * ε := by
              have h1 : C₂_sub + 1 ≤ D * θ ^ m :=
                (div_le_iff₀ (pow_pos hθ_pos m)).mp (le_max_right 1 ((C₂_sub + 1) / θ ^ m))
              have h2 : θ ^ m ≤ θ ^ (k' + 1) := pow_le_pow_of_le_one hθ_pos.le hθ_lt.le hlt_m.le
              have h3 : D * θ ^ m ≤ D * θ ^ (k' + 1) := mul_le_mul_of_nonneg_left h2 hD_pos.le
              exact mul_le_mul_of_nonneg_right (h1.trans h3) hε.1.le
            linarith [hbl, hL_le, hC_le, hD_th, hε.1]
          · let n := k' + 1 - m
            have hnm : n + m = k' + 1 := by omega
            have ihn := ih n (by omega)
            let pn := returnMapClusterIter c' R β ν τ n (y, A_init)
            let Bn := D * θ ^ n * ε
            have hBn_pos : 0 < Bn := mul_pos (mul_pos hD_pos (pow_pos hθ_pos n)) hε.1
            have hBn_le : Bn ≤ D * ε := mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right hD_pos.le (pow_le_one₀ hθ_pos.le hθ_lt.le)) hε.1.le
            have hbl := smear_block_lip_dist hsm hR hβ hν hcond hτ hτR hFP hC₂_sub hγ₀ hsub_iter
              (fun s hs ↦ hs_max hs) hδ_pos hδ_A_le hδ_y_le hδ_T_lt hBn_pos
              (hBn_le.trans_lt hDε_lt)
              ((mul_le_mul_of_nonneg_left hBn_le hC₂_sub.le).trans hC₂Dε_le)
              ihn.2.2.2.2.2.1 hm_pos (fun r hr ↦ by
                rw [← returnMapClusterIter_add]; exact hgood_all (n + r) (by omega))
              (by rw [← returnMapClusterIter_add, hnm, returnMapClusterIter_succ]; exact hreg.1)
              (by rw [← returnMapClusterIter_add, hnm, returnMapClusterIter_succ]
                  exact hreg.2.2.2.1)
            rw [← returnMapClusterIter_add, hnm] at hbl
            change subDist hsm.lt τ yFP AFP
                (returnMapClusterIter c' R β ν τ (k' + 1) (y, A_init)).1
                (returnMapClusterIter c' R β ν τ (k' + 1) (y, A_init)).2 ≤
                C₂_sub * γ₀ ^ m * Bn + L ^ m * smearAmp hsm.lt pn.1 at hbl
            have h1 : C₂_sub * γ₀ ^ m * Bn ≤ (1 / 4) * Bn :=
              mul_le_mul_of_nonneg_right hm_bound hBn_pos.le
            have h2 : L ^ m * smearAmp hsm.lt pn.1 ≤ (1 / 4) * (θ ^ n * ε) := by
              have hγ_pow : γ₃ ^ n ≤ θ ^ n := pow_le_pow_left₀ hγ₃_pos.le (le_max_left _ _) n
              have hs_n : smearAmp hsm.lt pn.1 ≤ θ ^ n * ((2 / γ₃) * (ε / C₁)) := by
                have hmul : (2 / γ₃) * γ₃ ^ n * (ε / C₁) ≤ (2 / γ₃) * θ ^ n * (ε / C₁) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hγ_pow (div_nonneg zero_le_two hγ₃_pos.le))
                    (div_nonneg hε.1.le hC₁_pos.le)
                calc smearAmp hsm.lt pn.1
                    ≤ (2 / γ₃) * γ₃ ^ n * (ε / C₁) := ihn.2.2.2.2.2.2
                  _ ≤ (2 / γ₃) * θ ^ n * (ε / C₁) := hmul
                  _ = θ ^ n * ((2 / γ₃) * (ε / C₁)) := by ring
              calc L ^ m * smearAmp hsm.lt pn.1
                  ≤ L ^ m * (θ ^ n * ((2 / γ₃) * (ε / C₁))) :=
                    mul_le_mul_of_nonneg_left hs_n (pow_nonneg hL_pos.le m)
                _ = θ ^ n * (L ^ m * ((2 / γ₃) * (ε / C₁))) := by ring
                _ ≤ θ ^ n * ((1 / 4) * ε) :=
                    mul_le_mul_of_nonneg_left hL_ratio (pow_nonneg hθ_pos.le n)
                _ = (1 / 4) * (θ ^ n * ε) := by ring
            have h3 : (1 / 4) * (θ ^ n * ε) ≤ (1 / 4) * Bn := by
              dsimp [Bn]
              calc (1 / 4) * (θ ^ n * ε)
                  = (1 / 4) * (1 * (θ ^ n * ε)) := by ring
                _ ≤ (1 / 4) * (D * (θ ^ n * ε)) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hD_ge (mul_pos (pow_pos hθ_pos n) hε.1).le)
                      (by norm_num)
                _ = (1 / 4) * (D * θ ^ n * ε) := by ring
            have h4 : (1 / 2) * Bn ≤ D * θ ^ (k' + 1) * ε := by
              rw [← hnm, pow_add]; dsimp [Bn]
              calc (1 / 2) * (D * θ ^ n * ε)
                  ≤ θ ^ m * (D * θ ^ n * ε) :=
                    mul_le_mul_of_nonneg_right hθ_pow
                      (mul_pos (mul_pos hD_pos (pow_pos hθ_pos n)) hε.1).le
                _ = D * (θ ^ n * θ ^ m) * ε := by ring
            linarith [hbl, h1, h2, h3, h4]
        rw [returnMapClusterIter_succ] at hs_next hd_next ⊢
        exact ⟨hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2.1, fun _ ↦ hreg.2.2.2.2.1, hd_next, hs_next⟩
  intro n
  have hn := hind n
  let yn := (returnMapClusterIter c' R β ν τ n (y, A_init)).1
  let An := (returnMapClusterIter c' R β ν τ n (y, A_init)).2
  have hd_le : subDist hsm.lt τ yFP AFP yn An ≤ C₂ * θ ^ n * ε :=
    hn.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left D (2 / γ₃)) (pow_nonneg hθ_pos.le n)) hε.1.le)
  have hs_le : C₁ * smearAmp hsm.lt yn ≤ C₂ * θ ^ n * ε := by
    have h1 := mul_le_mul_of_nonneg_left hn.2.2.2.2.2.2 hC₁_pos.le
    have h2 : C₁ * ((2 / γ₃) * γ₃ ^ n * (ε / C₁)) = (2 / γ₃) * γ₃ ^ n * ε := by
      field_simp [hC₁_pos.ne']
    rw [h2] at h1
    have h3 : γ₃ ^ n ≤ θ ^ n := pow_le_pow_left₀ hγ₃_pos.le (le_max_left _ _) n
    have h4 : (2 / γ₃) * γ₃ ^ n * ε ≤ (2 / γ₃) * θ ^ n * ε :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h3 (div_nonneg (by norm_num) hγ₃_pos.le)) hε.1.le
    exact (h1.trans h4).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right D (2 / γ₃)) (pow_nonneg hθ_pos.le n)) hε.1.le)
  exact max_le (max_le ((le_max_left _ _).trans hd_le) hs_le) ((le_max_right _ _).trans hd_le)

/-- Corollary of Lemma 4.2 (`STABCRIT`) from one-step subspace contraction. -/
theorem lemma_stabcrit_of_oneStep {R β ν τ : ℝ} {N K : ℕ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    (hτ : 0 < τ) (hτR : τ < R) (hK : 0 < K) (hKN : K < N)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) (AFP : ℝ → ℝ)
    (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP)
    (hno_fire : yFP ⟨0, hK⟩ < returnTime R ν τ AFP - τ)
    (hderiv : meanConc (clusterExpand c yFP) + τ - β * AFP (-τ) < 0)
    (h1 : IsOneStepStableInSubspace R β ν τ hK c yFP AFP) :
    IsExpStableSmearing R β ν τ hK c yFP AFP :=
  lemma_stabcrit hR hβ hν hcond hτ hτR hK hKN c yFP AFP hFP hno_fire hderiv
    (h1.to_isExpStableInSubspace hR hβ hν hcond hτ.le hτR hFP)


end Papers.arxiv_2405_07752
