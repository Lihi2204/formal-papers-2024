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
public import Papers.arxiv_2405_07752.SyncUnstable
public import Papers.arxiv_2405_07752.SyncPosDelayStep

/-!
# Synchronized Periodic Orbit: Positive-Delay Asymptotic Stability (Section 3)

This module formalizes Proposition 3.1(ii) (`MAINRES` (ii)) and re-exports Sections 3.1–3.3 of
Bastien Fernandez and Matteo Tanzi, *Feedback-delay dependence of the stability of cluster periodic
orbits in populations of degrade-and-fire oscillators with common activator* (`arXiv:2405.07752v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07752.prop_sync_stable_pos_delay`: Proposition 3.1(ii) (`MAINRES` (ii)),
  existence of `τ₀ > 0` independent of `N` such that for all `τ ∈ (0, τ₀)` and `N ≥ 2`,
  `(0, ..., 0, syncAFP)` is locally asymptotically stable in `(ℝ⁺)^N`.

## Source correspondence

* Section 3 (`S-SYNCHRO`, Proposition `MAINRES`, lines 255–422).
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral Topology
open scoped NNReal

/-! ### Proposition 3.1(ii) (`MAINRES` (ii)): Asymptotic Stability for `τ ∈ (0, τ₀)` -/

private theorem stable_pos_delay_step {R β ν τ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcondO : condOrder R β ν)
    (hτ : 0 < τ) (hτR4 : τ < R / 4)
    (hcFP_sub : |syncAFP R β ν τ - syncAFP R β ν 0| <
      min (min (syncAFP R β ν 0 / 4) ((aMax R β ν - syncAFP R β ν 0) / 4))
        ((1 - (1 - ν * β * syncAFP R β ν 0)) / (8 * ν * β)))
    (hτ1 : τ * (R / 4 + τ) ≤ syncAFP R β ν 0 / 4)
    (hτ2 : (aMax R β ν - (aMax R β ν - syncAFP R β ν 0) / 2) * Real.exp (β * τ) ≤ aMax R β ν)
    (hτ_diff : aMax R β ν * (Real.exp (β * τ) - 1) + τ * (R / 4 + τ) * Real.exp (β * τ) <
      (1 - (1 - ν * β * syncAFP R β ν 0)) / (8 * ν * β))
    (hτ_lin : τ < (1 - (1 - ν * β * syncAFP R β ν 0)) / (8 * ν))
    {ε₁ γ₂ : ℝ} (_hγ₂ : γ₂ ∈ Ioo (0 : ℝ) 1)
    (hF₁ : ∀ A ∈ Icc (syncAFP R β ν τ - ε₁) (syncAFP R β ν τ + ε₁),
      |syncReturnMap R β ν τ A - syncAFP R β ν τ| ≤ γ₂ * |A - syncAFP R β ν τ|)
    {x : Fin N → ℝ} {A : ℝ} {qA : ℝ → ℝ}
    (hqA : ∀ s ∈ Icc (-τ) 0, qA s = bwdLinearProfile β x A s)
    (hx_last : x ⟨N - 1, Nat.sub_lt (by omega : 0 < N) Nat.one_pos⟩ = 0)
    (hx_nn : ∀ i, 0 ≤ x i) :
    let hN_pos : 0 < N := by omega
    let A_FP := syncAFP R β ν τ
    let lam₀ := 1 - ν * β * syncAFP R β ν 0
    let γ₁ := (3 + lam₀) / 4
    let K_A := β * aMax R β ν * (1 + ν * τ * Real.exp (β * τ)) +
      (1 + ν * (β * aMax R β ν + τ * Real.exp (β * τ))) * (β * aMax R β ν)
    let M := 2 * K_A / (1 - γ₁)
    let γ := max ((1 + γ₁) / 2) γ₂
    let C_x := ν * (1 + (R / (2 * β) + 1 / β ^ 2 + aMax R β ν) * β ^ 2 / 2)
    let d_FP := min (syncAFP R β ν 0 / 4) ((aMax R β ν - syncAFP R β ν 0) / 4)
    let r₀ := min (M * min τ (min (R / 4) ((1 - lam₀) / (4 * C_x))))
      (min ε₁ (min d_FP ((1 - lam₀) / (8 * ν * β))))
    let x' := finDimReturnMapX R β ν τ x A
    let A' := finDimReturnMapA R β ν τ x A
    M * prefixSupNorm (N - 1) (Nat.sub_le N 1) x + |A - A_FP| < r₀ →
    ((∀ i, x i ∈ Icc 0 (R + ν * aMax R β ν)) ∧ A ∈ Icc 0 (aMax R β ν) ∧
      maxConc hN_pos x + minConc hN_pos x < R - τ ∧ bwdThreshold β τ x ≤ A ∧
      (∀ s ∈ Icc (-τ) 0, bwdLinearProfile β x A s ∈ Icc 0 (aMax R β ν)) ∧
      LipschitzOnWith
        ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR (condOrder_lt_beta hR hβ hcondO)).le⟩
        (bwdLinearProfile β x A) (Icc (-τ) 0) ∧
      maxConc hN_pos x < finDimReturnTime R β ν τ x A) ∧
    (x' ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ = 0 ∧ (∀ i, 0 ≤ x' i) ∧
      M * prefixSupNorm (N - 1) (Nat.sub_le N 1) x' + |A' - A_FP| ≤
        γ * (M * prefixSupNorm (N - 1) (Nat.sub_le N 1) x + |A - A_FP|) ∧
      returnMapTrajX R β ν τ x qA = x' ∧
      ∀ s ∈ Icc (-τ) 0, returnMapTrajA R β ν τ x qA s = bwdLinearProfile β x' A' s) := by
  intro hN_pos A_FP lam₀ γ₁ K_A M γ C_x d_FP r₀ x' A' hW
  let c_FP := syncAFP R β ν 0; let rx := prefixSupNorm (N - 1) (Nat.sub_le N 1) x
  have hνβ : ν < β := condOrder_lt_beta hR hβ hcondO
  have hcond0 : condSync R β ν 0 := (condSync_zero R β ν).mpr ⟨hR, hνβ⟩
  have hcFP_pos : 0 < c_FP := syncAFP_pos hβ hν le_rfl hR hcond0
  have hcFP_lt : c_FP < aMax R β ν := by
    simpa [aMax_def] using syncAFP_lt_aMax hβ hν le_rfl hR hcond0
  have ha := aMax_pos hR hνβ
  have hlam₀_mem : lam₀ ∈ Ioo (0 : ℝ) 1 := by
    have h1 : ν * β * c_FP < ν * (β * aMax R β ν) := by
      rw [mul_assoc]; exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hcFP_lt hβ) hν
    exact ⟨by dsimp [lam₀]; linarith [condOrder_mul_aMax_lt_one hR hβ hcondO],
      by dsimp [lam₀]; linarith [mul_pos (mul_pos hν hβ) hcFP_pos]⟩
  have hγ₁_lt : γ₁ < 1 := by dsimp [γ₁]; linarith [hlam₀_mem.2]
  have hM_pos : 0 < M :=
    div_pos (mul_pos (by norm_num) (by dsimp [K_A]; positivity)) (sub_pos.mpr hγ₁_lt)
  have hrx_nn : 0 ≤ rx := prefixSupNorm_nonneg _ _ _
  have hrx_bnd : rx < min τ (min (R / 4) ((1 - lam₀) / (4 * C_x))) :=
    lt_of_mul_lt_mul_left ((by linarith [abs_nonneg (A - A_FP)] : M * rx < r₀).trans_le
      (min_le_left _ _)) hM_pos.le
  have hrx_tau : rx < τ := hrx_bnd.trans_le (min_le_left _ _)
  have hrx_R4 : rx < R / 4 := hrx_bnd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hCx_rx : C_x * rx ≤ (1 - lam₀) / 4 := by
    have hC : 0 < C_x := by dsimp [C_x]; positivity
    have h2 := (le_div_iff₀ (by positivity : 0 < 4 * C_x)).mp
      (hrx_bnd.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    linarith
  have hA_bnd : |A - A_FP| < min ε₁ (min d_FP ((1 - lam₀) / (8 * ν * β))) :=
    (le_add_of_nonneg_left (mul_nonneg hM_pos.le hrx_nn)).trans_lt
      (hW.trans_le (min_le_right _ _))
  have hA_d : |A - c_FP| < 2 * d_FP := (abs_sub_le A A_FP c_FP).trans_lt (by
    linarith [hA_bnd.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hcFP_sub.trans_le (min_le_left _ _)])
  have hA_lin : |A - c_FP| < (1 - lam₀) / (4 * ν * β) :=
    (abs_sub_le A A_FP c_FP).trans_lt (by
      have h18 : (1 - lam₀) / (8 * ν * β) + (1 - lam₀) / (8 * ν * β) =
          (1 - lam₀) / (4 * ν * β) := by ring
      linarith [h18, hA_bnd.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
        hcFP_sub.trans_le (min_le_right _ _)])
  have hA_lo : c_FP / 2 ≤ A := by
    linarith [(abs_lt.mp hA_d).1, min_le_left (c_FP / 4) ((aMax R β ν - c_FP) / 4)]
  have hA_hi : A ≤ aMax R β ν - (aMax R β ν - c_FP) / 2 := by
    linarith [(abs_lt.mp hA_d).2, min_le_right (c_FP / 4) ((aMax R β ν - c_FP) / 4)]
  obtain ⟨hxi_le, hmax_le, hmin0, hm_le⟩ := le_prefixSupNorm_of_last_zero hN_pos hx_last hx_nn
  obtain ⟨hthr, hbwd_Q, hbwd_lip, hbwd_diff⟩ := bwdLinearProfile_bounds_and_lip hR hβ hν hνβ
    hτ.le hτR4 hx_nn (hm_le.trans hrx_R4.le) hA_lo hA_hi hτ1 hτ2
  have hB_est : 1 - ν * (β * bwdLinearProfile β x A (-τ) - τ) ≤ (1 + lam₀) / 2 := by
    have h38 : (1 - lam₀) / (8 * ν * β) + (1 - lam₀) / (4 * ν * β) =
        3 * (1 - lam₀) / (8 * ν * β) := by ring
    have hBc : |bwdLinearProfile β x A (-τ) - c_FP| < 3 * (1 - lam₀) / (8 * ν * β) :=
      (abs_sub_le _ A _).trans_lt (by linarith [h38, hbwd_diff.trans_lt hτ_diff])
    have h1 : ν * β * |bwdLinearProfile β x A (-τ) - c_FP| < 3 * (1 - lam₀) / 8 :=
      (mul_lt_mul_of_pos_left hBc (mul_pos hν hβ)).trans_eq (by field_simp [hν.ne', hβ.ne'])
    have h2 : ν * τ < (1 - lam₀) / 8 :=
      (mul_lt_mul_of_pos_left hτ_lin hν).trans_eq (by dsimp [lam₀]; field_simp [hν.ne'])
    have h3 : ν * β * (c_FP - bwdLinearProfile β x A (-τ)) ≤
        ν * β * |bwdLinearProfile β x A (-τ) - c_FP| :=
      mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (abs_sub_comm _ _).le)
        (mul_pos hν hβ).le
    dsimp [lam₀, c_FP]; linarith
  have htR_ge : R ≤ finDimReturnTime R β ν τ x A := by
    rw [finDimReturnTime_def]
    linarith [mul_nonneg hν.le (hbwd_Q (-τ) ⟨le_rfl, neg_nonpos.mpr hτ.le⟩).1]
  have hcoord := coord_contraction_pos_delay hN_pos hR hβ hν hcondO hτ hτR4 hx_last hx_nn
    hrx_tau hbwd_Q hbwd_lip hB_est hCx_rx
  dsimp only at hcoord
  obtain ⟨hthr0, hbwd0_Q, _, _⟩ := bwdLinearProfile_bounds_and_lip (x := (0 : Fin N → ℝ))
    hR hβ hν hνβ hτ.le hτR4 (fun _ ↦ le_rfl) (by simp only [meanConc_zero]; positivity)
    hA_lo hA_hi hτ1 hτ2
  rw [bwdThreshold_zero_vec N β hβ.ne' τ] at hthr0
  have hpert := activator_perturb_pos_delay hN_pos hR hβ hν hcondO hτ hτR4 hx_last hx_nn
    hrx_tau hrx_R4 hbwd_Q hbwd_lip hbwd0_Q hthr0
  change |A' - syncReturnMap R β ν τ A| ≤ K_A * rx at hpert
  have hA_ε₁ : |A - A_FP| < ε₁ := hA_bnd.trans_le (min_le_left _ _)
  have htriA : |A' - A_FP| ≤ γ₂ * |A - A_FP| + K_A * rx :=
    (abs_sub_le _ (syncReturnMap R β ν τ A) A_FP).trans
      ((add_le_add hpert (hF₁ A ⟨by linarith [(abs_lt.mp hA_ε₁).1],
        by linarith [(abs_lt.mp hA_ε₁).2]⟩)).trans_eq (add_comm _ _))
  have hγ_x : M * γ₁ + K_A ≤ γ * M := by
    have hM_id : M * γ₁ + K_A = M * ((1 + γ₁) / 2) := by
      dsimp [M]; field_simp [(sub_pos.mpr hγ₁_lt).ne']; ring
    rw [hM_id]; exact (mul_le_mul_of_nonneg_left (le_max_left _ γ₂) hM_pos.le).trans_eq
      (mul_comm _ _)
  have hW_step : M * prefixSupNorm (N - 1) (Nat.sub_le N 1) x' + |A' - A_FP| ≤
      γ * (M * rx + |A - A_FP|) := calc
    _ ≤ M * (γ₁ * rx) + (γ₂ * |A - A_FP| + K_A * rx) :=
        add_le_add (mul_le_mul_of_nonneg_left hcoord.2.2 hM_pos.le) htriA
    _ ≤ (γ * M) * rx + γ * |A - A_FP| := by
        have h1 := mul_le_mul_of_nonneg_right hγ_x hrx_nn
        have h2 : γ₂ * |A - A_FP| ≤ γ * |A - A_FP| :=
          mul_le_mul_of_nonneg_right (le_max_right ((1 + γ₁) / 2) γ₂) (abs_nonneg _)
        linarith
    _ = γ * (M * rx + |A - A_FP|) := by ring
  have htraj_step := returnMapTraj_step_eq_finDim hN_pos hR hβ hν hcondO hτ.le
    (hτR4.trans (by linarith)) hqA hx_nn hx_last (by linarith [hmax_le]) hbwd_Q hbwd_lip
  exact ⟨⟨fun i ↦ ⟨hx_nn i, by linarith [hxi_le i, hrx_R4, mul_nonneg hν.le ha.le]⟩,
      ⟨by linarith, by linarith [hcFP_lt]⟩, by linarith [hmin0, hmax_le], hthr, hbwd_Q, hbwd_lip,
      by linarith [hmax_le, hrx_R4, htR_ge]⟩,
    ⟨hcoord.1, hcoord.2.1, hW_step, htraj_step.1, htraj_step.2⟩⟩

private theorem exists_pos_delay_nhds {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν)
    (hνβ : ν < β) :
    let c_FP := syncAFP R β ν 0
    let lam₀ := 1 - ν * β * c_FP
    let η := min (min (c_FP / 4) ((aMax R β ν - c_FP) / 4)) ((1 - lam₀) / (8 * ν * β))
    ∃ τ₀ > 0, τ₀ ≤ R ∧ ∀ τ ∈ Ioo 0 τ₀,
      0 < syncR R β ν τ ∧ syncNu β ν τ < β ∧ τ < R / 4 ∧
      |syncAFP R β ν τ - c_FP| < η ∧ τ * (R / 4 + τ) < c_FP / 4 ∧
      (aMax R β ν - (aMax R β ν - c_FP) / 2) * Real.exp (β * τ) < aMax R β ν ∧
      aMax R β ν * (Real.exp (β * τ) - 1) + τ * (R / 4 + τ) * Real.exp (β * τ) <
        (1 - lam₀) / (8 * ν * β) ∧ τ < (1 - lam₀) / (8 * ν) := by
  intro c_FP lam₀ η
  have hcondS : condSync R β ν 0 := (condSync_zero R β ν).mpr ⟨hR, hνβ⟩
  have hcFP_pos : 0 < c_FP := syncAFP_pos hβ hν le_rfl hR hcondS
  have hcFP_lt : c_FP < aMax R β ν := by
    simpa [aMax_def] using syncAFP_lt_aMax hβ hν le_rfl hR hcondS
  have h1_pos : 0 < 1 - lam₀ := by dsimp [lam₀]; linarith [mul_pos (mul_pos hν hβ) hcFP_pos]
  have hη_pos : 0 < η := by
    have : 0 < aMax R β ν - c_FP := sub_pos.mpr hcFP_lt; dsimp [η]; positivity
  have hcR : ContinuousAt (fun τ ↦ syncR R β ν τ) 0 :=
    Continuous.continuousAt (by rw [funext (syncR_def R β ν)]; fun_prop)
  have hcNu : ContinuousAt (fun τ ↦ syncNu β ν τ) 0 :=
    Continuous.continuousAt (by rw [funext (syncNu_def β ν)]; fun_prop)
  have ha4 : ∀ᶠ τ in 𝓝 (0 : ℝ), |syncAFP R β ν τ - c_FP| < η := by
    simpa [c_FP, Real.dist_eq] using
      Metric.tendsto_nhds.mp (continuousAt_syncAFP_zero hR hβ hν hνβ) η hη_pos
  have ha5 : ∀ᶠ τ in 𝓝 (0 : ℝ), τ * (R / 4 + τ) < c_FP / 4 :=
    (by fun_prop : ContinuousAt (fun τ : ℝ ↦ τ * (R / 4 + τ)) 0).eventually_lt
      (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ c_FP / 4) 0)
      (by simpa using div_pos hcFP_pos (by norm_num : (0 : ℝ) < 4))
  have ha6 : ∀ᶠ τ in 𝓝 (0 : ℝ),
      (aMax R β ν - (aMax R β ν - c_FP) / 2) * Real.exp (β * τ) < aMax R β ν :=
    (by fun_prop : ContinuousAt (fun τ : ℝ ↦
        (aMax R β ν - (aMax R β ν - c_FP) / 2) * Real.exp (β * τ)) 0).eventually_lt
      (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ aMax R β ν) 0)
      (by simpa using (by linarith [hcFP_lt] : aMax R β ν - (aMax R β ν - c_FP) / 2 < aMax R β ν))
  have ha7 : ∀ᶠ τ in 𝓝 (0 : ℝ),
      aMax R β ν * (Real.exp (β * τ) - 1) + τ * (R / 4 + τ) * Real.exp (β * τ) <
        (1 - lam₀) / (8 * ν * β) :=
    (by fun_prop : ContinuousAt (fun τ : ℝ ↦
        aMax R β ν * (Real.exp (β * τ) - 1) + τ * (R / 4 + τ) * Real.exp (β * τ)) 0).eventually_lt
      (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 - lam₀) / (8 * ν * β)) 0)
      (by simpa using div_pos h1_pos (by positivity : 0 < 8 * ν * β))
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ),
      0 < syncR R β ν τ ∧ syncNu β ν τ < β ∧ τ < R / 4 ∧
      |syncAFP R β ν τ - c_FP| < η ∧ τ * (R / 4 + τ) < c_FP / 4 ∧
      (aMax R β ν - (aMax R β ν - c_FP) / 2) * Real.exp (β * τ) < aMax R β ν ∧
      aMax R β ν * (Real.exp (β * τ) - 1) + τ * (R / 4 + τ) * Real.exp (β * τ) <
        (1 - lam₀) / (8 * ν * β) ∧ τ < (1 - lam₀) / (8 * ν) := by
    filter_upwards
      [continuousAt_const.eventually_lt hcR (by simpa [syncR_zero] using hR),
       hcNu.eventually_lt continuousAt_const (by simpa [syncNu_zero] using hνβ),
       continuousAt_id.eventually_lt continuousAt_const (by positivity : (0 : ℝ) < R / 4),
       ha4, ha5, ha6, ha7,
       continuousAt_id.eventually_lt continuousAt_const (by positivity :
         (0 : ℝ) < (1 - lam₀) / (8 * ν))] with τ a1 a2 a3 a4 a5 a6 a7 a8
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  obtain ⟨τ₀_raw, hτ₀_raw_pos, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨min τ₀_raw (R / 4), lt_min hτ₀_raw_pos (by positivity),
    (min_le_right _ _).trans (by linarith), fun τ hτ ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ.1]
      exact hτ.2.trans_le (min_le_left _ _))⟩

/-- **Proposition 3.1(ii) (`MAINRES` (ii))**: there exists `τ₀ ∈ (0, R]` independent of `N` such
that for every `τ ∈ (0, τ₀)` and every `N ≥ 2`, the synchronized fixed point
`(0, ..., 0, syncAFP R β ν τ)` is locally asymptotically stable in `(ℝ⁺)^N` (both in the
finite-dimensional return map `finDimReturnMapIter` and along the continuous-time trajectory
`returnMapIter` / `(dfTrajX, dfTrajA)`). -/
theorem prop_sync_stable_pos_delay {R β ν : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcondS : condSync R β ν 0)
    (hcondO : condOrder R β ν) :
    ∃ τ₀ > 0, τ₀ ≤ R ∧ ∀ τ ∈ Ioo 0 τ₀,
      condSync R β ν τ ∧
      ∀ (N : ℕ) (hN : 2 ≤ N),
        let hN_pos : 0 < N := by omega
        let A_FP := syncAFP R β ν τ
        ∀ ε > 0, ∃ δ > 0, ∀ (x₀ : Fin N → ℝ) (A₀ : ℝ),
          x₀ ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ = 0 →
          (∀ i, 0 ≤ x₀ i) → 0 ≤ A₀ →
          prefixSupNorm (N - 1) (Nat.sub_le N 1) x₀ < δ → |A₀ - A_FP| < δ →
          let x := dfTrajX R β ν τ x₀ (bwdLinearProfile β x₀ A₀)
          let A := dfTrajA R β ν τ x₀ (bwdLinearProfile β x₀ A₀)
          let tSeq := firingSeq R ν τ (x₀ ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩) A
          (∀ n : ℕ,
            let xn := (finDimReturnMapIter R β ν τ n (x₀, A₀)).1
            let An := (finDimReturnMapIter R β ν τ n (x₀, A₀)).2
            xn ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ = 0 ∧
            (∀ i, 0 ≤ xn i) ∧ 0 ≤ An ∧
            (∀ i, xn i ∈ Icc 0 (R + ν * aMax R β ν)) ∧ An ∈ Icc 0 (aMax R β ν) ∧
            maxConc hN_pos xn + minConc hN_pos xn < R - τ ∧
            bwdThreshold β τ xn ≤ An ∧
            maxConc hN_pos xn < finDimReturnTime R β ν τ xn An ∧
            (returnMapIter R β ν τ n (x₀, bwdLinearProfile β x₀ A₀)).1 = xn ∧
            (∀ s ∈ Icc (-τ) 0,
              (returnMapIter R β ν τ n (x₀, bwdLinearProfile β x₀ A₀)).2 s =
                bwdLinearProfile β xn An s) ∧
            (returnMapIter R β ν τ n (x₀, bwdLinearProfile β x₀ A₀)).2 0 = An ∧
            xn = x (tSeq n) ∧ An = A (tSeq n) ∧
            prefixSupNorm (N - 1) (Nat.sub_le N 1) xn < ε ∧ |An - A_FP| < ε) ∧
          Tendsto (fun n ↦ prefixSupNorm (N - 1) (Nat.sub_le N 1)
            (finDimReturnMapIter R β ν τ n (x₀, A₀)).1) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ (finDimReturnMapIter R β ν τ n (x₀, A₀)).2) atTop (𝓝 A_FP) := by
  have hνβ : ν < β := (condSync_zero R β ν).mp hcondS |>.2
  let c_FP := syncAFP R β ν 0
  have hcFP_pos : 0 < c_FP := syncAFP_pos hβ hν le_rfl hR hcondS
  have hcFP_lt : c_FP < aMax R β ν := by
    simpa [aMax_def] using syncAFP_lt_aMax hβ hν le_rfl hR hcondS
  let lam₀ := 1 - ν * β * c_FP
  have hlam₀_mem : lam₀ ∈ Ioo (0 : ℝ) 1 := by
    have h1 : ν * β * c_FP < ν * (β * aMax R β ν) := by
      rw [mul_assoc]; exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hcFP_lt hβ) hν
    exact ⟨by dsimp [lam₀]; linarith [condOrder_mul_aMax_lt_one hR hβ hcondO],
      by dsimp [lam₀]; linarith [mul_pos (mul_pos hν hβ) hcFP_pos]⟩
  obtain ⟨τ₀, hτ₀_pos, hτ₀_R, hτ_props⟩ := exists_pos_delay_nhds hR hβ hν hνβ
  refine ⟨τ₀, hτ₀_pos, hτ₀_R, fun τ hτ ↦ ?_⟩
  obtain ⟨hRτ, hNuτ, hτR4, hFP_sub, hτ1, hτ2, hτ_diff, hτ_lin⟩ := hτ_props τ hτ
  have hcondSτ : condSync R β ν τ := (condSync_def R β ν τ).mpr ⟨hRτ, hNuτ⟩
  refine ⟨hcondSτ, ?_⟩; intro N hN hN_pos A_FP ε hε
  have hτ_pos := hτ.1; have hτR : τ < R := hτR4.trans (by linarith)
  obtain ⟨ε₁, hε₁, γ₂, hγ₂, hF₁⟩ := syncReturnMap_contraction_nhds hβ hν hτ_pos.le hτR hcondSτ
  let γ₁ := (3 + lam₀) / 4; let γ := max ((1 + γ₁) / 2) γ₂
  have hγ₁_mem : γ₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [γ₁]; linarith [hlam₀_mem.1], by dsimp [γ₁]; linarith [hlam₀_mem.2]⟩
  have hγ_mem : γ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_max_of_lt_left (by linarith [hγ₁_mem.1]), max_lt (by linarith [hγ₁_mem.2]) hγ₂.2⟩
  let K_A := β * aMax R β ν * (1 + ν * τ * Real.exp (β * τ)) +
    (1 + ν * (β * aMax R β ν + τ * Real.exp (β * τ))) * (β * aMax R β ν)
  let M := 2 * K_A / (1 - γ₁)
  let C_x := ν * (1 + (R / (2 * β) + 1 / β ^ 2 + aMax R β ν) * β ^ 2 / 2)
  let d_FP := min (c_FP / 4) ((aMax R β ν - c_FP) / 4)
  let r₀ := min (M * min τ (min (R / 4) ((1 - lam₀) / (4 * C_x))))
    (min ε₁ (min d_FP ((1 - lam₀) / (8 * ν * β))))
  have ha := aMax_pos hR hνβ
  have hM_pos : 0 < M :=
    div_pos (mul_pos (by norm_num) (by dsimp [K_A]; positivity)) (sub_pos.mpr hγ₁_mem.2)
  have hr₀_pos : 0 < r₀ := by
    have : 0 < 1 - lam₀ := sub_pos.mpr hlam₀_mem.2
    have : 0 < aMax R β ν - c_FP := sub_pos.mpr hcFP_lt
    have : 0 < C_x := by dsimp [C_x]; positivity
    have : 0 < d_FP := by dsimp [d_FP]; positivity
    dsimp [r₀]; positivity
  let r_ε := min r₀ (min (M * ε) ε)
  refine ⟨r_ε / (M + 1), div_pos (by dsimp [r_ε]; positivity) (by linarith),
    fun x₀ A₀ hx₀_last hx₀_nn _ hrx₀ hA₀ ↦ ?_⟩
  let p : ℕ → (Fin N → ℝ) × ℝ := fun n ↦ finDimReturnMapIter R β ν τ n (x₀, A₀)
  let W : ℕ → ℝ := fun n ↦ M * prefixSupNorm (N - 1) (Nat.sub_le N 1) (p n).1 + |(p n).2 - A_FP|
  have hW₀_eq : W 0 = M * prefixSupNorm (N - 1) (Nat.sub_le N 1) x₀ + |A₀ - A_FP| := by
    simp [W, p]
  have hW₀_lt : W 0 < r_ε := by
    rw [hW₀_eq]
    calc
      M * prefixSupNorm (N - 1) (Nat.sub_le N 1) x₀ + |A₀ - A_FP|
          < M * (r_ε / (M + 1)) + r_ε / (M + 1) :=
        add_lt_add (mul_lt_mul_of_pos_left hrx₀ hM_pos) hA₀
      _ = r_ε := by field_simp [show M + 1 ≠ 0 by linarith]
  have hW_nn : ∀ n, 0 ≤ W n := fun n ↦
    add_nonneg (mul_nonneg hM_pos.le (prefixSupNorm_nonneg _ _ _)) (abs_nonneg _)
  have hbase : ∀ n : ℕ, (p n).1 ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩ = 0 ∧
      (∀ i, 0 ≤ (p n).1 i) ∧ W n ≤ γ ^ n * W 0 ∧
      (returnMapIter R β ν τ n (x₀, bwdLinearProfile β x₀ A₀)).1 = (p n).1 ∧
      ∀ s ∈ Icc (-τ) 0, (returnMapIter R β ν τ n (x₀, bwdLinearProfile β x₀ A₀)).2 s =
        bwdLinearProfile β (p n).1 (p n).2 s := by
    intro n; induction n with
    | zero =>
      exact ⟨by simp [p, hx₀_last], by simp [p, hx₀_nn], by simp [W], by simp [p],
        fun s _ ↦ by simp [p]⟩
    | succ k ih =>
      obtain ⟨ih_last, ih_nn, ih_W, ih_q1, ih_q2⟩ := ih
      have hWk_lt : W k < r₀ := ih_W.trans_lt ((mul_le_of_le_one_left (hW_nn 0)
        (pow_le_one₀ hγ_mem.1.le hγ_mem.2.le)).trans_lt (hW₀_lt.trans_le (min_le_left _ _)))
      have hstep := (stable_pos_delay_step hN hR hβ hν hcondO hτ_pos hτR4 hFP_sub hτ1.le hτ2.le
        hτ_diff hτ_lin hγ₂ hF₁ ih_q2 ih_last ih_nn hWk_lt).2
      dsimp [p, W] at *; rw [finDimReturnMapIter_succ, returnMapIter_succ]
      refine ⟨hstep.1, hstep.2.1, ?_, by dsimp only; rw [ih_q1]; exact hstep.2.2.2.1,
        fun s hs ↦ by dsimp only; rw [ih_q1]; exact hstep.2.2.2.2 s hs⟩
      calc _ ≤ γ * (M * prefixSupNorm (N - 1) (Nat.sub_le N 1) (p k).1 + |(p k).2 - A_FP|) :=
            hstep.2.2.1
        _ ≤ γ * (γ ^ k * W 0) := mul_le_mul_of_nonneg_left ih_W hγ_mem.1.le
        _ = γ ^ (k + 1) * W 0 := by ring
  have hstep0 := (stable_pos_delay_step hN hR hβ hν hcondO hτ_pos hτR4 hFP_sub hτ1.le hτ2.le
    hτ_diff hτ_lin hγ₂ hF₁ (qA := bwdLinearProfile β x₀ A₀) (fun _ _ ↦ rfl) hx₀_last hx₀_nn
    ((hW₀_eq ▸ hW₀_lt).trans_le (min_le_left _ _))).1
  have heq := returnMapIter_eq_dfTraj (β := β) hN_pos hR hν hνβ hcondO hτ_pos.le hτR
    hstep0.1 hstep0.2.2.2.2.1 hstep0.2.2.2.2.2.1 hx₀_last
    (by simpa [returnTime_def, finDimReturnTime_def] using hstep0.2.2.2.2.2.2)
  have htendW : Tendsto (fun n : ℕ ↦ γ ^ n * W 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ_mem.1.le hγ_mem.2).mul_const (W 0)
  refine ⟨fun n ↦ ?_, ?_, ?_⟩
  · obtain ⟨hn_last, hn_nn, hn_W, hn_q1, hn_q2⟩ := hbase n
    have hWn_le : W n < r_ε := hn_W.trans_lt
      ((mul_le_of_le_one_left (hW_nn 0) (pow_le_one₀ hγ_mem.1.le hγ_mem.2.le)).trans_lt hW₀_lt)
    have hstep_n := (stable_pos_delay_step hN hR hβ hν hcondO hτ_pos hτR4 hFP_sub hτ1.le hτ2.le
      hτ_diff hτ_lin hγ₂ hF₁ hn_q2 hn_last hn_nn (hWn_le.trans_le (min_le_left _ _))).1
    obtain ⟨hxn_Q, hAn_Q, hdom_n, hthr_n, _, _, hmax_n⟩ := hstep_n
    have hWn := hWn_le.trans_le (min_le_right _ _)
    have hrx_ε : prefixSupNorm (N - 1) (Nat.sub_le N 1) (p n).1 < ε :=
      lt_of_mul_lt_mul_left ((le_add_of_nonneg_right (abs_nonneg _)).trans_lt
        (hWn.trans_le (min_le_left _ _))) hM_pos.le
    have hA_ε : |(p n).2 - A_FP| < ε := (le_add_of_nonneg_left (mul_nonneg hM_pos.le
      (prefixSupNorm_nonneg _ _ _))).trans_lt (hWn.trans_le (min_le_right _ _))
    have hq20 : (returnMapIter R β ν τ n (x₀, bwdLinearProfile β x₀ A₀)).2 0 = (p n).2 := by
      have hs := hn_q2 0 ⟨neg_nonpos.mpr hτ_pos.le, le_rfl⟩; rwa [bwdLinearProfile_zero] at hs
    exact ⟨hn_last, hn_nn, hAn_Q.1, hxn_Q, hAn_Q, hdom_n, hthr_n, hmax_n, hn_q1, hn_q2, hq20,
      by rw [← hn_q1, (heq n).1], by rw [← hq20, (heq n).2.1 0 le_rfl, add_zero], hrx_ε, hA_ε⟩
  · simpa [hM_pos.ne'] using (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htendW
      (fun n ↦ mul_nonneg hM_pos.le (prefixSupNorm_nonneg _ _ _))
      (fun n ↦ (le_add_of_nonneg_right (abs_nonneg _)).trans (hbase n).2.2.1)).const_mul M⁻¹
  · exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
      simpa [Real.norm_eq_abs] using tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        htendW (fun _ ↦ abs_nonneg _)
        (fun n ↦ (le_add_of_nonneg_left (mul_nonneg hM_pos.le
          (prefixSupNorm_nonneg _ _ _))).trans (hbase n).2.2.1))

end Papers.arxiv_2405_07752
