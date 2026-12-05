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

public import Papers.arxiv_2405_07752.PartSyncDefs

/-!
# Sharpness of Lipschitz Initial History in `STABCRIT` and Definition 4.1(ii)

This module formalizes a `K = 1` sharpness counterexample demonstrating that dropping the
`β * A_max`-Lipschitz continuity requirement on `A_init|_{[-τ, 0]}` breaks `STABCRIT` /
Definition 4.1(ii), even when `A_init ∈ C^∞(ℝ)` maps `[-τ, 0]` into `[0, A_max]` and all other
hypotheses of `STABCRIT` hold, for `arXiv:2405.07752v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07752.counterexample_stabcrit_nonlipschitz_init`: `K = 1` counterexample
  showing failure of Definition 4.1(ii) stability when `A_init` is smooth in `[0, A_max]` but
  not `β * A_max`-Lipschitz.
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral Topology
open scoped NNReal

/-! ### Sharpness Counterexample Without `β * A_max`-Lipschitz Initial History -/

private theorem counterexample_exp_bounds :
    (25 / 16 : ℝ) ≤ Real.exp (1 / 2) ∧ Real.exp (1 / 2) ≤ 4096 / 2401 ∧
      (2401 / 4096 : ℝ) ≤ Real.exp (-(1 / 2)) ∧
      (390625 / 65536 : ℝ) ≤ Real.exp 2 ∧ (15625 / 4096 : ℝ) ≤ Real.exp (3 / 2) := by
  have h_lo4 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
  have h_lo2 : (25 / 16 : ℝ) ≤ Real.exp (1 / 2) := by
    rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.exp_add]
    nlinarith [Real.exp_nonneg (1 / 4 : ℝ)]
  have h_neg8 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8)) := by
    linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
  have h_pos8 : Real.exp (1 / 8) ≤ 8 / 7 := by
    rw [show (1 / 8 : ℝ) = -(-(1 / 8)) by norm_num, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by linarith)
  have h_pos4 : Real.exp (1 / 4) ≤ 64 / 49 := by
    rw [show (1 / 4 : ℝ) = 1 / 8 + 1 / 8 by norm_num, Real.exp_add]
    nlinarith [Real.exp_nonneg (1 / 8 : ℝ)]
  have h_hi2 : Real.exp (1 / 2) ≤ 4096 / 2401 := by
    rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.exp_add]
    nlinarith [Real.exp_nonneg (1 / 4 : ℝ)]
  have h_neg2 : (2401 / 4096 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
  have h_1 : (625 / 256 : ℝ) ≤ Real.exp 1 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_nonneg (1 / 2 : ℝ)]
  have h_32 : (15625 / 4096 : ℝ) ≤ Real.exp (3 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_nonneg (1 : ℝ), Real.exp_nonneg (1 / 2 : ℝ)]
  have h_2 : (390625 / 65536 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_nonneg (1 : ℝ)]
  exact ⟨h_lo2, h_hi2, h_neg2, h_2, h_32⟩

private theorem counterexample_syncAFP_bounds :
    let R : ℝ := 2; let β : ℝ := 1; let ν : ℝ := 1 / 4; let τ : ℝ := 1 / 2
    let aFP := syncAFP R β ν τ
    condOrder R β ν ∧ condSync R β ν τ ∧
      syncA0 β τ < 1 / 8 ∧ 1 / 2 < aFP ∧ aFP < 1 := by
  intro R β ν τ aFP
  obtain ⟨_, h_hi2, h_neg2, h_2, _⟩ := counterexample_exp_bounds
  have hcondO : condOrder R β ν := by rw [condOrder_def]; dsimp [R, β, ν]; norm_num
  have hRτ : 0 < syncR R β ν τ := by rw [syncR_def]; dsimp [R, β, ν, τ]; linarith
  have hNuτ : syncNu β ν τ < β := by rw [syncNu_def]; dsimp [β, ν, τ]; linarith
  have hcondS : condSync R β ν τ := by rw [condSync_def]; exact ⟨hRτ, hNuτ⟩
  have hA0 : syncA0 β τ < 1 / 8 := by rw [syncA0_def]; dsimp [β, τ]; linarith
  have hF_half : 1 / 2 < syncReturnMap R β ν τ (1 / 2) := by
    rw [syncReturnMap_def, syncR_def, syncNu_def]; dsimp [R, β, ν, τ]
    let tR : ℝ := 2 + 1 / 4 * (1 + 1 / 2 - Real.exp (1 / 2)) + 1 / 4 * Real.exp (1 / 2) * (1 / 2)
    have htR : 2 ≤ tR := by dsimp [tR]; linarith
    have hexp_eq : -1 * (2 + 1 / 4 * (1 + 1 * (1 / 2) - Real.exp (1 * (1 / 2))) / 1 ^ 2 +
        1 / 4 * Real.exp (1 * (1 / 2)) * (1 / 2)) = -tR := by
      dsimp [tR]; simp only [one_mul]; ring
    have hexp : Real.exp (-tR) ≤ 65536 / 390625 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [h_2, Real.exp_le_exp.mpr htR]
    have hcoef_le : -(1 / 2 * (1 - 1 / 4 * Real.exp (1 * (1 / 2)) / 1) -
        (2 + 1 / 4 * (1 + 1 * (1 / 2) - Real.exp (1 * (1 / 2))) / 1 ^ 2) / 1 - 1 / 1 ^ 2) ≤
        343 / 128 := by simp only [one_mul]; linarith
    have hmul := mul_le_mul hcoef_le hexp (Real.exp_nonneg _) (by norm_num)
    rw [hexp_eq]; linarith
  have hF_one : syncReturnMap R β ν τ 1 < 1 := by
    rw [syncReturnMap_def]; dsimp [β]
    have h1 : 1 * (1 - syncNu 1 ν τ / 1) - syncR R 1 ν τ / 1 - 1 / 1 ^ 2 =
        -(syncNu 1 ν τ + syncR R 1 ν τ) := by ring
    have hnu_pos : 0 < syncNu 1 ν τ := by rw [syncNu_def]; dsimp [ν, τ]; positivity
    rw [h1]
    nlinarith [add_pos hnu_pos hRτ, Real.exp_pos (-1 * (syncR R 1 ν τ + syncNu 1 ν τ * 1))]
  have hcont : Continuous (fun A ↦ syncReturnMap R β ν τ A - A) := by
    rw [funext fun A ↦ syncReturnMap_def R β ν τ A]
    exact (continuous_const.add (Continuous.mul
      (((continuous_id.mul continuous_const).sub continuous_const).sub continuous_const)
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.add (continuous_const.mul continuous_id)))))).sub continuous_id
  obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hcont.continuousOn (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc _ _)
  dsimp only at hr_zero
  have hr_eq : r = aFP := (syncAFP_eq_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hcondS).mpr ⟨mem_Ici.mpr (by linarith [hA0, hr_mem.1]),
      sub_eq_zero.mp hr_zero⟩
  exact ⟨hcondO, hcondS, hA0,
    hr_eq ▸ lt_of_le_of_ne hr_mem.1 (fun h ↦ by rw [← h] at hr_zero; linarith),
    hr_eq ▸ lt_of_le_of_ne hr_mem.2 (fun h ↦ by rw [h] at hr_zero; linarith)⟩

private theorem counterexample_sync_returnA_formula {A_init : ℝ → ℝ}
    (hA : ∀ s ∈ Icc (-(1 / 2 : ℝ)) 0, 0 ≤ A_init s) (c₀ : ClusterDist 2 1) :
    let R : ℝ := 2; let β : ℝ := 1; let ν : ℝ := 1 / 4; let τ : ℝ := 1 / 2
    let tR := returnTime R ν τ A_init
    ∀ s ∈ Icc (-τ) 0,
      returnMapClusterA c₀ R β ν τ 0 A_init s =
        1 - s + (A_init 0 - tR - 1) * Real.exp (-(tR + s)) := by
  intro R β ν τ tR s hs
  have htraj := isDFTrajectory_dfTraj (R := R) (β := β) (ν := ν) (τ := τ) (N := 2)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (x₀ := clusterExpand c₀ 0) (fun _ ↦ by simp) hA
  have htR_ge : 2 ≤ tR := by
    dsimp [tR]; rw [returnTime_def]; dsimp [R, ν]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (hA (-(1 / 2)) ⟨le_rfl, by norm_num⟩)]
  have hts_pos : 0 < tR + s := by dsimp [τ] at hs; linarith [hs.1, htR_ge]
  have hx_seg : ∀ u, 0 < u → u ≤ tR → ∀ i : Fin 2,
      dfTrajX R β ν τ (clusterExpand c₀ 0) A_init u i = tR - u := fun u hu0 huR i ↦ by
    have hF0 : firingSeq R ν τ (clusterExpand c₀ 0 i)
        (dfTrajA R β ν τ (clusterExpand c₀ 0) A_init) 0 = 0 := by simp
    have hAm : dfTrajA R β ν τ (clusterExpand c₀ 0) A_init (-τ) = A_init (-τ) :=
      htraj.init_A (-τ) ⟨le_rfl, by norm_num⟩
    have hF1 : firingSeq R ν τ (clusterExpand c₀ 0 i)
        (dfTrajA R β ν τ (clusterExpand c₀ 0) A_init) 1 = tR := by
      dsimp [tR]; rw [firingSeq_succ, hF0, zero_add, zero_sub, hAm, returnTime_def]
    have hxb := htraj.x_between_firings i 0 u (hF0 ▸ hu0) (hF1 ▸ huR); rwa [hF1] at hxb
  have hA0 : dfTrajA R β ν τ (clusterExpand c₀ 0) A_init 0 = A_init 0 :=
    htraj.init_A 0 ⟨by norm_num, le_rfl⟩
  have hint_eq : ∫ u in (0 : ℝ)..(tR + s),
      Real.exp (β * u) * meanConc (dfTrajX R β ν τ (clusterExpand c₀ 0) A_init u) =
      ∫ u in (0 : ℝ)..(tR + s), Real.exp (β * u) * (tR - u) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le hts_pos.le] at hu; rw [meanConc_def]
    simp [hx_seg u hu.1 (by linarith [hu.2, hs.2])]; ring
  rw [returnMapClusterA_apply, htraj.evol_A (tR + s) hts_pos.le, hA0, phiFlow_def, hint_eq,
    ← phiFlow_def, phiFlow_affine (by norm_num : β ≠ 0)]
  dsimp [β]; simp only [one_mul, neg_mul]; ring

private theorem counterexample_AFP_props :
    let R : ℝ := 2; let β : ℝ := 1; let ν : ℝ := 1 / 4; let τ : ℝ := 1 / 2
    let AFP : ℝ → ℝ := bwdLinearProfile β (0 : Fin 1 → ℝ) (syncAFP R β ν τ)
    (∀ s : ℝ, AFP s = 1 - s + (syncAFP R β ν τ - 1) * Real.exp (-s)) ∧
      (∀ s ∈ Icc (-τ) 0, 0 < AFP s) ∧ (∀ s ∈ Icc (-τ) 0, AFP s < aMax R β ν) ∧
      LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) AFP (Icc (-τ) 0) ∧
      τ - β * AFP (-τ) < 0 := by
  intro R β ν τ AFP
  obtain ⟨_, _, _, haFP_lo, haFP_hi⟩ := counterexample_syncAFP_bounds
  obtain ⟨_, h_hi2, _, _, _⟩ := counterexample_exp_bounds
  have haMax_val : aMax R β ν = 8 / 3 := by rw [aMax_def]; dsimp [R, β, ν]; norm_num
  have hAFP_form : ∀ s : ℝ, AFP s = 1 - s + (syncAFP R β ν τ - 1) * Real.exp (-s) := fun s ↦ by
    dsimp [AFP, β]; rw [bwdLinearProfile_def]
    have h0 : (fun u : ℝ ↦ meanConc (0 : Fin 1 → ℝ) - u) = fun u ↦ 0 - u := by
      simp only [meanConc_zero]
    rw [h0, phiFlow_affine (by norm_num : (1 : ℝ) ≠ 0) 0 s (syncAFP R 1 ν τ)]
    simp only [neg_mul, one_mul]; ring
  have hAFP_pos : ∀ s ∈ Icc (-τ) 0, 0 < AFP s := fun s hs ↦ by
    rw [hAFP_form s]; dsimp [R, β, ν, τ] at hs ⊢
    have hexp := (Real.exp_le_exp.mpr (by linarith [hs.1] : -s ≤ 1 / 2)).trans h_hi2
    nlinarith [Real.exp_pos (-s), hs.2]
  have hAFP_lt : ∀ s ∈ Icc (-τ) 0, AFP s < aMax R β ν := fun s hs ↦ by
    rw [hAFP_form s, haMax_val]; dsimp [R, β, ν, τ] at hs ⊢
    nlinarith [Real.exp_nonneg (-s), hs.1]
  have hAFP_lip : LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) AFP (Icc (-τ) 0) := by
    rw [haMax_val, show β * (8 / 3 : ℝ) = 8 / 3 by dsimp [β]; ring,
      Real.toNNReal_of_nonneg (by norm_num)]
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun s ↦ -1 - (syncAFP R β ν τ - 1) * Real.exp (-s))
      (convex_Icc (-τ) 0) (fun s _ ↦ ?_) (fun s hs ↦ ?_)
    · rw [show AFP = fun u : ℝ ↦ 1 - u + (syncAFP R β ν τ - 1) * Real.exp (-u) from
        funext hAFP_form]
      have hd1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun u : ℝ ↦ (syncAFP R β ν τ - 1) * Real.exp (-u))
          (-(syncAFP R β ν τ - 1) * Real.exp (-s)) s :=
        ((hasDerivAt_neg s).exp.const_mul _).congr_deriv (by ring)
      exact ((hd1.add hd2).congr_deriv (by ring)).hasDerivWithinAt
    · change ‖-1 - (syncAFP R β ν τ - 1) * Real.exp (-s)‖ ≤ 8 / 3
      rw [Real.norm_eq_abs, abs_le]; dsimp [R, β, ν, τ] at hs ⊢
      have hexp := (Real.exp_le_exp.mpr (by linarith [hs.1] : -s ≤ 1 / 2)).trans h_hi2
      exact ⟨by nlinarith [Real.exp_nonneg (-s)], by nlinarith [Real.exp_pos (-s)]⟩
  have hneg : τ - β * AFP (-τ) < 0 := by
    have h1 := hAFP_form (-τ); dsimp [R, β, ν, τ] at h1 ⊢
    rw [show -(-(1 / 2 : ℝ)) = 1 / 2 by ring] at h1; nlinarith
  exact ⟨hAFP_form, hAFP_pos, hAFP_lt, hAFP_lip, hneg⟩

private theorem counterexample_isFP (c₀ : ClusterDist 2 1) :
    let R : ℝ := 2; let β : ℝ := 1; let ν : ℝ := 1 / 4; let τ : ℝ := 1 / 2
    let yFP : Fin 1 → ℝ := 0
    let AFP : ℝ → ℝ := bwdLinearProfile β (0 : Fin 1 → ℝ) (syncAFP R β ν τ)
    IsPartSyncFixedPoint R β ν τ (by decide : 0 < 1) c₀ yFP AFP := by
  intro R β ν τ yFP AFP
  obtain ⟨_, hcondS, _, _, _⟩ := counterexample_syncAFP_bounds
  obtain ⟨hAFP_form, hAFP_pos, hAFP_lt, hAFP_lip, _⟩ := counterexample_AFP_props
  have hAFP_nn : ∀ s ∈ Icc (-τ) 0, 0 ≤ AFP s := fun s hs ↦ (hAFP_pos s hs).le
  have haMax_val : aMax R β ν = 8 / 3 := by rw [aMax_def]; dsimp [R, β, ν]; norm_num
  have hfor_all := counterexample_sync_returnA_formula hAFP_nn c₀
  have hFP_eqA : ∀ s ∈ Icc (-τ) 0, returnMapClusterA c₀ R β ν τ yFP AFP s = AFP s := fun s hs ↦ by
    have hsync := finDimTrajA_fin1_eq_syncReturnMap (R := R) (β := β) (ν := ν) (τ := τ)
      (A := syncAFP R β ν τ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by obtain ⟨_, _, _, ha_lo, _⟩ := counterexample_syncAFP_bounds; linarith)
    have hA_scale : dfTrajA R β ν τ (clusterExpand c₀ 0) AFP (returnTime R ν τ AFP) =
        syncAFP R β ν τ := by
      let hc1 : ClusterDist 1 1 := ⟨fun _ ↦ 1, fun _ ↦ Nat.one_pos, by simp⟩
      have hsc_eq : clusterScale hc1 2 (by decide) = c₀ := by
        ext k; fin_cases k; have hs := c₀.sum_eq; simp at hs; simp [hc1, hs]
      have hsc := (dfTraj_clusterScale (R := R) (β := β) (ν := ν) (τ := τ) (by decide : 0 < 1)
        (by dsimp [R]; norm_num) (by dsimp [ν]; norm_num) (by dsimp [τ]; norm_num)
        hc1 2 (by decide) (y₀ := (0 : Fin 1 → ℝ)) (fun _ ↦ le_rfl) hAFP_nn).2
        (returnTime R ν τ AFP) (by
          rw [returnTime_def]; dsimp [R, ν, τ]
          linarith [hAFP_nn (-(1 / 2)) ⟨le_rfl, by norm_num⟩])
      rw [hsc_eq, clusterExpand_zero hc1, ← finDimTrajA_def] at hsc
      have heq1 := hsync.trans (syncAFP_eq (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hcondS)
      rw [show R + ν * bwdLinearProfile β (0 : Fin 1 → ℝ) (syncAFP R β ν τ) (-τ) =
        returnTime R ν τ AFP by rw [returnTime_def]] at heq1
      exact hsc.trans heq1
    have htR_eq : (AFP 0 - returnTime R ν τ AFP - 1) * Real.exp (-returnTime R ν τ AFP) =
        syncAFP R β ν τ - 1 := by
      have h0 := hfor_all 0 ⟨by norm_num, le_rfl⟩
      rw [returnMapClusterA_apply, add_zero, hA_scale] at h0; linarith
    have hexp_split : (AFP 0 - returnTime R ν τ AFP - 1) *
        Real.exp (-(returnTime R ν τ AFP + s)) =
        ((AFP 0 - returnTime R ν τ AFP - 1) * Real.exp (-returnTime R ν τ AFP)) *
          Real.exp (-s) := by
      rw [show -(returnTime R ν τ AFP + s) = -returnTime R ν τ AFP + -s by ring,
        Real.exp_add, mul_assoc]
    rw [show (yFP : Fin 1 → ℝ) = 0 from rfl, hfor_all s hs, hexp_split, htR_eq]
    exact (hAFP_form s).symm
  refine
    { last_zero := rfl
      strictAnti := fun a b hab ↦ absurd (Subsingleton.elim a b ▸ hab) (lt_irrefl _)
      y_mem_box := fun _ ↦ ⟨le_rfl, by rw [haMax_val]; dsimp [R, β, ν]; norm_num⟩
      A_mem_box := fun s hs ↦ ⟨hAFP_nn s hs, (hAFP_lt s hs).le⟩, A_lip := hAFP_lip
      max_lt_returnTime := by
        rw [returnTime_def]; dsimp [yFP, R, ν]; linarith [hAFP_nn (-τ) ⟨le_rfl, by norm_num⟩]
      fixed_y := ?_, fixed_A := hFP_eqA }
  ext k; rw [returnMapClusterY_apply, returnMapTrajX_def]
  have hN := c₀.N_pos (by decide : 0 < 1)
  have hx₀_box : ∀ i : Fin 2, clusterExpand c₀ yFP i ∈ Icc 0 (R + ν * aMax R β ν) :=
    clusterExpand_mem_Icc (b := R + ν * aMax R β ν)
      fun _ ↦ ⟨le_rfl, by rw [haMax_val]; dsimp [R, ν]; norm_num⟩
  have hba_nn : 0 ≤ β * aMax R β ν := by rw [haMax_val]; dsimp [β]; norm_num
  have hcoe : (⟨β * aMax R β ν, hba_nn⟩ : ℝ≥0) = (1 * aMax 2 1 (1 / 4)).toNNReal :=
    NNReal.eq (by rw [Real.coe_toNNReal _ (by dsimp [R, β, ν] at hba_nn; exact hba_nn)]; rfl)
  have hLip_nn : LipschitzOnWith (⟨β * aMax R β ν, hba_nn⟩ : ℝ≥0) AFP (Icc (-τ) 0) :=
    hcoe ▸ hAFP_lip
  have hmax_lt : maxConc hN (clusterExpand c₀ yFP) < R + ν * AFP (-τ) := by
    rw [maxConc_clusterExpand (by decide), maxConc_def]; dsimp [yFP, R, ν]
    simp only [Finset.sup'_const, Pi.zero_apply]; linarith [hAFP_nn (-τ) ⟨le_rfl, by norm_num⟩]
  have hord := firingMap_order_preserved hN (by norm_num) (by norm_num) (by norm_num)
    (by rw [condOrder_def]; dsimp [R, β, ν]; norm_num) (by norm_num)
    (isDFTrajectory_dfTraj hN (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ by simp [yFP]) hAFP_nn)
    hx₀_box (fun s hs ↦ ⟨hAFP_nn s hs, (hAFP_lt s hs).le⟩) hLip_nn (by simp [yFP]) hmax_lt
  rw [returnTime_def]; exact (hord.2.2.2.2.1 (clusterRep c₀ k)).mpr (by simp [yFP])

private theorem counterexample_isOneStepStable (c₀ : ClusterDist 2 1) :
    let R : ℝ := 2; let β : ℝ := 1; let ν : ℝ := 1 / 4; let τ : ℝ := 1 / 2
    let yFP : Fin 1 → ℝ := 0
    let AFP : ℝ → ℝ := bwdLinearProfile β (0 : Fin 1 → ℝ) (syncAFP R β ν τ)
    IsOneStepStableInSubspace R β ν τ (by decide : 0 < 1) c₀ yFP AFP := by
  intro R β ν τ yFP AFP
  obtain ⟨_, _, _, _, haFP_hi⟩ := counterexample_syncAFP_bounds
  obtain ⟨_, _, _, _, h_32⟩ := counterexample_exp_bounds
  obtain ⟨_, hAFP_pos, hAFP_lt, hAFP_lip, _⟩ := counterexample_AFP_props
  have hFP := counterexample_isFP c₀
  have hAFP_nn : ∀ s ∈ Icc (-τ) 0, 0 ≤ AFP s := fun s hs ↦ (hAFP_pos s hs).le
  rw [isOneStepStableInSubspace_iff]
  refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro ε hε y A_init hlast _ hA hLip hdist
  have hy0 : y = 0 := funext fun k ↦ Subsingleton.elim k ⟨0, by decide⟩ ▸ hlast
  have hprefix0 : prefixSupNorm (1 - 1) (Nat.sub_le 1 1)
      (returnMapClusterY c₀ R β ν τ y A_init - yFP) = 0 := by simp [prefixSupNorm_zero]
  have hcont_init : ContinuousOn (fun s ↦ A_init (0 + s) - AFP (0 + s)) (Icc (-τ) 0) := by
    simpa only [zero_add] using continuousOn_sub_of_lipschitzOnWith hLip hAFP_lip
  have hsup : supNormShiftDiff A_init 0 AFP 0 τ ≤ ε := le_trans (le_max_right _ _) hdist
  have hdA0 : |A_init 0 - AFP 0| ≤ ε := by
    have ha := abs_le_supNormShiftDiff hcont_init ⟨by norm_num, le_rfl⟩
    simp only [zero_add] at ha; exact ha.trans hsup
  have hdAm : |A_init (-τ) - AFP (-τ)| ≤ ε := by
    have ha := abs_le_supNormShiftDiff hcont_init ⟨le_rfl, by norm_num⟩
    simp only [zero_add] at ha; exact ha.trans hsup
  let tR' := returnTime R ν τ A_init; let tR := returnTime R ν τ AFP
  have hAFP_m_le : AFP (-τ) ≤ 8 / 3 := by
    have := hAFP_lt (-τ) ⟨le_rfl, by norm_num⟩; rw [aMax_def] at this; linarith
  have htR'_ge : 2 ≤ tR' := by
    dsimp [tR']; rw [returnTime_def]; dsimp [R, ν, τ]
    linarith [hA (-(1 / 2)) ⟨le_rfl, by norm_num⟩]
  have htR'_le : tR' ≤ 3 := by
    dsimp [tR']; rw [returnTime_def]; dsimp [R, ν, τ] at hAFP_m_le hdAm ⊢
    linarith [(abs_le.mp hdAm).2, hε.2]
  have htR_ge : 2 ≤ tR := by
    dsimp [tR]; rw [returnTime_def]; dsimp [R, ν, τ]; linarith [hAFP_nn (-τ) ⟨le_rfl, by norm_num⟩]
  have htR_le : tR ≤ 3 := by
    dsimp [tR]; rw [returnTime_def]; dsimp [R, ν, τ] at hAFP_m_le ⊢; linarith
  have hcont_ret : ContinuousOn (fun s ↦
      returnMapClusterA c₀ R β ν τ y A_init (0 + s) - AFP (0 + s)) (Icc (-τ) 0) := by
    have hc : ContinuousOn (fun s : ℝ ↦
        (1 - s + (A_init 0 - tR' - 1) * Real.exp (-(tR' + s))) - AFP s) (Icc (-τ) 0) :=
      (((continuous_const.sub continuous_id).add (continuous_const.mul
        (Real.continuous_exp.comp
          (continuous_const.add continuous_id).neg))).continuousOn).sub hAFP_lip.continuousOn
    exact hc.congr fun s hs ↦ by
      rw [zero_add, hy0, counterexample_sync_returnA_formula hA c₀ s hs]
  rw [hprefix0, max_eq_right (supNormShiftDiff_nonneg _ _ _ _ _)]
  refine (supNormShiftDiff_le_iff (by norm_num) hcont_ret).mpr fun s hs ↦ ?_
  rw [zero_add, hy0, counterexample_sync_returnA_formula hA c₀ s hs,
    show AFP s = returnMapClusterA c₀ R β ν τ yFP AFP s from (hFP.fixed_A s hs).symm,
    show (yFP : Fin 1 → ℝ) = 0 from rfl, counterexample_sync_returnA_formula hAFP_nn c₀ s hs]
  let φ : ℝ → ℝ := fun t ↦ 1 - s + (AFP 0 - t - 1) * Real.exp (-(t + s))
  have he_le : ∀ t ∈ Icc (2 : ℝ) 3, Real.exp (-(t + s)) ≤ 4096 / 15625 := fun t ht ↦ by
    rw [Real.exp_neg]; exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by
      nlinarith [Real.exp_le_exp.mpr
        (show (3 / 2 : ℝ) ≤ t + s by dsimp [τ] at hs; linarith [hs.1, ht.1]), h_32])
  have hφ_lip : LipschitzOnWith ⟨3 * (4096 / 15625), by norm_num⟩ φ (Icc 2 3) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t ↦ (t - AFP 0) * Real.exp (-(t + s))) (convex_Icc 2 3) (fun t _ ↦ ?_)
      (fun t ht ↦ ?_)
    · have hd1 : HasDerivAt (fun u ↦ AFP 0 - u - 1) (-1) t :=
        (((hasDerivAt_const t (AFP 0)).sub (hasDerivAt_id' t)).sub_const 1).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun u ↦ Real.exp (-(u + s))) (-Real.exp (-(t + s))) t :=
        (((hasDerivAt_id' t).add_const s).neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
      exact (((hasDerivAt_const t (1 - s)).add (hd1.mul hd2)).congr_deriv
        (by ring)).hasDerivWithinAt
    · change ‖(t - AFP 0) * Real.exp (-(t + s))‖ ≤ 3 * (4096 / 15625)
      have h0 : AFP 0 ∈ Icc 0 1 := ⟨hAFP_nn 0 ⟨by norm_num, le_rfl⟩,
        by dsimp [AFP]; rw [bwdLinearProfile_zero]; dsimp [R, β, ν, τ]; exact haFP_hi.le⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (abs_le.mpr ⟨by linarith [ht.1, h0.2], by linarith [ht.2, h0.1]⟩)
        (he_le t ht) (Real.exp_nonneg _) (by norm_num)
  have hdiff_split : (1 - s + (A_init 0 - tR' - 1) * Real.exp (-(tR' + s))) -
      (1 - s + (AFP 0 - tR - 1) * Real.exp (-(tR + s))) =
      (A_init 0 - AFP 0) * Real.exp (-(tR' + s)) + (φ tR' - φ tR) := by dsimp [φ]; ring
  have hterm1 : |(A_init 0 - AFP 0) * Real.exp (-(tR' + s))| ≤ (4096 / 15625) * ε := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (4096 / 15625)]
    exact mul_le_mul hdA0 (he_le tR' ⟨htR'_ge, htR'_le⟩) (Real.exp_nonneg _) (by linarith [hε.1])
  have htR_diff : |tR' - tR| ≤ (1 / 4) * ε := by
    have : tR' - tR = (1 / 4) * (A_init (-τ) - AFP (-τ)) := by
      dsimp [tR', tR]; rw [returnTime_def, returnTime_def]; ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_mul_of_nonneg_left hdAm (by norm_num)
  have hterm2 : |φ tR' - φ tR| ≤ (3 * (4096 / 15625)) * ((1 / 4) * ε) :=
    (hφ_lip.dist_le_mul tR' ⟨htR'_ge, htR'_le⟩ tR ⟨htR_ge, htR_le⟩).trans
      (mul_le_mul_of_nonneg_left htR_diff (NNReal.coe_nonneg _))
  have hsum : (4096 / 15625) * ε + (3 * (4096 / 15625)) * ((1 / 4) * ε) ≤ 1 / 2 * ε := by
    nlinarith [hε.1]
  rw [hdiff_split]; exact (abs_add_le _ _).trans (by linarith [hterm1, hterm2, hsum])

private theorem counterexample_bump_props {ε y₀ : ℝ} (hε : 0 < ε) (hy₀ : 0 < y₀) :
    let τ : ℝ := 1 / 2
    let AFP : ℝ → ℝ := bwdLinearProfile 1 (0 : Fin 1 → ℝ) (syncAFP 2 1 (1 / 4) τ)
    let φ : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹
    let h : ℝ := y₀ / 10
    let A_init : ℝ → ℝ := fun s ↦
      (1 - s + (syncAFP 2 1 (1 / 4) τ - 1) * Real.exp (-s)) +
        (ε / 2) * (φ ((s + τ) / h) - φ ((s + τ - y₀) / h))
    (∀ s : ℝ, |A_init s - AFP s| ≤ ε / 2) ∧ ContDiff ℝ ⊤ A_init ∧
      A_init (-τ) = AFP (-τ) + (ε / 2) * (100 / 101) ∧
      A_init (y₀ - τ) = AFP (y₀ - τ) - (ε / 2) * (100 / 101) := by
  intro τ AFP φ h A_init
  obtain ⟨hAFP_form, _, _, _, _⟩ := counterexample_AFP_props
  have hφ_mem : ∀ t : ℝ, φ t ∈ Ioc 0 1 := fun t ↦ by
    dsimp [φ]
    exact ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])⟩
  have hdiff : ∀ s : ℝ, |A_init s - AFP s| ≤ ε / 2 := fun s ↦ by
    dsimp [AFP]; rw [hAFP_form s]
    have heq : A_init s - (1 - s + (syncAFP 2 1 (1 / 4) τ - 1) * Real.exp (-s)) =
        (ε / 2) * (φ ((s + τ) / h) - φ ((s + τ - y₀) / h)) := by dsimp [A_init]; ring
    rw [heq, abs_mul, abs_of_pos (half_pos hε)]
    have h1 := hφ_mem ((s + τ) / h); have h2 := hφ_mem ((s + τ - y₀) / h)
    have hφ_diff : |φ ((s + τ) / h) - φ ((s + τ - y₀) / h)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    nlinarith
  have hcd : ContDiff ℝ ⊤ A_init :=
    ((contDiff_const.sub contDiff_id).add
      (contDiff_const.mul (Real.contDiff_exp.comp contDiff_id.neg))).add
      (contDiff_const.mul ((((contDiff_const.add
        ((contDiff_id : ContDiff ℝ ⊤ (fun t : ℝ ↦ t)).pow 2)).inv fun _ ↦ by positivity).comp
          ((contDiff_id.add contDiff_const).div_const h)).sub
        (((contDiff_const.add ((contDiff_id : ContDiff ℝ ⊤ (fun t : ℝ ↦ t)).pow 2)).inv
          fun _ ↦ by positivity).comp
          (((contDiff_id.add contDiff_const).sub contDiff_const).div_const h))))
  have hm : A_init (-τ) = AFP (-τ) + (ε / 2) * (100 / 101) := by
    dsimp [AFP]; rw [hAFP_form (-τ)]; dsimp [A_init, φ]
    rw [show (-τ + τ) / h = 0 by ring,
      show (-τ + τ - y₀) / h = -10 by dsimp [h]; field_simp [hy₀.ne']; ring]
    ring
  have hyv : A_init (y₀ - τ) = AFP (y₀ - τ) - (ε / 2) * (100 / 101) := by
    dsimp [AFP]; rw [hAFP_form (y₀ - τ)]; dsimp [A_init, φ]
    rw [show (y₀ - τ + τ) / h = 10 by dsimp [h]; field_simp [hy₀.ne']; ring,
      show (y₀ - τ + τ - y₀) / h = 0 by ring]
    ring
  exact ⟨hdiff, hcd, hm, hyv⟩

private theorem counterexample_return_lb {ε y₀ : ℝ} {A_init : ℝ → ℝ}
    (hε_half : ε ≤ 1 / 2) (hy₀_pos : 0 < y₀) (hy₀_10 : y₀ ≤ ε / 10)
    (hA_nn : ∀ s ∈ Icc (-(1 / 2 : ℝ)) 0, 0 ≤ A_init s)
    (hAm_val : A_init (-(1 / 2)) =
      bwdLinearProfile 1 (0 : Fin 1 → ℝ) (syncAFP 2 1 (1 / 4) (1 / 2)) (-(1 / 2)) +
        (ε / 2) * (100 / 101))
    (hAy_val : A_init (y₀ - 1 / 2) =
      bwdLinearProfile 1 (0 : Fin 1 → ℝ) (syncAFP 2 1 (1 / 4) (1 / 2)) (y₀ - 1 / 2) -
        (ε / 2) * (100 / 101)) :
    let c' : ClusterDist 2 2 := ⟨fun _ ↦ 1, fun _ ↦ Nat.one_pos, by simp⟩
    let y : Fin 2 → ℝ := fun k ↦ if k.1 = 0 then y₀ else 0
    (2 : ℝ) / 2 < (returnMapClusterIter c' 2 1 (1 / 4) (1 / 2) 1 (y, A_init)).1
      ⟨0, by decide⟩ := by
  intro c' y
  obtain ⟨_, _, _, hAFP_lip, _⟩ := counterexample_AFP_props
  let AFP := bwdLinearProfile 1 (0 : Fin 1 → ℝ) (syncAFP 2 1 (1 / 4) (1 / 2))
  have hy_nn : ∀ k, 0 ≤ y k := fun k ↦ by dsimp [y]; split_ifs <;> linarith
  have htraj := isDFTrajectory_dfTraj (R := (2 : ℝ)) (β := 1) (ν := 1 / 4) (τ := 1 / 2) (N := 2)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (x₀ := clusterExpand c' y) (clusterExpand_nonneg hy_nn) hA_nn
  let x := dfTrajX 2 1 (1 / 4) (1 / 2) (clusterExpand c' y) A_init
  let A := dfTrajA 2 1 (1 / 4) (1 / 2) (clusterExpand c' y) A_init
  have hce : ∀ k : Fin 2, clusterExpand c' y k = y k := fun k ↦ by
    rw [clusterExpand_apply]; congr 1; rw [clusterAssign_eq_iff]
    fin_cases k
    · refine ⟨by simp, ?_⟩; rw [clusterPrefix_succ c' (by decide), clusterPrefix_zero]; simp [c']
    · refine ⟨?_, by rw [show (1 + 1 : ℕ) = 2 from rfl, clusterPrefix_K]; decide⟩
      rw [clusterPrefix_succ c' (by decide), clusterPrefix_zero]; simp [c']
  have hrep0 : clusterRep c' 0 = 0 := by ext; simp [clusterRep_val]
  have hAFP_lip_diff : |AFP (-(1 / 2)) - AFP (y₀ - 1 / 2)| ≤ (8 / 3 : ℝ) * y₀ := by
    have hLip_d := hAFP_lip.dist_le_mul (-(1 / 2)) ⟨le_rfl, by norm_num⟩ (y₀ - 1 / 2)
      ⟨by linarith, by linarith⟩
    have hcoe : (Real.toNNReal ((1 : ℝ) * aMax 2 1 (1 / 4)) : ℝ) = 8 / 3 := by
      rw [Real.toNNReal_of_nonneg (by rw [aMax_def]; norm_num), NNReal.coe_mk, aMax_def]; norm_num
    change |AFP (-(1 / 2)) - AFP (y₀ - 1 / 2)| ≤ _ * |-(1 / 2) - (y₀ - 1 / 2)| at hLip_d
    rw [hcoe, show -(1 / 2 : ℝ) - (y₀ - 1 / 2) = -y₀ by ring, abs_neg,
      abs_of_pos hy₀_pos] at hLip_d
    exact hLip_d
  let tR := returnTime 2 (1 / 4) (1 / 2) A_init
  let t01 := firingSeq 2 (1 / 4) (1 / 2) (clusterExpand c' y 0) A 1
  let t02 := firingSeq 2 (1 / 4) (1 / 2) (clusterExpand c' y 0) A 2
  have ht01_eq : t01 = y₀ + 2 + (1 / 4) * A_init (y₀ - 1 / 2) := by
    dsimp [t01]; rw [firingSeq_succ, firingSeq_zero, hce 0, show y 0 = y₀ from by simp [y]]
    dsimp [A]; rw [htraj.init_A (y₀ - 1 / 2) ⟨by linarith, by linarith⟩]
  have htR_eq : tR = 2 + (1 / 4) * A_init (-(1 / 2)) := returnTime_def 2 (1 / 4) (1 / 2) A_init
  have hdiff_eq : tR - t01 =
      (1 / 4) * ((AFP (-(1 / 2)) - AFP (y₀ - 1 / 2)) + ε * (100 / 101)) - y₀ := by
    rw [htR_eq, ht01_eq, hAm_val, hAy_val]; ring
  have ht01_lt_tR : t01 < tR := by linarith [(abs_le.mp hAFP_lip_diff).1, hy₀_10]
  have htR_sub_t01 : tR - t01 < 1 := by linarith [(abs_le.mp hAFP_lip_diff).2, hy₀_10, hε_half]
  have ht02_eq : t02 = t01 + 2 + (1 / 4) * A (t01 - 1 / 2) := by
    dsimp [t02, t01]; rw [firingSeq_succ]
  have ht01_ge : 2 ≤ t01 := by
    rw [ht01_eq]; linarith [hA_nn (y₀ - 1 / 2) ⟨by linarith, by linarith⟩]
  have hAt01_nn : 0 ≤ A (t01 - 1 / 2) := htraj.A_nonneg (t01 - 1 / 2) (by linarith)
  have htR_le_t02 : tR ≤ t02 := by rw [ht02_eq]; linarith
  rw [returnMapClusterIter_succ, returnMapClusterIter_zero]
  dsimp only; rw [returnMapClusterY_apply, returnMapTrajX_def]
  rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hrep0]
  change (2 : ℝ) / 2 < x tR 0
  dsimp [x]; rw [htraj.x_between_firings 0 1 tR ht01_lt_tR htR_le_t02]
  change (2 : ℝ) / 2 < t02 - tR; rw [ht02_eq]; linarith

/-- **Sharpness counterexample (`K = 1`)**: dropping the `β * A_max`-Lipschitz assumption on
`A_init` breaks `STABCRIT` / Definition 4.1(ii), even when `(yFP, AFP)` is a `K = 1` fixed point
satisfying `(CONDORDER)`, `condSync`, `0 < τ < R`, `τ - β * AFP (-τ) < 0`, and exponential
stability in the `K = 1` subspace, and even when `A_init ∈ C^∞(ℝ)` takes values in `[0, A_max]`
on `[-τ, 0]`. -/
theorem counterexample_stabcrit_nonlipschitz_init :
    let N : ℕ := 2
    let K : ℕ := 1
    let R : ℝ := 2
    let β : ℝ := 1
    let ν : ℝ := 1 / 4
    let τ : ℝ := 1 / 2
    let c : ClusterDist N K := ⟨fun _ ↦ 2, fun _ ↦ by decide, by simp [N]⟩
    let yFP : Fin K → ℝ := 0
    let AFP : ℝ → ℝ := bwdLinearProfile β (0 : Fin 1 → ℝ) (syncAFP R β ν τ)
    condOrder R β ν ∧ condSync R β ν τ ∧ 0 < τ ∧ τ < R ∧
      IsPartSyncFixedPoint R β ν τ (by decide : 0 < K) c yFP AFP ∧
      τ - β * AFP (-τ) < 0 ∧
      IsOneStepStableInSubspace R β ν τ (by decide : 0 < K) c yFP AFP ∧
      IsExpStableInSubspace R β ν τ (by decide : 0 < K) c yFP AFP ∧
      ∀ (ε₀ C₁ C₂ : ℝ), 0 < ε₀ → 0 < C₁ → 0 < C₂ → ∀ γ ∈ Ioo (0 : ℝ) 1,
        ∃ ε ∈ Ioo 0 ε₀, ∃ (K' : ℕ) (c' : ClusterDist N K') (hsm : IsSmearing c c'),
          ∃ (y : Fin K' → ℝ) (A_init : ℝ → ℝ),
            y ⟨K' - 1, Nat.sub_lt (lt_trans (by decide : 0 < K) hsm.lt) Nat.one_pos⟩ = 0 ∧
            (∀ k, 0 ≤ y k) ∧
            ContDiff ℝ ⊤ A_init ∧
            (∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν)) ∧
            max (max
                  (prefixSupNorm (K - 1) (Nat.sub_le K 1)
                    (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k))
                  (C₁ * Finset.univ.sup'
                    ⟨⟨0, Nat.sub_pos_of_lt hsm.lt⟩, Finset.mem_univ _⟩
                    (fun j : Fin (K' - K) ↦ y ⟨K - 1 + j.1, by omega⟩)))
                (supNormShiftDiff A_init 0 AFP 0 τ) ≤ ε ∧
            R / 2 < (returnMapClusterIter c' R β ν τ 1 (y, A_init)).1
                ⟨0, lt_trans (by decide : 0 < K) hsm.lt⟩ ∧
            C₂ * γ ^ 1 * ε <
              C₁ * (returnMapClusterIter c' R β ν τ 1 (y, A_init)).1
                ⟨0, lt_trans (by decide : 0 < K) hsm.lt⟩ := by
  intro N K R β ν τ c yFP AFP
  obtain ⟨hcondO, hcondS, _, _, _⟩ := counterexample_syncAFP_bounds
  obtain ⟨_, hAFP_pos, hAFP_lt, _, hneg⟩ := counterexample_AFP_props
  have hFP := counterexample_isFP c; have h1step := counterexample_isOneStepStable c
  have hexp := h1step.to_isExpStableInSubspace (by norm_num) (by norm_num) (by norm_num)
    hcondO (by norm_num) (by norm_num) hFP
  refine ⟨hcondO, hcondS, by norm_num, by norm_num, hFP, hneg, h1step, hexp, ?_⟩
  intro ε₀ C₁ C₂ hε₀ hC₁ hC₂ γ hγ
  obtain ⟨s_min, hs_min_mem, hs_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-τ) ≤ 0)) hFP.A_lip.continuousOn
  obtain ⟨s_max, hs_max_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-τ) ≤ 0)) hFP.A_lip.continuousOn
  let δ_box : ℝ := min (AFP s_min) (aMax R β ν - AFP s_max)
  have hδ_box : 0 < δ_box :=
    lt_min (hAFP_pos s_min hs_min_mem) (sub_pos.mpr (hAFP_lt s_max hs_max_mem))
  let ε : ℝ := min (ε₀ / 2) (min (2 * δ_box) (min (1 / 2) ((C₁ * (R / 2)) / (2 * C₂ * γ))))
  have hε_pos : 0 < ε := by
    have : 0 < (C₁ * (R / 2)) / (2 * C₂ * γ) := by dsimp [R]; have := hγ.1; positivity
    positivity
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  have hε_box : ε ≤ 2 * δ_box := (min_le_right _ _).trans (min_le_left _ _)
  have hε_half : ε ≤ 1 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_viol : ε ≤ (C₁ * (R / 2)) / (2 * C₂ * γ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let y₀ : ℝ := min (ε / (2 * C₁)) (min (1 / 4) (ε / 10))
  have hy₀_pos : 0 < y₀ := by positivity
  have hy₀_C₁ : C₁ * y₀ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hC₁.le).trans_eq (by field_simp [hC₁.ne'])
  let c' : ClusterDist 2 2 := ⟨fun _ ↦ 1, fun _ ↦ Nat.one_pos, by simp⟩
  have hsm : IsSmearing c c' := by rw [isSmearing_def]; exact ⟨by decide, fun k _ hk ↦ by omega⟩
  let y : Fin 2 → ℝ := fun k ↦ if k.1 = 0 then y₀ else 0
  let φ : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹; let h : ℝ := y₀ / 10
  let A_init : ℝ → ℝ := fun s ↦
    (1 - s + (syncAFP R β ν τ - 1) * Real.exp (-s)) +
      (ε / 2) * (φ ((s + τ) / h) - φ ((s + τ - y₀) / h))
  obtain ⟨hA_diff_bd, hA_contDiff, hAm_val, hAy_val⟩ := counterexample_bump_props hε_pos hy₀_pos
  have hA_box : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν) := fun s hs ↦ by
    have ha := abs_le.mp (hA_diff_bd s); have h1 := hs_min hs; have h2 := hs_max hs
    have hdb1 : δ_box ≤ AFP s_min := min_le_left _ _
    have hdb2 : δ_box ≤ aMax R β ν - AFP s_max := min_le_right _ _
    dsimp [A_init, φ, h, R, β, ν, τ, AFP] at ha h1 h2 hdb1 hdb2 ⊢
    exact ⟨by linarith, by linarith⟩
  have hshift_le : supNormShiftDiff A_init 0 AFP 0 τ ≤ ε := by
    have hsub : ContinuousOn (fun s ↦ A_init s - AFP s) (Icc (-τ) 0) :=
      hA_contDiff.continuous.continuousOn.sub hFP.A_lip.continuousOn
    have hcont : ContinuousOn (fun s ↦ A_init (0 + s) - AFP (0 + s)) (Icc (-τ) 0) := by
      simpa only [zero_add] using hsub
    exact (supNormShiftDiff_le_iff (by norm_num) hcont).mpr fun s _ ↦
      by rw [zero_add]; exact (hA_diff_bd s).trans (by linarith)
  have hnorm_le : max (max
        (prefixSupNorm (K - 1) (Nat.sub_le K 1)
          (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k))
        (C₁ * Finset.univ.sup' ⟨⟨0, Nat.sub_pos_of_lt hsm.lt⟩, Finset.mem_univ _⟩
          (fun j : Fin (2 - K) ↦ y ⟨K - 1 + j.1, by omega⟩)))
      (supNormShiftDiff A_init 0 AFP 0 τ) ≤ ε := by
    have hsup : Finset.univ.sup' ⟨⟨0, Nat.sub_pos_of_lt hsm.lt⟩, Finset.mem_univ _⟩
        (fun j : Fin (2 - K) ↦ y ⟨K - 1 + j.1, by omega⟩) = y₀ := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · dsimp [y, K]; split_ifs <;> linarith [hy₀_pos]
      · calc y₀ = y ⟨K - 1 + (⟨0, by omega⟩ : Fin (2 - K)).1, by omega⟩ := by simp [y, K]
          _ ≤ _ := Finset.le_sup' (fun j : Fin (2 - K) ↦ y ⟨K - 1 + j.1, by omega⟩)
              (Finset.mem_univ ⟨0, by omega⟩)
    have hp0 : prefixSupNorm (K - 1) (Nat.sub_le K 1)
        (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k) = 0 := prefixSupNorm_zero _ _
    rw [hp0, hsup]; exact max_le (max_le hε_pos.le (by linarith)) hshift_le
  have hy_nn : ∀ k, 0 ≤ y k := fun k ↦ by dsimp [y]; split_ifs <;> linarith
  have hA_nn : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s := fun s hs ↦ (hA_box s hs).1
  have hx_tR := counterexample_return_lb hε_half hy₀_pos
    ((min_le_right _ _).trans (min_le_right _ _)) hA_nn hAm_val hAy_val
  refine ⟨ε, ⟨hε_pos, hε_lt⟩, 2, c', hsm, y, A_init,
    by simp [y], hy_nn, hA_contDiff, hA_box, hnorm_le, hx_tR, ?_⟩
  have h_prod : C₂ * γ * ε ≤ C₁ * (R / 2) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hε_viol (mul_pos hC₂ hγ.1).le
    have heq : C₂ * γ * ((C₁ * (R / 2)) / (2 * C₂ * γ)) = C₁ * (R / 2) / 2 := by
      have hγ_ne : γ ≠ 0 := hγ.1.ne'; field_simp [hC₂.ne', hγ_ne]
    linarith
  have h1' : C₂ * γ ^ 1 * ε < C₁ * (R / 2) := by
    rw [pow_one]; linarith [mul_pos hC₁ (by dsimp [R]; norm_num : 0 < R / 2)]
  exact h1'.trans (mul_lt_mul_of_pos_left hx_tR hC₁)

end Papers.arxiv_2405_07752
