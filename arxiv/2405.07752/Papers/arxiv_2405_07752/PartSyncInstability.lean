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

public import Papers.arxiv_2405_07752.PartSyncStability

/-!
# Instability Criterion for Partially Synchronized Orbits at Zero Delay (Section 4.4)

This module formalizes Lemma 4.3 (`INSTABCRIT`) of Bastien Fernandez and Matteo Tanzi,
*Feedback-delay dependence of the stability of cluster periodic orbits in populations of
degrade-and-fire oscillators with common activator* (`arXiv:2405.07752v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2405_07752.lemma_instabcrit_lyapunov`: quantitative Lyapunov instability at
  `τ = 0` under `Ȧ^{FP}(0^+) > (R + ν A^{FP}) / N`.
* `Papers.arxiv_2405_07752.lemma_instabcrit`: Lemma 4.3 (`INSTABCRIT`), showing negation of
  `IsExpStableSmearing` at `τ = 0`.

## Source correspondence

* Section 4.4 (`INSTABCRIT`, lines 580–628): `lemma_instabcrit_lyapunov`, `lemma_instabcrit`.
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral Topology
open scoped NNReal

/-! ### 3. Lemma 4.3 (`INSTABCRIT`): Instability Criterion for `τ = 0` -/

private def instabSmearing {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    (hc_last : 2 ≤ c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩) : ClusterDist N (K + 1) where
  sizes j :=
    if hj : j.1 < K - 1 then c.sizes ⟨j.1, lt_of_lt_of_le hj (Nat.sub_le K 1)⟩
    else if j.1 = K - 1 then 1
    else c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1
  pos j := by split_ifs <;> first | exact c.pos _ | exact Nat.one_pos | omega
  sum_eq := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (if h : (Fin.last K).1 < K - 1 then c.sizes ⟨(Fin.last K).1, by omega⟩
        else if (Fin.last K).1 = K - 1 then 1
        else c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1) =
        c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 := by
      have h1 : ¬ K < K - 1 := by omega
      have h2 : K ≠ K - 1 := by omega
      simp [h1, h2]
    rw [hlast]
    have hsum : ∑ j : Fin K,
        ((if hj : j.1 < K - 1 then c.sizes ⟨j.1, lt_of_lt_of_le hj (Nat.sub_le K 1)⟩
          else if j.1 = K - 1 then 1
          else c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1) +
        if j.1 = K - 1 then c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 else 0) =
        ∑ j : Fin K, c.sizes j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : j.1 < K - 1
      · simp [h1, show j.1 ≠ K - 1 by omega]
      · have h2 : j.1 = K - 1 := by omega
        have hkj : (⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : Fin K) = j := Fin.ext h2.symm
        have hp := c.pos j
        simp [h2, hkj]; omega
    have hs2 : ∑ j : Fin K,
        (if j.1 = K - 1 then c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 else 0) =
        c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 := by
      rw [show (fun j : Fin K ↦
          if j.1 = K - 1 then c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 else 0) =
        fun j ↦ if j = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ then
          c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 else 0 from
        funext fun j ↦ by simp [Fin.ext_iff]]
      simp
    rw [Finset.sum_add_distrib, hs2, c.sum_eq] at hsum; exact hsum

private theorem instab_step_tau_zero {R β ν : ℝ} {N K : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} (hc_last : 2 ≤ c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩)
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    {yFP : Fin K → ℝ} {AFP : ℝ → ℝ}
    (hFP : IsPartSyncFixedPoint R β ν 0 hK c yFP AFP)
    {α r₀ : ℝ}
    (hα_def : α = meanConc (clusterExpand c
        (fun k ↦ if k.1 = K - 1 then R + ν * AFP 0 else yFP k)) -
      β * AFP 0 - (R + ν * AFP 0) / (N : ℝ))
    (hr₀_pos : 0 < r₀) (hr₀_A0 : r₀ ≤ AFP 0) (hr₀_Amax : r₀ ≤ aMax R β ν - AFP 0)
    (hr₀_y : r₀ ≤ R + ν * aMax R β ν - yFP ⟨0, hK⟩) (hr₀_R : r₀ ≤ R)
    (hr₀_T : (1 + ν) * r₀ < returnTime R ν 0 AFP - yFP ⟨0, hK⟩)
    (hr₀_gap : ∀ k : Fin K, k.1 < K - 1 → 2 * r₀ ≤ yFP k)
    (hr₀_alpha : ((1 + ν + β) + (1 + β ^ 2 * aMax R β ν)) * r₀ ≤ α / 2)
    {y : Fin (K + 1) → ℝ} {A_init : ℝ → ℝ}
    (hlast : y ⟨K, Nat.lt_succ_self K⟩ = 0)
    (hy_nn : ∀ k, 0 ≤ y k) (hz_pos : 0 < y ⟨K - 1, by omega⟩)
    (hz_lt : y ⟨K - 1, by omega⟩ < r₀)
    (hpre_lt : prefixSupNorm (K - 1) (Nat.sub_le K 1)
      (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans (Nat.lt_succ_self K)⟩ - yFP k) < r₀)
    (hA_lt : |A_init 0 - AFP 0| < r₀) :
    let c' := instabSmearing hK c hc_last
    let y' := returnMapClusterY c' R β ν 0 y A_init
    let A' := returnMapClusterA c' R β ν 0 y A_init
    y' ⟨K, Nat.lt_succ_self K⟩ = 0 ∧ (∀ k, 0 ≤ y' k) ∧ 0 ≤ A' 0 ∧
      (1 + ν * α / 2) * y ⟨K - 1, by omega⟩ ≤ y' ⟨K - 1, by omega⟩ := by
  intro c' y' A'
  have hN := c.N_pos hK; have hνβ := condOrder_lt_beta hR hβ hcond; have ha_pos := aMax_pos hR hνβ
  have hA0_mem : A_init 0 ∈ Icc 0 (aMax R β ν) := by
    rw [abs_lt] at hA_lt; exact ⟨by linarith, by linarith⟩
  have hA_Q : ∀ s ∈ Icc (-(0 : ℝ)) 0, A_init s ∈ Icc 0 (aMax R β ν) := fun s hs ↦ by
    obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1); exact hA0_mem
  have hy_ub : ∀ j : Fin (K + 1), y j ≤ yFP ⟨0, hK⟩ + r₀ := fun j ↦ by
    by_cases h1 : j.1 < K - 1
    · have ha := abs_le_prefixSupNorm (Nat.sub_le K 1)
        (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans (Nat.lt_succ_self K)⟩ - yFP k) ⟨j.1, h1⟩
      simp only [Fin.castLE_mk] at ha
      have hfp := hFP.strictAnti.antitone
        (show (⟨0, hK⟩ : Fin K) ≤ ⟨j.1, by omega⟩ from Nat.zero_le _)
      linarith [(le_abs_self _).trans (ha.trans hpre_lt.le)]
    · by_cases h2 : j.1 = K - 1
      · rw [show j = ⟨K - 1, by omega⟩ from Fin.ext h2]; linarith [hFP.y_nonneg ⟨0, hK⟩]
      · rw [show j = ⟨K, Nat.lt_succ_self K⟩ from Fin.ext (by dsimp; omega), hlast]
        linarith [hFP.y_nonneg ⟨0, hK⟩]
  have hy_Q : ∀ j : Fin (K + 1), y j ∈ Icc 0 (R + ν * aMax R β ν) :=
    fun j ↦ ⟨hy_nn j, by linarith [hy_ub j]⟩
  have hmax_lt : maxConc hN (clusterExpand c' y) < R + ν * A_init (-0) := by
    rw [maxConc_clusterExpand (Nat.succ_pos K), neg_zero]
    have hm_le : maxConc (Nat.succ_pos K) y ≤ yFP ⟨0, hK⟩ + r₀ := (maxConc_le_iff _).mpr hy_ub
    have hA_ge : AFP 0 - r₀ ≤ A_init 0 := by rw [abs_lt] at hA_lt; linarith
    rw [returnTime_def, neg_zero] at hr₀_T
    nlinarith [mul_le_mul_of_nonneg_left hA_ge hν.le]
  let x := dfTrajX R β ν 0 (clusterExpand c' y) A_init
  let A := dfTrajA R β ν 0 (clusterExpand c' y) A_init
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le le_rfl
    (clusterExpand_nonneg (c := c') hy_nn) (fun s hs ↦ (hA_Q s hs).1)
  have hLip0 : LipschitzOnWith ⟨β * aMax R β ν, mul_nonneg hβ.le ha_pos.le⟩
      A_init (Icc (-(0 : ℝ)) 0) := lipschitzOnWith_singleton_zero _ _
  have hord := firingMap_order_preserved hN hR hν hνβ hcond le_rfl htraj
    (clusterExpand_mem_Icc hy_Q) hA_Q hLip0
    (by rw [clusterExpand_last (Nat.succ_pos K) hN]; simpa using hlast) hmax_lt
  have htR_nn := (returnTime_pos hR hν.le (by rw [neg_zero]; exact hA0_mem.1)).le
  refine ⟨?_, fun k ↦ ?_, ?_, ?_⟩
  · dsimp only [y']; rw [returnMapClusterY_apply, returnMapTrajX_def, returnTime_def]
    exact (hord.2.2.2.2.1 (clusterRep c' ⟨K, Nat.lt_succ_self K⟩)).mpr
      (by simpa [clusterExpand_clusterRep] using hlast)
  · dsimp only [y']; rw [returnMapClusterY_apply, returnMapTrajX_def]
    exact htraj.x_nonneg _ htR_nn _
  · dsimp only [A']; rw [returnMapClusterA_apply]; exact htraj.A_nonneg _ (by linarith)
  · let z := y ⟨K - 1, by omega⟩
    let y_plus : Fin (K + 1) → ℝ := fun j ↦ if j.1 = K then R + ν * A_init 0 else y j
    let m_plus := meanConc (clusterExpand c' y_plus)
    have hA0_eq : A 0 = A_init 0 := htraj.init_A 0 ⟨by norm_num, le_rfl⟩
    have hx_seg : ∀ s ∈ Ioc 0 z, ∀ i : Fin N,
        x s i = clusterExpand c' y_plus i - s := fun s hs i ↦ by
      rw [clusterExpand_apply]; dsimp [y_plus]
      let j := clusterAssign c' i
      by_cases h1 : j.1 < K - 1
      · have hne : j.1 ≠ K := by omega
        have hgt : z < y j := by
          have ha := abs_le_prefixSupNorm (Nat.sub_le K 1)
            (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans (Nat.lt_succ_self K)⟩ - yFP k) ⟨j.1, h1⟩
          simp only [Fin.castLE_mk] at ha
          have hg := hr₀_gap ⟨j.1, by omega⟩ h1
          have hlo : yFP ⟨j.1, by omega⟩ - r₀ ≤ y j := by
            rw [abs_sub_comm] at ha; linarith [(le_abs_self _).trans (ha.trans hpre_lt.le)]
          linarith
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        dsimp only [x]; rw [← clusterExpand_apply (c := c') (y := y)]
        exact htraj.x_before_first i s hs.1.le
          (by rw [clusterExpand_apply]; exact hs.2.trans hgt.le)
      · by_cases h2 : j.1 = K - 1
        · have hne : j.1 ≠ K := by omega
          have hj_eq : j = ⟨K - 1, by omega⟩ := Fin.ext h2
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          dsimp only [x]; rw [← clusterExpand_apply (c := c') (y := y)]
          exact htraj.x_before_first i s hs.1.le
            (by rw [clusterExpand_apply]; change s ≤ y j; rw [hj_eq]; exact hs.2)
        · have hjK : j.1 = K := by omega
          have hj_eq : j = ⟨K, Nat.lt_succ_self K⟩ := Fin.ext hjK
          have hxi0 : clusterExpand c' y i = 0 := by
            rw [clusterExpand_apply]; change y j = 0; rw [hj_eq]; exact hlast
          have hF0 : firingSeq R ν 0 (clusterExpand c' y i)
              (dfTrajA R β ν 0 (clusterExpand c' y) A_init) 0 = 0 := by
            rw [firingSeq_zero, hxi0]
          have hF1 : firingSeq R ν 0 (clusterExpand c' y i)
              (dfTrajA R β ν 0 (clusterExpand c' y) A_init) 1 = R + ν * A_init 0 := by
            rw [firingSeq_succ, hF0, zero_add, sub_zero,
              show dfTrajA R β ν 0 (clusterExpand c' y) A_init 0 = A_init 0 from hA0_eq]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hjK h]
          dsimp only [x]
          have hxb := htraj.x_between_firings i 0 s (by rw [hF0]; exact hs.1)
            (by rw [hF1]; linarith [hs.2, hz_lt, hr₀_R, mul_nonneg hν.le hA0_mem.1])
          rwa [hF1] at hxb
    have hmean_eq : ∀ s ∈ Ioc 0 z, meanConc (x s) = m_plus - s := fun s hs ↦ by
      rw [meanConc_def, show ∑ i : Fin N, x s i = (∑ i : Fin N, clusterExpand c' y_plus i) -
          (N : ℝ) * s by
        simp_rw [hx_seg s hs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]]
      dsimp [m_plus]; rw [meanConc_def]; field_simp [Nat.cast_ne_zero.mpr hN.ne']
    have hA_phi : ∀ u ∈ Icc 0 z, A u = phiFlow β (fun s ↦ m_plus - s) u (A_init 0) := fun u hu ↦ by
      dsimp only [A]
      rw [htraj.evol_A u hu.1,
        show dfTrajA R β ν 0 (clusterExpand c' y) A_init 0 = A_init 0 from hA0_eq,
        phiFlow_def, phiFlow_def]; congr 2
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le hu.1] at hs; rw [hmean_eq s ⟨hs.1, hs.2.trans hu.2⟩]
    let F : ℝ → ℝ := fun u ↦ phiFlow β (fun s ↦ m_plus - s) u (A_init 0)
    have hF_deriv : ∀ u : ℝ, HasDerivAt F ((m_plus - u) - β * F u) u := fun u ↦ by
      have hint : IntervalIntegrable (fun s ↦ Real.exp (β * s) * (m_plus - s)) volume 0 u :=
        (by fun_prop : Continuous fun s ↦ Real.exp (β * s) * (m_plus - s)).intervalIntegrable 0 u
      exact hasDerivAt_phiFlow_of_continuousOn hint isOpen_univ (mem_univ u)
        (continuous_const.sub continuous_id).continuousOn
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope F
      (fun u ↦ (m_plus - u) - β * F u) hz_pos
      (fun u _ ↦ (hF_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hF_deriv u)
    have hAz_sub : A z - A_init 0 = z * ((m_plus - ξ) - β * A ξ) := by
      have hFz : F z = A z := (hA_phi z ⟨hz_pos.le, le_rfl⟩).symm
      have hF0 : F 0 = A_init 0 := phiFlow_zero β _ _
      have hFξ : F ξ = A ξ := (hA_phi ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩).symm
      rw [hFz, hF0, hFξ, sub_zero, eq_div_iff hz_pos.ne'] at hξ_eq; linarith
    obtain ⟨hQx, hQA⟩ := isDFTrajectory_mem_box hN hR hν hνβ le_rfl htraj
      (clusterExpand_mem_Icc hy_Q) hA_Q
    have hA_lip_z := isDFTrajectory_A_lipschitzOnWith_nonneg hN hR hν hνβ htraj hQx
      (fun s hs ↦ hQA s (by linarith)) hz_pos.le
    have hdl := hA_lip_z.dist_le_mul ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩ 0 ⟨le_rfl, hz_pos.le⟩
    change |A ξ - A 0| ≤ (β * aMax R β ν) * |ξ - 0| at hdl
    rw [hA0_eq, sub_zero, show |ξ| = ξ from abs_of_pos hξ_mem.1] at hdl
    have hm_lb : meanConc (clusterExpand c (fun k ↦ if k.1 = K - 1 then R + ν * AFP 0 else yFP k)) -
        (R + ν * AFP 0) / (N : ℝ) - (1 + ν) * r₀ ≤ m_plus := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      dsimp [m_plus]; rw [meanConc_clusterExpand, meanConc_clusterExpand]
      rw [Fin.sum_univ_castSucc]
      have hc'_last : c'.sizes (Fin.last K) = c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 := by
        dsimp [c', instabSmearing]
        have h1 : ¬ K < K - 1 := by omega
        have h2 : K ≠ K - 1 := by omega
        simp [h1, h2]
      have hy_last_p : y_plus (Fin.last K) = R + ν * A_init 0 := by simp [y_plus]
      rw [hc'_last, hy_last_p]
      have hdiff_sum :
          (∑ j : Fin K, (c'.sizes j.castSucc : ℝ) * y_plus j.castSucc) +
            ((c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 : ℕ) : ℝ) * (R + ν * A_init 0) -
          ∑ j : Fin K, (c.sizes j : ℝ) * (if j.1 = K - 1 then R + ν * AFP 0 else yFP j) =
          (∑ j : Fin K, if j.1 < K - 1 then (c.sizes j : ℝ) * (y j.castSucc - yFP j) else 0) +
            z - (R + ν * AFP 0) +
            ((c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 : ℕ) : ℝ) * ν *
              (A_init 0 - AFP 0) := by
        have hsplit : ∑ j : Fin K,
            ((c'.sizes j.castSucc : ℝ) * y_plus j.castSucc -
              (c.sizes j : ℝ) * (if j.1 = K - 1 then R + ν * AFP 0 else yFP j)) =
            (∑ j : Fin K, if j.1 < K - 1 then (c.sizes j : ℝ) * (y j.castSucc - yFP j) else 0) +
              (z - (c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) * (R + ν * AFP 0)) := by
          have hterm : ∀ j : Fin K,
              (c'.sizes j.castSucc : ℝ) * y_plus j.castSucc -
                (c.sizes j : ℝ) * (if j.1 = K - 1 then R + ν * AFP 0 else yFP j) =
              (if j.1 < K - 1 then (c.sizes j : ℝ) * (y j.castSucc - yFP j) else 0) +
              (if j = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ then
                z - (c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) * (R + ν * AFP 0) else 0) := by
            intro j; by_cases h1 : j.1 < K - 1
            · have hne1 : j.1 ≠ K - 1 := by omega
              have hne2 : j ≠ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ :=
                fun h ↦ hne1 (congrArg Fin.val h)
              have hneK : j.1 ≠ K := by omega
              have hcs : c'.sizes j.castSucc = c.sizes j := by
                dsimp [c', instabSmearing]; simp [h1]
              rw [hcs, ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
                ite_eq_right_iff.mpr fun h ↦ absurd h hne2,
                ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
              dsimp [y_plus]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneK]; ring
            · have h2 : j.1 = K - 1 := by omega
              have heq : j = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ := Fin.ext h2
              have hneK : j.1 ≠ K := by omega
              have hcs : c'.sizes j.castSucc = 1 := by
                dsimp [c', instabSmearing]; simp [h2]
              have hyj : y j.castSucc = z := congrArg y (Fin.ext (by simp [h2]))
              rw [hcs, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
                ite_eq_left_iff.mpr fun h ↦ absurd heq h,
                ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
              dsimp [y_plus]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneK, hyj, heq]; simp
          rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        rw [Finset.sum_sub_distrib] at hsplit
        have hcast : ((c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 : ℕ) : ℝ) =
            (c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast] at *; linarith
      have hsum_lb : -(N : ℝ) * r₀ ≤
          ∑ j : Fin K, if j.1 < K - 1 then (c.sizes j : ℝ) * (y j.castSucc - yFP j) else 0 := by
        have h1 : ∑ j : Fin K, (-(c.sizes j : ℝ) * r₀) ≤
            ∑ j : Fin K, if j.1 < K - 1 then (c.sizes j : ℝ) * (y j.castSucc - yFP j) else 0 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs with h1
          · have ha := abs_le_prefixSupNorm (Nat.sub_le K 1)
              (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans (Nat.lt_succ_self K)⟩ - yFP k) ⟨j.1, h1⟩
            simp only [Fin.castLE_mk] at ha
            have ha' : -r₀ ≤ y ⟨j.1, by omega⟩ - yFP ⟨j.1, j.isLt⟩ := by
              rw [abs_le] at ha; linarith [ha.1, hpre_lt]
            change -r₀ ≤ y j.castSucc - yFP j at ha'
            calc -(c.sizes j : ℝ) * r₀ = (c.sizes j : ℝ) * (-r₀) := by ring
              _ ≤ (c.sizes j : ℝ) * (y j.castSucc - yFP j) :=
                  mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg _)
          · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hr₀_pos.le
        have h2 : ∑ j : Fin K, (-(c.sizes j : ℝ) * r₀) = -(N : ℝ) * r₀ := by
          have hsumN : ∑ j : Fin K, (c.sizes j : ℝ) = (N : ℝ) := by exact_mod_cast c.sum_eq
          rw [← Finset.sum_mul, Finset.sum_neg_distrib, hsumN]
        linarith
      have hA_term : -(N : ℝ) * (ν * r₀) ≤
          ((c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 : ℕ) : ℝ) * ν * (A_init 0 - AFP 0) := by
        let m_sz := ((c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 : ℕ) : ℝ)
        have hleN : m_sz ≤ N := by
          dsimp [m_sz]; exact_mod_cast (Nat.sub_le _ 1).trans (c.sizes_le_N _)
        have hm_nn : 0 ≤ m_sz := Nat.cast_nonneg _
        have hge : -r₀ ≤ A_init 0 - AFP 0 := (abs_lt.mp hA_lt).1.le
        calc -(N : ℝ) * (ν * r₀)
            = (N : ℝ) * ν * (-r₀) := by ring
          _ ≤ m_sz * ν * (-r₀) :=
              mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right hleN hν.le)
                (neg_nonpos.mpr hr₀_pos.le)
          _ ≤ m_sz * ν * (A_init 0 - AFP 0) :=
              mul_le_mul_of_nonneg_left hge (mul_nonneg hm_nn hν.le)
      have hnum_lb : -(R + ν * AFP 0) - (N : ℝ) * ((1 + ν) * r₀) ≤
          ((∑ j : Fin K, (c'.sizes j.castSucc : ℝ) * y_plus j.castSucc) +
            ((c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 : ℕ) : ℝ) * (R + ν * A_init 0)) -
          ∑ j : Fin K, (c.sizes j : ℝ) * (if j.1 = K - 1 then R + ν * AFP 0 else yFP j) := by
        linarith [hdiff_sum, hsum_lb, hA_term, hz_pos]
      have hdiv := div_le_div_of_nonneg_right hnum_lb hN_pos.le
      rw [sub_div, neg_div, sub_div, mul_div_cancel_left₀ _ hN_pos.ne'] at hdiv
      linarith
    have hslope_ge : α / 2 ≤ (m_plus - ξ) - β * A ξ := by
      have hA0_ub : A_init 0 - AFP 0 ≤ r₀ := (abs_lt.mp hA_lt).2.le
      have hAξ_ub : A ξ - A_init 0 ≤ (β * aMax R β ν) * r₀ :=
        ((le_abs_self _).trans hdl).trans
          (mul_le_mul_of_nonneg_left (hξ_mem.2.trans hz_lt).le (mul_nonneg hβ.le ha_pos.le))
      have h1 : β * (A_init 0 - AFP 0) ≤ β * r₀ := mul_le_mul_of_nonneg_left hA0_ub hβ.le
      have h2 : β * (A ξ - A_init 0) ≤ β ^ 2 * aMax R β ν * r₀ :=
        (mul_le_mul_of_nonneg_left hAξ_ub hβ.le).trans_eq (by ring)
      have hξ_le : ξ ≤ r₀ := (hξ_mem.2.trans hz_lt).le
      linarith [hα_def, hm_lb, h1, h2, hξ_le, hr₀_alpha]
    have hform := hord.2.1 (clusterRep c' ⟨K - 1, by omega⟩)
    rw [clusterExpand_clusterRep, ← returnTime_def, ← returnMapTrajX_def,
      ← returnMapClusterY_apply, sub_zero, neg_zero] at hform
    change (1 + ν * α / 2) * z ≤ returnMapClusterY c' R β ν 0 y A_init ⟨K - 1, by omega⟩
    rw [hform]
    change (1 + ν * α / 2) * z ≤ z + ν * (A z - A_init 0)
    rw [hAz_sub]
    have hmul := mul_le_mul_of_nonneg_left hslope_ge (mul_nonneg hν.le hz_pos.le)
    calc (1 + ν * α / 2) * z
        = z + ν * z * (α / 2) := by ring
      _ ≤ z + ν * z * ((m_plus - ξ) - β * A ξ) := by linarith
      _ = z + ν * (z * ((m_plus - ξ) - β * A ξ)) := by ring

/-- **Lemma 4.3 (`INSTABCRIT`), Lyapunov instability form**: at `τ = 0`, if
`Ȧ^{FP}(0^+) > (R + ν A^{FP}) / N` and cluster `K - 1` has size `≥ 2`, then there exist a
`(K + 1)`-cluster smearing `c'` (with `c'.sizes (K - 1) = 1` and `c'.sizes K = c.sizes (K - 1) - 1`)
and radius `r₀ > 0` such that arbitrarily small perturbations of cluster `K - 1` escape to
distance `≥ r₀` in finitely many return-map iterates. -/
theorem lemma_instabcrit_lyapunov {R β ν : ℝ} {N K : ℕ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    (hK : 0 < K) (_hKN : K < N) (c : ClusterDist N K)
    (hc_last : 2 ≤ c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩)
    (yFP : Fin K → ℝ) (AFP : ℝ → ℝ)
    (hFP : IsPartSyncFixedPoint R β ν 0 hK c yFP AFP)
    (hderiv : (R + ν * AFP 0) / (N : ℝ) <
      meanConc (clusterExpand c (fun k ↦ if k.1 = K - 1 then R + ν * AFP 0 else yFP k)) -
        β * AFP 0) :
    ∃ (c' : ClusterDist N (K + 1)) (hsm : IsSmearing c c') (r₀ : ℝ),
      c'.sizes ⟨K - 1, by omega⟩ = 1 ∧
      c'.sizes ⟨K, Nat.lt_succ_self K⟩ = c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 ∧
      0 < r₀ ∧
      ∀ δ > 0, ∃ (y : Fin (K + 1) → ℝ) (A_init : ℝ → ℝ) (n : ℕ),
        y ⟨K, Nat.lt_succ_self K⟩ = 0 ∧ (∀ k, 0 ≤ y k) ∧
        (∀ s ∈ Icc (-(0 : ℝ)) 0, 0 ≤ A_init s) ∧
        LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A_init (Icc (-(0 : ℝ)) 0) ∧
        max (max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
              (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k))
            (y ⟨K - 1, by omega⟩))
          (supNormShiftDiff A_init 0 AFP 0 0) ≤ δ ∧
        let yn := (returnMapClusterIter c' R β ν 0 n (y, A_init)).1
        let An := (returnMapClusterIter c' R β ν 0 n (y, A_init)).2
        r₀ ≤ max (max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
              (fun k : Fin K ↦ yn ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k))
            (yn ⟨K - 1, by omega⟩))
          (supNormShiftDiff An 0 AFP 0 0) := by
  have hνβ := condOrder_lt_beta hR hβ hcond; have ha_pos := aMax_pos hR hνβ
  let c' := instabSmearing hK c hc_last
  have hsm : IsSmearing c c' := (isSmearing_def c c').mpr ⟨Nat.lt_succ_self K, fun k _ hk ↦ by
    dsimp [c', instabSmearing]; simp [hk]⟩
  have hc'_1 : c'.sizes ⟨K - 1, by omega⟩ = 1 := by
    dsimp [c', instabSmearing]; simp
  have hc'_2 : c'.sizes ⟨K, Nat.lt_succ_self K⟩ =
      c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 := by
    dsimp [c', instabSmearing]
    have h1 : ¬ K < K - 1 := by omega
    have h2 : K ≠ K - 1 := by omega
    simp [h1, h2]
  let α := meanConc (clusterExpand c (fun k ↦ if k.1 = K - 1 then R + ν * AFP 0 else yFP k)) -
    β * AFP 0 - (R + ν * AFP 0) / (N : ℝ)
  have hα : 0 < α := by dsimp [α]; linarith
  have hA0_pos : 0 < AFP 0 := hFP.A_pos hR hβ hν hνβ le_rfl hR 0 ⟨by norm_num, le_rfl⟩
  have hA0_lt : AFP 0 < aMax R β ν := hFP.A_lt_aMax hR hβ hν hνβ le_rfl hR 0 ⟨by norm_num, le_rfl⟩
  have hδ_y : 0 < R + ν * aMax R β ν - yFP ⟨0, hK⟩ := by
    have hle : returnTime R ν 0 AFP ≤ R + ν * aMax R β ν := by
      rw [returnTime_def, neg_zero]; linarith [mul_le_mul_of_nonneg_left hA0_lt.le hν.le]
    exact sub_pos.mpr (hFP.max_lt_returnTime.trans_le hle)
  let y_gap := if hK2 : 2 ≤ K then yFP ⟨K - 2, by omega⟩ else R
  have hy_gap_pos : 0 < y_gap := by
    dsimp [y_gap]; split_ifs with hK2
    · exact hFP.y_pos_of_lt (by dsimp; omega)
    · exact hR
  have hy_gap_le : ∀ k : Fin K, k.1 < K - 1 → y_gap ≤ yFP k := fun k hk ↦ by
    have hK2 : 2 ≤ K := by omega
    dsimp [y_gap]; simp only [hK2, ↓reduceDIte]
    exact hFP.strictAnti.antitone (show k ≤ ⟨K - 2, by omega⟩ by change k.1 ≤ K - 2; omega)
  let K_α := (1 + ν + β) + (1 + β ^ 2 * aMax R β ν)
  have hKα_pos : 0 < K_α := by dsimp [K_α]; positivity
  let r₀ := min (min (AFP 0) (aMax R β ν - AFP 0))
    (min (min (R + ν * aMax R β ν - yFP ⟨0, hK⟩) R)
      (min ((returnTime R ν 0 AFP - yFP ⟨0, hK⟩) / (2 * (1 + ν)))
        (min (y_gap / 2) (α / (2 * K_α)))))
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hA0_pos (sub_pos.mpr hA0_lt))
    (lt_min (lt_min hδ_y hR) (lt_min (div_pos (sub_pos.mpr hFP.max_lt_returnTime) (by positivity))
      (lt_min (half_pos hy_gap_pos) (by positivity))))
  have hr₀_A0 : r₀ ≤ AFP 0 := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_Amax : r₀ ≤ aMax R β ν - AFP 0 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_y : r₀ ≤ R + ν * aMax R β ν - yFP ⟨0, hK⟩ :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr₀_R : r₀ ≤ R :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr₀_T : (1 + ν) * r₀ < returnTime R ν 0 AFP - yFP ⟨0, hK⟩ := by
    have h1 : r₀ ≤ (returnTime R ν 0 AFP - yFP ⟨0, hK⟩) / (2 * (1 + ν)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * (1 + ν))).mp h1,
      sub_pos.mpr hFP.max_lt_returnTime]
  have hr₀_gap : ∀ k : Fin K, k.1 < K - 1 → 2 * r₀ ≤ yFP k := fun k hk ↦ by
    have h1 : r₀ ≤ y_gap / 2 := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith [hy_gap_le k hk]
  have hr₀_alpha : K_α * r₀ ≤ α / 2 := by
    have h1 : r₀ ≤ α / (2 * K_α) := (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * K_α)).mp h1]
  refine ⟨c', hsm, r₀, hc'_1, hc'_2, hr₀_pos, fun δ hδ ↦ ?_⟩
  let z₀ := min (δ / 2) (r₀ / 2)
  have hz₀_pos : 0 < z₀ := lt_min (half_pos hδ) (half_pos hr₀_pos)
  let y₀ : Fin (K + 1) → ℝ := fun j ↦
    if hj : j.1 < K - 1 then yFP ⟨j.1, by omega⟩
    else if j.1 = K - 1 then z₀ else 0
  have hy₀_last : y₀ ⟨K, Nat.lt_succ_self K⟩ = 0 := by
    dsimp [y₀]
    have h1 : ¬ K < K - 1 := by omega
    have h2 : K ≠ K - 1 := by omega
    simp [h1, h2]
  have hy₀_nn : ∀ j, 0 ≤ y₀ j := fun j ↦ by
    dsimp [y₀]; split_ifs
    · exact hFP.y_nonneg _
    · exact hz₀_pos.le
    · exact le_rfl
  have hy₀_z : y₀ ⟨K - 1, by omega⟩ = z₀ := by dsimp [y₀]; simp
  have hy₀_dist : max (max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
        (fun k : Fin K ↦ y₀ ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k))
      (y₀ ⟨K - 1, by omega⟩))
    (supNormShiftDiff AFP 0 AFP 0 0) ≤ δ := by
    have hpre0 : prefixSupNorm (K - 1) (Nat.sub_le K 1)
        (fun k : Fin K ↦ y₀ ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k) = 0 :=
      le_antisymm ((prefixSupNorm_le_iff _ le_rfl).mpr fun i ↦ by
        simp [y₀, i.isLt, Fin.castLE]) (prefixSupNorm_nonneg _ _ _)
    rw [hpre0, hy₀_z, supNormShiftDiff_zero_tau, sub_self, abs_zero]
    exact max_le (max_le hδ.le ((min_le_left _ _).trans (by linarith))) hδ.le
  by_contra hno_esc
  push Not at hno_esc
  have hall : ∀ n : ℕ,
      let pn := returnMapClusterIter c' R β ν 0 n (y₀, AFP)
      max (max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
            (fun k : Fin K ↦ pn.1 ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k))
          (pn.1 ⟨K - 1, by omega⟩))
        (supNormShiftDiff pn.2 0 AFP 0 0) < r₀ :=
    fun n ↦ not_le.mp (hno_esc y₀ AFP n hy₀_last hy₀_nn hFP.A_nonneg_init hFP.A_lip hy₀_dist)
  have hgrow : ∀ n : ℕ,
      let pn := returnMapClusterIter c' R β ν 0 n (y₀, AFP)
      pn.1 ⟨K, Nat.lt_succ_self K⟩ = 0 ∧ (∀ k, 0 ≤ pn.1 k) ∧
        (1 + ν * α / 2) ^ n * z₀ ≤ pn.1 ⟨K - 1, by omega⟩ := by
    intro n; induction n with
    | zero =>
      dsimp only; rw [returnMapClusterIter_zero]; dsimp only
      rw [pow_zero, one_mul, hy₀_z]
      exact ⟨hy₀_last, hy₀_nn, le_rfl⟩
    | succ n ih =>
      have hlt_n := hall n
      let pn := returnMapClusterIter c' R β ν 0 n (y₀, AFP)
      have hpre_n : prefixSupNorm (K - 1) (Nat.sub_le K 1)
          (fun k : Fin K ↦ pn.1 ⟨k.1, k.isLt.trans (Nat.lt_succ_self K)⟩ - yFP k) < r₀ :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hlt_n
      have hz_n_lt : pn.1 ⟨K - 1, by omega⟩ < r₀ :=
        lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hlt_n
      have hA_n_lt : |pn.2 0 - AFP 0| < r₀ := by
        rw [← supNormShiftDiff_zero_tau]; exact lt_of_le_of_lt (le_max_right _ _) hlt_n
      have hbase_pos : 0 < (1 + ν * α / 2) ^ n * z₀ := by positivity
      have hst := instab_step_tau_zero hc_last hR hβ hν hcond hFP rfl hr₀_pos hr₀_A0 hr₀_Amax
        hr₀_y hr₀_R hr₀_T hr₀_gap hr₀_alpha ih.1 ih.2.1 (hbase_pos.trans_le ih.2.2) hz_n_lt
        hpre_n hA_n_lt
      rw [returnMapClusterIter_succ]
      refine ⟨hst.1, hst.2.1, ?_⟩
      have h1 : (1 + ν * α / 2) ^ (n + 1) * z₀ =
          (1 + ν * α / 2) * ((1 + ν * α / 2) ^ n * z₀) := by rw [pow_succ', mul_assoc]
      rw [h1]
      exact (mul_le_mul_of_nonneg_left ih.2.2 (by positivity)).trans hst.2.2.2
  have htend : Tendsto (fun n : ℕ ↦ (1 + ν * α / 2) ^ n * z₀) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by nlinarith)).atTop_mul_const hz₀_pos
  obtain ⟨n, hn⟩ := (htend.eventually_ge_atTop r₀).exists
  have hlt := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (hall n)
  linarith [(hgrow n).2.2, hn]

/-- **Lemma 4.3 (`INSTABCRIT`)**: at `τ = 0`, if `Ȧ^{FP}(0^+) > (R + ν A^{FP}) / N` and cluster
`K - 1` has size `≥ 2`, the partially synchronized fixed point is not exponentially stable under
smearing perturbations of cluster `K - 1`. -/
theorem lemma_instabcrit {R β ν : ℝ} {N K : ℕ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    (hK : 0 < K) (hKN : K < N) (c : ClusterDist N K)
    (hc_last : 2 ≤ c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩)
    (yFP : Fin K → ℝ) (AFP : ℝ → ℝ)
    (hFP : IsPartSyncFixedPoint R β ν 0 hK c yFP AFP)
    (hderiv : (R + ν * AFP 0) / (N : ℝ) <
      meanConc (clusterExpand c (fun k ↦ if k.1 = K - 1 then R + ν * AFP 0 else yFP k)) -
        β * AFP 0) :
    ¬ IsExpStableSmearing R β ν 0 hK c yFP AFP := by
  intro hstab
  obtain ⟨ε₀, hε₀, C₁, hC₁, C₂, hC₂, γ, hγ, hbound⟩ :=
    (isExpStableSmearing_iff hK c yFP AFP).mp hstab
  obtain ⟨c', hsm, r₀, _, _, hr₀, hlyap⟩ :=
    lemma_instabcrit_lyapunov hR hβ hν hcond hK hKN c hc_last yFP AFP hFP hderiv
  let ε := min (ε₀ / 2) (min (r₀ / (2 * C₂)) (C₁ * r₀ / (2 * C₂)))
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (lt_min (by positivity) (by positivity))
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  let δ := min ε (ε / C₁)
  have hδ_pos : 0 < δ := lt_min hε_pos (div_pos hε_pos hC₁)
  obtain ⟨y, A_init, n, hlast, hy, hA, hLip, hdist, hesc⟩ := hlyap δ hδ_pos
  have hsup_eq : ∀ v : Fin (K + 1) → ℝ,
      Finset.univ.sup' ⟨⟨0, Nat.sub_pos_of_lt hsm.lt⟩, Finset.mem_univ _⟩
        (fun j : Fin (K + 1 - K) ↦ v ⟨K - 1 + j.1, by omega⟩) = v ⟨K - 1, by omega⟩ := fun v ↦ by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · have hj0 : j.1 = 0 := by omega
      exact le_of_eq (congrArg v (Fin.ext (by dsimp; omega)))
    · have hle := Finset.le_sup' (f := fun j : Fin (K + 1 - K) ↦ v ⟨K - 1 + j.1, by omega⟩)
        (Finset.mem_univ ⟨0, Nat.sub_pos_of_lt hsm.lt⟩)
      exact (le_of_eq (congrArg v (Fin.ext rfl))).trans hle
  have hinit : max (max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
        (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k))
      (C₁ * Finset.univ.sup' ⟨⟨0, Nat.sub_pos_of_lt hsm.lt⟩, Finset.mem_univ _⟩
        (fun j : Fin (K + 1 - K) ↦ y ⟨K - 1 + j.1, by omega⟩)))
      (supNormShiftDiff A_init 0 AFP 0 0) ≤ ε := by
    rw [hsup_eq y]
    refine max_le (max_le ?_ ?_) ?_
    · exact ((le_max_left _ _).trans ((le_max_left _ _).trans hdist)).trans (min_le_left _ _)
    · have h1 : y ⟨K - 1, by omega⟩ ≤ ε / C₁ :=
        ((le_max_right _ _).trans ((le_max_left _ _).trans hdist)).trans (min_le_right _ _)
      exact (le_div_iff₀' hC₁).mp h1
    · exact ((le_max_right _ _).trans hdist).trans (min_le_left _ _)
  have hbn := hbound ε ⟨hε_pos, hε_lt⟩ c' hsm y A_init
    (by simpa [Nat.add_sub_cancel] using hlast) hy hA hLip hinit n
  dsimp only at hbn; rw [hsup_eq] at hbn
  have hC₂ε : C₂ * γ ^ n * ε ≤ C₂ * ε :=
    mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hC₂.le (pow_le_one₀ hγ.1.le hγ.2.le)) hε_pos.le
  have hC₂_lt : C₂ * ε < r₀ := by
    have h1 : ε ≤ r₀ / (2 * C₂) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * C₂)).mp h1
    linarith
  have hC₂C₁_lt : C₂ * ε / C₁ < r₀ := by
    have h1 : ε ≤ C₁ * r₀ / (2 * C₂) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * C₂)).mp h1
    rw [div_lt_iff₀ hC₁]; linarith [mul_pos hC₁ hr₀]
  have hpre_lt : prefixSupNorm (K - 1) (Nat.sub_le K 1)
      (fun k : Fin K ↦ (returnMapClusterIter c' R β ν 0 n (y, A_init)).1
        ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k) < r₀ :=
    (((le_max_left _ _).trans ((le_max_left _ _).trans hbn)).trans hC₂ε).trans_lt hC₂_lt
  have hz_lt : (returnMapClusterIter c' R β ν 0 n (y, A_init)).1 ⟨K - 1, by omega⟩ < r₀ := by
    have h1 : C₁ * (returnMapClusterIter c' R β ν 0 n (y, A_init)).1 ⟨K - 1, by omega⟩ ≤ C₂ * ε :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans hbn)).trans hC₂ε
    exact ((le_div_iff₀' hC₁).mpr h1).trans_lt hC₂C₁_lt
  have hA_lt : supNormShiftDiff (returnMapClusterIter c' R β ν 0 n (y, A_init)).2 0 AFP 0 0 < r₀ :=
    (((le_max_right _ _).trans hbn).trans hC₂ε).trans_lt hC₂_lt
  have hmax_lt : max (max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
      (fun k : Fin K ↦ (returnMapClusterIter c' R β ν 0 n (y, A_init)).1
        ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k))
      ((returnMapClusterIter c' R β ν 0 n (y, A_init)).1 ⟨K - 1, by omega⟩))
    (supNormShiftDiff (returnMapClusterIter c' R β ν 0 n (y, A_init)).2 0 AFP 0 0) < r₀ :=
    max_lt (max_lt hpre_lt hz_lt) hA_lt
  exact not_le_of_gt hmax_lt hesc

/-- Lyapunov instability with respect to perturbations that smear cluster `K - 1`: there exists
a `(K + 1)`-cluster smearing `c'` and an escape radius `r₀ > 0` such that arbitrarily small
smearing perturbations `(y, A_init)` escape to distance `≥ r₀` in finitely many return-map
iterates. -/
def IsLyapunovUnstableSmearing (R β ν τ : ℝ) {N K : ℕ} (hK : 0 < K)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) (AFP : ℝ → ℝ) : Prop :=
  ∃ (c' : ClusterDist N (K + 1)) (hsm : IsSmearing c c') (r₀ : ℝ),
    c'.sizes ⟨K - 1, by omega⟩ = 1 ∧
    c'.sizes ⟨K, Nat.lt_succ_self K⟩ = c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 ∧
    0 < r₀ ∧
    ∀ δ > 0, ∃ (y : Fin (K + 1) → ℝ) (A_init : ℝ → ℝ) (n : ℕ),
      y ⟨K, Nat.lt_succ_self K⟩ = 0 ∧ (∀ k, 0 ≤ y k) ∧
      (∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) ∧
      LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A_init (Icc (-τ) 0) ∧
      max (max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
            (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k))
          (y ⟨K - 1, by omega⟩))
        (supNormShiftDiff A_init 0 AFP 0 τ) ≤ δ ∧
      let yn := (returnMapClusterIter c' R β ν τ n (y, A_init)).1
      let An := (returnMapClusterIter c' R β ν τ n (y, A_init)).2
      r₀ ≤ max (max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
            (fun k : Fin K ↦ yn ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k))
          (yn ⟨K - 1, by omega⟩))
        (supNormShiftDiff An 0 AFP 0 τ)

theorem isLyapunovUnstableSmearing_iff (R β ν τ : ℝ) {N K : ℕ} (hK : 0 < K)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) (AFP : ℝ → ℝ) :
    IsLyapunovUnstableSmearing R β ν τ hK c yFP AFP ↔
      ∃ (c' : ClusterDist N (K + 1)) (hsm : IsSmearing c c') (r₀ : ℝ),
        c'.sizes ⟨K - 1, by omega⟩ = 1 ∧
        c'.sizes ⟨K, Nat.lt_succ_self K⟩ = c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 ∧
        0 < r₀ ∧
        ∀ δ > 0, ∃ (y : Fin (K + 1) → ℝ) (A_init : ℝ → ℝ) (n : ℕ),
          y ⟨K, Nat.lt_succ_self K⟩ = 0 ∧ (∀ k, 0 ≤ y k) ∧
          (∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) ∧
          LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A_init (Icc (-τ) 0) ∧
          max (max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
                (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k))
              (y ⟨K - 1, by omega⟩))
            (supNormShiftDiff A_init 0 AFP 0 τ) ≤ δ ∧
          let yn := (returnMapClusterIter c' R β ν τ n (y, A_init)).1
          let An := (returnMapClusterIter c' R β ν τ n (y, A_init)).2
          r₀ ≤ max (max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
                (fun k : Fin K ↦ yn ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k))
              (yn ⟨K - 1, by omega⟩))
            (supNormShiftDiff An 0 AFP 0 τ) := by rfl

theorem isLyapunovUnstableSmearing_zero_congr {R β ν : ℝ} {N K : ℕ} (hK : 0 < K)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) {AFP₁ AFP₂ : ℝ → ℝ} (h0 : AFP₁ 0 = AFP₂ 0) :
    IsLyapunovUnstableSmearing R β ν 0 hK c yFP AFP₁ ↔
      IsLyapunovUnstableSmearing R β ν 0 hK c yFP AFP₂ := by
  have hcongr : ∀ A : ℝ → ℝ,
      supNormShiftDiff A 0 AFP₁ 0 0 = supNormShiftDiff A 0 AFP₂ 0 0 := fun A ↦ by
    rw [supNormShiftDiff_zero_tau, supNormShiftDiff_zero_tau, h0]
  simp only [isLyapunovUnstableSmearing_iff, neg_zero, hcongr]

theorem lemma_instabcrit_lyapunovUnstable {R β ν : ℝ} {N K : ℕ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    (hK : 0 < K) (hKN : K < N) (c : ClusterDist N K)
    (hc_last : 2 ≤ c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩)
    (yFP : Fin K → ℝ) (AFP : ℝ → ℝ)
    (hFP : IsPartSyncFixedPoint R β ν 0 hK c yFP AFP)
    (hderiv : (R + ν * AFP 0) / (N : ℝ) <
      meanConc (clusterExpand c (fun k ↦ if k.1 = K - 1 then R + ν * AFP 0 else yFP k)) -
        β * AFP 0) :
    IsLyapunovUnstableSmearing R β ν 0 hK c yFP AFP := by
  simpa [isLyapunovUnstableSmearing_iff] using
    lemma_instabcrit_lyapunov hR hβ hν hcond hK hKN c hc_last yFP AFP hFP hderiv

end Papers.arxiv_2405_07752
