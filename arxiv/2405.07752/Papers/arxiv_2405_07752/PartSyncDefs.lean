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

public import Papers.arxiv_2405_07752.ClusterSubspace
public import Papers.arxiv_2405_07752.ClusterDynamics

/-!
# Partially Synchronized Fixed Points and Stability Definitions (Sections 4.1–4.2)

This module formalizes partially synchronized fixed points `IsPartSyncFixedPoint` and the
Definition 4.1 stability notions (`IsOneStepStableInSubspace`, `IsExpStableInSubspace`,
`IsExpStableSmearing`) for Section 4.1–4.2 of Bastien Fernandez and Matteo Tanzi, *Feedback-delay
dependence of the stability of cluster periodic orbits in populations of degrade-and-fire
oscillators with common activator* (`arXiv:2405.07752v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07752.IsPartSyncFixedPoint`: partially synchronized return-map fixed
  point on the Poincaré section `y_{K-1} = 0` with ordered cluster coordinates.
* `Papers.arxiv_2405_07752.IsPartSyncFixedPoint.A_pos`,
  `Papers.arxiv_2405_07752.IsPartSyncFixedPoint.A_lt_aMax`,
  `Papers.arxiv_2405_07752.IsPartSyncFixedPoint.scale`: strict interior bounds and scaling
  invariance of fixed points.
* `Papers.arxiv_2405_07752.IsOneStepStableInSubspace`,
  `Papers.arxiv_2405_07752.IsExpStableInSubspace`,
  `Papers.arxiv_2405_07752.IsExpStableSmearing`: Definition 4.1 stability notions.

## Source correspondence

* Section 4 (`S-PARTSYNC`, lines 423–486): fixed points, Definition 4.1, and scaling invariance.
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral Topology
open scoped NNReal

/-! ### Partially Synchronized Fixed Points and Definition 4.1 -/

/-- At `τ = 0`, `Icc (-0) 0 = {0}`, so any function `f : ℝ → ℝ` is automatically
`K`-Lipschitz on `Icc (-0) 0`. -/
theorem lipschitzOnWith_singleton_zero (K : ℝ≥0) (f : ℝ → ℝ) :
    LipschitzOnWith K f (Icc (-(0 : ℝ)) 0) := by
  intro x hx y hy
  have hx0 : x = 0 := le_antisymm hx.2 (by simpa using hx.1)
  have hy0 : y = 0 := le_antisymm hy.2 (by simpa using hy.1)
  subst hx0; subst hy0; simp

/-- Partially synchronized fixed point `({n_k, y^{FP}_k}_{k=1}^K, A^{FP}|_{[-τ, 0]})` of the
cluster return map on the Poincaré section `y_{K-1} = 0` with ordered concentrations
`y_0^{FP} > y_1^{FP} > ... > y_{K-1}^{FP} = 0`. -/
structure IsPartSyncFixedPoint (R β ν τ : ℝ) {N K : ℕ} (hK : 0 < K)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) (AFP : ℝ → ℝ) : Prop where
  /-- Last cluster is at the Poincaré firing section `y_{K-1} = 0`. -/
  last_zero : yFP ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0
  /-- Strictly decreasing cluster ordering `y_0^{FP} > y_1^{FP} > ... > y_{K-1}^{FP} = 0`. -/
  strictAnti : StrictAnti yFP
  /-- Repressor components lie in the invariant box `[0, R + ν A_max]`. -/
  y_mem_box : ∀ k : Fin K, yFP k ∈ Icc 0 (R + ν * aMax R β ν)
  /-- Activator history on `[-τ, 0]` lies in the invariant box `[0, A_max]`. -/
  A_mem_box : ∀ s ∈ Icc (-τ) 0, AFP s ∈ Icc 0 (aMax R β ν)
  /-- Activator history on `[-τ, 0]` is `β A_max`-Lipschitz continuous. -/
  A_lip : LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) AFP (Icc (-τ) 0)
  /-- Return time coincides with the full period: `y_0^{FP} < R + ν A^{FP}(-τ)`. -/
  max_lt_returnTime : yFP ⟨0, hK⟩ < returnTime R ν τ AFP
  /-- Repressor fixed-point invariance under the cluster return map. -/
  fixed_y : returnMapClusterY c R β ν τ yFP AFP = yFP
  /-- Activator history fixed-point invariance on `[-τ, 0]` under the cluster return map. -/
  fixed_A : ∀ s ∈ Icc (-τ) 0, returnMapClusterA c R β ν τ yFP AFP s = AFP s

theorem IsPartSyncFixedPoint.y_pos_of_lt {R β ν τ : ℝ} {N K : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} {yFP : Fin K → ℝ} {AFP : ℝ → ℝ}
    (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP) {k : Fin K} (hk : k.1 < K - 1) :
    0 < yFP k :=
  hFP.last_zero ▸ hFP.strictAnti (show k < ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ from hk)

theorem IsPartSyncFixedPoint.y_nonneg {R β ν τ : ℝ} {N K : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} {yFP : Fin K → ℝ} {AFP : ℝ → ℝ}
    (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP) (k : Fin K) : 0 ≤ yFP k :=
  (hFP.y_mem_box k).1

theorem IsPartSyncFixedPoint.maxConc_eq {R β ν τ : ℝ} {N K : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} {yFP : Fin K → ℝ} {AFP : ℝ → ℝ}
    (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP) :
    maxConc hK yFP = yFP ⟨0, hK⟩ :=
  le_antisymm ((maxConc_le_iff hK).mpr fun k ↦ hFP.strictAnti.antitone (Nat.zero_le k.1))
    (le_maxConc hK yFP ⟨0, hK⟩)

theorem IsPartSyncFixedPoint.A_nonneg_init {R β ν τ : ℝ} {N K : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} {yFP : Fin K → ℝ} {AFP : ℝ → ℝ}
    (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP) :
    ∀ s ∈ Icc (-τ) 0, 0 ≤ AFP s := fun s hs ↦ (hFP.A_mem_box s hs).1

theorem fp_traj_iLast_eq {R β ν τ : ℝ} {N K : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} {yFP : Fin K → ℝ} {AFP : ℝ → ℝ}
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP) :
    let hN := c.N_pos hK
    let x := dfTrajX R β ν τ (clusterExpand c yFP) AFP
    let A := dfTrajA R β ν τ (clusterExpand c yFP) AFP
    let tR := returnTime R ν τ AFP
    let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    IsDFTrajectory R β ν τ (clusterExpand c yFP) AFP x A ∧
      R ≤ tR ∧ (∀ u, 0 < u → u ≤ tR → x u iLast = tR - u) := by
  intro hN x A tR iLast
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν hτ
    (x₀ := clusterExpand c yFP) (clusterExpand_nonneg hFP.y_nonneg) hFP.A_nonneg_init
  have htR_ge : R ≤ tR := by
    dsimp [tR]; rw [returnTime_def]
    linarith [mul_nonneg hν (hFP.A_nonneg_init (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩)]
  have hiLast0 : clusterExpand c yFP iLast = 0 := by rw [clusterExpand_last hK hN, hFP.last_zero]
  have hF0 : firingSeq R ν τ (clusterExpand c yFP iLast) A 0 = 0 := by rw [firingSeq_zero, hiLast0]
  have hA_m : A (-τ) = AFP (-τ) := htraj.init_A (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩
  have hF1 : firingSeq R ν τ (clusterExpand c yFP iLast) A 1 = tR := by
    dsimp [tR]; rw [firingSeq_succ, hF0, zero_add, zero_sub, hA_m, returnTime_def]
  refine ⟨htraj, htR_ge, fun u hu0 huR ↦ ?_⟩
  have hxb := htraj.x_between_firings iLast 0 u (hF0 ▸ hu0) (hF1 ▸ huR); rwa [hF1] at hxb

private theorem integral_pos_of_nonneg_of_pos_on (t a b c₀ : ℝ)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) (hc₀ : 0 < c₀)
    {f : ℝ → ℝ} (hint : IntervalIntegrable f volume 0 t)
    (hnn : ∀ u ∈ Icc 0 t, 0 ≤ f u) (hpos : ∀ u ∈ Icc a b, c₀ ≤ f u) :
    0 < ∫ u in (0 : ℝ)..t, f u := by
  have hs : ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ t → IntervalIntegrable f volume p q :=
    fun p q hp hpq hq ↦ hint.mono_set (by
      rw [uIcc_of_le hpq, uIcc_of_le ht]; exact Icc_subset_Icc hp hq)
  have hi1 : 0 ≤ ∫ u in (0 : ℝ)..a, f u :=
    intervalIntegral.integral_nonneg ha fun u hu ↦ hnn u ⟨hu.1, hu.2.trans (hab.le.trans hb)⟩
  have hi3 : 0 ≤ ∫ u in b..t, f u :=
    intervalIntegral.integral_nonneg hb fun u hu ↦ hnn u ⟨(ha.trans hab.le).trans hu.1, hu.2⟩
  have hconst : (∫ _ in a..b, c₀) = (b - a) * c₀ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hi2 : (b - a) * c₀ ≤ ∫ u in a..b, f u := by
    rw [← hconst]; exact intervalIntegral.integral_mono_on hab.le
      intervalIntegrable_const (hs a b ha hab.le hb) hpos
  have h12 := intervalIntegral.integral_add_adjacent_intervals
    (hs 0 a le_rfl ha (hab.le.trans hb)) (hs a b ha hab.le hb)
  have h123 := intervalIntegral.integral_add_adjacent_intervals
    ((hs 0 a le_rfl ha (hab.le.trans hb)).trans (hs a b ha hab.le hb))
    (hs b t (ha.trans hab.le) hb le_rfl)
  linarith [mul_pos (sub_pos.mpr hab) hc₀]

/-- Every activator value `AFP s` (`s ∈ [-τ, 0]`) of a partially synchronized fixed point is
strictly positive when `0 < R`, `0 < β`, `0 < ν < β`, and `0 ≤ τ < R`. -/
theorem IsPartSyncFixedPoint.A_pos {R β ν τ : ℝ} {N K : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} {yFP : Fin K → ℝ} {AFP : ℝ → ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (_hνβ : ν < β) (hτ : 0 ≤ τ) (hτR : τ < R)
    (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP) :
    ∀ s ∈ Icc (-τ) 0, 0 < AFP s := by
  have hN := c.N_pos hK
  obtain ⟨htraj, htR_ge, hx_seg⟩ := fp_traj_iLast_eq hR hν.le hτ hFP
  let x := dfTrajX R β ν τ (clusterExpand c yFP) AFP
  let tR := returnTime R ν τ AFP; let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  intro s hs; let t := tR + s
  have ht_pos : 0 < t := by dsimp [t]; linarith [hs.1, htR_ge, hτR]
  have ht_le : t ≤ tR := by dsimp [t]; linarith [hs.2]
  let c₀ : ℝ := Real.exp (β * (t / 4)) * ((tR - t / 2) / (N : ℝ))
  have hint_pos := integral_pos_of_nonneg_of_pos_on t (t / 4) (t / 2) c₀
    ht_pos.le (by linarith) (by linarith) (by linarith)
    (mul_pos (Real.exp_pos _) (div_pos (by linarith) (Nat.cast_pos.mpr hN)))
    (htraj.mean_integrable t ht_pos.le)
    (fun u hu ↦ mul_nonneg (Real.exp_nonneg _) (meanConc_nonneg (htraj.x_nonneg u hu.1)))
    fun u hu ↦ mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.1 hβ.le))
      (by rw [meanConc_def, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hN)]
          calc tR - t / 2 ≤ x u iLast := by
                dsimp [x]; rw [hx_seg u (by linarith [hu.1, ht_pos]) (by linarith [hu.2, ht_le])]
                linarith [hu.2]
            _ ≤ ∑ i : Fin N, x u i := Finset.single_le_sum
                (fun i _ ↦ htraj.x_nonneg u (by linarith [hu.1, ht_pos]) i)
                (Finset.mem_univ iLast))
      (div_nonneg (by linarith) (Nat.cast_nonneg N)) (Real.exp_nonneg _)
  rw [← hFP.fixed_A s hs, returnMapClusterA_apply, htraj.evol_A t ht_pos.le, phiFlow_def]
  exact mul_pos (by linarith [htraj.A_nonneg 0 (neg_nonpos.mpr hτ)]) (Real.exp_pos _)

theorem IsPartSyncFixedPoint.A_lt_aMax {R β ν τ : ℝ} {N K : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} {yFP : Fin K → ℝ} {AFP : ℝ → ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hνβ : ν < β) (hτ : 0 ≤ τ) (hτR : τ < R)
    (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP) :
    ∀ s ∈ Icc (-τ) 0, AFP s < aMax R β ν := by
  have hN := c.N_pos hK
  obtain ⟨htraj, htR_ge, hx_seg⟩ := fp_traj_iLast_eq hR hν.le hτ hFP
  obtain ⟨hQx, _⟩ := dfTraj_mem_box hN hR hν hνβ hτ
    (x₀ := clusterExpand c yFP) (clusterExpand_mem_Icc hFP.y_mem_box) hFP.A_mem_box
  let x := dfTrajX R β ν τ (clusterExpand c yFP) AFP
  let tR := returnTime R ν τ AFP; let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  let M := aMax R β ν
  have htR_le : tR ≤ β * M := by
    dsimp [tR, M]; rw [returnTime_def, ← add_mul_aMax_eq (R := R) hνβ]
    linarith [mul_le_mul_of_nonneg_left (hFP.A_mem_box (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩).2 hν.le]
  intro s hs; let t := tR + s
  have ht_pos : 0 < t := by dsimp [t]; linarith [hs.1, htR_ge, hτR]
  have ht_le : t ≤ tR := by dsimp [t]; linarith [hs.2]
  have hm_le : ∀ u, 0 ≤ u → meanConc (x u) ≤ β * M := fun u hu ↦
    meanConc_le_of_forall_le hN fun i ↦ by
      rw [← add_mul_aMax_eq (R := R) hνβ]; exact (hQx u hu i).2
  have hm_mid : ∀ u ∈ Icc (t / 2) t, meanConc (x u) ≤ β * M - t / (2 * (N : ℝ)) := fun u hu ↦ by
    have hu_pos : 0 < u := by linarith [hu.1, ht_pos]
    have hxi := hx_seg u hu_pos (hu.2.trans ht_le)
    have hsum : ∑ i : Fin N, (x u i + if i = iLast then t / 2 else 0) ≤ ∑ _i : Fin N, β * M := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hi
      · dsimp [x]; rw [hi, hxi]; linarith [htR_le, hu.1]
      · rw [add_zero, ← add_mul_aMax_eq (R := R) hνβ]; exact (hQx u hu_pos.le i).2
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [meanConc_def, div_le_iff₀ (Nat.cast_pos.mpr hN)]
    have hrhs : (β * M - t / (2 * (N : ℝ))) * (N : ℝ) = (N : ℝ) * (β * M) - t / 2 := by
      field_simp [(Nat.cast_pos.mpr hN).ne']
    linarith
  have hint_ub : IntervalIntegrable (fun u ↦ Real.exp (β * u) * (β * M)) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable _ _
  let g := fun u ↦ Real.exp (β * u) * (β * M) - Real.exp (β * u) * meanConc (x u)
  let c₀ : ℝ := Real.exp (β * (t / 2)) * (t / (2 * (N : ℝ)))
  have hdiff_pos := integral_pos_of_nonneg_of_pos_on t (t / 2) t c₀ ht_pos.le (by linarith)
    (by linarith) le_rfl (mul_pos (Real.exp_pos _) (div_pos ht_pos (by positivity)))
    (hint_ub.sub (htraj.mean_integrable t ht_pos.le))
    (fun u hu ↦ sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hm_le u hu.1) (Real.exp_nonneg _)))
    fun u hu ↦ by
      have hmul := mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.1 hβ.le))
        (show t / (2 * (N : ℝ)) ≤ β * M - meanConc (x u) by linarith [hm_mid u hu])
        (div_nonneg ht_pos.le (by positivity)) (Real.exp_nonneg _)
      linarith [show Real.exp (β * u) * (β * M - meanConc (x u)) = g u by dsimp [g]; ring]
  rw [intervalIntegral.integral_sub hint_ub (htraj.mean_integrable t ht_pos.le)] at hdiff_pos
  have hFTC : ∫ u in (0 : ℝ)..t, Real.exp (β * u) * (β * M) = Real.exp (β * t) * M - M := by
    have hFd : ∀ u ∈ uIcc 0 t,
        HasDerivAt (fun w ↦ Real.exp (β * w) * M) (Real.exp (β * u) * (β * M)) u := fun u _ ↦
      ((((hasDerivAt_id' u).const_mul β).exp).mul_const M).congr_deriv (by ring)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hFd hint_ub
  have hA0 : dfTrajA R β ν τ (clusterExpand c yFP) AFP 0 ≤ M := by
    rw [htraj.init_A 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩]
    exact (hFP.A_mem_box 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩).2
  have hexp1 : Real.exp (β * t) * Real.exp (-β * t) = 1 := by rw [← Real.exp_add]; simp
  rw [← hFP.fixed_A s hs, returnMapClusterA_apply, htraj.evol_A t ht_pos.le, phiFlow_def]
  have hlt1 : dfTrajA R β ν τ (clusterExpand c yFP) AFP 0 +
      ∫ u in (0 : ℝ)..t, Real.exp (β * u) * meanConc (x u) < Real.exp (β * t) * M := by linarith
  calc (dfTrajA R β ν τ (clusterExpand c yFP) AFP 0 +
        ∫ u in (0 : ℝ)..t, Real.exp (β * u) * meanConc (x u)) * Real.exp (-β * t)
      < (Real.exp (β * t) * M) * Real.exp (-β * t) :=
        mul_lt_mul_of_pos_right hlt1 (Real.exp_pos _)
    _ = M := by rw [mul_assoc, mul_comm M, ← mul_assoc, hexp1, one_mul]

theorem IsPartSyncFixedPoint.returnMapClusterIter_eq {R β ν τ : ℝ} {N K : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} {yFP : Fin K → ℝ} {AFP : ℝ → ℝ}
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP) (n : ℕ) :
    (returnMapClusterIter c R β ν τ n (yFP, AFP)).1 = yFP ∧
      ∀ s ∈ Icc (-τ) 0, (returnMapClusterIter c R β ν τ n (yFP, AFP)).2 s = AFP s := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ihy, ihA⟩ := ih
    have hcong := returnMapCluster_congr_A hK R β ν τ hR hν hτ c (ihy ▸ hFP.y_nonneg)
      (fun s hs ↦ ihA s hs ▸ hFP.A_nonneg_init s hs) ihA
    rw [returnMapClusterIter_succ]
    exact ⟨by dsimp only; rw [hcong.1, ihy, hFP.fixed_y],
      fun s hs ↦ by dsimp only; rw [hcong.2 s hs, ihy, hFP.fixed_A s hs]⟩

theorem IsPartSyncFixedPoint.scale {R β ν τ : ℝ} {N K : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} {yFP : Fin K → ℝ} {AFP : ℝ → ℝ}
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP) (q : ℕ) (hq : 0 < q) :
    IsPartSyncFixedPoint R β ν τ hK (clusterScale c q hq) yFP AFP :=
  { last_zero := hFP.last_zero, strictAnti := hFP.strictAnti, y_mem_box := hFP.y_mem_box
    A_mem_box := hFP.A_mem_box, A_lip := hFP.A_lip, max_lt_returnTime := hFP.max_lt_returnTime
    fixed_y := by
      rw [returnMapClusterY_clusterScale hK hR hν hτ c q hq hFP.y_nonneg hFP.A_nonneg_init]
      exact hFP.fixed_y
    fixed_A := fun s hs ↦ by
      rw [returnMapClusterA_clusterScale hK hR hν hτ c q hq hFP.y_nonneg hFP.A_nonneg_init hs.1]
      exact hFP.fixed_A s hs }

/-- **Definition 4.1(i)** (one-step literal contraction form): exponential stability inside the
partially synchronized subspace with `C₂ = 1` over one return step. -/
def IsOneStepStableInSubspace (R β ν τ : ℝ) {N K : ℕ} (hK : 0 < K)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) (AFP : ℝ → ℝ) : Prop :=
  ∃ ε₀ > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
    ∀ ε ∈ Ioo 0 ε₀, ∀ (y : Fin K → ℝ) (A_init : ℝ → ℝ),
      y ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0 →
      (∀ k, 0 ≤ y k) →
      (∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) →
      LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A_init (Icc (-τ) 0) →
      max (prefixSupNorm (K - 1) (Nat.sub_le K 1) (y - yFP))
          (supNormShiftDiff A_init 0 AFP 0 τ) ≤ ε →
      max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
            (returnMapClusterY c R β ν τ y A_init - yFP))
          (supNormShiftDiff (returnMapClusterA c R β ν τ y A_init) 0 AFP 0 τ) ≤
        γ * ε

/-- **Definition 4.1(i)** (iterated exponential stability): exponential decay of perturbations
inside the partially synchronized subspace across all return-map iterates `n : ℕ`. -/
def IsExpStableInSubspace (R β ν τ : ℝ) {N K : ℕ} (hK : 0 < K)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) (AFP : ℝ → ℝ) : Prop :=
  ∃ ε₀ > 0, ∃ C₂ > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
    ∀ ε ∈ Ioo 0 ε₀, ∀ (y : Fin K → ℝ) (A_init : ℝ → ℝ),
      y ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0 →
      (∀ k, 0 ≤ y k) →
      (∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) →
      LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A_init (Icc (-τ) 0) →
      max (prefixSupNorm (K - 1) (Nat.sub_le K 1) (y - yFP))
          (supNormShiftDiff A_init 0 AFP 0 τ) ≤ ε →
      ∀ n : ℕ,
        max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
              ((returnMapClusterIter c R β ν τ n (y, A_init)).1 - yFP))
            (supNormShiftDiff (returnMapClusterIter c R β ν τ n (y, A_init)).2 0 AFP 0 τ) ≤
          C₂ * γ ^ n * ε

theorem IsOneStepStableInSubspace.scale {R β ν τ : ℝ} {N K : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} {yFP : Fin K → ℝ} {AFP : ℝ → ℝ}
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (h1 : IsOneStepStableInSubspace R β ν τ hK c yFP AFP) (q : ℕ) (hq : 0 < q) :
    IsOneStepStableInSubspace R β ν τ hK (clusterScale c q hq) yFP AFP := by
  obtain ⟨ε₀, hε₀, γ, hγ, hstep⟩ := h1
  refine ⟨ε₀, hε₀, γ, hγ, fun ε hε y A_init hlast hy hA hLip hdist ↦ ?_⟩
  rw [returnMapClusterY_clusterScale hK hR hν hτ c q hq hy hA]
  have hcongr : supNormShiftDiff (returnMapClusterA (clusterScale c q hq) R β ν τ y A_init)
      0 AFP 0 τ = supNormShiftDiff (returnMapClusterA c R β ν τ y A_init) 0 AFP 0 τ := by
    simp only [supNormShiftDiff_def, supNormOn_def]; congr 1; ext r; simp only [mem_image]
    constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, hs, by
      rw [zero_add, returnMapClusterA_clusterScale hK hR hν hτ c q hq hy hA hs.1]⟩
  rw [hcongr]; exact hstep ε hε y A_init hlast hy hA hLip hdist

theorem IsExpStableInSubspace.scale {R β ν τ : ℝ} {N K : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} {yFP : Fin K → ℝ} {AFP : ℝ → ℝ}
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (hexp : IsExpStableInSubspace R β ν τ hK c yFP AFP) (q : ℕ) (hq : 0 < q) :
    IsExpStableInSubspace R β ν τ hK (clusterScale c q hq) yFP AFP := by
  obtain ⟨ε₀, hε₀, C₂, hC₂, γ, hγ, hiter⟩ := hexp
  refine ⟨ε₀, hε₀, C₂, hC₂, γ, hγ, fun ε hε y A_init hlast hy hA hLip hdist n ↦ ?_⟩
  have hsc := returnMapClusterIter_clusterScale hK R β ν τ hR hν hτ c q hq hy hA n
  rw [hsc.1]
  have hcongr : supNormShiftDiff
      (returnMapClusterIter (clusterScale c q hq) R β ν τ n (y, A_init)).2 0 AFP 0 τ =
      supNormShiftDiff (returnMapClusterIter c R β ν τ n (y, A_init)).2 0 AFP 0 τ := by
    simp only [supNormShiftDiff_def, supNormOn_def]; congr 1; ext r; simp only [mem_image]
    constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, hs, by rw [zero_add, hsc.2.1 s hs]⟩
  rw [hcongr]; exact hiter ε hε y A_init hlast hy hA hLip hdist n

private theorem isOneStepStable_step_box {R β ν τ : ℝ} {N K : ℕ} {hK : 0 < K}
    {c : ClusterDist N K} {yFP : Fin K → ℝ} {AFP : ℝ → ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν) (hτ : 0 ≤ τ)
    (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP)
    {s_max : ℝ} (hs_max : ∀ s ∈ Icc (-τ) 0, AFP s ≤ AFP s_max)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_A : δ ≤ aMax R β ν - AFP s_max)
    (hδ_y : δ ≤ R + ν * aMax R β ν - yFP ⟨0, hK⟩)
    (hδ_T : (1 + ν) * δ < returnTime R ν τ AFP - yFP ⟨0, hK⟩)
    {y' : Fin K → ℝ} {A' : ℝ → ℝ}
    (hlast' : y' ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0)
    (hy' : ∀ k, 0 ≤ y' k) (hA' : ∀ s ∈ Icc (-τ) 0, 0 ≤ A' s)
    (hLip' : LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A' (Icc (-τ) 0))
    (hdist' : max (prefixSupNorm (K - 1) (Nat.sub_le K 1) (y' - yFP))
        (supNormShiftDiff A' 0 AFP 0 τ) ≤ δ) :
    returnMapClusterY c R β ν τ y' A' ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0 ∧
      (∀ k, 0 ≤ returnMapClusterY c R β ν τ y' A' k) ∧
      (∀ s ∈ Icc (-τ) 0, 0 ≤ returnMapClusterA c R β ν τ y' A' s) ∧
      LipschitzOnWith (Real.toNNReal (β * aMax R β ν))
        (returnMapClusterA c R β ν τ y' A') (Icc (-τ) 0) := by
  have hN := c.N_pos hK; have hνβ := condOrder_lt_beta hR hβ hcond; have ha_pos := aMax_pos hR hνβ
  have hLipNN : Real.toNNReal (β * aMax R β ν) = ⟨β * aMax R β ν, mul_nonneg hβ.le ha_pos.le⟩ :=
    Real.toNNReal_of_nonneg (mul_nonneg hβ.le ha_pos.le)
  have hpre : prefixSupNorm (K - 1) (Nat.sub_le K 1) (y' - yFP) ≤ δ :=
    le_trans (le_max_left _ _) hdist'
  have hsup : supNormShiftDiff A' 0 AFP 0 τ ≤ δ := le_trans (le_max_right _ _) hdist'
  have hcont : ContinuousOn (fun s ↦ A' (0 + s) - AFP (0 + s)) (Icc (-τ) 0) := by
    simpa only [zero_add] using continuousOn_sub_of_lipschitzOnWith hLip' hFP.A_lip
  have hA'_box : ∀ s ∈ Icc (-τ) 0, A' s ∈ Icc 0 (aMax R β ν) := fun s hs ↦ by
    have ha := abs_le_supNormShiftDiff hcont hs; simp only [zero_add] at ha
    exact ⟨hA' s hs, by linarith [(le_abs_self _).trans (ha.trans hsup), hs_max s hs]⟩
  have hy'_ub : ∀ k : Fin K, y' k ≤ yFP ⟨0, hK⟩ + δ := fun k ↦ by
    by_cases hk : k.1 < K - 1
    · have ha := abs_le_prefixSupNorm (Nat.sub_le K 1) (y' - yFP) ⟨k.1, hk⟩
      rw [show Fin.castLE (Nat.sub_le K 1) ⟨k.1, hk⟩ = k from rfl, Pi.sub_apply] at ha
      linarith [(le_abs_self _).trans (ha.trans hpre),
        hFP.strictAnti.antitone (show (⟨0, hK⟩ : Fin K) ≤ k from Nat.zero_le k.1)]
    · have hk_is := k.isLt
      rw [show k = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ from Fin.ext (by dsimp; omega), hlast']
      linarith [hFP.y_nonneg ⟨0, hK⟩, hδ_pos]
  have hy'_box : ∀ k : Fin K, y' k ∈ Icc 0 (R + ν * aMax R β ν) :=
    fun k ↦ ⟨hy' k, by linarith [hy'_ub k, hδ_y]⟩
  have hmax_lt : maxConc hN (clusterExpand c y') < returnTime R ν τ A' := by
    rw [maxConc_clusterExpand hK, maxConc_def, Finset.sup'_lt_iff]; intro k _
    have ha := abs_le_supNormShiftDiff hcont ⟨le_rfl, neg_nonpos.mpr hτ⟩
    simp only [zero_add] at ha
    have hle_A : AFP (-τ) - A' (-τ) ≤ δ := by
      rw [abs_sub_comm] at ha; exact (le_abs_self _).trans (ha.trans hsup)
    have hm := mul_le_mul_of_nonneg_left hle_A hν.le
    rw [returnTime_def]; rw [returnTime_def] at hδ_T; linarith [hy'_ub k]
  have hx'_box := clusterExpand_mem_Icc (c := c) hy'_box
  have hx'_last : clusterExpand c y' ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 := by
    rw [clusterExpand_last hK hN, hlast']
  have hLip'_nn : LipschitzOnWith ⟨β * aMax R β ν, mul_nonneg hβ.le ha_pos.le⟩ A' (Icc (-τ) 0) :=
    hLipNN ▸ hLip'
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ
    (fun i ↦ (hx'_box i).1) (fun s hs ↦ (hA'_box s hs).1)
  have hord := firingMap_order_preserved hN hR hν hνβ hcond hτ htraj hx'_box hA'_box hLip'_nn
    hx'_last (by simpa [returnTime_def] using hmax_lt)
  have htR_nn := (returnTime_pos hR hν.le (hA'_box (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩).1).le
  refine ⟨?_, fun k ↦ ?_, fun s hs ↦ ?_, ?_⟩
  · rw [returnMapClusterY_apply, returnMapTrajX_def, returnTime_def]
    exact (hord.2.2.2.2.1 (clusterRep c ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩)).mpr
      (by simpa [clusterExpand_clusterRep] using hlast')
  · rw [returnMapClusterY_apply, returnMapTrajX_def]; exact htraj.x_nonneg _ htR_nn (clusterRep c k)
  · rw [returnMapClusterA_apply]; exact htraj.A_nonneg _ (by linarith [hs.1, htR_nn])
  · rw [returnMapClusterA_def, hLipNN]
    exact returnMapTrajA_lipschitzOnWith hN hR hν hνβ hτ hx'_box hA'_box hLip'_nn

theorem IsOneStepStableInSubspace.to_isExpStableInSubspace {R β ν τ : ℝ} {N K : ℕ}
    {hK : 0 < K} {c : ClusterDist N K} {yFP : Fin K → ℝ} {AFP : ℝ → ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    (hτ : 0 ≤ τ) (hτR : τ < R)
    (hFP : IsPartSyncFixedPoint R β ν τ hK c yFP AFP)
    (h1 : IsOneStepStableInSubspace R β ν τ hK c yFP AFP) :
    IsExpStableInSubspace R β ν τ hK c yFP AFP := by
  obtain ⟨ε₀, hε₀, γ, hγ, hstep⟩ := h1
  have hνβ := condOrder_lt_beta hR hβ hcond
  obtain ⟨s_max, hs_max_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (neg_nonpos.mpr hτ)) hFP.A_lip.continuousOn
  let δ_A := aMax R β ν - AFP s_max
  have hδ_A : 0 < δ_A := sub_pos.mpr (hFP.A_lt_aMax hR hβ hν hνβ hτ hτR s_max hs_max_mem)
  let δ_y := R + ν * aMax R β ν - yFP ⟨0, hK⟩
  have hδ_y : 0 < δ_y := by
    have : returnTime R ν τ AFP ≤ R + ν * aMax R β ν := by
      rw [returnTime_def]
      linarith [mul_le_mul_of_nonneg_left
        (hFP.A_mem_box (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩).2 hν.le]
    exact sub_pos.mpr (hFP.max_lt_returnTime.trans_le this)
  let δ_T := (returnTime R ν τ AFP - yFP ⟨0, hK⟩) / (2 * (1 + ν))
  have hδ_T : 0 < δ_T := div_pos (sub_pos.mpr hFP.max_lt_returnTime) (by positivity)
  let ε₀' := min ε₀ (min δ_A (min δ_y δ_T))
  refine ⟨ε₀', by positivity, 1, zero_lt_one, γ, hγ, ?_⟩
  intro ε hε y A_init hlast hy hA hLip hdist n
  have hind : ∀ k : ℕ,
      (returnMapClusterIter c R β ν τ k (y, A_init)).1 ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0 ∧
      (∀ i, 0 ≤ (returnMapClusterIter c R β ν τ k (y, A_init)).1 i) ∧
      (∀ s ∈ Icc (-τ) 0, 0 ≤ (returnMapClusterIter c R β ν τ k (y, A_init)).2 s) ∧
      LipschitzOnWith (Real.toNNReal (β * aMax R β ν))
        (returnMapClusterIter c R β ν τ k (y, A_init)).2 (Icc (-τ) 0) ∧
      max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
            ((returnMapClusterIter c R β ν τ k (y, A_init)).1 - yFP))
          (supNormShiftDiff (returnMapClusterIter c R β ν τ k (y, A_init)).2 0 AFP 0 τ) ≤
        γ ^ k * ε := by
    intro k; induction k with
    | zero =>
      rw [returnMapClusterIter_zero]
      exact ⟨hlast, hy, hA, hLip, by simpa using hdist⟩
    | succ k ih =>
      obtain ⟨ih_last, ih_y, ih_A, ih_lip, ih_dist⟩ := ih
      let pk := returnMapClusterIter c R β ν τ k (y, A_init)
      have hεk_pos : 0 < γ ^ k * ε := mul_pos (pow_pos hγ.1 k) hε.1
      have hεk_lt : γ ^ k * ε < ε₀' :=
        (mul_le_of_le_one_left hε.1.le (pow_le_one₀ hγ.1.le hγ.2.le)).trans_lt hε.2
      have hδT1 : (1 + ν) * (γ ^ k * ε) < returnTime R ν τ AFP - yFP ⟨0, hK⟩ := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * (1 + ν))).mp (hεk_lt.le.trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
        linarith [sub_pos.mpr hFP.max_lt_returnTime]
      have hbo := isOneStepStable_step_box hR hβ hν hcond hτ hFP (fun s hs ↦ hs_max hs) hεk_pos
        (hεk_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (hεk_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
        hδT1 ih_last ih_y ih_A ih_lip ih_dist
      have hs := hstep (γ ^ k * ε) ⟨hεk_pos, hεk_lt.trans_le (min_le_left _ _)⟩
        pk.1 pk.2 ih_last ih_y ih_A ih_lip ih_dist
      rw [returnMapClusterIter_succ]
      exact ⟨hbo.1, hbo.2.1, hbo.2.2.1, hbo.2.2.2, by simpa only [pow_succ', mul_assoc] using hs⟩
  simpa only [one_mul] using (hind n).2.2.2.2

/-- **Definition 4.1(ii)**: exponential stability with respect to small perturbations that smear
cluster `K - 1`. -/
def IsExpStableSmearing (R β ν τ : ℝ) {N K : ℕ} (hK : 0 < K)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) (AFP : ℝ → ℝ) : Prop :=
  ∃ ε₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
    ∀ ε ∈ Ioo 0 ε₀, ∀ {K' : ℕ} (c' : ClusterDist N K') (hsm : IsSmearing c c'),
      ∀ (y : Fin K' → ℝ) (A_init : ℝ → ℝ),
        y ⟨K' - 1, Nat.sub_lt (hK.trans hsm.lt) Nat.one_pos⟩ = 0 →
        (∀ k, 0 ≤ y k) →
        (∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) →
        LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A_init (Icc (-τ) 0) →
        max (max
              (prefixSupNorm (K - 1) (Nat.sub_le K 1)
                (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k))
              (C₁ * Finset.univ.sup'
                ⟨⟨0, Nat.sub_pos_of_lt hsm.lt⟩, Finset.mem_univ _⟩
                (fun j : Fin (K' - K) ↦ y ⟨K - 1 + j.1, by omega⟩)))
            (supNormShiftDiff A_init 0 AFP 0 τ) ≤ ε →
        ∀ n : ℕ,
          let yn := (returnMapClusterIter c' R β ν τ n (y, A_init)).1
          let An := (returnMapClusterIter c' R β ν τ n (y, A_init)).2
          max (max
                (prefixSupNorm (K - 1) (Nat.sub_le K 1)
                  (fun k : Fin K ↦ yn ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k))
                (C₁ * Finset.univ.sup'
                  ⟨⟨0, Nat.sub_pos_of_lt hsm.lt⟩, Finset.mem_univ _⟩
                  (fun j : Fin (K' - K) ↦ yn ⟨K - 1 + j.1, by omega⟩)))
              (supNormShiftDiff An 0 AFP 0 τ) ≤
            C₂ * γ ^ n * ε

theorem isOneStepStableInSubspace_iff {R β ν τ : ℝ} {N K : ℕ} (hK : 0 < K)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) (AFP : ℝ → ℝ) :
    IsOneStepStableInSubspace R β ν τ hK c yFP AFP ↔
      ∃ ε₀ > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
        ∀ ε ∈ Ioo 0 ε₀, ∀ (y : Fin K → ℝ) (A_init : ℝ → ℝ),
          y ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0 →
          (∀ k, 0 ≤ y k) →
          (∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) →
          LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A_init (Icc (-τ) 0) →
          max (prefixSupNorm (K - 1) (Nat.sub_le K 1) (y - yFP))
              (supNormShiftDiff A_init 0 AFP 0 τ) ≤ ε →
          max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
                (returnMapClusterY c R β ν τ y A_init - yFP))
              (supNormShiftDiff (returnMapClusterA c R β ν τ y A_init) 0 AFP 0 τ) ≤
            γ * ε := by rfl

theorem isExpStableInSubspace_iff {R β ν τ : ℝ} {N K : ℕ} (hK : 0 < K)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) (AFP : ℝ → ℝ) :
    IsExpStableInSubspace R β ν τ hK c yFP AFP ↔
      ∃ ε₀ > 0, ∃ C₂ > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
        ∀ ε ∈ Ioo 0 ε₀, ∀ (y : Fin K → ℝ) (A_init : ℝ → ℝ),
          y ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0 →
          (∀ k, 0 ≤ y k) →
          (∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) →
          LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A_init (Icc (-τ) 0) →
          max (prefixSupNorm (K - 1) (Nat.sub_le K 1) (y - yFP))
              (supNormShiftDiff A_init 0 AFP 0 τ) ≤ ε →
          ∀ n : ℕ,
            max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
                  ((returnMapClusterIter c R β ν τ n (y, A_init)).1 - yFP))
                (supNormShiftDiff (returnMapClusterIter c R β ν τ n (y, A_init)).2 0 AFP 0 τ) ≤
              C₂ * γ ^ n * ε := by rfl

theorem isExpStableSmearing_iff {R β ν τ : ℝ} {N K : ℕ} (hK : 0 < K)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) (AFP : ℝ → ℝ) :
    IsExpStableSmearing R β ν τ hK c yFP AFP ↔
      ∃ ε₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
        ∀ ε ∈ Ioo 0 ε₀, ∀ {K' : ℕ} (c' : ClusterDist N K') (hsm : IsSmearing c c'),
          ∀ (y : Fin K' → ℝ) (A_init : ℝ → ℝ),
            y ⟨K' - 1, Nat.sub_lt (hK.trans hsm.lt) Nat.one_pos⟩ = 0 →
            (∀ k, 0 ≤ y k) →
            (∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) →
            LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A_init (Icc (-τ) 0) →
            max (max
                  (prefixSupNorm (K - 1) (Nat.sub_le K 1)
                    (fun k : Fin K ↦ y ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k))
                  (C₁ * Finset.univ.sup'
                    ⟨⟨0, Nat.sub_pos_of_lt hsm.lt⟩, Finset.mem_univ _⟩
                    (fun j : Fin (K' - K) ↦ y ⟨K - 1 + j.1, by omega⟩)))
                (supNormShiftDiff A_init 0 AFP 0 τ) ≤ ε →
            ∀ n : ℕ,
              let yn := (returnMapClusterIter c' R β ν τ n (y, A_init)).1
              let An := (returnMapClusterIter c' R β ν τ n (y, A_init)).2
              max (max
                    (prefixSupNorm (K - 1) (Nat.sub_le K 1)
                      (fun k : Fin K ↦ yn ⟨k.1, k.isLt.trans hsm.lt⟩ - yFP k))
                    (C₁ * Finset.univ.sup'
                      ⟨⟨0, Nat.sub_pos_of_lt hsm.lt⟩, Finset.mem_univ _⟩
                      (fun j : Fin (K' - K) ↦ yn ⟨K - 1 + j.1, by omega⟩)))
                  (supNormShiftDiff An 0 AFP 0 τ) ≤
                C₂ * γ ^ n * ε := by rfl

end Papers.arxiv_2405_07752
