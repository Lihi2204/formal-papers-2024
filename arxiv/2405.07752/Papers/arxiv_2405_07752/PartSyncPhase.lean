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
public import Papers.arxiv_2405_07752.PartSyncStability
public import Papers.arxiv_2405_07752.PartSyncInstability
public import Papers.arxiv_2405_07752.PartSyncFiringMap

/-!
# Phase-Shift Invariance and Periodic-Orbit Derivative Signs (Section 4.2–4.4)

This module formalizes the geometric and dynamical bridges needed for Theorem 4.4 (`STABPARTSYNC`)
of Bastien Fernandez and Matteo Tanzi, *Feedback-delay dependence of the stability of cluster
periodic orbits in populations of degrade-and-fire oscillators with common activator*
(`arXiv:2405.07752v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07752.norm_sub_packClusterState`: equivalence between the `Fin K → ℝ` sup
  norm and `max (prefixSupNorm ...) |a - a'|`.
* `Papers.arxiv_2405_07752.clusterReturnPhi_add`,
  `Papers.arxiv_2405_07752.returnPhi_rotateDistPow_semiconj`: cyclic rotation semiconjugacy of
  the smooth finite-dimensional return map `returnPhi`.
* `Papers.arxiv_2405_07752.isExpStableInSubspace_zero_iff_returnPhi`,
  `Papers.arxiv_2405_07752.isPartSyncFixedPoint_rotateDistPow`,
  `Papers.arxiv_2405_07752.isExpStableInSubspace_rotateDistPow_zero`: equivalence of Definition
  4.1(i) at `τ = 0` with contraction of `returnPhi`, and phase-shift invariance across rotated
  Poincaré sections `y_m = 0` (Section 4.2, lines 470–485).
* `Papers.arxiv_2405_07752.partSyncFixedPoint_zero_deriv_signs`: Rolle's theorem sign lemma
  establishing `Ȧ_m^{FP}(0⁺) > 0` and `Ȧ_m^{FP}(0⁻) < 0` at every cluster firing along a `τ = 0`
  partially synchronized periodic orbit (Section 4.4, lines 663–671).
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral Topology
open scoped NNReal

/-! ### 1. Packed-State Norm Bridges -/

/-- Norm bridge: on `Fin K → ℝ`, `‖packClusterState hK y a - packClusterState hK y' a'‖` equals
`max (prefixSupNorm (K - 1) _ (y - y')) |a - a'|`. -/
theorem norm_sub_packClusterState {K : ℕ} (hK : 0 < K) (y y' : Fin K → ℝ) (a a' : ℝ) :
    ‖packClusterState hK y a - packClusterState hK y' a'‖ =
      max (prefixSupNorm (K - 1) (Nat.sub_le K 1) (y - y')) |a - a'| := by
  have hrhs_nn : 0 ≤ max (prefixSupNorm (K - 1) (Nat.sub_le K 1) (y - y')) |a - a'| :=
    le_max_of_le_right (abs_nonneg _)
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun k ↦ ?_
    rw [Pi.sub_apply, packClusterState_apply, packClusterState_apply, Real.norm_eq_abs]
    by_cases hk : k.1 < K - 1
    · simp only [hk, ↓reduceIte]
      exact (abs_le_prefixSupNorm (Nat.sub_le K 1) (y - y') ⟨k.1, hk⟩).trans (le_max_left _ _)
    · simp only [hk, ↓reduceIte]; exact le_max_right _ _
  · rw [prefixSupNorm_le_iff _ (norm_nonneg _)]; intro j
    let k : Fin K := Fin.castLE (Nat.sub_le K 1) j
    have hk : k.1 < K - 1 := j.isLt
    have h1 := norm_le_pi_norm (packClusterState hK y a - packClusterState hK y' a') k
    rw [Pi.sub_apply, packClusterState_apply, packClusterState_apply, Real.norm_eq_abs] at h1
    simp only [hk, ↓reduceIte] at h1
    simpa [Pi.sub_apply] using h1
  · have h1 := norm_le_pi_norm (packClusterState hK y a - packClusterState hK y' a')
      ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
    have hnot : ¬ (K - 1 < K - 1) := lt_irrefl _
    rw [Pi.sub_apply, packClusterState_apply, packClusterState_apply, Real.norm_eq_abs] at h1
    simp only [hnot, ↓reduceIte] at h1
    exact h1

theorem norm_sub_eq_unpack_max {K : ℕ} (hK : 0 < K) (u u' : Fin K → ℝ) :
    ‖u - u'‖ =
      max (prefixSupNorm (K - 1) (Nat.sub_le K 1) (unpackClusterY u - unpackClusterY u'))
        |unpackClusterA hK u - unpackClusterA hK u'| := by
  conv_lhs => rw [← packClusterState_unpack hK u, ← packClusterState_unpack hK u']
  exact norm_sub_packClusterState hK (unpackClusterY u) (unpackClusterY u') _ _

theorem norm_sub_pack_left {K : ℕ} (hK : 0 < K) (u : Fin K → ℝ) (yFP : Fin K → ℝ) (aFP : ℝ) :
    ‖u - packClusterState hK yFP aFP‖ =
      max (prefixSupNorm (K - 1) (Nat.sub_le K 1) (unpackClusterY u - yFP))
        |unpackClusterA hK u - aFP| := by
  conv_lhs => rw [← packClusterState_unpack hK u]
  exact norm_sub_packClusterState hK (unpackClusterY u) yFP _ _

/-! ### 2. Cyclic Rotation Semiconjugacy of `returnPhi` -/

theorem rotateDistPow_add {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) (m n : ℕ) :
    rotateDistPow hK c (m + n) = rotateDistPow hK (rotateDistPow hK c m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, rotateDistPow_succ, rotateDistPow_succ, ih]

theorem clusterReturnPhi_add {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) (R β ν : ℝ)
    (m n : ℕ) (p : ℝ × (Fin K → ℝ)) :
    clusterReturnPhi hK c R β ν (m + n) p =
      clusterReturnPhi hK (rotateDistPow hK c m) R β ν n
        (p.1, clusterReturnPhi hK c R β ν m p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, clusterReturnPhi_succ, clusterReturnPhi_succ, ih, rotateDistPow_add]

theorem rotateDistPow_comp_K_sub {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {m : ℕ} (hm : m ≤ K) :
    rotateDistPow hK (rotateDistPow hK c m) (K - m) = c := by
  rw [← rotateDistPow_add, Nat.add_sub_cancel' hm, rotateDistPow_K]

/-- Semiconjugacy relating `returnPhi` on `rotateDistPow hK c m` to `returnPhi` on `c`. -/
theorem returnPhi_rotateDistPow_semiconj {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    (R β ν τ : ℝ) {m : ℕ} (hm : m ≤ K) :
    let H : (Fin K → ℝ) → (Fin K → ℝ) := fun u ↦ clusterReturnPhi hK c R β ν m (τ, u)
    let G : (Fin K → ℝ) → (Fin K → ℝ) :=
      fun w ↦ clusterReturnPhi hK (rotateDistPow hK c m) R β ν (K - m) (τ, w)
    (∀ u, G (H u) = returnPhi hK c R β ν τ u) ∧
      (∀ w, H (G w) = returnPhi hK (rotateDistPow hK c m) R β ν τ w) ∧
      (∀ n : ℕ, ∀ w,
        (returnPhi hK (rotateDistPow hK c m) R β ν τ)^[n + 1] w =
          H ((returnPhi hK c R β ν τ)^[n] (G w))) := by
  intro H G
  have hGH : ∀ u, G (H u) = returnPhi hK c R β ν τ u := fun u ↦ by
    dsimp [G, H]
    have h := clusterReturnPhi_add hK c R β ν m (K - m) (τ, u)
    dsimp only at h
    rw [Nat.add_sub_cancel' hm, ← returnPhi_def] at h
    exact h.symm
  have hHG : ∀ w, H (G w) = returnPhi hK (rotateDistPow hK c m) R β ν τ w := fun w ↦ by
    dsimp [H, G]
    have hadd := clusterReturnPhi_add hK (rotateDistPow hK c m) R β ν (K - m) m (τ, w)
    dsimp only at hadd
    rw [Nat.sub_add_cancel hm, ← returnPhi_def, rotateDistPow_comp_K_sub hK c hm] at hadd
    exact hadd.symm
  refine ⟨hGH, hHG, fun n w ↦ ?_⟩
  induction n with
  | zero => simpa using (hHG w).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply' (returnPhi hK (rotateDistPow hK c m) R β ν τ) (n + 1) w,
      ih, ← hHG, hGH, Function.iterate_succ_apply']

/-! ### 3. Exact `τ = 0` Correspondence with `IsExpStableInSubspace` & Phase-Shift Invariance -/

private theorem returnMapClusterIter_tau_zero_eq_returnPhi {N K : ℕ} (hK : 0 < K)
    (c : ClusterDist N K) {R β ν : ℝ} (hR : 0 < R) (hν : 0 < ν)
    {U : Set (Fin K → ℝ)} (hU : ∀ u ∈ U,
      unpackClusterY (returnPhi hK c R β ν 0 u) =
        returnMapClusterY c R β ν 0 (unpackClusterY u)
          (bwdLinearProfile β (clusterExpand c (unpackClusterY u)) (unpackClusterA hK u)) ∧
      returnMapClusterA c R β ν 0 (unpackClusterY u)
        (bwdLinearProfile β (clusterExpand c (unpackClusterY u)) (unpackClusterA hK u)) 0 =
        unpackClusterA hK (returnPhi hK c R β ν 0 u))
    {u : Fin K → ℝ} {A_init : ℝ → ℝ} (hA0_eq : A_init 0 = unpackClusterA hK u)
    {n : ℕ} (horb : ∀ j < n, (returnPhi hK c R β ν 0)^[j] u ∈ U)
    (horb_A : ∀ j < n, 0 ≤ unpackClusterA hK ((returnPhi hK c R β ν 0)^[j] u))
    (horb_y : ∀ j < n, ∀ k, 0 ≤ unpackClusterY ((returnPhi hK c R β ν 0)^[j] u) k) :
    (returnMapClusterIter c R β ν 0 n (unpackClusterY u, A_init)).1 =
        unpackClusterY ((returnPhi hK c R β ν 0)^[n] u) ∧
      (returnMapClusterIter c R β ν 0 n (unpackClusterY u, A_init)).2 0 =
        unpackClusterA hK ((returnPhi hK c R β ν 0)^[n] u) := by
  induction n with
  | zero =>
    rw [returnMapClusterIter_zero, Function.iterate_zero_apply]
    exact ⟨rfl, hA0_eq⟩
  | succ n ih =>
    obtain ⟨ihy, ihA⟩ := ih (fun j hj ↦ horb j (by omega)) (fun j hj ↦ horb_A j (by omega))
      (fun j hj ↦ horb_y j (by omega))
    let pₙ := returnMapClusterIter c R β ν 0 n (unpackClusterY u, A_init)
    let uₙ := (returnPhi hK c R β ν 0)^[n] u
    let bₙ := bwdLinearProfile β (clusterExpand c (unpackClusterY uₙ)) (unpackClusterA hK uₙ)
    have h0mem : (0 : ℝ) ∈ Icc (-(0 : ℝ)) 0 := ⟨neg_zero.le, le_rfl⟩
    have hbₙ_eq : ∀ s ∈ Icc (-(0 : ℝ)) 0, pₙ.2 s = bₙ s := fun s hs ↦ by
      obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
      rw [ihA]; dsimp [bₙ, uₙ]; rw [bwdLinearProfile_zero]
    have hyn_nn : ∀ k, 0 ≤ pₙ.1 k := ihy ▸ horb_y n (Nat.lt_succ_self n)
    have hAn_nn : ∀ s ∈ Icc (-(0 : ℝ)) 0, 0 ≤ pₙ.2 s := fun s hs ↦ by
      obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
      rw [ihA]; exact horb_A n (Nat.lt_succ_self n)
    have hcong := returnMapCluster_congr_A hK R β ν 0 hR hν.le le_rfl c hyn_nn hAn_nn hbₙ_eq
    have hstep := hU uₙ (horb n (Nat.lt_succ_self n))
    rw [returnMapClusterIter_succ, Function.iterate_succ_apply']
    refine ⟨?_, ?_⟩
    · dsimp only; rw [hcong.1, ihy, ← hstep.1]
    · dsimp only; rw [hcong.2 0 h0mem, ihy, hstep.2]

private theorem eventually_returnPhi_tau_zero_step {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    {yFP : Fin K → ℝ} {AFP : ℝ → ℝ} (hFP : IsPartSyncFixedPoint R β ν 0 hK c yFP AFP) :
    let uFP := packClusterState hK yFP (AFP 0)
    ∃ δ₀ > 0, ∀ u ∈ Metric.ball uFP δ₀,
      StrictAnti (unpackClusterY u) ∧
      0 < unpackClusterA hK u ∧
      (∀ k, 0 ≤ unpackClusterY u k) ∧
      unpackClusterY (returnPhi hK c R β ν 0 u) =
        returnMapClusterY c R β ν 0 (unpackClusterY u)
          (bwdLinearProfile β (clusterExpand c (unpackClusterY u)) (unpackClusterA hK u)) ∧
      returnMapClusterA c R β ν 0 (unpackClusterY u)
        (bwdLinearProfile β (clusterExpand c (unpackClusterY u)) (unpackClusterA hK u)) 0 =
        unpackClusterA hK (returnPhi hK c R β ν 0 u) := by
  intro uFP
  have hνβ := condOrder_lt_beta hR hβ hcond
  have hA0_pos : 0 < AFP 0 := hFP.A_pos hR hβ hν hνβ le_rfl hR 0 ⟨neg_zero.le, le_rfl⟩
  have hev := eventually_returnPhi_eq_returnMapCluster hK c hR hβ hν hcond hFP
  have hev_eq : ∀ᶠ u : Fin K → ℝ in 𝓝 uFP,
      unpackClusterY (returnPhi hK c R β ν 0 u) =
        returnMapClusterY c R β ν 0 (unpackClusterY u)
          (bwdLinearProfile β (clusterExpand c (unpackClusterY u)) (unpackClusterA hK u)) ∧
      returnMapClusterA c R β ν 0 (unpackClusterY u)
        (bwdLinearProfile β (clusterExpand c (unpackClusterY u)) (unpackClusterA hK u)) 0 =
        unpackClusterA hK (returnPhi hK c R β ν 0 u) := by
    have htend : Tendsto (fun u : Fin K → ℝ ↦ ((0 : ℝ), u)) (𝓝 uFP) (𝓝 ((0 : ℝ), uFP)) := by
      rw [nhds_prod_eq]; exact tendsto_const_nhds.prodMk tendsto_id
    filter_upwards [htend.eventually hev] with u hu
    obtain ⟨h1, h2⟩ := hu le_rfl
    have h0mem : (0 : ℝ) ∈ Icc (-(0 : ℝ)) 0 := ⟨neg_zero.le, le_rfl⟩
    have h20 := h2 0 h0mem; rw [bwdLinearProfile_zero] at h20
    exact ⟨h1, h20⟩
  have hy_cont : ∀ k : Fin K, Continuous (fun u : Fin K → ℝ ↦ unpackClusterY u k) := fun k ↦ by
    by_cases hk : k.1 < K - 1
    · simpa [unpackClusterY_apply, hk] using continuous_apply k
    · simpa [unpackClusterY_apply, hk] using continuous_const
  have hev_anti : ∀ᶠ u : Fin K → ℝ in 𝓝 uFP, StrictAnti (unpackClusterY u) := by
    have hpair : ∀ q : Fin K × Fin K,
        ∀ᶠ u : Fin K → ℝ in 𝓝 uFP,
          q.1 < q.2 → unpackClusterY u q.2 < unpackClusterY u q.1 := fun q ↦ by
      by_cases hlt : q.1 < q.2
      · have h0 : unpackClusterY uFP q.2 < unpackClusterY uFP q.1 := by
          dsimp only [uFP]
          rw [unpackClusterY_packClusterState hK hFP.last_zero]
          exact hFP.strictAnti hlt
        filter_upwards [(hy_cont q.2).continuousAt.eventually_lt (hy_cont q.1).continuousAt h0]
          with u hu _ using hu
      · exact Eventually.of_forall fun _ h ↦ absurd h hlt
    filter_upwards [eventually_all.mpr hpair] with u hu a b hab using hu (a, b) hab
  have hev_Apos : ∀ᶠ u : Fin K → ℝ in 𝓝 uFP, 0 < unpackClusterA hK u := by
    have hA_cont : Continuous (fun u : Fin K → ℝ ↦ unpackClusterA hK u) := by
      simp only [unpackClusterA_def]; exact continuous_apply _
    have h0 : 0 < unpackClusterA hK uFP := by
      dsimp only [uFP]; rw [unpackClusterA_packClusterState]; exact hA0_pos
    exact (continuousAt_const : ContinuousAt (fun _ : Fin K → ℝ ↦ (0 : ℝ)) uFP).eventually_lt
      hA_cont.continuousAt h0
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhds_iff.mp
    (hev_anti.and (hev_Apos.and hev_eq))
  refine ⟨δ₀, hδ₀_pos, fun u hu ↦ ?_⟩
  obtain ⟨hanti, hApos, hret⟩ := hball hu
  refine ⟨hanti, hApos, fun k ↦ ?_, hret.1, hret.2⟩
  have hle := hanti.antitone (show k ≤ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ from by
    change k.1 ≤ K - 1; omega)
  simpa using hle

/-- Equivalence between `IsExpStableInSubspace` at `τ = 0` and uniform exponential contraction
of `(returnPhi hK c R β ν 0)^[n]` in a ball around `uFP = packClusterState hK yFP (AFP 0)`. -/
theorem isExpStableInSubspace_zero_iff_returnPhi {R β ν : ℝ} {N K : ℕ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν) (hK : 0 < K)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) (AFP : ℝ → ℝ)
    (hFP : IsPartSyncFixedPoint R β ν 0 hK c yFP AFP) :
    let uFP := packClusterState hK yFP (AFP 0)
    IsExpStableInSubspace R β ν 0 hK c yFP AFP ↔
      ∃ δ > 0, ∃ C > 0, ∃ θ ∈ Ioo (0 : ℝ) 1,
        ∀ u ∈ Metric.closedBall uFP δ, ∀ n : ℕ,
          ‖(returnPhi hK c R β ν 0)^[n] u - uFP‖ ≤ C * θ ^ n * ‖u - uFP‖ := by
  intro uFP
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := eventually_returnPhi_tau_zero_step hK c hR hβ hν hcond hFP
  have hfix0 : returnPhi hK c R β ν 0 uFP = uFP :=
    (isPartSyncFixedPoint_zero_step_props hK c hR hβ hν hcond hFP).2
  constructor
  · intro hexp
    obtain ⟨ε₀, hε₀, C₂, hC₂, γ, hγ, hiter⟩ := (isExpStableInSubspace_iff hK c yFP AFP).mp hexp
    let C : ℝ := max C₂ 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let δ : ℝ := min (ε₀ / 2) (δ₀ / (2 * C))
    refine ⟨δ, by positivity, C, hC_pos, γ, hγ, fun u hu n ↦ ?_⟩
    rcases eq_or_lt_of_le (norm_nonneg (u - uFP)) with h0 | hu_pos
    · have hu_eq : u = uFP := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
      subst hu_eq
      rw [Function.IsFixedPt.iterate hfix0 n, sub_self, norm_zero, mul_zero]
    · have hu_lt_ε₀ : ‖u - uFP‖ < ε₀ :=
        (Metric.mem_closedBall.mp hu).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε₀))
      have hC_ball : ∀ j : ℕ, C * γ ^ j * ‖u - uFP‖ < δ₀ := fun j ↦ by
        have h1 : C * γ ^ j * ‖u - uFP‖ ≤ C * 1 * (δ₀ / (2 * C)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hγ.1.le hγ.2.le) hC_pos.le)
            ((Metric.mem_closedBall.mp hu).trans (min_le_right _ _)) (norm_nonneg _) (by positivity)
        have h2 : C * 1 * (δ₀ / (2 * C)) = δ₀ / 2 := by field_simp [hC_pos.ne']
        linarith
      have h0_mem : u ∈ Metric.ball uFP δ₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hle : ‖u - uFP‖ ≤ C * γ ^ 0 * ‖u - uFP‖ := by
          rw [pow_zero, mul_one]
          exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right C₂ 1)
        exact hle.trans_lt (hC_ball 0)
      have h0_props := hball u h0_mem
      let A_init : ℝ → ℝ := fun _ ↦ unpackClusterA hK u
      have hA_nn : ∀ s ∈ Icc (-(0 : ℝ)) 0, 0 ≤ A_init s := fun _ _ ↦ h0_props.2.1.le
      have hdist_u : max (prefixSupNorm (K - 1) (Nat.sub_le K 1) (unpackClusterY u - yFP))
          (supNormShiftDiff A_init 0 AFP 0 0) ≤ ‖u - uFP‖ := by
        rw [supNormShiftDiff_zero_tau, norm_sub_pack_left hK u yFP (AFP 0)]
      have hLip_u : LipschitzOnWith (Real.toNNReal (β * aMax R β ν)) A_init (Icc (-(0 : ℝ)) 0) :=
        lipschitzOnWith_singleton_zero _ _
      have hind : ∀ m : ℕ, ∀ j ≤ m,
          (returnPhi hK c R β ν 0)^[j] u ∈ Metric.ball uFP δ₀ ∧
            0 ≤ unpackClusterA hK ((returnPhi hK c R β ν 0)^[j] u) ∧
            (∀ k, 0 ≤ unpackClusterY ((returnPhi hK c R β ν 0)^[j] u) k) ∧
            ‖(returnPhi hK c R β ν 0)^[j] u - uFP‖ ≤ C * γ ^ j * ‖u - uFP‖ := by
        intro m; induction m with
        | zero =>
          intro j hj
          obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
          refine ⟨h0_mem, h0_props.2.1.le, h0_props.2.2.1, ?_⟩
          rw [Function.iterate_zero_apply, pow_zero, mul_one]
          exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
        | succ m ih =>
          intro j hj
          rcases Nat.lt_or_eq_of_le hj with hjm | rfl
          · exact ih j (Nat.lt_succ_iff.mp hjm)
          · have heq := returnMapClusterIter_tau_zero_eq_returnPhi hK c hR hν
              (U := Metric.ball uFP δ₀) (fun v hv ↦ (hball v hv).2.2.2) (A_init := A_init) rfl
              (fun i hi ↦ (ih i (Nat.lt_succ_iff.mp hi)).1)
              (fun i hi ↦ (ih i (Nat.lt_succ_iff.mp hi)).2.1)
              (fun i hi ↦ (ih i (Nat.lt_succ_iff.mp hi)).2.2.1)
            have hbd := hiter ‖u - uFP‖ ⟨hu_pos, hu_lt_ε₀⟩ (unpackClusterY u) A_init
              (unpackClusterY_last hK u) h0_props.2.2.1 hA_nn hLip_u hdist_u (m + 1)
            rw [supNormShiftDiff_zero_tau, heq.1, heq.2,
              ← norm_sub_pack_left hK _ yFP (AFP 0)] at hbd
            have hnorm_le : ‖(returnPhi hK c R β ν 0)^[m + 1] u - uFP‖ ≤
                C * γ ^ (m + 1) * ‖u - uFP‖ :=
              hbd.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left C₂ 1) (pow_nonneg hγ.1.le _))
                (norm_nonneg _))
            have hmem : (returnPhi hK c R β ν 0)^[m + 1] u ∈ Metric.ball uFP δ₀ := by
              rw [Metric.mem_ball, dist_eq_norm]; exact hnorm_le.trans_lt (hC_ball (m + 1))
            have hp := hball _ hmem
            exact ⟨hmem, hp.2.1.le, hp.2.2.1, hnorm_le⟩
      exact (hind n n le_rfl).2.2.2
  · rintro ⟨δ, hδ_pos, C, hC_pos, θ, hθ, hcontr⟩
    let C' := max C 1
    let ε₀ : ℝ := min δ (δ₀ / (2 * C'))
    refine (isExpStableInSubspace_iff hK c yFP AFP).mpr
      ⟨ε₀, by positivity, C, hC_pos, θ, hθ, ?_⟩
    intro ε hε y A_init hlast hy hA _ hdist n
    let u := packClusterState hK y (A_init 0)
    have hnorm_u : ‖u - uFP‖ ≤ ε := by
      dsimp only [u, uFP]
      rw [norm_sub_packClusterState hK y yFP]
      rwa [← supNormShiftDiff_zero_tau A_init AFP]
    have hu_mem : u ∈ Metric.closedBall uFP δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hnorm_u.trans (hε.2.le.trans (min_le_left _ _))
    have hC'_pos : (0 : ℝ) < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hmem_all : ∀ j : ℕ, (returnPhi hK c R β ν 0)^[j] u ∈ Metric.ball uFP δ₀ := fun j ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have hj := hcontr u hu_mem j
      have hC' : C * θ ^ j * ‖u - uFP‖ ≤ C' * 1 * (δ₀ / (2 * C')) :=
        mul_le_mul (mul_le_mul (le_max_left _ _) (pow_le_one₀ hθ.1.le hθ.2.le)
            (pow_nonneg hθ.1.le j) hC'_pos.le)
          (hnorm_u.trans (hε.2.le.trans (min_le_right _ _))) (norm_nonneg _)
          (mul_nonneg hC'_pos.le zero_le_one)
      have h2 : C' * 1 * (δ₀ / (2 * C')) = δ₀ / 2 := by field_simp [hC'_pos.ne']
      linarith
    have heq := returnMapClusterIter_tau_zero_eq_returnPhi hK c hR hν
      (U := Metric.ball uFP δ₀) (fun v hv ↦ (hball v hv).2.2.2)
      (A_init := A_init) (u := u) (n := n) (by dsimp [u]; rw [unpackClusterA_packClusterState])
      (fun j _ ↦ hmem_all j) (fun j _ ↦ (hball _ (hmem_all j)).2.1.le)
      (fun j _ ↦ (hball _ (hmem_all j)).2.2.1)
    have hyn : (returnMapClusterIter c R β ν 0 n (y, A_init)).1 =
        unpackClusterY ((returnPhi hK c R β ν 0)^[n] u) := by
      have h1 := heq.1; dsimp only [u] at h1
      rwa [unpackClusterY_packClusterState hK hlast] at h1
    have hAn : (returnMapClusterIter c R β ν 0 n (y, A_init)).2 0 =
        unpackClusterA hK ((returnPhi hK c R β ν 0)^[n] u) := by
      have h2 := heq.2; dsimp only [u] at h2
      rwa [unpackClusterY_packClusterState hK hlast] at h2
    rw [supNormShiftDiff_zero_tau, hyn, hAn, ← norm_sub_pack_left hK _ yFP (AFP 0)]
    exact (hcontr u hu_mem n).trans
      (mul_le_mul_of_nonneg_left hnorm_u (mul_nonneg hC_pos.le (pow_nonneg hθ.1.le n)))

private theorem meanConc_comp_perm {N : ℕ} (v : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    meanConc (v ∘ σ) = meanConc v := by
  rw [meanConc_def, meanConc_def, Function.comp_def, Equiv.sum_comp σ v]

private theorem dfTraj_comp_perm {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s)
    (σ : Equiv.Perm (Fin N)) :
    (∀ t, 0 ≤ t → dfTrajX R β ν τ (x₀ ∘ σ) A_init t = (dfTrajX R β ν τ x₀ A_init t) ∘ σ) ∧
      (∀ s, -τ ≤ s → dfTrajA R β ν τ (x₀ ∘ σ) A_init s = dfTrajA R β ν τ x₀ A_init s) := by
  have htr := isDFTrajectory_dfTraj (β := β) hN hR hν hτ hx₀ hA_init
  have htr' : IsDFTrajectory R β ν τ (x₀ ∘ σ) A_init
      (fun t ↦ (dfTrajX R β ν τ x₀ A_init t) ∘ σ) (dfTrajA R β ν τ x₀ A_init) :=
    { init_x := by ext i; exact congrFun htr.init_x (σ i)
      init_A := htr.init_A
      x_nonneg := fun t ht i ↦ htr.x_nonneg t ht (σ i)
      A_nonneg := htr.A_nonneg
      x_before_first := fun i t ht hle ↦ htr.x_before_first (σ i) t ht hle
      x_between_firings := fun i k t hgt hle ↦ htr.x_between_firings (σ i) k t hgt hle
      mean_integrable := fun t ht ↦ by
        simpa only [meanConc_comp_perm] using htr.mean_integrable t ht
      evol_A := fun t ht ↦ by
        simpa only [meanConc_comp_perm] using htr.evol_A t ht }
  obtain ⟨hx, hA⟩ := htr'.eq_dfTraj hN hR hν hτ
  exact ⟨fun t ht ↦ (hx t ht).symm, fun s hs ↦ (hA s hs).symm⟩

private theorem partSync_zero_orbit_props {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    {yFP : Fin K → ℝ} {AFP : ℝ → ℝ} (hFP : IsPartSyncFixedPoint R β ν 0 hK c yFP AFP) :
    let uFP := packClusterState hK yFP (AFP 0)
    ∀ m < K,
      unpackClusterA hK (clusterReturnPhi hK c R β ν m (0, uFP)) = AFP 0 ∧
      IsPartSyncFixedPoint R β ν 0 hK (rotateDistPow hK c m)
        (unpackClusterY (clusterReturnPhi hK c R β ν m (0, uFP))) (fun _ ↦ AFP 0) := by
  intro uFP
  have hN := c.N_pos hK
  have hνβ := condOrder_lt_beta hR hβ hcond
  have h0mem : (0 : ℝ) ∈ Icc (-(0 : ℝ)) 0 := ⟨neg_zero.le, le_rfl⟩
  have hA0_pos : 0 < AFP 0 := hFP.A_pos hR hβ hν hνβ le_rfl hR 0 h0mem
  have hA0_lt : AFP 0 < aMax R β ν := hFP.A_lt_aMax hR hβ hν hνβ le_rfl hR 0 h0mem
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le le_rfl
    (x₀ := clusterExpand c yFP) (clusterExpand_nonneg hFP.y_nonneg) hFP.A_nonneg_init
  have hLipNN : Real.toNNReal (β * aMax R β ν) =
      ⟨β * aMax R β ν, mul_nonneg hβ.le (aMax_pos hR hνβ).le⟩ :=
    Real.toNNReal_of_nonneg (mul_nonneg hβ.le (aMax_pos hR hνβ).le)
  have hord := firingMap_order_preserved hN hR hν hνβ hcond le_rfl htraj
    (clusterExpand_mem_Icc hFP.y_mem_box) hFP.A_mem_box (hLipNN ▸ hFP.A_lip)
    (by rw [clusterExpand_last hK hN, hFP.last_zero])
    (by rw [maxConc_clusterExpand hK, hFP.maxConc_eq]; simpa [returnTime_def] using
      hFP.max_lt_returnTime)
  have hA_const : ∀ k : Fin K, dfTrajA R β ν 0 (clusterExpand c yFP) AFP (yFP k) = AFP 0 := by
    intro k
    have hk := hord.2.1 (clusterRep c k)
    have hfix : dfTrajX R β ν 0 (clusterExpand c yFP) AFP (R + ν * AFP (-0)) (clusterRep c k) =
        yFP k := by
      have := congrFun hFP.fixed_y k
      simpa [returnMapClusterY_apply, returnMapTrajX_def, returnTime_def] using this
    rw [hfix, clusterExpand_clusterRep, sub_zero, neg_zero] at hk
    have : ν * (dfTrajA R β ν 0 (clusterExpand c yFP) AFP (yFP k) - AFP 0) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hν.ne')
  obtain ⟨hprops, hfix0⟩ := isPartSyncFixedPoint_zero_step_props hK c hR hβ hν hcond hFP
  have hstep_A : ∀ m < K,
      let u_m := clusterReturnPhi hK c R β ν m (0, uFP)
      let Tm := yFP ⟨K - 1 - m, by omega⟩
      unpackClusterA hK u_m = AFP 0 ∧
      (∀ k : Fin K, (hk : k.1 < K - 1 - m) →
        unpackClusterY u_m ⟨m + k.1, by omega⟩ = yFP k - Tm) ∧
      (∃ σ : Equiv.Perm (Fin N),
        dfTrajX R β ν 0 (clusterExpand c yFP) AFP Tm =
          fun i ↦ clusterExpand (rotateDistPow hK c m) (unpackClusterY u_m) (σ i)) := by
    intro m hm; induction m with
    | zero =>
      have hyu : unpackClusterY uFP = yFP := unpackClusterY_packClusterState hK hFP.last_zero _
      have hAu : unpackClusterA hK uFP = AFP 0 := unpackClusterA_packClusterState hK yFP _
      have hT0 : yFP ⟨K - 1 - 0, by omega⟩ = 0 := by simpa using hFP.last_zero
      refine ⟨by rw [clusterReturnPhi_zero]; exact hAu, fun k hk ↦ ?_, ⟨Equiv.refl _, ?_⟩⟩
      · have hidx : (⟨0 + k.1, by omega⟩ : Fin K) = k := Fin.ext (by dsimp; omega)
        rw [clusterReturnPhi_zero, hyu, hidx, hT0, sub_zero]
      · ext i
        rw [clusterReturnPhi_zero, rotateDistPow_zero, hT0,
          dfTrajX_of_nonpos _ _ _ _ _ _ le_rfl, hyu]; rfl
    | succ m ih =>
      obtain ⟨hm_A, hm_rem, σ, hm_Xeq⟩ := ih (by omega)
      have h2 : 2 ≤ K := by omega
      set u_m := clusterReturnPhi hK c R β ν m (0, uFP)
      set c_m := rotateDistPow hK c m
      set Tm := yFP ⟨K - 1 - m, by omega⟩
      set Tm1 := yFP ⟨K - 1 - (m + 1), by omega⟩
      obtain ⟨hm_anti, _, hm_max, _⟩ := hprops m (by omega)
      have hΔ_eq : firingStepTime hK c_m R β ν 0 u_m = Tm1 - Tm := by
        rw [firingStepTime_of_two_le hK h2]
        have hrem := hm_rem ⟨K - 1 - (m + 1), by omega⟩ (by dsimp; omega)
        have hidx : (⟨m + (K - 1 - (m + 1)), by omega⟩ : Fin K) = ⟨K - 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, unpackClusterY_apply] at hrem
        simpa [show K - 2 < K - 1 by omega] using hrem
      have hΔ_pos : 0 < Tm1 - Tm := sub_pos.mpr (hFP.strictAnti
        (by change K - 1 - (m + 1) < K - 1 - m; omega))
      have hstep := firingStepMap_eq_traj_step hK c_m hR hβ hν.le le_rfl hm_anti
        (fun s hs ↦ by
          obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
          rw [bwdLinearProfile_zero]
          exact (hprops m (by omega)).2.1.le)
        (by simpa [hm_A] using hm_max) (by rw [hΔ_eq]; exact hΔ_pos.le)
      have hsh := htraj.shift hR hν.le le_rfl (hFP.y_nonneg ⟨K - 1 - m, by omega⟩)
      obtain ⟨hshX, hshA⟩ := hsh.eq_dfTraj hN hR hν.le le_rfl
      have hym_nn : ∀ k, 0 ≤ unpackClusterY u_m k := fun k ↦ by
        have := hm_anti.antitone (show k ≤ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ from by
          change k.1 ≤ K - 1; omega)
        simpa using this
      have hcong := dfTraj_congr_on_Icc (β := β) hN hR hν.le le_rfl
        (x₀ := fun i ↦ clusterExpand c_m (unpackClusterY u_m) (σ i))
        (A₁ := fun s ↦ dfTrajA R β ν 0 (clusterExpand c yFP) AFP (s + Tm))
        (A₂ := fun s ↦ bwdLinearProfile β (clusterExpand c_m (unpackClusterY u_m))
          (unpackClusterA hK u_m) s)
        (fun i ↦ clusterExpand_nonneg hym_nn _)
        (fun s hs ↦ by
          obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
          rw [zero_add, hA_const _]; exact hA0_pos.le)
        (fun s hs ↦ by
          obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
          rw [zero_add, bwdLinearProfile_zero, hm_A, hA_const])
      obtain ⟨hpermX, hpermA⟩ := dfTraj_comp_perm (β := β) hN hR hν.le le_rfl
        (A_init := bwdLinearProfile β (clusterExpand c_m (unpackClusterY u_m))
          (unpackClusterA hK u_m))
        (clusterExpand_nonneg hym_nn)
        (fun s hs ↦ by
          obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
          rw [bwdLinearProfile_zero, hm_A]; exact hA0_pos.le) σ
      rw [Function.comp_def] at hpermX hpermA
      have hA_next : unpackClusterA hK (clusterReturnPhi hK c R β ν (m + 1) (0, uFP)) = AFP 0 := by
        have h1 := hshA (Tm1 - Tm) (by linarith [hΔ_pos])
        rw [hm_Xeq, show Tm1 - Tm + Tm = Tm1 by ring] at h1
        have h2' := h1.trans ((hcong.2 (Tm1 - Tm) (by linarith [hΔ_pos])).trans
          (hpermA (Tm1 - Tm) (by linarith [hΔ_pos])))
        rw [← hΔ_eq] at h2'
        have hs0 := hstep.2.2 0 h0mem
        rw [add_zero, bwdLinearProfile_zero] at hs0
        rw [clusterReturnPhi_succ, ← hs0, ← h2']
        exact hA_const ⟨K - 1 - (m + 1), by omega⟩
      have hX_next : dfTrajX R β ν 0 (clusterExpand c yFP) AFP Tm1 =
          fun i ↦ clusterExpand (rotateDistPow hK c (m + 1))
            (unpackClusterY (clusterReturnPhi hK c R β ν (m + 1) (0, uFP)))
            (permRotate hK c_m (σ i)) := by
        have h1 := hshX (Tm1 - Tm) hΔ_pos.le
        rw [hm_Xeq, show Tm1 - Tm + Tm = Tm1 by ring] at h1
        rw [h1, hcong.1 (Tm1 - Tm) hΔ_pos.le, hpermX (Tm1 - Tm) hΔ_pos.le, ← hΔ_eq]
        ext i; change dfTrajX R β ν 0 (clusterExpand c_m (unpackClusterY u_m)) _ _ (σ i) = _
        rw [hstep.2.1]; dsimp only
        rw [← rotateDistPow_succ, clusterReturnPhi_succ]
      refine ⟨hA_next, fun k hk ↦ ?_, σ.trans (permRotate hK c_m), hX_next⟩
      have hlt : m + 1 + k.1 < K - 1 := by omega
      have hne0 : m + 1 + k.1 ≠ 0 := by omega
      have hΔ_eq' : clusterReturnPhi hK c R β ν m (0, uFP) ⟨K - 2, by omega⟩ = Tm1 - Tm := by
        change u_m ⟨K - 2, by omega⟩ = Tm1 - Tm
        rw [← firingStepTime_of_two_le hK h2 c_m R β ν 0 u_m, hΔ_eq]
      simp only [clusterReturnPhi_succ, unpackClusterY_apply, hlt, ↓reduceIte,
        firingStepMap_apply, h2, ↓reduceDIte, hne0, hΔ_eq']
      have hrem := hm_rem k (by omega)
      have hlt' : m + k.1 < K - 1 := by omega
      have hidx : (⟨m + 1 + k.1 - 1, by omega⟩ : Fin K) = ⟨m + k.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; simp only [unpackClusterY_apply, hlt', ↓reduceIte] at hrem
      change clusterReturnPhi hK c R β ν m (0, uFP) ⟨m + k.1, _⟩ = yFP k - Tm at hrem
      linarith
  intro m hm
  set u_m := clusterReturnPhi hK c R β ν m (0, uFP)
  set c_m := rotateDistPow hK c m
  obtain ⟨hm_A, _, _⟩ := hstep_A m hm
  obtain ⟨hm_anti, _, hm_max, _⟩ := hprops m hm
  have hsem := returnPhi_rotateDistPow_semiconj hK c R β ν 0 (le_of_lt hm)
  have hu_m_fix : returnPhi hK c_m R β ν 0 u_m = u_m := by
    have hGu : clusterReturnPhi hK c_m R β ν (K - m) (0, u_m) = uFP := by
      have h0 := hsem.1 uFP
      dsimp only at h0
      rwa [hfix0] at h0
    have h1 := hsem.2.1 u_m
    dsimp only at h1
    rw [hGu] at h1
    exact h1.symm
  have hvalid : ∀ j < K,
      let u_j := clusterReturnPhi hK c_m R β ν j (0, u_m)
      let c_j := rotateDistPow hK c_m j
      StrictAnti (unpackClusterY u_j) ∧
      (∀ s ∈ Icc (-(0 : ℝ)) 0, 0 ≤ bwdLinearProfile β
        (clusterExpand c_j (unpackClusterY u_j)) (unpackClusterA hK u_j) s) ∧
      unpackClusterY u_j ⟨0, hK⟩ <
        R + ν * bwdAffineEval β (clusterPrefixMean hK c_j u_j) 0 (unpackClusterA hK u_j) ∧
      0 ≤ firingStepTime hK c_j R β ν 0 u_j := fun j hj ↦ by
    have hu_j_eq : clusterReturnPhi hK c_m R β ν j (0, u_m) =
        clusterReturnPhi hK c R β ν (m + j) (0, uFP) :=
      (clusterReturnPhi_add hK c R β ν m j (0, uFP)).symm
    have hc_j_eq : rotateDistPow hK c_m j = rotateDistPow hK c (m + j) :=
      (rotateDistPow_add hK c m j).symm
    have hred : clusterReturnPhi hK c R β ν (m + j) (0, uFP) =
        clusterReturnPhi hK c R β ν ((m + j) % K) (0, uFP) ∧
        rotateDistPow hK c (m + j) = rotateDistPow hK c ((m + j) % K) := by
      by_cases hlt : m + j < K
      · rw [Nat.mod_eq_of_lt hlt]; exact ⟨rfl, rfl⟩
      · have hge : K ≤ m + j := by omega
        have hlt2 : m + j - K < K := by omega
        have heq_add : m + j = K + (m + j - K) := by omega
        have hmod : (m + j) % K = m + j - K := by
          conv_lhs => rw [heq_add, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
        rw [hmod]
        constructor
        · conv_lhs => rw [heq_add]
          rw [clusterReturnPhi_add, rotateDistPow_K]
          dsimp only; rw [← returnPhi_def, hfix0]
        · conv_lhs => rw [heq_add]
          rw [rotateDistPow_add, rotateDistPow_K]
    obtain ⟨hj_anti, hj_A, hj_max, hj_Δ⟩ := hprops ((m + j) % K) (Nat.mod_lt _ hK)
    rw [hu_j_eq, hc_j_eq, hred.1, hred.2]
    refine ⟨hj_anti, fun s hs ↦ ?_, ?_, hj_Δ.le⟩
    · obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
      rw [bwdLinearProfile_zero]; exact hj_A.le
    · simpa [bwdAffineEval_zero_tau] using hj_max
  have hret := returnPhi_eq_returnMapCluster hK c_m hR hβ hν.le le_rfl (u := u_m) hvalid
  have hA_eq : ∀ s ∈ Icc (-(0 : ℝ)) 0,
      bwdLinearProfile β (clusterExpand c_m (unpackClusterY u_m)) (unpackClusterA hK u_m) s =
        (fun _ ↦ AFP 0) s := fun s hs ↦ by
    obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
    rw [bwdLinearProfile_zero, hm_A]
  have hym_nn : ∀ k, 0 ≤ unpackClusterY u_m k := fun k ↦ by
    have := hm_anti.antitone (show k ≤ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ from by
      change k.1 ≤ K - 1; omega)
    simpa using this
  have hcong := returnMapCluster_congr_A hK R β ν 0 hR hν.le le_rfl c_m hym_nn
    (fun s hs ↦ by rw [hA_eq s hs]; exact hA0_pos.le) hA_eq
  have hy_fixed : returnMapClusterY c_m R β ν 0 (unpackClusterY u_m) (fun _ ↦ AFP 0) =
      unpackClusterY u_m := by
    rw [← hcong.1, ← hret.1, hu_m_fix]
  have hA_fixed : ∀ s ∈ Icc (-(0 : ℝ)) 0,
      returnMapClusterA c_m R β ν 0 (unpackClusterY u_m) (fun _ ↦ AFP 0) s = AFP 0 := fun s hs ↦ by
    obtain rfl : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
    rw [← hcong.2 0 h0mem, hret.2 0 h0mem, hu_m_fix, bwdLinearProfile_zero, hm_A]
  refine ⟨hm_A, {
    last_zero := unpackClusterY_last hK u_m
    strictAnti := hm_anti
    y_mem_box := fun k ↦ by
      have hle : unpackClusterY u_m k ≤ unpackClusterY u_m ⟨0, hK⟩ :=
        hm_anti.antitone (Nat.zero_le k.1)
      have hlt_R : unpackClusterY u_m ⟨0, hK⟩ < R + ν * aMax R β ν := by
        have := hm_max; rw [hm_A] at this; linarith [mul_le_mul_of_nonneg_left hA0_lt.le hν.le]
      exact ⟨hym_nn k, hle.trans hlt_R.le⟩
    A_mem_box := fun _ _ ↦ ⟨hA0_pos.le, hA0_lt.le⟩
    A_lip := lipschitzOnWith_singleton_zero _ _
    max_lt_returnTime := by rw [returnTime_def, ← hm_A]; exact hm_max
    fixed_y := hy_fixed
    fixed_A := hA_fixed }⟩

/-- Rotated fixed points `(rotateDistPow hK c m, unpackClusterY u_m, fun _ ↦ AFP 0)` along a
`τ = 0` periodic orbit (`m < K`). -/
theorem isPartSyncFixedPoint_rotateDistPow {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    {yFP : Fin K → ℝ} {AFP : ℝ → ℝ} (hFP : IsPartSyncFixedPoint R β ν 0 hK c yFP AFP) (m : Fin K) :
    let uFP := packClusterState hK yFP (AFP 0)
    let u_m := clusterReturnPhi hK c R β ν m.1 (0, uFP)
    unpackClusterA hK u_m = AFP 0 ∧
      IsPartSyncFixedPoint R β ν 0 hK (rotateDistPow hK c m.1) (unpackClusterY u_m)
        (fun _ ↦ AFP 0) :=
  partSync_zero_orbit_props hK c hR hβ hν hcond hFP m.1 m.isLt

/-- **Phase-shift invariance at `τ = 0` (Section 4.2, lines 470–485)**: exponential stability inside
the proper partially synchronized subspace is invariant under cycling to any cluster firing phase
`m : Fin K` (`rotateDistPow hK c m.1`). -/
theorem isExpStableInSubspace_rotateDistPow_zero {R β ν : ℝ} {N K : ℕ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν) (hK : 0 < K)
    (c : ClusterDist N K) (yFP : Fin K → ℝ) (AFP : ℝ → ℝ)
    (hFP : IsPartSyncFixedPoint R β ν 0 hK c yFP AFP)
    (hexp : IsExpStableInSubspace R β ν 0 hK c yFP AFP) (m : Fin K) :
    let uFP := packClusterState hK yFP (AFP 0)
    let u_m := clusterReturnPhi hK c R β ν m.1 (0, uFP)
    IsExpStableInSubspace R β ν 0 hK (rotateDistPow hK c m.1) (unpackClusterY u_m)
      (fun _ ↦ AFP 0) := by
  intro uFP u_m
  obtain ⟨hm_A, hFP_m⟩ := isPartSyncFixedPoint_rotateDistPow hK c hR hβ hν hcond hFP m
  have hu_m_pack : packClusterState hK (unpackClusterY u_m) (AFP 0) = u_m := by
    rw [← hm_A, packClusterState_unpack]
  have hiff := isExpStableInSubspace_zero_iff_returnPhi hR hβ hν hcond hK
    (rotateDistPow hK c m.1) (unpackClusterY u_m) (fun _ ↦ AFP 0) hFP_m
  dsimp only at hiff
  rw [hiff, hu_m_pack]
  obtain ⟨δ, hδ_pos, C, hC_pos, θ, hθ, hcontr⟩ :=
    (isExpStableInSubspace_zero_iff_returnPhi hR hβ hν hcond hK c yFP AFP hFP).mp hexp
  have hsem := returnPhi_rotateDistPow_semiconj hK c R β ν 0 (le_of_lt m.isLt)
  set H : (Fin K → ℝ) → (Fin K → ℝ) := fun u ↦ clusterReturnPhi hK c R β ν m.1 (0, u)
  set G : (Fin K → ℝ) → (Fin K → ℝ) :=
    fun w ↦ clusterReturnPhi hK (rotateDistPow hK c m.1) R β ν (K - m.1) (0, w)
  have hfix0 : returnPhi hK c R β ν 0 uFP = uFP :=
    (isPartSyncFixedPoint_zero_step_props hK c hR hβ hν hcond hFP).2
  have hGu_m : G u_m = uFP := by
    have h0 := hsem.1 uFP
    rw [hfix0] at h0
    exact h0
  have hH_cd : ContDiff ℝ ⊤ H :=
    (contDiff_clusterReturnPhi hK c R β ν m.1).comp (contDiff_const.prodMk contDiff_id)
  have hG_cd : ContDiff ℝ ⊤ G :=
    (contDiff_clusterReturnPhi hK (rotateDistPow hK c m.1) R β ν (K - m.1)).comp
      (contDiff_const.prodMk contDiff_id)
  obtain ⟨LH, hLH_bd⟩ := (isCompact_closedBall uFP 1).exists_bound_of_continuousOn
    (hH_cd.continuous_fderiv (by simp)).continuousOn
  obtain ⟨LG, hLG_bd⟩ := (isCompact_closedBall u_m 1).exists_bound_of_continuousOn
    (hG_cd.continuous_fderiv (by simp)).continuousOn
  let LH' : ℝ≥0 := ⟨max LH 1, le_trans zero_le_one (le_max_right _ _)⟩
  let LG' : ℝ≥0 := ⟨max LG 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hH_lip : LipschitzOnWith LH' H (Metric.closedBall uFP 1) :=
    (convex_closedBall uFP 1).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x _ ↦ (hH_cd.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx ↦ show ‖fderiv ℝ H x‖ ≤ (LH' : ℝ) from
        (hLH_bd x hx).trans (le_max_left LH 1))
  have hG_lip : LipschitzOnWith LG' G (Metric.closedBall u_m 1) :=
    (convex_closedBall u_m 1).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x _ ↦ (hG_cd.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx ↦ show ‖fderiv ℝ G x‖ ≤ (LG' : ℝ) from
        (hLG_bd x hx).trans (le_max_left LG 1))
  have hLG_pos' : 0 < (LG' : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r_G : ℝ := min 1 ((min δ 1) / (max C 1 * (LG' : ℝ)))
  have hrG_pos : 0 < r_G := by positivity
  let C_tot : ℝ := max 1 (((LH' : ℝ) * C * (LG' : ℝ)) / θ)
  refine ⟨r_G, hrG_pos, C_tot, lt_of_lt_of_le zero_lt_one (le_max_left _ _), θ, hθ,
    fun w hw n ↦ ?_⟩
  cases n with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  | succ n =>
    have hw1 : w ∈ Metric.closedBall u_m 1 :=
      Metric.closedBall_subset_closedBall (min_le_left _ _) hw
    have hGw_dist : ‖G w - uFP‖ ≤ (LG' : ℝ) * ‖w - u_m‖ := by
      rw [← hGu_m, ← dist_eq_norm, ← dist_eq_norm]
      exact hG_lip.dist_le_mul w hw1 u_m (Metric.mem_closedBall_self zero_le_one)
    have hGw_mem : G w ∈ Metric.closedBall uFP δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : (LG' : ℝ) * ‖w - u_m‖ ≤ (LG' : ℝ) * ((min δ 1) / (max C 1 * (LG' : ℝ))) :=
        mul_le_mul_of_nonneg_left ((Metric.mem_closedBall.mp hw).trans (min_le_right _ _))
          hLG_pos'.le
      have h2 : (LG' : ℝ) * ((min δ 1) / (max C 1 * (LG' : ℝ))) = (min δ 1) / max C 1 := by
        field_simp [hLG_pos'.ne']
      exact hGw_dist.trans (h1.trans (h2.trans_le ((div_le_self (by positivity)
        (le_max_right C 1)).trans (min_le_left _ _))))
    have hΦ_dist : ‖(returnPhi hK c R β ν 0)^[n] (G w) - uFP‖ ≤ C * θ ^ n * ‖G w - uFP‖ :=
      hcontr (G w) hGw_mem n
    have hmaxC : (0 : ℝ) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hCθ_nn : 0 ≤ C * θ ^ n := mul_nonneg hC_pos.le (pow_nonneg hθ.1.le n)
    have hΦ_mem : (returnPhi hK c R β ν 0)^[n] (G w) ∈ Metric.closedBall uFP 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hC1 : C * θ ^ n * ‖G w - uFP‖ ≤ max C 1 * 1 * ((min δ 1) / max C 1) := by
        refine mul_le_mul (mul_le_mul (le_max_left _ _) (pow_le_one₀ hθ.1.le hθ.2.le)
            (pow_nonneg hθ.1.le n) hmaxC.le) ?_ (norm_nonneg _)
            (mul_nonneg hmaxC.le zero_le_one)
        have h1 : (LG' : ℝ) * ‖w - u_m‖ ≤ (LG' : ℝ) * ((min δ 1) / (max C 1 * (LG' : ℝ))) :=
          mul_le_mul_of_nonneg_left ((Metric.mem_closedBall.mp hw).trans (min_le_right _ _))
            hLG_pos'.le
        have h2 : (LG' : ℝ) * ((min δ 1) / (max C 1 * (LG' : ℝ))) = (min δ 1) / max C 1 := by
          field_simp [hLG_pos'.ne']
        exact hGw_dist.trans (h1.trans h2.le)
      have h2 : max C 1 * 1 * ((min δ 1) / max C 1) = min δ 1 := by field_simp [hmaxC.ne']
      exact hΦ_dist.trans (hC1.trans (h2.trans_le (min_le_right _ _)))
    have hHu : H uFP = u_m := rfl
    rw [hsem.2.2 n w, ← hHu]
    have hH_dist : ‖H ((returnPhi hK c R β ν 0)^[n] (G w)) - H uFP‖ ≤
        (LH' : ℝ) * ‖(returnPhi hK c R β ν 0)^[n] (G w) - uFP‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hH_lip.dist_le_mul _ hΦ_mem uFP (Metric.mem_closedBall_self zero_le_one)
    calc
      ‖H ((returnPhi hK c R β ν 0)^[n] (G w)) - H uFP‖
          ≤ (LH' : ℝ) * (C * θ ^ n * ((LG' : ℝ) * ‖w - u_m‖)) :=
        hH_dist.trans (mul_le_mul_of_nonneg_left
          (hΦ_dist.trans (mul_le_mul_of_nonneg_left hGw_dist hCθ_nn)) LH'.2)
      _ = (((LH' : ℝ) * C * (LG' : ℝ)) / θ) * θ ^ (n + 1) * ‖w - u_m‖ := by
        rw [pow_succ]; field_simp [hθ.1.ne']
      _ ≤ C_tot * θ ^ (n + 1) * ‖w - u_m‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hθ.1.le _)) (norm_nonneg _)

/-! ### 4. Algebraic Forward Mean Identity and Rolle Derivative Sign Lemma -/

theorem clusterPrefixMean_firingStepMap {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    (R β ν τ : ℝ) (u : Fin K → ℝ) :
    let m₀ := clusterPrefixMean hK c u
    let rVal := R + ν * bwdAffineEval β m₀ τ (unpackClusterA hK u)
    let mFwd := m₀ + (c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) / (N : ℝ) * rVal
    let Δt := firingStepTime hK c R β ν τ u
    clusterPrefixMean hK (rotateDist hK c) (firingStepMap hK c R β ν τ u) = mFwd - Δt := by
  intro m₀ rVal mFwd Δt
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (c.N_pos hK).ne'
  rw [clusterPrefixMean_def]
  by_cases h2 : 2 ≤ K
  · have hΔ_eq : Δt = u ⟨K - 2, by omega⟩ := firingStepTime_of_two_le hK h2 c R β ν τ u
    let e := rotateFinEquiv hK
    rw [← Equiv.sum_comp e.symm]
    have hterm : ∀ j : Fin K,
        (if (e.symm j).1 < K - 1 then
          ((rotateDist hK c).sizes (e.symm j) : ℝ) * firingStepMap hK c R β ν τ u (e.symm j)
        else 0) =
        ((if j.1 < K - 1 then (c.sizes j : ℝ) * u j
          else (c.sizes j : ℝ) * rVal) - (c.sizes j : ℝ) * Δt) := fun j ↦ by
      have hsz : (rotateDist hK c).sizes (e.symm j) = c.sizes j := by
        rw [rotateDist_sizes]
        exact congrArg c.sizes (Fin.ext <| by
          dsimp only
          rw [rotateFinEquiv_symm_apply_val]
          by_cases hlast : j.1 + 1 < K
          · rw [Nat.mod_eq_of_lt hlast, show j.1 + 1 + K - 1 = j.1 + K by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          · have hj : j.1 + 1 = K := by omega
            rw [hj, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hK Nat.one_pos)]; omega)
      rw [hsz]
      by_cases hj2 : j.1 < K - 2
      · have hval : (e.symm j).1 = j.1 + 1 := by
          rw [rotateFinEquiv_symm_apply_val, Nat.mod_eq_of_lt (by omega)]
        have h1 : j.1 + 1 < K - 1 := by omega
        have hne0 : j.1 + 1 ≠ 0 := by omega
        have hjl : j.1 < K - 1 := by omega
        simp only [hval, h1, hjl, ↓reduceIte, firingStepMap_apply, h2, ↓reduceDIte, hne0]
        have hfin : (⟨j.1 + 1 - 1, by omega⟩ : Fin K) = j := Fin.ext rfl
        rw [hfin, hΔ_eq]; ring
      · by_cases hjeq : j.1 = K - 2
        · have hnot : ¬ (e.symm j).1 < K - 1 := by
            rw [rotateFinEquiv_symm_apply_val, hjeq, show K - 2 + 1 = K - 1 by omega,
              Nat.mod_eq_of_lt (Nat.sub_lt hK Nat.one_pos)]
            exact lt_irrefl _
          have hjl : j.1 < K - 1 := by omega
          have hfin : j = ⟨K - 2, by omega⟩ := Fin.ext hjeq
          simp only [hnot, hjl, ↓reduceIte]
          rw [hfin, hΔ_eq]; ring
        · have hj_last : j.1 = K - 1 := by have := j.isLt; omega
          have hval : (e.symm j).1 = 0 := by
            rw [rotateFinEquiv_symm_apply_val, hj_last, Nat.sub_add_cancel hK, Nat.mod_self]
          have hlt0 : 0 < K - 1 := by omega
          have hnot : ¬ j.1 < K - 1 := by omega
          simp only [hval, hlt0, hnot, ↓reduceIte, firingStepMap_apply, h2, ↓reduceDIte]
          dsimp [rVal, m₀]; rw [hΔ_eq]; ring
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsplit : (∑ j : Fin K, if j.1 < K - 1 then (c.sizes j : ℝ) * u j
          else (c.sizes j : ℝ) * rVal) =
        (∑ j : Fin K, if j.1 < K - 1 then (c.sizes j : ℝ) * u j else 0) +
          (c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) * rVal := by
      have h1 : ∀ j : Fin K, (if j.1 < K - 1 then (c.sizes j : ℝ) * u j
            else (c.sizes j : ℝ) * rVal) =
          (if j.1 < K - 1 then (c.sizes j : ℝ) * u j else 0) +
            (if j = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ then (c.sizes j : ℝ) * rVal else 0) := by
        intro j; by_cases hj : j.1 < K - 1
        · have hne : j ≠ ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hj, hne]
        · have heq : j = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
          simp [heq]
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsumN : (∑ j : Fin K, (c.sizes j : ℝ)) = (N : ℝ) := by exact_mod_cast c.sum_eq
    rw [hsplit, hsumN]; dsimp [mFwd, m₀]; rw [clusterPrefixMean_def]; field_simp [hN0]
  · have hK1 : K = 1 := by omega
    subst hK1
    have hsz : c.sizes ⟨0, Nat.one_pos⟩ = N := by simpa using c.sum_eq
    have hΔ_eq : Δt = rVal := firingStepTime_of_one Nat.one_pos rfl c R β ν τ u
    simp only [Nat.sub_self, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, zero_div, mFwd,
      m₀, clusterPrefixMean_def, hsz, div_self hN0, one_mul, zero_add, hΔ_eq, sub_self]

/-- **Rolle derivative sign lemma (Section 4.4, lines 663–671)**: along any `τ = 0` partially
synchronized fixed point `hFP`, at every cluster firing phase `m : Fin K`, the forward mean
concentration immediately after firing satisfies `mFwd_m - β A^{FP}(0) > 0` (`Ȧ_m(0⁺) > 0`), and
the mean concentration immediately before firing satisfies `clusterPrefixMean ... u_m - β A^{FP}(0)
< 0` (`Ȧ_m(0⁻) < 0`). -/
theorem partSyncFixedPoint_zero_deriv_signs {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν) (hcond : condOrder R β ν)
    {yFP : Fin K → ℝ} {AFP : ℝ → ℝ} (hFP : IsPartSyncFixedPoint R β ν 0 hK c yFP AFP) :
    let uFP := packClusterState hK yFP (AFP 0)
    ∀ m : Fin K,
      let u_m := clusterReturnPhi hK c R β ν m.1 (0, uFP)
      let c_m := rotateDistPow hK c m.1
      let mFwd_m := clusterPrefixMean hK c_m u_m +
        (c_m.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) / (N : ℝ) * (R + ν * AFP 0)
      0 < mFwd_m - β * AFP 0 ∧ clusterPrefixMean hK c_m u_m - β * AFP 0 < 0 := by
  intro uFP
  obtain ⟨hprops, hfix0⟩ := isPartSyncFixedPoint_zero_step_props hK c hR hβ hν hcond hFP
  have hstep_signs : ∀ j < K,
      let u_j := clusterReturnPhi hK c R β ν j (0, uFP)
      let c_j := rotateDistPow hK c j
      let mFwd_j := clusterPrefixMean hK c_j u_j +
        (c_j.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) / (N : ℝ) * (R + ν * AFP 0)
      let u_next := clusterReturnPhi hK c R β ν (j + 1) (0, uFP)
      let c_next := rotateDistPow hK c (j + 1)
      0 < mFwd_j - β * AFP 0 ∧ clusterPrefixMean hK c_next u_next - β * AFP 0 < 0 := by
    intro j hj
    set u_j := clusterReturnPhi hK c R β ν j (0, uFP)
    set c_j := rotateDistPow hK c j
    set m₀ := clusterPrefixMean hK c_j u_j
    set rVal := R + ν * AFP 0
    set mFwd_j := m₀ + (c_j.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : ℝ) / (N : ℝ) * rVal
    set Δt := firingStepTime hK c_j R β ν 0 u_j
    set u_next := clusterReturnPhi hK c R β ν (j + 1) (0, uFP)
    set c_next := rotateDistPow hK c (j + 1)
    have hjA : unpackClusterA hK u_j = AFP 0 :=
      (partSync_zero_orbit_props hK c hR hβ hν hcond hFP j hj).1
    have hnextA : unpackClusterA hK u_next = AFP 0 := by
      by_cases hlt : j + 1 < K
      · exact (partSync_zero_orbit_props hK c hR hβ hν hcond hFP (j + 1) hlt).1
      · have heq : j + 1 = K := by omega
        dsimp [u_next]; rw [heq, ← returnPhi_def, hfix0]
        exact unpackClusterA_packClusterState hK yFP (AFP 0)
    have hΔ_pos : 0 < Δt := (hprops j hj).2.2.2
    let g : ℝ → ℝ := fun t ↦ phiFlow β (fun s ↦ mFwd_j - s) t (AFP 0)
    have hg0 : g 0 = AFP 0 := by simp [g]
    have hgΔ : g Δt = AFP 0 := by
      rw [← hnextA]
      dsimp [g, u_next]; rw [clusterReturnPhi_succ]
      change phiFlow β (fun s ↦ mFwd_j - s) Δt (AFP 0) =
        unpackClusterA hK (firingStepMap hK c_j R β ν 0 u_j)
      rw [phiFlow_affine_eq_fwdAffineEval hβ.ne']
      by_cases h2 : 2 ≤ K
      · have hne : K - 1 ≠ 0 := by omega
        have hnot : ¬ (K - 1 < K - 1) := lt_irrefl _
        have hΔ' : Δt = u_j ⟨K - 2, by omega⟩ := firingStepTime_of_two_le hK h2 c_j R β ν 0 u_j
        rw [unpackClusterA_def, firingStepMap_apply]
        simp only [h2, hne, hnot, ↓reduceDIte, ↓reduceIte]
        rw [bwdAffineEval_zero_tau, hjA, ← hΔ']
      · have hK1 : K = 1 := by omega
        have hΔ' : Δt = R + ν * AFP 0 := by
          simpa [bwdAffineEval_zero_tau, hjA] using firingStepTime_of_one hK hK1 c_j R β ν 0 u_j
        rw [unpackClusterA_def, firingStepMap_apply]
        simp only [h2, ↓reduceDIte]
        rw [bwdAffineEval_zero_tau, hjA, hΔ']
    let dg : ℝ → ℝ := fun t ↦ (mFwd_j - t) - β * g t
    have hgd : ∀ t : ℝ, HasDerivAt g (dg t) t := fun t ↦ by
      have hint : IntervalIntegrable (fun s ↦ Real.exp (β * s) * (mFwd_j - s)) volume 0 t :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_const.sub continuous_id)).intervalIntegrable 0 t
      exact hasDerivAt_phiFlow_of_continuousOn hint isOpen_univ (mem_univ t)
        (continuous_const.sub continuous_id).continuousOn
    have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hgd t).continuousAt
    obtain ⟨t_star, ht_mem, hdg_zero⟩ :=
      exists_hasDerivAt_eq_zero hΔ_pos hg_cont.continuousOn (hg0.trans hgΔ.symm)
        fun t _ ↦ hgd t
    let h : ℝ → ℝ := fun t ↦ Real.exp (β * t) * dg t
    have hhd : ∀ t : ℝ, HasDerivAt h (-Real.exp (β * t)) t := fun t ↦ by
      have hd_exp : HasDerivAt (fun w ↦ Real.exp (β * w)) (Real.exp (β * t) * β) t :=
        ((hasDerivAt_id' t).const_mul β).exp.congr_deriv (by ring)
      have hd_dg : HasDerivAt dg (-1 - β * dg t) t :=
        ((hasDerivAt_const t mFwd_j).sub (hasDerivAt_id' t)).sub ((hgd t).const_mul β)
          |>.congr_deriv (by ring)
      refine (hd_exp.mul hd_dg).congr_deriv ?_
      dsimp [dg]; ring
    have hh_anti : StrictAnti h := by
      intro a b hab
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun w ↦ -Real.exp (β * w)) hab
        (Continuous.continuousOn (continuous_iff_continuousAt.mpr fun t ↦ (hhd t).continuousAt))
        fun w _ ↦ hhd w
      have hneg : (h b - h a) / (b - a) < 0 := by
        rw [← hc]; exact neg_neg_of_pos (Real.exp_pos _)
      exact sub_neg.mp (neg_of_div_neg_left hneg (sub_pos.mpr hab).le)
    have ht0 : h t_star < h 0 := hh_anti ht_mem.1
    have htΔ : h Δt < h t_star := hh_anti ht_mem.2
    have hht : h t_star = 0 := by simp [h, hdg_zero]
    have h0_pos : 0 < mFwd_j - β * AFP 0 := by
      have h0eq : h 0 = mFwd_j - β * AFP 0 := by simp [h, dg, hg0]
      linarith
    have hΔ_neg : (mFwd_j - Δt) - β * AFP 0 < 0 := by
      have hΔeq : h Δt = Real.exp (β * Δt) * ((mFwd_j - Δt) - β * AFP 0) := by
        simp [h, dg, hgΔ]
      rw [hht, hΔeq] at htΔ
      exact neg_of_mul_neg_right htΔ (Real.exp_pos _).le
    have hmean_next : clusterPrefixMean hK c_next u_next = mFwd_j - Δt := by
      dsimp [c_next, u_next, c_j, mFwd_j, m₀, Δt]
      rw [rotateDistPow_succ, clusterReturnPhi_succ]
      have hcm := clusterPrefixMean_firingStepMap hK c_j R β ν 0 u_j
      dsimp only at hcm
      rwa [bwdAffineEval_zero_tau, hjA] at hcm
    exact ⟨h0_pos, by rwa [hmean_next]⟩
  intro m
  refine ⟨(hstep_signs m.1 m.isLt).1, ?_⟩
  rcases Nat.eq_zero_or_pos m.1 with hm0 | hm_pos
  · have hm_eq : m = ⟨0, hK⟩ := Fin.ext hm0
    rw [hm_eq]
    have hs := (hstep_signs (K - 1) (Nat.sub_lt hK Nat.one_pos)).2
    have heqK : K - 1 + 1 = K := Nat.sub_add_cancel hK
    rw [heqK, rotateDistPow_K] at hs
    rw [← returnPhi_def, hfix0] at hs
    simpa only [rotateDistPow_zero, clusterReturnPhi_zero] using hs
  · have hpred : m.1 - 1 < K := by omega
    have hs := (hstep_signs (m.1 - 1) hpred).2
    have heq : m.1 - 1 + 1 = m.1 := Nat.sub_add_cancel hm_pos
    simpa [heq] using hs

end Papers.arxiv_2405_07752

