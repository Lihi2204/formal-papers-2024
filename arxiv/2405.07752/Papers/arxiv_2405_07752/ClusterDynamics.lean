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

/-!
# Cluster Trajectory Invariance, Return Map, and Scaling Invariance (Section 4)

This module formalizes cluster subspace invariance, cluster return maps `(returnMapClusterY,
returnMapClusterA)`, intertwining with the full-population return map, and uniform cluster-size
scaling invariance (`dfTraj_clusterScale`) for Section 4 of Bastien Fernandez and Matteo Tanzi,
*Feedback-delay dependence of the stability of cluster periodic orbits in populations of
degrade-and-fire oscillators with common activator* (`arXiv:2405.07752v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2405_07752.dfTrajX_eq_of_init_eq`,
  `Papers.arxiv_2405_07752.dfTrajX_clusterExpand_eq`: synchronization invariance of equal
  initial repressor concentrations.
* `Papers.arxiv_2405_07752.clusterTrajY`, `Papers.arxiv_2405_07752.returnMapClusterY`,
  `Papers.arxiv_2405_07752.returnMapClusterA`,
  `Papers.arxiv_2405_07752.returnMapClusterIter`,
  `Papers.arxiv_2405_07752.returnMapClusterIter_eq_returnMapIter`: cluster trajectory and
  return-map intertwining.
* `Papers.arxiv_2405_07752.dfTraj_clusterScale`,
  `Papers.arxiv_2405_07752.returnMapClusterIter_clusterScale`: population scaling invariance.
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral Topology
open scoped NNReal

/-! ### Cluster Trajectories, Return Map, and Scaling Invariance -/

/-- Equal initial repressor concentrations remain equal for all `t ≥ 0` along any trajectory. -/
theorem isDFTrajectory_x_eq_of_init_eq {R β ν τ : ℝ} {N : ℕ}
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν τ x₀ A_init x A) (hR : 0 < R) (hν : 0 ≤ ν)
    {i j : Fin N} (hij : x₀ i = x₀ j) {t : ℝ} (ht : 0 ≤ t) : x t i = x t j := by
  by_cases hle : t ≤ x₀ i
  · rw [htraj.x_before_first i t ht hle, htraj.x_before_first j t ht (hij ▸ hle), hij]
  · classical
    push Not at hle
    have hx₀_nn : 0 ≤ x₀ i := by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i
    have hex : ∃ m : ℕ, t ≤ firingSeq R ν τ (x₀ i) A m :=
      (Tendsto.eventually_ge_atTop (tendsto_firingSeq_atTop hR hν hx₀_nn htraj.A_nonneg) t).exists
    have hm_pos : 0 < Nat.find hex := by
      by_contra h0; have hs := Nat.find_spec hex
      rw [Nat.eq_zero_of_not_pos h0, firingSeq_zero] at hs; linarith
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hgt : firingSeq R ν τ (x₀ i) A k < t := not_le.mp (Nat.find_min hex (by omega))
    have hle' : t ≤ firingSeq R ν τ (x₀ i) A (k + 1) := by
      rw [← Nat.succ_eq_add_one, ← hk]; exact Nat.find_spec hex
    rw [htraj.x_between_firings i k t hgt hle',
      htraj.x_between_firings j k t (hij ▸ hgt) (hij ▸ hle'), hij]

/-- Oscillators with equal initial repressor concentrations synchronize for all `t ≥ 0`. -/
theorem dfTrajX_eq_of_init_eq {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    (hx₀ : ∀ k, 0 ≤ x₀ k) (hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s)
    {i j : Fin N} (hij : x₀ i = x₀ j) {t : ℝ} (ht : 0 ≤ t) :
    dfTrajX R β ν τ x₀ A_init t i = dfTrajX R β ν τ x₀ A_init t j :=
  isDFTrajectory_x_eq_of_init_eq (isDFTrajectory_dfTraj hN hR hν hτ hx₀ hA_init) hR hν hij ht

theorem dfTrajX_eq_iff_init_eq {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    (hx₀ : ∀ k, 0 ≤ x₀ k) (hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) (i j : Fin N) :
    (∀ t, 0 ≤ t → dfTrajX R β ν τ x₀ A_init t i = dfTrajX R β ν τ x₀ A_init t j) ↔
      x₀ i = x₀ j :=
  ⟨fun h ↦ by simpa [dfTrajX_of_nonpos] using h 0 le_rfl,
    fun hij _ ht ↦ dfTrajX_eq_of_init_eq hN hR hν hτ hx₀ hA_init hij ht⟩

/-- Cluster repressor trajectory `y(t) : Fin K → ℝ` induced by initial cluster profile `y₀`. -/
noncomputable def clusterTrajY {N K : ℕ} (c : ClusterDist N K) (R β ν τ : ℝ)
    (y₀ : Fin K → ℝ) (A_init : ℝ → ℝ) (t : ℝ) (k : Fin K) : ℝ :=
  dfTrajX R β ν τ (clusterExpand c y₀) A_init t (clusterRep c k)

theorem clusterTrajY_def {N K : ℕ} (c : ClusterDist N K) (R β ν τ : ℝ)
    (y₀ : Fin K → ℝ) (A_init : ℝ → ℝ) (t : ℝ) :
    clusterTrajY c R β ν τ y₀ A_init t =
      fun k ↦ dfTrajX R β ν τ (clusterExpand c y₀) A_init t (clusterRep c k) := by rfl

@[simp]
theorem clusterTrajY_apply {N K : ℕ} (c : ClusterDist N K) (R β ν τ : ℝ)
    (y₀ : Fin K → ℝ) (A_init : ℝ → ℝ) (t : ℝ) (k : Fin K) :
    clusterTrajY c R β ν τ y₀ A_init t k =
      dfTrajX R β ν τ (clusterExpand c y₀) A_init t (clusterRep c k) := by rfl

theorem dfTrajX_clusterExpand_eq {N K : ℕ} (hK : 0 < K)
    {R β ν τ : ℝ} (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (c : ClusterDist N K) {y₀ : Fin K → ℝ} {A_init : ℝ → ℝ}
    (hy₀ : ∀ k, 0 ≤ y₀ k) (hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    dfTrajX R β ν τ (clusterExpand c y₀) A_init t i =
      clusterTrajY c R β ν τ y₀ A_init t (clusterAssign c i) :=
  dfTrajX_eq_of_init_eq (c.N_pos hK) hR hν hτ (clusterExpand_nonneg hy₀) hA_init (by simp) ht

theorem dfTrajX_clusterExpand_eq_expand {N K : ℕ} (hK : 0 < K)
    {R β ν τ : ℝ} (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (c : ClusterDist N K) {y₀ : Fin K → ℝ} {A_init : ℝ → ℝ}
    (hy₀ : ∀ k, 0 ≤ y₀ k) (hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s)
    {t : ℝ} (ht : 0 ≤ t) :
    dfTrajX R β ν τ (clusterExpand c y₀) A_init t =
      clusterExpand c (clusterTrajY c R β ν τ y₀ A_init t) :=
  funext fun i ↦ by
    rw [clusterExpand_apply]
    exact dfTrajX_clusterExpand_eq (β := β) hK hR hν hτ c hy₀ hA_init ht i

/-- Repressor component of the cluster return map `(y₀, A_init) ↦ y(t_R)`. -/
noncomputable def returnMapClusterY {N K : ℕ} (c : ClusterDist N K) (R β ν τ : ℝ)
    (y₀ : Fin K → ℝ) (A_init : ℝ → ℝ) (k : Fin K) : ℝ :=
  returnMapTrajX R β ν τ (clusterExpand c y₀) A_init (clusterRep c k)

theorem returnMapClusterY_def {N K : ℕ} (c : ClusterDist N K) (R β ν τ : ℝ)
    (y₀ : Fin K → ℝ) (A_init : ℝ → ℝ) :
    returnMapClusterY c R β ν τ y₀ A_init =
      fun k ↦ returnMapTrajX R β ν τ (clusterExpand c y₀) A_init (clusterRep c k) := by rfl

@[simp]
theorem returnMapClusterY_apply {N K : ℕ} (c : ClusterDist N K) (R β ν τ : ℝ)
    (y₀ : Fin K → ℝ) (A_init : ℝ → ℝ) (k : Fin K) :
    returnMapClusterY c R β ν τ y₀ A_init k =
      returnMapTrajX R β ν τ (clusterExpand c y₀) A_init (clusterRep c k) := by rfl

/-- Activator history component of the cluster return map `(y₀, A_init) ↦ (s ↦ A(t_R + s))`. -/
noncomputable def returnMapClusterA {N K : ℕ} (c : ClusterDist N K) (R β ν τ : ℝ)
    (y₀ : Fin K → ℝ) (A_init : ℝ → ℝ) : ℝ → ℝ :=
  returnMapTrajA R β ν τ (clusterExpand c y₀) A_init

theorem returnMapClusterA_def {N K : ℕ} (c : ClusterDist N K) (R β ν τ : ℝ)
    (y₀ : Fin K → ℝ) (A_init : ℝ → ℝ) :
    returnMapClusterA c R β ν τ y₀ A_init =
      returnMapTrajA R β ν τ (clusterExpand c y₀) A_init := by rfl

@[simp]
theorem returnMapClusterA_apply {N K : ℕ} (c : ClusterDist N K) (R β ν τ : ℝ)
    (y₀ : Fin K → ℝ) (A_init : ℝ → ℝ) (s : ℝ) :
    returnMapClusterA c R β ν τ y₀ A_init s =
      dfTrajA R β ν τ (clusterExpand c y₀) A_init (returnTime R ν τ A_init + s) := by
  rw [returnMapClusterA_def, returnMapTrajA_apply]

/-- `n`-fold iteration of the cluster return map on `(Fin K → ℝ) × (ℝ → ℝ)`. -/
noncomputable def returnMapClusterIter {N K : ℕ} (c : ClusterDist N K) (R β ν τ : ℝ)
    (n : ℕ) (p : (Fin K → ℝ) × (ℝ → ℝ)) : (Fin K → ℝ) × (ℝ → ℝ) :=
  (fun q ↦ (returnMapClusterY c R β ν τ q.1 q.2, returnMapClusterA c R β ν τ q.1 q.2))^[n] p

theorem returnMapClusterIter_def {N K : ℕ} (c : ClusterDist N K) (R β ν τ : ℝ)
    (n : ℕ) (p : (Fin K → ℝ) × (ℝ → ℝ)) :
    returnMapClusterIter c R β ν τ n p =
      (fun q ↦ (returnMapClusterY c R β ν τ q.1 q.2,
        returnMapClusterA c R β ν τ q.1 q.2))^[n] p := by rfl

@[simp]
theorem returnMapClusterIter_zero {N K : ℕ} (c : ClusterDist N K) (R β ν τ : ℝ)
    (p : (Fin K → ℝ) × (ℝ → ℝ)) : returnMapClusterIter c R β ν τ 0 p = p := by rfl

@[simp]
theorem returnMapClusterIter_succ {N K : ℕ} (c : ClusterDist N K) (R β ν τ : ℝ)
    (n : ℕ) (p : (Fin K → ℝ) × (ℝ → ℝ)) :
    returnMapClusterIter c R β ν τ (n + 1) p =
      (returnMapClusterY c R β ν τ (returnMapClusterIter c R β ν τ n p).1
          (returnMapClusterIter c R β ν τ n p).2,
        returnMapClusterA c R β ν τ (returnMapClusterIter c R β ν τ n p).1
          (returnMapClusterIter c R β ν τ n p).2) := by
  rw [returnMapClusterIter_def, Function.iterate_succ_apply']; rfl

theorem dfTraj_congr_on_Icc {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) {x₀ : Fin N → ℝ} {A₁ A₂ : ℝ → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hA₁ : ∀ s ∈ Icc (-τ) 0, 0 ≤ A₁ s)
    (hcongr : ∀ s ∈ Icc (-τ) 0, A₁ s = A₂ s) :
    (∀ t, 0 ≤ t → dfTrajX R β ν τ x₀ A₁ t = dfTrajX R β ν τ x₀ A₂ t) ∧
      (∀ s, -τ ≤ s → dfTrajA R β ν τ x₀ A₁ s = dfTrajA R β ν τ x₀ A₂ s) := by
  have h1 := isDFTrajectory_dfTraj (β := β) hN hR hν hτ hx₀ hA₁
  exact IsDFTrajectory.eq_dfTraj
    { init_x := h1.init_x, init_A := fun s hs ↦ (h1.init_A s hs).trans (hcongr s hs)
      x_nonneg := h1.x_nonneg, A_nonneg := h1.A_nonneg
      x_before_first := h1.x_before_first, x_between_firings := h1.x_between_firings
      mean_integrable := h1.mean_integrable, evol_A := h1.evol_A } hN hR hν hτ

theorem returnMapCluster_congr_A {N K : ℕ} (hK : 0 < K)
    (R β ν τ : ℝ) (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (c : ClusterDist N K) {y₀ : Fin K → ℝ} {A₁ A₂ : ℝ → ℝ}
    (hy₀ : ∀ k, 0 ≤ y₀ k) (hA₁ : ∀ s ∈ Icc (-τ) 0, 0 ≤ A₁ s)
    (hcongr : ∀ s ∈ Icc (-τ) 0, A₁ s = A₂ s) :
    returnMapClusterY c R β ν τ y₀ A₁ = returnMapClusterY c R β ν τ y₀ A₂ ∧
      ∀ s ∈ Icc (-τ) 0, returnMapClusterA c R β ν τ y₀ A₁ s =
        returnMapClusterA c R β ν τ y₀ A₂ s := by
  obtain ⟨hcx, hcA⟩ := dfTraj_congr_on_Icc (β := β) (c.N_pos hK) hR hν hτ
    (clusterExpand_nonneg hy₀) hA₁ hcongr
  have htR : returnTime R ν τ A₁ = returnTime R ν τ A₂ := by
    rw [returnTime_def, returnTime_def, hcongr (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩]
  have htR_nn := (returnTime_pos hR hν (hA₁ (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩)).le
  refine ⟨funext fun k ↦ ?_, fun s hs ↦ ?_⟩
  · rw [returnMapClusterY_apply, returnMapClusterY_apply, returnMapTrajX_def,
      returnMapTrajX_def, ← htR]
    exact congrFun (hcx _ htR_nn) (clusterRep c k)
  · rw [returnMapClusterA_apply, returnMapClusterA_apply, ← htR]
    exact hcA _ (by linarith [hs.1, htR_nn])

/-- `clusterExpand c` intertwines `returnMapClusterIter` with `returnMapIter`. -/
theorem returnMapClusterIter_eq_returnMapIter {N K : ℕ} (hK : 0 < K)
    {R β ν τ : ℝ} (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (c : ClusterDist N K) {y₀ : Fin K → ℝ} {A_init : ℝ → ℝ}
    (hy₀ : ∀ k, 0 ≤ y₀ k) (hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) (n : ℕ) :
    (returnMapIter R β ν τ n (clusterExpand c y₀, A_init)).1 =
        clusterExpand c (returnMapClusterIter c R β ν τ n (y₀, A_init)).1 ∧
      (returnMapIter R β ν τ n (clusterExpand c y₀, A_init)).2 =
        (returnMapClusterIter c R β ν τ n (y₀, A_init)).2 ∧
      (∀ k, 0 ≤ (returnMapClusterIter c R β ν τ n (y₀, A_init)).1 k) ∧
      (∀ s ∈ Icc (-τ) 0, 0 ≤ (returnMapClusterIter c R β ν τ n (y₀, A_init)).2 s) := by
  induction n with
  | zero => rw [returnMapIter_zero, returnMapClusterIter_zero]; exact ⟨rfl, rfl, hy₀, hA_init⟩
  | succ n ih =>
    obtain ⟨ihx, ihA, ihy, ihA_nn⟩ := ih
    let pn := returnMapClusterIter c R β ν τ n (y₀, A_init)
    have htraj := isDFTrajectory_dfTraj (β := β) (c.N_pos hK) hR hν hτ
      (x₀ := clusterExpand c pn.1) (clusterExpand_nonneg ihy) ihA_nn
    have htR_nn := (returnTime_pos hR hν (ihA_nn (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩)).le
    have hstep_x : returnMapTrajX R β ν τ (clusterExpand c pn.1) pn.2 =
        clusterExpand c (returnMapClusterY c R β ν τ pn.1 pn.2) := by
      rw [returnMapTrajX_def, dfTrajX_clusterExpand_eq_expand hK hR hν hτ c ihy ihA_nn htR_nn]
      congr 1; ext k; rw [clusterTrajY_apply, returnMapClusterY_apply, returnMapTrajX_def]
    rw [returnMapIter_succ, returnMapClusterIter_succ]
    refine ⟨by dsimp only; rw [ihx, ihA]; exact hstep_x, by dsimp only; rw [ihx, ihA]; rfl,
      fun k ↦ by dsimp only; rw [returnMapClusterY_apply, returnMapTrajX_def]
                 exact htraj.x_nonneg _ htR_nn (clusterRep c k),
      fun s hs ↦ by dsimp only; rw [returnMapClusterA_apply]
                    exact htraj.A_nonneg _ (by linarith [hs.1, htR_nn])⟩

/-- Uniform scaling of cluster sizes by `q > 0` leaves both `clusterTrajY` and `dfTrajA`
invariant. -/
theorem dfTraj_clusterScale {N K : ℕ} (hK : 0 < K)
    {R β ν τ : ℝ} (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (c : ClusterDist N K) (q : ℕ) (hq : 0 < q)
    {y₀ : Fin K → ℝ} {A_init : ℝ → ℝ}
    (hy₀ : ∀ k, 0 ≤ y₀ k) (hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) :
    (∀ t, 0 ≤ t → clusterTrajY (clusterScale c q hq) R β ν τ y₀ A_init t =
        clusterTrajY c R β ν τ y₀ A_init t) ∧
      (∀ s, -τ ≤ s → dfTrajA R β ν τ (clusterExpand (clusterScale c q hq) y₀) A_init s =
        dfTrajA R β ν τ (clusterExpand c y₀) A_init s) := by
  let x := dfTrajX R β ν τ (clusterExpand c y₀) A_init
  let A := dfTrajA R β ν τ (clusterExpand c y₀) A_init
  let xq : ℝ → Fin (q * N) → ℝ := fun t j ↦
    x t ⟨j.1 / q, (Nat.div_lt_iff_lt_mul hq).mpr (mul_comm q N ▸ j.isLt)⟩
  have htraj := isDFTrajectory_dfTraj (β := β) (c.N_pos hK) hR hν hτ
    (x₀ := clusterExpand c y₀) (clusterExpand_nonneg hy₀) hA_init
  have hmean : ∀ s, 0 ≤ s → meanConc (xq s) = meanConc (x s) := fun s hs ↦ by
    have hxs := dfTrajX_clusterExpand_eq_expand (β := β) hK hR hν hτ c hy₀ hA_init hs
    have hxq : xq s = clusterExpand (clusterScale c q hq)
        (clusterTrajY c R β ν τ y₀ A_init s) := by
      ext j; dsimp [xq]; rw [clusterExpand_clusterScale, ← hxs]
    rw [hxq, meanConc_clusterExpand_clusterScale, ← hxs]
  have htraj_q : IsDFTrajectory R β ν τ (clusterExpand (clusterScale c q hq) y₀) A_init xq A :=
    { init_x := by ext j; dsimp [xq, x]; rw [htraj.init_x, clusterExpand_clusterScale]
      init_A := htraj.init_A, x_nonneg := fun t ht j ↦ htraj.x_nonneg t ht _
      A_nonneg := htraj.A_nonneg
      x_before_first := fun j t ht hle ↦ by
        rw [clusterExpand_clusterScale] at hle ⊢; exact htraj.x_before_first _ t ht hle
      x_between_firings := fun j k t hgt hle ↦ by
        rw [clusterExpand_clusterScale] at hgt hle ⊢
        exact htraj.x_between_firings _ k t hgt hle
      mean_integrable := fun t ht ↦ (htraj.mean_integrable t ht).congr fun s hs ↦ by
        rw [uIoc_of_le ht] at hs; rw [hmean s hs.1.le]
      evol_A := fun t ht ↦ by
        dsimp [A]; rw [htraj.evol_A t ht, phiFlow_def, phiFlow_def]; congr 2
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
        rw [uIoc_of_le ht] at hs; rw [hmean s hs.1.le] }
  obtain ⟨heq_x, heq_A⟩ := htraj_q.eq_dfTraj ((clusterScale c q hq).N_pos hK) hR hν hτ
  refine ⟨fun t ht ↦ funext fun k ↦ ?_, fun s hs ↦ (heq_A s hs).symm⟩
  rw [clusterTrajY_apply, clusterTrajY_apply, ← heq_x t ht]
  exact congrArg (x t)
    (Fin.ext (by dsimp; rw [clusterRep_clusterScale_val, Nat.mul_div_right _ hq]))

theorem returnMapClusterY_clusterScale {N K : ℕ} (hK : 0 < K)
    {R β ν τ : ℝ} (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (c : ClusterDist N K) (q : ℕ) (hq : 0 < q)
    {y₀ : Fin K → ℝ} {A_init : ℝ → ℝ}
    (hy₀ : ∀ k, 0 ≤ y₀ k) (hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) :
    returnMapClusterY (clusterScale c q hq) R β ν τ y₀ A_init =
      returnMapClusterY c R β ν τ y₀ A_init := by
  rw [returnMapClusterY_def, returnMapClusterY_def, returnMapTrajX_def, returnMapTrajX_def]
  exact (dfTraj_clusterScale (β := β) hK hR hν hτ c q hq hy₀ hA_init).1 _
    (returnTime_pos hR hν (hA_init (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩)).le

theorem returnMapClusterA_clusterScale {N K : ℕ} (hK : 0 < K)
    {R β ν τ : ℝ} (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (c : ClusterDist N K) (q : ℕ) (hq : 0 < q)
    {y₀ : Fin K → ℝ} {A_init : ℝ → ℝ}
    (hy₀ : ∀ k, 0 ≤ y₀ k) (hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s)
    {s : ℝ} (hs : -τ ≤ s) :
    returnMapClusterA (clusterScale c q hq) R β ν τ y₀ A_init s =
      returnMapClusterA c R β ν τ y₀ A_init s := by
  rw [returnMapClusterA_apply, returnMapClusterA_apply]
  have htR_nn := (returnTime_pos hR hν (hA_init (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩)).le
  exact (dfTraj_clusterScale (β := β) hK hR hν hτ c q hq hy₀ hA_init).2 _ (by linarith)

theorem returnMapClusterIter_clusterScale {N K : ℕ} (hK : 0 < K)
    (R β ν τ : ℝ) (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    (c : ClusterDist N K) (q : ℕ) (hq : 0 < q)
    {y₀ : Fin K → ℝ} {A_init : ℝ → ℝ}
    (hy₀ : ∀ k, 0 ≤ y₀ k) (hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) (n : ℕ) :
    (returnMapClusterIter (clusterScale c q hq) R β ν τ n (y₀, A_init)).1 =
        (returnMapClusterIter c R β ν τ n (y₀, A_init)).1 ∧
      (∀ s ∈ Icc (-τ) 0,
        (returnMapClusterIter (clusterScale c q hq) R β ν τ n (y₀, A_init)).2 s =
          (returnMapClusterIter c R β ν τ n (y₀, A_init)).2 s) ∧
      (∀ k, 0 ≤ (returnMapClusterIter c R β ν τ n (y₀, A_init)).1 k) ∧
      (∀ s ∈ Icc (-τ) 0, 0 ≤ (returnMapClusterIter c R β ν τ n (y₀, A_init)).2 s) := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ ↦ rfl, hy₀, hA_init⟩
  | succ n ih =>
    obtain ⟨ihy_eq, ihA_eq, ihy_nn, ihA_nn⟩ := ih
    let pn := returnMapClusterIter c R β ν τ n (y₀, A_init)
    have hcong := returnMapCluster_congr_A hK R β ν τ hR hν hτ (clusterScale c q hq)
      (ihy_eq ▸ ihy_nn) (fun s hs ↦ ihA_eq s hs ▸ ihA_nn s hs) ihA_eq
    have htraj := isDFTrajectory_dfTraj (β := β) (c.N_pos hK) hR hν hτ
      (x₀ := clusterExpand c pn.1) (clusterExpand_nonneg ihy_nn) ihA_nn
    have htR_nn := (returnTime_pos hR hν (ihA_nn (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩)).le
    rw [returnMapClusterIter_succ, returnMapClusterIter_succ]
    refine ⟨?_, fun s hs ↦ ?_, fun k ↦ ?_, fun s hs ↦ ?_⟩
    · dsimp only; rw [hcong.1, ihy_eq]
      exact returnMapClusterY_clusterScale hK hR hν hτ c q hq ihy_nn ihA_nn
    · dsimp only; rw [hcong.2 s hs, ihy_eq]
      exact returnMapClusterA_clusterScale hK hR hν hτ c q hq ihy_nn ihA_nn hs.1
    · dsimp only; rw [returnMapClusterY_apply, returnMapTrajX_def]
      exact htraj.x_nonneg _ htR_nn (clusterRep c k)
    · dsimp only; rw [returnMapClusterA_apply]
      exact htraj.A_nonneg _ (by linarith [hs.1, htR_nn])

end Papers.arxiv_2405_07752
