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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2405_07752.Defs
public import Papers.arxiv_2405_07752.GlobalExistence
public import Papers.arxiv_2405_07752.WellPosedness

/-!
# Attracting Set, Lipschitz Continuity, Order Preservation, and Return Maps

This module formalizes Lemma 2.2 (`Prop:Attractingset`), uniform `β * A_max`-Lipschitz
continuity of `A`, sharp repairs and counterexample for Claim 2.3 (`CLAIMORDER`), cyclic order
preservation, and Section 2.2.4 (`S-RETMAP`) return maps for Bastien Fernandez and Matteo Tanzi,
*Feedback-delay dependence of the stability of cluster periodic orbits in populations of
degrade-and-fire oscillators with common activator* (`arXiv:2405.07752v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2405_07752.aMax`, `Papers.arxiv_2405_07752.condOrder`: invariant-box upper
  bound `A_max = R / (β - ν)` and `(CONDORDER)` parameter condition `ν < β / (1 + β R)`.
* `Papers.arxiv_2405_07752.dfTraj_mem_box`, `Papers.arxiv_2405_07752.lemma_attracting_set`,
  `Papers.arxiv_2405_07752.tendsto_limsup_attractingSet`: forward invariance of `Q` and global
  attraction (Lemma 2.2).
* `Papers.arxiv_2405_07752.isDFTrajectory_A_lipschitzOnWith_nonneg`,
  `Papers.arxiv_2405_07752.dfTrajA_lipschitzOnWith_nonneg`,
  `Papers.arxiv_2405_07752.dfTrajA_lipschitzOnWith_of_init`: uniform `β * A_max`-Lipschitz
  estimates for `A` inside `Q`.
* `Papers.arxiv_2405_07752.claim_order_of_succ`,
  `Papers.arxiv_2405_07752.claim_order_of_tau_zero`,
  `Papers.arxiv_2405_07752.claim_order_of_lipschitz`,
  `Papers.arxiv_2405_07752.counterexample_claim_order_k0`,
  `Papers.arxiv_2405_07752.firingMap_order_preserved`: sharp Claim 2.3 repairs, `k = 0`
  counterexample for `τ > 0`, and cyclic order preservation.
* `Papers.arxiv_2405_07752.returnTime`, `Papers.arxiv_2405_07752.returnMapTrajX`,
  `Papers.arxiv_2405_07752.returnMapTrajA`, `Papers.arxiv_2405_07752.returnMapIter`,
  `Papers.arxiv_2405_07752.finDimReturnTime`, `Papers.arxiv_2405_07752.finDimReturnMapX`,
  `Papers.arxiv_2405_07752.finDimReturnMapA`,
  `Papers.arxiv_2405_07752.finDimReturnMap_eq_traj`: full and finite-dimensional return maps
  (`S-RETMAP`, `Eq:ReturnMap`).

## Source correspondence

* Section 2.2.2 (`Prop:Attractingset`, lines 157–206).
* Section 2.2.3 (`CONDORDER`, `CLAIMORDER`, lines 208–230).
* Section 2.2.4 (`S-RETMAP`, `Eq:ReturnMap`, lines 232–253).
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral
open scoped NNReal Topology

/-! ### 1. Standing Quantities and `(CONDORDER)` -/

/-- Upper activator bound `A_max := R / (β - ν)` of the invariant attracting box `Q`. -/
noncomputable def aMax (R β ν : ℝ) : ℝ := R / (β - ν)

theorem aMax_def (R β ν : ℝ) : aMax R β ν = R / (β - ν) := by rfl

theorem aMax_pos {R β ν : ℝ} (hR : 0 < R) (hνβ : ν < β) : 0 < aMax R β ν :=
  div_pos hR (sub_pos.mpr hνβ)

theorem add_mul_aMax_eq {R β ν : ℝ} (hνβ : ν < β) :
    R + ν * aMax R β ν = β * aMax R β ν := by
  have hsub : β - ν ≠ 0 := (sub_pos.mpr hνβ).ne'
  rw [aMax_def]; field_simp [hsub]; ring

/-- Order-preservation parameter condition `(CONDORDER)`: `ν < β / (1 + β * R)`. -/
def condOrder (R β ν : ℝ) : Prop := ν < β / (1 + β * R)

theorem condOrder_def (R β ν : ℝ) : condOrder R β ν ↔ ν < β / (1 + β * R) := by rfl

theorem condOrder_lt_beta {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β) (hcond : condOrder R β ν) :
    ν < β := by
  rw [condOrder_def] at hcond
  exact hcond.trans (div_lt_self hβ (lt_add_of_pos_right 1 (mul_pos hβ hR)))

theorem condOrder_iff_mul_aMax_lt_one {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β)
    (hνβ : ν < β) : condOrder R β ν ↔ ν * (β * aMax R β ν) < 1 := by
  have hsub : 0 < β - ν := sub_pos.mpr hνβ
  have hden : 0 < 1 + β * R := by positivity
  rw [condOrder_def, lt_div_iff₀ hden, aMax_def, mul_div_assoc', mul_div_assoc', div_lt_one hsub]
  constructor <;> intro h <;> linarith

theorem condOrder_mul_aMax_lt_one {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β)
    (hcond : condOrder R β ν) : ν * (β * aMax R β ν) < 1 :=
  (condOrder_iff_mul_aMax_lt_one hR hβ (condOrder_lt_beta hR hβ hcond)).mp hcond

/-! ### 2. Lemma 2.2 (`Prop:Attractingset`): Forward Invariance and Global Attraction -/

/-- Forward invariance of `Q = [0, R + ν A_max]^N × [0, A_max]` for `(dfTrajX, dfTrajA)`. -/
theorem dfTraj_mem_box {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hτ : 0 ≤ τ)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Icc 0 (R + ν * aMax R β ν))
    (hA_init : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν)) :
    (∀ t, 0 ≤ t → ∀ i, dfTrajX R β ν τ x₀ A_init t i ∈ Icc 0 (R + ν * aMax R β ν)) ∧
      (∀ s, -τ ≤ s → dfTrajA R β ν τ x₀ A_init s ∈ Icc 0 (aMax R β ν)) :=
  dfTraj_in_box hN hR hν hνβ hτ (by simpa [aMax_def] using hx₀)
    (by simpa [aMax_def] using hA_init)

/-- Forward invariance of `Q` for any `IsDFTrajectory`. -/
theorem isDFTrajectory_mem_box {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hτ : 0 ≤ τ)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν τ x₀ A_init x A)
    (hx₀ : ∀ i, x₀ i ∈ Icc 0 (R + ν * aMax R β ν))
    (hA_init : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν)) :
    (∀ t, 0 ≤ t → ∀ i, x t i ∈ Icc 0 (R + ν * aMax R β ν)) ∧
      (∀ s, -τ ≤ s → A s ∈ Icc 0 (aMax R β ν)) := by
  obtain ⟨hx, hA⟩ := htraj.eq_dfTraj hN hR hν.le hτ
  obtain ⟨hbx, hbA⟩ := dfTraj_mem_box hN hR hν hνβ hτ hx₀ hA_init
  exact ⟨fun t ht i ↦ hx t ht ▸ hbx t ht i, fun s hs ↦ hA s hs ▸ hbA s hs⟩

private theorem traj_x_le_of_gt_x0 {R β ν τ : ℝ} {N : ℕ} (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν τ x₀ A_init x A) {u M' : ℝ}
    (hA_le : ∀ s ∈ Ico (-τ) u, A s ≤ M') {i : Fin N} (hgt : x₀ i < u) :
    x u i ≤ R + ν * M' := by
  classical
  have hx₀_nn : 0 ≤ x₀ i := by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i
  have hex : ∃ m : ℕ, u ≤ firingSeq R ν τ (x₀ i) A m :=
    (Tendsto.eventually_ge_atTop
      (tendsto_firingSeq_atTop hR hν hx₀_nn htraj.A_nonneg) u).exists
  have hm_pos : 0 < Nat.find hex := by
    by_contra h0
    have hspec := Nat.find_spec hex
    rw [Nat.eq_zero_of_not_pos h0, firingSeq_zero] at hspec; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hgt' : firingSeq R ν τ (x₀ i) A k < u := not_le.mp (Nat.find_min hex (by omega))
  have hle' : u ≤ firingSeq R ν τ (x₀ i) A (k + 1) := by
    rw [← Nat.succ_eq_add_one, ← hk]; exact Nat.find_spec hex
  have hFk_nn := firingSeq_nonneg hR.le hν hx₀_nn htraj.A_nonneg k
  have hAk := hA_le (firingSeq R ν τ (x₀ i) A k - τ) ⟨by linarith, by linarith⟩
  have hxt := htraj.x_between_firings i k u hgt' hle'
  rw [firingSeq_succ] at hxt
  linarith [mul_le_mul_of_nonneg_left hAk hν]

private theorem isDFTrajectory_bound_of_le {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hτ : 0 ≤ τ)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν τ x₀ A_init x A) {M : ℝ} (hM : aMax R β ν ≤ M)
    (hx₀ : ∀ i, x₀ i ≤ β * M) (hA_init : ∀ s ∈ Icc (-τ) 0, A_init s ≤ M) :
    (∀ t, 0 ≤ t → ∀ i, x t i ≤ β * M) ∧ (∀ s, -τ ≤ s → A s ≤ M) := by
  have hβ_pos : 0 < β := hν.trans hνβ
  have hRM : R + ν * M ≤ β * M := by
    rw [aMax_def, div_le_iff₀ (sub_pos.mpr hνβ)] at hM; linarith
  have hA_le : ∀ s, -τ ≤ s → A s ≤ M := by
    intro s hs
    by_cases hs0 : s ≤ 0
    · rw [htraj.init_A s ⟨hs, hs0⟩]; exact hA_init s ⟨hs, hs0⟩
    · push Not at hs0
      by_contra hgt
      push Not at hgt
      let δ : ℝ := (A s - M) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      let S : Set ℝ := Icc 0 s ∩ A ⁻¹' Ici (M + δ)
      have hS_closed : IsClosed S :=
        (htraj.continuousOn_A.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      have hS_ne : S.Nonempty := ⟨s, ⟨hs0.le, le_rfl⟩, show M + δ ≤ A s by dsimp [δ]; linarith⟩
      let tstar := sInf S
      have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne ⟨0, fun _ ht ↦ ht.1.1⟩
      have hA0 : A 0 ≤ M := by
        rw [htraj.init_A 0 ⟨by linarith, le_rfl⟩]; exact hA_init 0 ⟨by linarith, le_rfl⟩
      have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1.1 fun h0 ↦ by
        have hge : M + δ ≤ A 0 := h0 ▸ htstar_mem.2
        linarith
      have hA_lt : ∀ u ∈ Ico (-τ) tstar, A u < M + δ := fun u hu ↦ by
        by_cases hu0 : u ≤ 0
        · rw [htraj.init_A u ⟨hu.1, hu0⟩]; linarith [hA_init u ⟨hu.1, hu0⟩]
        · push Not at hu0; by_contra hge; push Not at hge
          exact (not_lt.mpr (csInf_le ⟨0, fun t (ht : t ∈ S) ↦ ht.1.1⟩
            ⟨⟨hu0.le, hu.2.le.trans htstar_mem.1.2⟩, hge⟩)) hu.2
      have hx_lt : ∀ u ∈ Ico 0 tstar, ∀ i, x u i ≤ β * (M + δ) := fun u hu i ↦ by
        by_cases hle : u ≤ x₀ i
        · have hu0 : 0 ≤ u := hu.1
          have hbm : β * M ≤ β * (M + δ) := by nlinarith [hβ_pos, hδ]
          linarith [htraj.x_before_first i u hu0 hle, hx₀ i]
        · have hle' := traj_x_le_of_gt_x0 hR hν.le hτ htraj
            (fun w hw ↦ (hA_lt w ⟨hw.1, hw.2.trans hu.2⟩).le) (not_le.mp hle)
          nlinarith [hRM, hνβ]
      have hm_ae : (fun u ↦ Real.exp (β * u) * meanConc (x u)) ≤ᵐ[volume.restrict (Icc 0 tstar)]
          fun u ↦ Real.exp (β * u) * (β * (M + δ)) := by
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        have hne : ∀ᵐ u ∂volume, u ≠ tstar :=
          ae_iff.mpr (by simp only [ne_eq, Decidable.not_not]; exact measure_singleton _)
        filter_upwards [hne] with u hu hmem
        exact mul_le_mul_of_nonneg_left
          (meanConc_le_of_forall_le hN (hx_lt u ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩))
          (Real.exp_nonneg _)
      have hint_ub : IntervalIntegrable (fun u ↦ Real.exp (β * u) * (β * (M + δ)))
          volume 0 tstar :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          continuous_const).intervalIntegrable _ _
      have hint_mono := integral_mono_ae_restrict htstar_pos.le
        (htraj.mean_integrable tstar htstar_pos.le) hint_ub hm_ae
      have hFTC : ∫ u in (0 : ℝ)..tstar, Real.exp (β * u) * (β * (M + δ)) =
          Real.exp (β * tstar) * (M + δ) - (M + δ) := by
        have hFd : ∀ u ∈ uIcc 0 tstar,
            HasDerivAt (fun w ↦ Real.exp (β * w) * (M + δ))
              (Real.exp (β * u) * (β * (M + δ))) u := fun u _ ↦ by
          have h1 : HasDerivAt (fun w ↦ Real.exp (β * w)) (Real.exp (β * u) * β) u :=
            ((hasDerivAt_id' u).const_mul β).exp.congr_deriv (by ring)
          exact (h1.mul_const (M + δ)).congr_deriv (by ring)
        simpa using integral_eq_sub_of_hasDerivAt hFd hint_ub
      have hAt : A tstar ≤ (M + (Real.exp (β * tstar) * (M + δ) - (M + δ))) *
          Real.exp (-β * tstar) := by
        rw [htraj.evol_A tstar htstar_pos.le, phiFlow_def]
        exact mul_le_mul_of_nonneg_right (by linarith [hint_mono, hFTC]) (Real.exp_nonneg _)
      have hexp1 : Real.exp (β * tstar) * Real.exp (-β * tstar) = 1 := by
        rw [← Real.exp_add]; simp
      have h_eq : (M + (Real.exp (β * tstar) * (M + δ) - (M + δ))) * Real.exp (-β * tstar) =
          M + δ - δ * Real.exp (-β * tstar) := by
        calc _ = (Real.exp (β * tstar) * Real.exp (-β * tstar)) * (M + δ) -
              δ * Real.exp (-β * tstar) := by ring
          _ = M + δ - δ * Real.exp (-β * tstar) := by rw [hexp1, one_mul]
      have hge : M + δ ≤ A tstar := htstar_mem.2
      linarith [hAt, h_eq, mul_pos hδ (Real.exp_pos (-β * tstar))]
  refine ⟨fun t ht i ↦ ?_, hA_le⟩
  by_cases hle : t ≤ x₀ i
  · linarith [htraj.x_before_first i t ht hle, hx₀ i]
  · linarith [traj_x_le_of_gt_x0 hR hν.le hτ htraj (fun s hs ↦ hA_le s hs.1) (not_le.mp hle),
      hRM]

private theorem traj_x_le_after_shift {R β ν τ : ℝ} {N : ℕ} {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ} (htraj : IsDFTrajectory R β ν τ x₀ A_init x A)
    (hR : 0 < R) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) {X B t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hB : 0 ≤ B)
    (hx_ub : ∀ t, 0 ≤ t → ∀ i, x t i ≤ X) (hA_ub : ∀ s, t₀ ≤ s → A s ≤ B)
    {t : ℝ} (ht : t₀ + τ + X ≤ t) (i : Fin N) : x t i ≤ R + ν * B := by
  let t₁ := t₀ + τ
  have ht₁ : 0 ≤ t₁ := by linarith
  have hsh := htraj.shift hR hν hτ ht₁
  let u := t - t₁
  have hX_nn : 0 ≤ X := (htraj.x_nonneg t₁ ht₁ i).trans (hx_ub t₁ ht₁ i)
  have hu_nn : 0 ≤ u := hX_nn.trans (by dsimp [u, t₁]; linarith)
  by_cases hle : u ≤ x t₁ i
  · have h1 := hsh.x_before_first i u hu_nn hle
    have hxt_nn : 0 ≤ x t i := htraj.x_nonneg t (by linarith) i
    have hx_t : x t i = x t₁ i - u := by simpa [u, show u + t₁ = t by ring] using h1
    have hxi_le : x t₁ i ≤ X := hx_ub t₁ ht₁ i
    have h_eq : x t i = 0 := by linarith [show X ≤ u by dsimp [u, t₁]; linarith]
    rw [h_eq]; linarith [mul_nonneg hν hB]
  · have hle' := traj_x_le_of_gt_x0 hR hν hτ hsh
      (fun s hs ↦ hA_ub (s + t₁) (by dsimp [t₁]; linarith [hs.1])) (not_le.mp hle)
    simpa [u, show u + t₁ = t by ring] using hle'

private theorem phiFlow_contraction_step {R β ν : ℝ} (hν : 0 < ν) (hνβ : ν < β)
    {m : ℝ → ℝ} {u A₂ δ : ℝ} (hu : 1 / β ≤ u) (hδ : 0 ≤ δ)
    (hA₂ : A₂ ≤ aMax R β ν + δ)
    (hm : ∀ s ∈ Icc 0 u, m s ≤ R + ν * (aMax R β ν + δ))
    (hint_m : IntervalIntegrable (fun s ↦ Real.exp (β * s) * m s) volume 0 u) :
    phiFlow β m u A₂ ≤ aMax R β ν + ((1 + ν / β) / 2) * δ := by
  have hβ_pos : 0 < β := hν.trans hνβ
  have hu_pos : 0 < u := lt_of_lt_of_le (one_div_pos.mpr hβ_pos) hu
  let B := aMax R β ν + δ
  let C := R + ν * B
  have hint_ub : IntervalIntegrable (fun s ↦ Real.exp (β * s) * C) volume 0 u :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable _ _
  have hFTC : ∫ s in (0 : ℝ)..u, Real.exp (β * s) * C = (Real.exp (β * u) - 1) * (C / β) := by
    have hFd : ∀ s ∈ uIcc 0 u, HasDerivAt (fun w ↦ Real.exp (β * w) * (C / β))
        (Real.exp (β * s) * C) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun w ↦ Real.exp (β * w)) (Real.exp (β * s) * β) s :=
        ((hasDerivAt_id' s).const_mul β).exp.congr_deriv (by ring)
      exact (h1.mul_const (C / β)).congr_deriv (by field_simp [hβ_pos.ne'])
    simpa [mul_zero, Real.exp_zero, one_mul, sub_mul] using
      integral_eq_sub_of_hasDerivAt hFd hint_ub
  have hint_le : ∫ s in (0 : ℝ)..u, Real.exp (β * s) * m s ≤
      (Real.exp (β * u) - 1) * (C / β) := by
    rw [← hFTC]
    exact integral_mono_on hu_pos.le hint_m hint_ub fun s hs ↦
      mul_le_mul_of_nonneg_left (hm s hs) (Real.exp_nonneg _)
  have hexp1 : Real.exp (β * u) * Real.exp (-β * u) = 1 := by rw [← Real.exp_add]; simp
  have hphi_le : phiFlow β m u A₂ ≤
      B * Real.exp (-β * u) + (1 - Real.exp (-β * u)) * (C / β) := by
    rw [phiFlow_def]
    calc _ ≤ (B + (Real.exp (β * u) - 1) * (C / β)) * Real.exp (-β * u) :=
          mul_le_mul_of_nonneg_right (add_le_add hA₂ hint_le) (Real.exp_nonneg _)
      _ = B * Real.exp (-β * u) +
            (Real.exp (β * u) * Real.exp (-β * u) - Real.exp (-β * u)) * (C / β) := by ring
      _ = B * Real.exp (-β * u) + (1 - Real.exp (-β * u)) * (C / β) := by rw [hexp1]
  have hC_eq : C / β = aMax R β ν + (ν / β) * δ := by
    dsimp [C, B]; have ha := add_mul_aMax_eq (R := R) hνβ
    field_simp [hβ_pos.ne']; linarith
  have he_le : Real.exp (-β * u) ≤ 1 / 2 := by
    have hbu : (1 : ℝ) ≤ β * u := (div_le_iff₀' hβ_pos).mp hu
    have hexp_ge : (2 : ℝ) ≤ Real.exp (β * u) :=
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
        (Real.exp_le_exp.mpr hbu)
    rw [show Real.exp (-β * u) = (Real.exp (β * u))⁻¹ by rw [← Real.exp_neg]; ring_nf, one_div]
    exact inv_anti₀ (by norm_num) hexp_ge
  have hcoeff : ν / β + (1 - ν / β) * Real.exp (-β * u) ≤ (1 + ν / β) / 2 := by
    have h1m : 0 ≤ 1 - ν / β := by rw [sub_nonneg, div_le_one hβ_pos]; exact hνβ.le
    nlinarith
  have h_alg : B * Real.exp (-β * u) + (1 - Real.exp (-β * u)) * (C / β) =
      aMax R β ν + δ * (ν / β + (1 - ν / β) * Real.exp (-β * u)) := by
    rw [hC_eq]; dsimp [B]; ring
  nlinarith [hphi_le, h_alg]

/-- **Lemma 2.2 (`Prop:Attractingset`)**: Every coupled trajectory with `τ < R` is bounded on
`[0, +∞)` and asymptotically enters the compact box `Q = [0, R + ν A_max]^N × [0, A_max]`. -/
theorem lemma_attracting_set {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hτ : 0 ≤ τ) (hτR : τ < R)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) (hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s) :
    BddAbove (dfTrajA R β ν τ x₀ A_init '' Ici 0) ∧
      (∀ i : Fin N, BddAbove ((fun t ↦ dfTrajX R β ν τ x₀ A_init t i) '' Ici 0)) ∧
      Filter.limsup (dfTrajA R β ν τ x₀ A_init) atTop ≤ aMax R β ν ∧
      (∀ i : Fin N, Filter.limsup (fun t ↦ dfTrajX R β ν τ x₀ A_init t i) atTop ≤
        R + ν * aMax R β ν) := by
  have hβ_pos : 0 < β := hν.trans hνβ
  let B_init : ℝ := max (A_init 0)
    (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      (fun i ↦ if x₀ i < τ then A_init (x₀ i - τ) else 0))
  have hB_nn : 0 ≤ B_init := le_trans (hA_init 0 ⟨by linarith, le_rfl⟩) (le_max_left _ _)
  let A_clamp : ℝ → ℝ := fun s ↦ min (A_init s) B_init
  have hAc_mem : ∀ s ∈ Icc (-τ) 0, A_clamp s ∈ Icc 0 B_init := fun s hs ↦
    ⟨le_min (hA_init s hs) hB_nn, min_le_right _ _⟩
  obtain ⟨hcong_x, hcong_A⟩ := dfTraj_congr_of_lt_tau (β := β) hN hR hν.le hτ hτR hx₀
    (fun s hs ↦ (hAc_mem s hs).1) (min_eq_left (le_max_left _ _)) fun i hxi ↦ by
      refine min_eq_left (le_trans ?_ (le_max_right _ _))
      simpa [hxi] using Finset.le_sup' (fun j ↦ if x₀ j < τ then A_init (x₀ j - τ) else 0)
        (Finset.mem_univ i)
  let xc := dfTrajX R β ν τ x₀ A_clamp
  let Ac := dfTrajA R β ν τ x₀ A_clamp
  have hctraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ hx₀ (fun s hs ↦ (hAc_mem s hs).1)
  let M : ℝ := max (max (maxConc hN x₀ / β) (aMax R β ν)) B_init
  have haM : aMax R β ν ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM_pos : 0 < M := (aMax_pos hR hνβ).trans_le haM
  have hxM : ∀ i, x₀ i ≤ β * M := fun i ↦ (div_le_iff₀' hβ_pos).mp
    (le_trans (div_le_div_of_nonneg_right (le_maxConc hN x₀ i) hβ_pos.le)
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  obtain ⟨hxc_ub, hAc_ub⟩ := isDFTrajectory_bound_of_le hN hR hν hνβ hτ hctraj haM hxM
    fun s hs ↦ (hAc_mem s hs).2.trans (le_max_right _ _)
  let δ₀ : ℝ := M - aMax R β ν
  have hδ₀ : 0 ≤ δ₀ := sub_nonneg.mpr haM
  let ρ : ℝ := (1 + ν / β) / 2
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ_lt : ρ < 1 := by have := (div_lt_one hβ_pos).mpr hνβ; dsimp [ρ]; linarith
  let ΔT : ℝ := τ + β * M + 1 / β
  have hΔT_nn : 0 ≤ ΔT := by positivity
  have hstep : ∀ n : ℕ, ∀ s, (n : ℝ) * ΔT ≤ s → Ac s ≤ aMax R β ν + ρ ^ n * δ₀ := by
    intro n
    induction n with
    | zero =>
      intro s hs; simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul] at hs ⊢
      linarith [hAc_ub s (by linarith)]
    | succ n ih =>
      intro t ht; push_cast at ht
      let t₀ : ℝ := (n : ℝ) * ΔT; let t₂ : ℝ := t₀ + τ + β * M
      let Bₙ : ℝ := aMax R β ν + ρ ^ n * δ₀
      have hBₙ_nn : 0 ≤ Bₙ :=
        add_nonneg (aMax_pos hR hνβ).le (mul_nonneg (pow_nonneg hρ_nn n) hδ₀)
      have hx_after : ∀ s, t₂ ≤ s → ∀ i, xc s i ≤ R + ν * Bₙ := fun s hs i ↦
        traj_x_le_after_shift hctraj hR hν.le hτ
          (mul_nonneg (Nat.cast_nonneg n) hΔT_nn) hBₙ_nn hxc_ub ih hs i
      have ht₂_nn : 0 ≤ t₂ := by
        dsimp [t₂, t₀]; linarith [mul_nonneg (Nat.cast_nonneg n) hΔT_nn, mul_pos hβ_pos hM_pos]
      have hsh := hctraj.shift hR hν.le hτ ht₂_nn
      have hAt_eq : Ac t = phiFlow β (fun s ↦ meanConc (xc (s + t₂))) (t - t₂) (Ac t₂) := by
        simpa [show t - t₂ + t₂ = t by ring] using
          hsh.evol_A (t - t₂) (by dsimp [t₂, t₀, ΔT] at ht ⊢; linarith [one_div_pos.mpr hβ_pos])
      have hcon := phiFlow_contraction_step hν hνβ (u := t - t₂)
        (by dsimp [t₂, t₀, ΔT] at ht ⊢; linarith) (mul_nonneg (pow_nonneg hρ_nn n) hδ₀)
        (ih t₂ (by dsimp [t₂, t₀]; linarith [mul_pos hβ_pos hM_pos]))
        (fun s hs ↦ meanConc_le_of_forall_le hN (hx_after (s + t₂) (by linarith [hs.1])))
        (hsh.mean_integrable (t - t₂)
          (by dsimp [t₂, t₀, ΔT] at ht ⊢; linarith [one_div_pos.mpr hβ_pos]))
      rw [← hAt_eq] at hcon; simpa [pow_succ', mul_assoc] using hcon
  have htend : Tendsto (fun n : ℕ ↦ ρ ^ n * δ₀) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const δ₀
  refine ⟨⟨M, ?_⟩, fun i ↦ ⟨β * M, ?_⟩, ?_, fun i ↦ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩; rw [← hcong_A t ht]; exact hAc_ub t (by linarith [mem_Ici.mp ht])
  · rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [← hcong_x t ht]; exact hxc_ub t ht i
  · rw [Filter.limsup_le_iff
      (Filter.IsBoundedUnder.isCoboundedUnder_le ⟨0, Filter.eventually_map.mpr (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [← hcong_A t ht]; exact hctraj.A_nonneg t (by linarith))⟩)
      ⟨M, Filter.eventually_map.mpr (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [← hcong_A t ht]; exact hAc_ub t (by linarith))⟩]
    intro y hy
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (sub_pos.mpr hy))).exists
    filter_upwards [eventually_ge_atTop (max 0 ((n : ℝ) * ΔT))] with t ht
    rw [← hcong_A t ((le_max_left _ _).trans ht)]
    linarith [hstep n t ((le_max_right _ _).trans ht)]
  · rw [Filter.limsup_le_iff
      (Filter.IsBoundedUnder.isCoboundedUnder_le ⟨0, Filter.eventually_map.mpr (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        change 0 ≤ dfTrajX R β ν τ x₀ A_init t i
        rw [← hcong_x t ht]; exact hctraj.x_nonneg t ht i)⟩)
      ⟨β * M, Filter.eventually_map.mpr (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [← hcong_x t ht]; exact hxc_ub t ht i)⟩]
    intro y hy
    let ε : ℝ := (y - (R + ν * aMax R β ν)) / (2 * ν)
    have hε : 0 < ε := div_pos (sub_pos.mpr hy) (by positivity)
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    filter_upwards [eventually_ge_atTop (max 0 ((n : ℝ) * ΔT + τ + β * M))] with t ht
    rw [← hcong_x t ((le_max_left _ _).trans ht)]
    have hx_le := traj_x_le_after_shift hctraj hR hν.le hτ
      (mul_nonneg (Nat.cast_nonneg n) hΔT_nn) (add_nonneg (aMax_pos hR hνβ).le hε.le)
      hxc_ub (fun s hs ↦ by linarith [hstep n s hs]) ((le_max_right _ _).trans ht) i
    have hνε : ν * ε = (y - (R + ν * aMax R β ν)) / 2 := by dsimp [ε]; field_simp [hν.ne']
    linarith

/-- **Lemma 2.2 (`Prop:Attractingset`)** for an arbitrary `IsDFTrajectory` with `τ < R`. -/
theorem tendsto_limsup_attractingSet {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hτ : 0 ≤ τ) (hτR : τ < R)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν τ x₀ A_init x A) :
    BddAbove (A '' Ici 0) ∧
      (∀ i : Fin N, BddAbove ((fun t ↦ x t i) '' Ici 0)) ∧
      Filter.limsup A atTop ≤ aMax R β ν ∧
      (∀ i : Fin N, Filter.limsup (fun t ↦ x t i) atTop ≤ R + ν * aMax R β ν) := by
  have hx₀ : ∀ i, 0 ≤ x₀ i := fun i ↦ by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i
  have hA_init : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s := fun s hs ↦
    htraj.init_A s hs ▸ htraj.A_nonneg s hs.1
  obtain ⟨hx, hA⟩ := htraj.eq_dfTraj hN hR hν.le hτ
  obtain ⟨⟨MA, hMA⟩, hbX, hlA, hlX⟩ :=
    lemma_attracting_set (β := β) hN hR hν hνβ hτ hτR hx₀ hA_init
  refine ⟨⟨MA, ?_⟩, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩; rw [hA t (by linarith [mem_Ici.mp ht])]; exact hMA ⟨t, ht, rfl⟩
  · obtain ⟨MX, hMX⟩ := hbX i
    exact ⟨MX, by rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [hx t ht]; exact hMX ⟨t, ht, rfl⟩⟩
  · have hc : A =ᶠ[atTop] dfTrajA R β ν τ x₀ A_init := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hA t (by linarith)
    exact (Filter.limsup_congr hc) ▸ hlA
  · have hc : (fun t ↦ x t i) =ᶠ[atTop] (fun t ↦ dfTrajX R β ν τ x₀ A_init t i) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact congrFun (hx t ht) i
    exact (Filter.limsup_congr hc) ▸ hlX i

/-! ### 3. Uniform `β * A_max`-Lipschitz Continuity of `A` -/

private theorem lipschitzOnWith_Icc_union {K : ℝ≥0} {f : ℝ → ℝ} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b)
    (h1 : LipschitzOnWith K f (Icc a c)) (h2 : LipschitzOnWith K f (Icc c b)) :
    LipschitzOnWith K f (Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul] at h1 h2 ⊢
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
  by_cases hyc : y ≤ c
  · exact h1 x ⟨hx.1, hxy.trans hyc⟩ y ⟨hx.1.trans hxy, hyc⟩
  · by_cases hxc : c ≤ x
    · exact h2 x ⟨hxc, hx.2⟩ y ⟨hxc.trans hxy, hy.2⟩
    · have hxc' := (not_le.mp hxc).le; have hyc' := (not_le.mp hyc).le
      have hd := add_le_add (h1 x ⟨hx.1, hxc'⟩ c ⟨hac, le_rfl⟩)
        (h2 c ⟨le_rfl, hcb⟩ y ⟨hyc', hy.2⟩)
      simp only [Real.dist_eq, abs_sub_comm x c, abs_sub_comm c y, abs_sub_comm x y,
        abs_of_nonneg (sub_nonneg.mpr hxc'), abs_of_nonneg (sub_nonneg.mpr hyc'),
        abs_of_nonneg (sub_nonneg.mpr hxy)] at hd ⊢
      linarith [abs_sub_le (f x) (f c) (f y)]

private theorem lipschitzOnWith_shift {K : ℝ≥0} {f : ℝ → ℝ} {a b c : ℝ}
    (hf : LipschitzOnWith K f (Icc (a + c) (b + c))) :
    LipschitzOnWith K (fun s ↦ f (s + c)) (Icc a b) := fun s hs t ht ↦ by
  simpa [edist_dist, Real.dist_eq, show s + c - (t + c) = s - t by ring] using
    hf (x := s + c) (y := t + c) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem meanConc_add_const_self {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (c : ℝ) :
    meanConc (fun i ↦ v i + c) = meanConc v + c := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [meanConc_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; field_simp [hN']

private theorem isDFTrajectory_A_lipschitzOnWith_no_firing {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν τ x₀ A_init x A)
    (hQx : ∀ t, 0 ≤ t → ∀ i, x t i ∈ Icc 0 (R + ν * aMax R β ν))
    (hQA : ∀ s, 0 ≤ s → A s ∈ Icc 0 (aMax R β ν))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hno : ∀ i, ∀ u ∈ Ioo a b, x u i ≠ 0) :
    LipschitzOnWith ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
      A (Icc a b) := by
  have hβ_pos : 0 < β := hν.trans hνβ
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · intro x hx y hy; simp_all
  have hx_eq : ∀ u ∈ Ioc a b, ∀ i, x u i = x b i + (b - u) := fun u hu i ↦ by
    have hx₀_nn : 0 ≤ x₀ i := by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i
    by_cases hbx : b ≤ x₀ i
    · linarith [htraj.x_before_first i b (ha.trans hab_lt.le) hbx,
        htraj.x_before_first i u (ha.trans hu.1.le) (hu.2.trans hbx)]
    · classical
      push Not at hbx
      have hex : ∃ m : ℕ, b ≤ firingSeq R ν τ (x₀ i) A m :=
        (Tendsto.eventually_ge_atTop
          (tendsto_firingSeq_atTop hR hν.le hx₀_nn htraj.A_nonneg) b).exists
      have hm_pos : 0 < Nat.find hex := by
        by_contra h0; have hspec := Nat.find_spec hex
        rw [Nat.eq_zero_of_not_pos h0, firingSeq_zero] at hspec; linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hk_lt : firingSeq R ν τ (x₀ i) A k < b := not_le.mp (Nat.find_min hex (by omega))
      have hk_le : b ≤ firingSeq R ν τ (x₀ i) A (k + 1) := by
        rw [← Nat.succ_eq_add_one, ← hk]; exact Nat.find_spec hex
      have hk_le_a : firingSeq R ν τ (x₀ i) A k ≤ a := by
        by_contra ha_lt; push Not at ha_lt
        exact hno i (firingSeq R ν τ (x₀ i) A k) ⟨ha_lt, hk_lt⟩
          (htraj.x_at_firingSeq hR hν.le i k)
      linarith [htraj.x_between_firings i k b (hk_le_a.trans_lt hab_lt) hk_le,
        htraj.x_between_firings i k u (hk_le_a.trans_lt hu.1) (hu.2.trans hk_le)]
  let c : ℝ := meanConc (x b) + (b - a)
  let g : ℝ → ℝ := fun t ↦ phiFlow β (fun s ↦ c - s) (t - a) (A a)
  have hAg : ∀ t ∈ Icc a b, A t = g t := fun t ht ↦ by
    have hsplit : t = a + (t - a) := by ring
    have hphi := htraj.evol_A t (ha.trans ht.1)
    rw [hsplit, phiFlow_add (A 0) (htraj.mean_integrable a ha)
      ((htraj.mean_integrable t (ha.trans ht.1)).mono_set (by
        rw [← hsplit, uIcc_of_le ht.1, uIcc_of_le (ha.trans ht.1)]
        exact Icc_subset_Icc_left ha)), ← htraj.evol_A a ha, ← hsplit] at hphi
    rw [hphi]; dsimp [g]; simp only [phiFlow_def]; congr 2; refine integral_congr_ae ?_
    have hae : ∀ᵐ s : ℝ ∂volume, s ≠ 0 :=
      ae_iff.mpr (by simp only [ne_eq, Decidable.not_not]; exact measure_singleton _)
    filter_upwards [hae] with s hs_ne hs
    rw [uIoc_of_le (sub_nonneg.mpr ht.1)] at hs
    have hx_s : x (a + s) = fun i ↦ x b i + (b - (a + s)) :=
      funext fun i ↦ hx_eq (a + s) ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩ i
    rw [hx_s, meanConc_add_const_self hN]; dsimp [c]; ring_nf
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ((c - (t - a)) - β * g t) t := fun t ↦ by
    have hint : IntervalIntegrable (fun s ↦ Real.exp (β * s) * (c - s)) volume 0 (t - a) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.sub continuous_id)).intervalIntegrable _ _
    have hφ := hasDerivAt_phiFlow_of_continuousOn (A₀ := A a) hint isOpen_univ
      (mem_univ (t - a)) (continuous_const.sub continuous_id).continuousOn
    refine (hφ.comp t ((hasDerivAt_id' t).sub_const a)).congr_deriv ?_
    dsimp [g]; ring
  have hm_bound : ∀ t ∈ Icc a b, c - (t - a) ∈ Icc 0 (β * aMax R β ν) := by
    have hIoo : ∀ u ∈ Ioo a b, c - (u - a) ∈ Icc 0 (β * aMax R β ν) := fun u hu ↦ by
      have hxu : x u = fun i ↦ x b i + (b - u) :=
        funext fun i ↦ hx_eq u ⟨hu.1, hu.2.le⟩ i
      have h_eq : c - (u - a) = meanConc (x u) := by
        rw [hxu, meanConc_add_const_self hN]; dsimp [c]; ring
      rw [h_eq, ← add_mul_aMax_eq (R := R) hνβ]
      exact ⟨meanConc_nonneg fun i ↦ (hQx u (ha.trans hu.1.le) i).1,
        meanConc_le_of_forall_le hN fun i ↦ (hQx u (ha.trans hu.1.le) i).2⟩
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · have hct : Tendsto (fun u ↦ c - (u - a)) (𝓝[>] a) (𝓝 (c - (a - a))) :=
        (continuous_const.sub (continuous_id.sub continuous_const)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      exact isClosed_Icc.mem_of_tendsto hct
        (by filter_upwards [Ioo_mem_nhdsGT hab_lt] with u hu; exact hIoo u hu)
    · rcases eq_or_lt_of_le ht.2 with htb | htb
      · rw [htb, show c - (b - a) = meanConc (x b) by dsimp [c]; ring,
          ← add_mul_aMax_eq (R := R) hνβ]
        exact ⟨meanConc_nonneg fun i ↦ (hQx b (ha.trans hab_lt.le) i).1,
          meanConc_le_of_forall_le hN fun i ↦ (hQx b (ha.trans hab_lt.le) i).2⟩
      · exact hIoo t ⟨hat, htb⟩
  refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun t ↦ (c - (t - a)) - β * A t)
    (convex_Icc a b) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have hcongr := ((hg_deriv t).hasDerivWithinAt (s := Icc a b)).congr
      (fun u hu ↦ hAg u hu) (hAg t ht)
    rwa [← hAg t ht] at hcongr
  · change ‖(c - (t - a)) - β * A t‖ ≤ β * aMax R β ν
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hm_bound t ht
    have hA_mem := hQA t (ha.trans ht.1)
    have h2 : 0 ≤ β * A t ∧ β * A t ≤ β * aMax R β ν :=
      ⟨mul_nonneg hβ_pos.le hA_mem.1, mul_le_mul_of_nonneg_left hA_mem.2 hβ_pos.le⟩
    exact ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩

/-- Uniform `β * A_max`-Lipschitz continuity of `A` on `[0, T]` for any trajectory in `Q`. -/
theorem isDFTrajectory_A_lipschitzOnWith_nonneg {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν τ x₀ A_init x A)
    (hQx : ∀ t, 0 ≤ t → ∀ i, x t i ∈ Icc 0 (R + ν * aMax R β ν))
    (hQA : ∀ s, 0 ≤ s → A s ∈ Icc 0 (aMax R β ν)) {T : ℝ} (hT : 0 ≤ T) :
    LipschitzOnWith ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
      A (Icc 0 T) := by
  classical
  let K_bnd : ℕ := Nat.floor (T / R) + 1
  let F : Finset ℝ := ((Finset.univ ×ˢ Finset.range K_bnd).image
    (fun p : Fin N × ℕ ↦ firingSeq R ν τ (x₀ p.1) A p.2)).filter (fun t ↦ 0 ≤ t ∧ t ≤ T)
  have hF_mem : ∀ i u, 0 ≤ u → u ≤ T → x u i = 0 → u ∈ F := fun i u hu0 huT hzero ↦ by
    obtain ⟨k, rfl⟩ := (htraj.x_eq_zero_iff_exists_firingSeq hR hν.le i hu0).mp hzero
    have hx₀_nn : 0 ≤ x₀ i := by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i
    have hk_lt : k < K_bnd := by
      have h1 : (k : ℝ) ≤ T / R := (le_div_iff₀ hR).mpr
        (by linarith [firingSeq_ge_add_mul_R hR.le hν.le hx₀_nn htraj.A_nonneg k, huT])
      have h2 : T / R < (K_bnd : ℝ) := by
        dsimp [K_bnd]; push_cast; exact Nat.lt_floor_add_one (T / R)
      exact_mod_cast h1.trans_lt h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨(i, k), Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_range.mpr hk_lt⟩, rfl⟩,
      hu0, huT⟩
  have h_empty : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      F.filter (fun c ↦ a < c ∧ c < b) = ∅ →
      LipschitzOnWith ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
        A (Icc a b) := fun a b ha hab hbT hemp ↦
    isDFTrajectory_A_lipschitzOnWith_no_firing hN hR hν hνβ htraj hQx hQA ha hab
      fun i u hu hzero ↦ by
        have huF : u ∈ F.filter (fun c ↦ a < c ∧ c < b) := Finset.mem_filter.mpr
          ⟨hF_mem i u (ha.trans hu.1.le) (hu.2.le.trans hbT) hzero, hu.1, hu.2⟩
        rw [hemp] at huF; exact Finset.notMem_empty u huF
  have h_ind : ∀ n : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      (F.filter (fun c ↦ a < c ∧ c < b)).card ≤ n →
      LipschitzOnWith ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
        A (Icc a b) := by
    intro n
    induction n with
    | zero =>
      intro a b ha hab hbT hcard
      exact h_empty a b ha hab hbT (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))
    | succ n ih =>
      intro a b ha hab hbT hcard
      by_cases hemp : (F.filter (fun c ↦ a < c ∧ c < b)).Nonempty
      · obtain ⟨c, hc⟩ := hemp
        obtain ⟨_, hac, hcb⟩ := Finset.mem_filter.mp hc
        have hsub1 : F.filter (fun d ↦ a < d ∧ d < c) ⊂ F.filter (fun d ↦ a < d ∧ d < b) :=
          (Finset.ssubset_iff_of_subset fun d hd ↦ by
            simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1, hd.2.2.trans hcb⟩).mpr
            ⟨c, hc, fun hc1 ↦ lt_irrefl c (Finset.mem_filter.mp hc1).2.2⟩
        have hsub2 : F.filter (fun d ↦ c < d ∧ d < b) ⊂ F.filter (fun d ↦ a < d ∧ d < b) :=
          (Finset.ssubset_iff_of_subset fun d hd ↦ by
            simp only [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, hac.trans hd.2.1, hd.2.2⟩).mpr
            ⟨c, hc, fun hc2 ↦ lt_irrefl c (Finset.mem_filter.mp hc2).2.1⟩
        exact lipschitzOnWith_Icc_union hac.le hcb.le
          (ih a c ha hac.le (hcb.le.trans hbT)
            (Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hsub1) hcard)))
          (ih c b (ha.trans hac.le) hcb.le hbT
            (Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hsub2) hcard)))
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp; exact h_empty a b ha hab hbT hemp
  exact h_ind F.card 0 T le_rfl hT le_rfl (Finset.card_filter_le _ _)

private theorem isDFTrajectory_A_lipschitzOnWith_of_init {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hτ : 0 ≤ τ)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν τ x₀ A_init x A)
    (hQx : ∀ t, 0 ≤ t → ∀ i, x t i ∈ Icc 0 (R + ν * aMax R β ν))
    (hQA : ∀ s, 0 ≤ s → A s ∈ Icc 0 (aMax R β ν))
    (hA_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
      A_init (Icc (-τ) 0)) {T : ℝ} (hT : 0 ≤ T) :
    LipschitzOnWith ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
      A (Icc (-τ) T) :=
  lipschitzOnWith_Icc_union (neg_nonpos.mpr hτ) hT
    (fun _ hs _ ht ↦ by simpa [htraj.init_A _ hs, htraj.init_A _ ht] using hA_lip hs ht)
    (isDFTrajectory_A_lipschitzOnWith_nonneg hN hR hν hνβ htraj hQx hQA hT)

/-- Uniform `β * A_max`-Lipschitz continuity of `dfTrajA` on `[0, T]` when `(x₀, A_init) ∈ Q`. -/
theorem dfTrajA_lipschitzOnWith_nonneg {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hτ : 0 ≤ τ)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Icc 0 (R + ν * aMax R β ν))
    (hA_init : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν)) {T : ℝ} (hT : 0 ≤ T) :
    LipschitzOnWith ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
      (dfTrajA R β ν τ x₀ A_init) (Icc 0 T) := by
  obtain ⟨hQx, hQA⟩ := dfTraj_mem_box hN hR hν hνβ hτ hx₀ hA_init
  exact isDFTrajectory_A_lipschitzOnWith_nonneg hN hR hν hνβ
    (isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ (fun i ↦ (hx₀ i).1)
      (fun s hs ↦ (hA_init s hs).1))
    hQx (fun s hs ↦ hQA s (by linarith)) hT

/-- Uniform `β * A_max`-Lipschitz continuity of `dfTrajA` on `[-τ, T]` when `(x₀, A_init) ∈ Q`
and `A_init` is `β * A_max`-Lipschitz on `[-τ, 0]`. -/
theorem dfTrajA_lipschitzOnWith_of_init {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hτ : 0 ≤ τ)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    (hx₀ : ∀ i, x₀ i ∈ Icc 0 (R + ν * aMax R β ν))
    (hA_init : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν))
    (hA_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
      A_init (Icc (-τ) 0)) {T : ℝ} (hT : 0 ≤ T) :
    LipschitzOnWith ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
      (dfTrajA R β ν τ x₀ A_init) (Icc (-τ) T) := by
  obtain ⟨hQx, hQA⟩ := dfTraj_mem_box hN hR hν hνβ hτ hx₀ hA_init
  exact isDFTrajectory_A_lipschitzOnWith_of_init hN hR hν hνβ hτ
    (isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ (fun i ↦ (hx₀ i).1)
      (fun s hs ↦ (hA_init s hs).1))
    hQx (fun s hs ↦ hQA s (by linarith)) hA_lip hT

/-! ### 4. Claim 2.3 (`CLAIMORDER`), Sharp Repairs, Counterexample, and Order Preservation -/

private theorem claim_order_core {R β ν τ : ℝ} {N : ℕ}
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hcond : condOrder R β ν)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν τ x₀ A_init x A) (i j : Fin N) (k ℓ : ℕ)
    (ht_mem : firingSeq R ν τ (x₀ j) A ℓ ∈
      Ioo (firingSeq R ν τ (x₀ i) A k) (firingSeq R ν τ (x₀ i) A (k + 1)))
    (hLip : LipschitzOnWith ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
      A (Icc (firingSeq R ν τ (x₀ i) A k - τ) (firingSeq R ν τ (x₀ j) A ℓ - τ))) :
    x (firingSeq R ν τ (x₀ j) A ℓ) i =
        R + ν * A (firingSeq R ν τ (x₀ i) A k - τ) -
          (firingSeq R ν τ (x₀ j) A ℓ - firingSeq R ν τ (x₀ i) A k) ∧
      R + ν * A (firingSeq R ν τ (x₀ i) A k - τ) -
          (firingSeq R ν τ (x₀ j) A ℓ - firingSeq R ν τ (x₀ i) A k) <
        R + ν * A (firingSeq R ν τ (x₀ j) A ℓ - τ) ∧
      Tendsto (fun t ↦ x t i) (𝓝[>] firingSeq R ν τ (x₀ j) A ℓ)
        (𝓝 (x (firingSeq R ν τ (x₀ j) A ℓ) i)) ∧
      Tendsto (fun t ↦ x t j) (𝓝[>] firingSeq R ν τ (x₀ j) A ℓ)
        (𝓝 (R + ν * A (firingSeq R ν τ (x₀ j) A ℓ - τ))) := by
  let t₁ := firingSeq R ν τ (x₀ i) A k
  let t₂ := firingSeq R ν τ (x₀ j) A ℓ
  let t₁' := firingSeq R ν τ (x₀ i) A (k + 1)
  have hx_eq : x t₂ i = R + ν * A (t₁ - τ) - (t₂ - t₁) := by
    have hxb := htraj.x_between_firings i k t₂ ht_mem.1 ht_mem.2.le
    change x t₂ i = t₁' - t₂ at hxb
    dsimp [t₁'] at hxb; rw [firingSeq_succ] at hxb; linarith
  have hdist := hLip.dist_le_mul (t₁ - τ) (left_mem_Icc.mpr (by linarith [ht_mem.1]))
    (t₂ - τ) (right_mem_Icc.mpr (by linarith [ht_mem.1]))
  change |A (t₁ - τ) - A (t₂ - τ)| ≤ (β * aMax R β ν) * |t₁ - τ - (t₂ - τ)| at hdist
  rw [show t₁ - τ - (t₂ - τ) = -(t₂ - t₁) by ring, abs_neg,
    abs_of_pos (sub_pos.mpr ht_mem.1)] at hdist
  have hdiff_le : A (t₁ - τ) - A (t₂ - τ) ≤ (β * aMax R β ν) * (t₂ - t₁) := (abs_le.mp hdist).2
  have hν_lt : ν * (A (t₁ - τ) - A (t₂ - τ)) < t₂ - t₁ := by
    have h1 := mul_le_mul_of_nonneg_left hdiff_le hν.le
    have h2 := mul_lt_mul_of_pos_right (condOrder_mul_aMax_lt_one hR (hν.trans hνβ) hcond)
      (sub_pos.mpr ht_mem.1)
    nlinarith
  have htend_i : Tendsto (fun t ↦ x t i) (𝓝[>] t₂) (𝓝 (x t₂ i)) := by
    have hev : (fun t ↦ x t i) =ᶠ[𝓝[>] t₂] (fun t ↦ t₁' - t) := by
      filter_upwards [Ioc_mem_nhdsGT ht_mem.2] with s hs
      exact htraj.x_between_firings i k s (ht_mem.1.trans hs.1) hs.2
    rw [tendsto_congr' hev]
    have hcont : Tendsto (fun t ↦ t₁' - t) (𝓝[>] t₂) (𝓝 (t₁' - t₂)) :=
      (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [← htraj.x_between_firings i k t₂ ht_mem.1 ht_mem.2.le] at hcont
  exact ⟨hx_eq, by linarith, htend_i, htraj.tendsto_right_firingSeq hR hν.le j ℓ⟩

/-- **Claim 2.3 (`CLAIMORDER`), sharp unconditional repair for `k ≥ 1`**: for every firing
interval `(t_i^k, t_i^{k+1})` with `1 ≤ k` (`t_i^k ≥ R > τ`), any trajectory in `Q` under
`(CONDORDER)` satisfies `x_i((t_j^ℓ)^+) < x_j((t_j^ℓ)^+)` whenever
`t_j^ℓ ∈ (t_i^k, t_i^{k+1})`. -/
theorem claim_order_of_succ {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hcond : condOrder R β ν) (hτ : 0 ≤ τ)
    (hτR : τ < R) {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν τ x₀ A_init x A)
    (hQx : ∀ t, 0 ≤ t → ∀ i, x t i ∈ Icc 0 (R + ν * aMax R β ν))
    (hQA : ∀ s, 0 ≤ s → A s ∈ Icc 0 (aMax R β ν))
    {i j : Fin N} {k ℓ : ℕ} (hk : 1 ≤ k)
    (ht_mem : firingSeq R ν τ (x₀ j) A ℓ ∈
      Ioo (firingSeq R ν τ (x₀ i) A k) (firingSeq R ν τ (x₀ i) A (k + 1))) :
    x (firingSeq R ν τ (x₀ j) A ℓ) i =
        R + ν * A (firingSeq R ν τ (x₀ i) A k - τ) -
          (firingSeq R ν τ (x₀ j) A ℓ - firingSeq R ν τ (x₀ i) A k) ∧
      R + ν * A (firingSeq R ν τ (x₀ i) A k - τ) -
          (firingSeq R ν τ (x₀ j) A ℓ - firingSeq R ν τ (x₀ i) A k) <
        R + ν * A (firingSeq R ν τ (x₀ j) A ℓ - τ) ∧
      Tendsto (fun t ↦ x t i) (𝓝[>] firingSeq R ν τ (x₀ j) A ℓ)
        (𝓝 (x (firingSeq R ν τ (x₀ j) A ℓ) i)) ∧
      Tendsto (fun t ↦ x t j) (𝓝[>] firingSeq R ν τ (x₀ j) A ℓ)
        (𝓝 (R + ν * A (firingSeq R ν τ (x₀ j) A ℓ - τ))) := by
  have hx₀_nn : 0 ≤ x₀ i := by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i
  have hge := firingSeq_ge_add_mul_R hR.le hν.le hx₀_nn htraj.A_nonneg k
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht2_nn : 0 ≤ firingSeq R ν τ (x₀ j) A ℓ :=
    firingSeq_nonneg hR.le hν.le (by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl j)
      htraj.A_nonneg ℓ
  exact claim_order_core hR hν hνβ hcond htraj i j k ℓ ht_mem
    ((isDFTrajectory_A_lipschitzOnWith_nonneg hN hR hν hνβ htraj hQx hQA ht2_nn).mono
      (Icc_subset_Icc (by nlinarith [hτR]) (by linarith)))

/-- **Claim 2.3 (`CLAIMORDER`), sharp repair for `τ = 0`**: when `τ = 0`, the firing-order
property holds unconditionally for all `k : ℕ`, including `k = 0`. -/
theorem claim_order_of_tau_zero {R β ν : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hcond : condOrder R β ν)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν 0 x₀ A_init x A)
    (hQx : ∀ t, 0 ≤ t → ∀ i, x t i ∈ Icc 0 (R + ν * aMax R β ν))
    (hQA : ∀ s, 0 ≤ s → A s ∈ Icc 0 (aMax R β ν))
    {i j : Fin N} {k ℓ : ℕ}
    (ht_mem : firingSeq R ν 0 (x₀ j) A ℓ ∈
      Ioo (firingSeq R ν 0 (x₀ i) A k) (firingSeq R ν 0 (x₀ i) A (k + 1))) :
    x (firingSeq R ν 0 (x₀ j) A ℓ) i =
        R + ν * A (firingSeq R ν 0 (x₀ i) A k - 0) -
          (firingSeq R ν 0 (x₀ j) A ℓ - firingSeq R ν 0 (x₀ i) A k) ∧
      R + ν * A (firingSeq R ν 0 (x₀ i) A k - 0) -
          (firingSeq R ν 0 (x₀ j) A ℓ - firingSeq R ν 0 (x₀ i) A k) <
        R + ν * A (firingSeq R ν 0 (x₀ j) A ℓ - 0) ∧
      Tendsto (fun t ↦ x t i) (𝓝[>] firingSeq R ν 0 (x₀ j) A ℓ)
        (𝓝 (x (firingSeq R ν 0 (x₀ j) A ℓ) i)) ∧
      Tendsto (fun t ↦ x t j) (𝓝[>] firingSeq R ν 0 (x₀ j) A ℓ)
        (𝓝 (R + ν * A (firingSeq R ν 0 (x₀ j) A ℓ - 0))) := by
  have ht1_nn : 0 ≤ firingSeq R ν 0 (x₀ i) A k :=
    firingSeq_nonneg hR.le hν.le (by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i)
      htraj.A_nonneg k
  have ht2_nn : 0 ≤ firingSeq R ν 0 (x₀ j) A ℓ :=
    firingSeq_nonneg hR.le hν.le (by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl j)
      htraj.A_nonneg ℓ
  exact claim_order_core hR hν hνβ hcond htraj i j k ℓ ht_mem
    ((isDFTrajectory_A_lipschitzOnWith_nonneg hN hR hν hνβ htraj hQx hQA ht2_nn).mono
      (Icc_subset_Icc (by linarith) (by linarith)))

/-- **Claim 2.3 (`CLAIMORDER`), sharp repair for all `k ≥ 0`**: when `A_init` is also
`β * A_max`-Lipschitz on `[-τ, 0]`, the firing-order property holds for all `k : ℕ`, including
`k = 0`. -/
theorem claim_order_of_lipschitz {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hcond : condOrder R β ν) (hτ : 0 ≤ τ)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν τ x₀ A_init x A)
    (hQx : ∀ t, 0 ≤ t → ∀ i, x t i ∈ Icc 0 (R + ν * aMax R β ν))
    (hQA : ∀ s, 0 ≤ s → A s ∈ Icc 0 (aMax R β ν))
    (hA_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
      A_init (Icc (-τ) 0)) {i j : Fin N} {k ℓ : ℕ}
    (ht_mem : firingSeq R ν τ (x₀ j) A ℓ ∈
      Ioo (firingSeq R ν τ (x₀ i) A k) (firingSeq R ν τ (x₀ i) A (k + 1))) :
    x (firingSeq R ν τ (x₀ j) A ℓ) i =
        R + ν * A (firingSeq R ν τ (x₀ i) A k - τ) -
          (firingSeq R ν τ (x₀ j) A ℓ - firingSeq R ν τ (x₀ i) A k) ∧
      R + ν * A (firingSeq R ν τ (x₀ i) A k - τ) -
          (firingSeq R ν τ (x₀ j) A ℓ - firingSeq R ν τ (x₀ i) A k) <
        R + ν * A (firingSeq R ν τ (x₀ j) A ℓ - τ) ∧
      Tendsto (fun t ↦ x t i) (𝓝[>] firingSeq R ν τ (x₀ j) A ℓ)
        (𝓝 (x (firingSeq R ν τ (x₀ j) A ℓ) i)) ∧
      Tendsto (fun t ↦ x t j) (𝓝[>] firingSeq R ν τ (x₀ j) A ℓ)
        (𝓝 (R + ν * A (firingSeq R ν τ (x₀ j) A ℓ - τ))) := by
  have ht1_nn : 0 ≤ firingSeq R ν τ (x₀ i) A k :=
    firingSeq_nonneg hR.le hν.le (by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl i)
      htraj.A_nonneg k
  have ht2_nn : 0 ≤ firingSeq R ν τ (x₀ j) A ℓ :=
    firingSeq_nonneg hR.le hν.le (by simpa [htraj.init_x] using htraj.x_nonneg 0 le_rfl j)
      htraj.A_nonneg ℓ
  exact claim_order_core hR hν hνβ hcond htraj i j k ℓ ht_mem
    ((isDFTrajectory_A_lipschitzOnWith_of_init hN hR hν hνβ hτ htraj hQx hQA hA_lip ht2_nn).mono
      (Icc_subset_Icc (by linarith) (by linarith)))

/-- Genuine counterexample showing Claim 2.3 fails at `k = 0` when `τ > 0` without assuming
`A_init` is `β * A_max`-Lipschitz on `[-τ, 0]`, even with `A_init ∈ C^∞` and `(x, A) ∈ Q`. -/
theorem counterexample_claim_order_k0 :
    let N : ℕ := 2
    let R : ℝ := 1
    let β : ℝ := 1
    let ν : ℝ := 1 / 4
    let τ : ℝ := 1 / 2
    let x₀ : Fin N → ℝ := fun i ↦ if i.1 = 0 then 0 else 1 / 10
    let A_init : ℝ → ℝ := fun s ↦ (4 / 3) * (-2 * s) ^ 4
    let x := dfTrajX R β ν τ x₀ A_init
    let A := dfTrajA R β ν τ x₀ A_init
    0 < N ∧ 0 < R ∧ 0 < β ∧ 0 < ν ∧ ν < β ∧ condOrder R β ν ∧ 0 < τ ∧ τ < R ∧
      ContDiff ℝ ⊤ A_init ∧
      IsDFTrajectory R β ν τ x₀ A_init x A ∧
      (∀ t, 0 ≤ t → ∀ i, x t i ∈ Icc 0 (R + ν * aMax R β ν)) ∧
      (∀ s, -τ ≤ s → A s ∈ Icc 0 (aMax R β ν)) ∧
      firingSeq R ν τ (x₀ ⟨1, by decide⟩) A 0 ∈
        Ioo (firingSeq R ν τ (x₀ ⟨0, by decide⟩) A 0)
          (firingSeq R ν τ (x₀ ⟨0, by decide⟩) A 1) ∧
      R + ν * A (firingSeq R ν τ (x₀ ⟨1, by decide⟩) A 0 - τ) <
        x (firingSeq R ν τ (x₀ ⟨1, by decide⟩) A 0) ⟨0, by decide⟩ ∧
      Tendsto (fun t ↦ x t ⟨0, by decide⟩)
        (𝓝[>] firingSeq R ν τ (x₀ ⟨1, by decide⟩) A 0) (𝓝 (37 / 30)) ∧
      Tendsto (fun t ↦ x t ⟨1, by decide⟩)
        (𝓝[>] firingSeq R ν τ (x₀ ⟨1, by decide⟩) A 0) (𝓝 (2131 / 1875)) := by
  dsimp only
  let x₀ : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 0 else 1 / 10
  let A_init : ℝ → ℝ := fun s ↦ (4 / 3) * (-2 * s) ^ 4
  let x := dfTrajX 1 1 (1 / 4) (1 / 2) x₀ A_init
  let A := dfTrajA 1 1 (1 / 4) (1 / 2) x₀ A_init
  have hx₀_Q : ∀ i : Fin 2, x₀ i ∈ Icc 0 (1 + (1 / 4) * aMax 1 1 (1 / 4)) := fun i ↦ by
    rw [aMax_def]; dsimp [x₀]; split_ifs <;> constructor <;> norm_num
  have hA_Q : ∀ s ∈ Icc (-(1 / 2 : ℝ)) 0, A_init s ∈ Icc 0 (aMax 1 1 (1 / 4)) := fun s hs ↦ by
    rw [aMax_def]; dsimp [A_init]
    have h1 : 0 ≤ -2 * s := by linarith [hs.2]
    have hpow : (-2 * s) ^ 4 ≤ 1 := pow_le_one₀ h1 (by linarith [hs.1])
    constructor <;> nlinarith [pow_nonneg h1 4]
  have htraj := isDFTrajectory_dfTraj (R := 1) (β := 1) (ν := 1 / 4) (τ := 1 / 2)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (fun i ↦ (hx₀_Q i).1) (fun s hs ↦ (hA_Q s hs).1)
  have hbox := dfTraj_mem_box (R := 1) (β := 1) (ν := 1 / 4) (τ := 1 / 2)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀_Q hA_Q
  have hAmhalf : A (-(1 / 2 : ℝ)) = 4 / 3 := by
    rw [show A (-(1 / 2)) = dfTrajA 1 1 (1 / 4) (1 / 2) x₀ A_init (-(1 / 2)) from rfl,
      dfTrajA_of_nonpos _ _ _ _ _ _ (by norm_num)]
    dsimp [A_init]; norm_num
  have ht01 : firingSeq 1 (1 / 4) (1 / 2) (x₀ ⟨0, by decide⟩) A 1 = 4 / 3 := by
    rw [firingSeq_succ, firingSeq_zero]; dsimp [x₀]; norm_num [hAmhalf]
  have hAm25 : A (-(2 / 5 : ℝ)) = 1024 / 1875 := by
    rw [show A (-(2 / 5)) = dfTrajA 1 1 (1 / 4) (1 / 2) x₀ A_init (-(2 / 5)) from rfl,
      dfTrajA_of_nonpos _ _ _ _ _ _ (by norm_num)]
    dsimp [A_init]; norm_num
  have hx_seg : ∀ t ∈ Ioc (0 : ℝ) (4 / 3), x t ⟨0, by decide⟩ = 4 / 3 - t := fun t ht ↦ by
    have h := htraj.x_between_firings ⟨0, by decide⟩ 0 t
      (by rw [firingSeq_zero]; dsimp [x₀]; simpa using ht.1)
      (by change _ ≤ firingSeq 1 (1 / 4) (1 / 2) (x₀ ⟨0, by decide⟩) A 1; rw [ht01]; exact ht.2)
    change x t ⟨0, by decide⟩ = firingSeq 1 (1 / 4) (1 / 2) (x₀ ⟨0, by decide⟩) A 1 - t at h
    rwa [ht01] at h
  have htend0 : Tendsto (fun t ↦ x t ⟨0, by decide⟩) (𝓝[>] (1 / 10)) (𝓝 (37 / 30)) := by
    have hev : (fun t ↦ x t ⟨0, by decide⟩) =ᶠ[𝓝[>] (1 / 10)] (fun t ↦ (4 / 3 : ℝ) - t) := by
      filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1 / 10 : ℝ) < 4 / 3)] with t ht
      exact hx_seg t ⟨by linarith [ht.1], ht.2⟩
    rw [tendsto_congr' hev]
    have hc : Tendsto (fun t : ℝ ↦ (4 / 3 : ℝ) - t) (𝓝[>] (1 / 10)) (𝓝 (4 / 3 - 1 / 10)) :=
      (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [show (4 / 3 - 1 / 10 : ℝ) = 37 / 30 by norm_num] at hc
  have htend1 := htraj.tendsto_right_firingSeq (by norm_num) (by norm_num) ⟨1, by decide⟩ 0
  have hrhs_val : (1 : ℝ) + (1 / 4) * A (1 / 10 - 1 / 2) = 2131 / 1875 := by
    rw [show (1 / 10 - 1 / 2 : ℝ) = -(2 / 5) by norm_num, hAm25]; norm_num
  have hx1_val : x₀ ⟨1, by decide⟩ = 1 / 10 := by simp [x₀]
  rw [firingSeq_zero, hx1_val, hrhs_val] at htend1
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [condOrder_def]; norm_num, by norm_num, by norm_num,
    contDiff_const.mul ((contDiff_const.mul contDiff_id).pow 4),
    htraj, hbox.1, hbox.2, ?_, ?_, ?_, ?_⟩
  · rw [firingSeq_zero, firingSeq_zero, ht01]; dsimp [x₀]; exact ⟨by norm_num, by norm_num⟩
  · rw [firingSeq_zero]
    change 1 + (1 / 4 : ℝ) * A (1 / 10 - 1 / 2) < x (1 / 10) ⟨0, by decide⟩
    rw [hrhs_val, hx_seg (1 / 10) ⟨by norm_num, by norm_num⟩]; norm_num
  · rw [firingSeq_zero]; simpa [x₀, A_init, x] using htend0
  · rw [firingSeq_zero]; simpa [x₀, A_init, x] using htend1

/-- **Order preservation lemma**: under `(CONDORDER)`, `Q`-invariance, `β * A_max`-Lipschitz
continuity of `A_init` on `[-τ, 0]`, `x₀_{N-1} = 0`, and `max_i x₀_i < R + ν A_init(-τ)`,
no oscillator fires a second time before `t_R = R + ν A_init(-τ)` (recall
`firingSeq ... 0 = t_i^1` and `firingSeq ... 1 = t_i^2`), the concentrations at `t_R` satisfy the
return-map formula and preserve the ordering of `x₀` strictly, vanish iff `x₀ i = 0`, and remain
strictly below `R + ν A(t_R - τ)`. -/
theorem firingMap_order_preserved {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hcond : condOrder R β ν) (hτ : 0 ≤ τ)
    {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ} {x : ℝ → Fin N → ℝ} {A : ℝ → ℝ}
    (htraj : IsDFTrajectory R β ν τ x₀ A_init x A)
    (hx₀_Q : ∀ i, x₀ i ∈ Icc 0 (R + ν * aMax R β ν))
    (hA_Q : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν))
    (hA_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
      A_init (Icc (-τ) 0))
    (hx₀_last : x₀ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hmax_lt : maxConc hN x₀ < R + ν * A_init (-τ)) :
    let tR := R + ν * A_init (-τ)
    (∀ i : Fin N, firingSeq R ν τ (x₀ i) A 0 = x₀ i ∧
      tR ≤ firingSeq R ν τ (x₀ i) A 1 ∧
      (firingSeq R ν τ (x₀ i) A 1 = tR ↔ x₀ i = 0)) ∧
      (∀ i : Fin N, x tR i = x₀ i + ν * (A (x₀ i - τ) - A_init (-τ))) ∧
      (∀ i j : Fin N, x₀ i ≤ x₀ j → x tR i ≤ x tR j) ∧
      (∀ i j : Fin N, x₀ i < x₀ j → x tR i < x tR j) ∧
      (∀ i : Fin N, x tR i = 0 ↔ x₀ i = 0) ∧
      (∀ i : Fin N, x tR i < R + ν * A (tR - τ)) := by
  let tR := R + ν * A_init (-τ)
  have hAmτ : A (-τ) = A_init (-τ) := htraj.init_A (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩
  have htR_pos : 0 < tR := by
    dsimp [tR]; linarith [mul_nonneg hν.le (hA_Q (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩).1]
  obtain ⟨hQx, hQA⟩ := isDFTrajectory_mem_box hN hR hν hνβ hτ htraj hx₀_Q hA_Q
  have hLip := isDFTrajectory_A_lipschitzOnWith_of_init hN hR hν hνβ hτ htraj hQx
    (fun s hs ↦ hQA s (by linarith)) hA_lip htR_pos.le
  have hcond_lt := condOrder_mul_aMax_lt_one hR (hν.trans hνβ) hcond
  have hlip_abs : ∀ a b, -τ ≤ a → a ≤ b → b ≤ tR →
      ν * |A b - A a| ≤ (ν * (β * aMax R β ν)) * (b - a) := fun a b ha hab hb ↦ by
    have hd := hLip.dist_le_mul b ⟨ha.trans hab, hb⟩ a ⟨ha, hab.trans hb⟩
    change |A b - A a| ≤ (β * aMax R β ν) * |b - a| at hd
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hd
    nlinarith [mul_le_mul_of_nonneg_left hd hν.le]
  have hlip_diff : ∀ a b, -τ ≤ a → a ≤ b → b ≤ tR →
      ν * (A a - A b) ≤ (ν * (β * aMax R β ν)) * (b - a) := fun a b ha hab hb ↦
    le_trans (mul_le_mul_of_nonneg_left
      (by rw [← neg_sub]; exact neg_le_abs (A b - A a)) hν.le) (hlip_abs a b ha hab hb)
  have h1 : ∀ i : Fin N, firingSeq R ν τ (x₀ i) A 0 = x₀ i ∧
      tR ≤ firingSeq R ν τ (x₀ i) A 1 ∧
      (firingSeq R ν τ (x₀ i) A 1 = tR ↔ x₀ i = 0) := fun i ↦ by
    have hxi_nn := (hx₀_Q i).1; have hxi_lt := (le_maxConc hN x₀ i).trans_lt hmax_lt
    have hmono := hlip_diff (-τ) (x₀ i - τ) le_rfl (by linarith) (by linarith)
    rw [show x₀ i - τ - -τ = x₀ i by ring] at hmono
    refine ⟨firingSeq_zero R ν τ (x₀ i) A, ?_, ?_⟩
    · rw [firingSeq_succ, firingSeq_zero]; dsimp [tR]; rw [← hAmτ]; nlinarith
    · constructor
      · intro heq; by_contra hne
        have hxi_pos : 0 < x₀ i := lt_of_le_of_ne hxi_nn (Ne.symm hne)
        rw [firingSeq_succ, firingSeq_zero] at heq; dsimp [tR] at heq; rw [← hAmτ] at heq
        nlinarith
      · intro h0; rw [firingSeq_succ, firingSeq_zero, h0, zero_add, zero_sub, hAmτ]
  have h2 : ∀ i : Fin N, x tR i = x₀ i + ν * (A (x₀ i - τ) - A_init (-τ)) := fun i ↦ by
    have hxi_lt : firingSeq R ν τ (x₀ i) A 0 < tR :=
      (h1 i).1.symm ▸ (le_maxConc hN x₀ i).trans_lt hmax_lt
    rw [htraj.x_between_firings i 0 tR hxi_lt (h1 i).2.1, firingSeq_succ, firingSeq_zero]
    dsimp [tR]; ring
  have h34 : ∀ i j : Fin N, x₀ i ≤ x₀ j →
      (1 - ν * (β * aMax R β ν)) * (x₀ j - x₀ i) ≤ x tR j - x tR i := fun i j hij ↦ by
    have hxi_nn := (hx₀_Q i).1; have hxj_lt := (le_maxConc hN x₀ j).trans_lt hmax_lt
    have habs := hlip_abs (x₀ i - τ) (x₀ j - τ) (by linarith) (by linarith) (by linarith)
    rw [show x₀ j - τ - (x₀ i - τ) = x₀ j - x₀ i by ring] at habs
    have hlow := mul_le_mul_of_nonneg_left (neg_abs_le (A (x₀ j - τ) - A (x₀ i - τ))) hν.le
    rw [h2 j, h2 i]; linarith
  have h5 : ∀ i : Fin N, x tR i = 0 ↔ x₀ i = 0 := fun i ↦ ⟨fun hzero ↦ by
    by_contra hne
    let j0 : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    have hpos : 0 < x₀ i := lt_of_le_of_ne (hx₀_Q i).1 (Ne.symm hne)
    have h_gap := h34 j0 i (by rw [hx₀_last]; exact hpos.le)
    have hj0_zero : x tR j0 = 0 := by rw [h2 j0, hx₀_last, zero_sub, hAmτ]; ring
    have hpos_rhs : 0 < (1 - ν * (β * aMax R β ν)) * (x₀ i - x₀ j0) :=
      mul_pos (sub_pos.mpr hcond_lt) (by rw [hx₀_last, sub_zero]; exact hpos)
    linarith, fun h0 ↦ by rw [h2 i, h0, zero_sub, hAmτ]; ring⟩
  have h6 : ∀ i : Fin N, x tR i < R + ν * A (tR - τ) := fun i ↦ by
    have hxi_nn := (hx₀_Q i).1; have hxi_lt := (le_maxConc hN x₀ i).trans_lt hmax_lt
    have hmono := hlip_diff (x₀ i - τ) (tR - τ) (by linarith) (by linarith) (by linarith)
    rw [show tR - τ - (x₀ i - τ) = tR - x₀ i by ring] at hmono
    have hlt2 := mul_lt_mul_of_pos_right hcond_lt (sub_pos.mpr hxi_lt)
    rw [h2 i]; dsimp [tR] at *; linarith
  exact ⟨h1, h2, fun i j hij ↦ by
      linarith [h34 i j hij, mul_nonneg (sub_nonneg.mpr hcond_lt.le) (sub_nonneg.mpr hij)],
    fun i j hij ↦ by
      linarith [h34 i j hij.le, mul_pos (sub_pos.mpr hcond_lt) (sub_pos.mpr hij)],
    h5, h6⟩

/-! ### 5. Section 2.2.4 (`S-RETMAP`): Full and Finite-Dimensional Return Maps -/

/-- Return time `t_R := R + ν A(-τ)` to the Poincaré section `x_{N-1} = 0`. -/
noncomputable def returnTime (R ν τ : ℝ) (A_init : ℝ → ℝ) : ℝ :=
  R + ν * A_init (-τ)

theorem returnTime_def (R ν τ : ℝ) (A_init : ℝ → ℝ) :
    returnTime R ν τ A_init = R + ν * A_init (-τ) := by rfl

theorem returnTime_pos {R ν τ : ℝ} {A_init : ℝ → ℝ} (hR : 0 < R) (hν : 0 ≤ ν)
    (hA : 0 ≤ A_init (-τ)) : 0 < returnTime R ν τ A_init := by
  rw [returnTime_def]; linarith [mul_nonneg hν hA]

/-- Repressor component of the trajectory return map `(x₀, A_init) ↦ x(t_R)`. -/
noncomputable def returnMapTrajX (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A_init : ℝ → ℝ) :
    Fin N → ℝ :=
  dfTrajX R β ν τ x₀ A_init (returnTime R ν τ A_init)

theorem returnMapTrajX_def (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A_init : ℝ → ℝ) :
    returnMapTrajX R β ν τ x₀ A_init = dfTrajX R β ν τ x₀ A_init (returnTime R ν τ A_init) := by
  rfl

/-- Activator history component of the trajectory return map
`(x₀, A_init) ↦ (s ↦ A(t_R + s))`. -/
noncomputable def returnMapTrajA (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A_init : ℝ → ℝ) :
    ℝ → ℝ :=
  fun s ↦ dfTrajA R β ν τ x₀ A_init (returnTime R ν τ A_init + s)

theorem returnMapTrajA_def (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A_init : ℝ → ℝ) :
    returnMapTrajA R β ν τ x₀ A_init =
      fun s ↦ dfTrajA R β ν τ x₀ A_init (returnTime R ν τ A_init + s) := by rfl

@[simp]
theorem returnMapTrajA_apply (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A_init : ℝ → ℝ) (s : ℝ) :
    returnMapTrajA R β ν τ x₀ A_init s =
      dfTrajA R β ν τ x₀ A_init (returnTime R ν τ A_init + s) := by rfl

/-- `n`-fold iteration of the full trajectory return map on `(Fin N → ℝ) × (ℝ → ℝ)`. -/
noncomputable def returnMapIter (R β ν τ : ℝ) {N : ℕ} (n : ℕ)
    (p : (Fin N → ℝ) × (ℝ → ℝ)) : (Fin N → ℝ) × (ℝ → ℝ) :=
  (fun q ↦ (returnMapTrajX R β ν τ q.1 q.2, returnMapTrajA R β ν τ q.1 q.2))^[n] p

theorem returnMapIter_def (R β ν τ : ℝ) {N : ℕ} (n : ℕ) (p : (Fin N → ℝ) × (ℝ → ℝ)) :
    returnMapIter R β ν τ n p =
      (fun q ↦ (returnMapTrajX R β ν τ q.1 q.2, returnMapTrajA R β ν τ q.1 q.2))^[n] p := by
  rfl

@[simp]
theorem returnMapIter_zero (R β ν τ : ℝ) {N : ℕ} (p : (Fin N → ℝ) × (ℝ → ℝ)) :
    returnMapIter R β ν τ 0 p = p := by rfl

@[simp]
theorem returnMapIter_succ (R β ν τ : ℝ) {N : ℕ} (n : ℕ) (p : (Fin N → ℝ) × (ℝ → ℝ)) :
    returnMapIter R β ν τ (n + 1) p =
      (returnMapTrajX R β ν τ (returnMapIter R β ν τ n p).1 (returnMapIter R β ν τ n p).2,
        returnMapTrajA R β ν τ (returnMapIter R β ν τ n p).1
          (returnMapIter R β ν τ n p).2) := by
  rw [returnMapIter_def, Function.iterate_succ_apply']; rfl

/-- Iterates of `returnMapIter` track `(dfTrajX, dfTrajA)` at firing instants `t_{N-1}^n` while
preserving `Q`, `β * A_max`-Lipschitz continuity on `[-τ, 0]`, `x_{N-1} = 0`, and
`max_i x_i < returnTime`. -/
theorem returnMapIter_eq_dfTraj {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hcond : condOrder R β ν) (hτ : 0 ≤ τ)
    (hτR : τ < R) {x₀ : Fin N → ℝ} {A_init : ℝ → ℝ}
    (hx₀_Q : ∀ i, x₀ i ∈ Icc 0 (R + ν * aMax R β ν))
    (hA_Q : ∀ s ∈ Icc (-τ) 0, A_init s ∈ Icc 0 (aMax R β ν))
    (hA_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
      A_init (Icc (-τ) 0))
    (hx₀_last : x₀ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hmax_lt : maxConc hN x₀ < returnTime R ν τ A_init) :
    let x := dfTrajX R β ν τ x₀ A_init
    let A := dfTrajA R β ν τ x₀ A_init
    let tSeq := firingSeq R ν τ (x₀ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) A
    ∀ n : ℕ,
      (returnMapIter R β ν τ n (x₀, A_init)).1 = x (tSeq n) ∧
        (∀ s ≤ 0, (returnMapIter R β ν τ n (x₀, A_init)).2 s = A (tSeq n + s)) ∧
        (∀ i, (returnMapIter R β ν τ n (x₀, A_init)).1 i ∈ Icc 0 (R + ν * aMax R β ν)) ∧
        (∀ s ∈ Icc (-τ) 0, (returnMapIter R β ν τ n (x₀, A_init)).2 s ∈ Icc 0 (aMax R β ν)) ∧
        LipschitzOnWith ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
          (returnMapIter R β ν τ n (x₀, A_init)).2 (Icc (-τ) 0) ∧
        (returnMapIter R β ν τ n (x₀, A_init)).1 ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 ∧
        maxConc hN (returnMapIter R β ν τ n (x₀, A_init)).1 <
          returnTime R ν τ (returnMapIter R β ν τ n (x₀, A_init)).2 := by
  intro x A tSeq n
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have htraj := isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ
    (fun i ↦ (hx₀_Q i).1) (fun s hs ↦ (hA_Q s hs).1)
  obtain ⟨hQx, hQA⟩ := dfTraj_mem_box hN hR hν hνβ hτ hx₀_Q hA_Q
  induction n with
  | zero =>
    have ht0 : tSeq 0 = 0 := by dsimp [tSeq]; rw [firingSeq_zero, hx₀_last]
    refine ⟨?_, fun s hs ↦ ?_, hx₀_Q, hA_Q, hA_lip, hx₀_last, hmax_lt⟩
    · dsimp [x]; rw [returnMapIter_zero, ht0, dfTrajX_of_nonpos _ _ _ _ _ _ le_rfl]
    · dsimp [A]; rw [returnMapIter_zero, ht0, zero_add, dfTrajA_of_nonpos _ _ _ _ _ _ hs]
  | succ n ih =>
    obtain ⟨ihx, ihA, ihQx, ihQA, ihLip, ihLast, ihMax⟩ := ih
    let pn := returnMapIter R β ν τ n (x₀, A_init)
    let tR := returnTime R ν τ pn.2
    have htₙ_nn : 0 ≤ tSeq n := firingSeq_nonneg hR.le hν.le (hx₀_Q iLast).1 htraj.A_nonneg n
    have hAmτ : pn.2 (-τ) = A (tSeq n - τ) := by
      simpa [sub_eq_add_neg] using ihA (-τ) (neg_nonpos.mpr hτ)
    have htR_eq : tR = R + ν * A (tSeq n - τ) := by dsimp [tR]; rw [returnTime_def, hAmτ]
    have ht_succ : tSeq (n + 1) = tSeq n + tR := by
      dsimp [tSeq]; rw [firingSeq_succ, htR_eq]; ring
    have htR_ge_R : R ≤ tR := by
      rw [htR_eq]; linarith [mul_nonneg hν.le (hQA (tSeq n - τ) (by linarith)).1]
    have htR_pos : 0 < tR := hR.trans_le htR_ge_R
    obtain ⟨hx_sh, hA_sh⟩ := (htraj.shift hR hν.le hτ htₙ_nn).eq_dfTraj hN hR hν.le hτ
    obtain ⟨hcx, hcA⟩ := dfTraj_congr_of_lt_tau (β := β) (A₂ := fun s ↦ A (s + tSeq n))
      hN hR hν.le hτ hτR (fun i ↦ (ihQx i).1) (fun s hs ↦ (ihQA s hs).1)
      (by simpa [add_comm] using ihA 0 le_rfl)
      (fun i _ ↦ by rw [ihA (pn.1 i - τ) (by linarith), add_comm])
    have hp1_x : (returnMapIter R β ν τ (n + 1) (x₀, A_init)).1 = x (tSeq (n + 1)) := by
      rw [returnMapIter_succ, returnMapTrajX_def]
      change dfTrajX R β ν τ pn.1 pn.2 tR = _
      rw [hcx tR htR_pos.le, ihx, ← hx_sh tR htR_pos.le, ht_succ, add_comm]
    have hp1_A : ∀ s ≤ 0, (returnMapIter R β ν τ (n + 1) (x₀, A_init)).2 s =
        A (tSeq (n + 1) + s) := fun s hs ↦ by
      rw [returnMapIter_succ]; dsimp only; rw [returnMapTrajA_apply]
      change dfTrajA R β ν τ pn.1 pn.2 (tR + s) = _
      by_cases hle : tR + s ≤ 0
      · rw [dfTrajA_of_nonpos _ _ _ _ _ _ hle, ihA (tR + s) hle, ht_succ, add_assoc]
      · rw [hcA (tR + s) (not_le.mp hle).le, ihx, ← hA_sh (tR + s) (by linarith), ht_succ]
        ring_nf; rfl
    have ht1_nn : 0 ≤ tSeq (n + 1) :=
      firingSeq_nonneg hR.le hν.le (hx₀_Q iLast).1 htraj.A_nonneg (n + 1)
    have hA_lip_all := dfTrajA_lipschitzOnWith_of_init hN hR hν hνβ hτ hx₀_Q hA_Q hA_lip ht1_nn
    have hp1_Lip : LipschitzOnWith
        ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
        (returnMapIter R β ν τ (n + 1) (x₀, A_init)).2 (Icc (-τ) 0) := fun s hs t ht ↦ by
      rw [hp1_A s hs.2, hp1_A t ht.2, add_comm (tSeq (n + 1)) s, add_comm (tSeq (n + 1)) t]
      exact lipschitzOnWith_shift (a := -τ) (b := 0) (c := tSeq (n + 1))
        (hA_lip_all.mono (Icc_subset_Icc (by linarith) (by linarith))) hs ht
    have hord := firingMap_order_preserved hN hR hν hνβ hcond hτ
      (isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ (fun i ↦ (ihQx i).1)
        (fun s hs ↦ (ihQA s hs).1))
      ihQx ihQA ihLip ihLast (by simpa [returnTime_def] using ihMax)
    refine ⟨hp1_x, hp1_A, fun i ↦ hp1_x ▸ hQx (tSeq (n + 1)) ht1_nn i,
      fun s hs ↦ hp1_A s hs.2 ▸ hQA (tSeq (n + 1) + s) (by linarith [hs.1]),
      hp1_Lip, ?_, ?_⟩
    · rw [returnMapIter_succ, returnMapTrajX_def]; exact (hord.2.2.2.2.1 iLast).mpr ihLast
    · rw [returnTime_def, returnMapIter_succ]; dsimp only
      rw [returnMapTrajA_apply, returnMapTrajX_def, returnTime_def, maxConc_def,
        Finset.sup'_lt_iff]
      intro i _
      have hlt := hord.2.2.2.2.2 i
      rw [← sub_eq_add_neg]
      exact hlt

/-- Finite-dimensional return time `R + ν ϕ_m^{-τ}(A₀)` along the backward linear profile. -/
noncomputable def finDimReturnTime (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A₀ : ℝ) : ℝ :=
  R + ν * bwdLinearProfile β x₀ A₀ (-τ)

theorem finDimReturnTime_def (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A₀ : ℝ) :
    finDimReturnTime R β ν τ x₀ A₀ = R + ν * bwdLinearProfile β x₀ A₀ (-τ) := by rfl

/-- Repressor component of the finite-dimensional return map `F_N(x₀, A₀)` (`Eq:ReturnMap`). -/
noncomputable def finDimReturnMapX (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A₀ : ℝ) :
    Fin N → ℝ :=
  fun i ↦ x₀ i + ν * (finDimTrajA R β ν τ x₀ A₀ (x₀ i - τ) - bwdLinearProfile β x₀ A₀ (-τ))

theorem finDimReturnMapX_def (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A₀ : ℝ) :
    finDimReturnMapX R β ν τ x₀ A₀ =
      fun i ↦ x₀ i + ν * (finDimTrajA R β ν τ x₀ A₀ (x₀ i - τ) -
        bwdLinearProfile β x₀ A₀ (-τ)) := by rfl

@[simp]
theorem finDimReturnMapX_apply (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A₀ : ℝ) (i : Fin N) :
    finDimReturnMapX R β ν τ x₀ A₀ i =
      x₀ i + ν * (finDimTrajA R β ν τ x₀ A₀ (x₀ i - τ) - bwdLinearProfile β x₀ A₀ (-τ)) := by
  rfl

theorem finDimReturnMapX_of_le_tau (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A₀ : ℝ)
    {i : Fin N} (hxi : x₀ i ≤ τ) :
    finDimReturnMapX R β ν τ x₀ A₀ i =
      x₀ i + ν * (bwdLinearProfile β x₀ A₀ (x₀ i - τ) - bwdLinearProfile β x₀ A₀ (-τ)) := by
  rw [finDimReturnMapX_apply, finDimTrajA_def, dfTrajA_of_nonpos _ _ _ _ _ _ (by linarith)]

/-- Activator component of the finite-dimensional return map `F_N(x₀, A₀)` (`Eq:ReturnMap`). -/
noncomputable def finDimReturnMapA (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A₀ : ℝ) : ℝ :=
  finDimTrajA R β ν τ x₀ A₀ (finDimReturnTime R β ν τ x₀ A₀)

theorem finDimReturnMapA_def (R β ν τ : ℝ) {N : ℕ} (x₀ : Fin N → ℝ) (A₀ : ℝ) :
    finDimReturnMapA R β ν τ x₀ A₀ =
      finDimTrajA R β ν τ x₀ A₀ (finDimReturnTime R β ν τ x₀ A₀) := by rfl

/-- Equality of the trajectory return map and `finDimReturnMap` (`Eq:ReturnMap`) directly for
`(x₀, bwdLinearProfile β x₀ A₀)` when `bwdLinearProfile` is in `Q` and `β * A_max`-Lipschitz on
`[-τ, 0]`. -/
theorem finDimReturnMap_eq_traj_of_no_firing {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hcond : condOrder R β ν) (hτ : 0 ≤ τ)
    {x₀ : Fin N → ℝ} {A₀ : ℝ}
    (hx₀_Q : ∀ i, x₀ i ∈ Icc 0 (R + ν * aMax R β ν))
    (hbwd_Q : ∀ s ∈ Icc (-τ) 0, bwdLinearProfile β x₀ A₀ s ∈ Icc 0 (aMax R β ν))
    (hbwd_lip : LipschitzOnWith
      ⟨β * aMax R β ν, mul_nonneg (hν.trans hνβ).le (aMax_pos hR hνβ).le⟩
      (bwdLinearProfile β x₀ A₀) (Icc (-τ) 0))
    (hx₀_last : x₀ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hmax_lt : maxConc hN x₀ < finDimReturnTime R β ν τ x₀ A₀) :
    returnMapTrajX R β ν τ x₀ (bwdLinearProfile β x₀ A₀) = finDimReturnMapX R β ν τ x₀ A₀ ∧
      returnMapTrajA R β ν τ x₀ (bwdLinearProfile β x₀ A₀) 0 =
        finDimReturnMapA R β ν τ x₀ A₀ := by
  have hord := firingMap_order_preserved hN hR hν hνβ hcond hτ
    (isDFTrajectory_dfTraj (β := β) hN hR hν.le hτ (fun i ↦ (hx₀_Q i).1)
      (fun s hs ↦ (hbwd_Q s hs).1))
    hx₀_Q hbwd_Q hbwd_lip hx₀_last hmax_lt
  refine ⟨funext fun i ↦ ?_, ?_⟩
  · rw [returnMapTrajX_def, returnTime_def]
    simpa [finDimReturnMapX_apply, finDimTrajA_def] using hord.2.1 i
  · rw [returnMapTrajA_apply, add_zero, returnTime_def, finDimReturnMapA_def, finDimTrajA_def,
      finDimReturnTime_def]

private theorem finDimReturnMap_eq_traj_core {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hcond : condOrder R β ν) (hτ : 0 ≤ τ)
    (hτR : τ < R) {x_init x₀ : Fin N → ℝ} {A_hist A_past : ℝ → ℝ} {x_past : ℝ → Fin N → ℝ}
    {A₀ : ℝ} (htraj : IsDFTrajectory R β ν τ x_init A_hist x_past A_past)
    (hQx : ∀ t, 0 ≤ t → ∀ i, x_past t i ∈ Icc 0 (R + ν * aMax R β ν))
    (hQA : ∀ s, 0 ≤ s → A_past s ∈ Icc 0 (aMax R β ν))
    (hx₀_eq : x_past (2 * τ) = x₀) (hA₀_eq : A_past (2 * τ) = A₀)
    (hfd_1 : minConc hN x₀ < τ →
      (∀ i, ∀ t ∈ Ico (2 * τ + minConc hN x₀ - τ) (2 * τ), x_past t i ≠ 0) ∧
      (∀ i, x₀ i < τ → A_past (2 * τ + x₀ i - τ) = bwdLinearProfile β x₀ A₀ (x₀ i - τ)))
    (hfd_2 : ∀ t, 0 ≤ t →
      x_past (t + 2 * τ) = finDimTrajX R β ν τ x₀ A₀ t ∧
      A_past (t + 2 * τ) = finDimTrajA R β ν τ x₀ A₀ t ∧
      (∀ i, 0 ≤ finDimTrajX R β ν τ x₀ A₀ t i) ∧
      0 ≤ finDimTrajA R β ν τ x₀ A₀ t)
    (hx₀_last : x₀ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hmax_lt : maxConc hN x₀ < finDimReturnTime R β ν τ x₀ A₀) :
    returnMapTrajX R β ν τ x₀ (bwdLinearProfile β x₀ A₀) = finDimReturnMapX R β ν τ x₀ A₀ ∧
      returnMapTrajA R β ν τ x₀ (bwdLinearProfile β x₀ A₀) 0 =
        finDimReturnMapA R β ν τ x₀ A₀ ∧
      x_past (2 * τ + finDimReturnTime R β ν τ x₀ A₀) = finDimReturnMapX R β ν τ x₀ A₀ ∧
      A_past (2 * τ + finDimReturnTime R β ν τ x₀ A₀) = finDimReturnMapA R β ν τ x₀ A₀ := by
  let iLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hx₀_Q : ∀ i, x₀ i ∈ Icc 0 (R + ν * aMax R β ν) := fun i ↦
    hx₀_eq ▸ hQx (2 * τ) (by linarith) i
  have hmin0 : minConc hN x₀ = 0 := le_antisymm
    ((minConc_le hN x₀ iLast).trans hx₀_last.le) ((le_minConc_iff hN).mpr fun i ↦ (hx₀_Q i).1)
  let A_sh : ℝ → ℝ := fun s ↦ A_past (s + 2 * τ)
  have hsh : IsDFTrajectory R β ν τ x₀ A_sh (fun t ↦ x_past (t + 2 * τ)) A_sh := by
    simpa [hx₀_eq] using htraj.shift hR hν.le hτ (t₀ := 2 * τ) (by linarith)
  have hsh_Q : ∀ s ∈ Icc (-τ) 0, A_sh s ∈ Icc 0 (aMax R β ν) := fun s hs ↦
    hQA (s + 2 * τ) (by linarith [hs.1])
  have hsh_lip := lipschitzOnWith_shift (a := -τ) (b := 0) (c := 2 * τ)
    ((isDFTrajectory_A_lipschitzOnWith_nonneg hN hR hν hνβ htraj hQx hQA
      (T := 2 * τ) (by linarith)).mono
      (Icc_subset_Icc (by linarith) (by linarith)))
  have hAmτ_eq : A_sh (-τ) = bwdLinearProfile β x₀ A₀ (-τ) := by
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · simp only [neg_zero, bwdLinearProfile_zero, A_sh]; simpa using hA₀_eq
    · have h1 := (hfd_1 (by linarith [hmin0])).2 iLast (by rw [hx₀_last]; exact hτ_pos)
      dsimp [A_sh]; rw [hx₀_last] at h1; simpa [show -τ + 2 * τ = 2 * τ + 0 - τ by ring] using h1
  have htR_eq : returnTime R ν τ A_sh = finDimReturnTime R β ν τ x₀ A₀ := by
    rw [returnTime_def, hAmτ_eq, finDimReturnTime_def]
  have hord := firingMap_order_preserved hN hR hν hνβ hcond hτ hsh hx₀_Q hsh_Q hsh_lip
    hx₀_last (by rw [finDimReturnTime_def, ← hAmτ_eq] at hmax_lt; exact hmax_lt)
  have hlt_eq : ∀ i, x₀ i < τ → A_sh (x₀ i - τ) = bwdLinearProfile β x₀ A₀ (x₀ i - τ) := by
    intro i hxi
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · linarith [(hx₀_Q i).1]
    · have h1 := (hfd_1 (by linarith [hmin0])).2 i hxi
      dsimp [A_sh]; simpa [show x₀ i - τ + 2 * τ = 2 * τ + x₀ i - τ by ring] using h1
  obtain ⟨hcx, _⟩ := dfTraj_congr_of_lt_tau (β := β) hN hR hν.le hτ hτR
    (fun i ↦ (hx₀_Q i).1) (fun s hs ↦ (hsh_Q s hs).1)
    (by simp [A_sh, hA₀_eq]) hlt_eq
  obtain ⟨hx_sh, _⟩ := hsh.eq_dfTraj hN hR hν.le hτ
  have htR_pos : 0 < finDimReturnTime R β ν τ x₀ A₀ := by
    rw [← htR_eq]; exact returnTime_pos hR hν.le (hsh_Q (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩).1
  have hxp_eq : x_past (2 * τ + finDimReturnTime R β ν τ x₀ A₀) =
      finDimReturnMapX R β ν τ x₀ A₀ := by
    ext i
    have h2 := hord.2.1 i
    rw [← returnTime_def, htR_eq] at h2
    rw [add_comm (2 * τ), h2, finDimReturnMapX_apply, hAmτ_eq]; congr 2
    by_cases hxi : x₀ i < τ
    · rw [hlt_eq i hxi, finDimTrajA_def, dfTrajA_of_nonpos _ _ _ _ _ _ (by linarith)]
    · have hA2 := (hfd_2 (x₀ i - τ) (by linarith [not_lt.mp hxi])).2.1
      change A_past (x₀ i - τ + 2 * τ) - _ = _
      rw [hA2]
  have hAp_eq : A_past (2 * τ + finDimReturnTime R β ν τ x₀ A₀) =
      finDimReturnMapA R β ν τ x₀ A₀ := by
    rw [add_comm (2 * τ), (hfd_2 _ htR_pos.le).2.1, finDimReturnMapA_def]
  exact ⟨by rw [returnMapTrajX_def, returnTime_def, ← finDimReturnTime_def, ← hcx _ htR_pos.le,
      ← hx_sh _ htR_pos.le, add_comm _ (2 * τ), hxp_eq],
    by rw [returnMapTrajA_apply, add_zero, returnTime_def, ← finDimReturnTime_def,
      finDimReturnMapA_def, finDimTrajA_def],
    hxp_eq, hAp_eq⟩

/-- Equality of the trajectory return map and `finDimReturnMap` (`Eq:ReturnMap`) under Claim
2.1. -/
theorem finDimReturnMap_eq_traj {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hcond : condOrder R β ν) (hτ : 0 ≤ τ)
    (hτR : τ < R) {x_init x₀ : Fin N → ℝ} {A_hist A_past : ℝ → ℝ} {x_past : ℝ → Fin N → ℝ}
    {A₀ : ℝ} (htraj : IsDFTrajectory R β ν τ x_init A_hist x_past A_past)
    (hQx : ∀ t, 0 ≤ t → ∀ i, x_past t i ∈ Icc 0 (R + ν * aMax R β ν))
    (hQA : ∀ s, 0 ≤ s → A_past s ∈ Icc 0 (aMax R β ν))
    (hx₀_eq : x_past (2 * τ) = x₀) (hA₀_eq : A_past (2 * τ) = A₀) {K : ℝ≥0}
    (hfd : τ ≤ minConc hN x₀ ∨
      (minConc hN x₀ < τ ∧ bwdThreshold β τ x₀ ≤ A₀ ∧
        LipschitzOnWith K (fun s ↦ bwdLinearProfile β x₀ A₀ (-s))
          (Icc 0 (2 * τ - minConc hN x₀)) ∧
        maxConc hN x₀ <
          R + ν * A₀ + (ν * (K : ℝ) + 1) * minConc hN x₀ - (2 * ν * (K : ℝ) + 1) * τ))
    (hx₀_last : x₀ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hmax_lt : maxConc hN x₀ < finDimReturnTime R β ν τ x₀ A₀) :
    returnMapTrajX R β ν τ x₀ (bwdLinearProfile β x₀ A₀) = finDimReturnMapX R β ν τ x₀ A₀ ∧
      returnMapTrajA R β ν τ x₀ (bwdLinearProfile β x₀ A₀) 0 =
        finDimReturnMapA R β ν τ x₀ A₀ ∧
      x_past (2 * τ + finDimReturnTime R β ν τ x₀ A₀) = finDimReturnMapX R β ν τ x₀ A₀ ∧
      A_past (2 * τ + finDimReturnTime R β ν τ x₀ A₀) = finDimReturnMapA R β ν τ x₀ A₀ :=
  let hcf := claim_finite_dim hN hR hν.le hτ hτR htraj hx₀_eq hA₀_eq hfd
  finDimReturnMap_eq_traj_core hN hR hν hνβ hcond hτ hτR htraj hQx hQA hx₀_eq hA₀_eq
    hcf.1 hcf.2 hx₀_last hmax_lt

/-- Specialization of `finDimReturnMap_eq_traj` under the Lipschitz-free condition
`(DOMAINFN)`. -/
theorem finDimReturnMap_eq_traj_of_domainFN {R β ν τ : ℝ} {N : ℕ} (hN : 0 < N)
    (hR : 0 < R) (hν : 0 < ν) (hνβ : ν < β) (hcond : condOrder R β ν) (hτ : 0 ≤ τ)
    (hτR : τ < R) {x_init x₀ : Fin N → ℝ} {A_hist A_past : ℝ → ℝ} {x_past : ℝ → Fin N → ℝ}
    {A₀ : ℝ} (htraj : IsDFTrajectory R β ν τ x_init A_hist x_past A_past)
    (hQx : ∀ t, 0 ≤ t → ∀ i, x_past t i ∈ Icc 0 (R + ν * aMax R β ν))
    (hQA : ∀ s, 0 ≤ s → A_past s ∈ Icc 0 (aMax R β ν))
    (hx₀_eq : x_past (2 * τ) = x₀) (hA₀_eq : A_past (2 * τ) = A₀)
    (hdom : τ ≤ minConc hN x₀ ∨
      (maxConc hN x₀ + minConc hN x₀ < R - τ ∧ bwdThreshold β τ x₀ ≤ A₀))
    (hx₀_last : x₀ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (hmax_lt : maxConc hN x₀ < finDimReturnTime R β ν τ x₀ A₀) :
    returnMapTrajX R β ν τ x₀ (bwdLinearProfile β x₀ A₀) = finDimReturnMapX R β ν τ x₀ A₀ ∧
      returnMapTrajA R β ν τ x₀ (bwdLinearProfile β x₀ A₀) 0 =
        finDimReturnMapA R β ν τ x₀ A₀ ∧
      x_past (2 * τ + finDimReturnTime R β ν τ x₀ A₀) = finDimReturnMapX R β ν τ x₀ A₀ ∧
      A_past (2 * τ + finDimReturnTime R β ν τ x₀ A₀) = finDimReturnMapA R β ν τ x₀ A₀ :=
  let hcf := claim_finite_dim_of_domainFN hN hR hν.le hτ hτR htraj hx₀_eq hA₀_eq hdom
  finDimReturnMap_eq_traj_core hN hR hν hνβ hcond hτ hτR htraj hQx hQA hx₀_eq hA₀_eq
    hcf.1 hcf.2 hx₀_last hmax_lt

end Papers.arxiv_2405_07752
