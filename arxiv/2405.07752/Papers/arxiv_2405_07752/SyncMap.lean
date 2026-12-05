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

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2405_07752.WellPosedness

/-!
# One-Dimensional Synchronized Return Map and Fixed Point Analysis

This module formalizes the one-dimensional synchronized return map `F₁`, its domain bounds,
concavity and monotonicity properties, existence, uniqueness, and global attraction of the
synchronized fixed point `A_FP`, the `τ = 0` upper bound `A_FP < R / (2β - ν)`, and continuity
at `τ = 0` from Section 3.1 of Bastien Fernandez and Matteo Tanzi, *Feedback-delay dependence of
the stability of cluster periodic orbits in populations of degrade-and-fire oscillators with
common activator* (`arXiv:2405.07752v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07752.syncR`, `Papers.arxiv_2405_07752.syncNu`,
  `Papers.arxiv_2405_07752.condSync`, `Papers.arxiv_2405_07752.syncA0`,
  `Papers.arxiv_2405_07752.syncATau`: effective delayed parameters `R_τ`, `ν_τ`, admissibility
  condition `(Eq:Cond3)`, and domain bounds `A₀(τ)`, `A_τ`.
* `Papers.arxiv_2405_07752.syncReturnMap` and
  `Papers.arxiv_2405_07752.finDimTrajA_fin1_eq_syncReturnMap`: explicit return map `F₁` and
  exact agreement with the `N = 1` finite-dimensional trajectory.
* `Papers.arxiv_2405_07752.syncReturnMap_strictMonoOn`,
  `Papers.arxiv_2405_07752.syncReturnMap_deriv_strictAntiOn`: monotonicity and concavity on
  `[0, A_τ]`.
* `Papers.arxiv_2405_07752.existsUnique_syncAFP`, `Papers.arxiv_2405_07752.syncAFP`,
  `Papers.arxiv_2405_07752.tendsto_syncReturnMap_iterate`,
  `Papers.arxiv_2405_07752.syncAFP_zero_lt_half`,
  `Papers.arxiv_2405_07752.continuousAt_syncAFP_zero`: existence, uniqueness, global attraction
  on `[A₀(τ), +∞)`, local geometric contraction, `τ = 0` bound, and continuity at `τ = 0`.

## Source correspondence

* Section 3.1 (`S-SYNCHRO`, equations `Eq:DefRtaunutau`, `Eq:Cond3`, preliminary claim of
  Proposition `MAINRES`, and `τ = 0` bound in Section 3.2).

## Formalization Notes

None in this module; see `Papers/arxiv_2405_07752/README.md` (`## Formalization Notes`) for
downstream notes.
-/

public section

namespace Papers.arxiv_2405_07752

open Filter Set Topology

/-! ### Effective Parameters, Admissibility Condition, and Domain Bounds -/

/-- Effective delayed reset offset `R_τ := R + ν (1 + β τ - e^{β τ}) / β²`. -/
noncomputable def syncR (R β ν τ : ℝ) : ℝ :=
  R + ν * (1 + β * τ - Real.exp (β * τ)) / β ^ 2

theorem syncR_def (R β ν τ : ℝ) :
    syncR R β ν τ = R + ν * (1 + β * τ - Real.exp (β * τ)) / β ^ 2 := by rfl

@[simp]
theorem syncR_zero (R β ν : ℝ) : syncR R β ν 0 = R := by simp [syncR]

/-- Effective delayed coupling strength `ν_τ := ν e^{β τ}`. -/
noncomputable def syncNu (β ν τ : ℝ) : ℝ :=
  ν * Real.exp (β * τ)

theorem syncNu_def (β ν τ : ℝ) : syncNu β ν τ = ν * Real.exp (β * τ) := by rfl

@[simp]
theorem syncNu_zero (β ν : ℝ) : syncNu β ν 0 = ν := by simp [syncNu]

/-- Parameter admissibility condition `R_τ > 0 ∧ ν_τ < β` for the synchronized return map. -/
def condSync (R β ν τ : ℝ) : Prop :=
  0 < syncR R β ν τ ∧ syncNu β ν τ < β

theorem condSync_def (R β ν τ : ℝ) :
    condSync R β ν τ ↔ 0 < syncR R β ν τ ∧ syncNu β ν τ < β := by rfl

@[simp]
theorem condSync_zero (R β ν : ℝ) :
    condSync R β ν 0 ↔ 0 < R ∧ ν < β := by simp [condSync]

theorem condSync.syncR_pos {R β ν τ : ℝ} (h : condSync R β ν τ) : 0 < syncR R β ν τ := h.1

theorem condSync.syncNu_lt {R β ν τ : ℝ} (h : condSync R β ν τ) : syncNu β ν τ < β := h.2

theorem condSync.sub_pos {R β ν τ : ℝ} (h : condSync R β ν τ) :
    0 < β - syncNu β ν τ := _root_.sub_pos.mpr h.2

theorem condSync.beta_pos {R β ν τ : ℝ} (h : condSync R β ν τ) (hν : 0 ≤ ν) : 0 < β :=
  lt_of_le_of_lt (mul_nonneg hν (Real.exp_nonneg _)) h.2

theorem condSync.nu_lt {R β ν τ : ℝ} (h : condSync R β ν τ) (hβ : 0 ≤ β) (hτ : 0 ≤ τ)
    (hν : 0 ≤ ν) : ν < β := by
  have hexp : 1 ≤ Real.exp (β * τ) := Real.one_le_exp (mul_nonneg hβ hτ)
  have hnu : syncNu β ν τ < β := h.2
  rw [syncNu_def] at hnu
  exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hexp hν) hnu

/-- Lower activator threshold `A₀(τ) := (1 - (1 + β τ) e^{-β τ}) / β²` for `N = 1`. -/
noncomputable def syncA0 (β τ : ℝ) : ℝ :=
  (1 - (1 + β * τ) * Real.exp (-β * τ)) / β ^ 2

theorem syncA0_def (β τ : ℝ) :
    syncA0 β τ = (1 - (1 + β * τ) * Real.exp (-β * τ)) / β ^ 2 := by rfl

@[simp]
theorem syncA0_zero (β : ℝ) : syncA0 β 0 = 0 := by simp [syncA0]

/-- Upper invariant-domain bound `A_τ := R_τ / (β - ν_τ)` for the synchronized return map. -/
noncomputable def syncATau (R β ν τ : ℝ) : ℝ :=
  syncR R β ν τ / (β - syncNu β ν τ)

theorem syncATau_def (R β ν τ : ℝ) :
    syncATau R β ν τ = syncR R β ν τ / (β - syncNu β ν τ) := by rfl

@[simp]
theorem syncATau_zero (R β ν : ℝ) : syncATau R β ν 0 = R / (β - ν) := by simp [syncATau]

theorem syncATau_pos {R β ν τ : ℝ} (hcond : condSync R β ν τ) : 0 < syncATau R β ν τ :=
  div_pos hcond.syncR_pos hcond.sub_pos

/-- Exact parameter identity `R_τ + ν_τ A₀(τ) = R`. -/
theorem syncR_add_syncNu_mul_syncA0 {R β ν τ : ℝ} (hβ : β ≠ 0) :
    syncR R β ν τ + syncNu β ν τ * syncA0 β τ = R := by
  rw [syncR_def, syncNu_def, syncA0_def]
  have hexp : Real.exp (β * τ) * Real.exp (-(β * τ)) = 1 := by rw [← Real.exp_add]; simp
  field_simp [hβ]
  calc
    R * β ^ 2 + ν * (1 + β * τ - Real.exp (β * τ)) +
        ν * Real.exp (β * τ) * (1 - (1 + β * τ) * Real.exp (-(β * τ)))
      = R * β ^ 2 + ν * (1 + β * τ) -
          ν * (1 + β * τ) * (Real.exp (β * τ) * Real.exp (-(β * τ))) := by ring
    _ = R * β ^ 2 := by rw [hexp]; ring

/-- For `N = 1` at `x₀ = 0`, `bwdThreshold β τ 0` equals `syncA0 β τ`. -/
theorem bwdThreshold_fin1_zero {β : ℝ} (hβ : β ≠ 0) (τ : ℝ) :
    bwdThreshold β τ (0 : Fin 1 → ℝ) = syncA0 β τ := by
  rw [bwdThreshold_def, syncA0_def]
  simp only [meanConc_zero, zero_add]
  let F : ℝ → ℝ := fun s ↦ -Real.exp (-β * s) * (s / β + 1 / β ^ 2)
  have hF_deriv : ∀ s ∈ uIcc (0 : ℝ) τ, HasDerivAt F (Real.exp (-β * s) * s) s := fun s _ ↦ by
    have hd1 : HasDerivAt (fun u ↦ -Real.exp (-β * u)) (β * Real.exp (-β * s)) s :=
      ((((hasDerivAt_id' s).const_mul (-β)).exp).neg).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun u ↦ u / β + 1 / β ^ 2) (1 / β) s :=
      (((hasDerivAt_id' s).div_const β).add (hasDerivAt_const s (1 / β ^ 2))).congr_deriv
        (by ring)
    exact (hd1.mul hd2).congr_deriv (by field_simp [hβ]; ring)
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-β * s) * s) MeasureTheory.volume 0 τ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_id).intervalIntegrable 0 τ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  simp only [F, mul_zero, Real.exp_zero, zero_div, zero_add]
  field_simp [hβ]; ring

/-- Reset-time identity `R + ν bwdLinearProfile β 0 A (-τ) = R_τ + ν_τ A` for `N = 1`. -/
theorem sync_reset_eq {R β ν τ : ℝ} (hβ : β ≠ 0) (A : ℝ) :
    R + ν * bwdLinearProfile β (0 : Fin 1 → ℝ) A (-τ) = syncR R β ν τ + syncNu β ν τ * A := by
  rw [bwdLinearProfile_neg_eq, ← bwdThreshold_def, bwdThreshold_fin1_zero hβ τ]
  have hid := syncR_add_syncNu_mul_syncA0 (R := R) (ν := ν) (τ := τ) hβ
  rw [syncNu_def] at hid ⊢
  linarith

theorem syncA0_nonneg (β τ : ℝ) : 0 ≤ syncA0 β τ := by
  rw [syncA0_def]
  refine div_nonneg (sub_nonneg.mpr ?_) (sq_nonneg β)
  have hexp : 1 + β * τ ≤ Real.exp (β * τ) := by linarith [Real.add_one_le_exp (β * τ)]
  calc
    (1 + β * τ) * Real.exp (-β * τ) ≤ Real.exp (β * τ) * Real.exp (-β * τ) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; simp

theorem syncA0_pos {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) : 0 < syncA0 β τ := by
  rw [syncA0_def]
  refine div_pos (sub_pos.mpr ?_) (sq_pos_of_pos hβ)
  have hexp : 1 + β * τ < Real.exp (β * τ) := by
    linarith [Real.add_one_lt_exp (mul_pos hβ hτ).ne']
  calc
    (1 + β * τ) * Real.exp (-β * τ) < Real.exp (β * τ) * Real.exp (-β * τ) :=
      mul_lt_mul_of_pos_right hexp (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; simp

theorem syncA0_lt_inv_sq {β τ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) : syncA0 β τ < 1 / β ^ 2 := by
  rw [syncA0_def]
  refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos hβ)
  have hpos : 0 < (1 + β * τ) * Real.exp (-β * τ) :=
    mul_pos (by linarith [mul_nonneg hβ.le hτ]) (Real.exp_pos _)
  linarith

/-- Under `0 < β`, `0 ≤ τ < R`, and `condSync`, the lower threshold satisfies `A₀(τ) < A_τ`. -/
theorem syncA0_lt_syncATau {R β ν τ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ) (hτR : τ < R)
    (hcond : condSync R β ν τ) : syncA0 β τ < syncATau R β ν τ := by
  have h1 : 1 - β * τ ≤ Real.exp (-β * τ) := by linarith [Real.add_one_le_exp (-β * τ)]
  have h2 : Real.exp (-β * τ) ≤ (1 + β * τ) * Real.exp (-β * τ) :=
    le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith [mul_nonneg hβ.le hτ])
  have hβA0 : β * syncA0 β τ ≤ τ := by
    rw [syncA0_def, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hβ)]
    nlinarith
  have hid := syncR_add_syncNu_mul_syncA0 (R := R) (ν := ν) (τ := τ) hβ.ne'
  rw [syncATau_def, lt_div_iff₀ hcond.sub_pos]
  linarith

/-! ### Synchronized Return Map `F₁` and Agreement with `N = 1` Trajectory -/

/-- One-dimensional synchronized return map
`F₁(A) = 1/β² + (A(1 - ν_τ/β) - R_τ/β - 1/β²) e^{-β(R_τ + ν_τ A)}`. -/
noncomputable def syncReturnMap (R β ν τ A : ℝ) : ℝ :=
  1 / β ^ 2 +
    (A * (1 - syncNu β ν τ / β) - syncR R β ν τ / β - 1 / β ^ 2) *
      Real.exp (-β * (syncR R β ν τ + syncNu β ν τ * A))

theorem syncReturnMap_def (R β ν τ A : ℝ) :
    syncReturnMap R β ν τ A =
      1 / β ^ 2 +
        (A * (1 - syncNu β ν τ / β) - syncR R β ν τ / β - 1 / β ^ 2) *
          Real.exp (-β * (syncR R β ν τ + syncNu β ν τ * A)) := by rfl

/-- Closed-form value of `F₁(A₀(τ))` at the lower boundary. -/
theorem syncReturnMap_syncA0 {R β ν τ : ℝ} (hβ : β ≠ 0) :
    syncReturnMap R β ν τ (syncA0 β τ) =
      1 / β ^ 2 -
        ((1 + β * τ) / β ^ 2 * Real.exp (-β * τ) + R / β) * Real.exp (-β * R) := by
  have hid := syncR_add_syncNu_mul_syncA0 (R := R) (ν := ν) (τ := τ) hβ
  have hRtau : syncR R β ν τ = R - syncNu β ν τ * syncA0 β τ := by linarith
  rw [syncReturnMap_def, hid, hRtau, syncA0_def]
  have hcoef : (1 - (1 + β * τ) * Real.exp (-β * τ)) / β ^ 2 * (1 - syncNu β ν τ / β) -
      (R - syncNu β ν τ * ((1 - (1 + β * τ) * Real.exp (-β * τ)) / β ^ 2)) / β - 1 / β ^ 2 =
      -((1 + β * τ) / β ^ 2 * Real.exp (-β * τ) + R / β) := by
    field_simp [hβ]; ring
  rw [hcoef]; ring

/-- Closed-form value `F₁(A_τ) = (1 - e^{-β² A_τ}) / β²` at the upper domain boundary. -/
theorem syncReturnMap_syncATau {R β ν τ : ℝ} (hβ : β ≠ 0) (hsub : β - syncNu β ν τ ≠ 0) :
    syncReturnMap R β ν τ (syncATau R β ν τ) =
      (1 - Real.exp (-β ^ 2 * syncATau R β ν τ)) / β ^ 2 := by
  rw [syncReturnMap_def, syncATau_def]
  have hexp : -β * (syncR R β ν τ + syncNu β ν τ * (syncR R β ν τ / (β - syncNu β ν τ))) =
      -β ^ 2 * (syncR R β ν τ / (β - syncNu β ν τ)) := by field_simp [hsub]; ring
  have hcoef : syncR R β ν τ / (β - syncNu β ν τ) * (1 - syncNu β ν τ / β) -
      syncR R β ν τ / β - 1 / β ^ 2 = -(1 / β ^ 2) := by field_simp [hβ, hsub]; ring
  rw [hexp, hcoef]; ring

/-- For `N = 1`, the canonical finite-dimensional trajectory `finDimTrajA` starting at
`(0, A)` with `A₀(τ) ≤ A` evaluates at the first return time `t_R` to `syncReturnMap`. -/
theorem finDimTrajA_fin1_eq_syncReturnMap {R β ν τ A : ℝ}
    (hR : 0 < R) (hβ : 0 < β) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hA : syncA0 β τ ≤ A) :
    finDimTrajA R β ν τ (0 : Fin 1 → ℝ) A
        (R + ν * bwdLinearProfile β (0 : Fin 1 → ℝ) A (-τ)) =
      syncReturnMap R β ν τ A := by
  let x₀ : Fin 1 → ℝ := 0
  let A_init : ℝ → ℝ := bwdLinearProfile β x₀ A
  let tR : ℝ := R + ν * A_init (-τ)
  have hx₀_nn : ∀ i : Fin 1, 0 ≤ x₀ i := fun _ ↦ le_rfl
  have hthr : bwdThreshold β τ x₀ ≤ A := by rwa [bwdThreshold_fin1_zero hβ.ne' τ]
  have hA_init_nn : ∀ s ∈ Icc (-τ) 0, 0 ≤ A_init s := bwdLinearProfile_nonneg hτ hx₀_nn hthr
  have htraj : IsDFTrajectory R β ν τ x₀ A_init
      (finDimTrajX R β ν τ x₀ A) (finDimTrajA R β ν τ x₀ A) := by
    rw [finDimTrajX_def, finDimTrajA_def]
    exact isDFTrajectory_dfTraj (by decide : 0 < 1) hR hν hτ hx₀_nn hA_init_nn
  have htR_pos : 0 < tR := by
    linarith [mul_nonneg hν (hA_init_nn (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩)]
  have hF0 : firingSeq R ν τ (x₀ 0) (finDimTrajA R β ν τ x₀ A) 0 = 0 := by simp [x₀]
  have hF1 : firingSeq R ν τ (x₀ 0) (finDimTrajA R β ν τ x₀ A) 1 = tR := by
    rw [firingSeq_succ, hF0, zero_add, zero_sub,
      htraj.init_A (-τ) ⟨le_rfl, neg_nonpos.mpr hτ⟩]
  have hA0_eq : finDimTrajA R β ν τ x₀ A 0 = A := by
    rw [htraj.init_A 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩]
    exact bwdLinearProfile_zero β x₀ A
  have hmean_eq : ∀ s ∈ Ioc (0 : ℝ) tR, meanConc (finDimTrajX R β ν τ x₀ A s) = tR - s := by
    intro s hs
    have hxs := htraj.x_between_firings 0 0 s (hF0 ▸ hs.1) (hF1 ▸ hs.2)
    rw [hF1] at hxs
    rw [meanConc_def]; simp [hxs]
  change finDimTrajA R β ν τ x₀ A tR = syncReturnMap R β ν τ A
  rw [htraj.evol_A tR htR_pos.le, hA0_eq, phiFlow_def]
  have hint_eq : ∫ s in (0 : ℝ)..tR, Real.exp (β * s) * meanConc (finDimTrajX R β ν τ x₀ A s) =
      ∫ s in (0 : ℝ)..tR, Real.exp (β * s) * (tR - s) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le htR_pos.le] at hs
    rw [hmean_eq s hs]
  rw [hint_eq, ← phiFlow_def, phiFlow_affine hβ.ne' tR tR A,
    show tR = syncR R β ν τ + syncNu β ν τ * A from sync_reset_eq hβ.ne' A, syncReturnMap_def]
  field_simp [hβ.ne']; ring

/-! ### Derivatives, Monotonicity, Concavity, and Boundary Estimates for `F₁` -/

/-- Exact first derivative `F₁'(A)` of the synchronized return map `syncReturnMap`. -/
noncomputable def syncReturnMapDeriv (R β ν τ A : ℝ) : ℝ :=
  (1 + syncNu β ν τ * syncR R β ν τ - syncNu β ν τ * (β - syncNu β ν τ) * A) *
    Real.exp (-β * (syncR R β ν τ + syncNu β ν τ * A))

theorem syncReturnMapDeriv_def (R β ν τ A : ℝ) :
    syncReturnMapDeriv R β ν τ A =
      (1 + syncNu β ν τ * syncR R β ν τ - syncNu β ν τ * (β - syncNu β ν τ) * A) *
        Real.exp (-β * (syncR R β ν τ + syncNu β ν τ * A)) := by rfl

/-- Exact second derivative `F₁''(A)` of the synchronized return map `syncReturnMap`. -/
noncomputable def syncReturnMapDeriv2 (R β ν τ A : ℝ) : ℝ :=
  -syncNu β ν τ *
    (2 * β - syncNu β ν τ + syncNu β ν τ * β * (syncR R β ν τ - (β - syncNu β ν τ) * A)) *
    Real.exp (-β * (syncR R β ν τ + syncNu β ν τ * A))

theorem syncReturnMapDeriv2_def (R β ν τ A : ℝ) :
    syncReturnMapDeriv2 R β ν τ A =
      -syncNu β ν τ *
        (2 * β - syncNu β ν τ + syncNu β ν τ * β * (syncR R β ν τ - (β - syncNu β ν τ) * A)) *
        Real.exp (-β * (syncR R β ν τ + syncNu β ν τ * A)) := by rfl

private theorem continuous_syncReturnMap (R β ν τ : ℝ) :
    Continuous (syncReturnMap R β ν τ) := by
  rw [funext (syncReturnMap_def R β ν τ)]
  exact continuous_const.add (Continuous.mul
    (((continuous_id.mul continuous_const).sub continuous_const).sub continuous_const)
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id)))))

private theorem continuous_syncReturnMapDeriv (R β ν τ : ℝ) :
    Continuous (syncReturnMapDeriv R β ν τ) := by
  rw [funext (syncReturnMapDeriv_def R β ν τ)]
  exact Continuous.mul (continuous_const.sub (continuous_const.mul continuous_id))
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))))

/-- First derivative of `syncReturnMap R β ν τ` at every `A : ℝ` when `β ≠ 0`. -/
theorem hasDerivAt_syncReturnMap {R β ν τ : ℝ} (hβ : β ≠ 0) (A : ℝ) :
    HasDerivAt (syncReturnMap R β ν τ)
      ((1 + syncNu β ν τ * syncR R β ν τ - syncNu β ν τ * (β - syncNu β ν τ) * A) *
        Real.exp (-β * (syncR R β ν τ + syncNu β ν τ * A))) A := by
  let L : ℝ → ℝ := fun u ↦ u * (1 - syncNu β ν τ / β) - syncR R β ν τ / β - 1 / β ^ 2
  let E : ℝ → ℝ := fun u ↦ Real.exp (-β * (syncR R β ν τ + syncNu β ν τ * u))
  have hL : HasDerivAt L (1 - syncNu β ν τ / β) A :=
    ((((hasDerivAt_id' A).mul_const (1 - syncNu β ν τ / β)).sub_const _).sub_const
      _).congr_deriv (by ring)
  have harg : HasDerivAt (fun u ↦ -β * (syncR R β ν τ + syncNu β ν τ * u))
      (-β * syncNu β ν τ) A :=
    ((((hasDerivAt_id' A).const_mul (syncNu β ν τ)).const_add
      (syncR R β ν τ)).const_mul (-β)).congr_deriv (by ring)
  have hE : HasDerivAt E (E A * (-β * syncNu β ν τ)) A := harg.exp
  have hfun : syncReturnMap R β ν τ = fun u ↦ 1 / β ^ 2 + L u * E u := rfl
  rw [hfun]
  refine ((hasDerivAt_const A (1 / β ^ 2)).add (hL.mul hE)).congr_deriv ?_
  dsimp [L, E]; field_simp [hβ]; ring

private theorem hasDerivAt_syncReturnMap' {R β ν τ : ℝ} (hβ : β ≠ 0) (A : ℝ) :
    HasDerivAt (syncReturnMap R β ν τ) (syncReturnMapDeriv R β ν τ A) A := by
  rw [syncReturnMapDeriv_def]; exact hasDerivAt_syncReturnMap hβ A

theorem deriv_syncReturnMap {R β ν τ : ℝ} (hβ : β ≠ 0) (A : ℝ) :
    deriv (syncReturnMap R β ν τ) A = syncReturnMapDeriv R β ν τ A :=
  (hasDerivAt_syncReturnMap' hβ A).deriv

/-- Second derivative `HasDerivAt` for `syncReturnMapDeriv`, showing `F₁''(A) < 0` on
`Iic (syncATau R β ν τ)` under `0 < β`, `0 < ν`, and `condSync`. -/
theorem hasDerivAt_syncReturnMapDeriv (R β ν τ A : ℝ) :
    HasDerivAt (syncReturnMapDeriv R β ν τ) (syncReturnMapDeriv2 R β ν τ A) A := by
  let c : ℝ := 1 + syncNu β ν τ * syncR R β ν τ
  let k : ℝ := syncNu β ν τ * (β - syncNu β ν τ)
  let E : ℝ → ℝ := fun u ↦ Real.exp (-β * (syncR R β ν τ + syncNu β ν τ * u))
  have hL : HasDerivAt (fun u ↦ c - k * u) (-k) A :=
    ((hasDerivAt_const A c).sub ((hasDerivAt_id' A).const_mul k)).congr_deriv (by ring)
  have harg : HasDerivAt (fun u ↦ -β * (syncR R β ν τ + syncNu β ν τ * u))
      (-β * syncNu β ν τ) A :=
    ((((hasDerivAt_id' A).const_mul (syncNu β ν τ)).const_add
      (syncR R β ν τ)).const_mul (-β)).congr_deriv (by ring)
  have hfun : syncReturnMapDeriv R β ν τ = fun u ↦ (c - k * u) * E u := by
    ext u; rw [syncReturnMapDeriv_def]
  rw [hfun, syncReturnMapDeriv2_def]
  refine (hL.mul harg.exp).congr_deriv ?_
  dsimp [c, k, E]; ring

theorem syncReturnMapDeriv2_neg {R β ν τ A : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hcond : condSync R β ν τ) (hA : A ≤ syncATau R β ν τ) :
    syncReturnMapDeriv2 R β ν τ A < 0 := by
  have hnu_pos : 0 < syncNu β ν τ := mul_pos hν (Real.exp_pos _)
  have hsub : 0 ≤ syncR R β ν τ - (β - syncNu β ν τ) * A := by
    rw [syncATau_def, le_div_iff₀ hcond.sub_pos] at hA; linarith
  have hmid : 0 < 2 * β - syncNu β ν τ +
      syncNu β ν τ * β * (syncR R β ν τ - (β - syncNu β ν τ) * A) := by
    linarith [hcond.syncNu_lt, mul_nonneg (mul_nonneg hnu_pos.le hβ.le) hsub]
  rw [syncReturnMapDeriv2_def]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hnu_pos) hmid)
    (Real.exp_pos _)

theorem syncReturnMapDeriv_pos_of_le {R β ν τ A : ℝ} (hβ : 0 < β) (hν : 0 ≤ ν)
    (hcond : condSync R β ν τ) (hA : A ≤ syncATau R β ν τ + 1 / (β * (β - syncNu β ν τ))) :
    0 < syncReturnMapDeriv R β ν τ A := by
  have hnu_nn : 0 ≤ syncNu β ν τ := mul_nonneg hν (Real.exp_nonneg _)
  have h1 : (β - syncNu β ν τ) * A ≤ syncR R β ν τ + 1 / β := by
    have h2 := mul_le_mul_of_nonneg_left hA hcond.sub_pos.le
    rw [syncATau_def] at h2
    have h3 : (β - syncNu β ν τ) *
        (syncR R β ν τ / (β - syncNu β ν τ) + 1 / (β * (β - syncNu β ν τ))) =
        syncR R β ν τ + 1 / β := by field_simp [hβ.ne', hcond.sub_pos.ne']
    linarith
  have h4 : syncNu β ν τ * ((β - syncNu β ν τ) * A) ≤ syncNu β ν τ * (syncR R β ν τ + 1 / β) :=
    mul_le_mul_of_nonneg_left h1 hnu_nn
  have h5 : syncNu β ν τ / β < 1 := (div_lt_one hβ).mpr hcond.syncNu_lt
  have hlin : 0 < 1 + syncNu β ν τ * syncR R β ν τ - syncNu β ν τ * (β - syncNu β ν τ) * A := by
    have h6 : syncNu β ν τ * (syncR R β ν τ + 1 / β) =
        syncNu β ν τ * syncR R β ν τ + syncNu β ν τ / β := by ring
    linarith
  rw [syncReturnMapDeriv_def]
  exact mul_pos hlin (Real.exp_pos _)

theorem syncReturnMap_strictMonoOn {R β ν τ : ℝ} (hβ : 0 < β) (hν : 0 ≤ ν)
    (hcond : condSync R β ν τ) :
    StrictMonoOn (syncReturnMap R β ν τ) (Iic (syncATau R β ν τ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) (continuous_syncReturnMap R β ν τ).continuousOn
    fun x hx ↦ ?_
  rw [interior_Iic] at hx
  rw [deriv_syncReturnMap hβ.ne']
  exact syncReturnMapDeriv_pos_of_le hβ hν hcond
    (le_trans hx.le (le_add_of_nonneg_right (div_nonneg zero_le_one
      (mul_nonneg hβ.le hcond.sub_pos.le))))

theorem syncReturnMap_deriv_strictAntiOn_Iic {R β ν τ : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hcond : condSync R β ν τ) :
    StrictAntiOn (deriv (syncReturnMap R β ν τ)) (Iic (syncATau R β ν τ)) := by
  rw [show deriv (syncReturnMap R β ν τ) = syncReturnMapDeriv R β ν τ from
    funext (deriv_syncReturnMap hβ.ne')]
  refine strictAntiOn_of_deriv_neg (convex_Iic _)
    (continuous_syncReturnMapDeriv R β ν τ).continuousOn fun x hx ↦ ?_
  rw [interior_Iic] at hx
  rw [(hasDerivAt_syncReturnMapDeriv R β ν τ x).deriv]
  exact syncReturnMapDeriv2_neg hβ hν hcond hx.le

theorem syncReturnMap_deriv_strictAntiOn {R β ν τ : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hcond : condSync R β ν τ) :
    StrictAntiOn (deriv (syncReturnMap R β ν τ)) (Icc 0 (syncATau R β ν τ)) :=
  (syncReturnMap_deriv_strictAntiOn_Iic hβ hν hcond).mono Icc_subset_Iic_self

/-- Positivity of `F₁(A₀(τ)) - A₀(τ)` for every `0 ≤ τ < R`. -/
theorem syncA0_lt_syncReturnMap_syncA0 {R β ν τ : ℝ} (hβ : 0 < β) (hτ : 0 ≤ τ)
    (hτR : τ < R) : syncA0 β τ < syncReturnMap R β ν τ (syncA0 β τ) := by
  let u : ℝ := β * τ
  let v : ℝ := β * R
  have huv : u < v := mul_lt_mul_of_pos_left hτR hβ
  let h : ℝ → ℝ := fun w ↦ (1 + u) * Real.exp w - (1 + u) - w * Real.exp u
  have hh_deriv : ∀ w : ℝ, HasDerivAt h ((1 + u) * Real.exp w - Real.exp u) w := fun w ↦
    (((Real.hasDerivAt_exp w).const_mul (1 + u)).sub (hasDerivAt_const w (1 + u)) |>.sub
      ((hasDerivAt_id' w).mul_const (Real.exp u))).congr_deriv (by ring)
  have hh_cont : ContinuousOn h (Ici u) :=
    (((continuous_const.mul Real.continuous_exp).sub continuous_const).sub
      (continuous_id.mul continuous_const)).continuousOn
  have hh_mono : StrictMonoOn h (Ici u) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici u) hh_cont fun w hw ↦ ?_
    rw [interior_Ici] at hw
    rw [(hh_deriv w).deriv]
    have he : Real.exp u < Real.exp w := Real.exp_lt_exp.mpr hw
    have h1u : 1 ≤ 1 + u := by linarith [mul_nonneg hβ.le hτ]
    nlinarith [Real.exp_pos w]
  have hhv : 0 < h v := lt_of_le_of_lt (by dsimp [h]; linarith [Real.add_one_le_exp u])
    (hh_mono self_mem_Ici huv.le huv)
  have hdiff : syncReturnMap R β ν τ (syncA0 β τ) - syncA0 β τ =
      (Real.exp (-u - v) / β ^ 2) * h v := by
    rw [syncReturnMap_syncA0 hβ.ne', syncA0_def]
    have he1 : Real.exp (-β * τ) = Real.exp (-u - v) * Real.exp v := by
      rw [← Real.exp_add]; dsimp [u, v]; ring_nf
    have he2 : Real.exp (-β * R) = Real.exp (-u - v) * Real.exp u := by
      rw [← Real.exp_add]; dsimp [u, v]; ring_nf
    have he12 : Real.exp (-β * τ) * Real.exp (-β * R) = Real.exp (-u - v) := by
      rw [← Real.exp_add]; dsimp [u, v]; ring_nf
    calc
      1 / β ^ 2 - ((1 + β * τ) / β ^ 2 * Real.exp (-β * τ) + R / β) * Real.exp (-β * R) -
          (1 - (1 + β * τ) * Real.exp (-β * τ)) / β ^ 2
        = ((1 + u) * Real.exp (-β * τ) - (1 + u) * (Real.exp (-β * τ) * Real.exp (-β * R)) -
            v * Real.exp (-β * R)) / β ^ 2 := by dsimp [u, v]; field_simp [hβ.ne']; ring
      _ = ((1 + u) * (Real.exp (-u - v) * Real.exp v) - (1 + u) * Real.exp (-u - v) -
            v * (Real.exp (-u - v) * Real.exp u)) / β ^ 2 := by rw [he12, he1, he2]
      _ = (Real.exp (-u - v) / β ^ 2) * h v := by dsimp [h]; ring
  linarith [hdiff, mul_pos (div_pos (Real.exp_pos (-u - v)) (sq_pos_of_pos hβ)) hhv]

theorem syncReturnMap_syncATau_lt {R β ν τ : ℝ} (hβ : 0 < β) (hcond : condSync R β ν τ) :
    syncReturnMap R β ν τ (syncATau R β ν τ) < syncATau R β ν τ := by
  have hprod : 0 < β ^ 2 * syncATau R β ν τ := mul_pos (sq_pos_of_pos hβ) (syncATau_pos hcond)
  have hexp : 1 - β ^ 2 * syncATau R β ν τ < Real.exp (-β ^ 2 * syncATau R β ν τ) := by
    have h1 := Real.add_one_lt_exp (neg_ne_zero.mpr hprod.ne')
    rw [show -(β ^ 2 * syncATau R β ν τ) = -β ^ 2 * syncATau R β ν τ by ring] at h1
    linarith
  rw [syncReturnMap_syncATau hβ.ne' hcond.sub_pos.ne', div_lt_iff₀ (sq_pos_of_pos hβ)]
  linarith

private theorem syncReturnMap_lt_of_ge_syncATau_of_bounds {R β ν τ A : ℝ}
    (hβ : 0 < β) (hν : 0 ≤ ν) (hcond : condSync R β ν τ)
    (hA0_lt_tau : syncA0 β τ < syncATau R β ν τ) (hA0_lt_inv : syncA0 β τ < 1 / β ^ 2)
    (hA0_lt_F : syncA0 β τ < syncReturnMap R β ν τ (syncA0 β τ))
    (hA : syncATau R β ν τ ≤ A) :
    syncA0 β τ < syncReturnMap R β ν τ A ∧ syncReturnMap R β ν τ A < A := by
  have hnu_nn : 0 ≤ syncNu β ν τ := mul_nonneg hν (Real.exp_nonneg _)
  let A₁ : ℝ := syncATau R β ν τ + 1 / (β * (β - syncNu β ν τ))
  have hlower : syncA0 β τ < syncReturnMap R β ν τ A := by
    by_cases hle : A ≤ A₁
    · have hmono : StrictMonoOn (syncReturnMap R β ν τ) (Iic A₁) := by
        refine strictMonoOn_of_deriv_pos (convex_Iic A₁)
          (continuous_syncReturnMap R β ν τ).continuousOn fun x hx ↦ ?_
        rw [interior_Iic] at hx; rw [deriv_syncReturnMap hβ.ne']
        exact syncReturnMapDeriv_pos_of_le hβ hν hcond hx.le
      exact hA0_lt_F.trans
        (hmono (hA0_lt_tau.le.trans (le_add_of_nonneg_right (div_nonneg zero_le_one
          (mul_nonneg hβ.le hcond.sub_pos.le)))) hle (hA0_lt_tau.trans_le hA))
    · push Not at hle
      have hcoef : 0 ≤ A * (1 - syncNu β ν τ / β) - syncR R β ν τ / β - 1 / β ^ 2 := by
        have h1 : A₁ * (1 - syncNu β ν τ / β) - syncR R β ν τ / β - 1 / β ^ 2 = 0 := by
          dsimp [A₁]; rw [syncATau_def]; field_simp [hβ.ne', hcond.sub_pos.ne']; ring
        have hpos : 0 < 1 - syncNu β ν τ / β := by
          rw [sub_pos, div_lt_one hβ]; exact hcond.syncNu_lt
        nlinarith
      have hge_inv : 1 / β ^ 2 ≤ syncReturnMap R β ν τ A := by
        rw [syncReturnMap_def]
        linarith [mul_nonneg hcoef (Real.exp_nonneg (-β * (syncR R β ν τ + syncNu β ν τ * A)))]
      exact hA0_lt_inv.trans_le hge_inv
  refine ⟨hlower, ?_⟩
  let d : ℝ := A - syncATau R β ν τ
  have hd : 0 ≤ d := sub_nonneg.mpr hA
  let a : ℝ := β ^ 2 * syncATau R β ν τ
  let b : ℝ := β * syncNu β ν τ * d
  have ha : 0 < a := mul_pos (sq_pos_of_pos hβ) (syncATau_pos hcond)
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg hβ.le hnu_nn) hd
  have hexp_ab : 1 - Real.exp (-(a + b)) ≤ (1 - Real.exp (-a)) + b := by
    have hsplit : Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) := by
      rw [neg_add, Real.exp_add]
    have h1 : Real.exp (-a) * (1 - Real.exp (-b)) ≤ 1 * b :=
      mul_le_mul (Real.exp_le_one_iff.mpr (by linarith)) (by linarith [Real.add_one_le_exp (-b)])
        (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)]) zero_le_one
    linarith
  have hF_repr : syncReturnMap R β ν τ A =
      (1 - Real.exp (-(a + b))) / β ^ 2 + d * (1 - syncNu β ν τ / β) * Real.exp (-(a + b)) := by
    rw [syncReturnMap_def]
    have hexp_arg : -β * (syncR R β ν τ + syncNu β ν τ * A) = -(a + b) := by
      dsimp [a, b, d]; rw [syncATau_def]; field_simp [hcond.sub_pos.ne']; ring
    have hcoef : A * (1 - syncNu β ν τ / β) - syncR R β ν τ / β - 1 / β ^ 2 =
        d * (1 - syncNu β ν τ / β) - 1 / β ^ 2 := by
      dsimp [d]; rw [syncATau_def]; field_simp [hβ.ne', hcond.sub_pos.ne']
    rw [hexp_arg, hcoef]; ring
  have ht1 : (1 - Real.exp (-(a + b))) / β ^ 2 ≤
      syncReturnMap R β ν τ (syncATau R β ν τ) + (syncNu β ν τ / β) * d := by
    rw [syncReturnMap_syncATau hβ.ne' hcond.sub_pos.ne']
    have hdiv := div_le_div_of_nonneg_right hexp_ab (sq_nonneg β)
    have ha_eq : -β ^ 2 * syncATau R β ν τ = -a := by dsimp [a]; ring
    have hb_eq : b / β ^ 2 = (syncNu β ν τ / β) * d := by dsimp [b]; field_simp [hβ.ne']
    rw [← ha_eq, add_div, hb_eq] at hdiv; exact hdiv
  have ht2 : d * (1 - syncNu β ν τ / β) * Real.exp (-(a + b)) ≤ d * (1 - syncNu β ν τ / β) :=
    mul_le_of_le_one_right
      (mul_nonneg hd (sub_nonneg.mpr ((div_le_one hβ).mpr hcond.syncNu_lt.le)))
      (Real.exp_le_one_iff.mpr (by linarith))
  have hlt_tau := syncReturnMap_syncATau_lt hβ hcond
  have hsum : syncReturnMap R β ν τ A ≤ syncReturnMap R β ν τ (syncATau R β ν τ) + d := by
    rw [hF_repr]; linarith
  linarith

/-- For every `A ≥ A_τ`, `A₀(τ) < F₁(A) < A`. -/
theorem syncReturnMap_lt_of_ge_syncATau {R β ν τ A : ℝ}
    (hβ : 0 < β) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hτR : τ < R) (hcond : condSync R β ν τ)
    (hA : syncATau R β ν τ ≤ A) :
    syncA0 β τ < syncReturnMap R β ν τ A ∧ syncReturnMap R β ν τ A < A :=
  syncReturnMap_lt_of_ge_syncATau_of_bounds hβ hν hcond
    (syncA0_lt_syncATau hβ hτ hτR hcond) (syncA0_lt_inv_sq hβ hτ)
    (syncA0_lt_syncReturnMap_syncA0 hβ hτ hτR) hA

/-! ### Fixed Point `syncAFP`, Global Attraction, Contraction, and Continuity at `τ = 0` -/

private theorem existsUnique_syncAFP_of_bounds {R β ν τ : ℝ}
    (hβ : 0 < β) (hν : 0 < ν) (hcond : condSync R β ν τ)
    (hA0_lt_tau : syncA0 β τ < syncATau R β ν τ)
    (hA0_lt_inv : syncA0 β τ < 1 / β ^ 2)
    (hA0_lt_F : syncA0 β τ < syncReturnMap R β ν τ (syncA0 β τ)) :
    ∃! A : ℝ, A ∈ Ici (syncA0 β τ) ∧ syncReturnMap R β ν τ A = A := by
  let g : ℝ → ℝ := fun A ↦ syncReturnMap R β ν τ A - A
  have hg_cont : Continuous g := (continuous_syncReturnMap R β ν τ).sub continuous_id
  have hg_deriv : ∀ A : ℝ, HasDerivAt g (deriv (syncReturnMap R β ν τ) A - 1) A := fun A ↦ by
    rw [deriv_syncReturnMap hβ.ne']
    exact (hasDerivAt_syncReturnMap' hβ.ne' A).sub (hasDerivAt_id' A)
  have hmem : (0 : ℝ) ∈ Icc (g (syncATau R β ν τ)) (g (syncA0 β τ)) :=
    ⟨(sub_neg.mpr (syncReturnMap_syncATau_lt hβ hcond)).le, (sub_pos.mpr hA0_lt_F).le⟩
  obtain ⟨Astar, hAstar_mem, hAstar_zero⟩ :=
    intermediate_value_Icc' hA0_lt_tau.le hg_cont.continuousOn hmem
  have hAstar_eq : syncReturnMap R β ν τ Astar = Astar := sub_eq_zero.mp hAstar_zero
  refine ⟨Astar, ⟨hAstar_mem.1, hAstar_eq⟩, fun A ⟨hA_ge, hA_eq⟩ ↦ ?_⟩
  have hlt_tau : ∀ x : ℝ, syncA0 β τ ≤ x → syncReturnMap R β ν τ x = x →
      x ∈ Ioo (syncA0 β τ) (syncATau R β ν τ) := fun x hx_ge hx_eq ↦ by
    refine ⟨lt_of_le_of_ne hx_ge fun heq ↦ by rw [← heq] at hx_eq; linarith, ?_⟩
    by_contra hge; push Not at hge
    linarith [(syncReturnMap_lt_of_ge_syncATau_of_bounds hβ hν.le hcond hA0_lt_tau hA0_lt_inv
      hA0_lt_F hge).2]
  suffices huniq : ∀ x₁ x₂ : ℝ, syncA0 β τ ≤ x₁ → x₁ < x₂ →
      syncReturnMap R β ν τ x₁ = x₁ → syncReturnMap R β ν τ x₂ = x₂ → False by
    rcases lt_trichotomy A Astar with hlt | rfl | hgt
    · exact False.elim (huniq A Astar hA_ge hlt hA_eq hAstar_eq)
    · rfl
    · exact False.elim (huniq Astar A hAstar_mem.1 hgt hAstar_eq hA_eq)
  intro x₁ x₂ hx₁_ge hx₁₂ hx₁_eq hx₂_eq
  have hx₁_mem := hlt_tau x₁ hx₁_ge hx₁_eq
  have hx₂_mem := hlt_tau x₂ (hx₁_ge.trans hx₁₂.le) hx₂_eq
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope (f := g)
    (f' := fun x ↦ deriv (syncReturnMap R β ν τ) x - 1) hx₁_mem.1 hg_cont.continuousOn
    (fun x _ ↦ hg_deriv x)
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope (f := g)
    (f' := fun x ↦ deriv (syncReturnMap R β ν τ) x - 1) hx₁₂ hg_cont.continuousOn
    (fun x _ ↦ hg_deriv x)
  have hg0 : g (syncA0 β τ) > 0 := sub_pos.mpr hA0_lt_F
  have hg1 : g x₁ = 0 := sub_eq_zero.mpr hx₁_eq
  have hg2 : g x₂ = 0 := sub_eq_zero.mpr hx₂_eq
  have hc₁_lt : deriv (syncReturnMap R β ν τ) c₁ < 1 := by
    have hdiv : (g x₁ - g (syncA0 β τ)) / (x₁ - syncA0 β τ) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hx₁_mem.1)
    linarith [hc₁_eq]
  have hc₂_eq1 : deriv (syncReturnMap R β ν τ) c₂ = 1 := by
    rw [show g x₂ - g x₁ = 0 by linarith, zero_div] at hc₂_eq; linarith
  have hanti := syncReturnMap_deriv_strictAntiOn_Iic hβ hν hcond
    (hc₁_mem.2.le.trans (hx₁₂.le.trans hx₂_mem.2.le)) (hc₂_mem.2.le.trans hx₂_mem.2.le)
    (hc₁_mem.2.trans hc₂_mem.1)
  linarith

/-- Existence and uniqueness of the fixed point `A_FP` on `[A₀(τ), +∞)`. -/
theorem existsUnique_syncAFP_Ici {R β ν τ : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hτ : 0 ≤ τ) (hτR : τ < R) (hcond : condSync R β ν τ) :
    ∃! A : ℝ, A ∈ Ici (syncA0 β τ) ∧ syncReturnMap R β ν τ A = A :=
  existsUnique_syncAFP_of_bounds hβ hν hcond (syncA0_lt_syncATau hβ hτ hτR hcond)
    (syncA0_lt_inv_sq hβ hτ) (syncA0_lt_syncReturnMap_syncA0 hβ hτ hτR)

/-- Existence and uniqueness of the fixed point `A_FP` inside `[A₀(τ), A_τ]`. -/
theorem existsUnique_syncAFP {R β ν τ : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hτ : 0 ≤ τ) (hτR : τ < R) (hcond : condSync R β ν τ) :
    ∃! A : ℝ, A ∈ Icc (syncA0 β τ) (syncATau R β ν τ) ∧ syncReturnMap R β ν τ A = A := by
  obtain ⟨A, ⟨hA_ge, hA_eq⟩, huniq⟩ := existsUnique_syncAFP_Ici hβ hν hτ hτR hcond
  have hA_lt : A < syncATau R β ν τ := by
    by_contra hge; push Not at hge
    linarith [(syncReturnMap_lt_of_ge_syncATau hβ hν.le hτ hτR hcond hge).2]
  exact ⟨A, ⟨⟨hA_ge, hA_lt.le⟩, hA_eq⟩, fun A' ⟨hA'_mem, hA'_eq⟩ ↦ huniq A' ⟨hA'_mem.1, hA'_eq⟩⟩

/-- Unique globally attracting fixed point `A_FP` of the 1D synchronized return map `F₁`. -/
noncomputable def syncAFP (R β ν τ : ℝ) : ℝ :=
  Classical.epsilon (fun A : ℝ ↦ A ∈ Ici (syncA0 β τ) ∧ syncReturnMap R β ν τ A = A)

theorem syncAFP_def (R β ν τ : ℝ) :
    syncAFP R β ν τ =
      Classical.epsilon (fun A : ℝ ↦ A ∈ Ici (syncA0 β τ) ∧ syncReturnMap R β ν τ A = A) := by
  rfl

theorem syncAFP_spec {R β ν τ : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hτ : 0 ≤ τ) (hτR : τ < R) (hcond : condSync R β ν τ) :
    syncAFP R β ν τ ∈ Ici (syncA0 β τ) ∧
      syncReturnMap R β ν τ (syncAFP R β ν τ) = syncAFP R β ν τ :=
  Classical.epsilon_spec (existsUnique_syncAFP_Ici hβ hν hτ hτR hcond).exists

theorem syncAFP_eq {R β ν τ : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hτ : 0 ≤ τ) (hτR : τ < R) (hcond : condSync R β ν τ) :
    syncReturnMap R β ν τ (syncAFP R β ν τ) = syncAFP R β ν τ :=
  (syncAFP_spec hβ hν hτ hτR hcond).2

theorem syncAFP_mem_Ioo {R β ν τ : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hτ : 0 ≤ τ) (hτR : τ < R) (hcond : condSync R β ν τ) :
    syncAFP R β ν τ ∈ Ioo (syncA0 β τ) (syncATau R β ν τ) := by
  obtain ⟨hge, heq⟩ := syncAFP_spec hβ hν hτ hτR hcond
  have hgt : syncA0 β τ < syncAFP R β ν τ := lt_of_le_of_ne hge fun h0 ↦ by
    have hlt := syncA0_lt_syncReturnMap_syncA0 (R := R) (ν := ν) hβ hτ hτR
    rw [h0, heq] at hlt
    exact hlt.false
  have hlt : syncAFP R β ν τ < syncATau R β ν τ := by
    by_contra hle; push Not at hle
    linarith [(syncReturnMap_lt_of_ge_syncATau hβ hν.le hτ hτR hcond hle).2]
  exact ⟨hgt, hlt⟩

theorem syncAFP_eq_iff {R β ν τ A : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hτ : 0 ≤ τ) (hτR : τ < R) (hcond : condSync R β ν τ) :
    A = syncAFP R β ν τ ↔ A ∈ Ici (syncA0 β τ) ∧ syncReturnMap R β ν τ A = A :=
  ⟨fun h ↦ h ▸ syncAFP_spec hβ hν hτ hτR hcond,
    fun h ↦ (existsUnique_syncAFP_Ici hβ hν hτ hτR hcond).unique h
      (syncAFP_spec hβ hν hτ hτR hcond)⟩

theorem syncAFP_pos {R β ν τ : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hτ : 0 ≤ τ) (hτR : τ < R) (hcond : condSync R β ν τ) : 0 < syncAFP R β ν τ :=
  (syncA0_nonneg β τ).trans_lt (syncAFP_mem_Ioo hβ hν hτ hτR hcond).1

private theorem one_sub_lt_one_add_mul_exp_neg_two {t : ℝ} (ht : 0 < t) :
    1 - t < (1 + t) * Real.exp (-2 * t) := by
  let φ : ℝ → ℝ := fun s ↦ (1 + s) * Real.exp (-2 * s) - (1 - s)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (1 - (1 + 2 * s) * Real.exp (-2 * s)) s := fun s ↦ by
    have hd1 : HasDerivAt (fun u ↦ 1 + u) 1 s :=
      ((hasDerivAt_id' s).const_add 1).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun u ↦ Real.exp (-2 * u)) (-2 * Real.exp (-2 * s)) s :=
      ((hasDerivAt_id' s).const_mul (-2)).exp.congr_deriv (by ring)
    have hd3 : HasDerivAt (fun u ↦ 1 - u) (-1) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
    exact ((hd1.mul hd2).sub hd3).congr_deriv (by ring)
  have hφ_mono : StrictMonoOn φ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (((continuous_const.add continuous_id).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
        (continuous_const.sub continuous_id)).continuousOn fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hφ_deriv s).deriv]
    have h2s : 1 + 2 * s < Real.exp (2 * s) := by
      linarith [Real.add_one_lt_exp (show 2 * s ≠ 0 by linarith [show 0 < s from hs])]
    have hprod : (1 + 2 * s) * Real.exp (-2 * s) < 1 := by
      calc
        (1 + 2 * s) * Real.exp (-2 * s) < Real.exp (2 * s) * Real.exp (-2 * s) :=
          mul_lt_mul_of_pos_right h2s (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add]; simp
    linarith
  have hφ_pos : 0 < φ t := by
    have h0 : φ 0 = 0 := by dsimp [φ]; simp
    linarith [hφ_mono (self_mem_Ici : (0 : ℝ) ∈ Ici 0) ht.le ht]
  dsimp [φ] at hφ_pos
  linarith

private theorem syncReturnMap_aMax_lt {R β ν τ : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hτ : 0 ≤ τ) (hτR : τ < R) (hcond : condSync R β ν τ) :
    syncReturnMap R β ν τ (R / (β - ν)) < R / (β - ν) := by
  have hR : 0 < R := hτ.trans_lt hτR
  have hνβ : ν < β := hcond.nu_lt hβ.le hτ hν.le
  let aMax : ℝ := R / (β - ν)
  let y : ℝ := β ^ 2 * aMax
  let u : ℝ := β * τ
  let z : ℝ := β * (syncR R β ν τ + syncNu β ν τ * aMax - β * aMax)
  have hy_pos : 0 < y := mul_pos (sq_pos_of_pos hβ) (div_pos hR (sub_pos.mpr hνβ))
  have hu_nn : 0 ≤ u := mul_nonneg hβ.le hτ
  have hu_lt_y : u < y := by
    have hu_lt_R : u < β * R := mul_lt_mul_of_pos_left hτR hβ
    have hβR_eq : β * R = ((β - ν) / β) * y := by
      dsimp [y, aMax]; field_simp [hβ.ne', (sub_pos.mpr hνβ).ne']
    have hy_le : ((β - ν) / β) * y ≤ y :=
      mul_le_of_le_one_left hy_pos.le ((div_le_one hβ).mpr (by linarith))
    linarith
  have hz_eq : z = (ν / β) * ((Real.exp u - 1) * (y - 1) + u) := by
    dsimp [z, y, u, aMax]; rw [syncR_def, syncNu_def]
    field_simp [hβ.ne', (sub_pos.mpr hνβ).ne']; ring
  have hexp_main : 1 - y < (1 + z) * Real.exp (-(y + z)) := by
    by_cases hy1 : 1 ≤ y
    · have hz_nn : 0 ≤ z := by
        rw [hz_eq]
        exact mul_nonneg (div_nonneg hν.le hβ.le)
          (add_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hu_nn)) (by linarith)) hu_nn)
      linarith [mul_pos (by linarith : 0 < 1 + z) (Real.exp_pos (-(y + z)))]
    · push Not at hy1
      have h1mu : (Real.exp u - 1) * (1 - u) ≤ u := by
        have h2 : Real.exp u * (1 - u) ≤ 1 := by
          calc
            Real.exp u * (1 - u) ≤ Real.exp u * Real.exp (-u) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-u)])
                (Real.exp_nonneg _)
            _ = 1 := by rw [← Real.exp_add]; simp
        linarith
      have hsub_u : (Real.exp u - 1) * (1 - y) ≤ u :=
        (mul_le_mul_of_nonneg_left (by linarith)
          (sub_nonneg.mpr (Real.one_le_exp hu_nn))).trans h1mu
      have hz_nn : 0 ≤ z := by
        rw [hz_eq, show (Real.exp u - 1) * (y - 1) + u = u - (Real.exp u - 1) * (1 - y) by ring]
        exact mul_nonneg (div_nonneg hν.le hβ.le) (by linarith)
      have hz_lt_y : z < y := by
        rw [hz_eq]
        have he1 : 0 ≤ (Real.exp u - 1) * (1 - y) :=
          mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hu_nn)) (by linarith)
        have hle1 : (Real.exp u - 1) * (y - 1) + u ≤ u := by linarith
        rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
        · have hu0' : u = 0 := hu0.symm
          rw [hu0']; simpa using hy_pos
        · have h1 : (ν / β) * ((Real.exp u - 1) * (y - 1) + u) ≤ (ν / β) * u :=
            mul_le_mul_of_nonneg_left hle1 (div_nonneg hν.le hβ.le)
          have hlt2 : (ν / β) * u < u := mul_lt_of_lt_one_left hu_pos ((div_lt_one hβ).mpr hνβ)
          linarith
      let ψ : ℝ → ℝ := fun t ↦ (1 + t) * Real.exp (-t)
      have hψ_anti : StrictAntiOn ψ (Ici 0) := by
        refine strictAntiOn_of_deriv_neg (convex_Ici 0)
          ((continuous_const.add continuous_id).mul
            (Real.continuous_exp.comp continuous_neg)).continuousOn fun t ht ↦ ?_
        rw [interior_Ici] at ht
        have ht' : 0 < t := ht
        have hneg : HasDerivAt (fun u ↦ -u) (-1) t :=
          (hasDerivAt_id' t).neg.congr_deriv (by ring)
        have hd : HasDerivAt ψ (-t * Real.exp (-t)) t :=
          (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).mul hneg.exp).congr_deriv
            (by simp; ring)
        rw [hd.deriv]
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos ht') (Real.exp_pos _)
      have hψ_lt : (1 + y) * Real.exp (-y) < (1 + z) * Real.exp (-z) :=
        hψ_anti hz_nn hy_pos.le hz_lt_y
      have h1my : (1 - y) * Real.exp y < (1 + y) * Real.exp (-y) := by
        have hmul := mul_lt_mul_of_pos_right (one_sub_lt_one_add_mul_exp_neg_two hy_pos)
          (Real.exp_pos y)
        have he : Real.exp (-2 * y) * Real.exp y = Real.exp (-y) := by
          rw [← Real.exp_add]; ring_nf
        rwa [mul_assoc, he] at hmul
      have he_mul := mul_lt_mul_of_pos_right (h1my.trans hψ_lt) (Real.exp_pos (-y))
      have hey : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
      have hez : Real.exp (-z) * Real.exp (-y) = Real.exp (-(y + z)) := by
        rw [← Real.exp_add]; ring_nf
      rw [mul_assoc, hey, mul_one, mul_assoc, hez] at he_mul
      exact he_mul
  have hF_id : β ^ 2 * (syncReturnMap R β ν τ aMax - aMax) =
      (1 - y) - (1 + z) * Real.exp (-(y + z)) := by
    rw [syncReturnMap_def]
    have harg : -β * (syncR R β ν τ + syncNu β ν τ * aMax) = -(y + z) := by
      dsimp [y, z]; ring
    have hcoef : aMax * (1 - syncNu β ν τ / β) - syncR R β ν τ / β - 1 / β ^ 2 =
        -(1 + z) / β ^ 2 := by
      dsimp [z]; field_simp [hβ.ne']; ring
    rw [harg, hcoef]
    have h1 : β ^ 2 * (1 / β ^ 2 + -(1 + z) / β ^ 2 * Real.exp (-(y + z)) - aMax) =
        (1 - β ^ 2 * aMax) - (1 + z) * Real.exp (-(y + z)) := by
      field_simp [hβ.ne']; ring
    rw [h1]
  have hneg : β ^ 2 * (syncReturnMap R β ν τ aMax - aMax) < 0 := by linarith
  exact sub_neg.mp (neg_of_mul_neg_right hneg (sq_nonneg β))

/-- Upper bound `syncAFP R β ν τ < R / (β - ν)` against the invariant-box bound `A_max`. -/
theorem syncAFP_lt_aMax {R β ν τ : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hτ : 0 ≤ τ) (hτR : τ < R) (hcond : condSync R β ν τ) :
    syncAFP R β ν τ < R / (β - ν) := by
  have hR : 0 < R := hτ.trans_lt hτR
  have hνβ : ν < β := hcond.nu_lt hβ.le hτ hν.le
  let aMax : ℝ := R / (β - ν)
  have ha0_lt : syncA0 β τ < aMax := by
    have h1 : 1 - β * τ ≤ Real.exp (-β * τ) := by linarith [Real.add_one_le_exp (-β * τ)]
    have h2 : Real.exp (-β * τ) ≤ (1 + β * τ) * Real.exp (-β * τ) :=
      le_mul_of_one_le_left (Real.exp_nonneg _) (by linarith [mul_nonneg hβ.le hτ])
    have hβA0 : β * syncA0 β τ = (1 - (1 + β * τ) * Real.exp (-β * τ)) / β := by
      rw [syncA0_def]; field_simp [hβ.ne']
    have hlt : syncA0 β τ < R / β := by
      rw [lt_div_iff₀ hβ, mul_comm, hβA0, div_lt_iff₀ hβ]; nlinarith
    exact hlt.trans (div_lt_div_of_pos_left hR (sub_pos.mpr hνβ) (by linarith))
  have hmem : (0 : ℝ) ∈ Icc (syncReturnMap R β ν τ aMax - aMax)
      (syncReturnMap R β ν τ (syncA0 β τ) - syncA0 β τ) :=
    ⟨(sub_neg.mpr (syncReturnMap_aMax_lt hβ hν hτ hτR hcond)).le,
      (sub_pos.mpr (syncA0_lt_syncReturnMap_syncA0 hβ hτ hτR)).le⟩
  obtain ⟨A', hA'_mem, hA'_zero⟩ := intermediate_value_Icc' ha0_lt.le
    ((continuous_syncReturnMap R β ν τ).sub continuous_id).continuousOn hmem
  have hA'_eq : A' = syncAFP R β ν τ :=
    (syncAFP_eq_iff hβ hν hτ hτR hcond).mpr ⟨hA'_mem.1, sub_eq_zero.mp hA'_zero⟩
  have hA'_ne : A' ≠ aMax := fun heq ↦ by
    have hlt := syncReturnMap_aMax_lt hβ hν hτ hτR hcond
    rw [heq] at hA'_zero
    linarith [show syncReturnMap R β ν τ aMax - aMax = 0 from hA'_zero]
  exact hA'_eq ▸ lt_of_le_of_ne hA'_mem.2 hA'_ne

/-- At `syncAFP`, `0 < F₁'(A_FP) < 1`. -/
theorem syncReturnMap_deriv_syncAFP_bounds {R β ν τ : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hτ : 0 ≤ τ) (hτR : τ < R) (hcond : condSync R β ν τ) :
    0 < deriv (syncReturnMap R β ν τ) (syncAFP R β ν τ) ∧
      deriv (syncReturnMap R β ν τ) (syncAFP R β ν τ) < 1 := by
  have hmem := syncAFP_mem_Ioo hβ hν hτ hτR hcond
  have hpos : 0 < deriv (syncReturnMap R β ν τ) (syncAFP R β ν τ) := by
    rw [deriv_syncReturnMap hβ.ne']
    exact syncReturnMapDeriv_pos_of_le hβ hν.le hcond
      (hmem.2.le.trans (le_add_of_nonneg_right (div_nonneg zero_le_one
        (mul_nonneg hβ.le hcond.sub_pos.le))))
  let g : ℝ → ℝ := fun A ↦ syncReturnMap R β ν τ A - A
  have hg_cont : Continuous g := (continuous_syncReturnMap R β ν τ).sub continuous_id
  have hg_deriv : ∀ A : ℝ, HasDerivAt g (deriv (syncReturnMap R β ν τ) A - 1) A := fun A ↦ by
    rw [deriv_syncReturnMap hβ.ne']
    exact (hasDerivAt_syncReturnMap' hβ.ne' A).sub (hasDerivAt_id' A)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (f := g)
    (f' := fun x ↦ deriv (syncReturnMap R β ν τ) x - 1) hmem.1 hg_cont.continuousOn
    (fun x _ ↦ hg_deriv x)
  have hg_A0 : 0 < g (syncA0 β τ) := sub_pos.mpr (syncA0_lt_syncReturnMap_syncA0 hβ hτ hτR)
  have hg_FP : g (syncAFP R β ν τ) = 0 := sub_eq_zero.mpr (syncAFP_eq hβ hν hτ hτR hcond)
  have hc_lt : deriv (syncReturnMap R β ν τ) c < 1 := by
    have hdiv : (g (syncAFP R β ν τ) - g (syncA0 β τ)) / (syncAFP R β ν τ - syncA0 β τ) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hmem.1)
    linarith [hc_eq]
  have hanti := syncReturnMap_deriv_strictAntiOn_Iic hβ hν hcond
    (hc_mem.2.le.trans hmem.2.le) hmem.2.le hc_mem.2
  exact ⟨hpos, hanti.trans hc_lt⟩

/-- Local geometric contraction of `syncReturnMap` in a neighborhood of `syncAFP`. -/
theorem syncReturnMap_contraction_nhds {R β ν τ : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hτ : 0 ≤ τ) (hτR : τ < R) (hcond : condSync R β ν τ) :
    ∃ ε > 0, ∃ γ ∈ Ioo (0 : ℝ) 1,
      ∀ A ∈ Icc (syncAFP R β ν τ - ε) (syncAFP R β ν τ + ε),
        |syncReturnMap R β ν τ A - syncAFP R β ν τ| ≤ γ * |A - syncAFP R β ν τ| := by
  let Astar := syncAFP R β ν τ
  obtain ⟨hd_pos, hd_lt⟩ := syncReturnMap_deriv_syncAFP_bounds hβ hν hτ hτR hcond
  let γ : ℝ := (1 + deriv (syncReturnMap R β ν τ) Astar) / 2
  have hγ_mem : γ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩
  have hd_mem : syncReturnMapDeriv R β ν τ Astar ∈ Ioo 0 γ := by
    rw [← deriv_syncReturnMap hβ.ne']; exact ⟨hd_pos, by dsimp [γ]; linarith⟩
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp
    ((continuous_syncReturnMapDeriv R β ν τ).continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds hd_mem))
  refine ⟨ε / 2, half_pos hε_pos, γ, hγ_mem, fun A hA ↦ ?_⟩
  have hFP_eq : syncReturnMap R β ν τ Astar = Astar := syncAFP_eq hβ hν hτ hτR hcond
  have hbound : ∀ x ∈ Icc (Astar - ε / 2) (Astar + ε / 2),
      |syncReturnMapDeriv R β ν τ x| ≤ γ := fun x hx ↦ by
    have hx_ball : x ∈ Metric.ball Astar ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hfx := hball hx_ball
    rw [abs_of_pos hfx.1]; exact hfx.2.le
  rcases lt_trichotomy A Astar with hlt | rfl | hgt
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (f := syncReturnMap R β ν τ)
      (f' := syncReturnMapDeriv R β ν τ) hlt (continuous_syncReturnMap R β ν τ).continuousOn
      (fun x _ ↦ hasDerivAt_syncReturnMap' hβ.ne' x)
    have hdiff : syncReturnMap R β ν τ A - Astar =
        syncReturnMapDeriv R β ν τ c * (A - Astar) := by
      have h1 := (eq_div_iff (sub_pos.mpr hlt).ne').mp hc_eq
      rw [hFP_eq] at h1; linarith
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound c ⟨hA.1.trans hc_mem.1.le,
      hc_mem.2.le.trans (le_add_of_nonneg_right (half_pos hε_pos).le)⟩) (abs_nonneg _)
  · dsimp [Astar]
    rw [hFP_eq, sub_self, abs_zero]
    positivity
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (f := syncReturnMap R β ν τ)
      (f' := syncReturnMapDeriv R β ν τ) hgt (continuous_syncReturnMap R β ν τ).continuousOn
      (fun x _ ↦ hasDerivAt_syncReturnMap' hβ.ne' x)
    have hdiff : syncReturnMap R β ν τ A - Astar =
        syncReturnMapDeriv R β ν τ c * (A - Astar) := by
      have h1 := (eq_div_iff (sub_pos.mpr hgt).ne').mp hc_eq
      rw [hFP_eq] at h1; exact h1.symm
    rw [hdiff, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound c
      ⟨(sub_le_self _ (half_pos hε_pos).le).trans hc_mem.1.le, hc_mem.2.le.trans hA.2⟩)
      (abs_nonneg _)

/-- Global attraction of `syncReturnMap`: every orbit starting in `[A₀(τ), +∞)` converges to
`syncAFP`. -/
theorem tendsto_syncReturnMap_iterate {R β ν τ : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (hτ : 0 ≤ τ) (hτR : τ < R) (hcond : condSync R β ν τ)
    {A : ℝ} (hA : A ∈ Ici (syncA0 β τ)) :
    Tendsto (fun n ↦ (syncReturnMap R β ν τ)^[n] A) atTop (𝓝 (syncAFP R β ν τ)) := by
  let F := syncReturnMap R β ν τ
  let Astar := syncAFP R β ν τ
  have hF_cont : Continuous F := continuous_syncReturnMap R β ν τ
  have hFP_mem : Astar ∈ Ioo (syncA0 β τ) (syncATau R β ν τ) :=
    syncAFP_mem_Ioo hβ hν hτ hτR hcond
  have hFP_eq : F Astar = Astar := syncAFP_eq hβ hν hτ hτR hcond
  have hmono_Iic := syncReturnMap_strictMonoOn hβ hν.le hcond
  have hF_A0 : syncA0 β τ < F (syncA0 β τ) := syncA0_lt_syncReturnMap_syncA0 hβ hτ hτR
  have hF_ATau : F (syncATau R β ν τ) < syncATau R β ν τ := syncReturnMap_syncATau_lt hβ hcond
  have hinv_Ici : ∀ x ∈ Ici (syncA0 β τ), F x ∈ Ici (syncA0 β τ) := fun x hx ↦ by
    by_cases hle : x ≤ syncATau R β ν τ
    · rcases eq_or_lt_of_le hx with rfl | hlt
      · exact hF_A0.le
      · exact (hF_A0.trans (hmono_Iic (syncA0_lt_syncATau hβ hτ hτR hcond).le hle hlt)).le
    · push Not at hle
      exact (syncReturnMap_lt_of_ge_syncATau hβ hν.le hτ hτR hcond hle.le).1.le
  have horb_Ici : ∀ n : ℕ, F^[n] A ∈ Ici (syncA0 β τ) := fun n ↦ by
    induction n with
    | zero => simpa using hA
    | succ n ih => rw [Function.iterate_succ_apply']; exact hinv_Ici _ ih
  have hconv_Icc : ∀ B ∈ Icc (syncA0 β τ) (syncATau R β ν τ),
      Tendsto (fun n ↦ F^[n] B) atTop (𝓝 Astar) := by
    intro B hB
    have hg_cont : Continuous (fun x ↦ F x - x) := hF_cont.sub continuous_id
    have hgt_left : ∀ x ∈ Ico (syncA0 β τ) Astar, x < F x := fun x hx ↦ by
      by_contra hle; push Not at hle
      have hmem : (0 : ℝ) ∈ Icc (F x - x) (F (syncA0 β τ) - syncA0 β τ) :=
        ⟨by linarith, by linarith [hF_A0]⟩
      obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc' hx.1 hg_cont.continuousOn hmem
      have hr_eq : r = Astar := (syncAFP_eq_iff hβ hν hτ hτR hcond).mpr
        ⟨hr_mem.1, sub_eq_zero.mp hr_zero⟩
      linarith [hr_mem.2, hx.2]
    have hlt_right : ∀ x ∈ Ioc Astar (syncATau R β ν τ), F x < x := fun x hx ↦ by
      by_contra hle; push Not at hle
      have hmem : (0 : ℝ) ∈ Icc (F (syncATau R β ν τ) - syncATau R β ν τ) (F x - x) :=
        ⟨by linarith [hF_ATau], by linarith⟩
      obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc' hx.2 hg_cont.continuousOn hmem
      have hr_eq : r = Astar := (syncAFP_eq_iff hβ hν hτ hτR hcond).mpr
        ⟨hFP_mem.1.le.trans (hx.1.le.trans hr_mem.1), sub_eq_zero.mp hr_zero⟩
      linarith [hr_mem.1, hx.1]
    rcases le_total B Astar with hBA | hAB
    · have hstep : ∀ n : ℕ, F^[n] B ∈ Icc (syncA0 β τ) Astar ∧ F^[n] B ≤ F^[n + 1] B := by
        intro n; induction n with
        | zero =>
          refine ⟨⟨hB.1, hBA⟩, ?_⟩
          rcases eq_or_lt_of_le hBA with rfl | hlt
          · simp [hFP_eq]
          · exact (hgt_left B ⟨hB.1, hlt⟩).le
        | succ n ih =>
          obtain ⟨hn_mem, hn_le⟩ := ih
          have hn1_le : F^[n + 1] B ≤ Astar := by
            rw [Function.iterate_succ_apply', ← hFP_eq]
            exact hmono_Iic.monotoneOn (hn_mem.2.trans hFP_mem.2.le) hFP_mem.2.le hn_mem.2
          have hn1_ge : syncA0 β τ ≤ F^[n + 1] B := hn_mem.1.trans hn_le
          refine ⟨⟨hn1_ge, hn1_le⟩, ?_⟩
          rw [Function.iterate_succ_apply' (n := n + 1)]
          rcases eq_or_lt_of_le hn1_le with heq | hlt
          · simp [heq, hFP_eq]
          · exact (hgt_left _ ⟨hn1_ge, hlt⟩).le
      have hbdd : BddAbove (range (fun n ↦ F^[n] B)) :=
        ⟨Astar, fun _ ⟨n, hn⟩ ↦ hn ▸ (hstep n).1.2⟩
      have hL_tend := tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ (hstep n).2) hbdd
      have hFL_tend : Tendsto (fun n ↦ F^[n + 1] B) atTop (𝓝 (F (⨆ n, F^[n] B))) := by
        simpa only [Function.iterate_succ_apply', Function.comp_def] using
          hF_cont.continuousAt.tendsto.comp hL_tend
      have hFL_eq := tendsto_nhds_unique hFL_tend ((tendsto_add_atTop_iff_nat 1).mpr hL_tend)
      have hL_eq : (⨆ n, F^[n] B) = Astar :=
        (syncAFP_eq_iff hβ hν hτ hτR hcond).mpr ⟨(hstep 0).1.1.trans (le_ciSup hbdd 0), hFL_eq⟩
      rwa [← hL_eq]
    · have hstep : ∀ n : ℕ, F^[n] B ∈ Icc Astar (syncATau R β ν τ) ∧ F^[n + 1] B ≤ F^[n] B := by
        intro n; induction n with
        | zero =>
          refine ⟨⟨hAB, hB.2⟩, ?_⟩
          rcases eq_or_lt_of_le hAB with rfl | hlt
          · simp [hFP_eq]
          · exact (hlt_right B ⟨hlt, hB.2⟩).le
        | succ n ih =>
          obtain ⟨hn_mem, hn_ge⟩ := ih
          have hn1_ge : Astar ≤ F^[n + 1] B := by
            rw [Function.iterate_succ_apply', ← hFP_eq]
            exact hmono_Iic.monotoneOn hFP_mem.2.le hn_mem.2 hn_mem.1
          have hn1_le : F^[n + 1] B ≤ syncATau R β ν τ := hn_ge.trans hn_mem.2
          refine ⟨⟨hn1_ge, hn1_le⟩, ?_⟩
          rw [Function.iterate_succ_apply' (n := n + 1)]
          rcases eq_or_lt_of_le hn1_ge with heq | hlt
          · simp [← heq, hFP_eq]
          · exact (hlt_right _ ⟨hlt, hn1_le⟩).le
      have hbdd : BddBelow (range (fun n ↦ F^[n] B)) :=
        ⟨Astar, fun _ ⟨n, hn⟩ ↦ hn ▸ (hstep n).1.1⟩
      have hL_tend := tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n ↦ (hstep n).2) hbdd
      have hFL_tend : Tendsto (fun n ↦ F^[n + 1] B) atTop (𝓝 (F (⨅ n, F^[n] B))) := by
        simpa only [Function.iterate_succ_apply', Function.comp_def] using
          hF_cont.continuousAt.tendsto.comp hL_tend
      have hFL_eq := tendsto_nhds_unique hFL_tend ((tendsto_add_atTop_iff_nat 1).mpr hL_tend)
      have hL_eq : (⨅ n, F^[n] B) = Astar := (syncAFP_eq_iff hβ hν hτ hτR hcond).mpr
        ⟨hFP_mem.1.le.trans (le_ciInf fun n ↦ (hstep n).1.1), hFL_eq⟩
      rwa [← hL_eq]
  by_cases hle : A ≤ syncATau R β ν τ
  · exact hconv_Icc A ⟨hA, hle⟩
  · have hex : ∃ n : ℕ, F^[n] A < syncATau R β ν τ := by
      by_contra hnot; push Not at hnot
      have hanti_seq : Antitone (fun n ↦ F^[n] A) := antitone_nat_of_succ_le fun n ↦ by
        rw [Function.iterate_succ_apply']
        exact (syncReturnMap_lt_of_ge_syncATau hβ hν.le hτ hτR hcond (hnot n)).2.le
      have hbdd : BddBelow (range (fun n ↦ F^[n] A)) :=
        ⟨syncATau R β ν τ, fun _ ⟨n, hn⟩ ↦ hn ▸ hnot n⟩
      have hL_tend := tendsto_atTop_ciInf hanti_seq hbdd
      have hFL_tend : Tendsto (fun n ↦ F^[n + 1] A) atTop (𝓝 (F (⨅ n, F^[n] A))) := by
        simpa only [Function.iterate_succ_apply', Function.comp_def] using
          hF_cont.continuousAt.tendsto.comp hL_tend
      have hFL_eq := tendsto_nhds_unique hFL_tend ((tendsto_add_atTop_iff_nat 1).mpr hL_tend)
      linarith [(syncReturnMap_lt_of_ge_syncATau hβ hν.le hτ hτR hcond (le_ciInf hnot)).2]
    obtain ⟨n₀, hn₀⟩ := hex
    have hshift : Tendsto (fun k ↦ (fun m ↦ F^[m] A) (k + n₀)) atTop (𝓝 Astar) := by
      simpa only [Function.iterate_add_apply] using hconv_Icc (F^[n₀] A) ⟨horb_Ici n₀, hn₀.le⟩
    exact (tendsto_add_atTop_iff_nat n₀).mp hshift

/-! ### `τ = 0` Upper Bound and Continuity of `syncAFP` at `τ = 0` -/

private theorem tanh_eq_div_exp (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp x - Real.exp (-x) = Real.exp x * (1 - Real.exp (-2 * x)) := by
    linarith [mul_sub (Real.exp x) 1 (Real.exp (-2 * x))]
  have h2 : Real.exp x + Real.exp (-x) = Real.exp x * (1 + Real.exp (-2 * x)) := by
    linarith [mul_add (Real.exp x) 1 (Real.exp (-2 * x))]
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), h1, h2,
    mul_div_mul_left _ _ (Real.exp_pos x).ne']

private theorem tanh_lt_self {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  rw [tanh_eq_div_exp, div_lt_iff₀ (by positivity)]
  linarith [one_sub_lt_one_add_mul_exp_neg_two hx]

/-- Exact sign relation between `F₁(R / (2β - ν)) - R / (2β - ν)` at `τ = 0` and
`tanh(x) - x` with `x = β² R / (2β - ν)`. -/
theorem syncReturnMap_zero_half_sub_eq {R β ν : ℝ} (hβ : β ≠ 0) (h2 : 2 * β - ν ≠ 0) :
    let x : ℝ := β ^ 2 * R / (2 * β - ν)
    syncReturnMap R β ν 0 (R / (2 * β - ν)) - R / (2 * β - ν) =
      ((1 + Real.exp (-2 * x)) / β ^ 2) * (Real.tanh x - x) := by
  intro x
  let d : ℝ := 2 * β - ν
  have hd : d ≠ 0 := h2
  have hpos_den : 1 + Real.exp (-2 * x) ≠ 0 := by positivity
  rw [tanh_eq_div_exp, syncReturnMap_def, syncR_zero, syncNu_zero]
  have hx_eq : x = β ^ 2 * R / d := rfl
  have hR_eq : R / (2 * β - ν) = R / d := rfl
  have harg : -β * (R + ν * (R / (2 * β - ν))) = -2 * x := by
    have hsum : R + ν * (R / d) = (R * d + ν * R) / d := by field_simp [hd]
    have hnum : R * d + ν * R = 2 * β * R := by dsimp [d]; ring
    rw [hR_eq, hsum, hnum, hx_eq]; ring
  have hcoef : R / (2 * β - ν) * (1 - ν / β) - R / β - 1 / β ^ 2 = -(1 + x) / β ^ 2 := by
    have h1 : R / d * (1 - ν / β) - R / β = (R * (β - ν) - R * d) / (β * d) := by
      field_simp [hβ, hd]
    have h2' : R * (β - ν) - R * d = -(β * R) := by dsimp [d]; ring
    rw [hR_eq, h1, h2', hx_eq]; field_simp [hβ, hd]; ring
  rw [harg, hcoef]
  have hrhs : ((1 + Real.exp (-2 * x)) / β ^ 2) *
      ((1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) - x) =
      ((1 - x) - (1 + x) * Real.exp (-2 * x)) / β ^ 2 := by
    field_simp [hβ, hpos_den]; ring
  have hlhs : 1 / β ^ 2 + -(1 + x) / β ^ 2 * Real.exp (-2 * x) - R / (2 * β - ν) =
      ((1 - x) - (1 + x) * Real.exp (-2 * x)) / β ^ 2 := by
    have hsub : x / β ^ 2 - R / d = 0 := by rw [hx_eq]; field_simp [hβ, hd]; ring
    rw [hR_eq]
    linarith [show 1 / β ^ 2 + -(1 + x) / β ^ 2 * Real.exp (-2 * x) - R / d =
      ((1 - x) - (1 + x) * Real.exp (-2 * x)) / β ^ 2 + (x / β ^ 2 - R / d) by ring]
  rw [hlhs, hrhs]

theorem syncReturnMap_zero_half_lt {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν)
    (hνβ : ν < β) :
    syncReturnMap R β ν 0 (R / (2 * β - ν)) < R / (2 * β - ν) := by
  have h2 : 0 < 2 * β - ν := by linarith
  rw [← sub_neg, syncReturnMap_zero_half_sub_eq hβ.ne' h2.ne']
  exact mul_neg_of_pos_of_neg (div_pos (by positivity) (sq_pos_of_pos hβ))
    (sub_neg.mpr (tanh_lt_self (div_pos (mul_pos (sq_pos_of_pos hβ) hR) h2)))

/-- At `τ = 0`, the synchronized fixed point satisfies `A_FP < R / (2β - ν)` for all
`R, β > 0` and `0 < ν < β`. -/
theorem syncAFP_zero_lt_half {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν)
    (hνβ : ν < β) :
    syncAFP R β ν 0 < R / (2 * β - ν) := by
  have hcond : condSync R β ν 0 := (condSync_zero R β ν).mpr ⟨hR, hνβ⟩
  let Ahalf : ℝ := R / (2 * β - ν)
  have hg_0 : 0 < syncReturnMap R β ν 0 0 - 0 := by
    have hlt := syncA0_lt_syncReturnMap_syncA0 (R := R) (ν := ν) hβ le_rfl hR
    simpa [syncA0_zero] using hlt
  have hmem : (0 : ℝ) ∈ Icc (syncReturnMap R β ν 0 Ahalf - Ahalf)
      (syncReturnMap R β ν 0 0 - 0) :=
    ⟨(sub_neg.mpr (syncReturnMap_zero_half_lt hR hβ hν hνβ)).le, hg_0.le⟩
  obtain ⟨A', hA'_mem, hA'_zero⟩ := intermediate_value_Icc' (div_pos hR (by linarith)).le
    ((continuous_syncReturnMap R β ν 0).sub continuous_id).continuousOn hmem
  have hA'_eq : A' = syncAFP R β ν 0 :=
    (syncAFP_eq_iff hβ hν le_rfl hR hcond).mpr
      ⟨by simpa [syncA0_zero] using hA'_mem.1, sub_eq_zero.mp hA'_zero⟩
  have hA'_ne : A' ≠ Ahalf := fun heq ↦ by
    have hlt := syncReturnMap_zero_half_lt hR hβ hν hνβ
    rw [heq] at hA'_zero
    linarith [show syncReturnMap R β ν 0 Ahalf - Ahalf = 0 from hA'_zero]
  exact hA'_eq ▸ lt_of_le_of_ne hA'_mem.2 hA'_ne

/-- Continuity of `τ ↦ syncAFP R β ν τ` at `τ = 0` when `0 < R`, `0 < β`, and `0 < ν < β`. -/
theorem continuousAt_syncAFP_zero {R β ν : ℝ} (hR : 0 < R) (hβ : 0 < β) (hν : 0 < ν)
    (hνβ : ν < β) :
    ContinuousAt (fun τ ↦ syncAFP R β ν τ) 0 := by
  have hcond0 : condSync R β ν 0 := (condSync_zero R β ν).mpr ⟨hR, hνβ⟩
  let A0star : ℝ := syncAFP R β ν 0
  have hA0star_pos : 0 < A0star := syncAFP_pos hβ hν le_rfl hR hcond0
  have hA0star_lt : A0star < R / (β - ν) := by
    simpa [syncATau_zero] using (syncAFP_mem_Ioo hβ hν le_rfl hR hcond0).2
  have hcont_syncR : Continuous (fun τ ↦ syncR R β ν τ) := by
    rw [funext fun τ ↦ syncR_def R β ν τ]
    exact continuous_const.add ((continuous_const.mul
      ((continuous_const.add (continuous_const.mul continuous_id)).sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).div_const _)
  have hcont_syncNu : Continuous (fun τ ↦ syncNu β ν τ) := by
    rw [funext fun τ ↦ syncNu_def β ν τ]
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hcont_syncA0 : Continuous (fun τ ↦ syncA0 β τ) := by
    rw [funext fun τ ↦ syncA0_def β τ]
    exact (continuous_const.sub ((continuous_const.add (continuous_const.mul continuous_id)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).div_const _
  have hcont_syncATau : ContinuousAt (fun τ ↦ syncATau R β ν τ) 0 := by
    rw [show (fun τ ↦ syncATau R β ν τ) = fun τ ↦ syncR R β ν τ / (β - syncNu β ν τ) from
      funext fun τ ↦ syncATau_def R β ν τ]
    exact hcont_syncR.continuousAt.div (continuous_const.sub hcont_syncNu).continuousAt
      (by simpa [syncNu_zero] using (sub_pos.mpr hνβ).ne')
  have hcont_F_param : ∀ A : ℝ, Continuous (fun τ ↦ syncReturnMap R β ν τ A) := fun A ↦ by
    rw [funext fun τ ↦ syncReturnMap_def R β ν τ A]
    exact continuous_const.add (Continuous.mul
      (((continuous_const.mul (continuous_const.sub (hcont_syncNu.div_const β))).sub
        (hcont_syncR.div_const β)).sub continuous_const)
      (Real.continuous_exp.comp
        (continuous_const.mul (hcont_syncR.add (hcont_syncNu.mul continuous_const)))))
  have hcont_FA0 : Continuous (fun τ ↦ syncReturnMap R β ν τ (syncA0 β τ)) := by
    rw [show (fun τ ↦ syncReturnMap R β ν τ (syncA0 β τ)) = fun τ ↦ 1 / β ^ 2 +
        (syncA0 β τ * (1 - syncNu β ν τ / β) - syncR R β ν τ / β - 1 / β ^ 2) *
          Real.exp (-β * (syncR R β ν τ + syncNu β ν τ * syncA0 β τ)) from
      funext fun τ ↦ syncReturnMap_def R β ν τ (syncA0 β τ)]
    exact continuous_const.add (Continuous.mul
      (((hcont_syncA0.mul (continuous_const.sub (hcont_syncNu.div_const β))).sub
        (hcont_syncR.div_const β)).sub continuous_const)
      (Real.continuous_exp.comp
        (continuous_const.mul (hcont_syncR.add (hcont_syncNu.mul hcont_syncA0)))))
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ : ℝ := min (ε / 2) (min A0star (R / (β - ν) - A0star) / 2)
  have hδ_pos : 0 < δ := by positivity
  let a : ℝ := A0star - δ
  let b : ℝ := A0star + δ
  have ha_pos : 0 < a := by
    have : δ ≤ A0star / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right
      (min_le_left _ _) (by norm_num))
    dsimp [a]; linarith
  have hb_lt : b < R / (β - ν) := by
    have : δ ≤ (R / (β - ν) - A0star) / 2 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    dsimp [b]; linarith
  have hF0_cont : Continuous (fun A ↦ syncReturnMap R β ν 0 A - A) :=
    (continuous_syncReturnMap R β ν 0).sub continuous_id
  have h0_lt : (0 : ℝ) < syncReturnMap R β ν 0 0 := by
    simpa [syncA0_zero] using syncA0_lt_syncReturnMap_syncA0 (R := R) (ν := ν) hβ le_rfl hR
  have hmax_lt : syncReturnMap R β ν 0 (R / (β - ν)) < R / (β - ν) := by
    simpa [syncATau_zero] using syncReturnMap_syncATau_lt hβ hcond0
  have ha_gt0 : a < syncReturnMap R β ν 0 a := by
    by_contra hle; push Not at hle
    have hmem : (0 : ℝ) ∈ Icc (syncReturnMap R β ν 0 a - a) (syncReturnMap R β ν 0 0 - 0) :=
      ⟨by linarith, by linarith [h0_lt]⟩
    obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc' ha_pos.le hF0_cont.continuousOn hmem
    have hr_eq : r = A0star := (syncAFP_eq_iff hβ hν le_rfl hR hcond0).mpr
      ⟨by simpa [syncA0_zero] using hr_mem.1, sub_eq_zero.mp hr_zero⟩
    dsimp [a] at hr_mem; linarith [hr_mem.2]
  have hb_lt0 : syncReturnMap R β ν 0 b < b := by
    by_contra hle; push Not at hle
    have hmem : (0 : ℝ) ∈ Icc (syncReturnMap R β ν 0 (R / (β - ν)) - R / (β - ν))
        (syncReturnMap R β ν 0 b - b) := ⟨by linarith [hmax_lt], by linarith⟩
    obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc' hb_lt.le hF0_cont.continuousOn hmem
    have hr_eq : r = A0star := (syncAFP_eq_iff hβ hν le_rfl hR hcond0).mpr
      ⟨by simpa [syncA0_zero] using ha_pos.le.trans (by dsimp [a, b] at *; linarith [hr_mem.1]),
        sub_eq_zero.mp hr_zero⟩
    dsimp [b] at hr_mem; linarith [hr_mem.1]
  have h0_inv : syncA0 β 0 < 1 / β ^ 2 := by rw [syncA0_zero]; positivity
  have h0_FA0 : 0 < (fun τ ↦ syncReturnMap R β ν τ (syncA0 β τ) - syncA0 β τ) 0 := by
    simpa [syncA0_zero] using h0_lt
  have hev_all : ∀ᶠ τ in 𝓝 (0 : ℝ), |syncAFP R β ν τ - A0star| < ε := by
    filter_upwards
      [hcont_syncR.continuousAt.eventually (lt_mem_nhds (by simpa [syncR_zero] using hR)),
       hcont_syncNu.continuousAt.eventually (gt_mem_nhds (by simpa [syncNu_zero] using hνβ)),
       hcont_syncA0.continuousAt.eventually (gt_mem_nhds (by simpa [syncA0_zero] using ha_pos)),
       hcont_syncA0.continuousAt.eventually (gt_mem_nhds h0_inv),
       hcont_syncATau.eventually (lt_mem_nhds (by simpa [syncATau_zero] using hb_lt)),
       (hcont_FA0.sub hcont_syncA0).continuousAt.eventually (lt_mem_nhds h0_FA0),
       (hcont_F_param a).continuousAt.eventually (lt_mem_nhds ha_gt0),
       (hcont_F_param b).continuousAt.eventually (gt_mem_nhds hb_lt0)]
      with τ hRτ hNuτ hA0a hA0inv hbATau hFA0 hFa hFb
    have ha_le_b : a ≤ b := by dsimp [a, b]; linarith
    have hFA0' : syncA0 β τ < syncReturnMap R β ν τ (syncA0 β τ) := sub_pos.mp hFA0
    have huniq := existsUnique_syncAFP_of_bounds hβ hν ⟨hRτ, hNuτ⟩
      (hA0a.trans (ha_le_b.trans_lt hbATau)) hA0inv hFA0'
    have hmem : (0 : ℝ) ∈ Icc (syncReturnMap R β ν τ b - b) (syncReturnMap R β ν τ a - a) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨Aτ, hAτ_mem, hAτ_zero⟩ := intermediate_value_Icc' ha_le_b
      ((continuous_syncReturnMap R β ν τ).sub continuous_id).continuousOn hmem
    have hFP_τ : syncAFP R β ν τ = Aτ :=
      huniq.unique (Classical.epsilon_spec huniq.exists)
        ⟨hA0a.le.trans hAτ_mem.1, sub_eq_zero.mp hAτ_zero⟩
    rw [hFP_τ, abs_lt]
    have hδ_lt : δ < ε := by have : δ ≤ ε / 2 := min_le_left _ _; linarith
    dsimp [a, b] at hAτ_mem
    exact ⟨by linarith [hAτ_mem.1], by linarith [hAτ_mem.2]⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hev_all
  exact ⟨r, hr_pos, fun {τ} hτ ↦ hr_ball hτ⟩

end Papers.arxiv_2405_07752
