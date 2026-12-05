module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Kwang Hak Kim, Mamadou Diagne, and Miroslav Krstić,
"Robust Control Barrier Function Design for High Relative Degree Systems:
Application to Unknown Moving Obstacle Collision Avoidance", arXiv:2412.03678
(2024-12-04), https://arxiv.org/abs/2412.03678. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_03678.SafetyTheorem
public import Papers.arxiv_2412_03678.UnicycleKinematics

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Simplified Bicycle Collision Avoidance and Simulation Verification (`arXiv:2412.03678`)

Formalization of the safety filter design, closed-loop collision avoidance theorems, and moving
obstacle simulation setup in Section 6.2 and Section 6.3 (`\label{application}`, lines 403–466) of
Kwang Hak Kim, Mamadou Diagne, and Miroslav Krstić, *Robust Control Barrier Function Design for
High Relative Degree Systems: Application to Unknown Moving Obstacle Collision Avoidance*
(`arXiv:2412.03678`), together with a concrete global inhabited trajectory witness on
`ODE.BicycleState`.

## Main declarations

* **Backstepping chain & initial gain bridges**: `ODE.bicycleGainSeq`, `ODE.bicycleEpsSeq`,
  `ODE.robustBackstepChain_bicycle_one`, `ODE.isRobustInitialGain_bicycle_iff`.
* **Collision avoidance theorems**: `ODE.bicycle_collision_avoidance`,
  `ODE.bicycle_collision_avoidance_of_nondegenerate`,
  `ODE.bicycle_collision_avoidance_of_isGlobalODESolutionIci`.
* **Simulation setup & verification**: `ODE.simInit`, `ODE.simNominalCtrl`,
  `ODE.simObstacleTheta`, `ODE.simObstacleTheta_zero`, `ODE.hasDerivAt_simObstacleTheta`,
  `ODE.simObstacleDist`, `ODE.norm_simObstacleDist`, `ODE.bicycleH1_simInit`,
  `ODE.isRobustInitialGain_simInit`, `ODE.bicycleH2_simInit_pos`,
  `ODE.lieDerivMap_bicycleG_bicycleH2_simInit_ne_zero`, `ODE.bicycle_sim_collision_avoidance`.
* **Concrete global trajectory witness**: `ODE.exists_bicycle_collision_avoidance_witness`.

## Source correspondence

* Specification file: `root.tex` (`arXiv:2412.03678`),
  Section 6.2 and Section 6.3 (`\label{application}`, lines 403–466).
* Backstepping target barrier `h₂` and initial gain condition (lines 418–430):
  `ODE.bicycleGainSeq`, `ODE.bicycleEpsSeq`, `ODE.robustBackstepChain_bicycle_one`,
  `ODE.isRobustInitialGain_bicycle_iff`.
* Closed-loop sRCBF-QP safety guarantee (`\eqref{qp_uni}`, lines 430–443):
  `ODE.bicycle_collision_avoidance`, `ODE.bicycle_collision_avoidance_of_nondegenerate`,
  `ODE.bicycle_collision_avoidance_of_isGlobalODESolutionIci`.
* Moving obstacle simulation configuration (lines 452–466): `ODE.simInit`,
  `ODE.simNominalCtrl`, `ODE.simObstacleTheta`, `ODE.simObstacleDist`,
  `ODE.norm_simObstacleDist`, `ODE.bicycleH1_simInit`, `ODE.isRobustInitialGain_simInit`,
  `ODE.bicycleH2_simInit_pos`, `ODE.lieDerivMap_bicycleG_bicycleH2_simInit_ne_zero`,
  `ODE.bicycle_sim_collision_avoidance`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology ODE
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_03678

/-! ## 1. Backstepping Chain and Initial Gain Bridges -/

section ChainAndGain

/-- Two-stage gain sequence `k ↦ if k = 0 then c₁ else c₂` for the 6-state bicycle sRCBF
backstepping chain. -/
def bicycleGainSeq (c₁ c₂ : ℝ) : ℕ → ℝ := fun
  | 0 => c₁
  | _ => c₂

theorem bicycleGainSeq_def (c₁ c₂ : ℝ) :
    bicycleGainSeq c₁ c₂ = fun
      | 0 => c₁
      | _ => c₂ := rfl

@[simp, grind =] theorem bicycleGainSeq_zero (c₁ c₂ : ℝ) :
    bicycleGainSeq c₁ c₂ 0 = c₁ := rfl

@[simp, grind =] theorem bicycleGainSeq_succ (c₁ c₂ : ℝ) (k : ℕ) :
    bicycleGainSeq c₁ c₂ (k + 1) = c₂ := rfl

/-- Two-stage disturbance regularization sequence `k ↦ if k = 0 then ε₁ else ε₂` for the 6-state
bicycle sRCBF backstepping chain. -/
def bicycleEpsSeq (ε₁ ε₂ : ℝ) : ℕ → ℝ := fun
  | 0 => ε₁
  | _ => ε₂

theorem bicycleEpsSeq_def (ε₁ ε₂ : ℝ) :
    bicycleEpsSeq ε₁ ε₂ = fun
      | 0 => ε₁
      | _ => ε₂ := rfl

@[simp, grind =] theorem bicycleEpsSeq_zero (ε₁ ε₂ : ℝ) :
    bicycleEpsSeq ε₁ ε₂ 0 = ε₁ := rfl

@[simp, grind =] theorem bicycleEpsSeq_succ (ε₁ ε₂ : ℝ) (k : ℕ) :
    bicycleEpsSeq ε₁ ε₂ (k + 1) = ε₂ := rfl

/-- The first backstepping barrier in `ODE.robustBackstepChain` for the 6-state simplified
bicycle model equals `ODE.bicycleH2 r M c₁ ε₁`. -/
theorem robustBackstepChain_bicycle_one (r M c₁ c₂ ε₁ ε₂ : ℝ) :
    robustBackstepChain bicycleF bicycleP M (bicycleGainSeq c₁ c₂) (bicycleEpsSeq ε₁ ε₂)
        (bicycleH1 r) 1 =
      bicycleH2 r M c₁ ε₁ := by
  ext z
  rw [robustBackstepChain_succ, robustBackstepChain_zero, robustBackstepStep_apply,
    bicycleGainSeq_zero, bicycleEpsSeq_zero, bicycleH2_eq]

/-- Characterization of `ODE.IsRobustInitialGain` of order `2` for the 6-state simplified bicycle
model: `0 < h₁(z₀)` and `max 0 ((-L_f h₁(z₀) + M δ₁(z₀)) / h₁(z₀)) < c₁`. -/
theorem isRobustInitialGain_bicycle_iff (r M c₁ c₂ ε₁ ε₂ : ℝ) (z₀ : BicycleState) :
    IsRobustInitialGain bicycleF bicycleP M (bicycleGainSeq c₁ c₂) (bicycleEpsSeq ε₁ ε₂)
        (bicycleH1 r) 2 z₀ ↔
      0 < bicycleH1 r z₀ ∧
        max 0 ((-lieDeriv bicycleF (bicycleH1 r) z₀ + M * bicycleDelta1 ε₁ z₀) /
          bicycleH1 r z₀) < c₁ := by
  rw [isRobustInitialGain_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    have h0 := h 0 (by omega)
    simpa only [robustBackstepChain_zero, bicycleEpsSeq_zero, bicycleGainSeq_zero,
      smoothRegNorm_bicycleP_bicycleH1] using h0
  · intro h k hk
    obtain rfl : k = 0 := by omega
    simpa only [robustBackstepChain_zero, bicycleEpsSeq_zero, bicycleGainSeq_zero,
      smoothRegNorm_bicycleP_bicycleH1] using h

end ChainAndGain

/-! ## 2. Collision Avoidance Theorems for the 6-State Simplified Bicycle -/

section CollisionAvoidance

private lemma bicycle_chain_regularity (r : ℝ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    (∀ j < (2 : ℕ), 0 < bicycleEpsSeq ε₁ ε₂ j) ∧
      ContDiff ℝ 2 (bicycleH1 r) ∧
      ContDiff ℝ (2 - 1) bicycleF ∧
      ContDiff ℝ (2 - 1) bicycleP := by
  refine ⟨fun j hj ↦ ?_, (contDiff_bicycleH1 r).of_le le_top, contDiff_bicycleF.of_le le_top,
    contDiff_bicycleP.of_le le_top⟩
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · simpa only [bicycleEpsSeq_zero] using hε₁
  · simpa only [bicycleEpsSeq_succ] using hε₂

private lemma bicycle_lieDerivMap_zero (r M c₁ c₂ ε₁ ε₂ : ℝ) (z : ℝ → BicycleState) (t₀ : ℝ) :
    ∀ k < 2 - 1, ∀ t ∈ Ici t₀,
      lieDerivMap bicycleG
        (robustBackstepChain bicycleF bicycleP M (bicycleGainSeq c₁ c₂) (bicycleEpsSeq ε₁ ε₂)
          (bicycleH1 r) k)
        (z t) = 0 := by
  intro k hk t _
  obtain rfl : k = 0 := by omega
  rw [robustBackstepChain_zero]
  exact lieDerivMap_bicycleG_bicycleH1 r (z t)

/-- **Simplified bicycle collision avoidance under explicit control authority**: along any
closed-loop trajectory `z` on `[t₀, ∞)` driven by `ODE.sRCBFControlLaw` for `ODE.bicycleH2`
with `0 ≤ M`, `0 < ε₁`, `0 < ε₂`, `‖d t‖ ≤ M`, initial gain condition `ODE.IsRobustInitialGain`,
and `L_g h₂(z t) ≠ 0` on `[t₀, ∞)`, both `ODE.bicycleH1` and `ODE.bicycleH2` satisfy exponential
lower bounds and remain strictly positive, ensuring
`r ^ 2 ≤ (z t 0 - z t 4) ^ 2 + (z t 1 - z t 5) ^ 2` for all `t ≥ t₀`. -/
theorem bicycle_collision_avoidance
    {r M c₁ c₂ ε₁ ε₂ t₀ : ℝ} {z₀ : BicycleState}
    {u₀ : ℝ → PlanarCtrl} {d : ℝ → PlanarDist} {z : ℝ → BicycleState}
    (hM : 0 ≤ M) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hinit : IsRobustInitialGain bicycleF bicycleP M (bicycleGainSeq c₁ c₂)
      (bicycleEpsSeq ε₁ ε₂) (bicycleH1 r) 2 z₀)
    (hz₀ : z t₀ = z₀)
    (hz : ∀ t ∈ Ici t₀,
      HasDerivWithinAt z
        (disturbedControlAffineRHS bicycleF bicycleG bicycleP
          (sRCBFControlLaw bicycleF bicycleG bicycleP M c₂ ε₂ (bicycleH2 r M c₁ ε₁) (z t) (u₀ t))
          (d t) (z t))
        (Ici t₀) t)
    (hd : ∀ t ∈ Ici t₀, ‖d t‖ ≤ M)
    (hg_ne : ∀ t ∈ Ici t₀, lieDerivMap bicycleG (bicycleH2 r M c₁ ε₁) (z t) ≠ 0) :
    (∀ t ∈ Ici t₀,
      bicycleH1 r z₀ * Real.exp (-c₁ * (t - t₀)) ≤ bicycleH1 r (z t) ∧
        0 < bicycleH1 r (z t) ∧
        bicycleH2 r M c₁ ε₁ z₀ * Real.exp (-c₂ * (t - t₀)) ≤ bicycleH2 r M c₁ ε₁ (z t) ∧
        0 < bicycleH2 r M c₁ ε₁ (z t)) ∧
    (∀ t ∈ Ici t₀, r ^ 2 ≤ (z t 0 - z t 4) ^ 2 + (z t 1 - z t 5) ^ 2) := by
  obtain ⟨hε, hh₁, hf, hp⟩ := bicycle_chain_regularity r hε₁ hε₂
  have hz' : ∀ t ∈ Ici t₀,
      HasDerivWithinAt z
        (disturbedControlAffineRHS bicycleF bicycleG bicycleP
          (sRCBFControlLaw bicycleF bicycleG bicycleP M
            (bicycleGainSeq c₁ c₂ (2 - 1)) (bicycleEpsSeq ε₁ ε₂ (2 - 1))
            (robustBackstepChain bicycleF bicycleP M (bicycleGainSeq c₁ c₂) (bicycleEpsSeq ε₁ ε₂)
              (bicycleH1 r) (2 - 1))
            (z t) (u₀ t))
          (d t) (z t))
        (Ici t₀) t := fun t ht ↦ by
    simpa only [Nat.reduceSub, bicycleGainSeq_succ, bicycleEpsSeq_succ,
      robustBackstepChain_bicycle_one] using hz t ht
  have hg_ne' : ∀ t ∈ Ici t₀,
      lieDerivMap bicycleG
        (robustBackstepChain bicycleF bicycleP M (bicycleGainSeq c₁ c₂) (bicycleEpsSeq ε₁ ε₂)
          (bicycleH1 r) (2 - 1))
        (z t) ≠ 0 := fun t ht ↦ by
    simpa only [Nat.reduceSub, robustBackstepChain_bicycle_one] using hg_ne t ht
  obtain ⟨hchain, hsafe⟩ := srcbf_backstepping_safety (n := 2) (by omega) hM hε hh₁ hf hp
    hinit hz₀ hz' hd (bicycle_lieDerivMap_zero r M c₁ c₂ ε₁ ε₂ z t₀) hg_ne'
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h0 := hchain 0 (by omega) t ht
    have h1 := hchain 1 (by omega) t ht
    rw [robustBackstepChain_zero, bicycleGainSeq_zero] at h0
    rw [robustBackstepChain_bicycle_one, bicycleGainSeq_succ] at h1
    exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  · have hs := hsafe t ht
    rw [bicycleH1_apply] at hs
    linarith

/-- **Simplified bicycle collision avoidance from geometric and kinematic non-degeneracy**:
replaces `L_g h₂(z t) ≠ 0` with nonzero safety radius `r ≠ 0` and the kinematic non-singularity
condition `z t 2 ≠ 0 ∨ (z t 0 - z t 4) cos(z t 3) + (z t 1 - z t 5) sin(z t 3) ≠ 0` on
`[t₀, ∞)`. Proved via a first-exit `sInf` argument before invoking
`ODE.bicycle_collision_avoidance`. -/
theorem bicycle_collision_avoidance_of_nondegenerate
    {r M c₁ c₂ ε₁ ε₂ t₀ : ℝ} {z₀ : BicycleState}
    {u₀ : ℝ → PlanarCtrl} {d : ℝ → PlanarDist} {z : ℝ → BicycleState}
    (hr : r ≠ 0) (hM : 0 ≤ M) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hinit : IsRobustInitialGain bicycleF bicycleP M (bicycleGainSeq c₁ c₂)
      (bicycleEpsSeq ε₁ ε₂) (bicycleH1 r) 2 z₀)
    (hz₀ : z t₀ = z₀)
    (hz : ∀ t ∈ Ici t₀,
      HasDerivWithinAt z
        (disturbedControlAffineRHS bicycleF bicycleG bicycleP
          (sRCBFControlLaw bicycleF bicycleG bicycleP M c₂ ε₂ (bicycleH2 r M c₁ ε₁) (z t) (u₀ t))
          (d t) (z t))
        (Ici t₀) t)
    (hd : ∀ t ∈ Ici t₀, ‖d t‖ ≤ M)
    (hz_kin : ∀ t ∈ Ici t₀,
      z t 2 ≠ 0 ∨
        (z t 0 - z t 4) * Real.cos (z t 3) + (z t 1 - z t 5) * Real.sin (z t 3) ≠ 0) :
    (∀ t ∈ Ici t₀,
      bicycleH1 r z₀ * Real.exp (-c₁ * (t - t₀)) ≤ bicycleH1 r (z t) ∧
        0 < bicycleH1 r (z t) ∧
        bicycleH2 r M c₁ ε₁ z₀ * Real.exp (-c₂ * (t - t₀)) ≤ bicycleH2 r M c₁ ε₁ (z t) ∧
        0 < bicycleH2 r M c₁ ε₁ (z t)) ∧
    (∀ t ∈ Ici t₀, r ^ 2 ≤ (z t 0 - z t 4) ^ 2 + (z t 1 - z t 5) ^ 2) := by
  obtain ⟨hε, hh₁, hf, hp⟩ := bicycle_chain_regularity r hε₁ hε₂
  have hz' : ∀ t ∈ Ici t₀,
      HasDerivWithinAt z
        (disturbedControlAffineRHS bicycleF bicycleG bicycleP
          (sRCBFControlLaw bicycleF bicycleG bicycleP M
            (bicycleGainSeq c₁ c₂ (2 - 1)) (bicycleEpsSeq ε₁ ε₂ (2 - 1))
            (robustBackstepChain bicycleF bicycleP M (bicycleGainSeq c₁ c₂) (bicycleEpsSeq ε₁ ε₂)
              (bicycleH1 r) (2 - 1))
            (z t) (u₀ t))
          (d t) (z t))
        (Ici t₀) t := fun t ht ↦ by
    simpa only [Nat.reduceSub, bicycleGainSeq_succ, bicycleEpsSeq_succ,
      robustBackstepChain_bicycle_one] using hz t ht
  have hz_cont : ContinuousOn z (Ici t₀) := fun t ht ↦ (hz t ht).continuousWithinAt
  have hφ₁_cont : ContinuousOn (fun s ↦ bicycleH1 r (z s)) (Ici t₀) :=
    (contDiff_bicycleH1 r).continuous.comp_continuousOn hz_cont
  have hsafe : ∀ t ∈ Ici t₀, 0 ≤ bicycleH1 r (z t) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁, hlt⟩ := hnot
    let S : Set ℝ := {s ∈ Icc t₀ t₁ | bicycleH1 r (z s) ≤ 0}
    let T : ℝ := sInf S
    have hS_closed : IsClosed S :=
      (hφ₁_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_ne : S.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, hlt.le⟩
    have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
    have hT_mem : T ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀T : t₀ ≤ T := hT_mem.1.1
    have hTt₁ : T ≤ t₁ := hT_mem.1.2
    have hφ₁T : bicycleH1 r (z T) ≤ 0 := hT_mem.2
    have hg_ne_Ico : ∀ s ∈ Ico t₀ T, lieDerivMap bicycleG (bicycleH2 r M c₁ ε₁) (z s) ≠ 0 := by
      intro s hs
      have hpos : 0 < bicycleH1 r (z s) := by
        by_contra hle
        have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hTt₁⟩, not_lt.mp hle⟩
        exact hs.2.not_ge (csInf_le hS_bdd hsS)
      exact (lieDerivMap_bicycleG_bicycleH2_ne_zero_of_mem_safeSet hr M c₁ hε₁
        (mem_safeSet_iff.mpr hpos.le)).mpr (hz_kin s hs.1)
    let φ₂ : ℝ → ℝ := fun s ↦ bicycleH2 r M c₁ ε₁ (z s)
    have hφ₂_cont : ContinuousOn φ₂ (Icc t₀ T) :=
      (contDiff_bicycleH2 r M c₁ hε₁).continuous.comp_continuousOn
        (hz_cont.mono Icc_subset_Ici_self)
    have hφ₂_ineq : ∀ s ∈ Ico t₀ T,
        HasDerivWithinAt φ₂
            (lieDeriv
              (disturbedControlAffineRHS bicycleF bicycleG bicycleP
                (sRCBFControlLaw bicycleF bicycleG bicycleP M c₂ ε₂ (bicycleH2 r M c₁ ε₁)
                  (z s) (u₀ s))
                (d s))
              (bicycleH2 r M c₁ ε₁) (z s))
            (Ici s) s ∧
          -c₂ * φ₂ s ≤
            lieDeriv
              (disturbedControlAffineRHS bicycleF bicycleG bicycleP
                (sRCBFControlLaw bicycleF bicycleG bicycleP M c₂ ε₂ (bicycleH2 r M c₁ ε₁)
                  (z s) (u₀ s))
                (d s))
              (bicycleH2 r M c₁ ε₁) (z s) := by
      intro s hs
      have hlast := hasDerivWithinAt_robustBackstepChain_last (n := 2) (by omega) hM hε hh₁ hf hp
        hz' hs.1 (hd s hs.1) (by
          simpa only [Nat.reduceSub, robustBackstepChain_bicycle_one] using hg_ne_Ico s hs)
      simpa only [Nat.reduceSub, bicycleGainSeq_succ, bicycleEpsSeq_succ,
        robustBackstepChain_bicycle_one] using hlast
    have hφ₂_pos : ∀ s ∈ Ico t₀ T, 0 ≤ φ₂ s := by
      intro s hs
      have hlow := mul_exp_le_of_hasDerivWithinAt_ge_neg_mul_Icc hφ₂_cont
        (fun τ hτ ↦ (hφ₂_ineq τ hτ).1) (fun τ hτ ↦ (hφ₂_ineq τ hτ).2) (Ico_subset_Icc_self hs)
      have hinit₂ : 0 < φ₂ t₀ := by
        have hpos := hinit.pos_of_lt (k := 1) (by omega)
        rw [robustBackstepChain_bicycle_one] at hpos
        simpa only [φ₂, hz₀] using hpos
      exact (mul_pos hinit₂ (Real.exp_pos _)).le.trans hlow
    let φ₁ : ℝ → ℝ := fun s ↦ bicycleH1 r (z s)
    have hφ₁_Icc : ContinuousOn φ₁ (Icc t₀ T) := hφ₁_cont.mono Icc_subset_Ici_self
    have hφ₁_ineq : ∀ s ∈ Ico t₀ T,
        HasDerivWithinAt φ₁
            (lieDeriv bicycleF (bicycleH1 r) (z s) +
              lieDerivMap bicycleP (bicycleH1 r) (z s) (d s))
            (Ici s) s ∧
          -c₁ * φ₁ s ≤
            lieDeriv bicycleF (bicycleH1 r) (z s) +
              lieDerivMap bicycleP (bicycleH1 r) (z s) (d s) := by
      intro s hs
      have hstep := hasDerivWithinAt_robustBackstepChain_lt (c := bicycleGainSeq c₁ c₂)
        (ε := bicycleEpsSeq ε₁ ε₂) (n := 2) (k := 0) (by omega) hM
        (fun j hj ↦ hε j (by omega)) hh₁ hf hp hz' hs.1 (hd s hs.1)
        (by rw [robustBackstepChain_zero]; exact lieDerivMap_bicycleG_bicycleH1 r (z s))
      simp only [zero_add, robustBackstepChain_zero, bicycleGainSeq_zero,
        robustBackstepChain_bicycle_one] at hstep
      exact ⟨hstep.1, by linarith [hstep.2, hφ₂_pos s hs]⟩
    have hφ₁_low := mul_exp_le_of_hasDerivWithinAt_ge_neg_mul_Icc hφ₁_Icc
      (fun τ hτ ↦ (hφ₁_ineq τ hτ).1) (fun τ hτ ↦ (hφ₁_ineq τ hτ).2) ⟨ht₀T, le_rfl⟩
    have hinit₁ : 0 < φ₁ t₀ := by
      dsimp only [φ₁]
      rw [hz₀]
      exact hinit.1
    have hT_pos : 0 < φ₁ T := (mul_pos hinit₁ (Real.exp_pos _)).trans_le hφ₁_low
    exact (hT_pos.not_ge hφ₁T).elim
  have hg_ne : ∀ t ∈ Ici t₀, lieDerivMap bicycleG (bicycleH2 r M c₁ ε₁) (z t) ≠ 0 :=
    fun t ht ↦ (lieDerivMap_bicycleG_bicycleH2_ne_zero_of_mem_safeSet hr M c₁ hε₁
      (mem_safeSet_iff.mpr (hsafe t ht))).mpr (hz_kin t ht)
  exact bicycle_collision_avoidance hM hε₁ hε₂ hinit hz₀ hz hd hg_ne

/-- Global `[0, ∞)` specialization of `ODE.bicycle_collision_avoidance` for
`ODE.IsGlobalODESolutionIci`, proved via `ODE.srcbf_backstepping_of_isGlobalODESolutionIci`. -/
theorem bicycle_collision_avoidance_of_isGlobalODESolutionIci
    {r M c₁ c₂ ε₁ ε₂ : ℝ} {z₀ : BicycleState}
    {u₀ : ℝ → PlanarCtrl} {d : ℝ → PlanarDist} {z : ℝ → BicycleState}
    (hM : 0 ≤ M) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hinit : IsRobustInitialGain bicycleF bicycleP M (bicycleGainSeq c₁ c₂)
      (bicycleEpsSeq ε₁ ε₂) (bicycleH1 r) 2 z₀)
    (hz : IsGlobalODESolutionIci
      (fun t w ↦ disturbedControlAffineRHS bicycleF bicycleG bicycleP
        (sRCBFControlLaw bicycleF bicycleG bicycleP M c₂ ε₂ (bicycleH2 r M c₁ ε₁) w (u₀ t))
        (d t) w)
      z₀ z)
    (hd : ∀ t ∈ Ici (0 : ℝ), ‖d t‖ ≤ M)
    (hg_ne : ∀ t ∈ Ici (0 : ℝ), lieDerivMap bicycleG (bicycleH2 r M c₁ ε₁) (z t) ≠ 0) :
    (∀ t ∈ Ici (0 : ℝ),
      bicycleH1 r z₀ * Real.exp (-c₁ * t) ≤ bicycleH1 r (z t) ∧
        0 < bicycleH1 r (z t) ∧
        bicycleH2 r M c₁ ε₁ z₀ * Real.exp (-c₂ * t) ≤ bicycleH2 r M c₁ ε₁ (z t) ∧
        0 < bicycleH2 r M c₁ ε₁ (z t)) ∧
    (∀ t ∈ Ici (0 : ℝ), r ^ 2 ≤ (z t 0 - z t 4) ^ 2 + (z t 1 - z t 5) ^ 2) := by
  obtain ⟨hε, hh₁, hf, hp⟩ := bicycle_chain_regularity r hε₁ hε₂
  have hz' : IsGlobalODESolutionIci
      (fun t w ↦ disturbedControlAffineRHS bicycleF bicycleG bicycleP
        (sRCBFControlLaw bicycleF bicycleG bicycleP M
          (bicycleGainSeq c₁ c₂ (2 - 1)) (bicycleEpsSeq ε₁ ε₂ (2 - 1))
          (robustBackstepChain bicycleF bicycleP M (bicycleGainSeq c₁ c₂) (bicycleEpsSeq ε₁ ε₂)
            (bicycleH1 r) (2 - 1))
          w (u₀ t))
        (d t) w)
      z₀ z := by
    simpa only [Nat.reduceSub, bicycleGainSeq_succ, bicycleEpsSeq_succ,
      robustBackstepChain_bicycle_one] using hz
  have hg_ne' : ∀ t ∈ Ici (0 : ℝ),
      lieDerivMap bicycleG
        (robustBackstepChain bicycleF bicycleP M (bicycleGainSeq c₁ c₂) (bicycleEpsSeq ε₁ ε₂)
          (bicycleH1 r) (2 - 1))
        (z t) ≠ 0 := fun t ht ↦ by
    simpa only [Nat.reduceSub, robustBackstepChain_bicycle_one] using hg_ne t ht
  obtain ⟨hchain, hsafe⟩ := srcbf_backstepping_of_isGlobalODESolutionIci (n := 2) (by omega) hM hε
    hh₁ hf hp hinit hz' hd (bicycle_lieDerivMap_zero r M c₁ c₂ ε₁ ε₂ z 0) hg_ne'
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h0 := hchain 0 (by omega) t ht
    have h1 := hchain 1 (by omega) t ht
    rw [robustBackstepChain_zero, bicycleGainSeq_zero] at h0
    rw [robustBackstepChain_bicycle_one, bicycleGainSeq_succ] at h1
    exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  · have hs := hsafe t ht
    rw [bicycleH1_apply] at hs
    linarith

end CollisionAvoidance

/-! ## 3. Simulation Setup and Verification -/

section Simulation

/-- Initial state `[x(0), y(0), v(0), θ(0), x_d(0), y_d(0)] = [0, 0, 0, 0, 2, -3]` for the
moving-obstacle collision avoidance simulation. -/
def simInit : BicycleState := WithLp.toLp 2 ![0, 0, 0, 0, 2, -3]

theorem simInit_def : simInit = WithLp.toLp 2 ![0, 0, 0, 0, 2, -3] := rfl

@[simp, grind =] theorem simInit_apply (i : Fin 6) :
    simInit i = ![0, 0, 0, 0, 2, -3] i := rfl

/-- Nominal tracking controller `u₀(z) = [-(v - 1), -θ]` with gains `k₁ = k₂ = 1`. -/
def simNominalCtrl : BicycleState → PlanarCtrl :=
  fun z ↦ WithLp.toLp 2 ![-(z 2 - 1), -z 3]

theorem simNominalCtrl_def (z : BicycleState) :
    simNominalCtrl z = WithLp.toLp 2 ![-(z 2 - 1), -z 3] := rfl

@[simp, grind =] theorem simNominalCtrl_apply (z : BicycleState) :
    simNominalCtrl z = WithLp.toLp 2 ![-(z 2 - 1), -z 3] := rfl

/-- Moving-obstacle heading trajectory `θ_d(t) = π / 2 + sin(2 t)` with `θ_d(0) = π / 2` and
angular velocity `ω_d(t) = 2 cos(2 t)`. -/
def simObstacleTheta (t : ℝ) : ℝ := Real.pi / 2 + Real.sin (2 * t)

theorem simObstacleTheta_def (t : ℝ) :
    simObstacleTheta t = Real.pi / 2 + Real.sin (2 * t) := rfl

/-- Initial obstacle heading `θ_d(0) = π / 2`. -/
theorem simObstacleTheta_zero : simObstacleTheta 0 = Real.pi / 2 := by
  simp [simObstacleTheta_def]

/-- Time derivative `d/dt θ_d(t) = 2 cos(2 t)` of `ODE.simObstacleTheta`. -/
theorem hasDerivAt_simObstacleTheta (t : ℝ) :
    HasDerivAt simObstacleTheta (2 * Real.cos (2 * t)) t := by
  have h2t : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.pi / 2 + Real.sin (2 * s))
      (Real.cos (2 * t) * 2) t :=
    h2t.sin.const_add (Real.pi / 2)
  exact hsin.congr_deriv (by ring)

/-- Moving-obstacle velocity disturbance `d(t) = [cos(θ_d(t)), sin(θ_d(t))]` (`v_d = 1`). -/
def simObstacleDist (t : ℝ) : PlanarDist :=
  WithLp.toLp 2 ![Real.cos (simObstacleTheta t), Real.sin (simObstacleTheta t)]

theorem simObstacleDist_def (t : ℝ) :
    simObstacleDist t =
      WithLp.toLp 2 ![Real.cos (simObstacleTheta t), Real.sin (simObstacleTheta t)] := rfl

@[simp, grind =] theorem simObstacleDist_apply (t : ℝ) :
    simObstacleDist t =
      WithLp.toLp 2 ![Real.cos (simObstacleTheta t), Real.sin (simObstacleTheta t)] := rfl

/-- Exact Euclidean norm `‖d(t)‖ = 1` of the unit-speed obstacle velocity `ODE.simObstacleDist`. -/
theorem norm_simObstacleDist (t : ℝ) : ‖simObstacleDist t‖ = 1 := by
  have hsq : ‖simObstacleDist t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [simObstacleDist_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact Real.cos_sq_add_sin_sq (simObstacleTheta t)
  rw [← Real.sqrt_sq (norm_nonneg (simObstacleDist t)), hsq, Real.sqrt_one]

/-- Initial barrier value `h₁(simInit) = 9` for safety radius `r = 2`. -/
theorem bicycleH1_simInit : bicycleH1 2 simInit = 9 := by
  rw [bicycleH1_apply]
  simp only [simInit_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- The simulation parameters `r = 2, M = 1, c₁ = 3, c₂ = 1, ε₁ = ε₂ = 1 / 100` satisfy
`ODE.IsRobustInitialGain` at `ODE.simInit`. -/
theorem isRobustInitialGain_simInit :
    IsRobustInitialGain bicycleF bicycleP 1 (bicycleGainSeq 3 1)
      (bicycleEpsSeq (1 / 100) (1 / 100)) (bicycleH1 2) 2 simInit := by
  rw [isRobustInitialGain_bicycle_iff]
  refine ⟨by rw [bicycleH1_simInit]; norm_num, ?_⟩
  have hlie : lieDeriv bicycleF (bicycleH1 2) simInit = 0 := by
    rw [lieDeriv_bicycleF_bicycleH1]
    simp [simInit_apply]
  have hdelta : bicycleDelta1 (1 / 100) simInit < 8 := by
    rw [bicycleDelta1_apply]
    have hrad : (1 / 100 : ℝ) + 4 * (simInit 0 - simInit 4) ^ 2 +
        4 * (simInit 1 - simInit 5) ^ 2 < 8 ^ 2 := by
      simp only [simInit_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    exact (Real.sqrt_lt' (by norm_num)).mpr hrad
  rw [hlie, bicycleH1_simInit]
  exact max_lt (by norm_num) (by linarith)

/-- Strict positivity `0 < h₂(simInit)` of the simulation backstepping barrier. -/
theorem bicycleH2_simInit_pos : 0 < bicycleH2 2 1 3 (1 / 100) simInit := by
  have hpos := isRobustInitialGain_simInit.pos_of_lt (k := 1) (by omega)
  rwa [robustBackstepChain_bicycle_one] at hpos

/-- Non-vanishing control authority `L_g h₂(simInit) ≠ 0` at `ODE.simInit` via evaluation on
`e₀` (`L_g h₂(simInit) e₀ = -4`). -/
theorem lieDerivMap_bicycleG_bicycleH2_simInit_ne_zero :
    lieDerivMap bicycleG (bicycleH2 2 1 3 (1 / 100)) simInit ≠ 0 := by
  intro hzero
  have heval :
      lieDerivMap bicycleG (bicycleH2 2 1 3 (1 / 100)) simInit
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
        0 := by
    rw [hzero]
    rfl
  rw [lieDerivMap_bicycleG_bicycleH2_apply 2 1 3 (by norm_num) simInit] at heval
  simp only [simInit_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    PiLp.single_apply, Fin.reduceEq, ↓reduceIte, Real.cos_zero, Real.sin_zero] at heval
  norm_num at heval

/-- **Simulation collision avoidance theorem**: any closed-loop trajectory `z` on `[0, ∞)`
starting at `ODE.simInit` under `ODE.sRCBFControlLaw` with nominal control `ODE.simNominalCtrl`,
obstacle disturbance `ODE.simObstacleDist`, and simulation parameters `r = 2, M = 1, c₁ = 3,
c₂ = 1, ε₁ = ε₂ = 1 / 100`, and satisfying the kinematic non-singularity condition on `[0, ∞)`,
avoids collision with `4 ≤ (z t 0 - z t 4) ^ 2 + (z t 1 - z t 5) ^ 2` for all `t ≥ 0`. -/
theorem bicycle_sim_collision_avoidance
    {z : ℝ → BicycleState}
    (hz₀ : z 0 = simInit)
    (hz : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt z
        (disturbedControlAffineRHS bicycleF bicycleG bicycleP
          (sRCBFControlLaw bicycleF bicycleG bicycleP 1 1 (1 / 100)
            (bicycleH2 2 1 3 (1 / 100)) (z t) (simNominalCtrl (z t)))
          (simObstacleDist t) (z t))
        (Ici (0 : ℝ)) t)
    (hz_kin : ∀ t ∈ Ici (0 : ℝ),
      z t 2 ≠ 0 ∨
        (z t 0 - z t 4) * Real.cos (z t 3) + (z t 1 - z t 5) * Real.sin (z t 3) ≠ 0) :
    ∀ t ∈ Ici (0 : ℝ), 4 ≤ (z t 0 - z t 4) ^ 2 + (z t 1 - z t 5) ^ 2 := by
  have hs := bicycle_collision_avoidance_of_nondegenerate (r := 2) (M := 1) (c₁ := 3) (c₂ := 1)
    (ε₁ := 1 / 100) (ε₂ := 1 / 100) (t₀ := 0) (z₀ := simInit)
    (u₀ := fun t ↦ simNominalCtrl (z t)) (d := simObstacleDist) (z := z)
    (by norm_num) zero_le_one (by norm_num) (by norm_num) isRobustInitialGain_simInit hz₀ hz
    (fun t _ ↦ (norm_simObstacleDist t).le) hz_kin
  intro t ht
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hs.2 t ht

end Simulation

/-! ## 4. Concrete Global Inhabited Trajectory Witness on `ODE.BicycleState` -/

section Witness

private def witnessState (t : ℝ) : BicycleState :=
  WithLp.toLp 2 ![-t, 0, -1, 0, 10 + t, 0]

private lemma hasDerivAt_witnessState (t : ℝ) :
    HasDerivAt witnessState (WithLp.toLp 2 ![-1, 0, 0, 0, 1, 0]) t := by
  have heq : witnessState = fun s : ℝ ↦
      (-s) • EuclideanSpace.single (0 : Fin 6) (1 : ℝ) +
        (-1 : ℝ) • EuclideanSpace.single (2 : Fin 6) (1 : ℝ) +
        (10 + s) • EuclideanSpace.single (4 : Fin 6) (1 : ℝ) := by
    ext s i
    fin_cases i <;> simp [witnessState]
  have hd1 : HasDerivAt (fun s : ℝ ↦ -s) (-1 : ℝ) t :=
    (hasDerivAt_id t).neg
  have hd2 : HasDerivAt (fun s : ℝ ↦ 10 + s) (1 : ℝ) t :=
    (hasDerivAt_id t).const_add (10 : ℝ)
  have hd : HasDerivAt (fun s : ℝ ↦
      (-s) • EuclideanSpace.single (0 : Fin 6) (1 : ℝ) +
        (-1 : ℝ) • EuclideanSpace.single (2 : Fin 6) (1 : ℝ) +
        (10 + s) • EuclideanSpace.single (4 : Fin 6) (1 : ℝ))
      ((-1 : ℝ) • EuclideanSpace.single (0 : Fin 6) (1 : ℝ) +
        (1 : ℝ) • EuclideanSpace.single (4 : Fin 6) (1 : ℝ)) t :=
    ((hd1.smul_const _).add_const _).add (hd2.smul_const _)
  rw [heq]
  convert hd using 1
  ext i
  fin_cases i <;> simp

private lemma witness_delta1_bounds {t : ℝ} (ht : 0 ≤ t) :
    2 * (10 + 2 * t) < bicycleDelta1 (1 / 100) (witnessState t) ∧
      bicycleDelta1 (1 / 100) (witnessState t) ≤ 2 * (10 + 2 * t) + 1 := by
  rw [bicycleDelta1_apply]
  have hrad : (1 / 100 : ℝ) + 4 * (witnessState t 0 - witnessState t 4) ^ 2 +
      4 * (witnessState t 1 - witnessState t 5) ^ 2 =
      1 / 100 + 4 * (10 + 2 * t) ^ 2 := by
    simp only [witnessState, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  rw [hrad]
  refine ⟨?_, Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩⟩
  rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * (10 + 2 * t))]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

private lemma witness_etaTerm_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ etaTerm bicycleF bicycleG bicycleP 1 10 (1 / 100)
      (bicycleH2 2 1 3 (1 / 100)) (witnessState t) 0 := by
  let s : ℝ := 10 + 2 * t
  have hs_ge : 10 ≤ s := by dsimp only [s]; linarith
  have hδ := witness_delta1_bounds ht
  change 2 * s < bicycleDelta1 (1 / 100) (witnessState t) ∧
    bicycleDelta1 (1 / 100) (witnessState t) ≤ 2 * s + 1 at hδ
  have hδ_pos : 0 < bicycleDelta1 (1 / 100) (witnessState t) := by linarith [hδ.1]
  have h04 : witnessState t 0 - witnessState t 4 = -s := by
    simp only [witnessState, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val, s]
    ring
  have h15 : witnessState t 1 - witnessState t 5 = 0 := by
    simp [witnessState]
  have hv : witnessState t 2 = -1 := by simp [witnessState]
  have hθ : witnessState t 3 = 0 := by simp [witnessState]
  have hdiv_s : 4 / bicycleDelta1 (1 / 100) (witnessState t) * s ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ_pos]
    linarith [hδ.1]
  have hdiv_nn : 0 ≤ 4 / bicycleDelta1 (1 / 100) (witnessState t) * s := by positivity
  have hh₁_val : bicycleH1 2 (witnessState t) = s ^ 2 - 4 := by
    rw [bicycleH1_apply, h04, h15]
    ring
  have hh₂_ge : 3 * s ^ 2 - 13 ≤ bicycleH2 2 1 3 (1 / 100) (witnessState t) := by
    rw [bicycleH2_apply, hh₁_val, h04, h15, hv, hθ, Real.cos_zero, Real.sin_zero]
    linarith [hδ.2]
  have hlief₂_ge : 6 * s ≤ lieDeriv bicycleF (bicycleH2 2 1 3 (1 / 100)) (witnessState t) := by
    rw [lieDeriv_bicycleF_bicycleH2 2 1 3 (by norm_num), h04, h15, hv, hθ, Real.cos_zero,
      Real.sin_zero]
    have heq : 2 * 3 * (-s * (-1 * 1) + 0 * (-1 * 0)) + 2 * (-1 : ℝ) ^ 2 -
        4 * 1 / bicycleDelta1 (1 / 100) (witnessState t) * (-s * (-1 * 1) + 0 * (-1 * 0)) =
        6 * s + 2 - 4 / bicycleDelta1 (1 / 100) (witnessState t) * s := by ring
    rw [heq]
    linarith
  have hnorm_p2_le :
      ‖lieDerivMap bicycleP (bicycleH2 2 1 3 (1 / 100)) (witnessState t)‖ ≤ 6 * s + 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun w ↦ ?_
    rw [lieDerivMap_bicycleP_bicycleH2_apply 2 1 3 (by norm_num), h04, h15, hv, hθ,
      Real.cos_zero, Real.sin_zero]
    have heq :
        ((4 * 1 / bicycleDelta1 (1 / 100) (witnessState t) - 2 * 3) * -s - 2 * -1 * 1) * w 0 +
          ((4 * 1 / bicycleDelta1 (1 / 100) (witnessState t) - 2 * 3) * 0 - 2 * -1 * 0) * w 1 =
          (6 * s + 2 - 4 / bicycleDelta1 (1 / 100) (witnessState t) * s) * w 0 := by ring
    rw [heq, Real.norm_eq_abs, abs_mul]
    have hc_abs : |6 * s + 2 - 4 / bicycleDelta1 (1 / 100) (witnessState t) * s| ≤ 6 * s + 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hw0 : |w 0| ≤ ‖w‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w (0 : Fin 2)
    exact mul_le_mul hc_abs hw0 (abs_nonneg _) (by linarith)
  have hreg₂_le :
      smoothRegNorm bicycleP (bicycleH2 2 1 3 (1 / 100)) (1 / 100) (witnessState t) ≤
        6 * s + 3 := by
    rw [smoothRegNorm_apply, Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    have hsq : ‖lieDerivMap bicycleP (bicycleH2 2 1 3 (1 / 100)) (witnessState t)‖ ^ 2 ≤
        (6 * s + 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_p2_le 2
    nlinarith
  rw [etaTerm_apply, map_zero, add_zero, one_mul]
  nlinarith

/-- **Concrete global inhabited trajectory witness on `ODE.BicycleState`**: with
`r = 2, M = 1, c₁ = 3, c₂ = 10, ε₁ = ε₂ = 1 / 100`, initial state `z₀ = [0, 0, -1, 0, 10, 0]`,
nominal input `u₀ = 0`, constant disturbance `d _ = [1, 0]`, and closed-loop trajectory
`z t = [-t, 0, -1, 0, 10 + t, 0]`, every hypothesis of
`ODE.bicycle_collision_avoidance_of_nondegenerate` holds on `[0, ∞)` (with `0 ≤ ODE.etaTerm`
everywhere so `ODE.sRCBFControlLaw` coincides with `u₀`), yielding
`4 ≤ (z t 0 - z t 4) ^ 2 + (z t 1 - z t 5) ^ 2` and `0 < ODE.bicycleH1 2 (z t)` for all `t ≥ 0`. -/
theorem exists_bicycle_collision_avoidance_witness :
    ∃ (z₀ : BicycleState) (u₀ : ℝ → PlanarCtrl) (d : ℝ → PlanarDist) (z : ℝ → BicycleState),
      IsRobustInitialGain bicycleF bicycleP 1 (bicycleGainSeq 3 10)
        (bicycleEpsSeq (1 / 100) (1 / 100)) (bicycleH1 2) 2 z₀ ∧
      z 0 = z₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt z
          (disturbedControlAffineRHS bicycleF bicycleG bicycleP
            (sRCBFControlLaw bicycleF bicycleG bicycleP 1 10 (1 / 100)
              (bicycleH2 2 1 3 (1 / 100)) (z t) (u₀ t))
            (d t) (z t))
          (Ici (0 : ℝ)) t) ∧
      (∀ t ∈ Ici (0 : ℝ), ‖d t‖ ≤ 1) ∧
      (∀ t ∈ Ici (0 : ℝ),
        z t 2 ≠ 0 ∨
          (z t 0 - z t 4) * Real.cos (z t 3) + (z t 1 - z t 5) * Real.sin (z t 3) ≠ 0) ∧
      (∀ t ∈ Ici (0 : ℝ),
        4 ≤ (z t 0 - z t 4) ^ 2 + (z t 1 - z t 5) ^ 2 ∧ 0 < bicycleH1 2 (z t)) := by
  let z₀ : BicycleState := WithLp.toLp 2 ![0, 0, -1, 0, 10, 0]
  let u₀ : ℝ → PlanarCtrl := fun _ ↦ 0
  let d : ℝ → PlanarDist := fun _ ↦ WithLp.toLp 2 ![1, 0]
  have hz₀ : witnessState 0 = z₀ := by
    ext i
    fin_cases i <;> simp [witnessState, z₀]
  have hinit : IsRobustInitialGain bicycleF bicycleP 1 (bicycleGainSeq 3 10)
      (bicycleEpsSeq (1 / 100) (1 / 100)) (bicycleH1 2) 2 z₀ := by
    rw [isRobustInitialGain_bicycle_iff]
    have hh1 : bicycleH1 2 z₀ = 96 := by
      rw [bicycleH1_apply]
      simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hlie : lieDeriv bicycleF (bicycleH1 2) z₀ = 20 := by
      rw [lieDeriv_bicycleF_bicycleH1]
      simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.cos_zero, Real.sin_zero]
      norm_num
    have hδ : bicycleDelta1 (1 / 100) z₀ ≤ 21 := by
      have hb := (witness_delta1_bounds le_rfl).2
      rw [hz₀] at hb
      linarith
    refine ⟨by rw [hh1]; norm_num, ?_⟩
    rw [hh1, hlie]
    exact max_lt (by norm_num) (by linarith)
  have hz : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt witnessState
        (disturbedControlAffineRHS bicycleF bicycleG bicycleP
          (sRCBFControlLaw bicycleF bicycleG bicycleP 1 10 (1 / 100)
            (bicycleH2 2 1 3 (1 / 100)) (witnessState t) (u₀ t))
          (d t) (witnessState t))
        (Ici (0 : ℝ)) t := by
    intro t ht
    have hlaw : sRCBFControlLaw bicycleF bicycleG bicycleP 1 10 (1 / 100)
        (bicycleH2 2 1 3 (1 / 100)) (witnessState t) (u₀ t) = 0 :=
      sRCBFControlLaw_of_nonneg (witness_etaTerm_nonneg (mem_Ici.mp ht))
    have hrhs : disturbedControlAffineRHS bicycleF bicycleG bicycleP 0 (d t) (witnessState t) =
        WithLp.toLp 2 ![-1, 0, 0, 0, 1, 0] := by
      ext i
      fin_cases i <;>
        simp [disturbedControlAffineRHS_apply, bicycleF_apply, bicycleG_apply, bicycleP_apply,
          witnessState, d]
    rw [hlaw, hrhs]
    exact (hasDerivAt_witnessState t).hasDerivWithinAt
  have hd : ∀ t ∈ Ici (0 : ℝ), ‖d t‖ ≤ 1 := fun _ _ ↦ by
    have hsq : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num
    have hnorm : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
    exact hnorm.le
  have hz_kin : ∀ t ∈ Ici (0 : ℝ),
      witnessState t 2 ≠ 0 ∨
        (witnessState t 0 - witnessState t 4) * Real.cos (witnessState t 3) +
          (witnessState t 1 - witnessState t 5) * Real.sin (witnessState t 3) ≠ 0 :=
    fun t _ ↦ Or.inl (by simp [witnessState])
  have hs := bicycle_collision_avoidance_of_nondegenerate (r := 2) (M := 1) (c₁ := 3) (c₂ := 10)
    (ε₁ := 1 / 100) (ε₂ := 1 / 100) (t₀ := 0) (z₀ := z₀) (u₀ := u₀) (d := d)
    (z := witnessState) (by norm_num) zero_le_one (by norm_num) (by norm_num)
    hinit hz₀ hz hd hz_kin
  refine ⟨z₀, u₀, d, witnessState, hinit, hz₀, hz, hd, hz_kin, fun t ht ↦ ⟨?_, (hs.1 t ht).2.1⟩⟩
  simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hs.2 t ht

end Witness

end Papers.arxiv_2412_03678
