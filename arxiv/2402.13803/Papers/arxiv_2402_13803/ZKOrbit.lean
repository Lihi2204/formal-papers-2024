module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Collapse of inelastic hard spheres in dimension $d \geq 2$", arXiv:2402.13803,
   https://arxiv.org/abs/2402.13803, DOI: https://doi.org/10.1007/s00332-024-10082-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13803.NearlyLinearCollapse
public import Papers.arxiv_2402_13803.ZKStepInduction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Continuous-Time Zhou–Kadanoff Collapse Trajectories

Formalization of the continuous-time hard-sphere trajectory on $[0, \tau^*)$ from `ZKInitCond`,
Galilean translation covariance, and pre-collisional entry gluing `IsHardSphereFlowFrom` from
Section 4.3 (`main.tex:1259–1660`) of Théophile Dolmaire and
Juan J. L. Velázquez, *Collapse of inelastic hard spheres in dimension $d \geq 2$*
(`arXiv:2402.13803v1`), under standard Lean axioms.

## Main declarations

- Galilean shift & `toState` reconstruction: `shiftState`, `freeFlow_shiftState`,
  `eq_shiftState_toState_of_inContact`, `freeFlow_mem_phaseInterior_of_inContact_p01`,
  `freeFlow_preCollision_of_inContact_p01`, `freeFlow_mem_phaseInterior_of_inContact_p02`,
  `freeFlow_preCollision_of_inContact_p02`.
- Continuous collapse trajectory: `zkPairSeq`, `zkDt`, `zkTimeSeq`, `zkLimitTime`,
  `summable_zkDt`, `strictMono_zkTimeSeq`, `zkTimeSeq_lt_zkLimitTime`, `tendsto_zkTimeSeq`,
  `zkLimitTime_pos`, `zkCollStateSeq`, `ofState_zkCollStateSeq`, `inContact_zkCollStateSeq`,
  `zkTraj`, `zkTraj_eq_freeFlow`, `zkTraj_at_time`, `isHardSphereFlowOn_zkTraj`,
  `isInelasticCollapse_zkTraj`, `isNearlyLinearCollapse_zkTraj`,
  `abs_neg_inner_limit_zkTraj_sub_le`.
- Entry bridge: `gluedCollapseTraj`, `exists_isHardSphereFlowFrom_of_preCollision_zkInitCond`.

## Formalization Notes

Uses the repaired constants documented in `Papers.arxiv_2402_13803.ZKRecurrence`.
-/

public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace

/-! ### 1. Galilean shift covariance and `toState` reconstruction -/

section GalileanShift

variable {d : ℕ}

/-- Galilean position and velocity shift adding `x₀` to all positions and `v₀` to all
velocities of a `ThreeBodyState d`. -/
def shiftState (x₀ v₀ : EuclideanSpace ℝ (Fin d)) (z : ThreeBodyState d) : ThreeBodyState d where
  pos i := z.pos i + x₀
  vel i := z.vel i + v₀

theorem shiftState_def (x₀ v₀ : EuclideanSpace ℝ (Fin d)) (z : ThreeBodyState d) :
    shiftState x₀ v₀ z = ⟨fun i ↦ z.pos i + x₀, fun i ↦ z.vel i + v₀⟩ := by rfl
@[simp, grind =] theorem shiftState_pos (x₀ v₀ : EuclideanSpace ℝ (Fin d))
    (z : ThreeBodyState d) (i : Fin 3) : (shiftState x₀ v₀ z).pos i = z.pos i + x₀ := by rfl
@[simp, grind =] theorem shiftState_vel (x₀ v₀ : EuclideanSpace ℝ (Fin d))
    (z : ThreeBodyState d) (i : Fin 3) : (shiftState x₀ v₀ z).vel i = z.vel i + v₀ := by rfl
@[simp, grind =] theorem shiftState_zero (z : ThreeBodyState d) :
    shiftState (0 : EuclideanSpace ℝ (Fin d)) 0 z = z :=
  ThreeBodyState.ext (funext fun _ ↦ add_zero _) (funext fun _ ↦ add_zero _)
@[simp, grind =] theorem freeFlow_shiftState (s : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin d))
    (z : ThreeBodyState d) :
    freeFlow s (shiftState x₀ v₀ z) = shiftState (x₀ + s • v₀) v₀ (freeFlow s z) := by
  refine ThreeBodyState.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [freeFlow_pos, shiftState_pos, shiftState_vel]; module
  · simp
@[simp, grind =] theorem contactDir_shiftState (x₀ v₀ : EuclideanSpace ℝ (Fin d))
    (z : ThreeBodyState d) (i j : Fin 3) :
    contactDir (shiftState x₀ v₀ z).pos i j = contactDir z.pos i j := by simp [contactDir_def]
@[simp, grind =] theorem inContact_shiftState (x₀ v₀ : EuclideanSpace ℝ (Fin d))
    (z : ThreeBodyState d) (p : Pair) :
    inContact (shiftState x₀ v₀ z) p ↔ inContact z p := by simp [inContact_def]
@[simp, grind =] theorem otherPairsInterior_shiftState (x₀ v₀ : EuclideanSpace ℝ (Fin d))
    (z : ThreeBodyState d) (p : Pair) :
    otherPairsInterior (shiftState x₀ v₀ z) p ↔ otherPairsInterior z p := by
  simp [otherPairsInterior_def]
@[simp, grind =] theorem mem_phaseInterior_shiftState (x₀ v₀ : EuclideanSpace ℝ (Fin d))
    (z : ThreeBodyState d) :
    shiftState x₀ v₀ z ∈ phaseInterior d ↔ z ∈ phaseInterior d := by
  simp [mem_phaseInterior_iff]
@[simp, grind =] theorem normalVel_shiftState (x₀ v₀ : EuclideanSpace ℝ (Fin d))
    (z : ThreeBodyState d) (i j : Fin 3) :
    normalVel (shiftState x₀ v₀ z) i j = normalVel z i j := by simp [normalVel_def]
@[simp, grind =] theorem ofState_shiftState (x₀ v₀ : EuclideanSpace ℝ (Fin d))
    (z : ThreeBodyState d) :
    CollisionState.ofState (shiftState x₀ v₀ z) = CollisionState.ofState z := by
  simp [CollisionState.ofState_def]

/-- Reconstruction of any state with `(0, 1)` in contact as a Galilean shift of
`(CollisionState.ofState z).toState`. -/
theorem eq_shiftState_toState_of_inContact {z : ThreeBodyState d} (hz : inContact z .p01) :
    z = shiftState (z.pos 0) (z.vel 0) (CollisionState.ofState z).toState := by
  let z0 : ThreeBodyState d := shiftState (-z.pos 0) (-z.vel 0) z
  have hto : (CollisionState.ofState z).toState = z0 := by
    rw [← ofState_shiftState (-z.pos 0) (-z.vel 0) z]
    exact CollisionState.toState_ofState (by simp) (by simp)
      ((inContact_shiftState (-z.pos 0) (-z.vel 0) z .p01).mpr hz)
  rw [hto]
  refine ThreeBodyState.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> simp [z0]

/-- Interior separation on `(0, collisionTime c)` for `freeFlow s z` from a contact state `z` of
pair `(0, 1)`. -/
theorem freeFlow_mem_phaseInterior_of_inContact_p01 {z : ThreeBodyState d}
    (hz : inContact z .p01) (hnext : (CollisionState.ofState z).IsNextCollision02)
    (h12 : ∀ s ∈ Set.Icc (0 : ℝ) (collisionTime (CollisionState.ofState z)),
      1 < ‖(1 + (CollisionState.ofState z).sep) • (CollisionState.ofState z).ω₂ -
        (CollisionState.ofState z).ω₁ +
        s • ((CollisionState.ofState z).vel₂ - (CollisionState.ofState z).vel₁)‖)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (collisionTime (CollisionState.ofState z))) :
    freeFlow s z ∈ phaseInterior d := by
  rw [eq_shiftState_toState_of_inContact hz, freeFlow_shiftState, mem_phaseInterior_shiftState]
  exact freeFlow_toState_mem_phaseInterior hnext (fun u hu ↦ h12 u ⟨hu.1.le, hu.2.le⟩) hs

/-- Pre-collisional conditions for `freeFlow (collisionTime c) z` at pair `(0, 2)` from a contact
state `z` of pair `(0, 1)`. -/
theorem freeFlow_preCollision_of_inContact_p01 {z : ThreeBodyState d}
    (hz : inContact z .p01) (hnext : (CollisionState.ofState z).IsNextCollision02)
    (h12 : ∀ s ∈ Set.Icc (0 : ℝ) (collisionTime (CollisionState.ofState z)),
      1 < ‖(1 + (CollisionState.ofState z).sep) • (CollisionState.ofState z).ω₂ -
        (CollisionState.ofState z).ω₁ +
        s • ((CollisionState.ofState z).vel₂ - (CollisionState.ofState z).vel₁)‖) :
    let zPre := freeFlow (collisionTime (CollisionState.ofState z)) z
    inContact zPre .p02 ∧ otherPairsInterior zPre .p02 ∧ normalVel zPre 0 2 < 0 := by
  have hrecon := eq_shiftState_toState_of_inContact hz
  have hpre := toState_freeFlow_preCollision hnext (h12 _ ⟨(collisionTime_pos hnext).le, le_rfl⟩)
  let zPre := freeFlow (collisionTime (CollisionState.ofState z)) z
  have hzPre : zPre =
      shiftState (z.pos 0 + collisionTime (CollisionState.ofState z) • z.vel 0) (z.vel 0)
        (freeFlow (collisionTime (CollisionState.ofState z))
          (CollisionState.ofState z).toState) := by
    dsimp only [zPre]; conv_lhs => arg 2; rw [hrecon]
    rw [freeFlow_shiftState]
  change inContact zPre .p02 ∧ otherPairsInterior zPre .p02 ∧ normalVel zPre 0 2 < 0
  rw [hzPre]; simpa using hpre

/-- Interior separation on `(0, collisionTime c)` for `freeFlow s z` from a contact state `z` of
pair `(0, 2)`. -/
theorem freeFlow_mem_phaseInterior_of_inContact_p02 {z : ThreeBodyState d}
    (hz : inContact z .p02)
    (hnext : (CollisionState.ofState (z.perm (Equiv.swap 1 2))).IsNextCollision02)
    (h12 : ∀ s ∈ Set.Icc (0 : ℝ)
        (collisionTime (CollisionState.ofState (z.perm (Equiv.swap 1 2)))),
      1 < ‖(1 + (CollisionState.ofState (z.perm (Equiv.swap 1 2))).sep) •
          (CollisionState.ofState (z.perm (Equiv.swap 1 2))).ω₂ -
        (CollisionState.ofState (z.perm (Equiv.swap 1 2))).ω₁ +
        s • ((CollisionState.ofState (z.perm (Equiv.swap 1 2))).vel₂ -
          (CollisionState.ofState (z.perm (Equiv.swap 1 2))).vel₁)‖)
    {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ)
      (collisionTime (CollisionState.ofState (z.perm (Equiv.swap 1 2))))) :
    freeFlow s z ∈ phaseInterior d := by
  have hmem := freeFlow_mem_phaseInterior_of_inContact_p01
    ((inContact_perm (Equiv.swap 1 2) z .p02).mpr hz) hnext h12 hs
  rwa [freeFlow_perm, perm_mem_phaseInterior_iff] at hmem

/-- Pre-collisional conditions for `freeFlow (collisionTime c) z` at pair `(0, 1)` from a contact
state `z` of pair `(0, 2)`. -/
theorem freeFlow_preCollision_of_inContact_p02 {z : ThreeBodyState d}
    (hz : inContact z .p02)
    (hnext : (CollisionState.ofState (z.perm (Equiv.swap 1 2))).IsNextCollision02)
    (h12 : ∀ s ∈ Set.Icc (0 : ℝ)
        (collisionTime (CollisionState.ofState (z.perm (Equiv.swap 1 2)))),
      1 < ‖(1 + (CollisionState.ofState (z.perm (Equiv.swap 1 2))).sep) •
          (CollisionState.ofState (z.perm (Equiv.swap 1 2))).ω₂ -
        (CollisionState.ofState (z.perm (Equiv.swap 1 2))).ω₁ +
        s • ((CollisionState.ofState (z.perm (Equiv.swap 1 2))).vel₂ -
          (CollisionState.ofState (z.perm (Equiv.swap 1 2))).vel₁)‖) :
    let zPre := freeFlow (collisionTime (CollisionState.ofState (z.perm (Equiv.swap 1 2)))) z
    inContact zPre .p01 ∧ otherPairsInterior zPre .p01 ∧ normalVel zPre 0 1 < 0 := by
  rcases freeFlow_preCollision_of_inContact_p01
    ((inContact_perm (Equiv.swap 1 2) z .p02).mpr hz) hnext h12 with ⟨hc, ho, hη⟩
  rw [freeFlow_perm] at hc ho hη
  have hs01 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 ∧ (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have hp01 : (.p01 : Pair).mapPerm (Equiv.swap 1 2) = .p02 := rfl
  refine ⟨(inContact_perm (Equiv.swap 1 2) _ .p01).mp (hp01.symm ▸ hc),
    (otherPairsInterior_perm (Equiv.swap 1 2) _ .p01).mp (hp01.symm ▸ ho), ?_⟩
  have hnv := normalVel_perm (Equiv.swap 1 2)
    (freeFlow (collisionTime (CollisionState.ofState (z.perm (Equiv.swap 1 2)))) z) 0 1
  rw [hs01.1, hs01.2] at hnv
  exact hnv ▸ hη

end GalileanShift

/-! ### 2. Continuous-time Zhou–Kadanoff collapse trajectory -/

section ZKContinuousOrbit

variable {d : ℕ}

/-- Alternating collision-pair sequence `.p01, .p02, .p01, .p02, ...`. -/
def zkPairSeq (n : ℕ) : Pair := if Even n then .p01 else .p02

theorem zkPairSeq_def : zkPairSeq = fun n : ℕ ↦ if Even n then .p01 else .p02 := by rfl
@[simp, grind =] theorem zkPairSeq_zero : zkPairSeq 0 = .p01 := by simp [zkPairSeq_def]
@[simp, grind =] theorem zkPairSeq_two_mul (k : ℕ) : zkPairSeq (2 * k) = .p01 := by
  simp [zkPairSeq_def]
@[simp, grind =] theorem zkPairSeq_two_mul_add_one (k : ℕ) : zkPairSeq (2 * k + 1) = .p02 := by
  simp [zkPairSeq_def]
theorem zkPairSeq_of_even {n : ℕ} (hn : Even n) : zkPairSeq n = .p01 := by simp [zkPairSeq_def, hn]
theorem zkPairSeq_of_not_even {n : ℕ} (hn : ¬ Even n) : zkPairSeq n = .p02 := by
  simp [zkPairSeq_def, hn]
theorem zkPairSeq_succ_ne (n : ℕ) : zkPairSeq (n + 1) ≠ zkPairSeq n := by
  by_cases h : Even n <;> simp [zkPairSeq_def, h, Nat.even_add_one]
theorem zkPairSeq_mapPerm_swap (n : ℕ) :
    (zkPairSeq n).mapPerm (Equiv.swap 1 2) = zkPairSeq (n + 1) := by
  by_cases h : Even n <;> simp [zkPairSeq_def, h, Nat.even_add_one] <;> rfl

/-- Step time duration `τ_n = collisionTime (zkStateSeq r c₀ n)`. -/
noncomputable def zkDt (r : ℝ) (c₀ : CollisionState d) (n : ℕ) : ℝ :=
  collisionTime (zkStateSeq r c₀ n)

theorem zkDt_def (r : ℝ) (c₀ : CollisionState d) :
    zkDt r c₀ = fun n ↦ collisionTime (zkStateSeq r c₀ n) := by rfl
@[simp, grind =] theorem zkDt_apply (r : ℝ) (c₀ : CollisionState d) (n : ℕ) :
    zkDt r c₀ n = collisionTime (zkStateSeq r c₀ n) := by rfl

/-- Cumulative collision time `t_n = ∑ k < n, τ_k`. -/
noncomputable def zkTimeSeq (r : ℝ) (c₀ : CollisionState d) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, zkDt r c₀ k

theorem zkTimeSeq_def (r : ℝ) (c₀ : CollisionState d) :
    zkTimeSeq r c₀ = fun n ↦ ∑ k ∈ Finset.range n, zkDt r c₀ k := by rfl
theorem zkTimeSeq_apply (r : ℝ) (c₀ : CollisionState d) (n : ℕ) :
    zkTimeSeq r c₀ n = ∑ k ∈ Finset.range n, zkDt r c₀ k := by rfl
@[simp, grind =] theorem zkTimeSeq_zero (r : ℝ) (c₀ : CollisionState d) :
    zkTimeSeq r c₀ 0 = 0 := by simp [zkTimeSeq_def]
theorem zkTimeSeq_succ (r : ℝ) (c₀ : CollisionState d) (n : ℕ) :
    zkTimeSeq r c₀ (n + 1) = zkTimeSeq r c₀ n + zkDt r c₀ n := by
  simp [zkTimeSeq_def, Finset.sum_range_succ]

/-- Collapse limit time `τ^* = ∑' k, τ_k`. -/
noncomputable def zkLimitTime (r : ℝ) (c₀ : CollisionState d) : ℝ := ∑' k, zkDt r c₀ k
theorem zkLimitTime_def (r : ℝ) (c₀ : CollisionState d) :
    zkLimitTime r c₀ = ∑' k, zkDt r c₀ k := by rfl

section TimeConvergence

variable {r cosNeg δθ : ℝ} {c₀ : CollisionState d}

/-- Positivity `0 < zkDt r c₀ n` along any discrete Zhou–Kadanoff orbit. -/
theorem zkDt_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hinit : ZKInitCond r cosNeg δθ c₀) (n : ℕ) :
    0 < zkDt r c₀ n :=
  zkDt_apply r c₀ n ▸ collisionTime_pos (zkStateSeq_isNextCollision02 hr0 hr1 hcos0 hcos1 hinit n)

/-- Geometric upper bound on `zkDt r c₀ n`. -/
theorem zkDt_le_pow (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hinit : ZKInitCond r cosNeg δθ c₀) (n : ℕ) :
    zkDt r c₀ n ≤ (2 * (-c₀.eta₂) / zkV₀ r cosNeg) * zkCη r cosNeg ^ n := by
  have hn := ZKStepInv_forall hr0 hr1 hcos0 hcos1 hinit n
  have h1 := collisionTime_le_two_div_zkV₀ hr0 hr1 hcos0 hn.isNextCollision02
    (hn.sep_le.trans zkSepBar_lt_one.le) hn.vel₂_sq_ge
  have h2 := neg_eta₂_zkStateSeq_le_pow hr0 hr1 hcos0 hcos1 hinit n
  have hmul : 2 * (-(zkStateSeq r c₀ n).eta₂) / zkV₀ r cosNeg ≤
      2 * (zkCη r cosNeg ^ n * (-c₀.eta₂)) / zkV₀ r cosNeg :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 two_pos.le)
      (zkV₀_pos hr0 hr1 hcos0).le
  rw [zkDt_apply]
  exact h1.trans (hmul.trans_eq (by ring))

/-- Summability of `zkDt r c₀`. -/
theorem summable_zkDt (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hinit : ZKInitCond r cosNeg δθ c₀) :
    Summable (zkDt r c₀) :=
  Summable.of_nonneg_of_le (fun n ↦ (zkDt_pos hr0 hr1 hcos0 hcos1 hinit n).le)
    (zkDt_le_pow hr0 hr1 hcos0 hcos1 hinit)
    ((summable_geometric_of_lt_one (zkCη_pos hr0 hr1 hcos0).le
      (zkCη_lt_one hr0 hr1 hcos0 hcos1)).mul_left _)

/-- Strict monotonicity of the cumulative collision times `zkTimeSeq r c₀`. -/
theorem strictMono_zkTimeSeq (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hinit : ZKInitCond r cosNeg δθ c₀) :
    StrictMono (zkTimeSeq r c₀) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [zkTimeSeq_succ]; linarith [zkDt_pos hr0 hr1 hcos0 hcos1 hinit n]

/-- Every collision time `zkTimeSeq r c₀ n` is strictly less than `zkLimitTime r c₀`. -/
theorem zkTimeSeq_lt_zkLimitTime (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hinit : ZKInitCond r cosNeg δθ c₀) (n : ℕ) :
    zkTimeSeq r c₀ n < zkLimitTime r c₀ := by
  have hsum := summable_zkDt hr0 hr1 hcos0 hcos1 hinit
  have hrem_pos : 0 < ∑' k, zkDt r c₀ (k + n) :=
    (hsum.comp_injective (add_left_injective n)).tsum_pos
      (fun k ↦ (zkDt_pos hr0 hr1 hcos0 hcos1 hinit (k + n)).le) 0
      (zkDt_pos hr0 hr1 hcos0 hcos1 hinit (0 + n))
  rw [zkLimitTime_def, ← hsum.sum_add_tsum_nat_add n, zkTimeSeq_apply]
  linarith

/-- Convergence of `zkTimeSeq r c₀ n` to `zkLimitTime r c₀`. -/
theorem tendsto_zkTimeSeq (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hinit : ZKInitCond r cosNeg δθ c₀) :
    Filter.Tendsto (zkTimeSeq r c₀) Filter.atTop (nhds (zkLimitTime r c₀)) := by
  rw [zkLimitTime_def, zkTimeSeq_def]
  exact (summable_zkDt hr0 hr1 hcos0 hcos1 hinit).hasSum.tendsto_sum_nat

/-- Positivity of the collapse time `0 < zkLimitTime r c₀`. -/
theorem zkLimitTime_pos (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hinit : ZKInitCond r cosNeg δθ c₀) :
    0 < zkLimitTime r c₀ := by
  simpa [zkTimeSeq_zero] using zkTimeSeq_lt_zkLimitTime hr0 hr1 hcos0 hcos1 hinit 0

end TimeConvergence

/-- Discrete post-collisional state sequence in `ThreeBodyState d` starting from `zBase` with
alternating collisions `(0, 2), (0, 1), ...`. -/
noncomputable def zkCollStateSeq (r : ℝ) (zBase : ThreeBodyState d) : ℕ → ThreeBodyState d
  | 0 => zBase
  | n + 1 =>
    let zn := zkCollStateSeq r zBase n
    let q := zkPairSeq (n + 1)
    let cRot := if Even n then CollisionState.ofState zn
      else CollisionState.ofState (zn.perm (Equiv.swap 1 2))
    binaryCollision r q.fst q.snd (freeFlow (collisionTime cRot) zn)

theorem zkCollStateSeq_def (r : ℝ) (zBase : ThreeBodyState d) :
    zkCollStateSeq r zBase = Nat.rec zBase (fun n zn ↦
      let q := zkPairSeq (n + 1)
      let cRot := if Even n then CollisionState.ofState zn
        else CollisionState.ofState (zn.perm (Equiv.swap 1 2))
      binaryCollision r q.fst q.snd (freeFlow (collisionTime cRot) zn)) := by
  funext n; induction n <;> simp [zkCollStateSeq, *]

@[simp, grind =] theorem zkCollStateSeq_zero (r : ℝ) (zBase : ThreeBodyState d) :
    zkCollStateSeq r zBase 0 = zBase := by rfl

theorem zkCollStateSeq_succ (r : ℝ) (zBase : ThreeBodyState d) (n : ℕ) :
    zkCollStateSeq r zBase (n + 1) =
      let zn := zkCollStateSeq r zBase n
      let q := zkPairSeq (n + 1)
      let cRot := if Even n then CollisionState.ofState zn
        else CollisionState.ofState (zn.perm (Equiv.swap 1 2))
      binaryCollision r q.fst q.snd (freeFlow (collisionTime cRot) zn) := by rfl

private noncomputable def zkRotState (r : ℝ) (zBase : ThreeBodyState d) (n : ℕ) :
    ThreeBodyState d :=
  if Even n then zkCollStateSeq r zBase n else (zkCollStateSeq r zBase n).perm (Equiv.swap 1 2)

private lemma zkCollStateSeq_inv {r cosNeg δθ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) {zBase : ThreeBodyState d} {c₀ : CollisionState d}
    (hz_contact : inContact zBase .p01) (hc₀ : CollisionState.ofState zBase = c₀)
    (hinit : ZKInitCond r cosNeg δθ c₀) (n : ℕ) :
    CollisionState.ofState (zkRotState r zBase n) = zkStateSeq r c₀ n ∧
    inContact (zkCollStateSeq r zBase n) (zkPairSeq n) := by
  induction n with
  | zero => exact ⟨by simp [zkRotState, hc₀], by simp [hz_contact]⟩
  | succ n ih =>
    rcases ih with ⟨ih_of, ih_con⟩
    have hinv_n := ZKStepInv_forall hr0 hr1 hcos0 hcos1 hinit n
    have hcRot_next : (CollisionState.ofState (zkRotState r zBase n)).IsNextCollision02 :=
      ih_of ▸ hinv_n.isNextCollision02
    have hrot_con : inContact (zkRotState r zBase n) .p01 := by
      by_cases he : Even n
      · simpa [zkRotState, he, zkPairSeq_of_even he] using ih_con
      · have hp : (.p02 : Pair).mapPerm (Equiv.swap 1 2) = .p01 := rfl
        simp only [zkRotState, he, ↓reduceIte]; rw [← hp, inContact_perm]
        simpa [zkPairSeq_of_not_even he] using ih_con
    rcases freeFlow_preCollision_of_inContact_p01 hrot_con hcRot_next
        (fun s hs ↦ by rw [ih_of] at hs ⊢; exact hinv_n.sep12_gt_one hs) with ⟨hpre_con, _, _⟩
    by_cases he : Even n
    · have ho : ¬ Even (n + 1) := fun h ↦ Nat.even_add_one.mp h he
      have ih_of' : CollisionState.ofState (zkCollStateSeq r zBase n) = zkStateSeq r c₀ n := by
        simpa [zkRotState, he] using ih_of
      refine ⟨?_, ?_⟩
      · simp only [zkRotState, ho, ↓reduceIte, zkCollStateSeq_succ,
          zkPairSeq_of_not_even ho, Pair.fst_p02, Pair.snd_p02, he]
        rw [ofState_perm_swap_binaryCollision r (by simpa [zkRotState, he] using hrot_con)
          (by simpa [zkRotState, he] using hcRot_next), ih_of', zkStateSeq_succ, zkStep_def]
      · simp only [zkCollStateSeq_succ, zkPairSeq_of_not_even ho, Pair.fst_p02, Pair.snd_p02, he,
          ↓reduceIte, inContact_binaryCollision]
        simpa [zkRotState, he] using hpre_con
    · have he1 : Even (n + 1) := Nat.even_add_one.mpr he
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      have hσ : σ * σ = 1 ∧ σ 0 = 0 ∧ σ 1 = 2 :=
        ⟨by ext i; fin_cases i <;> decide, by decide, by decide⟩
      have hrot_eq : zkRotState r zBase n = (zkCollStateSeq r zBase n).perm σ := by
        simp [zkRotState, he, σ]
      have hperm_coll :
          binaryCollision r 0 1
              (freeFlow (collisionTime (CollisionState.ofState (zkRotState r zBase n)))
                (zkCollStateSeq r zBase n)) =
            (binaryCollision r 0 2
              (freeFlow (collisionTime (CollisionState.ofState (zkRotState r zBase n)))
                (zkRotState r zBase n))).perm σ := by
        rw [hrot_eq, freeFlow_perm]
        have hb := binaryCollision_perm r σ 0 1 (freeFlow (collisionTime
          (CollisionState.ofState ((zkCollStateSeq r zBase n).perm σ))) (zkCollStateSeq r zBase n))
        rw [hσ.2.1, hσ.2.2] at hb
        rw [hb, ← ThreeBodyState.perm_mul, hσ.1, ThreeBodyState.perm_one]
      refine ⟨?_, ?_⟩
      · simp only [zkRotState, he1, ↓reduceIte, zkCollStateSeq_succ,
          zkPairSeq_of_even he1, Pair.fst_p01, Pair.snd_p01, he]
        rw [show CollisionState.ofState ((zkCollStateSeq r zBase n).perm (Equiv.swap 1 2)) =
          CollisionState.ofState (zkRotState r zBase n) from by simp [zkRotState, he],
          hperm_coll, ofState_perm_swap_binaryCollision r hrot_con hcRot_next, ih_of,
          zkStateSeq_succ, zkStep_def]
      · simp only [zkCollStateSeq_succ, zkPairSeq_of_even he1, Pair.fst_p01, Pair.snd_p01, he,
          ↓reduceIte, inContact_binaryCollision]
        have hp01 : (.p01 : Pair).mapPerm σ = .p02 := rfl
        rw [← inContact_perm σ _ .p01, hp01, ← freeFlow_perm, ← hrot_eq]; exact hpre_con

/-- Exact correspondence between the rotated discrete states `zkCollStateSeq` and the reduced orbit
`zkStateSeq`. -/
theorem ofState_zkCollStateSeq {r cosNeg δθ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) {zBase : ThreeBodyState d} {c₀ : CollisionState d}
    (hz_contact : inContact zBase .p01) (hc₀ : CollisionState.ofState zBase = c₀)
    (hinit : ZKInitCond r cosNeg δθ c₀) (n : ℕ) :
    CollisionState.ofState
      (if Even n then zkCollStateSeq r zBase n
       else (zkCollStateSeq r zBase n).perm (Equiv.swap 1 2)) =
      zkStateSeq r c₀ n :=
  (zkCollStateSeq_inv hr0 hr1 hcos0 hcos1 hz_contact hc₀ hinit n).1

/-- At every step `n`, `zkCollStateSeq r zBase n` is in contact along `zkPairSeq n`. -/
theorem inContact_zkCollStateSeq {r cosNeg δθ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) {zBase : ThreeBodyState d} {c₀ : CollisionState d}
    (hz_contact : inContact zBase .p01) (hc₀ : CollisionState.ofState zBase = c₀)
    (hinit : ZKInitCond r cosNeg δθ c₀) (n : ℕ) :
    inContact (zkCollStateSeq r zBase n) (zkPairSeq n) :=
  (zkCollStateSeq_inv hr0 hr1 hcos0 hcos1 hz_contact hc₀ hinit n).2

/-- Piecewise continuous trajectory on `[0, zkLimitTime r c₀)` built from `zkCollStateSeq` and
`zkTimeSeq` by free flight between collisions. -/
noncomputable def zkTraj (r : ℝ) (c₀ : CollisionState d) (zBase : ThreeBodyState d)
    (s : ℝ) : ThreeBodyState d :=
  @dite _ (0 ≤ s ∧ ∃ m : ℕ, s < zkTimeSeq r c₀ m) (Classical.propDecidable _)
    (fun h ↦
      let n := Nat.find h.2 - 1
      freeFlow (s - zkTimeSeq r c₀ n) (zkCollStateSeq r zBase n))
    (fun _ ↦ zBase)

theorem zkTraj_def (r : ℝ) (c₀ : CollisionState d) (zBase : ThreeBodyState d) (s : ℝ) :
    zkTraj r c₀ zBase s =
      @dite _ (0 ≤ s ∧ ∃ m : ℕ, s < zkTimeSeq r c₀ m) (Classical.propDecidable _)
        (fun h ↦
          let n := Nat.find h.2 - 1
          freeFlow (s - zkTimeSeq r c₀ n) (zkCollStateSeq r zBase n))
        (fun _ ↦ zBase) := by rfl

private lemma zkTraj_eq_freeFlow_collState_of_strictMono {r : ℝ} {c₀ : CollisionState d}
    {zBase : ThreeBodyState d} (hmono : StrictMono (zkTimeSeq r c₀)) {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ico (zkTimeSeq r c₀ n) (zkTimeSeq r c₀ (n + 1))) :
    zkTraj r c₀ zBase s = freeFlow (s - zkTimeSeq r c₀ n) (zkCollStateSeq r zBase n) := by
  classical
  have hs0 : 0 ≤ s := (zkTimeSeq_zero r c₀ ▸ hmono.monotone (Nat.zero_le n)).trans hs.1
  have hcond : 0 ≤ s ∧ ∃ m : ℕ, s < zkTimeSeq r c₀ m := ⟨hs0, n + 1, hs.2⟩
  rw [zkTraj_def, dite_eq_left hcond]
  have hm_spec : s < zkTimeSeq r c₀ (Nat.find hcond.2) := Nat.find_spec hcond.2
  have hm_ne : Nat.find hcond.2 ≠ 0 := fun h0 ↦ by rw [h0, zkTimeSeq_zero] at hm_spec; linarith
  have hm_eq : Nat.find hcond.2 - 1 + 1 = Nat.find hcond.2 :=
    Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)
  have hm1_le : zkTimeSeq r c₀ (Nat.find hcond.2 - 1) ≤ s :=
    not_lt.mp (Nat.find_min hcond.2 (Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) one_pos))
  dsimp only
  rw [show Nat.find hcond.2 - 1 = n from le_antisymm
    (Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp (lt_of_le_of_lt hm1_le hs.2)))
    (Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp (lt_of_le_of_lt hs.1 (hm_eq ▸ hm_spec))))]

/-- At each collision time `zkTimeSeq r c₀ n`, `zkTraj` equals `zkCollStateSeq r zBase n`. -/
theorem zkTraj_at_time {r cosNeg δθ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) {c₀ : CollisionState d} {zBase : ThreeBodyState d}
    (hinit : ZKInitCond r cosNeg δθ c₀) (n : ℕ) :
    zkTraj r c₀ zBase (zkTimeSeq r c₀ n) = zkCollStateSeq r zBase n := by
  have hmono := strictMono_zkTimeSeq hr0 hr1 hcos0 hcos1 hinit
  rw [zkTraj_eq_freeFlow_collState_of_strictMono hmono ⟨le_rfl, hmono (Nat.lt_succ_self n)⟩,
    sub_self, freeFlow_zero]

/-- On every inter-collision interval `[t_n, t_{n+1})`, `zkTraj` evolves by free flight from
`zkTraj ... (t_n)`. -/
theorem zkTraj_eq_freeFlow {r cosNeg δθ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) {c₀ : CollisionState d} {zBase : ThreeBodyState d}
    (hinit : ZKInitCond r cosNeg δθ c₀) {n : ℕ} {s : ℝ}
    (hs : s ∈ Set.Ico (zkTimeSeq r c₀ n) (zkTimeSeq r c₀ (n + 1))) :
    zkTraj r c₀ zBase s =
      freeFlow (s - zkTimeSeq r c₀ n) (zkTraj r c₀ zBase (zkTimeSeq r c₀ n)) := by
  rw [zkTraj_eq_freeFlow_collState_of_strictMono
    (strictMono_zkTimeSeq hr0 hr1 hcos0 hcos1 hinit) hs,
    zkTraj_at_time hr0 hr1 hcos0 hcos1 hinit n]

private lemma zkCollStateSeq_flow_step {r cosNeg δθ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) {zBase : ThreeBodyState d} {c₀ : CollisionState d}
    (hz_contact : inContact zBase .p01) (hc₀ : CollisionState.ofState zBase = c₀)
    (hinit : ZKInitCond r cosNeg δθ c₀) (n : ℕ) :
    (∀ u ∈ Set.Ioo (0 : ℝ) (zkDt r c₀ n),
      freeFlow u (zkCollStateSeq r zBase n) ∈ phaseInterior d) ∧
    (let zPre := freeFlow (zkDt r c₀ n) (zkCollStateSeq r zBase n);
      inContact zPre (zkPairSeq (n + 1)) ∧ otherPairsInterior zPre (zkPairSeq (n + 1)) ∧
      normalVel zPre (zkPairSeq (n + 1)).fst (zkPairSeq (n + 1)).snd < 0 ∧
      zkCollStateSeq r zBase (n + 1) =
        binaryCollision r (zkPairSeq (n + 1)).fst (zkPairSeq (n + 1)).snd zPre) := by
  have hof := ofState_zkCollStateSeq hr0 hr1 hcos0 hcos1 hz_contact hc₀ hinit n
  have hcon := inContact_zkCollStateSeq hr0 hr1 hcos0 hcos1 hz_contact hc₀ hinit n
  have hinv_n := ZKStepInv_forall hr0 hr1 hcos0 hcos1 hinit n
  by_cases he : Even n
  · have ho : ¬ Even (n + 1) := fun h ↦ Nat.even_add_one.mp h he
    have hof' : CollisionState.ofState (zkCollStateSeq r zBase n) = zkStateSeq r c₀ n := by
      simpa [he] using hof
    have hcon' : inContact (zkCollStateSeq r zBase n) .p01 := by
      simpa [zkPairSeq_of_even he] using hcon
    have hpre := freeFlow_preCollision_of_inContact_p01 hcon' (hof' ▸ hinv_n.isNextCollision02)
      (fun u hu ↦ by rw [hof'] at hu ⊢; exact hinv_n.sep12_gt_one hu)
    refine ⟨fun u hu ↦ freeFlow_mem_phaseInterior_of_inContact_p01 hcon'
        (hof' ▸ hinv_n.isNextCollision02)
        (fun u hu ↦ by rw [hof'] at hu ⊢; exact hinv_n.sep12_gt_one hu)
        (by simpa [zkDt_apply, hof'] using hu), ?_⟩
    dsimp only; rw [zkDt_apply, ← hof', zkPairSeq_of_not_even ho]
    refine ⟨hpre.1, hpre.2.1, hpre.2.2, ?_⟩
    rw [zkCollStateSeq_succ, zkPairSeq_of_not_even ho]; simp [he]
  · have he1 : Even (n + 1) := Nat.even_add_one.mpr he
    have hof' : CollisionState.ofState ((zkCollStateSeq r zBase n).perm (Equiv.swap 1 2)) =
        zkStateSeq r c₀ n := by simpa [he] using hof
    have hcon' : inContact (zkCollStateSeq r zBase n) .p02 := by
      simpa [zkPairSeq_of_not_even he] using hcon
    have hpre := freeFlow_preCollision_of_inContact_p02 hcon' (hof' ▸ hinv_n.isNextCollision02)
      (fun u hu ↦ by rw [hof'] at hu ⊢; exact hinv_n.sep12_gt_one hu)
    refine ⟨fun u hu ↦ freeFlow_mem_phaseInterior_of_inContact_p02 hcon'
        (hof' ▸ hinv_n.isNextCollision02)
        (fun u hu ↦ by rw [hof'] at hu ⊢; exact hinv_n.sep12_gt_one hu)
        (by simpa [zkDt_apply, hof'] using hu), ?_⟩
    dsimp only; rw [zkDt_apply, ← hof', zkPairSeq_of_even he1]
    refine ⟨hpre.1, hpre.2.1, hpre.2.2, ?_⟩
    rw [zkCollStateSeq_succ, zkPairSeq_of_even he1]; simp [he]

/-- Every `zBase` satisfying `inContact zBase .p01` and `ZKInitCond r cosNeg δθ (ofState zBase)`
generates a genuine hard-sphere flow `IsHardSphereFlowOn` on `[0, zkLimitTime r c₀)`. -/
theorem isHardSphereFlowOn_zkTraj {r cosNeg δθ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) {zBase : ThreeBodyState d} {c₀ : CollisionState d}
    (hz_contact : inContact zBase .p01) (hc₀ : CollisionState.ofState zBase = c₀)
    (hinit : ZKInitCond r cosNeg δθ c₀) :
    IsHardSphereFlowOn r (zkTraj r c₀ zBase) (zkLimitTime r c₀) (zkTimeSeq r c₀) zkPairSeq := by
  have hmono := strictMono_zkTimeSeq hr0 hr1 hcos0 hcos1 hinit
  have hz0 : zkTraj r c₀ zBase 0 = zBase := by
    rw [← zkTimeSeq_zero r c₀, zkTraj_at_time hr0 hr1 hcos0 hcos1 hinit 0, zkCollStateSeq_zero]
  have hinv0 := ZKStepInv_forall hr0 hr1 hcos0 hcos1 hinit 0
  have ho0 : otherPairsInterior zBase .p01 := by
    rw [otherPairsInterior_def]; intro q hqp; cases q with
    | p01 => exact absurd rfl hqp
    | p02 =>
      have hsep : 0 < c₀.sep := by simpa [zkStateSeq_zero] using hinv0.isNextCollision02.sep_pos
      rw [← hc₀, CollisionState.ofState_sep] at hsep
      rw [Pair.snd_p02, Pair.fst_p02]; linarith
    | p12 =>
      have h12 := hinv0.sep12_gt_one ⟨le_rfl, (collisionTime_pos hinv0.isNextCollision02).le⟩
      rw [zkStateSeq_zero, zero_smul, add_zero] at h12
      rw [Pair.snd_p12, Pair.fst_p12]
      conv_rhs => rw [eq_shiftState_toState_of_inContact hz_contact]
      simpa [shiftState_pos, hc₀] using h12
  have hη0 : 0 < normalVel zBase 0 1 := by
    have h1 := hinit.eta₁_pos; rwa [← hc₀, CollisionState.ofState_eta₁] at h1
  refine ⟨zkLimitTime_pos hr0 hr1 hcos0 hcos1 hinit, zkTimeSeq_zero r c₀, hmono,
    zkTimeSeq_lt_zkLimitTime hr0 hr1 hcos0 hcos1 hinit,
    by simpa [hz0] using hz_contact, by simpa [hz0] using ho0, by simpa [hz0] using hη0,
    fun _ _ hs ↦ zkTraj_eq_freeFlow hr0 hr1 hcos0 hcos1 hinit hs, ?_, ?_⟩
  · intro n s hs
    have hstep := (zkCollStateSeq_flow_step hr0 hr1 hcos0 hcos1 hz_contact hc₀ hinit n).1
    rw [zkTraj_eq_freeFlow_collState_of_strictMono hmono ⟨hs.1.le, hs.2⟩]
    exact hstep (s - zkTimeSeq r c₀ n)
      ⟨sub_pos.mpr hs.1, by linarith [zkTimeSeq_succ r c₀ n, hs.2]⟩
  · intro n
    have hstep := (zkCollStateSeq_flow_step hr0 hr1 hcos0 hcos1 hz_contact hc₀ hinit n).2
    have hpre_eq : preCollisionState (zkTraj r c₀ zBase) (zkTimeSeq r c₀) n =
        freeFlow (zkDt r c₀ n) (zkCollStateSeq r zBase n) := by
      rw [preCollisionState_def, zkTimeSeq_succ, add_sub_cancel_left,
        zkTraj_at_time hr0 hr1 hcos0 hcos1 hinit n]
    rwa [hpre_eq, zkTraj_at_time hr0 hr1 hcos0 hcos1 hinit (n + 1)]

/-- `zkTraj r c₀ zBase` is an inelastic collapse on `[0, zkLimitTime r c₀)`. -/
theorem isInelasticCollapse_zkTraj {r cosNeg δθ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) {zBase : ThreeBodyState d} {c₀ : CollisionState d}
    (hz_contact : inContact zBase .p01) (hc₀ : CollisionState.ofState zBase = c₀)
    (hinit : ZKInitCond r cosNeg δθ c₀) :
    IsInelasticCollapse r (zkTraj r c₀ zBase) (zkLimitTime r c₀) (zkTimeSeq r c₀) zkPairSeq :=
  ⟨hr0, r_lt_one_of_lt_stabi hr1,
    isHardSphereFlowOn_zkTraj hr0 hr1 hcos0 hcos1 hz_contact hc₀ hinit,
    tendsto_zkTimeSeq hr0 hr1 hcos0 hcos1 hinit⟩

/-- `zkTraj r c₀ zBase` is a nearly-linear inelastic collapse on `[0, zkLimitTime r c₀)`. -/
theorem isNearlyLinearCollapse_zkTraj {r cosNeg δθ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) {zBase : ThreeBodyState d} {c₀ : CollisionState d}
    (hz_contact : inContact zBase .p01) (hc₀ : CollisionState.ofState zBase = c₀)
    (hinit : ZKInitCond r cosNeg δθ c₀) :
    IsNearlyLinearCollapse r (zkTraj r c₀ zBase) (zkLimitTime r c₀) (zkTimeSeq r c₀) zkPairSeq :=
  (isNearlyLinearCollapse_def _ _ _ _ _).mpr
    ⟨isInelasticCollapse_zkTraj hr0 hr1 hcos0 hcos1 hz_contact hc₀ hinit,
      0, fun _ ↦ ⟨by simp, by simp⟩⟩

/-- Along `zkTraj r c₀ zBase`, the limiting contact directions `ω₁Bar, ω₂Bar` satisfy
`|(-⟪ω₁Bar, ω₂Bar⟫) - cosNeg| ≤ δθ`. -/
theorem abs_neg_inner_limit_zkTraj_sub_le {r cosNeg δθ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) {zBase : ThreeBodyState d} {c₀ : CollisionState d}
    (hz_contact : inContact zBase .p01) (hc₀ : CollisionState.ofState zBase = c₀)
    (hinit : ZKInitCond r cosNeg δθ c₀) {ω₁Bar ω₂Bar : EuclideanSpace ℝ (Fin d)}
    (hω₁ : Filter.Tendsto (fun n ↦ contactDir (zkTraj r c₀ zBase (zkTimeSeq r c₀ n)).pos 0 1)
      Filter.atTop (nhds ω₁Bar))
    (hω₂ : Filter.Tendsto (fun n ↦ contactDir (zkTraj r c₀ zBase (zkTimeSeq r c₀ n)).pos 0 2)
      Filter.atTop (nhds ω₂Bar)) :
    |(-⟪ω₁Bar, ω₂Bar⟫) - cosNeg| ≤ δθ := by
  have hmem : ∀ n : ℕ,
      -⟪contactDir (zkTraj r c₀ zBase (zkTimeSeq r c₀ n)).pos 0 1,
        contactDir (zkTraj r c₀ zBase (zkTimeSeq r c₀ n)).pos 0 2⟫ ∈
        Set.Icc (cosNeg - δθ) (cosNeg + δθ) := by
    intro n
    have hcos_eq : -⟪contactDir (zkTraj r c₀ zBase (zkTimeSeq r c₀ n)).pos 0 1,
          contactDir (zkTraj r c₀ zBase (zkTimeSeq r c₀ n)).pos 0 2⟫ =
        -⟪(zkStateSeq r c₀ n).ω₁, (zkStateSeq r c₀ n).ω₂⟫ := by
      rw [zkTraj_at_time hr0 hr1 hcos0 hcos1 hinit n,
        ← ofState_zkCollStateSeq hr0 hr1 hcos0 hcos1 hz_contact hc₀ hinit n]
      by_cases he : Even n
      · simp [he]
      · have hs : (Equiv.swap (1 : Fin 3) 2) 0 = 0 ∧ (Equiv.swap (1 : Fin 3) 2) 1 = 2 ∧
            (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
        have hc1 : contactDir ((zkCollStateSeq r zBase n).perm (Equiv.swap 1 2)).pos 0 1 =
            contactDir (zkCollStateSeq r zBase n).pos 0 2 := by
          simpa [hs.1, hs.2.2] using contactDir_perm (Equiv.swap 1 2) (zkCollStateSeq r zBase n) 0 2
        have hc2 : contactDir ((zkCollStateSeq r zBase n).perm (Equiv.swap 1 2)).pos 0 2 =
            contactDir (zkCollStateSeq r zBase n).pos 0 1 := by
          simpa [hs.1, hs.2.1] using contactDir_perm (Equiv.swap 1 2) (zkCollStateSeq r zBase n) 0 1
        simp only [he, ↓reduceIte, CollisionState.ofState_ω₁, CollisionState.ofState_ω₂, hc1, hc2,
          real_inner_comm (contactDir (zkCollStateSeq r zBase n).pos 0 2)]
    rw [hcos_eq]
    have hb := abs_le.mp
      ((abs_neg_inner_ω_zkStateSeq_sub_le hr0 hr1 hcos0 hcos1 hinit n).trans zkDeltaTheta_le_3)
    exact ⟨by linarith, by linarith⟩
  have hlim := isClosed_Icc.mem_of_tendsto ((hω₁.inner hω₂).neg) (Filter.Eventually.of_forall hmem)
  exact abs_le.mpr ⟨by linarith [hlim.1], by linarith [hlim.2]⟩

end ZKContinuousOrbit

/-! ### 3. Pre-collisional entry gluing (`IsHardSphereFlowFrom`) -/

section ZKPreCollisionGlue

variable {d : ℕ}

/-- Continuous trajectory starting from `z₀` in `phaseInterior d`, freely flowing until the first
collision `(0, 1)` at `t₀ > 0`, and continuing via `zkTraj` into Zhou–Kadanoff collapse. -/
noncomputable def gluedCollapseTraj (r : ℝ) (z₀ : ThreeBodyState d) (t₀ : ℝ) (s : ℝ) :
    ThreeBodyState d :=
  if s < t₀ then freeFlow s z₀
  else
    let zBase := binaryCollision r 0 1 (freeFlow t₀ z₀)
    zkTraj r (CollisionState.ofState zBase) zBase (s - t₀)

theorem gluedCollapseTraj_def (r : ℝ) (z₀ : ThreeBodyState d) (t₀ s : ℝ) :
    gluedCollapseTraj r z₀ t₀ s =
      if s < t₀ then freeFlow s z₀
      else
        let zBase := binaryCollision r 0 1 (freeFlow t₀ z₀)
        zkTraj r (CollisionState.ofState zBase) zBase (s - t₀) := by rfl
theorem gluedCollapseTraj_of_lt {r : ℝ} {z₀ : ThreeBodyState d} {t₀ s : ℝ} (hs : s < t₀) :
    gluedCollapseTraj r z₀ t₀ s = freeFlow s z₀ := by
  rw [gluedCollapseTraj_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
theorem gluedCollapseTraj_of_le {r : ℝ} {z₀ : ThreeBodyState d} {t₀ s : ℝ} (hs : t₀ ≤ s) :
    gluedCollapseTraj r z₀ t₀ s =
      let zBase := binaryCollision r 0 1 (freeFlow t₀ z₀)
      zkTraj r (CollisionState.ofState zBase) zBase (s - t₀) := by
  rw [gluedCollapseTraj_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd hs (not_le.mpr h)
theorem gluedCollapseTraj_shift {r : ℝ} {z₀ : ThreeBodyState d} {t₀ s : ℝ} (hs : 0 ≤ s) :
    gluedCollapseTraj r z₀ t₀ (s + t₀) =
      let zBase := binaryCollision r 0 1 (freeFlow t₀ z₀)
      zkTraj r (CollisionState.ofState zBase) zBase s := by
  rw [gluedCollapseTraj_of_le (by linarith), add_sub_cancel_right]

private lemma isHardSphereFlowOn_congr_nonneg {r T : ℝ} {z₁ z₂ : ℝ → ThreeBodyState d}
    {t : ℕ → ℝ} {p : ℕ → Pair} (h : IsHardSphereFlowOn r z₁ T t p)
    (heq : ∀ s, 0 ≤ s → z₂ s = z₁ s) : IsHardSphereFlowOn r z₂ T t p := by
  rcases h with ⟨hT, ht0, htMono, htLt, hc0, ho0, hη0, hIco, hIoo, hstep⟩
  have htn : ∀ n, 0 ≤ t n := fun n ↦ ht0 ▸ htMono.monotone (Nat.zero_le n)
  refine ⟨hT, ht0, htMono, htLt, by simpa [heq 0 le_rfl] using hc0,
    by simpa [heq 0 le_rfl] using ho0, by simpa [heq 0 le_rfl] using hη0,
    fun n s hs ↦ by rw [heq s ((htn n).trans hs.1), heq (t n) (htn n), hIco n s hs],
    fun n s hs ↦ by rw [heq s ((htn n).trans hs.1.le)]; exact hIoo n s hs,
    fun n ↦ by
      rw [show preCollisionState z₂ t n = preCollisionState z₁ t n by
        rw [preCollisionState_def, preCollisionState_def, heq (t n) (htn n)],
        heq (t (n + 1)) (htn (n + 1))]
      exact hstep n⟩

/-- Any pre-collisional entry trajectory starting at `z₀ ∈ phaseInterior d` and hitting `(0, 1)`
at time `t₀ > 0` inside `ZKInitCond` extends to a full `IsHardSphereFlowFrom` undergoing
nearly-linear collapse with limiting angle cosine within `δθ` of `cosNeg`. -/
theorem exists_isHardSphereFlowFrom_of_preCollision_zkInitCond {r cosNeg δθ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) {z₀ : ThreeBodyState d} {t₀ : ℝ}
    (hz₀ : z₀ ∈ phaseInterior d) (ht₀ : 0 < t₀)
    (hflow₀ : ∀ s ∈ Set.Ico 0 t₀, freeFlow s z₀ ∈ phaseInterior d)
    (hc₀_contact : inContact (freeFlow t₀ z₀) .p01)
    (ho₀ : otherPairsInterior (freeFlow t₀ z₀) .p01)
    (hη₀ : normalVel (freeFlow t₀ z₀) 0 1 < 0)
    (hinit : ZKInitCond r cosNeg δθ
      (CollisionState.ofState (binaryCollision r 0 1 (freeFlow t₀ z₀)))) :
    ∃ (z : ℝ → ThreeBodyState d) (τStar : ℝ) (t : ℕ → ℝ) (p : ℕ → Pair),
      IsHardSphereFlowFrom r z₀ z τStar t p ∧ p 0 = .p01 ∧
      IsNearlyLinearCollapse r (fun s ↦ z (s + t 0)) (τStar - t 0) (fun n ↦ t n - t 0) p ∧
      ∃ ω₁Bar ω₂Bar : EuclideanSpace ℝ (Fin d),
        ‖ω₁Bar‖ = 1 ∧ ‖ω₂Bar‖ = 1 ∧
        Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 1) Filter.atTop (nhds ω₁Bar) ∧
        Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 2) Filter.atTop (nhds ω₂Bar) ∧
        |(-⟪ω₁Bar, ω₂Bar⟫) - cosNeg| ≤ δθ := by
  let zBase := binaryCollision r 0 1 (freeFlow t₀ z₀)
  let c₀ := CollisionState.ofState zBase
  let z := gluedCollapseTraj r z₀ t₀
  let τStar := t₀ + zkLimitTime r c₀
  let t : ℕ → ℝ := fun n ↦ t₀ + zkTimeSeq r c₀ n
  have ht0_eq : t 0 = t₀ := by simp [t, zkTimeSeq_zero]
  have hτ_eq : τStar - t 0 = zkLimitTime r c₀ := by rw [ht0_eq]; ring
  have ht_eq : (fun n ↦ t n - t 0) = zkTimeSeq r c₀ := by ext n; rw [ht0_eq]; dsimp only [t]; ring
  have hz_con : inContact zBase .p01 := (inContact_binaryCollision r 0 1 _ .p01).mpr hc₀_contact
  have hnl_zk := isNearlyLinearCollapse_zkTraj hr0 hr1 hcos0 hcos1 hz_con rfl hinit
  have hflow_shift :
      IsHardSphereFlowOn r (fun s ↦ z (s + t 0)) (τStar - t 0) (fun n ↦ t n - t 0) zkPairSeq := by
    rw [hτ_eq, ht_eq]
    exact isHardSphereFlowOn_congr_nonneg hnl_zk.collapse.flow fun s hs ↦ by
      rw [ht0_eq]; exact gluedCollapseTraj_shift hs
  have hfrom : IsHardSphereFlowFrom r z₀ z τStar t zkPairSeq := by
    refine ⟨hz₀, ht0_eq ▸ ht₀, fun s hs ↦ ?_, ?_, hflow_shift⟩
    · rw [ht0_eq] at hs
      exact ⟨gluedCollapseTraj_of_lt hs.2,
        by dsimp only [z]; rw [gluedCollapseTraj_of_lt hs.2]; exact hflow₀ s hs⟩
    · rw [ht0_eq]; refine ⟨hc₀_contact, ho₀, hη₀, ?_⟩
      dsimp only [z]
      rw [zkPairSeq_zero, Pair.fst_p01, Pair.snd_p01, gluedCollapseTraj_of_le le_rfl, sub_self,
        ← zkTimeSeq_zero r c₀, zkTraj_at_time hr0 hr1 hcos0 hcos1 hinit 0, zkCollStateSeq_zero]
  have hnl :
      IsNearlyLinearCollapse r (fun s ↦ z (s + t 0)) (τStar - t 0) (fun n ↦ t n - t 0)
        zkPairSeq :=
    (isNearlyLinearCollapse_def _ _ _ _ _).mpr
      ⟨⟨hr0, r_lt_one_of_lt_stabi hr1, hflow_shift, by
          rw [hτ_eq, ht_eq]; exact tendsto_zkTimeSeq hr0 hr1 hcos0 hcos1 hinit⟩,
        hnl_zk.eventually_alternating⟩
  rcases hnl.limit_geometry with ⟨ω₁Bar, ω₂Bar, hω₁_norm, hω₂_norm, hω₁, hω₂, _, _⟩
  have hω₁' : Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 1) Filter.atTop (nhds ω₁Bar) :=
    by simpa [sub_add_cancel] using hω₁
  have hω₂' : Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 2) Filter.atTop (nhds ω₂Bar) :=
    by simpa [sub_add_cancel] using hω₂
  have hz_tn : ∀ n : ℕ, z (t n) = zkTraj r c₀ zBase (zkTimeSeq r c₀ n) := fun n ↦ by
    dsimp only [z, t]
    rw [add_comm t₀, gluedCollapseTraj_shift (zkTimeSeq_zero r c₀ ▸
      (strictMono_zkTimeSeq hr0 hr1 hcos0 hcos1 hinit).monotone (Nat.zero_le n))]
  have hcos_bound := abs_neg_inner_limit_zkTraj_sub_le hr0 hr1 hcos0 hcos1 hz_con rfl hinit
    (hω₁'.congr fun n ↦ by rw [hz_tn n]) (hω₂'.congr fun n ↦ by rw [hz_tn n])
  exact ⟨z, τStar, t, zkPairSeq, hfrom, zkPairSeq_zero, hnl, ω₁Bar, ω₂Bar, hω₁_norm, hω₂_norm,
    hω₁', hω₂', hcos_bound⟩

end ZKPreCollisionGlue

end Papers.arxiv_2402_13803
