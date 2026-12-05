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

public import Papers.arxiv_2402_13803.GeneralCollapse

import Papers.arxiv_2402_13803.Errata
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Nearly-Linear Collapse: Convergence of Normal and Tangential Velocities

Formalization of Section 4.1 (`main.tex`, lines 966–1101) of
Théophile Dolmaire and Juan J. L. Velázquez, *Collapse of inelastic hard spheres in dimension
$d \geq 2$* (`arXiv:2402.13803v1`), proved under standard Lean axioms. The $2 \times 2$ limiting
matrix and Section 4.2 threshold curves are formalized in
`Papers/arxiv_2402_13803/ZhouKadanoffThresholds.lean`.

## Main declarations

- Section 4.1 (definition, relabeling, limit geometry):
  `IsNearlyLinearCollapse`, `isNearlyLinearCollapse_def`, `IsNearlyLinearCollapse.collapse`,
  `IsNearlyLinearCollapse.eventually_alternating`, `IsNearlyLinearCollapse.infCollides_p01`,
  `IsNearlyLinearCollapse.infCollides_p02`, `IsNearlyLinearCollapse.not_infCollides_p12`,
  `IsNearlyLinearCollapse.hasFiniteMaxGaps`, `IsNearlyLinearCollapse.perm_swap`,
  `exists_perm_isNearlyLinearCollapse_of_not_all_infCollides`,
  `IsNearlyLinearCollapse.limit_geometry`.
- Section 4.1 (normal exponential decay and tangential/relative velocity convergence):
  `IsNearlyLinearCollapse.neg_inner_limit_ge`,
  `IsNearlyLinearCollapse.exponential_decay_normalVel`,
  `IsNearlyLinearCollapse.summable_abs_normalVel`,
  `IsNearlyLinearCollapse.summable_tangVel_step_norm`,
  `IsNearlyLinearCollapse.tendsto_tangVel`, `IsNearlyLinearCollapse.tendsto_relVel`.

## Source correspondence

Corresponds to `main.tex`, Section 4.1 (lines 966–1101):
`\label{DEFINSS3.4CollapseLineair}`, and `\label{PROPOSS3.4CLineConveTangt}`.

## Formalization Notes

- In `\label{PROPOSS3.4CLineConveNorma}` (`main.tex`, line 1064), the Duhamel sum bounds the
  $\tau_k$ contribution without proving exponential decay of $\tau_k$; we derive the exponential
  decay rate `max ((1 + r) / 2 * |⟪ω₁Bar, ω₂Bar⟫|) r` directly from `collisionMap_eta₁_collSpec`
  and `collisionMap_eta₂_collSpec`.
-/

public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace
open Filter

/-! ### 1. Nearly-linear collapse definition, accessors, and limit geometry -/

section NearlyLinearDefinition

variable {d : ℕ}

/-- Nearly-linear inelastic collapse: an inelastic collapse
whose collision sequence eventually alternates between `(0, 1)` and `(0, 2)`. -/
def IsNearlyLinearCollapse (r : ℝ) (z : ℝ → ThreeBodyState d) (τStar : ℝ)
    (t : ℕ → ℝ) (p : ℕ → Pair) : Prop :=
  IsInelasticCollapse r z τStar t p ∧
    ∃ N : ℕ, ∀ k : ℕ, p (N + 2 * k) = .p01 ∧ p (N + 2 * k + 1) = .p02

/-- Characterization of `IsNearlyLinearCollapse`. -/
theorem isNearlyLinearCollapse_def (r : ℝ) (z : ℝ → ThreeBodyState d) (τStar : ℝ)
    (t : ℕ → ℝ) (p : ℕ → Pair) :
    IsNearlyLinearCollapse r z τStar t p ↔
      IsInelasticCollapse r z τStar t p ∧
        ∃ N : ℕ, ∀ k : ℕ, p (N + 2 * k) = .p01 ∧ p (N + 2 * k + 1) = .p02 :=
  Iff.rfl

namespace IsNearlyLinearCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- Underlying `IsInelasticCollapse` of a nearly-linear collapse. -/
theorem collapse (h : IsNearlyLinearCollapse r z τStar t p) :
    IsInelasticCollapse r z τStar t p := h.1

/-- Eventually 2-periodic alternating tail `.p01`, `.p02` of `p`. -/
theorem eventually_alternating (h : IsNearlyLinearCollapse r z τStar t p) :
    ∃ N : ℕ, ∀ k : ℕ, p (N + 2 * k) = .p01 ∧ p (N + 2 * k + 1) = .p02 := h.2

/-- Pair `(0, 1)` collides infinitely often in a nearly-linear collapse. -/
theorem infCollides_p01 (h : IsNearlyLinearCollapse r z τStar t p) : infCollides p .p01 :=
  let ⟨N, hp⟩ := h.eventually_alternating
  fun M ↦ ⟨N + 2 * M, by omega, (hp M).1⟩

/-- Pair `(0, 2)` collides infinitely often in a nearly-linear collapse. -/
theorem infCollides_p02 (h : IsNearlyLinearCollapse r z τStar t p) : infCollides p .p02 :=
  let ⟨N, hp⟩ := h.eventually_alternating
  fun M ↦ ⟨N + 2 * M + 1, by omega, (hp M).2⟩

/-- Pair `(1, 2)` collides only finitely many times in a nearly-linear collapse. -/
theorem not_infCollides_p12 (h : IsNearlyLinearCollapse r z τStar t p) :
    ¬ infCollides p .p12 := by
  intro hinf
  rcases h.eventually_alternating with ⟨N, hp⟩
  rcases hinf N with ⟨m, hm, hpm⟩
  rcases Nat.even_or_odd (m - N) with ⟨k, _⟩ | ⟨k, _⟩
  · rw [show m = N + 2 * k by omega, (hp k).1] at hpm; exact absurd hpm (by decide)
  · rw [show m = N + 2 * k + 1 by omega, (hp k).2] at hpm; exact absurd hpm (by decide)

/-- Every nearly-linear collapse has finite maximal collision gaps. -/
theorem hasFiniteMaxGaps (h : IsNearlyLinearCollapse r z τStar t p) : HasFiniteMaxGaps p :=
  h.collapse.hasFiniteMaxGaps_of_not_all_infCollides
    (fun hall ↦ h.not_infCollides_p12 (hall .p12))

/-- Swapping particles `1` and `2` preserves `IsNearlyLinearCollapse` by shifting the alternating
tail by one index. -/
theorem perm_swap (h : IsNearlyLinearCollapse r z τStar t p) :
    IsNearlyLinearCollapse r (fun s ↦ (z s).perm (Equiv.swap 1 2)) τStar t
      (fun n ↦ (p n).mapPerm (Equiv.swap 1 2)) := by
  rcases h with ⟨hc, N, hp⟩
  refine ⟨hc.perm (Equiv.swap 1 2), N + 1, fun k ↦ ⟨?_, ?_⟩⟩
  · dsimp only; rw [show N + 1 + 2 * k = N + 2 * k + 1 by omega, (hp k).2]; rfl
  · dsimp only; rw [show N + 1 + 2 * k + 1 = N + 2 * (k + 1) by omega, (hp (k + 1)).1]; rfl

/-- Limit geometry of a nearly-linear collapse. -/
theorem limit_geometry (h : IsNearlyLinearCollapse r z τStar t p) :
    ∃ ω₁Bar ω₂Bar : EuclideanSpace ℝ (Fin d),
      ‖ω₁Bar‖ = 1 ∧ ‖ω₂Bar‖ = 1 ∧
      Tendsto (fun n ↦ contactDir (z (t n)).pos 0 1) atTop (nhds ω₁Bar) ∧
      Tendsto (fun n ↦ contactDir (z (t n)).pos 0 2) atTop (nhds ω₂Bar) ∧
      Tendsto (fun n ↦ ‖(z (t n)).pos 1 - (z (t n)).pos 0‖ - 1) atTop (nhds 0) ∧
      Tendsto (fun n ↦ ‖(z (t n)).pos 2 - (z (t n)).pos 0‖ - 1) atTop (nhds 0) :=
  h.collapse.tendsto_angles_and_spectator_dist_zero h.infCollides_p01 h.infCollides_p02

end IsNearlyLinearCollapse

/-- Whenever not all three pairs collide infinitely often in an inelastic collapse, some particle
relabeling yields a nearly-linear collapse. -/
theorem exists_perm_isNearlyLinearCollapse_of_not_all_infCollides {d : ℕ} {r τStar : ℝ}
    {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}
    (h : IsInelasticCollapse r z τStar t p) (hnot : ¬ ∀ q : Pair, infCollides p q) :
    ∃ σ : Equiv.Perm (Fin 3),
      IsNearlyLinearCollapse r (fun s ↦ (z s).perm σ) τStar t (fun n ↦ (p n).mapPerm σ) := by
  rcases h.collapse_order_classification with hall | ⟨σ, N, hp⟩
  · exact absurd hall hnot
  · exact ⟨σ, h.perm σ, N, hp⟩

end NearlyLinearDefinition

/-! ### 2. Exponential decay of normal velocities and convergence of tangential velocities -/

section VelocityConvergence

variable {d : ℕ}

private noncomputable def altState (z : ℝ → ThreeBodyState d) (t : ℕ → ℝ) (N m : ℕ) :
    CollisionState d :=
  if Even m then CollisionState.ofState (z (t (N + m)))
  else CollisionState.ofState ((z (t (N + m))).perm (Equiv.swap 1 2))

private lemma altState_even {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {N m : ℕ} (hm : Even m) :
    altState z t N m = CollisionState.ofState (z (t (N + m))) := by
  simp [altState, hm]

private lemma altState_odd {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {N m : ℕ} (hm : ¬ Even m) :
    altState z t N m = CollisionState.ofState ((z (t (N + m))).perm (Equiv.swap 1 2)) := by
  simp [altState, hm]

private lemma isNextCollision02_of_flow_p01 {r T : ℝ} {z : ℝ → ThreeBodyState d}
    {t : ℕ → ℝ} {p : ℕ → Pair} (hr : 0 < r) (h : IsHardSphereFlowOn r z T t p) {n : ℕ}
    (hp0 : p n = .p01) (hp1 : p (n + 1) = .p02) :
    (CollisionState.ofState (z (t n))).IsNextCollision02 :=
  ⟨CollisionState.isAdmissible_ofState_of_otherPairsInterior
      (hp0 ▸ h.inContact_at n) (hp0 ▸ h.otherPairsInterior_at n),
    by rw [CollisionState.ofState_eta₁]; simpa [hp0] using h.normalVel_at_pos hr n,
    (flowStep_dt_eq_collisionTime h hp0 hp1).2.1,
    (flowStep_dt_eq_collisionTime h hp0 hp1).2.2⟩

private lemma altState_orbit {r τStar : ℝ} {z : ℝ → ThreeBodyState d}
    {t : ℕ → ℝ} {p : ℕ → Pair} {N : ℕ}
    (h : IsInelasticCollapse r z τStar t p)
    (hp : ∀ k : ℕ, p (N + 2 * k) = .p01 ∧ p (N + 2 * k + 1) = .p02)
    (hsep1 : Tendsto (fun n ↦ ‖(z (t n)).pos 1 - (z (t n)).pos 0‖ - 1) atTop (nhds 0))
    (hsep2 : Tendsto (fun n ↦ ‖(z (t n)).pos 2 - (z (t n)).pos 0‖ - 1) atTop (nhds 0))
    {ω₁Bar ω₂Bar : EuclideanSpace ℝ (Fin d)}
    (hω₁ : Tendsto (fun n ↦ contactDir (z (t n)).pos 0 1) atTop (nhds ω₁Bar))
    (hω₂ : Tendsto (fun n ↦ contactDir (z (t n)).pos 0 2) atTop (nhds ω₂Bar)) :
    (∀ m : ℕ, (altState z t N m).IsNextCollision02) ∧
      (∀ m : ℕ, altState z t N (m + 1) = (collisionMap r (altState z t N m)).swap) ∧
      Tendsto (fun m ↦ (altState z t N m).sep) atTop (nhds 0) ∧
      Tendsto (fun m ↦ -⟪(altState z t N m).ω₁, (altState z t N m).ω₂⟫)
        atTop (nhds (-⟪ω₁Bar, ω₂Bar⟫)) := by
  have hp_even : ∀ m : ℕ, Even m → p (N + m) = .p01 ∧ p (N + m + 1) = .p02 := by
    rintro m ⟨k, rfl⟩; rw [show N + (k + k) = N + 2 * k by omega]; exact hp k
  have hp_odd : ∀ m : ℕ, ¬ Even m → p (N + m) = .p02 ∧ p (N + m + 1) = .p01 := by
    intro m hm; rcases Nat.even_or_odd m with he | ⟨k, rfl⟩
    · exact absurd he hm
    · exact ⟨(hp k).2, by rw [show N + (2 * k + 1) + 1 = N + 2 * (k + 1) by omega]; exact (hp _).1⟩
  have hshift : Tendsto (fun m : ℕ ↦ N + m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩
  have hs0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have hs1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have hs2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, ?_, ?_⟩
  · by_cases hm : Even m
    · rcases hp_even m hm with ⟨hp0, hp1⟩
      rw [altState_even hm]; exact isNextCollision02_of_flow_p01 h.r_pos h.flow hp0 hp1
    · rcases hp_odd m hm with ⟨hp0, hp1⟩
      rw [altState_odd hm]
      exact isNextCollision02_of_flow_p01 h.r_pos (h.flow.perm (Equiv.swap 1 2))
        (by rw [hp0]; rfl) (by rw [hp1]; rfl)
  · by_cases hm : Even m
    · rcases hp_even m hm with ⟨hp0, hp1⟩
      have hm1 : ¬ Even (m + 1) := by rcases hm with ⟨k, rfl⟩; rintro ⟨j, hj⟩; omega
      rw [altState_even hm, altState_odd hm1]
      exact flowStep_eq_collisionMap_swap h.flow hp0 hp1
    · rcases hp_odd m hm with ⟨hp0, hp1⟩
      have hm1 : Even (m + 1) := by
        rcases Nat.even_or_odd m with he | ⟨k, rfl⟩
        · exact absurd he hm
        · exact ⟨k + 1, by omega⟩
      rw [altState_odd hm, altState_even hm1]
      exact flowStep_eq_collisionMap_swap_of_p02 h.flow hp0 hp1
  · have hs1' := hsep1.comp hshift
    have hs2' := hsep2.comp hshift
    rw [Metric.tendsto_atTop] at hs1' hs2' ⊢
    intro ε hε
    rcases hs1' ε hε with ⟨M₁, hM₁⟩
    rcases hs2' ε hε with ⟨M₂, hM₂⟩
    refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
    by_cases he : Even m
    · rw [altState_even he]; simpa [Function.comp_def] using hM₂ m ((le_max_right _ _).trans hm)
    · rw [altState_odd he]
      simpa [Function.comp_def, ThreeBodyState.perm_pos, hs0, hs2] using
        hM₁ m ((le_max_left _ _).trans hm)
  · have hi1 : Tendsto
        (fun m ↦ -⟪contactDir (z (t (N + m))).pos 0 1, contactDir (z (t (N + m))).pos 0 2⟫)
        atTop (nhds (-⟪ω₁Bar, ω₂Bar⟫)) :=
      ((hω₁.comp hshift).inner (hω₂.comp hshift)).neg
    refine hi1.congr fun m ↦ ?_
    by_cases he : Even m
    · rw [altState_even he]; simp
    · rw [altState_odd he]
      have hc1 : contactDir ((z (t (N + m))).perm (Equiv.swap 1 2)).pos 0 1 =
          contactDir (z (t (N + m))).pos 0 2 := by
        simpa [hs0, hs2] using contactDir_perm (Equiv.swap 1 2) (z (t (N + m))) 0 2
      have hc2 : contactDir ((z (t (N + m))).perm (Equiv.swap 1 2)).pos 0 2 =
          contactDir (z (t (N + m))).pos 0 1 := by
        simpa [hs0, hs1] using contactDir_perm (Equiv.swap 1 2) (z (t (N + m))) 0 1
      simp only [CollisionState.ofState_ω₁, CollisionState.ofState_ω₂, hc1, hc2,
        real_inner_comm (contactDir (z (t (N + m))).pos 0 2)]

private lemma altState_u_step {r : ℝ} (hr0 : 0 < r) {c c' : CollisionState d}
    (hc : c.IsNextCollision02) (hc' : c' = (collisionMap r c).swap)
    (hcos : 0 < -⟪c'.ω₁, c'.ω₂⟫) :
    -c'.eta₂ ≤ (1 + r) / 2 * (-⟪c'.ω₁, c'.ω₂⟫) * (1 + c.sep) * (-c.eta₂) := by
  have hω : ⟪(collisionMap r c).ω₂, (collisionMap r c).ω₁⟫ = ⟪c'.ω₁, c'.ω₂⟫ := by
    rw [hc', CollisionState.swap_ω₁, CollisionState.swap_ω₂]
  have hη₁ : (collisionMap r c).eta₁ =
      c.eta₁ / (1 + nextSep c) -
        (1 + r) / 2 * (1 + c.sep) * Real.sqrt (1 - c.zkParam) * (-⟪c'.ω₁, c'.ω₂⟫) * (-c.eta₂) +
        collisionTime c * ‖c.vel₁‖ ^ 2 / (1 + nextSep c) := by
    rw [collisionMap_eta₁_collSpec r hc, hω]
  have hu_eq : -c'.eta₂ = -(collisionMap r c).eta₁ := by rw [hc', CollisionState.swap_eta₂]
  have h1 : 0 < 1 + nextSep c := by linarith [nextSep_pos hc]
  have hrem_nn : 0 ≤ c.eta₁ / (1 + nextSep c) +
      collisionTime c * ‖c.vel₁‖ ^ 2 / (1 + nextSep c) :=
    add_nonneg (div_nonneg hc.eta₁_pos.le h1.le)
      (div_nonneg (mul_nonneg (collisionTime_pos hc).le (sq_nonneg _)) h1.le)
  have hsqrt_le : Real.sqrt (1 - c.zkParam) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith [CollisionState.zkParam_nonneg hc.sep_pos.le]
  have hsep_nn : 0 ≤ 1 + c.sep := by linarith [hc.sep_pos]
  have hu_nn : 0 ≤ -c.eta₂ := (neg_pos.mpr hc.eta₂_neg).le
  have h1r_nn : 0 ≤ (1 + r) / 2 := by linarith
  calc -c'.eta₂
      ≤ (1 + r) / 2 * (1 + c.sep) * Real.sqrt (1 - c.zkParam) * (-⟪c'.ω₁, c'.ω₂⟫) *
          (-c.eta₂) := by linarith [hu_eq, hη₁, hrem_nn]
    _ ≤ (1 + r) / 2 * (1 + c.sep) * 1 * (-⟪c'.ω₁, c'.ω₂⟫) * (-c.eta₂) := by gcongr
    _ = (1 + r) / 2 * (-⟪c'.ω₁, c'.ω₂⟫) * (1 + c.sep) * (-c.eta₂) := by ring

private lemma altState_v_step {r : ℝ} (hr0 : 0 < r) {c c' : CollisionState d}
    (hc : c.IsNextCollision02) (hc' : c' = (collisionMap r c).swap) :
    c'.eta₁ ≤ r * (1 + c.sep) * (-c.eta₂) := by
  have hsqrt_le : Real.sqrt (1 - c.zkParam) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith [CollisionState.zkParam_nonneg hc.sep_pos.le]
  have hsep_nn : 0 ≤ 1 + c.sep := by linarith [hc.sep_pos]
  have hu_nn : 0 ≤ -c.eta₂ := (neg_pos.mpr hc.eta₂_neg).le
  calc c'.eta₁ = (collisionMap r c).eta₂ := by rw [hc', CollisionState.swap_eta₁]
    _ = r * (1 + c.sep) * Real.sqrt (1 - c.zkParam) * (-c.eta₂) := collisionMap_eta₂_collSpec r hc
    _ ≤ r * (1 + c.sep) * 1 * (-c.eta₂) := by gcongr
    _ = r * (1 + c.sep) * (-c.eta₂) := by ring

private lemma finite_prefix_bound {f : ℕ → ℝ} {q : ℝ} (hq : 0 < q) (K : ℕ) :
    ∃ B > 0, ∀ n < K, f n ≤ B * q ^ n := by
  induction K with
  | zero => exact ⟨1, one_pos, fun _ hn ↦ absurd hn (Nat.not_lt_zero _)⟩
  | succ K ih =>
    rcases ih with ⟨B, hB, hlt⟩
    refine ⟨max B (f K / q ^ K), lt_of_lt_of_le hB (le_max_left _ _), fun n hn ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hnK | rfl
    · exact (hlt n hnK).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq.le n))
    · have hqn : 0 < q ^ n := pow_pos hq n
      calc f n = (f n / q ^ n) * q ^ n := by field_simp [hqn.ne']
        _ ≤ max B (f n / q ^ n) * q ^ n := mul_le_mul_of_nonneg_right (le_max_right _ _) hqn.le

private lemma geom_decay_collisionOrbit {r cosNeg q : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hcos_pos : 0 < cosNeg) (hq : (1 + r) / 2 * cosNeg < q) {c : ℕ → CollisionState d}
    (hc : ∀ m, (c m).IsNextCollision02) (hstep : ∀ m, c (m + 1) = (collisionMap r (c m)).swap)
    (hsep : Tendsto (fun m ↦ (c m).sep) atTop (nhds 0))
    (hcos : Tendsto (fun m ↦ -⟪(c m).ω₁, (c m).ω₂⟫) atTop (nhds cosNeg)) :
    ∃ C > 0, ∀ m : ℕ, -(c m).eta₂ ≤ C * q ^ m ∧ (c m).eta₁ ≤ C * q ^ m := by
  have hq_pos : 0 < q := lt_of_le_of_lt (mul_nonneg (by linarith) hcos_pos.le) hq
  have hsep1 : Tendsto (fun m ↦ 1 + (c m).sep) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hsep
  have hf₁ : Tendsto (fun m ↦ (1 + r) / 2 * (-⟪(c (m + 1)).ω₁, (c (m + 1)).ω₂⟫) *
      (1 + (c m).sep)) atTop (nhds ((1 + r) / 2 * cosNeg)) := by
    simpa using ((hcos.comp (tendsto_add_atTop_nat 1)).const_mul ((1 + r) / 2)).mul hsep1
  have hf₂ : Tendsto (fun m ↦ r * (1 + (c m).sep)) atTop (nhds r) := by
    simpa using hsep1.const_mul r
  have hev := eventually_atTop.mp <|
    ((hcos.comp (tendsto_add_atTop_nat 1)).eventually (Ioi_mem_nhds hcos_pos)).and
      (((hf₁.eventually (Iio_mem_nhds hq)).mono fun _ h ↦ h.le).and
        ((hf₂.eventually (Iio_mem_nhds hr1)).mono fun _ h ↦ h.le))
  rcases hev with ⟨M, hM⟩
  have hu_step : ∀ m ≥ M, -(c (m + 1)).eta₂ ≤ q * (-(c m).eta₂) := fun m hm ↦ by
    rcases hM m hm with ⟨hc_pos, hf1_le, _⟩
    exact (altState_u_step hr0 (hc m) (hstep m) hc_pos).trans
      (mul_le_mul_of_nonneg_right hf1_le (neg_pos.mpr (hc m).eta₂_neg).le)
  have hv_step : ∀ m ≥ M, (c (m + 1)).eta₁ ≤ -(c m).eta₂ := fun m hm ↦ by
    rcases hM m hm with ⟨_, _, hf2_le⟩
    exact (altState_v_step hr0 (hc m) (hstep m)).trans
      ((mul_le_mul_of_nonneg_right hf2_le (neg_pos.mpr (hc m).eta₂_neg).le).trans_eq
        (one_mul _))
  have hu_pow : ∀ k : ℕ, -(c (M + k)).eta₂ ≤ (-(c M).eta₂) * q ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc -(c (M + (k + 1))).eta₂ = -(c ((M + k) + 1)).eta₂ := by ring_nf
        _ ≤ q * (-(c (M + k)).eta₂) := hu_step (M + k) (by omega)
        _ ≤ q * ((-(c M).eta₂) * q ^ k) := mul_le_mul_of_nonneg_left ih hq_pos.le
        _ = (-(c M).eta₂) * q ^ (k + 1) := by rw [pow_succ]; ring
  rcases finite_prefix_bound (f := fun m ↦ max (-(c m).eta₂) (c m).eta₁) hq_pos (M + 1) with
    ⟨B, hB, hB_lt⟩
  let uM := -(c M).eta₂
  let C : ℝ := max B (max (uM / q ^ M) (uM / q ^ (M + 1)))
  refine ⟨C, lt_of_lt_of_le hB (le_max_left _ _), fun m ↦ ?_⟩
  have hmax : max (-(c m).eta₂) (c m).eta₁ ≤ C * q ^ m := by
    by_cases hm : m < M + 1
    · exact (hB_lt m hm).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq_pos.le _))
    · have hqM : 0 < q ^ M := pow_pos hq_pos M
      have hqM1 : 0 < q ^ (M + 1) := pow_pos hq_pos (M + 1)
      have hm1 : M + (m - M) = m := by omega
      have hm2 : (M + 1) + (m - M - 1) = m := by omega
      have h1 : -(c m).eta₂ ≤ C * q ^ m := by
        calc -(c m).eta₂ = -(c (M + (m - M))).eta₂ := by rw [hm1]
          _ ≤ uM * q ^ (m - M) := hu_pow (m - M)
          _ = (uM / q ^ M) * (q ^ M * q ^ (m - M)) := by field_simp [hqM.ne']
          _ = (uM / q ^ M) * q ^ m := by rw [← pow_add, hm1]
          _ ≤ C * q ^ m := mul_le_mul_of_nonneg_right
              ((le_max_left _ _).trans (le_max_right _ _)) (pow_nonneg hq_pos.le _)
      have h2 : (c m).eta₁ ≤ C * q ^ m := by
        calc (c m).eta₁ = (c ((M + (m - M - 1)) + 1)).eta₁ := by congr 2; omega
          _ ≤ -(c (M + (m - M - 1))).eta₂ := hv_step (M + (m - M - 1)) (by omega)
          _ ≤ uM * q ^ (m - M - 1) := hu_pow (m - M - 1)
          _ = (uM / q ^ (M + 1)) * (q ^ (M + 1) * q ^ (m - M - 1)) := by field_simp [hqM1.ne']
          _ = (uM / q ^ (M + 1)) * q ^ m := by rw [← pow_add, hm2]
          _ ≤ C * q ^ m := mul_le_mul_of_nonneg_right
              ((le_max_right _ _).trans (le_max_right _ _)) (pow_nonneg hq_pos.le _)
      exact max_le h1 h2
  exact ⟨(le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax⟩

private lemma altState_normalVel_max_le {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {N m : ℕ}
    (hc : (altState z t N m).IsNextCollision02) :
    max |normalVel (z (t (N + m))) 0 1| |normalVel (z (t (N + m))) 0 2| ≤
      max (-(altState z t N m).eta₂) (altState z t N m).eta₁ := by
  have h1 : 0 < (altState z t N m).eta₁ := hc.eta₁_pos
  have h2 : 0 < -(altState z t N m).eta₂ := neg_pos.mpr hc.eta₂_neg
  have hs0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have hs1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have hs2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  by_cases hm : Even m
  · have hv : normalVel (z (t (N + m))) 0 1 = (altState z t N m).eta₁ := by
      rw [altState_even hm, CollisionState.ofState_eta₁]
    have hu : normalVel (z (t (N + m))) 0 2 = -(-(altState z t N m).eta₂) := by
      rw [altState_even hm, CollisionState.ofState_eta₂, neg_neg]
    rw [hv, hu, abs_of_pos h1, abs_neg, abs_of_pos h2, max_comm]
  · have hu : normalVel (z (t (N + m))) 0 1 = -(-(altState z t N m).eta₂) := by
      rw [altState_odd hm, CollisionState.ofState_eta₂, neg_neg]
      have heq := normalVel_perm (Equiv.swap 1 2) (z (t (N + m))) 0 1
      rw [hs0, hs1] at heq; exact heq.symm
    have hv : normalVel (z (t (N + m))) 0 2 = (altState z t N m).eta₁ := by
      rw [altState_odd hm, CollisionState.ofState_eta₁]
      have heq := normalVel_perm (Equiv.swap 1 2) (z (t (N + m))) 0 2
      rw [hs0, hs2] at heq; exact heq.symm
    rw [hu, hv, abs_neg, abs_of_pos h2, abs_of_pos h1]

private lemma normalVel_decay_of_orbit {r τStar q : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ}
    {p : ℕ → Pair} (h : IsNearlyLinearCollapse r z τStar t p) (N : ℕ)
    (hp : ∀ k : ℕ, p (N + 2 * k) = .p01 ∧ p (N + 2 * k + 1) = .p02)
    (hsep1 : Tendsto (fun n ↦ ‖(z (t n)).pos 1 - (z (t n)).pos 0‖ - 1) atTop (nhds 0))
    (hsep2 : Tendsto (fun n ↦ ‖(z (t n)).pos 2 - (z (t n)).pos 0‖ - 1) atTop (nhds 0))
    {ω₁Bar ω₂Bar : EuclideanSpace ℝ (Fin d)}
    (hω₁ : Tendsto (fun n ↦ contactDir (z (t n)).pos 0 1) atTop (nhds ω₁Bar))
    (hω₂ : Tendsto (fun n ↦ contactDir (z (t n)).pos 0 2) atTop (nhds ω₂Bar))
    (hneg_pos : 0 < -⟪ω₁Bar, ω₂Bar⟫) (hq_alpha : (1 + r) / 2 * (-⟪ω₁Bar, ω₂Bar⟫) < q) :
    ∃ C > 0, ∀ n : ℕ,
      |normalVel (z (t n)) 0 1| ≤ C * q ^ n ∧ |normalVel (z (t n)) 0 2| ≤ C * q ^ n := by
  have hr0 : 0 < r := h.collapse.r_pos
  have hq_pos : 0 < q := lt_of_le_of_lt (mul_nonneg (by linarith) hneg_pos.le) hq_alpha
  rcases altState_orbit h.collapse hp hsep1 hsep2 hω₁ hω₂ with
    ⟨hc_next, hc_step, hsep_tend, hinner_tend⟩
  rcases geom_decay_collisionOrbit hr0 h.collapse.r_lt_one hneg_pos hq_alpha hc_next hc_step
    hsep_tend hinner_tend with ⟨C₀, _, hdecay⟩
  rcases finite_prefix_bound (f := fun n ↦
      max |normalVel (z (t n)) 0 1| |normalVel (z (t n)) 0 2|) hq_pos N with ⟨B, hB, hB_lt⟩
  let C : ℝ := max B (C₀ / q ^ N)
  refine ⟨C, lt_of_lt_of_le hB (le_max_left _ _), fun n ↦ ?_⟩
  have hbound : max |normalVel (z (t n)) 0 1| |normalVel (z (t n)) 0 2| ≤ C * q ^ n := by
    by_cases hn : n < N
    · exact (hB_lt n hn).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq_pos.le _))
    · have hNm : N + (n - N) = n := by omega
      have hqN : 0 < q ^ N := pow_pos hq_pos N
      calc max |normalVel (z (t n)) 0 1| |normalVel (z (t n)) 0 2|
          = max |normalVel (z (t (N + (n - N)))) 0 1| |normalVel (z (t (N + (n - N)))) 0 2| := by
            rw [hNm]
        _ ≤ max (-(altState z t N (n - N)).eta₂) (altState z t N (n - N)).eta₁ :=
            altState_normalVel_max_le (hc_next (n - N))
        _ ≤ C₀ * q ^ (n - N) := max_le (hdecay (n - N)).1 (hdecay (n - N)).2
        _ = (C₀ / q ^ N) * (q ^ N * q ^ (n - N)) := by field_simp [hqN.ne']
        _ = (C₀ / q ^ N) * q ^ n := by rw [← pow_add, hNm]
        _ ≤ C * q ^ n := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hq_pos.le _)
  exact ⟨(le_max_left _ _).trans hbound, (le_max_right _ _).trans hbound⟩

namespace IsNearlyLinearCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- Lower bound `4 * √r / (1 + r) ≤ -⟪ω₁Bar, ω₂Bar⟫` on the limiting contact cosine of any
nearly-linear collapse (`\eqref{EQUATSS3.4ZKCl1CondiExist}`). -/
theorem neg_inner_limit_ge (h : IsNearlyLinearCollapse r z τStar t p)
    {ω₁Bar ω₂Bar : EuclideanSpace ℝ (Fin d)}
    (hω₁ : Tendsto (fun n ↦ contactDir (z (t n)).pos 0 1) atTop (nhds ω₁Bar))
    (hω₂ : Tendsto (fun n ↦ contactDir (z (t n)).pos 0 2) atTop (nhds ω₂Bar)) :
    4 * Real.sqrt r / (1 + r) ≤ -⟪ω₁Bar, ω₂Bar⟫ :=
  four_mul_sqrt_div_le_neg_inner_of_alternating_collapse h.collapse h.eventually_alternating
    hω₁ hω₂

/-- Exponential decay of the normal relative velocities. -/
theorem exponential_decay_normalVel (h : IsNearlyLinearCollapse r z τStar t p)
    {ω₁Bar ω₂Bar : EuclideanSpace ℝ (Fin d)}
    (hω₁ : Tendsto (fun n ↦ contactDir (z (t n)).pos 0 1) atTop (nhds ω₁Bar))
    (hω₂ : Tendsto (fun n ↦ contactDir (z (t n)).pos 0 2) atTop (nhds ω₂Bar)) :
    Tendsto (fun n ↦ normalVel (z (t n)) 0 1) atTop (nhds 0) ∧
      Tendsto (fun n ↦ normalVel (z (t n)) 0 2) atTop (nhds 0) ∧
      max ((1 + r) / 2 * |⟪ω₁Bar, ω₂Bar⟫|) r < 1 ∧
      ∀ q : ℝ, max ((1 + r) / 2 * |⟪ω₁Bar, ω₂Bar⟫|) r < q →
        ∃ C > 0, ∀ n : ℕ,
          |normalVel (z (t n)) 0 1| ≤ C * q ^ n ∧
          |normalVel (z (t n)) 0 2| ≤ C * q ^ n := by
  rcases h.limit_geometry with ⟨u₁, u₂, hu₁, hu₂, htu₁, htu₂, hsep1, hsep2⟩
  have hn₁ : ‖ω₁Bar‖ = 1 := (tendsto_nhds_unique hω₁ htu₁) ▸ hu₁
  have hn₂ : ‖ω₂Bar‖ = 1 := (tendsto_nhds_unique hω₂ htu₂) ▸ hu₂
  have habs_le : |⟪ω₁Bar, ω₂Bar⟫| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [hn₁, hn₂, mul_one])
  have hr0 : 0 < r := h.collapse.r_pos
  have hr1 : r < 1 := h.collapse.r_lt_one
  have h1r_nn : 0 ≤ (1 + r) / 2 := by linarith only [hr0]
  have hrate_lt : max ((1 + r) / 2 * |⟪ω₁Bar, ω₂Bar⟫|) r < 1 := by
    have hm : (1 + r) / 2 * |⟪ω₁Bar, ω₂Bar⟫| ≤ (1 + r) / 2 := by
      simpa using mul_le_mul_of_nonneg_left habs_le h1r_nn
    exact max_lt (by linarith only [hr1, hm]) hr1
  have h4 : 0 < 4 * Real.sqrt r / (1 + r) := by positivity
  have hneg_pos : 0 < -⟪ω₁Bar, ω₂Bar⟫ := lt_of_lt_of_le h4 (h.neg_inner_limit_ge hω₁ hω₂)
  have habs_eq : |⟪ω₁Bar, ω₂Bar⟫| = -⟪ω₁Bar, ω₂Bar⟫ := by
    rw [← abs_neg]; exact abs_of_pos hneg_pos
  have hη₁ : Tendsto (fun n ↦ normalVel (z (t n)) 0 1) atTop (nhds 0) := by
    simpa using h.collapse.tendsto_postCollision_normalVel_zero_of_gap
      (h.hasFiniteMaxGaps .p01 h.infCollides_p01)
  have hη₂ : Tendsto (fun n ↦ normalVel (z (t n)) 0 2) atTop (nhds 0) := by
    simpa using h.collapse.tendsto_postCollision_normalVel_zero_of_gap
      (h.hasFiniteMaxGaps .p02 h.infCollides_p02)
  refine ⟨hη₁, hη₂, hrate_lt, fun q hq ↦ ?_⟩
  rcases h.eventually_alternating with ⟨N, hp⟩
  exact normalVel_decay_of_orbit h N hp hsep1 hsep2 hω₁ hω₂ hneg_pos
    (by rw [← habs_eq]; exact lt_of_le_of_lt (le_max_left _ _) hq)

/-- Absolute summability of the normal relative velocities along any nearly-linear collapse. -/
theorem summable_abs_normalVel (h : IsNearlyLinearCollapse r z τStar t p) :
    Summable (fun n ↦ |normalVel (z (t n)) 0 1|) ∧
      Summable (fun n ↦ |normalVel (z (t n)) 0 2|) := by
  rcases h.limit_geometry with ⟨ω₁Bar, ω₂Bar, _, _, hω₁, hω₂, _, _⟩
  rcases h.exponential_decay_normalVel hω₁ hω₂ with ⟨_, _, hrate, hex⟩
  let q : ℝ := (max ((1 + r) / 2 * |⟪ω₁Bar, ω₂Bar⟫|) r + 1) / 2
  have hrate_nn : 0 ≤ max ((1 + r) / 2 * |⟪ω₁Bar, ω₂Bar⟫|) r :=
    le_max_of_le_right h.collapse.r_pos.le
  have hq_gt : max ((1 + r) / 2 * |⟪ω₁Bar, ω₂Bar⟫|) r < q := by dsimp only [q]; linarith
  rcases hex q hq_gt with ⟨C, _, hC⟩
  have hgeom : Summable (fun n : ℕ ↦ C * q ^ n) :=
    (summable_geometric_of_lt_one (hrate_nn.trans hq_gt.le)
      (by dsimp only [q]; linarith)).mul_left C
  exact ⟨Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ (hC n).1) hgeom,
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ (hC n).2) hgeom⟩

end IsNearlyLinearCollapse

private lemma norm_unit_sub_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : E} (hu : 1 ≤ ‖u‖) (hw : 1 ≤ ‖w‖) : ‖‖u‖⁻¹ • u - ‖w‖⁻¹ • w‖ ≤ 2 * ‖u - w‖ := by
  have h1 : ‖u‖⁻¹ • u - ‖w‖⁻¹ • w = ‖u‖⁻¹ • (u - w) + (‖u‖⁻¹ - ‖w‖⁻¹) • w := by
    rw [smul_sub, sub_smul]; abel
  have h2 : |‖u‖⁻¹ - ‖w‖⁻¹| * ‖w‖ ≤ ‖u - w‖ := by
    have hu0 : 0 < ‖u‖ := by linarith
    have hw0 : 0 < ‖w‖ := by linarith
    have hid : |‖u‖⁻¹ - ‖w‖⁻¹| * ‖w‖ = |‖w‖ - ‖u‖| / ‖u‖ := by
      rw [inv_sub_inv hu0.ne' hw0.ne', abs_div, abs_mul, abs_of_pos hu0, abs_of_pos hw0]
      field_simp [hw0.ne']
    rw [hid, div_le_iff₀ hu0]
    exact (abs_norm_sub_norm_le w u).trans
      (by rw [norm_sub_rev]; exact le_mul_of_one_le_right (norm_nonneg _) hu)
  calc ‖‖u‖⁻¹ • u - ‖w‖⁻¹ • w‖
      ≤ ‖‖u‖⁻¹ • (u - w)‖ + ‖(‖u‖⁻¹ - ‖w‖⁻¹) • w‖ := h1 ▸ norm_add_le _ _
    _ = ‖u‖⁻¹ * ‖u - w‖ + |‖u‖⁻¹ - ‖w‖⁻¹| * ‖w‖ := by simp [norm_smul]
    _ ≤ 1 * ‖u - w‖ + ‖u - w‖ := by gcongr; exact inv_le_one_of_one_le₀ hu
    _ = 2 * ‖u - w‖ := by ring

private lemma norm_tangVel_freeFlow_sub_le {z₀ : ThreeBodyState d} (hz₀ : z₀ ∈ phaseSpace d)
    {τ : ℝ} (hτ : 0 ≤ τ) (hfree : freeFlow τ z₀ ∈ phaseSpace d) {j : Fin 3} (hj : j ≠ 0) :
    ‖tangVel (freeFlow τ z₀) 0 j - tangVel z₀ 0 j‖ ≤ 4 * ‖z₀.vel j - z₀.vel 0‖ ^ 2 * τ := by
  let ω₀ := contactDir z₀.pos 0 j
  let ω₁ := contactDir (freeFlow τ z₀).pos 0 j
  let W := z₀.vel j - z₀.vel 0
  have hz0_sep := (mem_phaseSpace_iff.mp hz₀) j 0 hj
  have hfree_sep := (mem_phaseSpace_iff.mp hfree) j 0 hj
  have hω₀ : ‖ω₀‖ = 1 := norm_contactDir_of_ne (sub_ne_zero.mp (norm_pos_iff.mp (by linarith)))
  have hω₁ : ‖ω₁‖ = 1 := norm_contactDir_of_ne (sub_ne_zero.mp (norm_pos_iff.mp (by linarith)))
  have hpos_sub :
      ((freeFlow τ z₀).pos j - (freeFlow τ z₀).pos 0) - (z₀.pos j - z₀.pos 0) = τ • W := by
    simp only [freeFlow_pos, W]; module
  have hω_sub : ‖ω₀ - ω₁‖ ≤ 2 * (τ * ‖W‖) := by
    rw [norm_sub_rev]
    dsimp only [ω₁, ω₀]; rw [contactDir_def, contactDir_def]
    exact (norm_unit_sub_unit_le hfree_sep hz0_sep).trans_eq
      (by rw [hpos_sub, norm_smul, Real.norm_of_nonneg hτ])
  have hdiff_eq : tangVel (freeFlow τ z₀) 0 j - tangVel z₀ 0 j =
      ⟪W, ω₀ - ω₁⟫ • ω₀ + ⟪W, ω₁⟫ • (ω₀ - ω₁) := by
    rw [tangVel_def, tangVel_def, freeFlow_vel, normalVel_def, normalVel_def, freeFlow_vel]
    change (W - ⟪W, ω₁⟫ • ω₁) - (W - ⟪W, ω₀⟫ • ω₀) = _
    rw [inner_sub_right, sub_smul, smul_sub]; module
  calc ‖tangVel (freeFlow τ z₀) 0 j - tangVel z₀ 0 j‖
      ≤ ‖⟪W, ω₀ - ω₁⟫ • ω₀‖ + ‖⟪W, ω₁⟫ • (ω₀ - ω₁)‖ := hdiff_eq ▸ norm_add_le _ _
    _ = |⟪W, ω₀ - ω₁⟫| * ‖ω₀‖ + |⟪W, ω₁⟫| * ‖ω₀ - ω₁‖ := by simp [norm_smul]
    _ ≤ (‖W‖ * ‖ω₀ - ω₁‖) * 1 + (‖W‖ * ‖ω₁‖) * ‖ω₀ - ω₁‖ := by
        gcongr <;> [exact abs_real_inner_le_norm _ _; rw [hω₀]; exact abs_real_inner_le_norm _ _]
    _ = 2 * ‖W‖ * ‖ω₀ - ω₁‖ := by rw [hω₁, mul_one]; ring
    _ ≤ 2 * ‖W‖ * (2 * (τ * ‖W‖)) := by gcongr
    _ = 4 * ‖W‖ ^ 2 * τ := by ring

private lemma norm_tangVel_binaryCollision_sub_le {r : ℝ} (hr0 : 0 ≤ r)
    {z : ThreeBodyState d} (hz : z ∈ phaseSpace d) {a b j : Fin 3} (hab : a ≠ b) (hj : j ≠ 0) :
    ‖tangVel (binaryCollision r a b z) 0 j - tangVel z 0 j‖ ≤ (1 + r) * |normalVel z a b| := by
  let ω := contactDir z.pos 0 j
  have hω : ‖ω‖ = 1 := norm_contactDir_of_ne
    (sub_ne_zero.mp (norm_pos_iff.mp (by linarith [(mem_phaseSpace_iff.mp hz) j 0 hj])))
  let dW := ((binaryCollision r a b z).vel j - (binaryCollision r a b z).vel 0) -
    (z.vel j - z.vel 0)
  have hproj : tangVel (binaryCollision r a b z) 0 j - tangVel z 0 j = dW - ⟪dW, ω⟫ • ω := by
    rw [tangVel_def, tangVel_def, binaryCollision_pos, normalVel_def, normalVel_def,
      binaryCollision_pos]
    simp only [dW, ω, inner_sub_left, sub_smul]; module
  have hproj_norm : ‖dW - ⟪dW, ω⟫ • ω‖ ≤ ‖dW‖ := by
    have hsq : ‖dW - ⟪dW, ω⟫ • ω‖ ^ 2 = ‖dW‖ ^ 2 - ⟪dW, ω⟫ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, hω, Real.norm_eq_abs, mul_one, sq_abs,
        inner_smul_right]; ring
    nlinarith [sq_nonneg ⟪dW, ω⟫, norm_nonneg (dW - ⟪dW, ω⟫ • ω), norm_nonneg dW]
  let imp := ((1 + r) / 2 * normalVel z a b) • contactDir z.pos a b
  have himp_norm : ‖imp‖ ≤ (1 + r) / 2 * |normalVel z a b| := by
    have hab_pos : z.pos b ≠ z.pos a :=
      sub_ne_zero.mp (norm_pos_iff.mp (by linarith [(mem_phaseSpace_iff.mp hz) b a hab.symm]))
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith),
      norm_contactDir_of_ne hab_pos, mul_one]
  have hvel_sub : ∀ k : Fin 3, ‖(binaryCollision r a b z).vel k - z.vel k‖ ≤ ‖imp‖ := fun k ↦ by
    by_cases hka : k = a
    · subst hka; rw [binaryCollision_vel_fst, add_sub_cancel_left]
    · by_cases hkb : k = b
      · subst hkb; rw [binaryCollision_vel_snd r hab, sub_sub_cancel_left, norm_neg]
      · rw [binaryCollision_vel_of_ne r hka hkb, sub_self, norm_zero]; exact norm_nonneg _
  have hdW_sub : dW = ((binaryCollision r a b z).vel j - z.vel j) -
      ((binaryCollision r a b z).vel 0 - z.vel 0) := by dsimp only [dW]; module
  calc ‖tangVel (binaryCollision r a b z) 0 j - tangVel z 0 j‖
      ≤ ‖dW‖ := hproj ▸ hproj_norm
    _ ≤ ‖(binaryCollision r a b z).vel j - z.vel j‖ +
          ‖(binaryCollision r a b z).vel 0 - z.vel 0‖ := hdW_sub ▸ norm_sub_le _ _
    _ ≤ (1 + r) * |normalVel z a b| := by linarith [hvel_sub j, hvel_sub 0]

namespace IsNearlyLinearCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

private lemma summable_tangVel_step_norm_of_ne (h : IsNearlyLinearCollapse r z τStar t p)
    {j : Fin 3} (hj : j ≠ 0) :
    Summable (fun n ↦ ‖tangVel (z (t (n + 1))) 0 j - tangVel (z (t n)) 0 j‖) := by
  rcases h.eventually_alternating with ⟨N, hp⟩
  rcases h.summable_abs_normalVel with ⟨hsum1, hsum2⟩
  let E := totalKineticEnergy (z 0)
  have hsum_shift : Summable (fun m ↦
      (32 * E) * (t (m + N + 1) - t (m + N)) +
        ((1 + r) / r) * (|normalVel (z (t (m + N + 1))) 0 1| +
          |normalVel (z (t (m + N + 1))) 0 2|)) := by
    have hdt' : Summable (fun m ↦ t (m + N + 1) - t (m + N)) := by
      simpa using (summable_nat_add_iff N).mpr h.collapse.summable_step_dt
    have hn1 : Summable (fun m ↦ |normalVel (z (t (m + N + 1))) 0 1|) := by
      simpa [Nat.add_assoc] using (summable_nat_add_iff (N + 1)).mpr hsum1
    have hn2 : Summable (fun m ↦ |normalVel (z (t (m + N + 1))) 0 2|) := by
      simpa [Nat.add_assoc] using (summable_nat_add_iff (N + 1)).mpr hsum2
    exact (hdt'.mul_left (32 * E)).add ((hn1.add hn2).mul_left ((1 + r) / r))
  refine (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun m ↦ ?_) hsum_shift)
  let n := m + N
  have hstep := ((isHardSphereFlowOn_def _ _ _ _ _).mp h.collapse.flow).2.2.2.2.2.2.2.2.2 n
  have hdt : 0 ≤ t (n + 1) - t n :=
    sub_nonneg.mpr (h.collapse.strictMono_t (Nat.lt_succ_self n)).le
  have hpre_mem : preCollisionState z t n ∈ phaseSpace d :=
    mem_phaseSpace_of_inContact_otherPairsInterior hstep.1 hstep.2.1
  have hfree : ‖tangVel (preCollisionState z t n) 0 j - tangVel (z (t n)) 0 j‖ ≤
      (32 * E) * (t (n + 1) - t n) := by
    rw [preCollisionState_def]
    have hb := norm_tangVel_freeFlow_sub_le (h.collapse.flow.mem_phaseSpace_at n) hdt
      (by simpa [preCollisionState_def] using hpre_mem) hj
    have hv : ‖(z (t n)).vel j - (z (t n)).vel 0‖ ^ 2 ≤ 8 * E := by
      have hv_rel : ‖(z (t n)).vel j - (z (t n)).vel 0‖ ≤ 2 * Real.sqrt (2 * E) :=
        (norm_sub_le _ _).trans (by
          linarith [h.collapse.flow.vel_norm_bound h.collapse.r_mem_Icc n j,
            h.collapse.flow.vel_norm_bound h.collapse.r_mem_Icc n 0])
      have hE : 0 ≤ 2 * E := mul_nonneg two_pos.le (totalKineticEnergy_nonneg (z 0))
      have hnn : 0 ≤ ‖(z (t n)).vel j - (z (t n)).vel 0‖ := norm_nonneg _
      calc ‖(z (t n)).vel j - (z (t n)).vel 0‖ ^ 2 ≤ (2 * Real.sqrt (2 * E)) ^ 2 := by nlinarith
        _ = 8 * E := by rw [mul_pow, Real.sq_sqrt hE]; ring
    calc ‖tangVel (freeFlow (t (n + 1) - t n) (z (t n))) 0 j - tangVel (z (t n)) 0 j‖
        ≤ 4 * ‖(z (t n)).vel j - (z (t n)).vel 0‖ ^ 2 * (t (n + 1) - t n) := hb
      _ ≤ 4 * (8 * E) * (t (n + 1) - t n) := by gcongr
      _ = (32 * E) * (t (n + 1) - t n) := by ring
  have hcol : ‖tangVel (z (t (n + 1))) 0 j - tangVel (preCollisionState z t n) 0 j‖ ≤
      (1 + r) * |normalVel (preCollisionState z t n) (p (n + 1)).fst (p (n + 1)).snd| := by
    rw [hstep.2.2.2]
    exact norm_tangVel_binaryCollision_sub_le h.collapse.r_pos.le hpre_mem
      (p (n + 1)).fst_ne_snd hj
  have hpost : |normalVel (preCollisionState z t n) (p (n + 1)).fst (p (n + 1)).snd| =
      r⁻¹ * |normalVel (z (t (n + 1))) (p (n + 1)).fst (p (n + 1)).snd| := by
    have hnv : normalVel (z (t (n + 1))) (p (n + 1)).fst (p (n + 1)).snd =
        -r * normalVel (preCollisionState z t n) (p (n + 1)).fst (p (n + 1)).snd := by
      rw [hstep.2.2.2, binaryCollision_normalVel]
    rw [hnv, abs_mul, abs_neg, abs_of_pos h.collapse.r_pos]
    field_simp [h.collapse.r_pos.ne']
  have hsum_nv : |normalVel (z (t (n + 1))) (p (n + 1)).fst (p (n + 1)).snd| ≤
      |normalVel (z (t (n + 1))) 0 1| + |normalVel (z (t (n + 1))) 0 2| := by
    rcases Nat.even_or_odd (m + 1) with ⟨k, _⟩ | ⟨k, _⟩
    · rw [show p (n + 1) = .p01 by rw [show n + 1 = N + 2 * k by omega]; exact (hp k).1,
        Pair.fst_p01, Pair.snd_p01]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [show p (n + 1) = .p02 by rw [show n + 1 = N + 2 * k + 1 by omega]; exact (hp k).2,
        Pair.fst_p02, Pair.snd_p02]
      exact le_add_of_nonneg_left (abs_nonneg _)
  have h1r : 0 ≤ 1 + r := by linarith [h.collapse.r_pos]
  have hr_inv : 0 ≤ r⁻¹ := inv_nonneg.mpr h.collapse.r_pos.le
  have hcol' : ‖tangVel (z (t (n + 1))) 0 j - tangVel (preCollisionState z t n) 0 j‖ ≤
      ((1 + r) / r) * (|normalVel (z (t (n + 1))) 0 1| + |normalVel (z (t (n + 1))) 0 2|) :=
    calc ‖tangVel (z (t (n + 1))) 0 j - tangVel (preCollisionState z t n) 0 j‖
        ≤ (1 + r) * (r⁻¹ * |normalVel (z (t (n + 1))) (p (n + 1)).fst (p (n + 1)).snd|) := by
          rwa [← hpost]
      _ ≤ (1 + r) * (r⁻¹ * (|normalVel (z (t (n + 1))) 0 1| +
            |normalVel (z (t (n + 1))) 0 2|)) := by gcongr
      _ = ((1 + r) / r) * (|normalVel (z (t (n + 1))) 0 1| +
            |normalVel (z (t (n + 1))) 0 2|) := by ring
  calc ‖tangVel (z (t (m + N + 1))) 0 j - tangVel (z (t (m + N))) 0 j‖
      ≤ ‖tangVel (z (t (n + 1))) 0 j - tangVel (preCollisionState z t n) 0 j‖ +
          ‖tangVel (preCollisionState z t n) 0 j - tangVel (z (t n)) 0 j‖ := by
        simpa [n, sub_add_sub_cancel] using norm_add_le
          (tangVel (z (t (n + 1))) 0 j - tangVel (preCollisionState z t n) 0 j)
          (tangVel (preCollisionState z t n) 0 j - tangVel (z (t n)) 0 j)
    _ ≤ (32 * E) * (t (m + N + 1) - t (m + N)) +
          ((1 + r) / r) * (|normalVel (z (t (m + N + 1))) 0 1| +
            |normalVel (z (t (m + N + 1))) 0 2|) := by dsimp only [n] at hcol' hfree; linarith

/-- Absolute summability of consecutive differences of the tangential relative velocities along any
nearly-linear collapse. -/
theorem summable_tangVel_step_norm (h : IsNearlyLinearCollapse r z τStar t p) :
    Summable (fun n ↦ ‖tangVel (z (t (n + 1))) 0 1 - tangVel (z (t n)) 0 1‖) ∧
      Summable (fun n ↦ ‖tangVel (z (t (n + 1))) 0 2 - tangVel (z (t n)) 0 2‖) :=
  ⟨h.summable_tangVel_step_norm_of_ne (by decide),
    h.summable_tangVel_step_norm_of_ne (by decide)⟩

/-- Convergence of the tangential relative velocities along
any nearly-linear collapse. -/
theorem tendsto_tangVel (h : IsNearlyLinearCollapse r z τStar t p) :
    ∃ w₁Perp w₂Perp : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ tangVel (z (t n)) 0 1) atTop (nhds w₁Perp) ∧
      Tendsto (fun n ↦ tangVel (z (t n)) 0 2) atTop (nhds w₂Perp) := by
  rcases h.summable_tangVel_step_norm with ⟨hs1, hs2⟩
  have h1 : ∃ w₁, Tendsto (fun n ↦ tangVel (z (t n)) 0 1) atTop (nhds w₁) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable
      (fun n ↦ ‖tangVel (z (t (n + 1))) 0 1 - tangVel (z (t n)) 0 1‖)
      (fun n ↦ by rw [dist_comm, dist_eq_norm]) hs1)
  have h2 : ∃ w₂, Tendsto (fun n ↦ tangVel (z (t n)) 0 2) atTop (nhds w₂) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable
      (fun n ↦ ‖tangVel (z (t (n + 1))) 0 2 - tangVel (z (t n)) 0 2‖)
      (fun n ↦ by rw [dist_comm, dist_eq_norm]) hs2)
  exact ⟨Classical.choose h1, Classical.choose h2, Classical.choose_spec h1,
    Classical.choose_spec h2⟩

/-- Convergence of the relative velocities `(z (t n)).vel 1 - (z (t n)).vel 0` and
`(z (t n)).vel 2 - (z (t n)).vel 0` along any nearly-linear collapse. -/
theorem tendsto_relVel (h : IsNearlyLinearCollapse r z τStar t p) :
    ∃ w₁Bar w₂Bar : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ (z (t n)).vel 1 - (z (t n)).vel 0) atTop (nhds w₁Bar) ∧
      Tendsto (fun n ↦ (z (t n)).vel 2 - (z (t n)).vel 0) atTop (nhds w₂Bar) := by
  rcases h.limit_geometry with ⟨ω₁Bar, ω₂Bar, _, _, hω₁, hω₂, _, _⟩
  rcases h.exponential_decay_normalVel hω₁ hω₂ with ⟨hη₁, hη₂, _, _⟩
  rcases h.tendsto_tangVel with ⟨w₁Perp, w₂Perp, ht₁, ht₂⟩
  refine ⟨w₁Perp, w₂Perp, ?_, ?_⟩
  · simpa [← relVel_eq_normalVel_add_tangVel] using (hη₁.smul hω₁).add ht₁
  · simpa [← relVel_eq_normalVel_add_tangVel] using (hη₂.smul hω₂).add ht₂

end IsNearlyLinearCollapse

end VelocityConvergence

end Papers.arxiv_2402_13803
