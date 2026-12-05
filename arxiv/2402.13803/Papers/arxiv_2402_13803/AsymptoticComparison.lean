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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2402_13803.GeneralCollapse

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Asymptotic Comparison of Step Times, Separations, and Normal Velocities

Formalization of the consecutive `(0, 1) → (0, 2)` subsequence bridge and the general asymptotic
comparison estimates for inter-collision times, excess separations, and normal relative velocities
from Section 3.3 of Théophile Dolmaire and Juan J. L.
Velázquez, *Collapse of inelastic hard spheres in dimension $d \geq 2$* (`arXiv:2402.13803v1`),
proved under standard Lean axioms. Angular/tangential comparison and second-order remainders are
formalized in `Papers/arxiv_2402_13803/AsymptoticComparisonVel.lean`, and the non-vanishing and
Zhou–Kadanoff regimes in `Papers/arxiv_2402_13803/AsymptoticRegimes.lean`.

## Main declarations

- Consecutive `(0, 1) → (0, 2)` subsequence and step bridge:
  `Papers.arxiv_2402_13803.infConsecutive012`, `infConsecutive012_def`, `infCollides_p01`,
  `infCollides_p02`, `Papers.arxiv_2402_13803.consecutive012Index`, `consecutive012Index_def`,
  `strictMono_consecutive012Index`, `pair_consecutive012Index`,
  `IsInelasticCollapse.isNextCollision02_of_p01_p02`,
  `IsInelasticCollapse.step_dt_eq_collisionTime`, `IsInelasticCollapse.step_collision_pos`,
  `IsInelasticCollapse.collisionMap_fields_at`, `IsInelasticCollapse.exists_sep_bound`.
- Inter-collision times, separations, and normal velocities:
  `IsInelasticCollapse.step_dt_isTheta_sep_div`, `IsInelasticCollapse.sep_isBigO_step_dt_mul`,
  `IsInelasticCollapse.sep_isLittleO_step_dt`, `IsInelasticCollapse.sep_isLittleO_neg_eta₂`,
  `IsInelasticCollapse.nextSep_isBigO_quad`, `IsInelasticCollapse.nextSep_isBigO_step_dt_mul`,
  `IsInelasticCollapse.nextSep_isLittleO_step_dt`,
  `IsInelasticCollapse.collisionMap_eta₁_isBigO`, `IsInelasticCollapse.collisionMap_eta₂_isBigO`.

## Source correspondence

Corresponds to `main.tex`, Section 3.3 (lines 686–804):
`\label{PROPOSS3.3AsympCompa__I__}` (`\eqref{EQUATSS3.3PROPOComp1Tau_d}`–
`\eqref{EQUATSS3.3PROPOComp1_eta'}`).

## Formalization Notes

None (the unguarded exclusion `\eqref{EQUATSS3.3PROPOComp1PerpG}` and second-order signs are
addressed in `Papers/arxiv_2402_13803/AsymptoticComparisonVel.lean` and
`Papers/arxiv_2402_13803/Errata.lean`).
-/

public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace
open Asymptotics Filter

/-! ### 1. Consecutive `(0, 1) → (0, 2)` collision subsequences and step bridge -/

section ConsecutiveSubsequence

variable {d : ℕ}

/-- Infinitely many consecutive collisions of pair `(0, 1)` immediately followed by pair `(0, 2)`
along `p : ℕ → Pair`. -/
def infConsecutive012 (p : ℕ → Pair) : Prop :=
  ∀ N : ℕ, ∃ m ≥ N, p m = .p01 ∧ p (m + 1) = .p02

/-- Characterization of `infConsecutive012`. -/
theorem infConsecutive012_def (p : ℕ → Pair) :
    infConsecutive012 p ↔ ∀ N : ℕ, ∃ m ≥ N, p m = .p01 ∧ p (m + 1) = .p02 := Iff.rfl

/-- Equivalence between `infConsecutive012 p` and infinitude of
`{m | p m = .p01 ∧ p (m + 1) = .p02}`. -/
theorem infConsecutive012_iff_infinite (p : ℕ → Pair) :
    infConsecutive012 p ↔ {m : ℕ | p m = .p01 ∧ p (m + 1) = .p02}.Infinite := by
  rw [infConsecutive012_def, Set.infinite_iff_exists_gt]
  exact ⟨fun h N ↦ let ⟨m, hm, hp⟩ := h (N + 1); ⟨m, hp, Nat.lt_of_succ_le hm⟩,
    fun h N ↦ let ⟨m, hp, hm⟩ := h N; ⟨m, hm.le, hp⟩⟩

/-- Infinitely many consecutive `(0, 1) → (0, 2)` transitions imply `infCollides p .p01`. -/
theorem infCollides_p01 {p : ℕ → Pair} (hp : infConsecutive012 p) : infCollides p .p01 :=
  (infCollides_def p .p01).mpr fun N ↦
    let ⟨m, hm, hp0, _⟩ := (infConsecutive012_def p).mp hp N
    ⟨m, hm, hp0⟩

/-- Infinitely many consecutive `(0, 1) → (0, 2)` transitions imply `infCollides p .p02`. -/
theorem infCollides_p02 {p : ℕ → Pair} (hp : infConsecutive012 p) : infCollides p .p02 :=
  (infCollides_def p .p02).mpr fun N ↦
    let ⟨m, hm, _, hp1⟩ := (infConsecutive012_def p).mp hp N
    ⟨m + 1, Nat.le_succ_of_le hm, hp1⟩

/-- Index of the `n`-th consecutive `(0, 1) → (0, 2)` collision pair along `p`. -/
noncomputable def consecutive012Index (p : ℕ → Pair) (n : ℕ) : ℕ :=
  Nat.nth (fun m ↦ p m = .p01 ∧ p (m + 1) = .p02) n

/-- Definitional formula for `consecutive012Index`. -/
theorem consecutive012Index_def (p : ℕ → Pair) (n : ℕ) :
    consecutive012Index p n = Nat.nth (fun m ↦ p m = .p01 ∧ p (m + 1) = .p02) n := by rfl

/-- Strict monotonicity of `consecutive012Index p` under `infConsecutive012 p`. -/
theorem strictMono_consecutive012Index {p : ℕ → Pair} (hp : infConsecutive012 p) :
    StrictMono (consecutive012Index p) := by
  rw [funext (consecutive012Index_def p)]
  exact Nat.nth_strictMono ((infConsecutive012_iff_infinite p).mp hp)

/-- At every `n`, `consecutive012Index p n` indexes a `(0, 1) → (0, 2)` transition. -/
theorem pair_consecutive012Index {p : ℕ → Pair} (hp : infConsecutive012 p) (n : ℕ) :
    p (consecutive012Index p n) = .p01 ∧ p (consecutive012Index p n + 1) = .p02 := by
  rw [consecutive012Index_def]
  exact Nat.nth_mem_of_infinite ((infConsecutive012_iff_infinite p).mp hp) n

/-- Strictly monotone `(0, 1) → (0, 2)` subsequence indices imply infinite collisions of both
pairs `.p01` and `.p02`. -/
theorem infCollides_of_subseq {p : ℕ → Pair} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    infCollides p .p01 ∧ infCollides p .p02 :=
  ⟨(infCollides_def p .p01).mpr fun N ↦ ⟨φ N, hφ.id_le N, (hpφ N).1⟩,
    (infCollides_def p .p02).mpr fun N ↦ ⟨φ N + 1, Nat.le_succ_of_le (hφ.id_le N), (hpφ N).2⟩⟩

namespace IsInelasticCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- At any `(0, 1) → (0, 2)` transition of an inelastic collapse, the reduced state
`CollisionState.ofState (z (t m))` satisfies `IsNextCollision02`. -/
theorem isNextCollision02_of_p01_p02 (h : IsInelasticCollapse r z τStar t p) {m : ℕ}
    (hp0 : p m = .p01) (hp1 : p (m + 1) = .p02) :
    (CollisionState.ofState (z (t m))).IsNextCollision02 := by
  have hadm := CollisionState.isAdmissible_ofState_of_otherPairsInterior
    (hp0 ▸ h.flow.inContact_at m) (hp0 ▸ h.flow.otherPairsInterior_at m)
  have hη₁ : 0 < (CollisionState.ofState (z (t m))).eta₁ := by
    rw [CollisionState.ofState_eta₁]
    simpa [hp0] using h.flow.normalVel_at_pos h.r_pos m
  have hdt := flowStep_dt_eq_collisionTime h.flow hp0 hp1
  exact (CollisionState.isNextCollision02_def _).mpr ⟨hadm, hη₁, hdt.2.1, hdt.2.2⟩

/-- At any `(0, 1) → (0, 2)` transition, the step time `t (m + 1) - t m` equals
`collisionTime (CollisionState.ofState (z (t m)))`. -/
theorem step_dt_eq_collisionTime (h : IsInelasticCollapse r z τStar t p) {m : ℕ}
    (hp0 : p m = .p01) (hp1 : p (m + 1) = .p02) :
    t (m + 1) - t m = collisionTime (CollisionState.ofState (z (t m))) :=
  (flowStep_dt_eq_collisionTime h.flow hp0 hp1).1

/-- Bundled step positivity and collision-time identification at any `(0, 1) → (0, 2)`
transition. -/
theorem step_collision_pos (h : IsInelasticCollapse r z τStar t p) {m : ℕ}
    (hp0 : p m = .p01) (hp1 : p (m + 1) = .p02) :
    let c := CollisionState.ofState (z (t m))
    c.IsNextCollision02 ∧ t (m + 1) - t m = collisionTime c ∧
      0 < t (m + 1) - t m ∧ 0 < -c.eta₂ := by
  have hc := h.isNextCollision02_of_p01_p02 hp0 hp1
  have hτ := h.step_dt_eq_collisionTime hp0 hp1
  exact ⟨hc, hτ, hτ ▸ collisionTime_pos hc, neg_pos.mpr hc.eta₂_neg⟩

/-- Identification of all components of `collisionMap r (CollisionState.ofState (z (t m)))` with
the geometric and kinematic observables of `z (t (m + 1))` at a `(0, 1) → (0, 2)` transition. -/
theorem collisionMap_fields_at (h : IsInelasticCollapse r z τStar t p) {m : ℕ}
    (hp0 : p m = .p01) (hp1 : p (m + 1) = .p02) :
    let c' := collisionMap r (CollisionState.ofState (z (t m)))
    c'.sep = ‖(z (t (m + 1))).pos 1 - (z (t (m + 1))).pos 0‖ - 1 ∧
      c'.ω₁ = contactDir (z (t (m + 1))).pos 0 1 ∧
      c'.ω₂ = contactDir (z (t (m + 1))).pos 0 2 ∧
      c'.eta₁ = normalVel (z (t (m + 1))) 0 1 ∧
      c'.eta₂ = normalVel (z (t (m + 1))) 0 2 ∧
      c'.tang₁ = tangVel (z (t (m + 1))) 0 1 ∧
      c'.tang₂ = tangVel (z (t (m + 1))) 0 2 := by
  intro c'
  have heq : c' = (CollisionState.ofState ((z (t (m + 1))).perm (Equiv.swap 1 2))).swap :=
    (flowStep_eq_collisionMap h.flow hp0 hp1).symm
  let w := z (t (m + 1))
  have hs0 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 0 = 0 := by decide
  have hs1 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 1 = 2 := by decide
  have hs2 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 2 = 1 := by decide
  have hω₁ : c'.ω₁ = contactDir w.pos 0 1 := by
    rw [heq, CollisionState.swap_ω₁, CollisionState.ofState_ω₂, contactDir_def,
      ThreeBodyState.perm_pos, ThreeBodyState.perm_pos, hs0, hs2, ← contactDir_def]
  have hω₂ : c'.ω₂ = contactDir w.pos 0 2 := by
    rw [heq, CollisionState.swap_ω₂, CollisionState.ofState_ω₁, contactDir_def,
      ThreeBodyState.perm_pos, ThreeBodyState.perm_pos, hs0, hs1, ← contactDir_def]
  have hvel₁ : c'.vel₁ = w.vel 1 - w.vel 0 := by
    rw [heq, CollisionState.swap_vel₁, CollisionState.ofState_vel₂,
      ThreeBodyState.perm_vel, ThreeBodyState.perm_vel, hs0, hs2]
  have hvel₂ : c'.vel₂ = w.vel 2 - w.vel 0 := by
    rw [heq, CollisionState.swap_vel₂, CollisionState.ofState_vel₁,
      ThreeBodyState.perm_vel, ThreeBodyState.perm_vel, hs0, hs1]
  have hη₁ : c'.eta₁ = normalVel w 0 1 := by
    rw [CollisionState.eta₁_def, hvel₁, hω₁, normalVel_def]
  have hη₂ : c'.eta₂ = normalVel w 0 2 := by
    rw [CollisionState.eta₂_def, hvel₂, hω₂, normalVel_def]
  refine ⟨?_, hω₁, hω₂, hη₁, hη₂, ?_, ?_⟩
  · rw [heq, CollisionState.swap_sep, CollisionState.ofState_sep,
      ThreeBodyState.perm_pos, ThreeBodyState.perm_pos, hs0, hs2]
  · rw [CollisionState.tang₁_def, hvel₁, hη₁, hω₁, tangVel_def]
  · rw [CollisionState.tang₂_def, hvel₂, hη₂, hω₂, tangVel_def]

end IsInelasticCollapse

end ConsecutiveSubsequence

/-! ### 2. Asymptotic comparison helpers, step times, separations, and normal velocities -/

section GeneralAsymptoticComparison

variable {d : ℕ}

/-- Upper bound `‖(z (t m)).vel j - (z (t m)).vel i‖ ^ 2 ≤ 8 * totalKineticEnergy (z 0)` from
kinetic energy dissipation. -/
theorem relVel_sq_le_eight_energy {r τStar : ℝ} {z : ℝ → ThreeBodyState d}
    {t : ℕ → ℝ} {p : ℕ → Pair} (h : IsInelasticCollapse r z τStar t p) (m : ℕ) (i j : Fin 3) :
    ‖(z (t m)).vel j - (z (t m)).vel i‖ ^ 2 ≤ 8 * totalKineticEnergy (z 0) := by
  have hvj := h.flow.vel_norm_bound h.r_mem_Icc m j
  have hvi := h.flow.vel_norm_bound h.r_mem_Icc m i
  have hsub : ‖(z (t m)).vel j - (z (t m)).vel i‖ ≤
      2 * Real.sqrt (2 * totalKineticEnergy (z 0)) := (norm_sub_le _ _).trans (by linarith)
  have hE : 0 ≤ 2 * totalKineticEnergy (z 0) :=
    mul_nonneg two_pos.le (totalKineticEnergy_nonneg (z 0))
  calc ‖(z (t m)).vel j - (z (t m)).vel i‖ ^ 2
      ≤ (2 * Real.sqrt (2 * totalKineticEnergy (z 0))) ^ 2 := by
        nlinarith [norm_nonneg ((z (t m)).vel j - (z (t m)).vel i)]
    _ = 8 * totalKineticEnergy (z 0) := by rw [mul_pow, Real.sq_sqrt hE]; ring

/-- Quadratic upper bound `nextSep c ≤ c.eta₁ * collisionTime c + (1 / 2) * ‖c.vel₁‖ ^ 2 *
collisionTime c ^ 2`. -/
theorem nextSep_le_quad {c : CollisionState d} (hc : c.IsNextCollision02) :
    nextSep c ≤ c.eta₁ * collisionTime c + (1 / 2 : ℝ) * ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2 := by
  let u := 2 * c.eta₁ * collisionTime c + ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2
  have hu : 0 ≤ u := by
    have hτ := (collisionTime_pos hc).le; have hη := hc.eta₁_pos.le; positivity
  have hsqrt : Real.sqrt (1 + u) ≤ 1 + u / 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg u]⟩
  have hid : 1 + 2 * c.eta₁ * collisionTime c + ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2 = 1 + u := by
    dsimp only [u]; ring
  rw [nextSep_def, hid]; dsimp only [u] at hsqrt; linarith

/-- Bound `collisionTime c * ‖c.vel₂‖ ^ 2 ≤ (1 + c.sep) * (-c.eta₂)` under `c.IsNextCollision02`. -/
theorem collisionTime_mul_normSq_vel₂_le {c : CollisionState d} (hc : c.IsNextCollision02) :
    collisionTime c * ‖c.vel₂‖ ^ 2 ≤ (1 + c.sep) * (-c.eta₂) := by
  have hmul := mul_le_mul_of_nonneg_right (collisionTime_le_mul_zkParam hc) (sq_nonneg ‖c.vel₂‖)
  have hne : ‖c.vel₂‖ ≠ 0 := norm_ne_zero_iff.mpr hc.vel₂_ne_zero
  have hrhs : ((1 + c.sep) * (-c.eta₂) / ‖c.vel₂‖ ^ 2) * c.zkParam * ‖c.vel₂‖ ^ 2 =
      (1 + c.sep) * (-c.eta₂) * c.zkParam := by field_simp [hne]
  rw [hrhs] at hmul
  have ha : 0 ≤ (1 + c.sep) * (-c.eta₂) :=
    mul_nonneg (by linarith [hc.sep_pos]) (neg_nonneg.mpr hc.eta₂_neg.le)
  exact hmul.trans (mul_le_of_le_one_right ha hc.zkParam_lt_one.le)

/-- `IsBigO` from an eventual nonnegative pointwise bound `0 ≤ f n ∧ f n ≤ C * g n`. -/
theorem isBigO_of_eventually_nonneg_le {f g : ℕ → ℝ} (C : ℝ)
    (h : ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ C * g n) : f =O[atTop] g := by
  refine IsBigO.of_bound |C| ?_
  filter_upwards [h] with n ⟨hf0, hfle⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf0]
  exact hfle.trans (le_trans (le_abs_self (C * g n)) (by rw [abs_mul]))

/-- Product rule for `IsLittleO`: if `f =O[atTop] (a * b)` and `a → 0`, then `f =o[atTop] b`. -/
theorem isLittleO_of_isBigO_mul_tendsto_zero {f a b : ℕ → ℝ}
    (hO : f =O[atTop] (fun n ↦ a n * b n)) (ha : Tendsto a atTop (nhds 0)) :
    f =o[atTop] b := by
  rw [isLittleO_iff]
  intro c hc
  rcases hO.bound with ⟨C, hC⟩
  have hC1 : 0 < |C| + 1 := by positivity
  have ha_ev : ∀ᶠ n in atTop, (|C| + 1) * |a n| ≤ c := by
    have hlim : Tendsto (fun n ↦ (|C| + 1) * |a n|) atTop (nhds 0) := by
      simpa using ha.abs.const_mul (|C| + 1)
    rcases (Metric.tendsto_atTop.mp hlim) c hc with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hdist := (hN n hn).le
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC1.le (abs_nonneg _))] at hdist
  filter_upwards [hC, ha_ev] with n hfn han
  simp only [Real.norm_eq_abs, abs_mul] at hfn ⊢
  have hle : C * (|a n| * |b n|) ≤ (|C| + 1) * |a n| * |b n| := by
    have hC_le : C ≤ |C| + 1 := by linarith [le_abs_self C]
    calc C * (|a n| * |b n|) ≤ (|C| + 1) * (|a n| * |b n|) :=
          mul_le_mul_of_nonneg_right hC_le (mul_nonneg (abs_nonneg (a n)) (abs_nonneg (b n)))
      _ = (|C| + 1) * |a n| * |b n| := by ring
  exact (hfn.trans hle).trans (mul_le_mul_of_nonneg_right han (abs_nonneg (b n)))

/-- Bound `|⟪(collisionMap r c).ω₁, (collisionMap r c).ω₂⟫| ≤ 1` under `c.IsNextCollision02`. -/
theorem abs_inner_collisionMap_ω_le {r : ℝ} {c : CollisionState d} (hc : c.IsNextCollision02) :
    |⟪(collisionMap r c).ω₁, (collisionMap r c).ω₂⟫| ≤ 1 := by
  have h := abs_real_inner_le_norm (collisionMap r c).ω₁ (collisionMap r c).ω₂
  rwa [norm_collisionMap_ω₁ hc, norm_collisionMap_ω₂ hc, mul_one] at h

namespace IsInelasticCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- Uniform upper bound `t (m + 1) - t m ≤ τStar` on step times. -/
theorem step_dt_le_τStar (h : IsInelasticCollapse r z τStar t p) (m : ℕ) :
    t (m + 1) - t m ≤ τStar := by
  have hm0 : 0 ≤ t m := h.t_zero ▸ h.strictMono_t.monotone (Nat.zero_le m)
  linarith [h.t_lt_τStar (m + 1)]

/-- Energy bounds on relative speeds and their normal/tangential projections at `t m`. -/
theorem vel_eta_tang_bounds (h : IsInelasticCollapse r z τStar t p) {m : ℕ}
    (hc : (CollisionState.ofState (z (t m))).IsNextCollision02) :
    let c := CollisionState.ofState (z (t m))
    let M := Real.sqrt (8 * totalKineticEnergy (z 0))
    ‖c.vel₁‖ ^ 2 ≤ 8 * totalKineticEnergy (z 0) ∧
    ‖c.vel₂‖ ^ 2 ≤ 8 * totalKineticEnergy (z 0) ∧
    c.eta₁ ≤ M ∧ ‖c.tang₁‖ ≤ M ∧ (-c.eta₂) ≤ M ∧ ‖c.tang₂‖ ≤ M := by
  intro c M
  have hv₁ : ‖c.vel₁‖ ^ 2 ≤ 8 * totalKineticEnergy (z 0) := by
    simpa [c, CollisionState.ofState_vel₁] using relVel_sq_le_eight_energy h m 0 1
  have hv₂ : ‖c.vel₂‖ ^ 2 ≤ 8 * totalKineticEnergy (z 0) := by
    simpa [c, CollisionState.ofState_vel₂] using relVel_sq_le_eight_energy h m 0 2
  have h1 := c.norm_sq_vel₁ hc.norm_ω₁
  have h2 := c.norm_sq_vel₂ hc.norm_ω₂
  exact ⟨hv₁, hv₂, Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖c.tang₁‖]),
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg c.eta₁]),
    Real.le_sqrt_of_sq_le (by rw [neg_sq]; linarith [sq_nonneg ‖c.tang₂‖]),
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg c.eta₂])⟩

/-- Uniform upper bound `c.eta₁ * τ ≤ M * τStar` at a `(0, 1) → (0, 2)` transition. -/
theorem eta₁_mul_step_dt_le (h : IsInelasticCollapse r z τStar t p) {m : ℕ}
    (hp0 : p m = .p01) (hp1 : p (m + 1) = .p02) :
    let c := CollisionState.ofState (z (t m))
    c.eta₁ * (t (m + 1) - t m) ≤ Real.sqrt (8 * totalKineticEnergy (z 0)) * τStar :=
  mul_le_mul (h.vel_eta_tang_bounds (h.isNextCollision02_of_p01_p02 hp0 hp1)).2.2.1
    (h.step_dt_le_τStar m) (sub_nonneg.mpr (h.strictMono_t (Nat.lt_succ_self m)).le)
    (Real.sqrt_nonneg _)

/-- Pointwise separation upper bound `c.sep ≤ 2 * (τ * (-c.eta₂))`. -/
theorem sep_le_two_step_dt_mul (h : IsInelasticCollapse r z τStar t p) {m : ℕ}
    (hp0 : p m = .p01) (hp1 : p (m + 1) = .p02) :
    let c := CollisionState.ofState (z (t m))
    c.sep ≤ 2 * ((t (m + 1) - t m) * (-c.eta₂)) := by
  intro c
  rcases h.step_collision_pos hp0 hp1 with ⟨hc, hτ, _, _⟩
  have hη : 0 < -c.eta₂ := neg_pos.mpr hc.eta₂_neg
  have h1d : 0 < 1 + c.sep := by linarith [hc.sep_pos]
  have hden : 0 < 2 * (1 + c.sep) * (-c.eta₂) := by positivity
  have hmul : c.sep * (2 + c.sep) ≤ (t (m + 1) - t m) * (2 * (1 + c.sep) * (-c.eta₂)) := by
    rw [hτ]; exact (div_le_iff₀ hden).mp (collisionTime_ge hc)
  have h12 : c.sep * (1 + c.sep) ≤ c.sep * (2 + c.sep) :=
    mul_le_mul_of_nonneg_left (by linarith) hc.sep_pos.le
  exact le_of_mul_le_mul_left (show (1 + c.sep) * c.sep ≤
    (1 + c.sep) * (2 * ((t (m + 1) - t m) * (-c.eta₂))) by linarith) h1d

/-- Uniform bound `|(1 + r) / 2| ≤ 1` for `0 < r < 1`. -/
theorem abs_half_one_add_r_le (h : IsInelasticCollapse r z τStar t p) :
    |(1 + r) / 2| ≤ 1 := by
  rw [abs_of_nonneg (by linarith [h.r_pos])]; linarith [h.r_lt_one]

/-- Pointwise bound on `nextSep c * c.eta₁` in terms of `τ * c.eta₁^2 + τ * ‖c.tang₁‖^2`. -/
theorem nextSep_mul_eta₁_le (h : IsInelasticCollapse r z τStar t p) {m : ℕ}
    (hp0 : p m = .p01) (hp1 : p (m + 1) = .p02) :
    let c := CollisionState.ofState (z (t m))
    let τ := t (m + 1) - t m
    let M := Real.sqrt (8 * totalKineticEnergy (z 0))
    nextSep c * c.eta₁ ≤
      (1 + (1 / 2 : ℝ) * M * τStar) * (τ * c.eta₁ ^ 2 + τ * ‖c.tang₁‖ ^ 2) := by
  intro c τ M
  rcases h.step_collision_pos hp0 hp1 with ⟨hc, hτ, hτ_pos, _⟩
  have hquad := nextSep_le_quad hc
  rw [← hτ, c.norm_sq_vel₁ hc.norm_ω₁] at hquad
  have hprod : c.eta₁ * τ ≤ M * τStar := h.eta₁_mul_step_dt_le hp0 hp1
  have h0 : c.eta₁ * τ * c.eta₁ ≤ (1 + (1 / 2 : ℝ) * M * τStar) * (τ * c.eta₁ ^ 2) := by
    have hnn : 0 ≤ τ * c.eta₁ ^ 2 := mul_nonneg hτ_pos.le (sq_nonneg _)
    have hMτ : 0 ≤ (1 / 2 : ℝ) * M * τStar := by
      have hτStar : 0 ≤ τStar := h.t_zero ▸ (h.t_lt_τStar 0).le
      positivity
    calc c.eta₁ * τ * c.eta₁ = 1 * (τ * c.eta₁ ^ 2) := by ring
      _ ≤ (1 + (1 / 2 : ℝ) * M * τStar) * (τ * c.eta₁ ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
  have h1 : (1 / 2 : ℝ) * c.eta₁ ^ 2 * τ ^ 2 * c.eta₁ ≤
      ((1 / 2 : ℝ) * M * τStar) * (τ * c.eta₁ ^ 2) := by
    rw [show (1 / 2 : ℝ) * c.eta₁ ^ 2 * τ ^ 2 * c.eta₁ =
      ((1 / 2 : ℝ) * (c.eta₁ * τ)) * (τ * c.eta₁ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hτ_pos.le (sq_nonneg _))
  have h2 : (1 / 2 : ℝ) * ‖c.tang₁‖ ^ 2 * τ ^ 2 * c.eta₁ ≤
      ((1 / 2 : ℝ) * M * τStar) * (τ * ‖c.tang₁‖ ^ 2) := by
    rw [show (1 / 2 : ℝ) * ‖c.tang₁‖ ^ 2 * τ ^ 2 * c.eta₁ =
      ((1 / 2 : ℝ) * (c.eta₁ * τ)) * (τ * ‖c.tang₁‖ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hτ_pos.le (sq_nonneg _))
  have hmul : nextSep c * c.eta₁ ≤
      (c.eta₁ * τ + (1 / 2 : ℝ) * (c.eta₁ ^ 2 + ‖c.tang₁‖ ^ 2) * τ ^ 2) * c.eta₁ :=
    mul_le_mul_of_nonneg_right hquad hc.eta₁_pos.le
  have hexp : (c.eta₁ * τ + (1 / 2 : ℝ) * (c.eta₁ ^ 2 + ‖c.tang₁‖ ^ 2) * τ ^ 2) * c.eta₁ =
      c.eta₁ * τ * c.eta₁ + (1 / 2 : ℝ) * c.eta₁ ^ 2 * τ ^ 2 * c.eta₁ +
        (1 / 2 : ℝ) * ‖c.tang₁‖ ^ 2 * τ ^ 2 * c.eta₁ := by ring
  have h3 : (1 / 2 : ℝ) * M * τStar * (τ * ‖c.tang₁‖ ^ 2) ≤
      (1 + (1 / 2 : ℝ) * M * τStar) * (τ * ‖c.tang₁‖ ^ 2) := by
    have hnn : 0 ≤ τ * ‖c.tang₁‖ ^ 2 := mul_nonneg hτ_pos.le (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) * M * τStar ≤
      1 + (1 / 2 : ℝ) * M * τStar by linarith) hnn]
  have hsum := add_le_add (add_le_add (le_refl (c.eta₁ * τ * c.eta₁)) h1) h2
  have hrhs : (1 + (1 / 2 : ℝ) * M * τStar) * (τ * c.eta₁ ^ 2 + τ * ‖c.tang₁‖ ^ 2) =
      (1 + (1 / 2 : ℝ) * M * τStar) * (τ * c.eta₁ ^ 2) +
        (1 + (1 / 2 : ℝ) * M * τStar) * (τ * ‖c.tang₁‖ ^ 2) := by ring
  have hcomb : c.eta₁ * τ * c.eta₁ + (1 / 2 : ℝ) * c.eta₁ ^ 2 * τ ^ 2 * c.eta₁ +
      (1 / 2 : ℝ) * ‖c.tang₁‖ ^ 2 * τ ^ 2 * c.eta₁ ≤
      (1 + (1 / 2 : ℝ) * M * τStar) * (τ * c.eta₁ ^ 2) +
        (1 + (1 / 2 : ℝ) * M * τStar) * (τ * ‖c.tang₁‖ ^ 2) := by
    have h0' : c.eta₁ * τ * c.eta₁ + (1 / 2 : ℝ) * c.eta₁ ^ 2 * τ ^ 2 * c.eta₁ ≤
        (1 + (1 / 2 : ℝ) * M * τStar) * (τ * c.eta₁ ^ 2) := by
      have htau_nn : 0 ≤ τ * c.eta₁ ^ 2 := mul_nonneg hτ_pos.le (sq_nonneg _)
      calc c.eta₁ * τ * c.eta₁ + (1 / 2 : ℝ) * c.eta₁ ^ 2 * τ ^ 2 * c.eta₁
          ≤ τ * c.eta₁ ^ 2 + (1 / 2 : ℝ) * M * τStar * (τ * c.eta₁ ^ 2) := by
            nlinarith [show c.eta₁ * τ * c.eta₁ = τ * c.eta₁ ^ 2 by ring]
        _ = (1 + (1 / 2 : ℝ) * M * τStar) * (τ * c.eta₁ ^ 2) := by ring
    linarith
  exact hmul.trans (hexp ▸ hcomb.trans_eq hrhs.symm)

/-- Uniform upper bound on the excess separation `(CollisionState.ofState (z (t m))).sep`
along any inelastic collapse. -/
theorem exists_sep_bound (h : IsInelasticCollapse r z τStar t p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, (CollisionState.ofState (z (t m))).sep ≤ B := by
  let M := Real.sqrt (8 * totalKineticEnergy (z 0))
  refine ⟨max 0 (‖(z 0).pos 2 - (z 0).pos 0‖ - 1 + τStar * M), le_max_left _ _, fun m ↦ ?_⟩
  have hdiff : (z (t m)).pos 2 - (z (t m)).pos 0 = ((z 0).pos 2 - (z 0).pos 0) +
      ∑ k ∈ Finset.range m, (t (k + 1) - t k) • ((z (t k)).vel 2 - (z (t k)).vel 0) := by
    rw [h.flow.pos_eq_sum m 2, h.flow.pos_eq_sum m 0, add_sub_add_comm, ← Finset.sum_sub_distrib]
    simp_rw [smul_sub]
  have hsum_le :
      ‖∑ k ∈ Finset.range m, (t (k + 1) - t k) • ((z (t k)).vel 2 - (z (t k)).vel 0)‖ ≤
        τStar * M := by
    calc ‖∑ k ∈ Finset.range m, (t (k + 1) - t k) • ((z (t k)).vel 2 - (z (t k)).vel 0)‖
        ≤ ∑ k ∈ Finset.range m, ‖(t (k + 1) - t k) • ((z (t k)).vel 2 - (z (t k)).vel 0)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range m, (t (k + 1) - t k) * M := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hdt : 0 ≤ t (k + 1) - t k := sub_nonneg.mpr (h.strictMono_t (Nat.lt_succ_self k)).le
          rw [norm_smul, Real.norm_of_nonneg hdt]
          exact mul_le_mul_of_nonneg_left
            (Real.le_sqrt_of_sq_le (relVel_sq_le_eight_energy h k 0 2)) hdt
      _ = t m * M := by rw [← Finset.sum_mul, Finset.sum_range_sub t m, h.t_zero, sub_zero]
      _ ≤ τStar * M := mul_le_mul_of_nonneg_right (h.t_lt_τStar m).le (Real.sqrt_nonneg _)
  have hnorm : ‖(z (t m)).pos 2 - (z (t m)).pos 0‖ ≤
      ‖(z 0).pos 2 - (z 0).pos 0‖ + τStar * M := by
    rw [hdiff]; linarith [norm_add_le ((z 0).pos 2 - (z 0).pos 0)
      (∑ k ∈ Finset.range m, (t (k + 1) - t k) • ((z (t k)).vel 2 - (z (t k)).vel 0))]
  rw [CollisionState.ofState_sep]; exact le_trans (by linarith) (le_max_right _ _)

/-- Pointwise comparability `(1 / 2) * (d_n / (-\eta_{2,n})) ≤ \tau_n ≤ 2 * (d_n / (-\eta_{2,n}))`,
yielding `(fun n ↦ t (φ n + 1) - t (φ n)) =Θ[atTop] (fun n ↦ (c n).sep / (-(c n).eta₂))`. -/
theorem step_dt_isTheta_sep_div (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    (fun n ↦ t (φ n + 1) - t (φ n)) =Θ[atTop] (fun n ↦ (c n).sep / (-(c n).eta₂)) := by
  intro c
  refine ⟨IsBigO.of_bound 2 (Eventually.of_forall fun n ↦ ?_),
    IsBigO.of_bound 2 (Eventually.of_forall fun n ↦ ?_)⟩
  · rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, hτ, hpos_τ, hη⟩
    have hpos_q : 0 < (c n).sep / (-(c n).eta₂) := div_pos hc.sep_pos hη
    rw [Real.norm_of_nonneg hpos_τ.le, Real.norm_of_nonneg hpos_q.le, hτ, ← mul_div_assoc]
    exact collisionTime_le_two_sep_div hc
  · rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, hτ, hpos_τ, hη⟩
    have hpos_q : 0 < (c n).sep / (-(c n).eta₂) := div_pos hc.sep_pos hη
    rw [Real.norm_of_nonneg hpos_q.le, Real.norm_of_nonneg hpos_τ.le, hτ]
    have h1d : 0 < 1 + (c n).sep := by linarith [hc.sep_pos]
    have hden : 0 < 2 * (1 + (c n).sep) * (-(c n).eta₂) := by positivity
    have hhalf : (1 / 2 : ℝ) * ((c n).sep / (-(c n).eta₂)) ≤
        (c n).sep * (2 + (c n).sep) / (2 * (1 + (c n).sep) * (-(c n).eta₂)) := by
      rw [show (1 / 2 : ℝ) * ((c n).sep / (-(c n).eta₂)) =
        (c n).sep / (2 * (-(c n).eta₂)) by ring, div_le_div_iff₀ (by positivity) hden]
      nlinarith [hc.sep_pos]
    linarith [collisionTime_ge hc]

/-- Upper bound `(fun n ↦ (c n).sep) =O[atTop] (fun n ↦ τ n * (-(c n).eta₂))` along any
`(0, 1) → (0, 2)` sequence. -/
theorem sep_isBigO_step_dt_mul (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    (fun n ↦ (c n).sep) =O[atTop] (fun n ↦ (t (φ n + 1) - t (φ n)) * (-(c n).eta₂)) := by
  intro c
  exact isBigO_of_eventually_nonneg_le 2 (Eventually.of_forall fun k ↦
    ⟨(h.isNextCollision02_of_p01_p02 (hpφ k).1 (hpφ k).2).sep_pos.le,
      h.sep_le_two_step_dt_mul (hpφ k).1 (hpφ k).2⟩)

/-- Negligibility `(fun n ↦ (c n).sep) =o[atTop] (fun n ↦ t (φ n + 1) - t (φ n))` under
`HasFiniteMaxGap p .p02`. -/
theorem sep_isLittleO_step_dt (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hgap02 : HasFiniteMaxGap p .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    (fun n ↦ (c n).sep) =o[atTop] (fun n ↦ t (φ n + 1) - t (φ n)) := by
  intro c
  have hη₂ : Tendsto (fun n ↦ -(c n).eta₂) atTop (nhds 0) := by
    change Tendsto (fun n ↦ -normalVel (z (t (φ n))) 0 2) atTop (nhds 0)
    simpa using ((h.tendsto_postCollision_normalVel_zero_of_gap hgap02).comp hφ.tendsto_atTop).neg
  exact isLittleO_of_isBigO_mul_tendsto_zero
    ((h.sep_isBigO_step_dt_mul hpφ).congr_right fun n ↦ mul_comm _ _) hη₂

/-- Negligibility `(fun n ↦ (c n).sep) =o[atTop] (fun n ↦ -(c n).eta₂)`. -/
theorem sep_isLittleO_neg_eta₂ (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    (fun n ↦ (c n).sep) =o[atTop] (fun n ↦ -(c n).eta₂) :=
  isLittleO_of_isBigO_mul_tendsto_zero (h.sep_isBigO_step_dt_mul hpφ)
    (h.tendsto_step_dt_zero.comp hφ.tendsto_atTop)

/-- Upper bound `(fun n ↦ nextSep (c n)) =O[atTop] (fun n ↦ (c n).eta₁ * τ n +
τ n ^ 2 * ‖(c n).tang₁‖ ^ 2)`. -/
theorem nextSep_isBigO_quad (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    (fun n ↦ nextSep (c n)) =O[atTop] (fun n ↦ (c n).eta₁ * τ n + τ n ^ 2 * ‖(c n).tang₁‖ ^ 2) := by
  intro c τ
  let M := Real.sqrt (8 * totalKineticEnergy (z 0))
  let C : ℝ := max 1 (1 + (1 / 2 : ℝ) * M * τStar)
  refine isBigO_of_eventually_nonneg_le C (Eventually.of_forall fun n ↦ ?_)
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, hτ, hτ_pos, _⟩
  have hquad := nextSep_le_quad hc
  rw [← hτ, (c n).norm_sq_vel₁ hc.norm_ω₁] at hquad
  have hprod := h.eta₁_mul_step_dt_le (hpφ n).1 (hpφ n).2
  have hexp : (c n).eta₁ * τ n + 1 / 2 * ((c n).eta₁ ^ 2 + ‖(c n).tang₁‖ ^ 2) * τ n ^ 2 =
      (1 + 1 / 2 * ((c n).eta₁ * τ n)) * ((c n).eta₁ * τ n) +
        1 / 2 * (τ n ^ 2 * ‖(c n).tang₁‖ ^ 2) := by ring
  have ht1 : (1 + (1 / 2 : ℝ) * ((c n).eta₁ * τ n)) * ((c n).eta₁ * τ n) ≤ C * ((c n).eta₁ * τ n) :=
    mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _))
      (mul_nonneg hc.eta₁_pos.le hτ_pos.le)
  have ht2 : (1 / 2 : ℝ) * (τ n ^ 2 * ‖(c n).tang₁‖ ^ 2) ≤ C * (τ n ^ 2 * ‖(c n).tang₁‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (le_trans (by norm_num) (le_max_left _ _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact ⟨(nextSep_pos hc).le, by rw [hexp] at hquad; linarith⟩

/-- Coarse upper bound `(fun n ↦ nextSep (c n)) =O[atTop] (fun n ↦ τ n * ((c n).eta₁ + τ n))`.
-/
theorem nextSep_isBigO_step_dt_mul (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    (fun n ↦ nextSep (c n)) =O[atTop] (fun n ↦ τ n * ((c n).eta₁ + τ n)) := by
  intro c τ
  let E := totalKineticEnergy (z 0)
  refine (h.nextSep_isBigO_quad hpφ).trans (isBigO_of_eventually_nonneg_le (max 1 (8 * E))
    (Eventually.of_forall fun n ↦ ?_))
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, _, hτ_pos, _⟩
  have hv₁ : ‖(c n).vel₁‖ ^ 2 ≤ 8 * E := (h.vel_eta_tang_bounds hc).1
  have ht₁ : ‖(c n).tang₁‖ ^ 2 ≤ 8 * E := by
    rw [(c n).norm_sq_vel₁ hc.norm_ω₁] at hv₁; linarith [sq_nonneg (c n).eta₁]
  have hnn : 0 ≤ (c n).eta₁ * τ n + τ n ^ 2 * ‖(c n).tang₁‖ ^ 2 := by
    have := hc.eta₁_pos.le; positivity
  have h1 : (c n).eta₁ * τ n ≤ max 1 (8 * E) * ((c n).eta₁ * τ n) :=
    le_mul_of_one_le_left (mul_nonneg hc.eta₁_pos.le hτ_pos.le) (le_max_left _ _)
  have h2 : τ n ^ 2 * ‖(c n).tang₁‖ ^ 2 ≤ max 1 (8 * E) * (τ n ^ 2) := by
    rw [mul_comm (τ n ^ 2)]
    exact mul_le_mul_of_nonneg_right (ht₁.trans (le_max_right _ _)) (sq_nonneg _)
  exact ⟨hnn, by linarith⟩

/-- Negligibility `(fun n ↦ nextSep (c n)) =o[atTop] (fun n ↦ t (φ n + 1) - t (φ n))` under
`HasFiniteMaxGap p .p01`. -/
theorem nextSep_isLittleO_step_dt (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hgap01 : HasFiniteMaxGap p .p01) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    (fun n ↦ nextSep (c n)) =o[atTop] (fun n ↦ t (φ n + 1) - t (φ n)) := by
  intro c
  have hη₁ : Tendsto (fun n ↦ (c n).eta₁) atTop (nhds 0) := by
    change Tendsto (fun n ↦ normalVel (z (t (φ n))) 0 1) atTop (nhds 0)
    exact (h.tendsto_postCollision_normalVel_zero_of_gap hgap01).comp hφ.tendsto_atTop
  have hτ0 : Tendsto (fun n ↦ t (φ n + 1) - t (φ n)) atTop (nhds 0) :=
    h.tendsto_step_dt_zero.comp hφ.tendsto_atTop
  have hsum : Tendsto (fun n ↦ (c n).eta₁ + (t (φ n + 1) - t (φ n))) atTop (nhds 0) := by
    simpa using hη₁.add hτ0
  exact isLittleO_of_isBigO_mul_tendsto_zero
    ((h.nextSep_isBigO_step_dt_mul hpφ).congr_right fun n ↦ mul_comm _ _) hsum

/-- Upper bound `(fun n ↦ (c' n).eta₁) =O[atTop] (fun n ↦ (c n).eta₁ + (-(c n).eta₂) +
τ n * ‖(c n).tang₁‖ ^ 2)`. -/
theorem collisionMap_eta₁_isBigO (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    (fun n ↦ (c' n).eta₁) =O[atTop]
      (fun n ↦ (c n).eta₁ + (-(c n).eta₂) + τ n * ‖(c n).tang₁‖ ^ 2) := by
  intro c c' τ
  rcases h.exists_sep_bound with ⟨B, _, hsepB⟩
  let M := Real.sqrt (8 * totalKineticEnergy (z 0))
  let C : ℝ := max (1 + M * τStar) (1 + B)
  refine IsBigO.of_bound C (Eventually.of_forall fun n ↦ ?_)
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, hτ, hτ_pos, hη₂_pos⟩
  have h1d' : 1 ≤ 1 + nextSep (c n) := by linarith [nextSep_pos hc]
  have hnum1 : 0 ≤ (c n).eta₁ + τ n * ‖(c n).vel₁‖ ^ 2 := by
    have := hc.eta₁_pos.le; positivity
  have hterm1 : |((c n).eta₁ + τ n * ‖(c n).vel₁‖ ^ 2) / (1 + nextSep (c n))| ≤
      (1 + M * τStar) * (c n).eta₁ + τ n * ‖(c n).tang₁‖ ^ 2 := by
    rw [abs_of_nonneg (div_nonneg hnum1 (by linarith))]
    refine (div_le_self hnum1 h1d').trans ?_
    have hprod := h.eta₁_mul_step_dt_le (hpφ n).1 (hpφ n).2
    rw [(c n).norm_sq_vel₁ hc.norm_ω₁]; nlinarith [hc.eta₁_pos]
  have hvel₂_eq : (1 + (c n).sep) * (c n).eta₂ + τ n * ‖(c n).vel₂‖ ^ 2 =
      (1 + (c n).sep) * (c n).eta₂ * Real.sqrt (1 - (c n).zkParam) := by
    dsimp only [τ]; rw [hτ, ← inner_vel₂_collisionMap_ω₂ r (c n),
      inner_vel₂_collisionMap_ω₂_eq r hc]
  have hterm2 : |(1 + r) / 2 * ⟪(c' n).ω₁, (c' n).ω₂⟫ *
        ((1 + (c n).sep) * (c n).eta₂ + τ n * ‖(c n).vel₂‖ ^ 2)| ≤ (1 + B) * (-(c n).eta₂) := by
    have hinner : |(1 + (c n).sep) * (c n).eta₂ + τ n * ‖(c n).vel₂‖ ^ 2| ≤
        (1 + B) * (-(c n).eta₂) := by
      rw [hvel₂_eq, abs_mul, abs_mul, abs_of_pos (by linarith [hc.sep_pos]),
        abs_of_neg hc.eta₂_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsqrt : Real.sqrt (1 - (c n).zkParam) ≤ 1 :=
        Real.sqrt_le_one.mpr (by linarith [hc.zkParam_pos])
      exact (mul_le_of_le_one_right (mul_nonneg (by linarith [hc.sep_pos]) hη₂_pos.le) hsqrt).trans
        (mul_le_mul_of_nonneg_right (by linarith [hsepB (φ n)]) hη₂_pos.le)
    rw [abs_mul, abs_mul]
    calc |(1 + r) / 2| * |⟪(c' n).ω₁, (c' n).ω₂⟫| *
          |(1 + (c n).sep) * (c n).eta₂ + τ n * ‖(c n).vel₂‖ ^ 2|
        ≤ 1 * 1 * ((1 + B) * (-(c n).eta₂)) := by
          gcongr
          · exact h.abs_half_one_add_r_le
          · exact abs_inner_collisionMap_ω_le hc
      _ = (1 + B) * (-(c n).eta₂) := by ring
  have hrhs_nn : 0 ≤ (c n).eta₁ + (-(c n).eta₂) + τ n * ‖(c n).tang₁‖ ^ 2 := by
    have := hc.eta₁_pos.le; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hrhs_nn]
  have heta₁ := collisionMap_eta₁ r (c n)
  dsimp only [τ] at hterm1 hterm2 ⊢; rw [← hτ] at heta₁
  change |(c' n).eta₁| ≤ _; rw [heta₁]
  refine (abs_sub _ _).trans ?_
  have h1le : 1 ≤ C := le_trans (by linarith [hsepB (φ n), hc.sep_pos]) (le_max_right _ _)
  have hMle : 1 + M * τStar ≤ C := le_max_left _ _
  have hBle : 1 + B ≤ C := le_max_right _ _
  nlinarith [hc.eta₁_pos, hη₂_pos, mul_nonneg hτ_pos.le (sq_nonneg ‖(c n).tang₁‖)]

/-- Upper bound `(fun n ↦ (c' n).eta₂) =O[atTop] (fun n ↦ -(c n).eta₂)`. -/
theorem collisionMap_eta₂_isBigO (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    (fun n ↦ (c' n).eta₂) =O[atTop] (fun n ↦ -(c n).eta₂) := by
  intro c c'
  rcases h.exists_sep_bound with ⟨B, _, hsepB⟩
  refine isBigO_of_eventually_nonneg_le (1 + B) (Eventually.of_forall fun n ↦ ?_)
  have hc := h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2
  have hη₂_pos : 0 < -(c n).eta₂ := neg_pos.mpr hc.eta₂_neg
  have heq : (c' n).eta₂ =
      r * (1 + (c n).sep) * Real.sqrt (1 - (c n).zkParam) * (-(c n).eta₂) :=
    collisionMap_eta₂_collSpec r hc
  have hpos : 0 ≤ (c' n).eta₂ := by
    rw [heq]; exact mul_nonneg (mul_nonneg (mul_nonneg h.r_pos.le (by linarith [hc.sep_pos]))
      (Real.sqrt_nonneg _)) hη₂_pos.le
  have hsqrt : Real.sqrt (1 - (c n).zkParam) ≤ 1 :=
    Real.sqrt_le_one.mpr (by linarith [hc.zkParam_pos])
  have hcoeff : r * (1 + (c n).sep) * Real.sqrt (1 - (c n).zkParam) ≤ 1 + B := by
    have h1 : r * (1 + (c n).sep) ≤ 1 * (1 + (c n).sep) :=
      mul_le_mul_of_nonneg_right h.r_lt_one.le (by linarith [hc.sep_pos])
    exact (mul_le_of_le_one_right (mul_nonneg h.r_pos.le (by linarith [hc.sep_pos])) hsqrt).trans
      (h1.trans (by linarith [hsepB (φ n)]))
  exact ⟨hpos, by rw [heq]; exact mul_le_mul_of_nonneg_right hcoeff hη₂_pos.le⟩

end IsInelasticCollapse

end GeneralAsymptoticComparison

end Papers.arxiv_2402_13803
