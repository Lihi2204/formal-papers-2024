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

public import Papers.arxiv_2402_13803.CollisionBridge
public import Mathlib.Data.Nat.Nth
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# General Convergence Properties of Inelastic Collapse

Formalization of inelastic collapse (`IsInelasticCollapse`), convergence of inter-collision
times, positions, contact directions, and separations, counting functions and maximal gaps,
square-summability and vanishing of normal relative velocities, and the singularity-order
dichotomy from Sections 3.1–3.2 (and Introduction / Section 4) of Théophile Dolmaire and
Juan J. L. Velázquez, *Collapse of inelastic hard spheres in dimension $d \geq 2$*
(`arXiv:2402.13803`).

## Main declarations

- `Papers.arxiv_2402_13803.IsInelasticCollapse`, `IsInelasticCollapse.isLUB_range_t`,
  `IsInelasticCollapse.τStar_eq_iSup`, `IsInelasticCollapse.unique_accumulation_point`,
  `IsInelasticCollapse.perm`.
- `IsInelasticCollapse.summable_step_dt`, `IsInelasticCollapse.tsum_step_dt`,
  `IsInelasticCollapse.tendsto_step_dt_zero`, `IsInelasticCollapse.summable_step_dt_sq`.
- `Papers.arxiv_2402_13803.infCollides`, `infCollides_mapPerm`,
  `IsInelasticCollapse.tendsto_pos_at_collision`,
  `IsInelasticCollapse.norm_limitPos_sub_eq_one_of_infCollides`,
  `IsInelasticCollapse.tendsto_contactDir_of_infCollides`,
  `IsInelasticCollapse.tendsto_sep_sub_one_of_infCollides`,
  `IsInelasticCollapse.tendsto_angles_and_spectator_dist_zero`,
  `IsInelasticCollapse.tendsto_spectator_dist_zero_of_not_infCollides`.
- `Papers.arxiv_2402_13803.countingFun`, `Papers.arxiv_2402_13803.HasFiniteMaxGap`,
  `Papers.arxiv_2402_13803.HasFiniteMaxGaps`, `strictMono_countingFun`, `pair_countingFun_eq`,
  `exists_countingFun_eq`, `HasFiniteMaxGap.exists_in_window`.
- `IsInelasticCollapse.summable_postCollision_normalVel_sq_of_gap`,
  `IsInelasticCollapse.tendsto_postCollision_normalVel_zero_of_gap`,
  `IsInelasticCollapse.summable_preCollision_normalVel_sq_of_gap`,
  `IsInelasticCollapse.tendsto_preCollision_normalVel_zero_of_gap`.
- `IsInelasticCollapse.exists_two_infCollides`,
  `IsInelasticCollapse.collapse_order_classification`,
  `IsInelasticCollapse.hasFiniteMaxGaps_of_not_all_infCollides`.

## Source correspondence

Corresponds to `main.tex`, Sections 3.1–3.2 and Introduction /
Section 4.

## Formalization Notes

- In `main.tex`, $\tau_n$ is printed as $t_n - \tau_{n-1}$
  instead of $t_n - t_{n-1}$.
- In `main.tex`, $d_n$ is called the distance between `0`
  and the spectator without excluding `(1, 2)` collisions (where `0` is the spectator). Here
  both `‖x_1(t_n) - x_0(t_n)‖ - 1 → 0` and `‖x_2(t_n) - x_0(t_n)‖ - 1 → 0` hold unconditionally
  under `infCollides p .p01 ∧ infCollides p .p02`, and `‖x_{(p n).other}(t_n) - x_0(t_n)‖ - 1`
  vanishes under `¬ infCollides p .p12` (and whenever `p n ≠ .p12`).
- In the proof of `\label{PROPOSS3.2SommaCompNormlV}`, free-flight variation of `contactDir` and
  the post-collisional factor `-r` are omitted; our proof accounts for both using
  `summable_step_dt_sq` and Cauchy–Schwarz over windows bounded by `K`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace

/-! ### 1. Definition of inelastic collapse -/

section InelasticCollapse

variable {d : ℕ}

/-- Inelastic collapse of a three-particle `r`-inelastic hard-sphere flow on `[0, τStar)` with
collision times `t : ℕ → ℝ` converging to `τStar` and colliding pairs `p : ℕ → Pair`. -/
def IsInelasticCollapse (r : ℝ) (z : ℝ → ThreeBodyState d) (τStar : ℝ)
    (t : ℕ → ℝ) (p : ℕ → Pair) : Prop :=
  0 < r ∧ r < 1 ∧ IsHardSphereFlowOn r z τStar t p ∧
    Filter.Tendsto t Filter.atTop (nhds τStar)

/-- Characterization of `IsInelasticCollapse`. -/
theorem isInelasticCollapse_def (r : ℝ) (z : ℝ → ThreeBodyState d) (τStar : ℝ)
    (t : ℕ → ℝ) (p : ℕ → Pair) :
    IsInelasticCollapse r z τStar t p ↔
      0 < r ∧ r < 1 ∧ IsHardSphereFlowOn r z τStar t p ∧
        Filter.Tendsto t Filter.atTop (nhds τStar) :=
  Iff.rfl

namespace IsInelasticCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- Positivity of the restitution coefficient `0 < r`. -/
theorem r_pos (h : IsInelasticCollapse r z τStar t p) : 0 < r := h.1

/-- Strict upper bound `r < 1` on the restitution coefficient. -/
theorem r_lt_one (h : IsInelasticCollapse r z τStar t p) : r < 1 := h.2.1

/-- Bound `|r| < 1` on the restitution coefficient. -/
theorem abs_r_lt_one (h : IsInelasticCollapse r z τStar t p) : |r| < 1 :=
  abs_lt.mpr ⟨by linarith [h.r_pos], h.r_lt_one⟩

/-- Membership `r ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem r_mem_Icc (h : IsInelasticCollapse r z τStar t p) : r ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by linarith [h.r_pos], h.r_lt_one.le⟩

/-- Underlying `IsHardSphereFlowOn` trajectory. -/
theorem flow (h : IsInelasticCollapse r z τStar t p) : IsHardSphereFlowOn r z τStar t p := h.2.2.1

/-- Convergence `t n → τStar` as `n → ∞`. -/
theorem tendsto_t (h : IsInelasticCollapse r z τStar t p) :
    Filter.Tendsto t Filter.atTop (nhds τStar) := h.2.2.2

/-- Strict monotonicity of the collision-time sequence `t`. -/
theorem strictMono_t (h : IsInelasticCollapse r z τStar t p) : StrictMono t :=
  ((isHardSphereFlowOn_def _ _ _ _ _).mp h.flow).2.2.1

/-- Initial collision time `t 0 = 0`. -/
theorem t_zero (h : IsInelasticCollapse r z τStar t p) : t 0 = 0 :=
  ((isHardSphereFlowOn_def _ _ _ _ _).mp h.flow).2.1

/-- Every collision time satisfies `t n < τStar`. -/
theorem t_lt_τStar (h : IsInelasticCollapse r z τStar t p) (n : ℕ) : t n < τStar :=
  ((isHardSphereFlowOn_def _ _ _ _ _).mp h.flow).2.2.2.1 n

/-- Positivity of the collapsing time `0 < τStar`. -/
theorem τStar_pos (h : IsInelasticCollapse r z τStar t p) : 0 < τStar :=
  ((isHardSphereFlowOn_def _ _ _ _ _).mp h.flow).1

/-- The collapsing time `τStar` is the least upper bound of `Set.range t`. -/
theorem isLUB_range_t (h : IsInelasticCollapse r z τStar t p) : IsLUB (Set.range t) τStar :=
  isLUB_of_tendsto_atTop h.strictMono_t.monotone h.tendsto_t

/-- The collapsing time `τStar` equals `⨆ n, t n`. -/
theorem τStar_eq_iSup (h : IsInelasticCollapse r z τStar t p) : τStar = ⨆ n, t n :=
  (h.isLUB_range_t.ciSup_eq).symm

/-- Uniqueness of the accumulation point: every convergent subsequence of `t` tends to `τStar`.
-/
theorem unique_accumulation_point (h : IsInelasticCollapse r z τStar t p)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {a : ℝ}
    (ha : Filter.Tendsto (fun n ↦ t (φ n)) Filter.atTop (nhds a)) : a = τStar :=
  tendsto_nhds_unique ha (h.tendsto_t.comp hφ.tendsto_atTop)

/-- Any cluster point of `t` at `Filter.atTop` equals `τStar`. -/
theorem eq_of_mapClusterPt (h : IsInelasticCollapse r z τStar t p) {a : ℝ}
    (ha : MapClusterPt a Filter.atTop t) : a = τStar :=
  eq_of_nhds_neBot ((mapClusterPt_def.mp ha).mono h.tendsto_t).neBot

/-- Particle-relabeling invariance of `IsInelasticCollapse`. -/
theorem perm (h : IsInelasticCollapse r z τStar t p) (σ : Equiv.Perm (Fin 3)) :
    IsInelasticCollapse r (fun s ↦ (z s).perm σ) τStar t (fun n ↦ (p n).mapPerm σ) :=
  ⟨h.r_pos, h.r_lt_one, h.flow.perm σ, h.tendsto_t⟩

/-! ### 2. Convergence of inter-collision times -/

/-- Exact `HasSum` identity `HasSum (fun n ↦ t (n + 1) - t n) τStar`. -/
theorem hasSum_step_dt (h : IsInelasticCollapse r z τStar t p) :
    HasSum (fun n ↦ t (n + 1) - t n) τStar := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦
    sub_nonneg.mpr (h.strictMono_t (Nat.lt_succ_self n)).le) τStar).mpr ?_
  have hsum : ∀ n, ∑ k ∈ Finset.range n, (t (k + 1) - t k) = t n := fun n ↦ by
    rw [Finset.sum_range_sub t n, h.t_zero, sub_zero]
  simpa only [hsum] using h.tendsto_t

/-- Summability of the inter-collision times `t (n + 1) - t n`. -/
theorem summable_step_dt (h : IsInelasticCollapse r z τStar t p) :
    Summable (fun n ↦ t (n + 1) - t n) :=
  h.hasSum_step_dt.summable

/-- Exact sum `∑' n, (t (n + 1) - t n) = τStar`. -/
theorem tsum_step_dt (h : IsInelasticCollapse r z τStar t p) :
    (∑' n, (t (n + 1) - t n)) = τStar :=
  h.hasSum_step_dt.tsum_eq

/-- Vanishing of the inter-collision times `t (n + 1) - t n → 0`. -/
theorem tendsto_step_dt_zero (h : IsInelasticCollapse r z τStar t p) :
    Filter.Tendsto (fun n ↦ t (n + 1) - t n) Filter.atTop (nhds 0) :=
  h.summable_step_dt.tendsto_atTop_zero

/-- Square-summability of the inter-collision times `(t (n + 1) - t n) ^ 2`. -/
theorem summable_step_dt_sq (h : IsInelasticCollapse r z τStar t p) :
    Summable (fun n ↦ (t (n + 1) - t n) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (h.summable_step_dt.mul_left τStar)
  have hnonneg : 0 ≤ t (n + 1) - t n := sub_nonneg.mpr (h.strictMono_t (Nat.lt_succ_self n)).le
  have htn : 0 ≤ t n := h.t_zero ▸ h.strictMono_t.monotone (Nat.zero_le n)
  have hle : t (n + 1) - t n ≤ τStar := by linarith [h.t_lt_τStar (n + 1)]
  calc (t (n + 1) - t n) ^ 2 = (t (n + 1) - t n) * (t (n + 1) - t n) := sq _
    _ ≤ τStar * (t (n + 1) - t n) := mul_le_mul_of_nonneg_right hle hnonneg

/-! ### 3. Convergence of positions, contact directions, and separations -/

/-- Convergence of all three particle positions `(z (t n)).pos i` at the collision times. -/
theorem tendsto_pos_at_collision (h : IsInelasticCollapse r z τStar t p) :
    ∃ xBar : Fin 3 → EuclideanSpace ℝ (Fin d),
      ∀ i, Filter.Tendsto (fun n ↦ (z (t n)).pos i) Filter.atTop (nhds (xBar i)) := by
  let M : ℝ := Real.sqrt (2 * totalKineticEnergy (z 0))
  have hlim : ∀ i : Fin 3, ∃ x : EuclideanSpace ℝ (Fin d),
      Filter.Tendsto (fun n ↦ (z (t n)).pos i) Filter.atTop (nhds x) := fun i ↦ by
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable
      (fun n ↦ (t (n + 1) - t n) * M) (fun n ↦ ?_) (h.summable_step_dt.mul_right M))
    have hstep := ((isHardSphereFlowOn_def _ _ _ _ _).mp h.flow).2.2.2.2.2.2.2.2.2 n
    have hpos : (z (t (n + 1))).pos i =
        (z (t n)).pos i + (t (n + 1) - t n) • (z (t n)).vel i := by
      rw [hstep.2.2.2, binaryCollision_pos, preCollisionState_def, freeFlow_pos]
    have hdt : 0 ≤ t (n + 1) - t n := sub_nonneg.mpr (h.strictMono_t (Nat.lt_succ_self n)).le
    rw [dist_eq_norm, hpos, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hdt]
    exact mul_le_mul_of_nonneg_left (h.flow.vel_norm_bound h.r_mem_Icc n i) hdt
  exact ⟨fun i ↦ Classical.choose (hlim i), fun i ↦ Classical.choose_spec (hlim i)⟩

end IsInelasticCollapse

end InelasticCollapse

/-- Pair `q` collides infinitely often along collision sequence `p`. -/
def infCollides (p : ℕ → Pair) (q : Pair) : Prop := ∀ N : ℕ, ∃ n ≥ N, p n = q

/-- Characterization of `infCollides`. -/
theorem infCollides_def (p : ℕ → Pair) (q : Pair) :
    infCollides p q ↔ ∀ N : ℕ, ∃ n ≥ N, p n = q := Iff.rfl

/-- Equivalence between `infCollides p q` and `{n : ℕ | p n = q}.Infinite`. -/
theorem infCollides_iff_infinite (p : ℕ → Pair) (q : Pair) :
    infCollides p q ↔ {n : ℕ | p n = q}.Infinite := by
  rw [infCollides_def, Set.infinite_iff_exists_gt]
  exact ⟨fun h N ↦ let ⟨n, hn, hpn⟩ := h (N + 1); ⟨n, hpn, Nat.lt_of_succ_le hn⟩,
    fun h N ↦ let ⟨n, hpn, hn⟩ := h N; ⟨n, hn.le, hpn⟩⟩

/-- Equivariance of `infCollides` under particle relabeling. -/
@[simp]
theorem infCollides_mapPerm (p : ℕ → Pair) (σ : Equiv.Perm (Fin 3)) (q : Pair) :
    infCollides (fun n ↦ (p n).mapPerm σ) (q.mapPerm σ) ↔ infCollides p q := by
  simp only [infCollides_def, Pair.mapPerm_eq_iff]

namespace IsInelasticCollapse

variable {d : ℕ} {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- If pair `q` collides infinitely often, its limit separation `‖xBar q.snd - xBar q.fst‖`
equals `1`. -/
theorem norm_limitPos_sub_eq_one_of_infCollides (h : IsInelasticCollapse r z τStar t p)
    {xBar : Fin 3 → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, Filter.Tendsto (fun n ↦ (z (t n)).pos i) Filter.atTop (nhds (xBar i)))
    {q : Pair} (hq : infCollides p q) :
    ‖xBar q.snd - xBar q.fst‖ = 1 := by
  have htend : Filter.Tendsto (fun n ↦ ‖(z (t n)).pos q.snd - (z (t n)).pos q.fst‖)
      Filter.atTop (nhds ‖xBar q.snd - xBar q.fst‖) := ((hx q.snd).sub (hx q.fst)).norm
  have hfreq : ∃ᶠ n in Filter.atTop, ‖(z (t n)).pos q.snd - (z (t n)).pos q.fst‖ = 1 := by
    rw [Filter.frequently_atTop]
    intro N; rcases hq N with ⟨n, hn, hpn⟩
    exact ⟨n, hn, by simpa [inContact_def, hpn] using h.flow.inContact_at n⟩
  exact tendsto_nhds_unique_of_frequently_eq htend tendsto_const_nhds hfreq

/-- If pair `q` collides infinitely often, `contactDir (z (t n)).pos q.fst q.snd` converges
to `xBar q.snd - xBar q.fst`. -/
theorem tendsto_contactDir_of_infCollides (h : IsInelasticCollapse r z τStar t p)
    {xBar : Fin 3 → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, Filter.Tendsto (fun n ↦ (z (t n)).pos i) Filter.atTop (nhds (xBar i)))
    {q : Pair} (hq : infCollides p q) :
    Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos q.fst q.snd) Filter.atTop
      (nhds (xBar q.snd - xBar q.fst)) := by
  have hnorm := h.norm_limitPos_sub_eq_one_of_infCollides hx hq
  have hne : xBar q.snd ≠ xBar q.fst :=
    sub_ne_zero.mp (norm_pos_iff.mp (by rw [hnorm]; exact one_pos))
  rw [← contactDir_eq_sub_of_norm_eq_one hnorm]
  exact (continuousAt_contactDir hne).tendsto.comp (tendsto_pi_nhds.mpr hx)

/-- If pair `q` collides infinitely often, its excess separation
`‖(z (t n)).pos q.snd - (z (t n)).pos q.fst‖ - 1` converges to `0`. -/
theorem tendsto_sep_sub_one_of_infCollides (h : IsInelasticCollapse r z τStar t p)
    {q : Pair} (hq : infCollides p q) :
    Filter.Tendsto (fun n ↦ ‖(z (t n)).pos q.snd - (z (t n)).pos q.fst‖ - 1)
      Filter.atTop (nhds 0) := by
  rcases h.tendsto_pos_at_collision with ⟨xBar, hx⟩
  have hnorm := h.norm_limitPos_sub_eq_one_of_infCollides hx hq
  simpa only [hnorm, sub_self] using
    ((((hx q.snd).sub (hx q.fst)).norm).sub (tendsto_const_nhds (x := (1 : ℝ))))

/-- Proposition (`PROPOSS3.2ConveAngleDista`): when particle `0` collides infinitely often with
both `1` and `2`, the contact directions `contactDir (z (t n)).pos 0 1` and
`contactDir (z (t n)).pos 0 2` converge to unit vectors `ω₁Bar` and `ω₂Bar`, and the excess
separations `‖(z (t n)).pos i - (z (t n)).pos 0‖ - 1` (`i = 1, 2`) both converge to `0`. -/
theorem tendsto_angles_and_spectator_dist_zero (h : IsInelasticCollapse r z τStar t p)
    (hp01 : infCollides p .p01) (hp02 : infCollides p .p02) :
    ∃ ω₁Bar ω₂Bar : EuclideanSpace ℝ (Fin d),
      ‖ω₁Bar‖ = 1 ∧ ‖ω₂Bar‖ = 1 ∧
      Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 1) Filter.atTop (nhds ω₁Bar) ∧
      Filter.Tendsto (fun n ↦ contactDir (z (t n)).pos 0 2) Filter.atTop (nhds ω₂Bar) ∧
      Filter.Tendsto (fun n ↦ ‖(z (t n)).pos 1 - (z (t n)).pos 0‖ - 1)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ ‖(z (t n)).pos 2 - (z (t n)).pos 0‖ - 1)
        Filter.atTop (nhds 0) := by
  rcases h.tendsto_pos_at_collision with ⟨xBar, hx⟩
  exact ⟨xBar 1 - xBar 0, xBar 2 - xBar 0,
    by simpa [Pair.snd_p01, Pair.fst_p01] using h.norm_limitPos_sub_eq_one_of_infCollides hx hp01,
    by simpa [Pair.snd_p02, Pair.fst_p02] using h.norm_limitPos_sub_eq_one_of_infCollides hx hp02,
    by simpa [Pair.fst_p01, Pair.snd_p01] using h.tendsto_contactDir_of_infCollides hx hp01,
    by simpa [Pair.fst_p02, Pair.snd_p02] using h.tendsto_contactDir_of_infCollides hx hp02,
    by simpa [Pair.fst_p01, Pair.snd_p01] using h.tendsto_sep_sub_one_of_infCollides hp01,
    by simpa [Pair.fst_p02, Pair.snd_p02] using h.tendsto_sep_sub_one_of_infCollides hp02⟩

/-- On all steps where `p n ≠ .p12` (so particle `0` is involved in collision `n`), the excess
distance `‖(z (t n)).pos (p n).other - (z (t n)).pos 0‖ - 1` vanishes in the limit. -/
theorem tendsto_spectator_dist_zero_of_ne_p12 (h : IsInelasticCollapse r z τStar t p)
    (hp01 : infCollides p .p01) (hp02 : infCollides p .p02) :
    Filter.Tendsto
      (fun n ↦ if p n = .p12 then 0 else ‖(z (t n)).pos (p n).other - (z (t n)).pos 0‖ - 1)
      Filter.atTop (nhds 0) := by
  rcases h.tendsto_angles_and_spectator_dist_zero hp01 hp02 with ⟨_, _, _, _, _, _, h1, h2⟩
  rw [Metric.tendsto_atTop] at h1 h2 ⊢
  intro ε hε
  rcases h1 ε hε with ⟨N₁, hN₁⟩
  rcases h2 ε hε with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  cases hpn : p n with
  | p01 => simpa [hpn, Pair.other_p01] using hN₂ n (le_trans (le_max_right _ _) hn)
  | p02 => simpa [hpn, Pair.other_p02] using hN₁ n (le_trans (le_max_left _ _) hn)
  | p12 => simpa [hpn] using hε

/-- When `0` collides infinitely often with `1` and `2` while `(1, 2)` collides only finitely
many times, the excess distance between `0` and the spectator `(p n).other` converges to `0`. -/
theorem tendsto_spectator_dist_zero_of_not_infCollides
    (h : IsInelasticCollapse r z τStar t p) (hp01 : infCollides p .p01)
    (hp02 : infCollides p .p02) (hp12 : ¬ infCollides p .p12) :
    Filter.Tendsto (fun n ↦ ‖(z (t n)).pos (p n).other - (z (t n)).pos 0‖ - 1)
      Filter.atTop (nhds 0) := by
  rw [infCollides_def] at hp12; push Not at hp12
  rcases hp12 with ⟨N₀, hN₀⟩
  refine (h.tendsto_spectator_dist_zero_of_ne_p12 hp01 hp02).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
  simp [hN₀ n hn]

end IsInelasticCollapse

/-! ### 4. Counting collision functions and maximal gaps -/

section CountingFunctions

/-- Index of the `n`-th collision of pair `q` along collision sequence `p`. -/
noncomputable def countingFun (p : ℕ → Pair) (q : Pair) (n : ℕ) : ℕ :=
  Nat.nth (fun k ↦ p k = q) n

/-- Definitional formula for `countingFun`. -/
theorem countingFun_def (p : ℕ → Pair) (q : Pair) (n : ℕ) :
    countingFun p q n = Nat.nth (fun k ↦ p k = q) n := rfl

/-- `countingFun p q` is strictly monotone when `infCollides p q`. -/
theorem strictMono_countingFun {p : ℕ → Pair} {q : Pair} (hq : infCollides p q) :
    StrictMono (countingFun p q) :=
  Nat.nth_strictMono ((infCollides_iff_infinite p q).mp hq)

/-- Monotone equivalence `countingFun p q m < countingFun p q n ↔ m < n`. -/
theorem countingFun_lt_countingFun {p : ℕ → Pair} {q : Pair} (hq : infCollides p q)
    {m n : ℕ} : countingFun p q m < countingFun p q n ↔ m < n :=
  Nat.nth_lt_nth ((infCollides_iff_infinite p q).mp hq)

/-- Monotone equivalence `countingFun p q m ≤ countingFun p q n ↔ m ≤ n`. -/
theorem countingFun_le_countingFun {p : ℕ → Pair} {q : Pair} (hq : infCollides p q)
    {m n : ℕ} : countingFun p q m ≤ countingFun p q n ↔ m ≤ n :=
  Nat.nth_le_nth ((infCollides_iff_infinite p q).mp hq)

/-- At every `n`, the collision at index `countingFun p q n` has type `q`. -/
theorem pair_countingFun_eq {p : ℕ → Pair} {q : Pair} (hq : infCollides p q) (n : ℕ) :
    p (countingFun p q n) = q :=
  Nat.nth_mem_of_infinite ((infCollides_iff_infinite p q).mp hq) n

/-- Every collision index `k` with `p k = q` lies in the range of `countingFun p q`. -/
theorem exists_countingFun_eq {p : ℕ → Pair} {q : Pair} {k : ℕ} (hk : p k = q) :
    ∃ n : ℕ, countingFun p q n = k :=
  ⟨Nat.count (fun m ↦ p m = q) k, Nat.nth_count hk⟩

/-- No collision strictly between `countingFun p q n` and `countingFun p q (n + 1)` has type
`q`. -/
theorem forall_mem_Ioo_countingFun_ne {p : ℕ → Pair} {q : Pair} (hq : infCollides p q)
    (n : ℕ) {k : ℕ} (hk1 : countingFun p q n < k) (hk2 : k < countingFun p q (n + 1)) :
    p k ≠ q := by
  intro hpk; rcases exists_countingFun_eq hpk with ⟨m, rfl⟩
  have h1 := (countingFun_lt_countingFun hq).mp hk1
  have h2 := (countingFun_lt_countingFun hq).mp hk2
  omega

/-- Particle-relabeling invariance of `countingFun`. -/
@[simp]
theorem countingFun_mapPerm (p : ℕ → Pair) (σ : Equiv.Perm (Fin 3)) (q : Pair) (n : ℕ) :
    countingFun (fun k ↦ (p k).mapPerm σ) (q.mapPerm σ) n = countingFun p q n := by
  simp only [countingFun_def, Pair.mapPerm_eq_iff]

/-- Predicate expressing that pair `q` collides infinitely often with bounded gaps between
consecutive collisions. -/
def HasFiniteMaxGap (p : ℕ → Pair) (q : Pair) : Prop :=
  infCollides p q ∧ ∃ K : ℕ, ∀ n : ℕ, countingFun p q (n + 1) - countingFun p q n ≤ K

/-- Characterization of `HasFiniteMaxGap`. -/
theorem hasFiniteMaxGap_def (p : ℕ → Pair) (q : Pair) :
    HasFiniteMaxGap p q ↔
      infCollides p q ∧ ∃ K : ℕ, ∀ n : ℕ, countingFun p q (n + 1) - countingFun p q n ≤ K :=
  Iff.rfl

/-- Any gap bound `K` for an infinitely colliding pair is strictly positive. -/
theorem HasFiniteMaxGap.pos_of_le {p : ℕ → Pair} {q : Pair} (hq : infCollides p q)
    {K : ℕ} (hK : ∀ n, countingFun p q (n + 1) - countingFun p q n ≤ K) : 0 < K := by
  have hlt := strictMono_countingFun hq zero_lt_one
  have hle : countingFun p q 1 - countingFun p q 0 ≤ K := by simpa using hK 0
  omega

/-- Extracts a positive maximal gap bound `K > 0` from `HasFiniteMaxGap p q`. -/
theorem HasFiniteMaxGap.exists_pos_gap {p : ℕ → Pair} {q : Pair}
    (hgap : HasFiniteMaxGap p q) :
    ∃ K : ℕ, 0 < K ∧ ∀ n, countingFun p q (n + 1) - countingFun p q n ≤ K :=
  let ⟨hq, K, hK⟩ := hgap
  ⟨K, HasFiniteMaxGap.pos_of_le hq hK, hK⟩

private lemma exists_interval_of_ge {p : ℕ → Pair} {q : Pair} (hq : infCollides p q)
    {K : ℕ} (hK : ∀ n, countingFun p q (n + 1) - countingFun p q n ≤ K)
    {m : ℕ} (hm : countingFun p q 0 ≤ m) :
    ∃ i : ℕ, countingFun p q i ≤ m ∧ m < countingFun p q (i + 1) ∧
      m < countingFun p q i + K := by
  have hex : ∃ j : ℕ, m < countingFun p q j :=
    ⟨m + 1, lt_of_lt_of_le (Nat.lt_succ_self m) ((strictMono_countingFun hq).id_le (m + 1))⟩
  classical
  let j := Nat.find hex
  have hj_lt : m < countingFun p q j := Nat.find_spec hex
  have hj_pos : 0 < j := (countingFun_lt_countingFun hq).mp (lt_of_le_of_lt hm hj_lt)
  let i := j - 1
  have hi_succ : i + 1 = j := by omega
  have hi_le := not_lt.mp (Nat.find_min hex (show i < j by omega))
  have hm_succ : m < countingFun p q (i + 1) := hi_succ ▸ hj_lt
  have hgap_i := hK i
  exact ⟨i, hi_le, hm_succ, by omega⟩

/-- For any `m ≥ countingFun p q 1`, locates `i ≥ 1` bracketing `m` between consecutive
`q`-collision indices within gap `K`. -/
theorem HasFiniteMaxGap.exists_interval {p : ℕ → Pair} {q : Pair}
    (hgap : HasFiniteMaxGap p q) {K : ℕ}
    (hK : ∀ n, countingFun p q (n + 1) - countingFun p q n ≤ K)
    {m : ℕ} (hm : countingFun p q 1 ≤ m) :
    ∃ i : ℕ, 1 ≤ i ∧ countingFun p q i ≤ m ∧ m < countingFun p q (i + 1) ∧
      m < countingFun p q i + K := by
  have h01 := (strictMono_countingFun hgap.1).monotone zero_le_one
  rcases exists_interval_of_ge hgap.1 hK (h01.trans hm) with ⟨i, hi_le, hm_succ, hm_K⟩
  have hlt := (countingFun_lt_countingFun hgap.1).mp (lt_of_le_of_lt hm hm_succ)
  exact ⟨i, by omega, hi_le, hm_succ, hm_K⟩

/-- Window lemma: for any `m ≥ countingFun p q 0`, there exists a `q`-collision `n ≤ m` with
`m < n + K`. -/
theorem HasFiniteMaxGap.exists_in_window {p : ℕ → Pair} {q : Pair}
    (hgap : HasFiniteMaxGap p q) {K : ℕ}
    (hK : ∀ n, countingFun p q (n + 1) - countingFun p q n ≤ K)
    {m : ℕ} (hm : countingFun p q 0 ≤ m) :
    ∃ n ≤ m, m < n + K ∧ p n = q :=
  let ⟨i, hi_le, _, hm_K⟩ := exists_interval_of_ge hgap.1 hK hm
  ⟨countingFun p q i, hi_le, hm_K, pair_countingFun_eq hgap.1 i⟩

/-- Particle-relabeling invariance of `HasFiniteMaxGap`. -/
@[simp]
theorem hasFiniteMaxGap_mapPerm (p : ℕ → Pair) (σ : Equiv.Perm (Fin 3)) (q : Pair) :
    HasFiniteMaxGap (fun k ↦ (p k).mapPerm σ) (q.mapPerm σ) ↔ HasFiniteMaxGap p q := by
  simp only [hasFiniteMaxGap_def, infCollides_mapPerm, countingFun_mapPerm]

/-- Predicate expressing that every infinitely colliding pair in `p` has finite maximal gap.
-/
def HasFiniteMaxGaps (p : ℕ → Pair) : Prop :=
  ∀ q : Pair, infCollides p q → HasFiniteMaxGap p q

/-- Characterization of `HasFiniteMaxGaps`. -/
theorem hasFiniteMaxGaps_def (p : ℕ → Pair) :
    HasFiniteMaxGaps p ↔ ∀ q : Pair, infCollides p q → HasFiniteMaxGap p q := Iff.rfl

/-- Particle-relabeling invariance of `HasFiniteMaxGaps`. -/
@[simp]
theorem hasFiniteMaxGaps_mapPerm (p : ℕ → Pair) (σ : Equiv.Perm (Fin 3)) :
    HasFiniteMaxGaps (fun k ↦ (p k).mapPerm σ) ↔ HasFiniteMaxGaps p := by
  simp only [hasFiniteMaxGaps_def]
  refine ⟨fun h q hq ↦ (hasFiniteMaxGap_mapPerm p σ q).mp
    (h (q.mapPerm σ) ((infCollides_mapPerm p σ q).mpr hq)), fun h q hq ↦ ?_⟩
  have hq' : infCollides p (q.mapPerm σ⁻¹) := by
    simpa only [← infCollides_mapPerm p σ (q.mapPerm σ⁻¹), Pair.mapPerm_mapPerm_inv] using hq
  simpa only [Pair.mapPerm_mapPerm_inv] using
    (hasFiniteMaxGap_mapPerm p σ (q.mapPerm σ⁻¹)).mpr (h (q.mapPerm σ⁻¹) hq')

end CountingFunctions

/-! ### 5. Square-summability and vanishing of normal relative velocities -/

section NormalVelSummability

variable {d : ℕ}

private lemma norm_unit_sub_unit_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : E} (hu : 1 ≤ ‖u‖) (hw : 1 ≤ ‖w‖) :
    ‖‖u‖⁻¹ • u - ‖w‖⁻¹ • w‖ ≤ 2 * ‖u - w‖ := by
  have hu0 : ‖u‖ ≠ 0 := by linarith
  have hw0 : ‖w‖ ≠ 0 := by linarith
  have hdecomp : ‖u‖⁻¹ • u - ‖w‖⁻¹ • w =
      ‖u‖⁻¹ • (u - w) + ((‖w‖ - ‖u‖) / (‖u‖ * ‖w‖)) • w := by
    rw [show (‖w‖ - ‖u‖) / (‖u‖ * ‖w‖) = ‖u‖⁻¹ - ‖w‖⁻¹ by field_simp [hu0, hw0],
      smul_sub, sub_smul]
    abel
  have h1 : ‖‖u‖⁻¹ • (u - w)‖ ≤ ‖u - w‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg u)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hu)
  have h2 : ‖((‖w‖ - ‖u‖) / (‖u‖ * ‖w‖)) • w‖ ≤ ‖u - w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (by linarith : 0 < ‖u‖), abs_of_pos (by linarith : 0 < ‖w‖),
      show |‖w‖ - ‖u‖| / (‖u‖ * ‖w‖) * ‖w‖ = |‖w‖ - ‖u‖| / ‖u‖ by field_simp [hw0],
      div_le_iff₀ (by linarith : 0 < ‖u‖)]
    exact (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le u w : |‖w‖ - ‖u‖| ≤ ‖u - w‖).trans
      (le_mul_of_one_le_right (norm_nonneg _) hu)
  calc ‖‖u‖⁻¹ • u - ‖w‖⁻¹ • w‖
      = ‖‖u‖⁻¹ • (u - w) + ((‖w‖ - ‖u‖) / (‖u‖ * ‖w‖)) • w‖ := by rw [hdecomp]
    _ ≤ ‖‖u‖⁻¹ • (u - w)‖ + ‖((‖w‖ - ‖u‖) / (‖u‖ * ‖w‖)) • w‖ := norm_add_le _ _
    _ ≤ 2 * ‖u - w‖ := by linarith

private lemma abs_normalVel_freeFlow_sub_le {z₀ : ThreeBodyState d}
    (hz₀ : z₀ ∈ phaseSpace d) {τ : ℝ} (hτ : 0 ≤ τ)
    (hfree : freeFlow τ z₀ ∈ phaseSpace d) {q : Pair} :
    |normalVel (freeFlow τ z₀) q.fst q.snd - normalVel z₀ q.fst q.snd| ≤
      2 * ‖z₀.vel q.snd - z₀.vel q.fst‖ ^ 2 * τ := by
  have hu := (mem_phaseSpace_iff.mp hfree) q.snd q.fst q.fst_ne_snd.symm
  have hw := (mem_phaseSpace_iff.mp hz₀) q.snd q.fst q.fst_ne_snd.symm
  have hdiff_pos :
      ((freeFlow τ z₀).pos q.snd - (freeFlow τ z₀).pos q.fst) -
        (z₀.pos q.snd - z₀.pos q.fst) = τ • (z₀.vel q.snd - z₀.vel q.fst) := by
    simp only [freeFlow_pos]; module
  have hdir_bound :
      ‖contactDir (freeFlow τ z₀).pos q.fst q.snd - contactDir z₀.pos q.fst q.snd‖ ≤
        2 * (τ * ‖z₀.vel q.snd - z₀.vel q.fst‖) := by
    rw [contactDir_def, contactDir_def]
    calc ‖‖(freeFlow τ z₀).pos q.snd - (freeFlow τ z₀).pos q.fst‖⁻¹ •
            ((freeFlow τ z₀).pos q.snd - (freeFlow τ z₀).pos q.fst) -
            ‖z₀.pos q.snd - z₀.pos q.fst‖⁻¹ • (z₀.pos q.snd - z₀.pos q.fst)‖
        ≤ 2 * ‖((freeFlow τ z₀).pos q.snd - (freeFlow τ z₀).pos q.fst) -
            (z₀.pos q.snd - z₀.pos q.fst)‖ := norm_unit_sub_unit_le hu hw
      _ = 2 * (τ * ‖z₀.vel q.snd - z₀.vel q.fst‖) := by
            rw [hdiff_pos, norm_smul, Real.norm_of_nonneg hτ]
  rw [normalVel_def, normalVel_def, freeFlow_vel, ← inner_sub_right]
  calc |⟪z₀.vel q.snd - z₀.vel q.fst,
          contactDir (freeFlow τ z₀).pos q.fst q.snd - contactDir z₀.pos q.fst q.snd⟫|
      ≤ ‖z₀.vel q.snd - z₀.vel q.fst‖ *
          ‖contactDir (freeFlow τ z₀).pos q.fst q.snd -
            contactDir z₀.pos q.fst q.snd‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖z₀.vel q.snd - z₀.vel q.fst‖ * (2 * (τ * ‖z₀.vel q.snd - z₀.vel q.fst‖)) :=
        mul_le_mul_of_nonneg_left hdir_bound (norm_nonneg _)
    _ = 2 * ‖z₀.vel q.snd - z₀.vel q.fst‖ ^ 2 * τ := by ring

private lemma binaryCollision_vel_sub (r : ℝ) {a b : Fin 3} (hab : a ≠ b)
    (z : ThreeBodyState d) (k : Fin 3) :
    (binaryCollision r a b z).vel k - z.vel k =
      if k = a then ((1 + r) / 2 * normalVel z a b) • contactDir z.pos a b
      else if k = b then -(((1 + r) / 2 * normalVel z a b) • contactDir z.pos a b)
      else 0 := by
  by_cases hka : k = a
  · subst hka; simp [binaryCollision_vel_fst]
  · by_cases hkb : k = b
    · subst hkb; simp [hka, binaryCollision_vel_snd r hab]
    · simp [hka, hkb, binaryCollision_vel_of_ne r hka hkb]

private lemma norm_binaryCollision_relVel_sub_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {p' q : Pair} (hne : p' ≠ q) (z : ThreeBodyState d) (hz : z ∈ phaseSpace d) :
    |normalVel (binaryCollision r p'.fst p'.snd z) q.fst q.snd - normalVel z q.fst q.snd| ≤
      |normalVel z p'.fst p'.snd| := by
  let imp := ((1 + r) / 2 * normalVel z p'.fst p'.snd) • contactDir z.pos p'.fst p'.snd
  have hsub_eq :
      ((binaryCollision r p'.fst p'.snd z).vel q.snd -
        (binaryCollision r p'.fst p'.snd z).vel q.fst) - (z.vel q.snd - z.vel q.fst) =
        ((binaryCollision r p'.fst p'.snd z).vel q.snd - z.vel q.snd) -
          ((binaryCollision r p'.fst p'.snd z).vel q.fst - z.vel q.fst) := by module
  have hvel_sub :
      ((binaryCollision r p'.fst p'.snd z).vel q.snd -
        (binaryCollision r p'.fst p'.snd z).vel q.fst) - (z.vel q.snd - z.vel q.fst) = imp ∨
      ((binaryCollision r p'.fst p'.snd z).vel q.snd -
        (binaryCollision r p'.fst p'.snd z).vel q.fst) - (z.vel q.snd - z.vel q.fst) = -imp := by
    rw [hsub_eq, binaryCollision_vel_sub r p'.fst_ne_snd z q.snd,
      binaryCollision_vel_sub r p'.fst_ne_snd z q.fst]
    cases p' <;> cases q
    all_goals first
      | exact absurd rfl hne
      | (simp only [Pair.fst_p01, Pair.snd_p01, Pair.fst_p02, Pair.snd_p02,
          Pair.fst_p12, Pair.snd_p12]; norm_num [imp])
  have hnorm_pair : ∀ u : Pair, ‖contactDir z.pos u.fst u.snd‖ ≤ 1 := fun u ↦ by
    have hsep := (mem_phaseSpace_iff.mp hz) u.snd u.fst u.fst_ne_snd.symm
    rw [norm_contactDir_of_ne (sub_ne_zero.mp (norm_pos_iff.mp (by linarith)))]
  have himp_norm : ‖imp‖ ≤ |normalVel z p'.fst p'.snd| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hc : |(1 + r) / 2| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hp := hnorm_pair p'
    calc |(1 + r) / 2| * |normalVel z p'.fst p'.snd| * ‖contactDir z.pos p'.fst p'.snd‖
        ≤ 1 * |normalVel z p'.fst p'.snd| * 1 := by gcongr
      _ = |normalVel z p'.fst p'.snd| := by ring
  have hnorm_diff :
      ‖((binaryCollision r p'.fst p'.snd z).vel q.snd -
        (binaryCollision r p'.fst p'.snd z).vel q.fst) -
        (z.vel q.snd - z.vel q.fst)‖ ≤ |normalVel z p'.fst p'.snd| := by
    rcases hvel_sub with h1 | h2
    · rwa [h1]
    · rwa [h2, norm_neg]
  rw [normalVel_def, normalVel_def, binaryCollision_pos, ← inner_sub_left]
  have hq := hnorm_pair q
  calc |⟪((binaryCollision r p'.fst p'.snd z).vel q.snd -
          (binaryCollision r p'.fst p'.snd z).vel q.fst) -
          (z.vel q.snd - z.vel q.fst), contactDir z.pos q.fst q.snd⟫|
      ≤ ‖((binaryCollision r p'.fst p'.snd z).vel q.snd -
            (binaryCollision r p'.fst p'.snd z).vel q.fst) -
            (z.vel q.snd - z.vel q.fst)‖ * ‖contactDir z.pos q.fst q.snd‖ :=
          abs_real_inner_le_norm _ _
    _ ≤ |normalVel z p'.fst p'.snd| * 1 := by gcongr
    _ = |normalVel z p'.fst p'.snd| := mul_one _

private lemma abs_sum_Ico_telescope {f g : ℕ → ℝ} {n m : ℕ} (hnm : n ≤ m)
    (hg : ∀ k ∈ Finset.Ico n m, |f (k + 1) - f k| ≤ g k) :
    |f m| ≤ |f n| + ∑ k ∈ Finset.Ico n m, g k := by
  have htel : f m = f n + ∑ k ∈ Finset.Ico n m, (f (k + 1) - f k) := by
    rw [Finset.sum_Ico_sub f hnm]; ring
  rw [htel]
  calc |f n + ∑ k ∈ Finset.Ico n m, (f (k + 1) - f k)|
      ≤ |f n| + |∑ k ∈ Finset.Ico n m, (f (k + 1) - f k)| := abs_add_le _ _
    _ ≤ |f n| + ∑ k ∈ Finset.Ico n m, |f (k + 1) - f k| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ |f n| + ∑ k ∈ Finset.Ico n m, g k := by gcongr; exact hg _ ‹_›

private lemma tendsto_zero_of_sq_tendsto_zero {f : ℕ → ℝ}
    (hf : Filter.Tendsto (fun n ↦ f n ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  rcases hf (ε ^ 2) (sq_pos_of_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hdist
  rw [Real.dist_eq, sub_zero]
  nlinarith [sq_abs (f n), abs_nonneg (f n)]

namespace IsInelasticCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

private lemma abs_preCollision_sub_postCollision_le
    (h : IsInelasticCollapse r z τStar t p) (q : Pair) (k : ℕ) :
    |normalVel (preCollisionState z t k) q.fst q.snd - normalVel (z (t k)) q.fst q.snd| ≤
      16 * totalKineticEnergy (z 0) * (t (k + 1) - t k) := by
  have hstep := ((isHardSphereFlowOn_def _ _ _ _ _).mp h.flow).2.2.2.2.2.2.2.2.2 k
  have hdt : 0 ≤ t (k + 1) - t k := sub_nonneg.mpr (h.strictMono_t (Nat.lt_succ_self k)).le
  have hfree_mem : freeFlow (t (k + 1) - t k) (z (t k)) ∈ phaseSpace d := by
    rw [← preCollisionState_def]
    exact mem_phaseSpace_of_inContact_otherPairsInterior hstep.1 hstep.2.1
  have hb := abs_normalVel_freeFlow_sub_le (h.flow.mem_phaseSpace_at k) hdt hfree_mem (q := q)
  rw [← preCollisionState_def] at hb
  have hv_rel : ‖(z (t k)).vel q.snd - (z (t k)).vel q.fst‖ ≤
      2 * Real.sqrt (2 * totalKineticEnergy (z 0)) :=
    (norm_sub_le _ _).trans (by
      linarith [h.flow.vel_norm_bound h.r_mem_Icc k q.snd,
        h.flow.vel_norm_bound h.r_mem_Icc k q.fst])
  have hv_sq : ‖(z (t k)).vel q.snd - (z (t k)).vel q.fst‖ ^ 2 ≤
      8 * totalKineticEnergy (z 0) := by
    have hE : 0 ≤ 2 * totalKineticEnergy (z 0) :=
      mul_nonneg two_pos.le (totalKineticEnergy_nonneg (z 0))
    have hnn : 0 ≤ ‖(z (t k)).vel q.snd - (z (t k)).vel q.fst‖ := norm_nonneg _
    calc ‖(z (t k)).vel q.snd - (z (t k)).vel q.fst‖ ^ 2
        ≤ (2 * Real.sqrt (2 * totalKineticEnergy (z 0))) ^ 2 := by nlinarith
      _ = 8 * totalKineticEnergy (z 0) := by rw [mul_pow, Real.sq_sqrt hE]; ring
  calc |normalVel (preCollisionState z t k) q.fst q.snd - normalVel (z (t k)) q.fst q.snd|
      ≤ 2 * ‖(z (t k)).vel q.snd - (z (t k)).vel q.fst‖ ^ 2 * (t (k + 1) - t k) := hb
    _ ≤ 2 * (8 * totalKineticEnergy (z 0)) * (t (k + 1) - t k) := by gcongr
    _ = 16 * totalKineticEnergy (z 0) * (t (k + 1) - t k) := by ring

private lemma abs_postCollision_step_sub_le (h : IsInelasticCollapse r z τStar t p)
    {q : Pair} {k : ℕ} (hk : p (k + 1) ≠ q) :
    |normalVel (z (t (k + 1))) q.fst q.snd - normalVel (z (t k)) q.fst q.snd| ≤
      |normalVel (preCollisionState z t k) (p (k + 1)).fst (p (k + 1)).snd| +
        16 * totalKineticEnergy (z 0) * (t (k + 1) - t k) := by
  have hstep := ((isHardSphereFlowOn_def _ _ _ _ _).mp h.flow).2.2.2.2.2.2.2.2.2 k
  have hpre_mem : preCollisionState z t k ∈ phaseSpace d :=
    mem_phaseSpace_of_inContact_otherPairsInterior hstep.1 hstep.2.1
  have hcol :
      |normalVel (z (t (k + 1))) q.fst q.snd -
        normalVel (preCollisionState z t k) q.fst q.snd| ≤
      |normalVel (preCollisionState z t k) (p (k + 1)).fst (p (k + 1)).snd| := by
    rw [hstep.2.2.2]
    exact norm_binaryCollision_relVel_sub_le h.r_pos.le h.r_lt_one.le hk
      (preCollisionState z t k) hpre_mem
  have hfree := h.abs_preCollision_sub_postCollision_le q k
  calc |normalVel (z (t (k + 1))) q.fst q.snd - normalVel (z (t k)) q.fst q.snd|
      ≤ |normalVel (z (t (k + 1))) q.fst q.snd -
            normalVel (preCollisionState z t k) q.fst q.snd| +
          |normalVel (preCollisionState z t k) q.fst q.snd -
            normalVel (z (t k)) q.fst q.snd| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (normalVel (z (t (k + 1))) q.fst q.snd - normalVel (preCollisionState z t k) q.fst q.snd)
          (normalVel (preCollisionState z t k) q.fst q.snd - normalVel (z (t k)) q.fst q.snd)
    _ ≤ |normalVel (preCollisionState z t k) (p (k + 1)).fst (p (k + 1)).snd| +
          16 * totalKineticEnergy (z 0) * (t (k + 1) - t k) := add_le_add hcol hfree

/-- Proposition (`PROPOSS3.2SommaCompNormlV`, post-collisional version): under
`IsInelasticCollapse` and `HasFiniteMaxGap p q`, the post-collisional normal velocities
`normalVel (z (t n)) q.fst q.snd` are square-summable. -/
theorem summable_postCollision_normalVel_sq_of_gap
    (h : IsInelasticCollapse r z τStar t p) {q : Pair} (hgap : HasFiniteMaxGap p q) :
    Summable (fun n ↦ normalVel (z (t n)) q.fst q.snd ^ 2) := by
  let C : ℝ := 16 * totalKineticEnergy (z 0)
  let a : ℕ → ℝ := fun k ↦ normalVel (preCollisionState z t k) (p (k + 1)).fst (p (k + 1)).snd
  let τ : ℕ → ℝ := fun k ↦ t (k + 1) - t k
  let b : ℕ → ℝ := fun k ↦ |a k| + C * τ k
  let η : ℕ → ℝ := fun k ↦ normalVel (z (t k)) q.fst q.snd
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (totalKineticEnergy_nonneg (z 0))
  have hτ_nn : ∀ k, 0 ≤ τ k := fun k ↦ sub_nonneg.mpr (h.strictMono_t (Nat.lt_succ_self k)).le
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ add_nonneg (abs_nonneg _) (mul_nonneg hC (hτ_nn k))
  have hb_sq : Summable (fun k ↦ b k ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (((h.flow.summable_preCollision_normalVel_sq h.abs_r_lt_one).mul_left 2).add
        (h.summable_step_dt_sq.mul_left (2 * C ^ 2)))
    have h2ab : 2 * |a k| * (C * τ k) ≤ |a k| ^ 2 + (C * τ k) ^ 2 := by
      nlinarith [sq_nonneg (|a k| - C * τ k)]
    calc b k ^ 2 = |a k| ^ 2 + 2 * |a k| * (C * τ k) + (C * τ k) ^ 2 := by dsimp [b]; ring
      _ ≤ 2 * a k ^ 2 + 2 * C ^ 2 * τ k ^ 2 := by rw [← sq_abs (a k)]; linarith
  rcases hgap.exists_pos_gap with ⟨K, _, hK⟩
  let G : ℕ → ℝ := fun n₀ ↦ (K : ℝ) * ∑ j ∈ Finset.range K, b (n₀ + j) ^ 2
  have hG : Summable G :=
    (summable_sum fun j _ ↦ (summable_nat_add_iff j).mpr hb_sq).mul_left (K : ℝ)
  have hbound : ∀ᶠ n₀ in Filter.atTop, ‖η (n₀ + K) ^ 2‖ ≤ G n₀ := by
    rw [Filter.eventually_atTop]
    refine ⟨countingFun p q 1, fun n₀ hn₀ ↦ ?_⟩
    let m := n₀ + K
    rcases hgap.exists_interval hK (le_trans hn₀ (Nat.le_add_right n₀ K)) with
      ⟨i, hi1, hi_le, hm_lt, hm_K⟩
    let n := countingFun p q i
    have hn_pos : 1 ≤ n := by
      have h0i := (countingFun_lt_countingFun hgap.1).mpr hi1
      omega
    let n' := n - 1
    have hn_eq : n' + 1 = n := by omega
    have hη_n : |η n| ≤ b n' := by
      have hstep := ((isHardSphereFlowOn_def _ _ _ _ _).mp h.flow).2.2.2.2.2.2.2.2.2 n'
      have hpn : p (n' + 1) = q := by rw [hn_eq]; exact pair_countingFun_eq hgap.1 i
      have hη_eq : η n = -r * a n' := by
        dsimp only [η, a]; rw [← hn_eq, hstep.2.2.2, hpn, binaryCollision_normalVel]
      rw [hη_eq, abs_mul, abs_neg, abs_of_pos h.r_pos]
      exact (mul_le_of_le_one_left (abs_nonneg _) h.r_lt_one.le).trans
        (le_add_of_nonneg_right (mul_nonneg hC (hτ_nn n')))
    have hstep_b : ∀ k ∈ Finset.Ico n m, |η (k + 1) - η k| ≤ b k := fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      exact h.abs_postCollision_step_sub_le
        (forall_mem_Ioo_countingFun_ne hgap.1 i (by omega) (by omega))
    have hsum_eq : b n' + ∑ k ∈ Finset.Ico n m, b k = ∑ k ∈ Finset.Ico n' m, b k := by
      rw [← hn_eq, Finset.sum_eq_sum_Ico_succ_bot (show n' < m by omega)]
    have hη_m : |η m| ≤ ∑ k ∈ Finset.Ico n₀ (n₀ + K), b k :=
      calc |η m| ≤ |η n| + ∑ k ∈ Finset.Ico n m, b k := abs_sum_Ico_telescope hi_le hstep_b
        _ ≤ b n' + ∑ k ∈ Finset.Ico n m, b k := by gcongr
        _ = ∑ k ∈ Finset.Ico n' m, b k := hsum_eq
        _ ≤ ∑ k ∈ Finset.Ico n₀ (n₀ + K), b k :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico (by omega) le_rfl) (fun k _ _ ↦ hb_nn k)
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ico n₀ (n₀ + K)) (f := b)
    have hcard : (Finset.Ico n₀ (n₀ + K)).card = K := by rw [Nat.card_Ico]; omega
    have hsum_range : ∑ k ∈ Finset.Ico n₀ (n₀ + K), b k ^ 2 =
        ∑ j ∈ Finset.range K, b (n₀ + j) ^ 2 := by rw [Finset.sum_Ico_eq_sum_range]; simp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc η (n₀ + K) ^ 2 = |η m| ^ 2 := (sq_abs (η m)).symm
      _ ≤ (∑ k ∈ Finset.Ico n₀ (n₀ + K), b k) ^ 2 := by nlinarith [abs_nonneg (η m)]
      _ ≤ ((Finset.Ico n₀ (n₀ + K)).card : ℝ) * ∑ k ∈ Finset.Ico n₀ (n₀ + K), b k ^ 2 := hcs
      _ = G n₀ := by rw [hcard, hsum_range]
  exact (summable_nat_add_iff K).mp (Summable.of_norm_bounded_eventually_nat hG hbound)

/-- Proposition (`PROPOSS3.2SommaCompNormlV`, post-collisional limit): under
`IsInelasticCollapse` and `HasFiniteMaxGap p q`, `normalVel (z (t n)) q.fst q.snd → 0`. -/
theorem tendsto_postCollision_normalVel_zero_of_gap
    (h : IsInelasticCollapse r z τStar t p) {q : Pair} (hgap : HasFiniteMaxGap p q) :
    Filter.Tendsto (fun n ↦ normalVel (z (t n)) q.fst q.snd) Filter.atTop (nhds 0) :=
  tendsto_zero_of_sq_tendsto_zero
    (h.summable_postCollision_normalVel_sq_of_gap hgap).tendsto_atTop_zero

/-- Proposition (`PROPOSS3.2SommaCompNormlV`, pre-collisional version): under
`IsInelasticCollapse` and `HasFiniteMaxGap p q`, the pre-collisional normal velocities
`normalVel (preCollisionState z t n) q.fst q.snd` are square-summable. -/
theorem summable_preCollision_normalVel_sq_of_gap
    (h : IsInelasticCollapse r z τStar t p) {q : Pair} (hgap : HasFiniteMaxGap p q) :
    Summable (fun n ↦ normalVel (preCollisionState z t n) q.fst q.snd ^ 2) := by
  let C : ℝ := 16 * totalKineticEnergy (z 0)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
    (((h.summable_postCollision_normalVel_sq_of_gap hgap).mul_left 2).add
      (h.summable_step_dt_sq.mul_left (2 * C ^ 2)))
  have hfree := h.abs_preCollision_sub_postCollision_le q n
  let u := normalVel (z (t n)) q.fst q.snd
  let v := normalVel (preCollisionState z t n) q.fst q.snd - u
  have hv_sq : v ^ 2 ≤ C ^ 2 * (t (n + 1) - t n) ^ 2 := by
    have hC_nn : 0 ≤ C * (t (n + 1) - t n) :=
      mul_nonneg (mul_nonneg (by norm_num) (totalKineticEnergy_nonneg (z 0)))
        (sub_nonneg.mpr (h.strictMono_t (Nat.lt_succ_self n)).le)
    calc v ^ 2 = |v| ^ 2 := (sq_abs v).symm
      _ ≤ (C * (t (n + 1) - t n)) ^ 2 := by nlinarith [abs_nonneg v]
      _ = C ^ 2 * (t (n + 1) - t n) ^ 2 := by ring
  have h2uv : 2 * u * v ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (u - v)]
  calc normalVel (preCollisionState z t n) q.fst q.snd ^ 2
      = u ^ 2 + 2 * u * v + v ^ 2 := by dsimp [u, v]; ring
    _ ≤ 2 * u ^ 2 + 2 * (C ^ 2 * (t (n + 1) - t n) ^ 2) := by linarith
    _ = 2 * normalVel (z (t n)) q.fst q.snd ^ 2 + 2 * C ^ 2 * (t (n + 1) - t n) ^ 2 := by ring

/-- Proposition (`PROPOSS3.2SommaCompNormlV`, pre-collisional limit): under
`IsInelasticCollapse` and `HasFiniteMaxGap p q`,
`normalVel (preCollisionState z t n) q.fst q.snd → 0`. -/
theorem tendsto_preCollision_normalVel_zero_of_gap
    (h : IsInelasticCollapse r z τStar t p) {q : Pair} (hgap : HasFiniteMaxGap p q) :
    Filter.Tendsto (fun n ↦ normalVel (preCollisionState z t n) q.fst q.snd)
      Filter.atTop (nhds 0) :=
  tendsto_zero_of_sq_tendsto_zero
    (h.summable_preCollision_normalVel_sq_of_gap hgap).tendsto_atTop_zero

end IsInelasticCollapse

end NormalVelSummability

/-! ### 6. Singularity order classification -/

section OrderClassification

variable {d : ℕ}

namespace IsInelasticCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- At least two distinct pairs collide infinitely often during any inelastic collapse. -/
theorem exists_two_infCollides (h : IsInelasticCollapse r z τStar t p) :
    ∃ q₁ q₂ : Pair, q₁ ≠ q₂ ∧ infCollides p q₁ ∧ infCollides p q₂ := by
  have hex1 : ∃ q₁ : Pair, infCollides p q₁ := by
    by_contra hnone; push Not at hnone; simp only [infCollides_def] at hnone; push Not at hnone
    rcases hnone .p01 with ⟨N₁, hN₁⟩
    rcases hnone .p02 with ⟨N₂, hN₂⟩
    rcases hnone .p12 with ⟨N₃, hN₃⟩
    let N := max N₁ (max N₂ N₃)
    cases hpN : p N
    · exact hN₁ N (le_max_left _ _) hpN
    · exact hN₂ N (le_trans (le_max_left _ _) (le_max_right _ _)) hpN
    · exact hN₃ N (le_trans (le_max_right _ _) (le_max_right _ _)) hpN
  rcases hex1 with ⟨q₁, hq₁⟩
  by_contra hno2; push Not at hno2
  have hfin : ∀ q : Pair, q ≠ q₁ → ∃ N : ℕ, ∀ n ≥ N, p n ≠ q := fun q hne ↦ by
    have hnot : ¬ infCollides p q := hno2 q₁ q hne.symm hq₁
    rw [infCollides_def] at hnot; push Not at hnot; exact hnot
  classical
  let Nof : Pair → ℕ := fun q ↦ if hq : q = q₁ then 0 else Classical.choose (hfin q hq)
  let N := max (Nof .p01) (max (Nof .p02) (Nof .p12))
  have hconst : ∀ n ≥ N, p n = q₁ := fun n hn ↦ by
    by_contra hne
    have hn_ge : Nof (p n) ≤ n := by
      cases hp : p n <;> simp only [N] at hn
      · exact le_trans (le_max_left _ _) hn
      · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hNof : Nof (p n) = Classical.choose (hfin (p n) hne) := by simp [Nof, hne]
    exact Classical.choose_spec (hfin (p n) hne) n (hNof ▸ hn_ge) rfl
  exact h.flow.pair_succ_ne h.r_pos N
    ((hconst (N + 1) (Nat.le_succ N)).trans (hconst N le_rfl).symm)

private lemma exists_perm_mapPerm_eq_p12 (q : Pair) :
    ∃ σ : Equiv.Perm (Fin 3), q.mapPerm σ = .p12 := by
  cases q with
  | p01 => exact ⟨Equiv.swap 0 2, rfl⟩
  | p02 => exact ⟨Equiv.swap 0 1, rfl⟩
  | p12 => exact ⟨1, rfl⟩

/-- Singularity-order dichotomy: for any inelastic collapse, either all three pairs collide
infinitely often (triangular collapse regime), or up to particle relabeling the collision
sequence is eventually the 2-periodic alternation `.p01`, `.p02` (nearly-linear collapse). -/
theorem collapse_order_classification (h : IsInelasticCollapse r z τStar t p) :
    (∀ q : Pair, infCollides p q) ∨
      ∃ σ : Equiv.Perm (Fin 3), ∃ N : ℕ,
        ∀ k : ℕ, (p (N + 2 * k)).mapPerm σ = .p01 ∧
          (p (N + 2 * k + 1)).mapPerm σ = .p02 := by
  by_cases hall : ∀ q : Pair, infCollides p q
  · exact Or.inl hall
  · right; push Not at hall
    rcases hall with ⟨q₀, hq₀⟩
    rcases exists_perm_mapPerm_eq_p12 q₀ with ⟨σ, hσ⟩
    rw [infCollides_def] at hq₀; push Not at hq₀
    rcases hq₀ with ⟨N₀, hN₀⟩
    have hflow' := h.flow.perm σ
    let p' : ℕ → Pair := fun n ↦ (p n).mapPerm σ
    have hne_p12 : ∀ n ≥ N₀, p' n ≠ .p12 := fun n hn heq ↦
      hN₀ n hn ((Pair.mapPerm_injective σ) (heq.trans hσ.symm))
    have hstep : ∀ n ≥ N₀,
        (p' n = .p01 → p' (n + 1) = .p02) ∧ (p' n = .p02 → p' (n + 1) = .p01) := by
      intro n hn
      have hneq : p' (n + 1) ≠ p' n := hflow'.pair_succ_ne h.r_pos n
      have hnp12 : p' (n + 1) ≠ .p12 := hne_p12 (n + 1) (Nat.le_succ_of_le hn)
      cases hp0 : p' n <;> cases hp1 : p' (n + 1)
      all_goals first
        | exact ⟨fun _ ↦ rfl, fun h ↦ absurd h (by decide)⟩
        | exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ rfl⟩
        | exact ⟨fun _ ↦ absurd (hp1.trans hp0.symm) hneq,
            fun _ ↦ absurd (hp1.trans hp0.symm) hneq⟩
        | exact ⟨fun _ ↦ absurd hp1 hnp12, fun _ ↦ absurd hp1 hnp12⟩
    have hex_N : ∃ N ≥ N₀, p' N = .p01 := by
      cases hp0 : p' N₀ with
      | p01 => exact ⟨N₀, le_rfl, hp0⟩
      | p02 => exact ⟨N₀ + 1, Nat.le_succ N₀, (hstep N₀ le_rfl).2 hp0⟩
      | p12 => exact absurd hp0 (hne_p12 N₀ le_rfl)
    rcases hex_N with ⟨N, hNN₀, hN01⟩
    refine ⟨σ, N, fun k ↦ ?_⟩
    induction k with
    | zero => simp only [mul_zero, add_zero]; exact ⟨hN01, (hstep N hNN₀).1 hN01⟩
    | succ k ih =>
      have hk1 : p' (N + 2 * (k + 1)) = .p01 := by
        rw [show N + 2 * (k + 1) = (N + 2 * k + 1) + 1 by ring]
        exact (hstep (N + 2 * k + 1) (by omega)).2 ih.2
      exact ⟨hk1, (hstep (N + 2 * (k + 1)) (by omega)).1 hk1⟩

private lemma hasFiniteMaxGaps_of_alternating {p' : ℕ → Pair} {N : ℕ}
    (halt : ∀ k : ℕ, p' (N + 2 * k) = .p01 ∧ p' (N + 2 * k + 1) = .p02) :
    HasFiniteMaxGaps p' := by
  intro q hq
  have hnot12 : ∀ m ≥ N, p' m ≠ .p12 := fun m hm ↦ by
    rcases Nat.even_or_odd (m - N) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show m = N + 2 * k by omega, (halt k).1]; decide
    · rw [show m = N + 2 * k + 1 by omega, (halt k).2]; decide
  have hq_ne12 : q ≠ .p12 := fun hq12 ↦
    let ⟨m, hm, hpm⟩ := hq N; hnot12 m hm (hpm.trans hq12)
  have hper : ∀ m ≥ N, p' m = q → p' (m + 2) = q := fun m hm hpm ↦ by
    rcases Nat.even_or_odd (m - N) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show m + 2 = N + 2 * (k + 1) by omega, (halt (k + 1)).1, ← (halt k).1,
        ← show m = N + 2 * k by omega, hpm]
    · rw [show m + 2 = N + 2 * (k + 1) + 1 by omega, (halt (k + 1)).2, ← (halt k).2,
        ← show m = N + 2 * k + 1 by omega, hpm]
  refine ⟨hq, N + 2, fun n ↦ ?_⟩
  have hex : ∃ m, countingFun p' q n < m ∧ m ≤ countingFun p' q n + (N + 2) ∧ p' m = q := by
    by_cases hnN : N ≤ countingFun p' q n
    · exact ⟨countingFun p' q n + 2, by omega, by omega, hper _ hnN (pair_countingFun_eq hq n)⟩
    · cases q with
      | p01 => exact ⟨N, by omega, by omega, by simpa using (halt 0).1⟩
      | p02 => exact ⟨N + 1, by omega, by omega, by simpa using (halt 0).2⟩
      | p12 => exact absurd rfl hq_ne12
  rcases hex with ⟨m, hlt, hle, hpm⟩
  rcases exists_countingFun_eq hpm with ⟨k, rfl⟩
  have hsucc : countingFun p' q (n + 1) ≤ countingFun p' q k :=
    (countingFun_le_countingFun hq).mpr (Nat.succ_le_of_lt ((countingFun_lt_countingFun hq).mp hlt))
  omega

/-- When not all three pairs collide infinitely often, the eventually alternating collision
sequence automatically satisfies `HasFiniteMaxGaps p`. -/
theorem hasFiniteMaxGaps_of_not_all_infCollides (h : IsInelasticCollapse r z τStar t p)
    (hnot : ¬ ∀ q : Pair, infCollides p q) : HasFiniteMaxGaps p := by
  rcases h.collapse_order_classification with hall | ⟨σ, N, halt⟩
  · exact absurd hall hnot
  · exact (hasFiniteMaxGaps_mapPerm p σ).mp (hasFiniteMaxGaps_of_alternating halt)

end IsInelasticCollapse

end OrderClassification

end Papers.arxiv_2402_13803
