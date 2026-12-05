module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Montgomery, "The negative energy N-body problem has finite diameter", arXiv:2406.05563,
https://arxiv.org/abs/2406.05563. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Geometry.Metric.ThinSpace.Projection
public import Papers.arxiv_2406_05563.JacobiMaupertuis
public import Papers.arxiv_2406_05563.SubspaceEscape

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite Diameter of the Negative-Energy $N$-Body Jacobi-Maupertuis Metric

This module completes the proof of the main theorems of Richard Montgomery,
*The negative energy N-body problem has finite diameter* (`arXiv:2406.05563`):
combining the $N$-body collision-locus escape theorem (`exists_collisionLocus_massEscape`) with
the two-sided bilipschitz potential bound (`inv_sumPairWeight_mul_le_inv_gravPotential`) and
energy-scaling symmetry (`nbodyJMIntegrand_smul`) to show that for every negative energy $E < 0$,
the completed Jacobi-Maupertuis metric space $(M_E, d_E)$ lies at uniformly bounded distance from
the collapsed Hill boundary $\partial M_E$, has finite diameter, and admits no metric rays.

## Main declarations

- `Papers.arxiv_2406_05563.exists_unitEnergy_jmPath_to_hillBoundary`:
  at unit negative energy $E = -1$, every configuration in the Hill region is joined to the Hill
  boundary $\partial M_{-1}$ by a straight-line admissible path of JM length at most
  $2\sqrt{2} / k$.
- `Papers.arxiv_2406_05563.JMPath.scale`,
  `Papers.arxiv_2406_05563.exists_jmPath_to_hillBoundary_of_neg`:
  rescaling admissible paths from $E = -1$ to arbitrary negative energy $E < 0$, yielding the
  uniform JM length bound $\sqrt{-E} \cdot (2\sqrt{2} / k)$ to $\partial M_E$.
- `Papers.arxiv_2406_05563.dist_hillBoundaryPoint_le_of_neg`,
  `Papers.arxiv_2406_05563.bddAbove_range_dist_hillBoundaryPoint_of_neg`:
  Theorem 2: for $E < 0$, $\sup_{x \in M_E} d_E(\partial M_E, x) < \infty$.
- `Papers.arxiv_2406_05563.exists_dist_bound_jmSpace_of_neg`,
  `Papers.arxiv_2406_05563.isBounded_jmSpace_of_neg`,
  `Papers.arxiv_2406_05563.exists_diam_le_jmSpace_of_neg`:
  Theorem 1: for $E < 0$, $(M_E, d_E)$ has finite diameter.
- `Papers.arxiv_2406_05563.not_exists_isMetricRay_of_isBounded`,
  `Papers.arxiv_2406_05563.not_exists_isMetricRay_jmSpace_of_neg`:
  Corollary 1: $(M_E, d_E)$ admits no `Metric.IsMetricRay` for $E < 0$.
- `Papers.arxiv_2406_05563.MaximumBoundaryDistanceAtTotalCollisionConjecture`:
  Conjecture 1: $\sup_{x \in M_E} d_E(\partial M_E, x) = d_E(\partial M_E, 0)$ for $E < 0$.

## Source correspondence

From `DiameterL.tex` (all proved under standard Lean axioms):
- **Theorem 1** (`\label{thm 1}`, lines 116–118 and 137–145):
  `exists_dist_bound_jmSpace_of_neg`, `isBounded_jmSpace_of_neg`, `exists_diam_le_jmSpace_of_neg`.
- **Theorem 2** (`\label{thm: radius}`, lines 133–135):
  `dist_hillBoundaryPoint_le_of_neg`, `bddAbove_range_dist_hillBoundaryPoint_of_neg`.
- **Corollary 1** (lines 178–179):
  `not_exists_isMetricRay_of_isBounded`, `not_exists_isMetricRay_jmSpace_of_neg`
  (using `Metric.IsMetricRay`).
- **Conjecture 1** (lines 208–209):
  `MaximumBoundaryDistanceAtTotalCollisionConjecture`.
- **Section 4** (lines 475–513):
  `exists_unitEnergy_jmPath_to_hillBoundary`, `JMPath.scale`,
  `exists_jmPath_to_hillBoundary_of_neg`, `dist_hillBoundaryPoint_le_of_neg`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2406_05563/Errata.lean` for the formal
refutation of the explicit lower bound $1/\mathrm{dist}(0, \partial N_1(\Delta))$ in Theorem 3.1
and the substitution-constant slip in the intermediate integral of Section 4 (lines 506–511),
neither of which affects the qualitative finite-diameter results proved here.
-/

public section

namespace Papers.arxiv_2406_05563

/-! ### Section 4: Unit-energy escape to the Hill boundary -/

section UnitEnergyEscape

private lemma continuousAt_gravPotential_of_isCollisionFree {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] (G : ℝ) (m : Fin N → ℝ) {q : Fin N → E}
    (hq : Dynamics.IsCollisionFree q) :
    ContinuousAt (gravPotential (E := E) G m) q := by
  have heq : gravPotential (E := E) G m = fun x ↦ G * Dynamics.newtonianPotential m x := by
    ext x
    exact gravPotential_def G m x
  rw [heq]
  refine continuousAt_const.mul ?_
  have hpot : Dynamics.newtonianPotential (E := E) m = fun x ↦
      ∑ pair ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        m pair.1 * m pair.2 / ‖x pair.1 - x pair.2‖ := by
    ext x
    exact Dynamics.newtonianPotential_def m x
  rw [hpot]
  have hsum : ∀ s : Finset (Fin N × Fin N),
      (∀ pair ∈ s, pair.1 < pair.2) →
      ContinuousAt (fun x : Fin N → E ↦
        ∑ pair ∈ s, m pair.1 * m pair.2 / ‖x pair.1 - x pair.2‖) q := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using continuousAt_const
    | @insert p s hp_not_mem ih =>
        intro hs
        have h_eq : (fun x : Fin N → E ↦
            ∑ pair ∈ insert p s, m pair.1 * m pair.2 / ‖x pair.1 - x pair.2‖) =
            fun x ↦ m p.1 * m p.2 / ‖x p.1 - x p.2‖ +
              ∑ pair ∈ s, m pair.1 * m pair.2 / ‖x pair.1 - x pair.2‖ := by
          ext x
          exact Finset.sum_insert hp_not_mem
        rw [h_eq]
        have hne : ‖q p.1 - q p.2‖ ≠ 0 :=
          hq.norm_sub_ne_zero (ne_of_lt (hs p (Finset.mem_insert_self p s)))
        have hterm : ContinuousAt (fun x : Fin N → E ↦
            m p.1 * m p.2 / ‖x p.1 - x p.2‖) q :=
          continuousAt_const.div
            ((continuous_apply p.1).continuousAt.sub
              (continuous_apply p.2).continuousAt).norm hne
        exact hterm.add (ih fun pair hpair ↦ hs pair (Finset.mem_insert_of_mem hpair))
  exact hsum _ fun pair hp ↦ (Finset.mem_filter.mp hp).2

private lemma hasDerivAt_ray_config {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (q_star v : Fin N → E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ q_star + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add q_star

private lemma intervalIntegrable_inv_sqrt_of_nonneg (T : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 T :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))

private lemma integral_inv_sqrt_eq_two_sqrt (T : ℝ) :
    ∫ s in (0 : ℝ)..T, s ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt T := by
  have hr : (-1 : ℝ) < -(1 / 2 : ℝ) := by norm_num
  rw [integral_rpow (Or.inl hr)]
  have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hexp, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
  ring

private lemma exists_escape_crossing_unitEnergy {N : ℕ} (hN : 2 ≤ N) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : ℝ} (hG : 0 < G)
    {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a) {q_star v : Fin N → E}
    (hq_mem : q_star ∈ hillRegion G m (-1)) (hq_not_bd : q_star ∉ hillBoundary G m (-1))
    (hv_norm : Dynamics.massNorm m v = 1) {c : ℝ} (hc : 0 < c)
    (hv_esc : ∀ s : ℝ, 0 ≤ s →
      massInfDist m q_star (collisionLocus N E) + c * s ≤
        massInfDist m (q_star + s • v) (collisionLocus N E)) :
    let k : ℝ := (sumPairWeight G m)⁻¹ * c
    ∃ s_star : ℝ, 0 < s_star ∧ s_star ≤ k⁻¹ ∧
      Dynamics.IsCollisionFree (q_star + s_star • v) ∧
      gravPotential G m (q_star + s_star • v) = 1 ∧
      ∀ s ∈ Set.Icc (0 : ℝ) s_star, q_star + s • v ∈ hillRegion G m (-1) := by
  dsimp only
  have hΛ_pos : 0 < sumPairWeight G m := sumPairWeight_pos hN hG hm
  set k : ℝ := (sumPairWeight G m)⁻¹ * c
  have hk_pos : 0 < k := mul_pos (inv_pos.mpr hΛ_pos) hc
  set s₁ : ℝ := k⁻¹
  have hs₁_pos : 0 < s₁ := inv_pos.mpr hk_pos
  let γ : ℝ → Fin N → E := fun s ↦ q_star + s • v
  have hcf_pos : ∀ s : ℝ, 0 < s → Dynamics.IsCollisionFree (γ s) := by
    intro s hs
    by_contra hcoll
    have hinf0 : massInfDist m (γ s) (collisionLocus N E) = 0 :=
      massInfDist_zero_of_mem m hcoll
    have hbound := hv_esc s hs.le
    have h0_nonneg : 0 ≤ massInfDist m q_star (collisionLocus N E) := massInfDist_nonneg m q_star _
    rw [hinf0] at hbound
    linarith [mul_pos hc hs]
  have hU_upper : ∀ s : ℝ, 0 < s → gravPotential G m (γ s) ≤ (k * s)⁻¹ := by
    intro s hs
    have hcf_s := hcf_pos s hs
    have hbilip := inv_sumPairWeight_mul_le_inv_gravPotential hN hG hm hcf_s
    have h0_nonneg : 0 ≤ massInfDist m q_star (collisionLocus N E) := massInfDist_nonneg m q_star _
    have hdist_ge : c * s ≤ massInfDist m (γ s) (collisionLocus N E) := by
      linarith [hv_esc s hs.le]
    have hks_le : k * s ≤ (gravPotential G m (γ s))⁻¹ := by
      calc k * s = (sumPairWeight G m)⁻¹ * (c * s) := by dsimp [k]; ring
        _ ≤ (sumPairWeight G m)⁻¹ * massInfDist m (γ s) (collisionLocus N E) :=
          mul_le_mul_of_nonneg_left hdist_ge (inv_nonneg.mpr hΛ_pos.le)
        _ ≤ (gravPotential G m (γ s))⁻¹ := hbilip
    have hks_pos : 0 < k * s := mul_pos hk_pos hs
    have hU_pos : 0 < gravPotential G m (γ s) := gravPotential_pos hG hm hN hcf_s
    have hinv := inv_anti₀ hks_pos hks_le
    rwa [inv_inv] at hinv
  have hU_s₁ : gravPotential G m (γ s₁) ≤ 1 := by
    have h1 := hU_upper s₁ hs₁_pos
    have hks₁ : k * s₁ = 1 := mul_inv_cancel₀ hk_pos.ne'
    rwa [hks₁, inv_one] at h1
  have hex_s₀ : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ < s₁ ∧
      ∀ s ∈ Set.Icc (0 : ℝ) s₀, γ s ∈ hillRegion G m (-1) ∧
        (s = s₀ → 1 < gravPotential G m (γ s)) := by
    by_cases hcf₀ : Dynamics.IsCollisionFree q_star
    · have hU₀_ge : 1 ≤ gravPotential G m q_star := by
        rcases hq_mem with hcoll | hge
        · exact absurd hcf₀ hcoll
        · simpa using hge
      have hU₀_ne : gravPotential G m q_star ≠ 1 := by
        intro heq
        exact hq_not_bd ⟨hcf₀, by simpa using heq⟩
      have hU₀_gt : 1 < gravPotential G m (γ 0) := by
        have hgt : 1 < gravPotential G m q_star := lt_of_le_of_ne hU₀_ge hU₀_ne.symm
        simpa [γ] using hgt
      have hcont₀ : ContinuousAt (fun s : ℝ ↦ gravPotential G m (γ s)) 0 := by
        have hγ0 : γ 0 = q_star := by simp [γ]
        have h1 : ContinuousAt (gravPotential G m) (γ 0) := by
          rw [hγ0]
          exact continuousAt_gravPotential_of_isCollisionFree G m hcf₀
        exact h1.comp ((hasDerivAt_ray_config q_star v 0).continuousAt)
      obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
        Metric.mem_nhds_iff.mp (hcont₀.preimage_mem_nhds (Ioi_mem_nhds hU₀_gt))
      set s₀ : ℝ := min (s₁ / 2) (δ / 2)
      have hs₀_pos : 0 < s₀ := lt_min (half_pos hs₁_pos) (half_pos hδ_pos)
      have hs₀_lt : s₀ < s₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs₁_pos)
      refine ⟨s₀, hs₀_pos, hs₀_lt, fun s hs ↦ ?_⟩
      have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        have hle : s ≤ δ / 2 := hs.2.trans (min_le_right _ _)
        linarith [half_lt_self hδ_pos]
      have hUs : 1 < gravPotential G m (γ s) := hδ_ball hs_ball
      exact ⟨Or.inr (by linarith), fun _ ↦ hUs⟩
    · have hmin_pos : 0 < minPairWeight G m := minPairWeight_pos hN hG hm
      set s₀ : ℝ := min (s₁ / 2) (minPairWeight G m / 2)
      have hs₀_pos : 0 < s₀ := lt_min (half_pos hs₁_pos) (half_pos hmin_pos)
      have hs₀_lt : s₀ < s₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hs₁_pos)
      refine ⟨s₀, hs₀_pos, hs₀_lt, fun s hs ↦ ?_⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · refine ⟨?_, fun h0 ↦ absurd h0 hs₀_pos.ne⟩
        simpa [γ] using Or.inl hcf₀
      · have hpair_coll : ∃ a b : Fin N, a ≠ b ∧ q_star a = q_star b := by
          rw [Dynamics.isCollisionFree_iff] at hcf₀
          push Not at hcf₀
          exact hcf₀
        obtain ⟨a, b, hab, hqab⟩ := hpair_coll
        have hdist_le : massInfDist m (γ s) (collisionLocus N E) ≤ s := by
          have hle_ab : massInfDist m (γ s) (collisionLocus N E) ≤
              massInfDist m (γ s) (collisionSubspace N E a b : Set (Fin N → E)) := by
            rw [massInfDist_collisionLocus_eq_inf' hN hm (γ s)]
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · exact Finset.inf'_le
                (fun p : Fin N × Fin N ↦
                  massInfDist m (γ s) (collisionSubspace N E p.1 p.2 : Set (Fin N → E)))
                (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hlt⟩)
            · have hsub_eq : collisionSubspace N E b a = collisionSubspace N E a b :=
                SetLike.ext fun w ↦ by
                  simp only [mem_collisionSubspace_iff]
                  exact eq_comm
              rw [← hsub_eq]
              exact Finset.inf'_le
                (fun p : Fin N × Fin N ↦
                  massInfDist m (γ s) (collisionSubspace N E p.1 p.2 : Set (Fin N → E)))
                (Finset.mem_filter.mpr ⟨Finset.mem_univ (b, a), hgt⟩)
          have hsub_dist : massInfDist m (γ s) (collisionSubspace N E a b : Set (Fin N → E)) =
              Real.sqrt (m a * m b / (m a + m b)) * ‖γ s a - γ s b‖ :=
            massInfDist_collisionSubspace (N := N) (E := E) hm hab (γ s)
          rw [hsub_dist] at hle_ab
          have hdiff : γ s a - γ s b = s • (v a - v b) := by
            simp only [γ, Pi.add_apply, Pi.smul_apply, hqab]
            module
          have hnorm_diff : ‖γ s a - γ s b‖ = s * ‖v a - v b‖ := by
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
          have hcoef_le : Real.sqrt (m a * m b / (m a + m b)) * ‖v a - v b‖ ≤ 1 := by
            rw [← massNorm_sub_pairProj hm hab v]
            let p_ab := pairProj m a b v
            have hp_mem : p_ab ∈ collisionSubspace N E a b :=
              pairProj_mem_collisionSubspace m hab v
            have hpyth : Dynamics.massNormSq m (v - p_ab) ≤ Dynamics.massNormSq m v := by
              have hsplit : v = (v - p_ab) + p_ab := (sub_add_cancel v _).symm
              have horth : Dynamics.massInner m (v - p_ab) p_ab = 0 :=
                massInner_sub_pairProj_eq_zero hm hab v hp_mem
              have horth' : Dynamics.massInner m p_ab (v - p_ab) = 0 := by
                rw [Dynamics.massInner_comm]
                exact horth
              have hsq : Dynamics.massNormSq m v =
                  Dynamics.massNormSq m (v - p_ab) + Dynamics.massNormSq m p_ab := by
                calc Dynamics.massNormSq m v
                    = Dynamics.massInner m ((v - p_ab) + p_ab) ((v - p_ab) + p_ab) := by
                        rw [← hsplit, Dynamics.massNormSq_def]
                  _ = Dynamics.massNormSq m (v - p_ab) + Dynamics.massNormSq m p_ab := by
                        rw [Dynamics.massInner_add_left, Dynamics.massInner_add_right,
                          Dynamics.massInner_add_right, horth, horth', Dynamics.massNormSq_def,
                          Dynamics.massNormSq_def]
                        ring
              linarith [Dynamics.massNormSq_nonneg (fun i ↦ (hm i).le) p_ab]
            have hnorm_le : Dynamics.massNorm m (v - p_ab) ≤ Dynamics.massNorm m v := by
              rw [Dynamics.massNorm_def, Dynamics.massNorm_def]
              exact Real.sqrt_le_sqrt hpyth
            exact hnorm_le.trans_eq hv_norm
          calc massInfDist m (γ s) (collisionLocus N E)
              ≤ Real.sqrt (m a * m b / (m a + m b)) * (s * ‖v a - v b‖) := by
                rwa [hnorm_diff] at hle_ab
            _ = s * (Real.sqrt (m a * m b / (m a + m b)) * ‖v a - v b‖) := by ring
            _ ≤ s * 1 := mul_le_mul_of_nonneg_left hcoef_le hs_pos.le
            _ = s := mul_one s
        have hd_pos : 0 < massInfDist m (γ s) (collisionLocus N E) := by
          rw [massInfDist_collisionLocus_eq_inf' hN hm (γ s), Finset.lt_inf'_iff]
          intro pair hp
          have hp' : pair.1 < pair.2 := (Finset.mem_filter.mp hp).2
          rw [massInfDist_collisionSubspace hm (ne_of_lt hp') (γ s)]
          have ha : 0 < m pair.1 := hm pair.1
          have hb : 0 < m pair.2 := hm pair.2
          have hfrac : 0 < m pair.1 * m pair.2 / (m pair.1 + m pair.2) := by positivity
          exact mul_pos (Real.sqrt_pos.mpr hfrac) ((hcf_pos s hs_pos).norm_sub_pos (ne_of_lt hp'))
        have hUs_ge : 2 ≤ gravPotential G m (γ s) := by
          have hs_le_half : s ≤ minPairWeight G m / 2 := hs.2.trans (min_le_right _ _)
          have h2_le : 2 ≤ minPairWeight G m / s := by
            rw [le_div_iff₀ hs_pos]
            linarith
          have hdiv_le : minPairWeight G m / s ≤
              minPairWeight G m / massInfDist m (γ s) (collisionLocus N E) :=
            div_le_div_of_nonneg_left hmin_pos.le hd_pos hdist_le
          exact h2_le.trans
            (hdiv_le.trans (minPairWeight_div_le_gravPotential hN hG hm (hcf_pos s hs_pos)))
        exact ⟨Or.inr (by linarith), fun _ ↦ by linarith⟩
  obtain ⟨s₀, hs₀_pos, hs₀_lt, hs₀_prop⟩ := hex_s₀
  have hU_cont_on : ContinuousOn (fun s : ℝ ↦ gravPotential G m (γ s)) (Set.Icc s₀ s₁) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs₀_pos hs.1
    exact ((continuousAt_gravPotential_of_isCollisionFree G m (hcf_pos s hs_pos)).comp
      (hasDerivAt_ray_config q_star v s).continuousAt).continuousWithinAt
  let S : Set ℝ := {s ∈ Set.Icc s₀ s₁ | gravPotential G m (γ s) ≤ 1}
  have hS_ne : S.Nonempty := ⟨s₁, ⟨hs₀_lt.le, le_rfl⟩, hU_s₁⟩
  have hS_bdd : BddBelow S := ⟨s₀, fun _ hs ↦ hs.1.1⟩
  have hS_closed : IsClosed S :=
    hU_cont_on.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set s_star : ℝ := sInf S
  have hs_star_mem : s_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hs₀_gt_one : 1 < gravPotential G m (γ s₀) :=
    (hs₀_prop s₀ ⟨hs₀_pos.le, le_rfl⟩).2 rfl
  have hs₀_lt_s_star : s₀ < s_star := by
    rcases eq_or_lt_of_le hs_star_mem.1.1 with heq | hlt
    · have hle := hs_star_mem.2
      rw [← heq] at hle
      linarith
    · exact hlt
  have hU_s_star_eq : gravPotential G m (γ s_star) = 1 := by
    have hsub_icc : Set.Icc s₀ s_star ⊆ Set.Icc s₀ s₁ :=
      fun s hs ↦ ⟨hs.1, hs.2.trans hs_star_mem.1.2⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (gravPotential G m (γ s_star)) (gravPotential G m (γ s₀)) :=
      ⟨hs_star_mem.2, hs₀_gt_one.le⟩
    obtain ⟨s', hs'_mem, hs'_eq⟩ :=
      intermediate_value_Icc' hs₀_lt_s_star.le (hU_cont_on.mono hsub_icc) h1_mem
    have hs'_in_S : s' ∈ S := ⟨hsub_icc hs'_mem, le_of_eq hs'_eq⟩
    have hs_star_le : s_star ≤ s' := csInf_le hS_bdd hs'_in_S
    have hs'_eq_star : s' = s_star := le_antisymm hs'_mem.2 hs_star_le
    rwa [hs'_eq_star] at hs'_eq
  have hs_star_pos : 0 < s_star := lt_trans hs₀_pos hs₀_lt_s_star
  refine ⟨s_star, hs_star_pos, hs_star_mem.1.2, hcf_pos s_star hs_star_pos, hU_s_star_eq, ?_⟩
  intro s hs
  rcases le_or_gt s s₀ with hle | hgt
  · exact (hs₀_prop s ⟨hs.1, hle⟩).1
  · rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact Or.inr (by linarith)
    · have hs_not_S : s ∉ S := fun hmem ↦ not_lt_of_ge (csInf_le hS_bdd hmem) hlt
      have hU_gt : 1 < gravPotential G m (γ s) := by
        by_contra hle1
        exact hs_not_S ⟨⟨hgt.le, hs.2.trans hs_star_mem.1.2⟩, not_lt.mp hle1⟩
      exact Or.inr (by linarith)

/-- **Unit-energy escape bound to the Hill boundary** (Section 4 of `DiameterL.tex`,
lines 475–513): for $N \ge 2$, $G > 0$, positive masses, and nontrivial finite-dimensional $E$,
there exists a uniform constant $D > 0$ such that every configuration $q_*$ in the unit-energy
Hill region $\{U \ge 1\}$ can be connected to a point $q_\partial \in \partial M_{-1}$ by an
admissible straight-line path of JM length at most $D$. -/
theorem exists_unitEnergy_jmPath_to_hillBoundary {N : ℕ} (hN : 2 ≤ N) {E : Type*}
    [Nontrivial E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a) :
    ∃ D : ℝ, 0 < D ∧ ∀ q_star ∈ hillRegion (E := E) G m (-1),
      ∃ (q_bd : Fin N → E) (_ : q_bd ∈ hillBoundary G m (-1))
        (P : JMPath G m (-1) q_star q_bd), jmPathLength P ≤ D := by
  obtain ⟨c, hc, hesc⟩ := exists_collisionLocus_massEscape (E := E) hN hm
  have hΛ_pos : 0 < sumPairWeight G m := sumPairWeight_pos hN hG hm
  set k : ℝ := (sumPairWeight G m)⁻¹ * c
  have hk_pos : 0 < k := mul_pos (inv_pos.mpr hΛ_pos) hc
  set D : ℝ := 2 * Real.sqrt 2 / k
  have hD_pos : 0 < D := by positivity
  refine ⟨D, hD_pos, fun q_star hq_mem ↦ ?_⟩
  by_cases hq_bd : q_star ∈ hillBoundary G m (-1)
  · refine ⟨q_star, hq_bd, JMPath.refl (hillBoundary_subset_hillRegion G m (-1) hq_bd), ?_⟩
    rw [jmPathLength_refl]
    exact hD_pos.le
  · obtain ⟨v, hv_norm, hv_esc⟩ := hesc q_star
    obtain ⟨s_star, hs_star_pos, hs_star_le, hcf_star, hU_star, hseg_mem⟩ :=
      exists_escape_crossing_unitEnergy hN hG hm hq_mem hq_bd hv_norm hc hv_esc
    let γ : ℝ → Fin N → E := fun s ↦ q_star + s • v
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hdom_int : IntervalIntegrable
        (fun s : ℝ ↦ Real.sqrt (2 / k) * s ^ (-(1 / 2 : ℝ)))
        MeasureTheory.volume 0 s_star :=
      (intervalIntegrable_inv_sqrt_of_nonneg s_star).const_mul _
    have hae_meas : MeasureTheory.AEStronglyMeasurable
        (fun s : ℝ ↦ nbodyJMIntegrand G m (-1) (γ s) v)
        (MeasureTheory.volume.restrict (Set.uIoc 0 s_star)) := by
      have hmeas_U : Measurable (fun s : ℝ ↦ gravPotential G m (γ s)) := by
        simp only [gravPotential_def, Dynamics.newtonianPotential_def]
        refine Measurable.const_mul (Finset.measurable_sum _ fun pair _ ↦ ?_) G
        have hpair : Continuous (fun s : ℝ ↦ ‖γ s pair.1 - γ s pair.2‖) :=
          (((continuous_apply pair.1).comp hγ_cont).sub
            ((continuous_apply pair.2).comp hγ_cont)).norm
        exact measurable_const.div hpair.measurable
      have hcont_f : Continuous (fun u : ℝ ↦ Real.sqrt (2 * max (u + (-1)) 0) *
          Dynamics.massNorm m v) :=
        (Real.continuous_sqrt.comp (continuous_const.mul
          ((continuous_id.add continuous_const).max continuous_const))).mul continuous_const
      have heq : (fun s : ℝ ↦ nbodyJMIntegrand G m (-1) (γ s) v) =
          (fun u : ℝ ↦ Real.sqrt (2 * max (u + (-1)) 0) * Dynamics.massNorm m v) ∘
            (fun s : ℝ ↦ gravPotential G m (γ s)) := by
        ext s
        simp [nbodyJMIntegrand_def]
      rw [heq]
      exact (hcont_f.measurable.comp hmeas_U).aestronglyMeasurable
    have hpointwise : ∀ s ∈ Set.Ioc (0 : ℝ) s_star,
        nbodyJMIntegrand G m (-1) (γ s) v ≤ Real.sqrt (2 / k) * s ^ (-(1 / 2 : ℝ)) := by
      intro s hs
      have hs_pos : 0 < s := hs.1
      have hcf_s : Dynamics.IsCollisionFree (γ s) := by
        by_contra hcoll
        have hinf0 : massInfDist m (γ s) (collisionLocus N E) = 0 :=
          massInfDist_zero_of_mem m hcoll
        have hbound := hv_esc s hs_pos.le
        have h0_nonneg : 0 ≤ massInfDist m q_star (collisionLocus N E) :=
          massInfDist_nonneg m q_star _
        rw [hinf0] at hbound
        linarith [mul_pos hc hs_pos]
      have hbilip := inv_sumPairWeight_mul_le_inv_gravPotential hN hG hm hcf_s
      have h0_nonneg : 0 ≤ massInfDist m q_star (collisionLocus N E) :=
        massInfDist_nonneg m q_star _
      have hdist_ge : c * s ≤ massInfDist m (γ s) (collisionLocus N E) := by
        linarith [hv_esc s hs_pos.le]
      have hks_le : k * s ≤ (gravPotential G m (γ s))⁻¹ := by
        calc k * s = (sumPairWeight G m)⁻¹ * (c * s) := by dsimp [k]; ring
          _ ≤ (sumPairWeight G m)⁻¹ * massInfDist m (γ s) (collisionLocus N E) :=
            mul_le_mul_of_nonneg_left hdist_ge (inv_nonneg.mpr hΛ_pos.le)
          _ ≤ (gravPotential G m (γ s))⁻¹ := hbilip
      have hks_pos : 0 < k * s := mul_pos hk_pos hs_pos
      have hU_pos : 0 < gravPotential G m (γ s) := gravPotential_pos hG hm hN hcf_s
      have hU_le : gravPotential G m (γ s) ≤ (k * s)⁻¹ := by
        have hinv := inv_anti₀ hks_pos hks_le
        rwa [inv_inv] at hinv
      rw [nbodyJMIntegrand_def, hv_norm, mul_one]
      have hmax_le : 2 * max (gravPotential G m (γ s) + (-1)) 0 ≤ (2 / k) * s⁻¹ := by
        have h1 : gravPotential G m (γ s) + (-1) ≤ (k * s)⁻¹ := by linarith
        have h2 : max (gravPotential G m (γ s) + (-1)) 0 ≤ (k * s)⁻¹ :=
          max_le h1 (inv_nonneg.mpr hks_pos.le)
        calc 2 * max (gravPotential G m (γ s) + (-1)) 0
            ≤ 2 * (k * s)⁻¹ := by linarith
          _ = (2 / k) * s⁻¹ := by
              rw [mul_inv, div_eq_mul_inv]
              ring
      calc Real.sqrt (2 * max (gravPotential G m (γ s) + (-1)) 0)
          ≤ Real.sqrt ((2 / k) * s⁻¹) := Real.sqrt_le_sqrt hmax_le
        _ = Real.sqrt (2 / k) * Real.sqrt s⁻¹ := Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (2 / k) * s ^ (-(1 / 2 : ℝ)) := by
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul hs_pos.le]
            norm_num
    have hint_P : IntervalIntegrable (fun s : ℝ ↦ nbodyJMIntegrand G m (-1) (γ s) v)
        MeasureTheory.volume 0 s_star := by
      refine hdom_int.mono_fun' hae_meas ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le hs_star_pos.le] at hs
      rw [Real.norm_of_nonneg (nbodyJMIntegrand_nonneg G m (-1) _ _)]
      exact hpointwise s hs
    let P : JMPath G m (-1) q_star (γ s_star) := {
      T := s_star, γ := γ, v := fun _ ↦ v, breakpoints := ∅, hT := hs_star_pos.le
      hcont := hγ_cont.continuousOn
      hderiv := fun s _ _ ↦ hasDerivAt_ray_config q_star v s
      hmem := hseg_mem
      hint := hint_P
      hsrc := by simp [γ]
      htgt := rfl
    }
    have hq_bd' : γ s_star ∈ hillBoundary G m (-1) :=
      ⟨hcf_star, by linarith⟩
    refine ⟨γ s_star, hq_bd', P, ?_⟩
    rw [jmPathLength_def]
    have hint_le : ∫ s in (0 : ℝ)..s_star, nbodyJMIntegrand G m (-1) (γ s) v ≤
        ∫ s in (0 : ℝ)..s_star, Real.sqrt (2 / k) * s ^ (-(1 / 2 : ℝ)) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hs_star_pos.le hint_P hdom_int
        fun s hs ↦ hpointwise s ⟨hs.1, hs.2.le⟩
    rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_eq_two_sqrt s_star] at hint_le
    have hsqrt_le : Real.sqrt s_star ≤ Real.sqrt k⁻¹ := Real.sqrt_le_sqrt hs_star_le
    have hprod_eq : Real.sqrt (2 / k) * (2 * Real.sqrt k⁻¹) = D := by
      rw [div_eq_mul_inv, Real.sqrt_mul zero_le_two]
      calc (Real.sqrt 2 * Real.sqrt k⁻¹) * (2 * Real.sqrt k⁻¹)
          = 2 * Real.sqrt 2 * (Real.sqrt k⁻¹ * Real.sqrt k⁻¹) := by ring
        _ = 2 * Real.sqrt 2 * k⁻¹ := by rw [Real.mul_self_sqrt (inv_nonneg.mpr hk_pos.le)]
        _ = D := by dsimp [D, div_eq_mul_inv]; ring
    exact hint_le.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsqrt_le zero_le_two) (Real.sqrt_nonneg _)).trans_eq hprod_eq)

end UnitEnergyEscape

/-! ### Scaling to general negative energy and main diameter theorems -/

section MainResults

/-- Rescaling an admissible JM path by a positive factor $\alpha > 0$ from energy $E$ to energy
$E / \alpha$, scaling JM arc length by $\sqrt{\alpha}$. -/
noncomputable def JMPath.scale {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {G : ℝ} {m : Fin N → ℝ} {energy : ℝ} {p q : Fin N → E}
    (P : JMPath G m energy p q) {α : ℝ} (hα : 0 < α) :
    JMPath G m (energy / α) (α • p) (α • q) where
  T := P.T
  γ := fun t ↦ α • P.γ t
  v := fun t ↦ α • P.v t
  breakpoints := P.breakpoints
  hT := P.hT
  hcont := (continuousOn_const (c := α)).smul P.hcont
  hderiv := fun t ht hnot ↦ (P.hderiv t ht hnot).const_smul α
  hmem := by
    intro t ht
    rcases P.hmem t ht with hcoll | hU
    · exact Or.inl fun hcf ↦ hcoll ((Dynamics.isCollisionFree_smul_iff hα.ne').mp hcf)
    · right
      rw [gravPotential_smul hα]
      have hdiv : -(energy / α) = α⁻¹ * (-energy) := by rw [div_eq_mul_inv]; ring
      rw [hdiv]
      exact mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr hα.le)
  hint := by
    have heq : (fun t ↦ nbodyJMIntegrand G m (energy / α) (α • P.γ t) (α • P.v t)) =
        (fun t ↦ Real.sqrt α * nbodyJMIntegrand G m energy (P.γ t) (P.v t)) := by
      ext t
      exact nbodyJMIntegrand_smul hα G m energy (P.γ t) (P.v t)
    rw [heq]
    exact P.hint.const_mul (Real.sqrt α)
  hsrc := by simp [P.hsrc]
  htgt := by simp [P.htgt]

/-- JM arc length of a spatially rescaled path scales by $\sqrt{\alpha}$. -/
theorem jmPathLength_scale {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : ℝ} {m : Fin N → ℝ} {energy : ℝ} {p q : Fin N → E}
    (P : JMPath G m energy p q) {α : ℝ} (hα : 0 < α) :
    jmPathLength (P.scale hα) = Real.sqrt α * jmPathLength P := by
  simp only [jmPathLength_def, JMPath.scale]
  simp_rw [nbodyJMIntegrand_smul hα]
  exact intervalIntegral.integral_const_mul _ _

/-- **Uniform JM path bound to the Hill boundary at arbitrary negative energy** (Sections 2.2
and 4 of `DiameterL.tex`): for every negative energy $E < 0$, there exists $D > 0$ such that
every point $q_*$ in the Hill region $\{U \ge -E\}$ is joined to a point
$q_\partial \in \partial M_E$ by an admissible path of JM length at most $D$. -/
theorem exists_jmPath_to_hillBoundary_of_neg {N : ℕ} (hN : 2 ≤ N) {E : Type*} [Nontrivial E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : ℝ}
    (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a) {energy : ℝ}
    (henergy : energy < 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ q_star ∈ hillRegion (E := E) G m energy,
      ∃ (q_bd : Fin N → E) (_ : q_bd ∈ hillBoundary G m energy)
        (P : JMPath G m energy q_star q_bd), jmPathLength P ≤ D := by
  obtain ⟨D₁, hD₁, hunit⟩ := exists_unitEnergy_jmPath_to_hillBoundary (E := E) hN hG hm
  have he_pos : 0 < -energy := neg_pos.mpr henergy
  set lam : ℝ := -energy
  have hlam_pos : 0 < lam := he_pos
  have hlam_inv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
  refine ⟨Real.sqrt lam⁻¹ * D₁, mul_pos (Real.sqrt_pos.mpr hlam_inv_pos) hD₁, ?_⟩
  intro q_star hq_mem
  have hlam_q_mem : lam • q_star ∈ hillRegion (E := E) G m (-1) := by
    rcases hq_mem with hcoll | hU
    · exact Or.inl fun hcf ↦ hcoll ((Dynamics.isCollisionFree_smul_iff hlam_pos.ne').mp hcf)
    · right
      rw [gravPotential_smul hlam_pos]
      rw [neg_neg]
      calc (1 : ℝ) = lam⁻¹ * lam := (inv_mul_cancel₀ hlam_pos.ne').symm
        _ ≤ lam⁻¹ * gravPotential G m q_star :=
          mul_le_mul_of_nonneg_left hU hlam_inv_pos.le
  obtain ⟨q_bd₁, hq_bd₁, P₁, hlen₁⟩ := hunit (lam • q_star) hlam_q_mem
  have he_div : (-1 : ℝ) / lam⁻¹ = energy := by
    rw [div_eq_mul_inv, inv_inv, neg_one_mul]
    dsimp [lam]
    ring
  have hq_star_eq : lam⁻¹ • (lam • q_star) = q_star := by
    rw [smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
  have hq_bd_mem : lam⁻¹ • q_bd₁ ∈ hillBoundary G m energy := by
    refine ⟨hq_bd₁.1.smul hlam_inv_pos.ne', ?_⟩
    rw [gravPotential_smul hlam_inv_pos, hq_bd₁.2, inv_inv, neg_neg, mul_one]
  let P_scaled := P₁.scale hlam_inv_pos
  have hcast : ∀ {a₁ a₂ b₁ : Fin N → E} {e₁ e₂ : ℝ} (ha : a₁ = a₂)
      (he : e₁ = e₂) (Q : JMPath G m e₁ a₁ b₁),
      jmPathLength (ha ▸ he ▸ Q) = jmPathLength Q := by
    rintro a₁ _ b₁ e₁ _ rfl rfl Q
    rfl
  let P : JMPath G m energy q_star (lam⁻¹ • q_bd₁) :=
    hq_star_eq ▸ he_div ▸ P_scaled
  refine ⟨lam⁻¹ • q_bd₁, hq_bd_mem, P, ?_⟩
  rw [hcast hq_star_eq he_div P_scaled, jmPathLength_scale]
  exact mul_le_mul_of_nonneg_left hlen₁ (Real.sqrt_nonneg _)

/-- **Uniform distance bound from $\partial M_E$ on all of $M_E$**: when $E < 0$ and $\dim E \ge 2$
(`∃ u v : E, LinearIndependent ℝ ![u, v]`), there exists $D > 0$ such that every point
$x \in M_E$ satisfies $d_E(\partial M_E, x) \le D$. -/
theorem dist_hillBoundaryPoint_le_of_neg {N : ℕ} (hN : 2 ≤ N) {E : Type*} [Nontrivial E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : ℝ}
    (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a) {energy : ℝ}
    (henergy : energy < 0) (hlin : ∃ u v : E, LinearIndependent ℝ ![u, v]) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : JMSpace (E := E) hN hG hm energy,
      dist (hillBoundaryPoint (E := E) hN hG hm henergy) x ≤ D := by
  obtain ⟨D, hD_pos, hpath⟩ := exists_jmPath_to_hillBoundary_of_neg (E := E) hN hG hm henergy
  refine ⟨D, hD_pos, fun x ↦ ?_⟩
  have hdense : DenseRange (toJMSpace (E := E) hN hG hm energy) := by
    let _ : PseudoMetricSpace (JMConfig (E := E) G m energy) :=
      jmHillPseudoMetricSpace hN hG hm energy
    have hcomp_dense : DenseRange
        (@UniformSpace.Completion.coe' (JMQuotient (E := E) hN hG hm energy)
          (instPseudoMetricSpaceJMQuotient hN hG hm energy).toUniformSpace) :=
      @UniformSpace.Completion.denseRange_coe (JMQuotient (E := E) hN hG hm energy)
        (instPseudoMetricSpaceJMQuotient hN hG hm energy).toUniformSpace
    change DenseRange
      ((@UniformSpace.Completion.coe' (JMQuotient (E := E) hN hG hm energy)
        (instPseudoMetricSpaceJMQuotient hN hG hm energy).toUniformSpace) ∘
        SeparationQuotient.mk)
    exact hcomp_dense.comp SeparationQuotient.surjective_mk.denseRange
      (@UniformSpace.Completion.continuous_coe (JMQuotient (E := E) hN hG hm energy)
        (instPseudoMetricSpaceJMQuotient hN hG hm energy).toUniformSpace)
  have hclosed : IsClosed {y : JMSpace (E := E) hN hG hm energy |
      dist (hillBoundaryPoint (E := E) hN hG hm henergy) y ≤ D} :=
    isClosed_Iic.preimage (continuous_const.dist continuous_id)
  refine hdense.induction_on x hclosed fun q ↦ ?_
  obtain ⟨q_bd, hq_bd, P, hlen⟩ := hpath q.1 q.2
  have hbd_eq : toJMSpace hN hG hm energy
      ⟨q_bd, hillBoundary_subset_hillRegion G m energy hq_bd⟩ =
      hillBoundaryPoint (E := E) hN hG hm henergy :=
    toJMSpace_eq_hillBoundaryPoint hN hG hm henergy hlin hq_bd
  rw [← hbd_eq, toJMSpace_dist_eq, jmPseudoDist_comm]
  exact (jmPseudoDist_le_jmPathLength P).trans hlen

/-- **Theorem 2 (`\label{thm: radius}`, lines 133–135 of `DiameterL.tex`)**: for negative energy
$E < 0$ ($N \ge 2$, $G > 0$, positive masses, and $\dim E \ge 2$), the function
$x \mapsto d_E(\partial M_E, x)$ is bounded above on $(M_E, d_E)$, i.e.,
$\sup_{x \in M_E} d_E(\partial M_E, x) < \infty$. -/
theorem bddAbove_range_dist_hillBoundaryPoint_of_neg {N : ℕ} (hN : 2 ≤ N) {E : Type*}
    [Nontrivial E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a) {energy : ℝ}
    (henergy : energy < 0) (hlin : ∃ u v : E, LinearIndependent ℝ ![u, v]) :
    BddAbove (Set.range fun x : JMSpace (E := E) hN hG hm energy ↦
      dist (hillBoundaryPoint (E := E) hN hG hm henergy) x) := by
  obtain ⟨D, _, hD⟩ := dist_hillBoundaryPoint_le_of_neg (E := E) hN hG hm henergy hlin
  exact ⟨D, by rintro _ ⟨x, rfl⟩; exact hD x⟩

/-- **Theorem 1 (`\label{thm 1}`, lines 116–118 and 137–145 of `DiameterL.tex`) — explicit
pairwise distance bound**: for $E < 0$, there exists $K > 0$ such that
$d_E(x, y) \le K$ for all $x, y \in M_E$. -/
theorem exists_dist_bound_jmSpace_of_neg {N : ℕ} (hN : 2 ≤ N) {E : Type*} [Nontrivial E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : ℝ}
    (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a) {energy : ℝ}
    (henergy : energy < 0) (hlin : ∃ u v : E, LinearIndependent ℝ ![u, v]) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : JMSpace (E := E) hN hG hm energy, dist x y ≤ K := by
  obtain ⟨D, hD_pos, hD⟩ := dist_hillBoundaryPoint_le_of_neg (E := E) hN hG hm henergy hlin
  refine ⟨2 * D, by linarith, fun x y ↦ ?_⟩
  let b := hillBoundaryPoint (E := E) hN hG hm henergy
  calc dist x y ≤ dist x b + dist b y := dist_triangle x b y
    _ = dist b x + dist b y := by rw [dist_comm x b]
    _ ≤ D + D := add_le_add (hD x) (hD y)
    _ = 2 * D := by ring

/-- **Theorem 1** in metric boundedness form: $(M_E, d_E)$ is a bounded metric
space whenever $E < 0$. -/
theorem isBounded_jmSpace_of_neg {N : ℕ} (hN : 2 ≤ N) {E : Type*} [Nontrivial E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : ℝ}
    (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a) {energy : ℝ}
    (henergy : energy < 0) (hlin : ∃ u v : E, LinearIndependent ℝ ![u, v]) :
    Bornology.IsBounded (Set.univ : Set (JMSpace (E := E) hN hG hm energy)) := by
  obtain ⟨K, _, hK⟩ := exists_dist_bound_jmSpace_of_neg (E := E) hN hG hm henergy hlin
  rw [Metric.isBounded_iff]
  exact ⟨K, fun x _ y _ ↦ hK x y⟩

/-- **Theorem 1** in diameter form: for $E < 0$, there exists $K > 0$ such that
`Metric.diam (Set.univ : Set (JMSpace hN hG hm energy)) ≤ K`. -/
theorem exists_diam_le_jmSpace_of_neg {N : ℕ} (hN : 2 ≤ N) {E : Type*} [Nontrivial E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : ℝ}
    (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a) {energy : ℝ}
    (henergy : energy < 0) (hlin : ∃ u v : E, LinearIndependent ℝ ![u, v]) :
    ∃ K : ℝ, 0 < K ∧
      Metric.diam (Set.univ : Set (JMSpace (E := E) hN hG hm energy)) ≤ K := by
  obtain ⟨K, hK_pos, hK⟩ := exists_dist_bound_jmSpace_of_neg (E := E) hN hG hm henergy hlin
  refine ⟨K, hK_pos, Metric.diam_le_of_forall_dist_le hK_pos.le fun x _ y _ ↦ hK x y⟩

/-- No bounded pseudometric space admits a metric ray (`Metric.IsMetricRay`). -/
theorem not_exists_isMetricRay_of_isBounded {X : Type*} [PseudoMetricSpace X]
    (hbdd : Bornology.IsBounded (Set.univ : Set X)) :
    ¬ ∃ γ : ℝ → X, Metric.IsMetricRay γ := by
  rintro ⟨γ, hray⟩
  rw [Metric.isBounded_iff] at hbdd
  obtain ⟨C, hC⟩ := hbdd
  set T : ℝ := max C 0 + 1
  have hT_pos : 0 < T := by
    have : 0 ≤ max C 0 := le_max_right C 0
    linarith
  have hdist_eq : dist (γ 0) (γ T) = T := by
    rw [hray.dist_eq le_rfl hT_pos.le, zero_sub, abs_neg, abs_of_pos hT_pos]
  have hdist_le : dist (γ 0) (γ T) ≤ C := hC (Set.mem_univ _) (Set.mem_univ _)
  have hC_le : C ≤ max C 0 := le_max_left C 0
  linarith

/-- **Corollary 1 (lines 178–179 of `DiameterL.tex`)**: there are no metric rays in $(M_E, d_E)$
for negative energy $E < 0$. -/
theorem not_exists_isMetricRay_jmSpace_of_neg {N : ℕ} (hN : 2 ≤ N) {E : Type*} [Nontrivial E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : ℝ}
    (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a) {energy : ℝ}
    (henergy : energy < 0) (hlin : ∃ u v : E, LinearIndependent ℝ ![u, v]) :
    ¬ ∃ γ : ℝ → JMSpace (E := E) hN hG hm energy, Metric.IsMetricRay γ :=
  not_exists_isMetricRay_of_isBounded (isBounded_jmSpace_of_neg (E := E) hN hG hm henergy hlin)

/-- **Conjecture 1 (Section 1.2, lines 208–209 of `DiameterL.tex`)**: at negative energy $E < 0$,
the maximum distance from the collapsed Hill boundary $\partial M_E$ on $(M_E, d_E)$ is attained
at the total collision configuration $q = 0$:
$\sup_{q \in M_E} d_E(\partial M_E, q) = d_E(\partial M_E, 0)$. -/
def MaximumBoundaryDistanceAtTotalCollisionConjecture {N : ℕ} (hN : 2 ≤ N) {E : Type*}
    [Nontrivial E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : ℝ} (hG : 0 < G) {m : Fin N → ℝ} (hm : ∀ a : Fin N, 0 < m a) {energy : ℝ}
    (henergy : energy < 0) : Prop :=
  (⨆ x : JMSpace (E := E) hN hG hm energy,
    dist (hillBoundaryPoint (E := E) hN hG hm henergy) x) =
  dist (hillBoundaryPoint (E := E) hN hG hm henergy)
    (toJMSpace hN hG hm energy ⟨0, Or.inl (Dynamics.not_isCollisionFree_const hN 0)⟩)

end MainResults

end Papers.arxiv_2406_05563
