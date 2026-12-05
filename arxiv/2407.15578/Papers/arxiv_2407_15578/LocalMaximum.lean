module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Arnal,
   "The distance function to a finite set is a topological Morse function",
   arXiv:2407.15578 (v1), https://arxiv.org/abs/2407.15578. Original paper
   copyright (c) 2024 Charles Arnal, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2407_15578.DistanceGradient
public import Papers.arxiv_2407_15578.TopologicalMorse

import PaperLib.Topology.BorsukUlam.InvarianceDomain
import Papers.arxiv_2407_15578.ConicSeparation

/-!
# Strict Local Maxima and Full-Index Topological Critical Points of Distance Functions

This module formalizes the full-dimensional local-maximum normal form for the Euclidean distance
function $d_X(p) = \mathrm{infDist}(p, X)$ to a finite point cloud $X \subseteq \mathbb{R}^m$
around an equidistant point $z \in \mathbb{R}^m$ ($\Pi_X(z) = X$) admitting no nonzero vector
$v \in \mathbb{R}^m \setminus \{0\}$ with $\langle v, x - z \rangle \le 0$ for all $x \in X$
(`arXiv:2407.15578v1`).

Using the quantitative unit-sphere directional margin
`TopologicalMorse.exists_pos_margin_of_not_exists_inner_nonpos` together with
the Voronoi inner-product characterization
`Papers.arxiv_2407_15578.TopologicalMorse.mem_nearestPoints_iff_forall_inner_le`, we prove:

1. **Strict local maximum**: there exists $\varepsilon > 0$ such that $d_X(p) < d_X(z)$ for every
   $p \in B(z, \varepsilon) \setminus \{z\}$
   (`Papers.arxiv_2407_15578.TopologicalMorse.exists_ball_infDist_lt_of_not_exists_inner_nonpos`).
2. **Radial homeomorphism and index-$m$ normal form**: in centered coordinates ($z = 0$,
   $R = d_X(0)$), the radial map
   $$\Phi(p) = \frac{\sqrt{R - d_X(p)}}{\|p\|} \, p$$
   is continuous, vanishes at $0$, satisfies $\|\Phi(p)\|^2 = R - d_X(p)$ on $B(0, \varepsilon)$,
   and is injective on $B(0, \varepsilon)$ because $d_X$ decreases strictly along rays inside
   $B(0, \varepsilon)$. Brouwer's Invariance of Domain (`isOpen_image_of_continuousOn_injOn` and
   `homeomorphImageOfContinuousOnInjOn`) therefore yields an open neighborhood of $0$ on which
   $d_X \circ \Phi^{-1}(q) = R - \|q\|^2 = R + \mathrm{quadForm}(m, m, q)$, establishing that $z$
   is a non-degenerate topological critical point of $d_X$ of index $m$
   (`TopologicalMorse.isNondegTopCriticalPoint_infDist_zero_of_not_exists_inner_nonpos`,
   `TopologicalMorse.isNondegTopCriticalPoint_infDist_of_not_exists_inner_nonpos`,
   and
   `TopologicalMorse.isTopCriticalPoint_infDist_of_not_exists_inner_nonpos`).

Note that in positive dimension $0 < m$, the absence of a closed homogeneous half-space containing
$X - z$ already forces $X$ to contain at least two points, affinely span $\mathbb{R}^m$, and
contain $z$ in its convex hull; accordingly, the theorems here require only finiteness of $X$,
equidistance $\Pi_X(z) = X$, and the half-space non-existence condition, and hold for every
$m : \mathbb{N}$ (including $m = 0$). We also instantiate the result on the concrete equilateral
unit-circle three-point configuration in $\mathbb{R}^2$
(`Papers.arxiv_2407_15578.TopologicalMorse.equilateralCircleCloud`).

## Main declarations

- `Papers.arxiv_2407_15578.TopologicalMorse.exists_ball_infDist_lt_of_not_exists_inner_nonpos`:
  strict local maximum of `Metric.infDist · X` on a punctured open ball around $z$.
- `TopologicalMorse.isNondegTopCriticalPoint_infDist_zero_of_not_exists_inner_nonpos`:
  centered ($z = 0$) index-$m$ non-degenerate topological criticality of `Metric.infDist · X`.
- `TopologicalMorse.isNondegTopCriticalPoint_infDist_of_not_exists_inner_nonpos`:
  general-$z$ index-$m$ non-degenerate topological criticality of `Metric.infDist · X`.
- `Papers.arxiv_2407_15578.TopologicalMorse.isTopCriticalPoint_infDist_of_not_exists_inner_nonpos`:
  topological criticality of `Metric.infDist · X` at $z$.
- `Papers.arxiv_2407_15578.TopologicalMorse.equilateralCircleCloud`,
  `Papers.arxiv_2407_15578.TopologicalMorse.finite_equilateralCircleCloud`,
  `Papers.arxiv_2407_15578.TopologicalMorse.infDist_zero_equilateralCircleCloud`,
  `Papers.arxiv_2407_15578.TopologicalMorse.nearestPoints_equilateralCircleCloud_zero`,
  `Papers.arxiv_2407_15578.TopologicalMorse.zero_mem_convexHull_equilateralCircleCloud`,
  `Papers.arxiv_2407_15578.TopologicalMorse.affineSpan_equilateralCircleCloud`,
  `Papers.arxiv_2407_15578.TopologicalMorse.not_exists_inner_nonpos_equilateralCircleCloud`,
  `TopologicalMorse.isNondegTopCriticalPoint_infDist_equilateralCircleCloud_zero`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopCriticalPoint_infDist_equilateralCircleCloud_zero`:
  concrete planar equilateral triangle witness in $\mathbb{R}^2$.

## Source correspondence

- Proposition 2.1 (`main.tex`, lines 187–227 of `arXiv:2407.15578v1`):
  `Papers.arxiv_2407_15578.TopologicalMorse.exists_ball_infDist_lt_of_not_exists_inner_nonpos`,
  `TopologicalMorse.isNondegTopCriticalPoint_infDist_zero_of_not_exists_inner_nonpos`,
  `TopologicalMorse.isNondegTopCriticalPoint_infDist_of_not_exists_inner_nonpos`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopCriticalPoint_infDist_of_not_exists_inner_nonpos`.
- Figure 1 (`main.tex`, lines 171–178 of `arXiv:2407.15578v1`, right panel):
  `Papers.arxiv_2407_15578.TopologicalMorse.equilateralCircleCloud`,
  `Papers.arxiv_2407_15578.TopologicalMorse.nearestPoints_equilateralCircleCloud_zero`,
  `TopologicalMorse.isNondegTopCriticalPoint_infDist_equilateralCircleCloud_zero`.
-/

public section

open Filter Topology Set Metric
open scoped InnerProductSpace

namespace Papers.arxiv_2407_15578.TopologicalMorse

/-! ### 1. Centered radial analysis and strict ray decrease -/

private lemma nontrivial_of_not_exists_inner_nonpos {m : ℕ} (hm : 0 < m)
    {X : Set (EuclideanSpace ℝ (Fin m))}
    (hno : ¬ ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ ∀ x ∈ X, ⟪v, x⟫_ℝ ≤ 0) :
    X.Nontrivial := by
  by_contra hnot
  rw [Set.not_nontrivial_iff] at hnot
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp ⟨0, hm⟩) h0
    simp [e₀] at hc
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact hno ⟨e₀, he₀_ne, fun _ hx ↦ False.elim hx⟩
  · rcases eq_or_ne x₀ 0 with rfl | hx₀_ne
    · refine hno ⟨e₀, he₀_ne, fun x hx ↦ ?_⟩
      have hx0 : x = 0 := hnot hx hx₀
      simp [hx0]
    · refine hno ⟨-x₀, neg_ne_zero.mpr hx₀_ne, fun x hx ↦ ?_⟩
      have hxx₀ : x = x₀ := hnot hx hx₀
      rw [hxx₀, inner_neg_left, real_inner_self_eq_norm_sq]
      linarith [sq_nonneg ‖x₀‖]

private lemma norm_eq_infDist_zero_of_nearestPoints_eq_self {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hproj : nearestPoints X 0 = X)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ X) :
    ‖x‖ = Metric.infDist 0 X := by
  have hx_proj : x ∈ nearestPoints X 0 := hproj.symm ▸ hx
  rw [← dist_zero_left]
  exact (mem_nearestPoints_iff.mp hx_proj).2

private lemma margin_le_two_mul_inner_of_mem_nearestPoints {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hproj : nearestPoints X 0 = X) {lam : ℝ}
    (hmargin : ∀ w : EuclideanSpace ℝ (Fin m), ∃ x' ∈ X, lam * ‖w‖ ≤ 2 * ⟪w, x'⟫_ℝ)
    {p x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ nearestPoints X p) :
    lam * ‖p‖ ≤ 2 * ⟪p, x⟫_ℝ := by
  have hxX : x ∈ X := (mem_nearestPoints_iff.mp hx).1
  have hall := (mem_nearestPoints_iff_forall_inner_le hproj hxX).mp hx
  obtain ⟨x', hx'X, hx'le⟩ := hmargin p
  linarith [hall x' hx'X]

private lemma infDist_sq_eq_of_mem_nearestPoints {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hproj : nearestPoints X 0 = X)
    {p x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ nearestPoints X p) :
    Metric.infDist p X ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, x⟫_ℝ + Metric.infDist 0 X ^ 2 := by
  obtain ⟨hxX, hdist⟩ := mem_nearestPoints_iff.mp hx
  have hnorm_x : ‖x‖ = Metric.infDist 0 X :=
    norm_eq_infDist_zero_of_nearestPoints_eq_self hproj hxX
  rw [← hdist, dist_eq_norm, norm_sub_sq_real, hnorm_x]

private lemma infDist_lt_infDist_zero_on_punctured_ball {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : X.Finite) (hX_nt : X.Nontrivial)
    (hproj : nearestPoints X 0 = X) {lam : ℝ}
    (hmargin : ∀ w : EuclideanSpace ℝ (Fin m), ∃ x' ∈ X, lam * ‖w‖ ≤ 2 * ⟪w, x'⟫_ℝ)
    {p : EuclideanSpace ℝ (Fin m)} (hp_lt : ‖p‖ < lam) (hp_ne : p ≠ 0) :
    Metric.infDist p X < Metric.infDist 0 X := by
  obtain ⟨x, hx⟩ := nonempty_nearestPoints_of_finite hX hX_nt.nonempty p
  have hsq_eq := infDist_sq_eq_of_mem_nearestPoints hproj hx
  have hinner := margin_le_two_mul_inner_of_mem_nearestPoints hproj hmargin hx
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
  have hprod_neg : ‖p‖ * (‖p‖ - lam) < 0 := mul_neg_of_pos_of_neg hp_pos (sub_neg.mpr hp_lt)
  have hsq_lt : Metric.infDist p X ^ 2 < Metric.infDist 0 X ^ 2 := by
    nlinarith
  have hR_pos : 0 < Metric.infDist 0 X :=
    infDist_pos_of_nearestPoints_eq_self_of_nontrivial hproj hX_nt
  nlinarith [Metric.infDist_nonneg (x := p) (s := X)]

private lemma infDist_smul_lt_of_one_lt {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : X.Finite) (hX_nt : X.Nontrivial)
    (hproj : nearestPoints X 0 = X) {lam : ℝ}
    (hmargin : ∀ w : EuclideanSpace ℝ (Fin m), ∃ x' ∈ X, lam * ‖w‖ ≤ 2 * ⟪w, x'⟫_ℝ)
    {p : EuclideanSpace ℝ (Fin m)} (hp_ne : p ≠ 0) {ρ : ℝ} (hρ : 1 < ρ)
    (hsum : ‖ρ • p‖ + ‖p‖ < lam) :
    Metric.infDist (ρ • p) X < Metric.infDist p X := by
  obtain ⟨x, hx⟩ := nonempty_nearestPoints_of_finite hX hX_nt.nonempty p
  have hxX : x ∈ X := (mem_nearestPoints_iff.mp hx).1
  have hall_p := (mem_nearestPoints_iff_forall_inner_le hproj hxX).mp hx
  have hρ_nonneg : 0 ≤ ρ := by linarith
  have hx_smul : x ∈ nearestPoints X (ρ • p) := by
    rw [mem_nearestPoints_iff_forall_inner_le hproj hxX]
    intro x' hx'
    rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hall_p x' hx') hρ_nonneg
  have hsq_p := infDist_sq_eq_of_mem_nearestPoints hproj hx
  have hsq_ρp := infDist_sq_eq_of_mem_nearestPoints hproj hx_smul
  have hinner := margin_le_two_mul_inner_of_mem_nearestPoints hproj hmargin hx
  have hnorm_ρp : ‖ρ • p‖ = ρ * ‖p‖ := by
    rw [norm_smul, Real.norm_of_nonneg hρ_nonneg]
  have hdiff_eq :
      Metric.infDist (ρ • p) X ^ 2 - Metric.infDist p X ^ 2 =
        (ρ - 1) * ((ρ + 1) * ‖p‖ ^ 2 - 2 * ⟪p, x⟫_ℝ) := by
    rw [hsq_ρp, hsq_p, hnorm_ρp, real_inner_smul_left]
    ring
  have hquad_le : (ρ + 1) * ‖p‖ ^ 2 - 2 * ⟪p, x⟫_ℝ ≤ ‖p‖ * (‖ρ • p‖ + ‖p‖ - lam) := by
    rw [hnorm_ρp]
    nlinarith
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
  have hfac_neg : ‖p‖ * (‖ρ • p‖ + ‖p‖ - lam) < 0 :=
    mul_neg_of_pos_of_neg hp_pos (sub_neg.mpr hsum)
  have hdiff_neg : Metric.infDist (ρ • p) X ^ 2 - Metric.infDist p X ^ 2 < 0 := by
    rw [hdiff_eq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hquad_le (by linarith))
      (mul_neg_of_pos_of_neg (by linarith) hfac_neg)
  nlinarith [Metric.infDist_nonneg (x := ρ • p) (s := X),
    Metric.infDist_nonneg (x := p) (s := X)]

private noncomputable def localMaxRadialMap {m : ℕ} (X : Set (EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (Real.sqrt (Metric.infDist 0 X - Metric.infDist p X) / ‖p‖) • p

private lemma localMaxRadialMap_zero {m : ℕ} (X : Set (EuclideanSpace ℝ (Fin m))) :
    localMaxRadialMap X 0 = 0 := by
  simp [localMaxRadialMap]

private lemma norm_localMaxRadialMap {m : ℕ} (X : Set (EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin m)) :
    ‖localMaxRadialMap X p‖ = Real.sqrt (Metric.infDist 0 X - Metric.infDist p X) := by
  rcases eq_or_ne p 0 with rfl | hp_ne
  · simp [localMaxRadialMap]
  · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
    have hnonneg :
        0 ≤ Real.sqrt (Metric.infDist 0 X - Metric.infDist p X) / ‖p‖ :=
      div_nonneg (Real.sqrt_nonneg _) hp_pos.le
    rw [localMaxRadialMap, norm_smul, Real.norm_of_nonneg hnonneg, div_mul_cancel₀ _ hp_pos.ne']

private lemma continuous_localMaxRadialMap {m : ℕ} (X : Set (EuclideanSpace ℝ (Fin m))) :
    Continuous (localMaxRadialMap X) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hsqrt_cont :
      Continuous fun q : EuclideanSpace ℝ (Fin m) ↦
        Real.sqrt (Metric.infDist 0 X - Metric.infDist q X) :=
    Real.continuous_sqrt.comp (continuous_const.sub (Metric.continuous_infDist_pt X))
  rcases eq_or_ne p 0 with rfl | hp_ne
  · rw [ContinuousAt, localMaxRadialMap_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq :
        (fun q ↦ ‖localMaxRadialMap X q‖) =
          fun q ↦ Real.sqrt (Metric.infDist 0 X - Metric.infDist q X) :=
      funext (norm_localMaxRadialMap X)
    rw [hnorm_eq]
    have ht := hsqrt_cont.tendsto (0 : EuclideanSpace ℝ (Fin m))
    simpa only [sub_self, Real.sqrt_zero] using ht
  · exact ((hsqrt_cont.continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.mpr hp_ne)).smul continuousAt_id)

private lemma injOn_localMaxRadialMap_ball {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : X.Finite) (hX_nt : X.Nontrivial)
    (hproj : nearestPoints X 0 = X) {lam : ℝ}
    (hmargin : ∀ w : EuclideanSpace ℝ (Fin m), ∃ x' ∈ X, lam * ‖w‖ ≤ 2 * ⟪w, x'⟫_ℝ) :
    Set.InjOn (localMaxRadialMap X) (Metric.ball 0 (lam / 4)) := by
  have hzero_iff : ∀ q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (lam / 4),
      localMaxRadialMap X q = 0 ↔ q = 0 := by
    intro q hq
    refine ⟨fun hq0 ↦ ?_, fun hq0 ↦ hq0 ▸ localMaxRadialMap_zero X⟩
    by_contra hq_ne
    have hq_norm : ‖q‖ < lam := by
      have hlt : ‖q‖ < lam / 4 := mem_ball_zero_iff.mp hq
      linarith [norm_nonneg q]
    have hd_lt : Metric.infDist q X < Metric.infDist 0 X :=
      infDist_lt_infDist_zero_on_punctured_ball hX hX_nt hproj hmargin hq_norm hq_ne
    have hpos : 0 < Real.sqrt (Metric.infDist 0 X - Metric.infDist q X) :=
      Real.sqrt_pos.mpr (sub_pos.mpr hd_lt)
    have hnorm0 : ‖localMaxRadialMap X q‖ = 0 := by rw [hq0, norm_zero]
    rw [norm_localMaxRadialMap] at hnorm0
    linarith
  intro p hp p' hp' hEq
  rcases eq_or_ne p 0 with rfl | hp_ne
  · rw [localMaxRadialMap_zero] at hEq
    exact ((hzero_iff p' hp').mp hEq.symm).symm
  rcases eq_or_ne p' 0 with rfl | hp'_ne
  · rw [localMaxRadialMap_zero] at hEq
    exact (hzero_iff p hp).mp hEq
  have hp_lt_ε : ‖p‖ < lam / 4 := mem_ball_zero_iff.mp hp
  have hp'_lt_ε : ‖p'‖ < lam / 4 := mem_ball_zero_iff.mp hp'
  have hd_p_lt : Metric.infDist p X < Metric.infDist 0 X :=
    infDist_lt_infDist_zero_on_punctured_ball hX hX_nt hproj hmargin
      (by linarith [norm_nonneg p]) hp_ne
  have hd_p'_lt : Metric.infDist p' X < Metric.infDist 0 X :=
    infDist_lt_infDist_zero_on_punctured_ball hX hX_nt hproj hmargin
      (by linarith [norm_nonneg p']) hp'_ne
  have hsqrt_eq :
      Real.sqrt (Metric.infDist 0 X - Metric.infDist p X) =
        Real.sqrt (Metric.infDist 0 X - Metric.infDist p' X) := by
    simpa only [norm_localMaxRadialMap] using congrArg norm hEq
  have hd_eq : Metric.infDist p X = Metric.infDist p' X := by
    have hsq_eq := congrArg (fun t : ℝ ↦ t ^ 2) hsqrt_eq
    rw [Real.sq_sqrt (sub_pos.mpr hd_p_lt).le, Real.sq_sqrt (sub_pos.mpr hd_p'_lt).le] at hsq_eq
    linarith
  let s : ℝ := Real.sqrt (Metric.infDist 0 X - Metric.infDist p X)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hd_p_lt)
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
  have hp'_pos : 0 < ‖p'‖ := norm_pos_iff.mpr hp'_ne
  have hsmul_eq : (s / ‖p‖) • p = (s / ‖p'‖) • p' := by
    have hEq' :
        (Real.sqrt (Metric.infDist 0 X - Metric.infDist p X) / ‖p‖) • p =
          (Real.sqrt (Metric.infDist 0 X - Metric.infDist p' X) / ‖p'‖) • p' := hEq
    simpa only [s, ← hd_eq] using hEq'
  have hp'_ray : p' = (‖p'‖ / ‖p‖) • p := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ (‖p'‖ / s) • v) hsmul_eq
    rw [smul_smul, smul_smul] at h1
    have hc1 : (‖p'‖ / s) * (s / ‖p‖) = ‖p'‖ / ‖p‖ := by
      field_simp [hs_pos.ne', hp_pos.ne']
    have hc2 : (‖p'‖ / s) * (s / ‖p'‖) = 1 := by
      field_simp [hs_pos.ne', hp'_pos.ne']
    rw [hc1, hc2, one_smul] at h1
    exact h1.symm
  have hp_ray : p = (‖p‖ / ‖p'‖) • p' := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ (‖p‖ / s) • v) hsmul_eq
    rw [smul_smul, smul_smul] at h1
    have hc1 : (‖p‖ / s) * (s / ‖p‖) = 1 := by
      field_simp [hs_pos.ne', hp_pos.ne']
    have hc2 : (‖p‖ / s) * (s / ‖p'‖) = ‖p‖ / ‖p'‖ := by
      field_simp [hs_pos.ne', hp'_pos.ne']
    rw [hc1, hc2, one_smul] at h1
    exact h1
  rcases lt_trichotomy ‖p‖ ‖p'‖ with hlt | hnorm_eq | hgt
  · have hρ : 1 < ‖p'‖ / ‖p‖ := (one_lt_div hp_pos).mpr hlt
    have hsum : ‖(‖p'‖ / ‖p‖) • p‖ + ‖p‖ < lam := by
      rw [← hp'_ray]
      linarith [norm_nonneg p]
    have hd_lt := infDist_smul_lt_of_one_lt hX hX_nt hproj hmargin hp_ne hρ hsum
    rw [← hp'_ray] at hd_lt
    linarith
  · rw [hp'_ray, hnorm_eq, div_self hp'_pos.ne', one_smul]
  · have hρ : 1 < ‖p‖ / ‖p'‖ := (one_lt_div hp'_pos).mpr hgt
    have hsum : ‖(‖p‖ / ‖p'‖) • p'‖ + ‖p'‖ < lam := by
      rw [← hp_ray]
      linarith [norm_nonneg p']
    have hd_lt := infDist_smul_lt_of_one_lt hX hX_nt hproj hmargin hp'_ne hρ hsum
    rw [← hp_ray] at hd_lt
    linarith

/-! ### 2. Translation reduction to the origin -/

private lemma infDist_add_eq_infDist_image_sub {m : ℕ} (X : Set (EuclideanSpace ℝ (Fin m)))
    (z p : EuclideanSpace ℝ (Fin m)) :
    Metric.infDist (z + p) X = Metric.infDist p ((· - z) '' X) := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hne_img : ((· - z) '' X).Nonempty := hne.image (· - z)
    have hpt : ∀ x : EuclideanSpace ℝ (Fin m), dist (z + p) x = dist p (x - z) := by
      intro x
      rw [dist_eq_norm, dist_eq_norm]
      exact congrArg norm (by abel : (z + p) - x = p - (x - z))
    apply le_antisymm
    · refine (Metric.le_infDist hne_img).mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [← hpt x]
      exact Metric.infDist_le_dist_of_mem hx
    · refine (Metric.le_infDist hne).mpr fun x hx ↦ ?_
      rw [hpt x]
      exact Metric.infDist_le_dist_of_mem ⟨x, hx, rfl⟩

private lemma nearestPoints_image_sub_zero_of_nearestPoints_eq_self {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {z : EuclideanSpace ℝ (Fin m)}
    (hproj : nearestPoints X z = X) :
    nearestPoints ((· - z) '' X) 0 = (· - z) '' X := by
  ext y
  rw [mem_nearestPoints_iff]
  refine ⟨fun hy ↦ hy.1, ?_⟩
  rintro ⟨x, hx, rfl⟩
  refine ⟨⟨x, hx, rfl⟩, ?_⟩
  have hx_proj : x ∈ nearestPoints X z := hproj.symm ▸ hx
  have hxz : dist z x = Metric.infDist z X := (mem_nearestPoints_iff.mp hx_proj).2
  have h0 : Metric.infDist z X = Metric.infDist (0 : EuclideanSpace ℝ (Fin m)) ((· - z) '' X) := by
    simpa using infDist_add_eq_infDist_image_sub X z 0
  have hd : dist (0 : EuclideanSpace ℝ (Fin m)) (x - z) = dist z x := by
    rw [dist_eq_norm, dist_eq_norm]
    exact congrArg norm (by abel : (0 : EuclideanSpace ℝ (Fin m)) - (x - z) = z - x)
  rw [hd, hxz, h0]

private lemma not_exists_inner_nonpos_image_sub {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {z : EuclideanSpace ℝ (Fin m)}
    (hno : ¬ ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ ∀ x ∈ X, ⟪v, x - z⟫_ℝ ≤ 0) :
    ¬ ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ ∀ y ∈ (· - z) '' X, ⟪v, y⟫_ℝ ≤ 0 := by
  rintro ⟨v, hv_ne, hv_le⟩
  exact hno ⟨v, hv_ne, fun x hx ↦ hv_le (x - z) ⟨x, hx, rfl⟩⟩

/-! ### 3. Strict local maximum and full-index topological criticality -/

/-- If `X ⊆ ℝ^m` is finite with `nearestPoints X z = X` and admits no nonzero vector `v` satisfying
`⟪v, x - z⟫_ℝ ≤ 0` for all `x ∈ X`, then `z` is a strict local maximum of `Metric.infDist · X`:
there exists `ε > 0` such that `Metric.infDist p X < Metric.infDist z X` for every
`p ∈ Metric.ball z ε` with `p ≠ z`. -/
theorem exists_ball_infDist_lt_of_not_exists_inner_nonpos {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {z : EuclideanSpace ℝ (Fin m)} (hX : X.Finite)
    (hproj : nearestPoints X z = X)
    (hno : ¬ ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ ∀ x ∈ X, ⟪v, x - z⟫_ℝ ≤ 0) :
    ∃ ε > 0, ∀ p ∈ Metric.ball z ε, p ≠ z → Metric.infDist p X < Metric.infDist z X := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, one_pos, fun p _ hpz ↦ False.elim (hpz (Subsingleton.elim p z))⟩
  · let X₀ : Set (EuclideanSpace ℝ (Fin m)) := (· - z) '' X
    have hX₀_fin : X₀.Finite := hX.image (· - z)
    have hproj₀ : nearestPoints X₀ 0 = X₀ :=
      nearestPoints_image_sub_zero_of_nearestPoints_eq_self hproj
    have hno₀ : ¬ ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ ∀ y ∈ X₀, ⟪v, y⟫_ℝ ≤ 0 :=
      not_exists_inner_nonpos_image_sub hno
    have hX₀_nt : X₀.Nontrivial := nontrivial_of_not_exists_inner_nonpos hm hno₀
    obtain ⟨lam, hlam_pos, hmargin⟩ := exists_pos_margin_of_not_exists_inner_nonpos hm hX₀_fin hno₀
    refine ⟨lam / 2, half_pos hlam_pos, fun p hp hpz ↦ ?_⟩
    have hp_sub_ne : p - z ≠ 0 := sub_ne_zero.mpr hpz
    have hp_sub_lt : ‖p - z‖ < lam := by
      have hlt : ‖p - z‖ < lam / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
      linarith
    have hlt₀ :=
      infDist_lt_infDist_zero_on_punctured_ball hX₀_fin hX₀_nt hproj₀ hmargin hp_sub_lt hp_sub_ne
    have hp_eq : Metric.infDist p X = Metric.infDist (p - z) X₀ := by
      simpa [add_sub_cancel] using infDist_add_eq_infDist_image_sub X z (p - z)
    have hz_eq : Metric.infDist z X = Metric.infDist (0 : EuclideanSpace ℝ (Fin m)) X₀ := by
      simpa using infDist_add_eq_infDist_image_sub X z 0
    rwa [hp_eq, hz_eq]

/-- Centered full-index normal form: if `X ⊆ ℝ^m` is finite with `nearestPoints X 0 = X` and there
is no nonzero `v ∈ ℝ^m` with `⟪v, x⟫_ℝ ≤ 0` for all `x ∈ X`, then `0` is a non-degenerate
topological critical point of `p ↦ Metric.infDist p X` of index `m`. -/
theorem isNondegTopCriticalPoint_infDist_zero_of_not_exists_inner_nonpos {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : X.Finite) (hproj : nearestPoints X 0 = X)
    (hno : ¬ ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ ∀ x ∈ X, ⟪v, x⟫_ℝ ≤ 0) :
    IsNondegTopCriticalPoint (fun p ↦ Metric.infDist p X) m 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [isNondegTopCriticalPoint_iff]
    refine ⟨le_rfl, Set.univ, Set.univ, trivial, Homeomorph.refl _, isOpen_univ, isOpen_univ,
      trivial, Subsingleton.elim _ _, fun p ↦ ?_⟩
    have hp0 : (Homeomorph.refl ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 0))) p :
        EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
    have hval0 : (p : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
    rw [hp0, hval0, quadForm_zero_right, add_zero]
  · have hX_nt : X.Nontrivial := nontrivial_of_not_exists_inner_nonpos hm hno
    obtain ⟨lam, hlam_pos, hmargin⟩ := exists_pos_margin_of_not_exists_inner_nonpos hm hX hno
    let W : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 (lam / 4)
    have hW_open : IsOpen W := Metric.isOpen_ball
    have h0W : (0 : EuclideanSpace ℝ (Fin m)) ∈ W := Metric.mem_ball_self (by positivity)
    have hΦ_cont : ContinuousOn (localMaxRadialMap X) W :=
      (continuous_localMaxRadialMap X).continuousOn
    have hΦ_inj : Set.InjOn (localMaxRadialMap X) W :=
      injOn_localMaxRadialMap_ball hX hX_nt hproj hmargin
    have hV_open : IsOpen (localMaxRadialMap X '' W) :=
      isOpen_image_of_continuousOn_injOn hW_open hΦ_cont hΦ_inj
    let ψ : ↥W ≃ₜ ↥(localMaxRadialMap X '' W) :=
      homeomorphImageOfContinuousOnInjOn hW_open hΦ_cont hΦ_inj
    refine isNondegTopCriticalPoint_of_inv_homeomorph le_rfl hW_open h0W hV_open ψ ?_ ?_
    · rw [coe_homeomorphImageOfContinuousOnInjOn_apply]
      exact localMaxRadialMap_zero X
    · intro p
      rw [quadForm_self_index, coe_homeomorphImageOfContinuousOnInjOn_apply,
        norm_localMaxRadialMap]
      have hnonneg : 0 ≤ Metric.infDist 0 X - Metric.infDist p.1 X := by
        rcases eq_or_ne p.1 0 with hp0 | hp_ne
        · simp [hp0]
        · have hp_lt : ‖p.1‖ < lam := by
            have hlt : ‖p.1‖ < lam / 4 := mem_ball_zero_iff.mp p.2
            linarith [hlam_pos]
          exact (sub_pos.mpr
            (infDist_lt_infDist_zero_on_punctured_ball hX hX_nt hproj hmargin hp_lt hp_ne)).le
      rw [Real.sq_sqrt hnonneg]
      ring

/-- Full-index topological critical point theorem for equidistant point clouds without a containing
half-space: if `X ⊆ ℝ^m` is finite with `nearestPoints X z = X` and there is no nonzero `v ∈ ℝ^m`
satisfying `⟪v, x - z⟫_ℝ ≤ 0` for all `x ∈ X`, then `z` is a non-degenerate topological critical
point of `p ↦ Metric.infDist p X` of index `m`. -/
theorem isNondegTopCriticalPoint_infDist_of_not_exists_inner_nonpos {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {z : EuclideanSpace ℝ (Fin m)} (hX : X.Finite)
    (hproj : nearestPoints X z = X)
    (hno : ¬ ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ ∀ x ∈ X, ⟪v, x - z⟫_ℝ ≤ 0) :
    IsNondegTopCriticalPoint (fun p ↦ Metric.infDist p X) m z := by
  have hzero :=
    isNondegTopCriticalPoint_infDist_zero_of_not_exists_inner_nonpos
      (hX.image (· - z))
      (nearestPoints_image_sub_zero_of_nearestPoints_eq_self hproj)
      (not_exists_inner_nonpos_image_sub hno)
  have hfun :
      (fun p ↦ Metric.infDist (z + p) X) =
        fun p ↦ Metric.infDist p ((· - z) '' X) :=
    funext (infDist_add_eq_infDist_image_sub X z)
  have htr := (isNondegTopCriticalPoint_comp_add_right_iff
    (f := fun q ↦ Metric.infDist q X) z 0).mp (hfun ▸ hzero)
  simpa only [add_zero] using htr

/-- Under the hypotheses of `isNondegTopCriticalPoint_infDist_of_not_exists_inner_nonpos`, `z` is a
topological critical point of `p ↦ Metric.infDist p X`. -/
theorem isTopCriticalPoint_infDist_of_not_exists_inner_nonpos {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {z : EuclideanSpace ℝ (Fin m)} (hX : X.Finite)
    (hproj : nearestPoints X z = X)
    (hno : ¬ ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ ∀ x ∈ X, ⟪v, x - z⟫_ℝ ≤ 0) :
    IsTopCriticalPoint (fun p ↦ Metric.infDist p X) z :=
  (isNondegTopCriticalPoint_infDist_of_not_exists_inner_nonpos hX hproj hno).isTopCriticalPoint

/-! ### 4. Concrete planar intended-domain witness in `ℝ²` -/

section PlanarWitness

/-- The equilateral three-point configuration
`{(0, 1), (√3 / 2, -1 / 2), (-√3 / 2, -1 / 2)} ⊆ ℝ²` inscribed in the unit circle around `0`,
whose center `0` is a non-degenerate topological critical point of `Metric.infDist` of index `2`. -/
noncomputable def equilateralCircleCloud : Set (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[0, 1], !₂[Real.sqrt 3 / 2, -1 / 2], !₂[-Real.sqrt 3 / 2, -1 / 2]}

theorem equilateralCircleCloud_def :
    equilateralCircleCloud =
      ({!₂[0, 1], !₂[Real.sqrt 3 / 2, -1 / 2], !₂[-Real.sqrt 3 / 2, -1 / 2]} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

@[simp, grind =]
theorem mem_equilateralCircleCloud_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ equilateralCircleCloud ↔
      x = !₂[0, 1] ∨ x = !₂[Real.sqrt 3 / 2, -1 / 2] ∨ x = !₂[-Real.sqrt 3 / 2, -1 / 2] := by
  simp [equilateralCircleCloud_def]

/-- `equilateralCircleCloud` is finite. -/
theorem finite_equilateralCircleCloud : equilateralCircleCloud.Finite := by
  rw [equilateralCircleCloud_def]
  exact ((Set.finite_singleton _).insert _).insert _

private lemma norm_eq_one_of_mem_equilateralCircleCloud {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ equilateralCircleCloud) : ‖x‖ = 1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ‖x‖ ^ 2 = 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    rcases mem_equilateralCircleCloud_iff.mp hx with rfl | rfl | rfl
    · norm_num
    · change ‖Real.sqrt 3 / 2‖ ^ 2 + ‖(-1 / 2 : ℝ)‖ ^ 2 = 1 ^ 2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [hsq3]
    · change ‖-Real.sqrt 3 / 2‖ ^ 2 + ‖(-1 / 2 : ℝ)‖ ^ 2 = 1 ^ 2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [hsq3]
  exact (sq_eq_sq₀ (norm_nonneg x) zero_le_one).mp hsq

/-- The distance from `0` to `equilateralCircleCloud` equals `1`. -/
theorem infDist_zero_equilateralCircleCloud :
    Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) equilateralCircleCloud = 1 := by
  have hmem : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ equilateralCircleCloud := by simp
  apply le_antisymm
  · calc
      Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) equilateralCircleCloud
        ≤ dist (0 : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] :=
          Metric.infDist_le_dist_of_mem hmem
      _ = ‖(!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ := dist_zero_left _
      _ = 1 := norm_eq_one_of_mem_equilateralCircleCloud hmem
  · refine (Metric.le_infDist ⟨!₂[0, 1], hmem⟩).mpr fun x hx ↦ ?_
    rw [dist_zero_left, norm_eq_one_of_mem_equilateralCircleCloud hx]

/-- All three points of `equilateralCircleCloud` are nearest points to `0`. -/
theorem nearestPoints_equilateralCircleCloud_zero :
    nearestPoints equilateralCircleCloud 0 = equilateralCircleCloud := by
  ext x
  rw [mem_nearestPoints_iff, infDist_zero_equilateralCircleCloud, dist_zero_left]
  exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, norm_eq_one_of_mem_equilateralCircleCloud hx⟩⟩

/-- The origin `0` lies in the convex hull of `equilateralCircleCloud`. -/
theorem zero_mem_convexHull_equilateralCircleCloud :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ equilateralCircleCloud := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[Real.sqrt 3 / 2, -1 / 2]
  let x₂ : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sqrt 3 / 2, -1 / 2]
  have hx₀ : x₀ ∈ convexHull ℝ equilateralCircleCloud := subset_convexHull ℝ _ (by simp [x₀])
  have hx₁ : x₁ ∈ convexHull ℝ equilateralCircleCloud := subset_convexHull ℝ _ (by simp [x₁])
  have hx₂ : x₂ ∈ convexHull ℝ equilateralCircleCloud := subset_convexHull ℝ _ (by simp [x₂])
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ convexHull ℝ equilateralCircleCloud :=
    (convex_convexHull ℝ equilateralCircleCloud) hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
  have hbary :
      (1 / 3 : ℝ) • x₀ + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) ∈
        convexHull ℝ equilateralCircleCloud :=
    (convex_convexHull ℝ equilateralCircleCloud) hx₀ hmid (by norm_num) (by norm_num) (by norm_num)
  convert hbary using 1
  ext i
  fin_cases i
  · change (0 : ℝ) = (1 / 3 : ℝ) * 0 + (2 / 3 : ℝ) *
      ((1 / 2 : ℝ) * (Real.sqrt 3 / 2) + (1 / 2 : ℝ) * (-Real.sqrt 3 / 2))
    ring
  · change (0 : ℝ) = (1 / 3 : ℝ) * 1 + (2 / 3 : ℝ) *
      ((1 / 2 : ℝ) * (-1 / 2) + (1 / 2 : ℝ) * (-1 / 2))
    ring

/-- `equilateralCircleCloud` affinely spans `ℝ²`. -/
theorem affineSpan_equilateralCircleCloud : affineSpan ℝ equilateralCircleCloud = ⊤ := by
  rw [eq_top_iff]
  intro p _
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[Real.sqrt 3 / 2, -1 / 2]
  let x₂ : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sqrt 3 / 2, -1 / 2]
  have hx₀ : x₀ ∈ affineSpan ℝ equilateralCircleCloud := subset_affineSpan ℝ _ (by simp [x₀])
  have hx₁ : x₁ ∈ affineSpan ℝ equilateralCircleCloud := subset_affineSpan ℝ _ (by simp [x₁])
  have hx₂ : x₂ ∈ affineSpan ℝ equilateralCircleCloud := subset_affineSpan ℝ _ (by simp [x₂])
  have hv₁ : x₁ -ᵥ x₂ ∈ (affineSpan ℝ equilateralCircleCloud).direction :=
    AffineSubspace.vsub_mem_direction hx₁ hx₂
  have hv₂ : x₀ -ᵥ x₁ ∈ (affineSpan ℝ equilateralCircleCloud).direction :=
    AffineSubspace.vsub_mem_direction hx₀ hx₁
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have he₀ : !₂[(1 : ℝ), 0] ∈ (affineSpan ℝ equilateralCircleCloud).direction := by
    have hsmul := (affineSpan ℝ equilateralCircleCloud).direction.smul_mem (Real.sqrt 3)⁻¹ hv₁
    convert hsmul using 1
    ext i
    fin_cases i
    · change (1 : ℝ) = (Real.sqrt 3)⁻¹ * (Real.sqrt 3 / 2 - (-Real.sqrt 3 / 2))
      field_simp [hs3_pos.ne']
      ring
    · change (0 : ℝ) = (Real.sqrt 3)⁻¹ * (-1 / 2 - (-1 / 2))
      ring
  have he₁ : !₂[(0 : ℝ), 1] ∈ (affineSpan ℝ equilateralCircleCloud).direction := by
    have hcomb := (affineSpan ℝ equilateralCircleCloud).direction.smul_mem (2 / 3 : ℝ)
      ((affineSpan ℝ equilateralCircleCloud).direction.add_mem hv₂
        ((affineSpan ℝ equilateralCircleCloud).direction.smul_mem (Real.sqrt 3 / 2) he₀))
    convert hcomb using 1
    ext i
    fin_cases i
    · change (0 : ℝ) = (2 / 3 : ℝ) * ((0 - Real.sqrt 3 / 2) + (Real.sqrt 3 / 2) * 1)
      ring
    · change (1 : ℝ) = (2 / 3 : ℝ) * ((1 - (-1 / 2)) + (Real.sqrt 3 / 2) * 0)
      ring
  have hp_dir : p -ᵥ x₀ ∈ (affineSpan ℝ equilateralCircleCloud).direction := by
    have hlin := (affineSpan ℝ equilateralCircleCloud).direction.add_mem
      ((affineSpan ℝ equilateralCircleCloud).direction.smul_mem (p.ofLp 0) he₀)
      ((affineSpan ℝ equilateralCircleCloud).direction.smul_mem (p.ofLp 1 - 1) he₁)
    convert hlin using 1
    ext i
    fin_cases i
    · change p.ofLp 0 - 0 = p.ofLp 0 * 1 + (p.ofLp 1 - 1) * 0
      ring
    · change p.ofLp 1 - 1 = p.ofLp 0 * 0 + (p.ofLp 1 - 1) * 1
      ring
  simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hp_dir hx₀

/-- No nonzero vector in `ℝ²` has nonpositive inner product with all three vertices of
`equilateralCircleCloud`. -/
theorem not_exists_inner_nonpos_equilateralCircleCloud :
    ¬ ∃ v : EuclideanSpace ℝ (Fin 2),
      v ≠ 0 ∧ ∀ x ∈ equilateralCircleCloud, ⟪v, x⟫_ℝ ≤ 0 := by
  rintro ⟨v, hv_ne, hv_le⟩
  have h₀ := hv_le !₂[0, 1] (by simp)
  have h₁ := hv_le !₂[Real.sqrt 3 / 2, -1 / 2] (by simp)
  have h₂ := hv_le !₂[-Real.sqrt 3 / 2, -1 / 2] (by simp)
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, RCLike.conj_to_real] at h₀ h₁ h₂
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hv1 : v.ofLp 1 = 0 := by linarith
  have hv0 : v.ofLp 0 = 0 := by nlinarith
  apply hv_ne
  ext i
  fin_cases i
  · exact hv0
  · exact hv1

/-- Intended-domain instantiation: `0` is a non-degenerate topological critical point of index `2`
of `p ↦ Metric.infDist p equilateralCircleCloud` on `ℝ²`. -/
theorem isNondegTopCriticalPoint_infDist_equilateralCircleCloud_zero :
    IsNondegTopCriticalPoint (fun p ↦ Metric.infDist p equilateralCircleCloud) 2 0 :=
  isNondegTopCriticalPoint_infDist_zero_of_not_exists_inner_nonpos
    finite_equilateralCircleCloud
    nearestPoints_equilateralCircleCloud_zero
    not_exists_inner_nonpos_equilateralCircleCloud

/-- Consequently, `0` is a topological critical point of
`p ↦ Metric.infDist p equilateralCircleCloud` on `ℝ²`. -/
theorem isTopCriticalPoint_infDist_equilateralCircleCloud_zero :
    IsTopCriticalPoint (fun p ↦ Metric.infDist p equilateralCircleCloud) 0 :=
  isNondegTopCriticalPoint_infDist_equilateralCircleCloud_zero.isTopCriticalPoint

end PlanarWitness

end Papers.arxiv_2407_15578.TopologicalMorse

end
