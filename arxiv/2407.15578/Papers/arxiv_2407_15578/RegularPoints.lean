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

public import Papers.arxiv_2407_15578.ConicSeparation
public import Papers.arxiv_2407_15578.DistanceGradient
public import Papers.arxiv_2407_15578.TopologicalMorse

import PaperLib.Topology.BorsukUlam.InvarianceDomain

/-!
# Topological Regularity of Equidistant Point Clouds in a Closed Half-Space

This module proves that when a finite point cloud $X \subseteq \mathbb{R}^m$ affinely spans
$\mathbb{R}^m$, has all points equidistant from $z \in \mathrm{Conv}(X)$ ($\Pi_X(z) = X$), and
admits a nonzero vector $v \in \mathbb{R}^m \setminus \{0\}$ such that
$\langle v, x - z \rangle \le 0$ for every $x \in X$, the point $z$ is a topological regular point
of the distance function $d_X(p) = \mathrm{infDist}(p, X)$ (`arXiv:2407.15578v1`).

After translating $z$ to $0$, choosing a unit separation vector $u$ with uniform directional margin
$\lambda > 0$ on $\{w : \langle u, w \rangle \le 0\}$
(`TopologicalMorse.exists_unit_vec_and_pos_margin_of_exists_inner_nonpos`), and aligning $u$ with
the first standard basis vector $e_0$ via a Householder reflection, we construct the perspective
chart
$$\Psi(p) = \bigl(d_X(p) - R,\; \tfrac{\rho}{\rho - p_0}\, p_1,\; \dots,\;
  \tfrac{\rho}{\rho - p_0}\, p_{m - 1}\bigr)$$
centered at $P = \rho e_0$ ($\rho = \lambda / 4$) on a small open ball $B(0, \varepsilon)$. We
prove a uniform inner-product lower bound $\langle P - p, p - x \rangle \ge C \|p\|$ for all
$p \in B(0, \varepsilon)$ and $x \in \Pi_X(p)$, deduce strict monotonicity of $d_X$ along rays
through $P$ inside $B(0, \varepsilon)$ (including rays passing through $0$), and conclude by local
Euclidean invariance of domain (`isOpen_image_of_continuousOn_injOn` and
`homeomorphImageOfContinuousOnInjOn`) that $\Psi$ is a local homeomorphism straightening $d_X$.

## Main declarations

- `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_infDist_zero_of_exists_inner_nonpos`:
  centered ($z = 0$) topological regularity of `p ↦ Metric.infDist p X` when `X` is finite,
  `affineSpan ℝ X = ⊤`, `nearestPoints X 0 = X`, `0 ∈ convexHull ℝ X`, and some `v ≠ 0` has
  nonpositive inner product on `X`.
- `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_infDist_of_exists_inner_nonpos`:
  general topological regularity at an arbitrary point `z ∈ EuclideanSpace ℝ (Fin m)` obtained by
  translation.
- `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_infDist_planarThreePointCloud`:
  concrete planar instantiation showing that `0` is a topological regular point of the distance
  function to `planarThreePointCloud = {(-1, 0), (1, 0), (0, 1)} ⊆ ℝ²`.

## Source correspondence

- Proposition 2.2 (`main.tex`, lines 239–314 of `arXiv:2407.15578v1`):
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_infDist_zero_of_exists_inner_nonpos`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_infDist_of_exists_inner_nonpos`.
- Figure 1 middle panel (`main.tex`, lines 171–178 and 229–230 of `arXiv:2407.15578v1`):
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_infDist_planarThreePointCloud`.
-/

public section

open Set Metric
open scoped InnerProductSpace

namespace Papers.arxiv_2407_15578.TopologicalMorse

/-! ### 1. Isometric transport and quantitative inner-product lower bound -/

private lemma dim_pos_of_ne_zero {m : ℕ} {v : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0) :
    0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact False.elim (hv (Subsingleton.elim v 0))
  · exact hm

private lemma norm_eq_infDist_of_nearestPoints_zero_eq_self {E : Type*} [NormedAddCommGroup E]
    {X : Set E} (hproj : nearestPoints X 0 = X) {x : E} (hx : x ∈ X) :
    ‖x‖ = Metric.infDist 0 X := by
  have hx0 : x ∈ nearestPoints X 0 := hproj.symm ▸ hx
  rw [← dist_zero_left]
  exact (mem_nearestPoints_iff.mp hx0).2

private lemma nearestPoints_image_isometryEquiv {E : Type*} [PseudoMetricSpace E]
    (g : E ≃ᵢ E) (X : Set E) (z : E) :
    nearestPoints (g '' X) (g z) = g '' nearestPoints X z := by
  ext y
  constructor
  · intro hy
    rcases (mem_nearestPoints_iff.mp hy).1 with ⟨x, hx, rfl⟩
    have hdist : dist (g z) (g x) = Metric.infDist (g z) (g '' X) :=
      (mem_nearestPoints_iff.mp hy).2
    rw [g.isometry.dist_eq, Metric.infDist_image g.isometry] at hdist
    exact ⟨x, mem_nearestPoints_iff.mpr ⟨hx, hdist⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxX, hdist⟩ := mem_nearestPoints_iff.mp hx
    refine mem_nearestPoints_iff.mpr ⟨Set.mem_image_of_mem g hxX, ?_⟩
    rw [g.isometry.dist_eq, Metric.infDist_image g.isometry]
    exact hdist

private lemma exists_ball_and_pos_const_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} (hproj : nearestPoints X 0 = X)
    (hconv : (0 : E) ∈ convexHull ℝ X) (hR : 0 < Metric.infDist 0 X)
    {u : E} (hu_norm : ‖u‖ = 1) {lam : ℝ} (hlam : 0 < lam)
    (hu_nonpos : ∀ x ∈ X, ⟪u, x⟫_ℝ ≤ 0)
    (hmargin : ∀ w : E, ⟪u, w⟫_ℝ ≤ 0 → ∃ x ∈ X, lam * ‖w‖ ≤ ⟪w, x⟫_ℝ) :
    ∃ ρ ε C : ℝ,
      0 < ρ ∧ 0 < ε ∧ ε ≤ ρ / 2 ∧ ε ≤ Metric.infDist 0 X / 2 ∧ 0 < C ∧
        ∀ p ∈ Metric.ball (0 : E) ε, ∀ x ∈ nearestPoints X p,
          C * ‖p‖ ≤ ⟪ρ • u - p, p - x⟫_ℝ := by
  let R : ℝ := Metric.infDist 0 X
  have hR_pos : 0 < R := hR
  let ρ : ℝ := lam / 4
  have hρ_pos : 0 < ρ := by positivity
  let c₀ : ℝ := lam / (2 * R)
  have hc₀_pos : 0 < c₀ := by positivity
  have h1c₀_pos : 0 < 1 + c₀ := by positivity
  let α : ℝ := ρ * c₀ / (2 * (1 + c₀))
  have hα_pos : 0 < α := by positivity
  let ε : ℝ := min (ρ / 2) (min (R / 2) (min (lam / 4) α))
  have hε_pos : 0 < ε := by positivity
  have hε_ρ : ε ≤ ρ / 2 := min_le_left _ _
  have hε_R : ε ≤ R / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_lam : ε ≤ lam / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_α : ε ≤ α :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let C : ℝ := min (lam / 2) (min α (ρ / 2))
  have hC_pos : 0 < C := by positivity
  have hC_lam : C ≤ lam / 2 := min_le_left _ _
  have hC_α : C ≤ α := (min_le_right _ _).trans (min_le_left _ _)
  have hC_ρ : C ≤ ρ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ, ε, C, hρ_pos, hε_pos, hε_ρ, hε_R, hC_pos, fun p hp x hx ↦ ?_⟩
  have hp_lt : ‖p‖ < ε := by simpa using hp
  have hxX : x ∈ X := (mem_nearestPoints_iff.mp hx).1
  have hvor : ∀ x' ∈ X, ⟪p, x'⟫_ℝ ≤ ⟪p, x⟫_ℝ :=
    (mem_nearestPoints_iff_forall_inner_le hproj hxX).mp hx
  let pu : ℝ := ⟪u, p⟫_ℝ
  let p_perp : E := p - pu • u
  have hp_sq : ‖p‖ ^ 2 ≤ ε * ‖p‖ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hp_lt.le (norm_nonneg p)
  have hux_nonpos : ρ * ⟪u, x⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hρ_pos.le (hu_nonpos x hxX)
  have hmaster : ρ * pu - ε * ‖p‖ + ⟪p, x⟫_ℝ ≤ ⟪ρ • u - p, p - x⟫_ℝ := by
    have hexp : ⟪ρ • u - p, p - x⟫_ℝ = ρ * pu - ρ * ⟪u, x⟫_ℝ - ‖p‖ ^ 2 + ⟪p, x⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    linarith
  rcases le_or_gt pu 0 with hpu_le | hpu_pos
  · obtain ⟨x', hx'X, hx'_le⟩ := hmargin p hpu_le
    have hpx_ge : lam * ‖p‖ ≤ ⟪p, x⟫_ℝ := hx'_le.trans (hvor x' hx'X)
    have hpu_ge : -‖p‖ ≤ pu := by
      have habs : |pu| ≤ ‖p‖ := by
        simpa [pu, hu_norm] using abs_real_inner_le_norm u p
      exact neg_le_of_abs_le habs
    have hρpu : -ρ * ‖p‖ ≤ ρ * pu := by nlinarith
    have hρ_def : ρ = lam / 4 := rfl
    have hstep : (lam / 2) * ‖p‖ ≤ ρ * pu - ε * ‖p‖ + ⟪p, x⟫_ℝ := by
      nlinarith [norm_nonneg p]
    exact (mul_le_mul_of_nonneg_right hC_lam (norm_nonneg p)).trans (hstep.trans hmaster)
  · have hp_decomp : p = pu • u + p_perp := by simp [p_perp]
    have hp_norm_le : ‖p‖ ≤ pu + ‖p_perp‖ := by
      calc
        ‖p‖ = ‖pu • u + p_perp‖ := congrArg norm hp_decomp
        _ ≤ ‖pu • u‖ + ‖p_perp‖ := norm_add_le _ _
        _ = pu + ‖p_perp‖ := by
          rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hpu_pos.le]
    rcases le_or_gt (c₀ * ‖p_perp‖) pu with hc₀_le | hc₀_gt
    · have hpx_nonneg : 0 ≤ ⟪p, x⟫_ℝ := by
        simpa using inner_nonneg_of_mem_nearestPoints_of_mem_convexHull hproj hconv hx
      have hpu_bound : c₀ * ‖p‖ ≤ (1 + c₀) * pu := by nlinarith
      have hρpu_bound : 2 * α * ‖p‖ ≤ ρ * pu := by
        have h2α : 2 * α = ρ * c₀ / (1 + c₀) := by
          dsimp [α]
          field_simp [h1c₀_pos.ne']
        rw [h2α, div_mul_eq_mul_div, div_le_iff₀ h1c₀_pos]
        calc
          ρ * c₀ * ‖p‖ = ρ * (c₀ * ‖p‖) := by ring
          _ ≤ ρ * ((1 + c₀) * pu) := mul_le_mul_of_nonneg_left hpu_bound hρ_pos.le
          _ = ρ * pu * (1 + c₀) := by ring
      have hstep : α * ‖p‖ ≤ ρ * pu - ε * ‖p‖ + ⟪p, x⟫_ℝ := by
        nlinarith [norm_nonneg p]
      exact (mul_le_mul_of_nonneg_right hC_α (norm_nonneg p)).trans (hstep.trans hmaster)
    · have hu_perp : ⟪u, p_perp⟫_ℝ ≤ 0 := by
        have hzero : ⟪u, p_perp⟫_ℝ = 0 := by
          dsimp [p_perp, pu]
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
          ring
        exact hzero.le
      obtain ⟨x', hx'X, hx'_le⟩ := hmargin p_perp hu_perp
      have hnorm_x' : ‖x'‖ = R := norm_eq_infDist_of_nearestPoints_zero_eq_self hproj hx'X
      have hux'_ge : -R ≤ ⟪u, x'⟫_ℝ := by
        have habs : |⟪u, x'⟫_ℝ| ≤ R := by
          simpa [hu_norm, hnorm_x'] using abs_real_inner_le_norm u x'
        exact neg_le_of_abs_le habs
      have hRpu : R * pu ≤ (lam / 2) * ‖p_perp‖ := by
        have hRc₀ : R * c₀ = lam / 2 := by
          dsimp [c₀]
          field_simp [hR_pos.ne']
        calc
          R * pu ≤ R * (c₀ * ‖p_perp‖) := mul_le_mul_of_nonneg_left hc₀_gt.le hR_pos.le
          _ = (R * c₀) * ‖p_perp‖ := by ring
          _ = (lam / 2) * ‖p_perp‖ := by rw [hRc₀]
      have hpx' : (lam / 2) * ‖p_perp‖ ≤ ⟪p, x'⟫_ℝ := by
        have hp_inner : ⟪p, x'⟫_ℝ = pu * ⟪u, x'⟫_ℝ + ⟪p_perp, x'⟫_ℝ := by
          conv_lhs => rw [hp_decomp]
          rw [inner_add_left, real_inner_smul_left]
        rw [hp_inner]
        nlinarith
      have hpx_ge : ρ * ‖p_perp‖ ≤ ⟪p, x⟫_ℝ := by
        have hρ_le_half : ρ ≤ lam / 2 := by
          dsimp [ρ]
          linarith
        exact (mul_le_mul_of_nonneg_right hρ_le_half (norm_nonneg p_perp)).trans
          (hpx'.trans (hvor x' hx'X))
      have hstep : (ρ / 2) * ‖p‖ ≤ ρ * pu - ε * ‖p‖ + ⟪p, x⟫_ℝ := by
        nlinarith [norm_nonneg p]
      exact (mul_le_mul_of_nonneg_right hC_ρ (norm_nonneg p)).trans (hstep.trans hmaster)

/-! ### 2. Strict monotonicity of `Metric.infDist` along rays through `P` -/

private lemma subsegment_infDist_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hX : IsCompact X) (hne : X.Nonempty)
    {P : E} {ε C : ℝ} (hC_pos : 0 < C)
    (hball_disj : ∀ p ∈ Metric.ball (0 : E) ε, p ∉ X)
    (hinner : ∀ p ∈ Metric.ball (0 : E) ε, ∀ x ∈ nearestPoints X p,
      C * ‖p‖ ≤ ⟪P - p, p - x⟫_ℝ)
    {p' p'' : E} (hp' : p' ∈ Metric.ball (0 : E) ε) (hp'' : p'' ∈ Metric.ball (0 : E) ε)
    {c : ℝ} (hc_pos : 0 < c) (hc_lt : c < 1) (hcol : p'' - P = c • (p' - P))
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ < s₂) (hs₂ : s₂ ≤ 1) :
    let q : ℝ → E := fun s ↦ (1 - s) • p' + s • p''
    Metric.infDist (q s₁) X ≤ Metric.infDist (q s₂) X ∧
      ((∀ s ∈ Set.Icc s₁ s₂, q s ≠ 0) → Metric.infDist (q s₁) X < Metric.infDist (q s₂) X) := by
  intro q
  have hq_eq : ∀ s : ℝ, q s = p' + s • (p'' - p') := by
    intro s
    dsimp [q]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hq_aff : ∀ t : ℝ, (1 - t) • q s₁ + t • q s₂ = q ((1 - t) * s₁ + t * s₂) := by
    intro t
    rw [hq_eq s₁, hq_eq s₂, hq_eq ((1 - t) * s₁ + t * s₂),
      smul_add, smul_add, smul_smul, smul_smul, add_smul]
    have hp'_sum : (1 - t) • p' + t • p' = p' := by
      rw [← add_smul, sub_add_cancel, one_smul]
    calc
      (1 - t) • p' + ((1 - t) * s₁) • (p'' - p') + (t • p' + (t * s₂) • (p'' - p'))
        = ((1 - t) • p' + t • p') +
            (((1 - t) * s₁) • (p'' - p') + (t * s₂) • (p'' - p')) := by abel
      _ = p' + (((1 - t) * s₁) • (p'' - p') + (t * s₂) • (p'' - p')) := by rw [hp'_sum]
  have hq_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, q s ∈ Metric.ball (0 : E) ε := by
    intro s hs
    exact (convex_ball (0 : E) ε) hp' hp'' (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • q s₁ + t • q s₂ ∉ X := by
    intro t ht
    rw [hq_aff]
    have hs_mem : (1 - t) * s₁ + t * s₂ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    exact hball_disj _ (hq_ball _ hs_mem)
  obtain ⟨t₀, ht₀_mem, x, hx, hp_ne_x, hslope⟩ :=
    exists_mem_segment_nearestPoints_inner_le_infDist_sub hX hne hseg
  let s₀ : ℝ := (1 - t₀) * s₁ + t₀ * s₂
  have hs₀_sub : s₀ ∈ Set.Icc s₁ s₂ := by
    refine ⟨by nlinarith [ht₀_mem.1, ht₀_mem.2], by nlinarith [ht₀_mem.1, ht₀_mem.2]⟩
  have hs₀_unit : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₁.trans hs₀_sub.1, hs₀_sub.2.trans hs₂⟩
  have hp_eq : (1 - t₀) • q s₁ + t₀ • q s₂ = q s₀ := hq_aff t₀
  rw [hp_eq] at hx hp_ne_x hslope
  have hdiff_p : p'' - p' = (1 - c) • (P - p') := by
    have hP : P - p'' = c • (P - p') := by
      calc
        P - p'' = -(p'' - P) := by abel
        _ = -(c • (p' - P)) := by rw [hcol]
        _ = c • (P - p') := by rw [← smul_neg, neg_sub]
    calc
      p'' - p' = (P - p') - (P - p'') := by abel
      _ = (1 : ℝ) • (P - p') - c • (P - p') := by rw [one_smul, hP]
      _ = (1 - c) • (P - p') := (sub_smul 1 c (P - p')).symm
  have hP_qs₀ : P - q s₀ = (1 - s₀ * (1 - c)) • (P - p') := by
    calc
      P - q s₀ = P - ((1 - s₀) • p' + s₀ • p'') := rfl
      _ = P - (p' + s₀ • (p'' - p')) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      _ = (1 : ℝ) • (P - p') - s₀ • ((1 - c) • (P - p')) := by
        rw [one_smul, hdiff_p]
        abel
      _ = (1 - s₀ * (1 - c)) • (P - p') := by
        rw [smul_smul, ← sub_smul]
  have hden_pos : 0 < 1 - s₀ * (1 - c) := by nlinarith [hs₀_unit.1, hs₀_unit.2]
  let μ : ℝ := ((s₂ - s₁) * (1 - c)) / (1 - s₀ * (1 - c))
  have hμ_pos : 0 < μ := by
    refine div_pos (mul_pos ?_ ?_) hden_pos
    · linarith
    · linarith
  have hdir : q s₂ - q s₁ = μ • (P - q s₀) := by
    have hq_diff : q s₂ - q s₁ = ((s₂ - s₁) * (1 - c)) • (P - p') := by
      calc
        q s₂ - q s₁ = (s₂ - s₁) • (p'' - p') := by
          rw [hq_eq s₂, hq_eq s₁, add_sub_add_left_eq_sub, ← sub_smul]
        _ = ((s₂ - s₁) * (1 - c)) • (P - p') := by
          rw [hdiff_p, smul_smul]
    rw [hq_diff, hP_qs₀, smul_smul]
    congr 1
    dsimp [μ]
    exact (div_mul_cancel₀ _ hden_pos.ne').symm
  have hnorm_px_pos : 0 < ‖q s₀ - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne_x)
  have hC_bound : C * ‖q s₀‖ ≤ ⟪P - q s₀, q s₀ - x⟫_ℝ :=
    hinner (q s₀) (hq_ball s₀ hs₀_unit) x hx
  have hlow : ‖q s₀ - x‖⁻¹ * (μ * (C * ‖q s₀‖)) ≤
      Metric.infDist (q s₂) X - Metric.infDist (q s₁) X := by
    calc
      ‖q s₀ - x‖⁻¹ * (μ * (C * ‖q s₀‖))
        ≤ ‖q s₀ - x‖⁻¹ * (μ * ⟪P - q s₀, q s₀ - x⟫_ℝ) := by
          gcongr
      _ = ⟪‖q s₀ - x‖⁻¹ • (q s₀ - x), q s₂ - q s₁⟫_ℝ := by
          rw [hdir, real_inner_smul_left, real_inner_smul_right, real_inner_comm]
      _ ≤ Metric.infDist (q s₂) X - Metric.infDist (q s₁) X := hslope
  refine ⟨?_, fun hno0 ↦ ?_⟩
  · have hnonneg : 0 ≤ ‖q s₀ - x‖⁻¹ * (μ * (C * ‖q s₀‖)) := by positivity
    linarith
  · have hqs₀_pos : 0 < ‖q s₀‖ := norm_pos_iff.mpr (hno0 s₀ hs₀_sub)
    have hpos : 0 < ‖q s₀ - x‖⁻¹ * (μ * (C * ‖q s₀‖)) := by positivity
    linarith

private lemma infDist_lt_along_ray {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hX : IsCompact X) (hne : X.Nonempty)
    {P : E} {ε C : ℝ} (hC_pos : 0 < C)
    (hball_disj : ∀ p ∈ Metric.ball (0 : E) ε, p ∉ X)
    (hinner : ∀ p ∈ Metric.ball (0 : E) ε, ∀ x ∈ nearestPoints X p,
      C * ‖p‖ ≤ ⟪P - p, p - x⟫_ℝ)
    {p' p'' : E} (hp' : p' ∈ Metric.ball (0 : E) ε) (hp'' : p'' ∈ Metric.ball (0 : E) ε)
    (hne_p : p' ≠ p'') {c : ℝ} (hc_pos : 0 < c) (hc_lt : c < 1)
    (hcol : p'' - P = c • (p' - P)) :
    Metric.infDist p' X < Metric.infDist p'' X := by
  let q : ℝ → E := fun s ↦ (1 - s) • p' + s • p''
  have hq0 : q 0 = p' := by simp [q]
  have hq1 : q 1 = p'' := by simp [q]
  have hq_eq : ∀ s : ℝ, q s = p' + s • (p'' - p') := by
    intro s
    dsimp [q]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hq_inj : Function.Injective q := by
    intro a b hab
    have hsub : (b - a) • (p'' - p') = 0 := by
      calc
        (b - a) • (p'' - p') = q b - q a := by
          rw [hq_eq b, hq_eq a, add_sub_add_left_eq_sub, ← sub_smul]
        _ = 0 := sub_eq_zero.mpr hab.symm
    rcases smul_eq_zero.mp hsub with hba | hp_eq
    · linarith
    · exact False.elim (hne_p (sub_eq_zero.mp hp_eq).symm)
  rw [← hq0, ← hq1]
  by_cases h0_left : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 3), q s ≠ 0
  · have h1 := (subsegment_infDist_step hX hne hC_pos hball_disj hinner hp' hp'' hc_pos hc_lt hcol
      (le_refl 0) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1)).2 h0_left
    have h2 := (subsegment_infDist_step hX hne hC_pos hball_disj hinner hp' hp'' hc_pos hc_lt hcol
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) (le_refl 1)).1
    exact lt_of_lt_of_le h1 h2
  · push Not at h0_left
    obtain ⟨a, ha_mem, hqa⟩ := h0_left
    have h0_right : ∀ s ∈ Set.Icc (2 / 3 : ℝ) 1, q s ≠ 0 := by
      intro s hs hqs
      have hsa : s = a := hq_inj (hqs.trans hqa.symm)
      linarith [ha_mem.2, hs.1]
    have h1 := (subsegment_infDist_step hX hne hC_pos hball_disj hinner hp' hp'' hc_pos hc_lt hcol
      (le_refl 0) (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) ≤ 1)).1
    have h2 := (subsegment_infDist_step hX hne hC_pos hball_disj hinner hp' hp'' hc_pos hc_lt hcol
      (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) (le_refl 1)).2 h0_right
    exact lt_of_le_of_lt h1 h2

/-! ### 3. Perspective chart in aligned coordinates (`u = e₀`) -/

private noncomputable def perspectiveChart {m : ℕ} (hm : 0 < m)
    (X : Set (EuclideanSpace ℝ (Fin m))) (R ρ : ℝ)
    (p : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦
    if i = ⟨0, hm⟩ then Metric.infDist p X - R
    else (ρ / (ρ - p ⟨0, hm⟩)) * p i

private lemma sub_coord_pos_of_mem_ball {m : ℕ} (hm : 0 < m) {ρ ε : ℝ}
    (hε_pos : 0 < ε) (hε_ρ : ε ≤ ρ / 2) {p : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ε) :
    0 < ρ - p ⟨0, hm⟩ := by
  have hp_lt : ‖p‖ < ε := by simpa using hp
  have hcoord : p ⟨0, hm⟩ ≤ ‖p‖ :=
    (le_abs_self (p ⟨0, hm⟩)).trans
      (Real.norm_eq_abs (p ⟨0, hm⟩) ▸ PiLp.norm_apply_le p ⟨0, hm⟩)
  linarith

private lemma continuousOn_perspectiveChart {m : ℕ} (hm : 0 < m)
    (X : Set (EuclideanSpace ℝ (Fin m))) (R : ℝ) {ρ ε : ℝ}
    (hε_pos : 0 < ε) (hε_ρ : ε ≤ ρ / 2) :
    ContinuousOn (perspectiveChart hm X R ρ)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ε) := by
  have hcoord : ContinuousOn
      (fun (p : EuclideanSpace ℝ (Fin m)) (i : Fin m) ↦
        if i = ⟨0, hm⟩ then Metric.infDist p X - R
        else (ρ / (ρ - p ⟨0, hm⟩)) * p i)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ε) := by
    rw [continuousOn_pi]
    intro i
    by_cases hi : i = ⟨0, hm⟩
    · simp only [hi, ↓reduceIte]
      exact ((Metric.continuous_infDist_pt X).sub continuous_const).continuousOn
    · simp only [hi, ↓reduceIte]
      have hproj0 : Continuous fun p : EuclideanSpace ℝ (Fin m) ↦ p ⟨0, hm⟩ :=
        PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) ⟨0, hm⟩
      have hproji : Continuous fun p : EuclideanSpace ℝ (Fin m) ↦ p i :=
        PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i
      refine (continuousOn_const.div (continuousOn_const.sub hproj0.continuousOn) ?_).mul
        hproji.continuousOn
      intro p hp
      exact (sub_coord_pos_of_mem_ball hm hε_pos hε_ρ hp).ne'
  exact ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp_continuousOn hcoord).congr
    fun _ _ ↦ rfl

private lemma injOn_perspectiveChart {m : ℕ} (hm : 0 < m)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : IsCompact X) (hne : X.Nonempty)
    {R ρ ε C : ℝ} (hρ_pos : 0 < ρ) (hε_pos : 0 < ε) (hε_ρ : ε ≤ ρ / 2) (hC_pos : 0 < C)
    (hball_disj : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ε, p ∉ X)
    (hinner : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ε, ∀ x ∈ nearestPoints X p,
      C * ‖p‖ ≤ ⟪ρ • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ) - p, p - x⟫_ℝ) :
    Set.InjOn (perspectiveChart hm X R ρ) (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ε) := by
  intro p' hp' p'' hp'' hΨ
  by_contra hne_p
  let i₀ : Fin m := ⟨0, hm⟩
  let P : EuclideanSpace ℝ (Fin m) := ρ • EuclideanSpace.single i₀ (1 : ℝ)
  have hd_eq : Metric.infDist p' X = Metric.infDist p'' X := by
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin m) ↦ q i₀) hΨ
    dsimp [perspectiveChart, i₀] at h0
    linarith
  have hden' : 0 < ρ - p' i₀ := sub_coord_pos_of_mem_ball hm hε_pos hε_ρ hp'
  have hden'' : 0 < ρ - p'' i₀ := sub_coord_pos_of_mem_ball hm hε_pos hε_ρ hp''
  let c : ℝ := (ρ - p'' i₀) / (ρ - p' i₀)
  have hc_pos : 0 < c := div_pos hden'' hden'
  have hcol : p'' - P = c • (p' - P) := by
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, P, PiLp.single_apply, ↓reduceIte,
        mul_one, c]
      have hne' : ρ - p' i₀ ≠ 0 := hden'.ne'
      field_simp [hne']
      ring
    · have hi_eq : (ρ / (ρ - p' i₀)) * p' i = (ρ / (ρ - p'' i₀)) * p'' i := by
        have hraw := congrArg (fun q : EuclideanSpace ℝ (Fin m) ↦ q i) hΨ
        change (if i = i₀ then Metric.infDist p' X - R else (ρ / (ρ - p' i₀)) * p' i) =
          (if i = i₀ then Metric.infDist p'' X - R else (ρ / (ρ - p'' i₀)) * p'' i) at hraw
        simpa only [hi, ↓reduceIte] using hraw
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, P, PiLp.single_apply,
        hi, ↓reduceIte, mul_zero, sub_zero, c]
      have hne' : ρ - p' i₀ ≠ 0 := hden'.ne'
      have hne'' : ρ - p'' i₀ ≠ 0 := hden''.ne'
      have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
      field_simp [hne', hne'', hρ_ne] at hi_eq ⊢
      linarith
  have hc_ne_one : c ≠ 1 := by
    intro hc1
    rw [hc1, one_smul] at hcol
    exact hne_p (sub_left_inj.mp hcol).symm
  rcases lt_or_gt_of_ne hc_ne_one with hc_lt | hc_gt
  · have hlt := infDist_lt_along_ray hX hne hC_pos hball_disj hinner hp' hp'' hne_p hc_pos hc_lt
      hcol
    exact hlt.ne hd_eq
  · have hcol' : p' - P = c⁻¹ • (p'' - P) := by
      rw [hcol, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
    have hlt := infDist_lt_along_ray hX hne hC_pos hball_disj hinner hp'' hp' (Ne.symm hne_p)
      (inv_pos.mpr hc_pos) (inv_lt_one_of_one_lt₀ hc_gt) hcol'
    exact hlt.ne hd_eq.symm

private lemma isTopRegularPoint_infDist_zero_of_aligned {m : ℕ} (hm : 0 < m)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : X.Finite)
    (hproj : nearestPoints X 0 = X) (hconv : (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ X)
    (hX_nontriv : X.Nontrivial) {lam : ℝ} (hlam : 0 < lam)
    (he₀_nonpos : ∀ x ∈ X, ⟪EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ), x⟫_ℝ ≤ 0)
    (hmargin : ∀ w : EuclideanSpace ℝ (Fin m),
      ⟪EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ), w⟫_ℝ ≤ 0 → ∃ x ∈ X, lam * ‖w‖ ≤ ⟪w, x⟫_ℝ) :
    IsTopRegularPoint (fun p ↦ Metric.infDist p X) 0 := by
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin m)).1 ⟨0, hm⟩
  let R : ℝ := Metric.infDist (0 : EuclideanSpace ℝ (Fin m)) X
  have hR_pos : 0 < R := infDist_pos_of_nearestPoints_eq_self_of_nontrivial hproj hX_nontriv
  obtain ⟨ρ, ε, C, hρ_pos, hε_pos, hε_ρ, hε_R, hC_pos, hinner⟩ :=
    exists_ball_and_pos_const_inner_le hproj hconv hR_pos he₀_norm hlam he₀_nonpos hmargin
  have hball_disj : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ε, p ∉ X := by
    intro p hp hx
    have hp_lt : ‖p‖ < ε := by simpa using hp
    have hp_norm : ‖p‖ = R := norm_eq_infDist_of_nearestPoints_zero_eq_self hproj hx
    linarith
  let W : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 ε
  let Ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := perspectiveChart hm X R ρ
  have hW_open : IsOpen W := Metric.isOpen_ball
  have h0W : (0 : EuclideanSpace ℝ (Fin m)) ∈ W := Metric.mem_ball_self hε_pos
  have hΨ_cont : ContinuousOn Ψ W := continuousOn_perspectiveChart hm X R hε_pos hε_ρ
  have hΨ_inj : Set.InjOn Ψ W :=
    injOn_perspectiveChart hm hX.isCompact hX_nontriv.nonempty hρ_pos hε_pos hε_ρ hC_pos
      hball_disj hinner
  have hV_open : IsOpen (Ψ '' W) := isOpen_image_of_continuousOn_injOn hW_open hΨ_cont hΨ_inj
  let ψ : ↥W ≃ₜ ↥(Ψ '' W) := homeomorphImageOfContinuousOnInjOn hW_open hΨ_cont hΨ_inj
  refine isTopRegularPoint_of_inv_homeomorph hm hW_open h0W hV_open ψ ?_ ?_
  · rw [coe_homeomorphImageOfContinuousOnInjOn_apply]
    ext i
    dsimp [Ψ, perspectiveChart, R]
    split_ifs <;> simp
  · intro p
    rw [coe_homeomorphImageOfContinuousOnInjOn_apply]
    dsimp [Ψ, perspectiveChart, R]

/-! ### 4. Main topological regularity theorems and planar witness -/

/-- If `X ⊆ EuclideanSpace ℝ (Fin m)` is finite, affinely spans `ℝ^m`, satisfies
`nearestPoints X 0 = X` and `0 ∈ convexHull ℝ X`, and admits a nonzero vector `v` with
`⟪v, x⟫_ℝ ≤ 0` for all `x ∈ X`, then `0` is a topological regular point of
`p ↦ Metric.infDist p X`. -/
theorem isTopRegularPoint_infDist_zero_of_exists_inner_nonpos {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX : X.Finite) (haff : affineSpan ℝ X = ⊤)
    (hproj : nearestPoints X 0 = X) (hconv : (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ X)
    (hv : ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ ∀ x ∈ X, ⟪v, x⟫_ℝ ≤ 0) :
    IsTopRegularPoint (fun p ↦ Metric.infDist p X) 0 := by
  have hm : 0 < m := by
    rcases hv with ⟨v₀, hv₀_ne, -⟩
    exact dim_pos_of_ne_zero hv₀_ne
  have hX_nontriv : X.Nontrivial :=
    (@Set.one_lt_ncard_iff_nontrivial _ X hX).mp (two_le_ncard_of_affineSpan_eq_top hm hX haff)
  obtain ⟨u, lam, hu_norm, hlam_pos, hu_nonpos, hmargin⟩ :=
    exists_unit_vec_and_pos_margin_of_exists_inner_nonpos hX haff hv
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin m)).1 ⟨0, hm⟩
  let L : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (ℝ ∙ (e₀ - u))ᗮ.reflection
  have hLe₀ : L e₀ = u := Submodule.reflection_sub (he₀_norm.trans hu_norm.symm)
  let X' : Set (EuclideanSpace ℝ (Fin m)) := L.symm '' X
  have hX'_fin : X'.Finite := hX.image L.symm
  have hX'_nontriv : X'.Nontrivial := hX_nontriv.image L.symm.injective
  have hX'_proj : nearestPoints X' 0 = X' := by
    have himg := nearestPoints_image_isometryEquiv L.symm.toIsometryEquiv X 0
    simpa [X', hproj] using himg
  have hX'_conv : (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ X' := by
    have himg : L.symm.toLinearEquiv.toLinearMap '' convexHull ℝ X = convexHull ℝ X' :=
      L.symm.toLinearEquiv.toLinearMap.image_convexHull X
    rw [← himg]
    exact ⟨0, hconv, map_zero _⟩
  have he₀_X' : ∀ y ∈ X', ⟪e₀, y⟫_ℝ ≤ 0 := by
    rintro _ ⟨x, hx, rfl⟩
    have hinner_eq : ⟪e₀, L.symm x⟫_ℝ = ⟪u, x⟫_ℝ := by
      calc
        ⟪e₀, L.symm x⟫_ℝ = ⟪L e₀, L (L.symm x)⟫_ℝ := (L.inner_map_map e₀ (L.symm x)).symm
        _ = ⟪u, x⟫_ℝ := by rw [hLe₀, L.apply_symm_apply]
    rw [hinner_eq]
    exact hu_nonpos x hx
  have hmargin_X' : ∀ w : EuclideanSpace ℝ (Fin m),
      ⟪e₀, w⟫_ℝ ≤ 0 → ∃ y ∈ X', lam * ‖w‖ ≤ ⟪w, y⟫_ℝ := by
    intro w hw
    have huLw : ⟪u, L w⟫_ℝ ≤ 0 := by
      rw [← hLe₀, L.inner_map_map]
      exact hw
    obtain ⟨x, hxX, hx_le⟩ := hmargin (L w) huLw
    refine ⟨L.symm x, ⟨x, hxX, rfl⟩, ?_⟩
    have hinner_eq : ⟪w, L.symm x⟫_ℝ = ⟪L w, x⟫_ℝ := by
      calc
        ⟪w, L.symm x⟫_ℝ = ⟪L w, L (L.symm x)⟫_ℝ := (L.inner_map_map w (L.symm x)).symm
        _ = ⟪L w, x⟫_ℝ := by rw [L.apply_symm_apply]
    rw [L.norm_map] at hx_le
    rwa [hinner_eq]
  have hreg_X' : IsTopRegularPoint (fun p ↦ Metric.infDist p X') 0 :=
    isTopRegularPoint_infDist_zero_of_aligned hm hX'_fin hX'_proj hX'_conv hX'_nontriv hlam_pos
      he₀_X' hmargin_X'
  have hfun_eq : (fun p ↦ Metric.infDist (L p) X) = (fun p ↦ Metric.infDist p X') := by
    ext p
    symm
    calc
      Metric.infDist p X' = Metric.infDist (L.symm (L p)) (L.symm '' X) := by
        rw [L.symm_apply_apply]
      _ = Metric.infDist (L p) X := Metric.infDist_image L.symm.isometry
  have hreg :=
    (isTopRegularPoint_comp_linearIsometryEquiv_iff (f := fun q ↦ Metric.infDist q X) L 0).mp
      (hfun_eq ▸ hreg_X')
  rwa [map_zero] at hreg

/-- If `X ⊆ EuclideanSpace ℝ (Fin m)` is finite, affinely spans `ℝ^m`, satisfies
`nearestPoints X z = X` and `z ∈ convexHull ℝ X`, and admits a nonzero vector `v` with
`⟪v, x - z⟫_ℝ ≤ 0` for all `x ∈ X`, then `z` is a topological regular point of
`p ↦ Metric.infDist p X`. -/
theorem isTopRegularPoint_infDist_of_exists_inner_nonpos {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {z : EuclideanSpace ℝ (Fin m)}
    (hX : X.Finite) (haff : affineSpan ℝ X = ⊤)
    (hproj : nearestPoints X z = X) (hconv : z ∈ convexHull ℝ X)
    (hv : ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ ∀ x ∈ X, ⟪v, x - z⟫_ℝ ≤ 0) :
    IsTopRegularPoint (fun p ↦ Metric.infDist p X) z := by
  let g : EuclideanSpace ℝ (Fin m) ≃ᵢ EuclideanSpace ℝ (Fin m) := IsometryEquiv.addLeft (-z)
  let A : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin m)) (-z)).toAffineMap
  have hgA : (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) = A := by
    ext x
    simp [g, A, vadd_eq_add]
  let X₀ : Set (EuclideanSpace ℝ (Fin m)) := g '' X
  have hX₀_fin : X₀.Finite := hX.image g
  have hX₀_aff : affineSpan ℝ X₀ = ⊤ := by
    change affineSpan ℝ (g '' X) = ⊤
    rw [hgA]
    exact AffineMap.span_eq_top_of_surjective A
      (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin m)) (-z)).surjective haff
  have hX₀_proj : nearestPoints X₀ 0 = X₀ := by
    have hgz : g z = 0 := by simp [g]
    have himg := nearestPoints_image_isometryEquiv g X z
    simpa [X₀, hgz, hproj] using himg
  have hX₀_conv : (0 : EuclideanSpace ℝ (Fin m)) ∈ convexHull ℝ X₀ := by
    have himg : A '' convexHull ℝ X = convexHull ℝ X₀ := by
      change A '' convexHull ℝ X = convexHull ℝ (g '' X)
      rw [hgA, A.image_convexHull]
    rw [← himg]
    exact ⟨z, hconv, by simp [A, vadd_eq_add]⟩
  have hX₀_v : ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ ∀ y ∈ X₀, ⟪v, y⟫_ℝ ≤ 0 := by
    obtain ⟨v, hv_ne, hv_le⟩ := hv
    refine ⟨v, hv_ne, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hsub : g x = x - z := by
      change -z + x = x - z
      abel
    rw [hsub]
    exact hv_le x hx
  have hreg₀ : IsTopRegularPoint (fun p ↦ Metric.infDist p X₀) 0 :=
    isTopRegularPoint_infDist_zero_of_exists_inner_nonpos hX₀_fin hX₀_aff hX₀_proj hX₀_conv hX₀_v
  have hfun_eq : (fun p ↦ Metric.infDist (z + p) X) = (fun p ↦ Metric.infDist p X₀) := by
    ext p
    symm
    calc
      Metric.infDist p X₀ = Metric.infDist (g (z + p)) (g '' X) := by
        have hgp : g (z + p) = p := by simp [g]
        rw [hgp]
      _ = Metric.infDist (z + p) X := Metric.infDist_image g.isometry
  have hreg :=
    (isTopRegularPoint_comp_add_right_iff (f := fun q ↦ Metric.infDist q X) z 0).mp
      (hfun_eq ▸ hreg₀)
  rwa [add_zero] at hreg

/-- Concrete planar instantiation on `planarThreePointCloud = {(-1, 0), (1, 0), (0, 1)} ⊆ ℝ²`:
the origin `0` is a topological regular point of `p ↦ Metric.infDist p planarThreePointCloud`. -/
theorem isTopRegularPoint_infDist_planarThreePointCloud :
    IsTopRegularPoint (fun p ↦ Metric.infDist p planarThreePointCloud) 0 := by
  have hnorm : ∀ x ∈ planarThreePointCloud, dist (0 : EuclideanSpace ℝ (Fin 2)) x = 1 := by
    rintro x (rfl | rfl | rfl) <;>
    · rw [dist_zero_left]
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      norm_num
  have hinf : Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) planarThreePointCloud = 1 := by
    apply le_antisymm
    · exact (Metric.infDist_le_dist_of_mem (x := 0) (y := !₂[1, 0]) (by simp)).trans_eq
        (hnorm !₂[1, 0] (by simp))
    · exact (Metric.le_infDist ⟨!₂[1, 0], by simp⟩).mpr fun x hx ↦ (hnorm x hx).ge
  have hproj : nearestPoints planarThreePointCloud 0 = planarThreePointCloud := by
    ext x
    rw [mem_nearestPoints_iff, hinf]
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hnorm x hx⟩⟩
  have hconv : (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ planarThreePointCloud := by
    have h₁ : (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ planarThreePointCloud :=
      subset_convexHull ℝ _ (by simp)
    have h₂ : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ planarThreePointCloud :=
      subset_convexHull ℝ _ (by simp)
    have hmid := (convex_convexHull ℝ planarThreePointCloud) h₁ h₂
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
    convert hmid using 1
    ext i
    fin_cases i <;> norm_num
  have hv : ∃ v : EuclideanSpace ℝ (Fin 2),
      v ≠ 0 ∧ ∀ x ∈ planarThreePointCloud, ⟪v, x⟫_ℝ ≤ 0 := by
    refine ⟨!₂[0, -1], ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h0
      norm_num at hc
    · rintro x (rfl | rfl | rfl) <;>
        simp [PiLp.inner_apply, Fin.sum_univ_two]
  exact isTopRegularPoint_infDist_zero_of_exists_inner_nonpos
    finite_planarThreePointCloud affineSpan_planarThreePointCloud hproj hconv hv

end Papers.arxiv_2407_15578.TopologicalMorse
