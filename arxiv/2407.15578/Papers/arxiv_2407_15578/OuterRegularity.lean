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

/-!
# Topological Classification at Point-Cloud Sites and Differential Regular Points

This module establishes the two outer regimes in the topological Morse classification of the
distance function $d_X(p) = \mathrm{infDist}(p, X)$ to a finite subset $X \subseteq \mathbb{R}^n$
(`arXiv:2407.15578v1`):

1. **Points of $X$ are index-$0$ non-degenerate topological critical points**: The global radial
   squaring map $q \mapsto \|q\| q$ defines a homeomorphism
   `Papers.arxiv_2407_15578.TopologicalMorse.radialSqHomeomorph` of $\mathbb{R}^n$ with inverse
   $p \mapsto \|p\|^{-1/2} p$ satisfying
   $\|\mathrm{radialSqHomeomorph}(q)\| = \|q\|^2 = \mathrm{quadForm}(n, 0, q)$. Translating by
   $x \in \mathbb{R}^n$ shows that $x$ is a non-degenerate topological critical point of index $0$
   for $p \mapsto d(p, x)$, and local germ agreement of $d_X$ with $d(\cdot, x)$ at any $x \in X$
   transfers this to $d_X$.
2. **Differential regular points are topological regular points**: For finite nonempty
   $X \subseteq \mathbb{R}^n$ and any $z \notin X$ with $z \notin \mathrm{Conv}(\Pi_X(z))$, the
   normalized displacement $u = \|z - \sigma_X(z)\|^{-1}(z - \sigma_X(z))$ from the convex-hull
   projection $\sigma_X(z)$ yields a uniform positive directional slope lower bound for $d_X$ on a
   ball around $z$. Aligning the first coordinate axis with $u$ via a Householder linear isometry,
   replacing the first coordinate by $d_X - d_X(z)$, and applying Brouwer's invariance of domain
   produces an explicit regular topological Morse chart at $z$. Consequently, every topological
   critical point of $d_X$ is a differential critical point of $d_X$.

## Main declarations

- `Papers.arxiv_2407_15578.TopologicalMorse.radialSqHomeomorph`: global homeomorphism
  $q \mapsto \|q\| q$ of `EuclideanSpace ℝ (Fin n)` with inverse $p \mapsto (\sqrt{\|p\|})^{-1} p$,
  together with `radialSqHomeomorph_apply`, `radialSqHomeomorph_symm_apply`,
  `radialSqHomeomorph_zero`, `radialSqHomeomorph_symm_zero`, `norm_radialSqHomeomorph`,
  `norm_radialSqHomeomorph_symm`, `quadForm_zero_radialSqHomeomorph`, and
  `quadForm_zero_radialSqHomeomorph_symm`.
- `Papers.arxiv_2407_15578.TopologicalMorse.isNondegTopCriticalPoint_dist_right`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isNondegTopCriticalPoint_infDist_of_mem`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopCriticalPoint_infDist_of_mem`: every $x \in X$
  (for finite $X$) is a non-degenerate topological critical point of $d_X$ of index $0$, hence a
  topological critical point of $d_X$.
- `TopologicalMorse.isTopRegularPoint_infDist_of_notMem_of_notMem_convexHull`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_infDist_of_not_isDiffCriticalPoint`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isDiffCriticalPoint_of_isTopCriticalPoint_infDist`:
  for finite nonempty $X$, every point $z \notin X \cup \mathrm{Conv}(\Pi_X(z))$ (equivalently,
  every differential regular point of $d_X$) is a topological regular point of $d_X$, so every
  topological critical point of $d_X$ is a differential critical point.

## Source correspondence

- `arXiv:2407.15578v1`, Section 1 (Theorem 1.2, lines 139–152) and Section 2 (proof of Theorem 1.2,
  lines 382–390):
  `Papers.arxiv_2407_15578.TopologicalMorse.radialSqHomeomorph`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isNondegTopCriticalPoint_dist_right`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isNondegTopCriticalPoint_infDist_of_mem`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopCriticalPoint_infDist_of_mem`,
  `TopologicalMorse.isTopRegularPoint_infDist_of_notMem_of_notMem_convexHull`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_infDist_of_not_isDiffCriticalPoint`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isDiffCriticalPoint_of_isTopCriticalPoint_infDist`.
-/

public section

open Filter Topology Set Metric
open scoped InnerProductSpace

namespace Papers.arxiv_2407_15578.TopologicalMorse

/-! ### 1. Radial square homeomorphism and index-`0` criticality at points of `X` -/

private lemma norm_inv_sqrt_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E) :
    ‖(Real.sqrt ‖p‖)⁻¹ • p‖ = Real.sqrt ‖p‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have hpos : 0 < Real.sqrt ‖p‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hp)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc
      (Real.sqrt ‖p‖)⁻¹ * ‖p‖ = (Real.sqrt ‖p‖)⁻¹ * (Real.sqrt ‖p‖ * Real.sqrt ‖p‖) := by
        rw [Real.mul_self_sqrt (norm_nonneg p)]
      _ = Real.sqrt ‖p‖ := inv_mul_cancel_left₀ hpos.ne' (Real.sqrt ‖p‖)

private lemma continuous_inv_sqrt_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous fun p : E ↦ (Real.sqrt ‖p‖)⁻¹ • p := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rcases eq_or_ne p₀ 0 with rfl | hp₀
  · rw [ContinuousAt, smul_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun p : E ↦ ‖(Real.sqrt ‖p‖)⁻¹ • p‖) = fun p : E ↦ Real.sqrt ‖p‖ :=
      funext norm_inv_sqrt_norm_smul
    rw [hnorm]
    simpa [Function.comp_def] using (Real.continuous_sqrt.comp continuous_norm).tendsto (0 : E)
  · have hsqrt_ne : Real.sqrt ‖p₀‖ ≠ 0 := (Real.sqrt_pos.mpr (norm_pos_iff.mpr hp₀)).ne'
    exact ((Real.continuous_sqrt.comp continuous_norm).continuousAt.inv₀ hsqrt_ne).smul
      continuousAt_id

/-- Global radial squaring homeomorphism `q ↦ ‖q‖ • q` on `EuclideanSpace ℝ (Fin n)`, with
explicit inverse `p ↦ (Real.sqrt ‖p‖)⁻¹ • p`. -/
noncomputable def radialSqHomeomorph (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun q := ‖q‖ • q
  invFun p := (Real.sqrt ‖p‖)⁻¹ • p
  left_inv q := by
    dsimp only
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · have hnorm_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
      have hsq : ‖‖q‖ • q‖ = ‖q‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hnorm_pos.le, sq]
      rw [hsq, Real.sqrt_sq hnorm_pos.le, smul_smul, inv_mul_cancel₀ hnorm_pos.ne', one_smul]
  right_inv p := by
    dsimp only
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · have hsqrt_ne : Real.sqrt ‖p‖ ≠ 0 := (Real.sqrt_pos.mpr (norm_pos_iff.mpr hp)).ne'
      rw [norm_inv_sqrt_norm_smul, smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul]
  continuous_toFun := continuous_norm.smul continuous_id
  continuous_invFun := continuous_inv_sqrt_norm_smul

@[grind =]
theorem radialSqHomeomorph_apply {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    radialSqHomeomorph n q = ‖q‖ • q := by
  rfl

@[grind =]
theorem radialSqHomeomorph_symm_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    (radialSqHomeomorph n).symm p = (Real.sqrt ‖p‖)⁻¹ • p := by
  rfl

@[simp, grind =]
theorem radialSqHomeomorph_zero (n : ℕ) :
    radialSqHomeomorph n 0 = 0 := by
  simp [radialSqHomeomorph_apply]

@[simp, grind =]
theorem radialSqHomeomorph_symm_zero (n : ℕ) :
    (radialSqHomeomorph n).symm 0 = 0 := by
  simp [radialSqHomeomorph_symm_apply]

@[simp, grind =]
theorem norm_radialSqHomeomorph {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    ‖radialSqHomeomorph n q‖ = ‖q‖ ^ 2 := by
  rw [radialSqHomeomorph_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg q), sq]

@[simp, grind =]
theorem norm_radialSqHomeomorph_symm {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    ‖(radialSqHomeomorph n).symm p‖ = Real.sqrt ‖p‖ :=
  norm_inv_sqrt_norm_smul p

/-- Evaluating `quadForm n 0` on `radialSqHomeomorph n q` yields `‖q‖ ^ 4`. -/
@[grind =]
theorem quadForm_zero_radialSqHomeomorph {n : ℕ} (q : EuclideanSpace ℝ (Fin n)) :
    quadForm n 0 (radialSqHomeomorph n q) = ‖q‖ ^ 4 := by
  rw [quadForm_zero_index, norm_radialSqHomeomorph]
  ring

/-- Evaluating `quadForm n 0` on `(radialSqHomeomorph n).symm p` yields `‖p‖`. -/
@[grind =]
theorem quadForm_zero_radialSqHomeomorph_symm {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    quadForm n 0 ((radialSqHomeomorph n).symm p) = ‖p‖ := by
  rw [quadForm_zero_index, norm_radialSqHomeomorph_symm, Real.sq_sqrt (norm_nonneg p)]

/-- For any point `x ∈ ℝ^n`, `x` is a non-degenerate topological critical point of index `0` of
the singleton distance function `p ↦ dist p x`. -/
theorem isNondegTopCriticalPoint_dist_right {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    IsNondegTopCriticalPoint (fun p ↦ dist p x) 0 x := by
  have h0 : IsNondegTopCriticalPoint (fun p : EuclideanSpace ℝ (Fin n) ↦ ‖p‖) 0 0 := by
    let ψ : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n))) ≃ₜ
        ↥(Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
      (Homeomorph.Set.univ _).trans ((radialSqHomeomorph n).symm.trans (Homeomorph.Set.univ _).symm)
    refine isNondegTopCriticalPoint_of_inv_homeomorph (Nat.zero_le n) isOpen_univ (mem_univ 0)
      isOpen_univ ψ (by simp [ψ]) fun p ↦ ?_
    change quadForm n 0 ((radialSqHomeomorph n).symm p.1) = ‖p.1‖ - ‖(0 : EuclideanSpace ℝ (Fin n))‖
    rw [quadForm_zero_radialSqHomeomorph_symm, norm_zero, sub_zero]
  have hfun : (fun p : EuclideanSpace ℝ (Fin n) ↦ dist (x + p) x) = fun p ↦ ‖p‖ := by
    ext p
    rw [dist_eq_norm, add_sub_cancel_left]
  have hx : IsNondegTopCriticalPoint (fun p ↦ dist (x + p) x) 0 0 := hfun ▸ h0
  simpa using (isNondegTopCriticalPoint_comp_add_right_iff (f := fun p ↦ dist p x) x 0).mp hx

/-- For a finite subset `X ⊆ ℝ^n`, every point `x ∈ X` is a non-degenerate topological critical
point of `p ↦ Metric.infDist p X` of index `0`. -/
theorem isNondegTopCriticalPoint_infDist_of_mem {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hX : X.Finite) (hx : x ∈ X) :
    IsNondegTopCriticalPoint (fun p ↦ Metric.infDist p X) 0 x :=
  (IsNondegTopCriticalPoint.congr_nhds (eventuallyEq_infDist_singleton_of_mem hX hx)).mpr
    (isNondegTopCriticalPoint_dist_right x)

/-- For a finite subset `X ⊆ ℝ^n`, every point `x ∈ X` is a topological critical point of
`p ↦ Metric.infDist p X`. -/
theorem isTopCriticalPoint_infDist_of_mem {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hX : X.Finite) (hx : x ∈ X) :
    IsTopCriticalPoint (fun p ↦ Metric.infDist p X) x :=
  (isNondegTopCriticalPoint_infDist_of_mem hX hx).isTopCriticalPoint

/-! ### 2. Topological regularity at differential regular points -/

private lemma householder_involution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : E} (hw : w ≠ 0) (q : E) :
    let u := q - (2 * ⟪w, q⟫_ℝ / ‖w‖ ^ 2) • w
    u - (2 * ⟪w, u⟫_ℝ / ‖w‖ ^ 2) • w = q := by
  intro u
  have hw_sq_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hinner : ⟪w, u⟫_ℝ = -⟪w, q⟫_ℝ := by
    dsimp only [u]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hw_sq_ne]
    ring
  rw [hinner]
  dsimp only [u]
  have hcoeff : 2 * -⟪w, q⟫_ℝ / ‖w‖ ^ 2 = -(2 * ⟪w, q⟫_ℝ / ‖w‖ ^ 2) := by ring
  rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

private noncomputable def householderLinearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : E} (hw : w ≠ 0) : E ≃ₗᵢ[ℝ] E where
  toFun q := q - (2 * ⟪w, q⟫_ℝ / ‖w‖ ^ 2) • w
  map_add' q₁ q₂ := by
    rw [inner_add_right, show 2 * (⟪w, q₁⟫_ℝ + ⟪w, q₂⟫_ℝ) / ‖w‖ ^ 2 =
      2 * ⟪w, q₁⟫_ℝ / ‖w‖ ^ 2 + 2 * ⟪w, q₂⟫_ℝ / ‖w‖ ^ 2 by ring, add_smul]
    abel
  map_smul' c q := by
    simp only [RingHom.id_apply]
    rw [real_inner_smul_right, show 2 * (c * ⟪w, q⟫_ℝ) / ‖w‖ ^ 2 =
      c * (2 * ⟪w, q⟫_ℝ / ‖w‖ ^ 2) by ring, mul_smul, smul_sub]
  invFun q := q - (2 * ⟪w, q⟫_ℝ / ‖w‖ ^ 2) • w
  left_inv q := householder_involution hw q
  right_inv q := householder_involution hw q
  norm_map' q := by
    have hw_sq_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖q - (2 * ⟪w, q⟫_ℝ / ‖w‖ ^ 2) • w‖ ^ 2 = ‖q‖ ^ 2
    set t : ℝ := 2 * ⟪w, q⟫_ℝ / ‖w‖ ^ 2
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm w q, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have hcancel : -2 * (t * ⟪w, q⟫_ℝ) + t ^ 2 * ‖w‖ ^ 2 = 0 := by
      dsimp only [t]
      field_simp [hw_sq_ne]
      ring
    linarith

private lemma exists_linearIsometryEquiv_map_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v₁ v₂ : E} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    ∃ L : E ≃ₗᵢ[ℝ] E, L v₁ = v₂ := by
  classical
  by_cases hEq : v₂ = v₁
  · exact ⟨LinearIsometryEquiv.refl ℝ E, hEq.symm⟩
  · have hw : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr hEq
    refine ⟨householderLinearIsometryEquiv hw, ?_⟩
    set w : E := v₂ - v₁
    have hw_sq_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    change v₁ - (2 * ⟪w, v₁⟫_ℝ / ‖w‖ ^ 2) • w = v₂
    have hw_sq : ‖w‖ ^ 2 = 2 - 2 * ⟪v₂, v₁⟫_ℝ := by
      dsimp only [w]
      rw [norm_sub_sq_real, hv₂, hv₁]
      ring
    have hinner : 2 * ⟪w, v₁⟫_ℝ = -‖w‖ ^ 2 := by
      dsimp only [w]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hv₁, hw_sq]
      ring
    rw [hinner, neg_div, div_self hw_sq_ne, neg_smul, one_smul, sub_neg_eq_add]
    dsimp only [w]
    abel

private lemma exists_unit_vec_and_ball_slope_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} {z : E}
    (hX : X.Finite) (hne : X.Nonempty) (hz_notMem : z ∉ X)
    (hz_notConv : z ∉ convexHull ℝ (nearestPoints X z)) :
    ∃ (u : E) (r c : ℝ), ‖u‖ = 1 ∧ 0 < r ∧ 0 < c ∧
      (∀ p ∈ ball z r, p ∉ X) ∧
      (∀ p ∈ ball z r, ∀ x ∈ nearestPoints X p, c ≤ ⟪‖p - x‖⁻¹ • (p - x), u⟫_ℝ) := by
  let s : E := convNearestProj X z
  have hs_mem : s ∈ convexHull ℝ (nearestPoints X z) := convNearestProj_mem_convexHull hX hne z
  have hzs_ne : z - s ≠ 0 := sub_ne_zero.mpr fun hEq ↦ hz_notConv (hEq ▸ hs_mem)
  let δ : ℝ := ‖z - s‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr hzs_ne
  let u : E := δ⁻¹ • (z - s)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le), inv_mul_cancel₀ hδ_pos.ne']
  have hu_z : ∀ x ∈ nearestPoints X z, δ ≤ ⟪u, z - x⟫_ℝ := by
    intro x hx
    have hx_conv : x ∈ convexHull ℝ (nearestPoints X z) :=
      subset_convexHull ℝ (nearestPoints X z) hx
    have hle : ⟪z - s, x - s⟫_ℝ ≤ 0 := inner_sub_convNearestProj_le_zero hX hne z x hx_conv
    have hzs_inner : δ ^ 2 ≤ ⟪z - s, z - x⟫_ℝ := by
      rw [show z - x = (z - s) - (x - s) by abel, inner_sub_right, real_inner_self_eq_norm_sq]
      linarith
    calc
      δ = δ⁻¹ * δ ^ 2 := by field_simp [hδ_pos.ne']
      _ ≤ δ⁻¹ * ⟪z - s, z - x⟫_ℝ :=
        mul_le_mul_of_nonneg_left hzs_inner (inv_nonneg.mpr hδ_pos.le)
      _ = ⟪u, z - x⟫_ℝ := by rw [real_inner_smul_left]
  let R : ℝ := Metric.infDist z X
  have hR_pos : 0 < R := (hX.isClosed.notMem_iff_infDist_pos hne).mp hz_notMem
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
    Metric.mem_nhds_iff.mp (eventually_nearestPoints_subset hX hne z)
  let r : ℝ := min r₁ (min (R / 2) (δ / 2))
  have hr_pos : 0 < r := lt_min hr₁_pos (lt_min (half_pos hR_pos) (half_pos hδ_pos))
  have hr_le_r₁ : r ≤ r₁ := min_le_left _ _
  have hr_le_R : r ≤ R / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_δ : r ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hp_notMem : ∀ p ∈ ball z r, p ∉ X := by
    intro p hp hpX
    have hdist_lt : dist z p < r := by rw [dist_comm]; exact mem_ball.mp hp
    linarith [Metric.infDist_le_dist_of_mem (x := z) hpX]
  refine ⟨u, r, δ / (4 * R), hu_norm, hr_pos, by positivity, hp_notMem, fun p hp x hx ↦ ?_⟩
  have hxz : x ∈ nearestPoints X z := hr₁_sub (ball_subset_ball hr_le_r₁ hp) hx
  have hzx_norm : ‖z - x‖ = R := by
    rw [← dist_eq_norm]
    exact (mem_nearestPoints_iff.mp hxz).2
  have hpz_norm : ‖p - z‖ < r := by
    rw [← dist_eq_norm]
    exact mem_ball.mp hp
  have hpz_inner : -(δ / 2) ≤ ⟪u, p - z⟫_ℝ := by
    have habs : |⟪u, p - z⟫_ℝ| ≤ ‖p - z‖ := by
      simpa [hu_norm] using abs_real_inner_le_norm u (p - z)
    linarith [neg_le_of_abs_le habs]
  have hpx_inner : δ / 2 ≤ ⟪p - x, u⟫_ℝ := by
    rw [real_inner_comm, show p - x = (p - z) + (z - x) by abel, inner_add_right]
    linarith [hu_z x hxz]
  have hpx_pos : 0 < ‖p - x‖ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq ↦ hp_notMem p hp ?_)
    exact hEq ▸ (mem_nearestPoints_iff.mp hx).1
  have hpx_le : ‖p - x‖ ≤ 2 * R := by
    have htri : ‖p - x‖ ≤ ‖p - z‖ + ‖z - x‖ := by simpa using norm_add_le (p - z) (z - x)
    linarith
  rw [real_inner_smul_left]
  refine (le_inv_mul_iff₀ hpx_pos).mpr ?_
  calc
    ‖p - x‖ * (δ / (4 * R)) ≤ (2 * R) * (δ / (4 * R)) :=
      mul_le_mul_of_nonneg_right hpx_le (by positivity)
    _ = δ / 2 := by field_simp [hR_pos.ne']; ring
    _ ≤ ⟪p - x, u⟫_ℝ := hpx_inner

/-- For a finite nonempty subset `X ⊆ ℝ^n`, every point `z ∉ X` satisfying
`z ∉ convexHull ℝ (nearestPoints X z)` is a topological regular point of
`p ↦ Metric.infDist p X`. -/
theorem isTopRegularPoint_infDist_of_notMem_of_notMem_convexHull {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hX : X.Finite) (hne : X.Nonempty)
    (hz_notMem : z ∉ X) (hz_notConv : z ∉ convexHull ℝ (nearestPoints X z)) :
    IsTopRegularPoint (fun p ↦ Metric.infDist p X) z := by
  have hn : 0 < n := by
    obtain ⟨x₀, hx₀⟩ := hne
    refine Nat.pos_of_ne_zero fun hn0 ↦ hz_notMem ?_
    have hzx : z = x₀ := by
      ext i
      exact Fin.elim0 (hn0 ▸ i)
    exact hzx ▸ hx₀
  obtain ⟨u, r, c, hu_norm, hr_pos, hc_pos, hp_notMem, hp_slope⟩ :=
    exists_unit_vec_and_ball_slope_bound hX hne hz_notMem hz_notConv
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_i₀ : e₀ i₀ = 1 := by simp [e₀]
  obtain ⟨L, hLe₀⟩ := exists_linearIsometryEquiv_map_unit he₀_norm hu_norm
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ Metric.infDist (z + L q) X
  have hg_cont : Continuous g :=
    (Metric.continuous_infDist_pt X).comp (continuous_const.add L.continuous)
  let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ q + ((g q - g 0) - q i₀) • e₀
  have hΨ_cont : Continuous Ψ :=
    continuous_id.add
      (((hg_cont.sub continuous_const).sub
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i₀)).smul continuous_const)
  have hΨ_zero : Ψ 0 = 0 := by simp [Ψ]
  have hΨ_coord : ∀ q : EuclideanSpace ℝ (Fin n), (Ψ q) i₀ = g q - g 0 := by
    intro q
    simp only [Ψ, PiLp.add_apply, PiLp.smul_apply, he₀_i₀, smul_eq_mul, mul_one]
    ring
  have hg_strict : ∀ {q₁ q₂ : EuclideanSpace ℝ (Fin n)} {t : ℝ},
      q₁ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r →
      q₂ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r →
      0 < t → q₂ - q₁ = t • e₀ → g q₁ < g q₂ := by
    intro q₁ q₂ t hq₁ hq₂ ht hdiff
    let p₁ : EuclideanSpace ℝ (Fin n) := z + L q₁
    let p₂ : EuclideanSpace ℝ (Fin n) := z + L q₂
    have hp₁ : p₁ ∈ ball z r := by
      dsimp only [p₁]
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, L.norm_map, ← dist_zero_right]
      exact mem_ball.mp hq₁
    have hp₂ : p₂ ∈ ball z r := by
      dsimp only [p₂]
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, L.norm_map, ← dist_zero_right]
      exact mem_ball.mp hq₂
    have hseg_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • p₁ + s • p₂ ∈ ball z r := fun s hs ↦
      (convex_ball z r) hp₁ hp₂ (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hseg_notMem : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • p₁ + s • p₂ ∉ X := fun s hs ↦
      hp_notMem _ (hseg_ball s hs)
    obtain ⟨t₀, ht₀_mem, x, hx, -, hle⟩ :=
      exists_mem_segment_nearestPoints_inner_le_infDist_sub hX.isCompact hne hseg_notMem
    let p : EuclideanSpace ℝ (Fin n) := (1 - t₀) • p₁ + t₀ • p₂
    have hp_ball : p ∈ ball z r := hseg_ball t₀ (Set.Ioc_subset_Icc_self ht₀_mem)
    have hp₂₁ : p₂ - p₁ = t • u := by
      calc
        p₂ - p₁ = L q₂ - L q₁ := by dsimp [p₁, p₂]; abel
        _ = L (q₂ - q₁) := (map_sub L q₂ q₁).symm
        _ = L (t • e₀) := by rw [hdiff]
        _ = t • L e₀ := map_smul L t e₀
        _ = t • u := by rw [hLe₀]
    have hpos_inner : 0 < ⟪‖p - x‖⁻¹ • (p - x), p₂ - p₁⟫_ℝ := by
      rw [hp₂₁, real_inner_smul_right]
      nlinarith [hp_slope p hp_ball x hx]
    change Metric.infDist p₁ X < Metric.infDist p₂ X
    linarith
  have hΨ_inj : Set.InjOn Ψ (ball (0 : EuclideanSpace ℝ (Fin n)) r) := by
    intro q₁ hq₁ q₂ hq₂ hEq
    by_contra hne_q
    have hg_eq : g q₁ = g q₂ := by
      have hc := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i₀) hEq
      rw [hΨ_coord, hΨ_coord] at hc
      linarith
    have hdiff : q₂ - q₁ = (q₂ i₀ - q₁ i₀) • e₀ := by
      have hEq' : q₁ + ((g q₁ - g 0) - q₁ i₀) • e₀ = q₂ + ((g q₁ - g 0) - q₂ i₀) • e₀ := by
        simpa only [Ψ, hg_eq] using hEq
      calc
        q₂ - q₁ = ((g q₁ - g 0) - q₁ i₀) • e₀ - ((g q₁ - g 0) - q₂ i₀) • e₀ := by
          rw [sub_eq_sub_iff_add_eq_add]
          simpa only [add_comm] using hEq'.symm
        _ = (((g q₁ - g 0) - q₁ i₀) - ((g q₁ - g 0) - q₂ i₀)) • e₀ := (sub_smul _ _ e₀).symm
        _ = (q₂ i₀ - q₁ i₀) • e₀ := by congr 1; ring
    have ht_ne : q₂ i₀ - q₁ i₀ ≠ 0 := by
      intro ht0
      rw [ht0, zero_smul, sub_eq_zero] at hdiff
      exact hne_q hdiff.symm
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · have hdiff' : q₁ - q₂ = (q₁ i₀ - q₂ i₀) • e₀ := by
        rw [← neg_sub, hdiff, ← neg_smul, neg_sub]
      exact (hg_strict hq₂ hq₁ (sub_pos.mpr (sub_neg.mp ht_neg)) hdiff').ne hg_eq.symm
    · exact (hg_strict hq₁ hq₂ ht_pos hdiff).ne hg_eq
  let W : Set (EuclideanSpace ℝ (Fin n)) := ball 0 r
  have h0W : (0 : EuclideanSpace ℝ (Fin n)) ∈ W := mem_ball_self hr_pos
  have hV_open : IsOpen (Ψ '' W) :=
    isOpen_image_of_continuousOn_injOn isOpen_ball hΨ_cont.continuousOn hΨ_inj
  let ψ : ↥W ≃ₜ ↥(Ψ '' W) :=
    homeomorphImageOfContinuousOnInjOn isOpen_ball hΨ_cont.continuousOn hΨ_inj
  have hg_reg : IsTopRegularPoint g 0 :=
    isTopRegularPoint_of_inv_homeomorph hn isOpen_ball h0W hV_open ψ
      (by simp [ψ, hΨ_zero])
      (fun q ↦ by
        rw [coe_homeomorphImageOfContinuousOnInjOn_apply]
        exact hΨ_coord q.1)
  have hadd_reg : IsTopRegularPoint (fun p ↦ Metric.infDist (z + p) X) 0 := by
    simpa using
      (isTopRegularPoint_comp_linearIsometryEquiv_iff
        (f := fun p ↦ Metric.infDist (z + p) X) L 0).mp hg_reg
  simpa using
    (isTopRegularPoint_comp_add_right_iff (f := fun p ↦ Metric.infDist p X) z 0).mp hadd_reg

/-- For a finite nonempty subset `X ⊆ ℝ^n`, every differential regular point `z` of
`p ↦ Metric.infDist p X` (i.e. `¬ IsDiffCriticalPoint X z`) is a topological regular point of
`p ↦ Metric.infDist p X`. -/
theorem isTopRegularPoint_infDist_of_not_isDiffCriticalPoint {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hX : X.Finite) (hne : X.Nonempty) (hz : ¬ IsDiffCriticalPoint X z) :
    IsTopRegularPoint (fun p ↦ Metric.infDist p X) z := by
  rw [isDiffCriticalPoint_iff hX hne, not_or] at hz
  exact isTopRegularPoint_infDist_of_notMem_of_notMem_convexHull hX hne hz.1 hz.2

/-- For a finite nonempty subset `X ⊆ ℝ^n`, every topological critical point of
`p ↦ Metric.infDist p X` is a differential critical point of `X`. -/
theorem isDiffCriticalPoint_of_isTopCriticalPoint_infDist {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hX : X.Finite) (hne : X.Nonempty)
    (hz : IsTopCriticalPoint (fun p ↦ Metric.infDist p X) z) :
    IsDiffCriticalPoint X z := by
  by_contra hnot
  exact (isTopCriticalPoint_iff.mp hz)
    (isTopRegularPoint_infDist_of_not_isDiffCriticalPoint hX hne hnot)

end Papers.arxiv_2407_15578.TopologicalMorse
