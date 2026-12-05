module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Lassak, "Spherical quadrilateral with
   three right angles and its application for diameter of extreme points of a convex body",
   arXiv:2412.12388, https://arxiv.org/abs/2412.12388. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12388.Lunes

/-!
# Orthogonal Projection and Distance Bounds on Thick Lunes (`arXiv:2412.12388` Section 2)

Formalization of the second half of Section 2 of Marek Lassak (`arXiv:2412.12388`): existence and
uniqueness of the two points at distance $\varphi(\delta)$ from a semicircle center, geometric
uniqueness of the orthogonal projection $t'$ onto the opposite bounding semicircle, the
equilateral-triangle and orthogonal-projection distance bounds in lunes of thickness
$\delta \in (\pi / 2, \pi)$, the inequality $\delta \ge 2\varphi(\delta)$, and the endpoint
counterexample for the strict proof step in Part III.

## Main declarations

- `Papers.arxiv_2412_12388.luneOrthProj`,
  `Papers.arxiv_2412_12388.luneOrthProj_unique_of_semicircleH`: orthogonal great-circle
  projection $t' \in H/G$ of $t \in G/H$ and its geometric uniqueness.
- `Papers.arxiv_2412_12388.exists_points_dist_phi_on_semicircleG`: existence and uniqueness of
  the two points $r, s \in G/H$ at distance $\varphi(\delta)$ from $g$.
- `Papers.arxiv_2412_12388.lune_prop_parts_I_II_and_claim`,
  `Papers.arxiv_2412_12388.lune_prop_part_III`,
  `Papers.arxiv_2412_12388.lune_prop_part_III_arc`,
  `Papers.arxiv_2412_12388.two_mul_phi_le_self`: distance and equilateral-triangle properties on
  thick lunes and $2\varphi(\delta) \le \delta$.
- `Papers.arxiv_2412_12388.lune_prop_part_III_strict_gt_counterexample`: counterexample to the
  strict intermediate inequality $|tl| > |th|$ at the endpoint $l = h \in ht'$.

## Source correspondence

- `SphericalQuadrilateralJUNE25h++.TEX`, Section 2 (Proposition Parts I–III, lines 157–197; Claim,
  lines 206–207), `arXiv:2412.12388` (dated `2025-06-26`).
-/

public section

namespace Papers.arxiv_2412_12388

open Real Set
open scoped RealInnerProductSpace

private lemma sphericalDist_le_iff_cos_le {p q : S2} {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    Metric.sphericalDist p q ≤ r ↔ Real.cos r ≤ ⟪(p : E3), (q : E3)⟫ := by
  rw [← Metric.cos_sphericalDist p q]
  exact ⟨fun h ↦ Real.cos_le_cos_of_nonneg_of_le_pi (Metric.sphericalDist_nonneg p q) hrpi h,
    fun h ↦ (Real.strictAntiOn_cos.le_iff_ge ⟨hr0, hrpi⟩
      ⟨Metric.sphericalDist_nonneg p q, Metric.sphericalDist_le_pi p q⟩).mp h⟩

private lemma le_sphericalDist_iff_le_cos {p q : S2} {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    r ≤ Metric.sphericalDist p q ↔ ⟪(p : E3), (q : E3)⟫ ≤ Real.cos r := by
  rw [← Metric.cos_sphericalDist p q]
  exact ⟨fun h ↦ Real.cos_le_cos_of_nonneg_of_le_pi hr0 (Metric.sphericalDist_le_pi p q) h,
    fun h ↦ (Real.strictAntiOn_cos.le_iff_ge ⟨Metric.sphericalDist_nonneg p q,
      Metric.sphericalDist_le_pi p q⟩ ⟨hr0, hrpi⟩).mp h⟩

/-! ### Orthogonal Projection, Semicircle Points at Distance $\varphi(\delta)$, and Bounds -/

section PropositionAndClaim

/-- Orthogonal projection of a point $t \in G/H$ onto the opposite bounding semicircle $H/G$
along the great circle through $t$ orthogonal to $H/G$. When $\Delta(L) \in (\pi/2, \pi)$ and
$|gt| < \pi / 2$, the orthogonal great circle meets $H/G$ at a unique point $t' \in H/G$. -/
noncomputable def luneOrthProj (L : SphericalLune) (t : S2) : S2 :=
  let v : E3 := -(t : E3) + ⟪(t : E3), (L.centerH : E3)⟫ • (L.centerH : E3)
  if hv : v = 0 then L.centerH_arc
  else ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr <| by
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']⟩

/-- Definitional unfolding of `luneOrthProj`. -/
theorem luneOrthProj_def (L : SphericalLune) (t : S2) :
    luneOrthProj L t =
      let v : E3 := -(t : E3) + ⟪(t : E3), (L.centerH : E3)⟫ • (L.centerH : E3)
      if hv : v = 0 then L.centerH_arc
      else ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr <| by
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']⟩ := (rfl)

/-- Geometric characterization of `luneOrthProj L t`: for any $t \in G/H$ with $|gt| < \pi / 2$ in
a lune $L$ of thickness $\Delta(L) \in (\pi / 2, \pi)$, there exists a great circle through $t$
orthogonal to $H/G$, and `luneOrthProj L t` is the unique point of $H/G$ lying on any great circle
through $t$ orthogonal to $H/G$. -/
theorem luneOrthProj_unique_of_semicircleH
    (L : SphericalLune) (hδ0 : Real.pi / 2 < L.thickness)
    {t : S2} (htG : t ∈ L.semicircleG)
    (ht_dist : Metric.sphericalDist L.centerG_arc t < Real.pi / 2) :
    (∃ n : S2, t ∈ TauCeti.sphereEquator (n : E3) ∧
      ⟪(n : E3), (L.centerH : E3)⟫ = 0 ∧
      luneOrthProj L t ∈ L.semicircleH ∩ TauCeti.sphereEquator (n : E3)) ∧
    ∀ (n q : S2), t ∈ TauCeti.sphereEquator (n : E3) →
      ⟪(n : E3), (L.centerH : E3)⟫ = 0 →
      q ∈ L.semicircleH ∩ TauCeti.sphereEquator (n : E3) →
      q = luneOrthProj L t := by
  set g := L.centerG_arc
  set cG := L.centerG
  set cH := L.centerH
  obtain ⟨t', ht'_def⟩ : ∃ t' : S2, t' = luneOrthProj L t := ⟨luneOrthProj L t, rfl⟩
  rw [← ht'_def]
  have hgt_pos : 0 < ⟪(g : E3), (t : E3)⟫ :=
    (Metric.sphericalDist_lt_pi_div_two_iff g t).mp ht_dist
  obtain ⟨e, _, heH, he_g, _, hsemG, _⟩ := exists_lune_corner_vector L
  obtain ⟨αt, _, ht_eq⟩ := (hsemG t).mp htG
  obtain ⟨_, hgH_pos, _, _, _⟩ := lune_basis_cos_delta L
  have hge : ⟪(g : E3), (e : E3)⟫ = 0 := by rw [real_inner_comm]; exact he_g
  have hcos_αt : Real.cos αt = ⟪(g : E3), (t : E3)⟫ := by
    rw [ht_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere g, one_pow, hge]
    ring
  have h_t_cH_pos : 0 < ⟪(t : E3), (cH : E3)⟫ := by
    have h1 : ⟪(t : E3), (cH : E3)⟫ = Real.cos αt * ⟪(g : E3), (cH : E3)⟫ := by
      rw [ht_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, heH, mul_zero,
        add_zero]
    rw [h1, hcos_αt]
    exact mul_pos hgt_pos hgH_pos
  have hcHcG_pos : 0 < ⟪(cH : E3), (cG : E3)⟫ := by
    have hcos_neg : Real.cos L.thickness < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hδ0 (by linarith [L.thickness_lt_pi])
    have hcos_eq : Real.cos L.thickness = -⟪(cG : E3), (cH : E3)⟫ := by
      rw [SphericalLune.thickness_def, Real.cos_pi_sub, Metric.cos_sphericalDist]
    rw [real_inner_comm]
    linarith
  set v : E3 := -(t : E3) + ⟪(t : E3), (cH : E3)⟫ • (cH : E3)
  have hv_cG_pos : 0 < ⟪v, (cG : E3)⟫ := by
    have htG_zero : ⟪(t : E3), (cG : E3)⟫ = 0 := (SphericalLune.mem_semicircleG_iff.mp htG).1
    have h1 : ⟪v, (cG : E3)⟫ = ⟪(t : E3), (cH : E3)⟫ * ⟪(cH : E3), (cG : E3)⟫ := by
      dsimp only [v]
      rw [inner_add_left, inner_neg_left, real_inner_smul_left, htG_zero, neg_zero, zero_add]
    rw [h1]
    exact mul_pos h_t_cH_pos hcHcG_pos
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_left] at hv_cG_pos; exact lt_irrefl 0 hv_cG_pos
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have ht'_eq : (t' : E3) = ‖v‖⁻¹ • v := by
    rw [ht'_def, luneOrthProj_def]; dsimp only; rw [dite_eq_right hv_ne]
  have hv_cH : ⟪v, (cH : E3)⟫ = 0 := by
    dsimp only [v]
    have hcH1 : ⟪(cH : E3), (cH : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere cH, one_pow]
    rw [inner_add_left, inner_neg_left, real_inner_smul_left, hcH1]; ring
  have ht'_cH : ⟪(t' : E3), (cH : E3)⟫ = 0 := by
    rw [ht'_eq, real_inner_smul_left, hv_cH, mul_zero]
  have ht'_cG_pos : 0 < ⟪(cG : E3), (t' : E3)⟫ := by
    rw [real_inner_comm, ht'_eq, real_inner_smul_left]
    exact mul_pos (inv_pos.mpr hv_pos) hv_cG_pos
  have ht'H : t' ∈ L.semicircleH :=
    SphericalLune.mem_semicircleH_iff.mpr ⟨ht'_cH, ht'_cG_pos.le⟩
  refine ⟨?_, ?_⟩
  · set w : E3 := t.1.cross cH.1
    have hw_cross : w.cross cH.1 = v := by
      dsimp only [w, v]
      have hcH1 : ⟪cH.1, cH.1⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere cH, one_pow]
      rw [EuclideanSpace.cross_cross_left, hcH1]; module
    have hw_ne : w ≠ 0 := fun h0 ↦ hv_ne <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      have hsq := EuclideanSpace.norm_sq_cross w cH.1
      rw [hw_cross, h0, norm_zero, inner_zero_left] at hsq
      linarith
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let n : S2 := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']⟩
    have ht_n : ⟪(t : E3), (n : E3)⟫ = 0 := by
      change ⟪t.1, ‖w‖⁻¹ • (t.1.cross cH.1)⟫ = 0
      rw [real_inner_smul_right, EuclideanSpace.inner_self_cross, mul_zero]
    have hcH_n : ⟪(cH : E3), (n : E3)⟫ = 0 := by
      change ⟪cH.1, ‖w‖⁻¹ • (t.1.cross cH.1)⟫ = 0
      rw [real_inner_smul_right, EuclideanSpace.inner_cross_self, mul_zero]
    refine ⟨n, TauCeti.mem_sphereEquator.mpr ht_n,
      by rw [real_inner_comm]; exact hcH_n, ht'H, ?_⟩
    rw [TauCeti.mem_sphereEquator, ht'_eq, real_inner_smul_left]
    dsimp only [v]
    rw [inner_add_left, inner_neg_left, real_inner_smul_left, ht_n, hcH_n]
    ring
  · intro n q ht_eq_n hn_cH ⟨hqH, hq_eq_n⟩
    rw [TauCeti.mem_sphereEquator] at ht_eq_n hq_eq_n
    obtain ⟨hq_cH, hq_cG_nn⟩ := SphericalLune.mem_semicircleH_iff.mp hqH
    have ht'_n : ⟪(t' : E3), (n : E3)⟫ = 0 := by
      have hcH_n : ⟪(cH : E3), (n : E3)⟫ = 0 := by rw [real_inner_comm]; exact hn_cH
      rw [ht'_eq, real_inner_smul_left]
      dsimp only [v]
      rw [inner_add_left, inner_neg_left, real_inner_smul_left, ht_eq_n, hcH_n]
      ring
    have hcH_n : ⟪(cH : E3), (n : E3)⟫ = 0 := by rw [real_inner_comm]; exact hn_cH
    obtain ⟨u_perp, hu_perp⟩ : ∃ u_perp : S2, (u_perp : E3) = cH.1.cross n.1 :=
      ⟨⟨cH.1.cross n.1, mem_sphere_zero_iff_norm.mpr <| by
        have hsq := EuclideanSpace.norm_sq_cross cH.1 n.1
        rw [norm_eq_of_mem_sphere cH, norm_eq_of_mem_sphere n, hcH_n] at hsq
        have hsq1 : ‖cH.1.cross n.1‖ ^ 2 = 1 ^ 2 := by linarith
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq1⟩, rfl⟩
    have hcH_u : ⟪(cH : E3), (u_perp : E3)⟫ = 0 := by
      rw [hu_perp]; exact EuclideanSpace.inner_self_cross cH.1 n.1
    have hn_u : ⟪(n : E3), (u_perp : E3)⟫ = 0 := by
      rw [hu_perp]; exact EuclideanSpace.inner_cross_self cH.1 n.1
    have hq_dec := orthonormal_decomp_E3 hcH_n hcH_u hn_u (q : E3)
    rw [hq_cH, hq_eq_n, zero_smul, zero_smul, zero_add, zero_add] at hq_dec
    have ht'_dec := orthonormal_decomp_E3 hcH_n hcH_u hn_u (t' : E3)
    rw [ht'_cH, ht'_n, zero_smul, zero_smul, zero_add, zero_add] at ht'_dec
    have hq_sq : ⟪(q : E3), (u_perp : E3)⟫ ^ 2 = 1 := by
      have h1 : ‖(q : E3)‖ = 1 := norm_eq_of_mem_sphere q
      rw [hq_dec, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere u_perp, mul_one] at h1
      rw [← sq_abs, h1, one_pow]
    have ht'_sq : ⟪(t' : E3), (u_perp : E3)⟫ ^ 2 = 1 := by
      have h1 : ‖(t' : E3)‖ = 1 := norm_eq_of_mem_sphere t'
      rw [ht'_dec, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere u_perp, mul_one] at h1
      rw [← sq_abs, h1, one_pow]
    have hcoeff_eq : ⟪(q : E3), (u_perp : E3)⟫ ^ 2 = ⟪(t' : E3), (u_perp : E3)⟫ ^ 2 :=
      hq_sq.trans ht'_sq.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcoeff_eq with heq | hneg
    · exact Subtype.ext (by rw [hq_dec, ht'_dec, heq])
    · exfalso
      have hq_neg : (q : E3) = -(t' : E3) := by rw [hq_dec, ht'_dec, hneg, neg_smul]
      rw [hq_neg, inner_neg_right] at hq_cG_nn
      linarith

/-- On the bounding semicircle $G/H$ of any spherical lune $L$ of thickness
$\delta \in (\pi / 2, \pi)$, there exist two distinct points $r, s \in G/H$ at geodesic distance
$\varphi(\delta)$ from the semicircle center $g$, and these are the only points of $G/H$ at
distance $\varphi(\delta)$ from $g$. -/
theorem exists_points_dist_phi_on_semicircleG
    (L : SphericalLune) (hδ0 : Real.pi / 2 < L.thickness) :
    ∃ r s : S2, r ∈ L.semicircleG ∧ s ∈ L.semicircleG ∧ r ≠ s ∧
      Metric.sphericalDist L.centerG_arc r = phi L.thickness ∧
      Metric.sphericalDist L.centerG_arc s = phi L.thickness ∧
      ∀ x ∈ L.semicircleG,
        Metric.sphericalDist L.centerG_arc x = phi L.thickness ↔ x = r ∨ x = s := by
  have hδpi : L.thickness < Real.pi := L.thickness_lt_pi
  set δ := L.thickness
  set g := L.centerG_arc
  have hφ_mem := phi_mem_Ioo hδ0 hδpi
  have hsin_pos := sin_phi_pos hδ0 hδpi
  obtain ⟨e, _, _, he_g, _, hsemG, _⟩ := exists_lune_corner_vector L
  have hg1 : ⟪(g : E3), (g : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere g, one_pow]
  have he1 : ⟪(e : E3), (e : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e, one_pow]
  have heg : ⟪(e : E3), (g : E3)⟫ = 0 := he_g
  have hge : ⟪(g : E3), (e : E3)⟫ = 0 := by rw [real_inner_comm]; exact he_g
  have hunit : ∀ α : ℝ, ‖Real.cos α • (g : E3) + Real.sin α • (e : E3)‖ = 1 := fun α ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hg1, he1, heg, hge]
    linarith [Real.sin_sq_add_cos_sq α]
  let r : S2 := ⟨Real.cos (phi δ) • (g : E3) + Real.sin (phi δ) • (e : E3),
    mem_sphere_zero_iff_norm.mpr (hunit (phi δ))⟩
  let s : S2 := ⟨Real.cos (-phi δ) • (g : E3) + Real.sin (-phi δ) • (e : E3),
    mem_sphere_zero_iff_norm.mpr (hunit (-phi δ))⟩
  have hrG : r ∈ L.semicircleG := (hsemG r).mpr
    ⟨phi δ, ⟨by linarith [hφ_mem.1, Real.pi_pos], by linarith [hφ_mem.2, Real.pi_pos]⟩, rfl⟩
  have hsG : s ∈ L.semicircleG := (hsemG s).mpr
    ⟨-phi δ, ⟨by linarith [hφ_mem.2, Real.pi_pos], by linarith [hφ_mem.1, Real.pi_pos]⟩, rfl⟩
  have hrs : r ≠ s := fun h ↦ by
    have h1 := congrArg (fun x : S2 ↦ ⟪(x : E3), (e : E3)⟫) h
    change ⟪Real.cos (phi δ) • (g : E3) + Real.sin (phi δ) • (e : E3), (e : E3)⟫ =
      ⟪Real.cos (-phi δ) • (g : E3) + Real.sin (-phi δ) • (e : E3), (e : E3)⟫ at h1
    simp only [inner_add_left, real_inner_smul_left, hge, he1, Real.sin_neg] at h1
    linarith
  have hr_dist : Metric.sphericalDist g r = phi δ := by
    rw [Metric.sphericalDist_def]
    change Real.arccos ⟪(g : E3), Real.cos (phi δ) • (g : E3) + Real.sin (phi δ) • (e : E3)⟫ =
      phi δ
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hg1, hge, mul_one, mul_zero,
      add_zero]
    exact Real.arccos_cos (by linarith [hφ_mem.1, Real.pi_pos])
      (by linarith [hφ_mem.2, Real.pi_pos])
  have hs_dist : Metric.sphericalDist g s = phi δ := by
    rw [Metric.sphericalDist_def]
    change Real.arccos ⟪(g : E3), Real.cos (-phi δ) • (g : E3) + Real.sin (-phi δ) • (e : E3)⟫ =
      phi δ
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hg1, hge, mul_one, mul_zero,
      add_zero, Real.cos_neg]
    exact Real.arccos_cos (by linarith [hφ_mem.1, Real.pi_pos])
      (by linarith [hφ_mem.2, Real.pi_pos])
  refine ⟨r, s, hrG, hsG, hrs, hr_dist, hs_dist, fun x hxG ↦ ?_⟩
  constructor
  · intro hx_dist
    obtain ⟨α, hα, hx_eq⟩ := (hsemG x).mp hxG
    have hcos_eq : Real.cos α = Real.cos (phi δ) := by
      have hgx : ⟪(g : E3), (x : E3)⟫ = Real.cos α := by
        rw [hx_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hg1, hge]
        ring
      rw [← hgx, ← Metric.cos_sphericalDist g x, hx_dist]
    rcases le_or_gt 0 α with hα0 | hα0
    · left
      have hα_eq : α = phi δ := Real.injOn_cos ⟨hα0, by linarith [hα.2]⟩
        ⟨by linarith [hφ_mem.1, Real.pi_pos], by linarith [hφ_mem.2, Real.pi_pos]⟩ hcos_eq
      exact Subtype.ext (by rw [hx_eq, hα_eq])
    · right
      have hcos_neg : Real.cos (-α) = Real.cos (phi δ) := by rw [Real.cos_neg]; exact hcos_eq
      have hα_eq : -α = phi δ := Real.injOn_cos ⟨by linarith, by linarith [hα.1]⟩
        ⟨by linarith [hφ_mem.1, Real.pi_pos], by linarith [hφ_mem.2, Real.pi_pos]⟩ hcos_neg
      have hα_neg : α = -phi δ := by linarith
      exact Subtype.ext (by rw [hx_eq, hα_neg])
  · rintro (rfl | rfl) <;> assumption

/-- Any point `t` on the shorter arc between `r, s ∈ L.semicircleG` at distance `phi L.thickness`
from `L.centerG_arc` lies in `L.semicircleG` and satisfies
`Metric.sphericalDist L.centerG_arc t ≤ phi L.thickness`. -/
theorem mem_semicircleG_and_dist_le_phi_of_mem_sphericalArc
    (L : SphericalLune) (hδ0 : Real.pi / 2 < L.thickness) (hδpi : L.thickness < Real.pi)
    {r s t : S2} (hrG : r ∈ L.semicircleG) (hsG : s ∈ L.semicircleG)
    (hr_dist : Metric.sphericalDist L.centerG_arc r = phi L.thickness)
    (hs_dist : Metric.sphericalDist L.centerG_arc s = phi L.thickness)
    (ht : t ∈ sphericalArc r s) :
    t ∈ L.semicircleG ∧ Metric.sphericalDist L.centerG_arc t ≤ phi L.thickness := by
  have htG : t ∈ L.semicircleG := L.sphericalArc_subset_semicircleG hrG hsG ht
  refine ⟨htG, ?_⟩
  set δ := L.thickness
  set g := L.centerG_arc
  have hφ_mem := phi_mem_Ioo hδ0 hδpi
  have hcpos : 0 < Real.cos (phi δ) := cos_phi_pos hδ0 hδpi
  have hgr : ⟪(g : E3), (r : E3)⟫ = Real.cos (phi δ) := by
    rw [← Metric.cos_sphericalDist g r, hr_dist]
  have hgs : ⟪(g : E3), (s : E3)⟫ = Real.cos (phi δ) := by
    rw [← Metric.cos_sphericalDist g s, hs_dist]
  have hneq : r ≠ -s := by
    intro hneg
    have h1 := congrArg (fun w : S2 ↦ ⟪(g : E3), (w : E3)⟫) hneg
    rw [coe_neg_sphere, inner_neg_right, hgr, hgs] at h1
    linarith
  rcases (by rw [sphericalArc_eq_conical hneq] at ht; exact ht) with ⟨a, b, ha, hb, htab⟩
  have hab_ge_one : 1 ≤ a + b := by
    have ht1 : ‖(t : E3)‖ = 1 := norm_eq_of_mem_sphere t
    have hr1 : ‖(r : E3)‖ = 1 := norm_eq_of_mem_sphere r
    have hs1 : ‖(s : E3)‖ = 1 := norm_eq_of_mem_sphere s
    calc 1 = ‖(t : E3)‖ := ht1.symm
      _ = ‖a • (r : E3) + b • (s : E3)‖ := by rw [htab]
      _ ≤ ‖a • (r : E3)‖ + ‖b • (s : E3)‖ := norm_add_le _ _
      _ = a + b := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hr1, hs1,
          mul_one, mul_one]
  have hgt_ge : Real.cos (phi δ) ≤ ⟪(g : E3), (t : E3)⟫ := by
    rw [htab, inner_add_right, real_inner_smul_right, real_inner_smul_right, hgr, hgs]
    have hmul : 1 * Real.cos (phi δ) ≤ (a + b) * Real.cos (phi δ) :=
      mul_le_mul_of_nonneg_right hab_ge_one hcpos.le
    linarith
  exact (sphericalDist_le_iff_cos_le (by linarith [hφ_mem.1, Real.pi_pos])
    (by linarith [hφ_mem.2, Real.pi_pos])).mpr hgt_ge

/-- Lune distance bounds on the bounding semicircle centered at $g$: let $L = G \cap H$ be a lune
of thickness $\delta \in (\pi/2, \pi)$, with bounding semicircles $G/H$ (center $g$) and $H/G$
(center $h$), and let $r, s \in G/H$ be the two points at distance $\varphi(\delta)$ from $g$. Then
$|rh| = |sh| = |rs| = 2\varphi(\delta)$, the vertices $(r, s, h)$ are linearly independent in
$\mathbb{R}^3$, $|th| \ge 2\varphi(\delta)$ for every $t \in rs$, and
$\delta \ge 2\varphi(\delta)$. -/
theorem lune_prop_parts_I_II_and_claim
    (L : SphericalLune) (hδ0 : Real.pi / 2 < L.thickness) (hδpi : L.thickness < Real.pi)
    {r s : S2} (hrG : r ∈ L.semicircleG) (hsG : s ∈ L.semicircleG) (hrs : r ≠ s)
    (hr_dist : Metric.sphericalDist L.centerG_arc r = phi L.thickness)
    (hs_dist : Metric.sphericalDist L.centerG_arc s = phi L.thickness) :
    Metric.sphericalDist r L.centerH_arc = 2 * phi L.thickness ∧
    Metric.sphericalDist s L.centerH_arc = 2 * phi L.thickness ∧
    (∀ t ∈ sphericalArc r s, 2 * phi L.thickness ≤ Metric.sphericalDist t L.centerH_arc) ∧
    Metric.sphericalDist r s = 2 * phi L.thickness ∧
    LinearIndependent ℝ ![(r : E3), (s : E3), (L.centerH_arc : E3)] ∧
    2 * phi L.thickness ≤ L.thickness := by
  set δ := L.thickness
  set g := L.centerG_arc
  set h := L.centerH_arc
  have hφ_mem := phi_mem_Ioo hδ0 hδpi
  have hcos2φ : Real.cos (2 * phi δ) = Real.cos (phi δ) * Real.cos δ :=
    cos_two_mul_phi hδ0 hδpi
  have h2φ_bounds : 0 ≤ 2 * phi δ ∧ 2 * phi δ ≤ Real.pi := by
    constructor <;> linarith [hφ_mem.1, hφ_mem.2, Real.pi_pos]
  obtain ⟨e, _, _, he_g, he_h, hsemG, _⟩ := exists_lune_corner_vector L
  obtain ⟨αr, hαr, hr_eq⟩ := (hsemG r).mp hrG
  obtain ⟨αs, hαs, hs_eq⟩ := (hsemG s).mp hsG
  have hg1 : ⟪(g : E3), (g : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere g, one_pow]
  have he1 : ⟪(e : E3), (e : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e, one_pow]
  have hcos_δ : ⟪(g : E3), (h : E3)⟫ = Real.cos δ := (lune_basis_cos_delta L).1
  have hg_e : ⟪(g : E3), (e : E3)⟫ = 0 := by rw [real_inner_comm]; exact he_g
  have hdot_g : ∀ x : S2, ∀ α : ℝ, (x : E3) = Real.cos α • (g : E3) + Real.sin α • (e : E3) →
      ⟪(g : E3), (x : E3)⟫ = Real.cos α := by
    intro x α hx
    rw [hx, inner_add_right, real_inner_smul_right, real_inner_smul_right, hg1, hg_e]
    ring
  have hdot_h : ∀ x : S2, ∀ α : ℝ, (x : E3) = Real.cos α • (g : E3) + Real.sin α • (e : E3) →
      ⟪(x : E3), (h : E3)⟫ = Real.cos α * Real.cos δ := by
    intro x α hx
    rw [hx, inner_add_left, real_inner_smul_left, real_inner_smul_left, hcos_δ, he_h]
    ring
  have hr_cos : Real.cos αr = Real.cos (phi δ) := by
    rw [← hdot_g r αr hr_eq, ← Metric.cos_sphericalDist g r, hr_dist]
  have hs_cos : Real.cos αs = Real.cos (phi δ) := by
    rw [← hdot_g s αs hs_eq, ← Metric.cos_sphericalDist g s, hs_dist]
  have hrh_eq : Metric.sphericalDist r h = 2 * phi δ := by
    rw [Metric.sphericalDist_def, hdot_h r αr hr_eq, hr_cos, ← hcos2φ,
      Real.arccos_cos h2φ_bounds.1 h2φ_bounds.2]
  have hsh_eq : Metric.sphericalDist s h = 2 * phi δ := by
    rw [Metric.sphericalDist_def, hdot_h s αs hs_eq, hs_cos, ← hcos2φ,
      Real.arccos_cos h2φ_bounds.1 h2φ_bounds.2]
  have hr_sign : αr = phi δ ∨ αr = -phi δ := by
    rcases le_or_gt 0 αr with h0 | h0
    · left
      exact Real.injOn_cos ⟨h0, by linarith [hαr.2]⟩
        ⟨by linarith [hφ_mem.1, Real.pi_pos], by linarith [hφ_mem.2, Real.pi_pos]⟩ hr_cos
    · right
      have hneg_pos : -αr ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith [hαr.1]⟩
      have hcos_neg : Real.cos (-αr) = Real.cos (phi δ) := by rw [Real.cos_neg]; exact hr_cos
      have heq := Real.injOn_cos hneg_pos
        ⟨by linarith [hφ_mem.1, Real.pi_pos], by linarith [hφ_mem.2, Real.pi_pos]⟩ hcos_neg
      linarith
  have hs_sign : αs = phi δ ∨ αs = -phi δ := by
    rcases le_or_gt 0 αs with h0 | h0
    · left
      exact Real.injOn_cos ⟨h0, by linarith [hαs.2]⟩
        ⟨by linarith [hφ_mem.1, Real.pi_pos], by linarith [hφ_mem.2, Real.pi_pos]⟩ hs_cos
    · right
      have hneg_pos : -αs ∈ Icc (0 : ℝ) Real.pi := ⟨by linarith, by linarith [hαs.1]⟩
      have hcos_neg : Real.cos (-αs) = Real.cos (phi δ) := by rw [Real.cos_neg]; exact hs_cos
      have heq := Real.injOn_cos hneg_pos
        ⟨by linarith [hφ_mem.1, Real.pi_pos], by linarith [hφ_mem.2, Real.pi_pos]⟩ hcos_neg
      linarith
  have h_opp : (αr = phi δ ∧ αs = -phi δ) ∨ (αr = -phi δ ∧ αs = phi δ) := by
    rcases hr_sign with hrp | hrp <;> rcases hs_sign with hsp | hsp
    · exfalso; apply hrs; apply Subtype.ext; rw [hr_eq, hs_eq, hrp, hsp]
    · exact Or.inl ⟨hrp, hsp⟩
    · exact Or.inr ⟨hrp, hsp⟩
    · exfalso; apply hrs; apply Subtype.ext; rw [hr_eq, hs_eq, hrp, hsp]
  have hrs_eq : Metric.sphericalDist r s = 2 * phi δ := by
    have hdot_rs : ⟪(r : E3), (s : E3)⟫ = Real.cos (2 * phi δ) := by
      rw [hr_eq, hs_eq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      have hg1' : ⟪(L.centerG_arc : E3), (L.centerG_arc : E3)⟫ = 1 := hg1
      have hg_e' : ⟪(L.centerG_arc : E3), (e : E3)⟫ = 0 := hg_e
      rw [hg1', he1, he_g, hg_e']
      rcases h_opp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Real.cos_neg, Real.sin_neg, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (phi δ)]
      · rw [Real.cos_neg, Real.sin_neg, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (phi δ)]
    rw [Metric.sphericalDist_def, hdot_rs, Real.arccos_cos h2φ_bounds.1 h2φ_bounds.2]
  have hmid : ∀ t ∈ sphericalArc r s, 2 * phi δ ≤ Metric.sphericalDist t h := by
    intro t htrs
    obtain ⟨htG, ht_dist⟩ :=
      mem_semicircleG_and_dist_le_phi_of_mem_sphericalArc L hδ0 hδpi hrG hsG hr_dist hs_dist htrs
    obtain ⟨αt, _, ht_eq⟩ := (hsemG t).mp htG
    have h_cos_αt_ge : Real.cos (phi δ) ≤ Real.cos αt := by
      rw [← hdot_g t αt ht_eq]
      exact (sphericalDist_le_iff_cos_le (by linarith [hφ_mem.1, Real.pi_pos])
        (by linarith [hφ_mem.2, Real.pi_pos])).mp ht_dist
    have hcos_δ_neg : Real.cos δ < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hδ0 (by linarith [L.thickness_lt_pi])
    have hth_le : ⟪(t : E3), (h : E3)⟫ ≤ Real.cos (2 * phi δ) := by
      rw [hdot_h t αt ht_eq, hcos2φ]
      nlinarith [h_cos_αt_ge, hcos_δ_neg]
    exact (le_sphericalDist_iff_le_cos h2φ_bounds.1 h2φ_bounds.2).mpr hth_le
  have hneq_rs : r ≠ -s := by
    intro hneg
    have := congrArg (fun w : S2 ↦ ⟪(g : E3), (w : E3)⟫) hneg
    rw [coe_neg_sphere, inner_neg_right, hdot_g r αr hr_eq, hdot_g s αs hs_eq, hr_cos,
      hs_cos] at this
    have hcpos := cos_phi_pos hδ0 hδpi
    linarith
  have hli_rsh : LinearIndependent ℝ ![(r : E3), (s : E3), (h : E3)] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • (r : E3) + c 1 • (s : E3) + c 2 • (h : E3) = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hc2 : c 2 = 0 := by
      have hdot := congrArg (fun w : E3 ↦ ⟪w, (L.centerG : E3)⟫) hsum
      have hr0 : ⟪(r : E3), (L.centerG : E3)⟫ = 0 := (SphericalLune.mem_semicircleG_iff.mp hrG).1
      have hs0 : ⟪(s : E3), (L.centerG : E3)⟫ = 0 := (SphericalLune.mem_semicircleG_iff.mp hsG).1
      have hh_pos : 0 < ⟪(h : E3), (L.centerG : E3)⟫ := (lune_basis_cos_delta L).2.2.1
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hr0, hs0, inner_zero_left] at hdot
      nlinarith
    have hli2 := Fintype.linearIndependent_iff.mp
      (linearIndependent_pair_of_ne_of_ne_neg hrs hneq_rs) ![c 0, c 1]
    have hsum2 : ∑ j : Fin 2, (![c 0, c 1] : Fin 2 → ℝ) j • ![(r : E3), (s : E3)] j = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hc2, zero_smul, add_zero] at hsum
      exact hsum
    have hc0 : c 0 = 0 := hli2 hsum2 0
    have hc1 : c 1 = 0 := hli2 hsum2 1
    intro i; fin_cases i <;> assumption
  have hclaim : 2 * phi δ ≤ δ := by
    have hgrs : g ∈ sphericalArc r s := by
      rw [sphericalArc_eq_conical hneq_rs]
      have hcpos := cos_phi_pos hδ0 hδpi
      refine ⟨(2 * Real.cos (phi δ))⁻¹, (2 * Real.cos (phi δ))⁻¹,
        inv_nonneg.mpr (by positivity), inv_nonneg.mpr (by positivity), ?_⟩
      have hsum : (r : E3) + (s : E3) = (2 * Real.cos (phi δ)) • (g : E3) := by
        rw [hr_eq, hs_eq]
        rcases h_opp with ⟨hrp, hsp⟩ | ⟨hrp, hsp⟩
        · rw [hrp, hsp, Real.cos_neg, Real.sin_neg]
          ext i; simp [two_mul]; ring
        · rw [hrp, hsp, Real.cos_neg, Real.sin_neg]
          ext i; simp [two_mul]; ring
      rw [← smul_add, hsum, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have hg_bound := hmid g hgrs
    rwa [sphericalDist_centerG_arc_centerH_arc] at hg_bound
  exact ⟨hrh_eq, hsh_eq, hmid, hrs_eq, hli_rsh, hclaim⟩

/-- Construct a concrete spherical lune of prescribed thickness $\delta \in (0, \pi)$. -/
noncomputable def modelLune (δ : ℝ) (hδ0 : 0 < δ) (hδpi : δ < Real.pi) : SphericalLune where
  centerG := mkS2 1 0 0 (by norm_num)
  centerH := mkS2 (-Real.cos δ) (Real.sin δ) 0 (by linarith [Real.sin_sq_add_cos_sq δ])
  ne_center h := by
    have h1 : (0 : ℝ) = Real.sin δ := by
      simpa [coe_mkS2] using congrArg (fun x : S2 ↦ (x : E3) 1) h
    exact (Real.sin_pos_of_pos_of_lt_pi hδ0 hδpi).ne h1
  ne_neg_center h := by
    have h1 : (0 : ℝ) = -Real.sin δ := by
      simpa [coe_mkS2] using congrArg (fun x : S2 ↦ (x : E3) 1) h
    linarith [Real.sin_pos_of_pos_of_lt_pi hδ0 hδpi]

/-- First hemisphere pole of `modelLune`. -/
@[simp]
theorem modelLune_centerG (δ : ℝ) (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    (modelLune δ hδ0 hδpi).centerG = mkS2 1 0 0 (by norm_num) := (rfl)

/-- Second hemisphere pole of `modelLune`. -/
@[simp]
theorem modelLune_centerH (δ : ℝ) (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    (modelLune δ hδ0 hδpi).centerH =
      mkS2 (-Real.cos δ) (Real.sin δ) 0 (by linarith [Real.sin_sq_add_cos_sq δ]) := (rfl)

/-- The thickness of `modelLune δ hδ0 hδpi` equals `δ`. -/
@[simp]
theorem modelLune_thickness {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    (modelLune δ hδ0 hδpi).thickness = δ := by
  rw [SphericalLune.thickness_def, Metric.sphericalDist_def]
  have hdot : ⟪((modelLune δ hδ0 hδpi).centerG : E3), ((modelLune δ hδ0 hδpi).centerH : E3)⟫ =
      -Real.cos δ := by
    rw [inner_E3, modelLune_centerG, modelLune_centerH]
    simp [coe_mkS2]
  rw [hdot, Real.arccos_neg, Real.arccos_cos hδ0.le hδpi.le]
  ring

/-- Explicit ambient coordinates of `centerG`, `centerH`, `centerG_arc`, and `centerH_arc` for
`modelLune δ hδ0 hδpi`. -/
theorem modelLune_centers {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    let L := modelLune δ hδ0 hδpi
    (L.centerG : E3) = WithLp.toLp 2 ![1, 0, 0] ∧
    (L.centerH : E3) = WithLp.toLp 2 ![-Real.cos δ, Real.sin δ, 0] ∧
    (L.centerG_arc : E3) = WithLp.toLp 2 ![0, 1, 0] ∧
    (L.centerH_arc : E3) = WithLp.toLp 2 ![Real.sin δ, Real.cos δ, 0] := by
  set L := modelLune δ hδ0 hδpi
  have hcG : (L.centerG : E3) = WithLp.toLp 2 ![1, 0, 0] := by
    change ((modelLune δ hδ0 hδpi).centerG : E3) = _; rw [modelLune_centerG, coe_mkS2]
  have hcH : (L.centerH : E3) = WithLp.toLp 2 ![-Real.cos δ, Real.sin δ, 0] := by
    change ((modelLune δ hδ0 hδpi).centerH : E3) = _; rw [modelLune_centerH, coe_mkS2]
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδpi
  have hdotGH : ⟪(L.centerG : E3), (L.centerH : E3)⟫ = -Real.cos δ := by
    rw [inner_E3, hcG, hcH]; simp
  have hdotHG : ⟪(L.centerH : E3), (L.centerG : E3)⟫ = -Real.cos δ := by
    rw [real_inner_comm]; exact hdotGH
  let g₀ : S2 := mkS2 0 1 0 (by norm_num)
  let h₀ : S2 := mkS2 (Real.sin δ) (Real.cos δ) 0 (by linarith [Real.sin_sq_add_cos_sq δ])
  refine ⟨hcG, hcH, ?_, ?_⟩
  · rw [SphericalLune.centerG_arc_def]
    dsimp only
    have hv : (L.centerH : E3) - ⟪(L.centerG : E3), (L.centerH : E3)⟫ • (L.centerG : E3) =
        Real.sin δ • (g₀ : E3) := by
      rw [hdotGH, hcG, hcH]
      ext i; fin_cases i <;> simp [g₀, coe_mkS2]
    change ‖(L.centerH : E3) - ⟪(L.centerG : E3), (L.centerH : E3)⟫ • (L.centerG : E3)‖⁻¹ •
      ((L.centerH : E3) - ⟪(L.centerG : E3), (L.centerH : E3)⟫ • (L.centerG : E3)) = _
    rw [hv, norm_smul, Real.norm_of_nonneg hsin_pos.le, norm_eq_of_mem_sphere g₀, mul_one,
      smul_smul, inv_mul_cancel₀ hsin_pos.ne', one_smul]
    simp [g₀, coe_mkS2]
  · rw [SphericalLune.centerH_arc_def]
    dsimp only
    have hv : (L.centerG : E3) - ⟪(L.centerH : E3), (L.centerG : E3)⟫ • (L.centerH : E3) =
        Real.sin δ • (h₀ : E3) := by
      rw [hdotHG, hcG, hcH]
      have hsc := Real.sin_sq_add_cos_sq δ
      have hg₀_coe : (h₀ : E3) = WithLp.toLp 2 ![Real.sin δ, Real.cos δ, 0] := coe_mkS2 _ _ _ _
      rw [hg₀_coe]
      ext i
      fin_cases i
      · change 1 - (-Real.cos δ) * (-Real.cos δ) = Real.sin δ * Real.sin δ
        linarith [hsc]
      · change 0 - (-Real.cos δ) * Real.sin δ = Real.sin δ * Real.cos δ
        ring
      · change 0 - (-Real.cos δ) * 0 = Real.sin δ * 0
        ring
    change ‖(L.centerG : E3) - ⟪(L.centerH : E3), (L.centerG : E3)⟫ • (L.centerH : E3)‖⁻¹ •
      ((L.centerG : E3) - ⟪(L.centerH : E3), (L.centerG : E3)⟫ • (L.centerH : E3)) = _
    rw [hv, norm_smul, Real.norm_of_nonneg hsin_pos.le, norm_eq_of_mem_sphere h₀, mul_one,
      smul_smul, inv_mul_cancel₀ hsin_pos.ne', one_smul]
    simp [h₀, coe_mkS2]

/-- For every $\delta \in (\pi / 2, \pi)$, $2\varphi(\delta) \le \delta$, deduced directly from
`lune_prop_parts_I_II_and_claim` applied to `modelLune`. -/
theorem two_mul_phi_le_self {δ : ℝ} (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi) :
    2 * phi δ ≤ δ := by
  let L := modelLune δ (by linarith [Real.pi_pos]) hδpi
  have hL_th : L.thickness = δ := modelLune_thickness (by linarith [Real.pi_pos]) hδpi
  have hL0 : Real.pi / 2 < L.thickness := by rwa [hL_th]
  have hLpi : L.thickness < Real.pi := by rwa [hL_th]
  obtain ⟨r, s, hrG, hsG, hrs, hr_dist, hs_dist, _⟩ := exists_points_dist_phi_on_semicircleG L hL0
  have hclaim := (lune_prop_parts_I_II_and_claim L hL0 hLpi hrG hsG hrs hr_dist hs_dist).2.2.2.2.2
  rwa [hL_th] at hclaim

/-- Distance lower bound along the projected arc $h t'$: when $\Delta(L) \in (\pi / 2, \pi)$ and
$|gt| \le \varphi(\Delta(L))$ on $G/H$, the orthogonal projection $t' = \mathrm{luneOrthProj}\;L\;t$
lies on $H/G$, satisfies $|t t'| \ge \Delta(L)$, and every $l \in h t'$ satisfies $|th| \le |tl|$
and $|tl| \ge 2\varphi(\Delta(L))$. -/
theorem lune_prop_part_III
    (L : SphericalLune) (hδ0 : Real.pi / 2 < L.thickness) (hδpi : L.thickness < Real.pi)
    {t : S2} (htG : t ∈ L.semicircleG)
    (ht_dist : Metric.sphericalDist L.centerG_arc t ≤ phi L.thickness) :
    let t' := luneOrthProj L t
    t' ∈ L.semicircleH ∧
      L.thickness ≤ Metric.sphericalDist t t' ∧
      ∀ l ∈ sphericalArc L.centerH_arc t',
        Metric.sphericalDist t L.centerH_arc ≤ Metric.sphericalDist t l ∧
          2 * phi L.thickness ≤ Metric.sphericalDist t l := by
  set δ := L.thickness
  set g := L.centerG_arc
  set h := L.centerH_arc
  set t' := luneOrthProj L t
  have hφ_mem := phi_mem_Ioo hδ0 hδpi
  have h2φ_bounds : 0 ≤ 2 * phi δ ∧ 2 * phi δ ≤ Real.pi := by
    constructor <;> linarith [hφ_mem.1, hφ_mem.2, Real.pi_pos]
  have hcos2φ : Real.cos (2 * phi δ) = Real.cos (phi δ) * Real.cos δ :=
    cos_two_mul_phi hδ0 hδpi
  have hcos_δ_neg : Real.cos δ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hδ0 (by linarith [L.thickness_lt_pi])
  obtain ⟨e, _, heH, he_g, he_h, hsemG, _⟩ := exists_lune_corner_vector L
  obtain ⟨αt, _, ht_eq⟩ := (hsemG t).mp htG
  obtain ⟨hgh_cos, hgH_pos, _, _, hhH⟩ := lune_basis_cos_delta L
  have h_ge : ⟪(g : E3), (e : E3)⟫ = 0 := by rw [real_inner_comm]; exact he_g
  have h_gt_dot : ⟪(g : E3), (t : E3)⟫ = Real.cos αt := by
    rw [ht_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere g, one_pow, h_ge]
    ring
  have h_cos_αt_ge : Real.cos (phi δ) ≤ Real.cos αt := by
    rw [← h_gt_dot]
    exact (sphericalDist_le_iff_cos_le (by linarith [hφ_mem.1, Real.pi_pos])
      (by linarith [hφ_mem.2, Real.pi_pos])).mp ht_dist
  have h_cos_αt_pos : 0 < Real.cos αt := lt_of_lt_of_le (cos_phi_pos hδ0 hδpi) h_cos_αt_ge
  have h_th_dot : ⟪(t : E3), (h : E3)⟫ = Real.cos αt * Real.cos δ := by
    rw [ht_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hgh_cos, he_h]
    ring
  have h_th_neg : ⟪(t : E3), (h : E3)⟫ < 0 := by
    rw [h_th_dot]; exact mul_neg_of_pos_of_neg h_cos_αt_pos hcos_δ_neg
  have h_th_le : ⟪(t : E3), (h : E3)⟫ ≤ Real.cos (2 * phi δ) := by
    rw [h_th_dot, hcos2φ]
    nlinarith [h_cos_αt_ge, hcos_δ_neg]
  set v : E3 := -(t : E3) + ⟪(t : E3), (L.centerH : E3)⟫ • (L.centerH : E3)
  have h_t_cH : ⟪(t : E3), (L.centerH : E3)⟫ = Real.cos αt * ⟪(g : E3), (L.centerH : E3)⟫ := by
    rw [ht_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, heH, mul_zero, add_zero]
  have hv_dot_cG : ⟪v, (L.centerG : E3)⟫ =
      ⟪(t : E3), (L.centerH : E3)⟫ * ⟪(L.centerH : E3), (L.centerG : E3)⟫ := by
    have htG_zero : ⟪(t : E3), (L.centerG : E3)⟫ = 0 :=
      (SphericalLune.mem_semicircleG_iff.mp htG).1
    rw [inner_add_left, inner_neg_left, real_inner_smul_left, htG_zero, neg_zero, zero_add]
  have h_g_cH_sq : ⟪(g : E3), (L.centerH : E3)⟫ ^ 2 = 1 - Real.cos δ ^ 2 := by
    have hg_decomp := orthonormal_decomp_E3 (by rw [real_inner_comm]; exact hhH)
      (by rw [real_inner_comm]; exact heH)
      (by rw [real_inner_comm]; exact he_h) (g : E3)
    have hge_zero : ⟪(g : E3), (e : E3)⟫ = 0 := by rw [real_inner_comm]; exact he_g
    rw [hge_zero, zero_smul, add_zero, hgh_cos] at hg_decomp
    have hg_norm : ‖⟪(g : E3), (L.centerH : E3)⟫ • (L.centerH : E3) +
        Real.cos δ • (h : E3)‖ ^ 2 = 1 := by
      rw [← hg_decomp, norm_eq_of_mem_sphere g, one_pow]
    have hcH_h : ⟪(L.centerH : E3), (h : E3)⟫ = 0 := by rw [real_inner_comm]; exact hhH
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      norm_eq_of_mem_sphere L.centerH, norm_eq_of_mem_sphere h, mul_one, mul_one, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, hcH_h] at hg_norm
    linarith
  have h_v_norm_sq : ‖v‖ ^ 2 = 1 - ⟪(t : E3), (L.centerH : E3)⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [v]
    have ht1 : ⟪(t : E3), (t : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere t, one_pow]
    have hcH1 : ⟪(L.centerH : E3), (L.centerH : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere L.centerH, one_pow]
    simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right, ht1, hcH1, real_inner_comm (L.centerH : E3)]
    ring
  have h_v_norm_ge : -Real.cos δ ≤ ‖v‖ := by
    have h_le1 : Real.cos αt ^ 2 ≤ 1 := Real.cos_sq_le_one αt
    have h_tH_sq_le : ⟪(t : E3), (L.centerH : E3)⟫ ^ 2 ≤ 1 - Real.cos δ ^ 2 := by
      rw [h_t_cH, mul_pow, h_g_cH_sq]
      exact mul_le_of_le_one_left (by nlinarith [Real.cos_sq_le_one δ]) h_le1
    have hsq : (-Real.cos δ) ^ 2 ≤ ‖v‖ ^ 2 := by linarith
    nlinarith [norm_nonneg v, hcos_δ_neg]
  have h_v_norm_ge_th : -(Real.cos αt * Real.cos δ) ≤ ‖v‖ := by
    have h_tH_sq : ⟪(t : E3), (L.centerH : E3)⟫ ^ 2 =
        Real.cos αt ^ 2 * (1 - Real.cos δ ^ 2) := by
      rw [h_t_cH, mul_pow, h_g_cH_sq]
    have hsq : (-(Real.cos αt * Real.cos δ)) ^ 2 ≤ ‖v‖ ^ 2 := by
      have hid : ‖v‖ ^ 2 - (-(Real.cos αt * Real.cos δ)) ^ 2 = 1 - Real.cos αt ^ 2 := by
        rw [h_v_norm_sq, h_tH_sq]; ring
      linarith [Real.cos_sq_le_one αt]
    nlinarith [norm_nonneg v, h_cos_αt_pos, hcos_δ_neg]
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0, norm_zero] at h_v_norm_ge
    linarith [hcos_δ_neg]
  have ht'_eq : (t' : E3) = ‖v‖⁻¹ • v := by
    change (luneOrthProj L t : E3) = _
    rw [luneOrthProj_def]
    dsimp only
    rw [dite_eq_right hv_ne]
  have ht'H : t' ∈ L.semicircleH := by
    rw [SphericalLune.mem_semicircleH_iff]
    refine ⟨?_, ?_⟩
    · rw [ht'_eq, real_inner_smul_left]
      have hv_cH : ⟪v, (L.centerH : E3)⟫ = 0 := by
        dsimp only [v]
        have hcH1 : ⟪(L.centerH : E3), (L.centerH : E3)⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere L.centerH, one_pow]
        rw [inner_add_left, inner_neg_left, real_inner_smul_left, hcH1]; ring
      rw [hv_cH, mul_zero]
    · rw [real_inner_comm, ht'_eq, real_inner_smul_left, hv_dot_cG]
      have hcHcG_pos : 0 < ⟪(L.centerH : E3), (L.centerG : E3)⟫ := by
        have hcos_eq : Real.cos L.thickness = -⟪(L.centerG : E3), (L.centerH : E3)⟫ := by
          rw [SphericalLune.thickness_def, Real.cos_pi_sub, Metric.cos_sphericalDist]
        rw [real_inner_comm]
        linarith
      have h_tH_nn : 0 ≤ ⟪(t : E3), (L.centerH : E3)⟫ := by
        rw [h_t_cH]
        exact mul_nonneg h_cos_αt_pos.le hgH_pos.le
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg v)) (mul_nonneg h_tH_nn hcHcG_pos.le)
  have h_tt'_dot : ⟪(t : E3), (t' : E3)⟫ = -‖v‖ := by
    rw [ht'_eq, real_inner_smul_right]
    have htv : ⟪(t : E3), v⟫ = -‖v‖ ^ 2 := by
      rw [h_v_norm_sq]
      dsimp only [v]
      have ht1 : ⟪(t : E3), (t : E3)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere t, one_pow]
      rw [inner_add_right, inner_neg_right, real_inner_smul_right, ht1]
      ring
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    rw [htv]
    field_simp [hv_pos.ne']
  have h_tt'_le : ⟪(t : E3), (t' : E3)⟫ ≤ Real.cos δ := by
    rw [h_tt'_dot]; linarith
  have h_dist_tt' : δ ≤ Metric.sphericalDist t t' :=
    (le_sphericalDist_iff_le_cos L.thickness_pos.le L.thickness_lt_pi.le).mpr h_tt'_le
  have h_tt'_le_th : ⟪(t : E3), (t' : E3)⟫ ≤ ⟪(t : E3), (h : E3)⟫ := by
    rw [h_tt'_dot, h_th_dot]
    linarith
  refine ⟨ht'H, h_dist_tt', fun l hl ↦ ?_⟩
  by_cases hneg : h = -t'
  · rw [sphericalArc_def, ite_eq_left hneg] at hl; exact hl.elim
  rcases (by rw [sphericalArc_eq_conical hneg] at hl; exact hl) with ⟨a, b, ha, hb, hl_eq⟩
  have hab_ge_one : 1 ≤ a + b := by
    have hl1 : ‖(l : E3)‖ = 1 := norm_eq_of_mem_sphere l
    have hh1 : ‖(h : E3)‖ = 1 := norm_eq_of_mem_sphere h
    have ht1 : ‖(t' : E3)‖ = 1 := norm_eq_of_mem_sphere t'
    calc 1 = ‖(l : E3)‖ := hl1.symm
      _ = ‖a • (h : E3) + b • (t' : E3)‖ := by rw [hl_eq]
      _ ≤ ‖a • (h : E3)‖ + ‖b • (t' : E3)‖ := norm_add_le _ _
      _ = a + b := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hh1, ht1,
          mul_one, mul_one]
  have h_tl_le_th : ⟪(t : E3), (l : E3)⟫ ≤ ⟪(t : E3), (h : E3)⟫ := by
    rw [hl_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hb_le : b * ⟪(t : E3), (t' : E3)⟫ ≤ b * ⟪(t : E3), (h : E3)⟫ :=
      mul_le_mul_of_nonneg_left h_tt'_le_th hb
    have hab_le : (a + b) * ⟪(t : E3), (h : E3)⟫ ≤ 1 * ⟪(t : E3), (h : E3)⟫ :=
      mul_le_mul_of_nonpos_right hab_ge_one h_th_neg.le
    calc a * ⟪(t : E3), (h : E3)⟫ + b * ⟪(t : E3), (t' : E3)⟫
        ≤ a * ⟪(t : E3), (h : E3)⟫ + b * ⟪(t : E3), (h : E3)⟫ := add_le_add le_rfl hb_le
      _ = (a + b) * ⟪(t : E3), (h : E3)⟫ := by ring
      _ ≤ 1 * ⟪(t : E3), (h : E3)⟫ := hab_le
      _ = ⟪(t : E3), (h : E3)⟫ := one_mul _
  exact ⟨(Metric.sphericalDist_le_iff t h t l).mpr h_tl_le_th,
    (le_sphericalDist_iff_le_cos h2φ_bounds.1 h2φ_bounds.2).mpr (h_tl_le_th.trans h_th_le)⟩

/-- Direct arc formulation of the orthogonal-projection distance lower bound: for $r, s \in G/H$ at
distance $\varphi(\delta)$ from $g$ and every $t \in rs$, its orthogonal projection $t'$ lies in
$H/G$ with $|t t'| \ge \delta$, and every $l \in h t'$ satisfies $|th| \le |tl|$ and
$2\varphi(\delta) \le |tl|$. -/
theorem lune_prop_part_III_arc
    (L : SphericalLune) (hδ0 : Real.pi / 2 < L.thickness) (hδpi : L.thickness < Real.pi)
    {r s t : S2} (hrG : r ∈ L.semicircleG) (hsG : s ∈ L.semicircleG)
    (hr_dist : Metric.sphericalDist L.centerG_arc r = phi L.thickness)
    (hs_dist : Metric.sphericalDist L.centerG_arc s = phi L.thickness)
    (ht : t ∈ sphericalArc r s) :
    let t' := luneOrthProj L t
    t' ∈ L.semicircleH ∧
      L.thickness ≤ Metric.sphericalDist t t' ∧
      ∀ l ∈ sphericalArc L.centerH_arc t',
        Metric.sphericalDist t L.centerH_arc ≤ Metric.sphericalDist t l ∧
          2 * phi L.thickness ≤ Metric.sphericalDist t l := by
  obtain ⟨htG, ht_dist⟩ :=
    mem_semicircleG_and_dist_le_phi_of_mem_sphericalArc L hδ0 hδpi hrG hsG hr_dist hs_dist ht
  exact lune_prop_part_III L hδ0 hδpi htG ht_dist

/-- In a spherical lune of thickness $2\pi / 3 \in (\pi / 2, \pi)$, choosing $t \in rs$ strictly
away from $g$ ($t \ne g$, $t' \ne h$) and $l = h \in ht'$ yields equality $|tl| = |th|$ rather than
strict inequality $|tl| > |th|$. -/
theorem lune_prop_part_III_strict_gt_counterexample :
    ∃ (L : SphericalLune) (r s t l : S2),
      Real.pi / 2 < L.thickness ∧ L.thickness < Real.pi ∧ L.thickness = 2 * Real.pi / 3 ∧
      r ∈ L.semicircleG ∧ s ∈ L.semicircleG ∧ r ≠ s ∧
      Metric.sphericalDist L.centerG_arc r = phi L.thickness ∧
      Metric.sphericalDist L.centerG_arc s = phi L.thickness ∧
      t ∈ sphericalArc r s ∧ t ≠ L.centerG_arc ∧
      luneOrthProj L t ≠ L.centerH_arc ∧
      l ∈ sphericalArc L.centerH_arc (luneOrthProj L t) ∧
      ¬ (Metric.sphericalDist t L.centerH_arc < Metric.sphericalDist t l) := by
  let cG : S2 := mkS2 1 0 0 (by norm_num)
  let cH : S2 := mkS2 (1 / 2) (Real.sqrt 3 / 2) 0 (by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linarith)
  have hc_ne : cG ≠ cH := fun h ↦ by
    have h0 := congrArg (fun x : S2 ↦ (x : E3) 0) h
    simp [cG, cH, coe_mkS2] at h0
  have hc_neg : cG ≠ -cH := fun h ↦ by
    have h0 := congrArg (fun x : S2 ↦ (x : E3) 0) h
    simp [cG, cH, coe_mkS2] at h0
    norm_num at h0
  let L : SphericalLune := ⟨cG, cH, hc_ne, hc_neg⟩
  have hδ_eq : L.thickness = 2 * Real.pi / 3 := by
    rw [SphericalLune.thickness_def, Metric.sphericalDist_def]
    have hdot : ⟪(cG : E3), (cH : E3)⟫ = 1 / 2 := by
      rw [inner_E3]
      simp [cG, cH, coe_mkS2]
    change Real.pi - Real.arccos ⟪(cG : E3), (cH : E3)⟫ = 2 * Real.pi / 3
    rw [hdot, ← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    ring
  have hδ0 : Real.pi / 2 < L.thickness := by rw [hδ_eq]; linarith [Real.pi_pos]
  have hδpi : L.thickness < Real.pi := by rw [hδ_eq]; linarith [Real.pi_pos]
  have hφ_mem := phi_mem_Ioo hδ0 hδpi
  have hcos_pos : 0 < Real.cos (phi L.thickness) := cos_phi_pos hδ0 hδpi
  have hsin_pos : 0 < Real.sin (phi L.thickness) := sin_phi_pos hδ0 hδpi
  let g₀ : S2 := mkS2 0 1 0 (by norm_num)
  have hg_coe : (L.centerG_arc : E3) = (g₀ : E3) := by
    rw [SphericalLune.centerG_arc_def]
    dsimp only
    change ‖(cH : E3) - ⟪(cG : E3), (cH : E3)⟫ • (cG : E3)‖⁻¹ •
      ((cH : E3) - ⟪(cG : E3), (cH : E3)⟫ • (cG : E3)) = (g₀ : E3)
    have hdot : ⟪(cG : E3), (cH : E3)⟫ = 1 / 2 := by
      rw [inner_E3]
      simp [cG, cH, coe_mkS2]
    have hv_eq : (cH : E3) - ⟪(cG : E3), (cH : E3)⟫ • (cG : E3) =
        (Real.sqrt 3 / 2) • (g₀ : E3) := by
      rw [hdot]
      ext i
      fin_cases i <;> simp [cG, cH, g₀, coe_mkS2]
    have hs_pos : 0 < Real.sqrt 3 / 2 := by positivity
    rw [hv_eq, norm_smul, Real.norm_of_nonneg hs_pos.le, norm_eq_of_mem_sphere g₀, mul_one,
      smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
  have hh_coe2 : (L.centerH_arc : E3) 2 = 0 := by
    rw [SphericalLune.centerH_arc_def]
    dsimp only
    change let v : E3 := (cG : E3) - ⟪(cH : E3), (cG : E3)⟫ • (cH : E3); (‖v‖⁻¹ • v) 2 = 0
    simp [cG, cH, coe_mkS2]
  let r : S2 := mkS2 0 (Real.cos (phi L.thickness)) (Real.sin (phi L.thickness)) (by
    linarith [Real.sin_sq_add_cos_sq (phi L.thickness)])
  let s : S2 := mkS2 0 (Real.cos (phi L.thickness)) (-Real.sin (phi L.thickness)) (by
    linarith [Real.sin_sq_add_cos_sq (phi L.thickness)])
  have hrG : r ∈ L.semicircleG := by
    rw [SphericalLune.mem_semicircleG_iff, inner_E3, inner_E3]
    change (r : E3) 0 * (cG : E3) 0 + (r : E3) 1 * (cG : E3) 1 + (r : E3) 2 * (cG : E3) 2 = 0 ∧
      0 ≤ (cH : E3) 0 * (r : E3) 0 + (cH : E3) 1 * (r : E3) 1 + (cH : E3) 2 * (r : E3) 2
    simp only [r, cG, cH, coe_mkS2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_one, mul_zero, zero_mul, add_zero, zero_add]
    exact ⟨trivial, by positivity⟩
  have hsG : s ∈ L.semicircleG := by
    rw [SphericalLune.mem_semicircleG_iff, inner_E3, inner_E3]
    change (s : E3) 0 * (cG : E3) 0 + (s : E3) 1 * (cG : E3) 1 + (s : E3) 2 * (cG : E3) 2 = 0 ∧
      0 ≤ (cH : E3) 0 * (s : E3) 0 + (cH : E3) 1 * (s : E3) 1 + (cH : E3) 2 * (s : E3) 2
    simp only [s, cG, cH, coe_mkS2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_one, mul_zero, zero_mul, add_zero, zero_add]
    exact ⟨trivial, by positivity⟩
  have hrs : r ≠ s := fun h ↦ by
    have h2 := congrArg (fun x : S2 ↦ (x : E3) 2) h
    simp [r, s, coe_mkS2] at h2
    linarith
  have hr_neg_s : r ≠ -s := fun h ↦ by
    have h1 := congrArg (fun x : S2 ↦ (x : E3) 1) h
    simp [r, s, coe_mkS2] at h1
    linarith
  have hr_dist : Metric.sphericalDist L.centerG_arc r = phi L.thickness := by
    rw [Metric.sphericalDist_def, hg_coe]
    have hdot : ⟪(g₀ : E3), (r : E3)⟫ = Real.cos (phi L.thickness) := by
      rw [inner_E3]
      simp [g₀, r, coe_mkS2]
    rw [hdot, Real.arccos_cos (by linarith [hφ_mem.1, Real.pi_pos])
      (by linarith [hφ_mem.2, Real.pi_pos])]
  have hs_dist : Metric.sphericalDist L.centerG_arc s = phi L.thickness := by
    rw [Metric.sphericalDist_def, hg_coe]
    have hdot : ⟪(g₀ : E3), (s : E3)⟫ = Real.cos (phi L.thickness) := by
      rw [inner_E3]
      simp [g₀, s, coe_mkS2]
    rw [hdot, Real.arccos_cos (by linarith [hφ_mem.1, Real.pi_pos])
      (by linarith [hφ_mem.2, Real.pi_pos])]
  have hr_ne_g : r ≠ L.centerG_arc := fun h ↦ by
    have h2 := congrArg (fun x : S2 ↦ (x : E3) 2) h
    rw [hg_coe] at h2
    simp [r, g₀, coe_mkS2] at h2
    linarith
  have ht'_coe2_neg : (luneOrthProj L r : E3) 2 < 0 := by
    rw [luneOrthProj_def]
    dsimp only
    set v : E3 := -(r : E3) + ⟪(r : E3), (L.centerH : E3)⟫ • (L.centerH : E3)
    have hv2 : v 2 = -Real.sin (phi L.thickness) := by
      dsimp only [v]
      change -((r : E3) 2) + ⟪(r : E3), (cH : E3)⟫ * (cH : E3) 2 = -Real.sin (phi L.thickness)
      simp [r, cH, coe_mkS2]
    have hv_ne : v ≠ 0 := fun h ↦ by
      have h2 := congrArg (fun z : E3 ↦ z 2) h
      rw [hv2, PiLp.zero_apply] at h2
      linarith
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    rw [dite_eq_right hv_ne]
    change ‖v‖⁻¹ * v 2 < 0
    rw [hv2]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hv_pos) (neg_neg_of_pos hsin_pos)
  have ht'_ne_h : luneOrthProj L r ≠ L.centerH_arc := fun h ↦ by
    have h2 := congrArg (fun x : S2 ↦ (x : E3) 2) h
    rw [hh_coe2] at h2
    linarith
  have hh_ne_neg_t' : L.centerH_arc ≠ -luneOrthProj L r := fun h ↦ by
    have h2 := congrArg (fun x : S2 ↦ (x : E3) 2) h
    rw [coe_neg_sphere, PiLp.neg_apply, hh_coe2] at h2
    linarith
  refine ⟨L, r, s, r, L.centerH_arc, hδ0, hδpi, hδ_eq, hrG, hsG, hrs, hr_dist, hs_dist,
    left_mem_sphericalArc hr_neg_s, hr_ne_g, ht'_ne_h, left_mem_sphericalArc hh_ne_neg_t',
    lt_irrefl _⟩

end PropositionAndClaim

end Papers.arxiv_2412_12388
