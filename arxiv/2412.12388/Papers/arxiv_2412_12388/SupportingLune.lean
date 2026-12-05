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

public import Papers.arxiv_2412_12388.Defs

/-!
# Diametral Pairs and Supporting Lunes of Spherical Convex Bodies (`arXiv:2412.12388` Section 4)

Opening geometric reductions of Section 4 of Marek Lassak (`arXiv:2412.12388`): every spherical
convex body $C \subset S^2$ attains its diameter $\delta \in (0, \pi)$ on a pair of boundary points
$g, j \in \mathrm{bd}(C)$, and when $\delta \in (\pi / 2, \pi)$ the two supporting hemispheres
centered orthogonal to $gj$ at $g$ and $j$ enclose $C$ in a spherical lune $L$ of thickness
$\delta$ with semicircle centers $g$ and $j$.

## Main declarations

- `Papers.arxiv_2412_12388.diam_attained_of_isSphericalConvexBody`: compactness attains
  $\mathrm{diam}(C)$ at a pair $g, j \in C$.
- `Papers.arxiv_2412_12388.sphericalDiam_mem_Ioo_of_isSphericalConvexBody`: every spherical convex
  body has diameter strictly in $(0, \pi)$.
- `Papers.arxiv_2412_12388.diam_pair_mem_frontier_of_isSphericalConvexBody`: any diametral pair
  $g, j \in C$ lies on the boundary $\mathrm{bd}(C) = \mathrm{frontier}\;C$.
- `Papers.arxiv_2412_12388.exists_supportingLune_of_diam_pair`: supporting lune $L$ of thickness
  $\mathrm{diam}(C)$ containing $C$ with `L.centerG_arc = g` and `L.centerH_arc = j`.

## Source correspondence

- `SphericalQuadrilateralJUNE25h++.TEX`, Section 4 (opening paragraphs of the proof of Theorem 2,
  lines 298–305), `arXiv:2412.12388` (dated `2025-06-26`).
-/

public section

namespace Papers.arxiv_2412_12388

open Real Set
open scoped RealInnerProductSpace

private lemma sphericalDist_eq_pi_iff (p q : S2) :
    Metric.sphericalDist p q = Real.pi ↔ p = -q := by
  rw [Metric.sphericalDist_def, Metric.arccos_inner_eq_pi_iff]

private lemma sphericalDist_le_iff_cos_le {p q : S2} {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    Metric.sphericalDist p q ≤ r ↔ Real.cos r ≤ ⟪(p : E3), (q : E3)⟫ := by
  rw [← Metric.cos_sphericalDist p q]
  exact ⟨fun h ↦ Real.cos_le_cos_of_nonneg_of_le_pi (Metric.sphericalDist_nonneg p q) hrpi h,
    fun h ↦ (Real.strictAntiOn_cos.le_iff_ge ⟨hr0, hrpi⟩
      ⟨Metric.sphericalDist_nonneg p q, Metric.sphericalDist_le_pi p q⟩).mp h⟩

private lemma exists_ortho_S2 (p : S2) : ∃ u : S2, ⟪(p : E3), (u : E3)⟫ = 0 := by
  by_cases h01 : (p : E3) 0 = 0 ∧ (p : E3) 1 = 0
  · refine ⟨mkS2 1 0 0 (by norm_num), ?_⟩
    rw [inner_E3, coe_mkS2, h01.1, h01.2]; simp
  · let v : E3 := WithLp.toLp 2 ![-(p : E3) 1, (p : E3) 0, 0]
    have hv_norm_sq : ‖v‖ ^ 2 = (p : E3) 0 ^ 2 + (p : E3) 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_E3]
      simp [v]; ring
    have hv_pos : 0 < ‖v‖ := by
      refine norm_pos_iff.mpr (fun hv0 ↦ h01 ?_)
      rw [hv0, norm_zero] at hv_norm_sq
      exact ⟨by nlinarith, by nlinarith⟩
    refine ⟨⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']⟩, ?_⟩
    change ⟪(p : E3), ‖v‖⁻¹ • v⟫ = 0
    have hdot : ⟪(p : E3), v⟫ = 0 := by
      rw [inner_E3]
      change (p : E3) 0 * (-(p : E3) 1) + (p : E3) 1 * (p : E3) 0 + (p : E3) 2 * 0 = 0
      ring
    rw [real_inner_smul_right, hdot, mul_zero]

/-- Compactness argument: every spherical convex body $C \subset S^2$ is nonempty and compact,
and its diameter is attained by a pair of points $g, j \in C$. -/
theorem diam_attained_of_isSphericalConvexBody {C : Set S2} (hC : IsSphericalConvexBody C) :
    ∃ g ∈ C, ∃ j ∈ C, Metric.sphericalDist g j = sphericalDiam C := by
  have hC_compact : IsCompact C := hC.isCompact
  have hC_ne : C.Nonempty := hC.nonempty
  have hCC_compact : IsCompact (C ×ˢ C) := hC_compact.prod hC_compact
  have hCC_ne : (C ×ˢ C).Nonempty := hC_ne.prod hC_ne
  obtain ⟨⟨g, j⟩, ⟨hg, hj⟩, hmax⟩ :=
    IsCompact.exists_isMaxOn (f := fun pq : S2 × S2 ↦ Metric.sphericalDist pq.1 pq.2)
      hCC_compact hCC_ne Metric.continuous_sphericalDist.continuousOn
  have hmax' : ∀ p ∈ C, ∀ q ∈ C, Metric.sphericalDist p q ≤ Metric.sphericalDist g j := by
    intro p hp q hq
    exact hmax (⟨hp, hq⟩ : (p, q) ∈ C ×ˢ C)
  refine ⟨g, hg, j, hj, le_antisymm (sphericalDist_le_sphericalDiam hg hj)
    (sphericalDiam_le hC_ne hmax')⟩

/-- Every spherical convex body $C \subset S^2$ has intrinsic diameter strictly in $(0, \pi)$. -/
theorem sphericalDiam_mem_Ioo_of_isSphericalConvexBody {C : Set S2}
    (hC : IsSphericalConvexBody C) :
    sphericalDiam C ∈ Ioo 0 Real.pi := by
  have hC_body := isSphericalConvexBody_iff.mp hC
  have hC_conv := isSphericalConvex_iff.mp hC_body.2.1
  constructor
  · obtain ⟨p, hp_int⟩ := hC_body.2.2
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
    obtain ⟨u, hpu⟩ := exists_ortho_S2 p
    set θ := min (Real.pi / 4) (r / 2)
    have hθ_pos : 0 < θ := lt_min (by linarith [Real.pi_pos]) (by positivity)
    have hθ_le_pi4 : θ ≤ Real.pi / 4 := min_le_left _ _
    have hθ_lt_r : θ < r := (min_le_right _ _).trans_lt (by linarith)
    have hp1 : ⟪(p : E3), (p : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
    have hu1 : ⟪(u : E3), (u : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]
    have hup : ⟪(u : E3), (p : E3)⟫ = 0 := by rw [real_inner_comm]; exact hpu
    let q : S2 := ⟨Real.cos θ • (p : E3) + Real.sin θ • (u : E3),
      mem_sphere_zero_iff_norm.mpr <| by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [one_pow, ← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hp1, hu1, hpu, hup]
        linarith [Real.sin_sq_add_cos_sq θ]⟩
    have hdist_qp : dist q p < r := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have hsq : ‖(q : E3) - (p : E3)‖ ^ 2 ≤ θ ^ 2 := by
        have h1 : ‖(q : E3) - (p : E3)‖ ^ 2 = 2 * (1 - Real.cos θ) := by
          rw [norm_sub_sq_real, norm_eq_of_mem_sphere q, norm_eq_of_mem_sphere p]
          have hqp : ⟪(q : E3), (p : E3)⟫ = Real.cos θ := by
            change ⟪Real.cos θ • (p : E3) + Real.sin θ • (u : E3), (p : E3)⟫ = Real.cos θ
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hp1, hup]
            ring
          rw [hqp]; ring
        have h2 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
          have hc := Real.cos_two_mul (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at hc
          linarith [Real.sin_sq_add_cos_sq (θ / 2)]
        have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by positivity)
        have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        rw [h1, h2]
        nlinarith
      have hle : ‖(q : E3) - (p : E3)‖ ≤ θ :=
        (sq_le_sq₀ (norm_nonneg _) hθ_pos.le).mp hsq
      exact hle.trans_lt hθ_lt_r
    have hqC : q ∈ C := hball (Metric.mem_ball.mpr hdist_qp)
    have hpC : p ∈ C := interior_subset hp_int
    have hpq_dist : Metric.sphericalDist p q = θ := by
      rw [Metric.sphericalDist_def]
      have hdot : ⟪(p : E3), (q : E3)⟫ = Real.cos θ := by
        change ⟪(p : E3), Real.cos θ • (p : E3) + Real.sin θ • (u : E3)⟫ = Real.cos θ
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hp1, hpu]
        ring
      rw [hdot, Real.arccos_cos hθ_pos.le (by linarith [Real.pi_pos])]
    exact hθ_pos.trans_le (hpq_dist ▸ sphericalDist_le_sphericalDiam hpC hqC)
  · obtain ⟨g, hg, j, hj, hgj⟩ := diam_attained_of_isSphericalConvexBody hC
    rw [← hgj]
    refine lt_of_le_of_ne (Metric.sphericalDist_le_pi g j) (mt (sphericalDist_eq_pi_iff g j).mp ?_)
    intro hneg
    exact hC_conv.1 (-j) (hneg ▸ hg) (by simpa using hj)

/-- Every diametral pair $g, j \in C$ of a spherical convex body $C \subset S^2$ lies on the
topological boundary $\mathrm{frontier}\;C$. -/
theorem diam_pair_mem_frontier_of_isSphericalConvexBody {C : Set S2}
    (hC : IsSphericalConvexBody C) {g j : S2}
    (hg : g ∈ C) (hj : j ∈ C) (hgj : Metric.sphericalDist g j = sphericalDiam C) :
    g ∈ frontier C ∧ j ∈ frontier C := by
  have hδ_mem := sphericalDiam_mem_Ioo_of_isSphericalConvexBody hC
  have hclosed : IsClosed C := (isSphericalConvexBody_iff.mp hC).1
  have h_not_int : ∀ {x y : S2}, x ∈ C → y ∈ C → Metric.sphericalDist x y = sphericalDiam C →
      x ∈ frontier C := by
    intro x y hx hy hxy
    rw [frontier, hclosed.closure_eq, mem_sdiff]
    refine ⟨hx, fun hx_int ↦ ?_⟩
    set δ := sphericalDiam C
    have hδ0 : 0 < δ := hδ_mem.1
    have hδpi : δ < Real.pi := hδ_mem.2
    have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδpi
    have hcos_xy : ⟪(x : E3), (y : E3)⟫ = Real.cos δ := by
      rw [← Metric.cos_sphericalDist x y, hxy]
    have hx1 : ⟪(x : E3), (x : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
    have hy1 : ⟪(y : E3), (y : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y, one_pow]
    set w : E3 := -(y : E3) + Real.cos δ • (x : E3)
    have hw_norm : ‖w‖ = Real.sin δ := by
      refine (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).mp ?_
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [w]
      have hyx : ⟪(y : E3), (x : E3)⟫ = Real.cos δ := by rw [real_inner_comm]; exact hcos_xy
      simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
        real_inner_smul_left, real_inner_smul_right, hx1, hy1, hcos_xy, hyx]
      linarith [Real.sin_sq_add_cos_sq δ]
    let u : S2 := ⟨(Real.sin δ)⁻¹ • w, mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le), hw_norm,
        inv_mul_cancel₀ hsin_pos.ne']⟩
    have hxu : ⟪(x : E3), (u : E3)⟫ = 0 := by
      change ⟪(x : E3), (Real.sin δ)⁻¹ • w⟫ = 0
      dsimp only [w]
      rw [real_inner_smul_right, inner_add_right, inner_neg_right, real_inner_smul_right,
        hcos_xy, hx1]
      ring
    have hux : ⟪(u : E3), (x : E3)⟫ = 0 := by rw [real_inner_comm]; exact hxu
    have hu1 : ⟪(u : E3), (u : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]
    have huy : ⟪(u : E3), (y : E3)⟫ = -Real.sin δ := by
      change ⟪(Real.sin δ)⁻¹ • w, (y : E3)⟫ = -Real.sin δ
      dsimp only [w]
      rw [real_inner_smul_left, inner_add_left, inner_neg_left, real_inner_smul_left,
        hy1, hcos_xy, inv_mul_eq_iff_eq_mul₀ hsin_pos.ne']
      linarith [Real.sin_sq_add_cos_sq δ]
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
    set θ := min ((Real.pi - δ) / 2) (r / 2)
    have hθ_pos : 0 < θ := lt_min (by linarith) (by positivity)
    have hθ_lt_rem : θ < Real.pi - δ := (min_le_left _ _).trans_lt (by linarith)
    have hθ_lt_r : θ < r := (min_le_right _ _).trans_lt (by linarith)
    let p : S2 := ⟨Real.cos θ • (x : E3) + Real.sin θ • (u : E3),
      mem_sphere_zero_iff_norm.mpr <| by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [one_pow, ← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hx1, hu1, hxu, hux]
        linarith [Real.sin_sq_add_cos_sq θ]⟩
    have hp_dist_x : dist p x < r := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have hsq : ‖(p : E3) - (x : E3)‖ ^ 2 ≤ θ ^ 2 := by
        have h1 : ‖(p : E3) - (x : E3)‖ ^ 2 = 2 * (1 - Real.cos θ) := by
          rw [norm_sub_sq_real, norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere x]
          have hpx : ⟪(p : E3), (x : E3)⟫ = Real.cos θ := by
            change ⟪Real.cos θ • (x : E3) + Real.sin θ • (u : E3), (x : E3)⟫ = Real.cos θ
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx1, hux]
            ring
          rw [hpx]; ring
        have h2 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
          have hc := Real.cos_two_mul (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at hc
          linarith [Real.sin_sq_add_cos_sq (θ / 2)]
        have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by positivity)
        have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        rw [h1, h2]; nlinarith
      exact ((sq_le_sq₀ (norm_nonneg _) hθ_pos.le).mp hsq).trans_lt hθ_lt_r
    have hpC : p ∈ C := hball (Metric.mem_ball.mpr hp_dist_x)
    have hpy_dist : Metric.sphericalDist p y = δ + θ := by
      rw [Metric.sphericalDist_def]
      have hdot : ⟪(p : E3), (y : E3)⟫ = Real.cos (δ + θ) := by
        change ⟪Real.cos θ • (x : E3) + Real.sin θ • (u : E3), (y : E3)⟫ = Real.cos (δ + θ)
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hcos_xy, huy,
          Real.cos_add]
        ring
      rw [hdot, Real.arccos_cos (by linarith) (by linarith)]
    have hle := sphericalDist_le_sphericalDiam hpC hy
    linarith
  exact ⟨h_not_int hg hj hgj,
    h_not_int hj hg (by rw [Metric.sphericalDist_comm]; exact hgj)⟩

private lemma mem_supportingHemisphere_of_diam_pair {C : Set S2} (hC : IsSphericalConvexBody C)
    {g j : S2} (hg : g ∈ C) (hj : j ∈ C) (hgj : Metric.sphericalDist g j = sphericalDiam C)
    (hδ0 : Real.pi / 2 < sphericalDiam C) (hδpi : sphericalDiam C < Real.pi)
    {x : S2} (hx : x ∈ C) :
    Real.cos (sphericalDiam C) * ⟪(x : E3), (g : E3)⟫ ≤ ⟪(x : E3), (j : E3)⟫ := by
  set δ := sphericalDiam C
  by_contra hlt; push Not at hlt
  have hcosδ_neg : Real.cos δ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hδ0 (by linarith [Real.pi_pos])
  have hxg : x ≠ g := by
    intro heq
    have h1 : ⟪(x : E3), (g : E3)⟫ = 1 := by
      rw [heq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere g, one_pow]
    have hgj_cos : ⟪(x : E3), (j : E3)⟫ = Real.cos δ := by
      rw [heq, ← Metric.cos_sphericalDist g j, hgj]
    rw [h1, hgj_cos, mul_one] at hlt
    exact lt_irrefl _ hlt
  have hx_neg_g : g ≠ -x := by
    intro hneg
    have hdist_pi : Metric.sphericalDist g x = Real.pi := (sphericalDist_eq_pi_iff g x).mpr hneg
    have hle : Metric.sphericalDist g x ≤ δ := sphericalDist_le_sphericalDiam hg hx
    linarith
  set θ := Metric.sphericalDist g x
  have hθ0 : 0 < θ := lt_of_le_of_ne (Metric.sphericalDist_nonneg g x)
    (fun h0 ↦ hxg ((Metric.sphericalDist_eq_zero_iff g x).mp h0.symm).symm)
  have hθpi : θ < Real.pi :=
    lt_of_le_of_ne (Metric.sphericalDist_le_pi g x) (mt (sphericalDist_eq_pi_iff g x).mp hx_neg_g)
  have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hcosθ : Real.cos θ = ⟪(g : E3), (x : E3)⟫ := Metric.cos_sphericalDist g x
  have hcosδ : Real.cos δ = ⟪(g : E3), (j : E3)⟫ := by rw [← hgj, Metric.cos_sphericalDist]
  set A := Real.cos δ * ⟪(x : E3), (g : E3)⟫ - ⟪(x : E3), (j : E3)⟫
  have hA_pos : 0 < A := sub_pos.mpr hlt
  set B := Real.sin θ * (-Real.cos δ)
  have hB_pos : 0 < B := mul_pos hsinθ_pos (neg_pos.mpr hcosδ_neg)
  set t := min (1 / 2 : ℝ) (A / (2 * θ * (B + A)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hA_pos (by positivity))
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_bound : t ≤ A / (2 * θ * (B + A)) := min_le_right _ _
  have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht_pos.le, by linarith⟩
  set p := Metric.slerp g x t
  have hp_arc : p ∈ sphericalArc g x := (mem_sphericalArc_iff hx_neg_g).mpr ⟨t, ht_mem, rfl⟩
  have hC_conv := isSphericalConvex_iff.mp (isSphericalConvexBody_iff.mp hC).2.1
  have hpC : p ∈ C := hC_conv.2 g hg x hx hp_arc
  have hp_dist : Metric.sphericalDist p j ≤ δ := sphericalDist_le_sphericalDiam hpC hj
  have hp_cos : Real.cos δ ≤ ⟪(p : E3), (j : E3)⟫ := by
    have h0 : 0 ≤ δ := by linarith [hδ0, Real.pi_pos]
    exact (sphericalDist_le_iff_cos_le h0 hδpi.le).mp hp_dist
  have hp_coe : (p : E3) = Metric.slerpCoeff₀ θ t • (g : E3) +
      Metric.slerpCoeff₁ θ t • (x : E3) := by
    have hθ_eq : Real.arccos ⟪(g : E3), (x : E3)⟫ = θ := (Metric.sphericalDist_def g x).symm
    rw [← hθ_eq]
    exact Metric.coe_slerp_of_ne_neg hx_neg_g t
  have hc0 : Metric.slerpCoeff₀ θ t = Real.sin ((1 - t) * θ) / Real.sin θ :=
    Metric.slerpCoeff₀_eq_sin_div hθ0.ne' t
  have hc1 : Metric.slerpCoeff₁ θ t = Real.sin (t * θ) / Real.sin θ :=
    Metric.slerpCoeff₁_eq_sin_div hθ0.ne' t
  have hpj : ⟪(p : E3), (j : E3)⟫ =
      (Real.sin ((1 - t) * θ) * Real.cos δ + Real.sin (t * θ) * ⟪(x : E3), (j : E3)⟫) /
        Real.sin θ := by
    rw [hp_coe, inner_add_left, real_inner_smul_left, real_inner_smul_left, hc0, hc1, ← hcosδ]
    ring
  set α := t * θ / 2
  have hα_pos : 0 < α := by positivity
  have hα_lt_pi4 : α < Real.pi / 4 := by
    have h1 : t * θ ≤ (1 / 2) * θ := mul_le_mul_of_nonneg_right ht_le_half hθ0.le
    dsimp only [α]
    linarith [hθpi]
  have hsin_α_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  have hcos_α_gt : 1 / 2 < Real.cos α := by
    have hpi3 : (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
    rw [hpi3]
    exact Real.strictAntiOn_cos ⟨hα_pos.le, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hsin_α_le : Real.sin α ≤ α := Real.sin_le hα_pos.le
  have hα_le : α ≤ A / (4 * (B + A)) := by
    have h1 : t * θ ≤ A / (2 * (B + A)) := by
      have hpos : 0 < 2 * θ * (B + A) := by positivity
      have h2 := (le_div_iff₀ hpos).mp ht_le_bound
      rw [le_div_iff₀ (by positivity : 0 < 2 * (B + A))]
      linarith
    calc α = (t * θ) / 2 := rfl
      _ ≤ (A / (2 * (B + A))) / 2 := by linarith
      _ = A / (4 * (B + A)) := by field_simp [show B + A ≠ 0 by positivity]; ring
  have hBA : B * Real.sin α - A * Real.cos α < 0 := by
    have h1 : B * Real.sin α ≤ B * (A / (4 * (B + A))) :=
      mul_le_mul_of_nonneg_left (hsin_α_le.trans hα_le) hB_pos.le
    have h2 : B * (A / (4 * (B + A))) < A / 4 := by
      have : B / (B + A) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      calc B * (A / (4 * (B + A))) = (A / 4) * (B / (B + A)) := by
            field_simp [show B + A ≠ 0 by positivity]
        _ < (A / 4) * 1 := mul_lt_mul_of_pos_left this (by positivity)
        _ = A / 4 := mul_one _
    have h3 : A / 2 < A * Real.cos α := by
      calc A / 2 = A * (1 / 2) := by ring
        _ < A * Real.cos α := mul_lt_mul_of_pos_left hcos_α_gt hA_pos
    linarith [hA_pos]
  have hdiff : Real.sin θ * (⟪(p : E3), (j : E3)⟫ - Real.cos δ) =
      2 * Real.sin α * (B * Real.sin α - A * Real.cos α) := by
    rw [hpj]
    have hsin_sub : Real.sin ((1 - t) * θ) =
        Real.sin θ * Real.cos (t * θ) - Real.cos θ * Real.sin (t * θ) := by
      rw [show (1 - t) * θ = θ - t * θ by ring, Real.sin_sub]
    have hcos_2α : Real.cos (t * θ) - 1 = -2 * Real.sin α ^ 2 := by
      have h := Real.cos_two_mul α
      rw [show 2 * α = t * θ by ring] at h
      linarith [Real.sin_sq_add_cos_sq α]
    have hsin_2α : Real.sin (t * θ) = 2 * Real.sin α * Real.cos α := by
      have h := Real.sin_two_mul α
      rw [show 2 * α = t * θ by ring] at h
      exact h
    have hx_comm : ⟪(g : E3), (x : E3)⟫ = ⟪(x : E3), (g : E3)⟫ := real_inner_comm _ _
    field_simp [hsinθ_pos.ne']
    rw [hsin_sub, hsin_2α]
    have hcos_tθ : Real.cos (t * θ) = 1 - 2 * Real.sin α ^ 2 := by linarith [hcos_2α]
    rw [hcos_tθ, hcosθ, hx_comm]
    dsimp only [A, B]
    ring
  have hneg_prod : Real.sin θ * (⟪(p : E3), (j : E3)⟫ - Real.cos δ) < 0 := by
    rw [hdiff]
    exact mul_neg_of_pos_of_neg (by positivity) hBA
  have hlt_cos : ⟪(p : E3), (j : E3)⟫ < Real.cos δ := by
    nlinarith
  linarith

/-- Given a spherical convex body $C$ of diameter $\delta \in (\pi / 2, \pi)$ and a diametral
pair $g, j \in C$, there exists a spherical lune $L$ of thickness $\delta$ containing $C$ with
`L.centerG_arc = g` and `L.centerH_arc = j`. -/
theorem exists_supportingLune_of_diam_pair {C : Set S2} (hC : IsSphericalConvexBody C)
    {g j : S2} (hg : g ∈ C) (hj : j ∈ C) (hgj : Metric.sphericalDist g j = sphericalDiam C)
    (hδ0 : Real.pi / 2 < sphericalDiam C) (hδpi : sphericalDiam C < Real.pi) :
    ∃ L : SphericalLune,
      L.thickness = sphericalDiam C ∧
      L.centerG_arc = g ∧
      L.centerH_arc = j ∧
      C ⊆ L.toSet := by
  set δ := sphericalDiam C
  have hδ_pos : 0 < δ := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδpi
  have hcos_gj : ⟪(g : E3), (j : E3)⟫ = Real.cos δ := by rw [← hgj, Metric.cos_sphericalDist]
  have hcos_jg : ⟪(j : E3), (g : E3)⟫ = Real.cos δ := by rw [real_inner_comm, hcos_gj]
  have hg1 : ⟪(g : E3), (g : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere g, one_pow]
  have hj1 : ⟪(j : E3), (j : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere j, one_pow]
  let cG : S2 := ⟨(Real.sin δ)⁻¹ • ((j : E3) - Real.cos δ • (g : E3)),
    mem_sphere_zero_iff_norm.mpr <| by
      have hnorm_sq : ‖(j : E3) - Real.cos δ • (g : E3)‖ ^ 2 = Real.sin δ ^ 2 := by
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere j, norm_smul, Real.norm_eq_abs,
          norm_eq_of_mem_sphere g, mul_one, one_pow, sq_abs, inner_smul_right, hcos_jg]
        linarith [Real.sin_sq_add_cos_sq δ]
      have hnorm : ‖(j : E3) - Real.cos δ • (g : E3)‖ = Real.sin δ :=
        (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).mp hnorm_sq
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le), hnorm,
        inv_mul_cancel₀ hsin_pos.ne']⟩
  let cH : S2 := ⟨(Real.sin δ)⁻¹ • ((g : E3) - Real.cos δ • (j : E3)),
    mem_sphere_zero_iff_norm.mpr <| by
      have hnorm_sq : ‖(g : E3) - Real.cos δ • (j : E3)‖ ^ 2 = Real.sin δ ^ 2 := by
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere g, norm_smul, Real.norm_eq_abs,
          norm_eq_of_mem_sphere j, mul_one, one_pow, sq_abs, inner_smul_right, hcos_gj]
        linarith [Real.sin_sq_add_cos_sq δ]
      have hnorm : ‖(g : E3) - Real.cos δ • (j : E3)‖ = Real.sin δ :=
        (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).mp hnorm_sq
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le), hnorm,
        inv_mul_cancel₀ hsin_pos.ne']⟩
  have hdot_cG_cH : ⟪(cG : E3), (cH : E3)⟫ = -Real.cos δ := by
    change ⟪(Real.sin δ)⁻¹ • ((j : E3) - Real.cos δ • (g : E3)),
      (Real.sin δ)⁻¹ • ((g : E3) - Real.cos δ • (j : E3))⟫ = -Real.cos δ
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, hcos_jg, hj1, hg1, hcos_gj]
    have hsc := Real.sin_sq_add_cos_sq δ
    field_simp [hsin_pos.ne']
    rw [show Real.cos δ ^ 2 = 1 - Real.sin δ ^ 2 by linarith [hsc]]
    ring
  have hcos_neg : Real.cos δ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hδ0 (by linarith [Real.pi_pos])
  have hcos_gt : -1 < Real.cos δ := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨by linarith [hδ0, Real.pi_pos], hδpi.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hδpi
  have hne : cG ≠ cH := by
    intro heq
    have h1 : ⟪(cG : E3), (cH : E3)⟫ = 1 := by
      rw [heq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere cH, one_pow]
    linarith
  have hneg : cG ≠ -cH := by
    intro heq
    have h1 : ⟪(cG : E3), (cH : E3)⟫ = -1 := by
      rw [heq, coe_neg_sphere, inner_neg_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere cH, one_pow]
    linarith
  let L : SphericalLune := ⟨cG, cH, hne, hneg⟩
  have hL_thick : L.thickness = δ := by
    rw [SphericalLune.thickness_def, Metric.sphericalDist_def]
    change Real.pi - Real.arccos ⟪(cG : E3), (cH : E3)⟫ = δ
    rw [hdot_cG_cH, Real.arccos_neg, Real.arccos_cos hδ_pos.le hδpi.le]
    ring
  have hL_g : L.centerG_arc = g := by
    apply Subtype.ext
    rw [SphericalLune.centerG_arc_def]
    dsimp only
    change ‖(cH : E3) - ⟪(cG : E3), (cH : E3)⟫ • (cG : E3)‖⁻¹ •
      ((cH : E3) - ⟪(cG : E3), (cH : E3)⟫ • (cG : E3)) = (g : E3)
    have hvec : (cH : E3) - ⟪(cG : E3), (cH : E3)⟫ • (cG : E3) = Real.sin δ • (g : E3) := by
      rw [hdot_cG_cH]
      have hsc := Real.sin_sq_add_cos_sq δ
      ext i
      change ((Real.sin δ)⁻¹ * ((g : E3) i - Real.cos δ * (j : E3) i)) -
          (-Real.cos δ) * ((Real.sin δ)⁻¹ * ((j : E3) i - Real.cos δ * (g : E3) i)) =
        Real.sin δ * (g : E3) i
      field_simp [hsin_pos.ne']
      linear_combination -(g : E3) i * hsc
    rw [hvec, norm_smul, Real.norm_of_nonneg hsin_pos.le, norm_eq_of_mem_sphere g, mul_one,
      smul_smul, inv_mul_cancel₀ hsin_pos.ne', one_smul]
  have hL_j : L.centerH_arc = j := by
    apply Subtype.ext
    rw [SphericalLune.centerH_arc_def]
    dsimp only
    change ‖(cG : E3) - ⟪(cH : E3), (cG : E3)⟫ • (cH : E3)‖⁻¹ •
      ((cG : E3) - ⟪(cH : E3), (cG : E3)⟫ • (cH : E3)) = (j : E3)
    have hdot' : ⟪(cH : E3), (cG : E3)⟫ = -Real.cos δ := by
      rw [real_inner_comm]; exact hdot_cG_cH
    have hvec : (cG : E3) - ⟪(cH : E3), (cG : E3)⟫ • (cH : E3) = Real.sin δ • (j : E3) := by
      rw [hdot']
      have hsc := Real.sin_sq_add_cos_sq δ
      ext i
      change ((Real.sin δ)⁻¹ * ((j : E3) i - Real.cos δ * (g : E3) i)) -
          (-Real.cos δ) * ((Real.sin δ)⁻¹ * ((g : E3) i - Real.cos δ * (j : E3) i)) =
        Real.sin δ * (j : E3) i
      field_simp [hsin_pos.ne']
      linear_combination -(j : E3) i * hsc
    rw [hvec, norm_smul, Real.norm_of_nonneg hsin_pos.le, norm_eq_of_mem_sphere j, mul_one,
      smul_smul, inv_mul_cancel₀ hsin_pos.ne', one_smul]
  refine ⟨L, hL_thick, hL_g, hL_j, ?_⟩
  intro x hx
  rw [SphericalLune.mem_toSet_iff]
  constructor
  · rw [real_inner_comm]
    change 0 ≤ ⟪(x : E3), (Real.sin δ)⁻¹ • ((j : E3) - Real.cos δ • (g : E3))⟫
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right]
    have h1 := mem_supportingHemisphere_of_diam_pair hC hg hj hgj hδ0 hδpi hx
    exact mul_nonneg (inv_nonneg.mpr hsin_pos.le) (sub_nonneg.mpr h1)
  · rw [real_inner_comm]
    change 0 ≤ ⟪(x : E3), (Real.sin δ)⁻¹ • ((g : E3) - Real.cos δ • (j : E3))⟫
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right]
    have hgj' : Metric.sphericalDist j g = δ := by rw [Metric.sphericalDist_comm, hgj]
    have h1 := mem_supportingHemisphere_of_diam_pair hC hj hg hgj' hδ0 hδpi hx
    exact mul_nonneg (inv_nonneg.mpr hsin_pos.le) (sub_nonneg.mpr h1)

end Papers.arxiv_2412_12388
