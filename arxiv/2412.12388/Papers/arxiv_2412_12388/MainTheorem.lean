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

public import Papers.arxiv_2412_12388.LuneProposition
public import Papers.arxiv_2412_12388.LambertQuad
public import Papers.arxiv_2412_12388.SupportingLune

/-!
# Diameter of Extreme Points of Spherical Convex Bodies (`arXiv:2412.12388` Section 4)

Formalization of the main extreme-point diameter theorem of Marek Lassak (`arXiv:2412.12388`,
Section 4): for every spherical convex body $C \subset S^2$ of diameter $\delta \in (\pi / 2, \pi)$,
$$\mathrm{diam}(E(C)) \ge 2\varphi(\delta) =
  2\arccos\left(\frac{1}{4}\left(\cos\delta + \sqrt{\cos^2\delta + 8}\right)\right).$$
The proof follows Section 4's three-case analysis on the supporting lune $L$ of thickness $\delta$
around a diametral pair $(g, j)$, combining the lune distance and orthogonal-projection bounds of
Section 2 (`two_mul_phi_le_self`, `lune_prop_parts_I_II_and_claim`, `lune_prop_part_III`,
`sphericalDist_ge_min_of_mem_sphericalArc_lune_symm`, `cos_eq_of_phi`) with the spherical Lambert
quadrilateral trigonometric relations of Section 3 (`isConvexSphericalQuad_sphericalLambertModel`,
`sphericalLambertQuad_trig_relations`).

## Main declarations

- `Papers.arxiv_2412_12388.diam_sphericalExtremePoints_ge`: for every spherical convex body
  $C \subset S^2$ with $\mathrm{diam}(C) \in (\pi / 2, \pi)$,
  $2\varphi(\mathrm{diam}(C)) \le \mathrm{diam}(E(C))$.

## Source correspondence

- `SphericalQuadrilateralJUNE25h++.TEX`, Section 4 (Theorem 2, Cases 1–3, lines 284–500),
  `arXiv:2412.12388` (dated `2025-06-26`).
-/

public section

namespace Papers.arxiv_2412_12388

open Real Set InnerProductGeometry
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

/-! ### Model-lune boundary parametrizations and Section 4 case inequalities -/

private noncomputable def modelPointG (a : ℝ) : S2 :=
  mkS2 0 (Real.cos a) (Real.sin a) (by linarith [Real.sin_sq_add_cos_sq a])

private noncomputable def modelPointH (δ β : ℝ) : S2 :=
  mkS2 (Real.cos β * Real.sin δ) (Real.cos β * Real.cos δ) (Real.sin β) (by
    have h1 := Real.sin_sq_add_cos_sq δ
    have h2 := Real.sin_sq_add_cos_sq β
    calc (Real.cos β * Real.sin δ) ^ 2 + (Real.cos β * Real.cos δ) ^ 2 + Real.sin β ^ 2
        = Real.cos β ^ 2 * (Real.sin δ ^ 2 + Real.cos δ ^ 2) + Real.sin β ^ 2 := by ring
      _ = Real.cos β ^ 2 * 1 + Real.sin β ^ 2 := by rw [h1]
      _ = 1 := by linarith [h2])

private lemma modelPointG_coe (a : ℝ) :
    (modelPointG a : E3) = WithLp.toLp 2 ![0, Real.cos a, Real.sin a] :=
  coe_mkS2 _ _ _ _

private lemma modelPointH_coe (δ β : ℝ) :
    (modelPointH δ β : E3) =
      WithLp.toLp 2 ![Real.cos β * Real.sin δ, Real.cos β * Real.cos δ, Real.sin β] :=
  coe_mkS2 _ _ _ _

private lemma ext_E3 {u v : E3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma modelPointG_mem_semicircleG {δ a : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    (ha : a ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    modelPointG a ∈ (modelLune δ hδ0 hδpi).semicircleG := by
  obtain ⟨hcG, hcH, _, _⟩ := modelLune_centers hδ0 hδpi
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδpi
  have hcosa : 0 ≤ Real.cos a := Real.cos_nonneg_of_mem_Icc ha
  rw [SphericalLune.mem_semicircleG_iff]
  have h1 : ⟪(modelPointG a : E3), ((modelLune δ hδ0 hδpi).centerG : E3)⟫ = 0 := by
    rw [inner_E3, modelPointG_coe, hcG]
    change 0 * 1 + Real.cos a * 0 + Real.sin a * 0 = 0
    ring
  have h2 : ⟪((modelLune δ hδ0 hδpi).centerH : E3), (modelPointG a : E3)⟫ =
      Real.sin δ * Real.cos a := by
    rw [inner_E3, hcH, modelPointG_coe]
    change (-Real.cos δ) * 0 + Real.sin δ * Real.cos a + 0 * Real.sin a = Real.sin δ * Real.cos a
    ring
  rw [h1, h2]
  exact ⟨rfl, mul_nonneg hsinδ.le hcosa⟩

private lemma modelPointG_dist_centerG_arc {δ a : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    (ha0 : 0 ≤ a) (hapi : a ≤ Real.pi) :
    Metric.sphericalDist (modelLune δ hδ0 hδpi).centerG_arc (modelPointG a) = a := by
  obtain ⟨_, _, hg_coe, _⟩ := modelLune_centers hδ0 hδpi
  have hdot : ⟪((modelLune δ hδ0 hδpi).centerG_arc : E3), (modelPointG a : E3)⟫ = Real.cos a := by
    rw [inner_E3, hg_coe, modelPointG_coe]
    change 0 * 0 + 1 * Real.cos a + 0 * Real.sin a = Real.cos a
    ring
  rw [Metric.sphericalDist_def, hdot]
  exact Real.arccos_cos ha0 hapi

private lemma modelPointH_mem_semicircleH {δ β : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi)
    (hβ : β ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    modelPointH δ β ∈ (modelLune δ hδ0 hδpi).semicircleH := by
  obtain ⟨hcG, hcH, _, _⟩ := modelLune_centers hδ0 hδpi
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδpi
  have hcosβ : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc hβ
  rw [SphericalLune.mem_semicircleH_iff]
  have h1 : ⟪(modelPointH δ β : E3), ((modelLune δ hδ0 hδpi).centerH : E3)⟫ = 0 := by
    rw [inner_E3, modelPointH_coe, hcH]
    change (Real.cos β * Real.sin δ) * (-Real.cos δ) +
      (Real.cos β * Real.cos δ) * Real.sin δ + Real.sin β * 0 = 0
    ring
  have h2 : ⟪((modelLune δ hδ0 hδpi).centerG : E3), (modelPointH δ β : E3)⟫ =
      Real.cos β * Real.sin δ := by
    rw [inner_E3, hcG, modelPointH_coe]
    change 1 * (Real.cos β * Real.sin δ) + 0 * (Real.cos β * Real.cos δ) + 0 * Real.sin β =
      Real.cos β * Real.sin δ
    ring
  rw [h1, h2]
  exact ⟨rfl, mul_nonneg hcosβ hsinδ.le⟩

private lemma inner_modelPointG_modelPointH_neg (δ a b : ℝ) :
    ⟪(modelPointG a : E3), (modelPointH δ (-b) : E3)⟫ =
      Real.cos a * Real.cos b * Real.cos δ - Real.sin a * Real.sin b := by
  rw [inner_E3, modelPointG_coe, modelPointH_coe]
  change 0 * (Real.cos (-b) * Real.sin δ) + Real.cos a * (Real.cos (-b) * Real.cos δ) +
    Real.sin a * Real.sin (-b) = Real.cos a * Real.cos b * Real.cos δ - Real.sin a * Real.sin b
  rw [Real.cos_neg, Real.sin_neg]
  ring

private lemma centerH_arc_ne_neg_of_mem_semicircleH (L : SphericalLune) {y : S2}
    (hy : y ∈ L.semicircleH) : L.centerH_arc ≠ -y := by
  intro hneg
  have hhG_pos : 0 < ⟪(L.centerH_arc : E3), (L.centerG : E3)⟫ := (lune_basis_cos_delta L).2.2.1
  have hyG_nn : 0 ≤ ⟪(L.centerG : E3), (y : E3)⟫ := (SphericalLune.mem_semicircleH_iff.mp hy).2
  have h1 := congrArg (fun z : S2 ↦ ⟪(z : E3), (L.centerG : E3)⟫) hneg
  rw [coe_neg_sphere, inner_neg_left] at h1
  rw [real_inner_comm] at hyG_nn
  linarith

/-- Direct consequence of `lune_prop_part_III` at the endpoint $l = h$: any $t \in G/H$ at distance
at most $\varphi(\Delta(L))$ from $g$ has distance at least $2\varphi(\Delta(L))$ from $h$. -/
private lemma dist_centerH_arc_ge_two_phi_of_dist_le_phi (L : SphericalLune)
    (hδ0 : Real.pi / 2 < L.thickness) (hδpi : L.thickness < Real.pi)
    {t : S2} (htG : t ∈ L.semicircleG)
    (ht_dist : Metric.sphericalDist L.centerG_arc t ≤ phi L.thickness) :
    2 * phi L.thickness ≤ Metric.sphericalDist t L.centerH_arc := by
  obtain ⟨ht'H, _, hpart3⟩ := lune_prop_part_III L hδ0 hδpi htG ht_dist
  have hne := centerH_arc_ne_neg_of_mem_semicircleH L ht'H
  exact (hpart3 L.centerH_arc (left_mem_sphericalArc hne)).2

/-- Opposite-side lune case (`(3.1)` / `(3.3)` in Section 4), proved via `lune_prop_part_III`
on `modelLune`: when $0 \le b \le a \le \varphi(\delta)$, the point $p_H(-b) \in H/G$ lies on the
shorter arc between $h$ and the orthogonal projection $t'$ of $p_G(a) \in G/H$, so
$|p_G(a)\, p_H(-b)| \ge 2\varphi(\delta)$. -/
private lemma trig_opp_le_phi {δ a b : ℝ} (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi)
    (ha : a ∈ Icc 0 (phi δ)) (hb : b ∈ Icc 0 a) :
    Real.cos a * Real.cos b * Real.cos δ - Real.sin a * Real.sin b ≤ Real.cos (2 * phi δ) := by
  have hδ_pos : 0 < δ := by linarith [Real.pi_pos]
  have hφ_mem := phi_mem_Ioo hδ0 hδpi
  set L := modelLune δ hδ_pos hδpi
  have hL_th : L.thickness = δ := modelLune_thickness hδ_pos hδpi
  set t := modelPointG a
  set l := modelPointH δ (-b)
  have htG : t ∈ L.semicircleG := modelPointG_mem_semicircleG hδ_pos hδpi
    ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2, hφ_mem.2, Real.pi_pos]⟩
  have ht_dist : Metric.sphericalDist L.centerG_arc t ≤ phi L.thickness := by
    rw [modelPointG_dist_centerG_arc hδ_pos hδpi ha.1 (by linarith [ha.2, hφ_mem.2, Real.pi_pos]),
      hL_th]
    exact ha.2
  obtain ⟨ht'H, _, hpart3⟩ := lune_prop_part_III L (hL_th ▸ hδ0) (hL_th ▸ hδpi) htG ht_dist
  have hne_ht' : L.centerH_arc ≠ -luneOrthProj L t :=
    centerH_arc_ne_neg_of_mem_semicircleH L ht'H
  have hl_arc : l ∈ sphericalArc L.centerH_arc (luneOrthProj L t) := by
    obtain ⟨_, hcH, _, hh_coe⟩ := modelLune_centers hδ_pos hδpi
    by_cases ha0 : a = 0
    · have hb0 : b = 0 := le_antisymm (ha0 ▸ hb.2) hb.1
      have hl_eq : l = L.centerH_arc := by
        apply Subtype.ext
        dsimp only [l]
        rw [modelPointH_coe, hh_coe]
        refine ext_E3 ?_ ?_ ?_
        · change Real.cos (-b) * Real.sin δ = Real.sin δ; simp [hb0]
        · change Real.cos (-b) * Real.cos δ = Real.cos δ; simp [hb0]
        · change Real.sin (-b) = 0; simp [hb0]
      rw [hl_eq]
      exact left_mem_sphericalArc hne_ht'
    · have ha_pos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
      have ha_lt_pi2 : a < Real.pi / 2 := by linarith [ha.2, hφ_mem.2, Real.pi_pos]
      have hsina : 0 < Real.sin a :=
        Real.sin_pos_of_pos_of_lt_pi ha_pos (by linarith [Real.pi_pos])
      have hcosa : 0 < Real.cos a :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha_lt_pi2⟩
      have hcosδ_neg : Real.cos δ < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hδ0 (by linarith [Real.pi_pos])
      have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδpi
      set v : E3 := -(t : E3) + ⟪(t : E3), (L.centerH : E3)⟫ • (L.centerH : E3)
      have ht_cH : ⟪(t : E3), (L.centerH : E3)⟫ = Real.cos a * Real.sin δ := by
        dsimp only [t]
        rw [inner_E3, modelPointG_coe, hcH]
        change 0 * (-Real.cos δ) + Real.cos a * Real.sin δ + Real.sin a * 0 =
          Real.cos a * Real.sin δ
        ring
      have hv_coords : v = WithLp.toLp 2
          ![-Real.cos a * Real.cos δ * Real.sin δ,
            -Real.cos a * Real.cos δ * Real.cos δ,
            -Real.sin a] := by
        dsimp only [v]
        rw [ht_cH, hcH]
        dsimp only [t]
        rw [modelPointG_coe]
        have hsc := Real.sin_sq_add_cos_sq δ
        refine ext_E3 ?_ ?_ ?_
        · change -(0 : ℝ) + (Real.cos a * Real.sin δ) * (-Real.cos δ) =
            -Real.cos a * Real.cos δ * Real.sin δ
          ring
        · change -Real.cos a + (Real.cos a * Real.sin δ) * Real.sin δ =
            -Real.cos a * Real.cos δ * Real.cos δ
          linear_combination Real.cos a * hsc
        · change -Real.sin a + (Real.cos a * Real.sin δ) * 0 = -Real.sin a
          ring
      have hv0_pos : 0 < v 0 := by
        rw [hv_coords]
        change 0 < -Real.cos a * Real.cos δ * Real.sin δ
        have : 0 < (-Real.cos a) * Real.cos δ := mul_pos_of_neg_of_neg (by linarith) hcosδ_neg
        exact mul_pos this hsinδ
      have hv_ne : v ≠ 0 := fun hv0 ↦ by
        rw [hv0, PiLp.zero_apply] at hv0_pos; exact lt_irrefl 0 hv0_pos
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have ht'_coe : (luneOrthProj L t : E3) = ‖v‖⁻¹ • v := by
        rw [luneOrthProj_def]; dsimp only; rw [dite_eq_right hv_ne]
      rw [sphericalArc_eq_conical hne_ht']
      set q := Real.sin b / Real.sin a
      have hsinb_nn : 0 ≤ Real.sin b :=
        Real.sin_nonneg_of_nonneg_of_le_pi hb.1 (by linarith [hb.2, ha_lt_pi2, Real.pi_pos])
      have hq_nn : 0 ≤ q := div_nonneg hsinb_nn hsina.le
      set c₁ := Real.cos b + q * (Real.cos a * Real.cos δ)
      set c₂ := ‖v‖ * q
      have hc₁_nn : 0 ≤ c₁ := by
        have hprod : 0 ≤ c₁ * Real.sin a := by
          have hid : c₁ * Real.sin a =
              Real.sin (a - b) + Real.cos a * Real.sin b * (1 + Real.cos δ) := by
            dsimp only [c₁, q]
            rw [Real.sin_sub]
            field_simp [hsina.ne']
            ring
          have hsin_ab : 0 ≤ Real.sin (a - b) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hb.2)
              (by linarith [hb.1, ha_lt_pi2, Real.pi_pos])
          have h1cosδ : 0 ≤ 1 + Real.cos δ := by linarith [Real.neg_one_le_cos δ]
          rw [hid]
          exact add_nonneg hsin_ab (mul_nonneg (mul_nonneg hcosa.le hsinb_nn) h1cosδ)
        exact nonneg_of_mul_nonneg_left hprod hsina
      refine ⟨c₁, c₂, hc₁_nn, mul_nonneg hv_pos.le hq_nn, ?_⟩
      dsimp only [l]
      rw [modelPointH_coe, ht'_coe, smul_smul, show c₂ * ‖v‖⁻¹ = q by
        dsimp only [c₂]; field_simp [hv_pos.ne'], hh_coe, hv_coords]
      refine ext_E3 ?_ ?_ ?_
      · change Real.cos (-b) * Real.sin δ =
          c₁ * Real.sin δ + q * (-Real.cos a * Real.cos δ * Real.sin δ)
        rw [Real.cos_neg]; dsimp only [c₁]; ring
      · change Real.cos (-b) * Real.cos δ =
          c₁ * Real.cos δ + q * (-Real.cos a * Real.cos δ * Real.cos δ)
        rw [Real.cos_neg]; dsimp only [c₁]; ring
      · change Real.sin (-b) = c₁ * 0 + q * (-Real.sin a)
        rw [Real.sin_neg]; dsimp only [q]; field_simp [hsina.ne']; ring
  have hdist_ge : 2 * phi δ ≤ Metric.sphericalDist t l := by
    have h := (hpart3 l hl_arc).2
    rwa [hL_th] at h
  have hcos_le := (le_sphericalDist_iff_le_cos
    (by linarith [hφ_mem.1, Real.pi_pos]) (by linarith [hφ_mem.2, Real.pi_pos])).mp hdist_ge
  rwa [inner_modelPointG_modelPointH_neg] at hcos_le

/-- Opposite-side intermediate angle case (`(3.3.3.c')` in Section 4), proved via
`sphericalDist_ge_min_of_mem_sphericalArc_lune_symm` and `lune_prop_parts_I_II_and_claim` on
`modelLune`: when $2\varphi(\delta) - \pi / 2 \le a \le \varphi(\delta)$ and $b \in [0, \pi / 2]$,
$p_H(-b)$ lies on the arc between $h$ and the lune corner $p_H(-\pi / 2)$, both endpoints are at
distance at least $2\varphi(\delta)$ from $p_G(a)$, so $|p_G(a)\, p_H(-b)| \ge 2\varphi(\delta)$. -/
private lemma trig_opp_ge_diff {δ a b : ℝ} (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi)
    (ha_lo : 2 * phi δ - Real.pi / 2 ≤ a) (ha_hi : a ≤ phi δ)
    (hb : b ∈ Icc 0 (Real.pi / 2)) :
    Real.cos a * Real.cos b * Real.cos δ - Real.sin a * Real.sin b ≤ Real.cos (2 * phi δ) := by
  have hδ_pos : 0 < δ := by linarith [Real.pi_pos]
  have hφ_mem := phi_mem_Ioo hδ0 hδpi
  have ha_pos : 0 < a := by linarith [hφ_mem.1]
  set L := modelLune δ hδ_pos hδpi
  have hL_th : L.thickness = δ := modelLune_thickness hδ_pos hδpi
  set r := modelPointG (phi δ)
  set s := modelPointG (-phi δ)
  set q := modelPointG a
  have hrG : r ∈ L.semicircleG := modelPointG_mem_semicircleG hδ_pos hδpi
    ⟨by linarith [hφ_mem.1, Real.pi_pos], by linarith [hφ_mem.2, Real.pi_pos]⟩
  have hsG : s ∈ L.semicircleG := modelPointG_mem_semicircleG hδ_pos hδpi
    ⟨by linarith [hφ_mem.2, Real.pi_pos], by linarith [hφ_mem.1, Real.pi_pos]⟩
  have hqG : q ∈ L.semicircleG := modelPointG_mem_semicircleG hδ_pos hδpi
    ⟨by linarith [ha_pos, Real.pi_pos], by linarith [ha_hi, hφ_mem.2, Real.pi_pos]⟩
  have hsinφ : 0 < Real.sin (phi δ) := sin_phi_pos hδ0 hδpi
  have hcosφ : 0 < Real.cos (phi δ) := cos_phi_pos hδ0 hδpi
  have hrs : r ≠ s := fun h ↦ by
    have hc := congrArg (fun x : S2 ↦ (x : E3) 2) h
    dsimp only [r, s] at hc
    rw [modelPointG_coe, modelPointG_coe] at hc
    change Real.sin (phi δ) = Real.sin (-phi δ) at hc
    rw [Real.sin_neg] at hc; linarith
  have hr_neg_s : r ≠ -s := fun h ↦ by
    have hc := congrArg (fun x : S2 ↦ (x : E3) 1) h
    rw [coe_neg_sphere, PiLp.neg_apply] at hc
    dsimp only [r, s] at hc
    rw [modelPointG_coe, modelPointG_coe] at hc
    change Real.cos (phi δ) = -Real.cos (-phi δ) at hc
    rw [Real.cos_neg] at hc; linarith
  have hr_dist : Metric.sphericalDist L.centerG_arc r = phi L.thickness := by
    rw [modelPointG_dist_centerG_arc hδ_pos hδpi (by linarith [hφ_mem.1, Real.pi_pos])
      (by linarith [hφ_mem.2, Real.pi_pos]), hL_th]
  have hs_dist : Metric.sphericalDist L.centerG_arc s = phi L.thickness := by
    obtain ⟨_, _, hg_coe, _⟩ := modelLune_centers hδ_pos hδpi
    have hdot : ⟪(L.centerG_arc : E3), (s : E3)⟫ = Real.cos (phi δ) := by
      dsimp only [s]
      rw [inner_E3, hg_coe, modelPointG_coe]
      change 0 * 0 + 1 * Real.cos (-phi δ) + 0 * Real.sin (-phi δ) = Real.cos (phi δ)
      rw [Real.cos_neg]; ring
    rw [Metric.sphericalDist_def, hdot, hL_th]
    exact Real.arccos_cos (by linarith [hφ_mem.1, Real.pi_pos])
      (by linarith [hφ_mem.2, Real.pi_pos])
  have hq_arc : q ∈ sphericalArc r s := by
    rw [sphericalArc_eq_conical hr_neg_s]
    set c₁ := (Real.cos a / Real.cos (phi δ) + Real.sin a / Real.sin (phi δ)) / 2
    set c₂ := (Real.cos a / Real.cos (phi δ) - Real.sin a / Real.sin (phi δ)) / 2
    have hc₁_eq : c₁ = Real.sin (phi δ + a) / (2 * Real.cos (phi δ) * Real.sin (phi δ)) := by
      dsimp only [c₁]; rw [Real.sin_add]; field_simp [hcosφ.ne', hsinφ.ne']
    have hc₂_eq : c₂ = Real.sin (phi δ - a) / (2 * Real.cos (phi δ) * Real.sin (phi δ)) := by
      dsimp only [c₂]; rw [Real.sin_sub]; field_simp [hcosφ.ne', hsinφ.ne']
    have hc₁_nn : 0 ≤ c₁ := by
      rw [hc₁_eq]
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ_mem.1, Real.pi_pos])
        (by linarith [ha_hi, hφ_mem.2, Real.pi_pos])) (by positivity)
    have hc₂_nn : 0 ≤ c₂ := by
      rw [hc₂_eq]
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ha_hi)
        (by linarith [hφ_mem.2, Real.pi_pos])) (by positivity)
    refine ⟨c₁, c₂, hc₁_nn, hc₂_nn, ?_⟩
    dsimp only [q, r, s]
    rw [modelPointG_coe, modelPointG_coe, modelPointG_coe]
    refine ext_E3 ?_ ?_ ?_
    · change (0 : ℝ) = c₁ * 0 + c₂ * 0; ring
    · change Real.cos a = c₁ * Real.cos (phi δ) + c₂ * Real.cos (-phi δ)
      rw [Real.cos_neg]; dsimp only [c₁, c₂]; field_simp [hcosφ.ne']; ring
    · change Real.sin a = c₁ * Real.sin (phi δ) + c₂ * Real.sin (-phi δ)
      rw [Real.sin_neg]; dsimp only [c₁, c₂]; field_simp [hsinφ.ne']; ring
  have hqh_ge : 2 * phi δ ≤ Metric.sphericalDist q L.centerH_arc := by
    have h := (lune_prop_parts_I_II_and_claim L (hL_th ▸ hδ0) (hL_th ▸ hδpi)
      hrG hsG hrs hr_dist hs_dist).2.2.1 q hq_arc
    rwa [hL_th] at h
  set z := modelPointH δ (-(Real.pi / 2))
  set v := modelPointH δ (-b)
  have huH : L.centerH_arc ∈ L.semicircleH := L.centerH_arc_mem_semicircleH
  have hzH : z ∈ L.semicircleH := modelPointH_mem_semicircleH hδ_pos hδpi ⟨le_rfl, by linarith⟩
  have hvH : v ∈ L.semicircleH := modelPointH_mem_semicircleH hδ_pos hδpi
    ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have huz_neg : L.centerH_arc ≠ -z := centerH_arc_ne_neg_of_mem_semicircleH L hzH
  have hv_arc : v ∈ sphericalArc L.centerH_arc z := by
    obtain ⟨_, _, _, hh_coe⟩ := modelLune_centers hδ_pos hδpi
    rw [sphericalArc_eq_conical huz_neg]
    refine ⟨Real.cos b, Real.sin b,
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hb.1, Real.pi_pos], hb.2⟩,
      Real.sin_nonneg_of_nonneg_of_le_pi hb.1 (by linarith [hb.2, Real.pi_pos]), ?_⟩
    dsimp only [v, z]
    rw [modelPointH_coe, hh_coe, modelPointH_coe]
    refine ext_E3 ?_ ?_ ?_
    · change Real.cos (-b) * Real.sin δ =
        Real.cos b * Real.sin δ + Real.sin b * (Real.cos (-(Real.pi / 2)) * Real.sin δ)
      rw [Real.cos_neg, Real.cos_neg, Real.cos_pi_div_two]; ring
    · change Real.cos (-b) * Real.cos δ =
        Real.cos b * Real.cos δ + Real.sin b * (Real.cos (-(Real.pi / 2)) * Real.cos δ)
      rw [Real.cos_neg, Real.cos_neg, Real.cos_pi_div_two]; ring
    · change Real.sin (-b) = Real.cos b * 0 + Real.sin b * Real.sin (-(Real.pi / 2))
      rw [Real.sin_neg, Real.sin_neg, Real.sin_pi_div_two]; ring
  have hmin := sphericalDist_ge_min_of_mem_sphericalArc_lune_symm L (hL_th ▸ hδ0)
    huH hvH hzH hv_arc hqG
  have hqz_ge : 2 * phi δ ≤ Metric.sphericalDist q z := by
    refine (le_sphericalDist_iff_le_cos (by linarith [hφ_mem.1, Real.pi_pos])
      (by linarith [hφ_mem.2, Real.pi_pos])).mpr ?_
    rw [inner_modelPointG_modelPointH_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hsin_eq : 0 * Real.cos δ - Real.sin a * 1 = Real.cos (Real.pi / 2 + a) := by
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    rw [mul_zero, hsin_eq]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hφ_mem.1, Real.pi_pos])
      (by linarith [ha_hi, hφ_mem.2, Real.pi_pos]) (by linarith)
  have hqv_ge : 2 * phi δ ≤ Metric.sphericalDist q v := (le_min hqh_ge hqz_ge).trans hmin
  have hcos_le := (le_sphericalDist_iff_le_cos
    (by linarith [hφ_mem.1, Real.pi_pos]) (by linarith [hφ_mem.2, Real.pi_pos])).mp hqv_ge
  rwa [inner_modelPointG_modelPointH_neg] at hcos_le

/-- Same-side small-angle case (`(3.3.3.c'')` in Section 4), proved by instantiating the convex
spherical Lambert quadrilateral model of Section 3 (`isConvexSphericalQuad_sphericalLambertModel`),
applying `sphericalLambertQuad_trig_relations` (part 3), and evaluating the degree-4 polynomial in
$\cos(\varphi(\delta))$ via `cos_eq_of_phi`. -/
private lemma trig_same_small {δ a b : ℝ} (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi)
    (ha0 : 0 ≤ a) (ha_hi : a ≤ 2 * phi δ - Real.pi / 2)
    (hb0 : 0 ≤ b) (hb_hi : b ≤ a) :
    Real.cos a * Real.cos b * Real.cos δ + Real.sin a * Real.sin b ≤ Real.cos (2 * phi δ) := by
  have hφ_mem := phi_mem_Ioo hδ0 hδpi
  set μ := 2 * phi δ - Real.pi / 2
  have hμ0 : 0 < μ := by dsimp only [μ]; linarith [hφ_mem.1]
  have hμ1 : μ < Real.pi / 2 := by dsimp only [μ]; linarith [hφ_mem.2, Real.pi_pos]
  have ha_pi2 : a ≤ Real.pi / 2 := by linarith
  have hcos_δ_neg : Real.cos δ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hδ0 (by linarith [Real.pi_pos])
  have hcos_a_nn : 0 ≤ Real.cos a :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha0, Real.pi_pos], ha_pi2⟩
  have hsin_a_nn : 0 ≤ Real.sin a :=
    Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [ha_pi2, Real.pi_pos])
  have hcos_ab : Real.cos a ≤ Real.cos b :=
    Real.cos_le_cos_of_nonneg_of_le_pi hb0 (by linarith [ha_pi2, Real.pi_pos]) hb_hi
  have hsin_ba : Real.sin b ≤ Real.sin a :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [hb0, Real.pi_pos], by linarith [hb_hi, ha_pi2]⟩
      ⟨by linarith [ha0, Real.pi_pos], ha_pi2⟩ hb_hi
  have hstep1 : Real.cos a * Real.cos b * Real.cos δ + Real.sin a * Real.sin b ≤
      Real.cos a ^ 2 * Real.cos δ + Real.sin a ^ 2 := by
    have h1 : Real.cos a * Real.cos b * Real.cos δ ≤ Real.cos a ^ 2 * Real.cos δ := by
      have hpos : 0 ≤ Real.cos a * (-Real.cos δ) :=
        mul_nonneg hcos_a_nn (neg_nonneg.mpr hcos_δ_neg.le)
      linear_combination mul_le_mul_of_nonneg_left hcos_ab hpos
    have h2 : Real.sin a * Real.sin b ≤ Real.sin a ^ 2 := by
      linear_combination mul_le_mul_of_nonneg_left hsin_ba hsin_a_nn
    linarith
  have hsin_aμ : Real.sin a ≤ Real.sin μ :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [ha0, Real.pi_pos], ha_pi2⟩
      ⟨by linarith [hμ0, Real.pi_pos], hμ1.le⟩ ha_hi
  have hsin_μ_nn : 0 ≤ Real.sin μ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hμ0.le (by linarith [hμ1, Real.pi_pos])
  have hstep2 : Real.cos a ^ 2 * Real.cos δ + Real.sin a ^ 2 ≤
      Real.cos μ ^ 2 * Real.cos δ + Real.sin μ ^ 2 := by
    have hsin2 : Real.sin a ^ 2 ≤ Real.sin μ ^ 2 := by
      nlinarith [mul_le_mul hsin_aμ hsin_aμ hsin_a_nn hsin_μ_nn]
    have h_a : Real.cos a ^ 2 * Real.cos δ + Real.sin a ^ 2 =
        Real.cos δ + (1 - Real.cos δ) * Real.sin a ^ 2 := by
      rw [Real.cos_sq']; ring
    have h_μ : Real.cos μ ^ 2 * Real.cos δ + Real.sin μ ^ 2 =
        Real.cos δ + (1 - Real.cos δ) * Real.sin μ ^ 2 := by
      rw [Real.cos_sq']; ring
    rw [h_a, h_μ]
    linarith [mul_le_mul_of_nonneg_left hsin2 (show 0 ≤ 1 - Real.cos δ by linarith)]
  set lam := δ / 2
  have hlam0 : 0 < lam := by dsimp only [lam]; linarith [Real.pi_pos]
  have hlam1 : lam < Real.pi / 2 := by dsimp only [lam]; linarith
  have hcos_lam_pos : 0 < Real.cos lam :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlam1⟩
  have htan_μ_pos : 0 < Real.tan μ := Real.tan_pos_of_pos_of_lt_pi_div_two hμ0 hμ1
  set κ := Real.arctan (Real.tan μ / Real.cos lam)
  have hκ0 : 0 < κ := Real.arctan_pos.mpr (div_pos htan_μ_pos hcos_lam_pos)
  have hκ1 : κ < Real.pi / 2 := (Real.arctan_mem_Ioo _).2
  have hht_eq : sphericalLambertHeight κ lam = μ := by
    rw [sphericalLambertHeight_def, Real.tan_arctan, div_mul_cancel₀ _ hcos_lam_pos.ne',
      Real.arctan_tan (by linarith [Real.pi_pos]) hμ1]
  obtain ⟨hquad, ha_ang, hb_ang, hc_ang, _, hbc_eq, hcd_eq⟩ :=
    isConvexSphericalQuad_sphericalLambertModel hκ0 hκ1 hlam0 hlam1
  have htrig3 := (sphericalLambertQuad_trig_relations hquad ha_ang hb_ang hc_ang).2.2.1
  rw [hbc_eq, hcd_eq, hht_eq] at htrig3
  set ν := Metric.sphericalDist (sphericalLambertVertexD κ lam) (sphericalLambertVertexA κ)
  have hcos_ν_sq : Real.cos ν ^ 2 = Real.cos μ ^ 2 * Real.cos lam ^ 2 + Real.sin μ ^ 2 := by
    rw [htrig3, Real.sq_sqrt (by positivity)]
  have h2ν_eq : Real.cos μ ^ 2 * Real.cos δ + Real.sin μ ^ 2 = 2 * Real.cos ν ^ 2 - 1 := by
    have hcosδ_lam : Real.cos δ = 2 * Real.cos lam ^ 2 - 1 := by
      have h := Real.cos_two_mul lam
      rw [show 2 * lam = δ by dsimp [lam]; ring] at h
      exact h
    have hμ_sc := Real.sin_sq_add_cos_sq μ
    rw [hcos_ν_sq, hcosδ_lam]
    linarith [hμ_sc]
  set x := Real.cos (phi δ)
  have hx_bounds := phiArg_bounds hδ0 hδpi
  rw [← cos_phi hδ0 hδpi] at hx_bounds
  have hx_gt : 1 / 2 < x := hx_bounds.1
  have hx_sq_lt : 2 * x ^ 2 - 1 < 0 := by
    have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hx_bounds.2, hrt2]
  have hx_lt_one : x < 1 := by
    have hrt2 : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith [hx_bounds.2]
  have hcosμ : Real.cos μ = Real.sin (2 * phi δ) := by
    simpa [μ] using Real.cos_sub (2 * phi δ) (Real.pi / 2)
  have hsinμ : Real.sin μ = -Real.cos (2 * phi δ) := by
    simpa [μ] using Real.sin_sub (2 * phi δ) (Real.pi / 2)
  have hc2φ_eq : Real.cos (2 * phi δ) = 2 * x ^ 2 - 1 := Real.cos_two_mul (phi δ)
  have hcosδ_phi : x * Real.cos δ = 2 * x ^ 2 - 1 := by
    have hx_pos : 0 < x := by linarith
    have h := (eq_div_iff hx_pos.ne').mp (cos_eq_of_phi hδ0 hδpi)
    linarith
  have hpoly : 2 * Real.cos ν ^ 2 - 1 - Real.cos (2 * phi δ) =
      (2 * x - 1) * (x + 1) * (x - 1) * (1 - 2 * x ^ 2) * 2 := by
    rw [← h2ν_eq, hcosμ, hsinμ]
    have hsin2φ_sq : Real.sin (2 * phi δ) ^ 2 = 1 - Real.cos (2 * phi δ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (2 * phi δ)]
    rw [hsin2φ_sq, hc2φ_eq]
    have hx_ne : x ≠ 0 := by linarith
    apply mul_left_cancel₀ hx_ne
    calc x * ((1 - (2 * x ^ 2 - 1) ^ 2) * Real.cos δ + (-(2 * x ^ 2 - 1)) ^ 2 - (2 * x ^ 2 - 1))
        = (1 - (2 * x ^ 2 - 1) ^ 2) * (x * Real.cos δ) +
            x * ((2 * x ^ 2 - 1) ^ 2 - (2 * x ^ 2 - 1)) := by ring
      _ = (1 - (2 * x ^ 2 - 1) ^ 2) * (2 * x ^ 2 - 1) +
            x * ((2 * x ^ 2 - 1) ^ 2 - (2 * x ^ 2 - 1)) := by rw [hcosδ_phi]
      _ = x * ((2 * x - 1) * (x + 1) * (x - 1) * (1 - 2 * x ^ 2) * 2) := by ring
  have hpoly_neg : (2 * x - 1) * (x + 1) * (x - 1) * (1 - 2 * x ^ 2) * 2 < 0 := by
    have h1 : 0 < 2 * x - 1 := by linarith
    have h2 : 0 < x + 1 := by linarith
    have h3 : x - 1 < 0 := by linarith
    have h4 : 0 < 1 - 2 * x ^ 2 := by linarith
    have h123 : (2 * x - 1) * (x + 1) * (x - 1) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos h1 h2) h3
    have h1234 : (2 * x - 1) * (x + 1) * (x - 1) * (1 - 2 * x ^ 2) < 0 :=
      mul_neg_of_neg_of_pos h123 h4
    linarith
  linarith

private lemma lune_quad_angles_case_analysis {δ af ah bi bk : ℝ}
    (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi)
    (haf : af ∈ Ioc 0 (Real.pi / 2)) (hah : ah ∈ Ioc 0 (Real.pi / 2))
    (hbi : bi ∈ Ioc 0 (Real.pi / 2)) (hbk : bk ∈ Ioc 0 (Real.pi / 2)) :
    2 * phi δ ≤ af + ah ∨
    2 * phi δ ≤ bi + bk ∨
    Real.cos af * Real.cos bi * Real.cos δ - Real.sin af * Real.sin bi ≤ Real.cos (2 * phi δ) ∨
    Real.cos ah * Real.cos bk * Real.cos δ - Real.sin ah * Real.sin bk ≤ Real.cos (2 * phi δ) ∨
    Real.cos af * Real.cos bk * Real.cos δ + Real.sin af * Real.sin bk ≤ Real.cos (2 * phi δ) ∨
    Real.cos ah * Real.cos bi * Real.cos δ + Real.sin ah * Real.sin bi ≤ Real.cos (2 * phi δ) := by
  by_cases h1 : phi δ < af ∧ phi δ < ah
  · exact Or.inl (by linarith)
  by_cases h2 : phi δ < bi ∧ phi δ < bk
  · exact Or.inr (Or.inl (by linarith))
  by_cases h3 : af ≤ phi δ ∧ bi ≤ phi δ
  · rcases le_total bi af with hle | hle
    · exact Or.inr (Or.inr (Or.inl
        (trig_opp_le_phi hδ0 hδpi ⟨haf.1.le, h3.1⟩ ⟨hbi.1.le, hle⟩)))
    · have := trig_opp_le_phi hδ0 hδpi ⟨hbi.1.le, h3.2⟩ ⟨haf.1.le, hle⟩
      exact Or.inr (Or.inr (Or.inl (by linarith)))
  by_cases h4 : ah ≤ phi δ ∧ bk ≤ phi δ
  · rcases le_total bk ah with hle | hle
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (trig_opp_le_phi hδ0 hδpi ⟨hah.1.le, h4.1⟩ ⟨hbk.1.le, hle⟩))))
    · have := trig_opp_le_phi hδ0 hδpi ⟨hbk.1.le, h4.2⟩ ⟨hah.1.le, hle⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
  rcases not_and_or.mp h1 with haf_le | hah_le
  · push Not at haf_le
    have hbi_gt : phi δ < bi := by
      by_contra hle; push Not at hle; exact h3 ⟨haf_le, hle⟩
    have hbk_le : bk ≤ phi δ := by
      by_contra hlt; push Not at hlt; exact h2 ⟨hbi_gt, hlt⟩
    by_cases h5 : 2 * phi δ - Real.pi / 2 ≤ af
    · exact Or.inr (Or.inr (Or.inl
        (trig_opp_ge_diff hδ0 hδpi h5 haf_le ⟨hbi.1.le, hbi.2⟩)))
    · by_cases h6 : 2 * phi δ - Real.pi / 2 ≤ bk
      · have := trig_opp_ge_diff hδ0 hδpi h6 hbk_le ⟨hah.1.le, hah.2⟩
        exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
      · push Not at h5 h6
        rcases le_total bk af with hle | hle
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (trig_same_small hδ0 hδpi haf.1.le h5.le hbk.1.le hle)))))
        · have := trig_same_small hδ0 hδpi hbk.1.le h6.le haf.1.le hle
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))
  · push Not at hah_le
    have hbk_gt : phi δ < bk := by
      by_contra hle; push Not at hle; exact h4 ⟨hah_le, hle⟩
    have hbi_le : bi ≤ phi δ := by
      by_contra hlt; push Not at hlt; exact h2 ⟨hlt, hbk_gt⟩
    by_cases h5 : 2 * phi δ - Real.pi / 2 ≤ ah
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (trig_opp_ge_diff hδ0 hδpi h5 hah_le ⟨hbk.1.le, hbk.2⟩))))
    · by_cases h6 : 2 * phi δ - Real.pi / 2 ≤ bi
      · have := trig_opp_ge_diff hδ0 hδpi h6 hbi_le ⟨haf.1.le, haf.2⟩
        exact Or.inr (Or.inr (Or.inl (by linarith)))
      · push Not at h5 h6
        rcases le_total bi ah with hle | hle
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (trig_same_small hδ0 hδpi hah.1.le h5.le hbi.1.le hle)))))
        · have := trig_same_small hδ0 hδpi hbi.1.le h6.le hah.1.le hle
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith)))))

/-! ### Extreme endpoints on bounding semicircles and proof of the main theorem -/

private lemma exists_arc_extreme_endpoints {C : Set S2} (hC : IsSphericalConvexBody C)
    (L : SphericalLune) (hCL : C ⊆ L.toSet) (cN c0 : S2) (hc0C : c0 ∈ C)
    (hcN_nonneg : ∀ x ∈ C, 0 ≤ ⟪(x : E3), (cN : E3)⟫)
    (hc0N : ⟪(c0 : E3), (cN : E3)⟫ = 0)
    (e : S2) (heN : ⟪(e : E3), (cN : E3)⟫ = 0) (he0 : ⟪(e : E3), (c0 : E3)⟫ = 0)
    (hsem : ∀ x : S2, x ∈ L.toSet → ⟪(x : E3), (cN : E3)⟫ = 0 →
      ∃ α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
        (x : E3) = Real.cos α • (c0 : E3) + Real.sin α • (e : E3)) :
    ∃ αmin αmax : ℝ, αmin ∈ Icc (-(Real.pi / 2)) 0 ∧ αmax ∈ Icc 0 (Real.pi / 2) ∧
      (∃ f h : S2, f ∈ sphericalExtremePoints C ∧ h ∈ sphericalExtremePoints C ∧
        (f : E3) = Real.cos αmin • (c0 : E3) + Real.sin αmin • (e : E3) ∧
        (h : E3) = Real.cos αmax • (c0 : E3) + Real.sin αmax • (e : E3) ∧
        (c0 ∉ sphericalExtremePoints C → αmin < 0 ∧ 0 < αmax)) := by
  let pt : ℝ → E3 := fun α ↦ Real.cos α • (c0 : E3) + Real.sin α • (e : E3)
  have hc01 : ⟪(c0 : E3), (c0 : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere c0, one_pow]
  have he1 : ⟪(e : E3), (e : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e, one_pow]
  have hc0e : ⟪(c0 : E3), (e : E3)⟫ = 0 := by rw [real_inner_comm]; exact he0
  have hpt_norm : ∀ α : ℝ, ‖pt α‖ = 1 := by
    intro α
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, ← real_inner_self_eq_norm_sq]
    dsimp only [pt]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hc01, he1, he0, hc0e]
    linarith [Real.sin_sq_add_cos_sq α]
  let mk : ℝ → S2 := fun α ↦ ⟨pt α, mem_sphere_zero_iff_norm.mpr (hpt_norm α)⟩
  have hmk_cont : Continuous mk := by
    refine Continuous.subtype_mk ?_ _
    exact (Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const)
  let A : Set ℝ := {α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) | mk α ∈ C}
  have hC_closed : IsClosed C := (isSphericalConvexBody_iff.mp hC).1
  have hA_closed : IsClosed A := isClosed_Icc.inter (hC_closed.preimage hmk_cont)
  have hA_compact : IsCompact A :=
    isCompact_Icc.of_isClosed_subset hA_closed (fun _ h ↦ h.1)
  have h0_mem : (0 : ℝ) ∈ A := by
    refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    have : mk 0 = c0 := Subtype.ext (by simp [mk, pt])
    rwa [this]
  have hA_ne : A.Nonempty := ⟨0, h0_mem⟩
  obtain ⟨αmin, hαmin_mem, hαmin_min⟩ := hA_compact.exists_isMinOn hA_ne continuousOn_id
  obtain ⟨αmax, hαmax_mem, hαmax_max⟩ := hA_compact.exists_isMaxOn hA_ne continuousOn_id
  have hαmin_le0 : αmin ≤ 0 := hαmin_min h0_mem
  have h0_le_αmax : 0 ≤ αmax := hαmax_max h0_mem
  have hpt_coords : ∀ x : S2, ∀ α : ℝ, (x : E3) = pt α →
      ⟪(x : E3), (c0 : E3)⟫ = Real.cos α ∧ ⟪(x : E3), (e : E3)⟫ = Real.sin α := by
    intro x α hx
    rw [hx]; dsimp only [pt]
    constructor
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hc01, he0]; ring
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hc0e, he1]; ring
  have hboundary_to_A : ∀ {x p q : S2} {αx : ℝ},
      αx ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) → (x : E3) = pt αx →
      p ∈ C → q ∈ C → p ≠ x → q ≠ x → x ∈ sphericalArc p q →
      ∃ αp ∈ A, ∃ αq ∈ A,
        (p : E3) = pt αp ∧ (q : E3) = pt αq ∧
        ((αp < αx ∧ αx < αq) ∨ (αq < αx ∧ αx < αp)) := by
    intro x p q αx hαx hx pC qC hpx hqx hx_arc
    have hpq_neg : p ≠ -q := by
      intro hneg; rw [sphericalArc_def, ite_eq_left hneg] at hx_arc; exact hx_arc
    rcases (by rw [sphericalArc_eq_conical hpq_neg] at hx_arc; exact hx_arc) with
      ⟨u, v, hu, hv, hxuv⟩
    have hu_pos : 0 < u := by
      by_contra hle; push Not at hle
      have hu0 : u = 0 := le_antisymm hle hu
      rw [hu0, zero_smul, zero_add] at hxuv
      have hv1 : v = 1 := by
        have h1 : ‖(x : E3)‖ = 1 := norm_eq_of_mem_sphere x
        rw [hxuv, norm_smul, Real.norm_of_nonneg hv, norm_eq_of_mem_sphere q, mul_one] at h1
        exact h1
      rw [hv1, one_smul] at hxuv
      exact hqx (Subtype.ext hxuv.symm)
    have hv_pos : 0 < v := by
      by_contra hle; push Not at hle
      have hv0 : v = 0 := le_antisymm hle hv
      rw [hv0, zero_smul, add_zero] at hxuv
      have hu1 : u = 1 := by
        have h1 : ‖(x : E3)‖ = 1 := norm_eq_of_mem_sphere x
        rw [hxuv, norm_smul, Real.norm_of_nonneg hu, norm_eq_of_mem_sphere p, mul_one] at h1
        exact h1
      rw [hu1, one_smul] at hxuv
      exact hpx (Subtype.ext hxuv.symm)
    have hxN : ⟪(x : E3), (cN : E3)⟫ = 0 := by
      rw [hx]; dsimp only [pt]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hc0N, heN]; ring
    have hdotN : u * ⟪(p : E3), (cN : E3)⟫ + v * ⟪(q : E3), (cN : E3)⟫ = 0 := by
      have h1 := congrArg (fun w : E3 ↦ ⟪w, (cN : E3)⟫) hxuv
      rw [hxN, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1
      exact h1.symm
    have hpN : ⟪(p : E3), (cN : E3)⟫ = 0 := by
      nlinarith [hcN_nonneg p pC, hcN_nonneg q qC]
    have hqN : ⟪(q : E3), (cN : E3)⟫ = 0 := by
      nlinarith [hcN_nonneg p pC, hcN_nonneg q qC]
    obtain ⟨αp, hαp_icc, hp_eq⟩ := hsem p (hCL pC) hpN
    obtain ⟨αq, hαq_icc, hq_eq⟩ := hsem q (hCL qC) hqN
    have hp_A : αp ∈ A := ⟨hαp_icc, by
      have : mk αp = p := Subtype.ext hp_eq.symm
      rwa [this]⟩
    have hq_A : αq ∈ A := ⟨hαq_icc, by
      have : mk αq = q := Subtype.ext hq_eq.symm
      rwa [this]⟩
    have hcos_eq : Real.cos αx = u * Real.cos αp + v * Real.cos αq := by
      have h1 := congrArg (fun w : E3 ↦ ⟪w, (c0 : E3)⟫) hxuv
      rw [(hpt_coords x αx hx).1, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        (hpt_coords p αp hp_eq).1, (hpt_coords q αq hq_eq).1] at h1
      exact h1
    have hsin_eq : Real.sin αx = u * Real.sin αp + v * Real.sin αq := by
      have h1 := congrArg (fun w : E3 ↦ ⟪w, (e : E3)⟫) hxuv
      rw [(hpt_coords x αx hx).2, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        (hpt_coords p αp hp_eq).2, (hpt_coords q αq hq_eq).2] at h1
      exact h1
    have hp_ne_x : αp ≠ αx := fun h ↦ hpx (Subtype.ext (by rw [hp_eq, hx, h]))
    have hq_ne_x : αq ≠ αx := fun h ↦ hqx (Subtype.ext (by rw [hq_eq, hx, h]))
    have hdet_pos : ∀ {α₁ α₂ α₃ a b : ℝ},
        α₁ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) →
        α₂ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) →
        α₃ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) →
        0 < a → 0 < b → α₁ ≤ α₃ → α₁ ≠ α₂ → α₃ ≠ α₂ →
        Real.cos α₂ = a * Real.cos α₁ + b * Real.cos α₃ →
        Real.sin α₂ = a * Real.sin α₁ + b * Real.sin α₃ →
        α₁ < α₂ ∧ α₂ < α₃ := by
      intro α₁ α₂ α₃ a b h₁ h₂ h₃ ha hb h13 h12 h32 hc hs
      have hsin13 : 0 ≤ Real.sin (α₃ - α₁) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h13) (by linarith [h₁.1, h₃.2])
      have hsin21 : 0 ≤ Real.sin (α₂ - α₁) := by
        rw [Real.sin_sub, hs, hc]
        have hid : (a * Real.sin α₁ + b * Real.sin α₃) * Real.cos α₁ -
            (a * Real.cos α₁ + b * Real.cos α₃) * Real.sin α₁ =
            b * Real.sin (α₃ - α₁) := by rw [Real.sin_sub]; ring
        rw [hid]; exact mul_nonneg hb.le hsin13
      have hsin32 : 0 ≤ Real.sin (α₃ - α₂) := by
        rw [Real.sin_sub, hs, hc]
        have hid : Real.sin α₃ * (a * Real.cos α₁ + b * Real.cos α₃) -
            Real.cos α₃ * (a * Real.sin α₁ + b * Real.sin α₃) =
            a * Real.sin (α₃ - α₁) := by rw [Real.sin_sub]; ring
        rw [hid]; exact mul_nonneg ha.le hsin13
      have hle1 : α₁ ≤ α₂ := by
        by_contra hlt; push Not at hlt
        by_cases hpi : α₂ - α₁ = -Real.pi
        · have ha2 : α₂ = -(Real.pi / 2) := by linarith [h₂.1, h₁.2]
          have ha1 : α₁ = Real.pi / 2 := by linarith [h₂.1, h₁.2]
          have ha3 : α₃ = Real.pi / 2 := by linarith [h₃.2]
          rw [ha2, ha1, ha3, Real.sin_neg, Real.sin_pi_div_two] at hs
          linarith
        · have hgt_pi : -Real.pi < α₂ - α₁ :=
            lt_of_le_of_ne (by linarith [h₂.1, h₁.2]) (Ne.symm hpi)
          have hpos : 0 < -Real.sin (α₂ - α₁) := by
            rw [← Real.sin_neg]
            exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          linarith
      have hle2 : α₂ ≤ α₃ := by
        by_contra hlt; push Not at hlt
        by_cases hpi : α₃ - α₂ = -Real.pi
        · have ha3 : α₃ = -(Real.pi / 2) := by linarith [h₃.1, h₂.2]
          have ha2 : α₂ = Real.pi / 2 := by linarith [h₃.1, h₂.2]
          have ha1 : α₁ = -(Real.pi / 2) := by linarith [h₁.1]
          rw [ha2, ha1, ha3, Real.sin_neg, Real.sin_pi_div_two] at hs
          linarith
        · have hgt_pi : -Real.pi < α₃ - α₂ :=
            lt_of_le_of_ne (by linarith [h₃.1, h₂.2]) (Ne.symm hpi)
          have hpos : 0 < -Real.sin (α₃ - α₂) := by
            rw [← Real.sin_neg]
            exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          linarith
      exact ⟨lt_of_le_of_ne hle1 h12, lt_of_le_of_ne hle2 h32.symm⟩
    refine ⟨αp, hp_A, αq, hq_A, hp_eq, hq_eq, ?_⟩
    rcases le_total αp αq with hpq | hqp
    · exact Or.inl (hdet_pos hαp_icc hαx hαq_icc hu_pos hv_pos hpq hp_ne_x hq_ne_x
        hcos_eq hsin_eq)
    · exact Or.inr (hdet_pos hαq_icc hαx hαp_icc hv_pos hu_pos hqp hq_ne_x hp_ne_x
        (by rw [hcos_eq]; ring) (by rw [hsin_eq]; ring))
  refine ⟨αmin, αmax, ⟨hαmin_mem.1.1, hαmin_le0⟩, ⟨h0_le_αmax, hαmax_mem.1.2⟩,
    mk αmin, mk αmax, ?_, ?_, rfl, rfl, ?_⟩
  · rw [mem_sphericalExtremePoints_iff]
    refine ⟨hαmin_mem.2, ?_⟩
    rintro p pC q qC hpq hf_open
    have hlt := sphericalDist_lt_of_mem_sphericalOpenArc hpq hf_open
    have hpf : p ≠ mk αmin := fun h ↦ by
      rw [h, Metric.sphericalDist_self] at hlt
      exact (lt_irrefl (Metric.sphericalDist (mk αmin) q)) hlt.2
    have hqf : q ≠ mk αmin := fun h ↦ by
      rw [h, Metric.sphericalDist_self] at hlt
      exact (lt_irrefl (Metric.sphericalDist p (mk αmin))) hlt.1
    obtain ⟨αp, hpA, αq, hqA, _, _, hord⟩ :=
      hboundary_to_A hαmin_mem.1 rfl pC qC hpf hqf
        (sphericalOpenArc_subset_sphericalArc p q hf_open)
    rcases hord with ⟨hlt1, _⟩ | ⟨hlt1, _⟩
    · exact absurd (hαmin_min hpA) (not_le_of_gt hlt1)
    · exact absurd (hαmin_min hqA) (not_le_of_gt hlt1)
  · rw [mem_sphericalExtremePoints_iff]
    refine ⟨hαmax_mem.2, ?_⟩
    rintro p pC q qC hpq hh_open
    have hlt := sphericalDist_lt_of_mem_sphericalOpenArc hpq hh_open
    have hph : p ≠ mk αmax := fun h ↦ by
      rw [h, Metric.sphericalDist_self] at hlt
      exact (lt_irrefl (Metric.sphericalDist (mk αmax) q)) hlt.2
    have hqh : q ≠ mk αmax := fun h ↦ by
      rw [h, Metric.sphericalDist_self] at hlt
      exact (lt_irrefl (Metric.sphericalDist p (mk αmax))) hlt.1
    obtain ⟨αp, hpA, αq, hqA, _, _, hord⟩ :=
      hboundary_to_A hαmax_mem.1 rfl pC qC hph hqh
        (sphericalOpenArc_subset_sphericalArc p q hh_open)
    rcases hord with ⟨_, hlt2⟩ | ⟨_, hlt2⟩
    · exact absurd (hαmax_max hqA) (not_le_of_gt hlt2)
    · exact absurd (hαmax_max hpA) (not_le_of_gt hlt2)
  · intro hc0_not_ext
    have hnot : ∃ p ∈ C, ∃ q ∈ C, p ≠ q ∧ c0 ∈ sphericalOpenArc p q := by
      by_contra hall
      push Not at hall
      exact hc0_not_ext (mem_sphericalExtremePoints_iff.mpr ⟨hc0C, hall⟩)
    rcases hnot with ⟨p, pC, q, qC, hpq, hc0_open⟩
    have hlt := sphericalDist_lt_of_mem_sphericalOpenArc hpq hc0_open
    have hpc0 : p ≠ c0 := fun h ↦ by
      rw [h, Metric.sphericalDist_self] at hlt
      exact (lt_irrefl (Metric.sphericalDist c0 q)) hlt.2
    have hqc0 : q ≠ c0 := fun h ↦ by
      rw [h, Metric.sphericalDist_self] at hlt
      exact (lt_irrefl (Metric.sphericalDist p c0)) hlt.1
    have hc0_eq : (c0 : E3) = pt 0 := by simp [pt]
    obtain ⟨αp, hpA, αq, hqA, _, _, hord⟩ :=
      hboundary_to_A ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        hc0_eq pC qC hpc0 hqc0 (sphericalOpenArc_subset_sphericalArc p q hc0_open)
    rcases hord with ⟨hlt1, hlt2⟩ | ⟨hlt1, hlt2⟩
    · exact ⟨(hαmin_min hpA).trans_lt hlt1, hlt2.trans_le (hαmax_max hqA)⟩
    · exact ⟨(hαmin_min hqA).trans_lt hlt1, hlt2.trans_le (hαmax_max hpA)⟩

private lemma sphericalDist_mk_mk {c0 e : S2} (hc0e : ⟪(c0 : E3), (e : E3)⟫ = 0)
    (α β : ℝ) (hdiff : |α - β| ≤ Real.pi) (p q : S2)
    (hp : (p : E3) = Real.cos α • (c0 : E3) + Real.sin α • (e : E3))
    (hq : (q : E3) = Real.cos β • (c0 : E3) + Real.sin β • (e : E3)) :
    Metric.sphericalDist p q = |α - β| := by
  have hc01 : ⟪(c0 : E3), (c0 : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere c0, one_pow]
  have he1 : ⟪(e : E3), (e : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e, one_pow]
  have hec0 : ⟪(e : E3), (c0 : E3)⟫ = 0 := by rw [real_inner_comm]; exact hc0e
  have hdot : ⟪(p : E3), (q : E3)⟫ = Real.cos |α - β| := by
    rw [hp, hq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hc01, he1, hc0e, hec0]
    rw [Real.cos_abs, Real.cos_sub]
    ring
  rw [Metric.sphericalDist_def, hdot, Real.arccos_cos (abs_nonneg _) hdiff]

private lemma sphericalDist_cross_mk {g j e : S2} {δ : ℝ}
    (he1 : ⟪(e : E3), (e : E3)⟫ = 1)
    (hge : ⟪(g : E3), (e : E3)⟫ = 0) (hej : ⟪(e : E3), (j : E3)⟫ = 0)
    (hgj : ⟪(g : E3), (j : E3)⟫ = Real.cos δ)
    (p q : S2) (α β : ℝ)
    (hp : (p : E3) = Real.cos α • (g : E3) + Real.sin α • (e : E3))
    (hq : (q : E3) = Real.cos β • (j : E3) + Real.sin β • (e : E3)) :
    ⟪(p : E3), (q : E3)⟫ = Real.cos α * Real.cos β * Real.cos δ + Real.sin α * Real.sin β := by
  rw [hp, hq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hgj, he1, hge, hej]
  ring

private lemma le_sphericalDist_of_cos_le {δ : ℝ} (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi)
    {p q : S2} (hcos : ⟪(p : E3), (q : E3)⟫ ≤ Real.cos (2 * phi δ)) :
    2 * phi δ ≤ Metric.sphericalDist p q := by
  have hφ_mem := phi_mem_Ioo hδ0 hδpi
  exact (le_sphericalDist_iff_le_cos (by linarith [hφ_mem.1, Real.pi_pos])
    (by linarith [hφ_mem.2, Real.pi_pos])).mpr hcos

/-- Extreme-point diameter lower bound: for every spherical convex body $C \subset S^2$ of
diameter $\delta \in (\pi / 2, \pi)$,
$$\mathrm{diam}(E(C)) \ge 2\varphi(\delta) =
  2\arccos\left(\frac{1}{4}\left(\cos\delta + \sqrt{\cos^2\delta + 8}\right)\right).$$ -/
theorem diam_sphericalExtremePoints_ge {C : Set S2} (hC : IsSphericalConvexBody C)
    (hδ0 : Real.pi / 2 < sphericalDiam C) (hδpi : sphericalDiam C < Real.pi) :
    2 * phi (sphericalDiam C) ≤ sphericalDiam (sphericalExtremePoints C) := by
  set δ := sphericalDiam C
  obtain ⟨g, hgC, j, hjC, hgj⟩ := diam_attained_of_isSphericalConvexBody hC
  obtain ⟨L, hL_thick, hL_g, hL_j, hCL⟩ :=
    exists_supportingLune_of_diam_pair hC hgC hjC hgj hδ0 hδpi
  obtain ⟨e, heG, heH, he_g, he_h, hsemG, hsemH⟩ := exists_lune_corner_vector L
  have hcos_δ : ⟪(g : E3), (j : E3)⟫ = Real.cos δ := by rw [← Metric.cos_sphericalDist g j, hgj]
  have hge : ⟪(g : E3), (e : E3)⟫ = 0 := by rw [real_inner_comm, ← hL_g]; exact he_g
  have hje : ⟪(j : E3), (e : E3)⟫ = 0 := by rw [real_inner_comm, ← hL_j]; exact he_h
  have he_g' : ⟪(e : E3), (g : E3)⟫ = 0 := by rw [← hL_g]; exact he_g
  have he_j' : ⟪(e : E3), (j : E3)⟫ = 0 := by rw [← hL_j]; exact he_h
  have he1 : ⟪(e : E3), (e : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e, one_pow]
  have hsemiG_map : ∀ x ∈ L.toSet, ⟪(x : E3), (L.centerG : E3)⟫ = 0 →
      ∃ α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
        (x : E3) = Real.cos α • (g : E3) + Real.sin α • (e : E3) := by
    intro x hxL hx0
    rw [← hL_g]
    exact (hsemG x).mp (SphericalLune.mem_semicircleG_iff.mpr
      ⟨hx0, (SphericalLune.mem_toSet_iff.mp hxL).2⟩)
  have hsemiH_map : ∀ y ∈ L.toSet, ⟪(y : E3), (L.centerH : E3)⟫ = 0 →
      ∃ β ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
        (y : E3) = Real.cos β • (j : E3) + Real.sin β • (e : E3) := by
    intro y hyL hy0
    rw [← hL_j]
    exact (hsemH y).mp (SphericalLune.mem_semicircleH_iff.mpr
      ⟨hy0, (SphericalLune.mem_toSet_iff.mp hyL).1⟩)
  have hcG_g : ⟪(g : E3), (L.centerG : E3)⟫ = 0 := by
    rw [← hL_g]; exact (lune_basis_cos_delta L).2.2.2.1
  have hcH_j : ⟪(j : E3), (L.centerH : E3)⟫ = 0 := by
    rw [← hL_j]; exact (lune_basis_cos_delta L).2.2.2.2
  have hcG_nn : ∀ x ∈ C, 0 ≤ ⟪(x : E3), (L.centerG : E3)⟫ := fun x hx ↦ by
    rw [real_inner_comm]
    exact (SphericalLune.mem_toSet_iff.mp (hCL hx)).1
  have hcH_nn : ∀ y ∈ C, 0 ≤ ⟪(y : E3), (L.centerH : E3)⟫ := fun y hy ↦ by
    rw [real_inner_comm]
    exact (SphericalLune.mem_toSet_iff.mp (hCL hy)).2
  obtain ⟨αmin, αmax, hαmin_mem, hαmax_mem, f, h, hfE, hhE, hf_eq, hh_eq, hG_strict⟩ :=
    exists_arc_extreme_endpoints hC L hCL L.centerG g hgC hcG_nn hcG_g e heG he_g' hsemiG_map
  obtain ⟨βmin, βmax, hβmin_mem, hβmax_mem, i, k, hiE, hkE, hi_eq, hk_eq, hH_strict⟩ :=
    exists_arc_extreme_endpoints hC L hCL L.centerH j hjC hcH_nn hcH_j e heH he_j' hsemiH_map
  have hL0 : Real.pi / 2 < L.thickness := hL_thick ▸ hδ0
  have hLpi : L.thickness < Real.pi := hL_thick ▸ hδpi
  by_cases hg_ext : g ∈ sphericalExtremePoints C
  · by_cases hj_ext : j ∈ sphericalExtremePoints C
    · have hle : Metric.sphericalDist g j ≤ sphericalDiam (sphericalExtremePoints C) :=
        sphericalDist_le_sphericalDiam hg_ext hj_ext
      rw [hgj] at hle
      exact (two_mul_phi_le_self hδ0 hδpi).trans hle
    · obtain ⟨hβmin_lt, hβmax_gt⟩ := hH_strict hj_ext
      set bi := -βmin
      set bk := βmax
      have hbi_pos : 0 < bi := neg_pos.mpr hβmin_lt
      have hbk_pos : 0 < bk := hβmax_gt
      have hbi_le : bi ≤ Real.pi / 2 := by linarith [hβmin_mem.1]
      have hbk_le : bk ≤ Real.pi / 2 := hβmax_mem.2
      have hiH : i ∈ L.symm.semicircleG := by
        rw [SphericalLune.semicircleG_symm]
        exact (hsemH i).mpr ⟨βmin, ⟨hβmin_mem.1, by linarith [hβmin_mem.2, Real.pi_pos]⟩,
          by rwa [hL_j]⟩
      have hkH : k ∈ L.symm.semicircleG := by
        rw [SphericalLune.semicircleG_symm]
        exact (hsemH k).mpr ⟨βmax, ⟨by linarith [hβmax_mem.1, Real.pi_pos], hβmax_mem.2⟩,
          by rwa [hL_j]⟩
      by_cases hbi_phi : bi ≤ phi δ
      · have hdist_ji : Metric.sphericalDist L.symm.centerG_arc i = bi := by
          rw [SphericalLune.centerG_arc_symm, hL_j,
            sphericalDist_mk_mk hje 0 βmin
              (by rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_pos])
              j i (by simp) hi_eq]
          simp [bi, abs_of_pos hbi_pos]
        have hgi_ge : 2 * phi δ ≤ Metric.sphericalDist g i := by
          have h := dist_centerH_arc_ge_two_phi_of_dist_le_phi L.symm
            (by simpa using hL0) (by simpa using hLpi) hiH
            (by rw [hdist_ji, SphericalLune.thickness_symm, hL_thick]; exact hbi_phi)
          rwa [SphericalLune.thickness_symm, hL_thick, SphericalLune.centerH_arc_symm, hL_g,
            Metric.sphericalDist_comm] at h
        exact hgi_ge.trans (sphericalDist_le_sphericalDiam hg_ext hiE)
      · by_cases hbk_phi : bk ≤ phi δ
        · have hdist_jk : Metric.sphericalDist L.symm.centerG_arc k = bk := by
            rw [SphericalLune.centerG_arc_symm, hL_j,
              sphericalDist_mk_mk hje 0 βmax
                (by rw [zero_sub, abs_neg, abs_of_pos hbk_pos]; linarith [Real.pi_pos])
                j k (by simp) hk_eq, zero_sub, abs_neg, abs_of_pos hbk_pos]
          have hgk_ge : 2 * phi δ ≤ Metric.sphericalDist g k := by
            have h := dist_centerH_arc_ge_two_phi_of_dist_le_phi L.symm
              (by simpa using hL0) (by simpa using hLpi) hkH
              (by rw [hdist_jk, SphericalLune.thickness_symm, hL_thick]; exact hbk_phi)
            rwa [SphericalLune.thickness_symm, hL_thick, SphericalLune.centerH_arc_symm, hL_g,
              Metric.sphericalDist_comm] at h
          exact hgk_ge.trans (sphericalDist_le_sphericalDiam hg_ext hkE)
        · push Not at hbi_phi hbk_phi
          have hik_dist : Metric.sphericalDist i k = bi + bk := by
            have hdiff : |βmin - βmax| ≤ Real.pi := by
              rw [abs_of_nonpos (by linarith)]
              linarith [hbi_le, hbk_le]
            rw [sphericalDist_mk_mk hje βmin βmax hdiff i k hi_eq hk_eq,
              abs_of_nonpos (by linarith)]
            dsimp only [bi, bk]; ring
          have hik_ge : 2 * phi δ ≤ Metric.sphericalDist i k := by linarith
          exact hik_ge.trans (sphericalDist_le_sphericalDiam hiE hkE)
  · obtain ⟨hαmin_lt, hαmax_gt⟩ := hG_strict hg_ext
    set af := -αmin
    set ah := αmax
    have haf_pos : 0 < af := neg_pos.mpr hαmin_lt
    have hah_pos : 0 < ah := hαmax_gt
    have haf_le : af ≤ Real.pi / 2 := by linarith [hαmin_mem.1]
    have hah_le : ah ≤ Real.pi / 2 := hαmax_mem.2
    have hfG : f ∈ L.semicircleG :=
      (hsemG f).mpr ⟨αmin, ⟨hαmin_mem.1, by linarith [hαmin_mem.2, Real.pi_pos]⟩, by rwa [hL_g]⟩
    have hhG : h ∈ L.semicircleG :=
      (hsemG h).mpr ⟨αmax, ⟨by linarith [hαmax_mem.1, Real.pi_pos], hαmax_mem.2⟩, by rwa [hL_g]⟩
    by_cases hj_ext : j ∈ sphericalExtremePoints C
    · by_cases haf_phi : af ≤ phi δ
      · have hdist_gf : Metric.sphericalDist L.centerG_arc f = af := by
          rw [hL_g, sphericalDist_mk_mk hge 0 αmin
            (by rw [abs_of_nonneg (by linarith)]; linarith [Real.pi_pos]) g f (by simp) hf_eq]
          simp [af, abs_of_pos haf_pos]
        have hfj_ge : 2 * phi δ ≤ Metric.sphericalDist f j := by
          have h := dist_centerH_arc_ge_two_phi_of_dist_le_phi L hL0 hLpi hfG
            (by rw [hdist_gf, hL_thick]; exact haf_phi)
          rwa [hL_thick, hL_j] at h
        exact hfj_ge.trans (sphericalDist_le_sphericalDiam hfE hj_ext)
      · by_cases hah_phi : ah ≤ phi δ
        · have hdist_gh : Metric.sphericalDist L.centerG_arc h = ah := by
            rw [hL_g, sphericalDist_mk_mk hge 0 αmax
              (by rw [zero_sub, abs_neg, abs_of_pos hah_pos]; linarith [Real.pi_pos])
              g h (by simp) hh_eq, zero_sub, abs_neg, abs_of_pos hah_pos]
          have hhj_ge : 2 * phi δ ≤ Metric.sphericalDist h j := by
            have h1 := dist_centerH_arc_ge_two_phi_of_dist_le_phi L hL0 hLpi hhG
              (by rw [hdist_gh, hL_thick]; exact hah_phi)
            rwa [hL_thick, hL_j] at h1
          exact hhj_ge.trans (sphericalDist_le_sphericalDiam hhE hj_ext)
        · push Not at haf_phi hah_phi
          have hfh_dist : Metric.sphericalDist f h = af + ah := by
            have hdiff : |αmin - αmax| ≤ Real.pi := by
              rw [abs_of_nonpos (by linarith)]
              linarith [haf_le, hah_le]
            rw [sphericalDist_mk_mk hge αmin αmax hdiff f h hf_eq hh_eq,
              abs_of_nonpos (by linarith)]
            dsimp only [af, ah]; ring
          have hfh_ge : 2 * phi δ ≤ Metric.sphericalDist f h := by linarith
          exact hfh_ge.trans (sphericalDist_le_sphericalDiam hfE hhE)
    · obtain ⟨hβmin_lt, hβmax_gt⟩ := hH_strict hj_ext
      set bi := -βmin
      set bk := βmax
      have hbi_pos : 0 < bi := neg_pos.mpr hβmin_lt
      have hbk_pos : 0 < bk := hβmax_gt
      have hbi_le : bi ≤ Real.pi / 2 := by linarith [hβmin_mem.1]
      have hbk_le : bk ≤ Real.pi / 2 := hβmax_mem.2
      have hcases := lune_quad_angles_case_analysis hδ0 hδpi
        ⟨haf_pos, haf_le⟩ ⟨hah_pos, hah_le⟩ ⟨hbk_pos, hbk_le⟩ ⟨hbi_pos, hbi_le⟩
      rcases hcases with hfh | hki | hfk | hhi | hfi | hhk
      · have hfh_dist : Metric.sphericalDist f h = af + ah := by
          have hdiff : |αmin - αmax| ≤ Real.pi := by
            rw [abs_of_nonpos (by linarith)]
            linarith [haf_le, hah_le]
          rw [sphericalDist_mk_mk hge αmin αmax hdiff f h hf_eq hh_eq,
            abs_of_nonpos (by linarith)]
          dsimp only [af, ah]; ring
        exact (hfh_dist ▸ hfh).trans (sphericalDist_le_sphericalDiam hfE hhE)
      · have hik_dist : Metric.sphericalDist i k = bk + bi := by
          have hdiff : |βmin - βmax| ≤ Real.pi := by
            rw [abs_of_nonpos (by linarith)]
            linarith [hbi_le, hbk_le]
          rw [sphericalDist_mk_mk hje βmin βmax hdiff i k hi_eq hk_eq,
            abs_of_nonpos (by linarith)]
          dsimp only [bi, bk]; ring
        exact (hik_dist ▸ hki).trans (sphericalDist_le_sphericalDiam hiE hkE)
      · have hfk_dot : ⟪(f : E3), (k : E3)⟫ =
            Real.cos af * Real.cos bk * Real.cos δ - Real.sin af * Real.sin bk := by
          have hdot := sphericalDist_cross_mk he1 hge he_j' hcos_δ f k αmin βmax hf_eq hk_eq
          have hc : Real.cos αmin = Real.cos af := by
            rw [show αmin = -af by dsimp [af]; ring, Real.cos_neg]
          have hs : Real.sin αmin = -Real.sin af := by
            rw [show αmin = -af by dsimp [af]; ring, Real.sin_neg]
          rw [hc, hs] at hdot; linarith
        exact (le_sphericalDist_of_cos_le hδ0 hδpi (hfk_dot ▸ hfk)).trans
          (sphericalDist_le_sphericalDiam hfE hkE)
      · have hhi_dot : ⟪(h : E3), (i : E3)⟫ =
            Real.cos ah * Real.cos bi * Real.cos δ - Real.sin ah * Real.sin bi := by
          have hdot := sphericalDist_cross_mk he1 hge he_j' hcos_δ h i αmax βmin hh_eq hi_eq
          have hc : Real.cos βmin = Real.cos bi := by
            rw [show βmin = -bi by dsimp [bi]; ring, Real.cos_neg]
          have hs : Real.sin βmin = -Real.sin bi := by
            rw [show βmin = -bi by dsimp [bi]; ring, Real.sin_neg]
          rw [hc, hs] at hdot; linarith
        exact (le_sphericalDist_of_cos_le hδ0 hδpi (hhi_dot ▸ hhi)).trans
          (sphericalDist_le_sphericalDiam hhE hiE)
      · have hfi_dot : ⟪(f : E3), (i : E3)⟫ =
            Real.cos af * Real.cos bi * Real.cos δ + Real.sin af * Real.sin bi := by
          have hdot := sphericalDist_cross_mk he1 hge he_j' hcos_δ f i αmin βmin hf_eq hi_eq
          have hc1 : Real.cos αmin = Real.cos af := by
            rw [show αmin = -af by dsimp [af]; ring, Real.cos_neg]
          have hs1 : Real.sin αmin = -Real.sin af := by
            rw [show αmin = -af by dsimp [af]; ring, Real.sin_neg]
          have hc2 : Real.cos βmin = Real.cos bi := by
            rw [show βmin = -bi by dsimp [bi]; ring, Real.cos_neg]
          have hs2 : Real.sin βmin = -Real.sin bi := by
            rw [show βmin = -bi by dsimp [bi]; ring, Real.sin_neg]
          rw [hc1, hs1, hc2, hs2] at hdot; linarith
        exact (le_sphericalDist_of_cos_le hδ0 hδpi (hfi_dot ▸ hfi)).trans
          (sphericalDist_le_sphericalDiam hfE hiE)
      · have hhk_dot : ⟪(h : E3), (k : E3)⟫ =
            Real.cos ah * Real.cos bk * Real.cos δ + Real.sin ah * Real.sin bk :=
          sphericalDist_cross_mk he1 hge he_j' hcos_δ h k αmax βmax hh_eq hk_eq
        exact (le_sphericalDist_of_cos_le hδ0 hδpi (hhk_dot ▸ hhk)).trans
          (sphericalDist_le_sphericalDiam hhE hkE)

end Papers.arxiv_2412_12388
