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

public import Papers.arxiv_2412_12388.MainTheorem
public import Papers.arxiv_2412_12388.Sharpness

/-!
# Linear Extreme-Point Diameter Bound and Sharpness of $2 / 3$ (`arXiv:2412.12388` Section 5)

Formalization of Section 5 of Marek Lassak (`arXiv:2412.12388`): the strict inequality
$\varphi(\delta) > \delta / 3$ on $(0, \pi)$, the linear extreme-point diameter lower bound
$\mathrm{diam}(E(C)) > \frac{2}{3}\mathrm{diam}(C)$ for every spherical convex body $C \subset S^2$
with $\mathrm{diam}(C) \in (\pi / 2, \pi)$, and its sharpness via the limit of regular spherical
triangles $T(\delta)$ as $\delta \to \pi^-$.

## Main declarations

- `Papers.arxiv_2412_12388.phi_gt_div_three`: $\varphi(\delta) > \delta / 3$ for every
  $\delta \in (0, \pi)$.
- `Papers.arxiv_2412_12388.corollary_diam_sphericalExtremePoints_gt`:
  $\mathrm{diam}(E(C)) > \frac{2}{3}\mathrm{diam}(C)$ for every spherical convex body
  $C \subset S^2$ with $\mathrm{diam}(C) \in (\pi / 2, \pi)$.
- `Papers.arxiv_2412_12388.tendsto_diam_ratio_sphericalEquilateralTriangle`: as
  $\delta \to \pi^-$, $\mathrm{diam}(E(T(\delta))) / \mathrm{diam}(T(\delta)) \to 2 / 3$.
- `Papers.arxiv_2412_12388.corollary_sharpness`: for every $c > 2 / 3$, there exists a spherical
  convex body $C \subset S^2$ with $\mathrm{diam}(C) \in (\pi / 2, \pi)$ and
  $\mathrm{diam}(E(C)) < c \cdot \mathrm{diam}(C)$.

## Source correspondence

- `SphericalQuadrilateralJUNE25h++.TEX`, Section 5 (Corollary and sharpness of $2 / 3$,
  lines 561–588), `arXiv:2412.12388` (dated `2025-06-26`).
-/

public section

namespace Papers.arxiv_2412_12388

open Real Set Filter

/-- Strict lower bound $\varphi(\delta) > \delta / 3$ for every $\delta \in (0, \pi)$. -/
theorem phi_gt_div_three {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ < Real.pi) :
    δ / 3 < phi δ := by
  set z := Real.cos (δ / 3)
  have hz_mem : δ / 3 ∈ Ioo (0 : ℝ) (Real.pi / 3) := ⟨by linarith, by linarith⟩
  have hz_gt : 1 / 2 < z := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨hz_mem.1.le, by linarith [hz_mem.2, Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hz_mem.2
  have hz_lt : z < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hz_mem.1.le, by linarith [hz_mem.2, Real.pi_pos]⟩ hz_mem.1
  have hcos_triple : Real.cos δ = 4 * z ^ 3 - 3 * z := by
    have h1 := Real.cos_three_mul (δ / 3)
    rw [show 3 * (δ / 3) = δ by ring] at h1
    exact h1
  have hdiff_pos : 0 < (4 * z - Real.cos δ) ^ 2 - (Real.cos δ ^ 2 + 8) := by
    rw [hcos_triple]
    have hid : (4 * z - (4 * z ^ 3 - 3 * z)) ^ 2 - ((4 * z ^ 3 - 3 * z) ^ 2 + 8) =
        8 * (4 * z ^ 2 - 1) * (1 - z ^ 2) := by ring
    rw [hid]
    have h4z2 : 0 < 4 * z ^ 2 - 1 := by nlinarith
    have h1z2 : 0 < 1 - z ^ 2 := by nlinarith
    positivity
  have h4z_pos : 0 < 4 * z - Real.cos δ := by
    rw [hcos_triple]
    have : 4 * z - (4 * z ^ 3 - 3 * z) = z * (7 - 4 * z ^ 2) := by ring
    rw [this]
    have h7 : 0 < 7 - 4 * z ^ 2 := by nlinarith
    positivity
  have hsqrt_lt : Real.sqrt (Real.cos δ ^ 2 + 8) < 4 * z - Real.cos δ := by
    refine (Real.sqrt_lt' h4z_pos).mpr ?_
    linarith
  have harg_lt : (Real.cos δ + Real.sqrt (Real.cos δ ^ 2 + 8)) / 4 < z := by linarith
  have harg_gt : -1 ≤ (Real.cos δ + Real.sqrt (Real.cos δ ^ 2 + 8)) / 4 := by
    have h1 := Real.neg_one_le_cos δ
    have h2 : 0 ≤ Real.sqrt (Real.cos δ ^ 2 + 8) := Real.sqrt_nonneg _
    linarith
  have harg_le : (Real.cos δ + Real.sqrt (Real.cos δ ^ 2 + 8)) / 4 ≤ 1 := by
    have h1 : Real.cos δ ^ 2 ≤ 1 := Real.cos_sq_le_one δ
    have h2 : Real.sqrt (Real.cos δ ^ 2 + 8) ≤ 3 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have h3 : Real.cos δ ≤ 1 := Real.cos_le_one δ
    linarith
  rw [phi_def]
  have hpi_mem : δ / 3 ∈ Icc (0 : ℝ) Real.pi := ⟨hz_mem.1.le, by linarith [Real.pi_pos]⟩
  have hphi_mem : Real.arccos ((Real.cos δ + Real.sqrt (Real.cos δ ^ 2 + 8)) / 4) ∈
      Icc (0 : ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  refine (Real.strictAntiOn_cos.lt_iff_gt hphi_mem hpi_mem).mp ?_
  rw [Real.cos_arccos harg_gt harg_le]
  exact harg_lt

/-- For every spherical convex body $C \subset S^2$ with $\mathrm{diam}(C) \in (\pi / 2, \pi)$,
$$\mathrm{diam}(E(C)) > \frac{2}{3} \mathrm{diam}(C).$$ -/
theorem corollary_diam_sphericalExtremePoints_gt {C : Set S2} (hC : IsSphericalConvexBody C)
    (hδ0 : Real.pi / 2 < sphericalDiam C) (hδpi : sphericalDiam C < Real.pi) :
    (2 / 3 : ℝ) * sphericalDiam C < sphericalDiam (sphericalExtremePoints C) := by
  have hthm := diam_sphericalExtremePoints_ge hC hδ0 hδpi
  have hphi := phi_gt_div_three (by linarith [Real.pi_pos]) hδpi
  linarith

/-- As the altitude $\delta$ of the regular spherical triangle $T(\delta)$ approaches $\pi$ from
below, the ratio $\mathrm{diam}(E(T(\delta))) / \mathrm{diam}(T(\delta))$ converges to $2 / 3$. -/
theorem tendsto_diam_ratio_sphericalEquilateralTriangle :
    Tendsto
      (fun δ ↦ sphericalDiam (sphericalExtremePoints (sphericalEquilateralTriangle δ)) /
        sphericalDiam (sphericalEquilateralTriangle δ))
      (nhdsWithin Real.pi (Iio Real.pi)) (nhds (2 / 3)) := by
  have hphi_cont : Continuous phi := by
    rw [funext phi_def]
    exact Real.continuous_arccos.comp
      (((Real.continuous_cos.add (Real.continuous_sqrt.comp
        ((Real.continuous_cos.pow 2).add continuous_const))).div_const 4))
  have hphi_pi : phi Real.pi = Real.pi / 3 := by
    rw [phi_def, Real.cos_pi, show (-1 : ℝ) ^ 2 + 8 = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), show (-1 + 3 : ℝ) / 4 = 1 / 2 by norm_num,
      ← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hphi_lim : Tendsto phi (nhdsWithin Real.pi (Iio Real.pi)) (nhds (Real.pi / 3)) :=
    hphi_pi ▸ tendsto_nhdsWithin_of_tendsto_nhds (hphi_cont.tendsto Real.pi)
  have hratio_lim :
      Tendsto (fun δ ↦ 2 * phi δ / δ) (nhdsWithin Real.pi (Iio Real.pi)) (nhds (2 / 3)) := by
    have hval : 2 * (Real.pi / 3) / Real.pi = (2 / 3 : ℝ) := by
      field_simp [Real.pi_ne_zero]
    rw [← hval]
    exact (tendsto_const_nhds.mul hphi_lim).div
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) Real.pi_ne_zero
  refine hratio_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)] with δ hδ
  rw [sphericalDiam_extremePoints_sphericalEquilateralTriangle hδ.1 hδ.2,
    sphericalDiam_sphericalEquilateralTriangle hδ.1 hδ.2]

/-- The constant $2 / 3$ in the universal extreme-point diameter lower bound is sharp: for every
$c > 2 / 3$, there exists a spherical convex body $C \subset S^2$ with
$\mathrm{diam}(C) \in (\pi / 2, \pi)$ and $\mathrm{diam}(E(C)) < c \cdot \mathrm{diam}(C)$. -/
theorem corollary_sharpness {c : ℝ} (hc : 2 / 3 < c) :
    ∃ C : Set S2, IsSphericalConvexBody C ∧
      Real.pi / 2 < sphericalDiam C ∧ sphericalDiam C < Real.pi ∧
      sphericalDiam (sphericalExtremePoints C) < c * sphericalDiam C := by
  set δ := max (Real.pi * 3 / 4) (Real.pi / (3 * c / 2))
  have h3c2_gt1 : 1 < 3 * c / 2 := by linarith
  have hdiv_lt : Real.pi / (3 * c / 2) < Real.pi :=
    div_lt_self Real.pi_pos h3c2_gt1
  have hδ0 : Real.pi / 2 < δ := lt_of_lt_of_le (by linarith [Real.pi_pos]) (le_max_left _ _)
  have hδpi : δ < Real.pi := max_lt (by linarith [Real.pi_pos]) hdiv_lt
  obtain ⟨C, hC, hdiam, hext⟩ := theorem2_sharpness hδ0 hδpi
  refine ⟨C, hC, hdiam ▸ hδ0, hdiam ▸ hδpi, ?_⟩
  have hφ_mem : phi δ ∈ Ioo (Real.pi / 4) (Real.pi / 3) :=
    image_phi_Ioo ▸ ⟨δ, ⟨hδ0, hδpi⟩, rfl⟩
  have hlt1 : 2 * phi δ < 2 * Real.pi / 3 := by linarith [hφ_mem.2]
  have hlt2 : Real.pi / (3 * c / 2) ≤ δ := le_max_right _ _
  have hlt3 : 2 * Real.pi / 3 ≤ c * δ := by
    have hpos : 0 < 3 * c / 2 := by linarith
    have hmul := (div_le_iff₀ hpos).mp hlt2
    linarith
  rw [hext, hdiam]
  linarith

end Papers.arxiv_2412_12388
