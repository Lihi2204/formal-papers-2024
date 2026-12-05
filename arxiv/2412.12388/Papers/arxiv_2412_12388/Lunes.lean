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
# Properties of $\varphi(\delta)$ and Minimum Distance on Lunes (`arXiv:2412.12388` Section 2)

Formalization of the first half of Section 2 of Marek Lassak (`arXiv:2412.12388`): analytic
properties of $\varphi(\delta)$, the orthonormal frame associated with the bounding semicircles of a
spherical lune, and the minimum-distance property across opposite bounding semicircles of a lune of
thickness strictly greater than $\pi / 2$.

## Main declarations

- `Papers.arxiv_2412_12388.strictMonoOn_phi`, `Papers.arxiv_2412_12388.injOn_phi`,
  `Papers.arxiv_2412_12388.image_phi_Ioo`, `Papers.arxiv_2412_12388.cos_eq_of_phi`,
  `Papers.arxiv_2412_12388.cos_two_mul_phi`: strict monotonicity, injectivity, range
  $(\pi / 4, \pi / 3)$, and cosine identities for $\varphi(\delta)$ on $(\pi / 2, \pi)$.
- `Papers.arxiv_2412_12388.lune_basis_cos_delta`,
  `Papers.arxiv_2412_12388.sphericalDist_centerG_arc_centerH_arc`,
  `Papers.arxiv_2412_12388.orthonormal_decomp_E3`,
  `Papers.arxiv_2412_12388.exists_lune_corner_vector`: semicircle-center distance and canonical
  corner vector parametrization of the bounding semicircles $G/H$ and $H/G$.
- `Papers.arxiv_2412_12388.sphericalDist_ge_min_of_mem_sphericalArc_lune`,
  `Papers.arxiv_2412_12388.sphericalDist_ge_min_of_mem_sphericalArc_lune_symm`: minimum-distance
  inequality $|qv| \ge \min\{|qu|, |qz|\}$ across opposite bounding semicircles of a thick lune.

## Source correspondence

- `SphericalQuadrilateralJUNE25h++.TEX`, Section 2 (`\label{one-valued}` Lemma 1, lines 122–137;
  `\label{min}` Lemma 2, lines 143–152), `arXiv:2412.12388` (dated `2025-06-26`).
-/

public section

namespace Papers.arxiv_2412_12388

open Real Set
open scoped RealInnerProductSpace

/-! ### Analytic properties of $\varphi(\delta)$ -/

section PhiProperties

/-- Bounds $(1/2, \sqrt{2}/2)$ on the cosine argument of $\varphi(\delta)$ for
$\delta \in (\pi / 2, \pi)$. -/
lemma phiArg_bounds {δ : ℝ} (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi) :
    1 / 2 < (Real.cos δ + Real.sqrt (Real.cos δ ^ 2 + 8)) / 4 ∧
      (Real.cos δ + Real.sqrt (Real.cos δ ^ 2 + 8)) / 4 < Real.sqrt 2 / 2 := by
  have hcos_neg : Real.cos δ < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt hδ0 (by linarith [Real.pi_pos])
  have hcos_gt : -1 < Real.cos δ := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨by linarith [hδ0, Real.pi_pos], hδpi.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hδpi
  set c := Real.cos δ
  set r := Real.sqrt (c ^ 2 + 8)
  have hr_sq : r ^ 2 = c ^ 2 + 8 := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have h1 : 2 < c + r := by
    have hgt : 2 - c < r := by
      have hsq : (2 - c) ^ 2 < r ^ 2 := by rw [hr_sq]; nlinarith
      nlinarith
    linarith
  have h2 : c + r < 2 * Real.sqrt 2 := by
    have hlt : r < 2 * Real.sqrt 2 - c := by
      have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq : r ^ 2 < (2 * Real.sqrt 2 - c) ^ 2 := by
        rw [hr_sq]
        have h2c : 0 < (-c) * Real.sqrt 2 :=
          mul_pos (neg_pos.mpr hcos_neg) (Real.sqrt_pos.mpr (by norm_num))
        nlinarith [hrt2]
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact ⟨by linarith, by linarith⟩

/-- For $\delta \in (\pi / 2, \pi)$, $\varphi(\delta) \in (\pi / 4, \pi / 3)$. -/
lemma phi_mem_Ioo {δ : ℝ} (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi) :
    phi δ ∈ Ioo (Real.pi / 4) (Real.pi / 3) := by
  obtain ⟨h1, h2⟩ := phiArg_bounds hδ0 hδpi
  have hmem : (Real.cos δ + Real.sqrt (Real.cos δ ^ 2 + 8)) / 4 ∈ Icc (-1 : ℝ) 1 := by
    have hrt2 : Real.sqrt 2 / 2 < 1 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact ⟨by linarith, by linarith⟩
  have hpi4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hpi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  rw [phi_def]
  constructor
  · rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 4) (by linarith [Real.pi_pos]),
      hpi4]
    exact Real.arccos_lt_arccos hmem.1 h2 (by rw [← hpi4]; exact Real.cos_le_one _)
  · rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 3) (by linarith [Real.pi_pos]),
      hpi3]
    exact Real.arccos_lt_arccos (by norm_num) h1 hmem.2

/-- Exact evaluation $\cos(\varphi(\delta)) = (\cos\delta + \sqrt{\cos^2\delta + 8}) / 4$
for $\delta \in (\pi / 2, \pi)$. -/
lemma cos_phi {δ : ℝ} (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi) :
    Real.cos (phi δ) = (Real.cos δ + Real.sqrt (Real.cos δ ^ 2 + 8)) / 4 := by
  obtain ⟨h1, h2⟩ := phiArg_bounds hδ0 hδpi
  have hrt2 : Real.sqrt 2 / 2 < 1 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [phi_def]
  exact Real.cos_arccos (by linarith) (by linarith)

/-- Positivity of $\sin(\varphi(\delta))$ for $\delta \in (\pi / 2, \pi)$. -/
lemma sin_phi_pos {δ : ℝ} (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi) :
    0 < Real.sin (phi δ) := by
  have hmem := phi_mem_Ioo hδ0 hδpi
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hmem.1, Real.pi_pos])
    (by linarith [hmem.2, Real.pi_pos])

/-- Positivity of $\cos(\varphi(\delta))$ for $\delta \in (\pi / 2, \pi)$. -/
lemma cos_phi_pos {δ : ℝ} (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi) :
    0 < Real.cos (phi δ) := by
  have hmem := phi_mem_Ioo hδ0 hδpi
  exact Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hmem.1, Real.pi_pos], by linarith [hmem.2, Real.pi_pos]⟩

/-- Algebraic relation characterizing $\varphi(\delta)$:
$\cos \delta = (2 \cos^2 \varphi(\delta) - 1) / \cos \varphi(\delta)$. -/
theorem cos_eq_of_phi {δ : ℝ} (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi) :
    Real.cos δ = (2 * Real.cos (phi δ) ^ 2 - 1) / Real.cos (phi δ) := by
  have hcp := cos_phi hδ0 hδpi
  have hcpos := cos_phi_pos hδ0 hδpi
  have hr2 : Real.sqrt (Real.cos δ ^ 2 + 8) ^ 2 = Real.cos δ ^ 2 + 8 :=
    Real.sq_sqrt (by positivity)
  have hquad : 2 * Real.cos (phi δ) ^ 2 - 1 = Real.cos (phi δ) * Real.cos δ := by
    have h4 : 4 * Real.cos (phi δ) - Real.cos δ = Real.sqrt (Real.cos δ ^ 2 + 8) := by linarith
    have hsq : (4 * Real.cos (phi δ) - Real.cos δ) ^ 2 = Real.cos δ ^ 2 + 8 := by
      rw [h4, hr2]
    linarith
  exact (eq_div_iff hcpos.ne').mpr (by linarith)

/-- Double-angle cosine relation: $\cos(2\varphi(\delta)) = \cos\varphi(\delta) \cos\delta$. -/
theorem cos_two_mul_phi {δ : ℝ} (hδ0 : Real.pi / 2 < δ) (hδpi : δ < Real.pi) :
    Real.cos (2 * phi δ) = Real.cos (phi δ) * Real.cos δ := by
  rw [Real.cos_two_mul]
  have hcpos := cos_phi_pos hδ0 hδpi
  have h := cos_eq_of_phi hδ0 hδpi
  have h1 := (eq_div_iff hcpos.ne').mp h
  linarith

/-- Strict monotonicity of $\varphi$ on $(\pi / 2, \pi)$. -/
theorem strictMonoOn_phi : StrictMonoOn phi (Ioo (Real.pi / 2) Real.pi) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  have hmem₁ := phi_mem_Ioo hδ₁.1 hδ₁.2
  have hmem₂ := phi_mem_Ioo hδ₂.1 hδ₂.2
  have hc₁ := cos_phi hδ₁.1 hδ₁.2
  have hc₂ := cos_phi hδ₂.1 hδ₂.2
  have hcos_lt : Real.cos δ₂ < Real.cos δ₁ :=
    Real.strictAntiOn_cos ⟨by linarith [hδ₁.1, Real.pi_pos], hδ₁.2.le⟩
      ⟨by linarith [hδ₂.1, Real.pi_pos], hδ₂.2.le⟩ hlt
  have harg_lt : (Real.cos δ₂ + Real.sqrt (Real.cos δ₂ ^ 2 + 8)) / 4 <
      (Real.cos δ₁ + Real.sqrt (Real.cos δ₁ ^ 2 + 8)) / 4 := by
    have hr1 : Real.sqrt (Real.cos δ₁ ^ 2 + 8) ^ 2 = Real.cos δ₁ ^ 2 + 8 :=
      Real.sq_sqrt (by positivity)
    have hr2 : Real.sqrt (Real.cos δ₂ ^ 2 + 8) ^ 2 = Real.cos δ₂ ^ 2 + 8 :=
      Real.sq_sqrt (by positivity)
    have hr1_pos : 0 < Real.sqrt (Real.cos δ₁ ^ 2 + 8) := Real.sqrt_pos.mpr (by positivity)
    have hr2_pos : 0 < Real.sqrt (Real.cos δ₂ ^ 2 + 8) := Real.sqrt_pos.mpr (by positivity)
    have hsum_pos : 0 < Real.sqrt (Real.cos δ₁ ^ 2 + 8) + Real.sqrt (Real.cos δ₂ ^ 2 + 8) := by
      positivity
    have hdiff_r : Real.sqrt (Real.cos δ₁ ^ 2 + 8) - Real.sqrt (Real.cos δ₂ ^ 2 + 8) =
        ((Real.cos δ₁ - Real.cos δ₂) * (Real.cos δ₁ + Real.cos δ₂)) /
          (Real.sqrt (Real.cos δ₁ ^ 2 + 8) + Real.sqrt (Real.cos δ₂ ^ 2 + 8)) := by
      rw [eq_div_iff hsum_pos.ne']
      linarith [hr1, hr2]
    have hc1_gt : -1 < Real.cos δ₁ := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨by linarith [hδ₁.1, Real.pi_pos], hδ₁.2.le⟩
        ⟨Real.pi_pos.le, le_rfl⟩ hδ₁.2
    have hc2_gt : -1 < Real.cos δ₂ := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨by linarith [hδ₂.1, Real.pi_pos], hδ₂.2.le⟩
        ⟨Real.pi_pos.le, le_rfl⟩ hδ₂.2
    have hbd : -(Real.cos δ₁ + Real.cos δ₂) <
        Real.sqrt (Real.cos δ₁ ^ 2 + 8) + Real.sqrt (Real.cos δ₂ ^ 2 + 8) := by
      have hrt : 2 < Real.sqrt (Real.cos δ₁ ^ 2 + 8) := by nlinarith [hr1]
      have hrt' : 2 < Real.sqrt (Real.cos δ₂ ^ 2 + 8) := by nlinarith [hr2]
      linarith
    have hnum : (Real.cos δ₁ - Real.cos δ₂) *
        (Real.sqrt (Real.cos δ₁ ^ 2 + 8) + Real.sqrt (Real.cos δ₂ ^ 2 + 8) +
          (Real.cos δ₁ + Real.cos δ₂)) > 0 := mul_pos (by linarith) (by linarith)
    have hsum_lt : Real.cos δ₂ + Real.sqrt (Real.cos δ₂ ^ 2 + 8) <
        Real.cos δ₁ + Real.sqrt (Real.cos δ₁ ^ 2 + 8) := by
      have hdiv_pos : 0 < ((Real.cos δ₁ - Real.cos δ₂) *
          (Real.sqrt (Real.cos δ₁ ^ 2 + 8) + Real.sqrt (Real.cos δ₂ ^ 2 + 8) +
            (Real.cos δ₁ + Real.cos δ₂))) /
          (Real.sqrt (Real.cos δ₁ ^ 2 + 8) + Real.sqrt (Real.cos δ₂ ^ 2 + 8)) :=
        div_pos hnum hsum_pos
      have hrew : ((Real.cos δ₁ - Real.cos δ₂) *
          (Real.sqrt (Real.cos δ₁ ^ 2 + 8) + Real.sqrt (Real.cos δ₂ ^ 2 + 8) +
            (Real.cos δ₁ + Real.cos δ₂))) /
          (Real.sqrt (Real.cos δ₁ ^ 2 + 8) + Real.sqrt (Real.cos δ₂ ^ 2 + 8)) =
          (Real.cos δ₁ - Real.cos δ₂) +
            (Real.sqrt (Real.cos δ₁ ^ 2 + 8) - Real.sqrt (Real.cos δ₂ ^ 2 + 8)) := by
        rw [hdiff_r]; field_simp [hsum_pos.ne']
      linarith
    linarith
  have hcos_phi_lt : Real.cos (phi δ₂) < Real.cos (phi δ₁) := by rw [hc₁, hc₂]; exact harg_lt
  exact (Real.strictAntiOn_cos.lt_iff_gt
    ⟨by linarith [hmem₂.1, Real.pi_pos], by linarith [hmem₂.2, Real.pi_pos]⟩
    ⟨by linarith [hmem₁.1, Real.pi_pos], by linarith [hmem₁.2, Real.pi_pos]⟩).mp hcos_phi_lt

/-- Injectivity of $\varphi$ on $(\pi / 2, \pi)$. -/
theorem injOn_phi : InjOn phi (Ioo (Real.pi / 2) Real.pi) :=
  strictMonoOn_phi.injOn

/-- Exact image $\varphi((\pi / 2, \pi)) = (\pi / 4, \pi / 3)$. -/
theorem image_phi_Ioo : phi '' Ioo (Real.pi / 2) Real.pi = Ioo (Real.pi / 4) (Real.pi / 3) := by
  apply Subset.antisymm
  · rintro _ ⟨δ, hδ, rfl⟩; exact phi_mem_Ioo hδ.1 hδ.2
  · intro ψ hψ
    have hcos_mem : Real.cos ψ ∈ Ioo (1 / 2 : ℝ) (Real.sqrt 2 / 2) := by
      rw [← Real.cos_pi_div_three, ← Real.cos_pi_div_four]
      exact ⟨Real.strictAntiOn_cos ⟨by linarith [hψ.1, Real.pi_pos],
          by linarith [hψ.2, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hψ.2,
        Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [hψ.1, Real.pi_pos], by linarith [hψ.2, Real.pi_pos]⟩ hψ.1⟩
    set x := Real.cos ψ
    set c := (2 * x ^ 2 - 1) / x
    have hx_pos : 0 < x := by linarith [hcos_mem.1]
    have hx_sq_lt : x ^ 2 < 1 / 2 := by
      have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [hcos_mem.2]
    have hx_sq_gt : 1 / 4 < x ^ 2 := by nlinarith [hcos_mem.1]
    have hc_neg : c < 0 := div_neg_of_neg_of_pos (by linarith) hx_pos
    have hc_gt : -1 < c := by rw [lt_div_iff₀ hx_pos]; nlinarith [hcos_mem.1]
    set δ := Real.arccos c
    have hδ0 : Real.pi / 2 < δ := by
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos hc_gt.le hc_neg (by norm_num)
    have hδpi : δ < Real.pi := by
      rw [← Real.arccos_neg_one]
      exact Real.arccos_lt_arccos le_rfl hc_gt (by linarith)
    have hcosδ : Real.cos δ = c := Real.cos_arccos hc_gt.le (by linarith)
    have h4x_sub : 4 * x - c = (2 * x ^ 2 + 1) / x := by
      dsimp [c]; field_simp [hx_pos.ne']; ring
    have hrt : Real.sqrt (c ^ 2 + 8) = 4 * x - c := by
      have hsq : c ^ 2 + 8 = ((2 * x ^ 2 + 1) / x) ^ 2 := by
        dsimp [c]; field_simp [hx_pos.ne']; ring
      rw [hsq, Real.sqrt_sq (div_nonneg (by positivity) hx_pos.le), ← h4x_sub]
    have hphi_eq : phi δ = ψ := by
      have h1 : Real.cos (phi δ) = Real.cos ψ := by
        rw [cos_phi hδ0 hδpi, hcosδ, hrt]; ring
      exact Real.injOn_cos
        ⟨by linarith [(phi_mem_Ioo hδ0 hδpi).1, Real.pi_pos],
          by linarith [(phi_mem_Ioo hδ0 hδpi).2, Real.pi_pos]⟩
        ⟨by linarith [hψ.1, Real.pi_pos], by linarith [hψ.2, Real.pi_pos]⟩ h1
    exact ⟨δ, ⟨hδ0, hδpi⟩, hphi_eq⟩

end PhiProperties

/-! ### Semicircle parametrization and minimum distance on thick lunes -/

section LuneGeometry

/-- Orthonormality and cosine-thickness relations for `L.centerG_arc` and `L.centerH_arc`. -/
lemma lune_basis_cos_delta (L : SphericalLune) :
    ⟪(L.centerG_arc : E3), (L.centerH_arc : E3)⟫ = Real.cos L.thickness ∧
      0 < ⟪(L.centerG_arc : E3), (L.centerH : E3)⟫ ∧
      0 < ⟪(L.centerH_arc : E3), (L.centerG : E3)⟫ ∧
      ⟪(L.centerG_arc : E3), (L.centerG : E3)⟫ = 0 ∧
      ⟪(L.centerH_arc : E3), (L.centerH : E3)⟫ = 0 := by
  set cG : E3 := (L.centerG : E3)
  set cH : E3 := (L.centerH : E3)
  set d := ⟪cG, cH⟫
  have hcG : ‖cG‖ = 1 := norm_eq_of_mem_sphere L.centerG
  have hcH : ‖cH‖ = 1 := norm_eq_of_mem_sphere L.centerH
  have hd_lt : |d| < 1 := by
    rw [abs_lt]
    exact ⟨lt_of_le_of_ne (Metric.inner_unitSphere_mem_Icc L.centerG L.centerH).1
        (fun h ↦ L.ne_neg_center ((Metric.inner_unitSphere_eq_neg_one_iff _ _).mp h.symm)),
      lt_of_le_of_ne (Metric.inner_unitSphere_mem_Icc L.centerG L.centerH).2
        (fun h ↦ L.ne_center ((Metric.inner_unitSphere_eq_one_iff _ _).mp h))⟩
  have h1md2 : 0 < 1 - d ^ 2 := by
    have : d ^ 2 < 1 := by
      have hab : |d| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg d]) hd_lt
      rwa [sq_abs, one_pow] at hab
    linarith
  have hv1 : ‖cH - d • cG‖ = Real.sqrt (1 - d ^ 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt h1md2.le, norm_sub_sq_real, hcH, norm_smul, Real.norm_eq_abs, hcG,
      inner_smul_right, real_inner_comm cG cH]
    change 1 ^ 2 - 2 * (d * d) + (|d| * 1) ^ 2 = 1 - d ^ 2
    rw [mul_one, one_pow, sq_abs]; ring
  have hv2 : ‖cG - d • cH‖ = Real.sqrt (1 - d ^ 2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt h1md2.le, norm_sub_sq_real, hcG, norm_smul, Real.norm_eq_abs, hcH,
      inner_smul_right]
    change 1 ^ 2 - 2 * (d * d) + (|d| * 1) ^ 2 = 1 - d ^ 2
    rw [mul_one, one_pow, sq_abs]; ring
  have hs_pos : 0 < Real.sqrt (1 - d ^ 2) := Real.sqrt_pos.mpr h1md2
  have hcG_arc : (L.centerG_arc : E3) = (Real.sqrt (1 - d ^ 2))⁻¹ • (cH - d • cG) := by
    rw [SphericalLune.centerG_arc_def]
    dsimp only
    rw [show (L.centerH : E3) - ⟪(L.centerG : E3), (L.centerH : E3)⟫ • (L.centerG : E3) =
      cH - d • cG from rfl, hv1]
  have hd_comm : ⟪cH, cG⟫ = d := by rw [real_inner_comm]
  have hcH_arc : (L.centerH_arc : E3) = (Real.sqrt (1 - d ^ 2))⁻¹ • (cG - d • cH) := by
    rw [SphericalLune.centerH_arc_def]
    dsimp only
    rw [show (L.centerG : E3) - ⟪(L.centerH : E3), (L.centerG : E3)⟫ • (L.centerH : E3) =
      cG - d • cH by rw [hd_comm], hv2]
  have hcGG : ⟪cG, cG⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hcG, one_pow]
  have hcHH : ⟪cH, cH⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hcH, one_pow]
  have hcos_th : Real.cos L.thickness = -d := by
    rw [SphericalLune.thickness_def, Real.cos_pi_sub, Metric.cos_sphericalDist]
  have hsq : Real.sqrt (1 - d ^ 2) * Real.sqrt (1 - d ^ 2) = 1 - d ^ 2 :=
    Real.mul_self_sqrt h1md2.le
  have hsq2 : Real.sqrt (1 - d ^ 2) ^ 2 = 1 - d ^ 2 := Real.sq_sqrt h1md2.le
  have h12 : ⟪(L.centerG_arc : E3), (L.centerH_arc : E3)⟫ = Real.cos L.thickness := by
    rw [hcG_arc, hcH_arc, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      hcGG, hcHH, hd_comm, hcos_th]
    change (Real.sqrt (1 - d ^ 2))⁻¹ * ((Real.sqrt (1 - d ^ 2))⁻¹ *
      ((d - d * 1) - (d * 1 - d * (d * d)))) = -d
    have hid : (d - d * 1) - (d * 1 - d * (d * d)) = -d * (1 - d ^ 2) := by ring
    rw [hid]
    field_simp [hs_pos.ne']
    rw [hsq2]
  have hGH : ⟪(L.centerG_arc : E3), cH⟫ = Real.sqrt (1 - d ^ 2) := by
    rw [hcG_arc, real_inner_smul_left, inner_sub_left, real_inner_smul_left, hcHH]
    change (Real.sqrt (1 - d ^ 2))⁻¹ * (1 - d * d) = Real.sqrt (1 - d ^ 2)
    rw [inv_mul_eq_iff_eq_mul₀ hs_pos.ne', hsq]; ring
  have hHG : ⟪(L.centerH_arc : E3), cG⟫ = Real.sqrt (1 - d ^ 2) := by
    rw [hcH_arc, real_inner_smul_left, inner_sub_left, real_inner_smul_left, hcGG, hd_comm]
    change (Real.sqrt (1 - d ^ 2))⁻¹ * (1 - d * d) = Real.sqrt (1 - d ^ 2)
    rw [inv_mul_eq_iff_eq_mul₀ hs_pos.ne', hsq]; ring
  have hGG : ⟪(L.centerG_arc : E3), cG⟫ = 0 := by
    rw [hcG_arc, real_inner_smul_left, inner_sub_left, real_inner_smul_left, hcGG, hd_comm]
    change (Real.sqrt (1 - d ^ 2))⁻¹ * (d - d * 1) = 0; ring
  have hHH : ⟪(L.centerH_arc : E3), cH⟫ = 0 := by
    rw [hcH_arc, real_inner_smul_left, inner_sub_left, real_inner_smul_left, hcHH]
    change (Real.sqrt (1 - d ^ 2))⁻¹ * (d - d * 1) = 0; ring
  exact ⟨h12, by rw [hGH]; exact hs_pos, by rw [hHG]; exact hs_pos, hGG, hHH⟩

/-- The distance between `centerG_arc` and `centerH_arc` equals `L.thickness`. -/
theorem sphericalDist_centerG_arc_centerH_arc (L : SphericalLune) :
    Metric.sphericalDist L.centerG_arc L.centerH_arc = L.thickness := by
  have hcos := (lune_basis_cos_delta L).1
  rw [Metric.sphericalDist_def, hcos, Real.arccos_cos L.thickness_pos.le L.thickness_lt_pi.le]

/-- Expansion of any vector in `E3` in an orthonormal triple `(u, v, w)` on `S2`. -/
lemma orthonormal_decomp_E3 {u v w : S2}
    (huv : ⟪(u : E3), (v : E3)⟫ = 0)
    (huw : ⟪(u : E3), (w : E3)⟫ = 0)
    (hvw : ⟪(v : E3), (w : E3)⟫ = 0) (x : E3) :
    x = ⟪x, (u : E3)⟫ • (u : E3) + ⟪x, (v : E3)⟫ • (v : E3) +
      ⟪x, (w : E3)⟫ • (w : E3) := by
  have hu : ⟪(u : E3), (u : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow]
  have hv : ⟪(v : E3), (v : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v, one_pow]
  have hw : ⟪(w : E3), (w : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere w, one_pow]
  let bvec : Fin 3 → E3 := ![(u : E3), (v : E3), (w : E3)]
  have hli : LinearIndependent ℝ bvec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 = 0 := by
      have := congrArg (fun z : E3 ↦ ⟪z, (u : E3)⟫) hg
      have hvu : ⟪(v : E3), (u : E3)⟫ = 0 := by rw [real_inner_comm]; exact huv
      have hwu : ⟪(w : E3), (u : E3)⟫ = 0 := by rw [real_inner_comm]; exact huw
      rw [Fin.sum_univ_three] at this
      simp only [bvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        inner_add_left, real_inner_smul_left, hu, hvu, hwu, inner_zero_left] at this
      linarith
    have hg1 : g 1 = 0 := by
      have := congrArg (fun z : E3 ↦ ⟪z, (v : E3)⟫) hg
      have hwv : ⟪(w : E3), (v : E3)⟫ = 0 := by rw [real_inner_comm]; exact hvw
      rw [Fin.sum_univ_three] at this
      simp only [bvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        inner_add_left, real_inner_smul_left, hv, huv, hwv, inner_zero_left] at this
      linarith
    have hg2 : g 2 = 0 := by
      have := congrArg (fun z : E3 ↦ ⟪z, (w : E3)⟫) hg
      rw [Fin.sum_univ_three] at this
      simp only [bvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        inner_add_left, real_inner_smul_left, hw, huw, hvw, inner_zero_left] at this
      linarith
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span ℝ (Set.range bvec) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  have hx_mem : x ∈ Submodule.span ℝ (Set.range bvec) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx_mem
  have hx_eq : x = c 0 • (u : E3) + c 1 • (v : E3) + c 2 • (w : E3) := by
    rw [← hc, Fin.sum_univ_three]
    rfl
  have hvu : ⟪(v : E3), (u : E3)⟫ = 0 := by rw [real_inner_comm]; exact huv
  have hwu : ⟪(w : E3), (u : E3)⟫ = 0 := by rw [real_inner_comm]; exact huw
  have hwv : ⟪(w : E3), (v : E3)⟫ = 0 := by rw [real_inner_comm]; exact hvw
  have hc0 : c 0 = ⟪x, (u : E3)⟫ := by
    conv_rhs => rw [hx_eq]
    simp only [inner_add_left, real_inner_smul_left, hu, hvu, hwu]
    ring
  have hc1 : c 1 = ⟪x, (v : E3)⟫ := by
    conv_rhs => rw [hx_eq]
    simp only [inner_add_left, real_inner_smul_left, hv, huv, hwv]
    ring
  have hc2 : c 2 = ⟪x, (w : E3)⟫ := by
    conv_rhs => rw [hx_eq]
    simp only [inner_add_left, real_inner_smul_left, hw, huw, hvw]
    ring
  rw [← hc0, ← hc1, ← hc2]
  exact hx_eq

/-- Existence of a unit corner vector `e` of `L` orthogonal to `L.centerG`, `L.centerH`,
`L.centerG_arc`, and `L.centerH_arc`, together with angle parametrizations of `L.semicircleG`
and `L.semicircleH`. -/
lemma exists_lune_corner_vector (L : SphericalLune) :
    ∃ e : S2, ⟪(e : E3), (L.centerG : E3)⟫ = 0 ∧ ⟪(e : E3), (L.centerH : E3)⟫ = 0 ∧
      ⟪(e : E3), (L.centerG_arc : E3)⟫ = 0 ∧ ⟪(e : E3), (L.centerH_arc : E3)⟫ = 0 ∧
      (∀ x : S2, x ∈ L.semicircleG ↔
        ∃ α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
          (x : E3) = Real.cos α • (L.centerG_arc : E3) + Real.sin α • (e : E3)) ∧
      (∀ y : S2, y ∈ L.semicircleH ↔
        ∃ β ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
          (y : E3) = Real.cos β • (L.centerH_arc : E3) + Real.sin β • (e : E3)) := by
  have hli := linearIndependent_pair_of_ne_of_ne_neg L.ne_center L.ne_neg_center
  set v : E3 := WithLp.toLp 2 (crossProduct (L.centerG : E3).ofLp (L.centerH : E3).ofLp)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hv_lp : crossProduct (L.centerG : E3).ofLp (L.centerH : E3).ofLp = 0 :=
      congrArg WithLp.ofLp hv0
    have hne : crossProduct (L.centerG : E3).ofLp (L.centerH : E3).ofLp ≠ 0 := by
      rw [crossProduct_ne_zero_iff_linearIndependent, Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 • (L.centerG : E3) + g 1 • (L.centerH : E3) = 0 := by
        ext i
        have hi := congrFun hg i
        simpa [Fin.sum_univ_two] using hi
      exact Fintype.linearIndependent_iff.mp hli g (by simpa [Fin.sum_univ_two] using h0)
    exact hne hv_lp
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let e : S2 := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_norm_pos.le),
      inv_mul_cancel₀ hv_norm_pos.ne']⟩
  have heG : ⟪(e : E3), (L.centerG : E3)⟫ = 0 := by
    change ⟪‖v‖⁻¹ • v, (L.centerG : E3)⟫ = 0
    rw [real_inner_smul_left]
    have hdot : ⟪v, (L.centerG : E3)⟫ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (L.centerG : E3).ofLp ⬝ᵥ v.ofLp = 0
      exact dot_self_cross (L.centerG : E3).ofLp (L.centerH : E3).ofLp
    rw [hdot, mul_zero]
  have heH : ⟪(e : E3), (L.centerH : E3)⟫ = 0 := by
    change ⟪‖v‖⁻¹ • v, (L.centerH : E3)⟫ = 0
    rw [real_inner_smul_left]
    have hdot : ⟪v, (L.centerH : E3)⟫ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (L.centerH : E3).ofLp ⬝ᵥ v.ofLp = 0
      exact dot_cross_self (L.centerG : E3).ofLp (L.centerH : E3).ofLp
    rw [hdot, mul_zero]
  have he_g : ⟪(e : E3), (L.centerG_arc : E3)⟫ = 0 := by
    rw [SphericalLune.centerG_arc_def]; dsimp only
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, heH, heG,
      mul_zero, sub_zero, mul_zero]
  have he_h : ⟪(e : E3), (L.centerH_arc : E3)⟫ = 0 := by
    rw [SphericalLune.centerH_arc_def]; dsimp only
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, heG, heH,
      mul_zero, sub_zero, mul_zero]
  obtain ⟨_, hgH, hhG, hgG, hhH⟩ := lune_basis_cos_delta L
  have param_semicircle : ∀ (N G₀ C_opp : S2), ⟪(G₀ : E3), (N : E3)⟫ = 0 →
      ⟪(e : E3), (N : E3)⟫ = 0 → ⟪(e : E3), (G₀ : E3)⟫ = 0 →
      0 < ⟪(G₀ : E3), (C_opp : E3)⟫ → ⟪(e : E3), (C_opp : E3)⟫ = 0 →
      ∀ x : S2,
        x ∈ TauCeti.sphereEquator (N : E3) ∩ Metric.closedHemisphere (C_opp : E3) ↔
          ∃ α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
            (x : E3) = Real.cos α • (G₀ : E3) + Real.sin α • (e : E3) := by
    intro N G₀ C_opp hG₀N heN heG₀ hG₀C heC x
    have hNG₀ : ⟪(N : E3), (G₀ : E3)⟫ = 0 := by rw [real_inner_comm]; exact hG₀N
    have hNe : ⟪(N : E3), (e : E3)⟫ = 0 := by rw [real_inner_comm]; exact heN
    have hG₀e : ⟪(G₀ : E3), (e : E3)⟫ = 0 := by rw [real_inner_comm]; exact heG₀
    rw [mem_inter_iff, TauCeti.mem_sphereEquator]
    constructor
    · rintro ⟨hxN, hxH⟩
      rw [Metric.mem_closedHemisphere] at hxH
      have hdecomp := orthonormal_decomp_E3 hNG₀ hNe hG₀e (x : E3)
      rw [hxN, zero_smul, zero_add] at hdecomp
      set a := ⟪(x : E3), (G₀ : E3)⟫
      set b := ⟪(x : E3), (e : E3)⟫
      have hxC : ⟪(x : E3), (C_opp : E3)⟫ = a * ⟪(G₀ : E3), (C_opp : E3)⟫ := by
        nth_rw 1 [hdecomp]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, heC, mul_zero, add_zero]
      have ha_nn : 0 ≤ a := by
        nlinarith [hxC, hxH, hG₀C]
      have hab_sq : a ^ 2 + b ^ 2 = 1 := by
        have hnorm : ‖a • (G₀ : E3) + b • (e : E3)‖ ^ 2 = 1 := by
          rw [← hdecomp, norm_eq_of_mem_sphere x, one_pow]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          norm_eq_of_mem_sphere G₀, norm_eq_of_mem_sphere e, mul_one, mul_one, sq_abs, sq_abs,
          real_inner_smul_left, real_inner_smul_right, hG₀e] at hnorm
        linarith
      have hb_mem : b ∈ Icc (-1 : ℝ) 1 := by
        constructor <;> nlinarith [sq_nonneg a]
      set α := Real.arcsin b
      have hα_mem : α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨Real.neg_pi_div_two_le_arcsin b, Real.arcsin_le_pi_div_two b⟩
      have hsin_α : Real.sin α = b := Real.sin_arcsin hb_mem.1 hb_mem.2
      have hcos_α : Real.cos α = a := by
        have hsq : Real.cos α ^ 2 = a ^ 2 := by
          have := Real.sin_sq_add_cos_sq α
          rw [hsin_α] at this; linarith
        have hcos_nn : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc hα_mem
        nlinarith
      exact ⟨α, hα_mem, by rw [hcos_α, hsin_α]; exact hdecomp⟩
    · rintro ⟨α, hα, hxeq⟩
      refine ⟨?_, ?_⟩
      · rw [hxeq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hG₀N, heN, mul_zero, mul_zero, add_zero]
      · rw [Metric.mem_closedHemisphere, hxeq, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, heC, mul_zero, add_zero]
        exact mul_nonneg (Real.cos_nonneg_of_mem_Icc hα) hG₀C.le
  refine ⟨e, heG, heH, he_g, he_h, ?_, ?_⟩
  · rw [SphericalLune.semicircleG_def]
    exact param_semicircle L.centerG L.centerG_arc L.centerH hgG heG he_g hgH heH
  · rw [SphericalLune.semicircleH_def]
    exact param_semicircle L.centerH L.centerH_arc L.centerG hhH heH he_h hhG heG

private lemma cos_shifted_le_max (C S α₁ α₂ α₃ : ℝ) (hC : 0 ≤ C)
    (h₁ : α₁ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (_h₂ : α₂ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (h₃ : α₃ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (h12 : α₁ ≤ α₂) (h23 : α₂ ≤ α₃) :
    -C * Real.cos α₂ + S * Real.sin α₂ ≤
      max (-C * Real.cos α₁ + S * Real.sin α₁) (-C * Real.cos α₃ + S * Real.sin α₃) := by
  by_cases hCS : C = 0 ∧ S = 0
  · simp [hCS.1, hCS.2]
  · set R := Real.sqrt (C ^ 2 + S ^ 2)
    have hR_pos : 0 < R := by
      refine Real.sqrt_pos.mpr ?_
      rcases not_and_or.mp hCS with hC0 | hS0 <;> positivity
    have hR_sq : R ^ 2 = C ^ 2 + S ^ 2 := Real.sq_sqrt (by positivity)
    have hS_mem : S / R ∈ Icc (-1 : ℝ) 1 := by
      constructor
      · rw [le_div_iff₀ hR_pos]; nlinarith [sq_nonneg C, hR_sq]
      · rw [div_le_one hR_pos]; nlinarith [sq_nonneg C, hR_sq]
    set θ := Real.arcsin (S / R)
    have hθ_mem : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hsinθ : Real.sin θ = S / R := Real.sin_arcsin hS_mem.1 hS_mem.2
    have hcosθ : Real.cos θ = C / R := by
      have hsq : Real.cos θ ^ 2 = (C / R) ^ 2 := by
        have hid := Real.sin_sq_add_cos_sq θ
        rw [hsinθ] at hid
        have hid2 : S ^ 2 + R ^ 2 * Real.cos θ ^ 2 = R ^ 2 := by
          have h1 := congrArg (fun x ↦ x * R ^ 2) hid
          field_simp [hR_pos.ne'] at h1
          linarith
        field_simp [hR_pos.ne']
        linarith [hR_sq]
      have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ_mem
      have hCR_nn : 0 ≤ C / R := div_nonneg hC hR_pos.le
      nlinarith
    have hrew : ∀ α : ℝ, -C * Real.cos α + S * Real.sin α = -R * Real.cos (α + θ) := by
      intro α
      rw [Real.cos_add, hcosθ, hsinθ]
      field_simp [hR_pos.ne']
      ring
    rw [hrew α₁, hrew α₂, hrew α₃]
    rcases le_or_gt 0 (α₂ + θ) with hpos | hneg
    · refine le_max_of_le_right ?_
      have h23' : α₂ + θ ≤ α₃ + θ := by linarith
      have hpi : α₃ + θ ≤ Real.pi := by linarith [h₃.2, hθ_mem.2]
      have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi hpos hpi h23'
      nlinarith
    · refine le_max_of_le_left ?_
      have h12' : -(α₂ + θ) ≤ -(α₁ + θ) := by linarith
      have hpi : -(α₁ + θ) ≤ Real.pi := by linarith [h₁.1, hθ_mem.1]
      have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hpi h12'
      rw [Real.cos_neg, Real.cos_neg] at hcos_le
      nlinarith

private lemma angle_between_aux (α₁ α₂ α₃ a b : ℝ)
    (h₁ : α₁ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (h₂ : α₂ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (h₃ : α₃ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h13 : α₁ ≤ α₃)
    (hcos_eq : Real.cos α₂ = a * Real.cos α₁ + b * Real.cos α₃)
    (hsin_eq : Real.sin α₂ = a * Real.sin α₁ + b * Real.sin α₃) :
    α₁ ≤ α₂ ∧ α₂ ≤ α₃ := by
  have hsin13 : 0 ≤ Real.sin (α₃ - α₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h13) (by linarith [h₁.1, h₃.2])
  have hsin21 : 0 ≤ Real.sin (α₂ - α₁) := by
    rw [Real.sin_sub, hsin_eq, hcos_eq]
    have hid : (a * Real.sin α₁ + b * Real.sin α₃) * Real.cos α₁ -
        (a * Real.cos α₁ + b * Real.cos α₃) * Real.sin α₁ =
        b * Real.sin (α₃ - α₁) := by rw [Real.sin_sub]; ring
    rw [hid]
    exact mul_nonneg hb hsin13
  have hsin32 : 0 ≤ Real.sin (α₃ - α₂) := by
    rw [Real.sin_sub, hsin_eq, hcos_eq]
    have hid : Real.sin α₃ * (a * Real.cos α₁ + b * Real.cos α₃) -
        Real.cos α₃ * (a * Real.sin α₁ + b * Real.sin α₃) =
        a * Real.sin (α₃ - α₁) := by rw [Real.sin_sub]; ring
    rw [hid]
    exact mul_nonneg ha hsin13
  constructor
  · by_contra hlt; push Not at hlt
    rcases eq_or_lt_of_le (by linarith [h₂.1, h₁.2] : -Real.pi ≤ α₂ - α₁) with hpi | hgt_pi
    · have hα2 : α₂ = -(Real.pi / 2) := by linarith [h₂.1, h₁.2]
      have hα1 : α₁ = Real.pi / 2 := by linarith [h₂.1, h₁.2]
      have hα3 : α₃ = Real.pi / 2 := by linarith [h₃.2]
      rw [hα2, hα1, hα3, Real.sin_pi_div_two, Real.sin_neg, Real.sin_pi_div_two] at hsin_eq
      linarith
    · have hneg_sin : Real.sin (α₂ - α₁) < 0 := by
        rw [← neg_pos, ← Real.sin_neg]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
  · by_contra hlt; push Not at hlt
    rcases eq_or_lt_of_le (by linarith [h₃.1, h₂.2] : -Real.pi ≤ α₃ - α₂) with hpi | hgt_pi
    · have hα3 : α₃ = -(Real.pi / 2) := by linarith [h₃.1, h₂.2]
      have hα2 : α₂ = Real.pi / 2 := by linarith [h₃.1, h₂.2]
      have hα1 : α₁ = -(Real.pi / 2) := by linarith [h₁.1]
      rw [hα2, hα1, hα3, Real.sin_pi_div_two, Real.sin_neg, Real.sin_pi_div_two] at hsin_eq
      linarith
    · have hneg_sin : Real.sin (α₃ - α₂) < 0 := by
        rw [← neg_pos, ← Real.sin_neg]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith

/-- Minimum distance property on bounding semicircles of a thick lune: let $L \subset S^2$ be a
lune of thickness $> \pi / 2$ with bounding semicircles $Q$ and $Q'$. For every $u, v, z \in Q$ such
that $v \in uz$ and every $q \in Q'$, $|qv| \ge \min\{|qu|, |qz|\}$. -/
theorem sphericalDist_ge_min_of_mem_sphericalArc_lune
    (L : SphericalLune) (hΔ : Real.pi / 2 < L.thickness)
    {u v z q : S2} (hu : u ∈ L.semicircleG) (hv : v ∈ L.semicircleG) (hz : z ∈ L.semicircleG)
    (hvuz : v ∈ sphericalArc u z) (hq : q ∈ L.semicircleH) :
    min (Metric.sphericalDist q u) (Metric.sphericalDist q z) ≤ Metric.sphericalDist q v := by
  obtain ⟨e, _, _, he_g, he_h, hsemG, hsemH⟩ := exists_lune_corner_vector L
  obtain ⟨αu, hαu, hu_eq⟩ := (hsemG u).mp hu
  obtain ⟨αv, hαv, hv_eq⟩ := (hsemG v).mp hv
  obtain ⟨αz, hαz, hz_eq⟩ := (hsemG z).mp hz
  obtain ⟨β, hβ, hq_eq⟩ := (hsemH q).mp hq
  have hcos_δ : ⟪(L.centerG_arc : E3), (L.centerH_arc : E3)⟫ = Real.cos L.thickness :=
    (lune_basis_cos_delta L).1
  have hge : ⟪(L.centerG_arc : E3), (e : E3)⟫ = 0 := by rw [real_inner_comm]; exact he_g
  have hdot : ∀ (x : S2) (α : ℝ),
      (x : E3) = Real.cos α • (L.centerG_arc : E3) + Real.sin α • (e : E3) →
      ⟪(q : E3), (x : E3)⟫ =
        Real.cos β * Real.cos L.thickness * Real.cos α + Real.sin β * Real.sin α := by
    intro x α hx_eq
    have hhe : ⟪(L.centerH_arc : E3), (e : E3)⟫ = 0 := by rw [real_inner_comm]; exact he_h
    have hhg : ⟪(L.centerH_arc : E3), (L.centerG_arc : E3)⟫ = Real.cos L.thickness := by
      rw [real_inner_comm]; exact hcos_δ
    have he1 : ⟪(e : E3), (e : E3)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e, one_pow]
    rw [hq_eq, hx_eq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hhg, hhe, he_g, he1]
    ring
  have hq_u := hdot u αu hu_eq
  have hq_v := hdot v αv hv_eq
  have hq_z := hdot z αz hz_eq
  have hbetween : (αu ≤ αv ∧ αv ≤ αz) ∨ (αz ≤ αv ∧ αv ≤ αu) := by
    by_cases hneg : u = -z
    · rw [sphericalArc_def, ite_eq_left hneg] at hvuz; exact hvuz.elim
    rcases (by rw [sphericalArc_eq_conical hneg] at hvuz; exact hvuz) with ⟨a, b, ha, hb, hvab⟩
    have hcos_eq : Real.cos αv = a * Real.cos αu + b * Real.cos αz := by
      have h1 := congrArg (fun w : E3 ↦ ⟪w, (L.centerG_arc : E3)⟫) hvab
      have hg1 : ⟪(L.centerG_arc : E3), (L.centerG_arc : E3)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere L.centerG_arc, one_pow]
      rw [hv_eq, hu_eq, hz_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_add_left, real_inner_smul_left, real_inner_smul_left, hg1, he_g] at h1
      linarith
    have hsin_eq : Real.sin αv = a * Real.sin αu + b * Real.sin αz := by
      have h1 := congrArg (fun w : E3 ↦ ⟪w, (e : E3)⟫) hvab
      have he1 : ⟪(e : E3), (e : E3)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e, one_pow]
      rw [hv_eq, hu_eq, hz_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_add_left, real_inner_smul_left, real_inner_smul_left, hge, he1] at h1
      linarith
    rcases le_total αu αz with huz | hzu
    · exact Or.inl (angle_between_aux αu αv αz a b hαu hαv hαz ha hb huz hcos_eq hsin_eq)
    · refine Or.inr (angle_between_aux αz αv αu b a hαz hαv hαu hb ha hzu ?_ ?_)
      · linarith
      · linarith
  have hcos_le : ⟪(q : E3), (v : E3)⟫ ≤ max ⟪(q : E3), (u : E3)⟫ ⟪(q : E3), (z : E3)⟫ := by
    set C := -(Real.cos β * Real.cos L.thickness)
    set S := Real.sin β
    have hC_nn : 0 ≤ C := by
      have hcos_β_nn : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc hβ
      have hcos_δ_neg : Real.cos L.thickness < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hΔ (by linarith [L.thickness_lt_pi])
      nlinarith
    rw [hq_u, hq_v, hq_z]
    have heq : ∀ α : ℝ, Real.cos β * Real.cos L.thickness * Real.cos α + Real.sin β * Real.sin α =
        -C * Real.cos α + S * Real.sin α := fun α ↦ by dsimp [C, S]; ring
    rw [heq αu, heq αv, heq αz]
    rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact cos_shifted_le_max C S αu αv αz hC_nn hαu hαv hαz h1 h2
    · rw [max_comm]
      exact cos_shifted_le_max C S αz αv αu hC_nn hαz hαv hαu h1 h2
  rcases le_max_iff.mp hcos_le with h_le_u | h_le_z
  · exact min_le_of_left_le ((Metric.sphericalDist_le_iff q u q v).mpr h_le_u)
  · exact min_le_of_right_le ((Metric.sphericalDist_le_iff q z q v).mpr h_le_z)

/-- Minimum distance property on bounding semicircles of a thick lune with the roles of $G/H$ and
$H/G$ interchanged: for $u, v, z \in H/G$ with $v \in uz$ and $q \in G/H$,
$|qv| \ge \min\{|qu|, |qz|\}$. -/
theorem sphericalDist_ge_min_of_mem_sphericalArc_lune_symm
    (L : SphericalLune) (hΔ : Real.pi / 2 < L.thickness)
    {u v z q : S2} (hu : u ∈ L.semicircleH) (hv : v ∈ L.semicircleH) (hz : z ∈ L.semicircleH)
    (hvuz : v ∈ sphericalArc u z) (hq : q ∈ L.semicircleG) :
    min (Metric.sphericalDist q u) (Metric.sphericalDist q z) ≤ Metric.sphericalDist q v :=
  sphericalDist_ge_min_of_mem_sphericalArc_lune L.symm (by simpa using hΔ)
    (L.semicircleG_symm.symm ▸ hu) (L.semicircleG_symm.symm ▸ hv)
    (L.semicircleG_symm.symm ▸ hz) hvuz (L.semicircleH_symm.symm ▸ hq)

end LuneGeometry

end Papers.arxiv_2412_12388
