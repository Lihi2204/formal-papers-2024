module

/- Source paper attribution (adapted work):
Adapted from Kateryna Nechyporenko, Peter Ashwin, and Krasimira Tsaneva-Atanasova,
"A Novel Route to Oscillations via non-central SNICeroclinic Bifurcation: Unfolding the
Separatrix Loop Between a Saddle-Node and a Saddle", arXiv:2412.12298
(https://arxiv.org/abs/2412.12298; SIAM J. Appl. Dyn. Syst., DOI: 10.1137/24m1719438).
Copyright © 2024–2026 Kateryna Nechyporenko, Peter Ashwin, and Krasimira Tsaneva-Atanasova.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
This Lean 4 formalization is an AI-generated adapted work, provided without warranties
(see Section 5 of CC BY 4.0), and does not imply endorsement by the original authors. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2412_12298.Examples
public import Papers.arxiv_2412_12298.UnfoldingNonzero
public import Papers.arxiv_2412_12298.UnfoldingZero
public import Papers.arxiv_2412_12298.UniformBounds

/-!
# Three-Parameter Spherical Unfolding and Joint Non-Vacuity

Formalization of the complete codimension-three spherical-boundary unfolding (Figure 9,
Section 4.4) and joint intended-domain Type I non-vacuity instantiations for Nechyporenko, Ashwin,
and Tsaneva-Atanasova, *A Novel Route to Oscillations via non-central SNICeroclinic Bifurcation:
Unfolding the Separatrix Loop Between a Saddle-Node and a Saddle* (arXiv:2412.12298).

## Main declarations

- **Section 4.4 spherical-boundary unfolding (`\label{fig:9}`)**:
  `heteroclinic_point_on_sphere`, `bifurcationSphere_neg`, `bifurcationSphere_zero`,
  `bifurcationSphere_pos`, `bifurcationDiagram_sphere_partition`.
- **Joint intended-domain non-vacuity**: `nonvacuity_typeI_polySlowFast_sphere`,
  `nonvacuity_typeI_concrete_regimes`.

## Source correspondence

Corresponds to `main-rev.tex`:
- Section 4.4 (Figure 9 `\label{fig:9}`, lines 531–540): `heteroclinic_point_on_sphere`,
  `bifurcationSphere_neg`, `bifurcationSphere_zero`, `bifurcationSphere_pos`,
  `bifurcationDiagram_sphere_partition`.
- Section 2.1 (`\label{eq:poly}`, `ε = 1`) and Section 4 joint non-vacuity:
  `nonvacuity_typeI_polySlowFast_sphere`, `nonvacuity_typeI_concrete_regimes`.

-/

@[expose] public section

namespace Papers.arxiv_2412_12298

open Filter Function Metric Set Topology
open scoped Asymptotics NNReal Real

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Private spherical-neighborhood helpers -/
section Helpers

private lemma coord_abs_le_of_norm_vec3_le {μ₁ μ₂ μ₃ r : ℝ} (h : ‖vec3 μ₁ μ₂ μ₃‖ ≤ r) :
    |μ₁| ≤ r ∧ |μ₂| ≤ r ∧ |μ₃| ≤ r := by
  have h0 : |μ₁| ≤ ‖vec3 μ₁ μ₂ μ₃‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (vec3 μ₁ μ₂ μ₃) 0
  have h1 : |μ₂| ≤ ‖vec3 μ₁ μ₂ μ₃‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (vec3 μ₁ μ₂ μ₃) 1
  have h2 : |μ₃| ≤ ‖vec3 μ₁ μ₂ μ₃‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (vec3 μ₁ μ₂ μ₃) 2
  exact ⟨h0.trans h, h1.trans h, h2.trans h⟩

private lemma snNormalForm_pos_two_equilibria_in_u1Box {μ₁ ρ δ : ℝ}
    (hμ₁ : 0 < μ₁) (hδ : Real.sqrt μ₁ < δ) (hρ : ρ ≠ 0) :
    vec2 (Real.sqrt μ₁) 0 ∈ u1Box δ ∧ vec2 (-Real.sqrt μ₁) 0 ∈ u1Box δ ∧
    snNormalFormField μ₁ ρ (vec2 (Real.sqrt μ₁) 0) = 0 ∧
    snNormalFormField μ₁ ρ (vec2 (-Real.sqrt μ₁) 0) = 0 := by
  have hs_nn : 0 ≤ Real.sqrt μ₁ := Real.sqrt_nonneg μ₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_u1Box_iff]; simp [abs_of_nonneg hs_nn, hδ.le, (hs_nn.trans_lt hδ).le]
  · rw [mem_u1Box_iff]; simp [abs_neg, abs_of_nonneg hs_nn, hδ.le, (hs_nn.trans_lt hδ).le]
  · exact (snNormalFormField_eq_zero_iff hρ _).mpr (Or.inr ⟨hμ₁, Or.inl rfl⟩)
  · exact (snNormalFormField_eq_zero_iff hρ _).mpr (Or.inr ⟨hμ₁, Or.inr rfl⟩)

private lemma periodic_from_returnMap3_of_lip {μ₁ μ₂ μ₃ ρ δ ε lamU lamS D η₃ : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hη₃ : η₃ ∈ Ioo 0 ε)
    (hmaps_dom : ∀ x ∈ Icc (-η₃) 0,
      t41 (-1) μ₃ (t34 ε lamU lamS x) ∈ Ioo (if μ₁ < 0 then -δ else Real.sqrt μ₁) δ)
    (hlipR₃ : LipschitzOnWith (1 / 2) (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))
      (Icc (-η₃) 0))
    (hmapsR₃ : MapsTo (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η₃) 0) (Icc (-η₃) 0))
    (hR₃_neg : returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0) :
    let R₃ := returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
    let R₁ := returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
    ∃ x₃Star ∈ Ico (-η₃) 0, R₃ x₃Star = x₃Star ∧
      (∀ y ∈ Icc (-η₃) 0, R₃ y = y → y = x₃Star) ∧
      (∀ x ∈ Icc (-η₃) 0, Tendsto (fun n ↦ R₃^[n] x) atTop (𝓝 x₃Star)) ∧
      let x₁Star := t41 (-1) μ₃ (t34 ε lamU lamS x₃Star)
      x₁Star ∈ Ioo (if μ₁ < 0 then -δ else Real.sqrt μ₁) δ ∧ IsFixedPt R₁ x₁Star ∧
      (let T := planarLoopPeriod μ₁ μ₂ ρ δ ε lamU x₁Star
       let γ := planarLoopOrbit μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₁Star
       let t₁ := tau12 μ₁ δ x₁Star
       0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
       γ t₁ = vec2 δ (t12 μ₁ ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
       γ (t₁ + 1) = toAmbientU2 D (vec2 x₃Star (-ε)) ∧ γ (t₁ + 1) ∈ toAmbientU2 D '' sigma3 ε ∧
       γ (t₁ + 1 + tau34 ε lamU x₃Star) = toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS x₃Star)) ∧
       γ (t₁ + 1 + tau34 ε lamU x₃Star) ∈ toAmbientU2 D '' sigma4 ε) := by
  obtain ⟨x₃Star, hx₃_Icc, hx₃_fix, hx₃_uniq, hx₃_tend, _, hx₃_Ico⟩ :=
    existsUnique_fixedPt_of_mapsTo_lipschitzOnWith_Icc (neg_lt_zero.mpr hη₃.1) hmapsR₃ hlipR₃
      (by norm_num : (1 / 2 : ℝ≥0) < 1)
  have hx₃_mem := hx₃_Ico hR₃_neg
  let x₁Star := t41 (-1) μ₃ (t34 ε lamU lamS x₃Star)
  have hx₁_fix := isFixedPt_returnMap1_of_isFixedPt_returnMap3 (hx₃_fix :
    IsFixedPt (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) x₃Star)
  have hx₃_eq : t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star) = x₃Star := by
    simpa only [returnMap3_apply] using hx₃_fix
  have hx₃_Ioo : t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star) ∈ Ioo (-ε) 0 := by
    rw [hx₃_eq]; exact ⟨by linarith [hx₃_mem.1, hη₃.2], hx₃_mem.2⟩
  obtain ⟨hT, hcont, hper, h0, hs1, _, h1, hs2, _, h2, hs3, _, h3, hs4⟩ :=
    planarLoopOrbit_periodic_of_isFixedPt_returnMap1 (D := D) hρ hδ hε hU hS
      (hmaps_dom x₃Star hx₃_Icc) hx₃_Ioo hx₁_fix
  rw [hx₃_eq] at h2 h3 hs4
  exact ⟨x₃Star, hx₃_mem, hx₃_fix, hx₃_uniq, hx₃_tend, hmaps_dom x₃Star hx₃_Icc, hx₁_fix,
    ⟨hT, hcont, hper, h0, hs1, h1, hs2, h2, hs3, h3, hs4⟩⟩

private lemma periodic_from_returnMap1_of_lip {μ₁ μ₂ μ₃ ρ δ ε lamU lamS D a₁ η₁ : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hμ₁ : 0 ≤ μ₁) (ha₁ : a₁ = Real.sqrt μ₁) (hη₁ : η₁ ∈ Ioo 0 (δ - a₁))
    (hmaps13 : MapsTo (t23 (-1) μ₂ ∘ t12 μ₁ ρ δ) (Icc a₁ (a₁ + η₁)) (Ioo (-ε) 0))
    (hlipR₁ : LipschitzOnWith (1 / 2) (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))
      (Icc a₁ (a₁ + η₁)))
    (hmapsR₁ : MapsTo (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))
      (Icc a₁ (a₁ + η₁)) (Icc a₁ (a₁ + η₁)))
    (hR₁_gt : a₁ < returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) a₁) :
    let R₁ := returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)
    ∃ x₁Star ∈ Ioc a₁ (a₁ + η₁), R₁ x₁Star = x₁Star ∧
      (∀ y ∈ Icc a₁ (a₁ + η₁), R₁ y = y → y = x₁Star) ∧
      (∀ x ∈ Icc a₁ (a₁ + η₁), Tendsto (fun n ↦ R₁^[n] x) atTop (𝓝 x₁Star)) ∧
      x₁Star ∈ Ioo a₁ δ ∧ t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star) ∈ Ioo (-ε) 0 ∧
      (let T := planarLoopPeriod μ₁ μ₂ ρ δ ε lamU x₁Star
       let γ := planarLoopOrbit μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₁Star
       let t₁ := tau12 μ₁ δ x₁Star; let x₃ := t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star)
       0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
       γ t₁ = vec2 δ (t12 μ₁ ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
       γ (t₁ + 1) = toAmbientU2 D (vec2 x₃ (-ε)) ∧ γ (t₁ + 1) ∈ toAmbientU2 D '' sigma3 ε ∧
       γ (t₁ + 1 + tau34 ε lamU x₃) = toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS x₃)) ∧
       γ (t₁ + 1 + tau34 ε lamU x₃) ∈ toAmbientU2 D '' sigma4 ε) := by
  obtain ⟨x₁Star, hx₁_Icc, hx₁_fix, hx₁_uniq, hx₁_tend, hx₁_Ioc, _⟩ :=
    existsUnique_fixedPt_of_mapsTo_lipschitzOnWith_Icc (by linarith [hη₁.1]) hmapsR₁ hlipR₁
      (by norm_num : (1 / 2 : ℝ≥0) < 1)
  have hx₁_mem := hx₁_Ioc hR₁_gt
  have hx₁_Ioo : x₁Star ∈ Ioo a₁ δ := ⟨hx₁_mem.1, by linarith [hx₁_mem.2, hη₁.2]⟩
  have hx₁_dom : x₁Star ∈ Ioo (if μ₁ < 0 then -δ else Real.sqrt μ₁) δ := by
    simp only [not_lt_of_ge hμ₁, ↓reduceIte, ← ha₁]; exact hx₁_Ioo
  have hx₃_Ioo : t23 (-1) μ₂ (t12 μ₁ ρ δ x₁Star) ∈ Ioo (-ε) 0 := hmaps13 hx₁_Icc
  obtain ⟨hT, hcont, hper, h0, hs1, _, h1, hs2, _, h2, hs3, _, h3, hs4⟩ :=
    planarLoopOrbit_periodic_of_isFixedPt_returnMap1 (D := D) hρ hδ hε hU hS
      hx₁_dom hx₃_Ioo hx₁_fix
  exact ⟨x₁Star, hx₁_mem, hx₁_fix, hx₁_uniq, hx₁_tend, hx₁_Ioo, hx₃_Ioo,
    ⟨hT, hcont, hper, h0, hs1, h1, hs2, h2, hs3, h3, hs4⟩⟩

private lemma r3_setup_of_uniform {μ₁ μ₂ μ₃ ρ δ ε lamU lamS r₀ η₃ η₁ : ℝ} {L_unif M₃₄ : ℝ≥0}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hη₃ : η₃ ∈ Ioo 0 ε) (hη₁_lt : η₁ < δ / 2)
    (hprod : M₃₄ * L_unif ≤ 1 / 4) (hMη : (M₃₄ : ℝ) * η₃ = η₁ / 2)
    (hr₀_d : r₀ ≤ δ / 4)
    (hμ₃_lo : (if μ₁ < 0 then -δ else Real.sqrt μ₁) < μ₃) (hμ₃_bd : |μ₃| ≤ r₀)
    (ht12_hi : t12 μ₁ ρ δ μ₃ ≤ η₃ / 4) (hμ₂_bd : |μ₂| ≤ η₃ / 4)
    (hlip34 : LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-η₃) 0))
    (hlip12 : LipschitzOnWith L_unif (t12 μ₁ ρ δ)
      (Icc (if μ₁ < 0 then -δ else Real.sqrt μ₁) δ)) :
    (∀ x ∈ Icc (-η₃) 0,
      t41 (-1) μ₃ (t34 ε lamU lamS x) ∈ Ioo (if μ₁ < 0 then -δ else Real.sqrt μ₁) δ) ∧
    LipschitzOnWith (1 / 2) (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η₃) 0) ∧
    (μ₂ < t12 μ₁ ρ δ μ₃ →
      MapsTo (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η₃) 0) (Icc (-η₃) 0)) := by
  have hmaps_Ioo : ∀ x ∈ Icc (-η₃) 0,
      t41 (-1) μ₃ (t34 ε lamU lamS x) ∈ Ioo (if μ₁ < 0 then -δ else Real.sqrt μ₁) δ := by
    intro x hx
    have ht34_le0 : t34 ε lamU lamS x ≤ 0 := by
      rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · exact (t34_zero hU hS).le
      · exact (t34_strictMonoOn hε hU hS hx.2 le_rfl hx_lt).le.trans (t34_zero hU hS).le
    have ht34_neg_le : -t34 ε lamU lamS x ≤ η₁ / 2 := by
      have hd := hlip34.dist_le_mul x hx 0 (right_mem_Icc.mpr (neg_nonpos.mpr hη₃.1.le))
      rw [t34_zero hU hS, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero, abs_of_nonpos hx.2] at hd
      have hmul : (M₃₄ : ℝ) * (-x) ≤ (M₃₄ : ℝ) * η₃ :=
        mul_le_mul_of_nonneg_left (by linarith [hx.1]) M₃₄.coe_nonneg
      linarith [neg_le_abs (t34 ε lamU lamS x)]
    rw [t41_canon]
    exact ⟨by linarith, by linarith [(abs_le.mp hμ₃_bd).2]⟩
  have hlipR₃ : LipschitzOnWith (1 / 2)
      (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η₃) 0) := by
    have h1 := lipschitzOnWith_returnMap3_of_t12_lipschitz (μ₂ := μ₂) (a₁ := -1)
      hlip34 hlip12 (fun x hx ↦ Ioo_subset_Icc_self (hmaps_Ioo x hx))
    simp only [nnNorm_neg, nnNorm_one, one_mul, mul_one] at h1
    exact h1.weaken (by simpa only [mul_comm] using hprod.trans (by
      rw [← NNReal.coe_le_coe]; norm_num))
  refine ⟨hmaps_Ioo, hlipR₃, fun hlt ↦ ?_⟩
  have hmono : StrictMonoOn (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η₃) 0) :=
    returnMap3_strictMonoOn hρ hδ hε hU hS (by norm_num) (by norm_num) Icc_subset_Iic_self
      (fun x hx ↦ by
        have hmem := (hmaps_Ioo x hx).1
        split_ifs at hmem ⊢
        · exact mem_univ _
        · exact hmem.le)
  have hR₃0 : returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = μ₂ - t12 μ₁ ρ δ μ₃ := by
    rw [returnMap3_zero hU hS, t23_canon]
  have hdist := hlipR₃.dist_le_mul (-η₃) (left_mem_Icc.mpr (neg_nonpos.mpr hη₃.1.le))
    0 (right_mem_Icc.mpr (neg_nonpos.mpr hη₃.1.le))
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hη₃.1] at hdist
  change |returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) (-η₃) -
    returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0| ≤ ((1 / 2 : ℝ≥0) : ℝ) * η₃ at hdist
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hhalf] at hdist
  have hclose : |μ₂ - t12 μ₁ ρ δ μ₃| ≤ η₃ / 2 :=
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg (t12_nonneg hδ.le)]
      linarith [(abs_le.mp hμ₂_bd).1, (abs_le.mp hμ₂_bd).2])
  have hR₃_left : -η₃ ≤ returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) (-η₃) := by
    have h1 := (abs_le.mp hdist).1; linarith [hR₃0, (abs_le.mp hclose).1]
  exact fun x hx ↦ ⟨hR₃_left.trans (hmono.monotoneOn
    (left_mem_Icc.mpr (neg_nonpos.mpr hη₃.1.le)) hx hx.1),
    (hmono.monotoneOn hx (right_mem_Icc.mpr (neg_nonpos.mpr hη₃.1.le)) hx.2).trans
      (by linarith)⟩

private lemma r1_setup_of_uniform {μ₁ μ₂ μ₃ ρ δ ε lamU lamS r₀ η₃ η₁ a₁ : ℝ} {L_unif M₃₄ : ℝ≥0}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hμ₁ : 0 ≤ μ₁) (ha₁ : a₁ = Real.sqrt μ₁) (hη₃ : η₃ ∈ Ioo 0 ε)
    (hη₁ : η₁ ∈ Ioo 0 (δ / 2)) (ha₁_bd : a₁ ≤ δ / 4)
    (hprod : M₃₄ * L_unif ≤ 1 / 4) (hLη : (L_unif : ℝ) * η₁ ≤ η₃ / 2)
    (hMη : (M₃₄ : ℝ) * η₃ = η₁ / 2) (hr₀_1 : r₀ ≤ η₁ / 8)
    (hr₀_3 : r₀ ≤ η₃ / (16 * ((L_unif : ℝ) + 1))) (hμ₂_neg : μ₂ < 0) (hμ₂_ge : -r₀ ≤ μ₂)
    (hμ₃_le : μ₃ - a₁ ≤ r₀)
    (hlip34 : LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-η₃) 0))
    (hlip12 : LipschitzOnWith L_unif (t12 μ₁ ρ δ) (Icc a₁ δ)) :
    MapsTo (t23 (-1) μ₂ ∘ t12 μ₁ ρ δ) (Icc a₁ (a₁ + η₁)) (Ioo (-ε) 0) ∧
    LipschitzOnWith (1 / 2) (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc a₁ (a₁ + η₁)) ∧
    (a₁ < returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) a₁ →
      MapsTo (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc a₁ (a₁ + η₁))
        (Icc a₁ (a₁ + η₁))) := by
  have hI₁_sub : Icc a₁ (a₁ + η₁) ⊆ Icc a₁ δ := Icc_subset_Icc_right (by linarith [hη₁.2])
  have hr₀_half : r₀ ≤ η₃ / 2 := hr₀_3.trans (div_le_div_of_nonneg_left hη₃.1.le (by norm_num)
    (by linarith [L_unif.coe_nonneg]))
  have hmaps_cc : MapsTo (t23 (-1) μ₂ ∘ t12 μ₁ ρ δ) (Icc a₁ (a₁ + η₁)) (Icc (-η₃) 0) := by
    intro x hx
    have ht_nn := t12_nonneg hδ.le (μ₁ := μ₁) (ρ := ρ) (x := x)
    have ht_a₁ : t12 μ₁ ρ δ a₁ = 0 := by rw [ha₁]; exact t12_pos_at_sqrt hμ₁
    have hd := hlip12.dist_le_mul x (hI₁_sub hx) a₁ ⟨le_rfl, by linarith [hη₁.2]⟩
    rw [ht_a₁, Real.dist_eq, sub_zero, abs_of_nonneg ht_nn, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hx.1)] at hd
    have ht_le : t12 μ₁ ρ δ x ≤ η₃ / 2 :=
      hd.trans ((mul_le_mul_of_nonneg_left (by linarith [hx.2]) L_unif.coe_nonneg).trans hLη)
    rw [Function.comp_apply, t23_canon]
    exact ⟨by linarith, by linarith⟩
  have hmaps_oo : MapsTo (t23 (-1) μ₂ ∘ t12 μ₁ ρ δ) (Icc a₁ (a₁ + η₁)) (Ioo (-ε) 0) :=
    fun x hx ↦ by
      have h1 := hmaps_cc hx
      have ht_nn := t12_nonneg hδ.le (μ₁ := μ₁) (ρ := ρ) (x := x)
      rw [Function.comp_apply, t23_canon] at h1 ⊢
      exact ⟨by linarith [hη₃.2, h1.1], by linarith⟩
  have hlipR₁ : LipschitzOnWith (1 / 2)
      (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc a₁ (a₁ + η₁)) := by
    have h1 := lipschitzOnWith_returnMap1_of_t34_lipschitz (μ₃ := μ₃) (a₂ := -1)
      (hlip12.mono hI₁_sub) hlip34 hmaps_cc
    simp only [nnNorm_neg, nnNorm_one, one_mul, mul_one] at h1
    exact h1.weaken (hprod.trans (by rw [← NNReal.coe_le_coe]; norm_num))
  refine ⟨hmaps_oo, hlipR₁, fun hgt ↦ ?_⟩
  have hR₁_a₁_le : returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) a₁ ≤ a₁ + η₁ / 2 := by
    have hval : returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) a₁ = μ₃ - t34 ε lamU lamS μ₂ := by
      rw [ha₁, returnMap1_sqrt_at_pos hμ₁, t41_canon]
    have hd34 := hlip34.dist_le_mul μ₂ ⟨by linarith, hμ₂_neg.le⟩ 0
      (right_mem_Icc.mpr (neg_nonpos.mpr hη₃.1.le))
    rw [t34_zero hU hS, Real.dist_eq, sub_zero, Real.dist_eq, sub_zero, abs_of_neg hμ₂_neg] at hd34
    have hM_mul : (M₃₄ : ℝ) * (-μ₂) ≤ (M₃₄ : ℝ) * (η₃ / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) M₃₄.coe_nonneg
    have ht34_le : -t34 ε lamU lamS μ₂ ≤ η₁ / 4 := by
      linarith [neg_le_abs (t34 ε lamU lamS μ₂), hMη]
    linarith [hval]
  have hmono : StrictMonoOn (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc a₁ (a₁ + η₁)) :=
    returnMap1_strictMonoOn hρ hδ hε hU hS (by norm_num) (by norm_num)
      (fun x hx ↦ by
        split_ifs
        · exact mem_univ _
        · rw [← ha₁]; exact hx.1)
      (fun x hx ↦ (hmaps_cc hx).2)
  have hd := hlipR₁.dist_le_mul (a₁ + η₁) (right_mem_Icc.mpr (by linarith [hη₁.1]))
    a₁ (left_mem_Icc.mpr (by linarith [hη₁.1]))
  rw [Real.dist_eq, Real.dist_eq, show a₁ + η₁ - a₁ = η₁ by ring, abs_of_pos hη₁.1] at hd
  change |returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) (a₁ + η₁) -
    returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) a₁| ≤ ((1 / 2 : ℝ≥0) : ℝ) * η₁ at hd
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hhalf] at hd
  have hright : returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) (a₁ + η₁) ≤ a₁ + η₁ := by
    have h1 := (abs_le.mp hd).2; linarith
  exact fun x hx ↦ ⟨hgt.le.trans (hmono.monotoneOn
    (left_mem_Icc.mpr (by linarith [hη₁.1])) hx hx.1),
    (hmono.monotoneOn hx (right_mem_Icc.mpr (by linarith [hη₁.1])) hx.2).trans hright⟩

end Helpers

/-! ### Section 4.4: Three-parameter spherical-boundary unfolding (`\label{fig:9}`) -/
section SphericalDiagram

/-- Unique intersection of the `p₁ ↔ p₂` heteroclinic curve `{(μ₁, 0, √μ₁) | μ₁ > 0}` with
the parameter sphere `‖vec3 μ₁ μ₂ μ₃‖ = r` for `0 < r`: `μ₁ = (-1 + √(1 + 4 r²)) / 2`. -/
theorem heteroclinic_point_on_sphere {r : ℝ} (hr : 0 < r) :
    ∃! μ₁ : ℝ, 0 < μ₁ ∧ ‖vec3 μ₁ 0 (Real.sqrt μ₁)‖ = r ∧
      μ₁ = (-1 + Real.sqrt (1 + 4 * r ^ 2)) / 2 := by
  let μ₁Star : ℝ := (-1 + Real.sqrt (1 + 4 * r ^ 2)) / 2
  have h14 : 1 < 1 + 4 * r ^ 2 := by linarith [sq_pos_of_pos hr]
  have hsqrt_gt : 1 < Real.sqrt (1 + 4 * r ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 4 * r ^ 2) := Real.sqrt_lt_sqrt zero_le_one h14
  have hpos : 0 < μ₁Star := by dsimp only [μ₁Star]; linarith
  have hsq : μ₁Star ^ 2 + μ₁Star = r ^ 2 := by
    have h2 : Real.sqrt (1 + 4 * r ^ 2) ^ 2 = 1 + 4 * r ^ 2 := Real.sq_sqrt (by positivity)
    dsimp only [μ₁Star]; nlinarith [h2]
  have hnorm : ‖vec3 μ₁Star 0 (Real.sqrt μ₁Star)‖ = r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr.le, norm_vec3_sq, zero_pow two_ne_zero, add_zero,
      Real.sq_sqrt hpos.le, hsq]
  exact ⟨μ₁Star, ⟨hpos, hnorm, rfl⟩, fun μ₁ ⟨_, _, heq⟩ ↦ heq⟩

/-- Uniform spherical-boundary regime for `μ₁ < 0` (interior of the red SN circle in Figure 9):
on the uniform ball `‖vec3 μ₁ μ₂ μ₃‖ ≤ r₀`, `snNormalFormField μ₁ ρ` has no equilibria, `R₃` is a
`(1/2)`-contraction on `[-η₃, 0]`, and every point realizes one of three states: periodic orbit
(`μ₂ < t12 μ₁ ρ δ μ₃`), homoclinic loop `p₂ → p₂` (`μ₂ = t12 μ₁ ρ δ μ₃`), or escape
(`t12 μ₁ ρ δ μ₃ < μ₂`). -/
theorem bifurcationSphere_neg {ρ δ ε lamU lamS r₀ η₃ η₁ D : ℝ} {L_unif M₃₄ : ℝ≥0}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hη₃ : η₃ ∈ Ioo 0 ε) (hη₁ : η₁ ∈ Ioo 0 (δ / 2))
    (hprod : M₃₄ * L_unif ≤ 1 / 4) (hMη : (M₃₄ : ℝ) * η₃ = η₁ / 2)
    (hr₀_1 : r₀ ≤ η₁ / 8) (hr₀_3 : r₀ ≤ η₃ / (16 * ((L_unif : ℝ) + 1)))
    (hlip34 : LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-η₃) 0))
    (hlip12_neg : ∀ μ₁ : ℝ, μ₁ < 0 → -r₀ ≤ μ₁ →
      LipschitzOnWith L_unif (t12 μ₁ ρ δ) (Icc (-δ) δ) ∧ t12 μ₁ ρ δ 0 ≤ η₃ / 8)
    {μ₁ μ₂ μ₃ : ℝ} (hμ₁ : μ₁ < 0) (hnorm : ‖vec3 μ₁ μ₂ μ₃‖ ≤ r₀) :
    {v : E₂ | snNormalFormField μ₁ ρ v = 0} = ∅ ∧ 0 < t12 μ₁ ρ δ μ₃ ∧
    LipschitzOnWith (1 / 2) (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc (-η₃) 0) ∧
    (μ₂ < t12 μ₁ ρ δ μ₃ →
      ∃ x₃Star ∈ Ico (-η₃) 0,
        returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star ∧
        (∀ y ∈ Icc (-η₃) 0,
          returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) y = y → y = x₃Star) ∧
        (∀ x ∈ Icc (-η₃) 0,
          Tendsto (fun n ↦ (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))^[n] x)
            atTop (𝓝 x₃Star)) ∧
        let x₁Star := t41 (-1) μ₃ (t34 ε lamU lamS x₃Star)
        x₁Star ∈ Ioo (-δ) δ ∧
        IsFixedPt (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) x₁Star ∧
        (let T := planarLoopPeriod μ₁ μ₂ ρ δ ε lamU x₁Star
         let γ := planarLoopOrbit μ₁ μ₂ μ₃ ρ δ ε lamU lamS D x₁Star
         let t₁ := tau12 μ₁ δ x₁Star
         0 < T ∧ Continuous γ ∧ Periodic γ T ∧ γ 0 = vec2 x₁Star δ ∧ γ 0 ∈ sigma1 δ ∧
         γ t₁ = vec2 δ (t12 μ₁ ρ δ x₁Star) ∧ γ t₁ ∈ sigma2 δ ∧
         γ (t₁ + 1) = toAmbientU2 D (vec2 x₃Star (-ε)) ∧
         γ (t₁ + 1) ∈ toAmbientU2 D '' sigma3 ε ∧
         γ (t₁ + 1 + tau34 ε lamU x₃Star) =
           toAmbientU2 D (vec2 (-ε) (t34 ε lamU lamS x₃Star)) ∧
         γ (t₁ + 1 + tau34 ε lamU x₃Star) ∈ toAmbientU2 D '' sigma4 ε)) ∧
    (μ₂ = t12 μ₁ ρ δ μ₃ →
      returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
      ∃ γ : ℝ → E₂, Continuous γ ∧ Tendsto γ atBot (𝓝 (toAmbientU2 D 0)) ∧
        Tendsto γ atTop (𝓝 (toAmbientU2 D 0)) ∧
        (fun t : ℝ ↦ ‖γ t - toAmbientU2 D 0‖ * Real.exp (-lamU * t)) =O[atBot] (1 : ℝ → ℝ) ∧
        (fun t : ℝ ↦ ‖γ t - toAmbientU2 D 0‖ * Real.exp (-lamS * t)) =O[atTop] (1 : ℝ → ℝ) ∧
        γ 0 = toAmbientU2 D (vec2 (-ε) 0) ∧ γ 0 ∈ toAmbientU2 D '' sigma4 ε ∧
        γ Real.pi = vec2 μ₃ δ ∧ γ Real.pi ∈ sigma1 δ ∧
        (let tπ := Real.pi + tau12 μ₁ δ μ₃
         γ tπ = vec2 δ (t12 μ₁ ρ δ μ₃) ∧ γ tπ ∈ sigma2 δ ∧
         γ (tπ + 1) = toAmbientU2 D (vec2 0 (-ε)) ∧
         γ (tπ + 1) ∈ toAmbientU2 D '' sigma3 ε)) ∧
    (t12 μ₁ ρ δ μ₃ < μ₂ →
      (∀ x ∈ Icc (-η₃) 0, returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x ≠ x) ∧
      ∀ x ∈ Icc (-η₃) 0,
        ∃ n : ℕ, 0 < (returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))^[n] x) := by
  obtain ⟨hμ₁_bd, hμ₂_bd, hμ₃_bd⟩ := coord_abs_le_of_norm_vec3_le hnorm
  have hr₀_nn : 0 ≤ r₀ := (norm_nonneg _).trans hnorm
  have hr₀_d_lin : r₀ ≤ δ / 4 := hr₀_1.trans (by linarith [hη₁.2])
  obtain ⟨hlip12, ht12_0⟩ := hlip12_neg μ₁ hμ₁ (abs_le.mp hμ₁_bd).1
  have hL3 : (L_unif : ℝ) * r₀ ≤ η₃ / 8 := by
    have h1 : r₀ * (16 * ((L_unif : ℝ) + 1)) ≤ η₃ := (le_div_iff₀ (by positivity)).mp hr₀_3
    nlinarith [L_unif.coe_nonneg]
  have ht12_hi : t12 μ₁ ρ δ μ₃ ≤ η₃ / 4 := by
    have hdist := hlip12.dist_le_mul μ₃
      (⟨by linarith [(abs_le.mp hμ₃_bd).1], by linarith [(abs_le.mp hμ₃_bd).2]⟩ : μ₃ ∈ Icc (-δ) δ)
      0 ⟨by linarith, hδ.le⟩
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hdist
    have hLμ₃ : (L_unif : ℝ) * |μ₃| ≤ η₃ / 8 :=
      (mul_le_mul_of_nonneg_left hμ₃_bd L_unif.coe_nonneg).trans hL3
    linarith [(abs_le.mp hdist).2]
  have hμ₂_q : |μ₂| ≤ η₃ / 4 := hμ₂_bd.trans (hr₀_3.trans (div_le_div_of_nonneg_left hη₃.1.le
    (by norm_num) (by linarith [L_unif.coe_nonneg])))
  have hμ₃_lo : (if μ₁ < 0 then -δ else Real.sqrt μ₁) < μ₃ := by
    simp only [hμ₁, ↓reduceIte]; linarith [(abs_le.mp hμ₃_bd).1]
  obtain ⟨hmaps_Ioo, hlipR₃, hmapsR₃⟩ := r3_setup_of_uniform (μ₂ := μ₂) hδ hε hρ hU hS
    hη₃ hη₁.2 hprod hMη hr₀_d_lin hμ₃_lo hμ₃_bd ht12_hi hμ₂_q hlip34
    (by simpa only [hμ₁, ↓reduceIte] using hlip12)
  refine ⟨unfoldingNeg_no_equilibria_in_U1 hμ₁, t12_pos_of_neg hμ₁ hδ, hlipR₃, fun hlt ↦ ?_,
    fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have hR₃0 : returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 := by
      rw [returnMap3_zero hU hS, t23_canon]; linarith
    simpa only [hμ₁, ↓reduceIte] using
      periodic_from_returnMap3_of_lip (D := D) hδ hε hρ hU hS hη₃ hmaps_Ioo hlipR₃
        (hmapsR₃ hlt) hR₃0
  · have hr3 : returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0 := by
      rw [returnMap3_zero hU hS, t23_canon, heq, sub_self]
    refine ⟨hr3, ?_⟩
    obtain ⟨γ, hc, hb, hOb, _, _, h0, hs4, hpi, hs1, _, htau, hs2, _, hT, hs3, _, _, ht, hOt⟩ :=
      planarLoopHomoclinicP2_of_returnMap3_zero (D := D) hρ hδ hε hU hS
        (by simp only [hμ₁, ↓reduceIte]; exact ⟨by linarith [(abs_le.mp hμ₃_bd).1],
          by linarith [(abs_le.mp hμ₃_bd).2]⟩) hr3
    exact ⟨γ, hc, hb, ht, hOb, hOt, h0, hs4, hpi, hs1, ⟨htau, hs2, hT, hs3⟩⟩
  · have hR₃0 : 0 < returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 := by
      rw [returnMap3_zero hU hS, t23_canon]; linarith
    exact no_fixedPt_and_escape_right_of_gt_right (neg_nonpos.mpr hη₃.1.le) hlipR₃
      (by norm_num : (1 / 2 : ℝ≥0) < 1) hR₃0

/-- Exhaustive spherical-boundary regime for `μ₁ = 0` on the red SN circle `‖vec3 0 μ₂ μ₃‖ = r`
(`0 < r ≤ r₀`): classifies every point across the four axes, Quadrant II (joint convergence),
Quadrant I (periodic band, `p₂ → p₂` homoclinic, escape), Quadrant III (periodic band, non-central
SNIC, central SNIC), and Quadrant IV (exit of `Γ₁` and central `p₂ → pq₁` of `Γ₂`). -/
theorem bifurcationSphere_zero {ρ δ ε lamU lamS r₀ η₃ η₁ : ℝ} {L_unif M₃₄ : ℝ≥0}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hη₃ : η₃ ∈ Ioo 0 ε) (hη₁ : η₁ ∈ Ioo 0 (δ / 2))
    (hprod : M₃₄ * L_unif ≤ 1 / 4) (hLη : (L_unif : ℝ) * η₁ ≤ η₃ / 2)
    (hMη : (M₃₄ : ℝ) * η₃ = η₁ / 2) (hr₀_1 : r₀ ≤ η₁ / 8)
    (hr₀_3 : r₀ ≤ η₃ / (16 * ((L_unif : ℝ) + 1)))
    (hlip34 : LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-η₃) 0))
    (hlip12_zero : LipschitzOnWith L_unif (t12 0 ρ δ) (Icc 0 δ))
    {r μ₂ μ₃ : ℝ} (hr : 0 < r) (hr_le : r ≤ r₀) (hnorm : ‖vec3 0 μ₂ μ₃‖ = r) :
    ((μ₂ = 0 ∧ 0 < μ₃) →
      t23 (-1) 0 (t12 0 ρ δ 0) = 0 ∧ ∃ x₃Star ∈ Ico (-η₃) 0,
        returnMap3 0 0 μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star ∧
        IsFixedPt (returnMap1 0 0 μ₃ ρ δ ε lamU lamS (-1) (-1))
          (t41 (-1) μ₃ (t34 ε lamU lamS x₃Star))) ∧
    ((μ₂ < 0 ∧ μ₃ = 0) → t41 (-1) 0 (t34 ε lamU lamS 0) = 0 ∧ ∃ x₁Star ∈ Ioc 0 η₁,
      returnMap1 0 μ₂ 0 ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star) ∧
    ((μ₂ = 0 ∧ μ₃ < 0) →
      t23 (-1) 0 (t12 0 ρ δ 0) = 0 ∧
      returnMap1 0 0 μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = μ₃ ∧
      t41 (-1) μ₃ 0 < 0 ∧ μ₃ ∈ Ioo (-δ) 0 ∧
      ∃ γ : ℝ → E₂, (∀ t ≥ 0, HasDerivAt γ (snNormalFormField 0 ρ (γ t)) t) ∧
        γ 0 = vec2 μ₃ δ ∧ Tendsto γ atTop (𝓝 (0 : E₂)) ∧
        ∀ α > 0, ¬ ((fun t : ℝ ↦ ‖γ t‖ * Real.exp (α * t)) =O[atTop] (1 : ℝ → ℝ))) ∧
    ((0 < μ₂ ∧ μ₃ = 0) →
      t41 (-1) 0 (t34 ε lamU lamS 0) = 0 ∧ 0 < t23 (-1) μ₂ 0 ∧ t23 (-1) μ₂ 0 < ε ∧
      ∃ γ : ℝ → E₂, (∀ t : ℝ, HasDerivAt γ (saddleNormalFormField lamU lamS (γ t)) t) ∧
        γ 0 = vec2 μ₂ (-ε) ∧ γ 0 ∈ sigma3 ε ∧ ∀ t : ℝ, 0 < γ t 0 ∧ γ t ∉ sigma4 ε) ∧
    ((μ₂ < 0 ∧ 0 < μ₃) → ∃ x₁Star ∈ Ioc 0 η₁, ∃ x₃Star ∈ Ico (-η₃) 0,
      returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star ∧
      returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star ∧
      x₃Star = t23 (-1) μ₂ (t12 0 ρ δ x₁Star) ∧
      x₁Star = t41 (-1) μ₃ (t34 ε lamU lamS x₃Star)) ∧
    ((0 < μ₂ ∧ 0 < μ₃) → 0 < t23 (-1) μ₂ 0 ∧ t23 (-1) μ₂ 0 < ε ∧
      (μ₂ < t12 0 ρ δ μ₃ → ∃ x₃Star ∈ Ico (-η₃) 0,
        returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star) ∧
      (μ₂ = t12 0 ρ δ μ₃ → returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0) ∧
      (t12 0 ρ δ μ₃ < μ₂ →
        ∀ x ∈ Icc (-η₃) 0, returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x ≠ x)) ∧
    ((μ₂ < 0 ∧ μ₃ < 0) →
      (t34 ε lamU lamS μ₂ < μ₃ → ∃ x₁Star ∈ Ioc 0 η₁,
        returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star) ∧
      (μ₃ = t34 ε lamU lamS μ₂ →
        returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
        ∃ γ : ℝ → E₂, Continuous γ ∧ Tendsto γ atBot (𝓝 (vec2 0 0)) ∧
          Tendsto γ atTop (𝓝 (vec2 0 0)) ∧
          (fun t : ℝ ↦ ‖γ t‖ * Real.exp (-ρ * t)) =O[atTop] (1 : ℝ → ℝ)) ∧
      (μ₃ < t34 ε lamU lamS μ₂ →
        returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 ∧
        (∀ x ∈ Icc 0 η₁, returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x ≠ x) ∧
        (∀ x ∈ Icc 0 η₁,
          ∃ n : ℕ, (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))^[n] x < 0))) ∧
    ((0 < μ₂ ∧ μ₃ < 0) →
      0 < t23 (-1) μ₂ 0 ∧ t23 (-1) μ₂ 0 < ε ∧ μ₃ ∈ Ioo (-δ) 0 ∧
      (∃ γ_exit : ℝ → E₂,
        (∀ t : ℝ, HasDerivAt γ_exit (saddleNormalFormField lamU lamS (γ_exit t)) t) ∧
        γ_exit 0 = vec2 μ₂ (-ε) ∧ γ_exit 0 ∈ sigma3 ε ∧
        ∀ t : ℝ, 0 < γ_exit t 0 ∧ γ_exit t ∉ sigma4 ε) ∧
      (∃ γ_cent : ℝ → E₂,
        (∀ t ≥ 0, HasDerivAt γ_cent (snNormalFormField 0 ρ (γ_cent t)) t) ∧
        γ_cent 0 = vec2 μ₃ δ ∧ Tendsto γ_cent atTop (𝓝 (0 : E₂)) ∧
        ∀ α > 0, ¬ ((fun t : ℝ ↦ ‖γ_cent t‖ * Real.exp (α * t)) =O[atTop] (1 : ℝ → ℝ)))) ∧
    (¬ (μ₂ = 0 ∧ μ₃ = 0)) := by
  obtain ⟨_, hμ₂_bd, hμ₃_bd⟩ := coord_abs_le_of_norm_vec3_le (hnorm.le.trans hr_le)
  have hr₀_pos : 0 < r₀ := hr.trans_le hr_le
  have hr₀_d_lin : r₀ ≤ δ / 4 := hr₀_1.trans (by linarith [hη₁.2])
  have hL3 : (L_unif : ℝ) * r₀ ≤ η₃ / 8 := by
    have h1 : r₀ * (16 * ((L_unif : ℝ) + 1)) ≤ η₃ := (le_div_iff₀ (by positivity)).mp hr₀_3
    nlinarith [L_unif.coe_nonneg, hr₀_pos]
  have hμ₂_q : |μ₂| ≤ η₃ / 4 := hμ₂_bd.trans (hr₀_3.trans (div_le_div_of_nonneg_left hη₃.1.le
    (by norm_num) (by linarith [L_unif.coe_nonneg])))
  have ht12_hi : t12 0 ρ δ μ₃ ≤ η₃ / 4 := by
    rcases le_or_gt μ₃ 0 with hle | hgt
    · rw [t12_of_zero, t12Zero_def, ite_eq_left hle]; exact by positivity [hη₃.1.le]
    · have hd := hlip12_zero.dist_le_mul μ₃ ⟨hgt.le, by linarith [(abs_le.mp hμ₃_bd).2]⟩
        0 (left_mem_Icc.mpr hδ.le)
      rw [t12_zero_at_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_nonneg (t12_nonneg hδ.le), abs_of_pos hgt] at hd
      have hLμ₃ : (L_unif : ℝ) * μ₃ ≤ η₃ / 8 :=
        (mul_le_mul_of_nonneg_left (abs_le.mp hμ₃_bd).2 L_unif.coe_nonneg).trans hL3
      linarith [hη₃.1]
  have hμ₂_lt_ε : μ₂ < ε := lt_of_le_of_lt (abs_le.mp hμ₂_bd).2
    (hr₀_3.trans_lt (lt_of_le_of_lt (div_le_self hη₃.1.le (by linarith [L_unif.coe_nonneg]))
      hη₃.2))
  have hμ₂_gt_negε : -ε < μ₂ := by
    have h1 : r₀ < ε := hr₀_3.trans_lt (lt_of_le_of_lt
      (div_le_self hη₃.1.le (by linarith [L_unif.coe_nonneg])) hη₃.2)
    linarith [(abs_le.mp hμ₂_bd).1]
  have hμ₃_gt_negδ : -δ < μ₃ := by linarith [(abs_le.mp hμ₃_bd).1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, hμ₃_pos⟩
    have hR₃_setup := r3_setup_of_uniform (μ₁ := 0) (μ₂ := 0) (μ₃ := μ₃) hδ hε hρ hU hS
      hη₃ hη₁.2 hprod hMη hr₀_d_lin (by simpa [Real.sqrt_zero] using hμ₃_pos) hμ₃_bd ht12_hi
      hμ₂_q hlip34 (by simpa [Real.sqrt_zero] using hlip12_zero)
    have hR₃_lt : returnMap3 0 0 μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 := by
      rw [returnMap3_zero hU hS, t23_canon, zero_sub]
      exact neg_lt_zero.mpr (t12_pos_of_zero hδ hμ₃_pos)
    obtain ⟨x₃Star, hx₃_mem, hfix₃, _, _, _, hfix₁, _⟩ := periodic_from_returnMap3_of_lip
      (D := 0) hδ hε hρ hU hS hη₃ hR₃_setup.1 hR₃_setup.2.1
      (hR₃_setup.2.2 (t12_pos_of_zero hδ hμ₃_pos)) hR₃_lt
    exact ⟨by rw [t12_zero_at_zero, t23_zero], x₃Star, hx₃_mem, hfix₃, hfix₁⟩
  · rintro ⟨hμ₂_neg, rfl⟩
    have hR₁_setup := r1_setup_of_uniform (μ₁ := 0) (μ₂ := μ₂) (μ₃ := 0) hδ hε hρ hU hS
      le_rfl Real.sqrt_zero.symm hη₃ hη₁ (by linarith) hprod hLη hMη hr₀_1 hr₀_3 hμ₂_neg
      (abs_le.mp hμ₂_bd).1 (by linarith) hlip34 hlip12_zero
    have hgt : 0 < returnMap1 0 μ₂ 0 ρ δ ε lamU lamS (-1) (-1) 0 := by
      rw [returnMap1_zero_at_zero, t41_canon, zero_sub]
      exact neg_pos.mpr (t34_mem_Ioo hε hU hS ⟨hμ₂_gt_negε, hμ₂_neg⟩).2
    obtain ⟨x₁Star, hx₁_mem, hfix₁, _⟩ := periodic_from_returnMap1_of_lip (D := 0)
      hδ hε hρ hU hS le_rfl Real.sqrt_zero.symm ⟨hη₁.1, by linarith [hη₁.2]⟩
      hR₁_setup.1 hR₁_setup.2.1 (hR₁_setup.2.2 hgt) hgt
    exact ⟨by rw [t34_zero hU hS, t41_zero], x₁Star, (by simpa only [zero_add] using hx₁_mem),
      hfix₁⟩
  · rintro ⟨rfl, hμ₃_neg⟩
    refine ⟨by rw [t12_zero_at_zero, t23_zero],
      by rw [returnMap1_zero_at_zero, t34_zero hU hS, t41_zero],
      by simpa only [t41_zero] using hμ₃_neg, ⟨hμ₃_gt_negδ, hμ₃_neg⟩,
      _, snNormalForm_zero_not_nonCentral_left_orbit hρ hμ₃_neg δ⟩
  · rintro ⟨hμ₂_pos, rfl⟩
    obtain ⟨_, hode, h0, hs3, _, _, _, hexit⟩ :=
      saddleNormalForm_pos_exits_right hU hS hμ₂_pos hμ₂_lt_ε
    exact ⟨by rw [t34_zero hU hS, t41_zero], by simpa using hμ₂_pos,
      by rw [t23_zero]; exact hμ₂_lt_ε, _, hode, h0, hs3, hexit⟩
  · rintro ⟨hμ₂_neg, hμ₃_pos⟩
    have hR₃_setup := r3_setup_of_uniform (μ₁ := 0) (μ₂ := μ₂) (μ₃ := μ₃) hδ hε hρ hU hS
      hη₃ hη₁.2 hprod hMη hr₀_d_lin (by simpa [Real.sqrt_zero] using hμ₃_pos) hμ₃_bd ht12_hi
      hμ₂_q hlip34 (by simpa [Real.sqrt_zero] using hlip12_zero)
    have hR₁_setup := r1_setup_of_uniform (μ₁ := 0) (μ₂ := μ₂) (μ₃ := μ₃) hδ hε hρ hU hS
      le_rfl Real.sqrt_zero.symm hη₃ hη₁ (by linarith) hprod hLη hMη hr₀_1 hr₀_3 hμ₂_neg
      (abs_le.mp hμ₂_bd).1 (by linarith [(abs_le.mp hμ₃_bd).2]) hlip34 hlip12_zero
    have hR₁_gt : 0 < returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 := by
      rw [returnMap1_zero_at_zero, t41_canon]
      linarith [(t34_mem_Ioo hε hU hS ⟨hμ₂_gt_negε, hμ₂_neg⟩).2]
    obtain ⟨x₁Star, hx₁_mem0, hfix₁, _⟩ := periodic_from_returnMap1_of_lip
      (D := 0) hδ hε hρ hU hS le_rfl Real.sqrt_zero.symm ⟨hη₁.1, by linarith [hη₁.2]⟩
      hR₁_setup.1 hR₁_setup.2.1 (hR₁_setup.2.2 hR₁_gt) hR₁_gt
    have hx₁_mem : x₁Star ∈ Ioc 0 η₁ := by simpa only [zero_add] using hx₁_mem0
    have hR₃_lt : returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 := by
      rw [returnMap3_zero hU hS, t23_canon]; linarith [t12_pos_of_zero (ρ := ρ) hδ hμ₃_pos]
    obtain ⟨x₃Star, hx₃_mem, hfix₃, huniq₃, _⟩ := periodic_from_returnMap3_of_lip
      (D := 0) hδ hε hρ hU hS hη₃ hR₃_setup.1 hR₃_setup.2.1
      (hR₃_setup.2.2 (by linarith [t12_pos_of_zero (ρ := ρ) hδ hμ₃_pos])) hR₃_lt
    have hx₃_eq : x₃Star = t23 (-1) μ₂ (t12 0 ρ δ x₁Star) := by
      have hmx := hR₁_setup.1 (by simp only [zero_add]; exact ⟨hx₁_mem.1.le, hx₁_mem.2⟩)
      have ht_nn := t12_nonneg hδ.le (μ₁ := 0) (ρ := ρ) (x := x₁Star)
      have hd := hlip12_zero.dist_le_mul x₁Star ⟨hx₁_mem.1.le, by linarith [hx₁_mem.2, hη₁.2]⟩
        0 (left_mem_Icc.mpr hδ.le)
      rw [t12_zero_at_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_nonneg ht_nn, abs_of_pos hx₁_mem.1] at hd
      have ht_le : t12 0 ρ δ x₁Star ≤ η₃ / 2 :=
        hd.trans ((mul_le_mul_of_nonneg_left hx₁_mem.2 L_unif.coe_nonneg).trans hLη)
      have hm1 : t23 (-1) μ₂ (t12 0 ρ δ x₁Star) ∈ Icc (-η₃) 0 := by
        refine ⟨?_, hmx.2.le⟩
        rw [t23_canon]; linarith [(abs_le.mp hμ₂_q).1]
      exact (huniq₃ _ hm1 (isFixedPt_returnMap3_of_isFixedPt_returnMap1
        (hfix₁ : IsFixedPt (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) x₁Star)).eq).symm
    exact ⟨x₁Star, hx₁_mem, x₃Star, hx₃_mem, hfix₁, hfix₃, hx₃_eq,
      by rw [hx₃_eq]; exact hfix₁.symm⟩
  · rintro ⟨hμ₂_pos, hμ₃_pos⟩
    have hR₃_setup := r3_setup_of_uniform (μ₁ := 0) (μ₂ := μ₂) (μ₃ := μ₃) hδ hε hρ hU hS
      hη₃ hη₁.2 hprod hMη hr₀_d_lin (by simpa [Real.sqrt_zero] using hμ₃_pos) hμ₃_bd ht12_hi
      hμ₂_q hlip34 (by simpa [Real.sqrt_zero] using hlip12_zero)
    refine ⟨by simpa using hμ₂_pos, by rw [t23_zero]; exact hμ₂_lt_ε, fun hlt ↦ ?_,
      fun heq ↦ by rw [returnMap3_zero hU hS, t23_canon, heq, sub_self], fun hgt ↦ ?_⟩
    · have hR₃_lt : returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 := by
        rw [returnMap3_zero hU hS, t23_canon]; linarith
      obtain ⟨x₃Star, hx₃_mem, hfix₃, _⟩ := periodic_from_returnMap3_of_lip
        (D := 0) hδ hε hρ hU hS hη₃ hR₃_setup.1 hR₃_setup.2.1 (hR₃_setup.2.2 hlt) hR₃_lt
      exact ⟨x₃Star, hx₃_mem, hfix₃⟩
    · have hR₃_pos : 0 < returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 := by
        rw [returnMap3_zero hU hS, t23_canon]; linarith
      exact (no_fixedPt_and_escape_right_of_gt_right (neg_nonpos.mpr hη₃.1.le)
        hR₃_setup.2.1 (by norm_num : (1 / 2 : ℝ≥0) < 1) hR₃_pos).1
  · rintro ⟨hμ₂_neg, hμ₃_neg⟩
    have hR₁_setup := r1_setup_of_uniform (μ₁ := 0) (μ₂ := μ₂) (μ₃ := μ₃) hδ hε hρ hU hS
      le_rfl Real.sqrt_zero.symm hη₃ hη₁ (by linarith) hprod hLη hMη hr₀_1 hr₀_3 hμ₂_neg
      (abs_le.mp hμ₂_bd).1 (by linarith) hlip34 hlip12_zero
    refine ⟨fun hgt ↦ ?_, fun heq ↦ ?_, fun hlt ↦ ?_⟩
    · have hR₁_gt : 0 < returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 := by
        rw [returnMap1_zero_at_zero, t41_canon]; linarith
      obtain ⟨x₁Star, hx₁_mem, hfix₁, _⟩ := periodic_from_returnMap1_of_lip
        (D := 0) hδ hε hρ hU hS le_rfl Real.sqrt_zero.symm ⟨hη₁.1, by linarith [hη₁.2]⟩
        hR₁_setup.1 hR₁_setup.2.1 (hR₁_setup.2.2 hR₁_gt) hR₁_gt
      exact ⟨x₁Star, by simpa only [zero_add] using hx₁_mem, hfix₁⟩
    · have hfix : returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0 := by
        rw [returnMap1_zero_at_zero, t41_canon, heq, sub_self]
      obtain ⟨γ, hc, hb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ht, hOt⟩ :=
        planarLoopNonCentralSnic_of_returnMap1_zero (D := 0) hρ hδ hε hU hS
          ⟨hμ₂_gt_negε, hμ₂_neg⟩ hfix
      exact ⟨hfix, γ, hc, hb, ht, hOt⟩
    · have hR₁_lt : returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 := by
        rw [returnMap1_zero_at_zero, t41_canon]; linarith
      have hlip_0 : LipschitzOnWith (1 / 2)
          (returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1)) (Icc 0 η₁) := by
        simpa only [zero_add] using hR₁_setup.2.1
      obtain ⟨hnofix, hesc⟩ := no_fixedPt_and_escape_left_of_lt_left hη₁.1.le hlip_0
        (by norm_num : (1 / 2 : ℝ≥0) < 1) hR₁_lt
      exact ⟨hR₁_lt, hnofix, hesc⟩
  · rintro ⟨hμ₂_pos, hμ₃_neg⟩
    obtain ⟨_, hode, h0, hs3, _, _, _, hexit⟩ :=
      saddleNormalForm_pos_exits_right hU hS hμ₂_pos hμ₂_lt_ε
    exact ⟨by simpa using hμ₂_pos, by rw [t23_zero]; exact hμ₂_lt_ε, ⟨hμ₃_gt_negδ, hμ₃_neg⟩,
      ⟨_, hode, h0, hs3, hexit⟩, ⟨_, snNormalForm_zero_not_nonCentral_left_orbit hρ hμ₃_neg δ⟩⟩
  · rintro ⟨rfl, rfl⟩
    rw [vec3_zero, norm_zero] at hnorm; linarith

/-- Uniform spherical-boundary regime for `0 < μ₁` (outside the red SN circle in Figure 9):
on the uniform ball `‖vec3 μ₁ μ₂ μ₃‖ ≤ r₀`, `snNormalFormField μ₁ ρ` admits both `(√μ₁, 0)` and
`(-√μ₁, 0)` in `u1Box δ`, and `(μ₂, μ₃)` partitions exhaustively around `(0, √μ₁)`. -/
theorem bifurcationSphere_pos {ρ δ ε lamU lamS r₀ η₃ η₁ D : ℝ} {L_unif M₃₄ : ℝ≥0}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hη₃ : η₃ ∈ Ioo 0 ε) (hη₁ : η₁ ∈ Ioo 0 (δ / 2))
    (hprod : M₃₄ * L_unif ≤ 1 / 4) (hLη : (L_unif : ℝ) * η₁ ≤ η₃ / 2)
    (hMη : (M₃₄ : ℝ) * η₃ = η₁ / 2) (hr₀_1 : r₀ ≤ η₁ / 8)
    (hr₀_3 : r₀ ≤ η₃ / (16 * ((L_unif : ℝ) + 1)))
    (hlip34 : LipschitzOnWith M₃₄ (t34 ε lamU lamS) (Icc (-η₃) 0))
    (hlip12_pos : ∀ μ₁ : ℝ, 0 < μ₁ → μ₁ ≤ r₀ →
      Real.sqrt μ₁ ≤ δ / 4 ∧ 4 * Real.sqrt μ₁ ≤ -ρ ∧
      LipschitzOnWith L_unif (t12 μ₁ ρ δ) (Icc (Real.sqrt μ₁) δ))
    {μ₁ μ₂ μ₃ : ℝ} (hμ₁ : 0 < μ₁) (hnorm : ‖vec3 μ₁ μ₂ μ₃‖ ≤ r₀) :
    (vec2 (Real.sqrt μ₁) 0 ∈ u1Box δ ∧ vec2 (-Real.sqrt μ₁) 0 ∈ u1Box δ ∧
      snNormalFormField μ₁ ρ (vec2 (Real.sqrt μ₁) 0) = 0 ∧
      snNormalFormField μ₁ ρ (vec2 (-Real.sqrt μ₁) 0) = 0) ∧
    ((μ₂ = 0 ∧ μ₃ = Real.sqrt μ₁) →
      returnMap1 μ₁ 0 (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) (Real.sqrt μ₁) = Real.sqrt μ₁ ∧
      returnMap3 μ₁ 0 (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
      ∃ γ₁ γ₂ : ℝ → E₂, Continuous γ₁ ∧ Continuous γ₂ ∧
        Tendsto γ₁ atBot (𝓝 (vec2 (Real.sqrt μ₁) 0)) ∧
        Tendsto γ₁ atTop (𝓝 (toAmbientU2 D 0)) ∧
        Tendsto γ₂ atBot (𝓝 (toAmbientU2 D 0)) ∧
        Tendsto γ₂ atTop (𝓝 (vec2 (Real.sqrt μ₁) 0))) ∧
    ((μ₂ < 0 ∧ μ₃ = Real.sqrt μ₁) → t41 (-1) (Real.sqrt μ₁) 0 = Real.sqrt μ₁ ∧
      ∃ x₁Star ∈ Ioc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁),
        returnMap1 μ₁ μ₂ (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star) ∧
    ((0 < μ₂ ∧ μ₃ = Real.sqrt μ₁) →
      t41 (-1) (Real.sqrt μ₁) 0 = Real.sqrt μ₁ ∧ 0 < t23 (-1) μ₂ 0 ∧ t23 (-1) μ₂ 0 < ε) ∧
    ((μ₂ = 0 ∧ Real.sqrt μ₁ < μ₃) → t23 (-1) 0 0 = 0 ∧ ∃ x₃Star ∈ Ico (-η₃) 0,
      returnMap3 μ₁ 0 μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star) ∧
    ((μ₂ = 0 ∧ μ₃ < Real.sqrt μ₁) → t23 (-1) 0 0 = 0 ∧ t41 (-1) μ₃ 0 < Real.sqrt μ₁) ∧
    ((μ₂ < 0 ∧ Real.sqrt μ₁ < μ₃) →
      ∃ x₁Star ∈ Ioc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁), ∃ x₃Star ∈ Ico (-η₃) 0,
        returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star ∧
        returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star) ∧
    ((0 < μ₂ ∧ μ₃ < Real.sqrt μ₁) →
      0 < t23 (-1) μ₂ 0 ∧ t23 (-1) μ₂ 0 < ε ∧ t41 (-1) μ₃ 0 < Real.sqrt μ₁) ∧
    ((0 < μ₂ ∧ Real.sqrt μ₁ < μ₃) → 0 < t23 (-1) μ₂ 0 ∧ t23 (-1) μ₂ 0 < ε ∧
      (μ₂ < t12 μ₁ ρ δ μ₃ → ∃ x₃Star ∈ Ico (-η₃) 0,
        returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star) ∧
      (μ₂ = t12 μ₁ ρ δ μ₃ → returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0) ∧
      (t12 μ₁ ρ δ μ₃ < μ₂ →
        ∀ x ∈ Icc (-η₃) 0, returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x ≠ x)) ∧
    ((μ₂ < 0 ∧ μ₃ < Real.sqrt μ₁) →
      (t34 ε lamU lamS μ₂ + Real.sqrt μ₁ < μ₃ →
        ∃ x₁Star ∈ Ioc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁),
          returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star) ∧
      (μ₃ = t34 ε lamU lamS μ₂ + Real.sqrt μ₁ →
        returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) (Real.sqrt μ₁) = Real.sqrt μ₁) ∧
      (μ₃ < t34 ε lamU lamS μ₂ + Real.sqrt μ₁ →
        (∀ x ∈ Icc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁),
          returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x ≠ x) ∧
        (∀ x ∈ Icc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁),
          ∃ n : ℕ, (returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1))^[n] x < Real.sqrt μ₁))) := by
  obtain ⟨hμ₁_bd, hμ₂_bd, hμ₃_bd⟩ := coord_abs_le_of_norm_vec3_le hnorm
  have hr₀_pos : 0 < r₀ := hμ₁.trans_le (abs_le.mp hμ₁_bd).2
  have hr₀_d_lin : r₀ ≤ δ / 4 := hr₀_1.trans (by linarith [hη₁.2])
  obtain ⟨hsqrt_d, _, hlip12⟩ := hlip12_pos μ₁ hμ₁ (abs_le.mp hμ₁_bd).2
  have hsqrt_lt_δ : Real.sqrt μ₁ < δ := by linarith
  have hη₁_lt : η₁ < δ - Real.sqrt μ₁ := by linarith [hη₁.2]
  have hμ₂_lt_ε : μ₂ < ε := lt_of_le_of_lt (abs_le.mp hμ₂_bd).2
    (hr₀_3.trans_lt (lt_of_le_of_lt (div_le_self hη₃.1.le (by linarith [L_unif.coe_nonneg]))
      hη₃.2))
  have hμ₂_gt_negε : -ε < μ₂ := by
    have h1 : r₀ < ε := hr₀_3.trans_lt (lt_of_le_of_lt
      (div_le_self hη₃.1.le (by linarith [L_unif.coe_nonneg])) hη₃.2)
    linarith [(abs_le.mp hμ₂_bd).1]
  have hμ₂_q : |μ₂| ≤ η₃ / 4 := hμ₂_bd.trans (hr₀_3.trans (div_le_div_of_nonneg_left hη₃.1.le
    (by norm_num) (by linarith [L_unif.coe_nonneg])))
  have hL3 : (L_unif : ℝ) * r₀ ≤ η₃ / 8 := by
    have h1 : r₀ * (16 * ((L_unif : ℝ) + 1)) ≤ η₃ := (le_div_iff₀ (by positivity)).mp hr₀_3
    nlinarith [L_unif.coe_nonneg, hr₀_pos]
  have ht12_hi : t12 μ₁ ρ δ μ₃ ≤ η₃ / 4 := by
    rcases le_or_gt μ₃ (Real.sqrt μ₁) with hle | hgt
    · rw [t12_of_pos_of_le hμ₁ hle]; exact by positivity [hη₃.1.le]
    · have hd := hlip12.dist_le_mul μ₃ ⟨hgt.le, by linarith [(abs_le.mp hμ₃_bd).2]⟩
        (Real.sqrt μ₁) ⟨le_rfl, hsqrt_lt_δ.le⟩
      rw [t12_pos_at_sqrt hμ₁.le, Real.dist_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg (t12_nonneg hδ.le), abs_of_pos (sub_pos.mpr hgt)] at hd
      have hsub : μ₃ - Real.sqrt μ₁ ≤ r₀ := by
        linarith [(abs_le.mp hμ₃_bd).2, Real.sqrt_nonneg μ₁]
      have hLsub : (L_unif : ℝ) * (μ₃ - Real.sqrt μ₁) ≤ η₃ / 8 :=
        (mul_le_mul_of_nonneg_left hsub L_unif.coe_nonneg).trans hL3
      linarith [hη₃.1]
  refine ⟨snNormalForm_pos_two_equilibria_in_u1Box hμ₁ hsqrt_lt_δ hρ.ne,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨hr1, _, hr3, _, ⟨γ₁, hc₁, hb₁, _, _, _, _, _, _, _, _, _, ht₁, _⟩,
        ⟨γ₂, hc₂, hb₂, _, _, _, _, _, _, _, _, _, ht₂, _⟩⟩ :=
      planarLoopHeteroclinic_of_params (D := D) hμ₁.le hsqrt_lt_δ hρ hε hU hS
    exact ⟨hr1, hr3, γ₁, γ₂, hc₁, hc₂, hb₁, ht₁, hb₂, ht₂⟩
  · rintro ⟨hμ₂_neg, rfl⟩
    have hR₁_setup := r1_setup_of_uniform (μ₁ := μ₁) (μ₂ := μ₂) (μ₃ := Real.sqrt μ₁) hδ hε hρ
      hU hS hμ₁.le rfl hη₃ hη₁ hsqrt_d hprod hLη hMη hr₀_1 hr₀_3 hμ₂_neg (abs_le.mp hμ₂_bd).1
      (by linarith) hlip34 hlip12
    have hgt : Real.sqrt μ₁ < returnMap1 μ₁ μ₂ (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1)
        (Real.sqrt μ₁) := by
      rw [returnMap1_sqrt_at_pos hμ₁.le, t41_canon]
      linarith [(t34_mem_Ioo hε hU hS ⟨hμ₂_gt_negε, hμ₂_neg⟩).2]
    obtain ⟨x₁Star, hx₁_mem, hfix₁, _⟩ := periodic_from_returnMap1_of_lip (D := D)
      hδ hε hρ hU hS hμ₁.le rfl ⟨hη₁.1, hη₁_lt⟩ hR₁_setup.1 hR₁_setup.2.1
      (hR₁_setup.2.2 hgt) hgt
    exact ⟨t41_zero _ _, x₁Star, hx₁_mem, hfix₁⟩
  · rintro ⟨hμ₂_pos, rfl⟩
    exact ⟨t41_zero _ _, by simpa using hμ₂_pos, by rw [t23_zero]; exact hμ₂_lt_ε⟩
  · rintro ⟨rfl, hμ₃_gt⟩
    have hR₃_setup := r3_setup_of_uniform (μ₁ := μ₁) (μ₂ := 0) (μ₃ := μ₃) hδ hε hρ hU hS
      hη₃ hη₁.2 hprod hMη hr₀_d_lin (by simpa only [not_lt_of_gt hμ₁, ↓reduceIte] using hμ₃_gt)
      hμ₃_bd ht12_hi hμ₂_q hlip34 (by simpa only [not_lt_of_gt hμ₁, ↓reduceIte] using hlip12)
    have hR₃_lt : returnMap3 μ₁ 0 μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 := by
      rw [returnMap3_zero hU hS, t23_canon, zero_sub]
      exact neg_lt_zero.mpr (t12_pos_of_pos hμ₁ hδ hμ₃_gt)
    obtain ⟨x₃Star, hx₃_mem, hfix₃, _⟩ := periodic_from_returnMap3_of_lip
      (D := D) hδ hε hρ hU hS hη₃ hR₃_setup.1 hR₃_setup.2.1
      (hR₃_setup.2.2 (t12_pos_of_pos hμ₁ hδ hμ₃_gt)) hR₃_lt
    exact ⟨t23_zero _ _, x₃Star, hx₃_mem, hfix₃⟩
  · rintro ⟨rfl, hμ₃_lt⟩
    exact ⟨t23_zero _ _, by simpa only [t41_zero] using hμ₃_lt⟩
  · rintro ⟨hμ₂_neg, hμ₃_gt⟩
    have hR₃_setup := r3_setup_of_uniform (μ₁ := μ₁) (μ₂ := μ₂) (μ₃ := μ₃) hδ hε hρ hU hS
      hη₃ hη₁.2 hprod hMη hr₀_d_lin (by simpa only [not_lt_of_gt hμ₁, ↓reduceIte] using hμ₃_gt)
      hμ₃_bd ht12_hi hμ₂_q hlip34 (by simpa only [not_lt_of_gt hμ₁, ↓reduceIte] using hlip12)
    have hR₁_setup := r1_setup_of_uniform (μ₁ := μ₁) (μ₂ := μ₂) (μ₃ := μ₃) hδ hε hρ hU hS
      hμ₁.le rfl hη₃ hη₁ hsqrt_d hprod hLη hMη hr₀_1 hr₀_3 hμ₂_neg (abs_le.mp hμ₂_bd).1
      (by linarith [(abs_le.mp hμ₃_bd).2, Real.sqrt_nonneg μ₁]) hlip34 hlip12
    have hgt : Real.sqrt μ₁ < returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) (Real.sqrt μ₁) := by
      rw [returnMap1_sqrt_at_pos hμ₁.le, t41_canon]
      linarith [(t34_mem_Ioo hε hU hS ⟨hμ₂_gt_negε, hμ₂_neg⟩).2]
    obtain ⟨x₁Star, hx₁_mem, hfix₁, _⟩ := periodic_from_returnMap1_of_lip (D := D)
      hδ hε hρ hU hS hμ₁.le rfl ⟨hη₁.1, hη₁_lt⟩ hR₁_setup.1 hR₁_setup.2.1
      (hR₁_setup.2.2 hgt) hgt
    have hR₃_lt : returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 := by
      rw [returnMap3_zero hU hS, t23_canon]; linarith [t12_pos_of_pos (ρ := ρ) hμ₁ hδ hμ₃_gt]
    obtain ⟨x₃Star, hx₃_mem, hfix₃, _⟩ := periodic_from_returnMap3_of_lip
      (D := D) hδ hε hρ hU hS hη₃ hR₃_setup.1 hR₃_setup.2.1
      (hR₃_setup.2.2 (by linarith [t12_pos_of_pos (ρ := ρ) hμ₁ hδ hμ₃_gt])) hR₃_lt
    exact ⟨x₁Star, hx₁_mem, x₃Star, hx₃_mem, hfix₁, hfix₃⟩
  · rintro ⟨hμ₂_pos, hμ₃_lt⟩
    exact ⟨by simpa using hμ₂_pos, by rw [t23_zero]; exact hμ₂_lt_ε,
      by simpa only [t41_zero] using hμ₃_lt⟩
  · rintro ⟨hμ₂_pos, hμ₃_gt⟩
    have hR₃_setup := r3_setup_of_uniform (μ₁ := μ₁) (μ₂ := μ₂) (μ₃ := μ₃) hδ hε hρ hU hS
      hη₃ hη₁.2 hprod hMη hr₀_d_lin (by simpa only [not_lt_of_gt hμ₁, ↓reduceIte] using hμ₃_gt)
      hμ₃_bd ht12_hi hμ₂_q hlip34 (by simpa only [not_lt_of_gt hμ₁, ↓reduceIte] using hlip12)
    refine ⟨by simpa using hμ₂_pos, by rw [t23_zero]; exact hμ₂_lt_ε, fun hlt ↦ ?_,
      fun heq ↦ by rw [returnMap3_zero hU hS, t23_canon, heq, sub_self], fun hgt ↦ ?_⟩
    · have hR₃_lt : returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 := by
        rw [returnMap3_zero hU hS, t23_canon]; linarith
      obtain ⟨x₃Star, hx₃_mem, hfix₃, _⟩ := periodic_from_returnMap3_of_lip
        (D := D) hδ hε hρ hU hS hη₃ hR₃_setup.1 hR₃_setup.2.1 (hR₃_setup.2.2 hlt) hR₃_lt
      exact ⟨x₃Star, hx₃_mem, hfix₃⟩
    · have hR₃_pos : 0 < returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 := by
        rw [returnMap3_zero hU hS, t23_canon]; linarith
      exact (no_fixedPt_and_escape_right_of_gt_right (neg_nonpos.mpr hη₃.1.le)
        hR₃_setup.2.1 (by norm_num : (1 / 2 : ℝ≥0) < 1) hR₃_pos).1
  · rintro ⟨hμ₂_neg, hμ₃_lt⟩
    have hR₁_setup := r1_setup_of_uniform (μ₁ := μ₁) (μ₂ := μ₂) (μ₃ := μ₃) hδ hε hρ hU hS
      hμ₁.le rfl hη₃ hη₁ hsqrt_d hprod hLη hMη hr₀_1 hr₀_3 hμ₂_neg (abs_le.mp hμ₂_bd).1
      (by linarith) hlip34 hlip12
    have hR₁_val : returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) (Real.sqrt μ₁) =
        μ₃ - t34 ε lamU lamS μ₂ := by rw [returnMap1_sqrt_at_pos hμ₁.le, t41_canon]
    refine ⟨fun hgt ↦ ?_, fun heq ↦ by rw [hR₁_val, heq]; ring, fun hlt ↦ ?_⟩
    · have hR₁_gt : Real.sqrt μ₁ <
          returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) (Real.sqrt μ₁) := by
        rw [hR₁_val]; linarith
      obtain ⟨x₁Star, hx₁_mem, hfix₁, _⟩ := periodic_from_returnMap1_of_lip (D := D)
        hδ hε hρ hU hS hμ₁.le rfl ⟨hη₁.1, hη₁_lt⟩ hR₁_setup.1 hR₁_setup.2.1
        (hR₁_setup.2.2 hR₁_gt) hR₁_gt
      exact ⟨x₁Star, hx₁_mem, hfix₁⟩
    · exact no_fixedPt_and_escape_left_of_lt_left (by linarith [hη₁.1]) hR₁_setup.2.1
        (by norm_num : (1 / 2 : ℝ≥0) < 1) (by rw [hR₁_val]; linarith)

/-- **Section 4.4 (Codimension-three spherical unfolding, Figure 9)**: for any Type I parameter
data (`0 < δ`, `0 < ε`, `ρ < 0`, `0 < lamU`, `lamS < 0`, `|lamU| < |lamS|`), there exist a uniform
sphere radius `r₀ > 0` and contraction radii `η₃ ∈ (0, ε)`, `η₁ ∈ (0, δ / 2)` such that:
1. at the origin `μ = (0, 0, 0)`, the bidirectional non-central SNICeroclinic loop holds;
2. for every `r ∈ (0, r₀]` and every point `vec3 μ₁ μ₂ μ₃` on the sphere `‖μ‖ = r`, the complete
   qualitative partition holds across `μ₁ < 0` (interior of the SN circle), `μ₁ = 0` (on the SN
   circle), and `0 < μ₁` (exterior of the SN circle, containing a unique `p₁ ↔ p₂` heteroclinic
   point `μ₁ = (-1 + √(1 + 4 r²)) / 2`). -/
theorem bifurcationDiagram_sphere_partition {ρ δ ε lamU lamS : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hρ : ρ < 0) (hU : 0 < lamU) (hS : lamS < 0)
    (hdom : |lamU| < |lamS|) :
    ∃ r₀ η₃ η₁ : ℝ, 0 < r₀ ∧ η₃ ∈ Ioo 0 ε ∧ η₁ ∈ Ioo 0 (δ / 2) ∧
      (returnMap1 0 0 0 ρ δ ε lamU lamS (-1) (-1) 0 = 0 ∧
       returnMap3 0 0 0 ρ δ ε lamU lamS (-1) (-1) 0 = 0) ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        (∃! μ₁ : ℝ, 0 < μ₁ ∧ ‖vec3 μ₁ 0 (Real.sqrt μ₁)‖ = r ∧
          μ₁ = (-1 + Real.sqrt (1 + 4 * r ^ 2)) / 2) ∧
        ∀ μ₁ μ₂ μ₃ : ℝ, ‖vec3 μ₁ μ₂ μ₃‖ = r →
          (μ₁ < 0 ∧ {v : E₂ | snNormalFormField μ₁ ρ v = 0} = ∅ ∧
            ((μ₂ < t12 μ₁ ρ δ μ₃ ∧ ∃ x₃Star ∈ Ico (-η₃) 0,
                returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star) ∨
             (μ₂ = t12 μ₁ ρ δ μ₃ ∧
                returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0) ∨
             (t12 μ₁ ρ δ μ₃ < μ₂ ∧ ∀ x ∈ Icc (-η₃) 0,
                returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x ≠ x))) ∨
          (μ₁ = 0 ∧ ¬ (μ₂ = 0 ∧ μ₃ = 0) ∧
            ((μ₂ = 0 ∧ 0 < μ₃ ∧ ∃ x₃Star ∈ Ico (-η₃) 0,
                returnMap3 0 0 μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star) ∨
             (μ₂ < 0 ∧ μ₃ = 0 ∧ ∃ x₁Star ∈ Ioc 0 η₁,
                returnMap1 0 μ₂ 0 ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star) ∨
             (μ₂ = 0 ∧ μ₃ < 0 ∧ t23 (-1) 0 (t12 0 ρ δ 0) = 0 ∧
                returnMap1 0 0 μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = μ₃ ∧
                t41 (-1) μ₃ 0 < 0 ∧ μ₃ ∈ Ioo (-δ) 0) ∨
             (0 < μ₂ ∧ μ₃ = 0 ∧ 0 < t23 (-1) μ₂ 0 ∧ t23 (-1) μ₂ 0 < ε) ∨
             (μ₂ < 0 ∧ 0 < μ₃ ∧ ∃ x₁Star ∈ Ioc 0 η₁, ∃ x₃Star ∈ Ico (-η₃) 0,
                returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star ∧
                returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star) ∨
             (0 < μ₂ ∧ 0 < μ₃ ∧
                ((μ₂ < t12 0 ρ δ μ₃ ∧ ∃ x₃Star ∈ Ico (-η₃) 0,
                    returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star) ∨
                 (μ₂ = t12 0 ρ δ μ₃ ∧ returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0) ∨
                 (t12 0 ρ δ μ₃ < μ₂ ∧ ∀ x ∈ Icc (-η₃) 0,
                    returnMap3 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x ≠ x))) ∨
             (μ₂ < 0 ∧ μ₃ < 0 ∧
                ((t34 ε lamU lamS μ₂ < μ₃ ∧ ∃ x₁Star ∈ Ioc 0 η₁,
                    returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star) ∨
                 (μ₃ = t34 ε lamU lamS μ₂ ∧
                    returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0) ∨
                 (μ₃ < t34 ε lamU lamS μ₂ ∧
                    returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 < 0 ∧
                    ∀ x ∈ Icc 0 η₁,
                      returnMap1 0 μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x ≠ x))) ∨
             (0 < μ₂ ∧ μ₃ < 0 ∧ 0 < t23 (-1) μ₂ 0 ∧ t23 (-1) μ₂ 0 < ε ∧
                μ₃ ∈ Ioo (-δ) 0))) ∨
          (0 < μ₁ ∧ snNormalFormField μ₁ ρ (vec2 (Real.sqrt μ₁) 0) = 0 ∧
            snNormalFormField μ₁ ρ (vec2 (-Real.sqrt μ₁) 0) = 0 ∧
            ((μ₂ = 0 ∧ μ₃ = Real.sqrt μ₁ ∧
                returnMap1 μ₁ 0 (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) (Real.sqrt μ₁) =
                  Real.sqrt μ₁ ∧
                returnMap3 μ₁ 0 (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) 0 = 0) ∨
             (μ₂ < 0 ∧ μ₃ = Real.sqrt μ₁ ∧ ∃ x₁Star ∈ Ioc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁),
                returnMap1 μ₁ μ₂ (Real.sqrt μ₁) ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star) ∨
             (0 < μ₂ ∧ μ₃ = Real.sqrt μ₁ ∧ 0 < t23 (-1) μ₂ 0 ∧ t23 (-1) μ₂ 0 < ε) ∨
             (μ₂ = 0 ∧ Real.sqrt μ₁ < μ₃ ∧ ∃ x₃Star ∈ Ico (-η₃) 0,
                returnMap3 μ₁ 0 μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star) ∨
             (μ₂ = 0 ∧ μ₃ < Real.sqrt μ₁ ∧ t41 (-1) μ₃ 0 < Real.sqrt μ₁) ∨
             (μ₂ < 0 ∧ Real.sqrt μ₁ < μ₃ ∧
                ∃ x₁Star ∈ Ioc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁), ∃ x₃Star ∈ Ico (-η₃) 0,
                  returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star ∧
                  returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star) ∨
             (0 < μ₂ ∧ μ₃ < Real.sqrt μ₁ ∧
                0 < t23 (-1) μ₂ 0 ∧ t23 (-1) μ₂ 0 < ε ∧ t41 (-1) μ₃ 0 < Real.sqrt μ₁) ∨
             (0 < μ₂ ∧ Real.sqrt μ₁ < μ₃ ∧
                ((μ₂ < t12 μ₁ ρ δ μ₃ ∧ ∃ x₃Star ∈ Ico (-η₃) 0,
                    returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₃Star = x₃Star) ∨
                 (μ₂ = t12 μ₁ ρ δ μ₃ ∧ returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) 0 = 0) ∨
                 (t12 μ₁ ρ δ μ₃ < μ₂ ∧ ∀ x ∈ Icc (-η₃) 0,
                    returnMap3 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x ≠ x))) ∨
             (μ₂ < 0 ∧ μ₃ < Real.sqrt μ₁ ∧
                ((t34 ε lamU lamS μ₂ + Real.sqrt μ₁ < μ₃ ∧
                    ∃ x₁Star ∈ Ioc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁),
                      returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x₁Star = x₁Star) ∨
                 (μ₃ = t34 ε lamU lamS μ₂ + Real.sqrt μ₁ ∧
                    returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) (Real.sqrt μ₁) =
                      Real.sqrt μ₁) ∨
                 (μ₃ < t34 ε lamU lamS μ₂ + Real.sqrt μ₁ ∧
                    ∀ x ∈ Icc (Real.sqrt μ₁) (Real.sqrt μ₁ + η₁),
                      returnMap1 μ₁ μ₂ μ₃ ρ δ ε lamU lamS (-1) (-1) x ≠ x))))) := by
  obtain ⟨r₀, η₃, η₁, L_unif, M₃₄, hr₀, hη₃, _, hη₁, _, _, _, hprod, hLη, hMη, _, _,
    hr₀_1, hr₀_3, _, hlip34, hlip12_neg, hlip12_zero, hlip12_pos⟩ :=
    exists_uniform_unfolding_radii hδ hε hρ hU hS hdom
  obtain ⟨hr1_0, _, hr3_0, _⟩ := unfoldingZero_origin_heteroclinic (D := 0) hδ hρ hε hU hS
  refine ⟨r₀, η₃, η₁, hr₀, hη₃, hη₁, ⟨hr1_0, hr3_0⟩,
    fun r hr hr_le ↦ ⟨heteroclinic_point_on_sphere hr, fun μ₁ μ₂ μ₃ hnorm ↦ ?_⟩⟩
  rcases lt_trichotomy μ₁ 0 with hneg | rfl | hpos
  · left
    obtain ⟨hempty, _, _, hper, hhom, hesc⟩ := bifurcationSphere_neg (D := 0)
      hδ hε hρ hU hS hη₃ hη₁ hprod hMη hr₀_1 hr₀_3 hlip34 hlip12_neg hneg (hnorm.le.trans hr_le)
    refine ⟨hneg, hempty, ?_⟩
    rcases lt_trichotomy μ₂ (t12 μ₁ ρ δ μ₃) with hlt | heq | hgt
    · obtain ⟨x₃Star, hx₃_mem, hfix₃, _⟩ := hper hlt
      exact Or.inl ⟨hlt, x₃Star, hx₃_mem, hfix₃⟩
    · exact Or.inr (Or.inl ⟨heq, (hhom heq).1⟩)
    · exact Or.inr (Or.inr ⟨hgt, (hesc hgt).1⟩)
  · right; left
    obtain ⟨hA1, hA2, hA3, hA4, hQ2, hQ1, hQ3, hQ4, hne⟩ := bifurcationSphere_zero
      hδ hε hρ hU hS hη₃ hη₁ hprod hLη hMη hr₀_1 hr₀_3 hlip34 hlip12_zero hr hr_le hnorm
    refine ⟨rfl, hne, ?_⟩
    rcases lt_trichotomy μ₂ 0 with h2_neg | rfl | h2_pos <;>
      rcases lt_trichotomy μ₃ 0 with h3_neg | rfl | h3_pos
    · right; right; right; right; right; right; left
      refine ⟨h2_neg, h3_neg, ?_⟩
      rcases lt_trichotomy μ₃ (t34 ε lamU lamS μ₂) with hlt | heq | hgt
      · exact Or.inr (Or.inr ⟨hlt, (hQ3 ⟨h2_neg, h3_neg⟩).2.2 hlt |>.1,
          (hQ3 ⟨h2_neg, h3_neg⟩).2.2 hlt |>.2.1⟩)
      · exact Or.inr (Or.inl ⟨heq, (hQ3 ⟨h2_neg, h3_neg⟩).2.1 heq |>.1⟩)
      · obtain ⟨x₁Star, hx₁_mem, hfix₁⟩ := (hQ3 ⟨h2_neg, h3_neg⟩).1 hgt
        exact Or.inl ⟨hgt, x₁Star, hx₁_mem, hfix₁⟩
    · right; left
      obtain ⟨_, x₁Star, hx₁_mem, hfix₁⟩ := hA2 ⟨h2_neg, rfl⟩
      exact ⟨h2_neg, rfl, x₁Star, hx₁_mem, hfix₁⟩
    · right; right; right; right; left
      obtain ⟨x₁Star, hx₁_mem, x₃Star, hx₃_mem, hfix₁, hfix₃, _⟩ := hQ2 ⟨h2_neg, h3_pos⟩
      exact ⟨h2_neg, h3_pos, x₁Star, hx₁_mem, x₃Star, hx₃_mem, hfix₁, hfix₃⟩
    · right; right; left
      obtain ⟨ht23, hr1, ht41, hμ₃_oo, _⟩ := hA3 ⟨rfl, h3_neg⟩
      exact ⟨rfl, h3_neg, ht23, hr1, ht41, hμ₃_oo⟩
    · exact absurd ⟨rfl, rfl⟩ hne
    · left
      obtain ⟨_, x₃Star, hx₃_mem, hfix₃, _⟩ := hA1 ⟨rfl, h3_pos⟩
      exact ⟨rfl, h3_pos, x₃Star, hx₃_mem, hfix₃⟩
    · right; right; right; right; right; right; right
      obtain ⟨ht23_pos, ht23_lt, hμ₃_oo, _⟩ := hQ4 ⟨h2_pos, h3_neg⟩
      exact ⟨h2_pos, h3_neg, ht23_pos, ht23_lt, hμ₃_oo⟩
    · right; right; right; left
      obtain ⟨_, ht23_pos, ht23_lt, _⟩ := hA4 ⟨h2_pos, rfl⟩
      exact ⟨h2_pos, rfl, ht23_pos, ht23_lt⟩
    · right; right; right; right; right; left
      refine ⟨h2_pos, h3_pos, ?_⟩
      rcases lt_trichotomy μ₂ (t12 0 ρ δ μ₃) with hlt | heq | hgt
      · obtain ⟨x₃Star, hx₃_mem, hfix₃⟩ := (hQ1 ⟨h2_pos, h3_pos⟩).2.2.1 hlt
        exact Or.inl ⟨hlt, x₃Star, hx₃_mem, hfix₃⟩
      · exact Or.inr (Or.inl ⟨heq, (hQ1 ⟨h2_pos, h3_pos⟩).2.2.2.1 heq⟩)
      · exact Or.inr (Or.inr ⟨hgt, (hQ1 ⟨h2_pos, h3_pos⟩).2.2.2.2 hgt⟩)
  · right; right
    obtain ⟨heqs, hHet, hA2n, hA2p, hA3p, hA3n, hJoint, hEsc, hQ1, hQ3⟩ :=
      bifurcationSphere_pos (D := 0) hδ hε hρ hU hS hη₃ hη₁ hprod hLη hMη hr₀_1 hr₀_3
        hlip34 hlip12_pos hpos (hnorm.le.trans hr_le)
    refine ⟨hpos, heqs.2.2.1, heqs.2.2.2, ?_⟩
    rcases lt_trichotomy μ₂ 0 with h2_neg | rfl | h2_pos <;>
      rcases lt_trichotomy μ₃ (Real.sqrt μ₁) with h3_lt | h3_eq | h3_gt
    · right; right; right; right; right; right; right; right
      refine ⟨h2_neg, h3_lt, ?_⟩
      rcases lt_trichotomy μ₃ (t34 ε lamU lamS μ₂ + Real.sqrt μ₁) with hlt | heq | hgt
      · exact Or.inr (Or.inr ⟨hlt, ((hQ3 ⟨h2_neg, h3_lt⟩).2.2 hlt).1⟩)
      · exact Or.inr (Or.inl ⟨heq, (hQ3 ⟨h2_neg, h3_lt⟩).2.1 heq⟩)
      · obtain ⟨x₁Star, hx₁_mem, hfix₁⟩ := (hQ3 ⟨h2_neg, h3_lt⟩).1 hgt
        exact Or.inl ⟨hgt, x₁Star, hx₁_mem, hfix₁⟩
    · right; left
      obtain ⟨_, x₁Star, hx₁_mem, hfix₁⟩ := hA2n ⟨h2_neg, h3_eq⟩
      exact ⟨h2_neg, h3_eq, x₁Star, hx₁_mem, hfix₁⟩
    · right; right; right; right; right; left
      obtain ⟨x₁Star, hx₁_mem, x₃Star, hx₃_mem, hfix₁, hfix₃⟩ := hJoint ⟨h2_neg, h3_gt⟩
      exact ⟨h2_neg, h3_gt, x₁Star, hx₁_mem, x₃Star, hx₃_mem, hfix₁, hfix₃⟩
    · right; right; right; right; left
      exact ⟨rfl, h3_lt, (hA3n ⟨rfl, h3_lt⟩).2⟩
    · left
      obtain ⟨hr1, hr3, _⟩ := hHet ⟨rfl, h3_eq⟩
      exact ⟨rfl, h3_eq, hr1, hr3⟩
    · right; right; right; left
      obtain ⟨_, x₃Star, hx₃_mem, hfix₃⟩ := hA3p ⟨rfl, h3_gt⟩
      exact ⟨rfl, h3_gt, x₃Star, hx₃_mem, hfix₃⟩
    · right; right; right; right; right; right; left
      obtain ⟨ht23_pos, ht23_lt, ht41_lt⟩ := hEsc ⟨h2_pos, h3_lt⟩
      exact ⟨h2_pos, h3_lt, ht23_pos, ht23_lt, ht41_lt⟩
    · right; right; left
      obtain ⟨_, ht23_pos, ht23_lt⟩ := hA2p ⟨h2_pos, h3_eq⟩
      exact ⟨h2_pos, h3_eq, ht23_pos, ht23_lt⟩
    · right; right; right; right; right; right; right; left
      refine ⟨h2_pos, h3_gt, ?_⟩
      rcases lt_trichotomy μ₂ (t12 μ₁ ρ δ μ₃) with hlt | heq | hgt
      · obtain ⟨x₃Star, hx₃_mem, hfix₃⟩ := (hQ1 ⟨h2_pos, h3_gt⟩).2.2.1 hlt
        exact Or.inl ⟨hlt, x₃Star, hx₃_mem, hfix₃⟩
      · exact Or.inr (Or.inl ⟨heq, (hQ1 ⟨h2_pos, h3_gt⟩).2.2.2.1 heq⟩)
      · exact Or.inr (Or.inr ⟨hgt, (hQ1 ⟨h2_pos, h3_gt⟩).2.2.2.2 hgt⟩)

end SphericalDiagram

/-! ### Joint intended-domain non-vacuity checks -/
section JointNonVacuity

/-- Intended-domain Type I joint non-vacuity on the singular-limit polynomial fast-slow system at
`ε = 1` (`polySlowFast_singular_eps_one`): the exact saddle-node and hyperbolic-saddle eigenvalues
`(ρ = -80 / 9, lamS, lamU)` jointly satisfy `bifurcationDiagram_sphere_partition` on a spherical
neighborhood `0 < r ≤ r₀`. -/
theorem nonvacuity_typeI_polySlowFast_sphere :
    ∃ lamS lamU : ℝ,
      IsPlanarSaddleNode (polySlowFastField 1 (2 / 9) 1 (-8 / 9)) (vec2 (-2) (-2)) (-80 / 9) ∧
      IsPlanarHyperbolicSaddle (polySlowFastField 1 (2 / 9) 1 (-8 / 9)) (vec2 2 2) lamS lamU ∧
      classifyType (-80 / 9) lamS lamU = .typeI ∧
      ∃ r₀ η₃ η₁ : ℝ, 0 < r₀ ∧ η₃ ∈ Ioo (0 : ℝ) 1 ∧ η₁ ∈ Ioo (0 : ℝ) (1 / 2) ∧
        (returnMap1 0 0 0 (-80 / 9) 1 1 lamU lamS (-1) (-1) 0 = 0 ∧
         returnMap3 0 0 0 (-80 / 9) 1 1 lamU lamS (-1) (-1) 0 = 0) ∧
        (∃ μ₁ > 0, ‖vec3 μ₁ 0 (Real.sqrt μ₁)‖ = r₀ ∧
          returnMap1 μ₁ 0 (Real.sqrt μ₁) (-80 / 9) 1 1 lamU lamS (-1) (-1) (Real.sqrt μ₁) =
            Real.sqrt μ₁) := by
  obtain ⟨hsn, lamS, lamU, hhyp, htype⟩ := polySlowFast_singular_eps_one
  obtain ⟨_, _, hS, hU, _, _⟩ := isPlanarHyperbolicSaddle_iff.mp hhyp
  obtain ⟨hρ, hdom⟩ := (classifyType_eq_typeI_iff _ _ _).mp htype
  obtain ⟨r₀, η₃, η₁, hr₀, hη₃, hη₁, horig, hsphere⟩ := bifurcationDiagram_sphere_partition
    (δ := 1) (ε := 1) one_pos one_pos hρ hU hS hdom
  obtain ⟨⟨μ₁, ⟨hμ₁_pos, hnorm, _⟩, _⟩, hpart⟩ := hsphere r₀ hr₀ le_rfl
  refine ⟨lamS, lamU, hsn, hhyp, htype, r₀, η₃, η₁, hr₀, hη₃, hη₁, horig, μ₁, hμ₁_pos, hnorm, ?_⟩
  rcases hpart μ₁ 0 (Real.sqrt μ₁) hnorm with hneg | hzero | hpos
  · exact absurd hneg.1 (not_lt_of_gt hμ₁_pos)
  · exact absurd hzero.1 hμ₁_pos.ne'
  · rw [returnMap1_sqrt_at_pos hμ₁_pos.le, t34_zero hU hS, t41_zero]

private lemma t34_concrete (x : ℝ) : t34 1 1 (-2) x = -(x ^ 2) := by
  rw [t34_def, show (1 : ℝ) + (-2 : ℝ) / 1 = -1 by norm_num, Real.one_rpow,
    show -(-2 : ℝ) / 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]
  ring

/-- Explicit intended-domain Type I parameter witness `(δ = 1, ε = 1, ρ = -2, lamU = 1, lamS = -2)`
inhabiting `bifurcationDiagram_sphere_partition` and concretely exhibiting on the sphere
`‖vec3 μ₁ μ₂ μ₃‖ = r₀` (`0 < r₀ ≤ 1 / 16`):
- `μ₁ < 0` periodic orbit at `(-r₀, 0, 0)`,
- `μ₁ = 0` oscillatory fixed points at `(0, 0, r₀)` (`R₃`) and `(0, -r₀, 0)` (`R₁`),
- `μ₁ = 0` central heteroclinic loop (`pq₁ → p₂` + central `p₂ → pq₁`) at `(0, 0, -r₀)`,
- `μ₁ = 0` Quadrant III central SNIC at `(0, -r₀ / 2, -(√3 / 2) * r₀)`,
- `μ₁ = 0` Quadrant III non-central SNIC at `(0, -√u, -u)` (`u² + u = r₀²`),
- `μ₁ = 0` Quadrant I `p₂ → p₂` homoclinic loop at `(0, μ₂, μ₃)` (`0 < μ₂ = t12 0 (-2) 1 μ₃`),
- `0 < μ₁` bidirectional `p₁ ↔ p₂` heteroclinic loop at `(μ₁, 0, √μ₁)`. -/
theorem nonvacuity_typeI_concrete_regimes :
    ∃ r₀ η₃ η₁ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 16 ∧ η₃ ∈ Ioo (0 : ℝ) 1 ∧ η₁ ∈ Ioo (0 : ℝ) (1 / 2) ∧
      (‖vec3 (-r₀) 0 0‖ = r₀ ∧ {v : E₂ | snNormalFormField (-r₀) (-2) v = 0} = ∅ ∧
        ∃ x₃Star ∈ Ico (-η₃) 0,
          returnMap3 (-r₀) 0 0 (-2) 1 1 1 (-2) (-1) (-1) x₃Star = x₃Star) ∧
      (‖vec3 0 0 r₀‖ = r₀ ∧ ∃ x₃Star ∈ Ico (-η₃) 0,
        returnMap3 0 0 r₀ (-2) 1 1 1 (-2) (-1) (-1) x₃Star = x₃Star) ∧
      (‖vec3 0 (-r₀) 0‖ = r₀ ∧ ∃ x₁Star ∈ Ioc (0 : ℝ) η₁,
        returnMap1 0 (-r₀) 0 (-2) 1 1 1 (-2) (-1) (-1) x₁Star = x₁Star) ∧
      (‖vec3 0 0 (-r₀)‖ = r₀ ∧ t23 (-1) 0 (t12 0 (-2) 1 0) = 0 ∧
        returnMap1 0 0 (-r₀) (-2) 1 1 1 (-2) (-1) (-1) 0 = -r₀ ∧
        t41 (-1) (-r₀) 0 < 0 ∧ (-r₀) ∈ Ioo (-1 : ℝ) 0) ∧
      (let μ₂ : ℝ := -r₀ / 2; let μ₃ : ℝ := -(Real.sqrt 3 / 2) * r₀
       ‖vec3 0 μ₂ μ₃‖ = r₀ ∧ μ₂ < 0 ∧ μ₃ < t34 1 1 (-2) μ₂ ∧ t34 1 1 (-2) μ₂ < 0 ∧
         returnMap1 0 μ₂ μ₃ (-2) 1 1 1 (-2) (-1) (-1) 0 < 0 ∧
         ∀ x ∈ Icc 0 η₁, returnMap1 0 μ₂ μ₃ (-2) 1 1 1 (-2) (-1) (-1) x ≠ x) ∧
      (∃ μ₂ μ₃ : ℝ, ‖vec3 0 μ₂ μ₃‖ = r₀ ∧ μ₂ ∈ Ioo (-1 : ℝ) 0 ∧ μ₃ < 0 ∧
        μ₃ = t34 1 1 (-2) μ₂ ∧ returnMap1 0 μ₂ μ₃ (-2) 1 1 1 (-2) (-1) (-1) 0 = 0) ∧
      (∃ μ₂ μ₃ : ℝ, ‖vec3 0 μ₂ μ₃‖ = r₀ ∧ 0 < μ₂ ∧ μ₃ ∈ Ioo 0 r₀ ∧
        μ₂ = t12 0 (-2) 1 μ₃ ∧ returnMap3 0 μ₂ μ₃ (-2) 1 1 1 (-2) (-1) (-1) 0 = 0) ∧
      (∃ μ₁ > 0, ‖vec3 μ₁ 0 (Real.sqrt μ₁)‖ = r₀ ∧
        returnMap1 μ₁ 0 (Real.sqrt μ₁) (-2) 1 1 1 (-2) (-1) (-1) (Real.sqrt μ₁) =
          Real.sqrt μ₁ ∧
        returnMap3 μ₁ 0 (Real.sqrt μ₁) (-2) 1 1 1 (-2) (-1) (-1) 0 = 0) := by
  obtain ⟨r₀_raw, η₃, η₁, hr₀_raw, hη₃, hη₁, _, hsphere⟩ := bifurcationDiagram_sphere_partition
    (δ := 1) (ε := 1) (ρ := -2) (lamU := 1) (lamS := -2)
    one_pos one_pos (by norm_num) one_pos (by norm_num) (by norm_num)
  let r₀ : ℝ := min r₀_raw (1 / 16)
  have hr₀ : 0 < r₀ := lt_min hr₀_raw (by norm_num)
  have hr₀_le : r₀ ≤ 1 / 16 := min_le_right _ _
  obtain ⟨⟨μ₁, ⟨hμ₁_pos, hnorm_het, _⟩, _⟩, hpart⟩ := hsphere r₀ hr₀ (min_le_left _ _)
  have hnorm_neg : ‖vec3 (-r₀) 0 0‖ = r₀ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr₀.le, norm_vec3_sq]; simp
  have hnorm_top : ‖vec3 0 0 r₀‖ = r₀ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr₀.le, norm_vec3_sq]; simp
  have hnorm_left : ‖vec3 0 (-r₀) 0‖ = r₀ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr₀.le, norm_vec3_sq]; simp
  have hnorm_bot : ‖vec3 0 0 (-r₀)‖ = r₀ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr₀.le, norm_vec3_sq]; simp
  let μ₂c : ℝ := -r₀ / 2
  let μ₃c : ℝ := -(Real.sqrt 3 / 2) * r₀
  have hnorm_csnic : ‖vec3 0 μ₂c μ₃c‖ = r₀ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr₀.le, norm_vec3_sq]
    dsimp only [μ₂c, μ₃c]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq3]
  have hsqrt3_gt : 1 < Real.sqrt 3 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 3 := Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have ht34c : t34 1 1 (-2) μ₂c = -(r₀ ^ 2 / 4) := by
    dsimp only [μ₂c]; rw [t34_concrete]; ring
  have hμ₂c_neg : μ₂c < 0 := by dsimp only [μ₂c]; linarith
  have hμ₃c_lt : μ₃c < t34 1 1 (-2) μ₂c := by
    have h_sq_lt : r₀ ^ 2 / 4 < (Real.sqrt 3 / 2) * r₀ := by nlinarith
    dsimp only [μ₃c]; linarith [ht34c]
  have hμ₃c_neg : μ₃c < 0 := by
    have hpos : 0 < (Real.sqrt 3 / 2) * r₀ := mul_pos (half_pos (by linarith)) hr₀
    dsimp only [μ₃c]; linarith
  refine ⟨r₀, η₃, η₁, hr₀, hr₀_le, hη₃, hη₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    μ₁, hμ₁_pos, hnorm_het, ?_, ?_⟩
  · rcases hpart (-r₀) 0 0 hnorm_neg with
        ⟨_, hempty, hper | ⟨heq, _⟩ | ⟨hgt, _⟩⟩ | hzero | hpos
    · exact ⟨hnorm_neg, hempty, hper.2⟩
    · exfalso; have hpos_t := t12_pos_of_neg (ρ := -2) (x := 0) (neg_lt_zero.mpr hr₀) one_pos
      linarith
    · exfalso; have hpos_t := t12_pos_of_neg (ρ := -2) (x := 0) (neg_lt_zero.mpr hr₀) one_pos
      linarith
    · exfalso; linarith [hzero.1]
    · exfalso; linarith [hpos.1]
  · refine ⟨hnorm_top, ?_⟩
    rcases hpart 0 0 r₀ hnorm_top with h1 | ⟨_, _, hcases⟩ | h3
    · linarith [h1.1]
    · rcases hcases with ⟨_, _, hx⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ |
        ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> try linarith
      exact hx
    · linarith [h3.1]
  · refine ⟨hnorm_left, ?_⟩
    rcases hpart 0 (-r₀) 0 hnorm_left with h1 | ⟨_, _, hcases⟩ | h3
    · linarith [h1.1]
    · rcases hcases with ⟨_, h0, _⟩ | ⟨_, _, hx⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ |
        ⟨_, h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨h0, _⟩ <;> try linarith
      exact hx
    · linarith [h3.1]
  · exact ⟨hnorm_bot, by rw [t12_zero_at_zero, t23_zero],
      by rw [returnMap1_zero_at_zero, t34_zero one_pos (by norm_num), t41_zero],
      by rw [t41_zero]; linarith, ⟨by linarith, by linarith⟩⟩
  · have hnofix : ∀ x ∈ Icc 0 η₁, returnMap1 0 μ₂c μ₃c (-2) 1 1 1 (-2) (-1) (-1) x ≠ x := by
      rcases hpart 0 μ₂c μ₃c hnorm_csnic with h1 | ⟨_, _, hcases⟩ | h3
      · linarith [h1.1]
      · rcases hcases with ⟨h0, _⟩ | ⟨_, h0⟩ | ⟨h0, _⟩ | ⟨_, h0⟩ |
          ⟨_, h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, hq3⟩ | ⟨h0, _⟩
        · linarith
        · linarith [h0.1]
        · linarith
        · linarith [h0.1]
        · linarith
        · linarith
        · rcases hq3 with ⟨hgt, _⟩ | ⟨heq, _⟩ | ⟨_, _, hnf⟩
          · linarith
          · linarith
          · exact hnf
        · linarith
      · linarith [h3.1]
    have ht34c_neg : t34 1 1 (-2) μ₂c < 0 := by rw [ht34c]; exact neg_lt_zero.mpr (by positivity)
    have hR₁c_lt : returnMap1 0 μ₂c μ₃c (-2) 1 1 1 (-2) (-1) (-1) 0 < 0 := by
      rw [returnMap1_zero_at_zero, t41_canon]; linarith [hμ₃c_lt]
    exact ⟨hnorm_csnic, hμ₂c_neg, hμ₃c_lt, ht34c_neg, hR₁c_lt, hnofix⟩
  · have hsq : μ₁ ^ 2 + μ₁ = r₀ ^ 2 := by
      have h := congrArg (· ^ 2) hnorm_het
      rw [norm_vec3_sq, zero_pow two_ne_zero, add_zero, Real.sq_sqrt hμ₁_pos.le] at h
      linarith
    have hμ₁_lt1 : μ₁ < 1 := by nlinarith
    have hsqrt_lt1 : Real.sqrt μ₁ < 1 :=
      (Real.sqrt_lt_sqrt hμ₁_pos.le hμ₁_lt1).trans_eq Real.sqrt_one
    refine ⟨-Real.sqrt μ₁, -μ₁, ?_, ⟨by linarith, neg_lt_zero.mpr (Real.sqrt_pos.mpr hμ₁_pos)⟩,
      neg_lt_zero.mpr hμ₁_pos, ?_, ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) hr₀.le, norm_vec3_sq, zero_pow two_ne_zero, zero_add,
        neg_sq, neg_sq, Real.sq_sqrt hμ₁_pos.le]
      linarith
    · rw [t34_concrete, neg_sq, Real.sq_sqrt hμ₁_pos.le]
    · rw [returnMap1_zero_at_zero, t41_canon, t34_concrete, neg_sq, Real.sq_sqrt hμ₁_pos.le]
      ring
  · let f : ℝ → ℝ := fun x ↦ t12 0 (-2) 1 x - Real.sqrt (r₀ ^ 2 - x ^ 2)
    have hf_cont : Continuous f :=
      (continuous_t12 (by norm_num)).sub (Continuous.sqrt (continuous_const.sub (continuous_pow 2)))
    have hf0 : f 0 = -r₀ := by
      dsimp only [f]; rw [t12_zero_at_zero, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hr₀.le]
      ring
    have hfr : f r₀ = t12 0 (-2) 1 r₀ := by
      dsimp only [f]; rw [sub_self, Real.sqrt_zero, sub_zero]
    have ht12_r₀_pos : 0 < t12 0 (-2) 1 r₀ := t12_pos_of_zero one_pos hr₀
    obtain ⟨μ₃_h, hμ₃_Icc, hf_eq⟩ := intermediate_value_Icc hr₀.le hf_cont.continuousOn
      (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (f 0) (f r₀))
    have hμ₃_pos : 0 < μ₃_h := lt_of_le_of_ne hμ₃_Icc.1 (by rintro rfl; linarith)
    have hμ₃_lt : μ₃_h < r₀ := lt_of_le_of_ne hμ₃_Icc.2 (by rintro rfl; linarith)
    have hμ₂_eq : t12 0 (-2) 1 μ₃_h = Real.sqrt (r₀ ^ 2 - μ₃_h ^ 2) := sub_eq_zero.mp hf_eq
    have hdiff_nn : 0 ≤ r₀ ^ 2 - μ₃_h ^ 2 := by nlinarith
    refine ⟨t12 0 (-2) 1 μ₃_h, μ₃_h, ?_, t12_pos_of_zero one_pos hμ₃_pos, ⟨hμ₃_pos, hμ₃_lt⟩,
      rfl, by rw [returnMap3_zero one_pos (by norm_num), t23_canon, sub_self]⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) hr₀.le, norm_vec3_sq, hμ₂_eq, Real.sq_sqrt hdiff_nn]
    ring
  · rw [returnMap1_sqrt_at_pos hμ₁_pos.le, t34_zero one_pos (by norm_num), t41_zero]
  · rw [returnMap3_zero one_pos (by norm_num), t12_pos_at_sqrt hμ₁_pos.le, t23_zero]

end JointNonVacuity

end Papers.arxiv_2412_12298
