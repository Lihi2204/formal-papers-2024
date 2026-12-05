module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aykut Has, Beyhan Yılmaz, "On non-Newtonian
   Helices in Multiplicative Euclidean Space", arXiv:2403.11282 (v1),
   https://arxiv.org/abs/2403.11282. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11282.Helices

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Multiplicative g-Clad Helices and the Helix Hierarchy in $\mathbb{E}_*^3$

Formalizes Theorem 4.20 and Conclusion 4.21 of Has & Yılmaz, *On non-Newtonian
Helices in Multiplicative Euclidean Space*, `arXiv:2403.11282v1`.

## Main declarations

- `Papers.arxiv_2403_11282.isMulGCladHelix_iff_mulGCladRatio_const`: characterization of
  multiplicative g-clad helices by constancy of $\psi(s)$ (Theorem 4.20 `\label{teo2}`).
- `Papers.arxiv_2403_11282.isMulGeneralHelix_iff_isMulSlantHelix_and_mulSlantRatio_eq_zeroStar`,
  `Papers.arxiv_2403_11282.IsMulGeneralHelix.isMulSlantHelix`: multiplicative general helices
  as slant helices with $\sigma \equiv 0_*$ (Conclusion 4.21, Part 1).
- `Papers.arxiv_2403_11282.isMulSlantHelix_iff_isMulCladHelix_and_mulCladRatio_eq_zeroStar`,
  `Papers.arxiv_2403_11282.IsMulSlantHelix.isMulCladHelix`: multiplicative slant helices as
  clad helices with $\Gamma \equiv 0_*$ (Conclusion 4.21, Part 2).
- `Papers.arxiv_2403_11282.isMulCladHelix_iff_isMulGCladHelix_and_mulGCladRatio_eq_zeroStar`,
  `Papers.arxiv_2403_11282.IsMulCladHelix.isMulGCladHelix`: multiplicative clad helices as
  g-clad helices with $\psi \equiv 0_*$ (Conclusion 4.21, Part 3).

## Formalization Notes

See `README.md#formalization-notes` for source notes on Example 4.22.
-/

public section

open Filter Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2403_11282

open RStar

section Helpers

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma mulConst_iff_logPullback_const' {g : RStar → RStar} {I : Set RStar} :
    (∃ c : RStar, ∀ s ∈ I, g s = c) ↔ ∃ r : ℝ, ∀ t ∈ logStar '' I, logPullback g t = r := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨logStar c, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [logPullback_logStar, hc s hs]
  · rintro ⟨r, hr⟩
    refine ⟨ofReal r, fun s hs ↦ ?_⟩
    apply logStar_injective
    rw [logStar_ofReal, ← logPullback_logStar, hr (logStar s) ⟨s, hs, rfl⟩]

private lemma const_of_mulStarDeriv_eq_zeroStar_Ioo' {g : RStar → RStar} {a b : RStar}
    (hdiff : ∀ s ∈ mulIoo a b, MulDifferentiableAt g s)
    (hderiv : ∀ s ∈ mulIoo a b, mulStarDeriv g s = zeroStar) :
    ∀ s₁ ∈ mulIoo a b, ∀ s₂ ∈ mulIoo a b, g s₁ = g s₂ := by
  have h0 : ∀ t ∈ Set.Ioo (logStar a) (logStar b), HasDerivAt (logPullback g) 0 t := by
    intro t ht
    have hs : ofReal t ∈ mulIoo a b := by rw [mem_mulIoo_iff, logStar_ofReal]; exact ht
    have hd : DifferentiableAt ℝ (logPullback g) t := by
      simpa [mulDifferentiableAt_iff, logStar_ofReal] using hdiff (ofReal t) hs
    have hdv : deriv (logPullback g) t = 0 := by
      have h1 := logStar_mulStarDeriv (hdiff (ofReal t) hs)
      rw [hderiv (ofReal t) hs, logStar_zeroStar, logStar_ofReal] at h1
      exact h1.symm
    exact hdv ▸ hd.hasDerivAt
  intro s₁ hs₁ s₂ hs₂
  rw [mem_mulIoo_iff] at hs₁ hs₂
  have hconst : logPullback g (logStar s₁) = logPullback g (logStar s₂) := by
    refine (convex_Ioo (logStar a) (logStar b)).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (h0 t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ ?_)
      hs₁ hs₂
    rw [fderivWithin_of_isOpen isOpen_Ioo ht]
    ext
    simp [(h0 t ht).deriv]
  apply logStar_injective
  simpa using hconst

private lemma isGeneralizedHelixOn_of_toEuclidean_eq' {v₀ : RStar → EStar3} {η : ℝ → ℝ³}
    {I : Set RStar}
    (hv₀ : ∀ s ∈ I, toEuclidean (v₀ s) = InnerProductGeometry.curveTangent η (logStar s)) :
    (∃ v : EStar3, IsUnitStar v ∧ ∃ c : RStar, ∀ s ∈ I, innerStar (v₀ s) v = c) ↔
      InnerProductGeometry.IsGeneralizedHelixOn η (logStar '' I) := by
  rw [InnerProductGeometry.isGeneralizedHelixOn_def]
  constructor
  · rintro ⟨v, hv, c, hc⟩
    refine ⟨toEuclidean v, (isUnitStar_iff_norm_toEuclidean v).mp hv, logStar c, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [← hv₀ s hs, ← logStar_innerStar_eq_inner, hc s hs]
  · rintro ⟨u, hu, r, hr⟩
    refine ⟨toEuclidean.symm u, ?_, ofReal r, fun s hs ↦ ?_⟩
    · rw [isUnitStar_iff_norm_toEuclidean, toEuclidean.apply_symm_apply]; exact hu
    · apply logStar_injective
      rw [logStar_innerStar_eq_inner, hv₀ s hs, toEuclidean.apply_symm_apply, logStar_ofReal]
      exact hr (logStar s) ⟨s, hs, rfl⟩

/-- Smoothness of the Euclidean Frenet frame and curvature-torsion ratio for a regular $C^n$
curve $\eta$ ($n \ge 3$) with strictly positive curvature on an open set $U$. -/
private lemma frenet_invariants_contDiffOn' {n : ℕ} (hn : 3 ≤ n) {U : Set ℝ} (hU : IsOpen U)
    {η : ℝ → ℝ³} (hη : ContDiffOn ℝ n η U)
    (hκ : ∀ q ∈ U, 0 < InnerProductGeometry.frenetCurvature η q) :
    ContDiffOn ℝ (n - 1 : ℕ) (InnerProductGeometry.curveTangent η) U ∧
    ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.principalNormal η) U ∧
    ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.curveBinormal η) U ∧
    ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.frenetCurvature η) U ∧
    ContDiffOn ℝ (n - 3 : ℕ) (InnerProductGeometry.frenetTorsion η) U ∧
    ContDiffOn ℝ (n - 3 : ℕ)
      (fun q ↦ InnerProductGeometry.frenetTorsion η q /
        InnerProductGeometry.frenetCurvature η q) U := by
  have hd1 : ContDiffOn ℝ (n - 1 : ℕ) (deriv η) U :=
    hη.deriv_of_isOpen hU (by exact_mod_cast (show n - 1 + 1 ≤ n by omega))
  have hd2 : ContDiffOn ℝ (n - 2 : ℕ) (deriv (deriv η)) U :=
    hd1.deriv_of_isOpen hU (by exact_mod_cast (show n - 2 + 1 ≤ n - 1 by omega))
  have hreg : ∀ q ∈ U, deriv η q ≠ 0 := fun q hq ↦
    (InnerProductGeometry.frenetCurvature_pos_iff.mp (hκ q hq)).1
  have hacc : ∀ q ∈ U, InnerProductGeometry.curveNormalAccel η q ≠ 0 := fun q hq ↦
    (InnerProductGeometry.frenetCurvature_pos_iff.mp (hκ q hq)).2
  have hnorm_cd : ContDiffOn ℝ (n - 1 : ℕ) (fun q ↦ ‖deriv η q‖) U :=
    ContDiffOn.norm ℝ hd1 hreg
  have hT_cd : ContDiffOn ℝ (n - 1 : ℕ) (InnerProductGeometry.curveTangent η) U :=
    ((hnorm_cd.inv fun q hq ↦ norm_ne_zero_iff.mpr (hreg q hq)).smul hd1).congr fun q _ ↦ by
      rw [InnerProductGeometry.curveTangent_def]; rfl
  have hacc_cd : ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.curveNormalAccel η) U := by
    refine (hd2.sub ((((hnorm_cd.of_le (by exact_mod_cast (show n - 2 ≤ n - 1 by omega))).pow 2).inv
      fun q hq ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreg q hq))).mul
      (ContDiffOn.inner ℝ hd2 (hd1.of_le (by exact_mod_cast (show n - 2 ≤ n - 1 by omega)))) |>.smul
      (hd1.of_le (by exact_mod_cast (show n - 2 ≤ n - 1 by omega))))).congr fun q _ ↦ ?_
    simp only [InnerProductGeometry.curveNormalAccel_def, Pi.inv_apply, smul_smul]; rfl
  have hk_cd : ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.frenetCurvature η) U := by
    refine ((ContDiffOn.norm ℝ hacc_cd hacc).div
      ((hnorm_cd.of_le (by exact_mod_cast (show n - 2 ≤ n - 1 by omega))).pow 2)
      fun q hq ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreg q hq))).congr fun q _ ↦ ?_
    simp only [InnerProductGeometry.frenetCurvature_def, Pi.div_apply, div_eq_inv_mul]
  have hN_cd : ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.principalNormal η) U := by
    refine ((hk_cd.inv fun q hq ↦ (hκ q hq).ne').smul
      ((((hnorm_cd.of_le (by exact_mod_cast (show n - 2 ≤ n - 1 by omega))).pow 2).inv
        fun q hq ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hreg q hq))).smul hacc_cd)).congr
      fun q hq ↦ ?_
    simp only [InnerProductGeometry.principalNormal_def, smul_smul]
    congr 1
    simp only [InnerProductGeometry.frenetCurvature_def, Pi.mul_apply, Pi.inv_apply]
    field_simp [norm_ne_zero_iff.mpr (hacc q hq), norm_ne_zero_iff.mpr (hreg q hq)]
  have hB_cd : ContDiffOn ℝ (n - 2 : ℕ) (InnerProductGeometry.curveBinormal η) U := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
    have hTc : ∀ i : Fin 3, ContDiffOn ℝ (n - 2 : ℕ)
        (fun q ↦ (InnerProductGeometry.curveTangent η q).ofLp i) U :=
      contDiffOn_pi.mp (e.contDiff.comp_contDiffOn
        (hT_cd.of_le (by exact_mod_cast (show n - 2 ≤ n - 1 by omega))))
    have hNc : ∀ i : Fin 3, ContDiffOn ℝ (n - 2 : ℕ)
        (fun q ↦ (InnerProductGeometry.principalNormal η q).ofLp i) U :=
      contDiffOn_pi.mp (e.contDiff.comp_contDiffOn hN_cd)
    have hpi : ContDiffOn ℝ (n - 2 : ℕ)
        (fun q ↦ ofLp (InnerProductGeometry.curveTangent η q) ⨯₃
          ofLp (InnerProductGeometry.principalNormal η q)) U := by
      rw [contDiffOn_pi]; intro i; fin_cases i
      · exact ((hTc 1).mul (hNc 2)).sub ((hTc 2).mul (hNc 1))
      · exact ((hTc 2).mul (hNc 0)).sub ((hTc 0).mul (hNc 2))
      · exact ((hTc 0).mul (hNc 1)).sub ((hTc 1).mul (hNc 0))
    have heq : (e.symm ∘ fun q ↦ ofLp (InnerProductGeometry.curveTangent η q) ⨯₃
        ofLp (InnerProductGeometry.principalNormal η q)) =
        InnerProductGeometry.curveBinormal η := by
      ext q; rw [Function.comp_apply, InnerProductGeometry.curveBinormal_def]; rfl
    rw [← heq]; exact e.symm.contDiff.comp_contDiffOn hpi
  have hdB : ContDiffOn ℝ (n - 3 : ℕ) (deriv (InnerProductGeometry.curveBinormal η)) U :=
    hB_cd.deriv_of_isOpen hU (by exact_mod_cast (show n - 3 + 1 ≤ n - 2 by omega))
  have hτ_cd : ContDiffOn ℝ (n - 3 : ℕ) (InnerProductGeometry.frenetTorsion η) U := by
    refine (((hnorm_cd.of_le (by exact_mod_cast (show n - 3 ≤ n - 1 by omega))).inv
      fun q hq ↦ norm_ne_zero_iff.mpr (hreg q hq)) |>.mul
      (ContDiffOn.inner ℝ hdB
        (hN_cd.of_le (by exact_mod_cast (show n - 3 ≤ n - 2 by omega))))).neg.congr fun q _ ↦ ?_
    simp only [InnerProductGeometry.frenetTorsion_def, Pi.inv_apply]; ring
  exact ⟨hT_cd, hN_cd, hB_cd, hk_cd, hτ_cd,
    hτ_cd.div (hk_cd.of_le (by exact_mod_cast (show n - 3 ≤ n - 2 by omega)))
      fun q hq ↦ (hκ q hq).ne'⟩

private lemma normalIndicatrix_logCurve_smooth' {n : ℕ} (hn : 3 ≤ n) {x : RStar → EStar3}
    {I : Set RStar} (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I n)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ s ∈ I, mulCurvature x s ≠ zeroStar) :
    ContDiffOn ℝ (n - 2 : ℕ) (logCurve (normalIndicatrix x)) (logStar '' I) := by
  have hsm2 : IsMulSmoothOn x I 2 := hsmooth.of_le (by exact_mod_cast (show 2 ≤ n by omega))
  have hγ : ContDiffOn ℝ n (logCurve x) (logStar '' I) := (isMulSmoothOn_iff x I n).mp hsmooth
  have hκ_pos : ∀ q ∈ logStar '' I, 0 < InnerProductGeometry.frenetCurvature (logCurve x) q := by
    rintro _ ⟨r, hr, rfl⟩
    have hne : InnerProductGeometry.frenetCurvature (logCurve x) (logStar r) ≠ 0 := fun h0 ↦ by
      apply hκ r hr
      rw [mulCurvature_eq_mulCurveCurvature hopen hsm2 hunit hr]
      apply logStar_injective; rw [logStar_mulCurveCurvature, h0, logStar_zeroStar]
    exact lt_of_le_of_ne (InnerProductGeometry.frenetCurvature_nonneg _ _) hne.symm
  obtain ⟨_, hN_cd, _, _, _, _⟩ := frenet_invariants_contDiffOn' hn hopen hγ hκ_pos
  refine hN_cd.congr ?_
  rintro _ ⟨r, hr, rfl⟩
  rw [logCurve_logStar, normalIndicatrix_apply,
    mulNormal_eq_mulCurveNormal hopen hsm2 hunit hr, toEuclidean_mulCurveNormal]

/-- Differentiability of $\Gamma(s)$ for a $C_*^6$ unit-speed curve with $\kappa \neq 0_*$. -/
theorem mulDifferentiableAt_mulCladRatio {x : RStar → EStar3} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) (hsmooth : IsMulSmoothOn x I 6)
    (hunit : IsUnitSpeedMulCurve x I) (hκ : ∀ s ∈ I, mulCurvature x s ≠ zeroStar)
    {s : RStar} (hs : s ∈ I) :
    MulDifferentiableAt (mulCladRatio x) s := by
  have hsm5 : IsMulSmoothOn x I 5 := hsmooth.of_le (by norm_num)
  set η := logCurve (normalIndicatrix x)
  have hη_cd4 : ContDiffOn ℝ 4 η (logStar '' I) :=
    normalIndicatrix_logCurve_smooth' (by norm_num : 3 ≤ 6) hopen hsmooth hunit hκ
  have hη_κ_pos : ∀ q ∈ logStar '' I, 0 < InnerProductGeometry.frenetCurvature η q := by
    rintro _ ⟨r, hr, rfl⟩
    have h1 := congrArg logStar
      (normalIndicatrix_curvatures hopen hsm5 hunit hκ hr).1
    rw [logStar_mulCurveCurvature, logStar_rpowStar, logStar_addStar, logStar_oneStar,
      logStar_powStar, ← Real.sqrt_eq_rpow] at h1
    rw [h1]; exact Real.sqrt_pos.mpr (by positivity)
  obtain ⟨_, _, _, _, _, hg_cd⟩ :=
    frenet_invariants_contDiffOn' (by norm_num : 3 ≤ 4) hopen hη_cd4 hη_κ_pos
  have hΓ_ev : logPullback (mulCladRatio x) =ᶠ[nhds (logStar s)] fun q ↦
      InnerProductGeometry.frenetTorsion η q / InnerProductGeometry.frenetCurvature η q := by
    filter_upwards [hopen.mem_nhds ⟨s, hs, rfl⟩] with q hq
    rcases hq with ⟨w, hw, rfl⟩
    have h1 := congrArg logStar
      (normalIndicatrix_curvatures hopen hsm5 hunit hκ hw).2.2
    rw [logStar_divStar, logStar_mulCurveTorsion, logStar_mulCurveCurvature] at h1
    rw [logPullback_logStar, ← h1]
  rw [mulDifferentiableAt_iff]
  exact ((hg_cd.differentiableOn one_ne_zero (logStar s) ⟨s, hs, rfl⟩).differentiableAt
    (hopen.mem_nhds ⟨s, hs, rfl⟩)).congr_of_eventuallyEq hΓ_ev

end Helpers

section GCladHelix

/-- Theorem 4.20: A multiplicative naturally parametrized curve
$\mathbf{x} : I \subset \mathbb{R}_* \to \mathbb{E}_*^3$ with $\kappa \neq 0_*$ is a
multiplicative g-clad helix if and only if
$\psi(s) = \Gamma^*(s) /_* ((\kappa^{2*}(s) +_* \tau^{2*}(s))^{\frac{1}{2}*} \cdot_*
(e +_* \sigma^{2*}(s))^{\frac{1}{2}*} \cdot_* (e +_* \Gamma^{2*}(s))^{\frac{3}{2}*})$
is constant. -/
theorem isMulGCladHelix_iff_mulGCladRatio_const {x : RStar → EStar3} {a b : RStar}
    (hab : logStar a < logStar b) (hsmooth : IsMulSmoothOn x (mulIoo a b) 6)
    (hunit : IsUnitSpeedMulCurve x (mulIoo a b))
    (hκ : ∀ s ∈ mulIoo a b, mulCurvature x s ≠ zeroStar) :
    IsMulGCladHelix x (mulIoo a b) ↔
      ∃ c : RStar, ∀ s ∈ mulIoo a b, mulGCladRatio x s = c := by
  set I := mulIoo a b
  have hopen : IsOpen (logStar '' I) := isOpen_logStar_mulIoo a b
  have hsm3 : IsMulSmoothOn x I 3 := hsmooth.of_le (by norm_num)
  have hsm5 : IsMulSmoothOn x I 5 := hsmooth.of_le (by norm_num)
  set U := Set.Ioo (logStar a) (logStar b)
  set η := logCurve (normalIndicatrix x)
  set ζ := InnerProductGeometry.curveTangent η
  have hmemU : ∀ s ∈ I, logStar s ∈ U := fun s hs ↦ by
    dsimp only [U]; rw [← logStar_image_mulIoo]; exact ⟨s, hs, rfl⟩
  have hη_cd4 : ContDiffOn ℝ 4 η U := by
    dsimp only [U]; rw [← logStar_image_mulIoo]
    exact normalIndicatrix_logCurve_smooth' (by norm_num : 3 ≤ 6) hopen hsmooth hunit hκ
  have hη_κ_pos : ∀ t ∈ U, 0 < InnerProductGeometry.frenetCurvature η t := by
    intro t ht; dsimp only [U] at ht; rw [← logStar_image_mulIoo] at ht; rcases ht with ⟨s, hs, rfl⟩
    have h1 := congrArg logStar
      (normalIndicatrix_curvatures hopen hsm5 hunit hκ hs).1
    rw [logStar_mulCurveCurvature, logStar_rpowStar, logStar_addStar, logStar_oneStar,
      logStar_powStar, ← Real.sqrt_eq_rpow] at h1
    rw [h1]; exact Real.sqrt_pos.mpr (by positivity)
  obtain ⟨hζ_cd3, _, _, hκ_cd, _, hg_cd⟩ :=
    frenet_invariants_contDiffOn' (by norm_num : 3 ≤ 4) isOpen_Ioo hη_cd4 hη_κ_pos
  have hnorm_d1_cd : ContDiffOn ℝ 3 (fun q ↦ ‖deriv η q‖) U :=
    ContDiffOn.norm ℝ (hη_cd4.deriv_of_isOpen isOpen_Ioo (by norm_num)) fun q hq ↦
      (InnerProductGeometry.frenetCurvature_pos_iff.mp (hη_κ_pos q hq)).1
  have hζ_tan : ∀ t ∈ U,
      InnerProductGeometry.curveTangent ζ t = InnerProductGeometry.principalNormal η t := by
    intro t ht
    obtain ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hη_κ_pos t ht)
    have hTs := InnerProductGeometry.hasDerivAt_curveTangent
      ((hη_cd4.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds ht)) hreg
    have hc_pos : 0 < ‖deriv η t‖ * InnerProductGeometry.frenetCurvature η t :=
      mul_pos (norm_pos_iff.mpr hreg) (hη_κ_pos t ht)
    rw [InnerProductGeometry.curveTangent_def]
    change ‖deriv ζ t‖⁻¹ • deriv ζ t = _
    rw [hTs.deriv, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
      InnerProductGeometry.norm_principalNormal hacc, mul_one, smul_smul,
      inv_mul_cancel₀ hc_pos.ne', one_smul]
  have hhel : IsMulGCladHelix x I ↔ InnerProductGeometry.IsGeneralizedHelixOn ζ (logStar '' I) := by
    rw [isMulGCladHelix_iff, and_iff_right hκ]
    exact isGeneralizedHelixOn_of_toEuclidean_eq' fun s hs ↦ by
      rw [toEuclidean_mulCurveNormal, hζ_tan (logStar s) (hmemU s hs)]
  rw [hhel, logStar_image_mulIoo]
  set gfn : ℝ → ℝ :=
    fun q ↦ InnerProductGeometry.frenetTorsion η q / InnerProductGeometry.frenetCurvature η q
  have hζ_apparatus : ∀ q ∈ U,
      InnerProductGeometry.curveNormalAccel ζ q =
        ((‖deriv η q‖ * InnerProductGeometry.frenetCurvature η q) ^ 2) •
          (-InnerProductGeometry.curveTangent η q +
            gfn q • InnerProductGeometry.curveBinormal η q) ∧
      ‖-InnerProductGeometry.curveTangent η q +
        gfn q • InnerProductGeometry.curveBinormal η q‖ = Real.sqrt (1 + gfn q ^ 2) := by
    intro q hq
    obtain ⟨hregq, haccq⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hη_κ_pos q hq)
    have hTq := InnerProductGeometry.hasDerivAt_curveTangent
      ((hη_cd4.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hq)) hregq
    have hNq := InnerProductGeometry.hasDerivAt_principalNormal
      ((hη_cd4.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hq)) hregq haccq
    set vq := ‖deriv η q‖
    set kq := InnerProductGeometry.frenetCurvature η q
    have hvq : 0 < vq := norm_pos_iff.mpr hregq
    have hkq : 0 < kq := hη_κ_pos q hq
    have hwq_diff : DifferentiableAt ℝ
        (fun z ↦ ‖deriv η z‖ * InnerProductGeometry.frenetCurvature η z) q :=
      ((hnorm_d1_cd.differentiableOn (by norm_num) q hq).differentiableAt
        (isOpen_Ioo.mem_nhds hq)).mul
        ((hκ_cd.differentiableOn (by norm_num) q hq).differentiableAt (isOpen_Ioo.mem_nhds hq))
    have hev_q : deriv ζ =ᶠ[nhds q] fun z ↦
        (‖deriv η z‖ * InnerProductGeometry.frenetCurvature η z) •
          InnerProductGeometry.principalNormal η z := by
      filter_upwards [isOpen_Ioo.mem_nhds hq] with z hz
      obtain ⟨hregz, _⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hη_κ_pos z hz)
      exact (InnerProductGeometry.hasDerivAt_curveTangent
        ((hη_cd4.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hz)) hregz).deriv
    have hd2_q : deriv (deriv ζ) q =
        deriv (fun z ↦ ‖deriv η z‖ * InnerProductGeometry.frenetCurvature η z) q •
          InnerProductGeometry.principalNormal η q +
        (vq * kq) ^ 2 • (-InnerProductGeometry.curveTangent η q +
          gfn q • InnerProductGeometry.curveBinormal η q) := by
      have h1 := ((hwq_diff.hasDerivAt.smul hNq).congr_deriv (add_comm _ _)).deriv
      rw [Filter.EventuallyEq.deriv_eq hev_q]
      change deriv ((fun z ↦ ‖deriv η z‖ * InnerProductGeometry.frenetCurvature η z) •
        InnerProductGeometry.principalNormal η) q = _
      rw [h1]
      have hτq : InnerProductGeometry.frenetTorsion η q = kq * gfn q :=
        (mul_div_cancel₀ _ hkq.ne').symm
      ext i
      dsimp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      rw [hτq]; ring
    have hspeed_q : ‖deriv ζ q‖ = vq * kq := by
      rw [hTq.deriv, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hvq hkq),
        InnerProductGeometry.norm_principalNormal haccq, mul_one]
    have hinner_q : ⟪deriv (deriv ζ) q, deriv ζ q⟫ =
        deriv (fun z ↦ ‖deriv η z‖ * InnerProductGeometry.frenetCurvature η z) q * (vq * kq) := by
      have hBNq : ⟪InnerProductGeometry.curveBinormal η q,
          InnerProductGeometry.principalNormal η q⟫ = 0 := by
        rw [real_inner_comm, InnerProductGeometry.inner_principalNormal_curveBinormal]
      rw [hd2_q, hTq.deriv, inner_add_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, InnerProductGeometry.norm_principalNormal haccq,
        real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_neg_left,
        real_inner_smul_left, InnerProductGeometry.inner_curveTangent_principalNormal, hBNq]
      ring
    refine ⟨?_, ?_⟩
    · rw [InnerProductGeometry.curveNormalAccel_def, hinner_q, hd2_q, hspeed_q, hTq.deriv,
        smul_smul, smul_smul]
      have hc : ((vq * kq) ^ 2)⁻¹ *
          (deriv (fun z ↦ ‖deriv η z‖ * InnerProductGeometry.frenetCurvature η z) q *
            (vq * kq)) * (vq * kq) =
          deriv (fun z ↦ ‖deriv η z‖ * InnerProductGeometry.frenetCurvature η z) q := by
        field_simp [(mul_pos hvq hkq).ne']
      rw [hc, add_comm, add_sub_cancel_right]
    · have hsq : ‖-InnerProductGeometry.curveTangent η q +
          gfn q • InnerProductGeometry.curveBinormal η q‖ ^ 2 =
          Real.sqrt (1 + gfn q ^ 2) ^ 2 := by
        have hTBq := InnerProductGeometry.inner_curveTangent_curveBinormal η q
        have hBTq : ⟪InnerProductGeometry.curveBinormal η q,
            InnerProductGeometry.curveTangent η q⟫ = 0 := by rw [real_inner_comm, hTBq]
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq,
          InnerProductGeometry.norm_curveTangent hregq, real_inner_smul_right, inner_neg_left,
          hTBq, real_inner_smul_left, inner_neg_right, hBTq, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq,
          InnerProductGeometry.norm_curveBinormal hregq haccq, Real.sq_sqrt (by positivity)]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq
  have hκ_pos : ∀ q ∈ U, 0 < InnerProductGeometry.frenetCurvature ζ q := by
    intro q hq
    obtain ⟨hregq, haccq⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hη_κ_pos q hq)
    have hTq := InnerProductGeometry.hasDerivAt_curveTangent
      ((hη_cd4.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds hq)) hregq
    have hc_pos : 0 < ‖deriv η q‖ * InnerProductGeometry.frenetCurvature η q :=
      mul_pos (norm_pos_iff.mpr hregq) (hη_κ_pos q hq)
    have hspeed_q : ‖deriv ζ q‖ = ‖deriv η q‖ * InnerProductGeometry.frenetCurvature η q := by
      rw [hTq.deriv, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
        InnerProductGeometry.norm_principalNormal haccq, mul_one]
    rw [InnerProductGeometry.frenetCurvature_def, (hζ_apparatus q hq).1, norm_smul,
      Real.norm_eq_abs, abs_of_pos (pow_pos hc_pos 2), (hζ_apparatus q hq).2, hspeed_q]
    have h1 : ((‖deriv η q‖ * InnerProductGeometry.frenetCurvature η q) ^ 2)⁻¹ *
        ((‖deriv η q‖ * InnerProductGeometry.frenetCurvature η q) ^ 2 *
          Real.sqrt (1 + gfn q ^ 2)) =
        Real.sqrt (1 + gfn q ^ 2) :=
      inv_mul_cancel_left₀ (pow_ne_zero 2 hc_pos.ne') _
    rw [h1]; exact Real.sqrt_pos.mpr (by positivity)
  rw [InnerProductGeometry.isGeneralizedHelixOn_Ioo_iff_torsion_div_curvature_const
    hab hζ_cd3 hκ_pos, ← logStar_image_mulIoo, mulConst_iff_logPullback_const']
  have hratio : ∀ s ∈ I,
      InnerProductGeometry.frenetTorsion ζ (logStar s) /
        InnerProductGeometry.frenetCurvature ζ (logStar s) = logStar (mulGCladRatio x s) := by
    intro s hs
    have ht : logStar s ∈ U := hmemU s hs
    obtain ⟨hreg, hacc⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hη_κ_pos (logStar s) ht)
    have hTs := InnerProductGeometry.hasDerivAt_curveTangent
      ((hη_cd4.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds ht)) hreg
    have hN_at := InnerProductGeometry.hasDerivAt_principalNormal
      ((hη_cd4.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds ht)) hreg hacc
    have hB_at := InnerProductGeometry.hasDerivAt_curveBinormal
      ((hη_cd4.of_le (by norm_num)).contDiffAt (isOpen_Ioo.mem_nhds ht)) hreg hacc
    set vn := ‖deriv η (logStar s)‖
    set kn := InnerProductGeometry.frenetCurvature η (logStar s)
    set τn := InnerProductGeometry.frenetTorsion η (logStar s)
    set g := τn / kn
    set r : ℝ := Real.sqrt (1 + g ^ 2)
    have hvn_pos : 0 < vn := norm_pos_iff.mpr hreg
    have hkn_pos : 0 < kn := hη_κ_pos (logStar s) ht
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hsq_r : r ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
    have hT_n := InnerProductGeometry.norm_curveTangent hreg
    have hN_n := InnerProductGeometry.norm_principalNormal hacc
    have hB_n := InnerProductGeometry.norm_curveBinormal hreg hacc
    have hTN := InnerProductGeometry.inner_curveTangent_principalNormal η (logStar s)
    have hTB := InnerProductGeometry.inner_curveTangent_curveBinormal η (logStar s)
    have hNB := InnerProductGeometry.inner_principalNormal_curveBinormal η (logStar s)
    have hNT : ⟪InnerProductGeometry.principalNormal η (logStar s),
        InnerProductGeometry.curveTangent η (logStar s)⟫ = 0 := by rw [real_inner_comm, hTN]
    have hBT : ⟪InnerProductGeometry.curveBinormal η (logStar s),
        InnerProductGeometry.curveTangent η (logStar s)⟫ = 0 := by rw [real_inner_comm, hTB]
    have hBN : ⟪InnerProductGeometry.curveBinormal η (logStar s),
        InnerProductGeometry.principalNormal η (logStar s)⟫ = 0 := by rw [real_inner_comm, hNB]
    have hζ_speed : ‖deriv ζ (logStar s)‖ = vn * kn := by
      rw [hTs.deriv, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hvn_pos hkn_pos),
        hN_n, mul_one]
    have hζ_reg : deriv ζ (logStar s) ≠ 0 := by
      rw [← norm_ne_zero_iff, hζ_speed]; exact (mul_pos hvn_pos hkn_pos).ne'
    have hζ_acc : InnerProductGeometry.curveNormalAccel ζ (logStar s) ≠ 0 :=
      (InnerProductGeometry.frenetCurvature_pos_iff.mp (hκ_pos (logStar s) ht)).2
    have hζ_κ : InnerProductGeometry.frenetCurvature ζ (logStar s) = r := by
      rw [InnerProductGeometry.frenetCurvature_def, (hζ_apparatus (logStar s) ht).1, norm_smul,
        Real.norm_eq_abs, abs_of_pos (pow_pos (mul_pos hvn_pos hkn_pos) 2),
        (hζ_apparatus (logStar s) ht).2, hζ_speed]
      exact inv_mul_cancel_left₀ (pow_ne_zero 2 (mul_pos hvn_pos hkn_pos).ne') _
    have hNζ_eq : ∀ q ∈ U, InnerProductGeometry.principalNormal ζ q =
        (Real.sqrt (1 + gfn q ^ 2))⁻¹ •
          (-InnerProductGeometry.curveTangent η q +
            gfn q • InnerProductGeometry.curveBinormal η q) := by
      intro q hq
      obtain ⟨hregq, _⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp (hη_κ_pos q hq)
      have hcq : 0 < ‖deriv η q‖ * InnerProductGeometry.frenetCurvature η q :=
        mul_pos (norm_pos_iff.mpr hregq) (hη_κ_pos q hq)
      rw [InnerProductGeometry.principalNormal_def, (hζ_apparatus q hq).1, norm_smul,
        Real.norm_eq_abs, abs_of_pos (pow_pos hcq 2), (hζ_apparatus q hq).2, _root_.mul_inv_rev,
        smul_smul]
      congr 1; field_simp [hcq.ne']; exact div_self (hη_κ_pos q hq).ne'
    have hg_diff : DifferentiableAt ℝ gfn (logStar s) :=
      (hg_cd.differentiableOn one_ne_zero (logStar s) ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hsqrt_at : HasDerivAt (fun q ↦ (Real.sqrt (1 + gfn q ^ 2))⁻¹)
        (-(g * deriv gfn (logStar s)) / r ^ 3) (logStar s) := by
      have h1 : HasDerivAt (fun q ↦ 1 + gfn q ^ 2)
          (0 + (2 : ℝ) * g ^ (2 - 1) * deriv gfn (logStar s)) (logStar s) :=
        (hasDerivAt_const (logStar s) (1 : ℝ)).add (hg_diff.hasDerivAt.pow 2)
      have h2 : HasDerivAt (fun q ↦ Real.sqrt (1 + gfn q ^ 2))
          (g * deriv gfn (logStar s) / r) (logStar s) :=
        (h1.sqrt (by positivity)).congr_deriv (by simp only [zero_add]; ring)
      refine (h2.inv hr_ne).congr_deriv ?_
      calc -(g * deriv gfn (logStar s) / r) / r ^ 2
          = -(g * deriv gfn (logStar s)) / (r * r ^ 2) := by ring
        _ = -(g * deriv gfn (logStar s)) / r ^ 3 := by ring
    have hterm1 : HasDerivAt (fun q ↦ (Real.sqrt (1 + gfn q ^ 2))⁻¹ •
        (-InnerProductGeometry.curveTangent η q))
        ((-(g * deriv gfn (logStar s)) / r ^ 3) •
            (-InnerProductGeometry.curveTangent η (logStar s)) +
          r⁻¹ • (-((vn * kn) • InnerProductGeometry.principalNormal η (logStar s))))
        (logStar s) :=
      (hsqrt_at.smul hTs.neg).congr_deriv (add_comm _ _)
    have hterm2 : HasDerivAt (fun q ↦ (Real.sqrt (1 + gfn q ^ 2))⁻¹ •
        (gfn q • InnerProductGeometry.curveBinormal η q))
        ((-(g * deriv gfn (logStar s)) / r ^ 3) •
            (g • InnerProductGeometry.curveBinormal η (logStar s)) +
          r⁻¹ • (deriv gfn (logStar s) • InnerProductGeometry.curveBinormal η (logStar s) +
            g • (-(vn * τn) • InnerProductGeometry.principalNormal η (logStar s))))
        (logStar s) := by
      refine (hsqrt_at.smul
        ((hg_diff.hasDerivAt.smul hB_at).congr_deriv (add_comm _ _))).congr_deriv ?_
      ext i
      simp only [PiLp.add_apply]
      exact add_comm _ _
    have hev_Nζ : InnerProductGeometry.principalNormal ζ =ᶠ[nhds (logStar s)]
        fun q ↦ (Real.sqrt (1 + gfn q ^ 2))⁻¹ •
          (-InnerProductGeometry.curveTangent η q +
            gfn q • InnerProductGeometry.curveBinormal η q) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hNζ_eq
    have hNζ_deriv : deriv (InnerProductGeometry.principalNormal ζ) (logStar s) =
        ((-(g * deriv gfn (logStar s)) / r ^ 3) •
            (-InnerProductGeometry.curveTangent η (logStar s)) +
          r⁻¹ • (-((vn * kn) • InnerProductGeometry.principalNormal η (logStar s)))) +
        ((-(g * deriv gfn (logStar s)) / r ^ 3) •
            (g • InnerProductGeometry.curveBinormal η (logStar s)) +
          r⁻¹ • (deriv gfn (logStar s) • InnerProductGeometry.curveBinormal η (logStar s) +
            g • (-(vn * τn) • InnerProductGeometry.principalNormal η (logStar s)))) := by
      rw [Filter.EventuallyEq.deriv_eq hev_Nζ]
      exact ((hterm1.add hterm2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by dsimp only [Pi.add_apply]; rw [smul_add])).deriv
    have hBζ_decomp : InnerProductGeometry.curveBinormal ζ (logStar s) =
        r⁻¹ • (g • InnerProductGeometry.curveTangent η (logStar s) +
          InnerProductGeometry.curveBinormal η (logStar s)) := by
      rw [InnerProductGeometry.curveBinormal_def, hζ_tan (logStar s) ht, hNζ_eq (logStar s) ht]
      ext i
      have hc : (ofLp (InnerProductGeometry.principalNormal η (logStar s)) ⨯₃
          ofLp (InnerProductGeometry.curveBinormal η (logStar s))) i =
          (InnerProductGeometry.curveTangent η (logStar s)).ofLp i := by
        have h2 : ⟪InnerProductGeometry.principalNormal η (logStar s),
            InnerProductGeometry.principalNormal η (logStar s)⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, hN_n, one_pow]
        have h3 := hTN
        rw [InnerProductGeometry.curveBinormal_def]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct, Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply, Matrix.vecHead,
          Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two] at h2 h3 ⊢
        set T := InnerProductGeometry.curveTangent η (logStar s)
        set N := InnerProductGeometry.principalNormal η (logStar s)
        fin_cases i
        · dsimp
          linear_combination T.ofLp 0 * h2 - N.ofLp 0 * h3
        · dsimp
          linear_combination T.ofLp 1 * h2 - N.ofLp 1 * h3
        · dsimp
          linear_combination T.ofLp 2 * h2 - N.ofLp 2 * h3
      have h12 : (ofLp (InnerProductGeometry.principalNormal η (logStar s)) ⨯₃
          ofLp (InnerProductGeometry.curveTangent η (logStar s))) i =
          -(InnerProductGeometry.curveBinormal η (logStar s)).ofLp i := by
        have := congrFun (cross_anticomm (ofLp (InnerProductGeometry.principalNormal η (logStar s)))
          (ofLp (InnerProductGeometry.curveTangent η (logStar s)))) i
        rw [InnerProductGeometry.curveBinormal_def]
        simpa [Pi.neg_apply] using neg_eq_iff_eq_neg.mp this
      simp only [ofLp_smul, ofLp_add, ofLp_neg, map_smul, map_add, map_neg, Pi.smul_apply,
        Pi.add_apply, Pi.neg_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      rw [h12, hc]; ring
    have hTη_Bζ : ⟪InnerProductGeometry.curveTangent η (logStar s),
        InnerProductGeometry.curveBinormal ζ (logStar s)⟫ = g / r := by
      rw [hBζ_decomp, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hT_n, hTB]; ring
    have hBη_Bζ : ⟪InnerProductGeometry.curveBinormal η (logStar s),
        InnerProductGeometry.curveBinormal ζ (logStar s)⟫ = r⁻¹ := by
      rw [hBζ_decomp, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hB_n, hBT]; ring
    have hNη_Bζ : ⟪InnerProductGeometry.principalNormal η (logStar s),
        InnerProductGeometry.curveBinormal ζ (logStar s)⟫ = 0 := by
      rw [← hζ_tan (logStar s) ht]
      exact InnerProductGeometry.inner_curveTangent_curveBinormal ζ (logStar s)
    have hfs_ζ := InnerProductGeometry.frenet_serret_equations
      (hζ_cd3.contDiffAt (isOpen_Ioo.mem_nhds ht)) hζ_reg hζ_acc
    have hinner_fs := congrArg (fun w ↦ ⟪w, InnerProductGeometry.curveBinormal ζ (logStar s)⟫)
      hfs_ζ.2.1
    have hnormBζ := InnerProductGeometry.norm_curveBinormal hζ_reg hζ_acc
    dsimp only [ζ] at hTη_Bζ hBη_Bζ hNη_Bζ hinner_fs hnormBζ
    rw [hNζ_deriv, hζ_speed] at hinner_fs
    simp only [inner_add_left, real_inner_smul_left, inner_neg_left,
      InnerProductGeometry.inner_curveTangent_curveBinormal, real_inner_self_eq_norm_sq,
      hnormBζ, hTη_Bζ, hNη_Bζ, hBη_Bζ] at hinner_fs
    have hτ_ζ : InnerProductGeometry.frenetTorsion ζ (logStar s) =
        deriv gfn (logStar s) / (vn * kn * r ^ 2) := by
      have hr1 : r⁻¹ = r ^ 2 / r ^ 3 := by field_simp [hr_ne]
      have h1 : vn * kn * InnerProductGeometry.frenetTorsion ζ (logStar s) =
          deriv gfn (logStar s) / r ^ 2 := by
        have hcalc : -(g * deriv gfn (logStar s)) / r ^ 3 * -(g / r) +
            r⁻¹ * -(vn * kn * 0) +
            (-(g * deriv gfn (logStar s)) / r ^ 3 * (g * r⁻¹) +
              r⁻¹ * (deriv gfn (logStar s) * r⁻¹ + g * -(vn * τn * 0))) =
            deriv gfn (logStar s) / r ^ 2 := by
          rw [hr1]; field_simp [hr_ne]; ring
        linarith
      field_simp [(mul_pos hvn_pos hkn_pos).ne', hr_ne] at h1 ⊢; linarith
    have hΓ_ev : logPullback (mulCladRatio x) =ᶠ[nhds (logStar s)] gfn := by
      filter_upwards [hopen.mem_nhds ⟨s, hs, rfl⟩] with q hq
      rcases hq with ⟨w, hw, rfl⟩
      have h1 := congrArg logStar
        (normalIndicatrix_curvatures hopen hsm5 hunit hκ hw).2.2
      rw [logStar_divStar, logStar_mulCurveTorsion, logStar_mulCurveCurvature] at h1
      rw [logPullback_logStar, ← h1]
    have hdg_eq : deriv gfn (logStar s) = logStar (mulStarDeriv (mulCladRatio x) s) := by
      rw [logStar_mulStarDeriv
        (mulDifferentiableAt_mulCladRatio hopen hsmooth hunit hκ hs),
        Filter.EventuallyEq.deriv_eq hΓ_ev]
    have hvn_eq : vn =
        Real.sqrt (logStar (mulCurvature x s) ^ 2 + logStar (mulTorsion x s) ^ 2) := by
      have hdiff_η : DifferentiableAt ℝ η (logStar s) :=
        (hη_cd4.differentiableOn (by norm_num) (logStar s) ht).differentiableAt
          (isOpen_Ioo.mem_nhds ht)
      have hd_η : vn = logStar (normStar (vecMulStarDeriv (normalIndicatrix x) s)) := by
        change ‖deriv η (logStar s)‖ = _
        rw [← toEuclidean_vecMulStarDeriv hdiff_η, logStar_normStar_eq_norm]
      have hnorm_n : logStar (normStar (vecMulStarDeriv (normalIndicatrix x) s)) =
          logStar (mulCurvature x s) *
            Real.sqrt (1 + logStar (mulTorsionCurvatureRatio x s) ^ 2) := by
        rw [normalIndicatrix_def, vecMulStarDeriv_mulNormal hopen hsm3 hunit hs (hκ s hs),
          logStar_normStar_eq_norm, toEuclidean_vecAddStar, toEuclidean_vecNegStar,
          toEuclidean_smulStar, toEuclidean_smulStar,
          mulTangent_eq_mulCurveTangent (hsmooth.of_le (by norm_num)) hopen hunit hs,
          mulBinormal_eq_mulCurveBinormal hopen (hsmooth.of_le (by norm_num)) hunit hs,
          toEuclidean_mulCurveTangent, toEuclidean_mulCurveBinormal,
          mulCurvature_eq_mulCurveCurvature hopen (hsmooth.of_le (by norm_num)) hunit hs,
          logStar_mulCurveCurvature,
          mulTorsion_eq_mulCurveTorsion hopen hsm3 hunit hs (hκ s hs),
          logStar_mulCurveTorsion, logStar_mulTorsionCurvatureRatio,
          mulTorsion_eq_mulCurveTorsion hopen hsm3 hunit hs (hκ s hs), logStar_mulCurveTorsion,
          mulCurvature_eq_mulCurveCurvature hopen (hsmooth.of_le (by norm_num)) hunit hs,
          logStar_mulCurveCurvature]
        have hk0_pos : 0 < InnerProductGeometry.frenetCurvature (logCurve x) (logStar s) := by
          have hne :
              InnerProductGeometry.frenetCurvature (logCurve x) (logStar s) ≠ 0 := fun h0 ↦ by
            apply hκ s hs
            rw [mulCurvature_eq_mulCurveCurvature hopen (hsmooth.of_le (by norm_num)) hunit hs]
            apply logStar_injective; rw [logStar_mulCurveCurvature, h0, logStar_zeroStar]
          exact lt_of_le_of_ne (InnerProductGeometry.frenetCurvature_nonneg _ _) hne.symm
        obtain ⟨hreg0, hacc0⟩ := InnerProductGeometry.frenetCurvature_pos_iff.mp hk0_pos
        have hTn0 := InnerProductGeometry.norm_curveTangent hreg0
        have hBn0 := InnerProductGeometry.norm_curveBinormal hreg0 hacc0
        have hTB0 := InnerProductGeometry.inner_curveTangent_curveBinormal (logCurve x) (logStar s)
        have hBT0 : ⟪InnerProductGeometry.curveBinormal (logCurve x) (logStar s),
            InnerProductGeometry.curveTangent (logCurve x) (logStar s)⟫ = 0 := by
          rw [real_inner_comm, hTB0]
        have hsq0 : ‖-(InnerProductGeometry.frenetCurvature (logCurve x) (logStar s) •
            InnerProductGeometry.curveTangent (logCurve x) (logStar s)) +
            InnerProductGeometry.frenetTorsion (logCurve x) (logStar s) •
            InnerProductGeometry.curveBinormal (logCurve x) (logStar s)‖ ^ 2 =
            (InnerProductGeometry.frenetCurvature (logCurve x) (logStar s) *
              Real.sqrt (1 + (InnerProductGeometry.frenetTorsion (logCurve x) (logStar s) /
                InnerProductGeometry.frenetCurvature (logCurve x) (logStar s)) ^ 2)) ^ 2 := by
          have hsq1 :
              ⟪-(InnerProductGeometry.frenetCurvature (logCurve x) (logStar s) •
                  InnerProductGeometry.curveTangent (logCurve x) (logStar s)) +
                InnerProductGeometry.frenetTorsion (logCurve x) (logStar s) •
                  InnerProductGeometry.curveBinormal (logCurve x) (logStar s),
                -(InnerProductGeometry.frenetCurvature (logCurve x) (logStar s) •
                  InnerProductGeometry.curveTangent (logCurve x) (logStar s)) +
                InnerProductGeometry.frenetTorsion (logCurve x) (logStar s) •
                  InnerProductGeometry.curveBinormal (logCurve x) (logStar s)⟫ =
              InnerProductGeometry.frenetCurvature (logCurve x) (logStar s) ^ 2 +
                InnerProductGeometry.frenetTorsion (logCurve x) (logStar s) ^ 2 := by
            simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
              real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
              norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hTn0, hTB0, hBT0, hBn0]
            ring
          rw [← real_inner_self_eq_norm_sq, hsq1, mul_pow, Real.sq_sqrt (by positivity)]
          field_simp [hk0_pos.ne']
        exact (sq_eq_sq₀ (norm_nonneg _)
          (mul_nonneg hk0_pos.le (Real.sqrt_nonneg _))).mp hsq0
      have hk0_pos : 0 < logStar (mulCurvature x s) := by
        rw [mulCurvature_eq_mulCurveCurvature hopen (hsmooth.of_le (by norm_num)) hunit hs,
          logStar_mulCurveCurvature]
        have hne : InnerProductGeometry.frenetCurvature (logCurve x) (logStar s) ≠ 0 := fun h0 ↦ by
          apply hκ s hs
          rw [mulCurvature_eq_mulCurveCurvature hopen (hsmooth.of_le (by norm_num)) hunit hs]
          apply logStar_injective; rw [logStar_mulCurveCurvature, h0, logStar_zeroStar]
        exact lt_of_le_of_ne (InnerProductGeometry.frenetCurvature_nonneg _ _) hne.symm
      rw [hd_η, hnorm_n, logStar_mulTorsionCurvatureRatio]
      have hsq_kt : logStar (mulCurvature x s) ^ 2 + logStar (mulTorsion x s) ^ 2 =
          (logStar (mulCurvature x s) *
            Real.sqrt (1 + (logStar (mulTorsion x s) / logStar (mulCurvature x s)) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hk0_pos.ne']
      exact (sq_eq_sq₀ (mul_nonneg hk0_pos.le (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)).mp (hsq_kt.symm.trans (Real.sq_sqrt (by positivity)).symm)
    have hkn_eq : kn = Real.sqrt (1 + logStar (mulSlantRatio x s) ^ 2) := by
      have h1 := congrArg logStar
        (normalIndicatrix_curvatures hopen hsm5 hunit hκ hs).1
      rwa [logStar_mulCurveCurvature, logStar_rpowStar, logStar_addStar, logStar_oneStar,
        logStar_powStar, ← Real.sqrt_eq_rpow] at h1
    have hg_eq : g = logStar (mulCladRatio x s) := by
      have h1 := congrArg logStar
        (normalIndicatrix_curvatures hopen hsm5 hunit hκ hs).2.2
      rwa [logStar_divStar, logStar_mulCurveTorsion, logStar_mulCurveCurvature] at h1
    rw [hτ_ζ, hζ_κ, hdg_eq, hvn_eq, hkn_eq, logStar_mulGCladRatio, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow]
    have hr3 : r ^ 2 * r = (1 + logStar (mulCladRatio x s) ^ 2) ^ ((3 : ℝ) / 2) := by
      have hpos : 0 < 1 + logStar (mulCladRatio x s) ^ 2 := by positivity
      rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hpos, Real.rpow_one,
        ← Real.sqrt_eq_rpow, ← hg_eq, hsq_r]
    rw [div_div, mul_assoc _ (r ^ 2) r, hr3]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [logPullback_logStar, ← hratio s hs]; exact hc (logStar s) ⟨s, hs, rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [hratio s hs, ← logPullback_logStar]; exact hc (logStar s) ⟨s, hs, rfl⟩

end GCladHelix

section Hierarchy

private lemma mulStarDeriv_eq_zeroStar_of_const_on_open {g : RStar → RStar} {I : Set RStar}
    (hopen : IsOpen (logStar '' I)) {s : RStar} (hs : s ∈ I)
    (hg : MulDifferentiableAt g s) {c : RStar} (hc : ∀ r ∈ I, g r = c) :
    mulStarDeriv g s = zeroStar := by
  apply logStar_injective
  rw [logStar_mulStarDeriv hg, logStar_zeroStar]
  have hev_c : logPullback g =ᶠ[nhds (logStar s)] fun _ ↦ logStar c := by
    filter_upwards [hopen.mem_nhds ⟨s, hs, rfl⟩] with q hq
    rcases hq with ⟨r, hr, rfl⟩
    rw [logPullback_logStar, hc r hr]
  rw [hev_c.deriv_eq, deriv_const]

private lemma exists_const_of_mulStarDeriv_eq_zeroStar_Ioo {g : RStar → RStar} {a b : RStar}
    (hab : logStar a < logStar b) (hg : ∀ r ∈ mulIoo a b, MulDifferentiableAt g r)
    (hd0 : ∀ r ∈ mulIoo a b, mulStarDeriv g r = zeroStar) :
    ∃ c : RStar, ∀ s ∈ mulIoo a b, g s = c := by
  set s₀ := ofReal ((logStar a + logStar b) / 2)
  have hs₀ : s₀ ∈ mulIoo a b := by
    rw [mem_mulIoo_iff, logStar_ofReal]
    exact ⟨by linarith, by linarith⟩
  exact ⟨g s₀, fun s hs ↦ const_of_mulStarDeriv_eq_zeroStar_Ioo' hg hd0 s hs s₀ hs₀⟩

/-- Conclusion 4.21 (Part 1): A multiplicative curve $\mathbf{x}$ with $\kappa \neq 0_*$ is a
multiplicative general helix if and only if it is a multiplicative slant helix with
$\sigma \equiv 0_*$. -/
theorem isMulGeneralHelix_iff_isMulSlantHelix_and_mulSlantRatio_eq_zeroStar
    {x : RStar → EStar3} {a b : RStar}
    (hab : logStar a < logStar b) (hsmooth : IsMulSmoothOn x (mulIoo a b) 4)
    (hunit : IsUnitSpeedMulCurve x (mulIoo a b))
    (hκ : ∀ s ∈ mulIoo a b, mulCurvature x s ≠ zeroStar) :
    IsMulGeneralHelix x (mulIoo a b) ↔
      IsMulSlantHelix x (mulIoo a b) ∧ ∀ s ∈ mulIoo a b, mulSlantRatio x s = zeroStar := by
  set I := mulIoo a b
  have hopen : IsOpen (logStar '' I) := isOpen_logStar_mulIoo a b
  have hsm3 : IsMulSmoothOn x I 3 := hsmooth.of_le (by norm_num)
  constructor
  · intro hgen
    obtain ⟨c, hc⟩ := (isMulGeneralHelix_iff_ratio_const hab hsm3 hunit hκ).mp hgen
    have hσ0 : ∀ s ∈ I, mulSlantRatio x s = zeroStar := by
      intro s hs
      have hd0 := mulStarDeriv_eq_zeroStar_of_const_on_open hopen hs
        (mulDifferentiableAt_mulTorsionCurvatureRatio hopen hsmooth hunit hκ hs) hc
      apply logStar_injective
      rw [logStar_mulSlantRatio, hd0, logStar_zeroStar, zero_div]
    exact ⟨(isMulSlantHelix_iff_mulSlantRatio_const hab hsmooth hunit hκ).mpr ⟨zeroStar, hσ0⟩, hσ0⟩
  · rintro ⟨_, hσ0⟩
    have hd0 : ∀ s ∈ I, mulStarDeriv (mulTorsionCurvatureRatio x) s = zeroStar := by
      intro s hs
      have h1 := congrArg logStar (hσ0 s hs)
      rw [logStar_mulSlantRatio, logStar_zeroStar] at h1
      have hk0 : logStar (mulCurvature x s) ≠ 0 := fun h ↦ hκ s hs (logStar_eq_zero_iff.mp h)
      have hs0 : (1 + logStar (mulTorsionCurvatureRatio x s) ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := by
        positivity
      apply logStar_injective
      rw [logStar_zeroStar]
      exact (div_eq_zero_iff.mp h1).resolve_right (mul_ne_zero hk0 hs0)
    exact (isMulGeneralHelix_iff_ratio_const hab hsm3 hunit hκ).mpr
      (exists_const_of_mulStarDeriv_eq_zeroStar_Ioo hab
        (fun r hr ↦ mulDifferentiableAt_mulTorsionCurvatureRatio hopen hsmooth hunit hκ hr) hd0)

theorem IsMulGeneralHelix.isMulSlantHelix {x : RStar → EStar3} {a b : RStar}
    (hab : logStar a < logStar b) (hsmooth : IsMulSmoothOn x (mulIoo a b) 4)
    (hunit : IsUnitSpeedMulCurve x (mulIoo a b))
    (hκ : ∀ s ∈ mulIoo a b, mulCurvature x s ≠ zeroStar)
    (h : IsMulGeneralHelix x (mulIoo a b)) :
    IsMulSlantHelix x (mulIoo a b) :=
  ((isMulGeneralHelix_iff_isMulSlantHelix_and_mulSlantRatio_eq_zeroStar
    hab hsmooth hunit hκ).mp h).1

/-- Conclusion 4.21 (Part 2): A regular multiplicative curve $\mathbf{x}$ with $\kappa \neq 0_*$
is a multiplicative slant helix if and only if it is a multiplicative clad helix with
$\Gamma \equiv 0_*$. -/
theorem isMulSlantHelix_iff_isMulCladHelix_and_mulCladRatio_eq_zeroStar
    {x : RStar → EStar3} {a b : RStar}
    (hab : logStar a < logStar b) (hsmooth : IsMulSmoothOn x (mulIoo a b) 5)
    (hunit : IsUnitSpeedMulCurve x (mulIoo a b))
    (hκ : ∀ s ∈ mulIoo a b, mulCurvature x s ≠ zeroStar) :
    IsMulSlantHelix x (mulIoo a b) ↔
      IsMulCladHelix x (mulIoo a b) ∧ ∀ s ∈ mulIoo a b, mulCladRatio x s = zeroStar := by
  set I := mulIoo a b
  have hopen : IsOpen (logStar '' I) := isOpen_logStar_mulIoo a b
  have hsm4 : IsMulSmoothOn x I 4 := hsmooth.of_le (by norm_num)
  constructor
  · intro hsl
    obtain ⟨c, hc⟩ := (isMulSlantHelix_iff_mulSlantRatio_const hab hsm4 hunit hκ).mp hsl
    have hΓ0 : ∀ s ∈ I, mulCladRatio x s = zeroStar := by
      intro s hs
      have hd0 := mulStarDeriv_eq_zeroStar_of_const_on_open hopen hs
        (mulDifferentiableAt_mulSlantRatio hopen hsmooth hunit hκ hs) hc
      apply logStar_injective
      rw [logStar_mulCladRatio, hd0, logStar_zeroStar, zero_div]
    exact ⟨(isMulCladHelix_iff_mulCladRatio_const hab hsmooth hunit hκ).mpr ⟨zeroStar, hΓ0⟩, hΓ0⟩
  · rintro ⟨_, hΓ0⟩
    have hd0 : ∀ s ∈ I, mulStarDeriv (mulSlantRatio x) s = zeroStar := by
      intro s hs
      have h1 := congrArg logStar (hΓ0 s hs)
      rw [logStar_mulCladRatio, logStar_zeroStar] at h1
      have hk0 : logStar (mulCurvature x s) ≠ 0 := fun h ↦ hκ s hs (logStar_eq_zero_iff.mp h)
      have hs1 : (1 + logStar (mulTorsionCurvatureRatio x s) ^ 2) ^ ((1 : ℝ) / 2) ≠ 0 := by
        positivity
      have hs2 : (1 + logStar (mulSlantRatio x s) ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
      apply logStar_injective
      rw [logStar_zeroStar]
      exact (div_eq_zero_iff.mp h1).resolve_right (mul_ne_zero (mul_ne_zero hk0 hs1) hs2)
    exact (isMulSlantHelix_iff_mulSlantRatio_const hab hsm4 hunit hκ).mpr
      (exists_const_of_mulStarDeriv_eq_zeroStar_Ioo hab
        (fun r hr ↦ mulDifferentiableAt_mulSlantRatio hopen hsmooth hunit hκ hr) hd0)

theorem IsMulSlantHelix.isMulCladHelix {x : RStar → EStar3} {a b : RStar}
    (hab : logStar a < logStar b) (hsmooth : IsMulSmoothOn x (mulIoo a b) 5)
    (hunit : IsUnitSpeedMulCurve x (mulIoo a b))
    (hκ : ∀ s ∈ mulIoo a b, mulCurvature x s ≠ zeroStar)
    (h : IsMulSlantHelix x (mulIoo a b)) :
    IsMulCladHelix x (mulIoo a b) :=
  ((isMulSlantHelix_iff_isMulCladHelix_and_mulCladRatio_eq_zeroStar
    hab hsmooth hunit hκ).mp h).1

/-- Conclusion 4.21 (Part 3): A regular multiplicative curve $\mathbf{x}$ with $\kappa \neq 0_*$
is a multiplicative clad helix if and only if it is a multiplicative g-clad helix with
$\psi \equiv 0_*$. -/
theorem isMulCladHelix_iff_isMulGCladHelix_and_mulGCladRatio_eq_zeroStar
    {x : RStar → EStar3} {a b : RStar}
    (hab : logStar a < logStar b) (hsmooth : IsMulSmoothOn x (mulIoo a b) 6)
    (hunit : IsUnitSpeedMulCurve x (mulIoo a b))
    (hκ : ∀ s ∈ mulIoo a b, mulCurvature x s ≠ zeroStar) :
    IsMulCladHelix x (mulIoo a b) ↔
      IsMulGCladHelix x (mulIoo a b) ∧ ∀ s ∈ mulIoo a b, mulGCladRatio x s = zeroStar := by
  set I := mulIoo a b
  have hopen : IsOpen (logStar '' I) := isOpen_logStar_mulIoo a b
  have hsm5 : IsMulSmoothOn x I 5 := hsmooth.of_le (by norm_num)
  constructor
  · intro hclad
    obtain ⟨c, hc⟩ := (isMulCladHelix_iff_mulCladRatio_const hab hsm5 hunit hκ).mp hclad
    have hψ0 : ∀ s ∈ I, mulGCladRatio x s = zeroStar := by
      intro s hs
      have hd0 := mulStarDeriv_eq_zeroStar_of_const_on_open hopen hs
        (mulDifferentiableAt_mulCladRatio hopen hsmooth hunit hκ hs) hc
      apply logStar_injective
      rw [logStar_mulGCladRatio, hd0, logStar_zeroStar, zero_div]
    exact ⟨(isMulGCladHelix_iff_mulGCladRatio_const hab hsmooth hunit hκ).mpr
      ⟨zeroStar, hψ0⟩, hψ0⟩
  · rintro ⟨_, hψ0⟩
    have hd0 : ∀ s ∈ I, mulStarDeriv (mulCladRatio x) s = zeroStar := by
      intro s hs
      have h1 := congrArg logStar (hψ0 s hs)
      rw [logStar_mulGCladRatio, logStar_zeroStar] at h1
      have hk0 : 0 < logStar (mulCurvature x s) ^ 2 + logStar (mulTorsion x s) ^ 2 := by
        have hk : logStar (mulCurvature x s) ≠ 0 := fun h ↦ hκ s hs (logStar_eq_zero_iff.mp h)
        positivity
      have hs1 : (logStar (mulCurvature x s) ^ 2 + logStar (mulTorsion x s) ^ 2) ^
          ((1 : ℝ) / 2) ≠ 0 := by positivity
      have hs2 : (1 + logStar (mulSlantRatio x s) ^ 2) ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
      have hs3 : (1 + logStar (mulCladRatio x s) ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
      apply logStar_injective
      rw [logStar_zeroStar]
      exact (div_eq_zero_iff.mp h1).resolve_right (mul_ne_zero (mul_ne_zero hs1 hs2) hs3)
    exact (isMulCladHelix_iff_mulCladRatio_const hab hsm5 hunit hκ).mpr
      (exists_const_of_mulStarDeriv_eq_zeroStar_Ioo hab
        (fun r hr ↦ mulDifferentiableAt_mulCladRatio hopen hsmooth hunit hκ hr) hd0)

theorem IsMulCladHelix.isMulGCladHelix {x : RStar → EStar3} {a b : RStar}
    (hab : logStar a < logStar b) (hsmooth : IsMulSmoothOn x (mulIoo a b) 6)
    (hunit : IsUnitSpeedMulCurve x (mulIoo a b))
    (hκ : ∀ s ∈ mulIoo a b, mulCurvature x s ≠ zeroStar)
    (h : IsMulCladHelix x (mulIoo a b)) :
    IsMulGCladHelix x (mulIoo a b) :=
  ((isMulCladHelix_iff_isMulGCladHelix_and_mulGCladRatio_eq_zeroStar
    hab hsmooth hunit hκ).mp h).1

theorem IsMulGeneralHelix.isMulCladHelix {x : RStar → EStar3} {a b : RStar}
    (hab : logStar a < logStar b) (hsmooth : IsMulSmoothOn x (mulIoo a b) 5)
    (hunit : IsUnitSpeedMulCurve x (mulIoo a b))
    (hκ : ∀ s ∈ mulIoo a b, mulCurvature x s ≠ zeroStar)
    (h : IsMulGeneralHelix x (mulIoo a b)) :
    IsMulCladHelix x (mulIoo a b) :=
  (h.isMulSlantHelix hab (hsmooth.of_le (by norm_num)) hunit hκ).isMulCladHelix
    hab hsmooth hunit hκ

theorem IsMulGeneralHelix.isMulGCladHelix {x : RStar → EStar3} {a b : RStar}
    (hab : logStar a < logStar b) (hsmooth : IsMulSmoothOn x (mulIoo a b) 6)
    (hunit : IsUnitSpeedMulCurve x (mulIoo a b))
    (hκ : ∀ s ∈ mulIoo a b, mulCurvature x s ≠ zeroStar)
    (h : IsMulGeneralHelix x (mulIoo a b)) :
    IsMulGCladHelix x (mulIoo a b) :=
  (h.isMulCladHelix hab (hsmooth.of_le (by norm_num)) hunit hκ).isMulGCladHelix
    hab hsmooth hunit hκ

end Hierarchy

end Papers.arxiv_2403_11282
