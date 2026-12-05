module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nasonov, Gaiane Panina, Dirk Siersma,
   "Concurrent normals problem for convex polytopes and Euclidean distance degree",
   arXiv:2406.01773, https://arxiv.org/abs/2406.01773. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01773.ParallelBodyCriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.Morse.Index

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2406_01773.ActiveRegionsAndBifurcations
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Local $C^\infty$ Quadratic Formula, Nondegeneracy, and Morse Index on $\partial P_\varepsilon$

Formalization of Proposition L265–272 (2) from Section 2 (`\label{SectionMorseTheor}`, lines
269–277) of Nasonov–Panina–Siersma, *Concurrent normals problem for convex polytopes and Euclidean
distance degree* (`arXiv:2406.01773v1`), under standard Lean axioms:

- **Local orthogonal face projection**: near $w_0 = y + r(\theta_0)\theta_0$ for a generic
  interior point $y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$ and critical direction
  $\theta_0$, the nearest-point projection `Metric.nearestPointProj P` agrees with the orthogonal
  projection `faceOrthProj F` onto the affine hull of the minimal face $F$ containing $z_0$
  (`eventuallyEq_nearestPointProj_faceOrthProj`).
- **Explicit local quadratic root and $C^\infty$ regularity**: `radialLocalQuad`, local quadratic
  identities `radialBoundary_quadratic_eq_eventually` and `sqdHomog_quadratic_eq_eventually`, and
  $C^\infty$ regularity `contDiffAt_infty_sqdHomog_of_isGeneric` and
  `contMDiffAt_sqdRadial_of_isGeneric`.
- **Hessian, Morse nondegeneracy, and exact Morse index**: smooth local sphere parametrization
  `sphereLocalParam`, explicit Hessian quadratic form
  `hessianQuadraticForm_sqdHomog_comp_sphereLocalParam`, nondegeneracy
  `isManifoldNondegenerateCriticalPoint_sqdRadial`, exact Morse index
  `manifoldMorseIndex_sqdRadial_eq` equal to `morseIndexOfFace (m + 1) F` ($n - 1 - \dim F$),
  and critical-count matching `criticalCountOfIndex_eq_ncard_criticalPoints_manifoldMorseIndex`
  and `criticalCount_sqdRadial_eq_criticalCountOfIndex`.

## Main declarations

- `Papers.arxiv_2406_01773.eventuallyEq_nearestPointProj_faceOrthProj`
- `Papers.arxiv_2406_01773.radialLocalQuad`,
  `Papers.arxiv_2406_01773.radialBoundary_quadratic_eq_eventually`,
  `Papers.arxiv_2406_01773.sqdHomog_quadratic_eq_eventually`,
  `Papers.arxiv_2406_01773.contDiffAt_infty_sqdHomog_of_isGeneric`,
  `Papers.arxiv_2406_01773.contMDiffAt_sqdRadial_of_isGeneric`
- `Papers.arxiv_2406_01773.sphereLocalParam`,
  `Papers.arxiv_2406_01773.hessianQuadraticForm_sqdHomog_comp_sphereLocalParam`,
  `Papers.arxiv_2406_01773.isManifoldNondegenerateCriticalPoint_sqdRadial`,
  `Papers.arxiv_2406_01773.manifoldMorseIndex_sqdRadial_eq_sub`,
  `Papers.arxiv_2406_01773.manifoldMorseIndex_sqdRadial_eq`
- `Papers.arxiv_2406_01773.criticalCountOfIndex_eq_ncard_criticalPoints_manifoldMorseIndex`,
  `Papers.arxiv_2406_01773.criticalCount_sqdRadial_eq_criticalCountOfIndex`

## Source correspondence

Read against `ConcNormals.tex` (`arXiv:2406.01773v1`), Section 2:
- Lines 269–277: Proposition L265–272 (2) (`eventuallyEq_nearestPointProj_faceOrthProj`,
  `radialBoundary_quadratic_eq_eventually`, `contMDiffAt_sqdRadial_of_isGeneric`,
  `isManifoldNondegenerateCriticalPoint_sqdRadial`, `manifoldMorseIndex_sqdRadial_eq`,
  `criticalCountOfIndex_eq_ncard_criticalPoints_manifoldMorseIndex`).

## Formalization Notes

None.
-/

public section

open Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace ContDiff Manifold Topology

namespace Papers.arxiv_2406_01773

section LocalFaceAndQuadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma intrinsicInterior_neg (S : Set E) :
    intrinsicInterior ℝ (-S) = -intrinsicInterior ℝ S := by
  let φ : E ≃ᴬ[ℝ] E := (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv.toContinuousAffineEquiv
  have himg (T : Set E) : φ '' T = -T := by ext x; simp [φ]
  rw [← himg S, ContinuousAffineEquiv.intrinsicInterior_image, himg]

private lemma mem_affineSpan_normalCone_iff {P F : Set E} (hP : Convex.IsPolytope P)
    (hF : Convex.IsFace P F) (hFne : F.Nonempty) (u : E) :
    u ∈ affineSpan ℝ (Convex.normalCone P F) ↔ u ∈ (vectorSpan ℝ F)ᗮ := by
  have h0 : (0 : E) ∈ Convex.normalCone P F := Convex.zero_mem_normalCone hF.subset
  have hvspan := hP.vectorSpan_normalCone_eq_orthogonal_vectorSpan hF hFne
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · have := AffineSubspace.vsub_mem_direction hu (subset_affineSpan ℝ _ h0)
    rwa [direction_affineSpan, hvspan, vsub_eq_sub, sub_zero] at this
  · have hu' : u - 0 ∈ (affineSpan ℝ (Convex.normalCone P F)).direction := by
      rw [direction_affineSpan, hvspan, sub_zero]; exact hu
    simpa using AffineSubspace.vadd_mem_of_mem_direction hu' (subset_affineSpan ℝ _ h0)

private lemma generic_critical_face_data {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    {P : Set E} (hP : Convex.IsPolytope P) {y : E} (hy : y ∈ interior P \ bifurcationSet P)
    {ε : ℝ} (hε : 0 < ε) {θ₀ : Metric.sphere (0 : E) 1}
    (hθ₀ : θ₀ ∈ TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε)) :
    let r₀ := radialBoundary P y ε θ₀
    let w₀ := y + r₀ • (θ₀ : E)
    let z₀ := Metric.nearestPointProj P w₀
    let F := Convex.minimalFace P z₀
    z₀ ∈ P ∧ F ∈ properFaces P ∧ z₀ ∈ intrinsicInterior ℝ F ∧ 0 < r₀ - ε ∧
      z₀ - y = (r₀ - ε) • (θ₀ : E) ∧ w₀ - z₀ = ε • (θ₀ : E) ∧
      w₀ - z₀ ∈ intrinsicInterior ℝ (Convex.normalCone P F) ∧
      (θ₀ : E) ∈ (vectorSpan ℝ F)ᗮ ∧ faceOrthProj F w₀ = z₀ := by
  intro r₀ w₀ z₀ F
  have hyP : y ∈ P := interior_subset hy.1
  have hP_ne : P.Nonempty := ⟨y, hyP⟩
  have hP_comp : IsComplete P := hP.isCompact.isComplete
  have hz₀_nb : z₀ ∈ normalBases P y := by
    have hmem := ((normalBasesCriticalPointsEquiv hP.isCompact hP.convex hy.1 hε).symm
      ⟨θ₀, hθ₀⟩).2
    rwa [normalBasesCriticalPointsEquiv_symm_apply] at hmem
  have hz₀P : z₀ ∈ P :=
    nearestPointProj_mem_of_isComplete_convex hP_ne hP_comp hP.convex w₀
  have hwz : w₀ - z₀ = ε • (θ₀ : E) :=
    (mem_criticalPoints_sqdRadial_iff hP.isCompact hP.convex hyP hε θ₀).mp hθ₀
  have hzy : z₀ - y = (r₀ - ε) • (θ₀ : E) := by
    calc z₀ - y = (w₀ - y) - (w₀ - z₀) := by abel
      _ = r₀ • (θ₀ : E) - ε • (θ₀ : E) := by rw [hwz]; simp [w₀]
      _ = (r₀ - ε) • (θ₀ : E) := (sub_smul r₀ ε (θ₀ : E)).symm
  have hrm_pos : 0 < r₀ - ε := by
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy.1
    have hy_mem : y + (ρ / 2) • (θ₀ : E) ∈ P := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hρ).le, norm_eq_of_mem_sphere θ₀, mul_one]
      linarith
    have hvar :=
      inner_sub_nearestPointProj_le_zero_of_isComplete hP_ne hP_comp hP.convex w₀ hy_mem
    have hsub : (y + (ρ / 2) • (θ₀ : E)) - z₀ = (ρ / 2 - (r₀ - ε)) • (θ₀ : E) := by
      calc (y + (ρ / 2) • (θ₀ : E)) - z₀ = (ρ / 2) • (θ₀ : E) - (z₀ - y) := by abel
        _ = (ρ / 2 - (r₀ - ε)) • (θ₀ : E) := by rw [hzy]; module
    change ⟪w₀ - z₀, (y + (ρ / 2) • (θ₀ : E)) - z₀⟫ ≤ 0 at hvar
    rw [hwz, hsub, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere θ₀, one_pow, mul_one] at hvar
    nlinarith
  have hF_prop : F ∈ properFaces P := mapsTo_minimalFace_normalBases hP hy.1 hz₀_nb
  obtain ⟨hF_face, hF_ne, hF_neP⟩ := mem_properFaces_iff.mp hF_prop
  have hz₀_ri : z₀ ∈ intrinsicInterior ℝ F := Convex.mem_intrinsicInterior_minimalFace hP hz₀P
  have hcone : y - z₀ ∈ innerNormalCone P F :=
    (isNormalBase_iff_mem_innerNormalCone_of_mem_intrinsicInterior hF_face hF_neP hy.1
      hz₀_ri).mp (mem_normalBases_iff.mp hz₀_nb)
  have hy_hull : y ∈ activeRegionHull P F :=
    mem_activeRegionHull_iff.mpr ⟨y - z₀, hcone, z₀, intrinsicInterior_subset hz₀_ri,
      sub_add_cancel y z₀⟩
  have hy_not_fr : y ∉ frontier (activeRegionHull P F) := fun hfr ↦
    hy.2 (mem_bifurcationSet_iff.mpr
      ⟨F, hF_prop, (frontier_activeRegion_inter_interior hP hF_prop hy.1).2.mpr hfr⟩)
  have hy_int_hull : y ∈ interior (activeRegionHull P F) := by
    by_contra hni; exact hy_not_fr ⟨subset_closure hy_hull, hni⟩
  rw [interior_activeRegionHull hP hF_prop] at hy_int_hull
  obtain ⟨u', hu', z', hz', huz'⟩ := hy_int_hull
  have hyz' : y - z' = u' := by rw [← huz', add_sub_cancel_right]
  have hz_eq := eq_faceOrthProj_of_mem_innerNormalCone (intrinsicInterior_subset hz₀_ri) hcone
  have hz'_eq := eq_faceOrthProj_of_mem_innerNormalCone (intrinsicInterior_subset hz')
    (hyz' ▸ intrinsicInterior_subset hu')
  have hzz' : z₀ = z' := hz_eq.trans hz'_eq.symm
  have hyz_ri : y - z₀ ∈ intrinsicInterior ℝ (innerNormalCone P F) := by rwa [hzz', hyz']
  rw [innerNormalCone_def, intrinsicInterior_neg, Set.mem_neg, neg_sub] at hyz_ri
  have hsupp : F = Convex.supportFaceSet P (z₀ - y) :=
    (hP.mem_intrinsicInterior_normalCone_iff hF_face hF_ne).mp hyz_ri
  have hwz_eq : w₀ - z₀ = (ε / (r₀ - ε)) • (z₀ - y) := by
    rw [hwz, hzy, smul_smul, div_mul_cancel₀ _ hrm_pos.ne']
  have hwz_ri : w₀ - z₀ ∈ intrinsicInterior ℝ (Convex.normalCone P F) := by
    rw [hP.mem_intrinsicInterior_normalCone_iff hF_face hF_ne, hwz_eq,
      Convex.supportFaceSet_smul_dir_of_pos P (z₀ - y) (div_pos hε hrm_pos)]
    exact hsupp
  have hθ_orth : (θ₀ : E) ∈ (vectorSpan ℝ F)ᗮ := by
    have hmem : ε • (θ₀ : E) ∈ (vectorSpan ℝ F)ᗮ :=
      hwz ▸ Convex.normalCone_subset_orthogonal_vectorSpan P F (intrinsicInterior_subset hwz_ri)
    simpa [inv_smul_smul₀ hε.ne'] using (vectorSpan ℝ F)ᗮ.smul_mem ε⁻¹ hmem
  have hproj : faceOrthProj F w₀ = z₀ := by
    refine faceOrthProj_eq_of_mem_affineSpan_of_orthogonal hF_ne
      (subset_affineSpan ℝ F (intrinsicInterior_subset hz₀_ri)) ?_
    exact Convex.normalCone_subset_orthogonal_vectorSpan P F (intrinsicInterior_subset hwz_ri)
  exact ⟨hz₀P, hF_prop, hz₀_ri, hrm_pos, hzy, hwz, hwz_ri, hθ_orth, hproj⟩

/-- **Local projection constancy**: near $w_0 = y + r(\theta_0)\theta_0$ at a critical
direction $\theta_0$ for a generic interior point
$y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$, the nearest-point projection onto $P$ coincides
with the orthogonal affine projection `faceOrthProj` onto the affine span of the minimal face $F$
containing $z_0 = \pi_P(w_0)$. -/
theorem eventuallyEq_nearestPointProj_faceOrthProj {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    {P : Set E} (hP : Convex.IsPolytope P) {y : E} (hy : y ∈ interior P \ bifurcationSet P)
    {ε : ℝ} (hε : 0 < ε) {θ₀ : Metric.sphere (0 : E) 1}
    (hθ₀ : θ₀ ∈ TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε)) :
    let w₀ := y + radialBoundary P y ε θ₀ • (θ₀ : E)
    let F := Convex.minimalFace P (Metric.nearestPointProj P w₀)
    Metric.nearestPointProj P =ᶠ[𝓝 w₀] faceOrthProj F := by
  intro w₀ F
  obtain ⟨_, hF_prop, hz₀_ri, _, _, _, hwz_ri, _, hproj⟩ :=
    generic_critical_face_data hP hy hε hθ₀
  obtain ⟨hF_face, hF_ne, -⟩ := mem_properFaces_iff.mp hF_prop
  set z₀ := Metric.nearestPointProj P w₀
  have hcont_pF : Continuous (faceOrthProj F) := by
    have heq : faceOrthProj F = fun x ↦ z₀ + (vectorSpan ℝ F).starProjection (x - z₀) :=
      funext (faceOrthProj_eq_add_starProjection hF_ne
        (subset_affineSpan ℝ F (intrinsicInterior_subset hz₀_ri)))
    rw [heq]
    exact continuous_const.add
      ((vectorSpan ℝ F).starProjection.continuous.comp (continuous_id.sub continuous_const))
  have hcont_sub : Continuous (fun w : E ↦ w - faceOrthProj F w) := continuous_id.sub hcont_pF
  have hz₀_ev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hz₀_ri).2
  have hwz_ev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hwz_ri).2
  have hev_F : ∀ᶠ w in 𝓝 w₀, faceOrthProj F w ∈ affineSpan ℝ F → faceOrthProj F w ∈ F :=
    hcont_pF.continuousAt.eventually <|
      (congrArg (fun p : E ↦ ∀ᶠ x in 𝓝 p, x ∈ affineSpan ℝ F → x ∈ F) hproj).mpr hz₀_ev
  have hsub_eq : w₀ - faceOrthProj F w₀ = w₀ - z₀ := by rw [hproj]
  have hev_N : ∀ᶠ w in 𝓝 w₀,
      w - faceOrthProj F w ∈ affineSpan ℝ (Convex.normalCone P F) →
        w - faceOrthProj F w ∈ Convex.normalCone P F :=
    hcont_sub.continuousAt.eventually <|
      (congrArg (fun p : E ↦
        ∀ᶠ u in 𝓝 p, u ∈ affineSpan ℝ (Convex.normalCone P F) → u ∈ Convex.normalCone P F)
        hsub_eq).mpr hwz_ev
  have hP_ne : P.Nonempty := ⟨y, interior_subset hy.1⟩
  filter_upwards [hev_F, hev_N] with w hwF hwN
  have hpF_mem : faceOrthProj F w ∈ F := hwF (faceOrthProj_mem_affineSpan hF_ne w)
  have hsub_mem : w - faceOrthProj F w ∈ Convex.normalCone P F :=
    hwN ((mem_affineSpan_normalCone_iff hP hF_face hF_ne _).mpr
      (sub_faceOrthProj_mem_orthogonal_vectorSpan hF_ne w))
  rw [nearestPointProj_eq_iff_of_isComplete hP_ne hP.isCompact.isComplete hP.convex]
  refine ⟨hF_face.subset hpF_mem, fun p hpP ↦ ?_⟩
  have hle := (Convex.mem_normalCone_iff_forall hF_face.subset).mp hsub_mem
    (faceOrthProj F w) hpF_mem p hpP
  rw [real_inner_comm _ (w - faceOrthProj F w), inner_sub_left]
  linarith

/-- Explicit positive root of the quadratic equation governing `radialAmbient` near a critical
direction $\theta_0$ for a generic interior point:
$$r_{\mathrm{loc}}(w) = \frac{(r_0 - \varepsilon)\langle w, \theta_0\rangle +
\sqrt{(r_0 - \varepsilon)^2 \langle w, \theta_0\rangle^2 -
\|w - \pi_L w\|^2((r_0 - \varepsilon)^2 - \varepsilon^2)}}{\|w - \pi_L w\|^2}.$$ -/
noncomputable def radialLocalQuad (L : Submodule ℝ E) (θ₀ : Metric.sphere (0 : E) 1)
    (r₀ ε : ℝ) (w : E) : ℝ :=
  ((r₀ - ε) * ⟪w, (θ₀ : E)⟫ +
    Real.sqrt ((r₀ - ε) ^ 2 * ⟪w, (θ₀ : E)⟫ ^ 2 -
      ‖w - L.starProjection w‖ ^ 2 * ((r₀ - ε) ^ 2 - ε ^ 2))) /
    ‖w - L.starProjection w‖ ^ 2

/-- Definitional unfolding of `radialLocalQuad`. -/
theorem radialLocalQuad_def (L : Submodule ℝ E) (θ₀ : Metric.sphere (0 : E) 1)
    (r₀ ε : ℝ) (w : E) :
    radialLocalQuad L θ₀ r₀ ε w =
      ((r₀ - ε) * ⟪w, (θ₀ : E)⟫ +
        Real.sqrt ((r₀ - ε) ^ 2 * ⟪w, (θ₀ : E)⟫ ^ 2 -
          ‖w - L.starProjection w‖ ^ 2 * ((r₀ - ε) ^ 2 - ε ^ 2))) /
        ‖w - L.starProjection w‖ ^ 2 := by rfl

private lemma radialLocalQuad_contDiffAt_of_pos {L : Submodule ℝ E}
    (θ₀ : Metric.sphere (0 : E) 1) {r₀ ε : ℝ} (hε : 0 < ε) (hθ : (θ₀ : E) ∈ Lᗮ) :
    ∀ᶠ w in 𝓝 (θ₀ : E), ContDiffAt ℝ ∞ (radialLocalQuad L θ₀ r₀ ε) w := by
  let denom : E → ℝ := fun w ↦ ‖w - L.starProjection w‖ ^ 2
  let disc : E → ℝ := fun w ↦
    (r₀ - ε) ^ 2 * ⟪w, (θ₀ : E)⟫ ^ 2 - denom w * ((r₀ - ε) ^ 2 - ε ^ 2)
  have hproj_eq : L.starProjection (θ₀ : E) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff L).mpr hθ
  have hdenom_θ : denom (θ₀ : E) = 1 := by
    simp [denom, hproj_eq, norm_eq_of_mem_sphere θ₀]
  have hdisc_θ : disc (θ₀ : E) = ε ^ 2 := by
    simp [disc, hdenom_θ, norm_eq_of_mem_sphere θ₀]
  have hcd_proj : ContDiff ℝ ∞ (fun w : E ↦ w - L.starProjection w) :=
    (ContinuousLinearMap.id ℝ E - L.starProjection).contDiff
  have hcd_denom : ContDiff ℝ ∞ denom := (contDiff_norm_sq ℝ).comp hcd_proj
  have hcd_inner : ContDiff ℝ ∞ (fun w : E ↦ ⟪w, (θ₀ : E)⟫) :=
    contDiff_id.inner ℝ contDiff_const
  have hcd_disc : ContDiff ℝ ∞ disc :=
    (contDiff_const.mul (hcd_inner.pow 2)).sub (hcd_denom.mul contDiff_const)
  have hev_denom : ∀ᶠ w in 𝓝 (θ₀ : E), denom w ≠ 0 :=
    (hcd_denom.continuous.continuousAt.eventually_ne (by rw [hdenom_θ]; exact one_ne_zero))
  have hev_disc : ∀ᶠ w in 𝓝 (θ₀ : E), disc w ≠ 0 :=
    (hcd_disc.continuous.continuousAt.eventually_ne
      (by rw [hdisc_θ]; exact (sq_pos_of_pos hε).ne'))
  filter_upwards [hev_denom, hev_disc] with w hw_den hw_disc
  have hnum : ContDiffAt ℝ ∞
      (fun u ↦ (r₀ - ε) * ⟪u, (θ₀ : E)⟫ + Real.sqrt (disc u)) w :=
    (contDiffAt_const.mul hcd_inner.contDiffAt).add (hcd_disc.contDiffAt.sqrt hw_disc)
  exact hnum.div hcd_denom.contDiffAt hw_den

/-- **Local quadratic formula for `radialAmbient`**: near a critical direction $\theta_0$ for a
generic interior point $y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$, `radialAmbient P y ε`
agrees with the explicit quadratic root `radialLocalQuad`. -/
theorem radialBoundary_quadratic_eq_eventually {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    {P : Set E} (hP : Convex.IsPolytope P) {y : E} (hy : y ∈ interior P \ bifurcationSet P)
    {ε : ℝ} (hε : 0 < ε) {θ₀ : Metric.sphere (0 : E) 1}
    (hθ₀ : θ₀ ∈ TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε)) :
    let r₀ := radialBoundary P y ε θ₀
    let z₀ := Metric.nearestPointProj P (y + r₀ • (θ₀ : E))
    let L := vectorSpan ℝ (Convex.minimalFace P z₀)
    radialAmbient P y ε =ᶠ[𝓝 (θ₀ : E)] radialLocalQuad L θ₀ r₀ ε := by
  intro r₀ z₀ L
  obtain ⟨_, hF_prop, hz₀_ri, _, hzy, _, _, hθ_orth, _⟩ :=
    generic_critical_face_data hP hy hε hθ₀
  obtain ⟨_, hF_ne, -⟩ := mem_properFaces_iff.mp hF_prop
  set F := Convex.minimalFace P z₀
  have hθ_ne : (θ₀ : E) ≠ 0 := ne_zero_of_mem_unit_sphere θ₀
  have hyP : y ∈ P := interior_subset hy.1
  have hP_ne : P.Nonempty := ⟨y, hyP⟩
  have hP_comp : IsComplete P := hP.isCompact.isComplete
  have hcont_r : ContinuousAt (radialAmbient P y ε) (θ₀ : E) :=
    continuousAt_radialAmbient hP.isCompact hP.convex hyP hε hθ_ne
  have hcont_ray : ContinuousAt (fun u : E ↦ y + radialAmbient P y ε u • u) (θ₀ : E) :=
    continuousAt_const.add (hcont_r.smul continuousAt_id)
  have hray0 : y + radialBoundary P y ε θ₀ • (θ₀ : E) =
      (fun u : E ↦ y + radialAmbient P y ε u • u) (θ₀ : E) := by
    simp [radialAmbient_coe_sphere]
  have hev_proj : ∀ᶠ u in 𝓝 (θ₀ : E),
      Metric.nearestPointProj P (y + radialAmbient P y ε u • u) =
        faceOrthProj F (y + radialAmbient P y ε u • u) :=
    hcont_ray.eventually ((congrArg (fun p : E ↦
      Metric.nearestPointProj P =ᶠ[𝓝 p] faceOrthProj F) hray0).mp
      (eventuallyEq_nearestPointProj_faceOrthProj hP hy hε hθ₀))
  have hev_ne : ∀ᶠ u in 𝓝 (θ₀ : E), u ≠ 0 := isOpen_ne.mem_nhds hθ_ne
  let a : E → ℝ := fun u ↦ ‖u - L.starProjection u‖ ^ 2
  let b : E → ℝ := fun u ↦ ⟪u, (θ₀ : E)⟫
  have hpθ : L.starProjection (θ₀ : E) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff L).mpr hθ_orth
  have ha_cont : Continuous a :=
    (continuous_norm.comp (continuous_id.sub L.starProjection.continuous)).pow 2
  have hb_cont : Continuous b := continuous_id.inner continuous_const
  have ha_θ : a (θ₀ : E) = 1 := by simp [a, hpθ, norm_eq_of_mem_sphere θ₀]
  have hb_θ : b (θ₀ : E) = 1 := by
    simp [b, norm_eq_of_mem_sphere θ₀]
  have hsign_cont :
      ContinuousAt (fun u ↦ a u * radialAmbient P y ε u - (r₀ - ε) * b u) (θ₀ : E) :=
    (ha_cont.continuousAt.mul hcont_r).sub (continuousAt_const.mul hb_cont.continuousAt)
  have hsign_θ : a (θ₀ : E) * radialAmbient P y ε (θ₀ : E) - (r₀ - ε) * b (θ₀ : E) = ε := by
    rw [ha_θ, hb_θ, radialAmbient_coe_sphere]; ring
  have hev_pos_a : ∀ᶠ u in 𝓝 (θ₀ : E), 0 < a u :=
    (continuousAt_const (y := (0 : ℝ))).eventually_lt ha_cont.continuousAt
      (by rw [ha_θ]; exact zero_lt_one)
  have hev_sign : ∀ᶠ u in 𝓝 (θ₀ : E),
      0 < a u * radialAmbient P y ε u - (r₀ - ε) * b u :=
    (continuousAt_const (y := (0 : ℝ))).eventually_lt hsign_cont (by rw [hsign_θ]; exact hε)
  have hp_yz : L.starProjection (y - z₀) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    have hyz_neg : y - z₀ = -(r₀ - ε) • (θ₀ : E) := by
      rw [← neg_sub z₀ y, hzy, neg_smul]
    rw [hyz_neg]
    exact Lᗮ.smul_mem _ hθ_orth
  filter_upwards [hev_proj, hev_ne, hev_pos_a, hev_sign] with u hu_proj hu_ne hu_a hu_sign
  set r := radialAmbient P y ε u
  have hnorm_ε : ‖(y + r • u) - faceOrthProj F (y + r • u)‖ = ε := by
    rw [← hu_proj]
    exact (mem_frontier_parallelBody_iff_of_isComplete hP_ne hP_comp hP.convex hε).mp
      (add_radialAmbient_smul_mem_frontier hP.isCompact hP.convex hyP hε hu_ne)
  have hdiff : (y + r • u) - faceOrthProj F (y + r • u) =
      r • (u - L.starProjection u) - (r₀ - ε) • (θ₀ : E) := by
    rw [faceOrthProj_eq_add_starProjection hF_ne
      (subset_affineSpan ℝ F (intrinsicInterior_subset hz₀_ri))]
    have hlin : L.starProjection (y + r • u - z₀) = r • L.starProjection u := by
      rw [show y + r • u - z₀ = (y - z₀) + r • u by abel, map_add, map_smul, hp_yz, zero_add]
    rw [hlin]
    have hyz_neg : y - z₀ = -(r₀ - ε) • (θ₀ : E) := by
      rw [← neg_sub z₀ y, hzy, neg_smul]
    calc (y + r • u) - (z₀ + r • L.starProjection u)
        = (y - z₀) + r • (u - L.starProjection u) := by rw [smul_sub]; abel
      _ = r • (u - L.starProjection u) - (r₀ - ε) • (θ₀ : E) := by
          rw [hyz_neg, neg_smul]; abel
  have hinner_orth : ⟪L.starProjection u, (θ₀ : E)⟫ = 0 :=
    (Submodule.mem_orthogonal L (θ₀ : E)).mp hθ_orth _ (L.starProjection_apply_mem u)
  have hinner_u : ⟪u - L.starProjection u, (θ₀ : E)⟫ = b u := by
    rw [inner_sub_left, hinner_orth, sub_zero]
  have hquad_eq : a u * r ^ 2 - 2 * (r₀ - ε) * b u * r + ((r₀ - ε) ^ 2 - ε ^ 2) = 0 := by
    have hsq : ‖r • (u - L.starProjection u) - (r₀ - ε) • (θ₀ : E)‖ ^ 2 = ε ^ 2 := by
      rw [← hdiff, hnorm_ε]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, norm_eq_of_mem_sphere θ₀, one_pow, mul_one,
      real_inner_smul_left, real_inner_smul_right, hinner_u] at hsq
    change r ^ 2 * a u - 2 * (r * ((r₀ - ε) * b u)) + (r₀ - ε) ^ 2 = ε ^ 2 at hsq
    linarith
  have hcomp_sq : (a u * r - (r₀ - ε) * b u) ^ 2 =
      (r₀ - ε) ^ 2 * b u ^ 2 - a u * ((r₀ - ε) ^ 2 - ε ^ 2) := by
    have : (a u * r - (r₀ - ε) * b u) ^ 2 -
        ((r₀ - ε) ^ 2 * b u ^ 2 - a u * ((r₀ - ε) ^ 2 - ε ^ 2)) =
        a u * (a u * r ^ 2 - 2 * (r₀ - ε) * b u * r + ((r₀ - ε) ^ 2 - ε ^ 2)) := by ring
    rw [hquad_eq, mul_zero] at this
    linarith
  have hsqrt : a u * r - (r₀ - ε) * b u =
      Real.sqrt ((r₀ - ε) ^ 2 * b u ^ 2 - a u * ((r₀ - ε) ^ 2 - ε ^ 2)) := by
    rw [← hcomp_sq, Real.sqrt_sq hu_sign.le]
  rw [radialLocalQuad_def]
  change r = ((r₀ - ε) * b u +
    Real.sqrt ((r₀ - ε) ^ 2 * b u ^ 2 - a u * ((r₀ - ε) ^ 2 - ε ^ 2))) / a u
  rw [← hsqrt]
  field_simp [hu_a.ne']
  ring

omit [FiniteDimensional ℝ E] in
private lemma sqdHomog_eq_of_ne_zero {P : Set E} (hP_cpt : IsCompact P) (hP_conv : Convex ℝ P)
    {y : E} (hy : y ∈ P) {ε : ℝ} (hε : 0 < ε) {w : E} (hw : w ≠ 0) :
    sqdHomog P y ε w = (radialAmbient P y ε w) ^ 2 * ⟪w, w⟫ := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let θ : Metric.sphere (0 : E) 1 := ⟨‖w‖⁻¹ • w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
      inv_mul_cancel₀ hw_pos.ne']⟩
  have hw_eq : w = ‖w‖ • (θ : E) := by
    simp [θ, smul_smul, mul_inv_cancel₀ hw_pos.ne']
  have h1 : sqdHomog P y ε w = sqdHomog P y ε (θ : E) := by
    conv_lhs => rw [hw_eq]
    exact sqdHomog_smul_pos hP_cpt hP_conv hy hε (ne_zero_of_mem_unit_sphere θ) hw_pos
  have h2 : radialAmbient P y ε (θ : E) = ‖w‖ * radialAmbient P y ε w := by
    have h := radialAmbient_smul_pos hP_cpt hP_conv hy hε hw (inv_pos.mpr hw_pos)
    simpa [θ, inv_inv] using h
  rw [h1, sqdHomog_coe_sphere, sqdRadial_def, ← radialAmbient_coe_sphere, h2, mul_pow,
    real_inner_self_eq_norm_sq, mul_comm (‖w‖ ^ 2)]

/-- Local quadratic formula for the homogeneous extension `sqdHomog P y ε` near a critical
direction $\theta_0$ for a generic interior point. -/
theorem sqdHomog_quadratic_eq_eventually {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    {P : Set E} (hP : Convex.IsPolytope P) {y : E} (hy : y ∈ interior P \ bifurcationSet P)
    {ε : ℝ} (hε : 0 < ε) {θ₀ : Metric.sphere (0 : E) 1}
    (hθ₀ : θ₀ ∈ TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε)) :
    let r₀ := radialBoundary P y ε θ₀
    let z₀ := Metric.nearestPointProj P (y + r₀ • (θ₀ : E))
    let L := vectorSpan ℝ (Convex.minimalFace P z₀)
    sqdHomog P y ε =ᶠ[𝓝 (θ₀ : E)] fun w ↦ (radialLocalQuad L θ₀ r₀ ε w) ^ 2 * ⟪w, w⟫ := by
  have hev_ne : ∀ᶠ w in 𝓝 (θ₀ : E), w ≠ 0 :=
    isOpen_ne.mem_nhds (ne_zero_of_mem_unit_sphere θ₀)
  filter_upwards [hev_ne, radialBoundary_quadratic_eq_eventually hP hy hε hθ₀] with w hw_ne hw_rad
  rw [sqdHomog_eq_of_ne_zero hP.isCompact hP.convex (interior_subset hy.1) hε hw_ne, hw_rad]

/-- For a generic interior point $y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$,
`sqdHomog P y ε` is $C^\infty$ on a neighborhood of each critical point $\theta_0$. -/
theorem eventually_contDiffAt_infty_sqdHomog_of_isGeneric {m : ℕ}
    [Fact (Module.finrank ℝ E = m + 1)] {P : Set E} (hP : Convex.IsPolytope P) {y : E}
    (hy : y ∈ interior P \ bifurcationSet P) {ε : ℝ} (hε : 0 < ε)
    {θ₀ : Metric.sphere (0 : E) 1}
    (hθ₀ : θ₀ ∈ TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε)) :
    ∀ᶠ w in 𝓝 (θ₀ : E), ContDiffAt ℝ ∞ (sqdHomog P y ε) w := by
  obtain ⟨_, _, _, _, _, _, _, hθ_orth, _⟩ := generic_critical_face_data hP hy hε hθ₀
  have hev := sqdHomog_quadratic_eq_eventually hP hy hε hθ₀
  have hcd := radialLocalQuad_contDiffAt_of_pos θ₀ hε hθ_orth
    (r₀ := radialBoundary P y ε θ₀)
  filter_upwards [hev.eventuallyEq_nhds, hcd] with w hweq hwcd
  have hprod : ContDiffAt ℝ ∞
      (fun u ↦ (radialLocalQuad _ θ₀ (radialBoundary P y ε θ₀) ε u) ^ 2 * ⟪u, u⟫) w :=
    (hwcd.pow 2).mul (contDiff_id.inner ℝ contDiff_id).contDiffAt
  exact hprod.congr_of_eventuallyEq hweq

/-- **Ambient $C^\infty$ regularity**: `sqdHomog P y ε` is $C^\infty$ at each critical point
$\theta_0$ for a generic interior point $y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$. -/
theorem contDiffAt_infty_sqdHomog_of_isGeneric {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    {P : Set E} (hP : Convex.IsPolytope P) {y : E} (hy : y ∈ interior P \ bifurcationSet P)
    {ε : ℝ} (hε : 0 < ε) {θ₀ : Metric.sphere (0 : E) 1}
    (hθ₀ : θ₀ ∈ TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε)) :
    ContDiffAt ℝ ∞ (sqdHomog P y ε) (θ₀ : E) :=
  (eventually_contDiffAt_infty_sqdHomog_of_isGeneric hP hy hε hθ₀).self_of_nhds

/-- For a generic interior point $y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$,
`sqdRadial P y ε` is $C^\infty$ on a neighborhood of each critical point $\theta_0 \in S^m$. -/
theorem eventually_contMDiffAt_sqdRadial_of_isGeneric {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    {P : Set E} (hP : Convex.IsPolytope P) {y : E} (hy : y ∈ interior P \ bifurcationSet P)
    {ε : ℝ} (hε : 0 < ε) {θ₀ : Metric.sphere (0 : E) 1}
    (hθ₀ : θ₀ ∈ TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε)) :
    ∀ᶠ θ in 𝓝 θ₀, ContMDiffAt (𝓡 m) 𝓘(ℝ) ∞ (sqdRadial P y ε) θ := by
  have hsqd_eq : sqdRadial P y ε = sqdHomog P y ε ∘ ((↑) : Metric.sphere (0 : E) 1 → E) :=
    funext fun u ↦ (sqdHomog_coe_sphere P y ε u).symm
  rw [hsqd_eq]
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (eventually_contDiffAt_infty_sqdHomog_of_isGeneric hP hy hε hθ₀)] with θ hθ
  exact hθ.contMDiffAt.comp θ (contMDiff_coe_sphere θ)

/-- **$C^\infty$ regularity at critical points**: `sqdRadial P y ε` is $C^\infty$ at each critical
point $\theta_0 \in S^m$ for a generic interior point
$y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$. -/
theorem contMDiffAt_sqdRadial_of_isGeneric {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    {P : Set E} (hP : Convex.IsPolytope P) {y : E} (hy : y ∈ interior P \ bifurcationSet P)
    {ε : ℝ} (hε : 0 < ε) {θ₀ : Metric.sphere (0 : E) 1}
    (hθ₀ : θ₀ ∈ TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε)) :
    ContMDiffAt (𝓡 m) 𝓘(ℝ) ∞ (sqdRadial P y ε) θ₀ :=
  (eventually_contMDiffAt_sqdRadial_of_isGeneric hP hy hε hθ₀).self_of_nhds

end LocalFaceAndQuadratic

section SphereParamAndMorseIndex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth local sphere parametrization centered at $\theta_0 \in S^m$:
$v \mapsto \sqrt{1 - \|v\|^2}\,\theta_0 + v$ for $v \in (\mathbb{R}\cdot\theta_0)^\perp$ with
$\|v\| < 1$. -/
noncomputable def sphereLocalParam (θ₀ : Metric.sphere (0 : E) 1)
    (v : (ℝ ∙ (θ₀ : E))ᗮ) : Metric.sphere (0 : E) 1 :=
  if h : ‖(v : E)‖ < 1 then
    ⟨√(1 - ‖(v : E)‖ ^ 2) • (θ₀ : E) + (v : E), by
      rw [mem_sphere_zero_iff_norm]
      have horth : ⟪√(1 - ‖(v : E)‖ ^ 2) • (θ₀ : E), (v : E)⟫ = 0 := by
        rw [real_inner_smul_left,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2, mul_zero]
      have hsq : 0 ≤ 1 - ‖(v : E)‖ ^ 2 := sub_nonneg.mpr (by nlinarith [norm_nonneg (v : E)])
      have hnorm_sq : ‖√(1 - ‖(v : E)‖ ^ 2) • (θ₀ : E) + (v : E)‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_eq_of_mem_sphere θ₀, mul_one,
          Real.sq_sqrt hsq]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow]; exact hnorm_sq)⟩
  else θ₀

omit [FiniteDimensional ℝ E] in
@[simp]
theorem sphereLocalParam_zero (θ₀ : Metric.sphere (0 : E) 1) : sphereLocalParam θ₀ 0 = θ₀ := by
  have h0 : ‖((0 : (ℝ ∙ (θ₀ : E))ᗮ) : E)‖ < 1 := by simp
  apply Subtype.ext
  dsimp only [sphereLocalParam]
  rw [dite_eq_left_of_eq_true (eq_true h0)]
  simp

omit [FiniteDimensional ℝ E] in
private lemma coe_sphereLocalParam_eventuallyEq (θ₀ : Metric.sphere (0 : E) 1) :
    ((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀ =ᶠ[𝓝 (0 : (ℝ ∙ (θ₀ : E))ᗮ)]
      fun v ↦ √(1 - ‖(v : E)‖ ^ 2) • (θ₀ : E) + (v : E) := by
  have hopen : IsOpen {v : (ℝ ∙ (θ₀ : E))ᗮ | ‖(v : E)‖ < 1} :=
    isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  filter_upwards [hopen.mem_nhds (by simp : ‖((0 : (ℝ ∙ (θ₀ : E))ᗮ) : E)‖ < 1)] with v hv
  dsimp only [Function.comp_apply, sphereLocalParam]
  rw [dite_eq_left_of_eq_true (eq_true hv)]

omit [FiniteDimensional ℝ E] in
private lemma contDiffAt_coe_sphereLocalParam (θ₀ : Metric.sphere (0 : E) 1) :
    ContDiffAt ℝ ∞ (((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀) 0 := by
  let g : (ℝ ∙ (θ₀ : E))ᗮ → E := fun v ↦ √(1 - ‖(v : E)‖ ^ 2) • (θ₀ : E) + (v : E)
  have hnorm : ContDiff ℝ ∞ (fun v : (ℝ ∙ (θ₀ : E))ᗮ ↦ 1 - ‖(v : E)‖ ^ 2) :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).comp (ℝ ∙ (θ₀ : E))ᗮ.subtypeL.contDiff)
  have hsqrt : ContDiffAt ℝ ∞ (fun v : (ℝ ∙ (θ₀ : E))ᗮ ↦ √(1 - ‖(v : E)‖ ^ 2)) 0 :=
    hnorm.contDiffAt.sqrt (by simp)
  have hg : ContDiffAt ℝ ∞ g 0 :=
    (hsqrt.smul contDiffAt_const).add (ℝ ∙ (θ₀ : E))ᗮ.subtypeL.contDiff.contDiffAt
  exact hg.congr_of_eventuallyEq (coe_sphereLocalParam_eventuallyEq θ₀)

omit [FiniteDimensional ℝ E] in
private lemma hasFDerivAt_coe_sphereLocalParam_zero (θ₀ : Metric.sphere (0 : E) 1) :
    HasFDerivAt (((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀)
      (ℝ ∙ (θ₀ : E))ᗮ.subtypeL 0 := by
  let g : (ℝ ∙ (θ₀ : E))ᗮ → E := fun v ↦ √(1 - ‖(v : E)‖ ^ 2) • (θ₀ : E) + (v : E)
  have hg : HasFDerivAt g (ℝ ∙ (θ₀ : E))ᗮ.subtypeL 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : (ℝ ∙ (θ₀ : E))ᗮ) (lt_min zero_lt_one hc)] with v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hv1 : ‖(v : E)‖ < 1 := hv.trans_le (min_le_left _ _)
    have hvc : ‖v‖ < c := hv.trans_le (min_le_right _ _)
    have h0 : g 0 = (θ₀ : E) := by simp [g]
    have hsub_v : (ℝ ∙ (θ₀ : E))ᗮ.subtypeL v = (v : E) := rfl
    have hdiff : g (0 + v) - g 0 - (ℝ ∙ (θ₀ : E))ᗮ.subtypeL v =
        (√(1 - ‖(v : E)‖ ^ 2) - 1) • (θ₀ : E) := by
      rw [zero_add, h0, hsub_v]
      dsimp only [g]
      rw [sub_smul, one_smul]
      abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere θ₀, mul_one]
    have hsq : 0 ≤ 1 - ‖(v : E)‖ ^ 2 := by nlinarith [norm_nonneg (v : E)]
    set s := √(1 - ‖(v : E)‖ ^ 2)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = 1 - ‖(v : E)‖ ^ 2 := Real.sq_sqrt hsq
    have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
    have habs : |s - 1| ≤ ‖(v : E)‖ ^ 2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hs_le), neg_sub]
      nlinarith
    calc |s - 1| ≤ ‖(v : E)‖ ^ 2 := habs
      _ = ‖v‖ * ‖v‖ := sq _
      _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hvc.le (norm_nonneg v)
  exact hg.congr_of_eventuallyEq (coe_sphereLocalParam_eventuallyEq θ₀)

omit [FiniteDimensional ℝ E] in
private lemma contDiffAt_extChartAt_comp_sphereLocalParam {m : ℕ}
    [Fact (Module.finrank ℝ E = m + 1)] (θ₀ : Metric.sphere (0 : E) 1) :
    ContDiffAt ℝ ∞ (extChartAt (𝓡 m) θ₀ ∘ sphereLocalParam θ₀) 0 := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) m
    (ne_zero_of_mem_unit_sphere (-θ₀))).repr.toContinuousLinearEquiv
  have hcomp : extChartAt (𝓡 m) θ₀ ∘ sphereLocalParam θ₀ =
      (fun x : E ↦ U (stereoToFun (-θ₀ : E) x)) ∘
        (((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀) := by
    funext v
    simp only [Function.comp_apply, extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp,
      TauCeti.chartAt_sphere, stereographic', OpenPartialHomeomorph.trans_apply,
      Homeomorph.toOpenPartialHomeomorph_apply, LinearIsometryEquiv.coe_toHomeomorph,
      stereographic_apply]
    rfl
  rw [hcomp]
  have hmem : (θ₀ : E) ∈ {x : E | innerSL ℝ (-θ₀ : E) x ≠ (1 : ℝ)} := by
    simp only [mem_ofPred_eq, innerSL_apply_apply, inner_neg_left,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere θ₀, one_pow]
    norm_num
  have hopen : IsOpen {x : E | innerSL ℝ (-θ₀ : E) x ≠ (1 : ℝ)} :=
    isOpen_ne_fun (innerSL ℝ (-θ₀ : E)).continuous continuous_const
  have hst : ContDiffAt ℝ ∞ (fun x : E ↦ U (stereoToFun (-θ₀ : E) x)) (θ₀ : E) :=
    U.contDiff.contDiffAt.comp _ ((contDiffOn_stereoToFun (n := ∞)).contDiffAt
      (hopen.mem_nhds hmem))
  have hst' : ContDiffAt ℝ ∞ (fun x : E ↦ U (stereoToFun (-θ₀ : E) x))
      ((((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀) 0) := by
    simpa using hst
  exact hst'.comp 0 (contDiffAt_coe_sphereLocalParam θ₀)

private lemma isInvertible_fderiv_extChartAt_comp_sphereLocalParam {m : ℕ}
    [Fact (Module.finrank ℝ E = m + 1)] (θ₀ : Metric.sphere (0 : E) 1) :
    (fderiv ℝ (extChartAt (𝓡 m) θ₀ ∘ sphereLocalParam θ₀) 0).IsInvertible := by
  let φ := extChartAt (𝓡 m) θ₀ ∘ sphereLocalParam θ₀
  let ψ := ((↑) : Metric.sphere (0 : E) 1 → E) ∘ (extChartAt (𝓡 m) θ₀).symm
  have hφ_cd := contDiffAt_extChartAt_comp_sphereLocalParam (m := m) θ₀
  have hφ0 : φ 0 = 0 := by
    dsimp only [Function.comp_apply, φ]
    rw [sphereLocalParam_zero, TauCeti.extChartAt_sphere_apply_self]
  have hev_src : ∀ᶠ v in 𝓝 (0 : (ℝ ∙ (θ₀ : E))ᗮ),
      sphereLocalParam θ₀ v ∈ (extChartAt (𝓡 m) θ₀).source := by
    have hcont_sp : ContinuousAt (sphereLocalParam θ₀) 0 :=
      tendsto_subtype_rng.mpr (contDiffAt_coe_sphereLocalParam θ₀).continuousAt
    exact hcont_sp.eventually (by simpa [sphereLocalParam_zero] using
      (isOpen_extChartAt_source (I := 𝓡 m) θ₀).mem_nhds (mem_extChartAt_source θ₀))
  have hψφ : ψ ∘ φ =ᶠ[𝓝 (0 : (ℝ ∙ (θ₀ : E))ᗮ)]
      ((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀ := by
    filter_upwards [hev_src] with v hv
    dsimp only [Function.comp_apply, ψ, φ]
    rw [(extChartAt (𝓡 m) θ₀).left_inv hv]
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    have hsymm : ψ = ((↑) : Metric.sphere (0 : E) 1 → E) ∘ (stereographic' m (-θ₀)).symm := by
      funext y
      simp only [Function.comp_apply, ψ, extChartAt, TauCeti.chartAt_sphere]
      rfl
    rw [hsymm]
    exact TauCeti.contDiff_coe_comp_stereographic'_symm (-θ₀)
  have hcomp_fd : fderiv ℝ ψ (φ 0) ∘L fderiv ℝ φ 0 = (ℝ ∙ (θ₀ : E))ᗮ.subtypeL := by
    have hd := (hψ_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp 0
      (hφ_cd.differentiableAt (by simp)).hasFDerivAt
    exact (hd.congr_of_eventuallyEq hψφ.symm).unique (hasFDerivAt_coe_sphereLocalParam_zero θ₀)
  have hinj : Function.Injective (fderiv ℝ φ 0) := by
    intro v₁ v₂ hv
    have h1 : (ℝ ∙ (θ₀ : E))ᗮ.subtypeL v₁ = (ℝ ∙ (θ₀ : E))ᗮ.subtypeL v₂ := by
      rw [← hcomp_fd]; simp [hv]
    exact Subtype.ext (congrArg (fun x : E ↦ x) h1)
  have hfin : Module.finrank ℝ (ℝ ∙ (θ₀ : E))ᗮ = Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (θ₀ : E))
    have h2 : Module.finrank ℝ (ℝ ∙ (θ₀ : E)) = 1 :=
      finrank_span_singleton (ne_zero_of_mem_unit_sphere θ₀)
    have h3 : Module.finrank ℝ E = m + 1 := Fact.out
    rw [h2, h3] at h1
    rw [finrank_euclideanSpace_fin]
    omega
  exact ⟨((fderiv ℝ φ 0 : (ℝ ∙ (θ₀ : E))ᗮ →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).linearEquivOfInjective
    hinj hfin).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩

private lemma iteratedDeriv_two_mul {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) (hg : ContDiffAt ℝ 2 g t) :
    iteratedDeriv 2 (fun s ↦ f s * g s) t =
      f t * iteratedDeriv 2 g t + g t * iteratedDeriv 2 f t + 2 * deriv f t * deriv g t := by
  have h1 := TauCeti.fderiv_fderiv_mul_apply hf hg (1 : ℝ) (1 : ℝ)
  change fderiv ℝ (fderiv ℝ (fun s ↦ f s * g s)) t 1 1 = _ at h1
  rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv,
    TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv,
    TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv, fderiv_apply_one_eq_deriv,
    fderiv_apply_one_eq_deriv] at h1
  simp only [mul_one, one_smul] at h1
  linarith

private lemma iteratedDeriv_two_inv_of_deriv_zero {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hf0 : f 0 = 1) (hf' : deriv f 0 = 0) :
    deriv (fun s ↦ (f s)⁻¹) 0 = 0 ∧
      iteratedDeriv 2 (fun s ↦ (f s)⁻¹) 0 = -iteratedDeriv 2 f 0 := by
  let g : ℝ → ℝ := fun s ↦ (f s)⁻¹
  have hg : ContDiffAt ℝ 2 g 0 := hf.inv (by rw [hf0]; exact one_ne_zero)
  have hev : (fun s ↦ g s * f s) =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hf.continuousAt.eventually_ne (by rw [hf0]; exact one_ne_zero)] with s hs
    exact inv_mul_cancel₀ hs
  have hderiv1 : deriv (fun s ↦ g s * f s) 0 = 0 := by
    rw [hev.deriv_eq, deriv_const]
  have hg' : deriv g 0 = 0 := by
    have hm := (hg.differentiableAt (by simp)).hasDerivAt.mul
      (hf.differentiableAt (by simp)).hasDerivAt
    change deriv (g * f) 0 = 0 at hderiv1
    rw [hm.deriv, hf0, hf', mul_one, mul_zero, add_zero] at hderiv1
    exact hderiv1
  have hderiv2 : iteratedDeriv 2 (fun s ↦ g s * f s) 0 = 0 := by
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_const]
    simp
  rw [iteratedDeriv_two_mul hg hf, hf0, hf', hg'] at hderiv2
  have hg0 : g 0 = 1 := by simp [g, hf0]
  rw [hg0] at hderiv2
  refine ⟨hg', by linarith⟩

private lemma deriv_and_iteratedDeriv_two_sqrt_quadratic_zero {a c : ℝ} (ha : 0 < a) :
    deriv (fun s : ℝ ↦ √(a + c * s ^ 2)) 0 = 0 ∧
      iteratedDeriv 2 (fun s : ℝ ↦ √(a + c * s ^ 2)) 0 = c / √a := by
  have hq (s : ℝ) : HasDerivAt (fun t : ℝ ↦ a + c * t ^ 2) (2 * c * s) s :=
    ((hasDerivAt_const s a).add ((hasDerivAt_pow 2 s).const_mul c)).congr_deriv (by ring)
  have hd0 : deriv (fun s : ℝ ↦ √(a + c * s ^ 2)) 0 = 0 := by
    have hs := (hq 0).sqrt (by simp [ha.ne'])
    simpa using hs.deriv
  have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ √(a + c * s ^ 2)) 0 = c / √a := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : (fun s : ℝ ↦ √(a + c * s ^ 2)) = fun s ↦ √(a + 0 * s + c * s ^ 2) := by
      ext s; ring_nf
    rw [hfun, TauCeti.deriv_deriv_sqrt_quadratic_zero ha]
    field_simp [ha.ne']
    ring
  exact ⟨hd0, hd2⟩

/-- **Explicit Hessian quadratic form**: in the smooth local parametrization
`sphereLocalParam θ₀`, the Hessian quadratic form of `sqdHomog P y ε` at $0$ is
$$v \longmapsto 2 r_0^2 \|p_L v\|^2 -
\frac{2 r_0^2 (r_0 - \varepsilon)}{\varepsilon}\|v - p_L v\|^2,$$
where $L = \mathrm{vectorSpan}\, F$. -/
theorem hessianQuadraticForm_sqdHomog_comp_sphereLocalParam {m : ℕ}
    [Fact (Module.finrank ℝ E = m + 1)] {P : Set E} (hP : Convex.IsPolytope P)
    {y : E} (hy : y ∈ interior P \ bifurcationSet P) {ε : ℝ} (hε : 0 < ε)
    {θ₀ : Metric.sphere (0 : E) 1}
    (hθ₀ : θ₀ ∈ TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε)) (v : (ℝ ∙ (θ₀ : E))ᗮ) :
    let r₀ := radialBoundary P y ε θ₀
    let z₀ := Metric.nearestPointProj P (y + r₀ • (θ₀ : E))
    let pL := (vectorSpan ℝ (Convex.minimalFace P z₀)).starProjection
    TauCeti.hessianQuadraticForm
      (sqdHomog P y ε ∘ ((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀) 0 v =
      2 * r₀ ^ 2 * ‖pL (v : E)‖ ^ 2 -
        (2 * r₀ ^ 2 * (r₀ - ε) / ε) * ‖(v : E) - pL (v : E)‖ ^ 2 := by
  intro r₀ z₀ pL
  obtain ⟨_, _, _, hrm_pos, _, _, _, hθ_orth, _⟩ := generic_critical_face_data hP hy hε hθ₀
  set L := vectorSpan ℝ (Convex.minimalFace P z₀)
  let h : (ℝ ∙ (θ₀ : E))ᗮ → ℝ :=
    sqdHomog P y ε ∘ ((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀
  have hh_cd : ContDiffAt ℝ 2 h 0 := by
    have hsqd_cd := (contDiffAt_infty_sqdHomog_of_isGeneric hP hy hε hθ₀).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hsp_cd := (contDiffAt_coe_sphereLocalParam θ₀).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hsqd_cd' : ContDiffAt ℝ 2 (sqdHomog P y ε)
        ((((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀) 0) := by
      simpa using hsqd_cd
    exact hsqd_cd'.comp 0 hsp_cd
  have hcurve_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ t • v) 0 :=
    (contDiffAt_id.smul contDiffAt_const)
  have hcurve_it := TauCeti.iteratedDeriv_two_comp (f := h) (γ := fun t : ℝ ↦ t • v) (t := 0)
    (by simpa using hh_cd) hcurve_cd
  have hderiv_line : deriv (fun t : ℝ ↦ t • v) 0 = v := by
    have h := TauCeti.deriv_const_add_smul (𝕜 := ℝ) (0 : (ℝ ∙ (θ₀ : E))ᗮ) v
    simpa using congrFun h 0
  have hit2_line : iteratedDeriv 2 (fun t : ℝ ↦ t • v) 0 = 0 := by
    have h := TauCeti.iteratedDeriv_two_const_add_smul (𝕜 := ℝ) (0 : (ℝ ∙ (θ₀ : E))ᗮ) v
    simpa using congrFun h 0
  rw [hderiv_line, hit2_line, zero_smul, map_zero, add_zero] at hcurve_it
  rw [TauCeti.hessianQuadraticForm_apply, ← hcurve_it]
  let c₁ : ℝ := ‖pL (v : E)‖ ^ 2
  let c₂ : ℝ := ‖(v : E) - pL (v : E)‖ ^ 2
  have hc_sum : ‖(v : E)‖ ^ 2 = c₁ + c₂ := by
    have horth_proj : ⟪pL (v : E), (v : E) - pL (v : E)⟫ = 0 :=
      (Submodule.mem_orthogonal L _).mp (L.sub_starProjection_mem_orthogonal (v : E)) _
        (L.starProjection_apply_mem (v : E))
    have hv_eq : (v : E) = pL (v : E) + ((v : E) - pL (v : E)) := by abel
    calc ‖(v : E)‖ ^ 2 = ‖pL (v : E) + ((v : E) - pL (v : E))‖ ^ 2 := by rw [← hv_eq]
      _ = c₁ + c₂ := by rw [norm_add_sq_real, horth_proj, mul_zero, add_zero]
  let d : ℝ := r₀ - ε
  let a : ℝ → ℝ := fun t ↦ 1 + (-c₁) * t ^ 2
  let b : ℝ → ℝ := fun t ↦ √(1 + (-(c₁ + c₂)) * t ^ 2)
  let q : ℝ → ℝ := fun t ↦ √(ε ^ 2 + (-(c₁ * ε ^ 2 + d ^ 2 * c₂)) * t ^ 2)
  let num : ℝ → ℝ := fun t ↦ d * b t + q t
  let invA : ℝ → ℝ := fun t ↦ (a t)⁻¹
  let ρ : ℝ → ℝ := fun t ↦ num t * invA t
  have hev_t : (h ∘ fun t : ℝ ↦ t • v) =ᶠ[𝓝 0] fun t ↦ ρ t * ρ t := by
    have hcont_line : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
    have hcont_sp : ContinuousAt (fun t : ℝ ↦
        ((sphereLocalParam θ₀ (t • v) : Metric.sphere (0 : E) 1) : E)) 0 :=
      (contDiffAt_coe_sphereLocalParam θ₀).continuousAt.comp_of_eq
        (hcont_line.continuousAt (x := (0 : ℝ))) (zero_smul ℝ v)
    have hsp0 :
        ((sphereLocalParam θ₀ ((0 : ℝ) • v) : Metric.sphere (0 : E) 1) : E) = (θ₀ : E) := by
      simp
    have hev_rad : ∀ᶠ t : ℝ in 𝓝 0,
        radialAmbient P y ε ((sphereLocalParam θ₀ (t • v) : Metric.sphere (0 : E) 1) : E) =
          radialLocalQuad L θ₀ r₀ ε
            ((sphereLocalParam θ₀ (t • v) : Metric.sphere (0 : E) 1) : E) :=
      hcont_sp.eventually ((congrArg (fun p : E ↦
        radialAmbient P y ε =ᶠ[𝓝 p] radialLocalQuad L θ₀ r₀ ε) hsp0.symm).mp
        (radialBoundary_quadratic_eq_eventually hP hy hε hθ₀))
    have hev_norm : ∀ᶠ t : ℝ in 𝓝 0, ‖((t • v : (ℝ ∙ (θ₀ : E))ᗮ) : E)‖ < 1 :=
      (continuous_norm.comp (continuous_subtype_val.comp hcont_line)).continuousAt.eventually_lt
        continuousAt_const (by simp)
    filter_upwards [hev_rad, hev_norm] with t ht_rad ht_norm
    have hsp_t : ((sphereLocalParam θ₀ (t • v) : Metric.sphere (0 : E) 1) : E) =
        b t • (θ₀ : E) + t • (v : E) := by
      dsimp only [sphereLocalParam]
      rw [dite_eq_left_of_eq_true (eq_true ht_norm)]
      dsimp only [b]
      rw [show 1 - ‖((t • v : (ℝ ∙ (θ₀ : E))ᗮ) : E)‖ ^ 2 = 1 + -(c₁ + c₂) * t ^ 2 by
        simp only [Submodule.coe_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc_sum]
        ring]
      rfl
    have hsqd_t : h (t • v) = (radialLocalQuad L θ₀ r₀ ε (b t • (θ₀ : E) + t • (v : E))) ^ 2 := by
      dsimp only [h, Function.comp_apply]
      rw [sqdHomog_coe_sphere, sqdRadial_def, ← radialAmbient_coe_sphere, ht_rad, hsp_t]
    have hvθ : ⟪(v : E), (θ₀ : E)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.2
    have hθθ : ⟪(θ₀ : E), (θ₀ : E)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere θ₀, one_pow]
    have hpθ : L.starProjection (θ₀ : E) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff L).mpr hθ_orth
    have hinner_t : ⟪b t • (θ₀ : E) + t • (v : E), (θ₀ : E)⟫ = b t := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hθθ, hvθ, mul_one,
        mul_zero, add_zero]
    have hproj_t : (b t • (θ₀ : E) + t • (v : E)) -
        pL (b t • (θ₀ : E) + t • (v : E)) =
        b t • (θ₀ : E) + t • ((v : E) - pL (v : E)) := by
      have hpθ' : pL (θ₀ : E) = 0 := hpθ
      rw [map_add, map_smul, map_smul, hpθ', smul_zero, zero_add, smul_sub]
      abel
    have hθ_orth_v : ⟪(θ₀ : E), (v : E) - pL (v : E)⟫ = 0 := by
      have hpv : ⟪(θ₀ : E), pL (v : E)⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal L (θ₀ : E)).mp hθ_orth _
          (L.starProjection_apply_mem (v : E))
      rw [inner_sub_right, hpv, sub_zero, real_inner_comm, hvθ]
    have hb_sq : b t ^ 2 = 1 - (c₁ + c₂) * t ^ 2 := by
      dsimp [b]
      refine (Real.sq_sqrt ?_).trans (by ring)
      have hnsq : t ^ 2 * (c₁ + c₂) < 1 := by
        have h1 : |t| * ‖(v : E)‖ < 1 := by
          simpa [Submodule.coe_smul, norm_smul, Real.norm_eq_abs] using ht_norm
        have h2 : (|t| * ‖(v : E)‖) ^ 2 < 1 ^ 2 :=
          sq_lt_sq' (by nlinarith [abs_nonneg t, norm_nonneg (v : E)]) h1
        rw [mul_pow, sq_abs, hc_sum] at h2
        linarith
      linarith
    have hden_t : ‖(b t • (θ₀ : E) + t • (v : E)) - pL (b t • (θ₀ : E) + t • (v : E))‖ ^ 2 =
        a t := by
      rw [hproj_t, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, norm_eq_of_mem_sphere θ₀, one_pow, mul_one,
        real_inner_smul_left, real_inner_smul_right, hθ_orth_v, mul_zero, mul_zero, mul_zero,
        add_zero, hb_sq]
      change 1 - (c₁ + c₂) * t ^ 2 + t ^ 2 * c₂ = a t
      dsimp [a]; ring
    have hdisc_t : d ^ 2 * b t ^ 2 - a t * (d ^ 2 - ε ^ 2) =
        ε ^ 2 + (-(c₁ * ε ^ 2 + d ^ 2 * c₂)) * t ^ 2 := by
      rw [hb_sq]
      dsimp [a]
      ring
    dsimp only [Function.comp_apply]
    rw [hsqd_t, radialLocalQuad_def]
    change ((d * ⟪b t • (θ₀ : E) + t • (v : E), (θ₀ : E)⟫ +
      Real.sqrt (d ^ 2 * ⟪b t • (θ₀ : E) + t • (v : E), (θ₀ : E)⟫ ^ 2 -
        ‖(b t • (θ₀ : E) + t • (v : E)) - pL (b t • (θ₀ : E) + t • (v : E))‖ ^ 2 *
          (d ^ 2 - ε ^ 2))) /
      ‖(b t • (θ₀ : E) + t • (v : E)) - pL (b t • (θ₀ : E) + t • (v : E))‖ ^ 2) ^ 2 =
      ρ t * ρ t
    rw [hinner_t, hden_t, hdisc_t]
    dsimp [ρ, num, invA, q, div_eq_mul_inv]
    ring
  rw [hev_t.iteratedDeriv_eq 2]
  have ha_cd : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  have hb_cd : ContDiffAt ℝ ∞ b 0 :=
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).contDiffAt.sqrt (by simp)
  have hq_cd : ContDiffAt ℝ ∞ q 0 :=
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).contDiffAt.sqrt
      (by simp [(sq_pos_of_pos hε).ne'])
  have hnum_cd : ContDiffAt ℝ ∞ num 0 := (contDiffAt_const.mul hb_cd).add hq_cd
  have hinvA_cd : ContDiffAt ℝ ∞ invA 0 := ha_cd.contDiffAt.inv (by simp [a])
  have hρ_cd : ContDiffAt ℝ 2 ρ 0 :=
    ((hnum_cd.mul hinvA_cd).of_le (WithTop.coe_le_coe.mpr le_top))
  have ha0 : a 0 = 1 := by simp [a]
  have ha' : deriv a 0 = 0 := by
    simp [a]
  have ha'' : iteratedDeriv 2 a 0 = -2 * c₁ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : a = fun s : ℝ ↦ 1 + 0 * s + (-c₁) * s ^ 2 := by ext s; dsimp [a]; ring
    rw [hfun, TauCeti.deriv_deriv_quadratic]
    ring
  obtain ⟨hb', hb''⟩ :=
    deriv_and_iteratedDeriv_two_sqrt_quadratic_zero (c := -(c₁ + c₂)) zero_lt_one
  obtain ⟨hq', hq''⟩ := deriv_and_iteratedDeriv_two_sqrt_quadratic_zero
    (c := -(c₁ * ε ^ 2 + d ^ 2 * c₂)) (sq_pos_of_pos hε)
  change deriv b 0 = 0 at hb'
  change iteratedDeriv 2 b 0 = -(c₁ + c₂) / √1 at hb''
  change deriv q 0 = 0 at hq'
  change iteratedDeriv 2 q 0 = -(c₁ * ε ^ 2 + d ^ 2 * c₂) / √(ε ^ 2) at hq''
  rw [Real.sqrt_one, div_one] at hb''
  rw [Real.sqrt_sq hε.le] at hq''
  obtain ⟨hinvA', hinvA''⟩ := iteratedDeriv_two_inv_of_deriv_zero
    (ha_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) ha0 ha'
  have hb0 : b 0 = 1 := by simp [b]
  have hq0 : q 0 = ε := by simp [q, Real.sqrt_sq hε.le]
  have hnum0 : num 0 = r₀ := by simp [num, d, hb0, hq0]
  have hnum' : deriv num 0 = 0 := by
    have h := ((hb_cd.differentiableAt (by simp)).hasDerivAt.const_mul d).add
      (hq_cd.differentiableAt (by simp)).hasDerivAt
    change deriv ((fun t ↦ d * b t) + q) 0 = 0
    rw [h.deriv, hb', hq', mul_zero, add_zero]
  have hnum'' : iteratedDeriv 2 num 0 = -r₀ * c₁ - (r₀ * d / ε) * c₂ := by
    have hdb_cd : ContDiffAt ℝ 2 (fun t ↦ d * b t) 0 :=
      (contDiffAt_const.mul hb_cd).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hq_cd2 : ContDiffAt ℝ 2 q 0 :=
      hq_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hm : iteratedDeriv 2 num 0 =
        iteratedDeriv 2 (fun t ↦ d * b t) 0 + iteratedDeriv 2 q 0 :=
      iteratedDeriv_fun_add hdb_cd hq_cd2
    rw [iteratedDeriv_const_mul_field] at hm
    rw [hm, hb'', hq'']
    dsimp [d]
    field_simp [hε.ne']
    ring
  have hinvA0 : invA 0 = 1 := by simp [invA, ha0]
  have hρ0 : ρ 0 = r₀ := by simp [ρ, hnum0, hinvA0]
  have hρ' : deriv ρ 0 = 0 := by
    have h := (hnum_cd.differentiableAt (by simp)).hasDerivAt.mul
      (hinvA_cd.differentiableAt (by simp)).hasDerivAt
    change deriv (num * invA) 0 = 0
    rw [h.deriv, hnum', hinvA', mul_zero, zero_mul, add_zero]
  have hρ'' : iteratedDeriv 2 ρ 0 = r₀ * c₁ - (r₀ * d / ε) * c₂ := by
    change iteratedDeriv 2 (fun t ↦ num t * invA t) 0 = _
    rw [iteratedDeriv_two_mul (hnum_cd.of_le (WithTop.coe_le_coe.mpr le_top))
      (hinvA_cd.of_le (WithTop.coe_le_coe.mpr le_top)),
      hnum0, hinvA0, hnum', hinvA', hinvA'', ha'', hnum'']
    ring
  rw [iteratedDeriv_two_mul hρ_cd hρ_cd, hρ0, hρ', hρ'']
  dsimp [d, c₁, c₂]
  ring

private lemma sphereLocalParam_hessian_splitting {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    {P : Set E} (hP : Convex.IsPolytope P) {y : E} (hy : y ∈ interior P \ bifurcationSet P)
    {ε : ℝ} (hε : 0 < ε) {θ₀ : Metric.sphere (0 : E) 1}
    (hθ₀ : θ₀ ∈ TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε)) :
    let r₀ := radialBoundary P y ε θ₀
    let z₀ := Metric.nearestPointProj P (y + r₀ • (θ₀ : E))
    let F := Convex.minimalFace P z₀
    let L := vectorSpan ℝ F
    let h := sqdHomog P y ε ∘ ((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀
    L ≤ (ℝ ∙ (θ₀ : E))ᗮ ∧
      (L.comap (ℝ ∙ (θ₀ : E))ᗮ.subtype) ⊔ (Lᗮ.comap (ℝ ∙ (θ₀ : E))ᗮ.subtype) = ⊤ ∧
      (L.comap (ℝ ∙ (θ₀ : E))ᗮ.subtype) ⊓ (Lᗮ.comap (ℝ ∙ (θ₀ : E))ᗮ.subtype) = ⊥ ∧
      Module.finrank ℝ (L.comap (ℝ ∙ (θ₀ : E))ᗮ.subtype) = Module.finrank ℝ L ∧
      Module.finrank ℝ (Lᗮ.comap (ℝ ∙ (θ₀ : E))ᗮ.subtype) = m - Module.finrank ℝ L ∧
      TauCeti.IsNondegenerateCriticalPoint h 0 ∧
      (∀ v ∈ L.comap (ℝ ∙ (θ₀ : E))ᗮ.subtype, v ≠ 0 →
        0 < TauCeti.hessianQuadraticForm h 0 v) ∧
      (∀ v ∈ Lᗮ.comap (ℝ ∙ (θ₀ : E))ᗮ.subtype, v ≠ 0 →
        0 < -TauCeti.hessianQuadraticForm h 0 v) := by
  intro r₀ z₀ F L h
  obtain ⟨_, _, _, hrm_pos, _, _, _, hθ_orth, _⟩ := generic_critical_face_data hP hy hε hθ₀
  have hr₀_pos : 0 < r₀ := radialBoundary_pos hP.isCompact hP.convex (interior_subset hy.1) hε θ₀
  have hL_le : L ≤ (ℝ ∙ (θ₀ : E))ᗮ := fun x hx ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (real_inner_comm x (θ₀ : E) ▸ (Submodule.mem_orthogonal L (θ₀ : E)).mp hθ_orth x hx)
  let T := (ℝ ∙ (θ₀ : E))ᗮ
  let Wpos : Submodule ℝ T := L.comap T.subtype
  let Wneg : Submodule ℝ T := Lᗮ.comap T.subtype
  have hsup : Wpos ⊔ Wneg = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hmem_pos : L.starProjection (v : E) ∈ T := hL_le (L.starProjection_apply_mem (v : E))
    have hmem_neg : (v : E) - L.starProjection (v : E) ∈ T :=
      T.sub_mem v.2 hmem_pos
    let v₁ : T := ⟨L.starProjection (v : E), hmem_pos⟩
    let v₂ : T := ⟨(v : E) - L.starProjection (v : E), hmem_neg⟩
    have hv_eq : v = v₁ + v₂ := Subtype.ext (by simp [v₁, v₂])
    rw [hv_eq]
    exact Submodule.add_mem_sup (L.starProjection_apply_mem (v : E))
      (L.sub_starProjection_mem_orthogonal (v : E))
  have hinf : Wpos ⊓ Wneg = ⊥ := by
    rw [eq_bot_iff]; rintro v ⟨hv1, hv2⟩
    exact Subtype.ext (Submodule.disjoint_def.mp L.orthogonal_disjoint (v : E) hv1 hv2)
  have hWpos_map : Wpos.map T.subtype = L := by
    ext x; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Wpos]
    exact ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ hv, fun hx ↦ ⟨⟨x, hL_le hx⟩, hx, rfl⟩⟩
  have hrank_pos : Module.finrank ℝ Wpos = Module.finrank ℝ L := by
    rw [← Submodule.finrank_map_subtype_eq T Wpos, hWpos_map]
  have hrank_T : Module.finrank ℝ T = m := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (θ₀ : E))
    have h2 : Module.finrank ℝ (ℝ ∙ (θ₀ : E)) = 1 :=
      finrank_span_singleton (ne_zero_of_mem_unit_sphere θ₀)
    have h3 : Module.finrank ℝ E = m + 1 := Fact.out
    change Module.finrank ℝ (ℝ ∙ (θ₀ : E)) + Module.finrank ℝ T = Module.finrank ℝ E at h1
    omega
  have hrank_sum := Submodule.finrank_sup_add_finrank_inf_eq Wpos Wneg
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero, hrank_T, hrank_pos] at hrank_sum
  have hrank_neg : Module.finrank ℝ Wneg = m - Module.finrank ℝ L := by omega
  have hh_cd : ContDiffAt ℝ 2 h 0 := by
    have hsqd_cd := (contDiffAt_infty_sqdHomog_of_isGeneric hP hy hε hθ₀).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hsp_cd := (contDiffAt_coe_sphereLocalParam θ₀).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hsqd_cd' : ContDiffAt ℝ 2 (sqdHomog P y ε)
        ((((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀) 0) := by
      simpa using hsqd_cd
    exact hsqd_cd'.comp 0 hsp_cd
  have hcrit_h : fderiv ℝ h 0 = 0 := by
    let φ := extChartAt (𝓡 m) θ₀ ∘ sphereLocalParam θ₀
    let g := sqdRadial P y ε ∘ (extChartAt (𝓡 m) θ₀).symm
    have hev_src : ∀ᶠ v in 𝓝 (0 : T),
        sphereLocalParam θ₀ v ∈ (extChartAt (𝓡 m) θ₀).source :=
      (tendsto_subtype_rng.mpr (contDiffAt_coe_sphereLocalParam θ₀).continuousAt).eventually
        (by simpa [sphereLocalParam_zero] using
          (isOpen_extChartAt_source (I := 𝓡 m) θ₀).mem_nhds (mem_extChartAt_source θ₀))
    have hgφ : g ∘ φ =ᶠ[𝓝 (0 : T)] h := by
      filter_upwards [hev_src] with v hv
      dsimp only [Function.comp_apply, g, φ, h]
      rw [(extChartAt (𝓡 m) θ₀).left_inv hv, sqdHomog_coe_sphere]
    have hg0 : fderiv ℝ g (φ 0) = 0 := by
      have hφ0 : φ 0 = extChartAt (𝓡 m) θ₀ θ₀ := by simp [φ]
      rw [hφ0]
      exact TauCeti.fderiv_comp_extChartAt_symm_eq_zero_of_mem_criticalPoints hθ₀
    have hsqd_md := contMDiffAt_sqdRadial_of_isGeneric hP hy hε hθ₀
    have hg_cd : ContDiffAt ℝ 2 g (φ 0) := by
      have hφ0 : φ 0 = extChartAt (𝓡 m) θ₀ θ₀ := by simp [φ]
      rw [hφ0]
      exact (TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.mp hsqd_md).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hφ_cd : ContDiffAt ℝ 2 φ 0 :=
      (contDiffAt_extChartAt_comp_sphereLocalParam θ₀).of_le (WithTop.coe_le_coe.mpr le_top)
    rw [← hgφ.fderiv_eq, fderiv_comp 0 (hg_cd.differentiableAt (by simp))
      (hφ_cd.differentiableAt (by simp)), hg0, ContinuousLinearMap.zero_comp]
  have hQ (v : T) := hessianQuadraticForm_sqdHomog_comp_sphereLocalParam hP hy hε hθ₀ v
  have hpos_def : ∀ v ∈ Wpos, v ≠ 0 → 0 < TauCeti.hessianQuadraticForm h 0 v := by
    intro v hv hv0
    change 0 < TauCeti.hessianQuadraticForm
      (sqdHomog P y ε ∘ ((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀) 0 v
    rw [hQ v]
    have hp_self : L.starProjection (v : E) = (v : E) :=
      Submodule.starProjection_eq_self_iff.mpr hv
    rw [hp_self, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
    have hv_norm : 0 < ‖(v : E)‖ := norm_pos_iff.mpr (fun h0 ↦ hv0 (Subtype.ext h0))
    positivity
  have hneg_def : ∀ v ∈ Wneg, v ≠ 0 → 0 < -TauCeti.hessianQuadraticForm h 0 v := by
    intro v hv hv0
    change 0 < -TauCeti.hessianQuadraticForm
      (sqdHomog P y ε ∘ ((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀) 0 v
    rw [hQ v]
    have hp_zero : L.starProjection (v : E) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff L).mpr hv
    rw [hp_zero, norm_zero, zero_pow two_ne_zero, mul_zero, zero_sub, sub_zero, neg_neg]
    have hv_norm : 0 < ‖(v : E)‖ := norm_pos_iff.mpr (fun h0 ↦ hv0 (Subtype.ext h0))
    positivity
  have hinv : (fderiv ℝ (fderiv ℝ h) 0).IsInvertible := by
    refine ContinuousLinearMap.isInvertible_of_injective fun v₁ v₂ hv ↦ ?_
    let v := v₁ - v₂
    have hv_ker : fderiv ℝ (fderiv ℝ h) 0 v = 0 := by
      simp [v, map_sub, hv]
    have hmem_pos : L.starProjection (v : E) ∈ T := hL_le (L.starProjection_apply_mem (v : E))
    have hmem_neg : (v : E) - L.starProjection (v : E) ∈ T := T.sub_mem v.2 hmem_pos
    let p₁ : T := ⟨L.starProjection (v : E), hmem_pos⟩
    let p₂ : T := ⟨(v : E) - L.starProjection (v : E), hmem_neg⟩
    have hpv : v = p₁ + p₂ := Subtype.ext (by simp [p₁, p₂])
    have horth_quad : TauCeti.hessianQuadraticForm h 0 (p₁ + p₂) =
        TauCeti.hessianQuadraticForm h 0 (p₁ - p₂) := by
      change TauCeti.hessianQuadraticForm
          (sqdHomog P y ε ∘ ((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀) 0
          (p₁ + p₂) =
        TauCeti.hessianQuadraticForm
          (sqdHomog P y ε ∘ ((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀) 0
          (p₁ - p₂)
      rw [hQ (p₁ + p₂), hQ (p₁ - p₂)]
      have hp1 : L.starProjection (p₁ : E) = (p₁ : E) :=
        Submodule.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem (v : E))
      have hp2 : L.starProjection (p₂ : E) = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff L).mpr
          (L.sub_starProjection_mem_orthogonal (v : E))
      change 2 * r₀ ^ 2 * ‖L.starProjection ((p₁ + p₂ : T) : E)‖ ^ 2 -
          2 * r₀ ^ 2 * (r₀ - ε) / ε *
            ‖((p₁ + p₂ : T) : E) - L.starProjection ((p₁ + p₂ : T) : E)‖ ^ 2 =
        2 * r₀ ^ 2 * ‖L.starProjection ((p₁ - p₂ : T) : E)‖ ^ 2 -
          2 * r₀ ^ 2 * (r₀ - ε) / ε *
            ‖((p₁ - p₂ : T) : E) - L.starProjection ((p₁ - p₂ : T) : E)‖ ^ 2
      simp only [Submodule.coe_add, Submodule.coe_sub, map_add, map_sub, hp1, hp2, add_zero,
        sub_zero, add_sub_cancel_left]
      rw [show ((p₁ : E) - (p₂ : E)) - (p₁ : E) = -(p₂ : E) by abel, norm_neg]
    have hB_symm : ∀ a b : T, fderiv ℝ (fderiv ℝ h) 0 a b = fderiv ℝ (fderiv ℝ h) 0 b a :=
      hh_cd.isSymmSndFDerivAt (by norm_num)
    have hB12 : fderiv ℝ (fderiv ℝ h) 0 p₁ p₂ = 0 := by
      have hexp : TauCeti.hessianQuadraticForm h 0 (p₁ + p₂) -
          TauCeti.hessianQuadraticForm h 0 (p₁ - p₂) =
          4 * fderiv ℝ (fderiv ℝ h) 0 p₁ p₂ := by
        simp only [TauCeti.hessianQuadraticForm_apply, map_add, map_sub, add_apply, sub_apply]
        rw [hB_symm p₂ p₁]
        ring
      rw [horth_quad, sub_self] at hexp
      linarith
    have hval : fderiv ℝ (fderiv ℝ h) 0 v (p₁ - p₂) =
        TauCeti.hessianQuadraticForm h 0 p₁ + (-TauCeti.hessianQuadraticForm h 0 p₂) := by
      rw [hpv]
      simp only [map_add, map_sub, add_apply, TauCeti.hessianQuadraticForm_apply]
      rw [hB_symm p₂ p₁, hB12]
      ring
    rw [hv_ker, zero_apply] at hval
    have hp₁0 : p₁ = 0 := by
      by_contra hne
      have h1 := hpos_def p₁ (L.starProjection_apply_mem (v : E)) hne
      have h2 : 0 ≤ -TauCeti.hessianQuadraticForm h 0 p₂ := by
        by_cases h2ne : p₂ = 0
        · simp [h2ne]
        · exact (hneg_def p₂ (L.sub_starProjection_mem_orthogonal (v : E)) h2ne).le
      linarith
    have hp₂0 : p₂ = 0 := by
      by_contra hne
      have h2 := hneg_def p₂ (L.sub_starProjection_mem_orthogonal (v : E)) hne
      rw [TauCeti.hessianQuadraticForm_apply] at h2
      simp only [hp₁0, TauCeti.hessianQuadraticForm_apply, map_zero, zero_add] at hval
      linarith
    have hv0 : v = 0 := by rw [hpv, hp₁0, hp₂0, add_zero]
    exact sub_eq_zero.mp hv0
  exact ⟨hL_le, hsup, hinf, hrank_pos, hrank_neg, ⟨hh_cd, hcrit_h, hinv⟩, hpos_def, hneg_def⟩

/-- **Morse nondegeneracy**: for a generic interior point
$y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$, every critical point $\theta_0$ of
`sqdRadial P y ε` on $S^m$ is a nondegenerate critical point. -/
theorem isManifoldNondegenerateCriticalPoint_sqdRadial {m : ℕ}
    [Fact (Module.finrank ℝ E = m + 1)] {P : Set E} (hP : Convex.IsPolytope P) {y : E}
    (hy : y ∈ interior P \ bifurcationSet P) {ε : ℝ} (hε : 0 < ε)
    {θ₀ : Metric.sphere (0 : E) 1}
    (hθ₀ : θ₀ ∈ TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε)) :
    TauCeti.IsManifoldNondegenerateCriticalPoint (𝓡 m) (sqdRadial P y ε) θ₀ := by
  let φ := extChartAt (𝓡 m) θ₀ ∘ sphereLocalParam θ₀
  let g := sqdRadial P y ε ∘ (extChartAt (𝓡 m) θ₀).symm
  let h := sqdHomog P y ε ∘ ((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀
  have hnd_h := (sphereLocalParam_hessian_splitting hP hy hε hθ₀).2.2.2.2.2.1
  have hev_src : ∀ᶠ v in 𝓝 (0 : (ℝ ∙ (θ₀ : E))ᗮ),
      sphereLocalParam θ₀ v ∈ (extChartAt (𝓡 m) θ₀).source :=
    (tendsto_subtype_rng.mpr (contDiffAt_coe_sphereLocalParam θ₀).continuousAt).eventually
      (by simpa [sphereLocalParam_zero] using
        (isOpen_extChartAt_source (I := 𝓡 m) θ₀).mem_nhds (mem_extChartAt_source θ₀))
  have hgφ : g ∘ φ =ᶠ[𝓝 (0 : (ℝ ∙ (θ₀ : E))ᗮ)] h := by
    filter_upwards [hev_src] with v hv
    dsimp only [Function.comp_apply, g, φ, h]
    rw [(extChartAt (𝓡 m) θ₀).left_inv hv, sqdHomog_coe_sphere]
  have hnd_gφ : TauCeti.IsNondegenerateCriticalPoint (g ∘ φ) 0 :=
    hnd_h.congr_of_eventuallyEq hgφ.symm
  have hsqd_md := contMDiffAt_sqdRadial_of_isGeneric hP hy hε hθ₀
  have hφ0 : φ 0 = extChartAt (𝓡 m) θ₀ θ₀ := by simp [φ]
  have hg_cd : ContDiffAt ℝ 2 g (φ 0) := by
    rw [hφ0]
    exact (TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.mp hsqd_md).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hφ_cd : ContDiffAt ℝ 2 φ 0 :=
    (contDiffAt_extChartAt_comp_sphereLocalParam θ₀).of_le (WithTop.coe_le_coe.mpr le_top)
  have hinv_φ := isInvertible_fderiv_extChartAt_comp_sphereLocalParam (m := m) θ₀
  rw [TauCeti.isManifoldNondegenerateCriticalPoint_iff, ← hφ0]
  exact (TauCeti.isNondegenerateCriticalPoint_comp_iff hg_cd hφ_cd hinv_φ).mp hnd_gφ

/-- **Morse index in a general $(m+1)$-dimensional space**:
`manifoldMorseIndex (𝓡 m) (sqdRadial P y ε) θ₀ = m - finrank ℝ (vectorSpan ℝ F)`. -/
theorem manifoldMorseIndex_sqdRadial_eq_sub {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    {P : Set E} (hP : Convex.IsPolytope P) {y : E} (hy : y ∈ interior P \ bifurcationSet P)
    {ε : ℝ} (hε : 0 < ε) {θ₀ : Metric.sphere (0 : E) 1}
    (hθ₀ : θ₀ ∈ TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε)) :
    TauCeti.manifoldMorseIndex (𝓡 m) (sqdRadial P y ε) θ₀ =
      m - Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace P
        (Metric.nearestPointProj P (y + radialBoundary P y ε θ₀ • (θ₀ : E))))) := by
  set z₀ := Metric.nearestPointProj P (y + radialBoundary P y ε θ₀ • (θ₀ : E))
  set L := vectorSpan ℝ (Convex.minimalFace P z₀)
  let φ := extChartAt (𝓡 m) θ₀ ∘ sphereLocalParam θ₀
  let g := sqdRadial P y ε ∘ (extChartAt (𝓡 m) θ₀).symm
  let h := sqdHomog P y ε ∘ ((↑) : Metric.sphere (0 : E) 1 → E) ∘ sphereLocalParam θ₀
  obtain ⟨_, _, _, hrank_pos, hrank_neg, _, hpos_def, hneg_def⟩ :=
    sphereLocalParam_hessian_splitting hP hy hε hθ₀
  have hinv_φ := isInvertible_fderiv_extChartAt_comp_sphereLocalParam (m := m) θ₀
  obtain ⟨eΦ, heΦ⟩ := hinv_φ
  let eΦ' : (ℝ ∙ (θ₀ : E))ᗮ ≃L[ℝ] TangentSpace (𝓡 m) θ₀ := eΦ
  have hev_src : ∀ᶠ v in 𝓝 (0 : (ℝ ∙ (θ₀ : E))ᗮ),
      sphereLocalParam θ₀ v ∈ (extChartAt (𝓡 m) θ₀).source :=
    (tendsto_subtype_rng.mpr (contDiffAt_coe_sphereLocalParam θ₀).continuousAt).eventually
      (by simpa [sphereLocalParam_zero] using
        (isOpen_extChartAt_source (I := 𝓡 m) θ₀).mem_nhds (mem_extChartAt_source θ₀))
  have hgφ : g ∘ φ =ᶠ[𝓝 (0 : (ℝ ∙ (θ₀ : E))ᗮ)] h := by
    filter_upwards [hev_src] with v hv
    dsimp only [Function.comp_apply, g, φ, h]
    rw [(extChartAt (𝓡 m) θ₀).left_inv hv, sqdHomog_coe_sphere]
  have hφ0 : φ 0 = extChartAt (𝓡 m) θ₀ θ₀ := by simp [φ]
  have hsqd_md := contMDiffAt_sqdRadial_of_isGeneric hP hy hε hθ₀
  have hg_cd : ContDiffAt ℝ 2 g (φ 0) := by
    rw [hφ0]
    exact (TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.mp hsqd_md).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hφ_cd : ContDiffAt ℝ 2 φ 0 :=
    (contDiffAt_extChartAt_comp_sphereLocalParam θ₀).of_le (WithTop.coe_le_coe.mpr le_top)
  have hg0 : fderiv ℝ g (φ 0) = 0 := by
    rw [hφ0]; exact TauCeti.fderiv_comp_extChartAt_symm_eq_zero_of_mem_criticalPoints hθ₀
  have hquad_pull (v : (ℝ ∙ (θ₀ : E))ᗮ) :
      TauCeti.criticalHessian (𝓡 m) (sqdRadial P y ε) θ₀ (eΦ' v) (eΦ' v) =
        TauCeti.hessianQuadraticForm h 0 v := by
    have h1 := TauCeti.hessianQuadraticForm_comp hg_cd hφ_cd hg0
    have h2 := TauCeti.hessianQuadraticForm_congr_of_eventuallyEq hgφ
    have h4 := congrArg (fun Q : QuadraticForm ℝ (ℝ ∙ (θ₀ : E))ᗮ ↦ Q v) (h2.symm.trans h1)
    change TauCeti.hessianQuadraticForm h 0 v =
      TauCeti.hessianQuadraticForm g (φ 0) ((fderiv ℝ φ 0) v) at h4
    rw [← heΦ, hφ0] at h4
    change TauCeti.hessianQuadraticForm h 0 v =
      TauCeti.hessianQuadraticForm (sqdRadial P y ε ∘ (extChartAt (𝓡 m) θ₀).symm)
        (extChartAt (𝓡 m) θ₀ θ₀) (eΦ' v) at h4
    rw [← TauCeti.criticalHessian_apply_self] at h4
    exact h4.symm
  let Upos : Submodule ℝ (TangentSpace (𝓡 m) θ₀) :=
    (L.comap (ℝ ∙ (θ₀ : E))ᗮ.subtype).map eΦ'.toLinearMap
  let Uneg : Submodule ℝ (TangentSpace (𝓡 m) θ₀) :=
    (Lᗮ.comap (ℝ ∙ (θ₀ : E))ᗮ.subtype).map eΦ'.toLinearMap
  have hUpos_def : ((TauCeti.criticalHessian (𝓡 m)
      (sqdRadial P y ε) θ₀).toBilinForm.toQuadraticMap.restrict Upos).PosDef := by
    rintro ⟨u, hu⟩ hu0
    rcases hu with ⟨v, hv, rfl⟩
    have hv0 : v ≠ 0 := fun h0 ↦ hu0 (Subtype.ext (show (eΦ' v : TangentSpace (𝓡 m) θ₀) = 0 by
      rw [h0, map_zero]))
    change 0 < TauCeti.criticalHessian (𝓡 m) (sqdRadial P y ε) θ₀ (eΦ' v) (eΦ' v)
    rw [hquad_pull v]
    exact hpos_def v hv hv0
  have hUneg_def : ((-(TauCeti.criticalHessian (𝓡 m)
      (sqdRadial P y ε) θ₀).toBilinForm.toQuadraticMap).restrict Uneg).PosDef := by
    rintro ⟨u, hu⟩ hu0
    rcases hu with ⟨v, hv, rfl⟩
    have hv0 : v ≠ 0 := fun h0 ↦ hu0 (Subtype.ext (show (eΦ' v : TangentSpace (𝓡 m) θ₀) = 0 by
      rw [h0, map_zero]))
    change 0 < -TauCeti.criticalHessian (𝓡 m) (sqdRadial P y ε) θ₀ (eΦ' v) (eΦ' v)
    rw [hquad_pull v]
    exact hneg_def v hv hv0
  have hle_idx := TauCeti.finrank_le_manifoldMorseIndex_of_negDef_criticalHessian hUneg_def
  have hidx_le := TauCeti.finrank_add_manifoldMorseIndex_le_of_posDef_criticalHessian hUpos_def
  have hrank_Upos : Module.finrank ℝ Upos = Module.finrank ℝ L := by
    rw [← hrank_pos]; exact LinearEquiv.finrank_map_eq eΦ'.toLinearEquiv _
  have hrank_Uneg : Module.finrank ℝ Uneg = m - Module.finrank ℝ L := by
    rw [← hrank_neg]; exact LinearEquiv.finrank_map_eq eΦ'.toLinearEquiv _
  rw [hrank_Uneg] at hle_idx
  rw [hrank_Upos, finrank_euclideanSpace_fin] at hidx_le
  omega

end SphereParamAndMorseIndex

section EuclideanMorseIndexAndCounts

/-- **Exact Morse index formula**: for a convex polytope $P \subset \mathbb{R}^{m+1}$, a generic
interior point $y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$, and $\varepsilon > 0$, every
critical point $\theta_0 \in S^m$ of `sqdRadial P y ε` has Morse index equal to
`morseIndexOfFace (m + 1) F` ($m - \dim F$), where $F$ is the minimal face containing
$z_0 = \pi_P(y + r(\theta_0)\theta_0)$. -/
theorem manifoldMorseIndex_sqdRadial_eq {m : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ interior P \ bifurcationSet P)
    {ε : ℝ} (hε : 0 < ε) {θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
    (hθ₀ : θ₀ ∈ TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε)) :
    TauCeti.manifoldMorseIndex (𝓡 m) (sqdRadial P y ε) θ₀ =
      morseIndexOfFace (m + 1) (Convex.minimalFace P
        (Metric.nearestPointProj P (y + radialBoundary P y ε θ₀ • (θ₀ : _)))) := by
  let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  rw [manifoldMorseIndex_sqdRadial_eq_sub hP hy hε hθ₀, morseIndexOfFace_def]
  simp only [Nat.add_sub_cancel]

/-- **Critical-point index count identity**: for a convex polytope $P \subset \mathbb{R}^{m+1}$,
generic $y \in \mathrm{int}(P) \setminus \mathcal{B}(P)$, and $\varepsilon > 0$,
`criticalCountOfIndex P y i` equals the number of critical points of `sqdRadial P y ε` on $S^m$
having manifold Morse index `i`. -/
theorem criticalCountOfIndex_eq_ncard_criticalPoints_manifoldMorseIndex {m : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ interior P \ bifurcationSet P)
    {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    criticalCountOfIndex P y i =
      {θ ∈ TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε) |
        TauCeti.manifoldMorseIndex (𝓡 m) (sqdRadial P y ε) θ = i}.ncard := by
  let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  classical
  let e := normalBasesCriticalPointsEquiv (m := m) hP.isCompact hP.convex hy.1 hε
  rw [criticalCountOfIndex_def, criticalBasesOfIndex_def]
  let f : EuclideanSpace ℝ (Fin (m + 1)) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    fun z ↦ if hz : z ∈ normalBases P y then (e ⟨z, hz⟩).1 else
      ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  refine Set.BijOn.ncard_eq (f := f) ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun θ hθ ↦ ?_⟩
  · have hzb : z ∈ normalBases P y := hz.1
    have hθ_mem : (e ⟨z, hzb⟩).1 ∈ TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε) :=
      (e ⟨z, hzb⟩).2
    have hsymm : (e.symm (e ⟨z, hzb⟩) : EuclideanSpace ℝ (Fin (m + 1))) = z :=
      congrArg Subtype.val (e.left_inv ⟨z, hzb⟩)
    refine ⟨?_, ?_⟩
    · dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true hzb)]
      exact hθ_mem
    · dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true hzb), manifoldMorseIndex_sqdRadial_eq hP hy hε hθ_mem]
      have hz_eq : Metric.nearestPointProj P
          (y + radialBoundary P y ε (e ⟨z, hzb⟩).1 • ((e ⟨z, hzb⟩).1 : _)) = z := by
        rw [← normalBasesCriticalPointsEquiv_symm_apply hP.isCompact hP.convex hy.1 hε
          (e ⟨z, hzb⟩)]
        exact hsymm
      rw [hz_eq]
      exact hz.2
  · dsimp only [f] at heq
    rw [dite_eq_left_of_eq_true (eq_true hz₁.1),
      dite_eq_left_of_eq_true (eq_true hz₂.1)] at heq
    exact congrArg Subtype.val (e.injective (Subtype.ext heq))
  · refine ⟨(e.symm ⟨θ, hθ.1⟩ : EuclideanSpace ℝ (Fin (m + 1))), ⟨(e.symm ⟨θ, hθ.1⟩).2, ?_⟩, ?_⟩
    · rw [normalBasesCriticalPointsEquiv_symm_apply,
        ← manifoldMorseIndex_sqdRadial_eq hP hy hε hθ.1]
      exact hθ.2
    · dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true (e.symm ⟨θ, hθ.1⟩).2)]
      exact congrArg Subtype.val (e.right_inv ⟨θ, hθ.1⟩)

/-- **Extended critical-point index count identity**:
`TauCeti.criticalCount (𝓡 m) (sqdRadial P y ε) i` equals `(criticalCountOfIndex P y i : ℕ∞)`. -/
theorem criticalCount_sqdRadial_eq_criticalCountOfIndex {m : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ interior P \ bifurcationSet P)
    {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    TauCeti.criticalCount (𝓡 m) (sqdRadial P y ε) i = (criticalCountOfIndex P y i : ℕ∞) := by
  let _ := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  let e := normalBasesCriticalPointsEquiv (m := m) hP.isCompact hP.convex hy.1 hε
  have hfin_nb : (normalBases P y).Finite := finite_normalBases hP hy.1
  have hfin_crit : (TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε)).Finite := by
    have himg : TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε) =
        Set.range (fun z : normalBases P y ↦ (e z).1) := by
      ext θ
      refine ⟨fun hθ ↦ ⟨e.symm ⟨θ, hθ⟩, congrArg Subtype.val (e.right_inv ⟨θ, hθ⟩)⟩, ?_⟩
      rintro ⟨z, rfl⟩
      exact (e z).2
    rw [himg]
    have : Finite (normalBases P y) := hfin_nb.to_subtype
    exact Set.finite_range _
  have hfin_sub : {θ ∈ TauCeti.criticalPoints (𝓡 m) (sqdRadial P y ε) |
      TauCeti.manifoldMorseIndex (𝓡 m) (sqdRadial P y ε) θ = i}.Finite :=
    hfin_crit.subset fun _ h ↦ h.1
  rw [TauCeti.criticalCount_def, hfin_sub.encard_eq_coe_toFinset_card,
    criticalCountOfIndex_eq_ncard_criticalPoints_manifoldMorseIndex hP hy hε i,
    Set.ncard_eq_toFinset_card _ hfin_sub]

end EuclideanMorseIndexAndCounts

end Papers.arxiv_2406_01773
