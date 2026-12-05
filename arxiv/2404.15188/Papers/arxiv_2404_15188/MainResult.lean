module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Myroshnychenko, K. Tatarko, V. Yaskin,
   "Answers to questions of Grünbaum and Loewner", arXiv:2404.15188,
   https://arxiv.org/abs/2404.15188, DOI: https://doi.org/10.1016/j.aim.2024.110081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15188.GrunbaumExistence
public import Papers.arxiv_2404_15188.PerturbationFamily

import PaperLib.Geometry.Convex.Tomography.SphericalAverage
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Main Result: Unique Barycentric Section for $n \ge 5$ and Negative Answer to Grünbaum's Problem

Formalizes Section 4 (completion of Theorem 3, `\label{MainThm}`) and its consequences for
Grünbaum's problem and Loewner's minimum in dimension $n \ge 5$ (`arXiv:2404.15188`) under standard
Lean axioms:

1. **Hyperplane section centroid formula and sign analysis**:
   `sectionCentroid_inner_perturbedConvexBody_eq`,
   `sectionCentroid_perturbedConvexBody_poles_eq_zero`,
   `sectionCentroid_perturbedConvexBody_inner_pos`, and
   `sectionCentroid_perturbedConvexBody_sign`.
2. **Taylor remainder and balancing functional**:
   `taylorR` (homogeneity, evenness, smoothness on `ℝⁿ \ {0}`, and the exact radial difference
   identity), `balFun` (`balFun_eq_spatial` via `spherical_parseval_same_deg`, joint continuity on
   `[0, 1] × [0, α]`, opposite endpoint signs at `(0, 0)` and `(1, 0)`, and the body barycenter
   identity `barycenter_inner_perturbedConvexBody_eq`).
3. **Headline theorems (`n ≥ 5`)**:
   `mainThm`, `exists_convexBody_loewnerSectionCount_eq_one`, `loewnerMin_eq_one`, and
   `not_grunbaumProblem`.

## Main declarations

- `Papers.arxiv_2404_15188.sectionCentroid_inner_perturbedConvexBody_eq`
- `Papers.arxiv_2404_15188.sectionCentroid_perturbedConvexBody_poles_eq_zero`
- `Papers.arxiv_2404_15188.sectionCentroid_perturbedConvexBody_inner_pos`
- `Papers.arxiv_2404_15188.sectionCentroid_perturbedConvexBody_sign`
- `Papers.arxiv_2404_15188.taylorR`, `Papers.arxiv_2404_15188.contDiffOn_taylorR`
- `Papers.arxiv_2404_15188.balFun`, `Papers.arxiv_2404_15188.balFun_eq_spatial`,
  `Papers.arxiv_2404_15188.continuousOn_balFun`,
  `Papers.arxiv_2404_15188.barycenter_inner_perturbedConvexBody_eq`
- `Papers.arxiv_2404_15188.mainThm`
- `Papers.arxiv_2404_15188.exists_convexBody_loewnerSectionCount_eq_one`
- `Papers.arxiv_2404_15188.loewnerMin_eq_one`
- `Papers.arxiv_2404_15188.not_grunbaumProblem`

## Source correspondence

`main.tex`:
- Section 1 (`Introduction`, lines 88–105): `loewnerMin_eq_one` ($\mu(n) = 1$ for $n \ge 5$) and
  `not_grunbaumProblem` (negative answer to Problem `\ref{GrunbaumProblem}` for $n \ge 5$).
- Section 4 (`Main result`, lines 202–208 `\label{MainThm}` and lines 302–355):
  `sectionCentroid_inner_perturbedConvexBody_eq`, `taylorR`, `balFun`,
  `barycenter_inner_perturbedConvexBody_eq`, `mainThm`,
  `exists_convexBody_loewnerSectionCount_eq_one`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology PaperLib
open scoped BigOperators ContDiff InnerProductSpace Real RealInnerProductSpace

namespace Papers.arxiv_2404_15188

/-! ### Private geometric and analytic helpers -/

private lemma sphere_mem_ne_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : x ≠ 0 := by
  intro h0
  rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hx
  norm_num at hx

private def poleAxisReflect {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun v ↦ -v + (2 * ⟪v, e⟫_ℝ) • e
      map_add' := fun u v ↦ by rw [inner_add_left, mul_add, add_smul, neg_add]; abel
      map_smul' := fun r v ↦ by
        simp only [RingHom.id_apply, real_inner_smul_left, smul_neg, smul_add, smul_smul]
        congr 2; ring }
  have hinv : ∀ v, f (f v) = v := fun v ↦ by
    change -(-v + (2 * ⟪v, e⟫_ℝ) • e) +
      (2 * ⟪-v + (2 * ⟪v, e⟫_ℝ) • e, e⟫_ℝ) • e = v
    rw [inner_add_left, inner_neg_left, real_inner_smul_left, hee, mul_one]
    have hcoeff : 2 * (-⟪v, e⟫_ℝ + 2 * ⟪v, e⟫_ℝ) = 2 * ⟪v, e⟫_ℝ := by ring
    rw [hcoeff, neg_add, neg_neg, add_assoc, neg_add_cancel, add_zero]
  have hnorm : ∀ v, ‖f v‖ = ‖v‖ := fun v ↦ by
    have hsq : ‖f v‖ ^ 2 = ‖v‖ ^ 2 := by
      change ‖-v + (2 * ⟪v, e⟫_ℝ) • e‖ ^ 2 = ‖v‖ ^ 2
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_add_left, inner_add_right, inner_add_right, inner_neg_left, inner_neg_right,
        inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm e v, hee]
      ring
    nlinarith [norm_nonneg (f v), norm_nonneg v]
  ⟨LinearEquiv.ofInvolutive f hinv, hnorm⟩

private lemma poleAxisReflect_apply {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    poleAxisReflect e he v = -v + (2 * ⟪v, e⟫_ℝ) • e := rfl

private lemma poleAxisReflect_self {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) :
    poleAxisReflect e he e = e := by
  have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [poleAxisReflect_apply, hee, mul_one, two_smul, neg_add_cancel_left]

private lemma integral_neg_toSphere {n : ℕ} (f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (-u)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := LinearIsometryEquiv.neg ℝ
  have hmap : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map T.unitSphereEquiv =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    rw [show (T.unitSphereEquiv : _ → _) = Subtype.map T (fun x hx ↦ by simpa using hx)
        from funext fun _ ↦ Subtype.ext (by simp),
      T.map_toSphere _, T.measurePreserving.map_eq]
  have hemb : MeasurableEmbedding T.unitSphereEquiv := by
    rw [show (T.unitSphereEquiv : _ → _) = (T.unitSphereIsometryEquiv.toHomeomorph : _ → _)
        from funext fun _ ↦ Subtype.ext (by simp)]
    exact T.unitSphereIsometryEquiv.toHomeomorph.measurableEmbedding
  have hrew : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ f (-u)) =
      fun u ↦ f (T.unitSphereEquiv u) := by
    ext u; congr 1; apply Subtype.ext
    rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]; rfl
  nth_rw 2 [← hmap]; rw [hemb.integral_map, hrew]

private lemma contDiffOn_sphere_continuous {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ) :
    Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ f u.1) :=
  hf.continuousOn.comp_continuous continuous_subtype_val fun u ↦ sphere_mem_ne_zero u.2

private lemma integrable_toSphere_of_continuous {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f) :
    Integrable f (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma bodyMInvGauge_triple {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ (⊤ : ℕ∞) (bodyMInvGauge n hn a) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ ∧
    (∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      bodyMInvGauge n hn a (t • x) = t ^ (-1 : ℝ) * bodyMInvGauge n hn a x) ∧
    (∀ x, bodyMInvGauge n hn a (-x) = bodyMInvGauge n hn a x) :=
  ⟨contDiffOn_bodyMInvGauge n hn ha,
   fun t ht x hx ↦ by rw [bodyMInvGauge_smul_pos n hn ha ht hx, Real.rpow_neg_one],
   bodyMInvGauge_neg n hn a⟩

private lemma gLam_triple {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (cG lam : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (gLam e cG lam) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ ∧
    (∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      gLam e cG lam (t • x) = t ^ (-1 : ℝ) * gLam e cG lam x) ∧
    (∀ x, gLam e cG lam (-x) = gLam e cG lam x) :=
  ⟨contDiffOn_gLam he cG lam, fun _ ht _ hx ↦ gLam_smul_pos e cG lam ht hx, gLam_neg e cG lam⟩

/-! ### 1. Section centroid formula and sign analysis for `K_{λ, ε}` -/

/-- Exact evaluation of the `eₙ`-component of the `(n - 1)`-dimensional centroid of central
hyperplane sections `K_{λ, ε} ∩ ξ⊥` (`main.tex` lines 302–311). -/
theorem sectionCentroid_inner_perturbedConvexBody_eq {n : ℕ} {hn5 : 5 ≤ n}
    (S : PerturbSetup n hn5) {lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hε : ε ∈ Set.Icc (0 : ℝ) S.α) (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    let hn1 : 1 ≤ n := by omega
    let K : Set (EuclideanSpace ℝ (Fin n)) :=
      (perturbedConvexBody S hlam hε : ConvexBody (EuclideanSpace ℝ (Fin n)))
    μHE[n - 1].real (Convex.hyperplaneSection ξ.1 K) *
        ⟪sectionCentroid (n - 1) (Convex.hyperplaneSection ξ.1 K), axisVec n hn1⟫_ℝ =
      (ε * (2 * Real.pi) ^ n / (Real.pi * (n : ℝ))) * gLam (axisVec n hn1) S.cG lam ξ.1 := by
  intro hn1 K
  have : NeZero n := ⟨by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  set e := axisVec n hn1
  have he : ‖e‖ = 1 := norm_axisVec n hn1
  let hK_body := perturbedConvexBody S hlam hε
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K :=
    zero_mem_interior_perturbedConvexBody S hlam hε
  have hstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin n)) K :=
    hK_body.convex.starConvex (interior_subset h0_int)
  have hdim2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    simpa [finrank_euclideanSpace_fin] using hn2
  have hpol := hyperplaneSection_centroid_inner_eq_polar hdim2 hK_body.isCompact hstar ξ e
  simp only [finrank_euclideanSpace_fin] at hpol
  let f₁ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun u ↦ ⟪u.1, e⟫_ℝ * bodyMInvGauge n hn1 S.a u.1 ^ n
  let g_lam := gLam e S.cG lam
  let G := homogFourier g_lam
  let f₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := fun u ↦ G u.1
  obtain ⟨hg_smooth, hg_hom, hg_even⟩ := gLam_triple he S.cG lam
  have hG_smooth : ContDiffOn ℝ (⊤ : ℕ∞) G {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    contDiffOn_homogFourier (by linarith) hg_smooth hg_hom
  have hG_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      G (t • x) = t ^ (-(n : ℝ) + 1) * G x :=
    fun t ht x hx ↦ homogFourier_smul_pos (k := 1) (by linarith) hg_smooth hg_hom ht hx
  have hG_even : ∀ x, G (-x) = G x :=
    homogFourier_neg_arg_of_even (by linarith) hg_smooth hg_hom hg_even
  have hf₁_cont : Continuous f₁ :=
    (continuous_subtype_val.inner continuous_const).mul
      ((contDiffOn_sphere_continuous (contDiffOn_bodyMInvGauge n hn1 S.ha_pos)).pow n)
  have hf₂_cont : Continuous f₂ := contDiffOn_sphere_continuous hG_smooth
  have hint_rew :
      (∫ v : sphere (0 : (ℝ ∙ ξ.1)ᗮ) 1,
        ⟪(v.1 : EuclideanSpace ℝ (Fin n)), e⟫_ℝ *
          Convex.radialFun K (v.1 : EuclideanSpace ℝ (Fin n)) ^ n
          ∂(volume : Measure (ℝ ∙ ξ.1)ᗮ).toSphere) =
      Convex.funkTransform (fun u ↦ f₁ u + ε * f₂ u) ξ := by
    rw [Convex.funkTransform_def]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    set u := Convex.orthoSphereIncl ξ v
    have hu_coe : (u : EuclideanSpace ℝ (Fin n)) = (v.1 : EuclideanSpace ℝ (Fin n)) :=
      Convex.coe_orthoSphereIncl ξ v
    have hu_ne : (u : EuclideanSpace ℝ (Fin n)) ≠ 0 := sphere_mem_ne_zero u.2
    rw [← hu_coe, radialFun_perturbedConvexBody_pow_n S hlam hε hu_ne, mul_add]
    congr 1
    dsimp only [f₂, G, g_lam]
    rw [← inner_mul_phiLam hn2 he S.cG lam hu_ne]
    ring
  have hf₁_odd : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f₁ (-u) = -f₁ u := fun u ↦ by
    dsimp only [f₁]
    change ⟪-u.1, e⟫_ℝ * bodyMInvGauge n hn1 S.a (-u.1) ^ n = _
    rw [inner_neg_left, bodyMInvGauge_neg]
    ring
  have hf₁_zero : Convex.funkTransform f₁ ξ = 0 := Convex.funkTransform_eq_zero_of_odd hf₁_odd ξ
  have hFR := homogFourier_even_neg_sub_one_eq_pi_mul_funkTransform hn2 hG_smooth hG_hom hG_even ξ
  have hinv := homogFourier_homogFourier_of_even (n := n) (k := 1) zero_lt_one (by linarith)
    hg_smooth hg_hom hg_even (sphere_mem_ne_zero ξ.2)
  have hf₂_val : Convex.funkTransform f₂ ξ = Real.pi⁻¹ * ((2 * Real.pi) ^ n * g_lam ξ.1) := by
    have hmul : Real.pi * Convex.funkTransform f₂ ξ = (2 * Real.pi) ^ n * g_lam ξ.1 :=
      hFR.symm.trans hinv
    calc Convex.funkTransform f₂ ξ = Real.pi⁻¹ * (Real.pi * Convex.funkTransform f₂ ξ) := by
          field_simp [Real.pi_pos.ne']
      _ = Real.pi⁻¹ * ((2 * Real.pi) ^ n * g_lam ξ.1) := by rw [hmul]
  have hf₂_mul_cont : Continuous (fun u ↦ ε * f₂ u) := continuous_const.mul hf₂_cont
  rw [hpol, hint_rew, Convex.funkTransform_add hf₁_cont hf₂_mul_cont ξ,
    hf₁_zero, zero_add, Convex.funkTransform_const_mul ε f₂ ξ, hf₂_val]
  ring

/-- At the polar directions `ξ = ±eₙ`, the hyperplane section `K_{λ, ε} ∩ ξ⊥` is origin-symmetric
by rotational invariance about `eₙ`, hence its centroid is `0`. -/
theorem sectionCentroid_perturbedConvexBody_poles_eq_zero {n : ℕ} {hn5 : 5 ≤ n}
    (S : PerturbSetup n hn5) {lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hε : ε ∈ Set.Icc (0 : ℝ) S.α) {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ = axisVec n (by omega) ∨ ξ = -axisVec n (by omega)) :
    let K : Set (EuclideanSpace ℝ (Fin n)) :=
      (perturbedConvexBody S hlam hε : ConvexBody (EuclideanSpace ℝ (Fin n)))
    sectionCentroid (n - 1) (Convex.hyperplaneSection ξ K) = 0 := by
  intro K
  have hn1 : 1 ≤ n := by omega
  set e := axisVec n hn1
  have he : ‖e‖ = 1 := norm_axisVec n hn1
  let R := poleAxisReflect e he
  have hRe : R e = e := poleAxisReflect_self e he
  have hRK : R '' K = K := perturbedConvexBody_rot_inv S hlam hε R hRe
  refine sectionCentroid_eq_zero_of_neg_eq (n - 1) ?_
  have hsym : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∈ Convex.hyperplaneSection ξ K → -x ∈ Convex.hyperplaneSection ξ K := by
    intro x hx
    rw [Convex.mem_hyperplaneSection_iff] at hx ⊢
    have hxe : ⟪x, e⟫_ℝ = 0 := by
      have hsub : x ∈ (ℝ ∙ ξ)ᗮ := hx.2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hsub
      rcases hξ with rfl | rfl
      · exact hsub
      · rw [inner_neg_right, neg_eq_zero] at hsub; exact hsub
    have hRx : R x = -x := by
      rw [poleAxisReflect_apply, hxe, mul_zero, zero_smul, add_zero]
    refine ⟨?_, Submodule.neg_mem _ hx.2⟩
    rw [← hRx, ← hRK]
    exact mem_image_of_mem R hx.1
  ext x
  rw [Set.mem_neg]
  exact ⟨fun hx ↦ by simpa using hsym (-x) hx, fun hx ↦ hsym x hx⟩

/-- For `λ ∈ (0, 1]` and `ε ∈ (0, α]`, every central hyperplane section centroid of `K_{λ, ε}`
has nonnegative `eₙ`-component, vanishing if and only if `ξ = ±eₙ`. -/
theorem sectionCentroid_perturbedConvexBody_inner_pos {n : ℕ} {hn5 : 5 ≤ n}
    (S : PerturbSetup n hn5) {lam ε : ℝ} (hlam : lam ∈ Set.Ioc (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioc (0 : ℝ) S.α) (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    let hn1 : 1 ≤ n := by omega
    let e := axisVec n hn1
    let K : Set (EuclideanSpace ℝ (Fin n)) :=
      (perturbedConvexBody S ⟨hlam.1.le, hlam.2⟩ ⟨hε.1.le, hε.2⟩ :
        ConvexBody (EuclideanSpace ℝ (Fin n)))
    0 ≤ ⟪sectionCentroid (n - 1) (Convex.hyperplaneSection ξ.1 K), e⟫_ℝ ∧
      (⟪sectionCentroid (n - 1) (Convex.hyperplaneSection ξ.1 K), e⟫_ℝ = 0 ↔
        ξ.1 = e ∨ ξ.1 = -e) := by
  intro hn1 e K
  have : NeZero n := ⟨by omega⟩
  have he : ‖e‖ = 1 := norm_axisVec n hn1
  have hlam_cc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2⟩
  have hε_cc : ε ∈ Set.Icc (0 : ℝ) S.α := ⟨hε.1.le, hε.2⟩
  let hK_body := perturbedConvexBody S hlam_cc hε_cc
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K :=
    zero_mem_interior_perturbedConvexBody S hlam_cc hε_cc
  have hdimW : Module.finrank ℝ (ℝ ∙ ξ.1)ᗮ = n - 1 := by
    simpa [finrank_euclideanSpace_fin] using finrank_orthogonal_unitSphere ξ
  have hvol_pos : 0 < μHE[n - 1].real (Convex.hyperplaneSection ξ.1 K) := by
    rw [Convex.hyperplaneSection_def]
    exact euclideanHausdorffMeasure_real_inter_submodule_pos hdimW hK_body.isCompact
      hK_body.convex h0_int
  have heq := sectionCentroid_inner_perturbedConvexBody_eq S hlam_cc hε_cc ξ
  change μHE[n - 1].real (Convex.hyperplaneSection ξ.1 K) *
      ⟪sectionCentroid (n - 1) (Convex.hyperplaneSection ξ.1 K), e⟫_ℝ =
    (ε * (2 * Real.pi) ^ n / (Real.pi * (n : ℝ))) * gLam e S.cG lam ξ.1 at heq
  have hC_pos : 0 < ε * (2 * Real.pi) ^ n / (Real.pi * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hε_pos : 0 < ε := hε.1
    positivity
  have hg_nonneg : 0 ≤ gLam e S.cG lam ξ.1 := by
    by_cases hpol : ξ.1 = e ∨ ξ.1 = -e
    · rcases hpol with h1 | h1 <;>
        simp [h1, gLam_pole_eq_zero he S.cG lam, gLam_neg_pole_eq_zero he S.cG lam]
    · push Not at hpol
      exact (gLam_pos_of_mem_sphere he S.cG hlam ξ.2 hpol.1 hpol.2).le
  have hnn : 0 ≤ ⟪sectionCentroid (n - 1) (Convex.hyperplaneSection ξ.1 K), e⟫_ℝ := by
    have hprod_nn : 0 ≤ μHE[n - 1].real (Convex.hyperplaneSection ξ.1 K) *
        ⟪sectionCentroid (n - 1) (Convex.hyperplaneSection ξ.1 K), e⟫_ℝ := by
      rw [heq]; exact mul_nonneg hC_pos.le hg_nonneg
    exact nonneg_of_mul_nonneg_right hprod_nn hvol_pos
  refine ⟨hnn, ⟨fun h0 ↦ ?_, fun hpol ↦ ?_⟩⟩
  · by_contra hne
    push Not at hne
    have hg_pos := gLam_pos_of_mem_sphere he S.cG hlam ξ.2 hne.1 hne.2
    rw [h0, mul_zero] at heq
    have hpos : 0 < (ε * (2 * Real.pi) ^ n / (Real.pi * (n : ℝ))) * gLam e S.cG lam ξ.1 :=
      mul_pos hC_pos hg_pos
    linarith
  · have hc0 := sectionCentroid_perturbedConvexBody_poles_eq_zero S hlam_cc hε_cc hpol
    change sectionCentroid (n - 1) (Convex.hyperplaneSection ξ.1 K) = 0 at hc0
    rw [hc0, inner_zero_left]

/-- Exact vanishing characterization of the section centroid for `λ ∈ (0, 1]` and `ε ∈ (0, α]`:
`c(K_{λ, ε} ∩ ξ⊥) = 0 ↔ ξ = ±eₙ`. -/
theorem sectionCentroid_perturbedConvexBody_sign {n : ℕ} {hn5 : 5 ≤ n}
    (S : PerturbSetup n hn5) {lam ε : ℝ} (hlam : lam ∈ Set.Ioc (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioc (0 : ℝ) S.α) (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    let hn1 : 1 ≤ n := by omega
    let e := axisVec n hn1
    let K : Set (EuclideanSpace ℝ (Fin n)) :=
      (perturbedConvexBody S ⟨hlam.1.le, hlam.2⟩ ⟨hε.1.le, hε.2⟩ :
        ConvexBody (EuclideanSpace ℝ (Fin n)))
    sectionCentroid (n - 1) (Convex.hyperplaneSection ξ.1 K) = 0 ↔ ξ.1 = e ∨ ξ.1 = -e := by
  intro hn1 e K
  constructor
  · intro hc0
    have hin : ⟪sectionCentroid (n - 1) (Convex.hyperplaneSection ξ.1 K), e⟫_ℝ = 0 := by
      rw [hc0, inner_zero_left]
    exact (sectionCentroid_perturbedConvexBody_inner_pos S hlam hε ξ).2.mp hin
  · intro hpol
    exact sectionCentroid_perturbedConvexBody_poles_eq_zero S
      ⟨hlam.1.le, hlam.2⟩ ⟨hε.1.le, hε.2⟩ hpol

/-! ### 2. Taylor remainder `taylorR` and balancing functional `balFun` -/

/-- Exact third-order Taylor remainder `R(x)` for `(ρ_K(x)^{n+1} - ρ_K(-x)^{n+1})`, defined on
`ℝⁿ \ {0}` so as to be `(-1)`-homogeneous, even, smooth, and continuous in `(λ, ε)`
(`main.tex` lines 322–328). -/
def taylorR {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5) (lam ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then 0 else
    let hn1 : 1 ≤ n := by omega
    let e := axisVec n hn1
    let ρM := bodyMInvGauge n hn1 S.a x
    ((n : ℝ) / (2 * ((n : ℝ) + 1))) * ρM ^ (1 - 2 * (n : ℝ)) * (phiLam e S.cG lam x) ^ 2 *
      oddPowerRemainder (((n : ℝ) + 1) / (n : ℝ))
        (ε * phiLam e S.cG lam x * ρM ^ (-(n : ℝ)))

/-- Definitional unfolding of `taylorR`. -/
theorem taylorR_def {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5) (lam ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    taylorR S lam ε x = if x = 0 then 0 else
      let hn1 : 1 ≤ n := by omega
      let e := axisVec n hn1
      let ρM := bodyMInvGauge n hn1 S.a x
      ((n : ℝ) / (2 * ((n : ℝ) + 1))) * ρM ^ (1 - 2 * (n : ℝ)) * (phiLam e S.cG lam x) ^ 2 *
        oddPowerRemainder (((n : ℝ) + 1) / (n : ℝ))
          (ε * phiLam e S.cG lam x * ρM ^ (-(n : ℝ))) := by rfl

@[simp]
theorem taylorR_zero {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5) (lam ε : ℝ) :
    taylorR S lam ε 0 = 0 := by simp [taylorR_def]

theorem taylorR_of_ne_zero {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5) (lam ε : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    taylorR S lam ε x =
      ((n : ℝ) / (2 * ((n : ℝ) + 1))) *
        (bodyMInvGauge n (by omega) S.a x) ^ (1 - 2 * (n : ℝ)) *
        (phiLam (axisVec n (by omega)) S.cG lam x) ^ 2 *
        oddPowerRemainder (((n : ℝ) + 1) / (n : ℝ))
          (ε * phiLam (axisVec n (by omega)) S.cG lam x *
            (bodyMInvGauge n (by omega) S.a x) ^ (-(n : ℝ))) := by
  rw [taylorR_def, ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]

theorem taylorR_neg {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5) (lam ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    taylorR S lam ε (-x) = taylorR S lam ε x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have he : ‖axisVec n hn1‖ = 1 := norm_axisVec n hn1
    rw [taylorR_of_ne_zero S lam ε hnx, taylorR_of_ne_zero S lam ε hx,
      bodyMInvGauge_neg, phiLam_neg hn2 he, neg_sq, mul_neg, neg_mul, oddPowerRemainder_neg]

theorem taylorR_smul_pos {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5) (lam ε : ℝ)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    taylorR S lam ε (t • x) = t ^ (-1 : ℝ) * taylorR S lam ε x := by
  have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  set e := axisVec n hn1
  have he : ‖e‖ = 1 := norm_axisVec n hn1
  set ρM := bodyMInvGauge n hn1 S.a x
  have hρM_pos : 0 < ρM := bodyMInvGauge_pos hn5 S.ha_pos S.ha_half hx
  have hpow_n : (t⁻¹ * ρM) ^ (-(n : ℝ)) = t ^ (n : ℝ) * ρM ^ (-(n : ℝ)) := by
    rw [Real.mul_rpow (inv_nonneg.mpr ht.le) hρM_pos.le,
      ← Real.rpow_neg_one t, ← Real.rpow_mul ht.le, neg_one_mul, neg_neg]
  have harg : ε * phiLam e S.cG lam (t • x) * (bodyMInvGauge n hn1 S.a (t • x)) ^ (-(n : ℝ)) =
      ε * phiLam e S.cG lam x * ρM ^ (-(n : ℝ)) := by
    rw [phiLam_smul_pos hn2 he S.cG lam ht hx, bodyMInvGauge_smul_pos n hn1 S.ha_pos ht hx, hpow_n]
    have hcancel : t ^ (-(n : ℝ)) * t ^ (n : ℝ) = 1 := by
      rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
    calc ε * (t ^ (-(n : ℝ)) * phiLam e S.cG lam x) * (t ^ (n : ℝ) * ρM ^ (-(n : ℝ)))
        = (t ^ (-(n : ℝ)) * t ^ (n : ℝ)) * (ε * phiLam e S.cG lam x * ρM ^ (-(n : ℝ))) := by ring
      _ = ε * phiLam e S.cG lam x * ρM ^ (-(n : ℝ)) := by rw [hcancel, one_mul]
  have hpref : (t⁻¹ * ρM) ^ (1 - 2 * (n : ℝ)) * (t ^ (-(n : ℝ)) * phiLam e S.cG lam x) ^ 2 =
      t ^ (-1 : ℝ) * (ρM ^ (1 - 2 * (n : ℝ)) * (phiLam e S.cG lam x) ^ 2) := by
    rw [Real.mul_rpow (inv_nonneg.mpr ht.le) hρM_pos.le,
      ← Real.rpow_neg_one t, ← Real.rpow_mul ht.le,
      mul_pow, ← Real.rpow_natCast (t ^ (-(n : ℝ))) 2, ← Real.rpow_mul ht.le]
    have hcomb : t ^ ((-1 : ℝ) * (1 - 2 * (n : ℝ))) * t ^ (-(n : ℝ) * ((2 : ℕ) : ℝ)) =
        t ^ (-1 : ℝ) := by
      rw [← Real.rpow_add ht]
      congr 1
      norm_num
      ring
    calc (t ^ ((-1 : ℝ) * (1 - 2 * (n : ℝ))) * ρM ^ (1 - 2 * (n : ℝ))) *
          (t ^ (-(n : ℝ) * ((2 : ℕ) : ℝ)) * (phiLam e S.cG lam x) ^ 2)
        = (t ^ ((-1 : ℝ) * (1 - 2 * (n : ℝ))) * t ^ (-(n : ℝ) * ((2 : ℕ) : ℝ))) *
            (ρM ^ (1 - 2 * (n : ℝ)) * (phiLam e S.cG lam x) ^ 2) := by ring
      _ = t ^ (-1 : ℝ) * (ρM ^ (1 - 2 * (n : ℝ)) * (phiLam e S.cG lam x) ^ 2) := by rw [hcomb]
  rw [taylorR_of_ne_zero S lam ε htx, taylorR_of_ne_zero S lam ε hx, harg,
    bodyMInvGauge_smul_pos n hn1 S.ha_pos ht hx, phiLam_smul_pos hn2 he S.cG lam ht hx]
  calc ((n : ℝ) / (2 * ((n : ℝ) + 1))) * (t⁻¹ * ρM) ^ (1 - 2 * (n : ℝ)) *
        (t ^ (-(n : ℝ)) * phiLam e S.cG lam x) ^ 2 *
        oddPowerRemainder (((n : ℝ) + 1) / (n : ℝ)) (ε * phiLam e S.cG lam x * ρM ^ (-(n : ℝ)))
      = ((n : ℝ) / (2 * ((n : ℝ) + 1))) *
          ((t⁻¹ * ρM) ^ (1 - 2 * (n : ℝ)) * (t ^ (-(n : ℝ)) * phiLam e S.cG lam x) ^ 2) *
          oddPowerRemainder (((n : ℝ) + 1) / (n : ℝ))
            (ε * phiLam e S.cG lam x * ρM ^ (-(n : ℝ))) := by ring
    _ = ((n : ℝ) / (2 * ((n : ℝ) + 1))) *
          (t ^ (-1 : ℝ) * (ρM ^ (1 - 2 * (n : ℝ)) * (phiLam e S.cG lam x) ^ 2)) *
          oddPowerRemainder (((n : ℝ) + 1) / (n : ℝ))
            (ε * phiLam e S.cG lam x * ρM ^ (-(n : ℝ))) := by rw [hpref]
    _ = _ := by ring

theorem contDiffOn_taylorR {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5)
    {lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) S.α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (taylorR S lam ε) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  set e := axisVec n hn1
  have he : ‖e‖ = 1 := norm_axisVec n hn1
  have hρ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (bodyMInvGauge n hn1 S.a) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    contDiffOn_bodyMInvGauge n hn1 S.ha_pos
  have hρ_ne : ∀ x ∈ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
      bodyMInvGauge n hn1 S.a x ≠ 0 :=
    fun _ hx ↦ (bodyMInvGauge_pos hn5 S.ha_pos S.ha_half hx).ne'
  have hφ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (phiLam e S.cG lam) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    contDiffOn_phiLam hn2 he S.cG lam
  have hu_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x ↦ ε * phiLam e S.cG lam x * (bodyMInvGauge n hn1 S.a x) ^ (-(n : ℝ)))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    ((contDiffOn_const.mul hφ_cd).mul (hρ_cd.rpow_const_of_ne hρ_ne))
  have hu_maps : MapsTo
      (fun x ↦ ε * phiLam e S.cG lam x * (bodyMInvGauge n hn1 S.a x) ^ (-(n : ℝ)))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ (Set.Ioo (-1 : ℝ) 1) := by
    intro x hx
    have hbd := abs_le.mp (S.hsmall hε hlam x hx)
    exact ⟨by linarith, by linarith⟩
  have hrem_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x ↦ oddPowerRemainder (((n : ℝ) + 1) / (n : ℝ))
        (ε * phiLam e S.cG lam x * (bodyMInvGauge n hn1 S.a x) ^ (-(n : ℝ))))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    (contDiffOn_oddPowerRemainder (((n : ℝ) + 1) / (n : ℝ))).comp hu_cd hu_maps
  have hfull_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x ↦ ((n : ℝ) / (2 * ((n : ℝ) + 1))) *
        (bodyMInvGauge n hn1 S.a x) ^ (1 - 2 * (n : ℝ)) *
        (phiLam e S.cG lam x) ^ 2 *
        oddPowerRemainder (((n : ℝ) + 1) / (n : ℝ))
          (ε * phiLam e S.cG lam x * (bodyMInvGauge n hn1 S.a x) ^ (-(n : ℝ))))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    (((contDiffOn_const.mul (hρ_cd.rpow_const_of_ne hρ_ne)).mul (hφ_cd.pow 2)).mul hrem_cd)
  exact hfull_cd.congr fun x hx ↦ taylorR_of_ne_zero S lam ε hx

private lemma taylorR_triple {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5)
    {lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) S.α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (taylorR S lam ε) {(0 : EuclideanSpace ℝ (Fin n))}ᶜ ∧
    (∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin n)),
      taylorR S lam ε (t • x) = t ^ (-1 : ℝ) * taylorR S lam ε x) ∧
    (∀ x, taylorR S lam ε (-x) = taylorR S lam ε x) :=
  ⟨contDiffOn_taylorR S hlam hε, fun _ ht _ hx ↦ taylorR_smul_pos S lam ε ht hx,
    taylorR_neg S lam ε⟩

private lemma inner_mul_radial_diff_perturbedConvexBody {n : ℕ} {hn5 : 5 ≤ n}
    (S : PerturbSetup n hn5) {lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hε : ε ∈ Set.Icc (0 : ℝ) S.α) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    let hn1 : 1 ≤ n := by omega
    let K : Set (EuclideanSpace ℝ (Fin n)) :=
      (perturbedConvexBody S hlam hε : ConvexBody (EuclideanSpace ℝ (Fin n)))
    ⟪x, axisVec n hn1⟫_ℝ *
        (Convex.radialFun K x ^ (n + 1) - Convex.radialFun K (-x) ^ (n + 1)) =
      (2 * ((n : ℝ) + 1) / (n : ℝ)) * ε *
        (bodyMInvGauge n hn1 S.a x + ε ^ 2 * taylorR S lam ε x) *
        homogFourier (gLam (axisVec n hn1) S.cG lam) x := by
  intro hn1 K
  have hn2 : 2 ≤ n := by omega
  have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
  set e := axisVec n hn1
  have he : ‖e‖ = 1 := norm_axisVec n hn1
  set ρM := bodyMInvGauge n hn1 S.a x
  set φ := phiLam e S.cG lam x
  set u := ε * φ * ρM ^ (-(n : ℝ))
  set γ : ℝ := ((n : ℝ) + 1) / (n : ℝ)
  have hρM_pos : 0 < ρM := bodyMInvGauge_pos hn5 S.ha_pos S.ha_half hx
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hu_mem : u ∈ Set.Ioo (-1 : ℝ) 1 := by
    have hbd := abs_le.mp (S.hsmall hε hlam x hx)
    exact ⟨by linarith, by linarith⟩
  have h1u_pos : 0 < 1 + u := by linarith [hu_mem.1]
  have h1mu_pos : 0 < 1 - u := by linarith [hu_mem.2]
  have hpow_inv : ρM ^ (n : ℕ) * ρM ^ (-(n : ℝ)) = 1 := by
    rw [← Real.rpow_natCast ρM n, ← Real.rpow_add hρM_pos, add_neg_cancel, Real.rpow_zero]
  have hpos_x : ρM ^ n + ε * φ = ρM ^ n * (1 + u) := by
    dsimp only [u]; calc ρM ^ n + ε * φ
        = ρM ^ n * 1 + (ρM ^ n * ρM ^ (-(n : ℝ))) * (ε * φ) := by rw [hpow_inv, mul_one, one_mul]
      _ = _ := by ring
  have hpos_nx : ρM ^ n - ε * φ = ρM ^ n * (1 - u) := by
    dsimp only [u]; calc ρM ^ n - ε * φ
        = ρM ^ n * 1 - (ρM ^ n * ρM ^ (-(n : ℝ))) * (ε * φ) := by rw [hpow_inv, mul_one, one_mul]
      _ = _ := by ring
  have hρMn_γ : (ρM ^ (n : ℕ)) ^ γ = ρM ^ ((n : ℕ) + 1) := by
    rw [← Real.rpow_natCast ρM n, ← Real.rpow_mul hρM_pos.le,
      show (n : ℝ) * γ = ((n : ℕ) + 1 : ℕ) by dsimp only [γ]; push_cast; field_simp [hn_pos.ne'],
      Real.rpow_natCast]
  have hrad_x : Convex.radialFun K x ^ (n + 1) = ρM ^ (n + 1) * (1 + u) ^ γ := by
    have hrad_nn : 0 ≤ Convex.radialFun K x := Convex.radialFun_nonneg K x
    have hrpow_pos : 0 < ρM ^ n + ε * φ := S.radPow_pos hlam hε hx
    rw [← Real.rpow_natCast (Convex.radialFun K x) (n + 1),
      radialFun_perturbedConvexBody_of_ne_zero S hlam hε hx,
      ← Real.rpow_mul hrpow_pos.le,
      show (1 / (n : ℝ)) * ((n + 1 : ℕ) : ℝ) = γ by dsimp only [γ]; push_cast; ring,
      hpos_x, Real.mul_rpow (pow_nonneg hρM_pos.le n) h1u_pos.le, hρMn_γ]
  have hrad_nx : Convex.radialFun K (-x) ^ (n + 1) = ρM ^ (n + 1) * (1 - u) ^ γ := by
    have hrpow_pos : 0 < bodyMInvGauge n hn1 S.a (-x) ^ n + ε * phiLam e S.cG lam (-x) :=
      S.radPow_pos hlam hε hnx
    rw [← Real.rpow_natCast (Convex.radialFun K (-x)) (n + 1),
      radialFun_perturbedConvexBody_of_ne_zero S hlam hε hnx,
      ← Real.rpow_mul hrpow_pos.le,
      show (1 / (n : ℝ)) * ((n + 1 : ℕ) : ℝ) = γ by dsimp only [γ]; push_cast; ring,
      bodyMInvGauge_neg, phiLam_neg hn2 he, mul_neg, ← sub_eq_add_neg,
      hpos_nx, Real.mul_rpow (pow_nonneg hρM_pos.le n) h1mu_pos.le, hρMn_γ]
  have htay := oddPower_taylor_identity γ hu_mem
  have hpow_12n : ρM ^ ((n : ℕ) + 1) * (ρM ^ (-(n : ℝ))) ^ 3 = ρM ^ (1 - 2 * (n : ℝ)) := by
    rw [← Real.rpow_natCast ρM (n + 1), ← Real.rpow_natCast (ρM ^ (-(n : ℝ))) 3,
      ← Real.rpow_mul hρM_pos.le, ← Real.rpow_add hρM_pos]
    congr 1; push_cast; ring
  have hpow_1 : ρM ^ ((n : ℕ) + 1) * ρM ^ (-(n : ℝ)) = ρM := by
    rw [← Real.rpow_natCast ρM (n + 1), ← Real.rpow_add hρM_pos,
      show ((n + 1 : ℕ) : ℝ) + -(n : ℝ) = 1 by push_cast; ring, Real.rpow_one]
  have hterm1 : ρM ^ (n + 1) * (2 * γ * u) = (2 * ((n : ℝ) + 1) / (n : ℝ)) * ε * φ * ρM := by
    calc ρM ^ (n + 1) * (2 * γ * (ε * φ * ρM ^ (-(n : ℝ))))
        = 2 * γ * (ε * φ) * (ρM ^ (n + 1) * ρM ^ (-(n : ℝ))) := by ring
      _ = 2 * (((n : ℝ) + 1) / (n : ℝ)) * (ε * φ) * ρM := by rw [hpow_1]
      _ = _ := by ring
  have hterm2 : ρM ^ (n + 1) * (u ^ 3 * oddPowerRemainder γ u) =
      (2 * ((n : ℝ) + 1) / (n : ℝ)) * ε * φ * (ε ^ 2 * taylorR S lam ε x) := by
    rw [taylorR_of_ne_zero S lam ε hx]
    have hcoeff : (2 * ((n : ℝ) + 1) / (n : ℝ)) * ((n : ℝ) / (2 * ((n : ℝ) + 1))) = 1 := by
      field_simp [hn_pos.ne']
    calc ρM ^ (n + 1) * ((ε * φ * ρM ^ (-(n : ℝ))) ^ 3 * oddPowerRemainder γ u)
        = (ε ^ 3 * φ ^ 3) * (ρM ^ (n + 1) * (ρM ^ (-(n : ℝ))) ^ 3) * oddPowerRemainder γ u := by
          ring
      _ = (ε ^ 3 * φ ^ 3) * ρM ^ (1 - 2 * (n : ℝ)) * oddPowerRemainder γ u := by rw [hpow_12n]
      _ = 1 * (ε ^ 3 * φ ^ 3 * ρM ^ (1 - 2 * (n : ℝ)) * oddPowerRemainder γ u) := by ring
      _ = (2 * ((n : ℝ) + 1) / (n : ℝ)) * ((n : ℝ) / (2 * ((n : ℝ) + 1))) *
            (ε ^ 3 * φ ^ 3 * ρM ^ (1 - 2 * (n : ℝ)) * oddPowerRemainder γ u) := by rw [hcoeff]
      _ = _ := by dsimp only [γ, ρM, φ, u]; ring
  rw [hrad_x, hrad_nx, ← mul_sub, htay, mul_add, hterm1, hterm2, ← mul_add]
  have hinner : ⟪x, e⟫_ℝ * φ = homogFourier (gLam e S.cG lam) x :=
    inner_mul_phiLam hn2 he S.cG lam hx
  calc ⟪x, e⟫_ℝ * ((2 * ((n : ℝ) + 1) / (n : ℝ)) * ε * φ * (ρM + ε ^ 2 * taylorR S lam ε x))
      = (2 * ((n : ℝ) + 1) / (n : ℝ)) * ε * (ρM + ε ^ 2 * taylorR S lam ε x) * (⟪x, e⟫_ℝ * φ) := by
        ring
    _ = _ := by rw [hinner]

/-- Balancing functional `F(λ, ε)` from `main.tex` line 340:
`F(λ, ε) = ∫_{S^{n-1}} ((ρ_M)^ + ε² (taylorR)^) g_λ dσ`. -/
def balFun {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5) (lam ε : ℝ) : ℝ :=
  ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    (homogFourier (bodyMInvGauge n (by omega) S.a) ξ.1 +
      ε ^ 2 * homogFourier (taylorR S lam ε) ξ.1) *
      gLam (axisVec n (by omega)) S.cG lam ξ.1
    ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `balFun`. -/
theorem balFun_def {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5) (lam ε : ℝ) :
    balFun S lam ε =
      ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (homogFourier (bodyMInvGauge n (by omega) S.a) ξ.1 +
          ε ^ 2 * homogFourier (taylorR S lam ε) ξ.1) *
          gLam (axisVec n (by omega)) S.cG lam ξ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by rfl

/-- Spherical Parseval identity rewriting `balFun S lam ε` in spatial form (`main.tex` line 334). -/
theorem balFun_eq_spatial {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5)
    {lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) S.α) :
    balFun S lam ε =
      ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (bodyMInvGauge n (by omega) S.a x.1 + ε ^ 2 * taylorR S lam ε x.1) *
          homogFourier (gLam (axisVec n (by omega)) S.cG lam) x.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : NeZero n := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hn_cast : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  set e := axisVec n hn1
  have he : ‖e‖ = 1 := norm_axisVec n hn1
  obtain ⟨hM_cd, hM_hom, hM_even⟩ := bodyMInvGauge_triple hn1 S.ha_pos
  obtain ⟨hg_cd, hg_hom, hg_even⟩ := gLam_triple he S.cG lam
  obtain ⟨hR_cd, hR_hom, hR_even⟩ := taylorR_triple S hlam hε
  have hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) (homogFourier (gLam e S.cG lam))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    contDiffOn_homogFourier (by linarith) hg_cd hg_hom
  have hM_hat_cd : ContDiffOn ℝ (⊤ : ℕ∞) (homogFourier (bodyMInvGauge n hn1 S.a))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    contDiffOn_homogFourier (by linarith) hM_cd hM_hom
  have hR_hat_cd : ContDiffOn ℝ (⊤ : ℕ∞) (homogFourier (taylorR S lam ε))
      {(0 : EuclideanSpace ℝ (Fin n))}ᶜ :=
    contDiffOn_homogFourier (by linarith) hR_cd hR_hom
  have hpars1 := spherical_parseval_same_deg (k := 1) zero_lt_one (by linarith)
    hM_cd hM_hom hM_even hg_cd hg_hom hg_even
  have hpars2 := spherical_parseval_same_deg (k := 1) zero_lt_one (by linarith)
    hR_cd hR_hom hR_even hg_cd hg_hom hg_even
  have hint1 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      homogFourier (bodyMInvGauge n hn1 S.a) ξ.1 * gLam e S.cG lam ξ.1)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    integrable_toSphere_of_continuous
      ((contDiffOn_sphere_continuous hM_hat_cd).mul (contDiffOn_sphere_continuous hg_cd))
  have hint2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ε ^ 2 * (homogFourier (taylorR S lam ε) ξ.1 * gLam e S.cG lam ξ.1))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    integrable_toSphere_of_continuous (continuous_const.mul
      ((contDiffOn_sphere_continuous hR_hat_cd).mul (contDiffOn_sphere_continuous hg_cd)))
  have hint3 : Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      bodyMInvGauge n hn1 S.a x.1 * homogFourier (gLam e S.cG lam) x.1)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    integrable_toSphere_of_continuous
      ((contDiffOn_sphere_continuous hM_cd).mul (contDiffOn_sphere_continuous hG_cd))
  have hint4 : Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ε ^ 2 * (taylorR S lam ε x.1 * homogFourier (gLam e S.cG lam) x.1))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    integrable_toSphere_of_continuous (continuous_const.mul
      ((contDiffOn_sphere_continuous hR_cd).mul (contDiffOn_sphere_continuous hG_cd)))
  have hlhs_rew : (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (homogFourier (bodyMInvGauge n hn1 S.a) ξ.1 +
        ε ^ 2 * homogFourier (taylorR S lam ε) ξ.1) * gLam e S.cG lam ξ.1) =
      fun ξ ↦ homogFourier (bodyMInvGauge n hn1 S.a) ξ.1 * gLam e S.cG lam ξ.1 +
        ε ^ 2 * (homogFourier (taylorR S lam ε) ξ.1 * gLam e S.cG lam ξ.1) := by
    ext ξ; ring
  have hrhs_rew : (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (bodyMInvGauge n hn1 S.a x.1 + ε ^ 2 * taylorR S lam ε x.1) *
        homogFourier (gLam e S.cG lam) x.1) =
      fun x ↦ bodyMInvGauge n hn1 S.a x.1 * homogFourier (gLam e S.cG lam) x.1 +
        ε ^ 2 * (taylorR S lam ε x.1 * homogFourier (gLam e S.cG lam) x.1) := by
    ext x; ring
  rw [balFun_def, hlhs_rew, hrhs_rew, integral_add hint1 hint2, integral_add hint3 hint4,
    integral_const_mul, integral_const_mul, hpars1, hpars2]

/-- Joint continuity of `(λ, ε) ↦ balFun S λ ε` on `[0, 1] × [0, α]` (`main.tex` line 342). -/
theorem continuousOn_balFun {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5) :
    ContinuousOn (fun p : ℝ × ℝ ↦ balFun S p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) S.α) := by
  have : NeZero n := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_cast : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
  set e := axisVec n hn1
  have he : ‖e‖ = 1 := norm_axisVec n hn1
  let P : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) S.α
  let E_sph := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let F_int : P → E_sph → ℝ := fun p x ↦
    (bodyMInvGauge n hn1 S.a x.1 +
      p.1.2 ^ 2 * (((n : ℝ) / (2 * ((n : ℝ) + 1))) *
        (bodyMInvGauge n hn1 S.a x.1) ^ (1 - 2 * (n : ℝ)) *
        ((1 - p.1.1) * phiZero e S.cG x.1 + p.1.1 * phiOne e x.1) ^ 2 *
        oddPowerRemainder (((n : ℝ) + 1) / (n : ℝ))
          (p.1.2 * ((1 - p.1.1) * phiZero e S.cG x.1 + p.1.1 * phiOne e x.1) *
            (bodyMInvGauge n hn1 S.a x.1) ^ (-(n : ℝ))))) *
      ((1 - p.1.1) * homogFourier (bumpG e S.cG) x.1 +
        p.1.1 * homogFourier (funcH e) x.1)
  have hF_eq : ∀ p : P, balFun S p.1.1 p.1.2 =
      ∫ x : E_sph, F_int p x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := fun p ↦ by
    rw [balFun_eq_spatial S p.2.1 p.2.2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hx : x.1 ≠ 0 := sphere_mem_ne_zero x.2
    dsimp only [F_int]
    rw [taylorR_of_ne_zero S p.1.1 p.1.2 hx, phiLam_eq_linear_comb hn2 he S.cG p.1.1 x.1,
      homogFourier_gLam hn2 he S.cG p.1.1 x.1]
  have hρ_cont : Continuous (fun x : E_sph ↦ bodyMInvGauge n hn1 S.a x.1) :=
    contDiffOn_sphere_continuous (contDiffOn_bodyMInvGauge n hn1 S.ha_pos)
  have hφ₀_cont : Continuous (fun x : E_sph ↦ phiZero e S.cG x.1) :=
    contDiffOn_sphere_continuous (contDiffOn_phiZero hn2 he S.cG)
  have hφ₁_cont : Continuous (fun x : E_sph ↦ phiOne e x.1) :=
    contDiffOn_sphere_continuous (contDiffOn_phiOne hn2 he)
  have hG_hat_cont : Continuous (fun x : E_sph ↦ homogFourier (bumpG e S.cG) x.1) :=
    contDiffOn_sphere_continuous (contDiffOn_homogFourier (by linarith) (contDiffOn_bumpG e S.cG)
      (fun t ht x hx ↦ bumpG_smul_pos e S.cG ht hx))
  have hH_hat_cont : Continuous (fun x : E_sph ↦ homogFourier (funcH e) x.1) :=
    contDiffOn_sphere_continuous (contDiffOn_homogFourier (by linarith) (contDiffOn_funcH he)
      (fun t ht x hx ↦ funcH_smul_pos e ht hx))
  let lamOf : P × E_sph → ℝ := fun q ↦ q.1.1.1
  let epsOf : P × E_sph → ℝ := fun q ↦ q.1.1.2
  have hlam_cont : Continuous lamOf :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have heps_cont : Continuous epsOf :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  have hρ_p : Continuous (fun q : P × E_sph ↦ bodyMInvGauge n hn1 S.a q.2.1) :=
    hρ_cont.comp continuous_snd
  have hρ_ne : ∀ q : P × E_sph, bodyMInvGauge n hn1 S.a q.2.1 ≠ 0 :=
    fun q ↦ (bodyMInvGauge_pos hn5 S.ha_pos S.ha_half (sphere_mem_ne_zero q.2.2)).ne'
  have hφ_p : Continuous (fun q : P × E_sph ↦
      (1 - lamOf q) * phiZero e S.cG q.2.1 + lamOf q * phiOne e q.2.1) :=
    ((continuous_const.sub hlam_cont).mul (hφ₀_cont.comp continuous_snd)).add
      (hlam_cont.mul (hφ₁_cont.comp continuous_snd))
  have hu_cont : Continuous (fun q : P × E_sph ↦
      epsOf q * ((1 - lamOf q) * phiZero e S.cG q.2.1 + lamOf q * phiOne e q.2.1) *
        (bodyMInvGauge n hn1 S.a q.2.1) ^ (-(n : ℝ))) :=
    (heps_cont.mul hφ_p).mul (hρ_p.rpow_const fun q ↦ Or.inl (hρ_ne q))
  have hu_mem : ∀ q : P × E_sph,
      epsOf q * ((1 - lamOf q) * phiZero e S.cG q.2.1 + lamOf q * phiOne e q.2.1) *
        (bodyMInvGauge n hn1 S.a q.2.1) ^ (-(n : ℝ)) ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro q
    rw [← phiLam_eq_linear_comb hn2 he S.cG (lamOf q) q.2.1]
    have hbd := abs_le.mp (S.hsmall q.1.2.2 q.1.2.1 q.2.1 (sphere_mem_ne_zero q.2.2))
    exact ⟨by linarith, by linarith⟩
  have hrem_cont : Continuous (fun q : P × E_sph ↦
      oddPowerRemainder (((n : ℝ) + 1) / (n : ℝ))
        (epsOf q * ((1 - lamOf q) * phiZero e S.cG q.2.1 + lamOf q * phiOne e q.2.1) *
          (bodyMInvGauge n hn1 S.a q.2.1) ^ (-(n : ℝ)))) :=
    (contDiffOn_oddPowerRemainder (((n : ℝ) + 1) / (n : ℝ))).continuousOn.comp_continuous
      hu_cont hu_mem
  have hF_joint : Continuous (Function.uncurry F_int) := by
    change Continuous (fun q : P × E_sph ↦ F_int q.1 q.2)
    refine ((hρ_p.add ((heps_cont.pow 2).mul
      (((continuous_const.mul (hρ_p.rpow_const fun q ↦ Or.inl (hρ_ne q))).mul
        (hφ_p.pow 2)).mul hrem_cont)))).mul
      (((continuous_const.sub hlam_cont).mul (hG_hat_cont.comp continuous_snd)).add
        (hlam_cont.mul (hH_hat_cont.comp continuous_snd)))
  have : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have : CompactSpace E_sph := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF_joint.continuousOn
  have hC_bd : ∀ (p : P) (x : E_sph), ‖F_int p x‖ ≤ C := fun p x ↦ hC (p, x) (mem_univ _)
  have hcont_P : Continuous (fun p : P ↦ balFun S p.1.1 p.1.2) := by
    simp_rw [hF_eq]
    refine continuous_of_dominated (bound := fun _ ↦ C)
      (fun p ↦ (hF_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun p ↦ ae_of_all _ fun x ↦ hC_bd p x)
      (integrable_const C)
      (ae_of_all _ fun x ↦ hF_joint.comp (continuous_id.prodMk continuous_const))
  exact continuousOn_iff_continuous_domRestrict.mpr hcont_P

theorem balFun_zero_zero_neg {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5) :
    balFun S 0 0 < 0 := by
  have hrew : balFun S 0 0 =
      ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        homogFourier (bodyMInvGauge n (by omega) S.a) ξ.1 *
          bumpG (axisVec n (by omega)) S.cG ξ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    rw [balFun_def]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp [gLam_def]
  rw [hrew]
  exact S.hintG_neg

theorem balFun_one_zero_pos {n : ℕ} {hn5 : 5 ≤ n} (S : PerturbSetup n hn5) :
    0 < balFun S 1 0 := by
  have hrew : balFun S 1 0 =
      ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        homogFourier (bodyMInvGauge n (by omega) S.a) ξ.1 *
          funcH (axisVec n (by omega)) ξ.1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    rw [balFun_def]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp [gLam_def]
  rw [hrew]
  exact S.hintH_pos

/-- Exact formula for the `eₙ`-component of the barycenter of `K_{λ, ε}` (`main.tex` line 335). -/
theorem barycenter_inner_perturbedConvexBody_eq {n : ℕ} {hn5 : 5 ≤ n}
    (S : PerturbSetup n hn5) {lam ε : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hε : ε ∈ Set.Icc (0 : ℝ) S.α) :
    let hn1 : 1 ≤ n := by omega
    let K : Set (EuclideanSpace ℝ (Fin n)) :=
      (perturbedConvexBody S hlam hε : ConvexBody (EuclideanSpace ℝ (Fin n)))
    volume.real K * ⟪Convex.barycenter K, axisVec n hn1⟫_ℝ =
      (ε / (n : ℝ)) * balFun S lam ε := by
  intro hn1 K
  have : NeZero n := ⟨by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hpos_E : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos hpos_E
  set e := axisVec n hn1
  have he : ‖e‖ = 1 := norm_axisVec n hn1
  let hK_body := perturbedConvexBody S hlam hε
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K :=
    zero_mem_interior_perturbedConvexBody S hlam hε
  have hstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin n)) K :=
    hK_body.convex.starConvex (interior_subset h0_int)
  have hpol := barycenter_inner_eq_polar hK_body.isCompact hstar e
  rw [finrank_euclideanSpace_fin] at hpol
  let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun x ↦ ⟪x.1, e⟫_ℝ * Convex.radialFun K x.1 ^ (n + 1)
  have hg_cont : Continuous g := by
    have hK_star : Convex.IsStarBody K :=
      Convex.isStarBody_of_isCompact_convex hK_body.isCompact hK_body.convex h0_int
    exact (continuous_subtype_val.inner continuous_const).mul
      ((hK_star.continuous_radialFun).pow (n + 1))
  have hg_int : Integrable g (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    integrable_toSphere_of_continuous hg_cont
  have hg_neg_int : Integrable (fun x ↦ g (-x))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    integrable_toSphere_of_continuous (hg_cont.comp continuous_neg)
  have hhalf : ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (1 / 2 : ℝ) * ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (g x + g (-x))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
    have hsum : (∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (g x + g (-x))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
        2 * ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g x
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
      rw [integral_add hg_int hg_neg_int, integral_neg_toSphere g, two_mul]
    linarith
  have hsum_eq : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      g x + g (-x) = (2 * ((n : ℝ) + 1) / (n : ℝ)) * ε *
        ((bodyMInvGauge n hn1 S.a x.1 + ε ^ 2 * taylorR S lam ε x.1) *
          homogFourier (gLam e S.cG lam) x.1) := fun x ↦ by
    have hx : x.1 ≠ 0 := sphere_mem_ne_zero x.2
    have hdiff := inner_mul_radial_diff_perturbedConvexBody S hlam hε hx
    change ⟪x.1, e⟫_ℝ * (Convex.radialFun K x.1 ^ (n + 1) -
        Convex.radialFun K (-x.1) ^ (n + 1)) =
      (2 * ((n : ℝ) + 1) / (n : ℝ)) * ε *
        (bodyMInvGauge n hn1 S.a x.1 + ε ^ 2 * taylorR S lam ε x.1) *
        homogFourier (gLam e S.cG lam) x.1 at hdiff
    dsimp only [g]
    have hneg_in : ⟪(-x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1).1, e⟫_ℝ = -⟪x.1, e⟫_ℝ := by
      change ⟪-x.1, e⟫_ℝ = -⟪x.1, e⟫_ℝ; exact inner_neg_left x.1 e
    have hneg_rad : Convex.radialFun K (-x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1).1 =
        Convex.radialFun K (-x.1) := rfl
    calc ⟪x.1, e⟫_ℝ * Convex.radialFun K x.1 ^ (n + 1) +
          ⟪(-x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1).1, e⟫_ℝ *
            Convex.radialFun K (-x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1).1 ^ (n + 1)
        = ⟪x.1, e⟫_ℝ *
            (Convex.radialFun K x.1 ^ (n + 1) - Convex.radialFun K (-x.1) ^ (n + 1)) := by
          rw [hneg_in, hneg_rad]; ring
      _ = _ := by rw [hdiff]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by linarith
  rw [hpol]
  change ((n : ℝ) + 1)⁻¹ * ∫ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g x
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = _
  rw [hhalf]
  simp_rw [hsum_eq]
  rw [integral_const_mul, ← balFun_eq_spatial S hlam hε]
  field_simp [hn_pos.ne', hn1_ne]

/-! ### 3. Balancing existence, Theorem 3 (`MainThm`), and Loewner / Grünbaum corollaries -/

private lemma exists_balanced_perturbedConvexBody {n : ℕ} (hn5 : 5 ≤ n) :
    ∃ (S : PerturbSetup n hn5) (lam₀ ε₀ : ℝ)
      (hlam₀ : lam₀ ∈ Set.Ioc (0 : ℝ) 1) (hε₀ : ε₀ ∈ Set.Ioc (0 : ℝ) S.α),
      Convex.barycenter
        ((perturbedConvexBody S ⟨hlam₀.1.le, hlam₀.2⟩ ⟨hε₀.1.le, hε₀.2⟩ :
          ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  obtain ⟨S⟩ := exists_perturbSetup hn5
  have : NeZero n := ⟨by omega⟩
  have hn1 : 1 ≤ n := by omega
  set e := axisVec n hn1
  have hcont := continuousOn_balFun S
  have h00_mem : ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) S.α :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, S.hα_pos.le⟩⟩
  have h10_mem : ((1 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) S.α :=
    ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, S.hα_pos.le⟩⟩
  obtain ⟨δ₁, hδ₁, h00_ball⟩ := Metric.continuousWithinAt_iff.mp (hcont.continuousWithinAt h00_mem)
    (-balFun S 0 0) (neg_pos.mpr (balFun_zero_zero_neg S))
  obtain ⟨δ₂, hδ₂, h10_ball⟩ := Metric.continuousWithinAt_iff.mp (hcont.continuousWithinAt h10_mem)
    (balFun S 1 0) (balFun_one_zero_pos S)
  set ε₀ : ℝ := min S.α (min δ₁ δ₂) / 2
  have hε₀_pos : 0 < ε₀ := by
    have hmin : 0 < min S.α (min δ₁ δ₂) := lt_min S.hα_pos (lt_min hδ₁ hδ₂)
    exact half_pos hmin
  have hε₀_le_α : ε₀ ≤ S.α := by
    have : ε₀ < S.α := lt_of_lt_of_le (half_lt_self (lt_min S.hα_pos (lt_min hδ₁ hδ₂)))
      (min_le_left _ _)
    exact this.le
  have hε₀_lt_δ₁ : ε₀ < δ₁ :=
    lt_of_lt_of_le (half_lt_self (lt_min S.hα_pos (lt_min hδ₁ hδ₂)))
      ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀_lt_δ₂ : ε₀ < δ₂ :=
    lt_of_lt_of_le (half_lt_self (lt_min S.hα_pos (lt_min hδ₁ hδ₂)))
      ((min_le_right _ _).trans (min_le_right _ _))
  have hε₀_mem : ε₀ ∈ Set.Ioc (0 : ℝ) S.α := ⟨hε₀_pos, hε₀_le_α⟩
  have hε₀_cc : ε₀ ∈ Set.Icc (0 : ℝ) S.α := ⟨hε₀_pos.le, hε₀_le_α⟩
  have h0ε_neg : balFun S 0 ε₀ < 0 := by
    have hd := h00_ball (x := ((0 : ℝ), ε₀)) ⟨⟨le_rfl, zero_le_one⟩, hε₀_cc⟩ (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_zero,
        abs_of_pos hε₀_pos]
      exact ⟨hδ₁, hε₀_lt_δ₁⟩)
    rw [Real.dist_eq] at hd
    linarith [le_abs_self (balFun S 0 ε₀ - balFun S 0 0)]
  have h1ε_pos : 0 < balFun S 1 ε₀ := by
    have hd := h10_ball (x := ((1 : ℝ), ε₀)) ⟨⟨zero_le_one, le_rfl⟩, hε₀_cc⟩ (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_self, sub_zero, abs_zero,
        abs_of_pos hε₀_pos]
      exact ⟨hδ₂, hε₀_lt_δ₂⟩)
    rw [Real.dist_eq] at hd
    linarith [neg_le_abs (balFun S 1 ε₀ - balFun S 1 0)]
  have hf_cont : ContinuousOn (fun lam : ℝ ↦ balFun S lam ε₀) (Set.Icc (0 : ℝ) 1) :=
    hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun lam hlam ↦ ⟨hlam, hε₀_cc⟩)
  obtain ⟨lam₀, hlam₀_cc, hlam₀_zero⟩ :=
    intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hf_cont ⟨h0ε_neg.le, h1ε_pos.le⟩
  change balFun S lam₀ ε₀ = 0 at hlam₀_zero
  have hlam₀_pos : 0 < lam₀ := by
    refine lt_of_le_of_ne hlam₀_cc.1 fun h0 ↦ ?_
    rw [← h0] at hlam₀_zero
    linarith
  have hlam₀_ioc : lam₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hlam₀_pos, hlam₀_cc.2⟩
  refine ⟨S, lam₀, ε₀, hlam₀_ioc, hε₀_mem, ?_⟩
  set K := (perturbedConvexBody S hlam₀_cc hε₀_cc : ConvexBody (EuclideanSpace ℝ (Fin n)))
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _) :=
    zero_mem_interior_perturbedConvexBody S hlam₀_cc hε₀_cc
  have hvol_pos : 0 < volume.real (K : Set (EuclideanSpace ℝ (Fin n))) :=
    (Convex.isStarBody_of_isCompact_convex K.isCompact K.convex h0_int).volume_real_pos
  have hbary_in : volume.real (K : Set (EuclideanSpace ℝ (Fin n))) *
      ⟪Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin n))), e⟫_ℝ = 0 := by
    rw [barycenter_inner_perturbedConvexBody_eq S hlam₀_cc hε₀_cc, hlam₀_zero, mul_zero]
  have hinner0 : ⟪Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin n))), e⟫_ℝ = 0 :=
    (mul_eq_zero.mp hbary_in).resolve_left hvol_pos.ne'
  rw [barycenter_perturbedConvexBody_eq_inner_smul S hlam₀_cc hε₀_cc]
  change ⟪Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin n))), e⟫_ℝ • e = 0
  rw [hinner0, zero_smul]

/-- **Theorem 3 (`\label{MainThm}`, `main.tex` lines 202–208)**: for every $n \ge 5$, there exists
a convex body $K \subset \mathbb{R}^n$ with nonempty interior and centroid at the origin such that
$\langle c(K \cap \xi^\perp), e_n \rangle \ge 0$ for all $\xi \in S^{n-1}$, with equality if and
only if $\xi = \pm e_n$, where $e_n = (0, \ldots, 0, 1)$. -/
theorem mainThm {n : ℕ} (hn5 : 5 ≤ n) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
      Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin n))) = 0 ∧
      let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)
      ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        0 ≤ ⟪sectionCentroid (n - 1)
          (Convex.hyperplaneSection ξ.1 (K : Set (EuclideanSpace ℝ (Fin n)))), e⟫_ℝ ∧
        (⟪sectionCentroid (n - 1)
          (Convex.hyperplaneSection ξ.1 (K : Set (EuclideanSpace ℝ (Fin n)))), e⟫_ℝ = 0 ↔
          ξ.1 = e ∨ ξ.1 = -e) := by
  obtain ⟨S, lam₀, ε₀, hlam₀, hε₀, hbary⟩ := exists_balanced_perturbedConvexBody hn5
  have hn1 : 1 ≤ n := by omega
  let K := perturbedConvexBody S ⟨hlam₀.1.le, hlam₀.2⟩ ⟨hε₀.1.le, hε₀.2⟩
  refine ⟨K, ⟨0, zero_mem_interior_perturbedConvexBody S ⟨hlam₀.1.le, hlam₀.2⟩ ⟨hε₀.1.le, hε₀.2⟩⟩,
    hbary, fun ξ ↦ ?_⟩
  simpa only [axisVec_def] using sectionCentroid_perturbedConvexBody_inner_pos S hlam₀ hε₀ ξ

/-- **Unique barycentric section in dimension `n ≥ 5`** (`main.tex` Abstract & line 104):
there exists a convex body `K ⊂ ℝⁿ` with nonempty interior whose Loewner section count satisfies
`loewnerSectionCount K = 1`. -/
theorem exists_convexBody_loewnerSectionCount_eq_one {n : ℕ} (hn5 : 5 ≤ n) :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty ∧
      loewnerSectionCount (K : Set (EuclideanSpace ℝ (Fin n))) = 1 := by
  have hpos_E : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos hpos_E
  obtain ⟨S, lam₀, ε₀, hlam₀, hε₀, hbary⟩ := exists_balanced_perturbedConvexBody hn5
  have hn1 : 1 ≤ n := by omega
  let K := perturbedConvexBody S ⟨hlam₀.1.le, hlam₀.2⟩ ⟨hε₀.1.le, hε₀.2⟩
  refine ⟨K, ⟨0, zero_mem_interior_perturbedConvexBody S ⟨hlam₀.1.le, hlam₀.2⟩ ⟨hε₀.1.le, hε₀.2⟩⟩,
    ?_⟩
  let eSph : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨axisVec n hn1, mem_sphere_zero_iff_norm.mpr (norm_axisVec n hn1)⟩
  refine loewnerSectionCount_eq_one_of_unique_antipodal hbary eSph ?_ ?_
  · rw [finrank_euclideanSpace_fin]
    exact sectionCentroid_perturbedConvexBody_poles_eq_zero S ⟨hlam₀.1.le, hlam₀.2⟩
      ⟨hε₀.1.le, hε₀.2⟩ (Or.inl rfl)
  · intro ξ hξ
    rw [finrank_euclideanSpace_fin] at hξ
    have hpol := (sectionCentroid_perturbedConvexBody_sign S hlam₀ hε₀ ξ).mp hξ
    rcases hpol with h1 | h1
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext h1)

/-- **Answer to Loewner's problem (`Problem 2`, `main.tex` line 104)**:
for every `n ≥ 5`, `loewnerMin n = 1`. -/
theorem loewnerMin_eq_one {n : ℕ} (hn5 : 5 ≤ n) : loewnerMin n = 1 := by
  have hge : 1 ≤ loewnerMin n := one_le_loewnerMin (by omega : 1 ≤ n)
  obtain ⟨K, hK_int, hcount⟩ := exists_convexBody_loewnerSectionCount_eq_one hn5
  have hle : loewnerMin n ≤ 1 := by
    rw [loewnerMin_def, ← hcount]
    exact iInf₂_le K hK_int
  exact le_antisymm hle hge

/-- **Negative answer to Grünbaum's problem (`Problem 1`, `main.tex` line 104)**:
for every `n ≥ 5`, `¬ GrunbaumProblem n`. -/
theorem not_grunbaumProblem {n : ℕ} (hn5 : 5 ≤ n) : ¬ GrunbaumProblem n := by
  intro hG
  rw [grunbaumProblem_iff_succ_le_loewnerMin, loewnerMin_eq_one hn5] at hG
  have hnat : n + 1 ≤ 1 := Nat.cast_le.mp hG
  omega

end Papers.arxiv_2404_15188

end
