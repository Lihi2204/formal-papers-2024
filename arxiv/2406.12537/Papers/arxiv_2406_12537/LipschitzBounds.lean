module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12537.PolytopeApprox
public import Papers.arxiv_2406_12537.Basic
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality

/-!
# Projective Lipschitz Bounds for Width and Diameter Regularity

Formalizes Part (1) and the diameter-regular chord decomposition of Section 2
(*Lipschitzness of $w_K$ and $d_K$*, `main.tex`, lines 136–294) of
Mushkarov, Nikolov, and Thomas (*Lipschitzness of the width and diameter functions of convex
bodies in $\mathbb{R}^n$*, `arXiv:2406.12537`):

* **Regular directions and upper derivative of width (Lemma 3)**: for a convex polytope $K$,
  outside the finite union of edge-orthogonal hyperplanes $H_E$, each supporting hyperplane
  orthogonal to $u \in \mathcal{W}_K$ meets $K$ at a single vertex ($A$ and $B$), and
  $w_K'(u) = \sqrt{\|A - B\|^2 - w_K(u)^2} \le M_K$.
* **Projective Lipschitz inequality for width (Theorem 2, Part (1))**: for every convex body $K$
  with nonempty interior and all $u, v \in S^{n-1}$,
  $|w_K(u) - w_K(v)| \le M_K\,\rho(u, v)$ and $\Delta w_K(u, v) \le M_K$ ($u \ne \pm v$).
* **Diameter-regular directions $\mathcal{R}_K$ and minimal-face transversality**: for a convex
  polytope $K$ with nonempty interior and $u \in \mathcal{R}_K$, there exists a diametral chord
  $[AB]$ in direction $u$ whose minimal faces $F_1, F_2$ have independent direction spaces
  $\mathrm{dir}(F_1) \cap \mathrm{dir}(F_2) = \{0\}$,
  $u \notin \mathrm{dir}(F_1) + \mathrm{dir}(F_2)$,
  and $\dim(\mathrm{dir}(F_1) + \mathrm{dir}(F_2)) = n - 1$.

## Main declarations

* `Papers.arxiv_2406_12537.polytopeWidthRegSet`,
  `Papers.arxiv_2406_12537.sphere_sdiff_iUnion_edges_subset_polytopeWidthRegSet`,
  `Papers.arxiv_2406_12537.widthUpperDeriv_eq_of_mem_polytopeWidthRegSet`,
  `Papers.arxiv_2406_12537.widthUpperDeriv_le_widthLipConst_of_mem_polytopeWidthRegSet`:
  regular direction set $\mathcal{W}_K$ and Lemma 3.
* `Papers.arxiv_2406_12537.abs_dirWidth_sub_le_mul_projSphereDist`,
  `Papers.arxiv_2406_12537.deltaWidth_le_widthLipConst`: Theorem 2, Part (1).
* `Papers.arxiv_2406_12537.polytopeDiamRegSet`,
  `Papers.arxiv_2406_12537.exists_good_diametralChord_of_mem_polytopeDiamRegSet`:
  regular direction set $\mathcal{R}_K$ and transverse diametral chord decomposition.

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 2, lines 146–294):
  - Lemma 3 (`\label{limw}`, lines 176–183):
    `widthUpperDeriv_eq_of_mem_polytopeWidthRegSet`,
    `widthUpperDeriv_le_widthLipConst_of_mem_polytopeWidthRegSet`.
  - Theorem 2 (`\label{main}`, Part (1), lines 146–150, 162–228):
    `abs_dirWidth_sub_le_mul_projSphereDist`, `deltaWidth_le_widthLipConst`.
  - Section 2 regular set $\mathcal{R}_K$ (lines 232–242): `polytopeDiamRegSet`,
    `exists_good_diametralChord_of_mem_polytopeDiamRegSet`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_12537

/-! ### Intrinsic interior helpers for polytope faces -/

lemma eventually_add_smul_mem_of_mem_intrinsicInterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Set E} {x w : E} (hx : x ∈ intrinsicInterior ℝ F)
    (hw : w ∈ vectorSpan ℝ F) :
    ∀ᶠ t : ℝ in nhds (0 : ℝ), x + t • w ∈ F := by
  obtain ⟨y₀, hy₀_int, hy₀_eq⟩ := mem_intrinsicInterior.mp hx
  have hmem_aff : ∀ t : ℝ, x + t • w ∈ affineSpan ℝ F := fun t ↦ by
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction
      ((direction_affineSpan ℝ F).symm ▸ (vectorSpan ℝ F).smul_mem t hw)
      (hy₀_eq ▸ y₀.2)
  let γ : ℝ → affineSpan ℝ F := fun t ↦ ⟨x + t • w, hmem_aff t⟩
  have hγ_cont : Continuous γ :=
    Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
  have hγ0 : γ 0 = y₀ := Subtype.ext (by simp [γ, hy₀_eq])
  have hev := (hγ_cont.continuousAt (x := (0 : ℝ))).tendsto.eventually
    (hγ0 ▸ mem_interior_iff_mem_nhds.mp hy₀_int)
  filter_upwards [hev] with t ht using ht

lemma eventually_mem_of_continuousAt_of_mem_intrinsicInterior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Set E} {f : E → E} {u x : E}
    (hx : x ∈ intrinsicInterior ℝ F) (hf_cont : ContinuousAt f u) (hfu : f u = x)
    (hf_aff : ∀ z : E, f z ∈ affineSpan ℝ F) :
    ∀ᶠ z : E in nhds u, f z ∈ F := by
  obtain ⟨y₀, hy₀_int, hy₀_eq⟩ := mem_intrinsicInterior.mp hx
  let γ : E → affineSpan ℝ F := fun z ↦ ⟨f z, hf_aff z⟩
  have hγ_cont : ContinuousAt γ u :=
    (IsInducing.subtypeVal.continuousAt_iff (f := γ) (x := u)).mpr hf_cont
  have hγu : γ u = y₀ := Subtype.ext (hfu.trans hy₀_eq.symm)
  have hev := hγ_cont.tendsto.eventually (hγu ▸ mem_interior_iff_mem_nhds.mp hy₀_int)
  filter_upwards [hev] with z hz using hz

private lemma mem_intrinsicInterior_of_subset_of_affineSpan_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M F : Set E} {x : E} (hx : x ∈ intrinsicInterior ℝ M)
    (hsub : M ⊆ F) (haff : affineSpan ℝ M = affineSpan ℝ F) :
    x ∈ intrinsicInterior ℝ F := by
  obtain ⟨y₀, hy₀_int, hy₀_eq⟩ := mem_intrinsicInterior.mp hx
  let e : affineSpan ℝ M ≃ₜ affineSpan ℝ F :=
    { toFun := fun z ↦ ⟨z.1, haff ▸ z.2⟩
      invFun := fun z ↦ ⟨z.1, haff.symm ▸ z.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  refine mem_intrinsicInterior.mpr ⟨e y₀, ?_, hy₀_eq⟩
  exact interior_maximal (by
    rintro _ ⟨z, hz, rfl⟩
    exact hsub (interior_subset (s := (Subtype.val ⁻¹' M : Set (affineSpan ℝ M))) hz))
    (e.isOpenMap _ isOpen_interior) ⟨y₀, hy₀_int, rfl⟩

/-! ### Part (1): Width regular set $\mathcal{W}_K$, Lemma 3, and Theorem 2 (1) -/

/-- The width-regular direction set $\mathcal{W}_K \subseteq S^{n-1}$ of a convex polytope $K$,
consisting of unit directions $u$ whose positive and negative supporting faces in $K$ are both
singletons. -/
def polytopeWidthRegSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) : Set E :=
  {u ∈ sphere (0 : E) 1 |
    (Convex.supportFaceSet (K : Set E) u).Subsingleton ∧
    (Convex.supportFaceSet (K : Set E) (-u)).Subsingleton}

/-- Definitional unfolding of `polytopeWidthRegSet`. -/
theorem polytopeWidthRegSet_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) :
    polytopeWidthRegSet K =
      {u ∈ sphere (0 : E) 1 |
        (Convex.supportFaceSet (K : Set E) u).Subsingleton ∧
        (Convex.supportFaceSet (K : Set E) (-u)).Subsingleton} := (rfl)

/-- Membership characterization for `polytopeWidthRegSet`. -/
@[simp, grind =]
theorem mem_polytopeWidthRegSet_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ConvexBody E} {u : E} :
    u ∈ polytopeWidthRegSet K ↔
      u ∈ sphere (0 : E) 1 ∧
      (Convex.supportFaceSet (K : Set E) u).Subsingleton ∧
      (Convex.supportFaceSet (K : Set E) (-u)).Subsingleton := Iff.rfl

private lemma exists_isEdge_orthogonal_of_not_subsingleton_supportFaceSet {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ConvexBody E} (hP : Convex.IsPolytope (K : Set E)) {w : E}
    (hnot : ¬ (Convex.supportFaceSet (K : Set E) w).Subsingleton) :
    ∃ F : Set E, Convex.IsEdge (K : Set E) F ∧ w ∈ (vectorSpan ℝ F)ᗮ := by
  let G : Set E := Convex.supportFaceSet (K : Set E) w
  have hG_face : Convex.IsFace (K : Set E) G := Convex.isFace_supportFaceSet (K : Set E) w
  have hG_poly : Convex.IsPolytope G := hP.of_isFace hG_face
  have hG_ne : G.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    dsimp only [G] at hemp
    exact hnot (by rw [hemp]; exact Set.subsingleton_empty)
  have hG_ext_ne : (G.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hGeq := hG_poly.convexHull_extremePoints
    rw [hemp, convexHull_empty] at hGeq
    exact hG_ne.ne_empty hGeq
  obtain ⟨x, hx_ext⟩ := hG_ext_ne
  have hxG : x ∈ G := hx_ext.1
  have hmin_eq : Convex.minimalFace G x = {x} :=
    (Convex.minimalFace_eq_singleton_iff hG_poly hxG).mpr hx_ext
  have hmin_ne_G : Convex.minimalFace G x ≠ G := by
    intro heq
    dsimp only [G] at heq
    exact hnot (by rw [← heq, hmin_eq]; exact Set.subsingleton_singleton)
  have hdim_G_pos : 0 < Convex.affineDim G := by
    by_contra hle
    dsimp only [G] at hle
    exact hnot (Convex.affineDim_eq_zero_iff_subsingleton.mp (by omega))
  have h0face : Convex.IsKFace G 0 (Convex.minimalFace G x) :=
    ⟨Convex.isFace_minimalFace hG_poly hxG, Convex.minimalFace_nonempty G x,
      by rw [hmin_eq, Convex.affineDim_singleton]⟩
  obtain ⟨F, -, hF_edge⟩ := Convex.exists_isKFace_succ_of_isKFace hG_poly h0face hdim_G_pos
  have hFK_face : Convex.IsFace (K : Set E) F := hG_face.trans hP hF_edge.1
  have hw_nc : w ∈ Convex.normalCone (K : Set E) F :=
    fun z hz ↦ hF_edge.1.subset hz
  exact ⟨F, ⟨hFK_face, hF_edge.2.1, hF_edge.2.2⟩,
    Convex.normalCone_subset_orthogonal_vectorSpan (K : Set E) F hw_nc⟩

/-- Every unit vector outside the union of edge-orthogonal hyperplanes
$H_E = (\mathrm{dir}\,E)^\perp$ of a convex polytope $K$ belongs to $\mathcal{W}_K$. -/
theorem sphere_sdiff_iUnion_edges_subset_polytopeWidthRegSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ConvexBody E} (hP : Convex.IsPolytope (K : Set E)) :
    sphere (0 : E) 1 \
      ⋃ F : {F : Set E // Convex.IsEdge (K : Set E) F}, ((vectorSpan ℝ F.1)ᗮ : Set E) ⊆
      polytopeWidthRegSet K := by
  rintro u ⟨hu_sph, hu_not⟩
  simp only [mem_iUnion, SetLike.mem_coe, not_exists] at hu_not
  refine ⟨hu_sph, ?_, ?_⟩
  · by_contra hnot
    obtain ⟨F, hF_edge, hw_orth⟩ :=
      exists_isEdge_orthogonal_of_not_subsingleton_supportFaceSet hP hnot
    exact hu_not ⟨F, hF_edge⟩ hw_orth
  · by_contra hnot
    obtain ⟨F, hF_edge, hw_orth⟩ :=
      exists_isEdge_orthogonal_of_not_subsingleton_supportFaceSet hP hnot
    exact hu_not ⟨F, hF_edge⟩ ((vectorSpan ℝ F)ᗮ.neg_mem_iff.mp hw_orth)

private lemma eventually_supportFaceSet_eq_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    {K : ConvexBody E} (hP : Convex.IsPolytope (K : Set E)) {u A : E}
    (hA : Convex.supportFaceSet (K : Set E) u = {A}) :
    ∀ᶠ v in nhds u, Convex.supportFaceSet (K : Set E) v = {A} := by
  classical
  have hA_mem : A ∈ Convex.supportFaceSet (K : Set E) u := by rw [hA]; exact mem_singleton A
  have hAK : A ∈ (K : Set E) := hA_mem.1
  let V : Finset E := hP.extremePoints_finite.toFinset
  have hV_coe : (V : Set E) = (K : Set E).extremePoints ℝ :=
    Set.Finite.coe_toFinset _
  let V' : Finset E := V.erase A
  let U : Set E := {v : E | ∀ x ∈ V', inner ℝ x v < inner ℝ A v}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ x ∈ V', {v : E | inner ℝ x v < inner ℝ A v} := by ext v; simp [U]
    rw [heq]
    exact isOpen_biInter_finset fun x _ ↦
      isOpen_lt (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  have huU : u ∈ U := by
    intro x hx
    obtain ⟨hx_ne, hxV⟩ := Finset.mem_erase.mp hx
    have hxK : x ∈ (K : Set E) := (hV_coe ▸ Finset.mem_coe.mpr hxV).1
    have hx_not : x ∉ Convex.supportFaceSet (K : Set E) u := by rw [hA]; exact hx_ne
    refine lt_of_le_of_ne (hA_mem.2 x hxK) fun heq ↦ hx_not ⟨hxK, fun y hyK ↦ ?_⟩
    rw [heq]; exact hA_mem.2 y hyK
  filter_upwards [hU_open.mem_nhds huU] with v hvU
  have hA_supp_v : A ∈ Convex.supportFaceSet (K : Set E) v := by
    refine ⟨hAK, fun y hyK ↦ ?_⟩
    have hy_hull : y ∈ convexHull ℝ (V : Set E) := by
      rw [hV_coe]; exact hP.convexHull_extremePoints ▸ hyK
    have hconv : Convex ℝ {z : E | inner ℝ z v ≤ inner ℝ A v} := by
      convert (convex_Iic (inner ℝ A v)).linear_preimage (innerSL ℝ v).toLinearMap using 1
      ext z; simp [real_inner_comm]
    refine convexHull_min (fun x hxV ↦ ?_) hconv hy_hull
    by_cases hxA : x = A
    · subst hxA; exact (le_rfl : inner ℝ x v ≤ inner ℝ x v)
    · exact (hvU x (Finset.mem_erase.mpr ⟨hxA, Finset.mem_coe.mp hxV⟩)).le
  let F : Set E := Convex.supportFaceSet (K : Set E) v
  have hF_face : Convex.IsFace (K : Set E) F := Convex.isFace_supportFaceSet (K : Set E) v
  have hF_hull : F = convexHull ℝ ((K : Set E).extremePoints ℝ ∩ F) :=
    hF_face.eq_convexHull_extremePoints hP
  have hF_sub_A : F ⊆ {A} := by
    rw [hF_hull]
    refine convexHull_min (fun x ⟨hx_ext, hxF⟩ ↦ ?_) (convex_singleton A)
    by_contra hxA
    have hxV' : x ∈ V' :=
      Finset.mem_erase.mpr ⟨hxA, Finset.mem_coe.mp (hV_coe.symm ▸ hx_ext)⟩
    have hlt := hvU x hxV'
    linarith [hxF.2 A hAK]
  exact Subset.antisymm hF_sub_A (singleton_subset_iff.mpr hA_supp_v)

/-- **Lemma 3** (`arXiv:2406.12537`, Section 2, Lemma 3): for a convex polytope $K$ and
$u \in \mathcal{W}_K$ with supporting points $K.\mathrm{supportFaceSet}\,u = \{A\}$ and
$K.\mathrm{supportFaceSet}\,(-u) = \{B\}$, the upper directional derivative of $w_K$ at $u$
satisfies
$$w_K'(u) = \sqrt{\|A - B\|^2 - w_K(u)^2} \le M_K.$$ -/
theorem widthUpperDeriv_eq_of_mem_polytopeWidthRegSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ConvexBody E} (hP : Convex.IsPolytope (K : Set E)) {u A B : E}
    (hu : u ∈ polytopeWidthRegSet K)
    (hA : Convex.supportFaceSet (K : Set E) u = {A})
    (hB : Convex.supportFaceSet (K : Set E) (-u) = {B}) :
    widthUpperDeriv K u = Real.sqrt (‖A - B‖ ^ 2 - dirWidth K u ^ 2) ∧
      Real.sqrt (‖A - B‖ ^ 2 - dirWidth K u ^ 2) ≤ widthLipConst K := by
  have hu_sph : u ∈ sphere (0 : E) 1 := hu.1
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
  have hA_mem : A ∈ Convex.supportFaceSet (K : Set E) u := by rw [hA]; exact mem_singleton A
  have hB_mem : B ∈ Convex.supportFaceSet (K : Set E) (-u) := by rw [hB]; exact mem_singleton B
  have hA_supp : inner ℝ A u = K.innerSupportFun u :=
    ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K u A).mp hA_mem).2
  have hB_supp : inner ℝ B (-u) = K.innerSupportFun (-u) :=
    ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K (-u) B).mp hB_mem).2
  have hw_eq_u : dirWidth K u = inner ℝ (A - B) u := by
    rw [dirWidth_def, K.innerWidth_def, inner_sub_left, hA_supp, ← hB_supp, inner_neg_right]
    ring
  let c : ℝ := dirWidth K u
  let z : E := (A - B) - c • u
  have hzu : inner ℝ z u = 0 := by
    dsimp [z, c]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, hw_eq_u]
    ring
  have hdecomp_AB : z + c • u = A - B := sub_add_cancel (A - B) (c • u)
  have hpyth : ‖A - B‖ ^ 2 = ‖z‖ ^ 2 + dirWidth K u ^ 2 := by
    have horth : inner ℝ z (c • u) = 0 := by rw [real_inner_smul_right, hzu, mul_zero]
    rw [← hdecomp_AB, norm_add_sq_real, horth, norm_smul, Real.norm_of_nonneg (dirWidth_nonneg K u),
      hu_norm, mul_one]
    ring
  have hz_eq : ‖z‖ = Real.sqrt (‖A - B‖ ^ 2 - dirWidth K u ^ 2) := by
    rw [hpyth, add_sub_cancel_right, Real.sqrt_sq (norm_nonneg z)]
  have hbound_M : Real.sqrt (‖A - B‖ ^ 2 - dirWidth K u ^ 2) ≤ widthLipConst K := by
    rw [widthLipConst_def]
    refine Real.sqrt_le_sqrt ?_
    have hAB_le : ‖A - B‖ ≤ maxDiam K := by
      rw [maxDiam_def, ← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem K.isBounded hA_mem.1 hB_mem.1
    have hw_ge : thickness K ≤ dirWidth K u := thickness_le_dirWidth K hu_sph
    have hw_nn : 0 ≤ thickness K := thickness_nonneg K
    nlinarith [norm_nonneg (A - B)]
  refine ⟨?_, hbound_M⟩
  have hevA := eventually_supportFaceSet_eq_singleton hP hA
  have hevB : ∀ᶠ v in nhds u, Convex.supportFaceSet (K : Set E) (-v) = {B} :=
    continuous_neg.continuousAt.eventually (eventually_supportFaceSet_eq_singleton hP hB)
  have hw_near : ∀ᶠ v in nhds u, dirWidth K v = inner ℝ (A - B) v := by
    filter_upwards [hevA, hevB] with v hvA hvB
    have hAv : inner ℝ A v = K.innerSupportFun v :=
      ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K v A).mp
        (hvA ▸ mem_singleton A)).2
    have hBv : inner ℝ B (-v) = K.innerSupportFun (-v) :=
      ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K (-v) B).mp
        (hvB ▸ mem_singleton B)).2
    rw [dirWidth_def, K.innerWidth_def, inner_sub_left, hAv, ← hBv, inner_neg_right]
    ring
  have hev_p1 : ∀ᶠ p : E × E in nhds (u, u), dirWidth K p.1 = inner ℝ (A - B) p.1 :=
    (continuous_fst.continuousAt (x := (u, u))).tendsto.eventually hw_near
  have hev_p2 : ∀ᶠ p : E × E in nhds (u, u), dirWidth K p.2 = inner ℝ (A - B) p.2 :=
    (continuous_snd.continuousAt (x := (u, u))).tendsto.eventually hw_near
  have heq_near : ∀ᶠ p : E × E in nhdsWithin (u, u) (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1),
      |dirWidth K p.1 - dirWidth K p.2| =
        (1 : ℝ) * 1 * |inner ℝ (z + c • u) (p.1 - p.2)| := by
    filter_upwards [nhdsWithin_le_nhds (hev_p1.and hev_p2)] with p hp
    rw [hp.1, hp.2, hdecomp_AB, ← inner_sub_right, one_mul, one_mul]
  rw [widthUpperDeriv_def, ← hz_eq]
  rcases Nat.lt_trichotomy (Module.finrank ℝ E) 1 with h0 | h1 | h2
  · have : Nontrivial E := ⟨⟨u, 0, fun h ↦ by simp [h] at hu_norm⟩⟩
    have := Module.finrank_pos (R := ℝ) (M := E)
    omega
  · have hfilt_bot : nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E) = ⊥ := by
      have hemp : Metric.sphereOffAntipodalPairs E = ∅ := by
        ext ⟨w₁, w₂⟩
        simp only [Metric.mem_sphereOffAntipodalPairs, mem_empty_iff_false, iff_false, not_and]
        intro hw₁ hw₂ hne hneg
        let b := Module.finBasisOfFinrankEq ℝ E h1
        have hw₁_eq : w₁ = (b.equivFun w₁ 0) • b 0 := by
          conv_lhs => rw [← b.sum_equivFun w₁]
          rw [Fin.sum_univ_one]
        have hw₂_eq : w₂ = (b.equivFun w₂ 0) • b 0 := by
          conv_lhs => rw [← b.sum_equivFun w₂]
          rw [Fin.sum_univ_one]
        have hb_norm : ‖b 0‖ ≠ 0 := norm_ne_zero_iff.mpr (b.ne_zero 0)
        have ha1 : |b.equivFun w₁ 0| * ‖b 0‖ = 1 := by
          have := mem_sphere_zero_iff_norm.mp hw₁
          rw [hw₁_eq, norm_smul, Real.norm_eq_abs] at this
          exact this
        have ha2 : |b.equivFun w₂ 0| * ‖b 0‖ = 1 := by
          have := mem_sphere_zero_iff_norm.mp hw₂
          rw [hw₂_eq, norm_smul, Real.norm_eq_abs] at this
          exact this
        have habs_eq : |b.equivFun w₁ 0| = |b.equivFun w₂ 0| :=
          mul_right_cancel₀ hb_norm (ha1.trans ha2.symm)
        rcases abs_eq_abs.mp habs_eq with hpos | hneg_a
        · exact hne (by rw [hw₁_eq, hw₂_eq, hpos])
        · exact hneg (by rw [hw₁_eq, hw₂_eq, hneg_a, neg_smul])
      rw [hemp, nhdsWithin_empty]
    have hz_zero : z = 0 := by
      let b := Module.finBasisOfFinrankEq ℝ E h1
      have hz_eq_b : z = (b.equivFun z 0) • b 0 := by
        conv_lhs => rw [← b.sum_equivFun z]; rw [Fin.sum_univ_one]
      have hu_eq_b : u = (b.equivFun u 0) • b 0 := by
        conv_lhs => rw [← b.sum_equivFun u]; rw [Fin.sum_univ_one]
      have hu0_ne : b.equivFun u 0 ≠ 0 := fun h0 ↦ by
        rw [hu_eq_b, h0, zero_smul, norm_zero] at hu_norm
        exact zero_ne_one hu_norm
      have hb0_ne : inner ℝ (b 0) (b 0) ≠ 0 :=
        (real_inner_self_pos.mpr (b.ne_zero 0)).ne'
      have hinner0 : (b.equivFun z 0) * ((b.equivFun u 0) * inner ℝ (b 0) (b 0)) = 0 := by
        have h := hzu
        rw [hz_eq_b, hu_eq_b, real_inner_smul_left, real_inner_smul_right] at h
        exact h
      have hz0 : b.equivFun z 0 = 0 := by
        rcases mul_eq_zero.mp hinner0 with h | h
        · exact h
        · rcases mul_eq_zero.mp h with h' | h'
          · exact False.elim (hu0_ne h')
          · exact False.elim (hb0_ne h')
      rw [hz_eq_b, hz0, zero_smul]
    simp only [hfilt_bot, hz_zero, norm_zero]
    exact Real.sInf_univ
  · have hlim := limsup_eq_of_ortho_decomp (f := dirWidth K) (g := fun _ ↦ (1 : ℝ))
      h2 hu_sph hzu continuousWithinAt_const (fun _ _ ↦ zero_le_one) heq_near
    simpa [deltaWidth_def] using hlim

/-- For any convex polytope $K$ and $u \in \mathcal{W}_K$, $w_K'(u) \le M_K$. -/
theorem widthUpperDeriv_le_widthLipConst_of_mem_polytopeWidthRegSet {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ConvexBody E} (hP : Convex.IsPolytope (K : Set E))
    {u : E} (hu : u ∈ polytopeWidthRegSet K) :
    widthUpperDeriv K u ≤ widthLipConst K := by
  obtain ⟨_, hu_pos_sub, hu_neg_sub⟩ := mem_polytopeWidthRegSet_iff.mp hu
  obtain ⟨A, hA_mem⟩ := Convex.supportFaceSet_nonempty K.isCompact K.nonempty u
  obtain ⟨B, hB_mem⟩ := Convex.supportFaceSet_nonempty K.isCompact K.nonempty (-u)
  have hA : Convex.supportFaceSet (K : Set E) u = {A} :=
    Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (@hu_pos_sub x hx A hA_mem))
      (singleton_subset_iff.mpr hA_mem)
  have hB : Convex.supportFaceSet (K : Set E) (-u) = {B} :=
    Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (@hu_neg_sub x hx B hB_mem))
      (singleton_subset_iff.mpr hB_mem)
  obtain ⟨h1, h2⟩ := widthUpperDeriv_eq_of_mem_polytopeWidthRegSet hP hu hA hB
  rwa [h1]

private theorem abs_dirWidth_sub_le_mul_projSphereDist_of_isPolytope {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : ConvexBody E} (hP : Convex.IsPolytope (K : Set E))
    {u v : E} (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1) :
    |dirWidth K u - dirWidth K v| ≤ widthLipConst K * Metric.projSphereDist u v := by
  have hfin_edges : {F : Set E | Convex.IsEdge (K : Set E) F}.Finite :=
    hP.finite_faces.subset fun _ h ↦ h.1
  have : Finite {F : Set E // Convex.IsEdge (K : Set E) F} := hfin_edges.to_subtype
  have hM_proper : ∀ F : {F : Set E // Convex.IsEdge (K : Set E) F},
      (vectorSpan ℝ F.1)ᗮ ≠ ⊤ := by
    intro F htop
    have hbot : vectorSpan ℝ F.1 = ⊥ := by
      simpa using congrArg (fun S : Submodule ℝ E ↦ Sᗮ) htop
    have hdim := F.2.2.2
    rw [Convex.affineDim_def, hbot, finrank_bot] at hdim
    omega
  refine abs_sub_le_mul_projSphereDist_of_even_of_sdiff_iUnion_local
    (continuous_dirWidth K).continuousOn (fun w _ ↦ dirWidth_neg K w)
    (fun F : {F : Set E // Convex.IsEdge (K : Set E) F} ↦ (vectorSpan ℝ F.1)ᗮ)
    hM_proper (widthLipConst_nonneg K) ?_ hu hv
  intro w hw ε hε
  have hw_reg : w ∈ polytopeWidthRegSet K :=
    sphere_sdiff_iUnion_edges_subset_polytopeWidthRegSet hP hw
  obtain ⟨_, hw_pos_sub, hw_neg_sub⟩ := mem_polytopeWidthRegSet_iff.mp hw_reg
  obtain ⟨A, hA_mem⟩ := Convex.supportFaceSet_nonempty K.isCompact K.nonempty w
  obtain ⟨B, hB_mem⟩ := Convex.supportFaceSet_nonempty K.isCompact K.nonempty (-w)
  have hA : Convex.supportFaceSet (K : Set E) w = {A} :=
    Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (@hw_pos_sub x hx A hA_mem))
      (singleton_subset_iff.mpr hA_mem)
  have hB : Convex.supportFaceSet (K : Set E) (-w) = {B} :=
    Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (@hw_neg_sub x hx B hB_mem))
      (singleton_subset_iff.mpr hB_mem)
  have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw.1
  have hA_supp : inner ℝ A w = K.innerSupportFun w :=
    ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K w A).mp hA_mem).2
  have hB_supp : inner ℝ B (-w) = K.innerSupportFun (-w) :=
    ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K (-w) B).mp hB_mem).2
  have hw_eq : dirWidth K w = inner ℝ (A - B) w := by
    rw [dirWidth_def, K.innerWidth_def, inner_sub_left, hA_supp, ← hB_supp, inner_neg_right]
    ring
  let c : ℝ := dirWidth K w
  let z : E := (A - B) - c • w
  have hzw : inner ℝ z w = 0 := by
    dsimp [z, c]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hw_norm, hw_eq]; ring
  have hdecomp : z + c • w = A - B := sub_add_cancel (A - B) (c • w)
  have hpyth : ‖A - B‖ ^ 2 = ‖z‖ ^ 2 + dirWidth K w ^ 2 := by
    have horth : inner ℝ z (c • w) = 0 := by rw [real_inner_smul_right, hzw, mul_zero]
    rw [← hdecomp, norm_add_sq_real, horth, norm_smul, Real.norm_of_nonneg (dirWidth_nonneg K w),
      hw_norm, mul_one]
    ring
  have hz_eq : ‖z‖ = Real.sqrt (‖A - B‖ ^ 2 - dirWidth K w ^ 2) := by
    rw [hpyth, add_sub_cancel_right, Real.sqrt_sq (norm_nonneg z)]
  have hz_le_M : ‖z‖ ≤ widthLipConst K :=
    hz_eq ▸ (widthUpperDeriv_eq_of_mem_polytopeWidthRegSet hP hw_reg hA hB).2
  have hevA := eventually_supportFaceSet_eq_singleton hP hA
  have hevB : ∀ᶠ y in nhds w, Convex.supportFaceSet (K : Set E) (-y) = {B} :=
    continuous_neg.continuousAt.eventually (eventually_supportFaceSet_eq_singleton hP hB)
  have hw_near : ∀ᶠ y in nhds w, dirWidth K y = inner ℝ (A - B) y := by
    filter_upwards [hevA, hevB] with y hyA hyB
    have hAy : inner ℝ A y = K.innerSupportFun y :=
      ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K y A).mp
        (hyA ▸ mem_singleton A)).2
    have hBy : inner ℝ B (-y) = K.innerSupportFun (-y) :=
      ((Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun K (-y) B).mp
        (hyB ▸ mem_singleton B)).2
    rw [dirWidth_def, K.innerWidth_def, inner_sub_left, hAy, ← hBy, inner_neg_right]
    ring
  have hev_p1 : ∀ᶠ p : E × E in nhds (w, w), dirWidth K p.1 = inner ℝ (A - B) p.1 :=
    (continuous_fst.continuousAt (x := (w, w))).tendsto.eventually hw_near
  have hev_p2 : ∀ᶠ p : E × E in nhds (w, w), dirWidth K p.2 = inner ℝ (A - B) p.2 :=
    (continuous_snd.continuousAt (x := (w, w))).tendsto.eventually hw_near
  have hdiff : ∀ᶠ p : E × E in nhdsWithin (w, w) (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1),
      |dirWidth K p.1 - dirWidth K p.2| ≤
        (1 : ℝ) * 1 * |inner ℝ (z + c • w) (p.1 - p.2)| := by
    filter_upwards [nhdsWithin_le_nhds (hev_p1.and hev_p2)] with p hp
    rw [hp.1, hp.2, hdecomp, ← inner_sub_right, one_mul, one_mul]
  obtain ⟨δ, hδ, hlip⟩ := local_projSphereDist_bound_of_ortho_decomp
    continuousWithinAt_const (fun _ _ ↦ zero_le_one) hdiff ε hε
  refine ⟨δ, hδ, fun w' hw' w'' hw'' dw' dw'' ↦ ?_⟩
  refine (hlip w' hw' w'' hw'' dw' dw'').trans ?_
  rw [one_pow, one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (Metric.projSphereDist_nonneg w' w'')

/-- **Theorem 2, Part (1)** (`arXiv:2406.12537`, Section 2, Theorem 2): for any convex body
$K \subset E$ with nonempty interior and any $u, v \in S^{n-1}$,
$$|w_K(u) - w_K(v)| \le M_K\,\rho(u, v).$$ -/
theorem abs_dirWidth_sub_le_mul_projSphereDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    {u v : E} (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1) :
    |dirWidth K u - dirWidth K v| ≤ widthLipConst K * Metric.projSphereDist u v := by
  obtain ⟨K_seq, hP_seq, hsub_seq, hanti_seq, hiInter_seq⟩ :=
    exists_antitone_polytope_iInter_eq hK
  have hlhs : Tendsto (fun j ↦ |dirWidth (K_seq j) u - dirWidth (K_seq j) v|) atTop
      (nhds |dirWidth K u - dirWidth K v|) :=
    ((tendsto_dirWidth_of_antitone_iInter hsub_seq hanti_seq hiInter_seq u).sub
      (tendsto_dirWidth_of_antitone_iInter hsub_seq hanti_seq hiInter_seq v)).abs
  have hrhs : Tendsto (fun j ↦ widthLipConst (K_seq j) * Metric.projSphereDist u v) atTop
      (nhds (widthLipConst K * Metric.projSphereDist u v)) :=
    (tendsto_widthLipConst_of_antitone_iInter hsub_seq hanti_seq hiInter_seq).mul tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun j ↦
    abs_dirWidth_sub_le_mul_projSphereDist_of_isPolytope (hP_seq j) hu hv)

/-- **Theorem 2, Part (1) (quotient form)** (`arXiv:2406.12537`, Section 2, Theorem 2): for any
convex body $K \subset E$ with nonempty interior and any $u, v \in S^{n-1}$ with $u \ne \pm v$,
$$\Delta w_K(u, v) = \frac{|w_K(u) - w_K(v)|}{\rho(u, v)} \le M_K.$$ -/
theorem deltaWidth_le_widthLipConst {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    {u v : E} (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1)
    (hne : u ≠ v) (hneg : u ≠ -v) :
    deltaWidth K u v ≤ widthLipConst K := by
  rw [deltaWidth_def, div_le_iff₀ ((Metric.projSphereDist_pos_iff hu hv).mpr ⟨hne, hneg⟩)]
  exact abs_dirWidth_sub_le_mul_projSphereDist hK hu hv

/-! ### Part (2a): Diameter regular set $\mathcal{R}_K$ and transverse diametral chords -/

/-- The diameter-regular direction set $\mathcal{R}_K \subseteq S^{n-1}$ of a convex polytope $K$,
consisting of unit directions $u$ not lying in $\mathrm{vectorSpan}_{\mathbb{R}} D$ of any
$n$-element subset $D \subseteq V(K)$ of vertices ($n = \mathrm{finrank}_{\mathbb{R}} E$). -/
def polytopeDiamRegSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) : Set E :=
  {u ∈ sphere (0 : E) 1 |
    ∀ D : Finset E, (D : Set E) ⊆ (K : Set E).extremePoints ℝ →
      D.card = Module.finrank ℝ E → u ∉ vectorSpan ℝ (D : Set E)}

/-- Definitional unfolding of `polytopeDiamRegSet`. -/
theorem polytopeDiamRegSet_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) :
    polytopeDiamRegSet K =
      {u ∈ sphere (0 : E) 1 |
        ∀ D : Finset E, (D : Set E) ⊆ (K : Set E).extremePoints ℝ →
          D.card = Module.finrank ℝ E → u ∉ vectorSpan ℝ (D : Set E)} := (rfl)

/-- Membership characterization for `polytopeDiamRegSet`. -/
@[simp, grind =]
theorem mem_polytopeDiamRegSet_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ConvexBody E} {u : E} :
    u ∈ polytopeDiamRegSet K ↔
      u ∈ sphere (0 : E) 1 ∧
      ∀ D : Finset E, (D : Set E) ⊆ (K : Set E).extremePoints ℝ →
        D.card = Module.finrank ℝ E → u ∉ vectorSpan ℝ (D : Set E) := Iff.rfl

lemma dirDiam_pos_of_nonempty_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    0 < dirDiam K u := by
  obtain ⟨x₀, hx₀⟩ := hK
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have hmem : x₀ + (r / 2 : ℝ) • u ∈ (K : Set E) := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
      Real.norm_of_nonneg (by positivity)]
    exact half_lt_self hr
  exact (half_pos hr).trans_le
    (le_dirDiam_of_mem hu_ne (half_pos hr).le (interior_subset hx₀) hmem)

private lemma exists_finset_subset_finrank_vectorSpan {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hSne : S.Nonempty) :
    ∃ T : Finset E, (T : Set E) ⊆ S ∧
      T.card ≤ Module.finrank ℝ (vectorSpan ℝ S) + 1 ∧
      vectorSpan ℝ S ≤ vectorSpan ℝ (T : Set E) := by
  classical
  obtain ⟨s₀, hs₀⟩ := hSne
  let W : Submodule ℝ E := vectorSpan ℝ S
  let G : Set E := (fun s : E ↦ s - s₀) '' S
  have hspanG : Submodule.span ℝ G = W := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      exact vsub_mem_vectorSpan ℝ hs hs₀
    · dsimp [W]; rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have h1 : a - s₀ ∈ Submodule.span ℝ G := Submodule.subset_span ⟨a, ha, rfl⟩
      have h2 : b - s₀ ∈ Submodule.span ℝ G := Submodule.subset_span ⟨b, hb, rfl⟩
      dsimp only
      rw [vsub_eq_sub, show a - b = (a - s₀) - (b - s₀) by abel]
      exact Submodule.sub_mem _ h1 h2
  obtain ⟨B, hB_sub, hB_span, hB_ind⟩ := exists_linearIndependent ℝ G
  rw [hspanG] at hB_span
  have hB_fin : B.Finite := hB_ind.finite
  let Bfin : Finset E := hB_fin.toFinset
  have hB_card : Bfin.card ≤ Module.finrank ℝ W := by
    have : Fintype B := hB_fin.fintype
    have hcard_eq_finrank : Module.finrank ℝ (Submodule.span ℝ B) = Fintype.card B := by
      have h := finrank_span_eq_card hB_ind
      rwa [Subtype.range_coe] at h
    have hfin_eq : B.toFinset = Bfin := by ext x; simp [Bfin]
    have hcard_eq : Fintype.card B = Bfin.card := by rw [← hfin_eq, Set.toFinset_card]
    rw [← hB_span, hcard_eq_finrank, hcard_eq]
  have hchoose : ∀ g ∈ Bfin, ∃ s ∈ S, s - s₀ = g := fun g hg ↦
    hB_sub (hB_fin.mem_toFinset.mp hg)
  choose φ hφS hφ_eq using hchoose
  let T : Finset E := insert s₀ (Bfin.attach.image fun g ↦ φ g.1 g.2)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx_img
    · exact hs₀
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hx_img
      exact hφS g.1 g.2
  · calc T.card ≤ (Bfin.attach.image fun g ↦ φ g.1 g.2).card + 1 := Finset.card_insert_le _ _
      _ ≤ Bfin.attach.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = Bfin.card + 1 := by rw [Finset.card_attach]
      _ ≤ Module.finrank ℝ W + 1 := Nat.add_le_add_right hB_card 1
  · dsimp only [W] at hB_span
    rw [← hB_span, Submodule.span_le]
    intro g hgB
    have hg_fin : g ∈ Bfin := hB_fin.mem_toFinset.mpr hgB
    have hs_mem : φ g hg_fin ∈ (T : Set E) :=
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨g, hg_fin⟩, Finset.mem_attach _ _, rfl⟩))
    have hs₀_mem : s₀ ∈ (T : Set E) := Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    rw [← hφ_eq g hg_fin]
    exact vsub_mem_vectorSpan ℝ hs_mem hs₀_mem

/-- For every diameter-regular unit direction $u \in \mathcal{R}_K$ of a convex polytope $K$
with nonempty interior, there exists a diametral chord $[AB]$ in direction $u$ whose minimal
faces $F_1 = \mathrm{minimalFace}_K(A)$ and $F_2 = \mathrm{minimalFace}_K(B)$ satisfy
$\mathrm{dir}(F_1) \cap \mathrm{dir}(F_2) = \{0\}$,
$u \notin \mathrm{dir}(F_1) + \mathrm{dir}(F_2)$,
and $\dim(\mathrm{dir}(F_1) + \mathrm{dir}(F_2)) + 1 = \dim E$. -/
theorem exists_good_diametralChord_of_mem_polytopeDiamRegSet {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hP : Convex.IsPolytope (K : Set E))
    (hK : (interior (K : Set E)).Nonempty) {u : E} (hu : u ∈ polytopeDiamRegSet K) :
    ∃ A B : E, A ∈ K ∧ B ∈ K ∧ B - A = dirDiam K u • u ∧
      let F₁ := Convex.minimalFace (K : Set E) A
      let F₂ := Convex.minimalFace (K : Set E) B
      vectorSpan ℝ F₁ ⊓ vectorSpan ℝ F₂ = ⊥ ∧
      u ∉ (vectorSpan ℝ F₁ ⊔ vectorSpan ℝ F₂ : Submodule ℝ E) ∧
      Module.finrank ℝ (vectorSpan ℝ F₁ ⊔ vectorSpan ℝ F₂ : Submodule ℝ E) + 1 =
        Module.finrank ℝ E := by
  classical
  have hu_sph : u ∈ sphere (0 : E) 1 := hu.1
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have hd_pos : 0 < dirDiam K u := dirDiam_pos_of_nonempty_interior hK hu_sph
  have hnot_sup : ∀ {x y : E} (hx : x ∈ K) (hy : y ∈ K), y - x = dirDiam K u • u →
      u ∉ (vectorSpan ℝ (Convex.minimalFace (K : Set E) x) ⊔
        vectorSpan ℝ (Convex.minimalFace (K : Set E) y) : Submodule ℝ E) := by
    intro x y hx hy hxy hu_mem
    obtain ⟨w₁, hw₁, w₂, hw₂, hw_sum⟩ := Submodule.mem_sup.mp hu_mem
    let F₁ := Convex.minimalFace (K : Set E) x
    let F₂ := Convex.minimalFace (K : Set E) y
    have hF₁_face := Convex.isFace_minimalFace hP hx
    have hF₂_face := Convex.isFace_minimalFace hP hy
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
      (eventually_add_smul_mem_of_mem_intrinsicInterior
        (Convex.mem_intrinsicInterior_minimalFace hP hx)
        ((vectorSpan ℝ F₁).neg_mem hw₁))
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
      (eventually_add_smul_mem_of_mem_intrinsicInterior
        (Convex.mem_intrinsicInterior_minimalFace hP hy) hw₂)
    let t : ℝ := min (δ₁ / 2) (δ₂ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ₁) (half_pos hδ₂)
    have hx' : x + (-t) • w₁ ∈ F₁ := by
      have h1 := hball₁ (y := t) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ₁))
      rw [smul_neg, ← neg_smul] at h1
      exact h1
    have hy' : y + t • w₂ ∈ F₂ :=
      hball₂ (y := t) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ₂))
    have hdiff_eq : (y + t • w₂) - (x + (-t) • w₁) = (dirDiam K u + t) • u := by
      have h1 : (y + t • w₂) - (x + (-t) • w₁) = (y - x) + t • (w₁ + w₂) := by
        simp only [neg_smul]; module
      rw [h1, hxy, hw_sum, add_smul]
    have hle := le_dirDiam_of_mem (t := dirDiam K u + t) hu_ne (by linarith)
      (hF₁_face.subset hx')
      (by
        have hsum_eq : (x + (-t) • w₁) + (dirDiam K u + t) • u = y + t • w₂ := by
          rw [← hdiff_eq]; abel
        rw [hsum_eq]; exact hF₂_face.subset hy')
    linarith
  have hdim_sup : ∀ {x y : E} (hx : x ∈ K) (hy : y ∈ K), y - x = dirDiam K u • u →
      Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace (K : Set E) x) ⊔
        vectorSpan ℝ (Convex.minimalFace (K : Set E) y) : Submodule ℝ E) + 1 =
        Module.finrank ℝ E := by
    intro x y hx hy hxy
    let F₁ := Convex.minimalFace (K : Set E) x
    let F₂ := Convex.minimalFace (K : Set E) y
    let W : Submodule ℝ E := vectorSpan ℝ F₁ ⊔ vectorSpan ℝ F₂
    have huW : u ∉ W := hnot_sup hx hy hxy
    have hW_ne_top : W ≠ ⊤ := fun htop ↦ huW (htop ▸ Submodule.mem_top)
    have hW_lt : Module.finrank ℝ W < Module.finrank ℝ E :=
      Submodule.finrank_lt hW_ne_top
    have hE_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
    by_contra hne_dim
    have hW_le : Module.finrank ℝ W + 1 ≤ Module.finrank ℝ E - 1 := by
      set dW := Module.finrank ℝ W
      set dE := Module.finrank ℝ E
      omega
    let V : Set E := (K : Set E).extremePoints ℝ
    let V_sub : Set E := V ∩ (F₁ ∪ F₂)
    have hF₁_face := Convex.isFace_minimalFace hP hx
    have hF₂_face := Convex.isFace_minimalFace hP hy
    have hsub_hull : F₁ ∪ F₂ ⊆ convexHull ℝ V_sub := by
      rintro z (hz₁ | hz₂)
      · dsimp only [F₁] at hz₁
        rw [hF₁_face.eq_convexHull_extremePoints hP] at hz₁
        exact convexHull_mono
          (fun w (hw : w ∈ V ∩ F₁) ↦ (⟨hw.1, Or.inl hw.2⟩ : w ∈ V_sub)) hz₁
      · dsimp only [F₂] at hz₂
        rw [hF₂_face.eq_convexHull_extremePoints hP] at hz₂
        exact convexHull_mono
          (fun w (hw : w ∈ V ∩ F₂) ↦ (⟨hw.1, Or.inr hw.2⟩ : w ∈ V_sub)) hz₂
    have hu_in_Vsub : u ∈ vectorSpan ℝ V_sub := by
      have hvec_sub : vectorSpan ℝ (F₁ ∪ F₂) ≤ vectorSpan ℝ V_sub := by
        rw [← direction_affineSpan, ← direction_affineSpan, ← affineSpan_convexHull V_sub]
        exact AffineSubspace.direction_le (affineSpan_mono ℝ hsub_hull)
      have hyx_mem : y - x ∈ vectorSpan ℝ (F₁ ∪ F₂) :=
        vsub_mem_vectorSpan ℝ (Or.inr (Convex.mem_minimalFace (K : Set E) y))
          (Or.inl (Convex.mem_minimalFace (K : Set E) x))
      rw [hxy] at hyx_mem
      have hu_mem_F : u ∈ vectorSpan ℝ (F₁ ∪ F₂) := by
        have := (vectorSpan ℝ (F₁ ∪ F₂)).smul_mem (dirDiam K u)⁻¹ hyx_mem
        rwa [smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul] at this
      exact hvec_sub hu_mem_F
    have hVsub_ne : V_sub.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h1 := hF₁_face.eq_convexHull_extremePoints hP
      have hV1 : V ∩ F₁ = ∅ := by
        ext w; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        intro (hw : w ∈ V ∩ F₁)
        have hmem : w ∈ V_sub := ⟨hw.1, Or.inl hw.2⟩
        rw [hemp] at hmem
        exact hmem
      rw [hV1, convexHull_empty] at h1
      exact (Convex.minimalFace_nonempty (K : Set E) x).ne_empty h1
    obtain ⟨T, hT_sub, hT_card, hT_span⟩ := exists_finset_subset_finrank_vectorSpan hVsub_ne
    have hV_fin : V.Finite := hP.extremePoints_finite
    let Vfin : Finset E := hV_fin.toFinset
    have hVfin_coe : (Vfin : Set E) = V := Set.Finite.coe_toFinset _
    have hV_card : Module.finrank ℝ E + 1 ≤ Vfin.card := by
      have htop_K : vectorSpan ℝ (K : Set E) = ⊤ := by
        rw [eq_top_iff]; intro v _
        obtain ⟨p₀, hp₀⟩ := hK
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
        let t : ℝ := r / (2 * (‖v‖ + 1))
        have ht : 0 < t := div_pos hr (by positivity)
        have hm : p₀ + t • v ∈ (K : Set E) := interior_subset <| hball <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht.le]
          dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg v]
        have hs : t • v ∈ vectorSpan ℝ (K : Set E) := by
          simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hm (interior_subset hp₀)
        simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ (K : Set E)).smul_mem t⁻¹ hs
      have hK_hull : (K : Set E) = convexHull ℝ (Vfin : Set E) := by
        rw [hVfin_coe]; exact hP.convexHull_extremePoints
      have hdim_V :
          Module.finrank ℝ (vectorSpan ℝ (Vfin : Set E)) = Module.finrank ℝ E := by
        have h1 : vectorSpan ℝ (Vfin : Set E) = ⊤ := by
          calc vectorSpan ℝ (Vfin : Set E)
              = (affineSpan ℝ (Vfin : Set E)).direction := (direction_affineSpan ℝ _).symm
            _ = (affineSpan ℝ (convexHull ℝ (Vfin : Set E))).direction := by
                  rw [affineSpan_convexHull]
            _ = (affineSpan ℝ (K : Set E)).direction := by rw [← hK_hull]
            _ = vectorSpan ℝ (K : Set E) := direction_affineSpan ℝ _
            _ = ⊤ := htop_K
        rw [h1, finrank_top]
      have hVne : Vfin.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.coe_empty, convexHull_empty] at hK_hull
        exact K.nonempty.ne_empty hK_hull
      have hle := finrank_vectorSpan_image_finset_le ℝ (id : E → E) Vfin
        (Nat.sub_add_cancel hVne.card_pos).symm
      rw [Finset.coe_image, Set.image_id, hdim_V] at hle
      omega
    have hT_sub_Vfin : T ⊆ Vfin := fun z hz ↦
      hV_fin.mem_toFinset.mpr (hT_sub (Finset.mem_coe.mpr hz)).1
    have hV_sub_W : V_sub ⊆ F₁ ∪ F₂ := inter_subset_right
    have hfin_Vsub : Module.finrank ℝ (vectorSpan ℝ V_sub) ≤ Module.finrank ℝ W + 1 := by
      have h1 : vectorSpan ℝ V_sub ≤ vectorSpan ℝ (F₁ ∪ F₂) := vectorSpan_mono ℝ hV_sub_W
      have h2 : vectorSpan ℝ (F₁ ∪ F₂) = W ⊔ ℝ ∙ u := by
        refine le_antisymm ?_ ?_
        · rw [vectorSpan_def, Submodule.span_le]
          rintro _ ⟨a, ha, b, hb, rfl⟩
          have ha_mem : a - x ∈ W ⊔ ℝ ∙ u := by
            rcases ha with ha1 | ha2
            · exact Submodule.mem_sup_left
                (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ ha1
                  (Convex.mem_minimalFace (K : Set E) x)))
            · have heq : a - x = (a - y) + (y - x) := by abel
              rw [heq, hxy]
              exact Submodule.add_mem (W ⊔ ℝ ∙ u)
                (Submodule.mem_sup_left (Submodule.mem_sup_right (vsub_mem_vectorSpan ℝ ha2
                  (Convex.mem_minimalFace (K : Set E) y))))
                (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨dirDiam K u, rfl⟩))
          have hb_mem : b - x ∈ W ⊔ ℝ ∙ u := by
            rcases hb with hb1 | hb2
            · exact Submodule.mem_sup_left
                (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hb1
                  (Convex.mem_minimalFace (K : Set E) x)))
            · have heq : b - x = (b - y) + (y - x) := by abel
              rw [heq, hxy]
              exact Submodule.add_mem (W ⊔ ℝ ∙ u)
                (Submodule.mem_sup_left (Submodule.mem_sup_right (vsub_mem_vectorSpan ℝ hb2
                  (Convex.mem_minimalFace (K : Set E) y))))
                (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨dirDiam K u, rfl⟩))
          dsimp only
          rw [vsub_eq_sub, show a - b = (a - x) - (b - x) by abel]
          exact Submodule.sub_mem (W ⊔ ℝ ∙ u) ha_mem hb_mem
        · rintro z hz
          obtain ⟨w, hwW, v_u, hvu, rfl⟩ := Submodule.mem_sup.mp hz
          have hw_mem : w ∈ vectorSpan ℝ (F₁ ∪ F₂) := by
            obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hwW
            exact (vectorSpan ℝ (F₁ ∪ F₂)).add_mem
              (vectorSpan_mono ℝ subset_union_left hw₁)
              (vectorSpan_mono ℝ subset_union_right hw₂)
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvu
          have hyx : y - x ∈ vectorSpan ℝ (F₁ ∪ F₂) :=
            vsub_mem_vectorSpan ℝ (Or.inr (Convex.mem_minimalFace (K : Set E) y))
              (Or.inl (Convex.mem_minimalFace (K : Set E) x))
          rw [hxy] at hyx
          have hu_mem : u ∈ vectorSpan ℝ (F₁ ∪ F₂) := by
            have := (vectorSpan ℝ (F₁ ∪ F₂)).smul_mem (dirDiam K u)⁻¹ hyx
            rwa [smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul] at this
          exact (vectorSpan ℝ (F₁ ∪ F₂)).add_mem hw_mem
            ((vectorSpan ℝ (F₁ ∪ F₂)).smul_mem r hu_mem)
      have hdim_sup_u :
          Module.finrank ℝ ((W ⊔ ℝ ∙ u : Submodule ℝ E)) = Module.finrank ℝ W + 1 := by
        have hdisj : Disjoint W (ℝ ∙ u) := by
          rw [Submodule.disjoint_def]
          intro z hzW hzu_span
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hzu_span
          by_cases hr0 : r = 0
          · simp [hr0]
          · exfalso; apply huW
            have := W.smul_mem r⁻¹ hzW
            rwa [smul_smul, inv_mul_cancel₀ hr0, one_smul] at this
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ u)
        rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hu_ne] at h1
        exact h1
      have hle_sup := Submodule.finrank_mono h1
      rw [h2, hdim_sup_u] at hle_sup
      exact hle_sup
    have hT_le_n : T.card ≤ Module.finrank ℝ E := by
      set dW := Module.finrank ℝ W
      set dE := Module.finrank ℝ E
      set dV := Module.finrank ℝ (vectorSpan ℝ V_sub)
      omega
    obtain ⟨S, hSV, hS_card⟩ := Finset.exists_subset_card_eq (s := Vfin \ T)
      (n := Module.finrank ℝ E - T.card) (by rw [Finset.card_sdiff_of_subset hT_sub_Vfin]; omega)
    let D : Finset E := T ∪ S
    have hTD : T ⊆ D := Finset.subset_union_left
    have hDV : D ⊆ Vfin := Finset.union_subset hT_sub_Vfin (hSV.trans Finset.sdiff_subset)
    have hD_card : D.card = Module.finrank ℝ E := by
      have hdisj : Disjoint T S := Finset.disjoint_left.mpr fun z hzT hzS ↦
        (Finset.mem_sdiff.mp (hSV hzS)).2 hzT
      rw [Finset.card_union_of_disjoint hdisj, hS_card]
      omega
    have hD_sub_V : (D : Set E) ⊆ V := (Finset.coe_subset.mpr hDV).trans hVfin_coe.subset
    have hu_in_D : u ∈ vectorSpan ℝ (D : Set E) :=
      vectorSpan_mono ℝ (Finset.coe_subset.mpr hTD) (hT_span hu_in_Vsub)
    exact hu.2 D hD_sub_V hD_card hu_in_D
  suffices hind : ∀ m : ℕ, ∀ x y : E, x ∈ K → y ∈ K → y - x = dirDiam K u • u →
      Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace (K : Set E) x)) +
        Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace (K : Set E) y)) ≤ m →
      ∃ A B : E, A ∈ K ∧ B ∈ K ∧ B - A = dirDiam K u • u ∧
        vectorSpan ℝ (Convex.minimalFace (K : Set E) A) ⊓
          vectorSpan ℝ (Convex.minimalFace (K : Set E) B) = ⊥ by
    obtain ⟨x₀, hx₀, hy₀⟩ := exists_chord_eq_dirDiam K hu_ne
    have hyx₀ : (x₀ + dirDiam K u • u) - x₀ = dirDiam K u • u := add_sub_cancel_left _ _
    obtain ⟨A, B, hA, hB, hBA, hinf⟩ := hind _ x₀ (x₀ + dirDiam K u • u) hx₀ hy₀ hyx₀ le_rfl
    exact ⟨A, B, hA, hB, hBA, hinf, hnot_sup hA hB hBA, hdim_sup hA hB hBA⟩
  intro m
  induction m with
  | zero =>
    intro x y hx hy hxy hm
    have h0x :
        Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace (K : Set E) x)) = 0 := by omega
    have hbot : vectorSpan ℝ (Convex.minimalFace (K : Set E) x) = ⊥ :=
      Submodule.finrank_eq_zero.mp h0x
    exact ⟨x, y, hx, hy, hxy, by rw [hbot, bot_inf_eq]⟩
  | succ m ih =>
    intro x y hx hy hxy hm
    let F₁ := Convex.minimalFace (K : Set E) x
    let F₂ := Convex.minimalFace (K : Set E) y
    let W₁ := vectorSpan ℝ F₁
    let W₂ := vectorSpan ℝ F₂
    by_cases hinf : W₁ ⊓ W₂ = ⊥
    · exact ⟨x, y, hx, hy, hxy, hinf⟩
    · have hex : ∃ w : E, w ∈ W₁ ⊓ W₂ ∧ w ≠ 0 := by
        by_contra hall; push Not at hall
        exact hinf (eq_bot_iff.mpr fun w hw ↦ hall w hw)
      obtain ⟨w, hw_inf, hw_ne⟩ := hex
      have hw₁ : w ∈ W₁ := (Submodule.mem_inf.mp hw_inf).1
      have hw₂ : w ∈ W₂ := (Submodule.mem_inf.mp hw_inf).2
      have hF₁_face := Convex.isFace_minimalFace hP hx
      have hF₂_face := Convex.isFace_minimalFace hP hy
      let S₁ : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + t • w ∈ F₁}
      let S₂ : Set ℝ := {t : ℝ | 0 ≤ t ∧ y + t • w ∈ F₂}
      have hS₁_cpt : IsCompact S₁ := by
        have heq : S₁ = Set.Icc (0 : ℝ) (Metric.diam (K : Set E) / ‖w‖) ∩
            (fun t : ℝ ↦ x + t • w) ⁻¹' F₁ := by
          ext t; simp only [S₁, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage]
          refine ⟨fun ⟨ht0, hxt⟩ ↦ ⟨⟨ht0, ?_⟩, hxt⟩, fun ⟨⟨ht0, _⟩, hxt⟩ ↦ ⟨ht0, hxt⟩⟩
          rw [le_div_iff₀ (norm_pos_iff.mpr hw_ne)]
          calc t * ‖w‖ = ‖t • w‖ := by rw [norm_smul, Real.norm_of_nonneg ht0]
            _ = dist (x + t • w) x := by rw [dist_eq_norm, add_sub_cancel_left]
            _ ≤ Metric.diam (K : Set E) :=
                Metric.dist_le_diam_of_mem K.isBounded (hF₁_face.subset hxt) hx
        rw [heq]
        exact isCompact_Icc.inter_right ((hF₁_face.isCompact K.isCompact).isClosed.preimage
          (by fun_prop))
      have hS₂_cpt : IsCompact S₂ := by
        have heq : S₂ = Set.Icc (0 : ℝ) (Metric.diam (K : Set E) / ‖w‖) ∩
            (fun t : ℝ ↦ y + t • w) ⁻¹' F₂ := by
          ext t; simp only [S₂, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage]
          refine ⟨fun ⟨ht0, hyt⟩ ↦ ⟨⟨ht0, ?_⟩, hyt⟩, fun ⟨⟨ht0, _⟩, hyt⟩ ↦ ⟨ht0, hyt⟩⟩
          rw [le_div_iff₀ (norm_pos_iff.mpr hw_ne)]
          calc t * ‖w‖ = ‖t • w‖ := by rw [norm_smul, Real.norm_of_nonneg ht0]
            _ = dist (y + t • w) y := by rw [dist_eq_norm, add_sub_cancel_left]
            _ ≤ Metric.diam (K : Set E) :=
                Metric.dist_le_diam_of_mem K.isBounded (hF₂_face.subset hyt) hy
        rw [heq]
        exact isCompact_Icc.inter_right ((hF₂_face.isCompact K.isCompact).isClosed.preimage
          (by fun_prop))
      obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := hS₁_cpt.exists_isGreatest
        ⟨0, le_rfl, by rw [zero_smul, add_zero]; exact Convex.mem_minimalFace (K : Set E) x⟩
      obtain ⟨t₂, ht₂_mem, ht₂_max⟩ := hS₂_cpt.exists_isGreatest
        ⟨0, le_rfl, by rw [zero_smul, add_zero]; exact Convex.mem_minimalFace (K : Set E) y⟩
      let t₀ : ℝ := min t₁ t₂
      have ht₀_nn : 0 ≤ t₀ := le_min ht₁_mem.1 ht₂_mem.1
      have hx'_F₁ : x + t₀ • w ∈ F₁ := by
        by_cases hle12 : t₁ ≤ t₂
        · have : t₀ = t₁ := min_eq_left hle12
          rw [this]; exact ht₁_mem.2
        · push Not at hle12
          have : t₀ = t₂ := min_eq_right hle12.le
          rw [this]
          have hlam : t₂ / t₁ ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg ht₂_mem.1 ht₁_mem.1, (div_le_one (by linarith)).mpr hle12.le⟩
          have hcomb := (hF₁_face.convex K.convex) (Convex.mem_minimalFace (K : Set E) x)
            ht₁_mem.2 (sub_nonneg.mpr hlam.2) hlam.1 (sub_add_cancel 1 (t₂ / t₁))
          have heq : (1 - t₂ / t₁) • x + (t₂ / t₁) • (x + t₁ • w) = x + t₂ • w := by
            have ht₁_pos : 0 < t₁ := by linarith
            rw [smul_add, smul_smul, div_mul_cancel₀ t₂ ht₁_pos.ne', ← add_assoc, ← add_smul,
              sub_add_cancel, one_smul]
          rwa [heq] at hcomb
      have hy'_F₂ : y + t₀ • w ∈ F₂ := by
        by_cases hle21 : t₂ ≤ t₁
        · have : t₀ = t₂ := min_eq_right hle21
          rw [this]; exact ht₂_mem.2
        · push Not at hle21
          have : t₀ = t₁ := min_eq_left hle21.le
          rw [this]
          have hlam : t₁ / t₂ ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg ht₁_mem.1 ht₂_mem.1, (div_le_one (by linarith)).mpr hle21.le⟩
          have hcomb := (hF₂_face.convex K.convex) (Convex.mem_minimalFace (K : Set E) y)
            ht₂_mem.2 (sub_nonneg.mpr hlam.2) hlam.1 (sub_add_cancel 1 (t₁ / t₂))
          have heq : (1 - t₁ / t₂) • y + (t₁ / t₂) • (y + t₂ • w) = y + t₁ • w := by
            have ht₂_pos : 0 < t₂ := by linarith
            rw [smul_add, smul_smul, div_mul_cancel₀ t₁ ht₂_pos.ne', ← add_assoc, ← add_smul,
              sub_add_cancel, one_smul]
          rwa [heq] at hcomb
      have hdim_drop :
          Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace (K : Set E) (x + t₀ • w))) +
            Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace (K : Set E) (y + t₀ • w))) <
          Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace (K : Set E) x)) +
            Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace (K : Set E) y)) := by
        have hsub₁ : Convex.minimalFace (K : Set E) (x + t₀ • w) ⊆ F₁ :=
          Convex.minimalFace_subset hF₁_face hx'_F₁
        have hsub₂ : Convex.minimalFace (K : Set E) (y + t₀ • w) ⊆ F₂ :=
          Convex.minimalFace_subset hF₂_face hy'_F₂
        have hle₁ : Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace (K : Set E) (x + t₀ • w))) ≤
            Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace (K : Set E) x)) :=
          Submodule.finrank_mono (vectorSpan_mono ℝ hsub₁)
        have hle₂ : Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace (K : Set E) (y + t₀ • w))) ≤
            Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace (K : Set E) y)) :=
          Submodule.finrank_mono (vectorSpan_mono ℝ hsub₂)
        by_cases hle12 : t₁ ≤ t₂
        · have ht₀_eq : t₀ = t₁ := min_eq_left hle12
          have hnot_ri : x + t₀ • w ∉ intrinsicInterior ℝ F₁ := by
            intro hri
            obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
              (eventually_add_smul_mem_of_mem_intrinsicInterior hri hw₁)
            have hmem_s : x + (t₀ + δ / 2) • w ∈ F₁ := by
              have h1 := hball (y := δ / 2) (by
                rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
                exact half_lt_self hδ)
              rwa [add_smul, ← add_assoc]
            have hle_t₁ := ht₁_max ⟨by linarith [half_pos hδ], hmem_s⟩
            linarith [half_pos hδ]
          have hne_F₁ : Convex.minimalFace (K : Set E) (x + t₀ • w) ≠ F₁ := fun heq ↦
            hnot_ri ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hF₁_face
              (hF₁_face.subset hx'_F₁)).mp heq.symm)
          have hlt₁ :
              Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace (K : Set E) (x + t₀ • w))) <
                Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace (K : Set E) x)) := by
            refine lt_of_le_of_ne hle₁ fun heq_dim ↦ hne_F₁ ?_
            have hspan_eq : vectorSpan ℝ (Convex.minimalFace (K : Set E) (x + t₀ • w)) = W₁ :=
              Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hsub₁) heq_dim
            have haff_eq : affineSpan ℝ (Convex.minimalFace (K : Set E) (x + t₀ • w)) =
                affineSpan ℝ F₁ := by
              refine AffineSubspace.ext_of_direction_eq ?_
                ⟨x + t₀ • w, subset_affineSpan ℝ _ (Convex.mem_minimalFace (K : Set E) _),
                  subset_affineSpan ℝ _ hx'_F₁⟩
              rw [direction_affineSpan, direction_affineSpan, hspan_eq]
            have hri_F₁ := mem_intrinsicInterior_of_subset_of_affineSpan_eq
              (Convex.mem_intrinsicInterior_minimalFace hP (hF₁_face.subset hx'_F₁))
              hsub₁ haff_eq
            exact ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hF₁_face
              (hF₁_face.subset hx'_F₁)).mpr hri_F₁).symm
          omega
        · push Not at hle12
          have ht₀_eq : t₀ = t₂ := min_eq_right hle12.le
          have hnot_ri : y + t₀ • w ∉ intrinsicInterior ℝ F₂ := by
            intro hri
            obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
              (eventually_add_smul_mem_of_mem_intrinsicInterior hri hw₂)
            have hmem_s : y + (t₀ + δ / 2) • w ∈ F₂ := by
              have h1 := hball (y := δ / 2) (by
                rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
                exact half_lt_self hδ)
              rwa [add_smul, ← add_assoc]
            have hle_t₂ := ht₂_max ⟨by linarith [half_pos hδ], hmem_s⟩
            linarith [half_pos hδ]
          have hne_F₂ : Convex.minimalFace (K : Set E) (y + t₀ • w) ≠ F₂ := fun heq ↦
            hnot_ri ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hF₂_face
              (hF₂_face.subset hy'_F₂)).mp heq.symm)
          have hlt₂ :
              Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace (K : Set E) (y + t₀ • w))) <
                Module.finrank ℝ (vectorSpan ℝ (Convex.minimalFace (K : Set E) y)) := by
            refine lt_of_le_of_ne hle₂ fun heq_dim ↦ hne_F₂ ?_
            have hspan_eq : vectorSpan ℝ (Convex.minimalFace (K : Set E) (y + t₀ • w)) = W₂ :=
              Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hsub₂) heq_dim
            have haff_eq : affineSpan ℝ (Convex.minimalFace (K : Set E) (y + t₀ • w)) =
                affineSpan ℝ F₂ := by
              refine AffineSubspace.ext_of_direction_eq ?_
                ⟨y + t₀ • w, subset_affineSpan ℝ _ (Convex.mem_minimalFace (K : Set E) _),
                  subset_affineSpan ℝ _ hy'_F₂⟩
              rw [direction_affineSpan, direction_affineSpan, hspan_eq]
            have hri_F₂ := mem_intrinsicInterior_of_subset_of_affineSpan_eq
              (Convex.mem_intrinsicInterior_minimalFace hP (hF₂_face.subset hy'_F₂))
              hsub₂ haff_eq
            exact ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hF₂_face
              (hF₂_face.subset hy'_F₂)).mpr hri_F₂).symm
          omega
      exact ih (x + t₀ • w) (y + t₀ • w) (hF₁_face.subset hx'_F₁) (hF₂_face.subset hy'_F₂)
        (by rw [add_sub_add_right_eq_sub, hxy]) (by omega)

end Papers.arxiv_2406_12537
