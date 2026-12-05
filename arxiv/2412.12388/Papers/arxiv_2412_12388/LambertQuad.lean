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
# Spherical Quadrilaterals with Three Right Angles (`arXiv:2412.12388` Section 3)

Formalization of Section 3 of Marek Lassak (`arXiv:2412.12388`): for every convex spherical
quadrilateral $Q = abcd$ on $S^2$ with right angles at $a$, $b$, and $c$ and consecutive side
lengths $\kappa = |ab|$, $\lambda = |bc|$, $\mu = |cd|$, and $\nu = |da|$, all four sides lie
strictly in $(0, \pi / 2)$ and satisfy four trigonometric relations connecting $\kappa, \lambda,
\mu, \nu$. We also prove that the 2-parameter coordinate model from
`PaperLib.Geometry.Sphere.LambertQuad` realizes convex spherical quadrilaterals with three right
angles for all $\kappa, \lambda \in (0, \pi / 2)$.

## Main declarations

- `Papers.arxiv_2412_12388.convexSphericalQuad_rightAngles_sides_in_Ioo`: every convex spherical
  quadrilateral with right angles at $a$, $b$, and $c$ satisfies
  `InnerProductGeometry.IsSphericalLambertQuad` and has all four side lengths in $(0, \pi / 2)$.
- `Papers.arxiv_2412_12388.sphericalLambertQuad_trig_relations`: trigonometric identities
  $\sin \mu = \sin \kappa \cos \nu$, $\tan \mu = \tan \kappa \cos \lambda$,
  $\cos \nu = \sqrt{\cos^2 \mu \cos^2 \lambda + \sin^2 \mu}$, and
  $\cos \nu = \cos \lambda / \sqrt{1 - \sin^2 \lambda \sin^2 \kappa}$.
- `Papers.arxiv_2412_12388.isConvexSphericalQuad_sphericalLambertModel`,
  `Papers.arxiv_2412_12388.exists_convexSphericalQuad_rightAngles`: convex spherical Lambert
  quadrilateral realization on $S^2$ for arbitrary $\kappa, \lambda \in (0, \pi / 2)$ and its
  concrete non-vacuity witness.

## Source correspondence

- `SphericalQuadrilateralJUNE25h++.TEX`, Section 3 (Theorem 1, equations `(1)`–`(4)`, lines
  214–276), `arXiv:2412.12388` (dated `2025-06-26`).
-/

public section

namespace Papers.arxiv_2412_12388

open Real Set InnerProductGeometry
open scoped RealInnerProductSpace

private noncomputable def unitTangentAt (b x : S2) (hbx : |⟪(b : E3), (x : E3)⟫| < 1) : S2 :=
  let c := ⟪(b : E3), (x : E3)⟫
  let s := Real.sqrt (1 - c ^ 2)
  ⟨s⁻¹ • ((x : E3) - c • (b : E3)), mem_sphere_zero_iff_norm.mpr <| by
    have hc2 : c ^ 2 < 1 := by
      have hab : |c| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg c]) hbx
      rwa [sq_abs, one_pow] at hab
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs2 : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
    have hbx_comm : ⟪(x : E3), (b : E3)⟫ = c := real_inner_comm (b : E3) (x : E3)
    have hnorm : ‖(x : E3) - c • (b : E3)‖ ^ 2 = s ^ 2 := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_smul, Real.norm_eq_abs,
        norm_eq_of_mem_sphere b, mul_one, one_pow, sq_abs, inner_smul_right, hbx_comm]
      linarith
    have hnorm_eq : ‖(x : E3) - c • (b : E3)‖ = s :=
      (sq_eq_sq₀ (norm_nonneg _) hs_pos.le).mp hnorm
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), hnorm_eq,
      inv_mul_cancel₀ hs_pos.ne']⟩

private lemma unitTangentAt_coe (b x : S2) (hbx : |⟪(b : E3), (x : E3)⟫| < 1) :
    (unitTangentAt b x hbx : E3) =
      (Real.sqrt (1 - ⟪(b : E3), (x : E3)⟫ ^ 2))⁻¹ •
        ((x : E3) - ⟪(b : E3), (x : E3)⟫ • (b : E3)) := rfl

private lemma unitTangentAt_ortho (b x : S2) (hbx : |⟪(b : E3), (x : E3)⟫| < 1) :
    ⟪(b : E3), (unitTangentAt b x hbx : E3)⟫ = 0 := by
  have hb1 : ⟪(b : E3), (b : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere b, one_pow]
  rw [unitTangentAt_coe, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hb1]
  ring

private lemma inner_self_unitTangentAt (b x : S2) (hbx : |⟪(b : E3), (x : E3)⟫| < 1) :
    ⟪(x : E3), (unitTangentAt b x hbx : E3)⟫ = Real.sqrt (1 - ⟪(b : E3), (x : E3)⟫ ^ 2) := by
  set c := ⟪(b : E3), (x : E3)⟫
  set s := Real.sqrt (1 - c ^ 2)
  have hc2 : c ^ 2 < 1 := by
    have hab : |c| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg c]) hbx
    rwa [sq_abs, one_pow] at hab
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  have hx1 : ⟪(x : E3), (x : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
  have hxb : ⟪(x : E3), (b : E3)⟫ = c := real_inner_comm (b : E3) (x : E3)
  rw [unitTangentAt_coe, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hx1, hxb]
  change s⁻¹ * (1 - c * c) = s
  rw [inv_mul_eq_iff_eq_mul₀ hs_pos.ne']
  linarith

private lemma tripleProd_mul_tripleProd_basis
    (b ea ec : S2)
    (hbea : ⟪(b : E3), (ea : E3)⟫ = 0)
    (hbec : ⟪(b : E3), (ec : E3)⟫ = 0)
    (heaec : ⟪(ea : E3), (ec : E3)⟫ = 0)
    (u v p q : E3) :
    EuclideanSpace.tripleProd u v p * EuclideanSpace.tripleProd u v q =
      ((⟪u, (b : E3)⟫ * (⟪v, (ea : E3)⟫ * ⟪p, (ec : E3)⟫ - ⟪v, (ec : E3)⟫ * ⟪p, (ea : E3)⟫) -
        ⟪u, (ea : E3)⟫ * (⟪v, (b : E3)⟫ * ⟪p, (ec : E3)⟫ - ⟪v, (ec : E3)⟫ * ⟪p, (b : E3)⟫) +
        ⟪u, (ec : E3)⟫ * (⟪v, (b : E3)⟫ * ⟪p, (ea : E3)⟫ - ⟪v, (ea : E3)⟫ * ⟪p, (b : E3)⟫)) *
       (⟪u, (b : E3)⟫ * (⟪v, (ea : E3)⟫ * ⟪q, (ec : E3)⟫ - ⟪v, (ec : E3)⟫ * ⟪q, (ea : E3)⟫) -
        ⟪u, (ea : E3)⟫ * (⟪v, (b : E3)⟫ * ⟪q, (ec : E3)⟫ - ⟪v, (ec : E3)⟫ * ⟪q, (b : E3)⟫) +
        ⟪u, (ec : E3)⟫ * (⟪v, (b : E3)⟫ * ⟪q, (ea : E3)⟫ - ⟪v, (ea : E3)⟫ * ⟪q, (b : E3)⟫))) := by
  have hb1 : ⟪(b : E3), (b : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere b, one_pow]
  have hea1 : ⟪(ea : E3), (ea : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ea, one_pow]
  have hec1 : ⟪(ec : E3), (ec : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ec, one_pow]
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(b : E3) 0, (b : E3) 1, (b : E3) 2],
      ![(ea : E3) 0, (ea : E3) 1, (ea : E3) 2],
      ![(ec : E3) 0, (ec : E3) 1, (ec : E3) 2]]
  have hMMT : M * M.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue]
    · norm_num; linarith [inner_E3 (b : E3) (b : E3), hb1]
    · norm_num; linarith [inner_E3 (b : E3) (ea : E3), hbea]
    · norm_num; linarith [inner_E3 (b : E3) (ec : E3), hbec]
    · norm_num; linarith [inner_E3 (b : E3) (ea : E3), hbea]
    · norm_num; linarith [inner_E3 (ea : E3) (ea : E3), hea1]
    · norm_num; linarith [inner_E3 (ea : E3) (ec : E3), heaec]
    · norm_num; linarith [inner_E3 (b : E3) (ec : E3), hbec]
    · norm_num; linarith [inner_E3 (ea : E3) (ec : E3), heaec]
    · norm_num; linarith [inner_E3 (ec : E3) (ec : E3), hec1]
  have hdetM_sq : M.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hMMT
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    nlinarith
  let mat : E3 → E3 → E3 → Matrix (Fin 3) (Fin 3) ℝ := fun x y z ↦
    Matrix.of ![![x 0, x 1, x 2], ![y 0, y 1, y 2], ![z 0, z 1, z 2]]
  have h_tp_det : ∀ x y z : E3, EuclideanSpace.tripleProd x y z = (mat x y z).det := by
    intro x y z
    rw [EuclideanSpace.tripleProd_eq_det]
    rfl
  have h_mul_det : ∀ x y z : E3,
      (mat x y z) * M.transpose =
        Matrix.of ![![⟪x, (b : E3)⟫, ⟪x, (ea : E3)⟫, ⟪x, (ec : E3)⟫],
          ![⟪y, (b : E3)⟫, ⟪y, (ea : E3)⟫, ⟪y, (ec : E3)⟫],
          ![⟪z, (b : E3)⟫, ⟪z, (ea : E3)⟫, ⟪z, (ec : E3)⟫]] := by
    intro x y z
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, mat, M, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [inner_E3]
  have h_det_rel : ∀ x y z : E3,
      EuclideanSpace.tripleProd x y z * M.det =
        (⟪x, (b : E3)⟫ * (⟪y, (ea : E3)⟫ * ⟪z, (ec : E3)⟫ - ⟪y, (ec : E3)⟫ * ⟪z, (ea : E3)⟫) -
         ⟪x, (ea : E3)⟫ * (⟪y, (b : E3)⟫ * ⟪z, (ec : E3)⟫ - ⟪y, (ec : E3)⟫ * ⟪z, (b : E3)⟫) +
         ⟪x, (ec : E3)⟫ * (⟪y, (b : E3)⟫ * ⟪z, (ea : E3)⟫ - ⟪y, (ea : E3)⟫ * ⟪z, (b : E3)⟫)) := by
    intro x y z
    rw [h_tp_det x y z, ← Matrix.det_transpose M, ← Matrix.det_mul, h_mul_det x y z,
      Matrix.det_fin_three]
    simp [Matrix.of_apply]; ring
  have hL := h_det_rel u v p
  have hR := h_det_rel u v q
  calc EuclideanSpace.tripleProd u v p * EuclideanSpace.tripleProd u v q
      = (EuclideanSpace.tripleProd u v p * M.det) * (EuclideanSpace.tripleProd u v q * M.det) := by
          linear_combination -(EuclideanSpace.tripleProd u v p * EuclideanSpace.tripleProd u v q) *
            hdetM_sq
    _ = _ := by rw [hL, hR]

private lemma abs_inner_lt_one_of_ne {p q : S2} (hpq : (p : E3) ≠ (q : E3))
    (hneg : (p : E3) ≠ -(q : E3)) : |⟪(p : E3), (q : E3)⟫| < 1 := by
  rw [abs_lt]
  refine ⟨lt_of_le_of_ne (Metric.inner_unitSphere_mem_Icc p q).1 ?_,
      lt_of_le_of_ne (Metric.inner_unitSphere_mem_Icc p q).2 ?_⟩
  · intro h
    apply hneg
    have h1 := (Metric.inner_unitSphere_eq_neg_one_iff p q).mp h.symm
    exact congrArg Subtype.val h1
  · intro h
    apply hpq
    have h1 := (Metric.inner_unitSphere_eq_one_iff p q).mp h
    exact congrArg Subtype.val h1

private lemma tripleProd_mul_lt_zero_ne {x y z w : E3}
    (hprod : EuclideanSpace.tripleProd x y z * EuclideanSpace.tripleProd x y w < 0) :
    x ≠ y ∧ x ≠ -y ∧ y ≠ z ∧ y ≠ -z ∧ x ≠ z ∧ x ≠ -z ∧
    x ≠ w ∧ x ≠ -w ∧ y ≠ w ∧ y ≠ -w := by
  have hz0 : EuclideanSpace.tripleProd x y z ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hprod; exact lt_irrefl 0 hprod
  have hw0 : EuclideanSpace.tripleProd x y w ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hprod; exact lt_irrefl 0 hprod
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact hz0 (by rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]; simp; ring)
  · rintro rfl
    exact hz0 (by rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]; simp; ring)
  · rintro rfl
    exact hz0 (by rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]; simp; ring)
  · rintro rfl
    exact hz0 (by rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]; simp; ring)
  · rintro rfl
    exact hz0 (by rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]; simp; ring)
  · rintro rfl
    exact hz0 (by rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]; simp; ring)
  · rintro rfl
    exact hw0 (by rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]; simp; ring)
  · rintro rfl
    exact hw0 (by rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]; simp; ring)
  · rintro rfl
    exact hw0 (by rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]; simp; ring)
  · rintro rfl
    exact hw0 (by rw [EuclideanSpace.tripleProd_eq_det, Matrix.det_fin_three]; simp; ring)

private lemma sphericalDist_mem_Ioo_pi_div_two_of_inner_pos {p q : S2}
    (hpos : 0 < ⟪(p : E3), (q : E3)⟫) (hlt : ⟪(p : E3), (q : E3)⟫ < 1) :
    Metric.sphericalDist p q ∈ Ioo 0 (Real.pi / 2) := by
  rw [mem_Ioo, Metric.sphericalDist_def]
  constructor
  · rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (Metric.inner_unitSphere_mem_Icc p q).1 hlt le_rfl
  · rw [← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) hpos (Metric.inner_unitSphere_mem_Icc p q).2

private lemma norm_sq_on_orthonormal_basis {b ea ec : S2}
    (hbea : ⟪(b : E3), (ea : E3)⟫ = 0)
    (hbec : ⟪(b : E3), (ec : E3)⟫ = 0)
    (heaec : ⟪(ea : E3), (ec : E3)⟫ = 0)
    (d : S2) :
    ⟪(d : E3), (b : E3)⟫ ^ 2 + ⟪(d : E3), (ea : E3)⟫ ^ 2 + ⟪(d : E3), (ec : E3)⟫ ^ 2 = 1 := by
  have hd_decomp := orthonormal_decomp_E3 hbea hbec heaec (d : E3)
  have hd1 : ‖(d : E3)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere d, one_pow]
  have hb1 : ⟪(b : E3), (b : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere b, one_pow]
  have hea1 : ⟪(ea : E3), (ea : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ea, one_pow]
  have hec1 : ⟪(ec : E3), (ec : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere ec, one_pow]
  have heab : ⟪(ea : E3), (b : E3)⟫ = 0 := by rw [real_inner_comm]; exact hbea
  have hecb : ⟪(ec : E3), (b : E3)⟫ = 0 := by rw [real_inner_comm]; exact hbec
  have hecea : ⟪(ec : E3), (ea : E3)⟫ = 0 := by rw [real_inner_comm]; exact heaec
  have h1 : ⟪(d : E3), (d : E3)⟫ = 1 := by rwa [real_inner_self_eq_norm_sq]
  conv_lhs at h1 => rw [hd_decomp]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hb1, hea1, hec1, hbea, hbec, heaec, heab, hecb, hecea] at h1
  linarith

/-- A convex spherical quadrilateral with right angles at `a`, `b`, and `c` satisfies
`InnerProductGeometry.IsSphericalLambertQuad` and has all four side lengths strictly in
`(0, π / 2)`. -/
theorem convexSphericalQuad_rightAngles_sides_in_Ioo
    {a b c d : S2} (hquad : IsConvexSphericalQuad a b c d)
    (ha : sphericalAngle d a b = Real.pi / 2)
    (hb : sphericalAngle a b c = Real.pi / 2)
    (hc : sphericalAngle b c d = Real.pi / 2) :
    IsSphericalLambertQuad a b c d ∧
      Metric.sphericalDist a b ∈ Ioo 0 (Real.pi / 2) ∧
      Metric.sphericalDist b c ∈ Ioo 0 (Real.pi / 2) ∧
      Metric.sphericalDist c d ∈ Ioo 0 (Real.pi / 2) ∧
      Metric.sphericalDist d a ∈ Ioo 0 (Real.pi / 2) := by
  obtain ⟨⟨u, hua, hub, huc, hud⟩, hsep_ac, hsep_bd⟩ := isConvexSphericalQuad_iff.mp hquad
  rw [Metric.mem_openHemisphere] at hua hub huc hud
  rw [real_inner_comm] at hua hub huc hud
  have hac := tripleProd_mul_lt_zero_ne hsep_ac
  have hbd := tripleProd_mul_lt_zero_ne hsep_bd
  have hab_lt : |⟪(a : E3), (b : E3)⟫| < 1 :=
    abs_inner_lt_one_of_ne hac.2.2.2.2.1 hac.2.2.2.2.2.1
  have hbc_lt : |⟪(b : E3), (c : E3)⟫| < 1 :=
    abs_inner_lt_one_of_ne hbd.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.2.1
  have hcd_lt : |⟪(c : E3), (d : E3)⟫| < 1 :=
    abs_inner_lt_one_of_ne hac.2.2.2.2.2.2.2.2.1 hac.2.2.2.2.2.2.2.2.2
  have hda_lt : |⟪(d : E3), (a : E3)⟫| < 1 :=
    abs_inner_lt_one_of_ne hbd.2.2.1 hbd.2.2.2.1
  have hlam : IsSphericalLambertQuad a b c d :=
    ⟨hab_lt, hbc_lt, hcd_lt, hda_lt, ha, hb, hc⟩
  set ck := ⟪(a : E3), (b : E3)⟫
  set cl := ⟪(b : E3), (c : E3)⟫
  set cm := ⟪(c : E3), (d : E3)⟫
  set cn := ⟪(d : E3), (a : E3)⟫
  have hba_lt : |⟪(b : E3), (a : E3)⟫| < 1 := by rwa [real_inner_comm]
  have hcb_lt : |⟪(c : E3), (b : E3)⟫| < 1 := by rwa [real_inner_comm]
  have had_lt : |⟪(a : E3), (d : E3)⟫| < 1 := by rwa [real_inner_comm]
  set ea := unitTangentAt b a hba_lt
  set ec := unitTangentAt b c hbc_lt
  have hba_eq : ⟪(b : E3), (a : E3)⟫ = ck := real_inner_comm (a : E3) (b : E3)
  have hck2_lt : ck ^ 2 < 1 := by
    have hab : |ck| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg ck]) hab_lt
    rwa [sq_abs, one_pow] at hab
  have hcl2_lt : cl ^ 2 < 1 := by
    have hab : |cl| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg cl]) hbc_lt
    rwa [sq_abs, one_pow] at hab
  have hsk_pos : 0 < Real.sqrt (1 - ck ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have hsl_pos : 0 < Real.sqrt (1 - cl ^ 2) := Real.sqrt_pos.mpr (by linarith)
  set sk := Real.sqrt (1 - ck ^ 2)
  set sl := Real.sqrt (1 - cl ^ 2)
  have hsk2 : sk ^ 2 = 1 - ck ^ 2 := Real.sq_sqrt (by linarith)
  have hsl2 : sl ^ 2 = 1 - cl ^ 2 := Real.sq_sqrt (by linarith)
  have hb1 : ⟪(b : E3), (b : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere b, one_pow]
  have h_ac : ⟪(a : E3), (c : E3)⟫ = ck * cl := by
    have h := (sphericalAngle_eq_pi_div_two_iff hba_lt hbc_lt).mp hb
    simpa [ck, cl, hba_eq] using h
  have h_db : ⟪(d : E3), (b : E3)⟫ = cn * ck := by
    have h := (sphericalAngle_eq_pi_div_two_iff had_lt hab_lt).mp ha
    simpa [cn, ck, real_inner_comm (a : E3) (d : E3)] using h
  have h_bd : ⟪(b : E3), (d : E3)⟫ = cl * cm := by
    have h := (sphericalAngle_eq_pi_div_two_iff hcb_lt hcd_lt).mp hc
    simpa [cl, cm, real_inner_comm (c : E3) (b : E3)] using h
  have h_rel : cl * cm = ck * cn := by
    rw [← h_bd, real_inner_comm (d : E3) (b : E3), h_db]; ring
  have hbea : ⟪(b : E3), (ea : E3)⟫ = 0 := unitTangentAt_ortho b a hba_lt
  have hbec : ⟪(b : E3), (ec : E3)⟫ = 0 := unitTangentAt_ortho b c hbc_lt
  have hea_coe : (ea : E3) = sk⁻¹ • ((a : E3) - ck • (b : E3)) := by
    rw [unitTangentAt_coe, hba_eq]
  have hec_coe : (ec : E3) = sl⁻¹ • ((c : E3) - cl • (b : E3)) := rfl
  have ha_b : ⟪(a : E3), (b : E3)⟫ = ck := rfl
  have hc_b : ⟪(c : E3), (b : E3)⟫ = cl := real_inner_comm (b : E3) (c : E3)
  have hbc_eq : ⟪(b : E3), (c : E3)⟫ = cl := rfl
  have heaec : ⟪(ea : E3), (ec : E3)⟫ = 0 := by
    rw [hea_coe, hec_coe, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, h_ac, hb1, ha_b, hbc_eq]
    ring
  have ha_ea : ⟪(a : E3), (ea : E3)⟫ = sk := by
    simpa [ea, hba_eq, sk] using inner_self_unitTangentAt b a hba_lt
  have ha_ec : ⟪(a : E3), (ec : E3)⟫ = 0 := by
    rw [hec_coe, real_inner_smul_right, inner_sub_right, real_inner_smul_right, h_ac, ha_b]
    ring
  have hc_ea : ⟪(c : E3), (ea : E3)⟫ = 0 := by
    have hca : ⟪(c : E3), (a : E3)⟫ = ck * cl := by rw [real_inner_comm, h_ac]
    rw [hea_coe, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hca, hc_b]
    ring
  have hc_ec : ⟪(c : E3), (ec : E3)⟫ = sl := by
    simpa [ec, sl] using inner_self_unitTangentAt b c hbc_lt
  have hd_b : ⟪(d : E3), (b : E3)⟫ = cl * cm := by rw [real_inner_comm, h_bd]
  have hd_ea : ⟪(d : E3), (ea : E3)⟫ = sk * cn := by
    rw [hea_coe, real_inner_smul_right, inner_sub_right, real_inner_smul_right, h_db]
    change sk⁻¹ * (cn - ck * (cn * ck)) = sk * cn
    rw [inv_mul_eq_iff_eq_mul₀ hsk_pos.ne']
    have : sk * (sk * cn) = sk ^ 2 * cn := by ring
    rw [this, hsk2]; ring
  have hd_ec : ⟪(d : E3), (ec : E3)⟫ = sl * cm := by
    have hdc : ⟪(d : E3), (c : E3)⟫ = cm := real_inner_comm (c : E3) (d : E3)
    rw [hec_coe, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hdc, hd_b]
    change sl⁻¹ * (cm - cl * (cl * cm)) = sl * cm
    rw [inv_mul_eq_iff_eq_mul₀ hsl_pos.ne']
    have : sl * (sl * cm) = sl ^ 2 * cm := by ring
    rw [this, hsl2]; ring
  have hprod_ac : -(ck * cn) * sk ^ 2 * sl ^ 2 < 0 := by
    have htp := tripleProd_mul_tripleProd_basis b ea ec hbea hbec heaec
      (a : E3) (c : E3) (b : E3) (d : E3)
    rw [ha_b, ha_ea, ha_ec, hc_b, hc_ea, hc_ec, hb1, hbea, hbec, hd_b, hd_ea, hd_ec] at htp
    have hid : -(ck * cn) * sk ^ 2 * sl ^ 2 =
        EuclideanSpace.tripleProd (a : E3) (c : E3) (b : E3) *
          EuclideanSpace.tripleProd (a : E3) (c : E3) (d : E3) := by
      rw [htp]; ring
    linarith
  have hprod_bd : -(cm * cn) * sk ^ 2 * sl ^ 2 < 0 := by
    have htp := tripleProd_mul_tripleProd_basis b ea ec hbea hbec heaec
      (b : E3) (d : E3) (a : E3) (c : E3)
    rw [hb1, hbea, hbec, hd_b, hd_ea, hd_ec, ha_b, ha_ea, ha_ec, hc_b, hc_ea, hc_ec] at htp
    have hid : -(cm * cn) * sk ^ 2 * sl ^ 2 =
        EuclideanSpace.tripleProd (b : E3) (d : E3) (a : E3) *
          EuclideanSpace.tripleProd (b : E3) (d : E3) (c : E3) := by
      rw [htp]; ring
    linarith
  have hck_cn_pos : 0 < ck * cn := by
    have hss : 0 < sk ^ 2 * sl ^ 2 := mul_pos (sq_pos_of_pos hsk_pos) (sq_pos_of_pos hsl_pos)
    have h1 : 0 < (ck * cn) * (sk ^ 2 * sl ^ 2) := by linarith
    exact (mul_pos_iff_of_pos_right hss).mp h1
  have hcm_cn_pos : 0 < cm * cn := by
    have hss : 0 < sk ^ 2 * sl ^ 2 := mul_pos (sq_pos_of_pos hsk_pos) (sq_pos_of_pos hsl_pos)
    have h1 : 0 < (cm * cn) * (sk ^ 2 * sl ^ 2) := by linarith
    exact (mul_pos_iff_of_pos_right hss).mp h1
  have hd_lin : (d : E3) = cn • (a : E3) + (-cn * ck) • (b : E3) + cm • (c : E3) := by
    set w : E3 := (d : E3) - (cn • (a : E3) + (-cn * ck) • (b : E3) + cm • (c : E3))
    have hwb : ⟪w, (b : E3)⟫ = 0 := by
      dsimp only [w]
      rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, hd_b, ha_b, hb1, hc_b]
      linarith [h_rel]
    have hwea : ⟪w, (ea : E3)⟫ = 0 := by
      dsimp only [w]
      rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, hd_ea, ha_ea, hbea, hc_ea]
      ring
    have hwec : ⟪w, (ec : E3)⟫ = 0 := by
      dsimp only [w]
      rw [inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, hd_ec, ha_ec, hbec, hc_ec]
      ring
    have hw0 : w = 0 := by
      have hdecomp := orthonormal_decomp_E3 hbea hbec heaec w
      rw [hwb, hwea, hwec, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hdecomp
      exact hdecomp
    exact sub_eq_zero.mp hw0
  have hcn_pos : 0 < cn := by
    by_contra hle; push Not at hle
    have hcn_neg : cn < 0 := lt_of_le_of_ne hle
      (fun h0 ↦ by rw [h0, mul_zero] at hck_cn_pos; exact lt_irrefl 0 hck_cn_pos)
    have hck_neg : ck < 0 :=
      (mul_pos_iff.mp hck_cn_pos).elim (fun h ↦ absurd h.2 (by linarith)) (fun h ↦ h.1)
    have hcm_neg : cm < 0 :=
      (mul_pos_iff.mp hcm_cn_pos).elim (fun h ↦ absurd h.2 (by linarith)) (fun h ↦ h.1)
    have hdu : ⟪(u : E3), (d : E3)⟫ =
        cn * ⟪(u : E3), (a : E3)⟫ + (-cn * ck) * ⟪(u : E3), (b : E3)⟫ +
          cm * ⟪(u : E3), (c : E3)⟫ := by
      rw [hd_lin, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right]
    have h1 : cn * ⟪(u : E3), (a : E3)⟫ < 0 := mul_neg_of_neg_of_pos hcn_neg hua
    have hneg_cn_ck : -cn * ck < 0 := mul_neg_of_pos_of_neg (neg_pos.mpr hcn_neg) hck_neg
    have h2 : (-cn * ck) * ⟪(u : E3), (b : E3)⟫ < 0 := mul_neg_of_neg_of_pos hneg_cn_ck hub
    have h3 : cm * ⟪(u : E3), (c : E3)⟫ < 0 := mul_neg_of_neg_of_pos hcm_neg huc
    linarith
  have hck_pos : 0 < ck := (mul_pos_iff_of_pos_right hcn_pos).mp hck_cn_pos
  have hcm_pos : 0 < cm := (mul_pos_iff_of_pos_right hcn_pos).mp hcm_cn_pos
  have hcl_pos : 0 < cl := (mul_pos_iff_of_pos_right hcm_pos).mp (h_rel ▸ hck_cn_pos)
  refine ⟨hlam,
    sphericalDist_mem_Ioo_pi_div_two_of_inner_pos hck_pos (abs_lt.mp hab_lt).2,
    sphericalDist_mem_Ioo_pi_div_two_of_inner_pos hcl_pos (abs_lt.mp hbc_lt).2,
    sphericalDist_mem_Ioo_pi_div_two_of_inner_pos hcm_pos (abs_lt.mp hcd_lt).2,
    sphericalDist_mem_Ioo_pi_div_two_of_inner_pos hcn_pos (abs_lt.mp hda_lt).2⟩

/-- Spherical Lambert quadrilateral trigonometric relations: in a convex spherical quadrilateral
$Q = abcd$ with right angles at $a$, $b$, and $c$, writing $\kappa = |ab|$, $\lambda = |bc|$,
$\mu = |cd|$, and $\nu = |da|$, we have $\sin \mu = \sin \kappa \cos \nu$,
$\tan \mu = \tan \kappa \cos \lambda$,
$\cos \nu = \sqrt{\cos^2 \mu \cos^2 \lambda + \sin^2 \mu}$, and
$\cos \nu = \cos \lambda / \sqrt{1 - \sin^2 \lambda \sin^2 \kappa}$. -/
theorem sphericalLambertQuad_trig_relations
    {a b c d : S2} (hquad : IsConvexSphericalQuad a b c d)
    (ha : sphericalAngle d a b = Real.pi / 2)
    (hb : sphericalAngle a b c = Real.pi / 2)
    (hc : sphericalAngle b c d = Real.pi / 2) :
    let κ := Metric.sphericalDist a b
    let lam := Metric.sphericalDist b c
    let μ := Metric.sphericalDist c d
    let ν := Metric.sphericalDist d a
    Real.sin μ = Real.sin κ * Real.cos ν ∧
    Real.tan μ = Real.tan κ * Real.cos lam ∧
    Real.cos ν = Real.sqrt (Real.cos μ ^ 2 * Real.cos lam ^ 2 + Real.sin μ ^ 2) ∧
    Real.cos ν = Real.cos lam / Real.sqrt (1 - Real.sin lam ^ 2 * Real.sin κ ^ 2) := by
  obtain ⟨hlam, hκ_mem, hlam_mem, hμ_mem, hν_mem⟩ :=
    convexSphericalQuad_rightAngles_sides_in_Ioo hquad ha hb hc
  set κ := Metric.sphericalDist a b
  set lam := Metric.sphericalDist b c
  set μ := Metric.sphericalDist c d
  set ν := Metric.sphericalDist d a
  have hcos_κ : Real.cos κ = ⟪(a : E3), (b : E3)⟫ := Metric.cos_sphericalDist a b
  have hcos_lam : Real.cos lam = ⟪(b : E3), (c : E3)⟫ := Metric.cos_sphericalDist b c
  have hcos_μ : Real.cos μ = ⟪(c : E3), (d : E3)⟫ := Metric.cos_sphericalDist c d
  have hcos_ν : Real.cos ν = ⟪(d : E3), (a : E3)⟫ := Metric.cos_sphericalDist d a
  have hcos_κ_pos : 0 < Real.cos κ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hκ_mem.1, Real.pi_pos], hκ_mem.2⟩
  have hcos_lam_pos : 0 < Real.cos lam := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hlam_mem.1, Real.pi_pos], hlam_mem.2⟩
  have hcos_μ_pos : 0 < Real.cos μ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hμ_mem.1, Real.pi_pos], hμ_mem.2⟩
  have hcos_ν_pos : 0 < Real.cos ν := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hν_mem.1, Real.pi_pos], hν_mem.2⟩
  have hsin_κ_pos : 0 < Real.sin κ := Real.sin_pos_of_pos_of_lt_pi hκ_mem.1
    (by linarith [hκ_mem.2, Real.pi_pos])
  have hsin_lam_pos : 0 < Real.sin lam := Real.sin_pos_of_pos_of_lt_pi hlam_mem.1
    (by linarith [hlam_mem.2, Real.pi_pos])
  have hsin_μ_pos : 0 < Real.sin μ := Real.sin_pos_of_pos_of_lt_pi hμ_mem.1
    (by linarith [hμ_mem.2, Real.pi_pos])
  have hba_lt : |⟪(b : E3), (a : E3)⟫| < 1 := by rw [real_inner_comm]; exact hlam.1
  have hcb_lt : |⟪(c : E3), (b : E3)⟫| < 1 := by rw [real_inner_comm]; exact hlam.2.1
  have had_lt : |⟪(a : E3), (d : E3)⟫| < 1 := by rw [real_inner_comm]; exact hlam.2.2.2.1
  have hba_dot : ⟪(b : E3), (a : E3)⟫ = Real.cos κ := by rw [real_inner_comm, hcos_κ]
  have hbc_dot : ⟪(b : E3), (c : E3)⟫ = Real.cos lam := hcos_lam.symm
  have hdc_dot : ⟪(d : E3), (c : E3)⟫ = Real.cos μ := by rw [real_inner_comm, hcos_μ]
  have h_ac : ⟪(a : E3), (c : E3)⟫ = Real.cos κ * Real.cos lam := by
    have h := (sphericalAngle_eq_pi_div_two_iff hba_lt hlam.2.1).mp hb
    simpa [hcos_κ, hcos_lam, hba_dot] using h
  have h_db : ⟪(d : E3), (b : E3)⟫ = Real.cos ν * Real.cos κ := by
    have h := (sphericalAngle_eq_pi_div_two_iff had_lt hlam.1).mp ha
    simpa [hcos_ν, hcos_κ, real_inner_comm (a : E3) (d : E3)] using h
  have h_bd : ⟪(b : E3), (d : E3)⟫ = Real.cos lam * Real.cos μ := by
    have h := (sphericalAngle_eq_pi_div_two_iff hcb_lt hlam.2.2.1).mp hc
    simpa [hcos_lam, hcos_μ, real_inner_comm (c : E3) (b : E3)] using h
  have h_rel : Real.cos lam * Real.cos μ = Real.cos κ * Real.cos ν := by
    rw [← h_bd, real_inner_comm (d : E3) (b : E3), h_db]; ring
  set ea := unitTangentAt b a hba_lt
  set ec := unitTangentAt b c hlam.2.1
  have hbea : ⟪(b : E3), (ea : E3)⟫ = 0 := unitTangentAt_ortho b a hba_lt
  have hbec : ⟪(b : E3), (ec : E3)⟫ = 0 := unitTangentAt_ortho b c hlam.2.1
  have hb1 : ⟪(b : E3), (b : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere b, one_pow]
  have hsin_κ_sq : Real.sqrt (1 - ⟪(b : E3), (a : E3)⟫ ^ 2) = Real.sin κ := by
    rw [hba_dot]
    have h1 : 1 - Real.cos κ ^ 2 = Real.sin κ ^ 2 := by linarith [Real.sin_sq_add_cos_sq κ]
    rw [h1, Real.sqrt_sq hsin_κ_pos.le]
  have hsin_lam_sq : Real.sqrt (1 - ⟪(b : E3), (c : E3)⟫ ^ 2) = Real.sin lam := by
    rw [hbc_dot]
    have h1 : 1 - Real.cos lam ^ 2 = Real.sin lam ^ 2 := by linarith [Real.sin_sq_add_cos_sq lam]
    rw [h1, Real.sqrt_sq hsin_lam_pos.le]
  have hea_coe : (ea : E3) = (Real.sin κ)⁻¹ • ((a : E3) - Real.cos κ • (b : E3)) := by
    rw [unitTangentAt_coe, hsin_κ_sq, hba_dot]
  have hec_coe : (ec : E3) = (Real.sin lam)⁻¹ • ((c : E3) - Real.cos lam • (b : E3)) := by
    rw [unitTangentAt_coe, hsin_lam_sq, hbc_dot]
  have hab_dot : ⟪(a : E3), (b : E3)⟫ = Real.cos κ := hcos_κ.symm
  have heaec : ⟪(ea : E3), (ec : E3)⟫ = 0 := by
    rw [hea_coe, hec_coe, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, h_ac, hb1, hab_dot, hbc_dot]
    ring
  have hda_dot : ⟪(d : E3), (a : E3)⟫ = Real.cos ν := hcos_ν.symm
  have hdb_dot' : ⟪(d : E3), (b : E3)⟫ = Real.cos ν * Real.cos κ := h_db
  have hd_ea : ⟪(d : E3), (ea : E3)⟫ = Real.sin κ * Real.cos ν := by
    rw [hea_coe, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      hda_dot, hdb_dot', inv_mul_eq_iff_eq_mul₀ hsin_κ_pos.ne']
    have hsc := Real.sin_sq_add_cos_sq κ
    linear_combination -Real.cos ν * hsc
  have hdb_dot'' : ⟪(d : E3), (b : E3)⟫ = Real.cos lam * Real.cos μ := by
    rw [real_inner_comm, h_bd]
  have hd_ec : ⟪(d : E3), (ec : E3)⟫ = Real.sin lam * Real.cos μ := by
    rw [hec_coe, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hdc_dot,
      hdb_dot'', inv_mul_eq_iff_eq_mul₀ hsin_lam_pos.ne']
    have hsc := Real.sin_sq_add_cos_sq lam
    linear_combination -Real.cos μ * hsc
  have hdb_dot : ⟪(d : E3), (b : E3)⟫ = Real.cos lam * Real.cos μ := by
    rw [real_inner_comm, h_bd]
  have hd_sq := norm_sq_on_orthonormal_basis hbea hbec heaec d
  rw [hdb_dot, hd_ea, hd_ec] at hd_sq
  have h1_sq : Real.sin μ ^ 2 = (Real.sin κ * Real.cos ν) ^ 2 := by
    have hlam_sc := Real.sin_sq_add_cos_sq lam
    have hμ_sc := Real.sin_sq_add_cos_sq μ
    linear_combination -hd_sq + Real.cos μ ^ 2 * hlam_sc + hμ_sc
  have h1 : Real.sin μ = Real.sin κ * Real.cos ν :=
    (sq_eq_sq₀ hsin_μ_pos.le (mul_nonneg hsin_κ_pos.le hcos_ν_pos.le)).mp h1_sq
  have h2 : Real.tan μ = Real.tan κ * Real.cos lam := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, h1]
    field_simp [hcos_μ_pos.ne', hcos_κ_pos.ne', hsin_κ_pos.ne']
    linarith [h_rel]
  have h_rel_sq : Real.cos lam ^ 2 * Real.cos μ ^ 2 = Real.cos κ ^ 2 * Real.cos ν ^ 2 := by
    calc Real.cos lam ^ 2 * Real.cos μ ^ 2
        = (Real.cos lam * Real.cos μ) ^ 2 := by ring
      _ = (Real.cos κ * Real.cos ν) ^ 2 := by rw [h_rel]
      _ = Real.cos κ ^ 2 * Real.cos ν ^ 2 := by ring
  have h3_sq : Real.cos μ ^ 2 * Real.cos lam ^ 2 + Real.sin μ ^ 2 = Real.cos ν ^ 2 := by
    calc Real.cos μ ^ 2 * Real.cos lam ^ 2 + Real.sin μ ^ 2
        = Real.cos lam ^ 2 * Real.cos μ ^ 2 + (Real.sin κ * Real.cos ν) ^ 2 := by
            rw [h1_sq]; ring
      _ = Real.cos κ ^ 2 * Real.cos ν ^ 2 + Real.sin κ ^ 2 * Real.cos ν ^ 2 := by
            rw [h_rel_sq]; ring
      _ = Real.cos ν ^ 2 * (Real.sin κ ^ 2 + Real.cos κ ^ 2) := by ring
      _ = Real.cos ν ^ 2 := by rw [Real.sin_sq_add_cos_sq κ, mul_one]
  have h3 : Real.cos ν = Real.sqrt (Real.cos μ ^ 2 * Real.cos lam ^ 2 + Real.sin μ ^ 2) := by
    rw [h3_sq, Real.sqrt_sq hcos_ν_pos.le]
  have h4_sq : Real.cos ν ^ 2 * (1 - Real.sin lam ^ 2 * Real.sin κ ^ 2) = Real.cos lam ^ 2 := by
    have hsk : Real.sin κ ^ 2 = 1 - Real.cos κ ^ 2 := by linarith [Real.sin_sq_add_cos_sq κ]
    have hsl : Real.sin lam ^ 2 = 1 - Real.cos lam ^ 2 := by linarith [Real.sin_sq_add_cos_sq lam]
    have h1_sq' : Real.sin κ ^ 2 * Real.cos ν ^ 2 = Real.sin μ ^ 2 := by
      rw [h1_sq]; ring
    have hid : 1 - Real.sin lam ^ 2 * Real.sin κ ^ 2 =
        Real.cos κ ^ 2 + Real.cos lam ^ 2 * Real.sin κ ^ 2 := by
      rw [hsl]
      calc 1 - (1 - Real.cos lam ^ 2) * Real.sin κ ^ 2
          = (1 - Real.sin κ ^ 2) + Real.cos lam ^ 2 * Real.sin κ ^ 2 := by ring
        _ = Real.cos κ ^ 2 + Real.cos lam ^ 2 * Real.sin κ ^ 2 := by
            linarith [Real.sin_sq_add_cos_sq κ]
    calc Real.cos ν ^ 2 * (1 - Real.sin lam ^ 2 * Real.sin κ ^ 2)
        = Real.cos ν ^ 2 * (Real.cos κ ^ 2 + Real.cos lam ^ 2 * Real.sin κ ^ 2) := by rw [hid]
      _ = Real.cos κ ^ 2 * Real.cos ν ^ 2 +
            Real.cos lam ^ 2 * (Real.sin κ ^ 2 * Real.cos ν ^ 2) := by ring
      _ = Real.cos lam ^ 2 * Real.cos μ ^ 2 + Real.cos lam ^ 2 * Real.sin μ ^ 2 := by
            rw [← h_rel_sq, h1_sq']
      _ = Real.cos lam ^ 2 * (Real.sin μ ^ 2 + Real.cos μ ^ 2) := by ring
      _ = Real.cos lam ^ 2 := by rw [Real.sin_sq_add_cos_sq μ, mul_one]
  have hdenom_pos : 0 < 1 - Real.sin lam ^ 2 * Real.sin κ ^ 2 := by
    have ha1 : Real.sin lam ^ 2 < 1 := by
      linarith [Real.sin_sq_add_cos_sq lam, sq_pos_of_pos hcos_lam_pos]
    have ha2 : Real.sin κ ^ 2 < 1 := by
      linarith [Real.sin_sq_add_cos_sq κ, sq_pos_of_pos hcos_κ_pos]
    have hmul : Real.sin lam ^ 2 * Real.sin κ ^ 2 < 1 := by
      calc Real.sin lam ^ 2 * Real.sin κ ^ 2 ≤ 1 * Real.sin κ ^ 2 :=
            mul_le_mul_of_nonneg_right ha1.le (sq_nonneg _)
        _ < 1 := by linarith
    linarith
  have h4 : Real.cos ν =
      Real.cos lam / Real.sqrt (1 - Real.sin lam ^ 2 * Real.sin κ ^ 2) := by
    rw [eq_div_iff (Real.sqrt_pos.mpr hdenom_pos).ne']
    refine (sq_eq_sq₀ (mul_nonneg hcos_ν_pos.le (Real.sqrt_nonneg _)) hcos_lam_pos.le).mp ?_
    rw [mul_pow, Real.sq_sqrt hdenom_pos.le]
    exact h4_sq
  exact ⟨h1, h2, h3, h4⟩

/-- For every $\kappa, \lambda \in (0, \pi / 2)$, the coordinate model
`(sphericalLambertVertexA κ, sphericalLambertVertexB, sphericalLambertVertexC lam,
  sphericalLambertVertexD κ lam)` on $S^2$ forms a convex spherical quadrilateral with right angles
at its first three vertices and consecutive side lengths $\kappa$, $\lambda$, and
`sphericalLambertHeight κ lam`. -/
theorem isConvexSphericalQuad_sphericalLambertModel {κ lam : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < Real.pi / 2)
    (hlam0 : 0 < lam) (hlam1 : lam < Real.pi / 2) :
    IsConvexSphericalQuad (sphericalLambertVertexA κ) sphericalLambertVertexB
      (sphericalLambertVertexC lam) (sphericalLambertVertexD κ lam) ∧
    sphericalAngle (sphericalLambertVertexD κ lam) (sphericalLambertVertexA κ)
      sphericalLambertVertexB = Real.pi / 2 ∧
    sphericalAngle (sphericalLambertVertexA κ) sphericalLambertVertexB
      (sphericalLambertVertexC lam) = Real.pi / 2 ∧
    sphericalAngle sphericalLambertVertexB (sphericalLambertVertexC lam)
      (sphericalLambertVertexD κ lam) = Real.pi / 2 ∧
    Metric.sphericalDist (sphericalLambertVertexA κ) sphericalLambertVertexB = κ ∧
    Metric.sphericalDist sphericalLambertVertexB (sphericalLambertVertexC lam) = lam ∧
    Metric.sphericalDist (sphericalLambertVertexC lam) (sphericalLambertVertexD κ lam) =
      sphericalLambertHeight κ lam := by
  have hmod := isSphericalLambertQuad_iff.mp (isSphericalLambertQuad_model hκ0 hκ1 hlam0 hlam1)
  have hcos_κ : 0 < Real.cos κ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hκ1⟩
  have hsin_κ : 0 < Real.sin κ := Real.sin_pos_of_pos_of_lt_pi hκ0 (by linarith [Real.pi_pos])
  have hcos_l : 0 < Real.cos lam := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlam1⟩
  have hsin_l : 0 < Real.sin lam := Real.sin_pos_of_pos_of_lt_pi hlam0 (by linarith [Real.pi_pos])
  have hht_pos : 0 < sphericalLambertHeight κ lam := sphericalLambertHeight_pos hκ0 hκ1 hlam0 hlam1
  have hht_lt : sphericalLambertHeight κ lam < Real.pi / 2 :=
    (sphericalLambertHeight_lt hκ0 hκ1 hlam0 hlam1).trans hκ1
  have hcos_ht : 0 < Real.cos (sphericalLambertHeight κ lam) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hht_lt⟩
  have hsin_ht : 0 < Real.sin (sphericalLambertHeight κ lam) :=
    Real.sin_pos_of_pos_of_lt_pi hht_pos (by linarith [Real.pi_pos])
  have hA_coe : (sphericalLambertVertexA κ : E3) =
      WithLp.toLp 2 ![Real.cos κ, 0, Real.sin κ] := rfl
  have hB_coe : (sphericalLambertVertexB : E3) = WithLp.toLp 2 ![1, 0, 0] := rfl
  have hC_coe : (sphericalLambertVertexC lam : E3) =
      WithLp.toLp 2 ![Real.cos lam, Real.sin lam, 0] := rfl
  have hD_coe : (sphericalLambertVertexD κ lam : E3) =
      WithLp.toLp 2 ![Real.cos (sphericalLambertHeight κ lam) * Real.cos lam,
        Real.cos (sphericalLambertHeight κ lam) * Real.sin lam,
        Real.sin (sphericalLambertHeight κ lam)] := rfl
  refine ⟨isConvexSphericalQuad_iff.mpr ⟨⟨sphericalLambertVertexB, ?_⟩, ?_, ?_⟩,
    hmod.2.2.2.2.1, hmod.2.2.2.2.2.1, hmod.2.2.2.2.2.2, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Metric.mem_openHemisphere, inner_E3, hB_coe, hA_coe]; simp [hcos_κ]
    · rw [Metric.mem_openHemisphere, inner_E3, hB_coe]; simp
    · rw [Metric.mem_openHemisphere, inner_E3, hB_coe, hC_coe]; simp [hcos_l]
    · rw [Metric.mem_openHemisphere, inner_E3, hD_coe, hB_coe]
      simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, mul_one,
        Matrix.cons_val_one, mul_zero, add_zero, Matrix.cons_val]
      exact mul_pos hcos_ht hcos_l
  · have htp1 : EuclideanSpace.tripleProd (sphericalLambertVertexA κ).1
        (sphericalLambertVertexC lam).1 sphericalLambertVertexB.1 =
        -(Real.sin κ * Real.sin lam) := by
      rw [EuclideanSpace.tripleProd_eq_det, hA_coe, hC_coe, hB_coe, Matrix.det_fin_three]
      simp
    have htp2 : EuclideanSpace.tripleProd (sphericalLambertVertexA κ).1
        (sphericalLambertVertexC lam).1 (sphericalLambertVertexD κ lam).1 =
        Real.cos κ * Real.sin lam * Real.sin (sphericalLambertHeight κ lam) := by
      rw [EuclideanSpace.tripleProd_eq_det, hA_coe, hC_coe, hD_coe, Matrix.det_fin_three]
      simp; ring
    rw [htp1, htp2]
    have hprod := mul_pos (mul_pos hsin_κ hsin_l) (mul_pos (mul_pos hcos_κ hsin_l) hsin_ht)
    linarith
  · have htp1 : EuclideanSpace.tripleProd sphericalLambertVertexB.1
        (sphericalLambertVertexD κ lam).1 (sphericalLambertVertexA κ).1 =
        Real.cos (sphericalLambertHeight κ lam) * Real.sin lam * Real.sin κ := by
      rw [EuclideanSpace.tripleProd_eq_det, hB_coe, hD_coe, hA_coe, Matrix.det_fin_three]
      simp
    have htp2 : EuclideanSpace.tripleProd sphericalLambertVertexB.1
        (sphericalLambertVertexD κ lam).1 (sphericalLambertVertexC lam).1 =
        -(Real.sin lam * Real.sin (sphericalLambertHeight κ lam)) := by
      rw [EuclideanSpace.tripleProd_eq_det, hB_coe, hD_coe, hC_coe, Matrix.det_fin_three]
      simp; ring
    rw [htp1, htp2]
    have hprod := mul_pos (mul_pos (mul_pos hcos_ht hsin_l) hsin_κ) (mul_pos hsin_l hsin_ht)
    linarith
  · rw [Metric.sphericalDist_comm, Metric.sphericalDist_eq_angle,
      angle_sphericalLambertVertexB_vertexA hκ0.le (by linarith [Real.pi_pos])]
  · rw [Metric.sphericalDist_eq_angle,
      angle_sphericalLambertVertexB_vertexC hlam0.le (by linarith [Real.pi_pos])]
  · rw [Metric.sphericalDist_eq_angle,
      angle_sphericalLambertVertexC_vertexD hκ0.le hκ1 hlam0.le hlam1.le]

/-- Concrete positive witness: the spherical Lambert quadrilateral model at
$\kappa = \lambda = \pi / 4$ satisfies `IsConvexSphericalQuad` and has right angles at its first
three vertices. -/
theorem exists_convexSphericalQuad_rightAngles :
    ∃ a b c d : S2, IsConvexSphericalQuad a b c d ∧
      sphericalAngle d a b = Real.pi / 2 ∧
      sphericalAngle a b c = Real.pi / 2 ∧
      sphericalAngle b c d = Real.pi / 2 := by
  have hpi4_pos : 0 < Real.pi / 4 := by linarith [Real.pi_pos]
  have hpi4_lt : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨hq, ha, hb, hc, _, _, _⟩ :=
    isConvexSphericalQuad_sphericalLambertModel hpi4_pos hpi4_lt hpi4_pos hpi4_lt
  exact ⟨_, _, _, _, hq, ha, hb, hc⟩

end Papers.arxiv_2412_12388
