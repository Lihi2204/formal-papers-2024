module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Miranda, "Cobordism of domes over
   curves", arXiv:2408.02517, https://arxiv.org/abs/2408.02517, DOI:
   https://doi.org/10.1090/proc/17333. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02517/README.md.
-/

public import Papers.arxiv_2408_02517.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tangent Spaces, Singular Points, and Symplectic Kernel on Polygon Schemes

This module formalizes the tangent-space geometry of polygon schemes $\mathbb{E}^P/\mathcal{E}$
and $\mathbb{E}^{\mathbf{P}}/\mathcal{E}$, singular-point tangent dimensions, the
$\mathrm{SO}(3)^n$-orbit tangent space via both differentiable orbit curves and the Lie algebra
$\mathfrak{so}_3$, and the kernel characterization of the canonical skew-symmetric form
$\omega_{\mathbf{p}}$ from Section 3 of Robert Miranda's *Cobordism of Domes Over Curves*
(arXiv:2408.02517).

## Main declarations

* Tangent spaces of single and multi-polygon schemes: `PolygonTangentSpace`,
  `MultiPolygonTangentSpace`, and `multiPolygonTangentSpaceEquiv`.
* Singular points of polygon schemes and tangent-space dimensions: `IsSingularPolygonPoint`,
  `isSingularPolygonPoint_iff_exists_smul`, `IsSingularMultiPolygonPoint`,
  `finrank_polygonTangentSpace_of_not_isSingular`, `finrank_polygonTangentSpace_of_isSingular`, and
  `finrank_multiPolygonTangentSpace_singular`.
* Smooth Cayley $\mathrm{SO}(3)$ curves, Lie algebra $\mathfrak{so}_3$, and
  $\mathrm{SO}(3)^n$-orbit tangent spaces: `so3Curve`, `so3Curve_zero`, `hasDerivAt_so3Curve_act`,
  `so3LieAlgebra`, `so3LieEquivE3`, `finrank_so3LieAlgebra`, `so3OrbitTangentMap`,
  `so3OrbitTangentSpace`, `mem_so3OrbitTangentSpace_iff_exists_orbitCurve`,
  `finrank_so3OrbitTangentSpace_of_not_isSingular`, `finrank_so3OrbitTangentSpace_of_isSingular`,
  `multiSO3OrbitTangentMap`, `multiSO3OrbitTangentSpace`, `mem_multiSO3OrbitTangentSpace_iff`,
  `mem_multiSO3OrbitTangentSpace_iff_exists`,
  `mem_multiSO3OrbitTangentSpace_iff_exists_orbitCurve`, and `multiSO3OrbitTangentSpace_eq`.
* Skew-symmetric form $\omega_{\mathbf{p}}$ and kernel coincidence with the $\mathrm{SO}(3)^n$-orbit
  tangent space: `polygonSymplecticForm`, `polygonSymplecticForm_self`,
  `polygonSymplecticForm_skew`, `multiPolygonSymplecticForm`, `multiPolygonSymplecticForm_self`,
  `multiPolygonSymplecticForm_skew`, `ker_polygonSymplecticForm_eq_so3Orbit`, and
  `ker_multiPolygonSymplecticForm_eq_so3Orbit`.
* Concrete non-vacuity witnesses and unit-triangle moduli uniqueness:
  `subsingleton_polygonModuli_three`, `foldedRhombusScheme`,
  `isSingularPolygonPoint_foldedRhombusScheme`, `smoothSquareScheme`,
  `not_isSingularPolygonPoint_smoothSquareScheme`, `singularPairPolygonScheme`,
  `isSingularMultiPolygonPoint_singularPair`, and `finrank_multiPolygonTangentSpace_singularPair`.

## Source correspondence

Corresponds to `dome-cobordism.tex`:
* Section 3 (`lines 199–215`): `PolygonTangentSpace`,
  `MultiPolygonTangentSpace`, `IsSingularPolygonPoint`, `IsSingularMultiPolygonPoint`,
  `finrank_polygonTangentSpace_of_not_isSingular`, `finrank_polygonTangentSpace_of_isSingular`,
  `finrank_multiPolygonTangentSpace_singular`.
* Section 3 (`lines 254–271`): `so3Curve`, `so3Curve_zero`,
  `hasDerivAt_so3Curve_act`, `so3LieAlgebra`, `so3LieEquivE3`, `so3OrbitTangentSpace`,
  `mem_so3OrbitTangentSpace_iff_exists_orbitCurve`, `multiSO3OrbitTangentSpace`,
  `mem_multiSO3OrbitTangentSpace_iff`, `mem_multiSO3OrbitTangentSpace_iff_exists_orbitCurve`,
  `multiSO3OrbitTangentSpace_eq`.
* Section 3 (`lines 273–286`): `polygonSymplecticForm`,
  `multiPolygonSymplecticForm`, `ker_polygonSymplecticForm_eq_so3Orbit`,
  `ker_multiPolygonSymplecticForm_eq_so3Orbit`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2408_02517

open scoped InnerProductSpace

private def skewMat (a : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -a.ofLp 2, a.ofLp 1],
    ![a.ofLp 2, 0, -a.ofLp 0],
    ![-a.ofLp 1, a.ofLp 0, 0]]

private theorem skewMat_mulVec (a u : E3) :
    (skewMat a).mulVec u.ofLp = (cross3 a u).ofLp := by
  ext i
  fin_cases i <;>
    simp [skewMat, cross3_ofLp, crossProduct, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

private noncomputable def cayleyMat (a : E3) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + ((2 * t) / (1 + t ^ 2 * ⟪a, a⟫_ℝ)) • skewMat a +
    ((2 * t ^ 2) / (1 + t ^ 2 * ⟪a, a⟫_ℝ)) • (skewMat a * skewMat a)

private theorem cayleyMat_orth (a : E3) (t : ℝ) :
    (cayleyMat a t).transpose * cayleyMat a t = 1 := by
  have hc : 0 ≤ ⟪a, a⟫_ℝ := real_inner_self_nonneg
  have hden : 1 + t ^ 2 * ⟪a, a⟫_ℝ ≠ 0 := by positivity
  have hnorm : ‖a‖ ^ 2 = a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2 + a.ofLp 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [cayleyMat, skewMat, Matrix.mul_apply, Fin.sum_univ_three];
     field_simp [hden];
     rw [hnorm];
     ring)

private theorem cayleyMat_det (a : E3) (t : ℝ) :
    (cayleyMat a t).det = 1 := by
  have hsq : ∀ s : ℝ, (cayleyMat a s).det ^ 2 = 1 := by
    intro s
    have h1 := congrArg Matrix.det (cayleyMat_orth a s)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h1
    exact h1
  have h0 : (cayleyMat a 0).det = 1 := by
    have hmat0 : cayleyMat a 0 = 1 := by simp [cayleyMat]
    rw [hmat0, Matrix.det_one]
  have hc : 0 ≤ ⟪a, a⟫_ℝ := real_inner_self_nonneg
  have hcont : Continuous (fun s : ℝ ↦ (cayleyMat a s).det) := by
    refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    have hden : Continuous (fun s : ℝ ↦ 1 + s ^ 2 * ⟪a, a⟫_ℝ) := by fun_prop
    have hden_ne : ∀ s : ℝ, 1 + s ^ 2 * ⟪a, a⟫_ℝ ≠ 0 := fun s ↦ by positivity
    simp only [cayleyMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop (disch := assumption)
  by_contra hne
  have hm1 : (cayleyMat a t).det = -1 :=
    (sq_eq_one_iff.mp (hsq t)).resolve_left hne
  have hzero : ∃ s : ℝ, (cayleyMat a s).det = 0 := by
    rcases le_total 0 t with ht | ht
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' (a := (0 : ℝ)) (b := t) ht hcont.continuousOn
        ((Set.mem_Icc (x := (0 : ℝ))).mpr ⟨by linarith [hm1], by linarith [h0]⟩)
      exact ⟨s, hs⟩
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc (a := t) (b := (0 : ℝ)) ht hcont.continuousOn
        ((Set.mem_Icc (x := (0 : ℝ))).mpr ⟨by linarith [hm1], by linarith [h0]⟩)
      exact ⟨s, hs⟩
  rcases hzero with ⟨s, hs⟩
  have hsq_s := hsq s
  rw [hs] at hsq_s
  norm_num at hsq_s

/-- Smooth Cayley curve $t \mapsto g_a(t) \in \mathrm{SO}(3)$ starting at $1$ whose action on any
vector $u \in \mathbb{E}$ has initial velocity $a \times u$ at $t = 0$. -/
noncomputable def so3Curve (a : E3) (t : ℝ) : SO3 :=
  ⟨cayleyMat ((1 / 2 : ℝ) • a) t,
    Matrix.mem_unitaryGroup_iff.mpr (mul_eq_one_comm.mp (cayleyMat_orth _ t)),
    cayleyMat_det _ t⟩

/-- At $t = 0$, the Cayley curve `so3Curve a` passes through the identity rotation. -/
@[simp, grind =]
theorem so3Curve_zero (a : E3) : so3Curve a 0 = 1 := by
  ext i j
  simp [so3Curve, cayleyMat]

/-- Differentiating `t ↦ so3Act (so3Curve a t) u` at `t = 0` yields `cross3 a u`. -/
theorem hasDerivAt_so3Curve_act (a u : E3) :
    HasDerivAt (fun t : ℝ ↦ so3Act (so3Curve a t) u) (cross3 a u) 0 := by
  let b : E3 := (1 / 2 : ℝ) • a
  let c : ℝ := ⟪b, b⟫_ℝ
  have hc : 0 ≤ c := real_inner_self_nonneg
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * c) 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (0 : ℝ) ^ 1) 0 := hasDerivAt_pow 2 (0 : ℝ)
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (h1.mul_const c)).congr_deriv (by ring)
  have hα : HasDerivAt (fun t : ℝ ↦ (2 * t) / (1 + t ^ 2 * c)) 2 0 := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
    convert hnum.div hden (by norm_num : (1 + (0 : ℝ) ^ 2 * c) ≠ 0) using 1
    norm_num
  have hβ : HasDerivAt (fun t : ℝ ↦ (2 * t ^ 2) / (1 + t ^ 2 * c)) 0 0 := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (0 : ℝ) ^ 1) 0 := hasDerivAt_pow 2 (0 : ℝ)
      exact (h1.const_mul 2).congr_deriv (by ring)
    convert hnum.div hden (by norm_num : (1 + (0 : ℝ) ^ 2 * c) ≠ 0) using 1
    norm_num
  have hcoord : ∀ i : Fin 3,
      HasDerivAt (fun t : ℝ ↦ (so3Act (so3Curve a t) u).ofLp i) ((cross3 a u).ofLp i) 0 := by
    intro i
    have hi : (fun t : ℝ ↦ (so3Act (so3Curve a t) u).ofLp i) =
        fun t : ℝ ↦ u.ofLp i + ((2 * t) / (1 + t ^ 2 * c)) * ((skewMat b).mulVec u.ofLp i) +
          ((2 * t ^ 2) / (1 + t ^ 2 * c)) * (((skewMat b * skewMat b).mulVec u.ofLp) i) := by
      ext t
      simp only [so3Act_ofLp, so3Curve, cayleyMat, c, b, Matrix.add_mulVec,
        Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hi]
    have hd := ((hasDerivAt_const (0 : ℝ) (u.ofLp i)).add
      (hα.mul_const ((skewMat b).mulVec u.ofLp i))).add
      (hβ.mul_const (((skewMat b * skewMat b).mulVec u.ofLp) i))
    refine hd.congr_deriv ?_
    rw [skewMat_mulVec]
    simp only [b, cross3_smul_left, PiLp.smul_apply, smul_eq_mul, zero_mul, add_zero]
    ring
  have hpi : HasDerivAt (fun t : ℝ ↦ fun i : Fin 3 ↦ (so3Act (so3Curve a t) u).ofLp i)
      (fun i : Fin 3 ↦ (cross3 a u).ofLp i) 0 :=
    ((hasFDerivAt_pi.mpr fun i ↦ (hcoord i).hasFDerivAt).hasDerivAt).congr_deriv (by ext i; simp)
  have hlin := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.hasFDerivAt
    (x := (so3Act (so3Curve a 0) u).ofLp)
  exact hlin.comp_hasDerivAt 0 hpi

private noncomputable def stdUnitTriangleScheme :
    PolygonScheme (unitSamplePolygon 3 (by omega)) :=
  ⟨fun j ↦ match j with
    | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0, 0]
    | ⟨1, _⟩ => WithLp.toLp 2 ![-1 / 2, √3 / 2, 0]
    | ⟨2, _⟩ => WithLp.toLp 2 ![-1 / 2, -√3 / 2, 0],
    ⟨fun j ↦ by
      have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      change ⟪_, _⟫_ℝ = (1 : ℝ) ^ 2
      rw [inner_eq_dotProduct, one_pow]
      fin_cases j
      · simp [dotProduct, Fin.sum_univ_three]
      · simp only [dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith [hsq3]
      · simp only [dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith [hsq3],
      by
        change ∑ j : Fin 3, _ = 0
        rw [Fin.sum_univ_three]
        ext k
        fin_cases k <;> simp <;> ring⟩⟩

private theorem exists_so3_smul_stdUnitTriangleScheme
    (p : PolygonScheme (unitSamplePolygon 3 (by omega))) :
    ∃ g : SO3, g • stdUnitTriangleScheme = p := by
  let u : E3 := p.1 ⟨0, by decide⟩
  let v : E3 := p.1 ⟨1, by decide⟩
  let w : E3 := p.1 ⟨2, by decide⟩
  have hu : ⟪u, u⟫_ℝ = 1 := (p.2.1 ⟨0, by decide⟩).trans (by change (1 : ℝ) ^ 2 = 1; norm_num)
  have hv : ⟪v, v⟫_ℝ = 1 := (p.2.1 ⟨1, by decide⟩).trans (by change (1 : ℝ) ^ 2 = 1; norm_num)
  have hw : ⟪w, w⟫_ℝ = 1 := (p.2.1 ⟨2, by decide⟩).trans (by change (1 : ℝ) ^ 2 = 1; norm_num)
  have hsum : u + v + w = 0 := by
    have hs : ∑ j : Fin 3, p.1 ⟨j.1, j.2⟩ = 0 := p.2.2
    rw [Fin.sum_univ_three] at hs
    simpa [u, v, w, add_assoc] using hs
  have huv_eq : u + v = -w := eq_neg_of_add_eq_zero_left hsum
  have huv_inner : ⟪u, v⟫_ℝ = -1 / 2 := by
    have hnorm := congrArg (fun x : E3 ↦ ⟪x, x⟫_ℝ) huv_eq
    simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, neg_neg,
      hu, hv, hw] at hnorm
    have hcomm : ⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ := real_inner_comm _ _
    linarith
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_ne : √3 ≠ 0 := by positivity
  let e₁ : E3 := u
  let e₂ : E3 := (2 / √3) • (v + (1 / 2 : ℝ) • u)
  let e₃ : E3 := cross3 e₁ e₂
  have he₁ : ⟪e₁, e₁⟫_ℝ = 1 := hu
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
    simp only [e₁, e₂, inner_smul_right, inner_add_right, hu, huv_inner]
    ring
  have hvu_inner : ⟪v, u⟫_ℝ = -1 / 2 := by rw [real_inner_comm]; exact huv_inner
  have he₂ : ⟪e₂, e₂⟫_ℝ = 1 := by
    simp only [e₂, inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_add_left,
      inner_add_right, hu, hv, huv_inner, hvu_inner]
    field_simp [hsq3_ne]
    nlinarith [hsq3]
  have he₁₃ : ⟪e₁, e₃⟫_ℝ = 0 := inner_cross3_left e₁ e₂
  have he₂₃ : ⟪e₂, e₃⟫_ℝ = 0 := inner_cross3_right e₁ e₂
  have he₃ : ⟪e₃, e₃⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_cross3_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, he₁, he₂, he₁₂]
    ring
  let frame : Fin 3 → E3 := fun c ↦ match c with
    | ⟨0, _⟩ => e₁ | ⟨1, _⟩ => e₂ | ⟨2, _⟩ => e₃
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun r c ↦ (frame c).ofLp r
  have horth : M.transpose * M = 1 := by
    ext i j
    have hij : (M.transpose * M) i j = ⟪frame i, frame j⟫_ℝ := by
      rw [Matrix.mul_apply, inner_eq_dotProduct, dotProduct]
      rfl
    rw [hij, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> dsimp only [frame]
    · rw [he₁]; simp
    · rw [he₁₂]; simp
    · rw [he₁₃]; simp
    · rw [real_inner_comm, he₁₂]; simp
    · rw [he₂]; simp
    · rw [he₂₃]; simp
    · rw [real_inner_comm, he₁₃]; simp
    · rw [real_inner_comm, he₂₃]; simp
    · rw [he₃]; simp
  have hdet : M.det = 1 := by
    have hM_tr : M = (Matrix.of ![e₁.ofLp, e₂.ofLp, e₃.ofLp]).transpose := by
      ext r c; fin_cases c <;> rfl
    rw [hM_tr, Matrix.det_transpose, ← det3_def, det3_eq_inner_cross3]
    exact he₃
  let g : SO3 := ⟨M, Matrix.mem_unitaryGroup_iff'.mpr horth, hdet⟩
  have hact : ∀ x : E3,
      so3Act g x = x.ofLp 0 • e₁ + x.ofLp 1 • e₂ + x.ofLp 2 • e₃ := fun x ↦ by
    ext r
    simp [so3Act_ofLp, g, M, frame, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  refine ⟨g, PolygonScheme.ext fun j ↦ ?_⟩
  have hn3 : (unitSamplePolygon 3 (by omega)).numEdges = 3 := by simp
  change so3Act g (stdUnitTriangleScheme.1 ⟨j.1, j.2⟩) = p.1 j
  rcases j with ⟨_ | _ | _ | k, hk⟩
  · rw [hact]; simp [stdUnitTriangleScheme, e₁, u]
  · rw [hact]
    dsimp only [stdUnitTriangleScheme]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_smul, add_zero, e₁, e₂]
    ext r
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hsq3_ne]
    ring
  · rw [hact]
    dsimp only [stdUnitTriangleScheme]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_smul, add_zero, e₁, e₂]
    have hw_eq : w = -u - v := by
      apply eq_of_sub_eq_zero
      calc w - (-u - v) = u + v + w := by abel
        _ = 0 := hsum
    change _ = w
    rw [hw_eq]
    ext r
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hsq3_ne]
    ring
  · rw [hn3] at hk; omega

/-- The moduli space `PolygonModuli (unitSamplePolygon 3 _)` of unit equilateral triangles is a
singleton: every two realizations differ by an element of $\mathrm{SO}(3)$. -/
theorem subsingleton_polygonModuli_three :
    Subsingleton (PolygonModuli (unitSamplePolygon 3 (by omega))) := by
  refine ⟨Quotient.ind₂ fun p₁ p₂ ↦ ?_⟩
  obtain ⟨g₁, rfl⟩ := exists_so3_smul_stdUnitTriangleScheme p₁
  obtain ⟨g₂, rfl⟩ := exists_so3_smul_stdUnitTriangleScheme p₂
  change polygonModuliMk (g₁ • stdUnitTriangleScheme) =
    polygonModuliMk (g₂ • stdUnitTriangleScheme)
  rw [polygonModuliMk_smul, polygonModuliMk_smul]

end Papers.arxiv_2408_02517

end

@[expose] public section

namespace Papers.arxiv_2408_02517

open scoped InnerProductSpace

/-! ### 1. Tangent Spaces of Polygon Schemes -/

section TangentSpaces

/-- The Zariski tangent space $T_p(\mathbb{E}^P/\mathcal{E})$ at $p \in \mathbb{E}^P/\mathcal{E}$,
consisting of edge variation tuples $t$ orthogonal to each edge $p_j$ with $\sum_j t_j = 0$. -/
def PolygonTangentSpace (P : SamplePolygon) (p : PolygonScheme P) :
    Submodule ℝ (Fin P.numEdges → E3) where
  carrier := {t | (∀ j, ⟪t j, p.1 j⟫_ℝ = 0) ∧ ∑ j, t j = 0}
  add_mem' {a b} ha hb := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · simp only [Pi.add_apply, inner_add_left, ha.1 j, hb.1 j, add_zero]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, ha.2, hb.2, add_zero]
  zero_mem' := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · simp
    · simp
  smul_mem' c {a} ha := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · simp only [Pi.smul_apply, inner_smul_left, RCLike.conj_to_real, ha.1 j, mul_zero]
    · simp only [Pi.smul_apply, ← Finset.smul_sum, ha.2, smul_zero]

/-- Membership characterization for `PolygonTangentSpace P p`. -/
theorem mem_polygonTangentSpace_iff (P : SamplePolygon) (p : PolygonScheme P)
    (t : Fin P.numEdges → E3) :
    t ∈ PolygonTangentSpace P p ↔ (∀ j, ⟪t j, p.1 j⟫_ℝ = 0) ∧ ∑ j, t j = 0 := Iff.rfl

@[simp, grind =]
theorem PolygonTangentSpace.inner_apply (P : SamplePolygon) (p : PolygonScheme P)
    (t : PolygonTangentSpace P p) (j : Fin P.numEdges) :
    ⟪t.1 j, p.1 j⟫_ℝ = 0 := t.2.1 j

@[simp, grind =]
theorem PolygonTangentSpace.sum_eq_zero (P : SamplePolygon) (p : PolygonScheme P)
    (t : PolygonTangentSpace P p) :
    ∑ j : Fin P.numEdges, t.1 j = 0 := t.2.2

/-- The tangent space $T_{\mathbf{p}}(\mathbb{E}^{\mathbf{P}}/\mathcal{E})$ of a product
polygon scheme at $\mathbf{p} = (p_0, \dots, p_{m-1})$. -/
def MultiPolygonTangentSpace {m : ℕ} (P : Fin m → SamplePolygon) (p : MultiPolygonScheme P) :
    Submodule ℝ (∀ i, Fin (P i).numEdges → E3) where
  carrier := {t | ∀ i, t i ∈ PolygonTangentSpace (P i) (p i)}
  add_mem' {a b} ha hb := by
    intro i; exact (PolygonTangentSpace (P i) (p i)).add_mem (ha i) (hb i)
  zero_mem' := by
    intro i; exact (PolygonTangentSpace (P i) (p i)).zero_mem
  smul_mem' c {a} ha := by
    intro i; exact (PolygonTangentSpace (P i) (p i)).smul_mem c (ha i)

/-- Membership characterization for `MultiPolygonTangentSpace P p`. -/
theorem mem_multiPolygonTangentSpace_iff {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) (t : ∀ i, Fin (P i).numEdges → E3) :
    t ∈ MultiPolygonTangentSpace P p ↔ ∀ i, t i ∈ PolygonTangentSpace (P i) (p i) := Iff.rfl

/-- Canonical product decomposition $T_{\mathbf{p}}(\mathbb{E}^{\mathbf{P}}/\mathcal{E})
\simeq \prod_i T_{p_i}(\mathbb{E}^{P_i}/\mathcal{E})$. -/
def multiPolygonTangentSpaceEquiv {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) :
    MultiPolygonTangentSpace P p ≃ₗ[ℝ] ∀ i, PolygonTangentSpace (P i) (p i) where
  toFun t i := ⟨t.1 i, t.2 i⟩
  invFun t := ⟨fun i ↦ (t i).1, fun i ↦ (t i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem multiPolygonTangentSpaceEquiv_apply {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) (t : MultiPolygonTangentSpace P p) (i : Fin m) :
    (multiPolygonTangentSpaceEquiv P p t i).1 = t.1 i := rfl

@[simp, grind =]
theorem multiPolygonTangentSpaceEquiv_symm_apply {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) (t : ∀ i, PolygonTangentSpace (P i) (p i)) (i : Fin m) :
    ((multiPolygonTangentSpaceEquiv P p).symm t).1 i = (t i).1 := rfl

end TangentSpaces

/-! ### 2. Singular Points and Tangent-Space Dimensions -/

section SingularPoints

/-- A point $p \in \mathbb{E}^P/\mathcal{E}$ is *singular* if all edge vectors $p_j$ are
pairwise collinear (equivalently, all lie on a common line through the origin). -/
def IsSingularPolygonPoint (P : SamplePolygon) (p : PolygonScheme P) : Prop :=
  ∀ j₁ j₂ : Fin P.numEdges, cross3 (p.1 j₁) (p.1 j₂) = 0

/-- Definitional expansion of `IsSingularPolygonPoint`. -/
theorem isSingularPolygonPoint_def (P : SamplePolygon) (p : PolygonScheme P) :
    IsSingularPolygonPoint P p ↔ ∀ j₁ j₂ : Fin P.numEdges, cross3 (p.1 j₁) (p.1 j₂) = 0 :=
  Iff.rfl

/-- A point $p \in \mathbb{E}^P/\mathcal{E}$ is singular iff every edge vector $p_j$ is a scalar
multiple of the initial edge vector $p_0$. -/
theorem isSingularPolygonPoint_iff_exists_smul (P : SamplePolygon) (p : PolygonScheme P) :
    IsSingularPolygonPoint P p ↔
      ∀ j : Fin P.numEdges, ∃ c : ℝ, p.1 j = c • p.1 ⟨0, P.numEdges_pos⟩ := by
  let j₀ : Fin P.numEdges := ⟨0, P.numEdges_pos⟩
  constructor
  · intro hp j
    exact exists_smul_eq_of_cross3_eq_zero (p.apply_ne_zero j₀) (hp j₀ j)
  · intro h j₁ j₂
    obtain ⟨c₁, hc₁⟩ := h j₁
    obtain ⟨c₂, hc₂⟩ := h j₂
    rw [hc₁, hc₂, cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, smul_zero]

/-- At a singular point, every edge spans the same $1$-dimensional subspace as edge $0$. -/
theorem IsSingularPolygonPoint.span_eq (P : SamplePolygon) (p : PolygonScheme P)
    (hp : IsSingularPolygonPoint P p) (j : Fin P.numEdges) :
    Submodule.span ℝ {p.1 j} = Submodule.span ℝ {p.1 ⟨0, P.numEdges_pos⟩} := by
  let j₀ : Fin P.numEdges := ⟨0, P.numEdges_pos⟩
  obtain ⟨c, hc⟩ := (isSingularPolygonPoint_iff_exists_smul P p).mp hp j
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply p.apply_ne_zero j
    rw [hc, zero_smul]
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem, hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    have hinv : p.1 j₀ = c⁻¹ • p.1 j := by rw [hc, inv_smul_smul₀ hc0]
    rw [hinv]
    exact Submodule.smul_mem _ c⁻¹ (Submodule.subset_span (Set.mem_singleton _))

/-- A point $\mathbf{p} \in \mathbb{E}^{\mathbf{P}}/\mathcal{E}$ is *singular* if at least one
component $p_i \in \mathbb{E}^{P_i}/\mathcal{E}$ is singular. -/
def IsSingularMultiPolygonPoint {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) : Prop :=
  ∃ i : Fin m, IsSingularPolygonPoint (P i) (p i)

/-- Definitional expansion of `IsSingularMultiPolygonPoint`. -/
theorem isSingularMultiPolygonPoint_def {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) :
    IsSingularMultiPolygonPoint P p ↔ ∃ i : Fin m, IsSingularPolygonPoint (P i) (p i) :=
  Iff.rfl

private abbrev OrthEdgeSpace (P : SamplePolygon) (p : PolygonScheme P) : Type :=
  ∀ j : Fin P.numEdges, (Submodule.span ℝ {p.1 j})ᗮ

private theorem finrank_E3 : Module.finrank ℝ E3 = 3 := by
  exact finrank_euclideanSpace_fin

private theorem finrank_orth_edge (P : SamplePolygon) (p : PolygonScheme P)
    (j : Fin P.numEdges) :
    Module.finrank ℝ (Submodule.span ℝ {p.1 j})ᗮ = 2 := by
  have h1 : Module.finrank ℝ (Submodule.span ℝ {p.1 j}) = 1 :=
    finrank_span_singleton (p.apply_ne_zero j)
  have hsum : Module.finrank ℝ (Submodule.span ℝ {p.1 j}) +
      Module.finrank ℝ (Submodule.span ℝ {p.1 j})ᗮ = 3 := by
    rw [Submodule.finrank_add_finrank_orthogonal, finrank_E3]
  omega

private theorem finrank_orthEdgeSpace (P : SamplePolygon) (p : PolygonScheme P) :
    Module.finrank ℝ (OrthEdgeSpace P p) = 2 * P.numEdges := by
  rw [Module.finrank_pi_fintype]
  simp only [finrank_orth_edge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private noncomputable def orthSumMap (P : SamplePolygon) (p : PolygonScheme P) :
    OrthEdgeSpace P p →ₗ[ℝ] E3 where
  toFun t := ∑ j : Fin P.numEdges, (t j).1
  map_add' t₁ t₂ := by
    simp only [Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib]
  map_smul' c t := by
    simp only [Pi.smul_apply, Submodule.coe_smul, ← Finset.smul_sum, RingHom.id_apply]

private noncomputable def polygonTangentSpaceEquivKer (P : SamplePolygon) (p : PolygonScheme P) :
    PolygonTangentSpace P p ≃ₗ[ℝ] LinearMap.ker (orthSumMap P p) where
  toFun t :=
    ⟨fun j ↦ ⟨t.1 j, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (t.2.1 j)⟩, t.2.2⟩
  invFun s :=
    ⟨fun j ↦ (s.1 j).1,
      ⟨fun j ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mp (s.1 j).2, s.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def singleOrthVec (P : SamplePolygon) (p : PolygonScheme P)
    (j₀ : Fin P.numEdges) (u : (Submodule.span ℝ {p.1 j₀})ᗮ) : OrthEdgeSpace P p :=
  fun j ↦ if hj : j = j₀ then ⟨u.1, hj ▸ u.2⟩ else 0

private theorem orthSumMap_singleOrthVec (P : SamplePolygon) (p : PolygonScheme P)
    (j₀ : Fin P.numEdges) (u : (Submodule.span ℝ {p.1 j₀})ᗮ) :
    orthSumMap P p (singleOrthVec P p j₀ u) = u.1 := by
  change ∑ j : Fin P.numEdges, (singleOrthVec P p j₀ u j).1 = u.1
  rw [Finset.sum_eq_single j₀]
  · simp [singleOrthVec]
  · intro j _ hj
    simp [singleOrthVec, hj]
  · intro h
    exact (h (Finset.mem_univ j₀)).elim

private theorem range_orthSumMap_of_isSingular (P : SamplePolygon) (p : PolygonScheme P)
    (hp : IsSingularPolygonPoint P p) :
    LinearMap.range (orthSumMap P p) = (Submodule.span ℝ {p.1 ⟨0, P.numEdges_pos⟩})ᗮ := by
  let j₀ : Fin P.numEdges := ⟨0, P.numEdges_pos⟩
  let H₀ : Submodule ℝ E3 := (Submodule.span ℝ {p.1 j₀})ᗮ
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    change ∑ j : Fin P.numEdges, (t j).1 ∈ H₀
    refine Submodule.sum_mem H₀ fun j _ ↦ ?_
    have hspan : (Submodule.span ℝ {p.1 j})ᗮ = H₀ := by
      dsimp only [H₀]
      rw [IsSingularPolygonPoint.span_eq P p hp j]
    exact hspan ▸ (t j).2
  · intro v hv
    exact ⟨singleOrthVec P p j₀ ⟨v, hv⟩, orthSumMap_singleOrthVec P p j₀ ⟨v, hv⟩⟩

private theorem range_orthSumMap_of_not_isSingular (P : SamplePolygon) (p : PolygonScheme P)
    (hp : ¬ IsSingularPolygonPoint P p) :
    LinearMap.range (orthSumMap P p) = ⊤ := by
  let R := LinearMap.range (orthSumMap P p)
  by_contra hne
  have hlt : Module.finrank ℝ R < 3 := by
    have hle : Module.finrank ℝ R ≤ 3 := by simpa [finrank_E3] using Submodule.finrank_le R
    have hneq : Module.finrank ℝ R ≠ 3 := fun heq ↦
      hne (Submodule.eq_top_of_finrank_eq (heq.trans finrank_E3.symm))
    omega
  have horth : Module.finrank ℝ R + Module.finrank ℝ Rᗮ = 3 := by
    rw [Submodule.finrank_add_finrank_orthogonal, finrank_E3]
  obtain ⟨⟨w, hwR⟩, hw0⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank ℝ Rᗮ)
  have hw_ne : w ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
  have hw_span : ∀ j : Fin P.numEdges, w ∈ Submodule.span ℝ {p.1 j} := by
    intro j
    rw [← Submodule.orthogonal_orthogonal (K := Submodule.span ℝ {p.1 j}),
      Submodule.mem_orthogonal]
    intro u hu
    have huR : u ∈ R := ⟨singleOrthVec P p j ⟨u, hu⟩, orthSumMap_singleOrthVec P p j ⟨u, hu⟩⟩
    exact hwR u huR
  apply hp
  intro j₁ j₂
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (hw_span j₁)
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp (hw_span j₂)
  have hc₁0 : c₁ ≠ 0 := by rintro rfl; apply hw_ne; rw [← hc₁, zero_smul]
  have hc₂0 : c₂ ≠ 0 := by rintro rfl; apply hw_ne; rw [← hc₂, zero_smul]
  have hp₁ : p.1 j₁ = c₁⁻¹ • w := by rw [← hc₁, inv_smul_smul₀ hc₁0]
  have hp₂ : p.1 j₂ = c₂⁻¹ • w := by rw [← hc₂, inv_smul_smul₀ hc₂0]
  rw [hp₁, hp₂, cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, smul_zero]

/-- At a non-singular point $p \in \mathbb{E}^P/\mathcal{E}$, the tangent space has dimension
$2|F| - 3$. -/
theorem finrank_polygonTangentSpace_of_not_isSingular (P : SamplePolygon) (p : PolygonScheme P)
    (hp : ¬ IsSingularPolygonPoint P p) :
    Module.finrank ℝ (PolygonTangentSpace P p) = 2 * P.numEdges - 3 := by
  have hker : Module.finrank ℝ (PolygonTangentSpace P p) =
      Module.finrank ℝ (LinearMap.ker (orthSumMap P p)) :=
    (polygonTangentSpaceEquivKer P p).finrank_eq
  have hrk := LinearMap.finrank_range_add_finrank_ker (orthSumMap P p)
  rw [range_orthSumMap_of_not_isSingular P p hp, finrank_top, finrank_E3,
    finrank_orthEdgeSpace] at hrk
  omega

/-- At a singular point $p \in \mathbb{E}^P/\mathcal{E}$, the tangent space has dimension
$2|F| - 2$. -/
theorem finrank_polygonTangentSpace_of_isSingular (P : SamplePolygon) (p : PolygonScheme P)
    (hp : IsSingularPolygonPoint P p) :
    Module.finrank ℝ (PolygonTangentSpace P p) = 2 * P.numEdges - 2 := by
  have hker : Module.finrank ℝ (PolygonTangentSpace P p) =
      Module.finrank ℝ (LinearMap.ker (orthSumMap P p)) :=
    (polygonTangentSpaceEquivKer P p).finrank_eq
  have hrk := LinearMap.finrank_range_add_finrank_ker (orthSumMap P p)
  rw [range_orthSumMap_of_isSingular P p hp, finrank_orth_edge, finrank_orthEdgeSpace] at hrk
  omega

/-- Dimension formula for the tangent space $T_{\mathbf{p}}(\mathbb{E}^{\mathbf{P}}/\mathcal{E})$:
it equals the number of singular polygon components plus $\sum_i (2|F_i| - 3)$. -/
theorem finrank_multiPolygonTangentSpace_singular {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) :
    Module.finrank ℝ (MultiPolygonTangentSpace P p) =
      Nat.card {i : Fin m // IsSingularPolygonPoint (P i) (p i)} +
        ∑ i : Fin m, (2 * (P i).numEdges - 3) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    (multiPolygonTangentSpaceEquiv P p).finrank_eq, Module.finrank_pi_fintype]
  have hcomp : ∀ i : Fin m,
      Module.finrank ℝ (PolygonTangentSpace (P i) (p i)) =
        (if IsSingularPolygonPoint (P i) (p i) then 1 else 0) +
          (2 * (P i).numEdges - 3) := by
    intro i
    have h3 : 3 ≤ (P i).numEdges := (P i).three_le_numEdges
    by_cases hsing : IsSingularPolygonPoint (P i) (p i)
    · rw [ite_eq_left hsing, finrank_polygonTangentSpace_of_isSingular (P i) (p i) hsing]
      omega
    · rw [ite_eq_right hsing, finrank_polygonTangentSpace_of_not_isSingular (P i) (p i) hsing]
      omega
  simp_rw [hcomp, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]

end SingularPoints

/-! ### 3. Lie Algebra $\mathfrak{so}_3$ and $\mathrm{SO}(3)^n$-Orbit Tangent Space -/

section LieAlgebraAndOrbit

/-- The Lie algebra $\mathfrak{so}_3$ of skew-symmetric linear endomorphisms of $\mathbb{E}$. -/
noncomputable def so3LieAlgebra : Submodule ℝ (E3 →ₗ[ℝ] E3) where
  carrier := {A | ∀ u v : E3, ⟪A u, v⟫_ℝ + ⟪u, A v⟫_ℝ = 0}
  add_mem' {A B} hA hB := by
    intro u v
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right]
    linarith [hA u v, hB u v]
  zero_mem' := by
    intro u v; simp
  smul_mem' c {A} hA := by
    intro u v
    simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    linear_combination c * hA u v

/-- Membership characterization for `so3LieAlgebra`. -/
theorem mem_so3LieAlgebra_iff (A : E3 →ₗ[ℝ] E3) :
    A ∈ so3LieAlgebra ↔ ∀ u v : E3, ⟪A u, v⟫_ℝ + ⟪u, A v⟫_ℝ = 0 := Iff.rfl

/-- Every element of $\mathfrak{so}_3$ satisfies $\langle A u, u \rangle = 0$. -/
theorem so3LieAlgebra.inner_self (A : so3LieAlgebra) (u : E3) : ⟪A.1 u, u⟫_ℝ = 0 := by
  have h := A.2 u u
  have hcomm : ⟪u, A.1 u⟫_ℝ = ⟪A.1 u, u⟫_ℝ := real_inner_comm _ _
  linarith

private def stdBasisE3 (k : Fin 3) : E3 :=
  WithLp.toLp 2 (Pi.single k 1)

private theorem e3_eq_sum_stdBasis (u : E3) :
    u = u.ofLp 0 • stdBasisE3 0 + u.ofLp 1 • stdBasisE3 1 + u.ofLp 2 • stdBasisE3 2 := by
  ext i
  fin_cases i <;> simp [stdBasisE3]

private theorem det3_stdBasis (a : E3) :
    det3 a (stdBasisE3 1) (stdBasisE3 2) = a.ofLp 0 ∧
      det3 a (stdBasisE3 2) (stdBasisE3 0) = a.ofLp 1 ∧
      det3 a (stdBasisE3 0) (stdBasisE3 1) = a.ofLp 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [det3_eq_inner_cross3, inner_eq_dotProduct, cross3_ofLp]
    simp [stdBasisE3, crossProduct, dotProduct]

/-- Linear isomorphism $\mathfrak{so}_3 \simeq \mathbb{E}$ identifying $a \in \mathbb{E}$ with
the skew-symmetric operator $u \mapsto a \times u$. -/
noncomputable def so3LieEquivE3 : so3LieAlgebra ≃ₗ[ℝ] E3 where
  toFun A :=
    WithLp.toLp 2 ![⟪A.1 (WithLp.toLp 2 (Pi.single 1 1)), WithLp.toLp 2 (Pi.single 2 1)⟫_ℝ,
      ⟪A.1 (WithLp.toLp 2 (Pi.single 2 1)), WithLp.toLp 2 (Pi.single 0 1)⟫_ℝ,
      ⟪A.1 (WithLp.toLp 2 (Pi.single 0 1)), WithLp.toLp 2 (Pi.single 1 1)⟫_ℝ]
  invFun a :=
    ⟨{ toFun := fun u ↦ cross3 a u
       map_add' := by intro u v; exact cross3_add_right a u v
       map_smul' := by intro c u; exact cross3_smul_right c a u },
     by
       intro u v
       change ⟪cross3 a u, v⟫_ℝ + ⟪u, cross3 a v⟫_ℝ = 0
       have hcomm : ⟪u, cross3 a v⟫_ℝ = ⟪cross3 a v, u⟫_ℝ := real_inner_comm _ _
       rw [hcomm, ← det3_eq_inner_cross3, ← det3_eq_inner_cross3, det3_swap₂₃, neg_add_cancel]⟩
  left_inv := by
    intro A
    let ax : E3 := WithLp.toLp 2 ![⟪A.1 (stdBasisE3 1), stdBasisE3 2⟫_ℝ,
      ⟪A.1 (stdBasisE3 2), stdBasisE3 0⟫_ℝ,
      ⟪A.1 (stdBasisE3 0), stdBasisE3 1⟫_ℝ]
    have hbasis : ∀ i j : Fin 3,
        ⟪cross3 ax (stdBasisE3 i), stdBasisE3 j⟫_ℝ = ⟪A.1 (stdBasisE3 i), stdBasisE3 j⟫_ℝ := by
      intro i j
      rw [← det3_eq_inner_cross3]
      obtain ⟨h0, h1, h2⟩ := det3_stdBasis ax
      have ha0 : ax.ofLp 0 = ⟪A.1 (stdBasisE3 1), stdBasisE3 2⟫_ℝ := rfl
      have ha1 : ax.ofLp 1 = ⟪A.1 (stdBasisE3 2), stdBasisE3 0⟫_ℝ := rfl
      have ha2 : ax.ofLp 2 = ⟪A.1 (stdBasisE3 0), stdBasisE3 1⟫_ℝ := rfl
      have hskew : ∀ p q : Fin 3,
          ⟪A.1 (stdBasisE3 p), stdBasisE3 q⟫_ℝ = -⟪A.1 (stdBasisE3 q), stdBasisE3 p⟫_ℝ := by
        intro p q
        have h := A.2 (stdBasisE3 p) (stdBasisE3 q)
        have hcomm : ⟪stdBasisE3 p, A.1 (stdBasisE3 q)⟫_ℝ = ⟪A.1 (stdBasisE3 q), stdBasisE3 p⟫_ℝ :=
          real_inner_comm _ _
        linarith
      fin_cases i <;> fin_cases j
      · change det3 ax (stdBasisE3 0) (stdBasisE3 0) = ⟪A.1 (stdBasisE3 0), stdBasisE3 0⟫_ℝ
        rw [det3_eq_inner_cross3, real_inner_comm, inner_cross3_right, so3LieAlgebra.inner_self A]
      · change det3 ax (stdBasisE3 0) (stdBasisE3 1) = ⟪A.1 (stdBasisE3 0), stdBasisE3 1⟫_ℝ
        rw [h2, ha2]
      · change det3 ax (stdBasisE3 0) (stdBasisE3 2) = ⟪A.1 (stdBasisE3 0), stdBasisE3 2⟫_ℝ
        rw [det3_swap₂₃, h1, ha1, hskew 0 2]
      · change det3 ax (stdBasisE3 1) (stdBasisE3 0) = ⟪A.1 (stdBasisE3 1), stdBasisE3 0⟫_ℝ
        rw [det3_swap₂₃, h2, ha2, hskew 1 0]
      · change det3 ax (stdBasisE3 1) (stdBasisE3 1) = ⟪A.1 (stdBasisE3 1), stdBasisE3 1⟫_ℝ
        rw [det3_eq_inner_cross3, real_inner_comm, inner_cross3_right, so3LieAlgebra.inner_self A]
      · change det3 ax (stdBasisE3 1) (stdBasisE3 2) = ⟪A.1 (stdBasisE3 1), stdBasisE3 2⟫_ℝ
        rw [h0, ha0]
      · change det3 ax (stdBasisE3 2) (stdBasisE3 0) = ⟪A.1 (stdBasisE3 2), stdBasisE3 0⟫_ℝ
        rw [h1, ha1]
      · change det3 ax (stdBasisE3 2) (stdBasisE3 1) = ⟪A.1 (stdBasisE3 2), stdBasisE3 1⟫_ℝ
        rw [det3_swap₂₃, h0, ha0, hskew 2 1]
      · change det3 ax (stdBasisE3 2) (stdBasisE3 2) = ⟪A.1 (stdBasisE3 2), stdBasisE3 2⟫_ℝ
        rw [det3_eq_inner_cross3, real_inner_comm, inner_cross3_right, so3LieAlgebra.inner_self A]
    apply Subtype.ext
    refine LinearMap.ext fun u ↦ ?_
    refine ext_inner_right ℝ fun v ↦ ?_
    change ⟪cross3 ax u, v⟫_ℝ = ⟪A.1 u, v⟫_ℝ
    rw [e3_eq_sum_stdBasis u, e3_eq_sum_stdBasis v]
    simp only [cross3_add_right, cross3_smul_right, map_add, map_smul, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    simp_rw [hbasis]
  right_inv := by
    intro a
    obtain ⟨h0, h1, h2⟩ := det3_stdBasis a
    ext i
    fin_cases i
    · change ⟪cross3 a (stdBasisE3 1), stdBasisE3 2⟫_ℝ = a.ofLp 0
      rw [← det3_eq_inner_cross3, h0]
    · change ⟪cross3 a (stdBasisE3 2), stdBasisE3 0⟫_ℝ = a.ofLp 1
      rw [← det3_eq_inner_cross3, h1]
    · change ⟪cross3 a (stdBasisE3 0), stdBasisE3 1⟫_ℝ = a.ofLp 2
      rw [← det3_eq_inner_cross3, h2]
  map_add' A B := by
    ext i
    fin_cases i <;> simp [inner_add_left]
  map_smul' c A := by
    ext i
    fin_cases i <;> simp [inner_smul_left]

@[simp, grind =]
theorem so3LieEquivE3_symm_apply (a u : E3) :
    (so3LieEquivE3.symm a).1 u = cross3 a u := rfl

/-- The Lie algebra $\mathfrak{so}_3$ has real dimension $3$. -/
theorem finrank_so3LieAlgebra : Module.finrank ℝ so3LieAlgebra = 3 := by
  rw [so3LieEquivE3.finrank_eq, finrank_E3]

/-- Infinitesimal $\mathrm{SO}(3)$ action map $\mathfrak{so}_3 \to T_p(\mathbb{E}^P/\mathcal{E})$,
sending $A \in \mathfrak{so}_3$ to $j \mapsto A(p_j)$. -/
noncomputable def so3OrbitTangentMap (P : SamplePolygon) (p : PolygonScheme P) :
    so3LieAlgebra →ₗ[ℝ] PolygonTangentSpace P p where
  toFun A :=
    ⟨fun j ↦ A.1 (p.1 j),
      ⟨fun j ↦ so3LieAlgebra.inner_self A (p.1 j),
        by rw [← map_sum, p.sum_eq_zero, map_zero]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem so3OrbitTangentMap_apply (P : SamplePolygon) (p : PolygonScheme P)
    (A : so3LieAlgebra) (j : Fin P.numEdges) :
    (so3OrbitTangentMap P p A).1 j = A.1 (p.1 j) := rfl

/-- The tangent space $T_p(\mathrm{SO}(3) p) \le T_p(\mathbb{E}^P/\mathcal{E})$ to the
$\mathrm{SO}(3)$-orbit of $p$. -/
noncomputable def so3OrbitTangentSpace (P : SamplePolygon) (p : PolygonScheme P) :
    Submodule ℝ (PolygonTangentSpace P p) :=
  LinearMap.range (so3OrbitTangentMap P p)

/-- A tangent vector $t \in T_p(\mathbb{E}^P/\mathcal{E})$ lies in $T_p(\mathrm{SO}(3)p)$ iff
there exists $a \in \mathbb{E}$ such that $t_j = a \times p_j$ for all $j$. -/
theorem mem_so3OrbitTangentSpace_iff_exists_cross3 (P : SamplePolygon) (p : PolygonScheme P)
    (t : PolygonTangentSpace P p) :
    t ∈ so3OrbitTangentSpace P p ↔ ∃ a : E3, ∀ j, t.1 j = cross3 a (p.1 j) := by
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨so3LieEquivE3 A, fun j ↦ ?_⟩
    have hA : so3LieEquivE3.symm (so3LieEquivE3 A) = A := so3LieEquivE3.symm_apply_apply A
    calc (so3OrbitTangentMap P p A).1 j = A.1 (p.1 j) := rfl
      _ = (so3LieEquivE3.symm (so3LieEquivE3 A)).1 (p.1 j) := by rw [hA]
      _ = cross3 (so3LieEquivE3 A) (p.1 j) := so3LieEquivE3_symm_apply _ _
  · rintro ⟨a, ha⟩
    refine ⟨so3LieEquivE3.symm a, Subtype.ext (funext fun j ↦ ?_)⟩
    rw [so3OrbitTangentMap_apply, so3LieEquivE3_symm_apply, ha j]

private theorem exists_so3LieAlgebra_of_skew_on_subspace (W : Submodule ℝ E3)
    (L : W →ₗ[ℝ] E3) (hL : ∀ u v : W, ⟪L u, v.1⟫_ℝ + ⟪u.1, L v⟫_ℝ = 0) :
    ∃ A : so3LieAlgebra, ∀ w : W, A.1 w.1 = L w := by
  let b := stdOrthonormalBasis ℝ W
  let u : Fin (Module.finrank ℝ W) → E3 := fun i ↦ (b i).1
  let v : Fin (Module.finrank ℝ W) → E3 := fun i ↦ L (b i)
  have hu_orth : ∀ i k, ⟪u i, u k⟫_ℝ = if i = k then 1 else 0 := fun i k ↦
    (W.coe_inner (b i) (b k)).trans (orthonormal_iff_ite.mp b.orthonormal i k)
  have huv : ∀ i k, ⟪v i, u k⟫_ℝ + ⟪u i, v k⟫_ℝ = 0 := fun i k ↦ hL (b i) (b k)
  let A_lin : E3 →ₗ[ℝ] E3 :=
    { toFun := fun x ↦
        (∑ i, ⟪u i, x⟫_ℝ • v i) - (∑ i, ⟪v i, x⟫_ℝ • u i) +
          ∑ i, ∑ k, (⟪v i, u k⟫_ℝ * ⟪u k, x⟫_ℝ) • u i
      map_add' := fun x y ↦ by
        simp only [inner_add_right, add_smul, mul_add, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x ↦ by
        simp only [inner_smul_right, RingHom.id_apply, smul_add, smul_sub,
          Finset.smul_sum, smul_smul]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        ring }
  have hA_skew : A_lin ∈ so3LieAlgebra := by
    intro x y
    have hcomm : ⟪x, A_lin y⟫_ℝ = ⟪A_lin y, x⟫_ℝ := real_inner_comm _ _
    rw [hcomm]
    simp only [A_lin, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left, inner_sub_left,
      sum_inner, inner_smul_left, RCLike.conj_to_real]
    have hs12 :
        (∑ i, ⟪u i, x⟫_ℝ * ⟪v i, y⟫_ℝ - ∑ i, ⟪v i, x⟫_ℝ * ⟪u i, y⟫_ℝ) +
          (∑ i, ⟪u i, y⟫_ℝ * ⟪v i, x⟫_ℝ - ∑ i, ⟪v i, y⟫_ℝ * ⟪u i, x⟫_ℝ) = 0 := by
      rw [sub_add_sub_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hdbl :
        (∑ i, ∑ k, ⟪v i, u k⟫_ℝ * ⟪u k, x⟫_ℝ * ⟪u i, y⟫_ℝ) +
          (∑ i, ∑ k, ⟪v i, u k⟫_ℝ * ⟪u k, y⟫_ℝ * ⟪u i, x⟫_ℝ) = 0 := by
      rw [Finset.sum_comm (f := fun i k ↦ ⟪v i, u k⟫_ℝ * ⟪u k, y⟫_ℝ * ⟪u i, x⟫_ℝ),
        ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hvk : ⟪v k, u i⟫_ℝ = ⟪u i, v k⟫_ℝ := real_inner_comm _ _
      rw [hvk]
      linear_combination (⟪u k, x⟫_ℝ * ⟪u i, y⟫_ℝ) * huv i k
    linarith [hs12, hdbl]
  refine ⟨⟨A_lin, hA_skew⟩, fun w ↦ ?_⟩
  have hbasis : ∀ i₀, A_lin (u i₀) = v i₀ := fun i₀ ↦ by
    simp only [A_lin, LinearMap.coe_mk, AddHom.coe_mk, hu_orth]
    have hs1 : (∑ i, (if i = i₀ then (1 : ℝ) else 0) • v i) = v i₀ := by simp
    have hs3 : (∑ i, ∑ k, (⟪v i, u k⟫_ℝ * if k = i₀ then (1 : ℝ) else 0) • u i) =
        ∑ i, ⟪v i, u i₀⟫_ℝ • u i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hs1, hs3, sub_add_cancel]
  have hw : w.1 = ∑ i, b.repr w i • u i := by
    have hsum := congrArg Subtype.val (b.sum_repr w).symm
    simpa [u] using hsum
  have hLw : L w = ∑ i, b.repr w i • v i := by
    conv_lhs => rw [← b.sum_repr w, map_sum]
    simp [v]
  rw [hw, map_sum, hLw]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hbasis i]

/-- Geometric orbit characterization of $T_p(\mathrm{SO}(3) p)$: a tangent vector
$t \in T_p(\mathbb{E}^P/\mathcal{E})$ lies in $T_p(\mathrm{SO}(3) p)$ iff $t$ is the velocity at
$0$ of a curve $s \mapsto g(s) \cdot p$ in the $\mathrm{SO}(3)$-orbit starting at $g(0) = 1$. -/
theorem mem_so3OrbitTangentSpace_iff_exists_orbitCurve (P : SamplePolygon) (p : PolygonScheme P)
    (t : PolygonTangentSpace P p) :
    t ∈ so3OrbitTangentSpace P p ↔
      ∃ g : ℝ → SO3, g 0 = 1 ∧ HasDerivAt (fun s : ℝ ↦ (g s • p).1) t.1 0 := by
  constructor
  · intro ht
    obtain ⟨a, ha⟩ := (mem_so3OrbitTangentSpace_iff_exists_cross3 P p t).mp ht
    refine ⟨so3Curve a, so3Curve_zero a, ?_⟩
    exact ((hasFDerivAt_pi.mpr fun j ↦
      (hasDerivAt_so3Curve_act a (p.1 j)).hasFDerivAt).hasDerivAt).congr_deriv
      (by ext j; simp [ha j])
  · rintro ⟨g, hg0, hd⟩
    have hd_j : ∀ j : Fin P.numEdges, HasDerivAt (fun s : ℝ ↦ (g s • p).1 j) (t.1 j) 0 :=
      fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin P.numEdges ↦ E3) j).hasFDerivAt
        |>.comp_hasDerivAt 0 hd
    have hp0 : ∀ j : Fin P.numEdges, (g 0 • p).1 j = p.1 j := fun j ↦ by simp [hg0]
    let F : (Fin P.numEdges → ℝ) →ₗ[ℝ] E3 :=
      { toFun := fun c ↦ ∑ j, c j • p.1 j
        map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by simp [mul_smul, Finset.smul_sum] }
    let G : (Fin P.numEdges → ℝ) →ₗ[ℝ] E3 :=
      { toFun := fun c ↦ ∑ j, c j • t.1 j
        map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by simp [mul_smul, Finset.smul_sum] }
    have hker : LinearMap.ker F ≤ LinearMap.ker G := by
      intro c hc
      rw [LinearMap.mem_ker] at hc ⊢
      have hd_sum : HasDerivAt (fun s : ℝ ↦ ∑ j, c j • (g s • p).1 j) (G c) 0 :=
        (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
          HasDerivAt.const_smul (c j) (hd_j j)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by simp)
      have hzero : (fun s : ℝ ↦ ∑ j, c j • (g s • p).1 j) = fun _ ↦ 0 := by
        ext s
        have hs : ∑ j, c j • (g s • p).1 j = so3Act (g s) (F c) := by
          simp only [F, LinearMap.coe_mk, AddHom.coe_mk, PolygonScheme.smul_apply,
            so3Act_sum, so3Act_smul]
        rw [hs, hc, so3Act_zero]
      rw [hzero] at hd_sum
      exact hd_sum.unique (hasDerivAt_const (0 : ℝ) (0 : E3))
    have hskew_gen : ∀ j k : Fin P.numEdges, ⟪t.1 j, p.1 k⟫_ℝ + ⟪p.1 j, t.1 k⟫_ℝ = 0 := by
      intro j k
      have hinner := (hd_j j).inner ℝ (hd_j k)
      have hconst : (fun s : ℝ ↦ ⟪(g s • p).1 j, (g s • p).1 k⟫_ℝ) =
          fun _ ↦ ⟪p.1 j, p.1 k⟫_ℝ := by
        ext s; simp [PolygonScheme.smul_apply]
      rw [hconst, hp0 j, hp0 k] at hinner
      linarith [hinner.unique (hasDerivAt_const (0 : ℝ) ⟪p.1 j, p.1 k⟫_ℝ)]
    let W : Submodule ℝ E3 := LinearMap.range F
    let L : W →ₗ[ℝ] E3 :=
      (Submodule.liftQ (LinearMap.ker F) G hker).comp F.quotKerEquivRange.symm.toLinearMap
    have hL_apply : ∀ c : Fin P.numEdges → ℝ, L ⟨F c, ⟨c, rfl⟩⟩ = G c := fun c ↦ by
      have hq : F.quotKerEquivRange (Submodule.Quotient.mk c) = ⟨F c, ⟨c, rfl⟩⟩ := rfl
      simp [L, ← hq]
    have hL_skew : ∀ u v : W, ⟪L u, v.1⟫_ℝ + ⟪u.1, L v⟫_ℝ = 0 := by
      rintro ⟨_, ⟨c₁, rfl⟩⟩ ⟨_, ⟨c₂, rfl⟩⟩
      rw [hL_apply c₁, hL_apply c₂]
      simp only [F, G, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      linear_combination (c₁ k * c₂ j) * hskew_gen k j
    obtain ⟨A, hA⟩ := exists_so3LieAlgebra_of_skew_on_subspace W L hL_skew
    refine ⟨A, Subtype.ext (funext fun j ↦ ?_)⟩
    classical
    have hF_single : F (Pi.single j 1) = p.1 j := by simp [F]
    have hG_single : G (Pi.single j 1) = t.1 j := by simp [G]
    have hj := hA ⟨F (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
    rw [hL_apply] at hj
    simpa [hF_single, hG_single] using hj

private noncomputable def cross3OrbitMap (P : SamplePolygon) (p : PolygonScheme P) :
    E3 →ₗ[ℝ] PolygonTangentSpace P p :=
  (so3OrbitTangentMap P p).comp so3LieEquivE3.symm.toLinearMap

private theorem range_cross3OrbitMap (P : SamplePolygon) (p : PolygonScheme P) :
    LinearMap.range (cross3OrbitMap P p) = so3OrbitTangentSpace P p := by
  ext t
  simp only [cross3OrbitMap, LinearMap.mem_range, LinearMap.comp_apply,
    LinearEquiv.coe_coe, so3OrbitTangentSpace]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨so3LieEquivE3.symm a, rfl⟩
  · rintro ⟨A, rfl⟩; exact ⟨so3LieEquivE3 A, by simp⟩

private theorem mem_ker_cross3OrbitMap_iff (P : SamplePolygon) (p : PolygonScheme P) (a : E3) :
    a ∈ LinearMap.ker (cross3OrbitMap P p) ↔ ∀ j : Fin P.numEdges, cross3 a (p.1 j) = 0 := by
  simp only [LinearMap.mem_ker, cross3OrbitMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Subtype.ext_iff, funext_iff, ZeroMemClass.coe_zero, Pi.zero_apply,
    so3OrbitTangentMap_apply, so3LieEquivE3_symm_apply]

/-- At a non-singular point $p \in \mathbb{E}^P/\mathcal{E}$, the $\mathrm{SO}(3)$-orbit tangent
space has dimension $3$. -/
theorem finrank_so3OrbitTangentSpace_of_not_isSingular (P : SamplePolygon) (p : PolygonScheme P)
    (hp : ¬ IsSingularPolygonPoint P p) :
    Module.finrank ℝ (so3OrbitTangentSpace P p) = 3 := by
  have hker : LinearMap.ker (cross3OrbitMap P p) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro a ha
    rw [mem_ker_cross3OrbitMap_iff] at ha
    by_contra ha0
    apply hp
    intro j₁ j₂
    obtain ⟨c₁, hc₁⟩ := exists_smul_eq_of_cross3_eq_zero ha0 (ha j₁)
    obtain ⟨c₂, hc₂⟩ := exists_smul_eq_of_cross3_eq_zero ha0 (ha j₂)
    rw [hc₁, hc₂, cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, smul_zero]
  have hrk := LinearMap.finrank_range_add_finrank_ker (cross3OrbitMap P p)
  rw [range_cross3OrbitMap, hker, finrank_bot, finrank_E3] at hrk
  omega

/-- At a singular point $p \in \mathbb{E}^P/\mathcal{E}$, the $\mathrm{SO}(3)$-orbit tangent
space has dimension $2$. -/
theorem finrank_so3OrbitTangentSpace_of_isSingular (P : SamplePolygon) (p : PolygonScheme P)
    (hp : IsSingularPolygonPoint P p) :
    Module.finrank ℝ (so3OrbitTangentSpace P p) = 2 := by
  let j₀ : Fin P.numEdges := ⟨0, P.numEdges_pos⟩
  have hker : LinearMap.ker (cross3OrbitMap P p) = Submodule.span ℝ {p.1 j₀} := by
    apply le_antisymm
    · intro a ha
      rw [mem_ker_cross3OrbitMap_iff] at ha
      have h0 : cross3 (p.1 j₀) a = 0 := by rw [cross3_anticomm, ha j₀, neg_zero]
      obtain ⟨c, hc⟩ := exists_smul_eq_of_cross3_eq_zero (p.apply_ne_zero j₀) h0
      rw [Submodule.mem_span_singleton]
      exact ⟨c, hc.symm⟩
    · rw [Submodule.span_singleton_le_iff_mem, mem_ker_cross3OrbitMap_iff]
      intro j
      obtain ⟨c, hc⟩ := (isSingularPolygonPoint_iff_exists_smul P p).mp hp j
      rw [hc, cross3_smul_right, cross3_self, smul_zero]
  have hrk := LinearMap.finrank_range_add_finrank_ker (cross3OrbitMap P p)
  rw [range_cross3OrbitMap, hker, finrank_span_singleton (p.apply_ne_zero j₀), finrank_E3] at hrk
  omega

/-- Infinitesimal $\mathrm{SO}(3)^m$ action map
$\mathfrak{so}_3^m \to T_{\mathbf{p}}(\mathbb{E}^{\mathbf{P}}/\mathcal{E})$. -/
noncomputable def multiSO3OrbitTangentMap {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) :
    (Fin m → so3LieAlgebra) →ₗ[ℝ] MultiPolygonTangentSpace P p where
  toFun a :=
    ⟨fun i j ↦ (a i).1 ((p i).1 j),
      fun i ↦ (so3OrbitTangentMap (P i) (p i) (a i)).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem multiSO3OrbitTangentMap_apply {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) (a : Fin m → so3LieAlgebra) (i : Fin m)
    (j : Fin (P i).numEdges) :
    (multiSO3OrbitTangentMap P p a).1 i j = (a i).1 ((p i).1 j) := rfl

/-- The tangent space $T_{\mathbf{p}}(\mathrm{SO}(3)^m \mathbf{p}) \le
T_{\mathbf{p}}(\mathbb{E}^{\mathbf{P}}/\mathcal{E})$ to the $\mathrm{SO}(3)^m$-orbit of
$\mathbf{p}$. -/
noncomputable def multiSO3OrbitTangentSpace {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) :
    Submodule ℝ (MultiPolygonTangentSpace P p) :=
  LinearMap.range (multiSO3OrbitTangentMap P p)

/-- Componentwise characterization of $T_{\mathbf{p}}(\mathrm{SO}(3)^m \mathbf{p})$: a tangent
vector lies in the $\mathrm{SO}(3)^m$-orbit tangent space iff each component lies in
$T_{p_i}(\mathrm{SO}(3) p_i)$. -/
theorem mem_multiSO3OrbitTangentSpace_iff {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) (t : MultiPolygonTangentSpace P p) :
    t ∈ multiSO3OrbitTangentSpace P p ↔
      ∀ i, multiPolygonTangentSpaceEquiv P p t i ∈ so3OrbitTangentSpace (P i) (p i) := by
  constructor
  · rintro ⟨a, rfl⟩ i
    exact ⟨a i, rfl⟩
  · intro h
    choose a ha using h
    refine ⟨a, Subtype.ext (funext fun i ↦ ?_)⟩
    exact congrArg Subtype.val (ha i)

/-- Explicit Lie-algebra parameterization of $T_{\mathbf{p}}(\mathrm{SO}(3)^m \mathbf{p})$. -/
theorem mem_multiSO3OrbitTangentSpace_iff_exists {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) (t : MultiPolygonTangentSpace P p) :
    t ∈ multiSO3OrbitTangentSpace P p ↔
      ∃ a : Fin m → so3LieAlgebra, ∀ i j, t.1 i j = (a i).1 ((p i).1 j) := by
  rw [mem_multiSO3OrbitTangentSpace_iff]
  constructor
  · intro h
    choose a ha using h
    refine ⟨a, fun i j ↦ ?_⟩
    have hij := congrArg (fun s : PolygonTangentSpace (P i) (p i) ↦ s.1 j) (ha i)
    exact hij.symm
  · rintro ⟨a, ha⟩ i
    refine ⟨a i, Subtype.ext (funext fun j ↦ ?_)⟩
    exact (ha i j).symm

/-- Geometric orbit characterization of $T_{\mathbf{p}}(\mathrm{SO}(3)^m \mathbf{p})$: a tangent
vector $t \in T_{\mathbf{p}}(\mathbb{E}^{\mathbf{P}}/\mathcal{E})$ lies in
$T_{\mathbf{p}}(\mathrm{SO}(3)^m \mathbf{p})$ iff $t$ is the velocity at $0$ of a curve
$s \mapsto g(s) \cdot \mathbf{p}$ in the $\mathrm{SO}(3)^m$-orbit starting at $g(0) = 1$. -/
theorem mem_multiSO3OrbitTangentSpace_iff_exists_orbitCurve {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) (t : MultiPolygonTangentSpace P p) :
    t ∈ multiSO3OrbitTangentSpace P p ↔
      ∃ g : ℝ → Fin m → SO3, g 0 = 1 ∧
        HasDerivAt (fun s : ℝ ↦ fun i ↦ ((g s • p) i).1) t.1 0 := by
  rw [mem_multiSO3OrbitTangentSpace_iff]
  simp_rw [mem_so3OrbitTangentSpace_iff_exists_orbitCurve]
  constructor
  · intro h
    choose g hg0 hd using h
    refine ⟨fun s i ↦ g i s, funext hg0, ?_⟩
    exact ((hasFDerivAt_pi.mpr fun i ↦ (hd i).hasFDerivAt).hasDerivAt).congr_deriv
      (by ext i j k; simp [multiPolygonTangentSpaceEquiv])
  · rintro ⟨g, hg0, hd⟩ i
    refine ⟨fun s ↦ g s i, congrFun hg0 i, ?_⟩
    exact (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun k : Fin m ↦ Fin (P k).numEdges → E3) i).hasFDerivAt.comp_hasDerivAt 0 hd

/-- Submodule identification $T_{\mathbf{p}}(\mathrm{SO}(3)^m \mathbf{p}) =
\prod_i T_{p_i}(\mathrm{SO}(3) p_i)$ under `multiPolygonTangentSpaceEquiv`. -/
theorem multiSO3OrbitTangentSpace_eq {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) :
    multiSO3OrbitTangentSpace P p =
      (Submodule.pi Set.univ fun i ↦ so3OrbitTangentSpace (P i) (p i)).comap
        (multiPolygonTangentSpaceEquiv P p).toLinearMap := by
  ext t
  simp [mem_multiSO3OrbitTangentSpace_iff]

end LieAlgebraAndOrbit

/-! ### 4. Symplectic Form $\omega_{\mathbf{p}}$ and Kernel Characterization -/

section SymplecticForm

/-- The canonical skew-symmetric $2$-form $\omega_p$ on $T_p(\mathbb{E}^P/\mathcal{E})$ given by
$\omega_p(t, t') = \sum_j \det(t_j, t'_j, p_j) / \ell_j^2$. -/
noncomputable def polygonSymplecticForm (P : SamplePolygon) (p : PolygonScheme P) :
    PolygonTangentSpace P p →ₗ[ℝ] PolygonTangentSpace P p →ₗ[ℝ] ℝ where
  toFun t :=
    { toFun := fun t' ↦
        ∑ j : Fin P.numEdges, det3 (t.1 j) (t'.1 j) (p.1 j) / (P.len j ^ 2)
      map_add' := fun t₁' t₂' ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, det3_add_mid, add_div, Finset.sum_add_distrib]
      map_smul' := fun c t' ↦ by
        simp only [Submodule.coe_smul, Pi.smul_apply, det3_smul_mid, mul_div_assoc,
          RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum] }
  map_add' t₁ t₂ := by
    ext t'
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Pi.add_apply, det3_add_left,
      add_div, Finset.sum_add_distrib, LinearMap.add_apply]
  map_smul' c t := by
    ext t'
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul, Pi.smul_apply, det3_smul_left,
      mul_div_assoc, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]

/-- Definitional expansion of `polygonSymplecticForm`. -/
theorem polygonSymplecticForm_apply (P : SamplePolygon) (p : PolygonScheme P)
    (t t' : PolygonTangentSpace P p) :
    polygonSymplecticForm P p t t' =
      ∑ j : Fin P.numEdges, det3 (t.1 j) (t'.1 j) (p.1 j) / (P.len j ^ 2) := rfl

/-- Alternating property $\omega_p(t, t) = 0$. -/
theorem polygonSymplecticForm_self (P : SamplePolygon) (p : PolygonScheme P)
    (t : PolygonTangentSpace P p) :
    polygonSymplecticForm P p t t = 0 := by
  rw [polygonSymplecticForm_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [det3_eq_inner_cross3, cross3_self, inner_zero_left, zero_div]

/-- Skew-symmetry $\omega_p(t', t) = -\omega_p(t, t')$. -/
theorem polygonSymplecticForm_skew (P : SamplePolygon) (p : PolygonScheme P)
    (t t' : PolygonTangentSpace P p) :
    polygonSymplecticForm P p t' t = -polygonSymplecticForm P p t t' := by
  rw [polygonSymplecticForm_apply, polygonSymplecticForm_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [det3_swap₁₂, neg_div]

/-- The canonical skew-symmetric $2$-form $\omega_{\mathbf{p}}$ on
$T_{\mathbf{p}}(\mathbb{E}^{\mathbf{P}}/\mathcal{E})$ defined as the sum $\sum_i \omega_{p_i}$. -/
noncomputable def multiPolygonSymplecticForm {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) :
    MultiPolygonTangentSpace P p →ₗ[ℝ] MultiPolygonTangentSpace P p →ₗ[ℝ] ℝ where
  toFun t :=
    { toFun := fun t' ↦
        ∑ i : Fin m, polygonSymplecticForm (P i) (p i)
          (multiPolygonTangentSpaceEquiv P p t i) (multiPolygonTangentSpaceEquiv P p t' i)
      map_add' := fun t₁' t₂' ↦ by
        simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c t' ↦ by
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum] }
  map_add' t₁ t₂ := by
    ext t'
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, Pi.add_apply, LinearMap.add_apply,
      Finset.sum_add_distrib]
  map_smul' c t := by
    ext t'
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, Pi.smul_apply, LinearMap.smul_apply,
      smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]

/-- Definitional expansion of `multiPolygonSymplecticForm`. -/
theorem multiPolygonSymplecticForm_apply {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) (t t' : MultiPolygonTangentSpace P p) :
    multiPolygonSymplecticForm P p t t' =
      ∑ i : Fin m, polygonSymplecticForm (P i) (p i)
        (multiPolygonTangentSpaceEquiv P p t i) (multiPolygonTangentSpaceEquiv P p t' i) := rfl

/-- Alternating property $\omega_{\mathbf{p}}(\mathbf{t}, \mathbf{t}) = 0$. -/
theorem multiPolygonSymplecticForm_self {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) (t : MultiPolygonTangentSpace P p) :
    multiPolygonSymplecticForm P p t t = 0 := by
  rw [multiPolygonSymplecticForm_apply]
  exact Finset.sum_eq_zero fun i _ ↦ polygonSymplecticForm_self (P i) (p i) _

/-- Skew-symmetry $\omega_{\mathbf{p}}(\mathbf{t'}, \mathbf{t}) =
-\omega_{\mathbf{p}}(\mathbf{t}, \mathbf{t'})$. -/
theorem multiPolygonSymplecticForm_skew {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) (t t' : MultiPolygonTangentSpace P p) :
    multiPolygonSymplecticForm P p t' t = -multiPolygonSymplecticForm P p t t' := by
  rw [multiPolygonSymplecticForm_apply, multiPolygonSymplecticForm_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ polygonSymplecticForm_skew (P i) (p i) _ _

private theorem det3_cross3_eq_norm_sq_inner (a u v : E3) (hv : ⟪v, u⟫_ℝ = 0) :
    det3 (cross3 a u) v u = ⟪u, u⟫_ℝ * ⟪a, v⟫_ℝ := by
  have huv : ⟪u, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv
  rw [det3_swap₂₃, det3_eq_inner_cross3, cross3_anticomm (cross3 a u) u, cross3_cross3,
    inner_neg_left, inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real, huv, mul_zero, sub_zero, neg_neg]

private theorem so3OrbitTangentSpace_le_ker_symplectic (P : SamplePolygon) (p : PolygonScheme P) :
    so3OrbitTangentSpace P p ≤ LinearMap.ker (polygonSymplecticForm P p) := by
  intro t ht
  obtain ⟨a, ha⟩ := (mem_so3OrbitTangentSpace_iff_exists_cross3 P p t).mp ht
  rw [LinearMap.mem_ker]
  ext t'
  rw [LinearMap.zero_apply, polygonSymplecticForm_apply]
  have hterm : ∀ j : Fin P.numEdges,
      det3 (t.1 j) (t'.1 j) (p.1 j) / (P.len j ^ 2) = ⟪a, t'.1 j⟫_ℝ := fun j ↦ by
    have hlen : P.len j ^ 2 ≠ 0 := pow_ne_zero 2 (P.len_pos j).ne'
    rw [ha j, det3_cross3_eq_norm_sq_inner a (p.1 j) (t'.1 j) (t'.2.1 j), p.2.1 j,
      mul_div_cancel_left₀ _ hlen]
  simp_rw [hterm, ← inner_sum, t'.2.2, inner_zero_right]

private noncomputable def ambientOrthForm (P : SamplePolygon) (p : PolygonScheme P) :
    OrthEdgeSpace P p →ₗ[ℝ] OrthEdgeSpace P p →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦
        ∑ j : Fin P.numEdges, det3 (u j).1 (v j).1 (p.1 j) / (P.len j ^ 2)
      map_add' := fun v₁ v₂ ↦ by
        simp only [Pi.add_apply, Submodule.coe_add, det3_add_mid, add_div, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, Submodule.coe_smul, det3_smul_mid, mul_div_assoc,
          RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum] }
  map_add' u₁ u₂ := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Submodule.coe_add, det3_add_left,
      add_div, Finset.sum_add_distrib, LinearMap.add_apply]
  map_smul' c u := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Submodule.coe_smul, det3_smul_left,
      mul_div_assoc, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]

private theorem ker_ambientOrthForm_eq_bot (P : SamplePolygon) (p : PolygonScheme P) :
    LinearMap.ker (ambientOrthForm P p) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  funext j
  apply Subtype.ext
  have hmem : cross3 (p.1 j) (u j).1 ∈ (Submodule.span ℝ {p.1 j})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
    exact inner_cross3_left (p.1 j) (u j).1
  let v : OrthEdgeSpace P p := singleOrthVec P p j ⟨cross3 (p.1 j) (u j).1, hmem⟩
  have heval : ambientOrthForm P p u v = 0 := congrArg (fun f ↦ f v) hu
  change ∑ k : Fin P.numEdges, det3 (u k).1 (v k).1 (p.1 k) / (P.len k ^ 2) = 0 at heval
  rw [Finset.sum_eq_single j] at heval
  · have hvj : (v j).1 = cross3 (p.1 j) (u j).1 := by simp [v, singleOrthVec]
    have hlen : P.len j ^ 2 ≠ 0 := pow_ne_zero 2 (P.len_pos j).ne'
    rw [hvj, div_eq_zero_iff] at heval
    have hdet : det3 (u j).1 (cross3 (p.1 j) (u j).1) (p.1 j) = 0 :=
      heval.resolve_right hlen
    rw [det3_cycle, det3_eq_inner_cross3, inner_self_eq_zero] at hdet
    obtain ⟨c, hc⟩ := exists_smul_eq_of_cross3_eq_zero (p.apply_ne_zero j) hdet
    have horth : ⟪(u j).1, p.1 j⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (u j).2
    rw [hc, inner_smul_left, RCLike.conj_to_real, p.2.1 j, mul_eq_zero] at horth
    have hc0 : c = 0 := horth.resolve_right hlen
    rw [hc, hc0, zero_smul]
    rfl
  · intro k _ hkj
    have hvk : (v k).1 = 0 := by simp [v, singleOrthVec, hkj]
    rw [hvk, det3_eq_inner_cross3, cross3_zero_right, inner_zero_left, zero_div]
  · intro h
    exact (h (Finset.mem_univ j)).elim

private theorem finrank_dual_eq (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] :
    Module.finrank ℝ (V →ₗ[ℝ] ℝ) = Module.finrank ℝ V := by
  let b := Module.finBasis ℝ V
  rw [Module.finrank_eq_card_basis b.dualBasis, Fintype.card_fin]

private def dualRestrictMap {V : Type*} [AddCommGroup V] [Module ℝ V] (W : Submodule ℝ V) :
    (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (W →ₗ[ℝ] ℝ) where
  toFun f := f.comp W.subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem dualRestrictMap_surjective {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : Submodule ℝ V) :
    Function.Surjective (dualRestrictMap W) := by
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  let proj : V →ₗ[ℝ] W := W.projectionOnto W' hW'
  intro g
  refine ⟨g.comp proj, ?_⟩
  ext w
  simp [dualRestrictMap, proj, Submodule.projectionOnto_apply_left hW' w]

private theorem finrank_ker_polygonSymplecticForm_le (P : SamplePolygon) (p : PolygonScheme P) :
    Module.finrank ℝ (LinearMap.ker (polygonSymplecticForm P p)) ≤
      Module.finrank ℝ (so3OrbitTangentSpace P p) := by
  let W : Submodule ℝ (OrthEdgeSpace P p) := LinearMap.ker (orthSumMap P p)
  let e : PolygonTangentSpace P p ≃ₗ[ℝ] W := polygonTangentSpaceEquivKer P p
  let Φ : OrthEdgeSpace P p →ₗ[ℝ] (W →ₗ[ℝ] ℝ) :=
    (dualRestrictMap W).comp (ambientOrthForm P p)
  have hΩ_surj : Function.Surjective (ambientOrthForm P p) := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hrk := LinearMap.finrank_range_add_finrank_ker (ambientOrthForm P p)
    rw [ker_ambientOrthForm_eq_bot, finrank_bot, add_zero,
      ← finrank_dual_eq (OrthEdgeSpace P p)] at hrk
    exact hrk
  have hΦ_surj : Function.Surjective Φ := (dualRestrictMap_surjective W).comp hΩ_surj
  have hΦ_range : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hΦ_surj
  have hrkΦ := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hΦ_range, finrank_top, finrank_dual_eq, finrank_orthEdgeSpace] at hrkΦ
  have hker_le : Module.finrank ℝ (LinearMap.ker (polygonSymplecticForm P p)) ≤
      Module.finrank ℝ (LinearMap.ker Φ) := by
    let ι : LinearMap.ker (polygonSymplecticForm P p) →ₗ[ℝ] LinearMap.ker Φ :=
      { toFun := fun t ↦
          ⟨(e t.1).1, by
            rw [LinearMap.mem_ker]
            ext w
            have hwt : polygonSymplecticForm P p t.1 (e.symm w) = 0 :=
              congrArg (fun f ↦ f (e.symm w)) t.2
            exact hwt⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective ι := by
      intro t₁ t₂ h
      have h1 : (e t₁.1).1 = (e t₂.1).1 := congrArg (fun x : LinearMap.ker Φ ↦ x.1) h
      exact Subtype.ext (e.injective (Subtype.ext h1))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hW_dim : Module.finrank ℝ W = Module.finrank ℝ (PolygonTangentSpace P p) := e.finrank_eq.symm
  have h3 : 3 ≤ P.numEdges := P.three_le_numEdges
  by_cases hsing : IsSingularPolygonPoint P p
  · rw [finrank_polygonTangentSpace_of_isSingular P p hsing] at hW_dim
    rw [finrank_so3OrbitTangentSpace_of_isSingular P p hsing]
    omega
  · rw [finrank_polygonTangentSpace_of_not_isSingular P p hsing] at hW_dim
    rw [finrank_so3OrbitTangentSpace_of_not_isSingular P p hsing]
    omega

/-- For a single sample polygon $P$, the kernel of $\omega_p$ on $T_p(\mathbb{E}^P/\mathcal{E})$
coincides with the $\mathrm{SO}(3)$-orbit tangent space $T_p(\mathrm{SO}(3) p)$. -/
theorem ker_polygonSymplecticForm_eq_so3Orbit (P : SamplePolygon) (p : PolygonScheme P) :
    LinearMap.ker (polygonSymplecticForm P p) = so3OrbitTangentSpace P p :=
  (Submodule.eq_of_le_of_finrank_le (so3OrbitTangentSpace_le_ker_symplectic P p)
    (finrank_ker_polygonSymplecticForm_le P p)).symm

/-- The kernel of the symplectic form $\omega_{\mathbf{p}}$ on
$T_{\mathbf{p}}(\mathbb{E}^{\mathbf{P}}/\mathcal{E})$ coincides with the
$\mathrm{SO}(3)^m$-orbit tangent space $T_{\mathbf{p}}(\mathrm{SO}(3)^m \mathbf{p})$. -/
theorem ker_multiPolygonSymplecticForm_eq_so3Orbit {m : ℕ} (P : Fin m → SamplePolygon)
    (p : MultiPolygonScheme P) :
    LinearMap.ker (multiPolygonSymplecticForm P p) = multiSO3OrbitTangentSpace P p := by
  classical
  ext t
  rw [mem_multiSO3OrbitTangentSpace_iff]
  simp_rw [← ker_polygonSymplecticForm_eq_so3Orbit]
  rw [LinearMap.mem_ker]
  constructor
  · intro ht i₀
    rw [LinearMap.mem_ker]
    ext s'
    rw [LinearMap.zero_apply]
    let t' : MultiPolygonTangentSpace P p :=
      (multiPolygonTangentSpaceEquiv P p).symm (fun i ↦ if hi : i = i₀ then hi ▸ s' else 0)
    have heval : multiPolygonSymplecticForm P p t t' = 0 := congrArg (fun f ↦ f t') ht
    rw [multiPolygonSymplecticForm_apply, Finset.sum_eq_single i₀] at heval
    · have ht'i₀ : multiPolygonTangentSpaceEquiv P p t' i₀ = s' := by
        simp [t']
      rwa [ht'i₀] at heval
    · intro i _ hi
      have ht'i : multiPolygonTangentSpaceEquiv P p t' i = 0 := by
        simp [t', hi]
      rw [ht'i, map_zero]
    · intro h
      exact (h (Finset.mem_univ i₀)).elim
  · intro h
    ext t'
    rw [LinearMap.zero_apply, multiPolygonSymplecticForm_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : polygonSymplecticForm (P i) (p i) (multiPolygonTangentSpaceEquiv P p t i) = 0 :=
      LinearMap.mem_ker.mp (h i)
    rw [hi, LinearMap.zero_apply]

end SymplecticForm

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- A collinear folded unit-rhombus scheme with alternating edge vectors
$\pm(1, 0, 0)$. -/
def foldedRhombusScheme : PolygonScheme rhombusSamplePolygon :=
  ⟨fun j ↦ match j with
    | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0, 0]
    | ⟨1, _⟩ => WithLp.toLp 2 ![-1, 0, 0]
    | ⟨2, _⟩ => WithLp.toLp 2 ![1, 0, 0]
    | ⟨3, _⟩ => WithLp.toLp 2 ![-1, 0, 0],
    ⟨fun j ↦ by
      rw [inner_eq_dotProduct]
      fin_cases j <;> simp [dotProduct, Fin.sum_univ_three],
      by
        change ∑ j : Fin 4, _ = 0
        rw [Fin.sum_univ_four]
        ext k
        fin_cases k <;> simp⟩⟩

/-- `foldedRhombusScheme` is a singular point of `PolygonScheme rhombusSamplePolygon`. -/
theorem isSingularPolygonPoint_foldedRhombusScheme :
    IsSingularPolygonPoint rhombusSamplePolygon foldedRhombusScheme := by
  intro j₁ j₂
  ext k
  fin_cases j₁ <;> fin_cases j₂ <;> fin_cases k <;>
    simp [foldedRhombusScheme, cross3_def, crossProduct]

/-- Standard planar unit-square scheme in `PolygonScheme rhombusSamplePolygon` with orthogonal
edge vectors $(1, 0, 0)$, $(0, 1, 0)$, $(-1, 0, 0)$, and $(0, -1, 0)$. -/
def smoothSquareScheme : PolygonScheme rhombusSamplePolygon :=
  ⟨fun j ↦ match j with
    | ⟨0, _⟩ => WithLp.toLp 2 ![1, 0, 0]
    | ⟨1, _⟩ => WithLp.toLp 2 ![0, 1, 0]
    | ⟨2, _⟩ => WithLp.toLp 2 ![-1, 0, 0]
    | ⟨3, _⟩ => WithLp.toLp 2 ![0, -1, 0],
    ⟨fun j ↦ by
      rw [inner_eq_dotProduct]
      fin_cases j <;> simp [dotProduct, Fin.sum_univ_three],
      by
        change ∑ j : Fin 4, _ = 0
        rw [Fin.sum_univ_four]
        ext k
        fin_cases k <;> simp⟩⟩

/-- `smoothSquareScheme` is a smooth (non-singular) point of
`PolygonScheme rhombusSamplePolygon`. -/
theorem not_isSingularPolygonPoint_smoothSquareScheme :
    ¬ IsSingularPolygonPoint rhombusSamplePolygon smoothSquareScheme := by
  intro hsing
  have h01 := congrArg (fun v : E3 ↦ v.ofLp 2) (hsing ⟨0, by decide⟩ ⟨1, by decide⟩)
  simp [smoothSquareScheme, cross3_ofLp, crossProduct] at h01

/-- Concrete two-component multi-polygon scheme pairing `foldedRhombusScheme` (singular) with
`smoothSquareScheme` (smooth). -/
def singularPairPolygonScheme : MultiPolygonScheme (fun _ : Fin 2 ↦ rhombusSamplePolygon) :=
  ![foldedRhombusScheme, smoothSquareScheme]

/-- `singularPairPolygonScheme` is a singular multi-polygon point (`m = 2`, non-degenerate). -/
theorem isSingularMultiPolygonPoint_singularPair :
    IsSingularMultiPolygonPoint (fun _ : Fin 2 ↦ rhombusSamplePolygon)
      singularPairPolygonScheme :=
  ⟨0, isSingularPolygonPoint_foldedRhombusScheme⟩

/-- Tangent-space dimension evaluation on `singularPairPolygonScheme`: one singular component and
one smooth component yield dimension $1 + (5 + 5) = 11$. -/
theorem finrank_multiPolygonTangentSpace_singularPair :
    Module.finrank ℝ
      (MultiPolygonTangentSpace (fun _ : Fin 2 ↦ rhombusSamplePolygon)
        singularPairPolygonScheme) = 11 := by
  classical
  rw [finrank_multiPolygonTangentSpace_singular, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hflt : Finset.univ.filter (fun i : Fin 2 ↦
      IsSingularPolygonPoint rhombusSamplePolygon (singularPairPolygonScheme i)) = {0} := by
    ext i
    rw [Finset.mem_filter_univ, Finset.mem_singleton]
    fin_cases i
    · exact ⟨fun _ ↦ rfl, fun _ ↦ isSingularPolygonPoint_foldedRhombusScheme⟩
    · exact ⟨fun h ↦ (not_isSingularPolygonPoint_smoothSquareScheme h).elim, fun h ↦ nomatch h⟩
  rw [hflt]
  have hsum : (∑ _i : Fin 2, (2 * rhombusSamplePolygon.numEdges - 3)) = 10 := by
    change (∑ _i : Fin 2, (2 * 4 - 3)) = 10
    decide
  rw [hsum]
  decide

end Witnesses

end Papers.arxiv_2408_02517
