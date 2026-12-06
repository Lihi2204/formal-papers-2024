module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Zhang, Shangyou Zhang, "Convergent
   finite elements on arbitrary meshes, the WG method", arXiv:2407.19382,
   https://arxiv.org/abs/2407.19382. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19382.WellPosedness
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Multi-Cell 2D Simplicial WG Realization (`twoTriangleMesh`)

This module constructs a concrete non-degenerate two-triangle Weak Galerkin finite element
realization (`k = 1`, `P_1(T)` / `[P_2(T)]^2`) on `[0, 1] × [0, 1/2]` and derives
`HasLocalWeakGradControl`, Lemma 2.1 (`(2.6)`), and Lemma 2.2 (`(2.5)`) directly from the
affine-simplex bridge (`hasLocalWeakGradControl_of_affine_simplex_mesh`,
`lemma_2_1_grad_bound_of_affine_simplex_mesh`, `lemma_2_2_existsUnique_of_affine_simplex_mesh`).
-/

public section

noncomputable section

open scoped InnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2407_19382

/-! ### 4. Concrete Multi-Cell 2D Simplicial WG Realization (`twoTriangleMesh`) -/

section TwoTriangleMesh

/-- Length of each edge of the 2-triangle mesh on `[0, 1] × [0, 1/2]`. -/
def triFaceLen (e : Fin 5) : ℝ :=
  if e = 0 then 1
  else if e = 1 then 1 / 2
  else if e = 2 then Real.sqrt 5 / 2
  else if e = 3 then 1
  else 1 / 2

theorem triFaceLen_pos (e : Fin 5) : 0 < triFaceLen e := by
  fin_cases e <;> simp [triFaceLen]

/-- Quadratic polynomial space `P_2(e)` on an edge of length `w > 0`, equipped with the exact
Lebesgue $L^2(e)$ inner product
`w * ∫_0^1 (a₀ + a₁ t + a₂ t^2)(b₀ + b₁ t + b₂ t^2) dt`. -/
@[ext]
structure EdgeQuadPoly (w : ℝ) where
  /-- Polynomial coefficients on the parameterized unit edge `[0, 1]`. -/
  coeff : Fin 3 → ℝ

namespace EdgeQuadPoly

instance instZero (w : ℝ) : Zero (EdgeQuadPoly w) := ⟨⟨0⟩⟩
instance instAdd (w : ℝ) : Add (EdgeQuadPoly w) := ⟨fun u v ↦ ⟨u.coeff + v.coeff⟩⟩
instance instNeg (w : ℝ) : Neg (EdgeQuadPoly w) := ⟨fun u ↦ ⟨-u.coeff⟩⟩
instance instSub (w : ℝ) : Sub (EdgeQuadPoly w) := ⟨fun u v ↦ ⟨u.coeff - v.coeff⟩⟩
instance instSMulReal (w : ℝ) : SMul ℝ (EdgeQuadPoly w) := ⟨fun c u ↦ ⟨c • u.coeff⟩⟩

@[simp] theorem coeff_zero (w : ℝ) : (0 : EdgeQuadPoly w).coeff = 0 := by rfl
@[simp] theorem coeff_add {w : ℝ} (u v : EdgeQuadPoly w) :
    (u + v).coeff = u.coeff + v.coeff := by rfl
@[simp] theorem coeff_smul {w : ℝ} (c : ℝ) (u : EdgeQuadPoly w) :
    (c • u).coeff = c • u.coeff := by rfl

instance instAddCommGroup (w : ℝ) : AddCommGroup (EdgeQuadPoly w) where
  add_assoc u v z := EdgeQuadPoly.ext (add_assoc u.coeff v.coeff z.coeff)
  zero_add u := EdgeQuadPoly.ext (zero_add u.coeff)
  add_zero u := EdgeQuadPoly.ext (add_zero u.coeff)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := EdgeQuadPoly.ext (neg_add_cancel u.coeff)
  add_comm u v := EdgeQuadPoly.ext (add_comm u.coeff v.coeff)
  sub_eq_add_neg u v := EdgeQuadPoly.ext (sub_eq_add_neg u.coeff v.coeff)

instance instModule (w : ℝ) : Module ℝ (EdgeQuadPoly w) where
  one_smul u := EdgeQuadPoly.ext (one_smul ℝ u.coeff)
  mul_smul c₁ c₂ u := EdgeQuadPoly.ext (mul_smul c₁ c₂ u.coeff)
  smul_zero c := EdgeQuadPoly.ext (smul_zero c)
  smul_add c u v := EdgeQuadPoly.ext (smul_add c u.coeff v.coeff)
  add_smul c₁ c₂ u := EdgeQuadPoly.ext (add_smul c₁ c₂ u.coeff)
  zero_smul u := EdgeQuadPoly.ext (zero_smul ℝ u.coeff)

/-- Linear equivalence between `EdgeQuadPoly w` and `Fin 3 → ℝ`. -/
def toPiEquiv (w : ℝ) : EdgeQuadPoly w ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun u := u.coeff
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional (w : ℝ) : FiniteDimensional ℝ (EdgeQuadPoly w) :=
  (toPiEquiv w).symm.finiteDimensional

/-- Exact edge $L^2(e)$ inner product formula
`w * ∫_0^1 (a₀ + a₁ t + a₂ t^2)(b₀ + b₁ t + b₂ t^2) dt`. -/
def quadInner (w : ℝ) (u v : EdgeQuadPoly w) : ℝ :=
  w * (u.coeff 0 * v.coeff 0 + (u.coeff 0 * v.coeff 1 + u.coeff 1 * v.coeff 0) / 2 +
    (u.coeff 0 * v.coeff 2 + u.coeff 1 * v.coeff 1 + u.coeff 2 * v.coeff 0) / 3 +
    (u.coeff 1 * v.coeff 2 + u.coeff 2 * v.coeff 1) / 4 + u.coeff 2 * v.coeff 2 / 5)

private lemma quadInner_self_eq {w : ℝ} (u : EdgeQuadPoly w) :
    quadInner w u u =
      w * ((u.coeff 0 + u.coeff 1 / 2 + u.coeff 2 / 3) ^ 2 +
        (u.coeff 1 + u.coeff 2) ^ 2 / 12 + u.coeff 2 ^ 2 / 180) := by
  dsimp only [quadInner]; ring

theorem quadInner_self_nonneg {w : ℝ} (hw : 0 < w) (u : EdgeQuadPoly w) :
    0 ≤ quadInner w u u := by
  rw [quadInner_self_eq]
  exact mul_nonneg hw.le (add_nonneg (add_nonneg (sq_nonneg _) (by positivity)) (by positivity))

theorem quadInner_self_eq_zero {w : ℝ} (hw : 0 < w) (u : EdgeQuadPoly w)
    (hu : quadInner w u u = 0) : u = 0 := by
  rw [quadInner_self_eq, mul_eq_zero] at hu
  rcases hu with hw0 | hsum
  · exact absurd hw0 hw.ne'
  · have ha : 0 ≤ (u.coeff 0 + u.coeff 1 / 2 + u.coeff 2 / 3) ^ 2 := sq_nonneg _
    have hb : 0 ≤ (u.coeff 1 + u.coeff 2) ^ 2 := sq_nonneg _
    have h2 : u.coeff 2 = 0 := by nlinarith
    have h1 : u.coeff 1 = 0 := by nlinarith
    have h0 : u.coeff 0 = 0 := by nlinarith
    ext i; fin_cases i <;> simp [h0, h1, h2]

/-- Pre-Hilbert core on `EdgeQuadPoly w` for `0 < w`. -/
@[instance_reducible]
def core (w : ℝ) (hw : 0 < w) : InnerProductSpace.Core ℝ (EdgeQuadPoly w) where
  inner := quadInner w
  conj_inner_symm u v := by simp only [RCLike.conj_to_real, quadInner]; ring
  re_inner_nonneg u := by simpa only [RCLike.re_to_real] using quadInner_self_nonneg hw u
  definite u hu := quadInner_self_eq_zero hw u hu
  add_left u v z := by
    simp only [quadInner, coeff_add, Pi.add_apply]; ring
  smul_left u v c := by
    simp only [RCLike.conj_to_real, quadInner, coeff_smul, Pi.smul_apply, smul_eq_mul]; ring

end EdgeQuadPoly

instance instNormedAddCommGroupTriFace (e : Fin 5) :
    NormedAddCommGroup (EdgeQuadPoly (triFaceLen e)) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := EdgeQuadPoly.core _ (triFaceLen_pos e))

instance instInnerProductSpaceTriFace (e : Fin 5) :
    InnerProductSpace ℝ (EdgeQuadPoly (triFaceLen e)) :=
  InnerProductSpace.ofCore (EdgeQuadPoly.core _ (triFaceLen_pos e)).toCore

theorem triFace_inner_eq (e : Fin 5) (u v : EdgeQuadPoly (triFaceLen e)) :
    ⟪u, v⟫_ℝ = EdgeQuadPoly.quadInner (triFaceLen e) u v := by rfl

/-- Restricts a bivariate polynomial (of total degree `≤ 2`) to the edge segment
`t ↦ (x₀ + α * t, y₀ + β * t)` for `t ∈ [0, 1]` using 3-point quadratic interpolation at
`t = 0, 1/2, 1`. -/
def restrictToEdge {w : ℝ} (x₀ y₀ α β : ℝ) :
    MvPolynomial (Fin 2) ℝ →ₗ[ℝ] EdgeQuadPoly w where
  toFun p :=
    let v0 := MvPolynomial.eval ![x₀, y₀] p
    let vm := MvPolynomial.eval ![x₀ + α / 2, y₀ + β / 2] p
    let v1 := MvPolynomial.eval ![x₀ + α, y₀ + β] p
    ⟨![v0, 4 * vm - 3 * v0 - v1, 2 * (v0 + v1 - 2 * vm)]⟩
  map_add' p q := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i; fin_cases i <;> simp <;> ring

private lemma restrictToEdge_of_eval_zero {w : ℝ} (x₀ y₀ α β : ℝ)
    {p : MvPolynomial (Fin 2) ℝ}
    (hp : ∀ t : ℝ, MvPolynomial.eval ![x₀ + α * t, y₀ + β * t] p = 0) :
    restrictToEdge (w := w) x₀ y₀ α β p = 0 := by
  have h0 : MvPolynomial.eval ![x₀, y₀] p = 0 := by simpa using hp 0
  have hm : MvPolynomial.eval ![x₀ + α / 2, y₀ + β / 2] p = 0 := by
    simpa [div_eq_mul_inv] using hp (1 / 2)
  have h1 : MvPolynomial.eval ![x₀ + α, y₀ + β] p = 0 := by simpa using hp 1
  ext i; fin_cases i <;> simp [restrictToEdge, h0, hm, h1]

private lemma restrictToEdge_deg2 {w : ℝ} (x₀ y₀ α β : ℝ)
    (p : MvPolynomial (Fin 2) ℝ) (u0 u1 u2 : ℝ)
    (hp : ∀ t : ℝ, MvPolynomial.eval ![x₀ + α * t, y₀ + β * t] p =
      u0 + u1 * t + u2 * t ^ 2) :
    restrictToEdge (w := w) x₀ y₀ α β p = ⟨![u0, u1, u2]⟩ := by
  have h0 : MvPolynomial.eval ![x₀, y₀] p = u0 := by simpa using hp 0
  have hm : MvPolynomial.eval ![x₀ + α / 2, y₀ + β / 2] p = u0 + u1 / 2 + u2 / 4 := by
    have h := hp (1 / 2)
    simpa [div_eq_mul_inv] using h.trans (by ring)
  have h1 : MvPolynomial.eval ![x₀ + α, y₀ + β] p = u0 + u1 + u2 := by
    simpa using hp 1
  ext i; fin_cases i
  · simp [restrictToEdge, h0]
  · simp [restrictToEdge, h0, hm, h1]; ring
  · simp [restrictToEdge, h0, hm, h1]; ring

private lemma eval_smul_mvPoly (x : Fin 2 → ℝ) (c : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.eval x (c • p) = c * MvPolynomial.eval x p := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-- Affine linear equivalence `B_T` for the two-triangle mesh on `[0, 1] × [0, 1/2]`:
`B₀ = diag(1, 1/2)` and `B₁ = diag(-1, -1/2)`. -/
def triB (T : Fin 2) : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := if T = 0 then WithLp.toLp 2 ![v.ofLp 0, v.ofLp 1 / 2]
    else WithLp.toLp 2 ![-v.ofLp 0, -v.ofLp 1 / 2]
  invFun y := if T = 0 then WithLp.toLp 2 ![y.ofLp 0, 2 * y.ofLp 1]
    else WithLp.toLp 2 ![-y.ofLp 0, -2 * y.ofLp 1]
  left_inv v := by
    fin_cases T <;> ext i <;> fin_cases i <;> simp <;> ring
  right_inv y := by
    fin_cases T <;> ext i <;> fin_cases i <;> simp
  map_add' u v := by
    fin_cases T <;> ext i <;> fin_cases i <;> simp <;> ring
  map_smul' c u := by
    fin_cases T <;> ext i <;> fin_cases i <;> simp <;> ring

/-- Affine translation vector `b_T` for the two-triangle mesh
(`b₀ = (0, 0)`, `b₁ = (1, 1/2)`). -/
def trib (T : Fin 2) : Fin 2 → ℝ :=
  if T = 0 then ![0, 0] else ![1, 1 / 2]

/-- Non-degenerate 2-cell conforming triangular mesh on `[0, 1] × [0, 1/2]` split along the
diagonal edge `e₂` connecting `(1, 0)` to `(0, 1/2)`. -/
def twoTriangleMesh : HybridHighOrder.PolytopalMesh (Fin 2) (Fin 5) where
  interiorFaces := {2}
  cellFaces T := if T = 0 then {0, 1, 2} else {2, 3, 4}
  cellDiam _ := Real.sqrt 5 / 2
  faceDiam := triFaceLen
  cellDiam_pos _ := by positivity
  faceDiam_pos := triFaceLen_pos

private lemma triB_norm_cond (T : Fin 2) :
    ‖(bTransposeEquiv (triB T)).symm.toContinuousLinearMap‖ *
      ‖(bTransposeEquiv (triB T)).toContinuousLinearMap‖ ≤ 2 := by
  have hAdj : bTransposeEquiv (triB T) = triB T := by
    apply LinearEquiv.ext; intro y
    apply ext_inner_right ℝ; intro x
    rw [bTransposeEquiv_apply, inner_bTranspose, PiLp.inner_apply, PiLp.inner_apply]
    fin_cases T <;>
      simp [triB, Fin.sum_univ_two] <;> ring
  have hB1 : ‖(triB T).toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg v)]
    refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases T <;> simp [triB, Real.norm_eq_abs, div_pow, sq_abs] <;> nlinarith
  have hB2 : ‖(triB T).symm.toContinuousLinearMap‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg v)), mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    refine Real.sqrt_le_sqrt ?_
    fin_cases T <;> simp [triB, Real.norm_eq_abs, mul_pow, sq_abs] <;> nlinarith
  rw [hAdj]
  simpa using mul_le_mul hB2 hB1 (norm_nonneg _) (by norm_num)

private lemma det_triB (T : Fin 2) :
    |LinearMap.det
        (triB T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| = 1 / 2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis]
  have hm :
      LinearMap.toMatrix b.toBasis b.toBasis
          (triB T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        if T = 0 then !![1, 0; 0, 1 / 2] else !![-1, 0; 0, -1 / 2] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (b.repr (triB T (b j))) i = _
    rw [EuclideanSpace.basisFun_repr]
    fin_cases T <;> fin_cases i <;> fin_cases j <;>
      simp [b, triB, EuclideanSpace.basisFun_apply]
  rw [hm]
  fin_cases T
  · simp [Matrix.det_fin_two]
  · simp [Matrix.det_fin_two]; norm_num

/-- Cell gradient `gradOp : P_1(T) →ₗ[ℝ] [P_2(T)]^2` on `twoTriangleMesh`. -/
def triGradOp (T : Fin 2) :
    (⊤ : Submodule ℝ (PhysicalSimplexPolyScalar (triB T) (trib T) 1)) →ₗ[ℝ]
      PhysicalSimplexPolyVec (triB T) (trib T) 1 :=
  (physSimplexGrad (triB T) (trib T)).comp (Submodule.subtype ⊤)

/-- Cell divergence `divOp : [P_2(T)]^2 →ₗ[ℝ] P_1(T)` on `twoTriangleMesh`. -/
def triDivOp (T : Fin 2) :
    (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (triB T) (trib T) 1)) →ₗ[ℝ]
      PhysicalSimplexPolyScalar (triB T) (trib T) 1 where
  toFun q := ⟨⟨FiniteElement.polyDiv q.1.toPolyVec,
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr <| by
      have hv : q.1.toPolyVec ∈ FiniteElement.localBDMSpace 2 2 :=
        FiniteElement.mem_localBDMSpace_iff.mpr fun i ↦ by
          rw [PhysicalSimplexPolyVec.toPolyVec_apply]
          exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (q.1.coeff i).2
      rw [FiniteElement.polyDiv_apply]
      have hsum : ∑ i : Fin 2, MvPolynomial.pderiv i (q.1.toPolyVec i) ∈
          MvPolynomial.restrictTotalDegree (Fin 2) ℝ (2 - 1) :=
        Submodule.sum_mem _ fun i _ ↦
          FiniteElement.pderiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace hv i i
      exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hsum⟩⟩
  map_add' q r := by
    ext1; apply Subtype.ext; change FiniteElement.polyDiv (q.1 + r.1).toPolyVec = _
    rw [PhysicalSimplexPolyVec.toPolyVec_add, map_add]; rfl
  map_smul' c q := by
    ext1; apply Subtype.ext; change FiniteElement.polyDiv (c • q.1).toPolyVec = _
    rw [PhysicalSimplexPolyVec.toPolyVec_smul, map_smul]; rfl

/-- Scalar edge trace `P_1(T) →ₗ[ℝ] P_2(e)` on `twoTriangleMesh`. -/
def triScalarTrace (T : Fin 2) (e : Fin 5) :
    (⊤ : Submodule ℝ (PhysicalSimplexPolyScalar (triB T) (trib T) 1)) →ₗ[ℝ]
      EdgeQuadPoly (triFaceLen e) where
  toFun p :=
    if T = 0 then
      if e = 0 then restrictToEdge 0 0 1 0 p.1.poly.1
      else if e = 1 then restrictToEdge 0 0 0 (1 / 2) p.1.poly.1
      else if e = 2 then restrictToEdge 1 0 (-1) (1 / 2) p.1.poly.1
      else 0
    else
      if e = 2 then restrictToEdge 1 0 (-1) (1 / 2) p.1.poly.1
      else if e = 3 then restrictToEdge 0 (1 / 2) 1 0 p.1.poly.1
      else if e = 4 then restrictToEdge 1 0 0 (1 / 2) p.1.poly.1
      else 0
  map_add' p₁ p₂ := by
    have hp : (p₁ + p₂).1.poly.1 = p₁.1.poly.1 + p₂.1.poly.1 := by
      rw [Submodule.coe_add, PhysicalSimplexPolyScalar.poly_add, Submodule.coe_add]
    split_ifs <;> simp only [hp, map_add, add_zero]
  map_smul' c p := by
    have hp : (c • p).1.poly.1 = c • p.1.poly.1 := by
      rw [SetLike.val_smul, PhysicalSimplexPolyScalar.poly_smul, SetLike.val_smul]
    split_ifs <;> simp only [hp, map_smul, smul_zero, RingHom.id_apply]

/-- Outward normal vector flux trace `[P_2(T)]^2 →ₗ[ℝ] P_2(e)` on `twoTriangleMesh`. -/
def triNormalTrace (T : Fin 2) (e : Fin 5) :
    (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (triB T) (trib T) 1)) →ₗ[ℝ]
      EdgeQuadPoly (triFaceLen e) where
  toFun q :=
    if T = 0 then
      if e = 0 then restrictToEdge 0 0 1 0 (-q.1.toPolyVec 1)
      else if e = 1 then restrictToEdge 0 0 0 (1 / 2) (-q.1.toPolyVec 0)
      else if e = 2 then restrictToEdge 1 0 (-1) (1 / 2)
        ((1 / Real.sqrt 5) • q.1.toPolyVec 0 + (2 / Real.sqrt 5) • q.1.toPolyVec 1)
      else 0
    else
      if e = 2 then restrictToEdge 1 0 (-1) (1 / 2)
        ((-1 / Real.sqrt 5) • q.1.toPolyVec 0 + (-2 / Real.sqrt 5) • q.1.toPolyVec 1)
      else if e = 3 then restrictToEdge 0 (1 / 2) 1 0 (q.1.toPolyVec 1)
      else if e = 4 then restrictToEdge 1 0 0 (1 / 2) (q.1.toPolyVec 0)
      else 0
  map_add' q₁ q₂ := by
    have h0 : (q₁ + q₂).1.toPolyVec 0 = q₁.1.toPolyVec 0 + q₂.1.toPolyVec 0 := by
      rw [Submodule.coe_add, PhysicalSimplexPolyVec.toPolyVec_add, Pi.add_apply]
    have h1 : (q₁ + q₂).1.toPolyVec 1 = q₁.1.toPolyVec 1 + q₂.1.toPolyVec 1 := by
      rw [Submodule.coe_add, PhysicalSimplexPolyVec.toPolyVec_add, Pi.add_apply]
    split_ifs
    · simp only [h1, neg_add, map_add]
    · simp only [h0, neg_add, map_add]
    · simp only [h0, h1, smul_add, map_add, add_add_add_comm]
    · exact (add_zero 0).symm
    · simp only [h0, h1, smul_add, map_add, add_add_add_comm]
    · simp only [h1, map_add]
    · simp only [h0, map_add]
    · exact (add_zero 0).symm
  map_smul' c q := by
    have h0 : (c • q).1.toPolyVec 0 = c • q.1.toPolyVec 0 := by
      rw [SetLike.val_smul, PhysicalSimplexPolyVec.toPolyVec_smul, Pi.smul_apply]
    have h1 : (c • q).1.toPolyVec 1 = c • q.1.toPolyVec 1 := by
      rw [SetLike.val_smul, PhysicalSimplexPolyVec.toPolyVec_smul, Pi.smul_apply]
    split_ifs
    · rw [h1, ← smul_neg, map_smul]; rfl
    · rw [h0, ← smul_neg, map_smul]; rfl
    · rw [h0, h1, smul_comm (1 / Real.sqrt 5) c, smul_comm (2 / Real.sqrt 5) c,
        ← smul_add, map_smul]; rfl
    · exact (smul_zero c).symm
    · rw [h0, h1, smul_comm (-1 / Real.sqrt 5) c, smul_comm (-2 / Real.sqrt 5) c,
        ← smul_add, map_smul]; rfl
    · rw [h1, map_smul]; rfl
    · rw [h0, map_smul]; rfl
    · exact (smul_zero c).symm

private lemma mvPoly_two_deg_le_one_decomp (p : MvPolynomial (Fin 2) ℝ)
    (hp : p.totalDegree ≤ 1) :
    ∃ a b c : ℝ,
      p = MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
          MvPolynomial.C c * MvPolynomial.X 1 := by
  let m10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let m01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  refine ⟨p.coeff 0, p.coeff m10, p.coeff m01, ?_⟩
  have hX : ∀ i : Fin 2,
      MvPolynomial.X i = MvPolynomial.monomial (Finsupp.single i 1) (1 : ℝ) := fun _ ↦ rfl
  have hRHS :
      MvPolynomial.C (p.coeff 0) + MvPolynomial.C (p.coeff m10) * MvPolynomial.X 0 +
          MvPolynomial.C (p.coeff m01) * MvPolynomial.X 1 =
        MvPolynomial.monomial 0 (p.coeff 0) + MvPolynomial.monomial m10 (p.coeff m10) +
          MvPolynomial.monomial m01 (p.coeff m01) := by
    simp only [m10, m01, MvPolynomial.C_apply, hX, MvPolynomial.monomial_mul_monomial,
      zero_add, mul_one]
  have hsub : p.support ⊆ {0, m10, m01} := by
    intro s hs
    have hle : s.sum (fun _ k ↦ k) ≤ 1 :=
      (Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ k ↦ k) hs).trans hp
    have hsum : s 0 + s 1 ≤ 1 := by simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hle
    have hs01 : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
      ext i; fin_cases i <;> simp
    have hcas : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨
        (s 0 = 0 ∧ s 1 = 1) := by omega
    rcases hcas with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals rw [hs01, h0, h1]; simp [m10, m01]
  rw [hRHS]
  conv_lhs =>
    rw [p.as_sum, Finset.sum_subset hsub (fun m _ hm ↦ by
      simp [MvPolynomial.notMem_support_iff.mp hm])]
  repeat rw [Finset.sum_insert (by simp [Finsupp.ext_iff, Fin.forall_fin_two, m10, m01])]
  rw [Finset.sum_singleton]; ring

private lemma mvPoly_two_deg_le_two_decomp' (q : MvPolynomial (Fin 2) ℝ)
    (hq : q.totalDegree ≤ 2) :
    ∃ a b c d e f : ℝ,
      q = MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
          MvPolynomial.C c * MvPolynomial.X 1 + MvPolynomial.C d * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C e * (MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.C f * MvPolynomial.X 1 ^ 2 := by
  let m10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let m01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  let m20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
  let m11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let m02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
  refine ⟨q.coeff 0, q.coeff m10, q.coeff m01, q.coeff m20, q.coeff m11, q.coeff m02, ?_⟩
  have hX : ∀ i : Fin 2,
      MvPolynomial.X i = MvPolynomial.monomial (Finsupp.single i 1) (1 : ℝ) := fun _ ↦ rfl
  have hRHS :
      MvPolynomial.C (q.coeff 0) + MvPolynomial.C (q.coeff m10) * MvPolynomial.X 0 +
        MvPolynomial.C (q.coeff m01) * MvPolynomial.X 1 +
        MvPolynomial.C (q.coeff m20) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (q.coeff m11) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.C (q.coeff m02) * MvPolynomial.X 1 ^ 2 =
      MvPolynomial.monomial 0 (q.coeff 0) + MvPolynomial.monomial m10 (q.coeff m10) +
        MvPolynomial.monomial m01 (q.coeff m01) + MvPolynomial.monomial m20 (q.coeff m20) +
        MvPolynomial.monomial m11 (q.coeff m11) + MvPolynomial.monomial m02 (q.coeff m02) := by
    simp only [m10, m01, m20, m11, m02, pow_two, MvPolynomial.C_apply, hX,
      MvPolynomial.monomial_mul_monomial, zero_add, mul_one, ← Finsupp.single_add]
  have hsub : q.support ⊆ {0, m10, m01, m20, m11, m02} := by
    intro s hs
    have hle : s.sum (fun _ k ↦ k) ≤ 2 :=
      (Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ k ↦ k) hs).trans hq
    have hsum : s 0 + s 1 ≤ 2 := by simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hle
    have hs01 : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
      ext i; fin_cases i <;> simp
    have hcas : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1) ∨
        (s 0 = 2 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 1) ∨ (s 0 = 0 ∧ s 1 = 2) := by omega
    rcases hcas with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ |
        ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    all_goals rw [hs01, h0, h1]; simp [m10, m01, m20, m11, m02]
  rw [hRHS]
  conv_lhs =>
    rw [q.as_sum, Finset.sum_subset hsub (fun m _ hm ↦ by
      simp [MvPolynomial.notMem_support_iff.mp hm])]
  repeat rw [Finset.sum_insert (by
    simp [Finsupp.ext_iff, Fin.forall_fin_two, m10, m01, m20, m11, m02])]
  rw [Finset.sum_singleton]; ring

private lemma triGradOp_toPolyVec (T : Fin 2)
    (p : (⊤ : Submodule ℝ (PhysicalSimplexPolyScalar (triB T) (trib T) 1))) (i : Fin 2) :
    (triGradOp T p).toPolyVec i = MvPolynomial.pderiv i p.1.poly.1 :=
  (physSimplexGrad_toPolyVec (triB T) (trib T) p.1 i).trans (polyGrad_apply p.1.poly.1 i)

private lemma triDivOp_poly (T : Fin 2)
    (q : (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (triB T) (trib T) 1))) :
    (triDivOp T q).poly.1 = FiniteElement.polyDiv q.1.toPolyVec := by rfl

private lemma affineSimplexMap_tri0 (x : Fin 2 → ℝ) :
    affineSimplexMap (triB 0) (trib 0) x = ![x 0, x 1 / 2] := by
  ext i; fin_cases i <;> simp [affineSimplexMap_apply, triB, trib]

private lemma affineSimplexMap_tri1 (x : Fin 2 → ℝ) :
    affineSimplexMap (triB 1) (trib 1) x = ![1 - x 0, 1 / 2 - x 1 / 2] := by
  ext i; fin_cases i
  · simp [affineSimplexMap_apply, triB, trib, sub_eq_add_neg, add_comm]
  · simp [affineSimplexMap_apply, triB, trib, sub_eq_add_neg, add_comm]; ring

private lemma twoTriangleMesh_ibp (T : Fin 2)
    (p : (⊤ : Submodule ℝ (PhysicalSimplexPolyScalar (triB T) (trib T) 1)))
    (q : (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (triB T) (trib T) 1))) :
    ⟪triGradOp T p, (q : PhysicalSimplexPolyVec (triB T) (trib T) 1)⟫_ℝ +
        ⟪(p.1 : PhysicalSimplexPolyScalar (triB T) (trib T) 1), triDivOp T q⟫_ℝ =
      ∑ e ∈ twoTriangleMesh.cellFaces T,
        ⟪triScalarTrace T e p, triNormalTrace T e q⟫_ℝ := by
  obtain ⟨a0, a1, a2, hp⟩ := mvPoly_two_deg_le_one_decomp p.1.poly.1
    ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp p.1.poly.2)
  obtain ⟨b0, b1, b2, b3, b4, b5, hq0⟩ := mvPoly_two_deg_le_two_decomp' (q.1.toPolyVec 0)
    (by
      rw [PhysicalSimplexPolyVec.toPolyVec_apply]
      exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (q.1.coeff 0).2)
  obtain ⟨c0, c1, c2, c3, c4, c5, hq1⟩ := mvPoly_two_deg_le_two_decomp' (q.1.toPolyVec 1)
    (by
      rw [PhysicalSimplexPolyVec.toPolyVec_apply]
      exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (q.1.coeff 1).2)
  have hp0 : MvPolynomial.pderiv 0 p.1.poly.1 = MvPolynomial.C a1 := by rw [hp]; simp
  have hp1 : MvPolynomial.pderiv 1 p.1.poly.1 = MvPolynomial.C a2 := by rw [hp]; simp
  have hdiv : FiniteElement.polyDiv q.1.toPolyVec =
      MvPolynomial.C (b1 + c2) + MvPolynomial.C (2 * b3 + c4) * MvPolynomial.X 0 +
        MvPolynomial.C (b4 + 2 * c5) * MvPolynomial.X 1 := by
    rw [FiniteElement.polyDiv_apply, Fin.sum_univ_two, hq0, hq1]
    simp only [map_add, MvPolynomial.pderiv_C, zero_add, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero,
      MvPolynomial.pderiv_pow]
    simp only [map_mul, map_ofNat]
    ring
  rw [PhysicalSimplexPolyVec.inner_eq, PhysicalSimplexPolyScalar.inner_eq,
    physicalVecInner_eq_det_mul, physicalScalarInner_eq_det_mul, det_triB,
    refSimplexVecInner_def]
  rcases (match T with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl : T = 0 ∨ T = 1) with
    rfl | rfl
  · have hLHS1 :
        ∫ x in unitRefSimplex 2,
            ∑ i : Fin 2,
              MvPolynomial.eval x (affinePullbackMvPoly (triB 0) (trib 0)
                ((triGradOp 0 p).toPolyVec i)) *
              MvPolynomial.eval x (affinePullbackMvPoly (triB 0) (trib 0)
                (q.1.toPolyVec i)) =
          a1 * b0 / 2 + a1 * b1 / 6 + a1 * b2 / 12 + a1 * b3 / 12 + a1 * b4 / 48 +
            a1 * b5 / 48 + a2 * c0 / 2 + a2 * c1 / 6 + a2 * c2 / 12 + a2 * c3 / 12 +
            a2 * c4 / 48 + a2 * c5 / 48 := by
      have heq : (fun x : Fin 2 → ℝ ↦
            ∑ i : Fin 2,
              MvPolynomial.eval x (affinePullbackMvPoly (triB 0) (trib 0)
                ((triGradOp 0 p).toPolyVec i)) *
              MvPolynomial.eval x (affinePullbackMvPoly (triB 0) (trib 0)
                (q.1.toPolyVec i))) =
          fun x : Fin 2 → ℝ ↦
            (a1 * b0 + a2 * c0) + (a1 * b1 + a2 * c1) * x 0 +
              ((a1 * b2 + a2 * c2) / 2) * x 1 + (a1 * b3 + a2 * c3) * x 0 ^ 2 +
              ((a1 * b4 + a2 * c4) / 2) * x 0 * x 1 +
              ((a1 * b5 + a2 * c5) / 4) * x 1 ^ 2 + 0 * x 0 ^ 3 + 0 * x 0 ^ 2 * x 1 +
              0 * x 0 * x 1 ^ 2 + 0 * x 1 ^ 3 := by
        ext x
        simp only [Fin.sum_univ_two, eval_affinePullbackMvPoly, triGradOp_toPolyVec,
          hp0, hp1, hq0, hq1, affineSimplexMap_tri0]
        simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [heq, integral_unitRefSimplex_two_poly3]; ring
    have hLHS2 :
        ∫ x in unitRefSimplex 2,
            MvPolynomial.eval x (affinePullbackMvPoly (triB 0) (trib 0) p.1.poly.1) *
              MvPolynomial.eval x (affinePullbackMvPoly (triB 0) (trib 0)
                ((triDivOp 0 q).poly.1)) =
          a0 * (b1 + c2) / 2 + (a0 * (2 * b3 + c4) + a1 * (b1 + c2)) / 6 +
            (a0 * (b4 + 2 * c5) + a2 * (b1 + c2)) / 12 + a1 * (2 * b3 + c4) / 12 +
            (a1 * (b4 + 2 * c5) + a2 * (2 * b3 + c4)) / 48 + a2 * (b4 + 2 * c5) / 48 := by
      have heq : (fun x : Fin 2 → ℝ ↦
            MvPolynomial.eval x (affinePullbackMvPoly (triB 0) (trib 0) p.1.poly.1) *
              MvPolynomial.eval x (affinePullbackMvPoly (triB 0) (trib 0)
                ((triDivOp 0 q).poly.1))) =
          fun x : Fin 2 → ℝ ↦
            a0 * (b1 + c2) + (a0 * (2 * b3 + c4) + a1 * (b1 + c2)) * x 0 +
              ((a0 * (b4 + 2 * c5) + a2 * (b1 + c2)) / 2) * x 1 +
              (a1 * (2 * b3 + c4)) * x 0 ^ 2 +
              ((a1 * (b4 + 2 * c5) + a2 * (2 * b3 + c4)) / 2) * x 0 * x 1 +
              (a2 * (b4 + 2 * c5) / 4) * x 1 ^ 2 + 0 * x 0 ^ 3 + 0 * x 0 ^ 2 * x 1 +
              0 * x 0 * x 1 ^ 2 + 0 * x 1 ^ 3 := by
        ext x
        simp only [eval_affinePullbackMvPoly, triDivOp_poly, hp, hdiv, affineSimplexMap_tri0]
        simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [heq, integral_unitRefSimplex_two_poly3]; ring
    rw [hLHS1, hLHS2]
    have hs0 : triScalarTrace 0 0 p = ⟨![a0, a1, 0]⟩ :=
      restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        rw [hp]; simp [mul_comm]
    have hs1 : triScalarTrace 0 1 p = ⟨![a0, a2 / 2, 0]⟩ :=
      restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        rw [hp]; simp; ring
    have hs2 : triScalarTrace 0 2 p = ⟨![a0 + a1, -a1 + a2 / 2, 0]⟩ :=
      restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        rw [hp]; simp; ring
    have hn0 : triNormalTrace 0 0 q = ⟨![-c0, -c1, -c3]⟩ :=
      restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        change MvPolynomial.eval ![0 + 1 * t, 0 + 0 * t] (-q.1.toPolyVec 1) = _
        rw [map_neg, hq1]; simp; ring
    have hn1 : triNormalTrace 0 1 q = ⟨![-b0, -b2 / 2, -b5 / 4]⟩ :=
      restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        change MvPolynomial.eval ![0 + 0 * t, 0 + 1 / 2 * t] (-q.1.toPolyVec 0) = _
        rw [map_neg, hq0]; simp; ring
    have hn2 : triNormalTrace 0 2 q =
        ⟨![(b0 + b1 + b3 + 2 * (c0 + c1 + c3)) / Real.sqrt 5,
          (-b1 + b2 / 2 - 2 * b3 + b4 / 2 + 2 * (-c1 + c2 / 2 - 2 * c3 + c4 / 2)) / Real.sqrt 5,
          (b3 - b4 / 2 + b5 / 4 + 2 * (c3 - c4 / 2 + c5 / 4)) / Real.sqrt 5]⟩ :=
      restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        change MvPolynomial.eval ![1 + (-1) * t, 0 + 1 / 2 * t]
          ((1 / Real.sqrt 5) • q.1.toPolyVec 0 + (2 / Real.sqrt 5) • q.1.toPolyVec 1) = _
        rw [map_add, eval_smul_mvPoly, eval_smul_mvPoly, hq0, hq1]
        simp; ring
    have hRHS :
        ∑ e ∈ twoTriangleMesh.cellFaces 0,
            ⟪triScalarTrace 0 e p, triNormalTrace 0 e q⟫_ℝ =
          ⟪triScalarTrace 0 0 p, triNormalTrace 0 0 q⟫_ℝ +
            ⟪triScalarTrace 0 1 p, triNormalTrace 0 1 q⟫_ℝ +
            ⟪triScalarTrace 0 2 p, triNormalTrace 0 2 q⟫_ℝ := by
      simp [twoTriangleMesh, Finset.sum_insert, add_assoc]
    have hqi : ∀ w x0 x1 x2 y0 y1 y2 : ℝ,
        EdgeQuadPoly.quadInner w ⟨![x0, x1, x2]⟩ ⟨![y0, y1, y2]⟩ =
          w * (x0 * y0 + (x0 * y1 + x1 * y0) / 2 +
            (x0 * y2 + x1 * y1 + x2 * y0) / 3 +
            (x1 * y2 + x2 * y1) / 4 + x2 * y2 / 5) := fun _ _ _ _ _ _ _ ↦ rfl
    have hl0 : triFaceLen 0 = 1 := by simp [triFaceLen]
    have hl1 : triFaceLen 1 = 1 / 2 := by simp [triFaceLen]
    have hl2 : triFaceLen 2 = Real.sqrt 5 / 2 := by simp [triFaceLen]
    rw [hRHS, hs0, hs1, hs2, hn0, hn1, hn2, triFace_inner_eq, triFace_inner_eq,
      triFace_inner_eq, hqi, hqi, hqi, hl0, hl1, hl2]
    have hsqrt : Real.sqrt 5 ≠ 0 := by positivity
    field_simp [hsqrt]
    ring
  · have hLHS1 :
        ∫ x in unitRefSimplex 2,
            ∑ i : Fin 2,
              MvPolynomial.eval x (affinePullbackMvPoly (triB 1) (trib 1)
                ((triGradOp 1 p).toPolyVec i)) *
              MvPolynomial.eval x (affinePullbackMvPoly (triB 1) (trib 1)
                (q.1.toPolyVec i)) =
          (a1 * (b0 + b1 + b2 / 2 + b3 + b4 / 2 + b5 / 4) +
              a2 * (c0 + c1 + c2 / 2 + c3 + c4 / 2 + c5 / 4)) / 2 +
            (-(a1 * (b1 + 2 * b3 + b4 / 2) + a2 * (c1 + 2 * c3 + c4 / 2))) / 6 +
            (-(a1 * (b2 + b4 + b5) + a2 * (c2 + c4 + c5)) / 2) / 6 +
            (a1 * b3 + a2 * c3) / 12 +
            ((a1 * b4 + a2 * c4) / 2) / 24 +
            ((a1 * b5 + a2 * c5) / 4) / 12 := by
      have heq : (fun x : Fin 2 → ℝ ↦
            ∑ i : Fin 2,
              MvPolynomial.eval x (affinePullbackMvPoly (triB 1) (trib 1)
                ((triGradOp 1 p).toPolyVec i)) *
              MvPolynomial.eval x (affinePullbackMvPoly (triB 1) (trib 1)
                (q.1.toPolyVec i))) =
          fun x : Fin 2 → ℝ ↦
            (a1 * (b0 + b1 + b2 / 2 + b3 + b4 / 2 + b5 / 4) +
              a2 * (c0 + c1 + c2 / 2 + c3 + c4 / 2 + c5 / 4)) +
              (-(a1 * (b1 + 2 * b3 + b4 / 2) + a2 * (c1 + 2 * c3 + c4 / 2))) * x 0 +
              (-(a1 * (b2 + b4 + b5) + a2 * (c2 + c4 + c5)) / 2) * x 1 +
              (a1 * b3 + a2 * c3) * x 0 ^ 2 +
              ((a1 * b4 + a2 * c4) / 2) * x 0 * x 1 +
              ((a1 * b5 + a2 * c5) / 4) * x 1 ^ 2 + 0 * x 0 ^ 3 + 0 * x 0 ^ 2 * x 1 +
              0 * x 0 * x 1 ^ 2 + 0 * x 1 ^ 3 := by
        ext x
        simp only [Fin.sum_univ_two, eval_affinePullbackMvPoly, triGradOp_toPolyVec,
          hp0, hp1, hq0, hq1, affineSimplexMap_tri1]
        simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [heq, integral_unitRefSimplex_two_poly3]; ring
    have hLHS2 :
        ∫ x in unitRefSimplex 2,
            MvPolynomial.eval x (affinePullbackMvPoly (triB 1) (trib 1) p.1.poly.1) *
              MvPolynomial.eval x (affinePullbackMvPoly (triB 1) (trib 1)
                ((triDivOp 1 q).poly.1)) =
          ((a0 + a1 + a2 / 2) * (b1 + c2 + (2 * b3 + c4) + (b4 + 2 * c5) / 2)) / 2 +
            (-((a0 + a1 + a2 / 2) * (2 * b3 + c4) +
              a1 * (b1 + c2 + (2 * b3 + c4) + (b4 + 2 * c5) / 2))) / 6 +
            (-(((a0 + a1 + a2 / 2) * (b4 + 2 * c5) +
              a2 * (b1 + c2 + (2 * b3 + c4) + (b4 + 2 * c5) / 2)) / 2)) / 6 +
            (a1 * (2 * b3 + c4)) / 12 +
            ((a1 * (b4 + 2 * c5) + a2 * (2 * b3 + c4)) / 2) / 24 +
            ((a2 * (b4 + 2 * c5)) / 4) / 12 := by
      have heq : (fun x : Fin 2 → ℝ ↦
            MvPolynomial.eval x (affinePullbackMvPoly (triB 1) (trib 1) p.1.poly.1) *
              MvPolynomial.eval x (affinePullbackMvPoly (triB 1) (trib 1)
                ((triDivOp 1 q).poly.1))) =
          fun x : Fin 2 → ℝ ↦
            ((a0 + a1 + a2 / 2) * (b1 + c2 + (2 * b3 + c4) + (b4 + 2 * c5) / 2)) +
              (-((a0 + a1 + a2 / 2) * (2 * b3 + c4) +
                a1 * (b1 + c2 + (2 * b3 + c4) + (b4 + 2 * c5) / 2))) * x 0 +
              (-(((a0 + a1 + a2 / 2) * (b4 + 2 * c5) +
                a2 * (b1 + c2 + (2 * b3 + c4) + (b4 + 2 * c5) / 2)) / 2)) * x 1 +
              (a1 * (2 * b3 + c4)) * x 0 ^ 2 +
              ((a1 * (b4 + 2 * c5) + a2 * (2 * b3 + c4)) / 2) * x 0 * x 1 +
              ((a2 * (b4 + 2 * c5)) / 4) * x 1 ^ 2 + 0 * x 0 ^ 3 + 0 * x 0 ^ 2 * x 1 +
              0 * x 0 * x 1 ^ 2 + 0 * x 1 ^ 3 := by
        ext x
        simp only [eval_affinePullbackMvPoly, triDivOp_poly, hp, hdiv, affineSimplexMap_tri1]
        simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [heq, integral_unitRefSimplex_two_poly3]; ring
    rw [hLHS1, hLHS2]
    have hs2 : triScalarTrace 1 2 p = ⟨![a0 + a1, -a1 + a2 / 2, 0]⟩ :=
      restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        rw [hp]; simp; ring
    have hs3 : triScalarTrace 1 3 p = ⟨![a0 + a2 / 2, a1, 0]⟩ :=
      restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        rw [hp]; simp; ring
    have hs4 : triScalarTrace 1 4 p = ⟨![a0 + a1, a2 / 2, 0]⟩ :=
      restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        rw [hp]; simp; ring
    have hn2 : triNormalTrace 1 2 q =
        ⟨![-(b0 + b1 + b3 + 2 * (c0 + c1 + c3)) / Real.sqrt 5,
          -(-b1 + b2 / 2 - 2 * b3 + b4 / 2 +
            2 * (-c1 + c2 / 2 - 2 * c3 + c4 / 2)) / Real.sqrt 5,
          -(b3 - b4 / 2 + b5 / 4 + 2 * (c3 - c4 / 2 + c5 / 4)) / Real.sqrt 5]⟩ :=
      restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        change MvPolynomial.eval ![1 + (-1) * t, 0 + 1 / 2 * t]
          ((-1 / Real.sqrt 5) • q.1.toPolyVec 0 + (-2 / Real.sqrt 5) • q.1.toPolyVec 1) = _
        rw [map_add, eval_smul_mvPoly, eval_smul_mvPoly, hq0, hq1]
        simp; ring
    have hn3 : triNormalTrace 1 3 q =
        ⟨![c0 + c2 / 2 + c5 / 4, c1 + c4 / 2, c3]⟩ :=
      restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        change MvPolynomial.eval ![0 + 1 * t, 1 / 2 + 0 * t] (q.1.toPolyVec 1) = _
        rw [hq1]; simp; ring
    have hn4 : triNormalTrace 1 4 q =
        ⟨![b0 + b1 + b3, b2 / 2 + b4 / 2, b5 / 4]⟩ :=
      restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        change MvPolynomial.eval ![1 + 0 * t, 0 + 1 / 2 * t] (q.1.toPolyVec 0) = _
        rw [hq0]; simp; ring
    have hRHS :
        ∑ e ∈ twoTriangleMesh.cellFaces 1,
            ⟪triScalarTrace 1 e p, triNormalTrace 1 e q⟫_ℝ =
          ⟪triScalarTrace 1 2 p, triNormalTrace 1 2 q⟫_ℝ +
            ⟪triScalarTrace 1 3 p, triNormalTrace 1 3 q⟫_ℝ +
            ⟪triScalarTrace 1 4 p, triNormalTrace 1 4 q⟫_ℝ := by
      simp [twoTriangleMesh, Finset.sum_insert, add_assoc]
    have hqi : ∀ w x0 x1 x2 y0 y1 y2 : ℝ,
        EdgeQuadPoly.quadInner w ⟨![x0, x1, x2]⟩ ⟨![y0, y1, y2]⟩ =
          w * (x0 * y0 + (x0 * y1 + x1 * y0) / 2 +
            (x0 * y2 + x1 * y1 + x2 * y0) / 3 +
            (x1 * y2 + x2 * y1) / 4 + x2 * y2 / 5) := fun _ _ _ _ _ _ _ ↦ rfl
    have hl2 : triFaceLen 2 = Real.sqrt 5 / 2 := by simp [triFaceLen]
    have hl3 : triFaceLen 3 = 1 := by simp [triFaceLen]
    have hl4 : triFaceLen 4 = 1 / 2 := by simp [triFaceLen]
    rw [hRHS, hs2, hs3, hs4, hn2, hn3, hn4, triFace_inner_eq, triFace_inner_eq,
      triFace_inner_eq, hqi, hqi, hqi, hl2, hl3, hl4]
    have hsqrt : Real.sqrt 5 ≠ 0 := by positivity
    field_simp [hsqrt]
    ring

private lemma twoTriangleMesh_normalTrace_pushforward_vanishing (T : Fin 2)
    (q_hat : RefSimplexPolyVec 2 1) (hq : q_hat ∈ refFaceNormalVanishingSubspace 2 1)
    (e : Fin 5) (he : e ∈ twoTriangleMesh.cellFaces T) :
    triNormalTrace T e
      ⟨pushforwardVec (triB T) (trib T) 1 (refPolyVecLinearEquiv (triB T) q_hat), trivial⟩ =
      0 := by
  have hcomp : ∀ (x : Fin 2 → ℝ) (i : Fin 2),
      MvPolynomial.eval (affineSimplexMap (triB T) (trib T) x)
          ((pushforwardVec (triB T) (trib T) 1
            (refPolyVecLinearEquiv (triB T) q_hat)).toPolyVec i) =
        (triB T (WithLp.toLp 2 fun j ↦ MvPolynomial.eval x (q_hat.toPolyVec j))).ofLp i := by
    intro x i
    rw [← eval_affinePullbackMvPoly, ← pullbackVec_toPolyVec_apply,
      LinearEquiv.apply_symm_apply, coe_refPolyVecLinearEquiv, eval_refPolyVecLinearMap]
    rfl
  have hq' := mem_refFaceNormalVanishingSubspace_iff.mp hq
  have hT : T = 0 ∨ T = 1 :=
    match T with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  have he5 : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 :=
    match e with
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
    | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rcases hT with rfl | rfl
  · have hF : ∀ t₀ t₁ : ℝ,
        affineSimplexMap (triB 0) (trib 0) ![t₀, t₁] = ![t₀, t₁ / 2] :=
      fun t₀ t₁ ↦ by
        ext i; fin_cases i <;> simp [affineSimplexMap_apply, triB, trib]
    have h0 : ∀ t : ℝ, MvPolynomial.eval ![t, 0]
        ((pushforwardVec (triB 0) (trib 0) 1
          (refPolyVecLinearEquiv (triB 0) q_hat)).toPolyVec 1) = 0 := fun t ↦ by
      have h := hcomp ![t, 0] 1
      rw [hF] at h
      simpa [triB] using h.trans (mul_eq_zero_of_left (hq'.1 1 ![t, 0] rfl) _)
    have h1 : ∀ t : ℝ, MvPolynomial.eval ![0, t / 2]
        ((pushforwardVec (triB 0) (trib 0) 1
          (refPolyVecLinearEquiv (triB 0) q_hat)).toPolyVec 0) = 0 := fun t ↦ by
      have h := hcomp ![0, t] 0
      rw [hF] at h
      simpa [triB] using h.trans (hq'.1 0 ![0, t] rfl)
    have h2 : ∀ t : ℝ, MvPolynomial.eval ![1 - t, t / 2]
        ((1 / Real.sqrt 5) •
            (pushforwardVec (triB 0) (trib 0) 1
              (refPolyVecLinearEquiv (triB 0) q_hat)).toPolyVec 0 +
          (2 / Real.sqrt 5) •
            (pushforwardVec (triB 0) (trib 0) 1
              (refPolyVecLinearEquiv (triB 0) q_hat)).toPolyVec 1) = 0 := fun t ↦ by
      have ha := hcomp ![1 - t, t] 0
      have hb := hcomp ![1 - t, t] 1
      rw [hF] at ha hb
      have ha0 : (triB 0 (WithLp.toLp 2 fun j ↦
          MvPolynomial.eval ![1 - t, t] (q_hat.toPolyVec j))).ofLp 0 =
          MvPolynomial.eval ![1 - t, t] (q_hat.toPolyVec 0) := rfl
      have hb0 : (triB 0 (WithLp.toLp 2 fun j ↦
          MvPolynomial.eval ![1 - t, t] (q_hat.toPolyVec j))).ofLp 1 =
          MvPolynomial.eval ![1 - t, t] (q_hat.toPolyVec 1) / 2 := rfl
      have hq2 := hq'.2 ![1 - t, t] (by simp)
      rw [Fin.sum_univ_two] at hq2
      rw [map_add, eval_smul_mvPoly, eval_smul_mvPoly, ha, hb, ha0, hb0]
      linear_combination (1 / Real.sqrt 5) * hq2
    rcases he5 with rfl | rfl | rfl | rfl | rfl
    · change restrictToEdge 0 0 1 0 _ = 0
      rw [map_neg, neg_eq_zero]
      exact restrictToEdge_of_eval_zero 0 0 1 0 (fun t ↦ by simpa using h0 t)
    · change restrictToEdge 0 0 0 (1 / 2) _ = 0
      rw [map_neg, neg_eq_zero]
      exact restrictToEdge_of_eval_zero 0 0 0 (1 / 2) (fun t ↦ by
        simpa [div_eq_inv_mul, mul_comm] using h1 t)
    · change restrictToEdge 1 0 (-1) (1 / 2) _ = 0
      exact restrictToEdge_of_eval_zero 1 0 (-1) (1 / 2) (fun t ↦ by
        simpa [sub_eq_add_neg, mul_comm, div_eq_inv_mul] using h2 t)
    · exfalso; simp [twoTriangleMesh] at he
    · exfalso; simp [twoTriangleMesh] at he
  · have hF : ∀ t₀ t₁ : ℝ,
        affineSimplexMap (triB 1) (trib 1) ![t₀, t₁] = ![1 - t₀, 1 / 2 - t₁ / 2] :=
      fun t₀ t₁ ↦ by
        ext i; fin_cases i
        · simp [affineSimplexMap_apply, triB, trib, sub_eq_add_neg, add_comm]
        · simp [affineSimplexMap_apply, triB, trib, sub_eq_add_neg, add_comm]; ring
    have h2 : ∀ t : ℝ, MvPolynomial.eval ![1 - t, t / 2]
        ((-1 / Real.sqrt 5) •
            (pushforwardVec (triB 1) (trib 1) 1
              (refPolyVecLinearEquiv (triB 1) q_hat)).toPolyVec 0 +
          (-2 / Real.sqrt 5) •
            (pushforwardVec (triB 1) (trib 1) 1
              (refPolyVecLinearEquiv (triB 1) q_hat)).toPolyVec 1) = 0 := fun t ↦ by
      have ha := hcomp ![t, 1 - t] 0
      have hb := hcomp ![t, 1 - t] 1
      rw [hF] at ha hb
      have hcoord : (1 / 2 - (1 - t) / 2 : ℝ) = t / 2 := by ring
      rw [hcoord] at ha hb
      have ha1 : (triB 1 (WithLp.toLp 2 fun j ↦
          MvPolynomial.eval ![t, 1 - t] (q_hat.toPolyVec j))).ofLp 0 =
          -MvPolynomial.eval ![t, 1 - t] (q_hat.toPolyVec 0) := rfl
      have hb1 : (triB 1 (WithLp.toLp 2 fun j ↦
          MvPolynomial.eval ![t, 1 - t] (q_hat.toPolyVec j))).ofLp 1 =
          -MvPolynomial.eval ![t, 1 - t] (q_hat.toPolyVec 1) / 2 := rfl
      have hq2 := hq'.2 ![t, 1 - t] (by simp)
      rw [Fin.sum_univ_two] at hq2
      rw [map_add, eval_smul_mvPoly, eval_smul_mvPoly, ha, hb, ha1, hb1]
      linear_combination (1 / Real.sqrt 5) * hq2
    have h3 : ∀ t : ℝ, MvPolynomial.eval ![t, 1 / 2]
        ((pushforwardVec (triB 1) (trib 1) 1
          (refPolyVecLinearEquiv (triB 1) q_hat)).toPolyVec 1) = 0 := fun t ↦ by
      have h := hcomp ![1 - t, 0] 1
      rw [hF] at h
      have hc : (1 - (1 - t) : ℝ) = t := by ring
      have hd : (1 / 2 - 0 / 2 : ℝ) = 1 / 2 := by ring
      rw [hc, hd] at h
      rw [h]
      dsimp only [triB]
      simp [hq'.1 1 ![1 - t, 0] rfl]
    have h4 : ∀ t : ℝ, MvPolynomial.eval ![1, t / 2]
        ((pushforwardVec (triB 1) (trib 1) 1
          (refPolyVecLinearEquiv (triB 1) q_hat)).toPolyVec 0) = 0 := fun t ↦ by
      have h := hcomp ![0, 1 - t] 0
      rw [hF] at h
      have hc : (1 - 0 : ℝ) = 1 := by ring
      have hd : (1 / 2 - (1 - t) / 2 : ℝ) = t / 2 := by ring
      rw [hc, hd] at h
      rw [h]
      dsimp only [triB]
      simp [hq'.1 0 ![0, 1 - t] rfl]
    rcases he5 with rfl | rfl | rfl | rfl | rfl
    · exfalso; simp [twoTriangleMesh] at he
    · exfalso; simp [twoTriangleMesh] at he
    · change restrictToEdge 1 0 (-1) (1 / 2) _ = 0
      exact restrictToEdge_of_eval_zero 1 0 (-1) (1 / 2) (fun t ↦ by
        simpa [sub_eq_add_neg, mul_comm, div_eq_inv_mul] using h2 t)
    · change restrictToEdge 0 (1 / 2) 1 0 _ = 0
      exact restrictToEdge_of_eval_zero 0 (1 / 2) 1 0 (fun t ↦ by simpa using h3 t)
    · change restrictToEdge 1 0 0 (1 / 2) _ = 0
      exact restrictToEdge_of_eval_zero 1 0 0 (1 / 2) (fun t ↦ by
        simpa [div_eq_inv_mul, mul_comm] using h4 t)

private lemma twoTriangleMesh_normalLift (T : Fin 2) (e : Fin 5)
    (he : e ∈ twoTriangleMesh.cellFaces T) (g : EdgeQuadPoly (triFaceLen e))
    (_ : g ∈ (⊤ : Submodule ℝ (EdgeQuadPoly (triFaceLen e)))) :
    ∃ q : (⊤ : Submodule ℝ (PhysicalSimplexPolyVec (triB T) (trib T) 1)),
      triNormalTrace T e q = g ∧
        ∀ e' ∈ twoTriangleMesh.cellFaces T, e' ≠ e → triNormalTrace T e' q = 0 := by
  have hmem : ∀ (p : MvPolynomial (Fin 2) ℝ), p.totalDegree ≤ 2 →
      p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 :=
    fun _ hp ↦ (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hp
  have hdegLine : ∀ a b c : ℝ,
      (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
        MvPolynomial.C c * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    fun a b c ↦ (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X]; simp))))
      ((MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X]; simp)))
  have hdegProd : ∀ i : Fin 2, ∀ a b c : ℝ,
      (MvPolynomial.X i * (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
        MvPolynomial.C c * MvPolynomial.X 1) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
    fun i a b c ↦ (MvPolynomial.totalDegree_mul _ _).trans (by
      have := hdegLine a b c; rw [MvPolynomial.totalDegree_X]; omega)
  have hdegQuad : ∀ a b c d : ℝ, ∀ i : Fin 2,
      (MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X 0 +
        MvPolynomial.C c * MvPolynomial.X 1 +
        MvPolynomial.C d * (MvPolynomial.X i * MvPolynomial.X i) :
        MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := fun a b c d i ↦
    (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((hdegLine a b c).trans (by norm_num))
      ((MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_X]))))
  let c0 := g.coeff 0
  let c1 := g.coeff 1
  let c2 := g.coeff 2
  have hg_eq : g = ⟨![c0, c1, c2]⟩ := by ext i; fin_cases i <;> rfl
  have hT : T = 0 ∨ T = 1 :=
    match T with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  have he5 : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 :=
    match e with
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
    | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rcases hT with rfl | rfl <;> rcases he5 with rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exfalso; simp [twoTriangleMesh] at he; done)
  · let q0 : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 0 * (MvPolynomial.C (2 * (c0 + c1)) + MvPolynomial.C (2 * c2) *
        MvPolynomial.X 0 + MvPolynomial.C 0 * MvPolynomial.X 1)
    let q1 : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C (-c0) + MvPolynomial.C (-c1) * MvPolynomial.X 0 +
        MvPolynomial.C (2 * c0) * MvPolynomial.X 1 +
        MvPolynomial.C (-c2) * (MvPolynomial.X 0 * MvPolynomial.X 0)
    refine ⟨⟨⟨![⟨q0, hmem q0 (hdegProd 0 _ _ _)⟩,
        ⟨q1, hmem q1 (hdegQuad _ _ _ _ 0)⟩]⟩, trivial⟩, ?_, ?_⟩
    · rw [hg_eq]
      change restrictToEdge 0 0 1 0 _ = _
      exact restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        rw [map_neg]; simp [PhysicalSimplexPolyVec.toPolyVec_apply, q1]; ring
    · intro e' he' hne
      have he5' : e' = 0 ∨ e' = 1 ∨ e' = 2 ∨ e' = 3 ∨ e' = 4 :=
        match e' with
        | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
        | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      rcases he5' with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · change restrictToEdge 0 0 0 (1 / 2) _ = 0
        rw [map_neg, neg_eq_zero]
        exact restrictToEdge_of_eval_zero 0 0 0 (1 / 2) (fun t ↦ by
          simp [PhysicalSimplexPolyVec.toPolyVec_apply, q0])
      · change restrictToEdge 1 0 (-1) (1 / 2) _ = 0
        exact restrictToEdge_of_eval_zero 1 0 (-1) (1 / 2) (fun t ↦ by
          rw [map_add, eval_smul_mvPoly, eval_smul_mvPoly]
          simp [PhysicalSimplexPolyVec.toPolyVec_apply, q0, q1]; ring)
      · exfalso; simp [twoTriangleMesh] at he'
      · exfalso; simp [twoTriangleMesh] at he'
  · let q0 : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C (-c0) + MvPolynomial.C c0 * MvPolynomial.X 0 +
        MvPolynomial.C (-2 * c1) * MvPolynomial.X 1 +
        MvPolynomial.C (-4 * c2) * (MvPolynomial.X 1 * MvPolynomial.X 1)
    let q1 : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 1 * (MvPolynomial.C (c0 + c1) + MvPolynomial.C 0 * MvPolynomial.X 0 +
        MvPolynomial.C (2 * c2) * MvPolynomial.X 1)
    refine ⟨⟨⟨![⟨q0, hmem q0 (hdegQuad _ _ _ _ 1)⟩,
        ⟨q1, hmem q1 (hdegProd 1 _ _ _)⟩]⟩, trivial⟩, ?_, ?_⟩
    · rw [hg_eq]
      change restrictToEdge 0 0 0 (1 / 2) _ = _
      exact restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        rw [map_neg]; simp [PhysicalSimplexPolyVec.toPolyVec_apply, q0]; ring
    · intro e' he' hne
      have he5' : e' = 0 ∨ e' = 1 ∨ e' = 2 ∨ e' = 3 ∨ e' = 4 :=
        match e' with
        | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
        | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      rcases he5' with rfl | rfl | rfl | rfl | rfl
      · change restrictToEdge 0 0 1 0 _ = 0
        rw [map_neg, neg_eq_zero]
        exact restrictToEdge_of_eval_zero 0 0 1 0 (fun t ↦ by
          simp [PhysicalSimplexPolyVec.toPolyVec_apply, q1])
      · exact absurd rfl hne
      · change restrictToEdge 1 0 (-1) (1 / 2) _ = 0
        exact restrictToEdge_of_eval_zero 1 0 (-1) (1 / 2) (fun t ↦ by
          rw [map_add, eval_smul_mvPoly, eval_smul_mvPoly]
          simp [PhysicalSimplexPolyVec.toPolyVec_apply, q0, q1]; ring)
      · exfalso; simp [twoTriangleMesh] at he'
      · exfalso; simp [twoTriangleMesh] at he'
  · let s := Real.sqrt 5
    have hs : s ≠ 0 := by positivity
    let q0 : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 0 * (MvPolynomial.C (s * c0) + MvPolynomial.C 0 * MvPolynomial.X 0 +
        MvPolynomial.C 0 * MvPolynomial.X 1)
    let q1 : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 1 * (MvPolynomial.C (s * (c0 + c1)) + MvPolynomial.C 0 * MvPolynomial.X 0 +
        MvPolynomial.C (2 * s * c2) * MvPolynomial.X 1)
    refine ⟨⟨⟨![⟨q0, hmem q0 (hdegProd 0 _ _ _)⟩,
        ⟨q1, hmem q1 (hdegProd 1 _ _ _)⟩]⟩, trivial⟩, ?_, ?_⟩
    · rw [hg_eq]
      change restrictToEdge 1 0 (-1) (1 / 2) _ = _
      exact restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        rw [map_add, eval_smul_mvPoly, eval_smul_mvPoly]
        simp [PhysicalSimplexPolyVec.toPolyVec_apply, q0, q1, s]; field_simp [hs]; ring
    · intro e' he' hne
      have he5' : e' = 0 ∨ e' = 1 ∨ e' = 2 ∨ e' = 3 ∨ e' = 4 :=
        match e' with
        | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
        | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      rcases he5' with rfl | rfl | rfl | rfl | rfl
      · change restrictToEdge 0 0 1 0 _ = 0
        rw [map_neg, neg_eq_zero]
        exact restrictToEdge_of_eval_zero 0 0 1 0 (fun t ↦ by
          simp [PhysicalSimplexPolyVec.toPolyVec_apply, q1])
      · change restrictToEdge 0 0 0 (1 / 2) _ = 0
        rw [map_neg, neg_eq_zero]
        exact restrictToEdge_of_eval_zero 0 0 0 (1 / 2) (fun t ↦ by
          simp [PhysicalSimplexPolyVec.toPolyVec_apply, q0])
      · exact absurd rfl hne
      · exfalso; simp [twoTriangleMesh] at he'
      · exfalso; simp [twoTriangleMesh] at he'
  · let s := Real.sqrt 5
    have hs : s ≠ 0 := by positivity
    let q0 : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C (-s * (c0 + c1) - s * c2) +
        MvPolynomial.C (s * (c0 + c1) + 2 * s * c2) * MvPolynomial.X 0 +
        MvPolynomial.C 0 * MvPolynomial.X 1 +
        MvPolynomial.C (-s * c2) * (MvPolynomial.X 0 * MvPolynomial.X 0)
    let q1 : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C (-s * c0 / 2) + MvPolynomial.C 0 * MvPolynomial.X 0 +
        MvPolynomial.C (s * c0) * MvPolynomial.X 1 +
        MvPolynomial.C 0 * (MvPolynomial.X 0 * MvPolynomial.X 0)
    refine ⟨⟨⟨![⟨q0, hmem q0 (hdegQuad _ _ _ _ 0)⟩,
        ⟨q1, hmem q1 (hdegQuad _ _ _ _ 0)⟩]⟩, trivial⟩, ?_, ?_⟩
    · rw [hg_eq]
      change restrictToEdge 1 0 (-1) (1 / 2) _ = _
      exact restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        rw [map_add, eval_smul_mvPoly, eval_smul_mvPoly]
        simp [PhysicalSimplexPolyVec.toPolyVec_apply, q0, q1, s]; field_simp [hs]; ring
    · intro e' he' hne
      have he5' : e' = 0 ∨ e' = 1 ∨ e' = 2 ∨ e' = 3 ∨ e' = 4 :=
        match e' with
        | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
        | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      rcases he5' with rfl | rfl | rfl | rfl | rfl
      · exfalso; simp [twoTriangleMesh] at he'
      · exfalso; simp [twoTriangleMesh] at he'
      · exact absurd rfl hne
      · change restrictToEdge 0 (1 / 2) 1 0 _ = 0
        exact restrictToEdge_of_eval_zero 0 (1 / 2) 1 0 (fun t ↦ by
          simp [PhysicalSimplexPolyVec.toPolyVec_apply, q1]; ring)
      · change restrictToEdge 1 0 0 (1 / 2) _ = 0
        exact restrictToEdge_of_eval_zero 1 0 0 (1 / 2) (fun t ↦ by
          simp [PhysicalSimplexPolyVec.toPolyVec_apply, q0]; ring)
  · let q0 : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C (-2 * c0) + MvPolynomial.C (2 * c0 + 2 * c2) * MvPolynomial.X 0 +
        MvPolynomial.C 0 * MvPolynomial.X 1 +
        MvPolynomial.C (-2 * c2) * (MvPolynomial.X 0 * MvPolynomial.X 0)
    let q1 : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C (-c1 - c2) + MvPolynomial.C c1 * MvPolynomial.X 0 +
        MvPolynomial.C (2 * c0 + 2 * c1 + 2 * c2) * MvPolynomial.X 1 +
        MvPolynomial.C c2 * (MvPolynomial.X 0 * MvPolynomial.X 0)
    refine ⟨⟨⟨![⟨q0, hmem q0 (hdegQuad _ _ _ _ 0)⟩,
        ⟨q1, hmem q1 (hdegQuad _ _ _ _ 0)⟩]⟩, trivial⟩, ?_, ?_⟩
    · rw [hg_eq]
      change restrictToEdge 0 (1 / 2) 1 0 _ = _
      exact restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        simp [PhysicalSimplexPolyVec.toPolyVec_apply, q1]; ring
    · intro e' he' hne
      have he5' : e' = 0 ∨ e' = 1 ∨ e' = 2 ∨ e' = 3 ∨ e' = 4 :=
        match e' with
        | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
        | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      rcases he5' with rfl | rfl | rfl | rfl | rfl
      · exfalso; simp [twoTriangleMesh] at he'
      · exfalso; simp [twoTriangleMesh] at he'
      · change restrictToEdge 1 0 (-1) (1 / 2) _ = 0
        exact restrictToEdge_of_eval_zero 1 0 (-1) (1 / 2) (fun t ↦ by
          rw [map_add, eval_smul_mvPoly, eval_smul_mvPoly]
          simp [PhysicalSimplexPolyVec.toPolyVec_apply, q0, q1]; ring)
      · exact absurd rfl hne
      · change restrictToEdge 1 0 0 (1 / 2) _ = 0
        exact restrictToEdge_of_eval_zero 1 0 0 (1 / 2) (fun t ↦ by
          simp [PhysicalSimplexPolyVec.toPolyVec_apply, q0])
  · let q0 : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C (-c1 - c2) + MvPolynomial.C (c0 + c1 + c2) * MvPolynomial.X 0 +
        MvPolynomial.C (2 * c1) * MvPolynomial.X 1 +
        MvPolynomial.C (4 * c2) * (MvPolynomial.X 1 * MvPolynomial.X 1)
    let q1 : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C (-c0 / 2) + MvPolynomial.C 0 * MvPolynomial.X 0 +
        MvPolynomial.C (c0 + c2) * MvPolynomial.X 1 +
        MvPolynomial.C (-2 * c2) * (MvPolynomial.X 1 * MvPolynomial.X 1)
    refine ⟨⟨⟨![⟨q0, hmem q0 (hdegQuad _ _ _ _ 1)⟩,
        ⟨q1, hmem q1 (hdegQuad _ _ _ _ 1)⟩]⟩, trivial⟩, ?_, ?_⟩
    · rw [hg_eq]
      change restrictToEdge 1 0 0 (1 / 2) _ = _
      exact restrictToEdge_deg2 _ _ _ _ _ _ _ _ fun t ↦ by
        simp [PhysicalSimplexPolyVec.toPolyVec_apply, q0]; ring
    · intro e' he' hne
      have he5' : e' = 0 ∨ e' = 1 ∨ e' = 2 ∨ e' = 3 ∨ e' = 4 :=
        match e' with
        | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
        | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      rcases he5' with rfl | rfl | rfl | rfl | rfl
      · exfalso; simp [twoTriangleMesh] at he'
      · exfalso; simp [twoTriangleMesh] at he'
      · change restrictToEdge 1 0 (-1) (1 / 2) _ = 0
        exact restrictToEdge_of_eval_zero 1 0 (-1) (1 / 2) (fun t ↦ by
          rw [map_add, eval_smul_mvPoly, eval_smul_mvPoly]
          simp [PhysicalSimplexPolyVec.toPolyVec_apply, q0, q1]; ring)
      · change restrictToEdge 0 (1 / 2) 1 0 _ = 0
        exact restrictToEdge_of_eval_zero 0 (1 / 2) 1 0 (fun t ↦ by
          simp [PhysicalSimplexPolyVec.toPolyVec_apply, q1]; ring)
      · exact absurd rfl hne

private lemma twoTriangleMesh_gradConst (T : Fin 2)
    (p : (⊤ : Submodule ℝ (PhysicalSimplexPolyScalar (triB T) (trib T) 1)))
    (hp : triGradOp T p = 0) :
    ∃ c : ℝ, (p : PhysicalSimplexPolyScalar (triB T) (trib T) 1) =
      c • (⟨⟨1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)⟩⟩ :
        PhysicalSimplexPolyScalar (triB T) (trib T) 1) := by
  obtain ⟨a, b, c, hde⟩ := mvPoly_two_deg_le_one_decomp p.1.poly.1
    ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp p.1.poly.2)
  have h0 := congrArg (fun u : PhysicalSimplexPolyVec (triB T) (trib T) 1 ↦
    MvPolynomial.eval ![0, 0] (u.toPolyVec 0)) hp
  have h1 := congrArg (fun u : PhysicalSimplexPolyVec (triB T) (trib T) 1 ↦
    MvPolynomial.eval ![0, 0] (u.toPolyVec 1)) hp
  have hb : b = 0 := by
    simpa [triGradOp, physSimplexGrad_toPolyVec, hde,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne] using h0
  have hc : c = 0 := by
    simpa [triGradOp, physSimplexGrad_toPolyVec, hde,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne] using h1
  refine ⟨a, ?_⟩
  have hsmul :
      (a • (⟨⟨1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)⟩⟩ :
        PhysicalSimplexPolyScalar (triB T) (trib T) 1)).poly.1 = MvPolynomial.C a := by
    change a • (1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C a
    rw [MvPolynomial.smul_eq_C_mul, mul_one]
  ext1; apply Subtype.ext
  rw [hde, hb, hc, hsmul]
  simp

private lemma twoTriangleMesh_traceConst (T : Fin 2) (e : Fin 5)
    (p : (⊤ : Submodule ℝ (PhysicalSimplexPolyScalar (triB T) (trib T) 1))) (c : ℝ)
    (he : e ∈ twoTriangleMesh.cellFaces T)
    (hp : (p : PhysicalSimplexPolyScalar (triB T) (trib T) 1) =
      c • (⟨⟨1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)⟩⟩ :
        PhysicalSimplexPolyScalar (triB T) (trib T) 1)) :
    triScalarTrace T e p = c • (⟨![1, 0, 0]⟩ : EdgeQuadPoly (triFaceLen e)) := by
  have hp1 : p.1.poly.1 = MvPolynomial.C c := by
    have h := congrArg (fun z : PhysicalSimplexPolyScalar (triB T) (trib T) 1 ↦ z.poly.1) hp
    change p.1.poly.1 = c • (1 : MvPolynomial (Fin 2) ℝ) at h
    rwa [MvPolynomial.smul_eq_C_mul, mul_one] at h
  have hT : T = 0 ∨ T = 1 :=
    match T with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  have he5 : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 :=
    match e with
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => Or.inr (Or.inl rfl)
    | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
    | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | ⟨4, _⟩ => Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rcases hT with rfl | rfl <;> rcases he5 with rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exfalso; simp [twoTriangleMesh] at he; done)
  all_goals
    rw [show c • (⟨![1, 0, 0]⟩ : EdgeQuadPoly _) = ⟨![c, 0, 0]⟩ from by
      ext i; fin_cases i <;> simp]
    exact restrictToEdge_deg2 _ _ _ _ _ c 0 0 (fun _ ↦ by simp [hp1])

/-- **Multi-cell 2D affine simplex `HasLocalWeakGradControl`**: proved directly via
`hasLocalWeakGradControl_of_affine_simplex_mesh` (from `refSimplexSCSConst_affine_matrix_bound`
and Lebesgue change-of-variables) on `twoTriangleMesh` with `k = 1` and `κ₀ = 2`. -/
theorem twoTriangleMesh_hasLocalWeakGradControl :
    HasLocalWeakGradControl
      (PKCell := fun T ↦ (⊤ : Submodule ℝ (PhysicalSimplexPolyScalar (triB T) (trib T) 1)))
      (PK1Face := fun e ↦ (⊤ : Submodule ℝ (EdgeQuadPoly (triFaceLen e))))
      twoTriangleMesh triGradOp triDivOp triNormalTrace
      (1 - (1 - refSimplexSCSConst 2 1) / 4) := by
  have h :
      HasLocalWeakGradControl
        (PKCell := fun T ↦ (⊤ : Submodule ℝ (PhysicalSimplexPolyScalar (triB T) (trib T) 1)))
        (PK1Face := fun e ↦ (⊤ : Submodule ℝ (EdgeQuadPoly (triFaceLen e))))
        twoTriangleMesh triGradOp triDivOp triNormalTrace
        (1 - (1 - refSimplexSCSConst 2 1) / (max (2 : ℝ) 1) ^ 2) :=
    hasLocalWeakGradControl_of_affine_simplex_mesh triB trib twoTriangleMesh
      triGradOp triDivOp triScalarTrace triNormalTrace
      (fun _ _ ↦ rfl) twoTriangleMesh_ibp twoTriangleMesh_normalTrace_pushforward_vanishing
      (by norm_num) triB_norm_cond
  rwa [show (max (2 : ℝ) 1) ^ 2 = 4 by norm_num] at h

/-- **Multi-cell 2D affine simplex Lemma 2.1 (`(2.6)`)**: on `twoTriangleMesh` (`κ₀ = 2`),
`‖∇ v_0‖_0 ≤ (2 / √(1 - γ₀)) ‖∇_w v_h‖_0` for all `v_h ∈ V_h`, obtained directly via
`lemma_2_1_grad_bound_of_affine_simplex_mesh`. -/
theorem twoTriangleMesh_lemma_2_1_grad_bound :
    HasWeakGradGradientBound
      (PKCell := fun T ↦ (⊤ : Submodule ℝ (PhysicalSimplexPolyScalar (triB T) (trib T) 1)))
      (PK1Face := fun e ↦ (⊤ : Submodule ℝ (EdgeQuadPoly (triFaceLen e))))
      twoTriangleMesh triGradOp triDivOp triNormalTrace
      (2 / Real.sqrt (1 - refSimplexSCSConst 2 1)) := by
  have h :
      HasWeakGradGradientBound
        (PKCell := fun T ↦ (⊤ : Submodule ℝ (PhysicalSimplexPolyScalar (triB T) (trib T) 1)))
        (PK1Face := fun e ↦ (⊤ : Submodule ℝ (EdgeQuadPoly (triFaceLen e))))
        twoTriangleMesh triGradOp triDivOp triNormalTrace
        (max (2 : ℝ) 1 / Real.sqrt (1 - refSimplexSCSConst 2 1)) :=
    lemma_2_1_grad_bound_of_affine_simplex_mesh triB trib twoTriangleMesh
      triGradOp triDivOp triScalarTrace triNormalTrace
      (fun _ _ ↦ rfl) twoTriangleMesh_ibp twoTriangleMesh_normalTrace_pushforward_vanishing
      (by norm_num) triB_norm_cond
  rwa [show max (2 : ℝ) 1 = 2 by norm_num] at h

/-- **Multi-cell 2D affine simplex Lemma 2.2**: unique solvability of the `P_1(T)` / `[P_2(T)]^2`
Weak Galerkin discrete Poisson system on `twoTriangleMesh`, obtained directly via
`lemma_2_2_existsUnique_of_affine_simplex_mesh` without any shape-regularity assumption. -/
theorem twoTriangleMesh_lemma_2_2_existsUnique
    (f : ∀ T : Fin 2, PhysicalSimplexPolyScalar (triB T) (trib T) 1) :
    ∃! u_h : WGSpace twoTriangleMesh
        (fun T ↦ (⊤ : Submodule ℝ (PhysicalSimplexPolyScalar (triB T) (trib T) 1)))
        (fun e ↦ (⊤ : Submodule ℝ (EdgeQuadPoly (triFaceLen e)))),
      IsWGSolution twoTriangleMesh triDivOp triNormalTrace f u_h :=
  lemma_2_2_existsUnique_of_affine_simplex_mesh triB trib twoTriangleMesh
    triGradOp triDivOp triScalarTrace triNormalTrace
    (fun _ _ ↦ rfl) twoTriangleMesh_ibp twoTriangleMesh_normalTrace_pushforward_vanishing
    (fun _ _ _ _ ↦ trivial) twoTriangleMesh_normalLift
    (fun _ ↦ ⟨1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)⟩)
    (fun _ ↦ ⟨![1, 0, 0]⟩)
    (fun e h0 ↦ by
      have h1 := congrArg (fun z : EdgeQuadPoly (triFaceLen e) ↦ z.coeff 0) h0
      simp at h1)
    twoTriangleMesh_gradConst twoTriangleMesh_traceConst
    (fun T ↦ by
      fin_cases T
      · exact ⟨0, 0, CellFaceWalk.refl 0, by decide, by decide⟩
      · exact ⟨1, 3, CellFaceWalk.refl 1, by decide, by decide⟩)
    (fun e heb ↦ by
      fin_cases e
      · exfalso; exact heb (by decide)
      · exfalso; exact heb (by decide)
      · exact ⟨0, by decide⟩
      · exfalso; exact heb (by decide)
      · exfalso; exact heb (by decide)) f

end TwoTriangleMesh

end Papers.arxiv_2407_19382
