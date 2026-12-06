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

public import Papers.arxiv_2407_19382.ReferenceElement
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Algebra.Module.Determinant
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Affine Simplex Transformations, Physical Polynomial $L^2(T)$ Spaces, and Piola Pullback

This module provides the affine change-of-variables and Piola-transpose infrastructure mapping the
unit reference simplex $\hat T_d$ (`ReferenceElement.lean`) to any non-degenerate physical simplex
$T = F(\hat T_d)$ with $F(\hat x) = B\hat x + b$ (`B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] _`),
equipping `PhysicalSimplexPolyScalar B b k` and `PhysicalSimplexPolyVec B b k` with the genuine
Lebesgue $L^2(T)$ inner products via Mathlib's change-of-variables theorem
(`integral_image_eq_integral_abs_det_fderiv_smul`).

## Main declarations

* `Papers.arxiv_2407_19382.affineSimplexMap`, `Papers.arxiv_2407_19382.affineSimplex`:
  affine simplex map $F(\hat x) = B\hat x + b$ and its compact image $T = F(\hat T_d)$.
* `Papers.arxiv_2407_19382.affinePullbackMvPoly`,
  `Papers.arxiv_2407_19382.affinePullbackMvPoly_mem_restrictTotalDegree`:
  degree-preserving polynomial composition $p \mapsto p \circ F$.
* `Papers.arxiv_2407_19382.bTransposeEquiv`,
  `Papers.arxiv_2407_19382.refPolyVecLinearEquiv_bTranspose_pullback`,
  `Papers.arxiv_2407_19382.inner_refPolyVecLinearEquiv_bTranspose`:
  transpose equivalence $B^\top$, chain rule $\hat\nabla(p \circ F) = B^\top((\nabla p) \circ F)$,
  and $L^2(\hat T_d)$ adjointness.
* `Papers.arxiv_2407_19382.PhysicalSimplexPolyScalar`,
  `Papers.arxiv_2407_19382.PhysicalSimplexPolyVec`,
  `Papers.arxiv_2407_19382.pullbackVec`,
  `Papers.arxiv_2407_19382.physicalVec_inner_eq_det_mul`:
  physical $P_k(T)$ and $[P_{k+1}(T)]^d$ inner product spaces and change-of-variables identity.
-/

public section

noncomputable section

open scoped InnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2407_19382

/-! ### 1. Affine Simplex Mapping and Polynomial Pullback -/

/-- Affine simplex mapping `F(x̂) = B x̂ + b` from `ℝ^d` to `ℝ^d` induced by an invertible
linear equivalence `B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)` and shift
`b : Fin d → ℝ`. -/
def affineSimplexMap {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ (B (WithLp.toLp 2 x)).ofLp i + b i

theorem affineSimplexMap_apply {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    affineSimplexMap B b x i = (B (WithLp.toLp 2 x)).ofLp i + b i := by rfl

/-- Physical simplex `T = F(\hat T_d)` (`affineSimplexMap B b '' unitRefSimplex d`). -/
def affineSimplex {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  affineSimplexMap B b '' unitRefSimplex d

/-- Inverse shift vector `-(B⁻¹ b)` for `affineSimplexMap B b`. -/
def affineSimplexInvShift {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ -(B.symm (WithLp.toLp 2 b)).ofLp i

theorem affineSimplexMap_leftInverse {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (b : Fin d → ℝ) :
    Function.LeftInverse (affineSimplexMap B.symm (affineSimplexInvShift B b))
      (affineSimplexMap B b) := by
  intro x
  ext i
  have h1 : WithLp.toLp 2 (affineSimplexMap B b x) =
      B (WithLp.toLp 2 x) + WithLp.toLp 2 b := by ext j; rfl
  dsimp only [affineSimplexMap, affineSimplexInvShift]
  rw [h1, map_add, B.symm_apply_apply]
  simp [add_assoc]

theorem affineSimplexMap_rightInverse {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (b : Fin d → ℝ) :
    Function.RightInverse (affineSimplexMap B.symm (affineSimplexInvShift B b))
      (affineSimplexMap B b) := by
  intro y
  ext i
  have h1 : WithLp.toLp 2 (affineSimplexMap B.symm (affineSimplexInvShift B b) y) =
      B.symm (WithLp.toLp 2 y) - B.symm (WithLp.toLp 2 b) := by
    ext j
    simp [affineSimplexMap, affineSimplexInvShift, sub_eq_add_neg]
  dsimp only [affineSimplexMap]
  rw [h1, map_sub, B.apply_symm_apply, B.apply_symm_apply]
  simp

theorem affineSimplexMap_injective {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (b : Fin d → ℝ) :
    Function.Injective (affineSimplexMap B b) :=
  (affineSimplexMap_leftInverse B b).injective

private lemma continuous_affineSimplexMap {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (b : Fin d → ℝ) :
    Continuous (affineSimplexMap B b) := by
  let E2 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  have hcomp : affineSimplexMap B b =
      fun x ↦ (E2 (B.toContinuousLinearMap (E2.symm x))) + b := rfl
  rw [hcomp]
  exact ((E2.continuous.comp B.toContinuousLinearMap.continuous).comp
    E2.symm.continuous).add continuous_const

private lemma isCompact_affineSimplex {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (b : Fin d → ℝ) :
    IsCompact (affineSimplex B b) :=
  (isCompact_unitRefSimplex d).image (continuous_affineSimplexMap B b)

theorem measurableSet_affineSimplex {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (b : Fin d → ℝ) :
    MeasurableSet (affineSimplex B b) :=
  (isCompact_affineSimplex B b).measurableSet

private lemma continuous_eval_mvPoly {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp only [MvPolynomial.eval_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact hp.mul (by fun_prop)

private lemma eval_smul_mvPoly {d : ℕ} (x : Fin d → ℝ) (c : ℝ)
    (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.eval x (c • p) = c * MvPolynomial.eval x p := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C]

private lemma integrableOn_affineSimplex_of_continuous {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (b : Fin d → ℝ)
    {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) :
    IntegrableOn g (affineSimplex B b) volume := by
  obtain ⟨C, hC⟩ := (isCompact_affineSimplex B b).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.mono'
    (integrableOn_const (isCompact_affineSimplex B b).measure_lt_top.ne (C := C))
    hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_affineSimplex B b)] with x hx
  exact hC x hx

/-- Linear forms `x̂ ↦ (B x̂ + b)_i` in `MvPolynomial (Fin d) ℝ`. -/
def affineLinearForm {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (i : Fin d) : MvPolynomial (Fin d) ℝ :=
  (∑ j : Fin d, MvPolynomial.C ((B (EuclideanSpace.single j 1)).ofLp i) * MvPolynomial.X j) +
    MvPolynomial.C (b i)

private lemma totalDegree_affineLinearForm_le_one {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (i : Fin d) :
    (affineLinearForm B b i).totalDegree ≤ 1 := by
  have hsum : ∀ s : Finset (Fin d),
      (∑ j ∈ s, MvPolynomial.C ((B (EuclideanSpace.single j 1)).ofLp i) *
        MvPolynomial.X j).totalDegree ≤ 1 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hsum Finset.univ) (by simp))

theorem eval_affineLinearForm {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    MvPolynomial.eval x (affineLinearForm B b i) = affineSimplexMap B b x i := by
  have hsum_ofLp : ∀ (s : Finset (Fin d)) (f : Fin d → EuclideanSpace ℝ (Fin d)) (m : Fin d),
      (∑ j ∈ s, f j).ofLp m = ∑ j ∈ s, (f j).ofLp m := by
    intro s f m
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih => simp [Finset.sum_insert hj, ih]
  have hvec : WithLp.toLp 2 x =
      ∑ j : Fin d, x j • EuclideanSpace.single j (1 : ℝ) := by
    ext m; rw [hsum_ofLp]; simp
  dsimp only [affineLinearForm, affineSimplexMap]
  rw [hvec, map_sum, hsum_ofLp]
  simp only [map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul,
    PiLp.smul_apply, smul_eq_mul, add_left_inj]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Polynomial pullback `p ↦ p ∘ F` along `F(x̂) = B x̂ + b`. -/
def affinePullbackMvPoly {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
  MvPolynomial.aeval (affineLinearForm B b)

theorem eval_affinePullbackMvPoly {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (x : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.eval x (affinePullbackMvPoly B b p) =
      MvPolynomial.eval (affineSimplexMap B b x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [affinePullbackMvPoly]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, affinePullbackMvPoly, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    rw [← affinePullbackMvPoly, hp, eval_affineLinearForm]

theorem affinePullbackMvPoly_mem_restrictTotalDegree {d m : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m) :
    affinePullbackMvPoly B b p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ m :=
  MvPolynomial.aeval_mem_restrictTotalDegree (totalDegree_affineLinearForm_le_one B b) hp

theorem affinePullbackMvPoly_comp_inv {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ) :
    affinePullbackMvPoly B.symm (affineSimplexInvShift B b)
        (affinePullbackMvPoly B b p) = p := by
  rw [← sub_eq_zero]
  apply mvPolynomial_eq_zero_of_eval_eq_zero_on_interior
  intro x _
  rw [map_sub, eval_affinePullbackMvPoly, eval_affinePullbackMvPoly,
    affineSimplexMap_rightInverse B b x, sub_self]

theorem affinePullbackMvPoly_inv_comp {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ) :
    affinePullbackMvPoly B b
        (affinePullbackMvPoly B.symm (affineSimplexInvShift B b) p) = p := by
  rw [← sub_eq_zero]
  apply mvPolynomial_eq_zero_of_eval_eq_zero_on_interior
  intro x _
  rw [map_sub, eval_affinePullbackMvPoly, eval_affinePullbackMvPoly,
    affineSimplexMap_leftInverse B b x, sub_self]

/-! ### 2. Transpose Equivalence `Bᵀ` and Pullback Chain Rule -/

/-- Transpose linear map `Bᵀ` on `EuclideanSpace ℝ (Fin d)`. -/
def bTranspose {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun y := WithLp.toLp 2 fun j ↦
    ∑ i : Fin d, (B (EuclideanSpace.single j 1)).ofLp i * y.ofLp i
  map_add' y z := by
    ext j
    simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    ext j
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem inner_bTranspose {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (y x : EuclideanSpace ℝ (Fin d)) :
    ⟪bTranspose B y, x⟫_ℝ = ⟪y, B x⟫_ℝ := by
  have hsum_ofLp : ∀ (s : Finset (Fin d)) (f : Fin d → EuclideanSpace ℝ (Fin d)) (m : Fin d),
      (∑ j ∈ s, f j).ofLp m = ∑ j ∈ s, (f j).ofLp m := by
    intro s f m
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih => simp [Finset.sum_insert hj, ih]
  have hx : x = ∑ j : Fin d, x.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext m; rw [hsum_ofLp]; simp
  conv_rhs => rw [hx, map_sum, inner_sum]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [bTranspose, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_smul, real_inner_smul_right, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Finset.mul_sum]

/-- Transpose linear equivalence `Bᵀ : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] _` for `B`. -/
def bTransposeEquiv {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearMap := bTranspose B
  invFun := bTranspose B.symm
  left_inv y := by
    apply ext_inner_right ℝ
    intro x
    change ⟪bTranspose B.symm (bTranspose B y), x⟫_ℝ = ⟪y, x⟫_ℝ
    rw [inner_bTranspose, inner_bTranspose, B.apply_symm_apply]
  right_inv y := by
    apply ext_inner_right ℝ
    intro x
    change ⟪bTranspose B (bTranspose B.symm y), x⟫_ℝ = ⟪y, x⟫_ℝ
    rw [inner_bTranspose, inner_bTranspose, B.symm_apply_apply]

@[simp]
theorem coe_bTransposeEquiv {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (bTransposeEquiv B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      bTranspose B := by rfl

@[simp]
theorem bTransposeEquiv_apply {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    bTransposeEquiv B y = bTranspose B y := by rfl

private lemma pderiv_affinePullbackMvPoly {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (j : Fin d) (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv j (affinePullbackMvPoly B b p) =
      ∑ i : Fin d, (B (EuclideanSpace.single j 1)).ofLp i •
        affinePullbackMvPoly B b (MvPolynomial.pderiv i p) := by
  have hpX : ∀ m : Fin d,
      MvPolynomial.pderiv j (affineLinearForm B b m) =
        MvPolynomial.C ((B (EuclideanSpace.single j 1)).ofLp m) := fun m ↦ by
    dsimp only [affineLinearForm]
    rw [map_add, MvPolynomial.pderiv_C, add_zero, map_sum]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj.symm]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [affinePullbackMvPoly]
  | add p q hp hq =>
    simp only [map_add, hp, hq, smul_add, Finset.sum_add_distrib]
  | mul_X p m hp =>
    have hm : affinePullbackMvPoly B b (MvPolynomial.X m) = affineLinearForm B b m :=
      MvPolynomial.aeval_X _ m
    rw [map_mul, MvPolynomial.pderiv_mul, hp, hm]
    have h1 :
        (∑ i : Fin d, (B (EuclideanSpace.single j 1)).ofLp i •
            affinePullbackMvPoly B b (MvPolynomial.pderiv i p)) *
          affineLinearForm B b m =
          ∑ i : Fin d, (B (EuclideanSpace.single j 1)).ofLp i •
            (affinePullbackMvPoly B b (MvPolynomial.pderiv i p) *
              affinePullbackMvPoly B b (MvPolynomial.X m)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_mul_assoc, hm]
    have h2 :
        affinePullbackMvPoly B b p * MvPolynomial.pderiv j (affineLinearForm B b m) =
          ∑ i : Fin d, (B (EuclideanSpace.single j 1)).ofLp i •
            (affinePullbackMvPoly B b p * MvPolynomial.pderiv i (MvPolynomial.X m)) := by
      rw [hpX m, Finset.sum_eq_single m]
      · rw [MvPolynomial.pderiv_X_self, mul_one, MvPolynomial.smul_eq_C_mul, mul_comm]
      · intro i _ him
        rw [MvPolynomial.pderiv_X_of_ne him.symm, mul_zero, smul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ m) hnot
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpd : affinePullbackMvPoly B b (MvPolynomial.pderiv i (MvPolynomial.X m)) =
        MvPolynomial.pderiv i (MvPolynomial.X m) := by
      by_cases him : i = m
      · subst him; rw [MvPolynomial.pderiv_X_self, map_one]
      · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm him), map_zero]
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hpd, smul_add, add_comm]

theorem refPolyVecLinearEquiv_bTranspose_pullback {d k : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) {p : MvPolynomial (Fin d) ℝ}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k) :
    refPolyVecLinearEquiv (bTransposeEquiv B)
        ⟨fun i ↦ ⟨affinePullbackMvPoly B b (polyGrad p i),
          affinePullbackMvPoly_mem_restrictTotalDegree B b
            ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
              (FiniteElement.mem_localBDMSpace_iff.mp
                (polyGrad_mem_localBDMSpace_of_mem_restrictTotalDegree hp) i))⟩⟩ =
      ⟨fun j ↦ ⟨polyGrad (affinePullbackMvPoly B b p) j,
        (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
          (FiniteElement.mem_localBDMSpace_iff.mp
            (polyGrad_mem_localBDMSpace_of_mem_restrictTotalDegree
              (affinePullbackMvPoly_mem_restrictTotalDegree B b hp)) j)⟩⟩ := by
  refine RefSimplexPolyVec.ext (funext fun j ↦ Subtype.ext ?_)
  rw [← sub_eq_zero]
  apply mvPolynomial_eq_zero_of_eval_eq_zero_on_interior
  intro x _
  rw [map_sub, ← RefSimplexPolyVec.toPolyVec_apply _ j, coe_refPolyVecLinearEquiv,
    eval_refPolyVecLinearMap, coe_bTransposeEquiv]
  dsimp only [bTranspose, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [RefSimplexPolyVec.toPolyVec_apply]
  rw [polyGrad_apply, pderiv_affinePullbackMvPoly, map_sum]
  simp only [eval_smul_mvPoly, polyGrad_apply, sub_self]

theorem inner_refPolyVecLinearEquiv_bTranspose {d k : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (q u : RefSimplexPolyVec d k) :
    ⟪q, refPolyVecLinearEquiv (bTransposeEquiv B) u⟫_ℝ =
      ⟪refPolyVecLinearEquiv B q, u⟫_ℝ := by
  rw [RefSimplexPolyVec.inner_eq, RefSimplexPolyVec.inner_eq,
    refSimplexVecInner_def, refSimplexVecInner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  let qv : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (q.toPolyVec i)
  let uv : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (u.toPolyVec i)
  have h1 :
      ∑ i : Fin d, MvPolynomial.eval x (q.toPolyVec i) *
          MvPolynomial.eval x ((refPolyVecLinearEquiv (bTransposeEquiv B) u).toPolyVec i) =
        ⟪qv, bTransposeEquiv B uv⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coe_refPolyVecLinearEquiv, eval_refPolyVecLinearMap]
    simp only [RCLike.inner_apply, conj_trivial, qv, uv, mul_comm]
    rfl
  have h2 :
      ∑ i : Fin d, MvPolynomial.eval x ((refPolyVecLinearEquiv B q).toPolyVec i) *
          MvPolynomial.eval x (u.toPolyVec i) =
        ⟪B qv, uv⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coe_refPolyVecLinearEquiv, eval_refPolyVecLinearMap]
    simp only [RCLike.inner_apply, conj_trivial, qv, uv, mul_comm]
    rfl
  rw [h1, h2, real_inner_comm]
  change ⟪bTranspose B uv, qv⟫_ℝ = ⟪B qv, uv⟫_ℝ
  rw [inner_bTranspose, real_inner_comm]

/-! ### 3. Physical Simplex Lebesgue $L^2(T)$ Inner Products and Spaces -/

/-- Genuine Lebesgue $L^2(T)$ inner product on scalar polynomials on `T = affineSimplex B b`. -/
def physicalScalarInner {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p q : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∫ y in affineSimplex B b, MvPolynomial.eval y p * MvPolynomial.eval y q

/-- Genuine Lebesgue $L^2(T)$ inner product on vector polynomials on `T = affineSimplex B b`. -/
def physicalVecInner {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p q : Fin d → MvPolynomial (Fin d) ℝ) : ℝ :=
  ∫ y in affineSimplex B b,
    ∑ i : Fin d, MvPolynomial.eval y (p i) * MvPolynomial.eval y (q i)

theorem physicalScalarInner_eq_det_mul {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p q : MvPolynomial (Fin d) ℝ) :
    physicalScalarInner B b p q =
      |LinearMap.det (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| *
        ∫ x in unitRefSimplex d,
          MvPolynomial.eval x (affinePullbackMvPoly B b p) *
            MvPolynomial.eval x (affinePullbackMvPoly B b q) := by
  let E2 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    E2.toContinuousLinearMap.comp (B.toContinuousLinearMap.comp E2.symm.toContinuousLinearMap)
  have hf' : ∀ x ∈ unitRefSimplex d, HasFDerivWithinAt (affineSimplexMap B b) L
      (unitRefSimplex d) x := fun x _ ↦ by
    have hcomp : affineSimplexMap B b = fun z ↦ L z + b := rfl
    rw [hcomp]
    exact (L.hasFDerivAt.add_const b).hasFDerivWithinAt
  have hdet : L.det = LinearMap.det
      (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    change LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = _
    have hL : (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
        (E2.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin d → ℝ)) ∘ₗ
          (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ∘ₗ
          (E2.toLinearEquiv.symm : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := rfl
    rw [hL, LinearMap.det_conj]
  rw [physicalScalarInner, affineSimplex,
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      (measurableSet_unitRefSimplex d) hf' (affineSimplexMap_injective B b).injOn]
  simp_rw [smul_eq_mul, hdet, eval_affinePullbackMvPoly]
  rw [integral_const_mul]

theorem physicalVecInner_eq_det_mul {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p q : Fin d → MvPolynomial (Fin d) ℝ) :
    physicalVecInner B b p q =
      |LinearMap.det (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| *
        refSimplexVecInner d
          (fun i ↦ affinePullbackMvPoly B b (p i))
          (fun i ↦ affinePullbackMvPoly B b (q i)) := by
  let E2 := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    E2.toContinuousLinearMap.comp (B.toContinuousLinearMap.comp E2.symm.toContinuousLinearMap)
  have hf' : ∀ x ∈ unitRefSimplex d, HasFDerivWithinAt (affineSimplexMap B b) L
      (unitRefSimplex d) x := fun x _ ↦ by
    have hcomp : affineSimplexMap B b = fun z ↦ L z + b := rfl
    rw [hcomp]
    exact (L.hasFDerivAt.add_const b).hasFDerivWithinAt
  have hdet : L.det = LinearMap.det
      (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    change LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = _
    have hL : (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
        (E2.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin d → ℝ)) ∘ₗ
          (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ∘ₗ
          (E2.toLinearEquiv.symm : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := rfl
    rw [hL, LinearMap.det_conj]
  rw [physicalVecInner, affineSimplex,
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      (measurableSet_unitRefSimplex d) hf' (affineSimplexMap_injective B b).injOn]
  simp_rw [smul_eq_mul, hdet, ← eval_affinePullbackMvPoly]
  rw [integral_const_mul, refSimplexVecInner_def]

theorem abs_det_pos_of_linearEquiv {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    0 < |LinearMap.det (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| :=
  abs_pos.mpr B.isUnit_det'.ne_zero

theorem physicalScalarInner_self_nonneg {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ) :
    0 ≤ physicalScalarInner B b p p := by
  rw [physicalScalarInner]
  exact setIntegral_nonneg (measurableSet_affineSimplex B b) fun _ _ ↦ mul_self_nonneg _

theorem physicalScalarInner_self_eq_zero_iff {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ) :
    physicalScalarInner B b p p = 0 ↔ p = 0 := by
  constructor
  · intro h
    rw [physicalScalarInner_eq_det_mul, mul_eq_zero] at h
    rcases h with hdet | hint
    · exact absurd hdet (abs_det_pos_of_linearEquiv B).ne'
    · have hp_int : ∀ x ∈ unitRefSimplexInterior d,
          MvPolynomial.eval x (affinePullbackMvPoly B b p) *
            MvPolynomial.eval x (affinePullbackMvPoly B b p) = 0 :=
        eq_zero_on_unitRefSimplexInterior_of_setIntegral_eq_zero
          ((continuous_eval_mvPoly _).mul (continuous_eval_mvPoly _))
          (fun _ _ ↦ mul_self_nonneg _) hint
      have hp : affinePullbackMvPoly B b p = 0 :=
        mvPolynomial_eq_zero_of_eval_eq_zero_on_interior fun x hx ↦
          mul_self_eq_zero.mp (hp_int x hx)
      rw [← affinePullbackMvPoly_comp_inv B b p, hp, map_zero]
  · rintro rfl
    simp [physicalScalarInner]

theorem physicalVecInner_self_nonneg {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p : Fin d → MvPolynomial (Fin d) ℝ) :
    0 ≤ physicalVecInner B b p p := by
  rw [physicalVecInner]
  exact setIntegral_nonneg (measurableSet_affineSimplex B b) fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem physicalVecInner_self_eq_zero_iff {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p : Fin d → MvPolynomial (Fin d) ℝ) :
    physicalVecInner B b p p = 0 ↔ p = 0 := by
  constructor
  · intro h
    rw [physicalVecInner_eq_det_mul, mul_eq_zero] at h
    rcases h with hdet | hint
    · exact absurd hdet (abs_det_pos_of_linearEquiv B).ne'
    · rw [refSimplexVecInner_self_eq_zero_iff] at hint
      ext i : 1
      have hi := congrFun hint i
      rw [← affinePullbackMvPoly_comp_inv B b (p i), hi, Pi.zero_apply, map_zero]
  · rintro rfl
    simp [physicalVecInner]

private lemma integrableOn_physicalScalar_mul {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p q : MvPolynomial (Fin d) ℝ) :
    IntegrableOn (fun y : Fin d → ℝ ↦ MvPolynomial.eval y p * MvPolynomial.eval y q)
      (affineSimplex B b) volume :=
  integrableOn_affineSimplex_of_continuous B b
    ((continuous_eval_mvPoly p).mul (continuous_eval_mvPoly q))

private lemma integrableOn_physicalVec_sum_mul {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p q : Fin d → MvPolynomial (Fin d) ℝ) :
    IntegrableOn
      (fun y : Fin d → ℝ ↦
        ∑ i : Fin d, MvPolynomial.eval y (p i) * MvPolynomial.eval y (q i))
      (affineSimplex B b) volume := by
  refine integrableOn_affineSimplex_of_continuous B b ?_
  have hcont : ∀ s : Finset (Fin d), Continuous (fun y : Fin d → ℝ ↦
      ∑ i ∈ s, MvPolynomial.eval y (p i) * MvPolynomial.eval y (q i)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [continuous_const]
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((continuous_eval_mvPoly (p i)).mul (continuous_eval_mvPoly (q i))).add ih
  exact hcont Finset.univ

theorem physicalScalarInner_comm {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p q : MvPolynomial (Fin d) ℝ) :
    physicalScalarInner B b p q = physicalScalarInner B b q p := by
  simp only [physicalScalarInner]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

theorem physicalScalarInner_add_left {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p₁ p₂ q : MvPolynomial (Fin d) ℝ) :
    physicalScalarInner B b (p₁ + p₂) q =
      physicalScalarInner B b p₁ q + physicalScalarInner B b p₂ q := by
  simp only [physicalScalarInner]
  rw [← integral_add (integrableOn_physicalScalar_mul B b p₁ q)
    (integrableOn_physicalScalar_mul B b p₂ q)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [add_mul]

theorem physicalScalarInner_smul_left {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (c : ℝ) (p q : MvPolynomial (Fin d) ℝ) :
    physicalScalarInner B b (c • p) q = c * physicalScalarInner B b p q := by
  simp only [physicalScalarInner, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [mul_assoc]

theorem physicalVecInner_comm {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p q : Fin d → MvPolynomial (Fin d) ℝ) :
    physicalVecInner B b p q = physicalVecInner B b q p := by
  simp only [physicalVecInner]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem physicalVecInner_add_left {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p₁ p₂ q : Fin d → MvPolynomial (Fin d) ℝ) :
    physicalVecInner B b (p₁ + p₂) q =
      physicalVecInner B b p₁ q + physicalVecInner B b p₂ q := by
  simp only [physicalVecInner]
  rw [← integral_add (integrableOn_physicalVec_sum_mul B b p₁ q)
    (integrableOn_physicalVec_sum_mul B b p₂ q)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.add_apply, MvPolynomial.eval_add, add_mul]

theorem physicalVecInner_smul_left {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (c : ℝ) (p q : Fin d → MvPolynomial (Fin d) ℝ) :
    physicalVecInner B b (c • p) q = c * physicalVecInner B b p q := by
  simp only [physicalVecInner, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, eval_smul_mvPoly, mul_assoc]

/-- Scalar polynomial space `P_k(T)` on physical simplex `T = affineSimplex B b`, equipped with
the genuine Lebesgue $L^2(T)$ inner product. -/
@[ext]
structure PhysicalSimplexPolyScalar {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (k : ℕ) where
  /-- Underlying multivariate polynomial of total degree at most `k`. -/
  poly : MvPolynomial.restrictTotalDegree (Fin d) ℝ k

namespace PhysicalSimplexPolyScalar

section Instances

variable {d : ℕ} (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  (b : Fin d → ℝ) (k : ℕ)

instance instZero : Zero (PhysicalSimplexPolyScalar B b k) := ⟨⟨0⟩⟩
instance instAdd : Add (PhysicalSimplexPolyScalar B b k) := ⟨fun u v ↦ ⟨u.poly + v.poly⟩⟩
instance instNeg : Neg (PhysicalSimplexPolyScalar B b k) := ⟨fun u ↦ ⟨-u.poly⟩⟩
instance instSub : Sub (PhysicalSimplexPolyScalar B b k) := ⟨fun u v ↦ ⟨u.poly - v.poly⟩⟩
instance instSMulReal : SMul ℝ (PhysicalSimplexPolyScalar B b k) :=
  ⟨fun c u ↦ ⟨c • u.poly⟩⟩

instance instAddCommGroup : AddCommGroup (PhysicalSimplexPolyScalar B b k) where
  add_assoc u v w := PhysicalSimplexPolyScalar.ext (add_assoc u.poly v.poly w.poly)
  zero_add u := PhysicalSimplexPolyScalar.ext (zero_add u.poly)
  add_zero u := PhysicalSimplexPolyScalar.ext (add_zero u.poly)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := PhysicalSimplexPolyScalar.ext (neg_add_cancel u.poly)
  add_comm u v := PhysicalSimplexPolyScalar.ext (add_comm u.poly v.poly)
  sub_eq_add_neg u v := PhysicalSimplexPolyScalar.ext (sub_eq_add_neg u.poly v.poly)

instance instModule : Module ℝ (PhysicalSimplexPolyScalar B b k) where
  one_smul u := PhysicalSimplexPolyScalar.ext (one_smul ℝ u.poly)
  mul_smul c₁ c₂ u := PhysicalSimplexPolyScalar.ext (mul_smul c₁ c₂ u.poly)
  smul_zero c := PhysicalSimplexPolyScalar.ext (smul_zero c)
  smul_add c u v := PhysicalSimplexPolyScalar.ext (smul_add c u.poly v.poly)
  add_smul c₁ c₂ u := PhysicalSimplexPolyScalar.ext (add_smul c₁ c₂ u.poly)
  zero_smul u := PhysicalSimplexPolyScalar.ext (zero_smul ℝ u.poly)

@[simp] theorem poly_zero : (0 : PhysicalSimplexPolyScalar B b k).poly = 0 := by rfl
@[simp] theorem poly_add (u v : PhysicalSimplexPolyScalar B b k) :
    (u + v).poly = u.poly + v.poly := by rfl
@[simp] theorem poly_smul (c : ℝ) (u : PhysicalSimplexPolyScalar B b k) :
    (c • u).poly = c • u.poly := by rfl

instance instFiniteDimensional : FiniteDimensional ℝ (PhysicalSimplexPolyScalar B b k) := by
  have : FiniteDimensional ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ k) :=
    (MvPolynomial.basisRestrictTotalDegree (Fin d) ℝ k).finiteDimensional_of_finite
  let e : PhysicalSimplexPolyScalar B b k ≃ₗ[ℝ]
      MvPolynomial.restrictTotalDegree (Fin d) ℝ k :=
    { toFun := fun p ↦ p.poly
      invFun := fun p ↦ ⟨p⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.symm.finiteDimensional

/-- Pre-Hilbert core on `PhysicalSimplexPolyScalar B b k` induced by `physicalScalarInner`. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℝ (PhysicalSimplexPolyScalar B b k) where
  inner u v := physicalScalarInner B b u.poly.1 v.poly.1
  conj_inner_symm u v := by
    simpa only [RCLike.conj_to_real] using physicalScalarInner_comm B b v.poly.1 u.poly.1
  re_inner_nonneg u := by
    simpa only [RCLike.re_to_real] using physicalScalarInner_self_nonneg B b u.poly.1
  definite u hu := by
    rw [physicalScalarInner_self_eq_zero_iff] at hu
    exact PhysicalSimplexPolyScalar.ext (Subtype.ext hu)
  add_left u v w := physicalScalarInner_add_left B b u.poly.1 v.poly.1 w.poly.1
  smul_left u v c := by
    change physicalScalarInner B b (c • u.poly).1 v.poly.1 = _
    rw [Submodule.coe_smul]
    simpa only [RCLike.conj_to_real] using
      physicalScalarInner_smul_left B b c u.poly.1 v.poly.1

instance instNormedAddCommGroup : NormedAddCommGroup (PhysicalSimplexPolyScalar B b k) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := core B b k)

instance instInnerProductSpace : InnerProductSpace ℝ (PhysicalSimplexPolyScalar B b k) :=
  InnerProductSpace.ofCore (core B b k).toCore

theorem inner_eq (u v : PhysicalSimplexPolyScalar B b k) :
    ⟪u, v⟫_ℝ = physicalScalarInner B b u.poly.1 v.poly.1 := by rfl

end Instances

end PhysicalSimplexPolyScalar

/-- Vector polynomial space `[P_{k+1}(T)]^d` on physical simplex `T = affineSimplex B b`,
equipped with the genuine Lebesgue $L^2(T)$ inner product. -/
@[ext]
structure PhysicalSimplexPolyVec {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (k : ℕ) where
  /-- Componentwise polynomials of total degree at most `k + 1`. -/
  coeff : Fin d → MvPolynomial.restrictTotalDegree (Fin d) ℝ (k + 1)

namespace PhysicalSimplexPolyVec

/-- Underlying vector of multivariate polynomials `Fin d → MvPolynomial (Fin d) ℝ`. -/
def toPolyVec {d : ℕ} {B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {b : Fin d → ℝ} {k : ℕ} (u : PhysicalSimplexPolyVec B b k) :
    Fin d → MvPolynomial (Fin d) ℝ :=
  fun i ↦ (u.coeff i).1

section Instances

variable {d : ℕ} (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  (b : Fin d → ℝ) (k : ℕ)

instance instZero : Zero (PhysicalSimplexPolyVec B b k) := ⟨⟨0⟩⟩
instance instAdd : Add (PhysicalSimplexPolyVec B b k) := ⟨fun u v ↦ ⟨u.coeff + v.coeff⟩⟩
instance instNeg : Neg (PhysicalSimplexPolyVec B b k) := ⟨fun u ↦ ⟨-u.coeff⟩⟩
instance instSub : Sub (PhysicalSimplexPolyVec B b k) := ⟨fun u v ↦ ⟨u.coeff - v.coeff⟩⟩
instance instSMulReal : SMul ℝ (PhysicalSimplexPolyVec B b k) :=
  ⟨fun c u ↦ ⟨c • u.coeff⟩⟩

instance instAddCommGroup : AddCommGroup (PhysicalSimplexPolyVec B b k) where
  add_assoc u v w := PhysicalSimplexPolyVec.ext (add_assoc u.coeff v.coeff w.coeff)
  zero_add u := PhysicalSimplexPolyVec.ext (zero_add u.coeff)
  add_zero u := PhysicalSimplexPolyVec.ext (add_zero u.coeff)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := PhysicalSimplexPolyVec.ext (neg_add_cancel u.coeff)
  add_comm u v := PhysicalSimplexPolyVec.ext (add_comm u.coeff v.coeff)
  sub_eq_add_neg u v := PhysicalSimplexPolyVec.ext (sub_eq_add_neg u.coeff v.coeff)

instance instModule : Module ℝ (PhysicalSimplexPolyVec B b k) where
  one_smul u := PhysicalSimplexPolyVec.ext (one_smul ℝ u.coeff)
  mul_smul c₁ c₂ u := PhysicalSimplexPolyVec.ext (mul_smul c₁ c₂ u.coeff)
  smul_zero c := PhysicalSimplexPolyVec.ext (smul_zero c)
  smul_add c u v := PhysicalSimplexPolyVec.ext (smul_add c u.coeff v.coeff)
  add_smul c₁ c₂ u := PhysicalSimplexPolyVec.ext (add_smul c₁ c₂ u.coeff)
  zero_smul u := PhysicalSimplexPolyVec.ext (zero_smul ℝ u.coeff)

@[simp] theorem toPolyVec_zero : (0 : PhysicalSimplexPolyVec B b k).toPolyVec = 0 := by rfl
@[simp] theorem toPolyVec_add (u v : PhysicalSimplexPolyVec B b k) :
    (u + v).toPolyVec = u.toPolyVec + v.toPolyVec := by rfl
@[simp] theorem toPolyVec_smul (c : ℝ) (u : PhysicalSimplexPolyVec B b k) :
    (c • u).toPolyVec = c • u.toPolyVec := by rfl
theorem toPolyVec_apply (u : PhysicalSimplexPolyVec B b k) (i : Fin d) :
    u.toPolyVec i = (u.coeff i).1 := by rfl

/-- Linear equivalence to `RefSimplexPolyVec d k` (via `toPolyVec` / `coeff`). -/
def toRefEquiv : PhysicalSimplexPolyVec B b k ≃ₗ[ℝ] RefSimplexPolyVec d k where
  toFun u := ⟨u.coeff⟩
  invFun v := ⟨v.coeff⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensional : FiniteDimensional ℝ (PhysicalSimplexPolyVec B b k) :=
  (toRefEquiv B b k).symm.finiteDimensional

/-- Pre-Hilbert core on `PhysicalSimplexPolyVec B b k` induced by `physicalVecInner`. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℝ (PhysicalSimplexPolyVec B b k) where
  inner u v := physicalVecInner B b u.toPolyVec v.toPolyVec
  conj_inner_symm u v := by
    simpa only [RCLike.conj_to_real] using physicalVecInner_comm B b v.toPolyVec u.toPolyVec
  re_inner_nonneg u := by
    simpa only [RCLike.re_to_real] using physicalVecInner_self_nonneg B b u.toPolyVec
  definite u hu := by
    rw [physicalVecInner_self_eq_zero_iff] at hu
    ext1; funext i; exact Subtype.ext (congrFun hu i)
  add_left u v w := physicalVecInner_add_left B b u.toPolyVec v.toPolyVec w.toPolyVec
  smul_left u v c := by
    rw [PhysicalSimplexPolyVec.toPolyVec_smul]
    simpa only [RCLike.conj_to_real] using
      physicalVecInner_smul_left B b c u.toPolyVec v.toPolyVec

instance instNormedAddCommGroup : NormedAddCommGroup (PhysicalSimplexPolyVec B b k) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := core B b k)

instance instInnerProductSpace : InnerProductSpace ℝ (PhysicalSimplexPolyVec B b k) :=
  InnerProductSpace.ofCore (core B b k).toCore

theorem inner_eq (u v : PhysicalSimplexPolyVec B b k) :
    ⟪u, v⟫_ℝ = physicalVecInner B b u.toPolyVec v.toPolyVec := by rfl

end Instances

end PhysicalSimplexPolyVec

/-- Linear pullback equivalence `u ↦ u ∘ F` from `PhysicalSimplexPolyVec B b k` to
`RefSimplexPolyVec d k`. -/
def pullbackVec {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (k : ℕ) :
    PhysicalSimplexPolyVec B b k ≃ₗ[ℝ] RefSimplexPolyVec d k where
  toFun u := ⟨fun i ↦ ⟨affinePullbackMvPoly B b (u.coeff i).1,
    affinePullbackMvPoly_mem_restrictTotalDegree B b (u.coeff i).2⟩⟩
  invFun v := ⟨fun i ↦ ⟨affinePullbackMvPoly B.symm (affineSimplexInvShift B b) (v.coeff i).1,
    affinePullbackMvPoly_mem_restrictTotalDegree B.symm (affineSimplexInvShift B b)
      (v.coeff i).2⟩⟩
  left_inv u := by
    ext1; funext i; apply Subtype.ext
    exact affinePullbackMvPoly_comp_inv B b (u.coeff i).1
  right_inv v := by
    ext1; funext i; apply Subtype.ext
    exact affinePullbackMvPoly_inv_comp B b (v.coeff i).1
  map_add' u₁ u₂ := by
    ext1; funext i; apply Subtype.ext
    exact map_add (affinePullbackMvPoly B b) _ _
  map_smul' c u := by
    ext1; funext i; apply Subtype.ext
    exact map_smul (affinePullbackMvPoly B b) c _

/-- Contravariant/scalar pushforward `pullbackVec.symm` from `RefSimplexPolyVec d k` to
`PhysicalSimplexPolyVec B b k`. -/
abbrev pushforwardVec {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (k : ℕ) :
    RefSimplexPolyVec d k ≃ₗ[ℝ] PhysicalSimplexPolyVec B b k :=
  (pullbackVec B b k).symm

theorem pullbackVec_pushforwardVec {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (k : ℕ) (v : RefSimplexPolyVec d k) :
    pullbackVec B b k (pushforwardVec B b k v) = v :=
  (pullbackVec B b k).apply_symm_apply v

theorem physicalVec_inner_eq_det_mul {d k : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (u v : PhysicalSimplexPolyVec B b k) :
    ⟪u, v⟫_ℝ =
      |LinearMap.det (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| *
        ⟪pullbackVec B b k u, pullbackVec B b k v⟫_ℝ := by
  rw [PhysicalSimplexPolyVec.inner_eq, RefSimplexPolyVec.inner_eq]
  have hpb : ∀ x : PhysicalSimplexPolyVec B b k,
      (pullbackVec B b k x).toPolyVec = fun i ↦ affinePullbackMvPoly B b (x.toPolyVec i) := by
    intro x
    funext i
    rw [RefSimplexPolyVec.toPolyVec_apply, PhysicalSimplexPolyVec.toPolyVec_apply]
    rfl
  rw [hpb u, hpb v]
  exact physicalVecInner_eq_det_mul B b u.toPolyVec v.toPolyVec

theorem norm_sq_physicalVec_eq_det_mul {d k : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (u : PhysicalSimplexPolyVec B b k) :
    ‖u‖ ^ 2 =
      |LinearMap.det (B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| *
        ‖pullbackVec B b k u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq (pullbackVec B b k u)]
  exact physicalVec_inner_eq_det_mul B b u u

/-- Exact physical gradient operator `PhysicalSimplexPolyScalar B b k →ₗ[ℝ]
PhysicalSimplexPolyVec B b k`. -/
def physSimplexGrad {d k : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) :
    PhysicalSimplexPolyScalar B b k →ₗ[ℝ] PhysicalSimplexPolyVec B b k where
  toFun p := ⟨fun i ↦ ⟨polyGrad p.poly.1 i,
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      (FiniteElement.mem_localBDMSpace_iff.mp
        (polyGrad_mem_localBDMSpace_of_mem_restrictTotalDegree p.poly.2) i)⟩⟩
  map_add' _ _ := by
    ext1; funext i; apply Subtype.ext; change polyGrad (_ + _) i = _; rw [map_add]; rfl
  map_smul' c _ := by
    ext1; funext i; apply Subtype.ext; change polyGrad (_ • _) i = _; rw [map_smul]; rfl

theorem physSimplexGrad_toPolyVec {d k : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p : PhysicalSimplexPolyScalar B b k) (i : Fin d) :
    (physSimplexGrad B b p).toPolyVec i = polyGrad p.poly.1 i := by rfl

theorem pullbackVec_toPolyVec_apply {d k : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (u : PhysicalSimplexPolyVec B b k) (i : Fin d) :
    (pullbackVec B b k u).toPolyVec i = affinePullbackMvPoly B b (u.toPolyVec i) := by
  rw [RefSimplexPolyVec.toPolyVec_apply, PhysicalSimplexPolyVec.toPolyVec_apply]
  rfl

theorem refPolyVecLinearEquiv_bTranspose_pullback_physSimplexGrad {d k : ℕ}
    (B : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : Fin d → ℝ) (p : PhysicalSimplexPolyScalar B b k) :
    (refPolyVecLinearEquiv (bTransposeEquiv B)
        (pullbackVec B b k (physSimplexGrad B b p))).toPolyVec =
      polyGrad (affinePullbackMvPoly B b p.poly.1) := by
  have h1 : pullbackVec B b k (physSimplexGrad B b p) =
      ⟨fun i ↦ ⟨affinePullbackMvPoly B b (polyGrad p.poly.1 i),
        affinePullbackMvPoly_mem_restrictTotalDegree B b
          ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
            (FiniteElement.mem_localBDMSpace_iff.mp
              (polyGrad_mem_localBDMSpace_of_mem_restrictTotalDegree p.poly.2) i))⟩⟩ := rfl
  rw [h1, refPolyVecLinearEquiv_bTranspose_pullback B b p.poly.2]
  funext i
  rw [RefSimplexPolyVec.toPolyVec_apply]

end Papers.arxiv_2407_19382
