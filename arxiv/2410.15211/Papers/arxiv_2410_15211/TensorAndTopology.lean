module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, "Vector Fourier analysis on
   compact groups and Assiamoua spaces", arXiv:2410.15211 (v1), https://arxiv.org/abs/2410.15211v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Papers.arxiv_2410_15211.Basic
public import Papers.arxiv_2410_15211.ScalarFourier
public import TauCeti.Analysis.Normed.Module.TensorProduct.InjectiveSeminorm
public import TauCeti.Analysis.Normed.Module.TensorProduct.ProjectiveSeminorm

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Projective Tensor Realization and Topological Properties of Assiamoua Spaces

This module formalizes under standard Lean axioms Sections 5 and 6 of Yaogan Mensah's paper
*Vector Fourier analysis on compact groups and Assiamoua spaces*, constructing the projective
tensor-product realization $\mathfrak{B}_p(\widehat{G}, A)$ of the Assiamoua spaces
$\mathscr{S}_p(\widehat{G}, A)$ and establishing their completeness, Hilbert structure at $p = 2$,
and continuous dual spaces for $1 \le p < \infty$.

## Main declarations

* `Papers.arxiv_2410_15211.ConjHilbert`: the conjugate complex normed / inner-product space
  $\overline{H}$ associated to `H`, with scalar multiplication $c \cdot x = \overline{c} x$ and
  reversed inner product $\langle x, y \rangle_{\overline{H}} = \langle y, x \rangle_H$.
* `Papers.arxiv_2410_15211.TensorCarrier`, `sesqEquivBilinear`, `bilinearEquivTensorCLM`,
  `sesqEquivTensorCLM`, `norm_tensorCLM_eq_sSup`: the finite-dimensional projective tensor carrier
  $H_\sigma \widehat{\otimes}_\pi \overline{H}_\sigma$, its isometric equivalences with bounded
  sesquilinear/bilinear maps, and its pure-tensor unit-ball norm identity.
* `Papers.arxiv_2410_15211.tensorFourier`, `tensorFourier_tmul`, `TensorAssiamouaSpace`,
  `assiamouaEquivTensorAssiamoua`: the projective-tensor Fourier transform,
  $\mathfrak{B}_p(\widehat{G}, A)$ ($1 \le p \le \infty$), and the linear isometry
  $\mathscr{S}_p(\widehat{G}, A) \simeq \mathfrak{B}_p(\widehat{G}, A)$.
* `Papers.arxiv_2410_15211.completeSpace_assiamouaSpace`,
  `completeSpace_assiamouaZeroSpace`, `completeSpace_tensorAssiamouaSpace`: Banach-space
  completeness of $\mathscr{S}_p$, $\mathscr{S}_0$, and $\mathfrak{B}_p$.
* `Papers.arxiv_2410_15211.instInnerProductSpaceAssiamouaSpaceTwo`, `inner_assiamouaSpace_two`:
  the Hilbert-space structure on $\mathscr{S}_2(\widehat{G}, A)$ and its inner-product series.
* `Papers.arxiv_2410_15211.assiamouaDualMap`, `assiamouaDualEquiv`, `assiamouaOneDualEquiv`,
  `assiamouaDualOneAbelianEquiv`, `not_isometry_assiamouaDualMap_one_perm3`: the duality pairing
  for $1 \le p < \infty$, the sharp isometry $\mathscr{S}_q(\widehat{G}, A^*) \simeq
  (\mathscr{S}_p(\widehat{G}, A))^*$ ($1 < p < \infty$), the $p = 1$ coordinate-$\ell^\infty$
  dual, abelian exactness at $p = 1$, and the $S_3$ non-isometry counterexample at $p = 1$.

## Source correspondence

* Section 5 (lines 165–199), Equation (2): `ConjHilbert`, `TensorCarrier`,
  `finiteDimensional_tensorCarrier`, `finrank_tensorCarrier`, `completeSpace_tensorCarrier`,
  `sesqEquivBilinear`, `bilinearEquivTensorCLM`, `sesqEquivTensorCLM`, `norm_tensorCLM_eq_sSup`,
  `tensorFourier`, `tensorFourier_tmul`, `TensorAssiamouaAmbient`, `MemTensorAssiamoua`,
  `TensorAssiamouaSpace`, `assiamouaEquivTensorAssiamoua`.
* Section 6, Theorem 6.1 (lines 202–205): `completeSpace_assiamouaSpace`,
  `completeSpace_assiamouaZeroSpace`, `completeSpace_tensorAssiamouaSpace`.
* Section 6, Theorem 6.2 & Eq. (3) (lines 207–213): `instInnerProductSpaceAssiamouaSpaceTwo`,
  `summable_inner_assiamouaSpace_two`, `inner_assiamouaSpace_two`.
* Section 6, Theorem 6.3 (`\label{dual}`, lines 215–224): `assiamouaDualMap`,
  `summable_assiamouaDualMap`, `assiamouaDualMap_apply`, `norm_assiamouaDualMap_le`,
  `assiamouaDualMap_injective`, `assiamouaDualEquiv`, `assiamouaOneDualEquiv`,
  `assiamouaDualOneAbelianEquiv`.

## Formalization Notes

* Section 6, Theorem 6.3 (`\label{dual}`, lines 215–224 of `arXiv:2410.15211v1`): the paper states
  for all $1 \le p < \infty$ (including $p = 1, q = \infty$) that
  $T : \mathscr{S}_q(\widehat{G}, A^*) \to (\mathscr{S}_p(\widehat{G}, A))^*$ is a surjective
  linear isometry. This holds for $1 < p < \infty$ (`assiamouaDualEquiv`) and for $p = 1$ when
  $G$ is commutative (`assiamouaDualOneAbelianEquiv`). For general compact groups at $p = 1$, $T$
  is an injective contraction (`norm_assiamouaDualMap_le`, `assiamouaDualMap_injective`), while
  the isometric dual of $\mathscr{S}_1(\widehat{G}, A)$ is $\ell^\infty(\{(\sigma, j, i)\}, A^*)$
  (`assiamouaOneDualEquiv`). On $G = S_3$ (`Equiv.Perm (Fin 3)`, discrete) and $A = \mathbb{C}$,
  `exists_counterexample_assiamouaDualMap_one_perm3` and `not_isometry_assiamouaDualMap_one_perm3`
  exhibit $\theta \in \mathscr{S}_\infty(\widehat{S_3}, \mathbb{C}^*)$ with $\|T\theta\| = 1$ and
  $\sqrt{2} \le \|\theta\|$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal TensorProduct

namespace Papers.arxiv_2410_15211

/-! ### Conjugate complex normed and inner-product space -/

section ConjHilbert

/-- The conjugate complex space $\overline{H}$ associated to `H`, with the same additive group
and norm and conjugate scalar multiplication `(c : ℂ) • x = ⟨(starRingEnd ℂ c) • x.ofConj⟩`. -/
@[ext] structure ConjHilbert (H : Type*) where
  /-- Wrap `x : H` in `ConjHilbert H`. -/
  toConj ::
  /-- Unwrap `ConjHilbert H` back to `H`. -/
  ofConj : H

@[simp] lemma ConjHilbert.ofConj_toConj {H : Type*} (x : H) :
    (ConjHilbert.toConj x).ofConj = x := rfl
@[simp] lemma ConjHilbert.toConj_ofConj {H : Type*} (x : ConjHilbert H) :
    ConjHilbert.toConj x.ofConj = x := rfl

section ConjHilbertNormed

variable {H : Type*} [NormedAddCommGroup H]

instance instZeroConjHilbert : Zero (ConjHilbert H) := ⟨⟨0⟩⟩
instance instAddConjHilbert : Add (ConjHilbert H) := ⟨fun x y ↦ ⟨x.ofConj + y.ofConj⟩⟩
instance instNegConjHilbert : Neg (ConjHilbert H) := ⟨fun x ↦ ⟨-x.ofConj⟩⟩
instance instSubConjHilbert : Sub (ConjHilbert H) := ⟨fun x y ↦ ⟨x.ofConj - y.ofConj⟩⟩

instance instAddCommGroupConjHilbert : AddCommGroup (ConjHilbert H) where
  add_assoc x y z := ConjHilbert.ext (add_assoc x.ofConj y.ofConj z.ofConj)
  zero_add x := ConjHilbert.ext (zero_add x.ofConj)
  add_zero x := ConjHilbert.ext (add_zero x.ofConj)
  add_comm x y := ConjHilbert.ext (add_comm x.ofConj y.ofConj)
  neg_add_cancel x := ConjHilbert.ext (neg_add_cancel x.ofConj)
  sub_eq_add_neg x y := ConjHilbert.ext (sub_eq_add_neg x.ofConj y.ofConj)
  nsmul := nsmulRec; zsmul := zsmulRec

/-- Unwrapping `0`, `+`, `-`, and `-` in `ConjHilbert H`. -/
@[simp, grind =] lemma ConjHilbert.ofConj_zero : (0 : ConjHilbert H).ofConj = 0 := rfl
@[simp, grind =] lemma ConjHilbert.ofConj_add (x y : ConjHilbert H) :
    (x + y).ofConj = x.ofConj + y.ofConj := rfl
@[simp, grind =] lemma ConjHilbert.ofConj_neg (x : ConjHilbert H) : (-x).ofConj = -x.ofConj := rfl
@[simp, grind =] lemma ConjHilbert.ofConj_sub (x y : ConjHilbert H) :
    (x - y).ofConj = x.ofConj - y.ofConj := rfl

noncomputable instance instNormedAddCommGroupConjHilbert : NormedAddCommGroup (ConjHilbert H) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun x := ‖x.ofConj‖, map_zero' := norm_zero
      add_le' := fun x y ↦ norm_add_le x.ofConj y.ofConj
      neg' := fun x ↦ norm_neg x.ofConj
      eq_zero_of_map_eq_zero' := fun _ hx ↦ ConjHilbert.ext (norm_eq_zero.mp hx) }

/-- The norm of `x : ConjHilbert H` equals `‖x.ofConj‖`. -/
@[simp, grind =] theorem norm_conjHilbert (x : ConjHilbert H) : ‖x‖ = ‖x.ofConj‖ := rfl
/-- The norm of `ConjHilbert.toConj x` equals `‖x‖`. -/
@[simp, grind =] theorem norm_toConj (x : H) : ‖ConjHilbert.toConj x‖ = ‖x‖ := rfl

instance instCompleteSpaceConjHilbert [CompleteSpace H] : CompleteSpace (ConjHilbert H) :=
  let e : ConjHilbert H ≃+ H :=
    { toFun := ConjHilbert.ofConj, invFun := ConjHilbert.toConj,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  (completeSpace_congr (e := e.toEquiv)
    (AddMonoidHomClass.isometry_of_norm e fun _ ↦ rfl).isUniformEmbedding).mpr inferInstance

end ConjHilbertNormed

section ConjHilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

instance instSMulComplexConjHilbert : SMul ℂ (ConjHilbert H) :=
  ⟨fun c x ↦ ⟨(starRingEnd ℂ c) • x.ofConj⟩⟩

/-- Unwrapping a complex scalar multiple in `ConjHilbert H`. -/
@[simp, grind =] lemma ConjHilbert.ofConj_smul (c : ℂ) (x : ConjHilbert H) :
    (c • x).ofConj = (starRingEnd ℂ c) • x.ofConj := rfl
/-- Wrapping a scalar multiple into `ConjHilbert H` conjugates the scalar. -/
@[simp, grind =] lemma ConjHilbert.toConj_smul (c : ℂ) (x : H) :
    ConjHilbert.toConj (c • x) = (starRingEnd ℂ c) • ConjHilbert.toConj x := by ext; simp

instance instModuleComplexConjHilbert : Module ℂ (ConjHilbert H) where
  one_smul x := ConjHilbert.ext (by simp)
  mul_smul a b x := ConjHilbert.ext (by simp [mul_smul])
  smul_zero a := ConjHilbert.ext (by simp)
  smul_add a x y := ConjHilbert.ext (by simp [smul_add])
  add_smul a b x := ConjHilbert.ext (by simp [add_smul])
  zero_smul x := ConjHilbert.ext (by simp)

noncomputable instance instNormedSpaceComplexConjHilbert : NormedSpace ℂ (ConjHilbert H) where
  norm_smul_le c x := by
    simp only [norm_conjHilbert, ConjHilbert.ofConj_smul, norm_smul, Complex.norm_conj]
    exact le_rfl

private noncomputable def conjBasis {ι : Type*} (b : Module.Basis ι ℂ H) :
    Module.Basis ι ℂ (ConjHilbert H) :=
  Module.Basis.ofRepr
    { toFun x := (b.repr x.ofConj).mapRange (starRingEnd ℂ) (map_zero _)
      invFun f := ⟨b.repr.symm (f.mapRange (starRingEnd ℂ) (map_zero _))⟩
      map_add' x y := by ext i; simp [map_add]
      map_smul' c x := by
        ext i; simp only [ConjHilbert.ofConj_smul, map_smul, Finsupp.coe_smul, Pi.smul_apply,
          Finsupp.mapRange_apply, smul_eq_mul, map_mul, RingHom.id_apply, Complex.conj_conj]
      left_inv x := ConjHilbert.ext (by
        have h : ((b.repr x.ofConj).mapRange (starRingEnd ℂ) (map_zero _)).mapRange
            (starRingEnd ℂ) (map_zero _) = b.repr x.ofConj := by ext i; simp
        simp [h])
      right_inv f := by ext i; simp }

instance instFiniteDimensionalConjHilbert [FiniteDimensional ℂ H] :
    FiniteDimensional ℂ (ConjHilbert H) :=
  Module.Finite.of_basis (conjBasis (Module.finBasis ℂ H))

/-- The complex dimension of `ConjHilbert H` equals that of `H`. -/
theorem finrank_conjHilbert : Module.finrank ℂ (ConjHilbert H) = Module.finrank ℂ H := by
  let j : ConjHilbert H →+ H :=
    { toFun := ConjHilbert.ofConj, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let j' : H →+ ConjHilbert H :=
    { toFun := ConjHilbert.toConj, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hle₁ : Module.rank ℂ (ConjHilbert H) ≤ Module.rank ℂ H := by
    simpa using lift_rank_le_of_injective_injectiveₛ (starRingEnd ℂ) j (RingHom.injective _)
      (fun _ _ h ↦ ConjHilbert.ext h) fun c x ↦ by simp [j]
  have hle₂ : Module.rank ℂ H ≤ Module.rank ℂ (ConjHilbert H) := by
    simpa using lift_rank_le_of_injective_injectiveₛ (starRingEnd ℂ) j' (RingHom.injective _)
      (fun _ _ h ↦ congrArg ConjHilbert.ofConj h) fun c x ↦ by simp [j']
  simp [Module.finrank, le_antisymm hle₁ hle₂]

/-- The canonical conjugate-linear isometric equivalence `ConjHilbert H ≃ₗᵢ⋆[ℂ] H`. -/
noncomputable def conjEquiv : ConjHilbert H ≃ₗᵢ⋆[ℂ] H where
  toFun := ConjHilbert.ofConj; invFun := ConjHilbert.toConj
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
  map_smul' _ _ := by simp
  norm_map' _ := rfl

end ConjHilbertSpace

section ConjHilbertInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable instance instInnerProductSpaceConjHilbert : InnerProductSpace ℂ (ConjHilbert H) where
  toNormedSpace := instNormedSpaceComplexConjHilbert
  inner x y := ⟪y.ofConj, x.ofConj⟫_ℂ
  norm_sq_eq_re_inner x := by rw [norm_conjHilbert]; exact InnerProductSpace.norm_sq_eq_re_inner _
  conj_inner_symm x y := inner_conj_symm y.ofConj x.ofConj
  add_left x y z := inner_add_right z.ofConj x.ofConj y.ofConj
  smul_left x y c := inner_smul_right y.ofConj x.ofConj (starRingEnd ℂ c)

/-- The inner product on `ConjHilbert H` reverses the arguments of the inner product on `H`. -/
@[simp, grind =] theorem inner_conjHilbert (x y : ConjHilbert H) :
    ⟪x, y⟫_ℂ = ⟪y.ofConj, x.ofConj⟫_ℂ := rfl

end ConjHilbertInner

end ConjHilbert

/-! ### Projective tensor carriers and isometric linearization -/

section TensorCarriers

variable {G H A : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- The projective tensor product carrier $H_\sigma \widehat{\otimes}_\pi \overline{H}_\sigma$
associated to `σ : UnitaryDual G`. -/
abbrev TensorCarrier (σ : UnitaryDual G) : Type :=
  TauCeti.ProjectiveTensor ℂ (repSpace σ) (ConjHilbert (repSpace σ))

/-- Every projective tensor carrier `TensorCarrier σ` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_tensorCarrier (σ : UnitaryDual G) :
    FiniteDimensional ℂ (TensorCarrier σ) := by
  let b : Module.Basis (Fin (repDimNat σ)) ℂ (repSpace σ) := (repBasis σ).toBasis
  exact Module.Finite.of_basis
    ((b.tensorProduct (conjBasis b)).map (TauCeti.ProjectiveTensor.linearEquiv ℂ _ _).symm)

/-- The complex dimension of `TensorCarrier σ` is $d_\sigma^2$. -/
theorem finrank_tensorCarrier (σ : UnitaryDual G) :
    Module.finrank ℂ (TensorCarrier σ) = repDimNat σ ^ 2 := by
  rw [(TauCeti.ProjectiveTensor.linearEquiv ℂ (repSpace σ)
      (ConjHilbert (repSpace σ))).finrank_eq,
    Module.finrank_tensorProduct, finrank_conjHilbert, finrank_euclideanSpace_fin, sq]

/-- Every projective tensor carrier `TensorCarrier σ` is complete. -/
theorem completeSpace_tensorCarrier (σ : UnitaryDual G) : CompleteSpace (TensorCarrier σ) := by
  have _ := finiteDimensional_tensorCarrier σ; exact FiniteDimensional.completeSpace ℂ
    (TensorCarrier σ)

/-- Linear isometric equivalence between bounded sesquilinear maps `SesqMap H A` and bounded
bilinear maps `H →L[ℂ] (ConjHilbert H →L[ℂ] A)`. -/
noncomputable def sesqEquivBilinear :
    SesqMap H A ≃ₗᵢ[ℂ] (H →L[ℂ] (ConjHilbert H →L[ℂ] A)) :=
  LinearIsometryEquiv.ofBounds
    { toFun ψ := LinearMap.mkContinuous
        { toFun ξ := LinearMap.mkContinuous
            { toFun := fun η ↦ ψ ξ η.ofConj
              map_add' := fun η₁ η₂ ↦ map_add (ψ ξ) η₁.ofConj η₂.ofConj
              map_smul' := fun c η ↦ by
                change ψ ξ ((starRingEnd ℂ c) • η.ofConj) = c • ψ ξ η.ofConj
                rw [map_smulₛₗ, Complex.conj_conj] }
            ‖ψ ξ‖ fun η ↦ by simpa using (ψ ξ).le_opNorm η.ofConj
          map_add' := fun _ _ ↦ by ext η; simp [LinearMap.mkContinuous_apply]
          map_smul' := fun _ _ ↦ by ext η; simp [LinearMap.mkContinuous_apply] }
        ‖ψ‖ fun ξ ↦ (LinearMap.mkContinuous_norm_le _ (norm_nonneg (ψ ξ))
          fun η ↦ by simpa using (ψ ξ).le_opNorm η.ofConj).trans (ψ.le_opNorm ξ)
      map_add' := fun _ _ ↦ by ext ξ η; rfl, map_smul' := fun _ _ ↦ by ext ξ η; rfl
      invFun B := LinearMap.mkContinuous
        { toFun := fun ξ ↦ LinearMap.mkContinuous
            { toFun := fun η ↦ B ξ ⟨η⟩
              map_add' := fun η₁ η₂ ↦ map_add (B ξ) ⟨η₁⟩ ⟨η₂⟩
              map_smul' := fun c η ↦ by
                change B ξ (ConjHilbert.toConj (c • η)) = (starRingEnd ℂ c) • B ξ ⟨η⟩
                rw [ConjHilbert.toConj_smul, map_smul] }
            ‖B ξ‖ fun η ↦ by simpa using (B ξ).le_opNorm ⟨η⟩
          map_add' := fun _ _ ↦ by ext η; simp [LinearMap.mkContinuous_apply]
          map_smul' := fun _ _ ↦ by ext η; simp [LinearMap.mkContinuous_apply] }
        ‖B‖ fun ξ ↦ (LinearMap.mkContinuous_norm_le _ (norm_nonneg (B ξ))
          fun η ↦ by simpa using (B ξ).le_opNorm ⟨η⟩).trans (B.le_opNorm ξ)
      left_inv := fun _ ↦ by ext ξ η; rfl, right_inv := fun _ ↦ by ext ξ η; rfl }
    (fun ψ ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun ξ ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg ψ) (norm_nonneg ξ)) fun η ↦ by
        simpa [mul_assoc] using norm_sesqMap_apply_le ψ ξ η.ofConj)
    (fun B ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun ξ ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg ξ)) fun η ↦ by
        simpa [mul_assoc] using ((B ξ).le_opNorm ⟨η⟩).trans
          (mul_le_mul_of_nonneg_right (B.le_opNorm ξ) (norm_nonneg η)))

/-- Pointwise evaluation of `sesqEquivBilinear`. -/
@[simp, grind =] theorem sesqEquivBilinear_apply (ψ : SesqMap H A) (ξ : H) (η : ConjHilbert H) :
    sesqEquivBilinear ψ ξ η = ψ ξ η.ofConj := by rw [sesqEquivBilinear]; rfl
/-- Pointwise evaluation of `sesqEquivBilinear.symm`. -/
@[simp, grind =] theorem sesqEquivBilinear_symm_apply (B : H →L[ℂ] (ConjHilbert H →L[ℂ] A))
    (ξ η : H) : sesqEquivBilinear.symm B ξ η = B ξ ⟨η⟩ := by rw [sesqEquivBilinear]; rfl

/-- Linear isometric equivalence `(H →L[ℂ] (ConjHilbert H →L[ℂ] A)) ≃ₗᵢ[ℂ]
(TauCeti.ProjectiveTensor ℂ H (ConjHilbert H) →L[ℂ] A)`. -/
noncomputable def bilinearEquivTensorCLM :
    (H →L[ℂ] (ConjHilbert H →L[ℂ] A)) ≃ₗᵢ[ℂ]
      (TauCeti.ProjectiveTensor ℂ H (ConjHilbert H) →L[ℂ] A) :=
  TauCeti.ProjectiveTensor.liftIsometry ℂ H (ConjHilbert H) A

/-- Evaluation of `bilinearEquivTensorCLM` on projective pure tensors `⟨ξ ⊗ₜ η⟩`. -/
@[simp, grind =] theorem bilinearEquivTensorCLM_mk_tmul
    (B : H →L[ℂ] (ConjHilbert H →L[ℂ] A)) (ξ : H) (η : ConjHilbert H) :
    bilinearEquivTensorCLM B ⟨ξ ⊗ₜ[ℂ] η⟩ = B ξ η := by
  rw [bilinearEquivTensorCLM, TauCeti.ProjectiveTensor.liftIsometry_apply_tmul]

/-- Evaluation of `bilinearEquivTensorCLM` on pure projective tensors. -/
theorem bilinearEquivTensorCLM_tmul
    (B : H →L[ℂ] (ConjHilbert H →L[ℂ] A)) (ξ : H) (η : ConjHilbert H) :
    bilinearEquivTensorCLM B (TauCeti.ProjectiveTensor.tmulL ℂ H (ConjHilbert H) ξ η) =
      B ξ η := by
  rw [TauCeti.ProjectiveTensor.tmulL_apply, bilinearEquivTensorCLM_mk_tmul]

/-- Linear isometric equivalence `SesqMap H A ≃ₗᵢ[ℂ]
(TauCeti.ProjectiveTensor ℂ H (ConjHilbert H) →L[ℂ] A)`. -/
noncomputable def sesqEquivTensorCLM :
    SesqMap H A ≃ₗᵢ[ℂ] (TauCeti.ProjectiveTensor ℂ H (ConjHilbert H) →L[ℂ] A) :=
  sesqEquivBilinear.trans bilinearEquivTensorCLM

/-- Evaluation of `sesqEquivTensorCLM` on projective pure tensors `⟨ξ ⊗ₜ η⟩`. -/
@[simp, grind =] theorem sesqEquivTensorCLM_mk_tmul (ψ : SesqMap H A) (ξ : H) (η : ConjHilbert H) :
    sesqEquivTensorCLM ψ ⟨ξ ⊗ₜ[ℂ] η⟩ = ψ ξ η.ofConj := by
  rw [sesqEquivTensorCLM, LinearIsometryEquiv.trans_apply, bilinearEquivTensorCLM_mk_tmul,
    sesqEquivBilinear_apply]

/-- Evaluation of `sesqEquivTensorCLM` on pure projective tensors. -/
theorem sesqEquivTensorCLM_tmul (ψ : SesqMap H A) (ξ : H) (η : ConjHilbert H) :
    sesqEquivTensorCLM ψ (TauCeti.ProjectiveTensor.tmulL ℂ H (ConjHilbert H) ξ η) =
      ψ ξ η.ofConj := by
  rw [TauCeti.ProjectiveTensor.tmulL_apply, sesqEquivTensorCLM_mk_tmul]

/-- Evaluation of `sesqEquivTensorCLM.symm` recovers the underlying sesquilinear map on pure
projective tensors. -/
@[simp, grind =] theorem sesqEquivTensorCLM_symm_apply
    (Ψ : TauCeti.ProjectiveTensor ℂ H (ConjHilbert H) →L[ℂ] A) (ξ η : H) :
    sesqEquivTensorCLM.symm Ψ ξ η =
      Ψ (TauCeti.ProjectiveTensor.tmulL ℂ H (ConjHilbert H) ξ ⟨η⟩) := by
  have h : Ψ = sesqEquivTensorCLM (sesqEquivTensorCLM.symm Ψ) :=
    (sesqEquivTensorCLM.apply_symm_apply Ψ).symm
  conv_rhs => rw [h, sesqEquivTensorCLM_tmul, ConjHilbert.ofConj_toConj]

/-- The operator norm on `TauCeti.ProjectiveTensor ℂ H (ConjHilbert H) →L[ℂ] A` equals the
supremum of `‖Ψ (ξ ⊗ₜ η)‖` over the closed unit balls `‖ξ‖ ≤ 1` and `‖η‖ ≤ 1`. -/
theorem norm_tensorCLM_eq_sSup
    (Ψ : TauCeti.ProjectiveTensor ℂ H (ConjHilbert H) →L[ℂ] A) :
    ‖Ψ‖ = sSup {r : ℝ | ∃ (ξ : H) (η : ConjHilbert H), ‖ξ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧
      r = ‖Ψ (TauCeti.ProjectiveTensor.tmulL ℂ H (ConjHilbert H) ξ η)‖} := by
  rw [← (sesqEquivTensorCLM.symm : _ ≃ₗᵢ[ℂ] SesqMap H A).norm_map Ψ, norm_sesqMap_eq_sSup]
  congr 1; ext r; constructor
  · rintro ⟨ξ, η, hξ, hη, rfl⟩; exact ⟨ξ, ⟨η⟩, hξ, by simpa using hη, by simp⟩
  · rintro ⟨ξ, η, hξ, hη, rfl⟩; exact ⟨ξ, η.ofConj, hξ, by simpa using hη, by simp⟩

end TensorCarriers

/-! ### Tensor Fourier transform and the projective-tensor Assiamoua spaces -/

section TensorAssiamoua

section TensorFourier

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- The projective-tensor vector-valued Fourier transform of `f : G → A` at `σ : UnitaryDual G`,
obtained by linearizing `vectorFourier f σ` along `sesqEquivTensorCLM`. -/
noncomputable def tensorFourier (f : G → A) (σ : UnitaryDual G) : TensorCarrier σ →L[ℂ] A :=
  sesqEquivTensorCLM (vectorFourier f σ)

/-- Unfolding identity for `tensorFourier`. -/
lemma tensorFourier_def (f : G → A) (σ : UnitaryDual G) :
    tensorFourier f σ = sesqEquivTensorCLM (vectorFourier f σ) := by rw [tensorFourier]

/-- Evaluation of `tensorFourier f σ` on a pure tensor `ξ ⊗ₜ ⟨η⟩` for `f ∈ L¹(G, A)`. -/
theorem tensorFourier_tmul {f : G → A} (hf : Integrable f (TauCeti.haarProb G))
    (σ : UnitaryDual G) (ξ η : repSpace σ) :
    tensorFourier f σ
        (TauCeti.ProjectiveTensor.tmulL ℂ (repSpace σ) (ConjHilbert (repSpace σ)) ξ ⟨η⟩) =
      ∫ x : G, ⟪η, (repHom σ x).adjoint ξ⟫_ℂ • f x ∂TauCeti.haarProb G := by
  rw [tensorFourier_def, sesqEquivTensorCLM_tmul, ConjHilbert.ofConj_toConj,
    vectorFourier_apply hf σ ξ η]

/-- Uniform operator-norm bound on `tensorFourier f σ` for `f ∈ L¹(G, A)`. -/
theorem norm_tensorFourier_le {f : G → A} (hf : Integrable f (TauCeti.haarProb G))
    (σ : UnitaryDual G) :
    ‖tensorFourier f σ‖ ≤ ∫ x : G, ‖f x‖ ∂TauCeti.haarProb G := by
  rw [tensorFourier_def, sesqEquivTensorCLM.norm_map]; exact norm_vectorFourier_le hf σ

end TensorFourier

/-- Ambient product space $\mathfrak{B}(\widehat{G}, A) = \prod_{\sigma \in \widehat{G}}
\mathfrak{B}(H_\sigma \widehat{\otimes}_\pi \overline{H}_\sigma, A)$. -/
abbrev TensorAssiamouaAmbient (G A : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup A] [NormedSpace ℂ A] : Type _ :=
  ∀ σ : UnitaryDual G, TensorCarrier σ →L[ℂ] A

/-- Membership predicate for the projective-tensor Assiamoua space
$\mathfrak{B}_p(\widehat{G}, A)$ ($1 \le p \le \infty$). -/
def MemTensorAssiamoua (G A : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup A] [NormedSpace ℂ A] (p : ℝ≥0∞)
    (φ : TensorAssiamouaAmbient G A) : Prop :=
  if p = ∞ then BddAbove (Set.range fun σ : UnitaryDual G ↦ ‖φ σ‖)
  else Summable fun σ : UnitaryDual G ↦
    (repDimNat σ : ℝ) * ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
      ‖φ σ (TauCeti.ProjectiveTensor.tmulL ℂ (repSpace σ) (ConjHilbert (repSpace σ))
        (repBasis σ j) ⟨repBasis σ i⟩)‖ ^ p.toReal

section MemTensorAssiamouaAPI

variable {G A : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Unfolding identity for `MemTensorAssiamoua`. -/
lemma memTensorAssiamoua_def (p : ℝ≥0∞) (φ : TensorAssiamouaAmbient G A) :
    MemTensorAssiamoua G A p φ =
      if p = ∞ then BddAbove (Set.range fun σ : UnitaryDual G ↦ ‖φ σ‖)
      else Summable fun σ : UnitaryDual G ↦
        (repDimNat σ : ℝ) * ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ‖φ σ (TauCeti.ProjectiveTensor.tmulL ℂ (repSpace σ) (ConjHilbert (repSpace σ))
            (repBasis σ j) ⟨repBasis σ i⟩)‖ ^ p.toReal := by rw [MemTensorAssiamoua]

/-- Characterization of `MemTensorAssiamoua G A ∞`. -/
@[simp, grind =] lemma memTensorAssiamoua_top_iff (φ : TensorAssiamouaAmbient G A) :
    MemTensorAssiamoua G A ∞ φ ↔ BddAbove (Set.range fun σ : UnitaryDual G ↦ ‖φ σ‖) := by
  simp [MemTensorAssiamoua]

/-- Characterization of `MemTensorAssiamoua G A p` for `p ≠ ∞`. -/
theorem memTensorAssiamoua_of_ne_top_iff {p : ℝ≥0∞} (hp : p ≠ ∞)
    (φ : TensorAssiamouaAmbient G A) :
    MemTensorAssiamoua G A p φ ↔
      Summable fun σ : UnitaryDual G ↦
        (repDimNat σ : ℝ) * ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
          ‖φ σ (TauCeti.ProjectiveTensor.tmulL ℂ (repSpace σ) (ConjHilbert (repSpace σ))
            (repBasis σ j) ⟨repBasis σ i⟩)‖ ^ p.toReal := by
  rw [memTensorAssiamoua_def, ite_eq_right hp]

/-- Equivalence between `MemTensorAssiamoua G A p φ` and `MemAssiamoua G A p` via
`sesqEquivTensorCLM.symm`. -/
theorem memTensorAssiamoua_iff_memAssiamoua (p : ℝ≥0∞) (φ : TensorAssiamouaAmbient G A) :
    MemTensorAssiamoua G A p φ ↔
      MemAssiamoua G A p (fun σ ↦ sesqEquivTensorCLM.symm (φ σ)) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · simp [memTensorAssiamoua_top_iff, memAssiamoua_top_iff]
  · rw [memTensorAssiamoua_of_ne_top_iff hp, memAssiamoua_of_ne_top_iff hp]; simp

/-- For every Bochner-integrable `f : G → A`, `tensorFourier f` belongs to
`MemTensorAssiamoua G A ∞`. -/
theorem memTensorAssiamoua_top_tensorFourier [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {f : G → A}
    (hf : Integrable f (TauCeti.haarProb G)) :
    MemTensorAssiamoua G A ∞ (tensorFourier f) := by
  rw [memTensorAssiamoua_top_iff]
  exact ⟨∫ x : G, ‖f x‖ ∂TauCeti.haarProb G, by rintro _ ⟨σ, rfl⟩; exact norm_tensorFourier_le hf σ⟩

/-- Zero belongs to `MemTensorAssiamoua G A p`. -/
theorem zero_memTensorAssiamoua {p : ℝ≥0∞} [Fact (1 ≤ p)] : MemTensorAssiamoua G A p 0 := by
  rw [memTensorAssiamoua_iff_memAssiamoua,
    show (fun σ : UnitaryDual G ↦ sesqEquivTensorCLM.symm ((0 : TensorAssiamouaAmbient G A) σ)) =
      0 from funext fun _ ↦ by simp]
  exact zero_memAssiamoua

/-- Negation preserves `MemTensorAssiamoua G A p`. -/
theorem neg_memTensorAssiamoua {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : TensorAssiamouaAmbient G A}
    (hφ : MemTensorAssiamoua G A p φ) : MemTensorAssiamoua G A p (-φ) := by
  rw [memTensorAssiamoua_iff_memAssiamoua] at hφ ⊢
  rw [show (fun σ ↦ sesqEquivTensorCLM.symm ((-φ) σ)) = -(fun σ ↦ sesqEquivTensorCLM.symm (φ σ))
    from funext fun _ ↦ by simp]
  exact neg_memAssiamoua hφ

/-- Addition preserves `MemTensorAssiamoua G A p`. -/
theorem add_memTensorAssiamoua {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ₁ φ₂ : TensorAssiamouaAmbient G A}
    (h₁ : MemTensorAssiamoua G A p φ₁) (h₂ : MemTensorAssiamoua G A p φ₂) :
    MemTensorAssiamoua G A p (φ₁ + φ₂) := by
  rw [memTensorAssiamoua_iff_memAssiamoua] at h₁ h₂ ⊢
  rw [show (fun σ ↦ sesqEquivTensorCLM.symm ((φ₁ + φ₂) σ)) =
    (fun σ ↦ sesqEquivTensorCLM.symm (φ₁ σ)) + (fun σ ↦ sesqEquivTensorCLM.symm (φ₂ σ))
    from funext fun _ ↦ by simp]
  exact add_memAssiamoua h₁ h₂

/-- Scalar multiplication preserves `MemTensorAssiamoua G A p`. -/
theorem smul_memTensorAssiamoua {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℂ)
    {φ : TensorAssiamouaAmbient G A} (hφ : MemTensorAssiamoua G A p φ) :
    MemTensorAssiamoua G A p (c • φ) := by
  rw [memTensorAssiamoua_iff_memAssiamoua] at hφ ⊢
  rw [show (fun σ ↦ sesqEquivTensorCLM.symm ((c • φ) σ)) =
    c • (fun σ ↦ sesqEquivTensorCLM.symm (φ σ)) from funext fun _ ↦ by simp]
  exact smul_memAssiamoua c hφ

end MemTensorAssiamouaAPI

/-- The projective-tensor Assiamoua space $\mathfrak{B}_p(\widehat{G}, A)$ ($1 \le p \le \infty$)
consisting of families `φ : ∀ σ : UnitaryDual G, TensorCarrier σ →L[ℂ] A` satisfying
`MemTensorAssiamoua G A p φ`. -/
@[ext] structure TensorAssiamouaSpace (G A : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup A] [NormedSpace ℂ A] (p : ℝ≥0∞) where
  /-- Underlying family of continuous linear operators on `TensorCarrier σ`. -/
  toFun : TensorAssiamouaAmbient G A
  /-- Proof that `toFun` satisfies the `p`-summability or `∞`-boundedness condition. -/
  memTensorAssiamoua : MemTensorAssiamoua G A p toFun

section TensorAssiamouaSpaceAPI

variable {G A : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup A] [NormedSpace ℂ A]
  {p : ℝ≥0∞}

instance instDFunLikeTensorAssiamouaSpace :
    DFunLike (TensorAssiamouaSpace G A p) (UnitaryDual G) (fun σ ↦ TensorCarrier σ →L[ℂ] A) where
  coe φ := φ.toFun
  coe_injective φ₁ φ₂ h := by cases φ₁; cases φ₂; congr

/-- Pointwise evaluation of a constructed element of `TensorAssiamouaSpace`. -/
@[simp, grind =] lemma TensorAssiamouaSpace.coe_mk (φ : TensorAssiamouaAmbient G A)
    (h : MemTensorAssiamoua G A p φ) (σ : UnitaryDual G) :
    (⟨φ, h⟩ : TensorAssiamouaSpace G A p) σ = φ σ := rfl

noncomputable instance instZeroTensorAssiamouaSpace [Fact (1 ≤ p)] :
    Zero (TensorAssiamouaSpace G A p) := ⟨⟨0, zero_memTensorAssiamoua⟩⟩
noncomputable instance instNegTensorAssiamouaSpace [Fact (1 ≤ p)] :
    Neg (TensorAssiamouaSpace G A p) :=
  ⟨fun φ ↦ ⟨-φ.toFun, neg_memTensorAssiamoua φ.memTensorAssiamoua⟩⟩
noncomputable instance instAddTensorAssiamouaSpace [Fact (1 ≤ p)] :
    Add (TensorAssiamouaSpace G A p) :=
  ⟨fun φ₁ φ₂ ↦ ⟨φ₁.toFun + φ₂.toFun,
    add_memTensorAssiamoua φ₁.memTensorAssiamoua φ₂.memTensorAssiamoua⟩⟩
noncomputable instance instSubTensorAssiamouaSpace [Fact (1 ≤ p)] :
    Sub (TensorAssiamouaSpace G A p) :=
  ⟨fun φ₁ φ₂ ↦ ⟨φ₁.toFun - φ₂.toFun, by
    rw [sub_eq_add_neg]; exact add_memTensorAssiamoua φ₁.memTensorAssiamoua
      (neg_memTensorAssiamoua φ₂.memTensorAssiamoua)⟩⟩
noncomputable instance instSMulComplexTensorAssiamouaSpace [Fact (1 ≤ p)] :
    SMul ℂ (TensorAssiamouaSpace G A p) :=
  ⟨fun c φ ↦ ⟨c • φ.toFun, smul_memTensorAssiamoua c φ.memTensorAssiamoua⟩⟩

/-- Pointwise evaluation of `0`, `-`, `+`, `-`, and `•` in `TensorAssiamouaSpace`. -/
@[simp, grind =] lemma TensorAssiamouaSpace.zero_apply [Fact (1 ≤ p)] (σ : UnitaryDual G) :
    (0 : TensorAssiamouaSpace G A p) σ = 0 := rfl
@[simp, grind =] lemma TensorAssiamouaSpace.neg_apply [Fact (1 ≤ p)]
    (φ : TensorAssiamouaSpace G A p) (σ : UnitaryDual G) : (-φ) σ = -φ σ := rfl
@[simp, grind =] lemma TensorAssiamouaSpace.add_apply [Fact (1 ≤ p)]
    (φ₁ φ₂ : TensorAssiamouaSpace G A p) (σ : UnitaryDual G) : (φ₁ + φ₂) σ = φ₁ σ + φ₂ σ := rfl
@[simp, grind =] lemma TensorAssiamouaSpace.sub_apply [Fact (1 ≤ p)]
    (φ₁ φ₂ : TensorAssiamouaSpace G A p) (σ : UnitaryDual G) : (φ₁ - φ₂) σ = φ₁ σ - φ₂ σ := rfl
@[simp, grind =] lemma TensorAssiamouaSpace.smul_apply [Fact (1 ≤ p)] (c : ℂ)
    (φ : TensorAssiamouaSpace G A p) (σ : UnitaryDual G) : (c • φ) σ = c • φ σ := rfl

noncomputable instance instAddCommGroupTensorAssiamouaSpace [Fact (1 ≤ p)] :
    AddCommGroup (TensorAssiamouaSpace G A p) where
  add_assoc _ _ _ := DFunLike.ext _ _ fun _ ↦ add_assoc _ _ _
  zero_add _ := DFunLike.ext _ _ fun _ ↦ zero_add _
  add_zero _ := DFunLike.ext _ _ fun _ ↦ add_zero _
  add_comm _ _ := DFunLike.ext _ _ fun _ ↦ add_comm _ _
  neg_add_cancel _ := DFunLike.ext _ _ fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := DFunLike.ext _ _ fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec; zsmul := zsmulRec

noncomputable instance instModuleComplexTensorAssiamouaSpace [Fact (1 ≤ p)] :
    Module ℂ (TensorAssiamouaSpace G A p) where
  one_smul φ := DFunLike.ext _ _ fun σ ↦ one_smul ℂ (φ σ)
  mul_smul a b φ := DFunLike.ext _ _ fun σ ↦ mul_smul a b (φ σ)
  smul_zero a := DFunLike.ext _ _ fun _ ↦ smul_zero a
  smul_add a φ₁ φ₂ := DFunLike.ext _ _ fun σ ↦ smul_add a (φ₁ σ) (φ₂ σ)
  add_smul a b φ := DFunLike.ext _ _ fun σ ↦ add_smul a b (φ σ)
  zero_smul φ := DFunLike.ext _ _ fun σ ↦ zero_smul ℂ (φ σ)

private noncomputable def assiamouaLinearEquivTensor [Fact (1 ≤ p)] :
    AssiamouaSpace G A p ≃ₗ[ℂ] TensorAssiamouaSpace G A p where
  toFun φ := ⟨fun σ ↦ sesqEquivTensorCLM (φ σ), by
    rw [memTensorAssiamoua_iff_memAssiamoua]
    rw [show (fun σ ↦ sesqEquivTensorCLM.symm (sesqEquivTensorCLM (φ σ))) = φ.toFun
      from funext fun σ ↦ sesqEquivTensorCLM.symm_apply_apply (φ σ)]
    exact φ.memAssiamoua⟩
  invFun ψ := ⟨fun σ ↦ sesqEquivTensorCLM.symm (ψ σ),
    (memTensorAssiamoua_iff_memAssiamoua p ψ.toFun).mp ψ.memTensorAssiamoua⟩
  map_add' φ₁ φ₂ := DFunLike.ext _ _ fun σ ↦ by
    change sesqEquivTensorCLM (φ₁ σ + φ₂ σ) = sesqEquivTensorCLM (φ₁ σ) + sesqEquivTensorCLM (φ₂ σ)
    exact map_add sesqEquivTensorCLM (φ₁ σ) (φ₂ σ)
  map_smul' c φ := DFunLike.ext _ _ fun σ ↦ by
    change sesqEquivTensorCLM (c • φ σ) = c • sesqEquivTensorCLM (φ σ)
    exact map_smul sesqEquivTensorCLM c (φ σ)
  left_inv φ := DFunLike.ext _ _ fun σ ↦ sesqEquivTensorCLM.symm_apply_apply (φ σ)
  right_inv ψ := DFunLike.ext _ _ fun σ ↦ sesqEquivTensorCLM.apply_symm_apply (ψ σ)

private lemma assiamouaLinearEquivTensor_symm_apply [Fact (1 ≤ p)]
    (ψ : TensorAssiamouaSpace G A p) (σ : UnitaryDual G) :
    assiamouaLinearEquivTensor.symm ψ σ = sesqEquivTensorCLM.symm (ψ σ) := by
  rw [assiamouaLinearEquivTensor]; rfl

private lemma tensorNorm_eq_norm_symm [Fact (1 ≤ p)] (ψ : TensorAssiamouaSpace G A p) :
    (if p = ∞ then ⨆ σ : UnitaryDual G, ‖ψ σ‖
    else (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) *
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ‖ψ σ (TauCeti.ProjectiveTensor.tmulL ℂ (repSpace σ) (ConjHilbert (repSpace σ))
          (repBasis σ j) ⟨repBasis σ i⟩)‖ ^ p.toReal) ^ (1 / p.toReal)) =
      ‖assiamouaLinearEquivTensor.symm ψ‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [ite_eq_left rfl, norm_assiamouaSpace_top]
    refine iSup_congr fun σ ↦ ?_
    rw [assiamouaLinearEquivTensor_symm_apply]; exact (sesqEquivTensorCLM.symm.norm_map (ψ σ)).symm
  · rw [ite_eq_right hp, norm_assiamouaSpace_of_ne_top hp]
    congr 1; refine tsum_congr fun σ ↦ ?_; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [assiamouaLinearEquivTensor_symm_apply, sesqEquivTensorCLM_symm_apply]

noncomputable instance instNormedAddCommGroupTensorAssiamouaSpace [Fact (1 ≤ p)] :
    NormedAddCommGroup (TensorAssiamouaSpace G A p) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun ψ :=
        if p = ∞ then ⨆ σ : UnitaryDual G, ‖ψ σ‖
        else (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) *
          ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
            ‖ψ σ (TauCeti.ProjectiveTensor.tmulL ℂ (repSpace σ) (ConjHilbert (repSpace σ))
              (repBasis σ j) ⟨repBasis σ i⟩)‖ ^ p.toReal) ^ (1 / p.toReal)
      map_zero' := by rw [tensorNorm_eq_norm_symm, map_zero, norm_zero]
      neg' ψ := by rw [tensorNorm_eq_norm_symm, tensorNorm_eq_norm_symm, map_neg, norm_neg]
      add_le' ψ₁ ψ₂ := by
        rw [tensorNorm_eq_norm_symm, tensorNorm_eq_norm_symm, tensorNorm_eq_norm_symm, map_add]
        exact norm_add_le _ _
      eq_zero_of_map_eq_zero' ψ h0 := by
        rw [tensorNorm_eq_norm_symm, norm_eq_zero] at h0
        exact assiamouaLinearEquivTensor.symm.injective (h0.trans (map_zero _).symm) }

/-- Exact norm formula on `TensorAssiamouaSpace G A ∞`. -/
@[simp, grind =] theorem norm_tensorAssiamouaSpace_top (ψ : TensorAssiamouaSpace G A ∞) :
    ‖ψ‖ = ⨆ σ : UnitaryDual G, ‖ψ σ‖ := rfl

/-- Exact norm formula on `TensorAssiamouaSpace G A p` for `1 ≤ p < ∞`. -/
theorem norm_tensorAssiamouaSpace_of_ne_top [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (ψ : TensorAssiamouaSpace G A p) :
    ‖ψ‖ = (∑' σ : UnitaryDual G, (repDimNat σ : ℝ) *
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ‖ψ σ (TauCeti.ProjectiveTensor.tmulL ℂ (repSpace σ) (ConjHilbert (repSpace σ))
          (repBasis σ j) ⟨repBasis σ i⟩)‖ ^ p.toReal) ^ (1 / p.toReal) :=
  ite_eq_right hp

noncomputable instance instNormedSpaceComplexTensorAssiamouaSpace [Fact (1 ≤ p)] :
    NormedSpace ℂ (TensorAssiamouaSpace G A p) where
  norm_smul_le c ψ := by
    have h : ∀ u : TensorAssiamouaSpace G A p, ‖u‖ = ‖assiamouaLinearEquivTensor.symm u‖ :=
      fun u ↦ tensorNorm_eq_norm_symm u
    rw [h, h, map_smul]; exact norm_smul_le c _

/-- Surjective linear isometry between `AssiamouaSpace G A p` and `TensorAssiamouaSpace G A p`
sending `φ` to `σ ↦ sesqEquivTensorCLM (φ σ)`. -/
noncomputable def assiamouaEquivTensorAssiamoua [Fact (1 ≤ p)] :
    AssiamouaSpace G A p ≃ₗᵢ[ℂ] TensorAssiamouaSpace G A p :=
  { assiamouaLinearEquivTensor with
    norm_map' φ := by
      have h : ‖assiamouaLinearEquivTensor φ‖ =
          ‖assiamouaLinearEquivTensor.symm (assiamouaLinearEquivTensor φ)‖ :=
        tensorNorm_eq_norm_symm _
      rw [h, LinearEquiv.symm_apply_apply] }

/-- Pointwise evaluation of `assiamouaEquivTensorAssiamoua`. -/
@[simp, grind =] theorem assiamouaEquivTensorAssiamoua_apply [Fact (1 ≤ p)]
    (φ : AssiamouaSpace G A p) (σ : UnitaryDual G) :
    assiamouaEquivTensorAssiamoua φ σ = sesqEquivTensorCLM (φ σ) := by
  rw [assiamouaEquivTensorAssiamoua]
  change assiamouaLinearEquivTensor φ σ = _; rw [assiamouaLinearEquivTensor]; rfl

/-- Pointwise evaluation of `assiamouaEquivTensorAssiamoua.symm`. -/
@[simp, grind =] theorem assiamouaEquivTensorAssiamoua_symm_apply [Fact (1 ≤ p)]
    (ψ : TensorAssiamouaSpace G A p) (σ : UnitaryDual G) :
    assiamouaEquivTensorAssiamoua.symm ψ σ = sesqEquivTensorCLM.symm (ψ σ) := by
  rw [assiamouaEquivTensorAssiamoua]; exact assiamouaLinearEquivTensor_symm_apply ψ σ

/-- `assiamouaEquivTensorAssiamoua` intertwines `vectorFourier` with `tensorFourier`. -/
theorem assiamouaEquivTensorAssiamoua_vectorFourier [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {f : G → A} (hf : Integrable f (TauCeti.haarProb G)) :
    assiamouaEquivTensorAssiamoua ⟨vectorFourier f, memAssiamoua_top_vectorFourier hf⟩ =
      ⟨tensorFourier f, memTensorAssiamoua_top_tensorFourier hf⟩ :=
  DFunLike.ext _ _ fun σ ↦ by
    rw [assiamouaEquivTensorAssiamoua_apply, AssiamouaSpace.coe_mk, TensorAssiamouaSpace.coe_mk,
      tensorFourier_def]

/-- `TensorAssiamouaSpace G A p` is complete whenever `A` is complete. -/
instance instCompleteSpaceTensorAssiamouaSpace [Fact (1 ≤ p)] [CompleteSpace A] :
    CompleteSpace (TensorAssiamouaSpace G A p) :=
  (completeSpace_congr
    (e := (assiamouaEquivTensorAssiamoua (G := G) (A := A) (p := p)).symm.toLinearEquiv.toEquiv)
    (assiamouaEquivTensorAssiamoua (G := G) (A := A) (p := p)).symm.isometry.isUniformEmbedding).mpr
    inferInstance

end TensorAssiamouaSpaceAPI

end TensorAssiamoua

/-! ### Topological properties of Assiamoua spaces -/

section TopologicalProperties

section Completeness

variable {G A : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Every Assiamoua space $\mathscr{S}_p(\widehat{G}, A)$ ($1 \le p \le \infty$) over a complex
Banach space `A` is complete. -/
theorem completeSpace_assiamouaSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] [CompleteSpace A] :
    CompleteSpace (AssiamouaSpace G A p) := inferInstance
/-- The vanishing-at-infinity Assiamoua space $\mathscr{S}_0(\widehat{G}, A)$ is complete. -/
theorem completeSpace_assiamouaZeroSpace [CompleteSpace A] :
    CompleteSpace (AssiamouaZeroSpace G A) := inferInstance
/-- Every projective-tensor Assiamoua space $\mathfrak{B}_p(\widehat{G}, A)$ is complete. -/
theorem completeSpace_tensorAssiamouaSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] [CompleteSpace A] :
    CompleteSpace (TensorAssiamouaSpace G A p) := inferInstance

end Completeness

section HilbertTwo

variable {G A : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]

noncomputable instance instInnerProductSpaceAssiamouaSpaceTwo :
    InnerProductSpace ℂ (AssiamouaSpace G A 2) where
  toNormedSpace := instNormedSpaceComplexAssiamouaSpace
  inner φ₁ φ₂ := ⟪assiamouaEquivLp (by simp : (2 : ℝ≥0∞) ≠ ∞) φ₁,
    assiamouaEquivLp (by simp : (2 : ℝ≥0∞) ≠ ∞) φ₂⟫_ℂ
  norm_sq_eq_re_inner φ := by
    rw [← (assiamouaEquivLp (G := G) (A := A) (by simp : (2 : ℝ≥0∞) ≠ ∞)).norm_map φ]
    exact InnerProductSpace.norm_sq_eq_re_inner _
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left _ _ _ := by simp only [map_add, inner_add_left]
  smul_left _ _ _ := by simp only [map_smul, inner_smul_left]

private lemma inner_assiamouaEquivLp_two_entry (φ₁ φ₂ : AssiamouaSpace G A 2)
    (σ : UnitaryDual G) (j i : Fin (repDimNat σ)) :
    ⟪assiamouaEquivLp (by simp : (2 : ℝ≥0∞) ≠ ∞) φ₁ ⟨σ, j, i⟩,
        assiamouaEquivLp (by simp : (2 : ℝ≥0∞) ≠ ∞) φ₂ ⟨σ, j, i⟩⟫_ℂ =
      (repDimNat σ : ℂ) *
        ⟪φ₁ σ (repBasis σ j) (repBasis σ i), φ₂ σ (repBasis σ j) (repBasis σ i)⟫_ℂ := by
  simp only [assiamouaEquivLp_apply, ENNReal.toReal_ofNat]
  set r : ℝ := (repDimNat σ : ℝ) ^ (1 / (2 : ℝ))
  have hr_sq : r * r = (repDimNat σ : ℝ) := by
    dsimp only [r]; rw [← Real.sqrt_eq_rpow]; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  change ⟪(r : ℂ) • φ₁ σ (repBasis σ j) (repBasis σ i),
      (r : ℂ) • φ₂ σ (repBasis σ j) (repBasis σ i)⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    hr_sq, Complex.ofReal_natCast]

/-- Summability of the inner-product series on `AssiamouaSpace G A 2` over `UnitaryDual G`. -/
theorem summable_inner_assiamouaSpace_two (φ₁ φ₂ : AssiamouaSpace G A 2) :
    Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℂ) *
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ⟪φ₁ σ (repBasis σ j) (repBasis σ i), φ₂ σ (repBasis σ j) (repBasis σ i)⟫_ℂ := by
  refine (lp.summable_inner (𝕜 := ℂ) (assiamouaEquivLp (by simp : (2 : ℝ≥0∞) ≠ ∞) φ₁)
    (assiamouaEquivLp (by simp : (2 : ℝ≥0∞) ≠ ∞) φ₂)).sigma.congr fun σ ↦ ?_
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp_rw [inner_assiamouaEquivLp_two_entry, ← Finset.mul_sum]; rw [Finset.sum_comm]

/-- Explicit series formula for the inner product on `AssiamouaSpace G A 2`. -/
theorem inner_assiamouaSpace_two (φ₁ φ₂ : AssiamouaSpace G A 2) :
    ⟪φ₁, φ₂⟫_ℂ = ∑' σ : UnitaryDual G, (repDimNat σ : ℂ) *
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        ⟪φ₁ σ (repBasis σ j) (repBasis σ i), φ₂ σ (repBasis σ j) (repBasis σ i)⟫_ℂ := by
  change ⟪assiamouaEquivLp (by simp : (2 : ℝ≥0∞) ≠ ∞) φ₁,
    assiamouaEquivLp (by simp : (2 : ℝ≥0∞) ≠ ∞) φ₂⟫_ℂ = _
  rw [lp.inner_eq_tsum, (lp.summable_inner (𝕜 := ℂ)
    (assiamouaEquivLp (by simp : (2 : ℝ≥0∞) ≠ ∞) φ₁)
    (assiamouaEquivLp (by simp : (2 : ℝ≥0∞) ≠ ∞) φ₂)).tsum_sigma]
  refine tsum_congr fun σ ↦ ?_
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp_rw [inner_assiamouaEquivLp_two_entry, ← Finset.mul_sum]; rw [Finset.sum_comm]

end HilbertTwo

section LpDuality

private noncomputable def lpDualPairing {ι A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    lp (fun _ : ι ↦ StrongDual ℂ A) q →L[ℂ] StrongDual ℂ (lp (fun _ : ι ↦ A) p) :=
  lp.dualPairing (𝕜 := ℂ) q p (fun _ : ι ↦ ContinuousLinearMap.id ℂ (StrongDual ℂ A))
    (K := (1 : ℝ≥0)) (fun _ ↦ by simpa only [NNReal.coe_one] using ContinuousLinearMap.norm_id_le)

private lemma lpDualPairing_apply {ι A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (a : lp (fun _ : ι ↦ StrongDual ℂ A) q) (x : lp (fun _ : ι ↦ A) p) :
    lpDualPairing p q a x = ∑' i : ι, (a i) (x i) := by
  rw [lpDualPairing, lp.dualPairing_apply]; rfl

private lemma norm_lpDualPairing_le {ι A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (a : lp (fun _ : ι ↦ StrongDual ℂ A) q) :
    ‖lpDualPairing p q a‖ ≤ ‖a‖ := by
  refine ((lpDualPairing p q).le_opNorm a).trans ?_; rw [lpDualPairing]
  simpa using mul_le_mul_of_nonneg_right
    (lp.norm_dualPairing (𝕜 := ℂ) (p := q) (q := p)
      (fun _ : ι ↦ ContinuousLinearMap.id ℂ (StrongDual ℂ A)) (K := (1 : ℝ≥0))
      (fun _ ↦ by simpa only [NNReal.coe_one] using ContinuousLinearMap.norm_id_le))
    (norm_nonneg a)

private lemma summable_lpDualPairing {ι A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {p q : ℝ≥0∞} [p.HolderConjugate q]
    (a : lp (fun _ : ι ↦ StrongDual ℂ A) q) (x : lp (fun _ : ι ↦ A) p) :
    Summable fun i : ι ↦ (a i) (x i) :=
  Memℓp.summable_of_one (Memℓp.holder (p := q) (q := p) (r := 1) (lp.memℓp a) (lp.memℓp x)
    (fun _ : ι ↦ ContinuousLinearMap.id ℂ (StrongDual ℂ A))
    (fun _ ↦ ContinuousLinearMap.norm_id_le))

private lemma lpDualPairing_single {ι A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [DecidableEq ι] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (a : lp (fun _ : ι ↦ StrongDual ℂ A) q) (i : ι) (u : A) :
    lpDualPairing p q a (lp.single (E := fun _ : ι ↦ A) p i u) = (a i) u := by
  rw [lpDualPairing_apply, tsum_eq_single i]; · simp
  · intro j hji; simp [hji]

private lemma exists_unit_real_eval {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (f : StrongDual ℂ A) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ (u : A) (r : ℝ), ‖u‖ ≤ 1 ∧ 0 ≤ r ∧ θ * ‖f‖ ≤ r ∧ f u = (r : ℂ) := by
  by_cases hf : f = 0
  · exact ⟨0, 0, by simp, le_rfl, by simp [hf], by simp [hf]⟩
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  have hex : ∃ w : A, ‖w‖ ≤ 1 ∧ θ * ‖f‖ < ‖f w‖ := by
    by_contra! hle
    have hnorm : ‖f‖ ≤ θ * ‖f‖ := f.opNorm_le_bound (mul_nonneg hθ0.le hf_pos.le) fun v ↦ by
      by_cases hv : v = 0
      · simp [hv]
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : A := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      have hfw := hle w (by simp [w, norm_smul, inv_mul_cancel₀ hv_pos.ne'])
      rw [show ‖f w‖ = ‖v‖⁻¹ * ‖f v‖ by simp [w]] at hfw
      calc ‖f v‖ = (‖v‖⁻¹ * ‖f v‖) * ‖v‖ := by field_simp [hv_pos.ne']
        _ ≤ (θ * ‖f‖) * ‖v‖ := by gcongr
    linarith [mul_lt_of_lt_one_left hf_pos hθ1]
  obtain ⟨w, hw1, hfw⟩ := hex; set z : ℂ := f w
  have hz_pos : 0 < ‖z‖ := (mul_nonneg hθ0.le hf_pos.le).trans_lt hfw
  let α : ℂ := starRingEnd ℂ z / (‖z‖ : ℂ)
  refine ⟨α • w, ‖z‖, ?_, hz_pos.le, hfw.le, ?_⟩
  · rw [norm_smul, show ‖α‖ = 1 by simp [α, div_self hz_pos.ne'], one_mul]; exact hw1
  · rw [map_smul, smul_eq_mul]
    calc α * z = (starRingEnd ℂ z * z) / (‖z‖ : ℂ) := by ring
      _ = ((‖z‖ : ℂ) * (‖z‖ : ℂ)) / (‖z‖ : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
      _ = (‖z‖ : ℂ) := mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hz_pos.ne')

private lemma sum_norm_coordFunctional_rpow_le {ι A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [DecidableEq ι] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [p.HolderConjugate q] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (F : StrongDual ℂ (lp (fun _ : ι ↦ A) p)) (s : Finset ι) :
    ∑ i ∈ s, ‖F.comp (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ A) p i)‖ ^ q.toReal ≤
      ‖F‖ ^ q.toReal := by
  have h := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hp₀ : 0 < p.toReal := h.pos; have hq₀ : 0 < q.toReal := h.symm.pos
  let c : ι → StrongDual ℂ A := fun i ↦
    F.comp (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ A) p i)
  set S : ℝ := ∑ i ∈ s, ‖c i‖ ^ q.toReal
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
  rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
  · rw [← hS0]; positivity
  have hθ_bound : ∀ θ : ℝ, 0 < θ → θ < 1 → θ ^ q.toReal * S ≤ ‖F‖ ^ q.toReal := by
    intro θ hθ0 hθ1
    choose u r hu _ hrθ hfu using fun i : ι ↦ exists_unit_real_eval (c i) hθ0 hθ1
    let x : ι → A := fun i ↦ ((‖c i‖ ^ (q.toReal - 1) : ℝ) : ℂ) • u i
    let v : lp (fun _ : ι ↦ A) p := ∑ i ∈ s, lp.single p i (x i)
    have hv_norm_p : ‖v‖ ^ p.toReal ≤ S := by
      rw [lp.norm_sum_single hp₀]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hx : ‖x i‖ ≤ ‖c i‖ ^ (q.toReal - 1) := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (hu i)
      calc ‖x i‖ ^ p.toReal ≤ (‖c i‖ ^ (q.toReal - 1)) ^ p.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) hx hp₀.le
        _ = ‖c i‖ ^ ((q.toReal - 1) * p.toReal) := (Real.rpow_mul (norm_nonneg _) _ _).symm
        _ = ‖c i‖ ^ q.toReal := by rw [h.symm.sub_one_mul_conj]
    set R : ℝ := ∑ i ∈ s, ‖c i‖ ^ (q.toReal - 1) * r i
    have hθS_le_R : θ * S ≤ R := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hterm : θ * ‖c i‖ ^ q.toReal = ‖c i‖ ^ (q.toReal - 1) * (θ * ‖c i‖) := by
        rcases eq_or_ne (c i) 0 with hci | hci
        · simp [hci, Real.zero_rpow hq₀.ne', Real.zero_rpow (sub_pos.mpr h.symm.lt).ne']
        · calc θ * ‖c i‖ ^ q.toReal = θ * (‖c i‖ ^ (q.toReal - 1) * ‖c i‖) := by
                rw [← Real.rpow_add_one (norm_pos_iff.mpr hci).ne', sub_add_cancel]
            _ = ‖c i‖ ^ (q.toReal - 1) * (θ * ‖c i‖) := by ring
      rw [hterm]; exact mul_le_mul_of_nonneg_left (hrθ i) (Real.rpow_nonneg (norm_nonneg _) _)
    have hFv : F v = (R : ℂ) := by
      simp only [v, map_sum, R, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change c i (x i) = _; simp only [x, map_smul, hfu i, smul_eq_mul, Complex.ofReal_mul]
    have hv_le : ‖v‖ ≤ S ^ (1 / p.toReal) :=
      calc ‖v‖ = (‖v‖ ^ p.toReal) ^ (1 / p.toReal) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp₀.ne', Real.rpow_one]
        _ ≤ S ^ (1 / p.toReal) := Real.rpow_le_rpow (by positivity) hv_norm_p (by positivity)
    have hR_le : R ≤ ‖F‖ * S ^ (1 / p.toReal) := by
      rw [← Real.norm_of_nonneg ((mul_nonneg hθ0.le hS_pos.le).trans hθS_le_R),
        ← Complex.norm_real, ← hFv]
      exact (F.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv_le (norm_nonneg F))
    have hS1p_pos : 0 < S ^ (1 / p.toReal) := Real.rpow_pos_of_pos hS_pos _
    have hmul : θ * S ^ (1 / q.toReal) * S ^ (1 / p.toReal) = θ * S := by
      rw [mul_assoc, ← Real.rpow_add hS_pos, one_div, one_div, h.symm.inv_add_inv_eq_one,
        Real.rpow_one]
    have hSq : θ * S ^ (1 / q.toReal) ≤ ‖F‖ := by
      rw [← mul_div_cancel_right₀ (θ * S ^ (1 / q.toReal)) hS1p_pos.ne', hmul]
      exact (div_le_div_of_nonneg_right (hθS_le_R.trans hR_le) hS1p_pos.le).trans_eq
        (mul_div_cancel_right₀ _ hS1p_pos.ne')
    calc θ ^ q.toReal * S = (θ * S ^ (1 / q.toReal)) ^ q.toReal := by
          rw [Real.mul_rpow hθ0.le (Real.rpow_nonneg hS_pos.le _),
            ← Real.rpow_mul hS_pos.le, one_div_mul_cancel hq₀.ne', Real.rpow_one]
      _ ≤ ‖F‖ ^ q.toReal := Real.rpow_le_rpow (by positivity) hSq hq₀.le
  by_contra! hlt
  let δ : ℝ := (‖F‖ ^ q.toReal / S + 1) / 2
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    have : ‖F‖ ^ q.toReal / S < 1 := (div_lt_one hS_pos).mpr hlt; dsimp [δ]; linarith
  have hbound := hθ_bound (δ ^ (1 / q.toReal)) (Real.rpow_pos_of_pos hδ0 _)
    (Real.rpow_lt_one hδ0.le hδ1 (one_div_pos.mpr hq₀))
  rw [← Real.rpow_mul hδ0.le, one_div_mul_cancel hq₀.ne', Real.rpow_one] at hbound
  have : δ * S = (‖F‖ ^ q.toReal + S) / 2 := by dsimp [δ]; field_simp [hS_pos.ne']
  linarith

private lemma lpDualInftyEquiv_surj {ι A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] :
    Function.Surjective (lpDualPairing (ι := ι) (A := A) 1 ∞) := by
  classical
  intro F
  let c : ι → StrongDual ℂ A := fun i ↦ F.comp (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ A) 1 i)
  have hc : Memℓp c ∞ := memℓp_infty ⟨‖F‖, by
    rintro _ ⟨i, rfl⟩; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F) fun u ↦ ?_
    dsimp [c]; simpa [lp.norm_single zero_lt_one] using F.le_opNorm (lp.single 1 i u)⟩
  refine ⟨⟨c, hc⟩, ContinuousLinearMap.ext fun x ↦ ?_⟩
  rw [lpDualPairing_apply]
  exact ((lp.hasSum_single ENNReal.one_ne_top x).map F F.continuous).tsum_eq

private noncomputable def lpDualInftyEquiv {ι A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] :
    lp (fun _ : ι ↦ StrongDual ℂ A) ∞ ≃ₗᵢ[ℂ] StrongDual ℂ (lp (fun _ : ι ↦ A) 1) :=
  let _ := Classical.decEq ι; let P := lpDualPairing (ι := ι) (A := A) 1 ∞
  LinearIsometryEquiv.ofSurjective
    { P.toLinearMap with
      norm_map' a := le_antisymm (norm_lpDualPairing_le a)
        (lp.norm_le_of_forall_le (norm_nonneg _) fun i ↦
          ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ by
            rw [← lpDualPairing_single (p := 1) (q := ∞) a i u]
            simpa [lp.norm_single zero_lt_one] using (P a).le_opNorm (lp.single 1 i u)) }
    lpDualInftyEquiv_surj

private lemma lpDualInftyEquiv_apply {ι A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (a : lp (fun _ : ι ↦ StrongDual ℂ A) ∞) (x : lp (fun _ : ι ↦ A) 1) :
    lpDualInftyEquiv (ι := ι) (A := A) a x = lpDualPairing 1 ∞ a x := rfl

private lemma lpDualEquiv_surj {ι A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞) :
    Function.Surjective (lpDualPairing (ι := ι) (A := A) p q) := by
  classical
  have hq : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp1).ne; intro F
  let c : ι → StrongDual ℂ A := fun i ↦ F.comp (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ A) p i)
  refine ⟨⟨c, memℓp_gen' (sum_norm_coordFunctional_rpow_le hp hq F)⟩,
    ContinuousLinearMap.ext fun x ↦ ?_⟩
  rw [lpDualPairing_apply]; exact ((lp.hasSum_single hp x).map F F.continuous).tsum_eq

private noncomputable def lpDualEquiv {ι A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞) :
    lp (fun _ : ι ↦ StrongDual ℂ A) q ≃ₗᵢ[ℂ] StrongDual ℂ (lp (fun _ : ι ↦ A) p) :=
  let _ := Classical.decEq ι; let P := lpDualPairing (ι := ι) (A := A) p q
  have hq : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp1).ne
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hq
  LinearIsometryEquiv.ofSurjective
    { P.toLinearMap with
      norm_map' a := le_antisymm (norm_lpDualPairing_le a)
        (lp.norm_le_of_forall_sum_le hq_pos (norm_nonneg _) fun s ↦ by
          have hcomp : ∀ i : ι, a i =
              (P a).comp (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ A) p i) :=
            fun i ↦ ContinuousLinearMap.ext fun u ↦ (lpDualPairing_single a i u).symm
          simp_rw [hcomp]; exact sum_norm_coordFunctional_rpow_le hp hq (P a) s) }
    (lpDualEquiv_surj hp1 hp)

private lemma lpDualEquiv_apply {ι A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hp : p ≠ ∞) (a : lp (fun _ : ι ↦ StrongDual ℂ A) q)
    (x : lp (fun _ : ι ↦ A) p) :
    lpDualEquiv (ι := ι) (A := A) hp1 hp a x = lpDualPairing p q a x := rfl

end LpDuality

section DualMapAndIsomorphism

variable {G A : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

private noncomputable def strongDualCongr {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) : StrongDual ℂ Y ≃ₗᵢ[ℂ] StrongDual ℂ X where
  toFun F := F.comp (e : X →L[ℂ] Y)
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp
  invFun G := G.comp (e.symm : Y →L[ℂ] X)
  left_inv _ := by ext y; simp
  right_inv _ := by ext x; simp
  norm_map' F := ContinuousLinearMap.opNorm_comp_linearIsometryEquiv F e

private lemma strongDualCongr_apply {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : X ≃ₗᵢ[ℂ] Y) (F : StrongDual ℂ Y) (x : X) :
    strongDualCongr e F x = F (e x) := by rw [strongDualCongr]; rfl

private lemma memℓp_assiamouaToLpDual (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (θ : AssiamouaSpace G (StrongDual ℂ A) q) :
    Memℓp (fun idx : (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) ↦
      ((repDimNat idx.1 : ℝ) ^ (1 / q.toReal)) •
        θ idx.1 (repBasis idx.1 idx.2.1) (repBasis idx.1 idx.2.2)) q := by
  rcases eq_or_ne q ∞ with rfl | hq
  · refine memℓp_infty ⟨‖θ‖, ?_⟩
    rintro _ ⟨⟨σ, j, i⟩, rfl⟩
    simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, one_smul]
    exact (norm_sesqMap_basis_le σ (θ σ) j i).trans (norm_apply_le_norm_top θ σ)
  · have h_eq : (fun idx : (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) ↦
        ((repDimNat idx.1 : ℝ) ^ (1 / q.toReal)) •
          θ idx.1 (repBasis idx.1 idx.2.1) (repBasis idx.1 idx.2.2)) =
        ⇑(assiamouaEquivLp hq θ) := funext fun ⟨σ, j, i⟩ ↦ (assiamouaEquivLp_apply hq θ σ j i).symm
    rw [h_eq]; exact lp.memℓp _

private noncomputable def assiamouaToLpDual (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    AssiamouaSpace G (StrongDual ℂ A) q →L[ℂ]
      lp (fun _ : (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) ↦
        StrongDual ℂ A) q :=
  LinearMap.mkContinuous
    { toFun := fun θ ↦ ⟨_, memℓp_assiamouaToLpDual q θ⟩
      map_add' := fun _ _ ↦ lp.ext (funext fun ⟨_, _, _⟩ ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, AssiamouaSpace.add_apply, add_apply, smul_add])
      map_smul' := fun c _ ↦ lp.ext (funext fun ⟨_, _, _⟩ ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, AssiamouaSpace.smul_apply, smul_apply,
          RingHom.id_apply]
        exact smul_comm _ c _) }
    1 fun θ ↦ by
      rw [one_mul]
      rcases eq_or_ne q ∞ with rfl | hq
      · refine lp.norm_le_of_forall_le (norm_nonneg θ) fun ⟨σ, j, i⟩ ↦ ?_
        change ‖((repDimNat σ : ℝ) ^ (1 / (∞ : ℝ≥0∞).toReal)) •
            θ σ (repBasis σ j) (repBasis σ i)‖ ≤ ‖θ‖
        simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, one_smul]
        exact (norm_sesqMap_basis_le σ (θ σ) j i).trans (norm_apply_le_norm_top θ σ)
      · have h_eq : (⟨_, memℓp_assiamouaToLpDual q θ⟩ :
            lp (fun _ : (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) ↦
              StrongDual ℂ A) q) = assiamouaEquivLp hq θ :=
          lp.ext (funext fun ⟨σ, j, i⟩ ↦ (assiamouaEquivLp_apply hq θ σ j i).symm)
        change ‖(⟨_, memℓp_assiamouaToLpDual q θ⟩ : lp _ q)‖ ≤ ‖θ‖
        rw [h_eq, (assiamouaEquivLp hq).norm_map]

private lemma assiamouaToLpDual_apply {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (θ : AssiamouaSpace G (StrongDual ℂ A) q) (σ : UnitaryDual G) (j i : Fin (repDimNat σ)) :
    assiamouaToLpDual (G := G) (A := A) q θ ⟨σ, j, i⟩ =
      ((repDimNat σ : ℝ) ^ (1 / q.toReal)) • θ σ (repBasis σ j) (repBasis σ i) := by
  rw [assiamouaToLpDual]; rfl

private lemma norm_assiamouaToLpDual_le {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (θ : AssiamouaSpace G (StrongDual ℂ A) q) :
    ‖assiamouaToLpDual (G := G) (A := A) q θ‖ ≤ ‖θ‖ := by
  simpa using (assiamouaToLpDual (G := G) (A := A) q).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ zero_le_one _) θ

/-- The canonical continuous linear duality pairing
`AssiamouaSpace G (StrongDual ℂ A) q →L[ℂ] StrongDual ℂ (AssiamouaSpace G A p)` for `1 ≤ p < ∞`
and Hölder conjugate `q`. -/
noncomputable def assiamouaDualMap {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    [Fact (1 ≤ q)] [p.HolderConjugate q] :
    AssiamouaSpace G (StrongDual ℂ A) q →L[ℂ] StrongDual ℂ (AssiamouaSpace G A p) :=
  (strongDualCongr (assiamouaEquivLp hp)).toLinearIsometry.toContinuousLinearMap.comp
    ((lpDualPairing p q).comp (assiamouaToLpDual q))

private lemma assiamouaDualMap_entry_eq {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    [Fact (1 ≤ q)] [p.HolderConjugate q] (θ : AssiamouaSpace G (StrongDual ℂ A) q)
    (φ : AssiamouaSpace G A p) (σ : UnitaryDual G) (j i : Fin (repDimNat σ)) :
    (assiamouaToLpDual q θ ⟨σ, j, i⟩) (assiamouaEquivLp hp φ ⟨σ, j, i⟩) =
      (repDimNat σ : ℂ) *
        θ σ (repBasis σ j) (repBasis σ i) (φ σ (repBasis σ j) (repBasis σ i)) := by
  have hscale : (repDimNat σ : ℝ) ^ (1 / q.toReal) * (repDimNat σ : ℝ) ^ (1 / p.toReal) =
      (repDimNat σ : ℝ) := by
    rcases eq_or_ne q ∞ with rfl | hq
    · have hp1 : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).mp rfl; subst hp1; simp
    · have h := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
      rw [← Real.rpow_add (Nat.cast_pos.mpr (repDimNat_pos σ)), one_div, one_div,
        h.symm.inv_add_inv_eq_one, Real.rpow_one]
  simp only [assiamouaToLpDual_apply, assiamouaEquivLp_apply, smul_apply]
  rw [ContinuousLinearMap.map_smul_of_tower, smul_smul, hscale, Complex.real_smul,
    Complex.ofReal_natCast]

/-- Summability of the duality series defining `assiamouaDualMap θ φ` over `UnitaryDual G`. -/
theorem summable_assiamouaDualMap {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    [Fact (1 ≤ q)] [p.HolderConjugate q]
    (θ : AssiamouaSpace G (StrongDual ℂ A) q) (φ : AssiamouaSpace G A p) :
    Summable fun σ : UnitaryDual G ↦ (repDimNat σ : ℂ) *
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        θ σ (repBasis σ j) (repBasis σ i) (φ σ (repBasis σ j) (repBasis σ i)) := by
  refine (summable_lpDualPairing (assiamouaToLpDual (G := G) (A := A) q θ)
    (assiamouaEquivLp hp φ)).sigma.congr fun σ ↦ ?_
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp_rw [assiamouaDualMap_entry_eq hp θ φ σ, ← Finset.mul_sum]; rw [Finset.sum_comm]

/-- Explicit series formula for `assiamouaDualMap θ φ`. -/
theorem assiamouaDualMap_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    [Fact (1 ≤ q)] [p.HolderConjugate q]
    (θ : AssiamouaSpace G (StrongDual ℂ A) q) (φ : AssiamouaSpace G A p) :
    assiamouaDualMap hp θ φ = ∑' σ : UnitaryDual G, (repDimNat σ : ℂ) *
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        θ σ (repBasis σ j) (repBasis σ i) (φ σ (repBasis σ j) (repBasis σ i)) := by
  rw [assiamouaDualMap]
  change strongDualCongr (assiamouaEquivLp hp)
    (lpDualPairing p q (assiamouaToLpDual q θ)) φ = _
  rw [strongDualCongr_apply, lpDualPairing_apply,
    (summable_lpDualPairing (assiamouaToLpDual q θ) (assiamouaEquivLp hp φ)).tsum_sigma]
  refine tsum_congr fun σ ↦ ?_; rw [tsum_fintype, Fintype.sum_prod_type]
  simp_rw [assiamouaDualMap_entry_eq hp θ φ σ, ← Finset.mul_sum]; rw [Finset.sum_comm]

/-- Contraction bound `‖assiamouaDualMap hp θ‖ ≤ ‖θ‖` for all `1 ≤ p < ∞`. -/
theorem norm_assiamouaDualMap_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    [Fact (1 ≤ q)] [p.HolderConjugate q] (θ : AssiamouaSpace G (StrongDual ℂ A) q) :
    ‖assiamouaDualMap (G := G) (A := A) hp θ‖ ≤ ‖θ‖ := by
  let e : StrongDual ℂ _ ≃ₗᵢ[ℂ] StrongDual ℂ (AssiamouaSpace G A p) :=
    strongDualCongr (assiamouaEquivLp (G := G) (A := A) hp)
  have h : assiamouaDualMap (G := G) (A := A) hp θ =
      e (lpDualPairing p q (assiamouaToLpDual q θ)) := by rw [assiamouaDualMap]; rfl
  rw [h, e.norm_map]
  exact (norm_lpDualPairing_le (assiamouaToLpDual q θ)).trans (norm_assiamouaToLpDual_le θ)

/-- Injectivity of `assiamouaDualMap` for all `1 ≤ p < ∞`. -/
theorem assiamouaDualMap_injective {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    [Fact (1 ≤ q)] [p.HolderConjugate q] :
    Function.Injective (assiamouaDualMap (G := G) (A := A) (p := p) (q := q) hp) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro θ hθ; refine AssiamouaSpace.ext (funext fun σ ↦ ?_)
  change θ σ = 0; refine sesqMap_ext_basis fun j i ↦ ?_; ext a
  let φ : AssiamouaSpace G A p := (assiamouaEquivLp hp).symm (lp.single p ⟨σ, j, i⟩ a)
  have h0 : assiamouaDualMap hp θ φ = 0 := by rw [hθ]; simp
  have heval : assiamouaDualMap hp θ φ =
      ((repDimNat σ : ℝ) ^ (1 / q.toReal)) • θ σ (repBasis σ j) (repBasis σ i) a := by
    rw [assiamouaDualMap]
    change strongDualCongr (assiamouaEquivLp hp)
      (lpDualPairing p q (assiamouaToLpDual q θ)) φ = _
    rw [strongDualCongr_apply, lpDualPairing_apply,
      (assiamouaEquivLp hp).apply_symm_apply, tsum_eq_single ⟨σ, j, i⟩]
    · simp [assiamouaToLpDual_apply]
    · intro idx hne; simp [hne]
  rw [heval, Complex.real_smul] at h0
  have hpos : (((repDimNat σ : ℝ) ^ (1 / q.toReal) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (repDimNat_pos σ)) _).ne'
  simpa using (mul_eq_zero.mp h0).resolve_left hpos

/-- Sharp repaired duality isomorphism for $1 < p < \infty$: `assiamouaDualMap` upgrades to a
surjective linear isometry `AssiamouaSpace G (StrongDual ℂ A) q ≃ₗᵢ[ℂ]
StrongDual ℂ (AssiamouaSpace G A p)` for every topological group `G` and every complex normed space
`A`. -/
noncomputable def assiamouaDualEquiv {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞) :
    AssiamouaSpace G (StrongDual ℂ A) q ≃ₗᵢ[ℂ] StrongDual ℂ (AssiamouaSpace G A p) :=
  have hq : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp1).ne
  ((assiamouaEquivLp (G := G) (A := StrongDual ℂ A) hq).trans
    (lpDualEquiv hp1 hp)).trans (strongDualCongr (assiamouaEquivLp (G := G) (A := A) hp))

/-- `assiamouaDualEquiv` agrees pointwise with `assiamouaDualMap`. -/
@[simp, grind =] theorem assiamouaDualEquiv_apply {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp1 : 1 < p) (hp : p ≠ ∞) (θ : AssiamouaSpace G (StrongDual ℂ A) q) :
    assiamouaDualEquiv (G := G) (A := A) hp1 hp θ = assiamouaDualMap hp θ := by
  ext φ
  have hq : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp1).ne
  have hto : assiamouaToLpDual (G := G) (A := A) q θ = assiamouaEquivLp hq θ :=
    lp.ext (funext fun ⟨σ, j, i⟩ ↦ by rw [assiamouaToLpDual_apply, assiamouaEquivLp_apply])
  rw [assiamouaDualEquiv, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    strongDualCongr_apply, lpDualEquiv_apply, assiamouaDualMap]
  change lpDualPairing p q (assiamouaEquivLp hq θ) (assiamouaEquivLp hp φ) =
    strongDualCongr (assiamouaEquivLp hp) (lpDualPairing p q (assiamouaToLpDual q θ)) φ
  rw [strongDualCongr_apply, hto]

end DualMapAndIsomorphism

section EndpointOne

variable {G A : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- Exact isometric duality at `p = 1`: `StrongDual ℂ (AssiamouaSpace G A 1)` is isometrically
isomorphic to `lp (fun _ : (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) ↦
StrongDual ℂ A) ∞`. -/
noncomputable def assiamouaOneDualEquiv :
    StrongDual ℂ (AssiamouaSpace G A 1) ≃ₗᵢ[ℂ]
      lp (fun _ : (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) ↦
        StrongDual ℂ A) ∞ :=
  (strongDualCongr (assiamouaEquivLp (G := G) (A := A) ENNReal.one_ne_top)).symm.trans
    lpDualInftyEquiv.symm

/-- Evaluation of `assiamouaOneDualEquiv.symm` on an Assiamoua-1 element. -/
theorem assiamouaOneDualEquiv_symm_apply
    (c : lp (fun _ : (Σ σ : UnitaryDual G, Fin (repDimNat σ) × Fin (repDimNat σ)) ↦
      StrongDual ℂ A) ∞)
    (φ : AssiamouaSpace G A 1) :
    assiamouaOneDualEquiv.symm c φ = ∑' σ : UnitaryDual G, (repDimNat σ : ℂ) *
      ∑ i : Fin (repDimNat σ), ∑ j : Fin (repDimNat σ),
        c ⟨σ, j, i⟩ (φ σ (repBasis σ j) (repBasis σ i)) := by
  have hsymm : assiamouaOneDualEquiv.symm c =
      strongDualCongr (assiamouaEquivLp ENNReal.one_ne_top) (lpDualInftyEquiv (A := A) c) := by
    rw [LinearIsometryEquiv.symm_apply_eq, assiamouaOneDualEquiv, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [hsymm, strongDualCongr_apply, lpDualInftyEquiv_apply, lpDualPairing_apply,
    (summable_lpDualPairing c (assiamouaEquivLp ENNReal.one_ne_top φ)).tsum_sigma]
  refine tsum_congr fun σ ↦ ?_
  rw [tsum_fintype, Fintype.sum_prod_type]
  have hterm : ∀ j i : Fin (repDimNat σ),
      (c ⟨σ, j, i⟩) (assiamouaEquivLp ENNReal.one_ne_top φ ⟨σ, j, i⟩) =
        (repDimNat σ : ℂ) * c ⟨σ, j, i⟩ (φ σ (repBasis σ j) (repBasis σ i)) := fun j i ↦ by
    simp only [assiamouaEquivLp_apply, ENNReal.toReal_one, div_one, Real.rpow_one]
    rw [ContinuousLinearMap.map_smul_of_tower, Complex.real_smul, Complex.ofReal_natCast]
  simp_rw [hterm, ← Finset.mul_sum]; rw [Finset.sum_comm]

private lemma assiamouaOneDualEquiv_symm_toLpDual (θ : AssiamouaSpace G (StrongDual ℂ A) ∞) :
    assiamouaOneDualEquiv.symm (assiamouaToLpDual ∞ θ) =
      assiamouaDualMap (G := G) (A := A) (p := 1) (q := ∞) ENNReal.one_ne_top θ := by
  ext φ; rw [assiamouaOneDualEquiv_symm_apply, assiamouaDualMap_apply]
  refine tsum_congr fun σ ↦ ?_; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [assiamouaToLpDual_apply]

private lemma assiamouaOneDualEquiv_assiamouaDualMap (θ : AssiamouaSpace G (StrongDual ℂ A) ∞) :
    assiamouaOneDualEquiv (assiamouaDualMap (G := G) (A := A) (p := 1) (q := ∞)
      ENNReal.one_ne_top θ) = assiamouaToLpDual ∞ θ :=
  assiamouaOneDualEquiv.symm.injective (by
    rw [assiamouaOneDualEquiv.symm_apply_apply, assiamouaOneDualEquiv_symm_toLpDual])

/-- Applying `assiamouaOneDualEquiv` to `assiamouaDualMap (p := 1) θ` extracts the basis matrix
entries of `θ`. -/
@[simp, grind =] theorem assiamouaOneDualEquiv_assiamouaDualMap_apply
    (θ : AssiamouaSpace G (StrongDual ℂ A) ∞) (σ : UnitaryDual G) (j i : Fin (repDimNat σ)) :
    assiamouaOneDualEquiv (assiamouaDualMap (G := G) (A := A) (p := 1) (q := ∞)
      ENNReal.one_ne_top θ) ⟨σ, j, i⟩ = θ σ (repBasis σ j) (repBasis σ i) := by
  rw [assiamouaOneDualEquiv_assiamouaDualMap]; simp [assiamouaToLpDual_apply]

/-- When `repDimNat σ = 1`, the operator norm on `SesqMap (repSpace σ) B` equals the norm of
its unique basis matrix entry `(e₀, e₀)`. -/
theorem norm_sesqMap_eq_norm_basis_zero {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {σ : UnitaryDual G} (hd : repDimNat σ = 1) (ψ : SesqMap (repSpace σ) B) :
    ‖ψ‖ = ‖ψ (repBasis σ ⟨0, repDimNat_pos σ⟩) (repBasis σ ⟨0, repDimNat_pos σ⟩)‖ := by
  let k₀ : Fin (repDimNat σ) := ⟨0, repDimNat_pos σ⟩
  refine le_antisymm ?_ (norm_sesqMap_basis_le σ ψ k₀ k₀)
  refine sesqMap_opNorm_le_bound (norm_nonneg _) fun ξ η ↦ ?_
  rw [sesqMap_apply_eq_sum_basis σ ψ ξ η]
  have huniq : ∀ j : Fin (repDimNat σ), j = k₀ := fun j ↦ Fin.ext (by omega)
  rw [Finset.sum_eq_single k₀ (fun j _ hj ↦ absurd (huniq j) hj)
      (fun h ↦ absurd (Finset.mem_univ k₀) h),
    Finset.sum_eq_single k₀ (fun i _ hi ↦ absurd (huniq i) hi)
      (fun h ↦ absurd (Finset.mem_univ k₀) h), norm_smul, norm_mul]
  have h1 : ‖⟪repBasis σ k₀, ξ⟫_ℂ‖ ≤ ‖ξ‖ := by
    simpa [(repBasis σ).orthonormal.1 k₀] using norm_inner_le_norm (repBasis σ k₀) ξ
  have h2 : ‖⟪η, repBasis σ k₀⟫_ℂ‖ ≤ ‖η‖ := by
    simpa [(repBasis σ).orthonormal.1 k₀] using norm_inner_le_norm η (repBasis σ k₀)
  calc ‖⟪repBasis σ k₀, ξ⟫_ℂ‖ * ‖⟪η, repBasis σ k₀⟫_ℂ‖ * ‖ψ (repBasis σ k₀) (repBasis σ k₀)‖
      ≤ ‖ξ‖ * ‖η‖ * ‖ψ (repBasis σ k₀) (repBasis σ k₀)‖ := by gcongr
    _ = ‖ψ (repBasis σ k₀) (repBasis σ k₀)‖ * ‖ξ‖ * ‖η‖ := by ring

/-- When `G` is a commutative topological group, `assiamouaDualMap` at `p = 1, q = ∞` upgrades to
a surjective linear isometry `AssiamouaSpace G (StrongDual ℂ A) ∞ ≃ₗᵢ[ℂ]
StrongDual ℂ (AssiamouaSpace G A 1)`. -/
noncomputable def assiamouaDualOneAbelianEquiv {H : Type*} [CommGroup H] [TopologicalSpace H] :
    AssiamouaSpace H (StrongDual ℂ A) ∞ ≃ₗᵢ[ℂ] StrongDual ℂ (AssiamouaSpace H A 1) :=
  let e : AssiamouaSpace H (StrongDual ℂ A) ∞ ≃ₗᵢ[ℂ]
      lp (fun _ : (Σ σ : UnitaryDual H, Fin (repDimNat σ) × Fin (repDimNat σ)) ↦
        StrongDual ℂ A) ∞ :=
    { toLinearMap := (assiamouaToLpDual (G := H) (A := A) ∞).toLinearMap
      invFun c := ⟨fun σ ↦ sesqMapOfMatrix σ fun j i ↦ c ⟨σ, j, i⟩, by
        rw [memAssiamoua_top_iff]; refine ⟨‖c‖, ?_⟩; rintro _ ⟨σ, rfl⟩; dsimp only
        rw [norm_sesqMap_eq_norm_basis_zero (repDimNat_eq_one_of_commGroup σ),
          sesqMapOfMatrix_basis]
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero c _⟩
      left_inv θ := by
        refine AssiamouaSpace.ext (funext fun σ ↦ ?_)
        change (sesqMapOfMatrix σ fun j i ↦
            assiamouaToLpDual (G := H) (A := A) ∞ θ ⟨σ, j, i⟩) = θ σ
        refine sesqMap_ext_basis fun j i ↦ ?_; simp [assiamouaToLpDual_apply]
      right_inv c := lp.ext (funext fun ⟨σ, j, i⟩ ↦ by simp [assiamouaToLpDual_apply])
      norm_map' θ := by
        refine le_antisymm (norm_assiamouaToLpDual_le θ) ?_
        rw [norm_assiamouaSpace_top]; refine ciSup_le fun σ ↦ ?_
        rw [norm_sesqMap_eq_norm_basis_zero (repDimNat_eq_one_of_commGroup σ)]
        have h : ‖θ σ (repBasis σ ⟨0, repDimNat_pos σ⟩) (repBasis σ ⟨0, repDimNat_pos σ⟩)‖ =
            ‖assiamouaToLpDual (G := H) (A := A) ∞ θ ⟨σ, ⟨0, repDimNat_pos σ⟩,
              ⟨0, repDimNat_pos σ⟩⟩‖ := by simp [assiamouaToLpDual_apply]
        rw [h]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ _ }
  e.trans assiamouaOneDualEquiv.symm

/-- `assiamouaDualOneAbelianEquiv` agrees with `assiamouaDualMap` at `p = 1`. -/
@[simp, grind =] theorem assiamouaDualOneAbelianEquiv_apply
    {H : Type*} [CommGroup H] [TopologicalSpace H] (θ : AssiamouaSpace H (StrongDual ℂ A) ∞) :
    assiamouaDualOneAbelianEquiv (A := A) θ =
      assiamouaDualMap (G := H) (A := A) (p := 1) (q := ∞) ENNReal.one_ne_top θ := by
  have h1 : assiamouaDualOneAbelianEquiv (A := A) θ =
      assiamouaOneDualEquiv.symm (assiamouaToLpDual (G := H) (A := A) ∞ θ) := by
    rw [assiamouaDualOneAbelianEquiv, LinearIsometryEquiv.trans_apply]; rfl
  rw [h1, assiamouaOneDualEquiv_symm_toLpDual]

end EndpointOne

section CounterexamplePerm3

/-- Any compact group admitting an irreducible unitary representation of dimension at least `2`
witnesses non-isometry of `assiamouaDualMap` at `p = 1, q = ∞` and `A = ℂ`. -/
theorem exists_counterexample_assiamouaDualMap_one_of_dim_ge_two {G : Type*} [Group G]
    [TopologicalSpace G] (hdim : ∃ σ : UnitaryDual G, 2 ≤ repDimNat σ) :
    ∃ θ : AssiamouaSpace G (StrongDual ℂ ℂ) ∞,
      ‖assiamouaDualMap (G := G) (A := ℂ) (p := 1) (q := ∞) ENNReal.one_ne_top θ‖ = 1 ∧
        Real.sqrt 2 ≤ ‖θ‖ ∧
        ‖assiamouaDualMap (G := G) (A := ℂ) (p := 1) (q := ∞) ENNReal.one_ne_top θ‖ ≠ ‖θ‖ := by
  classical
  obtain ⟨σ, hσ⟩ := hdim
  let i₀ : Fin (repDimNat σ) := ⟨0, by omega⟩; let i₁ : Fin (repDimNat σ) := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let M (τ : UnitaryDual G) (j i : Fin (repDimNat τ)) : StrongDual ℂ ℂ :=
    if τ = σ ∧ j.1 = 0 ∧ (i.1 = 0 ∨ i.1 = 1) then ContinuousLinearMap.id ℂ ℂ else 0
  let θ_raw : AssiamouaAmbient G (StrongDual ℂ ℂ) := fun τ ↦ sesqMapOfMatrix τ (M τ)
  have hθ_mem : MemAssiamoua G (StrongDual ℂ ℂ) ∞ θ_raw := by
    rw [memAssiamoua_top_iff]; refine ⟨‖θ_raw σ‖, ?_⟩; rintro _ ⟨τ, rfl⟩
    by_cases hτ : τ = σ
    · subst hτ; exact le_rfl
    · have h0 : θ_raw τ = 0 := sesqMap_ext_basis fun j i ↦ by
        simp [θ_raw, sesqMapOfMatrix_basis, M, hτ]
      change ‖θ_raw τ‖ ≤ ‖θ_raw σ‖; rw [h0, norm_zero]; exact norm_nonneg _
  let θ : AssiamouaSpace G (StrongDual ℂ ℂ) ∞ := ⟨θ_raw, hθ_mem⟩
  have hTθ : ‖assiamouaDualMap (G := G) (A := ℂ) (p := 1) (q := ∞)
      ENNReal.one_ne_top θ‖ = 1 := by
    rw [← (assiamouaOneDualEquiv (G := G) (A := ℂ)).norm_map,
      assiamouaOneDualEquiv_assiamouaDualMap]
    refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun ⟨τ, j, i⟩ ↦ ?_) ?_
    · change ‖((repDimNat τ : ℝ) ^ (1 / (∞ : ℝ≥0∞).toReal)) •
          θ_raw τ (repBasis τ j) (repBasis τ i)‖ ≤ 1
      simp only [ENNReal.toReal_top, div_zero, Real.rpow_zero, one_smul, θ_raw,
        sesqMapOfMatrix_basis]
      dsimp [M]; split_ifs
      · exact ContinuousLinearMap.norm_id_le
      · simp
    · have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero
        (assiamouaToLpDual (G := G) (A := ℂ) ∞ θ) ⟨σ, i₀, i₀⟩
      have hid : ‖assiamouaToLpDual (G := G) (A := ℂ) ∞ θ ⟨σ, i₀, i₀⟩‖ = 1 := by
        change ‖((repDimNat σ : ℝ) ^ (1 / (∞ : ℝ≥0∞).toReal)) •
            θ_raw σ (repBasis σ i₀) (repBasis σ i₀)‖ = 1
        simp [ENNReal.toReal_top, θ_raw, sesqMapOfMatrix_basis, M, i₀, ContinuousLinearMap.norm_id]
      linarith
  have hθ_ge : Real.sqrt 2 ≤ ‖θ‖ := by
    let e₀ := repBasis σ i₀; let e₁ := repBasis σ i₁
    let c : ℝ := (Real.sqrt 2)⁻¹; let η : repSpace σ := (c : ℂ) • (e₀ + e₁)
    have hsqrt_pos : 0 < Real.sqrt 2 := by positivity
    have hsum_norm : ‖e₀ + e₁‖ = Real.sqrt 2 := (sq_eq_sq₀ (norm_nonneg _) hsqrt_pos.le).mp <| by
      rw [@norm_add_sq ℂ _ _ _ _ e₀ e₁, (repBasis σ).orthonormal.2 hi_ne,
        (repBasis σ).orthonormal.1 i₀, (repBasis σ).orthonormal.1 i₁, Real.sq_sqrt zero_le_two]
      simp; norm_num
    have hη_norm : ‖η‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ c), hsum_norm,
        inv_mul_cancel₀ hsqrt_pos.ne']
    have hval : θ σ e₀ η = ((Real.sqrt 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ := by
      change θ_raw σ e₀ η = _; dsimp only [θ_raw]
      rw [sesqMapOfMatrix_apply, Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_add i₀ i₁ hi_ne]
        · have hη0 : ⟪η, repBasis σ i₀⟫_ℂ = (c : ℂ) := by
            simp only [η, inner_smul_left, Complex.conj_ofReal, inner_add_left]
            rw [OrthonormalBasis.inner_eq_one (repBasis σ) i₀,
              (repBasis σ).orthonormal.2 hi_ne.symm, add_zero, mul_one]
          have hη1 : ⟪η, repBasis σ i₁⟫_ℂ = (c : ℂ) := by
            simp only [η, inner_smul_left, Complex.conj_ofReal, inner_add_left]
            rw [(repBasis σ).orthonormal.2 hi_ne, OrthonormalBasis.inner_eq_one (repBasis σ) i₁,
              zero_add, mul_one]
          rw [show M σ i₀ i₀ = ContinuousLinearMap.id ℂ ℂ by simp [M, i₀],
            show M σ i₀ i₁ = ContinuousLinearMap.id ℂ ℂ by simp [M, i₀, i₁],
            OrthonormalBasis.inner_eq_one (repBasis σ) i₀, hη0, hη1, one_mul, ← add_smul,
            ← Complex.ofReal_add]
          congr 2; dsimp [c]
          rw [show c + c = 2 * c by ring, mul_inv_eq_iff_eq_mul₀ hsqrt_pos.ne',
            Real.mul_self_sqrt zero_le_two]
        · intro i _ ⟨hi0, hi1⟩
          have h0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          have h1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h); simp [M, h0, h1]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j _ hj; exact Finset.sum_eq_zero fun i _ ↦ by
          rw [(repBasis σ).orthonormal.2 hj, zero_mul, zero_smul]
      · intro hj; exact absurd (Finset.mem_univ i₀) hj
    have hnorm_val : ‖θ σ e₀ η‖ = Real.sqrt 2 := by
      rw [hval, norm_smul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
        ContinuousLinearMap.norm_id, mul_one]
    calc Real.sqrt 2 = ‖θ σ e₀ η‖ := hnorm_val.symm
      _ ≤ ‖θ σ‖ * ‖e₀‖ * ‖η‖ := norm_sesqMap_apply_le (θ σ) e₀ η
      _ ≤ ‖θ σ‖ * 1 * 1 := by gcongr; exact ((repBasis σ).orthonormal.1 i₀).le
      _ = ‖θ σ‖ := by ring
      _ ≤ ‖θ‖ := norm_apply_le_norm_top θ σ
  exact ⟨θ, hTθ, hθ_ge, by have : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith⟩

/-- Explicit counterexample at `p = 1` on `G = Equiv.Perm (Fin 3)` (with the discrete topology)
and `A = ℂ`, showing `‖assiamouaDualMap (p := 1) θ‖ = 1` while `Real.sqrt 2 ≤ ‖θ‖`. -/
theorem exists_counterexample_assiamouaDualMap_one_perm3 :
    ∃ θ : AssiamouaSpace (Equiv.Perm (Fin 3)) (StrongDual ℂ ℂ) ∞,
      ‖assiamouaDualMap (G := Equiv.Perm (Fin 3)) (A := ℂ) (p := 1) (q := ∞)
          ENNReal.one_ne_top θ‖ = 1 ∧ Real.sqrt 2 ≤ ‖θ‖ ∧
        ‖assiamouaDualMap (G := Equiv.Perm (Fin 3)) (A := ℂ) (p := 1) (q := ∞)
          ENNReal.one_ne_top θ‖ ≠ ‖θ‖ :=
  exists_counterexample_assiamouaDualMap_one_of_dim_ge_two exists_repDimNat_ge_two_perm3

/-- The canonical duality map `assiamouaDualMap` at `p = 1, q = ∞` fails to be an isometry on
`G = Equiv.Perm (Fin 3)` (with the discrete topology) and `A = ℂ`. -/
theorem not_isometry_assiamouaDualMap_one_perm3 :
    ¬ Isometry (assiamouaDualMap (G := Equiv.Perm (Fin 3)) (A := ℂ) (p := 1) (q := ∞)
      ENNReal.one_ne_top) := by
  intro hiso; obtain ⟨θ, _, _, hne⟩ := exists_counterexample_assiamouaDualMap_one_perm3
  exact hne <| by simpa [dist_zero_right, map_zero] using hiso.dist_eq θ 0

end CounterexamplePerm3
end TopologicalProperties
end Papers.arxiv_2410_15211
