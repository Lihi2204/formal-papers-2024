module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v3), https://arxiv.org/abs/2404.19305v3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Papers.arxiv_2404_19305.DerivedQuantities
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimensional Euclidean Vector Spaces and Vector Quantities

This module develops finite-dimensional real Euclidean vector spaces whose inner products and
norms take values in one-dimensional scalar quantity ranges under standard Lean axioms. It
formalizes tensoring a dimensional Euclidean space by another scalar quantity range, the
dimensional norm, the dimensionless real-valued Euclidean space (including explicit
`InnerProductSpace.Core`, `NormedAddCommGroup`, and `InnerProductSpace ℝ` structures on
`V ⊗[ℝ] Module.Dual ℝ 𝒱`), Cauchy–Schwarz and triangle inequalities, direction-magnitude
decomposition, and equal-length orthogonal basis expansions.

## Main declarations

* `Papers.arxiv_2404_19305.DimEuclideanSpace`: `d`-dimensional real Euclidean vector space `V`
  with scalar product taking values in `𝒱 ⊗[ℝ] 𝒱` over a positive ray `P𝒱`.
* `Papers.arxiv_2404_19305.ThreeDimEuclideanSpace` and
  `Papers.arxiv_2404_19305.OneDimEuclideanSpace`: three- and one-dimensional specializations.
* `Papers.arxiv_2404_19305.DimEuclideanSpace.ofFin`: concrete coordinate model on `Fin d → ℝ`.
* `Papers.arxiv_2404_19305.DimEuclideanSpace.tensorScalar`: scalar-range tensor product space
  `V ⊗[ℝ] 𝒰` over `tensorPos P𝒱 P𝒰`.
* `Papers.arxiv_2404_19305.DimEuclideanSpace.dimNorm`: dimensional norm `‖v‖ ∈ 𝒱`.
* `Papers.arxiv_2404_19305.DimEuclideanSpace.dimlessInner`,
  `Papers.arxiv_2404_19305.DimEuclideanSpace.dimlessInnerCore`,
  `Papers.arxiv_2404_19305.DimEuclideanSpace.dimlessNormedAddCommGroup`, and
  `Papers.arxiv_2404_19305.DimEuclideanSpace.dimlessInnerProductSpace`: canonical real-valued
  inner product and induced `InnerProductSpace ℝ` structure on `V ⊗[ℝ] Module.Dual ℝ 𝒱`.
* `Papers.arxiv_2404_19305.DimEuclideanSpace.direction` and
  `Papers.arxiv_2404_19305.contractDimless`: unit direction vector in `V ⊗[ℝ] Module.Dual ℝ 𝒱`
  and contraction recovering `v` from direction and magnitude.
* `Papers.arxiv_2404_19305.DimEuclideanSpace.exists_orthogonal_basis_of_equal_norm` and
  `Papers.arxiv_2404_19305.DimEuclideanSpace.eq_sum_contractDimless_orthonormalBasis`:
  existence of equal-length orthogonal bases and dimensional component decomposition.
* `Papers.arxiv_2404_19305.dimEuclideanSpace_three_witness`: non-vacuous three-dimensional
  witness on `Fin 3 → ℝ`.

## Source correspondence

* `SSPDRevision.tex`, Section `sec:VQ` (lines 858–937): equations `defscalar`, `defscalarW1`,
  `defscalarW2`, `defnorm`, `dirmag`, and `repv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19305

open Module TensorProduct FiniteDimensional

/-! ### Helper lemmas for tensoring with one-dimensional scalar spaces -/

private theorem tmul_comm_of_finrank_eq_one {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hdim : Module.finrank ℝ W = 1) (w₁ w₂ : W) :
    w₁ ⊗ₜ[ℝ] w₂ = w₂ ⊗ₜ[ℝ] w₁ := by
  have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hdim
  obtain ⟨e, he⟩ := exists_ne (0 : W)
  have hw₁ := (coordOfNonzero_smul_gen hdim he w₁).symm
  have hw₂ := (coordOfNonzero_smul_gen hdim he w₂).symm
  conv_lhs => rw [hw₁, hw₂]
  conv_rhs => rw [hw₂, hw₁]
  rw [smul_tmul_smul, smul_tmul_smul, mul_comm]

private theorem exists_eq_tmul_of_finrank_eq_one {V 𝒰 : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup 𝒰] [Module ℝ 𝒰] (hdim : Module.finrank ℝ 𝒰 = 1) {u₀ : 𝒰} (hu₀ : u₀ ≠ 0)
    (w : V ⊗[ℝ] 𝒰) : ∃ v : V, w = v ⊗ₜ[ℝ] u₀ := by
  refine TensorProduct.inductionOn w ?_ ?_
  · intro v u
    exact ⟨coordOfNonzero hdim hu₀ u • v, by rw [smul_tmul, coordOfNonzero_smul_gen]⟩
  · rintro x y ⟨vx, rfl⟩ ⟨vy, rfl⟩
    exact ⟨vx + vy, (add_tmul vx vy u₀).symm⟩

/-- Linear equivalence `V ≃ₗ[ℝ] V ⊗[ℝ] 𝒰` sending `v` to `v ⊗ₜ u₀` for a nonzero unit `u₀` in a
one-dimensional real scalar space `𝒰`. -/
noncomputable def rTensorUnitEquiv (V : Type*) [AddCommGroup V] [Module ℝ V]
    {𝒰 : Type*} [AddCommGroup 𝒰] [Module ℝ 𝒰] (hdim : Module.finrank ℝ 𝒰 = 1)
    {u₀ : 𝒰} (hu₀ : u₀ ≠ 0) : V ≃ₗ[ℝ] (V ⊗[ℝ] 𝒰) :=
  LinearEquiv.ofLinearMap
    ((TensorProduct.mk ℝ V 𝒰).flip u₀)
    ((TensorProduct.rid ℝ V).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (coordOfNonzero hdim hu₀))
    (LinearMap.ext fun w ↦ by
      obtain ⟨v, rfl⟩ := exists_eq_tmul_of_finrank_eq_one hdim hu₀ w
      simp)
    (LinearMap.ext fun v ↦ by simp)

@[simp]
theorem rTensorUnitEquiv_apply (V : Type*) [AddCommGroup V] [Module ℝ V]
    {𝒰 : Type*} [AddCommGroup 𝒰] [Module ℝ 𝒰] (hdim : Module.finrank ℝ 𝒰 = 1)
    {u₀ : 𝒰} (hu₀ : u₀ ≠ 0) (v : V) :
    rTensorUnitEquiv V hdim hu₀ v = v ⊗ₜ[ℝ] u₀ := by
  unfold rTensorUnitEquiv; rfl

@[simp]
theorem rTensorUnitEquiv_symm_tmul (V : Type*) [AddCommGroup V] [Module ℝ V]
    {𝒰 : Type*} [AddCommGroup 𝒰] [Module ℝ 𝒰] (hdim : Module.finrank ℝ 𝒰 = 1)
    {u₀ : 𝒰} (hu₀ : u₀ ≠ 0) (v : V) (u : 𝒰) :
    (rTensorUnitEquiv V hdim hu₀).symm (v ⊗ₜ[ℝ] u) = coordOfNonzero hdim hu₀ u • v := by
  unfold rTensorUnitEquiv; simp

private def tensorBilin {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] [AddCommGroup N₁] [Module ℝ N₁]
    [AddCommGroup N₂] [Module ℝ N₂]
    (B₁ : M₁ →ₗ[ℝ] M₁ →ₗ[ℝ] N₁) (B₂ : M₂ →ₗ[ℝ] M₂ →ₗ[ℝ] N₂) :
    (M₁ ⊗[ℝ] M₂) →ₗ[ℝ] (M₁ ⊗[ℝ] M₂) →ₗ[ℝ] (N₁ ⊗[ℝ] N₂) :=
  TensorProduct.lift <|
    LinearMap.mk₂ ℝ (fun m₁ m₂ ↦ TensorProduct.map (B₁ m₁) (B₂ m₂))
      (fun a₁ a₂ b ↦ TensorProduct.ext' fun x y ↦ by simp [add_tmul])
      (fun c a b ↦ TensorProduct.ext' fun x y ↦ by simp [smul_tmul'])
      (fun a b₁ b₂ ↦ TensorProduct.ext' fun x y ↦ by simp [tmul_add])
      (fun c a b ↦ TensorProduct.ext' fun x y ↦ by simp [tmul_smul])

@[simp]
private theorem tensorBilin_tmul {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] [AddCommGroup N₁] [Module ℝ N₁]
    [AddCommGroup N₂] [Module ℝ N₂]
    (B₁ : M₁ →ₗ[ℝ] M₁ →ₗ[ℝ] N₁) (B₂ : M₂ →ₗ[ℝ] M₂ →ₗ[ℝ] N₂)
    (m₁ m₁' : M₁) (m₂ m₂' : M₂) :
    tensorBilin B₁ B₂ (m₁ ⊗ₜ[ℝ] m₂) (m₁' ⊗ₜ[ℝ] m₂') = B₁ m₁ m₁' ⊗ₜ[ℝ] B₂ m₂ m₂' := by
  unfold tensorBilin
  simp

/-! ### Dimensional Euclidean spaces and concrete coordinate model -/

/-- A `d`-dimensional real Euclidean vector space `V` whose symmetric positive-definite inner
product takes values in `𝒱 ⊗[ℝ] 𝒱` over a one-dimensional scalar positive ray `P𝒱 ⊆ 𝒱`. -/
structure DimEuclideanSpace (d : ℕ) {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱]
    (P𝒱 : Set 𝒱) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The scalar quantity space `𝒱` carries a one-dimensional positive ray `P𝒱`. -/
  posRay_𝒱 : IsOneDimPosRay P𝒱
  /-- The real vector space `V` has dimension `d`. -/
  finrank_V : Module.finrank ℝ V = d
  /-- Bilinear scalar product taking values in `𝒱 ⊗[ℝ] 𝒱`. -/
  inner : V →ₗ[ℝ] V →ₗ[ℝ] (𝒱 ⊗[ℝ] 𝒱)
  /-- Symmetry of the `𝒱 ⊗[ℝ] 𝒱`-valued scalar product. -/
  inner_symm : ∀ v₁ v₂, inner v₁ v₂ = inner v₂ v₁
  /-- Strict positivity on nonzero vectors: `⟨v, v⟩ ∈ P𝒱 ⊗ P𝒱`. -/
  inner_self_mem : ∀ v ≠ 0, inner v v ∈ tensorPos P𝒱 P𝒱

/-- Three-dimensional Euclidean vector space over a scalar quantity range. -/
abbrev ThreeDimEuclideanSpace {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱]
    (P𝒱 : Set 𝒱) (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  DimEuclideanSpace 3 P𝒱 V

/-- One-dimensional Euclidean vector space over a scalar quantity range. -/
abbrev OneDimEuclideanSpace {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱]
    (P𝒱 : Set 𝒱) (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  DimEuclideanSpace 1 P𝒱 V

/-- Canonical contraction multiplying a dimensionless vector in `V ⊗[ℝ] Module.Dual ℝ 𝒱` by a
scalar quantity in `𝒱` to produce a dimensional vector in `V`. -/
def contractDimless (𝒱 V : Type*) [AddCommGroup 𝒱] [Module ℝ 𝒱] [AddCommGroup V] [Module ℝ V] :
    ((V ⊗[ℝ] Module.Dual ℝ 𝒱) ⊗[ℝ] 𝒱) →ₗ[ℝ] V :=
  (TensorProduct.rid ℝ V).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id
      (cancelSingle 𝒱 ∘ₗ (TensorProduct.comm ℝ (Module.Dual ℝ 𝒱) 𝒱).toLinearMap) ∘ₗ
    (TensorProduct.assoc ℝ V (Module.Dual ℝ 𝒱) 𝒱).toLinearMap

theorem contractDimless_def (𝒱 V : Type*) [AddCommGroup 𝒱] [Module ℝ 𝒱]
    [AddCommGroup V] [Module ℝ V] :
    contractDimless 𝒱 V =
      (TensorProduct.rid ℝ V).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          (cancelSingle 𝒱 ∘ₗ (TensorProduct.comm ℝ (Module.Dual ℝ 𝒱) 𝒱).toLinearMap) ∘ₗ
        (TensorProduct.assoc ℝ V (Module.Dual ℝ 𝒱) 𝒱).toLinearMap := by
  unfold contractDimless; rfl

@[simp]
theorem contractDimless_tmul (𝒱 V : Type*) [AddCommGroup 𝒱] [Module ℝ 𝒱]
    [AddCommGroup V] [Module ℝ V] (v : V) (ρ : Module.Dual ℝ 𝒱) (q : 𝒱) :
    contractDimless 𝒱 V ((v ⊗ₜ[ℝ] ρ) ⊗ₜ[ℝ] q) = (ρ q) • v := by
  unfold contractDimless; simp

namespace DimEuclideanSpace

variable {d : ℕ} {𝒱 : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱] {P𝒱 : Set 𝒱}
  {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Finite-dimensionality of `V` whenever `0 < d`. -/
theorem finiteDimensional_of_pos (E : DimEuclideanSpace d P𝒱 V) (hd : 0 < d) :
    FiniteDimensional ℝ V :=
  FiniteDimensional.of_finrank_pos (E.finrank_V.symm ▸ hd)

/-- Vanishing of `⟨v, v⟩` characterizes the zero vector. -/
@[simp]
theorem inner_self_eq_zero_iff (E : DimEuclideanSpace d P𝒱 V) {v : V} :
    E.inner v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    exact (isOneDimPosRay_tensorPos E.posRay_𝒱 E.posRay_𝒱).ne_zero_of_mem
      (E.inner_self_mem v hv) h
  · rintro rfl
    simp

/-- Concrete `d`-dimensional coordinate Euclidean space on `Fin d → ℝ` induced by any positive
unit `u ∈ P𝒱`. -/
def ofFin (d : ℕ) (hP𝒱 : IsOneDimPosRay P𝒱) {u : 𝒱} (hu : u ∈ P𝒱) :
    DimEuclideanSpace d P𝒱 (Fin d → ℝ) where
  posRay_𝒱 := hP𝒱
  finrank_V := Module.finrank_fin_fun ℝ
  inner :=
    LinearMap.mk₂ ℝ (fun x y ↦ (∑ i : Fin d, x i * y i) • (u ⊗ₜ[ℝ] u))
      (fun x₁ x₂ y ↦ by simp [add_mul, Finset.sum_add_distrib, add_smul])
      (fun c x y ↦ by simp [mul_assoc, ← Finset.mul_sum, mul_smul])
      (fun x y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib, add_smul])
      (fun c x y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, mul_smul])
  inner_symm x y := by
    dsimp
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (y i)
  inner_self_mem x hx := by
    dsimp
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hsum : 0 < ∑ i : Fin d, x i * x i :=
      Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    rw [smul_tmul']
    exact tmul_mem_tensorPos (hP𝒱.smul_mem hsum hu) hu

@[simp]
theorem ofFin_inner_apply (d : ℕ) (hP𝒱 : IsOneDimPosRay P𝒱) {u : 𝒱} (hu : u ∈ P𝒱)
    (x y : Fin d → ℝ) :
    (ofFin d hP𝒱 hu).inner x y = (∑ i : Fin d, x i * y i) • (u ⊗ₜ[ℝ] u) := by
  unfold ofFin
  rfl

theorem ofFin_posRay_𝒱 (d : ℕ) (hP𝒱 : IsOneDimPosRay P𝒱) {u : 𝒱} (hu : u ∈ P𝒱) :
    (ofFin d hP𝒱 hu).posRay_𝒱 = hP𝒱 := rfl

/-! ### Scalar-range tensoring -/

/-- Multiplying vectors in `V` by another scalar quantity range `𝒰` yields a `d`-dimensional
Euclidean space `V ⊗[ℝ] 𝒰` over `tensorPos P𝒱 P𝒰`. -/
noncomputable def tensorScalar (E : DimEuclideanSpace d P𝒱 V)
    {𝒰 : Type*} [AddCommGroup 𝒰] [Module ℝ 𝒰] {P𝒰 : Set 𝒰} (hP𝒰 : IsOneDimPosRay P𝒰) :
    DimEuclideanSpace d (tensorPos P𝒱 P𝒰) (V ⊗[ℝ] 𝒰) where
  posRay_𝒱 := isOneDimPosRay_tensorPos E.posRay_𝒱 hP𝒰
  finrank_V := by
    rw [Module.finrank_tensorProduct, E.finrank_V, hP𝒰.finrank_eq_one, mul_one]
  inner :=
    LinearMap.compr₂ (tensorBilin E.inner (TensorProduct.mk ℝ 𝒰 𝒰))
      (TensorProduct.tensorTensorTensorComm ℝ 𝒱 𝒱 𝒰 𝒰).toLinearMap
  inner_symm := by
    intro w₁ w₂
    refine TensorProduct.inductionOn w₁ ?_ (fun x y hx hy ↦ by simp [map_add, hx, hy])
    intro v₁ u₁
    refine TensorProduct.inductionOn w₂ ?_ (fun x y hx hy ↦ by simp [map_add, hx, hy])
    intro v₂ u₂
    simp only [LinearMap.compr₂_apply, tensorBilin_tmul, TensorProduct.mk_apply,
      E.inner_symm v₁ v₂, tmul_comm_of_finrank_eq_one hP𝒰.finrank_eq_one u₁ u₂]
  inner_self_mem := by
    intro w hw
    obtain ⟨u₀, hu₀P⟩ := hP𝒰.nonempty
    have hu₀ : u₀ ≠ 0 := hP𝒰.ne_zero_of_mem hu₀P
    obtain ⟨v, rfl⟩ := exists_eq_tmul_of_finrank_eq_one hP𝒰.finrank_eq_one hu₀ w
    have hv : v ≠ 0 := fun hv0 ↦ hw (by simp [hv0])
    obtain ⟨q₁, hq₁, q₂, hq₂, hvv⟩ := mem_tensorPos_iff.mp (E.inner_self_mem v hv)
    simp only [LinearMap.compr₂_apply, tensorBilin_tmul, TensorProduct.mk_apply, hvv,
      LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul]
    exact tmul_mem_tensorPos (tmul_mem_tensorPos hq₁ hu₀P) (tmul_mem_tensorPos hq₂ hu₀P)

@[simp]
theorem tensorScalar_inner_tmul (E : DimEuclideanSpace d P𝒱 V)
    {𝒰 : Type*} [AddCommGroup 𝒰] [Module ℝ 𝒰] {P𝒰 : Set 𝒰} (hP𝒰 : IsOneDimPosRay P𝒰)
    (v₁ v₂ : V) (u₁ u₂ : 𝒰) :
    (E.tensorScalar hP𝒰).inner (v₁ ⊗ₜ[ℝ] u₁) (v₂ ⊗ₜ[ℝ] u₂) =
      TensorProduct.tensorTensorTensorComm ℝ 𝒱 𝒱 𝒰 𝒰
        (E.inner v₁ v₂ ⊗ₜ[ℝ] (u₁ ⊗ₜ[ℝ] u₂)) := by
  unfold tensorScalar
  simp

/-! ### Dimensional norm -/

/-- Dimensional norm `‖v‖ ∈ 𝒱` of a vector `v ∈ V`, equal to `0` for `v = 0` and to the canonical
positive square root `√⟨v, v⟩ ∈ P𝒱` for `v ≠ 0`. -/
noncomputable def dimNorm (E : DimEuclideanSpace d P𝒱 V) (v : V) : 𝒱 := by
  classical
  exact if hv : v = 0 then 0 else sqrtQuantity E.posRay_𝒱 (E.inner v v) (E.inner_self_mem v hv)

@[simp]
theorem dimNorm_zero (E : DimEuclideanSpace d P𝒱 V) : E.dimNorm 0 = 0 := by
  unfold dimNorm
  simp

theorem dimNorm_of_ne_zero (E : DimEuclideanSpace d P𝒱 V) {v : V} (hv : v ≠ 0) :
    E.dimNorm v = sqrtQuantity E.posRay_𝒱 (E.inner v v) (E.inner_self_mem v hv) := by
  unfold dimNorm
  simp [hv]

theorem dimNorm_mem_pos (E : DimEuclideanSpace d P𝒱 V) {v : V} (hv : v ≠ 0) :
    E.dimNorm v ∈ P𝒱 := by
  rw [E.dimNorm_of_ne_zero hv]
  exact sqrtQuantity_mem E.posRay_𝒱 (E.inner_self_mem v hv)

@[simp]
theorem dimNorm_eq_zero_iff (E : DimEuclideanSpace d P𝒱 V) {v : V} :
    E.dimNorm v = 0 ↔ v = 0 := by
  by_cases hv : v = 0
  · simp [hv]
  · exact ⟨fun h0 ↦ absurd h0 (E.posRay_𝒱.ne_zero_of_mem (E.dimNorm_mem_pos hv)),
      fun h0 ↦ absurd h0 hv⟩

theorem dimNorm_ne_zero_iff (E : DimEuclideanSpace d P𝒱 V) {v : V} :
    E.dimNorm v ≠ 0 ↔ v ≠ 0 :=
  not_iff_not.mpr E.dimNorm_eq_zero_iff

@[simp]
theorem dimNorm_tmul_self (E : DimEuclideanSpace d P𝒱 V) (v : V) :
    E.dimNorm v ⊗ₜ[ℝ] E.dimNorm v = E.inner v v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [E.dimNorm_of_ne_zero hv, sqrtQuantity_tmul_self]

theorem dimNorm_smul (E : DimEuclideanSpace d P𝒱 V) (c : ℝ) (v : V) :
    E.dimNorm (c • v) = |c| • E.dimNorm v := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases hv : v = 0
  · simp [hv]
  have hcv : c • v ≠ 0 := smul_ne_zero hc hv
  rw [E.dimNorm_of_ne_zero hcv]
  apply sqrtQuantity_eq_of_tmul_self E.posRay_𝒱 (E.inner_self_mem (c • v) hcv)
    (E.posRay_𝒱.smul_mem (abs_pos.mpr hc) (E.dimNorm_mem_pos hv))
  rw [smul_tmul_smul, abs_mul_abs_self, E.dimNorm_tmul_self]
  simp [mul_smul]

@[simp]
theorem dimNorm_neg (E : DimEuclideanSpace d P𝒱 V) (v : V) :
    E.dimNorm (-v) = E.dimNorm v := by
  rw [← neg_one_smul ℝ v, E.dimNorm_smul, abs_neg, abs_one, one_smul]

@[simp]
theorem tensorScalar_dimNorm_tmul (E : DimEuclideanSpace d P𝒱 V)
    {𝒰 : Type*} [AddCommGroup 𝒰] [Module ℝ 𝒰] {P𝒰 : Set 𝒰} (hP𝒰 : IsOneDimPosRay P𝒰)
    (v : V) {u : 𝒰} (hu : u ∈ P𝒰) :
    (E.tensorScalar hP𝒰).dimNorm (v ⊗ₜ[ℝ] u) = E.dimNorm v ⊗ₜ[ℝ] u := by
  by_cases hv : v = 0
  · simp [hv]
  have hmem : E.dimNorm v ⊗ₜ[ℝ] u ∈ tensorPos P𝒱 P𝒰 :=
    tmul_mem_tensorPos (E.dimNorm_mem_pos hv) hu
  have hsq : (E.dimNorm v ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] (E.dimNorm v ⊗ₜ[ℝ] u) =
      (E.tensorScalar hP𝒰).inner (v ⊗ₜ[ℝ] u) (v ⊗ₜ[ℝ] u) := by
    rw [tensorScalar_inner_tmul, ← E.dimNorm_tmul_self v,
      TensorProduct.tensorTensorTensorComm_tmul]
  have hvu : v ⊗ₜ[ℝ] u ≠ 0 := by
    intro h0
    have hsq0 : (E.dimNorm v ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] (E.dimNorm v ⊗ₜ[ℝ] u) = 0 := by simp [hsq, h0]
    exact (isOneDimPosRay_tensorPos (isOneDimPosRay_tensorPos E.posRay_𝒱 hP𝒰)
      (isOneDimPosRay_tensorPos E.posRay_𝒱 hP𝒰)).ne_zero_of_mem
      (tmul_mem_tensorPos hmem hmem) hsq0
  rw [(E.tensorScalar hP𝒰).dimNorm_of_ne_zero hvu]
  exact sqrtQuantity_eq_of_tmul_self (isOneDimPosRay_tensorPos E.posRay_𝒱 hP𝒰) _ hmem hsq

/-! ### Dimensionless Euclidean space, Cauchy–Schwarz, and triangle inequality -/

private noncomputable def cancelSquareEquiv (hdim : Module.finrank ℝ 𝒱 = 1) :
    ((𝒱 ⊗[ℝ] Module.Dual ℝ 𝒱) ⊗[ℝ] (𝒱 ⊗[ℝ] Module.Dual ℝ 𝒱)) ≃ₗ[ℝ] ℝ :=
  TensorProduct.congr (cancelSingleEquiv hdim) (cancelSingleEquiv hdim) ≪≫ₗ
    TensorProduct.lid ℝ ℝ

/-- Real-valued Euclidean inner product on the dimensionless space `V ⊗[ℝ] Module.Dual ℝ 𝒱`. -/
noncomputable def dimlessInner (E : DimEuclideanSpace d P𝒱 V) :
    (V ⊗[ℝ] Module.Dual ℝ 𝒱) →ₗ[ℝ] (V ⊗[ℝ] Module.Dual ℝ 𝒱) →ₗ[ℝ] ℝ :=
  LinearMap.compr₂ (E.tensorScalar (isOneDimPosRay_dualPos E.posRay_𝒱)).inner
    (cancelSquareEquiv E.posRay_𝒱.finrank_eq_one).toLinearMap

@[simp]
theorem dimlessInner_tmul (E : DimEuclideanSpace d P𝒱 V) (v₁ v₂ : V)
    (ρ₁ ρ₂ : Module.Dual ℝ 𝒱) :
    E.dimlessInner (v₁ ⊗ₜ[ℝ] ρ₁) (v₂ ⊗ₜ[ℝ] ρ₂) =
      TensorProduct.lid ℝ ℝ (TensorProduct.map ρ₁ ρ₂ (E.inner v₁ v₂)) := by
  unfold dimlessInner cancelSquareEquiv
  rw [LinearMap.compr₂_apply, tensorScalar_inner_tmul]
  refine TensorProduct.inductionOn (E.inner v₁ v₂) (fun q₁ q₂ ↦ ?_)
    (fun x y hx hy ↦ by simp [add_tmul, map_add, hx, hy])
  simp

theorem dimlessInner_tmul_self_vec (E : DimEuclideanSpace d P𝒱 V) (v : V)
    (ρ₁ ρ₂ : Module.Dual ℝ 𝒱) :
    E.dimlessInner (v ⊗ₜ[ℝ] ρ₁) (v ⊗ₜ[ℝ] ρ₂) = ρ₁ (E.dimNorm v) * ρ₂ (E.dimNorm v) := by
  rw [E.dimlessInner_tmul, ← E.dimNorm_tmul_self v, TensorProduct.map_tmul,
    TensorProduct.lid_tmul, smul_eq_mul]

theorem dimlessInner_symm (E : DimEuclideanSpace d P𝒱 V)
    (w₁ w₂ : V ⊗[ℝ] Module.Dual ℝ 𝒱) :
    E.dimlessInner w₁ w₂ = E.dimlessInner w₂ w₁ := by
  unfold dimlessInner
  rw [LinearMap.compr₂_apply, LinearMap.compr₂_apply,
    (E.tensorScalar (isOneDimPosRay_dualPos E.posRay_𝒱)).inner_symm]

theorem dimlessInner_self_pos (E : DimEuclideanSpace d P𝒱 V)
    {w : V ⊗[ℝ] Module.Dual ℝ 𝒱} (hw : w ≠ 0) :
    0 < E.dimlessInner w w := by
  unfold dimlessInner cancelSquareEquiv
  obtain ⟨z₁, hz₁, z₂, hz₂, hww⟩ := mem_tensorPos_iff.mp
    ((E.tensorScalar (isOneDimPosRay_dualPos E.posRay_𝒱)).inner_self_mem w hw)
  obtain ⟨q₁, hq₁, ρ₁, hρ₁, rfl⟩ := mem_tensorPos_iff.mp hz₁
  obtain ⟨q₂, hq₂, ρ₂, hρ₂, rfl⟩ := mem_tensorPos_iff.mp hz₂
  rw [LinearMap.compr₂_apply, hww]
  simpa using mul_pos (mem_dualPos_iff.mp hρ₁ q₁ hq₁) (mem_dualPos_iff.mp hρ₂ q₂ hq₂)

theorem dimlessInner_self_nonneg (E : DimEuclideanSpace d P𝒱 V)
    (w : V ⊗[ℝ] Module.Dual ℝ 𝒱) :
    0 ≤ E.dimlessInner w w := by
  by_cases hw : w = 0
  · simp [hw]
  · exact (E.dimlessInner_self_pos hw).le

@[simp]
theorem dimlessInner_self_eq_zero_iff (E : DimEuclideanSpace d P𝒱 V)
    {w : V ⊗[ℝ] Module.Dual ℝ 𝒱} :
    E.dimlessInner w w = 0 ↔ w = 0 := by
  constructor
  · intro h
    by_contra hw
    exact (E.dimlessInner_self_pos hw).ne' h
  · rintro rfl
    simp

/-- `InnerProductSpace.Core ℝ` structure on `V ⊗[ℝ] Module.Dual ℝ 𝒱` induced by
`E.dimlessInner` (kept as an explicit `@[instance_reducible]` definition rather than a global
instance). -/
@[instance_reducible]
noncomputable def dimlessInnerCore (E : DimEuclideanSpace d P𝒱 V) :
    InnerProductSpace.Core ℝ (V ⊗[ℝ] Module.Dual ℝ 𝒱) where
  inner x y := E.dimlessInner x y
  conj_inner_symm x y := by simp [E.dimlessInner_symm]
  re_inner_nonneg x := by simpa using E.dimlessInner_self_nonneg x
  add_left x y z := by simp
  smul_left x y r := by simp
  definite x hx := E.dimlessInner_self_eq_zero_iff.mp hx

/-- `NormedAddCommGroup` structure on `V ⊗[ℝ] Module.Dual ℝ 𝒱` induced by
`E.dimlessInnerCore` (kept as an explicit `@[instance_reducible]` definition rather than a global
instance). -/
@[reducible]
noncomputable def dimlessNormedAddCommGroup (E : DimEuclideanSpace d P𝒱 V) :
    NormedAddCommGroup (V ⊗[ℝ] Module.Dual ℝ 𝒱) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (V ⊗[ℝ] Module.Dual ℝ 𝒱) _ _ _
    E.dimlessInnerCore

/-- Genuine `InnerProductSpace ℝ` structure on `V ⊗[ℝ] Module.Dual ℝ 𝒱` induced by
`E.dimlessInnerCore` via `InnerProductSpace.ofCore` (kept as an explicit `@[reducible]`
definition rather than a global instance). -/
@[reducible]
noncomputable def dimlessInnerProductSpace (E : DimEuclideanSpace d P𝒱 V) :
    let _ : NormedAddCommGroup (V ⊗[ℝ] Module.Dual ℝ 𝒱) := E.dimlessNormedAddCommGroup
    InnerProductSpace ℝ (V ⊗[ℝ] Module.Dual ℝ 𝒱) :=
  InnerProductSpace.ofCore E.dimlessInnerCore.toCore

@[simp]
theorem dimlessInnerProductSpace_inner (E : DimEuclideanSpace d P𝒱 V)
    (w₁ w₂ : V ⊗[ℝ] Module.Dual ℝ 𝒱) :
    (let _ : NormedAddCommGroup (V ⊗[ℝ] Module.Dual ℝ 𝒱) := E.dimlessNormedAddCommGroup
    let _ : InnerProductSpace ℝ (V ⊗[ℝ] Module.Dual ℝ 𝒱) := E.dimlessInnerProductSpace
    Inner.inner ℝ w₁ w₂) = E.dimlessInner w₁ w₂ := by
  unfold dimlessInnerProductSpace dimlessInnerCore
  rfl

theorem dimlessNormedAddCommGroup_norm_sq (E : DimEuclideanSpace d P𝒱 V)
    (w : V ⊗[ℝ] Module.Dual ℝ 𝒱) :
    (let _ : NormedAddCommGroup (V ⊗[ℝ] Module.Dual ℝ 𝒱) := E.dimlessNormedAddCommGroup
    ‖w‖ ^ 2) = E.dimlessInner w w := by
  let _ : NormedAddCommGroup (V ⊗[ℝ] Module.Dual ℝ 𝒱) := E.dimlessNormedAddCommGroup
  let _ : InnerProductSpace ℝ (V ⊗[ℝ] Module.Dual ℝ 𝒱) := E.dimlessInnerProductSpace
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ), dimlessInnerProductSpace_inner]
  rfl

/-- Cauchy–Schwarz inequality for `dimlessInner`. -/
theorem dimlessInner_sq_le (E : DimEuclideanSpace d P𝒱 V)
    (w₁ w₂ : V ⊗[ℝ] Module.Dual ℝ 𝒱) :
    (E.dimlessInner w₁ w₂) ^ 2 ≤ E.dimlessInner w₁ w₁ * E.dimlessInner w₂ w₂ := by
  by_cases hw₂ : w₂ = 0
  · simp [hw₂]
  have hb : 0 < E.dimlessInner w₂ w₂ := E.dimlessInner_self_pos hw₂
  set a := E.dimlessInner w₁ w₂
  set b := E.dimlessInner w₂ w₂
  have hquad : 0 ≤ E.dimlessInner (b • w₁ - a • w₂) (b • w₁ - a • w₂) :=
    E.dimlessInner_self_nonneg _
  have hexp :
      E.dimlessInner (b • w₁ - a • w₂) (b • w₁ - a • w₂) =
        b * (E.dimlessInner w₁ w₁ * b - a ^ 2) := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      E.dimlessInner_symm w₂ w₁]
    ring
  rw [hexp] at hquad
  nlinarith

/-- Triangle inequality for `dimNorm` measured in any positive unit `u ∈ P𝒱`. -/
theorem rayRatio_dimNorm_add_le (E : DimEuclideanSpace d P𝒱 V) {u : 𝒱} (hu : u ∈ P𝒱)
    (v₁ v₂ : V) :
    rayRatio E.posRay_𝒱 hu (E.dimNorm (v₁ + v₂)) ≤
      rayRatio E.posRay_𝒱 hu (E.dimNorm v₁) + rayRatio E.posRay_𝒱 hu (E.dimNorm v₂) := by
  let ρ := dualInv E.posRay_𝒱.finrank_eq_one u (E.posRay_𝒱.ne_zero_of_mem hu)
  have hρ_eq : ∀ q : 𝒱, rayRatio E.posRay_𝒱 hu q = ρ q := fun q ↦ by
    rw [rayRatio_eq_iff, dualInv_apply, coordOfNonzero_smul_gen]
  have hρ_nonneg : ∀ v : V, 0 ≤ ρ (E.dimNorm v) := fun v ↦ by
    by_cases hv : v = 0
    · simp [hv]
    · exact (mem_dualPos_iff.mp (dualInv_mem_dualPos E.posRay_𝒱 hu)
        (E.dimNorm v) (E.dimNorm_mem_pos hv)).le
  rw [hρ_eq, hρ_eq, hρ_eq]
  have h01 := hρ_nonneg v₁
  have h02 := hρ_nonneg v₂
  have h12 := hρ_nonneg (v₁ + v₂)
  have hcs := E.dimlessInner_sq_le (v₁ ⊗ₜ[ℝ] ρ) (v₂ ⊗ₜ[ℝ] ρ)
  rw [E.dimlessInner_tmul_self_vec, E.dimlessInner_tmul_self_vec] at hcs
  have hd_le : E.dimlessInner (v₁ ⊗ₜ[ℝ] ρ) (v₂ ⊗ₜ[ℝ] ρ) ≤
      ρ (E.dimNorm v₁) * ρ (E.dimNorm v₂) := by
    by_contra! hlt
    have hprod_nonneg : 0 ≤ ρ (E.dimNorm v₁) * ρ (E.dimNorm v₂) := mul_nonneg h01 h02
    nlinarith
  have h1 := E.dimlessInner_tmul_self_vec (v₁ + v₂) ρ ρ
  rw [add_tmul] at h1
  simp only [map_add, LinearMap.add_apply, E.dimlessInner_tmul_self_vec,
    E.dimlessInner_symm (v₂ ⊗ₜ[ℝ] ρ) (v₁ ⊗ₜ[ℝ] ρ)] at h1
  nlinarith

/-! ### Direction-magnitude decomposition and equal-length orthogonal bases -/

/-- Unit direction `v / ‖v‖ ∈ V ⊗[ℝ] Module.Dual ℝ 𝒱` of a nonzero vector `v ∈ V`. -/
noncomputable def direction (E : DimEuclideanSpace d P𝒱 V) (v : V) (hv : v ≠ 0) :
    V ⊗[ℝ] Module.Dual ℝ 𝒱 :=
  v ⊗ₜ[ℝ] dualInv E.posRay_𝒱.finrank_eq_one (E.dimNorm v) (E.dimNorm_ne_zero_iff.mpr hv)

theorem direction_def (E : DimEuclideanSpace d P𝒱 V) (v : V) (hv : v ≠ 0) :
    E.direction v hv =
      v ⊗ₜ[ℝ] dualInv E.posRay_𝒱.finrank_eq_one (E.dimNorm v)
        (E.dimNorm_ne_zero_iff.mpr hv) := by
  unfold direction
  rfl

/-- Every direction vector has unit norm in the dimensionless Euclidean space. -/
@[simp]
theorem dimlessInner_direction_self (E : DimEuclideanSpace d P𝒱 V) {v : V} (hv : v ≠ 0) :
    E.dimlessInner (E.direction v hv) (E.direction v hv) = 1 := by
  rw [E.direction_def, E.dimlessInner_tmul_self_vec, dualInv_apply_self, mul_one]

/-- Positive scalar multiples preserve the direction vector. -/
theorem direction_smul_pos (E : DimEuclideanSpace d P𝒱 V) {v : V} (hv : v ≠ 0) {c : ℝ}
    (hc : 0 < c) :
    E.direction (c • v) (smul_ne_zero hc.ne' hv) = E.direction v hv := by
  rw [E.direction_def, E.direction_def]
  have hnorm : E.dimNorm (c • v) = c • E.dimNorm v := by
    rw [E.dimNorm_smul, abs_of_pos hc]
  have hdual :
      dualInv E.posRay_𝒱.finrank_eq_one (E.dimNorm (c • v))
          (E.dimNorm_ne_zero_iff.mpr (smul_ne_zero hc.ne' hv)) =
        c⁻¹ • dualInv E.posRay_𝒱.finrank_eq_one (E.dimNorm v)
          (E.dimNorm_ne_zero_iff.mpr hv) := by
    apply (dualInv_unique E.posRay_𝒱.finrank_eq_one _ _).symm
    rw [hnorm, LinearMap.smul_apply, map_smul, dualInv_apply_self, smul_eq_mul, smul_eq_mul,
      mul_one, inv_mul_cancel₀ hc.ne']
  rw [hdual, smul_tmul_smul, mul_inv_cancel₀ hc.ne', one_smul]

/-- Contraction of direction `v / ‖v‖` and magnitude `‖v‖` recovers `v`. -/
@[simp]
theorem contractDimless_direction_tmul_dimNorm (E : DimEuclideanSpace d P𝒱 V) {v : V}
    (hv : v ≠ 0) :
    contractDimless 𝒱 V (E.direction v hv ⊗ₜ[ℝ] E.dimNorm v) = v := by
  rw [E.direction_def, contractDimless_tmul, dualInv_apply_self, one_smul]

/-- Dimensionless basis on `V ⊗[ℝ] Module.Dual ℝ 𝒱` obtained by dividing a basis `b` of `V` by a
positive length scale `ℓ ∈ P𝒱`. -/
noncomputable def orthonormalBasisOfEqualLength (E : DimEuclideanSpace d P𝒱 V)
    (b : Basis (Fin d) ℝ V) {ℓ : 𝒱} (hℓ : ℓ ∈ P𝒱) :
    Basis (Fin d) ℝ (V ⊗[ℝ] Module.Dual ℝ 𝒱) :=
  have := E.posRay_𝒱.finiteDimensional
  have hdim_dual : Module.finrank ℝ (Module.Dual ℝ 𝒱) = 1 := by
    rw [Subspace.dual_finrank_eq, E.posRay_𝒱.finrank_eq_one]
  b.map (rTensorUnitEquiv V hdim_dual
    (dualInv_ne_zero E.posRay_𝒱.finrank_eq_one ℓ (E.posRay_𝒱.ne_zero_of_mem hℓ)))

@[simp]
theorem orthonormalBasisOfEqualLength_apply (E : DimEuclideanSpace d P𝒱 V)
    (b : Basis (Fin d) ℝ V) {ℓ : 𝒱} (hℓ : ℓ ∈ P𝒱) (i : Fin d) :
    E.orthonormalBasisOfEqualLength b hℓ i =
      b i ⊗ₜ[ℝ] dualInv E.posRay_𝒱.finrank_eq_one ℓ (E.posRay_𝒱.ne_zero_of_mem hℓ) := by
  unfold orthonormalBasisOfEqualLength
  simp

/-- Orthonormality of `b_hat i = b i ⊗ₜ ℓ⁻¹` when `b` is orthogonal of equal norm `ℓ ∈ P𝒱`. -/
theorem dimlessInner_orthonormalBasisOfEqualLength (E : DimEuclideanSpace d P𝒱 V)
    (b : Basis (Fin d) ℝ V) {ℓ : 𝒱} (hℓ : ℓ ∈ P𝒱)
    (horth : ∀ i j, i ≠ j → E.inner (b i) (b j) = 0)
    (hnorm : ∀ i, E.dimNorm (b i) = ℓ) (i j : Fin d) :
    E.dimlessInner (E.orthonormalBasisOfEqualLength b hℓ i)
      (E.orthonormalBasisOfEqualLength b hℓ j) = if i = j then 1 else 0 := by
  rw [orthonormalBasisOfEqualLength_apply, orthonormalBasisOfEqualLength_apply]
  by_cases hij : i = j
  · subst hij
    simp [E.dimlessInner_tmul_self_vec, hnorm i]
  · simp [hij, E.dimlessInner_tmul, horth i j hij]

/-- Expansion of any vector `v ∈ V` as `∑ i, (v_i • ℓ) · (b_i / ℓ)` over an equal-length basis. -/
theorem eq_sum_contractDimless_orthonormalBasis (E : DimEuclideanSpace d P𝒱 V)
    (b : Basis (Fin d) ℝ V) {ℓ : 𝒱} (hℓ : ℓ ∈ P𝒱) (v : V) :
    v = ∑ i : Fin d,
      contractDimless 𝒱 V
        (E.orthonormalBasisOfEqualLength b hℓ i ⊗ₜ[ℝ] (b.repr v i • ℓ)) := by
  conv_lhs => rw [← b.sum_repr v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [orthonormalBasisOfEqualLength_apply, contractDimless_tmul, map_smul, dualInv_apply_self,
    smul_eq_mul, mul_one]

private lemma exists_orthonormal_basis_real :
    ∀ (n : ℕ) {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (_hdim : Module.finrank ℝ W = n) (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
      (_hsym : ∀ x y, B x y = B y x) (_hpos : ∀ x ≠ 0, 0 < B x x),
      ∃ b : Basis (Fin n) ℝ W, ∀ i j, B (b i) (b j) = if i = j then 1 else 0
  | 0, W, _, _, _, hdim, _, _, _ => by
    have : Subsingleton W := finrank_zero_iff.mp hdim
    have hli : LinearIndependent ℝ (fun _ : Fin 0 ↦ (0 : W)) := linearIndependent_empty_type
    exact ⟨basisOfLinearIndependentOfCardEqFinrank' _ hli (by simp [hdim]), fun i ↦ i.elim0⟩
  | n + 1, W, _, _, _, hdim, B, hsym, hpos => by
    have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hdim
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
    have hbw₀ : 0 < B w₀ w₀ := hpos w₀ hw₀
    let e₀ : W := (Real.sqrt (B w₀ w₀))⁻¹ • w₀
    have hBe₀ : B e₀ e₀ = 1 := by
      have hs0 : Real.sqrt (B w₀ w₀) ≠ 0 := (Real.sqrt_pos.mpr hbw₀).ne'
      simp only [e₀, map_smul, LinearMap.smul_apply, smul_eq_mul]
      calc
        (Real.sqrt (B w₀ w₀))⁻¹ * ((Real.sqrt (B w₀ w₀))⁻¹ * B w₀ w₀) =
            ((Real.sqrt (B w₀ w₀))⁻¹ * (Real.sqrt (B w₀ w₀))⁻¹) *
              (Real.sqrt (B w₀ w₀) * Real.sqrt (B w₀ w₀)) := by
          rw [Real.mul_self_sqrt hbw₀.le, mul_assoc]
        _ = 1 := by field_simp [hs0]
    let K : Submodule ℝ W := LinearMap.ker (B e₀)
    have hrange : LinearMap.range (B e₀) = ⊤ := by
      rw [eq_top_iff]
      intro c _
      exact ⟨c • e₀, by simp [hBe₀]⟩
    have hdimK : Module.finrank ℝ K = n := by
      have hrk := LinearMap.finrank_range_add_finrank_ker (B e₀)
      rw [hrange, finrank_top, Module.finrank_self, hdim, add_comm] at hrk
      exact Nat.add_right_cancel hrk
    let BK : K →ₗ[ℝ] K →ₗ[ℝ] ℝ := LinearMap.compl₂ (B.comp K.subtype) K.subtype
    obtain ⟨bK, hbK⟩ := exists_orthonormal_basis_real n hdimK BK
      (fun x y ↦ hsym x.1 y.1)
      (fun x hx ↦ hpos x.1 (fun h0 ↦ hx (Subtype.ext h0)))
    let v : Fin (n + 1) → W := Fin.cons e₀ (fun i ↦ (bK i).1)
    have hv_orth : ∀ i j : Fin (n + 1), B (v i) (v j) = if i = j then 1 else 0 := by
      refine Fin.cases ?_ ?_
      · refine Fin.cases (by simp [v, hBe₀]) (fun j ↦ ?_)
        have hj : B e₀ (bK j).1 = 0 := (bK j).2
        simp [v, hj, (Fin.succ_ne_zero j).symm]
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_)
        · have hi : B e₀ (bK i).1 = 0 := (bK i).2
          rw [hsym]
          simp [v, hi, Fin.succ_ne_zero i]
        · simpa [v, BK, Fin.succ_inj] using hbK i j
    have hv_li : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 : B (v i) (∑ j, g j • v j) = 0 := by rw [hg, map_zero]
      simpa [map_sum, map_smul, hv_orth] using h0
    refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hv_li (by simp [hdim]), fun i j ↦ ?_⟩
    simpa using hv_orth i j

/-- Every finite-dimensional `DimEuclideanSpace` admits an orthogonal basis whose vectors all have
any prescribed positive length `ℓ ∈ P𝒱`. -/
theorem exists_orthogonal_basis_of_equal_norm (E : DimEuclideanSpace d P𝒱 V)
    [FiniteDimensional ℝ V] {ℓ : 𝒱} (hℓ : ℓ ∈ P𝒱) :
    ∃ b : Basis (Fin d) ℝ V,
      (∀ i j, i ≠ j → E.inner (b i) (b j) = 0) ∧ (∀ i, E.dimNorm (b i) = ℓ) := by
  let ρ := dualInv E.posRay_𝒱.finrank_eq_one ℓ (E.posRay_𝒱.ne_zero_of_mem hℓ)
  let φ : V →ₗ[ℝ] (V ⊗[ℝ] Module.Dual ℝ 𝒱) := (TensorProduct.mk ℝ V (Module.Dual ℝ 𝒱)).flip ρ
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.compl₂ (E.dimlessInner.comp φ) φ
  have hB_apply : ∀ x y, B x y = E.dimlessInner (x ⊗ₜ[ℝ] ρ) (y ⊗ₜ[ℝ] ρ) := fun _ _ ↦ rfl
  have hpos : ∀ x ≠ 0, 0 < B x x := by
    intro x hx
    rw [hB_apply, E.dimlessInner_tmul_self_vec]
    have hpos_x := mem_dualPos_iff.mp (dualInv_mem_dualPos E.posRay_𝒱 hℓ)
      (E.dimNorm x) (E.dimNorm_mem_pos hx)
    exact mul_pos hpos_x hpos_x
  obtain ⟨b, hb⟩ := exists_orthonormal_basis_real d E.finrank_V B
    (fun x y ↦ E.dimlessInner_symm _ _) hpos
  refine ⟨b, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hBij : B (b i) (b j) = 0 := by simpa [hij] using hb i j
    have hPP := isOneDimPosRay_tensorPos E.posRay_𝒱 E.posRay_𝒱
    have hℓℓ : ℓ ⊗ₜ[ℝ] ℓ ∈ tensorPos P𝒱 P𝒱 := tmul_mem_tensorPos hℓ hℓ
    have heq := (rayRatio_smul_right hPP hℓℓ (E.inner (b i) (b j))).symm
    rw [hB_apply, E.dimlessInner_tmul] at hBij
    conv at hBij => lhs; rw [heq]
    rw [map_smul, map_smul, TensorProduct.map_tmul, TensorProduct.lid_tmul] at hBij
    have hc0 : rayRatio hPP hℓℓ (E.inner (b i) (b j)) = 0 := by
      simpa [ρ] using hBij
    rw [heq, hc0, zero_smul]
  · have hBii : B (b i) (b i) = 1 := by simpa using hb i i
    rw [hB_apply, E.dimlessInner_tmul_self_vec] at hBii
    have hbi_ne : b i ≠ 0 := b.ne_zero i
    have hρ_pos : 0 < ρ (E.dimNorm (b i)) :=
      mem_dualPos_iff.mp (dualInv_mem_dualPos E.posRay_𝒱 hℓ)
        (E.dimNorm (b i)) (E.dimNorm_mem_pos hbi_ne)
    have hρ_one : ρ (E.dimNorm (b i)) = 1 := by nlinarith
    have hcoord := (coordOfNonzero_smul_gen E.posRay_𝒱.finrank_eq_one
      (E.posRay_𝒱.ne_zero_of_mem hℓ) (E.dimNorm (b i))).symm
    have h1 : coordOfNonzero E.posRay_𝒱.finrank_eq_one
        (E.posRay_𝒱.ne_zero_of_mem hℓ) (E.dimNorm (b i)) = 1 := by
      rwa [← dualInv_apply]
    rw [hcoord, h1, one_smul]

end DimEuclideanSpace

/-! ### Non-vacuous three-dimensional witness -/

/-- Non-vacuous `d = 3` witness on `Fin 3 → ℝ` over `finOnePosRay` exhibiting the induced
`InnerProductSpace ℝ` structure on `V ⊗[ℝ] Module.Dual ℝ 𝒱`, Cauchy–Schwarz, the triangle
inequality, direction-magnitude decomposition, and equal-length orthogonal basis existence. -/
theorem dimEuclideanSpace_three_witness :
    let 𝒱 := Fin 1 → ℝ
    let P𝒱 : Set 𝒱 := finOnePosRay
    let hP𝒱 : IsOneDimPosRay P𝒱 := isOneDimPosRay_finOnePosRay
    let u : 𝒱 := fun _ ↦ 1
    have hu : u ∈ P𝒱 := mem_finOnePosRay_iff.mpr one_pos
    let V := Fin 3 → ℝ
    let E : ThreeDimEuclideanSpace P𝒱 V := DimEuclideanSpace.ofFin 3 hP𝒱 hu
    let ρ : Module.Dual ℝ 𝒱 := dualInv hP𝒱.finrank_eq_one u (hP𝒱.ne_zero_of_mem hu)
    let v₁ : V := ![3, 4, 0]
    let v₂ : V := ![0, 0, 1]
    have hv₁ : v₁ ≠ 0 := fun h ↦ by
      have h0 : (3 : ℝ) = 0 := congrFun h 0
      norm_num at h0
    (let _ : NormedAddCommGroup (V ⊗[ℝ] Module.Dual ℝ 𝒱) := E.dimlessNormedAddCommGroup
    let _ : InnerProductSpace ℝ (V ⊗[ℝ] Module.Dual ℝ 𝒱) := E.dimlessInnerProductSpace
    ‖v₁ ⊗ₜ[ℝ] ρ‖ ^ 2 = E.dimlessInner (v₁ ⊗ₜ[ℝ] ρ) (v₁ ⊗ₜ[ℝ] ρ) ∧
      Inner.inner ℝ (v₁ ⊗ₜ[ℝ] ρ) (v₂ ⊗ₜ[ℝ] ρ) = E.dimlessInner (v₁ ⊗ₜ[ℝ] ρ) (v₂ ⊗ₜ[ℝ] ρ)) ∧
      (E.dimlessInner (v₁ ⊗ₜ[ℝ] ρ) (v₂ ⊗ₜ[ℝ] ρ)) ^ 2 ≤
        E.dimlessInner (v₁ ⊗ₜ[ℝ] ρ) (v₁ ⊗ₜ[ℝ] ρ) *
          E.dimlessInner (v₂ ⊗ₜ[ℝ] ρ) (v₂ ⊗ₜ[ℝ] ρ) ∧
      rayRatio E.posRay_𝒱 hu (E.dimNorm (v₁ + v₂)) ≤
        rayRatio E.posRay_𝒱 hu (E.dimNorm v₁) + rayRatio E.posRay_𝒱 hu (E.dimNorm v₂) ∧
      E.dimlessInner (E.direction v₁ hv₁) (E.direction v₁ hv₁) = 1 ∧
      contractDimless 𝒱 V (E.direction v₁ hv₁ ⊗ₜ[ℝ] E.dimNorm v₁) = v₁ ∧
      (∃ b : Basis (Fin 3) ℝ V,
        (∀ i j, i ≠ j → E.inner (b i) (b j) = 0) ∧
        (∀ i, E.dimNorm (b i) = u) ∧
        (∀ v : V, v = ∑ i : Fin 3,
          contractDimless 𝒱 V
            (E.orthonormalBasisOfEqualLength b hu i ⊗ₜ[ℝ] (b.repr v i • u)))) := by
  intro 𝒱 P𝒱 hP𝒱 u hu V E ρ v₁ v₂ hv₁
  refine ⟨⟨E.dimlessNormedAddCommGroup_norm_sq _, E.dimlessInnerProductSpace_inner _ _⟩,
    E.dimlessInner_sq_le _ _, E.rayRatio_dimNorm_add_le hu v₁ v₂,
    E.dimlessInner_direction_self hv₁, E.contractDimless_direction_tmul_dimNorm hv₁, ?_⟩
  obtain ⟨b, hb_orth, hb_norm⟩ := E.exists_orthogonal_basis_of_equal_norm hu
  exact ⟨b, hb_orth, hb_norm, fun v ↦ E.eq_sum_contractDimless_orthonormalBasis b hu v⟩

end Papers.arxiv_2404_19305

