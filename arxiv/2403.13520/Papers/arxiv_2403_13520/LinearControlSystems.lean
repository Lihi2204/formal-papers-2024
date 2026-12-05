module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Martsinkovsky, "The defect, the
   Malgrange functor, and linear control systems", arXiv:2403.13520 (v1),
   https://arxiv.org/abs/2403.13520v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# The Malgrange Functor of a Linear Control System

Formalization of Section 2 of Alex Martsinkovsky, *The defect, the Malgrange
functor, and linear control systems* (`arXiv:2403.13520v1`), over an arbitrary ring `D`.

## Main declarations

- **Matrix linear systems and the solution-set functor**:
  - `MatrixLinearSystem`, `solutionSubgroup`, `mem_solutionSubgroup_iff`, `solutionMap`,
    `solutionFunctor`, `instAdditiveSolutionFunctor`.
- **Malgrange presentation, Malgrange module, and Malgrange functor**:
  - `malgrangePresentationMap`, `MalgrangeModule`, `instFinitePresentationMalgrangeModule`,
    `malgrangeFunctor`.
- **Malgrange isomorphism**:
  - `malgrangePointwiseAddEquiv`, `malgrangeIso`, `annihilatorAddSubgroup`,
    `malgrangeIso_one_by_one`.
- **State-space linear control systems**:
  - `StateSpaceSystem`, `stateInputSolutions`, `stateInputSystem`, `stateInputSolutionsEquiv`,
    `fullSystemSolutions`, `fullSystem`, `fullSystemSolutionsEquiv`.

## Source correspondence

- Section 2:
  - Homogeneous matrix system `A X = 0` and solution-set functor `S`: `MatrixLinearSystem`,
    `solutionSubgroup`, `solutionFunctor`.
  - Malgrange presentation `A^T`, Malgrange module `M`, and Malgrange functor `(M, -)`:
    `malgrangePresentationMap`, `MalgrangeModule`, `instFinitePresentationMalgrangeModule`,
    `malgrangeFunctor`.
  - Malgrange isomorphism `S ≃ (M, -)`: `malgrangePointwiseAddEquiv`, `malgrangeIso`.
  - Remark 2.1 (`1 × 1` matrix over a commutative ring): `malgrangeIso_one_by_one`.
  - State-space equations `\eqref{Eq:DE}` and `\eqref{D:system}` and their reduction to
    `A X = 0`: `StateSpaceSystem`, `stateInputSolutions`, `stateInputSystem`,
    `stateInputSolutionsEquiv`, `fullSystemSolutions`, `fullSystem`, `fullSystemSolutionsEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory Opposite

namespace Papers.arxiv_2403_13520

universe u v

/-! ### Matrix Linear Systems and the Solution-Set Functor -/

section MatrixSystem

/-- A homogeneous system of `m` left-linear equations in `n` variables over a ring `D`,
represented by its `m × n` coefficient matrix `A` (`A X = 0`). -/
@[ext]
structure MatrixLinearSystem (D : Type u) [Ring D] (m n : ℕ) where
  /-- The `m × n` coefficient matrix of the homogeneous linear system. -/
  mat : Matrix (Fin m) (Fin n) D

variable {D : Type u} [Ring D]

/-- The additive subgroup `S(V) ⊆ Vⁿ` of solutions `v : Fin n → V` to `A v = 0` in a left
`D`-module `V`. Since `D` need not be commutative, `S(V)` is an additive subgroup of `Vⁿ` rather
than a `D`-submodule in general. -/
def solutionSubgroup {m n : ℕ} (sys : MatrixLinearSystem D m n) (V : Type v)
    [AddCommGroup V] [Module D V] : AddSubgroup (Fin n → V) where
  carrier := { v | ∀ i : Fin m, ∑ j : Fin n, sys.mat i j • v j = 0 }
  zero_mem' i := by simp
  add_mem' {v w} hv hw i := by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hv i, hw i, add_zero]
  neg_mem' {v} hv i := by
    simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, hv i, neg_zero]

@[simp]
theorem mem_solutionSubgroup_iff {m n : ℕ} (sys : MatrixLinearSystem D m n) (V : Type v)
    [AddCommGroup V] [Module D V] (v : Fin n → V) :
    v ∈ solutionSubgroup sys V ↔ ∀ i : Fin m, ∑ j : Fin n, sys.mat i j • v j = 0 :=
  Iff.rfl

/-- The additive homomorphism `S(V) →+ S(W)` induced by a left `D`-linear map `f : V →ₗ[D] W`
via postcomposition `v ↦ f ∘ v`. -/
def solutionMap {m n : ℕ} (sys : MatrixLinearSystem D m n) {V W : Type v}
    [AddCommGroup V] [Module D V] [AddCommGroup W] [Module D W] (f : V →ₗ[D] W) :
    solutionSubgroup sys V →+ solutionSubgroup sys W where
  toFun v := ⟨fun j ↦ f (v.1 j), fun i ↦ by
    have hv : ∑ j : Fin n, sys.mat i j • v.1 j = 0 := v.2 i
    calc
      ∑ j : Fin n, sys.mat i j • f (v.1 j)
          = ∑ j : Fin n, f (sys.mat i j • v.1 j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              exact (f.map_smul (sys.mat i j) (v.1 j)).symm
      _ = f (∑ j : Fin n, sys.mat i j • v.1 j) := (map_sum f _ _).symm
      _ = f 0 := by rw [hv]
      _ = 0 := map_zero f⟩
  map_zero' := by
    ext j
    exact map_zero f
  map_add' v w := by
    ext j
    exact map_add f (v.1 j) (w.1 j)

@[simp]
theorem solutionMap_apply {m n : ℕ} (sys : MatrixLinearSystem D m n) {V W : Type v}
    [AddCommGroup V] [Module D V] [AddCommGroup W] [Module D W] (f : V →ₗ[D] W)
    (v : solutionSubgroup sys V) (j : Fin n) :
    (solutionMap sys f v).1 j = f (v.1 j) :=
  rfl

/-- The covariant solution-set functor `S : ModuleCat.{v} D ⥤ AddCommGrpCat.{v}` sending a left
`D`-module `V` to `S(V)` and a `D`-linear morphism `f` to postcomposition `v ↦ f.hom ∘ v`. -/
def solutionFunctor {m n : ℕ} (sys : MatrixLinearSystem D m n) :
    ModuleCat.{v} D ⥤ AddCommGrpCat.{v} where
  obj V := AddCommGrpCat.of (solutionSubgroup sys V)
  map f := AddCommGrpCat.ofHom (solutionMap sys f.hom)
  map_id _ := by
    ext v
    rfl
  map_comp _ _ := by
    ext v
    rfl

@[simp]
theorem solutionFunctor_map_apply {m n : ℕ} (sys : MatrixLinearSystem D m n)
    {V W : ModuleCat.{v} D} (f : V ⟶ W) (v : solutionSubgroup sys V) (j : Fin n) :
    ((solutionFunctor sys).map f v).1 j = f.hom (v.1 j) :=
  rfl

/-- The solution-set functor `solutionFunctor sys` is additive. -/
instance instAdditiveSolutionFunctor {m n : ℕ} (sys : MatrixLinearSystem D m n) :
    Functor.Additive (solutionFunctor.{u, v} sys) where
  map_add := by
    intro _ _ _ _
    ext v
    rfl

end MatrixSystem

/-! ### Malgrange Presentation, Malgrange Module, and Malgrange Isomorphism -/

section Malgrange

variable {D : Type u} [Ring D]

/-- The left `D`-linear presentation map `(Fin m → D) →ₗ[D] (Fin n → D)` given by right
multiplication by `sys.mat` (equivalently, left-linear action of the transpose `Aᵀ`), sending `y`
to `fun j ↦ ∑ i, y i * sys.mat i j`. -/
def malgrangePresentationMap {m n : ℕ} (sys : MatrixLinearSystem D m n) :
    (Fin m → D) →ₗ[D] (Fin n → D) where
  toFun y j := ∑ i : Fin m, y i * sys.mat i j
  map_add' y₁ y₂ := by
    ext j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c y := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

@[simp]
theorem malgrangePresentationMap_apply {m n : ℕ} (sys : MatrixLinearSystem D m n)
    (y : Fin m → D) (j : Fin n) :
    malgrangePresentationMap sys y j = ∑ i : Fin m, y i * sys.mat i j :=
  rfl

/-- The Malgrange left `D`-module `M = Dⁿ / im(Aᵀ)` of the homogeneous linear system `A X = 0`,
defined as the cokernel of `malgrangePresentationMap sys`. -/
abbrev MalgrangeModule {m n : ℕ} (sys : MatrixLinearSystem D m n) :=
  (Fin n → D) ⧸ LinearMap.range (malgrangePresentationMap sys)

/-- The Malgrange module `MalgrangeModule sys` is finitely presented over `D`. -/
instance instFinitePresentationMalgrangeModule {m n : ℕ} (sys : MatrixLinearSystem D m n) :
    Module.FinitePresentation D (MalgrangeModule sys) :=
  Module.finitePresentation_of_surjective
    (LinearMap.range (malgrangePresentationMap sys)).mkQ
    (Submodule.mkQ_surjective _)
    (by
      rw [Submodule.ker_mkQ, ← Submodule.map_top]
      exact Submodule.FG.map (malgrangePresentationMap sys) Module.Finite.fg_top)

/-- The covariant Malgrange functor `Hom_D(M, -) : ModuleCat.{u} D ⥤ AddCommGrpCat.{u}`
represented by `MalgrangeModule sys`. -/
noncomputable def malgrangeFunctor {m n : ℕ} (sys : MatrixLinearSystem D m n) :
    ModuleCat.{u} D ⥤ AddCommGrpCat.{u} :=
  preadditiveCoyoneda.obj (op (ModuleCat.of D (MalgrangeModule sys)))

/-- Evaluation linear map `(Fin n → D) →ₗ[D] V` pairing a row vector `x : Fin n → D` with a
solution vector `v : Fin n → V`. -/
def evalVecLinearMap {n : ℕ} {V : Type v} [AddCommGroup V] [Module D V] (v : Fin n → V) :
    (Fin n → D) →ₗ[D] V where
  toFun x := ∑ j : Fin n, x j • v j
  map_add' x₁ x₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

/-- Every element in the image of `malgrangePresentationMap sys` lies in the kernel of
`evalVecLinearMap v.1` whenever `v ∈ solutionSubgroup sys V`. -/
theorem range_malgrangePresentationMap_le_ker_evalVec {m n : ℕ}
    (sys : MatrixLinearSystem D m n) {V : Type v} [AddCommGroup V] [Module D V]
    (v : solutionSubgroup sys V) :
    LinearMap.range (malgrangePresentationMap sys) ≤ LinearMap.ker (evalVecLinearMap v.1) := by
  rintro _ ⟨y, rfl⟩
  rw [LinearMap.mem_ker]
  dsimp [evalVecLinearMap]
  calc
    ∑ j : Fin n, (∑ i : Fin m, y i * sys.mat i j) • v.1 j
        = ∑ j : Fin n, ∑ i : Fin m, (y i * sys.mat i j) • v.1 j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact Finset.sum_smul
    _ = ∑ i : Fin m, ∑ j : Fin n, y i • (sys.mat i j • v.1 j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          exact mul_smul (y i) (sys.mat i j) (v.1 j)
    _ = ∑ i : Fin m, y i • ∑ j : Fin n, sys.mat i j • v.1 j := by
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.smul_sum).symm
    _ = ∑ i : Fin m, y i • (0 : V) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [v.2 i]
    _ = 0 := by simp

private theorem malgrangePresentationMap_single {m n : ℕ} (sys : MatrixLinearSystem D m n)
    (i : Fin m) :
    malgrangePresentationMap sys (Pi.single i 1) =
      ∑ j : Fin n, sys.mat i j • Pi.single j (1 : D) := by
  ext k
  simp [Pi.single_apply]

/-- Pointwise Malgrange isomorphism `S(V) ≃+ Hom_D(M, V)` for any left `D`-module `V`: a solution
`v ∈ S(V)` corresponds to the descent of `x ↦ ∑ j, x j • v j` to `MalgrangeModule sys`, with
inverse `φ ↦ fun j ↦ φ (Submodule.Quotient.mk (Pi.single j 1))`. -/
def malgrangePointwiseAddEquiv {m n : ℕ} (sys : MatrixLinearSystem D m n) (V : Type v)
    [AddCommGroup V] [Module D V] :
    solutionSubgroup sys V ≃+ (MalgrangeModule sys →ₗ[D] V) where
  toFun v :=
    Submodule.liftQ (LinearMap.range (malgrangePresentationMap sys))
      (evalVecLinearMap v.1) (range_malgrangePresentationMap_le_ker_evalVec sys v)
  invFun φ :=
    ⟨fun j ↦ φ (Submodule.Quotient.mk (Pi.single j 1)), fun i ↦ by
      let p := LinearMap.range (malgrangePresentationMap sys)
      have hmem : (∑ j : Fin n, sys.mat i j • Pi.single j (1 : D)) ∈ p :=
        ⟨Pi.single i 1, malgrangePresentationMap_single sys i⟩
      have hq : p.mkQ (∑ j : Fin n, sys.mat i j • Pi.single j (1 : D)) = 0 :=
        (Submodule.Quotient.mk_eq_zero p).mpr hmem
      calc
        ∑ j : Fin n, sys.mat i j • φ (p.mkQ (Pi.single j 1))
            = ∑ j : Fin n, φ (sys.mat i j • p.mkQ (Pi.single j 1)) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                exact (φ.map_smul (sys.mat i j) (p.mkQ (Pi.single j 1))).symm
        _ = φ (∑ j : Fin n, sys.mat i j • p.mkQ (Pi.single j 1)) := (map_sum φ _ _).symm
        _ = φ (p.mkQ (∑ j : Fin n, sys.mat i j • Pi.single j (1 : D))) := by
              rw [map_sum p.mkQ]
              refine congrArg φ (Finset.sum_congr rfl fun j _ ↦ ?_)
              exact (p.mkQ.map_smul (sys.mat i j) (Pi.single j (1 : D))).symm
        _ = φ 0 := by rw [hq]
        _ = 0 := map_zero φ⟩
  left_inv v := by
    ext j
    simp [evalVecLinearMap, Pi.single_apply]
  right_inv φ := by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : D) := by
      ext k
      simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum (Submodule.mkQ _)]
    simp [evalVecLinearMap, map_sum]
  map_add' v w := by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    simp [evalVecLinearMap, smul_add, Finset.sum_add_distrib]

@[simp]
theorem malgrangePointwiseAddEquiv_apply_mk {m n : ℕ} (sys : MatrixLinearSystem D m n)
    (V : Type v) [AddCommGroup V] [Module D V] (v : solutionSubgroup sys V) (x : Fin n → D) :
    malgrangePointwiseAddEquiv sys V v (Submodule.Quotient.mk x) =
      ∑ j : Fin n, x j • v.1 j :=
  rfl

@[simp]
theorem malgrangePointwiseAddEquiv_symm_apply {m n : ℕ} (sys : MatrixLinearSystem D m n)
    (V : Type v) [AddCommGroup V] [Module D V] (φ : MalgrangeModule sys →ₗ[D] V) (j : Fin n) :
    ((malgrangePointwiseAddEquiv sys V).symm φ).1 j =
      φ (Submodule.Quotient.mk (Pi.single j 1)) :=
  rfl

/-- Pointwise additive equivalence between `solutionSubgroup sys V` and morphisms
`ModuleCat.of D (MalgrangeModule sys) ⟶ V` in `ModuleCat.{u} D`. -/
def malgrangePointwiseHomAddEquiv {m n : ℕ} (sys : MatrixLinearSystem D m n)
    (V : ModuleCat.{u} D) :
    solutionSubgroup sys V ≃+ (ModuleCat.of D (MalgrangeModule sys) ⟶ V) :=
  (malgrangePointwiseAddEquiv sys V).trans
    { toFun := ModuleCat.ofHom
      invFun := ModuleCat.Hom.hom
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- The Malgrange isomorphism: the solution-set functor `solutionFunctor sys` is naturally
isomorphic to the representable Malgrange functor `malgrangeFunctor sys = Hom_D(M, -)`. -/
noncomputable def malgrangeIso {m n : ℕ} (sys : MatrixLinearSystem D m n) :
    solutionFunctor sys ≅ malgrangeFunctor sys :=
  NatIso.ofComponents
    (fun V ↦ (malgrangePointwiseHomAddEquiv sys V).toAddCommGrpIso)
    (fun {V W} f ↦ by
      ext v
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun q ↦ ?_
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      change ∑ j : Fin n, x j • f.hom (v.1 j) = f.hom (∑ j : Fin n, x j • v.1 j)
      calc
        ∑ j : Fin n, x j • f.hom (v.1 j)
            = ∑ j : Fin n, f.hom (x j • v.1 j) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                exact (f.hom.map_smul (x j) (v.1 j)).symm
        _ = f.hom (∑ j : Fin n, x j • v.1 j) := (map_sum f.hom _ _).symm)

end Malgrange

/-! ### One-by-One Matrix over a Commutative Ring -/

section RemarkOneByOne

/-- The `a`-torsion subgroup `{ x : N | a • x = 0 }` of a `D`-module `N`. -/
def annihilatorAddSubgroup {D : Type u} [CommRing D] (a : D) (N : Type v)
    [AddCommGroup N] [Module D N] : AddSubgroup N where
  carrier := { x | a • x = 0 }
  zero_mem' := smul_zero a
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [smul_add, hx, hy, add_zero]
  neg_mem' {x} hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    rw [smul_neg, hx, neg_zero]

@[simp]
theorem mem_annihilatorAddSubgroup_iff {D : Type u} [CommRing D] (a : D) (N : Type v)
    [AddCommGroup N] [Module D N] (x : N) :
    x ∈ annihilatorAddSubgroup a N ↔ a • x = 0 :=
  Iff.rfl

/-- For a `1 × 1` matrix `a ∈ D` over a commutative ring `D` and any `D`-module `N`,
`Hom_D(D/(a), N) ≃+ { x ∈ N | a • x = 0 }`. -/
def malgrangeIso_one_by_one {D : Type u} [CommRing D] (a : D) (N : Type v)
    [AddCommGroup N] [Module D N] :
    (D ⧸ Ideal.span ({a} : Set D) →ₗ[D] N) ≃+ annihilatorAddSubgroup a N where
  toFun φ :=
    ⟨φ (Ideal.Quotient.mk _ 1), by
      rw [mem_annihilatorAddSubgroup_iff]
      let I := Ideal.span ({a} : Set D)
      have ha : I.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero I).mpr (Ideal.subset_span rfl)
      calc
        a • φ (I.mkQ 1) = φ (a • I.mkQ 1) := (φ.map_smul a _).symm
        _ = φ (I.mkQ (a • 1)) := by rw [← I.mkQ.map_smul a 1]
        _ = φ 0 := by rw [smul_eq_mul, mul_one, ha]
        _ = 0 := map_zero φ⟩
  invFun x :=
    Submodule.liftQ (Ideal.span ({a} : Set D))
      ((LinearMap.ringLmapEquivSelf D D N).symm x.1)
      (by
        rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
        exact x.2)
  left_inv φ := by
    refine LinearMap.ext fun q ↦ ?_
    let I := Ideal.span ({a} : Set D)
    obtain ⟨r, rfl⟩ := I.mkQ_surjective q
    have hr : I.mkQ r = r • I.mkQ 1 := by
      rw [← I.mkQ.map_smul r 1, smul_eq_mul, mul_one]
    change r • φ (I.mkQ 1) = φ (I.mkQ r)
    rw [hr, φ.map_smul]
  right_inv x := by
    ext
    exact one_smul D x.1
  map_add' _ _ := by
    ext
    rfl

@[simp]
theorem malgrangeIso_one_by_one_apply {D : Type u} [CommRing D] (a : D) (N : Type v)
    [AddCommGroup N] [Module D N] (φ : D ⧸ Ideal.span ({a} : Set D) →ₗ[D] N) :
    (malgrangeIso_one_by_one a N φ).1 = φ (Ideal.Quotient.mk _ 1) :=
  rfl

@[simp]
theorem malgrangeIso_one_by_one_symm_apply_mk {D : Type u} [CommRing D] (a : D) (N : Type v)
    [AddCommGroup N] [Module D N] (x : annihilatorAddSubgroup a N) (r : D) :
    (malgrangeIso_one_by_one a N).symm x (Ideal.Quotient.mk _ r) = r • x.1 :=
  rfl

end RemarkOneByOne

/-! ### State-Space Linear Control Systems -/

section StateSpace

/-- A state-space linear control system over a ring `D` with `nx` state variables, `nu` input
variables, and `ny` output variables, governed by
`∂ x = A x + B u` and `y = C x + E u`. -/
@[ext]
structure StateSpaceSystem (D : Type u) [Ring D] (nx nu ny : ℕ) where
  /-- The differential operator `∂ = d/dt` acting on state variables. -/
  derivOp : D
  /-- The `nx × nx` state matrix `A`. -/
  stateMat : Matrix (Fin nx) (Fin nx) D
  /-- The `nx × nu` input matrix `B`. -/
  inputMat : Matrix (Fin nx) (Fin nu) D
  /-- The `ny × nx` state-to-output matrix `C`. -/
  outputStateMat : Matrix (Fin ny) (Fin nx) D
  /-- The `ny × nu` feedthrough matrix `E`. -/
  outputInputMat : Matrix (Fin ny) (Fin nu) D

variable {D : Type u} [Ring D]

/-- The additive subgroup of state-input pairs `(x, u)` in a left `D`-module `V` satisfying the
state evolution equation `∂ x_i = ∑ j, A_{ij} x_j + ∑ k, B_{ik} u_k`. -/
def stateInputSolutions {nx nu ny : ℕ} (sys : StateSpaceSystem D nx nu ny) (V : Type v)
    [AddCommGroup V] [Module D V] : AddSubgroup ((Fin nx → V) × (Fin nu → V)) where
  carrier := { p | ∀ i : Fin nx,
    sys.derivOp • p.1 i =
      ∑ j : Fin nx, sys.stateMat i j • p.1 j + ∑ k : Fin nu, sys.inputMat i k • p.2 k }
  zero_mem' i := by simp
  add_mem' {p q} hp hq i := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib,
      hp i, hq i, add_add_add_comm]
  neg_mem' {p} hp i := by
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib,
      hp i, neg_add]

@[simp]
theorem mem_stateInputSolutions_iff {nx nu ny : ℕ} (sys : StateSpaceSystem D nx nu ny)
    (V : Type v) [AddCommGroup V] [Module D V] (p : (Fin nx → V) × (Fin nu → V)) :
    p ∈ stateInputSolutions sys V ↔
      ∀ i : Fin nx,
        sys.derivOp • p.1 i =
          ∑ j : Fin nx, sys.stateMat i j • p.1 j + ∑ k : Fin nu, sys.inputMat i k • p.2 k :=
  Iff.rfl

/-- The homogeneous matrix system `[∂ I - A | -B] [x; u] = 0` associated with the state-input
evolution equation `∂ x = A x + B u`. -/
def stateInputSystem {nx nu ny : ℕ} (sys : StateSpaceSystem D nx nu ny) :
    MatrixLinearSystem D nx (nx + nu) where
  mat := Matrix.of fun i col ↦
    Sum.elim
      (fun j ↦ (Matrix.diagonal (fun _ : Fin nx ↦ sys.derivOp) - sys.stateMat) i j)
      (fun k ↦ -sys.inputMat i k)
      (finSumFinEquiv.symm col)

/-- Row `i` of `(stateInputSystem sys).mat` vanishes on `(x, u)` iff `∂ x_i = (A x + B u)_i`. -/
theorem stateInput_row_eq_iff {nx nu ny : ℕ} (sys : StateSpaceSystem D nx nu ny)
    {V : Type v} [AddCommGroup V] [Module D V] (x : Fin nx → V) (u : Fin nu → V) (i : Fin nx) :
    (∑ col : Fin (nx + nu),
      (stateInputSystem sys).mat i col •
        Sum.elim x u (finSumFinEquiv.symm col) = 0) ↔
      sys.derivOp • x i =
        ∑ j : Fin nx, sys.stateMat i j • x j + ∑ k : Fin nu, sys.inputMat i k • u k := by
  have hsum :
      (∑ col : Fin (nx + nu),
        (stateInputSystem sys).mat i col • Sum.elim x u (finSumFinEquiv.symm col)) =
      (sys.derivOp • x i - ∑ j : Fin nx, sys.stateMat i j • x j) -
        ∑ k : Fin nu, sys.inputMat i k • u k := by
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp only [stateInputSystem, Matrix.of_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib,
      Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  rw [hsum, sub_eq_zero, sub_eq_iff_eq_add, add_comm]

private theorem elim_finSumFinEquiv_symm {m n : ℕ} {α : Type*} (v : Fin (m + n) → α)
    (col : Fin (m + n)) :
    Sum.elim (fun j ↦ v (finSumFinEquiv (Sum.inl j))) (fun k ↦ v (finSumFinEquiv (Sum.inr k)))
      (finSumFinEquiv.symm col) = v col := by
  cases h : finSumFinEquiv.symm col with
  | inl j =>
      have hcol : finSumFinEquiv (Sum.inl j) = col := by rw [← h, Equiv.apply_symm_apply]
      change v (finSumFinEquiv (Sum.inl j)) = v col
      rw [hcol]
  | inr k =>
      have hcol : finSumFinEquiv (Sum.inr k) = col := by rw [← h, Equiv.apply_symm_apply]
      change v (finSumFinEquiv (Sum.inr k)) = v col
      rw [hcol]

/-- Canonical equivalence between state-input solutions `(x, u)` of `∂ x = A x + B u` and
solutions of the block matrix system `[∂ I - A | -B] [x; u] = 0`. -/
def stateInputSolutionsEquiv {nx nu ny : ℕ} (sys : StateSpaceSystem D nx nu ny) (V : Type v)
    [AddCommGroup V] [Module D V] :
    stateInputSolutions sys V ≃ solutionSubgroup (stateInputSystem sys) V where
  toFun p :=
    ⟨fun col ↦ Sum.elim p.1.1 p.1.2 (finSumFinEquiv.symm col), fun i ↦
      (stateInput_row_eq_iff sys p.1.1 p.1.2 i).mpr (p.2 i)⟩
  invFun v :=
    ⟨(fun j ↦ v.1 (finSumFinEquiv (Sum.inl j)), fun k ↦ v.1 (finSumFinEquiv (Sum.inr k))),
      fun i ↦ by
        refine (stateInput_row_eq_iff sys _ _ i).mp ?_
        simpa only [elim_finSumFinEquiv_symm] using v.2 i⟩
  left_inv p := by
    ext j <;> simp
  right_inv v := by
    ext col
    exact elim_finSumFinEquiv_symm v.1 col

/-- The additive subgroup of full state-input-output triples `(x, u, y)` in a left `D`-module `V`
satisfying the state-space control equations
`∂ x_i = ∑ j, A_{ij} x_j + ∑ k, B_{ik} u_k` and `y_r = ∑ j, C_{rj} x_j + ∑ k, E_{rk} u_k`. -/
def fullSystemSolutions {nx nu ny : ℕ} (sys : StateSpaceSystem D nx nu ny) (V : Type v)
    [AddCommGroup V] [Module D V] :
    AddSubgroup ((Fin nx → V) × (Fin nu → V) × (Fin ny → V)) where
  carrier := { p |
    (∀ i : Fin nx, sys.derivOp • p.1 i =
      ∑ j : Fin nx, sys.stateMat i j • p.1 j + ∑ k : Fin nu, sys.inputMat i k • p.2.1 k) ∧
    (∀ r : Fin ny, p.2.2 r =
      ∑ j : Fin nx, sys.outputStateMat r j • p.1 j +
        ∑ k : Fin nu, sys.outputInputMat r k • p.2.1 k) }
  zero_mem' := ⟨fun i ↦ by simp, fun r ↦ by simp⟩
  add_mem' {p q} hp hq :=
    ⟨fun i ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib,
        hp.1 i, hq.1 i, add_add_add_comm],
     fun r ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, Finset.sum_add_distrib,
        hp.2 r, hq.2 r, add_add_add_comm]⟩
  neg_mem' {p} hp :=
    ⟨fun i ↦ by
      simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib,
        hp.1 i, neg_add],
     fun r ↦ by
      simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib,
        hp.2 r, neg_add]⟩

@[simp]
theorem mem_fullSystemSolutions_iff {nx nu ny : ℕ} (sys : StateSpaceSystem D nx nu ny)
    (V : Type v) [AddCommGroup V] [Module D V] (p : (Fin nx → V) × (Fin nu → V) × (Fin ny → V)) :
    p ∈ fullSystemSolutions sys V ↔
      (∀ i : Fin nx, sys.derivOp • p.1 i =
        ∑ j : Fin nx, sys.stateMat i j • p.1 j + ∑ k : Fin nu, sys.inputMat i k • p.2.1 k) ∧
      (∀ r : Fin ny, p.2.2 r =
        ∑ j : Fin nx, sys.outputStateMat r j • p.1 j +
          ∑ k : Fin nu, sys.outputInputMat r k • p.2.1 k) :=
  Iff.rfl

/-- The `(nx + ny) × (nx + nu + ny)` homogeneous matrix system
`[[∂ I - A, -B, 0], [-C, -E, I]] [x; u; y] = 0` representing the state-space control equations
`∂ x = A x + B u` and `y = C x + E u`. -/
def fullSystem {nx nu ny : ℕ} (sys : StateSpaceSystem D nx nu ny) :
    MatrixLinearSystem D (nx + ny) (nx + nu + ny) where
  mat := Matrix.of fun row col ↦
    Matrix.fromBlocks
      (stateInputSystem sys).mat
      (0 : Matrix (Fin nx) (Fin ny) D)
      (Matrix.of fun r xu ↦
        Sum.elim (fun j ↦ -sys.outputStateMat r j) (fun k ↦ -sys.outputInputMat r k)
          (finSumFinEquiv.symm xu))
      (1 : Matrix (Fin ny) (Fin ny) D)
      (finSumFinEquiv.symm row) (finSumFinEquiv.symm col)

/-- Pack a state-input-output triple `(x, u, y)` into a single vector in
`Fin (nx + nu + ny) → V`. -/
def packFullVec {nx nu ny : ℕ} {V : Type v}
    (x : Fin nx → V) (u : Fin nu → V) (y : Fin ny → V) : Fin (nx + nu + ny) → V :=
  fun col ↦
    Sum.elim (fun xu ↦ Sum.elim x u (finSumFinEquiv.symm xu)) y (finSumFinEquiv.symm col)

private theorem packFullVec_unpack {nx nu ny : ℕ} {V : Type v} (v : Fin (nx + nu + ny) → V)
    (col : Fin (nx + nu + ny)) :
    packFullVec
      (fun j ↦ v (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl j)))))
      (fun k ↦ v (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr k)))))
      (fun s ↦ v (finSumFinEquiv (Sum.inr s))) col = v col := by
  dsimp [packFullVec]
  cases h : finSumFinEquiv.symm col with
  | inl xu =>
      have hcol : finSumFinEquiv (Sum.inl xu) = col := by rw [← h, Equiv.apply_symm_apply]
      rw [Sum.elim_inl, ← hcol]
      exact elim_finSumFinEquiv_symm (fun xu' ↦ v (finSumFinEquiv (Sum.inl xu'))) xu
  | inr s =>
      have hcol : finSumFinEquiv (Sum.inr s) = col := by rw [← h, Equiv.apply_symm_apply]
      change v (finSumFinEquiv (Sum.inr s)) = v col
      rw [hcol]

/-- Top block row `i` of `(fullSystem sys).mat` vanishes on `packFullVec x u y` iff
`∂ x_i = (A x + B u)_i`. -/
theorem fullSystem_top_row_eq_iff {nx nu ny : ℕ} (sys : StateSpaceSystem D nx nu ny)
    {V : Type v} [AddCommGroup V] [Module D V]
    (x : Fin nx → V) (u : Fin nu → V) (y : Fin ny → V) (i : Fin nx) :
    (∑ col : Fin (nx + nu + ny),
      (fullSystem sys).mat (finSumFinEquiv (Sum.inl i)) col • packFullVec x u y col = 0) ↔
      sys.derivOp • x i =
        ∑ j : Fin nx, sys.stateMat i j • x j + ∑ k : Fin nu, sys.inputMat i k • u k := by
  have hsum :
      (∑ col : Fin (nx + nu + ny),
        (fullSystem sys).mat (finSumFinEquiv (Sum.inl i)) col • packFullVec x u y col) =
      ∑ xu : Fin (nx + nu),
        (stateInputSystem sys).mat i xu • Sum.elim x u (finSumFinEquiv.symm xu) := by
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp [fullSystem, packFullVec, Fintype.sum_sum_type]
  rw [hsum, stateInput_row_eq_iff]

/-- Bottom block row `r` of `(fullSystem sys).mat` vanishes on `packFullVec x u y` iff
`y_r = (C x + E u)_r`. -/
theorem fullSystem_bottom_row_eq_iff {nx nu ny : ℕ} (sys : StateSpaceSystem D nx nu ny)
    {V : Type v} [AddCommGroup V] [Module D V]
    (x : Fin nx → V) (u : Fin nu → V) (y : Fin ny → V) (r : Fin ny) :
    (∑ col : Fin (nx + nu + ny),
      (fullSystem sys).mat (finSumFinEquiv (Sum.inr r)) col • packFullVec x u y col = 0) ↔
      y r =
        ∑ j : Fin nx, sys.outputStateMat r j • x j +
          ∑ k : Fin nu, sys.outputInputMat r k • u k := by
  have hsum :
      (∑ col : Fin (nx + nu + ny),
        (fullSystem sys).mat (finSumFinEquiv (Sum.inr r)) col • packFullVec x u y col) =
      (-∑ j : Fin nx, sys.outputStateMat r j • x j -
        ∑ k : Fin nu, sys.outputInputMat r k • u k) + y r := by
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp only [fullSystem, packFullVec, Matrix.of_apply, Equiv.symm_apply_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl,
      Sum.elim_inr]
    congr 1
    · rw [← Equiv.sum_comp finSumFinEquiv]
      simp [Fintype.sum_sum_type, sub_eq_add_neg]
    · simp [Matrix.one_apply, ite_smul]
  rw [hsum, add_eq_zero_iff_eq_neg, sub_eq_add_neg, ← neg_add, neg_inj, eq_comm]

/-- Canonical equivalence between state-input-output solutions `(x, u, y)` of
`∂ x = A x + B u`, `y = C x + E u` and solutions of the `(nx + ny) × (nx + nu + ny)` homogeneous
block matrix system `fullSystem sys`. -/
def fullSystemSolutionsEquiv {nx nu ny : ℕ} (sys : StateSpaceSystem D nx nu ny) (V : Type v)
    [AddCommGroup V] [Module D V] :
    fullSystemSolutions sys V ≃ solutionSubgroup (fullSystem sys) V where
  toFun p :=
    ⟨packFullVec p.1.1 p.1.2.1 p.1.2.2, fun row ↦ by
      cases h : finSumFinEquiv.symm row with
      | inl i =>
          have hrow : finSumFinEquiv (Sum.inl i) = row := by rw [← h, Equiv.apply_symm_apply]
          rw [← hrow]
          exact (fullSystem_top_row_eq_iff sys p.1.1 p.1.2.1 p.1.2.2 i).mpr (p.2.1 i)
      | inr r =>
          have hrow : finSumFinEquiv (Sum.inr r) = row := by rw [← h, Equiv.apply_symm_apply]
          rw [← hrow]
          exact (fullSystem_bottom_row_eq_iff sys p.1.1 p.1.2.1 p.1.2.2 r).mpr (p.2.2 r)⟩
  invFun v :=
    ⟨(fun j ↦ v.1 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl j)))),
      fun k ↦ v.1 (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr k)))),
      fun s ↦ v.1 (finSumFinEquiv (Sum.inr s))),
      ⟨fun i ↦ by
        refine (fullSystem_top_row_eq_iff sys _ _
          (fun s ↦ v.1 (finSumFinEquiv (Sum.inr s))) i).mp ?_
        simpa only [packFullVec_unpack] using v.2 (finSumFinEquiv (Sum.inl i)),
       fun r ↦ by
        refine (fullSystem_bottom_row_eq_iff sys _ _ _ r).mp ?_
        simpa only [packFullVec_unpack] using v.2 (finSumFinEquiv (Sum.inr r))⟩⟩
  left_inv p := by
    ext j <;> simp [packFullVec]
  right_inv v := by
    ext col
    exact packFullVec_unpack v.1 col

end StateSpace

end Papers.arxiv_2403_13520
