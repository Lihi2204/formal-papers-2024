module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Fernández Ouaridi, Rosa María Navarro, and David A. Towers, "Abelian Subalgebras and Ideals of
Maximal Dimension in Poisson algebras", arXiv:2405.05859, https://arxiv.org/abs/2405.05859
(Journal of Algebra, 2024, https://doi.org/10.1016/j.jalgebra.2024.07.032). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2405_05859.Defs

/-!
# Low-Dimensional Complex Poisson Algebras and Their Abelian Invariants

Coordinate-algebra infrastructure (`CommAssocSpace`, `dyad`, `diagDyad`, `symDyad`, `skewDyad`,
and shared coordinate/dimension/invariant helpers) and complete computations of all six maximal
abelian dimension invariants `alpha`, `beta`, `alphaA`, `betaA`, `alphaL`, and `betaL` for the
five non-trivial compiled 3-dimensional complex Poisson algebras `P314`, `P315`, `P316`
(`p ≠ 0`), `P318`, and `P320`, together with their structural counterexample properties
(non-nilpotency of `P314`, unital non-solvable structure and non-Poisson Lie nilradical of
`P318`, strict invariant inequalities `alpha < betaA` and `alpha < betaL` of `P320`, and
non-ideal codimension-two abelian subalgebra and Lie-abelian non-associative-abelian ideal of
`P320`).

## Main declarations

- `PoissonAlgebra.CommAssocSpace`, `PoissonAlgebra.dyad`, `PoissonAlgebra.diagDyad`,
  `PoissonAlgebra.symDyad`, `PoissonAlgebra.skewDyad`
- `PoissonAlgebra.ext_fin3`, `PoissonAlgebra.ext_val3`, `PoissonAlgebra.ext_fin4`,
  `PoissonAlgebra.ext_val4`, `PoissonAlgebra.mem_ker_prod_iff`,
  `PoissonAlgebra.finrank_commAssoc_fin`, `PoissonAlgebra.finrank_ker_func`,
  `PoissonAlgebra.finrank_ker_pair`, `PoissonAlgebra.finrank_ker_coord`,
  `PoissonAlgebra.finrank_ker_coord_pair`, `PoissonAlgebra.alphaA_le_pred_of_mul_ne_zero`,
  `PoissonAlgebra.alphaL_le_pred_of_bracket_ne_zero`,
  `PoissonAlgebra.invariants_of_codim_one_ideal`, `PoissonAlgebra.invariants_of_poisson_bound`,
  `PoissonAlgebra.finrank_le_pred_of_le_proper`
- `PoissonAlgebra.P314`, `PoissonAlgebra.P315`, `PoissonAlgebra.P316`,
  `PoissonAlgebra.P318`, `PoissonAlgebra.P320`

## Source correspondence

- Table `\label{tab1}` (3-dimensional complex Poisson algebras), Section 3 remarks on `P318` and
  `P320`, and Remark `\label{nilpcodim1}`: `PoissonAlgebra.P314.invariants`,
  `PoissonAlgebra.P314.not_isNilpotent`, `PoissonAlgebra.P315.invariants`,
  `PoissonAlgebra.P316.invariants`, `PoissonAlgebra.P318.invariants`,
  `PoissonAlgebra.P318.mul_identity`, `PoissonAlgebra.P318.not_isSolvable_and_lieIsSolvable`,
  `PoissonAlgebra.P318.lieNilradical_isLieIdeal_and_not_isIdeal`,
  `PoissonAlgebra.P320.invariants`, `PoissonAlgebra.P320.alpha_lt_betaA_and_betaL`,
  `PoissonAlgebra.P320.spanE1E2_not_isAssocAbelian`,
  `PoissonAlgebra.P320.spanE3_not_isIdeal_and_normalizer`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

namespace PoissonAlgebra

/-- Wrapper equipping an `R`-module `V` and a commutative associative `R`-bilinear map `m` with
canonical `NonUnitalCommRing`, `Module R`, and `IsScalarTower R` instances. -/
@[ext]
structure CommAssocSpace {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (m : V →ₗ[R] V →ₗ[R] V) (hcomm : ∀ x y : V, m x y = m y x)
    (hassoc : ∀ x y z : V, m (m x y) z = m x (m y z)) where
  /-- Underlying vector in `V`. -/
  val : V

namespace CommAssocSpace

section RingInstances

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
variable {m : V →ₗ[R] V →ₗ[R] V} {hcomm : ∀ x y : V, m x y = m y x}
variable {hassoc : ∀ x y z : V, m (m x y) z = m x (m y z)}

instance : Zero (CommAssocSpace m hcomm hassoc) := ⟨⟨0⟩⟩
instance : Add (CommAssocSpace m hcomm hassoc) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (CommAssocSpace m hcomm hassoc) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (CommAssocSpace m hcomm hassoc) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ (CommAssocSpace m hcomm hassoc) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ (CommAssocSpace m hcomm hassoc) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul R (CommAssocSpace m hcomm hassoc) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance : Mul (CommAssocSpace m hcomm hassoc) := ⟨fun x y ↦ ⟨m x.val y.val⟩⟩

@[simp] lemma zero_val : (0 : CommAssocSpace m hcomm hassoc).val = 0 := rfl
@[simp] lemma add_val (x y : CommAssocSpace m hcomm hassoc) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val (x : CommAssocSpace m hcomm hassoc) : (-x).val = -x.val := rfl
@[simp] lemma sub_val (x y : CommAssocSpace m hcomm hassoc) : (x - y).val = x.val - y.val := rfl
@[simp] lemma smul_val (r : R) (x : CommAssocSpace m hcomm hassoc) : (r • x).val = r • x.val := rfl
@[simp] lemma mul_val (x y : CommAssocSpace m hcomm hassoc) : (x * y).val = m x.val y.val := rfl

/-- Additive group structure on `CommAssocSpace` inherited from `V`. -/
instance : AddCommGroup (CommAssocSpace m hcomm hassoc) :=
  Function.Injective.addCommGroup CommAssocSpace.val (fun _ _ ↦ CommAssocSpace.ext) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `NonUnitalCommRing` structure on `CommAssocSpace` induced by `m`. -/
instance : NonUnitalCommRing (CommAssocSpace m hcomm hassoc) :=
  { (inferInstance : AddCommGroup (CommAssocSpace m hcomm hassoc)) with
    mul := (· * ·)
    left_distrib := fun x y z ↦ CommAssocSpace.ext (map_add (m x.val) y.val z.val)
    right_distrib := fun x y z ↦ CommAssocSpace.ext (by simp)
    zero_mul := fun x ↦ CommAssocSpace.ext (by simp)
    mul_zero := fun x ↦ CommAssocSpace.ext (map_zero (m x.val))
    mul_assoc := fun x y z ↦ CommAssocSpace.ext (hassoc x.val y.val z.val)
    mul_comm := fun x y ↦ CommAssocSpace.ext (hcomm x.val y.val) }

/-- `R`-module structure on `CommAssocSpace` inherited from `V`. -/
instance : Module R (CommAssocSpace m hcomm hassoc) :=
  Function.Injective.module R
    { toFun := CommAssocSpace.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ CommAssocSpace.ext) (fun _ _ ↦ rfl)

/-- Scalar-multiplication compatibility on `CommAssocSpace`. -/
instance : IsScalarTower R (CommAssocSpace m hcomm hassoc) (CommAssocSpace m hcomm hassoc) where
  smul_assoc r x y := CommAssocSpace.ext (by simp)

/-- Canonical `R`-linear equivalence between `CommAssocSpace m hcomm hassoc` and `V`. -/
def toLinearEquiv : CommAssocSpace m hcomm hassoc ≃ₗ[R] V where
  toFun := CommAssocSpace.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := CommAssocSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma toLinearEquiv_apply (x : CommAssocSpace m hcomm hassoc) :
    toLinearEquiv x = x.val := rfl

@[simp] lemma toLinearEquiv_symm_apply (v : V) :
    (toLinearEquiv (m := m) (hcomm := hcomm) (hassoc := hassoc)).symm v = ⟨v⟩ := rfl

/-- Transport an `R`-bilinear map on `V` to `CommAssocSpace m hcomm hassoc`. -/
def liftBil (b : V →ₗ[R] V →ₗ[R] V) :
    CommAssocSpace m hcomm hassoc →ₗ[R] CommAssocSpace m hcomm hassoc →ₗ[R]
      CommAssocSpace m hcomm hassoc where
  toFun x :=
    { toFun := fun y ↦ ⟨b x.val y.val⟩
      map_add' := fun y₁ y₂ ↦ CommAssocSpace.ext (map_add (b x.val) y₁.val y₂.val)
      map_smul' := fun r y ↦ CommAssocSpace.ext (map_smul (b x.val) r y.val) }
  map_add' x₁ x₂ := by ext y; simp
  map_smul' r x := by ext y; simp

@[simp] lemma liftBil_val (b : V →ₗ[R] V →ₗ[R] V) (x y : CommAssocSpace m hcomm hassoc) :
    (liftBil (m := m) (hcomm := hcomm) (hassoc := hassoc) b x y).val = b x.val y.val := rfl

/-- Criterion for `liftBil b` to be a Poisson bracket on `CommAssocSpace m hcomm hassoc`. -/
theorem isPoissonBracket_liftBil {b : V →ₗ[R] V →ₗ[R] V}
    (hself : ∀ x : V, b x x = 0)
    (hjac : ∀ x y z : V, b x (b y z) + b y (b z x) + b z (b x y) = 0)
    (hleib : ∀ x y z : V, b (m x y) z = m (b x z) y + m x (b y z)) :
    IsPoissonBracket (liftBil (m := m) (hcomm := hcomm) (hassoc := hassoc) b) := by
  rw [isPoissonBracket_iff]
  refine ⟨fun x ↦ CommAssocSpace.ext (hself x.val),
    fun x y z ↦ CommAssocSpace.ext (hjac x.val y.val z.val),
    fun x y z ↦ CommAssocSpace.ext (hleib x.val y.val z.val)⟩

end RingInstances

section Coordinates

variable {R : Type*} [CommRing R] {n : ℕ}
variable {m : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)}
variable {hcomm : ∀ x y : Fin n → R, m x y = m y x}
variable {hassoc : ∀ x y z : Fin n → R, m (m x y) z = m x (m y z)}

/-- The `i`-th standard basis vector `e_i` of `CommAssocSpace` over `Fin n → R`. -/
def basis (i : Fin n) : CommAssocSpace m hcomm hassoc := ⟨fun j ↦ if j = i then 1 else 0⟩

@[simp] lemma basis_val (i j : Fin n) :
    (basis (m := m) (hcomm := hcomm) (hassoc := hassoc) i).val j = if j = i then 1 else 0 := rfl

/-- Functional form of `CommAssocSpace.basis_val`. -/
lemma basis_val_eq (i : Fin n) :
    (basis (m := m) (hcomm := hcomm) (hassoc := hassoc) i).val =
      fun j ↦ if j = i then 1 else 0 := rfl

/-- The `i`-th coordinate linear functional on `CommAssocSpace` over `Fin n → R`. -/
def coord (i : Fin n) : CommAssocSpace m hcomm hassoc →ₗ[R] R where
  toFun x := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma coord_apply (i : Fin n) (x : CommAssocSpace m hcomm hassoc) :
    coord i x = x.val i := rfl

end Coordinates

section Field

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {m : V →ₗ[F] V →ₗ[F] V} {hcomm : ∀ x y : V, m x y = m y x}
variable {hassoc : ∀ x y z : V, m (m x y) z = m x (m y z)}

/-- Transfer `FiniteDimensional` from `V` to `CommAssocSpace m hcomm hassoc`. -/
instance instFiniteDimensional [FiniteDimensional F V] :
    FiniteDimensional F (CommAssocSpace m hcomm hassoc) :=
  (toLinearEquiv (m := m) (hcomm := hcomm) (hassoc := hassoc)).symm.finiteDimensional

@[simp] lemma finrank_eq :
    Module.finrank F (CommAssocSpace m hcomm hassoc) = Module.finrank F V :=
  (toLinearEquiv (m := m) (hcomm := hcomm) (hassoc := hassoc)).finrank_eq

end Field

end CommAssocSpace

section CoordinateBilinear

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Elementary rank-one bilinear map on `Fin n → R` sending `(x, y)` to `(x i * y j) e_k`. -/
def dyad (i j k : Fin n) : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun x :=
    { toFun := fun y l ↦ if l = k then x i * y j else 0
      map_add' := fun y₁ y₂ ↦ by ext l; dsimp; split_ifs <;> ring
      map_smul' := fun r y ↦ by ext l; dsimp; split_ifs <;> ring }
  map_add' x₁ x₂ := by ext y l; dsimp; split_ifs <;> ring
  map_smul' r x := by ext y l; dsimp; split_ifs <;> ring

@[simp] lemma dyad_apply (i j k l : Fin n) (x y : Fin n → R) :
    dyad i j k x y l = if l = k then x i * y j else 0 := rfl

/-- Diagonal basis product `e_i · e_i = e_k` on `Fin n → R`. -/
def diagDyad (i k : Fin n) : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) := dyad i i k

@[simp] lemma diagDyad_apply (i k l : Fin n) (x y : Fin n → R) :
    diagDyad i k x y l = if l = k then x i * y i else 0 := rfl

/-- Symmetrized basis product `e_i · e_j = e_j · e_i = e_k` on `Fin n → R`. -/
def symDyad (i j k : Fin n) : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) :=
  dyad i j k + dyad j i k

@[simp] lemma symDyad_apply (i j k l : Fin n) (x y : Fin n → R) :
    symDyad i j k x y l = if l = k then x i * y j + x j * y i else 0 := by
  change dyad i j k x y l + dyad j i k x y l = _
  rw [dyad_apply, dyad_apply]
  split_ifs <;> ring

/-- Skew-symmetrized basis bracket `[e_i, e_j] = -[e_j, e_i] = e_k` on `Fin n → R`. -/
def skewDyad (i j k : Fin n) : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) :=
  dyad i j k - dyad j i k

@[simp] lemma skewDyad_apply (i j k l : Fin n) (x y : Fin n → R) :
    skewDyad i j k x y l = if l = k then x i * y j - x j * y i else 0 := by
  change dyad i j k x y l - dyad j i k x y l = _
  rw [dyad_apply, dyad_apply]
  split_ifs <;> ring

end CoordinateBilinear

section Helpers

/-- Coordinate-wise extensionality for functions `Fin 3 → α`. -/
lemma ext_fin3 {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Coordinate-wise extensionality for elements of `CommAssocSpace` over `Fin 3 → R`. -/
lemma ext_val3 {R : Type*} [CommRing R]
    {m : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R)}
    {hcomm : ∀ x y : Fin 3 → R, m x y = m y x}
    {hassoc : ∀ x y z : Fin 3 → R, m (m x y) z = m x (m y z)}
    {x y : CommAssocSpace m hcomm hassoc}
    (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1) (h2 : x.val 2 = y.val 2) : x = y :=
  CommAssocSpace.ext (ext_fin3 h0 h1 h2)

/-- Coordinate-wise extensionality for functions `Fin 4 → α`. -/
lemma ext_fin4 {α : Type*} {f g : Fin 4 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : f = g := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Coordinate-wise extensionality for elements of `CommAssocSpace` over `Fin 4 → R`. -/
lemma ext_val4 {R : Type*} [CommRing R]
    {m : (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R)}
    {hcomm : ∀ x y : Fin 4 → R, m x y = m y x}
    {hassoc : ∀ x y z : Fin 4 → R, m (m x y) z = m x (m y z)}
    {x y : CommAssocSpace m hcomm hassoc}
    (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1)
    (h2 : x.val 2 = y.val 2) (h3 : x.val 3 = y.val 3) : x = y :=
  CommAssocSpace.ext (ext_fin4 h0 h1 h2 h3)

/-- Membership in the kernel of a product of two linear functionals. -/
lemma mem_ker_prod_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (φ₁ φ₂ : M →ₗ[R] R) (x : M) :
    x ∈ LinearMap.ker (LinearMap.prod φ₁ φ₂) ↔ φ₁ x = 0 ∧ φ₂ x = 0 := by
  rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.ext_iff]; rfl

/-- Dimension of `CommAssocSpace` over `Fin n → F`. -/
lemma finrank_commAssoc_fin {F : Type*} [Field F] {n : ℕ}
    (m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F))
    (hcomm : ∀ x y : Fin n → F, m x y = m y x)
    (hassoc : ∀ x y z : Fin n → F, m (m x y) z = m x (m y z)) :
    Module.finrank F (CommAssocSpace m hcomm hassoc) = n := by
  rw [CommAssocSpace.finrank_eq, Module.finrank_fin_fun]

/-- The kernel of a nonzero linear functional on a finite-dimensional `F`-space has dimension
`finrank F P - 1`. -/
lemma finrank_ker_func {F P : Type*} [Field F] [AddCommGroup P] [Module F P]
    [FiniteDimensional F P] {φ : P →ₗ[F] F} {v : P} (hv : φ v ≠ 0) :
    Module.finrank F (LinearMap.ker φ) = Module.finrank F P - 1 := by
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨(c * (φ v)⁻¹) • v, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]⟩
  have hrng : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrng, finrank_top, Module.finrank_self] at h
  omega

/-- The kernel of a pair of linear functionals admitting a dual basis pair `(v₁, v₂)` has
dimension `finrank F P - 2`. -/
lemma finrank_ker_pair {F P : Type*} [Field F] [AddCommGroup P] [Module F P]
    [FiniteDimensional F P] {φ₁ φ₂ : P →ₗ[F] F} {v₁ v₂ : P}
    (h11 : φ₁ v₁ = 1) (h21 : φ₂ v₁ = 0) (h12 : φ₁ v₂ = 0) (h22 : φ₂ v₂ = 1) :
    Module.finrank F (LinearMap.ker (LinearMap.prod φ₁ φ₂)) = Module.finrank F P - 2 := by
  have hsurj : Function.Surjective (LinearMap.prod φ₁ φ₂) := fun ⟨a, b⟩ ↦
    ⟨a • v₁ + b • v₂, Prod.ext (by simp [h11, h12]) (by simp [h21, h22])⟩
  have hrng : LinearMap.range (LinearMap.prod φ₁ φ₂) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.prod φ₁ φ₂)
  rw [hrng, finrank_top, Module.finrank_prod, Module.finrank_self] at h
  omega

/-- The kernel of a single standard coordinate functional on `CommAssocSpace` over `Fin n → F`
has dimension `n - 1`. -/
lemma finrank_ker_coord {F : Type*} [Field F] {n : ℕ}
    {m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)}
    {hcomm : ∀ x y : Fin n → F, m x y = m y x}
    {hassoc : ∀ x y z : Fin n → F, m (m x y) z = m x (m y z)} (i : Fin n) :
    Module.finrank F (LinearMap.ker
      (CommAssocSpace.coord i : CommAssocSpace m hcomm hassoc →ₗ[F] F)) = n - 1 := by
  rw [finrank_ker_func (v := CommAssocSpace.basis i) (by simp), finrank_commAssoc_fin]

/-- The kernel of a pair of distinct standard coordinate functionals on `CommAssocSpace` over
`Fin n → F` has dimension `n - 2`. -/
lemma finrank_ker_coord_pair {F : Type*} [Field F] {n : ℕ}
    {m : (Fin n → F) →ₗ[F] (Fin n → F) →ₗ[F] (Fin n → F)}
    {hcomm : ∀ x y : Fin n → F, m x y = m y x}
    {hassoc : ∀ x y z : Fin n → F, m (m x y) z = m x (m y z)}
    {i j : Fin n} (hij : i ≠ j) :
    Module.finrank F (LinearMap.ker (LinearMap.prod
      (CommAssocSpace.coord i : CommAssocSpace m hcomm hassoc →ₗ[F] F)
      (CommAssocSpace.coord j))) = n - 2 := by
  rw [finrank_ker_pair (v₁ := CommAssocSpace.basis i) (v₂ := CommAssocSpace.basis j)
    (by simp) (by simp [hij.symm]) (by simp [hij]) (by simp), finrank_commAssoc_fin]

/-- A non-zero associative product in a finite-dimensional algebra bounds `alphaA ≤ finrank - 1`. -/
lemma alphaA_le_pred_of_mul_ne_zero {F P : Type*} [Field F] [NonUnitalCommRing P]
    [Module F P] [FiniteDimensional F P] {x y : P} (hxy : x * y ≠ 0) :
    alphaA F P ≤ Module.finrank F P - 1 := by
  obtain ⟨A, hAb, hfin⟩ := exists_isAssocAbelian_finrank_eq_alphaA F (P := P)
  have hle : Module.finrank F A ≤ Module.finrank F P := Submodule.finrank_le A
  have hne : Module.finrank F A ≠ Module.finrank F P := fun heq ↦ by
    have htop : A = ⊤ := Submodule.eq_top_of_finrank_eq heq
    exact hxy (hAb x (htop ▸ Submodule.mem_top) y (htop ▸ Submodule.mem_top))
  have hnt : Nontrivial P := ⟨⟨x, 0, fun hx ↦ hxy (by rw [hx, zero_mul])⟩⟩
  have hpos : 0 < Module.finrank F P := Module.finrank_pos
  omega

/-- A non-zero bracket in a finite-dimensional algebra bounds `alphaL ≤ finrank - 1`. -/
lemma alphaL_le_pred_of_bracket_ne_zero {F P : Type*} [Field F] [NonUnitalCommRing P]
    [Module F P] [FiniteDimensional F P] {B : P →ₗ[F] P →ₗ[F] P} {x y : P} (hxy : B x y ≠ 0) :
    alphaL F B ≤ Module.finrank F P - 1 := by
  obtain ⟨A, hAb, hfin⟩ := exists_isLieAbelian_finrank_eq_alphaL F B
  have hle : Module.finrank F A ≤ Module.finrank F P := Submodule.finrank_le A
  have hne : Module.finrank F A ≠ Module.finrank F P := fun heq ↦ by
    have htop : A = ⊤ := Submodule.eq_top_of_finrank_eq heq
    exact hxy (hAb x (htop ▸ Submodule.mem_top) y (htop ▸ Submodule.mem_top))
  have hnt : Nontrivial P := ⟨⟨x, 0, fun hx ↦ hxy (by rw [hx, map_zero, LinearMap.zero_apply])⟩⟩
  have hpos : 0 < Module.finrank F P := Module.finrank_pos
  omega

/-- Simultaneous determination of all six invariants at `d` when a `(d + 1)`-dimensional algebra
with non-zero product and bracket has a `d`-dimensional abelian Poisson ideal. -/
lemma invariants_of_codim_one_ideal {F P : Type*} [Field F] [NonUnitalCommRing P]
    [Module F P] [IsScalarTower F P P] [FiniteDimensional F P]
    {B : P →ₗ[F] P →ₗ[F] P} {d : ℕ} (hdim : Module.finrank F P = d + 1)
    {x₁ y₁ x₂ y₂ : P} (hmul : x₁ * y₁ ≠ 0) (hbr : B x₂ y₂ ≠ 0)
    {I : Submodule F P} (hI : IsIdeal B I) (hAb : IsAbelian B I)
    (hIdim : Module.finrank F I = d) :
    alpha F B = d ∧ beta F B = d ∧ alphaA F P = d ∧ betaA F P = d ∧
      alphaL F B = d ∧ betaL F B = d := by
  have hb : d ≤ beta F B := hIdim ▸ finrank_le_beta F hI hAb
  have haA : alphaA F P ≤ d := by
    have h := alphaA_le_pred_of_mul_ne_zero (F := F) hmul; omega
  have haL : alphaL F B ≤ d := by
    have h := alphaL_le_pred_of_bracket_ne_zero (F := F) hbr; omega
  have h1 := beta_le_alpha F B
  have h2 := alpha_le_alphaA F B
  have h3 := beta_le_betaA F B
  have h4 := betaA_le_alphaA F (P := P)
  have h5 := alpha_le_alphaL F B
  have h6 := beta_le_betaL F B
  have h7 := betaL_le_alphaL F B
  omega

/-- Simultaneous determination of all six invariants `(d, d, c, c, c, c)` in dimension `c + 1`
from a `d`-dimensional abelian Poisson ideal, an upper bound `d` on `alpha`, and `c`-dimensional
abelian associative and Lie ideals. -/
lemma invariants_of_poisson_bound {F P : Type*} [Field F] [NonUnitalCommRing P]
    [Module F P] [IsScalarTower F P P] [FiniteDimensional F P]
    {B : P →ₗ[F] P →ₗ[F] P} {d c : ℕ} (hdim : Module.finrank F P = c + 1)
    {x₁ y₁ x₂ y₂ : P} (hmul : x₁ * y₁ ≠ 0) (hbr : B x₂ y₂ ≠ 0)
    {I : Submodule F P} (hI : IsIdeal B I) (hAb : IsAbelian B I) (hIdim : Module.finrank F I = d)
    (ha_ub : ∀ A : Submodule F P, IsAbelian B A → Module.finrank F A ≤ d)
    {IA : Submodule F P} (hIA : IsAssocIdeal IA) (hIAAb : IsAssocAbelian IA)
    (hIAdim : Module.finrank F IA = c)
    {IL : Submodule F P} (hIL : IsLieIdeal B IL) (hILAb : IsLieAbelian B IL)
    (hILdim : Module.finrank F IL = c) :
    alpha F B = d ∧ beta F B = d ∧ alphaA F P = c ∧ betaA F P = c ∧
      alphaL F B = c ∧ betaL F B = c := by
  have hb : d ≤ beta F B := hIdim ▸ finrank_le_beta F hI hAb
  have ha : alpha F B ≤ d := by
    obtain ⟨A, hAAb, hAfin⟩ := exists_isAbelian_finrank_eq_alpha F B
    exact hAfin ▸ ha_ub A hAAb
  have hbA : c ≤ betaA F P := hIAdim ▸ finrank_le_betaA F hIA hIAAb
  have haA : alphaA F P ≤ c := by
    have h := alphaA_le_pred_of_mul_ne_zero (F := F) hmul; omega
  have hbL : c ≤ betaL F B := hILdim ▸ finrank_le_betaL F hIL hILAb
  have haL : alphaL F B ≤ c := by
    have h := alphaL_le_pred_of_bracket_ne_zero (F := F) hbr; omega
  have h1 := beta_le_alpha F B
  have h2 := betaA_le_alphaA F (P := P)
  have h3 := betaL_le_alphaL F B
  omega

/-- A submodule `A ≤ W` missing at least one of two elements `u, v ∈ W` satisfies
`finrank F A ≤ finrank F W - 1`. -/
lemma finrank_le_pred_of_le_proper {F P : Type*} [Field F] [AddCommGroup P] [Module F P]
    [FiniteDimensional F P] {A W : Submodule F P} (hle : A ≤ W)
    {u v : P} (hu : u ∈ W) (hv : v ∈ W) (hnot : ¬ (u ∈ A ∧ v ∈ A)) :
    Module.finrank F A ≤ Module.finrank F W - 1 := by
  have hmono : Module.finrank F A ≤ Module.finrank F W := Submodule.finrank_mono hle
  have hne : Module.finrank F A ≠ Module.finrank F W := fun heq ↦ by
    have hAW : A = W := Submodule.eq_of_le_of_finrank_eq hle heq
    exact hnot ⟨hAW ▸ hu, hAW ▸ hv⟩
  have hpos : 0 < Module.finrank F W := by
    by_contra h0
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hu0 : u = 0 := (Submodule.mem_bot F).mp (hbot ▸ hu)
    have hv0 : v = 0 := (Submodule.mem_bot F).mp (hbot ▸ hv)
    exact hnot ⟨hu0 ▸ A.zero_mem, hv0 ▸ A.zero_mem⟩
  omega

end Helpers

/-! ### Table 1: 3-dimensional complex Poisson algebras -/

namespace P314

/-- Associative multiplication `e₁ · e₁ = e₂` of `P314`. -/
def mul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := diagDyad 0 1

/-- Commutativity of `P314.mul`. -/
lemma mul_comm (x y : Fin 3 → ℂ) : mul x y = mul y x := by
  apply ext_fin3 <;> simp only [mul, diagDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring

/-- Associativity of `P314.mul`. -/
lemma mul_assoc (x y z : Fin 3 → ℂ) : mul (mul x y) z = mul x (mul y z) := by
  apply ext_fin3 <;> simp only [mul, diagDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring

end P314

/-- The 3-dimensional complex Poisson algebra `P314` (`e₁ · e₁ = e₂`, `[e₁, e₃] = e₃`). -/
abbrev P314 : Type := CommAssocSpace P314.mul P314.mul_comm P314.mul_assoc

namespace P314

/-- Poisson bracket `[e₁, e₃] = e₃` on `P314`. -/
def bracket : P314 →ₗ[ℂ] P314 →ₗ[ℂ] P314 :=
  CommAssocSpace.liftBil (skewDyad 0 2 2)

/-- `P314.bracket` is a valid Poisson bracket on `P314`. -/
theorem isPoissonBracket : IsPoissonBracket bracket := by
  refine CommAssocSpace.isPoissonBracket_liftBil (fun x ↦ ?_) (fun x y z ↦ ?_) (fun x y z ↦ ?_)
  · apply ext_fin3 <;>
      simp only [skewDyad_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  · apply ext_fin3 <;>
      simp only [skewDyad_apply, Pi.add_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte] <;> ring
  · apply ext_fin3 <;>
      simp only [mul, diagDyad_apply, skewDyad_apply, Pi.add_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte] <;> ring

/-- `P314` is not nilpotent, even though it possesses a codimension-one abelian ideal. -/
theorem not_isNilpotent : ¬ IsNilpotent bracket := by
  rintro ⟨m, hm⟩
  have he2 : ∀ k : ℕ, (CommAssocSpace.basis 2 : P314) ∈
      Dialgebra.lowerCentralSeries (mulBil ℂ P314) bracket k := by
    intro k; induction k with
    | zero => rw [Dialgebra.lowerCentralSeries_zero]; exact Submodule.mem_top
    | succ k ih =>
      have hbr := (Dialgebra.br_mem_lowerCentralSeries_succ
        (mul := mulBil ℂ P314) (br := bracket) ih (-CommAssocSpace.basis 0)).1
      have heq : bracket (CommAssocSpace.basis 2) (-CommAssocSpace.basis 0) =
          CommAssocSpace.basis 2 := by
        apply ext_val3 <;> simp [bracket]
      rwa [heq] at hbr
  have hmem : (CommAssocSpace.basis 2 : P314) ∈ (⊥ : Submodule ℂ P314) := hm ▸ he2 m
  have hzero : (CommAssocSpace.basis 2 : P314) = 0 := (Submodule.mem_bot ℂ).mp hmem
  have h1 := congrArg (fun v : P314 ↦ v.val 2) hzero
  simp at h1

/-- All six maximal abelian dimension invariants of `P314` equal `2`. -/
theorem invariants :
    alpha ℂ bracket = 2 ∧ beta ℂ bracket = 2 ∧ alphaA ℂ P314 = 2 ∧ betaA ℂ P314 = 2 ∧
      alphaL ℂ bracket = 2 ∧ betaL ℂ bracket = 2 := by
  have hdim : Module.finrank ℂ P314 = 2 + 1 := finrank_commAssoc_fin _ _ _
  have hmul : (CommAssocSpace.basis 0 : P314) * CommAssocSpace.basis 0 ≠ 0 := by
    intro h; have h1 := congrArg (fun v : P314 ↦ v.val 1) h
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, CommAssocSpace.basis_val_eq] at h1
    simp [mul] at h1
  have hbr : bracket (CommAssocSpace.basis 0) (CommAssocSpace.basis 2) ≠ 0 := by
    intro h; have h1 := congrArg (fun v : P314 ↦ v.val 2) h; simp [bracket] at h1
  let I : Submodule ℂ P314 := LinearMap.ker (CommAssocSpace.coord 0)
  have hI : IsIdeal bracket I := by
    rw [isIdeal_iff_of_isPoissonBracket isPoissonBracket]
    intro x _ y; refine ⟨?_, ?_⟩
    · change (x * y).val 0 = 0; simp [mul]
    · change (bracket x y).val 0 = 0; simp [bracket]
  have hAb : IsAbelian bracket I := by
    rw [isAbelian_iff]; intro x hx y hy
    have hx0 : x.val 0 = 0 := hx; have hy0 : y.val 0 = 0 := hy
    refine ⟨?_, ?_⟩
    · apply ext_val3 <;> simp [mul, hx0]
    · apply ext_val3 <;> simp [bracket, hx0, hy0]
  exact invariants_of_codim_one_ideal hdim hmul hbr hI hAb (finrank_ker_coord 0)

end P314

namespace P315

/-- Associative multiplication `e₁ · e₁ = e₂` of `P315`. -/
def mul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := diagDyad 0 1

/-- Commutativity of `P315.mul`. -/
lemma mul_comm (x y : Fin 3 → ℂ) : mul x y = mul y x := P314.mul_comm x y

/-- Associativity of `P315.mul`. -/
lemma mul_assoc (x y z : Fin 3 → ℂ) : mul (mul x y) z = mul x (mul y z) := P314.mul_assoc x y z

end P315

/-- The 3-dimensional complex Poisson algebra `P315` (`e₁ · e₁ = e₂`, `[e₁, e₃] = e₂`). -/
abbrev P315 : Type := CommAssocSpace P315.mul P315.mul_comm P315.mul_assoc

namespace P315

/-- Poisson bracket `[e₁, e₃] = e₂` on `P315`. -/
def bracket : P315 →ₗ[ℂ] P315 →ₗ[ℂ] P315 :=
  CommAssocSpace.liftBil (skewDyad 0 2 1)

/-- `P315.bracket` is a valid Poisson bracket on `P315`. -/
theorem isPoissonBracket : IsPoissonBracket bracket := by
  refine CommAssocSpace.isPoissonBracket_liftBil (fun x ↦ ?_) (fun x y z ↦ ?_) (fun x y z ↦ ?_)
  · apply ext_fin3
    · simp only [skewDyad_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · simp only [skewDyad_apply, Pi.zero_apply, Fin.isValue, ↓reduceIte]; ring
    · simp only [skewDyad_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · apply ext_fin3
    · simp only [skewDyad_apply, Pi.add_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]; ring
    · simp only [skewDyad_apply, Pi.add_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]; ring
    · simp only [skewDyad_apply, Pi.add_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]; ring
  · apply ext_fin3
    · simp only [mul, diagDyad_apply, skewDyad_apply, Pi.add_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]; ring
    · simp only [mul, diagDyad_apply, skewDyad_apply, Pi.add_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]; ring
    · simp only [mul, diagDyad_apply, skewDyad_apply, Pi.add_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]; ring

/-- All six maximal abelian dimension invariants of `P315` equal `2`. -/
theorem invariants :
    alpha ℂ bracket = 2 ∧ beta ℂ bracket = 2 ∧ alphaA ℂ P315 = 2 ∧ betaA ℂ P315 = 2 ∧
      alphaL ℂ bracket = 2 ∧ betaL ℂ bracket = 2 := by
  have hdim : Module.finrank ℂ P315 = 2 + 1 := finrank_commAssoc_fin _ _ _
  have hmul : (CommAssocSpace.basis 0 : P315) * CommAssocSpace.basis 0 ≠ 0 := by
    intro h; have h1 := congrArg (fun v : P315 ↦ v.val 1) h
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, CommAssocSpace.basis_val_eq] at h1
    simp [mul] at h1
  have hbr : bracket (CommAssocSpace.basis 0) (CommAssocSpace.basis 2) ≠ 0 := by
    intro h; have h1 := congrArg (fun v : P315 ↦ v.val 1) h; simp [bracket] at h1
  let I : Submodule ℂ P315 := LinearMap.ker (CommAssocSpace.coord 0)
  have hI : IsIdeal bracket I := by
    rw [isIdeal_iff_of_isPoissonBracket isPoissonBracket]
    intro x _ y; refine ⟨?_, ?_⟩
    · change (x * y).val 0 = 0; simp [mul]
    · change (bracket x y).val 0 = 0; simp [bracket]
  have hAb : IsAbelian bracket I := by
    rw [isAbelian_iff]; intro x hx y hy
    have hx0 : x.val 0 = 0 := hx; have hy0 : y.val 0 = 0 := hy
    refine ⟨?_, ?_⟩
    · apply ext_val3 <;> simp [mul, hx0]
    · apply ext_val3 <;> simp [bracket, hx0, hy0]
  exact invariants_of_codim_one_ideal hdim hmul hbr hI hAb (finrank_ker_coord 0)

end P315

namespace P316

/-- Associative multiplication `e₁ · e₂ = e₃` of `P316`. -/
def mul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := symDyad 0 1 2

/-- Commutativity of `P316.mul`. -/
lemma mul_comm (x y : Fin 3 → ℂ) : mul x y = mul y x := by
  apply ext_fin3
  · simp only [mul, symDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · simp only [mul, symDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · simp only [mul, symDyad_apply, Fin.isValue, ↓reduceIte]; ring

/-- Associativity of `P316.mul`. -/
lemma mul_assoc (x y z : Fin 3 → ℂ) : mul (mul x y) z = mul x (mul y z) := by
  apply ext_fin3
  · simp only [mul, symDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · simp only [mul, symDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · simp only [mul, symDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring

end P316

/-- The 3-dimensional complex Poisson algebra family `P316` (`e₁ · e₂ = e₃`, `[e₁, e₂] = p e₃`).
-/
abbrev P316 : Type := CommAssocSpace P316.mul P316.mul_comm P316.mul_assoc

namespace P316

/-- Parametric Poisson bracket `[e₁, e₂] = p e₃` on `P316`. -/
def bracket (p : ℂ) : P316 →ₗ[ℂ] P316 →ₗ[ℂ] P316 :=
  CommAssocSpace.liftBil (p • skewDyad 0 1 2)

/-- `P316.bracket p` is a valid Poisson bracket on `P316` for every `p : ℂ`. -/
theorem isPoissonBracket (p : ℂ) : IsPoissonBracket (bracket p) := by
  refine CommAssocSpace.isPoissonBracket_liftBil (fun x ↦ ?_) (fun x y z ↦ ?_) (fun x y z ↦ ?_)
  · apply ext_fin3 <;>
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, skewDyad_apply, Pi.zero_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring
  · apply ext_fin3 <;>
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, skewDyad_apply, Pi.add_apply,
        Pi.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring
  · apply ext_fin3 <;>
      simp only [mul, symDyad_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        skewDyad_apply, Pi.add_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

/-- For `p ≠ 0`, all six maximal abelian dimension invariants of `P316` equal `2`. -/
theorem invariants {p : ℂ} (hp : p ≠ 0) :
    alpha ℂ (bracket p) = 2 ∧ beta ℂ (bracket p) = 2 ∧ alphaA ℂ P316 = 2 ∧
      betaA ℂ P316 = 2 ∧ alphaL ℂ (bracket p) = 2 ∧ betaL ℂ (bracket p) = 2 := by
  have hdim : Module.finrank ℂ P316 = 2 + 1 := finrank_commAssoc_fin _ _ _
  have hmul : (CommAssocSpace.basis 0 : P316) * CommAssocSpace.basis 1 ≠ 0 := by
    intro h; have h1 := congrArg (fun v : P316 ↦ v.val 2) h
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val] at h1
    repeat rw [CommAssocSpace.basis_val_eq] at h1
    simp [mul] at h1
  have hbr : bracket p (CommAssocSpace.basis 0) (CommAssocSpace.basis 1) ≠ 0 := by
    intro h; have h1 := congrArg (fun v : P316 ↦ v.val 2) h; simp [bracket, hp] at h1
  let I : Submodule ℂ P316 := LinearMap.ker (CommAssocSpace.coord 0)
  have hI : IsIdeal (bracket p) I := by
    rw [isIdeal_iff_of_isPoissonBracket (isPoissonBracket p)]
    intro x _ y; refine ⟨?_, ?_⟩
    · change (x * y).val 0 = 0; simp [mul]
    · change (bracket p x y).val 0 = 0; simp [bracket]
  have hAb : IsAbelian (bracket p) I := by
    rw [isAbelian_iff]; intro x hx y hy
    have hx0 : x.val 0 = 0 := hx; have hy0 : y.val 0 = 0 := hy
    refine ⟨?_, ?_⟩
    · apply ext_val3 <;> simp [mul, hx0, hy0]
    · apply ext_val3 <;> simp [bracket, hx0, hy0]
  exact invariants_of_codim_one_ideal hdim hmul hbr hI hAb (finrank_ker_coord 0)

end P316

namespace P318

/-- Associative multiplication `e₁ · e₁ = e₁, e₁ · e₂ = e₂, e₁ · e₃ = e₃` of `P318`. -/
def mul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  diagDyad 0 0 + symDyad 0 1 1 + symDyad 0 2 2

/-- Commutativity of `P318.mul`. -/
lemma mul_comm (x y : Fin 3 → ℂ) : mul x y = mul y x := by
  apply ext_fin3 <;>
    simp only [mul, LinearMap.add_apply, Pi.add_apply, diagDyad_apply, symDyad_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte] <;> ring

/-- Associativity of `P318.mul`. -/
lemma mul_assoc (x y z : Fin 3 → ℂ) : mul (mul x y) z = mul x (mul y z) := by
  apply ext_fin3 <;>
    simp only [mul, LinearMap.add_apply, Pi.add_apply, diagDyad_apply, symDyad_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte] <;> ring

end P318

/-- The 3-dimensional complex Poisson algebra `P318` (`e₁` multiplicative identity,
`[e₂, e₃] = e₂`). -/
abbrev P318 : Type := CommAssocSpace P318.mul P318.mul_comm P318.mul_assoc

namespace P318

/-- Poisson bracket `[e₂, e₃] = e₂` on `P318`. -/
def bracket : P318 →ₗ[ℂ] P318 →ₗ[ℂ] P318 :=
  CommAssocSpace.liftBil (skewDyad 1 2 1)

/-- `P318.bracket` is a valid Poisson bracket on `P318`. -/
theorem isPoissonBracket : IsPoissonBracket bracket := by
  refine CommAssocSpace.isPoissonBracket_liftBil (fun x ↦ ?_) (fun x y z ↦ ?_) (fun x y z ↦ ?_)
  · apply ext_fin3
    · simp only [skewDyad_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · simp only [skewDyad_apply, Pi.zero_apply, Fin.isValue, ↓reduceIte]; ring
    · simp only [skewDyad_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · apply ext_fin3 <;>
      simp only [skewDyad_apply, Pi.add_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte] <;> ring
  · apply ext_fin3 <;>
      simp only [mul, LinearMap.add_apply, Pi.add_apply, diagDyad_apply, symDyad_apply,
        skewDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

/-- The basis element `e₁` is a two-sided multiplicative identity of the associative part of
`P318`. -/
theorem mul_identity (x : P318) :
    (CommAssocSpace.basis 0 : P318) * x = x ∧ x * (CommAssocSpace.basis 0 : P318) = x := by
  refine ⟨?_, ?_⟩
  · apply ext_val3 <;> (rw [CommAssocSpace.mul_val, CommAssocSpace.basis_val_eq]; simp [mul])
  · apply ext_val3 <;> (rw [CommAssocSpace.mul_val, CommAssocSpace.basis_val_eq]; simp [mul])

/-- `P318` is not solvable as a Poisson algebra, whereas its underlying Lie algebra is solvable. -/
theorem not_isSolvable_and_lieIsSolvable :
    ¬ IsSolvable bracket ∧ LieAlgebra.IsSolvable isPoissonBracket.LieAlg := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm⟩
    have he0 : ∀ k : ℕ, (CommAssocSpace.basis 0 : P318) ∈
        Dialgebra.derivedSeries (mulBil ℂ P318) bracket k := by
      intro k; induction k with
      | zero => rw [Dialgebra.derivedSeries_zero]; exact Submodule.mem_top
      | succ k ih =>
        rw [Dialgebra.derivedSeries_succ]
        have hm0 := Dialgebra.mem_prodSubmodule_of_mem (f := mulBil ℂ P318) ih ih
        rw [mulBil_apply, (mul_identity (CommAssocSpace.basis 0)).1] at hm0
        exact Submodule.mem_sup_left hm0
    have hmem : (CommAssocSpace.basis 0 : P318) ∈ (⊥ : Submodule ℂ P318) := hm ▸ he0 m
    have hzero : (CommAssocSpace.basis 0 : P318) = 0 := (Submodule.mem_bot ℂ).mp hmem
    have h1 := congrArg (fun v : P318 ↦ v.val 0) hzero
    simp at h1
  · rw [LieAlgebra.isSolvable_iff ℂ]
    refine ⟨2, ?_⟩
    rw [← LieSubmodule.toSubmodule_inj, LieSubmodule.bot_toSubmodule, eq_bot_iff]
    have h1 : ∀ u ∈ (LieAlgebra.derivedSeries ℂ isPoissonBracket.LieAlg 1).toSubmodule,
        u.val.val 0 = 0 ∧ u.val.val 2 = 0 := by
      intro u hu
      change u ∈ (LieAlgebra.derivedSeriesOfIdeal ℂ isPoissonBracket.LieAlg 1 ⊤).toSubmodule at hu
      rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
      refine Submodule.span_induction ?_ ⟨rfl, rfl⟩
        (fun a b _ _ ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩)
        (fun c a _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩) hu
      rintro _ ⟨x, -, y, -, rfl⟩
      exact ⟨by rw [LiePart.bracket_val]; simp [bracket],
        by rw [LiePart.bracket_val]; simp [bracket]⟩
    intro u hu
    change u ∈ (LieAlgebra.derivedSeriesOfIdeal ℂ isPoissonBracket.LieAlg 2 ⊤).toSubmodule at hu
    rw [show (2 : ℕ) = 1 + 1 from rfl, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hu
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨_, hx2⟩ := h1 x hx; obtain ⟨_, hy2⟩ := h1 y hy
    rw [Submodule.mem_bot]
    apply LiePart.ext; apply ext_val3
    · rw [LiePart.bracket_val]; simp [bracket]
    · rw [LiePart.bracket_val]; simp [bracket, hx2, hy2]
    · rw [LiePart.bracket_val]; simp [bracket]

/-- The subspace `span(e₁, e₂)` (`coord 2 = 0`) of `P318`, which is the Lie nilradical of
`(P318)_L`. -/
def lieNilradical : Submodule ℂ P318 := LinearMap.ker (CommAssocSpace.coord 2)

/-- `P318.lieNilradical` is an abelian Lie ideal containing every nilpotent Lie ideal of
`(P318)_L`, yet is neither an associative ideal nor a Poisson ideal of `P318`. -/
theorem lieNilradical_isLieIdeal_and_not_isIdeal :
    IsLieIdeal bracket lieNilradical ∧ IsLieAbelian bracket lieNilradical ∧
      (∀ J : LieIdeal ℂ isPoissonBracket.LieAlg, LieRing.IsNilpotent J →
        (lieIdealEquiv isPoissonBracket J).1 ≤ lieNilradical) ∧
      ¬ IsAssocIdeal lieNilradical ∧ ¬ IsIdeal bracket lieNilradical := by
  have hnot_assoc : ¬ IsAssocIdeal lieNilradical := by
    intro hA
    have he0 : (CommAssocSpace.basis 0 : P318) ∈ lieNilradical := by simp [lieNilradical]
    have hm := hA _ he0 (CommAssocSpace.basis 2)
    rw [(mul_identity _).1] at hm
    change (CommAssocSpace.basis 2 : P318).val 2 = 0 at hm
    simp at hm
  refine ⟨?_, ?_, ?_, hnot_assoc, fun hI ↦ hnot_assoc hI.isAssocIdeal⟩
  · rw [isLieIdeal_iff_of_isPoissonBracket isPoissonBracket]
    intro x _ y; simp [lieNilradical, bracket]
  · intro x hx y hy
    have hx2 : x.val 2 = 0 := hx; have hy2 : y.val 2 = 0 := hy
    apply ext_val3 <;> simp [bracket, hx2, hy2]
  · intro J hnil x hx
    change x.val 2 = 0
    by_contra hx2
    rcases Submodule.mem_map.mp hx with ⟨x', hx', hval⟩
    have hx'2 : x'.val.val 2 ≠ 0 := by
      have : x'.val = x := hval
      rwa [this]
    let e1L : isPoissonBracket.LieAlg := ⟨CommAssocSpace.basis 1⟩
    have hlie_mem : ⁅e1L, x'⁆ ∈ J := lie_mem_right ℂ isPoissonBracket.LieAlg J e1L x' hx'
    have hlie_eq : (x'.val.val 2)⁻¹ • ⁅e1L, x'⁆ = e1L := by
      apply LiePart.ext; apply ext_val3
      · rw [LiePart.smul_val, LiePart.bracket_val]; simp [e1L, bracket]
      · rw [LiePart.smul_val, LiePart.bracket_val]; simp [e1L, bracket, inv_mul_cancel₀ hx'2]
      · rw [LiePart.smul_val, LiePart.bracket_val]; simp [e1L, bracket]
    have he1_J : e1L ∈ J := hlie_eq ▸ J.smul_mem (x'.val.val 2)⁻¹ hlie_mem
    let yJ : J := ⟨(x'.val.val 2)⁻¹ • x', J.smul_mem _ hx'⟩
    let eJ : J := ⟨e1L, he1_J⟩
    have hlcs : ∀ k : ℕ, eJ ∈ (LieModule.lowerCentralSeries ℂ J J k).toSubmodule := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span']
        have hmem : ⁅yJ, eJ⁆ ∈ Submodule.span ℂ
            {z : J | ∃ a ∈ (⊤ : LieIdeal ℂ J), ∃ b ∈ LieModule.lowerCentralSeries ℂ J J k,
              ⁅a, b⁆ = z} :=
          Submodule.subset_span ⟨yJ, LieSubmodule.mem_top _, eJ, ih, rfl⟩
        have heqJ : (⁅yJ, eJ⁆ : J) = -eJ := by
          apply Subtype.ext; apply LiePart.ext
          change ⁅yJ.1, eJ.1⁆.val = (-e1L).val
          rw [LiePart.bracket_val, LiePart.neg_val]
          change bracket ((x'.val.val 2)⁻¹ • x').val e1L.val = -e1L.val
          rw [LiePart.smul_val]
          apply ext_val3
          · simp [e1L, bracket]
          · simp [e1L, bracket, inv_mul_cancel₀ hx'2]
          · simp [e1L, bracket]
        rw [heqJ] at hmem
        simpa using Submodule.neg_mem _ hmem
    rw [show LieRing.IsNilpotent J ↔ _ from LieModule.isNilpotent_iff ℂ J J] at hnil
    obtain ⟨m, hm⟩ := hnil
    have hmem_bot : eJ ∈ (⊥ : LieSubmodule ℂ J J).toSubmodule := hm ▸ hlcs m
    have hbot : eJ = 0 := (Submodule.mem_bot ℂ).mp hmem_bot
    have hbad := congrArg (fun z : J ↦ z.1.val.val 1) hbot
    simp [eJ, e1L] at hbad

/-- The maximal abelian dimension invariants of `P318` are `(1, 1, 2, 2, 2, 2)`. -/
theorem invariants :
    alpha ℂ bracket = 1 ∧ beta ℂ bracket = 1 ∧ alphaA ℂ P318 = 2 ∧ betaA ℂ P318 = 2 ∧
      alphaL ℂ bracket = 2 ∧ betaL ℂ bracket = 2 := by
  have hdim : Module.finrank ℂ P318 = 2 + 1 := finrank_commAssoc_fin _ _ _
  have hmul : (CommAssocSpace.basis 0 : P318) * CommAssocSpace.basis 0 ≠ 0 := by
    intro h; have h1 := congrArg (fun v : P318 ↦ v.val 0) h
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, CommAssocSpace.basis_val_eq] at h1
    simp [mul] at h1
  have hbr : bracket (CommAssocSpace.basis 1) (CommAssocSpace.basis 2) ≠ 0 := by
    intro h; have h1 := congrArg (fun v : P318 ↦ v.val 1) h; simp [bracket] at h1
  let I : Submodule ℂ P318 :=
    LinearMap.ker (LinearMap.prod (CommAssocSpace.coord 0) (CommAssocSpace.coord 2))
  have hI : IsIdeal bracket I := by
    rw [isIdeal_iff_of_isPoissonBracket isPoissonBracket]
    intro x hx y
    obtain ⟨hx0, hx2⟩ := (mem_ker_prod_iff _ _ x).mp hx
    rw [CommAssocSpace.coord_apply] at hx0 hx2
    refine ⟨(mem_ker_prod_iff _ _ _).mpr ⟨?_, ?_⟩, (mem_ker_prod_iff _ _ _).mpr ⟨?_, ?_⟩⟩
    · change (x * y).val 0 = 0; simp [mul, hx0]
    · change (x * y).val 2 = 0; simp [mul, hx0, hx2]
    · change (bracket x y).val 0 = 0; simp [bracket]
    · change (bracket x y).val 2 = 0; simp [bracket]
  have hAb : IsAbelian bracket I := by
    rw [isAbelian_iff]; intro x hx y hy
    obtain ⟨hx0, hx2⟩ := (mem_ker_prod_iff _ _ x).mp hx
    obtain ⟨hy0, hy2⟩ := (mem_ker_prod_iff _ _ y).mp hy
    rw [CommAssocSpace.coord_apply] at hx0 hx2 hy0 hy2
    refine ⟨?_, ?_⟩
    · apply ext_val3 <;> simp [mul, hx0, hy0]
    · apply ext_val3 <;> simp [bracket, hx2, hy2]
  let IA : Submodule ℂ P318 := LinearMap.ker (CommAssocSpace.coord 0)
  have hIA : IsAssocIdeal IA := fun x hx y ↦ by
    have hx0 : x.val 0 = 0 := hx
    change (x * y).val 0 = 0; simp [mul, hx0]
  have hIAAb : IsAssocAbelian IA := fun x hx y hy ↦ by
    have hx0 : x.val 0 = 0 := hx; have hy0 : y.val 0 = 0 := hy
    apply ext_val3 <;> simp [mul, hx0, hy0]
  have hIAdim : Module.finrank ℂ IA = 2 := finrank_ker_coord 0
  have ha_ub : ∀ A : Submodule ℂ P318, IsAbelian bracket A → Module.finrank ℂ A ≤ 1 := by
    intro A hAAb
    rw [isAbelian_iff] at hAAb
    have hle : A ≤ IA := fun x hx ↦ by
      change x.val 0 = 0
      simpa [mul] using congrArg (fun v : P318 ↦ v.val 0) ((hAAb x hx x hx).1)
    have hnot : ¬ ((CommAssocSpace.basis 1 : P318) ∈ A ∧
        (CommAssocSpace.basis 2 : P318) ∈ A) := fun ⟨h1, h2⟩ ↦
      hbr ((hAAb _ h1 _ h2).2)
    have hbound := finrank_le_pred_of_le_proper hle (by simp [IA]) (by simp [IA]) hnot
    omega
  have hIL := lieNilradical_isLieIdeal_and_not_isIdeal
  exact invariants_of_poisson_bound hdim hmul hbr hI hAb
    (finrank_ker_coord_pair (by decide)) ha_ub hIA hIAAb hIAdim
    hIL.1 hIL.2.1 (finrank_ker_coord 2)

end P318

namespace P320

/-- Associative multiplication `e₁ · e₁ = e₁` of `P320`. -/
def mul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := diagDyad 0 0

/-- Commutativity of `P320.mul`. -/
lemma mul_comm (x y : Fin 3 → ℂ) : mul x y = mul y x := by
  apply ext_fin3
  · simp only [mul, diagDyad_apply, Fin.isValue, ↓reduceIte]; ring
  · simp only [mul, diagDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · simp only [mul, diagDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]

/-- Associativity of `P320.mul`. -/
lemma mul_assoc (x y z : Fin 3 → ℂ) : mul (mul x y) z = mul x (mul y z) := by
  apply ext_fin3
  · simp only [mul, diagDyad_apply, Fin.isValue, ↓reduceIte]; ring
  · simp only [mul, diagDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · simp only [mul, diagDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]

end P320

/-- The 3-dimensional complex Poisson algebra `P320` (`e₁ · e₁ = e₁`, `[e₂, e₃] = e₂`). -/
abbrev P320 : Type := CommAssocSpace P320.mul P320.mul_comm P320.mul_assoc

namespace P320

/-- Poisson bracket `[e₂, e₃] = e₂` on `P320`. -/
def bracket : P320 →ₗ[ℂ] P320 →ₗ[ℂ] P320 :=
  CommAssocSpace.liftBil (skewDyad 1 2 1)

/-- `P320.bracket` is a valid Poisson bracket on `P320`. -/
theorem isPoissonBracket : IsPoissonBracket bracket := by
  refine CommAssocSpace.isPoissonBracket_liftBil (fun x ↦ ?_) (fun x y z ↦ ?_) (fun x y z ↦ ?_)
  · apply ext_fin3
    · simp only [skewDyad_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · simp only [skewDyad_apply, Pi.zero_apply, Fin.isValue, ↓reduceIte]; ring
    · simp only [skewDyad_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  · apply ext_fin3 <;>
      simp only [skewDyad_apply, Pi.add_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte] <;> ring
  · apply ext_fin3
    · simp only [mul, diagDyad_apply, skewDyad_apply, Pi.add_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]; ring
    · simp only [mul, diagDyad_apply, skewDyad_apply, Pi.add_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]; ring
    · simp only [mul, diagDyad_apply, skewDyad_apply, Pi.add_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte]; ring

/-- The 2-dimensional subspace `span(e₁, e₂)` (`coord 2 = 0`) of `P320`. -/
def spanE1E2 : Submodule ℂ P320 := LinearMap.ker (CommAssocSpace.coord 2)

/-- `span(e₁, e₂)` in `P320` is a 2-dimensional abelian Lie ideal that is not associatively
abelian. -/
theorem spanE1E2_not_isAssocAbelian :
    IsLieIdeal bracket spanE1E2 ∧ IsLieAbelian bracket spanE1E2 ∧
      Module.finrank ℂ spanE1E2 = 2 ∧ ¬ IsAssocAbelian spanE1E2 := by
  refine ⟨?_, ?_, finrank_ker_coord 2, ?_⟩
  · rw [isLieIdeal_iff_of_isPoissonBracket isPoissonBracket]
    intro x _ y; simp [spanE1E2, bracket]
  · intro x hx y hy
    have hx2 : x.val 2 = 0 := hx; have hy2 : y.val 2 = 0 := hy
    apply ext_val3 <;> simp [bracket, hx2, hy2]
  · intro hA
    have he0 : (CommAssocSpace.basis 0 : P320) ∈ spanE1E2 := by simp [spanE1E2]
    have h0 := congrArg (fun v : P320 ↦ v.val 0) (hA _ he0 _ he0)
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, CommAssocSpace.basis_val_eq] at h0
    simp [mul] at h0

/-- The 1-dimensional subspace `span(e₃)` (`coord 0 = 0 ∧ coord 1 = 0`) of `P320`. -/
def spanE3 : Submodule ℂ P320 :=
  LinearMap.ker (LinearMap.prod (CommAssocSpace.coord 0) (CommAssocSpace.coord 1))

/-- The 2-dimensional subspace `span(e₁, e₃)` (`coord 1 = 0`) of `P320`. -/
def spanE1E3 : Submodule ℂ P320 := LinearMap.ker (CommAssocSpace.coord 1)

/-- In `P320`, `span(e₃)` is a 1-dimensional abelian Poisson subalgebra that is not a Poisson
ideal, and its normalizer is the non-abelian subalgebra `span(e₁, e₃)`. -/
theorem spanE3_not_isIdeal_and_normalizer :
    IsAbelian bracket spanE3 ∧ Module.finrank ℂ spanE3 = 1 ∧ ¬ IsIdeal bracket spanE3 ∧
      normalizer bracket spanE3 = spanE1E3 ∧ ¬ IsAbelian bracket spanE1E3 := by
  refine ⟨?_, finrank_ker_coord_pair (by decide), ?_, ?_, ?_⟩
  · rw [isAbelian_iff]; intro x hx y hy
    obtain ⟨hx0, hx1⟩ := (mem_ker_prod_iff _ _ x).mp hx
    obtain ⟨_, hy1⟩ := (mem_ker_prod_iff _ _ y).mp hy
    rw [CommAssocSpace.coord_apply] at hx0 hx1 hy1
    refine ⟨?_, ?_⟩
    · apply ext_val3 <;> simp [mul, hx0]
    · apply ext_val3 <;> simp [bracket, hx1, hy1]
  · intro hI
    have he2 : (CommAssocSpace.basis 2 : P320) ∈ spanE3 :=
      (mem_ker_prod_iff _ _ _).mpr ⟨by simp, by simp⟩
    have hmem := (hI _ he2 (CommAssocSpace.basis 1)).2.2.1
    obtain ⟨_, hbad⟩ := (mem_ker_prod_iff _ _ _).mp hmem
    simp [bracket] at hbad
  · ext x
    rw [mem_normalizer_iff_of_isPoissonBracket isPoissonBracket]
    refine ⟨fun hx ↦ ?_, fun hx a ha ↦ ?_⟩
    · have he2 : (CommAssocSpace.basis 2 : P320) ∈ spanE3 :=
        (mem_ker_prod_iff _ _ _).mpr ⟨by simp, by simp⟩
      obtain ⟨_, hb⟩ := hx _ he2
      obtain ⟨_, hx1⟩ := (mem_ker_prod_iff _ _ _).mp hb
      simpa [spanE1E3, bracket] using hx1
    · have hx1 : x.val 1 = 0 := hx
      obtain ⟨ha0, ha1⟩ := (mem_ker_prod_iff _ _ a).mp ha
      rw [CommAssocSpace.coord_apply] at ha0 ha1
      refine ⟨(mem_ker_prod_iff _ _ _).mpr ⟨?_, ?_⟩, (mem_ker_prod_iff _ _ _).mpr ⟨?_, ?_⟩⟩
      · change (x * a).val 0 = 0; simp [mul, ha0]
      · change (x * a).val 1 = 0; simp [mul]
      · change (bracket x a).val 0 = 0; simp [bracket]
      · change (bracket x a).val 1 = 0; simp [bracket, hx1, ha1]
  · intro hAb
    rw [isAbelian_iff] at hAb
    have he0 : (CommAssocSpace.basis 0 : P320) ∈ spanE1E3 := by simp [spanE1E3]
    have h0 := congrArg (fun v : P320 ↦ v.val 0) ((hAb _ he0 _ he0).1)
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, CommAssocSpace.basis_val_eq] at h0
    simp [mul] at h0

/-- The maximal abelian dimension invariants of `P320` are `(1, 1, 2, 2, 2, 2)`. -/
theorem invariants :
    alpha ℂ bracket = 1 ∧ beta ℂ bracket = 1 ∧ alphaA ℂ P320 = 2 ∧ betaA ℂ P320 = 2 ∧
      alphaL ℂ bracket = 2 ∧ betaL ℂ bracket = 2 := by
  have hdim : Module.finrank ℂ P320 = 2 + 1 := finrank_commAssoc_fin _ _ _
  have hmul : (CommAssocSpace.basis 0 : P320) * CommAssocSpace.basis 0 ≠ 0 := by
    intro h; have h1 := congrArg (fun v : P320 ↦ v.val 0) h
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, CommAssocSpace.basis_val_eq] at h1
    simp [mul] at h1
  have hbr : bracket (CommAssocSpace.basis 1) (CommAssocSpace.basis 2) ≠ 0 := by
    intro h; have h1 := congrArg (fun v : P320 ↦ v.val 1) h; simp [bracket] at h1
  let I : Submodule ℂ P320 :=
    LinearMap.ker (LinearMap.prod (CommAssocSpace.coord 0) (CommAssocSpace.coord 2))
  have hI : IsIdeal bracket I := by
    rw [isIdeal_iff_of_isPoissonBracket isPoissonBracket]
    intro x hx y
    obtain ⟨hx0, _⟩ := (mem_ker_prod_iff _ _ x).mp hx
    rw [CommAssocSpace.coord_apply] at hx0
    refine ⟨(mem_ker_prod_iff _ _ _).mpr ⟨?_, ?_⟩, (mem_ker_prod_iff _ _ _).mpr ⟨?_, ?_⟩⟩
    · change (x * y).val 0 = 0; simp [mul, hx0]
    · change (x * y).val 2 = 0; simp [mul]
    · change (bracket x y).val 0 = 0; simp [bracket]
    · change (bracket x y).val 2 = 0; simp [bracket]
  have hAb : IsAbelian bracket I := by
    rw [isAbelian_iff]; intro x hx y hy
    obtain ⟨hx0, hx2⟩ := (mem_ker_prod_iff _ _ x).mp hx
    obtain ⟨_, hy2⟩ := (mem_ker_prod_iff _ _ y).mp hy
    rw [CommAssocSpace.coord_apply] at hx0 hx2 hy2
    refine ⟨?_, ?_⟩
    · apply ext_val3 <;> simp [mul, hx0]
    · apply ext_val3 <;> simp [bracket, hx2, hy2]
  let IA : Submodule ℂ P320 := LinearMap.ker (CommAssocSpace.coord 0)
  have hIA : IsAssocIdeal IA := fun x hx y ↦ by
    have hx0 : x.val 0 = 0 := hx
    change (x * y).val 0 = 0; simp [mul, hx0]
  have hIAAb : IsAssocAbelian IA := fun x hx y _ ↦ by
    have hx0 : x.val 0 = 0 := hx
    apply ext_val3 <;> simp [mul, hx0]
  have hIAdim : Module.finrank ℂ IA = 2 := finrank_ker_coord 0
  have ha_ub : ∀ A : Submodule ℂ P320, IsAbelian bracket A → Module.finrank ℂ A ≤ 1 := by
    intro A hAAb
    rw [isAbelian_iff] at hAAb
    have hle : A ≤ IA := fun x hx ↦ by
      change x.val 0 = 0
      simpa [mul] using congrArg (fun v : P320 ↦ v.val 0) ((hAAb x hx x hx).1)
    have hnot : ¬ ((CommAssocSpace.basis 1 : P320) ∈ A ∧
        (CommAssocSpace.basis 2 : P320) ∈ A) := fun ⟨h1, h2⟩ ↦
      hbr ((hAAb _ h1 _ h2).2)
    have hbound := finrank_le_pred_of_le_proper hle (by simp [IA]) (by simp [IA]) hnot
    omega
  have hIL := spanE1E2_not_isAssocAbelian
  exact invariants_of_poisson_bound hdim hmul hbr hI hAb
    (finrank_ker_coord_pair (by decide)) ha_ub hIA hIAAb hIAdim
    hIL.1 hIL.2.1 hIL.2.2.1

/-- In `P320`, `alpha < betaA` and `alpha < betaL`, illustrating that an abelian ideal of
`(P320)_A` or `(P320)_L` need not yield an abelian Poisson subalgebra of the same dimension. -/
theorem alpha_lt_betaA_and_betaL :
    alpha ℂ bracket < betaA ℂ P320 ∧ alpha ℂ bracket < betaL ℂ bracket := by
  obtain ⟨ha, _, _, hbA, _, hbL⟩ := invariants
  omega

end P320

end PoissonAlgebra

end Papers.arxiv_2405_05859
