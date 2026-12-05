module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Shestakov, Zerui Zhang, "An Anick type
   wild automorphism of free Poisson algebras", arXiv:2407.04919,
   https://arxiv.org/abs/2407.04919. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Poisson.FreeAbelianization
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Tame and Elementary Automorphisms of Free Poisson and Polynomial Algebras

This module formalizes Section 2 of Shestakov and Zhang (`arXiv:2407.04919`), introducing the
free Poisson algebra `P_n` and polynomial algebra `C_n` in `n` variables over a field `k`, their
Poisson endomorphism monoids and automorphism groups, the abelianization homomorphism
`π_n : P_n →ₐ[k] C_n` and induced map `φ ↦ overline φ`, elementary automorphisms `σ(i, α, f)`,
tame automorphism subgroups `TA(P_n)` and `TA(C_n)`, transposition automorphisms `σ_{pq}`, the
fundamental elementary relations, the normal form for `TA(P_3)`, and Lemma 2.1 describing the
kernel of `Π : TA(P_n) →* TA(C_n)` as the normal closure of elementary automorphisms `σ(i, 1, f)`
with `f ∈ Ker(π_n)`.

All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_04919

section FreePoissonAndPolynomial

variable (k : Type*) [Field k] (n : ℕ)

/-- The free Poisson algebra `P_n` in `n` variables over a field `k`. -/
abbrev FreePoissonN : Type _ := FreePoissonAlgebra k (Fin n)

/-- The canonical Kirillov-Kostant-Souriau Poisson bracket on `FreePoissonN k n`. -/
noncomputable def freePoissonBracketN :
    FreePoissonN k n →ₗ[k] FreePoissonN k n →ₗ[k] FreePoissonN k n :=
  FreePoissonAlgebra.bracket k (Fin n)

/-- The commutative polynomial algebra `C_n` in `n` variables over `k`. -/
abbrev PolyN : Type _ := MvPolynomial (Fin n) k

/-- The canonical abelianization homomorphism `π_n : P_n →ₐ[k] C_n` sending Poisson brackets
to zero. -/
noncomputable def abelianizeN : FreePoissonN k n →ₐ[k] PolyN k n :=
  FreePoissonAlgebra.abelianize

/-- The canonical `k`-algebra right-inverse section `C_n →ₐ[k] P_n` of `abelianizeN k n`. -/
noncomputable def polySectionN : PolyN k n →ₐ[k] FreePoissonN k n :=
  FreePoissonAlgebra.polySection

variable {n}

/-- The `i`-th canonical generator `x_i` of `FreePoissonN k n`. -/
noncomputable def freePoissonVar (i : Fin n) : FreePoissonN k n :=
  FreePoissonAlgebra.of k i

/-- The `i`-th canonical variable `x_i` of `PolyN k n`. -/
noncomputable def polyVar (i : Fin n) : PolyN k n :=
  MvPolynomial.X i

variable {k}

theorem freePoissonBracketN_def :
    freePoissonBracketN k n = FreePoissonAlgebra.bracket k (Fin n) := by rfl

@[simp, grind =]
theorem freePoissonBracketN_apply (a b : FreePoissonN k n) :
    freePoissonBracketN k n a b = FreePoissonAlgebra.bracket k (Fin n) a b := by rfl

theorem isPoissonBracket_freePoissonBracketN :
    (freePoissonBracketN k n).IsPoissonBracket :=
  FreePoissonAlgebra.isPoissonBracket_bracket k (Fin n)

theorem freePoissonVar_def (i : Fin n) :
    freePoissonVar k i = FreePoissonAlgebra.of k i := by rfl

theorem polyVar_def (i : Fin n) :
    polyVar k i = MvPolynomial.X i := by rfl

theorem abelianizeN_def :
    abelianizeN k n = FreePoissonAlgebra.abelianize := by rfl

@[simp, grind =]
theorem abelianizeN_var (i : Fin n) :
    abelianizeN k n (freePoissonVar k i) = polyVar k i :=
  FreePoissonAlgebra.abelianize_of i

theorem isPoissonAlgHom_abelianizeN :
    LinearMap.IsPoissonAlgHom (freePoissonBracketN k n) 0 (abelianizeN k n) :=
  FreePoissonAlgebra.isPoissonAlgHom_abelianize

theorem polySectionN_def :
    polySectionN k n = FreePoissonAlgebra.polySection := by rfl

@[simp, grind =]
theorem polySectionN_var (i : Fin n) :
    polySectionN k n (polyVar k i) = freePoissonVar k i :=
  FreePoissonAlgebra.polySection_X i

@[simp, grind =]
theorem abelianizeN_polySectionN (p : PolyN k n) :
    abelianizeN k n (polySectionN k n p) = p :=
  FreePoissonAlgebra.abelianize_polySection p

theorem sub_polySectionN_abelianizeN_mem_ker (f : FreePoissonN k n) :
    f - polySectionN k n (abelianizeN k n f) ∈ RingHom.ker (abelianizeN k n) :=
  FreePoissonAlgebra.sub_polySection_abelianize_mem_ker f

end FreePoissonAndPolynomial

section EndomorphismsAndAutomorphisms

/-- A Poisson `k`-algebra endomorphism of `FreePoissonN k n`. -/
structure PoissonEnd (k : Type*) [Field k] (n : ℕ) where
  /-- The underlying `k`-algebra endomorphism. -/
  toAlgHom : FreePoissonN k n →ₐ[k] FreePoissonN k n
  /-- Compatibility with the canonical Poisson bracket. -/
  isPoissonAlgHom :
    LinearMap.IsPoissonAlgHom (freePoissonBracketN k n) (freePoissonBracketN k n) toAlgHom

/-- A Poisson `k`-algebra automorphism of `FreePoissonN k n`. -/
structure PoissonAut (k : Type*) [Field k] (n : ℕ) where
  /-- The underlying `k`-algebra automorphism. -/
  toAlgEquiv : FreePoissonN k n ≃ₐ[k] FreePoissonN k n
  /-- Compatibility with the canonical Poisson bracket. -/
  isPoissonAlgHom :
    LinearMap.IsPoissonAlgHom (freePoissonBracketN k n) (freePoissonBracketN k n)
      toAlgEquiv.toAlgHom

/-- A `k`-algebra endomorphism of the polynomial algebra `PolyN k n`. -/
abbrev PolyEnd (k : Type*) [Field k] (n : ℕ) : Type _ := PolyN k n →ₐ[k] PolyN k n

/-- A `k`-algebra automorphism of the polynomial algebra `PolyN k n`. -/
abbrev PolyAut (k : Type*) [Field k] (n : ℕ) : Type _ := PolyN k n ≃ₐ[k] PolyN k n

variable {k : Type*} [Field k] {n : ℕ}

instance : CoeFun (PoissonEnd k n) (fun _ ↦ FreePoissonN k n → FreePoissonN k n) where
  coe φ := φ.toAlgHom

@[simp]
theorem PoissonEnd.coe_toAlgHom (φ : PoissonEnd k n) (a : FreePoissonN k n) :
    φ.toAlgHom a = φ a := by rfl

@[ext]
theorem PoissonEnd.ext {φ ψ : PoissonEnd k n}
    (h : ∀ i : Fin n, φ (freePoissonVar k i) = ψ (freePoissonVar k i)) :
    φ = ψ := by
  have halg : φ.toAlgHom = ψ.toAlgHom :=
    FreePoissonAlgebra.poissonAlgHom_ext isPoissonBracket_freePoissonBracketN
      φ.isPoissonAlgHom ψ.isPoissonAlgHom h
  cases φ
  cases ψ
  cases halg
  rfl

theorem PoissonEnd.ext_apply {φ ψ : PoissonEnd k n}
    (h : ∀ a : FreePoissonN k n, φ a = ψ a) : φ = ψ :=
  PoissonEnd.ext fun i ↦ h (freePoissonVar k i)

theorem PoissonEnd.congr_fun {φ ψ : PoissonEnd k n} (h : φ = ψ) (a : FreePoissonN k n) :
    φ a = ψ a := by
  rw [h]

noncomputable instance : Monoid (PoissonEnd k n) where
  one := ⟨AlgHom.id k (FreePoissonN k n), LinearMap.isPoissonAlgHom_id _⟩
  mul φ ψ := ⟨φ.toAlgHom.comp ψ.toAlgHom, φ.isPoissonAlgHom.comp ψ.isPoissonAlgHom⟩
  mul_assoc _ _ _ := PoissonEnd.ext_apply fun _ ↦ rfl
  one_mul _ := PoissonEnd.ext_apply fun _ ↦ rfl
  mul_one _ := PoissonEnd.ext_apply fun _ ↦ rfl

@[simp]
theorem PoissonEnd.one_apply (a : FreePoissonN k n) :
    (1 : PoissonEnd k n) a = a := by rfl

@[simp]
theorem PoissonEnd.mul_apply (φ ψ : PoissonEnd k n) (a : FreePoissonN k n) :
    (φ * ψ) a = φ (ψ a) := by rfl

/-- The Poisson endomorphism `(f_0, ..., f_{n-1})` sending `x_i ↦ f i`. -/
noncomputable def PoissonEnd.ofTuple (f : Fin n → FreePoissonN k n) : PoissonEnd k n where
  toAlgHom := FreePoissonAlgebra.lift isPoissonBracket_freePoissonBracketN f
  isPoissonAlgHom := FreePoissonAlgebra.isPoissonAlgHom_lift isPoissonBracket_freePoissonBracketN f

@[simp]
theorem PoissonEnd.ofTuple_apply_var (f : Fin n → FreePoissonN k n) (i : Fin n) :
    PoissonEnd.ofTuple f (freePoissonVar k i) = f i :=
  FreePoissonAlgebra.lift_of _ f i

theorem PoissonEnd.eq_ofTuple (φ : PoissonEnd k n) :
    φ = PoissonEnd.ofTuple (fun i ↦ φ (freePoissonVar k i)) := by
  ext i
  simp

instance : CoeFun (PoissonAut k n) (fun _ ↦ FreePoissonN k n → FreePoissonN k n) where
  coe φ := φ.toAlgEquiv

@[simp]
theorem PoissonAut.coe_toAlgEquiv (φ : PoissonAut k n) (a : FreePoissonN k n) :
    φ.toAlgEquiv a = φ a := by rfl

@[simp]
theorem PoissonAut.coe_toAlgEquiv_toAlgHom (φ : PoissonAut k n) (a : FreePoissonN k n) :
    φ.toAlgEquiv.toAlgHom a = φ a := by rfl

/-- View a Poisson automorphism as a Poisson endomorphism. -/
noncomputable def PoissonAut.toPoissonEndHom (φ : PoissonAut k n) : PoissonEnd k n where
  toAlgHom := φ.toAlgEquiv.toAlgHom
  isPoissonAlgHom := φ.isPoissonAlgHom

@[simp]
theorem PoissonAut.coe_toPoissonEndHom (φ : PoissonAut k n) (a : FreePoissonN k n) :
    φ.toPoissonEndHom a = φ a := by rfl

theorem PoissonAut.toPoissonEndHom_injective :
    Function.Injective (PoissonAut.toPoissonEndHom (k := k) (n := n)) := by
  intro φ ψ h
  have halg : φ.toAlgEquiv = ψ.toAlgEquiv := by
    ext a
    exact PoissonEnd.congr_fun h a
  cases φ
  cases ψ
  cases halg
  rfl

@[ext]
theorem PoissonAut.ext {φ ψ : PoissonAut k n}
    (h : ∀ i : Fin n, φ (freePoissonVar k i) = ψ (freePoissonVar k i)) :
    φ = ψ :=
  PoissonAut.toPoissonEndHom_injective (PoissonEnd.ext h)

theorem PoissonAut.ext_apply {φ ψ : PoissonAut k n}
    (h : ∀ a : FreePoissonN k n, φ a = ψ a) : φ = ψ :=
  PoissonAut.ext fun i ↦ h (freePoissonVar k i)

theorem PoissonAut.congr_fun {φ ψ : PoissonAut k n} (h : φ = ψ) (a : FreePoissonN k n) :
    φ a = ψ a := by
  rw [h]

theorem PoissonAut.isPoissonAlgHom_symm (φ : PoissonAut k n) :
    LinearMap.IsPoissonAlgHom (freePoissonBracketN k n) (freePoissonBracketN k n)
      φ.toAlgEquiv.symm.toAlgHom := by
  rw [LinearMap.isPoissonAlgHom_iff]
  have hφ := (LinearMap.isPoissonAlgHom_iff _ _ _).mp φ.isPoissonAlgHom
  intro a b
  apply φ.toAlgEquiv.injective
  have h1 : φ.toAlgEquiv (φ.toAlgEquiv.symm.toAlgHom (freePoissonBracketN k n a b)) =
      freePoissonBracketN k n a b :=
    φ.toAlgEquiv.apply_symm_apply _
  have h2 : φ.toAlgEquiv (freePoissonBracketN k n (φ.toAlgEquiv.symm.toAlgHom a)
      (φ.toAlgEquiv.symm.toAlgHom b)) = freePoissonBracketN k n a b := by
    change φ.toAlgEquiv.toAlgHom _ = _
    rw [hφ]
    simp
  rw [h1, h2]

noncomputable instance : Group (PoissonAut k n) where
  one := ⟨AlgEquiv.refl, LinearMap.isPoissonAlgHom_id _⟩
  mul φ ψ := ⟨ψ.toAlgEquiv.trans φ.toAlgEquiv, φ.isPoissonAlgHom.comp ψ.isPoissonAlgHom⟩
  inv φ := ⟨φ.toAlgEquiv.symm, φ.isPoissonAlgHom_symm⟩
  mul_assoc _ _ _ := PoissonAut.ext_apply fun _ ↦ rfl
  one_mul _ := PoissonAut.ext_apply fun _ ↦ rfl
  mul_one _ := PoissonAut.ext_apply fun _ ↦ rfl
  inv_mul_cancel φ := PoissonAut.ext_apply fun a ↦ φ.toAlgEquiv.symm_apply_apply a

@[simp]
theorem PoissonAut.one_apply (a : FreePoissonN k n) :
    (1 : PoissonAut k n) a = a := by rfl

@[simp]
theorem PoissonAut.mul_apply (φ ψ : PoissonAut k n) (a : FreePoissonN k n) :
    (φ * ψ) a = φ (ψ a) := by rfl

@[simp]
theorem PoissonAut.inv_apply_self (φ : PoissonAut k n) (a : FreePoissonN k n) :
    φ⁻¹ (φ a) = a :=
  φ.toAlgEquiv.symm_apply_apply a

@[simp]
theorem PoissonAut.apply_inv_self (φ : PoissonAut k n) (a : FreePoissonN k n) :
    φ (φ⁻¹ a) = a :=
  φ.toAlgEquiv.apply_symm_apply a

/-- The monoid embedding `PoissonAut k n →* PoissonEnd k n`. -/
noncomputable def PoissonAut.toPoissonEnd : PoissonAut k n →* PoissonEnd k n where
  toFun := PoissonAut.toPoissonEndHom
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem PoissonAut.toPoissonEnd_apply (φ : PoissonAut k n) :
    PoissonAut.toPoissonEnd φ = φ.toPoissonEndHom := by rfl

/-- Construct a `PoissonAut k n` from two mutually inverse Poisson endomorphisms. -/
noncomputable def PoissonAut.ofInv (φ ψ : PoissonEnd k n) (h₁ : φ * ψ = 1) (h₂ : ψ * φ = 1) :
    PoissonAut k n where
  toAlgEquiv :=
    { φ.toAlgHom with
      invFun := ψ.toAlgHom
      left_inv := fun a ↦ PoissonEnd.congr_fun h₂ a
      right_inv := fun a ↦ PoissonEnd.congr_fun h₁ a }
  isPoissonAlgHom := φ.isPoissonAlgHom

@[simp]
theorem PoissonAut.ofInv_apply (φ ψ : PoissonEnd k n) (h₁ : φ * ψ = 1) (h₂ : ψ * φ = 1)
    (a : FreePoissonN k n) :
    PoissonAut.ofInv φ ψ h₁ h₂ a = φ a := by rfl

@[simp]
theorem PoissonAut.ofInv_inv_apply (φ ψ : PoissonEnd k n) (h₁ : φ * ψ = 1) (h₂ : ψ * φ = 1)
    (a : FreePoissonN k n) :
    (PoissonAut.ofInv φ ψ h₁ h₂)⁻¹ a = ψ a := by rfl

/-- The polynomial endomorphism `(p_0, ..., p_{n-1})` sending `x_i ↦ p i`. -/
noncomputable def PolyEnd.ofTuple (p : Fin n → PolyN k n) : PolyEnd k n :=
  MvPolynomial.aeval p

@[simp]
theorem PolyEnd.ofTuple_apply_var (p : Fin n → PolyN k n) (i : Fin n) :
    PolyEnd.ofTuple p (polyVar k i) = p i :=
  MvPolynomial.aeval_X p i

theorem PolyEnd.eq_ofTuple (φ : PolyEnd k n) :
    φ = PolyEnd.ofTuple (fun i ↦ φ (polyVar k i)) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [← polyVar_def]
  simp

/-- Construct a `PolyAut k n` from two mutually inverse polynomial endomorphisms. -/
noncomputable def PolyAut.ofInv (φ ψ : PolyEnd k n)
    (h₁ : φ.comp ψ = AlgHom.id k (PolyN k n))
    (h₂ : ψ.comp φ = AlgHom.id k (PolyN k n)) : PolyAut k n :=
  { φ with
    invFun := ψ
    left_inv := fun p ↦ AlgHom.congr_fun h₂ p
    right_inv := fun p ↦ AlgHom.congr_fun h₁ p }

@[simp]
theorem PolyAut.ofInv_apply (φ ψ : PolyEnd k n)
    (h₁ : φ.comp ψ = AlgHom.id k (PolyN k n))
    (h₂ : ψ.comp φ = AlgHom.id k (PolyN k n)) (p : PolyN k n) :
    PolyAut.ofInv φ ψ h₁ h₂ p = φ p := by rfl

@[simp]
theorem PolyAut.ofInv_symm_apply (φ ψ : PolyEnd k n)
    (h₁ : φ.comp ψ = AlgHom.id k (PolyN k n))
    (h₂ : ψ.comp φ = AlgHom.id k (PolyN k n)) (p : PolyN k n) :
    (PolyAut.ofInv φ ψ h₁ h₂).symm p = ψ p := by rfl

/-- The induced polynomial endomorphism `overline φ = (π_n(φ(x_0)), ..., π_n(φ(x_{n-1})))`. -/
noncomputable def inducedPolyEnd (φ : PoissonEnd k n) : PolyEnd k n :=
  PolyEnd.ofTuple (fun i ↦ abelianizeN k n (φ (freePoissonVar k i)))

@[simp]
theorem inducedPolyEnd_apply_var (φ : PoissonEnd k n) (i : Fin n) :
    inducedPolyEnd φ (polyVar k i) = abelianizeN k n (φ (freePoissonVar k i)) :=
  PolyEnd.ofTuple_apply_var _ i

theorem inducedPolyEnd_abelianizeN (φ : PoissonEnd k n) (a : FreePoissonN k n) :
    inducedPolyEnd φ (abelianizeN k n a) = abelianizeN k n (φ a) := by
  have h0 : LinearMap.IsPoissonAlgHom (0 : PolyN k n →ₗ[k] PolyN k n →ₗ[k] PolyN k n)
      0 (inducedPolyEnd φ) :=
    (LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun _ _ ↦ by simp
  have h1 : LinearMap.IsPoissonAlgHom (freePoissonBracketN k n) 0
      ((inducedPolyEnd φ).comp (abelianizeN k n)) :=
    h0.comp isPoissonAlgHom_abelianizeN
  have h2 : LinearMap.IsPoissonAlgHom (freePoissonBracketN k n) 0
      ((abelianizeN k n).comp φ.toAlgHom) :=
    (isPoissonAlgHom_abelianizeN (k := k) (n := n)).comp φ.isPoissonAlgHom
  have heq : (inducedPolyEnd φ).comp (abelianizeN k n) =
      (abelianizeN k n).comp φ.toAlgHom :=
    FreePoissonAlgebra.poissonAlgHom_ext LinearMap.isPoissonBracket_zero h1 h2
      fun i ↦ by simp [← freePoissonVar_def]
  exact AlgHom.congr_fun heq a

theorem inducedPolyEnd_one :
    inducedPolyEnd (1 : PoissonEnd k n) = AlgHom.id k (PolyN k n) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [← polyVar_def]

theorem inducedPolyEnd_mul (φ ψ : PoissonEnd k n) :
    inducedPolyEnd (φ * ψ) = (inducedPolyEnd φ).comp (inducedPolyEnd ψ) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [← polyVar_def, inducedPolyEnd_abelianizeN]

/-- The group homomorphism `PoissonAut k n →* PolyAut k n` sending `φ ↦ overline φ`. -/
noncomputable def inducedPolyAut : PoissonAut k n →* PolyAut k n where
  toFun φ := PolyAut.ofInv (inducedPolyEnd φ.toPoissonEndHom) (inducedPolyEnd φ⁻¹.toPoissonEndHom)
    (by
      rw [← inducedPolyEnd_mul, ← PoissonAut.toPoissonEnd_apply,
        ← PoissonAut.toPoissonEnd_apply, ← map_mul, mul_inv_cancel, map_one,
        inducedPolyEnd_one])
    (by
      rw [← inducedPolyEnd_mul, ← PoissonAut.toPoissonEnd_apply,
        ← PoissonAut.toPoissonEnd_apply, ← map_mul, inv_mul_cancel, map_one,
        inducedPolyEnd_one])
  map_one' := AlgEquiv.ext fun p ↦ AlgHom.congr_fun inducedPolyEnd_one p
  map_mul' φ ψ := AlgEquiv.ext fun p ↦ by
    change inducedPolyEnd (φ * ψ).toPoissonEndHom p =
      inducedPolyEnd φ.toPoissonEndHom (inducedPolyEnd ψ.toPoissonEndHom p)
    have hmul : (φ * ψ).toPoissonEndHom = φ.toPoissonEndHom * ψ.toPoissonEndHom := rfl
    rw [hmul, inducedPolyEnd_mul, AlgHom.comp_apply]

theorem inducedPolyAut_toAlgHom (φ : PoissonAut k n) :
    (inducedPolyAut φ : PolyN k n →ₐ[k] PolyN k n) = inducedPolyEnd φ.toPoissonEndHom := by
  ext p
  rfl

@[simp]
theorem inducedPolyAut_apply_var (φ : PoissonAut k n) (i : Fin n) :
    inducedPolyAut φ (polyVar k i) = abelianizeN k n (φ (freePoissonVar k i)) :=
  inducedPolyEnd_apply_var φ.toPoissonEndHom i

theorem inducedPolyAut_abelianizeN (φ : PoissonAut k n) (a : FreePoissonN k n) :
    inducedPolyAut φ (abelianizeN k n a) = abelianizeN k n (φ a) :=
  inducedPolyEnd_abelianizeN φ.toPoissonEndHom a

/-- Lift a polynomial endomorphism `φ = (g_0, ..., g_{n-1})` of `PolyN k n` to `FreePoissonN k n`
via `polySectionN k n`. -/
noncomputable def liftPolyEnd (φ : PolyEnd k n) : PoissonEnd k n :=
  PoissonEnd.ofTuple (fun i ↦ polySectionN k n (φ (polyVar k i)))

@[simp]
theorem liftPolyEnd_apply_var (φ : PolyEnd k n) (i : Fin n) :
    liftPolyEnd φ (freePoissonVar k i) = polySectionN k n (φ (polyVar k i)) :=
  PoissonEnd.ofTuple_apply_var _ i

theorem liftPolyEnd_polySectionN (φ : PolyEnd k n) (p : PolyN k n) :
    liftPolyEnd φ (polySectionN k n p) = polySectionN k n (φ p) := by
  have heq : (liftPolyEnd φ).toAlgHom.comp (polySectionN k n) =
      (polySectionN k n).comp φ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [← polyVar_def]
  exact AlgHom.congr_fun heq p

theorem liftPolyEnd_id :
    liftPolyEnd (AlgHom.id k (PolyN k n)) = 1 := by
  ext i
  simp

theorem liftPolyEnd_comp (φ ψ : PolyEnd k n) :
    liftPolyEnd (φ.comp ψ) = liftPolyEnd φ * liftPolyEnd ψ := by
  ext i
  simp [liftPolyEnd_polySectionN]

/-- The group homomorphism `PolyAut k n →* PoissonAut k n` lifting each polynomial automorphism
`φ = (g_0, ..., g_{n-1})` to `(g_0, ..., g_{n-1}) ∈ Aut(P_n)` via `polySectionN`. -/
noncomputable def liftPolyAut : PolyAut k n →* PoissonAut k n where
  toFun φ := PoissonAut.ofInv (liftPolyEnd φ.toAlgHom) (liftPolyEnd φ.symm.toAlgHom)
    (by
      rw [← liftPolyEnd_comp]
      have hid : φ.toAlgHom.comp φ.symm.toAlgHom = AlgHom.id k (PolyN k n) := by
        ext p
        simp
      rw [hid, liftPolyEnd_id])
    (by
      rw [← liftPolyEnd_comp]
      have hid : φ.symm.toAlgHom.comp φ.toAlgHom = AlgHom.id k (PolyN k n) := by
        ext p
        simp
      rw [hid, liftPolyEnd_id])
  map_one' := by
    ext i
    simp
  map_mul' φ ψ := by
    ext i
    change liftPolyEnd (φ * ψ).toAlgHom (freePoissonVar k i) =
      liftPolyEnd φ.toAlgHom (liftPolyEnd ψ.toAlgHom (freePoissonVar k i))
    have hcomp : (φ * ψ).toAlgHom = φ.toAlgHom.comp ψ.toAlgHom := by
      ext p
      rfl
    rw [hcomp, liftPolyEnd_comp, PoissonEnd.mul_apply]

@[simp]
theorem liftPolyAut_apply_var (φ : PolyAut k n) (i : Fin n) :
    liftPolyAut φ (freePoissonVar k i) = polySectionN k n (φ (polyVar k i)) :=
  liftPolyEnd_apply_var φ.toAlgHom i

theorem liftPolyAut_polySectionN (φ : PolyAut k n) (p : PolyN k n) :
    liftPolyAut φ (polySectionN k n p) = polySectionN k n (φ p) :=
  liftPolyEnd_polySectionN φ.toAlgHom p

@[simp]
theorem inducedPolyAut_liftPolyAut (φ : PolyAut k n) :
    inducedPolyAut (liftPolyAut φ) = φ := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  intro i
  change inducedPolyAut (liftPolyAut φ) (polyVar k i) = φ (polyVar k i)
  simp

end EndomorphismsAndAutomorphisms

section ElementaryAndTame

variable {k : Type*} [Field k] {n : ℕ}

variable (k) in
/-- The Poisson subalgebra of `FreePoissonN k n` generated by `X \ {x_i}`. -/
noncomputable def freePoissonSubalgebraWithout (i : Fin n) :
    Subalgebra k (FreePoissonN k n) :=
  AlgHom.range (FreePoissonAlgebra.map (R := k) (fun j : {j : Fin n // j ≠ i} ↦ j.1))

variable (k) in
/-- The polynomial subalgebra of `PolyN k n` generated by `X \ {x_i}`. -/
noncomputable def polySubalgebraWithout (i : Fin n) :
    Subalgebra k (PolyN k n) :=
  MvPolynomial.supported k {j : Fin n | j ≠ i}

theorem freePoissonVar_mem_freePoissonSubalgebraWithout {i j : Fin n} (hji : j ≠ i) :
    freePoissonVar k j ∈ freePoissonSubalgebraWithout k i :=
  ⟨FreePoissonAlgebra.of k ⟨j, hji⟩, FreePoissonAlgebra.map_of _ _⟩

theorem bracket_mem_freePoissonSubalgebraWithout {i : Fin n} {a b : FreePoissonN k n}
    (ha : a ∈ freePoissonSubalgebraWithout k i)
    (hb : b ∈ freePoissonSubalgebraWithout k i) :
    freePoissonBracketN k n a b ∈ freePoissonSubalgebraWithout k i := by
  rcases ha with ⟨a', rfl⟩
  rcases hb with ⟨b', rfl⟩
  refine ⟨FreePoissonAlgebra.bracket k {j : Fin n // j ≠ i} a' b', ?_⟩
  have hmap := (LinearMap.isPoissonAlgHom_iff _ _ _).mp
    (FreePoissonAlgebra.isPoissonAlgHom_map (R := k) (fun j : {j : Fin n // j ≠ i} ↦ j.1))
  exact hmap a' b'

theorem PoissonEnd.apply_eq_self_of_mem_without {i : Fin n} (φ : PoissonEnd k n)
    (hfix : ∀ j : Fin n, j ≠ i → φ (freePoissonVar k j) = freePoissonVar k j)
    {g : FreePoissonN k n} (hg : g ∈ freePoissonSubalgebraWithout k i) :
    φ g = g := by
  rcases hg with ⟨g', rfl⟩
  let incl := FreePoissonAlgebra.map (R := k) (fun j : {j : Fin n // j ≠ i} ↦ j.1)
  have heq : φ.toAlgHom.comp incl = incl :=
    FreePoissonAlgebra.poissonAlgHom_ext isPoissonBracket_freePoissonBracketN
      (φ.isPoissonAlgHom.comp (FreePoissonAlgebra.isPoissonAlgHom_map _))
      (FreePoissonAlgebra.isPoissonAlgHom_map _)
      fun j ↦ by simp [incl, ← freePoissonVar_def, hfix j.1 j.2]
  exact AlgHom.congr_fun heq g'

theorem PoissonAut.apply_eq_self_of_mem_without {i : Fin n} (φ : PoissonAut k n)
    (hfix : ∀ j : Fin n, j ≠ i → φ (freePoissonVar k j) = freePoissonVar k j)
    {g : FreePoissonN k n} (hg : g ∈ freePoissonSubalgebraWithout k i) :
    φ g = g :=
  φ.toPoissonEndHom.apply_eq_self_of_mem_without hfix hg

theorem polyVar_mem_polySubalgebraWithout {i j : Fin n} (hji : j ≠ i) :
    polyVar k j ∈ polySubalgebraWithout k i :=
  MvPolynomial.X_mem_supported.mpr hji

theorem abelianizeN_mem_polySubalgebraWithout {i : Fin n} {f : FreePoissonN k n}
    (hf : f ∈ freePoissonSubalgebraWithout k i) :
    abelianizeN k n f ∈ polySubalgebraWithout k i := by
  rcases hf with ⟨g, rfl⟩
  let incl := FreePoissonAlgebra.map (R := k) (fun j : {j : Fin n // j ≠ i} ↦ j.1)
  have h1 : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k {j : Fin n // j ≠ i}) 0
      ((abelianizeN k n).comp incl) :=
    (isPoissonAlgHom_abelianizeN (k := k) (n := n)).comp
      (FreePoissonAlgebra.isPoissonAlgHom_map _)
  have h0 : LinearMap.IsPoissonAlgHom
      (0 : MvPolynomial {j : Fin n // j ≠ i} k →ₗ[k]
        MvPolynomial {j : Fin n // j ≠ i} k →ₗ[k]
        MvPolynomial {j : Fin n // j ≠ i} k)
      0 (MvPolynomial.rename (fun j : {j : Fin n // j ≠ i} ↦ j.1)) :=
    (LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun _ _ ↦ by simp
  have h2 : LinearMap.IsPoissonAlgHom
      (FreePoissonAlgebra.bracket k {j : Fin n // j ≠ i}) 0
      ((MvPolynomial.rename (fun j : {j : Fin n // j ≠ i} ↦ j.1)).comp
        FreePoissonAlgebra.abelianize) :=
    h0.comp FreePoissonAlgebra.isPoissonAlgHom_abelianize
  have heq : (abelianizeN k n).comp incl =
      (MvPolynomial.rename (fun j : {j : Fin n // j ≠ i} ↦ j.1)).comp
        FreePoissonAlgebra.abelianize :=
    FreePoissonAlgebra.poissonAlgHom_ext LinearMap.isPoissonBracket_zero h1 h2 fun j ↦ by
      simp [incl, ← freePoissonVar_def, polyVar_def]
  rw [polySubalgebraWithout, MvPolynomial.supported_eq_range_rename]
  exact ⟨FreePoissonAlgebra.abelianize g, (AlgHom.congr_fun heq g).symm⟩

theorem polySectionN_mem_freePoissonSubalgebraWithout {i : Fin n} {p : PolyN k n}
    (hp : p ∈ polySubalgebraWithout k i) :
    polySectionN k n p ∈ freePoissonSubalgebraWithout k i := by
  rw [polySubalgebraWithout, MvPolynomial.supported_eq_range_rename] at hp
  rcases hp with ⟨q, rfl⟩
  let incl := FreePoissonAlgebra.map (R := k) (fun j : {j : Fin n // j ≠ i} ↦ j.1)
  have heq : (polySectionN k n).comp (MvPolynomial.rename (fun j : {j : Fin n // j ≠ i} ↦ j.1)) =
      incl.comp FreePoissonAlgebra.polySection := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [incl, ← polyVar_def, freePoissonVar_def]
  exact ⟨FreePoissonAlgebra.polySection q, (AlgHom.congr_fun heq q).symm⟩

/-- The elementary Poisson endomorphism sending `x_i ↦ α • x_i + f` and fixing `x_j` (`j ≠ i`). -/
noncomputable def elemPoissonEnd (i : Fin n) (α : kˣ) (f : FreePoissonN k n) :
    PoissonEnd k n :=
  PoissonEnd.ofTuple fun j ↦
    if j = i then (α : k) • freePoissonVar k i + f else freePoissonVar k j

@[simp]
theorem elemPoissonEnd_apply_self (i : Fin n) (α : kˣ) (f : FreePoissonN k n) :
    elemPoissonEnd i α f (freePoissonVar k i) = (α : k) • freePoissonVar k i + f := by
  simp [elemPoissonEnd]

@[simp]
theorem elemPoissonEnd_apply_ne (i : Fin n) (α : kˣ) (f : FreePoissonN k n)
    {j : Fin n} (hji : j ≠ i) :
    elemPoissonEnd i α f (freePoissonVar k j) = freePoissonVar k j := by
  simp [elemPoissonEnd, hji]

theorem elemPoissonEnd_one_zero (i : Fin n) :
    elemPoissonEnd i (1 : kˣ) 0 = 1 := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

theorem elemPoissonEnd_mul_same (i : Fin n) (α β : kˣ) {f g : FreePoissonN k n}
    (hg : g ∈ freePoissonSubalgebraWithout k i) :
    elemPoissonEnd i α f * elemPoissonEnd i β g =
      elemPoissonEnd i (α * β) ((β : k) • f + g) := by
  have hgfix : elemPoissonEnd i α f g = g :=
    (elemPoissonEnd i α f).apply_eq_self_of_mem_without
      (fun j hji ↦ elemPoissonEnd_apply_ne i α f hji) hg
  ext j
  by_cases hji : j = i
  · subst hji
    simp only [PoissonEnd.mul_apply, elemPoissonEnd_apply_self, map_add, map_smul, hgfix,
      Units.val_mul]
    rw [smul_add, smul_smul, mul_comm (β : k) (α : k), add_assoc]
  · simp [hji]

/-- The elementary Poisson automorphism `σ(i, α, f)` of `FreePoissonN k n` sending
`x_i ↦ α • x_i + f` (`α ∈ kˣ`, `f ∈ P_n \ {x_i}`) and fixing `x_j` for `j ≠ i`. -/
noncomputable def elemPoissonAut (i : Fin n) (α : kˣ) (f : FreePoissonN k n)
    (hf : f ∈ freePoissonSubalgebraWithout k i) : PoissonAut k n :=
  PoissonAut.ofInv (elemPoissonEnd i α f)
    (elemPoissonEnd i α⁻¹ (-((α⁻¹ : k) • f)))
    (by
      rw [elemPoissonEnd_mul_same i α α⁻¹ (neg_mem (Subalgebra.smul_mem _ hf _)),
        mul_inv_cancel, Units.val_inv_eq_inv_val, add_neg_cancel, elemPoissonEnd_one_zero])
    (by
      rw [elemPoissonEnd_mul_same i α⁻¹ α hf, inv_mul_cancel,
        smul_neg, smul_smul, mul_inv_cancel₀ α.ne_zero, one_smul, neg_add_cancel,
        elemPoissonEnd_one_zero])

@[simp]
theorem elemPoissonAut_apply_self (i : Fin n) (α : kˣ) (f : FreePoissonN k n)
    (hf : f ∈ freePoissonSubalgebraWithout k i) :
    elemPoissonAut i α f hf (freePoissonVar k i) = (α : k) • freePoissonVar k i + f :=
  elemPoissonEnd_apply_self i α f

@[simp]
theorem elemPoissonAut_apply_ne (i : Fin n) (α : kˣ) (f : FreePoissonN k n)
    (hf : f ∈ freePoissonSubalgebraWithout k i) {j : Fin n} (hji : j ≠ i) :
    elemPoissonAut i α f hf (freePoissonVar k j) = freePoissonVar k j :=
  elemPoissonEnd_apply_ne i α f hji

theorem elemPoissonAut_inv_apply_ne (i : Fin n) (α : kˣ) (f : FreePoissonN k n)
    (hf : f ∈ freePoissonSubalgebraWithout k i) {j : Fin n} (hji : j ≠ i) :
    (elemPoissonAut i α f hf)⁻¹ (freePoissonVar k j) = freePoissonVar k j :=
  calc (elemPoissonAut i α f hf)⁻¹ (freePoissonVar k j)
      = (elemPoissonAut i α f hf)⁻¹ (elemPoissonAut i α f hf (freePoissonVar k j)) := by
          rw [elemPoissonAut_apply_ne i α f hf hji]
    _ = freePoissonVar k j := PoissonAut.inv_apply_self _ _

theorem elemPoissonAut_apply_of_mem_without (i : Fin n) (α : kˣ) (f : FreePoissonN k n)
    (hf : f ∈ freePoissonSubalgebraWithout k i) {g : FreePoissonN k n}
    (hg : g ∈ freePoissonSubalgebraWithout k i) :
    elemPoissonAut i α f hf g = g :=
  (elemPoissonAut i α f hf).apply_eq_self_of_mem_without
    (fun _ hji ↦ elemPoissonAut_apply_ne i α f hf hji) hg

/-- Relation `(2.1)` (`\eqref{relation1}`): composition of elementary automorphisms in the same
coordinate. -/
theorem elemPoissonAut_mul_same (i : Fin n) (α β : kˣ) {f g : FreePoissonN k n}
    (hf : f ∈ freePoissonSubalgebraWithout k i) (hg : g ∈ freePoissonSubalgebraWithout k i) :
    elemPoissonAut i α f hf * elemPoissonAut i β g hg =
      elemPoissonAut i (α * β) ((β : k) • f + g) (add_mem (Subalgebra.smul_mem _ hf _) hg) :=
  PoissonAut.toPoissonEndHom_injective (elemPoissonEnd_mul_same i α β hg)

theorem elemPoissonAut_inv (i : Fin n) (α : kˣ) {f : FreePoissonN k n}
    (hf : f ∈ freePoissonSubalgebraWithout k i) :
    (elemPoissonAut i α f hf)⁻¹ =
      elemPoissonAut i α⁻¹ (-((α⁻¹ : k) • f)) (neg_mem (Subalgebra.smul_mem _ hf _)) := by
  rw [inv_eq_iff_mul_eq_one, elemPoissonAut_mul_same]
  ext j
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

/-- The elementary polynomial endomorphism sending `x_i ↦ α • x_i + p` and fixing `x_j`
(`j ≠ i`). -/
noncomputable def elemPolyEnd (i : Fin n) (α : kˣ) (p : PolyN k n) : PolyEnd k n :=
  PolyEnd.ofTuple fun j ↦
    if j = i then (α : k) • polyVar k i + p else polyVar k j

@[simp]
theorem elemPolyEnd_apply_self (i : Fin n) (α : kˣ) (p : PolyN k n) :
    elemPolyEnd i α p (polyVar k i) = (α : k) • polyVar k i + p := by
  simp [elemPolyEnd]

@[simp]
theorem elemPolyEnd_apply_ne (i : Fin n) (α : kˣ) (p : PolyN k n)
    {j : Fin n} (hji : j ≠ i) :
    elemPolyEnd i α p (polyVar k j) = polyVar k j := by
  simp [elemPolyEnd, hji]

theorem elemPolyEnd_one_zero (i : Fin n) :
    elemPolyEnd i (1 : kˣ) 0 = AlgHom.id k (PolyN k n) := by
  apply MvPolynomial.algHom_ext
  intro j
  rw [← polyVar_def]
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

private lemma elemPolyEnd_apply_eq_self_of_mem_without {i : Fin n} (α : kˣ) (p q : PolyN k n)
    (hq : q ∈ polySubalgebraWithout k i) :
    elemPolyEnd i α p q = q := by
  rw [polySubalgebraWithout, MvPolynomial.supported_eq_range_rename] at hq
  rcases hq with ⟨q₀, rfl⟩
  have heq : (elemPolyEnd i α p).comp (MvPolynomial.rename (fun j : {j : Fin n // j ≠ i} ↦ j.1)) =
      MvPolynomial.rename (fun j : {j : Fin n // j ≠ i} ↦ j.1) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [← polyVar_def, elemPolyEnd_apply_ne i α p j.2]
  exact AlgHom.congr_fun heq q₀

theorem elemPolyEnd_comp_same (i : Fin n) (α β : kˣ) {p q : PolyN k n}
    (hq : q ∈ polySubalgebraWithout k i) :
    (elemPolyEnd i α p).comp (elemPolyEnd i β q) =
      elemPolyEnd i (α * β) ((β : k) • p + q) := by
  have hqfix := elemPolyEnd_apply_eq_self_of_mem_without α p q hq
  apply MvPolynomial.algHom_ext
  intro j
  rw [← polyVar_def]
  by_cases hji : j = i
  · subst hji
    rw [AlgHom.comp_apply, elemPolyEnd_apply_self, map_add, map_smul, elemPolyEnd_apply_self,
      hqfix, elemPolyEnd_apply_self, Units.val_mul, smul_add, smul_smul,
      mul_comm (β : k) (α : k), add_assoc]
  · simp [hji]

/-- The elementary polynomial automorphism `σ(i, α, p)` of `PolyN k n`. -/
noncomputable def elemPolyAut (i : Fin n) (α : kˣ) (p : PolyN k n)
    (hp : p ∈ polySubalgebraWithout k i) : PolyAut k n :=
  PolyAut.ofInv (elemPolyEnd i α p)
    (elemPolyEnd i α⁻¹ (-((α⁻¹ : k) • p)))
    (by
      rw [elemPolyEnd_comp_same i α α⁻¹ (neg_mem (Subalgebra.smul_mem _ hp _)),
        mul_inv_cancel, Units.val_inv_eq_inv_val, add_neg_cancel, elemPolyEnd_one_zero])
    (by
      rw [elemPolyEnd_comp_same i α⁻¹ α hp, inv_mul_cancel,
        smul_neg, smul_smul, mul_inv_cancel₀ α.ne_zero, one_smul, neg_add_cancel,
        elemPolyEnd_one_zero])

@[simp]
theorem elemPolyAut_apply_self (i : Fin n) (α : kˣ) (p : PolyN k n)
    (hp : p ∈ polySubalgebraWithout k i) :
    elemPolyAut i α p hp (polyVar k i) = (α : k) • polyVar k i + p :=
  elemPolyEnd_apply_self i α p

@[simp]
theorem elemPolyAut_apply_ne (i : Fin n) (α : kˣ) (p : PolyN k n)
    (hp : p ∈ polySubalgebraWithout k i) {j : Fin n} (hji : j ≠ i) :
    elemPolyAut i α p hp (polyVar k j) = polyVar k j :=
  elemPolyEnd_apply_ne i α p hji

variable (k n) in
/-- The tame automorphism subgroup `TA(P_n) ≤ Aut(P_n)` generated by all elementary Poisson
automorphisms. -/
noncomputable def tamePoissonSubgroup : Subgroup (PoissonAut k n) :=
  Subgroup.closure { φ : PoissonAut k n |
    ∃ (i : Fin n) (α : kˣ) (f : FreePoissonN k n) (hf : f ∈ freePoissonSubalgebraWithout k i),
      φ = elemPoissonAut i α f hf }

theorem elemPoissonAut_mem_tamePoissonSubgroup (i : Fin n) (α : kˣ) (f : FreePoissonN k n)
    (hf : f ∈ freePoissonSubalgebraWithout k i) :
    elemPoissonAut i α f hf ∈ tamePoissonSubgroup k n :=
  Subgroup.subset_closure ⟨i, α, f, hf, rfl⟩

/-- A Poisson automorphism `φ : PoissonAut k n` is wild if `φ ∉ tamePoissonSubgroup k n`. -/
def IsWildPoissonAut (φ : PoissonAut k n) : Prop :=
  φ ∉ tamePoissonSubgroup k n

theorem isWildPoissonAut_iff (φ : PoissonAut k n) :
    IsWildPoissonAut φ ↔ φ ∉ tamePoissonSubgroup k n := Iff.rfl

variable (k n) in
/-- The tame automorphism subgroup `TA(C_n) ≤ Aut(C_n)` generated by all elementary polynomial
automorphisms. -/
noncomputable def tamePolySubgroup : Subgroup (PolyAut k n) :=
  Subgroup.closure { φ : PolyAut k n |
    ∃ (i : Fin n) (α : kˣ) (p : PolyN k n) (hp : p ∈ polySubalgebraWithout k i),
      φ = elemPolyAut i α p hp }

theorem elemPolyAut_mem_tamePolySubgroup (i : Fin n) (α : kˣ) (p : PolyN k n)
    (hp : p ∈ polySubalgebraWithout k i) :
    elemPolyAut i α p hp ∈ tamePolySubgroup k n :=
  Subgroup.subset_closure ⟨i, α, p, hp, rfl⟩

theorem inducedPolyAut_elemPoissonAut (i : Fin n) (α : kˣ) (f : FreePoissonN k n)
    (hf : f ∈ freePoissonSubalgebraWithout k i) :
    inducedPolyAut (elemPoissonAut i α f hf) =
      elemPolyAut i α (abelianizeN k n f) (abelianizeN_mem_polySubalgebraWithout hf) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  intro j
  change inducedPolyAut (elemPoissonAut i α f hf) (polyVar k j) =
    elemPolyAut i α (abelianizeN k n f) (abelianizeN_mem_polySubalgebraWithout hf) (polyVar k j)
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

theorem inducedPolyAut_mem_tamePolySubgroup {φ : PoissonAut k n}
    (hφ : φ ∈ tamePoissonSubgroup k n) :
    inducedPolyAut φ ∈ tamePolySubgroup k n := by
  induction hφ using Subgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨i, α, f, hf, rfl⟩
    rw [inducedPolyAut_elemPoissonAut]
    exact elemPolyAut_mem_tamePolySubgroup i α _ _
  | one =>
    rw [map_one]
    exact (tamePolySubgroup k n).one_mem
  | mul _ _ _ _ ih₁ ih₂ =>
    rw [map_mul]
    exact (tamePolySubgroup k n).mul_mem ih₁ ih₂
  | inv _ _ ih =>
    rw [map_inv]
    exact (tamePolySubgroup k n).inv_mem ih

/-- Equation `(2.1)` (`\eqref{AutInKer}`): any elementary automorphism `σ(i, 1, f)` with
`f ∈ Ker(π_n)` induces the identity on `PolyN k n`. -/
theorem inducedPolyAut_elemPoissonAut_eq_one_of_mem_ker (i : Fin n) {f : FreePoissonN k n}
    (hf : f ∈ freePoissonSubalgebraWithout k i) (hker : f ∈ RingHom.ker (abelianizeN k n)) :
    inducedPolyAut (elemPoissonAut i 1 f hf) = 1 := by
  have h0 : abelianizeN k n f = 0 := RingHom.mem_ker.mp hker
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  intro j
  change inducedPolyAut (elemPoissonAut i 1 f hf) (polyVar k j) = polyVar k j
  by_cases hji : j = i
  · subst hji
    simp [h0]
  · simp [hji]

theorem liftPolyAut_elemPolyAut (i : Fin n) (α : kˣ) (p : PolyN k n)
    (hp : p ∈ polySubalgebraWithout k i) :
    liftPolyAut (elemPolyAut i α p hp) =
      elemPoissonAut i α (polySectionN k n p)
        (polySectionN_mem_freePoissonSubalgebraWithout hp) := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

theorem liftPolyAut_mem_tamePoissonSubgroup {φ : PolyAut k n}
    (hφ : φ ∈ tamePolySubgroup k n) :
    liftPolyAut φ ∈ tamePoissonSubgroup k n := by
  induction hφ using Subgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨i, α, p, hp, rfl⟩
    rw [liftPolyAut_elemPolyAut]
    exact elemPoissonAut_mem_tamePoissonSubgroup i α _ _
  | one =>
    rw [map_one]
    exact (tamePoissonSubgroup k n).one_mem
  | mul _ _ _ _ ih₁ ih₂ =>
    rw [map_mul]
    exact (tamePoissonSubgroup k n).mul_mem ih₁ ih₂
  | inv _ _ ih =>
    rw [map_inv]
    exact (tamePoissonSubgroup k n).inv_mem ih

end ElementaryAndTame

section SwapsAndRelations

variable {k : Type*} [Field k] {n : ℕ}

private noncomputable def swapPoissonEnd (p q : Fin n) : PoissonEnd k n where
  toAlgHom := FreePoissonAlgebra.map (R := k) (Equiv.swap p q)
  isPoissonAlgHom := FreePoissonAlgebra.isPoissonAlgHom_map (R := k) (Equiv.swap p q)

private lemma swapPoissonEnd_mul_self (p q : Fin n) :
    swapPoissonEnd (k := k) p q * swapPoissonEnd (k := k) p q = 1 := by
  ext i
  change FreePoissonAlgebra.map (R := k) (Equiv.swap p q)
    (FreePoissonAlgebra.map (R := k) (Equiv.swap p q) (FreePoissonAlgebra.of k i)) =
    FreePoissonAlgebra.of k i
  simp

/-- The transposition automorphism `σ_{pq}` interchanging `x_p` and `x_q` and fixing all other
generators `x_r` (`r ≠ p, q`). -/
noncomputable def swapPoissonAut (p q : Fin n) (_hpq : p ≠ q) : PoissonAut k n :=
  PoissonAut.ofInv (swapPoissonEnd p q) (swapPoissonEnd p q)
    (swapPoissonEnd_mul_self p q) (swapPoissonEnd_mul_self p q)

@[simp]
theorem swapPoissonAut_apply_var (p q : Fin n) (hpq : p ≠ q) (r : Fin n) :
    swapPoissonAut (k := k) p q hpq (freePoissonVar k r) = freePoissonVar k (Equiv.swap p q r) :=
  FreePoissonAlgebra.map_of (Equiv.swap p q) r

theorem swapPoissonAut_apply_left (p q : Fin n) (hpq : p ≠ q) :
    swapPoissonAut (k := k) p q hpq (freePoissonVar k p) = freePoissonVar k q := by
  simp

theorem swapPoissonAut_apply_right (p q : Fin n) (hpq : p ≠ q) :
    swapPoissonAut (k := k) p q hpq (freePoissonVar k q) = freePoissonVar k p := by
  simp

theorem swapPoissonAut_apply_of_ne (p q : Fin n) (hpq : p ≠ q) {r : Fin n}
    (hrp : r ≠ p) (hrq : r ≠ q) :
    swapPoissonAut (k := k) p q hpq (freePoissonVar k r) = freePoissonVar k r := by
  simp [Equiv.swap_apply_of_ne_of_ne hrp hrq]

@[simp]
theorem swapPoissonAut_mul_self (p q : Fin n) (hpq : p ≠ q) :
    swapPoissonAut (k := k) p q hpq * swapPoissonAut (k := k) p q hpq = 1 :=
  PoissonAut.ext fun r ↦ by simp

@[simp]
theorem swapPoissonAut_inv (p q : Fin n) (hpq : p ≠ q) :
    (swapPoissonAut (k := k) p q hpq)⁻¹ = swapPoissonAut (k := k) p q hpq := by
  rw [inv_eq_iff_mul_eq_one, swapPoissonAut_mul_self]

/-- Decomposition `σ_{pq} = σ(q, -1, x_p) σ(p, 1, -x_q) σ(q, 1, x_p)` (`line 220`). -/
theorem swapPoissonAut_eq_elem_mul (p q : Fin n) (hpq : p ≠ q) :
    swapPoissonAut (k := k) p q hpq =
      elemPoissonAut q (-1 : kˣ) (freePoissonVar k p)
          (freePoissonVar_mem_freePoissonSubalgebraWithout hpq) *
        elemPoissonAut p (1 : kˣ) (-freePoissonVar k q)
          (neg_mem (freePoissonVar_mem_freePoissonSubalgebraWithout hpq.symm)) *
        elemPoissonAut q (1 : kˣ) (freePoissonVar k p)
          (freePoissonVar_mem_freePoissonSubalgebraWithout hpq) := by
  ext r
  by_cases hrp : r = p
  · subst hrp
    simp [hpq]
  · by_cases hrq : r = q
    · subst hrq
      simp [hpq, hpq.symm]
    · simp [hrp, hrq, Equiv.swap_apply_of_ne_of_ne hrp hrq]

theorem swapPoissonAut_mem_tamePoissonSubgroup (p q : Fin n) (hpq : p ≠ q) :
    swapPoissonAut (k := k) p q hpq ∈ tamePoissonSubgroup k n := by
  rw [swapPoissonAut_eq_elem_mul]
  exact (tamePoissonSubgroup k n).mul_mem
    ((tamePoissonSubgroup k n).mul_mem
      (elemPoissonAut_mem_tamePoissonSubgroup _ _ _ _)
      (elemPoissonAut_mem_tamePoissonSubgroup _ _ _ _))
    (elemPoissonAut_mem_tamePoissonSubgroup _ _ _ _)

private theorem elemPoissonAut_mem_without_of_ne {i j : Fin n} (hij : i ≠ j) (α : kˣ)
    {f g : FreePoissonN k n} (hfᵢ : f ∈ freePoissonSubalgebraWithout k i)
    (hfⱼ : f ∈ freePoissonSubalgebraWithout k j) (hg : g ∈ freePoissonSubalgebraWithout k j) :
    elemPoissonAut i α f hfᵢ g ∈ freePoissonSubalgebraWithout k j := by
  rcases hg with ⟨g', rfl⟩
  let incl := FreePoissonAlgebra.map (R := k) (fun s : {s : Fin n // s ≠ j} ↦ s.1)
  change elemPoissonAut i α f hfᵢ (incl g') ∈ freePoissonSubalgebraWithout k j
  have hgen : ∀ r : {r : Fin n // r ≠ j},
      elemPoissonAut i α f hfᵢ (incl (FreePoissonAlgebra.of k r)) ∈
        freePoissonSubalgebraWithout k j := by
    rintro ⟨r, hrj⟩
    dsimp only [incl]
    rw [FreePoissonAlgebra.map_of, ← freePoissonVar_def]
    by_cases hri : r = i
    · subst hri
      rw [elemPoissonAut_apply_self]
      exact add_mem
        (Subalgebra.smul_mem _ (freePoissonVar_mem_freePoissonSubalgebraWithout hij) _) hfⱼ
    · rw [elemPoissonAut_apply_ne i α f hfᵢ hri]
      exact freePoissonVar_mem_freePoissonSubalgebraWithout hrj
  induction g' using FreePoissonAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes, AlgEquiv.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | of r => exact hgen r
  | add a b iha ihb =>
    rw [map_add, map_add]
    exact add_mem iha ihb
  | mul a b iha ihb =>
    rw [map_mul, map_mul]
    exact mul_mem iha ihb
  | bracket a b iha ihb =>
    have hmap := (LinearMap.isPoissonAlgHom_iff _ _ _).mp
      (FreePoissonAlgebra.isPoissonAlgHom_map (R := k) (fun r : {r : Fin n // r ≠ j} ↦ r.1))
    have haut := (LinearMap.isPoissonAlgHom_iff _ _ _).mp
      (elemPoissonAut i α f hfᵢ).isPoissonAlgHom
    have h1 : incl (FreePoissonAlgebra.bracket k {r : Fin n // r ≠ j} a b) =
        freePoissonBracketN k n (incl a) (incl b) := hmap a b
    rw [h1]
    exact (haut (incl a) (incl b)).symm ▸ bracket_mem_freePoissonSubalgebraWithout iha ihb

/-- Relation `(2.3)` (`\eqref{relation2}`): conjugation of `σ(j, β, g)` by `σ(i, α, f)` when
`i ≠ j` and `f` involves neither `x_i` nor `x_j`. -/
theorem elemPoissonAut_conj_ne {i j : Fin n} (hij : i ≠ j) (α β : kˣ)
    {f g : FreePoissonN k n}
    (hfᵢ : f ∈ freePoissonSubalgebraWithout k i)
    (hfⱼ : f ∈ freePoissonSubalgebraWithout k j)
    (hg : g ∈ freePoissonSubalgebraWithout k j) :
    (elemPoissonAut i α f hfᵢ)⁻¹ * elemPoissonAut j β g hg * elemPoissonAut i α f hfᵢ =
      elemPoissonAut j β ((elemPoissonAut i α f hfᵢ)⁻¹ g)
        (by
          rw [elemPoissonAut_inv]
          exact elemPoissonAut_mem_without_of_ne hij α⁻¹
            (neg_mem (Subalgebra.smul_mem _ hfᵢ _))
            (neg_mem (Subalgebra.smul_mem _ hfⱼ _)) hg) := by
  have hfix_j : elemPoissonAut j β g hg (freePoissonVar k i) = freePoissonVar k i :=
    elemPoissonAut_apply_ne j β g hg hij
  have hfix_jf : elemPoissonAut j β g hg f = f :=
    elemPoissonAut_apply_of_mem_without j β g hg hfⱼ
  ext r
  by_cases hrj : r = j
  · subst hrj
    rw [PoissonAut.mul_apply, PoissonAut.mul_apply,
      elemPoissonAut_apply_ne i α f hfᵢ hij.symm,
      elemPoissonAut_apply_self, map_add, map_smul,
      elemPoissonAut_inv_apply_ne i α f hfᵢ hij.symm,
      elemPoissonAut_apply_self]
  · by_cases hri : r = i
    · subst hri
      rw [PoissonAut.mul_apply, PoissonAut.mul_apply,
        elemPoissonAut_apply_self, map_add, map_smul, hfix_j, hfix_jf,
        ← elemPoissonAut_apply_self r α f hfᵢ, PoissonAut.inv_apply_self,
        elemPoissonAut_apply_ne j β _ _ hij]
    · rw [PoissonAut.mul_apply, PoissonAut.mul_apply,
        elemPoissonAut_apply_ne i α f hfᵢ hri,
        elemPoissonAut_apply_ne j β g hg hrj,
        elemPoissonAut_inv_apply_ne i α f hfᵢ hri,
        elemPoissonAut_apply_ne j β _ _ hrj]

theorem swapPoissonAut_mem_without {p q i : Fin n} (hpq : p ≠ q)
    {f : FreePoissonN k n} (hf : f ∈ freePoissonSubalgebraWithout k i) :
    swapPoissonAut (k := k) p q hpq f ∈ freePoissonSubalgebraWithout k (Equiv.swap p q i) := by
  rcases hf with ⟨f', rfl⟩
  let incl₁ := FreePoissonAlgebra.map (R := k) (fun r : {r : Fin n // r ≠ i} ↦ r.1)
  let incl₂ := FreePoissonAlgebra.map (R := k)
    (fun r : {r : Fin n // r ≠ Equiv.swap p q i} ↦ r.1)
  let σ_sub : {r : Fin n // r ≠ i} → {r : Fin n // r ≠ Equiv.swap p q i} :=
    fun r ↦ ⟨Equiv.swap p q r.1, (Equiv.swap p q).injective.ne r.2⟩
  have heq : (swapPoissonAut (k := k) p q hpq).toPoissonEndHom.toAlgHom.comp incl₁ =
      incl₂.comp (FreePoissonAlgebra.map (R := k) σ_sub) := by
    apply FreePoissonAlgebra.poissonAlgHom_ext isPoissonBracket_freePoissonBracketN
      ((swapPoissonAut p q hpq).isPoissonAlgHom.comp (FreePoissonAlgebra.isPoissonAlgHom_map _))
      ((FreePoissonAlgebra.isPoissonAlgHom_map _).comp (FreePoissonAlgebra.isPoissonAlgHom_map _))
    intro r
    simp [σ_sub, ← freePoissonVar_def]
  have h := AlgHom.congr_fun heq f'
  exact ⟨FreePoissonAlgebra.map (R := k) σ_sub f', h.symm⟩

/-- Relation `(2.4)` (`\eqref{relation3}`): conjugation of `σ(i, α, f)` by the transposition
`σ_{pq}` yields `σ(j, α, σ_{pq}(f))` where `x_j = σ_{pq}(x_i)`. -/
theorem swapPoissonAut_conj_elemPoissonAut (p q i : Fin n) (hpq : p ≠ q) (α : kˣ)
    {f : FreePoissonN k n} (hf : f ∈ freePoissonSubalgebraWithout k i) :
    swapPoissonAut (k := k) p q hpq * elemPoissonAut i α f hf * swapPoissonAut (k := k) p q hpq =
      elemPoissonAut (Equiv.swap p q i) α (swapPoissonAut (k := k) p q hpq f)
        (swapPoissonAut_mem_without hpq hf) := by
  ext r
  by_cases hri : Equiv.swap p q r = i
  · have hr_eq : r = Equiv.swap p q i := (Equiv.swap_apply_eq_iff).mp hri
    subst hr_eq
    simp
  · simp [hri, (Equiv.swap_apply_eq_iff).not.mp hri]

/-- Relation `(2.5)` (`\eqref{sigma1j}`): expression of `σ_{0j}` (`j ≠ 0`) as a product of four
elementary automorphisms in coordinates `0` and `j`. -/
theorem swapPoissonAut_zero_eq [NeZero n] {j : Fin n} (hj0 : j ≠ 0) :
    swapPoissonAut (k := k) 0 j hj0.symm =
      elemPoissonAut 0 (-1 : kˣ) 0 (zero_mem _) *
        elemPoissonAut 0 (1 : kˣ) (freePoissonVar k j)
          (freePoissonVar_mem_freePoissonSubalgebraWithout hj0) *
        elemPoissonAut j (1 : kˣ) (-freePoissonVar k 0)
          (neg_mem (freePoissonVar_mem_freePoissonSubalgebraWithout hj0.symm)) *
        elemPoissonAut 0 (1 : kˣ) (freePoissonVar k j)
          (freePoissonVar_mem_freePoissonSubalgebraWithout hj0) := by
  ext r
  by_cases hr0 : r = 0
  · subst hr0
    simp only [swapPoissonAut_apply_left, PoissonAut.mul_apply, elemPoissonAut_apply_self,
      Units.val_one, one_smul, map_add, map_neg,
      elemPoissonAut_apply_ne j (1 : kˣ) (-freePoissonVar k 0) _ hj0.symm,
      elemPoissonAut_apply_ne 0 (1 : kˣ) (freePoissonVar k j) _ hj0,
      elemPoissonAut_apply_ne 0 (-1 : kˣ) 0 _ hj0,
      Units.val_neg, neg_smul, add_zero]
    abel
  · by_cases hrj : r = j
    · subst hrj
      simp only [swapPoissonAut_apply_right, PoissonAut.mul_apply,
        elemPoissonAut_apply_ne 0 (1 : kˣ) (freePoissonVar k r) _ hj0,
        elemPoissonAut_apply_self, Units.val_one, one_smul, map_add, map_neg,
        elemPoissonAut_apply_ne 0 (-1 : kˣ) 0 _ hj0,
        Units.val_neg, neg_smul, add_zero]
      abel
    · rw [swapPoissonAut_apply_of_ne 0 j hj0.symm hr0 hrj,
        PoissonAut.mul_apply, PoissonAut.mul_apply, PoissonAut.mul_apply,
        elemPoissonAut_apply_ne 0 (1 : kˣ) (freePoissonVar k j) _ hr0,
        elemPoissonAut_apply_ne j (1 : kˣ) (-freePoissonVar k 0) _ hrj,
        elemPoissonAut_apply_ne 0 (1 : kˣ) (freePoissonVar k j) _ hr0,
        elemPoissonAut_apply_ne 0 (-1 : kˣ) 0 _ hr0]

/-- Relation `(2.6)` (`\eqref{sigma2j}`): for `j ≠ 0`, `σ(j, α, g)` reduces to `σ(0, α, σ_{0j}(g))`
conjugated by `σ_{0j}`. -/
theorem elemPoissonAut_eq_swap_conj [NeZero n] {j : Fin n} (hj0 : j ≠ 0) (α : kˣ)
    {g : FreePoissonN k n} (hg : g ∈ freePoissonSubalgebraWithout k j) :
    elemPoissonAut j α g hg =
      swapPoissonAut (k := k) 0 j hj0.symm *
        elemPoissonAut 0 α (swapPoissonAut (k := k) 0 j hj0.symm g)
          (by
            have hsw : Equiv.swap (0 : Fin n) j j = 0 := Equiv.swap_apply_right 0 j
            simpa [hsw] using swapPoissonAut_mem_without (k := k) hj0.symm hg) *
        swapPoissonAut (k := k) 0 j hj0.symm := by
  have h3 := swapPoissonAut_conj_elemPoissonAut (k := k) 0 j j hj0.symm α hg
  have hsw : Equiv.swap (0 : Fin n) j j = 0 := Equiv.swap_apply_right 0 j
  have hinner :
      elemPoissonAut (Equiv.swap (0 : Fin n) j j) α (swapPoissonAut (k := k) 0 j hj0.symm g)
        (swapPoissonAut_mem_without hj0.symm hg) =
      elemPoissonAut 0 α (swapPoissonAut (k := k) 0 j hj0.symm g)
        (by simpa [hsw] using swapPoissonAut_mem_without (k := k) hj0.symm hg) := by
    ext r
    by_cases hr0 : r = 0
    · subst hr0
      simp only [hsw, elemPoissonAut_apply_self]
    · have hrj : r ≠ Equiv.swap (0 : Fin n) j j := by rwa [hsw]
      rw [elemPoissonAut_apply_ne _ _ _ _ hrj, elemPoissonAut_apply_ne _ _ _ _ hr0]
  rw [hinner] at h3
  rw [← h3, ← mul_assoc, ← mul_assoc, swapPoissonAut_mul_self, one_mul, mul_assoc,
    swapPoissonAut_mul_self, mul_one]

private lemma exists_list_prod_of_mem_closure {G : Type*} [Group G] (S : Set G)
    (hS_inv : ∀ x ∈ S, ∃ L : List G, (∀ y ∈ L, y ∈ S) ∧ x⁻¹ = L.prod)
    {g : G} (hg : g ∈ Subgroup.closure S) :
    ∃ L : List G, (∀ y ∈ L, y ∈ S) ∧ g = L.prod := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨[x], by simp [hx], by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨L₁, hL₁, rfl⟩
    rcases ihy with ⟨L₂, hL₂, rfl⟩
    exact ⟨L₁ ++ L₂, fun z hz ↦ (List.mem_append.mp hz).elim (hL₁ z) (hL₂ z),
      List.prod_append.symm⟩
  | inv x _ ihx =>
    rcases ihx with ⟨L, hL, rfl⟩
    suffices h : ∀ (M : List G), (∀ y ∈ M, y ∈ S) →
        ∃ N : List G, (∀ y ∈ N, y ∈ S) ∧ M.prod⁻¹ = N.prod from h L hL
    intro M
    induction M with
    | nil => intro _; exact ⟨[], by simp, by simp⟩
    | cons a as ihas =>
      intro hM
      rcases hS_inv a (hM a List.mem_cons_self) with ⟨La, hLa, ha_inv⟩
      rcases ihas (fun z hz ↦ hM z (List.mem_cons_of_mem a hz)) with ⟨Las, hLas, has_inv⟩
      refine ⟨Las ++ La, fun z hz ↦ (List.mem_append.mp hz).elim (hLas z) (hLa z), ?_⟩
      rw [List.prod_cons, mul_inv_rev, ha_inv, has_inv, List.prod_append]

/-- Normal form for `TA(P_3)` (`lines 524–528`): every tame automorphism
`ψ ∈ tamePoissonSubgroup k 3` is a product of elementary automorphisms of the form
`σ(0, α, g)`, `σ(1, 1, -x_0)`, or `σ(2, 1, -x_0)`. -/
theorem tamePoissonSubgroup_three_normal_form {ψ : PoissonAut k 3}
    (hψ : ψ ∈ tamePoissonSubgroup k 3) :
    ∃ L : List (PoissonAut k 3),
      (∀ θ ∈ L,
        (∃ (α : kˣ) (g : FreePoissonN k 3) (hg : g ∈ freePoissonSubalgebraWithout k 0),
          θ = elemPoissonAut 0 α g hg) ∨
        θ = elemPoissonAut 1 (1 : kˣ) (-freePoissonVar k 0)
          (neg_mem (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide))) ∨
        θ = elemPoissonAut 2 (1 : kˣ) (-freePoissonVar k 0)
          (neg_mem (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide)))) ∧
      ψ = L.prod := by
  let S : Set (PoissonAut k 3) := { θ |
    (∃ (α : kˣ) (g : FreePoissonN k 3) (hg : g ∈ freePoissonSubalgebraWithout k 0),
      θ = elemPoissonAut 0 α g hg) ∨
    θ = elemPoissonAut 1 (1 : kˣ) (-freePoissonVar k 0)
      (neg_mem (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide))) ∨
    θ = elemPoissonAut 2 (1 : kˣ) (-freePoissonVar k 0)
      (neg_mem (freePoissonVar_mem_freePoissonSubalgebraWithout (by decide))) }
  have hswap_list : ∀ {j : Fin 3} (hj0 : j ≠ 0),
      ∃ L : List (PoissonAut k 3), (∀ y ∈ L, y ∈ S) ∧
        swapPoissonAut (k := k) 0 j hj0.symm = L.prod := by
    intro j hj0
    let e₁ : PoissonAut k 3 := elemPoissonAut 0 (-1 : kˣ) 0 (zero_mem _)
    let e₂ : PoissonAut k 3 := elemPoissonAut 0 (1 : kˣ) (freePoissonVar k j)
      (freePoissonVar_mem_freePoissonSubalgebraWithout hj0)
    let e₃ : PoissonAut k 3 := elemPoissonAut j (1 : kˣ) (-freePoissonVar k 0)
      (neg_mem (freePoissonVar_mem_freePoissonSubalgebraWithout hj0.symm))
    have he₁ : e₁ ∈ S := Or.inl ⟨-1, 0, zero_mem _, rfl⟩
    have he₂ : e₂ ∈ S := Or.inl ⟨1, freePoissonVar k j, _, rfl⟩
    have he₃ : e₃ ∈ S := by
      fin_cases j
      · exact absurd rfl hj0
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    refine ⟨[e₁, e₂, e₃, e₂], ?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    · rw [swapPoissonAut_zero_eq hj0]
      simp [e₁, e₂, e₃, mul_assoc]
  have hle : tamePoissonSubgroup k 3 ≤ Subgroup.closure S := by
    rw [tamePoissonSubgroup, Subgroup.closure_le]
    rintro _ ⟨i, α, g, hg, rfl⟩
    by_cases hi0 : i = 0
    · subst hi0; exact Subgroup.subset_closure (Or.inl ⟨α, g, hg, rfl⟩)
    · rw [elemPoissonAut_eq_swap_conj hi0 α hg]
      rcases hswap_list hi0 with ⟨Lsw, hLsw, hsw_eq⟩
      have hsw_mem : swapPoissonAut (k := k) 0 i (Ne.symm hi0) ∈ Subgroup.closure S := by
        rw [hsw_eq]
        exact (Subgroup.closure S).list_prod_mem fun y hy ↦ Subgroup.subset_closure (hLsw y hy)
      have hmem0 :
          swapPoissonAut (k := k) 0 i (Ne.symm hi0) g ∈ freePoissonSubalgebraWithout k 0 := by
        have hsw : Equiv.swap (0 : Fin 3) i i = 0 := Equiv.swap_apply_right 0 i
        simpa [hsw] using swapPoissonAut_mem_without (k := k) (Ne.symm hi0) hg
      have h0 : elemPoissonAut (0 : Fin 3) α
          (swapPoissonAut (k := k) 0 i (Ne.symm hi0) g) hmem0 ∈ Subgroup.closure S :=
        Subgroup.subset_closure (Or.inl ⟨α, _, hmem0, rfl⟩)
      exact (Subgroup.closure S).mul_mem ((Subgroup.closure S).mul_mem hsw_mem h0) hsw_mem
  have hinv_neg0 : ∀ {j : Fin 3} (hj0 : j ≠ 0),
      ∃ L : List (PoissonAut k 3), (∀ y ∈ L, y ∈ S) ∧
        (elemPoissonAut j (1 : kˣ) (-freePoissonVar k 0)
          (neg_mem (freePoissonVar_mem_freePoissonSubalgebraWithout hj0.symm)))⁻¹ = L.prod := by
    intro j hj0
    have hpos :
        (elemPoissonAut j (1 : kˣ) (-freePoissonVar k 0)
          (neg_mem (freePoissonVar_mem_freePoissonSubalgebraWithout hj0.symm)))⁻¹ =
        elemPoissonAut j (1 : kˣ) (freePoissonVar k 0)
          (freePoissonVar_mem_freePoissonSubalgebraWithout hj0.symm) := by
      rw [inv_eq_iff_mul_eq_one, elemPoissonAut_mul_same]
      ext r
      by_cases hrj : r = j
      · subst hrj; simp
      · simp [hrj]
    rw [hpos, elemPoissonAut_eq_swap_conj hj0]
    rcases hswap_list hj0 with ⟨Lsw, hLsw, hsw_eq⟩
    have hmem0 : swapPoissonAut (k := k) 0 j (Ne.symm hj0) (freePoissonVar k 0) ∈
        freePoissonSubalgebraWithout k 0 := by
      have h1 := swapPoissonAut_mem_without (k := k) (Ne.symm hj0)
        (freePoissonVar_mem_freePoissonSubalgebraWithout hj0.symm)
      rwa [Equiv.swap_apply_right] at h1
    let e0 : PoissonAut k 3 := elemPoissonAut 0 (1 : kˣ)
      (swapPoissonAut (k := k) 0 j (Ne.symm hj0) (freePoissonVar k 0)) hmem0
    refine ⟨Lsw ++ [e0] ++ Lsw, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with (hy | rfl) | hy
      · exact hLsw y hy
      · exact Or.inl ⟨(1 : kˣ), _, hmem0, rfl⟩
      · exact hLsw y hy
    · simp [hsw_eq, e0, mul_assoc]
  have hS_inv : ∀ x ∈ S, ∃ L : List (PoissonAut k 3), (∀ y ∈ L, y ∈ S) ∧ x⁻¹ = L.prod := by
    rintro x hx
    rcases hx with ⟨α, g, hg, rfl⟩ | rfl | rfl
    · refine ⟨[elemPoissonAut 0 α⁻¹ (-((α⁻¹ : k) • g)) (neg_mem (Subalgebra.smul_mem _ hg _))],
        ?_, ?_⟩
      · simp only [List.mem_singleton, forall_eq]
        exact Or.inl ⟨α⁻¹, _, _, rfl⟩
      · simp [elemPoissonAut_inv]
    · exact hinv_neg0 (by decide)
    · exact hinv_neg0 (by decide)
  exact exists_list_prod_of_mem_closure S hS_inv (hle hψ)

end SwapsAndRelations

section KernelLemma

variable (k : Type*) [Field k] (n : ℕ)

/-- The restricted group homomorphism `Π : TA(P_n) →* TA(C_n)` sending `φ ↦ overline φ`. -/
noncomputable def tameAbelianizeHom :
    tamePoissonSubgroup k n →* tamePolySubgroup k n where
  toFun φ := ⟨inducedPolyAut φ.1, inducedPolyAut_mem_tamePolySubgroup φ.2⟩
  map_one' := Subtype.ext (map_one inducedPolyAut)
  map_mul' φ ψ := Subtype.ext (map_mul inducedPolyAut φ.1 ψ.1)

/-- The generating set of elementary automorphisms `σ(i, 1, f)` with `f ∈ Ker(π_n)` viewed inside
`TA(P_n)`. -/
def tameKernelGenerators : Set (tamePoissonSubgroup k n) :=
  { g : tamePoissonSubgroup k n |
    ∃ (i : Fin n) (f : FreePoissonN k n) (hf : f ∈ freePoissonSubalgebraWithout k i)
      (_ : f ∈ RingHom.ker (abelianizeN k n)),
      (g : PoissonAut k n) = elemPoissonAut i 1 f hf }

theorem tameKernelGenerators_subset_ker :
    tameKernelGenerators k n ⊆ MonoidHom.ker (tameAbelianizeHom k n) := by
  rintro g ⟨i, f, hf, hker, hg⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  apply Subtype.ext
  change inducedPolyAut (g : PoissonAut k n) = 1
  rw [hg]
  exact inducedPolyAut_elemPoissonAut_eq_one_of_mem_ker i hf hker

/-- The induced homomorphism `Π₁ : TA(P_n) / N →* TA(C_n)` where `N` is the normal closure of
`tameKernelGenerators k n`. -/
noncomputable def tameAbelianizeQuotientHom :
    tamePoissonSubgroup k n ⧸ Subgroup.normalClosure (tameKernelGenerators k n) →*
      tamePolySubgroup k n :=
  QuotientGroup.lift (Subgroup.normalClosure (tameKernelGenerators k n))
    (tameAbelianizeHom k n)
    (Subgroup.normalClosure_le_normal (tameKernelGenerators_subset_ker k n))

private noncomputable def liftTamePolyAutHom :
    tamePolySubgroup k n →* tamePoissonSubgroup k n where
  toFun φ := ⟨liftPolyAut φ.1, liftPolyAut_mem_tamePoissonSubgroup φ.2⟩
  map_one' := Subtype.ext (map_one liftPolyAut)
  map_mul' φ ψ := Subtype.ext (map_mul liftPolyAut φ.1 ψ.1)

private noncomputable def tameAbelianizeSectionHom :
    tamePolySubgroup k n →*
      tamePoissonSubgroup k n ⧸ Subgroup.normalClosure (tameKernelGenerators k n) :=
  (QuotientGroup.mk' (Subgroup.normalClosure (tameKernelGenerators k n))).comp
    (liftTamePolyAutHom k n)

/-- The group isomorphism `Π₁ : TA(P_n) / N ≃* TA(C_n)` from the proof of Lemma 2.1. -/
noncomputable def tameAbelianizeQuotientEquiv :
    tamePoissonSubgroup k n ⧸ Subgroup.normalClosure (tameKernelGenerators k n) ≃*
      tamePolySubgroup k n where
  toFun := tameAbelianizeQuotientHom k n
  invFun := tameAbelianizeSectionHom k n
  left_inv q := by
    have hcomp : (tameAbelianizeSectionHom k n).comp (tameAbelianizeQuotientHom k n) =
        MonoidHom.id _ := by
      apply QuotientGroup.monoidHom_ext
      ext ⟨φ, hφ⟩
      change tameAbelianizeSectionHom k n (tameAbelianizeHom k n ⟨φ, hφ⟩) =
        QuotientGroup.mk' _ ⟨φ, hφ⟩
      induction hφ using Subgroup.closure_induction with
      | mem _ h =>
        rcases h with ⟨i, α, f, hf, rfl⟩
        let f₀ : FreePoissonN k n := polySectionN k n (abelianizeN k n f)
        let f₁ : FreePoissonN k n := f - f₀
        have hf₀ : f₀ ∈ freePoissonSubalgebraWithout k i :=
          polySectionN_mem_freePoissonSubalgebraWithout (abelianizeN_mem_polySubalgebraWithout hf)
        have hf₁ : f₁ ∈ freePoissonSubalgebraWithout k i := sub_mem hf hf₀
        have hf₁_ker : f₁ ∈ RingHom.ker (abelianizeN k n) :=
          sub_polySectionN_abelianizeN_mem_ker f
        have hdecomp : elemPoissonAut i α f hf =
            elemPoissonAut i α f₀ hf₀ * elemPoissonAut i 1 f₁ hf₁ := by
          rw [elemPoissonAut_mul_same]
          ext j
          by_cases hji : j = i
          · subst hji; simp [f₁]
          · simp [hji]
        have hlift_eq :
            liftTamePolyAutHom k n
              (tameAbelianizeHom k n ⟨elemPoissonAut i α f hf,
                elemPoissonAut_mem_tamePoissonSubgroup i α f hf⟩) =
            ⟨elemPoissonAut i α f₀ hf₀, elemPoissonAut_mem_tamePoissonSubgroup i α f₀ hf₀⟩ := by
          apply Subtype.ext
          change liftPolyAut (inducedPolyAut (elemPoissonAut i α f hf)) = elemPoissonAut i α f₀ hf₀
          rw [inducedPolyAut_elemPoissonAut, liftPolyAut_elemPolyAut]
        change QuotientGroup.mk' _ (liftTamePolyAutHom k n _) = QuotientGroup.mk' _ _
        rw [hlift_eq, QuotientGroup.mk'_eq_mk']
        refine ⟨⟨elemPoissonAut i 1 f₁ hf₁, elemPoissonAut_mem_tamePoissonSubgroup i 1 f₁ hf₁⟩,
          Subgroup.subset_normalClosure ⟨i, f₁, hf₁, hf₁_ker, rfl⟩, Subtype.ext hdecomp.symm⟩
      | one =>
        have hone : (⟨1, (tamePoissonSubgroup k n).one_mem⟩ : tamePoissonSubgroup k n) = 1 := rfl
        rw [hone, map_one, map_one, map_one]
      | mul a b ha hb iha ihb =>
        have hsplit : (⟨a * b, (tamePoissonSubgroup k n).mul_mem ha hb⟩ :
            tamePoissonSubgroup k n) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
        rw [hsplit, map_mul, map_mul, iha, ihb, map_mul]
      | inv a ha iha =>
        have hinv_split : (⟨a⁻¹, (tamePoissonSubgroup k n).inv_mem ha⟩ :
            tamePoissonSubgroup k n) = (⟨a, ha⟩ : tamePoissonSubgroup k n)⁻¹ := rfl
        rw [hinv_split, map_inv, map_inv, iha, map_inv]
    exact DFunLike.congr_fun hcomp q
  right_inv ψ := Subtype.ext (inducedPolyAut_liftPolyAut ψ.1)
  map_mul' := map_mul (tameAbelianizeQuotientHom k n)

/-- Lemma 2.1: the kernel of `Π : TA(P_n) →* TA(C_n)` as a normal subgroup
of `TA(P_n)` is generated by all elementary automorphisms `σ(i, 1, f)` with `f ∈ Ker(π_n)`. -/
theorem ker_tameAbelianizeHom :
    MonoidHom.ker (tameAbelianizeHom k n) =
      Subgroup.normalClosure (tameKernelGenerators k n) := by
  ext φ
  rw [MonoidHom.mem_ker, ← QuotientGroup.eq_one_iff]
  change tameAbelianizeQuotientEquiv k n (QuotientGroup.mk' _ φ) = 1 ↔ _
  exact (tameAbelianizeQuotientEquiv k n).map_eq_one_iff

variable {k n}

/-- Explicit product-of-conjugates form of Lemma 2.1: every `φ ∈ TA(P_n)` satisfying
`overline φ = id` is a finite product of conjugates `ψ_s * σ(i_s, 1, f_s) * ψ_s⁻¹` with
`ψ_s ∈ TA(P_n)` and `f_s ∈ Ker(π_n)`. -/
theorem exists_prod_conj_of_mem_tame_of_inducedPolyAut_eq_one {φ : PoissonAut k n}
    (hφ : φ ∈ tamePoissonSubgroup k n) (hbar : inducedPolyAut φ = 1) :
    ∃ L : List (PoissonAut k n),
      (∀ θ ∈ L,
        ∃ (ψ : PoissonAut k n) (_ : ψ ∈ tamePoissonSubgroup k n)
          (i : Fin n) (f : FreePoissonN k n)
          (hf : f ∈ freePoissonSubalgebraWithout k i)
          (_ : f ∈ RingHom.ker (abelianizeN k n)),
          θ = ψ * elemPoissonAut i 1 f hf * ψ⁻¹) ∧
      φ = L.prod := by
  let N := Subgroup.normalClosure (tameKernelGenerators k n)
  let C : Set (tamePoissonSubgroup k n) :=
    { c | ∃ (ψ : tamePoissonSubgroup k n) (g : tamePoissonSubgroup k n),
      g ∈ tameKernelGenerators k n ∧ c = ψ * g * ψ⁻¹ }
  have hN_eq : N = Subgroup.closure C := by
    refine le_antisymm ?_ ?_
    · have hnorm : (Subgroup.closure C).Normal := by
        refine ⟨fun c hc ψ ↦ ?_⟩
        induction hc using Subgroup.closure_induction with
        | mem x hx =>
          rcases hx with ⟨η, g, hg, rfl⟩
          exact Subgroup.subset_closure ⟨ψ * η, g, hg, by group⟩
        | one => simp
        | mul x y _ _ ihx ihy =>
          have hconj : ψ * (x * y) * ψ⁻¹ = (ψ * x * ψ⁻¹) * (ψ * y * ψ⁻¹) := by group
          rw [hconj]
          exact (Subgroup.closure C).mul_mem ihx ihy
        | inv x _ ihx =>
          have hconj : ψ * x⁻¹ * ψ⁻¹ = (ψ * x * ψ⁻¹)⁻¹ := by group
          rw [hconj]
          exact (Subgroup.closure C).inv_mem ihx
      exact Subgroup.normalClosure_le_normal fun g hg ↦ Subgroup.subset_closure ⟨1, g, hg, by simp⟩
    · rw [Subgroup.closure_le]
      rintro _ ⟨ψ, g, hg, rfl⟩
      exact (inferInstance : (Subgroup.normalClosure (tameKernelGenerators k n)).Normal).conj_mem
        g (Subgroup.subset_normalClosure hg) ψ
  let x₀ : tamePoissonSubgroup k n := ⟨φ, hφ⟩
  have hmem_C : x₀ ∈ Subgroup.closure C := by
    have hmem_N : x₀ ∈ N := by
      change x₀ ∈ Subgroup.normalClosure (tameKernelGenerators k n)
      rw [← ker_tameAbelianizeHom, MonoidHom.mem_ker]
      exact Subtype.ext hbar
    rwa [← hN_eq]
  have hC_inv : ∀ c ∈ C, ∃ L : List (tamePoissonSubgroup k n),
      (∀ y ∈ L, y ∈ C) ∧ c⁻¹ = L.prod := by
    rintro _ ⟨ψ, g, ⟨i, f, hf, hker, hgeq⟩, rfl⟩
    have hginv_mem : elemPoissonAut i 1 (-f) (neg_mem hf) ∈ tamePoissonSubgroup k n :=
      elemPoissonAut_mem_tamePoissonSubgroup _ _ _ _
    let c' : tamePoissonSubgroup k n :=
      ψ * ⟨elemPoissonAut i 1 (-f) (neg_mem hf), hginv_mem⟩ * ψ⁻¹
    refine ⟨[c'], ?_, ?_⟩
    · simp only [List.mem_singleton, forall_eq]
      exact ⟨ψ, ⟨elemPoissonAut i 1 (-f) (neg_mem hf), hginv_mem⟩,
        ⟨i, -f, neg_mem hf, (RingHom.ker (abelianizeN k n)).neg_mem hker, rfl⟩, rfl⟩
    · apply Subtype.ext
      change ((ψ : PoissonAut k n) * (g : PoissonAut k n) * (ψ : PoissonAut k n)⁻¹)⁻¹ =
        (ψ : PoissonAut k n) * elemPoissonAut i 1 (-f) (neg_mem hf) * (ψ : PoissonAut k n)⁻¹
      rw [mul_inv_rev, mul_inv_rev, inv_inv, hgeq, elemPoissonAut_inv]
      have hinv_eq :
          elemPoissonAut i (1 : kˣ)⁻¹ (-(((1 : kˣ)⁻¹ : k) • f))
            (neg_mem (Subalgebra.smul_mem _ hf _)) =
          elemPoissonAut i 1 (-f) (neg_mem hf) := by
        ext r
        by_cases hri : r = i
        · subst hri; simp
        · simp [hri]
      rw [hinv_eq, mul_assoc]
  rcases exists_list_prod_of_mem_closure C hC_inv hmem_C with ⟨L₀, hL₀, hprod⟩
  refine ⟨L₀.map Subtype.val, ?_, ?_⟩
  · intro θ hθ
    rcases List.mem_map.mp hθ with ⟨c, hc, rfl⟩
    rcases hL₀ c hc with ⟨ψ, g, ⟨i, f, hf, hker, hgeq⟩, rfl⟩
    exact ⟨ψ.1, ψ.2, i, f, hf, hker, by simp [hgeq]⟩
  · simpa [x₀] using congrArg Subtype.val hprod

end KernelLemma

end Papers.arxiv_2407_04919
