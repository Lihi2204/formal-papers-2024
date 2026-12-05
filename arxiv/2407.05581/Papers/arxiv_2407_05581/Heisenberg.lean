module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Shiyuan, Liu Dong, Zhao Yueqiang,
   "Symmetric Biderivations on Complex Semisimple Lie Algebras", arXiv:2407.05581,
   https://arxiv.org/abs/2407.05581v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05581.FaithfulReduction
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.SemiDirect
import TauCeti.Algebra.Lie.Symplectic.Basic
import TauCeti.Algebra.Lie.Symplectic.Killing

/-!
# Heisenberg Lie Algebras and Symplectic Helpers (`arXiv:2407.05581` §4.4–§4.5)

Defines the Heisenberg Lie algebra `H_l = (l ⊕ l → R) ⊕ R z` and shared symplectic and semidirect
helpers supporting Sections 4.4 and 4.5 of Shiyuan Liu, Dong Liu, and Yueqiang Zhao,
*Symmetric Biderivations on Complex Semisimple Lie Algebras*, `arXiv:2407.05581`
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_05581.HeisenbergAlg`: the Heisenberg Lie algebra
  `H_l = (l ⊕ l → R) ⊕ R z` with bracket `⁅(u, a), (v, b)⁆ = (0, v ⬝ᵥ (J *ᵥ u))`, so
  `⁅e_i, e_{n+i}⁆ = z` and `z` is central.
- `Papers.arxiv_2407_05581.heisenbergZ`, `Papers.arxiv_2407_05581.heisenbergVecL`,
  `Papers.arxiv_2407_05581.heisenbergVecR`: central and symplectic basis generators of
  `HeisenbergAlg l R`.
- `Papers.arxiv_2407_05581.hasTrivialRadical_prod`: products of Lie algebras with trivial
  radical have trivial radical.
- `Papers.arxiv_2407_05581.isSemisimple_sp`,
  `Papers.arxiv_2407_05581.maxTrivSubmodule_sp_standard_eq_bot`,
  `Papers.arxiv_2407_05581.vec_eq_zero_of_forall_sp_mulVec_eq_zero`: semisimplicity of
  `LieAlgebra.Symplectic.sp l ℂ` and triviality of invariants in its standard module.
- `Papers.arxiv_2407_05581.heisenberg_semidirect_derivedSeries_eq_top`: perfectness criterion
  for semidirect extensions `HeisenbergAlg l ℂ ⋊⁅ψ⁆ L` of a perfect Lie algebra `L` whose
  action restricts to the standard symplectic derivation action of `sp l ℂ`.

## Source correspondence

- Section 4.4 (`main.tex`, lines 618–653):
  - Heisenberg Lie algebra `H_n`: `HeisenbergAlg`, `heisenbergZ`, `heisenbergVecL`,
    `heisenbergVecR`, `bracket_heisenbergVecL_heisenbergVecR`, `bracket_heisenbergZ`
- Shared symplectic and semidirect machinery for Sections 4.4–4.5: `hasTrivialRadical_prod`,
  `isSemisimple_sp`, `maxTrivSubmodule_sp_standard_eq_bot`, `sp_diag_mulVec_single_inl`,
  `sp_diag_mulVec_single_inr`, `isSemisimple_of_lieEquiv`,
  `vec_eq_zero_of_forall_sp_mulVec_eq_zero`, `heisenberg_semidirect_derivedSeries_eq_top`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_05581

open LieAlgebra LieModule Matrix TauCeti

/-! ### Heisenberg Lie algebra `H_l = (l ⊕ l → R) ⊕ R z` -/

section Heisenberg

/-- The **Heisenberg Lie algebra** `H_l = (l ⊕ l → R) ⊕ R z` over `R`, with symplectic vector
component `vec : l ⊕ l → R` and central coordinate `cent : R`. -/
@[ext]
structure HeisenbergAlg (l : Type*) (R : Type*) where
  /-- The symplectic-vector component in `l ⊕ l → R`. -/
  vec : l ⊕ l → R
  /-- The central scalar component along `z`. -/
  cent : R

namespace HeisenbergAlg

section ModuleInstances

variable {l R S : Type*}

instance [Zero R] : Zero (HeisenbergAlg l R) := ⟨⟨0, 0⟩⟩

instance [Add R] : Add (HeisenbergAlg l R) :=
  ⟨fun u v ↦ ⟨u.vec + v.vec, u.cent + v.cent⟩⟩

instance [Neg R] : Neg (HeisenbergAlg l R) :=
  ⟨fun u ↦ ⟨-u.vec, -u.cent⟩⟩

instance [Sub R] : Sub (HeisenbergAlg l R) :=
  ⟨fun u v ↦ ⟨u.vec - v.vec, u.cent - v.cent⟩⟩

instance [SMul S R] : SMul S (HeisenbergAlg l R) :=
  ⟨fun c u ↦ ⟨c • u.vec, c • u.cent⟩⟩

@[simp, grind =]
theorem zero_vec [Zero R] : (0 : HeisenbergAlg l R).vec = 0 := by rfl

@[simp, grind =]
theorem zero_cent [Zero R] : (0 : HeisenbergAlg l R).cent = 0 := by rfl

@[simp, grind =]
theorem add_vec [Add R] (u v : HeisenbergAlg l R) : (u + v).vec = u.vec + v.vec := by rfl

@[simp, grind =]
theorem add_cent [Add R] (u v : HeisenbergAlg l R) : (u + v).cent = u.cent + v.cent := by rfl

@[simp, grind =]
theorem neg_vec [Neg R] (u : HeisenbergAlg l R) : (-u).vec = -u.vec := by rfl

@[simp, grind =]
theorem neg_cent [Neg R] (u : HeisenbergAlg l R) : (-u).cent = -u.cent := by rfl

@[simp, grind =]
theorem sub_vec [Sub R] (u v : HeisenbergAlg l R) : (u - v).vec = u.vec - v.vec := by rfl

@[simp, grind =]
theorem sub_cent [Sub R] (u v : HeisenbergAlg l R) : (u - v).cent = u.cent - v.cent := by rfl

@[simp, grind =]
theorem smul_vec [SMul S R] (c : S) (u : HeisenbergAlg l R) :
    (c • u).vec = c • u.vec := by rfl

@[simp, grind =]
theorem smul_cent [SMul S R] (c : S) (u : HeisenbergAlg l R) :
    (c • u).cent = c • u.cent := by rfl

instance instAddCommGroup [AddCommGroup R] : AddCommGroup (HeisenbergAlg l R) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul n a := n • a
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp [add_smul, one_smul]
  zsmul n a := n • a
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp [Nat.cast_succ, add_smul, one_smul]
  zsmul_neg' n a := by ext <;> simp [Int.negSucc_eq, neg_smul, Nat.cast_succ, add_smul]
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance instModule [Semiring S] [AddCommGroup R] [Module S R] :
    Module S (HeisenbergAlg l R) where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_smul]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [smul_add]
  add_smul c d a := by ext <;> simp [add_smul]
  zero_smul a := by ext <;> simp

@[simp]
theorem sum_vec {ι : Type*} [AddCommGroup R] (s : Finset ι) (f : ι → HeisenbergAlg l R) :
    (∑ i ∈ s, f i).vec = ∑ i ∈ s, (f i).vec := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

@[simp]
theorem sum_cent {ι : Type*} [AddCommGroup R] (s : Finset ι) (f : ι → HeisenbergAlg l R) :
    (∑ i ∈ s, f i).cent = ∑ i ∈ s, (f i).cent := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Linear equivalence between `HeisenbergAlg l R` and `(l ⊕ l → R) × R`. -/
def toLinearEquiv [Semiring S] [AddCommGroup R] [Module S R] :
    HeisenbergAlg l R ≃ₗ[S] (l ⊕ l → R) × R where
  toFun u := (u.vec, u.cent)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toLinearEquiv_def [Semiring S] [AddCommGroup R] [Module S R] :
    (toLinearEquiv (l := l) (R := R) (S := S) :
        HeisenbergAlg l R → (l ⊕ l → R) × R) =
      fun u ↦ (u.vec, u.cent) := by rfl

@[simp, grind =]
theorem toLinearEquiv_apply [Semiring S] [AddCommGroup R] [Module S R]
    (u : HeisenbergAlg l R) : toLinearEquiv (S := S) u = (u.vec, u.cent) := by rfl

@[simp, grind =]
theorem toLinearEquiv_symm_apply [Semiring S] [AddCommGroup R] [Module S R]
    (p : (l ⊕ l → R) × R) : (toLinearEquiv (S := S)).symm p = ⟨p.1, p.2⟩ := by rfl

instance [Finite l] [CommRing R] : Module.Finite R (HeisenbergAlg l R) :=
  Module.Finite.equiv (toLinearEquiv (l := l) (R := R) (S := R)).symm

end ModuleInstances

section LieInstances

variable {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]

private theorem j_mulVec_inl (v : l ⊕ l → R) (i : l) :
    (Matrix.J l R *ᵥ v) (.inl i) = -v (.inr i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h1 : ∑ j : l, Matrix.J l R (.inl i) (.inl j) * v (.inl j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.J]
  have h2 : ∑ j : l, Matrix.J l R (.inl i) (.inr j) * v (.inr j) = -v (.inr i) := by
    simp [Matrix.J, Matrix.one_apply]
  rw [h1, h2, zero_add]

private theorem j_mulVec_inr (v : l ⊕ l → R) (i : l) :
    (Matrix.J l R *ᵥ v) (.inr i) = v (.inl i) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h1 : ∑ j : l, Matrix.J l R (.inr i) (.inl j) * v (.inl j) = v (.inl i) := by
    simp [Matrix.J, Matrix.one_apply]
  have h2 : ∑ j : l, Matrix.J l R (.inr i) (.inr j) * v (.inr j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.J]
  rw [h1, h2, add_zero]

private theorem dotProduct_j_mulVec_self (u : l ⊕ l → R) :
    u ⬝ᵥ (Matrix.J l R *ᵥ u) = 0 := by
  rw [dotProduct, Fintype.sum_sum_type]
  simp only [j_mulVec_inl, j_mulVec_inr, mul_neg, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ ↦ by ring

instance : Bracket (HeisenbergAlg l R) (HeisenbergAlg l R) :=
  ⟨fun u v ↦ ⟨0, v.vec ⬝ᵥ (Matrix.J l R *ᵥ u.vec)⟩⟩

theorem bracket_def (u v : HeisenbergAlg l R) :
    ⁅u, v⁆ = ⟨0, v.vec ⬝ᵥ (Matrix.J l R *ᵥ u.vec)⟩ := by rfl

@[simp, grind =]
theorem lie_vec (u v : HeisenbergAlg l R) : ⁅u, v⁆.vec = 0 := by rfl

@[simp, grind =]
theorem lie_cent (u v : HeisenbergAlg l R) :
    ⁅u, v⁆.cent = v.vec ⬝ᵥ (Matrix.J l R *ᵥ u.vec) := by rfl

instance instLieRing : LieRing (HeisenbergAlg l R) where
  add_lie u v w := by
    ext <;> simp [Matrix.mulVec_add, dotProduct_add]
  lie_add u v w := by
    ext <;> simp [add_dotProduct]
  lie_self u := by
    ext
    · simp
    · exact dotProduct_j_mulVec_self u.vec
  leibniz_lie u v w := by
    ext <;> simp [Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct]

instance instLieAlgebra : LieAlgebra R (HeisenbergAlg l R) where
  lie_smul c u v := by
    ext <;> simp [smul_dotProduct, smul_eq_mul]

end LieInstances

end HeisenbergAlg

section Generators

variable {l R : Type*}

/-- The central generator `z = (0, 1)` of `HeisenbergAlg l R`. -/
def heisenbergZ [Zero R] [One R] : HeisenbergAlg l R := ⟨0, 1⟩

theorem heisenbergZ_def [Zero R] [One R] :
    (heisenbergZ : HeisenbergAlg l R) = ⟨0, 1⟩ := by rfl

@[simp, grind =]
theorem heisenbergZ_vec [Zero R] [One R] :
    (heisenbergZ : HeisenbergAlg l R).vec = 0 := by rfl

@[simp, grind =]
theorem heisenbergZ_cent [Zero R] [One R] :
    (heisenbergZ : HeisenbergAlg l R).cent = 1 := by rfl

theorem heisenbergZ_ne_zero [Zero R] [One R] [NeZero (1 : R)] :
    (heisenbergZ : HeisenbergAlg l R) ≠ 0 := by
  intro h
  have hc : (1 : R) = 0 := congrArg HeisenbergAlg.cent h
  exact one_ne_zero hc

/-- The symplectic basis vector `e_i = (Pi.single (.inl i) 1, 0)` of `HeisenbergAlg l R`. -/
def heisenbergVecL [DecidableEq l] [Zero R] [One R] (i : l) : HeisenbergAlg l R :=
  ⟨Pi.single (.inl i) 1, 0⟩

theorem heisenbergVecL_def [DecidableEq l] [Zero R] [One R] (i : l) :
    (heisenbergVecL i : HeisenbergAlg l R) = ⟨Pi.single (.inl i) 1, 0⟩ := by rfl

@[simp, grind =]
theorem heisenbergVecL_vec [DecidableEq l] [Zero R] [One R] (i : l) :
    (heisenbergVecL i : HeisenbergAlg l R).vec = Pi.single (.inl i) 1 := by rfl

@[simp, grind =]
theorem heisenbergVecL_cent [DecidableEq l] [Zero R] [One R] (i : l) :
    (heisenbergVecL i : HeisenbergAlg l R).cent = 0 := by rfl

/-- The dual symplectic basis vector `e_{n+i} = (Pi.single (.inr i) 1, 0)` of
`HeisenbergAlg l R`. -/
def heisenbergVecR [DecidableEq l] [Zero R] [One R] (i : l) : HeisenbergAlg l R :=
  ⟨Pi.single (.inr i) 1, 0⟩

theorem heisenbergVecR_def [DecidableEq l] [Zero R] [One R] (i : l) :
    (heisenbergVecR i : HeisenbergAlg l R) = ⟨Pi.single (.inr i) 1, 0⟩ := by rfl

@[simp, grind =]
theorem heisenbergVecR_vec [DecidableEq l] [Zero R] [One R] (i : l) :
    (heisenbergVecR i : HeisenbergAlg l R).vec = Pi.single (.inr i) 1 := by rfl

@[simp, grind =]
theorem heisenbergVecR_cent [DecidableEq l] [Zero R] [One R] (i : l) :
    (heisenbergVecR i : HeisenbergAlg l R).cent = 0 := by rfl

theorem bracket_heisenbergVecL_heisenbergVecR [Fintype l] [DecidableEq l] [CommRing R] (i : l) :
    ⁅(heisenbergVecL i : HeisenbergAlg l R), (heisenbergVecR i : HeisenbergAlg l R)⁆ =
      heisenbergZ := by
  ext
  · simp
  · simp [Matrix.J, dotProduct, Matrix.mulVec, Pi.single_apply]

@[simp]
theorem bracket_heisenbergZ [Fintype l] [DecidableEq l] [CommRing R] (u : HeisenbergAlg l R) :
    ⁅(heisenbergZ : HeisenbergAlg l R), u⁆ = 0 := by
  ext <;> simp

@[simp]
theorem bracket_self_heisenbergZ [Fintype l] [DecidableEq l] [CommRing R]
    (u : HeisenbergAlg l R) : ⁅u, (heisenbergZ : HeisenbergAlg l R)⁆ = 0 := by
  ext <;> simp

theorem heisenbergZ_mem_center [Fintype l] [DecidableEq l] [CommRing R] :
    (heisenbergZ : HeisenbergAlg l R) ∈ LieAlgebra.center R (HeisenbergAlg l R) := by
  rw [LieModule.mem_maxTrivSubmodule]
  exact bracket_self_heisenbergZ

end Generators

end Heisenberg

/-! ### Shared helpers on `sp l R` and semidirect products -/

section SharedHelpers

/-- The product of two Lie algebras with trivial radical has trivial radical. -/
theorem hasTrivialRadical_prod (R L₁ L₂ : Type*) [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieAlgebra.HasTrivialRadical R L₁]
    [LieRing L₂] [LieAlgebra R L₂] [LieAlgebra.HasTrivialRadical R L₂] :
    LieAlgebra.HasTrivialRadical R (L₁ × L₂) := by
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
  intro I hI
  let J₁ : LieIdeal R L₁ :=
    { carrier := {x : L₁ | ∃ y : L₂, (x, y) ∈ I}
      zero_mem' := ⟨0, I.zero_mem⟩
      add_mem' := fun ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ ↦ ⟨y₁ + y₂, I.add_mem h₁ h₂⟩
      smul_mem' := fun c _ ⟨y, h⟩ ↦ ⟨c • y, I.smul_mem c h⟩
      lie_mem := fun {a x} ⟨y, h⟩ ↦ ⟨0, by simpa using I.lie_mem (x := (a, 0)) h⟩ }
  let J₂ : LieIdeal R L₂ :=
    { carrier := {y : L₂ | ∃ x : L₁, (x, y) ∈ I}
      zero_mem' := ⟨0, I.zero_mem⟩
      add_mem' := fun ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ↦ ⟨x₁ + x₂, I.add_mem h₁ h₂⟩
      smul_mem' := fun c _ ⟨x, h⟩ ↦ ⟨c • x, I.smul_mem c h⟩
      lie_mem := fun {b y} ⟨x, h⟩ ↦ ⟨0, by simpa using I.lie_mem (x := (0, b)) h⟩ }
  have hJ₁_ab : IsLieAbelian J₁ := by
    refine ⟨fun x₁ x₂ ↦ ?_⟩
    obtain ⟨y₁, hy₁⟩ := x₁.2
    obtain ⟨y₂, hy₂⟩ := x₂.2
    let a : I := ⟨(x₁.1, y₁), hy₁⟩
    let b : I := ⟨(x₂.1, y₂), hy₂⟩
    have h0 : ⁅a, b⁆ = 0 := hI.trivial a b
    exact Subtype.ext (congrArg (fun z : I ↦ z.1.1) h0)
  have hJ₂_ab : IsLieAbelian J₂ := by
    refine ⟨fun y₁ y₂ ↦ ?_⟩
    obtain ⟨x₁, hx₁⟩ := y₁.2
    obtain ⟨x₂, hx₂⟩ := y₂.2
    let a : I := ⟨(x₁, y₁.1), hx₁⟩
    let b : I := ⟨(x₂, y₂.1), hx₂⟩
    have h0 : ⁅a, b⁆ = 0 := hI.trivial a b
    exact Subtype.ext (congrArg (fun z : I ↦ z.1.2) h0)
  have hJ₁_bot : J₁ = ⊥ :=
    (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals R L₁).mp inferInstance J₁ hJ₁_ab
  have hJ₂_bot : J₂ = ⊥ :=
    (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals R L₂).mp inferInstance J₂ hJ₂_ab
  rw [eq_bot_iff]
  rintro ⟨x, y⟩ hxy
  have hx0 : x = 0 := by
    have hxmem : x ∈ J₁ := ⟨y, hxy⟩
    rwa [hJ₁_bot, LieSubmodule.mem_bot] at hxmem
  have hy0 : y = 0 := by
    have hymem : y ∈ J₂ := ⟨x, hxy⟩
    rwa [hJ₂_bot, LieSubmodule.mem_bot] at hymem
  rw [LieSubmodule.mem_bot, hx0, hy0]
  rfl

/-- Over `ℂ`, the symplectic Lie algebra `LieAlgebra.Symplectic.sp l ℂ` has nondegenerate Killing
form and is semisimple, via `TauCeti.hasTrivialRadical_sp` and Cartan's criterion. -/
theorem isSemisimple_sp (l : Type*) [Fintype l] [DecidableEq l] :
    LieAlgebra.IsSemisimple ℂ (LieAlgebra.Symplectic.sp l ℂ) := by
  have _instTriv : LieAlgebra.HasTrivialRadical ℂ (LieAlgebra.Symplectic.sp l ℂ) :=
    TauCeti.hasTrivialRadical_sp ℂ
  have _instKill : LieAlgebra.IsKilling ℂ (LieAlgebra.Symplectic.sp l ℂ) :=
    (LieAlgebra.hasTrivialRadical_iff_isKilling ℂ _).mp _instTriv
  exact inferInstance

/-- When `l` is nonempty, the standard representation `l ⊕ l → ℂ` of `sp l ℂ` has trivial
invariants (`maxTrivSubmodule = ⊥`), deduced from `TauCeti.isIrreducible_sp_standard`. -/
theorem maxTrivSubmodule_sp_standard_eq_bot (l : Type*) [Fintype l] [DecidableEq l] [Nonempty l] :
    LieModule.maxTrivSubmodule ℂ (LieAlgebra.Symplectic.sp l ℂ) (l ⊕ l → ℂ) = ⊥ := by
  have _instIrr : LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp l ℂ) (l ⊕ l → ℂ) :=
    TauCeti.isIrreducible_sp_standard
  refine (_instIrr.eq_bot_or_eq_top (LieModule.maxTrivSubmodule ℂ _ _)).resolve_right ?_
  intro htop
  obtain ⟨i⟩ := ‹Nonempty l›
  let X : LieAlgebra.Symplectic.sp l ℂ :=
    ⟨Matrix.single (.inl i) (.inr i) (1 : ℂ), Matrix.single_inl_inr_mem_sp i⟩
  have hmem : Pi.single (.inr i) (1 : ℂ) ∈
      LieModule.maxTrivSubmodule ℂ (LieAlgebra.Symplectic.sp l ℂ) (l ⊕ l → ℂ) := by
    rw [htop]; trivial
  have hzero := (LieModule.mem_maxTrivSubmodule ℂ _ _ _).mp hmem X
  have hcalc : ⁅X, (Pi.single (.inr i) (1 : ℂ) : l ⊕ l → ℂ)⁆ (.inl i) = 1 := by
    change (X.1 *ᵥ Pi.single (.inr i) (1 : ℂ)) (.inl i) = 1
    simp [X, Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply]
  rw [hzero, Pi.zero_apply] at hcalc
  exact zero_ne_one hcalc

/-- Left multiplication of `Pi.single (.inl i) 1` by the diagonal symplectic matrix
`Matrix.single (.inl i) (.inl i) 1 - Matrix.single (.inr i) (.inr i) 1` fixes
`Pi.single (.inl i) 1`. -/
theorem sp_diag_mulVec_single_inl {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (i : l) :
    (Matrix.single (Sum.inl i) (Sum.inl i) (1 : R) - Matrix.single (.inr i) (.inr i) 1) *ᵥ
      Pi.single (.inl i) 1 = Pi.single (.inl i) 1 := by
  ext x
  rw [Matrix.sub_mulVec]
  rcases x with j | j <;> simp [Matrix.single_apply, Pi.single_apply]
  by_cases hij : i = j <;> simp [hij, Ne.symm]

/-- Left multiplication of `-Pi.single (.inr i) 1` by the diagonal symplectic matrix
`Matrix.single (.inl i) (.inl i) 1 - Matrix.single (.inr i) (.inr i) 1` equals
`Pi.single (.inr i) 1`. -/
theorem sp_diag_mulVec_single_inr {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (i : l) :
    (Matrix.single (Sum.inl i) (Sum.inl i) (1 : R) - Matrix.single (.inr i) (.inr i) 1) *ᵥ
      (-Pi.single (.inr i) 1) = Pi.single (.inr i) 1 := by
  ext x
  rw [Matrix.sub_mulVec, Matrix.mulVec_neg, Matrix.mulVec_neg]
  rcases x with j | j <;> simp [Matrix.single_apply, Pi.single_apply]
  by_cases hij : i = j <;> simp [hij, Ne.symm]

/-- Semisimplicity of finite-dimensional Lie algebras over a field of characteristic zero is
preserved under Lie algebra equivalence. -/
theorem isSemisimple_of_lieEquiv {K L L' : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSemisimple K L]
    [LieRing L'] [LieAlgebra K L'] [FiniteDimensional K L'] (e : L ≃ₗ⁅K⁆ L') :
    LieAlgebra.IsSemisimple K L' := by
  have _instK : LieAlgebra.IsKilling K L := isKilling_of_isSemisimple
  have _instK' : LieAlgebra.IsKilling K L' := LieAlgebra.isKilling_of_equiv e
  exact inferInstance

/-- When `l` is nonempty, any vector `v : l ⊕ l → ℂ` annihilated by every matrix in `sp l ℂ`
must vanish. -/
theorem vec_eq_zero_of_forall_sp_mulVec_eq_zero {l : Type*} [Fintype l] [DecidableEq l]
    [Nonempty l] {v : l ⊕ l → ℂ} (hv : ∀ X : LieAlgebra.Symplectic.sp l ℂ, X.1 *ᵥ v = 0) :
    v = 0 := by
  have htriv : v ∈ LieModule.maxTrivSubmodule ℂ (LieAlgebra.Symplectic.sp l ℂ) (l ⊕ l → ℂ) := by
    rw [LieModule.mem_maxTrivSubmodule]
    exact hv
  rwa [maxTrivSubmodule_sp_standard_eq_bot l, LieSubmodule.mem_bot] at htriv

/-- A semidirect product `HeisenbergAlg l ℂ ⋊⁅ψ⁆ L` with nonempty `l` is perfect whenever `L` is
perfect and admits a Lie homomorphism `ι : sp l ℂ →ₗ⁅ℂ⁆ L` through which `ψ` acts as left
matrix multiplication on `l ⊕ l → ℂ` and trivially on the center. -/
theorem heisenberg_semidirect_derivedSeries_eq_top {l L : Type*}
    [Fintype l] [DecidableEq l] [Nonempty l] [LieRing L] [LieAlgebra ℂ L]
    (ψ : L →ₗ⁅ℂ⁆ LieDerivation ℂ (HeisenbergAlg l ℂ) (HeisenbergAlg l ℂ))
    (hL : LieAlgebra.derivedSeries ℂ L 1 = ⊤)
    (ι : LieAlgebra.Symplectic.sp l ℂ →ₗ⁅ℂ⁆ L)
    (hι : ∀ (X : LieAlgebra.Symplectic.sp l ℂ) (u : HeisenbergAlg l ℂ),
      ψ (ι X) u = ⟨X.1 *ᵥ u.vec, 0⟩) :
    LieAlgebra.derivedSeries ℂ (HeisenbergAlg l ℂ ⋊⁅ψ⁆ L) 1 = ⊤ := by
  let D1 : LieIdeal ℂ (HeisenbergAlg l ℂ ⋊⁅ψ⁆ L) :=
    LieAlgebra.derivedSeries ℂ (HeisenbergAlg l ℂ ⋊⁅ψ⁆ L) 1
  have hbr_mem (a b : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L) : ⁅a, b⁆ ∈ D1 := by
    change ⁅a, b⁆ ∈ (LieAlgebra.derivedSeries ℂ (HeisenbergAlg l ℂ ⋊⁅ψ⁆ L) 1 : Submodule ℂ _)
    rw [LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨a, b, rfl⟩
  have hinr_mem (p : L) : (⟨0, p⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L) ∈ D1 := by
    have hmem : p ∈ (LieAlgebra.derivedSeries ℂ L 1 : Submodule ℂ L) := by
      rw [hL]; trivial
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hmem
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, rfl⟩ := hx
      have hbr : ⁅(⟨0, a⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L), (⟨0, b⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L)⁆ =
          ⟨0, ⁅a, b⁆⟩ := by simp
      rw [← hbr]
      exact hbr_mem _ _
    | zero => exact D1.zero_mem
    | add a b _ _ ha hb =>
      have heq : (⟨0, a + b⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L) = ⟨0, a⟩ + ⟨0, b⟩ := by simp
      rw [heq]; exact D1.add_mem ha hb
    | smul c a _ ha =>
      have heq : (⟨0, c • a⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L) = c • ⟨0, a⟩ := by simp
      rw [heq]; exact D1.smul_mem c ha
  have hZ_mem (c : ℂ) : (⟨⟨0, c⟩, 0⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L) ∈ D1 := by
    obtain ⟨i⟩ := ‹Nonempty l›
    have hbr :
        ⁅(⟨c • heisenbergVecL i, 0⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L),
          (⟨heisenbergVecR i, 0⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L)⁆ = ⟨⟨0, c⟩, 0⟩ := by
      ext
      · simp
      · simp [Matrix.J, dotProduct, Matrix.mulVec, Pi.single_apply]
      · simp
    rw [← hbr]
    exact hbr_mem _ _
  have hvec_mem (v : l ⊕ l → ℂ) : (⟨⟨v, 0⟩, 0⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L) ∈ D1 := by
    have hvec_sum : (⟨v, 0⟩ : HeisenbergAlg l ℂ) =
        ∑ i : l, v (.inl i) • heisenbergVecL i +
        ∑ i : l, v (.inr i) • heisenbergVecR i := by
      ext x
      · rcases x with j | j <;> simp [Pi.single_apply]
      · simp
    have hdecomp : (⟨⟨v, 0⟩, 0⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L) =
        ∑ i : l, v (.inl i) • (⟨heisenbergVecL i, 0⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L) +
        ∑ i : l, v (.inr i) • (⟨heisenbergVecR i, 0⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L) := by
      rw [← LieAlgebra.SemiDirectSum.inl_eq_mk, hvec_sum, map_add, map_sum, map_sum]
      simp only [map_smul, LieAlgebra.SemiDirectSum.inl_eq_mk]
    rw [hdecomp]
    refine D1.add_mem (D1.sum_mem fun i _ ↦ D1.smul_mem _ ?_)
      (D1.sum_mem fun i _ ↦ D1.smul_mem _ ?_)
    · let Hᵢ : LieAlgebra.Symplectic.sp l ℂ :=
        ⟨Matrix.single (.inl i) (.inl i) 1 - Matrix.single (.inr i) (.inr i) 1,
          Matrix.single_inl_inl_sub_single_inr_inr_mem_sp i i⟩
      have hbr : ⁅(⟨0, ι Hᵢ⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L),
          (⟨heisenbergVecL i, 0⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L)⁆ =
          ⟨heisenbergVecL i, 0⟩ := by
        simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, zero_lie, zero_add, map_zero, sub_zero,
          lie_zero]
        refine LieAlgebra.SemiDirectSum.ext ?_ rfl
        rw [hι Hᵢ]
        refine HeisenbergAlg.ext ?_ (by simp)
        simpa [Hᵢ] using sp_diag_mulVec_single_inl (R := ℂ) i
      rw [← hbr]
      exact hbr_mem _ _
    · let Hᵢ : LieAlgebra.Symplectic.sp l ℂ :=
        ⟨Matrix.single (.inl i) (.inl i) 1 - Matrix.single (.inr i) (.inr i) 1,
          Matrix.single_inl_inl_sub_single_inr_inr_mem_sp i i⟩
      have hbr : ⁅(⟨0, ι Hᵢ⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L),
          (⟨-heisenbergVecR i, 0⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L)⁆ =
          ⟨heisenbergVecR i, 0⟩ := by
        simp only [LieAlgebra.SemiDirectSum.lie_eq_mk, zero_lie, zero_add, map_zero, sub_zero,
          lie_zero]
        refine LieAlgebra.SemiDirectSum.ext ?_ rfl
        rw [hι Hᵢ]
        refine HeisenbergAlg.ext ?_ (by simp)
        simpa [Hᵢ] using sp_diag_mulVec_single_inr (R := ℂ) i
      rw [← hbr]
      exact hbr_mem _ _
  rw [eq_top_iff]
  rintro ⟨⟨v, c⟩, p⟩ -
  have heq : (⟨⟨v, c⟩, p⟩ : HeisenbergAlg l ℂ ⋊⁅ψ⁆ L) =
      ⟨⟨v, 0⟩, 0⟩ + ⟨⟨0, c⟩, 0⟩ + ⟨0, p⟩ := by
    ext <;> simp
  rw [heq]
  exact D1.add_mem (D1.add_mem (hvec_mem v) (hZ_mem c)) (hinr_mem p)

end SharedHelpers

end Papers.arxiv_2407_05581
