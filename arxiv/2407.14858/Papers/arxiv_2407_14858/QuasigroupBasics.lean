module

public import PaperLib.Algebra.TQuasigroup.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Quasigroups, Parastrophes, Translations, Orthogonality, and $T$-Quasigroups

Formalizes the foundational definitions, Table 1 of parastrophe translations, parastrophe
formulas for $T$-quasigroups, $n$-ary linear and medial quasigroups, and Toyoda's inverse
theorem from Section 1 of Malyutina, Popov, and Shcherbacov (`arXiv:2407.14858v1`).

## Main declarations

- `IsBinaryQuasigroup`, `ofIsBinaryQuasigroup`, `isBinaryQuasigroup_iff_birkhoff`: binary
  quasigroups via unique solvability and equivalence with `Quasigroup` and Birkhoff's six
  equational identities.
- `IsNAryQuasigroup`, `isNAryQuasigroup_two_iff`: $n$-ary quasigroups and binary specialization.
- `IsOrthogonalBinary`, `orthogonalBinaryPerm`, `IsOrthogonalNAry`, `orthogonalNAryEquivPerm`,
  `card_orthogonalNAry`: orthogonality of binary and $n$-ary groupoids, induced permutations on
  $Q^n$, and the $(|Q|^n)!$ count on finite carriers.
- `NAryIsotopy`, `IsNAryIsotopic`, `IsNAryAutotopy`, `IsQuasiautomorphism`, `IsNAryIsomorphic`,
  `IsNAryAutomorphism`: isotopies, autotopies, quasiautomorphisms, isomorphisms, and automorphisms.
- `naryLinearOp`, `isNAryQuasigroup_naryLinearOp`, `IsNAryMedial`,
  `isNAryMedial_naryLinearOp_of_commute`, `toyoda_inverse_theorem`, `groupAffineQuasigroup`:
  $n$-ary $T$-quasigroups, mediality, Toyoda's inverse theorem, and affine quasigroups over
  arbitrary (possibly non-abelian) groups.
- `ParastropheTag`, `parastropheOp`, `parastropheQuasigroup`, `tQuasigroup_parastrophe_p12`,
  `tQuasigroup_parastrophe_p13`, `tQuasigroup_parastrophe_p23`, `tQuasigroup_parastrophe_p123`,
  `tQuasigroup_parastrophe_p132`: the six parastrophes of a quasigroup and explicit formulas
  for $T$-quasigroups.
- `TranslationKind`, `middleMulPerm`, `translationPerm`, `table1_parastrophe_translations`:
  left, right, and middle translations and all 36 translation identities of Table 1.

## Source correspondence

`main.tex` (`arXiv:2407.14858v1`):
- Definition 1.1 (`main.tex:63-66`), Definition 1.2 (`main.tex:68-85`): `IsOrthogonalBinary`,
  `orthogonalBinaryPerm`, `IsOrthogonalNAry`, `orthogonalNAryEquivPerm`, `card_orthogonalNAry`.
- Definition 1.3 (`main.tex:87-89`), Definition 1.4 (`main.tex:91-101`): `IsBinaryQuasigroup`,
  `ofIsBinaryQuasigroup`, `isBinaryQuasigroup_iff_birkhoff`.
- Definition 1.5 (`main.tex:103-113`), Definition 1.6 (`main.tex:114-117`), Table 1
  (`\label{tab:table1}`, `main.tex:120-140`): `ParastropheTag`, `parastropheOp`,
  `parastropheQuasigroup`, `TranslationKind`, `middleMulPerm`, `translationPerm`,
  `table1_parastrophe_translations`.
- Definition 1.7 (`main.tex:141-144`), Definition 1.8 (`main.tex:146-158`): `IsNAryQuasigroup`,
  `isNAryQuasigroup_two_iff`, `NAryIsotopy`, `IsNAryIsotopic`, `IsNAryAutotopy`,
  `IsQuasiautomorphism`, `IsNAryIsomorphic`, `IsNAryAutomorphism`.
- Definition 1.9 (`main.tex:160-167`), Definition 1.10 (`main.tex:169-185`), Definition 1.11
  (`main.tex:187-191`), Theorem 1.3 (`main.tex:241-244`): `naryLinearOp`,
  `isNAryQuasigroup_naryLinearOp`, `IsNAryMedial`, `isNAryMedial_naryLinearOp_of_commute`,
  `toyoda_inverse_theorem`.
- Parastrophe formulas (`main.tex:209-217`): `tQuasigroup_parastrophe_p12`,
  `tQuasigroup_parastrophe_p13`, `tQuasigroup_parastrophe_p23`, `tQuasigroup_parastrophe_p123`,
  `tQuasigroup_parastrophe_p132`.
- Remark 3.1 (`main.tex:654-660`): `groupAffineQuasigroup`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_14858

open scoped Nat

/-! ### Binary and $n$-Ary Quasigroups and Birkhoff's Characterization -/

section QuasigroupDefs

variable {Q : Type*}

/-- A binary operation `A : Q → Q → Q` defines a **binary quasigroup** if for all `a, b : Q`,
both equations `A x a = b` and `A a x = b` have unique solutions. -/
def IsBinaryQuasigroup (A : Q → Q → Q) : Prop :=
  (∀ a b : Q, ∃! x : Q, A x a = b) ∧ (∀ a b : Q, ∃! x : Q, A a x = b)

/-- Definitional unfolding of `IsBinaryQuasigroup`. -/
theorem isBinaryQuasigroup_def (A : Q → Q → Q) :
    IsBinaryQuasigroup A =
      ((∀ a b : Q, ∃! x : Q, A x a = b) ∧ (∀ a b : Q, ∃! x : Q, A a x = b)) :=
  rfl

/-- Equational characterization of `IsBinaryQuasigroup`. -/
@[simp, grind =]
theorem isBinaryQuasigroup_iff (A : Q → Q → Q) :
    IsBinaryQuasigroup A ↔
      (∀ a b : Q, ∃! x : Q, A x a = b) ∧ (∀ a b : Q, ∃! x : Q, A a x = b) :=
  Iff.rfl

/-- Construct a `Quasigroup Q` structure with multiplication `A` from `IsBinaryQuasigroup A`. -/
@[instance_reducible]
noncomputable def ofIsBinaryQuasigroup {A : Q → Q → Q} (h : IsBinaryQuasigroup A) :
    Quasigroup Q :=
  @Quasigroup.ofLeftRight Q ⟨A⟩ h.2 h.1

/-- Multiplication in `ofIsBinaryQuasigroup h` agrees with `A`. -/
@[simp]
theorem ofIsBinaryQuasigroup_mul {A : Q → Q → Q} (h : IsBinaryQuasigroup A) (x y : Q) :
    @HMul.hMul Q Q Q (@instHMul Q (ofIsBinaryQuasigroup h).toMul) x y = A x y :=
  rfl

/-- Every `Quasigroup` satisfies `IsBinaryQuasigroup` for its multiplication. -/
theorem isBinaryQuasigroup_of_quasigroup [Quasigroup Q] :
    IsBinaryQuasigroup (fun x y : Q ↦ x * y) :=
  ⟨Quasigroup.isRightQuasigroup, Quasigroup.isLeftQuasigroup⟩

/-- Equivalence between `IsBinaryQuasigroup A` and the existence of left and right divisions
satisfying Birkhoff's six equational quasigroup identities. -/
theorem isBinaryQuasigroup_iff_birkhoff (A : Q → Q → Q) :
    IsBinaryQuasigroup A ↔
      ∃ ldiv rdiv : Q → Q → Q, @Quasigroup.IsBirkhoffEquational Q ⟨A⟩ ldiv rdiv := by
  constructor
  · intro h
    let q := ofIsBinaryQuasigroup h
    exact ⟨@Quasigroup.ldiv Q q, @Quasigroup.rdiv Q q, @Quasigroup.isBirkhoffEquational Q q⟩
  · rintro ⟨ldiv, rdiv, hb⟩
    let q := @Quasigroup.ofBirkhoff Q ⟨A⟩ ldiv rdiv hb
    exact ⟨@Quasigroup.isRightQuasigroup Q q, @Quasigroup.isLeftQuasigroup Q q⟩

/-- An $n$-ary operation `f : (Fin n → Q) → Q` defines an **$n$-ary quasigroup** if fixing any
$n - 1$ coordinates and the output uniquely determines the remaining coordinate. -/
def IsNAryQuasigroup {n : ℕ} (f : (Fin n → Q) → Q) : Prop :=
  ∀ (i : Fin n) (x : Fin n → Q) (b : Q), ∃! y : Q, f (Function.update x i y) = b

/-- Definitional unfolding of `IsNAryQuasigroup`. -/
theorem isNAryQuasigroup_def {n : ℕ} (f : (Fin n → Q) → Q) :
    IsNAryQuasigroup f =
      ∀ (i : Fin n) (x : Fin n → Q) (b : Q), ∃! y : Q, f (Function.update x i y) = b :=
  rfl

/-- Equational characterization of `IsNAryQuasigroup`. -/
@[simp, grind =]
theorem isNAryQuasigroup_iff {n : ℕ} (f : (Fin n → Q) → Q) :
    IsNAryQuasigroup f ↔
      ∀ (i : Fin n) (x : Fin n → Q) (b : Q), ∃! y : Q, f (Function.update x i y) = b :=
  Iff.rfl

/-- A binary operation `f : (Fin 2 → Q) → Q` is a 2-ary quasigroup if and only if
`(x, y) ↦ f ![x, y]` is a binary quasigroup. -/
theorem isNAryQuasigroup_two_iff (f : (Fin 2 → Q) → Q) :
    IsNAryQuasigroup f ↔ IsBinaryQuasigroup (fun x y : Q ↦ f ![x, y]) := by
  constructor
  · intro hf
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
    · have hupd : ∀ y : Q, Function.update (![a, a] : Fin 2 → Q) 0 y = ![y, a] := fun y ↦ by
        ext j; fin_cases j <;> simp
      simpa [hupd] using hf 0 ![a, a] b
    · have hupd : ∀ y : Q, Function.update (![a, a] : Fin 2 → Q) 1 y = ![a, y] := fun y ↦ by
        ext j; fin_cases j <;> simp
      simpa [hupd] using hf 1 ![a, a] b
  · rintro ⟨hR, hL⟩ i x b
    fin_cases i
    · have hupd : ∀ y : Q, Function.update x 0 y = ![y, x 1] := fun y ↦ by
        ext j; fin_cases j <;> simp
      simpa [hupd] using hR (x 1) b
    · have hupd : ∀ y : Q, Function.update x 1 y = ![x 0, y] := fun y ↦ by
        ext j; fin_cases j <;> simp
      simpa [hupd] using hL (x 0) b

end QuasigroupDefs

/-! ### Orthogonality of Binary and $n$-Ary Operations -/

section Orthogonality

variable {Q : Type*}

/-- Two binary operations `A, B : Q → Q → Q` on `Q` are **orthogonal** (`A ⊥ B`) if for every
pair `(a, b) : Q × Q`, the system `A x y = a`, `B x y = b` has a unique solution `(x, y)`. -/
def IsOrthogonalBinary (A B : Q → Q → Q) : Prop :=
  ∀ a b : Q, ∃! p : Q × Q, A p.1 p.2 = a ∧ B p.1 p.2 = b

/-- Definitional unfolding of `IsOrthogonalBinary`. -/
theorem isOrthogonalBinary_def (A B : Q → Q → Q) :
    IsOrthogonalBinary A B =
      (∀ a b : Q, ∃! p : Q × Q, A p.1 p.2 = a ∧ B p.1 p.2 = b) :=
  rfl

/-- Binary orthogonality `IsOrthogonalBinary A B` holds if and only if the pairing map
`(x, y) ↦ (A x y, B x y)` is a bijection on `Q × Q`. -/
theorem isOrthogonalBinary_iff_bijective (A B : Q → Q → Q) :
    IsOrthogonalBinary A B ↔ Function.Bijective (fun p : Q × Q ↦ (A p.1 p.2, B p.1 p.2)) := by
  rw [Function.bijective_iff_existsUnique]
  constructor
  · intro h ⟨a, b⟩
    obtain ⟨p, hp, huniq⟩ := h a b
    exact ⟨p, Prod.ext hp.1 hp.2, fun q hq ↦ huniq q ⟨congrArg Prod.fst hq, congrArg Prod.snd hq⟩⟩
  · intro h a b
    obtain ⟨p, hp, huniq⟩ := h (a, b)
    exact ⟨p, ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩,
      fun q hq ↦ huniq q (Prod.ext hq.1 hq.2)⟩

/-- Orthogonality of binary operations is symmetric. -/
theorem isOrthogonalBinary_symm {A B : Q → Q → Q} :
    IsOrthogonalBinary A B ↔ IsOrthogonalBinary B A := by
  simp only [isOrthogonalBinary_def, and_comm]
  exact ⟨fun h a b ↦ h b a, fun h a b ↦ h b a⟩

/-- The permutation of `Q × Q` induced by an orthogonal pair of binary operations `A, B`. -/
noncomputable def orthogonalBinaryPerm {A B : Q → Q → Q} (h : IsOrthogonalBinary A B) :
    Equiv.Perm (Q × Q) :=
  Equiv.ofBijective (fun p : Q × Q ↦ (A p.1 p.2, B p.1 p.2))
    ((isOrthogonalBinary_iff_bijective A B).mp h)

@[simp]
theorem orthogonalBinaryPerm_apply {A B : Q → Q → Q} (h : IsOrthogonalBinary A B) (p : Q × Q) :
    orthogonalBinaryPerm h p = (A p.1 p.2, B p.1 p.2) :=
  rfl

/-- An $n$-tuple of $n$-ary operations `A : Fin n → (Fin n → Q) → Q` is **orthogonal** if for
every `a : Fin n → Q`, the system `A i x = a i` (`i : Fin n`) has a unique solution `x`. -/
def IsOrthogonalNAry {n : ℕ} (A : Fin n → (Fin n → Q) → Q) : Prop :=
  ∀ a : Fin n → Q, ∃! x : Fin n → Q, ∀ i : Fin n, A i x = a i

/-- Definitional unfolding of `IsOrthogonalNAry`. -/
theorem isOrthogonalNAry_def {n : ℕ} (A : Fin n → (Fin n → Q) → Q) :
    IsOrthogonalNAry A = (∀ a : Fin n → Q, ∃! x : Fin n → Q, ∀ i : Fin n, A i x = a i) :=
  rfl

/-- Orthogonality of an $n$-tuple of $n$-ary operations holds if and only if the evaluation map
`x ↦ (fun i ↦ A i x)` is a bijection on `Fin n → Q`. -/
theorem isOrthogonalNAry_iff_bijective {n : ℕ} (A : Fin n → (Fin n → Q) → Q) :
    IsOrthogonalNAry A ↔ Function.Bijective (fun x : Fin n → Q ↦ fun i : Fin n ↦ A i x) := by
  rw [Function.bijective_iff_existsUnique]
  constructor
  · intro h a
    obtain ⟨x, hx, huniq⟩ := h a
    exact ⟨x, funext hx, fun y hy ↦ huniq y (fun i ↦ congrFun hy i)⟩
  · intro h a
    obtain ⟨x, hx, huniq⟩ := h a
    exact ⟨x, fun i ↦ congrFun hx i, fun y hy ↦ huniq y (funext hy)⟩

/-- Bijection between orthogonal systems of $n$ $n$-ary operations on `Q` and permutations of
`Fin n → Q`. -/
noncomputable def orthogonalNAryEquivPerm (n : ℕ) (Q : Type*) :
    {A : Fin n → (Fin n → Q) → Q // IsOrthogonalNAry A} ≃ Equiv.Perm (Fin n → Q) where
  toFun s := Equiv.ofBijective (fun x i ↦ s.1 i x) ((isOrthogonalNAry_iff_bijective s.1).mp s.2)
  invFun π := ⟨fun i x ↦ π x i, (isOrthogonalNAry_iff_bijective _).mpr π.bijective⟩
  left_inv s := by
    ext i x
    rfl
  right_inv π := by
    ext x i
    rfl

/-- For a finite carrier `Q` of cardinality `q`, there are `(q ^ n)!` orthogonal systems of $n$
$n$-ary operations on `Q`. -/
theorem card_orthogonalNAry (n : ℕ) (Q : Type*) [Fintype Q]
    [Fintype {A : Fin n → (Fin n → Q) → Q // IsOrthogonalNAry A}] :
    Fintype.card {A : Fin n → (Fin n → Q) → Q // IsOrthogonalNAry A} =
      (Fintype.card Q ^ n)! := by
  classical
  rw [@Fintype.card_congr _ _ _ inferInstance (orthogonalNAryEquivPerm n Q), Fintype.card_perm,
    Fintype.card_fun, Fintype.card_fin]

end Orthogonality

/-! ### Isotopies, Autotopies, Quasiautomorphisms, Isomorphisms, and Automorphisms -/

section Isotopy

/-- An isotopy `T = (μ₁, ..., μₙ; μ)` of $n$-ary operations on `Q`. -/
structure NAryIsotopy (n : ℕ) (Q : Type*) where
  /-- Component permutations `μ₁, ..., μₙ` acting on the $n$ arguments. -/
  comp : Fin n → Equiv.Perm Q
  /-- Outer permutation `μ` acting on the output. -/
  out : Equiv.Perm Q

/-- Action of an isotopy `T` on an $n$-ary operation `g`:
`(T · g)(x₁, ..., xₙ) = μ⁻¹ (g (μ₁ x₁, ..., μₙ xₙ))`. -/
def applyIsotopy {n : ℕ} {Q : Type*} (T : NAryIsotopy n Q) (g : (Fin n → Q) → Q)
    (x : Fin n → Q) : Q :=
  T.out.symm (g (fun i ↦ T.comp i (x i)))

/-- Definitional unfolding of `applyIsotopy`. -/
theorem applyIsotopy_def {n : ℕ} {Q : Type*} (T : NAryIsotopy n Q) (g : (Fin n → Q) → Q)
    (x : Fin n → Q) :
    applyIsotopy T g x = T.out.symm (g (fun i ↦ T.comp i (x i))) :=
  rfl

/-- Two $n$-ary operations `f` and `g` on `Q` are **isotopic** if `f = applyIsotopy T g` for
some isotopy `T`. -/
def IsNAryIsotopic {n : ℕ} {Q : Type*} (f g : (Fin n → Q) → Q) : Prop :=
  ∃ T : NAryIsotopy n Q, f = applyIsotopy T g

/-- An isotopy `T` is an **autotopy** of `f` if `f = applyIsotopy T f`. -/
def IsNAryAutotopy {n : ℕ} {Q : Type*} (T : NAryIsotopy n Q) (f : (Fin n → Q) → Q) : Prop :=
  f = applyIsotopy T f

/-- A permutation `μ : Equiv.Perm Q` is a **quasiautomorphism** of `f` if it is the outer
component of some autotopy of `f`. -/
def IsQuasiautomorphism {n : ℕ} {Q : Type*} (μ : Equiv.Perm Q) (f : (Fin n → Q) → Q) : Prop :=
  ∃ comp : Fin n → Equiv.Perm Q, IsNAryAutotopy ⟨comp, μ⟩ f

/-- Two $n$-ary operations `f` and `g` on `Q` are **isomorphic** if they are isotopic via an
isotopy `(μ, ..., μ; μ)` with equal components. -/
def IsNAryIsomorphic {n : ℕ} {Q : Type*} (f g : (Fin n → Q) → Q) : Prop :=
  ∃ μ : Equiv.Perm Q, f = applyIsotopy ⟨fun _ ↦ μ, μ⟩ g

/-- A permutation `μ : Equiv.Perm Q` is an **automorphism** of `f` if `(μ, ..., μ; μ)` is an
autotopy of `f`. -/
def IsNAryAutomorphism {n : ℕ} {Q : Type*} (μ : Equiv.Perm Q) (f : (Fin n → Q) → Q) : Prop :=
  f = applyIsotopy ⟨fun _ ↦ μ, μ⟩ f

end Isotopy

/-! ### $n$-Ary $T$-Quasigroups, Mediality, and Toyoda's Inverse Theorem -/

section LinearAndMedial

/-- The $n$-ary affine operation `f(x₁, ..., xₙ) = ∑ i, αᵢ(xᵢ) + a` over an additive
commutative group `(Q, +)` with automorphisms `α : Fin n → Q ≃+ Q` and shift `a : Q`. -/
def naryLinearOp {n : ℕ} {Q : Type*} [AddCommGroup Q] (α : Fin n → Q ≃+ Q) (a : Q)
    (x : Fin n → Q) : Q :=
  (∑ i : Fin n, α i (x i)) + a

/-- Definitional unfolding of `naryLinearOp`. -/
theorem naryLinearOp_def {n : ℕ} {Q : Type*} [AddCommGroup Q] (α : Fin n → Q ≃+ Q) (a : Q)
    (x : Fin n → Q) :
    naryLinearOp α a x = (∑ i : Fin n, α i (x i)) + a :=
  rfl

/-- Every $n$-ary linear operation over an abelian group is an $n$-ary quasigroup (Definition 1.9
and Definition 1.10). -/
theorem isNAryQuasigroup_naryLinearOp {n : ℕ} {Q : Type*} [AddCommGroup Q]
    (α : Fin n → Q ≃+ Q) (a : Q) :
    IsNAryQuasigroup (naryLinearOp α a) := by
  intro i x b
  let rest : Q := ∑ j ∈ Finset.univ.erase i, α j (x j)
  have hsum : ∀ y : Q, naryLinearOp α a (Function.update x i y) = α i y + rest + a := by
    intro y
    rw [naryLinearOp_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    have hrest :
        ∑ j ∈ Finset.univ.erase i, α j (Function.update x i y j) = rest := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, add_assoc]
  refine ⟨(α i).symm (b - a - rest), ?_, ?_⟩
  · dsimp only
    rw [hsum, (α i).apply_symm_apply]
    abel
  · intro y hy
    rw [hsum] at hy
    apply (α i).injective
    rw [(α i).apply_symm_apply]
    calc α i y = (α i y + rest + a) - a - rest := by abel
      _ = b - a - rest := by rw [hy]

/-- An $n$-ary operation `f` satisfies the **$n$-ary medial identity** (Definition 1.10) if
evaluating `f` across rows and then columns agrees with evaluating `f` across columns and then
rows for every `n × n` matrix `X : Fin n → Fin n → Q`. -/
def IsNAryMedial {n : ℕ} {Q : Type*} (f : (Fin n → Q) → Q) : Prop :=
  ∀ X : Fin n → Fin n → Q, f (fun i ↦ f (X i)) = f (fun j ↦ f (fun i ↦ X i j))

/-- Definitional unfolding of `IsNAryMedial`. -/
theorem isNAryMedial_def {n : ℕ} {Q : Type*} (f : (Fin n → Q) → Q) :
    IsNAryMedial f =
      ∀ X : Fin n → Fin n → Q, f (fun i ↦ f (X i)) = f (fun j ↦ f (fun i ↦ X i j)) :=
  rfl

/-- If the automorphisms `α₁, ..., αₙ` pairwise commute, then the $n$-ary $T$-quasigroup
`naryLinearOp α a` is $n$-ary medial. -/
theorem isNAryMedial_naryLinearOp_of_commute {n : ℕ} {Q : Type*} [AddCommGroup Q]
    (α : Fin n → Q ≃+ Q) (a : Q) (hcomm : ∀ i j : Fin n, ∀ x : Q, α i (α j x) = α j (α i x)) :
    IsNAryMedial (naryLinearOp α a) := by
  intro X
  simp only [naryLinearOp_def, map_add, map_sum, Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, α i (α j (X i j))) =
        ∑ j : Fin n, ∑ i : Fin n, α j (α i (X i j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hcomm i j (X i j)
  rw [hswap]

/-- **Toyoda's inverse theorem** (Theorem 1.3): if `(Q, +)` is an abelian group, `φ, ψ : Q ≃+ Q`
commute pointwise, and `c : Q`, then `TQuasigroup φ ψ c` is a medial quasigroup. -/
theorem toyoda_inverse_theorem {Q : Type*} [AddCommGroup Q] (φ ψ : Q ≃+ Q) (c : Q)
    (hcomm : ∀ x : Q, φ (ψ x) = ψ (φ x)) :
    Quasigroup.IsMedial (TQuasigroup φ ψ c) :=
  (TQuasigroup.isMedial_tQuasigroup_iff).mpr hcomm

/-- Remark 3.1: over an arbitrary (possibly non-abelian) group `(G, *)`, any pair of
multiplicative automorphisms `φ, ψ : G ≃* G` and element `c : G` define a `Quasigroup`
operation `x ∘ y = φ x * ψ y * c`. -/
@[instance_reducible]
def groupAffineQuasigroup {G : Type*} [Group G] (φ ψ : G ≃* G) (c : G) : Quasigroup G where
  mul x y := φ x * ψ y * c
  ldiv x z := ψ.symm ((φ x)⁻¹ * (z * c⁻¹))
  rdiv z y := φ.symm ((z * c⁻¹) * (ψ y)⁻¹)
  mul_ldiv_cancel x z := by
    change φ x * ψ (ψ.symm ((φ x)⁻¹ * (z * c⁻¹))) * c = z
    rw [ψ.apply_symm_apply, ← mul_assoc (φ x), mul_inv_cancel, one_mul, inv_mul_cancel_right]
  ldiv_mul_cancel x y := by
    change ψ.symm ((φ x)⁻¹ * ((φ x * ψ y * c) * c⁻¹)) = y
    rw [mul_inv_cancel_right, inv_mul_cancel_left, ψ.symm_apply_apply]
  rdiv_mul_cancel z y := by
    change φ (φ.symm ((z * c⁻¹) * (ψ y)⁻¹)) * ψ y * c = z
    rw [φ.apply_symm_apply, inv_mul_cancel_right, inv_mul_cancel_right]
  mul_rdiv_cancel x y := by
    change φ.symm (((φ x * ψ y * c) * c⁻¹) * (ψ y)⁻¹) = x
    rw [mul_inv_cancel_right, mul_inv_cancel_right, φ.symm_apply_apply]

end LinearAndMedial

/-! ### The Six Parastrophes of a Quasigroup and Table 1 of Translations -/

section Parastrophes

/-- Index tag for the six parastrophes `ϵ, (12), (13), (23), (123), (132)` of a binary
quasigroup (Definition 1.5). -/
inductive ParastropheTag where
  | eps
  | p12
  | p13
  | p23
  | p123
  | p132
  deriving DecidableEq, Repr

/-- The six parastrophe binary operations of a quasigroup `(Q, *)` (Definition 1.5):
- `eps`: `A(x, y) = x * y`
- `p12`: `A^{(12)}(x, y) = y * x`
- `p13`: `A^{(13)}(x, y) = rdiv x y` (`A(A^{(13)}(x, y), y) = x`)
- `p23`: `A^{(23)}(x, y) = ldiv x y` (`A(x, A^{(23)}(x, y)) = y`)
- `p123`: `A^{(123)}(x, y) = rdiv y x` (`A(A^{(123)}(x, y), x) = y`)
- `p132`: `A^{(132)}(x, y) = ldiv y x` (`A(y, A^{(132)}(x, y)) = x`) -/
def parastropheOp {Q : Type*} [Quasigroup Q] : ParastropheTag → Q → Q → Q
  | .eps, x, y => x * y
  | .p12, x, y => y * x
  | .p13, x, y => Quasigroup.rdiv x y
  | .p23, x, y => Quasigroup.ldiv x y
  | .p123, x, y => Quasigroup.rdiv y x
  | .p132, x, y => Quasigroup.ldiv y x

@[simp] theorem parastropheOp_eps {Q : Type*} [Quasigroup Q] (x y : Q) :
    parastropheOp .eps x y = x * y := rfl

@[simp] theorem parastropheOp_p12 {Q : Type*} [Quasigroup Q] (x y : Q) :
    parastropheOp .p12 x y = y * x := rfl

@[simp] theorem parastropheOp_p13 {Q : Type*} [Quasigroup Q] (x y : Q) :
    parastropheOp .p13 x y = Quasigroup.rdiv x y := rfl

@[simp] theorem parastropheOp_p23 {Q : Type*} [Quasigroup Q] (x y : Q) :
    parastropheOp .p23 x y = Quasigroup.ldiv x y := rfl

@[simp] theorem parastropheOp_p123 {Q : Type*} [Quasigroup Q] (x y : Q) :
    parastropheOp .p123 x y = Quasigroup.rdiv y x := rfl

@[simp] theorem parastropheOp_p132 {Q : Type*} [Quasigroup Q] (x y : Q) :
    parastropheOp .p132 x y = Quasigroup.ldiv y x := rfl

/-- Every parastrophe of a `Quasigroup Q` carries a canonical `Quasigroup Q` structure with
multiplication `parastropheOp σ`. -/
@[instance_reducible]
def parastropheQuasigroup {Q : Type*} [q : Quasigroup Q] : ParastropheTag → Quasigroup Q
  | .eps => q
  | .p12 =>
      { mul := fun x y ↦ y * x
        ldiv := fun x y ↦ Quasigroup.rdiv y x
        rdiv := fun x y ↦ Quasigroup.ldiv y x
        mul_ldiv_cancel := fun x y ↦ Quasigroup.rdiv_mul_cancel y x
        ldiv_mul_cancel := fun x y ↦ Quasigroup.mul_rdiv_cancel y x
        rdiv_mul_cancel := fun x y ↦ Quasigroup.mul_ldiv_cancel y x
        mul_rdiv_cancel := fun x y ↦ Quasigroup.ldiv_mul_cancel y x }
  | .p13 =>
      { mul := fun x y ↦ Quasigroup.rdiv x y
        ldiv := fun x y ↦ Quasigroup.ldiv y x
        rdiv := fun x y ↦ x * y
        mul_ldiv_cancel := fun x y ↦
          Quasigroup.rdiv_eq_iff.mpr (Quasigroup.mul_ldiv_cancel y x)
        ldiv_mul_cancel := fun x y ↦
          Quasigroup.ldiv_eq_iff.mpr (Quasigroup.rdiv_mul_cancel x y)
        rdiv_mul_cancel := fun x y ↦ Quasigroup.mul_rdiv_cancel x y
        mul_rdiv_cancel := fun x y ↦ Quasigroup.rdiv_mul_cancel x y }
  | .p23 =>
      { mul := fun x y ↦ Quasigroup.ldiv x y
        ldiv := fun x y ↦ x * y
        rdiv := fun x y ↦ Quasigroup.rdiv y x
        mul_ldiv_cancel := fun x y ↦ Quasigroup.ldiv_mul_cancel x y
        ldiv_mul_cancel := fun x y ↦ Quasigroup.mul_ldiv_cancel x y
        rdiv_mul_cancel := fun x y ↦
          Quasigroup.ldiv_eq_iff.mpr (Quasigroup.rdiv_mul_cancel y x)
        mul_rdiv_cancel := fun x y ↦
          Quasigroup.rdiv_eq_iff.mpr (Quasigroup.mul_ldiv_cancel x y) }
  | .p123 =>
      { mul := fun x y ↦ Quasigroup.rdiv y x
        ldiv := fun x y ↦ y * x
        rdiv := fun x y ↦ Quasigroup.ldiv x y
        mul_ldiv_cancel := fun x y ↦ Quasigroup.mul_rdiv_cancel y x
        ldiv_mul_cancel := fun x y ↦ Quasigroup.rdiv_mul_cancel y x
        rdiv_mul_cancel := fun x y ↦
          Quasigroup.rdiv_eq_iff.mpr (Quasigroup.mul_ldiv_cancel x y)
        mul_rdiv_cancel := fun x y ↦
          Quasigroup.ldiv_eq_iff.mpr (Quasigroup.rdiv_mul_cancel y x) }
  | .p132 =>
      { mul := fun x y ↦ Quasigroup.ldiv y x
        ldiv := fun x y ↦ Quasigroup.rdiv x y
        rdiv := fun x y ↦ y * x
        mul_ldiv_cancel := fun x y ↦
          Quasigroup.ldiv_eq_iff.mpr (Quasigroup.rdiv_mul_cancel x y)
        ldiv_mul_cancel := fun x y ↦
          Quasigroup.rdiv_eq_iff.mpr (Quasigroup.mul_ldiv_cancel y x)
        rdiv_mul_cancel := fun x y ↦ Quasigroup.ldiv_mul_cancel y x
        mul_rdiv_cancel := fun x y ↦ Quasigroup.mul_ldiv_cancel y x }

/-- Multiplication in `parastropheQuasigroup σ` agrees with `parastropheOp σ`. -/
@[simp]
theorem parastropheQuasigroup_mul {Q : Type*} [Quasigroup Q] (σ : ParastropheTag) (x y : Q) :
    @HMul.hMul Q Q Q (@instHMul Q (parastropheQuasigroup σ).toMul) x y = parastropheOp σ x y := by
  cases σ <;> rfl

section TQuasigroupParastrophes

variable {Q : Type*} [AddCommGroup Q] (φ ψ : Q ≃+ Q) (c : Q)

/-- Explicit formula for the `(12)`-parastrophe of `TQuasigroup φ ψ c`:
`x ·^{(12)} y = ψ x + φ y + c`. -/
theorem tQuasigroup_parastrophe_p12 (x y : TQuasigroup φ ψ c) :
    (parastropheOp .p12 x y).val = ψ x.val + φ y.val + c := by
  simp only [parastropheOp_p12, TQuasigroup.val_mul]
  abel

/-- Explicit formula for the `(13)`-parastrophe of `TQuasigroup φ ψ c`:
`x ·^{(13)} y = φ⁻¹ x - φ⁻¹ (ψ y) - φ⁻¹ c`. -/
theorem tQuasigroup_parastrophe_p13 (x y : TQuasigroup φ ψ c) :
    (parastropheOp .p13 x y).val = φ.symm x.val - φ.symm (ψ y.val) - φ.symm c := by
  simp only [parastropheOp_p13, TQuasigroup.val_rdiv, map_sub]

/-- Explicit formula for the `(23)`-parastrophe of `TQuasigroup φ ψ c`:
`x ·^{(23)} y = -ψ⁻¹ (φ x) + ψ⁻¹ y - ψ⁻¹ c`. -/
theorem tQuasigroup_parastrophe_p23 (x y : TQuasigroup φ ψ c) :
    (parastropheOp .p23 x y).val = -ψ.symm (φ x.val) + ψ.symm y.val - ψ.symm c := by
  simp only [parastropheOp_p23, TQuasigroup.val_ldiv, map_sub]
  abel

/-- Explicit formula for the `(123)`-parastrophe of `TQuasigroup φ ψ c`:
`x ·^{(123)} y = -φ⁻¹ (ψ x) + φ⁻¹ y - φ⁻¹ c`. -/
theorem tQuasigroup_parastrophe_p123 (x y : TQuasigroup φ ψ c) :
    (parastropheOp .p123 x y).val = -φ.symm (ψ x.val) + φ.symm y.val - φ.symm c := by
  simp only [parastropheOp_p123, TQuasigroup.val_rdiv, map_sub]
  abel

/-- Explicit formula for the `(132)`-parastrophe of `TQuasigroup φ ψ c`:
`x ·^{(132)} y = ψ⁻¹ x - ψ⁻¹ (φ y) - ψ⁻¹ c`. -/
theorem tQuasigroup_parastrophe_p132 (x y : TQuasigroup φ ψ c) :
    (parastropheOp .p132 x y).val = ψ.symm x.val - ψ.symm (φ y.val) - ψ.symm c := by
  simp only [parastropheOp_p132, TQuasigroup.val_ldiv, map_sub]

end TQuasigroupParastrophes

/-! #### Translations and Table 1 -/

/-- The three kinds of quasigroup translations (Definition 1.6): left `L_a`, right `R_a`, and
middle `P_a`. -/
inductive TranslationKind where
  | left
  | right
  | middle
  deriving DecidableEq, Repr

/-- The middle translation `P_a` of a quasigroup `(Q, *)` at `a : Q`, characterized by
`x * P_a x = a` (so `P_a x = ldiv x a` and `P_a⁻¹ y = rdiv a y`). -/
def middleMulPerm {Q : Type*} [Quasigroup Q] (a : Q) : Equiv.Perm Q where
  toFun x := Quasigroup.ldiv x a
  invFun y := Quasigroup.rdiv a y
  left_inv x := Quasigroup.rdiv_eq_iff.mpr (Quasigroup.mul_ldiv_cancel x a)
  right_inv y := Quasigroup.ldiv_eq_iff.mpr (Quasigroup.rdiv_mul_cancel a y)

@[simp]
theorem middleMulPerm_apply {Q : Type*} [Quasigroup Q] (a x : Q) :
    middleMulPerm a x = Quasigroup.ldiv x a :=
  rfl

@[simp]
theorem middleMulPerm_symm_apply {Q : Type*} [Quasigroup Q] (a y : Q) :
    (middleMulPerm a).symm y = Quasigroup.rdiv a y :=
  rfl

/-- Translation permutation of kind `kind` at leader `a` in a quasigroup `(Q, *)`. -/
def translationPerm {Q : Type*} [Quasigroup Q] : TranslationKind → Q → Equiv.Perm Q
  | .left, a => Quasigroup.leftMulPerm a
  | .right, a => Quasigroup.rightMulPerm a
  | .middle, a => middleMulPerm a

@[simp]
theorem translationPerm_left {Q : Type*} [Quasigroup Q] (a : Q) :
    translationPerm .left a = Quasigroup.leftMulPerm a := rfl

@[simp]
theorem translationPerm_right {Q : Type*} [Quasigroup Q] (a : Q) :
    translationPerm .right a = Quasigroup.rightMulPerm a := rfl

@[simp]
theorem translationPerm_middle {Q : Type*} [Quasigroup Q] (a : Q) :
    translationPerm .middle a = middleMulPerm a := rfl

/-- **Table 1** (`main.tex:122-140`): complete 36-entry correspondence expressing the right,
left, and middle translations (`R`, `L`, `P`) and their inverses (`R⁻¹`, `L⁻¹`, `P⁻¹`) of every
parastrophe `σ ∈ {ϵ, (12), (13), (23), (123), (132)}` in terms of the translations of `(Q, *)`. -/
theorem table1_parastrophe_translations {Q : Type*} [q : Quasigroup Q] (a : Q) :
    -- Column ϵ
    (@translationPerm Q (parastropheQuasigroup .eps) .right a = translationPerm .right a) ∧
    (@translationPerm Q (parastropheQuasigroup .eps) .left a = translationPerm .left a) ∧
    (@translationPerm Q (parastropheQuasigroup .eps) .middle a = translationPerm .middle a) ∧
    ((@translationPerm Q (parastropheQuasigroup .eps) .right a).symm =
      (translationPerm .right a).symm) ∧
    ((@translationPerm Q (parastropheQuasigroup .eps) .left a).symm =
      (translationPerm .left a).symm) ∧
    ((@translationPerm Q (parastropheQuasigroup .eps) .middle a).symm =
      (translationPerm .middle a).symm) ∧
    -- Column (12)
    (@translationPerm Q (parastropheQuasigroup .p12) .right a = translationPerm .left a) ∧
    (@translationPerm Q (parastropheQuasigroup .p12) .left a = translationPerm .right a) ∧
    (@translationPerm Q (parastropheQuasigroup .p12) .middle a =
      (translationPerm .middle a).symm) ∧
    ((@translationPerm Q (parastropheQuasigroup .p12) .right a).symm =
      (translationPerm .left a).symm) ∧
    ((@translationPerm Q (parastropheQuasigroup .p12) .left a).symm =
      (translationPerm .right a).symm) ∧
    ((@translationPerm Q (parastropheQuasigroup .p12) .middle a).symm =
      translationPerm .middle a) ∧
    -- Column (13)
    (@translationPerm Q (parastropheQuasigroup .p13) .right a =
      (translationPerm .right a).symm) ∧
    (@translationPerm Q (parastropheQuasigroup .p13) .left a =
      (translationPerm .middle a).symm) ∧
    (@translationPerm Q (parastropheQuasigroup .p13) .middle a =
      (translationPerm .left a).symm) ∧
    ((@translationPerm Q (parastropheQuasigroup .p13) .right a).symm =
      translationPerm .right a) ∧
    ((@translationPerm Q (parastropheQuasigroup .p13) .left a).symm =
      translationPerm .middle a) ∧
    ((@translationPerm Q (parastropheQuasigroup .p13) .middle a).symm =
      translationPerm .left a) ∧
    -- Column (23)
    (@translationPerm Q (parastropheQuasigroup .p23) .right a = translationPerm .middle a) ∧
    (@translationPerm Q (parastropheQuasigroup .p23) .left a =
      (translationPerm .left a).symm) ∧
    (@translationPerm Q (parastropheQuasigroup .p23) .middle a = translationPerm .right a) ∧
    ((@translationPerm Q (parastropheQuasigroup .p23) .right a).symm =
      (translationPerm .middle a).symm) ∧
    ((@translationPerm Q (parastropheQuasigroup .p23) .left a).symm =
      translationPerm .left a) ∧
    ((@translationPerm Q (parastropheQuasigroup .p23) .middle a).symm =
      (translationPerm .right a).symm) ∧
    -- Column (123)
    (@translationPerm Q (parastropheQuasigroup .p123) .right a =
      (translationPerm .middle a).symm) ∧
    (@translationPerm Q (parastropheQuasigroup .p123) .left a =
      (translationPerm .right a).symm) ∧
    (@translationPerm Q (parastropheQuasigroup .p123) .middle a = translationPerm .left a) ∧
    ((@translationPerm Q (parastropheQuasigroup .p123) .right a).symm =
      translationPerm .middle a) ∧
    ((@translationPerm Q (parastropheQuasigroup .p123) .left a).symm =
      translationPerm .right a) ∧
    ((@translationPerm Q (parastropheQuasigroup .p123) .middle a).symm =
      (translationPerm .left a).symm) ∧
    -- Column (132)
    (@translationPerm Q (parastropheQuasigroup .p132) .right a =
      (translationPerm .left a).symm) ∧
    (@translationPerm Q (parastropheQuasigroup .p132) .left a = translationPerm .middle a) ∧
    (@translationPerm Q (parastropheQuasigroup .p132) .middle a =
      (translationPerm .right a).symm) ∧
    ((@translationPerm Q (parastropheQuasigroup .p132) .right a).symm =
      translationPerm .left a) ∧
    ((@translationPerm Q (parastropheQuasigroup .p132) .left a).symm =
      (translationPerm .middle a).symm) ∧
    ((@translationPerm Q (parastropheQuasigroup .p132) .middle a).symm =
      translationPerm .right a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ext x <;> rfl

end Parastrophes

end Papers.arxiv_2407_14858
