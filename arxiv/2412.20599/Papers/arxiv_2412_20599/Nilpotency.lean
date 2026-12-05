module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bouzid Mosbahi, Ahmed Zahari, "An
   Algorithmic Approach to Inner Derivations of Low-Dimensional Zinbiel Algebras",
   arXiv:2412.20599, https://arxiv.org/abs/2412.20599. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20599.InnerDerivations
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Isomorphisms, Nilpotency, and Dimension Bounds for Finite-Dimensional Zinbiel Algebras

This module defines isomorphisms of Zinbiel algebras (`ZinbielEquiv`), proves isomorphism
invariance of derived subspaces, annihilators, and inner derivation spaces, and establishes
that every nonzero finite-dimensional Zinbiel algebra over a field $K$ has a nontrivial
two-sided annihilator $\mathrm{Ann}(Z) \ne \{0\}$.

As direct consequences, we obtain:
- the general dimension bound $\dim_K \mathrm{Inn}(Z) \le \dim_K A - 1$ for every nonzero
  finite-dimensional Zinbiel algebra (proving Corollary 4.7(2)–(3) unconditionally), and
- vanishing of inner derivations ($\dim_K \mathrm{Inn}(Z) = 0$) for every two-dimensional
  Zinbiel algebra (proving Corollary 4.7(1) and Theorem 4.2 unconditionally).

## Main declarations

- `Papers.arxiv_2412_20599.ZinbielEquiv`:
  isomorphisms between Zinbiel algebras over a commutative semiring.
- `Papers.arxiv_2412_20599.derivedSubspace`:
  the derived subspace $A^2 = \mathrm{span}_R \{x \prec y \mid x, y \in A\}$.
- `Papers.arxiv_2412_20599.ZinbielEquiv.finrank_innerAdSubmodule_eq`:
  isomorphic Zinbiel algebras have equal inner-derivation dimensions.
- `Papers.arxiv_2412_20599.twoSidedAnnihilator_ne_bot`:
  every nonzero finite-dimensional Zinbiel algebra over a field has a nontrivial two-sided
  annihilator.
- `Papers.arxiv_2412_20599.finrank_innerAdSubmodule_le_pred`:
  for any nonzero finite-dimensional Zinbiel algebra $Z$, $\dim_K \mathrm{Inn}(Z) \le \dim_K A - 1$.
- `Papers.arxiv_2412_20599.finrank_innerAdSubmodule_eq_zero_of_finrank_eq_two`:
  every two-dimensional Zinbiel algebra over a field has trivial inner derivations
  $\dim_K \mathrm{Inn}(Z) = 0$.
-/

public section

namespace Papers.arxiv_2412_20599

section Equiv

variable {R A B C : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]
  [AddCommMonoid C] [Module R C]

/-- An isomorphism between two Zinbiel algebras $Z_1$ and $Z_2$ over $R$: an $R$-linear
equivalence preserving the Zinbiel product. -/
structure ZinbielEquiv (Z₁ : ZinbielAlgebra R A) (Z₂ : ZinbielAlgebra R B)
    extends A ≃ₗ[R] B where
  map_prec' : ∀ x y : A, toFun (Z₁.prec x y) = Z₂.prec (toFun x) (toFun y)

instance {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B} :
    EquivLike (ZinbielEquiv Z₁ Z₂) A B where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁
    cases e₂
    congr
    exact DFunLike.coe_injective h

instance {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B} :
    LinearEquivClass (ZinbielEquiv Z₁ Z₂) R A B where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

@[simp] theorem ZinbielEquiv.coe_toLinearEquiv {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) : ⇑e.toLinearEquiv = e := by rfl

@[simp] theorem ZinbielEquiv.map_prec {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) (x y : A) :
    e (Z₁.prec x y) = Z₂.prec (e x) (e y) :=
  e.map_prec' x y

/-- The identity Zinbiel algebra isomorphism. -/
def ZinbielEquiv.refl (Z : ZinbielAlgebra R A) : ZinbielEquiv Z Z where
  toLinearEquiv := LinearEquiv.refl R A
  map_prec' _ _ := rfl

@[simp] theorem ZinbielEquiv.refl_apply (Z : ZinbielAlgebra R A) (x : A) :
    ZinbielEquiv.refl Z x = x := by rfl

/-- The inverse of a Zinbiel algebra isomorphism. -/
def ZinbielEquiv.symm {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) : ZinbielEquiv Z₂ Z₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_prec' x y := by
    apply e.toLinearEquiv.injective
    change e (e.toLinearEquiv.symm (Z₂.prec x y)) =
      e (Z₁.prec (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [e.map_prec]
    simp only [← ZinbielEquiv.coe_toLinearEquiv, LinearEquiv.apply_symm_apply]

@[simp] theorem ZinbielEquiv.symm_apply_apply {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) (x : A) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp] theorem ZinbielEquiv.apply_symm_apply {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) (y : B) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Composition of Zinbiel algebra isomorphisms. -/
def ZinbielEquiv.trans {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    {Z₃ : ZinbielAlgebra R C} (e₁ : ZinbielEquiv Z₁ Z₂) (e₂ : ZinbielEquiv Z₂ Z₃) :
    ZinbielEquiv Z₁ Z₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_prec' x y := by
    change e₂ (e₁ (Z₁.prec x y)) = Z₃.prec (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_prec, e₂.map_prec]

/-- Convert a Zinbiel isomorphism to a `ZinbielHom`. -/
def ZinbielEquiv.toZinbielHom {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) : ZinbielHom Z₁ Z₂ where
  toLinearMap := e.toLinearEquiv.toLinearMap
  map_prec' := e.map_prec'

/-- The derived subspace $A^2 = \mathrm{span}_R \{x \prec y \mid x, y \in A\}$ of a Zinbiel
algebra $Z$. -/
def derivedSubspace (Z : ZinbielAlgebra R A) : Submodule R A :=
  Submodule.span R {z : A | ∃ x y : A, Z.prec x y = z}

theorem derivedSubspace_def (Z : ZinbielAlgebra R A) :
    derivedSubspace Z = Submodule.span R {z : A | ∃ x y : A, Z.prec x y = z} := by rfl

theorem prec_mem_derivedSubspace (Z : ZinbielAlgebra R A) (x y : A) :
    Z.prec x y ∈ derivedSubspace Z :=
  Submodule.subset_span ⟨x, y, rfl⟩

theorem ZinbielEquiv.map_totalMul {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) (x y : A) :
    e (Z₁.totalMul x y) = Z₂.totalMul (e x) (e y) := by
  simp only [ZinbielAlgebra.totalMul_apply, map_add, e.map_prec]

theorem ZinbielEquiv.prec_eq_zero_iff {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) :
    Z₁.prec = 0 ↔ Z₂.prec = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x y
    have h1 := e.map_prec (e.symm x) (e.symm y)
    simp only [h, LinearMap.zero_apply, map_zero, e.apply_symm_apply] at h1
    exact h1.symm
  · ext x y
    apply e.toLinearEquiv.injective
    simp [e.map_prec, h]

theorem ZinbielEquiv.totalMul_eq_zero_iff {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) :
    Z₁.totalMul = 0 ↔ Z₂.totalMul = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x y
    have h1 := e.map_totalMul (e.symm x) (e.symm y)
    simp only [h, LinearMap.zero_apply, map_zero, e.apply_symm_apply] at h1
    exact h1.symm
  · ext x y
    apply e.toLinearEquiv.injective
    rw [ZinbielEquiv.coe_toLinearEquiv, e.map_totalMul, h]
    simp

theorem ZinbielEquiv.isTwoStepNilpotent_iff {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) :
    IsTwoStepNilpotent Z₁ ↔ IsTwoStepNilpotent Z₂ := by
  rw [Papers.arxiv_2412_20599.isTwoStepNilpotent_iff,
    Papers.arxiv_2412_20599.isTwoStepNilpotent_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun u v w ↦ ?_, fun u v w ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun u v w ↦ ?_, fun u v w ↦ ?_⟩⟩
  · have h := e.map_prec (Z₁.prec (e.symm u) (e.symm v)) (e.symm w)
    rw [h1, map_zero, e.map_prec, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at h
    exact h.symm
  · have h := e.map_prec (e.symm u) (Z₁.prec (e.symm v) (e.symm w))
    rw [h2, map_zero, e.map_prec, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at h
    exact h.symm
  · apply e.toLinearEquiv.injective
    simp [e.map_prec, h1]
  · apply e.toLinearEquiv.injective
    simp [e.map_prec, h2]

theorem ZinbielEquiv.map_derivedSubspace {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) :
    (derivedSubspace Z₁).map e.toLinearEquiv.toLinearMap = derivedSubspace Z₂ := by
  unfold derivedSubspace
  rw [Submodule.map_span]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, LinearEquiv.coe_toLinearMap,
    ZinbielEquiv.coe_toLinearEquiv]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
    exact ⟨e x, e y, (e.map_prec x y).symm⟩
  · rintro ⟨x, y, rfl⟩
    refine ⟨Z₁.prec (e.symm x) (e.symm y), ⟨e.symm x, e.symm y, rfl⟩, ?_⟩
    rw [e.map_prec, e.apply_symm_apply, e.apply_symm_apply]

end Equiv

section EquivRing

variable {R A B : Type*} [CommRing R]
  [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

theorem ZinbielEquiv.map_commBracket {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) (x y : A) :
    e (commBracket Z₁ x y) = commBracket Z₂ (e x) (e y) := by
  simp only [commBracket_apply, map_sub, e.map_prec]

theorem ZinbielEquiv.commBracket_eq_zero_iff {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) :
    (∀ x y : A, commBracket Z₁ x y = 0) ↔ (∀ x y : B, commBracket Z₂ x y = 0) := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have h1 := e.map_commBracket (e.symm x) (e.symm y)
    rw [h, map_zero, e.apply_symm_apply, e.apply_symm_apply] at h1
    exact h1.symm
  · apply e.toLinearEquiv.injective
    rw [ZinbielEquiv.coe_toLinearEquiv, e.map_commBracket, h, map_zero]

theorem ZinbielEquiv.map_rightAnnihilator {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) :
    (rightAnnihilator Z₁).map e.toLinearEquiv.toLinearMap = rightAnnihilator Z₂ := by
  ext y
  simp only [Submodule.mem_map, mem_rightAnnihilator, LinearEquiv.coe_toLinearMap,
    ZinbielEquiv.coe_toLinearEquiv]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩ w
    have h := e.map_prec x (e.symm w)
    rw [hx, map_zero, e.apply_symm_apply] at h
    exact h.symm
  · intro hy
    refine ⟨e.symm y, fun w ↦ ?_, e.apply_symm_apply y⟩
    apply e.toLinearEquiv.injective
    simp [e.map_prec, hy]

theorem ZinbielEquiv.map_twoSidedAnnihilator {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) :
    (twoSidedAnnihilator Z₁).map e.toLinearEquiv.toLinearMap = twoSidedAnnihilator Z₂ := by
  ext y
  simp only [Submodule.mem_map, mem_twoSidedAnnihilator, LinearEquiv.coe_toLinearMap,
    ZinbielEquiv.coe_toLinearEquiv]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · have h := e.map_prec x (e.symm w)
      rw [hx1, map_zero, e.apply_symm_apply] at h
      exact h.symm
    · have h := e.map_prec (e.symm w) x
      rw [hx2, map_zero, e.apply_symm_apply] at h
      exact h.symm
  · rintro ⟨hy1, hy2⟩
    refine ⟨e.symm y, ⟨fun w ↦ ?_, fun w ↦ ?_⟩, e.apply_symm_apply y⟩
    · apply e.toLinearEquiv.injective
      simp [e.map_prec, hy1]
    · apply e.toLinearEquiv.injective
      simp [e.map_prec, hy2]

theorem ZinbielEquiv.map_innerAd {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) (w u : A) :
    e (innerAd Z₁ w u) = innerAd Z₂ (e w) (e u) := by
  simp only [innerAd_apply, map_sub, e.map_prec]

theorem ZinbielEquiv.conj_innerAd {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) (w : A) :
    e.toLinearEquiv.conj (innerAd Z₁ w) = innerAd Z₂ (e w) := by
  ext y
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ZinbielEquiv.coe_toLinearEquiv]
  change e (innerAd Z₁ w (e.symm y)) = innerAd Z₂ (e w) y
  rw [e.map_innerAd, e.apply_symm_apply]

theorem ZinbielEquiv.map_innerAdSubmodule {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) :
    (innerAdSubmodule Z₁).map e.toLinearEquiv.conj.toLinearMap = innerAdSubmodule Z₂ := by
  ext g
  simp only [Submodule.mem_map, mem_innerAdSubmodule, LinearEquiv.coe_toLinearMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨e w, (e.conj_innerAd w).symm⟩
  · rintro ⟨w, rfl⟩
    refine ⟨innerAd Z₁ (e.symm w), ⟨e.symm w, rfl⟩, ?_⟩
    rw [e.conj_innerAd, e.apply_symm_apply]

end EquivRing

section EquivField

variable {K A B : Type*} [Field K]
  [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B]

theorem ZinbielEquiv.finrank_innerAdSubmodule_eq {Z₁ : ZinbielAlgebra K A}
    {Z₂ : ZinbielAlgebra K B} (e : ZinbielEquiv Z₁ Z₂) :
    Module.finrank K (innerAdSubmodule Z₁) = Module.finrank K (innerAdSubmodule Z₂) := by
  rw [← e.map_innerAdSubmodule]
  exact (LinearEquiv.finrank_map_eq e.toLinearEquiv.conj (innerAdSubmodule Z₁)).symm

theorem ZinbielEquiv.finrank_derivedSubspace_eq {Z₁ : ZinbielAlgebra K A}
    {Z₂ : ZinbielAlgebra K B} (e : ZinbielEquiv Z₁ Z₂) :
    Module.finrank K (derivedSubspace Z₁) = Module.finrank K (derivedSubspace Z₂) := by
  rw [← e.map_derivedSubspace]
  exact (LinearEquiv.finrank_map_eq e.toLinearEquiv (derivedSubspace Z₁)).symm

theorem ZinbielEquiv.finrank_twoSidedAnnihilator_eq {Z₁ : ZinbielAlgebra K A}
    {Z₂ : ZinbielAlgebra K B} (e : ZinbielEquiv Z₁ Z₂) :
    Module.finrank K (twoSidedAnnihilator Z₁) = Module.finrank K (twoSidedAnnihilator Z₂) := by
  rw [← e.map_twoSidedAnnihilator]
  exact (LinearEquiv.finrank_map_eq e.toLinearEquiv (twoSidedAnnihilator Z₁)).symm

theorem ZinbielEquiv.finrank_rightAnnihilator_eq {Z₁ : ZinbielAlgebra K A}
    {Z₂ : ZinbielAlgebra K B} (e : ZinbielEquiv Z₁ Z₂) :
    Module.finrank K (rightAnnihilator Z₁) = Module.finrank K (rightAnnihilator Z₂) := by
  rw [← e.map_rightAnnihilator]
  exact (LinearEquiv.finrank_map_eq e.toLinearEquiv (rightAnnihilator Z₁)).symm

end EquivField

section NilpotencyRing

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A Zinbiel algebra has no nonzero idempotents for its associative-commutative total product
$u * v = u \prec v + v \prec u$. -/
theorem eq_zero_of_totalMul_self (Z : ZinbielAlgebra R A) {e : A}
    (he : Z.totalMul e e = e) : e = 0 := by
  have h2 : Z.prec e e + Z.prec e e = e := by
    simpa [ZinbielAlgebra.totalMul_apply] using he
  have h3 : Z.prec (Z.prec e e) e = Z.prec e e := by
    rw [Z.prec_prec e e e, h2]
  have h4 : Z.prec (Z.prec e e) e + Z.prec (Z.prec e e) e = Z.prec e e := by
    calc
      Z.prec (Z.prec e e) e + Z.prec (Z.prec e e) e = Z.prec (Z.prec e e + Z.prec e e) e := by
        rw [map_add, LinearMap.add_apply]
      _ = Z.prec e e := by rw [h2]
  rw [h3] at h4
  have hx : Z.prec e e = 0 := by
    have := congr_arg (fun t ↦ t - Z.prec e e) h4
    simpa using this
  rw [← h2, hx, add_zero]

/-- The $(n + 1)$-st power of $a \in A$ under the associative-commutative product
`Z.totalMul`. -/
def totalMulPow (Z : ZinbielAlgebra R A) (a : A) : ℕ → A
  | 0 => a
  | n + 1 => Z.totalMul a (totalMulPow Z a n)

@[simp] theorem totalMulPow_zero (Z : ZinbielAlgebra R A) (a : A) :
    totalMulPow Z a 0 = a := by rfl

@[simp] theorem totalMulPow_succ (Z : ZinbielAlgebra R A) (a : A) (n : ℕ) :
    totalMulPow Z a (n + 1) = Z.totalMul a (totalMulPow Z a n) := by rfl

private theorem totalMul_pow_apply (Z : ZinbielAlgebra R A) (a : A) :
    ∀ (n : ℕ) (x : A), ((Z.totalMul a) ^ (n + 1)) x = Z.totalMul (totalMulPow Z a n) x
  | 0, x => by simp
  | n + 1, x => by
    rw [pow_succ', mul_apply_eq_comp, totalMul_pow_apply Z a n x,
      ← Z.totalMul_assoc, totalMulPow_succ]

private theorem totalMulPow_eq_pow_apply (Z : ZinbielAlgebra R A) (a : A) (m n : ℕ) :
    totalMulPow Z a (m + n) = ((Z.totalMul a) ^ m) (totalMulPow Z a n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, totalMulPow_succ, ih, pow_succ', mul_apply_eq_comp]

/-- Product of a nonempty sequence $a, l_1, \dots, l_k$ under `Z.totalMul`. -/
def totalMulList (Z : ZinbielAlgebra R A) (a : A) : List A → A
  | [] => a
  | b :: l => Z.totalMul a (totalMulList Z b l)

private theorem totalMulList_cons (Z : ZinbielAlgebra R A) (a b : A) (l : List A) :
    totalMulList Z a (b :: l) = Z.totalMul a (totalMulList Z b l) := rfl

private theorem totalMulList_swap_head (Z : ZinbielAlgebra R A) (a b : A) (l : List A) :
    totalMulList Z a (b :: l) = totalMulList Z b (a :: l) := by
  cases l with
  | nil => exact Z.totalMul_comm a b
  | cons c l =>
    simp only [totalMulList_cons]
    rw [← Z.totalMul_assoc, Z.totalMul_comm a b, Z.totalMul_assoc]

private theorem totalMulList_perm (Z : ZinbielAlgebra R A) :
    ∀ {a b : A} {l₁ l₂ : List A}, List.Perm (a :: l₁) (b :: l₂) →
      totalMulList Z a l₁ = totalMulList Z b l₂ := by
  intro a b l₁ l₂ hperm
  generalize hx : a :: l₁ = s₁ at hperm
  generalize hy : b :: l₂ = s₂ at hperm
  induction hperm generalizing a b l₁ l₂ with
  | nil => cases hx
  | cons x hp ih =>
    cases hx
    cases hy
    rename_i t₁ t₂
    cases t₁ with
    | nil =>
      have ht2 : [] = t₂ := List.Perm.nil_eq hp
      subst ht2
      rfl
    | cons u u' =>
      cases t₂ with
      | nil => exact absurd (List.Perm.nil_eq hp.symm).symm (List.cons_ne_nil u u')
      | cons v v' =>
        simp only [totalMulList_cons]
        rw [ih rfl rfl]
  | swap x y l =>
    cases hx
    cases hy
    exact totalMulList_swap_head Z y x l
  | trans hp₁ hp₂ ih₁ ih₂ =>
    subst hx
    subst hy
    rename_i mid
    cases mid with
    | nil => exact absurd (List.Perm.nil_eq hp₁.symm).symm (List.cons_ne_nil a l₁)
    | cons c m =>
      exact (ih₁ rfl rfl).trans (ih₂ rfl rfl)

private theorem totalMulList_replicate (Z : ZinbielAlgebra R A) (a : A) :
    ∀ n : ℕ, totalMulList Z a (List.replicate n a) = totalMulPow Z a n
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, totalMulList_cons, totalMulList_replicate Z a n, totalMulPow_succ]

private theorem totalMulList_append (Z : ZinbielAlgebra R A) (a b : A) (l₁ l₂ : List A) :
    totalMulList Z a (l₁ ++ b :: l₂) =
      Z.totalMul (totalMulList Z a l₁) (totalMulList Z b l₂) := by
  induction l₁ generalizing a with
  | nil => rfl
  | cons c t ih =>
    simp only [List.cons_append, totalMulList_cons, ih, Z.totalMul_assoc]

private theorem rightMul_foldl (Z : ZinbielAlgebra R A) (a : A) (l : List A) (v : A) :
    l.foldl (fun acc u ↦ rightMul Z u acc) (rightMul Z a v) =
      rightMul Z (totalMulList Z a l) v := by
  induction l generalizing a v with
  | nil => rfl
  | cons b t ih =>
    simp only [List.foldl_cons, totalMulList_cons]
    have hstep : rightMul Z b (rightMul Z a v) = rightMul Z (Z.totalMul b a) v := by
      simpa [LinearMap.comp_apply] using DFunLike.congr_fun (rightMul_comp_rightMul Z b a) v
    rw [hstep, ih, Z.totalMul_comm b a]
    cases t with
    | nil => rfl
    | cons c t' =>
      simp only [totalMulList_cons, Z.totalMul_assoc]

private theorem prec_eq_totalMul_of_mem_rightAnnihilator (Z : ZinbielAlgebra R A) {u : A}
    (hu : u ∈ rightAnnihilator Z) (a : A) :
    Z.prec a u = Z.totalMul a u := by
  rw [ZinbielAlgebra.totalMul_apply, mem_rightAnnihilator.1 hu a, add_zero]

private theorem rightMul_prec_of_mem_rightAnnihilator (Z : ZinbielAlgebra R A) {u : A}
    (hu : u ∈ rightAnnihilator Z) (a x : A) :
    rightMul Z x (Z.prec a u) = Z.prec (rightMul Z x a) u := by
  simp only [rightMul_apply]
  rw [Z.prec_prec a u x, mem_rightAnnihilator.1 hu x, zero_add,
    Z.prec_prec a x u, mem_rightAnnihilator.1 hu x, add_zero]

private theorem rightMul_foldl_prec_of_mem_rightAnnihilator (Z : ZinbielAlgebra R A) {u : A}
    (hu : u ∈ rightAnnihilator Z) (a : A) (l : List A) :
    l.foldl (fun acc x ↦ rightMul Z x acc) (Z.prec a u) =
      Z.totalMul (l.foldl (fun acc x ↦ rightMul Z x acc) a) u := by
  induction l generalizing a with
  | nil => exact prec_eq_totalMul_of_mem_rightAnnihilator Z hu a
  | cons x t ih =>
    simp only [List.foldl_cons]
    rw [rightMul_prec_of_mem_rightAnnihilator Z hu a x, ih]

end NilpotencyRing

section NilpotencyField

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

private theorem range_pow_stabilizes [FiniteDimensional K A] (T : Module.End K A) :
    ∃ k : ℕ, 1 ≤ k ∧ LinearMap.range (T ^ (k + 1)) = LinearMap.range (T ^ k) := by
  have hanti : ∀ n : ℕ, LinearMap.range (T ^ (n + 1)) ≤ LinearMap.range (T ^ n) := by
    intro n y hy
    rcases hy with ⟨x, rfl⟩
    refine ⟨T x, ?_⟩
    rw [pow_succ, mul_apply_eq_comp]
  let S : Set ℕ := {d | ∃ n : ℕ, 1 ≤ n ∧ Module.finrank K (LinearMap.range (T ^ n)) = d}
  have hS : S.Nonempty := ⟨Module.finrank K (LinearMap.range (T ^ 1)), 1, le_rfl, rfl⟩
  obtain ⟨k, hk1, hk_eq⟩ := Nat.sInf_mem hS
  refine ⟨k, hk1, Submodule.eq_of_le_of_finrank_eq (hanti k) ?_⟩
  have hle : Module.finrank K (LinearMap.range (T ^ (k + 1))) ≤
      Module.finrank K (LinearMap.range (T ^ k)) :=
    Submodule.finrank_mono (hanti k)
  have hge : Module.finrank K (LinearMap.range (T ^ k)) ≤
      Module.finrank K (LinearMap.range (T ^ (k + 1))) := by
    rw [hk_eq]
    exact Nat.sInf_le ⟨k + 1, by omega, rfl⟩
  omega

/-- Every element of a finite-dimensional Zinbiel algebra over a field $K$ is nilpotent under
the associative-commutative product `Z.totalMul`. -/
theorem exists_totalMulPow_eq_zero [FiniteDimensional K A] (Z : ZinbielAlgebra K A) (a : A) :
    ∃ n : ℕ, totalMulPow Z a n = 0 := by
  by_contra hne
  push Not at hne
  let T : Module.End K A := Z.totalMul a
  obtain ⟨k, hk1, hk⟩ := range_pow_stabilizes T
  have hmaps : ∀ x ∈ LinearMap.range (T ^ k), T x ∈ LinearMap.range (T ^ k) := by
    rintro _ ⟨y, rfl⟩
    have h1 : (T ^ (k + 1)) y ∈ LinearMap.range (T ^ (k + 1)) := ⟨y, rfl⟩
    rw [hk] at h1
    simpa [pow_succ', mul_apply_eq_comp] using h1
  have hsurj_step : Function.Surjective (T.restrict hmaps) := by
    rintro ⟨y, hy⟩
    rw [← hk] at hy
    rcases hy with ⟨x, rfl⟩
    refine ⟨⟨(T ^ k) x, ⟨x, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    simp [pow_succ', mul_apply_eq_comp]
  have hsurj_pow : ∀ m : ℕ, Function.Surjective ((T.restrict hmaps) ^ m) := by
    intro m
    induction m with
    | zero => exact Function.surjective_id
    | succ m ih =>
      rw [pow_succ']
      exact hsurj_step.comp ih
  let m : ℕ := 2 * k - 1
  let c : A := totalMulPow Z a m
  have hc_mem : c ∈ LinearMap.range (T ^ k) := by
    have heq : c = (T ^ k) (totalMulPow Z a (m - k)) := by
      have := totalMulPow_eq_pow_apply Z a k (m - k)
      rwa [show k + (m - k) = m by omega] at this
    exact ⟨totalMulPow Z a (m - k), heq.symm⟩
  obtain ⟨⟨e, heW⟩, he_eq⟩ := hsurj_pow (m + 1) ⟨c, hc_mem⟩
  have hpow_restrict : ∀ (n : ℕ) (x : LinearMap.range (T ^ k)),
      (((T.restrict hmaps) ^ n) x : A) = (T ^ n) (x : A) := by
    intro n x
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ', mul_apply_eq_comp, LinearMap.restrict_apply, ih]
  have hce : Z.totalMul c e = c := by
    have h1 := congr_arg Subtype.val he_eq
    rw [hpow_restrict] at h1
    simpa [T, totalMul_pow_apply] using h1
  obtain ⟨⟨z, hzW⟩, hz_eq⟩ := hsurj_pow (m + 1) ⟨e, heW⟩
  have hcz : Z.totalMul c z = e := by
    have h1 := congr_arg Subtype.val hz_eq
    rw [hpow_restrict] at h1
    simpa [T, totalMul_pow_apply] using h1
  have hee : Z.totalMul e e = e := by
    calc
      Z.totalMul e e = Z.totalMul e (Z.totalMul c z) := by rw [hcz]
      _ = Z.totalMul (Z.totalMul e c) z := by rw [← Z.totalMul_assoc]
      _ = Z.totalMul (Z.totalMul c e) z := by rw [Z.totalMul_comm e c]
      _ = Z.totalMul c z := by rw [hce]
      _ = e := hcz
  have he0 : e = 0 := eq_zero_of_totalMul_self Z hee
  have hc0 : c = 0 := by
    rw [← hce, he0, map_zero]
  exact hne m hc0

private theorem totalMulList_eq_zero_of_basis_count {d : ℕ} (Z : ZinbielAlgebra K A)
    (b : Module.Basis (Fin d) K A) (m : Fin d → ℕ)
    (hm : ∀ i : Fin d, totalMulPow Z (b i) (m i) = 0)
    (i₀ : Fin d) (l : List (Fin d))
    (hcnt : ∃ i : Fin d, m i + 1 ≤ (i₀ :: l).count i) :
    totalMulList Z (b i₀) (l.map b) = 0 := by
  rcases hcnt with ⟨i, hi⟩
  have hsubl : List.Sublist (List.replicate (m i + 1) i) (i₀ :: l) :=
    List.replicate_sublist_iff.2 hi
  obtain ⟨r, hrperm⟩ := List.Sublist.exists_perm_append hsubl
  have hmap : List.Perm (b i₀ :: l.map b)
      (b i :: (List.replicate (m i) (b i) ++ r.map b)) := by
    have h1 := hrperm.map b
    simpa [List.replicate_succ] using h1
  rw [totalMulList_perm Z hmap]
  cases hr : r.map b with
  | nil =>
    rw [List.append_nil, totalMulList_replicate, hm i]
  | cons y ys =>
    rw [totalMulList_append, totalMulList_replicate, hm i, map_zero, LinearMap.zero_apply]

private theorem exists_count_ge_of_length_gt {d : ℕ} (m : Fin d → ℕ) (s : List (Fin d))
    (hlen : ∑ i : Fin d, m i < s.length) :
    ∃ i : Fin d, m i + 1 ≤ s.count i := by
  by_contra h
  push Not at h
  have hsum_le : ∑ i : Fin d, s.count i ≤ ∑ i : Fin d, m i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have := h i
    omega
  have hsum_eq : ∑ i : Fin d, s.count i = s.length := by
    clear hlen h hsum_le
    induction s with
    | nil => simp
    | cons a t ih =>
      simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib]
      have h1 : ∑ i : Fin d, (if a == i then 1 else 0) = 1 := by
        simp [beq_iff_eq]
      rw [ih, h1]
  omega

private theorem totalMulList_eq_zero_of_basis_length {d : ℕ} (Z : ZinbielAlgebra K A)
    (b : Module.Basis (Fin d) K A) (m : Fin d → ℕ)
    (hm : ∀ i : Fin d, totalMulPow Z (b i) (m i) = 0)
    (M : ℕ) (hM : ∑ i : Fin d, m i ≤ M) :
    ∀ (l : List A) (a : A), M ≤ l.length → totalMulList Z a l = 0 := by
  have hbasis : ∀ (l : List (Fin d)) (i₀ : Fin d), M ≤ l.length →
      totalMulList Z (b i₀) (l.map b) = 0 := by
    intro l i₀ hl
    apply totalMulList_eq_zero_of_basis_count Z b m hm i₀ l
    apply exists_count_ge_of_length_gt m (i₀ :: l)
    simp only [List.length_cons]
    omega
  have hmulti : ∀ (k : ℕ) (l₁ : List (Fin d)) (l₂ : List A) (a : A),
      l₂.length = k → M ≤ l₁.length + l₂.length →
      totalMulList Z a (l₁.map b ++ l₂) = 0 := by
    intro k
    induction k with
    | zero =>
      intro l₁ l₂ a hk hlen
      cases l₂ with
      | nil =>
        rw [List.append_nil]
        have ha : a = ∑ i : Fin d, b.repr a i • b i := (b.sum_repr a).symm
        rw [ha]
        cases l₁ with
        | nil =>
          simp only [List.length_nil, add_zero] at hlen
          have hsum0 : ∑ i : Fin d, m i = 0 := by omega
          have hbi : ∀ i : Fin d, b i = 0 := by
            intro i
            have hmi : m i = 0 := by
              have hle := Finset.single_le_sum (f := m) (fun j _ ↦ Nat.zero_le (m j))
                (Finset.mem_univ i)
              omega
            simpa [hmi] using hm i
          simp [totalMulList, hbi]
        | cons j js =>
          simp only [List.map_cons, totalMulList_cons, map_sum, map_smul, LinearMap.sum_apply,
            LinearMap.smul_apply]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hji := hbasis (j :: js) i (by simpa using hlen)
          simp only [List.map_cons, totalMulList_cons] at hji
          rw [hji, smul_zero]
      | cons _ _ => simp at hk
    | succ k ih =>
      intro l₁ l₂ a hk hlen
      cases l₂ with
      | nil => simp at hk
      | cons x xs =>
        have hxs : xs.length = k := by simpa using hk
        have hx : x = ∑ i : Fin d, b.repr x i • b i := (b.sum_repr x).symm
        have hperm_x : List.Perm (a :: (l₁.map b ++ x :: xs))
            (x :: (a :: (l₁.map b ++ xs))) := by
          refine List.Perm.trans ?_ (List.Perm.swap x a (l₁.map b ++ xs))
          exact List.Perm.cons a List.perm_middle
        rw [totalMulList_perm Z hperm_x]
        rw [hx, totalMulList_cons, map_sum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply]
        have hperm_back : List.Perm (b i :: (a :: (l₁.map b ++ xs)))
            (a :: ((i :: l₁).map b ++ xs)) :=
          List.Perm.swap a (b i) (l₁.map b ++ xs)
        have hterm : totalMulList Z (b i) (a :: (l₁.map b ++ xs)) = 0 := by
          rw [totalMulList_perm Z hperm_back]
          exact ih (i :: l₁) xs a hxs (by simp only [List.length_cons] at hlen ⊢; omega)
        simp only [totalMulList_cons] at hterm
        rw [hterm, smul_zero]
  intro l a hl
  exact hmulti l.length [] l a rfl (by simpa using hl)

/-- For any finite-dimensional Zinbiel algebra $Z$ over a field $K$, there exists $M \in \mathbb{N}$
such that every product of at least $M + 1$ elements under `Z.totalMul` vanishes. -/
theorem exists_totalMulList_eq_zero [FiniteDimensional K A] (Z : ZinbielAlgebra K A) :
    ∃ M : ℕ, ∀ (a : A) (l : List A), M ≤ l.length → totalMulList Z a l = 0 := by
  let b := Module.finBasis K A
  choose m hm using fun i ↦ exists_totalMulPow_eq_zero Z (b i)
  refine ⟨∑ i, m i, fun a l hl ↦ ?_⟩
  exact totalMulList_eq_zero_of_basis_length Z b m hm (∑ i, m i) le_rfl l a hl

private theorem exists_rightAnnihilator_foldl (Z : ZinbielAlgebra K A)
    {M : ℕ} (hM : ∀ (a : A) (l : List A), M ≤ l.length → totalMulList Z a l = 0)
    {v : A} (hv : v ≠ 0) :
    ∃ l : List A,
      l.foldl (fun acc x ↦ rightMul Z x acc) v ≠ 0 ∧
      l.foldl (fun acc x ↦ rightMul Z x acc) v ∈ rightAnnihilator Z := by
  have hvanish : ∀ (l : List A), M + 1 ≤ l.length →
      l.foldl (fun acc x ↦ rightMul Z x acc) v = 0 := by
    intro l hl
    cases l with
    | nil => simp at hl
    | cons a t =>
      simp only [List.foldl_cons]
      rw [rightMul_foldl, hM a t (by simp at hl; omega)]
      simp
  let P : ℕ → Prop := fun k ↦ ∃ l : List A, l.length = k ∧
    l.foldl (fun acc x ↦ rightMul Z x acc) v ≠ 0
  have hP0 : P 0 := ⟨[], rfl, hv⟩
  have hP_bdd : ∀ k, P k → k ≤ M := by
    intro k ⟨l, hlen, hne⟩
    by_contra hgt
    exact hne (hvanish l (by omega))
  classical
  let s : Finset ℕ := (Finset.range (M + 1)).filter P
  have hs_ne : s.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos M), hP0⟩⟩
  let k := s.max' hs_ne
  have hk_mem : k ∈ s := Finset.max'_mem s hs_ne
  obtain ⟨l, hlen, hne⟩ := (Finset.mem_filter.1 hk_mem).2
  refine ⟨l, hne, mem_rightAnnihilator.2 fun x ↦ ?_⟩
  by_contra hzx
  have hstep : (l ++ [x]).foldl (fun acc y ↦ rightMul Z y acc) v ≠ 0 := by
    simpa [List.foldl_append, rightMul_apply] using hzx
  have hk1_le : k + 1 ≤ M := hP_bdd (k + 1) ⟨l ++ [x], by simp [hlen], hstep⟩
  have hk1_mem : k + 1 ∈ s := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
    ⟨l ++ [x], by simp [hlen], hstep⟩⟩
  have hle : k + 1 ≤ k := Finset.le_max' s (k + 1) hk1_mem
  omega

/-- Every nonzero finite-dimensional Zinbiel algebra over a field $K$ has a nontrivial two-sided
annihilator $\mathrm{Ann}(Z) = \mathrm{Ann}_R(Z) \cap \mathrm{Ann}_L(Z) \ne \{0\}$. -/
theorem twoSidedAnnihilator_ne_bot [FiniteDimensional K A] [Nontrivial A]
    (Z : ZinbielAlgebra K A) :
    twoSidedAnnihilator Z ≠ ⊥ := by
  obtain ⟨M, hM⟩ := exists_totalMulList_eq_zero Z
  intro hbot
  have hstep : ∀ u : A, u ≠ 0 → u ∈ rightAnnihilator Z →
      ∃ c w : A, w ≠ 0 ∧ w ∈ rightAnnihilator Z ∧ w = Z.totalMul c u := by
    intro u hu_ne hu_R
    have hu_not_L : u ∉ leftAnnihilator Z := by
      intro hu_L
      have hu_mem : u ∈ twoSidedAnnihilator Z :=
        mem_twoSidedAnnihilator.2 ⟨mem_rightAnnihilator.1 hu_R, mem_leftAnnihilator.1 hu_L⟩
      rw [hbot, Submodule.mem_bot] at hu_mem
      exact hu_ne hu_mem
    rw [mem_leftAnnihilator] at hu_not_L
    push Not at hu_not_L
    rcases hu_not_L with ⟨a, ha⟩
    obtain ⟨l, hl_ne, hl_R⟩ := exists_rightAnnihilator_foldl Z hM ha
    refine ⟨l.foldl (fun acc x ↦ rightMul Z x acc) a,
      l.foldl (fun acc x ↦ rightMul Z x acc) (Z.prec a u), hl_ne, hl_R, ?_⟩
    exact rightMul_foldl_prec_of_mem_rightAnnihilator Z hu_R a l
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : A)
  obtain ⟨l₀, hu₀_ne, hu₀_R⟩ := exists_rightAnnihilator_foldl Z hM hv₀
  let u₀ : A := l₀.foldl (fun acc x ↦ rightMul Z x acc) v₀
  have hchain : ∀ n : ℕ, ∃ (cs : List A) (u : A),
      cs.length = n ∧ u ≠ 0 ∧ u ∈ rightAnnihilator Z ∧ u = totalMulList Z u₀ cs := by
    intro n
    induction n with
    | zero =>
      exact ⟨[], u₀, rfl, hu₀_ne, hu₀_R, rfl⟩
    | succ n ih =>
      rcases ih with ⟨cs, u, hlen, hu_ne, hu_R, hu_eq⟩
      obtain ⟨c, w, hw_ne, hw_R, hw_eq⟩ := hstep u hu_ne hu_R
      refine ⟨c :: cs, w, by simp [hlen], hw_ne, hw_R, ?_⟩
      rw [hw_eq, hu_eq]
      have hperm : List.Perm (c :: u₀ :: cs) (u₀ :: c :: cs) := List.Perm.swap u₀ c cs
      rw [← totalMulList_cons]
      exact totalMulList_perm Z hperm
  obtain ⟨cs, u, hlen, hu_ne, _, hu_eq⟩ := hchain M
  rw [hM u₀ cs (by omega)] at hu_eq
  exact hu_ne hu_eq

/-- For every nonzero finite-dimensional Zinbiel algebra $Z$ over a field $K$,
$\dim_K \mathrm{Inn}(Z) \le \dim_K A - 1$. -/
theorem finrank_innerAdSubmodule_le_pred [FiniteDimensional K A] [Nontrivial A]
    (Z : ZinbielAlgebra K A) :
    Module.finrank K (innerAdSubmodule Z) ≤ Module.finrank K A - 1 :=
  finrank_innerAdSubmodule_le_pred_of_twoSidedAnnihilator_ne_bot Z (twoSidedAnnihilator_ne_bot Z)

/-- Every two-dimensional Zinbiel algebra over a field $K$ is commutative
($u \prec v = v \prec u$). -/
theorem prec_comm_of_finrank_eq_two [FiniteDimensional K A] (Z : ZinbielAlgebra K A)
    (hdim : Module.finrank K A = 2) (u v : A) :
    Z.prec u v = Z.prec v u := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (hdim ▸ Nat.zero_lt_two)
  obtain ⟨e₂, he₂_mem, he₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (twoSidedAnnihilator_ne_bot Z)
  have he₂_r := (mem_twoSidedAnnihilator.1 he₂_mem).1
  have he₂_l := (mem_twoSidedAnnihilator.1 he₂_mem).2
  have hex : ∃ e₁ : A, e₁ ∉ Submodule.span K {e₂} := by
    by_contra h
    push Not at h
    have htop : Submodule.span K {e₂} = ⊤ := eq_top_iff.2 fun x _ ↦ h x
    have hfr : Module.finrank K A = 1 := by
      rw [← finrank_top K A, ← htop]
      exact finrank_span_singleton he₂_ne
    omega
  rcases hex with ⟨e₁, he₁_not⟩
  have hspan : Submodule.span K ({e₁, e₂} : Set A) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hli2 : LinearIndependent K ![e₁, e₂] := by
      rw [linearIndependent_fin2]
      refine ⟨he₂_ne, fun a ha ↦ he₁_not ?_⟩
      rw [Submodule.mem_span_singleton]
      exact ⟨a, by simpa using ha⟩
    have hrange : Set.range ![e₁, e₂] = ({e₁, e₂} : Set A) := by
      ext x
      simp [eq_comm, or_comm]
    rw [← hrange, finrank_span_eq_card hli2, Fintype.card_fin, hdim]
  have hdecomp : ∀ x : A, ∃ a b : K, x = a • e₁ + b • e₂ := by
    intro x
    have hx : x ∈ Submodule.span K ({e₁, e₂} : Set A) := by rw [hspan]; trivial
    rw [Submodule.mem_span_pair] at hx
    rcases hx with ⟨a, b, rfl⟩
    exact ⟨a, b, rfl⟩
  rcases hdecomp u with ⟨a₁, b₁, rfl⟩
  rcases hdecomp v with ⟨a₂, b₂, rfl⟩
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    he₂_r, he₂_l, smul_zero, add_zero]
  rw [smul_comm]

/-- Every two-dimensional Zinbiel algebra over a field $K$ has identically zero inner derivations
and $\dim_K \mathrm{Inn}(Z) = 0$ (Corollary 4.7(1)). -/
theorem finrank_innerAdSubmodule_eq_zero_of_finrank_eq_two [FiniteDimensional K A]
    (Z : ZinbielAlgebra K A) (hdim : Module.finrank K A = 2) :
    Module.finrank K (innerAdSubmodule Z) = 0 := by
  have hzero : innerAd Z = 0 := by
    ext w u
    simp only [innerAd_apply, LinearMap.zero_apply]
    rw [prec_comm_of_finrank_eq_two Z hdim u w, sub_self]
  rw [innerAdSubmodule_def, hzero, LinearMap.range_zero, finrank_bot]

end NilpotencyField

end Papers.arxiv_2412_20599
