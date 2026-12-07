module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Calderini, Roberto Civino, Riccardo
   Invernizzi, "Optimal s-boxes against alternative operations and linear propagation",
   arXiv:2403.20059 (v3), https://arxiv.org/abs/2403.20059, DOI:
   https://doi.org/10.1016/j.disc.2025.114870. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Alternative Operations, Weak-Key Subspaces, Induced Products, and Automorphism Groups

This module formalizes the coordinate-free foundations of alternative operations on $\mathbb{F}_2$-
vector spaces from Calderini, Civino, and Invernizzi (*Optimal s-boxes against alternative
operations and linear propagation*, `arXiv:2403.20059v3`, Section 1.2 and Section 2):

1. **Translations & regular elementary abelian $2$-subgroups**: `xorTrans`,
   `xorTranslationSubgroup`, `IsRegularElemAbelianTwoSubgroup`,
   `isRegularElemAbelianTwoSubgroup_xorTranslationSubgroup`, `altTrans`, `altAdd`,
   `altLinearPart`, group and $(\mathbb{Z}/2\mathbb{Z})$-module identities for `altAdd`, and the
   type wrapper `WithAltOp`.
2. **Dual translation condition & weak-key subspace**: `altAGLPerm`, `altGLPerm`,
   `IsDualTranslationSubgroup`, `weakKeySubspace`, `mem_weakKeySubspace_iff_altLinearPart_eq_one`,
   and the dimension bounds `finrank_weakKeySubspace_le_sub_two` and
   `two_sub_mod_le_finrank_weakKeySubspace`.
3. **Induced product & error space**: `altMul`, `errorSet`, `errorSubspace`, and the
   coordinate-free items of the alternating algebra structure under `IsDualTranslationSubgroup`.
4. **Automorphism group $H_\circ$, fixed subspaces & conjugation**: `altAutGroup`,
   `mem_altAutGroup_iff_altMul`, `mem_altAutGroup_iff_mem_altGLPerm`, invariance of
   `weakKeySubspace`, `errorSet`, and `errorSubspace`, and conjugation covariance
   `altAutGroup_conj_eq`.

All results are proved under standard Lean axioms.
-/

public section

open scoped Affine

namespace Papers.arxiv_2403_20059

section ZMod2Helpers

private lemma zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  calc
    x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [h1, zero_smul]

private lemma zmod2_eq_of_add_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {u v : M} (h : u + v = 0) : v = u := by
  calc
    v = (u + v) + u := by
      rw [add_comm u v, add_assoc, zmod2_add_self, add_zero]
    _ = u := by rw [h, zero_add]

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

end ZMod2Helpers

/-! ### Translations and Regular Elementary Abelian 2-Subgroups -/

section Translations

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Classical XOR translation `x ↦ x + a` as an affine equivalence on `V`. -/
def xorTrans (a : V) : V ≃ᵃ[ZMod 2] V :=
  AffineEquiv.vaddConst (ZMod 2) a

theorem xorTrans_def (a : V) : xorTrans a = AffineEquiv.vaddConst (ZMod 2) a := by
  rw [xorTrans]

@[simp]
theorem xorTrans_apply (a x : V) : xorTrans a x = x + a := by
  rw [xorTrans_def]; rfl

@[simp]
theorem xorTrans_linear (a : V) : (xorTrans a).linear = LinearEquiv.refl (ZMod 2) V := by
  rw [xorTrans_def]; rfl

@[simp]
theorem xorTrans_zero : xorTrans (0 : V) = 1 := by
  ext x; simp

theorem xorTrans_add (a b : V) : xorTrans (a + b) = xorTrans a * xorTrans b := by
  ext x
  simp only [xorTrans_apply, AffineEquiv.coe_mul, Function.comp_apply]
  abel

@[simp]
theorem xorTrans_mul_self (a : V) : xorTrans a * xorTrans a = 1 := by
  ext x
  simp only [AffineEquiv.coe_mul, Function.comp_apply, xorTrans_apply, AffineEquiv.coe_one, id_eq]
  rw [add_assoc, zmod2_add_self, add_zero]

@[simp]
theorem xorTrans_inv (a : V) : (xorTrans a)⁻¹ = xorTrans a :=
  (mul_eq_one_iff_eq_inv.mp (xorTrans_mul_self a)).symm

variable (V) in
/-- The classical translation subgroup `T_+ = { x ↦ x + a | a ∈ V }` in `AGL(V, +)`. -/
def xorTranslationSubgroup : Subgroup (V ≃ᵃ[ZMod 2] V) where
  carrier := { τ | ∃ a : V, xorTrans a = τ }
  one_mem' := ⟨0, xorTrans_zero⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, xorTrans_add a b⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a, (xorTrans_inv a).symm⟩

theorem xorTranslationSubgroup_def :
    (xorTranslationSubgroup V : Set (V ≃ᵃ[ZMod 2] V)) = { τ | ∃ a : V, xorTrans a = τ } := by
  rw [xorTranslationSubgroup]; rfl

@[simp]
theorem mem_xorTranslationSubgroup_iff {τ : V ≃ᵃ[ZMod 2] V} :
    τ ∈ xorTranslationSubgroup V ↔ ∃ a : V, xorTrans a = τ := by
  rw [← SetLike.mem_coe, xorTranslationSubgroup_def]; rfl

theorem xorTrans_mem_xorTranslationSubgroup (a : V) : xorTrans a ∈ xorTranslationSubgroup V :=
  mem_xorTranslationSubgroup_iff.mpr ⟨a, rfl⟩

/-- A subgroup `T ≤ AGL(V, +)` is a regular elementary abelian $2$-subgroup if every element has
order dividing $2$ and `T` acts regularly on `V` (uniquely determined by the image of `0`). -/
@[expose] def IsRegularElemAbelianTwoSubgroup (T : Subgroup (V ≃ᵃ[ZMod 2] V)) : Prop :=
  (∀ τ ∈ T, τ * τ = 1) ∧ (∀ a : V, ∃! τ ∈ T, τ 0 = a)

theorem isRegularElemAbelianTwoSubgroup_def (T : Subgroup (V ≃ᵃ[ZMod 2] V)) :
    IsRegularElemAbelianTwoSubgroup T =
      ((∀ τ ∈ T, τ * τ = 1) ∧ (∀ a : V, ∃! τ ∈ T, τ 0 = a)) := rfl

/-- The classical XOR translation subgroup `T_+` is a regular elementary abelian $2$-subgroup. -/
theorem isRegularElemAbelianTwoSubgroup_xorTranslationSubgroup :
    IsRegularElemAbelianTwoSubgroup (xorTranslationSubgroup V) := by
  refine ⟨?_, fun a ↦ ⟨xorTrans a, ⟨xorTrans_mem_xorTranslationSubgroup a, by simp⟩, ?_⟩⟩
  · intro τ hτ
    rcases mem_xorTranslationSubgroup_iff.mp hτ with ⟨a, rfl⟩
    exact xorTrans_mul_self a
  · rintro τ ⟨hτ, hb⟩
    rcases mem_xorTranslationSubgroup_iff.mp hτ with ⟨b, rfl⟩
    simp only [xorTrans_apply, zero_add] at hb
    rw [hb]

end Translations

/-! ### Alternative Operation Induced by a Regular Elementary Abelian 2-Subgroup -/

section AltOp

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {T : Subgroup (V ≃ᵃ[ZMod 2] V)} (hT : IsRegularElemAbelianTwoSubgroup T)

/-- The unique translation `τ_a ∈ T` satisfying `τ_a 0 = a`. -/
noncomputable def altTrans (a : V) : V ≃ᵃ[ZMod 2] V :=
  Classical.choose (hT.2 a)

theorem altTrans_def (a : V) : altTrans hT a = Classical.choose (hT.2 a) := by
  rw [altTrans]

theorem altTrans_mem (a : V) : altTrans hT a ∈ T := by
  rw [altTrans_def]; exact (Classical.choose_spec (hT.2 a)).1.1

@[simp]
theorem altTrans_apply_zero (a : V) : altTrans hT a 0 = a := by
  rw [altTrans_def]; exact (Classical.choose_spec (hT.2 a)).1.2

theorem altTrans_eq_iff {a : V} {τ : V ≃ᵃ[ZMod 2] V} :
    altTrans hT a = τ ↔ τ ∈ T ∧ τ 0 = a := by
  constructor
  · rintro rfl; exact ⟨altTrans_mem hT a, altTrans_apply_zero hT a⟩
  · rintro ⟨hmem, hzero⟩
    rw [altTrans_def]
    exact ((Classical.choose_spec (hT.2 a)).2 τ ⟨hmem, hzero⟩).symm

@[simp]
theorem altTrans_zero : altTrans hT 0 = 1 :=
  (altTrans_eq_iff hT).mpr ⟨T.one_mem, rfl⟩

@[simp]
theorem altTrans_mul_self (a : V) : altTrans hT a * altTrans hT a = 1 :=
  hT.1 (altTrans hT a) (altTrans_mem hT a)

@[simp]
theorem altTrans_inv (a : V) : (altTrans hT a)⁻¹ = altTrans hT a :=
  (mul_eq_one_iff_eq_inv.mp (altTrans_mul_self hT a)).symm

/-- The alternative addition `a ∘ b := τ_b(a)` induced by `T`. -/
noncomputable def altAdd (a b : V) : V :=
  altTrans hT b a

theorem altAdd_def (a b : V) : altAdd hT a b = altTrans hT b a := by
  rw [altAdd]

theorem altTrans_mul_altTrans (a b : V) :
    altTrans hT a * altTrans hT b = altTrans hT (altAdd hT b a) := by
  symm
  rw [altTrans_eq_iff]
  refine ⟨T.mul_mem (altTrans_mem hT a) (altTrans_mem hT b), ?_⟩
  simp [altAdd_def]

/-- The linear part `M_a ∈ GL(V, +)` of the translation `τ_a`. -/
noncomputable def altLinearPart (a : V) : V ≃ₗ[ZMod 2] V :=
  (altTrans hT a).linear

theorem altLinearPart_def (a : V) : altLinearPart hT a = (altTrans hT a).linear := by
  rw [altLinearPart]

/-- Decomposition `x ∘ a = M_a(x) + a`. -/
theorem altAdd_eq_linearPart_add (x a : V) :
    altAdd hT x a = altLinearPart hT a x + a := by
  have hv : altTrans hT a (x +ᵥ (0 : V)) =
      (altTrans hT a).linear x +ᵥ altTrans hT a 0 :=
    (altTrans hT a).map_vadd (0 : V) x
  simpa [altAdd_def, altLinearPart_def] using hv

@[simp]
theorem altLinearPart_zero : altLinearPart hT 0 = 1 := by
  rw [altLinearPart_def, altTrans_zero]; rfl

@[simp]
theorem altLinearPart_mul_self (a : V) : altLinearPart hT a * altLinearPart hT a = 1 :=
  congrArg AffineEquiv.linear (altTrans_mul_self hT a)

@[simp]
theorem altLinearPart_inv (a : V) : (altLinearPart hT a)⁻¹ = altLinearPart hT a :=
  (mul_eq_one_iff_eq_inv.mp (altLinearPart_mul_self hT a)).symm

@[simp]
theorem zero_altAdd (a : V) : altAdd hT 0 a = a := by
  rw [altAdd_def, altTrans_apply_zero]

@[simp]
theorem altAdd_zero (a : V) : altAdd hT a 0 = a := by
  simp [altAdd_def]

@[simp]
theorem altAdd_self (a : V) : altAdd hT a a = 0 := by
  calc
    altAdd hT a a = altTrans hT a (altTrans hT a 0) := by simp [altAdd_def]
    _ = (altTrans hT a * altTrans hT a) 0 := rfl
    _ = 0 := by rw [altTrans_mul_self]; rfl

theorem altAdd_assoc (a b c : V) :
    altAdd hT (altAdd hT a b) c = altAdd hT a (altAdd hT b c) := by
  calc
    altAdd hT (altAdd hT a b) c = (altTrans hT c * altTrans hT b) a := by simp [altAdd_def]
    _ = altTrans hT (altAdd hT b c) a := by rw [altTrans_mul_altTrans]
    _ = altAdd hT a (altAdd hT b c) := rfl

theorem altAdd_comm (a b : V) : altAdd hT a b = altAdd hT b a := by
  have h0 : altAdd hT (altAdd hT a b) (altAdd hT b a) = 0 := by
    calc
      altAdd hT (altAdd hT a b) (altAdd hT b a)
          = altAdd hT a (altAdd hT b (altAdd hT b a)) := altAdd_assoc hT a b (altAdd hT b a)
      _ = altAdd hT a (altAdd hT (altAdd hT b b) a) := by rw [altAdd_assoc]
      _ = 0 := by simp
  calc
    altAdd hT a b = altAdd hT (altAdd hT a b) (altAdd hT (altAdd hT b a) (altAdd hT b a)) := by
      simp
    _ = altAdd hT (altAdd hT (altAdd hT a b) (altAdd hT b a)) (altAdd hT b a) :=
      (altAdd_assoc hT _ _ _).symm
    _ = altAdd hT b a := by rw [h0, zero_altAdd]

theorem altAdd_right_cancel {a b c : V} (h : altAdd hT a c = altAdd hT b c) : a = b := by
  have h' := congrArg (fun z ↦ altAdd hT z c) h
  simpa [altAdd_assoc] using h'

theorem altAdd_left_cancel {a b c : V} (h : altAdd hT a b = altAdd hT a c) : b = c := by
  rw [altAdd_comm hT a b, altAdd_comm hT a c] at h
  exact altAdd_right_cancel hT h

theorem altLinearPart_altAdd (a b : V) :
    altLinearPart hT (altAdd hT a b) = altLinearPart hT a * altLinearPart hT b := by
  rw [altAdd_comm hT a b, altLinearPart_def, altLinearPart_def, altLinearPart_def]
  exact (congrArg AffineEquiv.linear (altTrans_mul_altTrans hT a b)).symm

/-- Type wrapper equipping `V` with the alternative vector space structure `(V, ∘)` so that
`BooleanFunction.ddtEntry` and `BooleanFunction.differentialUniformity` apply directly. -/
structure WithAltOp (hT : IsRegularElemAbelianTwoSubgroup T) where
  /-- Wrap a vector of `V` in `WithAltOp hT`. -/
  ofVal ::
  /-- Unwrap an element of `WithAltOp hT` to its underlying vector in `V`. -/
  val : V

@[simp]
theorem WithAltOp.val_ofVal (x : V) : (WithAltOp.ofVal (hT := hT) x).val = x := rfl

@[simp]
theorem WithAltOp.ofVal_val (x : WithAltOp hT) : WithAltOp.ofVal x.val = x := rfl

@[ext]
theorem WithAltOp.ext {x y : WithAltOp hT} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

noncomputable instance instAddCommGroupWithAltOp : AddCommGroup (WithAltOp hT) where
  zero := ⟨0⟩
  add x y := ⟨altAdd hT x.val y.val⟩
  neg x := x
  nsmul n x := if Even n then ⟨0⟩ else x
  zsmul z x := if Even z then ⟨0⟩ else x
  add_assoc x y z := WithAltOp.ext hT (altAdd_assoc hT x.val y.val z.val)
  zero_add x := WithAltOp.ext hT (zero_altAdd hT x.val)
  add_zero x := WithAltOp.ext hT (altAdd_zero hT x.val)
  add_comm x y := WithAltOp.ext hT (altAdd_comm hT x.val y.val)
  neg_add_cancel x := WithAltOp.ext hT (altAdd_self hT x.val)
  nsmul_zero x := by
    change (if Even 0 then (⟨0⟩ : WithAltOp hT) else x) = ⟨0⟩
    simp
  nsmul_succ n x := by
    change (if Even (n + 1) then (⟨0⟩ : WithAltOp hT) else x) =
      ⟨altAdd hT (if Even n then (⟨0⟩ : WithAltOp hT) else x).val x.val⟩
    by_cases hn : Even n
    · have hn1 : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hn
      split_ifs
      exact WithAltOp.ext hT (zero_altAdd hT x.val).symm
    · have hn1 : Even (n + 1) := by rw [Nat.even_add_one]; exact hn
      split_ifs
      exact WithAltOp.ext hT (altAdd_self hT x.val).symm
  zsmul_zero' x := by
    change (if Even (0 : ℤ) then (⟨0⟩ : WithAltOp hT) else x) = ⟨0⟩
    simp
  zsmul_succ' n x := by
    change (if Even ((n : ℤ) + 1) then (⟨0⟩ : WithAltOp hT) else x) =
      ⟨altAdd hT (if Even (n : ℤ) then (⟨0⟩ : WithAltOp hT) else x).val x.val⟩
    by_cases hn : Even (n : ℤ)
    · have hn1 : ¬ Even ((n : ℤ) + 1) := by rw [Int.even_add_one]; exact not_not.mpr hn
      split_ifs
      exact WithAltOp.ext hT (zero_altAdd hT x.val).symm
    · have hn1 : Even ((n : ℤ) + 1) := by rw [Int.even_add_one]; exact hn
      split_ifs
      exact WithAltOp.ext hT (altAdd_self hT x.val).symm
  zsmul_neg' n x := by
    change (if Even (Int.negSucc n) then (⟨0⟩ : WithAltOp hT) else x) =
      (if Even ((n + 1 : ℕ) : ℤ) then (⟨0⟩ : WithAltOp hT) else x)
    have hiff : Even (Int.negSucc n) ↔ Even ((n + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq, ← Nat.cast_add_one, even_neg]
    split_ifs with h1 h2 h3
    · rfl
    · exact False.elim (h2 (hiff.mp h1))
    · exact False.elim (h1 (hiff.mpr h3))
    · rfl

@[simp]
theorem WithAltOp.val_zero : (0 : WithAltOp hT).val = 0 := rfl

@[simp]
theorem WithAltOp.val_add (x y : WithAltOp hT) : (x + y).val = altAdd hT x.val y.val := rfl

@[simp]
theorem WithAltOp.val_neg (x : WithAltOp hT) : (-x).val = x.val := rfl

@[simp]
theorem WithAltOp.val_sub (x y : WithAltOp hT) : (x - y).val = altAdd hT x.val y.val := by
  rw [sub_eq_add_neg]; rfl

noncomputable instance instModuleZMod2WithAltOp : Module (ZMod 2) (WithAltOp hT) where
  smul c x := if c = 0 then 0 else x
  one_smul x := by
    change (if (1 : ZMod 2) = 0 then (0 : WithAltOp hT) else x) = x
    simp
  mul_smul c d x := by
    change (if c * d = 0 then (0 : WithAltOp hT) else x) =
      (if c = 0 then (0 : WithAltOp hT) else if d = 0 then 0 else x)
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one d with rfl | rfl <;> simp
  smul_zero c := by
    change (if c = 0 then (0 : WithAltOp hT) else 0) = (0 : WithAltOp hT)
    split_ifs <;> rfl
  smul_add c x y := by
    change (if c = 0 then (0 : WithAltOp hT) else x + y) =
      (if c = 0 then (0 : WithAltOp hT) else x) + (if c = 0 then (0 : WithAltOp hT) else y)
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp
  add_smul c d x := by
    change (if c + d = 0 then (0 : WithAltOp hT) else x) =
      (if c = 0 then (0 : WithAltOp hT) else x) + (if d = 0 then (0 : WithAltOp hT) else x)
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one d with rfl | rfl <;>
      simp [WithAltOp.ext_iff, altAdd_self, h11]
  zero_smul x := by
    change (if (0 : ZMod 2) = 0 then (0 : WithAltOp hT) else x) = 0
    simp

@[simp]
theorem WithAltOp.val_smul (c : ZMod 2) (x : WithAltOp hT) :
    (c • x).val = if c = 0 then 0 else x.val := by
  change (if c = 0 then (0 : WithAltOp hT) else x).val = _
  split_ifs <;> rfl

end AltOp

/-! ### Dual Translation Condition, Weak-Key Subspace, and Dimension Bounds -/

section WeakKey

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Embedding of `AGL(V, +)` into `Equiv.Perm V`. -/
def affineToPerm : (V ≃ᵃ[ZMod 2] V) →* Equiv.Perm V where
  toFun := AffineEquiv.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

theorem affineToPerm_def :
    (affineToPerm : (V ≃ᵃ[ZMod 2] V) → Equiv.Perm V) = AffineEquiv.toEquiv := by
  rw [affineToPerm]; rfl

@[simp]
theorem affineToPerm_apply (τ : V ≃ᵃ[ZMod 2] V) (x : V) : affineToPerm τ x = τ x := by
  rw [affineToPerm_def]; rfl

theorem affineToPerm_injective : Function.Injective (affineToPerm (V := V)) := by
  rw [affineToPerm_def]
  exact AffineEquiv.toEquiv_injective

variable {T : Subgroup (V ≃ᵃ[ZMod 2] V)}

/-- The affine group `AGL(V, ∘)`, defined as the normalizer of `T` in `Equiv.Perm V`. -/
def altAGLPerm (_hT : IsRegularElemAbelianTwoSubgroup T) : Subgroup (Equiv.Perm V) :=
  Subgroup.normalizer (T.map affineToPerm : Set (Equiv.Perm V))

theorem altAGLPerm_def (hT : IsRegularElemAbelianTwoSubgroup T) :
    altAGLPerm hT = Subgroup.normalizer (T.map affineToPerm : Set (Equiv.Perm V)) := by
  rw [altAGLPerm]

/-- The general linear group `GL(V, ∘)`, defined as the stabilizer of `0` in `AGL(V, ∘)`. -/
def altGLPerm (hT : IsRegularElemAbelianTwoSubgroup T) : Subgroup (Equiv.Perm V) :=
  altAGLPerm hT ⊓ MulAction.stabilizer (Equiv.Perm V) (0 : V)

theorem altGLPerm_def (hT : IsRegularElemAbelianTwoSubgroup T) :
    altGLPerm hT = altAGLPerm hT ⊓ MulAction.stabilizer (Equiv.Perm V) (0 : V) := by
  rw [altGLPerm]

theorem mem_altGLPerm_iff (hT : IsRegularElemAbelianTwoSubgroup T) {f : Equiv.Perm V} :
    f ∈ altGLPerm hT ↔ f ∈ altAGLPerm hT ∧ f 0 = 0 := by
  rw [altGLPerm_def]; rfl

/-- The dual translation condition `T_+ < AGL(V, ∘)`. -/
@[expose] def IsDualTranslationSubgroup (hT : IsRegularElemAbelianTwoSubgroup T) : Prop :=
  (xorTranslationSubgroup V).map affineToPerm ≤ altAGLPerm hT

theorem isDualTranslationSubgroup_def (hT : IsRegularElemAbelianTwoSubgroup T) :
    IsDualTranslationSubgroup hT =
      ((xorTranslationSubgroup V).map affineToPerm ≤ altAGLPerm hT) := rfl

variable (hT : IsRegularElemAbelianTwoSubgroup T)

/-- The weak-key subspace `W_∘ = { k ∈ V | ∀ x ∈ V, x ∘ k = x + k }`. -/
noncomputable def weakKeySubspace : Submodule (ZMod 2) V where
  carrier := { k : V | ∀ x : V, altAdd hT x k = x + k }
  zero_mem' x := by simp
  add_mem' {a b} ha hb x := by
    have h1 : altAdd hT x a = x + a := ha x
    have h2 : altAdd hT (x + a) b = (x + a) + b := hb (x + a)
    have h3 : altAdd hT a b = a + b := hb a
    calc
      altAdd hT x (a + b) = altAdd hT x (altAdd hT a b) := by rw [h3]
      _ = altAdd hT (altAdd hT x a) b := (altAdd_assoc hT x a b).symm
      _ = x + (a + b) := by rw [h1, h2, add_assoc]
  smul_mem' c {a} ha x := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp
    · simpa using ha x

theorem weakKeySubspace_def :
    (weakKeySubspace hT : Set V) = { k : V | ∀ x : V, altAdd hT x k = x + k } := by
  rw [weakKeySubspace]; rfl

@[simp]
theorem mem_weakKeySubspace_iff {k : V} :
    k ∈ weakKeySubspace hT ↔ ∀ x : V, altAdd hT x k = x + k := by
  rw [← SetLike.mem_coe, weakKeySubspace_def]; rfl

theorem mem_weakKeySubspace_iff_altLinearPart_eq_one {k : V} :
    k ∈ weakKeySubspace hT ↔ altLinearPart hT k = 1 := by
  rw [mem_weakKeySubspace_iff]
  simp only [altAdd_eq_linearPart_add, add_left_inj, LinearEquiv.ext_iff, FunLike.coe_one_eq_id,
    id_eq]

theorem altLinearPart_apply_of_mem_weakKeySubspace (a : V) {w : V}
    (hw : w ∈ weakKeySubspace hT) : altLinearPart hT a w = w := by
  have h1 : altAdd hT w a = altAdd hT a w := altAdd_comm hT w a
  rw [altAdd_eq_linearPart_add, (mem_weakKeySubspace_iff hT).mp hw a, add_comm a w] at h1
  exact add_right_cancel h1

/-- Upper bound in Equation `eq:bound`: if `T ≠ T_+`, then `dim(W_∘) ≤ dim(V) - 2`. -/
theorem finrank_weakKeySubspace_le_sub_two [FiniteDimensional (ZMod 2) V]
    (hne : T ≠ xorTranslationSubgroup V) :
    Module.finrank (ZMod 2) (weakKeySubspace hT) ≤ Module.finrank (ZMod 2) V - 2 := by
  set n := Module.finrank (ZMod 2) V
  set d := Module.finrank (ZMod 2) (weakKeySubspace hT)
  have hd_le : d ≤ n := Submodule.finrank_le (weakKeySubspace hT)
  have hd_ne_n : d ≠ n := by
    intro hdn
    have htop : weakKeySubspace hT = ⊤ := Submodule.eq_top_of_finrank_eq hdn
    apply hne
    ext τ
    simp only [mem_xorTranslationSubgroup_iff]
    constructor
    · intro hτ
      refine ⟨τ 0, ?_⟩
      have heq : altTrans hT (τ 0) = τ := (altTrans_eq_iff hT).mpr ⟨hτ, rfl⟩
      ext x
      have hw : τ 0 ∈ weakKeySubspace hT := by rw [htop]; trivial
      calc
        xorTrans (τ 0) x = x + τ 0 := xorTrans_apply _ _
        _ = altAdd hT x (τ 0) := ((mem_weakKeySubspace_iff hT).mp hw x).symm
        _ = τ x := by rw [altAdd_def, heq]
    · rintro ⟨a, rfl⟩
      have hw : a ∈ weakKeySubspace hT := by rw [htop]; trivial
      have heq : xorTrans a = altTrans hT a := by
        ext x
        rw [xorTrans_apply]
        exact ((mem_weakKeySubspace_iff hT).mp hw x).symm
      rw [heq]
      exact altTrans_mem hT a
  have hd_ne_pred : d ≠ n - 1 := by
    intro hd1
    have hlt : d < n := by omega
    have hne_top : weakKeySubspace hT ≠ ⊤ := fun htop ↦ by
      have : d = n := by dsimp [d, n]; rw [htop, finrank_top]
      omega
    obtain ⟨v, hv⟩ : ∃ v : V, v ∉ weakKeySubspace hT := by
      by_contra hall
      push Not at hall
      exact hne_top (Submodule.eq_top_iff'.mpr hall)
    have hsup_fin :
        Module.finrank (ZMod 2)
          (weakKeySubspace hT ⊔ Submodule.span (ZMod 2) {v} : Submodule (ZMod 2) V) = d + 1 :=
      Submodule.finrank_sup_span_singleton hv
    have hsup_top :
        (weakKeySubspace hT ⊔ Submodule.span (ZMod 2) {v} : Submodule (ZMod 2) V) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by omega)
    have hMv_v : altLinearPart hT v v = v := by
      have h0 : altAdd hT v v = 0 := altAdd_self hT v
      rw [altAdd_eq_linearPart_add] at h0
      exact zmod2_eq_of_add_eq_zero (by rwa [add_comm] at h0)
    have hMv_one : altLinearPart hT v = 1 := by
      ext x
      have hx : x ∈ (weakKeySubspace hT ⊔ Submodule.span (ZMod 2) {v} : Submodule (ZMod 2) V) := by
        rw [hsup_top]; trivial
      rw [Submodule.mem_sup] at hx
      obtain ⟨w, hw, u, hu, rfl⟩ := hx
      rw [Submodule.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      simp [altLinearPart_apply_of_mem_weakKeySubspace hT v hw, hMv_v]
    exact hv ((mem_weakKeySubspace_iff_altLinearPart_eq_one hT).mpr hMv_one)
  omega

/-- `W_∘` viewed as a linear subspace of `(V, ∘)` (`WithAltOp hT`), matching `sec1_intro.tex`
L55 ("`W_∘` is a vector subspace of both `(V, +)` and `(V, ∘)`"). -/
noncomputable def weakKeyAltSubspace : Submodule (ZMod 2) (WithAltOp hT) where
  carrier := { k : WithAltOp hT | k.val ∈ weakKeySubspace hT }
  zero_mem' := (weakKeySubspace hT).zero_mem
  add_mem' {a b} ha hb := by
    change altAdd hT a.val b.val ∈ weakKeySubspace hT
    rw [(mem_weakKeySubspace_iff hT).mp hb a.val]
    exact (weakKeySubspace hT).add_mem ha hb
  smul_mem' c {a} ha := by
    change (c • a).val ∈ weakKeySubspace hT
    rw [WithAltOp.val_smul]
    split_ifs
    · exact (weakKeySubspace hT).zero_mem
    · exact ha

theorem weakKeyAltSubspace_def :
    (weakKeyAltSubspace hT : Set (WithAltOp hT)) =
      { k : WithAltOp hT | k.val ∈ weakKeySubspace hT } := by
  rw [weakKeyAltSubspace]; rfl

@[simp]
theorem mem_weakKeyAltSubspace_iff {k : WithAltOp hT} :
    k ∈ weakKeyAltSubspace hT ↔ k.val ∈ weakKeySubspace hT := by
  rw [← SetLike.mem_coe, weakKeyAltSubspace_def]; rfl

end WeakKey

/-! ### Induced Product and Error Space (`prop:info_prod`) -/

section Product

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {T : Subgroup (V ≃ᵃ[ZMod 2] V)} (hT : IsRegularElemAbelianTwoSubgroup T)

/-- The induced product `a · b := a + b + (a ∘ b)`. -/
noncomputable def altMul (a b : V) : V :=
  a + b + altAdd hT a b

theorem altMul_def (a b : V) : altMul hT a b = a + b + altAdd hT a b := by
  rw [altMul]

theorem altMul_eq_linearPart_add_self (x a : V) :
    altMul hT x a = altLinearPart hT a x + x := by
  rw [altMul_def, altAdd_eq_linearPart_add]
  calc
    x + a + (altLinearPart hT a x + a)
        = (altLinearPart hT a x + x) + (a + a) := by abel
    _ = altLinearPart hT a x + x := by rw [zmod2_add_self, add_zero]

@[simp]
theorem altMul_self (a : V) : altMul hT a a = 0 := by
  simp [altMul_def, zmod2_add_self]

@[simp]
theorem zero_altMul (a : V) : altMul hT 0 a = 0 := by
  simp [altMul_def, zmod2_add_self]

@[simp]
theorem altMul_zero (a : V) : altMul hT a 0 = 0 := by
  simp [altMul_def, zmod2_add_self]

theorem altMul_comm (a b : V) : altMul hT a b = altMul hT b a := by
  simp only [altMul_def, add_comm a b, altAdd_comm hT a b]

theorem altMul_smul_left (c : ZMod 2) (x a : V) :
    altMul hT (c • x) a = c • altMul hT x a := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

theorem altMul_smul_right (c : ZMod 2) (x a : V) :
    altMul hT x (c • a) = c • altMul hT x a := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

theorem add_eq_altAdd_add_altMul (x y : V) :
    x + y = altAdd hT x y + altMul hT x y := by
  rw [altMul_def, add_comm (x + y), ← add_assoc, zmod2_add_self, zero_add]

/-- The error set `U_∘ = { a · b | a, b ∈ V }`. -/
noncomputable def errorSet : Set V :=
  { w : V | ∃ a b : V, altMul hT a b = w }

theorem errorSet_def : errorSet hT = { w : V | ∃ a b : V, altMul hT a b = w } := by
  rw [errorSet]

@[simp]
theorem mem_errorSet_iff {w : V} : w ∈ errorSet hT ↔ ∃ a b : V, altMul hT a b = w := by
  rw [errorSet_def]; rfl

theorem altMul_mem_errorSet (a b : V) : altMul hT a b ∈ errorSet hT :=
  (mem_errorSet_iff hT).mpr ⟨a, b, rfl⟩

/-- The error subspace spanned by `U_∘` in `(V, +)`. -/
noncomputable def errorSubspace : Submodule (ZMod 2) V :=
  Submodule.span (ZMod 2) (errorSet hT)

theorem errorSubspace_def : errorSubspace hT = Submodule.span (ZMod 2) (errorSet hT) := by
  rw [errorSubspace]

private lemma conj_xorTrans_altTrans (hDual : IsDualTranslationSubgroup hT) (a b : V) :
    xorTrans a * altTrans hT b * xorTrans a = altTrans hT (altAdd hT a b + a) := by
  have hmem_a : affineToPerm (xorTrans a) ∈ (xorTranslationSubgroup V).map affineToPerm :=
    ⟨xorTrans a, xorTrans_mem_xorTranslationSubgroup a, rfl⟩
  have hnorm := (Subgroup.mem_normalizer_iff.mp (hDual hmem_a)
    (affineToPerm (altTrans hT b))).mp ⟨altTrans hT b, altTrans_mem hT b, rfl⟩
  rw [Subgroup.mem_map] at hnorm
  rcases hnorm with ⟨τ, hτT, hτeq⟩
  have hconj_eq : xorTrans a * altTrans hT b * xorTrans a = τ := by
    apply affineToPerm_injective
    calc
      affineToPerm (xorTrans a * altTrans hT b * xorTrans a)
          = affineToPerm (xorTrans a) * affineToPerm (altTrans hT b) *
              affineToPerm (xorTrans a) := by simp [map_mul]
      _ = affineToPerm (xorTrans a) * affineToPerm (altTrans hT b) *
            (affineToPerm (xorTrans a))⁻¹ := by rw [← map_inv, xorTrans_inv]
      _ = affineToPerm τ := hτeq.symm
  rw [hconj_eq]
  symm
  rw [altTrans_eq_iff]
  refine ⟨hτT, ?_⟩
  have h0 := congrArg (fun f : V ≃ᵃ[ZMod 2] V ↦ f 0) hconj_eq
  simpa [altAdd_def] using h0.symm

/-- Under the dual translation condition `T_+ < AGL(V, ∘)`, `a ↦ M_a` is a group homomorphism
`(V, +) → GL(V, +)`. -/
theorem altLinearPart_add (hDual : IsDualTranslationSubgroup hT) (a b : V) :
    altLinearPart hT (a + b) = altLinearPart hT a * altLinearPart hT b := by
  have h1 : ∀ c : V, altLinearPart hT (altAdd hT a c + a) = altLinearPart hT c := by
    intro c
    have h := congrArg AffineEquiv.linear (conj_xorTrans_altTrans hT hDual a c)
    change (1 : V ≃ₗ[ZMod 2] V) * (altTrans hT c).linear * 1 =
      altLinearPart hT (altAdd hT a c + a) at h
    rw [one_mul, mul_one, ← altLinearPart_def] at h
    exact h.symm
  have h2 := h1 (altAdd hT a b)
  have hcancel : altAdd hT a (altAdd hT a b) + a = b + a := by
    rw [← altAdd_assoc, altAdd_self, zero_altAdd]
  rw [hcancel, add_comm b a] at h2
  rw [h2, altLinearPart_altAdd]

/-- `U_∘ ⊆ W_∘` (Proposition `prop:info_prod`, item 2). -/
theorem altMul_mem_weakKeySubspace (hDual : IsDualTranslationSubgroup hT) (a b : V) :
    altMul hT a b ∈ weakKeySubspace hT := by
  rw [mem_weakKeySubspace_iff_altLinearPart_eq_one, altMul_def,
    altLinearPart_add hT hDual, altLinearPart_add hT hDual, altLinearPart_altAdd]
  rw [← altLinearPart_altAdd, altLinearPart_mul_self]

theorem errorSubspace_le_weakKeySubspace (hDual : IsDualTranslationSubgroup hT) :
    errorSubspace hT ≤ weakKeySubspace hT := by
  rw [errorSubspace_def, Submodule.span_le]
  intro w hw
  rcases (mem_errorSet_iff hT).mp hw with ⟨a, b, rfl⟩
  exact altMul_mem_weakKeySubspace hT hDual a b

/-- Left distributivity of `·` over `+` (Proposition `prop:info_prod`, item 1). -/
theorem altMul_add_left (x y a : V) :
    altMul hT (x + y) a = altMul hT x a + altMul hT y a := by
  simp only [altMul_eq_linearPart_add_self, map_add]
  abel

/-- Right distributivity of `·` over `+` (Proposition `prop:info_prod`, item 1). -/
theorem altMul_add_right (x a b : V) :
    altMul hT x (a + b) = altMul hT x a + altMul hT x b := by
  rw [altMul_comm hT x (a + b), altMul_add_left hT a b x,
    altMul_comm hT a x, altMul_comm hT b x]

/-- Nilpotency of class two: `(x · y) · z = 0` (Proposition `prop:info_prod`, item 5). -/
theorem altMul_altMul_left (hDual : IsDualTranslationSubgroup hT) (x y z : V) :
    altMul hT (altMul hT x y) z = 0 := by
  rw [altMul_eq_linearPart_add_self,
    altLinearPart_apply_of_mem_weakKeySubspace hT z (altMul_mem_weakKeySubspace hT hDual x y),
    zmod2_add_self]

/-- Nilpotency of class two: `x · (y · z) = 0` (Proposition `prop:info_prod`, item 5). -/
theorem altMul_altMul_right (hDual : IsDualTranslationSubgroup hT) (x y z : V) :
    altMul hT x (altMul hT y z) = 0 := by
  rw [altMul_comm, altMul_altMul_left hT hDual]

/-! ### Lower Bound in Equation `eq:bound` -/

private lemma even_finrank_sub_radical_of_alt_form {U : Type*} [AddCommGroup U]
    [Module (ZMod 2) U] [FiniteDimensional (ZMod 2) U]
    (β : U →ₗ[ZMod 2] U →ₗ[ZMod 2] ZMod 2) (halt : ∀ x : U, β x x = 0) :
    Even (Module.finrank (ZMod 2) U - Module.finrank (ZMod 2) (LinearMap.ker β)) := by
  induction hn : Module.finrank (ZMod 2) U using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    let R : Submodule (ZMod 2) U := LinearMap.ker β
    have hR_iff : ∀ a : U, a ∈ R ↔ ∀ x : U, β x a = 0 := by
      intro a
      rw [LinearMap.mem_ker, LinearMap.ext_iff]
      refine ⟨fun ha x ↦ ?_, fun ha x ↦ ?_⟩
      · have hax : β a x = 0 := ha x
        have h0 := halt (x + a)
        simp only [map_add, LinearMap.add_apply, halt x, halt a, zero_add, add_zero, hax] at h0
        exact h0
      · have h0 := halt (x + a)
        simp only [map_add, LinearMap.add_apply, halt x, halt a, zero_add, add_zero, ha x] at h0
        exact h0
    by_cases hR : R = ⊤
    · rw [show LinearMap.ker β = ⊤ from hR, finrank_top, hn, Nat.sub_self]
      exact Even.zero
    · obtain ⟨u, hu⟩ : ∃ u : U, u ∉ R := by
        by_contra hall; push Not at hall; exact hR (Submodule.eq_top_iff'.mpr hall)
      rw [hR_iff] at hu
      have hu' : ∃ v : U, β v u ≠ 0 := by
        by_contra h0; push Not at h0; exact hu h0
      obtain ⟨v, hvu_ne⟩ := hu'
      have hvu : β v u = 1 := by
        rcases zmod2_eq_zero_or_one (β v u) with h0 | h1
        · exact False.elim (hvu_ne h0)
        · exact h1
      have huv : β u v = 1 := by
        have h0 := halt (u + v)
        simp only [map_add, LinearMap.add_apply, halt u, halt v, zero_add, add_zero] at h0
        rw [hvu, add_comm] at h0
        rcases zmod2_eq_zero_or_one (β u v) with h | h
        · rw [h, zero_add] at h0; exact absurd h0 (by decide)
        · exact h
      let W : Submodule (ZMod 2) U := LinearMap.ker (β u) ⊓ LinearMap.ker (β v)
      have hdecomp : ∀ x : U,
          x = (β v x • u + β u x • v) + (x + β v x • u + β u x • v) := fun x ↦ by
        calc
          x = x + (β v x • u + β v x • u) + (β u x • v + β u x • v) := by
            simp [zmod2_add_self]
          _ = (β v x • u + β u x • v) + (x + β v x • u + β u x • v) := by abel
      have hW_mem : ∀ x : U, x + β v x • u + β u x • v ∈ W := fun x ↦ by
        simp only [W, Submodule.mem_inf, LinearMap.mem_ker, map_add, map_smul, halt u, halt v,
          huv, hvu, smul_eq_mul, mul_zero, mul_one, add_zero]
        exact ⟨zmod2_add_self (β u x), zmod2_add_self (β v x)⟩
      let S : Submodule (ZMod 2) U := Submodule.span (ZMod 2) {u, v}
      have hsup_top : W ⊔ S = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro x
        rw [Submodule.mem_sup]
        refine ⟨x + β v x • u + β u x • v, hW_mem x, β v x • u + β u x • v, ?_, ?_⟩
        · exact add_mem
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        · rw [add_comm]
          exact (hdecomp x).symm
      have hinf_bot : W ⊓ S = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro z hz
        rcases Submodule.mem_inf.mp hz with ⟨hzW, hzS⟩
        rw [Submodule.mem_span_pair] at hzS
        obtain ⟨a, b, rfl⟩ := hzS
        have hzu : β u (a • u + b • v) = 0 := (Submodule.mem_inf.mp hzW).1
        have hzv : β v (a • u + b • v) = 0 := (Submodule.mem_inf.mp hzW).2
        simp only [map_add, map_smul, halt u, halt v, huv, hvu, smul_eq_mul, mul_zero, mul_one,
          zero_add, add_zero] at hzu hzv
        simp [hzu, hzv]
      have hS_fin : Module.finrank (ZMod 2) S = 2 := by
        have hv_not : v ∉ Submodule.span (ZMod 2) ({u} : Set U) := by
          rw [Submodule.mem_span_singleton]
          rintro ⟨c, rfl⟩
          simp [halt u] at hvu
        have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hvu
        have hspan_u : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({u} : Set U)) = 1 :=
          finrank_span_singleton hu_ne
        have hpair : S = Submodule.span (ZMod 2) ({u} : Set U) ⊔
            Submodule.span (ZMod 2) ({v} : Set U) := by
          simp [S, Submodule.span_insert]
        rw [hpair, Submodule.finrank_sup_span_singleton hv_not, hspan_u]
      have hdim_W : Module.finrank (ZMod 2) W + 2 = n := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq W S
        rw [hsup_top, hinf_bot, finrank_top, finrank_bot, hS_fin, hn] at h1
        omega
      let βW : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x ↦ (β x.1).comp W.subtype
          map_add' := fun x y ↦ by ext z; simp
          map_smul' := fun c x ↦ by ext z; simp }
      have hlt : Module.finrank (ZMod 2) W < n := by omega
      have hIH := ih (Module.finrank (ZMod 2) W) hlt βW (fun x ↦ halt x.1) rfl
      let RW : Submodule (ZMod 2) W := LinearMap.ker βW
      have hRW_iff : ∀ a : W, a ∈ RW ↔ ∀ x : W, βW x a = 0 := by
        intro a
        rw [LinearMap.mem_ker, LinearMap.ext_iff]
        refine ⟨fun ha x ↦ ?_, fun ha x ↦ ?_⟩
        · have hax : βW a x = 0 := ha x
          have h0 : βW (x + a) (x + a) = 0 := halt (x.1 + a.1)
          have hx0 : βW x x = 0 := halt x.1
          have ha0 : βW a a = 0 := halt a.1
          simp only [map_add, LinearMap.add_apply, hx0, ha0, zero_add, add_zero, hax] at h0
          exact h0
        · have h0 : βW (x + a) (x + a) = 0 := halt (x.1 + a.1)
          have hx0 : βW x x = 0 := halt x.1
          have ha0 : βW a a = 0 := halt a.1
          simp only [map_add, LinearMap.add_apply, hx0, ha0, zero_add, add_zero, ha x] at h0
          exact h0
      have hR_le_W : R ≤ W := by
        intro a ha
        rw [hR_iff] at ha
        simp only [W, Submodule.mem_inf, LinearMap.mem_ker]
        exact ⟨ha u, ha v⟩
      have hRW_eq : RW = R.comap W.subtype := by
        ext a
        rw [hRW_iff, Submodule.mem_comap, Submodule.subtype_apply, hR_iff]
        constructor
        · intro ha x
          have hmemW : x + β v x • u + β u x • v ∈ W := hW_mem x
          have hau : β u a.1 = 0 := (Submodule.mem_inf.mp a.2).1
          have hav : β v a.1 = 0 := (Submodule.mem_inf.mp a.2).2
          have hβ_eval : ∀ w : W, β w.1 a.1 = βW w a := fun _ ↦ rfl
          rw [hdecomp x, map_add, map_add, map_smul, map_smul, LinearMap.add_apply,
            LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
            hβ_eval ⟨_, hmemW⟩, ha ⟨_, hmemW⟩, hau, hav]
          simp
        · intro ha x
          exact ha x.1
      have hR_fin : Module.finrank (ZMod 2) RW = Module.finrank (ZMod 2) R := by
        rw [hRW_eq]
        exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hR_le_W)
      have hR_le_W_fin : Module.finrank (ZMod 2) R ≤ Module.finrank (ZMod 2) W := by
        rw [← hR_fin]; exact Submodule.finrank_le RW
      change Even (Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) RW) at hIH
      rw [hR_fin] at hIH
      have hsub_eq : n - Module.finrank (ZMod 2) R =
          (Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) R) + 2 := by omega
      rw [hsub_eq]
      exact hIH.add (by decide)

/-- Lower bound in Equation `eq:bound`: if `2 ≤ dim(V)` and `T_+ < AGL(V, ∘)`, then
`2 - (dim(V) mod 2) ≤ dim(W_∘)`. -/
theorem two_sub_mod_le_finrank_weakKeySubspace [FiniteDimensional (ZMod 2) V]
    (hn : 2 ≤ Module.finrank (ZMod 2) V) (hDual : IsDualTranslationSubgroup hT) :
    2 - Module.finrank (ZMod 2) V % 2 ≤ Module.finrank (ZMod 2) (weakKeySubspace hT) := by
  classical
  set n := Module.finrank (ZMod 2) V
  set d := Module.finrank (ZMod 2) (weakKeySubspace hT)
  have hd_ge_1 : 1 ≤ d := by
    by_cases hW_bot : weakKeySubspace hT = ⊥
    · exfalso
      obtain ⟨a, ha⟩ : ∃ a : V, a ≠ 0 := by
        by_contra h0; push Not at h0
        have : n = 0 := by
          have : Subsingleton V := ⟨fun x y ↦ by rw [h0 x, h0 y]⟩
          exact Module.finrank_zero_of_subsingleton
        omega
      have ha_mem : a ∈ weakKeySubspace hT := by
        rw [mem_weakKeySubspace_iff]
        intro x
        have hmem : altMul hT x a ∈ weakKeySubspace hT := altMul_mem_weakKeySubspace hT hDual x a
        rw [hW_bot, Submodule.mem_bot, altMul_def] at hmem
        exact zmod2_eq_of_add_eq_zero hmem
      rw [hW_bot, Submodule.mem_bot] at ha_mem
      exact ha ha_mem
    · obtain ⟨a, ha_mem, ha_ne⟩ : ∃ a ∈ weakKeySubspace hT, a ≠ 0 := by
        by_contra h0; push Not at h0
        apply hW_bot
        rw [Submodule.eq_bot_iff]
        exact h0
      have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a} : Set V)) = 1 :=
        finrank_span_singleton ha_ne
      have h2 : Submodule.span (ZMod 2) ({a} : Set V) ≤ weakKeySubspace hT :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem)
      have h3 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a} : Set V)) ≤
          Module.finrank (ZMod 2) (weakKeySubspace hT) := Submodule.finrank_mono h2
      dsimp [d]
      omega
  by_cases hmod : n % 2 = 1
  · omega
  · have hmod0 : n % 2 = 0 := by omega
    have hd_ne_1 : d ≠ 1 := by
      intro hd1
      obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ : ∃ w₀ ∈ weakKeySubspace hT, w₀ ≠ 0 := by
        by_contra h0; push Not at h0
        have hbot : weakKeySubspace hT = ⊥ := (Submodule.eq_bot_iff _).mpr h0
        have : d = 0 := by dsimp [d]; rw [hbot, finrank_bot]
        omega
      have hW_span : weakKeySubspace hT = Submodule.span (ZMod 2) {w₀} := by
        symm
        apply Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₀_mem))
        rw [finrank_span_singleton hw₀_ne]
        exact hd1.symm
      have hW_cases : ∀ w ∈ weakKeySubspace hT, w = 0 ∨ w = w₀ := by
        intro w hw
        rw [hW_span, Submodule.mem_span_singleton] at hw
        obtain ⟨c, rfl⟩ := hw
        rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp
      let bfun : V → V → ZMod 2 := fun x y ↦ if altMul hT x y = 0 then 0 else 1
      have hbfun_spec : ∀ x y : V, altMul hT x y = bfun x y • w₀ := by
        intro x y
        rcases hW_cases (altMul hT x y) (altMul_mem_weakKeySubspace hT hDual x y) with h0 | h1
        · simp [bfun, h0]
        · simp [bfun, h1]
      have hbfun_inj : ∀ c₁ c₂ : ZMod 2, c₁ • w₀ = c₂ • w₀ → c₁ = c₂ := by
        intro c₁ c₂ hc
        rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one c₂ with rfl | rfl <;> simp_all
      let β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x ↦
            { toFun := fun y ↦ bfun x y
              map_add' := fun y₁ y₂ ↦ hbfun_inj _ _ (by
                rw [← hbfun_spec x (y₁ + y₂), altMul_add_right hT,
                  hbfun_spec x y₁, hbfun_spec x y₂, add_smul])
              map_smul' := fun c y ↦ hbfun_inj _ _ (by
                simp only [RingHom.id_apply, smul_eq_mul, mul_smul, ← hbfun_spec]
                exact altMul_smul_right hT c x y) }
          map_add' := fun x₁ x₂ ↦ by
            ext y
            exact hbfun_inj _ _ (by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
              rw [← hbfun_spec (x₁ + x₂) y, altMul_add_left hT,
                hbfun_spec x₁ y, hbfun_spec x₂ y, add_smul])
          map_smul' := fun c x ↦ by
            ext y
            exact hbfun_inj _ _ (by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
                smul_eq_mul, mul_smul, ← hbfun_spec]
              exact altMul_smul_left hT c x y) }
      have heven := even_finrank_sub_radical_of_alt_form β (fun x ↦ by simp [β, bfun])
      have hrad : LinearMap.ker β = weakKeySubspace hT := by
        ext a
        rw [LinearMap.mem_ker, LinearMap.ext_iff, mem_weakKeySubspace_iff]
        constructor
        · intro ha x
          have hxa : bfun a x = 0 := ha x
          have hmul : altMul hT a x = 0 := by rw [hbfun_spec, hxa, zero_smul]
          rw [altMul_comm, altMul_def] at hmul
          exact zmod2_eq_of_add_eq_zero hmul
        · intro ha x
          have hmul : altMul hT a x = 0 := by
            rw [altMul_comm, altMul_def, ha x, zmod2_add_self]
          have h0 : bfun a x • w₀ = (0 : ZMod 2) • w₀ := by
            rw [← hbfun_spec, hmul, zero_smul]
          exact hbfun_inj _ _ h0
      change Even (n - Module.finrank (ZMod 2) (LinearMap.ker β)) at heven
      rw [hrad] at heven
      change Even (n - d) at heven
      rw [Nat.even_iff] at heven
      omega
    omega

end Product

/-! ### Automorphism Group $H_\circ$, Fixed Subspaces, and Conjugation (`sec2_parall.tex`) -/

section Automorphisms

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {T : Subgroup (V ≃ᵃ[ZMod 2] V)} (hT : IsRegularElemAbelianTwoSubgroup T)

/-- The subgroup `H_∘ = { f ∈ GL(V, +) | ∀ a b, f (a ∘ b) = f a ∘ f b }` of linear automorphisms
compatible with the alternative operation `∘`. -/
noncomputable def altAutGroup : Subgroup (V ≃ₗ[ZMod 2] V) where
  carrier := { f : V ≃ₗ[ZMod 2] V | ∀ a b : V, f (altAdd hT a b) = altAdd hT (f a) (f b) }
  one_mem' _ _ := rfl
  mul_mem' {f g} hf hg a b := by
    change f (g (altAdd hT a b)) = altAdd hT (f (g a)) (f (g b))
    rw [hg, hf]
  inv_mem' {f} hf a b := by
    apply f.injective
    have h1 : f (f⁻¹ (altAdd hT a b)) = altAdd hT a b := f.apply_symm_apply _
    have h2 : f (f⁻¹ a) = a := f.apply_symm_apply _
    have h3 : f (f⁻¹ b) = b := f.apply_symm_apply _
    rw [h1, hf, h2, h3]

theorem altAutGroup_def :
    (altAutGroup hT : Set (V ≃ₗ[ZMod 2] V)) =
      { f : V ≃ₗ[ZMod 2] V | ∀ a b : V, f (altAdd hT a b) = altAdd hT (f a) (f b) } := by
  rw [altAutGroup]; rfl

theorem mem_altAutGroup_iff {f : V ≃ₗ[ZMod 2] V} :
    f ∈ altAutGroup hT ↔ ∀ a b : V, f (altAdd hT a b) = altAdd hT (f a) (f b) := by
  rw [← SetLike.mem_coe, altAutGroup_def]; rfl

/-- Remark (`sec2_parall.tex`): `f ∈ H_∘` iff `f` preserves the induced product `·`. -/
theorem mem_altAutGroup_iff_altMul {f : V ≃ₗ[ZMod 2] V} :
    f ∈ altAutGroup hT ↔ ∀ a b : V, f (altMul hT a b) = altMul hT (f a) (f b) := by
  rw [mem_altAutGroup_iff]
  constructor
  · intro hf a b
    simp only [altMul_def, map_add, hf]
  · intro hf a b
    have hab := hf a b
    simp only [altMul_def, map_add] at hab
    exact add_left_cancel hab

/-- Equivalence `H_∘ = GL(V, +) ∩ GL(V, ∘)` (`sec2_parall.tex`). -/
theorem mem_altAutGroup_iff_mem_altGLPerm {f : V ≃ₗ[ZMod 2] V} :
    f ∈ altAutGroup hT ↔ f.toEquiv ∈ altGLPerm hT := by
  rw [mem_altAutGroup_iff, mem_altGLPerm_iff]
  refine ⟨fun hf ↦ ⟨?_, f.map_zero⟩, fun ⟨hnorm, _⟩ a b ↦ ?_⟩
  · rw [altAGLPerm_def, Subgroup.mem_normalizer_iff]
    intro π
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨altTrans hT (f (τ 0)), altTrans_mem hT _, ?_⟩
      have hτ_eq : altTrans hT (τ 0) = τ := (altTrans_eq_iff hT).mpr ⟨hτ, rfl⟩
      ext x
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, affineToPerm_apply,
        LinearEquiv.coe_toEquiv, Equiv.Perm.inv_def, LinearEquiv.coe_symm_toEquiv]
      calc
        altTrans hT (f (τ 0)) x = altAdd hT x (f (τ 0)) := rfl
        _ = altAdd hT (f (f.symm x)) (f (τ 0)) := by simp
        _ = f (altAdd hT (f.symm x) (τ 0)) := (hf (f.symm x) (τ 0)).symm
        _ = f (τ (f.symm x)) := by rw [altAdd_def, hτ_eq]
    · intro hconj
      rcases hconj with ⟨τ, hτ, hτeq⟩
      refine ⟨altTrans hT (f.symm (τ 0)), altTrans_mem hT _, ?_⟩
      have hτ_eq : altTrans hT (τ 0) = τ := (altTrans_eq_iff hT).mpr ⟨hτ, rfl⟩
      ext x
      have hx := congrArg (fun g : Equiv.Perm V ↦ f.symm (g (f x))) hτeq
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, affineToPerm_apply,
        LinearEquiv.coe_toEquiv, Equiv.Perm.inv_def, LinearEquiv.coe_symm_toEquiv,
        LinearEquiv.symm_apply_apply] at hx
      calc
        altTrans hT (f.symm (τ 0)) x = altAdd hT x (f.symm (τ 0)) := rfl
        _ = f.symm (f (altAdd hT x (f.symm (τ 0)))) := (f.symm_apply_apply _).symm
        _ = f.symm (altAdd hT (f x) (τ 0)) := by rw [hf, f.apply_symm_apply]
        _ = f.symm (τ (f x)) := by rw [altAdd_def, hτ_eq]
        _ = π x := hx
  · have hmem := (Subgroup.mem_normalizer_iff.mp hnorm
      (affineToPerm (altTrans hT b))).mp ⟨altTrans hT b, altTrans_mem hT b, rfl⟩
    rw [Subgroup.mem_map] at hmem
    rcases hmem with ⟨τ, hτ, hτeq⟩
    have h0 := congrArg (fun g : Equiv.Perm V ↦ g 0) hτeq
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, affineToPerm_apply,
      LinearEquiv.coe_toEquiv, Equiv.Perm.inv_def, LinearEquiv.coe_symm_toEquiv,
      map_zero, altTrans_apply_zero] at h0
    have hτ_eq : altTrans hT (f b) = τ := (altTrans_eq_iff hT).mpr ⟨hτ, h0⟩
    have hfa := congrArg (fun g : Equiv.Perm V ↦ g (f a)) hτeq
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, affineToPerm_apply,
      LinearEquiv.coe_toEquiv, Equiv.Perm.inv_def, LinearEquiv.coe_symm_toEquiv,
      LinearEquiv.symm_apply_apply] at hfa
    rw [← hτ_eq] at hfa
    exact hfa.symm

/-- Lemma `lem:spazi_fissi` (`sec2_parall.tex`): every `f ∈ H_∘` stabilizes `W_∘`. -/
theorem weakKeySubspace_map_eq_of_mem_altAutGroup {f : V ≃ₗ[ZMod 2] V}
    (hf : f ∈ altAutGroup hT) :
    Submodule.map f.toLinearMap (weakKeySubspace hT) = weakKeySubspace hT := by
  have hle : ∀ g : V ≃ₗ[ZMod 2] V, g ∈ altAutGroup hT →
      Submodule.map g.toLinearMap (weakKeySubspace hT) ≤ weakKeySubspace hT := by
    rintro g hg _ ⟨k, hk, rfl⟩
    rw [SetLike.mem_coe, mem_weakKeySubspace_iff] at hk
    rw [mem_weakKeySubspace_iff]
    intro x
    calc
      altAdd hT x (g k) = altAdd hT (g (g.symm x)) (g k) := by simp
      _ = g (altAdd hT (g.symm x) k) := ((mem_altAutGroup_iff hT).mp hg (g.symm x) k).symm
      _ = g (g.symm x + k) := by rw [hk]
      _ = x + g k := by simp
  refine le_antisymm (hle f hf) fun y hy ↦ ?_
  have hinv := hle f⁻¹ ((altAutGroup hT).inv_mem hf) ⟨y, hy, rfl⟩
  exact ⟨f⁻¹ y, hinv, f.apply_symm_apply y⟩

/-- Lemma `lem:spazi_fissi` (`sec2_parall.tex`): every `f ∈ H_∘` stabilizes `U_∘`. -/
theorem errorSet_image_eq_of_mem_altAutGroup {f : V ≃ₗ[ZMod 2] V}
    (hf : f ∈ altAutGroup hT) :
    f '' errorSet hT = errorSet hT := by
  have hsub : ∀ g : V ≃ₗ[ZMod 2] V, g ∈ altAutGroup hT → g '' errorSet hT ⊆ errorSet hT := by
    rintro g hg _ ⟨w, hw, rfl⟩
    rcases (mem_errorSet_iff hT).mp hw with ⟨a, b, rfl⟩
    exact (mem_errorSet_iff hT).mpr ⟨g a, g b, ((mem_altAutGroup_iff_altMul hT).mp hg a b).symm⟩
  refine Set.Subset.antisymm (hsub f hf) fun y hy ↦ ?_
  have hinv := hsub f⁻¹ ((altAutGroup hT).inv_mem hf) ⟨y, hy, rfl⟩
  exact ⟨f⁻¹ y, hinv, f.apply_symm_apply y⟩

/-- Lemma `lem:spazi_fissi` (`sec2_parall.tex`): every `f ∈ H_∘` stabilizes the span of `U_∘`. -/
theorem errorSubspace_map_eq_of_mem_altAutGroup {f : V ≃ₗ[ZMod 2] V}
    (hf : f ∈ altAutGroup hT) :
    Submodule.map f.toLinearMap (errorSubspace hT) = errorSubspace hT := by
  rw [errorSubspace_def, Submodule.map_span]
  change Submodule.span (ZMod 2) (f '' errorSet hT) = Submodule.span (ZMod 2) (errorSet hT)
  rw [errorSet_image_eq_of_mem_altAutGroup hT hf]

/-- Lemma `lem:coniugio_ho` (`sec2_parall.tex`): if `g ∈ GL(V, +)` conjugates `T₁` to `T₂`, then
`H_{∘₂} = g H_{∘₁} g⁻¹`. -/
theorem altAutGroup_conj_eq (g : V ≃ₗ[ZMod 2] V)
    {T₁ T₂ : Subgroup (V ≃ᵃ[ZMod 2] V)}
    (hT₁ : IsRegularElemAbelianTwoSubgroup T₁)
    (hT₂ : IsRegularElemAbelianTwoSubgroup T₂)
    (hConj : T₂ = T₁.map (MulAut.conj g.toAffineEquiv)) :
    altAutGroup hT₂ = (altAutGroup hT₁).map (MulAut.conj g) := by
  have hinv_aff : (g.toAffineEquiv)⁻¹ = g.symm.toAffineEquiv := by
    ext x; rfl
  have haltAdd_conj : ∀ a b : V,
      altAdd hT₂ a b = g (altAdd hT₁ (g.symm a) (g.symm b)) := by
    intro a b
    have hmem : (MulAut.conj g.toAffineEquiv) (altTrans hT₁ (g.symm b)) ∈ T₂ := by
      rw [hConj]
      exact ⟨altTrans hT₁ (g.symm b), altTrans_mem hT₁ _, rfl⟩
    have h0 : (MulAut.conj g.toAffineEquiv) (altTrans hT₁ (g.symm b)) 0 = b := by
      simp [MulAut.conj_apply, hinv_aff]
    have htrans := (altTrans_eq_iff hT₂).mpr ⟨hmem, h0⟩
    have ha := congrArg (fun τ : V ≃ᵃ[ZMod 2] V ↦ τ a) htrans
    simpa [altAdd_def, MulAut.conj_apply, hinv_aff] using ha
  ext f
  simp only [Subgroup.mem_map]
  rw [mem_altAutGroup_iff]
  constructor
  · intro hf
    refine ⟨g⁻¹ * f * g, ?_, ?_⟩
    · rw [mem_altAutGroup_iff]
      intro u v
      change g.symm (f (g (altAdd hT₁ u v))) =
        altAdd hT₁ (g.symm (f (g u))) (g.symm (f (g v)))
      apply g.injective
      rw [g.apply_symm_apply]
      have hgu : g.symm (g u) = u := g.symm_apply_apply u
      have hgv : g.symm (g v) = v := g.symm_apply_apply v
      calc
        f (g (altAdd hT₁ u v)) = f (g (altAdd hT₁ (g.symm (g u)) (g.symm (g v)))) := by
          rw [hgu, hgv]
        _ = f (altAdd hT₂ (g u) (g v)) := by rw [← haltAdd_conj]
        _ = altAdd hT₂ (f (g u)) (f (g v)) := hf (g u) (g v)
        _ = g (altAdd hT₁ (g.symm (f (g u))) (g.symm (f (g v)))) := haltAdd_conj _ _
    · change g * (g⁻¹ * f * g) * g⁻¹ = f
      rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
  · rintro ⟨h, hh, rfl⟩ a b
    rw [mem_altAutGroup_iff] at hh
    change g (h (g.symm (altAdd hT₂ a b))) =
      altAdd hT₂ (g (h (g.symm a))) (g (h (g.symm b)))
    rw [haltAdd_conj, haltAdd_conj]
    simp only [LinearEquiv.symm_apply_apply]
    exact congrArg g (hh (g.symm a) (g.symm b))

end Automorphisms

end Papers.arxiv_2403_20059
