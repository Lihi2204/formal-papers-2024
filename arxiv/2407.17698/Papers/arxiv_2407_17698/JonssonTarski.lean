module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Equidecomposable magmas",
   arXiv:2407.17698, https://arxiv.org/abs/2407.17698, DOI:
   https://doi.org/10.1007/s00012-020-00685-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17698.FullAndSplit
public import Papers.arxiv_2407_17698.DiamondAndPresentationExamples
public import Papers.arxiv_2407_17698.NonEMagmaExamples

import Mathlib.Data.Finset.Card

/-!
# Jónsson–Tarski Algebras, Free Generation, Theorem 5, and Non-Freeness

Formalization under standard Lean axioms of Example 5.5 (`JonssonTarskiAlg`), the JT algebra
characterization in Example 8.7 (`ExempNonEmagma`), and Remark 8.12 (`LastJonssonTarski`) of
Carles Cardó, *Equidecomposable magmas*, Algebra Universalis 81, 57 (2020), `arXiv:2407.17698v1`.

Main components:
1. `JonssonTarski`, `JonssonTarskiHom`, `JonssonTarskiEquiv` (`≃jt`), and characterization via
   `IsEquidecAddMagma` and `AddMagma.IsFull`.
2. Concrete JT instances on `PUnit`, `SeqMagma X`, `PNatDiamondMagma`, and `NonEMagmaJT`.
3. `JTSubalgebra`, cyclic generation (`exists_singleton_closure_eq_top`), and
   `PNatDiamondMagma` 1-vs-2 generator contrast (`jtClosure_singleton_two` vs
   `not_closure_singleton_eq_top`).
4. `JonssonTarski.IsFreelyGeneratedBy`, `NonEMagmaJT` (`isFreelyGeneratedBy_singleton_nil`),
   and Jónsson–Tarski (1961) Thm 5 (`nonempty_jonssonTarskiEquiv_of_finite_isFreelyGeneratedBy`).
5. Non-freeness of `PNatDiamondMagma`, `PUnit`, `SeqMagma X`, `C_{3_+}`, and full cyclic magmas.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2407_17698

/-! ### 1. Jónsson–Tarski Algebras, Morphisms, and Full-Equidec Characterization -/

/-- A Jónsson–Tarski (Cantor) algebra `(M; +, projL, projR)` of type `(2, 1, 1)` satisfying
`projL (x + y) = x`, `projR (x + y) = y`, and `projL z + projR z = z`. -/
class JonssonTarski (M : Type*) extends Add M where
  /-- Left component projection `p : M → M`. -/
  projL : M → M
  /-- Right component projection `q : M → M`. -/
  projR : M → M
  /-- First cancellation axiom `p (x + y) = x`. -/
  projL_add : ∀ x y : M, projL (x + y) = x
  /-- Second cancellation axiom `q (x + y) = y`. -/
  projR_add : ∀ x y : M, projR (x + y) = y
  /-- Decomposition axiom `p z + q z = z`. -/
  projL_add_projR : ∀ z : M, projL z + projR z = z

attribute [local simp, local grind =] JonssonTarski.projL_add JonssonTarski.projR_add
  JonssonTarski.projL_add_projR

namespace JonssonTarski

section Basic
variable {M : Type*} [JonssonTarski M]

theorem projL_eq_of_forall_add {p : M → M} (hp : ∀ x y : M, p (x + y) = x) : p = projL :=
  funext fun z ↦ by conv_lhs => rw [← projL_add_projR z]; exact hp _ _

theorem projR_eq_of_forall_add {q : M → M} (hq : ∀ x y : M, q (x + y) = y) : q = projR :=
  funext fun z ↦ by conv_lhs => rw [← projL_add_projR z]; exact hq _ _

/-- Two `JonssonTarski` structures on `M` with identical addition coincide. -/
theorem ext_of_toAdd_eq {M : Type*} {J₁ J₂ : JonssonTarski M} (h : J₁.toAdd = J₂.toAdd) :
    J₁ = J₂ := by
  have hp : J₁.projL = J₂.projL := funext fun z ↦ by
    calc J₁.projL z = J₁.projL (J₂.toAdd.add (J₂.projL z) (J₂.projR z)) :=
          congrArg J₁.projL (J₂.projL_add_projR z).symm
      _ = J₁.projL (J₁.toAdd.add (J₂.projL z) (J₂.projR z)) := by rw [h]
      _ = J₂.projL z := J₁.projL_add _ _
  have hq : J₁.projR = J₂.projR := funext fun z ↦ by
    calc J₁.projR z = J₁.projR (J₂.toAdd.add (J₂.projL z) (J₂.projR z)) :=
          congrArg J₁.projR (J₂.projL_add_projR z).symm
      _ = J₁.projR (J₁.toAdd.add (J₂.projL z) (J₂.projR z)) := by rw [h]
      _ = J₂.projR z := J₁.projR_add _ _
  cases J₁; cases J₂; cases h; cases hp; cases hq; rfl

theorem projL_eq_and_projR_eq_iff {z x y : M} : projL z = x ∧ projR z = y ↔ x + y = z :=
  ⟨fun ⟨hx, hy⟩ ↦ by rw [← hx, ← hy, projL_add_projR], fun h ↦ by subst h; simp⟩

theorem projL_surjective : Function.Surjective (projL (M := M)) := fun x ↦ ⟨x + x, projL_add x x⟩
theorem projR_surjective : Function.Surjective (projR (M := M)) := fun y ↦ ⟨y + y, projR_add y y⟩

variable (M) in
/-- Every Jónsson–Tarski algebra is an equidecomposable additive magma. -/
theorem isEquidecAddMagma : IsEquidecAddMagma M where
  eq_of_add_eq_add {x y x' y'} h :=
    ⟨by rw [← projL_add x y, h, projL_add], by rw [← projR_add x y, h, projR_add]⟩

variable (M) in
/-- Every Jónsson–Tarski algebra is a full additive magma. -/
theorem isFull : AddMagma.IsFull M :=
  (AddMagma.isFull_def M).mpr fun z ↦ ⟨projL z, projR z, (projL_add_projR z).symm⟩

/-- Construct a `JonssonTarski` algebra from an equidecomposable and full additive magma. -/
@[expose, instance_reducible]
noncomputable def ofIsEquidecOfIsFull (M : Type*) [inst : Add M] [IsEquidecAddMagma M]
    (hfull : AddMagma.IsFull M) : JonssonTarski M where
  toAdd := inst
  projL z := Classical.choose (hfull.isDecomposable z)
  projR z := Classical.choose (Classical.choose_spec (hfull.isDecomposable z))
  projL_add x y := IsEquidecAddMagma.left
    (Classical.choose_spec (Classical.choose_spec (hfull.isDecomposable (x + y)))).symm
  projR_add x y := IsEquidecAddMagma.right
    (Classical.choose_spec (Classical.choose_spec (hfull.isDecomposable (x + y)))).symm
  projL_add_projR z :=
    (Classical.choose_spec (Classical.choose_spec (hfull.isDecomposable z))).symm

@[simp] theorem toAdd_ofIsEquidecOfIsFull (M : Type*) [inst : Add M] [IsEquidecAddMagma M]
    (hfull : AddMagma.IsFull M) : (ofIsEquidecOfIsFull M hfull).toAdd = inst := by rfl

end Basic
end JonssonTarski

/-- A fixed additive magma `(M, +)` expands to a Jónsson–Tarski algebra iff it is
equidecomposable and full. -/
theorem nonempty_jonssonTarski_on_iff (M : Type*) [inst : Add M] :
    Nonempty { J : JonssonTarski M // J.toAdd = inst } ↔
      IsEquidecAddMagma M ∧ AddMagma.IsFull M := by
  refine ⟨fun ⟨⟨J, hJ⟩⟩ ↦ ?_,
    fun ⟨_, hfull⟩ ↦ ⟨⟨JonssonTarski.ofIsEquidecOfIsFull M hfull, rfl⟩⟩⟩
  have heq : @IsEquidecAddMagma M J.toAdd := @JonssonTarski.isEquidecAddMagma M J
  have hfull : @AddMagma.IsFull M J.toAdd := @JonssonTarski.isFull M J
  cases hJ; exact ⟨heq, hfull⟩

/-- A type `M` admits a Jónsson–Tarski algebra structure iff it admits an equidecomposable,
full additive magma structure. -/
theorem nonempty_jonssonTarski_iff (M : Type*) :
    Nonempty (JonssonTarski M) ↔ ∃ (_ : Add M), IsEquidecAddMagma M ∧ AddMagma.IsFull M :=
  ⟨fun ⟨J⟩ ↦ ⟨J.toAdd, JonssonTarski.isEquidecAddMagma M, JonssonTarski.isFull M⟩,
    fun ⟨_, _, hfull⟩ ↦ ⟨JonssonTarski.ofIsEquidecOfIsFull M hfull⟩⟩

/-- Any additive magma homomorphism between Jónsson–Tarski algebras preserves `projL`. -/
@[simp, grind =] theorem AddHom.map_projL {M N : Type*} [JonssonTarski M] [JonssonTarski N]
    (f : M →ₙ+ N) (z : M) : f (JonssonTarski.projL z) = JonssonTarski.projL (f z) := by
  have h := congrArg JonssonTarski.projL (congrArg f (JonssonTarski.projL_add_projR z))
  rwa [map_add, JonssonTarski.projL_add] at h

/-- Any additive magma homomorphism between Jónsson–Tarski algebras preserves `projR`. -/
@[simp, grind =] theorem AddHom.map_projR {M N : Type*} [JonssonTarski M] [JonssonTarski N]
    (f : M →ₙ+ N) (z : M) : f (JonssonTarski.projR z) = JonssonTarski.projR (f z) := by
  have h := congrArg JonssonTarski.projR (congrArg f (JonssonTarski.projL_add_projR z))
  rwa [map_add, JonssonTarski.projR_add] at h

/-- Homomorphisms of Jónsson–Tarski algebras preserving `+`, `projL`, and `projR`. -/
structure JonssonTarskiHom (M N : Type*) [JonssonTarski M] [JonssonTarski N]
    extends M →ₙ+ N where
  /-- Preservation of `JonssonTarski.projL`. -/
  map_projL' : ∀ z : M, toFun (JonssonTarski.projL z) = JonssonTarski.projL (toFun z) :=
    AddHom.map_projL ⟨toFun, map_add'⟩
  /-- Preservation of `JonssonTarski.projR`. -/
  map_projR' : ∀ z : M, toFun (JonssonTarski.projR z) = JonssonTarski.projR (toFun z) :=
    AddHom.map_projR ⟨toFun, map_add'⟩

namespace JonssonTarskiHom
variable {M N P : Type*} [JonssonTarski M] [JonssonTarski N] [JonssonTarski P]

instance instFunLike : FunLike (JonssonTarskiHom M N) M N where
  coe f := f.toFun
  coe_injective f g h := by rcases f with ⟨⟨_, _⟩, _, _⟩; rcases g with ⟨⟨_, _⟩, _, _⟩; congr

instance instAddHomClass : AddHomClass (JonssonTarskiHom M N) M N where
  map_add f := f.map_add'

@[ext] theorem ext {f g : JonssonTarskiHom M N} (h : ∀ x : M, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem toAddHom_apply (f : JonssonTarskiHom M N) (x : M) : f.toAddHom x = f x :=
  by rfl
@[simp, grind =] theorem map_projL (f : JonssonTarskiHom M N) (z : M) :
    f (JonssonTarski.projL z) = JonssonTarski.projL (f z) := f.map_projL' z
@[simp, grind =] theorem map_projR (f : JonssonTarskiHom M N) (z : M) :
    f (JonssonTarski.projR z) = JonssonTarski.projR (f z) := f.map_projR' z

/-- Upgrade an additive magma homomorphism `f : M →ₙ+ N` to a `JonssonTarskiHom M N`. -/
def ofAddHom (f : M →ₙ+ N) : JonssonTarskiHom M N :=
  { toAddHom := f, map_projL' := AddHom.map_projL f, map_projR' := AddHom.map_projR f }

@[simp, grind =] theorem ofAddHom_apply (f : M →ₙ+ N) (x : M) : ofAddHom f x = f x := by rfl

variable (M) in
/-- Identity Jónsson–Tarski homomorphism. -/
def id : JonssonTarskiHom M M := ofAddHom (AddHom.id M)

@[simp, grind =] theorem id_apply (x : M) : id M x = x := by rfl

/-- Composition of Jónsson–Tarski homomorphisms. -/
def comp (g : JonssonTarskiHom N P) (f : JonssonTarskiHom M N) : JonssonTarskiHom M P :=
  ofAddHom (g.toAddHom.comp f.toAddHom)

@[simp, grind =] theorem comp_apply (g : JonssonTarskiHom N P) (f : JonssonTarskiHom M N)
    (x : M) : comp g f x = g (f x) := by rfl

end JonssonTarskiHom

/-- Isomorphisms of Jónsson–Tarski algebras preserving `+`, `projL`, and `projR`. -/
structure JonssonTarskiEquiv (M N : Type*) [JonssonTarski M] [JonssonTarski N]
    extends M ≃+ N where
  /-- Preservation of `JonssonTarski.projL`. -/
  map_projL' : ∀ z : M, toFun (JonssonTarski.projL z) = JonssonTarski.projL (toFun z) :=
    AddHom.map_projL ⟨toFun, map_add'⟩
  /-- Preservation of `JonssonTarski.projR`. -/
  map_projR' : ∀ z : M, toFun (JonssonTarski.projR z) = JonssonTarski.projR (toFun z) :=
    AddHom.map_projR ⟨toFun, map_add'⟩

/-- Notation for Jónsson–Tarski algebra isomorphisms. -/
scoped infixr:25 " ≃jt " => JonssonTarskiEquiv

namespace JonssonTarskiEquiv
variable {M N P : Type*} [JonssonTarski M] [JonssonTarski N] [JonssonTarski P]

instance instEquivLike : EquivLike (M ≃jt N) M N where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    rcases e₁ with ⟨⟨⟨_, _, _, _⟩, _⟩, _, _⟩
    rcases e₂ with ⟨⟨⟨_, _, _, _⟩, _⟩, _, _⟩; congr

instance instAddEquivClass : AddEquivClass (M ≃jt N) M N where
  map_add e := e.map_add'

@[ext] theorem ext {e₁ e₂ : M ≃jt N} (h : ∀ x : M, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
@[simp, grind =] theorem toAddEquiv_apply (e : M ≃jt N) (x : M) : e.toAddEquiv x = e x := by rfl
@[simp, grind =] theorem map_projL (e : M ≃jt N) (z : M) :
    e (JonssonTarski.projL z) = JonssonTarski.projL (e z) := e.map_projL' z
@[simp, grind =] theorem map_projR (e : M ≃jt N) (z : M) :
    e (JonssonTarski.projR z) = JonssonTarski.projR (e z) := e.map_projR' z

/-- Underlying `JonssonTarskiHom` of a `JonssonTarskiEquiv`. -/
def toJonssonTarskiHom (e : M ≃jt N) : JonssonTarskiHom M N :=
  { toAddHom := e.toAddEquiv.toAddHom, map_projL' := e.map_projL', map_projR' := e.map_projR' }

@[simp, grind =] theorem toJonssonTarskiHom_apply (e : M ≃jt N) (x : M) :
    e.toJonssonTarskiHom x = e x := by rfl

/-- Upgrade an additive magma isomorphism `e : M ≃+ N` to a `JonssonTarskiEquiv`. -/
def ofAddEquiv (e : M ≃+ N) : M ≃jt N where
  toAddEquiv := e
  map_projL' := AddHom.map_projL e.toAddHom
  map_projR' := AddHom.map_projR e.toAddHom

@[simp, grind =] theorem ofAddEquiv_apply (e : M ≃+ N) (x : M) : ofAddEquiv e x = e x := by rfl
@[simp, grind =] theorem toAddEquiv_ofAddEquiv (e : M ≃+ N) : (ofAddEquiv e).toAddEquiv = e := by
  rfl

variable (M) in
/-- Identity Jónsson–Tarski isomorphism. -/
def refl : M ≃jt M := ofAddEquiv (AddEquiv.refl M)

@[simp, grind =] theorem refl_apply (x : M) : refl M x = x := by rfl

/-- Inverse Jónsson–Tarski isomorphism. -/
def symm (e : M ≃jt N) : N ≃jt M := ofAddEquiv e.toAddEquiv.symm

@[simp, grind =] theorem symm_apply_apply (e : M ≃jt N) (x : M) : e.symm (e x) = x := e.left_inv x
@[simp, grind =] theorem apply_symm_apply (e : M ≃jt N) (y : N) :
    e (e.symm y) = y := e.right_inv y

/-- Composition of Jónsson–Tarski isomorphisms. -/
def trans (e₁ : M ≃jt N) (e₂ : N ≃jt P) : M ≃jt P :=
  ofAddEquiv (e₁.toAddEquiv.trans e₂.toAddEquiv)

@[simp, grind =] theorem trans_apply (e₁ : M ≃jt N) (e₂ : N ≃jt P) (x : M) :
    trans e₁ e₂ x = e₂ (e₁ x) := by rfl

theorem nonempty_of_addEquiv (h : Nonempty (M ≃+ N)) : Nonempty (M ≃jt N) :=
  let ⟨e⟩ := h; ⟨ofAddEquiv e⟩
theorem nonempty_addEquiv_of (h : Nonempty (M ≃jt N)) : Nonempty (M ≃+ N) :=
  let ⟨e⟩ := h; ⟨e.toAddEquiv⟩
theorem nonempty_iff_nonempty_addEquiv : Nonempty (M ≃jt N) ↔ Nonempty (M ≃+ N) :=
  ⟨nonempty_addEquiv_of, nonempty_of_addEquiv⟩

end JonssonTarskiEquiv

/-! ### 2. Concrete Jónsson–Tarski Algebras -/

/-- The trivial one-element Jónsson–Tarski algebra `PUnit`. -/
instance PUnit.instJonssonTarski : JonssonTarski PUnit where
  toAdd := inferInstance
  projL _ := PUnit.unit
  projR _ := PUnit.unit
  projL_add _ _ := rfl
  projR_add _ _ := rfl
  projL_add_projR _ := rfl

/-- Constructive Jónsson–Tarski structure on `SeqMagma X` via even and odd subsequences. -/
instance SeqMagma.instJonssonTarski (X : Type*) : JonssonTarski (SeqMagma X) where
  toAdd := SeqMagma.instAdd X
  projL s := ⟨fun k ↦ s.seq (2 * k)⟩
  projR s := ⟨fun k ↦ s.seq (2 * k + 1)⟩
  projL_add x y := SeqMagma.ext <| funext fun k ↦ SeqMagma.seq_add_two_mul x y k
  projR_add x y := SeqMagma.ext <| funext fun k ↦ SeqMagma.seq_add_two_mul_add_one x y k
  projL_add_projR z := SeqMagma.ext <| funext fun n ↦ by
    rw [SeqMagma.seq_add]; split_ifs <;> exact congrArg z.seq (by omega)

@[simp, grind =] theorem SeqMagma.seq_projL {X : Type*} (s : SeqMagma X) (k : ℕ) :
    (JonssonTarski.projL s).seq k = s.seq (2 * k) := by rfl
@[simp, grind =] theorem SeqMagma.seq_projR {X : Type*} (s : SeqMagma X) (k : ℕ) :
    (JonssonTarski.projR s).seq k = s.seq (2 * k + 1) := by rfl

/-- Jónsson–Tarski algebra structure $\widetilde{\mathbb{N}}_\diamond$ on `PNatDiamondMagma`. -/
noncomputable instance PNatDiamondMagma.instJonssonTarski : JonssonTarski PNatDiamondMagma :=
  { toAdd := PNatDiamondMagma.instAdd
    __ := JonssonTarski.ofIsEquidecOfIsFull PNatDiamondMagma PNatDiamondMagma.isFull }

@[simp, grind =] theorem PNatDiamondMagma.projL_two :
    JonssonTarski.projL (⟨2⟩ : PNatDiamondMagma) = ⟨1⟩ := by
  rw [← one_add_two, JonssonTarski.projL_add]

@[simp, grind =] theorem PNatDiamondMagma.projR_two :
    JonssonTarski.projR (⟨2⟩ : PNatDiamondMagma) = ⟨2⟩ := by
  conv_lhs => rw [← one_add_two, JonssonTarski.projR_add]

/-- Jónsson–Tarski algebra structure on `NonEMagmaJT`. -/
noncomputable instance NonEMagmaJT.instJonssonTarski : JonssonTarski NonEMagmaJT :=
  { toAdd := NonEMagmaJT.instAdd
    __ := JonssonTarski.ofIsEquidecOfIsFull NonEMagmaJT NonEMagmaJT.isFull }

@[simp, grind =] theorem NonEMagmaJT.projL_gen (w : List Bool) :
    JonssonTarski.projL (gen w) = gen (false :: w) := by
  rw [gen_eq_add w, JonssonTarski.projL_add]

@[simp, grind =] theorem NonEMagmaJT.projR_gen (w : List Bool) :
    JonssonTarski.projR (gen w) = gen (true :: w) := by
  rw [gen_eq_add w, JonssonTarski.projR_add]

/-! ### 3. Jónsson–Tarski Subalgebras and Cyclic Generation -/

/-- A subalgebra of a Jónsson–Tarski algebra `(M; +, projL, projR)`. -/
@[ext] structure JTSubalgebra (M : Type*) [JonssonTarski M] where
  /-- Underlying subset of `M`. -/
  carrier : Set M
  /-- Closure under binary magma addition. -/
  add_mem' : ∀ {x y : M}, x ∈ carrier → y ∈ carrier → x + y ∈ carrier
  /-- Closure under left projection `projL`. -/
  projL_mem' : ∀ {z : M}, z ∈ carrier → JonssonTarski.projL z ∈ carrier
  /-- Closure under right projection `projR`. -/
  projR_mem' : ∀ {z : M}, z ∈ carrier → JonssonTarski.projR z ∈ carrier

namespace JTSubalgebra
section Basic
variable {M : Type*} [JonssonTarski M]

instance instSetLike : SetLike (JTSubalgebra M) M where
  coe := JTSubalgebra.carrier
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr

theorem add_mem (K : JTSubalgebra M) {x y : M} (hx : x ∈ K) (hy : y ∈ K) : x + y ∈ K :=
  K.add_mem' hx hy
theorem projL_mem (K : JTSubalgebra M) {z : M} (hz : z ∈ K) : JonssonTarski.projL z ∈ K :=
  K.projL_mem' hz
theorem projR_mem (K : JTSubalgebra M) {z : M} (hz : z ∈ K) : JonssonTarski.projR z ∈ K :=
  K.projR_mem' hz

/-- Underlying additive submagma `AddSubsemigroup M` of a `JTSubalgebra M`. -/
def toAddSubsemigroup (K : JTSubalgebra M) : AddSubsemigroup M := ⟨K.carrier, K.add_mem'⟩

@[simp] theorem coe_toAddSubsemigroup (K : JTSubalgebra M) :
    (K.toAddSubsemigroup : Set M) = K := by rfl
@[simp, grind =] theorem mem_toAddSubsemigroup {K : JTSubalgebra M} {x : M} :
    x ∈ K.toAddSubsemigroup ↔ x ∈ K := by rfl

/-- Smallest JT subalgebra generated by a subset `S : Set M`. -/
def closure (S : Set M) : JTSubalgebra M where
  carrier := ⋂ K ∈ {K : JTSubalgebra M | S ⊆ K}, (K : Set M)
  add_mem' hx hy := Set.mem_iInter₂.mpr fun K hK ↦
    K.add_mem (Set.mem_iInter₂.mp hx K hK) (Set.mem_iInter₂.mp hy K hK)
  projL_mem' hz := Set.mem_iInter₂.mpr fun K hK ↦ K.projL_mem (Set.mem_iInter₂.mp hz K hK)
  projR_mem' hz := Set.mem_iInter₂.mpr fun K hK ↦ K.projR_mem (Set.mem_iInter₂.mp hz K hK)

theorem subset_closure {S : Set M} : S ⊆ closure S :=
  fun _ hx ↦ Set.mem_iInter₂.mpr fun _ hK ↦ hK hx
theorem closure_subset_iff {S : Set M} {K : JTSubalgebra M} : (closure S : Set M) ⊆ K ↔ S ⊆ K :=
  ⟨fun h ↦ subset_closure.trans h, fun h _ hx ↦ Set.mem_iInter₂.mp hx K h⟩

instance instCompleteLattice : CompleteLattice (JTSubalgebra M) where
  le K₁ K₂ := (K₁ : Set M) ⊆ K₂
  lt K₁ K₂ := (K₁ : Set M) ⊂ K₂
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  lt_iff_le_not_ge _ _ := @lt_iff_le_not_ge (Set M) _ _ _
  le_antisymm _ _ h₁ h₂ := SetLike.coe_injective (Set.Subset.antisymm h₁ h₂)
  sup K₁ K₂ := closure ((K₁ : Set M) ∪ K₂)
  le_sup_left _ _ := Set.subset_union_left.trans subset_closure
  le_sup_right _ _ := Set.subset_union_right.trans subset_closure
  sup_le _ _ _ h₁ h₂ := closure_subset_iff.mpr (Set.union_subset h₁ h₂)
  inf K₁ K₂ := ⟨K₁ ∩ K₂, fun hx hy ↦ ⟨K₁.add_mem hx.1 hy.1, K₂.add_mem hx.2 hy.2⟩,
    fun hz ↦ ⟨K₁.projL_mem hz.1, K₂.projL_mem hz.2⟩,
    fun hz ↦ ⟨K₁.projR_mem hz.1, K₂.projR_mem hz.2⟩⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  sSup S := closure (⋃ K ∈ S, (K : Set M))
  isLUB_sSup _ :=
    ⟨fun _ hK ↦ (Set.subset_biUnion_of_mem (u := fun K : JTSubalgebra M ↦ (K : Set M)) hK).trans
        subset_closure,
      fun _ hb ↦ closure_subset_iff.mpr (Set.iUnion₂_subset fun _ hK ↦ hb hK)⟩
  sInf S := ⟨⋂ K ∈ S, (K : Set M),
    fun hx hy ↦ Set.mem_iInter₂.mpr fun K hK ↦
      K.add_mem (Set.mem_iInter₂.mp hx K hK) (Set.mem_iInter₂.mp hy K hK),
    fun hz ↦ Set.mem_iInter₂.mpr fun K hK ↦ K.projL_mem (Set.mem_iInter₂.mp hz K hK),
    fun hz ↦ Set.mem_iInter₂.mpr fun K hK ↦ K.projR_mem (Set.mem_iInter₂.mp hz K hK)⟩
  isGLB_sInf _ :=
    ⟨fun _ hK _ hx ↦ Set.mem_iInter₂.mp hx _ hK,
      fun _ hb _ hx ↦ Set.mem_iInter₂.mpr fun _ hK ↦ hb hK hx⟩
  top := ⟨Set.univ, fun _ _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial⟩
  le_top _ _ _ := trivial
  bot := ⟨∅, False.elim, fun h ↦ h, fun h ↦ h⟩
  bot_le _ _ h := False.elim h

@[simp, norm_cast] theorem coe_top : ((⊤ : JTSubalgebra M) : Set M) = Set.univ := by rfl
@[simp, norm_cast] theorem coe_bot : ((⊥ : JTSubalgebra M) : Set M) = ∅ := by rfl
@[simp] theorem mem_top (x : M) : x ∈ (⊤ : JTSubalgebra M) := trivial
@[simp] theorem notMem_bot (x : M) : x ∉ (⊥ : JTSubalgebra M) := id
theorem closure_le {S : Set M} {K : JTSubalgebra M} : closure S ≤ K ↔ S ⊆ K := closure_subset_iff

theorem closure_induction {S : Set M} {p : M → Prop} {x : M} (hx : x ∈ closure S)
    (mem : ∀ y ∈ S, p y) (add : ∀ y z : M, p y → p z → p (y + z))
    (projL : ∀ z : M, p z → p (JonssonTarski.projL z))
    (projR : ∀ z : M, p z → p (JonssonTarski.projR z)) : p x :=
  (closure_le (K := ⟨{y | p y}, @add, @projL, @projR⟩)).mpr mem hx

@[simp] theorem closure_empty : closure (∅ : Set M) = ⊥ :=
  le_bot_iff.mp (closure_le.mpr (Set.empty_subset _))

theorem eq_top_iff' (K : JTSubalgebra M) : K = ⊤ ↔ ∀ x : M, x ∈ K :=
  ⟨fun h _ ↦ h.symm ▸ trivial, fun h ↦ top_le_iff.mp fun x _ ↦ h x⟩

theorem addSubsemigroup_closure_le (S : Set M) :
    AddSubsemigroup.closure S ≤ (closure S).toAddSubsemigroup :=
  AddSubsemigroup.closure_le.mpr subset_closure

/-- Two additive homomorphisms out of a JT algebra agreeing on a generating set coincide. -/
theorem addHom_ext {N : Type*} [JonssonTarski N] {S : Set M} (hS : closure S = ⊤)
    {f g : M →ₙ+ N} (h : ∀ x ∈ S, f x = g x) : f = g := by
  let K : JTSubalgebra M :=
    { carrier := {z : M | f z = g z}
      add_mem' := fun hx hy ↦ by
        change f (_ + _) = g (_ + _); rw [map_add, map_add, hx, hy]
      projL_mem' := fun hz ↦ by
        change f (JonssonTarski.projL _) = g (JonssonTarski.projL _)
        rw [AddHom.map_projL, AddHom.map_projL, hz]
      projR_mem' := fun hz ↦ by
        change f (JonssonTarski.projR _) = g (JonssonTarski.projR _)
        rw [AddHom.map_projR, AddHom.map_projR, hz] }
  have htop : K = ⊤ := top_le_iff.mp (hS ▸ closure_le.mpr fun x hx ↦ h x hx)
  ext z; exact (htop.symm ▸ trivial : z ∈ K)

/-- Two `JonssonTarskiHom`s agreeing on a generating set `S` coincide everywhere. -/
theorem hom_ext {N : Type*} [JonssonTarski N] {S : Set M} (hS : closure S = ⊤)
    {f g : JonssonTarskiHom M N} (h : ∀ x ∈ S, f x = g x) : f = g :=
  DFunLike.ext f g fun z ↦
    DFunLike.congr_fun (addHom_ext hS (f := f.toAddHom) (g := g.toAddHom) h) z

end Basic

private lemma closure_insert_add_erase_eq_top {M : Type*} [JonssonTarski M] [DecidableEq M]
    {S : Finset M} {x y : M} (hS : closure (S : Set M) = ⊤) :
    closure ((insert (x + y) ((S.erase x).erase y) : Finset M) : Set M) = ⊤ := by
  refine top_le_iff.mp (hS ▸ closure_le.mpr fun z hz ↦ ?_)
  have hm : x + y ∈ closure ((insert (x + y) ((S.erase x).erase y) : Finset M) : Set M) :=
    subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  by_cases hzx : z = x
  · subst hzx; simpa using (closure _).projL_mem hm
  · by_cases hzy : z = y
    · subst hzy; simpa using (closure _).projR_mem hm
    · exact subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩)))

/-- Any nonempty finitely generated Jónsson–Tarski algebra is cyclic (Example 5.5). -/
theorem exists_singleton_closure_eq_top {M : Type*} [JonssonTarski M] [Nonempty M]
    (S : Finset M) (hS : closure (S : Set M) = ⊤) : ∃ g : M, closure {g} = ⊤ := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases Nat.lt_trichotomy n 1 with h0 | rfl | hge2
    · have hempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hempty; rw [Finset.coe_empty, closure_empty] at hS
      obtain ⟨m⟩ := ‹Nonempty M›
      exact absurd (hS.symm ▸ trivial : m ∈ (⊥ : JTSubalgebra M)) (notMem_bot m)
    · obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hcard; exact ⟨g, by simpa using hS⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      let S' : Finset M := insert (x + y) ((S.erase x).erase y)
      have hcard_er : ((S.erase x).erase y).card = n - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
          Finset.card_erase_of_mem hx, hcard]; omega
      have hcard' : S'.card < n := (Finset.card_insert_le _ _).trans_lt (by rw [hcard_er]; omega)
      exact ih S'.card hcard' S' (closure_insert_add_erase_eq_top hS) rfl

theorem exists_singleton_closure_eq_top_of_finite {M : Type*} [JonssonTarski M] [Nonempty M]
    {S : Set M} (hSfin : S.Finite) (hS : closure S = ⊤) : ∃ g : M, closure {g} = ⊤ :=
  exists_singleton_closure_eq_top hSfin.toFinset (by simpa using hS)

end JTSubalgebra

/-- In $\widetilde{\mathbb{N}}_\diamond$, `{2}` generates the whole JT algebra (Example 5.5). -/
theorem PNatDiamondMagma.jtClosure_singleton_two :
    JTSubalgebra.closure {(⟨2⟩ : PNatDiamondMagma)} = ⊤ := by
  let K := JTSubalgebra.closure {(⟨2⟩ : PNatDiamondMagma)}
  have h2 : (⟨2⟩ : PNatDiamondMagma) ∈ K := JTSubalgebra.subset_closure rfl
  have h1 : (⟨1⟩ : PNatDiamondMagma) ∈ K := by
    simpa [PNatDiamondMagma.projL_two] using K.projL_mem h2
  have htop : (⊤ : AddSubsemigroup PNatDiamondMagma) ≤ K.toAddSubsemigroup := by
    rw [← PNatDiamondMagma.closure_one_two_eq_top]
    exact AddSubsemigroup.closure_le.mpr fun z hz ↦ by rcases hz with rfl | rfl <;> assumption
  exact (JTSubalgebra.eq_top_iff' K).mpr fun z ↦ htop trivial

/-- As a magma, $\mathbb{N}_\diamond$ cannot be generated by any single element (Example 5.5). -/
theorem PNatDiamondMagma.not_closure_singleton_eq_top :
    ∀ z : PNatDiamondMagma, AddSubsemigroup.closure {z} ≠ ⊤ := by
  intro z htop
  by_cases hz : z = ⟨1⟩
  · subst hz
    let S : AddSubsemigroup PNatDiamondMagma := ⟨{⟨1⟩}, by rintro _ _ rfl rfl; exact one_add_one⟩
    have hmem : (⟨2⟩ : PNatDiamondMagma) ∈ S :=
      (AddSubsemigroup.closure_le (S := S)).mpr Set.Subset.rfl (htop.symm ▸ trivial)
    exact absurd (congrArg PNatDiamondMagma.val (hmem : (⟨2⟩ : PNatDiamondMagma) = ⟨1⟩))
      (by decide)
  · let S : AddSubsemigroup PNatDiamondMagma := ⟨{x : PNatDiamondMagma | x ≠ ⟨1⟩},
      fun hx _ hxy ↦ hx (IsEquidecAddMagma.left (hxy.trans one_add_one.symm))⟩
    exact (AddSubsemigroup.closure_le (S := S)).mpr (Set.singleton_subset_iff.mpr hz)
      (htop.symm ▸ trivial) rfl

/-! ### 4. Free Jónsson–Tarski Algebras, `NonEMagmaJT`, and Jónsson–Tarski (1961) Theorem 5 -/

namespace JonssonTarski

/-- A Jónsson–Tarski algebra `M : Type u` is $\mathbf{K}_2$-freely generated (across `Type v`)
by `X : Set M` if `X` generates `M` as a JT subalgebra and every map `X → N` into a JT algebra
`N : Type v` extends to a `JonssonTarskiHom M N`. -/
def IsFreelyGeneratedBy.{u, v} (M : Type u) [JonssonTarski M] (X : Set M) : Prop :=
  JTSubalgebra.closure X = ⊤ ∧
    ∀ (N : Type v) [JonssonTarski N] (f : X → N), ∃ g : JonssonTarskiHom M N, ∀ x : X, g x = f x

lemma isFreelyGeneratedBy_def.{u, v} (M : Type u) [JonssonTarski M] (X : Set M) :
    IsFreelyGeneratedBy.{u, v} M X ↔ JTSubalgebra.closure X = ⊤ ∧
      ∀ (N : Type v) [JonssonTarski N] (f : X → N),
        ∃ g : JonssonTarskiHom M N, ∀ x : X, g x = f x := by rfl

/-- Uniqueness of the extending homomorphism in `IsFreelyGeneratedBy`. -/
theorem IsFreelyGeneratedBy.existsUnique_hom.{u, v} {M : Type u} [JonssonTarski M] {X : Set M}
    (h : IsFreelyGeneratedBy.{u, v} M X) (N : Type v) [JonssonTarski N] (f : X → N) :
    ∃! g : JonssonTarskiHom M N, ∀ x : X, g x = f x := by
  obtain ⟨g, hg⟩ := h.2 N f
  refine ⟨g, hg, fun g' hg' ↦ JTSubalgebra.hom_ext h.1 fun x hx ↦ ?_⟩
  exact (hg' ⟨x, hx⟩).trans (hg ⟨x, hx⟩).symm

end JonssonTarski

namespace NonEMagmaJT

private def wordRec {N : Type*} [JonssonTarski N] (n₀ : N) : List Bool → N
  | [] => n₀
  | false :: w => JonssonTarski.projL (wordRec n₀ w)
  | true :: w => JonssonTarski.projR (wordRec n₀ w)

/-- `{gen []}` generates `NonEMagmaJT` as a Jónsson–Tarski algebra (Example 8.7). -/
theorem jtClosure_singleton_gen_nil : JTSubalgebra.closure {gen []} = ⊤ := by
  let K := JTSubalgebra.closure {gen []}
  have hgen : ∀ w : List Bool, gen w ∈ K := fun w ↦ by
    induction w with
    | nil => exact JTSubalgebra.subset_closure rfl
    | cons b w ih =>
      cases b
      · rw [← projL_gen w]; exact K.projL_mem ih
      · rw [← projR_gen w]; exact K.projR_mem ih
  refine (JTSubalgebra.eq_top_iff' K).mpr fun z ↦ ?_
  obtain ⟨t, rfl⟩ := proj_surjective z
  induction t using _root_.FreeAddMagma.recOnAdd with
  | ih1 w => rw [proj_of]; exact hgen w
  | ih2 u v ihu ihv => rw [map_add]; exact K.add_mem ihu ihv

/-- `NonEMagmaJT` is the cyclic $\mathbf{K}_2$-free JT algebra on `{gen []}` (Example 8.7). -/
theorem isFreelyGeneratedBy_singleton_nil.{v} :
    JonssonTarski.IsFreelyGeneratedBy.{0, v} NonEMagmaJT {gen []} := by
  refine ⟨jtClosure_singleton_gen_nil, fun (N : Type v) _ f ↦ ?_⟩
  let n₀ : N := f ⟨gen [], rfl⟩
  have : IsEquidecAddMagma N := JonssonTarski.isEquidecAddMagma N
  let g0 : NonEMagmaJT →ₙ+ N :=
    lift (wordRec n₀) fun w ↦ (JonssonTarski.projL_add_projR (wordRec n₀ w)).symm
  refine ⟨JonssonTarskiHom.ofAddHom g0, fun ⟨x, hx⟩ ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hx; subst hx; exact lift_gen (wordRec n₀) _ []

end NonEMagmaJT

namespace JonssonTarski

/-- In a finitely $\mathbf{K}_2$-freely generated nonempty JT algebra `M`, replacing distinct
generators `x, y ∈ S` by `x + y` preserves $\mathbf{K}_2$-free generation (Jónsson–Tarski
1961 Theorem 5). -/
theorem exists_singleton_isFreelyGeneratedBy.{u} {M : Type u} [JonssonTarski M] [Nonempty M]
    (S : Finset M) (hS : IsFreelyGeneratedBy.{u, u} M (S : Set M)) :
    ∃ g : M, IsFreelyGeneratedBy.{u, u} M {g} := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases Nat.lt_trichotomy n 1 with h0 | rfl | hge2
    · have hempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hempty; have hcl := hS.1
      rw [Finset.coe_empty, JTSubalgebra.closure_empty] at hcl
      obtain ⟨m⟩ := ‹Nonempty M›
      exact absurd (hcl.symm ▸ trivial : m ∈ (⊥ : JTSubalgebra M)) (JTSubalgebra.notMem_bot m)
    · obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp hcard; exact ⟨g, by simpa using hS⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      let S' : Finset M := insert (x + y) ((S.erase x).erase y)
      have hcard_er : ((S.erase x).erase y).card = n - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
          Finset.card_erase_of_mem hx, hcard]; omega
      have hcard' : S'.card < n := (Finset.card_insert_le _ _).trans_lt (by rw [hcard_er]; omega)
      have hgen' : JTSubalgebra.closure (S' : Set M) = ⊤ :=
        JTSubalgebra.closure_insert_add_erase_eq_top hS.1
      have huniv' : ∀ (N : Type u) [JonssonTarski N] (f' : ↥(S' : Set M) → N),
          ∃ g : JonssonTarskiHom M N, ∀ w : ↥(S' : Set M), g w = f' w := by
        intro N _ f'
        let f : ↥(S : Set M) → N := fun z ↦
          if hzx : z.1 = x then projL (f' ⟨x + y, Finset.mem_insert_self _ _⟩)
          else if hzy : z.1 = y then projR (f' ⟨x + y, Finset.mem_insert_self _ _⟩)
          else f' ⟨z.1, Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, z.2⟩⟩)⟩
        obtain ⟨g, hg⟩ := hS.2 N f
        refine ⟨g, fun ⟨w, hw⟩ ↦ ?_⟩
        by_cases hwx : w = x + y
        · subst hwx
          rw [map_add, show g x = projL (f' ⟨x + y, Finset.mem_insert_self _ _⟩) by
              simpa [f] using hg ⟨x, hx⟩,
            show g y = projR (f' ⟨x + y, Finset.mem_insert_self _ _⟩) by
              simpa [f, hxy.symm] using hg ⟨y, hy⟩, projL_add_projR]
        · have hw' := Finset.mem_erase.mp ((Finset.mem_insert.mp hw).resolve_left hwx)
          have hw'' := Finset.mem_erase.mp hw'.2
          simpa [f, hw''.1, hw'.1] using hg ⟨w, hw''.2⟩
      exact ih S'.card hcard' S' ⟨hgen', huniv'⟩ rfl

/-- Any two cyclically $\mathbf{K}_2$-freely generated Jónsson–Tarski algebras are isomorphic. -/
theorem nonempty_equiv_of_singleton_isFreelyGeneratedBy.{u} {M N : Type u}
    [JonssonTarski M] [JonssonTarski N] {gM : M} {gN : N}
    (hM : IsFreelyGeneratedBy.{u, u} M {gM}) (hN : IsFreelyGeneratedBy.{u, u} N {gN}) :
    Nonempty (M ≃jt N) := by
  obtain ⟨φ, hφ⟩ := hM.2 N (fun _ ↦ gN)
  obtain ⟨ψ, hψ⟩ := hN.2 M (fun _ ↦ gM)
  have hleft : ψ.comp φ = JonssonTarskiHom.id M := JTSubalgebra.hom_ext hM.1 fun z hz ↦ by
    rw [Set.mem_singleton_iff.mp hz]; simp [hφ ⟨gM, rfl⟩, hψ ⟨gN, rfl⟩]
  have hright : φ.comp ψ = JonssonTarskiHom.id N := JTSubalgebra.hom_ext hN.1 fun z hz ↦ by
    rw [Set.mem_singleton_iff.mp hz]; simp [hφ ⟨gM, rfl⟩, hψ ⟨gN, rfl⟩]
  exact ⟨JonssonTarskiEquiv.ofAddEquiv
    ⟨⟨φ, ψ, DFunLike.congr_fun hleft, DFunLike.congr_fun hright⟩, map_add φ⟩⟩

/-- **Jónsson–Tarski (1961) Theorem 5** (Remark 8.12): any two finitely $\mathbf{K}_2$-freely
generated nonempty Jónsson–Tarski algebras are isomorphic. -/
theorem nonempty_jonssonTarskiEquiv_of_finite_isFreelyGeneratedBy.{u} {M N : Type u}
    [JonssonTarski M] [JonssonTarski N] [Nonempty M] [Nonempty N] {S₁ : Finset M} {S₂ : Finset N}
    (hM : IsFreelyGeneratedBy.{u, u} M (S₁ : Set M))
    (hN : IsFreelyGeneratedBy.{u, u} N (S₂ : Set N)) : Nonempty (M ≃jt N) := by
  obtain ⟨gM, hgM⟩ := exists_singleton_isFreelyGeneratedBy S₁ hM
  obtain ⟨gN, hgN⟩ := exists_singleton_isFreelyGeneratedBy S₂ hN
  exact nonempty_equiv_of_singleton_isFreelyGeneratedBy hgM hgN

theorem nonempty_jonssonTarskiEquiv_of_setFinite_isFreelyGeneratedBy.{u} {M N : Type u}
    [JonssonTarski M] [JonssonTarski N] [Nonempty M] [Nonempty N] {S₁ : Set M} {S₂ : Set N}
    (h₁ : S₁.Finite) (h₂ : S₂.Finite) (hM : IsFreelyGeneratedBy.{u, u} M S₁)
    (hN : IsFreelyGeneratedBy.{u, u} N S₂) : Nonempty (M ≃jt N) :=
  nonempty_jonssonTarskiEquiv_of_finite_isFreelyGeneratedBy
    (S₁ := h₁.toFinset) (S₂ := h₂.toFinset) (by simpa using hM) (by simpa using hN)

/-- Additive magma isomorphism consequence of Jónsson–Tarski (1961) Theorem 5. -/
theorem nonempty_addEquiv_of_finite_isFreelyGeneratedBy.{u} {M N : Type u}
    [JonssonTarski M] [JonssonTarski N] [Nonempty M] [Nonempty N] {S₁ : Finset M} {S₂ : Finset N}
    (hM : IsFreelyGeneratedBy.{u, u} M (S₁ : Set M))
    (hN : IsFreelyGeneratedBy.{u, u} N (S₂ : Set N)) : Nonempty (M ≃+ N) :=
  JonssonTarskiEquiv.nonempty_addEquiv_of
    (nonempty_jonssonTarskiEquiv_of_finite_isFreelyGeneratedBy hM hN)

end JonssonTarski

/-! ### 5. Non-Freeness of $\mathcal{C}_{3_+}$, $\mathbb{N}_\diamond$, `PUnit`,
`SeqMagma X`, and Full Cyclic Magmas -/

private structure LiftJT.{v, u} (M : Type u) : Type (max u v) where
  down : M

private instance instAddLiftJT {M : Type*} [Add M] : Add (LiftJT M) where
  add x y := ⟨x.down + y.down⟩

private instance instJonssonTarskiLiftJT {M : Type*} [JonssonTarski M] :
    JonssonTarski (LiftJT M) where
  toAdd := instAddLiftJT
  projL x := ⟨JonssonTarski.projL x.down⟩
  projR x := ⟨JonssonTarski.projR x.down⟩
  projL_add x y := congrArg LiftJT.mk (JonssonTarski.projL_add x.down y.down)
  projR_add x y := congrArg LiftJT.mk (JonssonTarski.projR_add x.down y.down)
  projL_add_projR z := congrArg LiftJT.mk (JonssonTarski.projL_add_projR z.down)

private def liftJTDownHom {M : Type*} [Add M] : LiftJT M →ₙ+ M := ⟨LiftJT.down, fun _ _ ↦ rfl⟩

private lemma not_isFreelyGeneratedBy_of_isEmpty_addHom.{u, v} {M : Type u} {N : Type 0}
    [JonssonTarski M] [JonssonTarski N] (m₀ : M) (n₀ : N) (hempty : IsEmpty (M →ₙ+ N))
    (X : Set M) : ¬ JonssonTarski.IsFreelyGeneratedBy.{u, v} M X := by
  rintro ⟨hcl, huniv⟩
  rcases X.eq_empty_or_nonempty with rfl | ⟨_, _⟩
  · rw [JTSubalgebra.closure_empty] at hcl
    exact JTSubalgebra.notMem_bot m₀ (hcl.symm ▸ trivial)
  · obtain ⟨g, _⟩ := huniv (LiftJT.{v} N) (fun _ ↦ ⟨n₀⟩)
    exact hempty.false (liftJTDownHom.comp g.toAddHom)

namespace AddMagma.CyclicEquidecMagma

private lemma rightComb_three_eq :
    CyclicFreeAddMagma.rightComb 3 =
      CyclicFreeAddMagma.gen + (CyclicFreeAddMagma.gen + CyclicFreeAddMagma.gen) := by
  rw [show (3 : ℕ+) = 2 + 1 from rfl, CyclicFreeAddMagma.rightComb_add_one,
    show (2 : ℕ+) = 1 + 1 from rfl, CyclicFreeAddMagma.rightComb_add_one,
    CyclicFreeAddMagma.rightComb_one]

theorem rightComb_three_ne_gen : CyclicFreeAddMagma.rightComb 3 ≠ CyclicFreeAddMagma.gen := by
  intro h; have hlen := congrArg FreeAddMagma.length h; simp at hlen

/-- Every cyclic equidecomposable magma $\mathcal{C}_x$ (`x ≠ gen`) expands to a JT algebra. -/
@[expose, instance_reducible]
noncomputable def jonssonTarskiOfNeGen {x : CyclicFreeAddMagma}
    (hx : x ≠ CyclicFreeAddMagma.gen) : JonssonTarski (CyclicEquidecMagma x) :=
  { toAdd := CyclicEquidecMagma.instAdd x
    __ := JonssonTarski.ofIsEquidecOfIsFull (CyclicEquidecMagma x) (isFull_iff_ne_gen.mpr hx) }

theorem c3Plus_isFull :
    AddMagma.IsFull (CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3)) :=
  isFull_iff_ne_gen.mpr rightComb_three_ne_gen

/-- Jónsson–Tarski algebra structure $\widetilde{\mathcal{C}}_{3_+}$. -/
noncomputable instance instJonssonTarskiC3Plus :
    JonssonTarski (CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3)) :=
  jonssonTarskiOfNeGen rightComb_three_ne_gen

theorem c3Plus_gen_eq :
    gen (CyclicFreeAddMagma.rightComb 3) = gen (CyclicFreeAddMagma.rightComb 3) +
      (gen (CyclicFreeAddMagma.rightComb 3) + gen (CyclicFreeAddMagma.rightComb 3)) := by
  have h1 := (gen_eq_proj_self (CyclicFreeAddMagma.rightComb 3)).trans
    (congrArg (proj (CyclicFreeAddMagma.rightComb 3)) rightComb_three_eq)
  rwa [map_add, map_add, proj_gen] at h1

private def c3pOp : FreeAddMagma (Fin 2) → FreeAddMagma (Fin 2) → FreeAddMagma (Fin 2)
  | .of 0, .of 0 => .of 1
  | .of 0, .of 1 => .of 0
  | x, y => x + y

private def c3pUnOp : FreeAddMagma (Fin 2) → FreeAddMagma (Fin 2) × FreeAddMagma (Fin 2)
  | .of 0 => (.of 0, .of 1)
  | .of 1 => (.of 0, .of 0)
  | x + y => (x, y)

private lemma c3pUnOp_op (x y : FreeAddMagma (Fin 2)) : c3pUnOp (c3pOp x y) = (x, y) := by
  rcases x with ⟨_ | _ | _, _⟩ | ⟨_, _⟩ <;> try omega
  all_goals rcases y with ⟨_ | _ | _, _⟩ | ⟨_, _⟩ <;> try omega
  all_goals rfl

private lemma c3pOp_ne_idem (m : FreeAddMagma (Fin 2)) : m ≠ c3pOp m m := by
  rcases m with ⟨_ | _ | _, hi⟩ | ⟨u, v⟩ <;> try omega
  · rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl]
    exact fun h ↦ absurd (FreeAddMagma.of_injective h) (by decide)
  · rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl]
    exact FreeAddMagma.of_ne_add (1 : Fin 2) (.of 1) (.of 1)
  · intro h; have hlen := congrArg FreeAddMagma.length h
    change (u + v).length = ((u + v) + (u + v)).length at hlen
    simp only [FreeAddMagma.length] at hlen
    have := u.length_pos; have := v.length_pos; omega

/-- No element of $\mathcal{C}_{3_+}$ is idempotent (via `(FreeAddMagma (Fin 2), c3pOp)`). -/
theorem c3Plus_forall_ne_add_self
    (z : CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3)) : z + z ≠ z := by
  let addC3p : Add (FreeAddMagma (Fin 2)) := ⟨c3pOp⟩
  have hequi : @IsEquidecAddMagma (FreeAddMagma (Fin 2)) addC3p :=
    { eq_of_add_eq_add := fun {x y x' y'} h ↦ Prod.mk.inj <| by
        rw [← c3pUnOp_op x y, ← c3pUnOp_op x' y']; exact congrArg c3pUnOp h }
  let evalP : @AddHom (CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3))
      (FreeAddMagma (Fin 2)) _ addC3p :=
    @EMagma.lift Unit (FreeAddMagma (Fin 2)) addC3p hequi
      (fun _ : Unit ↦ CyclicFreeAddMagma.rightComb 3) (fun _ ↦ .of 0) fun _ ↦ by
        change FreeAddMagma.of (0 : Fin 2) = @_root_.FreeAddMagma.lift Unit (FreeAddMagma (Fin 2))
          addC3p (fun _ ↦ .of 0) (CyclicFreeAddMagma.rightComb 3)
        rw [rightComb_three_eq, map_add, map_add]; rfl
  intro hz; have h1 := congrArg evalP hz; rw [AddHom.map_add] at h1
  exact c3pOp_ne_idem (evalP z) h1.symm

/-- Cardó's equation `[1] = x + [1]` has no solution `x` in $\mathcal{C}_{3_+}$ (Remark 8.12). -/
theorem c3Plus_gen_ne_add_gen (x : CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3)) :
    gen (CyclicFreeAddMagma.rightComb 3) ≠ x + gen (CyclicFreeAddMagma.rightComb 3) := by
  intro h
  obtain ⟨_, hright⟩ := IsEquidecAddMagma.eq_of_add_eq_add (h.symm.trans c3Plus_gen_eq)
  exact c3Plus_forall_ne_add_self (gen (CyclicFreeAddMagma.rightComb 3)) hright.symm

end AddMagma.CyclicEquidecMagma

namespace PNatDiamondMagma

theorem isEmpty_addHom_c3Plus :
    IsEmpty (PNatDiamondMagma →ₙ+ AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3)) :=
  ⟨fun φ ↦ AddMagma.CyclicEquidecMagma.c3Plus_forall_ne_add_self (φ ⟨1⟩)
    (by rw [← map_add, one_add_one])⟩

theorem isEmpty_jtHom_c3Plus :
    IsEmpty (JonssonTarskiHom PNatDiamondMagma
      (AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3))) :=
  ⟨fun φ ↦ isEmpty_addHom_c3Plus.false φ.toAddHom⟩

/-- No JT homomorphism $\widetilde{\mathbb{N}}_\diamond \to \widetilde{\mathcal{C}}_{3_+}$ maps
`2` to `[1]` (Remark 8.12). -/
theorem not_exists_jtHom_c3Plus_two_eq_gen :
    ¬ ∃ φ : JonssonTarskiHom PNatDiamondMagma
        (AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3)),
      φ ⟨2⟩ = AddMagma.CyclicEquidecMagma.gen (CyclicFreeAddMagma.rightComb 3) := by
  rintro ⟨φ, h2⟩
  refine AddMagma.CyclicEquidecMagma.c3Plus_gen_ne_add_gen (φ ⟨1⟩) ?_
  calc AddMagma.CyclicEquidecMagma.gen (CyclicFreeAddMagma.rightComb 3)
      = φ ⟨2⟩ := h2.symm
    _ = φ (⟨1⟩ + ⟨2⟩) := by rw [one_add_two]
    _ = φ ⟨1⟩ + φ ⟨2⟩ := map_add φ _ _
    _ = φ ⟨1⟩ + AddMagma.CyclicEquidecMagma.gen (CyclicFreeAddMagma.rightComb 3) := by rw [h2]

/-- $\widetilde{\mathbb{N}}_\diamond$ is not $\mathbf{K}_2$-freely generated by any subset `X`
(Remark 8.12). -/
theorem not_isFreelyGeneratedBy.{v} (X : Set PNatDiamondMagma) :
    ¬ JonssonTarski.IsFreelyGeneratedBy.{0, v} PNatDiamondMagma X :=
  not_isFreelyGeneratedBy_of_isEmpty_addHom (⟨1⟩ : PNatDiamondMagma)
    (AddMagma.CyclicEquidecMagma.gen (CyclicFreeAddMagma.rightComb 3)) isEmpty_addHom_c3Plus X

end PNatDiamondMagma

theorem PUnit.isEmpty_addHom_c3Plus.{u} :
    IsEmpty (PUnit.{u + 1} →ₙ+ AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3)) :=
  ⟨fun φ ↦ AddMagma.CyclicEquidecMagma.c3Plus_forall_ne_add_self (φ PUnit.unit)
    (map_add φ PUnit.unit PUnit.unit).symm⟩

/-- The trivial JT algebra `PUnit` is not $\mathbf{K}_2$-freely generated (Remark 8.12). -/
theorem PUnit.not_isFreelyGeneratedBy.{u, v} (X : Set PUnit.{u + 1}) :
    ¬ JonssonTarski.IsFreelyGeneratedBy.{u, v} PUnit.{u + 1} X :=
  not_isFreelyGeneratedBy_of_isEmpty_addHom.{u, v} PUnit.unit
    (AddMagma.CyclicEquidecMagma.gen (CyclicFreeAddMagma.rightComb 3))
    PUnit.isEmpty_addHom_c3Plus.{u} X

theorem SeqMagma.isEmpty_addHom_c3Plus {X : Type*} [Nonempty X] :
    IsEmpty (SeqMagma X →ₙ+ AddMagma.CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3)) :=
  ⟨fun φ ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    let s₀ : SeqMagma X := ⟨fun _ ↦ x₀⟩
    have hs : s₀ + s₀ = s₀ :=
      SeqMagma.ext <| funext fun n ↦ by rw [SeqMagma.seq_add]; split_ifs <;> rfl
    exact AddMagma.CyclicEquidecMagma.c3Plus_forall_ne_add_self (φ s₀) (by rw [← map_add, hs])⟩

/-- For nonempty `X`, `SeqMagma X` is not $\mathbf{K}_2$-freely generated (Remark 8.12). -/
theorem SeqMagma.not_isFreelyGeneratedBy.{u, v} {X : Type u} [Nonempty X]
    (S : Set (SeqMagma X)) : ¬ JonssonTarski.IsFreelyGeneratedBy.{u, v} (SeqMagma X) S :=
  not_isFreelyGeneratedBy_of_isEmpty_addHom (⟨fun _ ↦ Classical.arbitrary X⟩ : SeqMagma X)
    (AddMagma.CyclicEquidecMagma.gen (CyclicFreeAddMagma.rightComb 3))
    (SeqMagma.isEmpty_addHom_c3Plus (X := X)) S

private def jtNormAdd :
    FreeAddMagma (List Bool) → FreeAddMagma (List Bool) → FreeAddMagma (List Bool)
  | .of (false :: w₁), .of (true :: w₂) =>
      if w₁ = w₂ then .of w₁ else .of (false :: w₁) + .of (true :: w₂)
  | x, y => x + y

private def jtNormUnAdd :
    FreeAddMagma (List Bool) → FreeAddMagma (List Bool) × FreeAddMagma (List Bool)
  | .of w => (.of (false :: w), .of (true :: w))
  | x + y => (x, y)

private lemma jtNormUnAdd_jtNormAdd (x y : FreeAddMagma (List Bool)) :
    jtNormUnAdd (jtNormAdd x y) = (x, y) := by
  rcases x with (_ | ⟨_ | _, _⟩) | _ <;> try rfl
  rcases y with (_ | ⟨_ | _, _⟩) | _ <;> try rfl
  simp only [jtNormAdd]; split_ifs with hw
  · subst hw; rfl
  · rfl

private lemma jtNormAdd_eq_add_of_eq_or_one_lt {x y : FreeAddMagma (List Bool)}
    (h : x = y ∨ 1 < x.length ∨ 1 < y.length) : jtNormAdd x y = x + y := by
  rcases x with (_ | ⟨_ | _, _⟩) | _ <;> rcases y with (_ | ⟨_ | _, _⟩) | _ <;>
    first | rfl | (exfalso; rcases h with hxy | h1 | h2 <;> simp at *)

private def jtNormEval (m : FreeAddMagma (List Bool)) :
    CyclicFreeAddMagma → FreeAddMagma (List Bool)
  | .of _ => m
  | u + v => jtNormAdd (jtNormEval m u) (jtNormEval m v)

private lemma length_jtNormEval (m : FreeAddMagma (List Bool)) (t : CyclicFreeAddMagma) :
    (jtNormEval m t).length = t.length * m.length := by
  induction t with
  | of _ => exact (Nat.one_mul _).symm
  | add u v ihu ihv =>
    have hadd : jtNormAdd (jtNormEval m u) (jtNormEval m v) =
        jtNormEval m u + jtNormEval m v := by
      refine jtNormAdd_eq_add_of_eq_or_one_lt ?_
      rcases u with ⟨⟩ | ⟨u₁, u₂⟩
      · rcases v with ⟨⟩ | ⟨v₁, v₂⟩
        · exact Or.inl rfl
        · have hv : 1 < (FreeAddMagma.add v₁ v₂).length := by
            have := v₁.length_pos; have := v₂.length_pos; change 1 < v₁.length + v₂.length; omega
          exact Or.inr <| Or.inr <| ihv ▸ Nat.lt_of_lt_of_le hv
            (Nat.le_mul_of_pos_right _ m.length_pos)
      · have hu : 1 < (FreeAddMagma.add u₁ u₂).length := by
          have := u₁.length_pos; have := u₂.length_pos; change 1 < u₁.length + u₂.length; omega
        exact Or.inr <| Or.inl <| ihu ▸ Nat.lt_of_lt_of_le hu
          (Nat.le_mul_of_pos_right _ m.length_pos)
    change (jtNormAdd (jtNormEval m u) (jtNormEval m v)).length = (u.length + v.length) * m.length
    rw [hadd]; change (jtNormEval m u).length + (jtNormEval m v).length = _
    rw [ihu, ihv, Nat.add_mul]

private def jtNormEvalHom : @AddHom NonEMagmaJT (FreeAddMagma (List Bool)) _ ⟨jtNormAdd⟩ :=
  let addN : Add (FreeAddMagma (List Bool)) := ⟨jtNormAdd⟩
  have hequi : @IsEquidecAddMagma (FreeAddMagma (List Bool)) addN :=
    { eq_of_add_eq_add := fun {x y x' y'} h ↦ Prod.mk.inj <| by
        rw [← jtNormUnAdd_jtNormAdd x y, ← jtNormUnAdd_jtNormAdd x' y']
        exact congrArg jtNormUnAdd h }
  @NonEMagmaJT.lift (FreeAddMagma (List Bool)) addN hequi FreeAddMagma.of
    fun w ↦ by change _ = jtNormAdd _ _; simp [jtNormAdd]

private lemma jtNormEvalHom_add (a b : NonEMagmaJT) :
    jtNormEvalHom (a + b) = jtNormAdd (jtNormEvalHom a) (jtNormEvalHom b) :=
  @AddHom.map_add NonEMagmaJT (FreeAddMagma (List Bool)) _ ⟨jtNormAdd⟩ jtNormEvalHom a b

/-- No element `m` of `NonEMagmaJT` satisfies `m = m + (m + m)`. -/
theorem NonEMagmaJT.forall_ne_add_self_add_self (m : NonEMagmaJT) : m ≠ m + (m + m) := by
  intro hm
  have h1 : jtNormEvalHom m = jtNormEval (jtNormEvalHom m) (CyclicFreeAddMagma.rightComb 3) := by
    have h2 := congrArg jtNormEvalHom hm
    rw [jtNormEvalHom_add, jtNormEvalHom_add] at h2
    rw [AddMagma.CyclicEquidecMagma.rightComb_three_eq]
    exact h2
  have hlen := congrArg FreeAddMagma.length h1
  rw [length_jtNormEval, CyclicFreeAddMagma.length_rightComb] at hlen
  have hpos := (jtNormEvalHom m).length_pos
  change (jtNormEvalHom m).length = 3 * (jtNormEvalHom m).length at hlen
  omega

namespace AddMagma.CyclicEquidecMagma

theorem isEmpty_addHom_nonEMagmaJT_of_ne_gen {x : CyclicFreeAddMagma}
    (hx : x ≠ CyclicFreeAddMagma.gen) : IsEmpty (CyclicEquidecMagma x →ₙ+ NonEMagmaJT) := by
  refine ⟨fun φ ↦ ?_⟩
  let m : FreeAddMagma (List Bool) := jtNormEvalHom (φ (gen x))
  have heval : ∀ t : CyclicFreeAddMagma,
      jtNormEvalHom (φ (proj x t)) = jtNormEval m t := fun t ↦ by
    induction t with
    | of u => cases u; change jtNormEvalHom (φ (proj x CyclicFreeAddMagma.gen)) = m; rw [proj_gen]
    | add u v ihu ihv =>
      change jtNormEvalHom (φ (proj x (u + v))) = jtNormAdd (jtNormEval m u) (jtNormEval m v)
      rw [map_add, map_add, jtNormEvalHom_add, ihu, ihv]
  have hm : m = jtNormEval m x := by
    calc m = jtNormEvalHom (φ (gen x)) := rfl
      _ = jtNormEvalHom (φ (proj x x)) := by rw [gen_eq_proj_self]
      _ = jtNormEval m x := heval x
  have hlen := congrArg FreeAddMagma.length hm; rw [length_jtNormEval] at hlen
  have hxgt : 1 < x.length := by
    cases x with
    | of u => cases u; exact (hx rfl).elim
    | add u v => have := u.length_pos; have := v.length_pos; change 1 < u.length + v.length; omega
  have h2le : 2 * m.length ≤ x.length * m.length := Nat.mul_le_mul_right _ hxgt
  have hmpos := m.length_pos
  omega

theorem c3Plus_isEmpty_addHom_nonEMagmaJT :
    IsEmpty (CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3) →ₙ+ NonEMagmaJT) :=
  isEmpty_addHom_nonEMagmaJT_of_ne_gen rightComb_three_ne_gen

/-- Every full cyclic JT algebra $\widetilde{\mathcal{C}}_x$ (`x ≠ 1`) is not
$\mathbf{K}_2$-freely generated by any subset `S` (Remark 8.12). -/
theorem not_isFreelyGeneratedBy_of_ne_gen.{v} {x : CyclicFreeAddMagma}
    (hx : x ≠ CyclicFreeAddMagma.gen) (S : Set (CyclicEquidecMagma x)) :
    ¬ @JonssonTarski.IsFreelyGeneratedBy.{0, v} (CyclicEquidecMagma x)
        (jonssonTarskiOfNeGen hx) S := by
  let _ : JonssonTarski (CyclicEquidecMagma x) := jonssonTarskiOfNeGen hx
  exact not_isFreelyGeneratedBy_of_isEmpty_addHom (gen x) (NonEMagmaJT.gen [])
    (isEmpty_addHom_nonEMagmaJT_of_ne_gen hx) S

/-- $\widetilde{\mathcal{C}}_{3_+}$ is not $\mathbf{K}_2$-freely generated (Remark 8.12). -/
theorem c3Plus_not_isFreelyGeneratedBy.{v}
    (S : Set (CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3))) :
    ¬ JonssonTarski.IsFreelyGeneratedBy.{0, v}
        (CyclicEquidecMagma (CyclicFreeAddMagma.rightComb 3)) S :=
  not_isFreelyGeneratedBy_of_ne_gen rightComb_three_ne_gen S

end AddMagma.CyclicEquidecMagma

end Papers.arxiv_2407_17698
