module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Otero Sánchez, Daniel Camazón, Juan
   Antonio López Ramos, "On the solutions of linear systems over additively idempotent
   semirings", arXiv:2404.03294 (v1), https://arxiv.org/abs/2404.03294. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Algebra.Semiring.AddIdempotent
public import PaperLib.Algebra.Semiring.IdempotentMatrix
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.LinearAlgebra.Matrix.Action

/-!
# Additively Idempotent Semirings, Right Semimodules, and General Linear Systems

This module formalizes Section 2 of *On the solutions of linear systems over additively idempotent
semirings* (`arXiv:2404.03294v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

It develops both the unital setting (`[Semiring R] [IsAddIdempotent R]`) and the constant-free
setting (`[AddIdempSemiring R]`, used later for zero-free tropical semirings such as
`(\mathbb{R}, \max, +)`), right semimodules via `Module Rᵐᵒᵖ M` and `Matrix.vecMul`, the induced
partial order `addLE` / `vecLE`, order compatibility of vector-matrix operations, maximal solutions
of linear systems `X A = Y`, and the general maximal-solution characterization from row-wise upper
sets `W_i`.

## Main declarations

- `IsAddIdempotent`, `toAddIdempSemiring`, `maxTropicalAddIdempSemiring`.
- `IsRightSemimodule`, `rightMatrixModule`, `isRightSemimodule_of_module`,
  `isRightSemimodule_vecMul`.
- `addLE`, `vecLE`, `addPartialOrder`, `vecPartialOrder`.
- `aiVecMul`, `aiVecMul_toAddIdempSemiring_eq_vecMul`, `aiVecMul_eq_finsetSum_row`,
  `aiVecMul_mono_left`, `vecMul_mono_left`, `rightMatrixModule_mono_left`.
- `IsMaximalSolution`, `IsUnitalMaximalSolution`, `wSet`, `solucion_sistema_general`,
  `unital_solucion_sistema_general`.
- `boolSemifield_twoByTwo_maximalSolution`, `maxTropical_int_twoByTwo_maximalSolution`.

## Source correspondence

- Source file: `Fuzzy.tex` (Section 2, lines 65–224).
- Definition 1 (additively idempotent semiring): `IsAddIdempotent`, `toAddIdempSemiring`,
  `AddIdempSemiring`.
- Definition 2 (right semimodule): `IsRightSemimodule`, `Module Rᵐᵒᵖ M`, `rightMatrixModule`,
  `isRightSemimodule_of_module`, `isRightSemimodule_vecMul`.
- Induced order on `R` and `R^n`: `addLE`, `addLE_eq_natLE`, `vecLE`, `addPartialOrder`,
  `vecPartialOrder`.
- Linear system `XA = Y` and row expansion: `aiVecMul`, `aiVecMul_eq_finsetSum_row`,
  `Matrix.vecMul_eq_sum`.
- Lemma `\ref{RepetaOper}`: `vecLE_add_right_compat`, `vecLE_add_left_compat`,
  `aiVecMul_mono_left`, `vecMul_mono_left`, `rightMatrixModule_mono_left`.
- Definition 3 (maximal solution): `IsMaximalSolution`, `IsUnitalMaximalSolution`,
  `isMaximalSolution_iff_vecLE`, `isUnitalMaximalSolution_iff_vecLE`.
- Theorem `\ref{SolucionSistemaGeneral}`: `wSet`, `solucion_sistema_general`,
  `unital_solucion_sistema_general`.
-/

@[expose] public section

namespace Papers.arxiv_2404_03294

open scoped Matrix

/-! ### Additively Idempotent Semirings -/

/-- Additive idempotence predicate `a + a = a` on an additive magma. Combining
`[Semiring R] [IsAddIdempotent R]` models unital additively idempotent semirings, while
`[AddIdempSemiring R]` models the constant-free case. -/
class IsAddIdempotent (R : Type*) [Add R] : Prop where
  /-- Every element is additively idempotent: `a + a = a`. -/
  add_idem (a : R) : a + a = a

attribute [scoped simp, scoped grind =] IsAddIdempotent.add_idem

section AddIdempotentAPI

/-- Definitional unfolding of `IsAddIdempotent`. -/
theorem isAddIdempotent_def (R : Type*) [Add R] :
    IsAddIdempotent R ↔ ∀ a : R, a + a = a :=
  ⟨fun h ↦ h.add_idem, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsAddIdempotent R` as `∀ a : R, a + a = a`. -/
@[simp]
theorem isAddIdempotent_iff (R : Type*) [Add R] :
    IsAddIdempotent R ↔ ∀ a : R, a + a = a :=
  isAddIdempotent_def R

/-- Right absorption of a repeated summand in an additively idempotent semigroup. -/
@[simp]
theorem add_self_right {R : Type*} [AddSemigroup R] [IsAddIdempotent R] (a b : R) :
    a + b + b = a + b := by
  rw [add_assoc, IsAddIdempotent.add_idem]

/-- Left absorption of a repeated summand in an additively idempotent semigroup. -/
@[simp]
theorem add_self_left {R : Type*} [AddSemigroup R] [IsAddIdempotent R] (a b : R) :
    a + (a + b) = a + b := by
  rw [← add_assoc, IsAddIdempotent.add_idem]

/-- A unital semiring is additively idempotent if and only if `1 + 1 = 1`. -/
theorem isAddIdempotent_iff_one_add_one {R : Type*} [Semiring R] :
    IsAddIdempotent R ↔ (1 : R) + 1 = 1 :=
  ⟨fun h ↦ h.add_idem 1, fun h ↦
    ⟨fun a ↦ by calc
      a + a = 1 * a + 1 * a := by rw [one_mul]
      _ = (1 + 1) * a := (add_mul 1 1 a).symm
      _ = a := by rw [h, one_mul]⟩⟩

/-- Constructor for `IsAddIdempotent` on a semiring from `1 + 1 = 1`. -/
theorem IsAddIdempotent.of_one_add_one {R : Type*} [Semiring R] (h : (1 : R) + 1 = 1) :
    IsAddIdempotent R :=
  isAddIdempotent_iff_one_add_one.mpr h

/-- Every constant-free `AddIdempSemiring` satisfies `IsAddIdempotent`. -/
instance instIsAddIdempotentOfAddIdempSemiring {R : Type*} [AddIdempSemiring R] :
    IsAddIdempotent R :=
  ⟨AddIdempSemiring.add_self⟩

/-- Pointwise `IsAddIdempotent` instance on function spaces `∀ i, R i`. -/
instance instIsAddIdempotentPi {ι : Type*} {R : ι → Type*} [∀ i, Add (R i)]
    [∀ i, IsAddIdempotent (R i)] : IsAddIdempotent (∀ i, R i) :=
  ⟨fun f ↦ funext fun i ↦ IsAddIdempotent.add_idem (f i)⟩

/-- `BoolSemifield` is additively idempotent. -/
instance instIsAddIdempotentBoolSemifield : IsAddIdempotent BoolSemifield :=
  ⟨BoolSemifield.add_idem⟩

/-- Every max-tropicalization of a linear order is additively idempotent. -/
instance instIsAddIdempotentMaxTropical {R : Type*} [LinearOrder R] :
    IsAddIdempotent (MaxTropical R) :=
  ⟨MaxTropical.add_self⟩

/-- Every min-tropicalization of a linear order is additively idempotent. -/
instance instIsAddIdempotentMinTropical {R : Type*} [LinearOrder R] :
    IsAddIdempotent (MinTropical R) :=
  ⟨MinTropical.add_self⟩

/-- Canonical constant-free `AddIdempSemiring` structure on any additively idempotent
`NonUnitalSemiring` (kept as a `def` rather than a global `instance` to avoid diamonds). -/
@[instance_reducible]
def toAddIdempSemiring (R : Type*) [NonUnitalSemiring R] [IsAddIdempotent R] :
    AddIdempSemiring R :=
  AddIdempSemiring.ofNonUnitalSemiring IsAddIdempotent.add_idem

/-- Definitional unfolding of `toAddIdempSemiring`. -/
theorem toAddIdempSemiring_def (R : Type*) [NonUnitalSemiring R] [IsAddIdempotent R] :
    toAddIdempSemiring R = AddIdempSemiring.ofNonUnitalSemiring IsAddIdempotent.add_idem :=
  rfl

/-- Over an additively idempotent `NonUnitalSemiring`, `finsetSum` with `toAddIdempSemiring`
coincides with the standard finite sum `∑ k ∈ s, f k`. -/
theorem finsetSum_toAddIdempSemiring_eq_sum {ι R : Type*} [NonUnitalSemiring R]
    [IsAddIdempotent R] {s : Finset ι} (hs : s.Nonempty) (f : ι → R) :
    @AddIdempSemiring.finsetSum R (toAddIdempSemiring R) ι s hs f = ∑ k ∈ s, f k :=
  AddIdempSemiring.finsetSum_ofNonUnitalSemiring_eq_sum IsAddIdempotent.add_idem hs f

/-- Constant-free `AddIdempSemiring` structure on `MaxTropical R` for a linearly ordered
additive semigroup `R` (kept as a `def` rather than a global `instance`). -/
@[instance_reducible]
def maxTropicalAddIdempSemiring (R : Type*) [LinearOrder R] [AddSemigroup R]
    [AddLeftMono R] [AddRightMono R] : AddIdempSemiring (MaxTropical R) where
  add_self := MaxTropical.add_self

end AddIdempotentAPI

/-! ### Right Semimodules and Vector-Matrix Action -/

/-- Predicate expressing that `act : M → R → M` equips the commutative additive monoid `M` with
a right `R`-semimodule structure satisfying associativity, bilateral distributivity, and
zero-preservation on the left. -/
structure IsRightSemimodule {R M : Type*} [Semiring R] [AddCommMonoid M]
    (act : M → R → M) : Prop where
  /-- Right scalar-multiplication associativity `(m · a) · b = m · (a * b)`. -/
  act_assoc (m : M) (a b : R) : act (act m a) b = act m (a * b)
  /-- Right distributivity over scalar addition `m · (a + b) = m · a + m · b`. -/
  act_add (m : M) (a b : R) : act m (a + b) = act m a + act m b
  /-- Left distributivity over module addition `(m + n) · a = m · a + n · a`. -/
  add_act (m n : M) (a : R) : act (m + n) a = act m a + act n a
  /-- Action on the zero element fixes zero: `0 · a = 0`. -/
  zero_act (a : R) : act 0 a = 0

section RightSemimoduleAPI

/-- Definitional unfolding of `IsRightSemimodule`. -/
theorem isRightSemimodule_def {R M : Type*} [Semiring R] [AddCommMonoid M]
    (act : M → R → M) :
    IsRightSemimodule act ↔
      (∀ m a b, act (act m a) b = act m (a * b)) ∧
      (∀ m a b, act m (a + b) = act m a + act m b) ∧
      (∀ m n a, act (m + n) a = act m a + act n a) ∧
      (∀ a, act 0 a = 0) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Equational characterization of `IsRightSemimodule`. -/
@[simp, grind =]
theorem isRightSemimodule_iff {R M : Type*} [Semiring R] [AddCommMonoid M]
    {act : M → R → M} :
    IsRightSemimodule act ↔
      (∀ m a b, act (act m a) b = act m (a * b)) ∧
      (∀ m a b, act m (a + b) = act m a + act m b) ∧
      (∀ m n a, act (m + n) a = act m a + act n a) ∧
      (∀ a, act 0 a = 0) :=
  isRightSemimodule_def act

/-- Every `Module Rᵐᵒᵖ M` defines a right `R`-semimodule via `fun m a ↦ MulOpposite.op a • m`. -/
theorem isRightSemimodule_of_module (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module Rᵐᵒᵖ M] :
    IsRightSemimodule (fun (m : M) (a : R) ↦ MulOpposite.op a • m) where
  act_assoc m a b := by rw [← mul_smul, MulOpposite.op_mul]
  act_add m a b := by rw [MulOpposite.op_add, add_smul]
  add_act m n a := smul_add (MulOpposite.op a) m n
  zero_act a := smul_zero (MulOpposite.op a)

/-- Construct a `Module Rᵐᵒᵖ M` from a unital, zero-absorbing right semimodule action. -/
@[instance_reducible]
def IsRightSemimodule.toModule {R M : Type*} [Semiring R] [AddCommMonoid M]
    {act : M → R → M} (h : IsRightSemimodule act) (hone : ∀ m, act m 1 = m)
    (hzero : ∀ m, act m 0 = 0) : Module Rᵐᵒᵖ M where
  smul a m := act m a.unop
  one_smul := hone
  mul_smul a b m := (h.act_assoc m b.unop a.unop).symm
  smul_zero _ := h.zero_act _
  smul_add a m n := h.add_act m n a.unop
  add_smul a b m := h.act_add m a.unop b.unop
  zero_smul := hzero

/-- Canonical right `Matrix ι ι R`-semimodule structure on `ι → R` given by `v ᵥ* A`. -/
@[instance_reducible]
def rightMatrixModule (ι R : Type*) [Fintype ι] [DecidableEq ι] [Semiring R] :
    Module (Matrix ι ι R)ᵐᵒᵖ (ι → R) :=
  inferInstanceAs (Module (Matrix ι ι R)ᵐᵒᵖ (ι → R))

/-- `rightMatrixModule` coincides definitionally with Mathlib's right matrix module instance. -/
theorem rightMatrixModule_def (ι R : Type*) [Fintype ι] [DecidableEq ι] [Semiring R] :
    rightMatrixModule ι R = inferInstanceAs (Module (Matrix ι ι R)ᵐᵒᵖ (ι → R)) :=
  rfl

/-- Scalar action of `rightMatrixModule` is `v ᵥ* A.unop`. -/
@[simp, grind =]
theorem rightMatrixModule_smul (ι R : Type*) [Fintype ι] [DecidableEq ι] [Semiring R]
    (A : (Matrix ι ι R)ᵐᵒᵖ) (v : ι → R) :
    @HSMul.hSMul _ _ _ (@instHSMul _ _ (rightMatrixModule ι R).toSMul) A v = v ᵥ* A.unop :=
  rfl

/-- Vector-matrix multiplication `v ᵥ* A` makes `ι → R` a right `Matrix ι ι R`-semimodule. -/
theorem isRightSemimodule_vecMul (ι R : Type*) [Fintype ι] [DecidableEq ι] [Semiring R] :
    IsRightSemimodule (fun (v : ι → R) (A : Matrix ι ι R) ↦ v ᵥ* A) where
  act_assoc := Matrix.vecMul_vecMul
  act_add v A B := Matrix.vecMul_add A B v
  add_act u v A := Matrix.add_vecMul A u v
  zero_act := Matrix.zero_vecMul

end RightSemimoduleAPI

/-! ### Induced Order on `R` and `R^ι` -/

/-- Order induced by addition on an additively idempotent semiring: `a ≤ b` iff `a + b = b`. -/
def addLE {R : Type*} [Add R] (a b : R) : Prop :=
  a + b = b

section AddLEAPI

/-- Definitional unfolding of `addLE`. -/
theorem addLE_def {R : Type*} [Add R] (a b : R) : addLE a b = (a + b = b) :=
  rfl

/-- Characterization of `addLE a b` as `a + b = b`. -/
@[simp, grind =]
theorem addLE_iff {R : Type*} [Add R] {a b : R} : addLE a b ↔ a + b = b :=
  Iff.rfl

/-- On any `AddIdempSemiring`, `addLE` coincides with `AddIdempSemiring.natLE`. -/
@[simp, grind =]
theorem addLE_eq_natLE {R : Type*} [AddIdempSemiring R] :
    (addLE : R → R → Prop) = AddIdempSemiring.natLE :=
  rfl

/-- Pointwise equivalence between `addLE` and `AddIdempSemiring.natLE`. -/
theorem addLE_iff_natLE {R : Type*} [AddIdempSemiring R] {a b : R} :
    addLE a b ↔ AddIdempSemiring.natLE a b :=
  Iff.rfl

/-- Reflexivity of `addLE` under additive idempotence. -/
@[refl]
theorem addLE_refl {R : Type*} [Add R] [IsAddIdempotent R] (a : R) : addLE a a :=
  IsAddIdempotent.add_idem a

/-- Antisymmetry of `addLE` under commutative addition. -/
theorem addLE_antisymm {R : Type*} [AddCommMagma R] {a b : R} (hab : addLE a b)
    (hba : addLE b a) : a = b := by
  rw [← hba, add_comm, hab]

/-- Transitivity of `addLE` under associative addition. -/
theorem addLE_trans {R : Type*} [AddSemigroup R] {a b c : R} (hab : addLE a b)
    (hbc : addLE b c) : addLE a c := by
  rw [addLE_iff, ← hbc, ← add_assoc, hab]

/-- Left summand lies below the sum in `addLE`. -/
theorem addLE_add_left {R : Type*} [AddSemigroup R] [IsAddIdempotent R] (a b : R) :
    addLE a (a + b) :=
  add_self_left a b

/-- Right summand lies below the sum in `addLE`. -/
theorem addLE_add_right {R : Type*} [AddCommSemigroup R] [IsAddIdempotent R] (a b : R) :
    addLE b (a + b) := by
  rw [addLE_iff, add_left_comm, IsAddIdempotent.add_idem]

/-- A sum `a + b` lies below `c` in `addLE` iff both summands lie below `c`. -/
theorem add_addLE_iff {R : Type*} [AddCommSemigroup R] [IsAddIdempotent R] {a b c : R} :
    addLE (a + b) c ↔ addLE a c ∧ addLE b c :=
  ⟨fun h ↦ ⟨addLE_trans (addLE_add_left a b) h, addLE_trans (addLE_add_right a b) h⟩,
   fun ⟨ha, hb⟩ ↦ by rw [addLE_iff, add_assoc, hb, ha]⟩

/-- Addition is monotone in both arguments with respect to `addLE`. -/
theorem add_addLE_add {R : Type*} [AddCommSemigroup R] [IsAddIdempotent R] {a b c d : R}
    (hac : addLE a c) (hbd : addLE b d) : addLE (a + b) (c + d) :=
  add_addLE_iff.mpr ⟨addLE_trans hac (addLE_add_left c d), addLE_trans hbd (addLE_add_right c d)⟩

/-- Zero is least with respect to `addLE`. -/
theorem zero_addLE {R : Type*} [AddZeroClass R] (a : R) : addLE 0 a :=
  zero_add a

/-- Left multiplication preserves `addLE`. -/
theorem mul_addLE_mul_left {R : Type*} [Mul R] [Add R] [LeftDistribClass R] (c : R) {a b : R}
    (h : addLE a b) : addLE (c * a) (c * b) := by
  rw [addLE_iff, ← left_distrib, h]

/-- Right multiplication preserves `addLE`. -/
theorem mul_addLE_mul_right {R : Type*} [Mul R] [Add R] [RightDistribClass R] {a b : R}
    (h : addLE a b) (c : R) : addLE (a * c) (b * c) := by
  rw [addLE_iff, ← right_distrib, h]

/-- Multiplication is monotone in both arguments with respect to `addLE`. -/
theorem mul_addLE_mul {R : Type*} [Mul R] [AddSemigroup R] [LeftDistribClass R]
    [RightDistribClass R] {a b c d : R} (hab : addLE a b) (hcd : addLE c d) :
    addLE (a * c) (b * d) :=
  addLE_trans (mul_addLE_mul_right hab c) (mul_addLE_mul_left b hcd)

/-- Finite sum bound in `addLE`: if every summand lies below `b`, so does the finite sum. -/
theorem finset_sum_addLE {ι R : Type*} [AddCommMonoid R] [IsAddIdempotent R]
    (s : Finset ι) (f : ι → R) {b : R} (h : ∀ i ∈ s, addLE (f i) b) :
    addLE (∑ i ∈ s, f i) b :=
  Finset.sum_induction f (fun a ↦ addLE a b) (fun _ _ ha hb ↦ add_addLE_iff.mpr ⟨ha, hb⟩)
    (zero_addLE b) h

/-- Partial order on `R` induced by `addLE` (kept as a `def` rather than a global `instance`). -/
@[instance_reducible]
def addPartialOrder (R : Type*) [AddCommSemigroup R] [IsAddIdempotent R] : PartialOrder R where
  le := addLE
  le_refl := addLE_refl
  le_trans _ _ _ := addLE_trans
  le_antisymm _ _ := addLE_antisymm

/-- Definitional characterization of `(addPartialOrder R).le`. -/
theorem addPartialOrder_le {R : Type*} [AddCommSemigroup R] [IsAddIdempotent R] (a b : R) :
    (addPartialOrder R).le a b ↔ addLE a b :=
  Iff.rfl

/-- In `BoolSemifield`, `addLE` coincides with the standard linear order `≤`. -/
theorem addLE_boolSemifield_iff {a b : BoolSemifield} : addLE a b ↔ a ≤ b := by
  cases a with | mk a =>
  cases b with | mk b =>
  cases a <;> cases b <;> simp only [addLE_iff] <;> decide

/-- In `MaxTropical R`, `addLE` coincides with the standard linear order `≤`. -/
theorem addLE_maxTropical_iff {R : Type*} [LinearOrder R] {a b : MaxTropical R} :
    addLE a b ↔ a ≤ b :=
  MaxTropical.add_eq_right_iff

/-- In `MinTropical R`, `addLE` is the dual order `b ≤ a`. -/
theorem addLE_minTropical_iff {R : Type*} [LinearOrder R] {a b : MinTropical R} :
    addLE a b ↔ b ≤ a :=
  MinTropical.add_eq_right_iff

end AddLEAPI

/-- Componentwise partial order on `ι → R` induced by `addLE`:
`vecLE X Y ↔ ∀ i, addLE (X i) (Y i)`. -/
def vecLE {ι R : Type*} [Add R] (X Y : ι → R) : Prop :=
  ∀ i, addLE (X i) (Y i)

section VecLEAPI

/-- Definitional unfolding of `vecLE`. -/
theorem vecLE_def {ι R : Type*} [Add R] (X Y : ι → R) :
    vecLE X Y = ∀ i, addLE (X i) (Y i) :=
  rfl

/-- Componentwise characterization of `vecLE`. -/
@[simp, grind =]
theorem vecLE_iff {ι R : Type*} [Add R] {X Y : ι → R} :
    vecLE X Y ↔ ∀ i, addLE (X i) (Y i) :=
  Iff.rfl

/-- Equivalence between `vecLE X Y` and vector addition `X + Y = Y`. -/
theorem vecLE_iff_add_eq {ι R : Type*} [Add R] {X Y : ι → R} :
    vecLE X Y ↔ X + Y = Y := by
  simp only [vecLE_iff, addLE_iff, funext_iff, Pi.add_apply]

/-- `vecLE X Y` agrees with `addLE X Y` for pointwise vector addition. -/
theorem vecLE_iff_addLE {ι R : Type*} [Add R] {X Y : ι → R} :
    vecLE X Y ↔ addLE X Y :=
  vecLE_iff_add_eq

/-- Reflexivity of `vecLE`. -/
@[refl]
theorem vecLE_refl {ι R : Type*} [Add R] [IsAddIdempotent R] (X : ι → R) : vecLE X X :=
  fun i ↦ addLE_refl (X i)

/-- Antisymmetry of `vecLE`. -/
theorem vecLE_antisymm {ι R : Type*} [AddCommMagma R] {X Y : ι → R} (hXY : vecLE X Y)
    (hYX : vecLE Y X) : X = Y :=
  funext fun i ↦ addLE_antisymm (hXY i) (hYX i)

/-- Transitivity of `vecLE`. -/
theorem vecLE_trans {ι R : Type*} [AddSemigroup R] {X Y Z : ι → R} (hXY : vecLE X Y)
    (hYZ : vecLE Y Z) : vecLE X Z :=
  fun i ↦ addLE_trans (hXY i) (hYZ i)

/-- Left vector summand lies below `X + Y` in `vecLE`. -/
theorem vecLE_add_left {ι R : Type*} [AddSemigroup R] [IsAddIdempotent R] (X Y : ι → R) :
    vecLE X (X + Y) :=
  fun i ↦ addLE_add_left (X i) (Y i)

/-- Right vector summand lies below `X + Y` in `vecLE`. -/
theorem vecLE_add_right {ι R : Type*} [AddCommSemigroup R] [IsAddIdempotent R] (X Y : ι → R) :
    vecLE Y (X + Y) :=
  fun i ↦ addLE_add_right (X i) (Y i)

/-- `vecLE (X + Y) Z` holds iff both `vecLE X Z` and `vecLE Y Z` hold. -/
theorem add_vecLE_iff {ι R : Type*} [AddCommSemigroup R] [IsAddIdempotent R] {X Y Z : ι → R} :
    vecLE (X + Y) Z ↔ vecLE X Z ∧ vecLE Y Z := by
  simp only [vecLE_iff, Pi.add_apply, add_addLE_iff, forall_and]

/-- Vector addition is monotone in both arguments with respect to `vecLE`. -/
theorem add_vecLE_add {ι R : Type*} [AddCommSemigroup R] [IsAddIdempotent R]
    {X₁ X₂ Y₁ Y₂ : ι → R} (hX : vecLE X₁ X₂) (hY : vecLE Y₁ Y₂) :
    vecLE (X₁ + Y₁) (X₂ + Y₂) :=
  fun i ↦ add_addLE_add (hX i) (hY i)

/-- Partial order on `ι → R` induced by `vecLE` (kept as a `def` rather than a global
`instance`). -/
@[instance_reducible]
def vecPartialOrder (ι R : Type*) [AddCommSemigroup R] [IsAddIdempotent R] :
    PartialOrder (ι → R) where
  le := vecLE
  le_refl := vecLE_refl
  le_trans _ _ _ := vecLE_trans
  le_antisymm _ _ := vecLE_antisymm

/-- Definitional characterization of `(vecPartialOrder ι R).le`. -/
theorem vecPartialOrder_le {ι R : Type*} [AddCommSemigroup R] [IsAddIdempotent R]
    (X Y : ι → R) : (vecPartialOrder ι R).le X Y ↔ vecLE X Y :=
  Iff.rfl

end VecLEAPI

/-! ### Linear Systems `X A = Y`, Row Expansion, and Order Compatibility -/

/-- Vector-matrix product `X A` over a constant-free `AddIdempSemiring`, whose `j`-th entry is
the join-sum `finsetSum Finset.univ Finset.univ_nonempty (fun i ↦ X i * A i j)`. -/
def aiVecMul {ι κ R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    (X : ι → R) (A : Matrix ι κ R) : κ → R :=
  fun j ↦ AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty (fun i ↦ X i * A i j)

section LinearSystemAndOrderCompat

/-- Definitional unfolding of `aiVecMul`. -/
theorem aiVecMul_def {ι κ R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    (X : ι → R) (A : Matrix ι κ R) :
    aiVecMul X A =
      fun j ↦ AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty (fun i ↦ X i * A i j) :=
  rfl

/-- Entry formula for `aiVecMul X A`. -/
@[simp, grind =]
theorem aiVecMul_apply {ι κ R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    (X : ι → R) (A : Matrix ι κ R) (j : κ) :
    aiVecMul X A j =
      AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty (fun i ↦ X i * A i j) :=
  rfl

/-- Under `toAddIdempSemiring R`, `aiVecMul X A` coincides with Mathlib's `X ᵥ* A`. -/
@[simp]
theorem aiVecMul_toAddIdempSemiring_eq_vecMul {ι κ R : Type*} [NonUnitalSemiring R]
    [IsAddIdempotent R] [Fintype ι] [Nonempty ι] (X : ι → R) (A : Matrix ι κ R) :
    @aiVecMul ι κ R (toAddIdempSemiring R) _ _ X A = X ᵥ* A := by
  ext j
  simp only [aiVecMul_apply, Matrix.vecMul, dotProduct]
  exact finsetSum_toAddIdempSemiring_eq_sum Finset.univ_nonempty (fun i ↦ X i * A i j)

/-- Row-sum expansion of `aiVecMul X A` as `x₁ A₁ + ⋯ + xₙ Aₙ` in `κ → R`. -/
theorem aiVecMul_eq_finsetSum_row {ι κ R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    (X : ι → R) (A : Matrix ι κ R) :
    aiVecMul X A =
      AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty (fun i j ↦ X i * A i j) := by
  ext j
  rw [aiVecMul_apply]
  symm
  exact AddIdempSemiring.map_finsetSum (fun v : κ → R ↦ v j) (fun _ _ ↦ rfl)
    Finset.univ_nonempty (fun i k ↦ X i * A i k)

/-- Right-additivity of `aiVecMul` in the matrix argument. -/
theorem aiVecMul_add {ι κ R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    (X : ι → R) (A B : Matrix ι κ R) :
    aiVecMul X (A + B) = aiVecMul X A + aiVecMul X B := by
  ext j
  simp only [aiVecMul_apply, Pi.add_apply, Matrix.add_apply]
  calc
    AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty
        (fun i ↦ X i * (A i j + B i j))
      = AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty
          (fun i ↦ X i * A i j + X i * B i j) :=
        AddIdempSemiring.finsetSum_congr Finset.univ_nonempty Finset.univ_nonempty rfl
          fun i _ ↦ left_distrib (X i) (A i j) (B i j)
    _ = AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty (fun i ↦ X i * A i j) +
          AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty (fun i ↦ X i * B i j) :=
        AddIdempSemiring.finsetSum_add Finset.univ_nonempty _ _

/-- Left-additivity of `aiVecMul` in the vector argument. -/
theorem add_aiVecMul {ι κ R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    (X Y : ι → R) (A : Matrix ι κ R) :
    aiVecMul (X + Y) A = aiVecMul X A + aiVecMul Y A := by
  ext j
  simp only [aiVecMul_apply, Pi.add_apply]
  calc
    AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty
        (fun i ↦ (X i + Y i) * A i j)
      = AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty
          (fun i ↦ X i * A i j + Y i * A i j) :=
        AddIdempSemiring.finsetSum_congr Finset.univ_nonempty Finset.univ_nonempty rfl
          fun i _ ↦ right_distrib (X i) (Y i) (A i j)
    _ = AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty (fun i ↦ X i * A i j) +
          AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty (fun i ↦ Y i * A i j) :=
        AddIdempSemiring.finsetSum_add Finset.univ_nonempty _ _

/-- Right-action associativity of `aiVecMul` with `AddIdempSemiring.MatrixSemiring`. -/
theorem aiVecMul_matrixSemiring_mul {ι R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    (X : ι → R) (A B : AddIdempSemiring.MatrixSemiring ι R) :
    aiVecMul (aiVecMul X (AddIdempSemiring.MatrixSemiring.ofMatrix.symm A))
        (AddIdempSemiring.MatrixSemiring.ofMatrix.symm B) =
      aiVecMul X (AddIdempSemiring.MatrixSemiring.ofMatrix.symm (A * B)) := by
  ext k
  let hu : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  calc
    aiVecMul (aiVecMul X (AddIdempSemiring.MatrixSemiring.ofMatrix.symm A))
        (AddIdempSemiring.MatrixSemiring.ofMatrix.symm B) k
      = AddIdempSemiring.finsetSum Finset.univ hu
          (fun j ↦ AddIdempSemiring.finsetSum Finset.univ hu (fun i ↦ X i * A i j) * B j k) :=
        rfl
    _ = AddIdempSemiring.finsetSum Finset.univ hu
          (fun j ↦ AddIdempSemiring.finsetSum Finset.univ hu (fun i ↦ X i * A i j * B j k)) :=
        AddIdempSemiring.finsetSum_congr hu hu rfl fun j _ ↦
          AddIdempSemiring.finsetSum_mul hu (fun i ↦ X i * A i j) (B j k)
    _ = AddIdempSemiring.finsetSum Finset.univ hu
          (fun i ↦ AddIdempSemiring.finsetSum Finset.univ hu (fun j ↦ X i * (A i j * B j k))) := by
        rw [AddIdempSemiring.finsetSum_comm]
        exact AddIdempSemiring.finsetSum_congr hu hu rfl fun i _ ↦
          AddIdempSemiring.finsetSum_congr hu hu rfl fun j _ ↦ mul_assoc _ _ _
    _ = AddIdempSemiring.finsetSum Finset.univ hu
          (fun i ↦ X i * (A * B) i k) :=
        AddIdempSemiring.finsetSum_congr hu hu rfl fun i _ ↦ by
          rw [← AddIdempSemiring.mul_finsetSum (X i) hu (fun j ↦ A i j * B j k),
            AddIdempSemiring.MatrixSemiring.mul_apply_finsetSum hu]
    _ = aiVecMul X (AddIdempSemiring.MatrixSemiring.ofMatrix.symm (A * B)) k := rfl

/-- Each scaled row `x_i A_i` lies below `aiVecMul X A` in `vecLE`. -/
theorem row_mul_addLE_aiVecMul {ι κ R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    (X : ι → R) (A : Matrix ι κ R) (i : ι) :
    vecLE (fun j ↦ X i * A i j) (aiVecMul X A) :=
  fun j ↦ AddIdempSemiring.natLE_finsetSum Finset.univ_nonempty (fun k ↦ X k * A k j)
    (Finset.mem_univ i)

/-- Each scaled row `x_i A_i` lies below `X ᵥ* A` in `vecLE`. -/
theorem row_mul_addLE_vecMul {ι κ R : Type*} [NonUnitalNonAssocSemiring R] [IsAddIdempotent R]
    [Fintype ι] (X : ι → R) (A : Matrix ι κ R) (i : ι) :
    vecLE (fun j ↦ X i * A i j) (X ᵥ* A) := by
  classical
  intro j
  simp only [Matrix.vecMul_apply_eq_sum]
  rw [← Finset.add_sum_erase (Finset.univ : Finset ι) (fun k ↦ X k * A k j) (Finset.mem_univ i)]
  exact addLE_add_left _ _

/-- Order compatibility with right vector addition: `vecLE X Y → vecLE (X + C) (Y + C)`. -/
theorem vecLE_add_right_compat {ι R : Type*} [AddCommSemigroup R] [IsAddIdempotent R]
    {X Y : ι → R} (h : vecLE X Y) (C : ι → R) : vecLE (X + C) (Y + C) :=
  add_vecLE_add h (vecLE_refl C)

/-- Order compatibility with left vector addition: `vecLE X Y → vecLE (C + X) (C + Y)`. -/
theorem vecLE_add_left_compat {ι R : Type*} [AddCommSemigroup R] [IsAddIdempotent R]
    (C : ι → R) {X Y : ι → R} (h : vecLE X Y) : vecLE (C + X) (C + Y) :=
  add_vecLE_add (vecLE_refl C) h

/-- Order compatibility of constant-free `aiVecMul` in the vector argument (both rectangular and
square matrices): `vecLE X Y → vecLE (aiVecMul X A) (aiVecMul Y A)`. -/
theorem aiVecMul_mono_left {ι κ R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    {X Y : ι → R} (h : vecLE X Y) (A : Matrix ι κ R) :
    vecLE (aiVecMul X A) (aiVecMul Y A) := by
  intro j
  rw [addLE_iff_natLE]
  exact (AddIdempSemiring.finsetSum_natLE_iff Finset.univ_nonempty _).mpr fun i _ ↦
    AddIdempSemiring.natLE_trans (AddIdempSemiring.mul_natLE_mul_right (h i) (A i j))
      (AddIdempSemiring.natLE_finsetSum Finset.univ_nonempty (fun k ↦ Y k * A k j)
        (Finset.mem_univ i))

/-- Order compatibility of constant-free `aiVecMul` in the matrix argument. -/
theorem aiVecMul_mono_right {ι κ R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    (X : ι → R) {A B : Matrix ι κ R} (h : ∀ i j, addLE (A i j) (B i j)) :
    vecLE (aiVecMul X A) (aiVecMul X B) := by
  intro j
  rw [addLE_iff_natLE]
  exact (AddIdempSemiring.finsetSum_natLE_iff Finset.univ_nonempty _).mpr fun i _ ↦
    AddIdempSemiring.natLE_trans (AddIdempSemiring.mul_natLE_mul_left (X i) (h i j))
      (AddIdempSemiring.natLE_finsetSum Finset.univ_nonempty (fun k ↦ X k * B k j)
        (Finset.mem_univ i))

/-- Order compatibility of unital `Matrix.vecMul` in the vector argument (both rectangular and
square matrices): `vecLE X Y → vecLE (X ᵥ* A) (Y ᵥ* A)`. -/
theorem vecMul_mono_left {ι κ R : Type*} [Semiring R] [IsAddIdempotent R] [Fintype ι]
    {X Y : ι → R} (h : vecLE X Y) (A : Matrix ι κ R) :
    vecLE (X ᵥ* A) (Y ᵥ* A) := by
  intro j
  simp only [Matrix.vecMul_apply_eq_sum]
  refine finset_sum_addLE Finset.univ (fun i ↦ X i * A i j) fun i _ ↦ ?_
  have hi : addLE (X i * A i j) (Y i * A i j) := mul_addLE_mul_right (h i) (A i j)
  have hrow : addLE (Y i * A i j) (∑ k : ι, Y k * A k j) :=
    row_mul_addLE_vecMul Y A i j
  exact addLE_trans hi hrow

/-- Order compatibility of unital `Matrix.vecMul` in the matrix argument. -/
theorem vecMul_mono_right {ι κ R : Type*} [Semiring R] [IsAddIdempotent R] [Fintype ι]
    (X : ι → R) {A B : Matrix ι κ R} (h : ∀ i j, addLE (A i j) (B i j)) :
    vecLE (X ᵥ* A) (X ᵥ* B) := by
  intro j
  simp only [Matrix.vecMul_apply_eq_sum]
  refine finset_sum_addLE Finset.univ (fun i ↦ X i * A i j) fun i _ ↦ ?_
  have hi : addLE (X i * A i j) (X i * B i j) := mul_addLE_mul_left (X i) (h i j)
  have hrow : addLE (X i * B i j) (∑ k : ι, X k * B k j) :=
    row_mul_addLE_vecMul X B i j
  exact addLE_trans hi hrow

/-- Order compatibility of the right `Matrix ι ι R`-semimodule action `rightMatrixModule`. -/
theorem rightMatrixModule_mono_left {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    [IsAddIdempotent R] (A : (Matrix ι ι R)ᵐᵒᵖ) {X Y : ι → R} (h : vecLE X Y) :
    vecLE (@HSMul.hSMul _ _ _ (@instHSMul _ _ (rightMatrixModule ι R).toSMul) A X)
      (@HSMul.hSMul _ _ _ (@instHSMul _ _ (rightMatrixModule ι R).toSMul) A Y) :=
  vecMul_mono_left h A.unop

end LinearSystemAndOrderCompat

/-! ### Maximal Solutions and General System Characterization -/

/-- A vector `Xhat` is the maximal solution of `aiVecMul X A = Y` over a constant-free
`AddIdempSemiring` if `aiVecMul Xhat A = Y` and every solution `Z` satisfies `Z + Xhat = Xhat`. -/
structure IsMaximalSolution {ι κ R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    (A : Matrix ι κ R) (Y : κ → R) (Xhat : ι → R) : Prop where
  /-- `Xhat` solves the linear system `aiVecMul Xhat A = Y`. -/
  sol : aiVecMul Xhat A = Y
  /-- Every solution `Z` is absorbed by `Xhat`: `Z + Xhat = Xhat`. -/
  le_max : ∀ Z : ι → R, aiVecMul Z A = Y → Z + Xhat = Xhat

/-- A vector `Xhat` is the maximal solution of `X ᵥ* A = Y` over a unital semiring if
`Xhat ᵥ* A = Y` and every solution `Z` satisfies `Z + Xhat = Xhat`. -/
structure IsUnitalMaximalSolution {ι κ R : Type*} [Semiring R] [Fintype ι]
    (A : Matrix ι κ R) (Y : κ → R) (Xhat : ι → R) : Prop where
  /-- `Xhat` solves the linear system `Xhat ᵥ* A = Y`. -/
  sol : Xhat ᵥ* A = Y
  /-- Every solution `Z` is absorbed by `Xhat`: `Z + Xhat = Xhat`. -/
  le_max : ∀ Z : ι → R, Z ᵥ* A = Y → Z + Xhat = Xhat

/-- Upper set `W_i = { x ∈ R | x * A_i + Y = Y }` associated with the `i`-th row of `A`. -/
def wSet {ι κ R : Type*} [Mul R] [Add R] (A : Matrix ι κ R) (Y : κ → R) (i : ι) : Set R :=
  { x : R | (fun j ↦ x * A i j) + Y = Y }

section MaximalSolutionAndMainTheorem

/-- Definitional unfolding of `IsMaximalSolution`. -/
theorem isMaximalSolution_def {ι κ R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    (A : Matrix ι κ R) (Y : κ → R) (Xhat : ι → R) :
    IsMaximalSolution A Y Xhat ↔
      aiVecMul Xhat A = Y ∧ ∀ Z : ι → R, aiVecMul Z A = Y → Z + Xhat = Xhat :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Equational characterization of `IsMaximalSolution`. -/
@[simp, grind =]
theorem isMaximalSolution_iff {ι κ R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    {A : Matrix ι κ R} {Y : κ → R} {Xhat : ι → R} :
    IsMaximalSolution A Y Xhat ↔
      aiVecMul Xhat A = Y ∧ ∀ Z : ι → R, aiVecMul Z A = Y → Z + Xhat = Xhat :=
  isMaximalSolution_def A Y Xhat

/-- Order-theoretic characterization of `IsMaximalSolution` via `vecLE Z Xhat`. -/
theorem isMaximalSolution_iff_vecLE {ι κ R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    {A : Matrix ι κ R} {Y : κ → R} {Xhat : ι → R} :
    IsMaximalSolution A Y Xhat ↔
      aiVecMul Xhat A = Y ∧ ∀ Z : ι → R, aiVecMul Z A = Y → vecLE Z Xhat := by
  simp only [isMaximalSolution_iff, vecLE_iff_add_eq]

/-- Any two maximal solutions of `aiVecMul X A = Y` are equal. -/
theorem IsMaximalSolution.unique {ι κ R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    {A : Matrix ι κ R} {Y : κ → R} {X₁ X₂ : ι → R} (h₁ : IsMaximalSolution A Y X₁)
    (h₂ : IsMaximalSolution A Y X₂) : X₁ = X₂ :=
  vecLE_antisymm ((isMaximalSolution_iff_vecLE.mp h₂).2 X₁ h₁.sol)
    ((isMaximalSolution_iff_vecLE.mp h₁).2 X₂ h₂.sol)

/-- Definitional unfolding of `IsUnitalMaximalSolution`. -/
theorem isUnitalMaximalSolution_def {ι κ R : Type*} [Semiring R] [Fintype ι]
    (A : Matrix ι κ R) (Y : κ → R) (Xhat : ι → R) :
    IsUnitalMaximalSolution A Y Xhat ↔
      Xhat ᵥ* A = Y ∧ ∀ Z : ι → R, Z ᵥ* A = Y → Z + Xhat = Xhat :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Equational characterization of `IsUnitalMaximalSolution`. -/
@[simp, grind =]
theorem isUnitalMaximalSolution_iff {ι κ R : Type*} [Semiring R] [Fintype ι]
    {A : Matrix ι κ R} {Y : κ → R} {Xhat : ι → R} :
    IsUnitalMaximalSolution A Y Xhat ↔
      Xhat ᵥ* A = Y ∧ ∀ Z : ι → R, Z ᵥ* A = Y → Z + Xhat = Xhat :=
  isUnitalMaximalSolution_def A Y Xhat

/-- Order-theoretic characterization of `IsUnitalMaximalSolution` via `vecLE Z Xhat`. -/
theorem isUnitalMaximalSolution_iff_vecLE {ι κ R : Type*} [Semiring R] [Fintype ι]
    {A : Matrix ι κ R} {Y : κ → R} {Xhat : ι → R} :
    IsUnitalMaximalSolution A Y Xhat ↔
      Xhat ᵥ* A = Y ∧ ∀ Z : ι → R, Z ᵥ* A = Y → vecLE Z Xhat := by
  simp only [isUnitalMaximalSolution_iff, vecLE_iff_add_eq]

/-- Any two maximal solutions of `X ᵥ* A = Y` are equal. -/
theorem IsUnitalMaximalSolution.unique {ι κ R : Type*} [Semiring R] [Fintype ι]
    {A : Matrix ι κ R} {Y : κ → R} {X₁ X₂ : ι → R} (h₁ : IsUnitalMaximalSolution A Y X₁)
    (h₂ : IsUnitalMaximalSolution A Y X₂) : X₁ = X₂ :=
  vecLE_antisymm ((isUnitalMaximalSolution_iff_vecLE.mp h₂).2 X₁ h₁.sol)
    ((isUnitalMaximalSolution_iff_vecLE.mp h₁).2 X₂ h₂.sol)

/-- Over an additively idempotent semiring with nonempty row index `ι`, `IsMaximalSolution` under
`toAddIdempSemiring` coincides with `IsUnitalMaximalSolution`. -/
theorem isMaximalSolution_toAddIdempSemiring_iff {ι κ R : Type*} [Semiring R]
    [IsAddIdempotent R] [Fintype ι] [Nonempty ι] {A : Matrix ι κ R} {Y : κ → R}
    {Xhat : ι → R} :
    @IsMaximalSolution ι κ R (toAddIdempSemiring R) _ _ A Y Xhat ↔
      IsUnitalMaximalSolution A Y Xhat := by
  let _ := toAddIdempSemiring R
  simp only [isMaximalSolution_iff, isUnitalMaximalSolution_iff,
    aiVecMul_toAddIdempSemiring_eq_vecMul]

/-- Definitional unfolding of `wSet`. -/
theorem wSet_def {ι κ R : Type*} [Mul R] [Add R] (A : Matrix ι κ R) (Y : κ → R) (i : ι) :
    wSet A Y i = { x : R | (fun j ↦ x * A i j) + Y = Y } :=
  rfl

/-- Membership characterization for `wSet A Y i`. -/
@[simp, grind =]
theorem mem_wSet_iff {ι κ R : Type*} [Mul R] [Add R] {A : Matrix ι κ R} {Y : κ → R}
    {i : ι} {x : R} :
    x ∈ wSet A Y i ↔ (fun j ↦ x * A i j) + Y = Y :=
  Iff.rfl

/-- Coordinatewise order characterization of membership in `wSet A Y i`. -/
theorem mem_wSet_iff_forall {ι κ R : Type*} [Mul R] [Add R] {A : Matrix ι κ R} {Y : κ → R}
    {i : ι} {x : R} :
    x ∈ wSet A Y i ↔ ∀ j, addLE (x * A i j) (Y j) := by
  simp only [mem_wSet_iff, funext_iff, Pi.add_apply, addLE_iff]

/-- Every coordinate `X i` of a solution to `aiVecMul X A = Y` belongs to `wSet A Y i`. -/
theorem sol_mem_wSet {ι κ R : Type*} [AddIdempSemiring R] [Fintype ι] [Nonempty ι]
    {A : Matrix ι κ R} {Y : κ → R} {X : ι → R} (hX : aiVecMul X A = Y) (i : ι) :
    X i ∈ wSet A Y i := by
  rw [mem_wSet_iff_forall]
  intro j
  simpa only [hX] using row_mul_addLE_aiVecMul X A i j

/-- Every coordinate `X i` of a solution to `X ᵥ* A = Y` belongs to `wSet A Y i`. -/
theorem unital_sol_mem_wSet {ι κ R : Type*} [NonUnitalNonAssocSemiring R] [IsAddIdempotent R]
    [Fintype ι] {A : Matrix ι κ R} {Y : κ → R} {X : ι → R} (hX : X ᵥ* A = Y) (i : ι) :
    X i ∈ wSet A Y i := by
  rw [mem_wSet_iff_forall]
  intro j
  simpa only [hX] using row_mul_addLE_vecMul X A i j

/-- **General maximal-solution theorem (constant-free)**: if each `wSet A Y i` attains its
maximum at `C i` and `aiVecMul X A = Y` has at least one solution, then `C` is the maximal
solution of the system. -/
theorem solucion_sistema_general {ι κ R : Type*} [AddIdempSemiring R] [Fintype ι]
    [Nonempty ι] {A : Matrix ι κ R} {Y : κ → R} {C : ι → R}
    (hC : ∀ i, C i ∈ wSet A Y i ∧ ∀ x ∈ wSet A Y i, addLE x (C i))
    (hsol : ∃ X : ι → R, aiVecMul X A = Y) :
    IsMaximalSolution A Y C := by
  have hle : ∀ Z : ι → R, aiVecMul Z A = Y → vecLE Z C := fun Z hZ i ↦
    (hC i).2 (Z i) (sol_mem_wSet hZ i)
  have hC_sol : aiVecMul C A = Y := by
    rcases hsol with ⟨X, hX⟩
    have hXC : vecLE X C := hle X hX
    have hlower : vecLE Y (aiVecMul C A) := by
      simpa only [hX] using aiVecMul_mono_left hXC A
    have hupper : vecLE (aiVecMul C A) Y := fun j ↦ by
      rw [addLE_iff_natLE]
      exact (AddIdempSemiring.finsetSum_natLE_iff Finset.univ_nonempty _).mpr fun i _ ↦
        mem_wSet_iff_forall.mp (hC i).1 j
    exact vecLE_antisymm hupper hlower
  exact isMaximalSolution_iff_vecLE.mpr ⟨hC_sol, hle⟩

/-- **General maximal-solution theorem (unital)**: if each `wSet A Y i` attains its maximum at
`C i` and `X ᵥ* A = Y` has at least one solution, then `C` is the maximal solution of the system
(without requiring `[Nonempty ι]`). -/
theorem unital_solucion_sistema_general {ι κ R : Type*} [Semiring R] [IsAddIdempotent R]
    [Fintype ι] {A : Matrix ι κ R} {Y : κ → R} {C : ι → R}
    (hC : ∀ i, C i ∈ wSet A Y i ∧ ∀ x ∈ wSet A Y i, addLE x (C i))
    (hsol : ∃ X : ι → R, X ᵥ* A = Y) :
    IsUnitalMaximalSolution A Y C := by
  have hle : ∀ Z : ι → R, Z ᵥ* A = Y → vecLE Z C := fun Z hZ i ↦
    (hC i).2 (Z i) (unital_sol_mem_wSet hZ i)
  have hC_sol : C ᵥ* A = Y := by
    rcases hsol with ⟨X, hX⟩
    have hXC : vecLE X C := hle X hX
    have hlower : vecLE Y (C ᵥ* A) := by
      simpa only [hX] using vecMul_mono_left hXC A
    have hupper : vecLE (C ᵥ* A) Y := fun j ↦ by
      simp only [Matrix.vecMul_apply_eq_sum]
      exact finset_sum_addLE Finset.univ (fun i ↦ C i * A i j)
        fun i _ ↦ mem_wSet_iff_forall.mp (hC i).1 j
    exact vecLE_antisymm hupper hlower
  exact isUnitalMaximalSolution_iff_vecLE.mpr ⟨hC_sol, hle⟩

end MaximalSolutionAndMainTheorem

/-! ### Nontrivial Intended-Domain Benchmarks -/

section Benchmarks

/-- Concrete `2 × 2` benchmark over `BoolSemifield` (unital setting): for `A = [[1, 0], [1, 1]]`
and `Y = (1, 1)`, `X₀ = (0, 1)` is a strictly smaller solution, `C = (1, 1)` is the maximal
solution obtained via `unital_solucion_sistema_general`, and `rightMatrixModule` satisfies
order-compatibility on `(A, X₀, C)`. -/
theorem boolSemifield_twoByTwo_maximalSolution :
    let A : Matrix (Fin 2) (Fin 2) BoolSemifield := Matrix.of ![![1, 0], ![1, 1]]
    let Y : Fin 2 → BoolSemifield := ![1, 1]
    let X₀ : Fin 2 → BoolSemifield := ![0, 1]
    let C : Fin 2 → BoolSemifield := ![1, 1]
    X₀ ᵥ* A = Y ∧ X₀ ≠ C ∧ vecLE X₀ C ∧
      vecLE (@HSMul.hSMul _ _ _ (@instHSMul _ _ (rightMatrixModule (Fin 2) BoolSemifield).toSMul)
        (MulOpposite.op A) X₀)
        (@HSMul.hSMul _ _ _ (@instHSMul _ _ (rightMatrixModule (Fin 2) BoolSemifield).toSMul)
          (MulOpposite.op A) C) ∧
      IsUnitalMaximalSolution A Y C := by
  intro A Y X₀ C
  have hX₀ : X₀ ᵥ* A = Y := by
    ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, A, Y, X₀]
  have hne : X₀ ≠ C := fun h ↦ by
    have h0 := congrFun h 0
    simp [X₀, C] at h0
  have hle : vecLE X₀ C := fun i ↦ by
    fin_cases i <;> simp [X₀, C, addLE]
  have hmod : vecLE
      (@HSMul.hSMul _ _ _ (@instHSMul _ _ (rightMatrixModule (Fin 2) BoolSemifield).toSMul)
        (MulOpposite.op A) X₀)
      (@HSMul.hSMul _ _ _ (@instHSMul _ _ (rightMatrixModule (Fin 2) BoolSemifield).toSMul)
        (MulOpposite.op A) C) :=
    rightMatrixModule_mono_left (MulOpposite.op A) hle
  have hC : ∀ i, C i ∈ wSet A Y i ∧ ∀ x ∈ wSet A Y i, addLE x (C i) := by
    intro i
    refine ⟨?_, fun x _ ↦ ?_⟩
    · fin_cases i <;> ext j <;> fin_cases j <;> simp [A, Y, C]
    · fin_cases i <;>
        (rcases BoolSemifield.eq_zero_or_eq_one x with rfl | rfl <;> simp [C, addLE])
  exact ⟨hX₀, hne, hle, hmod, unital_solucion_sistema_general hC ⟨X₀, hX₀⟩⟩

/-- Concrete `2 × 2` benchmark over `MaxTropical ℤ` (constant-free setting without `0`): for
`A = [[2, 5], [1, 3]]` and `Y = (4, 7)`, `X₀ = (2, 0)` is a strictly smaller solution, and
`C = (2, 3)` is the unique maximal solution obtained via `solucion_sistema_general`. -/
theorem maxTropical_int_twoByTwo_maximalSolution :
    let _ := maxTropicalAddIdempSemiring ℤ
    let A : Matrix (Fin 2) (Fin 2) (MaxTropical ℤ) :=
      Matrix.of ![![MaxTropical.trop 2, MaxTropical.trop 5],
        ![MaxTropical.trop 1, MaxTropical.trop 3]]
    let Y : Fin 2 → MaxTropical ℤ := ![MaxTropical.trop 4, MaxTropical.trop 7]
    let X₀ : Fin 2 → MaxTropical ℤ := ![MaxTropical.trop 2, MaxTropical.trop 0]
    let C : Fin 2 → MaxTropical ℤ := ![MaxTropical.trop 2, MaxTropical.trop 3]
    aiVecMul X₀ A = Y ∧ X₀ ≠ C ∧ vecLE X₀ C ∧ IsMaximalSolution A Y C := by
  intro _ A Y X₀ C
  let _ := maxTropicalAddIdempSemiring ℤ
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  have hsum : ∀ f : Fin 2 → MaxTropical ℤ,
      AddIdempSemiring.finsetSum Finset.univ Finset.univ_nonempty f = f 0 + f 1 := fun f ↦ by
    rw [AddIdempSemiring.finsetSum_congr Finset.univ_nonempty (Finset.insert_nonempty 0 {1})
      huniv (fun _ _ ↦ rfl), AddIdempSemiring.finsetSum_insert (Finset.singleton_nonempty 1),
      AddIdempSemiring.finsetSum_singleton]
  have hX₀ : aiVecMul X₀ A = Y := by
    ext j
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> apply MaxTropical.untrop_injective <;>
      simp only [aiVecMul_apply, hsum, A, Y, X₀, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, MaxTropical.untrop_add, MaxTropical.untrop_mul,
        MaxTropical.untrop_trop] <;> decide
  have hne : X₀ ≠ C := fun h ↦ by
    have h1 := congrArg MaxTropical.untrop (congrFun h 1)
    simp only [X₀, C, Matrix.cons_val_one, Matrix.cons_val_zero, MaxTropical.untrop_trop] at h1
    omega
  have hle : vecLE X₀ C := fun i ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rw [addLE_maxTropical_iff, ← MaxTropical.untrop_le_iff] <;> simp [X₀, C]
  have hC : ∀ i, C i ∈ wSet A Y i ∧ ∀ x ∈ wSet A Y i, addLE x (C i) := by
    intro i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine ⟨?_, fun x hx ↦ ?_⟩
      · rw [mem_wSet_iff_forall]
        intro j
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
          rw [addLE_maxTropical_iff, ← MaxTropical.untrop_le_iff] <;> simp [A, Y, C]
      · have h0 := mem_wSet_iff_forall.mp hx 0
        rw [addLE_maxTropical_iff, ← MaxTropical.untrop_le_iff] at h0
        simp only [A, Y, Matrix.of_apply, Matrix.cons_val_zero, MaxTropical.untrop_mul,
          MaxTropical.untrop_trop] at h0
        rw [addLE_maxTropical_iff, ← MaxTropical.untrop_le_iff]
        simp only [C, Matrix.cons_val_zero, MaxTropical.untrop_trop]
        omega
    · refine ⟨?_, fun x hx ↦ ?_⟩
      · rw [mem_wSet_iff_forall]
        intro j
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
          rw [addLE_maxTropical_iff, ← MaxTropical.untrop_le_iff] <;> simp [A, Y, C]
      · have h0 := mem_wSet_iff_forall.mp hx 0
        rw [addLE_maxTropical_iff, ← MaxTropical.untrop_le_iff] at h0
        simp only [A, Y, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          MaxTropical.untrop_mul, MaxTropical.untrop_trop] at h0
        rw [addLE_maxTropical_iff, ← MaxTropical.untrop_le_iff]
        simp only [C, Matrix.cons_val_one, Matrix.cons_val_zero, MaxTropical.untrop_trop]
        omega
  exact ⟨hX₀, hne, hle, solucion_sistema_general hC ⟨X₀, hX₀⟩⟩

end Benchmarks

end Papers.arxiv_2404_03294
