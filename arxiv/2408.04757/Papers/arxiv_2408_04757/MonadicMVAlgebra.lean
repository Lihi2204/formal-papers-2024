module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Castaño, José Patricio Díaz Varela,
   Gabriel Savoy, "Strong standard completeness theorems for S5-modal Lukasiewicz logics",
   arXiv:2408.04757, https://arxiv.org/abs/2408.04757v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MVAlgebra.Completeness
public import PaperLib.Algebra.MVAlgebra.Hom
public import PaperLib.Algebra.MVAlgebra.Ideal
public import PaperLib.ModelTheory.UniversalAlgebra.Subdirect
public import Mathlib.Order.CompleteLatticeIntervals

/-!
# Monadic MV-Algebras, Quantifier Calculus, Congruences, and Canonical Functional Algebras

Formalizes the algebraic foundations of monadic MV-algebras from Section 2.1 ("Basic definitions
and results", `main.tex` lines 97–175) of Castaño, Díaz Varela, and Savoy (`arXiv:2408.04757v1`),
proved completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04757.MonadicMVAlgebra`, `MonadicMVHom`, `MonadicMVEquiv`,
  `MonadicMVSubalgebra`: equational class `(M1)–(M5)`, morphisms, equivalences, subalgebras, and
  `PUnit`, binary/indexed product, and `ULift` instances.
- Quantifier arithmetic: all 14 monadic BL arithmetical laws and all 4 monadic MV quantifier laws
  (`mExists_eq_mvNeg_mForall_mvNeg`, `mForall_eq_mvNeg_mExists_mvNeg`, `mExists_mvAdd_const`,
  `mExists_mvImp_const`, `mExists_mvImp_mExists_self`, `mExists_mvPow`, `mExists_mvNSMul`,
  `mForall_mvPow`, `mForall_mvNSMul`).
- Structural theory: `range_mExists_eq_range_mForall`, `existsSubalgebra`,
  `mExists_isLeast_existsSubalgebra`, `mForall_isGreatest_existsSubalgebra`, `MonadicCongruence`,
  `MonadicIdeal`, `monadicCongruenceOrderIso`, `IsMonadicFSI`, `IsMonadicSI`, `IsSimpleMonadicMV`,
  `IsMVSubdirectlyIrreducible`, `isMonadicFSI_iff_isMVChain_existsSubalgebra`,
  `isMonadicSI_iff_existsSubalgebra`, `isSimpleMonadicMV_iff_isSimple_existsSubalgebra`.
- Canonical functional monadic MV-algebras: `FunctionalMMV`, `StandardFunctionalMMV`,
  `FunctionalMMV.ofCompleteLinearOrder`, `FunctionalMMV.congrLeft`,
  `FunctionalMMV.embedOfEmbedding`, `isSimpleMonadicMV_standardFunctionalMMV`,
  `exists_nonconstant_standardFunctionalMMV_bool`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.04757v1`):
- Equational axioms – (`main.tex` lines 99–107): `MonadicMVAlgebra`,
  `MonadicMVHom`, `MonadicMVEquiv`, `MonadicMVSubalgebra`.
-  (`main.tex` lines 109–117): `FunctionalMMV`,
  `StandardFunctionalMMV`, `FunctionalMMV.ofCompleteLinearOrder`, `FunctionalMMV.congrLeft`,
  `FunctionalMMV.embedOfEmbedding`.
-  (`main.tex` lines 123–134, items `(1)–(7)`):
  `range_mExists_eq_range_mForall`, `existsSubalgebra`, `mExists_isLeast_existsSubalgebra`,
  `mForall_isGreatest_existsSubalgebra`, `monadicCongruenceOrderIso`,
  `isMonadicFSI_iff_isMVChain_existsSubalgebra`, `isMonadicSI_iff_existsSubalgebra`,
  `isSimpleMonadicMV_iff_isSimple_existsSubalgebra`.
- Arithmetical quantifier lemma (`main.tex` lines 138–158, items `(1)–(14)`):
  `mForall_mExists_mvOne_mvZero`, `mForall_and_mExists_eq_self_of_mem_range`,
  `mForall_mvLe_and_mvLe_mExists`, `mForall_mono`, `mExists_mono`, `mForall_mvSup_of_mem_range`,
  `mExists_mvInf_of_mem_range`, `mForall_mvImp_of_mem_range`, `mExists_mvImp_le_of_mem_range`,
  `mForall_mvImp_const_of_mem_range`, `mExists_mvImp_const_le_of_mem_range`, `mForall_mvNeg`,
  `mExists_mvNeg_le`.
-  (`main.tex` lines 162–174, items `(1)–(4)`):
  `mExists_eq_mvNeg_mForall_mvNeg`, `mForall_eq_mvNeg_mExists_mvNeg`, `mExists_mvImp_mExists_self`,
  `mExists_mvPow`, `mExists_mvNSMul`, `mForall_mvPow`, `mForall_mvNSMul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_04757

open MVAlgebra

/-! ### Section 1: Equational Class `MonadicMVAlgebra` and Quantifier Arithmetic -/

/-- A monadic MV-algebra `(A, ⊕, ¬, 0, ∃, ∀)` is an `MVAlgebra` equipped with unary existential
and universal quantifiers `mExists` and `mForall` satisfying the five identities `(M1)–(M5)`. -/
class MonadicMVAlgebra (A : Type*) extends MVAlgebra A where
  /-- Existential quantifier `∃ x`. -/
  mExists : A → A
  /-- Universal quantifier `∀ x`. -/
  mForall : A → A
  /-- Universal instantiation identity `∀ x → x = 1`. -/
  mForall_imp_self (x : A) : mvImp (mForall x) x = mvOne
  /-- Left quantifier-implication identity `∀ (x → ∀ y) = ∃ x → ∀ y`. -/
  mForall_imp_mForall (x y : A) : mForall (mvImp x (mForall y)) = mvImp (mExists x) (mForall y)
  /-- Right quantifier-implication identity `∀ (∀ x → y) = ∀ x → ∀ y`. -/
  mForall_mForall_imp (x y : A) : mForall (mvImp (mForall x) y) = mvImp (mForall x) (mForall y)
  /-- Quantifier-disjunction identity `∀ (∃ x ∨ y) = ∃ x ∨ ∀ y`. -/
  mForall_mExists_sup (x y : A) : mForall (mvSup (mExists x) y) = mvSup (mExists x) (mForall y)
  /-- Quantifier-square identity `∃ (x * x) = ∃ x * ∃ x`. -/
  mExists_mvMul_self (x : A) : mExists (mvMul x x) = mvMul (mExists x) (mExists x)

open MonadicMVAlgebra

section Arithmetic
variable {A : Type*} [MonadicMVAlgebra A]

private theorem mvImp_mono_op {B : Type*} [MVAlgebra B] {x₁ x₂ y₁ y₂ : B}
    (hx : mvLe x₂ x₁) (hy : mvLe y₁ y₂) : mvLe (mvImp x₁ y₁) (mvImp x₂ y₂) :=
  mvAdd_mono (mvNeg_mvLe_mvNeg_iff.mpr hx) hy

private theorem mvSub_mvAdd_self_left {B : Type*} [MVAlgebra B] (c x : B) :
    mvSub (mvAdd c x) c = mvInf x (mvNeg c) := by
  rw [← mvNeg_neg (mvSub _ _), mvNeg_mvSub, mvImp_def, mvAdd_comm c x, ← mvNeg_neg x,
    ← mvSup_def (mvNeg x) c, mvNeg_neg, mvInf_def, mvNeg_neg]

theorem mForall_mvLe (a : A) : mvLe (mForall a) a := mvLe_iff_mvImp_eq_one.mpr (mForall_imp_self a)

@[simp, grind =] theorem mForall_mvOne : mForall (mvOne : A) = mvOne := by
  calc mForall (mvOne : A) = mForall (mvImp (mForall mvOne) mvOne) := by rw [mvImp_one]
    _ = mvImp (mForall mvOne) (mForall mvOne) := mForall_mForall_imp _ _
    _ = mvOne := mvImp_self _

@[simp, grind =] theorem mForall_mForall (a : A) : mForall (mForall a) = mForall a := by
  refine mvLe_antisymm (mForall_mvLe _) (mvLe_iff_mvImp_eq_one.mpr ?_)
  rw [← mForall_mForall_imp a (mForall a), mvImp_self, mForall_mvOne]

@[simp, grind =] theorem mForall_mExists (a : A) : mForall (mExists a) = mExists a := by
  calc mForall (mExists a) = mForall (mvSup (mExists a) (mExists a)) := by rw [mvSup_self]
    _ = mvSup (mExists a) (mForall (mExists a)) := mForall_mExists_sup a (mExists a)
    _ = mExists a := by rw [mvSup_comm]; exact mvSup_eq_right_of_mvLe (mForall_mvLe _)

theorem mvLe_mExists (a : A) : mvLe a (mExists a) := by
  refine mvLe_iff_mvImp_eq_one.mpr (one_mvLe_iff.mp ?_)
  have h : mForall (mvImp a (mExists a)) = mvOne := by
    rw [← mForall_mExists a, mForall_imp_mForall, mForall_mExists, mvImp_self]
  simpa [h] using mForall_mvLe (mvImp a (mExists a))

theorem mForall_mvLe_and_mvLe_mExists (a : A) : mvLe (mForall a) a ∧ mvLe a (mExists a) :=
  ⟨mForall_mvLe a, mvLe_mExists a⟩

theorem mForall_mono {a b : A} (h : mvLe a b) : mvLe (mForall a) (mForall b) := by
  rw [mvLe_iff_mvImp_eq_one, ← mForall_mForall_imp a b,
    mvLe_iff_mvImp_eq_one.mp (mvLe_trans (mForall_mvLe a) h), mForall_mvOne]

@[simp, grind =] theorem mExists_mForall (a : A) : mExists (mForall a) = mForall a := by
  refine mvLe_antisymm (mvLe_iff_mvImp_eq_one.mpr ?_) (mvLe_mExists _)
  rw [← mForall_imp_mForall (mForall a) a, mvImp_self, mForall_mvOne]

@[simp, grind =] theorem mExists_mExists (a : A) : mExists (mExists a) = mExists a := by
  conv_lhs => rw [← mForall_mExists a]
  rw [mExists_mForall, mForall_mExists]

theorem mExists_mono {a b : A} (h : mvLe a b) : mvLe (mExists a) (mExists b) := by
  have h1 : mForall (mvImp a (mForall (mExists b))) = mvOne := by
    rw [mForall_mExists, mvLe_iff_mvImp_eq_one.mp (mvLe_trans h (mvLe_mExists b)), mForall_mvOne]
  rw [mForall_imp_mForall, mForall_mExists] at h1
  exact mvLe_iff_mvImp_eq_one.mpr h1

@[simp, grind =] theorem mExists_mvOne : mExists (mvOne : A) = mvOne :=
  one_mvLe_iff.mp (mvLe_mExists mvOne)
@[simp, grind =] theorem mForall_mvZero : mForall (mvZero : A) = mvZero :=
  mvLe_zero_iff.mp (mForall_mvLe mvZero)
@[simp, grind =] theorem mExists_mvZero : mExists (mvZero : A) = mvZero := by
  rw [← mForall_mvZero (A := A), mExists_mForall, mForall_mvZero]

theorem mForall_mExists_mvOne_mvZero :
    mForall (mvOne : A) = mvOne ∧ mExists (mvOne : A) = mvOne ∧
      mForall (mvZero : A) = mvZero ∧ mExists (mvZero : A) = mvZero :=
  ⟨mForall_mvOne, mExists_mvOne, mForall_mvZero, mExists_mvZero⟩

theorem mForall_eq_self_of_mem_range {c : A} (hc : c ∈ Set.range (mExists : A → A)) :
    mForall c = c := by rcases hc with ⟨x, rfl⟩; exact mForall_mExists x
theorem mExists_eq_self_of_mem_range {c : A} (hc : c ∈ Set.range (mExists : A → A)) :
    mExists c = c := by rcases hc with ⟨x, rfl⟩; exact mExists_mExists x
theorem mForall_and_mExists_eq_self_of_mem_range {c : A} (hc : c ∈ Set.range (mExists : A → A)) :
    mForall c = c ∧ mExists c = c :=
  ⟨mForall_eq_self_of_mem_range hc, mExists_eq_self_of_mem_range hc⟩

theorem mem_range_mExists_iff {c : A} : c ∈ Set.range (mExists : A → A) ↔ mExists c = c :=
  ⟨mExists_eq_self_of_mem_range, fun h ↦ ⟨c, h⟩⟩
theorem mem_range_mForall_iff {c : A} : c ∈ Set.range (mForall : A → A) ↔ mForall c = c :=
  ⟨by rintro ⟨x, rfl⟩; exact mForall_mForall x, fun h ↦ ⟨c, h⟩⟩

theorem range_mExists_eq_range_mForall :
    Set.range (mExists : A → A) = Set.range (mForall : A → A) := by
  ext c; rw [mem_range_mExists_iff, mem_range_mForall_iff]
  exact ⟨fun h ↦ by rw [← h, mForall_mExists], fun h ↦ by rw [← h, mExists_mForall]⟩

theorem mForall_mvSup_of_mem_range (a : A) {c : A} (hc : c ∈ Set.range (mExists : A → A)) :
    mForall (mvSup a c) = mvSup (mForall a) c := by
  rcases hc with ⟨x, rfl⟩; rw [mvSup_comm a, mForall_mExists_sup, mvSup_comm]

@[simp, grind =] theorem mExists_mvSup (a b : A) :
    mExists (mvSup a b) = mvSup (mExists a) (mExists b) := by
  refine mvLe_antisymm ?_ (mvSup_le (mExists_mono (mvLe_mvSup_left a b))
    (mExists_mono (mvLe_mvSup_right a b)))
  have hmem : mvSup (mExists a) (mExists b) ∈ Set.range (mExists : A → A) := by
    rw [range_mExists_eq_range_mForall, mem_range_mForall_iff, mForall_mExists_sup, mForall_mExists]
  simpa [mExists_eq_self_of_mem_range hmem] using mExists_mono
    (mvSup_le (mvLe_trans (mvLe_mExists a) (mvLe_mvSup_left _ _))
      (mvLe_trans (mvLe_mExists b) (mvLe_mvSup_right _ _)))

theorem mForall_mvImp_of_mem_range (a : A) {c : A} (hc : c ∈ Set.range (mExists : A → A)) :
    mForall (mvImp a c) = mvImp (mExists a) c := by
  rw [← mForall_eq_self_of_mem_range hc, mForall_imp_mForall, mForall_eq_self_of_mem_range hc]

theorem mForall_mvImp_const_of_mem_range {c : A} (hc : c ∈ Set.range (mExists : A → A)) (a : A) :
    mForall (mvImp c a) = mvImp c (mForall a) := by
  conv_lhs => rw [← mForall_eq_self_of_mem_range hc]
  rw [mForall_mForall_imp, mForall_eq_self_of_mem_range hc]

theorem mForall_mvNeg (a : A) : mForall (mvNeg a) = mvNeg (mExists a) := by
  simpa only [mvImp_zero] using mForall_mvImp_of_mem_range a ⟨mvZero, mExists_mvZero⟩

theorem mExists_eq_mvNeg_mForall_mvNeg (a : A) : mExists a = mvNeg (mForall (mvNeg a)) := by
  rw [mForall_mvNeg, mvNeg_neg]
theorem mExists_mvNeg (a : A) : mExists (mvNeg a) = mvNeg (mForall a) := by
  rw [mExists_eq_mvNeg_mForall_mvNeg, mvNeg_neg]
theorem mForall_eq_mvNeg_mExists_mvNeg (a : A) : mForall a = mvNeg (mExists (mvNeg a)) := by
  rw [mExists_mvNeg, mvNeg_neg]
theorem mExists_mvNeg_le (a : A) : mvLe (mExists (mvNeg a)) (mvNeg (mForall a)) := by
  rw [mExists_mvNeg]; exact mvLe_refl _

@[simp, grind =] theorem mForall_mvInf (a b : A) :
    mForall (mvInf a b) = mvInf (mForall a) (mForall b) := by
  rw [mvInf_def, mForall_eq_mvNeg_mExists_mvNeg, mvNeg_neg, mExists_mvSup, mExists_mvNeg,
    mExists_mvNeg, ← mvInf_def]

theorem mvNeg_mem_range_mExists {c : A} (hc : c ∈ Set.range (mExists : A → A)) :
    mvNeg c ∈ Set.range (mExists : A → A) := by
  rw [mem_range_mExists_iff, mExists_mvNeg, mForall_eq_self_of_mem_range hc]

theorem mvImp_mem_range_mExists {c d : A}
    (hc : c ∈ Set.range (mExists : A → A)) (hd : d ∈ Set.range (mExists : A → A)) :
    mvImp c d ∈ Set.range (mExists : A → A) := by
  rw [range_mExists_eq_range_mForall]
  exact ⟨mvImp c d, by rw [mForall_mvImp_of_mem_range c hd, mExists_eq_self_of_mem_range hc]⟩

theorem mvAdd_mem_range_mExists {c d : A}
    (hc : c ∈ Set.range (mExists : A → A)) (hd : d ∈ Set.range (mExists : A → A)) :
    mvAdd c d ∈ Set.range (mExists : A → A) := by
  simpa only [mvImp_def, mvNeg_neg] using mvImp_mem_range_mExists (mvNeg_mem_range_mExists hc) hd

theorem mExists_mvInf_of_mem_range (a : A) {c : A} (hc : c ∈ Set.range (mExists : A → A)) :
    mExists (mvInf a c) = mvInf (mExists a) c := by
  rw [mvInf_def, mExists_eq_mvNeg_mForall_mvNeg, mvNeg_neg,
    mForall_mvSup_of_mem_range (mvNeg a) (mvNeg_mem_range_mExists hc), mForall_mvNeg, ← mvInf_def]

theorem mExists_mvImp_le_of_mem_range (a : A) {c : A} (hc : c ∈ Set.range (mExists : A → A)) :
    mvLe (mExists (mvImp a c)) (mvImp (mForall a) c) := by
  have ha : mForall a ∈ Set.range (mExists : A → A) := by
    rw [range_mExists_eq_range_mForall]; exact ⟨a, rfl⟩
  simpa [mExists_eq_self_of_mem_range (mvImp_mem_range_mExists ha hc)] using
    mExists_mono (mvImp_mono_op (mForall_mvLe a) (mvLe_refl c))

theorem mExists_mvImp_const_le_of_mem_range {c : A} (hc : c ∈ Set.range (mExists : A → A))
    (a : A) : mvLe (mExists (mvImp c a)) (mvImp c (mExists a)) := by
  simpa [mExists_eq_self_of_mem_range (mvImp_mem_range_mExists hc ⟨a, rfl⟩)] using
    mExists_mono (mvImp_mono_op (mvLe_refl c) (mvLe_mExists a))

theorem mExists_mvAdd_le (x y : A) :
    mvLe (mExists (mvAdd x y)) (mvAdd (mExists x) (mExists y)) := by
  simpa [mExists_eq_self_of_mem_range (mvAdd_mem_range_mExists (A := A) ⟨x, rfl⟩ ⟨y, rfl⟩)] using
    mExists_mono (mvAdd_mono (mvLe_mExists x) (mvLe_mExists y))

end Arithmetic

/-! ### Section 2: `existsSubalgebra`, Adjointness, and Power/Multiple Laws -/

section ExistsSubalgebraAndPowers
variable {A : Type*} [MonadicMVAlgebra A]

variable (A) in
/-- Bundled MV-subalgebra `∃ A` of a monadic MV-algebra `A` with carrier `Set.range mExists`. -/
def existsSubalgebra : MVSubalgebra A where
  carrier := Set.range (mExists : A → A)
  mvZero_mem' := ⟨mvZero, mExists_mvZero⟩
  mvNeg_mem' hx := mvNeg_mem_range_mExists hx
  mvAdd_mem' hx hy := mvAdd_mem_range_mExists hx hy

theorem existsSubalgebra_def : (existsSubalgebra A : Set A) = Set.range (mExists : A → A) := by rfl
@[simp, grind =] theorem mem_existsSubalgebra {x : A} :
    x ∈ existsSubalgebra A ↔ x ∈ Set.range (mExists : A → A) := Iff.rfl
theorem mem_existsSubalgebra_iff_mExists_eq {x : A} : x ∈ existsSubalgebra A ↔ mExists x = x :=
  mem_range_mExists_iff
theorem mem_existsSubalgebra_iff_mForall_eq {x : A} : x ∈ existsSubalgebra A ↔ mForall x = x := by
  rw [mem_existsSubalgebra, range_mExists_eq_range_mForall, mem_range_mForall_iff]
theorem mExists_mem_existsSubalgebra (a : A) : mExists a ∈ existsSubalgebra A := ⟨a, rfl⟩
theorem mForall_mem_existsSubalgebra (a : A) : mForall a ∈ existsSubalgebra A := by
  rw [mem_existsSubalgebra_iff_mForall_eq, mForall_mForall]

/-- Bundled element `∃ a` in `existsSubalgebra A`. -/
def mExistsElem (a : A) : existsSubalgebra A := ⟨mExists a, mExists_mem_existsSubalgebra a⟩
theorem mExistsElem_def (a : A) : mExistsElem a = ⟨mExists a, mExists_mem_existsSubalgebra a⟩ := by
  rfl
@[simp, grind =] theorem coe_mExistsElem (a : A) :
    ((mExistsElem a : existsSubalgebra A) : A) = mExists a := by rfl

/-- Bundled element `∀ a` in `existsSubalgebra A`. -/
def mForallElem (a : A) : existsSubalgebra A := ⟨mForall a, mForall_mem_existsSubalgebra a⟩
theorem mForallElem_def (a : A) : mForallElem a = ⟨mForall a, mForall_mem_existsSubalgebra a⟩ := by
  rfl
@[simp, grind =] theorem coe_mForallElem (a : A) :
    ((mForallElem a : existsSubalgebra A) : A) = mForall a := by rfl

theorem mExists_isLeast_existsSubalgebra (a : A) :
    mExists a ∈ existsSubalgebra A ∧ mvLe a (mExists a) ∧
      ∀ c ∈ existsSubalgebra A, mvLe a c → mvLe (mExists a) c :=
  ⟨mExists_mem_existsSubalgebra a, mvLe_mExists a, fun _ hc hac ↦ by
    simpa [mExists_eq_self_of_mem_range hc] using mExists_mono hac⟩

theorem mForall_isGreatest_existsSubalgebra (a : A) :
    mForall a ∈ existsSubalgebra A ∧ mvLe (mForall a) a ∧
      ∀ c ∈ existsSubalgebra A, mvLe c a → mvLe c (mForall a) :=
  ⟨mForall_mem_existsSubalgebra a, mForall_mvLe a, fun _ hc hca ↦ by
    simpa [mForall_eq_self_of_mem_range hc] using mForall_mono hca⟩

theorem isLeast_toAsResiduatedLattice_mExists (a : A) :
    IsLeast {c : AsResiduatedLattice A |
      ofAsResiduatedLattice c ∈ existsSubalgebra A ∧ toAsResiduatedLattice a ≤ c}
      (toAsResiduatedLattice (mExists a)) := by
  refine ⟨⟨by
      rw [ofAsResiduatedLattice_toAsResiduatedLattice]; exact mExists_mem_existsSubalgebra a,
    toAsResiduatedLattice_le_iff.mpr (mvLe_mExists a)⟩, fun c ⟨hc, hac⟩ ↦ ?_⟩
  rw [← toAsResiduatedLattice_ofAsResiduatedLattice c, toAsResiduatedLattice_le_iff] at hac ⊢
  exact (mExists_isLeast_existsSubalgebra a).2.2 _ hc hac

theorem isGreatest_toAsResiduatedLattice_mForall (a : A) :
    IsGreatest {c : AsResiduatedLattice A |
      ofAsResiduatedLattice c ∈ existsSubalgebra A ∧ c ≤ toAsResiduatedLattice a}
      (toAsResiduatedLattice (mForall a)) := by
  refine ⟨⟨by
      rw [ofAsResiduatedLattice_toAsResiduatedLattice]; exact mForall_mem_existsSubalgebra a,
    toAsResiduatedLattice_le_iff.mpr (mForall_mvLe a)⟩, fun c ⟨hc, hca⟩ ↦ ?_⟩
  rw [← toAsResiduatedLattice_ofAsResiduatedLattice c, toAsResiduatedLattice_le_iff] at hca ⊢
  exact (mForall_isGreatest_existsSubalgebra a).2.2 _ hc hca

theorem mExists_mvAdd_const {c : A} (hc : c ∈ existsSubalgebra A) (b : A) :
    mExists (mvAdd c b) = mvAdd c (mExists b) := by
  refine mvLe_antisymm (by simpa [mExists_eq_self_of_mem_range hc] using mExists_mvAdd_le c b) ?_
  let d := mExists (mvAdd c b)
  have hsub : mvLe (mvInf b (mvNeg c)) (mvSub d c) := by
    rw [← mvSub_mvAdd_self_left c b]; exact mvSub_mono (mvLe_mExists (mvAdd c b)) (mvLe_refl c)
  have hsub_mem : mvSub d c ∈ existsSubalgebra A :=
    (existsSubalgebra A).mvMul_mem (mExists_mem_existsSubalgebra _)
      ((existsSubalgebra A).mvNeg_mem hc)
  have hex := mExists_mono hsub
  rwa [mExists_mvInf_of_mem_range b (mvNeg_mem_range_mExists hc),
    mExists_eq_self_of_mem_range hsub_mem, ← mvSub_mvAdd_self_left c (mExists b), mvSub_le_iff,
    ← mvSup_eq_mvAdd_mvSub c d,
    mvSup_eq_right_of_mvLe (mvLe_trans (mvLe_mvAdd_left c b) (mvLe_mExists _))] at hex

theorem mExists_mvImp_const {c : A} (hc : c ∈ existsSubalgebra A) (b : A) :
    mExists (mvImp c b) = mvImp c (mExists b) := by
  rw [mvImp_def, mExists_mvAdd_const ((existsSubalgebra A).mvNeg_mem hc), ← mvImp_def]

@[simp, grind =] theorem mExists_mvImp_mExists_self (a : A) :
    mExists (mvImp (mExists a) a) = mvOne := by
  rw [mExists_mvImp_const (mExists_mem_existsSubalgebra a), mvImp_self]

private theorem mvPow_add_antitone {B : Type*} [MVAlgebra B] (x : B) (m d : ℕ) :
    mvLe (mvPow x (m + d)) (mvPow x m) := by
  induction d with
  | zero => exact mvLe_refl _
  | succ d ih => rw [← Nat.add_assoc, mvPow_succ]; exact mvLe_trans (mvMul_le_left _ _) ih

private theorem mExists_mvPow_mvImp_mExists_self (a : A) (n : ℕ) :
    mExists (mvPow (mvImp (mExists a) a) n) = mvOne := by
  have hpow : ∀ (x : A) (k : ℕ), mExists (mvPow x (2 ^ k)) = mvPow (mExists x) (2 ^ k) := by
    intro x k; induction k with
    | zero => simp [mvPow_one]
    | succ k ih =>
      rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by omega, mvPow_add, mExists_mvMul_self, ih, ← mvPow_add]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.lt_two_pow_self (n := n)).le
  have h1 : mExists (mvPow (mvImp (mExists a) a) (2 ^ n)) = mvOne := by
    rw [hpow, mExists_mvImp_mExists_self, mvOne_mvPow]
  exact one_mvLe_iff.mp (h1 ▸ hd ▸ mExists_mono (mvPow_add_antitone _ n d))

private theorem mvPow_mvImp_le {B : Type*} [MVAlgebra B] (c a : B) (n : ℕ) :
    mvLe (mvPow (mvImp c a) n) (mvImp (mvPow c n) (mvPow a n)) := by
  rw [← mvLe_mvMul_iff_mvLe_mvImp]
  induction n with
  | zero => simp [mvPow_zero, mvMul_one, mvLe_refl]
  | succ n ih =>
    rw [mvPow_succ, mvPow_succ, mvPow_succ]
    have h : mvMul (mvMul (mvPow c n) c) (mvMul (mvPow (mvImp c a) n) (mvImp c a)) =
        mvMul (mvMul (mvPow c n) (mvPow (mvImp c a) n)) (mvMul c (mvImp c a)) := by
      rw [mvMul_assoc, mvMul_assoc, ← mvMul_assoc c, mvMul_comm c (mvPow (mvImp c a) n),
        mvMul_assoc]
    rw [h]; exact mvMul_mono ih (mvInf_eq_mvMul_mvImp c a ▸ mvInf_le_right c a)

private theorem mvPow_mvImp_le_mvNSMul {B : Type*} [MVAlgebra B] (c a : B) (n : ℕ) :
    mvLe (mvPow (mvImp c a) n) (mvImp (mvNSMul n c) (mvNSMul n a)) := by
  rw [← mvNeg_mvLe_mvNeg_iff, mvNeg_mvImp, mvNeg_mvPow, mvNeg_mvImp]
  induction n with
  | zero => simp [mvNSMul_zero, mvSub_self, mvLe_refl]
  | succ n ih =>
    rw [mvNSMul_succ, mvNSMul_succ, mvNSMul_succ]
    exact mvLe_trans (mvSub_mvAdd_le _ _ _ _) (mvAdd_mono ih (mvLe_refl _))

@[simp, grind =] theorem mExists_mvPow (a : A) (n : ℕ) :
    mExists (mvPow a n) = mvPow (mExists a) n := by
  have hc : mvPow (mExists a) n ∈ existsSubalgebra A := by
    induction n with
    | zero => exact (existsSubalgebra A).mvOne_mem
    | succ n ih => exact (existsSubalgebra A).mvMul_mem ih (mExists_mem_existsSubalgebra a)
  refine mvLe_antisymm
    (by simpa [mExists_eq_self_of_mem_range hc] using mExists_mono (mvPow_mono (mvLe_mExists a) n))
    ?_
  rw [mvLe_iff_mvImp_eq_one, ← mExists_mvImp_const hc]
  exact one_mvLe_iff.mp (mExists_mvPow_mvImp_mExists_self a n ▸
    mExists_mono (mvPow_mvImp_le (mExists a) a n))

@[simp, grind =] theorem mExists_mvNSMul (n : ℕ) (a : A) :
    mExists (mvNSMul n a) = mvNSMul n (mExists a) := by
  have hc : mvNSMul n (mExists a) ∈ existsSubalgebra A := by
    induction n with
    | zero => exact (existsSubalgebra A).mvZero_mem
    | succ n ih => exact (existsSubalgebra A).mvAdd_mem ih (mExists_mem_existsSubalgebra a)
  refine mvLe_antisymm
    (by simpa [mExists_eq_self_of_mem_range hc] using
      mExists_mono (mvNSMul_mono (mvLe_mExists a) n)) ?_
  rw [mvLe_iff_mvImp_eq_one, ← mExists_mvImp_const hc]
  exact one_mvLe_iff.mp (mExists_mvPow_mvImp_mExists_self a n ▸
    mExists_mono (mvPow_mvImp_le_mvNSMul (mExists a) a n))

@[simp, grind =] theorem mForall_mvPow (a : A) (n : ℕ) :
    mForall (mvPow a n) = mvPow (mForall a) n := by
  rw [mForall_eq_mvNeg_mExists_mvNeg, mvNeg_mvPow, mExists_mvNSMul, mExists_mvNeg, ← mvNeg_mvPow,
    mvNeg_neg]

@[simp, grind =] theorem mForall_mvNSMul (n : ℕ) (a : A) :
    mForall (mvNSMul n a) = mvNSMul n (mForall a) := by
  rw [mForall_eq_mvNeg_mExists_mvNeg, mvNeg_mvNSMul, mExists_mvPow, mExists_mvNeg, ← mvNeg_mvNSMul,
    mvNeg_neg]

end ExistsSubalgebraAndPowers

/-! ### Section 3: Morphisms, Isomorphisms, Subalgebras, and Products -/

/-- Bundled homomorphism of monadic MV-algebras preserving `0`, `¬`, `⊕`, `∃`, and `∀`. -/
structure MonadicMVHom (A B : Type*) [MonadicMVAlgebra A] [MonadicMVAlgebra B] extends
    MVHom A B where
  /-- Preservation of `mExists`. -/
  map_mExists' (x : A) : toFun (mExists x) = mExists (toFun x)
  /-- Preservation of `mForall`. -/
  map_mForall' (x : A) : toFun (mForall x) = mForall (toFun x)

namespace MonadicMVHom
variable {A B C D : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B] [MonadicMVAlgebra C]
  [MonadicMVAlgebra D]

instance instFunLike : FunLike (MonadicMVHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact MVHom.ext (congrFun h)

@[ext] theorem ext {f g : MonadicMVHom A B} (h : ∀ x : A, f x = g x) : f = g := DFunLike.ext f g h
theorem toMVHom_def (f : MonadicMVHom A B) : ⇑f.toMVHom = ⇑f := by rfl
@[simp, grind =] theorem toMVHom_apply (f : MonadicMVHom A B) (x : A) : f.toMVHom x = f x := by rfl
@[simp, grind =] theorem map_mvZero (f : MonadicMVHom A B) : f mvZero = mvZero :=
  f.toMVHom.map_mvZero
@[simp, grind =] theorem map_mvOne (f : MonadicMVHom A B) : f mvOne = mvOne := f.toMVHom.map_mvOne
@[simp, grind =] theorem map_mvNeg (f : MonadicMVHom A B) (x : A) : f (mvNeg x) = mvNeg (f x) :=
  f.toMVHom.map_mvNeg x
@[simp, grind =] theorem map_mvAdd (f : MonadicMVHom A B) (x y : A) :
    f (mvAdd x y) = mvAdd (f x) (f y) := f.toMVHom.map_mvAdd x y
@[simp, grind =] theorem map_mvMul (f : MonadicMVHom A B) (x y : A) :
    f (mvMul x y) = mvMul (f x) (f y) := f.toMVHom.map_mvMul x y
@[simp, grind =] theorem map_mvSub (f : MonadicMVHom A B) (x y : A) :
    f (mvSub x y) = mvSub (f x) (f y) := f.toMVHom.map_mvSub x y
@[simp, grind =] theorem map_mvImp (f : MonadicMVHom A B) (x y : A) :
    f (mvImp x y) = mvImp (f x) (f y) := f.toMVHom.map_mvImp x y
@[simp, grind =] theorem map_mvSup (f : MonadicMVHom A B) (x y : A) :
    f (mvSup x y) = mvSup (f x) (f y) := f.toMVHom.map_mvSup x y
@[simp, grind =] theorem map_mvInf (f : MonadicMVHom A B) (x y : A) :
    f (mvInf x y) = mvInf (f x) (f y) := f.toMVHom.map_mvInf x y
@[simp, grind =] theorem map_mvNSMul (f : MonadicMVHom A B) (n : ℕ) (x : A) :
    f (mvNSMul n x) = mvNSMul n (f x) := f.toMVHom.map_mvNSMul n x
@[simp, grind =] theorem map_mvPow (f : MonadicMVHom A B) (x : A) (n : ℕ) :
    f (mvPow x n) = mvPow (f x) n := f.toMVHom.map_mvPow x n
@[simp, grind =] theorem map_mvDist (f : MonadicMVHom A B) (x y : A) :
    f (mvDist x y) = mvDist (f x) (f y) := f.toMVHom.map_mvDist x y
@[simp, grind =] theorem map_mExists (f : MonadicMVHom A B) (x : A) :
    f (mExists x) = mExists (f x) := f.map_mExists' x
@[simp, grind =] theorem map_mForall (f : MonadicMVHom A B) (x : A) :
    f (mForall x) = mForall (f x) := f.map_mForall' x
theorem map_mvLe (f : MonadicMVHom A B) {x y : A} (h : mvLe x y) : mvLe (f x) (f y) :=
  f.toMVHom.map_mvLe h

/-- Construct a `MonadicMVHom` from an `MVHom` preserving `mForall`. -/
def ofMapMForall (f : MVHom A B) (h : ∀ x : A, f (mForall x) = mForall (f x)) :
    MonadicMVHom A B where
  toMVHom := f
  map_mExists' x := by
    change f (mExists x) = mExists (f x)
    rw [mExists_eq_mvNeg_mForall_mvNeg, f.map_mvNeg, h, f.map_mvNeg,
      ← mExists_eq_mvNeg_mForall_mvNeg]
  map_mForall' := h

theorem ofMapMForall_def (f : MVHom A B) (h : ∀ x : A, f (mForall x) = mForall (f x)) :
    ⇑(ofMapMForall f h) = ⇑f := by rfl
@[simp, grind =] theorem ofMapMForall_apply (f : MVHom A B)
    (h : ∀ x : A, f (mForall x) = mForall (f x)) (x : A) : ofMapMForall f h x = f x := by rfl

variable (A) in
/-- Identity monadic MV-homomorphism on `A`. -/
def id : MonadicMVHom A A := ⟨MVHom.id A, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem id_def : ⇑(MonadicMVHom.id A) = _root_.id := by rfl
@[simp, grind =] theorem id_apply (x : A) : MonadicMVHom.id A x = x := by rfl

/-- Composition of monadic MV-homomorphisms. -/
def comp (g : MonadicMVHom B C) (f : MonadicMVHom A B) : MonadicMVHom A C :=
  ⟨g.toMVHom.comp f.toMVHom, fun x ↦ (congrArg g (f.map_mExists x)).trans (g.map_mExists _),
    fun x ↦ (congrArg g (f.map_mForall x)).trans (g.map_mForall _)⟩

theorem comp_def (g : MonadicMVHom B C) (f : MonadicMVHom A B) : ⇑(g.comp f) = g ∘ f := by rfl
@[simp, grind =] theorem comp_apply (g : MonadicMVHom B C) (f : MonadicMVHom A B) (x : A) :
    (g.comp f) x = g (f x) := by rfl
theorem comp_assoc (h : MonadicMVHom C D) (g : MonadicMVHom B C) (f : MonadicMVHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ by rfl
@[simp] theorem comp_id (f : MonadicMVHom A B) : f.comp (MonadicMVHom.id A) = f :=
  ext fun _ ↦ by rfl
@[simp] theorem id_comp (f : MonadicMVHom A B) : (MonadicMVHom.id B).comp f = f :=
  ext fun _ ↦ by rfl
theorem injective_iff_eq_zero (f : MonadicMVHom A B) :
    Function.Injective f ↔ ∀ x : A, f x = mvZero → x = mvZero := f.toMVHom.injective_iff_eq_zero

end MonadicMVHom

/-- Bundled isomorphism of monadic MV-algebras. -/
structure MonadicMVEquiv (A B : Type*) [MonadicMVAlgebra A] [MonadicMVAlgebra B] extends
    MVEquiv A B where
  /-- Preservation of `mExists`. -/
  map_mExists' (x : A) : toFun (mExists x) = mExists (toFun x)
  /-- Preservation of `mForall`. -/
  map_mForall' (x : A) : toFun (mForall x) = mForall (toFun x)

namespace MonadicMVEquiv
variable {A B C : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B] [MonadicMVAlgebra C]

instance instEquivLike : EquivLike (MonadicMVEquiv A B) A B where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact MVEquiv.ext (congrFun h)

@[ext] theorem ext {e₁ e₂ : MonadicMVEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying `MonadicMVHom` of a `MonadicMVEquiv`. -/
def toMonadicMVHom (e : MonadicMVEquiv A B) : MonadicMVHom A B :=
  ⟨e.toMVEquiv.toMVHom, e.map_mExists', e.map_mForall'⟩

theorem toMonadicMVHom_def (e : MonadicMVEquiv A B) : ⇑e.toMonadicMVHom = ⇑e := by rfl
@[simp, grind =] theorem toMonadicMVHom_apply (e : MonadicMVEquiv A B) (x : A) :
    e.toMonadicMVHom x = e x := by rfl
@[simp, grind =] theorem toMVEquiv_apply (e : MonadicMVEquiv A B) (x : A) :
    e.toMVEquiv x = e x := by rfl
@[simp, grind =] theorem map_mvZero (e : MonadicMVEquiv A B) : e mvZero = mvZero :=
  e.toMVEquiv.map_mvZero
@[simp, grind =] theorem map_mvOne (e : MonadicMVEquiv A B) : e mvOne = mvOne :=
  e.toMVEquiv.map_mvOne
@[simp, grind =] theorem map_mvNeg (e : MonadicMVEquiv A B) (x : A) : e (mvNeg x) = mvNeg (e x) :=
  e.toMVEquiv.map_mvNeg x
@[simp, grind =] theorem map_mvAdd (e : MonadicMVEquiv A B) (x y : A) :
    e (mvAdd x y) = mvAdd (e x) (e y) := e.toMVEquiv.map_mvAdd x y
@[simp, grind =] theorem map_mvMul (e : MonadicMVEquiv A B) (x y : A) :
    e (mvMul x y) = mvMul (e x) (e y) := e.toMVEquiv.map_mvMul x y
@[simp, grind =] theorem map_mvSub (e : MonadicMVEquiv A B) (x y : A) :
    e (mvSub x y) = mvSub (e x) (e y) := e.toMVEquiv.map_mvSub x y
@[simp, grind =] theorem map_mvImp (e : MonadicMVEquiv A B) (x y : A) :
    e (mvImp x y) = mvImp (e x) (e y) := e.toMonadicMVHom.map_mvImp x y
@[simp, grind =] theorem map_mvSup (e : MonadicMVEquiv A B) (x y : A) :
    e (mvSup x y) = mvSup (e x) (e y) := e.toMVEquiv.map_mvSup x y
@[simp, grind =] theorem map_mvInf (e : MonadicMVEquiv A B) (x y : A) :
    e (mvInf x y) = mvInf (e x) (e y) := e.toMVEquiv.map_mvInf x y
@[simp, grind =] theorem map_mExists (e : MonadicMVEquiv A B) (x : A) :
    e (mExists x) = mExists (e x) := e.map_mExists' x
@[simp, grind =] theorem map_mForall (e : MonadicMVEquiv A B) (x : A) :
    e (mForall x) = mForall (e x) := e.map_mForall' x
theorem map_mvLe_iff (e : MonadicMVEquiv A B) {x y : A} : mvLe (e x) (e y) ↔ mvLe x y :=
  e.toMVEquiv.map_mvLe_iff

variable (A) in
/-- Identity monadic MV-isomorphism on `A`. -/
@[refl] def refl : MonadicMVEquiv A A := ⟨MVEquiv.refl A, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem refl_def : ⇑(MonadicMVEquiv.refl A) = _root_.id := by rfl
@[simp, grind =] theorem refl_apply (x : A) : MonadicMVEquiv.refl A x = x := by rfl

/-- Inverse of a monadic MV-isomorphism. -/
@[symm] def symm (e : MonadicMVEquiv A B) : MonadicMVEquiv B A where
  toMVEquiv := e.toMVEquiv.symm
  map_mExists' y := e.toEquiv.injective <| (e.right_inv (mExists y)).trans
    ((congrArg mExists (e.right_inv y).symm).trans (e.map_mExists' _).symm)
  map_mForall' y := e.toEquiv.injective <| (e.right_inv (mForall y)).trans
    ((congrArg mForall (e.right_inv y).symm).trans (e.map_mForall' _).symm)

theorem symm_def (e : MonadicMVEquiv A B) : ⇑e.symm = e.invFun := by rfl
@[simp, grind =] theorem symm_apply_apply (e : MonadicMVEquiv A B) (x : A) : e.symm (e x) = x :=
  e.left_inv x
@[simp, grind =] theorem apply_symm_apply (e : MonadicMVEquiv A B) (y : B) : e (e.symm y) = y :=
  e.right_inv y
@[simp] theorem symm_symm (e : MonadicMVEquiv A B) : e.symm.symm = e := ext fun _ ↦ by rfl

/-- Composition of monadic MV-isomorphisms. -/
@[trans] def trans (e₁ : MonadicMVEquiv A B) (e₂ : MonadicMVEquiv B C) : MonadicMVEquiv A C :=
  ⟨e₁.toMVEquiv.trans e₂.toMVEquiv,
    fun x ↦ (congrArg e₂ (e₁.map_mExists' x)).trans (e₂.map_mExists' (e₁ x)),
    fun x ↦ (congrArg e₂ (e₁.map_mForall' x)).trans (e₂.map_mForall' (e₁ x))⟩

theorem trans_def (e₁ : MonadicMVEquiv A B) (e₂ : MonadicMVEquiv B C) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := by rfl
@[simp, grind =] theorem trans_apply (e₁ : MonadicMVEquiv A B) (e₂ : MonadicMVEquiv B C) (x : A) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- Construct a `MonadicMVEquiv` from a bijective `MonadicMVHom`. -/
noncomputable def ofBijective (f : MonadicMVHom A B) (hf : Function.Bijective f) :
    MonadicMVEquiv A B := ⟨MVEquiv.ofBijective f.toMVHom hf, f.map_mExists, f.map_mForall⟩
theorem ofBijective_def (f : MonadicMVHom A B) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = ⇑f := by rfl
@[simp, grind =] theorem ofBijective_apply (f : MonadicMVHom A B) (hf : Function.Bijective f)
    (x : A) : ofBijective f hf x = f x := by rfl

end MonadicMVEquiv

/-- Bundled monadic MV-subalgebra of `A`, closed under `mvZero`, `mvNeg`, `mvAdd`, `mExists`,
and `mForall`. -/
structure MonadicMVSubalgebra (A : Type*) [MonadicMVAlgebra A] extends MVSubalgebra A where
  /-- Closure under `mExists`. -/
  mExists_mem' : ∀ {x : A}, x ∈ carrier → mExists x ∈ carrier
  /-- Closure under `mForall`. -/
  mForall_mem' : ∀ {x : A}, x ∈ carrier → mForall x ∈ carrier

namespace MonadicMVSubalgebra
variable {A : Type*} [MonadicMVAlgebra A]

instance instSetLike : SetLike (MonadicMVSubalgebra A) A where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr; exact MVSubalgebra.ext (Set.ext_iff.mp h)

instance instPartialOrder : PartialOrder (MonadicMVSubalgebra A) :=
  PartialOrder.ofSetLike (MonadicMVSubalgebra A)

@[ext] theorem ext {S₁ S₂ : MonadicMVSubalgebra A} (h : ∀ x : A, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h
@[simp] theorem mvZero_mem (S : MonadicMVSubalgebra A) : mvZero ∈ S := S.toMVSubalgebra.mvZero_mem
@[simp] theorem mvOne_mem (S : MonadicMVSubalgebra A) : mvOne ∈ S := S.toMVSubalgebra.mvOne_mem
theorem mvNeg_mem (S : MonadicMVSubalgebra A) {x : A} (hx : x ∈ S) : mvNeg x ∈ S :=
  S.toMVSubalgebra.mvNeg_mem hx
theorem mvAdd_mem (S : MonadicMVSubalgebra A) {x y : A} (hx : x ∈ S) (hy : y ∈ S) : mvAdd x y ∈ S :=
  S.toMVSubalgebra.mvAdd_mem hx hy
theorem mExists_mem (S : MonadicMVSubalgebra A) {x : A} (hx : x ∈ S) : mExists x ∈ S :=
  S.mExists_mem' hx
theorem mForall_mem (S : MonadicMVSubalgebra A) {x : A} (hx : x ∈ S) : mForall x ∈ S :=
  S.mForall_mem' hx

instance instMonadicMVAlgebra (S : MonadicMVSubalgebra A) : MonadicMVAlgebra S where
  toMVAlgebra := S.toMVSubalgebra.instMVAlgebra
  mExists x := ⟨mExists x.1, S.mExists_mem x.2⟩
  mForall x := ⟨mForall x.1, S.mForall_mem x.2⟩
  mForall_imp_self x := Subtype.ext (mForall_imp_self x.1)
  mForall_imp_mForall x y := Subtype.ext (mForall_imp_mForall x.1 y.1)
  mForall_mForall_imp x y := Subtype.ext (mForall_mForall_imp x.1 y.1)
  mForall_mExists_sup x y := Subtype.ext (mForall_mExists_sup x.1 y.1)
  mExists_mvMul_self x := Subtype.ext (mExists_mvMul_self x.1)

@[simp] theorem coe_mvZero (S : MonadicMVSubalgebra A) : ((mvZero : S) : A) = mvZero := by rfl
@[simp] theorem coe_mvOne (S : MonadicMVSubalgebra A) : ((mvOne : S) : A) = mvOne := by rfl
@[simp, grind =] theorem coe_mvNeg (S : MonadicMVSubalgebra A) (x : S) :
    ((mvNeg x : S) : A) = mvNeg (x : A) := by rfl
@[simp, grind =] theorem coe_mvAdd (S : MonadicMVSubalgebra A) (x y : S) :
    ((mvAdd x y : S) : A) = mvAdd (x : A) (y : A) := by rfl
@[simp, grind =] theorem coe_mvMul (S : MonadicMVSubalgebra A) (x y : S) :
    ((mvMul x y : S) : A) = mvMul (x : A) (y : A) := by rfl
@[simp, grind =] theorem coe_mvImp (S : MonadicMVSubalgebra A) (x y : S) :
    ((mvImp x y : S) : A) = mvImp (x : A) (y : A) := by rfl
@[simp, grind =] theorem coe_mvSup (S : MonadicMVSubalgebra A) (x y : S) :
    ((mvSup x y : S) : A) = mvSup (x : A) (y : A) := by rfl
@[simp, grind =] theorem coe_mvInf (S : MonadicMVSubalgebra A) (x y : S) :
    ((mvInf x y : S) : A) = mvInf (x : A) (y : A) := by rfl
@[simp, grind =] theorem coe_mExists (S : MonadicMVSubalgebra A) (x : S) :
    ((mExists x : S) : A) = mExists (x : A) := by rfl
@[simp, grind =] theorem coe_mForall (S : MonadicMVSubalgebra A) (x : S) :
    ((mForall x : S) : A) = mForall (x : A) := by rfl
@[simp, grind =] theorem mvLe_iff (S : MonadicMVSubalgebra A) {x y : S} :
    mvLe x y ↔ mvLe (x : A) (y : A) := Subtype.ext_iff

/-- Canonical injective inclusion `S → A` of a `MonadicMVSubalgebra`. -/
def subtype (S : MonadicMVSubalgebra A) : MonadicMVHom S A :=
  ⟨S.toMVSubalgebra.subtype, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem subtype_def (S : MonadicMVSubalgebra A) : ⇑S.subtype = Subtype.val := by rfl
@[simp, grind =] theorem subtype_apply (S : MonadicMVSubalgebra A) (x : S) :
    S.subtype x = (x : A) := by rfl
theorem subtype_injective (S : MonadicMVSubalgebra A) : Function.Injective S.subtype :=
  Subtype.val_injective

end MonadicMVSubalgebra

namespace MonadicMVHom
variable {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]

/-- Image monadic MV-subalgebra `Set.range f` of `f : MonadicMVHom A B`. -/
def range (f : MonadicMVHom A B) : MonadicMVSubalgebra B where
  toMVSubalgebra := f.toMVHom.range
  mExists_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨mExists x, f.map_mExists x⟩
  mForall_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨mForall x, f.map_mForall x⟩

@[simp, grind =] theorem mem_range {f : MonadicMVHom A B} {y : B} :
    y ∈ f.range ↔ ∃ x : A, f x = y := Iff.rfl

end MonadicMVHom

section Constructions

/-- Trivial one-element `MVAlgebra` structure on `PUnit`. -/
scoped instance instMVAlgebraPUnit : MVAlgebra PUnit where
  mvAdd _ _ := PUnit.unit; mvNeg _ := PUnit.unit; mvZero := PUnit.unit
  mvAdd_assoc _ _ _ := rfl; mvAdd_comm _ _ := rfl; mvAdd_zero _ := rfl
  mvNeg_neg _ := rfl; mvAdd_neg_zero _ := rfl; lukasiewicz _ _ := rfl

instance instMonadicMVAlgebraPUnit : MonadicMVAlgebra PUnit where
  mExists _ := PUnit.unit; mForall _ := PUnit.unit
  mForall_imp_self _ := rfl; mForall_imp_mForall _ _ := rfl; mForall_mForall_imp _ _ := rfl
  mForall_mExists_sup _ _ := rfl; mExists_mvMul_self _ := rfl

instance instMonadicMVAlgebraProd {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B] :
    MonadicMVAlgebra (A × B) where
  mExists p := (mExists p.1, mExists p.2); mForall p := (mForall p.1, mForall p.2)
  mForall_imp_self p := Prod.ext (mForall_imp_self p.1) (mForall_imp_self p.2)
  mForall_imp_mForall p q := Prod.ext (mForall_imp_mForall p.1 q.1) (mForall_imp_mForall p.2 q.2)
  mForall_mForall_imp p q := Prod.ext (mForall_mForall_imp p.1 q.1) (mForall_mForall_imp p.2 q.2)
  mForall_mExists_sup p q := Prod.ext (mForall_mExists_sup p.1 q.1) (mForall_mExists_sup p.2 q.2)
  mExists_mvMul_self p := Prod.ext (mExists_mvMul_self p.1) (mExists_mvMul_self p.2)

@[simp, grind =] theorem fst_mExists {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    (p : A × B) : (mExists p).1 = mExists p.1 := by rfl
@[simp, grind =] theorem snd_mExists {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    (p : A × B) : (mExists p).2 = mExists p.2 := by rfl
@[simp, grind =] theorem fst_mForall {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    (p : A × B) : (mForall p).1 = mForall p.1 := by rfl
@[simp, grind =] theorem snd_mForall {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    (p : A × B) : (mForall p).2 = mForall p.2 := by rfl

instance instMonadicMVAlgebraPi {ι : Type*} {F : ι → Type*} [∀ i, MonadicMVAlgebra (F i)] :
    MonadicMVAlgebra (∀ i : ι, F i) where
  mExists f i := mExists (f i); mForall f i := mForall (f i)
  mForall_imp_self f := funext fun i ↦ mForall_imp_self (f i)
  mForall_imp_mForall f g := funext fun i ↦ mForall_imp_mForall (f i) (g i)
  mForall_mForall_imp f g := funext fun i ↦ mForall_mForall_imp (f i) (g i)
  mForall_mExists_sup f g := funext fun i ↦ mForall_mExists_sup (f i) (g i)
  mExists_mvMul_self f := funext fun i ↦ mExists_mvMul_self (f i)

@[simp, grind =] theorem mExists_pi_apply {ι : Type*} {F : ι → Type*}
    [∀ i, MonadicMVAlgebra (F i)] (f : ∀ i : ι, F i) (i : ι) : (mExists f) i = mExists (f i) := by
  rfl
@[simp, grind =] theorem mForall_pi_apply {ι : Type*} {F : ι → Type*}
    [∀ i, MonadicMVAlgebra (F i)] (f : ∀ i : ι, F i) (i : ι) : (mForall f) i = mForall (f i) := by
  rfl

/-- Coordinate projection `MonadicMVHom` at index `j`. -/
def MonadicMVHom.eval {ι : Type*} {F : ι → Type*} [∀ i, MonadicMVAlgebra (F i)] (j : ι) :
    MonadicMVHom (∀ i : ι, F i) (F j) :=
  ⟨⟨fun f ↦ f j, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem MonadicMVHom.eval_apply {ι : Type*} {F : ι → Type*}
    [∀ i, MonadicMVAlgebra (F i)] (j : ι) (f : ∀ i : ι, F i) : MonadicMVHom.eval j f = f j := by
  rfl

/-- Universal product `MonadicMVHom` into an indexed product of monadic MV-algebras. -/
def MonadicMVHom.pi {C ι : Type*} {F : ι → Type*} [MonadicMVAlgebra C]
    [∀ i, MonadicMVAlgebra (F i)] (f : ∀ i : ι, MonadicMVHom C (F i)) :
    MonadicMVHom C (∀ i : ι, F i) :=
  ⟨⟨fun x i ↦ f i x, funext fun i ↦ (f i).map_mvZero, fun x ↦ funext fun i ↦ (f i).map_mvNeg x,
    fun x y ↦ funext fun i ↦ (f i).map_mvAdd x y⟩, fun x ↦ funext fun i ↦ (f i).map_mExists x,
    fun x ↦ funext fun i ↦ (f i).map_mForall x⟩
@[simp, grind =] theorem MonadicMVHom.pi_apply {C ι : Type*} {F : ι → Type*} [MonadicMVAlgebra C]
    [∀ i, MonadicMVAlgebra (F i)] (f : ∀ i : ι, MonadicMVHom C (F i)) (x : C) (i : ι) :
    MonadicMVHom.pi f x i = f i x := by rfl

instance instMonadicMVAlgebraULift.{u, v} {A : Type v} [MonadicMVAlgebra A] :
    MonadicMVAlgebra (ULift.{u} A) where
  mExists x := ULift.up (mExists x.down); mForall x := ULift.up (mForall x.down)
  mForall_imp_self x := congrArg ULift.up (mForall_imp_self x.down)
  mForall_imp_mForall x y := congrArg ULift.up (mForall_imp_mForall x.down y.down)
  mForall_mForall_imp x y := congrArg ULift.up (mForall_mForall_imp x.down y.down)
  mForall_mExists_sup x y := congrArg ULift.up (mForall_mExists_sup x.down y.down)
  mExists_mvMul_self x := congrArg ULift.up (mExists_mvMul_self x.down)

/-- Canonical `MonadicMVEquiv` between `A` and `ULift.{u} A`. -/
def monadicMVEquivULift.{u, v} (A : Type v) [MonadicMVAlgebra A] :
    MonadicMVEquiv A (ULift.{u} A) :=
  ⟨⟨Equiv.ulift.symm, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem monadicMVEquivULift_apply.{u, v} {A : Type v} [MonadicMVAlgebra A]
    (x : A) : monadicMVEquivULift.{u, v} A x = ULift.up x := by rfl
@[simp, grind =] theorem monadicMVEquivULift_symm_apply.{u, v} {A : Type v} [MonadicMVAlgebra A]
    (x : ULift.{u} A) : (monadicMVEquivULift.{u, v} A).symm x = x.down := by rfl

end Constructions

/-! ### Section 4: Congruences, Monadic Ideals, and Congruence Lattice Isomorphism -/

/-- Complete lattice structure on `MVCongruence B` ordered by inclusion of relation pairs. -/
scoped instance instCompleteLatticeMVCongruence {B : Type*} [MVAlgebra B] :
    CompleteLattice (MVCongruence B) where
  sup c₁ c₂ := ⟨⟨fun x y ↦ ∀ d : MVCongruence B, c₁ ≤ d → c₂ ≤ d → (x, y) ∈ d,
    ⟨fun x d _ _ ↦ d.iseqv.refl x, fun h d h₁ h₂ ↦ d.iseqv.symm (h d h₁ h₂),
     fun ha hb d h₁ h₂ ↦ d.iseqv.trans (ha d h₁ h₂) (hb d h₁ h₂)⟩⟩,
    fun ha hb d h₁ h₂ ↦ d.mvAdd' (ha d h₁ h₂) (hb d h₁ h₂), fun ha d h₁ h₂ ↦ d.mvNeg' (ha d h₁ h₂)⟩
  le_sup_left _ _ _ hp _ h₁ _ := h₁ hp; le_sup_right _ _ _ hp _ _ h₂ := h₂ hp
  sup_le _ _ d h₁ h₂ _ hp := hp d h₁ h₂
  inf c₁ c₂ := ⟨⟨fun x y ↦ (x, y) ∈ c₁ ∧ (x, y) ∈ c₂,
    ⟨fun x ↦ ⟨c₁.iseqv.refl x, c₂.iseqv.refl x⟩, fun h ↦ ⟨c₁.iseqv.symm h.1, c₂.iseqv.symm h.2⟩,
     fun ha hb ↦ ⟨c₁.iseqv.trans ha.1 hb.1, c₂.iseqv.trans ha.2 hb.2⟩⟩⟩,
    fun ha hb ↦ ⟨c₁.mvAdd' ha.1 hb.1, c₂.mvAdd' ha.2 hb.2⟩,
    fun ha ↦ ⟨c₁.mvNeg' ha.1, c₂.mvNeg' ha.2⟩⟩
  inf_le_left _ _ _ h := h.1; inf_le_right _ _ _ h := h.2; le_inf _ _ _ h₁ h₂ _ hp := ⟨h₁ hp, h₂ hp⟩
  sSup s := ⟨⟨fun x y ↦ ∀ d : MVCongruence B, (∀ c ∈ s, c ≤ d) → (x, y) ∈ d,
    ⟨fun x d _ ↦ d.iseqv.refl x, fun h d hd ↦ d.iseqv.symm (h d hd),
     fun ha hb d hd ↦ d.iseqv.trans (ha d hd) (hb d hd)⟩⟩,
    fun ha hb d hd ↦ d.mvAdd' (ha d hd) (hb d hd), fun ha d hd ↦ d.mvNeg' (ha d hd)⟩
  isLUB_sSup _ := ⟨fun c hc _ hp _ hd ↦ hd c hc hp, fun d hd _ hp ↦ hp d hd⟩
  sInf s := ⟨⟨fun x y ↦ ∀ c ∈ s, (x, y) ∈ c,
    ⟨fun x c _ ↦ c.iseqv.refl x, fun h c hc ↦ c.iseqv.symm (h c hc),
     fun ha hb c hc ↦ c.iseqv.trans (ha c hc) (hb c hc)⟩⟩,
    fun ha hb c hc ↦ c.mvAdd' (ha c hc) (hb c hc), fun ha c hc ↦ c.mvNeg' (ha c hc)⟩
  isGLB_sInf _ := ⟨fun c hc _ hp ↦ hp c hc, fun _ hd _ hp c hc ↦ hd hc hp⟩
  top := ⟨⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩,
    fun _ _ ↦ trivial, fun _ ↦ trivial⟩
  le_top _ _ _ := trivial
  bot := ⟨⟨Eq, eq_equivalence⟩, fun h₁ h₂ ↦ congrArg₂ mvAdd h₁ h₂, congrArg mvNeg⟩
  bot_le c p hp := by rcases p with ⟨x, y⟩; change x = y at hp; subst hp; exact c.iseqv.refl x

/-- Bundled congruence on a monadic MV-algebra `A`, extending `MVCongruence A` with compatibility
under `mExists` and `mForall`. -/
structure MonadicCongruence (A : Type*) [MonadicMVAlgebra A] extends MVCongruence A where
  /-- Compatibility with `mExists`. -/
  mExists' : ∀ {x y : A}, r x y → r (mExists x) (mExists y)
  /-- Compatibility with `mForall`. -/
  mForall' : ∀ {x y : A}, r x y → r (mForall x) (mForall y)

namespace MonadicCongruence
variable {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]

instance instSetLike : SetLike (MonadicCongruence A) (A × A) where
  coe c := {p : A × A | c.r p.1 p.2}
  coe_injective c₁ c₂ h := by
    cases c₁; cases c₂; congr; exact MVCongruence.ext fun x y ↦ Set.ext_iff.mp h (x, y)

instance instPartialOrder : PartialOrder (MonadicCongruence A) :=
  PartialOrder.ofSetLike (MonadicCongruence A)

theorem mem_iff {c : MonadicCongruence A} {x y : A} : (x, y) ∈ c ↔ c.r x y := Iff.rfl
@[ext] theorem ext {c₁ c₂ : MonadicCongruence A} (h : ∀ x y : A, (x, y) ∈ c₁ ↔ (x, y) ∈ c₂) :
    c₁ = c₂ := SetLike.ext fun ⟨x, y⟩ ↦ h x y

instance instCompleteLattice : CompleteLattice (MonadicCongruence A) where
  sup c₁ c₂ := ⟨⟨⟨fun x y ↦ ∀ d : MonadicCongruence A, c₁ ≤ d → c₂ ≤ d → (x, y) ∈ d,
    ⟨fun x d _ _ ↦ d.iseqv.refl x, fun h d h₁ h₂ ↦ d.iseqv.symm (h d h₁ h₂),
     fun ha hb d h₁ h₂ ↦ d.iseqv.trans (ha d h₁ h₂) (hb d h₁ h₂)⟩⟩,
    fun ha hb d h₁ h₂ ↦ d.mvAdd' (ha d h₁ h₂) (hb d h₁ h₂),
    fun ha d h₁ h₂ ↦ d.mvNeg' (ha d h₁ h₂)⟩,
    fun ha d h₁ h₂ ↦ d.mExists' (ha d h₁ h₂), fun ha d h₁ h₂ ↦ d.mForall' (ha d h₁ h₂)⟩
  le_sup_left _ _ _ hp _ h₁ _ := h₁ hp; le_sup_right _ _ _ hp _ _ h₂ := h₂ hp
  sup_le _ _ d h₁ h₂ _ hp := hp d h₁ h₂
  inf c₁ c₂ := ⟨⟨⟨fun x y ↦ (x, y) ∈ c₁ ∧ (x, y) ∈ c₂,
    ⟨fun x ↦ ⟨c₁.iseqv.refl x, c₂.iseqv.refl x⟩, fun h ↦ ⟨c₁.iseqv.symm h.1, c₂.iseqv.symm h.2⟩,
     fun ha hb ↦ ⟨c₁.iseqv.trans ha.1 hb.1, c₂.iseqv.trans ha.2 hb.2⟩⟩⟩,
    fun ha hb ↦ ⟨c₁.mvAdd' ha.1 hb.1, c₂.mvAdd' ha.2 hb.2⟩,
    fun ha ↦ ⟨c₁.mvNeg' ha.1, c₂.mvNeg' ha.2⟩⟩,
    fun ha ↦ ⟨c₁.mExists' ha.1, c₂.mExists' ha.2⟩, fun ha ↦ ⟨c₁.mForall' ha.1, c₂.mForall' ha.2⟩⟩
  inf_le_left _ _ _ h := h.1; inf_le_right _ _ _ h := h.2; le_inf _ _ _ h₁ h₂ _ hp := ⟨h₁ hp, h₂ hp⟩
  sSup s := ⟨⟨⟨fun x y ↦ ∀ d : MonadicCongruence A, (∀ c ∈ s, c ≤ d) → (x, y) ∈ d,
    ⟨fun x d _ ↦ d.iseqv.refl x, fun h d hd ↦ d.iseqv.symm (h d hd),
     fun ha hb d hd ↦ d.iseqv.trans (ha d hd) (hb d hd)⟩⟩,
    fun ha hb d hd ↦ d.mvAdd' (ha d hd) (hb d hd), fun ha d hd ↦ d.mvNeg' (ha d hd)⟩,
    fun ha d hd ↦ d.mExists' (ha d hd), fun ha d hd ↦ d.mForall' (ha d hd)⟩
  isLUB_sSup _ := ⟨fun c hc _ hp _ hd ↦ hd c hc hp, fun d hd _ hp ↦ hp d hd⟩
  sInf s := ⟨⟨⟨fun x y ↦ ∀ c ∈ s, (x, y) ∈ c,
    ⟨fun x c _ ↦ c.iseqv.refl x, fun h c hc ↦ c.iseqv.symm (h c hc),
     fun ha hb c hc ↦ c.iseqv.trans (ha c hc) (hb c hc)⟩⟩,
    fun ha hb c hc ↦ c.mvAdd' (ha c hc) (hb c hc), fun ha c hc ↦ c.mvNeg' (ha c hc)⟩,
    fun ha c hc ↦ c.mExists' (ha c hc), fun ha c hc ↦ c.mForall' (ha c hc)⟩
  isGLB_sInf _ := ⟨fun c hc _ hp ↦ hp c hc, fun _ hd _ hp c hc ↦ hd hc hp⟩
  top := ⟨⟨⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩,
    fun _ _ ↦ trivial, fun _ ↦ trivial⟩, fun _ ↦ trivial, fun _ ↦ trivial⟩
  le_top _ _ _ := trivial
  bot := ⟨⟨⟨Eq, eq_equivalence⟩, fun h₁ h₂ ↦ congrArg₂ mvAdd h₁ h₂, congrArg mvNeg⟩,
    congrArg mExists, congrArg mForall⟩
  bot_le c p hp := by rcases p with ⟨x, y⟩; change x = y at hp; subst hp; exact c.iseqv.refl x

@[simp, grind =] theorem mem_sInf {s : Set (MonadicCongruence A)} {x y : A} :
    (x, y) ∈ sInf s ↔ ∀ c ∈ s, (x, y) ∈ c := Iff.rfl
@[simp, grind =] theorem mem_inf {c₁ c₂ : MonadicCongruence A} {x y : A} :
    (x, y) ∈ c₁ ⊓ c₂ ↔ (x, y) ∈ c₁ ∧ (x, y) ∈ c₂ := Iff.rfl
@[simp, grind =] theorem mem_bot {x y : A} : (x, y) ∈ (⊥ : MonadicCongruence A) ↔ x = y := Iff.rfl
@[simp] theorem mem_top (x y : A) : (x, y) ∈ (⊤ : MonadicCongruence A) := trivial

/-- Quotient carrier `A / c` modulo a monadic congruence `c`. -/
abbrev Quotient (c : MonadicCongruence A) : Type _ := _root_.Quotient c.toSetoid
/-- Canonical projection `A → A / c`. -/
@[expose] def quotientMk (c : MonadicCongruence A) (x : A) : c.Quotient :=
  _root_.Quotient.mk c.toSetoid x
theorem quotientMk_def (c : MonadicCongruence A) (x : A) :
    c.quotientMk x = _root_.Quotient.mk c.toSetoid x := rfl
theorem quotientMk_surjective (c : MonadicCongruence A) : Function.Surjective c.quotientMk :=
  _root_.Quotient.mk_surjective
theorem quotient_induction_on {c : MonadicCongruence A}
    {motive : c.Quotient → Prop} (q : c.Quotient) (h : ∀ x : A, motive (c.quotientMk x)) :
    motive q := _root_.Quotient.inductionOn q h
@[simp, grind =] theorem quotientMk_eq_iff (c : MonadicCongruence A) {x y : A} :
    c.quotientMk x = c.quotientMk y ↔ (x, y) ∈ c := @_root_.Quotient.eq A c.toSetoid x y

instance instMonadicMVAlgebraQuotient (c : MonadicCongruence A) : MonadicMVAlgebra c.Quotient where
  mvAdd := _root_.Quotient.map₂ (sa := c.toSetoid) (sb := c.toSetoid) (sc := c.toSetoid) mvAdd
    fun _ _ h₁ _ _ h₂ ↦ c.mvAdd' h₁ h₂
  mvNeg := _root_.Quotient.map (sa := c.toSetoid) (sb := c.toSetoid) mvNeg fun _ _ h ↦ c.mvNeg' h
  mvZero := c.quotientMk mvZero
  mvAdd_assoc q₁ q₂ q₃ := _root_.Quotient.inductionOn q₁ fun x ↦
    _root_.Quotient.inductionOn q₂ fun y ↦
      _root_.Quotient.inductionOn q₃ fun z ↦ congrArg c.quotientMk (mvAdd_assoc x y z)
  mvAdd_comm q₁ q₂ := _root_.Quotient.inductionOn q₁ fun x ↦
    _root_.Quotient.inductionOn q₂ fun y ↦ congrArg c.quotientMk (mvAdd_comm x y)
  mvAdd_zero q := _root_.Quotient.inductionOn q fun x ↦ congrArg c.quotientMk (mvAdd_zero x)
  mvNeg_neg q := _root_.Quotient.inductionOn q fun x ↦ congrArg c.quotientMk (mvNeg_neg x)
  mvAdd_neg_zero q := _root_.Quotient.inductionOn q fun x ↦ congrArg c.quotientMk (mvAdd_neg_zero x)
  lukasiewicz q₁ q₂ := _root_.Quotient.inductionOn q₁ fun x ↦
    _root_.Quotient.inductionOn q₂ fun y ↦ congrArg c.quotientMk (lukasiewicz x y)
  mExists := _root_.Quotient.map (sa := c.toSetoid) (sb := c.toSetoid) mExists
    fun _ _ h ↦ c.mExists' h
  mForall := _root_.Quotient.map (sa := c.toSetoid) (sb := c.toSetoid) mForall
    fun _ _ h ↦ c.mForall' h
  mForall_imp_self q := _root_.Quotient.inductionOn q fun x ↦
    congrArg c.quotientMk (mForall_imp_self x)
  mForall_imp_mForall q₁ q₂ := _root_.Quotient.inductionOn q₁ fun x ↦
    _root_.Quotient.inductionOn q₂ fun y ↦ congrArg c.quotientMk (mForall_imp_mForall x y)
  mForall_mForall_imp q₁ q₂ := _root_.Quotient.inductionOn q₁ fun x ↦
    _root_.Quotient.inductionOn q₂ fun y ↦ congrArg c.quotientMk (mForall_mForall_imp x y)
  mForall_mExists_sup q₁ q₂ := _root_.Quotient.inductionOn q₁ fun x ↦
    _root_.Quotient.inductionOn q₂ fun y ↦ congrArg c.quotientMk (mForall_mExists_sup x y)
  mExists_mvMul_self q := _root_.Quotient.inductionOn q fun x ↦
    congrArg c.quotientMk (mExists_mvMul_self x)

/-- Canonical surjective quotient homomorphism `A → c.Quotient`. -/
def quotientMkHom (c : MonadicCongruence A) : MonadicMVHom A c.Quotient :=
  ⟨⟨c.quotientMk, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem quotientMkHom_def (c : MonadicCongruence A) : ⇑c.quotientMkHom = c.quotientMk := by rfl
@[simp, grind =] theorem quotientMkHom_apply (c : MonadicCongruence A) (x : A) :
    c.quotientMkHom x = c.quotientMk x := by rfl
theorem quotientMkHom_surjective (c : MonadicCongruence A) :
    Function.Surjective c.quotientMkHom := c.quotientMk_surjective

/-- Kernel congruence `{(x, y) | f x = f y}` of a monadic MV-homomorphism `f`. -/
def ker (f : MonadicMVHom A B) : MonadicCongruence A where
  r x y := f x = f y
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  mvAdd' h₁ h₂ := by rw [f.map_mvAdd, f.map_mvAdd, h₁, h₂]
  mvNeg' h := by rw [f.map_mvNeg, f.map_mvNeg, h]
  mExists' h := by rw [f.map_mExists, f.map_mExists, h]
  mForall' h := by rw [f.map_mForall, f.map_mForall, h]

@[simp, grind =] theorem mem_ker {f : MonadicMVHom A B} {x y : A} :
    (x, y) ∈ ker f ↔ f x = f y := Iff.rfl
@[simp] theorem ker_quotientMkHom (c : MonadicCongruence A) : ker c.quotientMkHom = c :=
  ext fun x y ↦ by rw [mem_ker, quotientMkHom_apply, quotientMkHom_apply, quotientMk_eq_iff]

/-- Universal quotient factorization descending `f : MonadicMVHom A B` when `c ≤ ker f`. -/
def quotientLift (c : MonadicCongruence A) (f : MonadicMVHom A B) (hf : c ≤ ker f) :
    MonadicMVHom c.Quotient B where
  toFun := @_root_.Quotient.lift A B c.toSetoid f fun x y hxy ↦ hf (x := (x, y)) hxy
  map_mvZero' := f.map_mvZero
  map_mvNeg' q := _root_.Quotient.inductionOn q fun x ↦ f.map_mvNeg x
  map_mvAdd' q₁ q₂ := _root_.Quotient.inductionOn q₁ fun x ↦
    _root_.Quotient.inductionOn q₂ fun y ↦ f.map_mvAdd x y
  map_mExists' q := _root_.Quotient.inductionOn q fun x ↦ f.map_mExists x
  map_mForall' q := _root_.Quotient.inductionOn q fun x ↦ f.map_mForall x

@[simp, grind =] theorem quotientLift_mk (c : MonadicCongruence A) (f : MonadicMVHom A B)
    (hf : c ≤ ker f) (x : A) : c.quotientLift f hf (c.quotientMk x) = f x := by rfl

end MonadicCongruence

/-- Monadic MV-ideal of `A`: an `MVAlgebra.Ideal A` closed under `mExists`. -/
structure MonadicIdeal (A : Type*) [MonadicMVAlgebra A] extends MVAlgebra.Ideal A where
  /-- Closure under `mExists`. -/
  mExists_mem' : ∀ {x : A}, x ∈ carrier → mExists x ∈ carrier

namespace MonadicIdeal
variable {A : Type*} [MonadicMVAlgebra A]

instance instSetLike : SetLike (MonadicIdeal A) A where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by cases I₁; cases I₂; congr; exact Ideal.ext (Set.ext_iff.mp h)

instance instPartialOrder : PartialOrder (MonadicIdeal A) := PartialOrder.ofSetLike (MonadicIdeal A)

@[ext] theorem ext {I₁ I₂ : MonadicIdeal A} (h : ∀ x : A, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h
@[simp, grind =] theorem mem_toIdeal {I : MonadicIdeal A} {x : A} : x ∈ I.toIdeal ↔ x ∈ I := Iff.rfl
@[simp] theorem mvZero_mem (I : MonadicIdeal A) : mvZero ∈ I := I.toIdeal.mvZero_mem
theorem mvAdd_mem (I : MonadicIdeal A) {x y : A} (hx : x ∈ I) (hy : y ∈ I) : mvAdd x y ∈ I :=
  I.toIdeal.mvAdd_mem hx hy
theorem mem_of_mvLe (I : MonadicIdeal A) {x y : A} (hxy : mvLe x y) (hy : y ∈ I) : x ∈ I :=
  I.toIdeal.mem_of_mvLe hxy hy
theorem mExists_mem (I : MonadicIdeal A) {x : A} (hx : x ∈ I) : mExists x ∈ I := I.mExists_mem' hx

private theorem mvSub_mExists_le (x y : A) :
    mvLe (mvSub (mExists x) (mExists y)) (mExists (mvSub x y)) := by
  rw [mvSub_le_iff]
  exact mvLe_trans (mExists_mono (mvSup_eq_mvAdd_mvSub y x ▸ mvLe_mvSup_right y x))
    (mExists_mvAdd_le y (mvSub x y))

/-- Monadic congruence associated to a `MonadicIdeal`. -/
def toMonadicCongruence (I : MonadicIdeal A) : MonadicCongruence A where
  toMVCongruence :=
    ⟨I.toIdeal.setoid, fun hx hy ↦ I.mem_of_mvLe (mvDist_mvAdd_le _ _ _ _) (I.mvAdd_mem hx hy),
     fun h ↦ by simpa only [Ideal.setoid_rel_iff, mvDist_mvNeg] using h⟩
  mExists' hxy := by
    rw [Ideal.setoid_rel_iff, Ideal.mvDist_mem_iff] at hxy ⊢
    exact ⟨I.mem_of_mvLe (mvSub_mExists_le _ _) (I.mExists_mem hxy.1),
      I.mem_of_mvLe (mvSub_mExists_le _ _) (I.mExists_mem hxy.2)⟩
  mForall' {x y} hxy := by
    rw [Ideal.setoid_rel_iff] at hxy ⊢
    rw [mForall_eq_mvNeg_mExists_mvNeg x, mForall_eq_mvNeg_mExists_mvNeg y, mvDist_mvNeg,
      Ideal.mvDist_mem_iff]
    have hneg : mvDist (mvNeg x) (mvNeg y) ∈ I.toIdeal := by rwa [mvDist_mvNeg]
    rw [Ideal.mvDist_mem_iff] at hneg
    exact ⟨I.mem_of_mvLe (mvSub_mExists_le _ _) (I.mExists_mem hneg.1),
      I.mem_of_mvLe (mvSub_mExists_le _ _) (I.mExists_mem hneg.2)⟩

@[simp, grind =] theorem mem_toMonadicCongruence {I : MonadicIdeal A} {x y : A} :
    (x, y) ∈ I.toMonadicCongruence ↔ mvDist x y ∈ I := by
  change I.toIdeal.setoid.r x y ↔ mvDist x y ∈ I; rw [Ideal.setoid_rel_iff, mem_toIdeal]

end MonadicIdeal

namespace MonadicCongruence
variable {A : Type*} [MonadicMVAlgebra A]

/-- Zero-class `MonadicIdeal` `{x | (x, mvZero) ∈ c}` of a `MonadicCongruence`. -/
def toMonadicIdeal (c : MonadicCongruence A) : MonadicIdeal A where
  toIdeal := c.toMVCongruence.toIdeal
  mExists_mem' hx := by
    change c.r (mExists _) mvZero; simpa only [mExists_mvZero] using c.mExists' hx

@[simp, grind =] theorem mem_toMonadicIdeal {c : MonadicCongruence A} {x : A} :
    x ∈ c.toMonadicIdeal ↔ (x, mvZero) ∈ c := by rfl

variable (A) in
/-- Order isomorphism between `MonadicCongruence A` and `MonadicIdeal A`. -/
def orderIsoMonadicIdeal : MonadicCongruence A ≃o MonadicIdeal A where
  toFun := toMonadicIdeal
  invFun := MonadicIdeal.toMonadicCongruence
  left_inv c := ext fun x y ↦ by
    rw [MonadicIdeal.mem_toMonadicCongruence]
    exact (c.toMVCongruence.mem_iff_mvDist_mem_toIdeal x y).symm
  right_inv I := MonadicIdeal.ext fun x ↦ by
    rw [mem_toMonadicIdeal, MonadicIdeal.mem_toMonadicCongruence, mvDist_zero_right]
  map_rel_iff' {c₁ c₂} := ⟨fun h ⟨x, y⟩ hp ↦ by
      change (x, y) ∈ c₂.toMVCongruence
      rw [c₂.toMVCongruence.mem_iff_mvDist_mem_toIdeal]
      exact h ((c₁.toMVCongruence.mem_iff_mvDist_mem_toIdeal x y).mp hp),
    fun h x hx ↦ h (x := (x, mvZero)) hx⟩

@[simp, grind =] theorem orderIsoMonadicIdeal_apply (c : MonadicCongruence A) :
    orderIsoMonadicIdeal A c = c.toMonadicIdeal := by rfl
@[simp, grind =] theorem orderIsoMonadicIdeal_symm_apply (I : MonadicIdeal A) :
    (orderIsoMonadicIdeal A).symm I = I.toMonadicCongruence := by rfl

end MonadicCongruence

section CongruenceIsomorphismAndFSI
variable {A : Type*} [MonadicMVAlgebra A]

private theorem mvLe_existsSubalgebra_iff {u v : existsSubalgebra A} :
    mvLe u v ↔ mvLe (u : A) (v : A) := Subtype.ext_iff

variable (A) in
/-- Order isomorphism between `MonadicIdeal A` and `MVAlgebra.Ideal (existsSubalgebra A)`. -/
def monadicIdealOrderIsoIdeal : MonadicIdeal A ≃o Ideal (existsSubalgebra A) where
  toFun I := I.toIdeal.comap (existsSubalgebra A).subtype
  invFun J :=
    { carrier := {x : A | mExistsElem x ∈ J}
      mvZero_mem' := by
        change mExistsElem (mvZero : A) ∈ J
        rw [show mExistsElem (mvZero : A) = mvZero from Subtype.ext (by simp)]; exact J.mvZero_mem
      mvAdd_mem' hx hy := J.mem_of_mvLe
        (mvLe_existsSubalgebra_iff.mpr (by simpa using mExists_mvAdd_le _ _)) (J.mvAdd_mem hx hy)
      mem_of_mvLe' hyx hx := J.mem_of_mvLe
        (mvLe_existsSubalgebra_iff.mpr (by simpa using mExists_mono hyx)) hx
      mExists_mem' {x} hx := by
        change mExistsElem (mExists x) ∈ J
        rwa [show mExistsElem (mExists x) = mExistsElem x from Subtype.ext (by simp)] }
  left_inv I := MonadicIdeal.ext fun x ↦
    ⟨fun hx ↦ I.mem_of_mvLe (mvLe_mExists x) hx, fun hx ↦ I.mExists_mem hx⟩
  right_inv J := Ideal.ext fun c ↦ by
    change mExistsElem (c : A) ∈ J ↔ c ∈ J
    rw [show mExistsElem (c : A) = c from
      Subtype.ext ((coe_mExistsElem (c : A)).trans (mExists_eq_self_of_mem_range c.2))]
  map_rel_iff' {I₁ I₂} := ⟨fun h x hx ↦ I₂.mem_of_mvLe (mvLe_mExists x)
    (h (x := mExistsElem x) (I₁.mExists_mem hx)), fun h _ hc ↦ h hc⟩

@[simp, grind =] theorem mem_monadicIdealOrderIsoIdeal (I : MonadicIdeal A)
    (c : existsSubalgebra A) : c ∈ monadicIdealOrderIsoIdeal A I ↔ (c : A) ∈ I := by rfl
@[simp, grind =] theorem mem_monadicIdealOrderIsoIdeal_symm (J : Ideal (existsSubalgebra A))
    (x : A) : x ∈ (monadicIdealOrderIsoIdeal A).symm J ↔ mExistsElem x ∈ J := by rfl

variable (A) in
/-- Lattice order isomorphism between congruences of `A` and MV-congruences of
`existsSubalgebra A`. -/
def monadicCongruenceOrderIso : MonadicCongruence A ≃o MVCongruence (existsSubalgebra A) :=
  (MonadicCongruence.orderIsoMonadicIdeal A).trans
    ((monadicIdealOrderIsoIdeal A).trans (MVCongruence.orderIsoIdeal (existsSubalgebra A)).symm)

theorem monadicCongruenceOrderIso_def :
    monadicCongruenceOrderIso A = (MonadicCongruence.orderIsoMonadicIdeal A).trans
      ((monadicIdealOrderIsoIdeal A).trans
        (MVCongruence.orderIsoIdeal (existsSubalgebra A)).symm) := by rfl

theorem nontrivial_existsSubalgebra_iff : Nontrivial (existsSubalgebra A) ↔ Nontrivial A := by
  rw [nontrivial_iff_mvOne_ne_mvZero, nontrivial_iff_mvOne_ne_mvZero, ne_eq, ne_eq,
    Subtype.ext_iff, MVSubalgebra.coe_mvOne, MVSubalgebra.coe_mvZero]

variable (A) in
/-- A monadic MV-algebra `A` is finitely subdirectly irreducible (`FSI`) if `A` is nontrivial and
`⊥` is meet-irreducible in `MonadicCongruence A`. -/
def IsMonadicFSI : Prop :=
  Nontrivial A ∧ ∀ c₁ c₂ : MonadicCongruence A, c₁ ⊓ c₂ = ⊥ → c₁ = ⊥ ∨ c₂ = ⊥

theorem isMonadicFSI_def :
    IsMonadicFSI A =
      (Nontrivial A ∧ ∀ c₁ c₂ : MonadicCongruence A, c₁ ⊓ c₂ = ⊥ → c₁ = ⊥ ∨ c₂ = ⊥) := by rfl
@[simp, grind =] theorem isMonadicFSI_iff :
    IsMonadicFSI A ↔
      Nontrivial A ∧ ∀ c₁ c₂ : MonadicCongruence A, c₁ ⊓ c₂ = ⊥ → c₁ = ⊥ ∨ c₂ = ⊥ := Iff.rfl

variable (A) in
/-- A monadic MV-algebra `A` is subdirectly irreducible if `⊥` is completely meet-irreducible in
`MonadicCongruence A`. -/
def IsMonadicSI : Prop := IsCompletelyMeetIrred (⊥ : MonadicCongruence A)
theorem isMonadicSI_def : IsMonadicSI A = IsCompletelyMeetIrred (⊥ : MonadicCongruence A) := by rfl
@[simp, grind =] theorem isMonadicSI_iff :
    IsMonadicSI A ↔ IsCompletelyMeetIrred (⊥ : MonadicCongruence A) := Iff.rfl

variable (A) in
/-- A monadic MV-algebra `A` is simple if `A` is nontrivial and its only monadic congruences are
`⊥` and `⊤`. -/
def IsSimpleMonadicMV : Prop := Nontrivial A ∧ ∀ c : MonadicCongruence A, c = ⊥ ∨ c = ⊤
theorem isSimpleMonadicMV_def :
    IsSimpleMonadicMV A = (Nontrivial A ∧ ∀ c : MonadicCongruence A, c = ⊥ ∨ c = ⊤) := by rfl
@[simp, grind =] theorem isSimpleMonadicMV_iff :
    IsSimpleMonadicMV A ↔ Nontrivial A ∧ ∀ c : MonadicCongruence A, c = ⊥ ∨ c = ⊤ := Iff.rfl

/-- An MV-algebra `B` is subdirectly irreducible if `⊥` is completely meet-irreducible in
`MVCongruence B`. -/
def IsMVSubdirectlyIrreducible (B : Type*) [MVAlgebra B] : Prop :=
  IsCompletelyMeetIrred (⊥ : MVCongruence B)
theorem isMVSubdirectlyIrreducible_def (B : Type*) [MVAlgebra B] :
    IsMVSubdirectlyIrreducible B = IsCompletelyMeetIrred (⊥ : MVCongruence B) := by rfl
@[simp, grind =] theorem isMVSubdirectlyIrreducible_iff {B : Type*} [MVAlgebra B] :
    IsMVSubdirectlyIrreducible B ↔ IsCompletelyMeetIrred (⊥ : MVCongruence B) := Iff.rfl

theorem isMVFSI_iff_isMVChain {B : Type*} [MVAlgebra B] :
    (Nontrivial B ∧ ∀ c₁ c₂ : MVCongruence B, c₁ ⊓ c₂ = ⊥ → c₁ = ⊥ ∨ c₂ = ⊥) ↔ IsMVChain B := by
  rw [isMVChain_iff]; refine and_congr_right fun _ ↦ ?_
  let e := MVCongruence.orderIsoIdeal B
  have hcong : (∀ c₁ c₂ : MVCongruence B, c₁ ⊓ c₂ = ⊥ → c₁ = ⊥ ∨ c₂ = ⊥) ↔
      (∀ I₁ I₂ : Ideal B, I₁ ⊓ I₂ = ⊥ → I₁ = ⊥ ∨ I₂ = ⊥) :=
    ⟨fun h I₁ I₂ hI ↦ (h (e.symm I₁) (e.symm I₂) (by rw [← map_inf, hI, OrderIso.map_bot])).imp
        (fun h₁ ↦ by simpa using congrArg e h₁) (fun h₂ ↦ by simpa using congrArg e h₂),
     fun h c₁ c₂ hc ↦ (h (e c₁) (e c₂) (by rw [← map_inf, hc, OrderIso.map_bot])).imp
        (fun h₁ ↦ e.injective (h₁.trans e.map_bot.symm))
        (fun h₂ ↦ e.injective (h₂.trans e.map_bot.symm))⟩
  rw [hcong]; refine ⟨fun h x y ↦ ?_, fun htot I₁ I₂ hI ↦ ?_⟩
  · have hinf : Ideal.principal (mvSub x y) ⊓ Ideal.principal (mvSub y x) = ⊥ := by
      rw [Ideal.principal_inf, mvSub_mvInf_mvSub, Ideal.principal_mvZero]
    refine (h _ _ hinf).imp (fun h₁ ↦ ?_) (fun h₂ ↦ ?_)
    · rw [mvLe_iff_mvSub_eq_zero, ← Ideal.mem_bot, ← h₁]; exact Ideal.mem_principal_self _
    · rw [mvLe_iff_mvSub_eq_zero, ← Ideal.mem_bot, ← h₂]; exact Ideal.mem_principal_self _
  · by_contra! hne
    have hex {I : Ideal B} (hIb : I ≠ ⊥) : ∃ a ∈ I, a ≠ mvZero := by
      by_contra! hall
      exact hIb (Ideal.ext fun a ↦ ⟨fun ha ↦ Ideal.mem_bot.mpr (hall a ha),
        fun ha ↦ by rw [Ideal.mem_bot.mp ha]; exact I.mvZero_mem⟩)
    obtain ⟨a, ha, ha0⟩ := hex hne.1; obtain ⟨b, hb, hb0⟩ := hex hne.2
    rcases htot a b with hab | hba
    · exact ha0 (Ideal.mem_bot.mp (hI ▸ ⟨ha, I₂.mem_of_mvLe hab hb⟩))
    · exact hb0 (Ideal.mem_bot.mp (hI ▸ ⟨I₁.mem_of_mvLe hba ha, hb⟩))

theorem isMonadicFSI_iff_isMVChain_existsSubalgebra :
    IsMonadicFSI A ↔ IsMVChain (existsSubalgebra A) := by
  rw [isMonadicFSI_iff, ← isMVFSI_iff_isMVChain, nontrivial_existsSubalgebra_iff]
  refine and_congr_right fun _ ↦ ?_
  let e := monadicCongruenceOrderIso A
  exact ⟨fun h d₁ d₂ hd ↦ (h (e.symm d₁) (e.symm d₂)
      (by rw [← map_inf, hd, OrderIso.map_bot])).imp
      (fun h₁ ↦ by simpa using congrArg e h₁) (fun h₂ ↦ by simpa using congrArg e h₂),
    fun h c₁ c₂ hc ↦ (h (e c₁) (e c₂) (by rw [← map_inf, hc, OrderIso.map_bot])).imp
      (fun h₁ ↦ e.injective (h₁.trans e.map_bot.symm))
      (fun h₂ ↦ e.injective (h₂.trans e.map_bot.symm))⟩

theorem isMonadicSI_iff_existsSubalgebra :
    IsMonadicSI A ↔ IsMVSubdirectlyIrreducible (existsSubalgebra A) := by
  rw [isMonadicSI_iff, isMVSubdirectlyIrreducible_iff,
    ← OrderIso.isCompletelyMeetIrred_iff (monadicCongruenceOrderIso A), OrderIso.map_bot]

theorem isSimpleMonadicMV_iff_isSimple_existsSubalgebra :
    IsSimpleMonadicMV A ↔ MVAlgebra.IsSimple (existsSubalgebra A) := by
  rw [isSimpleMonadicMV_iff, MVAlgebra.isSimple_iff, nontrivial_existsSubalgebra_iff]
  refine and_congr_right fun _ ↦ ?_
  let eI := (MonadicCongruence.orderIsoMonadicIdeal A).trans (monadicIdealOrderIsoIdeal A)
  exact ⟨fun h I ↦ (h (eI.symm I)).imp (fun h₁ ↦ by simpa using congrArg eI h₁)
      (fun h₂ ↦ by simpa using congrArg eI h₂),
    fun h c ↦ (h (eI c)).imp (fun h₁ ↦ eI.injective (h₁.trans eI.map_bot.symm))
      (fun h₂ ↦ eI.injective (h₂.trans eI.map_top.symm))⟩

end CongruenceIsomorphismAndFSI

/-! ### Section 5: Canonical Functional Monadic MV-Algebras -/

/-- Scoped `Fact ((0 : ℝ) ≤ 1)` instance enabling `CompleteLinearOrder unitInterval`. -/
scoped instance instFactZeroLeOneReal : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

/-- Dedicated carrier for functional monadic MV-algebras `⟨L^X, ∃_∨, ∀_∧⟩`, kept distinct from the
coordinatewise product `X → L` so both monadic structures coexist without instance collision. -/
structure FunctionalMMV (X : Type*) (L : Type*) where
  /-- Underlying function `X → L`. -/
  toFun : X → L

/-- Canonical standard functional monadic MV-algebra `[0, 1]_Ł^X`. -/
abbrev StandardFunctionalMMV (X : Type*) : Type _ := FunctionalMMV X unitInterval

namespace FunctionalMMV

section PointwiseMV
variable {X L : Type*}

instance instFunLike : FunLike (FunctionalMMV X L) X L where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {f g : FunctionalMMV X L} (h : ∀ x : X, f x = g x) : f = g := DFunLike.ext f g h
instance instSubsingleton [IsEmpty X] : Subsingleton (FunctionalMMV X L) :=
  ⟨fun _ _ ↦ ext isEmptyElim⟩
@[simp, grind =] theorem mk_apply (f : X → L) (x : X) : (FunctionalMMV.mk f) x = f x := by rfl
@[simp, grind =] theorem toFun_eq_coe (f : FunctionalMMV X L) : f.toFun = ⇑f := by rfl

/-- Construct an element of `FunctionalMMV X L` from a function `X → L`. -/
def ofFn (f : X → L) : FunctionalMMV X L := ⟨f⟩
theorem ofFn_def (f : X → L) : ofFn f = ⟨f⟩ := by rfl
@[simp, grind =] theorem ofFn_apply (f : X → L) (x : X) : ofFn f x = f x := by rfl

section WithMV
variable [MVAlgebra L]

instance instMVAlgebra : MVAlgebra (FunctionalMMV X L) where
  mvZero := ⟨fun _ ↦ mvZero⟩; mvNeg f := ⟨fun x ↦ mvNeg (f x)⟩
  mvAdd f g := ⟨fun x ↦ mvAdd (f x) (g x)⟩
  mvAdd_assoc f g h := ext fun x ↦ mvAdd_assoc (f x) (g x) (h x)
  mvAdd_comm f g := ext fun x ↦ mvAdd_comm (f x) (g x)
  mvAdd_zero f := ext fun x ↦ mvAdd_zero (f x)
  mvNeg_neg f := ext fun x ↦ mvNeg_neg (f x)
  mvAdd_neg_zero f := ext fun x ↦ mvAdd_neg_zero (f x)
  lukasiewicz f g := ext fun x ↦ lukasiewicz (f x) (g x)

@[simp, grind =] theorem mvZero_apply (x : X) : (mvZero : FunctionalMMV X L) x = mvZero := by rfl
@[simp, grind =] theorem mvOne_apply (x : X) : (mvOne : FunctionalMMV X L) x = mvOne := by rfl
@[simp, grind =] theorem mvNeg_apply (f : FunctionalMMV X L) (x : X) :
    (mvNeg f) x = mvNeg (f x) := by rfl
@[simp, grind =] theorem mvAdd_apply (f g : FunctionalMMV X L) (x : X) :
    (mvAdd f g) x = mvAdd (f x) (g x) := by rfl
@[simp, grind =] theorem mvMul_apply (f g : FunctionalMMV X L) (x : X) :
    (mvMul f g) x = mvMul (f x) (g x) := by rfl
@[simp, grind =] theorem mvSub_apply (f g : FunctionalMMV X L) (x : X) :
    (mvSub f g) x = mvSub (f x) (g x) := by rfl
@[simp, grind =] theorem mvImp_apply (f g : FunctionalMMV X L) (x : X) :
    (mvImp f g) x = mvImp (f x) (g x) := by rfl
@[simp, grind =] theorem mvSup_apply (f g : FunctionalMMV X L) (x : X) :
    (mvSup f g) x = mvSup (f x) (g x) := by rfl
@[simp, grind =] theorem mvInf_apply (f g : FunctionalMMV X L) (x : X) :
    (mvInf f g) x = mvInf (f x) (g x) := by rfl
@[simp, grind =] theorem mvLe_iff {f g : FunctionalMMV X L} :
    mvLe f g ↔ ∀ x : X, mvLe (f x) (g x) :=
  ⟨fun h x ↦ congrArg (fun k : FunctionalMMV X L ↦ k x) h, fun h ↦ ext h⟩

variable (X L) in
/-- Constant-function MV-homomorphism `L → FunctionalMMV X L`. -/
def constMVHom : MVHom L (FunctionalMMV X L) :=
  ⟨fun c ↦ ⟨fun _ ↦ c⟩, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem constMVHom_apply (c : L) (x : X) : constMVHom X L c x = c := by rfl

/-- Point-evaluation MV-homomorphism `FunctionalMMV X L → L` at `x : X`. -/
def evalMVHom (x : X) : MVHom (FunctionalMMV X L) L :=
  ⟨fun f ↦ f x, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem evalMVHom_apply (x : X) (f : FunctionalMMV X L) :
    evalMVHom x f = f x := by rfl

end WithMV
end PointwiseMV

section CompleteLinearOrderMMV

/-- Construct the canonical `MonadicMVAlgebra` structure on `FunctionalMMV X L` with supremum and
infimum quantifiers `(∃ f)(x) = ⨆ y, f y` and `(∀ f)(x) = ⨅ y, f y` over any complete linear
MV-chain `L`. -/
@[expose, instance_reducible]
noncomputable def ofCompleteLinearOrder (X L : Type*) [MVAlgebra L] [CompleteLinearOrder L]
    (hle : ∀ a b : L, mvLe a b ↔ a ≤ b) : MonadicMVAlgebra (FunctionalMMV X L) where
  toMVAlgebra := instMVAlgebra
  mExists f := ⟨fun _ ↦ ⨆ y : X, f y⟩
  mForall f := ⟨fun _ ↦ ⨅ y : X, f y⟩
  mForall_imp_self f := ext fun x ↦ by
    rw [mvImp_apply, mvOne_apply, ← mvLe_iff_mvImp_eq_one, hle]; exact iInf_le f x
  mForall_imp_mForall f g := ext fun _ ↦ by
    have himp_adj (u v w : L) : u ≤ mvImp v w ↔ v ≤ mvImp u w := by
      rw [← hle, ← mvLe_mvMul_iff_mvLe_mvImp, mvMul_comm, mvLe_mvMul_iff_mvLe_mvImp, hle]
    let c : L := ⨅ y : X, g y
    change (⨅ z : X, mvImp (f z) c) = mvImp (⨆ z : X, f z) c
    refine le_antisymm ?_ (le_iInf fun z ↦ (hle _ _).mp
      (mvImp_mono_op ((hle _ _).mpr (le_iSup f z)) (mvLe_refl c)))
    rw [himp_adj, iSup_le_iff]; intro z; rw [← himp_adj]; exact iInf_le (fun w ↦ mvImp (f w) c) z
  mForall_mForall_imp f g := ext fun _ ↦ by
    have hmul_adj (u v w : L) : mvMul u v ≤ w ↔ v ≤ mvImp u w := by
      rw [← hle, mvLe_mvMul_iff_mvLe_mvImp, hle]
    let c : L := ⨅ y : X, f y
    change (⨅ z : X, mvImp c (g z)) = mvImp c (⨅ z : X, g z)
    refine le_antisymm ?_ (le_iInf fun z ↦ (hle _ _).mp
      (mvImp_mono_op (mvLe_refl c) ((hle _ _).mpr (iInf_le g z))))
    rw [← hmul_adj, le_iInf_iff]; intro z; rw [hmul_adj]; exact iInf_le (fun w ↦ mvImp c (g w)) z
  mForall_mExists_sup f g := ext fun _ ↦ by
    have hsup (a b : L) : mvSup a b = a ⊔ b := le_antisymm
      (by rw [← hle, mvSup_le_iff, hle, hle]; exact ⟨le_sup_left, le_sup_right⟩)
      (sup_le ((hle _ _).mp (mvLe_mvSup_left a b)) ((hle _ _).mp (mvLe_mvSup_right a b)))
    let c : L := ⨆ y : X, f y
    change (⨅ z : X, mvSup c (g z)) = mvSup c (⨅ z : X, g z)
    rw [iInf_congr fun z ↦ hsup c (g z), hsup]
    refine le_antisymm ?_ (le_iInf fun z ↦ sup_le_sup_left (iInf_le g z) c)
    by_cases hall : ∀ z : X, c ≤ g z
    · exact (le_iInf fun z ↦ (iInf_le (fun w ↦ c ⊔ g w) z).trans
        (sup_eq_right.mpr (hall z)).le).trans le_sup_right
    · push Not at hall; obtain ⟨z₀, hz₀⟩ := hall
      exact (iInf_le (fun w ↦ c ⊔ g w) z₀).trans ((sup_eq_left.mpr hz₀.le).le.trans le_sup_left)
  mExists_mvMul_self f := ext fun _ ↦ by
    have hmul_adj (u v w : L) : mvMul u v ≤ w ↔ v ≤ mvImp u w := by
      rw [← hle, mvLe_mvMul_iff_mvLe_mvImp, hle]
    change (⨆ z : X, mvMul (f z) (f z)) = mvMul (⨆ y : X, f y) (⨆ z : X, f z)
    refine le_antisymm (iSup_le fun z ↦ (hle _ _).mp
      (mvMul_mono ((hle _ _).mpr (le_iSup f z)) ((hle _ _).mpr (le_iSup f z)))) ?_
    rw [hmul_adj, iSup_le_iff]; intro z
    rw [← hmul_adj, mvMul_comm, hmul_adj, iSup_le_iff]; intro y; rw [← hmul_adj]
    rcases le_total (f z) (f y) with hzy | hyz
    · exact ((hle _ _).mp (mvMul_mono ((hle _ _).mpr hzy) (mvLe_refl _))).trans
        (le_iSup (fun w ↦ mvMul (f w) (f w)) y)
    · exact ((hle _ _).mp (mvMul_mono (mvLe_refl _) ((hle _ _).mpr hyz))).trans
        (le_iSup (fun w ↦ mvMul (f w) (f w)) z)

@[instance_reducible]
noncomputable instance instMonadicMVAlgebraUnitInterval {X : Type*} :
    MonadicMVAlgebra (FunctionalMMV X unitInterval) :=
  ofCompleteLinearOrder X unitInterval fun _ _ ↦ mvLe_icc_iff

@[simp, grind =] theorem mExists_unitInterval_apply {X : Type*}
    (f : FunctionalMMV X unitInterval) (x : X) : (mExists f) x = ⨆ y : X, f y := by rfl
@[simp, grind =] theorem mForall_unitInterval_apply {X : Type*}
    (f : FunctionalMMV X unitInterval) (x : X) : (mForall f) x = ⨅ y : X, f y := by rfl

/-- Domain bijection `e : X ≃ Y` induces a monadic MV-isomorphism between
`FunctionalMMV X unitInterval` and `FunctionalMMV Y unitInterval`. -/
noncomputable def congrLeft {X Y : Type*} (e : X ≃ Y) :
    MonadicMVEquiv (FunctionalMMV X unitInterval) (FunctionalMMV Y unitInterval) where
  toFun f := ⟨fun y ↦ f (e.symm y)⟩
  invFun g := ⟨fun x ↦ g (e x)⟩
  left_inv f := ext fun x ↦ by simp
  right_inv g := ext fun y ↦ by simp
  map_mvZero' := rfl; map_mvNeg' _ := rfl; map_mvAdd' _ _ := rfl
  map_mExists' f := ext fun _ ↦ (Equiv.iSup_comp e.symm).symm
  map_mForall' f := ext fun _ ↦ (Equiv.iInf_comp e.symm).symm

theorem congrLeft_def {X Y : Type*} (e : X ≃ Y) (f : FunctionalMMV X unitInterval) :
    congrLeft e f = ⟨fun y ↦ f (e.symm y)⟩ := by rfl
@[simp, grind =] theorem congrLeft_apply {X Y : Type*} (e : X ≃ Y)
    (f : FunctionalMMV X unitInterval) (y : Y) : congrLeft e f y = f (e.symm y) := by rfl
@[simp, grind =] theorem congrLeft_symm_apply {X Y : Type*} (e : X ≃ Y)
    (g : FunctionalMMV Y unitInterval) (x : X) : (congrLeft e).symm g x = g (e x) := by rfl

private noncomputable def extendIdx {X Y : Type*} (x₀ : X) (ι : X ↪ Y) (y : Y) : X :=
  let _ := Classical.propDecidable
  if h : ∃ x : X, ι x = y then Classical.choose h else x₀

private theorem extendIdx_apply {X Y : Type*} (x₀ : X) (ι : X ↪ Y) (x : X) :
    extendIdx x₀ ι (ι x) = x := by
  classical
  have hx : ∃ x' : X, ι x' = ι x := ⟨x, rfl⟩
  change (if h : ∃ x' : X, ι x' = ι x then Classical.choose h else x₀) = x
  simp only [hx, ↓reduceDIte]; exact ι.injective (Classical.choose_spec hx)

/-- For nonempty `X`, an injection `ι : X ↪ Y` induces an injective monadic MV-homomorphism
`FunctionalMMV X unitInterval → FunctionalMMV Y unitInterval` extending each `f` outside
`Set.range ι` by `f x₀` for a fixed witness `x₀ ∈ X`. -/
noncomputable def embedOfEmbedding {X Y : Type*} [Nonempty X] (ι : X ↪ Y) :
    MonadicMVHom (FunctionalMMV X unitInterval) (FunctionalMMV Y unitInterval) :=
  let x₀ : X := Classical.arbitrary X
  { toFun := fun f ↦ ⟨fun y ↦ f (extendIdx x₀ ι y)⟩
    map_mvZero' := rfl
    map_mvNeg' := fun _ ↦ rfl
    map_mvAdd' := fun _ _ ↦ rfl
    map_mExists' := fun f ↦ ext fun _ ↦ le_antisymm
      (iSup_le fun x ↦ le_iSup_of_le (ι x)
        (by change f x ≤ f (extendIdx x₀ ι (ι x)); rw [extendIdx_apply]))
      (iSup_le fun y ↦ le_iSup f (extendIdx x₀ ι y))
    map_mForall' := fun f ↦ ext fun _ ↦ le_antisymm
      (le_iInf fun y ↦ iInf_le f (extendIdx x₀ ι y))
      (le_iInf fun x ↦ iInf_le_of_le (ι x)
        (by change f (extendIdx x₀ ι (ι x)) ≤ f x; rw [extendIdx_apply])) }

@[simp, grind =] theorem embedOfEmbedding_apply_coe {X Y : Type*} [Nonempty X] (ι : X ↪ Y)
    (f : FunctionalMMV X unitInterval) (x : X) : embedOfEmbedding ι f (ι x) = f x :=
  congrArg f (extendIdx_apply (Classical.arbitrary X) ι x)

theorem embedOfEmbedding_injective {X Y : Type*} [Nonempty X] (ι : X ↪ Y) :
    Function.Injective (embedOfEmbedding ι) := fun _ _ hfg ↦
  ext fun x ↦ by
    simpa only [embedOfEmbedding_apply_coe] using
      congrArg (fun k : FunctionalMMV Y unitInterval ↦ k (ι x)) hfg

end CompleteLinearOrderMMV
end FunctionalMMV

/-! ### Section 6: Intended-Domain Non-Vacuity and Sanity Benchmarks -/

section SanityBenchmarks

theorem isSimpleMonadicMV_standardFunctionalMMV (X : Type*) [Nonempty X] :
    IsSimpleMonadicMV (StandardFunctionalMMV X) := by
  rw [isSimpleMonadicMV_iff_isSimple_existsSubalgebra, MVAlgebra.isSimple_iff_isMaximal_bot]
  let x₀ : X := Classical.arbitrary X
  let f : MVHom (existsSubalgebra (StandardFunctionalMMV X)) unitInterval :=
    (FunctionalMMV.evalMVHom x₀).comp (existsSubalgebra (StandardFunctionalMMV X)).subtype
  have hinj : Function.Injective f := fun c₁ c₂ hc ↦ Subtype.ext (FunctionalMMV.ext fun x ↦ by
    have hconst {g : StandardFunctionalMMV X}
        (hg : g ∈ existsSubalgebra (StandardFunctionalMMV X)) : g x = g x₀ := by
      have h := mExists_eq_self_of_mem_range hg
      calc g x = (mExists g) x := congrArg (· x) h.symm
        _ = (mExists g) x₀ := by simp
        _ = g x₀ := congrArg (· x₀) h
    exact (hconst c₁.2).trans (hc.trans (hconst c₂.2).symm))
  exact Ideal.ker_eq_bot_iff_injective f |>.mpr hinj ▸ MVAlgebra.isMaximal_ker_unitIntervalHom f

theorem exists_nonconstant_standardFunctionalMMV_bool :
    ∃ f : StandardFunctionalMMV Bool, mForall f ≠ f ∧ mExists f ≠ f := by
  let f : StandardFunctionalMMV Bool := ⟨fun b ↦ if b then 1 else 0⟩
  refine ⟨f, fun hA ↦ ?_, fun hE ↦ ?_⟩
  · have hle : (mForall f) true ≤ f false := iInf_le f false
    rw [congrArg (fun g : StandardFunctionalMMV Bool ↦ g true) hA] at hle
    exact zero_lt_one.not_ge (Subtype.coe_le_coe.mp hle)
  · have hle : f true ≤ (mExists f) false := le_iSup f true
    rw [congrArg (fun g : StandardFunctionalMMV Bool ↦ g false) hE] at hle
    exact zero_lt_one.not_ge (Subtype.coe_le_coe.mp hle)

end SanityBenchmarks

end Papers.arxiv_2408_04757
