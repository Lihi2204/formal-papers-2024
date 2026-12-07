module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mayeux, "Conjecture: the set of
   prime numbers is supernatural", arXiv:2412.12041 (v2), https://arxiv.org/abs/2412.12041v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic

/-!
# Elevation Structures and Morphisms

This module formalizes elevation structures `(E, +, ×, ∧)`, morphisms of elevation structures,
and the canonical elevation structures on positive integers `ℕ+` and function spaces `ι → E`
from Section 1 of Arnaud Mayeux, *Conjecture: the set of prime numbers is supernatural*
(`arXiv:2412.12041v2`).

## Main declarations

- `Papers.arxiv_2412_12041.ElevationStructure`: universe-polymorphic structure `(E, +, ×, ∧)`
  satisfying commutativity and associativity of `+` and `×`, distributivity of `×` over `+`,
  and the two exponential laws `(a ∧ b) × (a ∧ c) = a ∧ (b + c)` and
  `(a ∧ b) ∧ c = a ∧ (b × c)`.
- `Papers.arxiv_2412_12041.ElevationHom`: morphisms preserving `+`, `×`, and `∧`, together
  with identity and composition laws.
- `Papers.arxiv_2412_12041.pnatElevation`: canonical elevation structure on `ℕ+`.
- `Papers.arxiv_2412_12041.piElevation`, `Papers.arxiv_2412_12041.funElevation`:
  pointwise elevation structures on `ι → E` and `ℕ+ → ℕ+`.
- `Papers.arxiv_2412_12041.evalElevationHom`: evaluation morphism `f ↦ f a` from `ℕ+ → ℕ+`
  to `ℕ+`.

## Source correspondence

- `Mayeux_Hard_Conjecture.tex`: Section 1, Definition 1.1
  (lines 197–215) and Example 1.2 (lines 218–220).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_12041

universe u v w

/-- An elevation structure on a type `E` consists of three binary operations `add`, `mul`,
and `elev` (denoted `+`, `×`, `∧`) satisfying commutativity and associativity of `add` and
`mul`, left distributivity of `mul` over `add`, and the two exponential laws
`(a ∧ b) × (a ∧ c) = a ∧ (b + c)` and `(a ∧ b) ∧ c = a ∧ (b × c)`. -/
@[ext]
structure ElevationStructure (E : Type u) where
  /-- Binary addition operation. -/
  add : E → E → E
  /-- Binary multiplication operation. -/
  mul : E → E → E
  /-- Binary elevation (exponentiation) operation. -/
  elev : E → E → E
  /-- Commutativity of addition: `a + b = b + a`. -/
  add_comm : ∀ a b : E, add a b = add b a
  /-- Associativity of addition: `a + (b + c) = (a + b) + c`. -/
  add_assoc : ∀ a b c : E, add a (add b c) = add (add a b) c
  /-- Commutativity of multiplication: `b × a = a × b`. -/
  mul_comm : ∀ a b : E, mul b a = mul a b
  /-- Associativity of multiplication: `a × (b × c) = (a × b) × c`. -/
  mul_assoc : ∀ a b c : E, mul a (mul b c) = mul (mul a b) c
  /-- Left distributivity: `a × (b + c) = (a × b) + (a × c)`. -/
  mul_add : ∀ a b c : E, mul a (add b c) = add (mul a b) (mul a c)
  /-- Exponential law for sums: `(a ∧ b) × (a ∧ c) = a ∧ (b + c)`. -/
  elev_add : ∀ a b c : E, mul (elev a b) (elev a c) = elev a (add b c)
  /-- Exponential law for products: `(a ∧ b) ∧ c = a ∧ (b × c)`. -/
  elev_mul : ∀ a b c : E, elev (elev a b) c = elev a (mul b c)

namespace ElevationStructure

/-- Right-associated power tower `a₁ ∧ (a₂ ∧ (⋯ ∧ aₙ))` for a non-empty list of elements,
defaulting to `d` on the empty list. -/
def tower {E : Type u} (S : ElevationStructure E) (d : E) : List E → E
  | [] => d
  | [a] => a
  | a :: b :: rest => S.elev a (S.tower d (b :: rest))

@[simp]
theorem tower_nil {E : Type u} (S : ElevationStructure E) (d : E) :
    S.tower d [] = d :=
  (by unfold tower; rfl : S.tower d [] = d)

@[simp]
theorem tower_singleton {E : Type u} (S : ElevationStructure E) (d a : E) :
    S.tower d [a] = a :=
  (by unfold tower; rfl : S.tower d [a] = a)

@[simp]
theorem tower_cons_cons {E : Type u} (S : ElevationStructure E) (d a b : E) (rest : List E) :
    S.tower d (a :: b :: rest) = S.elev a (S.tower d (b :: rest)) := by
  change S.elev a (S.tower d (b :: rest)) = S.elev a (S.tower d (b :: rest))
  rfl

/-- Right distributivity `(a + b) × c = (a × c) + (b × c)` derived from commutativity and
left distributivity. -/
theorem add_mul {E : Type u} (S : ElevationStructure E) (a b c : E) :
    S.mul (S.add a b) c = S.add (S.mul a c) (S.mul b c) := by
  rw [S.mul_comm c (S.add a b), S.mul_add, S.mul_comm a c, S.mul_comm b c]

end ElevationStructure

/-- A morphism of elevation structures from `(E, S)` to `(F, T)` is a map `E → F` preserving
addition, multiplication, and elevation. -/
@[ext]
structure ElevationHom {E : Type u} {F : Type v}
    (S : ElevationStructure E) (T : ElevationStructure F) where
  /-- Underlying function of the morphism. -/
  toFun : E → F
  /-- Preservation of addition. -/
  map_add' : ∀ a b : E, toFun (S.add a b) = T.add (toFun a) (toFun b)
  /-- Preservation of multiplication. -/
  map_mul' : ∀ a b : E, toFun (S.mul a b) = T.mul (toFun a) (toFun b)
  /-- Preservation of elevation. -/
  map_elev' : ∀ a b : E, toFun (S.elev a b) = T.elev (toFun a) (toFun b)

instance {E : Type u} {F : Type v}
    {S : ElevationStructure E} {T : ElevationStructure F} :
    CoeFun (ElevationHom S T) (fun _ ↦ E → F) where
  coe := ElevationHom.toFun

namespace ElevationHom

variable {E : Type u} {F : Type v} {G : Type w}
  {S : ElevationStructure E} {T : ElevationStructure F} {U : ElevationStructure G}

@[simp]
theorem coe_mk (f : E → F) (ha hm he) :
    ((⟨f, ha, hm, he⟩ : ElevationHom S T) : E → F) = f :=
  rfl

@[simp]
theorem map_add (M : ElevationHom S T) (a b : E) :
    M (S.add a b) = T.add (M a) (M b) :=
  M.map_add' a b

@[simp]
theorem map_mul (M : ElevationHom S T) (a b : E) :
    M (S.mul a b) = T.mul (M a) (M b) :=
  M.map_mul' a b

@[simp]
theorem map_elev (M : ElevationHom S T) (a b : E) :
    M (S.elev a b) = T.elev (M a) (M b) :=
  M.map_elev' a b

/-- The identity morphism on an elevation structure. -/
def id (S : ElevationStructure E) : ElevationHom S S where
  toFun a := a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_elev' _ _ := rfl

@[simp]
theorem id_apply (S : ElevationStructure E) (a : E) :
    ElevationHom.id S a = a :=
  (by unfold ElevationHom.id; rfl : ElevationHom.id S a = a)

/-- Composition of morphisms of elevation structures. -/
def comp (N : ElevationHom T U) (M : ElevationHom S T) : ElevationHom S U where
  toFun a := N (M a)
  map_add' a b := by rw [M.map_add, N.map_add]
  map_mul' a b := by rw [M.map_mul, N.map_mul]
  map_elev' a b := by rw [M.map_elev, N.map_elev]

@[simp]
theorem comp_apply (N : ElevationHom T U) (M : ElevationHom S T) (a : E) :
    N.comp M a = N (M a) :=
  (by unfold comp; rfl : N.comp M a = N (M a))

@[simp]
theorem comp_id (M : ElevationHom S T) :
    M.comp (ElevationHom.id S) = M := by
  ext a
  change M (ElevationHom.id S a) = M a
  rfl

@[simp]
theorem id_comp (M : ElevationHom S T) :
    (ElevationHom.id T).comp M = M := by
  ext a
  change ElevationHom.id T (M a) = M a
  rfl

theorem comp_assoc {H : Type*} {V : ElevationStructure H}
    (P : ElevationHom U V) (N : ElevationHom T U) (M : ElevationHom S T) :
    (P.comp N).comp M = P.comp (N.comp M) := by
  ext a
  change P (N (M a)) = P (N (M a))
  rfl

end ElevationHom

/-- Binary elevation `a ^ (b : ℕ)` on positive natural numbers `ℕ+`. -/
def pnatElev (a b : ℕ+) : ℕ+ :=
  a ^ (b : ℕ)

theorem pnatElev_def (a b : ℕ+) : pnatElev a b = a ^ (b : ℕ) := by
  unfold pnatElev
  rfl

@[simp, norm_cast]
theorem coe_pnatElev (a b : ℕ+) : ((pnatElev a b : ℕ+) : ℕ) = (a : ℕ) ^ (b : ℕ) := by
  unfold pnatElev
  rfl

@[simp]
theorem one_pnatElev (b : ℕ+) : pnatElev 1 b = 1 := by
  apply Subtype.ext
  simp [pnatElev]

@[simp]
theorem pnatElev_one (a : ℕ+) : pnatElev a 1 = a := by
  apply Subtype.ext
  simp [pnatElev]

theorem pnatElev_add (a b c : ℕ+) :
    pnatElev a b * pnatElev a c = pnatElev a (b + c) := by
  apply Subtype.ext
  simp [pnatElev, pow_add]

theorem pnatElev_mul (a b c : ℕ+) :
    pnatElev (pnatElev a b) c = pnatElev a (b * c) := by
  apply Subtype.ext
  simp [pnatElev, pow_mul]

/-- The canonical elevation structure `(ℕ+, +, ×, ∧)` on positive natural numbers. -/
def pnatElevation : ElevationStructure ℕ+ where
  add := (· + ·)
  mul := (· * ·)
  elev := pnatElev
  add_comm := _root_.add_comm
  add_assoc a b c := (_root_.add_assoc a b c).symm
  mul_comm a b := _root_.mul_comm b a
  mul_assoc a b c := (_root_.mul_assoc a b c).symm
  mul_add := _root_.mul_add
  elev_add := pnatElev_add
  elev_mul := pnatElev_mul

@[simp]
theorem pnatElevation_add (a b : ℕ+) : pnatElevation.add a b = a + b := by
  unfold pnatElevation
  rfl

@[simp]
theorem pnatElevation_mul (a b : ℕ+) : pnatElevation.mul a b = a * b := by
  unfold pnatElevation
  rfl

@[simp]
theorem pnatElevation_elev (a b : ℕ+) : pnatElevation.elev a b = pnatElev a b := by
  unfold pnatElevation
  rfl

/-- Pointwise elevation structure on dependent or non-dependent function spaces `ι → E`. -/
def piElevation {ι : Type u} {E : Type v} (S : ElevationStructure E) :
    ElevationStructure (ι → E) where
  add f g i := S.add (f i) (g i)
  mul f g i := S.mul (f i) (g i)
  elev f g i := S.elev (f i) (g i)
  add_comm f g := funext fun i ↦ S.add_comm (f i) (g i)
  add_assoc f g h := funext fun i ↦ S.add_assoc (f i) (g i) (h i)
  mul_comm f g := funext fun i ↦ S.mul_comm (f i) (g i)
  mul_assoc f g h := funext fun i ↦ S.mul_assoc (f i) (g i) (h i)
  mul_add f g h := funext fun i ↦ S.mul_add (f i) (g i) (h i)
  elev_add f g h := funext fun i ↦ S.elev_add (f i) (g i) (h i)
  elev_mul f g h := funext fun i ↦ S.elev_mul (f i) (g i) (h i)

@[simp]
theorem piElevation_add_apply {ι : Type u} {E : Type v} (S : ElevationStructure E)
    (f g : ι → E) (i : ι) :
    (piElevation S).add f g i = S.add (f i) (g i) :=
  (by unfold piElevation; rfl : (piElevation S).add f g i = S.add (f i) (g i))

@[simp]
theorem piElevation_mul_apply {ι : Type u} {E : Type v} (S : ElevationStructure E)
    (f g : ι → E) (i : ι) :
    (piElevation S).mul f g i = S.mul (f i) (g i) :=
  (by unfold piElevation; rfl : (piElevation S).mul f g i = S.mul (f i) (g i))

@[simp]
theorem piElevation_elev_apply {ι : Type u} {E : Type v} (S : ElevationStructure E)
    (f g : ι → E) (i : ι) :
    (piElevation S).elev f g i = S.elev (f i) (g i) :=
  (by unfold piElevation; rfl : (piElevation S).elev f g i = S.elev (f i) (g i))

/-- Pointwise elevation structure on `ℕ+ → ℕ+`. -/
def funElevation : ElevationStructure (ℕ+ → ℕ+) :=
  piElevation pnatElevation

@[simp]
theorem funElevation_add_apply (f g : ℕ+ → ℕ+) (n : ℕ+) :
    funElevation.add f g n = f n + g n := by
  unfold funElevation
  simp

@[simp]
theorem funElevation_mul_apply (f g : ℕ+ → ℕ+) (n : ℕ+) :
    funElevation.mul f g n = f n * g n := by
  unfold funElevation
  simp

@[simp]
theorem funElevation_elev_apply (f g : ℕ+ → ℕ+) (n : ℕ+) :
    funElevation.elev f g n = pnatElev (f n) (g n) := by
  unfold funElevation
  simp

/-- Evaluation at `a : ℕ+` as a morphism of elevation structures `(ℕ+ → ℕ+) → ℕ+`. -/
def evalElevationHom (a : ℕ+) : ElevationHom funElevation pnatElevation where
  toFun f := f a
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_elev' _ _ := rfl

@[simp]
theorem evalElevationHom_apply (a : ℕ+) (f : ℕ+ → ℕ+) :
    evalElevationHom a f = f a := by
  unfold evalElevationHom
  rfl

end Papers.arxiv_2412_12041
