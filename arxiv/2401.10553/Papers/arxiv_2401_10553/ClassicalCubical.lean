module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Malbos, Tanguy Massacrier, Georg
   Struth, "Single-set cubical categories and their formalisation with a proof assistant
   (extended version)", arXiv:2401.10553 (v1), https://arxiv.org/abs/2401.10553. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Types.ColimitType
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered

/-!
# Classical Cubical $\omega$-Categories and $n$-Categories

This module formalizes the classical multi-sorted axiomatization of cubical $\omega$-categories
and cubical $n$-categories (`arXiv:2401.10553v1`, Section 3.1):

1. **Classical Cubical Categories**: `ClassCubOmegaCat` and `ClassCubNCat`, with graded cell types
   `Cell n`, face maps $\partial_{n+1,i}^\alpha$ (`face`), degeneracy maps $\epsilon_{n+1,i}$
   (`degen`), and guarded partial compositions $\star_{n+1,i}$ (`comp`), together with the
   repaired interchange condition `i ≠ j` (cf. `README.md#formalization-notes`).
2. **Morphisms and Truncations**: `ClassCubOmegaCat.Morphism`, `ClassCubNCat.Morphism`, and
   truncation functors `ClassCubNCat.truncNCat` and `ClassCubNCat.truncOmegaCat`.
3. **Sequential Colimit Diagram**: `degenLastDiagram` on `ℕ ⥤ Type u` with `Functor.ColimitType`
   injectivity and comparison lemmas used for $\FS{(-)}$ and $\FSG{(-)}$.

## Main declarations

- `ClassCubOmegaCat`, `ClassCubOmegaCat.Morphism`
- `ClassCubNCat`, `ClassCubNCat.Morphism`, `ClassCubNCat.truncNCat`, `ClassCubNCat.truncOmegaCat`
- `ClassCubOmegaCat.degenLastDiagram`, `ClassCubOmegaCat.ι`, `ClassCubOmegaCat.descFrom`

## Source correspondence

Compiled source `formal_arXiv_ExtendedVersion_V1.tex`
(`arXiv:2401.10553v1`, Section 3.1 `\label{SS:CubicalCategories}`):

- `\label{SSS:DefClassCubCat}`: `ClassCubOmegaCat`, `ClassCubNCat`, `ClassCubNCat.truncNCat`,
  `ClassCubNCat.truncOmegaCat`.

## Formalization Notes

- In `\label{SSS:DefClassCubCat}` (v), the source omits $i \neq j$ in the interchange law;
  `ClassCubOmegaCat.interchange'` and `ClassCubNCat.interchange'` include `i ≠ j`
  (cf. Appendix A.1 and `ErrataWitnesses.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2401_10553

open CategoryTheory

universe u v w

/-- A classical cubical $\omega$-category $\Ccal = (\Ccal_n)_{n \in \mathbb{N}}$ with face maps
$\partial_{n+1,i}^\alpha$, degeneracy maps $\epsilon_{n+1,i}$, and partial compositions
$\star_{n+1,i}$ for $1 \le i \le n+1$. -/
structure ClassCubOmegaCat : Type (u + 1) where
  /-- Type of $n$-dimensional cells $\Ccal_n$. -/
  Cell : ℕ → Type u
  /-- Face map $\partial_{n+1,i}^\alpha : \Ccal_{n+1} \to \Ccal_n$ (`false` = $-$, `true` = $+$). -/
  face : ∀ {n : ℕ} (i : ℕ), 1 ≤ i → i ≤ n + 1 → Bool → Cell (n + 1) → Cell n
  /-- Degeneracy map $\epsilon_{n+1,i} : \Ccal_n \to \Ccal_{n+1}$. -/
  degen : ∀ {n : ℕ} (i : ℕ), 1 ≤ i → i ≤ n + 1 → Cell n → Cell (n + 1)
  /-- Partial composition $a \star_{n+1,i} b$ defined when $\partial_{n+1,i}^+ a =
  \partial_{n+1,i}^- b$. -/
  comp : ∀ {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (a b : Cell (n + 1)),
    face i hi1 hin true a = face i hi1 hin false b → Cell (n + 1)
  /-- Lower boundary of a composite: $\partial_{n+1,i}^-(a \star_{n+1,i} b) =
  \partial_{n+1,i}^- a$. -/
  face_comp_false' : ∀ {n : ℕ} {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) {a b : Cell (n + 1)}
    (h : face i hi1 hin true a = face i hi1 hin false b),
    face i hi1 hin false (comp i hi1 hin a b h) = face i hi1 hin false a
  /-- Upper boundary of a composite: $\partial_{n+1,i}^+(a \star_{n+1,i} b) =
  \partial_{n+1,i}^+ b$. -/
  face_comp_true' : ∀ {n : ℕ} {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) {a b : Cell (n + 1)}
    (h : face i hi1 hin true a = face i hi1 hin false b),
    face i hi1 hin true (comp i hi1 hin a b h) = face i hi1 hin true b
  /-- Associativity of $\star_{n+1,i}$. -/
  comp_assoc' : ∀ {n : ℕ} {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) {a b c : Cell (n + 1)}
    (hab : face i hi1 hin true a = face i hi1 hin false b)
    (hbc : face i hi1 hin true b = face i hi1 hin false c)
    (ha_bc : face i hi1 hin true a = face i hi1 hin false (comp i hi1 hin b c hbc))
    (hab_c : face i hi1 hin true (comp i hi1 hin a b hab) = face i hi1 hin false c),
    comp i hi1 hin a (comp i hi1 hin b c hbc) ha_bc =
      comp i hi1 hin (comp i hi1 hin a b hab) c hab_c
  /-- Right identity: $a \star_{n+1,i} \epsilon_{n+1,i}\partial_{n+1,i}^+ a = a$. -/
  comp_degen_right' : ∀ {n : ℕ} {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (a : Cell (n + 1))
    (h : face i hi1 hin true a =
      face i hi1 hin false (degen i hi1 hin (face i hi1 hin true a))),
    comp i hi1 hin a (degen i hi1 hin (face i hi1 hin true a)) h = a
  /-- Left identity: $\epsilon_{n+1,i}\partial_{n+1,i}^- a \star_{n+1,i} a = a$. -/
  degen_comp_left' : ∀ {n : ℕ} {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (a : Cell (n + 1))
    (h : face i hi1 hin true (degen i hi1 hin (face i hi1 hin false a)) =
      face i hi1 hin false a),
    comp i hi1 hin (degen i hi1 hin (face i hi1 hin false a)) a h = a
  /-- Cubical face identity: $\partial_{n+1,i}^\alpha \partial_{n+2,j}^\beta =
  \partial_{n+1,j-1}^\beta \partial_{n+2,i}^\alpha$ for $i < j$. -/
  face_face' : ∀ {n : ℕ} {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n + 2)
    (α β : Bool) (a : Cell (n + 2)),
    face i hi1 (by omega) α (face j (by omega) hjn β a) =
      face (j - 1) (by omega) (by omega) β (face i hi1 (by omega) α a)
  /-- Face compatibility ($i < j$): $\partial_{n+2,i}^\alpha(a \star_{n+2,j} b) =
  \partial_{n+2,i}^\alpha a \star_{n+1,j-1} \partial_{n+2,i}^\alpha b$. -/
  face_comp_lt' : ∀ {n : ℕ} {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n + 2)
    (α : Bool) {a b : Cell (n + 2)}
    (h : face j (by omega) hjn true a = face j (by omega) hjn false b)
    (h' : face (j - 1) (by omega) (by omega) true (face i hi1 (by omega) α a) =
      face (j - 1) (by omega) (by omega) false (face i hi1 (by omega) α b)),
    face i hi1 (by omega) α (comp j (by omega) hjn a b h) =
      comp (j - 1) (by omega) (by omega)
        (face i hi1 (by omega) α a) (face i hi1 (by omega) α b) h'
  /-- Face compatibility ($j < i$): $\partial_{n+2,i}^\alpha(a \star_{n+2,j} b) =
  \partial_{n+2,i}^\alpha a \star_{n+1,j} \partial_{n+2,i}^\alpha b$. -/
  face_comp_gt' : ∀ {n : ℕ} {i j : ℕ} (hj1 : 1 ≤ j) (hji : j < i) (hin : i ≤ n + 2)
    (α : Bool) {a b : Cell (n + 2)}
    (h : face j hj1 (by omega) true a = face j hj1 (by omega) false b)
    (h' : face j hj1 (by omega) true (face i (by omega) hin α a) =
      face j hj1 (by omega) false (face i (by omega) hin α b)),
    face i (by omega) hin α (comp j hj1 (by omega) a b h) =
      comp j hj1 (by omega) (face i (by omega) hin α a) (face i (by omega) hin α b) h'
  /-- Interchange law for distinct directions $i \neq j$. -/
  interchange' : ∀ {n : ℕ} {i j : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) (_hij : i ≠ j) {a b c d : Cell (n + 1)}
    (hab : face i hi1 hin true a = face i hi1 hin false b)
    (hcd : face i hi1 hin true c = face i hi1 hin false d)
    (hac : face j hj1 hjn true a = face j hj1 hjn false c)
    (hbd : face j hj1 hjn true b = face j hj1 hjn false d)
    (h_lhs : face j hj1 hjn true (comp i hi1 hin a b hab) =
      face j hj1 hjn false (comp i hi1 hin c d hcd))
    (h_rhs : face i hi1 hin true (comp j hj1 hjn a c hac) =
      face i hi1 hin false (comp j hj1 hjn b d hbd)),
    comp j hj1 hjn (comp i hi1 hin a b hab) (comp i hi1 hin c d hcd) h_lhs =
      comp i hi1 hin (comp j hj1 hjn a c hac) (comp j hj1 hjn b d hbd) h_rhs
  /-- Face-degeneracy relation ($i < j$): $\partial_{n+2,i}^\alpha \epsilon_{n+2,j} =
  \epsilon_{n+1,j-1} \partial_{n+1,i}^\alpha$. -/
  face_degen_lt' : ∀ {n : ℕ} {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n + 2)
    (α : Bool) (a : Cell (n + 1)),
    face i hi1 (by omega) α (degen j (by omega) hjn a) =
      degen (j - 1) (by omega) (by omega) (face i hi1 (by omega) α a)
  /-- Face-degeneracy identity ($i = j$):
  $\partial_{n+1,i}^\alpha \epsilon_{n+1,i} = \mathrm{id}$. -/
  face_degen_eq' : ∀ {n : ℕ} {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (α : Bool) (a : Cell n),
    face i hi1 hin α (degen i hi1 hin a) = a
  /-- Face-degeneracy relation ($j < i$): $\partial_{n+2,i}^\alpha \epsilon_{n+2,j} =
  \epsilon_{n+1,j} \partial_{n+1,i-1}^\alpha$. -/
  face_degen_gt' : ∀ {n : ℕ} {i j : ℕ} (hj1 : 1 ≤ j) (hji : j < i) (hin : i ≤ n + 2)
    (α : Bool) (a : Cell (n + 1)),
    face i (by omega) hin α (degen j hj1 (by omega) a) =
      degen j hj1 (by omega) (face (i - 1) (by omega) (by omega) α a)
  /-- Degeneracy distributes over composition ($i \le j$):
  $\epsilon_{n+2,i}(a \star_{n+1,j} b) = \epsilon_{n+2,i} a \star_{n+2,j+1} \epsilon_{n+2,i} b$. -/
  degen_comp_le' : ∀ {n : ℕ} {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjn : j ≤ n + 1)
    {a b : Cell (n + 1)} (h : face j (by omega) hjn true a = face j (by omega) hjn false b)
    (h' : face (j + 1) (by omega) (by omega) true (degen i hi1 (by omega) a) =
      face (j + 1) (by omega) (by omega) false (degen i hi1 (by omega) b)),
    degen i hi1 (by omega) (comp j (by omega) hjn a b h) =
      comp (j + 1) (by omega) (by omega) (degen i hi1 (by omega) a)
        (degen i hi1 (by omega) b) h'
  /-- Degeneracy distributes over composition ($j < i$):
  $\epsilon_{n+2,i}(a \star_{n+1,j} b) = \epsilon_{n+2,i} a \star_{n+2,j} \epsilon_{n+2,i} b$. -/
  degen_comp_gt' : ∀ {n : ℕ} {i j : ℕ} (hj1 : 1 ≤ j) (hji : j < i) (hin : i ≤ n + 2)
    {a b : Cell (n + 1)} (h : face j hj1 (by omega) true a = face j hj1 (by omega) false b)
    (h' : face j hj1 (by omega) true (degen i (by omega) hin a) =
      face j hj1 (by omega) false (degen i (by omega) hin b)),
    degen i (by omega) hin (comp j hj1 (by omega) a b h) =
      comp j hj1 (by omega) (degen i (by omega) hin a) (degen i (by omega) hin b) h'
  /-- Cubical degeneracy identity ($i \le j$): $\epsilon_{n+2,i}\epsilon_{n+1,j} =
  \epsilon_{n+2,j+1}\epsilon_{n+1,i}$. -/
  degen_degen' : ∀ {n : ℕ} {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjn : j ≤ n + 1) (a : Cell n),
    degen i hi1 (by omega) (degen j (by omega) hjn a) =
      degen (j + 1) (by omega) (by omega) (degen i hi1 (by omega) a)

namespace ClassCubOmegaCat

variable (C : ClassCubOmegaCat.{u})

lemma comp_congr {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) {a b : C.Cell (n + 1)}
    (h₁ h₂ : C.face i hi1 hin true a = C.face i hi1 hin false b) :
    C.comp i hi1 hin a b h₁ = C.comp i hi1 hin a b h₂ := rfl

lemma comp_congr_cells {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    {a₁ a₂ b₁ b₂ : C.Cell (n + 1)} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h₁ : C.face i hi1 hin true a₁ = C.face i hi1 hin false b₁)
    (h₂ : C.face i hi1 hin true a₂ = C.face i hi1 hin false b₂) :
    C.comp i hi1 hin a₁ b₁ h₁ = C.comp i hi1 hin a₂ b₂ h₂ := by
  subst ha hb; rfl

@[simp]
lemma face_degen_eq {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (α : Bool) (a : C.Cell n) :
    C.face i hi1 hin α (C.degen i hi1 hin a) = a :=
  C.face_degen_eq' hi1 hin α a

@[simp]
lemma face_comp_false {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) {a b : C.Cell (n + 1)}
    (h : C.face i hi1 hin true a = C.face i hi1 hin false b) :
    C.face i hi1 hin false (C.comp i hi1 hin a b h) = C.face i hi1 hin false a :=
  C.face_comp_false' hi1 hin h

@[simp]
lemma face_comp_true {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) {a b : C.Cell (n + 1)}
    (h : C.face i hi1 hin true a = C.face i hi1 hin false b) :
    C.face i hi1 hin true (C.comp i hi1 hin a b h) = C.face i hi1 hin true b :=
  C.face_comp_true' hi1 hin h

lemma comp_degen_right {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (a : C.Cell (n + 1)) :
    C.comp i hi1 hin a (C.degen i hi1 hin (C.face i hi1 hin true a))
      (by simp) = a :=
  C.comp_degen_right' hi1 hin a _

lemma degen_comp_left {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (a : C.Cell (n + 1)) :
    C.comp i hi1 hin (C.degen i hi1 hin (C.face i hi1 hin false a)) a
      (by simp) = a :=
  C.degen_comp_left' hi1 hin a _

lemma comp_assoc {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) {a b c : C.Cell (n + 1)}
    (hab : C.face i hi1 hin true a = C.face i hi1 hin false b)
    (hbc : C.face i hi1 hin true b = C.face i hi1 hin false c) :
    C.comp i hi1 hin a (C.comp i hi1 hin b c hbc) (by simpa using hab) =
      C.comp i hi1 hin (C.comp i hi1 hin a b hab) c (by simpa using hbc) :=
  C.comp_assoc' hi1 hin hab hbc _ _

/-- Morphism (functor) of classical cubical $\omega$-categories. -/
@[ext]
structure Morphism (C : ClassCubOmegaCat.{u}) (D : ClassCubOmegaCat.{v}) where
  /-- Component map on $n$-cells for each $n \in \mathbb{N}$. -/
  mapCell : ∀ n : ℕ, C.Cell n → D.Cell n
  /-- Preservation of face maps: $F_n \partial_{n+1,i}^\alpha = \partial_{n+1,i}^\alpha F_{n+1}$. -/
  map_face' : ∀ {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (α : Bool) (a : C.Cell (n + 1)),
    mapCell n (C.face i hi1 hin α a) = D.face i hi1 hin α (mapCell (n + 1) a)
  /-- Preservation of degeneracy maps: $F_{n+1} \epsilon_{n+1,i} = \epsilon_{n+1,i} F_n$. -/
  map_degen' : ∀ {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (a : C.Cell n),
    mapCell (n + 1) (C.degen i hi1 hin a) = D.degen i hi1 hin (mapCell n a)
  /-- Preservation of partial composition: $F_{n+1}(a \star_{n+1,i} b) =
  F_{n+1} a \star_{n+1,i} F_{n+1} b$. -/
  map_comp' : ∀ {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 1) {a b : C.Cell (n + 1)}
    (h : C.face i hi1 hin true a = C.face i hi1 hin false b)
    (h' : D.face i hi1 hin true (mapCell (n + 1) a) = D.face i hi1 hin false (mapCell (n + 1) b)),
    mapCell (n + 1) (C.comp i hi1 hin a b h) =
      D.comp i hi1 hin (mapCell (n + 1) a) (mapCell (n + 1) b) h'

namespace Morphism

lemma map_face {C : ClassCubOmegaCat.{u}} {D : ClassCubOmegaCat.{v}} (F : Morphism C D)
    {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (α : Bool) (a : C.Cell (n + 1)) :
    F.mapCell n (C.face i hi1 hin α a) = D.face i hi1 hin α (F.mapCell (n + 1) a) :=
  F.map_face' i hi1 hin α a

lemma map_degen {C : ClassCubOmegaCat.{u}} {D : ClassCubOmegaCat.{v}} (F : Morphism C D)
    {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (a : C.Cell n) :
    F.mapCell (n + 1) (C.degen i hi1 hin a) = D.degen i hi1 hin (F.mapCell n a) :=
  F.map_degen' i hi1 hin a

lemma map_comp {C : ClassCubOmegaCat.{u}} {D : ClassCubOmegaCat.{v}} (F : Morphism C D)
    {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 1) {a b : C.Cell (n + 1)}
    (h : C.face i hi1 hin true a = C.face i hi1 hin false b)
    (h' : D.face i hi1 hin true (F.mapCell (n + 1) a) =
      D.face i hi1 hin false (F.mapCell (n + 1) b) := by
      rw [← F.map_face, ← F.map_face, h]) :
    F.mapCell (n + 1) (C.comp i hi1 hin a b h) =
      D.comp i hi1 hin (F.mapCell (n + 1) a) (F.mapCell (n + 1) b) h' :=
  F.map_comp' i hi1 hin h h'

/-- Identity functor on a classical cubical $\omega$-category. -/
def id (C : ClassCubOmegaCat.{u}) : Morphism C C where
  mapCell := fun _ x ↦ x
  map_face' := fun _ _ _ _ _ ↦ rfl
  map_degen' := fun _ _ _ _ ↦ rfl
  map_comp' := @fun _ _ _ _ _ _ _ _ ↦ rfl

/-- Composition of functors of classical cubical $\omega$-categories. -/
def comp {C : ClassCubOmegaCat.{u}} {D : ClassCubOmegaCat.{v}} {E : ClassCubOmegaCat.{w}}
    (G : Morphism D E) (F : Morphism C D) : Morphism C E where
  mapCell := fun n x ↦ G.mapCell n (F.mapCell n x)
  map_face' := fun i hi1 hin α a ↦ by rw [F.map_face, G.map_face]
  map_degen' := fun i hi1 hin a ↦ by rw [F.map_degen, G.map_degen]
  map_comp' := @fun _ i hi1 hin a b h h' ↦ by
    have hD : D.face i hi1 hin true (F.mapCell _ a) = D.face i hi1 hin false (F.mapCell _ b) := by
      rw [← F.map_face, ← F.map_face, h]
    rw [F.map_comp i hi1 hin h hD, G.map_comp i hi1 hin hD h']

end Morphism

/-- Category $\mathrm{Cub}_\omega$ of classical cubical $\omega$-categories. -/
instance : CategoryTheory.Category ClassCubOmegaCat.{u} where
  Hom C D := Morphism C D
  id := Morphism.id
  comp F G := Morphism.comp G F
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-! ### Sequential Colimit Diagram $\Ccal_0 \xrightarrow{\epsilon_{1,1}} \Ccal_1 \to \dots$ -/

private def castCell {n m : ℕ} (h : n = m) (a : C.Cell n) : C.Cell m := h ▸ a

private lemma castCell_trans {n m k : ℕ} (h₁ : n = m) (h₂ : m = k) (a : C.Cell n) :
    castCell C h₂ (castCell C h₁ a) = castCell C (h₁.trans h₂) a := by
  subst h₁ h₂; rfl

private lemma castCell_injective {n m : ℕ} (h : n = m) : Function.Injective (castCell C h) := by
  subst h; exact fun _ _ h ↦ h

/-- One step of the sequential inclusion $\epsilon_{n+1,n+1} : \Ccal_n \to \Ccal_{n+1}$. -/
def embedStep (n : ℕ) (a : C.Cell n) : C.Cell (n + 1) :=
  C.degen (n + 1) (by omega) (le_refl _) a

/-- Iterated last-degeneracy embedding $\Ccal_n \to \Ccal_{n+k}$. -/
def embed (n : ℕ) : ∀ k : ℕ, C.Cell n → C.Cell (n + k)
  | 0, a => a
  | k + 1, a => C.embedStep (n + k) (embed n k a)

private lemma embedStep_castCell {n m : ℕ} (h : n = m) (a : C.Cell n) :
    C.embedStep m (castCell C h a) = castCell C (by rw [h]) (C.embedStep n a) := by
  subst h; rfl

private lemma embed_castCell {n m : ℕ} (h : n = m) (k : ℕ) (a : C.Cell n) :
    C.embed m k (castCell C h a) = castCell C (by rw [h]) (C.embed n k a) := by
  subst h; rfl

private lemma embed_eq_cast {n k₁ k₂ : ℕ} (hk : k₁ = k₂) (a : C.Cell n) :
    C.embed n k₂ a = castCell C (by rw [hk]) (C.embed n k₁ a) := by
  subst hk; rfl

lemma embedStep_injective (n : ℕ) : Function.Injective (C.embedStep n) := by
  intro a b h
  have h1 := congrArg (C.face (n + 1) (by omega) (le_refl _) false) h
  simpa [embedStep] using h1

lemma embed_injective (n k : ℕ) : Function.Injective (C.embed n k) := by
  induction k with
  | zero => exact fun _ _ h ↦ h
  | succ k ih =>
    intro a b h
    exact ih (C.embedStep_injective (n + k) h)

lemma embed_add (n k m : ℕ) (a : C.Cell n) :
    C.embed n (k + m) a =
      Nat.add_assoc n k m ▸ C.embed (n + k) m (C.embed n k a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change C.embedStep (n + (k + m)) (C.embed n (k + m) a) =
      castCell C (Nat.add_assoc n k (m + 1)) (C.embedStep ((n + k) + m) _)
    change _ = castCell C (Nat.add_assoc n k m) _ at ih
    rw [ih, embedStep_castCell]

private def embedLe {n m : ℕ} (h : n ≤ m) (a : C.Cell n) : C.Cell m :=
  castCell C (Nat.add_sub_of_le h) (C.embed n (m - n) a)

private lemma embedLe_refl (n : ℕ) (a : C.Cell n) : embedLe C (le_refl n) a = a := by
  have hk : n - n = 0 := Nat.sub_self n
  dsimp [embedLe]
  rw [embed_eq_cast C hk.symm a, castCell_trans]
  rfl

private lemma embedLe_comp {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) (a : C.Cell n) :
    embedLe C (hnm.trans hmk) a = embedLe C hmk (embedLe C hnm a) := by
  have hk : m - n + (k - m) = k - n := by omega
  dsimp [embedLe]
  rw [embed_eq_cast C hk a]
  change castCell C _ (castCell C _ (C.embed n (m - n + (k - m)) a)) = _
  rw [C.embed_add n (m - n) (k - m) a]
  change castCell C _ (castCell C _ (castCell C _ (C.embed (n + (m - n)) (k - m) _))) = _
  rw [embed_castCell C (Nat.add_sub_of_le hnm), castCell_trans, castCell_trans, castCell_trans]

/-- Functor `ℕ ⥤ Type u` sending `n` to $\Ccal_n$ and `n ≤ m` to the iterated last degeneracy
$\epsilon_{m,m} \cdots \epsilon_{n+1,n+1}$. -/
def degenLastDiagram : ℕ ⥤ Type u where
  obj := C.Cell
  map {n m} f :=
    TypeCat.ofHom (fun a ↦ Nat.add_sub_of_le (CategoryTheory.leOfHom f) ▸ C.embed n (m - n) a)
  map_id n := by ext a; exact embedLe_refl C n a
  map_comp f g := by ext a; exact embedLe_comp C (leOfHom f) (leOfHom g) a

lemma degenLastDiagram_map_succ (n : ℕ) (a : C.Cell n) :
    C.degenLastDiagram.map (CategoryTheory.homOfLE (Nat.le_succ n)) a = C.embedStep n a := by
  change embedLe C (Nat.le_succ n) a = _
  dsimp [embedLe]
  have h1 : n + 1 - n = 1 := by omega
  rw [embed_eq_cast C h1.symm a, castCell_trans]
  rfl

lemma degenLastDiagram_map_injective {n m : ℕ} (f : n ⟶ m) :
    Function.Injective (C.degenLastDiagram.map f) := by
  intro a b hab
  change embedLe C (CategoryTheory.leOfHom f) a = embedLe C (CategoryTheory.leOfHom f) b at hab
  exact C.embed_injective n (m - n) (castCell_injective C _ hab)

private lemma degenLastDiagram_map_eq_castCell {n m : ℕ} (f : n ⟶ m) (h : n = m) (a : C.Cell n) :
    C.degenLastDiagram.map f a = castCell C h a := by
  subst h
  have hf : f = 𝟙 n := Subsingleton.elim _ _
  rw [hf, C.degenLastDiagram.map_id]
  rfl

/-- Canonical map `C.Cell n → C.degenLastDiagram.ColimitType`. -/
def ι (n : ℕ) (a : C.Cell n) : C.degenLastDiagram.ColimitType :=
  C.degenLastDiagram.ιColimitType n a

lemma ι_map {n m : ℕ} (f : n ⟶ m) (a : C.Cell n) :
    C.ι m (C.degenLastDiagram.map f a) = C.ι n a :=
  C.degenLastDiagram.ιColimitType_map f a

lemma ι_embedStep (n : ℕ) (a : C.Cell n) :
    C.ι (n + 1) (C.embedStep n a) = C.ι n a := by
  rw [← C.degenLastDiagram_map_succ, C.ι_map]

lemma ι_eq_iff {n m : ℕ} (a : C.Cell n) (b : C.Cell m) :
    C.ι n a = C.ι m b ↔
      ∃ (k : ℕ) (fn : n ⟶ k) (fm : m ⟶ k),
        C.degenLastDiagram.map fn a = C.degenLastDiagram.map fm b :=
  C.degenLastDiagram.ιColimitType_eq_iff_of_isFiltered a b

lemma ι_eq_iff_of_le {n m : ℕ} (a : C.Cell n) (b : C.Cell m) {k : ℕ}
    (fn : n ⟶ k) (fm : m ⟶ k) :
    C.ι n a = C.ι m b ↔ C.degenLastDiagram.map fn a = C.degenLastDiagram.map fm b := by
  constructor
  · intro h
    rw [C.ι_eq_iff] at h
    rcases h with ⟨k', fn', fm', heq⟩
    have h1 : C.degenLastDiagram.map (fn ≫ CategoryTheory.homOfLE (le_max_left k k')) a =
        C.degenLastDiagram.map (fm ≫ CategoryTheory.homOfLE (le_max_left k k')) b := by
      have hk1 : fn ≫ CategoryTheory.homOfLE (le_max_left k k') =
          fn' ≫ CategoryTheory.homOfLE (le_max_right k k') := Subsingleton.elim _ _
      have hk2 : fm ≫ CategoryTheory.homOfLE (le_max_left k k') =
          fm' ≫ CategoryTheory.homOfLE (le_max_right k k') := Subsingleton.elim _ _
      rw [hk1, hk2, C.degenLastDiagram.map_comp, C.degenLastDiagram.map_comp]
      change C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_right k k'))
          (C.degenLastDiagram.map fn' a) =
        C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_right k k'))
          (C.degenLastDiagram.map fm' b)
      exact congrArg (C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_right k k'))) heq
    rw [C.degenLastDiagram.map_comp, C.degenLastDiagram.map_comp] at h1
    change C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left k k'))
        (C.degenLastDiagram.map fn a) =
      C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left k k'))
        (C.degenLastDiagram.map fm b) at h1
    exact C.degenLastDiagram_map_injective _ h1
  · intro heq
    exact C.degenLastDiagram.ιColimitType_eq_of_map_eq_map a b fn fm heq

lemma ι_injective (n : ℕ) : Function.Injective (C.ι n) := by
  intro a b h
  have h0 := (C.ι_eq_iff_of_le a b (𝟙 n) (𝟙 n)).mp h
  rw [C.degenLastDiagram.map_id] at h0
  change a = b at h0
  exact h0

lemma exists_rep_above (x : C.degenLastDiagram.ColimitType) (k₀ : ℕ) :
    ∃ (m : ℕ), k₀ ≤ m ∧ ∃ a : C.Cell m, C.ι m a = x := by
  obtain ⟨n, a, rfl⟩ := C.degenLastDiagram.ιColimitType_jointly_surjective x
  refine ⟨max n k₀, le_max_right n k₀,
    C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left n k₀)) a, ?_⟩
  exact C.ι_map _ a

lemma exists_pair_rep_above (x y : C.degenLastDiagram.ColimitType) (k₀ : ℕ) :
    ∃ (m : ℕ), k₀ ≤ m ∧ ∃ (a b : C.Cell m), C.ι m a = x ∧ C.ι m b = y := by
  obtain ⟨n₁, a₁, rfl⟩ := C.degenLastDiagram.ιColimitType_jointly_surjective x
  obtain ⟨n₂, b₂, rfl⟩ := C.degenLastDiagram.ιColimitType_jointly_surjective y
  let m := max (max n₁ n₂) k₀
  refine ⟨m, le_max_right _ _,
    C.degenLastDiagram.map (CategoryTheory.homOfLE ((le_max_left n₁ n₂).trans (le_max_left _ _)))
      a₁,
    C.degenLastDiagram.map (CategoryTheory.homOfLE ((le_max_right n₁ n₂).trans (le_max_left _ _)))
      b₂,
    C.ι_map _ a₁, C.ι_map _ b₂⟩

private lemma g_eq_of_castCell {X : Type w} {k₀ m₁ m₂ : ℕ}
    (g : ∀ m : ℕ, k₀ ≤ m → C.Cell m → X) (hm₁ : k₀ ≤ m₁) (hm₂ : k₀ ≤ m₂) (h : m₁ = m₂)
    (a : C.Cell m₁) (b : C.Cell m₂) (hab : b = castCell C h a) :
    g m₂ hm₂ b = g m₁ hm₁ a := by
  subst hab h; rfl

private lemma descFrom_step {X : Type w} (k₀ : ℕ) (g : ∀ m : ℕ, k₀ ≤ m → C.Cell m → X)
    (hnat : ∀ {m : ℕ} (hm : k₀ ≤ m) (a : C.Cell m),
      g (m + 1) (by omega) (C.embedStep m a) = g m hm a)
    (m : ℕ) (a : C.Cell m) :
    g (max (m + 1) k₀) (le_max_right (m + 1) k₀)
        (C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left (m + 1) k₀))
          (C.embedStep m a)) =
      g (max m k₀) (le_max_right m k₀)
        (C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left m k₀)) a) := by
  by_cases hlt : m < k₀
  · have heq1 : max m k₀ = k₀ := max_eq_right (Nat.le_of_lt hlt)
    have heq2 : max (m + 1) k₀ = k₀ := max_eq_right hlt
    have hmap : C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left (m + 1) k₀))
          (C.embedStep m a) =
        castCell C (heq1.trans heq2.symm)
          (C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left m k₀)) a) := by
      rw [← C.degenLastDiagram_map_succ]
      change (C.degenLastDiagram.map (CategoryTheory.homOfLE (Nat.le_succ m)) ≫
          C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left (m + 1) k₀))) a = _
      rw [← C.degenLastDiagram.map_comp]
      have hf : CategoryTheory.homOfLE (Nat.le_succ m) ≫
          CategoryTheory.homOfLE (le_max_left (m + 1) k₀) =
          CategoryTheory.homOfLE (le_max_left m k₀) ≫
            CategoryTheory.homOfLE (by rw [heq1, heq2]) := Subsingleton.elim _ _
      rw [hf, C.degenLastDiagram.map_comp]
      change C.degenLastDiagram.map (CategoryTheory.homOfLE (by rw [heq1, heq2]))
          (C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left m k₀)) a) = _
      exact C.degenLastDiagram_map_eq_castCell _ (heq1.trans heq2.symm) _
    exact g_eq_of_castCell C g (le_max_right m k₀) (le_max_right (m + 1) k₀)
      (heq1.trans heq2.symm) _ _ hmap
  · have hge : k₀ ≤ m := Nat.le_of_not_lt hlt
    have heq1 : max m k₀ = m := max_eq_left hge
    have heq2 : max (m + 1) k₀ = m + 1 := max_eq_left (by omega)
    have hL : g (max (m + 1) k₀) (le_max_right (m + 1) k₀)
        (C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left (m + 1) k₀))
          (C.embedStep m a)) =
        g (m + 1) (by omega) (C.embedStep m a) :=
      g_eq_of_castCell C g (by omega) (le_max_right (m + 1) k₀) heq2.symm _ _
        (C.degenLastDiagram_map_eq_castCell _ heq2.symm _)
    have hR : g (max m k₀) (le_max_right m k₀)
        (C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left m k₀)) a) =
        g m hge a :=
      g_eq_of_castCell C g hge (le_max_right m k₀) heq1.symm _ _
        (C.degenLastDiagram_map_eq_castCell _ heq1.symm _)
    rw [hL, hR, hnat hge a]

/-- Descends a natural family of maps defined from level `k₀` onward to `ColimitType`. -/
def descFrom {X : Type w} (k₀ : ℕ) (g : ∀ m : ℕ, k₀ ≤ m → C.Cell m → X)
    (hnat : ∀ {m : ℕ} (hm : k₀ ≤ m) (a : C.Cell m),
      g (m + 1) (by omega) (C.embedStep m a) = g m hm a) :
    C.degenLastDiagram.ColimitType → X :=
  C.degenLastDiagram.descColimitType
    { pt := X
      ι := fun m a ↦
        g (max m k₀) (le_max_right m k₀)
          (C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left m k₀)) a)
      ι_naturality := fun {m₁ m₂} f ↦ by
        funext a
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (CategoryTheory.leOfHom f)
        rw [Subsingleton.elim f (CategoryTheory.homOfLE (Nat.le_add_right m₁ d))]
        clear f
        induction d with
        | zero =>
          have hid : CategoryTheory.homOfLE (Nat.le_add_right m₁ 0) = 𝟙 m₁ :=
            Subsingleton.elim _ _
          change g (max (m₁ + 0) k₀) (le_max_right (m₁ + 0) k₀)
              (C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left (m₁ + 0) k₀))
                (C.degenLastDiagram.map (CategoryTheory.homOfLE (Nat.le_add_right m₁ 0)) a)) =
            g (max m₁ k₀) (le_max_right m₁ k₀)
              (C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left m₁ k₀)) a)
          rw [hid, C.degenLastDiagram.map_id]
          rfl
        | @succ d ih =>
          have hle : m₁ ≤ m₁ + d := Nat.le_add_right m₁ d
          have hstep : m₁ + d ≤ m₁ + (d + 1) := by omega
          have hcomp : CategoryTheory.homOfLE (Nat.le_add_right m₁ (d + 1)) =
              CategoryTheory.homOfLE hle ≫ CategoryTheory.homOfLE hstep := rfl
          have hstep_eq : CategoryTheory.homOfLE hstep =
              CategoryTheory.homOfLE (Nat.le_succ (m₁ + d)) := Subsingleton.elim _ _
          change g (max (m₁ + (d + 1)) k₀) (le_max_right (m₁ + (d + 1)) k₀)
              (C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left (m₁ + (d + 1)) k₀))
                (C.degenLastDiagram.map (CategoryTheory.homOfLE (Nat.le_add_right m₁ (d + 1)))
                  a)) =
            g (max m₁ k₀) (le_max_right m₁ k₀)
              (C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left m₁ k₀)) a)
          rw [hcomp, C.degenLastDiagram.map_comp]
          change g (max (m₁ + (d + 1)) k₀) (le_max_right (m₁ + (d + 1)) k₀)
              (C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left (m₁ + (d + 1)) k₀))
                (C.degenLastDiagram.map (CategoryTheory.homOfLE hstep)
                  (C.degenLastDiagram.map (CategoryTheory.homOfLE hle) a))) = _
          have hst : C.degenLastDiagram.map (CategoryTheory.homOfLE hstep)
                (C.degenLastDiagram.map (CategoryTheory.homOfLE hle) a) =
              C.embedStep (m₁ + d) (C.degenLastDiagram.map (CategoryTheory.homOfLE hle) a) := by
            rw [hstep_eq]
            exact C.degenLastDiagram_map_succ _ _
          refine (congrArg (fun z ↦ g (max (m₁ + (d + 1)) k₀) (le_max_right (m₁ + (d + 1)) k₀)
              (C.degenLastDiagram.map
                (CategoryTheory.homOfLE (le_max_left (m₁ + (d + 1)) k₀)) z)) hst).trans ?_
          exact (descFrom_step C k₀ g hnat (m₁ + d) _).trans ih }

lemma descFrom_ι {X : Type w} (k₀ : ℕ) (g : ∀ m : ℕ, k₀ ≤ m → C.Cell m → X)
    (hnat : ∀ {m : ℕ} (hm : k₀ ≤ m) (a : C.Cell m),
      g (m + 1) (by omega) (C.embedStep m a) = g m hm a)
    {m : ℕ} (hm : k₀ ≤ m) (a : C.Cell m) :
    C.descFrom k₀ g hnat (C.ι m a) = g m hm a := by
  change g (max m k₀) (le_max_right m k₀)
      (C.degenLastDiagram.map (CategoryTheory.homOfLE (le_max_left m k₀)) a) = g m hm a
  exact g_eq_of_castCell C g hm (le_max_right m k₀) (max_eq_left hm).symm _ _
    (C.degenLastDiagram_map_eq_castCell _ (max_eq_left hm).symm _)

end ClassCubOmegaCat

/-- Classical cubical $N$-category $\Ccal = (\Ccal_k)_{k \le N}$. -/
structure ClassCubNCat (N : ℕ) : Type (u + 1) where
  /-- Type of $k$-dimensional cells for $k \le N$. -/
  Cell : ∀ k : ℕ, k ≤ N → Type u
  /-- Face map $\partial_{k+1,i}^\alpha : \Ccal_{k+1} \to \Ccal_k$ for $1 \le i \le k+1 \le N$. -/
  face : ∀ {k : ℕ} (i : ℕ), 1 ≤ i → i ≤ k + 1 → ∀ (hk : k + 1 ≤ N), Bool →
    Cell (k + 1) hk → Cell k (by omega)
  /-- Degeneracy map $\epsilon_{k+1,i} : \Ccal_k \to \Ccal_{k+1}$ for $1 \le i \le k+1 \le N$. -/
  degen : ∀ {k : ℕ} (i : ℕ), 1 ≤ i → i ≤ k + 1 → ∀ (hk : k + 1 ≤ N),
    Cell k (by omega) → Cell (k + 1) hk
  /-- Partial composition $a \star_{k+1,i} b$ for $1 \le i \le k+1 \le N$. -/
  comp : ∀ {k : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 1 ≤ N)
    (a b : Cell (k + 1) hk),
    face i hi1 hik hk true a = face i hi1 hik hk false b → Cell (k + 1) hk
  /-- Lower boundary of a composite. -/
  face_comp_false' : ∀ {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 1 ≤ N)
    {a b : Cell (k + 1) hk} (h : face i hi1 hik hk true a = face i hi1 hik hk false b),
    face i hi1 hik hk false (comp i hi1 hik hk a b h) = face i hi1 hik hk false a
  /-- Upper boundary of a composite. -/
  face_comp_true' : ∀ {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 1 ≤ N)
    {a b : Cell (k + 1) hk} (h : face i hi1 hik hk true a = face i hi1 hik hk false b),
    face i hi1 hik hk true (comp i hi1 hik hk a b h) = face i hi1 hik hk true b
  /-- Associativity of $\star_{k+1,i}$. -/
  comp_assoc' : ∀ {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 1 ≤ N)
    {a b c : Cell (k + 1) hk}
    (hab : face i hi1 hik hk true a = face i hi1 hik hk false b)
    (hbc : face i hi1 hik hk true b = face i hi1 hik hk false c)
    (ha_bc : face i hi1 hik hk true a = face i hi1 hik hk false (comp i hi1 hik hk b c hbc))
    (hab_c : face i hi1 hik hk true (comp i hi1 hik hk a b hab) = face i hi1 hik hk false c),
    comp i hi1 hik hk a (comp i hi1 hik hk b c hbc) ha_bc =
      comp i hi1 hik hk (comp i hi1 hik hk a b hab) c hab_c
  /-- Right unit law. -/
  comp_degen_right' : ∀ {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 1 ≤ N)
    (a : Cell (k + 1) hk)
    (h : face i hi1 hik hk true a =
      face i hi1 hik hk false (degen i hi1 hik hk (face i hi1 hik hk true a))),
    comp i hi1 hik hk a (degen i hi1 hik hk (face i hi1 hik hk true a)) h = a
  /-- Left unit law. -/
  degen_comp_left' : ∀ {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 1 ≤ N)
    (a : Cell (k + 1) hk)
    (h : face i hi1 hik hk true (degen i hi1 hik hk (face i hi1 hik hk false a)) =
      face i hi1 hik hk false a),
    comp i hi1 hik hk (degen i hi1 hik hk (face i hi1 hik hk false a)) a h = a
  /-- Cubical face relation ($i < j$). -/
  face_face' : ∀ {k i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjk : j ≤ k + 2) (hk : k + 2 ≤ N)
    (α β : Bool) (a : Cell (k + 2) hk),
    face i hi1 (by omega) (by omega) α (face j (by omega) hjk hk β a) =
      face (j - 1) (by omega) (by omega) (by omega) β (face i hi1 (by omega) hk α a)
  /-- Face compatibility ($i < j$). -/
  face_comp_lt' : ∀ {k i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjk : j ≤ k + 2) (hk : k + 2 ≤ N)
    (α : Bool) {a b : Cell (k + 2) hk}
    (h : face j (by omega) hjk hk true a = face j (by omega) hjk hk false b)
    (h' : face (j - 1) (by omega) (by omega) (by omega) true (face i hi1 (by omega) hk α a) =
      face (j - 1) (by omega) (by omega) (by omega) false (face i hi1 (by omega) hk α b)),
    face i hi1 (by omega) hk α (comp j (by omega) hjk hk a b h) =
      comp (j - 1) (by omega) (by omega) (by omega)
        (face i hi1 (by omega) hk α a) (face i hi1 (by omega) hk α b) h'
  /-- Face compatibility ($j < i$). -/
  face_comp_gt' : ∀ {k i j : ℕ} (hj1 : 1 ≤ j) (hji : j < i) (hik : i ≤ k + 2) (hk : k + 2 ≤ N)
    (α : Bool) {a b : Cell (k + 2) hk}
    (h : face j hj1 (by omega) hk true a = face j hj1 (by omega) hk false b)
    (h' : face j hj1 (by omega) (by omega) true (face i (by omega) hik hk α a) =
      face j hj1 (by omega) (by omega) false (face i (by omega) hik hk α b)),
    face i (by omega) hik hk α (comp j hj1 (by omega) hk a b h) =
      comp j hj1 (by omega) (by omega)
        (face i (by omega) hik hk α a) (face i (by omega) hik hk α b) h'
  /-- Interchange law for $i \neq j$. -/
  interchange' : ∀ {k i j : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1)
    (hj1 : 1 ≤ j) (hjk : j ≤ k + 1) (hk : k + 1 ≤ N) (_hij : i ≠ j) {a b c d : Cell (k + 1) hk}
    (hab : face i hi1 hik hk true a = face i hi1 hik hk false b)
    (hcd : face i hi1 hik hk true c = face i hi1 hik hk false d)
    (hac : face j hj1 hjk hk true a = face j hj1 hjk hk false c)
    (hbd : face j hj1 hjk hk true b = face j hj1 hjk hk false d)
    (h_lhs : face j hj1 hjk hk true (comp i hi1 hik hk a b hab) =
      face j hj1 hjk hk false (comp i hi1 hik hk c d hcd))
    (h_rhs : face i hi1 hik hk true (comp j hj1 hjk hk a c hac) =
      face i hi1 hik hk false (comp j hj1 hjk hk b d hbd)),
    comp j hj1 hjk hk (comp i hi1 hik hk a b hab) (comp i hi1 hik hk c d hcd) h_lhs =
      comp i hi1 hik hk (comp j hj1 hjk hk a c hac) (comp j hj1 hjk hk b d hbd) h_rhs
  /-- Face-degeneracy relation ($i < j$). -/
  face_degen_lt' : ∀ {k i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjk : j ≤ k + 2) (hk : k + 2 ≤ N)
    (α : Bool) (a : Cell (k + 1) (by omega)),
    face i hi1 (by omega) hk α (degen j (by omega) hjk hk a) =
      degen (j - 1) (by omega) (by omega) (by omega) (face i hi1 (by omega) (by omega) α a)
  /-- Face-degeneracy identity ($i = j$). -/
  face_degen_eq' : ∀ {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 1 ≤ N)
    (α : Bool) (a : Cell k (by omega)),
    face i hi1 hik hk α (degen i hi1 hik hk a) = a
  /-- Face-degeneracy relation ($j < i$). -/
  face_degen_gt' : ∀ {k i j : ℕ} (hj1 : 1 ≤ j) (hji : j < i) (hik : i ≤ k + 2) (hk : k + 2 ≤ N)
    (α : Bool) (a : Cell (k + 1) (by omega)),
    face i (by omega) hik hk α (degen j hj1 (by omega) hk a) =
      degen j hj1 (by omega) (by omega) (face (i - 1) (by omega) (by omega) (by omega) α a)
  /-- Degeneracy distributes over composition ($i \le j$). -/
  degen_comp_le' : ∀ {k i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k + 1) (hk : k + 2 ≤ N)
    {a b : Cell (k + 1) (by omega)}
    (h : face j (by omega) hjk (by omega) true a = face j (by omega) hjk (by omega) false b)
    (h' : face (j + 1) (by omega) (by omega) hk true (degen i hi1 (by omega) hk a) =
      face (j + 1) (by omega) (by omega) hk false (degen i hi1 (by omega) hk b)),
    degen i hi1 (by omega) hk (comp j (by omega) hjk (by omega) a b h) =
      comp (j + 1) (by omega) (by omega) hk (degen i hi1 (by omega) hk a)
        (degen i hi1 (by omega) hk b) h'
  /-- Degeneracy distributes over composition ($j < i$). -/
  degen_comp_gt' : ∀ {k i j : ℕ} (hj1 : 1 ≤ j) (hji : j < i) (hik : i ≤ k + 2) (hk : k + 2 ≤ N)
    {a b : Cell (k + 1) (by omega)}
    (h : face j hj1 (by omega) (by omega) true a = face j hj1 (by omega) (by omega) false b)
    (h' : face j hj1 (by omega) hk true (degen i (by omega) hik hk a) =
      face j hj1 (by omega) hk false (degen i (by omega) hik hk b)),
    degen i (by omega) hik hk (comp j hj1 (by omega) (by omega) a b h) =
      comp j hj1 (by omega) hk (degen i (by omega) hik hk a) (degen i (by omega) hik hk b) h'
  /-- Cubical degeneracy relation ($i \le j$). -/
  degen_degen' : ∀ {k i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k + 1) (hk : k + 2 ≤ N)
    (a : Cell k (by omega)),
    degen i hi1 (by omega) hk (degen j (by omega) hjk (by omega) a) =
      degen (j + 1) (by omega) (by omega) hk (degen i hi1 (by omega) (by omega) a)

namespace ClassCubNCat

/-- Morphism of classical cubical $N$-categories. -/
@[ext]
structure Morphism {N : ℕ} (C : ClassCubNCat.{u} N) (D : ClassCubNCat.{v} N) where
  /-- Component map on $k$-cells for $k \le N$. -/
  mapCell : ∀ (k : ℕ) (hk : k ≤ N), C.Cell k hk → D.Cell k hk
  /-- Preservation of face maps. -/
  map_face' : ∀ {k : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 1 ≤ N)
    (α : Bool) (a : C.Cell (k + 1) hk),
    mapCell k (by omega) (C.face i hi1 hik hk α a) =
      D.face i hi1 hik hk α (mapCell (k + 1) hk a)
  /-- Preservation of degeneracy maps. -/
  map_degen' : ∀ {k : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 1 ≤ N)
    (a : C.Cell k (by omega)),
    mapCell (k + 1) hk (C.degen i hi1 hik hk a) =
      D.degen i hi1 hik hk (mapCell k (by omega) a)
  /-- Preservation of partial composition. -/
  map_comp' : ∀ {k : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 1 ≤ N)
    {a b : C.Cell (k + 1) hk}
    (h : C.face i hi1 hik hk true a = C.face i hi1 hik hk false b)
    (h' : D.face i hi1 hik hk true (mapCell (k + 1) hk a) =
      D.face i hi1 hik hk false (mapCell (k + 1) hk b)),
    mapCell (k + 1) hk (C.comp i hi1 hik hk a b h) =
      D.comp i hi1 hik hk (mapCell (k + 1) hk a) (mapCell (k + 1) hk b) h'

instance (N : ℕ) : CategoryTheory.Category (ClassCubNCat.{u} N) where
  Hom C D := Morphism C D
  id C :=
    { mapCell := fun _ _ x ↦ x
      map_face' := fun _ _ _ _ _ _ ↦ rfl
      map_degen' := fun _ _ _ _ _ ↦ rfl
      map_comp' := @fun _ _ _ _ _ _ _ _ _ ↦ rfl }
  comp {C D E} F G :=
    { mapCell := fun k hk x ↦ G.mapCell k hk (F.mapCell k hk x)
      map_face' := fun i hi1 hik hk α a ↦ by rw [F.map_face', G.map_face']
      map_degen' := fun i hi1 hik hk a ↦ by rw [F.map_degen', G.map_degen']
      map_comp' := @fun _ i hi1 hik hk a b h h' ↦ by
        have hD : D.face i hi1 hik hk true (F.mapCell _ hk a) =
            D.face i hi1 hik hk false (F.mapCell _ hk b) := by
          rw [← F.map_face', ← F.map_face', h]
        rw [F.map_comp' i hi1 hik hk h hD, G.map_comp' i hi1 hik hk hD h'] }
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Truncates a classical cubical $N$-category to an $M$-category for $M \le N$. -/
def truncNCat {M N : ℕ} (hMN : M ≤ N) : ClassCubNCat.{u} N ⥤ ClassCubNCat.{u} M where
  obj C :=
    { Cell := fun k hk ↦ C.Cell k (hk.trans hMN)
      face := fun i hi1 hik hk ↦ C.face i hi1 hik (hk.trans hMN)
      degen := fun i hi1 hik hk ↦ C.degen i hi1 hik (hk.trans hMN)
      comp := fun i hi1 hik hk ↦ C.comp i hi1 hik (hk.trans hMN)
      face_comp_false' := fun hi1 hik hk ↦ C.face_comp_false' hi1 hik (hk.trans hMN)
      face_comp_true' := fun hi1 hik hk ↦ C.face_comp_true' hi1 hik (hk.trans hMN)
      comp_assoc' := fun hi1 hik hk ↦ C.comp_assoc' hi1 hik (hk.trans hMN)
      comp_degen_right' := fun hi1 hik hk ↦ C.comp_degen_right' hi1 hik (hk.trans hMN)
      degen_comp_left' := fun hi1 hik hk ↦ C.degen_comp_left' hi1 hik (hk.trans hMN)
      face_face' := fun hi1 hij hjk hk ↦ C.face_face' hi1 hij hjk (hk.trans hMN)
      face_comp_lt' := fun hi1 hij hjk hk ↦ C.face_comp_lt' hi1 hij hjk (hk.trans hMN)
      face_comp_gt' := fun hj1 hji hik hk ↦ C.face_comp_gt' hj1 hji hik (hk.trans hMN)
      interchange' := fun hi1 hik hj1 hjk hk ↦ C.interchange' hi1 hik hj1 hjk (hk.trans hMN)
      face_degen_lt' := fun hi1 hij hjk hk ↦ C.face_degen_lt' hi1 hij hjk (hk.trans hMN)
      face_degen_eq' := fun hi1 hik hk ↦ C.face_degen_eq' hi1 hik (hk.trans hMN)
      face_degen_gt' := fun hj1 hji hik hk ↦ C.face_degen_gt' hj1 hji hik (hk.trans hMN)
      degen_comp_le' := fun hi1 hij hjk hk ↦ C.degen_comp_le' hi1 hij hjk (hk.trans hMN)
      degen_comp_gt' := fun hj1 hji hik hk ↦ C.degen_comp_gt' hj1 hji hik (hk.trans hMN)
      degen_degen' := fun hi1 hij hjk hk ↦ C.degen_degen' hi1 hij hjk (hk.trans hMN) }
  map F :=
    { mapCell := fun k hk ↦ F.mapCell k (hk.trans hMN)
      map_face' := fun i hi1 hik hk ↦ F.map_face' i hi1 hik (hk.trans hMN)
      map_degen' := fun i hi1 hik hk ↦ F.map_degen' i hi1 hik (hk.trans hMN)
      map_comp' := fun i hi1 hik hk ↦ F.map_comp' i hi1 hik (hk.trans hMN) }

/-- Truncates a classical cubical $\omega$-category to an $M$-category. -/
def truncOmegaCat (M : ℕ) : ClassCubOmegaCat.{u} ⥤ ClassCubNCat.{u} M where
  obj C :=
    { Cell := fun k _ ↦ C.Cell k
      face := fun i hi1 hik _ ↦ C.face i hi1 hik
      degen := fun i hi1 hik _ ↦ C.degen i hi1 hik
      comp := fun i hi1 hik _ ↦ C.comp i hi1 hik
      face_comp_false' := fun hi1 hik _ ↦ C.face_comp_false' hi1 hik
      face_comp_true' := fun hi1 hik _ ↦ C.face_comp_true' hi1 hik
      comp_assoc' := fun hi1 hik _ ↦ C.comp_assoc' hi1 hik
      comp_degen_right' := fun hi1 hik _ ↦ C.comp_degen_right' hi1 hik
      degen_comp_left' := fun hi1 hik _ ↦ C.degen_comp_left' hi1 hik
      face_face' := fun hi1 hij hjk _ ↦ C.face_face' hi1 hij hjk
      face_comp_lt' := fun hi1 hij hjk _ ↦ C.face_comp_lt' hi1 hij hjk
      face_comp_gt' := fun hj1 hji hik _ ↦ C.face_comp_gt' hj1 hji hik
      interchange' := fun hi1 hik hj1 hjk _ ↦ C.interchange' hi1 hik hj1 hjk
      face_degen_lt' := fun hi1 hij hjk _ ↦ C.face_degen_lt' hi1 hij hjk
      face_degen_eq' := fun hi1 hik _ ↦ C.face_degen_eq' hi1 hik
      face_degen_gt' := fun hj1 hji hik _ ↦ C.face_degen_gt' hj1 hji hik
      degen_comp_le' := fun hi1 hij hjk _ ↦ C.degen_comp_le' hi1 hij hjk
      degen_comp_gt' := fun hj1 hji hik _ ↦ C.degen_comp_gt' hj1 hji hik
      degen_degen' := fun hi1 hij hjk _ ↦ C.degen_degen' hi1 hij hjk }
  map F :=
    { mapCell := fun k _ ↦ F.mapCell k
      map_face' := fun i hi1 hik _ ↦ F.map_face' i hi1 hik
      map_degen' := fun i hi1 hik _ ↦ F.map_degen' i hi1 hik
      map_comp' := fun i hi1 hik _ ↦ F.map_comp' i hi1 hik }

end ClassCubNCat

end Papers.arxiv_2401_10553
