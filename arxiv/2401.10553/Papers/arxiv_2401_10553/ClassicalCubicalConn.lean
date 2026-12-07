module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Malbos, Tanguy Massacrier, Georg
   Struth, "Single-set cubical categories and their formalisation with a proof assistant
   (extended version)", arXiv:2401.10553 (v3), https://arxiv.org/abs/2401.10553. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Basic
public import Papers.arxiv_2401_10553.ClassicalCubical

/-!
# Classical Cubical Categories with Connections and Inverses

This module formalizes classical cubical $\omega$-categories and $N$-categories with connections
and $R_{n,i}$-inverses (`arXiv:2401.10553v3`, Section 3.1):

1. **Connections**: `ClassCubOmegaConnCatBase` isolates the connection axioms other than
   associativity ($i = j, \alpha = \beta$), while `ClassCubOmegaConnCat` and `ClassCubNConnCat`
   bundle full classical cubical categories with connections and their morphisms.
2. **Inverses and $(\omega,p)$ / $(N,p)$-categories**: `ClassCubOmegaConnCatBase.IsRiInv`,
   uniqueness of $R_{n,i}$-inverses (`riInv_unique`), `HasRiInvShell`, `IsOmegaPCat`,
   `ClassCubOmegaInvCat`, `ClassCubNConnCat.IsNPCat`, and `ClassCubNInvCat`.
3. **Truncation functors**: `truncNConnCat`, `truncOmegaConnCat`, `truncNInvCat`, and
   `truncOmegaInvCat`.

## Main declarations

- `ClassCubOmegaConnCatBase`, `ClassCubOmegaConnCat`, `ClassCubNConnCat`
- `ClassCubOmegaConnCatBase.IsRiInv`, `ClassCubOmegaConnCatBase.riInv_unique`
- `ClassCubOmegaConnCatBase.HasRiInvShell`, `ClassCubOmegaConnCatBase.IsOmegaPCat`
- `ClassCubOmegaInvCat`, `ClassCubNConnCat.IsNPCat`, `ClassCubNInvCat`

## Source correspondence

Compiled source `formal_arXiv_ExtendedVersion_V1.tex`
(`arXiv:2401.10553v3`, Section 3.1 `\label{SS:CubicalCategories}`):

- `\label{SSS:DefClassCubCatConn}`: `ClassCubOmegaConnCat`, `ClassCubNConnCat`.
- `\label{SS:DefGrpdCubCat}`: `ClassCubOmegaConnCatBase.IsRiInv`, `riInv_unique`,
  `HasRiInvShell`, `IsOmegaPCat`, `ClassCubOmegaInvCat`, `ClassCubNConnCat.IsNPCat`,
  `ClassCubNInvCat`.

## Formalization Notes

None (see `ClassicalCubical.lean` for the $i \neq j$ interchange hypothesis and
`ErrataWitnesses.lean` for why the $i = j$ connection associativity axiom separated here in
`ClassCubOmegaConnCatBase` corresponds to the missing single-set 3-connection axiom).
-/

@[expose] public section

namespace Papers.arxiv_2401_10553

open CategoryTheory

universe u v w

/-- Classical cubical $\omega$-category with connection maps $\Gamma_{n+2,i}^\alpha$ satisfying all
axioms of `SSS:DefClassCubCatConn` except the $i = j$ case of (v) (isolated to exhibit
why the single-set 3-connection associativity axiom is independent). -/
structure ClassCubOmegaConnCatBase extends ClassCubOmegaCat.{u} where
  /-- Connection map $\Gamma_{n+2,i}^\alpha : \Ccal_{n+1} \to \Ccal_{n+2}$ ($1 \le i < n + 2$). -/
  conn : ∀ {n : ℕ} (i : ℕ), 1 ≤ i → i ≤ n + 1 → Bool → Cell (n + 1) → Cell (n + 2)
  /-- Face of connection ($i < j$): $\partial_{n+3,i}^\alpha \Gamma_{n+3,j}^\beta =
  \Gamma_{n+2,j-1}^\beta \partial_{n+2,i}^\alpha$. -/
  face_conn_lt' : ∀ {n i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n + 2)
    (α β : Bool) (a : Cell (n + 2)),
    face i hi1 (by omega) α (conn j (by omega) hjn β a) =
      conn (j - 1) (by omega) (by omega) β (face i hi1 (by omega) α a)
  /-- Diagonal face of connection ($k = j$): $\partial_{n+2,j}^\alpha \Gamma_{n+2,j}^\alpha =
  \mathrm{id}$. -/
  face_conn_self' : ∀ {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    (α : Bool) (a : Cell (n + 1)),
    face j hj1 (by omega) α (conn j hj1 hjn α a) = a
  /-- Shifted diagonal face of connection ($k = j+1$):
  $\partial_{n+2,j+1}^\alpha \Gamma_{n+2,j}^\alpha = \mathrm{id}$. -/
  face_conn_succ' : ∀ {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    (α : Bool) (a : Cell (n + 1)),
    face (j + 1) (by omega) (by omega) α (conn j hj1 hjn α a) = a
  /-- Opposite diagonal face ($k = j$): $\partial_{n+2,j}^{-\alpha}\Gamma_{n+2,j}^\alpha =
  \epsilon_{n+1,j}\partial_{n+1,j}^{-\alpha}$. -/
  face_conn_opp_self' : ∀ {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    (α : Bool) (a : Cell (n + 1)),
    face j hj1 (by omega) (!α) (conn j hj1 hjn α a) =
      degen j hj1 hjn (face j hj1 hjn (!α) a)
  /-- Opposite shifted face ($k = j+1$):
  $\partial_{n+2,j+1}^{-\alpha}\Gamma_{n+2,j}^\alpha =
  \epsilon_{n+1,j}\partial_{n+1,j}^{-\alpha}$. -/
  face_conn_opp_succ' : ∀ {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1)
    (α : Bool) (a : Cell (n + 1)),
    face (j + 1) (by omega) (by omega) (!α) (conn j hj1 hjn α a) =
      degen j hj1 hjn (face j hj1 hjn (!α) a)
  /-- Face of connection ($i > j + 1$): $\partial_{n+3,i}^\alpha \Gamma_{n+3,j}^\beta =
  \Gamma_{n+2,j}^\beta \partial_{n+2,i-1}^\alpha$. -/
  face_conn_gt' : ∀ {n i j : ℕ} (hj1 : 1 ≤ j) (hji : j + 1 < i) (hin : i ≤ n + 3)
    (α β : Bool) (a : Cell (n + 2)),
    face i (by omega) hin α (conn j hj1 (by omega) β a) =
      conn j hj1 (by omega) β (face (i - 1) (by omega) (by omega) α a)
  /-- Connection preserves composition ($i < j$). -/
  conn_comp_lt' : ∀ {n i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n + 1)
    (α : Bool) {a b : Cell (n + 1)}
    (h : face j (by omega) hjn true a = face j (by omega) hjn false b)
    (h' : face (j + 1) (by omega) (by omega) true (conn i hi1 (by omega) α a) =
      face (j + 1) (by omega) (by omega) false (conn i hi1 (by omega) α b)),
    conn i hi1 (by omega) α (comp j (by omega) hjn a b h) =
      comp (j + 1) (by omega) (by omega) (conn i hi1 (by omega) α a)
        (conn i hi1 (by omega) α b) h'
  /-- Negative corner axiom ($i = j, \alpha = -$). -/
  conn_comp_false' : ∀ {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    {a b : Cell (n + 1)} (h : face i hi1 hin true a = face i hi1 hin false b)
    (h1 : face i hi1 (by omega) true (conn i hi1 hin false a) =
      face i hi1 (by omega) false (degen (i + 1) (by omega) (by omega) b))
    (h2 : face i hi1 (by omega) true (degen i hi1 (by omega) b) =
      face i hi1 (by omega) false (conn i hi1 hin false b))
    (h3 : face (i + 1) (by omega) (by omega) true
        (comp i hi1 (by omega) (conn i hi1 hin false a)
          (degen (i + 1) (by omega) (by omega) b) h1) =
      face (i + 1) (by omega) (by omega) false
        (comp i hi1 (by omega) (degen i hi1 (by omega) b) (conn i hi1 hin false b) h2)),
    conn i hi1 hin false (comp i hi1 hin a b h) =
      comp (i + 1) (by omega) (by omega)
        (comp i hi1 (by omega) (conn i hi1 hin false a)
          (degen (i + 1) (by omega) (by omega) b) h1)
        (comp i hi1 (by omega) (degen i hi1 (by omega) b) (conn i hi1 hin false b) h2) h3
  /-- Positive corner axiom ($i = j, \alpha = +$). -/
  conn_comp_true' : ∀ {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1)
    {a b : Cell (n + 1)} (h : face i hi1 hin true a = face i hi1 hin false b)
    (h1 : face i hi1 (by omega) true (conn i hi1 hin true a) =
      face i hi1 (by omega) false (degen i hi1 (by omega) a))
    (h2 : face i hi1 (by omega) true (degen (i + 1) (by omega) (by omega) a) =
      face i hi1 (by omega) false (conn i hi1 hin true b))
    (h3 : face (i + 1) (by omega) (by omega) true
        (comp i hi1 (by omega) (conn i hi1 hin true a) (degen i hi1 (by omega) a) h1) =
      face (i + 1) (by omega) (by omega) false
        (comp i hi1 (by omega) (degen (i + 1) (by omega) (by omega) a)
          (conn i hi1 hin true b) h2)),
    conn i hi1 hin true (comp i hi1 hin a b h) =
      comp (i + 1) (by omega) (by omega)
        (comp i hi1 (by omega) (conn i hi1 hin true a) (degen i hi1 (by omega) a) h1)
        (comp i hi1 (by omega) (degen (i + 1) (by omega) (by omega) a)
          (conn i hi1 hin true b) h2) h3
  /-- Connection preserves composition ($j < i$). -/
  conn_comp_gt' : ∀ {n i j : ℕ} (hj1 : 1 ≤ j) (hji : j < i) (hin : i ≤ n + 1)
    (α : Bool) {a b : Cell (n + 1)}
    (h : face j hj1 (by omega) true a = face j hj1 (by omega) false b)
    (h' : face j hj1 (by omega) true (conn i (by omega) hin α a) =
      face j hj1 (by omega) false (conn i (by omega) hin α b)),
    conn i (by omega) hin α (comp j hj1 (by omega) a b h) =
      comp j hj1 (by omega) (conn i (by omega) hin α a) (conn i (by omega) hin α b) h'
  /-- First zigzag law: $\Gamma_{n+2,i}^+ a \star_{n+2,i} \Gamma_{n+2,i}^- a =
  \epsilon_{n+2,i+1} a$. -/
  conn_zigzag_self' : ∀ {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (a : Cell (n + 1))
    (h : face i hi1 (by omega) true (conn i hi1 hin true a) =
      face i hi1 (by omega) false (conn i hi1 hin false a)),
    comp i hi1 (by omega) (conn i hi1 hin true a) (conn i hi1 hin false a) h =
      degen (i + 1) (by omega) (by omega) a
  /-- Second zigzag law: $\Gamma_{n+2,i}^+ a \star_{n+2,i+1} \Gamma_{n+2,i}^- a =
  \epsilon_{n+2,i} a$. -/
  conn_zigzag_succ' : ∀ {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (a : Cell (n + 1))
    (h : face (i + 1) (by omega) (by omega) true (conn i hi1 hin true a) =
      face (i + 1) (by omega) (by omega) false (conn i hi1 hin false a)),
    comp (i + 1) (by omega) (by omega) (conn i hi1 hin true a) (conn i hi1 hin false a) h =
      degen i hi1 (by omega) a
  /-- Connection-degeneracy relation ($i < j$). -/
  conn_degen_lt' : ∀ {n i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n + 2)
    (α : Bool) (a : Cell (n + 1)),
    conn i hi1 (by omega) α (degen j (by omega) hjn a) =
      degen (j + 1) (by omega) (by omega) (conn i hi1 (by omega) α a)
  /-- Connection-degeneracy relation ($i = j$). -/
  conn_degen_eq' : ∀ {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (α : Bool) (a : Cell n),
    conn i hi1 hin α (degen i hi1 hin a) =
      degen i hi1 (by omega) (degen i hi1 hin a)
  /-- Connection-degeneracy relation ($j < i$). -/
  conn_degen_gt' : ∀ {n i j : ℕ} (hj1 : 1 ≤ j) (hji : j < i) (hin : i ≤ n + 2)
    (α : Bool) (a : Cell (n + 1)),
    conn i (by omega) hin α (degen j hj1 (by omega) a) =
      degen j hj1 (by omega) (conn (i - 1) (by omega) (by omega) α a)
  /-- Connection-connection braiding ($i < j$). -/
  conn_conn_lt' : ∀ {n i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n + 1)
    (α β : Bool) (a : Cell (n + 1)),
    conn i hi1 (by omega) α (conn j (by omega) hjn β a) =
      conn (j + 1) (by omega) (by omega) β (conn i hi1 (by omega) α a)

/-- Full classical cubical $\omega$-category with connections (`SSS:DefClassCubCatConn`). -/
structure ClassCubOmegaConnCat extends ClassCubOmegaConnCatBase.{u} where
  /-- Connection associativity ($i = j, \alpha = \beta$):
  $\Gamma_{n+3,i}^\alpha \Gamma_{n+2,i}^\alpha =
  \Gamma_{n+3,i+1}^\alpha \Gamma_{n+2,i}^\alpha$. -/
  conn_conn_eq' : ∀ {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (α : Bool) (a : Cell (n + 1)),
    conn i hi1 (by omega) α (conn i hi1 hin α a) =
      conn (i + 1) (by omega) (by omega) α (conn i hi1 hin α a)

namespace ClassCubOmegaConnCatBase

variable (C : ClassCubOmegaConnCatBase.{u})

/-- Predicate asserting that `b` is a two-sided $R_{n+1,i}$-inverse of `a`. -/
def IsRiInvPair {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (a b : C.Cell (n + 1)) : Prop :=
  ∃ (hab : C.face i hi1 hin true a = C.face i hi1 hin false b)
    (hba : C.face i hi1 hin true b = C.face i hi1 hin false a),
    C.comp i hi1 hin a b hab = C.degen i hi1 hin (C.face i hi1 hin false a) ∧
    C.comp i hi1 hin b a hba = C.degen i hi1 hin (C.face i hi1 hin true a)

/-- A cell `a : C.Cell (n + 1)` is $R_{n+1,i}$-invertible if it has a two-sided inverse
wrt $\star_{n+1,i}$. -/
def IsRiInv {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (a : C.Cell (n + 1)) : Prop :=
  ∃ b : C.Cell (n + 1), C.IsRiInvPair hi1 hin a b

/-- Uniqueness of $R_{n+1,i}$-inverses in a classical cubical category. -/
lemma riInv_unique {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) {a b₁ b₂ : C.Cell (n + 1)}
    (hb1 : C.IsRiInvPair hi1 hin a b₁) (hb2 : C.IsRiInvPair hi1 hin a b₂) :
    b₁ = b₂ := by
  rcases hb1 with ⟨hab₁, hba₁, _, hleft₁⟩
  rcases hb2 with ⟨hab₂, _, hright₂, _⟩
  calc
    b₁ = C.comp i hi1 hin b₁ (C.degen i hi1 hin (C.face i hi1 hin true b₁))
        (by simp) := (C.toClassCubOmegaCat.comp_degen_right hi1 hin b₁).symm
    _ = C.comp i hi1 hin b₁ (C.degen i hi1 hin (C.face i hi1 hin false a))
        (by rw [hba₁]; simp) := by
      exact C.toClassCubOmegaCat.comp_congr_cells hi1 hin rfl (by rw [hba₁]) _ _
    _ = C.comp i hi1 hin b₁ (C.comp i hi1 hin a b₂ hab₂)
        (by rw [hright₂, hba₁]; simp) := by
      exact C.toClassCubOmegaCat.comp_congr_cells hi1 hin rfl hright₂.symm _ _
    _ = C.comp i hi1 hin (C.comp i hi1 hin b₁ a hba₁) b₂ (by rw [hleft₁]; simp [hab₂]) :=
      C.toClassCubOmegaCat.comp_assoc hi1 hin hba₁ hab₂
    _ = C.comp i hi1 hin (C.degen i hi1 hin (C.face i hi1 hin true a)) b₂
        (by simp [hab₂]) := by
      exact C.toClassCubOmegaCat.comp_congr_cells hi1 hin hleft₁ rfl _ _
    _ = C.comp i hi1 hin (C.degen i hi1 hin (C.face i hi1 hin false b₂)) b₂
        (by simp) := by
      exact C.toClassCubOmegaCat.comp_congr_cells hi1 hin (by rw [hab₂]) rfl _ _
    _ = b₂ := C.toClassCubOmegaCat.degen_comp_left hi1 hin b₂

/-- Shell invertibility (`SS:DefGrpdCubCat`): `a : C.Cell (n + 2)` has an
$R_{n+1,i}$-invertible shell if all faces $\partial_{n+2,j}^\alpha a$ ($j \neq i$) are invertible
in the shifted direction ($i-1$ if $j < i$, $i$ if $j > i$). -/
def HasRiInvShell {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 2) (a : C.Cell (n + 2)) : Prop :=
  (∀ (j : ℕ) (hj1 : 1 ≤ j) (hji : j < i) (α : Bool),
    C.IsRiInv (n := n) (i := i - 1) (by omega) (by omega)
      (C.face j hj1 (by omega) α a)) ∧
  (∀ (j : ℕ) (hji : i < j) (hjn : j ≤ n + 2) (α : Bool),
    C.IsRiInv (n := n) (i := i) hi1 (by omega)
      (C.face j (by omega) hjn α a))

/-- Property of being a classical cubical $(\omega, p)$-category: for every $m > p$ and
$1 \le i \le m$, every $m$-cell with an invertible $(m-1)$-shell is $R_{m,i}$-invertible.
Note that for $m = 1$ ($p = 0$), the $0$-shell condition is vacuously satisfied. -/
def IsOmegaPCat (p : ℕ) : Prop :=
  (∀ (_h0 : 0 = p) (a : C.Cell 1), C.IsRiInv (n := 0) (i := 1) (le_refl _) (le_refl _) a) ∧
  (∀ (n : ℕ), p < n + 2 → ∀ (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 2) (a : C.Cell (n + 2)),
    C.HasRiInvShell hi1 hin a → C.IsRiInv hi1 hin a)

end ClassCubOmegaConnCatBase

namespace ClassCubOmegaConnCat

/-- Morphism of classical cubical $\omega$-categories with connections. -/
@[ext]
structure Morphism (C : ClassCubOmegaConnCat.{u}) (D : ClassCubOmegaConnCat.{v})
    extends C.toClassCubOmegaCat.Morphism D.toClassCubOmegaCat where
  /-- Preservation of connection maps: $F_{n+2}\Gamma_{n+2,i}^\alpha =
  \Gamma_{n+2,i}^\alpha F_{n+1}$. -/
  map_conn' : ∀ {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (α : Bool) (a : C.Cell (n + 1)),
    mapCell (n + 2) (C.conn i hi1 hin α a) = D.conn i hi1 hin α (mapCell (n + 1) a)

namespace Morphism

/-- Preservation of connection maps by a morphism of cubical $\omega$-categories. -/
lemma map_conn {C : ClassCubOmegaConnCat.{u}} {D : ClassCubOmegaConnCat.{v}}
    (F : Morphism C D) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (α : Bool)
    (a : C.Cell (n + 1)) :
    F.mapCell (n + 2) (C.conn i hi1 hin α a) = D.conn i hi1 hin α (F.mapCell (n + 1) a) :=
  F.map_conn' i hi1 hin α a

/-- Identity morphism on a classical cubical $\omega$-category with connections. -/
def id (C : ClassCubOmegaConnCat.{u}) : Morphism C C where
  toMorphism := ClassCubOmegaCat.Morphism.id C.toClassCubOmegaCat
  map_conn' := fun _ _ _ _ _ ↦ rfl

/-- Composition of morphisms of classical cubical $\omega$-categories with connections. -/
def comp {C : ClassCubOmegaConnCat.{u}} {D : ClassCubOmegaConnCat.{v}}
    {E : ClassCubOmegaConnCat.{w}} (G : Morphism D E) (F : Morphism C D) : Morphism C E where
  toMorphism := ClassCubOmegaCat.Morphism.comp G.toMorphism F.toMorphism
  map_conn' := fun i hi1 hin α a ↦ by
    change G.mapCell _ (F.mapCell _ (C.conn i hi1 hin α a)) =
      E.conn i hi1 hin α (G.mapCell _ (F.mapCell _ a))
    rw [F.map_conn', G.map_conn']

end Morphism

instance : CategoryTheory.Category ClassCubOmegaConnCat.{u} where
  Hom C D := Morphism C D
  id C := Morphism.id C
  comp F G := Morphism.comp G F
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

end ClassCubOmegaConnCat

/-- Category $\mathrm{Cub}_{(\omega,p)}^\Gamma$ of classical cubical $(\omega, p)$-categories. -/
@[ext]
structure ClassCubOmegaInvCat (p : ℕ) extends ClassCubOmegaConnCat.{u} where
  /-- Every cell of dimension $> p$ with an invertible shell is invertible. -/
  isOmegaP : toClassCubOmegaConnCatBase.IsOmegaPCat p

instance (p : ℕ) : CategoryTheory.Category (ClassCubOmegaInvCat.{u} p) where
  Hom C D := ClassCubOmegaConnCat.Morphism C.toClassCubOmegaConnCat D.toClassCubOmegaConnCat
  id C := ClassCubOmegaConnCat.Morphism.id C.toClassCubOmegaConnCat
  comp F G := ClassCubOmegaConnCat.Morphism.comp G F
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Classical cubical $N$-category with connections. -/
structure ClassCubNConnCat (N : ℕ) extends ClassCubNCat.{u} N where
  /-- Connection map $\Gamma_{k+2,i}^\alpha : \Ccal_{k+1} \to \Ccal_{k+2}$ for $k + 2 \le N$. -/
  conn : ∀ {k : ℕ} (i : ℕ), 1 ≤ i → i ≤ k + 1 → ∀ (hk : k + 2 ≤ N), Bool →
    Cell (k + 1) (by omega) → Cell (k + 2) hk
  /-- Face of connection ($i < j$). -/
  face_conn_lt' : ∀ {k i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjk : j ≤ k + 2) (hk : k + 3 ≤ N)
    (α β : Bool) (a : Cell (k + 2) (by omega)),
    face i hi1 (by omega) hk α (conn j (by omega) hjk hk β a) =
      conn (j - 1) (by omega) (by omega) (by omega) β (face i hi1 (by omega) (by omega) α a)
  /-- Diagonal face of connection ($k = j$). -/
  face_conn_self' : ∀ {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k + 1) (hk : k + 2 ≤ N)
    (α : Bool) (a : Cell (k + 1) (by omega)),
    face j hj1 (by omega) hk α (conn j hj1 hjk hk α a) = a
  /-- Shifted diagonal face of connection ($k = j + 1$). -/
  face_conn_succ' : ∀ {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k + 1) (hk : k + 2 ≤ N)
    (α : Bool) (a : Cell (k + 1) (by omega)),
    face (j + 1) (by omega) (by omega) hk α (conn j hj1 hjk hk α a) = a
  /-- Opposite diagonal face ($k = j$). -/
  face_conn_opp_self' : ∀ {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k + 1) (hk : k + 2 ≤ N)
    (α : Bool) (a : Cell (k + 1) (by omega)),
    face j hj1 (by omega) hk (!α) (conn j hj1 hjk hk α a) =
      degen j hj1 hjk (by omega) (face j hj1 hjk (by omega) (!α) a)
  /-- Opposite shifted face ($k = j + 1$). -/
  face_conn_opp_succ' : ∀ {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k + 1) (hk : k + 2 ≤ N)
    (α : Bool) (a : Cell (k + 1) (by omega)),
    face (j + 1) (by omega) (by omega) hk (!α) (conn j hj1 hjk hk α a) =
      degen j hj1 hjk (by omega) (face j hj1 hjk (by omega) (!α) a)
  /-- Face of connection ($i > j + 1$). -/
  face_conn_gt' : ∀ {k i j : ℕ} (hj1 : 1 ≤ j) (hji : j + 1 < i) (hik : i ≤ k + 3) (hk : k + 3 ≤ N)
    (α β : Bool) (a : Cell (k + 2) (by omega)),
    face i (by omega) hik hk α (conn j hj1 (by omega) hk β a) =
      conn j hj1 (by omega) (by omega) β (face (i - 1) (by omega) (by omega) (by omega) α a)
  /-- Connection preserves composition ($i < j$). -/
  conn_comp_lt' : ∀ {k i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjk : j ≤ k + 1) (hk : k + 2 ≤ N)
    (α : Bool) {a b : Cell (k + 1) (by omega)}
    (h : face j (by omega) hjk (by omega) true a = face j (by omega) hjk (by omega) false b)
    (h' : face (j + 1) (by omega) (by omega) hk true (conn i hi1 (by omega) hk α a) =
      face (j + 1) (by omega) (by omega) hk false (conn i hi1 (by omega) hk α b)),
    conn i hi1 (by omega) hk α (comp j (by omega) hjk (by omega) a b h) =
      comp (j + 1) (by omega) (by omega) hk
        (conn i hi1 (by omega) hk α a) (conn i hi1 (by omega) hk α b) h'
  /-- Negative corner axiom ($i = j, \alpha = -$). -/
  conn_comp_false' : ∀ {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 2 ≤ N)
    {a b : Cell (k + 1) (by omega)}
    (h : face i hi1 hik (by omega) true a = face i hi1 hik (by omega) false b)
    (h1 : face i hi1 (by omega) hk true (conn i hi1 hik hk false a) =
      face i hi1 (by omega) hk false (degen (i + 1) (by omega) (by omega) hk b))
    (h2 : face i hi1 (by omega) hk true (degen i hi1 (by omega) hk b) =
      face i hi1 (by omega) hk false (conn i hi1 hik hk false b))
    (h3 : face (i + 1) (by omega) (by omega) hk true
        (comp i hi1 (by omega) hk (conn i hi1 hik hk false a)
          (degen (i + 1) (by omega) (by omega) hk b) h1) =
      face (i + 1) (by omega) (by omega) hk false
        (comp i hi1 (by omega) hk (degen i hi1 (by omega) hk b)
          (conn i hi1 hik hk false b) h2)),
    conn i hi1 hik hk false (comp i hi1 hik (by omega) a b h) =
      comp (i + 1) (by omega) (by omega) hk
        (comp i hi1 (by omega) hk (conn i hi1 hik hk false a)
          (degen (i + 1) (by omega) (by omega) hk b) h1)
        (comp i hi1 (by omega) hk (degen i hi1 (by omega) hk b)
          (conn i hi1 hik hk false b) h2) h3
  /-- Positive corner axiom ($i = j, \alpha = +$). -/
  conn_comp_true' : ∀ {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 2 ≤ N)
    {a b : Cell (k + 1) (by omega)}
    (h : face i hi1 hik (by omega) true a = face i hi1 hik (by omega) false b)
    (h1 : face i hi1 (by omega) hk true (conn i hi1 hik hk true a) =
      face i hi1 (by omega) hk false (degen i hi1 (by omega) hk a))
    (h2 : face i hi1 (by omega) hk true (degen (i + 1) (by omega) (by omega) hk a) =
      face i hi1 (by omega) hk false (conn i hi1 hik hk true b))
    (h3 : face (i + 1) (by omega) (by omega) hk true
        (comp i hi1 (by omega) hk (conn i hi1 hik hk true a) (degen i hi1 (by omega) hk a) h1) =
      face (i + 1) (by omega) (by omega) hk false
        (comp i hi1 (by omega) hk (degen (i + 1) (by omega) (by omega) hk a)
          (conn i hi1 hik hk true b) h2)),
    conn i hi1 hik hk true (comp i hi1 hik (by omega) a b h) =
      comp (i + 1) (by omega) (by omega) hk
        (comp i hi1 (by omega) hk (conn i hi1 hik hk true a) (degen i hi1 (by omega) hk a) h1)
        (comp i hi1 (by omega) hk (degen (i + 1) (by omega) (by omega) hk a)
          (conn i hi1 hik hk true b) h2) h3
  /-- Connection preserves composition ($j < i$). -/
  conn_comp_gt' : ∀ {k i j : ℕ} (hj1 : 1 ≤ j) (hji : j < i) (hik : i ≤ k + 1) (hk : k + 2 ≤ N)
    (α : Bool) {a b : Cell (k + 1) (by omega)}
    (h : face j hj1 (by omega) (by omega) true a = face j hj1 (by omega) (by omega) false b)
    (h' : face j hj1 (by omega) hk true (conn i (by omega) hik hk α a) =
      face j hj1 (by omega) hk false (conn i (by omega) hik hk α b)),
    conn i (by omega) hik hk α (comp j hj1 (by omega) (by omega) a b h) =
      comp j hj1 (by omega) hk (conn i (by omega) hik hk α a) (conn i (by omega) hik hk α b) h'
  /-- First zigzag law. -/
  conn_zigzag_self' : ∀ {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 2 ≤ N)
    (a : Cell (k + 1) (by omega))
    (h : face i hi1 (by omega) hk true (conn i hi1 hik hk true a) =
      face i hi1 (by omega) hk false (conn i hi1 hik hk false a)),
    comp i hi1 (by omega) hk (conn i hi1 hik hk true a) (conn i hi1 hik hk false a) h =
      degen (i + 1) (by omega) (by omega) hk a
  /-- Second zigzag law. -/
  conn_zigzag_succ' : ∀ {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 2 ≤ N)
    (a : Cell (k + 1) (by omega))
    (h : face (i + 1) (by omega) (by omega) hk true (conn i hi1 hik hk true a) =
      face (i + 1) (by omega) (by omega) hk false (conn i hi1 hik hk false a)),
    comp (i + 1) (by omega) (by omega) hk (conn i hi1 hik hk true a)
      (conn i hi1 hik hk false a) h = degen i hi1 (by omega) hk a
  /-- Connection-degeneracy relation ($i < j$). -/
  conn_degen_lt' : ∀ {k i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjk : j ≤ k + 2) (hk : k + 3 ≤ N)
    (α : Bool) (a : Cell (k + 1) (by omega)),
    conn i hi1 (by omega) hk α (degen j (by omega) hjk (by omega) a) =
      degen (j + 1) (by omega) (by omega) hk (conn i hi1 (by omega) (by omega) α a)
  /-- Connection-degeneracy relation ($i = j$). -/
  conn_degen_eq' : ∀ {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 2 ≤ N)
    (α : Bool) (a : Cell k (by omega)),
    conn i hi1 hik hk α (degen i hi1 hik (by omega) a) =
      degen i hi1 (by omega) hk (degen i hi1 hik (by omega) a)
  /-- Connection-degeneracy relation ($j < i$). -/
  conn_degen_gt' : ∀ {k i j : ℕ} (hj1 : 1 ≤ j) (hji : j < i) (hik : i ≤ k + 2) (hk : k + 3 ≤ N)
    (α : Bool) (a : Cell (k + 1) (by omega)),
    conn i (by omega) hik hk α (degen j hj1 (by omega) (by omega) a) =
      degen j hj1 (by omega) hk (conn (i - 1) (by omega) (by omega) (by omega) α a)
  /-- Connection-connection braiding ($i < j$). -/
  conn_conn_lt' : ∀ {k i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjk : j ≤ k + 1) (hk : k + 3 ≤ N)
    (α β : Bool) (a : Cell (k + 1) (by omega)),
    conn i hi1 (by omega) hk α (conn j (by omega) hjk (by omega) β a) =
      conn (j + 1) (by omega) (by omega) hk β (conn i hi1 (by omega) (by omega) α a)
  /-- Connection associativity ($i = j, \alpha = \beta$). -/
  conn_conn_eq' : ∀ {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 3 ≤ N)
    (α : Bool) (a : Cell (k + 1) (by omega)),
    conn i hi1 (by omega) hk α (conn i hi1 hik (by omega) α a) =
      conn (i + 1) (by omega) (by omega) hk α (conn i hi1 hik (by omega) α a)

namespace ClassCubNConnCat

/-- Morphism of classical cubical $N$-categories with connections. -/
@[ext]
structure Morphism {N : ℕ} (C : ClassCubNConnCat.{u} N) (D : ClassCubNConnCat.{v} N)
    extends C.toClassCubNCat.Morphism D.toClassCubNCat where
  /-- Preservation of connection maps. -/
  map_conn' : ∀ {k : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k + 1) (hk : k + 2 ≤ N)
    (α : Bool) (a : C.Cell (k + 1) (by omega)),
    mapCell (k + 2) hk (C.conn i hi1 hik hk α a) =
      D.conn i hi1 hik hk α (mapCell (k + 1) (by omega) a)

namespace Morphism

/-- Identity morphism on a classical cubical $N$-category with connections. -/
def id {N : ℕ} (C : ClassCubNConnCat.{u} N) : Morphism C C where
  mapCell := fun _ _ x ↦ x
  map_face' := fun _ _ _ _ _ _ ↦ rfl
  map_degen' := fun _ _ _ _ _ ↦ rfl
  map_comp' := @fun _ _ _ _ _ _ _ _ _ ↦ rfl
  map_conn' := fun _ _ _ _ _ _ ↦ rfl

/-- Composition of morphisms of classical cubical $N$-categories with connections. -/
def comp {N : ℕ} {C : ClassCubNConnCat.{u} N} {D : ClassCubNConnCat.{v} N}
    {E : ClassCubNConnCat.{w} N} (G : Morphism D E) (F : Morphism C D) : Morphism C E where
  mapCell := fun k hk x ↦ G.mapCell k hk (F.mapCell k hk x)
  map_face' := fun i hi1 hik hk α a ↦ by rw [F.map_face', G.map_face']
  map_degen' := fun i hi1 hik hk a ↦ by rw [F.map_degen', G.map_degen']
  map_comp' := @fun _ i hi1 hik hk a b h h' ↦ by
    have hD : D.face i hi1 hik hk true (F.mapCell _ hk a) =
        D.face i hi1 hik hk false (F.mapCell _ hk b) := by
      rw [← F.map_face', ← F.map_face', h]
    rw [F.map_comp' i hi1 hik hk h hD, G.map_comp' i hi1 hik hk hD h']
  map_conn' := fun i hi1 hik hk α a ↦ by
    change G.mapCell _ _ (F.mapCell _ _ (C.conn i hi1 hik hk α a)) =
      E.conn i hi1 hik hk α (G.mapCell _ _ (F.mapCell _ _ a))
    rw [F.map_conn', G.map_conn']

end Morphism

instance (N : ℕ) : CategoryTheory.Category (ClassCubNConnCat.{u} N) where
  Hom C D := Morphism C D
  id C := Morphism.id C
  comp F G := Morphism.comp G F
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Truncates a classical cubical $N$-category with connections to an $M$-category ($M \le N$). -/
def truncNConnCat {M N : ℕ} (hMN : M ≤ N) :
    ClassCubNConnCat.{u} N ⥤ ClassCubNConnCat.{u} M where
  obj C :=
    { toClassCubNCat := (ClassCubNCat.truncNCat hMN).obj C.toClassCubNCat
      conn := fun i hi1 hik hk ↦ C.conn i hi1 hik (hk.trans hMN)
      face_conn_lt' := fun hi1 hij hjk hk ↦ C.face_conn_lt' hi1 hij hjk (hk.trans hMN)
      face_conn_self' := fun hj1 hjk hk ↦ C.face_conn_self' hj1 hjk (hk.trans hMN)
      face_conn_succ' := fun hj1 hjk hk ↦ C.face_conn_succ' hj1 hjk (hk.trans hMN)
      face_conn_opp_self' := fun hj1 hjk hk ↦ C.face_conn_opp_self' hj1 hjk (hk.trans hMN)
      face_conn_opp_succ' := fun hj1 hjk hk ↦ C.face_conn_opp_succ' hj1 hjk (hk.trans hMN)
      face_conn_gt' := fun hj1 hji hik hk ↦ C.face_conn_gt' hj1 hji hik (hk.trans hMN)
      conn_comp_lt' := fun hi1 hij hjk hk ↦ C.conn_comp_lt' hi1 hij hjk (hk.trans hMN)
      conn_comp_false' := fun hi1 hik hk ↦ C.conn_comp_false' hi1 hik (hk.trans hMN)
      conn_comp_true' := fun hi1 hik hk ↦ C.conn_comp_true' hi1 hik (hk.trans hMN)
      conn_comp_gt' := fun hj1 hji hik hk ↦ C.conn_comp_gt' hj1 hji hik (hk.trans hMN)
      conn_zigzag_self' := fun hi1 hik hk ↦ C.conn_zigzag_self' hi1 hik (hk.trans hMN)
      conn_zigzag_succ' := fun hi1 hik hk ↦ C.conn_zigzag_succ' hi1 hik (hk.trans hMN)
      conn_degen_lt' := fun hi1 hij hjk hk ↦ C.conn_degen_lt' hi1 hij hjk (hk.trans hMN)
      conn_degen_eq' := fun hi1 hik hk ↦ C.conn_degen_eq' hi1 hik (hk.trans hMN)
      conn_degen_gt' := fun hj1 hji hik hk ↦ C.conn_degen_gt' hj1 hji hik (hk.trans hMN)
      conn_conn_lt' := fun hi1 hij hjk hk ↦ C.conn_conn_lt' hi1 hij hjk (hk.trans hMN)
      conn_conn_eq' := fun hi1 hik hk ↦ C.conn_conn_eq' hi1 hik (hk.trans hMN) }
  map {X Y} F :=
    let F' : Morphism X Y := F
    ({ toMorphism := (ClassCubNCat.truncNCat hMN).map F'.toMorphism
       map_conn' := fun i hi1 hik hk ↦ F'.map_conn' i hi1 hik (hk.trans hMN) } :
      Morphism _ _)
  map_id _ := by apply Morphism.ext; rfl
  map_comp _ _ := by apply Morphism.ext; rfl

/-- Truncates a classical cubical $\omega$-category with connections to an $M$-category. -/
def truncOmegaConnCat (M : ℕ) : ClassCubOmegaConnCat.{u} ⥤ ClassCubNConnCat.{u} M where
  obj C :=
    { toClassCubNCat := (ClassCubNCat.truncOmegaCat M).obj C.toClassCubOmegaCat
      conn := fun i hi1 hik _ ↦ C.conn i hi1 hik
      face_conn_lt' := fun hi1 hij hjk _ ↦ C.face_conn_lt' hi1 hij hjk
      face_conn_self' := fun hj1 hjk _ ↦ C.face_conn_self' hj1 hjk
      face_conn_succ' := fun hj1 hjk _ ↦ C.face_conn_succ' hj1 hjk
      face_conn_opp_self' := fun hj1 hjk _ ↦ C.face_conn_opp_self' hj1 hjk
      face_conn_opp_succ' := fun hj1 hjk _ ↦ C.face_conn_opp_succ' hj1 hjk
      face_conn_gt' := fun hj1 hji hik _ ↦ C.face_conn_gt' hj1 hji hik
      conn_comp_lt' := fun hi1 hij hjk _ ↦ C.conn_comp_lt' hi1 hij hjk
      conn_comp_false' := fun hi1 hik _ ↦ C.conn_comp_false' hi1 hik
      conn_comp_true' := fun hi1 hik _ ↦ C.conn_comp_true' hi1 hik
      conn_comp_gt' := fun hj1 hji hik _ ↦ C.conn_comp_gt' hj1 hji hik
      conn_zigzag_self' := fun hi1 hik _ ↦ C.conn_zigzag_self' hi1 hik
      conn_zigzag_succ' := fun hi1 hik _ ↦ C.conn_zigzag_succ' hi1 hik
      conn_degen_lt' := fun hi1 hij hjk _ ↦ C.conn_degen_lt' hi1 hij hjk
      conn_degen_eq' := fun hi1 hik _ ↦ C.conn_degen_eq' hi1 hik
      conn_degen_gt' := fun hj1 hji hik _ ↦ C.conn_degen_gt' hj1 hji hik
      conn_conn_lt' := fun hi1 hij hjk _ ↦ C.conn_conn_lt' hi1 hij hjk
      conn_conn_eq' := fun hi1 hik _ ↦ C.conn_conn_eq' hi1 hik }
  map {X Y} F :=
    let F' : ClassCubOmegaConnCat.Morphism X Y := F
    ({ toMorphism := (ClassCubNCat.truncOmegaCat M).map F'.toMorphism
       map_conn' := fun i hi1 hik _ ↦ F'.map_conn' i hi1 hik } :
      Morphism _ _)
  map_id _ := by apply Morphism.ext; rfl
  map_comp _ _ := by apply Morphism.ext; rfl

/-- A cell `a : C.Cell (k + 1) hk` is $R_{k+1,i}$-invertible in an $N$-category with connections. -/
def IsRiInv {N : ℕ} (C : ClassCubNConnCat.{u} N) {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k + 1)
    (hk : k + 1 ≤ N) (a : C.Cell (k + 1) hk) : Prop :=
  ∃ b : C.Cell (k + 1) hk,
    ∃ (hab : C.face i hi1 hik hk true a = C.face i hi1 hik hk false b)
      (hba : C.face i hi1 hik hk true b = C.face i hi1 hik hk false a),
      C.comp i hi1 hik hk a b hab =
        C.degen i hi1 hik hk (C.face i hi1 hik hk false a) ∧
      C.comp i hi1 hik hk b a hba =
        C.degen i hi1 hik hk (C.face i hi1 hik hk true a)

/-- Shell invertibility in a classical cubical $N$-category with connections. -/
def HasRiInvShell {N : ℕ} (C : ClassCubNConnCat.{u} N) {k i : ℕ} (hi1 : 1 ≤ i)
    (hik : i ≤ k + 2) (hk : k + 2 ≤ N) (a : C.Cell (k + 2) hk) : Prop :=
  (∀ (j : ℕ) (hj1 : 1 ≤ j) (hji : j < i) (α : Bool),
    C.IsRiInv (k := k) (i := i - 1) (by omega) (by omega) (by omega)
      (C.face j hj1 (by omega) hk α a)) ∧
  (∀ (j : ℕ) (hji : i < j) (hjk : j ≤ k + 2) (α : Bool),
    C.IsRiInv (k := k) (i := i) hi1 (by omega) (by omega)
      (C.face j (by omega) hjk hk α a))

/-- Property of being a classical cubical $(N, p)$-category. -/
def IsNPCat {N : ℕ} (C : ClassCubNConnCat.{u} N) (p : ℕ) : Prop :=
  (∀ (_h0 : 0 = p) (hN : 1 ≤ N) (a : C.Cell 1 hN),
    C.IsRiInv (k := 0) (i := 1) (le_refl _) (le_refl _) hN a) ∧
  (∀ (k : ℕ) (hk : k + 2 ≤ N), p < k + 2 → ∀ (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k + 2)
    (a : C.Cell (k + 2) hk), C.HasRiInvShell hi1 hik hk a → C.IsRiInv hi1 hik hk a)

end ClassCubNConnCat

/-- Category $\mathrm{Cub}_{(N,p)}^\Gamma$ of classical cubical $(N, p)$-categories. -/
@[ext]
structure ClassCubNInvCat (N p : ℕ) extends ClassCubNConnCat.{u} N where
  /-- $(N, p)$-invertibility condition. -/
  isNP : toClassCubNConnCat.IsNPCat p

instance (N p : ℕ) : CategoryTheory.Category (ClassCubNInvCat.{u} N p) where
  Hom C D := ClassCubNConnCat.Morphism C.toClassCubNConnCat D.toClassCubNConnCat
  id C := ClassCubNConnCat.Morphism.id C.toClassCubNConnCat
  comp F G := ClassCubNConnCat.Morphism.comp G F
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

namespace ClassCubNInvCat

/-- Truncates a classical cubical $(N, p)$-category to an $(M, p)$-category for $M \le N$. -/
def truncNInvCat {M N : ℕ} (p : ℕ) (hMN : M ≤ N) :
    ClassCubNInvCat.{u} N p ⥤ ClassCubNInvCat.{u} M p where
  obj C :=
    { toClassCubNConnCat := (ClassCubNConnCat.truncNConnCat hMN).obj C.toClassCubNConnCat
      isNP := by
        refine ⟨fun h0 hM a ↦ ?_, fun k hk hpk i hi1 hik a ha ↦ ?_⟩
        · exact C.isNP.1 h0 (hM.trans hMN) a
        · exact C.isNP.2 k (hk.trans hMN) hpk i hi1 hik a ha }
  map F := (ClassCubNConnCat.truncNConnCat hMN).map F
  map_id _ := by apply ClassCubNConnCat.Morphism.ext; rfl
  map_comp _ _ := by apply ClassCubNConnCat.Morphism.ext; rfl

/-- Truncates a classical cubical $(\omega, p)$-category to an $(M, p)$-category. -/
def truncOmegaInvCat (M p : ℕ) :
    ClassCubOmegaInvCat.{u} p ⥤ ClassCubNInvCat.{u} M p where
  obj C :=
    { toClassCubNConnCat := (ClassCubNConnCat.truncOmegaConnCat M).obj C.toClassCubOmegaConnCat
      isNP := by
        refine ⟨fun h0 _ a ↦ ?_, fun k _ hpk i hi1 hik a ha ↦ ?_⟩
        · exact C.isOmegaP.1 h0 a
        · exact C.isOmegaP.2 k hpk i hi1 hik a ha }
  map F := (ClassCubNConnCat.truncOmegaConnCat M).map F
  map_id _ := by apply ClassCubNConnCat.Morphism.ext; rfl
  map_comp _ _ := by apply ClassCubNConnCat.Morphism.ext; rfl

end ClassCubNInvCat

end Papers.arxiv_2401_10553
