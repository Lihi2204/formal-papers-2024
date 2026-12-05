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
public import Papers.arxiv_2401_10553.SingleSetCat

/-!
# Single-Set Cubical $\omega$-Categories and $n$-Categories

This module formalizes single-set cubical $\omega$-categories and $n$-categories from Malbos,
Massacrier, and Struth (`arXiv:2401.10553v1`, Sections 2.2 and 4.3):

1. **Single-Set Cubical $\omega$-Categories**: `SingleSetCubOmegaCat` equips a carrier `S` with
   a 1-indexed family of single-set categories `cat i hi`, symmetry maps `sym i hi`, and reverse
   symmetry maps `invSym i hi` satisfying axioms (i)–(x), together with fixed-point predicates
   `IsFixed` ($\Scal^i$) and `IsFixedAbove` ($\Scal^{>n}$).
2. **Morphisms and Category**: `SingleSetCubOmegaCat.Morphism`, `SingleSetCubOmegaCat.Obj`, and
   `SingleSetCubOmegaCat.Morphism.invSym_map` (`L:LemmaInvSymPropMorph`).
3. **Iterated Symmetries**: `SingleSetCubOmegaCat.symcomp` ($\Sigma$) and `invSymcomp`
   ($\Theta$), matching Section 4.3.
4. **Single-Set Cubical $n$-Categories**: `SingleSetCubNCat`, `SingleSetCubNCat.Morphism`, and
   `SingleSetCubNCat.Obj` (with truncation functors $U^n_m$ and $U_m$ in `SingleSetCubicalProps`).

## Main declarations

- `SingleSetCubOmegaCat`, `SingleSetCubOmegaCat.Morphism`, `SingleSetCubOmegaCat.Obj`
- `SingleSetCubOmegaCat.Morphism.invSym_map` (`L:LemmaInvSymPropMorph`)
- `SingleSetCubOmegaCat.symcomp`, `SingleSetCubOmegaCat.invSymcomp`
- `SingleSetCubNCat`, `SingleSetCubNCat.Morphism`, `SingleSetCubNCat.Obj`
- `SingleSetCubOmegaCat.exists_nontrivial_singleSetCubOmegaCat`

## Source correspondence

Compiled source `formal_arXiv_ExtendedVersion_V1.tex`
(`arXiv:2401.10553v1`, Section 2.2 `\label{SS:SingleSetCubicalCategories}` and Section 4.3):

- `\label{SSS:DefCubSingleSetWithoutConn}`: `SingleSetCubOmegaCat`, `SingleSetCubNCat`.
- `\label{SSS:Lattice}`: `SingleSetCubOmegaCat.IsFixed`, `SingleSetCubOmegaCat.IsFixedAbove`.
- `\label{L:LemmaInvSymPropMorph}`: `SingleSetCubOmegaCat.Morphism.invSym_map`.
- Section 4.3 (`symcomp`, `inv_symcomp`): `SingleSetCubOmegaCat.symcomp`, `invSymcomp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10553

open CategoryTheory

universe u v w

/-- A single-set cubical $\omega$-category (`SSS:DefCubSingleSetWithoutConn`): a 1-indexed family
of single-set categories $(\Scal, \delta_i^-, \delta_i^+, \circ_i)_{i \ge 1}$ with symmetry maps
$s_i$ and reverse symmetry maps $\tilde{s}_i$ satisfying axioms (i)–(x). -/
@[ext]
structure SingleSetCubOmegaCat (S : Type u) : Type u where
  /-- Single-set category structure in direction $i \ge 1$. -/
  cat : ∀ (i : ℕ), 1 ≤ i → SingleSetCat S
  /-- Symmetry map $s_i : \Scal \to \Scal$ for $i \ge 1$. -/
  sym : ∀ (i : ℕ), 1 ≤ i → S → S
  /-- Reverse symmetry map $\tilde{s}_i : \Scal \to \Scal$ for $i \ge 1$. -/
  invSym : ∀ (i : ℕ), 1 ≤ i → S → S
  /-- Face commutativity in distinct directions: $\delta_i^\alpha \delta_j^\beta =
  \delta_j^\beta \delta_i^\alpha$ ($i \neq j$). -/
  face_comm' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j), i ≠ j → ∀ (α β : Bool) (x : S),
    (cat i hi).face α ((cat j hj).face β x) = (cat j hj).face β ((cat i hi).face α x)
  /-- Functoriality of faces with respect to compositions in distinct directions. -/
  face_comp' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j), i ≠ j → ∀ (α : Bool) {x y : S}
    (h : (cat j hj).Composable x y)
    (h' : (cat j hj).Composable ((cat i hi).face α x) ((cat i hi).face α y)),
    (cat i hi).face α ((cat j hj).comp x y h) =
      (cat j hj).comp ((cat i hi).face α x) ((cat i hi).face α y) h'
  /-- Interchange law for distinct directions $i \neq j$. -/
  interchange' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j), i ≠ j → ∀ {w x y z : S}
    (hwx : (cat i hi).Composable w x) (hyz : (cat i hi).Composable y z)
    (hwy : (cat j hj).Composable w y) (hxz : (cat j hj).Composable x z)
    (hL : (cat j hj).Composable ((cat i hi).comp w x hwx) ((cat i hi).comp y z hyz))
    (hR : (cat i hi).Composable ((cat j hj).comp w y hwy) ((cat j hj).comp x z hxz)),
    (cat j hj).comp ((cat i hi).comp w x hwx) ((cat i hi).comp y z hyz) hL =
      (cat i hi).comp ((cat j hj).comp w y hwy) ((cat j hj).comp x z hxz) hR
  /-- Typing of symmetry: $s_i(\Scal^i) \subseteq \Scal^{i+1}$. -/
  sym_fixed' : ∀ {i : ℕ} (hi : 1 ≤ i) {x : S},
    (cat i hi).IsId x → (cat (i + 1) (by omega)).IsId (sym i hi x)
  /-- Typing of reverse symmetry: $\tilde{s}_i(\Scal^{i+1}) \subseteq \Scal^i$. -/
  invSym_fixed' : ∀ {i : ℕ} (hi : 1 ≤ i) {x : S},
    (cat (i + 1) (by omega)).IsId x → (cat i hi).IsId (invSym i hi x)
  /-- Left inverse law on fixed points: $\tilde{s}_i (s_i x) = x$ for $x \in \Scal^i$. -/
  invSym_sym' : ∀ {i : ℕ} (hi : 1 ≤ i) {x : S},
    (cat i hi).IsId x → invSym i hi (sym i hi x) = x
  /-- Right inverse law on fixed points: $s_i (\tilde{s}_i y) = y$ for $y \in \Scal^{i+1}$. -/
  sym_invSym' : ∀ {i : ℕ} (hi : 1 ≤ i) {y : S},
    (cat (i + 1) (by omega)).IsId y → sym i hi (invSym i hi y) = y
  /-- Face rotation at $i = j$: $\delta_j^\alpha s_j x = s_j \delta_{j+1}^\alpha x$
  for $x \in \Scal^j$. -/
  face_sym_eq' : ∀ {j : ℕ} (hj : 1 ≤ j) (α : Bool) {x : S},
    (cat j hj).IsId x →
      (cat j hj).face α (sym j hj x) = sym j hj ((cat (j + 1) (by omega)).face α x)
  /-- Face compatibility ($i \neq j, j+1$): $\delta_i^\alpha s_j x = s_j \delta_i^\alpha x$
  for $x \in \Scal^j$. -/
  face_sym_ne' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j), i ≠ j → i ≠ j + 1 → (α : Bool) →
    ∀ {x : S}, (cat j hj).IsId x →
      (cat i hi).face α (sym j hj x) = sym j hj ((cat i hi).face α x)
  /-- Symmetry distributes over $\circ_{i+1}$: $s_i(x \circ_{i+1} y) = s_i x \circ_i s_i y$
  for $x, y \in \Scal^i$. -/
  sym_comp_succ' : ∀ {i : ℕ} (hi : 1 ≤ i) {x y : S},
    (cat i hi).IsId x → (cat i hi).IsId y →
    ∀ (h : (cat (i + 1) (by omega)).Composable x y)
      (h' : (cat i hi).Composable (sym i hi x) (sym i hi y)),
      sym i hi ((cat (i + 1) (by omega)).comp x y h) =
        (cat i hi).comp (sym i hi x) (sym i hi y) h'
  /-- Symmetry distributes over $\circ_j$ ($j \neq i, i+1$) for $x, y \in \Scal^i$. -/
  sym_comp_ne' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j), j ≠ i → j ≠ i + 1 → ∀ {x y : S},
    (cat i hi).IsId x → (cat i hi).IsId y →
    ∀ (h : (cat j hj).Composable x y)
      (h' : (cat j hj).Composable (sym i hi x) (sym i hi y)),
      sym i hi ((cat j hj).comp x y h) = (cat j hj).comp (sym i hi x) (sym i hi y) h'
  /-- Dimensionality: $s_i x = x$ for $x \in \Scal^i \cap \Scal^{i+1}$. -/
  sym_self_of_fixed' : ∀ {i : ℕ} (hi : 1 ≤ i) {x : S},
    (cat i hi).IsId x → (cat (i + 1) (by omega)).IsId x → sym i hi x = x
  /-- Symmetry braiding: $s_i s_j x = s_j s_i x$ for $|i - j| \ge 2$ and
  $x \in \Scal^i \cap \Scal^j$. -/
  sym_braid' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j), i + 2 ≤ j ∨ j + 2 ≤ i → ∀ {x : S},
    (cat i hi).IsId x → (cat j hj).IsId x →
      sym i hi (sym j hj x) = sym j hj (sym i hi x)
  /-- Finite dimensionality: every cell lies in $\Scal^{>k}$ for some $k \in \Nbb$. -/
  finite_dim' : ∀ x : S, ∃ k : ℕ, ∀ i : ℕ, k < i → ∀ (hi : 1 ≤ i), (cat i hi).IsId x

namespace SingleSetCubOmegaCat

variable {S : Type u} (C : SingleSetCubOmegaCat S)

/-- Face map $\delta_i^\alpha : S \to S$ in direction $i \ge 1$. -/
abbrev face (i : ℕ) (hi : 1 ≤ i) (α : Bool) (x : S) : S := (C.cat i hi).face α x

/-- Composability predicate $\Delta_i(x, y)$ in direction $i \ge 1$. -/
abbrev Composable (i : ℕ) (hi : 1 ≤ i) (x y : S) : Prop := (C.cat i hi).Composable x y

/-- Partial composition $x \circ_i y$ in direction $i \ge 1$. -/
noncomputable abbrev comp (i : ℕ) (hi : 1 ≤ i) (x y : S) (h : C.Composable i hi x y) : S :=
  (C.cat i hi).comp x y h

/-- Fixed-point predicate $x \in \Scal^i$ ($\delta_i^- x = x$). -/
abbrev IsFixed (i : ℕ) (hi : 1 ≤ i) (x : S) : Prop := (C.cat i hi).IsId x

/-- Upper fixed-point predicate $x \in \Scal^{>n}$: $x \in \Scal^i$ for all $i > n$. -/
def IsFixedAbove (n : ℕ) (x : S) : Prop :=
  ∀ (i : ℕ), n < i → ∀ (hi : 1 ≤ i), C.IsFixed i hi x

lemma isFixed_iff (i : ℕ) (hi : 1 ≤ i) (x : S) : C.IsFixed i hi x ↔ C.face i hi false x = x :=
  Iff.rfl

lemma isFixed_iff_face (i : ℕ) (hi : 1 ≤ i) (α : Bool) (x : S) :
    C.IsFixed i hi x ↔ C.face i hi α x = x :=
  (C.cat i hi).isId_iff_face α x

lemma isFixed_face_self (i : ℕ) (hi : 1 ≤ i) (α : Bool) (x : S) :
    C.IsFixed i hi (C.face i hi α x) :=
  (C.cat i hi).isId_face α x

lemma isFixedAbove_def (n : ℕ) (x : S) :
    C.IsFixedAbove n x ↔ ∀ (i : ℕ), n < i → ∀ (hi : 1 ≤ i), C.IsFixed i hi x := Iff.rfl

lemma isFixedAbove_mono {m n : ℕ} (hmn : m ≤ n) {x : S} (hx : C.IsFixedAbove m x) :
    C.IsFixedAbove n x :=
  fun i hi hi1 ↦ hx i (lt_of_le_of_lt hmn hi) hi1

lemma isFixedAbove_succ_iff (n : ℕ) (x : S) :
    C.IsFixedAbove n x ↔ C.IsFixed (n + 1) (by omega) x ∧ C.IsFixedAbove (n + 1) x := by
  constructor
  · intro hx
    exact ⟨hx (n + 1) (by omega) (by omega), fun i hi hi1 ↦ hx i (by omega) hi1⟩
  · rintro ⟨h1, h2⟩ i hi hi1
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hgt
    · exact h1
    · exact h2 i hgt hi1

lemma isFixed_of_isFixedAbove {n i : ℕ} (hi : n < i) (hi1 : 1 ≤ i) {x : S}
    (hx : C.IsFixedAbove n x) : C.IsFixed i hi1 x :=
  hx i hi hi1

lemma face_comm {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) (α β : Bool) (x : S) :
    C.face i hi α (C.face j hj β x) = C.face j hj β (C.face i hi α x) :=
  C.face_comm' hi hj hij α β x

lemma isFixed_face_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) (α : Bool) {x : S}
    (hx : C.IsFixed i hi x) : C.IsFixed i hi (C.face j hj α x) := by
  rw [isFixed_iff, C.face_comm hi hj hij false α, (C.isFixed_iff i hi x).mp hx]

lemma isFixedAbove_face {n i : ℕ} (hi : 1 ≤ i) (α : Bool) {x : S}
    (hx : C.IsFixedAbove n x) : C.IsFixedAbove n (C.face i hi α x) := by
  intro j hj hj1
  by_cases hij : j = i
  · subst hij; exact C.isFixed_face_self j hj1 α x
  · exact C.isFixed_face_ne hj1 hi hij α (hx j hj hj1)

lemma composable_iff (i : ℕ) (hi : 1 ≤ i) (x y : S) :
    C.Composable i hi x y ↔ C.face i hi true x = C.face i hi false y :=
  (C.cat i hi).composable_iff x y

lemma composable_face {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) (α : Bool) {x y : S}
    (h : C.Composable j hj x y) : C.Composable j hj (C.face i hi α x) (C.face i hi α y) := by
  rw [C.composable_iff, C.face_comm hj hi hij.symm true α,
    C.face_comm hj hi hij.symm false α]
  exact congrArg (C.face i hi α) ((C.composable_iff j hj x y).mp h)

lemma face_comp {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) (α : Bool) {x y : S}
    (h : C.Composable j hj x y) :
    C.face i hi α (C.comp j hj x y h) =
      C.comp j hj (C.face i hi α x) (C.face i hi α y) (C.composable_face hi hj hij α h) :=
  C.face_comp' hi hj hij α h _

lemma isFixed_comp {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {x y : S}
    (hx : C.IsFixed i hi x) (hy : C.IsFixed i hi y) (h : C.Composable j hj x y) :
    C.IsFixed i hi (C.comp j hj x y h) := by
  by_cases hij : i = j
  · subst hij
    obtain rfl : hi = hj := rfl
    change (C.cat i hi).IsId ((C.cat i hi).comp x y h)
    rw [(C.cat i hi).comp_eq_of_isId_left hx h]
    exact hy
  · rw [isFixed_iff, C.face_comp hi hj hij false h]
    exact (C.cat j hj).comp_congr_cells hx hy _ h

lemma isFixedAbove_comp {n i : ℕ} (hi : 1 ≤ i) {x y : S}
    (hx : C.IsFixedAbove n x) (hy : C.IsFixedAbove n y) (h : C.Composable i hi x y) :
    C.IsFixedAbove n (C.comp i hi x y h) :=
  fun k hk hk1 ↦ C.isFixed_comp hk1 hi (hx k hk hk1) (hy k hk hk1) h

lemma composable_interchange_left {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j)
    {w x y z : S} (hwx : C.Composable i hi w x) (hyz : C.Composable i hi y z)
    (hwy : C.Composable j hj w y) (hxz : C.Composable j hj x z) :
    C.Composable j hj (C.comp i hi w x hwx) (C.comp i hi y z hyz) := by
  rw [C.composable_iff, C.face_comp hj hi hij.symm true hwx,
    C.face_comp hj hi hij.symm false hyz]
  exact (C.cat i hi).comp_congr_cells
    ((C.composable_iff j hj w y).mp hwy) ((C.composable_iff j hj x z).mp hxz) _ _

lemma composable_interchange_right {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j)
    {w x y z : S} (hwx : C.Composable i hi w x) (hyz : C.Composable i hi y z)
    (hwy : C.Composable j hj w y) (hxz : C.Composable j hj x z) :
    C.Composable i hi (C.comp j hj w y hwy) (C.comp j hj x z hxz) :=
  C.composable_interchange_left hj hi hij.symm hwy hxz hwx hyz

lemma interchange {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) {w x y z : S}
    (hwx : C.Composable i hi w x) (hyz : C.Composable i hi y z)
    (hwy : C.Composable j hj w y) (hxz : C.Composable j hj x z) :
    C.comp j hj (C.comp i hi w x hwx) (C.comp i hi y z hyz)
        (C.composable_interchange_left hi hj hij hwx hyz hwy hxz) =
      C.comp i hi (C.comp j hj w y hwy) (C.comp j hj x z hxz)
        (C.composable_interchange_right hi hj hij hwx hyz hwy hxz) :=
  C.interchange' hi hj hij hwx hyz hwy hxz _ _

lemma sym_fixed {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsFixed i hi x) :
    C.IsFixed (i + 1) (by omega) (C.sym i hi x) :=
  C.sym_fixed' hi hx

lemma invSym_fixed {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsFixed (i + 1) (by omega) x) :
    C.IsFixed i hi (C.invSym i hi x) :=
  C.invSym_fixed' hi hx

lemma invSym_sym {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsFixed i hi x) :
    C.invSym i hi (C.sym i hi x) = x :=
  C.invSym_sym' hi hx

lemma sym_invSym {i : ℕ} (hi : 1 ≤ i) {y : S} (hy : C.IsFixed (i + 1) (by omega) y) :
    C.sym i hi (C.invSym i hi y) = y :=
  C.sym_invSym' hi hy

lemma face_sym_eq {j : ℕ} (hj : 1 ≤ j) (α : Bool) {x : S} (hx : C.IsFixed j hj x) :
    C.face j hj α (C.sym j hj x) = C.sym j hj (C.face (j + 1) (by omega) α x) :=
  C.face_sym_eq' hj α hx

lemma face_sym_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij1 : i ≠ j) (hij2 : i ≠ j + 1)
    (α : Bool) {x : S} (hx : C.IsFixed j hj x) :
    C.face i hi α (C.sym j hj x) = C.sym j hj (C.face i hi α x) :=
  C.face_sym_ne' hi hj hij1 hij2 α hx

lemma isFixed_sym_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij1 : i ≠ j) (hij2 : i ≠ j + 1)
    {x : S} (hxj : C.IsFixed j hj x) (hxi : C.IsFixed i hi x) :
    C.IsFixed i hi (C.sym j hj x) := by
  rw [isFixed_iff, C.face_sym_ne hi hj hij1 hij2 false hxj, (C.isFixed_iff i hi x).mp hxi]

lemma composable_sym_succ {i : ℕ} (hi : 1 ≤ i) {x y : S}
    (hx : C.IsFixed i hi x) (hy : C.IsFixed i hi y)
    (h : C.Composable (i + 1) (by omega) x y) :
    C.Composable i hi (C.sym i hi x) (C.sym i hi y) := by
  rw [C.composable_iff, C.face_sym_eq hi true hx, C.face_sym_eq hi false hy]
  exact congrArg (C.sym i hi) ((C.composable_iff (i + 1) (by omega) x y).mp h)

lemma sym_comp_succ {i : ℕ} (hi : 1 ≤ i) {x y : S}
    (hx : C.IsFixed i hi x) (hy : C.IsFixed i hi y)
    (h : C.Composable (i + 1) (by omega) x y) :
    C.sym i hi (C.comp (i + 1) (by omega) x y h) =
      C.comp i hi (C.sym i hi x) (C.sym i hi y) (C.composable_sym_succ hi hx hy h) :=
  C.sym_comp_succ' hi hx hy h _

lemma composable_sym_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji1 : j ≠ i) (hji2 : j ≠ i + 1)
    {x y : S} (hx : C.IsFixed i hi x) (hy : C.IsFixed i hi y) (h : C.Composable j hj x y) :
    C.Composable j hj (C.sym i hi x) (C.sym i hi y) := by
  rw [C.composable_iff, C.face_sym_ne hj hi hji1 hji2 true hx,
    C.face_sym_ne hj hi hji1 hji2 false hy]
  exact congrArg (C.sym i hi) ((C.composable_iff j hj x y).mp h)

lemma sym_comp_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji1 : j ≠ i) (hji2 : j ≠ i + 1)
    {x y : S} (hx : C.IsFixed i hi x) (hy : C.IsFixed i hi y) (h : C.Composable j hj x y) :
    C.sym i hi (C.comp j hj x y h) =
      C.comp j hj (C.sym i hi x) (C.sym i hi y) (C.composable_sym_ne hi hj hji1 hji2 hx hy h) :=
  C.sym_comp_ne' hi hj hji1 hji2 hx hy h _

lemma sym_self_of_fixed {i : ℕ} (hi : 1 ≤ i) {x : S}
    (hx1 : C.IsFixed i hi x) (hx2 : C.IsFixed (i + 1) (by omega) x) :
    C.sym i hi x = x :=
  C.sym_self_of_fixed' hi hx1 hx2

lemma sym_braid {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + 2 ≤ j ∨ j + 2 ≤ i)
    {x : S} (hxi : C.IsFixed i hi x) (hxj : C.IsFixed j hj x) :
    C.sym i hi (C.sym j hj x) = C.sym j hj (C.sym i hi x) :=
  C.sym_braid' hi hj hij hxi hxj

lemma finite_dim (x : S) : ∃ k : ℕ, C.IsFixedAbove k x :=
  C.finite_dim' x

/-- Iterated symmetry $\Sigma\ i\ j\ x = s_{i+j-1} \cdots s_i x$ (`symcomp`, Section 4.3). -/
def symcomp (i : ℕ) (hi : 1 ≤ i) : ℕ → S → S
  | 0, x => x
  | j + 1, x => C.sym (i + j) (by omega) (symcomp i hi j x)

/-- Iterated reverse symmetry $\Theta\ i\ j\ x = \tilde{s}_i \cdots \tilde{s}_{i+j-1} x$
(`inv_symcomp`, Section 4.3). -/
def invSymcomp (i : ℕ) (hi : 1 ≤ i) : ℕ → S → S
  | 0, x => x
  | j + 1, x => invSymcomp i hi j (C.invSym (i + j) (by omega) x)

@[simp]
lemma symcomp_zero (i : ℕ) (hi : 1 ≤ i) (x : S) : C.symcomp i hi 0 x = x := rfl

@[simp]
lemma symcomp_succ (i : ℕ) (hi : 1 ≤ i) (j : ℕ) (x : S) :
    C.symcomp i hi (j + 1) x = C.sym (i + j) (by omega) (C.symcomp i hi j x) := rfl

@[simp]
lemma invSymcomp_zero (i : ℕ) (hi : 1 ≤ i) (x : S) : C.invSymcomp i hi 0 x = x := rfl

@[simp]
lemma invSymcomp_succ (i : ℕ) (hi : 1 ≤ i) (j : ℕ) (x : S) :
    C.invSymcomp i hi (j + 1) x =
      C.invSymcomp i hi j (C.invSym (i + j) (by omega) x) := rfl

/-- Morphism of single-set cubical $\omega$-categories: preserves faces, compositions, and typed
symmetries (`SS:SingleSetCubicalCategories`). -/
@[ext]
structure Morphism {S : Type u} {T : Type v}
    (C : SingleSetCubOmegaCat S) (D : SingleSetCubOmegaCat T) where
  /-- Underlying map on cells. -/
  toFun : S → T
  /-- Preservation of face maps in every direction $i \ge 1$. -/
  map_face' : ∀ (i : ℕ) (hi : 1 ≤ i) (α : Bool) (x : S),
    toFun (C.face i hi α x) = D.face i hi α (toFun x)
  /-- Preservation of partial composition in every direction $i \ge 1$. -/
  map_comp' : ∀ (i : ℕ) (hi : 1 ≤ i) {x y : S}
    (h : C.Composable i hi x y) (h' : D.Composable i hi (toFun x) (toFun y)),
    toFun (C.comp i hi x y h) = D.comp i hi (toFun x) (toFun y) h'
  /-- Preservation of typed symmetry maps: $f(s_i x) = s'_i(f x)$ for $x \in \Scal^i$. -/
  map_sym' : ∀ (i : ℕ) (hi : 1 ≤ i) {x : S},
    C.IsFixed i hi x → toFun (C.sym i hi x) = D.sym i hi (toFun x)

namespace Morphism

variable {T : Type v} {W : Type w}
  {C : SingleSetCubOmegaCat S} {D : SingleSetCubOmegaCat T} {E : SingleSetCubOmegaCat W}

lemma map_face (f : Morphism C D) (i : ℕ) (hi : 1 ≤ i) (α : Bool) (x : S) :
    f.toFun (C.face i hi α x) = D.face i hi α (f.toFun x) :=
  f.map_face' i hi α x

lemma map_isFixed (f : Morphism C D) {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsFixed i hi x) :
    D.IsFixed i hi (f.toFun x) := by
  rw [SingleSetCubOmegaCat.isFixed_iff, ← f.map_face, (C.isFixed_iff i hi x).mp hx]

lemma map_isFixedAbove (f : Morphism C D) {n : ℕ} {x : S} (hx : C.IsFixedAbove n x) :
    D.IsFixedAbove n (f.toFun x) :=
  fun i hi hi1 ↦ f.map_isFixed hi1 (hx i hi hi1)

lemma map_composable (f : Morphism C D) {i : ℕ} (hi : 1 ≤ i) {x y : S}
    (h : C.Composable i hi x y) : D.Composable i hi (f.toFun x) (f.toFun y) := by
  rw [D.composable_iff, ← f.map_face, ← f.map_face]
  exact congrArg f.toFun ((C.composable_iff i hi x y).mp h)

lemma map_comp (f : Morphism C D) (i : ℕ) (hi : 1 ≤ i) {x y : S} (h : C.Composable i hi x y)
    (h' : D.Composable i hi (f.toFun x) (f.toFun y) := f.map_composable hi h) :
    f.toFun (C.comp i hi x y h) = D.comp i hi (f.toFun x) (f.toFun y) h' :=
  f.map_comp' i hi h h'

lemma map_sym (f : Morphism C D) (i : ℕ) (hi : 1 ≤ i) {x : S} (hx : C.IsFixed i hi x) :
    f.toFun (C.sym i hi x) = D.sym i hi (f.toFun x) :=
  f.map_sym' i hi hx

/-- Morphisms in $\SinCat{\omega}$ preserve typed reverse symmetry maps (`L:LemmaInvSymPropMorph`):
$f(\tilde{s}_i x) = \tilde{s}'_i(f x)$ for $x \in \Scal^{i+1}$. -/
lemma invSym_map (f : Morphism C D) (i : ℕ) (hi : 1 ≤ i) {x : S}
    (hx : C.IsFixed (i + 1) (by omega) x) :
    f.toFun (C.invSym i hi x) = D.invSym i hi (f.toFun x) := by
  have hfix : C.IsFixed i hi (C.invSym i hi x) := C.invSym_fixed hi hx
  have hfixD : D.IsFixed i hi (f.toFun (C.invSym i hi x)) := f.map_isFixed hi hfix
  calc
    f.toFun (C.invSym i hi x)
        = D.invSym i hi (D.sym i hi (f.toFun (C.invSym i hi x))) :=
          (D.invSym_sym hi hfixD).symm
    _ = D.invSym i hi (f.toFun (C.sym i hi (C.invSym i hi x))) := by
          rw [f.map_sym i hi hfix]
    _ = D.invSym i hi (f.toFun x) := by
          rw [C.sym_invSym hi hx]

/-- Single-set category morphism induced in direction $i \ge 1$. -/
def toSingleSetCatMorphism (f : Morphism C D) (i : ℕ) (hi : 1 ≤ i) :
    SingleSetCat.Morphism (C.cat i hi) (D.cat i hi) where
  toFun := f.toFun
  map_face' := f.map_face' i hi
  map_comp' h h' := f.map_comp' i hi h h'

/-- Identity morphism on a single-set cubical $\omega$-category. -/
def id (C : SingleSetCubOmegaCat S) : Morphism C C where
  toFun x := x
  map_face' _ _ _ _ := rfl
  map_comp' := @fun _ _ _ _ _ _ ↦ rfl
  map_sym' := @fun _ _ _ _ ↦ rfl

/-- Composition of morphisms of single-set cubical $\omega$-categories. -/
def comp {E : SingleSetCubOmegaCat W} (g : Morphism D E) (f : Morphism C D) :
    Morphism C E where
  toFun := g.toFun ∘ f.toFun
  map_face' i hi α x := by simp only [Function.comp_apply, f.map_face, g.map_face]
  map_comp' i hi {x y} h h' := by
    simp only [Function.comp_apply]
    have h₁ := f.map_composable hi h
    rw [f.map_comp i hi h h₁, g.map_comp i hi h₁ h']
  map_sym' i hi {x} hx := by
    simp only [Function.comp_apply]
    rw [f.map_sym i hi hx, g.map_sym i hi (f.map_isFixed hi hx)]

end Morphism

/-- Bundled object of the category $\SinCat{\omega}$ of single-set cubical $\omega$-categories. -/
structure Obj : Type (u + 1) where
  /-- Underlying set of cells. -/
  Carrier : Type u
  /-- Single-set cubical $\omega$-category structure on `Carrier`. -/
  str : SingleSetCubOmegaCat Carrier

instance : CategoryTheory.Category Obj.{u} where
  Hom A B := Morphism A.str B.str
  id A := Morphism.id A.str
  comp f g := Morphism.comp g f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

private noncomputable def discreteCat : SingleSetCat Bool :=
  SingleSetCat.ofPartial (fun _ x ↦ x) (fun x _ _ ↦ x)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ h ↦ h) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ _ _ _ _ _ ↦ rfl)

private lemma discreteCat_comp {x y : Bool} (h : discreteCat.Composable x y) :
    discreteCat.comp x y h = x :=
  SingleSetCat.ofPartial_comp _ _ _ _ _ _ _ _ x y ((discreteCat.composable_iff x y).mp h) h

/-- Non-vacuity witness: discrete cubical $\omega$-category on `Bool` has distinct $0$-cells. -/
private noncomputable def discreteBool : SingleSetCubOmegaCat Bool where
  cat _ _ := discreteCat
  sym _ _ x := x
  invSym _ _ x := x
  face_comm' _ _ _ _ _ _ := rfl
  face_comp' := @fun _ _ _ _ _ _ _ _ h h' ↦ by
    change discreteCat.comp _ _ h = discreteCat.comp _ _ h'
    rw [discreteCat_comp, discreteCat_comp]
    rfl
  interchange' := @fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by
    rw [discreteCat_comp, discreteCat_comp, discreteCat_comp, discreteCat_comp]
  sym_fixed' _ _ _ := rfl
  invSym_fixed' _ _ _ := rfl
  invSym_sym' _ _ _ := rfl
  sym_invSym' _ _ _ := rfl
  face_sym_eq' _ _ _ _ := rfl
  face_sym_ne' _ _ _ _ _ _ _ := rfl
  sym_comp_succ' _ _ _ _ _ _ _ := rfl
  sym_comp_ne' _ _ _ _ _ _ _ _ _ _ := rfl
  sym_self_of_fixed' _ _ _ _ := rfl
  sym_braid' _ _ _ _ _ _ := rfl
  finite_dim' _ := ⟨0, fun _ _ _ ↦ rfl⟩

/-- Non-vacuity lemma for `SingleSetCubOmegaCat`: there exists a nontrivial single-set cubical
$\omega$-category. -/
lemma exists_nontrivial_singleSetCubOmegaCat :
    ∃ (S : Type) (_ : Nontrivial S) (_ : SingleSetCubOmegaCat S), True :=
  ⟨Bool, inferInstance, discreteBool, trivial⟩

end SingleSetCubOmegaCat

/-- A single-set cubical $N$-category (`SSS:DefCubSingleSetWithoutConn`): truncated single-set
structure with directions $1 \le i \le N$ and symmetries $1 \le i \le N - 1$. -/
@[ext]
structure SingleSetCubNCat (N : ℕ) (S : Type u) : Type u where
  /-- Single-set category structure in direction $1 \le i \le N$. -/
  cat : ∀ (i : ℕ), 1 ≤ i → i ≤ N → SingleSetCat S
  /-- Symmetry map $s_i : \Scal \to \Scal$ for $1 \le i \le N - 1$. -/
  sym : ∀ (i : ℕ), 1 ≤ i → i + 1 ≤ N → S → S
  /-- Reverse symmetry map $\tilde{s}_i : \Scal \to \Scal$ for $1 \le i \le N - 1$. -/
  invSym : ∀ (i : ℕ), 1 ≤ i → i + 1 ≤ N → S → S
  /-- Face commutativity in distinct directions ($1 \le i, j \le N$, $i \neq j$). -/
  face_comm' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) (hj : 1 ≤ j) (hjN : j ≤ N), i ≠ j →
    ∀ (α β : Bool) (x : S),
      (cat i hi hiN).face α ((cat j hj hjN).face β x) =
        (cat j hj hjN).face β ((cat i hi hiN).face α x)
  /-- Functoriality of faces with respect to compositions in distinct directions. -/
  face_comp' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) (hj : 1 ≤ j) (hjN : j ≤ N), i ≠ j →
    ∀ (α : Bool) {x y : S} (h : (cat j hj hjN).Composable x y)
      (h' : (cat j hj hjN).Composable ((cat i hi hiN).face α x) ((cat i hi hiN).face α y)),
      (cat i hi hiN).face α ((cat j hj hjN).comp x y h) =
        (cat j hj hjN).comp ((cat i hi hiN).face α x) ((cat i hi hiN).face α y) h'
  /-- Interchange law for distinct directions $i \neq j$. -/
  interchange' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) (hj : 1 ≤ j) (hjN : j ≤ N), i ≠ j →
    ∀ {w x y z : S}
      (hwx : (cat i hi hiN).Composable w x) (hyz : (cat i hi hiN).Composable y z)
      (hwy : (cat j hj hjN).Composable w y) (hxz : (cat j hj hjN).Composable x z)
      (hL : (cat j hj hjN).Composable
        ((cat i hi hiN).comp w x hwx) ((cat i hi hiN).comp y z hyz))
      (hR : (cat i hi hiN).Composable
        ((cat j hj hjN).comp w y hwy) ((cat j hj hjN).comp x z hxz)),
      (cat j hj hjN).comp ((cat i hi hiN).comp w x hwx) ((cat i hi hiN).comp y z hyz) hL =
        (cat i hi hiN).comp ((cat j hj hjN).comp w y hwy) ((cat j hj hjN).comp x z hxz) hR
  /-- Typing of symmetry: $s_i(\Scal^i) \subseteq \Scal^{i+1}$. -/
  sym_fixed' : ∀ {i : ℕ} (hi : 1 ≤ i) (hiN : i + 1 ≤ N) {x : S},
    (cat i hi (by omega)).IsId x → (cat (i + 1) (by omega) hiN).IsId (sym i hi hiN x)
  /-- Typing of reverse symmetry: $\tilde{s}_i(\Scal^{i+1}) \subseteq \Scal^i$. -/
  invSym_fixed' : ∀ {i : ℕ} (hi : 1 ≤ i) (hiN : i + 1 ≤ N) {x : S},
    (cat (i + 1) (by omega) hiN).IsId x → (cat i hi (by omega)).IsId (invSym i hi hiN x)
  /-- Left inverse law on fixed points: $\tilde{s}_i(s_i x) = x$ for $x \in \Scal^i$. -/
  invSym_sym' : ∀ {i : ℕ} (hi : 1 ≤ i) (hiN : i + 1 ≤ N) {x : S},
    (cat i hi (by omega)).IsId x → invSym i hi hiN (sym i hi hiN x) = x
  /-- Right inverse law on fixed points: $s_i(\tilde{s}_i y) = y$ for $y \in \Scal^{i+1}$. -/
  sym_invSym' : ∀ {i : ℕ} (hi : 1 ≤ i) (hiN : i + 1 ≤ N) {y : S},
    (cat (i + 1) (by omega) hiN).IsId y → sym i hi hiN (invSym i hi hiN y) = y
  /-- Face rotation at $i = j$: $\delta_j^\alpha s_j x = s_j \delta_{j+1}^\alpha x$. -/
  face_sym_eq' : ∀ {j : ℕ} (hj : 1 ≤ j) (hjN : j + 1 ≤ N) (α : Bool) {x : S},
    (cat j hj (by omega)).IsId x →
      (cat j hj (by omega)).face α (sym j hj hjN x) =
        sym j hj hjN ((cat (j + 1) (by omega) hjN).face α x)
  /-- Face compatibility ($i \neq j, j+1$). -/
  face_sym_ne' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) (hj : 1 ≤ j) (hjN : j + 1 ≤ N),
    i ≠ j → i ≠ j + 1 → (α : Bool) → ∀ {x : S}, (cat j hj (by omega)).IsId x →
      (cat i hi hiN).face α (sym j hj hjN x) = sym j hj hjN ((cat i hi hiN).face α x)
  /-- Symmetry distributes over $\circ_{i+1}$. -/
  sym_comp_succ' : ∀ {i : ℕ} (hi : 1 ≤ i) (hiN : i + 1 ≤ N) {x y : S},
    (cat i hi (by omega)).IsId x → (cat i hi (by omega)).IsId y →
    ∀ (h : (cat (i + 1) (by omega) hiN).Composable x y)
      (h' : (cat i hi (by omega)).Composable (sym i hi hiN x) (sym i hi hiN y)),
      sym i hi hiN ((cat (i + 1) (by omega) hiN).comp x y h) =
        (cat i hi (by omega)).comp (sym i hi hiN x) (sym i hi hiN y) h'
  /-- Symmetry distributes over $\circ_j$ ($j \neq i, i+1$). -/
  sym_comp_ne' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hiN : i + 1 ≤ N) (hj : 1 ≤ j) (hjN : j ≤ N),
    j ≠ i → j ≠ i + 1 → ∀ {x y : S},
    (cat i hi (by omega)).IsId x → (cat i hi (by omega)).IsId y →
    ∀ (h : (cat j hj hjN).Composable x y)
      (h' : (cat j hj hjN).Composable (sym i hi hiN x) (sym i hi hiN y)),
      sym i hi hiN ((cat j hj hjN).comp x y h) =
        (cat j hj hjN).comp (sym i hi hiN x) (sym i hi hiN y) h'
  /-- Dimensionality: $s_i x = x$ for $x \in \Scal^i \cap \Scal^{i+1}$. -/
  sym_self_of_fixed' : ∀ {i : ℕ} (hi : 1 ≤ i) (hiN : i + 1 ≤ N) {x : S},
    (cat i hi (by omega)).IsId x → (cat (i + 1) (by omega) hiN).IsId x → sym i hi hiN x = x
  /-- Symmetry braiding: $s_i s_j x = s_j s_i x$ for $|i - j| \ge 2$. -/
  sym_braid' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hiN : i + 1 ≤ N) (hj : 1 ≤ j) (hjN : j + 1 ≤ N),
    i + 2 ≤ j ∨ j + 2 ≤ i → ∀ {x : S},
    (cat i hi (by omega)).IsId x → (cat j hj (by omega)).IsId x →
      sym i hi hiN (sym j hj hjN x) = sym j hj hjN (sym i hi hiN x)

namespace SingleSetCubNCat

variable {N : ℕ} {S : Type u} (C : SingleSetCubNCat N S)

/-- Face map $\delta_i^\alpha : S \to S$ for $1 \le i \le N$. -/
abbrev face (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (α : Bool) (x : S) : S :=
  (C.cat i hi hiN).face α x

/-- Composability predicate $\Delta_i(x, y)$ for $1 \le i \le N$. -/
abbrev Composable (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x y : S) : Prop :=
  (C.cat i hi hiN).Composable x y

/-- Partial composition $x \circ_i y$ for $1 \le i \le N$. -/
noncomputable abbrev comp (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x y : S)
    (h : C.Composable i hi hiN x y) : S :=
  (C.cat i hi hiN).comp x y h

/-- Fixed-point predicate $x \in \Scal^i$ for $1 \le i \le N$. -/
abbrev IsFixed (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x : S) : Prop :=
  (C.cat i hi hiN).IsId x

lemma isFixed_iff (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x : S) :
    C.IsFixed i hi hiN x ↔ C.face i hi hiN false x = x :=
  Iff.rfl

lemma composable_iff (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x y : S) :
    C.Composable i hi hiN x y ↔ C.face i hi hiN true x = C.face i hi hiN false y :=
  (C.cat i hi hiN).composable_iff x y

/-- Fixed-point predicate $x \in \Scal^{m+1,\dots,N}$ for $m < k \le N$. -/
def IsFixedAbove (m : ℕ) (x : S) : Prop :=
  ∀ (k : ℕ), m < k → ∀ (hk1 : 1 ≤ k) (hkN : k ≤ N), C.IsFixed k hk1 hkN x

/-- Iterated symmetry $\Sigma\ i\ j\ x$ in a single-set cubical $N$-category
($i + j \le N$). -/
def symcomp (i : ℕ) (hi : 1 ≤ i) : ∀ (j : ℕ), i + j ≤ N → S → S
  | 0, _, x => x
  | j + 1, hij, x => C.sym (i + j) (by omega) hij (symcomp i hi j (by omega) x)

/-- Iterated reverse symmetry $\Theta\ i\ j\ x$ in a single-set cubical $N$-category
($i + j \le N$). -/
def invSymcomp (i : ℕ) (hi : 1 ≤ i) : ∀ (j : ℕ), i + j ≤ N → S → S
  | 0, _, x => x
  | j + 1, hij, x => invSymcomp i hi j (by omega) (C.invSym (i + j) (by omega) hij x)

/-- Morphism of single-set cubical $N$-categories. -/
@[ext]
structure Morphism {N : ℕ} {S : Type u} {T : Type v}
    (C : SingleSetCubNCat N S) (D : SingleSetCubNCat N T) where
  /-- Underlying map on cells. -/
  toFun : S → T
  /-- Preservation of face maps for $1 \le i \le N$. -/
  map_face' : ∀ (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (α : Bool) (x : S),
    toFun (C.face i hi hiN α x) = D.face i hi hiN α (toFun x)
  /-- Preservation of partial compositions for $1 \le i \le N$. -/
  map_comp' : ∀ (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) {x y : S}
    (h : C.Composable i hi hiN x y) (h' : D.Composable i hi hiN (toFun x) (toFun y)),
    toFun (C.comp i hi hiN x y h) = D.comp i hi hiN (toFun x) (toFun y) h'
  /-- Preservation of typed symmetry maps for $1 \le i \le N - 1$. -/
  map_sym' : ∀ (i : ℕ) (hi : 1 ≤ i) (hiN : i + 1 ≤ N) {x : S},
    C.IsFixed i hi (by omega) x → toFun (C.sym i hi hiN x) = D.sym i hi hiN (toFun x)

namespace Morphism

variable {T : Type v} {W : Type w}
  {C : SingleSetCubNCat N S} {D : SingleSetCubNCat N T} {E : SingleSetCubNCat N W}

lemma map_face (f : Morphism C D) (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (α : Bool) (x : S) :
    f.toFun (C.face i hi hiN α x) = D.face i hi hiN α (f.toFun x) :=
  f.map_face' i hi hiN α x

lemma map_isFixed (f : Morphism C D) {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) {x : S}
    (hx : C.IsFixed i hi hiN x) : D.IsFixed i hi hiN (f.toFun x) := by
  rw [SingleSetCubNCat.isFixed_iff, ← f.map_face, (C.isFixed_iff i hi hiN x).mp hx]

lemma map_composable (f : Morphism C D) {i : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) {x y : S}
    (h : C.Composable i hi hiN x y) : D.Composable i hi hiN (f.toFun x) (f.toFun y) := by
  rw [D.composable_iff, ← f.map_face, ← f.map_face]
  exact congrArg f.toFun ((C.composable_iff i hi hiN x y).mp h)

lemma map_comp (f : Morphism C D) (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) {x y : S}
    (h : C.Composable i hi hiN x y)
    (h' : D.Composable i hi hiN (f.toFun x) (f.toFun y) := f.map_composable hi hiN h) :
    f.toFun (C.comp i hi hiN x y h) = D.comp i hi hiN (f.toFun x) (f.toFun y) h' :=
  f.map_comp' i hi hiN h h'

lemma map_sym (f : Morphism C D) (i : ℕ) (hi : 1 ≤ i) (hiN : i + 1 ≤ N) {x : S}
    (hx : C.IsFixed i hi (by omega) x) :
    f.toFun (C.sym i hi hiN x) = D.sym i hi hiN (f.toFun x) :=
  f.map_sym' i hi hiN hx

/-- Morphisms in $\SinCat{N}$ preserve typed reverse symmetry maps ($1 \le i \le N - 1$). -/
lemma invSym_map (f : Morphism C D) (i : ℕ) (hi : 1 ≤ i) (hiN : i + 1 ≤ N) {x : S}
    (hx : C.IsFixed (i + 1) (by omega) hiN x) :
    f.toFun (C.invSym i hi hiN x) = D.invSym i hi hiN (f.toFun x) := by
  have hfix : C.IsFixed i hi (by omega) (C.invSym i hi hiN x) := C.invSym_fixed' hi hiN hx
  have hfixD : D.IsFixed i hi (by omega) (f.toFun (C.invSym i hi hiN x)) :=
    f.map_isFixed hi (by omega) hfix
  calc
    f.toFun (C.invSym i hi hiN x)
        = D.invSym i hi hiN (D.sym i hi hiN (f.toFun (C.invSym i hi hiN x))) :=
          (D.invSym_sym' hi hiN hfixD).symm
    _ = D.invSym i hi hiN (f.toFun (C.sym i hi hiN (C.invSym i hi hiN x))) := by
          rw [f.map_sym i hi hiN hfix]
    _ = D.invSym i hi hiN (f.toFun x) := by
          rw [C.sym_invSym' hi hiN hx]

/-- Identity morphism on a single-set cubical $N$-category. -/
def id (C : SingleSetCubNCat N S) : Morphism C C where
  toFun x := x
  map_face' _ _ _ _ _ := rfl
  map_comp' := @fun _ _ _ _ _ _ _ ↦ rfl
  map_sym' := @fun _ _ _ _ _ ↦ rfl

/-- Composition of morphisms of single-set cubical $N$-categories. -/
def comp {E : SingleSetCubNCat N W} (g : Morphism D E) (f : Morphism C D) :
    Morphism C E where
  toFun := g.toFun ∘ f.toFun
  map_face' i hi hiN α x := by simp only [Function.comp_apply, f.map_face, g.map_face]
  map_comp' i hi hiN {x y} h h' := by
    simp only [Function.comp_apply]
    have h₁ := f.map_composable hi hiN h
    rw [f.map_comp i hi hiN h h₁, g.map_comp i hi hiN h₁ h']
  map_sym' i hi hiN {x} hx := by
    simp only [Function.comp_apply]
    rw [f.map_sym i hi hiN hx, g.map_sym i hi hiN (f.map_isFixed hi (by omega) hx)]

end Morphism

/-- Bundled object of the category $\SinCat{N}$ of single-set cubical $N$-categories. -/
structure Obj (N : ℕ) : Type (u + 1) where
  /-- Underlying set of cells. -/
  Carrier : Type u
  /-- Single-set cubical $N$-category structure on `Carrier`. -/
  str : SingleSetCubNCat N Carrier

instance (N : ℕ) : CategoryTheory.Category (Obj.{u} N) where
  Hom A B := Morphism A.str B.str
  id A := Morphism.id A.str
  comp f g := Morphism.comp g f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

end SingleSetCubNCat

end Papers.arxiv_2401_10553
