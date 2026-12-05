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

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2401_10553.SingleSetCubical

/-!
# Properties of Symmetries, Fixed-Point Lattice, and Iterated Symmetries

This module proves the structural properties of symmetries, reverse symmetries, iterated
symmetries, and the fixed-point lattice for single-set cubical categories from Malbos,
Massacrier, and Struth (`arXiv:2401.10553v1`, Sections 2.2, 4.3, and 4.4):

1. **Lattice of Fixed Points** (`SSS:Lattice`): `IsFixedSet`, `HasDimAtMost`, contravariant
   inclusion $\Scal^I \subseteq \Scal^J$ ($I \supseteq J$), and
   $\bigcup_{n \ge 0} \Scal^{>n} = \Scal$.
2. **Symmetry & Reverse-Symmetry Laws**: `L:LemmaInvSymProp0` (i)–(iii) (with `sym_func1` from
   Section 4.4) and `L:LemmaInvSymProp` (i)–(v).
3. **Core Iterated Symmetries**: addition, fixed-point preservation, and mutual inverse laws for
   `symcomp` ($\Sigma$) and `invSymcomp` ($\Theta$).

## Main declarations

- `SingleSetCubOmegaCat.IsFixedSet`, `SingleSetCubOmegaCat.HasDimAtMost`
- `SingleSetCubOmegaCat.face_sym_succ`, `sym_comp_self`, `sym_yang_baxter`
- `SingleSetCubOmegaCat.face_invSym_eq`, `face_invSym_succ`, `face_invSym_ne`
- `SingleSetCubOmegaCat.invSym_comp_eq`, `invSym_comp_succ`, `invSym_comp_ne`
- `SingleSetCubOmegaCat.invSym_self_of_fixed`, `sym_invSym_braid`, `invSym_braid`
- `SingleSetCubOmegaCat.invSym_yang_baxter`
- `SingleSetCubOmegaCat.invSymcomp_symcomp`, `symcomp_invSymcomp`

## Source correspondence

Compiled source `formal_arXiv_ExtendedVersion_V1.tex`
(`arXiv:2401.10553v1`, Section 2.2 `\label{SS:SingleSetCubicalCategories}`):

- `\label{SSS:Lattice}`: `IsFixedSet`, `isFixedSet_mono`, `HasDimAtMost`, `finite_dim_union`.
- `\label{L:LemmaInvSymProp0}` (and Section 4.4 `sym_func1`): `face_sym_succ`, `sym_comp_self`,
  `sym_yang_baxter`.
- `\label{L:LemmaInvSymProp}`: items (i)–(v).

## Formalization Notes

None (note `L:LemmaInvSymProp0` (ii) prints $\Delta_j(x,y)$ where $\Delta_i(x,y)$ is intended,
as corrected by the authors in Section 4.4 `sym_func1`).
-/

@[expose] public section

namespace Papers.arxiv_2401_10553

universe u

namespace SingleSetCubOmegaCat

variable {S : Type u} (C : SingleSetCubOmegaCat S)

/-! ### Fixed-Point Lattice (`SSS:Lattice`) -/

/-- Fixed-point set $\Scal^I = \bigcap_{i \in I} \Scal^i$ for $I \subseteq \Nbb$. -/
def IsFixedSet (I : Set ℕ) (x : S) : Prop :=
  ∀ (i : ℕ), i ∈ I → ∀ (hi : 1 ≤ i), C.IsFixed i hi x

lemma isFixedSet_mono {I J : Set ℕ} (hJI : J ⊆ I) {x : S} (hx : C.IsFixedSet I x) :
    C.IsFixedSet J x :=
  fun i hi hi1 ↦ hx i (hJI hi) hi1

lemma isFixedAbove_iff_isFixedSet (n : ℕ) (x : S) :
    C.IsFixedAbove n x ↔ C.IsFixedSet {i : ℕ | n < i} x :=
  Iff.rfl

/-- A cell `x` has dimension at most `k` (`SSS:Lattice`) if it is fixed outside a set of
cardinality `k` of positive directions. -/
def HasDimAtMost (k : ℕ) (x : S) : Prop :=
  ∃ I : Finset ℕ, I.card = k ∧ ∀ i : ℕ, 1 ≤ i → i ∉ I → ∀ hi : 1 ≤ i, C.IsFixed i hi x

lemma hasDimAtMost_of_isFixedAbove {k : ℕ} {x : S} (hx : C.IsFixedAbove k x) :
    C.HasDimAtMost k x := by
  refine ⟨Finset.Icc 1 k, by simp, fun i hi1 hmem hi ↦ ?_⟩
  apply hx i _ hi
  simp only [Finset.mem_Icc, not_and, not_le] at hmem
  exact hmem hi1

lemma finite_dim_union (x : S) : ∃ n : ℕ, C.IsFixedAbove n x :=
  C.finite_dim x

/-! ### Symmetry Properties (`L:LemmaInvSymProp0`) -/

/-- `L:LemmaInvSymProp0` (i): $\delta_{j+1}^\alpha (s_j x) = s_j (\delta_j^\alpha x)$
for $x \in \Scal^j$. -/
lemma face_sym_succ {j : ℕ} (hj : 1 ≤ j) (α : Bool) {x : S} (hx : C.IsFixed j hj x) :
    C.face (j + 1) (by omega) α (C.sym j hj x) = C.sym j hj (C.face j hj α x) := by
  rw [(C.isFixed_iff_face (j + 1) (by omega) α _).mp (C.sym_fixed hj hx),
    (C.isFixed_iff_face j hj α x).mp hx]

lemma composable_sym_self {i : ℕ} (hi : 1 ≤ i) {x y : S}
    (hx : C.IsFixed i hi x) (hy : C.IsFixed i hi y) (h : C.Composable i hi x y) :
    C.Composable (i + 1) (by omega) (C.sym i hi x) (C.sym i hi y) := by
  obtain rfl : x = y := (C.cat i hi).eq_of_isId_composable hx hy h
  rw [C.composable_iff, (C.isFixed_iff_face (i + 1) (by omega) true _).mp (C.sym_fixed hi hx),
    (C.isFixed_iff_face (i + 1) (by omega) false _).mp (C.sym_fixed hi hx)]

/-- `L:LemmaInvSymProp0` (ii) / `sym_func1`: $s_i(x \circ_i y) = s_i x \circ_{i+1} s_i y$
for $x, y \in \Scal^i$ with $\Delta_i(x, y)$. -/
lemma sym_comp_self {i : ℕ} (hi : 1 ≤ i) {x y : S}
    (hx : C.IsFixed i hi x) (hy : C.IsFixed i hi y) (h : C.Composable i hi x y) :
    C.sym i hi (C.comp i hi x y h) =
      C.comp (i + 1) (by omega) (C.sym i hi x) (C.sym i hi y)
        (C.composable_sym_self hi hx hy h) := by
  obtain rfl : x = y := (C.cat i hi).eq_of_isId_composable hx hy h
  change C.sym i hi ((C.cat i hi).comp x x h) =
    (C.cat (i + 1) (by omega)).comp (C.sym i hi x) (C.sym i hi x) _
  rw [(C.cat i hi).comp_eq_of_isId_left hx h,
    (C.cat (i + 1) (by omega)).comp_eq_of_isId_left (C.sym_fixed hi hx)]

/-- `L:LemmaInvSymProp0` (iii): Yang-Baxter relation $s_i s_{i+1} s_i x = s_{i+1} s_i s_{i+1} x$
for $x \in \Scal^i \cap \Scal^{i+1}$. -/
lemma sym_yang_baxter {i : ℕ} (hi : 1 ≤ i) {x : S}
    (hx1 : C.IsFixed i hi x) (hx2 : C.IsFixed (i + 1) (by omega) x) :
    C.sym i hi (C.sym (i + 1) (by omega) (C.sym i hi x)) =
      C.sym (i + 1) (by omega) (C.sym i hi (C.sym (i + 1) (by omega) x)) := by
  have hsx : C.IsFixed i hi (C.sym (i + 1) (by omega) x) :=
    C.isFixed_sym_ne hi (by omega) (by omega) (by omega) hx2 hx1
  have hs1 : C.IsFixed (i + 1) (by omega) (C.sym i hi (C.sym (i + 1) (by omega) x)) :=
    C.sym_fixed hi hsx
  have hs2 : C.IsFixed (i + 2) (by omega) (C.sym i hi (C.sym (i + 1) (by omega) x)) :=
    C.isFixed_sym_ne (by omega) hi (by omega) (by omega) hsx (C.sym_fixed (by omega) hx2)
  rw [C.sym_self_of_fixed hi hx1 hx2]
  exact (C.sym_self_of_fixed (i := i + 1) (by omega) hs1 hs2).symm

/-! ### Reverse-Symmetry Properties (`L:LemmaInvSymProp`) -/

/-- `L:LemmaInvSymProp` (i), case $i = j$: $\delta_j^\alpha (\tilde{s}_j x) =
\tilde{s}_j (\delta_{j+1}^\alpha x)$ for $x \in \Scal^{j+1}$. -/
lemma face_invSym_eq {j : ℕ} (hj : 1 ≤ j) (α : Bool) {x : S}
    (hx : C.IsFixed (j + 1) (by omega) x) :
    C.face j hj α (C.invSym j hj x) =
      C.invSym j hj (C.face (j + 1) (by omega) α x) := by
  rw [(C.isFixed_iff_face j hj α _).mp (C.invSym_fixed hj hx),
    (C.isFixed_iff_face (j + 1) (by omega) α x).mp hx]

/-- `L:LemmaInvSymProp` (i), case $i = j + 1$: $\delta_{j+1}^\alpha (\tilde{s}_j x) =
\tilde{s}_j (\delta_j^\alpha x)$ for $x \in \Scal^{j+1}$. -/
lemma face_invSym_succ {j : ℕ} (hj : 1 ≤ j) (α : Bool) {x : S}
    (hx : C.IsFixed (j + 1) (by omega) x) :
    C.face (j + 1) (by omega) α (C.invSym j hj x) =
      C.invSym j hj (C.face j hj α x) := by
  have h1 : C.IsFixed j hj (C.face (j + 1) (by omega) α (C.invSym j hj x)) :=
    C.isFixed_face_ne hj (by omega) (by omega) α (C.invSym_fixed hj hx)
  calc
    C.face (j + 1) (by omega) α (C.invSym j hj x)
        = C.invSym j hj (C.sym j hj (C.face (j + 1) (by omega) α (C.invSym j hj x))) :=
          (C.invSym_sym hj h1).symm
    _ = C.invSym j hj (C.face j hj α (C.sym j hj (C.invSym j hj x))) := by
          rw [C.face_sym_eq hj α (C.invSym_fixed hj hx)]
    _ = C.invSym j hj (C.face j hj α x) := by
          rw [C.sym_invSym hj hx]

/-- `L:LemmaInvSymProp` (i), case $i \neq j, j+1$: $\delta_i^\alpha (\tilde{s}_j x) =
\tilde{s}_j (\delta_i^\alpha x)$ for $x \in \Scal^{j+1}$. -/
lemma face_invSym_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij1 : i ≠ j) (hij2 : i ≠ j + 1)
    (α : Bool) {x : S} (hx : C.IsFixed (j + 1) (by omega) x) :
    C.face i hi α (C.invSym j hj x) = C.invSym j hj (C.face i hi α x) := by
  have h1 : C.IsFixed j hj (C.face i hi α (C.invSym j hj x)) :=
    C.isFixed_face_ne hj hi hij1.symm α (C.invSym_fixed hj hx)
  calc
    C.face i hi α (C.invSym j hj x)
        = C.invSym j hj (C.sym j hj (C.face i hi α (C.invSym j hj x))) :=
          (C.invSym_sym hj h1).symm
    _ = C.invSym j hj (C.face i hi α (C.sym j hj (C.invSym j hj x))) := by
          rw [C.face_sym_ne hi hj hij1 hij2 α (C.invSym_fixed hj hx)]
    _ = C.invSym j hj (C.face i hi α x) := by
          rw [C.sym_invSym hj hx]

lemma isFixed_invSym_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij1 : i ≠ j) (hij2 : i ≠ j + 1)
    {x : S} (hxj : C.IsFixed (j + 1) (by omega) x) (hxi : C.IsFixed i hi x) :
    C.IsFixed i hi (C.invSym j hj x) := by
  rw [isFixed_iff, C.face_invSym_ne hi hj hij1 hij2 false hxj, (C.isFixed_iff i hi x).mp hxi]

lemma composable_invSym_eq {i : ℕ} (hi : 1 ≤ i) {x y : S}
    (hx : C.IsFixed (i + 1) (by omega) x) (hy : C.IsFixed (i + 1) (by omega) y)
    (h : C.Composable i hi x y) :
    C.Composable (i + 1) (by omega) (C.invSym i hi x) (C.invSym i hi y) := by
  rw [C.composable_iff, C.face_invSym_succ hi true hx, C.face_invSym_succ hi false hy]
  exact congrArg (C.invSym i hi) ((C.composable_iff i hi x y).mp h)

/-- `L:LemmaInvSymProp` (ii), case $j = i$:
$\tilde{s}_i(x \circ_i y) = \tilde{s}_i x \circ_{i+1} \tilde{s}_i y$
for $x, y \in \Scal^{i+1}$ and $\Delta_i(x, y)$. -/
lemma invSym_comp_eq {i : ℕ} (hi : 1 ≤ i) {x y : S}
    (hx : C.IsFixed (i + 1) (by omega) x) (hy : C.IsFixed (i + 1) (by omega) y)
    (h : C.Composable i hi x y) :
    C.invSym i hi (C.comp i hi x y h) =
      C.comp (i + 1) (by omega) (C.invSym i hi x) (C.invSym i hi y)
        (C.composable_invSym_eq hi hx hy h) := by
  have h1 : C.IsFixed i hi (C.invSym i hi x) := C.invSym_fixed hi hx
  have h2 : C.IsFixed i hi (C.invSym i hi y) := C.invSym_fixed hi hy
  have hfix : C.IsFixed i hi
      (C.comp (i + 1) (by omega) (C.invSym i hi x) (C.invSym i hi y)
        (C.composable_invSym_eq hi hx hy h)) :=
    C.isFixed_comp hi (by omega) h1 h2 _
  calc
    C.invSym i hi (C.comp i hi x y h)
        = C.invSym i hi (C.comp i hi (C.sym i hi (C.invSym i hi x))
            (C.sym i hi (C.invSym i hi y))
            (by rw [C.sym_invSym hi hx, C.sym_invSym hi hy]; exact h)) :=
          congrArg (C.invSym i hi) ((C.cat i hi).comp_congr_cells (C.sym_invSym hi hx).symm
            (C.sym_invSym hi hy).symm _ _)
    _ = C.invSym i hi (C.sym i hi
            (C.comp (i + 1) (by omega) (C.invSym i hi x) (C.invSym i hi y)
              (C.composable_invSym_eq hi hx hy h))) := by
          rw [← C.sym_comp_succ hi h1 h2]
    _ = C.comp (i + 1) (by omega) (C.invSym i hi x) (C.invSym i hi y)
          (C.composable_invSym_eq hi hx hy h) := C.invSym_sym hi hfix

lemma composable_invSym_succ {i : ℕ} (hi : 1 ≤ i) {x y : S}
    (hx : C.IsFixed (i + 1) (by omega) x) (hy : C.IsFixed (i + 1) (by omega) y)
    (h : C.Composable (i + 1) (by omega) x y) :
    C.Composable i hi (C.invSym i hi x) (C.invSym i hi y) := by
  obtain rfl : x = y := (C.cat (i + 1) (by omega)).eq_of_isId_composable hx hy h
  rw [C.composable_iff, (C.isFixed_iff_face i hi true _).mp (C.invSym_fixed hi hx),
    (C.isFixed_iff_face i hi false _).mp (C.invSym_fixed hi hx)]

/-- `L:LemmaInvSymProp` (ii), case $j = i + 1$:
$\tilde{s}_i(x \circ_{i+1} y) = \tilde{s}_i x \circ_i \tilde{s}_i y$
for $x, y \in \Scal^{i+1}$ and $\Delta_{i+1}(x, y)$. -/
lemma invSym_comp_succ {i : ℕ} (hi : 1 ≤ i) {x y : S}
    (hx : C.IsFixed (i + 1) (by omega) x) (hy : C.IsFixed (i + 1) (by omega) y)
    (h : C.Composable (i + 1) (by omega) x y) :
    C.invSym i hi (C.comp (i + 1) (by omega) x y h) =
      C.comp i hi (C.invSym i hi x) (C.invSym i hi y)
        (C.composable_invSym_succ hi hx hy h) := by
  obtain rfl : x = y := (C.cat (i + 1) (by omega)).eq_of_isId_composable hx hy h
  change C.invSym i hi ((C.cat (i + 1) (by omega)).comp x x h) =
    (C.cat i hi).comp (C.invSym i hi x) (C.invSym i hi x) _
  rw [(C.cat (i + 1) (by omega)).comp_eq_of_isId_left hx h,
    (C.cat i hi).comp_eq_of_isId_left (C.invSym_fixed hi hx)]

lemma composable_invSym_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji1 : j ≠ i) (hji2 : j ≠ i + 1)
    {x y : S} (hx : C.IsFixed (i + 1) (by omega) x) (hy : C.IsFixed (i + 1) (by omega) y)
    (h : C.Composable j hj x y) :
    C.Composable j hj (C.invSym i hi x) (C.invSym i hi y) := by
  rw [C.composable_iff, C.face_invSym_ne hj hi hji1 hji2 true hx,
    C.face_invSym_ne hj hi hji1 hji2 false hy]
  exact congrArg (C.invSym i hi) ((C.composable_iff j hj x y).mp h)

/-- `L:LemmaInvSymProp` (ii), case $j \neq i, i + 1$:
$\tilde{s}_i(x \circ_j y) = \tilde{s}_i x \circ_j \tilde{s}_i y$
for $x, y \in \Scal^{i+1}$ and $\Delta_j(x, y)$. -/
lemma invSym_comp_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji1 : j ≠ i) (hji2 : j ≠ i + 1)
    {x y : S} (hx : C.IsFixed (i + 1) (by omega) x) (hy : C.IsFixed (i + 1) (by omega) y)
    (h : C.Composable j hj x y) :
    C.invSym i hi (C.comp j hj x y h) =
      C.comp j hj (C.invSym i hi x) (C.invSym i hi y)
        (C.composable_invSym_ne hi hj hji1 hji2 hx hy h) := by
  have h1 : C.IsFixed i hi (C.invSym i hi x) := C.invSym_fixed hi hx
  have h2 : C.IsFixed i hi (C.invSym i hi y) := C.invSym_fixed hi hy
  have hfix : C.IsFixed i hi
      (C.comp j hj (C.invSym i hi x) (C.invSym i hi y)
        (C.composable_invSym_ne hi hj hji1 hji2 hx hy h)) :=
    C.isFixed_comp hi hj h1 h2 _
  calc
    C.invSym i hi (C.comp j hj x y h)
        = C.invSym i hi (C.comp j hj (C.sym i hi (C.invSym i hi x))
            (C.sym i hi (C.invSym i hi y))
            (by rw [C.sym_invSym hi hx, C.sym_invSym hi hy]; exact h)) :=
          congrArg (C.invSym i hi) ((C.cat j hj).comp_congr_cells (C.sym_invSym hi hx).symm
            (C.sym_invSym hi hy).symm _ _)
    _ = C.invSym i hi (C.sym i hi
            (C.comp j hj (C.invSym i hi x) (C.invSym i hi y)
              (C.composable_invSym_ne hi hj hji1 hji2 hx hy h))) := by
          rw [← C.sym_comp_ne hi hj hji1 hji2 h1 h2]
    _ = C.comp j hj (C.invSym i hi x) (C.invSym i hi y)
          (C.composable_invSym_ne hi hj hji1 hji2 hx hy h) := C.invSym_sym hi hfix

/-- `L:LemmaInvSymProp` (iii): $\tilde{s}_i x = x$ for $x \in \Scal^i \cap \Scal^{i+1}$. -/
lemma invSym_self_of_fixed {i : ℕ} (hi : 1 ≤ i) {x : S}
    (hx1 : C.IsFixed i hi x) (hx2 : C.IsFixed (i + 1) (by omega) x) :
    C.invSym i hi x = x := by
  calc
    C.invSym i hi x = C.invSym i hi (C.sym i hi x) := by rw [C.sym_self_of_fixed hi hx1 hx2]
    _ = x := C.invSym_sym hi hx1

/-- `L:LemmaInvSymProp` (iv), first relation: $s_i \tilde{s}_j x = \tilde{s}_j s_i x$
for $|i - j| \ge 2$ and $x \in \Scal^i \cap \Scal^{j+1}$. -/
lemma sym_invSym_braid {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + 2 ≤ j ∨ j + 2 ≤ i)
    {x : S} (hxi : C.IsFixed i hi x) (hxj : C.IsFixed (j + 1) (by omega) x) :
    C.sym i hi (C.invSym j hj x) = C.invSym j hj (C.sym i hi x) := by
  have h1 : C.IsFixed i hi (C.invSym j hj x) :=
    C.isFixed_invSym_ne hi hj (by omega) (by omega) hxj hxi
  have hfix : C.IsFixed j hj (C.sym i hi (C.invSym j hj x)) :=
    C.isFixed_sym_ne hj hi (by omega) (by omega) h1 (C.invSym_fixed hj hxj)
  calc
    C.sym i hi (C.invSym j hj x)
        = C.invSym j hj (C.sym j hj (C.sym i hi (C.invSym j hj x))) :=
          (C.invSym_sym hj hfix).symm
    _ = C.invSym j hj (C.sym i hi (C.sym j hj (C.invSym j hj x))) := by
          rw [C.sym_braid hj hi hij.symm (C.invSym_fixed hj hxj) h1]
    _ = C.invSym j hj (C.sym i hi x) := by
          rw [C.sym_invSym hj hxj]

/-- `L:LemmaInvSymProp` (iv), second relation: $\tilde{s}_i s_j y = s_j \tilde{s}_i y$
for $|i - j| \ge 2$ and $y \in \Scal^{i+1} \cap \Scal^j$. -/
lemma invSym_sym_braid {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + 2 ≤ j ∨ j + 2 ≤ i)
    {y : S} (hyi : C.IsFixed (i + 1) (by omega) y) (hyj : C.IsFixed j hj y) :
    C.invSym i hi (C.sym j hj y) = C.sym j hj (C.invSym i hi y) :=
  (C.sym_invSym_braid hj hi hij.symm hyj hyi).symm

/-- `L:LemmaInvSymProp` (iv), third relation:
$\tilde{s}_i \tilde{s}_j z = \tilde{s}_j \tilde{s}_i z$
for $|i - j| \ge 2$ and $z \in \Scal^{i+1} \cap \Scal^{j+1}$. -/
lemma invSym_braid {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + 2 ≤ j ∨ j + 2 ≤ i)
    {z : S} (hzi : C.IsFixed (i + 1) (by omega) z) (hzj : C.IsFixed (j + 1) (by omega) z) :
    C.invSym i hi (C.invSym j hj z) = C.invSym j hj (C.invSym i hi z) := by
  have hz_j : C.IsFixed j hj (C.invSym j hj z) := C.invSym_fixed hj hzj
  have hz_i1 : C.IsFixed (i + 1) (by omega) (C.invSym j hj z) :=
    C.isFixed_invSym_ne (by omega) hj (by omega) (by omega) hzj hzi
  have hL : C.IsFixed j hj (C.invSym i hi (C.invSym j hj z)) :=
    C.isFixed_invSym_ne hj hi (by omega) (by omega) hz_i1 hz_j
  calc
    C.invSym i hi (C.invSym j hj z)
        = C.invSym j hj (C.sym j hj (C.invSym i hi (C.invSym j hj z))) :=
          (C.invSym_sym hj hL).symm
    _ = C.invSym j hj (C.invSym i hi (C.sym j hj (C.invSym j hj z))) := by
          rw [C.sym_invSym_braid hj hi hij.symm hz_j hz_i1]
    _ = C.invSym j hj (C.invSym i hi z) := by
          rw [C.sym_invSym hj hzj]

/-- `L:LemmaInvSymProp` (v): dual Yang-Baxter relation
$\tilde{s}_i \tilde{s}_{i+1} \tilde{s}_i x = \tilde{s}_{i+1} \tilde{s}_i \tilde{s}_{i+1} x$
for $x \in \Scal^{i+1} \cap \Scal^{i+2}$. -/
lemma invSym_yang_baxter {i : ℕ} (hi : 1 ≤ i) {x : S}
    (hx1 : C.IsFixed (i + 1) (by omega) x) (hx2 : C.IsFixed (i + 2) (by omega) x) :
    C.invSym i hi (C.invSym (i + 1) (by omega) (C.invSym i hi x)) =
      C.invSym (i + 1) (by omega) (C.invSym i hi (C.invSym (i + 1) (by omega) x)) := by
  have h1 : C.IsFixed i hi (C.invSym i hi x) := C.invSym_fixed hi hx1
  have h2 : C.IsFixed (i + 2) (by omega) (C.invSym i hi x) :=
    C.isFixed_invSym_ne (by omega) hi (by omega) (by omega) hx1 hx2
  have h3 : C.IsFixed i hi (C.invSym (i + 1) (by omega) (C.invSym i hi x)) :=
    C.isFixed_invSym_ne hi (by omega) (by omega) (by omega) h2 h1
  have h4 : C.IsFixed (i + 1) (by omega) (C.invSym (i + 1) (by omega) (C.invSym i hi x)) :=
    C.invSym_fixed (by omega) h2
  rw [C.invSym_self_of_fixed (by omega) hx1 hx2, C.invSym_self_of_fixed hi h3 h4]

/-! ### Core Iterated Symmetries (`symcomp` and `invSymcomp`) -/

lemma sym_congr_idx {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i = j) (x : S) :
    C.sym i hi x = C.sym j hj x := by
  subst hij; rfl

lemma invSym_congr_idx {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i = j) (x : S) :
    C.invSym i hi x = C.invSym j hj x := by
  subst hij; rfl

lemma face_congr_idx {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i = j) (α : Bool) (x : S) :
    C.face i hi α x = C.face j hj α x := by
  subst hij; rfl

lemma isFixed_congr_idx {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i = j) {x : S}
    (h : C.IsFixed i hi x) : C.IsFixed j hj x := by
  subst hij; exact h

lemma symcomp_congr_idx {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i = j) (k : ℕ) (x : S) :
    C.symcomp i hi k x = C.symcomp j hj k x := by
  subst hij; rfl

lemma invSymcomp_congr_idx {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i = j) (k : ℕ) (x : S) :
    C.invSymcomp i hi k x = C.invSymcomp j hj k x := by
  subst hij; rfl

lemma symcomp_add (i : ℕ) (hi : 1 ≤ i) (a b : ℕ) (x : S) :
    C.symcomp i hi (a + b) x = C.symcomp (i + a) (by omega) b (C.symcomp i hi a x) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, symcomp_succ, symcomp_succ, ih]
    exact C.sym_congr_idx (by omega) (by omega) (Nat.add_assoc i a b).symm _

lemma invSymcomp_add (i : ℕ) (hi : 1 ≤ i) (a b : ℕ) (x : S) :
    C.invSymcomp i hi (a + b) x =
      C.invSymcomp i hi a (C.invSymcomp (i + a) (by omega) b x) := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, invSymcomp_succ, invSymcomp_succ,
      C.invSym_congr_idx (by omega) (by omega) (Nat.add_assoc i a b).symm]
    exact ih _

lemma symcomp_isFixed {i : ℕ} (hi : 1 ≤ i) (j : ℕ) {x : S} (hx : C.IsFixed i hi x) :
    C.IsFixed (i + j) (by omega) (C.symcomp i hi j x) := by
  induction j with
  | zero => exact hx
  | succ j ih => exact C.sym_fixed (i := i + j) (by omega) ih

lemma invSymcomp_isFixed {i : ℕ} (hi : 1 ≤ i) (j : ℕ) {y : S}
    (hy : C.IsFixed (i + j) (by omega) y) :
    C.IsFixed i hi (C.invSymcomp i hi j y) := by
  induction j generalizing y with
  | zero => exact hy
  | succ j ih =>
    rw [invSymcomp_succ]
    exact ih (C.invSym_fixed (i := i + j) (by omega) hy)

lemma isFixed_symcomp_of_lt {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) (hmi : m < i) (j : ℕ)
    {x : S} (hx : C.IsFixed i hi x) (hxm : C.IsFixed m hm x) :
    C.IsFixed m hm (C.symcomp i hi j x) := by
  induction j with
  | zero => exact hxm
  | succ j ih =>
    exact C.isFixed_sym_ne hm (j := i + j) (by omega) (by omega) (by omega)
      (C.symcomp_isFixed hi j hx) ih

lemma isFixed_symcomp_of_gt {m i j : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) (hjm : i + j < m)
    {x : S} (hx : C.IsFixed i hi x) (hxm : C.IsFixed m hm x) :
    C.IsFixed m hm (C.symcomp i hi j x) := by
  induction j with
  | zero => exact hxm
  | succ j ih =>
    exact C.isFixed_sym_ne hm (j := i + j) (by omega) (by omega) (by omega)
      (C.symcomp_isFixed hi j hx) (ih (by omega))

lemma isFixed_invSymcomp_of_lt {m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) (hmi : m < i) (j : ℕ)
    {y : S} (hy : C.IsFixed (i + j) (by omega) y) (hym : C.IsFixed m hm y) :
    C.IsFixed m hm (C.invSymcomp i hi j y) := by
  induction j generalizing y with
  | zero => exact hym
  | succ j ih =>
    rw [invSymcomp_succ]
    exact ih (C.invSym_fixed (i := i + j) (by omega) hy)
      (C.isFixed_invSym_ne hm (j := i + j) (by omega) (by omega) (by omega) hy hym)

lemma isFixed_invSymcomp_of_gt {m i j : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) (hjm : i + j < m)
    {y : S} (hy : C.IsFixed (i + j) (by omega) y) (hym : C.IsFixed m hm y) :
    C.IsFixed m hm (C.invSymcomp i hi j y) := by
  induction j generalizing y with
  | zero => exact hym
  | succ j ih =>
    rw [invSymcomp_succ]
    exact ih (by omega) (C.invSym_fixed (i := i + j) (by omega) hy)
      (C.isFixed_invSym_ne hm (j := i + j) (by omega) (by omega) (by omega) hy hym)

lemma invSymcomp_symcomp {i : ℕ} (hi : 1 ≤ i) (j : ℕ) {x : S} (hx : C.IsFixed i hi x) :
    C.invSymcomp i hi j (C.symcomp i hi j x) = x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [invSymcomp_succ, symcomp_succ, C.invSym_sym (i := i + j) (by omega)
      (C.symcomp_isFixed hi j hx)]
    exact ih

lemma symcomp_invSymcomp {i : ℕ} (hi : 1 ≤ i) (j : ℕ) {y : S}
    (hy : C.IsFixed (i + j) (by omega) y) :
    C.symcomp i hi j (C.invSymcomp i hi j y) = y := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [symcomp_succ, invSymcomp_succ, ih (C.invSym_fixed (i := i + j) (by omega) hy),
      C.sym_invSym (i := i + j) (by omega) hy]

end SingleSetCubOmegaCat

end Papers.arxiv_2401_10553
