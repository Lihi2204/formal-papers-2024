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

public import Papers.arxiv_2401_10553.SingleSetTruncations

/-!
# Single-Set Cubical Categories with Connections

This module formalizes single-set cubical $\omega$-categories and $n$-categories with connections
from Malbos, Massacrier, and Struth (`arXiv:2401.10553v3`, Sections 2.3 and 4.5):

1. `SingleSetCubOmegaConnCatBase`, `SingleSetCubOmegaConnCat`, `SingleSetCubOmegaConnCat.Morphism`,
   `SingleSetCubOmegaConnCat.Obj`: $\omega$-categories with connections $\gamma_i^\alpha$,
   isolating `conn_assoc'`.
2. `SingleSetCubOmegaConnCatBase` connection lemmas (`L:LemmaInvConnProp0`): opposite faces
   `face_conn_opp_self`, `face_conn_opp_succ`, interchanged corner laws, `conn_sym_braid`,
   `conn_invSym_braid`, and `invSym_invSym_conn_eq`.
3. `SingleSetCubNConnCat`, `SingleSetCubNConnCat.Morphism`, `SingleSetCubNConnCat.Obj`, and
   truncations `SingleSetCubNConnCat.truncNConnCat`, `SingleSetCubOmegaConnCat.truncOmegaConnCat`.

## Source correspondence

Compiled source `formal_arXiv_ExtendedVersion_V1.tex`
(`arXiv:2401.10553v3`, Sections 2.3 and 4.5): `\label{SSS:DefCubSingleSetWithConn}`, and
truncations $U^n_m, U_m$.

## Formalization Notes

- In `\label{SSS:DefCubSingleSetWithConn}`, `SingleSetCubOmegaConnCat` adds `conn_assoc'`
  ($\gamma_i^\alpha \gamma_{i+1}^\alpha x = \gamma_{i+1}^\alpha s_i \gamma_{i+1}^\alpha x$ for
  $x \in \Scal^{i,i+1}$), missing in the source and separated from `SingleSetCubOmegaConnCatBase`.
- In `\label{L:LemmaInvConnProp0}` (i), $x \in \Scal^j$ replaces $x \in \Scal^i$.
- In `\label{L:LemmaInvConnProp0}` (ii), the unused hypothesis $j \neq i, i+1$ is omitted.
-/

@[expose] public section

namespace Papers.arxiv_2401_10553

open CategoryTheory

universe u v w

/-- Single-set cubical $\omega$-category with connections $\gamma_i^\alpha$ satisfying axioms
(i)–(vi) of `SSS:DefCubSingleSetWithConn` without 3-connection associativity. -/
@[ext]
structure SingleSetCubOmegaConnCatBase (S : Type u) extends SingleSetCubOmegaCat S where
  /-- Connection map $\gamma_i^\alpha : S \to S$ for $i \ge 1$ (typed on $\Scal^i$). -/
  conn : ∀ (i : ℕ), 1 ≤ i → Bool → S → S
  /-- Diagonal face of a connection: $\delta_j^\alpha \gamma_j^\alpha x = x$. -/
  face_conn_self' : ∀ {j : ℕ} (hj : 1 ≤ j) (α : Bool) {x : S},
    (cat j hj).IsId x → (cat j hj).face α (conn j hj α x) = x
  /-- Shifted face of a connection: $\delta_{j+1}^\alpha \gamma_j^\alpha x = s_j x$. -/
  face_conn_succ' : ∀ {j : ℕ} (hj : 1 ≤ j) (α : Bool) {x : S},
    (cat j hj).IsId x → (cat (j + 1) (by omega)).face α (conn j hj α x) = sym j hj x
  /-- Face commutation ($i \neq j, j+1$). -/
  face_conn_ne' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j), i ≠ j → i ≠ j + 1 → ∀ (α β : Bool)
    {x : S}, (cat j hj).IsId x →
      (cat i hi).face α (conn j hj β x) = conn j hj β ((cat i hi).face α x)
  /-- Positive corner axiom for $\gamma_i^+(x \circ_{i+1} y)$. -/
  conn_comp_succ_true' : ∀ {i : ℕ} (hi : 1 ≤ i) {x y : S}, (cat i hi).IsId x →
    (cat i hi).IsId y → ∀ (h : (cat (i + 1) (by omega)).Composable x y)
      (h1 : (cat (i + 1) (by omega)).Composable (conn i hi true x) (sym i hi x))
      (h2 : (cat (i + 1) (by omega)).Composable x (conn i hi true y))
      (h3 : (cat i hi).Composable
        ((cat (i + 1) (by omega)).comp (conn i hi true x) (sym i hi x) h1)
        ((cat (i + 1) (by omega)).comp x (conn i hi true y) h2)),
      conn i hi true ((cat (i + 1) (by omega)).comp x y h) = (cat i hi).comp
        ((cat (i + 1) (by omega)).comp (conn i hi true x) (sym i hi x) h1)
        ((cat (i + 1) (by omega)).comp x (conn i hi true y) h2) h3
  /-- Negative corner axiom for $\gamma_i^-(x \circ_{i+1} y)$. -/
  conn_comp_succ_false' : ∀ {i : ℕ} (hi : 1 ≤ i) {x y : S}, (cat i hi).IsId x →
    (cat i hi).IsId y → ∀ (h : (cat (i + 1) (by omega)).Composable x y)
      (h1 : (cat (i + 1) (by omega)).Composable (conn i hi false x) y)
      (h2 : (cat (i + 1) (by omega)).Composable (sym i hi y) (conn i hi false y))
      (h3 : (cat i hi).Composable
        ((cat (i + 1) (by omega)).comp (conn i hi false x) y h1)
        ((cat (i + 1) (by omega)).comp (sym i hi y) (conn i hi false y) h2)),
      conn i hi false ((cat (i + 1) (by omega)).comp x y h) = (cat i hi).comp
        ((cat (i + 1) (by omega)).comp (conn i hi false x) y h1)
        ((cat (i + 1) (by omega)).comp (sym i hi y) (conn i hi false y) h2) h3
  /-- Connection preserves composition in distinct directions ($j \neq i, i+1$). -/
  conn_comp_ne' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j), j ≠ i → j ≠ i + 1 → ∀ (α : Bool)
    {x y : S}, (cat i hi).IsId x → (cat i hi).IsId y → ∀ (h : (cat j hj).Composable x y)
      (h' : (cat j hj).Composable (conn i hi α x) (conn i hi α y)),
      conn i hi α ((cat j hj).comp x y h) = (cat j hj).comp (conn i hi α x) (conn i hi α y) h'
  /-- Stability of connection: $\gamma_i^\alpha x = x$ for $x \in \Scal^{i,i+1}$. -/
  conn_self_of_fixed' : ∀ {i : ℕ} (hi : 1 ≤ i) (α : Bool) {x : S},
    (cat i hi).IsId x → (cat (i + 1) (by omega)).IsId x → conn i hi α x = x
  /-- First zigzag law: $\gamma_i^+ x \circ_{i+1} \gamma_i^- x = x$. -/
  conn_zigzag_succ' : ∀ {i : ℕ} (hi : 1 ≤ i) {x : S}, (cat i hi).IsId x →
    ∀ (h : (cat (i + 1) (by omega)).Composable (conn i hi true x) (conn i hi false x)),
      (cat (i + 1) (by omega)).comp (conn i hi true x) (conn i hi false x) h = x
  /-- Second zigzag law: $\gamma_i^+ x \circ_i \gamma_i^- x = s_i x$. -/
  conn_zigzag_self' : ∀ {i : ℕ} (hi : 1 ≤ i) {x : S}, (cat i hi).IsId x →
    ∀ (h : (cat i hi).Composable (conn i hi true x) (conn i hi false x)),
      (cat i hi).comp (conn i hi true x) (conn i hi false x) h = sym i hi x
  /-- Connection braiding ($|i - j| \ge 2$). -/
  conn_braid' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j), i + 2 ≤ j ∨ j + 2 ≤ i → ∀ (α β : Bool)
    {x : S}, (cat i hi).IsId x → (cat j hj).IsId x →
      conn i hi α (conn j hj β x) = conn j hj β (conn i hi α x)
  /-- Connection shift law: $s_{i+1} s_i \gamma_{i+1}^\alpha x = \gamma_i^\alpha s_{i+1} x$. -/
  conn_shift' : ∀ {i : ℕ} (hi : 1 ≤ i) (α : Bool) {x : S}, (cat i hi).IsId x →
    (cat (i + 1) (by omega)).IsId x →
      sym (i + 1) (by omega) (sym i hi (conn (i + 1) (by omega) α x)) =
        conn i hi α (sym (i + 1) (by omega) x)

namespace SingleSetCubOmegaConnCatBase

variable {S : Type u} (C : SingleSetCubOmegaConnCatBase S)

/-- Face map $\delta_i^\alpha : S \to S$ in direction $i \ge 1$. -/
abbrev face (i : ℕ) (hi : 1 ≤ i) (α : Bool) (x : S) : S := C.toSingleSetCubOmegaCat.face i hi α x

/-- Composability predicate $\Delta_i(x, y)$ in direction $i \ge 1$. -/
abbrev Composable (i : ℕ) (hi : 1 ≤ i) (x y : S) : Prop :=
  C.toSingleSetCubOmegaCat.Composable i hi x y

/-- Partial composition $x \circ_i y$ in direction $i \ge 1$. -/
noncomputable abbrev comp (i : ℕ) (hi : 1 ≤ i) (x y : S) (h : C.Composable i hi x y) : S :=
  C.toSingleSetCubOmegaCat.comp i hi x y h

/-- Fixed-point predicate $x \in \Scal^i$ ($\delta_i^- x = x$). -/
abbrev IsFixed (i : ℕ) (hi : 1 ≤ i) (x : S) : Prop := C.toSingleSetCubOmegaCat.IsFixed i hi x

/-- Upper fixed-point predicate $x \in \Scal^{>n}$. -/
abbrev IsFixedAbove (n : ℕ) (x : S) : Prop := C.toSingleSetCubOmegaCat.IsFixedAbove n x

lemma isFixed_iff (i : ℕ) (hi : 1 ≤ i) (x : S) : C.IsFixed i hi x ↔ C.face i hi false x = x :=
  Iff.rfl

lemma composable_iff (i : ℕ) (hi : 1 ≤ i) (x y : S) :
    C.Composable i hi x y ↔ C.face i hi true x = C.face i hi false y :=
  C.toSingleSetCubOmegaCat.composable_iff i hi x y

private lemma face_comp_left {i : ℕ} (hi : 1 ≤ i) {x y : S} (h : C.Composable i hi x y) :
    C.face i hi false (C.comp i hi x y h) = C.face i hi false x := (C.cat i hi).face_comp_left h

private lemma face_comp_right {i : ℕ} (hi : 1 ≤ i) {x y : S} (h : C.Composable i hi x y) :
    C.face i hi true (C.comp i hi x y h) = C.face i hi true y := (C.cat i hi).face_comp_right h

private lemma face_comp {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) (α : Bool) {x y : S}
    (h : C.Composable j hj x y) : C.face i hi α (C.comp j hj x y h) = C.comp j hj
      (C.face i hi α x) (C.face i hi α y)
      (C.toSingleSetCubOmegaCat.composable_face hi hj hij α h) :=
  C.toSingleSetCubOmegaCat.face_comp hi hj hij α h

private lemma face_sym_eq_face_succ {j : ℕ} (hj : 1 ≤ j) (α : Bool) {x : S}
    (hx : C.IsFixed j hj x) : C.face j hj α (C.sym j hj x) = C.face (j + 1) (by omega) α x :=
  (C.toSingleSetCubOmegaCat.face_sym_eq hj α hx).trans (C.toSingleSetCubOmegaCat.sym_self_of_fixed
    hj (C.toSingleSetCubOmegaCat.isFixed_face_ne hj (by omega) (by omega) α hx)
    (C.toSingleSetCubOmegaCat.isFixed_face_self (j + 1) (by omega) α x))

lemma face_conn_self {j : ℕ} (hj : 1 ≤ j) (α : Bool) {x : S} (hx : C.IsFixed j hj x) :
    C.face j hj α (C.conn j hj α x) = x := C.face_conn_self' hj α hx

lemma face_conn_succ {j : ℕ} (hj : 1 ≤ j) (α : Bool) {x : S} (hx : C.IsFixed j hj x) :
    C.face (j + 1) (by omega) α (C.conn j hj α x) = C.sym j hj x := C.face_conn_succ' hj α hx

lemma face_conn_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij1 : i ≠ j) (hij2 : i ≠ j + 1)
    (α β : Bool) {x : S} (hx : C.IsFixed j hj x) :
    C.face i hi α (C.conn j hj β x) = C.conn j hj β (C.face i hi α x) :=
  C.face_conn_ne' hi hj hij1 hij2 α β hx

lemma isFixed_conn_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij1 : i ≠ j) (hij2 : i ≠ j + 1)
    (β : Bool) {x : S} (hxj : C.IsFixed j hj x) (hxi : C.IsFixed i hi x) :
    C.IsFixed i hi (C.conn j hj β x) := by
  rw [C.isFixed_iff, C.face_conn_ne hi hj hij1 hij2 false β hxj, (C.isFixed_iff i hi x).mp hxi]

lemma isFixedAbove_conn {m i : ℕ} (hi : 1 ≤ i) (hiM : i + 1 ≤ m) (α : Bool) {x : S}
    (hx : C.IsFixedAbove m x) (hfix : C.IsFixed i hi x) : C.IsFixedAbove m (C.conn i hi α x) :=
  fun k hk hk1 ↦ C.isFixed_conn_ne hk1 hi (by omega) (by omega) α hfix (hx k hk hk1)

lemma composable_conn_zigzag_succ {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsFixed i hi x) :
    C.Composable (i + 1) (by omega) (C.conn i hi true x) (C.conn i hi false x) := by
  rw [C.composable_iff, C.face_conn_succ hi true hx, C.face_conn_succ hi false hx]

lemma conn_zigzag_succ {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsFixed i hi x) :
    C.comp (i + 1) (by omega) (C.conn i hi true x) (C.conn i hi false x)
      (C.composable_conn_zigzag_succ hi hx) = x := C.conn_zigzag_succ' hi hx _

lemma composable_conn_zigzag_self {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsFixed i hi x) :
    C.Composable i hi (C.conn i hi true x) (C.conn i hi false x) := by
  rw [C.composable_iff, C.face_conn_self hi true hx, C.face_conn_self hi false hx]

lemma conn_zigzag_self {i : ℕ} (hi : 1 ≤ i) {x : S} (hx : C.IsFixed i hi x) :
    C.comp i hi (C.conn i hi true x) (C.conn i hi false x)
      (C.composable_conn_zigzag_self hi hx) = C.sym i hi x := C.conn_zigzag_self' hi hx _

/-- `L:LemmaInvConnProp0` (i), first equation (typed on $\Scal^j$):
$\delta_j^\alpha \gamma_j^{-\alpha} x = \delta_{j+1}^\alpha x$ for $x \in \Scal^j$. -/
lemma face_conn_opp_self {j : ℕ} (hj : 1 ≤ j) (α : Bool) {x : S} (hx : C.IsFixed j hj x) :
    C.face j hj α (C.conn j hj (!α) x) = C.face (j + 1) (by omega) α x := by
  cases α
  · rw [Bool.not_false, ← C.face_comp_left hj (C.composable_conn_zigzag_self hj hx),
      C.conn_zigzag_self hj hx, C.face_sym_eq_face_succ hj false hx]
  · rw [Bool.not_true, ← C.face_comp_right hj (C.composable_conn_zigzag_self hj hx),
      C.conn_zigzag_self hj hx, C.face_sym_eq_face_succ hj true hx]

/-- `L:LemmaInvConnProp0` (i), second equation (typed on $\Scal^j$):
$\delta_{j+1}^\alpha \gamma_j^{-\alpha} x = \delta_{j+1}^\alpha x$ for $x \in \Scal^j$. -/
lemma face_conn_opp_succ {j : ℕ} (hj : 1 ≤ j) (α : Bool) {x : S} (hx : C.IsFixed j hj x) :
    C.face (j + 1) (by omega) α (C.conn j hj (!α) x) = C.face (j + 1) (by omega) α x := by
  cases α
  · rw [Bool.not_false, ← C.face_comp_left (by omega) (C.composable_conn_zigzag_succ hj hx),
      C.conn_zigzag_succ hj hx]
  · rw [Bool.not_true, ← C.face_comp_right (by omega) (C.composable_conn_zigzag_succ hj hx),
      C.conn_zigzag_succ hj hx]

private lemma comp_eq_left_of_face {i : ℕ} (hi : 1 ≤ i) {x a b : S} (ha : a = x)
    (hb : b = C.face i hi true x) (h : C.Composable i hi a b) : C.comp i hi a b h = x :=
  ((C.cat i hi).comp_congr_cells ha hb h ((C.cat i hi).composable_tgt x)).trans
    ((C.cat i hi).comp_tgt x _)

private lemma comp_eq_right_of_face {i : ℕ} (hi : 1 ≤ i) {y a b : S} (ha : a = C.face i hi false y)
    (hb : b = y) (h : C.Composable i hi a b) : C.comp i hi a b h = y :=
  ((C.cat i hi).comp_congr_cells ha hb h ((C.cat i hi).composable_src y)).trans
    ((C.cat i hi).src_comp y _)

lemma conn_comp_succ_true {i : ℕ} (hi : 1 ≤ i) {x y : S} (hx : C.IsFixed i hi x)
    (hy : C.IsFixed i hi y) (h : C.Composable (i + 1) (by omega) x y) :
    C.conn i hi true (C.comp (i + 1) (by omega) x y h) = C.comp i hi
      (C.comp (i + 1) (by omega) (C.conn i hi true x) (C.sym i hi x) (by
        rw [C.composable_iff, C.face_conn_succ hi true hx]
        exact ((C.toSingleSetCubOmegaCat.isFixed_iff_face (i + 1) (by omega) false _).mp
          (C.toSingleSetCubOmegaCat.sym_fixed hi hx)).symm))
      (C.comp (i + 1) (by omega) x (C.conn i hi true y) (by
        rw [C.composable_iff]
        exact ((C.composable_iff (i + 1) (by omega) x y).mp h).trans
          (C.face_conn_opp_succ hi false hy).symm))
      (by
        rw [C.composable_iff, C.face_comp hi (by omega) (by omega) true,
          C.face_comp hi (by omega) (by omega) false]
        exact (C.comp_eq_left_of_face (by omega) (C.face_conn_self hi true hx)
            (C.face_sym_eq_face_succ hi true hx) _).trans
          (C.comp_eq_left_of_face (by omega) hx ((C.face_conn_opp_self hi false hy).trans
            ((C.composable_iff (i + 1) (by omega) x y).mp h).symm) _).symm) :=
  C.conn_comp_succ_true' hi hx hy h _ _ _

lemma conn_comp_succ_false {i : ℕ} (hi : 1 ≤ i) {x y : S} (hx : C.IsFixed i hi x)
    (hy : C.IsFixed i hi y) (h : C.Composable (i + 1) (by omega) x y) :
    C.conn i hi false (C.comp (i + 1) (by omega) x y h) = C.comp i hi
      (C.comp (i + 1) (by omega) (C.conn i hi false x) y (by
        rw [C.composable_iff]
        exact (C.face_conn_opp_succ hi true hx).trans
          ((C.composable_iff (i + 1) (by omega) x y).mp h)))
      (C.comp (i + 1) (by omega) (C.sym i hi y) (C.conn i hi false y) (by
        rw [C.composable_iff, C.face_conn_succ hi false hy]
        exact (C.toSingleSetCubOmegaCat.isFixed_iff_face (i + 1) (by omega) true _).mp
          (C.toSingleSetCubOmegaCat.sym_fixed hi hy)))
      (by
        rw [C.composable_iff, C.face_comp hi (by omega) (by omega) true,
          C.face_comp hi (by omega) (by omega) false]
        exact (C.comp_eq_right_of_face (by omega) ((C.face_conn_opp_self hi true hx).trans
            ((C.composable_iff (i + 1) (by omega) x y).mp h))
            ((C.toSingleSetCubOmegaCat.isFixed_iff_face i hi true y).mp hy) _).trans
          (C.comp_eq_right_of_face (by omega) (C.face_sym_eq_face_succ hi false hy)
            (C.face_conn_self hi false hy) _).symm) :=
  C.conn_comp_succ_false' hi hx hy h _ _ _

lemma composable_conn_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji1 : j ≠ i) (hji2 : j ≠ i + 1)
    (α : Bool) {x y : S} (hx : C.IsFixed i hi x) (hy : C.IsFixed i hi y)
    (h : C.Composable j hj x y) : C.Composable j hj (C.conn i hi α x) (C.conn i hi α y) := by
  rw [C.composable_iff, C.face_conn_ne hj hi hji1 hji2 true α hx,
    C.face_conn_ne hj hi hji1 hji2 false α hy]
  exact congrArg (C.conn i hi α) ((C.composable_iff j hj x y).mp h)

lemma conn_comp_ne {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hji1 : j ≠ i) (hji2 : j ≠ i + 1)
    (α : Bool) {x y : S} (hx : C.IsFixed i hi x) (hy : C.IsFixed i hi y)
    (h : C.Composable j hj x y) : C.conn i hi α (C.comp j hj x y h) =
      C.comp j hj (C.conn i hi α x) (C.conn i hi α y)
        (C.composable_conn_ne hi hj hji1 hji2 α hx hy h) :=
  C.conn_comp_ne' hi hj hji1 hji2 α hx hy h _

lemma conn_self_of_fixed {i : ℕ} (hi : 1 ≤ i) (α : Bool) {x : S} (hx1 : C.IsFixed i hi x)
    (hx2 : C.IsFixed (i + 1) (by omega) x) : C.conn i hi α x = x :=
  C.conn_self_of_fixed' hi α hx1 hx2

lemma conn_braid {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + 2 ≤ j ∨ j + 2 ≤ i)
    (α β : Bool) {x : S} (hxi : C.IsFixed i hi x) (hxj : C.IsFixed j hj x) :
    C.conn i hi α (C.conn j hj β x) = C.conn j hj β (C.conn i hi α x) :=
  C.conn_braid' hi hj hij α β hxi hxj

lemma conn_shift {i : ℕ} (hi : 1 ≤ i) (α : Bool) {x : S} (hx1 : C.IsFixed i hi x)
    (hx2 : C.IsFixed (i + 1) (by omega) x) :
    C.sym (i + 1) (by omega) (C.sym i hi (C.conn (i + 1) (by omega) α x)) =
      C.conn i hi α (C.sym (i + 1) (by omega) x) := C.conn_shift' hi α hx1 hx2

/-- `L:LemmaInvConnProp0` (ii), positive corner via interchange:
$\gamma_i^+(x \circ_{i+1} y) = (\gamma_i^+ x \circ_i x) \circ_{i+1}
(s_i x \circ_i \gamma_i^+ y)$ for $x, y \in \Scal^i$ with $\Delta_{i+1}(x, y)$. -/
lemma conn_comp_succ_true_interchange {i : ℕ} (hi : 1 ≤ i) {x y : S} (hx : C.IsFixed i hi x)
    (hy : C.IsFixed i hi y) (h : C.Composable (i + 1) (by omega) x y) :
    C.conn i hi true (C.comp (i + 1) (by omega) x y h) = C.comp (i + 1) (by omega)
      (C.comp i hi (C.conn i hi true x) x (by
        rw [C.composable_iff, C.face_conn_self hi true hx]; exact hx.symm))
      (C.comp i hi (C.sym i hi x) (C.conn i hi true y) (by
        rw [C.composable_iff, C.face_sym_eq_face_succ hi true hx]
        exact ((C.composable_iff (i + 1) (by omega) x y).mp h).trans
          (C.face_conn_opp_self hi false hy).symm))
      (by
        rw [C.composable_iff, C.face_comp (by omega) hi (by omega) true,
          C.face_comp (by omega) hi (by omega) false]
        have hsym := (C.toSingleSetCubOmegaCat.isFixed_iff_face (i + 1) (by omega) false _).mp
          (C.toSingleSetCubOmegaCat.sym_fixed hi hx)
        exact (C.cat i hi).comp_congr_cells ((C.face_conn_succ hi true hx).trans hsym.symm)
          (((C.composable_iff (i + 1) (by omega) x y).mp h).trans
            (C.face_conn_opp_succ hi false hy).symm) _ _) := by
  rw [C.conn_comp_succ_true hi hx hy h]
  exact C.toSingleSetCubOmegaCat.interchange (i := i + 1) (j := i) (by omega) hi (by omega) _ _ _ _

/-- `L:LemmaInvConnProp0` (ii), negative corner via interchange:
$\gamma_i^-(x \circ_{i+1} y) = (\gamma_i^- x \circ_i s_i y) \circ_{i+1}
(y \circ_i \gamma_i^- y)$ for $x, y \in \Scal^i$ with $\Delta_{i+1}(x, y)$. -/
lemma conn_comp_succ_false_interchange {i : ℕ} (hi : 1 ≤ i) {x y : S} (hx : C.IsFixed i hi x)
    (hy : C.IsFixed i hi y) (h : C.Composable (i + 1) (by omega) x y) :
    C.conn i hi false (C.comp (i + 1) (by omega) x y h) = C.comp (i + 1) (by omega)
      (C.comp i hi (C.conn i hi false x) (C.sym i hi y) (by
        rw [C.composable_iff, C.face_sym_eq_face_succ hi false hy]
        exact (C.face_conn_opp_self hi true hx).trans
          ((C.composable_iff (i + 1) (by omega) x y).mp h)))
      (C.comp i hi y (C.conn i hi false y) (by
        rw [C.composable_iff, C.face_conn_self hi false hy]
        exact (C.toSingleSetCubOmegaCat.isFixed_iff_face i hi true y).mp hy))
      (by
        rw [C.composable_iff, C.face_comp (by omega) hi (by omega) true,
          C.face_comp (by omega) hi (by omega) false]
        have hsym := (C.toSingleSetCubOmegaCat.isFixed_iff_face (i + 1) (by omega) true _).mp
          (C.toSingleSetCubOmegaCat.sym_fixed hi hy)
        exact (C.cat i hi).comp_congr_cells
          ((C.face_conn_opp_succ hi true hx).trans ((C.composable_iff (i + 1) (by omega) x y).mp h))
          (hsym.trans (C.face_conn_succ hi false hy).symm) _ _) := by
  rw [C.conn_comp_succ_false hi hx hy h]
  exact C.toSingleSetCubOmegaCat.interchange (i := i + 1) (j := i) (by omega) hi (by omega) _ _ _ _

/-- `L:LemmaInvConnProp0` (iii), symmetry-connection braiding:
$\gamma_i^\alpha (s_j x) = s_j (\gamma_i^\alpha x)$ for $|i - j| \ge 2$, $x \in \Scal^{i,j}$. -/
lemma conn_sym_braid {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + 2 ≤ j ∨ j + 2 ≤ i)
    (α : Bool) {x : S} (hxi : C.IsFixed i hi x) (hxj : C.IsFixed j hj x) :
    C.conn i hi α (C.sym j hj x) = C.sym j hj (C.conn i hi α x) := by
  have h1 := C.isFixed_conn_ne hi hj (by omega) (by omega) true hxj hxi
  have h2 := C.isFixed_conn_ne hi hj (by omega) (by omega) false hxj hxi
  have hcx := C.isFixed_conn_ne hj hi (by omega) (by omega) α hxi hxj
  rw [← C.conn_zigzag_self hj hxj, C.conn_comp_ne hi hj (by omega) (by omega) α h1 h2]
  exact ((C.cat j hj).comp_congr_cells (C.conn_braid hi hj hij α true hxi hxj)
    (C.conn_braid hi hj hij α false hxi hxj) _ (C.composable_conn_zigzag_self hj hcx)).trans
    (C.conn_zigzag_self hj hcx)

/-- `L:LemmaInvConnProp0` (iii), reverse-symmetry-connection braiding:
$\gamma_i^\alpha (\tilde{s}_j y) = \tilde{s}_j (\gamma_i^\alpha y)$ for $|i - j| \ge 2$,
$y \in \Scal^{i,j+1}$. -/
lemma conn_invSym_braid {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + 2 ≤ j ∨ j + 2 ≤ i)
    (α : Bool) {y : S} (hyi : C.IsFixed i hi y) (hyj : C.IsFixed (j + 1) (by omega) y) :
    C.conn i hi α (C.invSym j hj y) = C.invSym j hj (C.conn i hi α y) := by
  have hz1 := C.toSingleSetCubOmegaCat.isFixed_invSym_ne hi hj (by omega) (by omega) hyj hyi
  have hz2 := C.toSingleSetCubOmegaCat.invSym_fixed hj hyj
  refine (C.toSingleSetCubOmegaCat.invSym_sym hj
    (C.isFixed_conn_ne hj hi (by omega) (by omega) α hz1 hz2)).symm.trans ?_
  rw [← C.conn_sym_braid hi hj hij α hz1 hz2, C.toSingleSetCubOmegaCat.sym_invSym hj hyj]

/-- `L:LemmaInvConnProp0` (iv):
$\tilde{s}_i \tilde{s}_{i+1} \gamma_i^\alpha x = \gamma_{i+1}^\alpha \tilde{s}_{i+1} x$
for $x \in \Scal^{i,i+2}$. -/
lemma invSym_invSym_conn_eq {i : ℕ} (hi : 1 ≤ i) (α : Bool) {x : S}
    (hx1 : C.IsFixed i hi x) (hx2 : C.IsFixed (i + 2) (by omega) x) :
    C.invSym i hi (C.invSym (i + 1) (by omega) (C.conn i hi α x)) =
      C.conn (i + 1) (by omega) α (C.invSym (i + 1) (by omega) x) := by
  have hy1 := C.toSingleSetCubOmegaCat.isFixed_invSym_ne hi (j := i + 1) (by omega) (by omega)
    (by omega) hx2 hx1
  have hy2 := C.toSingleSetCubOmegaCat.invSym_fixed (i := i + 1) (by omega) hx2
  have hw := C.isFixed_conn_ne hi (j := i + 1) (by omega) (by omega) (by omega) α hy2 hy1
  have hshift := C.conn_shift hi α hy1 hy2
  rw [C.toSingleSetCubOmegaCat.sym_invSym (i := i + 1) (by omega) hx2] at hshift
  rw [← hshift, C.toSingleSetCubOmegaCat.invSym_sym (i := i + 1) (by omega)
    (C.toSingleSetCubOmegaCat.sym_fixed hi hw), C.toSingleSetCubOmegaCat.invSym_sym hi hw]

end SingleSetCubOmegaConnCatBase

/-- Full single-set cubical $\omega$-category with connections (`SSS:DefCubSingleSetWithConn`),
extending `SingleSetCubOmegaConnCatBase` with 3-connection associativity `conn_assoc'`. -/
@[ext]
structure SingleSetCubOmegaConnCat (S : Type u) extends SingleSetCubOmegaConnCatBase S where
  /-- 3-connection associativity:
  $\gamma_i^\alpha \gamma_{i+1}^\alpha x = \gamma_{i+1}^\alpha s_i \gamma_{i+1}^\alpha x$. -/
  conn_assoc' : ∀ {i : ℕ} (hi : 1 ≤ i) (α : Bool) {x : S},
    (cat i hi).IsId x → (cat (i + 1) (by omega)).IsId x →
      conn i hi α (conn (i + 1) (by omega) α x) =
        conn (i + 1) (by omega) α (sym i hi (conn (i + 1) (by omega) α x))

namespace SingleSetCubOmegaConnCat

variable {S : Type u} (C : SingleSetCubOmegaConnCat S)

lemma conn_assoc {i : ℕ} (hi : 1 ≤ i) (α : Bool) {x : S}
    (hx1 : C.toSingleSetCubOmegaConnCatBase.IsFixed i hi x)
    (hx2 : C.toSingleSetCubOmegaConnCatBase.IsFixed (i + 1) (by omega) x) :
    C.conn i hi α (C.conn (i + 1) (by omega) α x) =
      C.conn (i + 1) (by omega) α (C.sym i hi (C.conn (i + 1) (by omega) α x)) :=
  C.conn_assoc' hi α hx1 hx2

/-- Morphism of single-set cubical $\omega$-categories with connections. -/
@[ext]
structure Morphism {S : Type u} {T : Type v} (C : SingleSetCubOmegaConnCat S)
    (D : SingleSetCubOmegaConnCat T)
    extends C.toSingleSetCubOmegaCat.Morphism D.toSingleSetCubOmegaCat where
  /-- Preservation of typed connection maps: $f(\gamma_i^\alpha x) = {\gamma'}_i^\alpha(f x)$. -/
  map_conn' : ∀ (i : ℕ) (hi : 1 ≤ i) (α : Bool) {x : S},
    C.toSingleSetCubOmegaCat.IsFixed i hi x → toFun (C.conn i hi α x) = D.conn i hi α (toFun x)

namespace Morphism

variable {T : Type v} {W : Type w} {C : SingleSetCubOmegaConnCat S} {D : SingleSetCubOmegaConnCat T}

lemma map_conn (f : Morphism C D) (i : ℕ) (hi : 1 ≤ i) (α : Bool) {x : S}
    (hx : C.toSingleSetCubOmegaCat.IsFixed i hi x) :
    f.toFun (C.conn i hi α x) = D.conn i hi α (f.toFun x) := f.map_conn' i hi α hx

/-- Identity morphism on a single-set cubical $\omega$-category with connections. -/
def id (C : SingleSetCubOmegaConnCat S) : Morphism C C where
  toMorphism := SingleSetCubOmegaCat.Morphism.id C.toSingleSetCubOmegaCat
  map_conn' := fun _ _ _ _ _ ↦ rfl

/-- Composition of morphisms of single-set cubical $\omega$-categories with connections. -/
def comp {E : SingleSetCubOmegaConnCat W} (g : Morphism D E) (f : Morphism C D) : Morphism C E where
  toMorphism := SingleSetCubOmegaCat.Morphism.comp g.toMorphism f.toMorphism
  map_conn' i hi α {x} hx := by
    change g.toFun (f.toFun (C.conn i hi α x)) = E.conn i hi α (g.toFun (f.toFun x))
    rw [f.map_conn i hi α hx, g.map_conn i hi α (f.toMorphism.map_isFixed hi hx)]

end Morphism

/-- Bundled object of $\SinCatG{\omega}$ of single-set cubical $\omega$-categories with
connections. -/
structure Obj : Type (u + 1) where
  /-- Underlying set of cells. -/
  Carrier : Type u
  /-- Single-set cubical $\omega$-category with connections structure on `Carrier`. -/
  str : SingleSetCubOmegaConnCat Carrier

/-- Category instance on single-set cubical $\omega$-categories with connections. -/
instance : CategoryTheory.Category Obj.{u} where
  Hom A B := Morphism A.str B.str
  id A := Morphism.id A.str
  comp f g := Morphism.comp g f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

end SingleSetCubOmegaConnCat

/-- Single-set cubical $N$-category with connections (`SSS:DefCubSingleSetWithConn`),
extending `SingleSetCubNCat` with typed connection maps $\gamma_i^\alpha$ ($1 \le i \le N - 1$). -/
@[ext]
structure SingleSetCubNConnCat (N : ℕ) (S : Type u) extends SingleSetCubNCat N S where
  /-- Connection map $\gamma_i^\alpha : S \to S$ for $1 \le i \le N - 1$. -/
  conn : ∀ (i : ℕ), 1 ≤ i → i + 1 ≤ N → Bool → S → S
  /-- Diagonal face of a connection: $\delta_j^\alpha \gamma_j^\alpha x = x$. -/
  face_conn_self' : ∀ {j : ℕ} (hj : 1 ≤ j) (hjN : j + 1 ≤ N) (α : Bool) {x : S},
    (cat j hj (by omega)).IsId x → (cat j hj (by omega)).face α (conn j hj hjN α x) = x
  /-- Shifted face of a connection: $\delta_{j+1}^\alpha \gamma_j^\alpha x = s_j x$. -/
  face_conn_succ' : ∀ {j : ℕ} (hj : 1 ≤ j) (hjN : j + 1 ≤ N) (α : Bool) {x : S},
    (cat j hj (by omega)).IsId x →
      (cat (j + 1) (by omega) hjN).face α (conn j hj hjN α x) = sym j hj hjN x
  /-- Face commutation ($i \neq j, j+1$). -/
  face_conn_ne' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) (hj : 1 ≤ j) (hjN : j + 1 ≤ N),
    i ≠ j → i ≠ j + 1 → ∀ (α β : Bool) {x : S}, (cat j hj (by omega)).IsId x →
      (cat i hi hiN).face α (conn j hj hjN β x) = conn j hj hjN β ((cat i hi hiN).face α x)
  /-- Positive corner axiom for $\gamma_i^+(x \circ_{i+1} y)$. -/
  conn_comp_succ_true' : ∀ {i : ℕ} (hi : 1 ≤ i) (hiN : i + 1 ≤ N) {x y : S},
    (cat i hi (by omega)).IsId x → (cat i hi (by omega)).IsId y →
    ∀ (h : (cat (i + 1) (by omega) hiN).Composable x y)
      (h1 : (cat (i + 1) (by omega) hiN).Composable (conn i hi hiN true x) (sym i hi hiN x))
      (h2 : (cat (i + 1) (by omega) hiN).Composable x (conn i hi hiN true y))
      (h3 : (cat i hi (by omega)).Composable
        ((cat (i + 1) (by omega) hiN).comp (conn i hi hiN true x) (sym i hi hiN x) h1)
        ((cat (i + 1) (by omega) hiN).comp x (conn i hi hiN true y) h2)),
      conn i hi hiN true ((cat (i + 1) (by omega) hiN).comp x y h) = (cat i hi (by omega)).comp
        ((cat (i + 1) (by omega) hiN).comp (conn i hi hiN true x) (sym i hi hiN x) h1)
        ((cat (i + 1) (by omega) hiN).comp x (conn i hi hiN true y) h2) h3
  /-- Negative corner axiom for $\gamma_i^-(x \circ_{i+1} y)$. -/
  conn_comp_succ_false' : ∀ {i : ℕ} (hi : 1 ≤ i) (hiN : i + 1 ≤ N) {x y : S},
    (cat i hi (by omega)).IsId x → (cat i hi (by omega)).IsId y →
    ∀ (h : (cat (i + 1) (by omega) hiN).Composable x y)
      (h1 : (cat (i + 1) (by omega) hiN).Composable (conn i hi hiN false x) y)
      (h2 : (cat (i + 1) (by omega) hiN).Composable (sym i hi hiN y) (conn i hi hiN false y))
      (h3 : (cat i hi (by omega)).Composable
        ((cat (i + 1) (by omega) hiN).comp (conn i hi hiN false x) y h1)
        ((cat (i + 1) (by omega) hiN).comp (sym i hi hiN y) (conn i hi hiN false y) h2)),
      conn i hi hiN false ((cat (i + 1) (by omega) hiN).comp x y h) = (cat i hi (by omega)).comp
        ((cat (i + 1) (by omega) hiN).comp (conn i hi hiN false x) y h1)
        ((cat (i + 1) (by omega) hiN).comp (sym i hi hiN y) (conn i hi hiN false y) h2) h3
  /-- Connection preserves composition in distinct directions ($j \neq i, i+1$). -/
  conn_comp_ne' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hiN : i + 1 ≤ N) (hj : 1 ≤ j) (hjN : j ≤ N),
    j ≠ i → j ≠ i + 1 → ∀ (α : Bool) {x y : S}, (cat i hi (by omega)).IsId x →
    (cat i hi (by omega)).IsId y → ∀ (h : (cat j hj hjN).Composable x y)
      (h' : (cat j hj hjN).Composable (conn i hi hiN α x) (conn i hi hiN α y)),
      conn i hi hiN α ((cat j hj hjN).comp x y h) =
        (cat j hj hjN).comp (conn i hi hiN α x) (conn i hi hiN α y) h'
  /-- Stability of connection: $\gamma_i^\alpha x = x$ for $x \in \Scal^{i,i+1}$. -/
  conn_self_of_fixed' : ∀ {i : ℕ} (hi : 1 ≤ i) (hiN : i + 1 ≤ N) (α : Bool) {x : S},
    (cat i hi (by omega)).IsId x → (cat (i + 1) (by omega) hiN).IsId x → conn i hi hiN α x = x
  /-- First zigzag law: $\gamma_i^+ x \circ_{i+1} \gamma_i^- x = x$. -/
  conn_zigzag_succ' : ∀ {i : ℕ} (hi : 1 ≤ i) (hiN : i + 1 ≤ N) {x : S},
    (cat i hi (by omega)).IsId x → ∀ (h : (cat (i + 1) (by omega) hiN).Composable
        (conn i hi hiN true x) (conn i hi hiN false x)),
      (cat (i + 1) (by omega) hiN).comp (conn i hi hiN true x) (conn i hi hiN false x) h = x
  /-- Second zigzag law: $\gamma_i^+ x \circ_i \gamma_i^- x = s_i x$. -/
  conn_zigzag_self' : ∀ {i : ℕ} (hi : 1 ≤ i) (hiN : i + 1 ≤ N) {x : S},
    (cat i hi (by omega)).IsId x → ∀ (h : (cat i hi (by omega)).Composable
        (conn i hi hiN true x) (conn i hi hiN false x)),
      (cat i hi (by omega)).comp (conn i hi hiN true x) (conn i hi hiN false x) h = sym i hi hiN x
  /-- Connection braiding ($|i - j| \ge 2$). -/
  conn_braid' : ∀ {i j : ℕ} (hi : 1 ≤ i) (hiN : i + 1 ≤ N) (hj : 1 ≤ j) (hjN : j + 1 ≤ N),
    i + 2 ≤ j ∨ j + 2 ≤ i → ∀ (α β : Bool) {x : S}, (cat i hi (by omega)).IsId x →
    (cat j hj (by omega)).IsId x →
      conn i hi hiN α (conn j hj hjN β x) = conn j hj hjN β (conn i hi hiN α x)
  /-- Connection shift law: $s_{i+1} s_i \gamma_{i+1}^\alpha x = \gamma_i^\alpha s_{i+1} x$. -/
  conn_shift' : ∀ {i : ℕ} (hi : 1 ≤ i) (hiN : i + 2 ≤ N) (α : Bool) {x : S},
    (cat i hi (by omega)).IsId x → (cat (i + 1) (by omega) (by omega)).IsId x →
      sym (i + 1) (by omega) hiN (sym i hi (by omega) (conn (i + 1) (by omega) hiN α x)) =
        conn i hi (by omega) α (sym (i + 1) (by omega) hiN x)
  /-- 3-connection associativity:
  $\gamma_i^\alpha \gamma_{i+1}^\alpha x = \gamma_{i+1}^\alpha s_i \gamma_{i+1}^\alpha x$. -/
  conn_assoc' : ∀ {i : ℕ} (hi : 1 ≤ i) (hiN : i + 2 ≤ N) (α : Bool) {x : S},
    (cat i hi (by omega)).IsId x → (cat (i + 1) (by omega) (by omega)).IsId x →
      conn i hi (by omega) α (conn (i + 1) (by omega) hiN α x) =
        conn (i + 1) (by omega) hiN α (sym i hi (by omega) (conn (i + 1) (by omega) hiN α x))

namespace SingleSetCubNConnCat

variable {N : ℕ} {S : Type u} (C : SingleSetCubNConnCat N S)

/-- Face map $\delta_i^\alpha : S \to S$ for $1 \le i \le N$. -/
abbrev face (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (α : Bool) (x : S) : S :=
  C.toSingleSetCubNCat.face i hi hiN α x

/-- Composability predicate $\Delta_i(x, y)$ for $1 \le i \le N$. -/
abbrev Composable (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x y : S) : Prop :=
  C.toSingleSetCubNCat.Composable i hi hiN x y

/-- Partial composition $x \circ_i y$ for $1 \le i \le N$. -/
noncomputable abbrev comp (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x y : S)
    (h : C.Composable i hi hiN x y) : S := C.toSingleSetCubNCat.comp i hi hiN x y h

/-- Fixed-point predicate $x \in \Scal^i$ for $1 \le i \le N$. -/
abbrev IsFixed (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x : S) : Prop :=
  C.toSingleSetCubNCat.IsFixed i hi hiN x

/-- Fixed-point predicate $x \in \Scal^{m+1,\dots,N}$ for $m < k \le N$. -/
abbrev IsFixedAbove (m : ℕ) (x : S) : Prop := C.toSingleSetCubNCat.IsFixedAbove m x

lemma isFixed_iff (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x : S) :
    C.IsFixed i hi hiN x ↔ C.face i hi hiN false x = x := Iff.rfl

lemma composable_iff (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ N) (x y : S) :
    C.Composable i hi hiN x y ↔ C.face i hi hiN true x = C.face i hi hiN false y :=
  C.toSingleSetCubNCat.composable_iff i hi hiN x y

lemma face_conn_ne {i j : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) (hj : 1 ≤ j) (hjN : j + 1 ≤ N)
    (hij1 : i ≠ j) (hij2 : i ≠ j + 1) (α β : Bool) {x : S} (hx : C.IsFixed j hj (by omega) x) :
    C.face i hi hiN α (C.conn j hj hjN β x) = C.conn j hj hjN β (C.face i hi hiN α x) :=
  C.face_conn_ne' hi hiN hj hjN hij1 hij2 α β hx

lemma isFixed_conn_ne {i j : ℕ} (hi : 1 ≤ i) (hiN : i ≤ N) (hj : 1 ≤ j) (hjN : j + 1 ≤ N)
    (hij1 : i ≠ j) (hij2 : i ≠ j + 1) (β : Bool) {x : S} (hxj : C.IsFixed j hj (by omega) x)
    (hxi : C.IsFixed i hi hiN x) : C.IsFixed i hi hiN (C.conn j hj hjN β x) := by
  rw [C.isFixed_iff, C.face_conn_ne hi hiN hj hjN hij1 hij2 false β hxj,
    (C.isFixed_iff i hi hiN x).mp hxi]

lemma isFixedAbove_conn {m i : ℕ} (hm : m ≤ N) (hi : 1 ≤ i) (hiM : i + 1 ≤ m) (α : Bool) {x : S}
    (hx : C.IsFixedAbove m x) (hfix : C.IsFixed i hi (by omega) x) :
    C.IsFixedAbove m (C.conn i hi (hiM.trans hm) α x) := fun k hk hk1 hkN ↦
  C.isFixed_conn_ne hk1 hkN hi (hiM.trans hm) (by omega) (by omega) α hfix (hx k hk hk1 hkN)

/-- Morphism of single-set cubical $N$-categories with connections. -/
@[ext]
structure Morphism {N : ℕ} {S : Type u} {T : Type v} (C : SingleSetCubNConnCat N S)
    (D : SingleSetCubNConnCat N T) extends C.toSingleSetCubNCat.Morphism D.toSingleSetCubNCat where
  /-- Preservation of typed connection maps for $1 \le i \le N - 1$. -/
  map_conn' : ∀ (i : ℕ) (hi : 1 ≤ i) (hiN : i + 1 ≤ N) (α : Bool) {x : S},
    C.IsFixed i hi (by omega) x → toFun (C.conn i hi hiN α x) = D.conn i hi hiN α (toFun x)

namespace Morphism

variable {T : Type v} {W : Type w} {C : SingleSetCubNConnCat N S} {D : SingleSetCubNConnCat N T}

lemma map_conn (f : Morphism C D) (i : ℕ) (hi : 1 ≤ i) (hiN : i + 1 ≤ N) (α : Bool) {x : S}
    (hx : C.IsFixed i hi (by omega) x) :
    f.toFun (C.conn i hi hiN α x) = D.conn i hi hiN α (f.toFun x) := f.map_conn' i hi hiN α hx

/-- Identity morphism on a single-set cubical $N$-category with connections. -/
def id (C : SingleSetCubNConnCat N S) : Morphism C C where
  toMorphism := SingleSetCubNCat.Morphism.id C.toSingleSetCubNCat
  map_conn' := fun _ _ _ _ _ _ ↦ rfl

/-- Composition of morphisms of single-set cubical $N$-categories with connections. -/
def comp {E : SingleSetCubNConnCat N W} (g : Morphism D E) (f : Morphism C D) : Morphism C E where
  toMorphism := SingleSetCubNCat.Morphism.comp g.toMorphism f.toMorphism
  map_conn' i hi hiN α {x} hx := by
    change g.toFun (f.toFun (C.conn i hi hiN α x)) = E.conn i hi hiN α (g.toFun (f.toFun x))
    rw [f.map_conn i hi hiN α hx, g.map_conn i hi hiN α (f.toMorphism.map_isFixed hi (by omega) hx)]

end Morphism

/-- Bundled object of $\SinCatG{N}$ of single-set cubical $N$-categories with connections. -/
structure Obj (N : ℕ) : Type (u + 1) where
  /-- Underlying set of cells. -/
  Carrier : Type u
  /-- Single-set cubical $N$-category with connections structure on `Carrier`. -/
  str : SingleSetCubNConnCat N Carrier

/-- Category instance on single-set cubical $N$-categories with connections. -/
instance (N : ℕ) : CategoryTheory.Category (Obj.{u} N) where
  Hom A B := Morphism A.str B.str
  id A := Morphism.id A.str
  comp f g := Morphism.comp g f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

private lemma restrict_comp_eq {M : ℕ} {S : Type u} (C : SingleSetCubNConnCat M S) {P : S → Prop}
    (T : SingleSetCubNCat M {x : S // P x})
    (hTc : ∀ i hi hiM {x y : {x : S // P x}} (h : T.Composable i hi hiM x y),
      ∃ hc : C.Composable i hi hiM x.1 y.1, (T.comp i hi hiM x y h).1 = C.comp i hi hiM x.1 y.1 hc)
    {i : ℕ} (hi : 1 ≤ i) (hiM : i ≤ M) {x y : {x : S // P x}} {x' y' : S}
    (hx : x.1 = x') (hy : y.1 = y') (h : T.Composable i hi hiM x y) :
    ∃ hc : C.Composable i hi hiM x' y', (T.comp i hi hiM x y h).1 = C.comp i hi hiM x' y' hc := by
  obtain ⟨hc₀, heq⟩ := hTc i hi hiM h
  have hc : C.Composable i hi hiM x' y' := by
    rw [C.composable_iff, ← hx, ← hy]; exact (C.composable_iff i hi hiM x.1 y.1).mp hc₀
  exact ⟨hc, heq.trans ((C.cat i hi hiM).comp_congr_cells hx hy hc₀ hc)⟩

private lemma restrict_val_eq {S : Type u} {P : S → Prop} (f : S → S)
    {γ : {x : S // P x} → {x : S // P x}} {Q : S → Prop}
    (hγ : ∀ x : {x : S // P x}, Q x.1 → (γ x).1 = f x.1) {x : {x : S // P x}} {x' : S}
    (hx : x.1 = x') (hfx : Q x') : (γ x).1 = f x' := by
  have hfix : Q x.1 := by rw [hx]; exact hfx
  exact (hγ x hfix).trans (congrArg f hx)

private lemma restrict_isFixed {M : ℕ} {S : Type u} (C : SingleSetCubNConnCat M S) {P : S → Prop}
    (T : SingleSetCubNCat M {x : S // P x})
    (hTf : ∀ i hi hiM α x, (T.face i hi hiM α x).1 = C.face i hi hiM α x.1)
    {i : ℕ} (hi : 1 ≤ i) (hiM : i ≤ M) {x : {x : S // P x}} (hx : T.IsFixed i hi hiM x) :
    C.IsFixed i hi hiM x.1 :=
  (hTf i hi hiM false x).symm.trans (congrArg Subtype.val hx)

/-- Restricts a `SingleSetCubNConnCat` on `S` to `{x : S // P x}` given a restricted underlying
`SingleSetCubNCat` structure `T` and a connection map `γ` matching `C.conn` on fixed cells. -/
noncomputable def restrict {M : ℕ} {S : Type u} (C : SingleSetCubNConnCat M S) (P : S → Prop)
    (T : SingleSetCubNCat M {x : S // P x})
    (hTf : ∀ i hi hiM α x, (T.face i hi hiM α x).1 = C.face i hi hiM α x.1)
    (hTs : ∀ i hi hiM (x : {x : S // P x}), C.IsFixed i hi (by omega) x.1 →
      (T.sym i hi hiM x).1 = C.sym i hi hiM x.1)
    (hTc : ∀ i hi hiM {x y : {x : S // P x}} (h : T.Composable i hi hiM x y),
      ∃ hc : C.Composable i hi hiM x.1 y.1, (T.comp i hi hiM x y h).1 = C.comp i hi hiM x.1 y.1 hc)
    (γ : ∀ (i : ℕ), 1 ≤ i → i + 1 ≤ M → Bool → {x : S // P x} → {x : S // P x})
    (hγ : ∀ i hi hiM α (x : {x : S // P x}), C.IsFixed i hi (by omega) x.1 →
      (γ i hi hiM α x).1 = C.conn i hi hiM α x.1) : SingleSetCubNConnCat M {x : S // P x} where
  toSingleSetCubNCat := T
  conn := γ
  face_conn_self' := @fun j hj hjM α x hx ↦ by
    have hfx := restrict_isFixed C T hTf hj (by omega) hx
    exact Subtype.ext ((hTf j hj (by omega) α _).trans
      ((congrArg _ (hγ j hj hjM α x hfx)).trans (C.face_conn_self' hj hjM α hfx)))
  face_conn_succ' := @fun j hj hjM α x hx ↦ by
    have hfx := restrict_isFixed C T hTf hj (by omega) hx
    exact Subtype.ext ((hTf (j + 1) (by omega) hjM α _).trans
      ((congrArg _ (hγ j hj hjM α x hfx)).trans
        ((C.face_conn_succ' hj hjM α hfx).trans (hTs j hj hjM x hfx).symm)))
  face_conn_ne' := @fun i j hi hiM hj hjM hij1 hij2 α β x hx ↦ by
    have hfx := restrict_isFixed C T hTf hj (by omega) hx
    have hfx2 := C.toSingleSetCubNCat.isFixed_face_ne hj (by omega) hi hiM hij1.symm α hfx
    exact Subtype.ext ((hTf i hi hiM α _).trans ((congrArg _ (hγ j hj hjM β x hfx)).trans
      ((C.face_conn_ne' hi hiM hj hjM hij1 hij2 α β hfx).trans
        (restrict_val_eq (C.conn j hj hjM β) (hγ j hj hjM β) (hTf i hi hiM α x) hfx2).symm)))
  conn_comp_succ_true' := @fun i hi hiM x y hx hy h h1 h2 h3 ↦ by
    have hfx := restrict_isFixed C T hTf hi (by omega) hx
    have hfy := restrict_isFixed C T hTf hi (by omega) hy
    obtain ⟨hc, hL⟩ := restrict_comp_eq C T hTc (by omega) hiM rfl rfl h
    obtain ⟨hc1, h1'⟩ := restrict_comp_eq C T hTc (by omega) hiM (hγ i hi hiM true x hfx)
      (hTs i hi hiM x hfx) h1
    obtain ⟨hc2, h2'⟩ := restrict_comp_eq C T hTc (by omega) hiM rfl (hγ i hi hiM true y hfy) h2
    obtain ⟨hc3, h3'⟩ := restrict_comp_eq C T hTc hi (by omega) h1' h2' h3
    exact Subtype.ext ((hγ i hi hiM true _ (restrict_isFixed C T hTf hi (by omega)
      (T.isFixed_comp hi (by omega) _ hiM hx hy h))).trans ((congrArg _ hL).trans
      ((C.conn_comp_succ_true' hi hiM hfx hfy hc hc1 hc2 hc3).trans h3'.symm)))
  conn_comp_succ_false' := @fun i hi hiM x y hx hy h h1 h2 h3 ↦ by
    have hfx := restrict_isFixed C T hTf hi (by omega) hx
    have hfy := restrict_isFixed C T hTf hi (by omega) hy
    obtain ⟨hc, hL⟩ := restrict_comp_eq C T hTc (by omega) hiM rfl rfl h
    obtain ⟨hc1, h1'⟩ := restrict_comp_eq C T hTc (by omega) hiM (hγ i hi hiM false x hfx) rfl h1
    obtain ⟨hc2, h2'⟩ := restrict_comp_eq C T hTc (by omega) hiM
      (hTs i hi hiM y hfy) (hγ i hi hiM false y hfy) h2
    obtain ⟨hc3, h3'⟩ := restrict_comp_eq C T hTc hi (by omega) h1' h2' h3
    exact Subtype.ext ((hγ i hi hiM false _ (restrict_isFixed C T hTf hi (by omega)
      (T.isFixed_comp hi (by omega) _ hiM hx hy h))).trans ((congrArg _ hL).trans
      ((C.conn_comp_succ_false' hi hiM hfx hfy hc hc1 hc2 hc3).trans h3'.symm)))
  conn_comp_ne' := @fun i j hi hiM hj hjM hji1 hji2 α x y hx hy h h' ↦ by
    have hfx := restrict_isFixed C T hTf hi (by omega) hx
    have hfy := restrict_isFixed C T hTf hi (by omega) hy
    obtain ⟨hc, hL⟩ := restrict_comp_eq C T hTc hj hjM rfl rfl h
    obtain ⟨hc', hR⟩ := restrict_comp_eq C T hTc hj hjM
      (hγ i hi hiM α x hfx) (hγ i hi hiM α y hfy) h'
    exact Subtype.ext ((hγ i hi hiM α _ (restrict_isFixed C T hTf hi (by omega)
      (T.isFixed_comp hi (by omega) hj hjM hx hy h))).trans ((congrArg _ hL).trans
      ((C.conn_comp_ne' hi hiM hj hjM hji1 hji2 α hfx hfy hc hc').trans hR.symm)))
  conn_self_of_fixed' := @fun i hi hiM α x hx1 hx2 ↦ by
    have hfx1 := restrict_isFixed C T hTf hi (by omega) hx1
    exact Subtype.ext ((hγ i hi hiM α x hfx1).trans
      (C.conn_self_of_fixed' hi hiM α hfx1 (restrict_isFixed C T hTf (by omega) hiM hx2)))
  conn_zigzag_succ' := @fun i hi hiM x hx h ↦ by
    have hfx := restrict_isFixed C T hTf hi (by omega) hx
    obtain ⟨hc, hL⟩ := restrict_comp_eq C T hTc (by omega) hiM
      (hγ i hi hiM true x hfx) (hγ i hi hiM false x hfx) h
    exact Subtype.ext (hL.trans (C.conn_zigzag_succ' hi hiM hfx hc))
  conn_zigzag_self' := @fun i hi hiM x hx h ↦ by
    have hfx := restrict_isFixed C T hTf hi (by omega) hx
    obtain ⟨hc, hL⟩ := restrict_comp_eq C T hTc hi (by omega)
      (hγ i hi hiM true x hfx) (hγ i hi hiM false x hfx) h
    exact Subtype.ext (hL.trans ((C.conn_zigzag_self' hi hiM hfx hc).trans
      (hTs i hi hiM x hfx).symm))
  conn_braid' := @fun i j hi hiM hj hjM hij α β x hxi hxj ↦ by
    have hfxi := restrict_isFixed C T hTf hi (by omega) hxi
    have hfxj := restrict_isFixed C T hTf hj (by omega) hxj
    have hL := restrict_val_eq (C.conn i hi hiM α) (hγ i hi hiM α) (hγ j hj hjM β x hfxj)
      (C.isFixed_conn_ne hi (by omega) hj hjM (by omega) (by omega) β hfxj hfxi)
    have hR := restrict_val_eq (C.conn j hj hjM β) (hγ j hj hjM β) (hγ i hi hiM α x hfxi)
      (C.isFixed_conn_ne hj (by omega) hi hiM (by omega) (by omega) α hfxi hfxj)
    exact Subtype.ext (hL.trans ((C.conn_braid' hi hiM hj hjM hij α β hfxi hfxj).trans hR.symm))
  conn_shift' := @fun i hi hiM α x hx1 hx2 ↦ by
    have hfx1 := restrict_isFixed C T hTf hi (by omega) hx1
    have hfx2 := restrict_isFixed C T hTf (by omega) (by omega) hx2
    have hfx3 := C.isFixed_conn_ne hi (by omega) (by omega) hiM (by omega) (by omega) α hfx2 hfx1
    have hs1 := restrict_val_eq (C.sym i hi (by omega)) (hTs i hi (by omega))
      (hγ (i + 1) (by omega) hiM α x hfx2) hfx3
    have hs2 := restrict_val_eq (C.sym (i + 1) (by omega) hiM) (hTs (i + 1) (by omega) hiM) hs1
      (C.toSingleSetCubNCat.sym_fixed' hi (by omega) hfx3)
    have hcx := restrict_val_eq (C.conn i hi (by omega) α) (hγ i hi (by omega) α)
      (hTs (i + 1) (by omega) hiM x hfx2)
      (C.toSingleSetCubNCat.isFixed_sym_ne hi (by omega) _ hiM (by omega) (by omega) hfx2 hfx1)
    exact Subtype.ext (hs2.trans ((C.conn_shift' hi hiM α hfx1 hfx2).trans hcx.symm))
  conn_assoc' := @fun i hi hiM α x hx1 hx2 ↦ by
    have hfx1 := restrict_isFixed C T hTf hi (by omega) hx1
    have hfx2 := restrict_isFixed C T hTf (by omega) (by omega) hx2
    have hfx3 := C.isFixed_conn_ne hi (by omega) (by omega) hiM (by omega) (by omega) α hfx2 hfx1
    have hc2 := hγ (i + 1) (by omega) hiM α x hfx2
    have hL := restrict_val_eq (C.conn i hi (by omega) α) (hγ i hi (by omega) α) hc2 hfx3
    have hs1 := restrict_val_eq (C.sym i hi (by omega)) (hTs i hi (by omega)) hc2 hfx3
    have hR := restrict_val_eq (C.conn (i + 1) (by omega) hiM α) (hγ (i + 1) (by omega) hiM α)
      hs1 (C.toSingleSetCubNCat.sym_fixed' hi (by omega) hfx3)
    exact Subtype.ext (hL.trans ((C.conn_assoc' hi hiM α hfx1 hfx2).trans hR.symm))

/-- Forgetful $M$-category with connections induced on the same carrier for $M \le N$. -/
def toSubNCat {M N : ℕ} (hMN : M ≤ N) {S : Type u} (C : SingleSetCubNConnCat N S) :
    SingleSetCubNConnCat M S where
  cat i hi hiM := C.cat i hi (hiM.trans hMN)
  sym i hi hiM := C.sym i hi (hiM.trans hMN)
  invSym i hi hiM := C.invSym i hi (hiM.trans hMN)
  face_comm' hi hiM hj hjM := C.face_comm' hi (hiM.trans hMN) hj (hjM.trans hMN)
  face_comp' hi hiM hj hjM := C.face_comp' hi (hiM.trans hMN) hj (hjM.trans hMN)
  interchange' hi hiM hj hjM := C.interchange' hi (hiM.trans hMN) hj (hjM.trans hMN)
  sym_fixed' hi hiM := C.sym_fixed' hi (hiM.trans hMN)
  invSym_fixed' hi hiM := C.invSym_fixed' hi (hiM.trans hMN)
  invSym_sym' hi hiM := C.invSym_sym' hi (hiM.trans hMN)
  sym_invSym' hi hiM := C.sym_invSym' hi (hiM.trans hMN)
  face_sym_eq' hj hjM := C.face_sym_eq' hj (hjM.trans hMN)
  face_sym_ne' hi hiM hj hjM := C.face_sym_ne' hi (hiM.trans hMN) hj (hjM.trans hMN)
  sym_comp_succ' hi hiM := C.sym_comp_succ' hi (hiM.trans hMN)
  sym_comp_ne' hi hiM hj hjM := C.sym_comp_ne' hi (hiM.trans hMN) hj (hjM.trans hMN)
  sym_self_of_fixed' hi hiM := C.sym_self_of_fixed' hi (hiM.trans hMN)
  sym_braid' hi hiM hj hjM := C.sym_braid' hi (hiM.trans hMN) hj (hjM.trans hMN)
  conn i hi hiM := C.conn i hi (hiM.trans hMN)
  face_conn_self' hj hjM := C.face_conn_self' hj (hjM.trans hMN)
  face_conn_succ' hj hjM := C.face_conn_succ' hj (hjM.trans hMN)
  face_conn_ne' hi hiM hj hjM := C.face_conn_ne' hi (hiM.trans hMN) hj (hjM.trans hMN)
  conn_comp_succ_true' hi hiM := C.conn_comp_succ_true' hi (hiM.trans hMN)
  conn_comp_succ_false' hi hiM := C.conn_comp_succ_false' hi (hiM.trans hMN)
  conn_comp_ne' hi hiM hj hjM := C.conn_comp_ne' hi (hiM.trans hMN) hj (hjM.trans hMN)
  conn_self_of_fixed' hi hiM := C.conn_self_of_fixed' hi (hiM.trans hMN)
  conn_zigzag_succ' hi hiM := C.conn_zigzag_succ' hi (hiM.trans hMN)
  conn_zigzag_self' hi hiM := C.conn_zigzag_self' hi (hiM.trans hMN)
  conn_braid' hi hiM hj hjM := C.conn_braid' hi (hiM.trans hMN) hj (hjM.trans hMN)
  conn_shift' hi hiM := C.conn_shift' hi (hiM.trans hMN)
  conn_assoc' hi hiM := C.conn_assoc' hi (hiM.trans hMN)

/-- Connection map on `{x : S // C.IsFixedAbove M x}` for $N$-to-$M$ truncation. -/
noncomputable def truncConn {M N : ℕ} (hMN : M ≤ N) {S : Type u} (C : SingleSetCubNConnCat N S)
    (i : ℕ) (hi : 1 ≤ i) (hiM : i + 1 ≤ M) (α : Bool) (x : {x : S // C.IsFixedAbove M x}) :
    {x : S // C.IsFixedAbove M x} := by
  classical
  exact if h : C.IsFixed i hi (by omega) x.1 then
    ⟨C.conn i hi (hiM.trans hMN) α x.1, C.isFixedAbove_conn hMN hi hiM α x.2 h⟩
  else x

lemma truncConn_of_isFixed {M N : ℕ} (hMN : M ≤ N) {S : Type u} (C : SingleSetCubNConnCat N S)
    {i : ℕ} (hi : 1 ≤ i) (hiM : i + 1 ≤ M) (α : Bool) {x : {x : S // C.IsFixedAbove M x}}
    (hx : C.IsFixed i hi (by omega) x.1) :
    (C.truncConn hMN i hi hiM α x).1 = C.conn i hi (hiM.trans hMN) α x.1 := by
  classical
  simp only [truncConn, hx, ↓reduceDIte]

/-- Truncated single-set cubical $M$-category with connections on
`{x : S // C.IsFixedAbove M x}`. -/
noncomputable def truncStr {M N : ℕ} (hMN : M ≤ N) {S : Type u}
    (C : SingleSetCubNConnCat N S) : SingleSetCubNConnCat M {x : S // C.IsFixedAbove M x} :=
  restrict (C.toSubNCat hMN) (C.IsFixedAbove M) (C.toSingleSetCubNCat.truncStr hMN)
    (fun _ _ _ _ _ ↦ rfl)
    (fun i hi hiM x hx ↦ by
      classical exact congrArg Subtype.val (dite_eq_left_of_eq_true (eq_true hx)))
    (fun i hi hiM {x y} h ↦
      let hf := fun α (_ : _) hx ↦ C.toSingleSetCubNCat.isFixedAbove_face hMN hi hiM α hx
      let hc := fun _ _ h hx hy ↦ C.toSingleSetCubNCat.isFixedAbove_comp hMN hi hiM hx hy h
      ⟨restrictSingleSetCat_composable (C.cat i hi (hiM.trans hMN)) (C.IsFixedAbove M) hf hc h,
        restrictSingleSetCat_comp (C.cat i hi (hiM.trans hMN)) (C.IsFixedAbove M) hf hc h⟩)
    (C.truncConn hMN) (fun i hi hiM α x hx ↦ C.truncConn_of_isFixed hMN hi hiM α hx)

/-- Truncation functor $U^N_M : \SinCatG{N} \to \SinCatG{M}$ ($M \le N$). -/
noncomputable def truncNConnCat {M N : ℕ} (hMN : M ≤ N) : Obj.{u} N ⥤ Obj.{u} M where
  obj A := { Carrier := {x : A.Carrier // A.str.IsFixedAbove M x}, str := A.str.truncStr hMN }
  map {A B} f :=
    let f₀ : SingleSetCubNCat.Obj.mk A.Carrier A.str.toSingleSetCubNCat ⟶
        SingleSetCubNCat.Obj.mk B.Carrier B.str.toSingleSetCubNCat := f.toMorphism
    { toMorphism := show SingleSetCubNCat.Morphism _ _ from (SingleSetCubNCat.truncNCat hMN).map f₀
      map_conn' := fun i hi hiM α {x} hx ↦ by
        have hfx : A.str.IsFixed i hi (by omega) x.1 := congrArg Subtype.val hx
        have hfy : B.str.IsFixed i hi (by omega) (f.toFun x.1) :=
          f.toMorphism.map_isFixed hi (by omega) hfx
        apply Subtype.ext
        change f.toFun (A.str.truncConn hMN i hi hiM α x).1 = (B.str.truncConn hMN i hi hiM α _).1
        rw [A.str.truncConn_of_isFixed hMN hi hiM α hfx,
          B.str.truncConn_of_isFixed hMN hi hiM α hfy]
        exact f.map_conn i hi (hiM.trans hMN) α hfx }
  map_id _ := Morphism.ext rfl
  map_comp _ _ := Morphism.ext rfl

end SingleSetCubNConnCat

namespace SingleSetCubOmegaConnCat

/-- Forgetful $M$-category with connections obtained by restricting directions to
$1 \le i \le M$. -/
def toNCat (M : ℕ) {S : Type u} (C : SingleSetCubOmegaConnCat S) :
    SingleSetCubNConnCat M S where
  cat i hi _ := C.cat i hi
  sym i hi _ := C.sym i hi
  invSym i hi _ := C.invSym i hi
  face_comm' hi _ hj _ := C.face_comm' hi hj
  face_comp' hi _ hj _ := C.face_comp' hi hj
  interchange' hi _ hj _ := C.interchange' hi hj
  sym_fixed' hi _ := C.sym_fixed' hi
  invSym_fixed' hi _ := C.invSym_fixed' hi
  invSym_sym' hi _ := C.invSym_sym' hi
  sym_invSym' hi _ := C.sym_invSym' hi
  face_sym_eq' hj _ := C.face_sym_eq' hj
  face_sym_ne' hi _ hj _ := C.face_sym_ne' hi hj
  sym_comp_succ' hi _ := C.sym_comp_succ' hi
  sym_comp_ne' hi _ hj _ := C.sym_comp_ne' hi hj
  sym_self_of_fixed' hi _ := C.sym_self_of_fixed' hi
  sym_braid' hi _ hj _ := C.sym_braid' hi hj
  conn i hi _ := C.conn i hi
  face_conn_self' hj _ := C.face_conn_self' hj
  face_conn_succ' hj _ := C.face_conn_succ' hj
  face_conn_ne' hi _ hj _ := C.face_conn_ne' hi hj
  conn_comp_succ_true' hi _ := C.conn_comp_succ_true' hi
  conn_comp_succ_false' hi _ := C.conn_comp_succ_false' hi
  conn_comp_ne' hi _ hj _ := C.conn_comp_ne' hi hj
  conn_self_of_fixed' hi _ := C.conn_self_of_fixed' hi
  conn_zigzag_succ' hi _ := C.conn_zigzag_succ' hi
  conn_zigzag_self' hi _ := C.conn_zigzag_self' hi
  conn_braid' hi _ hj _ := C.conn_braid' hi hj
  conn_shift' hi _ := C.conn_shift' hi
  conn_assoc' hi _ := C.conn_assoc' hi

/-- Connection map on `{x : S // C.IsFixedAbove M x}` for $\omega$-to-$M$ truncation. -/
noncomputable def truncConn {S : Type u} (C : SingleSetCubOmegaConnCat S) (M i : ℕ) (hi : 1 ≤ i)
    (hiM : i + 1 ≤ M) (α : Bool) (x : {x : S // C.toSingleSetCubOmegaCat.IsFixedAbove M x}) :
    {x : S // C.toSingleSetCubOmegaCat.IsFixedAbove M x} := by
  classical
  exact if h : C.toSingleSetCubOmegaCat.IsFixed i hi x.1 then
    ⟨C.conn i hi α x.1, C.toSingleSetCubOmegaConnCatBase.isFixedAbove_conn hi hiM α x.2 h⟩
  else x

lemma truncConn_of_isFixed {S : Type u} (C : SingleSetCubOmegaConnCat S) (M : ℕ) {i : ℕ}
    (hi : 1 ≤ i) (hiM : i + 1 ≤ M) (α : Bool)
    {x : {x : S // C.toSingleSetCubOmegaCat.IsFixedAbove M x}}
    (hx : C.toSingleSetCubOmegaCat.IsFixed i hi x.1) :
    (C.truncConn M i hi hiM α x).1 = C.conn i hi α x.1 := by
  classical
  simp only [truncConn, hx, ↓reduceDIte]

/-- Truncated single-set cubical $M$-category with connections from an $\omega$-category. -/
noncomputable def truncStr (M : ℕ) {S : Type u} (C : SingleSetCubOmegaConnCat S) :
    SingleSetCubNConnCat M {x : S // C.toSingleSetCubOmegaCat.IsFixedAbove M x} :=
  SingleSetCubNConnCat.restrict (C.toNCat M) (C.toSingleSetCubOmegaCat.IsFixedAbove M)
    (C.toSingleSetCubOmegaCat.truncStr M)
    (fun _ _ _ _ _ ↦ rfl)
    (fun i hi hiM x hx ↦ by
      classical exact congrArg Subtype.val (dite_eq_left_of_eq_true (eq_true hx)))
    (fun i hi hiM {x y} h ↦
      let hf := fun α (_ : _) hx ↦ C.toSingleSetCubOmegaCat.isFixedAbove_face hi α hx
      let hc := fun _ _ h hx hy ↦ C.toSingleSetCubOmegaCat.isFixedAbove_comp hi hx hy h
      ⟨restrictSingleSetCat_composable (C.cat i hi) (C.toSingleSetCubOmegaCat.IsFixedAbove M)
          hf hc h,
        restrictSingleSetCat_comp (C.cat i hi) (C.toSingleSetCubOmegaCat.IsFixedAbove M)
          hf hc h⟩)
    (C.truncConn M) (fun i hi hiM α x hx ↦ C.truncConn_of_isFixed M hi hiM α hx)

/-- Truncation functor $U_M : \SinCatG{\omega} \to \SinCatG{M}$ restricting to $\Scal^{>M}$. -/
noncomputable def truncOmegaConnCat (M : ℕ) : Obj.{u} ⥤ SingleSetCubNConnCat.Obj.{u} M where
  obj A :=
    { Carrier := {x : A.Carrier // A.str.toSingleSetCubOmegaCat.IsFixedAbove M x}
      str := A.str.truncStr M }
  map {A B} f :=
    let f₀ : SingleSetCubOmegaCat.Obj.mk A.Carrier A.str.toSingleSetCubOmegaCat ⟶
        SingleSetCubOmegaCat.Obj.mk B.Carrier B.str.toSingleSetCubOmegaCat := f.toMorphism
    { toMorphism := show SingleSetCubNCat.Morphism _ _ from
        (SingleSetCubOmegaCat.truncOmegaCat M).map f₀
      map_conn' := fun i hi hiM α {x} hx ↦ by
        have hfx : A.str.toSingleSetCubOmegaCat.IsFixed i hi x.1 := congrArg Subtype.val hx
        have hfy : B.str.toSingleSetCubOmegaCat.IsFixed i hi (f.toFun x.1) :=
          f.toMorphism.map_isFixed hi hfx
        apply Subtype.ext
        change f.toFun (A.str.truncConn M i hi hiM α x).1 = (B.str.truncConn M i hi hiM α _).1
        rw [A.str.truncConn_of_isFixed M hi hiM α hfx, B.str.truncConn_of_isFixed M hi hiM α hfy]
        exact f.map_conn i hi α hfx }
  map_id _ := SingleSetCubNConnCat.Morphism.ext rfl
  map_comp _ _ := SingleSetCubNConnCat.Morphism.ext rfl

end SingleSetCubOmegaConnCat

end Papers.arxiv_2401_10553
