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

public import Papers.arxiv_2401_10553.ClassicalCubical
public import Papers.arxiv_2401_10553.SingleSetIteratedSym

/-!
# The Functor $\FC{(-)} : \SinCat{\omega} \to \CubCat{\omega}$

This module constructs the functor $\FC{(-)}$ from single-set cubical $\omega$-categories
to classical cubical $\omega$-categories from Malbos, Massacrier, and Struth
(`arXiv:2401.10553v3`, Section 3.2 `\label{SSS:FC}`, and
Appendix `\label{A:FC-well-defined}`):

1. **Cells, Faces, Degeneracies, and Composition**: `fcFace`, `fcDegen`, `fcComposable_iff`, and
   `fcComp` define the graded cell sets $\FC{\Scal}_n = \Scal^{>n}$, faces
   $\partial_{n+1,i}^\alpha = s_n \cdots s_i \delta_i^\alpha$, degeneracies
   $\epsilon_{n+1,i} = \tilde{s}_i \cdots \tilde{s}_n$, and partial compositions $\star_{n+1,i}$
   matching $\circ_i$.
2. **Classical Cubical $\omega$-Category Structure**: `fcObj` verifies all axioms (i)–(viii) of
   `ClassCubOmegaCat`, and `fcMap` constructs the induced morphism of classical cubical
   $\omega$-categories from any morphism in $\SinCat{\omega}$.
3. **The Functor $\FC{(-)}$**: `FC : SingleSetCubOmegaCat.Obj.{u} ⥤ ClassCubOmegaCat.{u}`
   together with `@[simp]` and unfolding API lemmas for `(fcObj C).Cell`, `.face`, `.degen`,
   `.comp`, and `(fcMap f).mapCell`.

## Main declarations

- `fcFace`, `fcDegen`, `fcComposable_iff`, `fcComp`
- `fcObj`, `fcMap`, `FC`

## Source correspondence

Compiled source `formal_arXiv_ExtendedVersion_V1.tex`
(`arXiv:2401.10553v3`, Section 3.2 and Appendix A.1):

- `\label{SSS:FC}`: `fcFace`, `fcDegen`, `fcComposable_iff`, `fcComp`, `fcObj`, `fcMap`.
- `\label{L:FC-well-defined}` and `\label{A:FC-well-defined}`: `fcObj` (axioms (i)–(viii)), `FC`.

## Formalization Notes

None (uses the repaired `i ≠ j` interchange condition on `ClassCubOmegaCat.interchange'`,
cf. Appendix A.1).
-/

@[expose] public section

namespace Papers.arxiv_2401_10553

open CategoryTheory

universe u v

/-! ### Auxiliary Iterated Symmetry and Morphism Lemmas -/

private lemma invSymcomp_succ_left {S : Type u} (C : SingleSetCubOmegaCat S) {i : ℕ}
    (hi : 1 ≤ i) (m : ℕ) (z : S) :
    C.invSymcomp i hi (m + 1) z = C.invSym i hi (C.invSymcomp (i + 1) (by omega) m z) := by
  rw [Nat.add_comm m 1, C.invSymcomp_add i hi 1 m,
    SingleSetCubOmegaCat.invSymcomp_succ, SingleSetCubOmegaCat.invSymcomp_zero,
    C.invSym_congr_idx (by omega) hi (Nat.add_zero i)]

private lemma face_invSymcomp_eq {S : Type u} (C : SingleSetCubOmegaCat S) {i : ℕ}
    (hi : 1 ≤ i) (m : ℕ) (α : Bool) {y : S} (hy : C.IsFixed (i + m) (by omega) y) :
    C.face i hi α (C.invSymcomp i hi m y) =
      C.invSymcomp i hi m (C.face (i + m) (by omega) α y) := by
  induction m generalizing i with
  | zero => exact C.face_congr_idx hi (by omega) rfl α y
  | succ m ih =>
    have hadd : i + (m + 1) = (i + 1) + m := by omega
    have hy' : C.IsFixed ((i + 1) + m) (by omega) y :=
      C.isFixed_congr_idx (by omega) (by omega) hadd hy
    rw [invSymcomp_succ_left C hi m y,
      C.face_invSym_eq hi α (C.invSymcomp_isFixed (i := i + 1) (by omega) m hy'),
      ih (by omega) hy', C.face_congr_idx (by omega) (by omega) hadd.symm α y,
      ← invSymcomp_succ_left C hi m _]

private lemma sym_invSymcomp_braid_gt {S : Type u} (C : SingleSetCubOmegaCat S)
    {p q i : ℕ} (hp : 1 ≤ p) (hi : 1 ≤ i) (hpi : p + q + 1 ≤ i) {x : S}
    (hxp : C.IsFixed (p + q) (by omega) x) (hxi : C.IsFixed i hi x) :
    C.sym i hi (C.invSymcomp p hp q x) = C.invSymcomp p hp q (C.sym i hi x) := by
  induction q generalizing x with
  | zero => rfl
  | succ q ih =>
    rw [SingleSetCubOmegaCat.invSymcomp_succ, SingleSetCubOmegaCat.invSymcomp_succ]
    have h1 : C.IsFixed (p + q) (by omega) (C.invSym (p + q) (by omega) x) :=
      C.invSym_fixed (by omega) hxp
    have h2 : C.IsFixed i hi (C.invSym (p + q) (by omega) x) :=
      C.isFixed_invSym_ne hi (j := p + q) (by omega) (by omega) (by omega) hxp hxi
    rw [ih (by omega) h1 h2,
      C.sym_invSym_braid hi (j := p + q) (by omega) (Or.inr (by omega)) hxi hxp]

private lemma symcomp_invSymcomp_braid_gt {S : Type u} (C : SingleSetCubOmegaCat S)
    {p q i k : ℕ} (hp : 1 ≤ p) (hi : 1 ≤ i) (hpi : p + q + 1 ≤ i) {x : S}
    (hxp : C.IsFixed (p + q) (by omega) x) (hxi : C.IsFixed i hi x) :
    C.symcomp i hi k (C.invSymcomp p hp q x) =
      C.invSymcomp p hp q (C.symcomp i hi k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [SingleSetCubOmegaCat.symcomp_succ, SingleSetCubOmegaCat.symcomp_succ, ih]
    have hx_p : C.IsFixed (p + q) (by omega) (C.symcomp i hi k x) :=
      C.isFixed_symcomp_of_lt (by omega) hi (by omega) k hxi hxp
    have hx_i : C.IsFixed (i + k) (by omega) (C.symcomp i hi k x) :=
      C.symcomp_isFixed hi k hxi
    exact sym_invSymcomp_braid_gt C hp (by omega) (by omega) hx_p hx_i

private lemma invSymcomp_self_succ {S : Type u} (C : SingleSetCubOmegaCat S)
    {j m : ℕ} (hj : 1 ≤ j) {y : S}
    (hy1 : C.IsFixed (j + m) (by omega) y)
    (hy2 : C.IsFixed (j + m + 1) (by omega) y) :
    C.invSymcomp j hj (m + 1) (C.invSymcomp j hj m y) =
      C.invSymcomp (j + 1) (by omega) m (C.invSymcomp j hj m y) := by
  induction m generalizing j with
  | zero =>
    rw [SingleSetCubOmegaCat.invSymcomp_zero, SingleSetCubOmegaCat.invSymcomp_zero,
      SingleSetCubOmegaCat.invSymcomp_succ, SingleSetCubOmegaCat.invSymcomp_zero,
      C.invSym_congr_idx (by omega) hj (Nat.add_zero j)]
    exact C.invSym_self_of_fixed hj hy1 hy2
  | succ m ih =>
    have hy1' : C.IsFixed ((j + 1) + m) (by omega) y :=
      C.isFixed_congr_idx (by omega) (by omega) (by omega) hy1
    have hy2' : C.IsFixed ((j + 1) + m + 1) (by omega) y :=
      C.isFixed_congr_idx (by omega) (by omega) (by omega) hy2
    have hy2'' : C.IsFixed ((j + 2) + m) (by omega) y :=
      C.isFixed_congr_idx (by omega) (by omega) (by omega) hy2
    set z := C.invSymcomp (j + 1) (by omega) m y
    have hz1 : C.IsFixed (j + 1) (by omega) z :=
      C.invSymcomp_isFixed (i := j + 1) (by omega) m hy1'
    have hz2 : C.IsFixed ((j + 2) + m) (by omega) z :=
      C.isFixed_invSymcomp_of_gt (m := (j + 2) + m) (by omega) (by omega) (by omega) hy1' hy2''
    set w := C.invSymcomp (j + 2) (by omega) m z
    have hw1 : C.IsFixed (j + 1) (by omega) w :=
      C.isFixed_invSymcomp_of_lt (m := j + 1) (by omega) (by omega) (by omega) m hz2 hz1
    have hw2 : C.IsFixed (j + 2) (by omega) w :=
      C.invSymcomp_isFixed (i := j + 2) (by omega) m hz2
    have hbraid : C.invSymcomp (j + 2) (by omega) m (C.invSym j hj z) = C.invSym j hj w :=
      (C.invSym_invSymcomp_braid hj (p := j + 2) (by omega) m (by omega) hz1 hz2).symm
    have hsplit_L : C.invSymcomp j hj (m + 2) (C.invSym j hj z) =
        C.invSym j hj (C.invSym (j + 1) (by omega) (C.invSym j hj w)) := by
      rw [invSymcomp_succ_left C hj (m + 1), invSymcomp_succ_left C (by omega) m, hbraid]
    calc
      C.invSymcomp j hj (m + 2) (C.invSymcomp j hj (m + 1) y)
          = C.invSym j hj (C.invSym (j + 1) (by omega) (C.invSym j hj w)) := by
            rw [invSymcomp_succ_left C hj m y, hsplit_L]
      _ = C.invSym (j + 1) (by omega) (C.invSym j hj (C.invSym (j + 1) (by omega) w)) :=
          C.invSym_yang_baxter hj hw1 hw2
      _ = C.invSym (j + 1) (by omega) (C.invSym j hj w) := by
          rw [← invSymcomp_succ_left C (by omega) m z, ih (by omega) hy1' hy2']
      _ = C.invSymcomp (j + 1) (by omega) (m + 1) (C.invSymcomp j hj (m + 1) y) := by
          rw [invSymcomp_succ_left C hj m y, invSymcomp_succ_left C (by omega) m, hbraid]

private lemma map_symcomp {S : Type u} {T : Type v} {C : SingleSetCubOmegaCat S}
    {D : SingleSetCubOmegaCat T} (f : SingleSetCubOmegaCat.Morphism C D)
    (i : ℕ) (hi : 1 ≤ i) (k : ℕ) {x : S} (hx : C.IsFixed i hi x) :
    f.toFun (C.symcomp i hi k x) = D.symcomp i hi k (f.toFun x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [SingleSetCubOmegaCat.symcomp_succ, SingleSetCubOmegaCat.symcomp_succ,
      f.map_sym (i + k) (by omega) (C.symcomp_isFixed hi k hx), ih]

private lemma map_invSymcomp {S : Type u} {T : Type v} {C : SingleSetCubOmegaCat S}
    {D : SingleSetCubOmegaCat T} (f : SingleSetCubOmegaCat.Morphism C D)
    (i : ℕ) (hi : 1 ≤ i) (k : ℕ) {x : S} (hx : C.IsFixed (i + k) (by omega) x) :
    f.toFun (C.invSymcomp i hi k x) = D.invSymcomp i hi k (f.toFun x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [SingleSetCubOmegaCat.invSymcomp_succ, SingleSetCubOmegaCat.invSymcomp_succ,
      ih (C.invSym_fixed (i := i + k) (by omega) hx),
      f.invSym_map (i + k) (by omega) hx]

/-! ### Operations on $\FC{\Scal}_n = \Scal^{>n}$ (`SSS:FC`) -/

/-- Face map $\partial_{n+1,i}^\alpha : \Scal^{>(n+1)} \to \Scal^{>n}$ of $\FC{\Scal}$,
defined by $\partial_{n+1,i}^\alpha x = s_n \cdots s_i \delta_i^\alpha x$. -/
def fcFace {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (α : Bool) (x : {x : S // C.IsFixedAbove (n + 1) x}) :
    {x : S // C.IsFixedAbove n x} :=
  ⟨C.symcomp i hi1 (n + 1 - i) (C.face i hi1 α x.1), by
    intro k hk hk1
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk_gt
    · exact C.isFixed_congr_idx (by omega) hk1 (by omega)
        (C.symcomp_isFixed hi1 (n + 1 - i) (C.isFixed_face_self i hi1 α x.1))
    · exact C.isFixed_symcomp_of_gt hk1 hi1 (by omega)
        (C.isFixed_face_self i hi1 α x.1)
        (C.isFixed_face_ne hk1 hi1 (by omega) α (x.2 k hk_gt hk1))⟩

@[simp]
lemma fcFace_val {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (α : Bool) (x : {x : S // C.IsFixedAbove (n + 1) x}) :
    (fcFace C i hi1 hin α x).1 = C.symcomp i hi1 (n + 1 - i) (C.face i hi1 α x.1) := rfl

/-- Degeneracy map $\epsilon_{n+1,i} : \Scal^{>n} \to \Scal^{>(n+1)}$ of $\FC{\Scal}$,
defined by $\epsilon_{n+1,i} x = \tilde{s}_i \cdots \tilde{s}_n x$. -/
def fcDegen {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (x : {x : S // C.IsFixedAbove n x}) :
    {x : S // C.IsFixedAbove (n + 1) x} :=
  ⟨C.invSymcomp i hi1 (n + 1 - i) x.1, by
    intro k hk hk1
    exact C.isFixed_invSymcomp_of_gt hk1 hi1 (by omega)
      (x.2 (i + (n + 1 - i)) (by omega) (by omega)) (x.2 k (by omega) hk1)⟩

@[simp]
lemma fcDegen_val {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (x : {x : S // C.IsFixedAbove n x}) :
    (fcDegen C i hi1 hin x).1 = C.invSymcomp i hi1 (n + 1 - i) x.1 := rfl

lemma fcDegen_fcFace_val {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n : ℕ} (i : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (α : Bool) (x : {x : S // C.IsFixedAbove (n + 1) x}) :
    (fcDegen C i hi1 hin (fcFace C i hi1 hin α x)).1 = C.face i hi1 α x.1 := by
  simp only [fcDegen_val, fcFace_val]
  exact C.invSymcomp_symcomp hi1 (n + 1 - i) (C.isFixed_face_self i hi1 α x.1)

/-- Composability equivalence in $\FC{\Scal}$:
$\partial_{n+1,i}^+ x = \partial_{n+1,i}^- y \iff \Delta_i(x, y)$. -/
lemma fcComposable_iff {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n : ℕ} (i : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (x y : {x : S // C.IsFixedAbove (n + 1) x}) :
    fcFace C i hi1 hin true x = fcFace C i hi1 hin false y ↔ C.Composable i hi1 x.1 y.1 := by
  constructor
  · intro h
    rw [C.composable_iff]
    calc
      C.face i hi1 true x.1
          = (fcDegen C i hi1 hin (fcFace C i hi1 hin true x)).1 :=
            (fcDegen_fcFace_val C i hi1 hin true x).symm
      _ = (fcDegen C i hi1 hin (fcFace C i hi1 hin false y)).1 := by rw [h]
      _ = C.face i hi1 false y.1 := fcDegen_fcFace_val C i hi1 hin false y
  · intro h
    apply Subtype.ext
    rw [fcFace_val, fcFace_val, (C.composable_iff i hi1 x.1 y.1).mp h]

/-- Partial composition $\star_{n+1,i}$ on $\Scal^{>(n+1)}$ in $\FC{\Scal}$, matching $\circ_i$. -/
noncomputable def fcComp {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n : ℕ} (i : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (x y : {x : S // C.IsFixedAbove (n + 1) x})
    (h : fcFace C i hi1 hin true x = fcFace C i hi1 hin false y) :
    {x : S // C.IsFixedAbove (n + 1) x} :=
  ⟨C.comp i hi1 x.1 y.1 ((fcComposable_iff C i hi1 hin x y).mp h),
    C.isFixedAbove_comp hi1 x.2 y.2 _⟩

@[simp]
lemma fcComp_val {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n : ℕ} (i : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (x y : {x : S // C.IsFixedAbove (n + 1) x})
    (h : fcFace C i hi1 hin true x = fcFace C i hi1 hin false y) :
    (fcComp C i hi1 hin x y h).1 =
      C.comp i hi1 x.1 y.1 ((fcComposable_iff C i hi1 hin x y).mp h) := rfl

/-! ### Classical Cubical $\omega$-Category Axioms for $\FC{\Scal}$ (`L:FC-well-defined`) -/

private lemma fc_comp_assoc {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n + 1) {a b c : {x : S // C.IsFixedAbove (n + 1) x}}
    (hab : fcFace C i hi1 hin true a = fcFace C i hi1 hin false b)
    (hbc : fcFace C i hi1 hin true b = fcFace C i hi1 hin false c)
    (ha_bc : fcFace C i hi1 hin true a =
      fcFace C i hi1 hin false (fcComp C i hi1 hin b c hbc))
    (hab_c : fcFace C i hi1 hin true (fcComp C i hi1 hin a b hab) =
      fcFace C i hi1 hin false c) :
    fcComp C i hi1 hin a (fcComp C i hi1 hin b c hbc) ha_bc =
      fcComp C i hi1 hin (fcComp C i hi1 hin a b hab) c hab_c := by
  apply Subtype.ext
  have hab' := (fcComposable_iff C i hi1 hin a b).mp hab
  have hbc' := (fcComposable_iff C i hi1 hin b c).mp hbc
  have hx_yz : (C.cat i hi1).Composable a.1 ((C.cat i hi1).comp b.1 c.1 hbc') := by
    rw [(C.cat i hi1).composable_iff, (C.cat i hi1).face_comp_left hbc']
    exact ((C.cat i hi1).composable_iff a.1 b.1).mp hab'
  have hxy_z : (C.cat i hi1).Composable ((C.cat i hi1).comp a.1 b.1 hab') c.1 := by
    rw [(C.cat i hi1).composable_iff, (C.cat i hi1).face_comp_right hab']
    exact ((C.cat i hi1).composable_iff b.1 c.1).mp hbc'
  have h1 : (fcComp C i hi1 hin a (fcComp C i hi1 hin b c hbc) ha_bc).1 =
      (C.cat i hi1).comp a.1 ((C.cat i hi1).comp b.1 c.1 hbc') hx_yz :=
    (fcComp_val C i hi1 hin a _ ha_bc).trans
      ((C.cat i hi1).comp_congr_cells rfl (fcComp_val C i hi1 hin b c hbc) _ _)
  have h2 : (fcComp C i hi1 hin (fcComp C i hi1 hin a b hab) c hab_c).1 =
      (C.cat i hi1).comp ((C.cat i hi1).comp a.1 b.1 hab') c.1 hxy_z :=
    (fcComp_val C i hi1 hin _ c hab_c).trans
      ((C.cat i hi1).comp_congr_cells (fcComp_val C i hi1 hin a b hab) rfl _ _)
  exact h1.trans (((C.cat i hi1).comp_assoc hab' hbc' hx_yz hxy_z).trans h2.symm)

private lemma fc_face_face {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n + 2) (α β : Bool)
    (a : {x : S // C.IsFixedAbove (n + 2) x}) :
    fcFace C i hi1 (by omega) α (fcFace C j (by omega) hjn β a) =
      fcFace C (j - 1) (by omega) (by omega) β (fcFace C i hi1 (by omega) α a) := by
  apply Subtype.ext
  rw [fcFace_val, fcFace_val, fcFace_val, fcFace_val]
  set w := C.face i hi1 α (C.face j (by omega) β a.1)
  have hwi : C.IsFixed i hi1 w := C.isFixed_face_self i hi1 α _
  have hwj : C.IsFixed j (by omega) w :=
    C.isFixed_face_ne (by omega) hi1 (by omega) α (C.isFixed_face_self j (by omega) β a.1)
  have hL : C.symcomp i hi1 (n + 1 - i)
        (C.face i hi1 α (C.symcomp j (by omega) (n + 2 - j) (C.face j (by omega) β a.1))) =
      C.symcomp (j - 1) (by omega) (n + 2 - j)
        (C.symcomp j (by omega) (n + 2 - j) (C.symcomp i hi1 (j - 1 - i) w)) := by
    rw [C.face_symcomp_lt hi1 (by omega) hij (n + 2 - j) α
      (C.isFixed_face_self j (by omega) β a.1)]
    have hsplit : n + 1 - i = (j - 1 - i) + (n + 2 - j) := by omega
    rw [hsplit, C.symcomp_add i hi1 (j - 1 - i) (n + 2 - j),
      C.symcomp_congr_idx (by omega) (by omega) (by omega : i + (j - 1 - i) = j - 1),
      C.symcomp_braid hi1 (by omega) (j - 1 - i) (n + 2 - j) (by omega) hwi hwj]
  have hR : C.symcomp (j - 1) (by omega) (n + 1 - (j - 1))
        (C.face (j - 1) (by omega) β (C.symcomp i hi1 (n + 2 - i) (C.face i hi1 α a.1))) =
      C.symcomp (j - 1) (by omega) (n + 2 - j)
        (C.symcomp j (by omega) (n + 2 - j) (C.symcomp i hi1 (j - 1 - i) w)) := by
    rw [C.face_symcomp_within (by omega) hi1 (by omega) (by omega) β
        (C.isFixed_face_self i hi1 α a.1),
      C.face_congr_idx (by omega) (by omega) (by omega : (j - 1) + 1 = j),
      C.face_comm (by omega) hi1 (by omega) β α a.1]
    have hself : C.symcomp i hi1 (j - i) w = C.symcomp i hi1 (j - 1 - i) w := by
      have hj_eq : j - i = (j - 1 - i) + 1 := by omega
      rw [hj_eq, SingleSetCubOmegaCat.symcomp_succ,
        C.sym_congr_idx (by omega) (by omega) (by omega : i + (j - 1 - i) = j - 1)]
      exact C.sym_self_of_fixed (i := j - 1) (by omega)
        (C.isFixed_congr_idx (by omega) (by omega) (by omega : i + (j - 1 - i) = j - 1)
          (C.symcomp_isFixed hi1 (j - 1 - i) hwi))
        (C.isFixed_symcomp_of_gt (by omega) hi1 (by omega) hwi
          (C.isFixed_congr_idx (by omega) (by omega) (by omega : j = j - 1 + 1) hwj))
    have hsplit : n + 2 - i = (j - i) + (n + 2 - j) := by omega
    have hlen : n + 1 - (j - 1) = n + 2 - j := by omega
    rw [hlen, hsplit, C.symcomp_add i hi1 (j - i) (n + 2 - j),
      C.symcomp_congr_idx (by omega) (by omega) (by omega : i + (j - i) = j), hself]
  exact hL.trans hR.symm

private lemma fc_interchange {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n i j : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) (hij : i ≠ j)
    {a b c d : {x : S // C.IsFixedAbove (n + 1) x}}
    (hab : fcFace C i hi1 hin true a = fcFace C i hi1 hin false b)
    (hcd : fcFace C i hi1 hin true c = fcFace C i hi1 hin false d)
    (hac : fcFace C j hj1 hjn true a = fcFace C j hj1 hjn false c)
    (hbd : fcFace C j hj1 hjn true b = fcFace C j hj1 hjn false d)
    (h_lhs : fcFace C j hj1 hjn true (fcComp C i hi1 hin a b hab) =
      fcFace C j hj1 hjn false (fcComp C i hi1 hin c d hcd))
    (h_rhs : fcFace C i hi1 hin true (fcComp C j hj1 hjn a c hac) =
      fcFace C i hi1 hin false (fcComp C j hj1 hjn b d hbd)) :
    fcComp C j hj1 hjn (fcComp C i hi1 hin a b hab) (fcComp C i hi1 hin c d hcd) h_lhs =
      fcComp C i hi1 hin (fcComp C j hj1 hjn a c hac)
        (fcComp C j hj1 hjn b d hbd) h_rhs := by
  apply Subtype.ext
  have hab' := (fcComposable_iff C i hi1 hin a b).mp hab
  have hcd' := (fcComposable_iff C i hi1 hin c d).mp hcd
  have hac' := (fcComposable_iff C j hj1 hjn a c).mp hac
  have hbd' := (fcComposable_iff C j hj1 hjn b d).mp hbd
  have heqL : (fcComp C j hj1 hjn (fcComp C i hi1 hin a b hab)
        (fcComp C i hi1 hin c d hcd) h_lhs).1 =
      C.comp j hj1 (C.comp i hi1 a.1 b.1 hab') (C.comp i hi1 c.1 d.1 hcd')
        (C.composable_interchange_left hi1 hj1 hij hab' hcd' hac' hbd') :=
    (fcComp_val C j hj1 hjn _ _ h_lhs).trans
      ((C.cat j hj1).comp_congr_cells (fcComp_val C i hi1 hin a b hab)
        (fcComp_val C i hi1 hin c d hcd) _ _)
  have heqR : (fcComp C i hi1 hin (fcComp C j hj1 hjn a c hac)
        (fcComp C j hj1 hjn b d hbd) h_rhs).1 =
      C.comp i hi1 (C.comp j hj1 a.1 c.1 hac') (C.comp j hj1 b.1 d.1 hbd')
        (C.composable_interchange_right hi1 hj1 hij hab' hcd' hac' hbd') :=
    (fcComp_val C i hi1 hin _ _ h_rhs).trans
      ((C.cat i hi1).comp_congr_cells (fcComp_val C j hj1 hjn a c hac)
        (fcComp_val C j hj1 hjn b d hbd) _ _)
  exact heqL.trans ((C.interchange hi1 hj1 hij hab' hcd' hac' hbd').trans heqR.symm)

private lemma fc_face_degen_lt {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n + 2) (α : Bool)
    (a : {x : S // C.IsFixedAbove (n + 1) x}) :
    fcFace C i hi1 (by omega) α (fcDegen C j (by omega) hjn a) =
      fcDegen C (j - 1) (by omega) (by omega) (fcFace C i hi1 (by omega) α a) := by
  apply Subtype.ext
  rw [fcFace_val, fcDegen_val, fcDegen_val, fcFace_val]
  have ha_fix : C.IsFixed (j + (n + 2 - j)) (by omega) a.1 :=
    a.2 (j + (n + 2 - j)) (by omega) (by omega)
  have ha_n2 : C.IsFixed (n + 2) (by omega) a.1 := a.2 (n + 2) (by omega) (by omega)
  have hx_i : C.IsFixed i hi1 (C.face i hi1 α a.1) := C.isFixed_face_self i hi1 α a.1
  have hx_n2 : C.IsFixed (n + 2) (by omega) (C.face i hi1 α a.1) :=
    C.isFixed_face_ne (by omega) hi1 (by omega) α ha_n2
  have hL : C.symcomp i hi1 (n + 2 - i)
        (C.face i hi1 α (C.invSymcomp j (by omega) (n + 2 - j) a.1)) =
      C.symcomp i hi1 (j - 1 - i) (C.face i hi1 α a.1) := by
    rw [C.face_invSymcomp_lt hi1 (by omega) hij (n + 2 - j) α ha_fix]
    exact C.symcomp_invSymcomp_lt_eq hi1 hij hjn hx_i hx_n2
  have hR : C.invSymcomp (j - 1) (by omega) (n + 1 - (j - 1))
        (C.symcomp i hi1 (n + 1 - i) (C.face i hi1 α a.1)) =
      C.symcomp i hi1 (j - 1 - i) (C.face i hi1 α a.1) := by
    have hsplit : n + 1 - i = (j - 1 - i) + (n + 2 - j) := by omega
    have hlen : n + 1 - (j - 1) = n + 2 - j := by omega
    rw [hlen, hsplit, C.symcomp_add i hi1 (j - 1 - i) (n + 2 - j),
      C.symcomp_congr_idx (by omega) (by omega) (by omega : i + (j - 1 - i) = j - 1)]
    exact C.invSymcomp_symcomp (by omega) (n + 2 - j)
      (C.isFixed_congr_idx (by omega) (by omega) (by omega : i + (j - 1 - i) = j - 1)
        (C.symcomp_isFixed hi1 (j - 1 - i) hx_i))
  exact hL.trans hR.symm

private lemma fc_face_degen_gt {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n i j : ℕ}
    (hj1 : 1 ≤ j) (hji : j < i) (hin : i ≤ n + 2) (α : Bool)
    (a : {x : S // C.IsFixedAbove (n + 1) x}) :
    fcFace C i (by omega) hin α (fcDegen C j hj1 (by omega) a) =
      fcDegen C j hj1 (by omega) (fcFace C (i - 1) (by omega) (by omega) α a) := by
  apply Subtype.ext
  rw [fcFace_val, fcDegen_val, fcDegen_val, fcFace_val]
  set x := C.face (i - 1) (by omega) α a.1
  have hxi : C.IsFixed (i - 1) (by omega) x := C.isFixed_face_self (i - 1) (by omega) α a.1
  have hxn2 : C.IsFixed (n + 2) (by omega) x :=
    C.isFixed_face_ne (by omega) (by omega) (by omega) α (a.2 (n + 2) (by omega) (by omega))
  have ha_fix : C.IsFixed (j + (n + 2 - j)) (by omega) a.1 :=
    a.2 (j + (n + 2 - j)) (by omega) (by omega)
  have hL : C.symcomp i (by omega) (n + 2 - i)
        (C.face i (by omega) α (C.invSymcomp j hj1 (n + 2 - j) a.1)) =
      C.invSymcomp j hj1 (i - 1 - j) x := by
    rw [C.face_invSymcomp_within hj1 hji (by omega) α ha_fix]
    have hsplit : n + 2 - j = (i - 1 - j) + (n + 3 - i) := by omega
    rw [hsplit, C.invSymcomp_add j hj1 (i - 1 - j) (n + 3 - i),
      C.invSymcomp_congr_idx (by omega) (by omega) (by omega : j + (i - 1 - j) = i - 1)]
    have h1n : n + 3 - i = 1 + (n + 2 - i) := by omega
    set u := C.invSymcomp i (by omega) (n + 2 - i) x
    have hxn2' : C.IsFixed (i + (n + 2 - i)) (by omega) x :=
      C.isFixed_congr_idx (by omega) (by omega) (by omega : n + 2 = i + (n + 2 - i)) hxn2
    have hu_i : C.IsFixed i (by omega) u :=
      C.invSymcomp_isFixed (i := i) (by omega) (n + 2 - i) hxn2'
    have hu_i1 : C.IsFixed (i - 1) (by omega) u :=
      C.isFixed_invSymcomp_of_lt (by omega) (by omega) (by omega) (n + 2 - i) hxn2' hxi
    have hkill : C.invSymcomp (i - 1) (by omega) (n + 3 - i) x = u := by
      rw [h1n, C.invSymcomp_add (i - 1) (by omega) 1 (n + 2 - i),
        SingleSetCubOmegaCat.invSymcomp_succ, SingleSetCubOmegaCat.invSymcomp_zero,
        C.invSymcomp_congr_idx (by omega) (by omega) (by omega : (i - 1) + 1 = i),
        C.invSym_congr_idx (by omega) (by omega) (by omega : i - 1 + 0 = i - 1)]
      exact C.invSym_self_of_fixed (i := i - 1) (by omega) hu_i1
        (C.isFixed_congr_idx (by omega) (by omega) (by omega : i = (i - 1) + 1) hu_i)
    rw [hkill, symcomp_invSymcomp_braid_gt C hj1 (by omega) (by omega)
        (C.isFixed_congr_idx (by omega) (by omega) (by omega : i - 1 = j + (i - 1 - j)) hu_i1)
        hu_i,
      C.symcomp_invSymcomp (by omega) (n + 2 - i) hxn2']
  have hR : C.invSymcomp j hj1 (n + 1 - j)
        (C.symcomp (i - 1) (by omega) (n + 1 - (i - 1)) x) =
      C.invSymcomp j hj1 (i - 1 - j) x := by
    have hsplit : n + 1 - j = (i - 1 - j) + (n + 2 - i) := by omega
    have hlen : n + 1 - (i - 1) = n + 2 - i := by omega
    rw [hlen, hsplit, C.invSymcomp_add j hj1 (i - 1 - j) (n + 2 - i),
      C.invSymcomp_congr_idx (by omega) (by omega) (by omega : j + (i - 1 - j) = i - 1),
      C.invSymcomp_symcomp (by omega) (n + 2 - i) hxi]
  exact hL.trans hR.symm

private lemma fc_degen_degen {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hjn : j ≤ n + 1) (a : {x : S // C.IsFixedAbove n x}) :
    fcDegen C i hi1 (by omega) (fcDegen C j (by omega) hjn a) =
      fcDegen C (j + 1) (by omega) (by omega) (fcDegen C i hi1 (by omega) a) := by
  apply Subtype.ext
  rw [fcDegen_val, fcDegen_val, fcDegen_val, fcDegen_val]
  have ha1 : C.IsFixed (j + (n + 1 - j)) (by omega) a.1 :=
    a.2 (j + (n + 1 - j)) (by omega) (by omega)
  have ha2 : C.IsFixed (j + (n + 1 - j) + 1) (by omega) a.1 :=
    a.2 (j + (n + 1 - j) + 1) (by omega) (by omega)
  have hL : C.invSymcomp i hi1 (n + 2 - i) (C.invSymcomp j (by omega) (n + 1 - j) a.1) =
      C.invSymcomp i hi1 (j - i)
        (C.invSymcomp (j + 1) (by omega) (n + 1 - j)
          (C.invSymcomp j (by omega) (n + 1 - j) a.1)) := by
    have hsplit : n + 2 - i = (j - i) + (n + 1 - j + 1) := by omega
    rw [hsplit, C.invSymcomp_add i hi1 (j - i) (n + 1 - j + 1),
      C.invSymcomp_congr_idx (by omega) (by omega) (by omega : i + (j - i) = j),
      invSymcomp_self_succ C (by omega) ha1 ha2]
  have hR : C.invSymcomp (j + 1) (by omega) (n + 2 - (j + 1))
        (C.invSymcomp i hi1 (n + 1 - i) a.1) =
      C.invSymcomp i hi1 (j - i)
        (C.invSymcomp (j + 1) (by omega) (n + 1 - j)
          (C.invSymcomp j (by omega) (n + 1 - j) a.1)) := by
    have hsplit : n + 1 - i = (j - i) + (n + 1 - j) := by omega
    have hlen : n + 2 - (j + 1) = n + 1 - j := by omega
    set w := C.invSymcomp j (by omega) (n + 1 - j) a.1
    have hw1 : C.IsFixed (i + (j - i)) (by omega) w :=
      C.isFixed_congr_idx (by omega) (by omega) (by omega : j = i + (j - i))
        (C.invSymcomp_isFixed (by omega) (n + 1 - j) ha1)
    have hw2 : C.IsFixed ((j + 1) + (n + 1 - j)) (by omega) w :=
      C.isFixed_invSymcomp_of_gt (by omega) (by omega) (by omega) ha1
        (C.isFixed_congr_idx (by omega) (by omega)
          (by omega : j + (n + 1 - j) + 1 = (j + 1) + (n + 1 - j)) ha2)
    rw [hlen, hsplit, C.invSymcomp_add i hi1 (j - i) (n + 1 - j),
      C.invSymcomp_congr_idx (by omega) (by omega) (by omega : i + (j - i) = j),
      ← C.invSymcomp_braid hi1 (by omega) (j - i) (n + 1 - j) (by omega) hw1 hw2]
  exact hL.trans hR.symm

/-! ### Classical Cubical Object, Morphism, and Functor $\FC{(-)}$ -/

/-- Classical cubical $\omega$-category $\FC{\Scal}$ associated to a single-set cubical
$\omega$-category `C` (`SSS:FC`, `L:FC-well-defined`). -/
noncomputable def fcObj {S : Type u} (C : SingleSetCubOmegaCat.{u} S) : ClassCubOmegaCat.{u} where
  Cell n := {x : S // C.IsFixedAbove n x}
  face i hi1 hin α x := fcFace C i hi1 hin α x
  degen i hi1 hin x := fcDegen C i hi1 hin x
  comp i hi1 hin a b h := fcComp C i hi1 hin a b h
  face_comp_false' := @fun n i hi1 hin _ _ _ ↦ Subtype.ext <| by
    rw [fcFace_val, fcComp_val, fcFace_val]
    exact congrArg (C.symcomp i hi1 (n + 1 - i)) ((C.cat i hi1).face_comp_left _)
  face_comp_true' := @fun n i hi1 hin _ _ _ ↦ Subtype.ext <| by
    rw [fcFace_val, fcComp_val, fcFace_val]
    exact congrArg (C.symcomp i hi1 (n + 1 - i)) ((C.cat i hi1).face_comp_right _)
  comp_assoc' := @fun _ _ hi1 hin _ _ _ hab hbc ha_bc hab_c ↦ by
    exact fc_comp_assoc C hi1 hin hab hbc ha_bc hab_c
  comp_degen_right' := @fun _ i hi1 hin a h ↦ Subtype.ext <| by
    rw [fcComp_val]
    have hunit := fcDegen_fcFace_val C i hi1 hin true a
    exact ((C.cat i hi1).comp_congr_cells rfl hunit _
      ((C.cat i hi1).composable_tgt a.1)).trans ((C.cat i hi1).comp_tgt a.1 _)
  degen_comp_left' := @fun _ i hi1 hin a h ↦ Subtype.ext <| by
    rw [fcComp_val]
    have hunit := fcDegen_fcFace_val C i hi1 hin false a
    exact ((C.cat i hi1).comp_congr_cells hunit rfl _
      ((C.cat i hi1).composable_src a.1)).trans ((C.cat i hi1).src_comp a.1 _)
  face_face' := @fun _ _ _ hi1 hij hjn α β a ↦ by exact fc_face_face C hi1 hij hjn α β a
  face_comp_lt' := @fun _ i j hi1 hij hjn α a b h _ ↦ Subtype.ext <| by
    rw [fcFace_val, fcComp_val, fcComp_val,
      C.face_comp hi1 (by omega) (by omega) α ((fcComposable_iff C j (by omega) hjn a b).mp h),
      C.symcomp_comp_within hi1 hij (by omega)
        (C.isFixed_face_self i hi1 α a.1) (C.isFixed_face_self i hi1 α b.1) _]
    exact (C.cat (j - 1) (by omega)).comp_congr_cells
      (fcFace_val C i hi1 (by omega) α a).symm (fcFace_val C i hi1 (by omega) α b).symm _ _
  face_comp_gt' := @fun _ i j hj1 hji hin α a b h _ ↦ Subtype.ext <| by
    rw [fcFace_val, fcComp_val, fcComp_val,
      C.face_comp (by omega) hj1 (by omega) α ((fcComposable_iff C j hj1 (by omega) a b).mp h),
      C.symcomp_comp_lt (by omega) hj1 hji
        (C.isFixed_face_self i (by omega) α a.1) (C.isFixed_face_self i (by omega) α b.1) _]
    exact (C.cat j hj1).comp_congr_cells
      (fcFace_val C i (by omega) hin α a).symm (fcFace_val C i (by omega) hin α b).symm _ _
  interchange' := @fun _ _ _ hi1 hin hj1 hjn hij _ _ _ _ hab hcd hac hbd h_lhs h_rhs ↦ by
    exact fc_interchange C hi1 hin hj1 hjn hij hab hcd hac hbd h_lhs h_rhs
  face_degen_lt' := @fun _ _ _ hi1 hij hjn α a ↦ by exact fc_face_degen_lt C hi1 hij hjn α a
  face_degen_eq' := @fun n i hi1 hin α a ↦ Subtype.ext <| by
    rw [fcFace_val, fcDegen_val]
    have ha_fix : C.IsFixed (i + (n + 1 - i)) (by omega) a.1 :=
      a.2 (i + (n + 1 - i)) (by omega) (by omega)
    rw [face_invSymcomp_eq C hi1 (n + 1 - i) α ha_fix,
      (C.isFixed_iff_face (i + (n + 1 - i)) (by omega) α a.1).mp ha_fix]
    exact C.symcomp_invSymcomp hi1 (n + 1 - i) ha_fix
  face_degen_gt' := @fun _ _ _ hj1 hji hin α a ↦ by exact fc_face_degen_gt C hj1 hji hin α a
  degen_comp_le' := @fun n i j hi1 hij hjn a b h _ ↦ Subtype.ext <| by
    rw [fcDegen_val, fcComp_val, fcComp_val,
      C.invSymcomp_comp_within hi1 hij (by omega)
        (a.2 (i + (n + 2 - i)) (by omega) (by omega))
        (b.2 (i + (n + 2 - i)) (by omega) (by omega))
        ((fcComposable_iff C j (by omega) hjn a b).mp h)]
    exact (C.cat (j + 1) (by omega)).comp_congr_cells
      (fcDegen_val C i hi1 (by omega) a).symm (fcDegen_val C i hi1 (by omega) b).symm _ _
  degen_comp_gt' := @fun n i j hj1 hji hin a b h _ ↦ Subtype.ext <| by
    rw [fcDegen_val, fcComp_val, fcComp_val,
      C.invSymcomp_comp_lt (by omega) hj1 hji
        (a.2 (i + (n + 2 - i)) (by omega) (by omega))
        (b.2 (i + (n + 2 - i)) (by omega) (by omega))
        ((fcComposable_iff C j hj1 (by omega) a b).mp h)]
    exact (C.cat j hj1).comp_congr_cells
      (fcDegen_val C i (by omega) hin a).symm (fcDegen_val C i (by omega) hin b).symm _ _
  degen_degen' := @fun _ _ _ hi1 hij hjn a ↦ by exact fc_degen_degen C hi1 hij hjn a

lemma fcObj_cell {S : Type u} (C : SingleSetCubOmegaCat.{u} S) (n : ℕ) :
    (fcObj C).Cell n = {x : S // C.IsFixedAbove n x} := rfl

lemma fcObj_face {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (α : Bool) (x : (fcObj C).Cell (n + 1)) :
    (fcObj C).face i hi1 hin α x = fcFace C i hi1 hin α x := rfl

lemma fcObj_degen {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (x : (fcObj C).Cell n) :
    (fcObj C).degen i hi1 hin x = fcDegen C i hi1 hin x := rfl

lemma fcObj_comp {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (x y : (fcObj C).Cell (n + 1))
    (h : (fcObj C).face i hi1 hin true x = (fcObj C).face i hi1 hin false y) :
    (fcObj C).comp i hi1 hin x y h = fcComp C i hi1 hin x y h := rfl

@[simp]
lemma fcObj_face_val {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (α : Bool) (x : (fcObj C).Cell (n + 1)) :
    ((fcObj C).face i hi1 hin α x).1 = C.symcomp i hi1 (n + 1 - i) (C.face i hi1 α x.1) := rfl

@[simp]
lemma fcObj_degen_val {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (x : (fcObj C).Cell n) :
    ((fcObj C).degen i hi1 hin x).1 = C.invSymcomp i hi1 (n + 1 - i) x.1 := rfl

lemma fcObj_composable_iff {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n : ℕ} (i : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (x y : (fcObj C).Cell (n + 1)) :
    (fcObj C).face i hi1 hin true x = (fcObj C).face i hi1 hin false y ↔
      C.Composable i hi1 x.1 y.1 :=
  fcComposable_iff C i hi1 hin x y

@[simp]
lemma fcObj_comp_val {S : Type u} (C : SingleSetCubOmegaCat.{u} S) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (x y : (fcObj C).Cell (n + 1))
    (h : (fcObj C).face i hi1 hin true x = (fcObj C).face i hi1 hin false y) :
    ((fcObj C).comp i hi1 hin x y h).1 =
      C.comp i hi1 x.1 y.1 ((fcObj_composable_iff C i hi1 hin x y).mp h) := rfl

/-- Morphism $\FC{f} : \FC{\Scal} \to \FC{\Scal'}$ in $\CubCat{\omega}$ induced by a morphism
$f : \Scal \to \Scal'$ in $\SinCat{\omega}$ (`SSS:FC`, `L:FC-well-defined`). -/
def fcMap {S T : Type u} {C : SingleSetCubOmegaCat.{u} S} {D : SingleSetCubOmegaCat.{u} T}
    (f : C.Morphism D) : (fcObj C).Morphism (fcObj D) where
  mapCell _ x := ⟨f.toFun x.1, f.map_isFixedAbove x.2⟩
  map_face' := @fun n i hi1 hin α a ↦ by
    apply Subtype.ext
    have hL : ((fcObj C).face i hi1 hin α a).1 =
        C.symcomp i hi1 (n + 1 - i) (C.face i hi1 α a.1) := rfl
    have hR : ((fcObj D).face i hi1 hin α ⟨f.toFun a.1, f.map_isFixedAbove a.2⟩).1 =
        D.symcomp i hi1 (n + 1 - i) (D.face i hi1 α (f.toFun a.1)) := rfl
    exact (congrArg f.toFun hL).trans
      ((map_symcomp f i hi1 (n + 1 - i) (C.isFixed_face_self i hi1 α a.1)).trans
        ((congrArg (D.symcomp i hi1 (n + 1 - i)) (f.map_face i hi1 α a.1)).trans hR.symm))
  map_degen' := @fun n i hi1 hin a ↦ by
    apply Subtype.ext
    have hL : ((fcObj C).degen i hi1 hin a).1 = C.invSymcomp i hi1 (n + 1 - i) a.1 := rfl
    have hR : ((fcObj D).degen i hi1 hin ⟨f.toFun a.1, f.map_isFixedAbove a.2⟩).1 =
        D.invSymcomp i hi1 (n + 1 - i) (f.toFun a.1) := rfl
    exact (congrArg f.toFun hL).trans
      ((map_invSymcomp f i hi1 (n + 1 - i)
        (a.2 (i + (n + 1 - i)) (by omega) (by omega))).trans hR.symm)
  map_comp' := @fun n i hi1 hin a b h h' ↦ by
    apply Subtype.ext
    have hc : C.Composable i hi1 a.1 b.1 := (fcObj_composable_iff C i hi1 hin a b).mp h
    have hc' : D.Composable i hi1 (f.toFun a.1) (f.toFun b.1) :=
      (fcComposable_iff D i hi1 hin ⟨f.toFun a.1, f.map_isFixedAbove a.2⟩
        ⟨f.toFun b.1, f.map_isFixedAbove b.2⟩).mp h'
    have hL : ((fcObj C).comp i hi1 hin a b h).1 = C.comp i hi1 a.1 b.1 hc := rfl
    have hR : ((fcObj D).comp i hi1 hin ⟨f.toFun a.1, f.map_isFixedAbove a.2⟩
        ⟨f.toFun b.1, f.map_isFixedAbove b.2⟩ h').1 =
        D.comp i hi1 (f.toFun a.1) (f.toFun b.1) hc' := rfl
    exact (congrArg f.toFun hL).trans ((f.map_comp i hi1 hc hc').trans hR.symm)

@[simp]
lemma fcMap_mapCell {S T : Type u} {C : SingleSetCubOmegaCat.{u} S}
    {D : SingleSetCubOmegaCat.{u} T} (f : C.Morphism D) (n : ℕ) (x : (fcObj C).Cell n) :
    (fcMap f).mapCell n x = ⟨f.toFun x.1, f.map_isFixedAbove x.2⟩ := rfl

lemma fcMap_mapCell_val {S T : Type u} {C : SingleSetCubOmegaCat.{u} S}
    {D : SingleSetCubOmegaCat.{u} T} (f : C.Morphism D) (n : ℕ) (x : (fcObj C).Cell n) :
    ((fcMap f).mapCell n x).1 = f.toFun x.1 := rfl

/-- The functor $\FC{(-)} : \SinCat{\omega} \to \CubCat{\omega}$ (`SSS:FC`, `L:FC-well-defined`).
-/
noncomputable def FC : SingleSetCubOmegaCat.Obj.{u} ⥤ ClassCubOmegaCat.{u} where
  obj A := fcObj A.str
  map f := fcMap f
  map_id _ := by apply ClassCubOmegaCat.Morphism.ext; rfl
  map_comp _ _ := by apply ClassCubOmegaCat.Morphism.ext; rfl

lemma FC_obj (A : SingleSetCubOmegaCat.Obj.{u}) : FC.obj A = fcObj A.str := rfl

lemma FC_map {A B : SingleSetCubOmegaCat.Obj.{u}} (f : A ⟶ B) : FC.map f = fcMap f := rfl

lemma FC_obj_cell (A : SingleSetCubOmegaCat.Obj.{u}) (n : ℕ) :
    (FC.obj A).Cell n = {x : A.Carrier // A.str.IsFixedAbove n x} := rfl

lemma FC_obj_face (A : SingleSetCubOmegaCat.Obj.{u}) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (α : Bool) (x : (FC.obj A).Cell (n + 1)) :
    (FC.obj A).face i hi1 hin α x = fcFace A.str i hi1 hin α x := rfl

lemma FC_obj_degen (A : SingleSetCubOmegaCat.Obj.{u}) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (x : (FC.obj A).Cell n) :
    (FC.obj A).degen i hi1 hin x = fcDegen A.str i hi1 hin x := rfl

lemma FC_obj_comp (A : SingleSetCubOmegaCat.Obj.{u}) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (x y : (FC.obj A).Cell (n + 1))
    (h : (FC.obj A).face i hi1 hin true x = (FC.obj A).face i hi1 hin false y) :
    (FC.obj A).comp i hi1 hin x y h = fcComp A.str i hi1 hin x y h := rfl

@[simp]
lemma FC_obj_face_val (A : SingleSetCubOmegaCat.Obj.{u}) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (α : Bool) (x : (FC.obj A).Cell (n + 1)) :
    ((FC.obj A).face i hi1 hin α x).1 =
      A.str.symcomp i hi1 (n + 1 - i) (A.str.face i hi1 α x.1) := rfl

@[simp]
lemma FC_obj_degen_val (A : SingleSetCubOmegaCat.Obj.{u}) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (x : (FC.obj A).Cell n) :
    ((FC.obj A).degen i hi1 hin x).1 = A.str.invSymcomp i hi1 (n + 1 - i) x.1 := rfl

lemma FC_obj_composable_iff (A : SingleSetCubOmegaCat.Obj.{u}) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (x y : (FC.obj A).Cell (n + 1)) :
    (FC.obj A).face i hi1 hin true x = (FC.obj A).face i hi1 hin false y ↔
      A.str.Composable i hi1 x.1 y.1 :=
  fcComposable_iff A.str i hi1 hin x y

@[simp]
lemma FC_obj_comp_val (A : SingleSetCubOmegaCat.Obj.{u}) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (x y : (FC.obj A).Cell (n + 1))
    (h : (FC.obj A).face i hi1 hin true x = (FC.obj A).face i hi1 hin false y) :
    ((FC.obj A).comp i hi1 hin x y h).1 =
      A.str.comp i hi1 x.1 y.1 ((FC_obj_composable_iff A i hi1 hin x y).mp h) := rfl

@[simp]
lemma FC_map_mapCell {A B : SingleSetCubOmegaCat.Obj.{u}} (f : A ⟶ B) (n : ℕ)
    (x : (FC.obj A).Cell n) :
    (FC.map f).mapCell n x = ⟨f.toFun x.1, f.map_isFixedAbove x.2⟩ := rfl

lemma FC_map_mapCell_val {A B : SingleSetCubOmegaCat.Obj.{u}} (f : A ⟶ B) (n : ℕ)
    (x : (FC.obj A).Cell n) :
    ((FC.map f).mapCell n x).1 = f.toFun x.1 := rfl

end Papers.arxiv_2401_10553
