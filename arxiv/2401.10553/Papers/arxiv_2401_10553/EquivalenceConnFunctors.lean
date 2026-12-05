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

public import Papers.arxiv_2401_10553.Connections
public import Papers.arxiv_2401_10553.ClassicalCubicalConn
public import Papers.arxiv_2401_10553.EquivalenceFC
public import Papers.arxiv_2401_10553.EquivalenceFS

/-!
# The Connection Functors $F_{\mathrm{C}}^\Gamma$ and $F_{\mathrm{S}}^\Gamma$

Extends $\FC{(-)}$ and $\FS{(-)}$ to cubical $\omega$-categories with connections
(`arXiv:2401.10553v1`, Section 3.3 `SSS:FCG`, `L:FCG-well-defined`, `SSS:FSG`,
`L:FSG-well-defined`, and Appendices A.3–A.4 `A:FCG-well-defined`, `A:FSG-well-defined`):

- **$\FCG{(-)}$**: `fcgConn`, `fcgBaseObj`, `fcgObj`, `fcgMap`, and `FCG`.
- **$\FSG{(-)}$**: `ClassCubOmegaConnCatBase.degenLastDiagram_map_conn`, `conn_face_embedStep`,
  `fsgConn`, `fsgBaseObj`, `fsgObj`, `fsgMap`, and `FSG`.

## Formalization Notes

None (factors through `*Base` so `ErrataWitnesses.lean` can reuse the base constructions).
-/

@[expose] public section

namespace Papers.arxiv_2401_10553

open CategoryTheory
open SingleSetCubOmegaCat (symcomp_succ symcomp_zero invSymcomp_succ invSymcomp_zero)

universe u

/-! ### Auxiliary Iterated Symmetry and Connection Braiding Helpers -/

private lemma fix_idx {S : Type u} {C : SingleSetCubOmegaCat S} {i j : ℕ}
    {hi : 1 ≤ i} {hj : 1 ≤ j} (h : i = j) {x : S} (hx : C.IsFixed i hi x) :
    C.IsFixed j hj x := C.isFixed_congr_idx hi hj h hx

private lemma invSymcomp_succ_left {S : Type u} {C : SingleSetCubOmegaCat S} {i : ℕ}
    (hi : 1 ≤ i) (m : ℕ) (z : S) :
    C.invSymcomp i hi (m + 1) z = C.invSym i hi (C.invSymcomp (i + 1) (by omega) m z) := by
  rw [Nat.add_comm m 1, C.invSymcomp_add i hi 1 m, invSymcomp_succ, invSymcomp_zero,
    C.invSym_congr_idx (by omega) hi (Nat.add_zero i)]

private lemma invSymcomp_self_succ {S : Type u} {C : SingleSetCubOmegaCat S} {j m : ℕ}
    (hj : 1 ≤ j) {y : S} (hy1 : C.IsFixed (j + m) (by omega) y)
    (hy2 : C.IsFixed (j + m + 1) (by omega) y) :
    C.invSymcomp j hj (m + 1) (C.invSymcomp j hj m y) =
      C.invSymcomp (j + 1) (by omega) m (C.invSymcomp j hj m y) := by
  induction m generalizing j with
  | zero =>
    rw [invSymcomp_zero, invSymcomp_zero, invSymcomp_succ, invSymcomp_zero,
      C.invSym_congr_idx (by omega) hj (Nat.add_zero j)]
    exact C.invSym_self_of_fixed hj hy1 hy2
  | succ m ih =>
    have hy1' : C.IsFixed (j + 1 + m) (by omega) y := fix_idx (by omega) hy1
    have hy2' : C.IsFixed (j + 1 + m + 1) (by omega) y := fix_idx (by omega) hy2
    have hz1 := C.invSymcomp_isFixed (i := j + 1) (by omega) m hy1'
    have hz2 := C.isFixed_invSymcomp_of_gt (m := j + 2 + m) (by omega) (by omega) (by omega) hy1'
      (fix_idx (by omega) hy2)
    rw [invSymcomp_succ_left hj m y, invSymcomp_succ_left hj (m + 1),
      invSymcomp_succ_left (by omega) m,
      ← C.invSym_invSymcomp_braid hj (p := j + 2) (by omega) m (by omega) hz1 hz2,
      C.invSym_yang_baxter hj (C.isFixed_invSymcomp_of_lt (m := j + 1) (by omega) (by omega)
        (by omega) m hz2 hz1) (C.invSymcomp_isFixed (i := j + 2) (by omega) m hz2),
      ← invSymcomp_succ_left (by omega) m, ih (by omega) hy1' hy2',
      C.invSymcomp_congr_idx (by omega) (by omega) (by omega : j + 1 + 1 = j + 2)]

private lemma symcomp_conn_braid {S : Type u} {C : SingleSetCubOmegaConnCatBase S}
    (p j q : ℕ) (hp : 1 ≤ p) (hj : 1 ≤ j) (hpj : p + q + 1 ≤ j ∨ j + 2 ≤ p) (β : Bool)
    {x : S} (hxp : C.IsFixed p hp x) (hxj : C.IsFixed j hj x) :
    C.symcomp p hp q (C.conn j hj β x) = C.conn j hj β (C.symcomp p hp q x) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [symcomp_succ, symcomp_succ, ih (by omega)]
    exact (C.conn_sym_braid hj (by omega) (by omega) β (hpj.elim
      (fun _ ↦ C.isFixed_symcomp_of_gt hj hp (by omega) hxp hxj)
      (fun _ ↦ C.isFixed_symcomp_of_lt hj hp (by omega) q hxp hxj))
      (C.symcomp_isFixed hp q hxp)).symm

private lemma invSymcomp_conn_braid {S : Type u} {C : SingleSetCubOmegaConnCatBase S}
    (p j q : ℕ) (hp : 1 ≤ p) (hj : 1 ≤ j) (hpj : p + q + 1 ≤ j ∨ j + 2 ≤ p) (β : Bool)
    {x : S} (hxj : C.IsFixed j hj x) (hxp : C.IsFixed (p + q) (by omega) x) :
    C.invSymcomp p hp q (C.conn j hj β x) = C.conn j hj β (C.invSymcomp p hp q x) := by
  induction q generalizing x with
  | zero => rfl
  | succ q ih =>
    rw [invSymcomp_succ, invSymcomp_succ,
      ← C.conn_invSym_braid hj (j := p + q) (by omega) (by omega) β hxj hxp]
    exact ih (by omega) (C.isFixed_invSym_ne hj (j := p + q) (by omega) (by omega) (by omega)
      hxp hxj) (C.invSym_fixed (i := p + q) (by omega) hxp)

private lemma invSymcomp_conn_eq {S : Type u} {C : SingleSetCubOmegaConnCatBase S}
    {j m : ℕ} (hj : 1 ≤ j) (β : Bool) {x : S}
    (hx1 : C.IsFixed j hj x) (hx2 : C.IsFixed (j + m + 2) (by omega) x) :
    C.invSymcomp j hj (m + 2) (C.conn j hj β x) =
      C.conn (j + 1) (by omega) β (C.invSymcomp (j + 1) (by omega) (m + 1) x) := by
  rw [invSymcomp_succ_left hj (m + 1)]
  cases m with
  | zero =>
    rw [invSymcomp_succ_left (by omega) 0, invSymcomp_zero,
      invSymcomp_succ_left (by omega) 0, invSymcomp_zero]
    exact C.invSym_invSym_conn_eq hj β hx1 hx2
  | succ m =>
    have hx2' : C.IsFixed (j + 2 + (m + 1)) (by omega) x := fix_idx (by omega) hx2
    rw [invSymcomp_succ_left (by omega) (m + 1),
      invSymcomp_conn_braid (j + 2) j (m + 1) (by omega) hj (Or.inr (by omega)) β hx1 hx2',
      C.invSym_invSym_conn_eq hj β (C.isFixed_invSymcomp_of_lt hj (by omega) (by omega) (m + 1)
        hx2' hx1) (C.invSymcomp_isFixed (i := j + 2) (by omega) (m + 1) hx2'),
      invSymcomp_succ_left (by omega) (m + 1)]

private lemma sym_invSymcomp_eq {S : Type u} {C : SingleSetCubOmegaCat S} {n i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n + 1) {z : S} (hz : C.IsFixedAbove (n + 1) z) :
    C.sym i hi1 (C.invSymcomp i hi1 (n + 2 - i) z) =
      C.invSymcomp (i + 1) (by omega) (n + 2 - (i + 1)) z := by
  rw [show n + 2 - i = (n + 2 - (i + 1)) + 1 by omega,
    invSymcomp_succ_left hi1 (n + 2 - (i + 1)), C.sym_invSym hi1
      (C.invSymcomp_isFixed (by omega) (n + 2 - (i + 1)) (hz _ (by omega) (by omega)))]

private lemma map_invSymcomp {S T : Type u} {C : SingleSetCubOmegaCat S}
    {D : SingleSetCubOmegaCat T} (f : SingleSetCubOmegaCat.Morphism C D)
    (i : ℕ) (hi : 1 ≤ i) (k : ℕ) {x : S} (hx : C.IsFixed (i + k) (by omega) x) :
    f.toFun (C.invSymcomp i hi k x) = D.invSymcomp i hi k (f.toFun x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [invSymcomp_succ, invSymcomp_succ,
      ih (C.invSym_fixed (i := i + k) (by omega) hx), f.invSym_map (i + k) (by omega) hx]

private lemma conn_congr_idx {S : Type u} {C : SingleSetCubOmegaConnCatBase S} {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i = j) (α : Bool) (x : S) :
    C.conn i hi α x = C.conn j hj α x := by subst hij; rfl

/-! ### The Functor $F_{\mathrm{C}}^\Gamma$ (`SSS:FCG`, `L:FCG-well-defined`) -/

/-- Connection map $\Gamma_{n+2,i}^\alpha : \FC{\Scal}_{n+1} \to \FC{\Scal}_{n+2}$ in
$\FCG{\Scal}$, defined by $\gamma_i^\alpha \tilde{s}_i \cdots \tilde{s}_{n+1}$ (`SSS:FCG`). -/
def fcgConn {S : Type u} (C : SingleSetCubOmegaConnCatBase S) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (α : Bool) (x : (fcObj C.toSingleSetCubOmegaCat).Cell (n + 1)) :
    (fcObj C.toSingleSetCubOmegaCat).Cell (n + 2) :=
  ⟨C.conn i hi1 α (C.invSymcomp i hi1 (n + 2 - i) x.1), by
    have hx := x.2 (i + (n + 2 - i)) (by omega) (by omega)
    exact C.isFixedAbove_conn hi1 (by omega : i + 1 ≤ n + 2) α
      (fun k hk hk1 ↦ C.isFixed_invSymcomp_of_gt hk1 hi1 (by omega) hx (x.2 k (by omega) hk1))
      (C.invSymcomp_isFixed hi1 (n + 2 - i) hx)⟩

@[simp]
lemma fcgConn_val {S : Type u} (C : SingleSetCubOmegaConnCatBase S) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (α : Bool) (x : (fcObj C.toSingleSetCubOmegaCat).Cell (n + 1)) :
    (fcgConn C i hi1 hin α x).1 = C.conn i hi1 α (C.invSymcomp i hi1 (n + 2 - i) x.1) := rfl

private lemma fcg_face_conn_opp {S : Type u} (C : SingleSetCubOmegaConnCatBase S) {n j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) (α : Bool) (a : S) (ha : C.IsFixedAbove (n + 1) a) :
    C.face (j + 1) (by omega) (!α) (C.invSymcomp j hj1 (n + 2 - j) a) =
      C.invSymcomp j hj1 (n + 2 - j) (C.face j hj1 (!α) a) := by
  have ha2 := ha ((j + 1) + (n + 1 - j)) (by omega) (by omega)
  rw [show n + 2 - j = (n + 1 - j) + 1 by omega, invSymcomp_succ_left hj1 (n + 1 - j)]
  exact (C.face_invSym_succ hj1 (!α) (C.invSymcomp_isFixed (i := j + 1) (by omega)
    (n + 1 - j) ha2)).trans ((congrArg (C.invSym j hj1)
      (C.face_invSymcomp_lt hj1 (by omega) (Nat.lt_succ_self j) (n + 1 - j) (!α) ha2)).trans
    (invSymcomp_succ_left hj1 (n + 1 - j) _).symm)

/-- `ClassCubOmegaConnCatBase` structure on $\FC{\Scal}$ (`SSS:FCG`, `L:FCG-well-defined`,
`A:FCG-well-defined`), separated from `conn_conn_eq'` for errata witnesses. -/
noncomputable def fcgBaseObj {S : Type u} (C : SingleSetCubOmegaConnCatBase S) :
    ClassCubOmegaConnCatBase.{u} where
  toClassCubOmegaCat := fcObj C.toSingleSetCubOmegaCat
  conn := fun {_} i hi1 hin α x ↦ fcgConn C i hi1 hin α x
  face_conn_lt' := @fun n i j hi1 hij hjn α β a ↦ Subtype.ext <| by
    rcases a with ⟨a, ha⟩
    change C.symcomp i hi1 (n + 3 - i) (C.face i hi1 α (C.conn j (by omega) β
        (C.invSymcomp j (by omega) (n + 3 - j) a))) = C.conn (j - 1) (by omega) β
      (C.invSymcomp (j - 1) (by omega) (n + 2 - (j - 1))
        (C.symcomp i hi1 (n + 2 - i) (C.face i hi1 α a)))
    have ha3 := ha (j + (n + 3 - j)) (by omega) (by omega)
    rw [C.face_conn_ne hi1 (by omega) (by omega) (by omega) α β
        (C.invSymcomp_isFixed (i := j) (by omega) (n + 3 - j) ha3),
      congrArg (C.conn j _ β) (C.face_invSymcomp_lt hi1 (by omega) hij (n + 3 - j) α ha3)]
    set x := C.face i hi1 α a; set u := C.symcomp i hi1 (j - 1 - i) x
    have hxi := C.isFixed_face_self i hi1 α a
    have hx3 := C.isFixed_face_ne (by omega) hi1 (by omega) α ha3
    have huj : C.IsFixed (j - 1) (by omega) u :=
      fix_idx (by omega) (C.symcomp_isFixed hi1 (j - 1 - i) hxi)
    have hu3 := C.isFixed_symcomp_of_gt (m := j + (n + 3 - j)) (j := j - 1 - i)
      (by omega) hi1 (by omega) hxi hx3
    have hu' : C.IsFixed (j + 1 + (n + 2 - j)) (by omega) u := fix_idx (by omega) hu3
    refine (?_ : C.symcomp i hi1 (n + 3 - i) (C.conn j (by omega) β
        (C.invSymcomp j (by omega) (n + 3 - j) x)) = C.conn (j - 1) (by omega) β u).trans
      (congrArg (C.conn (j - 1) (by omega) β) ?_).symm
    · rw [show n + 3 - i = (j - 1 - i) + (2 + (n + 2 - j)) by omega,
        C.symcomp_add i hi1 (j - 1 - i) (2 + (n + 2 - j)),
        symcomp_conn_braid i j (j - 1 - i) hi1 (by omega) (Or.inl (by omega)) β
          (C.isFixed_invSymcomp_of_lt hi1 (by omega) hij (n + 3 - j) hx3 hxi)
          (C.invSymcomp_isFixed (i := j) (by omega) (n + 3 - j) hx3),
        congrArg (C.conn j _ β) (C.symcomp_invSymcomp_braid hi1 (p := j) (by omega)
          (j - 1 - i) (n + 3 - j) (by omega) hxi hx3),
        C.symcomp_add (i + (j - 1 - i)) (by omega) 2 (n + 2 - j),
        C.symcomp_congr_idx (by omega) (by omega) (by omega : i + (j - 1 - i) = j - 1),
        symcomp_succ, symcomp_succ, symcomp_zero,
        C.sym_congr_idx (by omega) (by omega) (by omega : j - 1 + 0 = j - 1),
        conn_congr_idx (by omega) (by omega) (by omega : j = j - 1 + 1),
        C.conn_shift (i := j - 1) (by omega) β
          (C.isFixed_invSymcomp_of_lt (by omega) (by omega) (by omega) (n + 3 - j) hu3 huj)
          (fix_idx (by omega) (C.invSymcomp_isFixed (i := j) (by omega) (n + 3 - j) hu3)),
        C.symcomp_congr_idx (by omega) (by omega) (by omega : i + (j - 1 - i) + 2 = j + 1),
        C.sym_congr_idx (by omega) (by omega) (by omega : j - 1 + 1 = j),
        show n + 3 - j = (n + 2 - j) + 1 by omega, invSymcomp_succ_left (by omega) (n + 2 - j),
        C.sym_invSym (by omega) (C.invSymcomp_isFixed (i := j + 1) (by omega) (n + 2 - j) hu'),
        symcomp_conn_braid (j + 1) (j - 1) (n + 2 - j) (by omega) (by omega) (Or.inr (by omega))
          β (C.invSymcomp_isFixed (i := j + 1) (by omega) (n + 2 - j) hu')
          (C.isFixed_invSymcomp_of_lt (by omega) (by omega) (by omega) (n + 2 - j) hu' huj),
        C.symcomp_invSymcomp (i := j + 1) (by omega) (n + 2 - j) hu']
    · rw [show n + 2 - i = (j - 1 - i) + (n + 2 - (j - 1)) by omega,
        C.symcomp_add i hi1 (j - 1 - i) _,
        C.symcomp_congr_idx (by omega) (by omega) (by omega : i + (j - 1 - i) = j - 1),
        C.invSymcomp_symcomp (by omega) (n + 2 - (j - 1)) huj]
  face_conn_self' := @fun n j hj1 hjn α a ↦ Subtype.ext <| by
    rcases a with ⟨a, ha⟩
    change C.symcomp j hj1 (n + 2 - j) (C.face j hj1 α
        (C.conn j hj1 α (C.invSymcomp j hj1 (n + 2 - j) a))) = a
    have ha2 := ha (j + (n + 2 - j)) (by omega) (by omega)
    rw [C.face_conn_self hj1 α (C.invSymcomp_isFixed hj1 (n + 2 - j) ha2),
      C.symcomp_invSymcomp hj1 (n + 2 - j) ha2]
  face_conn_succ' := @fun n j hj1 hjn α a ↦ Subtype.ext <| by
    rcases a with ⟨a, ha⟩
    change C.symcomp (j + 1) (by omega) (n + 2 - (j + 1)) (C.face (j + 1) (by omega) α
        (C.conn j hj1 α (C.invSymcomp j hj1 (n + 2 - j) a))) = a
    have ha2 := ha ((j + 1) + (n + 1 - j)) (by omega) (by omega)
    rw [show n + 2 - (j + 1) = n + 1 - j by omega,
      C.face_conn_succ hj1 α (C.invSymcomp_isFixed hj1 (n + 2 - j) (fix_idx (by omega) ha2)),
      show n + 2 - j = (n + 1 - j) + 1 by omega, invSymcomp_succ_left hj1 (n + 1 - j),
      C.sym_invSym hj1 (C.invSymcomp_isFixed (i := j + 1) (by omega) (n + 1 - j) ha2),
      C.symcomp_invSymcomp (by omega) (n + 1 - j) ha2]
  face_conn_opp_self' := @fun n j hj1 hjn α a ↦ Subtype.ext <| by
    rcases a with ⟨a, ha⟩
    change C.symcomp j hj1 (n + 2 - j) (C.face j hj1 (!α) (C.conn j hj1 α
        (C.invSymcomp j hj1 (n + 2 - j) a))) =
      C.invSymcomp j hj1 (n + 1 - j) (C.symcomp j hj1 (n + 1 - j) (C.face j hj1 (!α) a))
    have ha2 := ha (j + (n + 2 - j)) (by omega) (by omega)
    have h1 := C.face_conn_opp_self hj1 (!α) (C.invSymcomp_isFixed hj1 (n + 2 - j) ha2)
    rw [Bool.not_not] at h1
    rw [h1, fcg_face_conn_opp C hj1 hjn α a ha, C.symcomp_invSymcomp hj1 (n + 2 - j)
        (C.isFixed_face_ne (by omega) hj1 (by omega) (!α) ha2),
      C.invSymcomp_symcomp hj1 (n + 1 - j) (C.isFixed_face_self j hj1 (!α) a)]
  face_conn_opp_succ' := @fun n j hj1 hjn α a ↦ Subtype.ext <| by
    rcases a with ⟨a, ha⟩
    change C.symcomp (j + 1) (by omega) (n + 2 - (j + 1)) (C.face (j + 1) (by omega) (!α)
        (C.conn j hj1 α (C.invSymcomp j hj1 (n + 2 - j) a))) =
      C.invSymcomp j hj1 (n + 1 - j) (C.symcomp j hj1 (n + 1 - j) (C.face j hj1 (!α) a))
    have ha2 := ha ((j + 1) + (n + 1 - j)) (by omega) (by omega)
    have h1 := C.face_conn_opp_succ hj1 (!α)
      (C.invSymcomp_isFixed hj1 (n + 2 - j) (fix_idx (by omega) ha2))
    rw [Bool.not_not] at h1
    have hf := C.isFixed_face_ne (by omega) hj1 (by omega) (!α) ha2
    rw [show n + 2 - (j + 1) = n + 1 - j by omega, h1, fcg_face_conn_opp C hj1 hjn α a ha,
      show n + 2 - j = (n + 1 - j) + 1 by omega, invSymcomp_succ_left hj1 (n + 1 - j),
      C.invSym_self_of_fixed hj1 (C.isFixed_invSymcomp_of_lt hj1 (by omega) (by omega) (n + 1 - j)
        hf (C.isFixed_face_self j hj1 (!α) a))
        (C.invSymcomp_isFixed (i := j + 1) (by omega) (n + 1 - j) hf),
      C.symcomp_invSymcomp (by omega) (n + 1 - j) hf,
      C.invSymcomp_symcomp hj1 (n + 1 - j) (C.isFixed_face_self j hj1 (!α) a)]
  face_conn_gt' := @fun n i j hj1 hji hin α β a ↦ Subtype.ext <| by
    have hgt := congrArg Subtype.val ((fcObj C.toSingleSetCubOmegaCat).face_degen_gt' (n := n + 1)
      hj1 (by omega : j < i) hin α a)
    rcases a with ⟨a, ha⟩
    change C.symcomp i (by omega) (n + 3 - i) (C.face i (by omega) α
        (C.conn j hj1 β (C.invSymcomp j hj1 (n + 3 - j) a))) =
      C.conn j hj1 β (C.invSymcomp j hj1 (n + 2 - j)
        (C.symcomp (i - 1) (by omega) (n + 2 - (i - 1)) (C.face (i - 1) (by omega) α a)))
    change C.symcomp i (by omega) (n + 3 - i)
      (C.face i (by omega) α (C.invSymcomp j hj1 (n + 3 - j) a)) = _ at hgt
    have hy := C.invSymcomp_isFixed hj1 (n + 3 - j) (ha (j + (n + 3 - j)) (by omega) (by omega))
    rw [C.face_conn_ne (by omega) hj1 (by omega) (by omega) α β hy,
      symcomp_conn_braid i j (n + 3 - i) (by omega) hj1 (Or.inr (by omega)) β
        (C.isFixed_face_self i (by omega) α _)
        (C.isFixed_face_ne hj1 (j := i) (by omega) (by omega) α hy)]
    exact congrArg (C.conn j hj1 β) hgt
  conn_comp_lt' := @fun n i j hi1 hij hjn α a b h _ ↦ Subtype.ext <| by
    have hc := (fcObj_composable_iff C.toSingleSetCubOmegaCat j (by omega) hjn a b).mp h
    have ha2 := a.2 (i + (n + 2 - i)) (by omega) (by omega)
    have hb2 := b.2 (i + (n + 2 - i)) (by omega) (by omega)
    simp only [fcgConn_val, fcObj_comp_val]
    exact ((congrArg (C.conn i hi1 α) (C.invSymcomp_comp_within hi1 hij.le (by omega) ha2 hb2
        hc)).trans (C.conn_comp_ne hi1 (by omega) (by omega) (by omega) α
        (C.invSymcomp_isFixed hi1 (n + 2 - i) ha2) (C.invSymcomp_isFixed hi1 (n + 2 - i) hb2)
        (C.composable_invSymcomp_within hi1 hij.le (by omega) ha2 hb2 hc))).trans
      ((C.cat (j + 1) (by omega)).comp_congr_cells rfl rfl _ _)
  conn_comp_false' := @fun n i hi1 hin a b h _ _ _ ↦ Subtype.ext <| by
    have hc := (fcObj_composable_iff C.toSingleSetCubOmegaCat i hi1 hin a b).mp h
    have ha2 := a.2 (i + (n + 2 - i)) (by omega) (by omega)
    have hb2 := b.2 (i + (n + 2 - i)) (by omega) (by omega)
    simp only [fcgConn_val, fcObj_comp_val]
    exact ((congrArg (C.conn i hi1 false) (C.invSymcomp_comp_within hi1 (le_refl i) (by omega)
        ha2 hb2 hc)).trans (C.conn_comp_succ_false_interchange hi1
        (C.invSymcomp_isFixed hi1 (n + 2 - i) ha2) (C.invSymcomp_isFixed hi1 (n + 2 - i) hb2)
        (C.composable_invSymcomp_within hi1 (le_refl i) (by omega) ha2 hb2 hc))).trans
      ((C.cat (i + 1) (by omega)).comp_congr_cells ((C.cat i hi1).comp_congr_cells rfl
        (sym_invSymcomp_eq hi1 hin b.2) _ _) rfl _ _)
  conn_comp_true' := @fun n i hi1 hin a b h _ _ _ ↦ Subtype.ext <| by
    have hc := (fcObj_composable_iff C.toSingleSetCubOmegaCat i hi1 hin a b).mp h
    have ha2 := a.2 (i + (n + 2 - i)) (by omega) (by omega)
    have hb2 := b.2 (i + (n + 2 - i)) (by omega) (by omega)
    simp only [fcgConn_val, fcObj_comp_val]
    exact ((congrArg (C.conn i hi1 true) (C.invSymcomp_comp_within hi1 (le_refl i) (by omega)
        ha2 hb2 hc)).trans (C.conn_comp_succ_true_interchange hi1
        (C.invSymcomp_isFixed hi1 (n + 2 - i) ha2) (C.invSymcomp_isFixed hi1 (n + 2 - i) hb2)
        (C.composable_invSymcomp_within hi1 (le_refl i) (by omega) ha2 hb2 hc))).trans
      ((C.cat (i + 1) (by omega)).comp_congr_cells rfl ((C.cat i hi1).comp_congr_cells
        (sym_invSymcomp_eq hi1 hin a.2) rfl _ _) _ _)
  conn_comp_gt' := @fun n i j hj1 hji hin α a b h _ ↦ Subtype.ext <| by
    have hc := (fcObj_composable_iff C.toSingleSetCubOmegaCat j hj1 (by omega) a b).mp h
    have ha2 := a.2 (i + (n + 2 - i)) (by omega) (by omega)
    have hb2 := b.2 (i + (n + 2 - i)) (by omega) (by omega)
    simp only [fcgConn_val, fcObj_comp_val]
    exact ((congrArg (C.conn i (by omega) α) (C.invSymcomp_comp_lt (by omega) hj1 hji ha2 hb2
        hc)).trans (C.conn_comp_ne (by omega) hj1 (by omega) (by omega) α
        (C.invSymcomp_isFixed (by omega) (n + 2 - i) ha2)
        (C.invSymcomp_isFixed (by omega) (n + 2 - i) hb2)
        (C.composable_invSymcomp_lt (by omega) hj1 hji ha2 hb2 hc))).trans
      ((C.cat j hj1).comp_congr_cells rfl rfl _ _)
  conn_zigzag_self' := @fun n i hi1 hin a _ ↦ Subtype.ext <| by
    exact ((C.cat i hi1).comp_congr_cells rfl rfl _ _).trans
      ((C.conn_zigzag_self hi1 (C.invSymcomp_isFixed hi1 (n + 2 - i)
        (a.2 (i + (n + 2 - i)) (by omega) (by omega)))).trans (sym_invSymcomp_eq hi1 hin a.2))
  conn_zigzag_succ' := @fun n i hi1 hin a _ ↦ Subtype.ext <|
    ((C.cat (i + 1) (by omega)).comp_congr_cells rfl rfl _ _).trans
      (C.conn_zigzag_succ hi1 (C.invSymcomp_isFixed hi1 (n + 2 - i)
        (a.2 (i + (n + 2 - i)) (by omega) (by omega))))
  conn_degen_lt' := @fun n i j hi1 hij hjn α a ↦ Subtype.ext <| by
    have ha2 := a.2 (i + (n + 2 - i)) (by omega) (by omega)
    have hdd := congrArg Subtype.val
      ((fcObj C.toSingleSetCubOmegaCat).degen_degen' (n := n + 1) hi1 hij.le hjn a)
    simp only [fcgConn_val, fcObj_degen_val] at hdd ⊢; rw [hdd]
    exact (invSymcomp_conn_braid (j + 1) i (n + 3 - (j + 1)) (by omega) hi1
      (Or.inr (by omega)) α (C.invSymcomp_isFixed hi1 (n + 2 - i) ha2)
      (fix_idx (by omega) (C.isFixed_invSymcomp_of_gt (m := n + 3) (j := n + 2 - i) (by omega)
        hi1 (by omega) ha2 (a.2 (n + 3) (by omega) (by omega))))).symm
  conn_degen_eq' := @fun n i hi1 hin α a ↦ Subtype.ext <| by
    have hdd := congrArg Subtype.val
      ((fcObj C.toSingleSetCubOmegaCat).degen_degen' (n := n) hi1 (le_refl i) hin a)
    have h1 := a.2 (i + (n + 1 - i)) (by omega) (by omega)
    have hf1 := C.invSymcomp_isFixed hi1 (n + 2 - i) (C.isFixed_invSymcomp_of_gt (by omega) hi1
      (by omega) h1 (a.2 (i + (n + 2 - i)) (by omega) (by omega)))
    have hf2 : C.IsFixed (i + 1) (by omega)
        (C.invSymcomp i hi1 (n + 2 - i) (C.invSymcomp i hi1 (n + 1 - i) a.1)) := by
      simp only [fcObj_degen_val] at hdd; rw [hdd]
      exact C.invSymcomp_isFixed (i := i + 1) (by omega) (n + 2 - (i + 1))
        (C.isFixed_invSymcomp_of_gt (by omega) hi1 (by omega) h1
          (a.2 ((i + 1) + (n + 2 - (i + 1))) (by omega) (by omega)))
    exact C.conn_self_of_fixed hi1 α hf1 hf2
  conn_degen_gt' := @fun n i j hj1 hji hin α a ↦ Subtype.ext <| by
    rcases a with ⟨a, ha⟩
    change C.conn i (by omega) α (C.invSymcomp i (by omega) (n + 3 - i)
        (C.invSymcomp j hj1 (n + 2 - j) a)) = C.invSymcomp j hj1 (n + 3 - j)
      (C.conn (i - 1) (by omega) α (C.invSymcomp (i - 1) (by omega) (n + 2 - (i - 1)) a))
    rw [show n + 2 - (i - 1) = n + 3 - i by omega]
    have ha2 : C.IsFixed (i - 1 + (n + 3 - i)) (by omega) a :=
      fix_idx (by omega) (ha (n + 2) (by omega) (by omega))
    set v := C.invSymcomp (i - 1) (by omega) (n + 3 - i) a
    have hvi := C.invSymcomp_isFixed (i := i - 1) (by omega) (n + 3 - i) ha2
    have hv3 := C.isFixed_invSymcomp_of_gt (m := n + 3) (j := n + 3 - i) (by omega) (by omega)
      (by omega) ha2 (ha (n + 3) (by omega) (by omega))
    have hv3' : C.IsFixed (i + (n + 3 - i)) (by omega) v := fix_idx (by omega) hv3
    rw [show C.invSymcomp i (by omega) (n + 3 - i) (C.invSymcomp j hj1 (n + 2 - j) a) =
        C.invSymcomp j hj1 (i - 1 - j) (C.invSymcomp i (by omega) (n + 3 - i) v) by
      rw [show n + 2 - j = (i - 1 - j) + (n + 3 - i) by omega,
        C.invSymcomp_add j hj1 (i - 1 - j) (n + 3 - i),
        C.invSymcomp_congr_idx (by omega) (by omega) (by omega : j + (i - 1 - j) = i - 1)]
      exact (C.invSymcomp_braid hj1 (by omega) (i - 1 - j) (n + 3 - i) (by omega)
        (fix_idx (by omega) hvi) hv3').symm,
      ← invSymcomp_conn_braid j i (i - 1 - j) hj1 (by omega) (Or.inl (by omega)) α
        (C.invSymcomp_isFixed (i := i) (by omega) (n + 3 - i) hv3')
        (C.isFixed_invSymcomp_of_lt (by omega) (by omega) (by omega) (n + 3 - i) hv3'
          (fix_idx (by omega) hvi)),
      show C.conn i (by omega) α (C.invSymcomp i (by omega) (n + 3 - i) v) =
        C.invSym (i - 1) (by omega) (C.invSymcomp i (by omega) (n + 3 - i)
          (C.conn (i - 1) (by omega) α v)) by
      rw [conn_congr_idx (by omega) (by omega) (by omega : i = i - 1 + 1),
        C.invSymcomp_congr_idx (by omega) (by omega) (by omega : i = i - 1 + 1) (n + 3 - i) v,
        show n + 3 - i = n + 2 - i + 1 by omega,
        ← invSymcomp_conn_eq (j := i - 1) (m := n + 2 - i) (by omega) α hvi
          (fix_idx (by omega) hv3),
        show n + 2 - i + 2 = (n + 2 - i + 1) + 1 by omega,
        invSymcomp_succ_left (by omega) (n + 2 - i + 1),
        C.invSymcomp_congr_idx (by omega) (by omega) (by omega : i - 1 + 1 = i) (n + 2 - i + 1)],
      show n + 3 - j = (i - j) + (n + 3 - i) by omega,
      C.invSymcomp_add j hj1 (i - j) (n + 3 - i), show i - j = (i - 1 - j) + 1 by omega,
      invSymcomp_succ,
      C.invSym_congr_idx (by omega) (by omega) (by omega : j + (i - 1 - j) = i - 1),
      C.invSymcomp_congr_idx (by omega) (by omega) (by omega : j + (i - 1 - j + 1) = i)]
  conn_conn_lt' := @fun n i j hi1 hij hjn α β a ↦ Subtype.ext <| by
    rcases a with ⟨a, ha⟩
    change C.conn i hi1 α (C.invSymcomp i hi1 (n + 3 - i) (C.conn j (by omega) β
        (C.invSymcomp j (by omega) (n + 2 - j) a))) = C.conn (j + 1) (by omega) β
      (C.invSymcomp (j + 1) (by omega) (n + 3 - (j + 1))
        (C.conn i hi1 α (C.invSymcomp i hi1 (n + 2 - i) a)))
    have ha3 := ha (n + 3) (by omega) (by omega)
    have ha_j : C.IsFixed (j + (n + 2 - j)) (by omega) a :=
      fix_idx (by omega) (ha (n + 2) (by omega) (by omega))
    set v := C.invSymcomp j (by omega) (n + 2 - j) a
    have hv_j := C.invSymcomp_isFixed (i := j) (by omega) (n + 2 - j) ha_j
    have hv3 : C.IsFixed (j + (n + 1 - j) + 2) (by omega) v := fix_idx (by omega)
      (C.isFixed_invSymcomp_of_gt (m := n + 3) (j := n + 2 - j) (by omega) (by omega) (by omega)
        ha_j ha3)
    have hv3' : C.IsFixed (j + 1 + (n + 2 - j)) (by omega) v := fix_idx (by omega) hv3
    have hdd := congrArg Subtype.val ((fcObj C.toSingleSetCubOmegaCat).degen_degen' (n := n + 1)
      hi1 hij.le (by omega) ⟨a, ha⟩)
    change C.invSymcomp i hi1 (n + 3 - i) v = C.invSymcomp (j + 1) (by omega) (n + 3 - (j + 1))
      (C.invSymcomp i hi1 (n + 2 - i) a) at hdd
    have hua := C.invSymcomp_isFixed hi1 (n + 2 - i) (ha (i + (n + 2 - i)) (by omega) (by omega))
    have hua3 : C.IsFixed (j + 1 + (n + 2 - j)) (by omega) (C.invSymcomp i hi1 (n + 2 - i) a) :=
      fix_idx (by omega) (C.isFixed_invSymcomp_of_gt (m := n + 3) (j := n + 2 - i) (by omega) hi1
        (by omega) (ha (i + (n + 2 - i)) (by omega) (by omega)) ha3)
    rw [show n + 3 - i = (j - i) + (n + 3 - j) by omega, C.invSymcomp_add i hi1 (j - i) _,
      C.invSymcomp_congr_idx (by omega) (by omega) (by omega : i + (j - i) = j),
      show n + 3 - j = (n + 1 - j) + 2 by omega, invSymcomp_conn_eq (by omega) β hv_j hv3,
      show n + 1 - j + 1 = n + 2 - j by omega,
      invSymcomp_conn_braid i (j + 1) (j - i) hi1 (by omega) (Or.inl (by omega)) β
        (C.invSymcomp_isFixed (i := j + 1) (by omega) (n + 2 - j) hv3')
        (C.isFixed_invSymcomp_of_lt (by omega) (by omega) (by omega) (n + 2 - j) hv3'
          (fix_idx (by omega) hv_j)),
      ← invSymcomp_self_succ (by omega) ha_j (fix_idx (by omega) ha3),
      ← C.invSymcomp_congr_idx (by omega) (by omega) (by omega : i + (j - i) = j),
      ← C.invSymcomp_add i hi1 (j - i) (n + 2 - j + 1),
      show j - i + (n + 2 - j + 1) = n + 3 - i by omega, hdd,
      show n + 3 - (j + 1) = n + 2 - j by omega,
      invSymcomp_conn_braid (j + 1) i (n + 2 - j) (by omega) hi1 (Or.inr (by omega)) α hua hua3]
    exact C.conn_braid hi1 (by omega) (Or.inl (by omega)) α β
      (C.isFixed_invSymcomp_of_lt hi1 (by omega) (by omega) (n + 2 - j) hua3 hua)
      (C.invSymcomp_isFixed (i := j + 1) (by omega) (n + 2 - j) hua3)

@[simp]
lemma fcgBaseObj_conn_val {S : Type u} (C : SingleSetCubOmegaConnCatBase S) {n : ℕ} (i : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (α : Bool) (x : (fcgBaseObj C).Cell (n + 1)) :
    ((fcgBaseObj C).conn i hi1 hin α x).1 = C.conn i hi1 α (C.invSymcomp i hi1 (n + 2 - i) x.1) :=
  rfl

/-- Full `ClassCubOmegaConnCat` structure on $\FC{\Scal}$ (`SSS:FCG`, `L:FCG-well-defined`). -/
noncomputable def fcgObj {S : Type u} (C : SingleSetCubOmegaConnCat.{u} S) :
    ClassCubOmegaConnCat.{u} where
  toClassCubOmegaConnCatBase := fcgBaseObj C.toSingleSetCubOmegaConnCatBase
  conn_conn_eq' := @fun n i hi1 hin α a ↦ Subtype.ext <| by
    rcases a with ⟨a, ha⟩
    change C.conn i hi1 α (C.invSymcomp i hi1 (n + 3 - i) (C.conn i hi1 α
        (C.invSymcomp i hi1 (n + 2 - i) a))) = C.conn (i + 1) (by omega) α
      (C.invSymcomp (i + 1) (by omega) (n + 3 - (i + 1))
        (C.conn i hi1 α (C.invSymcomp i hi1 (n + 2 - i) a)))
    have ha3 := ha (n + 3) (by omega) (by omega)
    have ha_i : C.IsFixed (i + (n + 2 - i)) (by omega) a :=
      fix_idx (by omega) (ha (n + 2) (by omega) (by omega))
    set v := C.invSymcomp i hi1 (n + 2 - i) a
    have hv_i := C.invSymcomp_isFixed hi1 (n + 2 - i) ha_i
    have hv3 : C.IsFixed (i + (n + 1 - i) + 2) (by omega) v := fix_idx (by omega)
      (C.isFixed_invSymcomp_of_gt (m := n + 3) (j := n + 2 - i) (by omega) hi1 (by omega)
        ha_i ha3)
    have hv3' : C.IsFixed (i + 2 + (n + 1 - i)) (by omega) v := fix_idx (by omega) hv3
    have hu_i := C.isFixed_invSymcomp_of_lt hi1 (by omega) (by omega) (n + 1 - i) hv3' hv_i
    have hu_i2 := C.invSymcomp_isFixed (i := i + 2) (by omega) (n + 1 - i) hv3'
    rw [show n + 3 - i = (n + 1 - i) + 2 by omega, invSymcomp_conn_eq hi1 α hv_i hv3]
    set w := C.invSymcomp (i + 1) (by omega) (n + 2 - i) v
    have hw_i : C.IsFixed i hi1 w := by
      dsimp only [w]
      rw [show v = C.invSymcomp i hi1 (n + 2 - i) a from rfl,
        ← invSymcomp_self_succ hi1 ha_i (fix_idx (by omega) ha3)]
      exact C.invSymcomp_isFixed hi1 (n + 2 - i + 1) (fix_idx (by omega) hv3)
    rw [congrArg (fun k ↦ C.conn i hi1 α (C.conn (i + 1) (by omega) α
        (C.invSymcomp (i + 1) (by omega) k v))) (by omega : n + 1 - i + 1 = n + 2 - i),
      C.conn_assoc hi1 α hw_i
        (C.invSymcomp_isFixed (i := i + 1) (by omega) (n + 2 - i) (fix_idx (by omega) hv3)),
      show C.sym i hi1 (C.conn (i + 1) (by omega) α w) =
        C.invSymcomp (i + 1) (by omega) (n + 2 - i) (C.conn i hi1 α v) by
        dsimp only [w]
        rw [show n + 2 - i = (n + 1 - i) + 1 by omega,
          invSymcomp_succ_left (by omega) (n + 1 - i),
          ← C.invSym_invSym_conn_eq hi1 α hu_i hu_i2, C.sym_invSym hi1 (C.invSym_fixed
            (i := i + 1) (by omega) (C.isFixed_conn_ne (by omega) hi1 (by omega) (by omega) α
              hu_i hu_i2)),
          ← invSymcomp_conn_braid (i + 2) i (n + 1 - i) (by omega) hi1 (Or.inr (by omega))
            α hv_i hv3',
          ← invSymcomp_succ_left (by omega) (n + 1 - i)]]
    exact congrArg (fun k ↦ C.conn (i + 1) (by omega) α
      (C.invSymcomp (i + 1) (by omega) k (C.conn i hi1 α v))) (by omega)

/-- Morphism $\FCG{f} : \FCG{\Scal} \to \FCG{\Scal'}$ in $\CubCatG{\omega}$ induced by
$f : \Scal \to \Scal'$ in $\SinCatG{\omega}$ (`SSS:FCG`). -/
def fcgMap {S T : Type u} {C : SingleSetCubOmegaConnCat.{u} S}
    {D : SingleSetCubOmegaConnCat.{u} T} (f : C.Morphism D) :
    (fcgObj C).Morphism (fcgObj D) where
  toMorphism := fcMap f.toMorphism
  map_conn' := @fun n i hi1 hin α a ↦ Subtype.ext <| by
    have ha2 := a.2 (i + (n + 2 - i)) (by omega) (by omega)
    exact (f.map_conn i hi1 α (C.invSymcomp_isFixed hi1 (n + 2 - i) ha2)).trans
      (congrArg (D.conn i hi1 α) (map_invSymcomp f.toMorphism i hi1 (n + 2 - i) ha2))

/-- The functor $\FCG{(-)} : \SinCatG{\omega} \to \CubCatG{\omega}$ (`SSS:FCG`,
`L:FCG-well-defined`). -/
noncomputable def FCG : SingleSetCubOmegaConnCat.Obj.{u} ⥤ ClassCubOmegaConnCat.{u} where
  obj A := fcgObj A.str
  map f := fcgMap f
  map_id _ := by apply ClassCubOmegaConnCat.Morphism.ext; rfl
  map_comp _ _ := by apply ClassCubOmegaConnCat.Morphism.ext; rfl

lemma FCG_obj_toClassCubOmegaCat (A : SingleSetCubOmegaConnCat.Obj.{u}) :
    (FCG.obj A).toClassCubOmegaCat = fcObj A.str.toSingleSetCubOmegaCat := rfl

@[simp]
lemma FCG_obj_conn_val (A : SingleSetCubOmegaConnCat.Obj.{u}) {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 1) (α : Bool) (x : (FCG.obj A).Cell (n + 1)) :
    ((FCG.obj A).conn i hi1 hin α x).1 =
      A.str.conn i hi1 α (A.str.invSymcomp i hi1 (n + 2 - i) x.1) := rfl

@[simp]
lemma FCG_map_mapCell {A B : SingleSetCubOmegaConnCat.Obj.{u}} (f : A ⟶ B) (n : ℕ)
    (x : (FCG.obj A).Cell n) :
    (FCG.map f).mapCell n x = ⟨f.toFun x.1, f.toMorphism.map_isFixedAbove x.2⟩ := rfl

/-! ### The Functor $F_{\mathrm{S}}^\Gamma$ (`SSS:FSG`, `L:FSG-well-defined`,
`A:FSG-well-defined`) -/

/-- `C.degenLastDiagram.map` commutes with `C.conn` whenever `i ≤ n + 1`. -/
lemma ClassCubOmegaConnCatBase.degenLastDiagram_map_conn (C : ClassCubOmegaConnCatBase.{u})
    {n m i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n + 1) (f : n + 1 ⟶ m + 1) (g : n + 2 ⟶ m + 2)
    (him : i ≤ m + 1 := le_trans hin (leOfHom f)) (α : Bool) (a : C.Cell (n + 1)) :
    C.degenLastDiagram.map g (C.conn i hi1 hin α a) =
      C.conn i hi1 him α (C.degenLastDiagram.map f a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by have := leOfHom f; omega : n ≤ m)
  rw [Subsingleton.elim f (homOfLE (by omega : n + 1 ≤ n + d + 1)),
    Subsingleton.elim g (homOfLE (by omega : n + 2 ≤ n + d + 2))]
  clear f g
  induction d with
  | zero =>
    rw [Subsingleton.elim (homOfLE (by omega : n + 2 ≤ n + 0 + 2)) (𝟙 (n + 2)),
      Subsingleton.elim (homOfLE (by omega : n + 1 ≤ n + 0 + 1)) (𝟙 (n + 1)),
      C.degenLastDiagram.map_id, C.degenLastDiagram.map_id]; rfl
  | @succ d ih =>
    have hstep {k r : ℕ} (h : k ≤ r) (c : C.Cell k) :
        C.degenLastDiagram.map (homOfLE (by omega : k ≤ r + 1)) c =
          C.embedStep r (C.degenLastDiagram.map (homOfLE h) c) := by
      rw [Subsingleton.elim (homOfLE (by omega : k ≤ r + 1))
          (homOfLE h ≫ homOfLE (Nat.le_succ r)), C.degenLastDiagram.map_comp]
      exact C.degenLastDiagram_map_succ r _
    rw [hstep (by omega : n + 2 ≤ n + d + 2), hstep (by omega : n + 1 ≤ n + d + 1), ih (by omega)]
    exact (C.conn_degen_lt' (n := n + d) (i := i) (j := n + d + 2) hi1 (by omega)
      (le_refl _) α _).symm

private lemma face_degen_lt_succ {C : ClassCubOmegaCat.{u}} {n i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hjn : j + 1 ≤ n + 2) (α : Bool) (a : C.Cell (n + 1)) :
    C.face i hi (by omega) α (C.degen (j + 1) (by omega) hjn a) =
      C.degen j (by omega) (by omega) (C.face i hi (by omega) α a) :=
  C.face_degen_lt' hi (by omega) hjn α a
private lemma face_degen_gt_succ {C : ClassCubOmegaCat.{u}} {n i j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i)
    (hin : i + 1 ≤ n + 2) (α : Bool) (a : C.Cell (n + 1)) :
    C.face (i + 1) (by omega) hin α (C.degen j hj (by omega) a) =
      C.degen j hj (by omega) (C.face i (by omega) (by omega) α a) :=
  C.face_degen_gt' hj (by omega) hin α a
private lemma conn_degen_gt_succ {C : ClassCubOmegaConnCatBase.{u}} {n i j : ℕ} (hi : 1 ≤ i)
    (hij : i ≤ j) (hjn : j + 1 ≤ n + 2) (α : Bool) (a : C.Cell (n + 1)) :
    C.conn (j + 1) (by omega) hjn α (C.degen i hi (by omega) a) =
      C.degen i hi (by omega) (C.conn j (by omega) (by omega) α a) :=
  C.conn_degen_gt' hi (by omega) hjn α a
private lemma face_conn_gt_succ {C : ClassCubOmegaConnCatBase.{u}} {n i j : ℕ} (hj : 1 ≤ j)
    (hji : j < i) (hin : i + 1 ≤ n + 3) (α β : Bool) (a : C.Cell (n + 2)) :
    C.face (i + 1) (by omega) hin α (C.conn j hj (by omega) β a) =
      C.conn j hj (by omega) β (C.face i (by omega) (by omega) α a) :=
  C.face_conn_gt' hj (by omega) hin α β a
private lemma face_conn_lt_succ {C : ClassCubOmegaConnCatBase.{u}} {n i j : ℕ} (hi : 1 ≤ i)
    (hij : i ≤ j) (hjn : j + 1 ≤ n + 2) (α β : Bool) (a : C.Cell (n + 2)) :
    C.face i hi (by omega) α (C.conn (j + 1) (by omega) hjn β a) =
      C.conn j (by omega) (by omega) β (C.face i hi (by omega) α a) :=
  C.face_conn_lt' hi (by omega) hjn α β a
private lemma face_face_succ {C : ClassCubOmegaCat.{u}} {n i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hjn : j + 1 ≤ n + 2) (α β : Bool) (a : C.Cell (n + 2)) :
    C.face i hi (by omega) α (C.face (j + 1) (by omega) hjn β a) =
      C.face j (by omega) (by omega) β (C.face i hi (by omega) α a) :=
  C.face_face' hi (by omega) hjn α β a
private lemma face_comp_lt_succ {C : ClassCubOmegaCat.{u}} {n i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hjn : j + 1 ≤ n + 2) (α : Bool) {a b : C.Cell (n + 2)}
    (h : C.face (j + 1) (by omega) hjn true a = C.face (j + 1) (by omega) hjn false b)
    (h' : C.face j (by omega) (by omega) true (C.face i hi (by omega) α a) =
      C.face j (by omega) (by omega) false (C.face i hi (by omega) α b)) :
    C.face i hi (by omega) α (C.comp (j + 1) (by omega) hjn a b h) =
      C.comp j (by omega) (by omega) (C.face i hi (by omega) α a)
        (C.face i hi (by omega) α b) h' := C.face_comp_lt' hi (by omega) hjn α h h'

/-- Cocone compatibility of $\Gamma_{n+2,i}^\alpha \partial_{n+2,i}^\alpha$ with the last
degeneracy embedding `embedStep (n + 2)` (`SSS:FSG`). -/
lemma conn_face_embedStep (C : ClassCubOmegaConnCatBase.{u}) {n i : ℕ} (hi : 1 ≤ i)
    (hin : i ≤ n + 1) (α : Bool) (a : C.Cell (n + 2)) :
    C.ι (n + 3) (C.conn i hi (by omega) α (C.face i hi (by omega) α
        (C.embedStep (n + 2) a))) =
      C.ι (n + 2) (C.conn i hi hin α (C.face i hi (by omega) α a)) := by
  rw [← C.ι_embedStep (n + 2)]
  refine congrArg (C.ι (n + 3)) ?_
  change C.conn i hi (by omega) α (C.face i hi (by omega) α (C.degen (n + 3) _ (le_refl _) a)) =
    C.degen (n + 3) (by omega) (le_refl _) (C.conn i hi hin α (C.face i hi (by omega) α a))
  rw [face_degen_lt_succ hi (by omega : i ≤ n + 2) (le_refl _) α a,
    C.conn_degen_lt' hi (by omega : i < n + 2) (le_refl _) α _]

/-- Connection map $\gamma_i^\alpha$ on `fsCell C` induced by
`a ↦ ι (n + 2) (conn i α (face i α a))` (`SSS:FSG`). -/
def fsgConn (C : ClassCubOmegaConnCatBase.{u}) (i : ℕ) (hi : 1 ≤ i) (α : Bool) :
    fsCell C.toClassCubOmegaCat → fsCell C.toClassCubOmegaCat :=
  C.descFrom (i + 1)
    (fun m hm a ↦ match m, hm, a with
      | 0, hm, _ | 1, hm, _ => False.elim (by omega)
      | n + 2, hm, a => C.ι (n + 2) (C.conn i hi (by omega) α (C.face i hi (by omega) α a)))
    (fun {m} hm a ↦ by
      match m, hm, a with
      | 0, hm, _ | 1, hm, _ => omega
      | n + 2, hm, a => exact conn_face_embedStep C hi (by omega) α a)

@[simp]
lemma fsgConn_ι (C : ClassCubOmegaConnCatBase.{u}) {n : ℕ} (i : ℕ) (hi : 1 ≤ i)
    (hin : i ≤ n + 1) (α : Bool) (a : C.Cell (n + 2)) :
    fsgConn C i hi α (C.ι (n + 2) a) =
      C.ι (n + 2) (C.conn i hi hin α (C.face i hi (by omega) α a)) :=
  C.descFrom_ι (i + 1) _ _ (by omega : i + 1 ≤ n + 2) a

private lemma exists_rep_add {C : ClassCubOmegaCat.{u}} (x : fsCell C) (d : ℕ) {k₀ : ℕ}
    (hk : d ≤ k₀) : ∃ n, k₀ ≤ n + d ∧ ∃ a : C.Cell (n + d), C.ι (n + d) a = x := by
  obtain ⟨m, hm, a, ha⟩ := C.exists_rep_above x k₀
  obtain ⟨n, rfl⟩ : ∃ n, m = n + d := ⟨m - d, by omega⟩; exact ⟨n, hm, a, ha⟩
private lemma exists_pair_add2 {C : ClassCubOmegaCat.{u}} (x y : fsCell C) {k₀ : ℕ}
    (hk : 2 ≤ k₀) :
    ∃ n, k₀ ≤ n + 2 ∧ ∃ a b : C.Cell (n + 2), C.ι (n + 2) a = x ∧ C.ι (n + 2) b = y := by
  obtain ⟨m, hm, a, b, ha, hb⟩ := C.exists_pair_rep_above x y k₀
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩; exact ⟨n, hm, a, b, ha, hb⟩
private lemma face_eq_false_of_isFixed {C : ClassCubOmegaCat.{u}} {n i : ℕ} (hi : 1 ≤ i)
    (hin : i ≤ n + 1) (α : Bool) {a : C.Cell (n + 1)}
    (hx : (fsObj C).IsFixed i hi (C.ι (n + 1) a)) :
    C.face i hi hin α a = C.face i hi hin false a := by
  cases α
  · rfl
  · conv_lhs => rw [← (fsIsFixed_iff_ι C i hi hin a).mp hx]
    exact C.face_degen_eq hi hin true _
private lemma degen_face_eq_of_isFixed {C : ClassCubOmegaCat.{u}} {n i : ℕ} (hi : 1 ≤ i)
    (hin : i ≤ n + 1) (α : Bool) {a : C.Cell (n + 1)}
    (hx : (fsObj C).IsFixed i hi (C.ι (n + 1) a)) :
    C.degen i hi hin (C.face i hi hin α a) = a := by
  rw [face_eq_false_of_isFixed hi hin α hx]; exact (fsIsFixed_iff_ι C i hi hin a).mp hx
private lemma fsComposable_ι {C : ClassCubOmegaCat.{u}} {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n + 1)
    {a b : C.Cell (n + 1)} (h : C.face i hi hin true a = C.face i hi hin false b) :
    (fsCat C i hi).Composable (C.ι (n + 1) a) (C.ι (n + 1) b) := by
  rw [fsCat_composable_iff, fsFace_ι C i hi hin true a, fsFace_ι C i hi hin false b, h]
private lemma face_eq_of_fsFace_eq {C : ClassCubOmegaCat.{u}} {n i : ℕ} (hi : 1 ≤ i)
    (hin : i ≤ n + 1) {a b : C.Cell (n + 1)}
    (h : (fsCat C i hi).Composable (C.ι (n + 1) a) (C.ι (n + 1) b)) :
    C.face i hi hin true a = C.face i hi hin false b := by
  rw [fsCat_composable_iff, fsFace_ι C i hi hin true a, fsFace_ι C i hi hin false b] at h
  have hres := congrArg (C.face i hi hin false) (C.ι_injective (n + 1) h)
  rwa [C.face_degen_eq, C.face_degen_eq] at hres
private lemma fsComp_eq_ι {C : ClassCubOmegaCat.{u}} {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n + 1)
    {x y : fsCell C} {a b : C.Cell (n + 1)} (hx : x = C.ι (n + 1) a) (hy : y = C.ι (n + 1) b)
    (h : (fsCat C i hi).Composable x y) :
    (fsCat C i hi).comp x y h = C.ι (n + 1) (C.comp i hi hin a b
      (face_eq_of_fsFace_eq hi hin (by rw [← hx, ← hy]; exact h))) := by
  subst hx hy; exact fsComp_ι C i hi hin _ h
private lemma fsObj_cat (C : ClassCubOmegaCat.{u}) (i : ℕ) (hi : 1 ≤ i) :
    (fsObj C).cat i hi = fsCat C i hi := rfl

private lemma fsg_conn_comp_succ_interchange (C : ClassCubOmegaConnCatBase.{u}) {n i : ℕ}
    (hi : 1 ≤ i) (hin : i + 1 ≤ n + 2) {p1 p2 q1 q2 : fsCell C.toClassCubOmegaCat}
    {u1 v1 u2 v2 : C.Cell (n + 2)} (hp1 : p1 = C.ι (n + 2) u1) (hq1 : q1 = C.ι (n + 2) v1)
    (hp2 : p2 = C.ι (n + 2) u2) (hq2 : q2 = C.ι (n + 2) v2)
    (hc1 : C.face i hi (by omega) true u1 = C.face i hi (by omega) false v1)
    (hc2 : C.face i hi (by omega) true u2 = C.face i hi (by omega) false v2)
    (hc3 : C.face (i + 1) (by omega) hin true (C.comp i hi (by omega) u1 v1 hc1) =
      C.face (i + 1) (by omega) hin false (C.comp i hi (by omega) u2 v2 hc2))
    (h1 : (fsCat C.toClassCubOmegaCat (i + 1) (by omega)).Composable p1 p2)
    (h2 : (fsCat C.toClassCubOmegaCat (i + 1) (by omega)).Composable q1 q2)
    (h3 : (fsCat C.toClassCubOmegaCat i hi).Composable
      ((fsCat C.toClassCubOmegaCat (i + 1) (by omega)).comp p1 p2 h1)
      ((fsCat C.toClassCubOmegaCat (i + 1) (by omega)).comp q1 q2 h2)) :
    C.ι (n + 2) (C.comp (i + 1) (by omega) hin
        (C.comp i hi (by omega) u1 v1 hc1) (C.comp i hi (by omega) u2 v2 hc2) hc3) =
      (fsCat C.toClassCubOmegaCat i hi).comp
        ((fsCat C.toClassCubOmegaCat (i + 1) (by omega)).comp p1 p2 h1)
        ((fsCat C.toClassCubOmegaCat (i + 1) (by omega)).comp q1 q2 h2) h3 := by
  subst hp1 hq1 hp2 hq2
  have ha := fsComposable_ι hi (by omega) hc1; have hb := fsComposable_ι hi (by omega) hc2
  have hhc' := fsComposable_ι (by omega) hin hc3
  have hhc : (fsCat _ (i + 1) (by omega)).Composable
      ((fsCat _ i hi).comp _ _ ha) ((fsCat _ i hi).comp _ _ hb) := by
    rwa [fsComp_ι _ i hi (by omega) hc1 ha, fsComp_ι _ i hi (by omega) hc2 hb]
  exact (fsComp_ι _ (i + 1) (by omega) hin hc3 hhc').symm.trans <|
    ((fsCat _ (i + 1) (by omega)).comp_congr_cells (fsComp_ι _ i hi (by omega) hc1 ha).symm
      (fsComp_ι _ i hi (by omega) hc2 hb).symm hhc' hhc).trans
      ((fsObj C.toClassCubOmegaCat).interchange' (i := i + 1) (j := i) (by omega) hi (by omega)
        h1 h2 ha hb h3 hhc).symm

private lemma fsg_conn_braid_lt (C : ClassCubOmegaConnCatBase.{u}) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i + 2 ≤ j) (α β : Bool) (x : fsCell C.toClassCubOmegaCat) :
    fsgConn C i hi α (fsgConn C j (by omega) β x) =
      fsgConn C j (by omega) β (fsgConn C i hi α x) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨n, hn, a, rfl⟩ := exists_rep_add x 3 (by omega : 3 ≤ j' + 2)
  rw [fsgConn_ι C (j' + 1) (by omega) (by omega) β a, fsgConn_ι C i hi (by omega) α _,
    fsgConn_ι C i hi (by omega) α a, fsgConn_ι C (j' + 1) (by omega) (by omega) β _,
    face_conn_lt_succ hi (by omega : i ≤ j') (by omega) α β _,
    C.conn_conn_lt' hi (by omega : i < j') (by omega) α β _,
    face_face_succ hi (by omega : i ≤ j') (by omega) α β a,
    face_conn_gt_succ hi (by omega : i < j') (by omega) β α _]

/-- `SingleSetCubOmegaConnCatBase` structure on `fsObj C.toClassCubOmegaCat` (`SSS:FSG`,
`L:FSG-well-defined`, `A:FSG-well-defined`). -/
noncomputable def fsgBaseObj (C : ClassCubOmegaConnCatBase.{u}) :
    SingleSetCubOmegaConnCatBase (fsCell C.toClassCubOmegaCat) where
  toSingleSetCubOmegaCat := fsObj C.toClassCubOmegaCat
  conn := fsgConn C
  face_conn_self' := @fun j hj α x hx ↦ by
    obtain ⟨n, _, a, rfl⟩ := exists_rep_add x 2 (by omega : 2 ≤ j + 1)
    change (fsCat _ _ _).face _ _ = _
    rw [fsCat_face, fsgConn_ι C j hj (by omega) α a, fsFace_ι _ j hj (by omega),
      C.face_conn_self' hj (by omega) α _]
    exact congrArg (C.ι (n + 2)) (degen_face_eq_of_isFixed hj (by omega) α hx)
  face_conn_succ' := @fun j hj α x hx ↦ by
    obtain ⟨n, _, a, rfl⟩ := exists_rep_add x 2 (by omega : 2 ≤ j + 1)
    change (fsCat _ _ _).face _ _ = _
    rw [fsCat_face, fsObj_sym, fsgConn_ι C j hj (by omega) α a,
      fsFace_ι _ (j + 1) (by omega) (by omega), fsSym_ι _ j hj (by omega) a,
      C.face_conn_succ' hj (by omega) α _, face_eq_false_of_isFixed hj (by omega) α hx]
  face_conn_ne' := @fun i j hi hj hij1 hij2 α β x _ ↦ by
    obtain ⟨n, hn, a, rfl⟩ := exists_rep_add x 3 (by omega : 3 ≤ max i (j + 1) + 1)
    change (fsCat _ _ _).face _ _ = fsgConn _ _ _ _ ((fsCat _ _ _).face _ _)
    rw [fsCat_face, fsCat_face, fsgConn_ι C j hj (by omega) β a, fsFace_ι _ i hi (by omega),
      fsFace_ι _ i hi (by omega) α a, fsgConn_ι C j hj (by omega) β _]
    refine congrArg (C.ι (n + 3)) ?_
    rcases lt_or_gt_of_ne hij1 with hlt | hgt
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [face_conn_lt_succ hi (by omega) (by omega) α β _,
        face_face_succ hi (by omega) (by omega) α β a,
        ← conn_degen_gt_succ hi (by omega) (by omega) β _,
        ← face_degen_gt_succ hi (by omega) (by omega) β _]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [face_conn_gt_succ hj (by omega : j < i') (by omega) α β _,
        ← face_face_succ hj (by omega) (by omega) β α a]
      conv_rhs =>
        rw [face_degen_lt_succ hj (by omega) (by omega) β _,
          C.conn_degen_lt' hj (by omega : j < i') (by omega) β _]
  conn_comp_succ_true' := @fun i hi x y hx _ h h1 h2 h3 ↦ by
    obtain ⟨n, hin, a, b, rfl, rfl⟩ := exists_pair_add2 x y (by omega : 2 ≤ i + 1)
    simp only [fsObj_cat, fsObj_sym] at *
    have h0 := face_eq_of_fsFace_eq (by omega : 1 ≤ i + 1) hin h
    have h0' : C.face i hi (by omega) true (C.face i hi (by omega) true a) =
        C.face i hi (by omega) false (C.face i hi (by omega) true b) := by
      rw [← face_face_succ hi (le_refl i) hin true true a,
        ← face_face_succ hi (le_refl i) hin true false b, h0]
    set u1 := C.conn i hi (by omega) true (C.face i hi (by omega) true a)
    set v1 := C.degen i hi (by omega) (C.face i hi (by omega) true a)
    set u2 := C.degen (i + 1) (by omega) hin (C.face i hi (by omega) true a)
    set v2 := C.conn i hi (by omega) true (C.face i hi (by omega) true b)
    have hc1 : C.face i hi (by omega) true u1 = C.face i hi (by omega) false v1 := by
      rw [C.face_conn_self' hi (by omega) true _, C.face_degen_eq]
    have hc2 : C.face i hi (by omega) true u2 = C.face i hi (by omega) false v2 := by
      have hp := C.face_conn_opp_self' (n := n) hi (by omega) true (C.face i hi (by omega) true b)
      rw [Bool.not_true] at hp; rw [face_degen_lt_succ hi (le_refl i) hin true _, hp, h0']
    have hc3 : C.face (i + 1) (by omega) hin true (C.comp i hi (by omega) u1 v1 hc1) =
        C.face (i + 1) (by omega) hin false (C.comp i hi (by omega) u2 v2 hc2) := by
      have hp := C.face_conn_opp_succ' (n := n) hi (by omega) true (C.face i hi (by omega) true b)
      rw [Bool.not_true] at hp
      rw [C.face_comp_gt' hi (Nat.lt_succ_self i) hin true hc1 (by rw [C.face_conn_succ' hi
            (by omega) true _, face_degen_gt_succ hi (le_refl i) hin true _, C.face_degen_eq]),
          C.face_comp_gt' hi (Nat.lt_succ_self i) hin false hc2 (by
            rw [C.face_degen_eq, hp, C.face_degen_eq, h0'])]
      exact C.comp_congr_cells hi (by omega)
        (by rw [C.face_conn_succ' hi (by omega) true _, C.face_degen_eq])
        (by rw [face_degen_gt_succ hi (le_refl i) hin true _, hp, h0']) _ _
    rw [fsComp_ι _ (i + 1) (by omega) hin h0 h, fsgConn_ι C i hi (by omega) true _,
      face_comp_lt_succ hi (le_refl i) hin true h0 h0',
      C.conn_comp_true' hi (by omega) h0' hc1 hc2 hc3]
    have hu2 : u2 = C.degen (i + 1) (by omega) hin (C.face i hi (by omega) false a) := by
      dsimp only [u2]; rw [face_eq_false_of_isFixed hi (by omega) true hx]
    exact fsg_conn_comp_succ_interchange C hi hin (fsgConn_ι C i hi (by omega) true a)
      (congrArg (C.ι (n + 2)) (degen_face_eq_of_isFixed hi (by omega : i ≤ n + 2) true hx).symm)
      ((fsSym_ι _ i hi hin a).trans (congrArg (C.ι (n + 2)) hu2.symm))
      (fsgConn_ι C i hi (by omega) true b) hc1 hc2 hc3 h1 h2 h3
  conn_comp_succ_false' := @fun i hi x y _ hy h h1 h2 h3 ↦ by
    obtain ⟨n, hin, a, b, rfl, rfl⟩ := exists_pair_add2 x y (by omega : 2 ≤ i + 1)
    simp only [fsObj_cat, fsObj_sym] at *
    have h0 := face_eq_of_fsFace_eq (by omega : 1 ≤ i + 1) hin h
    have h0' : C.face i hi (by omega) true (C.face i hi (by omega) false a) =
        C.face i hi (by omega) false (C.face i hi (by omega) false b) := by
      rw [← face_face_succ hi (le_refl i) hin false true a,
        ← face_face_succ hi (le_refl i) hin false false b, h0]
    set u1 := C.conn i hi (by omega) false (C.face i hi (by omega) false a)
    set v1 := C.degen (i + 1) (by omega) hin (C.face i hi (by omega) false b)
    set u2 := C.degen i hi (by omega) (C.face i hi (by omega) false b)
    set v2 := C.conn i hi (by omega) false (C.face i hi (by omega) false b)
    have hc1 : C.face i hi (by omega) true u1 = C.face i hi (by omega) false v1 := by
      have hp :=
        C.face_conn_opp_self' (n := n) hi (by omega) false (C.face i hi (by omega) false a)
      rw [Bool.not_false] at hp; rw [hp, face_degen_lt_succ hi (le_refl i) hin false _, h0']
    have hc2 : C.face i hi (by omega) true u2 = C.face i hi (by omega) false v2 := by
      rw [C.face_degen_eq, C.face_conn_self' hi (by omega) false _]
    have hc3 : C.face (i + 1) (by omega) hin true (C.comp i hi (by omega) u1 v1 hc1) =
        C.face (i + 1) (by omega) hin false (C.comp i hi (by omega) u2 v2 hc2) := by
      have hp :=
        C.face_conn_opp_succ' (n := n) hi (by omega) false (C.face i hi (by omega) false a)
      rw [Bool.not_false] at hp
      rw [C.face_comp_gt' hi (Nat.lt_succ_self i) hin true hc1 (by
            rw [hp, C.face_degen_eq, C.face_degen_eq, h0']),
          C.face_comp_gt' hi (Nat.lt_succ_self i) hin false hc2 (by rw [face_degen_gt_succ hi
            (le_refl i) hin false _, C.face_degen_eq, C.face_conn_succ' hi (by omega) false _])]
      exact C.comp_congr_cells hi (by omega)
        (by rw [hp, face_degen_gt_succ hi (le_refl i) hin false _, h0'])
        (by rw [C.face_degen_eq, C.face_conn_succ' hi (by omega) false _]) _ _
    rw [fsComp_ι _ (i + 1) (by omega) hin h0 h, fsgConn_ι C i hi (by omega) false _,
      face_comp_lt_succ hi (le_refl i) hin false h0 h0',
      C.conn_comp_false' hi (by omega) h0' hc1 hc2 hc3]
    exact fsg_conn_comp_succ_interchange C hi hin (fsgConn_ι C i hi (by omega) false a)
      (fsSym_ι _ i hi hin b)
      (congrArg (C.ι (n + 2)) (degen_face_eq_of_isFixed hi (by omega : i ≤ n + 2) false hy).symm)
      (fsgConn_ι C i hi (by omega) false b) hc1 hc2 hc3 h1 h2 h3
  conn_comp_ne' := @fun i j hi hj hji1 hji2 α x y _ _ h h' ↦ by
    obtain ⟨n, hn, a, b, rfl, rfl⟩ := exists_pair_add2 x y (by omega : 2 ≤ max (i + 1) j)
    simp only [fsObj_cat] at *
    have h0 := face_eq_of_fsFace_eq hj (by omega : j ≤ n + 2) h
    rw [fsComp_ι _ j hj (by omega) h0 h, fsgConn_ι C i hi (by omega) α _,
      fsComp_eq_ι hj (by omega) (fsgConn_ι C i hi (by omega) α a)
        (fsgConn_ι C i hi (by omega) α b) h']
    refine congrArg (C.ι (n + 2)) ?_
    rcases lt_or_gt_of_ne hji1 with hlt | hgt
    · have hfa : C.face j hj (by omega) true (C.face i hi (by omega) α a) =
          C.face j hj (by omega) false (C.face i hi (by omega) α b) := by
        rw [C.face_face' hj hlt (by omega) true α a, C.face_face' hj hlt (by omega) false α b, h0]
      rw [C.face_comp_gt' hj hlt (by omega) α h0 hfa, C.conn_comp_gt' hj hlt (by omega) α hfa _]
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hfa : C.face j' (by omega) (by omega) true (C.face i hi (by omega) α a) =
          C.face j' (by omega) (by omega) false (C.face i hi (by omega) α b) := by
        rw [← face_face_succ hi (by omega) (by omega),
          ← face_face_succ hi (by omega) (by omega), h0]
      rw [face_comp_lt_succ hi (by omega) (by omega) α h0 hfa,
        C.conn_comp_lt' hi (by omega : i < j') (by omega) α hfa _]
  conn_self_of_fixed' := @fun i hi α x hx1 hx2 ↦ by
    obtain ⟨n, hin, a, rfl⟩ := exists_rep_add x 2 (by omega : 2 ≤ i + 1)
    rw [fsgConn_ι C i hi (by omega) α a]
    have ha2 := (degen_face_eq_of_isFixed (by omega) (by omega) α hx2).symm
    have ha1 := degen_face_eq_of_isFixed hi (by omega : i ≤ n + 2) α hx1
    have hfd := face_degen_lt_succ hi (le_refl i) hin α (C.face (i + 1) (by omega) hin α a)
    conv_lhs => rw [ha2, hfd, C.conn_degen_eq' hi (by omega) α _, ← hfd, ← ha2, ha1]
  conn_zigzag_succ' := @fun i hi x hx h ↦ by
    obtain ⟨n, hin, a, rfl⟩ := exists_rep_add x 2 (by omega : 2 ≤ i + 1)
    simp only [fsObj_cat] at *
    have hL := (fsgConn_ι C i hi (by omega) true a).trans
      (by rw [face_eq_false_of_isFixed hi (by omega : i ≤ n + 2) true hx])
    rw [fsComp_eq_ι (n := n + 1) (by omega) hin hL (fsgConn_ι C i hi (by omega) false a) h,
      C.conn_zigzag_succ' hi (by omega) _ _]
    exact congrArg (C.ι (n + 2)) (degen_face_eq_of_isFixed hi (by omega) false hx)
  conn_zigzag_self' := @fun i hi x hx h ↦ by
    obtain ⟨n, hin, a, rfl⟩ := exists_rep_add x 2 (by omega : 2 ≤ i + 1)
    simp only [fsObj_cat, fsObj_sym] at *
    have hL := (fsgConn_ι C i hi (by omega) true a).trans
      (by rw [face_eq_false_of_isFixed hi (by omega : i ≤ n + 2) true hx])
    rw [fsComp_eq_ι (n := n + 1) hi (by omega) hL (fsgConn_ι C i hi (by omega) false a) h,
      C.conn_zigzag_self' hi (by omega) _ _, fsSym_ι _ i hi (by omega) a]
  conn_braid' := @fun _ _ hi hj hij α β x _ _ ↦ by
    exact hij.elim (fun h ↦ fsg_conn_braid_lt C hi h α β x)
      (fun h ↦ (fsg_conn_braid_lt C hj h β α x).symm)
  conn_shift' := @fun i hi α x hx1 hx2 ↦ by
    obtain ⟨n, hn, a, rfl⟩ := exists_rep_add x 3 (by omega : 3 ≤ i + 2)
    simp only [fsObj_sym]
    rw [fsgConn_ι C (i + 1) (by omega) (by omega) α a, fsSym_ι _ i hi (by omega) _,
      fsSym_ι _ (i + 1) (by omega) (by omega) _, fsSym_ι _ (i + 1) (by omega) (by omega) a,
      fsgConn_ι C i hi (by omega) α _]
    refine congrArg (C.ι (n + 3)) ?_
    rw [face_conn_lt_succ hi (le_refl i) (by omega) false α _,
      face_degen_lt_succ hi (Nat.le_succ i) (by omega) α _, C.face_degen_eq,
      C.conn_degen_lt' hi (Nat.lt_succ_self i) (by omega) α _,
      face_eq_false_of_isFixed (n := n + 2) (by omega) (by omega) α hx2]
    conv_rhs =>
      rw [face_face_succ hi (le_refl i) (by omega) α false a,
        face_eq_false_of_isFixed (n := n + 2) hi (by omega) α hx1,
        ← face_face_succ hi (le_refl i) (by omega) false false a]

@[simp]
lemma fsgBaseObj_conn (C : ClassCubOmegaConnCatBase.{u}) (i : ℕ) (hi : 1 ≤ i) (α : Bool)
    (x : fsCell C.toClassCubOmegaCat) :
    (fsgBaseObj C).conn i hi α x = fsgConn C i hi α x := rfl

private lemma fsgBaseObj_sym (C : ClassCubOmegaConnCatBase.{u}) (i : ℕ) (hi : 1 ≤ i)
    (x : fsCell C.toClassCubOmegaCat) :
    (fsgBaseObj C).sym i hi x = fsSym C.toClassCubOmegaCat i hi x := rfl

/-- Full `SingleSetCubOmegaConnCat` structure on `fsCell C.toClassCubOmegaCat` (`SSS:FSG`,
`L:FSG-well-defined`). -/
noncomputable def fsgObj (C : ClassCubOmegaConnCat.{u}) :
    SingleSetCubOmegaConnCat (fsCell C.toClassCubOmegaCat) where
  toSingleSetCubOmegaConnCatBase := fsgBaseObj C.toClassCubOmegaConnCatBase
  conn_assoc' := @fun i hi α x hx1 _ ↦ by
    obtain ⟨n, hn, a, rfl⟩ := exists_rep_add x 3 (by omega : 3 ≤ i + 2)
    simp only [fsgBaseObj_conn, fsgBaseObj_sym]
    rw [fsgConn_ι C.toClassCubOmegaConnCatBase (i + 1) (by omega) (by omega) α a,
      fsgConn_ι C.toClassCubOmegaConnCatBase i hi (by omega) α _, fsSym_ι _ i hi (by omega) _,
      fsgConn_ι C.toClassCubOmegaConnCatBase (i + 1) (by omega) (by omega) α _,
      face_conn_lt_succ hi (le_refl i) (by omega) α α _, C.conn_conn_eq' hi (by omega) α _,
      C.face_degen_eq, face_conn_lt_succ hi (le_refl i) (by omega) false α _,
      face_face_succ hi (le_refl i) (by omega) α α a,
      face_eq_false_of_isFixed hi (by omega) α hx1,
      ← face_face_succ hi (le_refl i) (by omega) false α a]

/-- Morphism $\FSG{F} : \FSG{\Ccal} \to \FSG{\Dcal}$ in $\SinCatG{\omega}$ induced by
$F : \Ccal \to \Dcal$ in $\CubCatG{\omega}$ (`SSS:FSG`). -/
def fsgMap {C D : ClassCubOmegaConnCat.{u}} (F : C.Morphism D) :
    (fsgObj C).Morphism (fsgObj D) where
  toMorphism := fsMap F.toMorphism
  map_conn' i hi α {x} _ := by
    obtain ⟨n, hin, a, rfl⟩ := exists_rep_add x 2 (by omega : 2 ≤ i + 1)
    change (fsMap F.toMorphism).toFun
        (fsgConn C.toClassCubOmegaConnCatBase i hi α (C.ι (n + 2) a)) =
      fsgConn D.toClassCubOmegaConnCatBase i hi α ((fsMap F.toMorphism).toFun (C.ι (n + 2) a))
    rw [fsgConn_ι C.toClassCubOmegaConnCatBase i hi (by omega) α a, fsMap_ι, fsMap_ι,
      fsgConn_ι D.toClassCubOmegaConnCatBase i hi (by omega) α _, F.map_conn, F.map_face]

/-- The functor $\FSG{(-)} : \CubCatG{\omega} \to \SinCatG{\omega}$ (`SSS:FSG`,
`L:FSG-well-defined`). -/
noncomputable def FSG : ClassCubOmegaConnCat.{u} ⥤ SingleSetCubOmegaConnCat.Obj.{u} where
  obj C := ⟨fsCell C.toClassCubOmegaCat, fsgObj C⟩
  map F := fsgMap F
  map_id C := SingleSetCubOmegaConnCat.Morphism.ext (funext fun x ↦ by
    obtain ⟨n, _, a, rfl⟩ := C.exists_rep_above x 0; exact fsMap_ι (𝟙 C.toClassCubOmegaCat) n a)
  map_comp {C D E} F G := SingleSetCubOmegaConnCat.Morphism.ext (funext fun x ↦ by
    obtain ⟨n, _, a, rfl⟩ := C.exists_rep_above x 0
    change (fsMap (F ≫ G).toMorphism).toFun (C.ι n a) =
      (fsMap G.toMorphism).toFun ((fsMap F.toMorphism).toFun (C.ι n a))
    rw [fsMap_ι, fsMap_ι, fsMap_ι]; rfl)

lemma FSG_obj_toSingleSetCubOmegaCat (C : ClassCubOmegaConnCat.{u}) :
    (FSG.obj C).str.toSingleSetCubOmegaCat = fsObj C.toClassCubOmegaCat := rfl

@[simp]
lemma FSG_obj_conn (C : ClassCubOmegaConnCat.{u}) (i : ℕ) (hi : 1 ≤ i) (α : Bool)
    (x : (FSG.obj C).Carrier) :
    (FSG.obj C).str.conn i hi α x = fsgConn C.toClassCubOmegaConnCatBase i hi α x := rfl

@[simp]
lemma FSG_map_ι {C D : ClassCubOmegaConnCat.{u}} (F : C ⟶ D) (n : ℕ) (a : C.Cell n) :
    (FSG.map F).toFun (C.ι n a) = D.ι n (F.mapCell n a) :=
  fsMap_ι F.toMorphism n a

end Papers.arxiv_2401_10553
