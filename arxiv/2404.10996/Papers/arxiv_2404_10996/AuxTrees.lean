module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Michitaka Furuya, "Forbidden
   subgraphs generating a finite set of graphs with minimum degree three and large girth",
   arXiv:2404.10996, https://arxiv.org/abs/2404.10996v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10996.Basic
public import Papers.arxiv_2404_10996.Trees

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Auxiliary Forbidden Trees and Induced-Subgraph Embedding Constructors

This module defines the auxiliary tree families and concrete trees used in the necessity and
sufficiency arguments of Yoshimi Egawa and Michitaka Furuya, *Forbidden subgraphs generating a
finite set of graphs with minimum degree three and large girth* (`arXiv:2404.10996`), together
with their tree certificates, canonical graph isomorphisms and induced embeddings, and ergonomic
tuple-based induced-subgraph constructors on `SimpleGraph` carriers under standard Lean axioms:

- **Auxiliary family $T_n^*$ (`treeTnStar`)**: obtained from $T_n$ (`treeTn n`) for $n \ge 6$ by
  attaching a length-2 branch $u_{n-2} - w_{n-2} - w'_{n-2}$ at $u_{n-2}$, with specializations
  $T_8^*$ (`treeT8Star0`) and $T_9^*$ (`treeT9Star`).
- **Auxiliary trees $S_8^{(1)}$ (`treeS81`) and $S_8^{(2)}$ (`treeS82`)**: the 14-vertex and
  10-vertex trees used to classify diameter-7 trees in the necessity proof.
- **Parameterized family $T_8^*(p_1, p_2)$ (`treeT8Star`)**: the $(2p_1 + 2p_2 + 6)$-vertex tree
  with 6-vertex core $\{v, a_1, b_1, w, a_{p_1+2}, x_1\}$, $p_1$ length-2 branches at $v$, and
  $p_2$ length-2 branches at $w$, together with $T_8^*(1, 2) \simeq T_8^{(1)}$
  (`treeT8StarIsoTreeT81`) and $T_8^{(2)} \prec T_8^*(2, 1)$ (`isIndContained_treeT82_treeT8Star`).
- **Induced-subgraph tuple constructors**: twin-free induced embedding builders for `treeT9`,
  `treeT81`, `treeT82`, and `treeT8Star` (both on arbitrary simple graphs and specialized to
  `IsC3C4Free` host graphs where $C_3$- and $C_4$-forced non-edges are discharged automatically).

## Main declarations

- **Tree family $T_n^*$**: `treeTnStar`, `treeT8Star0`, `treeT9Star`, `isTree_treeTnStar`,
  `isTree_treeT8Star0`, `isTree_treeT9Star`.
- **Auxiliary trees $S_8^{(1)}$ and $S_8^{(2)}$**: `treeS81`, `isTree_treeS81`, `treeS82`,
  `isTree_treeS82`.
- **Parameterized tree $T_8^*(p_1, p_2)$**: `TreeT8StarVert`, `treeT8Star`, `card_treeT8StarVert`,
  `isTree_treeT8Star`, `treeT8Star12Equiv`, `treeT8StarIsoTreeT81`, `treeT82EmbeddingTreeT8Star`,
  `isIndContained_treeT82_treeT8Star`.
- **Induced-subgraph tuple constructors**: `isIndContained_treeT9_of_verts`,
  `IsC3C4Free.isIndContained_treeT9_of_verts`, `isIndContained_treeT82_of_verts`,
  `IsC3C4Free.isIndContained_treeT82_of_verts`, `isIndContained_treeT81_of_verts`,
  `IsC3C4Free.isIndContained_treeT81_of_verts`, `isIndContained_treeT8Star_of_verts`.

## Source correspondence

- Section 2:
  $T_n^*$, $T_8^*$, $T_9^*$, $S_8^{(1)}$, and $S_8^{(2)}$.
- Section 3: induced-copy constructions for $T_9$, $T_8^{(1)}$, $T_8^{(2)}$.
- Section 4: $T_8^*(p_1, p_2)$,
  $T_8^*(1, 2) \simeq T_8^{(1)}$, $T_8^{(2)} \prec T_8^*(2, 1)$, and induced copies of
  $T_8^*(p_1, p_2)$.
- Section 5: induced-copy
  constructions for $T_8^{(1)}$, $T_8^{(2)}$, and $T_9$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_10996

open SimpleGraph

/-! ### 1. The Auxiliary Tree Family $T_n^*$, $T_8^*$, and $T_9^*$ -/

section TreeTnStar

/-- Auxiliary graph family $T_n^*$ on `(Fin n ⊕ Fin 2) ⊕ Fin 2`, obtained from `treeTn n` when
$n \ge 6$ by adding two vertices $w_{n-2}$ (`Sum.inr 0`) and $w'_{n-2}$ (`Sum.inr 1`) together
with edges $u_{n-2} - w_{n-2}$ (`Sum.inl (Sum.inl i)` with `i.1 + 3 = n` adjacent to `Sum.inr 0`)
and $w_{n-2} - w'_{n-2}$ (`Sum.inr 0` adjacent to `Sum.inr 1`). -/
def treeTnStar (n : ℕ) : SimpleGraph ((Fin n ⊕ Fin 2) ⊕ Fin 2) where
  Adj
    | .inl x, .inl y => (treeTn n).Adj x y
    | .inl (.inl i), .inr b | .inr b, .inl (.inl i) => 6 ≤ n ∧ i.1 + 3 = n ∧ b = 0
    | .inl (.inr _), .inr _ | .inr _, .inl (.inr _) => False
    | .inr a, .inr b => a ≠ b
  symm.symm
    | .inl _, .inl _ => fun h ↦ h.symm
    | .inl (.inl _), .inr _ | .inr _, .inl (.inl _) => id
    | .inl (.inr _), .inr _ | .inr _, .inl (.inr _) => id
    | .inr _, .inr _ => Ne.symm
  loopless.irrefl
    | .inl x => (treeTn n).loopless.irrefl x
    | .inr _ => fun h ↦ h rfl

lemma treeTnStar_def (n : ℕ) :
    (treeTnStar n).Adj = fun u v ↦ match u, v with
      | .inl x, .inl y => (treeTn n).Adj x y
      | .inl (.inl i), .inr b | .inr b, .inl (.inl i) => 6 ≤ n ∧ i.1 + 3 = n ∧ b = 0
      | .inl (.inr _), .inr _ | .inr _, .inl (.inr _) => False
      | .inr a, .inr b => a ≠ b := rfl

@[simp, grind =] lemma treeTnStar_adj_inl_inl {n : ℕ} {x y : Fin n ⊕ Fin 2} :
    (treeTnStar n).Adj (.inl x) (.inl y) ↔ (treeTn n).Adj x y := Iff.rfl

@[simp, grind =] lemma treeTnStar_adj_inl_inl_inr {n : ℕ} {i : Fin n} {b : Fin 2} :
    (treeTnStar n).Adj (.inl (.inl i)) (.inr b) ↔ 6 ≤ n ∧ i.1 + 3 = n ∧ b = 0 := Iff.rfl

@[simp, grind =] lemma treeTnStar_adj_inr_inl_inl {n : ℕ} {b : Fin 2} {i : Fin n} :
    (treeTnStar n).Adj (.inr b) (.inl (.inl i)) ↔ 6 ≤ n ∧ i.1 + 3 = n ∧ b = 0 := Iff.rfl

@[simp, grind =] lemma treeTnStar_adj_inl_inr_inr {n : ℕ} {a b : Fin 2} :
    (treeTnStar n).Adj (.inl (.inr a)) (.inr b) ↔ False := Iff.rfl

@[simp, grind =] lemma treeTnStar_adj_inr_inl_inr {n : ℕ} {b a : Fin 2} :
    (treeTnStar n).Adj (.inr b) (.inl (.inr a)) ↔ False := Iff.rfl

@[simp, grind =] lemma treeTnStar_adj_inr_inr {n : ℕ} {a b : Fin 2} :
    (treeTnStar n).Adj (.inr a) (.inr b) ↔ a ≠ b := Iff.rfl

/-- Adjacency in `treeTnStar n` is decidable. -/
instance instDecidableRelTreeTnStarAdj (n : ℕ) : DecidableRel (treeTnStar n).Adj
  | .inl x, .inl y => inferInstanceAs <| Decidable ((treeTn n).Adj x y)
  | .inl (.inl i), .inr b | .inr b, .inl (.inl i) =>
    inferInstanceAs <| Decidable (6 ≤ n ∧ i.1 + 3 = n ∧ b = 0)
  | .inl (.inr _), .inr _ | .inr _, .inl (.inr _) => isFalse id
  | .inr a, .inr b => inferInstanceAs <| Decidable (a ≠ b)

/-- Concrete 12-vertex tree $T_8^* = \mathrm{treeTnStar}\ 8$ (spine $u_1 \cdots u_8$ with length-2
branches at $u_3$ and $u_6$). -/
abbrev treeT8Star0 : SimpleGraph ((Fin 8 ⊕ Fin 2) ⊕ Fin 2) := treeTnStar 8

/-- Concrete 13-vertex tree $T_9^* = \mathrm{treeTnStar}\ 9$ (spine $u_1 \cdots u_9$ with length-2
branches at $u_3$ and $u_7$). -/
abbrev treeT9Star : SimpleGraph ((Fin 9 ⊕ Fin 2) ⊕ Fin 2) := treeTnStar 9

/-- For every $n \ge 6$, `treeTnStar n` is a tree. -/
theorem isTree_treeTnStar {n : ℕ} (hn : 6 ≤ n) : (treeTnStar n).IsTree := by
  let r₀ : Unit → Fin n ⊕ Fin 2 := fun _ ↦ .inl ⟨n - 3, by omega⟩
  have hG₁ : (addPendants (treeTn n) r₀).IsTree :=
    isTree_addPendants (isTree_treeTn (by omega)) r₀
  have hG₂ : (addPendants (addPendants (treeTn n) r₀) (fun _ : Unit ↦ .inr ())).IsTree :=
    isTree_addPendants hG₁ _
  let e : addPendants (addPendants (treeTn n) r₀) (fun _ : Unit ↦ .inr ()) ≃g treeTnStar n :=
    { toFun
        | .inl (.inl x) => .inl x | .inl (.inr ()) => .inr 0 | .inr () => .inr 1
      invFun
        | .inl x => .inl (.inl x)
        | .inr a => if a = 0 then .inl (.inr ()) else .inr ()
      left_inv
        | .inl (.inl _) | .inl (.inr ()) | .inr () => rfl
      right_inv
        | .inl _ => rfl
        | .inr a => by fin_cases a <;> rfl
      map_rel_iff' := by
        rintro (((i | a) | ⟨⟩) | ⟨⟩) (((j | b) | ⟨⟩) | ⟨⟩)
        · rfl
        · rfl
        · refine ⟨fun ⟨_, h, _⟩ ↦ congrArg Sum.inl (Fin.ext (by dsimp [r₀]; omega)), fun h ↦ ?_⟩
          have hi : i.1 = n - 3 := congrArg Fin.val (Sum.inl.inj h)
          exact ⟨hn, by omega, rfl⟩
        · simp
        · rfl
        · rfl
        · simp [r₀]
        · simp
        · refine ⟨fun ⟨_, h, _⟩ ↦ congrArg Sum.inl (Fin.ext (by dsimp [r₀]; omega)), fun h ↦ ?_⟩
          have hj : j.1 = n - 3 := congrArg Fin.val (Sum.inl.inj h)
          exact ⟨hn, by omega, rfl⟩
        · simp [r₀]
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp }
  exact e.isTree_iff.mp hG₂

/-- The 12-vertex graph `treeT8Star0` ($T_8^*$) is a tree. -/
theorem isTree_treeT8Star0 : treeT8Star0.IsTree := isTree_treeTnStar (by decide)

/-- The 13-vertex graph `treeT9Star` ($T_9^*$) is a tree. -/
theorem isTree_treeT9Star : treeT9Star.IsTree := isTree_treeTnStar (by decide)

end TreeTnStar

/-! ### 2. The 14-Vertex Auxiliary Tree $S_8^{(1)}$ -/

section TreeS81

/-- Concrete 14-vertex tree $S_8^{(1)}$ on `Fin 8 ⊕ Fin 6`: spine $u_1 \cdots u_8$ (`Sum.inl 0`
through `Sum.inl 7`), length-2 branch at $u_3$ (`Sum.inl 2` — `Sum.inr 0` — `Sum.inr 1`), pendant
at $u_4$ (`Sum.inl 3` — `Sum.inr 2`), pendant at $u_5$ (`Sum.inl 4` — `Sum.inr 3`), and length-2
branch at $u_6$ (`Sum.inl 5` — `Sum.inr 4` — `Sum.inr 5`). -/
def treeS81 : SimpleGraph (Fin 8 ⊕ Fin 6) where
  Adj
    | .inl i, .inl j => (pathGraph 8).Adj i j
    | .inl i, .inr a | .inr a, .inl i =>
      (i = 2 ∧ a = 0) ∨ (i = 3 ∧ a = 2) ∨ (i = 4 ∧ a = 3) ∨ (i = 5 ∧ a = 4)
    | .inr a, .inr b =>
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4)
  symm.symm
    | .inl _, .inl _ => fun h ↦ h.symm
    | .inl _, .inr _ | .inr _, .inl _ => id
    | .inr a, .inr b => by dsimp; revert a b; decide
  loopless.irrefl
    | .inl i => (pathGraph 8).loopless.irrefl i
    | .inr a => by dsimp; revert a; decide

lemma treeS81_def :
    treeS81.Adj = fun x y ↦ match x, y with
      | .inl i, .inl j => (pathGraph 8).Adj i j
      | .inl i, .inr a | .inr a, .inl i =>
        (i = 2 ∧ a = 0) ∨ (i = 3 ∧ a = 2) ∨ (i = 4 ∧ a = 3) ∨ (i = 5 ∧ a = 4)
      | .inr a, .inr b =>
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) := rfl

@[simp, grind =] lemma treeS81_adj_inl_inl {i j : Fin 8} :
    treeS81.Adj (.inl i) (.inl j) ↔ (pathGraph 8).Adj i j := Iff.rfl

@[simp, grind =] lemma treeS81_adj_inl_inr {i : Fin 8} {a : Fin 6} :
    treeS81.Adj (.inl i) (.inr a) ↔
      (i = 2 ∧ a = 0) ∨ (i = 3 ∧ a = 2) ∨ (i = 4 ∧ a = 3) ∨ (i = 5 ∧ a = 4) := Iff.rfl

@[simp, grind =] lemma treeS81_adj_inr_inl {a : Fin 6} {i : Fin 8} :
    treeS81.Adj (.inr a) (.inl i) ↔
      (i = 2 ∧ a = 0) ∨ (i = 3 ∧ a = 2) ∨ (i = 4 ∧ a = 3) ∨ (i = 5 ∧ a = 4) := Iff.rfl

@[simp, grind =] lemma treeS81_adj_inr_inr {a b : Fin 6} :
    treeS81.Adj (.inr a) (.inr b) ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) := Iff.rfl

/-- Adjacency in `treeS81` is decidable. -/
instance instDecidableRelTreeS81Adj : DecidableRel treeS81.Adj
  | .inl i, .inl j => inferInstanceAs <| Decidable ((pathGraph 8).Adj i j)
  | .inl i, .inr a | .inr a, .inl i => inferInstanceAs <|
    Decidable ((i = 2 ∧ a = 0) ∨ (i = 3 ∧ a = 2) ∨ (i = 4 ∧ a = 3) ∨ (i = 5 ∧ a = 4))
  | .inr a, .inr b => inferInstanceAs <|
    Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4))

/-- The 14-vertex graph `treeS81` ($S_8^{(1)}$) is a tree. -/
theorem isTree_treeS81 : treeS81.IsTree := by
  let r₁ : Fin 2 → (Fin 8 ⊕ Fin 2) ⊕ Fin 2 := ![.inl (.inl 3), .inl (.inl 4)]
  have hG : (addPendants treeT8Star0 r₁).IsTree := isTree_addPendants isTree_treeT8Star0 r₁
  let eqv : (((Fin 8 ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) ≃ (Fin 8 ⊕ Fin 6) :=
    { toFun
        | .inl (.inl (.inl i)) => .inl i
        | .inl (.inl (.inr a)) => if a = 0 then .inr 0 else .inr 1
        | .inl (.inr b) => if b = 0 then .inr 4 else .inr 5
        | .inr c => if c = 0 then .inr 2 else .inr 3
      invFun
        | .inl i => .inl (.inl (.inl i))
        | .inr 0 => .inl (.inl (.inr 0)) | .inr 1 => .inl (.inl (.inr 1))
        | .inr 2 => .inr 0 | .inr 3 => .inr 1
        | .inr 4 => .inl (.inr 0) | .inr 5 => .inl (.inr 1)
      left_inv
        | .inl (.inl (.inl _)) => rfl
        | .inl (.inl (.inr a)) => by fin_cases a <;> rfl
        | .inl (.inr b) => by fin_cases b <;> rfl
        | .inr c => by fin_cases c <;> rfl
      right_inv
        | .inl _ => rfl
        | .inr a => by fin_cases a <;> rfl }
  have hrel : ∀ {u v}, treeS81.Adj (eqv u) (eqv v) ↔ (addPendants treeT8Star0 r₁).Adj u v := by
    rintro (((i | a) | b) | c) (((j | d) | k) | l) <;>
      simp only [eqv, r₁, Equiv.coe_fn_mk, addPendants_adj_inl_inl, addPendants_adj_inl_inr,
        addPendants_adj_inr_inl, addPendants_adj_inr_inr]
    · rfl
    · fin_cases i <;> fin_cases d <;> decide
    · fin_cases i <;> fin_cases k <;> decide
    · fin_cases i <;> fin_cases l <;> decide
    · fin_cases a <;> fin_cases j <;> decide
    · fin_cases a <;> fin_cases d <;> decide
    · fin_cases a <;> fin_cases k <;> decide
    · fin_cases a <;> fin_cases l <;> decide
    · fin_cases b <;> fin_cases j <;> decide
    · fin_cases b <;> fin_cases d <;> decide
    · fin_cases b <;> fin_cases k <;> decide
    · fin_cases b <;> fin_cases l <;> decide
    · fin_cases c <;> fin_cases j <;> decide
    · fin_cases c <;> fin_cases d <;> decide
    · fin_cases c <;> fin_cases k <;> decide
    · fin_cases c <;> fin_cases l <;> decide
  let iso : addPendants treeT8Star0 r₁ ≃g treeS81 := { toEquiv := eqv, map_rel_iff' := hrel }
  exact iso.isTree_iff.mp hG

end TreeS81

/-! ### 3. The 10-Vertex Auxiliary Tree $S_8^{(2)}$ -/

section TreeS82

/-- Concrete 10-vertex tree $S_8^{(2)}$ on `Fin 8 ⊕ Fin 2`: spine $u_1 \cdots u_8$ (`Sum.inl 0`
through `Sum.inl 7`) together with pendants at $u_4$ (`Sum.inl 3` — `Sum.inr 0`) and $u_5$
(`Sum.inl 4` — `Sum.inr 1`), and no branch at $u_3$. -/
def treeS82 : SimpleGraph (Fin 8 ⊕ Fin 2) where
  Adj
    | .inl i, .inl j => (pathGraph 8).Adj i j
    | .inl i, .inr a | .inr a, .inl i => (i = 3 ∧ a = 0) ∨ (i = 4 ∧ a = 1)
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => fun h ↦ h.symm
    | .inl _, .inr _ | .inr _, .inl _ | .inr _, .inr _ => id
  loopless.irrefl
    | .inl i => (pathGraph 8).loopless.irrefl i
    | .inr _ => id

lemma treeS82_def :
    treeS82.Adj = fun x y ↦ match x, y with
      | .inl i, .inl j => (pathGraph 8).Adj i j
      | .inl i, .inr a | .inr a, .inl i => (i = 3 ∧ a = 0) ∨ (i = 4 ∧ a = 1)
      | .inr _, .inr _ => False := rfl

@[simp, grind =] lemma treeS82_adj_inl_inl {i j : Fin 8} :
    treeS82.Adj (.inl i) (.inl j) ↔ (pathGraph 8).Adj i j := Iff.rfl

@[simp, grind =] lemma treeS82_adj_inl_inr {i : Fin 8} {a : Fin 2} :
    treeS82.Adj (.inl i) (.inr a) ↔ (i = 3 ∧ a = 0) ∨ (i = 4 ∧ a = 1) := Iff.rfl

@[simp, grind =] lemma treeS82_adj_inr_inl {a : Fin 2} {i : Fin 8} :
    treeS82.Adj (.inr a) (.inl i) ↔ (i = 3 ∧ a = 0) ∨ (i = 4 ∧ a = 1) := Iff.rfl

@[simp, grind =] lemma treeS82_adj_inr_inr {a b : Fin 2} :
    treeS82.Adj (.inr a) (.inr b) ↔ False := Iff.rfl

/-- Adjacency in `treeS82` is decidable. -/
instance instDecidableRelTreeS82Adj : DecidableRel treeS82.Adj
  | .inl i, .inl j => inferInstanceAs <| Decidable ((pathGraph 8).Adj i j)
  | .inl i, .inr a | .inr a, .inl i =>
    inferInstanceAs <| Decidable ((i = 3 ∧ a = 0) ∨ (i = 4 ∧ a = 1))
  | .inr _, .inr _ => isFalse id

/-- The 10-vertex graph `treeS82` ($S_8^{(2)}$) is a tree. -/
theorem isTree_treeS82 : treeS82.IsTree := by
  have heq : treeS82 = addPendants (pathGraph 8) ![3, 4] := by
    ext (i | a) (j | b)
    · rfl
    · simp only [treeS82_adj_inl_inr, addPendants_adj_inl_inr]
      fin_cases i <;> fin_cases b <;> decide
    · simp only [treeS82_adj_inr_inl, addPendants_adj_inr_inl]
      fin_cases a <;> fin_cases j <;> decide
    · rfl
  rw [heq]
  exact isTree_addPendants (isTree_pathGraph.mpr (by decide)) _

end TreeS82

/-! ### 4. The Parameterized Tree Family $T_8^*(p_1, p_2)$ -/

section TreeT8Star

/-- Vertex carrier `(Fin 6 ⊕ (Fin p₁ × Fin 2)) ⊕ (Fin p₂ × Fin 2)` of `treeT8Star p₁ p₂`:
six core vertices `0 = v`, `1 = a₁`, `2 = b₁`, `3 = w`, `4 = a_{p₁+2}`, `5 = x₁`, together with
`p₁` length-2 branches at `0 = v` and `p₂` length-2 branches at `3 = w`. -/
abbrev TreeT8StarVert (p₁ p₂ : ℕ) : Type :=
  (Fin 6 ⊕ (Fin p₁ × Fin 2)) ⊕ (Fin p₂ × Fin 2)

/-- Parameterized tree family $T_8^*(p_1, p_2)$ of order $2p_1 + 2p_2 + 6$ on
`((Fin 6 ⊕ (Fin p₁ × Fin 2)) ⊕ (Fin p₂ × Fin 2))`:
- core 4-path `0 — 1 — 2 — 3` (`v — a₁ — b₁ — w`) inside `Fin 6`, pendant `4` (`a_{p₁+2}`) at `0`,
  and pendant `5` (`x₁`) at `1`;
- `p₁` length-2 branches `0 — (i, 0) — (i, 1)` attached to `0 = v`;
- `p₂` length-2 branches `3 — (j, 0) — (j, 1)` attached to `3 = w`. -/
def treeT8Star (p₁ p₂ : ℕ) : SimpleGraph ((Fin 6 ⊕ (Fin p₁ × Fin 2)) ⊕ (Fin p₂ × Fin 2)) where
  Adj
    | .inl (.inl a), .inl (.inl b) =>
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨
      (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1)
    | .inl (.inl a), .inl (.inr p) | .inl (.inr p), .inl (.inl a) => a = 0 ∧ p.2 = 0
    | .inl (.inr p), .inl (.inr p') => p.1 = p'.1 ∧ p.2 ≠ p'.2
    | .inl (.inl a), .inr q | .inr q, .inl (.inl a) => a = 3 ∧ q.2 = 0
    | .inl (.inr _), .inr _ | .inr _, .inl (.inr _) => False
    | .inr q, .inr q' => q.1 = q'.1 ∧ q.2 ≠ q'.2
  symm.symm
    | .inl (.inl a), .inl (.inl b) => by dsimp; revert a b; decide
    | .inl (.inl _), .inl (.inr _) | .inl (.inr _), .inl (.inl _) => id
    | .inl (.inr _), .inl (.inr _) => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩
    | .inl (.inl _), .inr _ | .inr _, .inl (.inl _) => id
    | .inl (.inr _), .inr _ | .inr _, .inl (.inr _) => id
    | .inr _, .inr _ => fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩
  loopless.irrefl
    | .inl (.inl a) => by dsimp; revert a; decide
    | .inl (.inr _) => fun h ↦ h.2 rfl
    | .inr _ => fun h ↦ h.2 rfl

lemma treeT8Star_def (p₁ p₂ : ℕ) :
    (treeT8Star p₁ p₂).Adj = fun x y ↦ match x, y with
      | .inl (.inl a), .inl (.inl b) =>
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
        (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨
        (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1)
      | .inl (.inl a), .inl (.inr p) | .inl (.inr p), .inl (.inl a) => a = 0 ∧ p.2 = 0
      | .inl (.inr p), .inl (.inr p') => p.1 = p'.1 ∧ p.2 ≠ p'.2
      | .inl (.inl a), .inr q | .inr q, .inl (.inl a) => a = 3 ∧ q.2 = 0
      | .inl (.inr _), .inr _ | .inr _, .inl (.inr _) => False
      | .inr q, .inr q' => q.1 = q'.1 ∧ q.2 ≠ q'.2 := rfl

@[simp, grind =] lemma treeT8Star_adj_core_core {p₁ p₂ : ℕ} {a b : Fin 6} :
    (treeT8Star p₁ p₂).Adj (.inl (.inl a)) (.inl (.inl b)) ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨
      (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) := Iff.rfl

@[simp, grind =] lemma treeT8Star_adj_core_left {p₁ p₂ : ℕ} {a : Fin 6} {p : Fin p₁ × Fin 2} :
    (treeT8Star p₁ p₂).Adj (.inl (.inl a)) (.inl (.inr p)) ↔ a = 0 ∧ p.2 = 0 := Iff.rfl

@[simp, grind =] lemma treeT8Star_adj_left_core {p₁ p₂ : ℕ} {p : Fin p₁ × Fin 2} {a : Fin 6} :
    (treeT8Star p₁ p₂).Adj (.inl (.inr p)) (.inl (.inl a)) ↔ a = 0 ∧ p.2 = 0 := Iff.rfl

@[simp, grind =] lemma treeT8Star_adj_left_left {p₁ p₂ : ℕ} {p p' : Fin p₁ × Fin 2} :
    (treeT8Star p₁ p₂).Adj (.inl (.inr p)) (.inl (.inr p')) ↔ p.1 = p'.1 ∧ p.2 ≠ p'.2 := Iff.rfl

@[simp, grind =] lemma treeT8Star_adj_core_right {p₁ p₂ : ℕ} {a : Fin 6} {q : Fin p₂ × Fin 2} :
    (treeT8Star p₁ p₂).Adj (.inl (.inl a)) (.inr q) ↔ a = 3 ∧ q.2 = 0 := Iff.rfl

@[simp, grind =] lemma treeT8Star_adj_right_core {p₁ p₂ : ℕ} {q : Fin p₂ × Fin 2} {a : Fin 6} :
    (treeT8Star p₁ p₂).Adj (.inr q) (.inl (.inl a)) ↔ a = 3 ∧ q.2 = 0 := Iff.rfl

@[simp, grind =] lemma treeT8Star_adj_left_right {p₁ p₂ : ℕ}
    {p : Fin p₁ × Fin 2} {q : Fin p₂ × Fin 2} :
    (treeT8Star p₁ p₂).Adj (.inl (.inr p)) (.inr q) ↔ False := Iff.rfl

@[simp, grind =] lemma treeT8Star_adj_right_left {p₁ p₂ : ℕ}
    {q : Fin p₂ × Fin 2} {p : Fin p₁ × Fin 2} :
    (treeT8Star p₁ p₂).Adj (.inr q) (.inl (.inr p)) ↔ False := Iff.rfl

@[simp, grind =] lemma treeT8Star_adj_right_right {p₁ p₂ : ℕ} {q q' : Fin p₂ × Fin 2} :
    (treeT8Star p₁ p₂).Adj (.inr q) (.inr q') ↔ q.1 = q'.1 ∧ q.2 ≠ q'.2 := Iff.rfl

/-- Adjacency in `treeT8Star p₁ p₂` is decidable. -/
instance instDecidableRelTreeT8StarAdj (p₁ p₂ : ℕ) : DecidableRel (treeT8Star p₁ p₂).Adj
  | .inl (.inl a), .inl (.inl b) => inferInstanceAs <| Decidable (
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨
      (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1))
  | .inl (.inl a), .inl (.inr p) | .inl (.inr p), .inl (.inl a) =>
    inferInstanceAs <| Decidable (a = 0 ∧ p.2 = 0)
  | .inl (.inr p), .inl (.inr p') => inferInstanceAs <| Decidable (p.1 = p'.1 ∧ p.2 ≠ p'.2)
  | .inl (.inl a), .inr q | .inr q, .inl (.inl a) =>
    inferInstanceAs <| Decidable (a = 3 ∧ q.2 = 0)
  | .inl (.inr _), .inr _ | .inr _, .inl (.inr _) => isFalse id
  | .inr q, .inr q' => inferInstanceAs <| Decidable (q.1 = q'.1 ∧ q.2 ≠ q'.2)

/-- The vertex carrier `TreeT8StarVert p₁ p₂` of `treeT8Star p₁ p₂` has cardinality
`2 * p₁ + 2 * p₂ + 6`. -/
theorem card_treeT8StarVert (p₁ p₂ : ℕ) :
    Fintype.card (TreeT8StarVert p₁ p₂) = 2 * p₁ + 2 * p₂ + 6 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega

private def treeT8StarCore : SimpleGraph (Fin 6) where
  Adj a b := (treeT8Star 0 0).Adj (.inl (.inl a)) (.inl (.inl b))
  symm.symm _ _ h := h.symm
  loopless.irrefl a := (treeT8Star 0 0).loopless.irrefl (.inl (.inl a))

private instance instDecidableRelTreeT8StarCoreAdj : DecidableRel treeT8StarCore.Adj :=
  fun a b ↦ inferInstanceAs <| Decidable ((treeT8Star 0 0).Adj (.inl (.inl a)) (.inl (.inl b)))

private lemma isTree_treeT8StarCore : treeT8StarCore.IsTree := by
  have hG : (addPendants (pathGraph 4) ![0, 1]).IsTree :=
    isTree_addPendants (isTree_pathGraph.mpr (by decide)) _
  let eqv : (Fin 4 ⊕ Fin 2) ≃ Fin 6 :=
    { toFun
        | .inl i => ⟨i.1, by omega⟩
        | .inr a => if a = 0 then 4 else 5
      invFun | 0 => .inl 0 | 1 => .inl 1 | 2 => .inl 2 | 3 => .inl 3 | 4 => .inr 0 | 5 => .inr 1
      left_inv
        | .inl i => by fin_cases i <;> rfl
        | .inr a => by fin_cases a <;> rfl
      right_inv := fun y ↦ by fin_cases y <;> rfl }
  have hrel : ∀ {x y}, treeT8StarCore.Adj (eqv x) (eqv y) ↔
      (addPendants (pathGraph 4) ![0, 1]).Adj x y := by
    rintro (i | a) (j | b) <;> simp only [eqv, treeT8StarCore, Equiv.coe_fn_mk,
      addPendants_adj_inl_inl, addPendants_adj_inl_inr, addPendants_adj_inr_inl,
      addPendants_adj_inr_inr]
    · fin_cases i <;> fin_cases j <;> decide
    · fin_cases i <;> fin_cases b <;> decide
    · fin_cases a <;> fin_cases j <;> decide
    · fin_cases a <;> fin_cases b <;> decide
  let iso : addPendants (pathGraph 4) ![0, 1] ≃g treeT8StarCore :=
    { toEquiv := eqv, map_rel_iff' := hrel }
  exact iso.isTree_iff.mp hG

/-- For all `p₁ p₂ : ℕ`, `treeT8Star p₁ p₂` is a tree. -/
theorem isTree_treeT8Star (p₁ p₂ : ℕ) : (treeT8Star p₁ p₂).IsTree := by
  let r₁ : Fin p₁ ⊕ Fin p₂ → Fin 6 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 3)
  have hG₁ : (addPendants treeT8StarCore r₁).IsTree :=
    isTree_addPendants isTree_treeT8StarCore r₁
  have hG₂ : (addPendants (addPendants treeT8StarCore r₁) Sum.inr).IsTree :=
    isTree_addPendants hG₁ Sum.inr
  let e : addPendants (addPendants treeT8StarCore r₁) Sum.inr ≃g treeT8Star p₁ p₂ :=
    { toFun
        | .inl (.inl a) => .inl (.inl a)
        | .inl (.inr (.inl i)) => .inl (.inr (i, 0))
        | .inl (.inr (.inr j)) => .inr (j, 0)
        | .inr (.inl i) => .inl (.inr (i, 1))
        | .inr (.inr j) => .inr (j, 1)
      invFun
        | .inl (.inl a) => .inl (.inl a)
        | .inl (.inr (i, s)) => if s = 0 then .inl (.inr (.inl i)) else .inr (.inl i)
        | .inr (j, t) => if t = 0 then .inl (.inr (.inr j)) else .inr (.inr j)
      left_inv := fun x ↦ by rcases x with (a | (i | j)) | (i | j) <;> rfl
      right_inv
        | .inl (.inl _) => rfl
        | .inl (.inr (_, s)) => by fin_cases s <;> rfl
        | .inr (_, t) => by fin_cases t <;> rfl
      map_rel_iff' := by
        intro u v; dsimp only [Equiv.coe_fn_mk]
        rcases u with (a | (i | j)) | (i | j) <;> rcases v with (b | (i' | j')) | (i' | j') <;>
          simp [treeT8StarCore, r₁, eq_comm] }
  exact e.isTree_iff.mp hG₂

/-- Explicit vertex equivalence between `treeT8Star 1 2` and `treeT81`. -/
def treeT8Star12Equiv : TreeT8StarVert 1 2 ≃ (Fin 8 ⊕ Fin 4) where
  toFun
    | .inl (.inl 0) => .inl 5 | .inl (.inl 1) => .inl 4 | .inl (.inl 2) => .inl 3
    | .inl (.inl 3) => .inl 2 | .inl (.inl 4) => .inr 3 | .inl (.inl 5) => .inr 2
    | .inl (.inr (_, 0)) => .inl 6 | .inl (.inr (_, 1)) => .inl 7
    | .inr (0, 0) => .inl 1 | .inr (0, 1) => .inl 0
    | .inr (1, 0) => .inr 0 | .inr (1, 1) => .inr 1
  invFun
    | .inl 0 => .inr (0, 1) | .inl 1 => .inr (0, 0) | .inl 2 => .inl (.inl 3)
    | .inl 3 => .inl (.inl 2) | .inl 4 => .inl (.inl 1) | .inl 5 => .inl (.inl 0)
    | .inl 6 => .inl (.inr (0, 0)) | .inl 7 => .inl (.inr (0, 1))
    | .inr 0 => .inr (1, 0) | .inr 1 => .inr (1, 1)
    | .inr 2 => .inl (.inl 5) | .inr 3 => .inl (.inl 4)
  left_inv
    | .inl (.inl a) => by fin_cases a <;> rfl
    | .inl (.inr (i, s)) => by fin_cases i; fin_cases s <;> rfl
    | .inr (j, t) => by fin_cases j <;> fin_cases t <;> rfl
  right_inv
    | .inl i => by fin_cases i <;> rfl
    | .inr a => by fin_cases a <;> rfl

/-- Explicit graph isomorphism $T_8^*(1, 2) \simeq T_8^{(1)}$. -/
def treeT8StarIsoTreeT81 : treeT8Star 1 2 ≃g treeT81 where
  toEquiv := treeT8Star12Equiv
  map_rel_iff' := by
    rintro ((a | ⟨i, s⟩) | ⟨j, t⟩) ((b | ⟨i', s'⟩) | ⟨j', t'⟩)
    · fin_cases a <;> fin_cases b <;> decide
    · fin_cases a <;> (fin_cases i'; fin_cases s' <;> decide)
    · fin_cases a <;> fin_cases j' <;> fin_cases t' <;> decide
    · fin_cases i; fin_cases s <;> fin_cases b <;> decide
    · fin_cases i; fin_cases s <;> (fin_cases i'; fin_cases s' <;> decide)
    · fin_cases i; fin_cases s <;> fin_cases j' <;> fin_cases t' <;> decide
    · fin_cases j <;> fin_cases t <;> fin_cases b <;> decide
    · fin_cases j <;> fin_cases t <;> (fin_cases i'; fin_cases s' <;> decide)
    · fin_cases j <;> fin_cases t <;> fin_cases j' <;> fin_cases t' <;> decide

/-- Explicit induced graph embedding of $T_8^{(2)}$ (`treeT82`) into $T_8^*(2, 1)$
(`treeT8Star 2 1`), omitting the pendant `Sum.inl (Sum.inl 4)` at `v`. -/
def treeT82EmbeddingTreeT8Star : treeT82 ↪g treeT8Star 2 1 where
  toFun
    | .inl 0 => .inl (.inr (0, 1)) | .inl 1 => .inl (.inr (0, 0))
    | .inl 2 => .inl (.inl 0) | .inl 3 => .inl (.inl 1)
    | .inl 4 => .inl (.inl 2) | .inl 5 => .inl (.inl 3)
    | .inl 6 => .inr (0, 0) | .inl 7 => .inr (0, 1)
    | .inr 0 => .inl (.inr (1, 0)) | .inr 1 => .inl (.inr (1, 1)) | .inr 2 => .inl (.inl 5)
  inj' := by
    rintro (i | a) (j | b) hxy
    · fin_cases i <;> fin_cases j <;> revert hxy <;> decide
    · fin_cases i <;> fin_cases b <;> revert hxy <;> decide
    · fin_cases a <;> fin_cases j <;> revert hxy <;> decide
    · fin_cases a <;> fin_cases b <;> revert hxy <;> decide
  map_rel_iff' := by
    rintro (i | a) (j | b)
    · fin_cases i <;> fin_cases j <;> decide
    · fin_cases i <;> fin_cases b <;> decide
    · fin_cases a <;> fin_cases j <;> decide
    · fin_cases a <;> fin_cases b <;> decide

/-- Induced subgraph containment $T_8^{(2)} \prec T_8^*(2, 1)$. -/
theorem isIndContained_treeT82_treeT8Star : treeT82 ⊴ treeT8Star 2 1 :=
  ⟨treeT82EmbeddingTreeT8Star⟩

end TreeT8Star

/-! ### 5. Ergonomic Induced-Subgraph Tuple Constructors -/

section TupleConstructors

private def IsTwinFree {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ x y : W, x ≠ y → ¬ H.Adj x y →
    ∃ z : W, (H.Adj x z ∧ ¬ H.Adj y z) ∨ (H.Adj y z ∧ ¬ H.Adj x z)

private lemma isIndContained_of_isTwinFree {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (htf : IsTwinFree H) (f : W → V)
    (hadj : ∀ {x y : W}, H.Adj x y → G.Adj (f x) (f y))
    (hnadj : ∀ {x y : W}, x ≠ y → ¬ H.Adj x y → ¬ G.Adj (f x) (f y)) :
    H ⊴ G := by
  refine ⟨{ toFun := f, inj' := ?_, map_rel_iff' := ?_ }⟩
  · intro x y hxy
    by_contra hne
    by_cases hH : H.Adj x y
    · have hxx : G.Adj (f x) (f y) := hadj hH
      rw [hxy] at hxx
      exact G.loopless.irrefl (f y) hxx
    · rcases htf x y hne hH with ⟨z, ⟨hxz, hnyz⟩ | ⟨hyz, hnxz⟩⟩
      · have hyz_ne : y ≠ z := fun h ↦ hH (h ▸ hxz)
        have hfxz : G.Adj (f x) (f z) := hadj hxz
        rw [hxy] at hfxz
        exact hnadj hyz_ne hnyz hfxz
      · have hxz_ne : x ≠ z := fun h ↦ hH (h ▸ hyz.symm)
        have hfyz : G.Adj (f y) (f z) := hadj hyz
        rw [← hxy] at hfyz
        exact hnadj hxz_ne hnxz hfyz
  · intro x y
    by_cases hxy : x = y
    · subst hxy; exact iff_of_false (G.loopless.irrefl _) (H.loopless.irrefl _)
    · exact ⟨fun hG ↦ by_contra fun hH ↦ hnadj hxy hH hG, hadj⟩

private lemma spine_adj_of_succ {V : Type*} {G : SimpleGraph V} {n : ℕ} {u : Fin (n + 1) → V}
    (hu_adj : ∀ i : Fin n, G.Adj (u i.castSucc) (u i.succ)) {i j : Fin (n + 1)}
    (hij : (pathGraph (n + 1)).Adj i j) : G.Adj (u i) (u j) := by
  rcases pathGraph_adj.mp hij with h | h
  · let k : Fin n := ⟨i.1, by omega⟩
    have hi : i = k.castSucc := rfl
    have hj : j = k.succ := Fin.ext h.symm
    exact hi ▸ hj ▸ hu_adj k
  · let k : Fin n := ⟨j.1, by omega⟩
    have hj : j = k.castSucc := rfl
    have hi : i = k.succ := Fin.ext h.symm
    exact hi ▸ hj ▸ (hu_adj k).symm

private lemma spine_nadj_of_ge_two {V : Type*} {G : SimpleGraph V} {n : ℕ} {u : Fin (n + 1) → V}
    (hu_nadj : ∀ i j : Fin (n + 1), i.1 + 2 ≤ j.1 → ¬ G.Adj (u i) (u j))
    {i j : Fin (n + 1)} (hne : i ≠ j) (hnpath : ¬ (pathGraph (n + 1)).Adj i j) :
    ¬ G.Adj (u i) (u j) := by
  rw [pathGraph_adj] at hnpath
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hu_nadj i j (by omega)
  · exact fun hadj ↦ hu_nadj j i (by omega) hadj.symm

private lemma spine_nadj_of_isC3C4Free {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hG : IsC3C4Free G) {u : Fin (n + 1) → V}
    (hu_adj : ∀ i : Fin n, G.Adj (u i.castSucc) (u i.succ))
    (hu_nadj3 : ∀ i j : Fin (n + 1), i.1 + 3 ≤ j.1 → ¬ G.Adj (u i) (u j))
    (i j : Fin (n + 1)) (hij : i.1 + 2 ≤ j.1) : ¬ G.Adj (u i) (u j) := by
  by_cases h2 : i.1 + 2 = j.1
  · let k₁ : Fin n := ⟨i.1, by omega⟩
    let k₂ : Fin n := ⟨i.1 + 1, by omega⟩
    have hi : i = k₁.castSucc := rfl
    have hmid : k₁.succ = k₂.castSucc := Fin.ext rfl
    have hj : j = k₂.succ := Fin.ext h2.symm
    rw [hi, hj]
    exact hG.not_adj_of_adj_adj (hmid ▸ hu_adj k₁) (hu_adj k₂)
  · exact hu_nadj3 i j (by omega)

private lemma branch_nadj_of_isC3C4Free {V ι : Type*} {G : SimpleGraph V}
    (hG : IsC3C4Free G) {u : ι → V} {a b c : ι} {w : V}
    (hab : G.Adj (u a) (u b)) (hbc : G.Adj (u b) (u c)) (hbw : G.Adj (u b) w)
    (hn : ∀ i : ι, i ≠ a → i ≠ b → i ≠ c → ¬ G.Adj (u i) w)
    (i : ι) (hib : i ≠ b) : ¬ G.Adj (u i) w := by
  by_cases hia : i = a
  · subst hia; exact hG.not_adj_of_adj_adj hab hbw
  · by_cases hic : i = c
    · subst hic; exact hG.not_adj_of_adj_adj hbc.symm hbw
    · exact hn i hia hib hic

private lemma isTwinFree_treeT9 : IsTwinFree treeT9
  | .inl i, .inl j => by fin_cases i <;> fin_cases j <;> decide
  | .inl i, .inr b => by fin_cases i <;> fin_cases b <;> decide
  | .inr a, .inl j => by fin_cases a <;> fin_cases j <;> decide
  | .inr a, .inr b => by fin_cases a <;> fin_cases b <;> decide

/-- Constructs an induced copy `treeT9 ⊴ G` from a 9-vertex spine `u` and length-2 branch
`u 2 — v3 — v3'` given exact spine/branch edges and non-edges. -/
theorem isIndContained_treeT9_of_verts {V : Type*} {G : SimpleGraph V}
    (u : Fin 9 → V) (v3 v3' : V)
    (hu_adj : ∀ i : Fin 8, G.Adj (u i.castSucc) (u i.succ))
    (hv3 : G.Adj (u 2) v3) (hv3' : G.Adj v3 v3')
    (hu_nadj : ∀ i j : Fin 9, i.1 + 2 ≤ j.1 → ¬ G.Adj (u i) (u j))
    (hv3_nadj : ∀ i : Fin 9, i ≠ 2 → ¬ G.Adj (u i) v3)
    (hv3'_nadj : ∀ i : Fin 9, ¬ G.Adj (u i) v3') :
    treeT9 ⊴ G := by
  refine isIndContained_of_isTwinFree isTwinFree_treeT9 (Sum.elim u ![v3, v3']) ?_ ?_
  · rintro (i | a) (j | b) hadj
    · exact spine_adj_of_succ hu_adj hadj
    · rcases hadj with ⟨-, hi, rfl⟩; obtain rfl : i = 2 := Fin.ext hi; exact hv3
    · rcases hadj with ⟨-, hj, rfl⟩; obtain rfl : j = 2 := Fin.ext hj; exact hv3.symm
    · fin_cases a <;> fin_cases b
      · exact False.elim (hadj rfl)
      · exact hv3'
      · exact hv3'.symm
      · exact False.elim (hadj rfl)
  · rintro (i | a) (j | b) hne hnadj
    · exact spine_nadj_of_ge_two hu_nadj (fun h ↦ hne (congrArg Sum.inl h)) hnadj
    · fin_cases b
      · exact hv3_nadj i fun hi ↦ hnadj ⟨by decide, congrArg Fin.val hi, rfl⟩
      · exact hv3'_nadj i
    · fin_cases a
      · exact fun h ↦ hv3_nadj j (fun hj ↦ hnadj ⟨by decide, congrArg Fin.val hj, rfl⟩) h.symm
      · exact fun h ↦ hv3'_nadj j h.symm
    · exact False.elim (hnadj (fun h ↦ hne (congrArg Sum.inr h)))

/-- Constructs an induced copy `treeT9 ⊴ G` inside a $\{C_3, C_4\}$-free graph `G`, discharging
all distance-2 non-edges (`i.1 + 2 = j.1`, `(u 1, v3)`, `(u 3, v3)`, and `(u 2, v3')`)
automatically from triangle-freeness. -/
theorem IsC3C4Free.isIndContained_treeT9_of_verts {V : Type*} {G : SimpleGraph V}
    (hG : IsC3C4Free G) (u : Fin 9 → V) (v3 v3' : V)
    (hu_adj : ∀ i : Fin 8, G.Adj (u i.castSucc) (u i.succ))
    (hv3 : G.Adj (u 2) v3) (hv3' : G.Adj v3 v3')
    (hu_nadj : ∀ i j : Fin 9, i.1 + 3 ≤ j.1 → ¬ G.Adj (u i) (u j))
    (hv3_nadj : ∀ i : Fin 9, i ≠ 1 → i ≠ 2 → i ≠ 3 → ¬ G.Adj (u i) v3)
    (hv3'_nadj : ∀ i : Fin 9, i ≠ 2 → ¬ G.Adj (u i) v3') :
    treeT9 ⊴ G := by
  refine Papers.arxiv_2404_10996.isIndContained_treeT9_of_verts u v3 v3' hu_adj hv3 hv3'
    (spine_nadj_of_isC3C4Free hG hu_adj hu_nadj)
    (branch_nadj_of_isC3C4Free hG (hu_adj 1) (hu_adj 2) hv3 hv3_nadj) (fun i ↦ ?_)
  by_cases hi2 : i = 2
  · subst hi2; exact hG.not_adj_of_adj_adj hv3 hv3'
  · exact hv3'_nadj i hi2

private lemma isTwinFree_treeT82 : IsTwinFree treeT82
  | .inl i, .inl j => by fin_cases i <;> fin_cases j <;> decide
  | .inl i, .inr b => by fin_cases i <;> fin_cases b <;> decide
  | .inr a, .inl j => by fin_cases a <;> fin_cases j <;> decide
  | .inr a, .inr b => by fin_cases a <;> fin_cases b <;> decide

/-- Constructs an induced copy `treeT82 ⊴ G` from an 8-vertex spine `u`, length-2 branch
`u 2 — v3 — v3'`, and pendant `u 3 — w4` given exact edges and non-edges. -/
theorem isIndContained_treeT82_of_verts {V : Type*} {G : SimpleGraph V}
    (u : Fin 8 → V) (v3 v3' w4 : V)
    (hu_adj : ∀ i : Fin 7, G.Adj (u i.castSucc) (u i.succ))
    (hv3 : G.Adj (u 2) v3) (hv3' : G.Adj v3 v3') (hw4 : G.Adj (u 3) w4)
    (hu_nadj : ∀ i j : Fin 8, i.1 + 2 ≤ j.1 → ¬ G.Adj (u i) (u j))
    (hv3_nadj : ∀ i : Fin 8, i ≠ 2 → ¬ G.Adj (u i) v3)
    (hv3'_nadj : ∀ i : Fin 8, ¬ G.Adj (u i) v3')
    (hw4_nadj : ∀ i : Fin 8, i ≠ 3 → ¬ G.Adj (u i) w4)
    (hv3_w4 : ¬ G.Adj v3 w4) (hv3'_w4 : ¬ G.Adj v3' w4) :
    treeT82 ⊴ G := by
  refine isIndContained_of_isTwinFree isTwinFree_treeT82 (Sum.elim u ![v3, v3', w4]) ?_ ?_
  · rintro (i | a) (j | b) hadj
    · exact spine_adj_of_succ hu_adj hadj
    · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv3
      · exact hw4
    · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv3.symm
      · exact hw4.symm
    · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv3'
      · exact hv3'.symm
  · rintro (i | a) (j | b) hne hnadj
    · exact spine_nadj_of_ge_two hu_nadj (fun h ↦ hne (congrArg Sum.inl h)) hnadj
    · fin_cases b
      · exact hv3_nadj i fun hi ↦ hnadj (Or.inl ⟨hi, rfl⟩)
      · exact hv3'_nadj i
      · exact hw4_nadj i fun hi ↦ hnadj (Or.inr ⟨hi, rfl⟩)
    · fin_cases a
      · exact fun h ↦ hv3_nadj j (fun hj ↦ hnadj (Or.inl ⟨hj, rfl⟩)) h.symm
      · exact fun h ↦ hv3'_nadj j h.symm
      · exact fun h ↦ hw4_nadj j (fun hj ↦ hnadj (Or.inr ⟨hj, rfl⟩)) h.symm
    · have hab : a ≠ b := fun h ↦ hne (congrArg Sum.inr h)
      fin_cases a <;> fin_cases b <;>
        first
        | exact False.elim (hab rfl) | exact False.elim (hnadj (by decide))
        | exact hv3_w4 | exact hv3'_w4
        | exact fun h ↦ hv3_w4 h.symm | exact fun h ↦ hv3'_w4 h.symm

/-- Constructs an induced copy `treeT82 ⊴ G` inside a $\{C_3, C_4\}$-free graph `G`, discharging
all distance-2 non-edges and the 4-cycle non-edge `¬ G.Adj v3 w4` automatically. -/
theorem IsC3C4Free.isIndContained_treeT82_of_verts {V : Type*} {G : SimpleGraph V}
    (hG : IsC3C4Free G) (u : Fin 8 → V) (v3 v3' w4 : V)
    (hu_adj : ∀ i : Fin 7, G.Adj (u i.castSucc) (u i.succ))
    (hv3 : G.Adj (u 2) v3) (hv3' : G.Adj v3 v3') (hw4 : G.Adj (u 3) w4)
    (hu_nadj : ∀ i j : Fin 8, i.1 + 3 ≤ j.1 → ¬ G.Adj (u i) (u j))
    (hv3_nadj : ∀ i : Fin 8, i ≠ 1 → i ≠ 2 → i ≠ 3 → ¬ G.Adj (u i) v3)
    (hv3'_nadj : ∀ i : Fin 8, i ≠ 2 → ¬ G.Adj (u i) v3')
    (hw4_nadj : ∀ i : Fin 8, i ≠ 2 → i ≠ 3 → i ≠ 4 → ¬ G.Adj (u i) w4)
    (hv3'_w4 : ¬ G.Adj v3' w4) :
    treeT82 ⊴ G := by
  have hu2_ne_w4 : u 2 ≠ w4 := fun h ↦
    hw4_nadj 1 (by decide) (by decide) (by decide) (h ▸ hu_adj 1)
  have hu3_ne_v3 : u 3 ≠ v3 := fun h ↦
    hv3_nadj 4 (by decide) (by decide) (by decide) (h ▸ (hu_adj 3).symm)
  have hv3_w4 : ¬ G.Adj v3 w4 := fun hadj ↦
    hG.not_adj_of_common_neighbors hu2_ne_w4 hu3_ne_v3 (hu_adj 2) hv3 hw4.symm hadj.symm
  refine Papers.arxiv_2404_10996.isIndContained_treeT82_of_verts u v3 v3' w4
    hu_adj hv3 hv3' hw4 (spine_nadj_of_isC3C4Free hG hu_adj hu_nadj)
    (branch_nadj_of_isC3C4Free hG (hu_adj 1) (hu_adj 2) hv3 hv3_nadj) (fun i ↦ ?_)
    (branch_nadj_of_isC3C4Free hG (hu_adj 2) (hu_adj 3) hw4 hw4_nadj) hv3_w4 hv3'_w4
  by_cases hi2 : i = 2
  · subst hi2; exact hG.not_adj_of_adj_adj hv3 hv3'
  · exact hv3'_nadj i hi2

private lemma isTwinFree_treeT81 : IsTwinFree treeT81
  | .inl i, .inl j => by fin_cases i <;> fin_cases j <;> decide
  | .inl i, .inr b => by fin_cases i <;> fin_cases b <;> decide
  | .inr a, .inl j => by fin_cases a <;> fin_cases j <;> decide
  | .inr a, .inr b => by fin_cases a <;> fin_cases b <;> decide

/-- Constructs an induced copy `treeT81 ⊴ G` from an 8-vertex spine `u`, length-2 branch
`u 2 — v3 — v3'`, and pendants `u 4 — w5` and `u 5 — w6` given exact edges and non-edges. -/
theorem isIndContained_treeT81_of_verts {V : Type*} {G : SimpleGraph V}
    (u : Fin 8 → V) (v3 v3' w5 w6 : V)
    (hu_adj : ∀ i : Fin 7, G.Adj (u i.castSucc) (u i.succ))
    (hv3 : G.Adj (u 2) v3) (hv3' : G.Adj v3 v3')
    (hw5 : G.Adj (u 4) w5) (hw6 : G.Adj (u 5) w6)
    (hu_nadj : ∀ i j : Fin 8, i.1 + 2 ≤ j.1 → ¬ G.Adj (u i) (u j))
    (hv3_nadj : ∀ i : Fin 8, i ≠ 2 → ¬ G.Adj (u i) v3)
    (hv3'_nadj : ∀ i : Fin 8, ¬ G.Adj (u i) v3')
    (hw5_nadj : ∀ i : Fin 8, i ≠ 4 → ¬ G.Adj (u i) w5)
    (hw6_nadj : ∀ i : Fin 8, i ≠ 5 → ¬ G.Adj (u i) w6)
    (hv3_w5 : ¬ G.Adj v3 w5) (hv3_w6 : ¬ G.Adj v3 w6)
    (hv3'_w5 : ¬ G.Adj v3' w5) (hv3'_w6 : ¬ G.Adj v3' w6)
    (hw5_w6 : ¬ G.Adj w5 w6) :
    treeT81 ⊴ G := by
  refine isIndContained_of_isTwinFree isTwinFree_treeT81 (Sum.elim u ![v3, v3', w5, w6]) ?_ ?_
  · rintro (i | a) (j | b) hadj
    · exact spine_adj_of_succ hu_adj hadj
    · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv3
      · exact hw5
      · exact hw6
    · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv3.symm
      · exact hw5.symm
      · exact hw6.symm
    · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv3'
      · exact hv3'.symm
  · rintro (i | a) (j | b) hne hnadj
    · exact spine_nadj_of_ge_two hu_nadj (fun h ↦ hne (congrArg Sum.inl h)) hnadj
    · fin_cases b
      · exact hv3_nadj i fun hi ↦ hnadj (Or.inl ⟨hi, rfl⟩)
      · exact hv3'_nadj i
      · exact hw5_nadj i fun hi ↦ hnadj (Or.inr (Or.inl ⟨hi, rfl⟩))
      · exact hw6_nadj i fun hi ↦ hnadj (Or.inr (Or.inr ⟨hi, rfl⟩))
    · fin_cases a
      · exact fun h ↦ hv3_nadj j (fun hj ↦ hnadj (Or.inl ⟨hj, rfl⟩)) h.symm
      · exact fun h ↦ hv3'_nadj j h.symm
      · exact fun h ↦ hw5_nadj j (fun hj ↦ hnadj (Or.inr (Or.inl ⟨hj, rfl⟩))) h.symm
      · exact fun h ↦ hw6_nadj j (fun hj ↦ hnadj (Or.inr (Or.inr ⟨hj, rfl⟩))) h.symm
    · have hab : a ≠ b := fun h ↦ hne (congrArg Sum.inr h)
      fin_cases a <;> fin_cases b <;>
        first
        | exact False.elim (hab rfl) | exact False.elim (hnadj (by decide))
        | exact hv3_w5 | exact hv3_w6 | exact hv3'_w5 | exact hv3'_w6 | exact hw5_w6
        | exact fun h ↦ hv3_w5 h.symm | exact fun h ↦ hv3_w6 h.symm
        | exact fun h ↦ hv3'_w5 h.symm | exact fun h ↦ hv3'_w6 h.symm | exact fun h ↦ hw5_w6 h.symm

/-- Constructs an induced copy `treeT81 ⊴ G` inside a $\{C_3, C_4\}$-free graph `G`, discharging
all distance-2 non-edges and the 4-cycle non-edge `¬ G.Adj w5 w6` automatically. -/
theorem IsC3C4Free.isIndContained_treeT81_of_verts {V : Type*} {G : SimpleGraph V}
    (hG : IsC3C4Free G) (u : Fin 8 → V) (v3 v3' w5 w6 : V)
    (hu_adj : ∀ i : Fin 7, G.Adj (u i.castSucc) (u i.succ))
    (hv3 : G.Adj (u 2) v3) (hv3' : G.Adj v3 v3')
    (hw5 : G.Adj (u 4) w5) (hw6 : G.Adj (u 5) w6)
    (hu_nadj : ∀ i j : Fin 8, i.1 + 3 ≤ j.1 → ¬ G.Adj (u i) (u j))
    (hv3_nadj : ∀ i : Fin 8, i ≠ 1 → i ≠ 2 → i ≠ 3 → ¬ G.Adj (u i) v3)
    (hv3'_nadj : ∀ i : Fin 8, i ≠ 2 → ¬ G.Adj (u i) v3')
    (hw5_nadj : ∀ i : Fin 8, i ≠ 3 → i ≠ 4 → i ≠ 5 → ¬ G.Adj (u i) w5)
    (hw6_nadj : ∀ i : Fin 8, i ≠ 4 → i ≠ 5 → i ≠ 6 → ¬ G.Adj (u i) w6)
    (hv3_w5 : ¬ G.Adj v3 w5) (hv3_w6 : ¬ G.Adj v3 w6)
    (hv3'_w5 : ¬ G.Adj v3' w5) (hv3'_w6 : ¬ G.Adj v3' w6) :
    treeT81 ⊴ G := by
  have hu4_ne_w6 : u 4 ≠ w6 := fun h ↦
    hw6_nadj 3 (by decide) (by decide) (by decide) (h ▸ hu_adj 3)
  have hu5_ne_w5 : u 5 ≠ w5 := fun h ↦
    hw5_nadj 6 (by decide) (by decide) (by decide) (h ▸ (hu_adj 5).symm)
  have hw5_w6 : ¬ G.Adj w5 w6 := fun hadj ↦
    hG.not_adj_of_common_neighbors hu4_ne_w6 hu5_ne_w5 (hu_adj 4) hw5 hw6.symm hadj.symm
  refine Papers.arxiv_2404_10996.isIndContained_treeT81_of_verts u v3 v3' w5 w6
    hu_adj hv3 hv3' hw5 hw6 (spine_nadj_of_isC3C4Free hG hu_adj hu_nadj)
    (branch_nadj_of_isC3C4Free hG (hu_adj 1) (hu_adj 2) hv3 hv3_nadj) (fun i ↦ ?_)
    (branch_nadj_of_isC3C4Free hG (hu_adj 3) (hu_adj 4) hw5 hw5_nadj)
    (branch_nadj_of_isC3C4Free hG (hu_adj 4) (hu_adj 5) hw6 hw6_nadj)
    hv3_w5 hv3_w6 hv3'_w5 hv3'_w6 hw5_w6
  by_cases hi2 : i = 2
  · subst hi2; exact hG.not_adj_of_adj_adj hv3 hv3'
  · exact hv3'_nadj i hi2

private lemma isTwinFree_treeT8StarCore : IsTwinFree treeT8StarCore := by
  intro a b; fin_cases a <;> fin_cases b <;> decide

private lemma isTwinFree_treeT8Star (p₁ p₂ : ℕ) : IsTwinFree (treeT8Star p₁ p₂) := by
  rintro ((a | ⟨i, s⟩) | ⟨j, t⟩) ((b | ⟨i', s'⟩) | ⟨j', t'⟩) hne hnadj
  · obtain ⟨c, hc⟩ :=
      isTwinFree_treeT8StarCore a b (fun h ↦ hne (congrArg (Sum.inl ∘ Sum.inl) h)) hnadj
    exact ⟨.inl (.inl c), hc⟩
  · fin_cases s'
    · exact ⟨.inl (.inr (i', 1)), Or.inr ⟨⟨rfl, by dsimp; decide⟩, by simp⟩⟩
    · by_cases ha0 : a = 0
      · subst ha0; exact ⟨.inl (.inl 4), Or.inl ⟨by simp, by simp⟩⟩
      · exact ⟨.inl (.inr (i', 0)), Or.inr ⟨⟨rfl, by dsimp; decide⟩, by simp [ha0]⟩⟩
  · fin_cases t'
    · exact ⟨.inr (j', 1), Or.inr ⟨⟨rfl, by dsimp; decide⟩, by simp⟩⟩
    · by_cases ha3 : a = 3
      · subst ha3; exact ⟨.inl (.inl 2), Or.inl ⟨by simp, by simp⟩⟩
      · exact ⟨.inr (j', 0), Or.inr ⟨⟨rfl, by dsimp; decide⟩, by simp [ha3]⟩⟩
  · fin_cases s
    · exact ⟨.inl (.inr (i, 1)), Or.inl ⟨⟨rfl, by dsimp; decide⟩, by simp⟩⟩
    · by_cases hb0 : b = 0
      · subst hb0; exact ⟨.inl (.inl 4), Or.inr ⟨by simp, by simp⟩⟩
      · exact ⟨.inl (.inr (i, 0)), Or.inl ⟨⟨rfl, by dsimp; decide⟩, by simp [hb0]⟩⟩
  · have hii' : i ≠ i' := by
      intro h; subst h; apply hne; congr 2
      fin_cases s <;> fin_cases s' <;>
        first | rfl | exact False.elim (hnadj ⟨rfl, by dsimp; decide⟩)
    exact ⟨.inl (.inr (i, if s = 0 then 1 else 0)), Or.inl
      ⟨⟨rfl, by fin_cases s <;> (dsimp; decide)⟩, fun h ↦ hii' h.1.symm⟩⟩
  · exact ⟨.inl (.inr (i, if s = 0 then 1 else 0)), Or.inl
      ⟨⟨rfl, by fin_cases s <;> (dsimp; decide)⟩, by simp⟩⟩
  · fin_cases t
    · exact ⟨.inr (j, 1), Or.inl ⟨⟨rfl, by dsimp; decide⟩, by simp⟩⟩
    · by_cases hb3 : b = 3
      · subst hb3; exact ⟨.inl (.inl 2), Or.inr ⟨by simp, by simp⟩⟩
      · exact ⟨.inr (j, 0), Or.inl ⟨⟨rfl, by dsimp; decide⟩, by simp [hb3]⟩⟩
  · exact ⟨.inr (j, if t = 0 then 1 else 0), Or.inl
      ⟨⟨rfl, by fin_cases t <;> (dsimp; decide)⟩, by simp⟩⟩
  · have hjj' : j ≠ j' := by
      intro h; subst h; apply hne; congr 1
      fin_cases t <;> fin_cases t' <;>
        first | rfl | exact False.elim (hnadj ⟨rfl, by dsimp; decide⟩)
    exact ⟨.inr (j, if t = 0 then 1 else 0), Or.inl
      ⟨⟨rfl, by fin_cases t <;> (dsimp; decide)⟩, fun h ↦ hjj' h.1.symm⟩⟩

/-- Constructs an induced copy `treeT8Star p₁ p₂ ⊴ G` inside a $\{C_3, C_4\}$-free graph `G`
from core vertices `(v, a1, b1, w, ap, x1)` (`0 = v`, `1 = a1`, `2 = b1`, `3 = w`, `4 = ap`,
`5 = x1`), `p₁` length-2 branches `v — a i — x i`, and `p₂` length-2 branches `w — b j — y j`,
discharging all $C_3$- and $C_4$-forced non-edges and vertex injectivity automatically. -/
theorem isIndContained_treeT8Star_of_verts {V : Type*} {G : SimpleGraph V} {p₁ p₂ : ℕ}
    (hG : IsC3C4Free G)
    (v a1 b1 w ap x1 : V) (a x : Fin p₁ → V) (b y : Fin p₂ → V)
    (hvw : ¬ G.Adj v w)
    (hva1 : G.Adj v a1) (ha1b1 : G.Adj a1 b1) (hb1w : G.Adj b1 w)
    (hvap : G.Adj v ap) (ha1x1 : G.Adj a1 x1)
    (hva : ∀ i, G.Adj v (a i)) (hax : ∀ i, G.Adj (a i) (x i))
    (hwb : ∀ j, G.Adj w (b j)) (hby : ∀ j, G.Adj (b j) (y j))
    (hap_a1 : ap ≠ a1) (ha_a1 : ∀ i, a i ≠ a1) (ha_ap : ∀ i, a i ≠ ap)
    (ha_inj : Function.Injective a)
    (hb_b1 : ∀ j, b j ≠ b1) (hb_inj : Function.Injective b)
    (hx1_v : x1 ≠ v) (hx1_b1 : x1 ≠ b1) (hx_v : ∀ i, x i ≠ v) (hy_w : ∀ j, y j ≠ w)
    (hwap : ¬ G.Adj w ap) (hwa : ∀ i, ¬ G.Adj w (a i)) (hwx : ∀ i, ¬ G.Adj w (x i))
    (hvb : ∀ j, ¬ G.Adj v (b j)) (hvy : ∀ j, ¬ G.Adj v (y j))
    (ha1b : ∀ j, ¬ G.Adj a1 (b j)) (ha1y : ∀ j, ¬ G.Adj a1 (y j))
    (hapb : ∀ j, ¬ G.Adj ap (b j)) (hapy : ∀ j, ¬ G.Adj ap (y j))
    (hab : ∀ i j, ¬ G.Adj (a i) (b j)) (hay : ∀ i j, ¬ G.Adj (a i) (y j))
    (hb1x : ∀ i, ¬ G.Adj b1 (x i))
    (hx1b : ∀ j, ¬ G.Adj x1 (b j)) (hxb : ∀ i j, ¬ G.Adj (x i) (b j))
    (hx1x : ∀ i, ¬ G.Adj x1 (x i)) (hxx : ∀ i i', i ≠ i' → ¬ G.Adj (x i) (x i'))
    (hx1y : ∀ j, ¬ G.Adj x1 (y j)) (hxy : ∀ i j, ¬ G.Adj (x i) (y j))
    (hyy : ∀ j j', j ≠ j' → ¬ G.Adj (y j) (y j')) :
    treeT8Star p₁ p₂ ⊴ G := by
  let core : Fin 6 → V := fun c ↦
    if c = 0 then v else if c = 1 then a1 else if c = 2 then b1
    else if c = 3 then w else if c = 4 then ap else x1
  let leftBr : Fin p₁ × Fin 2 → V := fun p ↦ if p.2 = 0 then a p.1 else x p.1
  let rightBr : Fin p₂ × Fin 2 → V := fun q ↦ if q.2 = 0 then b q.1 else y q.1
  let f : TreeT8StarVert p₁ p₂ → V := Sum.elim (Sum.elim core leftBr) rightBr
  have hv_ne_b1 : v ≠ b1 := fun h ↦ hvw (h ▸ hb1w)
  have ha1_ne_w : a1 ≠ w := fun h ↦ hvw (h ▸ hva1)
  have hb1_ap : ¬ G.Adj b1 ap :=
    hG.not_adj_of_common_neighbors hv_ne_b1 hap_a1.symm hva1 hvap ha1b1.symm
  have hb1_a : ∀ i, ¬ G.Adj b1 (a i) := fun i ↦
    hG.not_adj_of_common_neighbors hv_ne_b1 (ha_a1 i).symm hva1 (hva i) ha1b1.symm
  have hw_x1 : ¬ G.Adj w x1 :=
    hG.not_adj_of_common_neighbors ha1_ne_w hx1_b1.symm ha1b1 ha1x1 hb1w.symm
  have hx1_ap : ¬ G.Adj x1 ap :=
    hG.not_adj_of_common_neighbors hx1_v.symm hap_a1.symm hva1 hvap ha1x1.symm
  have hx1_a : ∀ i, ¬ G.Adj x1 (a i) := fun i ↦
    hG.not_adj_of_common_neighbors hx1_v.symm (ha_a1 i).symm hva1 (hva i) ha1x1.symm
  have hx_a1 : ∀ i, ¬ G.Adj (x i) a1 := fun i ↦
    hG.not_adj_of_common_neighbors (hx_v i).symm (ha_a1 i) (hva i) hva1 (hax i).symm
  have hx_ap : ∀ i, ¬ G.Adj (x i) ap := fun i ↦
    hG.not_adj_of_common_neighbors (hx_v i).symm (ha_ap i) (hva i) hvap (hax i).symm
  have hx_a : ∀ i i', i ≠ i' → ¬ G.Adj (x i) (a i') := fun i i' hii' ↦
    hG.not_adj_of_common_neighbors (hx_v i).symm (ha_inj.ne hii') (hva i) (hva i') (hax i).symm
  have hy_b1 : ∀ j, ¬ G.Adj (y j) b1 := fun j ↦
    hG.not_adj_of_common_neighbors (hy_w j).symm (hb_b1 j) (hwb j) hb1w.symm (hby j).symm
  have hy_b : ∀ j j', j ≠ j' → ¬ G.Adj (y j) (b j') := fun j j' hjj' ↦
    hG.not_adj_of_common_neighbors (hy_w j).symm (hb_inj.ne hjj') (hwb j) (hwb j') (hby j).symm
  have hcore_nadj_lt : ∀ c d : Fin 6, c.1 < d.1 → ¬ treeT8StarCore.Adj c d →
      ¬ G.Adj (core c) (core d) := by
    intro c d hlt hncd
    fin_cases c <;> fin_cases d <;> dsimp [core] <;>
      first
      | exact False.elim (by revert hlt; decide)
      | exact False.elim (hncd (by decide))
      | exact hG.not_adj_of_adj_adj hva1 ha1b1
      | exact hvw
      | exact hG.not_adj_of_adj_adj hva1 ha1x1
      | exact hG.not_adj_of_adj_adj ha1b1 hb1w
      | exact hG.not_adj_of_adj_adj hva1.symm hvap
      | exact hb1_ap
      | exact hG.not_adj_of_adj_adj ha1b1.symm ha1x1
      | exact hwap
      | exact hw_x1
      | exact fun h ↦ hx1_ap h.symm
  have hcore_left_nadj : ∀ (c : Fin 6) (p : Fin p₁ × Fin 2),
      ¬ (treeT8Star p₁ p₂).Adj (.inl (.inl c)) (.inl (.inr p)) →
      ¬ G.Adj (core c) (leftBr p) := by
    rintro c ⟨i, s⟩ hncp
    fin_cases s <;> fin_cases c <;> dsimp [core, leftBr]
    · exact False.elim (hncp ⟨rfl, rfl⟩)
    · exact hG.not_adj_of_adj_adj hva1.symm (hva i)
    · exact hb1_a i
    · exact hwa i
    · exact hG.not_adj_of_adj_adj hvap.symm (hva i)
    · exact hx1_a i
    · exact hG.not_adj_of_adj_adj (hva i) (hax i)
    · exact fun h ↦ hx_a1 i h.symm
    · exact hb1x i
    · exact hwx i
    · exact fun h ↦ hx_ap i h.symm
    · exact hx1x i
  have hcore_right_nadj : ∀ (c : Fin 6) (q : Fin p₂ × Fin 2),
      ¬ (treeT8Star p₁ p₂).Adj (.inl (.inl c)) (.inr q) →
      ¬ G.Adj (core c) (rightBr q) := by
    rintro c ⟨j, t⟩ hncq
    fin_cases t <;> fin_cases c <;> dsimp [core, rightBr]
    · exact hvb j
    · exact ha1b j
    · exact hG.not_adj_of_adj_adj hb1w (hwb j)
    · exact False.elim (hncq ⟨rfl, rfl⟩)
    · exact hapb j
    · exact hx1b j
    · exact hvy j
    · exact ha1y j
    · exact fun h ↦ hy_b1 j h.symm
    · exact hG.not_adj_of_adj_adj (hwb j) (hby j)
    · exact hapy j
    · exact hx1y j
  refine isIndContained_of_isTwinFree (isTwinFree_treeT8Star p₁ p₂) f ?_ ?_
  · rintro ((c | ⟨i, s⟩) | ⟨j, t⟩) ((d | ⟨i', s'⟩) | ⟨j', t'⟩) hadj
    · change treeT8StarCore.Adj c d at hadj
      fin_cases c <;> fin_cases d <;> dsimp [f, core] <;>
        first
        | exact False.elim (by revert hadj; decide)
        | exact hva1 | exact hva1.symm | exact ha1b1 | exact ha1b1.symm
        | exact hb1w | exact hb1w.symm | exact hvap | exact hvap.symm
        | exact ha1x1 | exact ha1x1.symm
    · rcases hadj with ⟨rfl, hs⟩; dsimp at hs; subst hs; exact hva i'
    · rcases hadj with ⟨rfl, ht⟩; dsimp at ht; subst ht; exact hwb j'
    · rcases hadj with ⟨rfl, hs⟩; dsimp at hs; subst hs; exact (hva i).symm
    · rcases hadj with ⟨rfl, hss'⟩
      fin_cases s <;> fin_cases s' <;> dsimp [f, leftBr]
      · exact False.elim (hss' rfl)
      · exact hax i
      · exact (hax i).symm
      · exact False.elim (hss' rfl)
    · exact False.elim hadj
    · rcases hadj with ⟨rfl, ht⟩; dsimp at ht; subst ht; exact (hwb j).symm
    · exact False.elim hadj
    · rcases hadj with ⟨rfl, htt'⟩
      fin_cases t <;> fin_cases t' <;> dsimp [f, rightBr]
      · exact False.elim (htt' rfl)
      · exact hby j
      · exact (hby j).symm
      · exact False.elim (htt' rfl)
  · rintro ((c | ⟨i, s⟩) | ⟨j, t⟩) ((d | ⟨i', s'⟩) | ⟨j', t'⟩) hne hnadj
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne fun h ↦ hne (congrArg (Sum.inl ∘ Sum.inl) h)) with
        hlt | hgt
      · exact hcore_nadj_lt c d hlt hnadj
      · exact fun h ↦ hcore_nadj_lt d c hgt (fun hdc ↦ hnadj hdc.symm) h.symm
    · exact hcore_left_nadj c (i', s') hnadj
    · exact hcore_right_nadj c (j', t') hnadj
    · exact fun h ↦ hcore_left_nadj d (i, s) hnadj h.symm
    · have hii' : i ≠ i' := by
        intro h; subst h; apply hne; congr 2
        fin_cases s <;> fin_cases s' <;>
          first | rfl | exact False.elim (hnadj ⟨rfl, by dsimp; decide⟩)
      fin_cases s <;> fin_cases s' <;> dsimp [f, leftBr]
      · exact hG.not_adj_of_adj_adj (hva i).symm (hva i')
      · exact fun h ↦ hx_a i' i hii'.symm h.symm
      · exact hx_a i i' hii'
      · exact hxx i i' hii'
    · fin_cases s <;> fin_cases t' <;> dsimp [f, leftBr, rightBr]
      · exact hab i j'
      · exact hay i j'
      · exact hxb i j'
      · exact hxy i j'
    · exact fun h ↦ hcore_right_nadj d (j, t) hnadj h.symm
    · fin_cases t <;> fin_cases s' <;> dsimp [f, leftBr, rightBr]
      · exact fun h ↦ hab i' j h.symm
      · exact fun h ↦ hxb i' j h.symm
      · exact fun h ↦ hay i' j h.symm
      · exact fun h ↦ hxy i' j h.symm
    · have hjj' : j ≠ j' := by
        intro h; subst h; apply hne; congr 1
        fin_cases t <;> fin_cases t' <;>
          first | rfl | exact False.elim (hnadj ⟨rfl, by dsimp; decide⟩)
      fin_cases t <;> fin_cases t' <;> dsimp [f, rightBr]
      · exact hG.not_adj_of_adj_adj (hwb j).symm (hwb j')
      · exact fun h ↦ hy_b j' j hjj'.symm h.symm
      · exact hy_b j j' hjj'
      · exact hyy j j' hjj'

end TupleConstructors

end Papers.arxiv_2404_10996
