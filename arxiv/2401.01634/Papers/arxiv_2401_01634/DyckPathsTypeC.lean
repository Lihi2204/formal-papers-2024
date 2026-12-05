module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, León van Eß, "A minimal
   Gr\"obner basis for simple $\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules", arXiv:2401.01634
   (v1), https://arxiv.org/abs/2401.01634. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01634.DyckPaths

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod

/-!
# Dyck Paths, Good Root Orderings, and FFLV Polytopes in Type $C_n$

Formalizes endpoint indices $0 < \dots < n-1 < \overline{n-2} < \dots < \overline{0}$, positive
root posets (Dyck-path and root dominance partial orders), good linear refinements of the root
order, Dyck paths, FFLV polytope lattice points, minimal FFLV inequality violations, canonical
minimal enclosing intervals, simple-root power minimal violations, fundamental-weight antichain
characterizations, and Minkowski sum decompositions for type $C_n$ ($\mathfrak{sp}_{2n}$).

## Main declarations

* `Papers.arxiv_2401_01634.TypeCEndpoint` / `TypeCPosRoot`: linearly ordered endpoint set of
  size $2n - 1$ and the $n^2$ positive roots of type $C_n$.
* `Papers.arxiv_2401_01634.GoodOrderTypeC` / `canonicalGoodOrderTypeC`: linear refinements of the
  root dominance order `typeCRootLE`.
* `Papers.arxiv_2401_01634.TypeCDyckPath`: Dyck paths in type $C_n$ ending at $\alpha_j$ or
  $\alpha_{j,\overline{j}}$.
* `Papers.arxiv_2401_01634.typeCFFLVSet`: lattice points of the type $C_n$ FFLV polytope.
* `Papers.arxiv_2401_01634.typeCMinimalViolations`: minimal FFLV inequality violations in type
  $C_n$.
* `Papers.arxiv_2401_01634.smul_single_typeCSimpleRoot_mem_typeCMinimalViolations`: simple-root
  powers `(m i + 1) • Finsupp.single (typeCSimpleRoot i) 1` belong to `typeCMinimalViolations m`.
* `Papers.arxiv_2401_01634.exists_canonical_path_of_mem_typeCMinimalViolations`: canonical
  enclosing interval Dyck path for any minimal violation.
* `Papers.arxiv_2401_01634.typeCFFLVSet_minkowski`: Minkowski sum decomposition for the type
  $C_n$ FFLV polytope.

## Source correspondence

* Sections 2.1–2.2 (including Definition 4) and Section 3 (Steps 1–3) of `arXiv:2401.01634v1`,
  verified under standard Lean axioms.

## Formalization notes

* In Section 2.1 of `arXiv:2401.01634v1`, the Dyck partial order on positive roots is printed as
  $\alpha_{i,j} \le \alpha_{k,\ell} \Leftrightarrow i \le j \text{ and } j \le \ell$, a
  typographical slip for $i \le k \text{ and } j \le \ell$. We formalize the intended
  componentwise order $i \le k \text{ and } j \le \ell$.
-/

public section

namespace Papers.arxiv_2401_01634

section TypeC
variable {n : ℕ}

/-- Linearly ordered endpoint set $0 < 1 < \dots < n-1 < \overline{n-2} < \dots < \overline{0}$
of size $2n - 1$ for type $C_n$ ($\mathfrak{sp}_{2n}$). -/
abbrev TypeCEndpoint (n : ℕ) := Fin (2 * n - 1)

/-- The unbarred left endpoint $i \in \{0, \dots, n-1\}$ in `TypeCEndpoint n`. -/
def typeCLeftEnd (i : Fin n) : TypeCEndpoint n := ⟨i.1, by omega⟩

/-- The barred right endpoint $\overline{j}$ at index $2n - 2 - j$ in `TypeCEndpoint n`. -/
def typeCRightEnd (j : Fin n) : TypeCEndpoint n := ⟨2 * n - 2 - j.1, by omega⟩

theorem typeCLeftEnd_def (i : Fin n) : typeCLeftEnd i = ⟨i.1, by omega⟩ := by rfl

theorem typeCRightEnd_def (j : Fin n) : typeCRightEnd j = ⟨2 * n - 2 - j.1, by omega⟩ := by rfl

@[simp] theorem typeCLeftEnd_val (i : Fin n) : (typeCLeftEnd i).1 = i.1 := by rfl

@[simp] theorem typeCRightEnd_val (j : Fin n) : (typeCRightEnd j).1 = 2 * n - 2 - j.1 := by rfl

@[simp] theorem typeCLeftEnd_le_iff (i j : Fin n) :
    typeCLeftEnd i ≤ typeCLeftEnd j ↔ i ≤ j := Iff.rfl

@[simp] theorem typeCRightEnd_le_iff (i j : Fin n) :
    typeCRightEnd i ≤ typeCRightEnd j ↔ j ≤ i := by
  simp only [Fin.le_def, typeCRightEnd_val]; omega

/-- Every unbarred endpoint `typeCLeftEnd i` precedes or equals every barred endpoint
`typeCRightEnd j`. -/
theorem typeCLeftEnd_le_typeCRightEnd (i j : Fin n) : typeCLeftEnd i ≤ typeCRightEnd j := by
  simp only [Fin.le_def, typeCLeftEnd_val, typeCRightEnd_val]; omega

/-- At the final simple index $n - 1$, the barred and unbarred endpoints coincide. -/
theorem typeCRightEnd_last (hn : 1 ≤ n) :
    typeCRightEnd (⟨n - 1, by omega⟩ : Fin n) = typeCLeftEnd (⟨n - 1, by omega⟩ : Fin n) := by
  ext; simp only [typeCRightEnd_val, typeCLeftEnd_val]; omega

/-- Positive root of type $C_n$ ($\mathfrak{sp}_{2n}$): left index $i \in \{0, \dots, n-1\}$ and
endpoint $b \in [i, \overline{i}]$ in `TypeCEndpoint n` ($n^2$ positive roots in total). -/
abbrev TypeCPosRoot (n : ℕ) :=
  { p : Fin n × TypeCEndpoint n // typeCLeftEnd p.1 ≤ p.2 ∧ p.2 ≤ typeCRightEnd p.1 }

theorem typeCPosRoot_le_iff (α β : TypeCPosRoot n) :
    α ≤ β ↔ α.1.1 ≤ β.1.1 ∧ α.1.2 ≤ β.1.2 := Iff.rfl

theorem typeCPosRoot_lt_iff (α β : TypeCPosRoot n) :
    α < β ↔ (α.1.1 ≤ β.1.1 ∧ α.1.2 ≤ β.1.2) ∧ (α.1.1 < β.1.1 ∨ α.1.2 < β.1.2) :=
  prodPosRoot_lt_iff α β

/-- Root dominance order $\alpha_{a,b'} \le_{\mathrm{root}} \alpha_{c,d'} \iff c \le a
\land b' \le d'$ on type $C_n$. -/
def typeCRootLE (α β : TypeCPosRoot n) : Prop := β.1.1 ≤ α.1.1 ∧ α.1.2 ≤ β.1.2

theorem typeCRootLE_def (α β : TypeCPosRoot n) :
    typeCRootLE α β ↔ β.1.1 ≤ α.1.1 ∧ α.1.2 ≤ β.1.2 := Iff.rfl

/-- Strict root dominance order on positive roots of type $C_n$. -/
def typeCRootLT (α β : TypeCPosRoot n) : Prop := typeCRootLE α β ∧ α ≠ β

theorem typeCRootLT_def (α β : TypeCPosRoot n) :
    typeCRootLT α β ↔ typeCRootLE α β ∧ α ≠ β := Iff.rfl

/-- `typeCRootLE` is a partial order on `TypeCPosRoot n`. -/
theorem isPartialOrder_typeCRootLE : IsPartialOrder (TypeCPosRoot n) typeCRootLE :=
  isPartialOrder_rootLE (fun α : TypeCPosRoot n ↦ α.1.1) (fun α ↦ α.1.2)
    fun _ _ h1 h2 ↦ Subtype.ext (Prod.ext h1 h2)

/-- The $i$-th simple root $\alpha_i = \alpha_{i,i}$ of type $C_n$. -/
def typeCSimpleRoot (i : Fin n) : TypeCPosRoot n :=
  ⟨(i, typeCLeftEnd i), le_rfl, typeCLeftEnd_le_typeCRightEnd i i⟩

/-- Highest root $\alpha_{j,\overline{j}}$ of the type $C_{n-j}$ subdiagram. -/
def typeCHighestSubRoot (j : Fin n) : TypeCPosRoot n :=
  ⟨(j, typeCRightEnd j), typeCLeftEnd_le_typeCRightEnd j j, le_rfl⟩

theorem typeCSimpleRoot_def (i : Fin n) :
    typeCSimpleRoot i = ⟨(i, typeCLeftEnd i), le_rfl, typeCLeftEnd_le_typeCRightEnd i i⟩ := by rfl

theorem typeCHighestSubRoot_def (j : Fin n) :
    typeCHighestSubRoot j = ⟨(j, typeCRightEnd j), typeCLeftEnd_le_typeCRightEnd j j, le_rfl⟩ := by
  rfl

@[simp] theorem typeCSimpleRoot_fst (i : Fin n) : (typeCSimpleRoot i).1.1 = i := by rfl

@[simp] theorem typeCSimpleRoot_snd (i : Fin n) :
    (typeCSimpleRoot i).1.2 = typeCLeftEnd i := by rfl

@[simp] theorem typeCHighestSubRoot_fst (j : Fin n) : (typeCHighestSubRoot j).1.1 = j := by rfl

@[simp] theorem typeCHighestSubRoot_snd (j : Fin n) :
    (typeCHighestSubRoot j).1.2 = typeCRightEnd j := by rfl

@[simp] theorem typeCSimpleRoot_inj {i j : Fin n} :
    typeCSimpleRoot i = typeCSimpleRoot j ↔ i = j :=
  ⟨fun h ↦ congrArg (fun r : TypeCPosRoot n ↦ r.1.1) h, fun h ↦ h ▸ rfl⟩

@[simp] theorem typeCSimpleRoot_le_iff {i j : Fin n} :
    typeCSimpleRoot i ≤ typeCSimpleRoot j ↔ i ≤ j := by simp [typeCSimpleRoot]

@[simp] theorem typeCSimpleRoot_lt_iff {i j : Fin n} :
    typeCSimpleRoot i < typeCSimpleRoot j ↔ i < j := by simp [lt_iff_le_and_ne]

/-- For $i \le j$, $\alpha_i \le \alpha_{j,\overline{j}}$ in the Dyck partial order. -/
theorem typeCSimpleRoot_le_typeCHighestSubRoot {i j : Fin n} (hij : i ≤ j) :
    typeCSimpleRoot i ≤ typeCHighestSubRoot j := ⟨hij, typeCLeftEnd_le_typeCRightEnd i j⟩

/-- A simple root $\alpha_i$ equals $\alpha_{i,\overline{i}}$ if and only if $i = n - 1$. -/
theorem typeCSimpleRoot_eq_typeCHighestSubRoot_iff (i : Fin n) :
    typeCSimpleRoot i = typeCHighestSubRoot i ↔ i.1 = n - 1 := by
  simp only [Subtype.ext_iff, Prod.ext_iff, typeCSimpleRoot_fst, typeCSimpleRoot_snd,
    typeCHighestSubRoot_fst, typeCHighestSubRoot_snd, true_and, Fin.ext_iff,
    typeCLeftEnd_val, typeCRightEnd_val]
  omega

/-- A relation on `TypeCPosRoot n` is a good ordering if it is a linear order refining
`typeCRootLE`. -/
def IsGoodOrderTypeC (le : TypeCPosRoot n → TypeCPosRoot n → Prop) : Prop :=
  IsLinearOrder (TypeCPosRoot n) le ∧ ∀ α β, typeCRootLE α β → le α β

theorem isGoodOrderTypeC_def (le : TypeCPosRoot n → TypeCPosRoot n → Prop) :
    IsGoodOrderTypeC le ↔ IsLinearOrder (TypeCPosRoot n) le ∧ ∀ α β, typeCRootLE α β → le α β :=
  Iff.rfl

/-- Canonical height-graded good linear order on `TypeCPosRoot n`. -/
def typeCGoodLE (α β : TypeCPosRoot n) : Prop :=
  α.1.2.1 - α.1.1.1 < β.1.2.1 - β.1.1.1 ∨
    (α.1.2.1 - α.1.1.1 = β.1.2.1 - β.1.1.1 ∧ β.1.1 ≤ α.1.1)

theorem typeCGoodLE_def (α β : TypeCPosRoot n) :
    typeCGoodLE α β ↔ α.1.2.1 - α.1.1.1 < β.1.2.1 - β.1.1.1 ∨
      (α.1.2.1 - α.1.1.1 = β.1.2.1 - β.1.1.1 ∧ β.1.1 ≤ α.1.1) := Iff.rfl

/-- Strict version of `typeCGoodLE`. -/
def typeCGoodLT (α β : TypeCPosRoot n) : Prop :=
  α.1.2.1 - α.1.1.1 < β.1.2.1 - β.1.1.1 ∨
    (α.1.2.1 - α.1.1.1 = β.1.2.1 - β.1.1.1 ∧ β.1.1 < α.1.1)

theorem typeCGoodLT_def (α β : TypeCPosRoot n) :
    typeCGoodLT α β ↔ α.1.2.1 - α.1.1.1 < β.1.2.1 - β.1.1.1 ∨
      (α.1.2.1 - α.1.1.1 = β.1.2.1 - β.1.1.1 ∧ β.1.1 < α.1.1) := Iff.rfl

private lemma typeCPosRoot_fst_le_snd (α : TypeCPosRoot n) : α.1.1.1 ≤ α.1.2.1 := by
  simpa [Fin.le_def] using α.2.1

/-- `typeCGoodLE` is a good linear ordering on `TypeCPosRoot n`. -/
theorem isGoodOrderTypeC_typeCGoodLE : IsGoodOrderTypeC (@typeCGoodLE n) :=
  ⟨heightLex_isLinearOrder (fun α : TypeCPosRoot n ↦ α.1.1.1) (fun α ↦ α.1.2.1)
    typeCPosRoot_fst_le_snd (fun _ _ h1 h2 ↦ Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))),
   fun α β hle ↦ by
     have := typeCPosRoot_fst_le_snd α
     have := typeCPosRoot_fst_le_snd β
     have : β.1.1.1 ≤ α.1.1.1 := hle.1
     have : α.1.2.1 ≤ β.1.2.1 := hle.2
     rw [typeCGoodLE_def, Fin.le_def]; omega⟩

/-- `typeCGoodLT` is a well-order on `TypeCPosRoot n`. -/
theorem isWellOrder_typeCGoodLT : IsWellOrder (TypeCPosRoot n) typeCGoodLT :=
  heightLex_isWellOrder (fun α : TypeCPosRoot n ↦ α.1.1.1) (fun α ↦ α.1.2.1)
    typeCPosRoot_fst_le_snd (fun _ _ h1 h2 ↦ Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))

/-- A bundled good linear ordering on `TypeCPosRoot n` refining `typeCRootLE`. -/
structure GoodOrderTypeC (n : ℕ) where
  /-- Underlying linear order on positive roots of type $C_n$. -/
  linOrder : LinearOrder (TypeCPosRoot n)
  /-- Compatibility with the root dominance partial order `typeCRootLE`. -/
  refines_root : ∀ α β : TypeCPosRoot n, typeCRootLE α β → linOrder.le α β

/-- Every `GoodOrderTypeC` satisfies `IsGoodOrderTypeC`. -/
theorem GoodOrderTypeC.isGoodOrder (g : GoodOrderTypeC n) : IsGoodOrderTypeC g.linOrder.le :=
  ⟨linearOrder_isLinearOrder g.linOrder, g.refines_root⟩

/-- Every `GoodOrderTypeC` preserves strict root dominance inequalities. -/
theorem GoodOrderTypeC.lt_of_rootLT (g : GoodOrderTypeC n) {α β : TypeCPosRoot n}
    (h : typeCRootLT α β) : g.linOrder.lt α β :=
  linearOrder_lt_of_rootLT g.linOrder g.refines_root h

/-- Canonical bundled good linear ordering on `TypeCPosRoot n` induced by `typeCGoodLE`. -/
def canonicalGoodOrderTypeC (n : ℕ) : GoodOrderTypeC n where
  linOrder := heightLexLinearOrder (fun α : TypeCPosRoot n ↦ α.1.1.1) (fun α ↦ α.1.2.1)
    typeCPosRoot_fst_le_snd (fun _ _ h1 h2 ↦ Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))
  refines_root α β hle :=
    (heightLexLinearOrder_le_iff _ _ _ _ α β).mpr (isGoodOrderTypeC_typeCGoodLE.2 α β hle)

@[simp] theorem canonicalGoodOrderTypeC_le_iff (α β : TypeCPosRoot n) :
    (canonicalGoodOrderTypeC n).linOrder.le α β ↔ typeCGoodLE α β := by
  unfold canonicalGoodOrderTypeC
  exact heightLexLinearOrder_le_iff _ _ _ _ α β

@[simp] theorem canonicalGoodOrderTypeC_lt_iff (α β : TypeCPosRoot n) :
    (canonicalGoodOrderTypeC n).linOrder.lt α β ↔ typeCGoodLT α β := by
  unfold canonicalGoodOrderTypeC
  exact heightLexLinearOrder_lt_iff _ _ _ _ α β

/-- A Dyck path in type $C_n$ from $\alpha_i$ to either $\alpha_j$ (`isLongEnd = false`) or
$\alpha_{j,\overline{j}}$ (`isLongEnd = true`), for $i \le j$. -/
@[ext]
structure TypeCDyckPath (n : ℕ) (i j : Fin n) where
  /-- Whether the path ends at $\alpha_{j,\overline{j}}$ (`true`) rather than $\alpha_j$
  (`false`). -/
  isLongEnd : Bool
  /-- Underlying list of positive roots traversed by the Dyck path. -/
  roots : List (TypeCPosRoot n)
  /-- The path begins at the simple root $\alpha_i$. -/
  head_eq : roots.head? = some (typeCSimpleRoot i)
  /-- The path ends at $\alpha_{j,\overline{j}}$ if `isLongEnd`, else at $\alpha_j$. -/
  getLast_eq :
    roots.getLast? = some (if isLongEnd then typeCHighestSubRoot j else typeCSimpleRoot j)
  /-- Successive roots along the path strictly increase in the Dyck partial order. -/
  strictlyIncreasing : roots.Pairwise (· < ·)

/-- Canonical one- or two-root Dyck path in type $C_n$ for $i \le j$ and `isLongEnd`. -/
def TypeCDyckPath.canonical {i j : Fin n} (hij : i ≤ j) (isLongEnd : Bool) : TypeCDyckPath n i j :=
  let target := if isLongEnd then typeCHighestSubRoot j else typeCSimpleRoot j
  if h : typeCSimpleRoot i = target then
    ⟨isLongEnd, [typeCSimpleRoot i], rfl, by simp [target, h], List.pairwise_singleton _ _⟩
  else ⟨isLongEnd, [typeCSimpleRoot i, target], rfl, rfl, List.pairwise_pair.mpr <|
      lt_of_le_of_ne (by
        cases isLongEnd
        · exact typeCSimpleRoot_le_iff.mpr hij
        · exact typeCSimpleRoot_le_typeCHighestSubRoot hij) h⟩

@[simp] theorem TypeCDyckPath.canonical_isLongEnd {i j : Fin n} (hij : i ≤ j) (b : Bool) :
    (TypeCDyckPath.canonical hij b).isLongEnd = b := by
  unfold TypeCDyckPath.canonical; dsimp; split_ifs <;> rfl

theorem TypeCDyckPath.canonical_roots {i j : Fin n} (hij : i ≤ j) (b : Bool) :
    (TypeCDyckPath.canonical hij b).roots =
      let target := if b then typeCHighestSubRoot j else typeCSimpleRoot j
      if typeCSimpleRoot i = target then [typeCSimpleRoot i] else [typeCSimpleRoot i, target] := by
  unfold TypeCDyckPath.canonical; dsimp; split_ifs <;> rfl

/-- The root list of a type $C_n$ Dyck path is nonempty. -/
theorem TypeCDyckPath.roots_ne_nil {i j : Fin n} (p : TypeCDyckPath n i j) : p.roots ≠ [] :=
  fun hemp ↦ by have hh := p.head_eq; simp [hemp] at hh

/-- Endpoint bounds satisfied by every root along a type $C_n$ Dyck path. -/
theorem TypeCDyckPath.mem_bounds {i j : Fin n} (p : TypeCDyckPath n i j)
    {β : TypeCPosRoot n} (hβ : β ∈ p.roots) :
    i ≤ β.1.1 ∧ β.1.1 ≤ j ∧ typeCLeftEnd i ≤ β.1.2 ∧
      β.1.2 ≤ if p.isLongEnd then typeCRightEnd j else typeCLeftEnd j := by
  have hge := pairwise_ge_of_head? p.strictlyIncreasing p.head_eq β hβ
  have hle := pairwise_le_of_getLast? p.strictlyIncreasing p.getLast_eq β hβ
  refine ⟨hge.1, ?_, hge.2, ?_⟩
  · cases hlong : p.isLongEnd <;> simpa [hlong] using hle.1
  · cases hlong : p.isLongEnd <;> simpa [hlong] using hle.2

/-- Existence of a type $C_n$ Dyck path from $i$ to $j$ implies $i \le j$. -/
theorem TypeCDyckPath.le_endpoints {i j : Fin n} (p : TypeCDyckPath n i j) : i ≤ j :=
  (p.mem_bounds (List.mem_of_head? p.head_eq)).2.1

/-- FFLV Dyck-path upper bound in type $C_n$. -/
def typeCDyckBound (m : Fin n → ℕ) (i j : Fin n) (isLongEnd : Bool) : ℕ :=
  if isLongEnd then ∑ r ∈ Finset.Ici i, m r else ∑ r ∈ Finset.Icc i j, m r

theorem typeCDyckBound_def (m : Fin n → ℕ) (i j : Fin n) (isLongEnd : Bool) :
    typeCDyckBound m i j isLongEnd =
      if isLongEnd then ∑ r ∈ Finset.Ici i, m r else ∑ r ∈ Finset.Icc i j, m r := by rfl

@[simp] theorem typeCDyckBound_zero (i j : Fin n) (b : Bool) :
    typeCDyckBound (0 : Fin n → ℕ) i j b = 0 := by cases b <;> simp [typeCDyckBound]

@[simp] theorem typeCDyckBound_add (m₁ m₂ : Fin n → ℕ) (i j : Fin n) (b : Bool) :
    typeCDyckBound (m₁ + m₂) i j b = typeCDyckBound m₁ i j b + typeCDyckBound m₂ i j b := by
  cases b <;> simp [typeCDyckBound, Finset.sum_add_distrib]

@[simp] theorem typeCDyckBound_single (k i j : Fin n) (b : Bool) :
    typeCDyckBound (Pi.single k 1) i j b =
      if b then (if i ≤ k then 1 else 0) else (if i ≤ k ∧ k ≤ j then 1 else 0) := by
  cases b <;> simp [typeCDyckBound, Pi.single_apply]

/-- Integer lattice points in the type $C_n$ FFLV polytope for weight `m`. -/
def typeCFFLVSet (m : Fin n → ℕ) : Set (TypeCPosRoot n →₀ ℕ) :=
  { s | ∀ (i j : Fin n) (_ : i ≤ j) (p : TypeCDyckPath n i j),
      (∑ α ∈ p.roots.toFinset, s α) ≤ typeCDyckBound m i j p.isLongEnd }

theorem mem_typeCFFLVSet_iff {m : Fin n → ℕ} {s : TypeCPosRoot n →₀ ℕ} :
    s ∈ typeCFFLVSet m ↔ ∀ (i j : Fin n) (_ : i ≤ j) (p : TypeCDyckPath n i j),
      (∑ α ∈ p.roots.toFinset, s α) ≤ typeCDyckBound m i j p.isLongEnd := Iff.rfl

/-- The zero multi-exponent belongs to `typeCFFLVSet m`. -/
theorem zero_mem_typeCFFLVSet (m : Fin n → ℕ) : (0 : TypeCPosRoot n →₀ ℕ) ∈ typeCFFLVSet m :=
  fun _ _ _ _ ↦ by simp

/-- Pointwise addition of type $C_n$ FFLV lattice points adds the corresponding weights. -/
theorem add_mem_typeCFFLVSet {m₁ m₂ : Fin n → ℕ} {a b : TypeCPosRoot n →₀ ℕ}
    (ha : a ∈ typeCFFLVSet m₁) (hb : b ∈ typeCFFLVSet m₂) :
    a + b ∈ typeCFFLVSet (m₁ + m₂) := fun i j hij p ↦ by
  calc ∑ α ∈ p.roots.toFinset, (a + b) α
      = (∑ α ∈ p.roots.toFinset, a α) + ∑ α ∈ p.roots.toFinset, b α := by
          simp [Finsupp.add_apply, Finset.sum_add_distrib]
    _ ≤ typeCDyckBound m₁ i j p.isLongEnd + typeCDyckBound m₂ i j p.isLongEnd :=
          add_le_add (ha i j hij p) (hb i j hij p)
    _ = typeCDyckBound (m₁ + m₂) i j p.isLongEnd :=
          (typeCDyckBound_add m₁ m₂ i j p.isLongEnd).symm

/-- Minimal FFLV inequality violations in type $C_n$. -/
def typeCMinimalViolations (m : Fin n → ℕ) : Set (TypeCPosRoot n →₀ ℕ) :=
  { s | (∃ (i j : Fin n) (_ : i ≤ j) (p : TypeCDyckPath n i j),
          IsSupportedOn s p.roots ∧ expDegree s = typeCDyckBound m i j p.isLongEnd + 1) ∧
        ∀ (t : TypeCPosRoot n →₀ ℕ), t ≠ s → t ≤ s →
          ∀ (k l : Fin n) (_ : k ≤ l) (q : TypeCDyckPath n k l),
            IsSupportedOn t q.roots → expDegree t ≤ typeCDyckBound m k l q.isLongEnd }

theorem mem_typeCMinimalViolations_iff {m : Fin n → ℕ} {s : TypeCPosRoot n →₀ ℕ} :
    s ∈ typeCMinimalViolations m ↔ (∃ (i j : Fin n) (_ : i ≤ j) (p : TypeCDyckPath n i j),
          IsSupportedOn s p.roots ∧ expDegree s = typeCDyckBound m i j p.isLongEnd + 1) ∧
        ∀ (t : TypeCPosRoot n →₀ ℕ), t ≠ s → t ≤ s →
          ∀ (k l : Fin n) (_ : k ≤ l) (q : TypeCDyckPath n k l),
            IsSupportedOn t q.roots → expDegree t ≤ typeCDyckBound m k l q.isLongEnd := Iff.rfl

private abbrev TypeCPathIdx (n : ℕ) :=
  Σ r : { p : Fin n × Fin n // p.1 ≤ p.2 }, TypeCDyckPath n r.1.1 r.1.2

/-- Every minimal violation in type $C_n$ is nonzero. -/
theorem ne_zero_of_mem_typeCMinimalViolations {m : Fin n → ℕ} {s : TypeCPosRoot n →₀ ℕ}
    (hs : s ∈ typeCMinimalViolations m) : s ≠ 0 := by
  obtain ⟨i, j, hij, p, hsupp, hdeg⟩ := hs.1
  exact min_viol_ne_zero (ι := TypeCPathIdx n) (rootsOf := fun d ↦ d.2.roots)
    (boundOf := fun d ↦ typeCDyckBound m d.1.1.1 d.1.1.2 d.2.isLongEnd)
    ⟨⟨⟨(i, j), hij⟩, p⟩, hsupp, hdeg⟩

/-- Every multi-exponent outside `typeCFFLVSet m` dominates a minimal violation. -/
theorem exists_mem_typeCMinimalViolations_le {m : Fin n → ℕ} {s : TypeCPosRoot n →₀ ℕ}
    (hs : s ∉ typeCFFLVSet m) : ∃ t ∈ typeCMinimalViolations m, t ≤ s := by
  obtain ⟨t, hts, ⟨⟨⟨⟨i, j⟩, hij⟩, p⟩, hsupp, hdeg⟩, hmin⟩ :=
    exists_minimal_violation (fun d : TypeCPathIdx n ↦ d.2.roots)
      (fun d ↦ typeCDyckBound m d.1.1.1 d.1.1.2 d.2.isLongEnd)
      (fun hall ↦ hs fun i j hij p ↦ hall ⟨⟨(i, j), hij⟩, p⟩)
  exact ⟨t, ⟨⟨i, j, hij, p, hsupp, hdeg⟩, fun u hne hut k l hkl q huq ↦
    hmin u hne hut ⟨⟨(k, l), hkl⟩, q⟩ huq⟩, hts⟩

/-- Distinct minimal violations in type $C_n$ are incomparable componentwise. -/
theorem not_le_of_mem_typeCMinimalViolations_of_ne {m : Fin n → ℕ} {s t : TypeCPosRoot n →₀ ℕ}
    (hs : s ∈ typeCMinimalViolations m) (ht : t ∈ typeCMinimalViolations m) (hne : s ≠ t) :
    ¬ (s ≤ t) := by
  obtain ⟨i, j, hij, p, hsupp, hdeg⟩ := hs.1
  exact min_viol_not_le (ι := TypeCPathIdx n) (rootsOf := fun d ↦ d.2.roots)
    (boundOf := fun d ↦ typeCDyckBound m d.1.1.1 d.1.1.2 d.2.isLongEnd)
    ⟨⟨⟨(i, j), hij⟩, p⟩, hsupp, hdeg⟩
    (fun u hu hut ⟨⟨⟨k, l⟩, hkl⟩, q⟩ huq ↦ ht.2 u hu hut k l hkl q huq) hne

/-- For any weight `m` and index `i`, the simple-root power `(m i + 1) • e_{\alpha_i}` is a
minimal FFLV violation in type $C_n$. -/
theorem smul_single_typeCSimpleRoot_mem_typeCMinimalViolations (m : Fin n → ℕ) (i : Fin n) :
    (m i + 1) • Finsupp.single (typeCSimpleRoot i) 1 ∈ typeCMinimalViolations m := by
  let α₀ := typeCSimpleRoot i
  have hs_eq : (m i + 1) • Finsupp.single α₀ (1 : ℕ) = Finsupp.single α₀ (m i + 1) := by
    ext x; simp [Finsupp.single_apply]
  change (m i + 1) • Finsupp.single α₀ 1 ∈ typeCMinimalViolations m
  rw [hs_eq]
  refine ⟨⟨i, i, le_rfl, TypeCDyckPath.canonical le_rfl false,
      (isSupportedOn_def _ _).mpr fun x hx ↦ ?_, ?_⟩,
    fun t hne hts k l hkl q htq ↦ ?_⟩
  · simp only [TypeCDyckPath.canonical_roots, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
    by_contra hne'; exact hx (Finsupp.single_eq_of_ne hne')
  · simp [typeCDyckBound_def]
  · have ht_single : t = Finsupp.single α₀ (t α₀) := by
      ext x; by_cases hx : x = α₀
      · subst hx; simp
      · have hle := hts x; rw [Finsupp.single_eq_of_ne hx] at hle ⊢; omega
    have ht_lt : t α₀ ≤ m i := by
      have hle := hts α₀; rw [Finsupp.single_eq_same] at hle
      by_contra hgt
      exact hne (by rw [ht_single, show t α₀ = m i + 1 by omega])
    have ht_deg : expDegree t = t α₀ := by
      simpa using congrArg expDegree ht_single
    by_cases ht0 : t α₀ = 0
    · omega
    · have hmem := q.mem_bounds ((isSupportedOn_def _ _).mp htq α₀ ht0)
      simp only [α₀, typeCSimpleRoot_fst] at hmem
      have hmi : m i ≤ typeCDyckBound m k l q.isLongEnd := by
        rw [typeCDyckBound_def]
        cases q.isLongEnd
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_Icc.mpr ⟨hmem.1, hmem.2.1⟩)
        · simp only [↓reduceIte]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Ici.mpr hmem.1)
      omega

/-- Minimal left index $\min \{ a \mid s_{\alpha_{a,b'}} \ne 0 \}$ of a nonzero `s`. -/
def typeCMinLeft (s : TypeCPosRoot n →₀ ℕ) (hs : s ≠ 0) : Fin n :=
  s.support.inf' (Finsupp.support_nonempty_iff.mpr hs) fun α ↦ α.1.1

/-- Maximal left index $\max \{ a \mid s_{\alpha_{a,b'}} \ne 0 \}$ of a nonzero `s`. -/
def typeCMaxLeft (s : TypeCPosRoot n →₀ ℕ) (hs : s ≠ 0) : Fin n :=
  s.support.sup' (Finsupp.support_nonempty_iff.mpr hs) fun α ↦ α.1.1

/-- Maximal right endpoint $\max \{ b' \mid s_{\alpha_{a,b'}} \ne 0 \}$ of a nonzero `s`. -/
def typeCMaxRight (s : TypeCPosRoot n →₀ ℕ) (hs : s ≠ 0) : TypeCEndpoint n :=
  s.support.sup' (Finsupp.support_nonempty_iff.mpr hs) fun α ↦ α.1.2

/-- Whether `s` leaves the strict $A_{n-1}$ subdiagram ($b' \ge n - 1$). -/
def typeCIsLong (s : TypeCPosRoot n →₀ ℕ) (hs : s ≠ 0) : Bool :=
  decide (n - 1 ≤ (typeCMaxRight s hs).1)

/-- Canonical right index for a nonzero `s`: `typeCMaxLeft s hs` if long, else `typeCMaxRight`. -/
def typeCCanonicalRight (s : TypeCPosRoot n →₀ ℕ) (hs : s ≠ 0) : Fin n :=
  if h : n - 1 ≤ (typeCMaxRight s hs).1 then typeCMaxLeft s hs
  else ⟨(typeCMaxRight s hs).1, by have := (typeCMinLeft s hs).2; omega⟩

theorem typeCMinLeft_def (s : TypeCPosRoot n →₀ ℕ) (hs : s ≠ 0) :
    typeCMinLeft s hs =
      s.support.inf' (Finsupp.support_nonempty_iff.mpr hs) fun α ↦ α.1.1 := by rfl

theorem typeCMaxLeft_def (s : TypeCPosRoot n →₀ ℕ) (hs : s ≠ 0) :
    typeCMaxLeft s hs =
      s.support.sup' (Finsupp.support_nonempty_iff.mpr hs) fun α ↦ α.1.1 := by rfl

theorem typeCMaxRight_def (s : TypeCPosRoot n →₀ ℕ) (hs : s ≠ 0) :
    typeCMaxRight s hs =
      s.support.sup' (Finsupp.support_nonempty_iff.mpr hs) fun α ↦ α.1.2 := by rfl

theorem typeCIsLong_def (s : TypeCPosRoot n →₀ ℕ) (hs : s ≠ 0) :
    typeCIsLong s hs = decide (n - 1 ≤ (typeCMaxRight s hs).1) := by rfl

@[simp] theorem typeCIsLong_eq_true_iff (s : TypeCPosRoot n →₀ ℕ) (hs : s ≠ 0) :
    typeCIsLong s hs = true ↔ n - 1 ≤ (typeCMaxRight s hs).1 :=
  decide_eq_true_iff

theorem typeCCanonicalRight_def (s : TypeCPosRoot n →₀ ℕ) (hs : s ≠ 0) :
    typeCCanonicalRight s hs =
      if h : n - 1 ≤ (typeCMaxRight s hs).1 then typeCMaxLeft s hs
      else ⟨(typeCMaxRight s hs).1, by have := (typeCMinLeft s hs).2; omega⟩ := by rfl

/-- `typeCMinLeft s hs` bounds the left index of every root in `s.support` from below. -/
theorem typeCMinLeft_le {s : TypeCPosRoot n →₀ ℕ} (hs : s ≠ 0) {α : TypeCPosRoot n}
    (hα : α ∈ s.support) : typeCMinLeft s hs ≤ α.1.1 :=
  Finset.inf'_le (f := fun β : TypeCPosRoot n ↦ β.1.1) hα

/-- `typeCMaxLeft s hs` bounds the left index of every root in `s.support` from above. -/
theorem le_typeCMaxLeft {s : TypeCPosRoot n →₀ ℕ} (hs : s ≠ 0) {α : TypeCPosRoot n}
    (hα : α ∈ s.support) : α.1.1 ≤ typeCMaxLeft s hs :=
  Finset.le_sup' (f := fun β : TypeCPosRoot n ↦ β.1.1) hα

/-- `typeCMaxRight s hs` bounds the right endpoint of every root in `s.support` from above. -/
theorem le_typeCMaxRight {s : TypeCPosRoot n →₀ ℕ} (hs : s ≠ 0) {α : TypeCPosRoot n}
    (hα : α ∈ s.support) : α.1.2 ≤ typeCMaxRight s hs :=
  Finset.le_sup' (f := fun β : TypeCPosRoot n ↦ β.1.2) hα

/-- For any nonzero `s`, `typeCMinLeft s hs ≤ typeCCanonicalRight s hs`. -/
theorem typeCMinLeft_le_typeCCanonicalRight {s : TypeCPosRoot n →₀ ℕ} (hs : s ≠ 0) :
    typeCMinLeft s hs ≤ typeCCanonicalRight s hs := by
  obtain ⟨α, hα⟩ := Finsupp.support_nonempty_iff.mpr hs
  have hmin : typeCMinLeft s hs ≤ α.1.1 := typeCMinLeft_le hs hα
  unfold typeCCanonicalRight; split_ifs with h
  · exact hmin.trans (le_typeCMaxLeft hs hα)
  · have hmax : α.1.2 ≤ typeCMaxRight s hs := le_typeCMaxRight hs hα
    have hα1 : α.1.1.1 ≤ α.1.2.1 := typeCPosRoot_fst_le_snd α
    change (typeCMinLeft s hs).1 ≤ (typeCMaxRight s hs).1
    exact le_trans hmin (le_trans hα1 hmax)

private lemma typeC_canonical_bound_le {m : Fin n → ℕ} {s : TypeCPosRoot n →₀ ℕ} (hs : s ≠ 0)
    {i j : Fin n} (p : TypeCDyckPath n i j) (hsupp : IsSupportedOn s p.roots)
    (hii₀ : i ≤ typeCMinLeft s hs) :
    typeCDyckBound m (typeCMinLeft s hs) (typeCCanonicalRight s hs) (typeCIsLong s hs) ≤
      typeCDyckBound m i j p.isLongEnd := by
  have hsupp_mem := (isSupportedOn_def _ _).mp hsupp
  obtain ⟨β, hβ, hβeq⟩ := Finset.exists_mem_eq_sup' (Finsupp.support_nonempty_iff.mpr hs)
    (fun γ : TypeCPosRoot n ↦ γ.1.2)
  have hβb := (p.mem_bounds (hsupp_mem β (Finsupp.mem_support_iff.mp hβ))).2.2.2
  by_cases hlong : n - 1 ≤ (typeCMaxRight s hs).1
  · simp only [typeCDyckBound_def, typeCIsLong, decide_eq_true hlong, ↓reduceIte]
    cases hp_long : p.isLongEnd
    · simp only [hp_long, Bool.false_eq_true, ↓reduceIte] at hβb
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hjn : n - 1 ≤ j.1 := by
        have : (typeCMaxRight s hs).1 = β.1.2.1 := congrArg Fin.val hβeq
        have : β.1.2.1 ≤ j.1 := hβb; omega
      exact Finset.sum_le_sum_of_subset fun r hr ↦ Finset.mem_Icc.mpr
        ⟨hii₀.trans (Finset.mem_Ici.mp hr), by have := r.2; change r.1 ≤ j.1; omega⟩
    · simp only [↓reduceIte]
      exact Finset.sum_le_sum_of_subset fun r hr ↦
        Finset.mem_Ici.mpr (hii₀.trans (Finset.mem_Ici.mp hr))
  · have hj₀ : typeCCanonicalRight s hs =
        ⟨(typeCMaxRight s hs).1, by have := (typeCMinLeft s hs).2; omega⟩ := by
      simp [typeCCanonicalRight, hlong]
    simp only [typeCDyckBound_def, typeCIsLong, decide_eq_false hlong, Bool.false_eq_true,
      ↓reduceIte]
    cases hp_long : p.isLongEnd
    · simp only [hp_long, Bool.false_eq_true, ↓reduceIte] at hβb
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hj₀j : typeCCanonicalRight s hs ≤ j := by
        rw [hj₀, Fin.le_def]
        change (s.support.sup' _ fun γ : TypeCPosRoot n ↦ γ.1.2).1 ≤ j.1
        rw [hβeq]; exact hβb
      exact Finset.sum_le_sum_of_subset fun r hr ↦ Finset.mem_Icc.mpr
        ⟨hii₀.trans (Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans hj₀j⟩
    · simp only [↓reduceIte]
      exact Finset.sum_le_sum_of_subset fun r hr ↦ Finset.mem_Ici.mpr
        (hii₀.trans (Finset.mem_Icc.mp hr).1)

/-- Every minimal violation in type $C_n$ is witnessed by a Dyck path on its canonical minimal
enclosing interval `(typeCMinLeft s hs, typeCCanonicalRight s hs)` with `isLongEnd = typeCIsLong`.
-/
theorem exists_canonical_path_of_mem_typeCMinimalViolations {m : Fin n → ℕ}
    {s : TypeCPosRoot n →₀ ℕ} (hs_min : s ∈ typeCMinimalViolations m) :
    let hs := ne_zero_of_mem_typeCMinimalViolations hs_min
    ∃ p : TypeCDyckPath n (typeCMinLeft s hs) (typeCCanonicalRight s hs),
      p.isLongEnd = typeCIsLong s hs ∧ IsSupportedOn s p.roots ∧
      expDegree s =
        typeCDyckBound m (typeCMinLeft s hs) (typeCCanonicalRight s hs) p.isLongEnd + 1 := by
  intro hs; obtain ⟨i, j, hij, p, hsupp, hdeg⟩ := hs_min.1
  have hsupp_mem := (isSupportedOn_def _ _).mp hsupp
  let i₀ := typeCMinLeft s hs; let j₀ := typeCCanonicalRight s hs; let b₀ := typeCIsLong s hs
  have hi₀j₀ : i₀ ≤ j₀ := typeCMinLeft_le_typeCCanonicalRight hs
  have hch : ∀ α ∈ s.support, ∀ β ∈ s.support, α ≤ β ∨ β ≤ α := fun α hα β hβ ↦ by
    by_cases e : α = β
    · exact Or.inl e.le
    · exact (pairwise_lt_or_gt p.strictlyIncreasing (hsupp_mem α (Finsupp.mem_support_iff.mp hα))
        (hsupp_mem β (Finsupp.mem_support_iff.mp hβ)) e).imp le_of_lt le_of_lt
  let target : TypeCPosRoot n := if b₀ then typeCHighestSubRoot j₀ else typeCSimpleRoot j₀
  have htarget_ge : ∀ α ∈ s.support, α ≤ target := fun α hα ↦ by
    have hmaxL : α.1.1 ≤ typeCMaxLeft s hs := le_typeCMaxLeft hs hα
    have hmaxR : α.1.2 ≤ typeCMaxRight s hs := le_typeCMaxRight hs hα
    by_cases hlong : n - 1 ≤ (typeCMaxRight s hs).1
    · have hb₀ : b₀ = true := decide_eq_true hlong
      have hj₀ : j₀ = typeCMaxLeft s hs := by simp [j₀, typeCCanonicalRight, hlong]
      obtain ⟨β, hβ, hβeq⟩ := Finset.exists_mem_eq_sup' (Finsupp.support_nonempty_iff.mpr hs)
        (fun γ : TypeCPosRoot n ↦ γ.1.1)
      have hj₀_eq : j₀ = β.1.1 := hj₀.trans hβeq; have hαj₀ : α.1.1 ≤ j₀ := hj₀ ▸ hmaxL
      simp only [target, hb₀, ↓reduceIte, typeCPosRoot_le_iff, typeCHighestSubRoot_fst,
        typeCHighestSubRoot_snd]
      refine ⟨hαj₀, ?_⟩; rcases hch α hα β hβ with hle | hle
      · rw [hj₀_eq]; exact hle.2.trans β.2.2
      · exact (le_antisymm hαj₀ (hj₀_eq ▸ hle.1)) ▸ α.2.2
    · have hb₀ : b₀ = false := decide_eq_false hlong
      have hj₀ : j₀ = ⟨(typeCMaxRight s hs).1, by have := i₀.2; omega⟩ := by
        simp [j₀, typeCCanonicalRight, hlong]
      simp only [target, hb₀, Bool.false_eq_true, ↓reduceIte, typeCPosRoot_le_iff,
        typeCSimpleRoot_fst, typeCSimpleRoot_snd]
      have hα1 : α.1.1.1 ≤ α.1.2.1 := typeCPosRoot_fst_le_snd α
      have hr_le : α.1.2.1 ≤ (typeCMaxRight s hs).1 := hmaxR
      exact ⟨by rw [hj₀, Fin.le_def]; exact le_trans hα1 hr_le,
        by rw [hj₀]; change α.1.2.1 ≤ (typeCMaxRight s hs).1; exact hr_le⟩
  have hhead_le_target : typeCSimpleRoot i₀ ≤ target := by
    obtain ⟨α, hα⟩ := Finsupp.support_nonempty_iff.mpr hs
    have hi₀α : typeCSimpleRoot i₀ ≤ α :=
      ⟨typeCMinLeft_le hs hα, ((typeCLeftEnd_le_iff _ _).mpr (typeCMinLeft_le hs hα)).trans α.2.1⟩
    exact hi₀α.trans (htarget_ge α hα)
  obtain ⟨M, hh, hl, hp, hsub⟩ := exists_chain_list_between hch hhead_le_target
    (fun α hα ↦ ⟨typeCMinLeft_le hs hα,
      ((typeCLeftEnd_le_iff _ _).mpr (typeCMinLeft_le hs hα)).trans α.2.1⟩) htarget_ge
  let p₀ : TypeCDyckPath n i₀ j₀ := ⟨b₀, M, hh, hl, hp⟩
  have hsupp₀ : IsSupportedOn s p₀.roots :=
    (isSupportedOn_def _ _).mpr fun α hα ↦ hsub α (Finsupp.mem_support_iff.mpr hα)
  have hii₀ : i ≤ i₀ := (Finset.le_inf'_iff _ _).mpr fun α hα ↦
    (p.mem_bounds (hsupp_mem α (Finsupp.mem_support_iff.mp hα))).1
  have hble := typeC_canonical_bound_le (m := m) hs p hsupp hii₀
  refine ⟨p₀, rfl, hsupp₀, min_viol_eq_of_le (ι := TypeCPathIdx n)
    (rootsOf := fun d ↦ d.2.roots)
    (boundOf := fun d ↦ typeCDyckBound m d.1.1.1 d.1.1.2 d.2.isLongEnd)
    hs (p₀ := ⟨⟨(i₀, j₀), hi₀j₀⟩, p₀⟩) hsupp₀
    (fun u hu hut ⟨⟨⟨k, l⟩, hkl⟩, q⟩ huq ↦ hs_min.2 u hu hut k l hkl q huq)
    (by dsimp [i₀, j₀, p₀, b₀]; omega)⟩

private lemma sum_le_typeCDyckBound_of_chain {m : Fin n → ℕ} {s : TypeCPosRoot n →₀ ℕ}
    (hs : s ∈ typeCFFLVSet m) {i j : Fin n} (hij : i ≤ j) (b : Bool)
    {C : Finset (TypeCPosRoot n)} (hleft : ∀ γ ∈ C, i ≤ γ.1.1)
    (htop : ∀ γ ∈ C, γ ≤ if b then typeCHighestSubRoot j else typeCSimpleRoot j)
    (hch : ∀ γ₁ ∈ C, ∀ γ₂ ∈ C, γ₁ ≤ γ₂ ∨ γ₂ ≤ γ₁) :
    (∑ γ ∈ C, s γ) ≤ typeCDyckBound m i j b := by
  have hht : typeCSimpleRoot i ≤ if b then typeCHighestSubRoot j else typeCSimpleRoot j := by
    cases b
    · exact typeCSimpleRoot_le_iff.mpr hij
    · exact typeCSimpleRoot_le_typeCHighestSubRoot hij
  obtain ⟨M, hh, hl, hp, hsub⟩ := exists_chain_list_between hch hht
    (fun γ hγ ↦ ⟨hleft γ hγ, ((typeCLeftEnd_le_iff _ _).mpr (hleft γ hγ)).trans γ.2.1⟩) htop
  exact (Finset.sum_le_sum_of_subset (f := fun γ ↦ s γ)
    (fun γ hγ ↦ List.mem_toFinset.mpr (hsub γ hγ))).trans (hs i j hij ⟨b, M, hh, hl, hp⟩)

/-- Characterization of `typeCFFLVSet (Pi.single k 1)`: `{0, 1}`-valued multi-exponents
supported on an antichain of roots $\alpha_{a,b'}$ satisfying $a \le k$ and $k \le b'$. -/
theorem typeCFFLVSet_fundamental_iff (k : Fin n) (s : TypeCPosRoot n →₀ ℕ) :
    s ∈ typeCFFLVSet (Pi.single k 1) ↔ (∀ α, s α ≤ 1) ∧
      (∀ α ∈ s.support, α.1.1 ≤ k ∧ typeCLeftEnd k ≤ α.1.2) ∧
      (∀ α ∈ s.support, ∀ β ∈ s.support, ¬ (α < β)) :=
  fundamental_iff_of_bounds (fun α : TypeCPosRoot n ↦ α.1.1 ≤ k ∧ typeCLeftEnd k ≤ α.1.2)
    (fun {t} ht α ↦ by
      by_cases hlong : n - 1 ≤ α.1.2.1
      · have hle := sum_le_typeCDyckBound_of_chain ht (le_rfl : α.1.1 ≤ α.1.1) true (C := {α})
          (by simp) (by simp [typeCPosRoot_le_iff, α.2.2]) (by simp)
        simp only [Finset.sum_singleton, typeCDyckBound_single, ↓reduceIte] at hle
        have hk2 : typeCLeftEnd k ≤ α.1.2 := by
          simp only [Fin.le_def, typeCLeftEnd_val]; have := k.2; omega
        split_ifs at hle with hk1
        · exact ⟨hle, fun _ ↦ ⟨hk1, hk2⟩⟩
        · exact ⟨by omega, fun hne ↦ absurd (Nat.eq_zero_of_le_zero hle) hne⟩
      · let j : Fin n := ⟨α.1.2.1, by have := α.1.1.2; omega⟩
        have hle := sum_le_typeCDyckBound_of_chain ht
          (show α.1.1 ≤ j from typeCPosRoot_fst_le_snd α) false (C := {α})
          (by simp)
          (fun γ hγ ↦ by rw [Finset.mem_singleton.mp hγ]; exact ⟨typeCPosRoot_fst_le_snd α, le_rfl⟩)
          (by simp)
        simp only [Finset.sum_singleton, typeCDyckBound_single, Bool.false_eq_true,
          ↓reduceIte] at hle
        split_ifs at hle with hkj
        · exact ⟨hle, fun _ ↦ ⟨hkj.1, hkj.2⟩⟩
        · exact ⟨by omega, fun hne ↦ absurd (Nat.eq_zero_of_le_zero hle) hne⟩)
    (fun {t} ht {x y} hx hy hlt ↦ by
      have hsum := sum_le_typeCDyckBound_of_chain ht hlt.le.1 true (C := {x, y})
        (by simp [hlt.le.1])
        (by simp [typeCPosRoot_le_iff, hlt.le.1, hlt.le.2.trans y.2.2, y.2.2]) (by simp [hlt.le])
      rw [Finset.sum_pair hlt.ne, typeCDyckBound_single] at hsum
      simp only [↓reduceIte] at hsum; split_ifs at hsum <;> omega)
    (fun {t} h01 hsupp hanti i j hij p ↦ by
      rw [typeCDyckBound_single]
      rcases chain_antichain_sum p.strictlyIncreasing hanti with h0 | ⟨α, hαp, hαs, hsum⟩
      · rw [h0]; exact Nat.zero_le _
      · rw [hsum]; have hb := p.mem_bounds hαp; have hk := hsupp α hαs
        cases hlong : p.isLongEnd
        · rw [hlong] at hb
          simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
          have hkj : k ≤ j := (typeCLeftEnd_le_iff k j).mp (hk.2.trans hb.2.2.2)
          simp [hb.1.trans hk.1, hkj, h01 α]
        · simp [hb.1.trans hk.1, h01 α]) s

private lemma typeC_minkowski_tail_bound {m : Fin n → ℕ} {k : Fin n} {s : TypeCPosRoot n →₀ ℕ}
    (hs : s ∈ typeCFFLVSet (m + Pi.single k 1)) {i j : Fin n} (p : TypeCDyckPath n i j)
    {P₂ : Finset (TypeCPosRoot n)} (hP₂sub : P₂ ⊆ p.roots.toFinset)
    (hP₂ch : ∀ x ∈ P₂, ∀ y ∈ P₂, x ≤ y ∨ y ≤ x) (hP₂gt : ∀ x ∈ P₂, k < x.1.1) :
    (∑ x ∈ P₂, s x) ≤ ∑ r ∈ (if p.isLongEnd then Finset.Ioi k else Finset.Ioc k j), m r := by
  by_cases hne2 : P₂.Nonempty
  · obtain ⟨γ₀, hγ₀⟩ := hne2
    have hgt := hP₂gt γ₀ hγ₀; have hbγ₀ := p.mem_bounds (List.mem_toFinset.mp (hP₂sub hγ₀))
    have hlt_n : k.1 + 1 < n := by have := hbγ₀.2.1; have := j.2; omega
    have hle := sum_le_typeCDyckBound_of_chain hs
      (show (⟨k.1 + 1, hlt_n⟩ : Fin n) ≤ j by have := hbγ₀.2.1; change k.1 + 1 ≤ j.1; omega)
      p.isLongEnd (C := P₂)
      (fun x hx ↦ by have := hP₂gt x hx; change k.1 + 1 ≤ x.1.1.1; omega)
      (fun x hx ↦ by
        have hbx := p.mem_bounds (List.mem_toFinset.mp (hP₂sub hx))
        cases hlong : p.isLongEnd <;> rw [hlong] at hbx <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbx ⊢ <;>
          exact ⟨hbx.2.1, hbx.2.2.2⟩) hP₂ch
    rw [typeCDyckBound_add, typeCDyckBound_single, typeCDyckBound_def] at hle
    cases hlong : p.isLongEnd
    · rw [hlong] at hle
      simp only [Bool.false_eq_true, ↓reduceIte, finset_Icc_succ_eq_Ioc k j hlt_n] at hle ⊢
      have hnot : ¬ ((⟨k.1 + 1, hlt_n⟩ : Fin n) ≤ k ∧ k ≤ j) := fun ⟨h, _⟩ ↦ by
        change k.1 + 1 ≤ k.1 at h; omega
      simp only [hnot, ↓reduceIte, add_zero] at hle; exact hle
    · rw [hlong] at hle
      simp only [↓reduceIte, finset_Ici_succ_eq_Ioi k hlt_n] at hle ⊢
      have hnot : ¬ ((⟨k.1 + 1, hlt_n⟩ : Fin n) ≤ k) := fun h ↦ by
        change k.1 + 1 ≤ k.1 at h; omega
      simp only [hnot, ↓reduceIte, add_zero] at hle; exact hle
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne2, Finset.sum_empty]; exact Nat.zero_le _

private lemma typeC_minkowski_splice_bound {m : Fin n → ℕ} {k : Fin n} {s : TypeCPosRoot n →₀ ℕ}
    (hs : s ∈ typeCFFLVSet (m + Pi.single k 1)) {i j : Fin n} (p : TypeCDyckPath n i j)
    (hkend : if p.isLongEnd then True else k ≤ j)
    {i' : Fin n} {C' P₂ : Finset (TypeCPosRoot n)} {γ β : TypeCPosRoot n}
    (hi'γ : i' ≤ γ.1.1) (hγRk : γ.1.1 ≤ k ∧ typeCLeftEnd k ≤ γ.1.2)
    (hC' : ∀ x ∈ C', i' ≤ x.1.1 ∧ x ≤ γ) (hC'ch : ∀ x₁ ∈ C', ∀ x₂ ∈ C', x₁ ≤ x₂ ∨ x₂ ≤ x₁)
    (hβP : β ∈ p.roots.toFinset) (hγltβ : γ < β) (hP₂sub : P₂ ⊆ p.roots.toFinset)
    (hP₂ch : ∀ x ∈ P₂, ∀ y ∈ P₂, x ≤ y ∨ y ≤ x) (hP₂ge : ∀ y ∈ P₂, β ≤ y) :
    (∑ x ∈ C', s x) + (∑ y ∈ P₂, s y) ≤ (∑ r ∈ Finset.Ico i' k, m r) + m k + 1 +
        ∑ r ∈ (if p.isLongEnd then Finset.Ioi k else Finset.Ioc k j), m r := by
  obtain ⟨hdisj, hDch⟩ := chain_union_of_lt (P := P₂) hγltβ (fun x hx ↦ (hC' x hx).2) hC'ch
    hP₂ch hP₂ge
  have hi'k : i' ≤ k := hi'γ.trans hγRk.1; have hbβ := p.mem_bounds (List.mem_toFinset.mp hβP)
  have hi'j : i' ≤ j := (hi'γ.trans hγltβ.le.1).trans hbβ.2.1
  have hle := sum_le_typeCDyckBound_of_chain hs hi'j p.isLongEnd (C := C' ∪ P₂)
    (fun z hz ↦ (Finset.mem_union.mp hz).elim (fun hz ↦ (hC' z hz).1)
      (fun hz ↦ (hi'γ.trans hγltβ.le.1).trans (hP₂ge z hz).1))
    (fun z hz ↦ by
      rcases Finset.mem_union.mp hz with hz | hz
      · have h := (hC' z hz).2.trans hγltβ.le
        cases hlong : p.isLongEnd <;> rw [hlong] at hbβ <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbβ ⊢ <;>
          exact ⟨h.1.trans hbβ.2.1, h.2.trans hbβ.2.2.2⟩
      · have hbz := p.mem_bounds (List.mem_toFinset.mp (hP₂sub hz))
        cases hlong : p.isLongEnd <;> rw [hlong] at hbz <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbz ⊢ <;>
          exact ⟨hbz.2.1, hbz.2.2.2⟩) hDch
  rw [Finset.sum_union hdisj, typeCDyckBound_add, typeCDyckBound_single, typeCDyckBound_def] at hle
  cases hlong : p.isLongEnd
  · rw [hlong] at hkend hle
    simp only [Bool.false_eq_true, ↓reduceIte] at hkend hle ⊢
    simp only [hi'k, hkend, and_self, ↓reduceIte, sum_Icc_eq_Ico_add_add_Ioc m hi'k hkend] at hle
    omega
  · rw [hlong] at hle
    simp only [↓reduceIte, hi'k, sum_Ici_eq_Ico_add_add_Ioi m hi'k] at hle ⊢
    omega

/-- Minkowski sum decomposition for adding $\omega_k$ in type $C_n$. -/
theorem typeCFFLVSet_minkowski_add_single (m : Fin n → ℕ) (k : Fin n)
    {s : TypeCPosRoot n →₀ ℕ} (hs : s ∈ typeCFFLVSet (m + Pi.single k 1)) :
    ∃ a ∈ typeCFFLVSet (Pi.single k 1), ∃ b ∈ typeCFFLVSet m, a + b = s := by
  classical
  obtain ⟨a, ha01, haRk, haAnti, ha_le, hstep⟩ := exists_antichain_minkowski_step
    (fun α : TypeCPosRoot n ↦ α.1.1) (fun α ↦ α.1.1 ≤ k ∧ typeCLeftEnd k ≤ α.1.2) m k s
    (fun _ _ h ↦ ((typeCPosRoot_le_iff _ _).mp h).1) (fun _ h ↦ h.1)
    (fun hle hγ hβ ↦ ⟨hβ, hγ.2.trans ((typeCPosRoot_le_iff _ _).mp hle).2⟩)
    (fun {i C} hC hch ↦ prefix_bound_of_lt_k (fun γ : TypeCPosRoot n ↦ γ.1.1.1) (fun γ ↦ γ.1.2.1)
      typeCPosRoot_fst_le_snd k m s
      (fun γ hγ ↦ ⟨(hC γ hγ).1, lt_of_not_ge fun hk ↦ (hC γ hγ).2.2 ⟨(hC γ hγ).2.1, hk⟩⟩)
      (fun hk hik' ↦ by
        have hle := sum_le_typeCDyckBound_of_chain hs hik' false (C := C)
          (fun γ hγ ↦ (hC γ hγ).1) (fun γ hγ ↦ by
            have hlt' : γ.1.2.1 < k.1 := lt_of_not_ge fun hk' ↦ (hC γ hγ).2.2 ⟨(hC γ hγ).2.1, hk'⟩
            have := typeCPosRoot_fst_le_snd γ
            exact ⟨by change γ.1.1.1 ≤ k.1 - 1; omega, by change γ.1.2.1 ≤ k.1 - 1; omega⟩) hch
        simpa [typeCDyckBound_def] using hle))
  refine ⟨a, (typeCFFLVSet_fundamental_iff k a).mpr ⟨ha01, haRk, haAnti⟩,
    s - a, ?_, add_tsub_cancel_of_le ha_le⟩
  intro i j hij p; let P := p.roots.toFinset
  have hPch := chain_of_pairwise_lt p.strictlyIncreasing (S := P) fun _ ↦ List.mem_toFinset.mp
  have hPbound : (∑ x ∈ P, s x) ≤ typeCDyckBound m i j p.isLongEnd +
      if p.isLongEnd then (if i ≤ k then 1 else 0) else (if i ≤ k ∧ k ≤ j then 1 else 0) := by
    simpa [P, typeCDyckBound_add, typeCDyckBound_single] using hs i j hij p
  by_cases hhit : i ≤ k ∧ (if p.isLongEnd then True else k ≤ j)
  · have hPbound' : ∑ x ∈ P, s x ≤ typeCDyckBound m i j p.isLongEnd + 1 := by
      rcases hhit with ⟨hik, hkend⟩
      cases hlong : p.isLongEnd
      · rw [hlong] at hkend hPbound
        simp only [Bool.false_eq_true, ↓reduceIte] at hkend hPbound
        simp only [hik, hkend, and_self, ↓reduceIte] at hPbound; exact hPbound
      · rw [hlong] at hPbound
        simp only [↓reduceIte, hik] at hPbound; exact hPbound
    have hdecomp : typeCDyckBound m i j p.isLongEnd = (∑ r ∈ Finset.Ico i k, m r) + m k +
        ∑ r ∈ (if p.isLongEnd then Finset.Ioi k else Finset.Ioc k j), m r := by
      rcases hhit with ⟨hik, hkend⟩
      cases hlong : p.isLongEnd
      · rw [hlong] at hkend
        simp only [typeCDyckBound_def, Bool.false_eq_true, ↓reduceIte] at hkend ⊢
        exact sum_Icc_eq_Ico_add_add_Ioc m hik hkend
      · simp only [typeCDyckBound_def, ↓reduceIte]
        exact sum_Ici_eq_Ico_add_add_Ioi m hik
    rw [hdecomp] at hPbound' ⊢
    exact hstep i (if p.isLongEnd then Finset.Ioi k else Finset.Ioc k j) P hhit.1 hPch
      (fun x hx ↦ (p.mem_bounds (List.mem_toFinset.mp hx)).1) (by omega)
      (fun P₂ hsub hgt ↦ typeC_minkowski_tail_bound hs p hsub
        (fun x hx y hy ↦ hPch x (hsub hx) y (hsub hy)) hgt)
      (fun i' C' P₂ γ β hi'γ hγRk hC' hC'ch hβP hγltβ hsub hge ↦
        typeC_minkowski_splice_bound hs p hhit.2 hi'γ hγRk hC' hC'ch hβP hγltβ hsub
          (fun x hx y hy ↦ hPch x (hsub hx) y (hsub hy)) hge)
  · have hPbound' : ∑ x ∈ P, s x ≤ typeCDyckBound m i j p.isLongEnd := by
      cases hlong : p.isLongEnd
      · rw [hlong] at hhit hPbound
        simp only [Bool.false_eq_true, ↓reduceIte] at hhit hPbound
        simp only [hhit, ↓reduceIte, add_zero] at hPbound; exact hPbound
      · rw [hlong] at hhit hPbound
        simp only [↓reduceIte, and_true] at hhit hPbound
        simp only [hhit, ↓reduceIte, add_zero] at hPbound; exact hPbound
    exact (Finset.sum_le_sum fun x _ ↦ Nat.sub_le (s x) (a x)).trans hPbound'

/-- General Minkowski sum property for the type $C_n$ FFLV polytope. -/
theorem typeCFFLVSet_minkowski {m₁ m₂ : Fin n → ℕ} {s : TypeCPosRoot n →₀ ℕ}
    (hs : s ∈ typeCFFLVSet (m₁ + m₂)) :
    ∃ a ∈ typeCFFLVSet m₁, ∃ b ∈ typeCFFLVSet m₂, a + b = s :=
  minkowski_of_add_single typeCFFLVSet (zero_mem_typeCFFLVSet 0)
    add_mem_typeCFFLVSet (fun m k _ h ↦ typeCFFLVSet_minkowski_add_single m k h) hs

end TypeC

end Papers.arxiv_2401_01634
