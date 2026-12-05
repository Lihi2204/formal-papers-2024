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
# Dyck Paths, Good Root Orderings, and FFLV Polytopes in Type $A_n$

Formalizes positive root posets (Dyck-path and root dominance partial orders), good linear
refinements of the root order, Dyck paths, FFLV polytope lattice points, minimal FFLV inequality
violations, canonical minimal enclosing intervals, simple-root power minimal violations,
fundamental-weight antichain characterizations, and Minkowski sum decompositions for type $A_n$
($\mathfrak{sl}_{n+1}$).

## Main declarations

* `Papers.arxiv_2401_01634.TypeAPosRoot`: positive roots $\alpha_{i,j}$ ($0 \le i \le j < n$) of
  type $A_n$.
* `Papers.arxiv_2401_01634.GoodOrderTypeA` / `canonicalGoodOrderTypeA`: linear refinements of the
  root dominance order `typeARootLE`.
* `Papers.arxiv_2401_01634.TypeADyckPath`: Dyck paths in type $A_n$ from $\alpha_i$ to
  $\alpha_j$.
* `Papers.arxiv_2401_01634.typeAFFLVSet`: lattice points of the type $A_n$ FFLV polytope.
* `Papers.arxiv_2401_01634.typeAMinimalViolations`: minimal FFLV inequality violations in type
  $A_n$.
* `Papers.arxiv_2401_01634.smul_single_typeASimpleRoot_mem_typeAMinimalViolations`: simple-root
  powers `(m i + 1) • Finsupp.single (typeASimpleRoot i) 1` belong to `typeAMinimalViolations m`.
* `Papers.arxiv_2401_01634.exists_canonical_path_of_mem_typeAMinimalViolations`: canonical
  enclosing interval Dyck path for any minimal violation.
* `Papers.arxiv_2401_01634.typeAFFLVSet_minkowski`: Minkowski sum decomposition for the type
  $A_n$ FFLV polytope.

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

section TypeA
variable {n : ℕ}

/-- Positive root $\alpha_{i,j} = \alpha_i + \dots + \alpha_j$ ($0 \le i \le j < n$) of type
$A_n$ ($\mathfrak{sl}_{n+1}$). -/
abbrev TypeAPosRoot (n : ℕ) := { p : Fin n × Fin n // p.1 ≤ p.2 }

theorem typeAPosRoot_le_iff (α β : TypeAPosRoot n) :
    α ≤ β ↔ α.1.1 ≤ β.1.1 ∧ α.1.2 ≤ β.1.2 := Iff.rfl

theorem typeAPosRoot_lt_iff (α β : TypeAPosRoot n) :
    α < β ↔ (α.1.1 ≤ β.1.1 ∧ α.1.2 ≤ β.1.2) ∧ (α.1.1 < β.1.1 ∨ α.1.2 < β.1.2) :=
  prodPosRoot_lt_iff α β

/-- Root dominance order $\alpha_{a,b} \le_{\mathrm{root}} \alpha_{c,d} \iff c \le a \land b \le d$
on type $A_n$. -/
def typeARootLE (α β : TypeAPosRoot n) : Prop := β.1.1 ≤ α.1.1 ∧ α.1.2 ≤ β.1.2

theorem typeARootLE_def (α β : TypeAPosRoot n) :
    typeARootLE α β ↔ β.1.1 ≤ α.1.1 ∧ α.1.2 ≤ β.1.2 := Iff.rfl

/-- Strict root dominance order on positive roots of type $A_n$. -/
def typeARootLT (α β : TypeAPosRoot n) : Prop := typeARootLE α β ∧ α ≠ β

theorem typeARootLT_def (α β : TypeAPosRoot n) :
    typeARootLT α β ↔ typeARootLE α β ∧ α ≠ β := Iff.rfl

/-- `typeARootLE` is a partial order on `TypeAPosRoot n`. -/
theorem isPartialOrder_typeARootLE : IsPartialOrder (TypeAPosRoot n) typeARootLE :=
  isPartialOrder_rootLE (fun α : TypeAPosRoot n ↦ α.1.1) (fun α ↦ α.1.2)
    fun _ _ h1 h2 ↦ Subtype.ext (Prod.ext h1 h2)

/-- The $i$-th simple root $\alpha_i = \alpha_{i,i}$ of type $A_n$. -/
def typeASimpleRoot (i : Fin n) : TypeAPosRoot n := ⟨(i, i), le_rfl⟩

theorem typeASimpleRoot_def (i : Fin n) : typeASimpleRoot i = ⟨(i, i), le_rfl⟩ := by rfl

@[simp] theorem typeASimpleRoot_fst (i : Fin n) : (typeASimpleRoot i).1.1 = i := by rfl

@[simp] theorem typeASimpleRoot_snd (i : Fin n) : (typeASimpleRoot i).1.2 = i := by rfl

@[simp] theorem typeASimpleRoot_inj {i j : Fin n} :
    typeASimpleRoot i = typeASimpleRoot j ↔ i = j := by simp [typeASimpleRoot, Subtype.ext_iff]

@[simp] theorem typeASimpleRoot_le_iff {i j : Fin n} :
    typeASimpleRoot i ≤ typeASimpleRoot j ↔ i ≤ j := by simp [typeASimpleRoot]

@[simp] theorem typeASimpleRoot_lt_iff {i j : Fin n} :
    typeASimpleRoot i < typeASimpleRoot j ↔ i < j := by simp [lt_iff_le_and_ne]

/-- A relation on `TypeAPosRoot n` is a good ordering if it is a linear order refining
`typeARootLE`. -/
def IsGoodOrderTypeA (le : TypeAPosRoot n → TypeAPosRoot n → Prop) : Prop :=
  IsLinearOrder (TypeAPosRoot n) le ∧ ∀ α β, typeARootLE α β → le α β

theorem isGoodOrderTypeA_def (le : TypeAPosRoot n → TypeAPosRoot n → Prop) :
    IsGoodOrderTypeA le ↔ IsLinearOrder (TypeAPosRoot n) le ∧ ∀ α β, typeARootLE α β → le α β :=
  Iff.rfl

/-- Canonical height-graded good linear order on `TypeAPosRoot n`. -/
def typeAGoodLE (α β : TypeAPosRoot n) : Prop :=
  α.1.2.1 - α.1.1.1 < β.1.2.1 - β.1.1.1 ∨
    (α.1.2.1 - α.1.1.1 = β.1.2.1 - β.1.1.1 ∧ β.1.1 ≤ α.1.1)

theorem typeAGoodLE_def (α β : TypeAPosRoot n) :
    typeAGoodLE α β ↔ α.1.2.1 - α.1.1.1 < β.1.2.1 - β.1.1.1 ∨
      (α.1.2.1 - α.1.1.1 = β.1.2.1 - β.1.1.1 ∧ β.1.1 ≤ α.1.1) := Iff.rfl

/-- Strict version of `typeAGoodLE`. -/
def typeAGoodLT (α β : TypeAPosRoot n) : Prop :=
  α.1.2.1 - α.1.1.1 < β.1.2.1 - β.1.1.1 ∨
    (α.1.2.1 - α.1.1.1 = β.1.2.1 - β.1.1.1 ∧ β.1.1 < α.1.1)

theorem typeAGoodLT_def (α β : TypeAPosRoot n) :
    typeAGoodLT α β ↔ α.1.2.1 - α.1.1.1 < β.1.2.1 - β.1.1.1 ∨
      (α.1.2.1 - α.1.1.1 = β.1.2.1 - β.1.1.1 ∧ β.1.1 < α.1.1) := Iff.rfl

/-- `typeAGoodLE` is a good linear ordering on `TypeAPosRoot n`. -/
theorem isGoodOrderTypeA_typeAGoodLE : IsGoodOrderTypeA (@typeAGoodLE n) :=
  ⟨heightLex_isLinearOrder (fun α : TypeAPosRoot n ↦ α.1.1.1) (fun α ↦ α.1.2.1)
    (fun α ↦ α.2) (fun _ _ h1 h2 ↦ Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))),
   fun α β hle ↦ by
     have : α.1.1.1 ≤ α.1.2.1 := α.2
     have : β.1.1.1 ≤ β.1.2.1 := β.2
     have : β.1.1.1 ≤ α.1.1.1 := hle.1
     have : α.1.2.1 ≤ β.1.2.1 := hle.2
     rw [typeAGoodLE_def, Fin.le_def]; omega⟩

/-- `typeAGoodLT` is a well-order on `TypeAPosRoot n`. -/
theorem isWellOrder_typeAGoodLT : IsWellOrder (TypeAPosRoot n) typeAGoodLT :=
  heightLex_isWellOrder (fun α : TypeAPosRoot n ↦ α.1.1.1) (fun α ↦ α.1.2.1)
    (fun α ↦ α.2) (fun _ _ h1 h2 ↦ Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))

/-- A bundled good linear ordering on `TypeAPosRoot n` refining `typeARootLE`. -/
structure GoodOrderTypeA (n : ℕ) where
  /-- Underlying linear order on positive roots of type $A_n$. -/
  linOrder : LinearOrder (TypeAPosRoot n)
  /-- Compatibility with the root dominance partial order `typeARootLE`. -/
  refines_root : ∀ α β : TypeAPosRoot n, typeARootLE α β → linOrder.le α β

/-- Every `GoodOrderTypeA` satisfies `IsGoodOrderTypeA`. -/
theorem GoodOrderTypeA.isGoodOrder (g : GoodOrderTypeA n) : IsGoodOrderTypeA g.linOrder.le :=
  ⟨linearOrder_isLinearOrder g.linOrder, g.refines_root⟩

/-- Every `GoodOrderTypeA` preserves strict root dominance inequalities. -/
theorem GoodOrderTypeA.lt_of_rootLT (g : GoodOrderTypeA n) {α β : TypeAPosRoot n}
    (h : typeARootLT α β) : g.linOrder.lt α β :=
  linearOrder_lt_of_rootLT g.linOrder g.refines_root h

/-- Canonical bundled good linear ordering on `TypeAPosRoot n` induced by `typeAGoodLE`. -/
def canonicalGoodOrderTypeA (n : ℕ) : GoodOrderTypeA n where
  linOrder := heightLexLinearOrder (fun α : TypeAPosRoot n ↦ α.1.1.1) (fun α ↦ α.1.2.1)
    (fun α ↦ α.2) (fun _ _ h1 h2 ↦ Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))
  refines_root α β hle :=
    (heightLexLinearOrder_le_iff _ _ _ _ α β).mpr (isGoodOrderTypeA_typeAGoodLE.2 α β hle)

@[simp] theorem canonicalGoodOrderTypeA_le_iff (α β : TypeAPosRoot n) :
    (canonicalGoodOrderTypeA n).linOrder.le α β ↔ typeAGoodLE α β := by
  unfold canonicalGoodOrderTypeA
  exact heightLexLinearOrder_le_iff _ _ _ _ α β

@[simp] theorem canonicalGoodOrderTypeA_lt_iff (α β : TypeAPosRoot n) :
    (canonicalGoodOrderTypeA n).linOrder.lt α β ↔ typeAGoodLT α β := by
  unfold canonicalGoodOrderTypeA
  exact heightLexLinearOrder_lt_iff _ _ _ _ α β

/-- A Dyck path in type $A_n$ from $\alpha_i$ to $\alpha_j$ ($i \le j$). -/
@[ext]
structure TypeADyckPath (n : ℕ) (i j : Fin n) where
  /-- Underlying list of positive roots traversed by the Dyck path. -/
  roots : List (TypeAPosRoot n)
  /-- The path begins at the simple root $\alpha_i$. -/
  head_eq : roots.head? = some (typeASimpleRoot i)
  /-- The path ends at the simple root $\alpha_j$. -/
  getLast_eq : roots.getLast? = some (typeASimpleRoot j)
  /-- Successive roots along the path strictly increase in the Dyck partial order. -/
  strictlyIncreasing : roots.Pairwise (· < ·)

/-- Canonical one- or two-root Dyck path from $\alpha_i$ to $\alpha_j$ for $i \le j$. -/
def TypeADyckPath.canonical {i j : Fin n} (hij : i ≤ j) : TypeADyckPath n i j :=
  if h : i = j then ⟨[typeASimpleRoot i], rfl, by simp [h], List.pairwise_singleton _ _⟩
  else ⟨[typeASimpleRoot i, typeASimpleRoot j], rfl, rfl,
    List.pairwise_pair.mpr (typeASimpleRoot_lt_iff.mpr (lt_of_le_of_ne hij h))⟩

theorem TypeADyckPath.canonical_roots {i j : Fin n} (hij : i ≤ j) :
    (TypeADyckPath.canonical hij).roots =
      if i = j then [typeASimpleRoot i] else [typeASimpleRoot i, typeASimpleRoot j] := by
  unfold TypeADyckPath.canonical; split_ifs <;> rfl

/-- The root list of a Dyck path is nonempty. -/
theorem TypeADyckPath.roots_ne_nil {i j : Fin n} (p : TypeADyckPath n i j) : p.roots ≠ [] :=
  fun hemp ↦ by have hh := p.head_eq; simp [hemp] at hh

/-- Every root along a Dyck path from $\alpha_i$ to $\alpha_j$ lies in the interval $[i, j]$. -/
theorem TypeADyckPath.mem_bounds {i j : Fin n} (p : TypeADyckPath n i j)
    {β : TypeAPosRoot n} (hβ : β ∈ p.roots) : i ≤ β.1.1 ∧ β.1.2 ≤ j :=
  ⟨(pairwise_ge_of_head? p.strictlyIncreasing p.head_eq β hβ).1,
   (pairwise_le_of_getLast? p.strictlyIncreasing p.getLast_eq β hβ).2⟩

/-- Existence of a Dyck path from $\alpha_i$ to $\alpha_j$ implies $i \le j$. -/
theorem TypeADyckPath.le_endpoints {i j : Fin n} (p : TypeADyckPath n i j) : i ≤ j :=
  (p.mem_bounds (List.mem_of_head? p.head_eq)).2

/-- Partition coordinate $\lambda_i = \sum_{r \ge i} m_r$. -/
def typeAPartition (m : Fin n → ℕ) (i : ℕ) : ℕ :=
  ∑ r ∈ Finset.filter (fun r : Fin n ↦ i ≤ (r : ℕ)) Finset.univ, m r

theorem typeAPartition_def (m : Fin n → ℕ) (i : ℕ) :
    typeAPartition m i =
      ∑ r ∈ Finset.filter (fun r : Fin n ↦ i ≤ (r : ℕ)) Finset.univ, m r := by rfl

/-- FFLV Dyck-path upper bound $\sum_{r=i}^{j} m_r$ in type $A_n$. -/
def typeADyckBound (m : Fin n → ℕ) (i j : Fin n) : ℕ := ∑ r ∈ Finset.Icc i j, m r

theorem typeADyckBound_def (m : Fin n → ℕ) (i j : Fin n) :
    typeADyckBound m i j = ∑ r ∈ Finset.Icc i j, m r := by rfl

@[simp] theorem typeADyckBound_zero (i j : Fin n) :
    typeADyckBound (0 : Fin n → ℕ) i j = 0 := by
  simp [typeADyckBound]

@[simp] theorem typeADyckBound_add (m₁ m₂ : Fin n → ℕ) (i j : Fin n) :
    typeADyckBound (m₁ + m₂) i j = typeADyckBound m₁ i j + typeADyckBound m₂ i j := by
  simp [typeADyckBound, Finset.sum_add_distrib]

@[simp] theorem typeADyckBound_single (k i j : Fin n) :
    typeADyckBound (Pi.single k 1) i j = if i ≤ k ∧ k ≤ j then 1 else 0 := by
  simp [typeADyckBound, Pi.single_apply]

/-- Partition coordinates vanish at indices $i \ge n$. -/
theorem typeAPartition_eq_zero_of_ge (m : Fin n → ℕ) {i : ℕ} (hi : n ≤ i) :
    typeAPartition m i = 0 := by
  have hemp : Finset.filter (fun r : Fin n ↦ i ≤ (r : ℕ)) Finset.univ = ∅ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  simp [typeAPartition, hemp]

/-- The partition coordinate sequence $i \mapsto \lambda_i$ is antitone. -/
theorem typeAPartition_antitone (m : Fin n → ℕ) : Antitone (typeAPartition m) := fun _ _ hij ↦
  Finset.sum_le_sum_of_subset fun _ hr ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega

/-- For $i \le j$, the type $A_n$ Dyck-path bound equals $\lambda_i - \lambda_{j+1}$. -/
theorem typeADyckBound_eq_partition_sub (m : Fin n → ℕ) {i j : Fin n} (hij : i ≤ j) :
    typeADyckBound m i j = typeAPartition m i - typeAPartition m (j.1 + 1) := by
  let A := Finset.filter (fun r : Fin n ↦ i.1 ≤ (r : ℕ)) Finset.univ
  let B := Finset.filter (fun r : Fin n ↦ j.1 + 1 ≤ (r : ℕ)) Finset.univ
  have hBA : B ⊆ A := fun _ hr ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega
  have hsdiff : A \ B = Finset.Icc i j := by
    ext r; simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Icc, Fin.le_def]; omega
  have hsum := Finset.sum_sdiff hBA (f := m); rw [hsdiff] at hsum
  change typeADyckBound m i j + typeAPartition m (j.1 + 1) = typeAPartition m i at hsum; omega

/-- Integer lattice points in the type $A_n$ FFLV polytope for weight `m`. -/
def typeAFFLVSet (m : Fin n → ℕ) : Set (TypeAPosRoot n →₀ ℕ) :=
  { s | ∀ (i j : Fin n) (_ : i ≤ j) (p : TypeADyckPath n i j),
      (∑ α ∈ p.roots.toFinset, s α) ≤ typeADyckBound m i j }

theorem mem_typeAFFLVSet_iff {m : Fin n → ℕ} {s : TypeAPosRoot n →₀ ℕ} :
    s ∈ typeAFFLVSet m ↔ ∀ (i j : Fin n) (_ : i ≤ j) (p : TypeADyckPath n i j),
      (∑ α ∈ p.roots.toFinset, s α) ≤ typeADyckBound m i j := Iff.rfl

/-- The zero multi-exponent belongs to `typeAFFLVSet m`. -/
theorem zero_mem_typeAFFLVSet (m : Fin n → ℕ) : (0 : TypeAPosRoot n →₀ ℕ) ∈ typeAFFLVSet m :=
  fun _ _ _ _ ↦ by simp

/-- Pointwise addition of FFLV lattice points adds the corresponding weights. -/
theorem add_mem_typeAFFLVSet {m₁ m₂ : Fin n → ℕ} {a b : TypeAPosRoot n →₀ ℕ}
    (ha : a ∈ typeAFFLVSet m₁) (hb : b ∈ typeAFFLVSet m₂) :
    a + b ∈ typeAFFLVSet (m₁ + m₂) := fun i j hij p ↦ by
  calc ∑ α ∈ p.roots.toFinset, (a + b) α
      = (∑ α ∈ p.roots.toFinset, a α) + ∑ α ∈ p.roots.toFinset, b α := by
          simp [Finsupp.add_apply, Finset.sum_add_distrib]
    _ ≤ typeADyckBound m₁ i j + typeADyckBound m₂ i j := add_le_add (ha i j hij p) (hb i j hij p)
    _ = typeADyckBound (m₁ + m₂) i j := (typeADyckBound_add m₁ m₂ i j).symm

/-- Minimal FFLV inequality violations in type $A_n$. -/
def typeAMinimalViolations (m : Fin n → ℕ) : Set (TypeAPosRoot n →₀ ℕ) :=
  { s | (∃ (i j : Fin n) (_ : i ≤ j) (p : TypeADyckPath n i j),
          IsSupportedOn s p.roots ∧ expDegree s = typeADyckBound m i j + 1) ∧
        ∀ (t : TypeAPosRoot n →₀ ℕ), t ≠ s → t ≤ s →
          ∀ (k l : Fin n) (_ : k ≤ l) (q : TypeADyckPath n k l),
            IsSupportedOn t q.roots → expDegree t ≤ typeADyckBound m k l }

theorem mem_typeAMinimalViolations_iff {m : Fin n → ℕ} {s : TypeAPosRoot n →₀ ℕ} :
    s ∈ typeAMinimalViolations m ↔ (∃ (i j : Fin n) (_ : i ≤ j) (p : TypeADyckPath n i j),
          IsSupportedOn s p.roots ∧ expDegree s = typeADyckBound m i j + 1) ∧
        ∀ (t : TypeAPosRoot n →₀ ℕ), t ≠ s → t ≤ s →
          ∀ (k l : Fin n) (_ : k ≤ l) (q : TypeADyckPath n k l),
            IsSupportedOn t q.roots → expDegree t ≤ typeADyckBound m k l := Iff.rfl

private abbrev TypeAPathIdx (n : ℕ) := Σ r : TypeAPosRoot n, TypeADyckPath n r.1.1 r.1.2

/-- Every minimal violation in type $A_n$ is nonzero. -/
theorem ne_zero_of_mem_typeAMinimalViolations {m : Fin n → ℕ} {s : TypeAPosRoot n →₀ ℕ}
    (hs : s ∈ typeAMinimalViolations m) : s ≠ 0 := by
  obtain ⟨i, j, hij, p, hsupp, hdeg⟩ := hs.1
  exact min_viol_ne_zero (ι := TypeAPathIdx n) (rootsOf := fun d ↦ d.2.roots)
    (boundOf := fun d ↦ typeADyckBound m d.1.1.1 d.1.1.2) ⟨⟨⟨(i, j), hij⟩, p⟩, hsupp, hdeg⟩

/-- Every multi-exponent outside `typeAFFLVSet m` dominates a minimal violation. -/
theorem exists_mem_typeAMinimalViolations_le {m : Fin n → ℕ} {s : TypeAPosRoot n →₀ ℕ}
    (hs : s ∉ typeAFFLVSet m) : ∃ t ∈ typeAMinimalViolations m, t ≤ s := by
  obtain ⟨t, hts, ⟨⟨⟨⟨i, j⟩, hij⟩, p⟩, hsupp, hdeg⟩, hmin⟩ :=
    exists_minimal_violation (fun d : TypeAPathIdx n ↦ d.2.roots)
      (fun d ↦ typeADyckBound m d.1.1.1 d.1.1.2)
      (fun hall ↦ hs fun i j hij p ↦ hall ⟨⟨(i, j), hij⟩, p⟩)
  exact ⟨t, ⟨⟨i, j, hij, p, hsupp, hdeg⟩, fun u hne hut k l hkl q huq ↦
    hmin u hne hut ⟨⟨(k, l), hkl⟩, q⟩ huq⟩, hts⟩

/-- Distinct minimal violations in type $A_n$ are incomparable componentwise. -/
theorem not_le_of_mem_typeAMinimalViolations_of_ne {m : Fin n → ℕ} {s t : TypeAPosRoot n →₀ ℕ}
    (hs : s ∈ typeAMinimalViolations m) (ht : t ∈ typeAMinimalViolations m) (hne : s ≠ t) :
    ¬ (s ≤ t) := by
  obtain ⟨i, j, hij, p, hsupp, hdeg⟩ := hs.1
  exact min_viol_not_le (ι := TypeAPathIdx n) (rootsOf := fun d ↦ d.2.roots)
    (boundOf := fun d ↦ typeADyckBound m d.1.1.1 d.1.1.2) ⟨⟨⟨(i, j), hij⟩, p⟩, hsupp, hdeg⟩
    (fun u hu hut ⟨⟨⟨k, l⟩, hkl⟩, q⟩ huq ↦ ht.2 u hu hut k l hkl q huq) hne

/-- For any weight `m` and index `i`, the simple-root power `(m i + 1) • e_{\alpha_i}` is a
minimal FFLV violation in type $A_n$. -/
theorem smul_single_typeASimpleRoot_mem_typeAMinimalViolations (m : Fin n → ℕ) (i : Fin n) :
    (m i + 1) • Finsupp.single (typeASimpleRoot i) 1 ∈ typeAMinimalViolations m := by
  let α₀ := typeASimpleRoot i
  have hs_eq : (m i + 1) • Finsupp.single α₀ (1 : ℕ) = Finsupp.single α₀ (m i + 1) := by
    ext x; simp [Finsupp.single_apply]
  change (m i + 1) • Finsupp.single α₀ 1 ∈ typeAMinimalViolations m
  rw [hs_eq]
  refine ⟨⟨i, i, le_rfl, TypeADyckPath.canonical le_rfl,
      (isSupportedOn_def _ _).mpr fun x hx ↦ ?_, ?_⟩,
    fun t hne hts k l hkl q htq ↦ ?_⟩
  · simp only [TypeADyckPath.canonical_roots, ↓reduceIte, List.mem_singleton]
    by_contra hne'; exact hx (Finsupp.single_eq_of_ne hne')
  · simp [typeADyckBound_def]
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
      simp only [α₀, typeASimpleRoot_fst, typeASimpleRoot_snd] at hmem
      have hmi : m i ≤ typeADyckBound m k l := by
        rw [typeADyckBound_def]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr hmem)
      omega

/-- Minimal left endpoint $\min \{ i \mid s_{\alpha_{i,j}} \ne 0 \}$ of a nonzero `s`. -/
def typeAMinLeft (s : TypeAPosRoot n →₀ ℕ) (hs : s ≠ 0) : Fin n :=
  s.support.inf' (Finsupp.support_nonempty_iff.mpr hs) fun α ↦ α.1.1

/-- Maximal right endpoint $\max \{ j \mid s_{\alpha_{i,j}} \ne 0 \}$ of a nonzero `s`. -/
def typeAMinRight (s : TypeAPosRoot n →₀ ℕ) (hs : s ≠ 0) : Fin n :=
  s.support.sup' (Finsupp.support_nonempty_iff.mpr hs) fun α ↦ α.1.2

theorem typeAMinLeft_def (s : TypeAPosRoot n →₀ ℕ) (hs : s ≠ 0) :
    typeAMinLeft s hs =
      s.support.inf' (Finsupp.support_nonempty_iff.mpr hs) fun α ↦ α.1.1 := by rfl

theorem typeAMinRight_def (s : TypeAPosRoot n →₀ ℕ) (hs : s ≠ 0) :
    typeAMinRight s hs =
      s.support.sup' (Finsupp.support_nonempty_iff.mpr hs) fun α ↦ α.1.2 := by rfl

/-- `typeAMinLeft s hs` bounds the left index of every root in `s.support` from below. -/
theorem typeAMinLeft_le {s : TypeAPosRoot n →₀ ℕ} (hs : s ≠ 0) {α : TypeAPosRoot n}
    (hα : α ∈ s.support) : typeAMinLeft s hs ≤ α.1.1 :=
  Finset.inf'_le (f := fun β : TypeAPosRoot n ↦ β.1.1) hα

/-- `typeAMinRight s hs` bounds the right index of every root in `s.support` from above. -/
theorem le_typeAMinRight {s : TypeAPosRoot n →₀ ℕ} (hs : s ≠ 0) {α : TypeAPosRoot n}
    (hα : α ∈ s.support) : α.1.2 ≤ typeAMinRight s hs :=
  Finset.le_sup' (f := fun β : TypeAPosRoot n ↦ β.1.2) hα

theorem le_typeAMinLeft_iff {s : TypeAPosRoot n →₀ ℕ} (hs : s ≠ 0) {i : Fin n} :
    i ≤ typeAMinLeft s hs ↔ ∀ α ∈ s.support, i ≤ α.1.1 := Finset.le_inf'_iff _ _

theorem typeAMinRight_le_iff {s : TypeAPosRoot n →₀ ℕ} (hs : s ≠ 0) {j : Fin n} :
    typeAMinRight s hs ≤ j ↔ ∀ α ∈ s.support, α.1.2 ≤ j := Finset.sup'_le_iff _ _

/-- For any nonzero multi-exponent `s`, `typeAMinLeft s hs ≤ typeAMinRight s hs`. -/
theorem typeAMinLeft_le_typeAMinRight {s : TypeAPosRoot n →₀ ℕ} (hs : s ≠ 0) :
    typeAMinLeft s hs ≤ typeAMinRight s hs := by
  obtain ⟨α, hα⟩ := Finsupp.support_nonempty_iff.mpr hs
  exact ((typeAMinLeft_le hs hα).trans α.2).trans (le_typeAMinRight hs hα)

/-- Every minimal violation in type $A_n$ is witnessed by a Dyck path on its canonical minimal
enclosing interval `[typeAMinLeft s hs, typeAMinRight s hs]`. -/
theorem exists_canonical_path_of_mem_typeAMinimalViolations {m : Fin n → ℕ}
    {s : TypeAPosRoot n →₀ ℕ} (hs_min : s ∈ typeAMinimalViolations m) :
    let hs := ne_zero_of_mem_typeAMinimalViolations hs_min
    ∃ p : TypeADyckPath n (typeAMinLeft s hs) (typeAMinRight s hs), IsSupportedOn s p.roots ∧
      expDegree s = typeADyckBound m (typeAMinLeft s hs) (typeAMinRight s hs) + 1 := by
  intro hs; obtain ⟨i, j, hij, p, hsupp, hdeg⟩ := hs_min.1
  have hsupp_mem := (isSupportedOn_def _ _).mp hsupp
  have hi₀j₀ := typeAMinLeft_le_typeAMinRight hs
  obtain ⟨M, hh, hl, hp, hsub⟩ := exists_chain_list_between
    (chain_of_pairwise_lt p.strictlyIncreasing fun α hα ↦
      hsupp_mem α (Finsupp.mem_support_iff.mp hα))
    (typeASimpleRoot_le_iff.mpr hi₀j₀)
    (fun α hα ↦ ⟨typeAMinLeft_le hs hα, (typeAMinLeft_le hs hα).trans α.2⟩)
    (fun α hα ↦ ⟨α.2.trans (le_typeAMinRight hs hα), le_typeAMinRight hs hα⟩)
  let p₀ : TypeADyckPath n (typeAMinLeft s hs) (typeAMinRight s hs) := ⟨M, hh, hl, hp⟩
  have hsupp₀ : IsSupportedOn s p₀.roots :=
    (isSupportedOn_def _ _).mpr fun α hα ↦ hsub α (Finsupp.mem_support_iff.mpr hα)
  have hii₀ : i ≤ typeAMinLeft s hs := (le_typeAMinLeft_iff hs).mpr fun α hα ↦
    (p.mem_bounds (hsupp_mem α (Finsupp.mem_support_iff.mp hα))).1
  have hj₀j : typeAMinRight s hs ≤ j := (typeAMinRight_le_iff hs).mpr fun α hα ↦
    (p.mem_bounds (hsupp_mem α (Finsupp.mem_support_iff.mp hα))).2
  have hble : typeADyckBound m (typeAMinLeft s hs) (typeAMinRight s hs) ≤ typeADyckBound m i j :=
    Finset.sum_le_sum_of_subset fun r hr ↦ Finset.mem_Icc.mpr
      ⟨hii₀.trans (Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans hj₀j⟩
  refine ⟨p₀, hsupp₀, min_viol_eq_of_le (ι := TypeAPathIdx n)
    (rootsOf := fun d ↦ d.2.roots) (boundOf := fun d ↦ typeADyckBound m d.1.1.1 d.1.1.2)
    hs (p₀ := ⟨⟨(typeAMinLeft s hs, typeAMinRight s hs), hi₀j₀⟩, p₀⟩) hsupp₀
    (fun u hu hut ⟨⟨⟨k, l⟩, hkl⟩, q⟩ huq ↦ hs_min.2 u hu hut k l hkl q huq) (by dsimp; omega)⟩

/-- For a strictly dominant weight `∀ r, 0 < m r`, every witnessing Dyck path of a type $A_n$
minimal violation has endpoints equal to the canonical minimal enclosing interval. -/
theorem eq_canonical_endpoints_of_mem_typeAMinimalViolations {m : Fin n → ℕ}
    (hm : ∀ r, 0 < m r) {s : TypeAPosRoot n →₀ ℕ} (hs_min : s ∈ typeAMinimalViolations m)
    {i j : Fin n} (p : TypeADyckPath n i j)
    (hsupp : IsSupportedOn s p.roots) (hdeg : expDegree s = typeADyckBound m i j + 1) :
    let hs := ne_zero_of_mem_typeAMinimalViolations hs_min
    i = typeAMinLeft s hs ∧ j = typeAMinRight s hs := by
  intro hs; obtain ⟨_, _, hdeg₀⟩ := exists_canonical_path_of_mem_typeAMinimalViolations hs_min
  have hsupp_mem := (isSupportedOn_def _ _).mp hsupp
  have hii₀ : i ≤ typeAMinLeft s hs := (le_typeAMinLeft_iff hs).mpr fun α hα ↦
    (p.mem_bounds (hsupp_mem α (Finsupp.mem_support_iff.mp hα))).1
  have hj₀j : typeAMinRight s hs ≤ j := (typeAMinRight_le_iff hs).mpr fun α hα ↦
    (p.mem_bounds (hsupp_mem α (Finsupp.mem_support_iff.mp hα))).2
  have hsub : Finset.Icc (typeAMinLeft s hs) (typeAMinRight s hs) ⊆ Finset.Icc i j := fun _ hr ↦
    Finset.mem_Icc.mpr ⟨hii₀.trans (Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans hj₀j⟩
  have hsdiff : ∑ r ∈ Finset.Icc i j \ Finset.Icc (typeAMinLeft s hs) (typeAMinRight s hs),
      m r = 0 := by
    have hsum := Finset.sum_sdiff hsub (f := m)
    change (∑ r ∈ Finset.Icc i j \ Finset.Icc (typeAMinLeft s hs) (typeAMinRight s hs), m r) +
      typeADyckBound m (typeAMinLeft s hs) (typeAMinRight s hs) = typeADyckBound m i j at hsum
    omega
  have hmem : ∀ r ∈ Finset.Icc i j, r ∈ Finset.Icc (typeAMinLeft s hs) (typeAMinRight s hs) := by
    intro r hr; by_contra hnot
    have := hm r; have := hsdiff ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_sdiff.mpr ⟨hr, hnot⟩); omega
  have hi_mem := Finset.mem_Icc.mp (hmem i (Finset.mem_Icc.mpr ⟨le_rfl, p.le_endpoints⟩))
  have hj_mem := Finset.mem_Icc.mp (hmem j (Finset.mem_Icc.mpr ⟨p.le_endpoints, le_rfl⟩))
  exact ⟨le_antisymm hii₀ hi_mem.1, le_antisymm hj_mem.2 hj₀j⟩

private lemma sum_le_typeADyckBound_of_chain {m : Fin n → ℕ} {s : TypeAPosRoot n →₀ ℕ}
    (hs : s ∈ typeAFFLVSet m) {i j : Fin n} (hij : i ≤ j) {C : Finset (TypeAPosRoot n)}
    (hC : ∀ γ ∈ C, i ≤ γ.1.1 ∧ γ.1.2 ≤ j) (hch : ∀ γ₁ ∈ C, ∀ γ₂ ∈ C, γ₁ ≤ γ₂ ∨ γ₂ ≤ γ₁) :
    (∑ γ ∈ C, s γ) ≤ typeADyckBound m i j := by
  obtain ⟨M, hh, hl, hp, hsub⟩ := exists_chain_list_between hch (typeASimpleRoot_le_iff.mpr hij)
    (fun γ hγ ↦ ⟨(hC γ hγ).1, (hC γ hγ).1.trans γ.2⟩)
    (fun γ hγ ↦ ⟨γ.2.trans (hC γ hγ).2, (hC γ hγ).2⟩)
  exact (Finset.sum_le_sum_of_subset (f := fun γ ↦ s γ)
    (fun γ hγ ↦ List.mem_toFinset.mpr (hsub γ hγ))).trans (hs _ _ hij ⟨M, hh, hl, hp⟩)

/-- Characterization of `typeAFFLVSet (Pi.single k 1)`: `{0, 1}`-valued multi-exponents
supported on an antichain of roots containing $\alpha_k$. -/
theorem typeAFFLVSet_fundamental_iff (k : Fin n) (s : TypeAPosRoot n →₀ ℕ) :
    s ∈ typeAFFLVSet (Pi.single k 1) ↔
      (∀ α, s α ≤ 1) ∧ (∀ α ∈ s.support, α.1.1 ≤ k ∧ k ≤ α.1.2) ∧
      (∀ α ∈ s.support, ∀ β ∈ s.support, ¬ (α < β)) :=
  fundamental_iff_of_bounds (fun α : TypeAPosRoot n ↦ α.1.1 ≤ k ∧ k ≤ α.1.2)
    (fun {t} ht α ↦ by
      have hle := sum_le_typeADyckBound_of_chain ht α.2 (C := {α}) (by simp) (by simp)
      simp only [Finset.sum_singleton, typeADyckBound_single] at hle
      split_ifs at hle with hk
      · exact ⟨hle, fun _ ↦ hk⟩
      · exact ⟨by omega, fun hne ↦ absurd (Nat.eq_zero_of_le_zero hle) hne⟩)
    (fun {t} ht {x y} hx hy hlt ↦ by
      have hsum := sum_le_typeADyckBound_of_chain ht (hlt.le.1.trans y.2) (C := {x, y})
        (by simp [hlt.le.1, hlt.le.2]) (by simp [hlt.le])
      rw [Finset.sum_pair hlt.ne, typeADyckBound_single] at hsum; split_ifs at hsum <;> omega)
    (fun {t} h01 hsupp hanti i j hij p ↦ by
      rw [typeADyckBound_single]
      rcases chain_antichain_sum p.strictlyIncreasing hanti with h0 | ⟨α, hαp, hαs, hsum⟩
      · rw [h0]; exact Nat.zero_le _
      · rw [hsum]; have hb := p.mem_bounds hαp; have hk := hsupp α hαs
        simp [hb.1.trans hk.1, hk.2.trans hb.2, h01 α]) s

/-- Minkowski sum decomposition for adding $\omega_k$ in type $A_n$. -/
theorem typeAFFLVSet_minkowski_add_single (m : Fin n → ℕ) (k : Fin n)
    {s : TypeAPosRoot n →₀ ℕ} (hs : s ∈ typeAFFLVSet (m + Pi.single k 1)) :
    ∃ a ∈ typeAFFLVSet (Pi.single k 1), ∃ b ∈ typeAFFLVSet m, a + b = s := by
  classical
  obtain ⟨a, ha01, haRk, haAnti, ha_le, hstep⟩ := exists_antichain_minkowski_step
    (fun α : TypeAPosRoot n ↦ α.1.1) (fun α ↦ α.1.1 ≤ k ∧ k ≤ α.1.2) m k s
    (fun _ _ h ↦ ((typeAPosRoot_le_iff _ _).mp h).1) (fun _ h ↦ h.1)
    (fun hle hγ hβ ↦ ⟨hβ, hγ.2.trans ((typeAPosRoot_le_iff _ _).mp hle).2⟩)
    (fun {i C} hC hch ↦ prefix_bound_of_lt_k (fun γ : TypeAPosRoot n ↦ γ.1.1.1) (fun γ ↦ γ.1.2.1)
      (fun γ ↦ γ.2) k m s
      (fun γ hγ ↦ ⟨(hC γ hγ).1, lt_of_not_ge fun hk ↦ (hC γ hγ).2.2 ⟨(hC γ hγ).2.1, hk⟩⟩)
      (fun hk hik' ↦ by
        have hle := sum_le_typeADyckBound_of_chain hs hik' (fun γ hγ ↦ by
          have hlt : γ.1.2 < k := lt_of_not_ge fun hk' ↦ (hC γ hγ).2.2 ⟨(hC γ hγ).2.1, hk'⟩
          exact ⟨(hC γ hγ).1, by change γ.1.2.1 ≤ k.1 - 1; omega⟩) hch
        simpa [typeADyckBound_def] using hle))
  refine ⟨a, (typeAFFLVSet_fundamental_iff k a).mpr ⟨ha01, haRk, haAnti⟩,
    s - a, ?_, add_tsub_cancel_of_le ha_le⟩
  intro i j hij p; let P := p.roots.toFinset
  have hPbound : (∑ x ∈ P, s x) ≤ typeADyckBound m i j + (if i ≤ k ∧ k ≤ j then 1 else 0) := by
    simpa [P, typeADyckBound_add, typeADyckBound_single] using hs i j hij p
  by_cases hikj : i ≤ k ∧ k ≤ j
  · have hPbound' : ∑ x ∈ P, s x ≤ typeADyckBound m i j + 1 := by
      simpa [hikj.1, hikj.2] using hPbound
    have hPch := chain_of_pairwise_lt p.strictlyIncreasing (S := P) fun _ ↦ List.mem_toFinset.mp
    have hdecomp : typeADyckBound m i j =
        (∑ r ∈ Finset.Ico i k, m r) + m k + ∑ r ∈ Finset.Ioc k j, m r := by
      rw [typeADyckBound_def]; exact sum_Icc_eq_Ico_add_add_Ioc m hikj.1 hikj.2
    rw [hdecomp] at hPbound' ⊢
    refine hstep i (Finset.Ioc k j) P hikj.1 hPch
      (fun x hx ↦ (p.mem_bounds (List.mem_toFinset.mp hx)).1) (by omega) ?_ ?_
    · intro P₂ hsub hgt; by_cases hne2 : P₂.Nonempty
      · obtain ⟨γ₀, hγ₀⟩ := hne2
        have hgt₀ := hgt γ₀ hγ₀; have hleγ := (p.mem_bounds (List.mem_toFinset.mp (hsub hγ₀))).2
        have hlt_n : k.1 + 1 < n := by have := γ₀.2; have := j.2; omega
        have hle := sum_le_typeADyckBound_of_chain hs
          (show (⟨k.1 + 1, hlt_n⟩ : Fin n) ≤ j by have := γ₀.2; change k.1 + 1 ≤ j.1; omega)
          (fun x hx ↦ ⟨by have := hgt x hx; change k.1 + 1 ≤ x.1.1.1; omega,
            (p.mem_bounds (List.mem_toFinset.mp (hsub hx))).2⟩)
          fun x hx y hy ↦ hPch x (hsub hx) y (hsub hy)
        have hnot : ¬ ((⟨k.1 + 1, hlt_n⟩ : Fin n) ≤ k ∧ k ≤ j) := fun ⟨h, _⟩ ↦ by
          change k.1 + 1 ≤ k.1 at h; omega
        rw [typeADyckBound_add, typeADyckBound_single, typeADyckBound_def,
          finset_Icc_succ_eq_Ioc k j hlt_n] at hle
        simp only [hnot, ↓reduceIte, add_zero] at hle; exact hle
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne2, Finset.sum_empty]; exact Nat.zero_le _
    · intro i' C' P₂ γ β hi'γ hγRk hC' hC'ch hβP hγltβ hsub hge
      obtain ⟨hdisj, hDch⟩ := chain_union_of_lt (P := P₂) hγltβ (fun x hx ↦ (hC' x hx).2) hC'ch
        (fun x hx y hy ↦ hPch x (hsub hx) y (hsub hy)) hge
      have hi'k : i' ≤ k := hi'γ.trans hγRk.1
      have hβj : β.1.2 ≤ j := (p.mem_bounds (List.mem_toFinset.mp hβP)).2
      have hle := sum_le_typeADyckBound_of_chain hs (hi'k.trans hikj.2) (C := C' ∪ P₂)
        (fun z hz ↦ (Finset.mem_union.mp hz).elim
          (fun hz ↦ ⟨(hC' z hz).1, ((hC' z hz).2.2.trans hγltβ.le.2).trans hβj⟩)
          (fun hz ↦ ⟨(hi'γ.trans hγltβ.le.1).trans (hge z hz).1,
            (p.mem_bounds (List.mem_toFinset.mp (hsub hz))).2⟩)) hDch
      rw [Finset.sum_union hdisj, typeADyckBound_add, typeADyckBound_single, typeADyckBound_def,
        sum_Icc_eq_Ico_add_add_Ioc m hi'k hikj.2] at hle
      simp only [hi'k, hikj.2, and_self, ↓reduceIte] at hle; omega
  · have hPbound' : ∑ x ∈ P, s x ≤ typeADyckBound m i j := by simpa [hikj] using hPbound
    exact (Finset.sum_le_sum fun x _ ↦ Nat.sub_le (s x) (a x)).trans hPbound'

/-- General Minkowski sum property for the type $A_n$ FFLV polytope. -/
theorem typeAFFLVSet_minkowski {m₁ m₂ : Fin n → ℕ} {s : TypeAPosRoot n →₀ ℕ}
    (hs : s ∈ typeAFFLVSet (m₁ + m₂)) :
    ∃ a ∈ typeAFFLVSet m₁, ∃ b ∈ typeAFFLVSet m₂, a + b = s :=
  minkowski_of_add_single typeAFFLVSet (zero_mem_typeAFFLVSet 0)
    add_mem_typeAFFLVSet (fun m k _ h ↦ typeAFFLVSet_minkowski_add_single m k h) hs

end TypeA

end Papers.arxiv_2401_01634
