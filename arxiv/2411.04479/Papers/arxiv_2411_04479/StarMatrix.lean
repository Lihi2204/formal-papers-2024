module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Tarannikov, "On the number of
   partitions of the hypercube ${\bf Z}_q^n$ into large subcubes", arXiv:2411.04479,
   https://arxiv.org/abs/2411.04479, DOI: https://doi.org/10.33048/semi.2024.21.096. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
# Star Matrices of Hypercube Partitions and Column/Pairwise-Sum Invariants

This module develops the foundational definitions and Section 2 structural lemmas for partitions
of the $q$-ary hypercube $\mathbf{Z}_q^n$ into large subcubes, following Yuriy Tarannikov's
preprint `arXiv:2411.04479`:

1. **Star patterns and subcubes**: `StarPattern q n` (`Fin n → Option (Fin q)`), fixed/free
   coordinate counts (`fixedCount`, `freeCount`), the vertex set `subcubeFinset p`, its exact
   cardinality $q^{n - \mathrm{fixedCount}(p)}$, injectivity of `subcubeFinset` for $q \ge 2$,
   and characterizations of fixed coordinates and subcube disjointness.
2. **Subcube partitions and counting functions**: codimension-$m$ and codimension-$\le m$ subcubes
   (`IsSubcubeOfCodim`, `IsSubcubeOfCodimLe`), partitions (`IsSubcubePartition`,
   `IsSubcubePartitionLe`), Agievich-primitivity (`IsAPrimitivePartition`), exact partition size
   $q^m$ (and $\le q^m$ for codimension $\le m$), and the enumerative functions
   `cCoord`, `cCoordStar`, `cCoordLe`, `cCoordLeStar`, and `nCoord`.
3. **Star matrices and the partition bridge**: `StarMatrix q r n`, `rowSet`, column supports and
   sizes (`colSupp`, `colSize`), column overlaps (`colOverlap`, `colOverlapSize`), column insertion
   (`IsInsertedInto`), partition matrices (`IsPartitionMatrix`, `IsEquidimPartitionMatrix`,
   `IsAPrimitiveMatrix`), row/column permutation invariance, and the exact $(q^m)!$-to-1 fiber
   correspondence between equidimension partition matrices and unordered subcube partitions.
4. **Section 2 structural lemmas**:
   - Pairwise row separation (`exists_ne_some_of_ne_row`).
   - Equal column symbol multiplicities (`card_col_eq_some_const`, `colSize_eq_mul_card_eq_some`,
     `dvd_colSize`, `le_colSize_of_isAPrimitive`, and `sum_pow_freeCount_eq_const`).
   - Equal pairwise modular-sum multiplicities (`card_add_perm_const`, `dvd_colOverlapSize`,
     and `sum_pow_freeCount_add_perm_eq_const`).

## Main declarations

- `Papers.arxiv_2411_04479.StarPattern`, `Papers.arxiv_2411_04479.fixedCount`,
  `Papers.arxiv_2411_04479.freeCount`, `Papers.arxiv_2411_04479.subcubeFinset`.
- `Papers.arxiv_2411_04479.IsSubcubeOfCodim`, `Papers.arxiv_2411_04479.IsSubcubeOfCodimLe`,
  `Papers.arxiv_2411_04479.IsSubcubePartition`,
  `Papers.arxiv_2411_04479.IsSubcubePartitionLe`,
  `Papers.arxiv_2411_04479.IsAPrimitivePartition`.
- `Papers.arxiv_2411_04479.cCoord`, `Papers.arxiv_2411_04479.cCoordStar`,
  `Papers.arxiv_2411_04479.cCoordLe`, `Papers.arxiv_2411_04479.cCoordLeStar`,
  `Papers.arxiv_2411_04479.nCoord`.
- `Papers.arxiv_2411_04479.StarMatrix`, `Papers.arxiv_2411_04479.rowSet`,
  `Papers.arxiv_2411_04479.colSupp`, `Papers.arxiv_2411_04479.colSize`,
  `Papers.arxiv_2411_04479.colOverlap`, `Papers.arxiv_2411_04479.colOverlapSize`,
  `Papers.arxiv_2411_04479.IsInsertedInto`, `Papers.arxiv_2411_04479.IsPartitionMatrix`,
  `Papers.arxiv_2411_04479.IsEquidimPartitionMatrix`,
  `Papers.arxiv_2411_04479.IsAPrimitiveMatrix`.
- `Papers.arxiv_2411_04479.exists_ne_some_of_ne_row`,
  `Papers.arxiv_2411_04479.card_col_eq_some_const`,
  `Papers.arxiv_2411_04479.card_add_perm_const`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.04479`):
- Section 1 (pp. 1–2): `IsSubcubeOfCodim`, `IsSubcubePartition`, `IsAPrimitivePartition`,
  `cCoord`, `cCoordStar`, `nCoord`.
- Section 2 (pp. 3–4): `StarPattern`, `subcubeFinset`, `StarMatrix`, `rowSet`, `colSupp`,
  `colSize`, `colOverlap`, `colOverlapSize`, `IsInsertedInto`, `IsPartitionMatrix`,
  `IsEquidimPartitionMatrix`, `IsAPrimitiveMatrix`, `exists_ne_some_of_ne_row`,
  `card_col_eq_some_const`, `card_add_perm_const`.
- Section 7 (Corollary 3): `IsSubcubeOfCodimLe`, `IsSubcubePartitionLe`, `cCoordLe`,
  `cCoordLeStar`.

## Formalization Notes

None. (In `exists_ne_some_of_ne_row`, we state explicitly the standard nonemptiness hypothesis
$q \ge 1$ from the standing convention $q \ge 2$, since for $q = 0$ and $n \ge 1$ the ambient
hypercube $\mathbf{Z}_0^n$ is empty.)
-/

@[expose] public section

namespace Papers.arxiv_2411_04479

/-! ### Star Patterns and Subcubes -/

section StarPatterns

/-- A star pattern of length `n` over an alphabet of size `q`, where `none` represents `*`
(a free coordinate) and `some a` represents a fixed coordinate `a : Fin q`. -/
abbrev StarPattern (q n : ℕ) := Fin n → Option (Fin q)

/-- The number of fixed (non-star) coordinates in a star pattern `p`. -/
def fixedCount {q n : ℕ} (p : StarPattern q n) : ℕ :=
  (Finset.univ.filter fun j ↦ (p j).isSome).card

lemma fixedCount_def {q n : ℕ} (p : StarPattern q n) :
    fixedCount p = (Finset.univ.filter fun j ↦ (p j).isSome).card := rfl

lemma fixedCount_le {q n : ℕ} (p : StarPattern q n) : fixedCount p ≤ n := by
  simpa [fixedCount_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j ↦ (p j).isSome)

@[simp]
lemma fixedCount_const_none (q n : ℕ) :
    fixedCount (fun _ : Fin n ↦ (none : Option (Fin q))) = 0 := by
  simp [fixedCount_def]

lemma fixedCount_update_some_of_none {q n : ℕ} {p : StarPattern q n} {j : Fin n}
    (hj : p j = none) (a : Fin q) :
    fixedCount (Function.update p j (some a)) = fixedCount p + 1 := by
  classical
  have hdisj : j ∉ Finset.univ.filter (fun k ↦ (p k).isSome) := by simp [hj]
  have hEq : Finset.univ.filter (fun k ↦ (Function.update p j (some a) k).isSome) =
      insert j (Finset.univ.filter fun k ↦ (p k).isSome) := by
    ext k; by_cases hk : k = j <;> simp [hk, Function.update_of_ne]
  rw [fixedCount_def, hEq, Finset.card_insert_of_notMem hdisj, fixedCount_def]

lemma fixedCount_update_none_of_some {q n : ℕ} {p : StarPattern q n} {j : Fin n}
    (hj : (p j).isSome) :
    fixedCount (Function.update p j none) + 1 = fixedCount p := by
  classical
  have hEq : Finset.univ.filter (fun k ↦ (p k).isSome) =
      insert j (Finset.univ.filter fun k ↦ (Function.update p j none k).isSome) := by
    ext k; by_cases hk : k = j <;> simp [hk, hj, Function.update_of_ne]
  have hnot : j ∉ Finset.univ.filter (fun k ↦ (Function.update p j none k).isSome) := by simp
  rw [fixedCount_def, fixedCount_def, hEq, Finset.card_insert_of_notMem hnot, add_comm]

lemma fixedCount_comp_equiv {q n n' : ℕ} (p : StarPattern q n) (e : Fin n' ≃ Fin n) :
    fixedCount (p ∘ e) = fixedCount p := by
  rw [fixedCount_def, fixedCount_def]
  refine Finset.card_bij (fun j _ ↦ e j) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro j hj; simpa [Function.comp_apply] using hj
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨e.symm k, by simp [hk], e.apply_symm_apply k⟩

/-- The number of free (`*`) coordinates in a star pattern `p`. -/
def freeCount {q n : ℕ} (p : StarPattern q n) : ℕ :=
  n - fixedCount p

lemma freeCount_def {q n : ℕ} (p : StarPattern q n) : freeCount p = n - fixedCount p := rfl

lemma fixedCount_add_freeCount {q n : ℕ} (p : StarPattern q n) :
    fixedCount p + freeCount p = n := by
  rw [freeCount_def]; exact Nat.add_sub_of_le (fixedCount_le p)

lemma freeCount_le {q n : ℕ} (p : StarPattern q n) : freeCount p ≤ n := by
  rw [freeCount_def]; exact Nat.sub_le n (fixedCount p)

lemma freeCount_eq_card_isNone {q n : ℕ} (p : StarPattern q n) :
    freeCount p = (Finset.univ.filter fun j ↦ (p j).isNone).card := by
  have hsum : (Finset.univ.filter fun j ↦ (p j).isSome).card +
      (Finset.univ.filter fun j ↦ ¬ (p j).isSome).card = n := by
    simpa using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun j ↦ (p j).isSome)
  have hneg : (Finset.univ.filter fun j ↦ ¬ (p j).isSome) =
      Finset.univ.filter fun j ↦ (p j).isNone := by ext j; cases p j <;> simp
  rw [← fixedCount_def, hneg] at hsum; rw [freeCount_def]; omega

/-- The subcube of $\mathbf{Z}_q^n$ (`Fin n → Fin q`) specified by the star pattern `p`. -/
def subcubeFinset {q n : ℕ} (p : StarPattern q n) : Finset (Fin n → Fin q) :=
  Finset.univ.filter fun v ↦ ∀ j a, p j = some a → v j = a

lemma subcubeFinset_def {q n : ℕ} (p : StarPattern q n) :
    subcubeFinset p = Finset.univ.filter fun v ↦ ∀ j a, p j = some a → v j = a := rfl

@[simp, grind =]
lemma mem_subcubeFinset_iff {q n : ℕ} {p : StarPattern q n} {v : Fin n → Fin q} :
    v ∈ subcubeFinset p ↔ ∀ j a, p j = some a → v j = a := by
  simp [subcubeFinset_def]

lemma eq_of_mem_subcubeFinset_of_eq_some {q n : ℕ} {p : StarPattern q n} {v : Fin n → Fin q}
    (hv : v ∈ subcubeFinset p) {j : Fin n} {a : Fin q} (hja : p j = some a) : v j = a :=
  mem_subcubeFinset_iff.mp hv j a hja

lemma mem_subcubeFinset_update_iff_of_none {q n : ℕ} {p : StarPattern q n} {j : Fin n}
    (hj : p j = none) (a : Fin q) (v : Fin n → Fin q) :
    v ∈ subcubeFinset (Function.update p j (some a)) ↔ v ∈ subcubeFinset p ∧ v j = a := by
  simp only [mem_subcubeFinset_iff]
  constructor
  · intro hv
    refine ⟨fun k b hkb ↦ ?_, hv j a (by simp)⟩
    have hne : k ≠ j := by rintro rfl; simp [hj] at hkb
    exact hv k b (by simpa [Function.update_of_ne hne] using hkb)
  · rintro ⟨hv, hvj⟩ k b hkb
    by_cases hk : k = j
    · subst hk; simp only [Function.update_self, Option.some.injEq] at hkb; exact hkb ▸ hvj
    · rw [Function.update_of_ne hk] at hkb; exact hv k b hkb

@[simp]
lemma subcubeFinset_const_none (q n : ℕ) :
    subcubeFinset (fun _ : Fin n ↦ (none : Option (Fin q))) = Finset.univ := by ext v; simp

lemma nonempty_subcubeFinset {q n : ℕ} (hq : 1 ≤ q) (p : StarPattern q n) :
    (subcubeFinset p).Nonempty :=
  ⟨fun j ↦ (p j).getD ⟨0, hq⟩, mem_subcubeFinset_iff.mpr fun j a hja ↦ by simp [hja]⟩

lemma exists_mem_subcubeFinset_update {q n : ℕ} (hq : 1 ≤ q) (p : StarPattern q n)
    {j : Fin n} (hj : p j = none) (c : Fin q) :
    ∃ v ∈ subcubeFinset p, v j = c := by
  refine ⟨Function.update (fun k ↦ (p k).getD ⟨0, hq⟩) j c, ?_, Function.update_self _ _ _⟩
  rw [mem_subcubeFinset_iff]; intro k a hka
  have hne : k ≠ j := by rintro rfl; simp [hj] at hka
  simp [Function.update_of_ne hne, hka]

/-- Exact cardinality of a subcube: `|(subcubeFinset p)| = q ^ (n - fixedCount p)`. -/
lemma card_subcubeFinset {q n : ℕ} (p : StarPattern q n) :
    (subcubeFinset p).card = q ^ (n - fixedCount p) := by
  let e : { v : Fin n → Fin q // v ∈ subcubeFinset p } ≃
      ({ j : Fin n // p j = none } → Fin q) :=
    { toFun := fun v j ↦ v.1 j.1
      invFun := fun w ↦
        ⟨fun j ↦ if h : p j = none then w ⟨j, h⟩
          else (p j).get (Option.isSome_iff_ne_none.mpr h), by
          rw [mem_subcubeFinset_iff]
          intro j a hja
          split_ifs with h <;> simp [hja] at h ⊢⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (funext fun j ↦ by
        dsimp only
        split_ifs with h
        · rfl
        · obtain ⟨a, hp⟩ := Option.ne_none_iff_exists'.mp h
          simp only [hp, Option.get_some]
          exact (eq_of_mem_subcubeFinset_of_eq_some hv hp).symm)
      right_inv := fun w ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj] }
  have hcardSub : Fintype.card { j : Fin n // p j = none } = n - fixedCount p := by
    rw [Fintype.card_subtype, ← freeCount_def, freeCount_eq_card_isNone]
    congr 1; ext j; cases p j <;> simp
  calc
    (subcubeFinset p).card
        = Fintype.card { v : Fin n → Fin q // v ∈ subcubeFinset p } :=
      (Fintype.card_coe (subcubeFinset p)).symm
    _ = Fintype.card ({ j : Fin n // p j = none } → Fin q) := Fintype.card_congr e
    _ = q ^ Fintype.card { j : Fin n // p j = none } := by simp
    _ = q ^ (n - fixedCount p) := by rw [hcardSub]

lemma card_subcubeFinset_eq_pow_freeCount {q n : ℕ} (p : StarPattern q n) :
    (subcubeFinset p).card = q ^ freeCount p := by rw [freeCount_def, card_subcubeFinset]

/-- For $q \ge 2$, coordinate `j` is constant on `subcubeFinset p` iff `(p j).isSome`. -/
lemma exists_forall_mem_subcubeFinset_eq_iff {q n : ℕ} (hq : 2 ≤ q) (p : StarPattern q n)
    (j : Fin n) : (∃ a : Fin q, ∀ v ∈ subcubeFinset p, v j = a) ↔ (p j).isSome := by
  constructor
  · rintro ⟨a, ha⟩
    cases hpj : p j with
    | some _ => simp
    | none =>
      obtain ⟨v₀, hv₀, hv₀j⟩ := exists_mem_subcubeFinset_update (by omega) p hpj ⟨0, by omega⟩
      obtain ⟨v₁, hv₁, hv₁j⟩ := exists_mem_subcubeFinset_update (by omega) p hpj ⟨1, by omega⟩
      have h01 : (⟨0, by omega⟩ : Fin q) = ⟨1, by omega⟩ :=
        hv₀j.symm.trans ((ha v₀ hv₀).trans (ha v₁ hv₁).symm |>.trans hv₁j)
      simp at h01
  · intro hj
    cases hpj : p j with
    | none => simp [hpj] at hj
    | some a => exact ⟨a, fun v hv ↦ eq_of_mem_subcubeFinset_of_eq_some hv hpj⟩

/-- For $q \ge 2$, a subcube determines its star pattern uniquely. -/
lemma subcubeFinset_injective {q n : ℕ} (hq : 2 ≤ q) :
    Function.Injective (subcubeFinset (q := q) (n := n)) := by
  intro p₁ p₂ hp
  funext j
  have hiff : (p₁ j).isSome ↔ (p₂ j).isSome := by
    simp only [← exists_forall_mem_subcubeFinset_eq_iff hq, hp]
  cases h₁ : p₁ j with
  | none =>
    cases h₂ : p₂ j with
    | none => rfl
    | some _ => simp [h₁, h₂] at hiff
  | some a =>
    cases h₂ : p₂ j with
    | none => simp [h₁, h₂] at hiff
    | some b =>
      obtain ⟨v, hv⟩ := nonempty_subcubeFinset (by omega : 1 ≤ q) p₁
      have hva : v j = a := eq_of_mem_subcubeFinset_of_eq_some hv h₁
      rw [hp] at hv
      have hab : a = b := hva.symm.trans (eq_of_mem_subcubeFinset_of_eq_some hv h₂)
      rw [hab]

/-- For $q \ge 1$, two subcubes are disjoint iff their patterns assign distinct numerical values
at some coordinate. -/
lemma disjoint_subcubeFinset_iff {q n : ℕ} (hq : 1 ≤ q) (p₁ p₂ : StarPattern q n) :
    Disjoint (subcubeFinset p₁) (subcubeFinset p₂) ↔
      ∃ j : Fin n, ∃ a b : Fin q, p₁ j = some a ∧ p₂ j = some b ∧ a ≠ b := by
  constructor
  · intro hdisj; by_contra hno; push Not at hno
    let v : Fin n → Fin q := fun j ↦ match p₁ j with
      | some a => a | none => (p₂ j).getD ⟨0, hq⟩
    have hv₁ : v ∈ subcubeFinset p₁ := mem_subcubeFinset_iff.mpr fun j a hja ↦ by simp [v, hja]
    have hv₂ : v ∈ subcubeFinset p₂ := mem_subcubeFinset_iff.mpr fun j b hjb ↦ by
      cases h₁ : p₁ j with
      | none => simp [v, h₁, hjb]
      | some a => simp only [v, h₁]; exact hno j a b h₁ hjb
    exact Finset.disjoint_left.mp hdisj hv₁ hv₂
  · rintro ⟨j, a, b, h₁, h₂, hab⟩; rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hab ((eq_of_mem_subcubeFinset_of_eq_some hv₁ h₁).symm.trans
      (eq_of_mem_subcubeFinset_of_eq_some hv₂ h₂))

lemma mem_subcubeFinset_comp_equiv {q n n' : ℕ} (p : StarPattern q n) (e : Fin n' ≃ Fin n)
    (v : Fin n' → Fin q) : v ∈ subcubeFinset (p ∘ e) ↔ (v ∘ e.symm) ∈ subcubeFinset p := by
  simp only [mem_subcubeFinset_iff, Function.comp_apply]
  constructor
  · intro hv j a hja
    simpa [e.apply_symm_apply j] using
      hv (e.symm j) a (by simpa [e.apply_symm_apply j] using hja)
  · intro hv j a hja
    simpa [e.symm_apply_apply j] using hv (e j) a hja

end StarPatterns

/-! ### Subcube Partitions, A-Primitivity, and Counting Functions -/

section Partitions

/-- Predicate asserting that `S` is a subcube of codimension `m` in $\mathbf{Z}_q^n$. -/
def IsSubcubeOfCodim (q n m : ℕ) (S : Finset (Fin n → Fin q)) : Prop :=
  ∃ p : StarPattern q n, fixedCount p = m ∧ S = subcubeFinset p

lemma isSubcubeOfCodim_def (q n m : ℕ) (S : Finset (Fin n → Fin q)) :
    IsSubcubeOfCodim q n m S =
      (∃ p : StarPattern q n, fixedCount p = m ∧ S = subcubeFinset p) := rfl

@[simp, grind =]
lemma isSubcubeOfCodim_iff (q n m : ℕ) (S : Finset (Fin n → Fin q)) :
    IsSubcubeOfCodim q n m S ↔
      ∃ p : StarPattern q n, fixedCount p = m ∧ S = subcubeFinset p := Iff.rfl

lemma IsSubcubeOfCodim.le {q n m : ℕ} {S : Finset (Fin n → Fin q)}
    (hS : IsSubcubeOfCodim q n m S) : m ≤ n := by
  rcases hS with ⟨p, rfl, _⟩; exact fixedCount_le p

lemma IsSubcubeOfCodim.card {q n m : ℕ} {S : Finset (Fin n → Fin q)}
    (hS : IsSubcubeOfCodim q n m S) : S.card = q ^ (n - m) := by
  rcases hS with ⟨p, rfl, rfl⟩; exact card_subcubeFinset p

lemma IsSubcubeOfCodim.nonempty {q n m : ℕ} (hq : 1 ≤ q) {S : Finset (Fin n → Fin q)}
    (hS : IsSubcubeOfCodim q n m S) : S.Nonempty := by
  rcases hS with ⟨p, _, rfl⟩; exact nonempty_subcubeFinset hq p

lemma isSubcubeOfCodim_iff_add_freeCount {q n m : ℕ} (hmn : m ≤ n)
    (S : Finset (Fin n → Fin q)) :
    (∃ p : StarPattern q n, fixedCount p + (n - m) = n ∧ S = subcubeFinset p) ↔
      IsSubcubeOfCodim q n m S :=
  ⟨fun ⟨p, hp, hS⟩ ↦ ⟨p, by omega, hS⟩, fun ⟨p, hp, hS⟩ ↦ ⟨p, by omega, hS⟩⟩

lemma isSubcubeOfCodim_iff_dim {q n m : ℕ} (hmn : m ≤ n) (S : Finset (Fin n → Fin q)) :
    (∃ p : StarPattern q n, n - fixedCount p = n - m ∧ S = subcubeFinset p) ↔
      IsSubcubeOfCodim q n m S :=
  ⟨fun ⟨p, hp, hS⟩ ↦ have := fixedCount_le p; ⟨p, by omega, hS⟩,
    fun ⟨p, hp, hS⟩ ↦ ⟨p, by omega, hS⟩⟩

/-- Predicate asserting that `S` is a subcube of codimension at most `m` in $\mathbf{Z}_q^n$. -/
def IsSubcubeOfCodimLe (q n m : ℕ) (S : Finset (Fin n → Fin q)) : Prop :=
  ∃ p : StarPattern q n, fixedCount p ≤ m ∧ S = subcubeFinset p

lemma isSubcubeOfCodimLe_def (q n m : ℕ) (S : Finset (Fin n → Fin q)) :
    IsSubcubeOfCodimLe q n m S =
      (∃ p : StarPattern q n, fixedCount p ≤ m ∧ S = subcubeFinset p) := rfl

@[simp, grind =]
lemma isSubcubeOfCodimLe_iff (q n m : ℕ) (S : Finset (Fin n → Fin q)) :
    IsSubcubeOfCodimLe q n m S ↔
      ∃ p : StarPattern q n, fixedCount p ≤ m ∧ S = subcubeFinset p := Iff.rfl

lemma IsSubcubeOfCodim.isSubcubeOfCodimLe {q n m : ℕ} {S : Finset (Fin n → Fin q)}
    (hS : IsSubcubeOfCodim q n m S) : IsSubcubeOfCodimLe q n m S := by
  rcases hS with ⟨p, hp, rfl⟩; exact ⟨p, hp.le, rfl⟩

lemma isSubcubeOfCodimLe_iff_dim_ge {q n m : ℕ} (hmn : m ≤ n)
    (S : Finset (Fin n → Fin q)) :
    (∃ p : StarPattern q n, n - m ≤ n - fixedCount p ∧ S = subcubeFinset p) ↔
      IsSubcubeOfCodimLe q n m S :=
  ⟨fun ⟨p, hp, hS⟩ ↦ have := fixedCount_le p; ⟨p, by omega, hS⟩,
    fun ⟨p, hp, hS⟩ ↦ ⟨p, by omega, hS⟩⟩

lemma IsSubcubeOfCodimLe.le_card {q n m : ℕ} (hq : 1 ≤ q) {S : Finset (Fin n → Fin q)}
    (hS : IsSubcubeOfCodimLe q n m S) : q ^ (n - m) ≤ S.card := by
  rcases hS with ⟨p, hp, rfl⟩; rw [card_subcubeFinset]
  exact Nat.pow_le_pow_right hq (Nat.sub_le_sub_left hp n)

/-- An unordered partition `P` of $\mathbf{Z}_q^n$ into subcubes of codimension `m`. -/
def IsSubcubePartition (q n m : ℕ) (P : Finset (Finset (Fin n → Fin q))) : Prop :=
  (∀ S ∈ P, IsSubcubeOfCodim q n m S) ∧
    (P : Set (Finset (Fin n → Fin q))).PairwiseDisjoint id ∧
    P.biUnion id = Finset.univ

lemma isSubcubePartition_def (q n m : ℕ) (P : Finset (Finset (Fin n → Fin q))) :
    IsSubcubePartition q n m P =
      ((∀ S ∈ P, IsSubcubeOfCodim q n m S) ∧
        (P : Set (Finset (Fin n → Fin q))).PairwiseDisjoint id ∧
        P.biUnion id = Finset.univ) := rfl

lemma isSubcubePartition_iff (q n m : ℕ) (P : Finset (Finset (Fin n → Fin q))) :
    IsSubcubePartition q n m P ↔
      (∀ S ∈ P, IsSubcubeOfCodim q n m S) ∧
        (P : Set (Finset (Fin n → Fin q))).PairwiseDisjoint id ∧
        P.biUnion id = Finset.univ := Iff.rfl

lemma IsSubcubePartition.existsUnique_mem {q n m : ℕ} {P : Finset (Finset (Fin n → Fin q))}
    (hP : IsSubcubePartition q n m P) (v : Fin n → Fin q) :
    ∃! S : Finset (Fin n → Fin q), S ∈ P ∧ v ∈ S := by
  have hv : v ∈ P.biUnion id := by rw [hP.2.2]; exact Finset.mem_univ v
  rw [Finset.mem_biUnion] at hv; rcases hv with ⟨S, hSP, hvS⟩
  refine ⟨S, ⟨hSP, hvS⟩, ?_⟩
  rintro T ⟨hTP, hvT⟩; by_contra hne
  exact Finset.disjoint_left.mp (hP.2.1 hTP hSP hne) hvT hvS

lemma IsSubcubePartition.le_dim {q n m : ℕ} (hq : 1 ≤ q)
    {P : Finset (Finset (Fin n → Fin q))} (hP : IsSubcubePartition q n m P) : m ≤ n := by
  have hv : (fun _ : Fin n ↦ (⟨0, hq⟩ : Fin q)) ∈ P.biUnion id := by
    rw [hP.2.2]; exact Finset.mem_univ _
  rw [Finset.mem_biUnion] at hv; rcases hv with ⟨S, hSP, _⟩; exact (hP.1 S hSP).le

/-- For $q \ge 1$, every codimension-`m` subcube partition of $\mathbf{Z}_q^n$ has size $q^m$. -/
lemma IsSubcubePartition.card_eq {q n m : ℕ} (hq : 1 ≤ q)
    {P : Finset (Finset (Fin n → Fin q))} (hP : IsSubcubePartition q n m P) :
    P.card = q ^ m := by
  have hmn : m ≤ n := hP.le_dim hq
  have hsum : P.card * q ^ (n - m) = q ^ n := by
    calc
      P.card * q ^ (n - m) = ∑ _S ∈ P, q ^ (n - m) := by simp
      _ = ∑ S ∈ P, S.card := Finset.sum_congr rfl fun S hSP ↦ (hP.1 S hSP).card.symm
      _ = (P.biUnion id).card := (Finset.card_biUnion hP.2.1).symm
      _ = (Finset.univ : Finset (Fin n → Fin q)).card := by rw [hP.2.2]
      _ = q ^ n := by simp
  have hpow : q ^ n = q ^ m * q ^ (n - m) := by rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hpow] at hsum
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hq (n - m)) hsum

/-- An unordered partition `P` of $\mathbf{Z}_q^n$ into subcubes of codimension at most `m`. -/
def IsSubcubePartitionLe (q n m : ℕ) (P : Finset (Finset (Fin n → Fin q))) : Prop :=
  (∀ S ∈ P, IsSubcubeOfCodimLe q n m S) ∧
    (P : Set (Finset (Fin n → Fin q))).PairwiseDisjoint id ∧
    P.biUnion id = Finset.univ

lemma isSubcubePartitionLe_def (q n m : ℕ) (P : Finset (Finset (Fin n → Fin q))) :
    IsSubcubePartitionLe q n m P =
      ((∀ S ∈ P, IsSubcubeOfCodimLe q n m S) ∧
        (P : Set (Finset (Fin n → Fin q))).PairwiseDisjoint id ∧
        P.biUnion id = Finset.univ) := rfl

lemma isSubcubePartitionLe_iff (q n m : ℕ) (P : Finset (Finset (Fin n → Fin q))) :
    IsSubcubePartitionLe q n m P ↔
      (∀ S ∈ P, IsSubcubeOfCodimLe q n m S) ∧
        (P : Set (Finset (Fin n → Fin q))).PairwiseDisjoint id ∧
        P.biUnion id = Finset.univ := Iff.rfl

lemma IsSubcubePartition.isSubcubePartitionLe {q n m : ℕ}
    {P : Finset (Finset (Fin n → Fin q))} (hP : IsSubcubePartition q n m P) :
    IsSubcubePartitionLe q n m P :=
  ⟨fun S hS ↦ (hP.1 S hS).isSubcubeOfCodimLe, hP.2.1, hP.2.2⟩

/-- For $q \ge 1$, any partition of $\mathbf{Z}_q^n$ into subcubes of codimension at most `m`
has at most $q^m$ parts. -/
lemma IsSubcubePartitionLe.card_le {q n m : ℕ} (hq : 1 ≤ q)
    {P : Finset (Finset (Fin n → Fin q))} (hP : IsSubcubePartitionLe q n m P) :
    P.card ≤ q ^ m := by
  have hsum : P.card * q ^ (n - m) ≤ q ^ n := by
    calc
      P.card * q ^ (n - m) = ∑ _S ∈ P, q ^ (n - m) := by simp
      _ ≤ ∑ S ∈ P, S.card := Finset.sum_le_sum fun S hSP ↦ (hP.1 S hSP).le_card hq
      _ = (P.biUnion id).card := (Finset.card_biUnion hP.2.1).symm
      _ = (Finset.univ : Finset (Fin n → Fin q)).card := by rw [hP.2.2]
      _ = q ^ n := by simp
  by_cases hmn : m ≤ n
  · have hpow : q ^ n = q ^ m * q ^ (n - m) := by rw [← pow_add, Nat.add_sub_of_le hmn]
    rw [hpow] at hsum; exact Nat.le_of_mul_le_mul_right hsum (pow_pos hq (n - m))
  · have hnm : n - m = 0 := by omega
    rw [hnm, pow_zero, mul_one] at hsum
    exact hsum.trans (Nat.pow_le_pow_right hq (by omega))

/-- A subcube partition `P` is *Agievich-primitive* (A-primitive) if every coordinate `j` is
fixed in at least one subcube `S ∈ P`. -/
def IsAPrimitivePartition {q n : ℕ} (P : Finset (Finset (Fin n → Fin q))) : Prop :=
  ∀ j : Fin n, ∃ S ∈ P, ∃ a : Fin q, ∀ v ∈ S, v j = a

lemma isAPrimitivePartition_def {q n : ℕ} (P : Finset (Finset (Fin n → Fin q))) :
    IsAPrimitivePartition P =
      (∀ j : Fin n, ∃ S ∈ P, ∃ a : Fin q, ∀ v ∈ S, v j = a) := rfl

@[simp, grind =]
lemma isAPrimitivePartition_iff {q n : ℕ} (P : Finset (Finset (Fin n → Fin q))) :
    IsAPrimitivePartition P ↔
      ∀ j : Fin n, ∃ S ∈ P, ∃ a : Fin q, ∀ v ∈ S, v j = a := Iff.rfl

/-- Number $c_q^{\mathrm{coord}}(n, m)$ of unordered partitions of $\mathbf{Z}_q^n$ into
subcubes of codimension `m` (dimension $n - m$). -/
noncomputable def cCoord (q n m : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
    IsSubcubePartition q n m P).card

lemma cCoord_def (q n m : ℕ) :
    cCoord q n m = (by
      classical
      exact (Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
        IsSubcubePartition q n m P).card) := rfl

/-- Number $c_q^{\mathrm{coord}*}(n, m)$ of unordered A-primitive partitions of
$\mathbf{Z}_q^n$ into subcubes of codimension `m`. -/
noncomputable def cCoordStar (q n m : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
    IsSubcubePartition q n m P ∧ IsAPrimitivePartition P).card

lemma cCoordStar_def (q n m : ℕ) :
    cCoordStar q n m = (by
      classical
      exact (Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
        IsSubcubePartition q n m P ∧ IsAPrimitivePartition P).card) := rfl

/-- Number of unordered partitions of $\mathbf{Z}_q^n$ into subcubes of codimension at most `m`. -/
noncomputable def cCoordLe (q n m : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
    IsSubcubePartitionLe q n m P).card

lemma cCoordLe_def (q n m : ℕ) :
    cCoordLe q n m = (by
      classical
      exact (Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
        IsSubcubePartitionLe q n m P).card) := rfl

/-- Number of unordered A-primitive partitions of $\mathbf{Z}_q^n$ into subcubes of codimension
at most `m`. -/
noncomputable def cCoordLeStar (q n m : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
    IsSubcubePartitionLe q n m P ∧ IsAPrimitivePartition P).card

lemma cCoordLeStar_def (q n m : ℕ) :
    cCoordLeStar q n m = (by
      classical
      exact (Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
        IsSubcubePartitionLe q n m P ∧ IsAPrimitivePartition P).card) := rfl

/-- Threshold dimension $N_q^{\mathrm{coord}}(m)$: the smallest $N$ such that
$c_q^{\mathrm{coord}*}(n, m) = 0$ for all $n > N$. -/
noncomputable def nCoord (q m : ℕ) : ℕ :=
  sInf { N : ℕ | ∀ n > N, cCoordStar q n m = 0 }

lemma nCoord_def (q m : ℕ) :
    nCoord q m = sInf { N : ℕ | ∀ n > N, cCoordStar q n m = 0 } := rfl

lemma cCoordStar_le_cCoord (q n m : ℕ) : cCoordStar q n m ≤ cCoord q n m := by
  classical
  rw [cCoordStar_def, cCoord_def]
  exact Finset.card_le_card fun P hP ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact hP.1

lemma cCoord_le_cCoordLe (q n m : ℕ) : cCoord q n m ≤ cCoordLe q n m := by
  classical
  rw [cCoord_def, cCoordLe_def]
  exact Finset.card_le_card fun P hP ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    exact hP.isSubcubePartitionLe

lemma cCoordStar_le_cCoordLeStar (q n m : ℕ) : cCoordStar q n m ≤ cCoordLeStar q n m := by
  classical
  rw [cCoordStar_def, cCoordLeStar_def]
  exact Finset.card_le_card fun P hP ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    exact ⟨hP.1.isSubcubePartitionLe, hP.2⟩

lemma cCoordLeStar_le_cCoordLe (q n m : ℕ) : cCoordLeStar q n m ≤ cCoordLe q n m := by
  classical
  rw [cCoordLeStar_def, cCoordLe_def]
  exact Finset.card_le_card fun P hP ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢; exact hP.1

lemma cCoord_eq_zero_of_lt {q n m : ℕ} (hq : 1 ≤ q) (hnm : n < m) : cCoord q n m = 0 := by
  classical
  rw [cCoord_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP; rw [Finset.mem_filter] at hP; have hle := hP.2.le_dim hq; omega

lemma cCoordStar_eq_zero_of_lt {q n m : ℕ} (hq : 1 ≤ q) (hnm : n < m) :
    cCoordStar q n m = 0 :=
  Nat.eq_zero_of_le_zero ((cCoordStar_le_cCoord q n m).trans (cCoord_eq_zero_of_lt hq hnm).le)

lemma cCoordStar_eq_zero_of_nCoord_lt {q n m : ℕ}
    (hne : { N : ℕ | ∀ n > N, cCoordStar q n m = 0 }.Nonempty) (hn : nCoord q m < n) :
    cCoordStar q n m = 0 :=
  Nat.sInf_mem hne n hn

lemma cCoordStar_zero_zero {q : ℕ} (hq : 1 ≤ q) : cCoordStar q 0 0 = 1 := by
  classical
  rw [cCoordStar_def, Finset.card_eq_one]
  refine ⟨{(Finset.univ : Finset (Fin 0 → Fin q))}, ?_⟩
  ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hP, _⟩
    have hcard : P.card = 1 := by simpa using hP.card_eq hq
    rw [Finset.card_eq_one] at hcard; rcases hcard with ⟨S, rfl⟩
    have hbi : S = Finset.univ := by simpa using hP.2.2
    rw [hbi]
  · rintro rfl
    refine ⟨⟨?_, by rw [Finset.coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _, by simp⟩,
      fun j ↦ Fin.elim0 j⟩
    intro S hS; rw [Finset.mem_singleton] at hS; subst hS
    exact ⟨fun _ ↦ none, fixedCount_const_none q 0, (subcubeFinset_const_none q 0).symm⟩

lemma cCoordStar_pos_zero {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) : cCoordStar q n 0 = 0 := by
  classical
  rw [cCoordStar_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro P hP; rw [Finset.mem_filter] at hP; rcases hP.2 with ⟨hP, hprim⟩
  rcases hprim ⟨0, hn⟩ with ⟨S, hSP, a, ha⟩
  rcases hP.1 S hSP with ⟨p, hp0, rfl⟩
  have hpall : ∀ j, p j = none := fun j ↦ by
    by_contra hne
    have hpos : 0 < fixedCount p := Finset.card_pos.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Option.isSome_iff_ne_none.mpr hne⟩⟩
    omega
  have hsome := (exists_forall_mem_subcubeFinset_eq_iff hq p ⟨0, hn⟩).mp ⟨a, ha⟩
  simp [hpall ⟨0, hn⟩] at hsome

lemma nCoord_zero {q : ℕ} (hq : 2 ≤ q) : nCoord q 0 = 0 := by
  rw [nCoord_def]; exact Nat.sInf_eq_zero.mpr (Or.inl fun n hn ↦ cCoordStar_pos_zero hq hn)

end Partitions

/-! ### Star Matrices and Bridge to Subcube Partitions -/

section StarMatrixDefs

/-- An `r × n` star matrix over $\mathbf{Z}_q$: each row is a `StarPattern q n`. -/
abbrev StarMatrix (q r n : ℕ) := Fin r → Fin n → Option (Fin q)

/-- The unordered set of subcubes defined by the rows of a star matrix `M`. -/
def rowSet {q r n : ℕ} (M : StarMatrix q r n) : Finset (Finset (Fin n → Fin q)) :=
  Finset.univ.image fun i ↦ subcubeFinset (M i)

lemma rowSet_def {q r n : ℕ} (M : StarMatrix q r n) :
    rowSet M = Finset.univ.image fun i ↦ subcubeFinset (M i) := rfl

@[simp, grind =]
lemma mem_rowSet_iff {q r n : ℕ} {M : StarMatrix q r n} {S : Finset (Fin n → Fin q)} :
    S ∈ rowSet M ↔ ∃ i : Fin r, subcubeFinset (M i) = S := by simp [rowSet_def]

lemma rowSet_comp_perm {q r n : ℕ} (M : StarMatrix q r n) (σ : Equiv.Perm (Fin r)) :
    rowSet (M ∘ σ) = rowSet M := by
  ext S; simp only [mem_rowSet_iff, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simp [hi]⟩⟩

/-- The set of rows in which column `j` of `M` contains a numerical value (not `*`). -/
def colSupp {q r n : ℕ} (M : StarMatrix q r n) (j : Fin n) : Finset (Fin r) :=
  Finset.univ.filter fun i ↦ (M i j).isSome

lemma colSupp_def {q r n : ℕ} (M : StarMatrix q r n) (j : Fin n) :
    colSupp M j = Finset.univ.filter fun i ↦ (M i j).isSome := rfl

@[simp, grind =]
lemma mem_colSupp_iff {q r n : ℕ} {M : StarMatrix q r n} {j : Fin n} {i : Fin r} :
    i ∈ colSupp M j ↔ (M i j).isSome := by simp [colSupp_def]

/-- The size of column `j`: the number of numerical (non-`*`) entries in column `j`. -/
def colSize {q r n : ℕ} (M : StarMatrix q r n) (j : Fin n) : ℕ := (colSupp M j).card

lemma colSize_def {q r n : ℕ} (M : StarMatrix q r n) (j : Fin n) :
    colSize M j = (colSupp M j).card := rfl

/-- The overlap of columns `j₁` and `j₂`: rows containing numbers in both columns. -/
def colOverlap {q r n : ℕ} (M : StarMatrix q r n) (j₁ j₂ : Fin n) : Finset (Fin r) :=
  colSupp M j₁ ∩ colSupp M j₂

lemma colOverlap_def {q r n : ℕ} (M : StarMatrix q r n) (j₁ j₂ : Fin n) :
    colOverlap M j₁ j₂ = colSupp M j₁ ∩ colSupp M j₂ := rfl

@[simp, grind =]
lemma mem_colOverlap_iff {q r n : ℕ} {M : StarMatrix q r n} {j₁ j₂ : Fin n} {i : Fin r} :
    i ∈ colOverlap M j₁ j₂ ↔ (M i j₁).isSome ∧ (M i j₂).isSome := by simp [colOverlap_def]

lemma colOverlap_comm {q r n : ℕ} (M : StarMatrix q r n) (j₁ j₂ : Fin n) :
    colOverlap M j₁ j₂ = colOverlap M j₂ j₁ := Finset.inter_comm _ _

/-- The overlap size of columns `j₁` and `j₂`. -/
def colOverlapSize {q r n : ℕ} (M : StarMatrix q r n) (j₁ j₂ : Fin n) : ℕ :=
  (colOverlap M j₁ j₂).card

lemma colOverlapSize_def {q r n : ℕ} (M : StarMatrix q r n) (j₁ j₂ : Fin n) :
    colOverlapSize M j₁ j₂ = (colOverlap M j₁ j₂).card := rfl

lemma colOverlapSize_comm {q r n : ℕ} (M : StarMatrix q r n) (j₁ j₂ : Fin n) :
    colOverlapSize M j₁ j₂ = colOverlapSize M j₂ j₁ := by
  simp [colOverlapSize_def, colOverlap_comm]

lemma colOverlapSize_le_left {q r n : ℕ} (M : StarMatrix q r n) (j₁ j₂ : Fin n) :
    colOverlapSize M j₁ j₂ ≤ colSize M j₁ := Finset.card_le_card Finset.inter_subset_left

lemma colOverlapSize_le_right {q r n : ℕ} (M : StarMatrix q r n) (j₁ j₂ : Fin n) :
    colOverlapSize M j₁ j₂ ≤ colSize M j₂ := Finset.card_le_card Finset.inter_subset_right

/-- Column `j₁` *is inserted into* column `j₂` if `colSupp M j₁ ⊆ colSupp M j₂`. -/
def IsInsertedInto {q r n : ℕ} (M : StarMatrix q r n) (j₁ j₂ : Fin n) : Prop :=
  colSupp M j₁ ⊆ colSupp M j₂

lemma isInsertedInto_def {q r n : ℕ} (M : StarMatrix q r n) (j₁ j₂ : Fin n) :
    IsInsertedInto M j₁ j₂ = (colSupp M j₁ ⊆ colSupp M j₂) := rfl

@[simp, grind =]
lemma isInsertedInto_iff {q r n : ℕ} (M : StarMatrix q r n) (j₁ j₂ : Fin n) :
    IsInsertedInto M j₁ j₂ ↔ colSupp M j₁ ⊆ colSupp M j₂ := Iff.rfl

lemma isInsertedInto_iff_colOverlapSize_eq {q r n : ℕ} (M : StarMatrix q r n) (j₁ j₂ : Fin n) :
    IsInsertedInto M j₁ j₂ ↔ colOverlapSize M j₁ j₂ = colSize M j₁ := by
  rw [isInsertedInto_iff, colOverlapSize_def, colOverlap_def, colSize_def]
  constructor
  · intro hsub; rw [Finset.inter_eq_left.mpr hsub]
  · intro hcard
    have hEq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard.ge
    rw [← hEq]; exact Finset.inter_subset_right

lemma IsInsertedInto.refl {q r n : ℕ} (M : StarMatrix q r n) (j : Fin n) :
    IsInsertedInto M j j := Finset.Subset.rfl

lemma IsInsertedInto.trans {q r n : ℕ} {M : StarMatrix q r n} {j₁ j₂ j₃ : Fin n}
    (h₁₂ : IsInsertedInto M j₁ j₂) (h₂₃ : IsInsertedInto M j₂ j₃) :
    IsInsertedInto M j₁ j₃ := Finset.Subset.trans h₁₂ h₂₃

lemma IsInsertedInto.colSize_le {q r n : ℕ} {M : StarMatrix q r n} {j₁ j₂ : Fin n}
    (h : IsInsertedInto M j₁ j₂) : colSize M j₁ ≤ colSize M j₂ := Finset.card_le_card h

/-- A star matrix `M` is a *partition matrix* if every vector of $\mathbf{Z}_q^n$ belongs to the
subcube of a unique row of `M`. -/
def IsPartitionMatrix {q r n : ℕ} (M : StarMatrix q r n) : Prop :=
  ∀ v : Fin n → Fin q, ∃! i : Fin r, v ∈ subcubeFinset (M i)

lemma isPartitionMatrix_def {q r n : ℕ} (M : StarMatrix q r n) :
    IsPartitionMatrix M =
      (∀ v : Fin n → Fin q, ∃! i : Fin r, v ∈ subcubeFinset (M i)) := rfl

@[simp, grind =]
lemma isPartitionMatrix_iff {q r n : ℕ} (M : StarMatrix q r n) :
    IsPartitionMatrix M ↔ ∀ v : Fin n → Fin q, ∃! i : Fin r, v ∈ subcubeFinset (M i) :=
  Iff.rfl

lemma IsPartitionMatrix.disjoint_rows {q r n : ℕ} {M : StarMatrix q r n}
    (hM : IsPartitionMatrix M) {i₁ i₂ : Fin r} (hne : i₁ ≠ i₂) :
    Disjoint (subcubeFinset (M i₁)) (subcubeFinset (M i₂)) := by
  rw [Finset.disjoint_left]; intro v hv₁ hv₂; obtain ⟨_, _, huniq⟩ := hM v
  exact hne ((huniq i₁ hv₁).trans (huniq i₂ hv₂).symm)

lemma IsPartitionMatrix.injective_subcubeFinset {q r n : ℕ} (hq : 1 ≤ q)
    {M : StarMatrix q r n} (hM : IsPartitionMatrix M) :
    Function.Injective fun i : Fin r ↦ subcubeFinset (M i) := by
  intro i₁ i₂ heq; by_contra hne
  obtain ⟨v, hv⟩ := nonempty_subcubeFinset hq (M i₁); dsimp only at heq
  exact Finset.disjoint_left.mp (hM.disjoint_rows hne) hv (heq ▸ hv)

lemma IsPartitionMatrix.injective_rows {q r n : ℕ} (hq : 1 ≤ q)
    {M : StarMatrix q r n} (hM : IsPartitionMatrix M) : Function.Injective M :=
  fun _ _ heq ↦ hM.injective_subcubeFinset hq (congrArg subcubeFinset heq)

lemma IsPartitionMatrix.card_rowSet {q r n : ℕ} (hq : 1 ≤ q)
    {M : StarMatrix q r n} (hM : IsPartitionMatrix M) : (rowSet M).card = r := by
  rw [rowSet_def, Finset.card_image_of_injective _ (hM.injective_subcubeFinset hq),
    Finset.card_fin]

lemma IsPartitionMatrix.sum_card_subcubeFinset {q r n : ℕ} {M : StarMatrix q r n}
    (hM : IsPartitionMatrix M) : ∑ i : Fin r, (subcubeFinset (M i)).card = q ^ n := by
  have hpart : (Finset.univ : Finset (Fin n → Fin q)) =
      (Finset.univ : Finset (Fin r)).biUnion fun i ↦ subcubeFinset (M i) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    obtain ⟨i, hi, _⟩ := hM v; exact ⟨i, hi⟩
  have hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      fun i ↦ subcubeFinset (M i) := fun _ _ _ _ hne ↦ hM.disjoint_rows hne
  calc
    ∑ i : Fin r, (subcubeFinset (M i)).card
        = ((Finset.univ : Finset (Fin r)).biUnion fun i ↦ subcubeFinset (M i)).card :=
      (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ : Finset (Fin n → Fin q)).card := by rw [← hpart]
    _ = q ^ n := by simp

lemma isPartitionMatrix_comp_rowPerm {q r n : ℕ} (M : StarMatrix q r n)
    (σ : Equiv.Perm (Fin r)) : IsPartitionMatrix (M ∘ σ) ↔ IsPartitionMatrix M := by
  simp only [isPartitionMatrix_iff, Function.comp_apply]
  constructor
  · intro h v; obtain ⟨i, hi, huniq⟩ := h v
    exact ⟨σ i, hi, fun j hj ↦ by simpa using congrArg σ (huniq (σ.symm j) (by simpa using hj))⟩
  · intro h v; obtain ⟨i, hi, huniq⟩ := h v
    exact ⟨σ.symm i, by simpa using hi, fun j hj ↦ σ.injective (by simpa using huniq (σ j) hj)⟩

lemma isPartitionMatrix_relabelCols {q r n : ℕ} (M : StarMatrix q r n)
    (τ : Equiv.Perm (Fin n)) : IsPartitionMatrix (fun i j ↦ M i (τ j)) ↔ IsPartitionMatrix M := by
  simp only [isPartitionMatrix_iff]
  have hcomp : ∀ v : Fin n → Fin q, (v ∘ τ) ∘ τ.symm = v := fun v ↦ funext fun _ ↦ by simp
  constructor
  · intro h v; obtain ⟨i, hi, huniq⟩ := h (v ∘ τ)
    refine ⟨i, ?_, fun i' hi' ↦ huniq i' ?_⟩
    · have hi' := (mem_subcubeFinset_comp_equiv (M i) τ (v ∘ τ)).mp hi
      rwa [hcomp v] at hi'
    · have hi'' : ((v ∘ τ) ∘ τ.symm) ∈ subcubeFinset (M i') := by rwa [hcomp v]
      exact (mem_subcubeFinset_comp_equiv (M i') τ (v ∘ τ)).mpr hi''
  · intro h v; obtain ⟨i, hi, huniq⟩ := h (v ∘ τ.symm)
    exact ⟨i, (mem_subcubeFinset_comp_equiv (M i) τ v).mpr hi, fun i' hi' ↦
      huniq i' ((mem_subcubeFinset_comp_equiv (M i') τ v).mp hi')⟩

/-- An *equidimension partition matrix* of codimension `m`: a partition matrix where every row
fixes exactly `m` coordinates. -/
def IsEquidimPartitionMatrix {q r n : ℕ} (M : StarMatrix q r n) (m : ℕ) : Prop :=
  IsPartitionMatrix M ∧ ∀ i : Fin r, fixedCount (M i) = m

lemma isEquidimPartitionMatrix_def {q r n : ℕ} (M : StarMatrix q r n) (m : ℕ) :
    IsEquidimPartitionMatrix M m =
      (IsPartitionMatrix M ∧ ∀ i : Fin r, fixedCount (M i) = m) := rfl

@[simp, grind =]
lemma isEquidimPartitionMatrix_iff {q r n : ℕ} (M : StarMatrix q r n) (m : ℕ) :
    IsEquidimPartitionMatrix M m ↔
      IsPartitionMatrix M ∧ ∀ i : Fin r, fixedCount (M i) = m := Iff.rfl

lemma IsEquidimPartitionMatrix.isPartitionMatrix {q r n m : ℕ} {M : StarMatrix q r n}
    (hM : IsEquidimPartitionMatrix M m) : IsPartitionMatrix M := hM.1

lemma IsEquidimPartitionMatrix.fixedCount_eq {q r n m : ℕ} {M : StarMatrix q r n}
    (hM : IsEquidimPartitionMatrix M m) (i : Fin r) : fixedCount (M i) = m := hM.2 i

lemma IsEquidimPartitionMatrix.le_dim {q r n m : ℕ} (hq : 1 ≤ q) {M : StarMatrix q r n}
    (hM : IsEquidimPartitionMatrix M m) : m ≤ n := by
  obtain ⟨i, _, _⟩ := hM.1 (fun _ ↦ ⟨0, hq⟩); rw [← hM.2 i]; exact fixedCount_le (M i)

lemma IsEquidimPartitionMatrix.rows_eq_pow {q r n m : ℕ} (hq : 1 ≤ q) {M : StarMatrix q r n}
    (hM : IsEquidimPartitionMatrix M m) : r = q ^ m := by
  have hmn : m ≤ n := hM.le_dim hq
  have hsum := hM.1.sum_card_subcubeFinset
  have hrow : ∑ i : Fin r, (subcubeFinset (M i)).card = r * q ^ (n - m) := by
    calc
      ∑ i : Fin r, (subcubeFinset (M i)).card = ∑ _i : Fin r, q ^ (n - m) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [card_subcubeFinset, hM.2 i]
      _ = r * q ^ (n - m) := by simp
  have hpow : q ^ n = q ^ m * q ^ (n - m) := by rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hrow, hpow] at hsum; exact Nat.eq_of_mul_eq_mul_right (pow_pos hq (n - m)) hsum

lemma IsEquidimPartitionMatrix.isSubcubePartition_rowSet {q r n m : ℕ}
    {M : StarMatrix q r n} (hM : IsEquidimPartitionMatrix M m) :
    IsSubcubePartition q n m (rowSet M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hS; rw [mem_rowSet_iff] at hS; rcases hS with ⟨i, rfl⟩; exact ⟨M i, hM.2 i, rfl⟩
  · intro S₁ hS₁ S₂ hS₂ hne
    rw [Finset.mem_coe, mem_rowSet_iff] at hS₁ hS₂
    rcases hS₁ with ⟨i₁, rfl⟩; rcases hS₂ with ⟨i₂, rfl⟩
    exact hM.1.disjoint_rows fun h ↦ hne (congrArg (fun i ↦ subcubeFinset (M i)) h)
  · ext v; simp only [Finset.mem_biUnion, mem_rowSet_iff, id_eq, Finset.mem_univ, iff_true]
    obtain ⟨i, hi, _⟩ := hM.1 v; exact ⟨subcubeFinset (M i), ⟨i, rfl⟩, hi⟩

lemma isEquidimPartitionMatrix_comp_rowPerm {q r n m : ℕ} (M : StarMatrix q r n)
    (σ : Equiv.Perm (Fin r)) :
    IsEquidimPartitionMatrix (M ∘ σ) m ↔ IsEquidimPartitionMatrix M m := by
  rw [isEquidimPartitionMatrix_iff, isEquidimPartitionMatrix_iff, isPartitionMatrix_comp_rowPerm]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ by simpa using h2 (σ.symm i)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ h2 (σ i)⟩⟩

lemma isEquidimPartitionMatrix_relabelCols {q r n m : ℕ} (M : StarMatrix q r n)
    (τ : Equiv.Perm (Fin n)) :
    IsEquidimPartitionMatrix (fun i j ↦ M i (τ j)) m ↔ IsEquidimPartitionMatrix M m := by
  rw [isEquidimPartitionMatrix_iff, isEquidimPartitionMatrix_iff, isPartitionMatrix_relabelCols]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ ?_⟩⟩
  · have hi : fixedCount ((M i) ∘ τ) = m := h2 i
    rwa [fixedCount_comp_equiv] at hi
  · exact (fixedCount_comp_equiv (M i) τ).trans (h2 i)

/-- A star matrix `M` is *Agievich-primitive* (A-primitive) if no column is all stars (`*`). -/
def IsAPrimitiveMatrix {q r n : ℕ} (M : StarMatrix q r n) : Prop :=
  ∀ j : Fin n, (colSupp M j).Nonempty

lemma isAPrimitiveMatrix_def {q r n : ℕ} (M : StarMatrix q r n) :
    IsAPrimitiveMatrix M = ∀ j : Fin n, (colSupp M j).Nonempty := rfl

@[simp, grind =]
lemma isAPrimitiveMatrix_iff {q r n : ℕ} (M : StarMatrix q r n) :
    IsAPrimitiveMatrix M ↔ ∀ j : Fin n, (colSupp M j).Nonempty := Iff.rfl

lemma IsAPrimitiveMatrix.exists_some {q r n : ℕ} {M : StarMatrix q r n}
    (hM : IsAPrimitiveMatrix M) (j : Fin n) : ∃ i : Fin r, ∃ a : Fin q, M i j = some a := by
  rcases hM j with ⟨i, hi⟩; rw [mem_colSupp_iff] at hi
  cases h : M i j with | none => simp [h] at hi | some a => exact ⟨i, a, h⟩

lemma isAPrimitiveMatrix_iff_isAPrimitivePartition_rowSet {q r n : ℕ} (hq : 2 ≤ q)
    (M : StarMatrix q r n) : IsAPrimitiveMatrix M ↔ IsAPrimitivePartition (rowSet M) := by
  rw [isAPrimitiveMatrix_iff, isAPrimitivePartition_iff]
  constructor
  · intro hM j; rcases hM j with ⟨i, hi⟩; rw [mem_colSupp_iff] at hi
    cases h : M i j with
    | none => simp [h] at hi
    | some a => exact ⟨subcubeFinset (M i), mem_rowSet_iff.mpr ⟨i, rfl⟩, a,
      fun _ hv ↦ eq_of_mem_subcubeFinset_of_eq_some hv h⟩
  · intro hP j; rcases hP j with ⟨S, hS, a, ha⟩
    rw [mem_rowSet_iff] at hS; rcases hS with ⟨i, rfl⟩
    exact ⟨i, mem_colSupp_iff.mpr ((exists_forall_mem_subcubeFinset_eq_iff hq (M i) j).mp ⟨a, ha⟩)⟩

lemma isAPrimitiveMatrix_comp_rowPerm {q r n : ℕ} (M : StarMatrix q r n)
    (σ : Equiv.Perm (Fin r)) : IsAPrimitiveMatrix (M ∘ σ) ↔ IsAPrimitiveMatrix M := by
  simp only [isAPrimitiveMatrix_iff, Finset.Nonempty, mem_colSupp_iff, Function.comp_apply]
  exact forall_congr' fun j ↦
    ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩

lemma isAPrimitiveMatrix_relabelCols {q r n : ℕ} (M : StarMatrix q r n)
    (τ : Equiv.Perm (Fin n)) : IsAPrimitiveMatrix (fun i j ↦ M i (τ j)) ↔ IsAPrimitiveMatrix M := by
  simp only [isAPrimitiveMatrix_iff, Finset.Nonempty, mem_colSupp_iff]
  exact ⟨fun h j ↦ by simpa using h (τ.symm j), fun h j ↦ h (τ j)⟩

lemma exists_rowPerm_of_rowSet_eq {q r n : ℕ} (hq : 2 ≤ q) {M₁ M₂ : StarMatrix q r n}
    (h₂ : IsPartitionMatrix M₂) (hrow : rowSet M₁ = rowSet M₂) :
    ∃ σ : Equiv.Perm (Fin r), M₂ = M₁ ∘ σ := by
  have hmem : ∀ j : Fin r, ∃ i : Fin r, subcubeFinset (M₁ i) = subcubeFinset (M₂ j) :=
    fun j ↦ mem_rowSet_iff.mp (hrow ▸ mem_rowSet_iff.mpr ⟨j, rfl⟩)
  choose f hf using hmem
  have hf_inj : Function.Injective f := fun j₁ j₂ hj ↦
    h₂.injective_subcubeFinset (by omega) (by dsimp only; rw [← hf j₁, ← hf j₂, hj])
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩),
    funext fun j ↦ subcubeFinset_injective hq (hf j).symm⟩

private noncomputable def matrixOfPartEquiv {q n m : ℕ}
    {P : Finset (Finset (Fin n → Fin q))} (hP : IsSubcubePartition q n m P)
    (e : Fin (q ^ m) ≃ P) : StarMatrix q (q ^ m) n :=
  fun i ↦ by classical exact Classical.choose (hP.1 (e i).1 (e i).2)

private lemma matrixOfPartEquiv_spec {q n m : ℕ}
    {P : Finset (Finset (Fin n → Fin q))} (hP : IsSubcubePartition q n m P)
    (e : Fin (q ^ m) ≃ P) :
    IsEquidimPartitionMatrix (matrixOfPartEquiv hP e) m ∧
      rowSet (matrixOfPartEquiv hP e) = P ∧
      ∀ i, subcubeFinset (matrixOfPartEquiv hP e i) = (e i).1 := by
  classical
  have hspec : ∀ i, fixedCount (matrixOfPartEquiv hP e i) = m ∧
      (e i).1 = subcubeFinset (matrixOfPartEquiv hP e i) :=
    fun i ↦ Classical.choose_spec (hP.1 (e i).1 (e i).2)
  have hrow : rowSet (matrixOfPartEquiv hP e) = P := by
    ext S; rw [mem_rowSet_iff]
    constructor
    · rintro ⟨i, rfl⟩; rw [← (hspec i).2]; exact (e i).2
    · intro hS
      refine ⟨e.symm ⟨S, hS⟩, ?_⟩
      have heq := (hspec (e.symm ⟨S, hS⟩)).2
      rw [← heq]; simp
  refine ⟨⟨fun v ↦ ?_, fun i ↦ (hspec i).1⟩, hrow, fun i ↦ (hspec i).2.symm⟩
  obtain ⟨S, ⟨hSP, hvS⟩, huniq⟩ := hP.existsUnique_mem v
  refine ⟨e.symm ⟨S, hSP⟩, ?_, fun i hi ↦ ?_⟩
  · have heq := (hspec (e.symm ⟨S, hSP⟩)).2
    dsimp only; rw [← heq]; simpa using hvS
  · dsimp only at hi; rw [← (hspec i).2] at hi
    exact e.eq_symm_apply.mpr (Subtype.ext (huniq (e i).1 ⟨(e i).2, hi⟩))

/-- Every codimension-`m` subcube partition of $\mathbf{Z}_q^n$ ($q \ge 2$) arises as `rowSet M`
for an equidimension codimension-`m` partition matrix `M : StarMatrix q (q ^ m) n`. -/
lemma exists_starMatrix_of_isSubcubePartition {q n m : ℕ} (hq : 2 ≤ q)
    {P : Finset (Finset (Fin n → Fin q))} (hP : IsSubcubePartition q n m P) :
    ∃ M : StarMatrix q (q ^ m) n, IsEquidimPartitionMatrix M m ∧ rowSet M = P := by
  have hcard : P.card = q ^ m := hP.card_eq (by omega)
  let e : Fin (q ^ m) ≃ P := Fintype.equivOfCardEq (by simp [hcard])
  have hs := matrixOfPartEquiv_spec hP e
  exact ⟨matrixOfPartEquiv hP e, hs.1, hs.2.1⟩

/-- Every A-primitive codimension-`m` subcube partition of $\mathbf{Z}_q^n$ ($q \ge 2$) arises as
`rowSet M` for an A-primitive equidimension partition matrix `M`. -/
lemma exists_aprimitive_starMatrix_of_isSubcubePartition {q n m : ℕ} (hq : 2 ≤ q)
    {P : Finset (Finset (Fin n → Fin q))} (hP : IsSubcubePartition q n m P)
    (hprim : IsAPrimitivePartition P) :
    ∃ M : StarMatrix q (q ^ m) n,
      IsEquidimPartitionMatrix M m ∧ IsAPrimitiveMatrix M ∧ rowSet M = P := by
  obtain ⟨M, hM, rfl⟩ := exists_starMatrix_of_isSubcubePartition hq hP
  exact ⟨M, hM, (isAPrimitiveMatrix_iff_isAPrimitivePartition_rowSet hq M).mpr hprim, rfl⟩

/-- For $q \ge 2$ and any codimension-`m` subcube partition `P`, there are exactly `(q ^ m)!`
equidimension partition matrices `M : StarMatrix q (q ^ m) n` with `rowSet M = P`. -/
lemma card_fiber_rowSet_eq_factorial {q n m : ℕ} (hq : 2 ≤ q)
    {P : Finset (Finset (Fin n → Fin q))} (hP : IsSubcubePartition q n m P) :
    (by
      classical
      exact (Finset.univ.filter fun M : StarMatrix q (q ^ m) n ↦
        IsEquidimPartitionMatrix M m ∧ rowSet M = P).card) = Nat.factorial (q ^ m) := by
  classical
  have hcardP : P.card = q ^ m := hP.card_eq (by omega)
  let fib := { M : StarMatrix q (q ^ m) n // IsEquidimPartitionMatrix M m ∧ rowSet M = P }
  have hmem : ∀ (M : StarMatrix q (q ^ m) n) (hrow : rowSet M = P) (i : Fin (q ^ m)),
      subcubeFinset (M i) ∈ P := fun M hrow i ↦ by
    have h := mem_rowSet_iff.mpr (⟨i, rfl⟩ : ∃ j, subcubeFinset (M j) = subcubeFinset (M i))
    rwa [hrow] at h
  have htoBij : ∀ (M : fib), Function.Bijective fun i : Fin (q ^ m) ↦
      (⟨subcubeFinset (M.1 i), hmem M.1 M.2.2 i⟩ : P) :=
    fun M ↦ (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ heq ↦ M.2.1.1.injective_subcubeFinset (by omega) (congrArg Subtype.val heq),
        by simp [hcardP]⟩
  let equivFib : fib ≃ (Fin (q ^ m) ≃ P) :=
    { toFun := fun M ↦ Equiv.ofBijective
        (fun i ↦ ⟨subcubeFinset (M.1 i), hmem M.1 M.2.2 i⟩) (htoBij M)
      invFun := fun e ↦
        ⟨matrixOfPartEquiv hP e, (matrixOfPartEquiv_spec hP e).1, (matrixOfPartEquiv_spec hP e).2.1⟩
      left_inv := fun ⟨M, hM, hrow⟩ ↦ Subtype.ext (funext fun i ↦ subcubeFinset_injective hq <| by
        let e : Fin (q ^ m) ≃ P := Equiv.ofBijective
          (fun j ↦ ⟨subcubeFinset (M j), hmem M hrow j⟩) (htoBij ⟨M, hM, hrow⟩)
        exact (matrixOfPartEquiv_spec hP e).2.2 i)
      right_inv := fun e ↦ Equiv.ext fun i ↦
        Subtype.ext ((matrixOfPartEquiv_spec hP e).2.2 i) }
  let eP : Fin (q ^ m) ≃ P := Fintype.equivOfCardEq (by simp [hcardP])
  calc
    (Finset.univ.filter fun M : StarMatrix q (q ^ m) n ↦
        IsEquidimPartitionMatrix M m ∧ rowSet M = P).card
        = Fintype.card fib := (Fintype.card_subtype _).symm
    _ = Fintype.card (Fin (q ^ m) ≃ P) := Fintype.card_congr equivFib
    _ = Nat.factorial (Fintype.card (Fin (q ^ m))) := Fintype.card_equiv eP
    _ = Nat.factorial (q ^ m) := by simp

/-- For $q \ge 2$, the number of equidimension codimension-`m` partition matrices of size
$q^m \times n$ equals $(q^m)! \cdot c_q^{\mathrm{coord}}(n, m)$. -/
lemma card_equidimPartitionMatrix_eq_factorial_mul_cCoord {q n m : ℕ} (hq : 2 ≤ q) :
    (by
      classical
      exact (Finset.univ.filter fun M : StarMatrix q (q ^ m) n ↦
        IsEquidimPartitionMatrix M m).card) = Nat.factorial (q ^ m) * cCoord q n m := by
  classical
  let matSet := Finset.univ.filter fun M : StarMatrix q (q ^ m) n ↦ IsEquidimPartitionMatrix M m
  let partSet := Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
    IsSubcubePartition q n m P
  have hmap : ∀ M ∈ matSet, rowSet M ∈ partSet := fun M hM ↦ by
    rw [Finset.mem_filter] at hM ⊢; exact ⟨Finset.mem_univ _, hM.2.isSubcubePartition_rowSet⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := rowSet) (s := matSet) (t := partSet) hmap, cCoord_def]
  have hsum : ∑ P ∈ partSet, (matSet.filter fun M ↦ rowSet M = P).card =
      ∑ _P ∈ partSet, Nat.factorial (q ^ m) := by
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    rw [Finset.mem_filter] at hP
    have hEq : matSet.filter (fun M ↦ rowSet M = P) =
        Finset.univ.filter (fun M : StarMatrix q (q ^ m) n ↦
          IsEquidimPartitionMatrix M m ∧ rowSet M = P) := by ext M; simp [matSet, and_assoc]
    rw [hEq]; exact card_fiber_rowSet_eq_factorial hq hP.2
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

/-- For $q \ge 2$, the number of A-primitive equidimension codimension-`m` partition matrices of
size $q^m \times n$ equals $(q^m)! \cdot c_q^{\mathrm{coord}*}(n, m)$. -/
lemma card_aprimitive_equidimPartitionMatrix_eq_factorial_mul_cCoordStar {q n m : ℕ}
    (hq : 2 ≤ q) :
    (by
      classical
      exact (Finset.univ.filter fun M : StarMatrix q (q ^ m) n ↦
        IsEquidimPartitionMatrix M m ∧ IsAPrimitiveMatrix M).card) =
      Nat.factorial (q ^ m) * cCoordStar q n m := by
  classical
  let matSet := Finset.univ.filter fun M : StarMatrix q (q ^ m) n ↦
    IsEquidimPartitionMatrix M m ∧ IsAPrimitiveMatrix M
  let partSet := Finset.univ.filter fun P : Finset (Finset (Fin n → Fin q)) ↦
    IsSubcubePartition q n m P ∧ IsAPrimitivePartition P
  have hmap : ∀ M ∈ matSet, rowSet M ∈ partSet := fun M hM ↦ by
    rw [Finset.mem_filter] at hM ⊢
    exact ⟨Finset.mem_univ _, hM.2.1.isSubcubePartition_rowSet,
      (isAPrimitiveMatrix_iff_isAPrimitivePartition_rowSet hq M).mp hM.2.2⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := rowSet) (s := matSet) (t := partSet) hmap,
    cCoordStar_def]
  have hsum : ∑ P ∈ partSet, (matSet.filter fun M ↦ rowSet M = P).card =
      ∑ _P ∈ partSet, Nat.factorial (q ^ m) := by
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    rw [Finset.mem_filter] at hP
    have hEq : matSet.filter (fun M ↦ rowSet M = P) =
        Finset.univ.filter (fun M : StarMatrix q (q ^ m) n ↦
          IsEquidimPartitionMatrix M m ∧ rowSet M = P) := by
      ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, matSet]
      refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, ?_⟩, h.2⟩⟩
      rw [isAPrimitiveMatrix_iff_isAPrimitivePartition_rowSet hq, h.2]; exact hP.2.2
    rw [hEq]; exact card_fiber_rowSet_eq_factorial hq hP.2.1
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

end StarMatrixDefs

/-! ### Section 2 Structural Lemmas -/

section Section2Lemmas

/-- Pairwise row separation: in any partition star matrix over $\mathbf{Z}_q^n$ ($q \ge 1$), any
two distinct rows contain distinct numerical values from $\mathbf{Z}_q$ in at least one column. -/
lemma exists_ne_some_of_ne_row {q r n : ℕ} (hq : 1 ≤ q) {M : StarMatrix q r n}
    (hM : IsPartitionMatrix M) {i₁ i₂ : Fin r} (hne : i₁ ≠ i₂) :
    ∃ j : Fin n, ∃ a b : Fin q, M i₁ j = some a ∧ M i₂ j = some b ∧ a ≠ b :=
  (disjoint_subcubeFinset_iff hq (M i₁) (M i₂)).mp (hM.disjoint_rows hne)

private lemma sum_univ_filter_eq_sum_rows {q r n : ℕ} {M : StarMatrix q r n}
    (hM : IsPartitionMatrix M) (P : (Fin n → Fin q) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ i : Fin r, ((subcubeFinset (M i)).filter P).card := by
  have hpart : (Finset.univ : Finset (Fin n → Fin q)).filter P =
      (Finset.univ : Finset (Fin r)).biUnion fun i ↦ (subcubeFinset (M i)).filter P := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hv ↦ let ⟨i, hi, _⟩ := hM v; ⟨i, hi, hv⟩, fun ⟨_, _, hv⟩ ↦ hv⟩
  have hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      fun i ↦ (subcubeFinset (M i)).filter P :=
    fun _ _ _ _ hne ↦ Finset.disjoint_filter_filter (hM.disjoint_rows hne)
  rw [hpart, Finset.card_biUnion hdisj]

private lemma card_filter_subcube_eq_of_perm {q n : ℕ} {p : StarPattern q n}
    (e : Equiv.Perm (Fin n → Fin q)) (he : ∀ v, v ∈ subcubeFinset p ↔ e v ∈ subcubeFinset p)
    {P₁ P₂ : (Fin n → Fin q) → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (hP : ∀ v, P₁ v ↔ P₂ (e v)) :
    ((subcubeFinset p).filter P₁).card = ((subcubeFinset p).filter P₂).card := by
  refine Finset.card_bij (fun v _ ↦ e v) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro v hv; rw [Finset.mem_filter] at hv ⊢; exact ⟨(he v).mp hv.1, (hP v).mp hv.2⟩
  · intro w hw; rw [Finset.mem_filter] at hw
    exact ⟨e.symm w, Finset.mem_filter.mpr ⟨(he (e.symm w)).mpr (by simpa using hw.1),
      (hP (e.symm w)).mpr (by simpa using hw.2)⟩, e.apply_symm_apply w⟩

private def coordTransformEquiv {q n : ℕ} (j : Fin n) (f : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin n → Fin q) where
  toFun v := Function.update v j (f (v j))
  invFun v := Function.update v j (f.symm (v j))
  left_inv v := funext fun k ↦ by by_cases hk : k = j <;> simp [hk, Function.update_of_ne]
  right_inv v := funext fun k ↦ by by_cases hk : k = j <;> simp [hk, Function.update_of_ne]

private lemma coordTransformEquiv_preserves_subcube {q n : ℕ} {p : StarPattern q n}
    {j : Fin n} (hj : p j = none) (f : Equiv.Perm (Fin q)) (v : Fin n → Fin q) :
    v ∈ subcubeFinset p ↔ coordTransformEquiv j f v ∈ subcubeFinset p := by
  simp only [mem_subcubeFinset_iff, coordTransformEquiv, Equiv.coe_fn_mk]
  constructor
  · intro hv k a hka
    have hne : k ≠ j := by rintro rfl; simp [hj] at hka
    rw [Function.update_of_ne hne]; exact hv k a hka
  · intro hv k a hka
    have hne : k ≠ j := by rintro rfl; simp [hj] at hka
    simpa [Function.update_of_ne hne] using hv k a hka

private lemma card_filter_subcube_eq_const_of_none {q n : ℕ} {p : StarPattern q n}
    {j : Fin n} (hj : p j = none) (a b : Fin q) :
    ((subcubeFinset p).filter fun v ↦ v j = a).card =
      ((subcubeFinset p).filter fun v ↦ v j = b).card := by
  have : NeZero q := ⟨Nat.ne_of_gt a.pos⟩
  let f : Equiv.Perm (Fin q) := Equiv.addRight (b - a)
  refine card_filter_subcube_eq_of_perm (coordTransformEquiv j f)
    (coordTransformEquiv_preserves_subcube hj f) fun v ↦ ?_
  simp only [coordTransformEquiv, Equiv.coe_fn_mk, Function.update_self, f, Equiv.coe_addRight]
  exact ⟨fun h ↦ by rw [h, add_sub_cancel], fun h ↦
    calc v j = v j + (b - a) - (b - a) := (add_sub_cancel_right _ _).symm
      _ = b - (b - a) := by rw [h]
      _ = a := sub_sub_cancel b a⟩

private lemma card_filter_subcube_eq_const_of_some {q n : ℕ} {p : StarPattern q n}
    {j : Fin n} {x : Fin q} (hx : p j = some x) (a : Fin q) :
    ((subcubeFinset p).filter fun v ↦ v j = a).card =
      if x = a then q ^ (n - fixedCount p) else 0 := by
  split_ifs with hxa
  · subst hxa
    have hEq : (subcubeFinset p).filter (fun v ↦ v j = x) = subcubeFinset p :=
      Finset.filter_eq_self.mpr fun v hv ↦ eq_of_mem_subcubeFinset_of_eq_some hv hx
    rw [hEq, card_subcubeFinset]
  · have hEq : (subcubeFinset p).filter (fun v ↦ v j = a) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun v hv heq ↦
        hxa ((eq_of_mem_subcubeFinset_of_eq_some hv hx).symm.trans heq)
    rw [hEq, Finset.card_empty]

/-- Unequal-dimension column symbol multiplicities: in any partition matrix `M`, the sum of
subcube cardinalities $q^{n - \mathrm{fixedCount}(M_i)}$ over rows having `M i j = some a` is
independent of $a \in \mathbf{Z}_q$. -/
lemma sum_pow_freeCount_eq_const {q r n : ℕ} {M : StarMatrix q r n}
    (hM : IsPartitionMatrix M) (j : Fin n) (a b : Fin q) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ M i j = some a), q ^ (n - fixedCount (M i)) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ M i j = some b), q ^ (n - fixedCount (M i)) := by
  have hEqUniv :
      ((Finset.univ : Finset (Fin n → Fin q)).filter fun v ↦ v j = a).card =
        ((Finset.univ : Finset (Fin n → Fin q)).filter fun v ↦ v j = b).card := by
    simpa [subcubeFinset_const_none] using
      card_filter_subcube_eq_const_of_none (p := fun _ : Fin n ↦ (none : Option (Fin q))) rfl a b
  rw [sum_univ_filter_eq_sum_rows hM, sum_univ_filter_eq_sum_rows hM] at hEqUniv
  have hsplit : ∀ c : Fin q,
      ∑ i : Fin r, ((subcubeFinset (M i)).filter fun v ↦ v j = c).card =
        (∑ i ∈ Finset.univ.filter (fun i ↦ M i j = some c), q ^ (n - fixedCount (M i))) +
          ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ (M i j).isSome),
            ((subcubeFinset (M i)).filter fun v ↦ v j = c).card := by
    intro c
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
      (fun i ↦ (M i j).isSome)]
    congr 1
    have hsome :
        ∑ i ∈ Finset.univ.filter (fun i ↦ (M i j).isSome),
            ((subcubeFinset (M i)).filter fun v ↦ v j = c).card =
          ∑ i ∈ Finset.univ.filter (fun i ↦ (M i j).isSome),
            if M i j = some c then q ^ (n - fixedCount (M i)) else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      cases hij : M i j with
      | none => simp [hij] at hi
      | some x => rw [card_filter_subcube_eq_const_of_some hij c]; simp
    rw [hsome, ← Finset.sum_filter]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro heq; simp [heq]
  have hnoneEq :
      ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ (M i j).isSome),
          ((subcubeFinset (M i)).filter fun v ↦ v j = a).card =
        ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ (M i j).isSome),
          ((subcubeFinset (M i)).filter fun v ↦ v j = b).card := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    cases hij : M i j with
    | some _ => simp [hij] at hi
    | none => exact card_filter_subcube_eq_const_of_none hij a b
  rw [hsplit a, hsplit b, hnoneEq] at hEqUniv
  exact Nat.add_right_cancel hEqUniv

/-- Equal column symbol multiplicities: in any column of an equidimension partition matrix, every
value from $\mathbf{Z}_q$ occurs the exact same number of times. -/
lemma card_col_eq_some_const {q r n m : ℕ} {M : StarMatrix q r n}
    (hM : IsEquidimPartitionMatrix M m) (j : Fin n) (a b : Fin q) :
    (Finset.univ.filter fun i ↦ M i j = some a).card =
      (Finset.univ.filter fun i ↦ M i j = some b).card := by
  have hsum := sum_pow_freeCount_eq_const hM.1 j a b
  have hconst : ∀ c : Fin q,
      ∑ i ∈ Finset.univ.filter (fun i ↦ M i j = some c), q ^ (n - fixedCount (M i)) =
        (Finset.univ.filter fun i ↦ M i j = some c).card * q ^ (n - m) := fun c ↦ by
    calc
      ∑ i ∈ Finset.univ.filter (fun i ↦ M i j = some c), q ^ (n - fixedCount (M i))
          = ∑ _i ∈ Finset.univ.filter (fun i ↦ M i j = some c), q ^ (n - m) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hM.2 i]
      _ = (Finset.univ.filter fun i ↦ M i j = some c).card * q ^ (n - m) := by simp
  rw [hconst a, hconst b] at hsum
  exact Nat.eq_of_mul_eq_mul_right (pow_pos a.pos (n - m)) hsum

lemma colSize_eq_mul_card_eq_some {q r n m : ℕ} {M : StarMatrix q r n}
    (hM : IsEquidimPartitionMatrix M m) (j : Fin n) (a : Fin q) :
    colSize M j = q * (Finset.univ.filter fun i ↦ M i j = some a).card := by
  have hsupp : colSupp M j = (Finset.univ : Finset (Fin q)).biUnion
      fun b ↦ Finset.univ.filter fun i ↦ M i j = some b := by
    ext i; simp only [mem_colSupp_iff, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter,
      true_and]
    exact Option.isSome_iff_exists
  have hdisj : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
      fun b ↦ Finset.univ.filter fun i ↦ M i j = some b := by
    intro b₁ _ b₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hb₁ hb₂; exact hne (Option.some.inj (hb₁.symm.trans hb₂))
  calc
    colSize M j = (colSupp M j).card := colSize_def M j
    _ = ∑ b : Fin q, (Finset.univ.filter fun i ↦ M i j = some b).card := by
      rw [hsupp, Finset.card_biUnion hdisj]
    _ = ∑ _b : Fin q, (Finset.univ.filter fun i ↦ M i j = some a).card :=
      Finset.sum_congr rfl fun b _ ↦ card_col_eq_some_const hM j b a
    _ = q * (Finset.univ.filter fun i ↦ M i j = some a).card := by simp

lemma dvd_colSize {q r n m : ℕ} {M : StarMatrix q r n}
    (hM : IsEquidimPartitionMatrix M m) (j : Fin n) : q ∣ colSize M j := by
  by_cases hq : q = 0
  · subst hq
    have hzero : colSize M j = 0 := by
      rw [colSize_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi; rw [mem_colSupp_iff] at hi
      rcases Option.isSome_iff_exists.mp hi with ⟨a, _⟩; exact Fin.elim0 a
    rw [hzero]
  · exact ⟨_, colSize_eq_mul_card_eq_some hM j ⟨0, Nat.pos_of_ne_zero hq⟩⟩

lemma le_colSize_of_isAPrimitive {q r n : ℕ} {M : StarMatrix q r n}
    (hM : IsPartitionMatrix M) (hprim : IsAPrimitiveMatrix M) (j : Fin n) :
    q ≤ colSize M j := by
  obtain ⟨i₀, b, hb⟩ := hprim.exists_some j
  have hall : ∀ a : Fin q, ∃ i : Fin r, M i j = some a := fun a ↦ by
    have hsum := sum_pow_freeCount_eq_const hM j a b
    have hpos_b : 0 < ∑ i ∈ Finset.univ.filter (fun i ↦ M i j = some b),
        q ^ (n - fixedCount (M i)) :=
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, pow_pos b.pos _⟩
    rw [← hsum] at hpos_b; by_contra hno; push Not at hno
    have hempty : Finset.univ.filter (fun i ↦ M i j = some a) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ hno i
    simp [hempty] at hpos_b
  choose f hf using hall
  have hf_inj : Function.Injective f := fun a₁ a₂ heq ↦
    Option.some.inj ((hf a₁).symm.trans (heq ▸ hf a₂))
  calc
    q = (Finset.univ : Finset (Fin q)).card := by simp
    _ ≤ (colSupp M j).card := Finset.card_le_card_of_injOn f
      (fun a _ ↦ by simp [mem_colSupp_iff, hf a]) (fun _ _ _ _ h ↦ hf_inj h)
    _ = colSize M j := (colSize_def M j).symm

private lemma card_filter_add_perm_of_left_none {q n : ℕ} [NeZero q] {p : StarPattern q n}
    {i j : Fin n} (hij : i ≠ j) (hp : p i = none) (π : Equiv.Perm (Fin q)) (c₁ c₂ : Fin q) :
    ((subcubeFinset p).filter fun v ↦ v i + π (v j) = c₁).card =
      ((subcubeFinset p).filter fun v ↦ v i + π (v j) = c₂).card := by
  let f : Equiv.Perm (Fin q) := Equiv.addRight (c₂ - c₁)
  refine card_filter_subcube_eq_of_perm (coordTransformEquiv i f)
    (coordTransformEquiv_preserves_subcube hp f) fun v ↦ ?_
  simp only [coordTransformEquiv, Equiv.coe_fn_mk, Function.update_self,
    Function.update_of_ne hij.symm, f, Equiv.coe_addRight]
  have hadd : v i + (c₂ - c₁) + π (v j) = (v i + π (v j)) + (c₂ - c₁) := by
    rw [add_assoc, add_comm (c₂ - c₁) (π (v j)), ← add_assoc]
  rw [hadd]
  exact ⟨fun h ↦ by rw [h, add_sub_cancel], fun h ↦
    calc v i + π (v j) = (v i + π (v j) + (c₂ - c₁)) - (c₂ - c₁) :=
          (add_sub_cancel_right _ _).symm
      _ = c₂ - (c₂ - c₁) := by rw [h]
      _ = c₁ := sub_sub_cancel c₂ c₁⟩

private lemma card_filter_add_perm_of_right_none {q n : ℕ} [NeZero q] {p : StarPattern q n}
    {i j : Fin n} (hij : i ≠ j) (hp : p j = none) (π : Equiv.Perm (Fin q)) (c₁ c₂ : Fin q) :
    ((subcubeFinset p).filter fun v ↦ v i + π (v j) = c₁).card =
      ((subcubeFinset p).filter fun v ↦ v i + π (v j) = c₂).card := by
  let f : Equiv.Perm (Fin q) := π.trans ((Equiv.addRight (c₂ - c₁)).trans π.symm)
  refine card_filter_subcube_eq_of_perm (coordTransformEquiv j f)
    (coordTransformEquiv_preserves_subcube hp f) fun v ↦ ?_
  simp only [coordTransformEquiv, Equiv.coe_fn_mk, Function.update_self,
    Function.update_of_ne hij, f, Equiv.trans_apply, Equiv.coe_addRight, π.apply_symm_apply]
  rw [← add_assoc]
  exact ⟨fun h ↦ by rw [h, add_sub_cancel], fun h ↦
    calc v i + π (v j) = (v i + π (v j) + (c₂ - c₁)) - (c₂ - c₁) :=
          (add_sub_cancel_right _ _).symm
      _ = c₂ - (c₂ - c₁) := by rw [h]
      _ = c₁ := sub_sub_cancel c₂ c₁⟩

/-- Unequal-dimension pairwise modular-sum multiplicities: for distinct columns `i ≠ j` of a
partition matrix `M` and `π : Equiv.Perm (Fin q)`, the sum of subcube cardinalities
$q^{n - \mathrm{fixedCount}(M_r)}$ over overlap rows `r ∈ colOverlap M i j` with
$m_{r, i} + \pi(m_{r, j}) = c$ is independent of $c \in \mathbf{Z}_q$. -/
lemma sum_pow_freeCount_add_perm_eq_const {q r n : ℕ} {M : StarMatrix q r n}
    (hM : IsPartitionMatrix M) {i j : Fin n} (hij : i ≠ j)
    (π : Equiv.Perm (Fin q)) (c₁ c₂ : Fin q) :
    ∑ r ∈ (colOverlap M i j).filter
        (fun r ↦ ∃ a b, M r i = some a ∧ M r j = some b ∧ a + π b = c₁),
        q ^ (n - fixedCount (M r)) =
      ∑ r ∈ (colOverlap M i j).filter
        (fun r ↦ ∃ a b, M r i = some a ∧ M r j = some b ∧ a + π b = c₂),
        q ^ (n - fixedCount (M r)) := by
  have : NeZero q := ⟨Nat.ne_of_gt c₁.pos⟩
  have hEqUniv :
      ((Finset.univ : Finset (Fin n → Fin q)).filter fun v ↦ v i + π (v j) = c₁).card =
        ((Finset.univ : Finset (Fin n → Fin q)).filter
          fun v ↦ v i + π (v j) = c₂).card := by
    simpa [subcubeFinset_const_none] using card_filter_add_perm_of_left_none
      (p := fun _ : Fin n ↦ (none : Option (Fin q))) hij rfl π c₁ c₂
  rw [sum_univ_filter_eq_sum_rows hM, sum_univ_filter_eq_sum_rows hM] at hEqUniv
  have hsplit : ∀ c : Fin q,
      ∑ r : Fin r, ((subcubeFinset (M r)).filter fun v ↦ v i + π (v j) = c).card =
        (∑ r ∈ (colOverlap M i j).filter
            (fun r ↦ ∃ a b, M r i = some a ∧ M r j = some b ∧ a + π b = c),
            q ^ (n - fixedCount (M r))) +
          ∑ r ∈ Finset.univ.filter (fun r ↦ r ∉ colOverlap M i j),
            ((subcubeFinset (M r)).filter fun v ↦ v i + π (v j) = c).card := by
    intro c
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
      (fun r ↦ r ∈ colOverlap M i j)]
    congr 1
    have hterm :
        ∑ r ∈ Finset.univ.filter (fun r ↦ r ∈ colOverlap M i j),
            ((subcubeFinset (M r)).filter fun v ↦ v i + π (v j) = c).card =
          ∑ r ∈ Finset.univ.filter (fun r ↦ r ∈ colOverlap M i j),
            if (∃ a b, M r i = some a ∧ M r j = some b ∧ a + π b = c)
            then q ^ (n - fixedCount (M r)) else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_filter, mem_colOverlap_iff] at hr
      cases hi : M r i with
      | none => simp [hi] at hr
      | some a =>
        cases hj : M r j with
        | none => simp [hj] at hr
        | some b =>
          split_ifs with hcond
          · rcases hcond with ⟨a', b', ha', hb', hsum⟩
            have ha'' : a = a' := Option.some.inj ha'
            have hb'' : b = b' := Option.some.inj hb'
            subst ha''; subst hb''
            have hEq : (subcubeFinset (M r)).filter (fun v ↦ v i + π (v j) = c) =
                subcubeFinset (M r) := Finset.filter_eq_self.mpr fun v hv ↦ by
              rw [eq_of_mem_subcubeFinset_of_eq_some hv hi,
                eq_of_mem_subcubeFinset_of_eq_some hv hj, hsum]
            rw [hEq, card_subcubeFinset]
          · have hEq : (subcubeFinset (M r)).filter (fun v ↦ v i + π (v j) = c) = ∅ :=
              Finset.filter_eq_empty_iff.mpr fun v hv heq ↦ hcond ⟨a, b, rfl, rfl, by
                rwa [eq_of_mem_subcubeFinset_of_eq_some hv hi,
                  eq_of_mem_subcubeFinset_of_eq_some hv hj] at heq⟩
            rw [hEq, Finset.card_empty]
    rw [hterm, ← Finset.sum_filter]; congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_colOverlap_iff]
  have hnonEq :
      ∑ r ∈ Finset.univ.filter (fun r ↦ r ∉ colOverlap M i j),
          ((subcubeFinset (M r)).filter fun v ↦ v i + π (v j) = c₁).card =
        ∑ r ∈ Finset.univ.filter (fun r ↦ r ∉ colOverlap M i j),
          ((subcubeFinset (M r)).filter fun v ↦ v i + π (v j) = c₂).card := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_filter, mem_colOverlap_iff] at hr
    by_cases hri : (M r i).isSome
    · have hrj : ¬ (M r j).isSome := fun h ↦ hr.2 ⟨hri, h⟩
      cases hj : M r j with
      | some _ => simp [hj] at hrj
      | none => exact card_filter_add_perm_of_right_none hij hj π c₁ c₂
    · cases hi : M r i with
      | some _ => simp [hi] at hri
      | none => exact card_filter_add_perm_of_left_none hij hi π c₁ c₂
  rw [hsplit c₁, hsplit c₂, hnonEq] at hEqUniv
  exact Nat.add_right_cancel hEqUniv

/-- Equal pairwise modular-sum multiplicities: for distinct columns `i ≠ j` of an equidimension
partition matrix `M` over $\mathbf{Z}_q^n$ and `π : Equiv.Perm (Fin q)`,
$m_{r, i} + \pi(m_{r, j}) \pmod q$ over `colOverlap M i j` takes each value in $\mathbf{Z}_q$
equally often. -/
lemma card_add_perm_const {q r n m : ℕ} {M : StarMatrix q r n}
    (hM : IsEquidimPartitionMatrix M m) {i j : Fin n} (hij : i ≠ j)
    (π : Equiv.Perm (Fin q)) (c₁ c₂ : Fin q) :
    ((colOverlap M i j).filter
        fun r ↦ ∃ a b, M r i = some a ∧ M r j = some b ∧ a + π b = c₁).card =
      ((colOverlap M i j).filter
        fun r ↦ ∃ a b, M r i = some a ∧ M r j = some b ∧ a + π b = c₂).card := by
  have hsum := sum_pow_freeCount_add_perm_eq_const hM.1 hij π c₁ c₂
  have hconst : ∀ c : Fin q,
      ∑ r ∈ (colOverlap M i j).filter
          (fun r ↦ ∃ a b, M r i = some a ∧ M r j = some b ∧ a + π b = c),
          q ^ (n - fixedCount (M r)) =
        ((colOverlap M i j).filter
          fun r ↦ ∃ a b, M r i = some a ∧ M r j = some b ∧ a + π b = c).card * q ^ (n - m) := by
    intro c
    calc
      ∑ r ∈ (colOverlap M i j).filter
            (fun r ↦ ∃ a b, M r i = some a ∧ M r j = some b ∧ a + π b = c),
            q ^ (n - fixedCount (M r))
          = ∑ _r ∈ (colOverlap M i j).filter
              (fun r ↦ ∃ a b, M r i = some a ∧ M r j = some b ∧ a + π b = c),
              q ^ (n - m) := Finset.sum_congr rfl fun r _ ↦ by rw [hM.2 r]
      _ = ((colOverlap M i j).filter
            fun r ↦ ∃ a b, M r i = some a ∧ M r j = some b ∧ a + π b = c).card *
              q ^ (n - m) := by simp
  rw [hconst c₁, hconst c₂] at hsum
  exact Nat.eq_of_mul_eq_mul_right (pow_pos c₁.pos (n - m)) hsum

lemma dvd_colOverlapSize {q r n m : ℕ} {M : StarMatrix q r n}
    (hM : IsEquidimPartitionMatrix M m) {i j : Fin n} (hij : i ≠ j) :
    q ∣ colOverlapSize M i j := by
  by_cases hq : q = 0
  · subst hq
    have hzero : colOverlapSize M i j = 0 := by
      rw [colOverlapSize_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro r hr; rw [mem_colOverlap_iff] at hr
      rcases Option.isSome_iff_exists.mp hr.1 with ⟨a, _⟩; exact Fin.elim0 a
    rw [hzero]
  · let c₀ : Fin q := ⟨0, Nat.pos_of_ne_zero hq⟩
    let S := fun c : Fin q ↦ (colOverlap M i j).filter
      fun r ↦ ∃ a b, M r i = some a ∧ M r j = some b ∧ a + b = c
    have hpart : colOverlap M i j = (Finset.univ : Finset (Fin q)).biUnion S := by
      ext r; simp only [S, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
        mem_colOverlap_iff]
      refine ⟨fun hr ↦ ?_, fun ⟨_, hr, _⟩ ↦ hr⟩
      rcases Option.isSome_iff_exists.mp hr.1 with ⟨a, ha⟩
      rcases Option.isSome_iff_exists.mp hr.2 with ⟨b, hb⟩
      exact ⟨a + b, hr, a, b, ha, hb, rfl⟩
    have hdisj : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint S := by
      intro c₁ _ c₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, S, Finset.mem_filter]
      intro r hr₁ hr₂
      rcases hr₁.2 with ⟨a₁, b₁, ha₁, hb₁, hc₁⟩
      rcases hr₂.2 with ⟨a₂, b₂, ha₂, hb₂, hc₂⟩
      rw [ha₁] at ha₂; rw [hb₁] at hb₂; cases ha₂; cases hb₂
      exact hne (hc₁.symm.trans hc₂)
    refine ⟨(S c₀).card, ?_⟩
    calc
      colOverlapSize M i j = (colOverlap M i j).card := colOverlapSize_def M i j
      _ = ∑ c : Fin q, (S c).card := by rw [hpart, Finset.card_biUnion hdisj]
      _ = ∑ _c : Fin q, (S c₀).card := Finset.sum_congr rfl fun c _ ↦ by
        simpa [S] using card_add_perm_const hM hij (Equiv.refl (Fin q)) c c₀
      _ = q * (S c₀).card := by simp

end Section2Lemmas

end Papers.arxiv_2411_04479
