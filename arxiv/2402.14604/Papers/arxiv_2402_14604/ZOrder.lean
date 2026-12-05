module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Embeddings
   and near-neighbor searching with constant additive error for hyperbolic spaces",
   arXiv:2402.14604, https://arxiv.org/abs/2402.14604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14604.Embedding
public import Cslib.Algorithms.Lean.TimeM
public import Cslib.Algorithms.Lean.MergeSort.MergeSort
import Mathlib.Data.List.Lex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cell LCA, Z-Order, and `TimeM` Binary Search (`arXiv:2402.14604`, Section 5)

This module provides the foundational tree-order and search primitives used by compressed
quadtrees in Section 5 (`sec:quadtree`) of Park and Vigneron (`arXiv:2402.14604`):
orthant compatibility (`sameOrthant`), pairwise lowest common ancestors (`cellLCA`), the DFS /
Z-order linear order (`ZOrderKey`), genuine `TimeM ℕ` binary search (`binarySearchM`,
`predInSortedM`, `succInSortedM`), and linear-time sorted deduplication and adjacent-LCA passes.
-/

public section

namespace Papers.arxiv_2402_14604

open Cslib.Algorithms.Lean

/-! ### Decidable ancestor predicates, orthants, and pairwise LCA -/

instance instDecidableIsAncestorOrEq {D : ℕ} (a b : DiscPoint D) :
    Decidable (DiscPoint.IsAncestorOrEq a b) :=
  decidable_of_iff (b.level ≤ a.level ∧ b.ancestor (a.level - b.level).toNat = a)
    DiscPoint.isAncestorOrEq_iff.symm

instance instDecidableIsAncestor {D : ℕ} (a b : DiscPoint D) :
    Decidable (DiscPoint.IsAncestor a b) :=
  decidable_of_iff (b.level < a.level ∧ b.ancestor (a.level - b.level).toNat = a)
    DiscPoint.isAncestor_iff_level_lt.symm

/-- Orthant sign code of a discrete point: `true` iff `coord r ≥ 0`. -/
def orthantCode {D : ℕ} (p : DiscPoint D) : List Bool :=
  List.ofFn fun r : Fin (D - 1) => decide (0 ≤ p.coord r)

/-- Two discrete points lie in the same orthant iff their coordinates share signs in all axes. -/
def sameOrthant {D : ℕ} (p q : DiscPoint D) : Prop :=
  orthantCode p = orthantCode q

instance instDecidableSameOrthant {D : ℕ} (p q : DiscPoint D) :
    Decidable (sameOrthant p q) :=
  inferInstanceAs (Decidable (orthantCode p = orthantCode q))

theorem sameOrthant_iff {D : ℕ} {p q : DiscPoint D} :
    sameOrthant p q ↔ ∀ r : Fin (D - 1), (0 ≤ p.coord r ↔ 0 ≤ q.coord r) := by
  unfold sameOrthant orthantCode
  constructor
  · intro h r
    have hr := congrArg (fun l => l[r.val]?) h
    simp only [List.getElem?_ofFn, r.isLt, ↓reduceDIte, Option.some.injEq, decide_eq_decide] at hr
    exact hr
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi1 _
    simp only [List.getElem_ofFn, decide_eq_decide]
    exact h ⟨i, by simpa using hi1⟩

theorem sameOrthant_parent {D : ℕ} (p : DiscPoint D) : sameOrthant p.parent p := by
  rw [sameOrthant_iff]
  intro r
  simp only [DiscPoint.parent_coord]
  omega

theorem sameOrthant_ancestor {D : ℕ} (p : DiscPoint D) (m : ℕ) :
    sameOrthant (p.ancestor m) p := by
  induction m with
  | zero => rfl
  | succ m ih => exact (sameOrthant_parent (p.ancestor m)).trans ih

theorem sameOrthant_of_isAncestorOrEq {D : ℕ} {a p : DiscPoint D}
    (h : DiscPoint.IsAncestorOrEq a p) : sameOrthant a p := by
  obtain ⟨_, heq⟩ := DiscPoint.isAncestorOrEq_iff.mp h
  rw [← heq]
  exact sameOrthant_ancestor p _

private theorem exists_common_ancestor_offset {D : ℕ} {p q : DiscPoint D}
    (h : sameOrthant p q) :
    ∃ k : ℕ,
      p.ancestor ((max p.level q.level - p.level).toNat + k) =
      q.ancestor ((max p.level q.level - q.level).toNat + k) := by
  set p' := p.ancestor (max p.level q.level - p.level).toNat
  set q' := q.ancestor (max p.level q.level - q.level).toNat
  have hlev : p'.level = q'.level := by
    simp only [p', q', DiscPoint.ancestor_level]; omega
  have horth : sameOrthant p' q' :=
    (sameOrthant_ancestor p _).trans (h.trans (sameOrthant_ancestor q _).symm)
  set M : ℕ :=
    (Finset.univ.sup fun r : Fin (D - 1) => max (p'.coord r).natAbs (q'.coord r).natAbs) + 1
  refine ⟨M, ?_⟩
  rw [DiscPoint.ancestor_add p _ M, DiscPoint.ancestor_add q _ M]
  change p'.ancestor M = q'.ancestor M
  ext r
  · rw [DiscPoint.ancestor_coord p' M r, DiscPoint.ancestor_coord q' M r]
    have hp_lt : (p'.coord r).natAbs < 2 ^ M := by
      have h1 : (p'.coord r).natAbs ≤ max (p'.coord r).natAbs (q'.coord r).natAbs := le_max_left _ _
      have h2 : max (p'.coord r).natAbs (q'.coord r).natAbs < M := by
        have := Finset.le_sup (f := fun s : Fin (D - 1) =>
          max (p'.coord s).natAbs (q'.coord s).natAbs) (Finset.mem_univ r)
        omega
      exact lt_of_le_of_lt (h1.trans h2.le) Nat.lt_two_pow_self
    have hq_lt : (q'.coord r).natAbs < 2 ^ M := by
      have h1 : (q'.coord r).natAbs ≤ max (p'.coord r).natAbs (q'.coord r).natAbs :=
        le_max_right _ _
      have h2 : max (p'.coord r).natAbs (q'.coord r).natAbs < M := by
        have := Finset.le_sup (f := fun s : Fin (D - 1) =>
          max (p'.coord s).natAbs (q'.coord s).natAbs) (Finset.mem_univ r)
        omega
      exact lt_of_le_of_lt (h1.trans h2.le) Nat.lt_two_pow_self
    have hdiv_eq : ∀ a : ℤ, a.natAbs < 2 ^ M → a / (2 ^ M : ℤ) = if 0 ≤ a then 0 else -1 := by
      intro a ha
      have hpow : (0 : ℤ) < (2 ^ M : ℤ) := by positivity
      have ha' : (a.natAbs : ℤ) < (2 ^ M : ℤ) := by exact_mod_cast ha
      split_ifs with hnn
      · exact Int.ediv_eq_zero_of_lt hnn (by omega)
      · have hle : -1 ≤ a / (2 ^ M : ℤ) := (Int.le_ediv_iff_mul_le hpow).mpr (by omega)
        have hlt : a / (2 ^ M : ℤ) < 0 := (Int.ediv_lt_iff_lt_mul hpow).mpr (by omega)
        omega
    rw [hdiv_eq _ hp_lt, hdiv_eq _ hq_lt]
    have hr := (sameOrthant_iff.mp horth) r
    by_cases hp0 : 0 ≤ p'.coord r
    · simp [hp0, hr.mp hp0]
    · have hq0 : ¬ 0 ≤ q'.coord r := mt hr.mpr hp0
      simp [hp0, hq0]
  · simp [DiscPoint.ancestor_level, hlev]

/-- Exact lowest common ancestor `cellLCA p q` of two cells in the same orthant (`none` if they
lie in different orthants). -/
def cellLCA {D : ℕ} (p q : DiscPoint D) : Option (DiscPoint D) :=
  if h : sameOrthant p q then
    let k := Nat.find (exists_common_ancestor_offset h)
    some (p.ancestor ((max p.level q.level - p.level).toNat + k))
  else none

theorem cellLCA_isSome_iff {D : ℕ} (p q : DiscPoint D) :
    (cellLCA p q).isSome ↔ sameOrthant p q := by
  unfold cellLCA
  split_ifs with h <;> simp [h]

theorem cellLCA_spec {D : ℕ} {p q c : DiscPoint D} (h : cellLCA p q = some c) :
    DiscPoint.IsAncestorOrEq c p ∧ DiscPoint.IsAncestorOrEq c q ∧
    ∀ a : DiscPoint D, DiscPoint.IsAncestorOrEq a p → DiscPoint.IsAncestorOrEq a q →
      DiscPoint.IsAncestorOrEq a c := by
  unfold cellLCA at h
  split_ifs at h with hs
  · simp only [Option.some.injEq] at h
    set k := Nat.find (exists_common_ancestor_offset hs)
    have hspec : p.ancestor ((max p.level q.level - p.level).toNat + k) =
        q.ancestor ((max p.level q.level - q.level).toNat + k) :=
      Nat.find_spec (exists_common_ancestor_offset hs)
    subst h
    refine ⟨DiscPoint.isAncestorOrEq_of_ancestor p _, ?_, ?_⟩
    · rw [hspec]; exact DiscPoint.isAncestorOrEq_of_ancestor q _
    · intro a hap haq
      obtain ⟨hpa, hpeq⟩ := DiscPoint.isAncestorOrEq_iff.mp hap
      obtain ⟨hqa, hqeq⟩ := DiscPoint.isAncestorOrEq_iff.mp haq
      have hmax : max p.level q.level ≤ a.level := max_le hpa hqa
      set m := (a.level - max p.level q.level).toNat
      have hm_eq : p.ancestor ((max p.level q.level - p.level).toNat + m) =
          q.ancestor ((max p.level q.level - q.level).toNat + m) := by
        have h1 : (max p.level q.level - p.level).toNat + m = (a.level - p.level).toNat := by omega
        have h2 : (max p.level q.level - q.level).toNat + m = (a.level - q.level).toNat := by omega
        rw [h1, h2, hpeq, hqeq]
      have hkle : k ≤ m := Nat.find_min' (exists_common_ancestor_offset hs) hm_eq
      rw [DiscPoint.isAncestorOrEq_iff]
      refine ⟨by simp; omega, ?_⟩
      rw [← DiscPoint.ancestor_add]
      have hsum : (max p.level q.level - p.level).toNat + k +
          (a.level - (p.ancestor ((max p.level q.level - p.level).toNat + k)).level).toNat =
          (a.level - p.level).toNat := by simp; omega
      rw [hsum, hpeq]

theorem cellLCA_of_common_ancestor {D : ℕ} {a p q : DiscPoint D}
    (hp : DiscPoint.IsAncestorOrEq a p) (hq : DiscPoint.IsAncestorOrEq a q) :
    ∃ c : DiscPoint D, cellLCA p q = some c ∧ DiscPoint.IsAncestorOrEq a c := by
  have hs : sameOrthant p q :=
    (sameOrthant_of_isAncestorOrEq hp).symm.trans (sameOrthant_of_isAncestorOrEq hq)
  have hsome : (cellLCA p q).isSome := (cellLCA_isSome_iff p q).mpr hs
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨c, hc, (cellLCA_spec hc).2.2 a hp hq⟩

theorem cellLCA_comm {D : ℕ} (p q : DiscPoint D) : cellLCA p q = cellLCA q p := by
  by_cases hs : sameOrthant p q
  · obtain ⟨c1, h1⟩ := Option.isSome_iff_exists.mp ((cellLCA_isSome_iff p q).mpr hs)
    obtain ⟨c2, h2⟩ := Option.isSome_iff_exists.mp ((cellLCA_isSome_iff q p).mpr hs.symm)
    have s1 := cellLCA_spec h1
    have s2 := cellLCA_spec h2
    have h12 : DiscPoint.IsAncestorOrEq c1 c2 := s2.2.2 c1 s1.2.1 s1.1
    have h21 : DiscPoint.IsAncestorOrEq c2 c1 := s1.2.2 c2 s2.2.1 s2.1
    have heq : c1 = c2 := by
      have l1 := (DiscPoint.isAncestorOrEq_iff.mp h12).1
      have l2 := (DiscPoint.isAncestorOrEq_iff.mp h21).1
      have h2' := (DiscPoint.isAncestorOrEq_iff.mp h12).2
      have : (c1.level - c2.level).toNat = 0 := by omega
      rw [this, DiscPoint.ancestor_zero] at h2'
      exact h2'.symm
    rw [h1, h2, heq]
  · have hs' : ¬ sameOrthant q p := fun h => hs h.symm
    have h1 : cellLCA p q = none := Option.not_isSome_iff_eq_none.mp (by
      rw [cellLCA_isSome_iff]; exact hs)
    have h2 : cellLCA q p = none := Option.not_isSome_iff_eq_none.mp (by
      rw [cellLCA_isSome_iff]; exact hs')
    rw [h1, h2]

theorem cellLCA_of_isAncestorOrEq {D : ℕ} {a b : DiscPoint D}
    (h : DiscPoint.IsAncestorOrEq a b) : cellLCA a b = some a := by
  have ha0 : DiscPoint.IsAncestorOrEq a a := by simpa using DiscPoint.isAncestorOrEq_of_ancestor a 0
  obtain ⟨c, hc, hac⟩ := cellLCA_of_common_ancestor ha0 h
  have hca := (cellLCA_spec hc).1
  have l1 := (DiscPoint.isAncestorOrEq_iff.mp hac).1
  have l2 := (DiscPoint.isAncestorOrEq_iff.mp hca).1
  have heq := (DiscPoint.isAncestorOrEq_iff.mp hac).2
  have h0 : (a.level - c.level).toNat = 0 := by omega
  rw [h0, DiscPoint.ancestor_zero] at heq
  rw [hc, heq]

theorem cellLCA_self {D : ℕ} (p : DiscPoint D) : cellLCA p p = some p :=
  cellLCA_of_isAncestorOrEq (by simpa using DiscPoint.isAncestorOrEq_of_ancestor p 0)

/-! ### Z-order / pre-order DFS `LinearOrder` on `DiscPoint D` -/

/-- Child-index bit vector of `c` within its parent `c.parent`. -/
def childBits {D : ℕ} (c : DiscPoint D) : List Bool :=
  List.ofFn fun r : Fin (D - 1) => decide (c.coord r % 2 ≠ 0)

/-- Top-down list of `m` child bit vectors along the path from `u.ancestor m` down to `u`. -/
def ancestorPath {D : ℕ} (u : DiscPoint D) : ℕ → List (List Bool)
  | 0 => []
  | m + 1 => childBits (u.ancestor m) :: ancestorPath u m

private theorem ancestorPath_length {D : ℕ} (u : DiscPoint D) (m : ℕ) :
    (ancestorPath u m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ancestorPath, ih]

private theorem ancestorPath_add {D : ℕ} (u : DiscPoint D) (a b : ℕ) :
    ancestorPath u (a + b) = ancestorPath (u.ancestor a) b ++ ancestorPath u a := by
  induction b with
  | zero => simp [ancestorPath]
  | succ b ih =>
    rw [← Nat.add_assoc, ancestorPath, ancestorPath, List.cons_append, ih, DiscPoint.ancestor_add]

private theorem eq_of_parent_eq_of_childBits_eq {D : ℕ} {u v : DiscPoint D}
    (hp : u.parent = v.parent) (hb : childBits u = childBits v) : u = v := by
  ext r
  · have hdiv : u.coord r / 2 = v.coord r / 2 := congrArg (fun x => x.coord r) hp
    have hmod : (u.coord r % 2 ≠ 0) ↔ (v.coord r % 2 ≠ 0) := by
      have hr := congrArg (fun l => l[r.val]?) hb
      simp only [childBits, List.getElem?_ofFn, r.isLt, ↓reduceDIte, Option.some.injEq,
        decide_eq_decide] at hr
      exact hr
    omega
  · have hl := congrArg DiscPoint.level hp
    simp only [DiscPoint.parent_level] at hl
    omega

private theorem eq_of_ancestor_eq_of_ancestorPath_eq {D : ℕ} :
    ∀ (m : ℕ) {u v : DiscPoint D},
      u.ancestor m = v.ancestor m → ancestorPath u m = ancestorPath v m → u = v
  | 0, _, _, h, _ => h
  | m + 1, u, v, hanc, hpath => by
    simp only [ancestorPath, List.cons.injEq] at hpath
    have hpar : (u.ancestor m).parent = (v.ancestor m).parent := hanc
    have hm : u.ancestor m = v.ancestor m := eq_of_parent_eq_of_childBits_eq hpar hpath.1
    exact eq_of_ancestor_eq_of_ancestorPath_eq m hm hpath.2

/-- Strict lexicographic comparison on `List Bool`. -/
def listBoolLT (a b : List Bool) : Prop := List.Lex (· < ·) a b

instance instDecidableListBoolLT (a b : List Bool) : Decidable (listBoolLT a b) :=
  inferInstanceAs (Decidable (List.Lex (· < ·) a b))

private theorem listBoolLT_irrefl (a : List Bool) : ¬ listBoolLT a a := by
  induction a with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    cases h with
    | rel hlt => exact lt_irrefl x hlt
    | cons htail => exact ih htail

private theorem listBoolLT_trans {a b c : List Bool}
    (h1 : listBoolLT a b) (h2 : listBoolLT b c) : listBoolLT a c := by
  induction h1 generalizing c with
  | nil =>
    cases h2 with
    | rel _ => exact List.Lex.nil
    | cons _ => exact List.Lex.nil
  | rel hlt =>
    cases h2 with
    | rel hlt2 => exact List.Lex.rel (lt_trans hlt hlt2)
    | cons _ => exact List.Lex.rel hlt
  | cons _ ih =>
    cases h2 with
    | rel hlt2 => exact List.Lex.rel hlt2
    | cons htail => exact List.Lex.cons (ih htail)

private theorem listBoolLT_trichotomy (a b : List Bool) :
    listBoolLT a b ∨ a = b ∨ listBoolLT b a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl List.Lex.nil
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr (Or.inr List.Lex.nil)
    | cons y ys =>
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact Or.inl (List.Lex.rel hlt)
      · rcases ih ys with h1 | rfl | h2
        · exact Or.inl (List.Lex.cons h1)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.Lex.cons h2))
      · exact Or.inr (Or.inr (List.Lex.rel hgt))

/-- Strict lexicographic comparison on `List (List Bool)`. -/
def pathLexLT (a b : List (List Bool)) : Prop := List.Lex listBoolLT a b

private theorem pathLexLT_append_left (pre a b : List (List Bool)) :
    pathLexLT (pre ++ a) (pre ++ b) ↔ pathLexLT a b := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | rel hlt => exact absurd hlt (listBoolLT_irrefl x)
      | cons htail => exact ih.mp htail
    · intro h
      exact List.Lex.cons (ih.mpr h)

private theorem pathLexLT_irrefl (a : List (List Bool)) : ¬ pathLexLT a a := by
  induction a with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    cases h with
    | rel hlt => exact listBoolLT_irrefl x hlt
    | cons htail => exact ih htail

private theorem pathLexLT_trans {a b c : List (List Bool)}
    (h1 : pathLexLT a b) (h2 : pathLexLT b c) : pathLexLT a c := by
  induction h1 generalizing c with
  | nil =>
    cases h2 with
    | rel _ => exact List.Lex.nil
    | cons _ => exact List.Lex.nil
  | rel hlt =>
    cases h2 with
    | rel hlt2 => exact List.Lex.rel (listBoolLT_trans hlt hlt2)
    | cons _ => exact List.Lex.rel hlt
  | cons _ ih =>
    cases h2 with
    | rel hlt2 => exact List.Lex.rel hlt2
    | cons htail => exact List.Lex.cons (ih htail)

private theorem pathLexLT_trichotomy (a b : List (List Bool)) :
    pathLexLT a b ∨ a = b ∨ pathLexLT b a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl List.Lex.nil
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr (Or.inr List.Lex.nil)
    | cons y ys =>
      rcases listBoolLT_trichotomy x y with hlt | rfl | hgt
      · exact Or.inl (List.Lex.rel hlt)
      · rcases ih ys with h1 | rfl | h2
        · exact Or.inl (List.Lex.cons h1)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (List.Lex.cons h2))
      · exact Or.inr (Or.inr (List.Lex.rel hgt))

/-- Strict DFS / Z-order relation on `DiscPoint D`: compares orthants first, then pre-order
DFS traversal within each orthant tree. -/
def dfsLT {D : ℕ} (p q : DiscPoint D) : Prop :=
  if orthantCode p ≠ orthantCode q then
    listBoolLT (orthantCode p) (orthantCode q)
  else
    match cellLCA p q with
    | none => False
    | some c =>
      if c = p then p ≠ q
      else if c = q then False
      else
        listBoolLT
          (childBits (p.ancestor (c.level - 1 - p.level).toNat))
          (childBits (q.ancestor (c.level - 1 - q.level).toNat))

theorem dfsLT_iff_body {D : ℕ} (p q : DiscPoint D) :
    dfsLT p q ↔
      if orthantCode p ≠ orthantCode q then
        listBoolLT (orthantCode p) (orthantCode q)
      else
        match cellLCA p q with
        | none => False
        | some c =>
          if c = p then p ≠ q
          else if c = q then False
          else
            listBoolLT
              (childBits (p.ancestor (c.level - 1 - p.level).toNat))
              (childBits (q.ancestor (c.level - 1 - q.level).toNat)) := by
  unfold dfsLT; rfl

private theorem dfsLT_of_orthantCode_ne {D : ℕ} {p q : DiscPoint D}
    (h : orthantCode p ≠ orthantCode q) :
    dfsLT p q ↔ listBoolLT (orthantCode p) (orthantCode q) := by
  rw [dfsLT_iff_body]
  split_ifs
  rfl

private theorem not_pathLexLT_nil (a : List (List Bool)) : ¬ pathLexLT a [] := by
  intro h; cases h

private theorem pathLexLT_cons_of_ne {x y : List Bool} {xs ys : List (List Bool)}
    (hne : x ≠ y) (h : pathLexLT (x :: xs) (y :: ys)) : listBoolLT x y := by
  cases h with
  | rel hlt => exact hlt
  | cons _ => exact absurd rfl hne

instance instDecidableDfsLT {D : ℕ} (p q : DiscPoint D) : Decidable (dfsLT p q) :=
  @decidable_of_iff _ _ (dfsLT_iff_body p q).symm (by
    split_ifs
    · infer_instance
    · cases cellLCA p q with
      | none => exact isFalse id
      | some c => dsimp only; split_ifs <;> infer_instance)

/-- Key characterization: for any common ancestor `R` of `p` and `q`, `dfsLT p q` is equivalent
to lexicographic comparison of their top-down child-bit paths from `R`. -/
theorem dfsLT_iff_pathLexLT {D : ℕ} {R p q : DiscPoint D}
    (hp : DiscPoint.IsAncestorOrEq R p) (hq : DiscPoint.IsAncestorOrEq R q) :
    dfsLT p q ↔
      pathLexLT (ancestorPath p (R.level - p.level).toNat)
        (ancestorPath q (R.level - q.level).toNat) := by
  have hs : sameOrthant p q :=
    (sameOrthant_of_isAncestorOrEq hp).symm.trans (sameOrthant_of_isAncestorOrEq hq)
  obtain ⟨c, hc, hRc⟩ := cellLCA_of_common_ancestor hp hq
  have hspec := cellLCA_spec hc
  have hcp := DiscPoint.isAncestorOrEq_iff.mp hspec.1
  have hcq := DiscPoint.isAncestorOrEq_iff.mp hspec.2.1
  have hRc' := DiscPoint.isAncestorOrEq_iff.mp hRc
  have hsplit_p : (R.level - p.level).toNat =
      (c.level - p.level).toNat + (R.level - c.level).toNat := by omega
  have hsplit_q : (R.level - q.level).toNat =
      (c.level - q.level).toNat + (R.level - c.level).toNat := by omega
  rw [hsplit_p, hsplit_q, ancestorPath_add, ancestorPath_add, hcp.2, hcq.2, pathLexLT_append_left]
  unfold dfsLT
  have hnotne : ¬ orthantCode p ≠ orthantCode q := not_not.mpr hs
  simp only [hnotne, ↓reduceIte, hc]
  by_cases h1 : c = p
  · subst h1
    simp only [↓reduceIte, sub_self, Int.toNat_zero, ancestorPath]
    constructor
    · intro hne
      have hpos : 0 < (c.level - q.level).toNat := by
        by_contra h0
        have heq : q.level = c.level := by omega
        have hq0 : (c.level - q.level).toNat = 0 := by omega
        rw [hq0, DiscPoint.ancestor_zero] at hcq
        exact hne hcq.2.symm
      cases hlen : (c.level - q.level).toNat with
      | zero => omega
      | succ k => exact List.Lex.nil
    · intro hlex heq
      subst heq
      simp only [sub_self, Int.toNat_zero, ancestorPath] at hlex
      cases hlex
  · by_cases h2 : c = q
    · subst h2
      simp only [h1, ↓reduceIte, sub_self, Int.toNat_zero, ancestorPath]
      exact ⟨False.elim, not_pathLexLT_nil _⟩
    · simp only [h1, h2, ↓reduceIte]
      have hlt_p : p.level < c.level := by
        rcases eq_or_lt_of_le hcp.1 with heq | hlt
        · exfalso
          have h0 : (c.level - p.level).toNat = 0 := by omega
          rw [h0, DiscPoint.ancestor_zero] at hcp
          exact h1 hcp.2.symm
        · exact hlt
      have hlt_q : q.level < c.level := by
        rcases eq_or_lt_of_le hcq.1 with heq | hlt
        · exfalso
          have h0 : (c.level - q.level).toNat = 0 := by omega
          rw [h0, DiscPoint.ancestor_zero] at hcq
          exact h2 hcq.2.symm
        · exact hlt
      have hp_succ : (c.level - p.level).toNat = (c.level - 1 - p.level).toNat + 1 := by omega
      have hq_succ : (c.level - q.level).toNat = (c.level - 1 - q.level).toNat + 1 := by omega
      rw [hp_succ, hq_succ, ancestorPath, ancestorPath]
      set p₁ := p.ancestor (c.level - 1 - p.level).toNat
      set q₁ := q.ancestor (c.level - 1 - q.level).toNat
      have hp₁_par : p₁.parent = c := by
        rw [← DiscPoint.ancestor_succ, ← hp_succ]; exact hcp.2
      have hq₁_par : q₁.parent = c := by
        rw [← DiscPoint.ancestor_succ, ← hq_succ]; exact hcq.2
      have hpq₁_ne : p₁ ≠ q₁ := by
        intro heq
        have hp1_anc : DiscPoint.IsAncestorOrEq p₁ p := DiscPoint.isAncestorOrEq_of_ancestor p _
        have hq1_anc : DiscPoint.IsAncestorOrEq p₁ q := by
          rw [heq]; exact DiscPoint.isAncestorOrEq_of_ancestor q _
        have hc_le := (DiscPoint.isAncestorOrEq_iff.mp (hspec.2.2 p₁ hp1_anc hq1_anc)).1
        have hp1_lev : p₁.level = c.level - 1 := by simp [p₁]; omega
        omega
      have hbits_ne : childBits p₁ ≠ childBits q₁ := fun h =>
        hpq₁_ne (eq_of_parent_eq_of_childBits_eq (hp₁_par.trans hq₁_par.symm) h)
      constructor
      · intro hlt; exact List.Lex.rel hlt
      · exact pathLexLT_cons_of_ne hbits_ne

theorem dfsLT_irrefl {D : ℕ} (p : DiscPoint D) : ¬ dfsLT p p := by
  have h := dfsLT_iff_pathLexLT (DiscPoint.isAncestorOrEq_of_ancestor p 0)
    (DiscPoint.isAncestorOrEq_of_ancestor p 0)
  rw [h]
  exact pathLexLT_irrefl _

theorem dfsLT_trans {D : ℕ} {p q r : DiscPoint D} (h1 : dfsLT p q) (h2 : dfsLT q r) :
    dfsLT p r := by
  by_cases hpq : sameOrthant p q
  · by_cases hqr : sameOrthant q r
    · have hpr : sameOrthant p r := hpq.trans hqr
      obtain ⟨c1, hc1⟩ := Option.isSome_iff_exists.mp ((cellLCA_isSome_iff p q).mpr hpq)
      have hc1_orth : sameOrthant c1 r :=
        (sameOrthant_of_isAncestorOrEq (cellLCA_spec hc1).1).trans hpr
      obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp ((cellLCA_isSome_iff c1 r).mpr hc1_orth)
      have hRp : DiscPoint.IsAncestorOrEq R p :=
        (cellLCA_spec hR).1.trans (cellLCA_spec hc1).1
      have hRq : DiscPoint.IsAncestorOrEq R q :=
        (cellLCA_spec hR).1.trans (cellLCA_spec hc1).2.1
      have hRr : DiscPoint.IsAncestorOrEq R r := (cellLCA_spec hR).2.1
      rw [dfsLT_iff_pathLexLT hRp hRq] at h1
      rw [dfsLT_iff_pathLexLT hRq hRr] at h2
      rw [dfsLT_iff_pathLexLT hRp hRr]
      exact pathLexLT_trans h1 h2
    · have hne_qr : orthantCode q ≠ orthantCode r := hqr
      have hne_pr : orthantCode p ≠ orthantCode r := by rw [hpq]; exact hqr
      rw [dfsLT_of_orthantCode_ne hne_qr] at h2
      rw [dfsLT_of_orthantCode_ne hne_pr, hpq]
      exact h2
  · have hne_pq : orthantCode p ≠ orthantCode q := hpq
    rw [dfsLT_of_orthantCode_ne hne_pq] at h1
    by_cases hqr : sameOrthant q r
    · have hne_pr : orthantCode p ≠ orthantCode r := by rw [← hqr]; exact hpq
      rw [dfsLT_of_orthantCode_ne hne_pr, ← hqr]
      exact h1
    · have hne_qr : orthantCode q ≠ orthantCode r := hqr
      rw [dfsLT_of_orthantCode_ne hne_qr] at h2
      have hlt_pr : listBoolLT (orthantCode p) (orthantCode r) := listBoolLT_trans h1 h2
      have hne_pr : orthantCode p ≠ orthantCode r := fun heq =>
        listBoolLT_irrefl _ (heq ▸ hlt_pr)
      exact (dfsLT_of_orthantCode_ne hne_pr).mpr hlt_pr

theorem dfsLT_trichotomy {D : ℕ} (p q : DiscPoint D) :
    dfsLT p q ∨ p = q ∨ dfsLT q p := by
  by_cases hs : sameOrthant p q
  · obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp ((cellLCA_isSome_iff p q).mpr hs)
    have hRp := (cellLCA_spec hR).1
    have hRq := (cellLCA_spec hR).2.1
    rcases pathLexLT_trichotomy (ancestorPath p (R.level - p.level).toNat)
        (ancestorPath q (R.level - q.level).toNat) with h1 | heq | h2
    · exact Or.inl ((dfsLT_iff_pathLexLT hRp hRq).mpr h1)
    · right; left
      have hlen := congrArg List.length heq
      rw [ancestorPath_length, ancestorPath_length] at hlen
      have hpa := (DiscPoint.isAncestorOrEq_iff.mp hRp).2
      have hqa := (DiscPoint.isAncestorOrEq_iff.mp hRq).2
      rw [← hlen] at hqa heq
      exact eq_of_ancestor_eq_of_ancestorPath_eq _ (hpa.trans hqa.symm) heq
    · exact Or.inr (Or.inr ((dfsLT_iff_pathLexLT hRq hRp).mpr h2))
  · rcases listBoolLT_trichotomy (orthantCode p) (orthantCode q) with h1 | heq | h2
    · exact Or.inl ((dfsLT_of_orthantCode_ne hs).mpr h1)
    · exact absurd heq hs
    · have hs' : orthantCode q ≠ orthantCode p := fun h => hs h.symm
      exact Or.inr (Or.inr ((dfsLT_of_orthantCode_ne hs').mpr h2))

/-- Wrapper equipping `DiscPoint D` with the DFS / Z-order `LinearOrder`. -/
@[ext]
structure ZOrderKey (D : ℕ) where
  /-- The underlying discrete cell. -/
  pt : DiscPoint D
  deriving DecidableEq

instance instLinearOrderZOrderKey {D : ℕ} : LinearOrder (ZOrderKey D) where
  le a b := dfsLT a.pt b.pt ∨ a.pt = b.pt
  lt a b := dfsLT a.pt b.pt
  le_refl a := Or.inr rfl
  le_trans a b c h1 h2 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (dfsLT_trans h1 h2)
    · rw [← h2]; exact Or.inl h1
    · rw [h1]; exact Or.inl h2
    · rw [h1, h2]; exact Or.inr rfl
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro (hba | heq)
      · exact dfsLT_irrefl a.pt (dfsLT_trans h hba)
      · rw [heq] at h; exact dfsLT_irrefl a.pt h
    · rintro ⟨h1 | heq, h2⟩
      · exact h1
      · exfalso; exact h2 (Or.inr heq.symm)
  le_antisymm a b h1 h2 := by
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd (dfsLT_trans h1 h2) (dfsLT_irrefl a.pt)
      · exact ZOrderKey.ext h2.symm
    · exact ZOrderKey.ext h1
  le_total a b := by
    rcases dfsLT_trichotomy a.pt b.pt with h1 | heq | h2
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr heq)
    · exact Or.inr (Or.inl h2)
  toDecidableLE a b := inferInstanceAs (Decidable (dfsLT a.pt b.pt ∨ a.pt = b.pt))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (dfsLT a.pt b.pt))

/-- An ancestor-or-equal always precedes its descendant in Z-order. -/
theorem zOrder_le_of_isAncestorOrEq {D : ℕ} {a b : DiscPoint D}
    (h : DiscPoint.IsAncestorOrEq a b) : (⟨a⟩ : ZOrderKey D) ≤ ⟨b⟩ := by
  by_cases heq : a = b
  · exact Or.inr heq
  · left
    have ha0 : DiscPoint.IsAncestorOrEq a a := by
      simpa using DiscPoint.isAncestorOrEq_of_ancestor a 0
    rw [dfsLT_iff_pathLexLT ha0 h]
    have hl := (DiscPoint.isAncestorOrEq_iff.mp h).1
    have hpos : 0 < (a.level - b.level).toNat := by
      by_contra h0
      have h0' : (a.level - b.level).toNat = 0 := by omega
      have hb := (DiscPoint.isAncestorOrEq_iff.mp h).2
      rw [h0', DiscPoint.ancestor_zero] at hb
      exact heq hb.symm
    simp only [sub_self, Int.toNat_zero, ancestorPath]
    cases hm : (a.level - b.level).toNat with
    | zero => omega
    | succ k => exact List.Lex.nil

/-- A strict ancestor strictly precedes its descendant in Z-order. -/
theorem zOrder_lt_of_isAncestor {D : ℕ} {a b : DiscPoint D}
    (h : DiscPoint.IsAncestor a b) : (⟨a⟩ : ZOrderKey D) < ⟨b⟩ := by
  have hle := zOrder_le_of_isAncestorOrEq
    (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr h))
  have hne : a ≠ b := by
    intro heq; subst heq
    have := (DiscPoint.isAncestor_iff_level_lt.mp h).1; omega
  exact lt_of_le_of_ne hle (fun he => hne (congrArg ZOrderKey.pt he))

/-- **Subtree-interval property**: if `a` is an ancestor of `c` and `a ≤_Z x ≤_Z c`, then `a` is
also an ancestor of `x`. -/
theorem isAncestorOrEq_of_zOrder_between {D : ℕ} {a x c : DiscPoint D}
    (hac : DiscPoint.IsAncestorOrEq a c)
    (h1 : (⟨a⟩ : ZOrderKey D) ≤ ⟨x⟩) (h2 : (⟨x⟩ : ZOrderKey D) ≤ ⟨c⟩) :
    DiscPoint.IsAncestorOrEq a x := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · -- First check `sameOrthant a x`
      have hs_ac : sameOrthant a c := sameOrthant_of_isAncestorOrEq hac
      have hs_ax : sameOrthant a x := by
        by_contra hne
        have hlt1 : listBoolLT (orthantCode a) (orthantCode x) :=
          (dfsLT_of_orthantCode_ne hne).mp h1
        have hne_xc : orthantCode x ≠ orthantCode c := by
          rw [← hs_ac]; exact fun h => hne h.symm
        have hlt2 : listBoolLT (orthantCode x) (orthantCode c) :=
          (dfsLT_of_orthantCode_ne hne_xc).mp h2
        rw [← hs_ac] at hlt2
        exact listBoolLT_irrefl _ (listBoolLT_trans hlt1 hlt2)
      obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp ((cellLCA_isSome_iff a x).mpr hs_ax)
      have hRa := (cellLCA_spec hR).1
      have hRx := (cellLCA_spec hR).2.1
      have hRc := hRa.trans hac
      have hlex1 : pathLexLT (ancestorPath a (R.level - a.level).toNat)
          (ancestorPath x (R.level - x.level).toNat) :=
        (dfsLT_iff_pathLexLT hRa hRx).mp h1
      have hlex2 : pathLexLT (ancestorPath x (R.level - x.level).toNat)
          (ancestorPath c (R.level - c.level).toNat) :=
        (dfsLT_iff_pathLexLT hRx hRc).mp h2
      -- Prefix property on `List (List Bool)`: if `p < q < p ++ s`, then `p` is a prefix of `q`
      have hprefix : ∀ (p q s : List (List Bool)),
          pathLexLT p q → pathLexLT q (p ++ s) → ∃ t, q = p ++ t := by
        intro p
        induction p with
        | nil => intro q _ _ _; exact ⟨q, rfl⟩
        | cons u us ih =>
          intro q s hl1 hl2
          cases q with
          | nil => cases hl1
          | cons v vs =>
            cases hl1 with
            | rel huv =>
              cases hl2 with
              | rel hvu => exact absurd (listBoolLT_trans huv hvu) (listBoolLT_irrefl u)
              | cons _ => exact absurd huv (listBoolLT_irrefl u)
            | cons htail1 =>
              cases hl2 with
              | rel hvv => exact absurd hvv (listBoolLT_irrefl u)
              | cons htail2 =>
                obtain ⟨t, ht⟩ := ih vs s htail1 htail2
                exact ⟨t, by simp [ht]⟩
      have hc_split : ancestorPath c (R.level - c.level).toNat =
          ancestorPath a (R.level - a.level).toNat ++
            ancestorPath c (a.level - c.level).toNat := by
        have hlen : (R.level - c.level).toNat =
            (a.level - c.level).toNat + (R.level - a.level).toNat := by
          have := (DiscPoint.isAncestorOrEq_iff.mp hac).1
          have := (DiscPoint.isAncestorOrEq_iff.mp hRa).1
          omega
        rw [hlen, ancestorPath_add, (DiscPoint.isAncestorOrEq_iff.mp hac).2]
      rw [hc_split] at hlex2
      obtain ⟨t, ht⟩ := hprefix _ _ _ hlex1 hlex2
      have hlen_le : (R.level - a.level).toNat ≤ (R.level - x.level).toNat := by
        have := congrArg List.length ht
        simp only [List.length_append, ancestorPath_length] at this
        omega
      have hx_lev : x.level ≤ a.level := by
        have := (DiscPoint.isAncestorOrEq_iff.mp hRa).1
        have := (DiscPoint.isAncestorOrEq_iff.mp hRx).1
        omega
      rw [DiscPoint.isAncestorOrEq_iff]
      refine ⟨hx_lev, ?_⟩
      have hsplit_x : (R.level - x.level).toNat =
          (a.level - x.level).toNat + (R.level - a.level).toNat := by
        have := (DiscPoint.isAncestorOrEq_iff.mp hRa).1
        omega
      rw [hsplit_x, ancestorPath_add] at ht
      have hlen_a : (ancestorPath (x.ancestor (a.level - x.level).toNat)
          (R.level - a.level).toNat).length =
          (ancestorPath a (R.level - a.level).toNat).length := by
        simp [ancestorPath_length]
      have hpath_eq : ancestorPath (x.ancestor (a.level - x.level).toNat)
          (R.level - a.level).toNat = ancestorPath a (R.level - a.level).toNat :=
        List.append_inj_left ht hlen_a
      have hanc_eq : (x.ancestor (a.level - x.level).toNat).ancestor (R.level - a.level).toNat =
          a.ancestor (R.level - a.level).toNat := by
        rw [← DiscPoint.ancestor_add, ← hsplit_x,
          (DiscPoint.isAncestorOrEq_iff.mp hRx).2, (DiscPoint.isAncestorOrEq_iff.mp hRa).2]
      exact eq_of_ancestor_eq_of_ancestorPath_eq _ hanc_eq hpath_eq
    · exact hac
  · exact DiscPoint.isAncestorOrEq_of_ancestor a 0

/-- **Adjacent-LCA theorem**: in any Z-order sorted list of cells under a common root `R`, the LCA
of any pair `a, b` in the list already appears either as `a` or as the LCA of two adjacent list
elements. -/
theorem exists_adjacent_lca_of_sorted {D : ℕ} {R : DiscPoint D} :
    ∀ (L : List (ZOrderKey D)),
      List.Pairwise (· ≤ ·) L →
      (∀ x ∈ L, DiscPoint.IsAncestorOrEq R x.pt) →
      ∀ {a b c : DiscPoint D}, ⟨a⟩ ∈ L → ⟨b⟩ ∈ L → cellLCA a b = some c →
        c = a ∨ c = b ∨ ∃ i : ℕ, ∃ h : i + 1 < L.length,
          cellLCA L[i].pt L[i + 1].pt = some c := by
  intro L hsort hroot a b c ha hb hlca
  -- Reduce to `⟨a⟩ ≤ ⟨b⟩`
  suffices haux : ∀ {u v : DiscPoint D}, ⟨u⟩ ∈ L → ⟨v⟩ ∈ L → (⟨u⟩ : ZOrderKey D) ≤ ⟨v⟩ →
      cellLCA u v = some c →
      c = u ∨ ∃ i : ℕ, ∃ h : i + 1 < L.length, cellLCA L[i].pt L[i + 1].pt = some c by
    rcases le_total (⟨a⟩ : ZOrderKey D) ⟨b⟩ with hle | hle
    · rcases haux ha hb hle hlca with rfl | hex
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hex)
    · rw [cellLCA_comm] at hlca
      rcases haux hb ha hle hlca with rfl | hex
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hex)
  intro u v hu hv huv hlca'
  by_cases hcu : c = u
  · exact Or.inl hcu
  · right
    have hspec := cellLCA_spec hlca'
    have hcu_anc : DiscPoint.IsAncestor c u := by
      rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hspec.1 with rfl | hs
      · exact absurd rfl hcu
      · exact hs
    have hcv_anc : DiscPoint.IsAncestor c v := by
      rcases DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp hspec.2.1 with rfl | hs
      · exfalso
        have hlt := zOrder_lt_of_isAncestor hcu_anc
        exact not_lt_of_ge huv hlt
      · exact hs
    have hlt_u : u.level < c.level := (DiscPoint.isAncestor_iff_level_lt.mp hcu_anc).1
    have hlt_v : v.level < c.level := (DiscPoint.isAncestor_iff_level_lt.mp hcv_anc).1
    set u₁ := u.ancestor (c.level - 1 - u.level).toNat
    have hu₁_par : u₁.parent = c := by
      have : (c.level - u.level).toNat = (c.level - 1 - u.level).toNat + 1 := by omega
      rw [← DiscPoint.ancestor_succ, ← this]
      exact (DiscPoint.isAncestorOrEq_iff.mp hspec.1).2
    have hu₁_u : DiscPoint.IsAncestorOrEq u₁ u := DiscPoint.isAncestorOrEq_of_ancestor u _
    have hu₁_not_v : ¬ DiscPoint.IsAncestorOrEq u₁ v := by
      intro hv1
      have hc_le := (DiscPoint.isAncestorOrEq_iff.mp (hspec.2.2 u₁ hu₁_u hv1)).1
      have : u₁.level = c.level - 1 := by simp [u₁]; omega
      omega
    -- Find indices `iu, iv` of `u, v` in `L` with `iu ≤ iv`
    obtain ⟨iu, hiu_lt, hiu_eq⟩ := List.getElem_of_mem hu
    obtain ⟨iv, hiv_lt, hiv_eq⟩ := List.getElem_of_mem hv
    have hsort_idx : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i] ≤ L[j] := by
      intro i j hi hj hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsort i j hi hj hlt
    -- Pick the largest index `k ≤ iv` with `u₁.IsAncestorOrEq L[k].pt`
    have hiu_le_iv : iu ≤ iv ∨ L[iu] = L[iv] := by
      rcases le_or_gt iu iv with h | h
      · exact Or.inl h
      · right
        have h1 : L[iv] ≤ L[iu] := hsort_idx hiv_lt hiu_lt h.le
        have h2 : L[iu] ≤ L[iv] := by rw [hiu_eq, hiv_eq]; exact huv
        exact le_antisymm h2 h1
    -- In fact `u ≠ v` because `u₁` is ancestor of `u` but not `v`
    have huv_ne : (⟨u⟩ : ZOrderKey D) ≠ ⟨v⟩ := fun he => by
      have : u = v := congrArg ZOrderKey.pt he
      subst this; exact hu₁_not_v hu₁_u
    have hiu_lt_iv : iu < iv := by
      rcases hiu_le_iv with h | he
      · rcases eq_or_lt_of_le h with rfl | hlt
        · exact absurd (hiu_eq.symm.trans hiv_eq) huv_ne
        · exact hlt
      · exact absurd (hiu_eq.symm.trans (he.trans hiv_eq)) huv_ne
    -- Let `S = { k ∈ Finset.range (iv + 1) | u₁.IsAncestorOrEq L[k].pt }`
    let P_idx (k : ℕ) : Prop := ∃ hk : k < L.length, DiscPoint.IsAncestorOrEq u₁ L[k].pt
    have hdec : ∀ k, Decidable (P_idx k) := fun k => by
      by_cases hk : k < L.length
      · exact decidable_of_iff (DiscPoint.IsAncestorOrEq u₁ L[k].pt)
          ⟨fun h => ⟨hk, h⟩, fun ⟨_, h⟩ => h⟩
      · exact isFalse (fun ⟨h, _⟩ => hk h)
    let S := (Finset.range (iv + 1)).filter (fun k => @decide (P_idx k) (hdec k))
    have hiu_mem : iu ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      exact ⟨by omega, hiu_lt, by rw [hiu_eq]; exact hu₁_u⟩
    let k := S.max' ⟨iu, hiu_mem⟩
    have hk_mem : k ∈ S := Finset.max'_mem S ⟨iu, hiu_mem⟩
    have hk_le_iv : k ≤ iv := by
      have := (Finset.mem_filter.mp hk_mem).1
      rw [Finset.mem_range] at this; omega
    have hk_u1 : P_idx k := by
      have := (Finset.mem_filter.mp hk_mem).2
      simpa using this
    have hk_ne_iv : k ≠ iv := by
      intro heq
      obtain ⟨_, hkv⟩ := hk_u1
      have hkv' : DiscPoint.IsAncestorOrEq u₁ L[iv].pt := by
        simpa [heq] using hkv
      rw [hiv_eq] at hkv'
      exact hu₁_not_v hkv'
    have hk1_le_iv : k + 1 ≤ iv := by omega
    have hk1_lt : k + 1 < L.length := lt_of_le_of_lt hk1_le_iv hiv_lt
    have hk1_not_u1 : ¬ DiscPoint.IsAncestorOrEq u₁ L[k + 1].pt := by
      intro h1
      have hmem : k + 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
        exact ⟨by omega, hk1_lt, h1⟩
      have := Finset.le_max' S (k + 1) hmem
      omega
    have hk_ge_iu : iu ≤ k := Finset.le_max' S iu hiu_mem
    -- Both `L[k]` and `L[k + 1]` lie in `subtree(c)` by subtree-interval property!
    have hck : DiscPoint.IsAncestorOrEq c L[k].pt :=
      (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr
        (Or.inr (DiscPoint.isAncestor_iff_level_lt.mpr ⟨by simp [u₁]; omega, by
          have : (c.level - u₁.level).toNat = 1 := by simp [u₁]; omega
          rw [this, DiscPoint.ancestor_one]; exact hu₁_par⟩))).trans hk_u1.2
    have hck1 : DiscPoint.IsAncestorOrEq c L[k + 1].pt := by
      apply isAncestorOrEq_of_zOrder_between hspec.2.1
      · calc (⟨c⟩ : ZOrderKey D) ≤ ⟨u⟩ := zOrder_le_of_isAncestorOrEq hspec.1
          _ = L[iu] := hiu_eq.symm
          _ ≤ L[k + 1] := hsort_idx hiu_lt hk1_lt (by omega)
      · calc L[k + 1] ≤ L[iv] := hsort_idx hk1_lt hiv_lt hk1_le_iv
          _ = ⟨v⟩ := hiv_eq
    -- Hence `cellLCA L[k].pt L[k + 1].pt = some c`!
    obtain ⟨l, hl, hcl⟩ := cellLCA_of_common_ancestor hck hck1
    refine ⟨k, hk1_lt, ?_⟩
    rw [hl]
    congr 1
    -- Show `l = c`
    have hlc_le : l.level ≤ c.level := (DiscPoint.isAncestorOrEq_iff.mp hcl).1
    rcases eq_or_lt_of_le hlc_le with hlev_eq | hlt_l
    · have := (DiscPoint.isAncestorOrEq_iff.mp hcl).2
      have h0 : (c.level - l.level).toNat = 0 := by omega
      rw [h0, DiscPoint.ancestor_zero] at this
      exact this
    · exfalso
      have hlk := (cellLCA_spec hl).1
      have hlk1 := (cellLCA_spec hl).2.1
      have hu1_l : DiscPoint.IsAncestorOrEq u₁ l := by
        have hu1_lev : u₁.level = c.level - 1 := by simp [u₁]; omega
        have hl_le : l.level ≤ u₁.level := by omega
        have hlk' := DiscPoint.isAncestorOrEq_iff.mp hlk
        have huk' := DiscPoint.isAncestorOrEq_iff.mp hk_u1.2
        rw [DiscPoint.isAncestorOrEq_iff]
        refine ⟨hl_le, ?_⟩
        have hsum : (l.level - L[k].pt.level).toNat + (u₁.level - l.level).toNat =
            (u₁.level - L[k].pt.level).toNat := by omega
        calc l.ancestor (u₁.level - l.level).toNat
            = (L[k].pt.ancestor (l.level - L[k].pt.level).toNat).ancestor
                (u₁.level - l.level).toNat := by rw [hlk'.2]
          _ = L[k].pt.ancestor ((l.level - L[k].pt.level).toNat + (u₁.level - l.level).toNat) :=
              (DiscPoint.ancestor_add ..).symm
          _ = u₁ := by rw [hsum, huk'.2]
      exact hk1_not_u1 (hu1_l.trans hlk1)

/-! ### Genuine `TimeM ℕ` binary search over sorted arrays -/

/-- Auxiliary binary search on `[lo, hi)` returning the first index where `p` becomes `false`. -/
def binarySearchAux {α : Type*} [Inhabited α] (arr : Array α) (p : α → Bool)
    (lo hi : ℕ) : TimeM ℕ ℕ :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    do
      TimeM.tick 1
      if p (arr[mid]!) then binarySearchAux arr p (mid + 1) hi
      else binarySearchAux arr p lo mid
  else pure lo
termination_by hi - lo

/-- Genuine `TimeM ℕ` binary search over `arr`: returns the first index `idx ≤ arr.size` where
the antitone predicate `p` becomes `false`, in at most `Nat.clog 2 (arr.size + 1)` ticks. -/
def binarySearchM {α : Type*} [Inhabited α] (arr : Array α) (p : α → Bool) : TimeM ℕ ℕ :=
  binarySearchAux arr p 0 arr.size

theorem binarySearchAux_bounds {α : Type*} [Inhabited α] (arr : Array α) (p : α → Bool)
    (lo hi : ℕ) (hle : lo ≤ hi) :
    lo ≤ (binarySearchAux arr p lo hi).ret ∧ (binarySearchAux arr p lo hi).ret ≤ hi := by
  induction d : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    unfold binarySearchAux
    split_ifs with hlt
    · simp only [TimeM.ret_bind]
      set mid := (lo + hi) / 2
      split_ifs with hp
      · have hsub := ih (hi - (mid + 1)) (by omega) (mid + 1) hi (by omega) rfl
        omega
      · have hsub := ih (mid - lo) (by omega) lo mid (by omega) rfl
        omega
    · simp only [TimeM.ret_pure]; omega

theorem binarySearchAux_correct {α : Type*} [Inhabited α] (arr : Array α) (p : α → Bool)
    (hanti : ∀ i j, i ≤ j → j < arr.size → p (arr[j]!) = true → p (arr[i]!) = true)
    (lo hi : ℕ) (hle : lo ≤ hi) (hhi : hi ≤ arr.size)
    (hlo_true : ∀ i < lo, p (arr[i]!) = true)
    (hhi_false : ∀ i, hi ≤ i → i < arr.size → p (arr[i]!) = false) :
    let idx := (binarySearchAux arr p lo hi).ret
    (∀ i < idx, p (arr[i]!) = true) ∧ (∀ i, idx ≤ i → i < arr.size → p (arr[i]!) = false) := by
  induction d : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    unfold binarySearchAux
    split_ifs with hlt
    · simp only [TimeM.ret_bind]
      set mid := (lo + hi) / 2
      split_ifs with hp
      · apply ih (hi - (mid + 1)) (by omega) (mid + 1) hi (by omega) hhi _ hhi_false rfl
        intro i hi'
        exact hanti i mid (by omega) (by omega) hp
      · have hmid_false : p (arr[mid]!) = false := Bool.eq_false_iff.mpr hp
        apply ih (mid - lo) (by omega) lo mid (by omega) (by omega) hlo_true _ rfl
        intro i hi1 hi2
        by_contra hne
        have ht : p (arr[i]!) = true := Bool.eq_true_of_not_eq_false hne
        have := hanti mid i hi1 hi2 ht
        rw [hmid_false] at this
        cases this
    · simp only [TimeM.ret_pure]
      have heq : lo = hi := by omega
      subst heq
      exact ⟨hlo_true, hhi_false⟩

theorem binarySearchAux_time {α : Type*} [Inhabited α] (arr : Array α) (p : α → Bool)
    (lo hi : ℕ) : (binarySearchAux arr p lo hi).time ≤ Nat.clog 2 (hi - lo + 1) := by
  induction d : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    unfold binarySearchAux
    split_ifs with hlt
    · simp only [TimeM.time_bind, TimeM.time_tick]
      set mid := (lo + hi) / 2
      have hhalf := TimeM.clog2_half_le (hi - lo + 1)
      have hpos : 1 ≤ Nat.clog 2 (hi - lo + 1) := by
        have hlt1 : 1 < hi - lo + 1 := by omega
        exact Nat.clog_pos one_lt_two hlt1
      rw [← d]
      split_ifs with hp
      · have hsub := ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl
        have hmono : Nat.clog 2 (hi - (mid + 1) + 1) ≤ Nat.clog 2 ((hi - lo + 1 + 1) / 2) :=
          Nat.clog_monotone 2 (by omega)
        omega
      · have hsub := ih (mid - lo) (by omega) lo mid rfl
        have hmono : Nat.clog 2 (mid - lo + 1) ≤ Nat.clog 2 ((hi - lo + 1 + 1) / 2) :=
          Nat.clog_monotone 2 (by omega)
        omega
    · simp only [TimeM.time_pure]; omega

theorem binarySearchM_bounds {α : Type*} [Inhabited α] (arr : Array α) (p : α → Bool) :
    (binarySearchM arr p).ret ≤ arr.size :=
  (binarySearchAux_bounds arr p 0 arr.size (Nat.zero_le _)).2

theorem binarySearchM_correct {α : Type*} [Inhabited α] (arr : Array α) (p : α → Bool)
    (hanti : ∀ i j, i ≤ j → j < arr.size → p (arr[j]!) = true → p (arr[i]!) = true) :
    let idx := (binarySearchM arr p).ret
    (∀ i < idx, p (arr[i]!) = true) ∧ (∀ i, idx ≤ i → i < arr.size → p (arr[i]!) = false) :=
  binarySearchAux_correct arr p hanti 0 arr.size (Nat.zero_le _) le_rfl
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h1 h2 => absurd h2 (not_lt_of_ge h1))

theorem binarySearchM_time {α : Type*} [Inhabited α] (arr : Array α) (p : α → Bool) :
    (binarySearchM arr p).time ≤ Nat.clog 2 (arr.size + 1) := by
  simpa [binarySearchM] using binarySearchAux_time arr p 0 arr.size

instance instInhabitedZOrderKey {D : ℕ} : Inhabited (ZOrderKey D) := ⟨⟨default⟩⟩

/-! ### Compressed Quadtree structure, regions, and exact partition (`main.tex:822-865`) -/

/-- Deduplicate an already sorted list in linear time `TimeM ℕ`. -/
def dedupSortedM {α : Type*} [DecidableEq α] : List α → TimeM ℕ (List α)
  | [] => pure []
  | [x] => do TimeM.tick 1; pure [x]
  | x :: y :: rest => do
    TimeM.tick 1
    let tail ← dedupSortedM (y :: rest)
    if x = y then pure tail else pure (x :: tail)

theorem dedupSortedM_time {α : Type*} [DecidableEq α] (l : List α) :
    (dedupSortedM l).time ≤ l.length := by
  induction l with
  | nil => simp [dedupSortedM]
  | cons x xs ih =>
    cases xs with
    | nil => simp [dedupSortedM]
    | cons y rest =>
      simp only [dedupSortedM, TimeM.time_bind, TimeM.time_tick, List.length_cons] at ih ⊢
      split_ifs <;> simp only [TimeM.time_pure] <;> omega

theorem dedupSortedM_mem {α : Type*} [DecidableEq α] (l : List α) (z : α) :
    z ∈ (dedupSortedM l).ret ↔ z ∈ l := by
  induction l with
  | nil => simp [dedupSortedM]
  | cons x xs ih =>
    cases xs with
    | nil => simp [dedupSortedM]
    | cons y rest =>
      simp only [dedupSortedM, TimeM.ret_bind]
      split_ifs with hxy
      · simp only [TimeM.ret_pure, ih, hxy, List.mem_cons]
        tauto
      · simp only [TimeM.ret_pure, List.mem_cons, ih]

theorem dedupSortedM_length_le {α : Type*} [DecidableEq α] (l : List α) :
    (dedupSortedM l).ret.length ≤ l.length := by
  induction l with
  | nil => simp [dedupSortedM]
  | cons x xs ih =>
    cases xs with
    | nil => simp [dedupSortedM]
    | cons y rest =>
      simp only [dedupSortedM, TimeM.ret_bind, List.length_cons] at ih ⊢
      split_ifs <;> simp only [TimeM.ret_pure, List.length_cons] <;> omega

theorem dedupSortedM_strictly_sorted {α : Type*} [LinearOrder α] :
    ∀ (l : List α), List.Pairwise (· ≤ ·) l → List.Pairwise (· < ·) (dedupSortedM l).ret
  | [], _ => by simp [dedupSortedM]
  | [x], _ => by simp [dedupSortedM]
  | x :: y :: rest, hs => by
    simp only [dedupSortedM, TimeM.ret_bind]
    have htail := dedupSortedM_strictly_sorted (y :: rest) (List.pairwise_cons.mp hs).2
    split_ifs with hxy
    · simpa using htail
    · simp only [TimeM.ret_pure, List.pairwise_cons]
      refine ⟨?_, htail⟩
      intro z hz
      rw [dedupSortedM_mem] at hz
      have hxy_le : x ≤ y := (List.pairwise_cons.mp hs).1 y (List.mem_cons_self ..)
      have hxy_lt : x < y := lt_of_le_of_ne hxy_le hxy
      rcases List.mem_cons.mp hz with rfl | hrest
      · exact hxy_lt
      · exact lt_of_lt_of_le hxy_lt
          ((List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 z hrest)

/-- Compute the list of adjacent LCAs of a sorted list in linear time `TimeM ℕ`. -/
def adjLCAsM {D : ℕ} : List (ZOrderKey D) → TimeM ℕ (List (ZOrderKey D))
  | [] => pure []
  | [_] => pure []
  | x :: y :: rest => do
    TimeM.tick 1
    let tail ← adjLCAsM (y :: rest)
    match cellLCA x.pt y.pt with
    | some c => pure (⟨c⟩ :: tail)
    | none => pure tail

theorem adjLCAsM_time {D : ℕ} (l : List (ZOrderKey D)) :
    (adjLCAsM l).time ≤ l.length := by
  induction l with
  | nil => simp [adjLCAsM]
  | cons x xs ih =>
    cases xs with
    | nil => simp [adjLCAsM]
    | cons y rest =>
      simp only [adjLCAsM, TimeM.time_bind, TimeM.time_tick, List.length_cons] at ih ⊢
      cases cellLCA x.pt y.pt <;> simp only [TimeM.time_pure] <;> omega

theorem adjLCAsM_length_le {D : ℕ} (l : List (ZOrderKey D)) :
    (adjLCAsM l).ret.length ≤ l.length - 1 := by
  induction l with
  | nil => simp [adjLCAsM]
  | cons x xs ih =>
    cases xs with
    | nil => simp [adjLCAsM]
    | cons y rest =>
      simp only [adjLCAsM, TimeM.ret_bind, List.length_cons] at ih ⊢
      cases cellLCA x.pt y.pt <;> simp only [TimeM.ret_pure, List.length_cons] <;> omega

theorem mem_adjLCAsM_iff {D : ℕ} (l : List (ZOrderKey D)) (z : ZOrderKey D) :
    z ∈ (adjLCAsM l).ret ↔
      ∃ i : ℕ, ∃ h : i + 1 < l.length, cellLCA l[i].pt l[i + 1].pt = some z.pt := by
  induction l with
  | nil => simp [adjLCAsM]
  | cons x xs ih =>
    cases xs with
    | nil => simp [adjLCAsM]
    | cons y rest =>
      simp only [adjLCAsM, TimeM.ret_bind]
      constructor
      · intro hz
        cases hlca : cellLCA x.pt y.pt with
        | none =>
          rw [hlca] at hz
          simp only [TimeM.ret_pure] at hz
          obtain ⟨i, hi, heq⟩ := ih.mp hz
          exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi, heq⟩
        | some c =>
          rw [hlca] at hz
          simp only [TimeM.ret_pure, List.mem_cons] at hz
          rcases hz with rfl | htail
          · exact ⟨0, by simp, hlca⟩
          · obtain ⟨i, hi, heq⟩ := ih.mp htail
            exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi, heq⟩
      · rintro ⟨i, hi, heq⟩
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          rw [heq]
          simp [TimeM.ret_pure]
        | succ j =>
          have hj : j + 1 < (y :: rest).length := by simpa using hi
          have hmem : z ∈ (adjLCAsM (y :: rest)).ret := ih.mpr ⟨j, hj, heq⟩
          cases cellLCA x.pt y.pt <;> simp [TimeM.ret_pure, hmem]


private theorem sorted_array_strictMono {α : Type*} [LinearOrder α] [Inhabited α] (arr : Array α)
    (hs : List.Pairwise (· < ·) arr.toList) {i j : ℕ}
    (hi : i < arr.size) (hj : j < arr.size) (hlt : i < j) :
    arr[i]! < arr[j]! := by
  have hi' : i < arr.toList.length := by simpa using hi
  have hj' : j < arr.toList.length := by simpa using hj
  have hget : arr.toList[i] < arr.toList[j] :=
    List.pairwise_iff_getElem.mp hs i j hi' hj' hlt
  have h1 : arr[i]! = arr.toList[i] := by simp [getElem!_pos, hi]
  have h2 : arr[j]! = arr.toList[j] := by simp [getElem!_pos, hj]
  rwa [h1, h2]

private theorem sorted_array_monotone {α : Type*} [LinearOrder α] [Inhabited α] (arr : Array α)
    (hs : List.Pairwise (· < ·) arr.toList) {i j : ℕ}
    (hi : i < arr.size) (hj : j < arr.size) (hle : i ≤ j) :
    arr[i]! ≤ arr[j]! := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (sorted_array_strictMono arr hs hi hj hlt).le

theorem sorted_array_card_eq {D : ℕ} (arr : Array (ZOrderKey D))
    (S : Finset (DiscPoint D))
    (hs : List.Pairwise (· < ·) arr.toList)
    (hmem : ∀ x : ZOrderKey D, x ∈ arr.toList ↔ x.pt ∈ S) :
    arr.size = S.card := by
  have hnd : arr.toList.Nodup := hs.imp (fun h => ne_of_lt h)
  have hnd_pt : (arr.toList.map ZOrderKey.pt).Nodup :=
    hnd.map (fun a b h => ZOrderKey.ext h)
  have hfin : (arr.toList.map ZOrderKey.pt).toFinset = S := by
    ext p
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hmem x).mp hx
    · intro hp; exact ⟨⟨p⟩, (hmem ⟨p⟩).mpr hp, rfl⟩
  rw [← hfin, List.toFinset_card_of_nodup hnd_pt, List.length_map, Array.length_toList]


/-- Predecessor lookup in a strictly sorted `ZOrderKey` array: returns the largest `x ∈ arr`
with `x ≤ key` (`none` if all elements are `> key`), in `≤ Nat.clog 2 (arr.size + 1)` ticks. -/
def predInSortedM {D : ℕ} (arr : Array (ZOrderKey D)) (key : ZOrderKey D) :
    TimeM ℕ (Option (DiscPoint D)) := do
  let idx ← binarySearchM arr (fun x => decide (x ≤ key))
  if idx = 0 then pure none
  else pure (some (arr[idx - 1]!).pt)

theorem predInSortedM_time {D : ℕ} (arr : Array (ZOrderKey D)) (key : ZOrderKey D) :
    (predInSortedM arr key).time ≤ Nat.clog 2 (arr.size + 1) := by
  unfold predInSortedM
  simp only [TimeM.time_bind]
  split_ifs <;> simp only [TimeM.time_pure, Nat.add_zero] <;> exact binarySearchM_time arr _

theorem predInSortedM_correct {D : ℕ} (arr : Array (ZOrderKey D))
    (hs : List.Pairwise (· < ·) arr.toList) (key : ZOrderKey D) :
    match (predInSortedM arr key).ret with
    | none => ∀ x ∈ arr.toList, key < x
    | some u =>
        (⟨u⟩ : ZOrderKey D) ∈ arr.toList ∧ (⟨u⟩ : ZOrderKey D) ≤ key ∧
        ∀ x ∈ arr.toList, x ≤ key → x ≤ ⟨u⟩ := by
  have hanti : ∀ i j, i ≤ j → j < arr.size →
      decide (arr[j]! ≤ key) = true → decide (arr[i]! ≤ key) = true := by
    intro i j hij hj hle
    rw [decide_eq_true_eq] at hle ⊢
    exact (sorted_array_monotone arr hs (lt_of_le_of_lt hij hj) hj hij).trans hle
  have hcor := binarySearchM_correct arr (fun x => decide (x ≤ key)) hanti
  have hbnd := binarySearchM_bounds arr (fun x => decide (x ≤ key))
  set idx := (binarySearchM arr (fun x => decide (x ≤ key))).ret
  unfold predInSortedM
  simp only [TimeM.ret_bind]
  split_ifs with h0
  · simp only [TimeM.ret_pure]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi_sz : i < arr.size := by simpa using hi
    have hfalse := hcor.2 i (by omega) hi_sz
    have hget : arr[i]! = arr.toList[i] := by simp [getElem!_pos, hi_sz]
    rw [hget, decide_eq_false_iff_not, not_le] at hfalse
    exact hfalse
  · simp only [TimeM.ret_pure]
    have hlt_idx : idx - 1 < arr.size := by omega
    have hget_u : arr[idx - 1]! = arr.toList[idx - 1]'(by simpa using hlt_idx) := by
      simp [getElem!_pos, hlt_idx]
    have hu_mem : arr[idx - 1]! ∈ arr.toList := by
      rw [hget_u]; exact List.getElem_mem _
    have hu_le : arr[idx - 1]! ≤ key := by
      have := hcor.1 (idx - 1) (by omega)
      rwa [decide_eq_true_eq] at this
    refine ⟨by simpa using hu_mem, by simpa using hu_le, fun x hx hxle => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi_sz : i < arr.size := by simpa using hi
    have hi_lt : i < idx := by
      by_contra hge
      push Not at hge
      have hfalse := hcor.2 i hge hi_sz
      have hget : arr[i]! = arr.toList[i] := by simp [getElem!_pos, hi_sz]
      rw [hget, decide_eq_false_iff_not] at hfalse
      exact hfalse hxle
    have hget : arr[i]! = arr.toList[i] := by simp [getElem!_pos, hi_sz]
    rw [← hget]
    exact sorted_array_monotone arr hs hi_sz hlt_idx (by omega)

/-- Successor lookup in a strictly sorted `ZOrderKey` array: returns the smallest `x ∈ arr`
with `key ≤ x` (`none` if all elements are `< key`), in `≤ Nat.clog 2 (arr.size + 1)` ticks. -/
def succInSortedM {D : ℕ} (arr : Array (ZOrderKey D)) (key : ZOrderKey D) :
    TimeM ℕ (Option (DiscPoint D)) := do
  let idx ← binarySearchM arr (fun x => decide (x < key))
  if idx < arr.size then pure (some (arr[idx]!).pt)
  else pure none

theorem succInSortedM_time {D : ℕ} (arr : Array (ZOrderKey D)) (key : ZOrderKey D) :
    (succInSortedM arr key).time ≤ Nat.clog 2 (arr.size + 1) := by
  unfold succInSortedM
  simp only [TimeM.time_bind]
  split_ifs <;> simp only [TimeM.time_pure, Nat.add_zero] <;> exact binarySearchM_time arr _

theorem succInSortedM_correct {D : ℕ} (arr : Array (ZOrderKey D))
    (hs : List.Pairwise (· < ·) arr.toList) (key : ZOrderKey D) :
    match (succInSortedM arr key).ret with
    | none => ∀ x ∈ arr.toList, x < key
    | some u =>
        (⟨u⟩ : ZOrderKey D) ∈ arr.toList ∧ key ≤ (⟨u⟩ : ZOrderKey D) ∧
        ∀ x ∈ arr.toList, key ≤ x → (⟨u⟩ : ZOrderKey D) ≤ x := by
  have hanti : ∀ i j, i ≤ j → j < arr.size →
      decide (arr[j]! < key) = true → decide (arr[i]! < key) = true := by
    intro i j hij hj hlt
    rw [decide_eq_true_eq] at hlt ⊢
    exact lt_of_le_of_lt (sorted_array_monotone arr hs (lt_of_le_of_lt hij hj) hj hij) hlt
  have hcor := binarySearchM_correct arr (fun x => decide (x < key)) hanti
  have hbnd := binarySearchM_bounds arr (fun x => decide (x < key))
  set idx := (binarySearchM arr (fun x => decide (x < key))).ret
  unfold succInSortedM
  simp only [TimeM.ret_bind]
  split_ifs with hlt
  · simp only [TimeM.ret_pure]
    have hlt' : idx < arr.size := hlt
    have hget_u : arr[idx]! = arr.toList[idx]'(by simpa using hlt') := by
      simp [getElem!_pos, hlt']
    have hu_mem : arr[idx]! ∈ arr.toList := by
      rw [hget_u]; exact List.getElem_mem _
    have hu_ge : key ≤ arr[idx]! := by
      have := hcor.2 idx le_rfl hlt'
      rwa [decide_eq_false_iff_not, not_lt] at this
    refine ⟨by simpa using hu_mem, by simpa using hu_ge, fun x hx hxge => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi_sz : i < arr.size := by simpa using hi
    have hi_ge : idx ≤ i := by
      by_contra hlt''
      push Not at hlt''
      have htrue := hcor.1 i hlt''
      have hget : arr[i]! = arr.toList[i] := by simp [getElem!_pos, hi_sz]
      rw [hget, decide_eq_true_eq] at htrue
      exact not_lt_of_ge hxge htrue
    have hget : arr[i]! = arr.toList[i] := by simp [getElem!_pos, hi_sz]
    rw [← hget]
    exact sorted_array_monotone arr hs hlt' hi_sz hi_ge
  · simp only [TimeM.ret_pure]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi_sz : i < arr.size := by simpa using hi
    have htrue := hcor.1 i (by omega)
    have hget : arr[i]! = arr.toList[i] := by simp [getElem!_pos, hi_sz]
    rwa [hget, decide_eq_true_eq] at htrue


end Papers.arxiv_2402_14604
