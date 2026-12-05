module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Arithmetic and
   $k$-maximality of the cyclic free magma", arXiv:2407.17692 (v1),
   https://arxiv.org/abs/2407.17692, DOI: https://doi.org/10.1007/s00012-019-0608-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2407_17692.FreeMagma

/-!
# Unidecomposable Magmas and Characterization of Free Magmas

This module formalizes the Levi-type characterization of free magmas and its sharpness examples
in Section 2 of Carles Cardó, *Arithmetic and
$k$-maximality of the cyclic free magma* (`arXiv:2407.17692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17692.AddMagma.IsUnidecomposable`,
  `Papers.arxiv_2407_17692.AddMagma.gradePiece`,
  `Papers.arxiv_2407_17692.AddMagma.freeAddMagmaIndecompEquiv`,
  `Papers.arxiv_2407_17692.AddMagma.isFree_iff_isGraded_and_isUnidecomposable`
- `Papers.arxiv_2407_17692.AddMagma.not_isGraded_unit`,
  `Papers.arxiv_2407_17692.AddMagma.subsingleton_of_finite_of_isUnidecomposable`,
  `Papers.arxiv_2407_17692.AddMagma.InfBinaryTree`,
  `Papers.arxiv_2407_17692.AddMagma.not_isGraded_infBinaryTree`,
  `Papers.arxiv_2407_17692.AddMagma.not_isFree_infBinaryTree`
- `Papers.arxiv_2407_17692.AddMagma.instIsFreeProd`,
  `Papers.arxiv_2407_17692.FreeAddMagma.isFree_prod`

## Source correspondence

- `\label{CharactFree}`: `AddMagma.IsUnidecomposable`, `AddMagma.gradePiece`,
  `AddMagma.freeAddMagmaIndecompEquiv`, `AddMagma.isFree_iff_isGraded_and_isUnidecomposable`,
  `AddMagma.not_isGraded_unit`, `AddMagma.subsingleton_of_finite_of_isUnidecomposable`,
  `AddMagma.InfBinaryTree`, `AddMagma.not_isGraded_infBinaryTree`.
- `\label{CartesianProd}`: `AddMagma.instIsFreeProd`, `FreeAddMagma.isFree_prod`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

universe u v

/-! ### Part 3: Unidecomposable magmas and Levi-type characterization of free magmas -/

namespace AddMagma

/-- An additive magma `M` is unidecomposable if `x + y = x' + y'` implies `x = x'` and `y = y'`,
equivalently addition `M × M → M` is injective. -/
class IsUnidecomposable (M : Type*) [Add M] : Prop where
  /-- Injectivity of addition in both arguments jointly. -/
  add_inj : ∀ ⦃x y x' y' : M⦄, x + y = x' + y' → x = x' ∧ y = y'

theorem isUnidecomposable_def (M : Type*) [Add M] :
    IsUnidecomposable M ↔ ∀ ⦃x y x' y' : M⦄, x + y = x' + y' → x = x' ∧ y = y' :=
  ⟨fun h ↦ h.add_inj, fun h ↦ ⟨h⟩⟩

theorem isUnidecomposable_iff {M : Type*} [Add M] :
    IsUnidecomposable M ↔ ∀ ⦃x y x' y' : M⦄, x + y = x' + y' → x = x' ∧ y = y' :=
  isUnidecomposable_def M

theorem add_eq_add_iff {M : Type*} [Add M] [IsUnidecomposable M] {x y x' y' : M} :
    x + y = x' + y' ↔ x = x' ∧ y = y' :=
  ⟨fun h ↦ IsUnidecomposable.add_inj h, fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩

/-- Pulling back `IsUnidecomposable` along an injective magma homomorphism. -/
theorem IsUnidecomposable.of_injective {M N : Type*} [Add M] [Add N] [IsUnidecomposable M]
    {f : N →ₙ+ M} (hf : Function.Injective f) : IsUnidecomposable N :=
  ⟨fun _ _ _ _ h ↦
    let ⟨h1, h2⟩ := IsUnidecomposable.add_inj (by simpa only [map_add] using congrArg f h)
    ⟨hf h1, hf h2⟩⟩

/-- Transferring `IsUnidecomposable` across an additive equivalence. -/
theorem IsUnidecomposable.of_addEquiv {M N : Type*} [Add M] [Add N] [IsUnidecomposable M]
    (e : M ≃+ N) : IsUnidecomposable N :=
  IsUnidecomposable.of_injective (f := e.symm.toAddHom) e.symm.injective

/-- Direct products of unidecomposable magmas are unidecomposable. -/
instance instIsUnidecomposableProd {M N : Type*} [Add M] [Add N]
    [IsUnidecomposable M] [IsUnidecomposable N] : IsUnidecomposable (M × N) :=
  ⟨fun _ _ _ _ h ↦
    let ⟨h1, h2⟩ := Prod.mk.inj h
    let ⟨hx1, hy1⟩ := IsUnidecomposable.add_inj h1
    let ⟨hx2, hy2⟩ := IsUnidecomposable.add_inj h2
    ⟨Prod.ext hx1 hx2, Prod.ext hy1 hy2⟩⟩

/-- Every submagma of a unidecomposable magma is unidecomposable. -/
instance instIsUnidecomposableSubtype {M : Type*} [Add M] [IsUnidecomposable M]
    (N : AddSubsemigroup M) : IsUnidecomposable N :=
  IsUnidecomposable.of_injective (f := AddMemClass.subtype N) Subtype.val_injective

end AddMagma

/-- Every free additive magma is unidecomposable. -/
instance FreeAddMagma.instIsUnidecomposable (X : Type u) :
    AddMagma.IsUnidecomposable (FreeAddMagma X) :=
  ⟨fun _ _ _ _ h ↦ FreeAddMagma.add_inj.mp h⟩

/-- Additive equivalences preserve `AddMagma.IsUnidecomposable`. -/
theorem AddEquiv.isUnidecomposable_iff {M N : Type*} [Add M] [Add N] (e : M ≃+ N) :
    AddMagma.IsUnidecomposable M ↔ AddMagma.IsUnidecomposable N :=
  ⟨fun _ ↦ AddMagma.IsUnidecomposable.of_addEquiv e,
    fun _ ↦ AddMagma.IsUnidecomposable.of_addEquiv e.symm⟩

namespace AddMagma

section LeviCharacterization

/-- Recursive decomposition pieces `M_n` of an additive magma `M`: `gradePiece M 1` consists of
indecomposable elements `M \ (M + M)`, and `gradePiece M (n + 2)` is the union of
`gradePiece M k + gradePiece M (n + 2 - k)` for `1 ≤ k ≤ n + 1`. -/
def gradePiece (M : Type*) [Add M] : ℕ → Set M
  | 0 => ∅
  | 1 => Set.univ \ (Set.univ + Set.univ)
  | n + 2 => ⋃ k ∈ Finset.Icc 1 (n + 1), gradePiece M k + gradePiece M (n + 2 - k)
termination_by n => n
decreasing_by
  all_goals
    rw [Finset.mem_Icc] at *
    omega

@[simp]
theorem gradePiece_zero (M : Type*) [Add M] : gradePiece M 0 = ∅ := by rw [gradePiece]

@[simp]
theorem gradePiece_one (M : Type*) [Add M] :
    gradePiece M 1 = Set.univ \ (Set.univ + Set.univ) := by rw [gradePiece]

theorem gradePiece_add_two (M : Type*) [Add M] (n : ℕ) :
    gradePiece M (n + 2) =
      ⋃ k ∈ Finset.Icc 1 (n + 1), gradePiece M k + gradePiece M (n + 2 - k) := by
  rw [gradePiece]

@[grind =]
theorem mem_gradePiece_one_iff {M : Type*} [Add M] {x : M} :
    x ∈ gradePiece M 1 ↔ ∀ y z : M, x ≠ y + z := by
  simp only [gradePiece_one, Set.mem_sdiff, Set.mem_univ, Set.mem_add, true_and]
  push Not
  exact ⟨fun h y z hyz ↦ h y z hyz.symm, fun h y z hyz ↦ h y z hyz.symm⟩

private theorem add_mem_gradePiece {M : Type*} [Add M] {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    {x y : M} (hx : x ∈ gradePiece M i) (hy : y ∈ gradePiece M j) :
    x + y ∈ gradePiece M (i + j) := by
  obtain ⟨m, hm⟩ : ∃ m, i + j = m + 2 := ⟨i + j - 2, by omega⟩
  rw [hm, gradePiece_add_two, Set.mem_iUnion₂]
  refine ⟨i, Finset.mem_Icc.mpr ⟨hi, by omega⟩, ?_⟩
  have hsub : m + 2 - i = j := by omega
  rw [hsub]
  exact Set.mem_add.mpr ⟨x, hx, y, hy, rfl⟩

private theorem exists_add_of_mem_gradePiece_add_two {M : Type*} [Add M] {n : ℕ} {x : M}
    (hx : x ∈ gradePiece M (n + 2)) :
    ∃ k ∈ Finset.Icc 1 (n + 1), ∃ a ∈ gradePiece M k, ∃ b ∈ gradePiece M (n + 2 - k),
      a + b = x := by
  rw [gradePiece_add_two, Set.mem_iUnion₂] at hx
  obtain ⟨k, hk, hmem⟩ := hx
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hmem
  exact ⟨k, hk, a, ha, b, hb, hab⟩

/-- In any graded magma `M`, the recursive pieces `gradePiece M n` (`n ≥ 1`) cover `M`. -/
theorem biUnion_gradePiece (M : Type*) [Add M] [IsGraded M] :
    ⋃ n ∈ {n : ℕ | 1 ≤ n}, gradePiece M n = Set.univ := by
  obtain ⟨ℓ, hℓ⟩ := IsGraded.exists_isGradation (M := M)
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  suffices ∀ m (y : M), ℓ y = m → ∃ n, 1 ≤ n ∧ y ∈ gradePiece M n by
    obtain ⟨n, hn, hxn⟩ := this (ℓ x) x rfl
    exact ⟨n, hn, hxn⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro y hy
    by_cases hdec : ∃ a b : M, y = a + b
    · obtain ⟨a, b, rfl⟩ := hdec
      have ha : ℓ a < m := hy ▸ hℓ.lt_add_left a b
      have hb : ℓ b < m := hy ▸ hℓ.lt_add_right a b
      obtain ⟨i, hi, hai⟩ := ih (ℓ a) ha a rfl
      obtain ⟨j, hj, hbj⟩ := ih (ℓ b) hb b rfl
      exact ⟨i + j, by omega, add_mem_gradePiece hi hj hai hbj⟩
    · push Not at hdec
      exact ⟨1, le_rfl, mem_gradePiece_one_iff.mpr hdec⟩

/-- In any unidecomposable magma `M`, the pieces `gradePiece M n` (`n ≥ 1`) are pairwise
disjoint. -/
theorem pairwiseDisjoint_gradePiece (M : Type*) [Add M] [IsUnidecomposable M] :
    {n : ℕ | 1 ≤ n}.PairwiseDisjoint (gradePiece M) := by
  suffices ∀ m i j, max i j = m → 1 ≤ i → 1 ≤ j →
      (gradePiece M i ∩ gradePiece M j).Nonempty → i = j by
    intro i hi j hj hij
    change Disjoint (gradePiece M i) (gradePiece M j)
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    exact hij (this (max i j) i j rfl hi hj (Set.nonempty_iff_ne_empty.mpr hne))
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro i j hmax hi hj ⟨x, hxi, hxj⟩
    match i, j with
    | 1, 1 => rfl
    | 1, n + 2 =>
      obtain ⟨_, _, a, _, b, _, rfl⟩ := exists_add_of_mem_gradePiece_add_two hxj
      exact (mem_gradePiece_one_iff.mp hxi a b rfl).elim
    | n + 2, 1 =>
      obtain ⟨_, _, a, _, b, _, rfl⟩ := exists_add_of_mem_gradePiece_add_two hxi
      exact (mem_gradePiece_one_iff.mp hxj a b rfl).elim
    | n + 2, n' + 2 =>
      obtain ⟨k, hk, a, ha, b, hb, hab⟩ := exists_add_of_mem_gradePiece_add_two hxi
      obtain ⟨k', hk', a', ha', b', hb', hab'⟩ := exists_add_of_mem_gradePiece_add_two hxj
      rw [Finset.mem_Icc] at hk hk'
      obtain ⟨rfl, rfl⟩ := IsUnidecomposable.add_inj (hab.trans hab'.symm)
      have hm1 : max k k' < m := by omega
      have hkk' : k = k' := ih (max k k') hm1 k k' rfl hk.1 hk'.1 ⟨a, ha, ha'⟩
      have hm2 : max (n + 2 - k) (n' + 2 - k') < m := by omega
      have hrem : n + 2 - k = n' + 2 - k' :=
        ih _ hm2 (n + 2 - k) (n' + 2 - k') rfl (by omega) (by omega) ⟨b, hb, hb'⟩
      omega

private theorem lift_indecomp_mem_gradePiece {M : Type u} [Add M]
    (t : FreeAddMagma {x : M // ∀ y z : M, x ≠ y + z}) :
    _root_.FreeAddMagma.lift Subtype.val t ∈ gradePiece M t.length := by
  induction t with
  | ih1 x => exact mem_gradePiece_one_iff.mpr x.2
  | ih2 u v ihu ihv => exact add_mem_gradePiece u.length_pos v.length_pos ihu ihv

private theorem lift_indecomp_injective {M : Type u} [Add M] [IsUnidecomposable M] :
    Function.Injective
      (_root_.FreeAddMagma.lift (Subtype.val : {x : M // ∀ y z : M, x ≠ y + z} → M)) := by
  let f := _root_.FreeAddMagma.lift (Subtype.val : {x : M // ∀ y z : M, x ≠ y + z} → M)
  have hdisj := pairwiseDisjoint_gradePiece M
  suffices ∀ n (t t' : FreeAddMagma {x : M // ∀ y z : M, x ≠ y + z}),
      t.length = n → f t = f t' → t = t' from fun t t' h ↦ this t.length t t' rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t t' htn hft
    have hlen : t.length = t'.length := by
      by_contra hne
      have hd := hdisj t.length_pos t'.length_pos hne
      exact Set.disjoint_left.mp hd (lift_indecomp_mem_gradePiece t)
        (hft ▸ lift_indecomp_mem_gradePiece t')
    revert htn hft hlen
    refine _root_.FreeAddMagma.recOnAdd t (fun x ↦ ?_) fun u v _ _ ↦ ?_
    · refine _root_.FreeAddMagma.recOnAdd t' (fun x' _ hft _ ↦ ?_) fun u' v' _ _ _ _ hlen ↦ ?_
      · exact congrArg _root_.FreeAddMagma.of (Subtype.ext hft)
      · have hu' := u'.length_pos
        have hv' := v'.length_pos
        simp only [FreeAddMagma.length_of, FreeAddMagma.length_add] at hlen
        omega
    · refine _root_.FreeAddMagma.recOnAdd t' (fun x' _ _ hlen ↦ ?_) fun u' v' _ _ htn hft _ ↦ ?_
      · have hu := u.length_pos
        have hv := v.length_pos
        simp only [FreeAddMagma.length_of, FreeAddMagma.length_add] at hlen
        omega
      · obtain ⟨hfu, hfv⟩ := IsUnidecomposable.add_inj (by simpa only [map_add] using hft)
        have hu_lt : u.length < n := by
          have hv := v.length_pos
          simp only [FreeAddMagma.length_add] at htn
          omega
        have hv_lt : v.length < n := by
          have hu := u.length_pos
          simp only [FreeAddMagma.length_add] at htn
          omega
        rw [ih u.length hu_lt u u' rfl hfu, ih v.length hv_lt v v' rfl hfv]

private theorem lift_indecomp_surjective {M : Type u} [Add M] [IsGraded M] :
    Function.Surjective
      (_root_.FreeAddMagma.lift (Subtype.val : {x : M // ∀ y z : M, x ≠ y + z} → M)) := by
  let f := _root_.FreeAddMagma.lift (Subtype.val : {x : M // ∀ y z : M, x ≠ y + z} → M)
  have hpiece : ∀ n, 1 ≤ n → ∀ m ∈ gradePiece M n, ∃ t, f t = m := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn m hm
      match n with
      | 0 => omega
      | 1 => exact ⟨_root_.FreeAddMagma.of ⟨m, mem_gradePiece_one_iff.mp hm⟩, rfl⟩
      | n' + 2 =>
        obtain ⟨k, hk, a, ha, b, hb, rfl⟩ := exists_add_of_mem_gradePiece_add_two hm
        rw [Finset.mem_Icc] at hk
        obtain ⟨u, rfl⟩ := ih k (by omega) hk.1 a ha
        obtain ⟨v, rfl⟩ := ih (n' + 2 - k) (by omega) (by omega) b hb
        exact ⟨u + v, map_add f u v⟩
  intro m
  have hm : m ∈ ⋃ n ∈ {n : ℕ | 1 ≤ n}, gradePiece M n := by
    rw [biUnion_gradePiece M]
    exact Set.mem_univ m
  rw [Set.mem_iUnion₂] at hm
  obtain ⟨n, hn, hmn⟩ := hm
  exact hpiece n hn m hmn

/-- Canonical additive isomorphism from the free magma on the indecomposable elements
`{x : M // ∀ y z : M, x ≠ y + z}` onto a graded unidecomposable magma `M`. -/
noncomputable def freeAddMagmaIndecompEquiv (M : Type u) [Add M]
    [IsGraded M] [IsUnidecomposable M] :
    FreeAddMagma {x : M // ∀ y z : M, x ≠ y + z} ≃+ M :=
  AddEquiv.ofBijective (_root_.FreeAddMagma.lift Subtype.val)
    (by exact ⟨lift_indecomp_injective, lift_indecomp_surjective⟩)

@[simp]
theorem freeAddMagmaIndecompEquiv_apply (M : Type u) [Add M]
    [IsGraded M] [IsUnidecomposable M]
    (t : FreeAddMagma {x : M // ∀ y z : M, x ≠ y + z}) :
    freeAddMagmaIndecompEquiv M t = _root_.FreeAddMagma.lift Subtype.val t := rfl

/-- Characterization of free additive magmas: an additive magma `M` is free if and only if
it is graded and unidecomposable. -/
theorem isFree_iff_isGraded_and_isUnidecomposable (M : Type u) [Add M] :
    IsFree M ↔ IsGraded M ∧ IsUnidecomposable M := by
  refine ⟨fun h ↦ ?_, fun ⟨hG, hU⟩ ↦ ?_⟩
  · obtain ⟨X, ⟨e⟩⟩ := h.exists_addEquiv
    exact ⟨IsGraded.of_addEquiv e, IsUnidecomposable.of_addEquiv e⟩
  · exact ⟨⟨{x : M // ∀ y z : M, x ≠ y + z}, ⟨freeAddMagmaIndecompEquiv M⟩⟩⟩

end LeviCharacterization

/-! ### Part 4: Counterexamples and direct products -/

section ExamplesAndProducts

/-- The singleton magma `Unit` is unidecomposable. -/
instance instIsUnidecomposableUnit : IsUnidecomposable Unit :=
  ⟨fun _ _ _ _ _ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The singleton magma `Unit` is not graded because `() + () = ()`. -/
theorem not_isGraded_unit : ¬ IsGraded Unit := not_isGraded_of_add_eq_self (x := ()) rfl

/-- The singleton magma `Unit` is not free. -/
theorem not_isFree_unit : ¬ IsFree Unit := by
  rw [isFree_iff_isGraded_and_isUnidecomposable]
  exact fun h ↦ not_isGraded_unit h.1

/-- Every finite unidecomposable magma has at most one element: if `|M| > 1`, then `|M × M| > |M|`
prevents addition `M × M → M` from being injective. -/
theorem subsingleton_of_finite_of_isUnidecomposable (M : Type*) [Add M] [Finite M]
    [IsUnidecomposable M] : Subsingleton M := by
  classical
  cases nonempty_fintype M
  have hinj : Function.Injective (fun p : M × M ↦ p.1 + p.2) := fun p q hpq ↦ by
    obtain ⟨h1, h2⟩ := IsUnidecomposable.add_inj hpq
    exact Prod.ext h1 h2
  have hcard : Fintype.card M * Fintype.card M ≤ Fintype.card M := by
    simpa [Fintype.card_prod] using Fintype.card_le_of_injective _ hinj
  refine Fintype.card_le_one_iff_subsingleton.mp (Nat.le_of_not_lt fun hgt ↦ ?_)
  have hlt := Nat.mul_lt_mul_of_pos_left hgt (by omega : 0 < Fintype.card M)
  omega

/-- Every nonempty finite unidecomposable magma has cardinality `1`. -/
theorem card_eq_one_of_finite_of_isUnidecomposable (M : Type*) [Add M] [Finite M] [Nonempty M]
    [IsUnidecomposable M] : Nat.card M = 1 :=
  have := subsingleton_of_finite_of_isUnidecomposable M
  Nat.card_eq_one_iff_unique.mpr ⟨‹Subsingleton M›, ‹Nonempty M›⟩

/-- Predicate characterizing prefix-closed nonempty full binary tree subsets of `List Bool` of
finite or infinite depth. -/
def IsInfBinaryTreeSet (T : Set (List Bool)) : Prop :=
  [] ∈ T ∧ (∀ w b, w ++ [b] ∈ T → w ∈ T) ∧ ∀ w, w ++ [false] ∈ T ↔ w ++ [true] ∈ T

theorem isInfBinaryTreeSet_def (T : Set (List Bool)) :
    IsInfBinaryTreeSet T =
      ([] ∈ T ∧ (∀ w b, w ++ [b] ∈ T → w ∈ T) ∧ ∀ w, w ++ [false] ∈ T ↔ w ++ [true] ∈ T) := rfl

@[simp, grind =]
theorem isInfBinaryTreeSet_iff {T : Set (List Bool)} :
    IsInfBinaryTreeSet T ↔
      [] ∈ T ∧ (∀ w b, w ++ [b] ∈ T → w ∈ T) ∧ ∀ w, w ++ [false] ∈ T ↔ w ++ [true] ∈ T :=
  Iff.rfl

/-- The magma of nonempty full binary trees of finite or infinite depth, modeled as prefix-closed
subsets `T : Set (List Bool)` containing `[]` in which left and right children coexist. -/
def InfBinaryTree : Type :=
  {T : Set (List Bool) //
    [] ∈ T ∧ (∀ w b, w ++ [b] ∈ T → w ∈ T) ∧ ∀ w, w ++ [false] ∈ T ↔ w ++ [true] ∈ T}

/-- Root-joining addition on `InfBinaryTree`: `T₁ + T₂` has root `[]`, left subtree `T₁` under
`false`, and right subtree `T₂` under `true`. -/
instance instAddInfBinaryTree : Add InfBinaryTree where
  add T₁ T₂ :=
    ⟨{w : List Bool | w = [] ∨ (∃ u ∈ T₁.1, w = false :: u) ∨ ∃ v ∈ T₂.1, w = true :: v}, by
      refine ⟨Or.inl rfl, ?_, ?_⟩
      · intro w b hwb
        cases w with
        | nil => exact Or.inl rfl
        | cons c u =>
          cases c with
          | false =>
            rcases hwb with hnil | ⟨u', hu', hcons⟩ | ⟨v', _, hcons⟩
            · cases hnil
            · cases hcons
              exact Or.inr (Or.inl ⟨u, T₁.2.2.1 u b hu', rfl⟩)
            · cases hcons
          | true =>
            rcases hwb with hnil | ⟨u', _, hcons⟩ | ⟨v', hv', hcons⟩
            · cases hnil
            · cases hcons
            · cases hcons
              exact Or.inr (Or.inr ⟨u, T₂.2.2.1 u b hv', rfl⟩)
      · intro w
        cases w with
        | nil =>
          exact ⟨fun _ ↦ Or.inr (Or.inr ⟨[], T₂.2.1, rfl⟩),
            fun _ ↦ Or.inr (Or.inl ⟨[], T₁.2.1, rfl⟩)⟩
        | cons c u =>
          cases c with
          | false => simp [T₁.2.2.2 u]
          | true => simp [T₂.2.2.2 u]⟩

@[simp]
theorem mem_infBinaryTree_add_false {T₁ T₂ : InfBinaryTree} {u : List Bool} :
    false :: u ∈ (T₁ + T₂).1 ↔ u ∈ T₁.1 := by
  change (false :: u = [] ∨ (∃ u' ∈ T₁.1, false :: u = false :: u') ∨
      ∃ v' ∈ T₂.1, false :: u = true :: v') ↔ u ∈ T₁.1
  simp

@[simp]
theorem mem_infBinaryTree_add_true {T₁ T₂ : InfBinaryTree} {v : List Bool} :
    true :: v ∈ (T₁ + T₂).1 ↔ v ∈ T₂.1 := by
  change (true :: v = [] ∨ (∃ u' ∈ T₁.1, true :: v = false :: u') ∨
      ∃ v' ∈ T₂.1, true :: v = true :: v') ↔ v ∈ T₂.1
  simp

/-- Root-joining makes `InfBinaryTree` a unidecomposable magma. -/
instance instIsUnidecomposableInfBinaryTree : IsUnidecomposable InfBinaryTree where
  add_inj T₁ T₂ T₁' T₂' h := by
    have hset : (T₁ + T₂).1 = (T₁' + T₂').1 := congrArg Subtype.val h
    refine ⟨Subtype.ext (Set.ext fun u ↦ ?_), Subtype.ext (Set.ext fun v ↦ ?_)⟩
    · rw [← mem_infBinaryTree_add_false (T₁ := T₁) (T₂ := T₂), hset, mem_infBinaryTree_add_false]
    · rw [← mem_infBinaryTree_add_true (T₁ := T₁) (T₂ := T₂), hset, mem_infBinaryTree_add_true]

/-- The single-node binary tree `{[]}` in `InfBinaryTree`. -/
def leafInfBinaryTree : InfBinaryTree :=
  ⟨{[]}, rfl, fun w b h ↦ by simp at h, fun w ↦ by simp⟩

/-- The full infinite binary tree $2^\infty$ (`Set.univ`) in `InfBinaryTree`. -/
def fullInfBinaryTree : InfBinaryTree :=
  ⟨Set.univ, Set.mem_univ _, fun _ _ _ ↦ Set.mem_univ _, fun _ ↦ Iff.rfl⟩

/-- The full infinite binary tree $2^\infty$ satisfies $2^\infty + 2^\infty = 2^\infty$. -/
@[simp]
theorem fullInfBinaryTree_add_self :
    fullInfBinaryTree + fullInfBinaryTree = fullInfBinaryTree := by
  refine Subtype.ext (Set.ext fun w ↦ ?_)
  cases w with
  | nil => exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ (fullInfBinaryTree + fullInfBinaryTree).2.1⟩
  | cons b u =>
    cases b
    · rw [mem_infBinaryTree_add_false]
      simp [fullInfBinaryTree]
    · rw [mem_infBinaryTree_add_true]
      simp [fullInfBinaryTree]

/-- `InfBinaryTree` has infinitely many elements. -/
instance instInfiniteInfBinaryTree : Infinite InfBinaryTree :=
  ⟨fun hfin ↦ by
    have hsub := subsingleton_of_finite_of_isUnidecomposable InfBinaryTree
    have hne : leafInfBinaryTree ≠ fullInfBinaryTree := by
      intro heq
      have hmem : [false] ∈ leafInfBinaryTree.1 := by
        rw [heq]
        exact Set.mem_univ _
      simp [leafInfBinaryTree] at hmem
    exact hne (hsub.elim _ _)⟩

/-- `InfBinaryTree` is not graded because `fullInfBinaryTree` is idempotent. -/
theorem not_isGraded_infBinaryTree : ¬ IsGraded InfBinaryTree :=
  not_isGraded_of_add_eq_self fullInfBinaryTree_add_self

/-- `InfBinaryTree` is an infinite unidecomposable magma that is not free. -/
theorem not_isFree_infBinaryTree : ¬ IsFree InfBinaryTree := by
  rw [isFree_iff_isGraded_and_isUnidecomposable]
  exact fun h ↦ not_isGraded_infBinaryTree h.1

/-- The direct product of two free additive magmas is a free additive magma. -/
instance instIsFreeProd {M : Type u} {N : Type v} [Add M] [Add N] [IsFree M] [IsFree N] :
    IsFree (M × N) := by
  obtain ⟨hGM, hUM⟩ := (isFree_iff_isGraded_and_isUnidecomposable M).mp ‹IsFree M›
  obtain ⟨hGN, hUN⟩ := (isFree_iff_isGraded_and_isUnidecomposable N).mp ‹IsFree N›
  exact (isFree_iff_isGraded_and_isUnidecomposable (M × N)).mpr ⟨inferInstance, inferInstance⟩

end ExamplesAndProducts

end AddMagma

/-- The direct product `FreeAddMagma X × FreeAddMagma Y` is a free additive magma. -/
theorem FreeAddMagma.isFree_prod (X : Type u) (Y : Type v) :
    AddMagma.IsFree (FreeAddMagma X × FreeAddMagma Y) := inferInstance


end Papers.arxiv_2407_17692
