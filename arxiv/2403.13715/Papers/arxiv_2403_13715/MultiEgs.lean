module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Maini, "Multi-EGS-groups: exponent of
   congruence quotients", arXiv:2403.13715, https://arxiv.org/abs/2403.13715, DOI:
   https://doi.org/10.1007/s00605-024-02045-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.TreeInvariant.Topology
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Papers.arxiv_2403_13715.Basic
import Mathlib.Data.Nat.Multiplicity

/-!
# Multi-EGS-Groups, GGS-Groups, Diagonal Ray Shifts, and Trivial Exponent Bounds

This module formalizes Definitions 1–2, Equation `\label{EQgenerateK}`, the Sylow iterated wreath
upper bound `\label{EQtrivialbound}`, and the diagonal ray-shift conjugation in Theorem
`\label{THMmain_nonperiodic}` of Elena Maini, *Multi-EGS-groups: exponent of congruence quotients*
(`arXiv:2403.13715`, `main.tex`), under standard Lean axioms on
`TreeAut (Fin p)`:

1. **Multi-EGS-groups, multi-GGS-groups, GGS-groups, and the Gupta–Sidki group**:
   `multiEgsGroup E` and `IsMultiEgsGroup`, spanning-set generation
   `multiEgsGroup_eq_closure_span`, finite generation `fg_multiEgsGroup`,
   self-similarity `isSelfSimilar_multiEgsGroup`, the depth-$1$ congruence quotient isomorphism
   `congruenceQuotientMultiEgsOneMulEquiv` ($K_1 \simeq \mathbb{F}_p$, $\exp(K_1) = p$),
   `multiGgsGroup W`, `IsMultiGgsGroup`, `ggsGroup e`, `IsGgsGroup` with defining-vector
   equivalence `isGgsGroup_iff_exists_ne_zero`, and the Gupta–Sidki group `guptaSidkiGroup p hp`.
2. **Diagonal ray-shift conjugation from $P_j$ to $P_p$**:
   Conjugating $\langle a, b \rangle$ (with $b$ directed along $P_j$) by the diagonal tree
   automorphism `mapList (finCycle p ^ (lastRay p - j).val)` fixes `rootedCycle p` and maps
   `directedAutomorphism j e` onto `directedAutomorphism (lastRay p) e`, yielding
   `map_conj_rayShift_closure_eq_ggsGroup`.
3. **Sylow iterated wreath subgroup $\Gamma$ and trivial upper bound**:
   `sylowTreeSubgroup p` ($\Gamma$), containment `multiEgsGroup_le_sylowTreeSubgroup`, exact
   truncation cardinality $|{\Gamma_n}| = p^{\sum_{k < n} p^k}$, realization of $\Gamma_n$ as a
   Sylow $p$-subgroup of $\mathrm{Sym}((\mathrm{Fin}\,p)^n)$ (`sylowTreeLevelSylow`), the $p$-adic
   odometer `pAdicOdometer p` witnessing $\exp(\Gamma_n) = p^n$, and the divisibility bound
   $\exp(K_n) \mid \exp(\Gamma_n) = p^n$.

## Main declarations

- `multiEgsGroup`, `IsMultiEgsGroup`, `multiEgsGroup_eq_closure_span`,
  `fg_multiEgsGroup`, `isSelfSimilar_multiEgsGroup`,
  `congruenceQuotientMultiEgsOneMulEquiv`,
  `natCard_congruenceQuotient_multiEgsGroup_one`,
  `exponent_congruenceQuotient_multiEgsGroup_one`
- `multiGgsGroup`, `IsMultiGgsGroup`, `ggsGroup`, `IsGgsGroup`,
  `multiGgsGroup_span_singleton`, `isGgsGroup_iff_exists_ne_zero`,
  `guptaSidkiVec`, `guptaSidkiGroup`
- `mapList_finCycle_pow_conj_rootedCycle`,
  `mapList_finCycle_pow_conj_directedAutomorphism`,
  `map_conj_rayShift_closure_eq_ggsGroup`
- `sylowTreeSubgroup`, `multiEgsGroup_le_sylowTreeSubgroup`,
  `pAdicOdometer`, `natCard_congruenceQuotient_sylowTreeSubgroup`,
  `sylowTreeLevelSylow`, `exponent_congruenceQuotient_sylowTreeSubgroup`,
  `exponent_congruenceQuotient_multiEgsGroup_dvd_pow`,
  `exponent_congruenceQuotient_multiEgsGroup_le_pow`

## Source correspondence

Anchored to `main.tex`:

- Section 1, Definition `\label{D1}`, Equation `\label{EQgenerateK}`, and Definition 2
  (ll. 132–177): `multiEgsGroup`, `IsMultiEgsGroup`,
  `multiEgsGroup_eq_closure_span`, `fg_multiEgsGroup`,
  `isSelfSimilar_multiEgsGroup`, `congruenceQuotientMultiEgsOneMulEquiv`,
  `multiGgsGroup`, `IsMultiGgsGroup`, `ggsGroup`, `IsGgsGroup`,
  `multiGgsGroup_span_singleton`, `isGgsGroup_iff_exists_ne_zero`,
  `guptaSidkiVec`, `guptaSidkiGroup`.
- Section 1, Sylow subgroup $\Gamma$ and Equation `\label{EQtrivialbound}` (ll. 210–219):
  `sylowTreeSubgroup`, `multiEgsGroup_le_sylowTreeSubgroup`,
  `pAdicOdometer`, `natCard_congruenceQuotient_sylowTreeSubgroup`,
  `sylowTreeLevelSylow`, `exponent_congruenceQuotient_sylowTreeSubgroup`,
  `exponent_congruenceQuotient_multiEgsGroup_dvd_sylow`,
  `exponent_congruenceQuotient_multiEgsGroup_dvd_pow`,
  `isPGroup_congruenceQuotient_multiEgsGroup`,
  `exponent_congruenceQuotient_multiEgsGroup_le_pow`.
- Section 2, diagonal ray-shift conjugation in Theorem `\label{THMmain_nonperiodic}` (ll. 426–439):
  `mapList_finCycle_pow_conj_rootedCycle`,
  `mapList_finCycle_pow_conj_directedAutomorphism`,
  `map_conj_rayShift_closure_eq_ggsGroup`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_13715

open TreeAut

open scoped Fin.CommRing

/-! ### 1. Multi-EGS-Groups, Multi-GGS-Groups, GGS-Groups, and the Gupta–Sidki Group -/

section MultiEgsNeZero

variable {p : ℕ} [NeZero p]

/-- Subgroup $K = \langle a, B^{(1)}, \dots, B^{(p)} \rangle \le \mathrm{Aut}((\mathrm{Fin}\,p)^*)$
generated by `rootedCycle p` and the directed subgroups `directedSubgroup j (E j)` associated to a
tuple of subspaces $E : \mathrm{Fin}\,p \to \mathrm{Submodule}(\mathbb{F}_p,
(\mathbb{F}_p)^{p-1})$. -/
def multiEgsGroup (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    Subgroup (TreeAut (Fin p)) :=
  Subgroup.closure
    ({rootedCycle p} ∪ ⋃ j : Fin p, (directedSubgroup j (E j) : Set (TreeAut (Fin p))))

/-- Definitional unfolding of `multiEgsGroup E`. -/
theorem multiEgsGroup_def (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    multiEgsGroup E =
      Subgroup.closure
        ({rootedCycle p} ∪ ⋃ j : Fin p, (directedSubgroup j (E j) : Set (TreeAut (Fin p)))) := rfl

/-- Predicate characterizing multi-EGS-groups: $K = \mathrm{multiEgsGroup}(E)$ for
some tuple of subspaces $E$ not all equal to $\bot$. -/
def IsMultiEgsGroup (K : Subgroup (TreeAut (Fin p))) : Prop :=
  ∃ E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p),
    (∃ j : Fin p, E j ≠ ⊥) ∧ K = multiEgsGroup E

/-- Definitional unfolding of `IsMultiEgsGroup K`. -/
theorem isMultiEgsGroup_def (K : Subgroup (TreeAut (Fin p))) :
    IsMultiEgsGroup K =
      ∃ E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p),
        (∃ j : Fin p, E j ≠ ⊥) ∧ K = multiEgsGroup E := rfl

@[simp, grind =]
theorem isMultiEgsGroup_iff {K : Subgroup (TreeAut (Fin p))} :
    IsMultiEgsGroup K ↔
      ∃ E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p),
        (∃ j : Fin p, E j ≠ ⊥) ∧ K = multiEgsGroup E := Iff.rfl

@[simp]
theorem rootedCycle_mem_multiEgsGroup
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    rootedCycle p ∈ multiEgsGroup E :=
  Subgroup.subset_closure (Or.inl rfl)

@[simp]
theorem rootedCycleZMod_mem_multiEgsGroup
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) (a : ZMod p) :
    rootedCycleZMod a ∈ multiEgsGroup E := by
  rw [rootedCycleZMod_def]
  exact Subgroup.pow_mem _ (rootedCycle_mem_multiEgsGroup E) a.val

/-- Every component directed subgroup `directedSubgroup j (E j)` is contained in
`multiEgsGroup E`. -/
theorem directedSubgroup_le_multiEgsGroup
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) (j : Fin p) :
    directedSubgroup j (E j) ≤ multiEgsGroup E := fun _ hg ↦
  Subgroup.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨j, hg⟩))

/-- Whenever $e \in E_j$, `directedAutomorphism j e` belongs to `multiEgsGroup E`. -/
theorem directedAutomorphism_mem_multiEgsGroup
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)} {j : Fin p}
    {e : Fin (p - 1) → ZMod p} (he : e ∈ E j) :
    directedAutomorphism j e ∈ multiEgsGroup E :=
  directedSubgroup_le_multiEgsGroup E j (mem_directedSubgroup_iff.mpr ⟨e, he, rfl⟩)

/-- Generation by spanning sets: if each $S_j$ spans $E_j$ over
$\mathbb{F}_p$, then `multiEgsGroup E` is generated by `rootedCycle p` together with the directed
automorphisms of vectors in $S_j$. -/
theorem multiEgsGroup_eq_closure_span
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)}
    {S : Fin p → Set (Fin (p - 1) → ZMod p)}
    (hS : ∀ j : Fin p, Submodule.span (ZMod p) (S j) = E j) :
    multiEgsGroup E =
      Subgroup.closure ({rootedCycle p} ∪ ⋃ j : Fin p, directedAutomorphism j '' S j) := by
  refine le_antisymm (Subgroup.closure_le _ |>.mpr ?_) (Subgroup.closure_le _ |>.mpr ?_)
  · rintro g (rfl | hg)
    · exact Subgroup.subset_closure (Or.inl rfl)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hg
      obtain ⟨e, he, rfl⟩ := mem_directedSubgroup_iff.mp hj
      clear hg hj
      rw [← hS j] at he
      refine Submodule.span_induction (p := fun v _ ↦
        directedAutomorphism j v ∈
          Subgroup.closure ({rootedCycle p} ∪ ⋃ i : Fin p, directedAutomorphism i '' S i))
        (fun v hv ↦ Subgroup.subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨j, v, hv, rfl⟩)))
        (by rw [directedAutomorphism_zero]; exact Subgroup.one_mem _)
        (fun u v _ _ ihu ihv ↦ by rw [directedAutomorphism_add]; exact Subgroup.mul_mem _ ihu ihv)
        (fun c v _ ih ↦ by rw [directedAutomorphism_smul]; exact Subgroup.pow_mem _ ih c.val) he
  · rintro g (rfl | hg)
    · exact rootedCycle_mem_multiEgsGroup E
    · obtain ⟨j, e, he, rfl⟩ := Set.mem_iUnion.mp hg
      exact directedAutomorphism_mem_multiEgsGroup (hS j ▸ Submodule.subset_span he)

/-- Every `multiEgsGroup E` is finitely generated. -/
theorem fg_multiEgsGroup (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    Group.FG (multiEgsGroup E) :=
  Subgroup.isMulFG_iff_finite.mpr
    ⟨{rootedCycle p} ∪ ⋃ j : Fin p, (directedSubgroup j (E j) : Set (TreeAut (Fin p))),
      (Set.finite_singleton _).union
        (Set.finite_iUnion fun j ↦
          Set.Finite.subset
            ((Set.toFinite (E j : Set (Fin (p - 1) → ZMod p))).image (directedAutomorphism j))
            fun _ hg ↦ mem_directedSubgroup_iff.mp hg),
      rfl⟩

instance instFGMultiEgsGroup (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    Group.FG (multiEgsGroup E) :=
  fg_multiEgsGroup E

/-- Every multi-EGS-group is finitely generated. -/
theorem IsMultiEgsGroup.fg {K : Subgroup (TreeAut (Fin p))} (hK : IsMultiEgsGroup K) :
    Group.FG K := by
  obtain ⟨E, -, rfl⟩ := hK
  exact fg_multiEgsGroup E

/-- Every `multiEgsGroup E` is a self-similar subgroup of `TreeAut (Fin p)`. -/
theorem isSelfSimilar_multiEgsGroup
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    IsSelfSimilar (multiEgsGroup E) := by
  rw [multiEgsGroup_def]
  refine isSelfSimilar_closure_of_forall_restrictLetter_mem ?_
  rintro g (rfl | hg) x
  · rw [restrictLetter_rootedCycle]
    exact Subgroup.one_mem _
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hg
    obtain ⟨e, he, rfl⟩ := mem_directedSubgroup_iff.mp hj
    rw [← multiEgsGroup_def]
    by_cases hxj : x = j
    · subst hxj
      rw [restrictLetter_directedAutomorphism_self]
      exact directedAutomorphism_mem_multiEgsGroup he
    · rw [restrictLetter_directedAutomorphism_of_ne hxj]
      exact rootedCycleZMod_mem_multiEgsGroup E _

/-- Every multi-EGS-group is self-similar. -/
theorem IsMultiEgsGroup.isSelfSimilar {K : Subgroup (TreeAut (Fin p))}
    (hK : IsMultiEgsGroup K) : IsSelfSimilar K := by
  obtain ⟨E, -, rfl⟩ := hK
  exact isSelfSimilar_multiEgsGroup E

/-- Multi-GGS-group with defining subspace $W \le (\mathbb{F}_p)^{p-1}$ (Definition 2), where
$E^{(1)} = \dots = E^{(p-1)} = \bot$ and $E^{(p)} = W$. -/
def multiGgsGroup (W : Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    Subgroup (TreeAut (Fin p)) :=
  multiEgsGroup (fun j ↦ if j = lastRay p then W else ⊥)

/-- Definitional unfolding of `multiGgsGroup W`. -/
theorem multiGgsGroup_def (W : Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    multiGgsGroup W = multiEgsGroup (fun j ↦ if j = lastRay p then W else ⊥) := rfl

/-- Predicate characterizing multi-GGS-groups (Definition 2). -/
def IsMultiGgsGroup (K : Subgroup (TreeAut (Fin p))) : Prop :=
  ∃ W : Submodule (ZMod p) (Fin (p - 1) → ZMod p), W ≠ ⊥ ∧ K = multiGgsGroup W

/-- Definitional unfolding of `IsMultiGgsGroup K`. -/
theorem isMultiGgsGroup_def (K : Subgroup (TreeAut (Fin p))) :
    IsMultiGgsGroup K =
      ∃ W : Submodule (ZMod p) (Fin (p - 1) → ZMod p), W ≠ ⊥ ∧ K = multiGgsGroup W := rfl

@[simp, grind =]
theorem isMultiGgsGroup_iff {K : Subgroup (TreeAut (Fin p))} :
    IsMultiGgsGroup K ↔
      ∃ W : Submodule (ZMod p) (Fin (p - 1) → ZMod p), W ≠ ⊥ ∧ K = multiGgsGroup W := Iff.rfl

/-- Every multi-GGS-group is a multi-EGS-group. -/
theorem IsMultiGgsGroup.isMultiEgsGroup {K : Subgroup (TreeAut (Fin p))}
    (hK : IsMultiGgsGroup K) : IsMultiEgsGroup K := by
  obtain ⟨W, hW, rfl⟩ := hK
  exact ⟨fun j ↦ if j = lastRay p then W else ⊥, ⟨lastRay p, by simp [hW]⟩, rfl⟩

/-- GGS-group $\langle a, c \rangle \le \mathrm{Aut}((\mathrm{Fin}\,p)^*)$ generated by
`rootedCycle p` and the directed automorphism along `lastRay p` with defining vector $e$. -/
def ggsGroup (e : Fin (p - 1) → ZMod p) : Subgroup (TreeAut (Fin p)) :=
  Subgroup.closure {rootedCycle p, directedAutomorphism (lastRay p) e}

/-- Definitional unfolding of `ggsGroup e`. -/
theorem ggsGroup_def (e : Fin (p - 1) → ZMod p) :
    ggsGroup e = Subgroup.closure {rootedCycle p, directedAutomorphism (lastRay p) e} := rfl

@[simp]
theorem rootedCycle_mem_ggsGroup (e : Fin (p - 1) → ZMod p) :
    rootedCycle p ∈ ggsGroup e :=
  Subgroup.subset_closure (by simp)

@[simp]
theorem rootedCycleZMod_mem_ggsGroup (e : Fin (p - 1) → ZMod p) (a : ZMod p) :
    rootedCycleZMod a ∈ ggsGroup e := by
  rw [rootedCycleZMod_def]
  exact Subgroup.pow_mem _ (rootedCycle_mem_ggsGroup e) a.val

@[simp]
theorem directedAutomorphism_lastRay_mem_ggsGroup (e : Fin (p - 1) → ZMod p) :
    directedAutomorphism (lastRay p) e ∈ ggsGroup e :=
  Subgroup.subset_closure (by simp)

/-- Consistency of the subspace and vector definitions of a GGS-group:
`multiGgsGroup` on the line spanned by `e` equals `ggsGroup e`. -/
theorem multiGgsGroup_span_singleton (e : Fin (p - 1) → ZMod p) :
    multiGgsGroup (Submodule.span (ZMod p) {e}) = ggsGroup e := by
  rw [multiGgsGroup_def, ggsGroup_def]
  let S : Fin p → Set (Fin (p - 1) → ZMod p) := fun j ↦ if j = lastRay p then {e} else ∅
  have hS : ∀ j : Fin p,
      Submodule.span (ZMod p) (S j) = (if j = lastRay p then Submodule.span (ZMod p) {e} else ⊥) :=
    fun j ↦ by by_cases hj : j = lastRay p <;> simp [S, hj]
  rw [multiEgsGroup_eq_closure_span hS]
  congr 1
  ext g
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_image, S,
    Set.mem_insert_iff]
  refine or_congr_right ⟨?_, fun h ↦ h ▸ ⟨lastRay p, e, by simp, rfl⟩⟩
  rintro ⟨j, x, hx, rfl⟩
  by_cases hj : j = lastRay p
  · subst hj
    simp only [↓reduceIte, Set.mem_singleton_iff] at hx
    subst hx
    rfl
  · simp [hj] at hx

/-- Every `ggsGroup e` is self-similar. -/
theorem isSelfSimilar_ggsGroup (e : Fin (p - 1) → ZMod p) : IsSelfSimilar (ggsGroup e) := by
  rw [← multiGgsGroup_span_singleton]
  exact isSelfSimilar_multiEgsGroup _

/-- Every `ggsGroup e` is finitely generated. -/
theorem fg_ggsGroup (e : Fin (p - 1) → ZMod p) : Group.FG (ggsGroup e) := by
  rw [← multiGgsGroup_span_singleton]
  exact fg_multiEgsGroup _

instance instFGGgsGroup (e : Fin (p - 1) → ZMod p) : Group.FG (ggsGroup e) :=
  fg_ggsGroup e

end MultiEgsNeZero

section GuptaSidkiVec

/-- Defining vector $(1, -1, 0, \dots, 0) \in (\mathbb{F}_p)^{p-1}$ of the Gupta–Sidki group for
$p \ge 3$. -/
def guptaSidkiVec (p : ℕ) (hp : 3 ≤ p) : Fin (p - 1) → ZMod p :=
  fun i ↦
    if i = ⟨0, Nat.sub_pos_of_lt (by omega)⟩ then 1
    else if i = ⟨1, Nat.lt_sub_of_add_lt (by omega)⟩ then -1
    else 0

/-- Definitional unfolding of `guptaSidkiVec p hp`. -/
theorem guptaSidkiVec_def (p : ℕ) (hp : 3 ≤ p) :
    guptaSidkiVec p hp =
      fun i ↦
        if i = ⟨0, Nat.sub_pos_of_lt (by omega)⟩ then 1
        else if i = ⟨1, Nat.lt_sub_of_add_lt (by omega)⟩ then -1
        else 0 := rfl

@[simp, grind =]
theorem guptaSidkiVec_zero (p : ℕ) (hp : 3 ≤ p) :
    guptaSidkiVec p hp ⟨0, Nat.sub_pos_of_lt (by omega)⟩ = 1 := by
  simp [guptaSidkiVec]

@[simp, grind =]
theorem guptaSidkiVec_one (p : ℕ) (hp : 3 ≤ p) :
    guptaSidkiVec p hp ⟨1, Nat.lt_sub_of_add_lt (by omega)⟩ = -1 := by
  have hne :
      (⟨1, Nat.lt_sub_of_add_lt (by omega)⟩ : Fin (p - 1)) ≠
        ⟨0, Nat.sub_pos_of_lt (by omega)⟩ :=
    Fin.ne_of_val_ne one_ne_zero
  simp [guptaSidkiVec, hne]

theorem guptaSidkiVec_of_two_le {p : ℕ} (hp : 3 ≤ p) {i : Fin (p - 1)} (hi : 2 ≤ i.val) :
    guptaSidkiVec p hp i = 0 := by
  have h0 : i ≠ ⟨0, Nat.sub_pos_of_lt (by omega)⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have h1 : i ≠ ⟨1, Nat.lt_sub_of_add_lt (by omega)⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  simp [guptaSidkiVec, h0, h1]

/-- For $p \ge 3$, `guptaSidkiVec p hp` is non-zero. -/
theorem guptaSidkiVec_ne_zero (p : ℕ) (hp : 3 ≤ p) : guptaSidkiVec p hp ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, Nat.sub_pos_of_lt (by omega)⟩
  rw [guptaSidkiVec_zero, Pi.zero_apply] at h0
  have hval := congrArg ZMod.val h0
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
  exact one_ne_zero hval

@[simp]
theorem sum_guptaSidkiVec (p : ℕ) (hp : 3 ≤ p) :
    ∑ i : Fin (p - 1), guptaSidkiVec p hp i = 0 := by
  let i₀ : Fin (p - 1) := ⟨0, Nat.sub_pos_of_lt (by omega)⟩
  let i₁ : Fin (p - 1) := ⟨1, Nat.lt_sub_of_add_lt (by omega)⟩
  have hne : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, guptaSidkiVec p hp i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ guptaSidkiVec_of_two_le hp ?_
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hne1 : i.val ≠ 1 := fun h ↦ hi1 (Fin.ext h)
    have hne0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
    omega
  rw [hrest, add_zero]
  simp [i₀, i₁]

end GuptaSidkiVec

section MultiEgsPrimeImplicit

variable {p : ℕ} [Fact p.Prime]

private theorem exists_firstLevelPerm_eq_rootedCycleZMod
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) {g : TreeAut (Fin p)}
    (hg : g ∈ multiEgsGroup E) :
    ∃ a : ZMod p, g.firstLevelPerm = (rootedCycleZMod a).firstLevelPerm := by
  rw [multiEgsGroup_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨1, by simp⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      obtain ⟨e, -, rfl⟩ := mem_directedSubgroup_iff.mp hj
      exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    exact ⟨a + b, by rw [firstLevelPerm_mul, ha, hb, rootedCycleZMod_add, firstLevelPerm_mul]⟩
  | inv x _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨-a, by rw [firstLevelPerm_inv, ha, rootedCycleZMod_neg, firstLevelPerm_inv]⟩

/-- Canonical isomorphism $K_1 = K / \mathrm{St}_K(1) \xrightarrow{\sim}
\mathrm{Multiplicative}(\mathbb{F}_p)$ for any `multiEgsGroup E` over a prime $p$, sending the
class of $a^e$ (`rootedCycleZMod e`) to $e$. -/
noncomputable def congruenceQuotientMultiEgsOneMulEquiv
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    CongruenceQuotient (multiEgsGroup E) 1 ≃* Multiplicative (ZMod p) :=
  let ψ : Multiplicative (ZMod p) →* CongruenceQuotient (multiEgsGroup E) 1 :=
    { toFun := fun x ↦
        congruenceQuotientMk (multiEgsGroup E) 1
          ⟨rootedCycleZMod x.toAdd, rootedCycleZMod_mem_multiEgsGroup E x.toAdd⟩
      map_one' := by
        change congruenceQuotientMk (multiEgsGroup E) 1 ⟨rootedCycleZMod 0, _⟩ = 1
        simp
      map_mul' := fun x y ↦ by
        rw [← map_mul]
        refine congrArg (congruenceQuotientMk (multiEgsGroup E) 1) (Subtype.ext ?_)
        exact rootedCycleZMod_add x.toAdd y.toAdd }
  have hψ_inj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    change congruenceQuotientMk (multiEgsGroup E) 1 ⟨rootedCycleZMod x.toAdd, _⟩ = 1 at hx
    rw [congruenceQuotientMk_eq_one_iff, mem_levelStabilizer_one_iff,
      firstLevelPerm_rootedCycleZMod, ← orderOf_dvd_iff_pow_eq_one, orderOf_finCycle] at hx
    have hzero : x.toAdd = 0 :=
      (ZMod.val_eq_zero x.toAdd).mp (Nat.eq_zero_of_dvd_of_lt hx.2 x.toAdd.val_lt)
    exact Multiplicative.toAdd.injective hzero
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨g, rfl⟩ := congruenceQuotientMk_surjective (multiEgsGroup E) 1 q
    obtain ⟨a, ha⟩ := exists_firstLevelPerm_eq_rootedCycleZMod E g.2
    refine ⟨Multiplicative.ofAdd a, ?_⟩
    have hinv :
        (ψ (Multiplicative.ofAdd a))⁻¹ * congruenceQuotientMk (multiEgsGroup E) 1 g = 1 := by
      change (congruenceQuotientMk (multiEgsGroup E) 1
        ⟨rootedCycleZMod a, rootedCycleZMod_mem_multiEgsGroup E a⟩)⁻¹ *
          congruenceQuotientMk (multiEgsGroup E) 1 g = 1
      rw [← map_inv, ← map_mul, congruenceQuotientMk_eq_one_iff, mem_levelStabilizer_one_iff]
      refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (rootedCycleZMod_mem_multiEgsGroup E a)) g.2,
        ?_⟩
      change ((rootedCycleZMod a)⁻¹ * g.1).firstLevelPerm = 1
      rw [firstLevelPerm_mul, firstLevelPerm_inv, ha, inv_mul_cancel]
    exact inv_mul_eq_one.mp hinv
  (MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm

@[simp, grind =]
theorem congruenceQuotientMultiEgsOneMulEquiv_symm_apply
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) (x : Multiplicative (ZMod p)) :
    (congruenceQuotientMultiEgsOneMulEquiv E).symm x =
      congruenceQuotientMk (multiEgsGroup E) 1
        ⟨rootedCycleZMod x.toAdd, rootedCycleZMod_mem_multiEgsGroup E x.toAdd⟩ := rfl

@[simp, grind =]
theorem congruenceQuotientMultiEgsOneMulEquiv_rootedCycleZMod
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) (a : ZMod p)
    (ha : rootedCycleZMod a ∈ multiEgsGroup E) :
    congruenceQuotientMultiEgsOneMulEquiv E
        (congruenceQuotientMk (multiEgsGroup E) 1 ⟨rootedCycleZMod a, ha⟩) =
      Multiplicative.ofAdd a := by
  have heq :
      congruenceQuotientMk (multiEgsGroup E) 1 ⟨rootedCycleZMod a, ha⟩ =
        (congruenceQuotientMultiEgsOneMulEquiv E).symm (Multiplicative.ofAdd a) := rfl
  rw [heq, MulEquiv.apply_symm_apply]

/-- For prime $p$, the first congruence quotient $K_1$ of `multiEgsGroup E` has order $p$. -/
@[simp]
theorem natCard_congruenceQuotient_multiEgsGroup_one
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    Nat.card (CongruenceQuotient (multiEgsGroup E) 1) = p := by
  rw [Nat.card_congr (congruenceQuotientMultiEgsOneMulEquiv E).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- For prime $p$, the first congruence quotient $K_1$ of `multiEgsGroup E` has exponent $p$. -/
@[simp]
theorem exponent_congruenceQuotient_multiEgsGroup_one
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    Monoid.exponent (CongruenceQuotient (multiEgsGroup E) 1) = p := by
  rw [Monoid.exponent_eq_of_mulEquiv (congruenceQuotientMultiEgsOneMulEquiv E)]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1_ne : Multiplicative.ofAdd (1 : ZMod p) ≠ 1 := by
    intro h
    have h0 : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective h
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp2, ZMod.val_zero] at hval
    exact one_ne_zero hval
  have hpow : ∀ x : Multiplicative (ZMod p), x ^ p = 1 := fun x ↦ by
    apply Multiplicative.toAdd.injective
    change p • x.toAdd = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), CharP.cast_eq_zero, zero_smul]
  have hord : orderOf (Multiplicative.ofAdd (1 : ZMod p)) = p :=
    orderOf_eq_prime (hpow _) h1_ne
  refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one hpow) ?_
  have hdvd := Monoid.order_dvd_exponent (Multiplicative.ofAdd (1 : ZMod p))
  rwa [hord] at hdvd

/-- Predicate characterizing GGS-groups over a prime $p$ (Definition 2):
$G = \mathrm{multiGgsGroup}(W)$ for a $1$-dimensional $\mathbb{F}_p$-subspace
$W \le (\mathbb{F}_p)^{p-1}$. -/
def IsGgsGroup (G : Subgroup (TreeAut (Fin p))) : Prop :=
  ∃ W : Submodule (ZMod p) (Fin (p - 1) → ZMod p),
    Module.finrank (ZMod p) W = 1 ∧ G = multiGgsGroup W

/-- Definitional unfolding of `IsGgsGroup G`. -/
theorem isGgsGroup_def (G : Subgroup (TreeAut (Fin p))) :
    IsGgsGroup G =
      ∃ W : Submodule (ZMod p) (Fin (p - 1) → ZMod p),
        Module.finrank (ZMod p) W = 1 ∧ G = multiGgsGroup W := rfl

@[simp, grind =]
theorem isGgsGroup_iff {G : Subgroup (TreeAut (Fin p))} :
    IsGgsGroup G ↔
      ∃ W : Submodule (ZMod p) (Fin (p - 1) → ZMod p),
        Module.finrank (ZMod p) W = 1 ∧ G = multiGgsGroup W := Iff.rfl

/-- Equivalence between the $1$-dimensional subspace definition of a GGS-group and generation by a
single non-zero defining vector $e \in (\mathbb{F}_p)^{p-1} \setminus \{0\}$ (Definition 2,
line 175). -/
theorem isGgsGroup_iff_exists_ne_zero {G : Subgroup (TreeAut (Fin p))} :
    IsGgsGroup G ↔ ∃ e : Fin (p - 1) → ZMod p, e ≠ 0 ∧ G = ggsGroup e := by
  refine ⟨?_, ?_⟩
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨v, hv0, hspan⟩ := (finrank_eq_one_iff' (K := ZMod p) (V := W)).mp hW
    let e : Fin (p - 1) → ZMod p := v.1
    have hv_ne : e ≠ 0 := Subtype.coe_ne_coe.mpr hv0
    have hW_eq : W = Submodule.span (ZMod p) {e} := by
      refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2))
      obtain ⟨c, hc⟩ := hspan ⟨x, hx⟩
      rw [Submodule.mem_span_singleton]
      exact ⟨c, congrArg Subtype.val hc⟩
    exact ⟨e, hv_ne, by rw [hW_eq, multiGgsGroup_span_singleton]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨Submodule.span (ZMod p) {e}, finrank_span_singleton he,
      (multiGgsGroup_span_singleton e).symm⟩

/-- Every GGS-group is a multi-GGS-group. -/
theorem IsGgsGroup.isMultiGgsGroup {G : Subgroup (TreeAut (Fin p))} (hG : IsGgsGroup G) :
    IsMultiGgsGroup G := by
  obtain ⟨W, hW, rfl⟩ := hG
  refine ⟨W, fun hbot ↦ ?_, rfl⟩
  rw [hbot, finrank_bot] at hW
  exact zero_ne_one hW

/-- Every GGS-group is a multi-EGS-group. -/
theorem IsGgsGroup.isMultiEgsGroup {G : Subgroup (TreeAut (Fin p))} (hG : IsGgsGroup G) :
    IsMultiEgsGroup G :=
  hG.isMultiGgsGroup.isMultiEgsGroup

end MultiEgsPrimeImplicit

section GuptaSidkiExplicit

variable (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)

/-- The Gupta–Sidki $p$-group ($p \ge 3$ prime), defined as the GGS-group with defining vector
$(1, -1, 0, \dots, 0) \in (\mathbb{F}_p)^{p-1}$. -/
def guptaSidkiGroup : Subgroup (TreeAut (Fin p)) :=
  ggsGroup (guptaSidkiVec p hp)

/-- Definitional unfolding of `guptaSidkiGroup p hp`. -/
theorem guptaSidkiGroup_def : guptaSidkiGroup p hp = ggsGroup (guptaSidkiVec p hp) := rfl

/-- For prime $p \ge 3$, `guptaSidkiGroup p hp` is a GGS-group. -/
theorem isGgsGroup_guptaSidkiGroup : IsGgsGroup (guptaSidkiGroup p hp) :=
  isGgsGroup_iff_exists_ne_zero.mpr ⟨guptaSidkiVec p hp, guptaSidkiVec_ne_zero p hp, rfl⟩

/-- For prime $p \ge 3$, `guptaSidkiGroup p hp` is a multi-EGS-group. -/
theorem isMultiEgsGroup_guptaSidkiGroup : IsMultiEgsGroup (guptaSidkiGroup p hp) :=
  (isGgsGroup_guptaSidkiGroup p hp).isMultiEgsGroup

end GuptaSidkiExplicit

/-! ### 2. Diagonal Ray-Shift Conjugation from $P_j$ to $P_p$ -/

section DiagonalRayShift

variable {p : ℕ} [NeZero p]

/-- Every diagonal shift `mapList (finCycle p ^ k)` commutes with `rootedCycle p`
(Theorem `\label{THMmain_nonperiodic}`, line 429). -/
@[simp]
theorem mapList_finCycle_pow_conj_rootedCycle (k : ℕ) :
    mapList (finCycle p ^ k) * rootedCycle p * (mapList (finCycle p ^ k))⁻¹ = rootedCycle p := by
  rw [rootedCycle_def, mapList_wreathMk_conj, ← pow_succ, pow_succ', mul_inv_cancel_right]
  congr 1
  funext x
  simp

private theorem mapList_finCycle_pow_conj_rootedCycleZMod (k : ℕ) (a : ZMod p) :
    mapList (finCycle p ^ k) * rootedCycleZMod a * (mapList (finCycle p ^ k))⁻¹ =
      rootedCycleZMod a := by
  rw [rootedCycleZMod_def]
  change MulAut.conj (mapList (finCycle p ^ k)) (rootedCycle p ^ a.val) = rootedCycle p ^ a.val
  rw [map_pow]
  have h1 : MulAut.conj (mapList (finCycle p ^ k)) (rootedCycle p) = rootedCycle p :=
    mapList_finCycle_pow_conj_rootedCycle k
  rw [h1]

/-- Conjugating `directedAutomorphism j e` by the diagonal shift `mapList (finCycle p ^ k)` yields
`directedAutomorphism (j + k) e` (Theorem `\label{THMmain_nonperiodic}`, lines 430–438). -/
theorem mapList_finCycle_pow_conj_directedAutomorphism (k : ℕ) (j : Fin p)
    (e : Fin (p - 1) → ZMod p) :
    mapList (finCycle p ^ k) * directedAutomorphism j e * (mapList (finCycle p ^ k))⁻¹ =
      directedAutomorphism (j + (k : Fin p)) e := by
  set τ := finCycle p ^ k
  set f := mapList τ
  have hτ_inv : ∀ x : Fin p, τ⁻¹ x = x - (k : Fin p) := fun x ↦ by
    have h := finCycle_zpow_apply (p := p) (-(k : ℤ)) x
    simpa [τ, zpow_neg, zpow_natCast, sub_eq_add_neg] using h
  have hconj :
      f * directedAutomorphism j e * f⁻¹ =
        wreathMk 1 (fun x ↦ f * (directedAutomorphism j e).restrictLetter (τ⁻¹ x) * f⁻¹) := by
    conv_lhs =>
      rw [← wreathMk_firstLevelPerm_restrictLetter (directedAutomorphism j e),
        firstLevelPerm_directedAutomorphism]
    rw [mapList_wreathMk_conj, mul_one, mul_inv_cancel]
  rw [eq_directedAutomorphism_iff]
  refine ⟨?_, ?_, fun x hx ↦ ?_⟩
  · rw [hconj, firstLevelPerm_wreathMk]
  · conv_lhs => rw [hconj]
    rw [restrictLetter_wreathMk, hτ_inv, add_sub_cancel_right,
      restrictLetter_directedAutomorphism_self]
  · rw [hconj, restrictLetter_wreathMk, hτ_inv]
    have hx' : x - (k : Fin p) ≠ j := fun h ↦ hx (eq_add_of_sub_eq h)
    rw [restrictLetter_directedAutomorphism_of_ne hx',
      mapList_finCycle_pow_conj_rootedCycleZMod]
    have hidx : cyclicShiftIdx hx' = cyclicShiftIdx hx := by
      rw [← cyclicShiftIdx_add_right (k : Fin p) hx']
      congr 1
      exact sub_add_cancel x (k : Fin p)
    rw [hidx]

/-- Conjugating $H_e^{(j)} = \langle a, b \rangle$ (where $b$ is directed along $P_j$ with vector
$e$) by the diagonal shift `mapList (finCycle p ^ (lastRay p - j).val)` produces the GGS-group
`ggsGroup e` (Theorem `\label{THMmain_nonperiodic}`, line 438). -/
theorem map_conj_rayShift_closure_eq_ggsGroup (j : Fin p) (e : Fin (p - 1) → ZMod p) :
    (Subgroup.closure ({rootedCycle p, directedAutomorphism j e} : Set (TreeAut (Fin p)))).map
        (MulAut.conj (mapList (finCycle p ^ (lastRay p - j).val))).toMonoidHom =
      ggsGroup e := by
  rw [MonoidHom.map_closure, Set.image_pair, ggsGroup_def]
  congr 1
  have ha :
      (MulAut.conj (mapList (finCycle p ^ (lastRay p - j).val))).toMonoidHom (rootedCycle p) =
        rootedCycle p :=
    mapList_finCycle_pow_conj_rootedCycle (lastRay p - j).val
  have hb :
      (MulAut.conj (mapList (finCycle p ^ (lastRay p - j).val))).toMonoidHom
          (directedAutomorphism j e) =
        directedAutomorphism (lastRay p) e := by
    change mapList (finCycle p ^ (lastRay p - j).val) * directedAutomorphism j e *
        (mapList (finCycle p ^ (lastRay p - j).val))⁻¹ =
      directedAutomorphism (lastRay p) e
    rw [mapList_finCycle_pow_conj_directedAutomorphism, Fin.cast_val_eq_self, add_sub_cancel]
  rw [ha, hb]

/-- Congruence quotient exponents of $\langle a, \mathrm{directedAutomorphism}(j, e) \rangle$ equal
those of `ggsGroup e` at every depth $n$. -/
theorem exponent_congruenceQuotient_closure_directedAutomorphism_eq_ggsGroup (j : Fin p)
    (e : Fin (p - 1) → ZMod p) (n : ℕ) :
    Monoid.exponent
        (CongruenceQuotient
          (Subgroup.closure ({rootedCycle p, directedAutomorphism j e} : Set (TreeAut (Fin p))))
          n) =
      Monoid.exponent (CongruenceQuotient (ggsGroup e) n) := by
  rw [← map_conj_rayShift_closure_eq_ggsGroup j e, exponent_congruenceQuotient_map_conj]

end DiagonalRayShift

/-! ### 3. Sylow Iterated Wreath Subgroup $\Gamma$ and Trivial Upper Bound -/

section SylowTreeExplicit

variable (p : ℕ) [NeZero p]

/-- Iterated wreath subgroup $\Gamma \le \mathrm{Aut}((\mathrm{Fin}\,p)^*)$ of automorphisms whose
portrait labels at all vertices are powers of `finCycle p` (line 213). -/
def sylowTreeSubgroup : Subgroup (TreeAut (Fin p)) :=
  iteratedWreathSubgroup (Fin p) (Subgroup.zpowers (finCycle p))

/-- Definitional unfolding of `sylowTreeSubgroup p`. -/
theorem sylowTreeSubgroup_def :
    sylowTreeSubgroup p = iteratedWreathSubgroup (Fin p) (Subgroup.zpowers (finCycle p)) := rfl

/-- `sylowTreeSubgroup p` is self-similar. -/
theorem isSelfSimilar_sylowTreeSubgroup : IsSelfSimilar (sylowTreeSubgroup p) :=
  isSelfSimilar_iteratedWreathSubgroup (Subgroup.zpowers (finCycle p))

/-- `rootedCycle p` belongs to `sylowTreeSubgroup p`. -/
theorem rootedCycle_mem_sylowTreeSubgroup : rootedCycle p ∈ sylowTreeSubgroup p := by
  rw [sylowTreeSubgroup_def, rootedCycle_def, mem_iteratedWreathSubgroup_iff_wreathMk]
  exact ⟨Subgroup.mem_zpowers (finCycle p), fun _ ↦ Subgroup.one_mem _⟩

/-- Two-state invertible Mealy automaton on `Bool` defining the $p$-adic odometer on `Fin p`:
state `true` increments mod $p$ and carries along `lastRay p`, while `false` acts trivially. -/
def pAdicOdometerAutomaton : MealyAutomaton Bool (Fin p) where
  output b := if b then finCycle p else 1
  step b x := b && decide (x = lastRay p)

/-- The $p$-adic odometer on `TreeAut (Fin p)`, acting spherically transitively inside
`sylowTreeSubgroup p`. -/
def pAdicOdometer : TreeAut (Fin p) :=
  (pAdicOdometerAutomaton p).toTreeAut true

/-- Definitional unfolding of `pAdicOdometer p`. -/
theorem pAdicOdometer_def : pAdicOdometer p = (pAdicOdometerAutomaton p).toTreeAut true := rfl

@[simp, grind =]
theorem firstLevelPerm_pAdicOdometer : (pAdicOdometer p).firstLevelPerm = finCycle p := by
  rw [pAdicOdometer_def, MealyAutomaton.firstLevelPerm_toTreeAut]
  rfl

@[simp, grind =]
theorem restrictLetter_pAdicOdometer_lastRay :
    (pAdicOdometer p).restrictLetter (lastRay p) = pAdicOdometer p := by
  rw [pAdicOdometer_def, MealyAutomaton.restrictLetter_toTreeAut]
  simp [pAdicOdometerAutomaton]

/-- The $p$-adic odometer belongs to `sylowTreeSubgroup p`. -/
theorem pAdicOdometer_mem_sylowTreeSubgroup : pAdicOdometer p ∈ sylowTreeSubgroup p := by
  rw [sylowTreeSubgroup_def]
  intro v
  rw [pAdicOdometer_def, MealyAutomaton.restrict_toTreeAut,
    MealyAutomaton.firstLevelPerm_toTreeAut]
  cases (pAdicOdometerAutomaton p).stepWord true v with
  | false => exact Subgroup.one_mem _
  | true => exact Subgroup.mem_zpowers (finCycle p)

end SylowTreeExplicit

section SylowTreeImplicit

variable {p : ℕ} [NeZero p]

@[simp, grind =]
theorem mem_sylowTreeSubgroup_iff {g : TreeAut (Fin p)} :
    g ∈ sylowTreeSubgroup p ↔
      ∀ v : List (Fin p), (g.restrict v).firstLevelPerm ∈ Subgroup.zpowers (finCycle p) := by
  rw [sylowTreeSubgroup_def, mem_iteratedWreathSubgroup_iff]

/-- Every `directedAutomorphism j e` belongs to `sylowTreeSubgroup p`. -/
theorem directedAutomorphism_mem_sylowTreeSubgroup (j : Fin p) (e : Fin (p - 1) → ZMod p) :
    directedAutomorphism j e ∈ sylowTreeSubgroup p := by
  rw [mem_sylowTreeSubgroup_iff]
  intro v
  rw [directedAutomorphism_def, MealyAutomaton.restrict_toTreeAut,
    MealyAutomaton.firstLevelPerm_toTreeAut]
  cases (directedAutomaton j e).stepWord none v with
  | none => exact Subgroup.one_mem _
  | some a => exact Subgroup.pow_mem _ (Subgroup.mem_zpowers (finCycle p)) a.val

/-- Every `multiEgsGroup E` is contained in `sylowTreeSubgroup p` ($K \le \Gamma$, line 215). -/
theorem multiEgsGroup_le_sylowTreeSubgroup
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    multiEgsGroup E ≤ sylowTreeSubgroup p := by
  rw [multiEgsGroup_def, Subgroup.closure_le]
  rintro g (rfl | hg)
  · exact rootedCycle_mem_sylowTreeSubgroup p
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hg
    obtain ⟨e, -, rfl⟩ := mem_directedSubgroup_iff.mp hj
    exact directedAutomorphism_mem_sylowTreeSubgroup j e

private theorem toTreeAut_pAdicOdometerAutomaton_false :
    (pAdicOdometerAutomaton p).toTreeAut false = 1 := by
  ext1 w
  induction w with
  | nil => simp
  | cons x u ih =>
    rw [MealyAutomaton.toTreeAut_cons, one_apply]
    have hout : (pAdicOdometerAutomaton p).output false = 1 := rfl
    have hstep : (pAdicOdometerAutomaton p).step false x = false := rfl
    rw [hout, hstep, Equiv.Perm.one_apply, ih, one_apply]

theorem restrictLetter_pAdicOdometer_of_ne {x : Fin p} (hx : x ≠ lastRay p) :
    (pAdicOdometer p).restrictLetter x = 1 := by
  rw [pAdicOdometer_def, MealyAutomaton.restrictLetter_toTreeAut]
  have hstep : (pAdicOdometerAutomaton p).step true x = false := by
    simp [pAdicOdometerAutomaton, hx]
  rw [hstep]
  exact toTreeAut_pAdicOdometerAutomaton_false

private theorem pAdicOdometer_pow_zero_cons_of_lt {r : ℕ} (hr : r < p) (w : List (Fin p)) :
    (pAdicOdometer p ^ r) (0 :: w) = ⟨r, hr⟩ :: w := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r < p := Nat.lt_of_succ_lt hr
    have hne : (⟨r, hr'⟩ : Fin p) ≠ lastRay p := by
      intro h
      have hv := congrArg Fin.val h
      rw [val_lastRay] at hv
      dsimp at hv
      omega
    rw [pow_succ', mul_apply, ih hr', apply_cons, firstLevelPerm_pAdicOdometer,
      restrictLetter_pAdicOdometer_of_ne hne, one_apply, finCycle_apply]
    congr 1
    ext
    have hp2 : 2 ≤ p := by omega
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hr]

private theorem pAdicOdometer_pow_self_zero_cons (w : List (Fin p)) :
    (pAdicOdometer p ^ p) (0 :: w) = 0 :: pAdicOdometer p w := by
  rcases eq_or_ne p 1 with rfl | hp1
  · have h0 : (0 : Fin 1) = lastRay 1 := Subsingleton.elim _ _
    rw [pow_one, h0, apply_cons, firstLevelPerm_pAdicOdometer, restrictLetter_pAdicOdometer_lastRay,
      Subsingleton.elim (finCycle 1 (lastRay 1)) (lastRay 1)]
  · have hp0 : 0 < p := NeZero.pos p
    have hpred_lt : p - 1 < p := by omega
    have hsplit : p = (p - 1) + 1 := by omega
    conv_lhs =>
      enter [1, 2]
      rw [hsplit]
    rw [pow_succ', mul_apply, pAdicOdometer_pow_zero_cons_of_lt hpred_lt, ← lastRay_def,
      apply_cons, firstLevelPerm_pAdicOdometer, restrictLetter_pAdicOdometer_lastRay,
      finCycle_apply, lastRay_add_one]

private theorem pAdicOdometer_pow_mul_zero_cons (m : ℕ) (w : List (Fin p)) :
    (pAdicOdometer p ^ (p * m)) (0 :: w) = 0 :: (pAdicOdometer p ^ m) w := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, mul_apply, pAdicOdometer_pow_self_zero_cons, ih, ← mul_apply,
      ← pow_succ]

/-- For every `E` and depth `n`, $\exp(K_n) \mid \exp(\Gamma_n)$. -/
theorem exponent_congruenceQuotient_multiEgsGroup_dvd_sylow
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) (n : ℕ) :
    Monoid.exponent (CongruenceQuotient (multiEgsGroup E) n) ∣
      Monoid.exponent (CongruenceQuotient (sylowTreeSubgroup p) n) :=
  exponent_congruenceQuotient_dvd_of_le (multiEgsGroup_le_sylowTreeSubgroup E) n

end SylowTreeImplicit

section OdometerTransitive

variable (p : ℕ) [NeZero p]

/-- The $p$-adic odometer `pAdicOdometer p` acts spherically transitively on `TreeAut (Fin p)`. -/
theorem isSphericallyTransitive_pAdicOdometer : (pAdicOdometer p).IsSphericallyTransitive := by
  have hreach : ∀ (n : ℕ) (w : List.Vector (Fin p) n),
      ∃ k : ℕ, (pAdicOdometer p ^ k) (List.replicate n (0 : Fin p)) = w.toList := by
    intro n
    induction n with
    | zero => exact fun w ↦ ⟨0, (List.length_eq_zero_iff.mp w.toList_length).symm⟩
    | succ n ih =>
      intro w
      obtain ⟨x, u, rfl⟩ := List.Vector.exists_eq_cons w
      obtain ⟨m, hm⟩ := ih u
      refine ⟨x.val + p * m, ?_⟩
      rw [pow_add, mul_apply, List.replicate_succ, pAdicOdometer_pow_mul_zero_cons, hm,
        pAdicOdometer_pow_zero_cons_of_lt x.isLt]
      rfl
  intro n
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨ku, hku⟩ := hreach n u
  obtain ⟨kv, hkv⟩ := hreach n v
  refine ⟨⟨pAdicOdometer p ^ ((kv : ℤ) - ku), (kv : ℤ) - ku, rfl⟩, Subtype.ext ?_⟩
  change (pAdicOdometer p ^ ((kv : ℤ) - ku)) u.toList = v.toList
  rw [zpow_sub, mul_apply, zpow_natCast, zpow_natCast, ← hku, inv_apply_self, hkv]

end OdometerTransitive

section SylowTreePrimeExplicit

variable (p : ℕ) [Fact p.Prime]

/-- Exact cardinality of the depth-$n$ congruence quotient $\Gamma_n$ of `sylowTreeSubgroup p`:
$|\Gamma_n| = p^{\sum_{k < n} p^k}$. -/
theorem natCard_congruenceQuotient_sylowTreeSubgroup (n : ℕ) :
    Nat.card (CongruenceQuotient (sylowTreeSubgroup p) n) =
      p ^ (∑ k ∈ Finset.range n, p ^ k) := by
  rw [Nat.card_congr (congruenceQuotientTruncMulEquiv (sylowTreeSubgroup p) n).toEquiv,
    sylowTreeSubgroup_def, ← TruncatedTreeAut.iteratedWreathSubgroup_def,
    TruncatedTreeAut.card_iteratedWreathSubgroup, Nat.card_zpowers, orderOf_finCycle,
    Fintype.card_fin]

/-- Every congruence quotient $\Gamma_n$ of `sylowTreeSubgroup p` is a finite $p$-group. -/
theorem isPGroup_congruenceQuotient_sylowTreeSubgroup (n : ℕ) :
    IsPGroup p (CongruenceQuotient (sylowTreeSubgroup p) n) :=
  IsPGroup.of_card (natCard_congruenceQuotient_sylowTreeSubgroup p n)

private noncomputable def congruenceQuotientSylowLevelMulEquiv (n : ℕ) :
    CongruenceQuotient (sylowTreeSubgroup p) n ≃* (sylowTreeSubgroup p).map (levelHom n) :=
  have hker :
      (levelStabilizer (sylowTreeSubgroup p) n).subgroupOf (sylowTreeSubgroup p) =
        ((levelHom n).comp (sylowTreeSubgroup p).subtype).ker := by
    ext g
    rw [Subgroup.mem_subgroupOf, mem_levelStabilizer_iff_levelHom, MonoidHom.mem_ker,
      MonoidHom.comp_apply, Subgroup.coe_subtype, and_iff_right g.2]
  have hrange :
      ((levelHom n).comp (sylowTreeSubgroup p).subtype).range =
        (sylowTreeSubgroup p).map (levelHom n) := by
    ext σ
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g.1, g.2, hg⟩, fun ⟨g, hgG, hgσ⟩ ↦ ⟨⟨g, hgG⟩, hgσ⟩⟩
  (QuotientGroup.quotientMulEquivOfEq hker).trans
    ((QuotientGroup.quotientKerEquivRange _).trans (MulEquiv.subgroupCongr hrange))

/-- Bundled Sylow $p$-subgroup of $\mathrm{Sym}((\mathrm{Fin}\,p)^n)$ given by the level-$n$
action image `(sylowTreeSubgroup p).map (levelHom n)` (line 215). -/
def sylowTreeLevelSylow (n : ℕ) : Sylow p (Equiv.Perm (List.Vector (Fin p) n)) :=
  Sylow.ofCard ((sylowTreeSubgroup p).map (levelHom n)) <| by
    have hp : p.Prime := Fact.out
    rw [← Nat.card_congr (congruenceQuotientSylowLevelMulEquiv p n).toEquiv,
      natCard_congruenceQuotient_sylowTreeSubgroup, Nat.card_perm, Nat.card_eq_fintype_card,
      card_vector, Fintype.card_fin, ← Nat.multiplicity_eq_factorization hp,
      Nat.Prime.multiplicity_factorial_pow hp]

@[simp, norm_cast]
theorem coe_sylowTreeLevelSylow (n : ℕ) :
    (sylowTreeLevelSylow p n : Subgroup (Equiv.Perm (List.Vector (Fin p) n))) =
      (sylowTreeSubgroup p).map (levelHom n) := rfl

/-- The level-$n$ permutation image of `sylowTreeSubgroup p` is a Sylow $p$-subgroup of
$\mathrm{Sym}((\mathrm{Fin}\,p)^n)$. -/
theorem isSylow_map_levelHom_sylowTreeSubgroup (n : ℕ) :
    ∃ P : Sylow p (Equiv.Perm (List.Vector (Fin p) n)),
      (P : Subgroup (Equiv.Perm (List.Vector (Fin p) n))) =
        (sylowTreeSubgroup p).map (levelHom n) :=
  ⟨sylowTreeLevelSylow p n, rfl⟩

/-- Exact exponent of the depth-$n$ congruence quotient $\Gamma_n$ of `sylowTreeSubgroup p`:
$\exp(\Gamma_n) = p^n$. -/
@[simp]
theorem exponent_congruenceQuotient_sylowTreeSubgroup (n : ℕ) :
    Monoid.exponent (CongruenceQuotient (sylowTreeSubgroup p) n) = p ^ n := by
  refine Nat.dvd_antisymm ?_ ?_
  · have hexp1 : Monoid.exponent (CongruenceQuotient (sylowTreeSubgroup p) 1) ∣ p := by
      have hdvd := Group.exponent_dvd_nat_card (G := CongruenceQuotient (sylowTreeSubgroup p) 1)
      simpa [natCard_congruenceQuotient_sylowTreeSubgroup] using hdvd
    induction n with
    | zero =>
      rw [exponent_congruenceQuotient_zero, pow_zero]
    | succ m ih =>
      exact ((isSelfSimilar_sylowTreeSubgroup p).exponent_congruenceQuotient_add_dvd m 1).trans
        (by rw [pow_succ]; exact Nat.mul_dvd_mul ih hexp1)
  · have hodom : Subgroup.zpowers (pAdicOdometer p) ≤ sylowTreeSubgroup p :=
      Subgroup.zpowers_le.mpr (pAdicOdometer_mem_sylowTreeSubgroup p)
    have hdvd := exponent_congruenceQuotient_dvd_of_le hodom n
    rwa [(isSphericallyTransitive_pAdicOdometer p).exponent_congruenceQuotient_zpowers n,
      Nat.card_eq_fintype_card, Fintype.card_fin] at hdvd

end SylowTreePrimeExplicit

section SylowTreePrimeImplicit

variable {p : ℕ} [Fact p.Prime]

/-- Trivial divisibility upper bound: for prime $p$, the exponent of
$K_n$ for `multiEgsGroup E` divides $p^n$. -/
theorem exponent_congruenceQuotient_multiEgsGroup_dvd_pow
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) (n : ℕ) :
    Monoid.exponent (CongruenceQuotient (multiEgsGroup E) n) ∣ p ^ n := by
  rw [← exponent_congruenceQuotient_sylowTreeSubgroup p n]
  exact exponent_congruenceQuotient_multiEgsGroup_dvd_sylow E n

/-- Every congruence quotient $K_n$ of `multiEgsGroup E` over a prime $p$ is a $p$-group. -/
theorem isPGroup_congruenceQuotient_multiEgsGroup
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) (n : ℕ) :
    IsPGroup p (CongruenceQuotient (multiEgsGroup E) n) := by
  intro q
  refine ⟨n, ?_⟩
  obtain ⟨k, hk⟩ := exponent_congruenceQuotient_multiEgsGroup_dvd_pow E n
  rw [hk, pow_mul, Monoid.pow_exponent_eq_one, one_pow]

/-- Trivial inequality upper bound: $\exp(K_n) \le p^n$. -/
theorem exponent_congruenceQuotient_multiEgsGroup_le_pow
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) (n : ℕ) :
    Monoid.exponent (CongruenceQuotient (multiEgsGroup E) n) ≤ p ^ n :=
  Nat.le_of_dvd (Nat.pow_pos (Fact.out : p.Prime).pos)
    (exponent_congruenceQuotient_multiEgsGroup_dvd_pow E n)

/-- For any multi-EGS-group $K$ over a prime $p$, $\exp(K_1) = p$. -/
theorem IsMultiEgsGroup.exponent_congruenceQuotient_one {K : Subgroup (TreeAut (Fin p))}
    (hK : IsMultiEgsGroup K) :
    Monoid.exponent (CongruenceQuotient K 1) = p := by
  obtain ⟨E, -, rfl⟩ := hK
  exact exponent_congruenceQuotient_multiEgsGroup_one E

/-- For any multi-EGS-group $K$ over a prime $p$, $\exp(K_n) \mid p^n$. -/
theorem IsMultiEgsGroup.exponent_congruenceQuotient_dvd_pow {K : Subgroup (TreeAut (Fin p))}
    (hK : IsMultiEgsGroup K) (n : ℕ) :
    Monoid.exponent (CongruenceQuotient K n) ∣ p ^ n := by
  obtain ⟨E, -, rfl⟩ := hK
  exact exponent_congruenceQuotient_multiEgsGroup_dvd_pow E n

/-- For any multi-EGS-group $K$ over a prime $p$, $K_n$ is a $p$-group. -/
theorem IsMultiEgsGroup.isPGroup_congruenceQuotient {K : Subgroup (TreeAut (Fin p))}
    (hK : IsMultiEgsGroup K) (n : ℕ) :
    IsPGroup p (CongruenceQuotient K n) := by
  obtain ⟨E, -, rfl⟩ := hK
  exact isPGroup_congruenceQuotient_multiEgsGroup E n

/-- For any multi-EGS-group $K$ over a prime $p$, $\exp(K_n) \le p^n$. -/
theorem IsMultiEgsGroup.exponent_congruenceQuotient_le_pow {K : Subgroup (TreeAut (Fin p))}
    (hK : IsMultiEgsGroup K) (n : ℕ) :
    Monoid.exponent (CongruenceQuotient K n) ≤ p ^ n := by
  obtain ⟨E, -, rfl⟩ := hK
  exact exponent_congruenceQuotient_multiEgsGroup_le_pow E n

/-- For any `ggsGroup e` over a prime $p$, $\exp(G_1) = p$. -/
@[simp]
theorem exponent_congruenceQuotient_ggsGroup_one (e : Fin (p - 1) → ZMod p) :
    Monoid.exponent (CongruenceQuotient (ggsGroup e) 1) = p := by
  rw [← multiGgsGroup_span_singleton]
  exact exponent_congruenceQuotient_multiEgsGroup_one _

/-- For any `ggsGroup e` over a prime $p$, $\exp(G_n) \mid p^n$. -/
theorem exponent_congruenceQuotient_ggsGroup_dvd_pow (e : Fin (p - 1) → ZMod p) (n : ℕ) :
    Monoid.exponent (CongruenceQuotient (ggsGroup e) n) ∣ p ^ n := by
  rw [← multiGgsGroup_span_singleton]
  exact exponent_congruenceQuotient_multiEgsGroup_dvd_pow _ n

/-- For any `ggsGroup e` over a prime $p$, $G_n$ is a $p$-group. -/
theorem isPGroup_congruenceQuotient_ggsGroup (e : Fin (p - 1) → ZMod p) (n : ℕ) :
    IsPGroup p (CongruenceQuotient (ggsGroup e) n) := by
  rw [← multiGgsGroup_span_singleton]
  exact isPGroup_congruenceQuotient_multiEgsGroup _ n

/-- For any `ggsGroup e` over a prime $p$, $\exp(G_n) \le p^n$. -/
theorem exponent_congruenceQuotient_ggsGroup_le_pow (e : Fin (p - 1) → ZMod p) (n : ℕ) :
    Monoid.exponent (CongruenceQuotient (ggsGroup e) n) ≤ p ^ n := by
  rw [← multiGgsGroup_span_singleton]
  exact exponent_congruenceQuotient_multiEgsGroup_le_pow _ n

end SylowTreePrimeImplicit

end Papers.arxiv_2403_13715
