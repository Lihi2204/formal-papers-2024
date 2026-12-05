module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Ulfarsson, "BiSC: An algorithm for
   discovering generalized permutation patterns", arXiv:2411.17778,
   https://arxiv.org/abs/2411.17778v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2411_17778.BiSC

/-!
# Pattern Bases for the Unions of Dihedral and Alternating Subgroups

Formalization in Lean under standard Lean axioms of the dihedral and alternating subgroup
pattern-avoidance characterizations and `BiSC` verifications:

1. **Dihedral subgroups**: Realizing `dihedralPermSubgroup n ≤ Equiv.Perm (Fin n)` (isomorphic via
   `dihedralGroupMulEquiv` to `DihedralGroup n` of order `2 * n` for `3 ≤ n`, and `⊤` for `n ≤ 3`),
   we prove `dihedralFinPerms` equals the avoidance set of the `16` length-`4` patterns in
   `dihedralForbidden16` (a minimal mesh basis), recovered by `biscOnSet dihedralFinPerms 4 4`.
2. **Alternating subgroups**: Constructing parity-controlled box insertion `insertAtBox`, we show
   every odd `p` and box `box` admits an even `π` (`π.len ≤ p.len + 2`) containing
   `(p, Finset.univ \ {box})`, proving `alternatingFullMeshBasis` is the unique mesh basis for
   `alternatingFinPerms` and characterizing `biscOnSet alternatingFinPerms n m` for `m + 2 ≤ n`
   with explicit counterexamples for `m ≤ n < m + 2`.

## Main declarations

- **Dihedral subgroups & basis**: `dihedralRotPerm`, `dihedralReflPerm`, `dihedralPermHom`,
  `dihedralPermSubgroup`, `mem_dihedralPermSubgroup_iff`, `dihedralPermSubgroup_eq_closure`,
  `dihedralPermHom_injective`, `dihedralGroupMulEquiv`, `dihedralPermSubgroup_eq_top`,
  `natCard_dihedralPermSubgroup`, `IsDihedralFinPerm`, `dihedralFinPerms`,
  `IsDihedralFinPerm.of_containsClassical`, `isPermutationClass_dihedralFinPerms`,
  `dihedralForbidden16`, `card_dihedralForbidden16`, `dihedralForbidden16_eq_filter`,
  `isDihedralFinPerm_iff_avoids_dihedralForbidden16`, `dihedralFinPerms_eq_avoidsSet`,
  `isMeshBasis_dihedralForbidden16`.
- **Alternating subgroups, basis uniqueness & `BiSC`**: `IsAlternatingFinPerm`,
  `alternatingFinPerms`, `alternatingFullMeshBasis`, `insertAtBox`, `sign_insertAtBox`,
  `maxShading_insertAtBox`, `exists_alternating_containsMesh_compl_singleton`,
  `not_containsMesh_compl_singleton_of_alternating_len_succ`, `alternatingFinPerms_eq_avoidsSet`,
  `isMeshBasis_alternatingFullMeshBasis`, `avoidsSet_eq_alternatingFinPerms_iff`,
  `isMeshBasis_alternatingFinPerms_iff`, `not_isPermutationClass_alternatingFinPerms`,
  `isDihedralFinPermBool`, `biscOnSet_dihedralFinPerms_four_four`,
  `dihedralFinPerms_eq_avoidsSet_biscOnSet`, `biscOnSet_alternatingFinPerms_eq_filter_fullMesh`,
  `isFullyShadedMesh_of_mem_biscOnSet_alternatingFinPerms`,
  `biscOnSet_alternating_two_two_counterexample`, `biscOnSet_alternating_three_two_counterexample`.

## Source correspondence

Corresponds to Section 2.2 (`\label{subsec:appl}`, lines 518–542) of
`bisc_subm.tex` (`arXiv:2411.17778v1`):
- `\label{conj:dihedral}` (lines 518–531): `dihedralPermSubgroup`, `dihedralGroupMulEquiv`,
  `dihedralFinPerms`, `dihedralForbidden16`, `dihedralFinPerms_eq_avoidsSet`,
  `isMeshBasis_dihedralForbidden16`, `biscOnSet_dihedralFinPerms_four_four`.
- `\label{conj:alternating}` (lines 532–542): `alternatingFinPerms`, `alternatingFullMeshBasis`,
  `exists_alternating_containsMesh_compl_singleton`, `avoidsSet_eq_alternatingFinPerms_iff`,
  `isMeshBasis_alternatingFinPerms_iff`, `biscOnSet_alternatingFinPerms_eq_filter_fullMesh`.

## Formalization Notes

In `bisc_subm.tex` (`arXiv:2411.17778v1`, Section 2.2,
lines 533–534), the prose states that running `BiSC(A_{≤ n}, m)` on `A = alternatingFinPerms` for
any `n ≥ m` always outputs fully shaded mesh patterns. For `m ≤ n < m + 2`, at `(n, m) = (2, 2)`
`BiSC` outputs `(21, ∅)` (`biscOnSet_alternating_two_two_counterexample`), and at `(n, m) = (3, 2)`
it outputs `(21, {(0, 1), (1, 0), (1, 2), (2, 1)})` of shading size `4 < 9`
(`biscOnSet_alternating_three_two_counterexample`); full shading holds for all `m + 2 ≤ n`
(`biscOnSet_alternatingFinPerms_eq_filter_fullMesh`).
-/

@[expose] public section

namespace Papers.arxiv_2411_17778

/-! ### 1. The Dihedral Subgroups of Symmetric Groups (`dihedralPermSubgroup`) -/

/-- Cyclic rotation permutation on `Fin n` indexed by `k : ZMod n`, sending `j ↦ j - k` modulo `n`
for `0 < n` (and equal to `1` when `n = 0`). -/
def dihedralRotPerm : ∀ {n : ℕ}, ZMod n → Equiv.Perm (Fin n)
  | 0, _ => 1
  | n + 1, k =>
      { toFun := fun j ↦ j - (ZMod.finEquiv (n + 1)).symm k
        invFun := fun j ↦ j + (ZMod.finEquiv (n + 1)).symm k
        left_inv := fun j ↦ sub_add_cancel j _
        right_inv := fun j ↦ add_sub_cancel_right j _ }

/-- Reflection permutation on `Fin n` indexed by `k : ZMod n`, sending `j ↦ k - j` modulo `n`
for `0 < n` (and equal to `1` when `n = 0`). -/
def dihedralReflPerm : ∀ {n : ℕ}, ZMod n → Equiv.Perm (Fin n)
  | 0, _ => 1
  | n + 1, k =>
      { toFun := fun j ↦ (ZMod.finEquiv (n + 1)).symm k - j
        invFun := fun j ↦ (ZMod.finEquiv (n + 1)).symm k - j
        left_inv := fun j ↦ sub_sub_cancel _ j
        right_inv := fun j ↦ sub_sub_cancel _ j }

@[simp, grind =] theorem dihedralRotPerm_zero (k : ZMod 0) : dihedralRotPerm k = 1 := rfl
@[simp, grind =] theorem dihedralReflPerm_zero (k : ZMod 0) : dihedralReflPerm k = 1 := rfl

@[simp, grind =] theorem dihedralRotPerm_apply {n : ℕ} [NeZero n] (k : ZMod n) (j : Fin n) :
    dihedralRotPerm k j = j - (ZMod.finEquiv n).symm k := by
  rcases n with _ | n
  · exact (NeZero.ne 0 rfl).elim
  · rfl

@[simp, grind =] theorem dihedralReflPerm_apply {n : ℕ} [NeZero n] (k : ZMod n) (j : Fin n) :
    dihedralReflPerm k j = (ZMod.finEquiv n).symm k - j := by
  rcases n with _ | n
  · exact (NeZero.ne 0 rfl).elim
  · rfl

/-- Canonical group homomorphism `DihedralGroup n →* Equiv.Perm (Fin n)` realizing symmetries of
the regular `n`-gon on vertices `0, 1, ..., n - 1` in cyclic order (`1` when `n = 0`). -/
def dihedralPermHom (n : ℕ) : DihedralGroup n →* Equiv.Perm (Fin n) where
  toFun
    | .r k => dihedralRotPerm k
    | .sr k => dihedralReflPerm k
  map_one' := by
    rcases n with _ | n
    · rfl
    · refine Equiv.ext fun j ↦ ?_
      change dihedralRotPerm (0 : ZMod (n + 1)) j = j
      rw [dihedralRotPerm_apply, map_zero, sub_zero]
  map_mul' := by
    rcases n with _ | n
    · rintro (_ | _) (_ | _) <;> rfl
    · rintro (i | i) (j | j) <;> refine Equiv.ext fun x ↦ ?_ <;>
        simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
          DihedralGroup.sr_mul_sr, Equiv.Perm.coe_mul, Function.comp_apply,
          dihedralRotPerm_apply, dihedralReflPerm_apply, map_add, map_neg,
          sub_eq_add_neg, neg_add_rev, neg_neg] <;> ac_rfl

@[simp, grind =] theorem dihedralPermHom_r {n : ℕ} (k : ZMod n) :
    dihedralPermHom n (.r k) = dihedralRotPerm k := rfl

@[simp, grind =] theorem dihedralPermHom_sr {n : ℕ} (k : ZMod n) :
    dihedralPermHom n (.sr k) = dihedralReflPerm k := rfl

/-- The dihedral subgroup of `Equiv.Perm (Fin n)` acting as rotational and reflectional symmetries
of the regular `n`-gon (`{1} = ⊤` when `n = 0`). -/
def dihedralPermSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n)) :=
  (dihedralPermHom n).range

theorem dihedralPermSubgroup_def (n : ℕ) :
    dihedralPermSubgroup n = (dihedralPermHom n).range := rfl

/-- Explicit elementwise characterization of `dihedralPermSubgroup n` for `0 < n`: rotations
`j ↦ j + k` and reflections `j ↦ k - j` in `Fin n`. -/
theorem mem_dihedralPermSubgroup_iff {n : ℕ} [NeZero n] {σ : Equiv.Perm (Fin n)} :
    σ ∈ dihedralPermSubgroup n ↔
      (∃ k : Fin n, ∀ j : Fin n, σ j = j + k) ∨ (∃ k : Fin n, ∀ j : Fin n, σ j = k - j) := by
  change (∃ g : DihedralGroup n, dihedralPermHom n g = σ) ↔ _
  constructor
  · rintro ⟨k | k, rfl⟩
    · left
      refine ⟨-((ZMod.finEquiv n).symm k), fun j ↦ ?_⟩
      rw [dihedralPermHom_r, dihedralRotPerm_apply, sub_eq_add_neg]
    · right
      exact ⟨(ZMod.finEquiv n).symm k, fun j ↦ by rw [dihedralPermHom_sr, dihedralReflPerm_apply]⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨.r (-ZMod.finEquiv n k), Equiv.ext fun j ↦ ?_⟩
      rw [dihedralPermHom_r, dihedralRotPerm_apply, map_neg, sub_neg_eq_add,
        RingEquiv.symm_apply_apply, hk]
    · refine ⟨.sr (ZMod.finEquiv n k), Equiv.ext fun j ↦ ?_⟩
      rw [dihedralPermHom_sr, dihedralReflPerm_apply, RingEquiv.symm_apply_apply, hk]

/-- Every cyclic shift `finCycle k` (`j ↦ j + k`) belongs to `dihedralPermSubgroup n`. -/
theorem finCycle_mem_dihedralPermSubgroup {n : ℕ} (k : Fin n) :
    finCycle k ∈ dihedralPermSubgroup n := by
  have : NeZero n := NeZero.of_pos k.pos
  exact mem_dihedralPermSubgroup_iff.mpr (Or.inl ⟨k, fun _ ↦ rfl⟩)

/-- The unit cyclic rotation `finRotate n` belongs to `dihedralPermSubgroup n`. -/
theorem finRotate_mem_dihedralPermSubgroup (n : ℕ) : finRotate n ∈ dihedralPermSubgroup n := by
  rcases n with _ | n
  · exact Subgroup.one_mem _
  · exact mem_dihedralPermSubgroup_iff.mpr (Or.inl ⟨1, fun j ↦ finRotate_apply j⟩)

private lemma revPerm_eq_last_sub {n : ℕ} (j : Fin (n + 1)) :
    (Fin.revPerm j : Fin (n + 1)) = Fin.last n - j := by
  apply Fin.ext
  rw [Fin.revPerm_apply, Fin.val_rev, Fin.sub_val_of_le (Fin.le_last j), Fin.val_last]
  omega

/-- The order-reversing reflection `Fin.revPerm` (`j ↦ n - 1 - j`) belongs to
`dihedralPermSubgroup n`. -/
theorem revPerm_mem_dihedralPermSubgroup (n : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin n)) ∈ dihedralPermSubgroup n := by
  rcases n with _ | n
  · have hEq : (Fin.revPerm : Equiv.Perm (Fin 0)) = 1 := Equiv.ext fun i ↦ Fin.elim0 i
    exact hEq ▸ Subgroup.one_mem _
  · exact mem_dihedralPermSubgroup_iff.mpr (Or.inr ⟨Fin.last n, revPerm_eq_last_sub⟩)

/-- For every `n : ℕ`, `dihedralPermSubgroup n` is generated by `finRotate n` and `Fin.revPerm`. -/
theorem dihedralPermSubgroup_eq_closure (n : ℕ) :
    dihedralPermSubgroup n = Subgroup.closure {finRotate n, Fin.revPerm} := by
  apply le_antisymm
  · rcases n with _ | n
    · intro σ _
      have hEq : σ = 1 := Equiv.ext fun i ↦ Fin.elim0 i
      exact hEq ▸ Subgroup.one_mem _
    · intro σ hσ
      have hrot_pow : ∀ m : ℕ, (finRotate (n + 1)) ^ m ∈
          Subgroup.closure ({finRotate (n + 1), Fin.revPerm} : Set (Equiv.Perm (Fin (n + 1)))) :=
        fun m ↦ Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) m
      have hrev : (Fin.revPerm : Equiv.Perm (Fin (n + 1))) ∈
          Subgroup.closure ({finRotate (n + 1), Fin.revPerm} : Set (Equiv.Perm (Fin (n + 1)))) :=
        Subgroup.subset_closure (by simp)
      have hcycle : ∀ k : Fin (n + 1), finCycle k ∈
          Subgroup.closure ({finRotate (n + 1), Fin.revPerm} : Set (Equiv.Perm (Fin (n + 1)))) := by
        intro k
        have heq : finCycle k = (finRotate (n + 1)) ^ k.val := Equiv.ext fun j ↦ by
          rw [finCycle_eq_finRotate_iterate, Equiv.Perm.coe_pow]
        exact heq ▸ hrot_pow k.val
      rcases mem_dihedralPermSubgroup_iff.mp hσ with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hEq : σ = finCycle k := Equiv.ext hk
        exact hEq ▸ hcycle k
      · have hEq : σ = finCycle (k + 1) * Fin.revPerm := Equiv.ext fun j ↦ by
          change σ j = finCycle (k + 1) (Fin.revPerm j)
          rw [hk j, finCycle_apply, revPerm_eq_last_sub]
          have hlast : (Fin.last n : Fin (n + 1)) + 1 = 0 := by
            apply Fin.ext; simp [Fin.add_def]
          calc
            k - j = k - j + (Fin.last n + 1) := by rw [hlast, add_zero]
            _ = Fin.last n - j + (k + 1) := by simp only [sub_eq_add_neg]; ac_rfl
        exact hEq ▸ Subgroup.mul_mem _ (hcycle (k + 1)) hrev
  · rw [Subgroup.closure_le]
    rintro σ (rfl | rfl)
    · exact finRotate_mem_dihedralPermSubgroup n
    · exact revPerm_mem_dihedralPermSubgroup n

/-- For `3 ≤ n`, `dihedralPermHom n` is injective (`DihedralGroup n` acts faithfully on the
vertices of the regular `n`-gon). -/
theorem dihedralPermHom_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (dihedralPermHom n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 3 m, injective_iff_map_eq_one]
  rintro (k | k) h
  · have h0 : dihedralPermHom (m + 3) (.r k) 0 = 0 := congrArg (fun f ↦ f 0) h
    rw [dihedralPermHom_r, dihedralRotPerm_apply, zero_sub, neg_eq_zero] at h0
    have hk : k = 0 := (ZMod.finEquiv (m + 3)).symm.injective (by simpa using h0)
    subst hk; rfl
  · have h0 : dihedralPermHom (m + 3) (.sr k) 0 = 0 := congrArg (fun f ↦ f 0) h
    have h1 : dihedralPermHom (m + 3) (.sr k) 1 = 1 := congrArg (fun f ↦ f 1) h
    rw [dihedralPermHom_sr, dihedralReflPerm_apply, sub_zero] at h0
    rw [dihedralPermHom_sr, dihedralReflPerm_apply, h0, sub_eq_iff_eq_add] at h1
    have hval : (0 : Fin (m + 3)).val = ((1 : Fin (m + 3)) + 1).val := congrArg Fin.val h1
    rw [Fin.val_zero, Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega)] at hval
    omega

/-- Explicit multiplicative group isomorphism `DihedralGroup n ≃* dihedralPermSubgroup n` for all
`3 ≤ n`, mapping `.r k` to `dihedralRotPerm k` and `.sr k` to `dihedralReflPerm k`. -/
noncomputable def dihedralGroupMulEquiv {n : ℕ} (hn : 3 ≤ n) :
    DihedralGroup n ≃* dihedralPermSubgroup n :=
  MonoidHom.ofInjective (dihedralPermHom_injective hn)

@[simp, grind =] theorem coe_dihedralGroupMulEquiv_apply {n : ℕ} (hn : 3 ≤ n)
    (g : DihedralGroup n) :
    ((dihedralGroupMulEquiv hn g : dihedralPermSubgroup n) : Equiv.Perm (Fin n)) =
      dihedralPermHom n g := rfl

theorem coe_dihedralGroupMulEquiv_r {n : ℕ} (hn : 3 ≤ n) (k : ZMod n) :
    ((dihedralGroupMulEquiv hn (.r k) : dihedralPermSubgroup n) : Equiv.Perm (Fin n)) =
      dihedralRotPerm k := rfl

theorem coe_dihedralGroupMulEquiv_sr {n : ℕ} (hn : 3 ≤ n) (k : ZMod n) :
    ((dihedralGroupMulEquiv hn (.sr k) : dihedralPermSubgroup n) : Equiv.Perm (Fin n)) =
      dihedralReflPerm k := rfl

/-- For `3 ≤ n`, `dihedralPermSubgroup n` has cardinality `2 * n`. -/
theorem natCard_dihedralPermSubgroup {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (dihedralPermSubgroup n) = 2 * n := by
  rw [Nat.card_congr (dihedralGroupMulEquiv hn).symm.toEquiv, DihedralGroup.nat_card]

/-- For `n ≤ 3` (`n = 0, 1, 2, 3`), every permutation of `Fin n` is a dihedral symmetry
(`dihedralPermSubgroup n = ⊤`). -/
theorem dihedralPermSubgroup_eq_top {n : ℕ} (hn : n ≤ 3) :
    dihedralPermSubgroup n = ⊤ := by
  rcases n with _ | _ | _ | _ | n
  · rw [eq_top_iff]; intro σ _
    exact (Equiv.ext fun i ↦ Fin.elim0 i : σ = 1) ▸ Subgroup.one_mem _
  · rw [eq_top_iff]; intro σ _
    have hEq : σ = 1 := Equiv.ext fun i ↦ Fin.ext (by have := (σ i).isLt; have := i.isLt; omega)
    exact hEq ▸ Subgroup.one_mem _
  · rw [eq_top_iff]; intro σ _
    have fin2_cases : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases fin2_cases (σ 0) with h0 | h0
    · have hEq : σ = 1 := Equiv.ext fun i ↦ by
        fin_cases i
        · exact h0
        · rcases fin2_cases (σ 1) with h1 | h1
          · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
          · exact h1
      exact hEq ▸ Subgroup.one_mem _
    · have hEq : σ = Fin.revPerm := Equiv.ext fun i ↦ by
        fin_cases i
        · exact h0
        · rcases fin2_cases (σ 1) with h1 | h1
          · exact h1
          · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
      exact hEq ▸ revPerm_mem_dihedralPermSubgroup 2
  · exact Subgroup.eq_top_of_card_eq _
      ((natCard_dihedralPermSubgroup (le_refl 3)).trans
        (by rw [Nat.card_eq_fintype_card]; decide))
  · omega

instance instDecidableMemDihedralPermSubgroup :
    ∀ n : ℕ, DecidablePred (· ∈ dihedralPermSubgroup n)
  | 0, _ => isTrue (by rw [dihedralPermSubgroup_eq_top (Nat.zero_le 3)]; trivial)
  | n + 1, σ =>
      decidable_of_iff
        (((List.finRange (n + 1)).any fun k ↦
            (List.finRange (n + 1)).all fun j ↦ decide (σ j = j + k)) ||
          ((List.finRange (n + 1)).any fun k ↦
            (List.finRange (n + 1)).all fun j ↦ decide (σ j = k - j)))
        (by simp [mem_dihedralPermSubgroup_iff])

instance instFintypeDihedralPermSubgroup (n : ℕ) : Fintype (dihedralPermSubgroup n) :=
  Subtype.fintype (· ∈ dihedralPermSubgroup n)

/-- `Fintype.card` form of `natCard_dihedralPermSubgroup` for `3 ≤ n`. -/
theorem card_dihedralPermSubgroup {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (dihedralPermSubgroup n) = 2 * n := by
  rw [← Nat.card_eq_fintype_card, natCard_dihedralPermSubgroup hn]

/-- Predicate identifying finite permutations belonging to the dihedral subgroup of their length. -/
def IsDihedralFinPerm (π : FinPerm) : Prop :=
  π.perm ∈ dihedralPermSubgroup π.len

theorem isDihedralFinPerm_def (π : FinPerm) :
    IsDihedralFinPerm π ↔ π.perm ∈ dihedralPermSubgroup π.len := Iff.rfl

instance instDecidablePredIsDihedralFinPerm : DecidablePred IsDihedralFinPerm := fun π ↦
  inferInstanceAs (Decidable (π.perm ∈ dihedralPermSubgroup π.len))

/-- The union `D = ⋃ n, D_n` of all dihedral permutation subgroups across all lengths `n : ℕ`. -/
def dihedralFinPerms : Set FinPerm :=
  {π | IsDihedralFinPerm π}

@[simp, grind =] theorem mem_dihedralFinPerms {π : FinPerm} :
    π ∈ dihedralFinPerms ↔ IsDihedralFinPerm π := Iff.rfl

@[simp] theorem isDihedralFinPerm_epsilon : IsDihedralFinPerm epsilon :=
  Subgroup.one_mem _

theorem isDihedralFinPerm_of_len_le_three {π : FinPerm} (h : π.len ≤ 3) :
    IsDihedralFinPerm π := by
  rw [IsDihedralFinPerm, dihedralPermSubgroup_eq_top h]
  trivial

/-! ### 2. Resolution of the Dihedral Avoidance Conjecture (`dihedralFinPerms_eq_avoidsSet`) -/

private def subpermPerm {n k : ℕ} (σ : Equiv.Perm (Fin n)) (e : Fin k ↪o Fin n) :
    Equiv.Perm (Fin k) :=
  ((ofPerm σ).subpermAt e).perm

private lemma exists_orderEmb_subpermPerm_mul {n k : ℕ} (σ τ : Equiv.Perm (Fin n))
    (e : Fin k ↪o Fin n) :
    ∃ e' : Fin k ↪o Fin n,
      subpermPerm (σ * τ) e = subpermPerm σ e' * subpermPerm τ e := by
  let S : Finset (Fin n) := Finset.univ.map ⟨fun i : Fin k ↦ τ (e i), τ.injective.comp e.injective⟩
  have hS : S.card = k := by simp [S]
  let iso : Fin k ≃o S := S.orderIsoOfFin hS
  let subEmb : S ↪o Fin n := OrderEmbedding.ofStrictMono Subtype.val fun _ _ h ↦ h
  let e' : Fin k ↪o Fin n := iso.toOrderEmbedding.trans subEmb
  refine ⟨e', ?_⟩
  let g : Fin k → Fin k := fun i ↦
    iso.symm ⟨τ (e i), Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hg_iso : IsOrderIsomorphic g (fun i ↦ τ (e i)) := fun i j ↦
    iso.symm.lt_iff_lt.trans Subtype.mk_lt_mk
  have hperm_iso : IsOrderIsomorphic (subpermPerm τ e) g :=
    (isOrderIsomorphic_subpermAt (ofPerm τ) e).trans hg_iso.symm
  have hsm : StrictMono (g ∘ (subpermPerm τ e).symm) := fun a b hab ↦
    (hperm_iso _ _).mp (by simpa using hab)
  have hg_eq : ∀ i : Fin k, subpermPerm τ e i = g i := fun i ↦ by
    simpa using (congrFun hsm.eq_id (subpermPerm τ e i)).symm
  have hτe : ∀ i : Fin k, τ (e i) = e' (subpermPerm τ e i) := fun i ↦ by
    rw [hg_eq i]
    change τ (e i) = (iso (iso.symm ⟨τ (e i), _⟩)).1
    rw [OrderIso.apply_symm_apply]
  have hcomp_iso :
      IsOrderIsomorphic (subpermPerm σ e' * subpermPerm τ e) (fun i ↦ (σ * τ) (e i)) := by
    intro i j
    change subpermPerm σ e' (subpermPerm τ e i) < subpermPerm σ e' (subpermPerm τ e j) ↔
      σ (τ (e i)) < σ (τ (e j))
    rw [hτe i, hτe j]
    exact isOrderIsomorphic_subpermAt (ofPerm σ) e' _ _
  exact IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm
    ((isOrderIsomorphic_subpermAt (ofPerm (σ * τ)) e).trans hcomp_iso.symm)

private lemma subpermPerm_finRotate_mem_dihedral {n k : ℕ} (e : Fin k ↪o Fin n) :
    subpermPerm (finRotate n) e ∈ dihedralPermSubgroup k := by
  rcases k with _ | k
  · rw [dihedralPermSubgroup_eq_top (Nat.zero_le 3)]; trivial
  · rcases n with _ | n
    · exact Fin.elim0 (e 0)
    · by_cases hlast : e (Fin.last k) = Fin.last n
      · have hiso : IsOrderIsomorphic (finRotate (k + 1))
            (fun i : Fin (k + 1) ↦ finRotate (n + 1) (e i)) := by
          intro i j
          dsimp only
          by_cases hi : i = Fin.last k <;> by_cases hj : j = Fin.last k
          · subst hi; subst hj; simp
          · subst hi
            have hej : e j ≠ Fin.last n := fun h ↦ hj (e.injective (h.trans hlast.symm))
            rw [finRotate_last, hlast, finRotate_last, Fin.lt_def, Fin.lt_def,
              coe_finRotate_of_ne_last hj, coe_finRotate_of_ne_last hej]
            exact ⟨fun _ ↦ Nat.zero_lt_succ _, fun _ ↦ Nat.zero_lt_succ _⟩
          · subst hj
            have hei : e i ≠ Fin.last n := fun h ↦ hi (e.injective (h.trans hlast.symm))
            rw [finRotate_last, hlast, finRotate_last, Fin.lt_def, Fin.lt_def,
              coe_finRotate_of_ne_last hi, coe_finRotate_of_ne_last hei]
            exact ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun h ↦ absurd h (Nat.not_lt_zero _)⟩
          · have hei : e i ≠ Fin.last n := fun h ↦ hi (e.injective (h.trans hlast.symm))
            have hej : e j ≠ Fin.last n := fun h ↦ hj (e.injective (h.trans hlast.symm))
            rw [Fin.lt_def, Fin.lt_def, coe_finRotate_of_ne_last hi, coe_finRotate_of_ne_last hj,
              coe_finRotate_of_ne_last hei, coe_finRotate_of_ne_last hej,
              Nat.add_lt_add_iff_right, Nat.add_lt_add_iff_right, ← Fin.lt_def, ← Fin.lt_def]
            exact e.lt_iff_lt.symm
        have hEq : subpermPerm (finRotate (n + 1)) e = finRotate (k + 1) :=
          IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm
            ((isOrderIsomorphic_subpermAt (ofPerm (finRotate (n + 1))) e).trans hiso.symm)
        rw [hEq]
        exact finRotate_mem_dihedralPermSubgroup (k + 1)
      · have hiso : IsOrderIsomorphic (1 : Equiv.Perm (Fin (k + 1)))
            (fun i : Fin (k + 1) ↦ finRotate (n + 1) (e i)) := by
          intro i j
          dsimp only
          have hei : e i ≠ Fin.last n := fun h ↦
            hlast (le_antisymm (Fin.le_last _) (h ▸ e.monotone (Fin.le_last i)))
          have hej : e j ≠ Fin.last n := fun h ↦
            hlast (le_antisymm (Fin.le_last _) (h ▸ e.monotone (Fin.le_last j)))
          change i < j ↔ finRotate (n + 1) (e i) < finRotate (n + 1) (e j)
          rw [Fin.lt_def (a := finRotate (n + 1) (e i)), coe_finRotate_of_ne_last hei,
            coe_finRotate_of_ne_last hej, Nat.add_lt_add_iff_right, ← Fin.lt_def]
          exact e.lt_iff_lt.symm
        have hEq : subpermPerm (finRotate (n + 1)) e = 1 :=
          IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm
            ((isOrderIsomorphic_subpermAt (ofPerm (finRotate (n + 1))) e).trans hiso.symm)
        rw [hEq]
        exact Subgroup.one_mem _

private lemma subpermPerm_revPerm_mem_dihedral {n k : ℕ} (e : Fin k ↪o Fin n) :
    subpermPerm (Fin.revPerm : Equiv.Perm (Fin n)) e ∈ dihedralPermSubgroup k := by
  have hiso : IsOrderIsomorphic (Fin.revPerm : Equiv.Perm (Fin k))
      (fun i : Fin k ↦ (Fin.revPerm : Equiv.Perm (Fin n)) (e i)) := fun i j ↦ by
    change i.rev < j.rev ↔ (e i).rev < (e j).rev
    rw [Fin.rev_lt_rev, Fin.rev_lt_rev, e.lt_iff_lt]
  have hEq : subpermPerm (Fin.revPerm : Equiv.Perm (Fin n)) e = Fin.revPerm :=
    IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm
      ((isOrderIsomorphic_subpermAt (ofPerm (Fin.revPerm : Equiv.Perm (Fin n))) e).trans hiso.symm)
  rw [hEq]
  exact revPerm_mem_dihedralPermSubgroup k

/-- `IsDihedralFinPerm` is downward closed under classical pattern containment: every induced
subpermutation of a dihedral permutation is itself a dihedral permutation. -/
theorem IsDihedralFinPerm.of_containsClassical {π q : FinPerm} (hπ : IsDihedralFinPerm π)
    (hc : ContainsClassical π q) : IsDihedralFinPerm q := by
  rcases hc with ⟨e, he⟩
  rw [← he]
  cases π with | mk n σ =>
  change subpermPerm σ e ∈ dihedralPermSubgroup q.len
  let M : Submonoid (Equiv.Perm (Fin n)) :=
    { carrier := {τ | ∀ (k : ℕ) (f : Fin k ↪o Fin n),
        subpermPerm τ f ∈ dihedralPermSubgroup k}
      one_mem' := fun k f ↦ by
        have hiso : IsOrderIsomorphic (1 : Equiv.Perm (Fin k)) (fun i ↦ f i) :=
          fun i j ↦ f.lt_iff_lt.symm
        have hEq : subpermPerm (1 : Equiv.Perm (Fin n)) f = 1 :=
          IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm
            ((isOrderIsomorphic_subpermAt (ofPerm (1 : Equiv.Perm (Fin n))) f).trans hiso.symm)
        exact hEq ▸ Subgroup.one_mem _
      mul_mem' := fun {τ₁ τ₂} h₁ h₂ k f ↦ by
        obtain ⟨f', hf'⟩ := exists_orderEmb_subpermPerm_mul τ₁ τ₂ f
        rw [hf']
        exact Subgroup.mul_mem _ (h₁ k f') (h₂ k f) }
  let H : Subgroup (Equiv.Perm (Fin n)) :=
    { M with
      inv_mem' := fun {τ} hτ ↦ by
        have hpow : τ ^ Fintype.card (Equiv.Perm (Fin n)) = 1 := pow_card_eq_one
        have hpos : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
        have hinv : τ⁻¹ = τ ^ (Fintype.card (Equiv.Perm (Fin n)) - 1) := by
          apply mul_left_cancel (a := τ)
          rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hpos, hpow]
        rw [hinv]
        exact M.pow_mem hτ _ }
  have hle : dihedralPermSubgroup n ≤ H := by
    rw [dihedralPermSubgroup_eq_closure, Subgroup.closure_le]
    rintro τ (rfl | rfl) k f
    · exact subpermPerm_finRotate_mem_dihedral f
    · exact subpermPerm_revPerm_mem_dihedral f
  exact hle hπ q.len e

/-- The union `dihedralFinPerms` of all dihedral subgroups is a classical permutation class. -/
theorem isPermutationClass_dihedralFinPerms : IsPermutationClass dihedralFinPerms :=
  isPermutationClass_iff_hereditary.mpr fun _ _ hπ hc ↦ hπ.of_containsClassical hc

/-- The `16` classical length-`4` patterns characterizing the union of all dihedral subgroups:
`3142, 1342, 2314, 2134, 3241, 4231, 3421, 4213, 2413, 1324, 3124, 1423, 2431, 4312, 4132, 1243`.
-/
def dihedralForbidden16 : Finset FinPerm :=
  {ofOneLine [3, 1, 4, 2] (by decide) (by decide), ofOneLine [1, 3, 4, 2] (by decide) (by decide),
   ofOneLine [2, 3, 1, 4] (by decide) (by decide), ofOneLine [2, 1, 3, 4] (by decide) (by decide),
   perm3241, ofOneLine [4, 2, 3, 1] (by decide) (by decide),
   ofOneLine [3, 4, 2, 1] (by decide) (by decide), ofOneLine [4, 2, 1, 3] (by decide) (by decide),
   ofOneLine [2, 4, 1, 3] (by decide) (by decide), perm1324,
   ofOneLine [3, 1, 2, 4] (by decide) (by decide), ofOneLine [1, 4, 2, 3] (by decide) (by decide),
   ofOneLine [2, 4, 3, 1] (by decide) (by decide), ofOneLine [4, 3, 1, 2] (by decide) (by decide),
   ofOneLine [4, 1, 3, 2] (by decide) (by decide), perm1243}

/-- `dihedralForbidden16` consists of `16` distinct permutations. -/
@[simp, grind =] theorem card_dihedralForbidden16 : dihedralForbidden16.card = 16 := by decide

/-- `dihedralForbidden16` is precisely the set of all non-dihedral permutations of length `4`. -/
theorem dihedralForbidden16_eq_filter :
    dihedralForbidden16 = (permsOfLen 4).filter (fun p ↦ ¬ IsDihedralFinPerm p) := by decide

theorem len_eq_four_of_mem_dihedralForbidden16 {p : FinPerm} (hp : p ∈ dihedralForbidden16) :
    p.len = 4 := by
  rw [dihedralForbidden16_eq_filter, Finset.mem_filter, mem_permsOfLen] at hp; exact hp.1

theorem not_isDihedralFinPerm_of_mem_dihedralForbidden16 {p : FinPerm}
    (hp : p ∈ dihedralForbidden16) : ¬ IsDihedralFinPerm p := by
  rw [dihedralForbidden16_eq_filter, Finset.mem_filter] at hp; exact hp.2

private def revFinPerm (π : FinPerm) : FinPerm := ⟨π.len, π.perm * Fin.revPerm⟩

private lemma revFinPerm_involutive (π : FinPerm) : revFinPerm (revFinPerm π) = π := by
  cases π with | mk n σ =>
  dsimp [revFinPerm]; congr 1; refine Equiv.ext fun i ↦ ?_
  change σ i.rev.rev = σ i; rw [Fin.rev_rev]

private lemma isDihedralFinPerm_revFinPerm_iff {π : FinPerm} :
    IsDihedralFinPerm (revFinPerm π) ↔ IsDihedralFinPerm π :=
  (dihedralPermSubgroup π.len).mul_mem_cancel_right (revPerm_mem_dihedralPermSubgroup π.len)

private lemma containsClassical_revFinPerm_iff {π p : FinPerm} :
    ContainsClassical (revFinPerm π) (revFinPerm p) ↔ ContainsClassical π p := by
  have imp : ∀ {σ q : FinPerm}, ContainsClassical σ q →
      ContainsClassical (revFinPerm σ) (revFinPerm q) := by
    rintro ⟨n, σ⟩ ⟨k, q⟩ ⟨e, he⟩
    let e_rev : Fin k ↪o Fin n :=
      OrderEmbedding.ofStrictMono (fun i : Fin k ↦ (e i.rev).rev) fun i j hij ↦
        Fin.rev_lt_rev.mpr (e.strictMono (Fin.rev_lt_rev.mpr hij))
    refine ⟨e_rev, (flattenTuple_eq_of_isOrderIsomorphic _ rfl fun i j ↦ ?_).symm⟩
    have hsub := isOrderIsomorphic_of_subpermAt_eq e he i.rev j.rev
    change q i.rev < q j.rev ↔ σ (e i.rev).rev.rev < σ (e j.rev).rev.rev
    rw [Fin.rev_rev, Fin.rev_rev]; exact hsub.symm
  exact ⟨fun h ↦ by simpa [revFinPerm_involutive] using imp h, imp⟩

private lemma revFinPerm_mem_dihedralForbidden16 {p : FinPerm} (hp : p ∈ dihedralForbidden16) :
    revFinPerm p ∈ dihedralForbidden16 := by
  rw [dihedralForbidden16_eq_filter, Finset.mem_filter, mem_permsOfLen] at hp ⊢
  exact ⟨hp.1, fun hd ↦ hp.2 (isDihedralFinPerm_revFinPerm_iff.mp hd)⟩

private def quadPos {α : Type*} (x₀ x₁ x₂ x₃ : α) : Fin 4 → α
  | ⟨0, _⟩ => x₀ | ⟨1, _⟩ => x₁ | ⟨2, _⟩ => x₂ | ⟨3, _⟩ => x₃

@[simp] private lemma quadPos_0 {α : Type*} (x₀ x₁ x₂ x₃ : α) : quadPos x₀ x₁ x₂ x₃ 0 = x₀ := rfl
@[simp] private lemma quadPos_1 {α : Type*} (x₀ x₁ x₂ x₃ : α) : quadPos x₀ x₁ x₂ x₃ 1 = x₁ := rfl
@[simp] private lemma quadPos_2 {α : Type*} (x₀ x₁ x₂ x₃ : α) : quadPos x₀ x₁ x₂ x₃ 2 = x₂ := rfl
@[simp] private lemma quadPos_3 {α : Type*} (x₀ x₁ x₂ x₃ : α) : quadPos x₀ x₁ x₂ x₃ 3 = x₃ := rfl

private def quadEmb {n : ℕ} {x₀ x₁ x₂ x₃ : Fin n} (h01 : x₀.val < x₁.val)
    (h12 : x₁.val < x₂.val) (h23 : x₂.val < x₃.val) : Fin 4 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (quadPos x₀ x₁ x₂ x₃) fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all only [quadPos, Fin.mk_lt_mk] <;> omega

private lemma containsClassical_of_quad {n : ℕ} (σ : Equiv.Perm (Fin n)) {l : List ℕ}
    (hl_len : l.length = 4) (hl_mem : ∀ x ∈ l, 1 ≤ x ∧ x ≤ l.length) (hl_nd : l.Nodup)
    {x₀ x₁ x₂ x₃ : Fin n} (h01 : x₀.val < x₁.val) (h12 : x₁.val < x₂.val)
    (h23 : x₂.val < x₃.val) (a b c d : Fin 4)
    (hvals : l[a.val]? = some 1 ∧ l[b.val]? = some 2 ∧ l[c.val]? = some 3 ∧ l[d.val]? = some 4)
    (hw01 : (σ (quadPos x₀ x₁ x₂ x₃ a)).val < (σ (quadPos x₀ x₁ x₂ x₃ b)).val)
    (hw12 : (σ (quadPos x₀ x₁ x₂ x₃ b)).val < (σ (quadPos x₀ x₁ x₂ x₃ c)).val)
    (hw23 : (σ (quadPos x₀ x₁ x₂ x₃ c)).val < (σ (quadPos x₀ x₁ x₂ x₃ d)).val) :
    ContainsClassical (ofPerm σ) (ofOneLine l hl_mem hl_nd) := by
  let p := ofOneLine l hl_mem hl_nd
  have hp : p.len = 4 := hl_len
  let e : Fin p.len ↪o Fin n :=
    (Fin.castOrderIso hp).toOrderEmbedding.trans (quadEmb h01 h12 h23)
  refine ⟨e, (flattenTuple_eq_of_isOrderIsomorphic _ rfl fun i j ↦ ?_).symm⟩
  let q : Equiv.Perm (Fin 4) := (Fin.castOrderIso hp).toEquiv.permCongr p.perm
  have hget : ∀ (r : Fin 4) (v : ℕ), l[r.val]? = some v → (q r).val = v - 1 := fun r v hrv ↦ by
    have hr_lt : r.val < l.length := by have := r.isLt; omega
    have heq : l[r.val] = v := Option.some.inj ((List.getElem?_eq_getElem hr_lt).symm.trans hrv)
    change l[r.val] - 1 = v - 1; rw [heq]
  have hs0 : q.symm 0 = a := q.symm_apply_eq.mpr (Fin.ext (hget a 1 hvals.1)).symm
  have hs1 : q.symm 1 = b := q.symm_apply_eq.mpr (Fin.ext (hget b 2 hvals.2.1)).symm
  have hs2 : q.symm 2 = c := q.symm_apply_eq.mpr (Fin.ext (hget c 3 hvals.2.2.1)).symm
  have hs3 : q.symm 3 = d := q.symm_apply_eq.mpr (Fin.ext (hget d 4 hvals.2.2.2)).symm
  have hsm : StrictMono (fun r : Fin 4 ↦ σ (quadPos x₀ x₁ x₂ x₃ (q.symm r))) := by
    rw [Fin.strictMono_iff_lt_succ]; intro r; fin_cases r
    · change σ (quadPos x₀ x₁ x₂ x₃ (q.symm 0)) < σ (quadPos x₀ x₁ x₂ x₃ (q.symm 1))
      rw [Fin.lt_def, hs0, hs1]; exact hw01
    · change σ (quadPos x₀ x₁ x₂ x₃ (q.symm 1)) < σ (quadPos x₀ x₁ x₂ x₃ (q.symm 2))
      rw [Fin.lt_def, hs1, hs2]; exact hw12
    · change σ (quadPos x₀ x₁ x₂ x₃ (q.symm 2)) < σ (quadPos x₀ x₁ x₂ x₃ (q.symm 3))
      rw [Fin.lt_def, hs2, hs3]; exact hw23
  change p.perm i < p.perm j ↔
    σ (quadPos x₀ x₁ x₂ x₃ (i.cast hp)) < σ (quadPos x₀ x₁ x₂ x₃ (j.cast hp))
  have hqi : (q (i.cast hp)).val = (p.perm i).val := rfl
  have hqj : (q (j.cast hp)).val = (p.perm j).val := rfl
  have hlt := hsm.lt_iff_lt (a := q (i.cast hp)) (b := q (j.cast hp))
  simp only [Equiv.symm_apply_apply] at hlt
  exact (Fin.lt_def.trans (by rw [← hqi, ← hqj]; exact Fin.lt_def.symm)).trans hlt.symm

private lemma val_succAbove {m : ℕ} (i : Fin (m + 1)) (j : Fin m) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt i j (Fin.lt_def.mpr h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc i j
      (Fin.le_iff_val_le_val.mpr (by rw [Fin.val_castSucc]; omega))]; rfl

private lemma val_subpermAt_succAbove_max {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (imax : Fin (m + 1)) (himax : σ imax = Fin.last m) (j : Fin m) :
    (((ofPerm σ).subpermAt (Fin.succAboveOrderEmb imax)).perm j).val =
      (σ (imax.succAbove j)).val := by
  have hj_lt : ∀ r : Fin m, (σ (imax.succAbove r)).val < m := fun r ↦
    Fin.val_lt_last fun h ↦ imax.succAbove_ne r (σ.injective (h.trans himax.symm))
  let f : Fin m → Fin m := fun r ↦ ⟨(σ (imax.succAbove r)).val, hj_lt r⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    (Fin.succAboveOrderEmb imax).injective (σ.injective (Fin.ext (Fin.mk.inj h)))
  let τ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hiso : IsOrderIsomorphic τ (fun r : Fin m ↦ σ (imax.succAbove r)) := fun _ _ ↦ Iff.rfl
  have hEq : subpermPerm σ (Fin.succAboveOrderEmb imax) = τ :=
    IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm
      ((isOrderIsomorphic_subpermAt (ofPerm σ) (Fin.succAboveOrderEmb imax)).trans hiso.symm)
  exact congrArg Fin.val (congrFun (congrArg DFunLike.coe hEq) j)

private lemma isDihedral_of_avoids_of_rot_subperm {m : ℕ} (hm : 4 ≤ m)
    (σ : Equiv.Perm (Fin (m + 1)))
    (hav : ∀ p ∈ dihedralForbidden16, AvoidsClassical (ofPerm σ) p)
    (imax : Fin (m + 1)) (himax : σ imax = Fin.last m) (r : Fin m)
    (hrot : ∀ j : Fin m, (σ (imax.succAbove j)).val = ((j + r : Fin m)).val) :
    σ ∈ dihedralPermSubgroup (m + 1) := by
  have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨hm_pos.ne'⟩
  have himax_val : (σ imax).val = m := by rw [himax]; rfl
  have himax_lt : imax.val < m + 1 := imax.isLt
  by_cases hr0 : r = 0
  · subst hr0
    have hval : ∀ j : Fin m, (σ (imax.succAbove j)).val = j.val := fun j ↦ by simpa using hrot j
    by_cases hi0 : imax.val = 0
    · have himax0 : imax = 0 := Fin.ext hi0; subst himax0
      have hEq : σ = finCycle (Fin.last m) := Equiv.ext fun x ↦ by
        rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩
        · apply Fin.ext; simp [himax_val]
        · have hv := hval j; rw [Fin.succAbove_zero] at hv; apply Fin.ext
          rw [hv, finCycle_apply, Fin.val_add, Fin.val_succ, Fin.val_last]
          have hj : j.val < m := j.isLt
          rw [show j.val + 1 + m = m + 1 + j.val by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
      exact hEq ▸ finCycle_mem_dihedralPermSubgroup (Fin.last m)
    · by_cases him : imax.val = m
      · have himaxL : imax = Fin.last m := Fin.ext him; subst himaxL
        have hEq : σ = 1 := Equiv.ext fun x ↦ by
          rcases eq_or_ne x (Fin.last m) with rfl | hne
          · exact himax
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            have hv := hval j; rw [Fin.succAbove_last] at hv ⊢; exact Fin.ext hv
        exact hEq ▸ Subgroup.one_mem _
      · let j0 : Fin m := ⟨0, by omega⟩
        let j1 : Fin m := ⟨1, by omega⟩
        have hj0 : j0.val = 0 := rfl; have hj1 : j1.val = 1 := rfl
        have hs0 := val_succAbove imax j0; have hs1 := val_succAbove imax j1
        have hv0 := hval j0; have hv1 := hval j1
        by_cases hi1 : imax.val = 1
        · exfalso
          let j2 : Fin m := ⟨2, by omega⟩; have hj2 : j2.val = 2 := rfl
          have hs2 := val_succAbove imax j2; have hv2 := hval j2
          refine hav (ofOneLine [1, 4, 2, 3] (by decide) (by decide)) (by decide) ?_
          exact containsClassical_of_quad σ (l := [1, 4, 2, 3]) rfl (by decide) (by decide)
            (x₀ := imax.succAbove j0) (x₁ := imax)
            (x₂ := imax.succAbove j1) (x₃ := imax.succAbove j2)
            (by split_ifs at hs0 <;> omega) (by split_ifs at hs1 <;> omega)
            (by split_ifs at hs1 hs2 <;> omega) 0 2 3 1 (by decide)
            (by dsimp only [quadPos_0, quadPos_2]; omega)
            (by dsimp only [quadPos_2, quadPos_3]; omega)
            (by dsimp only [quadPos_3, quadPos_1]; omega)
        · exfalso
          let jm : Fin m := ⟨m - 1, by omega⟩; have hjm : jm.val = m - 1 := rfl
          have hsm := val_succAbove imax jm; have hvm := hval jm
          refine hav perm1243 (by decide) ?_
          exact containsClassical_of_quad σ (l := [1, 2, 4, 3]) rfl (by decide) (by decide)
            (x₀ := imax.succAbove j0) (x₁ := imax.succAbove j1)
            (x₂ := imax) (x₃ := imax.succAbove jm)
            (by split_ifs at hs0 hs1 <;> omega) (by split_ifs at hs1 <;> omega)
            (by split_ifs at hsm <;> omega) 0 1 3 2 (by decide)
            (by dsimp only [quadPos_0, quadPos_1]; omega)
            (by dsimp only [quadPos_1, quadPos_3]; omega)
            (by dsimp only [quadPos_3, quadPos_2]; omega)
  · have hr_pos : 1 ≤ r.val := Nat.pos_of_ne_zero fun h ↦ hr0 (Fin.ext h)
    have hr_lt : r.val < m := r.isLt
    let a : ℕ := m - 1 - r.val
    have ha_def : a = m - 1 - r.val := rfl
    have ha_lt : a + 1 < m := by omega
    by_cases himax_eq : imax.val = a + 1
    · have hEq : σ = finCycle ⟨r.val, by omega⟩ := Equiv.ext fun x ↦ by
        by_cases hx_eq : x = imax
        · subst hx_eq; apply Fin.ext
          rw [himax_val, finCycle_apply, Fin.val_add, himax_eq]
          change m = (a + 1 + r.val) % (m + 1)
          rw [show a + 1 + r.val = m by omega, Nat.mod_eq_of_lt (by omega)]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx_eq
          have hj_lt : j.val < m := j.isLt
          have hsa := val_succAbove imax j
          apply Fin.ext; rw [hrot j, Fin.val_add, finCycle_apply, Fin.val_add]
          change (j.val + r.val) % m = ((imax.succAbove j).val + r.val) % (m + 1)
          by_cases hj_le : j.val < a + 1
          · have hsa' : (imax.succAbove j).val = j.val := by simpa [himax_eq, hj_le] using hsa
            rw [hsa', Nat.mod_eq_of_lt (by omega : j.val + r.val < m),
              Nat.mod_eq_of_lt (by omega : j.val + r.val < m + 1)]
          · have hsa' : (imax.succAbove j).val = j.val + 1 := by simpa [himax_eq, hj_le] using hsa
            rw [hsa',
              show j.val + r.val = m + (j.val + r.val - m) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega : j.val + r.val - m < m),
              show j.val + 1 + r.val = (m + 1) + (j.val + r.val - m) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega : j.val + r.val - m < m + 1)]
      exact hEq ▸ finCycle_mem_dihedralPermSubgroup ⟨r.val, by omega⟩
    · exfalso
      let ja : Fin m := ⟨a, by omega⟩; have hja : ja.val = a := rfl
      let jb : Fin m := ⟨a + 1, by omega⟩; have hjb : jb.val = a + 1 := rfl
      have hva : (σ (imax.succAbove ja)).val = m - 1 := by
        rw [hrot ja, Fin.val_add, hja, show a + r.val = m - 1 by omega,
          Nat.mod_eq_of_lt (by omega)]
      have hvb : (σ (imax.succAbove jb)).val = 0 := by
        rw [hrot jb, Fin.val_add, hjb, show a + 1 + r.val = m by omega, Nat.mod_self]
      have hsa := val_succAbove imax ja; have hsb := val_succAbove imax jb
      by_cases ha0 : 0 < a
      · let j0 : Fin m := ⟨0, hm_pos⟩; have hj0 : j0.val = 0 := rfl
        have hv0 : (σ (imax.succAbove j0)).val = r.val := by
          rw [hrot j0, Fin.val_add, hj0, Nat.zero_add, Nat.mod_eq_of_lt hr_lt]
        have hs0 := val_succAbove imax j0
        by_cases hi0 : imax.val = 0
        · refine hav (ofOneLine [4, 2, 3, 1] (by decide) (by decide)) (by decide) ?_
          exact containsClassical_of_quad σ (l := [4, 2, 3, 1]) rfl (by decide) (by decide)
            (x₀ := imax) (x₁ := imax.succAbove j0) (x₂ := imax.succAbove ja)
            (x₃ := imax.succAbove jb)
            (by split_ifs at hs0 <;> omega) (by split_ifs at hs0 hsa <;> omega)
            (by split_ifs at hsa hsb <;> omega) 3 1 2 0 (by decide)
            (by dsimp only [quadPos_3, quadPos_1]; omega)
            (by dsimp only [quadPos_1, quadPos_2]; omega)
            (by dsimp only [quadPos_2, quadPos_0]; omega)
        · by_cases hia : imax.val ≤ a
          · refine hav (ofOneLine [2, 4, 3, 1] (by decide) (by decide)) (by decide) ?_
            exact containsClassical_of_quad σ (l := [2, 4, 3, 1]) rfl (by decide) (by decide)
              (x₀ := imax.succAbove j0) (x₁ := imax) (x₂ := imax.succAbove ja)
              (x₃ := imax.succAbove jb)
              (by split_ifs at hs0 <;> omega) (by split_ifs at hsa <;> omega)
              (by split_ifs at hsa hsb <;> omega) 3 0 2 1 (by decide)
              (by dsimp only [quadPos_3, quadPos_0]; omega)
              (by dsimp only [quadPos_0, quadPos_2]; omega)
              (by dsimp only [quadPos_2, quadPos_1]; omega)
          · refine hav (ofOneLine [2, 3, 1, 4] (by decide) (by decide)) (by decide) ?_
            exact containsClassical_of_quad σ (l := [2, 3, 1, 4]) rfl (by decide) (by decide)
              (x₀ := imax.succAbove j0) (x₁ := imax.succAbove ja)
              (x₂ := imax.succAbove jb) (x₃ := imax)
              (by split_ifs at hs0 hsa <;> omega) (by split_ifs at hsa hsb <;> omega)
              (by split_ifs at hsb <;> omega) 2 0 1 3 (by decide)
              (by dsimp only [quadPos_2, quadPos_0]; omega)
              (by dsimp only [quadPos_0, quadPos_1]; omega)
              (by dsimp only [quadPos_1, quadPos_3]; omega)
      · let j2 : Fin m := ⟨2, by omega⟩; have hj2 : j2.val = 2 := rfl
        have hv2 : (σ (imax.succAbove j2)).val = 1 := by
          rw [hrot j2, Fin.val_add, hj2, show 2 + r.val = m + 1 by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        have hs2 := val_succAbove imax j2
        by_cases hi0 : imax.val = 0
        · refine hav (ofOneLine [4, 3, 1, 2] (by decide) (by decide)) (by decide) ?_
          exact containsClassical_of_quad σ (l := [4, 3, 1, 2]) rfl (by decide) (by decide)
            (x₀ := imax) (x₁ := imax.succAbove ja) (x₂ := imax.succAbove jb)
            (x₃ := imax.succAbove j2)
            (by split_ifs at hsa <;> omega) (by split_ifs at hsa hsb <;> omega)
            (by split_ifs at hsb hs2 <;> omega) 2 3 1 0 (by decide)
            (by dsimp only [quadPos_2, quadPos_3]; omega)
            (by dsimp only [quadPos_3, quadPos_1]; omega)
            (by dsimp only [quadPos_1, quadPos_0]; omega)
        · by_cases hi2 : imax.val = 2
          · refine hav (ofOneLine [3, 1, 4, 2] (by decide) (by decide)) (by decide) ?_
            exact containsClassical_of_quad σ (l := [3, 1, 4, 2]) rfl (by decide) (by decide)
              (x₀ := imax.succAbove ja) (x₁ := imax.succAbove jb) (x₂ := imax)
              (x₃ := imax.succAbove j2)
              (by split_ifs at hsa hsb <;> omega) (by split_ifs at hsb <;> omega)
              (by split_ifs at hs2 <;> omega) 1 3 0 2 (by decide)
              (by dsimp only [quadPos_1, quadPos_3]; omega)
              (by dsimp only [quadPos_3, quadPos_0]; omega)
              (by dsimp only [quadPos_0, quadPos_2]; omega)
          · refine hav (ofOneLine [3, 1, 2, 4] (by decide) (by decide)) (by decide) ?_
            exact containsClassical_of_quad σ (l := [3, 1, 2, 4]) rfl (by decide) (by decide)
              (x₀ := imax.succAbove ja) (x₁ := imax.succAbove jb)
              (x₂ := imax.succAbove j2) (x₃ := imax)
              (by split_ifs at hsa hsb <;> omega) (by split_ifs at hsb hs2 <;> omega)
              (by split_ifs at hs2 <;> omega) 1 2 0 3 (by decide)
              (by dsimp only [quadPos_1, quadPos_2]; omega)
              (by dsimp only [quadPos_2, quadPos_0]; omega)
              (by dsimp only [quadPos_0, quadPos_3]; omega)

private lemma isDihedralFinPerm_of_avoids_aux :
    ∀ (n : ℕ) (π : FinPerm), π.len = n →
      (∀ p ∈ dihedralForbidden16, AvoidsClassical π p) → IsDihedralFinPerm π
  | 0, _, hlen, _ => isDihedralFinPerm_of_len_le_three (by omega)
  | 1, _, hlen, _ => isDihedralFinPerm_of_len_le_three (by omega)
  | 2, _, hlen, _ => isDihedralFinPerm_of_len_le_three (by omega)
  | 3, _, hlen, _ => isDihedralFinPerm_of_len_le_three (by omega)
  | 4, π, hlen, hav => by
      by_contra hnot
      have hmem : π ∈ dihedralForbidden16 := by
        rw [dihedralForbidden16_eq_filter, Finset.mem_filter, mem_permsOfLen]
        exact ⟨hlen, hnot⟩
      exact hav π hmem (ContainsClassical.refl π)
  | m + 5, ⟨_, σ⟩, rfl, hav => by
      let n' := m + 4
      have hm4 : 4 ≤ n' := by omega
      have : NeZero n' := ⟨by omega⟩
      let imax : Fin (n' + 1) := σ.symm (Fin.last n')
      have himax : σ imax = Fin.last n' := σ.apply_symm_apply (Fin.last n')
      let π' := (ofPerm σ).subpermAt (Fin.succAboveOrderEmb imax)
      have hav' : ∀ p ∈ dihedralForbidden16, AvoidsClassical π' p := fun p hp hc ↦
        hav p hp (ContainsClassical.trans ⟨Fin.succAboveOrderEmb imax, rfl⟩ hc)
      have hd' : IsDihedralFinPerm π' := isDihedralFinPerm_of_avoids_aux n' π' rfl hav'
      have hd'_mem : subpermPerm σ (Fin.succAboveOrderEmb imax) ∈ dihedralPermSubgroup n' := hd'
      rcases mem_dihedralPermSubgroup_iff.mp hd'_mem with ⟨r, hr⟩ | ⟨k, hk⟩
      · refine isDihedral_of_avoids_of_rot_subperm hm4 σ hav imax himax r fun j ↦ ?_
        rw [← val_subpermAt_succAbove_max σ imax himax j]
        exact congrArg Fin.val (hr j)
      · let τ : Equiv.Perm (Fin (n' + 1)) := σ * Fin.revPerm
        have hav_rev : ∀ p ∈ dihedralForbidden16, AvoidsClassical (ofPerm τ) p := by
          intro p hp hc
          have hc' : ContainsClassical (revFinPerm (revFinPerm (ofPerm σ))) (revFinPerm p) :=
            containsClassical_revFinPerm_iff.mpr hc
          rw [revFinPerm_involutive] at hc'
          exact hav (revFinPerm p) (revFinPerm_mem_dihedralForbidden16 hp) hc'
        let jmax : Fin (n' + 1) := imax.rev
        have hjmax : τ jmax = Fin.last n' := by
          change σ imax.rev.rev = Fin.last n'
          rw [Fin.rev_rev, himax]
        have hsucc_rev : ∀ j : Fin n', jmax.succAbove j = (imax.succAbove j.rev).rev := fun j ↦ by
          apply Fin.ext
          have h1 := val_succAbove jmax j
          have h2 := val_succAbove imax j.rev
          have hjmax_v : jmax.val = m + 5 - (imax.val + 1) := Fin.val_rev imax
          have hjrev_v : j.rev.val = m + 4 - (j.val + 1) := Fin.val_rev j
          rw [Fin.val_rev]
          have hj_lt : j.val < m + 4 := j.isLt
          have hi_lt : imax.val < m + 5 := imax.isLt
          split_ifs at h1 h2 <;> omega
        have hrot_rev : ∀ j : Fin n',
            (τ (jmax.succAbove j)).val = ((j + (k + 1) : Fin n')).val := by
          intro j
          change (σ ((jmax.succAbove j).rev)).val = ((j + (k + 1) : Fin n')).val
          rw [hsucc_rev j, Fin.rev_rev, ← val_subpermAt_succAbove_max σ imax himax j.rev]
          have hkj : subpermPerm σ (Fin.succAboveOrderEmb imax) j.rev = k - j.rev := hk j.rev
          change (subpermPerm σ (Fin.succAboveOrderEmb imax) j.rev).val =
            ((j + (k + 1) : Fin n')).val
          rw [hkj]; congr 1
          have hrev_eq : j.rev = Fin.last (m + 3) - j := revPerm_eq_last_sub j
          have hlast_z : (Fin.last (m + 3) : Fin n') + 1 = 0 := by
            apply Fin.ext; simp [Fin.add_def, n']
          rw [hrev_eq]
          calc
            k - (Fin.last (m + 3) - j)
              = k - (Fin.last (m + 3) - j) + (Fin.last (m + 3) + 1) := by rw [hlast_z, add_zero]
            _ = j + (k + 1) + (-(Fin.last (m + 3) : Fin n') + Fin.last (m + 3)) := by
                simp only [sub_eq_add_neg, neg_add_rev, neg_neg]; ac_rfl
            _ = j + (k + 1) := by rw [neg_add_cancel, add_zero]
        have hτ_mem : τ ∈ dihedralPermSubgroup (n' + 1) :=
          isDihedral_of_avoids_of_rot_subperm hm4 τ hav_rev jmax hjmax (k + 1) hrot_rev
        exact ((dihedralPermSubgroup (n' + 1)).mul_mem_cancel_right
          (revPerm_mem_dihedralPermSubgroup (n' + 1))).mp hτ_mem

/-- Pointwise characterization of dihedral permutations: a finite permutation `π` belongs to the
dihedral subgroup of its length if and only if `π` avoids the `16` classical patterns in
`dihedralForbidden16`. -/
theorem isDihedralFinPerm_iff_avoids_dihedralForbidden16 {π : FinPerm} :
    IsDihedralFinPerm π ↔ ∀ p ∈ dihedralForbidden16, AvoidsClassical π p :=
  ⟨fun hπ _ hp hc ↦
    not_isDihedralFinPerm_of_mem_dihedralForbidden16 hp (hπ.of_containsClassical hc),
   isDihedralFinPerm_of_avoids_aux π.len π rfl⟩

/-- Set-level resolution of the dihedral subgroup avoidance conjecture: the union
`dihedralFinPerms` across all `n : ℕ` equals the avoidance set of the `16` classical patterns in
`dihedralForbidden16`. -/
theorem dihedralFinPerms_eq_avoidsSet :
    dihedralFinPerms = avoidsSet (classicalMesh '' (↑dihedralForbidden16 : Set FinPerm)) := by
  ext π
  simp only [mem_dihedralFinPerms, isDihedralFinPerm_iff_avoids_dihedralForbidden16, mem_avoidsSet,
    Set.mem_image, Finset.mem_coe, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    avoidsMesh_iff, containsMesh_classicalMesh_iff, avoidsClassical_iff]

/-- The `16` classical mesh patterns of `dihedralForbidden16` form a minimal mesh-pattern basis
(`IsMeshBasis`) for `dihedralFinPerms`. -/
theorem isMeshBasis_dihedralForbidden16 :
    IsMeshBasis (classicalMesh '' (↑dihedralForbidden16 : Set FinPerm)) dihedralFinPerms := by
  refine ⟨dihedralFinPerms_eq_avoidsSet, fun P' hss hEq ↦ ?_⟩
  rcases hss with ⟨hsub, hnot⟩
  obtain ⟨mp, hmpP, hmpNot⟩ := Set.not_subset.mp hnot
  rcases hmpP with ⟨p, hp, rfl⟩
  have hp_av : p ∈ avoidsSet P' := by
    intro mq hmq hc
    rcases hsub hmq with ⟨q, hq, rfl⟩
    rw [containsMesh_classicalMesh_iff] at hc
    rcases hc with ⟨e, he⟩
    have hlen_p := len_eq_four_of_mem_dihedralForbidden16 hp
    have hlen_q := len_eq_four_of_mem_dihedralForbidden16 hq
    have hqp : p = q := by
      cases p with | mk np σp => cases q with | mk nq σq =>
      dsimp at hlen_p hlen_q e he
      subst hlen_p; subst hlen_q
      have hid : e = FinPerm.reflEmb 4 := DFunLike.ext _ _ (congrFun e.strictMono.eq_id)
      rwa [hid, subpermAt_refl] at he
    exact hmpNot (hqp ▸ hmq)
  have hp_mem : p ∈ dihedralFinPerms := hEq ▸ hp_av
  exact not_isDihedralFinPerm_of_mem_dihedralForbidden16 hp hp_mem

/-! ### 3. Alternating Subgroups and Parity-Controlled Box Insertion (`insertAtBox`) -/

/-- Predicate identifying finite permutations belonging to the alternating subgroup of their
length (even permutations, including `epsilon` of length `0` and `perm1` of length `1`). -/
def IsAlternatingFinPerm (π : FinPerm) : Prop :=
  π.perm ∈ alternatingGroup (Fin π.len)

theorem isAlternatingFinPerm_def (π : FinPerm) :
    IsAlternatingFinPerm π ↔ π.perm ∈ alternatingGroup (Fin π.len) := Iff.rfl

@[simp, grind =] theorem isAlternatingFinPerm_iff_sign {π : FinPerm} :
    IsAlternatingFinPerm π ↔ Equiv.Perm.sign π.perm = 1 :=
  Equiv.Perm.mem_alternatingGroup

instance instDecidablePredIsAlternatingFinPerm : DecidablePred IsAlternatingFinPerm := fun π ↦
  decidable_of_iff (Equiv.Perm.sign π.perm = 1) isAlternatingFinPerm_iff_sign.symm

/-- The union `A = ⋃ n, A_n` of all alternating subgroups across all lengths `n : ℕ`. -/
def alternatingFinPerms : Set FinPerm :=
  {π | IsAlternatingFinPerm π}

@[simp, grind =] theorem mem_alternatingFinPerms {π : FinPerm} :
    π ∈ alternatingFinPerms ↔ IsAlternatingFinPerm π := Iff.rfl

theorem isAlternatingFinPerm_epsilon : IsAlternatingFinPerm epsilon :=
  Subgroup.one_mem _

/-- The set of all fully shaded mesh patterns `(p, {0, ..., n} × {0, ..., n})` whose underlying
classical pattern `p` is an odd permutation (`¬ IsAlternatingFinPerm p`). -/
def alternatingFullMeshBasis : Set MeshPattern :=
  {mp | ∃ p : FinPerm, ¬ IsAlternatingFinPerm p ∧ mp = fullMesh p}

@[simp, grind =] theorem mem_alternatingFullMeshBasis {mp : MeshPattern} :
    mp ∈ alternatingFullMeshBasis ↔ ¬ IsAlternatingFinPerm mp.patt ∧ mp = fullMesh mp.patt := by
  constructor
  · rintro ⟨_, hp, rfl⟩
    exact ⟨hp, rfl⟩
  · rintro ⟨hp, hEq⟩
    exact ⟨mp.patt, hp, hEq⟩

theorem fullMesh_mem_alternatingFullMeshBasis_iff {p : FinPerm} :
    fullMesh p ∈ alternatingFullMeshBasis ↔ ¬ IsAlternatingFinPerm p := by
  simp

/-- Underlying permutation on `Fin (p.len + 1)` inserting a point at `(a, b)`. -/
def insertAtBoxPerm (p : FinPerm) (a b : Fin (p.len + 1)) : Equiv.Perm (Fin (p.len + 1)) :=
  b.cycleRange.symm * Equiv.Perm.decomposeFin.symm (0, p.perm) * a.cycleRange

/-- Insert a new element into `p : FinPerm` at horizontal position `a : Fin (p.len + 1)` and
vertical value `b : Fin (p.len + 1)`, yielding a permutation of length `p.len + 1` whose
subpermutation on `Fin.succAboveOrderEmb a` is `p` and whose extra element occupies grid box
`(a, b)`. -/
def insertAtBox (p : FinPerm) (a b : Fin (p.len + 1)) : FinPerm :=
  ofPerm (insertAtBoxPerm p a b)

@[simp, grind =] theorem len_insertAtBox (p : FinPerm) (a b : Fin (p.len + 1)) :
    (insertAtBox p a b).len = p.len + 1 := rfl

@[simp, grind =] theorem insertAtBoxPerm_self (p : FinPerm) (a b : Fin (p.len + 1)) :
    insertAtBoxPerm p a b a = b := by
  change b.cycleRange.symm (Equiv.Perm.decomposeFin.symm (0, p.perm) (a.cycleRange a)) = b
  rw [Fin.cycleRange_self, Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cycleRange_symm_zero]

@[grind =] theorem perm_insertAtBox_self (p : FinPerm) (a b : Fin (p.len + 1)) :
    (insertAtBox p a b).perm a = b :=
  insertAtBoxPerm_self p a b

@[simp, grind =] theorem insertAtBoxPerm_succAbove (p : FinPerm) (a b : Fin (p.len + 1))
    (r : Fin p.len) :
    insertAtBoxPerm p a b (a.succAbove r) = b.succAbove (p.perm r) := by
  change b.cycleRange.symm
      (Equiv.Perm.decomposeFin.symm (0, p.perm) (a.cycleRange (a.succAbove r))) =
    b.succAbove (p.perm r)
  rw [Fin.cycleRange_succAbove, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
     Equiv.refl_apply, Fin.cycleRange_symm_succ]

@[grind =] theorem perm_insertAtBox_succAbove (p : FinPerm) (a b : Fin (p.len + 1))
    (r : Fin p.len) :
    (insertAtBox p a b).perm (a.succAbove r) = b.succAbove (p.perm r) :=
  insertAtBoxPerm_succAbove p a b r

@[simp] theorem sign_insertAtBoxPerm (p : FinPerm) (a b : Fin (p.len + 1)) :
    Equiv.Perm.sign (insertAtBoxPerm p a b) =
      (-1 : ℤˣ) ^ (a.val + b.val) * Equiv.Perm.sign p.perm := by
  change Equiv.Perm.sign ((b.cycleRange)⁻¹ *
    Equiv.Perm.decomposeFin.symm (0, p.perm) * a.cycleRange) = _
  rw [map_mul, map_mul, map_inv, Fin.sign_cycleRange, Fin.sign_cycleRange,
    Equiv.Perm.decomposeFin.symm_sign, ite_eq_left rfl, one_mul, ← inv_pow,
    show (-1 : ℤˣ)⁻¹ = -1 by decide, mul_right_comm, ← pow_add, Nat.add_comm b.val a.val]

/-- Exact sign formula for single-box insertion:
`sign (insertAtBox p a b) = (-1) ^ (a + b) * sign p`. -/
theorem sign_insertAtBox (p : FinPerm) (a b : Fin (p.len + 1)) :
    Equiv.Perm.sign (insertAtBox p a b).perm =
      (-1 : ℤˣ) ^ (a.val + b.val) * Equiv.Perm.sign p.perm :=
  sign_insertAtBoxPerm p a b

/-- Deleting index `a` from `insertAtBox p a b` recovers `p`. -/
@[simp] theorem subpermAt_insertAtBox (p : FinPerm) (a b : Fin (p.len + 1)) :
    (insertAtBox p a b).subpermAt (Fin.succAboveOrderEmb a) = p := by
  symm
  refine flattenTuple_eq_of_isOrderIsomorphic _ rfl fun r₁ r₂ ↦ ?_
  change p.perm r₁ < p.perm r₂ ↔
    insertAtBoxPerm p a b (a.succAbove r₁) < insertAtBoxPerm p a b (a.succAbove r₂)
  rw [insertAtBoxPerm_succAbove, insertAtBoxPerm_succAbove]
  exact (Fin.succAboveOrderEmb b).lt_iff_lt.symm

/-- The inserted point at index `a` in `insertAtBox p a b` lands in grid box `(a, b)`. -/
@[simp] theorem gridBox_insertAtBox_self (p : FinPerm) (a b : Fin (p.len + 1)) :
    gridBox (insertAtBox p a b) (Fin.succAboveOrderEmb a) a = (a, b) := by
  have ha_ne : ∀ r : Fin p.len, Fin.succAboveOrderEmb a r ≠ a := fun r ↦ a.succAbove_ne r
  refine Prod.ext ((gridBox_fst_eq_iff ha_ne a).mpr ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩)
    ((gridBox_snd_eq_iff (subpermAt_insertAtBox p a b) ha_ne b).mpr ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩)
  · change a.succAbove r < a
    rw [Fin.succAbove_of_castSucc_lt a r (Fin.lt_def.mpr hr)]; exact Fin.lt_def.mpr hr
  · change a < a.succAbove r
    rw [Fin.succAbove_of_le_castSucc a r (Fin.le_iff_val_le_val.mpr hr)]
    exact Fin.lt_def.mpr (Nat.lt_succ_of_le hr)
  · change insertAtBoxPerm p a b (a.succAbove (p.perm.symm r)) < insertAtBoxPerm p a b a
    rw [insertAtBoxPerm_succAbove, Equiv.apply_symm_apply, insertAtBoxPerm_self,
      Fin.succAbove_of_castSucc_lt b r (Fin.lt_def.mpr hr)]
    exact Fin.lt_def.mpr hr
  · change insertAtBoxPerm p a b a < insertAtBoxPerm p a b (a.succAbove (p.perm.symm r))
    rw [insertAtBoxPerm_self, insertAtBoxPerm_succAbove, Equiv.apply_symm_apply,
      Fin.succAbove_of_le_castSucc b r (Fin.le_iff_val_le_val.mpr hr)]
    exact Fin.lt_def.mpr (Nat.lt_succ_of_le hr)

@[simp] theorem occupiedBoxes_insertAtBox (p : FinPerm) (a b : Fin (p.len + 1)) :
    occupiedBoxes (insertAtBox p a b) (Fin.succAboveOrderEmb a) = {(a, b)} := by
  ext box
  rw [mem_occupiedBoxes (π := insertAtBox p a b) (e := Fin.succAboveOrderEmb a),
    Finset.mem_singleton]
  refine ⟨fun ⟨i, hi, hEq⟩ ↦ ?_, fun hEq ↦ hEq ▸
    ⟨a, fun r ↦ a.succAbove_ne r, gridBox_insertAtBox_self p a b⟩⟩
  have hia : i = a := by
    by_contra hne; obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne; exact hi r rfl
  rw [← hEq, hia, gridBox_insertAtBox_self]

@[simp] theorem maxShading_insertAtBox (p : FinPerm) (a b : Fin (p.len + 1)) :
    maxShading (insertAtBox p a b) (Fin.succAboveOrderEmb a) = Finset.univ \ {(a, b)} := by
  change Finset.univ \ occupiedBoxes (insertAtBox p a b) (Fin.succAboveOrderEmb a) = _
  rw [occupiedBoxes_insertAtBox]

/-- `insertAtBox p a b` contains the almost-fully-shaded mesh pattern
`(p, Finset.univ \ {(a, b)})`. -/
theorem containsMesh_insertAtBox (p : FinPerm) (a b : Fin (p.len + 1)) :
    ContainsMesh (insertAtBox p a b) ⟨p, Finset.univ \ {(a, b)}⟩ :=
  ⟨Fin.succAboveOrderEmb a, isMeshOccurrence_iff_subset_maxShading.mpr
    ⟨subpermAt_insertAtBox p a b, by rw [maxShading_insertAtBox]⟩⟩

private lemma sign_eq_neg_one_of_not_alternating {p : FinPerm} (hp : ¬ IsAlternatingFinPerm p) :
    Equiv.Perm.sign p.perm = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign p.perm) with h | h
  · exact absurd (isAlternatingFinPerm_iff_sign.mpr h) hp
  · exact h

private lemma card_filter_val_lt {n c : ℕ} (hc : c ≤ n) :
    (Finset.univ.filter (fun r : Fin n ↦ r.val < c)).card = c := by
  have heq : Finset.univ.filter (fun r : Fin n ↦ r.val < c) =
      (Finset.univ : Finset (Fin c)).map
        ⟨fun j ↦ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hc⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hr ↦ ⟨⟨r.val, hr⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Odd-parity box witness: if `p` is an odd permutation and `(a + b) % 2 = 1`, then the length
`p.len + 1` permutation `insertAtBox p a b` is even and contains `(p, Finset.univ \ {(a, b)})`. -/
theorem exists_alternating_containsMesh_compl_singleton_odd {p : FinPerm}
    (hp : ¬ IsAlternatingFinPerm p) {a b : Fin (p.len + 1)} (hodd : (a.val + b.val) % 2 = 1) :
    ∃ π : FinPerm, IsAlternatingFinPerm π ∧ π.len = p.len + 1 ∧
      ContainsMesh π ⟨p, Finset.univ \ {(a, b)}⟩ := by
  refine ⟨insertAtBox p a b, ?_, rfl, containsMesh_insertAtBox p a b⟩
  rw [isAlternatingFinPerm_iff_sign, sign_insertAtBox, sign_eq_neg_one_of_not_alternating hp,
    Odd.neg_one_pow (Nat.odd_iff.mpr hodd)]
  decide

/-- Even-parity box witness: if `p` is an odd permutation and `(a + b) % 2 = 0`, then inserting a
decreasing pair inside grid box `(a, b)` yields an even permutation of length `p.len + 2`
containing `(p, Finset.univ \ {(a, b)})`. -/
theorem exists_alternating_containsMesh_compl_singleton_even {p : FinPerm}
    (hp : ¬ IsAlternatingFinPerm p) {a b : Fin (p.len + 1)} (heven : (a.val + b.val) % 2 = 0) :
    ∃ π : FinPerm, IsAlternatingFinPerm π ∧ π.len = p.len + 2 ∧
      ContainsMesh π ⟨p, Finset.univ \ {(a, b)}⟩ := by
  let p₁ := insertAtBox p a b
  let a' : Fin (p₁.len + 1) := a.succ
  let b' : Fin (p₁.len + 1) := b.castSucc
  let p₂ := insertAtBox p₁ a' b'
  have hp₂_alt : IsAlternatingFinPerm p₂ := by
    change Equiv.Perm.sign (insertAtBoxPerm p₁ a' b') = 1
    rw [sign_insertAtBoxPerm p₁ a' b']
    have hs₁ : Equiv.Perm.sign p₁.perm = (-1 : ℤˣ) ^ (a.val + b.val) * Equiv.Perm.sign p.perm :=
      sign_insertAtBoxPerm p a b
    rw [hs₁, sign_eq_neg_one_of_not_alternating hp, Even.neg_one_pow (Nat.even_iff.mpr heven)]
    have hpow₂ : (-1 : ℤˣ) ^ (a'.val + b'.val) = -1 := by
      apply Odd.neg_one_pow
      have ha' : a'.val = a.val + 1 := rfl
      have hb' : b'.val = b.val := rfl
      rw [Nat.odd_iff, ha', hb']; omega
    rw [hpow₂]; decide
  let e₁ : Fin p.len ↪o Fin p₁.len := Fin.succAboveOrderEmb a
  let f : Fin p₁.len ↪o Fin p₂.len := Fin.succAboveOrderEmb a'
  have hsub₁ : p₁.subpermAt e₁ = p := subpermAt_insertAtBox p a b
  have hsub₂ : p₂.subpermAt f = p₁ := subpermAt_insertAtBox p₁ a' b'
  refine ⟨p₂, hp₂_alt, rfl, e₁.trans f, subpermAt_trans_of_eq e₁ f hsub₂ hsub₁, fun i hi hmem ↦ ?_⟩
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hmem
  apply hmem.2
  by_cases hia : i = a'
  · subst hia
    rw [gridBox_trans_eq_boxOfRefinement e₁ f hsub₂ a', gridBox_insertAtBox_self p₁ a' b']
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · change (Finset.univ.filter (fun r : Fin p.len ↦ (a.succAbove r).val < a.val + 1)).card = a.val
      have hf1 : Finset.univ.filter (fun r : Fin p.len ↦ (a.succAbove r).val < a.val + 1) =
          Finset.univ.filter (fun r : Fin p.len ↦ r.val < a.val) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, val_succAbove]
        split_ifs <;> omega
      rw [hf1, card_filter_val_lt (Nat.le_of_lt_succ a.isLt)]
    · change (Finset.univ.filter
          (fun r : Fin p.len ↦ (p₁.perm (a.succAbove r)).val < b.val)).card = b.val
      have hf2 : Finset.univ.filter (fun r : Fin p.len ↦ (p₁.perm (a.succAbove r)).val < b.val) =
          Finset.univ.filter (fun r : Fin p.len ↦ (p.perm r).val < b.val) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, p₁,
          perm_insertAtBox_succAbove, val_succAbove]
        split_ifs <;> omega
      have hbij : (Finset.univ.filter (fun r : Fin p.len ↦ (p.perm r).val < b.val)).card =
          (Finset.univ.filter (fun u : Fin p.len ↦ u.val < b.val)).card :=
        Finset.card_bij (fun r _ ↦ p.perm r) (fun _ hr ↦ by simpa using hr)
          (fun _ _ _ _ h ↦ p.perm.injective h)
          (fun u hu ↦ ⟨p.perm.symm u, by simpa using hu, p.perm.apply_symm_apply u⟩)
      rw [hf2, hbij, card_filter_val_lt (Nat.le_of_lt_succ b.isLt)]
  · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hia
    have hsa : s = a := by
      by_contra hne; obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne; exact hi r rfl
    rw [hsa]
    change gridBox p₂ (e₁.trans f) (f a) = (a, b)
    rw [gridBox_trans_apply e₁ f hsub₂ a, gridBox_insertAtBox_self p a b]

/-- Parity-extension theorem: for every odd permutation `p` and every single grid box `box`, there
exists an even permutation `π` of length at most `p.len + 2` containing
`(p, Finset.univ \ {box})`. -/
theorem exists_alternating_containsMesh_compl_singleton {p : FinPerm}
    (hp : ¬ IsAlternatingFinPerm p) (box : Fin (p.len + 1) × Fin (p.len + 1)) :
    ∃ π : FinPerm, IsAlternatingFinPerm π ∧ π.len ≤ p.len + 2 ∧
      ContainsMesh π ⟨p, Finset.univ \ {box}⟩ := by
  rcases box with ⟨a, b⟩
  rcases Nat.mod_two_eq_zero_or_one (a.val + b.val) with heven | hodd
  · obtain ⟨π, halt, hlen, hc⟩ := exists_alternating_containsMesh_compl_singleton_even hp heven
    exact ⟨π, halt, by omega, hc⟩
  · obtain ⟨π, halt, hlen, hc⟩ := exists_alternating_containsMesh_compl_singleton_odd hp hodd
    exact ⟨π, halt, by omega, hc⟩

/-- Sharpness of the `p.len + 2` bound in the even-parity case: when `p` is odd and
`(a + b) % 2 = 0`, no even permutation of length `p.len + 1` contains
`(p, Finset.univ \ {(a, b)})`. -/
theorem not_containsMesh_compl_singleton_of_alternating_len_succ {p π : FinPerm}
    (hp : ¬ IsAlternatingFinPerm p) {a b : Fin (p.len + 1)} (heven : (a.val + b.val) % 2 = 0)
    (hπ : IsAlternatingFinPerm π) (hlen : π.len = p.len + 1) :
    AvoidsMesh π ⟨p, Finset.univ \ {(a, b)}⟩ := by
  cases π with | mk n σ =>
  dsimp at hlen; subst hlen
  rintro ⟨e, hsub, hocc⟩
  have hex : ∃ i₀ : Fin (p.len + 1), ∀ r : Fin p.len, e r ≠ i₀ := by
    by_contra hall; push Not at hall
    have hbij := Fintype.card_of_bijective (f := e) ⟨e.injective, hall⟩
    simp only [Fintype.card_fin] at hbij; omega
  rcases hex with ⟨i₀, hi₀⟩
  have he_eq : e = Fin.succAboveOrderEmb i₀ := by
    have himg : Finset.univ.map e.toEmbedding =
        Finset.univ.map (Fin.succAboveOrderEmb i₀).toEmbedding := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_map.mp hx with ⟨r, _, rfl⟩
        obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq (hi₀ r)
        exact Finset.mem_map.mpr ⟨s, Finset.mem_univ _, hs⟩
      · simp
    let S := Finset.univ.map e.toEmbedding
    have hS : S.card = p.len := by simp [S]
    let g₁ : Fin p.len → Fin p.len := fun r ↦
      (S.orderIsoOfFin hS).symm ⟨e r, Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩
    let g₂ : Fin p.len → Fin p.len := fun r ↦
      (S.orderIsoOfFin hS).symm ⟨i₀.succAbove r,
        show i₀.succAbove r ∈ Finset.univ.map e.toEmbedding by
          rw [himg]; exact Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩⟩
    have hg₁ : StrictMono g₁ := fun _ _ h ↦
      (S.orderIsoOfFin hS).symm.strictMono (show (⟨e _, _⟩ : S) < ⟨e _, _⟩ from e.strictMono h)
    have hg₂ : StrictMono g₂ := fun _ _ h ↦ (S.orderIsoOfFin hS).symm.strictMono
      (show (⟨i₀.succAbove _, _⟩ : S) < ⟨i₀.succAbove _, _⟩ from
        (Fin.succAboveOrderEmb i₀).strictMono h)
    exact DFunLike.ext _ _ fun r ↦ congrArg Subtype.val ((S.orderIsoOfFin hS).symm.injective
      ((congrFun hg₁.eq_id r).trans (congrFun hg₂.eq_id r).symm))
  have hbox : gridBox (ofPerm σ) e i₀ = (a, b) := by
    by_contra hne
    exact hocc i₀ hi₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr hne⟩)
  have hi₀_eq : i₀ = a := by
    have hfst : (gridBox (ofPerm σ) (Fin.succAboveOrderEmb i₀) i₀).1 = a := by rw [← he_eq, hbox]
    have hfst' : (gridBox (ofPerm σ) (Fin.succAboveOrderEmb i₀) i₀).1 = i₀ :=
      (gridBox_fst_eq_iff (he_eq ▸ hi₀) i₀).mpr ⟨fun r hr ↦ by
        change i₀.succAbove r < i₀
        rw [Fin.succAbove_of_castSucc_lt i₀ r (Fin.lt_def.mpr hr)]
        exact Fin.lt_def.mpr hr, fun r hr ↦ by
        change i₀ < i₀.succAbove r
        rw [Fin.succAbove_of_le_castSucc i₀ r (Fin.le_iff_val_le_val.mpr hr)]
        exact Fin.lt_def.mpr (Nat.lt_succ_of_le hr)⟩
    exact hfst'.symm.trans hfst
  subst i₀
  have hσa : σ a = b := by
    have hsnd : (Finset.univ.filter (fun s : Fin p.len ↦ σ (e s) < σ a)).card = b.val :=
      congrArg (Fin.val ∘ Prod.snd) hbox
    have heq_map : (Finset.univ.filter (fun s : Fin p.len ↦ σ (e s) < σ a)).map
        ⟨fun s ↦ σ (e s), σ.injective.comp e.injective⟩ =
        Finset.univ.filter (fun y : Fin (p.len + 1) ↦ y < σ a) := by
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨s, hs, hEq⟩ ↦ hEq ▸ hs, fun hy ↦ ?_⟩
      obtain ⟨x, rfl⟩ := σ.surjective y
      have hxa : x ≠ a := fun h ↦ lt_irrefl _ (h ▸ hy)
      obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hxa
      exact ⟨s, by simpa [he_eq, hs] using hy, by rw [he_eq]; exact congrArg σ hs⟩
    have hc_val : (Finset.univ.filter (fun y : Fin (p.len + 1) ↦ y < σ a)).card = (σ a).val :=
      card_filter_val_lt (σ a).isLt.le
    rw [← heq_map, Finset.card_map, hsnd] at hc_val
    exact Fin.ext hc_val.symm
  have hσ_eq : σ = insertAtBoxPerm p a b := by
    have hiso_σ : IsOrderIsomorphic (fun r : Fin p.len ↦ σ (a.succAbove r)) p.perm := by
      simpa [he_eq] using isOrderIsomorphic_of_subpermAt_eq e hsub
    let g : Fin p.len → Fin p.len := fun r ↦
      (finSuccAboveEquiv b).symm ⟨σ (a.succAbove r), fun h ↦
        a.succAbove_ne r (σ.injective (h.trans hσa.symm))⟩
    have hg_val : ∀ r : Fin p.len, b.succAbove (g r) = σ (a.succAbove r) := fun r ↦
      congrArg Subtype.val ((finSuccAboveEquiv b).apply_symm_apply _)
    have hg_inj : Function.Injective g := fun r₁ r₂ h ↦ by
      have h' := congrArg b.succAbove h
      rw [hg_val, hg_val] at h'
      exact (Fin.succAboveOrderEmb a).injective (σ.injective h')
    let gp : Equiv.Perm (Fin p.len) :=
      Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    have hgp_iso : IsOrderIsomorphic gp p.perm := fun r₁ r₂ ↦ by
      refine (Fin.succAboveOrderEmb b).lt_iff_lt.symm.trans ?_
      change b.succAbove (g r₁) < b.succAbove (g r₂) ↔ p.perm r₁ < p.perm r₂
      rw [hg_val, hg_val]; exact hiso_σ r₁ r₂
    have hgp_eq : gp = p.perm := IsOrderIsomorphic.eq_of_isOrderIsomorphic_perm hgp_iso
    refine Equiv.ext fun x ↦ ?_
    by_cases hxa : x = a
    · subst hxa; rw [hσa, insertAtBoxPerm_self]
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hxa
      rw [insertAtBoxPerm_succAbove, ← hgp_eq]; exact (hg_val r).symm
  have hsign : Equiv.Perm.sign σ = -1 := by
    rw [hσ_eq, sign_insertAtBoxPerm, sign_eq_neg_one_of_not_alternating hp,
      Even.neg_one_pow (Nat.even_iff.mpr heven), one_mul]
  have hsign1 : Equiv.Perm.sign σ = 1 := isAlternatingFinPerm_iff_sign.mp hπ
  exact absurd (hsign.symm.trans hsign1) (by decide)

/-! ### 4. Resolution of the Alternating Basis Uniqueness Conjecture -/

/-- The union `alternatingFinPerms` equals the avoidance set of `alternatingFullMeshBasis`. -/
theorem alternatingFinPerms_eq_avoidsSet :
    alternatingFinPerms = avoidsSet alternatingFullMeshBasis := by
  ext π; simp only [mem_alternatingFinPerms, mem_avoidsSet, avoidsMesh_iff]
  refine ⟨?_, fun hav ↦ by_contra fun hnot ↦
    hav (fullMesh π) ⟨π, hnot, rfl⟩ (containsMesh_fullMesh_iff.mpr rfl)⟩
  rintro hπ _ ⟨p, hp, rfl⟩ hc
  exact hp ((containsMesh_fullMesh_iff.mp hc) ▸ hπ)

/-- Strong uniqueness of the mesh-pattern description of `alternatingFinPerms`: a set
`P : Set MeshPattern` satisfies `alternatingFinPerms = avoidsSet P` if and only if
`P = alternatingFullMeshBasis`. -/
theorem avoidsSet_eq_alternatingFinPerms_iff {P : Set MeshPattern} :
    alternatingFinPerms = avoidsSet P ↔ P = alternatingFullMeshBasis := by
  refine ⟨fun hEq ↦ ?_, fun hP ↦ hP ▸ alternatingFinPerms_eq_avoidsSet⟩
  have hsub : P ⊆ alternatingFullMeshBasis := by
    rintro ⟨p, R⟩ hmp
    have hp_odd : ¬ IsAlternatingFinPerm p := fun hp_even ↦
      (hEq ▸ hp_even : p ∈ avoidsSet P) ⟨p, R⟩ hmp (containsMesh_self ⟨p, R⟩)
    have hR_univ : R = Finset.univ := by
      by_contra hne
      obtain ⟨box, hbox_not⟩ : ∃ box, box ∉ R := by
        by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
      have hR_sub : R ⊆ Finset.univ \ {box} := fun x hx ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr fun h ↦
          hbox_not (h ▸ hx)⟩
      obtain ⟨π, hπ_alt, _, hc⟩ := exists_alternating_containsMesh_compl_singleton hp_odd box
      exact (hEq ▸ hπ_alt : π ∈ avoidsSet P) ⟨p, R⟩ hmp (ContainsMesh.mono_shading hR_sub hc)
    exact ⟨p, hp_odd, congrArg (MeshPattern.mk p) hR_univ⟩
  apply Set.Subset.antisymm hsub
  rintro _ ⟨p, hp_odd, rfl⟩
  by_contra hnot
  have hp_av : p ∈ avoidsSet P := fun mq hmq hc ↦ by
    rcases hsub hmq with ⟨q, _, rfl⟩
    exact hnot ((containsMesh_fullMesh_iff.mp hc) ▸ hmq)
  exact hp_odd (hEq ▸ hp_av : p ∈ alternatingFinPerms)

/-- `alternatingFullMeshBasis` is a mesh-pattern basis (`IsMeshBasis`) for
`alternatingFinPerms`. -/
theorem isMeshBasis_alternatingFullMeshBasis :
    IsMeshBasis alternatingFullMeshBasis alternatingFinPerms :=
  ⟨alternatingFinPerms_eq_avoidsSet,
   fun _ hss hEq ↦ hss.ne (avoidsSet_eq_alternatingFinPerms_iff.mp hEq)⟩

/-- Unconditional resolution of the alternating subgroup basis uniqueness conjecture: for every
`P : Set MeshPattern`, `P` is a mesh-pattern basis for `alternatingFinPerms` if and only if
`P = alternatingFullMeshBasis`. -/
theorem isMeshBasis_alternatingFinPerms_iff {P : Set MeshPattern} :
    IsMeshBasis P alternatingFinPerms ↔ P = alternatingFullMeshBasis :=
  ⟨fun h ↦ avoidsSet_eq_alternatingFinPerms_iff.mp h.1,
   fun h ↦ h ▸ isMeshBasis_alternatingFullMeshBasis⟩

/-- The union `alternatingFinPerms` of the alternating subgroups is not a classical permutation
class (`¬ IsPermutationClass alternatingFinPerms`). -/
theorem not_isPermutationClass_alternatingFinPerms :
    ¬ IsPermutationClass alternatingFinPerms := by
  rintro ⟨P, hcl, hEq⟩
  rw [avoidsSet_eq_alternatingFinPerms_iff] at hEq; subst hEq
  have hcl21 : IsClassicalMesh (fullMesh perm21) :=
    hcl (fullMesh perm21) (fullMesh_mem_alternatingFullMeshBasis_iff.mpr (by decide))
  have h00 : ((0, 0) : Fin (perm21.len + 1) × Fin (perm21.len + 1)) ∈ (fullMesh perm21).shading :=
    Finset.mem_univ _
  rw [hcl21] at h00
  exact Finset.notMem_empty _ h00

/-! ### 5. BiSC Verification on Dihedral and Alternating Subgroups -/

/-- Fast boolean checker for `IsDihedralFinPerm` testing rotations and reflections. -/
def isDihedralFinPermBool : FinPerm → Bool
  | ⟨0, _⟩ => true
  | ⟨n + 1, σ⟩ =>
    ((List.finRange (n + 1)).any fun k ↦ (List.finRange (n + 1)).all fun j ↦ decide (σ j = j + k))
      || ((List.finRange (n + 1)).any fun k ↦
        (List.finRange (n + 1)).all fun j ↦ decide (σ j = k - j))

/-- Equivalence of `isDihedralFinPermBool` with `IsDihedralFinPerm`. -/
theorem isDihedralFinPermBool_eq_true_iff (π : FinPerm) :
    isDihedralFinPermBool π = true ↔ IsDihedralFinPerm π := by
  rcases π with ⟨_ | n, σ⟩
  · exact ⟨fun _ ↦ isDihedralFinPerm_of_len_le_three (π := ⟨0, σ⟩) (Nat.zero_le 3), fun _ ↦ rfl⟩
  · simp [isDihedralFinPermBool, isDihedralFinPerm_def, mem_dihedralPermSubgroup_iff]

/-- `BiSC(D_{≤ 4}, 4)` outputs the exact `16` classical mesh patterns in `dihedralForbidden16`. -/
theorem biscOnSet_dihedralFinPerms_four_four :
    biscOnSet dihedralFinPerms 4 4 = dihedralForbidden16.image classicalMesh := by
  rw [biscOnSet_eq_biscPredList_toFinset isDihedralFinPermBool_eq_true_iff]; decide

/-- Global recovery of `dihedralFinPerms` from `biscOnSet dihedralFinPerms 4 4`. -/
theorem dihedralFinPerms_eq_avoidsSet_biscOnSet :
    dihedralFinPerms = avoidsSet (biscOnSet dihedralFinPerms 4 4 : Set MeshPattern) := by
  rw [biscOnSet_dihedralFinPerms_four_four, Finset.coe_image, dihedralFinPerms_eq_avoidsSet]

private lemma minForbiddenShadings_alternating_eq {n m : ℕ} (hmn : m + 2 ≤ n) {q : FinPerm}
    (hqm : q.len ≤ m) :
    minForbiddenShadings (mineShadings (setRestrictLe alternatingFinPerms n) m q) =
      if IsAlternatingFinPerm q then ∅ else {Finset.univ} := by
  set sh := mineShadings (setRestrictLe alternatingFinPerms n) m q
  split_ifs with hq
  · obtain ⟨R', hR', hsub⟩ := exists_mineShading_superset
      (A := setRestrictLe alternatingFinPerms n) (mp := ⟨q, Finset.univ⟩) hqm
      ⟨q, mem_setRestrictLe.mpr ⟨mem_alternatingFinPerms.mpr hq, by omega⟩,
        containsMesh_self ⟨q, Finset.univ⟩⟩
    have hEq : R' = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ hsub (Finset.mem_univ x)
    rw [hEq] at hR'; exact minForbiddenShadings_eq_empty_of_univ_mem hR'
  · have huniv_not : Finset.univ ∉ sh := fun hu ↦ by
      rcases containsMesh_of_mem_mineShadings hu with ⟨_, π, hπ, hc⟩
      have hfm : (⟨q, Finset.univ⟩ : MeshPattern) = fullMesh q :=
        isFullyShadedMesh_iff_eq_fullMesh.mp (shading_fullMesh q)
      rw [hfm, containsMesh_fullMesh_iff] at hc
      exact hq (hc ▸ (mem_setRestrictLe.mp hπ).1)
    have hsup : ∀ R : Finset (Fin (q.len + 1) × Fin (q.len + 1)), R ≠ Finset.univ →
        ∃ T ∈ sh, R ⊆ T := fun R hne ↦ by
      obtain ⟨box, hbox⟩ : ∃ box, box ∉ R := by
        by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨π, hπ, hπlen, hc⟩ := exists_alternating_containsMesh_compl_singleton hq box
      obtain ⟨T, hT, hTsub⟩ := exists_mineShading_superset
        (A := setRestrictLe alternatingFinPerms n) (mp := ⟨q, Finset.univ \ {box}⟩) hqm
        ⟨π, mem_setRestrictLe.mpr ⟨mem_alternatingFinPerms.mpr hπ, by omega⟩, hc⟩
      exact ⟨T, hT, fun x hx ↦ hTsub (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ x, Finset.notMem_singleton.mpr fun h ↦ hbox (h ▸ hx)⟩)⟩
    ext R; rw [mem_minForbiddenShadings, isMinForbiddenShading_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hforb, _⟩ ↦ by_contra fun hne ↦ ?_, fun hEq ↦ ?_⟩
    · obtain ⟨T, hT, hRT⟩ := hsup R hne; exact hforb T hT hRT
    · subst hEq; refine ⟨fun T hT hsub ↦ ?_, fun R' hR' ↦ hsup R' hR'.ne⟩
      have hTEq : T = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ hsub (Finset.mem_univ x)
      rw [hTEq] at hT; exact huniv_not hT

/-- For all `n, m : ℕ` with `m + 2 ≤ n`, `BiSC(A_{≤ n}, m)` on `alternatingFinPerms` equals the
finset of all fully shaded mesh patterns `(p, univ)` over odd permutations `p` of length `≤ m`. -/
theorem biscOnSet_alternatingFinPerms_eq_filter_fullMesh {n m : ℕ} (hmn : m + 2 ≤ n) :
    biscOnSet alternatingFinPerms n m =
      ((permsLe m).filter (fun p ↦ ¬ IsAlternatingFinPerm p)).image fullMesh := by
  ext mp; simp only [mem_biscOnSet, mem_genForb_iff_unpruned, Finset.mem_image, Finset.mem_filter,
    mem_permsLe]
  constructor
  · rintro ⟨hpm, hmin, _⟩; rw [minForbiddenShadings_alternating_eq hmn hpm] at hmin
    split_ifs at hmin with hp
    · exact absurd hmin (Finset.notMem_empty _)
    · exact ⟨mp.patt, ⟨hpm, hp⟩,
        (isFullyShadedMesh_iff_eq_fullMesh.mp (Finset.mem_singleton.mp hmin)).symm⟩
  · rintro ⟨q, ⟨hqm, hq⟩, rfl⟩
    change q.len ≤ m ∧ Finset.univ ∈
        minForbiddenShadings (mineShadings (setRestrictLe alternatingFinPerms n) m q) ∧
      ∀ r : FinPerm, r.len < q.len →
        ∀ Rr ∈ minForbiddenShadings (mineShadings (setRestrictLe alternatingFinPerms n) m r),
          ¬ IsMeshConsequence ⟨r, Rr⟩ (fullMesh q)
    refine ⟨hqm, ?_, fun r hrp Rr hRr hcons ↦ ?_⟩
    · rw [minForbiddenShadings_alternating_eq hmn hqm,
        ite_eq_right_iff.mpr fun h ↦ absurd h hq]
      exact Finset.mem_singleton_self _
    · rw [minForbiddenShadings_alternating_eq hmn (hrp.le.trans hqm)] at hRr
      split_ifs at hRr
      · exact Finset.notMem_empty Rr hRr
      · rw [Finset.mem_singleton.mp hRr,
          show (⟨r, Finset.univ⟩ : MeshPattern) = fullMesh r from
            isFullyShadedMesh_iff_eq_fullMesh.mp (shading_fullMesh r)] at hcons
        have hqr := containsMesh_fullMesh_iff.mp
          (ContainsMesh.of_isMeshConsequence hcons (containsMesh_self (fullMesh q)))
        exact absurd (hqr ▸ hrp) (lt_irrefl r.len)

/-- Every pattern output by `biscOnSet alternatingFinPerms n m` for `m + 2 ≤ n` is fully shaded. -/
theorem isFullyShadedMesh_of_mem_biscOnSet_alternatingFinPerms {n m : ℕ} (hmn : m + 2 ≤ n)
    {mp : MeshPattern} (hmp : mp ∈ biscOnSet alternatingFinPerms n m) : IsFullyShadedMesh mp := by
  rw [biscOnSet_alternatingFinPerms_eq_filter_fullMesh hmn, Finset.mem_image] at hmp
  rcases hmp with ⟨_, _, rfl⟩; exact isFullyShadedMesh_iff_eq_fullMesh.mpr rfl

private def isAlternatingFinPermBool (π : FinPerm) : Bool := decide (IsAlternatingFinPerm π)

private lemma isAlternatingFinPermBool_eq_true_iff (π : FinPerm) :
    isAlternatingFinPermBool π = true ↔ π ∈ alternatingFinPerms := by
  simp [isAlternatingFinPermBool]

/-- Boundary counterexample at `(n, m) = (2, 2)` (`m ≤ n < m + 2`): `BiSC(A_{≤ 2}, 2)` outputs the
unshaded classical pattern `(21, ∅)`. -/
theorem biscOnSet_alternating_two_two_counterexample :
    2 ≤ 2 ∧ biscOnSet alternatingFinPerms 2 2 = {classicalMesh perm21} ∧
      ¬ IsFullyShadedMesh (classicalMesh perm21) :=
  ⟨le_rfl, by
    rw [biscOnSet_eq_biscPredList_toFinset isAlternatingFinPermBool_eq_true_iff]
    exact toFinset_eq_singleton_of_eq (by decide), by decide⟩

/-- Boundary counterexample at `(n, m) = (3, 2)` (`m ≤ n < m + 2`): `BiSC(A_{≤ 3}, 2)` outputs
`{(21, {(0, 1), (1, 0), (1, 2), (2, 1)})}`, which is nonempty and contains no fully shaded mesh
pattern. -/
theorem biscOnSet_alternating_three_two_counterexample :
    2 ≤ 3 ∧
      biscOnSet alternatingFinPerms 3 2 = {mkMesh perm21 [(0, 1), (1, 0), (1, 2), (2, 1)]} ∧
      ∀ mp ∈ biscOnSet alternatingFinPerms 3 2, ¬ IsFullyShadedMesh mp := by
  have hb : biscOnSet alternatingFinPerms 3 2 =
      {mkMesh perm21 [(0, 1), (1, 0), (1, 2), (2, 1)]} := by
    rw [biscOnSet_eq_biscPredList_toFinset isAlternatingFinPermBool_eq_true_iff]
    exact toFinset_eq_singleton_of_eq (by decide)
  exact ⟨by decide, hb, fun mp hmp ↦ by rw [hb, Finset.mem_singleton] at hmp; subst hmp; decide⟩

end Papers.arxiv_2411_17778
