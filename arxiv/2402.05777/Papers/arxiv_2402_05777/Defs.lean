module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Fernandes, Alexei Vernitski, "Groups
   of permutations preserving orientation (parity) of subsets of a fixed size, and related
   monoids", arXiv:2402.05777v1, https://arxiv.org/abs/2402.05777v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.PFun
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.GroupTheory.Perm.Fin

/-!
# Canonical Permutations, Subgroups, and Monotone Partial Mappings on Finite Chains

This module formalizes under standard Lean axioms the canonical permutations, subgroups, and
monotone partial mappings on `[n] = Fin n` from Section 1 of Fernandes and Vernitski, *Groups of
permutations preserving orientation (parity) of subsets of a fixed size, and related monoids*
(`arXiv:2402.05777v1`).

## Main declarations

* `Papers.arxiv_2402_05777.iotaPerm`, `Papers.arxiv_2402_05777.sigmaPerm`,
  `Papers.arxiv_2402_05777.rhoPerm`, `Papers.arxiv_2402_05777.cyclicShiftGroup`,
  `Papers.arxiv_2402_05777.rhoGroup`, `Papers.arxiv_2402_05777.dihedralPermGroup`: canonical
  permutations $\iota_n, \sigma_n, \rho_n$ and subgroups $Z_n, \{\iota_n, \rho_n\}, D_n \le S_n$.
* `Papers.arxiv_2402_05777.IsOrderPreservingPartial`,
  `Papers.arxiv_2402_05777.IsOrderReversingPartial`,
  `Papers.arxiv_2402_05777.IsMonotonePartial`,
  `Papers.arxiv_2402_05777.partialDomFinset`: monotone partial mappings `Fin n →. Fin m` and
  their finite domain sets.

## Source correspondence

* Section 1 (`sec:intro`, lines 38–51): canonical permutations $\iota_n, \sigma_n, \rho_n$,
  groups $Z_n, D_n$, and order-preserving, order-reversing, and monotone partial mappings.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05777

/-! ### Section 1: Canonical permutations and subgroups on `Fin n` -/

/-- The identity permutation $\iota_n$ on `Fin n`. -/
def iotaPerm (n : ℕ) : Equiv.Perm (Fin n) := 1

/-- Unfolding lemma for `iotaPerm`. -/
theorem iotaPerm_def (n : ℕ) : iotaPerm n = 1 := by rfl

/-- The identity permutation `iotaPerm n` equals `1` in `Equiv.Perm (Fin n)`. -/
@[simp, grind =] theorem iotaPerm_eq_one (n : ℕ) : iotaPerm n = 1 := by rfl

/-- Evaluation of `iotaPerm n` at an element `a : Fin n`. -/
theorem iotaPerm_apply (n : ℕ) (a : Fin n) : iotaPerm n a = a := by rfl

/-- The cyclic shift permutation $\sigma_n : a \mapsto (a + 1) \bmod n$ on `Fin n`. -/
def sigmaPerm (n : ℕ) : Equiv.Perm (Fin n) := finRotate n

/-- Unfolding lemma for `sigmaPerm`. -/
theorem sigmaPerm_def (n : ℕ) : sigmaPerm n = finRotate n := by rfl

/-- `sigmaPerm n` coincides with `finRotate n`. -/
@[simp, grind =] theorem sigmaPerm_eq_finRotate (n : ℕ) : sigmaPerm n = finRotate n := by rfl

/-- For `0 < n`, `sigmaPerm n` shifts the underlying natural value by `1` modulo `n`. -/
theorem val_sigmaPerm {n : ℕ} (h : 0 < n) (a : Fin n) : (sigmaPerm n a : ℕ) = (a + 1) % n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [sigmaPerm_def, coe_finRotate]
  split_ifs with ha
  · subst ha; simp
  · exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last ha))).symm

/-- For `0 < n`, `sigmaPerm n ^ k` shifts the underlying natural value by `k` modulo `n`. -/
theorem val_sigmaPerm_pow {n : ℕ} (hn : 0 < n) (k : ℕ) (a : Fin n) :
    ((sigmaPerm n ^ k) a : ℕ) = (a + k) % n := by
  induction k generalizing a with
  | zero => simp [Nat.mod_eq_of_lt a.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_sigmaPerm hn, ih]
    conv_rhs => rw [← Nat.add_assoc, ← Nat.mod_add_mod]

/-- On any non-maximal index `k < n`, `sigmaPerm (n + 1)` increments the index by `1`. -/
theorem sigmaPerm_apply_of_lt {n k : ℕ} (h : k < n) :
    sigmaPerm (n + 1) ⟨k, h.trans_le n.le_succ⟩ = ⟨k + 1, Nat.succ_lt_succ h⟩ :=
  finRotate_of_lt h

/-- At the last element `Fin.last n`, `sigmaPerm (n + 1)` wraps around to `0`. -/
theorem sigmaPerm_apply_last (n : ℕ) : sigmaPerm (n + 1) (Fin.last n) = 0 := finRotate_last

/-- For `0 < n`, the cyclic shift `sigmaPerm n` has multiplicative order `n`. -/
theorem orderOf_sigmaPerm {n : ℕ} (h : 0 < n) : orderOf (sigmaPerm n) = n := by
  rw [orderOf_eq_iff h]
  refine ⟨?_, fun m hm hpos hpow => ?_⟩
  · ext a; rw [val_sigmaPerm_pow h, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]; rfl
  · have h0 := congrArg (fun σ : Equiv.Perm (Fin n) => (σ ⟨0, h⟩ : ℕ)) hpow
    rw [val_sigmaPerm_pow h, Equiv.Perm.coe_one, id_eq] at h0
    simp only [Nat.zero_add, Nat.mod_eq_of_lt hm] at h0; omega

/-- The cyclic subgroup $Z_n = \langle \sigma_n \rangle$ of `Equiv.Perm (Fin n)`. -/
def cyclicShiftGroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n)) := Subgroup.zpowers (sigmaPerm n)

/-- Unfolding lemma for `cyclicShiftGroup`. -/
theorem cyclicShiftGroup_def (n : ℕ) : cyclicShiftGroup n = Subgroup.zpowers (sigmaPerm n) := by rfl

/-- The generator `sigmaPerm n` belongs to `cyclicShiftGroup n`. -/
theorem sigmaPerm_mem_cyclicShiftGroup (n : ℕ) : sigmaPerm n ∈ cyclicShiftGroup n :=
  Subgroup.mem_zpowers (sigmaPerm n)

/-- `cyclicShiftGroup n` equals the subgroup closure of `{sigmaPerm n}`. -/
theorem cyclicShiftGroup_eq_closure (n : ℕ) :
    cyclicShiftGroup n = Subgroup.closure {sigmaPerm n} := Subgroup.zpowers_eq_closure (sigmaPerm n)

/-- Membership in `cyclicShiftGroup n` via integer powers of `sigmaPerm n`. -/
@[simp, grind =] theorem mem_cyclicShiftGroup_iff {n : ℕ} {α : Equiv.Perm (Fin n)} :
    α ∈ cyclicShiftGroup n ↔ ∃ k : ℤ, sigmaPerm n ^ k = α := Subgroup.mem_zpowers_iff

/-- Membership in `cyclicShiftGroup n` witnessed by a bounded natural exponent in `Fin (n + 1)`. -/
theorem mem_cyclicShiftGroup_iff_exists_fin {n : ℕ} {α : Equiv.Perm (Fin n)} :
    α ∈ cyclicShiftGroup n ↔ ∃ k : Fin (n + 1), sigmaPerm n ^ (k : ℕ) = α := by
  rw [mem_cyclicShiftGroup_iff]
  refine ⟨?_, fun ⟨k, hk⟩ => ⟨k, (zpow_natCast _ _).trans hk⟩⟩
  rintro ⟨k, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨⟨0, Nat.zero_lt_one⟩, Subsingleton.elim _ _⟩
  have hnn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (by omega)
  have hlt : (k % (n : ℤ)).toNat < n + 1 := by
    have := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < n); omega
  refine ⟨⟨(k % (n : ℤ)).toNat, hlt⟩, ?_⟩
  have hmod : sigmaPerm n ^ (k % (n : ℤ)) = sigmaPerm n ^ k := by
    simpa only [orderOf_sigmaPerm hn] using zpow_mod_orderOf (sigmaPerm n) k
  rw [← zpow_natCast, Int.toNat_of_nonneg hnn, hmod]

/-- Computable decidable membership in `cyclicShiftGroup n`. -/
instance instDecidablePredMemCyclicShiftGroup (n : ℕ) : DecidablePred (· ∈ cyclicShiftGroup n) :=
  fun α => decidable_of_iff (∃ k : Fin (n + 1), sigmaPerm n ^ (k : ℕ) = α)
    mem_cyclicShiftGroup_iff_exists_fin.symm

/-- `Fintype` structure on `cyclicShiftGroup n`. -/
instance instFintypeCyclicShiftGroup (n : ℕ) : Fintype (cyclicShiftGroup n) :=
  Subtype.fintype (· ∈ cyclicShiftGroup n)

/-- For `0 < n`, the cyclic shift subgroup $Z_n$ has cardinality `n`. -/
theorem card_cyclicShiftGroup {n : ℕ} (h : 0 < n) : Fintype.card (cyclicShiftGroup n) = n := by
  rw [← Nat.card_eq_fintype_card, cyclicShiftGroup_def, Nat.card_zpowers, orderOf_sigmaPerm h]

/-- The order-reversing permutation $\rho_n : a \mapsto (n - 1) - a$ on `Fin n`. -/
def rhoPerm (n : ℕ) : Equiv.Perm (Fin n) := Fin.revPerm

/-- Unfolding lemma for `rhoPerm`. -/
theorem rhoPerm_def (n : ℕ) : rhoPerm n = Fin.revPerm := by rfl

/-- Underlying natural number value of `rhoPerm n a`. -/
@[simp, grind =] theorem val_rhoPerm {n : ℕ} (a : Fin n) : (rhoPerm n a : ℕ) = n - 1 - a := by
  rw [rhoPerm_def, Fin.revPerm_apply, Fin.val_rev]; omega

/-- `rhoPerm n` is an involution under group multiplication. -/
@[simp, grind =] theorem rhoPerm_mul_self (n : ℕ) : rhoPerm n * rhoPerm n = 1 := by
  ext a; have := a.isLt
  simp only [Equiv.Perm.mul_apply, val_rhoPerm, Equiv.Perm.coe_one, id_eq]; omega

/-- The group inverse of `rhoPerm n` is `rhoPerm n` itself. -/
@[simp, grind =] theorem rhoPerm_inv (n : ℕ) : (rhoPerm n)⁻¹ = rhoPerm n :=
  inv_eq_of_mul_eq_one_right (rhoPerm_mul_self n)

/-- The equivalence inverse of `rhoPerm n` is `rhoPerm n` itself. -/
@[simp, grind =] theorem rhoPerm_symm (n : ℕ) : (rhoPerm n).symm = rhoPerm n := by
  rw [rhoPerm_def, Fin.revPerm_symm]

/-- `rhoPerm n` is strictly antitone on `Fin n`. -/
theorem rhoPerm_strictAnti (n : ℕ) : StrictAnti (rhoPerm n) := fun a b hab => by
  rw [Fin.lt_def] at hab ⊢; have := b.isLt; simp only [val_rhoPerm]; omega

/-- For `2 ≤ n`, `rhoPerm n` is distinct from `1`. -/
theorem rhoPerm_ne_one {n : ℕ} (hn : 2 ≤ n) : rhoPerm n ≠ 1 := fun h => by
  have h0 := congrArg (fun σ : Equiv.Perm (Fin n) => (σ ⟨0, by omega⟩ : ℕ)) h
  simp only [val_rhoPerm, Equiv.Perm.coe_one, id_eq] at h0; omega

/-- Conjugating `sigmaPerm n` by the involution `rhoPerm n` inverts `sigmaPerm n`. -/
theorem rhoPerm_mul_sigmaPerm_mul_rhoPerm (n : ℕ) :
    rhoPerm n * sigmaPerm n * rhoPerm n = (sigmaPerm n)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  apply eq_inv_of_mul_eq_one_left; ext a; have ha := a.isLt
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq, val_rhoPerm, val_sigmaPerm hn]
  by_cases hlast : (a : ℕ) + 1 = n
  · rw [show ((a : ℕ) + 1) % n = 0 by rw [hlast, Nat.mod_self],
      show (n - 1 - 0 + 1) % n = 0 by rw [show n - 1 - 0 + 1 = n by omega, Nat.mod_self]]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : (a : ℕ) + 1 < n),
      Nat.mod_eq_of_lt (by omega : n - 1 - ((a : ℕ) + 1) + 1 < n)]
    omega

/-- Dihedral commutation relation between `rhoPerm n` and integer powers of `sigmaPerm n`. -/
theorem rhoPerm_mul_sigmaPerm_zpow (n : ℕ) (k : ℤ) :
    rhoPerm n * sigmaPerm n ^ k = sigmaPerm n ^ (-k) * rhoPerm n := by
  have hzpow : (rhoPerm n * sigmaPerm n * (rhoPerm n)⁻¹) ^ k = ((sigmaPerm n)⁻¹) ^ k :=
    congrArg (· ^ k) (by rw [rhoPerm_inv, rhoPerm_mul_sigmaPerm_mul_rhoPerm])
  rw [conj_zpow, inv_zpow, ← zpow_neg] at hzpow
  rw [← hzpow]; simp only [rhoPerm_inv, mul_assoc, rhoPerm_mul_self, mul_one]

/-- The subgroup $\{\iota_n, \rho_n\}$ of `Equiv.Perm (Fin n)` generated by `rhoPerm n`. -/
def rhoGroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {rhoPerm n}

/-- Unfolding lemma for `rhoGroup`. -/
theorem rhoGroup_def (n : ℕ) : rhoGroup n = Subgroup.closure {rhoPerm n} := by rfl

/-- The generator `rhoPerm n` belongs to `rhoGroup n`. -/
theorem rhoPerm_mem_rhoGroup (n : ℕ) : rhoPerm n ∈ rhoGroup n :=
  Subgroup.subset_closure (Set.mem_singleton (rhoPerm n))

/-- A permutation belongs to `rhoGroup n` if and only if it is `1` or `rhoPerm n`. -/
@[simp, grind =] theorem mem_rhoGroup_iff {n : ℕ} {α : Equiv.Perm (Fin n)} :
    α ∈ rhoGroup n ↔ α = 1 ∨ α = rhoPerm n := by
  rw [rhoGroup_def]; constructor
  · intro hα
    refine Subgroup.closure_induction (fun _ hx => Or.inr (Set.mem_singleton_iff.mp hx))
      (Or.inl rfl) ?_ ?_ hα
    · rintro _ _ - - (rfl | rfl) (rfl | rfl) <;> simp
    · rintro _ - (rfl | rfl) <;> simp
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Set.mem_singleton _)

/-- Computable decidable membership in `rhoGroup n`. -/
instance instDecidablePredMemRhoGroup (n : ℕ) : DecidablePred (· ∈ rhoGroup n) :=
  fun α => decidable_of_iff (α = 1 ∨ α = rhoPerm n) mem_rhoGroup_iff.symm

/-- `Fintype` structure on `rhoGroup n`. -/
instance instFintypeRhoGroup (n : ℕ) : Fintype (rhoGroup n) := Subtype.fintype (· ∈ rhoGroup n)

/-- For `2 ≤ n`, `rhoGroup n` has cardinality `2`. -/
theorem card_rhoGroup {n : ℕ} (hn : 2 ≤ n) : Fintype.card (rhoGroup n) = 2 := by
  have hset : (Finset.univ.filter (· ∈ rhoGroup n)) = {1, rhoPerm n} := by ext; simp
  rw [Fintype.card_of_subtype (Finset.univ.filter (· ∈ rhoGroup n)) (by simp),
    hset, Finset.card_pair (rhoPerm_ne_one hn).symm]

/-- The dihedral subgroup $D_n = \langle \sigma_n, \rho_n \rangle$ of `Equiv.Perm (Fin n)`. -/
def dihedralPermGroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.closure {sigmaPerm n, rhoPerm n}

/-- Unfolding lemma for `dihedralPermGroup`. -/
theorem dihedralPermGroup_def (n : ℕ) :
    dihedralPermGroup n = Subgroup.closure {sigmaPerm n, rhoPerm n} := by rfl

/-- `sigmaPerm n` belongs to `dihedralPermGroup n`. -/
theorem sigmaPerm_mem_dihedralPermGroup (n : ℕ) : sigmaPerm n ∈ dihedralPermGroup n :=
  Subgroup.subset_closure (Set.mem_insert _ _)

/-- `rhoPerm n` belongs to `dihedralPermGroup n`. -/
theorem rhoPerm_mem_dihedralPermGroup (n : ℕ) : rhoPerm n ∈ dihedralPermGroup n :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- `cyclicShiftGroup n` is a subgroup of `dihedralPermGroup n`. -/
theorem cyclicShiftGroup_le_dihedralPermGroup (n : ℕ) :
    cyclicShiftGroup n ≤ dihedralPermGroup n := by
  rw [cyclicShiftGroup_eq_closure, Subgroup.closure_le, Set.singleton_subset_iff]
  exact sigmaPerm_mem_dihedralPermGroup n

/-- `rhoGroup n` is a subgroup of `dihedralPermGroup n`. -/
theorem rhoGroup_le_dihedralPermGroup (n : ℕ) : rhoGroup n ≤ dihedralPermGroup n := by
  rw [rhoGroup_def, Subgroup.closure_le, Set.singleton_subset_iff]
  exact rhoPerm_mem_dihedralPermGroup n

/-- Coset decomposition of membership in `dihedralPermGroup n`. -/
@[simp, grind =] theorem mem_dihedralPermGroup_iff {n : ℕ} {α : Equiv.Perm (Fin n)} :
    α ∈ dihedralPermGroup n ↔
      α ∈ cyclicShiftGroup n ∨ α * rhoPerm n ∈ cyclicShiftGroup n := by
  have hcomm : ∀ x (k : ℤ), x * sigmaPerm n ^ k * rhoPerm n =
      (x * rhoPerm n) * sigmaPerm n ^ (-k) := fun x k => by
    calc
      x * sigmaPerm n ^ k * rhoPerm n =
          (x * rhoPerm n) * (rhoPerm n * sigmaPerm n ^ k) * rhoPerm n := by
        rw [mul_assoc x (rhoPerm n), ← mul_assoc (rhoPerm n) (rhoPerm n), rhoPerm_mul_self, one_mul]
      _ = (x * rhoPerm n) * sigmaPerm n ^ (-k) := by
        rw [rhoPerm_mul_sigmaPerm_zpow]; simp only [mul_assoc, rhoPerm_mul_self, mul_one]
  constructor
  · intro hα; rw [dihedralPermGroup_def] at hα
    refine Subgroup.closure_induction ?_ (Or.inl (Subgroup.one_mem _)) ?_ ?_ hα
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact Or.inl (sigmaPerm_mem_cyclicShiftGroup n)
      · rw [Set.mem_singleton_iff.mp hx', rhoPerm_mul_self]; exact Or.inr (Subgroup.one_mem _)
    · rintro x y - - (hx | hx) (hy | hy)
      · exact Or.inl (mul_mem hx hy)
      · exact Or.inr (by rw [mul_assoc]; exact mul_mem hx hy)
      · obtain ⟨k, rfl⟩ := mem_cyclicShiftGroup_iff.mp hy
        exact Or.inr (hcomm x k ▸ mul_mem hx (mem_cyclicShiftGroup_iff.mpr ⟨-k, rfl⟩))
      · obtain ⟨k, hk⟩ := mem_cyclicShiftGroup_iff.mp hy
        have hy' : y = sigmaPerm n ^ k * rhoPerm n := by
          simpa only [mul_assoc, rhoPerm_mul_self, mul_one] using congrArg (· * rhoPerm n) hk.symm
        refine Or.inl ?_; rw [hy', ← mul_assoc, hcomm x k]
        exact mul_mem hx (mem_cyclicShiftGroup_iff.mpr ⟨-k, rfl⟩)
    · rintro x - (hx | hx)
      · exact Or.inl (inv_mem hx)
      · obtain ⟨k, hk⟩ := mem_cyclicShiftGroup_iff.mp hx
        have hx' : x = sigmaPerm n ^ k * rhoPerm n := by
          simpa only [mul_assoc, rhoPerm_mul_self, mul_one] using congrArg (· * rhoPerm n) hk.symm
        have hinv : x⁻¹ * rhoPerm n = sigmaPerm n ^ k := by
          rw [hx', mul_inv_rev, rhoPerm_inv, ← zpow_neg, rhoPerm_mul_sigmaPerm_zpow]
          simp only [neg_neg, mul_assoc, rhoPerm_mul_self, mul_one]
        exact Or.inr (hinv ▸ mem_cyclicShiftGroup_iff.mpr ⟨k, rfl⟩)
  · rintro (h | h)
    · exact cyclicShiftGroup_le_dihedralPermGroup n h
    · have heq : α = (α * rhoPerm n) * rhoPerm n := by
        simp only [mul_assoc, rhoPerm_mul_self, mul_one]
      exact heq ▸ mul_mem (cyclicShiftGroup_le_dihedralPermGroup n h)
        (rhoPerm_mem_dihedralPermGroup n)

/-- Computable decidable membership in `dihedralPermGroup n`. -/
instance instDecidablePredMemDihedralPermGroup (n : ℕ) : DecidablePred (· ∈ dihedralPermGroup n) :=
  fun α => decidable_of_iff
    (α ∈ cyclicShiftGroup n ∨ α * rhoPerm n ∈ cyclicShiftGroup n) mem_dihedralPermGroup_iff.symm

/-- `Fintype` structure on `dihedralPermGroup n`. -/
instance instFintypeDihedralPermGroup (n : ℕ) : Fintype (dihedralPermGroup n) :=
  Subtype.fintype (· ∈ dihedralPermGroup n)

/-- For `3 ≤ n`, the reflection `rhoPerm n` does not belong to `cyclicShiftGroup n`. -/
theorem rhoPerm_notMem_cyclicShiftGroup {n : ℕ} (hn : 3 ≤ n) :
    rhoPerm n ∉ cyclicShiftGroup n := by
  intro hmem
  have hpos : 0 < n := by omega
  obtain ⟨k, hk⟩ := mem_cyclicShiftGroup_iff_exists_fin.mp hmem
  let m := (k : ℕ) % n
  have hm_lt : m < n := Nat.mod_lt _ hpos
  have hpow_n : sigmaPerm n ^ n = 1 := by
    simpa only [orderOf_sigmaPerm hpos] using pow_orderOf_eq_one (sigmaPerm n)
  have hm_eq : sigmaPerm n ^ m = rhoPerm n := by
    have hpow : sigmaPerm n ^ (k : ℕ) = sigmaPerm n ^ m := by
      conv_lhs => rw [← Nat.div_add_mod (k : ℕ) n]
      rw [pow_add, pow_mul, hpow_n, one_pow, one_mul]
    exact hpow.symm.trans hk
  have h0 := congrArg (fun σ : Equiv.Perm (Fin n) => (σ ⟨0, by omega⟩ : ℕ)) hm_eq
  have h1 := congrArg (fun σ : Equiv.Perm (Fin n) => (σ ⟨1, by omega⟩ : ℕ)) hm_eq
  rw [val_sigmaPerm_pow hpos, val_rhoPerm] at h0 h1
  simp only [Nat.zero_add, Nat.mod_eq_of_lt hm_lt, Nat.sub_zero] at h0 h1
  rw [h0] at h1
  have h1' : (1 + (n - 1)) % n = 0 := by rw [show 1 + (n - 1) = n by omega, Nat.mod_self]
  omega

/-- For `3 ≤ n`, the dihedral group $D_n$ has cardinality `2 * n`. -/
theorem card_dihedralPermGroup {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (dihedralPermGroup n) = 2 * n := by
  have hpos : 0 < n := by omega
  let A : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (· ∈ cyclicShiftGroup n)
  let B : Finset (Equiv.Perm (Fin n)) := A.image (fun g => g * rhoPerm n)
  have hcardA : A.card = n := by
    have hsub : Fintype.card (cyclicShiftGroup n) = A.card :=
      Fintype.card_of_subtype A (fun x => by simp only [A, Finset.mem_filter, Finset.mem_univ,
        true_and])
    rw [← hsub, card_cyclicShiftGroup hpos]
  have hcardB : B.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => mul_right_cancel h), hcardA]
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun α hαA hαB => by
    obtain ⟨g, hgA, rfl⟩ := Finset.mem_image.mp hαB
    refine rhoPerm_notMem_cyclicShiftGroup hn ?_
    rw [show rhoPerm n = g⁻¹ * (g * rhoPerm n) by simp]
    exact mul_mem (inv_mem (Finset.mem_filter.mp hgA).2) (Finset.mem_filter.mp hαA).2
  have hunion : Finset.univ.filter (· ∈ dihedralPermGroup n) = A ∪ B := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A, B,
      Finset.mem_image, mem_dihedralPermGroup_iff]
    refine or_congr Iff.rfl ⟨fun h => ⟨α * rhoPerm n, h,
      by simp only [mul_assoc, rhoPerm_mul_self, mul_one]⟩, fun ⟨g, hg, heq⟩ => ?_⟩
    simpa only [← heq, mul_assoc, rhoPerm_mul_self, mul_one] using hg
  have hsubD : Fintype.card (dihedralPermGroup n) =
      (Finset.univ.filter (· ∈ dihedralPermGroup n)).card :=
    Fintype.card_of_subtype (Finset.univ.filter (· ∈ dihedralPermGroup n))
      (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  rw [hsubD, hunion, Finset.card_union_of_disjoint hdisj, hcardA, hcardB, two_mul]

/-! ### Section 1: Monotone partial mappings and oriented sequences -/

/-- Order-preserving partial mappings `α : Fin n →. Fin m`. -/
def IsOrderPreservingPartial {n m : ℕ} (α : Fin n →. Fin m) : Prop :=
  ∀ ⦃x y : Fin n⦄ ⦃a b : Fin m⦄, a ∈ α x → b ∈ α y → x < y → a ≤ b

/-- Unfolding lemma for `IsOrderPreservingPartial`. -/
theorem isOrderPreservingPartial_def {n m : ℕ} (α : Fin n →. Fin m) :
    IsOrderPreservingPartial α ↔
      ∀ ⦃x y : Fin n⦄ ⦃a b : Fin m⦄, a ∈ α x → b ∈ α y → x < y → a ≤ b := by rfl

/-- Order-reversing partial mappings `α : Fin n →. Fin m`. -/
def IsOrderReversingPartial {n m : ℕ} (α : Fin n →. Fin m) : Prop :=
  ∀ ⦃x y : Fin n⦄ ⦃a b : Fin m⦄, a ∈ α x → b ∈ α y → x < y → b ≤ a

/-- Unfolding lemma for `IsOrderReversingPartial`. -/
theorem isOrderReversingPartial_def {n m : ℕ} (α : Fin n →. Fin m) :
    IsOrderReversingPartial α ↔
      ∀ ⦃x y : Fin n⦄ ⦃a b : Fin m⦄, a ∈ α x → b ∈ α y → x < y → b ≤ a := by rfl

/-- Monotone (order-preserving or order-reversing) partial mappings `α : Fin n →. Fin m`. -/
def IsMonotonePartial {n m : ℕ} (α : Fin n →. Fin m) : Prop :=
  IsOrderPreservingPartial α ∨ IsOrderReversingPartial α

/-- Unfolding lemma for `IsMonotonePartial`. -/
theorem isMonotonePartial_def {n m : ℕ} (α : Fin n →. Fin m) :
    IsMonotonePartial α ↔ IsOrderPreservingPartial α ∨ IsOrderReversingPartial α := by rfl

/-- Lifted total functions are order-preserving partial mappings iff monotone. -/
@[simp, grind =] theorem isOrderPreservingPartial_coe_iff {n m : ℕ} {f : Fin n → Fin m} :
    IsOrderPreservingPartial (f : Fin n →. Fin m) ↔ Monotone f := by
  rw [isOrderPreservingPartial_def]
  refine ⟨fun hf x y hxy => (eq_or_lt_of_le hxy).elim (· ▸ le_rfl)
    (hf (Part.mem_some _) (Part.mem_some _)), fun hf x y a b ha hb hlt => ?_⟩
  rw [PFun.coe_val, Part.mem_some_iff] at ha hb; exact ha ▸ hb ▸ hf hlt.le

/-- Lifted total functions are order-reversing partial mappings iff antitone. -/
@[simp, grind =] theorem isOrderReversingPartial_coe_iff {n m : ℕ} {f : Fin n → Fin m} :
    IsOrderReversingPartial (f : Fin n →. Fin m) ↔ Antitone f := by
  rw [isOrderReversingPartial_def]
  refine ⟨fun hf x y hxy => (eq_or_lt_of_le hxy).elim (· ▸ le_rfl)
    (hf (Part.mem_some _) (Part.mem_some _)), fun hf x y a b ha hb hlt => ?_⟩
  rw [PFun.coe_val, Part.mem_some_iff] at ha hb; exact ha ▸ hb ▸ hf hlt.le

/-- Lifted total functions are monotone partial mappings iff monotone or antitone. -/
@[simp, grind =] theorem isMonotonePartial_coe_iff {n m : ℕ} {f : Fin n → Fin m} :
    IsMonotonePartial (f : Fin n →. Fin m) ↔ Monotone f ∨ Antitone f := by
  rw [isMonotonePartial_def, isOrderPreservingPartial_coe_iff, isOrderReversingPartial_coe_iff]

/-- Restricting `f` to `S` is order-preserving if and only if `f` is monotone on `S`. -/
@[simp, grind =] theorem isOrderPreservingPartial_res_iff {n m : ℕ} {f : Fin n → Fin m}
    {S : Set (Fin n)} : IsOrderPreservingPartial (PFun.res f S) ↔ MonotoneOn f S := by
  rw [isOrderPreservingPartial_def]
  refine ⟨fun hf x hx y hy hxy => (eq_or_lt_of_le hxy).elim (· ▸ le_rfl)
    (hf ((PFun.mem_res f S x _).mpr ⟨hx, rfl⟩) ((PFun.mem_res f S y _).mpr ⟨hy, rfl⟩)),
    fun hf x y a b ha hb hlt => ?_⟩
  obtain ⟨hx, rfl⟩ := (PFun.mem_res f S x a).mp ha
  obtain ⟨hy, rfl⟩ := (PFun.mem_res f S y b).mp hb
  exact hf hx hy hlt.le

/-- Restricting `f` to `S` is order-reversing if and only if `f` is antitone on `S`. -/
@[simp, grind =] theorem isOrderReversingPartial_res_iff {n m : ℕ} {f : Fin n → Fin m}
    {S : Set (Fin n)} : IsOrderReversingPartial (PFun.res f S) ↔ AntitoneOn f S := by
  rw [isOrderReversingPartial_def]
  refine ⟨fun hf x hx y hy hxy => (eq_or_lt_of_le hxy).elim (· ▸ le_rfl)
    (hf ((PFun.mem_res f S x _).mpr ⟨hx, rfl⟩) ((PFun.mem_res f S y _).mpr ⟨hy, rfl⟩)),
    fun hf x y a b ha hb hlt => ?_⟩
  obtain ⟨hx, rfl⟩ := (PFun.mem_res f S x a).mp ha
  obtain ⟨hy, rfl⟩ := (PFun.mem_res f S y b).mp hb
  exact hf hx hy hlt.le

/-- Restricting `f` to `S` is monotone if and only if `f` is monotone on `S` or antitone on `S`. -/
@[simp, grind =] theorem isMonotonePartial_res_iff {n m : ℕ} {f : Fin n → Fin m}
    {S : Set (Fin n)} :
    IsMonotonePartial (PFun.res f S) ↔ MonotoneOn f S ∨ AntitoneOn f S := by
  rw [isMonotonePartial_def, isOrderPreservingPartial_res_iff, isOrderReversingPartial_res_iff]


/-- Domain of a partial mapping `α : Fin n →. Fin m` as a `Finset (Fin n)`. -/
noncomputable def partialDomFinset {n m : ℕ} (α : Fin n →. Fin m) : Finset (Fin n) :=
  let _ := Classical.decPred (· ∈ α.Dom)
  Finset.univ.filter (· ∈ α.Dom)

/-- Membership in `partialDomFinset α` agrees with `α.Dom`. -/
@[simp, grind =] theorem mem_partialDomFinset_iff {n m : ℕ} {α : Fin n →. Fin m} {x : Fin n} :
    x ∈ partialDomFinset α ↔ x ∈ α.Dom := by simp [partialDomFinset]

/-- `partialDomFinset` of `PFun.res f S` equals `S`. -/
@[simp, grind =] theorem partialDomFinset_res {n m : ℕ} (f : Fin n → Fin m) (S : Finset (Fin n)) :
    partialDomFinset (PFun.res f (S : Set (Fin n))) = S := by
  ext x; simp [PFun.mem_dom, PFun.mem_res]

/-- `partialDomFinset` of a lifted total function `f` is `Finset.univ`. -/
@[simp, grind =] theorem partialDomFinset_coe {n m : ℕ} (f : Fin n → Fin m) :
    partialDomFinset (f : Fin n →. Fin m) = Finset.univ := by ext x; simp


/-- A permutation `σ` of `Fin n` is monotone if and only if `σ = 1`. -/
theorem perm_monotone_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Monotone ⇑σ ↔ σ = 1 := by
  refine ⟨fun hmono => ?_, fun h => h ▸ monotone_id⟩
  have heq : (σ : Fin n → Fin n) = (Finset.univ : Finset (Fin n)).orderEmbOfFin
      (Fintype.card_fin n) := Finset.orderEmbOfFin_unique (Fintype.card_fin n)
    (fun _ => Finset.mem_univ _) (hmono.strictMono_of_injective σ.injective)
  have hid : (id : Fin n → Fin n) = (Finset.univ : Finset (Fin n)).orderEmbOfFin
      (Fintype.card_fin n) := Finset.orderEmbOfFin_unique (Fintype.card_fin n)
    (fun _ => Finset.mem_univ _) strictMono_id
  exact Equiv.ext fun x => congrFun (heq.trans hid.symm) x

end Papers.arxiv_2402_05777
