module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahir Bilen Can, Naufil Sakran,
   "Irreducible Unipotent Numerical Monoids", arXiv:2407.06319,
   https://arxiv.org/abs/2407.06319. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06319.Basic

import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unipotent Numerical Monoids, Fundamental Filtrations, and `S`-Orders

This module defines the fundamental unipotent monoids `U(n, ℕ)_k`, the commutative parabolic
subgroup `P(n, ℤ)` and its fundamental monoids `P(n, ℕ)_k`, unipotent numerical monoids and
their numerical invariants (gaps, genus, generating number, sporadicity), irreducibility,
automatic finite generation of co-finite overmonoids, commutativity propagation from `S` to
`G(ℕ)`, and the left, right, and two-sided `S`-orders.

## Main declarations

* `fundamentalMonoid`, `fundamentalMonoid_antitone`, `fundamentalMonoid_strictAnti`:
  the `k`-th fundamental monoid `U(n, ℕ)_k` and its descending filtration.
* `parabolicSubgroup`, `parabolicSubgroupC`, `parabolicFundamentalMonoid`: the commutative
  parabolic subgroup `P(n, ℤ)` and its filtration `P(n, ℕ)_k`.
* `IsUnipotentNumericalMonoid`: finitely generated co-finite submonoids of `G(ℕ)`.
* `gaps`, `genus`, `generatingNumber`, `sporadicSet`, `sporadicity`: numerical invariants.
* `fg_of_finite_gaps`, `isUnipotentNumericalMonoid_of_le`, `isUnipotentNumericalMonoid_inf`:
  automatic finite generation and stability of unipotent numerical monoids under overmonoids
  and intersections.
* `comm_natPoints_of_comm`: commutativity of `S` forces commutativity of `G(ℕ)`.
* `IsIrreducible`: irreducibility of a unipotent numerical monoid.
* `leftOrder`, `rightOrder`, `twoSidedOrder`: the three `S`-orders `≤_{S,l}`, `≤_{S,r}`,
  `≤_{S,t}` on `U(n, ℤ)`.

## Source correspondence

Formalizes Section 1 and Section 2 (`S:Preliminaries`, including the descending chains
`A:descendingchain`) of Mahir Bilen Can and Naufil Sakran,
*Irreducible Unipotent Numerical Monoids*, `arXiv:2407.06319`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_06319

open Matrix TauCeti
open scoped Pointwise

/-- The `k`-th fundamental unipotent monoid `U(n, ℕ)_k` in `U(n, ℤ)`. -/
def fundamentalMonoid (n k : ℕ) : Submonoid (upperUnitriangularGroup (Fin n) ℤ) where
  carrier := {A | A ∈ unipotentNatMonoid n ∧ (A = 1 ∨ ∃ i j : Fin n, (k : ℤ) ≤ entry A i j)}
  one_mem' := ⟨one_mem _, Or.inl rfl⟩
  mul_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨mul_mem hA hB, ?_⟩
    rcases hA' with rfl | ⟨i, j, hij⟩
    · simpa only [one_mul] using hB'
    · rcases hB' with rfl | ⟨_, _, _⟩
      · simpa only [mul_one] using Or.inr ⟨i, j, hij⟩
      · refine Or.inr ⟨i, j, ?_⟩
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have hge := entry_mul_ge_add hA hB hlt
          have hBnn := mem_unipotentNatMonoid.mp hB i j
          linarith
        · simp only [entry_diag] at hij ⊢
          exact hij
        · rw [entry_of_gt A hgt] at hij
          rw [entry_of_gt (A * B) hgt]
          exact hij

@[simp]
theorem mem_fundamentalMonoid {n k : ℕ} {A : upperUnitriangularGroup (Fin n) ℤ} :
    A ∈ fundamentalMonoid n k ↔
      A ∈ unipotentNatMonoid n ∧ (A = 1 ∨ ∃ i j : Fin n, (k : ℤ) ≤ entry A i j) := Iff.rfl

theorem fundamentalMonoid_le_unipotentNatMonoid (n k : ℕ) :
    fundamentalMonoid n k ≤ unipotentNatMonoid n := fun _ h ↦ h.1

/-- For `k ≥ 2`, non-identity elements of `U(n, ℕ)_k` have a strictly upper entry `≥ k`. -/
theorem mem_fundamentalMonoid_iff_of_two_le {n k : ℕ} (hk : 2 ≤ k)
    {A : upperUnitriangularGroup (Fin n) ℤ} :
    A ∈ fundamentalMonoid n k ↔
      A ∈ unipotentNatMonoid n ∧ (A = 1 ∨ ∃ i j : Fin n, i < j ∧ (k : ℤ) ≤ entry A i j) := by
  rw [mem_fundamentalMonoid]
  refine and_congr_right fun _ ↦ or_congr_right ?_
  constructor
  · rintro ⟨i, j, h⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ⟨i, j, hlt, h⟩
    · rw [entry_diag] at h; omega
    · rw [entry_of_gt A hgt] at h; omega
  · rintro ⟨i, j, _, h⟩
    exact ⟨i, j, h⟩

/-- The first fundamental monoid equals all of `U(n, ℕ)`. -/
theorem fundamentalMonoid_one (n : ℕ) :
    fundamentalMonoid n 1 = unipotentNatMonoid n := by
  ext A
  rw [mem_fundamentalMonoid]
  constructor
  · exact fun h ↦ h.1
  · intro hA
    refine ⟨hA, ?_⟩
    by_cases hn : n = 0
    · subst hn
      left
      exact ext_entry fun i _ _ ↦ Fin.elim0 i
    · right
      refine ⟨⟨0, Nat.pos_of_ne_zero hn⟩, ⟨0, Nat.pos_of_ne_zero hn⟩, ?_⟩
      simp

/-- The fundamental monoids form a descending filtration `U(n, ℕ)_{k₂} ≤ U(n, ℕ)_{k₁}`. -/
theorem fundamentalMonoid_antitone {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    fundamentalMonoid n k₂ ≤ fundamentalMonoid n k₁ := by
  rintro A ⟨hA, rfl | ⟨i, j, hij⟩⟩
  · exact ⟨hA, Or.inl rfl⟩
  · exact ⟨hA, Or.inr ⟨i, j, le_trans (by exact_mod_cast h) hij⟩⟩

/-- For `n ≥ 2` and `k ≥ 1`, `U(n, ℕ)_{k+1}` is strictly contained in `U(n, ℕ)_k`. -/
theorem fundamentalMonoid_strictAnti {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    fundamentalMonoid n (k + 1) < fundamentalMonoid n k := by
  refine lt_of_le_of_ne (fundamentalMonoid_antitone (Nat.le_succ k)) fun hEq ↦ ?_
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 < i1 := Fin.mk_lt_mk.mpr (by omega)
  let M : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun r s ↦ if r = s then 1 else if r = i0 ∧ s = i1 then (k : ℤ) else 0
  have hM : M.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨?_, fun r ↦ by simp [M]⟩
    intro r s hsr
    simp only [M, Matrix.of_apply]
    split_ifs with h1 h2
    · exact absurd h1 hsr.ne'
    · rcases h2 with ⟨rfl, rfl⟩
      exact absurd (lt_trans h01 hsr) (lt_irrefl _)
    · rfl
  let A := ofMatrix M hM
  have hA_mem : A ∈ fundamentalMonoid n k := by
    refine ⟨mem_unipotentNatMonoid.mpr fun r s ↦ ?_, Or.inr ⟨i0, i1, ?_⟩⟩
    · simp only [A, M, entry_ofMatrix, Matrix.of_apply]
      split_ifs <;> omega
    · simp [A, M, h01.ne]
  rw [← hEq, mem_fundamentalMonoid] at hA_mem
  rcases hA_mem.2 with h1 | ⟨r, s, hrs⟩
  · have h0 := congrArg (fun X ↦ entry X i0 i1) h1
    simp only [A, M, entry_ofMatrix, Matrix.of_apply, entry_one, h01.ne, ↓reduceIte,
      and_self] at h0
    omega
  · simp only [A, M, entry_ofMatrix, Matrix.of_apply] at hrs
    split_ifs at hrs <;> omega

/-- The complement `U(n, ℕ) \ U(n, ℕ)_k` is finite. -/
theorem fundamentalMonoid_finite_compl (n k : ℕ) :
    ((unipotentNatMonoid n : Set (upperUnitriangularGroup (Fin n) ℤ)) \
      (fundamentalMonoid n k : Set (upperUnitriangularGroup (Fin n) ℤ))).Finite := by
  refine (finite_weight_le n (n * n * k)).subset ?_
  rintro A ⟨hA, hnot⟩
  refine ⟨hA, ?_⟩
  rw [SetLike.mem_coe, mem_fundamentalMonoid] at hnot
  push Not at hnot
  have hlt : ∀ i j : Fin n, entry A i j < (k : ℤ) := (hnot hA).2
  rw [weight_def]
  have h1 : ∀ i : Fin n,
      (∑ j : Fin n, if i < j then (entry A i j).toNat else 0) ≤ n * k := by
    intro i
    calc ∑ j : Fin n, (if i < j then (entry A i j).toNat else 0)
        ≤ ∑ _j : Fin n, k := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs
          · have := hlt i j; omega
          · exact Nat.zero_le k
      _ = n * k := by simp
  calc ∑ i : Fin n, ∑ j : Fin n, (if i < j then (entry A i j).toNat else 0)
      ≤ ∑ _i : Fin n, (n * k) := Finset.sum_le_sum fun i _ ↦ h1 i
    _ = n * n * k := by simp [Nat.mul_assoc]

/-- The commutative parabolic subgroup `P(n, ℤ)` of `U(n, ℤ)` whose only nonzero off-diagonal
entries lie on the first row. -/
def parabolicSubgroup (n : ℕ) : Subgroup (upperUnitriangularGroup (Fin n) ℤ) where
  carrier := {A | ∀ i j : Fin n, 0 < i.1 → i < j → entry A i j = 0}
  one_mem' := by
    intro i j _ hij
    simp [hij.ne]
  mul_mem' := by
    intro A B hA hB i j hi hij
    rw [entry_mul_upper A B hij, hA i j hi hij, hB i j hi hij]
    have hsum : ∑ k ∈ Finset.Ioo i j, entry A i k * entry B k j = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Ioo] at hk
      rw [hA i k hi hk.1, zero_mul]
    linarith
  inv_mem' := by
    intro A hA i j hi hij
    have hind : ∀ d : ℕ, ∀ r s : Fin n, 0 < r.1 → r < s → s.1 - r.1 ≤ d →
        entry A⁻¹ r s = 0 := by
      intro d
      induction d with
      | zero => intro r s _ hrs hle; omega
      | succ d ih =>
        intro r s hr hrs hle
        have h1 : entry (A * A⁻¹) r s = 0 := by
          simp [hrs.ne]
        rw [entry_mul_upper A A⁻¹ hrs, hA r s hr hrs] at h1
        have hsum : ∑ k ∈ Finset.Ioo r s, entry A r k * entry A⁻¹ k s = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_Ioo] at hk
          rw [hA r k hr hk.1, zero_mul]
        linarith
    exact hind n i j hi hij (by omega)

@[simp]
theorem mem_parabolicSubgroup {n : ℕ} {A : upperUnitriangularGroup (Fin n) ℤ} :
    A ∈ parabolicSubgroup n ↔ ∀ i j : Fin n, 0 < i.1 → i < j → entry A i j = 0 := Iff.rfl

/-- Right multiplication by an element of `P(n, ℤ)` adds strictly upper-triangular entries. -/
theorem parabolic_mul_entry {n : ℕ} (A : upperUnitriangularGroup (Fin n) ℤ)
    {B : upperUnitriangularGroup (Fin n) ℤ} (hB : B ∈ parabolicSubgroup n)
    {i j : Fin n} (hij : i < j) :
    entry (A * B) i j = entry A i j + entry B i j := by
  rw [entry_mul_upper A B hij]
  have hsum : ∑ k ∈ Finset.Ioo i j, entry A i k * entry B k j = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    have hkpos : 0 < k.1 := lt_of_le_of_lt (Nat.zero_le i.1) hk.1
    rw [hB k j hkpos hk.2, mul_zero]
  linarith

/-- Inversion on the first row of `P(n, ℤ)` is entrywise negation. -/
theorem parabolic_inv_entry {n : ℕ} {A : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ parabolicSubgroup n) {i j : Fin n} (hij : i < j) :
    entry A⁻¹ i j = -entry A i j := by
  have h1 : entry (A * A⁻¹) i j = 0 := by
    simp [hij.ne]
  rw [parabolic_mul_entry A (inv_mem hA) hij] at h1
  linarith

/-- `P(n, ℤ)` is commutative. -/
theorem parabolicSubgroup_comm {n : ℕ} {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ parabolicSubgroup n) (hB : B ∈ parabolicSubgroup n) : A * B = B * A := by
  apply ext_entry
  intro i j hij
  rw [parabolic_mul_entry A hB hij, parabolic_mul_entry B hA hij, add_comm]

/-- The complex parabolic subgroup `P(n, ℂ) ≤ U(n, ℂ)`. -/
def parabolicSubgroupC (n : ℕ) : Subgroup (upperUnitriangularGroup (Fin n) ℂ) where
  carrier := {A | ∀ i j : Fin n, 0 < i.1 → i < j →
    ((A : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j = 0}
  one_mem' := by
    intro i j _ hij
    simp [hij.ne]
  mul_mem' := by
    intro A B hA hB i j hi hij
    change (((A : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      ((B : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_trichotomy i k with hik | rfl | hki
    · rw [hA i k hi hik, zero_mul]
    · rw [hB i j hi hij, mul_zero]
    · rw [(UpperUnitriangularGroup.isUpperTriangular A) hki, zero_mul]
  inv_mem' := by
    intro A hA
    have hind : ∀ d : ℕ, ∀ r s : Fin n, 0 < r.1 → r < s → s.1 - r.1 ≤ d →
        (((A⁻¹ : upperUnitriangularGroup (Fin n) ℂ) : GL (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) r s = 0 := by
      intro d
      induction d with
      | zero => intro r s _ hrs hle; omega
      | succ d ih =>
        intro r s hr hrs hle
        have hmul : (((A : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
            (((A⁻¹ : upperUnitriangularGroup (Fin n) ℂ) : GL (Fin n) ℂ) :
              Matrix (Fin n) (Fin n) ℂ)) r s = 0 := by
          simp [hrs.ne]
        rw [Matrix.mul_apply] at hmul
        have hsum : ∑ k : Fin n, ((A : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) r k *
            (((A⁻¹ : upperUnitriangularGroup (Fin n) ℂ) : GL (Fin n) ℂ) :
              Matrix (Fin n) (Fin n) ℂ) k s =
            (((A⁻¹ : upperUnitriangularGroup (Fin n) ℂ) : GL (Fin n) ℂ) :
              Matrix (Fin n) (Fin n) ℂ) r s := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro k _ hkr
            rcases lt_trichotomy r k with hrk | rfl | hkr'
            · rw [hA r k hr hrk, zero_mul]
            · exact absurd rfl hkr
            · rw [(UpperUnitriangularGroup.isUpperTriangular A) hkr', zero_mul]
          · intro h; exact absurd (Finset.mem_univ r) h
        rw [← hsum, hmul]
    intro i j hi hij
    exact hind n i j hi hij (by omega)

/-- The integer points of `P(n, ℂ)` coincide with `P(n, ℤ)`. -/
theorem intPoints_parabolicSubgroupC (n : ℕ) :
    intPoints (parabolicSubgroupC n) = parabolicSubgroup n := by
  ext A
  simp only [mem_intPoints, parabolicSubgroupC, Subgroup.mem_mk, mem_parabolicSubgroup]
  constructor
  · intro h i j hi hij
    have h1 := h i j hi hij
    rw [UpperUnitriangularGroup.map_apply] at h1
    rw [entry_def]
    exact Int.cast_eq_zero.mp h1
  · intro h i j hi hij
    rw [UpperUnitriangularGroup.map_apply]
    have h1 := h i j hi hij
    rw [entry_def] at h1
    exact Int.cast_eq_zero.mpr h1

/-- The `k`-th fundamental monoid `P(n, ℕ)_k = U(n, ℕ)_k ∩ P(n, ℕ)`. -/
def parabolicFundamentalMonoid (n k : ℕ) : Submonoid (upperUnitriangularGroup (Fin n) ℤ) :=
  fundamentalMonoid n k ⊓ (parabolicSubgroup n).toSubmonoid

@[simp]
theorem mem_parabolicFundamentalMonoid {n k : ℕ} {A : upperUnitriangularGroup (Fin n) ℤ} :
    A ∈ parabolicFundamentalMonoid n k ↔
      A ∈ fundamentalMonoid n k ∧ A ∈ parabolicSubgroup n := Iff.rfl

theorem parabolicFundamentalMonoid_one (n : ℕ) :
    parabolicFundamentalMonoid n 1 = natPoints (parabolicSubgroup n) := by
  ext A
  simp [parabolicFundamentalMonoid, fundamentalMonoid_one, and_comm]

theorem parabolicFundamentalMonoid_antitone {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    parabolicFundamentalMonoid n k₂ ≤ parabolicFundamentalMonoid n k₁ :=
  inf_le_inf_right _ (fundamentalMonoid_antitone h)

/-- `P(n, ℕ)` is finitely generated by `{E_{0,j} : 0 < j}`. -/
theorem fg_natPoints_parabolicSubgroup (n : ℕ) :
    (natPoints (parabolicSubgroup n)).FG := by
  let E : Set (upperUnitriangularGroup (Fin n) ℤ) :=
    {A | ∃ j : Fin n, ∃ hj : (⟨0, lt_of_le_of_lt (Nat.zero_le _) j.2⟩ : Fin n) < j,
      A = elemMatrix ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.2⟩ j hj}
  rw [Submonoid.fg_iff]
  refine ⟨E, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submonoid.closure_le]
      rintro A ⟨j, hj, rfl⟩
      refine mem_natPoints.mpr ⟨fun r s hr hrs ↦ ?_, elemMatrix_mem_unipotentNatMonoid _ j hj⟩
      rw [entry_elemMatrix]
      have hr0 : r ≠ ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.2⟩ := fun h ↦ by
        have hv : r.1 = 0 := congrArg Fin.val h
        omega
      simp [hrs.ne, hr0]
    · intro A hA
      rcases mem_natPoints.mp hA with ⟨hAP, hAU⟩
      have hind : ∀ (m : ℕ) (B : upperUnitriangularGroup (Fin n) ℤ),
          B ∈ parabolicSubgroup n → B ∈ unipotentNatMonoid n → weight B = m →
          B ∈ Submonoid.closure E := by
        intro m
        induction m with
        | zero =>
          intro B _ hBU hw
          rw [(weight_eq_zero_iff hBU).mp hw]
          exact one_mem _
        | succ m ih =>
          intro B hBP hBU hw
          have hB1 : B ≠ 1 := (weight_pos_iff hBU).mp (by omega)
          have hex : ∃ j : Fin n, ∃ hj : (⟨0, lt_of_le_of_lt (Nat.zero_le _) j.2⟩ : Fin n) < j,
              0 < entry B ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.2⟩ j := by
            by_contra hno
            push Not at hno
            apply hB1
            apply ext_entry
            intro r s hrs
            simp only [entry_one, hrs.ne, ↓reduceIte]
            by_cases hr0 : r.1 = 0
            · have hr_eq : r = ⟨0, lt_of_le_of_lt (Nat.zero_le _) s.2⟩ := Fin.ext hr0
              rw [hr_eq] at hrs ⊢
              have hle := hno s hrs
              have hnn := mem_unipotentNatMonoid.mp hBU ⟨0, lt_of_le_of_lt (Nat.zero_le _) s.2⟩ s
              omega
            · exact hBP r s (Nat.pos_of_ne_zero hr0) hrs
          rcases hex with ⟨j, hj, hpos⟩
          let e := elemMatrix ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.2⟩ j hj
          have heP : e ∈ parabolicSubgroup n := by
            intro r s hr hrs
            rw [entry_elemMatrix]
            have hr0 : r ≠ ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.2⟩ := fun h ↦ by
              have hv : r.1 = 0 := congrArg Fin.val h
              omega
            simp [hrs.ne, hr0]
          let C := e⁻¹ * B
          have hCP : C ∈ parabolicSubgroup n := mul_mem (inv_mem heP) hBP
          have hC_entry : ∀ r s : Fin n, r < s →
              entry C r s = entry B r s - entry e r s := by
            intro r s hrs
            rw [parabolic_mul_entry e⁻¹ hBP hrs, parabolic_inv_entry heP hrs]
            ring
          have hCU : C ∈ unipotentNatMonoid n := by
            rw [mem_unipotentNatMonoid_iff_lt]
            intro r s hrs
            rw [hC_entry r s hrs]
            simp only [e, entry_elemMatrix, hrs.ne, ↓reduceIte]
            split_ifs with h
            · rcases h with ⟨rfl, rfl⟩; omega
            · have := mem_unipotentNatMonoid.mp hBU r s; omega
          have hCw : weight C = m := by
            have heB : e * C = B := by simp [C]
            have hadd : weight e + weight C = weight B := by
              simp only [weight_def, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
              split_ifs with hrs
              · have he_nn : 0 ≤ entry e r s :=
                  mem_unipotentNatMonoid.mp (elemMatrix_mem_unipotentNatMonoid _ j hj) r s
                have hC_nn := mem_unipotentNatMonoid.mp hCU r s
                have hmul := parabolic_mul_entry e hCP hrs
                rw [heB] at hmul
                omega
              · rfl
            rw [weight_elemMatrix] at hadd
            omega
          have he_mem : e ∈ Submonoid.closure E := Submonoid.subset_closure ⟨j, hj, rfl⟩
          have hC_mem : C ∈ Submonoid.closure E := ih C hCP hCU hCw
          have heC : e * C = B := by simp [C]
          rw [← heC]
          exact mul_mem he_mem hC_mem
      exact hind (weight A) A hAP hAU rfl
  · refine (finite_weight_le n 1).subset ?_
    rintro A ⟨j, hj, rfl⟩
    exact ⟨elemMatrix_mem_unipotentNatMonoid _ j hj, (weight_elemMatrix _ j hj).le⟩

/-- A unipotent numerical monoid in `G` is a finitely generated co-finite submonoid of `G(ℕ)`. -/
structure IsUnipotentNumericalMonoid {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) : Prop where
  /-- `S` is contained in `G(ℕ)`. -/
  le_natPoints : S ≤ natPoints G
  /-- The gap set `G(ℕ) \ S` is finite. -/
  finite_gaps : ((natPoints G : Set (upperUnitriangularGroup (Fin n) ℤ)) \
    (S : Set (upperUnitriangularGroup (Fin n) ℤ))).Finite
  /-- `S` is finitely generated as a monoid. -/
  fg : S.FG

/-- The gap set `Gaps(S) = G(ℕ) \ S`. -/
def gaps {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    Set (upperUnitriangularGroup (Fin n) ℤ) :=
  (natPoints G : Set (upperUnitriangularGroup (Fin n) ℤ)) \
    (S : Set (upperUnitriangularGroup (Fin n) ℤ))

@[simp]
theorem mem_gaps {n : ℕ} {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)} {A : upperUnitriangularGroup (Fin n) ℤ} :
    A ∈ gaps G S ↔ A ∈ natPoints G ∧ A ∉ S := Iff.rfl

/-- The genus `g(S) = |G(ℕ) \ S|`. -/
noncomputable def genus {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) : ℕ :=
  (gaps G S).ncard

theorem genus_def {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    genus G S = (gaps G S).ncard := by rfl

/-- The generating number `r(S)` is the smallest `k ≥ 1` with `U(n, ℕ)_k ∩ G(ℕ) ≤ S`. -/
noncomputable def generatingNumber {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ fundamentalMonoid n k ⊓ G.toSubmonoid ≤ S}

/-- For a unipotent numerical monoid `S`, there exists `k ≥ 1` with `U(n, ℕ)_k ∩ G(ℕ) ≤ S`. -/
theorem exists_fundamentalMonoid_le {n : ℕ} {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)} (hS : IsUnipotentNumericalMonoid G S) :
    ∃ k : ℕ, 0 < k ∧ fundamentalMonoid n k ⊓ G.toSubmonoid ≤ S := by
  classical
  let W : ℕ := hS.finite_gaps.toFinset.sup weight + 2
  refine ⟨W, by omega, fun A hA ↦ ?_⟩
  rcases hA with ⟨hAf, hAG⟩
  have hAN : A ∈ natPoints G := mem_natPoints.mpr ⟨hAG, hAf.1⟩
  by_contra hnot
  have hgap : A ∈ hS.finite_gaps.toFinset := hS.finite_gaps.mem_toFinset.mpr ⟨hAN, hnot⟩
  have hwle : weight A ≤ hS.finite_gaps.toFinset.sup weight := Finset.le_sup hgap
  have hA1 : A ≠ 1 := fun h1 ↦ hnot (h1 ▸ S.one_mem)
  have h2W : 2 ≤ W := by omega
  rw [SetLike.mem_coe, mem_fundamentalMonoid_iff_of_two_le h2W] at hAf
  rcases hAf.2 with rfl | ⟨i, j, hij, hWle⟩
  · exact hA1 rfl
  · have hle := entry_toNat_le_weight A hij
    omega

theorem generatingNumber_pos {n : ℕ} {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)} (hS : IsUnipotentNumericalMonoid G S) :
    0 < generatingNumber G S :=
  (Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ fundamentalMonoid n k ⊓ G.toSubmonoid ≤ S})
    (exists_fundamentalMonoid_le hS)).1

theorem fundamentalMonoid_inf_le_of_generatingNumber {n : ℕ}
    {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)} (hS : IsUnipotentNumericalMonoid G S) :
    fundamentalMonoid n (generatingNumber G S) ⊓ G.toSubmonoid ≤ S :=
  (Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ fundamentalMonoid n k ⊓ G.toSubmonoid ≤ S})
    (exists_fundamentalMonoid_le hS)).2

theorem generatingNumber_le_iff {n : ℕ} {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)} (hS : IsUnipotentNumericalMonoid G S)
    {k : ℕ} (hk : 0 < k) :
    generatingNumber G S ≤ k ↔ fundamentalMonoid n k ⊓ G.toSubmonoid ≤ S := by
  constructor
  · intro hle
    exact le_trans (inf_le_inf_right _ (fundamentalMonoid_antitone hle))
      (fundamentalMonoid_inf_le_of_generatingNumber hS)
  · intro hsub
    exact Nat.sInf_le ⟨hk, hsub⟩

/-- The set `N(S) = {1} ∪ (S \ U(n, ℕ)_{r(S)})` of sporadic elements of `S`. -/
noncomputable def sporadicSet {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {1} ∪ ((S : Set (upperUnitriangularGroup (Fin n) ℤ)) \
    (fundamentalMonoid n (generatingNumber G S) : Set (upperUnitriangularGroup (Fin n) ℤ)))

/-- The sporadicity `n(S) = |N(S)|`. -/
noncomputable def sporadicity {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) : ℕ :=
  (sporadicSet G S).ncard

theorem sporadicSet_def {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    sporadicSet G S = {1} ∪ ((S : Set (upperUnitriangularGroup (Fin n) ℤ)) \
      (fundamentalMonoid n (generatingNumber G S) : Set (upperUnitriangularGroup (Fin n) ℤ))) :=
  by rfl

@[simp]
theorem mem_sporadicSet {n : ℕ} {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)} {A : upperUnitriangularGroup (Fin n) ℤ} :
    A ∈ sporadicSet G S ↔
      A = 1 ∨ (A ∈ S ∧ A ∉ fundamentalMonoid n (generatingNumber G S)) := Iff.rfl

theorem sporadicity_def {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    sporadicity G S = (sporadicSet G S).ncard := by rfl

/-- Every submonoid `S ≤ U(n, ℕ)` is generated by its atoms `S* \ (S* * S*)`. -/
theorem closure_atoms_eq {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : S ≤ unipotentNatMonoid n) :
    Submonoid.closure (starSet (S : Set _) \ (starSet (S : Set _) * starSet (S : Set _))) = S := by
  apply le_antisymm
  · rw [Submonoid.closure_le]
    intro A hA
    exact (mem_starSet.mp hA.1).1
  · have hind : ∀ (m : ℕ) (A : upperUnitriangularGroup (Fin n) ℤ),
        A ∈ S → weight A ≤ m →
        A ∈ Submonoid.closure
          (starSet (S : Set _) \ (starSet (S : Set _) * starSet (S : Set _))) := by
      intro m
      induction m with
      | zero =>
        intro A hA hw
        have h1 : A = 1 := (weight_eq_zero_iff (hS hA)).mp (Nat.eq_zero_of_le_zero hw)
        rw [h1]
        exact one_mem _
      | succ m ih =>
        intro A hA hw
        by_cases hA1 : A = 1
        · rw [hA1]; exact one_mem _
        · by_cases hprod : A ∈ starSet (S : Set _) * starSet (S : Set _)
          · rw [Set.mem_mul] at hprod
            rcases hprod with ⟨X, hX, Y, hY, rfl⟩
            rcases mem_starSet.mp hX with ⟨hXS, hX1⟩
            rcases mem_starSet.mp hY with ⟨hYS, hY1⟩
            have hltX := weight_lt_weight_mul_right (hS hXS) (hS hYS) hY1
            have hltY := weight_lt_weight_mul_left (hS hXS) (hS hYS) hX1
            exact mul_mem (ih X hXS (by omega)) (ih Y hYS (by omega))
          · exact Submonoid.subset_closure ⟨mem_starSet.mpr ⟨hA, hA1⟩, hprod⟩
    intro A hA
    exact hind (weight A) A hA le_rfl

/-- If `S` is a unipotent numerical monoid in `G`, then `G(ℕ)` is finitely generated. -/
theorem natPoints_fg_of_isUnipotentNumericalMonoid {n : ℕ}
    {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)} (hS : IsUnipotentNumericalMonoid G S) :
    (natPoints G).FG := by
  have hfg := hS.fg
  rw [Submonoid.fg_iff] at hfg ⊢
  rcases hfg with ⟨E, hE, hEfin⟩
  refine ⟨E ∪ gaps G S, ?_, hEfin.union hS.finite_gaps⟩
  apply le_antisymm
  · rw [Submonoid.closure_le]
    rintro A (hA | hA)
    · exact hS.le_natPoints (hE ▸ Submonoid.subset_closure hA)
    · exact hA.1
  · intro A hA
    by_cases hAS : A ∈ S
    · exact Submonoid.closure_mono Set.subset_union_left (hE.symm ▸ hAS)
    · exact Submonoid.subset_closure (Or.inr ⟨hA, hAS⟩)

/-- Any co-finite submonoid of a finitely generated `G(ℕ)` is automatically finitely generated. -/
theorem fg_of_finite_gaps {n : ℕ} {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hGfg : (natPoints G).FG) (hSle : S ≤ natPoints G)
    (hfin : ((natPoints G : Set (upperUnitriangularGroup (Fin n) ℤ)) \
      (S : Set (upperUnitriangularGroup (Fin n) ℤ))).Finite) : S.FG := by
  classical
  rw [Submonoid.fg_iff] at hGfg ⊢
  rcases hGfg with ⟨E, hE, hEfin⟩
  let E' : Set (upperUnitriangularGroup (Fin n) ℤ) := starSet E
  have hE'fin : E'.Finite := hEfin.subset (starSet_subset E)
  have hE'cl : Submonoid.closure E' = natPoints G := by
    rw [← hE]
    apply le_antisymm
    · exact Submonoid.closure_mono (starSet_subset E)
    · rw [Submonoid.closure_le]
      intro x hx
      by_cases hx1 : x = 1
      · rw [hx1]; exact one_mem _
      · exact Submonoid.subset_closure (mem_starSet.mpr ⟨hx, hx1⟩)
  let W : ℕ := hfin.toFinset.sup weight
  have hweight_mem : ∀ X ∈ natPoints G, W < weight X → X ∈ starSet (S : Set _) := by
    intro X hX hW
    have hXS : X ∈ S := by
      by_contra hnot
      have hgap : X ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hX, hnot⟩
      have hle : weight X ≤ W := Finset.le_sup hgap
      omega
    exact mem_starSet.mpr ⟨hXS, fun h1 ↦ by rw [h1, weight_one] at hW; omega⟩
  have hlist_weight : ∀ l : List (upperUnitriangularGroup (Fin n) ℤ),
      (∀ x ∈ l, x ∈ E') → l.length ≤ weight l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hl
      have haE : a ∈ E' := hl a (by simp)
      have haN : a ∈ natPoints G := hE'cl ▸ Submonoid.subset_closure haE
      have htN : t.prod ∈ natPoints G :=
        list_prod_mem fun x hx ↦ hE'cl ▸ Submonoid.subset_closure (hl x (by simp [hx]))
      have hlt := weight_lt_weight_mul_left (mem_natPoints.mp haN).2 (mem_natPoints.mp htN).2
        (mem_starSet.mp haE).2
      have iht := ih fun x hx ↦ hl x (by simp [hx])
      simp only [List.length_cons, List.prod_cons]
      omega
  let Sset : Set (upperUnitriangularGroup (Fin n) ℤ) := S
  let atoms := starSet Sset \ (starSet Sset * starSet Sset)
  refine ⟨atoms, closure_atoms_eq (hSle.trans fun _ h ↦ (mem_natPoints.mp h).2), ?_⟩
  have hmem_list : ∀ X ∈ Submonoid.closure E',
      ∃ l : List (upperUnitriangularGroup (Fin n) ℤ), (∀ x ∈ l, x ∈ E') ∧ l.prod = X := by
    intro X hX
    refine Submonoid.closure_induction
      (motive := fun Y _ ↦
        ∃ l : List (upperUnitriangularGroup (Fin n) ℤ), (∀ x ∈ l, x ∈ E') ∧ l.prod = Y)
      (fun x hx ↦ ⟨[x], by simp [hx], by simp⟩)
      ⟨[], by simp, by simp⟩
      (fun _ _ _ _ ⟨l1, h1, hp1⟩ ⟨l2, h2, hp2⟩ ↦
        ⟨l1 ++ l2, fun x hx ↦ by
          rcases List.mem_append.mp hx with h | h
          · exact h1 x h
          · exact h2 x h, by simp [hp1, hp2]⟩)
      hX
  have hbound : atoms ⊆ ⋃ k ∈ Finset.range (2 * (W + 1)),
      (fun v : Fin k → hE'fin.toFinset ↦
        (List.ofFn fun i ↦ (v i : upperUnitriangularGroup (Fin n) ℤ)).prod) '' Set.univ := by
    intro A hA
    have hAN : A ∈ Submonoid.closure E' := hE'cl.symm ▸ hSle (mem_starSet.mp hA.1).1
    rcases hmem_list A hAN with ⟨l, hlE, rfl⟩
    have hlen : l.length < 2 * (W + 1) := by
      by_contra hge
      push Not at hge
      let l1 := l.take (W + 1)
      let l2 := l.drop (W + 1)
      have hl1E : ∀ x ∈ l1, x ∈ E' := fun x hx ↦ hlE x (List.mem_of_mem_take hx)
      have hl2E : ∀ x ∈ l2, x ∈ E' := fun x hx ↦ hlE x (List.mem_of_mem_drop hx)
      have hl1N : l1.prod ∈ natPoints G :=
        list_prod_mem fun x hx ↦ hE'cl ▸ Submonoid.subset_closure (hl1E x hx)
      have hl2N : l2.prod ∈ natPoints G :=
        list_prod_mem fun x hx ↦ hE'cl ▸ Submonoid.subset_closure (hl2E x hx)
      have hw1 : W < weight l1.prod := by
        have h1 := hlist_weight l1 hl1E
        have hlen1 : l1.length = W + 1 := List.length_take_of_le (by omega)
        omega
      have hw2 : W < weight l2.prod := by
        have h2 := hlist_weight l2 hl2E
        have hlen2 : l2.length = l.length - (W + 1) := List.length_drop
        omega
      have hmem1 : l1.prod ∈ starSet Sset := hweight_mem l1.prod hl1N hw1
      have hmem2 : l2.prod ∈ starSet Sset := hweight_mem l2.prod hl2N hw2
      have hprodEq : l1.prod * l2.prod = l.prod := by
        rw [← List.prod_append, List.take_append_drop]
      exact hA.2 (Set.mem_mul.mpr ⟨l1.prod, hmem1, l2.prod, hmem2, hprodEq⟩)
    rw [Set.mem_iUnion₂]
    refine ⟨l.length, Finset.mem_range.mpr hlen, ?_⟩
    refine ⟨fun i ↦ ⟨l.get i, hE'fin.mem_toFinset.mpr (hlE _ (List.get_mem l i))⟩,
      Set.mem_univ _, ?_⟩
    simp
  refine (Set.Finite.biUnion (Finset.finite_toSet _) fun k _ ↦ ?_).subset hbound
  exact (Set.toFinite _).image _

/-- Every submonoid `T` sandwiched between a unipotent numerical monoid `S` and `G(ℕ)` is
itself a unipotent numerical monoid in `G`. -/
theorem isUnipotentNumericalMonoid_of_le {n : ℕ}
    {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S T : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : IsUnipotentNumericalMonoid G S) (hST : S ≤ T) (hTG : T ≤ natPoints G) :
    IsUnipotentNumericalMonoid G T := by
  have hfin : ((natPoints G : Set (upperUnitriangularGroup (Fin n) ℤ)) \
      (T : Set (upperUnitriangularGroup (Fin n) ℤ))).Finite :=
    hS.finite_gaps.subset fun A hA ↦ ⟨hA.1, fun hAS ↦ hA.2 (hST hAS)⟩
  exact ⟨hTG, hfin, fg_of_finite_gaps (natPoints_fg_of_isUnipotentNumericalMonoid hS) hTG hfin⟩

/-- If `S` is a unipotent numerical monoid in `G`, then `G(ℕ)` is a unipotent numerical monoid. -/
theorem isUnipotentNumericalMonoid_natPoints {n : ℕ}
    {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)} (hS : IsUnipotentNumericalMonoid G S) :
    IsUnipotentNumericalMonoid G (natPoints G) :=
  isUnipotentNumericalMonoid_of_le hS hS.le_natPoints le_rfl

/-- The intersection of two unipotent numerical monoids in `G` is a unipotent numerical monoid. -/
theorem isUnipotentNumericalMonoid_inf {n : ℕ}
    {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {T₁ T₂ : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (h1 : IsUnipotentNumericalMonoid G T₁) (h2 : IsUnipotentNumericalMonoid G T₂) :
    IsUnipotentNumericalMonoid G (T₁ ⊓ T₂) := by
  have hle : T₁ ⊓ T₂ ≤ natPoints G := inf_le_left.trans h1.le_natPoints
  have hfin : ((natPoints G : Set (upperUnitriangularGroup (Fin n) ℤ)) \
      ((T₁ ⊓ T₂ : Submonoid _) : Set (upperUnitriangularGroup (Fin n) ℤ))).Finite := by
    refine (h1.finite_gaps.union h2.finite_gaps).subset ?_
    rintro A ⟨hAN, hnot⟩
    by_cases hA1 : A ∈ T₁
    · exact Or.inr ⟨hAN, fun hA2 ↦ hnot ⟨hA1, hA2⟩⟩
    · exact Or.inl ⟨hAN, hA1⟩
  exact ⟨hle, hfin, fg_of_finite_gaps (natPoints_fg_of_isUnipotentNumericalMonoid h1) hle hfin⟩

/-- If a unipotent numerical monoid `S` in `G` is commutative, then all of `G(ℕ)` is commutative. -/
theorem comm_natPoints_of_comm {n : ℕ}
    {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : IsUnipotentNumericalMonoid G S)
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A) :
    ∀ A ∈ natPoints G, ∀ B ∈ natPoints G, A * B = B * A := by
  classical
  let W : ℕ := hS.finite_gaps.toFinset.sup weight + 1
  have hpow_mem : ∀ X ∈ natPoints G, X ≠ 1 → ∀ k : ℕ, W ≤ k → X ^ k ∈ S := by
    intro X hX hX1 k hk
    by_contra hnot
    have hgap : X ^ k ∈ hS.finite_gaps.toFinset :=
      hS.finite_gaps.mem_toFinset.mpr ⟨pow_mem hX k, hnot⟩
    have hle : weight (X ^ k) ≤ hS.finite_gaps.toFinset.sup weight := Finset.le_sup hgap
    have hge := pow_weight_ge (mem_natPoints.mp hX).2 hX1 k
    omega
  intro A hA B hB
  by_cases hA1 : A = 1
  · simp [hA1]
  · by_cases hB1 : B = 1
    · simp [hB1]
    · have hAW : A ^ W ∈ S := hpow_mem A hA hA1 W le_rfl
      have hAW1 : A ^ (W + 1) ∈ S := hpow_mem A hA hA1 (W + 1) (Nat.le_succ W)
      have hBW : B ^ W ∈ S := hpow_mem B hB hB1 W le_rfl
      have hBW1 : B ^ (W + 1) ∈ S := hpow_mem B hB hB1 (W + 1) (Nat.le_succ W)
      have hABW : A * B ^ W = B ^ W * A := by
        have h1 : A ^ W * (A * B ^ W) = A ^ W * (B ^ W * A) := by
          calc A ^ W * (A * B ^ W) = (A ^ W * A) * B ^ W := by rw [mul_assoc]
            _ = A ^ (W + 1) * B ^ W := by rw [← pow_succ A W]
            _ = B ^ W * A ^ (W + 1) := hcomm _ hAW1 _ hBW
            _ = (B ^ W * A ^ W) * A := by rw [pow_succ A W, mul_assoc]
            _ = (A ^ W * B ^ W) * A := by rw [hcomm _ hBW _ hAW]
            _ = A ^ W * (B ^ W * A) := by rw [mul_assoc]
        exact mul_left_cancel h1
      have hABW1 : A * B ^ (W + 1) = B ^ (W + 1) * A := by
        have h1 : A ^ W * (A * B ^ (W + 1)) = A ^ W * (B ^ (W + 1) * A) := by
          calc A ^ W * (A * B ^ (W + 1)) = (A ^ W * A) * B ^ (W + 1) := by rw [mul_assoc]
            _ = A ^ (W + 1) * B ^ (W + 1) := by rw [← pow_succ A W]
            _ = B ^ (W + 1) * A ^ (W + 1) := hcomm _ hAW1 _ hBW1
            _ = (B ^ (W + 1) * A ^ W) * A := by rw [pow_succ A W, mul_assoc]
            _ = (A ^ W * B ^ (W + 1)) * A := by rw [hcomm _ hBW1 _ hAW]
            _ = A ^ W * (B ^ (W + 1) * A) := by rw [mul_assoc]
        exact mul_left_cancel h1
      have hfinal : (A * B) * B ^ W = (B * A) * B ^ W := by
        calc (A * B) * B ^ W = A * (B * B ^ W) := by rw [mul_assoc]
          _ = A * B ^ (W + 1) := by rw [← pow_succ' B W]
          _ = B ^ (W + 1) * A := hABW1
          _ = B * (B ^ W * A) := by rw [pow_succ' B W, mul_assoc]
          _ = B * (A * B ^ W) := by rw [← hABW]
          _ = (B * A) * B ^ W := by rw [mul_assoc]
      exact mul_right_cancel hfinal

/-- A unipotent numerical monoid `S` in `G` is irreducible if it cannot be expressed as
`T₁ ⊓ T₂` for two unipotent numerical monoids `T₁, T₂` strictly containing `S`. -/
def IsIrreducible {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) : Prop :=
  IsUnipotentNumericalMonoid G S ∧
    ∀ T₁ T₂ : Submonoid (upperUnitriangularGroup (Fin n) ℤ),
      IsUnipotentNumericalMonoid G T₁ → IsUnipotentNumericalMonoid G T₂ →
      S < T₁ → S < T₂ → T₁ ⊓ T₂ ≠ S

theorem isIrreducible_def {n : ℕ} (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    IsIrreducible G S ↔
      IsUnipotentNumericalMonoid G S ∧
      ∀ T₁ T₂ : Submonoid (upperUnitriangularGroup (Fin n) ℤ),
        IsUnipotentNumericalMonoid G T₁ → IsUnipotentNumericalMonoid G T₂ →
        S < T₁ → S < T₂ → T₁ ⊓ T₂ ≠ S := by rfl

/-- The left `S`-order: `A ≤_{S,l} B ↔ A⁻¹ * B ∈ S`. -/
def leftOrder {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A B : upperUnitriangularGroup (Fin n) ℤ) : Prop :=
  A⁻¹ * B ∈ S

/-- The right `S`-order: `A ≤_{S,r} B ↔ B * A⁻¹ ∈ S`. -/
def rightOrder {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A B : upperUnitriangularGroup (Fin n) ℤ) : Prop :=
  B * A⁻¹ ∈ S

/-- The two-sided `S`-order: `A ≤_{S,t} B ↔ A⁻¹ * B ∈ S ∧ B * A⁻¹ ∈ S`. -/
def twoSidedOrder {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A B : upperUnitriangularGroup (Fin n) ℤ) : Prop :=
  A⁻¹ * B ∈ S ∧ B * A⁻¹ ∈ S

@[simp]
theorem leftOrder_iff {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {A B : upperUnitriangularGroup (Fin n) ℤ} :
    leftOrder S A B ↔ A⁻¹ * B ∈ S := Iff.rfl

@[simp]
theorem rightOrder_iff {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {A B : upperUnitriangularGroup (Fin n) ℤ} :
    rightOrder S A B ↔ B * A⁻¹ ∈ S := Iff.rfl

@[simp]
theorem twoSidedOrder_iff {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {A B : upperUnitriangularGroup (Fin n) ℤ} :
    twoSidedOrder S A B ↔ A⁻¹ * B ∈ S ∧ B * A⁻¹ ∈ S := Iff.rfl

theorem leftOrder_refl {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) : leftOrder S A A := by
  simp [leftOrder]

theorem leftOrder_trans {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {A B C : upperUnitriangularGroup (Fin n) ℤ}
    (h1 : leftOrder S A B) (h2 : leftOrder S B C) : leftOrder S A C := by
  rw [leftOrder_iff] at h1 h2 ⊢
  have hEq : A⁻¹ * C = (A⁻¹ * B) * (B⁻¹ * C) := by group
  rw [hEq]
  exact mul_mem h1 h2

theorem leftOrder_antisymm {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : S ≤ unipotentNatMonoid n) {A B : upperUnitriangularGroup (Fin n) ℤ}
    (h1 : leftOrder S A B) (h2 : leftOrder S B A) : A = B := by
  have hprod : (A⁻¹ * B) * (B⁻¹ * A) = 1 := by group
  have hEq := ((mul_eq_one_iff (hS h1) (hS h2)).mp hprod).1
  exact (inv_mul_eq_one.mp hEq)

theorem rightOrder_refl {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) : rightOrder S A A := by
  simp [rightOrder]

theorem rightOrder_trans {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {A B C : upperUnitriangularGroup (Fin n) ℤ}
    (h1 : rightOrder S A B) (h2 : rightOrder S B C) : rightOrder S A C := by
  rw [rightOrder_iff] at h1 h2 ⊢
  have hEq : C * A⁻¹ = (C * B⁻¹) * (B * A⁻¹) := by group
  rw [hEq]
  exact mul_mem h2 h1

theorem rightOrder_antisymm {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : S ≤ unipotentNatMonoid n) {A B : upperUnitriangularGroup (Fin n) ℤ}
    (h1 : rightOrder S A B) (h2 : rightOrder S B A) : A = B := by
  have hprod : (B * A⁻¹) * (A * B⁻¹) = 1 := by group
  have hEq := ((mul_eq_one_iff (hS h1) (hS h2)).mp hprod).1
  exact (mul_inv_eq_one.mp hEq).symm

theorem twoSidedOrder_refl {n : ℕ} (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) : twoSidedOrder S A A :=
  ⟨leftOrder_refl S A, rightOrder_refl S A⟩

theorem twoSidedOrder_trans {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {A B C : upperUnitriangularGroup (Fin n) ℤ}
    (h1 : twoSidedOrder S A B) (h2 : twoSidedOrder S B C) : twoSidedOrder S A C :=
  ⟨leftOrder_trans h1.1 h2.1, rightOrder_trans h1.2 h2.2⟩

theorem twoSidedOrder_antisymm {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : S ≤ unipotentNatMonoid n) {A B : upperUnitriangularGroup (Fin n) ℤ}
    (h1 : twoSidedOrder S A B) (h2 : twoSidedOrder S B A) : A = B :=
  leftOrder_antisymm hS h1.1 h2.1

theorem leftOrder_iff_exists_mul {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {A B : upperUnitriangularGroup (Fin n) ℤ} :
    leftOrder S A B ↔ ∃ C ∈ S, B = A * C := by
  constructor
  · intro h; exact ⟨A⁻¹ * B, h, by group⟩
  · rintro ⟨C, hC, rfl⟩; simpa [leftOrder] using hC

theorem rightOrder_iff_exists_mul {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    {A B : upperUnitriangularGroup (Fin n) ℤ} :
    rightOrder S A B ↔ ∃ C ∈ S, B = C * A := by
  constructor
  · intro h; exact ⟨B * A⁻¹, h, by group⟩
  · rintro ⟨C, hC, rfl⟩; simpa [rightOrder] using hC

theorem entrywiseLE_of_leftOrder {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : S ≤ unipotentNatMonoid n) {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ unipotentNatMonoid n) (h : leftOrder S A B) : entrywiseLE A B := by
  rcases leftOrder_iff_exists_mul.mp h with ⟨C, hC, rfl⟩
  exact entrywiseLE_mul_right hA (hS hC)

theorem entrywiseLE_of_rightOrder {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : S ≤ unipotentNatMonoid n) {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ unipotentNatMonoid n) (h : rightOrder S A B) : entrywiseLE A B := by
  rcases rightOrder_iff_exists_mul.mp h with ⟨C, hC, rfl⟩
  exact entrywiseLE_mul_left (hS hC) hA

theorem entrywiseLE_of_twoSidedOrder {n : ℕ} {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : S ≤ unipotentNatMonoid n) {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ unipotentNatMonoid n) (h : twoSidedOrder S A B) : entrywiseLE A B :=
  entrywiseLE_of_leftOrder hS hA h.1

end Papers.arxiv_2407_06319
