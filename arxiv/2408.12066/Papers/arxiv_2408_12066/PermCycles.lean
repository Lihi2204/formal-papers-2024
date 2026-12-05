module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Cycle.Basic

import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Basic

/-!
# Permutation Cycle Decomposition and Adjacent Inversions

Provides general permutation cycle decomposition and adjacent-inversion combinatorics extracted
for the constructive racetrack resolution in `Papers.arxiv-2408.12066`:

1. **Permutation cycle finsets (`cycleFinset`, `permCycles`)**: finite cycle partition of a
   finite type, `cycleEquivFin`, and basic orbit/periodicity identities.
2. **Transposition merge and split laws**: `permCycles_swap_mul_merge`,
   `permCycles_swap_mul_split`, `permCycles_mul_swap_merge`, and `permCycles_mul_swap_split`.
3. **Cycle sign formula**: `perm_sign_eq_prod_permCycles`.
4. **Adjacent inversions (`invCount`)**: `exists_adj_inversion` and `invCount_swap_adj`.
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv

private lemma zpow_apply_eq_pow_lt {α : Type*} (σ : Equiv.Perm α) {x : α} {d : ℕ}
    (hd : 0 < d) (hper : (σ ^ d) x = x) (n : ℤ) :
    ∃ k < d, (σ ^ n) x = (σ ^ k) x := by
  have hdZ : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hnonneg : 0 ≤ n % (d : ℤ) := Int.emod_nonneg n hdZ
  refine ⟨(n % (d : ℤ)).toNat, Int.ofNat_lt.mp
      (by rw [Int.toNat_of_nonneg hnonneg]; exact Int.emod_lt_of_pos n (by omega)), ?_⟩
  have hdiv : n = (n % (d : ℤ)) + (d : ℤ) * (n / (d : ℤ)) := by
    have := Int.emod_add_mul_ediv n (d : ℤ); omega
  conv_lhs => rw [hdiv, zpow_add, Equiv.Perm.mul_apply, zpow_mul, zpow_natCast]
  have hfix : ((σ ^ d) ^ (n / (d : ℤ))) x = x := Function.IsFixedPt.perm_zpow hper _
  rw [hfix, ← zpow_natCast, Int.toNat_of_nonneg hnonneg]

/-! ### 1. Permutation Cycle Finsets & Merge/Split Under Transpositions -/

section PermCycles

/-- Finite set of elements lying in the same cycle of `π` as `x`. -/
noncomputable def cycleFinset {α : Type*} [Fintype α] (π : Equiv.Perm α) (x : α) : Finset α :=
  let _ := Classical.propDecidable; Finset.univ.filter fun y ↦ π.SameCycle x y

/-- Definitional unfolding of `cycleFinset`. -/
theorem cycleFinset_def {α : Type*} [Fintype α] (π : Equiv.Perm α) (x : α) :
    cycleFinset π x = let _ :=
      Classical.propDecidable; Finset.univ.filter fun y ↦ π.SameCycle x y := by
  rfl

/-- Membership characterization of `cycleFinset`. -/
@[simp]
theorem mem_cycleFinset {α : Type*} [Fintype α] {π : Equiv.Perm α} {x y : α} :
    y ∈ cycleFinset π x ↔ π.SameCycle x y := by
  classical
  simp [cycleFinset_def]

/-- Every element belongs to its own `cycleFinset`. -/
theorem self_mem_cycleFinset {α : Type*} [Fintype α] (π : Equiv.Perm α) (x : α) :
    x ∈ cycleFinset π x := mem_cycleFinset.mpr (Equiv.Perm.SameCycle.refl π x)

/-- Equality characterization of `cycleFinset`. -/
theorem cycleFinset_eq_iff {α : Type*} [Fintype α] {π : Equiv.Perm α} {x y : α} :
    cycleFinset π x = cycleFinset π y ↔ π.SameCycle x y := by
  refine ⟨fun h ↦ (mem_cycleFinset.mp (h ▸ self_mem_cycleFinset π x)).symm, fun h ↦ ?_⟩
  ext z; simp only [mem_cycleFinset]; exact ⟨fun hz ↦ h.symm.trans hz, fun hz ↦ h.trans hz⟩

/-- `cycleFinset` is invariant under permutation inversion. -/
@[simp]
theorem cycleFinset_inv {α : Type*} [Fintype α] (π : Equiv.Perm α) (x : α) :
    cycleFinset π⁻¹ x = cycleFinset π x := by ext y; simp [Equiv.Perm.sameCycle_inv]

/-- `cycleFinset` is invariant under shifting the representative by `π`. -/
@[simp]
theorem cycleFinset_apply {α : Type*} [Fintype α] (π : Equiv.Perm α) (x : α) :
    cycleFinset π (π x) = cycleFinset π x :=
  cycleFinset_eq_iff.mpr (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl π x))

/-- Finite set of all cycle orbits of `π : Equiv.Perm α`. -/
noncomputable def permCycles {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    Finset (Finset α) := Finset.univ.image (cycleFinset π)

/-- Definitional unfolding of `permCycles`. -/
theorem permCycles_def {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    permCycles π = Finset.univ.image (cycleFinset π) := by rfl

/-- Membership characterization of `permCycles`. -/
@[simp]
theorem mem_permCycles {α : Type*} [Fintype α] [DecidableEq α] {π : Equiv.Perm α}
    {C : Finset α} : C ∈ permCycles π ↔ ∃ x : α, cycleFinset π x = C := by simp [permCycles_def]

/-- Every `cycleFinset π x` belongs to `permCycles π`. -/
theorem cycleFinset_mem_permCycles {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α)
    (x : α) : cycleFinset π x ∈ permCycles π := mem_permCycles.mpr ⟨x, rfl⟩

/-- `permCycles` is invariant under permutation inversion. -/
@[simp]
theorem permCycles_inv {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    permCycles π⁻¹ = permCycles π := by ext C; simp [cycleFinset_inv]

/-- Every cycle in `permCycles π` is nonempty. -/
theorem permCycles_nonempty {α : Type*} [Fintype α] [DecidableEq α] {π : Equiv.Perm α}
    {C : Finset α} (hC : C ∈ permCycles π) : C.Nonempty := by
  obtain ⟨x, rfl⟩ := mem_permCycles.mp hC; exact ⟨x, self_mem_cycleFinset π x⟩

/-- Distinct cycles in `permCycles π` are disjoint. -/
theorem permCycles_pairwiseDisjoint {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) : (permCycles π : Set (Finset α)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  obtain ⟨x₁, rfl⟩ := mem_permCycles.mp (Finset.mem_coe.mp hC₁)
  obtain ⟨x₂, rfl⟩ := mem_permCycles.mp (Finset.mem_coe.mp hC₂)
  dsimp [Function.onFun]; rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  exact hne (cycleFinset_eq_iff.mpr ((mem_cycleFinset.mp hz₁).trans (mem_cycleFinset.mp hz₂).symm))

/-- The disjoint union of all cycles in `permCycles π` covers `Finset.univ`. -/
theorem biUnion_permCycles {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    (permCycles π).biUnion id = Finset.univ := by
  ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨cycleFinset π x, cycleFinset_mem_permCycles π x, self_mem_cycleFinset π x⟩

/-- Any element `x` of a cycle `C ∈ permCycles π` generates `C` via `cycleFinset π x`. -/
theorem cycleFinset_eq_of_mem {α : Type*} [Fintype α] [DecidableEq α] {π : Equiv.Perm α}
    {C : Finset α} {x : α} (hC : C ∈ permCycles π) (hx : x ∈ C) : cycleFinset π x = C := by
  obtain ⟨y, rfl⟩ := mem_permCycles.mp hC; exact cycleFinset_eq_iff.mpr (mem_cycleFinset.mp hx).symm

/-- Cardinality of `cycleFinset π x` equals `Function.minimalPeriod π x`. -/
theorem card_cycleFinset_eq_minimalPeriod {α : Type*} [Fintype α] (π : Equiv.Perm α) (x : α) :
    (cycleFinset π x).card = Function.minimalPeriod π x := by
  rw [← Set.ncard_coe_finset]
  have hset : (cycleFinset π x : Set α) = {y | π.SameCycle x y} := by
    ext y; simp [mem_cycleFinset]
  rw [hset]; exact π.ncard_setOf_sameCycle x

/-- Every `cycleFinset π x` has cardinality at least `1`. -/
theorem one_le_card_cycleFinset {α : Type*} [Fintype α] (π : Equiv.Perm α) (x : α) :
    1 ≤ (cycleFinset π x).card := Finset.card_pos.mpr ⟨x, self_mem_cycleFinset π x⟩

/-- Permutation `π` restricts to a single cycle on `(cycleFinset π x : Set α)`. -/
theorem isCycleOn_cycleFinset {α : Type*} [Fintype α] (π : Equiv.Perm α) (x : α) :
    π.IsCycleOn (cycleFinset π x : Set α) := by
  have hset : (cycleFinset π x : Set α) = {y | π.SameCycle x y} := by
    ext y; simp [mem_cycleFinset]
  rw [hset]; exact π.isCycleOn_setOf_sameCycle x

/-- Explicit bijection `Fin (cycleFinset π x).card ≃ cycleFinset π x` sending `k` to
`⟨(π ^ k.1) x, _⟩`. -/
noncomputable def cycleEquivFin {α : Type*} [Fintype α] (π : Equiv.Perm α) (x : α) :
    Fin (cycleFinset π x).card ≃ cycleFinset π x :=
  have hcyc : π.IsCycleOn (cycleFinset π x : Set α) := isCycleOn_cycleFinset π x
  have hinj : Function.Injective (fun k : Fin (cycleFinset π x).card ↦
      (⟨(π ^ k.1) x, mem_cycleFinset.mpr ⟨(k.1 : ℤ), by simp⟩⟩ : cycleFinset π x)) :=
    fun k₁ k₂ h ↦ Fin.ext (hcyc.injOn_pow_apply (self_mem_cycleFinset π x)
      k₁.isLt k₂.isLt (congrArg Subtype.val h))
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩)

/-- Underlying value of `cycleEquivFin π x k`. -/
@[simp]
theorem coe_cycleEquivFin_apply {α : Type*} [Fintype α] (π : Equiv.Perm α) (x : α)
    (k : Fin (cycleFinset π x).card) : (cycleEquivFin π x k).1 = (π ^ k.1) x := by rfl

/-- Applying `π` to `(π ^ k.1) x` advances the exponent modulo `(cycleFinset π x).card`. -/
theorem cycle_pow_succ_mod {α : Type*} [Fintype α] (π : Equiv.Perm α) (x : α)
    (k : Fin (cycleFinset π x).card) :
    (π ^ ((k.1 + 1) % (cycleFinset π x).card)) x = π ((π ^ k.1) x) := by
  have hcyc := isCycleOn_cycleFinset π x
  have hmod : (k.1 + 1) % (cycleFinset π x).card ≡ k.1 + 1 [MOD (cycleFinset π x).card] :=
    Nat.mod_modEq _ _
  exact ((hcyc.pow_apply_eq_pow_apply (self_mem_cycleFinset π x)).mpr hmod).trans
    (by rw [pow_succ', Equiv.Perm.mul_apply])

private lemma swap_mul_pow_eq_of_ne {α : Type*} [DecidableEq α] (π : Equiv.Perm α) (a b : α)
    (s₀ m : ℕ)
    (hne : ∀ j, 0 < j → j < m → (π ^ (s₀ + j)) a ≠ a ∧ (π ^ (s₀ + j)) a ≠ b) :
    ∀ j < m, ((Equiv.swap a b * π) ^ j) ((π ^ s₀) a) = (π ^ (s₀ + j)) a := by
  intro j; induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hstep : π ((π ^ (s₀ + j)) a) = (π ^ (s₀ + (j + 1))) a := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show s₀ + j + 1 = s₀ + (j + 1) by omega]
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    change Equiv.swap a b (π ((π ^ (s₀ + j)) a)) = _
    rw [hstep]
    exact Equiv.swap_apply_of_ne_of_ne (hne (j + 1) (by omega) hj).1
      (hne (j + 1) (by omega) hj).2

private lemma cycleFinset_swap_mul_disjoint_cycle {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} {a b : α} {D : Finset α} (hD : D ∈ permCycles π)
    (ha : a ∉ D) (hb : b ∉ D) {z : α} (hz : z ∈ D) :
    cycleFinset (Equiv.swap a b * π) z = D := by
  let π' := Equiv.swap a b * π
  have hD_eq : D = cycleFinset π z := (cycleFinset_eq_of_mem hD hz).symm
  have hpow : ∀ n : ℕ, (π' ^ n) z = (π ^ n) z := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hnext : (π ^ (n + 1)) z ∈ D :=
        hD_eq ▸ mem_cycleFinset.mpr ⟨((n + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
      have hstep : π ((π ^ n) z) = (π ^ (n + 1)) z := by rw [← Equiv.Perm.mul_apply, ← pow_succ']
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change Equiv.swap a b (π ((π ^ n) z)) = _
      rw [hstep]; exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha (h ▸ hnext))
        (fun h ↦ hb (h ▸ hnext))
  have hinv_pow : ∀ n : ℕ, (π'⁻¹ ^ n) z = (π⁻¹ ^ n) z := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hcur : (π⁻¹ ^ n) z ∈ D := hD_eq ▸ mem_cycleFinset.mpr ⟨-(n : ℤ), by simp⟩
      have hswap : Equiv.swap a b ((π⁻¹ ^ n) z) = (π⁻¹ ^ n) z :=
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha (h ▸ hcur)) (fun h ↦ hb (h ▸ hcur))
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      change π⁻¹ (Equiv.swap a b ((π⁻¹ ^ n) z)) = π⁻¹ ((π⁻¹ ^ n) z); rw [hswap]
  have hzpow : ∀ k : ℤ, (π' ^ k) z = (π ^ k) z := fun k ↦ by
    cases k with
    | ofNat n => exact hpow n
    | negSucc n => simpa only [zpow_negSucc, ← inv_pow] using hinv_pow (n + 1)
  ext y; rw [mem_cycleFinset, hD_eq, mem_cycleFinset]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, (hzpow k).symm.trans hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, (hzpow k).trans hk⟩⟩

private lemma swap_mul_sameCycle_merge_aux {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) {a b : α} (hnot : ¬ π.SameCycle a b) :
    ∀ x ∈ cycleFinset π a, (Equiv.swap a b * π).SameCycle a x ∧
      (Equiv.swap a b * π).SameCycle a b := by
  let π' := Equiv.swap a b * π; let C := cycleFinset π a
  have hcyc : π.IsCycleOn (C : Set α) := isCycleOn_cycleFinset π a
  have hm_pos : 1 ≤ C.card := one_le_card_cycleFinset π a
  have hpow := swap_mul_pow_eq_of_ne π a b 0 C.card (fun j hj0 hj ↦
    ⟨by rw [zero_add, ne_eq, hcyc.pow_apply_eq (self_mem_cycleFinset π a)]
        exact Nat.not_dvd_of_pos_of_lt hj0 hj,
     fun h ↦ hnot ⟨(j : ℤ), by simpa using h⟩⟩)
  have hbridge : (π' ^ C.card) a = b := by
    have hm_eq : C.card = (C.card - 1) + 1 := by omega
    have hstep : π ((π ^ (C.card - 1)) a) = (π ^ C.card) a := by
      conv_rhs => rw [hm_eq, pow_succ', Equiv.Perm.mul_apply]
    conv_lhs => rw [hm_eq, pow_succ', Equiv.Perm.mul_apply]
    change Equiv.swap a b (π ((π' ^ (C.card - 1)) a)) = b
    have h0 := hpow (C.card - 1) (by omega)
    rw [pow_zero, Equiv.Perm.one_apply, zero_add] at h0
    rw [h0, hstep, hcyc.pow_card_apply (self_mem_cycleFinset π a), Equiv.swap_apply_left]
  intro x hx; obtain ⟨k, hk, hkx⟩ := hcyc.exists_pow_eq (self_mem_cycleFinset π a) hx
  have hk' := hpow k hk; rw [pow_zero, Equiv.Perm.one_apply, zero_add] at hk'
  exact ⟨⟨(k : ℤ), by simpa [hkx] using hk'⟩, ⟨(C.card : ℤ), by simpa using hbridge⟩⟩

/-- Merging two distinct cycles under left multiplication by a transposition `Equiv.swap a b`.
-/
theorem permCycles_swap_mul_merge {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) {a b : α} (_hab : a ≠ b) (hnot : ¬ π.SameCycle a b) :
    let C₁ := cycleFinset π a
    let C₂ := cycleFinset π b
    C₁ ∈ permCycles π ∧ C₂ ∈ permCycles π ∧ C₁ ≠ C₂ ∧
      C₁ ∪ C₂ ∉ ((permCycles π).erase C₁).erase C₂ ∧
      permCycles (Equiv.swap a b * π) = insert (C₁ ∪ C₂) (((permCycles π).erase C₁).erase C₂) ∧
      (∀ D ∈ ((permCycles π).erase C₁).erase C₂, a ∉ D ∧ b ∉ D) := by
  intro C₁ C₂; let π' := Equiv.swap a b * π
  have hC₁ := cycleFinset_mem_permCycles π a; have hC₂ := cycleFinset_mem_permCycles π b
  have hne : C₁ ≠ C₂ := fun h ↦ hnot (cycleFinset_eq_iff.mp h)
  have hrest_not : ∀ D ∈ ((permCycles π).erase C₁).erase C₂, a ∉ D ∧ b ∉ D := fun D hD ↦ by
    have hD₂ := Finset.mem_erase.mp hD; have hD₁ := Finset.mem_erase.mp hD₂.2
    have h1 := permCycles_pairwiseDisjoint π (Finset.mem_coe.mpr hD₁.2)
      (Finset.mem_coe.mpr hC₁) hD₁.1
    have h2 := permCycles_pairwiseDisjoint π (Finset.mem_coe.mpr hD₁.2)
      (Finset.mem_coe.mpr hC₂) hD₂.1
    exact ⟨fun ha ↦ (Finset.disjoint_left.mp h1 ha) (self_mem_cycleFinset π a),
      fun hb ↦ (Finset.disjoint_left.mp h2 hb) (self_mem_cycleFinset π b)⟩
  have hnotmem : C₁ ∪ C₂ ∉ ((permCycles π).erase C₁).erase C₂ := fun h ↦
    (hrest_not _ h).1 (Finset.mem_union_left C₂ (self_mem_cycleFinset π a))
  have hmerge : cycleFinset π' a = C₁ ∪ C₂ := by
    refine Finset.Subset.antisymm (fun z hz ↦ ?_) (fun x hx ↦ ?_)
    · by_contra hz_not
      let D := cycleFinset π z
      have hD_mem : D ∈ ((permCycles π).erase C₁).erase C₂ := Finset.mem_erase.mpr
        ⟨fun h ↦ hz_not (Finset.mem_union_right C₁ (h ▸ self_mem_cycleFinset π z)),
         Finset.mem_erase.mpr
          ⟨fun h ↦ hz_not (Finset.mem_union_left C₂ (h ▸ self_mem_cycleFinset π z)),
           cycleFinset_mem_permCycles π z⟩⟩
      have hDz := cycleFinset_swap_mul_disjoint_cycle (cycleFinset_mem_permCycles π z)
        (hrest_not D hD_mem).1 (hrest_not D hD_mem).2 (self_mem_cycleFinset π z)
      exact (hrest_not D hD_mem).1
        (by dsimp only [D]; rw [← hDz]; exact mem_cycleFinset.mpr (mem_cycleFinset.mp hz).symm)
    · rw [mem_cycleFinset]
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · exact (swap_mul_sameCycle_merge_aux π hnot x hx₁).1
      · have hba := swap_mul_sameCycle_merge_aux π (fun h ↦ hnot h.symm) x hx₂
        rw [Equiv.swap_comm b a] at hba; exact hba.2.symm.trans hba.1
  refine ⟨hC₁, hC₂, hne, hnotmem, ?_, hrest_not⟩
  ext D; simp only [mem_permCycles, Finset.mem_insert]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ C₁ ∪ C₂
    · left; exact (cycleFinset_eq_iff.mpr (mem_cycleFinset.mp (hmerge ▸ hx)).symm).trans hmerge
    · right
      let E := cycleFinset π x
      have hE_mem : E ∈ ((permCycles π).erase C₁).erase C₂ := Finset.mem_erase.mpr
        ⟨fun h ↦ hx (Finset.mem_union_right C₁ (h ▸ self_mem_cycleFinset π x)),
         Finset.mem_erase.mpr
          ⟨fun h ↦ hx (Finset.mem_union_left C₂ (h ▸ self_mem_cycleFinset π x)),
           cycleFinset_mem_permCycles π x⟩⟩
      rw [cycleFinset_swap_mul_disjoint_cycle (cycleFinset_mem_permCycles π x)
        (hrest_not E hE_mem).1 (hrest_not E hE_mem).2 (self_mem_cycleFinset π x)]
      exact hE_mem
  · rintro (rfl | hD)
    · exact ⟨a, hmerge⟩
    · have hE_mem := (Finset.mem_erase.mp (Finset.mem_erase.mp hD).2).2
      obtain ⟨y, hy⟩ := permCycles_nonempty hE_mem
      exact ⟨y, cycleFinset_swap_mul_disjoint_cycle hE_mem (hrest_not D hD).1 (hrest_not D hD).2 hy⟩

/-- Splitting one cycle into two under left multiplication by a transposition `Equiv.swap a b`.
-/
theorem permCycles_swap_mul_split {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) {a b : α} (hab : a ≠ b) (hcyc : π.SameCycle a b) :
    let C := cycleFinset π a
    C ∈ permCycles π ∧ ∃ K₁ K₂ : Finset α,
      K₁ ≠ K₂ ∧ K₁ ∉ (permCycles π).erase C ∧ K₂ ∉ (permCycles π).erase C ∧
      Disjoint K₁ K₂ ∧ K₁ ∪ K₂ = C ∧ a ∈ K₁ ∧ b ∈ K₂ ∧
      permCycles (Equiv.swap a b * π) = insert K₁ (insert K₂ ((permCycles π).erase C)) ∧
      (∀ D ∈ (permCycles π).erase C, a ∉ D ∧ b ∉ D) := by
  intro C; let π' := Equiv.swap a b * π
  have hC : C ∈ permCycles π := cycleFinset_mem_permCycles π a
  have hcycOn : π.IsCycleOn (C : Set α) := isCycleOn_cycleFinset π a
  obtain ⟨t, ht_lt, ht_eq⟩ :=
    hcycOn.exists_pow_eq (self_mem_cycleFinset π a) (mem_cycleFinset.mpr hcyc)
  have ht_pos : 0 < t := by
    by_contra h0; have ht0 : t = 0 := by omega
    rw [ht0, pow_zero, Equiv.Perm.one_apply] at ht_eq; exact hab ht_eq
  have hs_pos : 0 < C.card - t := by omega
  have hpow₁_raw := swap_mul_pow_eq_of_ne π a b 0 t (fun j hj0 hj ↦
    ⟨by rw [zero_add, ne_eq, hcycOn.pow_apply_eq (self_mem_cycleFinset π a)]
        exact Nat.not_dvd_of_pos_of_lt hj0 (lt_trans hj ht_lt),
     fun h ↦ by
      have hjC : j < C.card := lt_trans hj ht_lt
      have heq := hcycOn.injOn_pow_apply (self_mem_cycleFinset π a) hjC ht_lt
        (by simpa [zero_add] using h.trans ht_eq.symm)
      omega⟩)
  have hpow₁ : ∀ k < t, (π' ^ k) a = (π ^ k) a := fun k hk ↦ by
    have h := hpow₁_raw k hk; simpa [π'] using h
  have hper₁ : (π' ^ t) a = a := by
    have ht_eq' : t = (t - 1) + 1 := by omega
    have hstep : π ((π ^ (t - 1)) a) = (π ^ t) a := by
      conv_rhs => rw [ht_eq', pow_succ', Equiv.Perm.mul_apply]
    conv_lhs => rw [ht_eq', pow_succ', Equiv.Perm.mul_apply]
    change Equiv.swap a b (π ((π' ^ (t - 1)) a)) = a
    rw [hpow₁ (t - 1) (by omega), hstep, ht_eq, Equiv.swap_apply_right]
  have hpow₂_raw := swap_mul_pow_eq_of_ne π a b t (C.card - t) (fun j hj0 hj ↦
    ⟨by rw [ne_eq, hcycOn.pow_apply_eq (self_mem_cycleFinset π a)]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega),
     fun h ↦ by
      have hjC : t + j < C.card := by omega
      have heq := hcycOn.injOn_pow_apply (self_mem_cycleFinset π a) hjC ht_lt (h.trans ht_eq.symm)
      omega⟩)
  have hpow₂ : ∀ l < C.card - t, (π' ^ l) b = (π ^ (t + l)) a := fun l hl ↦ by
    simpa [π', ht_eq] using hpow₂_raw l hl
  have hper₂ : (π' ^ (C.card - t)) b = b := by
    have hs_eq : C.card - t = (C.card - t - 1) + 1 := by omega
    have hstep : π ((π ^ (t + (C.card - t - 1))) a) = (π ^ C.card) a := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show t + (C.card - t - 1) + 1 = C.card by omega]
    conv_lhs => rw [hs_eq, pow_succ', Equiv.Perm.mul_apply]
    change Equiv.swap a b (π ((π' ^ (C.card - t - 1)) b)) = b
    rw [hpow₂ (C.card - t - 1) (by omega), hstep,
      hcycOn.pow_card_apply (self_mem_cycleFinset π a), Equiv.swap_apply_left]
  let K₁ : Finset α := cycleFinset π' a; let K₂ : Finset α := cycleFinset π' b
  have hK₁_eq : K₁ = (Finset.range t).image (fun k ↦ (π ^ k) a) := by
    ext y; simp only [K₁, mem_cycleFinset, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨k, hk, hky⟩ ↦ ⟨(k : ℤ), by simpa [hky] using hpow₁ k hk⟩⟩
    obtain ⟨k, hk, hkn⟩ := zpow_apply_eq_pow_lt π' ht_pos hper₁ n
    exact ⟨k, hk, (hpow₁ k hk).symm.trans (hkn.symm.trans hn)⟩
  have hK₂_eq : K₂ = (Finset.range (C.card - t)).image (fun l ↦ (π ^ (t + l)) a) := by
    ext y; simp only [K₂, mem_cycleFinset, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨l, hl, hly⟩ ↦ ⟨(l : ℤ), by simpa [hly] using hpow₂ l hl⟩⟩
    obtain ⟨l, hl, hln⟩ := zpow_apply_eq_pow_lt π' hs_pos hper₂ n
    exact ⟨l, hl, (hpow₂ l hl).symm.trans (hln.symm.trans hn)⟩
  have hdisj : Disjoint K₁ K₂ := by
    rw [hK₁_eq, hK₂_eq, Finset.disjoint_left]; intro y hy₁ hy₂
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy₁; obtain ⟨l, hl, hkl⟩ := Finset.mem_image.mp hy₂
    have hk_t : k < t := Finset.mem_range.mp hk
    have hl_ct : l < C.card - t := Finset.mem_range.mp hl
    have hlC : t + l < C.card := by have : t < C.card := ht_lt; omega
    have heq := hcycOn.injOn_pow_apply (self_mem_cycleFinset π a)
      (lt_trans hk_t ht_lt) hlC hkl.symm
    omega
  have haK₁ : a ∈ K₁ := self_mem_cycleFinset π' a
  have hbK₂ : b ∈ K₂ := self_mem_cycleFinset π' b
  have hK₁₂_ne : K₁ ≠ K₂ := fun h ↦ (Finset.disjoint_right.mp hdisj hbK₂) (h ▸ hbK₂)
  have hunion : K₁ ∪ K₂ = C := by
    rw [hK₁_eq, hK₂_eq]; ext y; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (⟨k, _, rfl⟩ | ⟨l, _, rfl⟩)
      · exact mem_cycleFinset.mpr ⟨(k : ℤ), by simp⟩
      · exact mem_cycleFinset.mpr ⟨((t + l : ℕ) : ℤ), by norm_cast⟩
    · intro hy; obtain ⟨n, hn, rfl⟩ := hcycOn.exists_pow_eq (self_mem_cycleFinset π a) hy
      by_cases hnt : n < t
      · exact Or.inl ⟨n, hnt, rfl⟩
      · exact Or.inr ⟨n - t, by omega, by rw [Nat.add_sub_of_le (by omega)]⟩
  have hrest_not : ∀ D ∈ (permCycles π).erase C, a ∉ D ∧ b ∉ D := fun D hD ↦ by
    have hD' := Finset.mem_erase.mp hD
    have hDC := permCycles_pairwiseDisjoint π (Finset.mem_coe.mpr hD'.2)
      (Finset.mem_coe.mpr hC) hD'.1
    exact ⟨fun ha ↦ (Finset.disjoint_left.mp hDC ha) (self_mem_cycleFinset π a),
      fun hb ↦ (Finset.disjoint_left.mp hDC hb) (mem_cycleFinset.mpr hcyc)⟩
  refine ⟨hC, K₁, K₂, hK₁₂_ne, fun h ↦ (hrest_not K₁ h).1 haK₁,
    fun h ↦ (hrest_not K₂ h).2 hbK₂, hdisj, hunion, haK₁, hbK₂, ?_, hrest_not⟩
  ext D; simp only [mem_permCycles, Finset.mem_insert]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ C
    · rw [← hunion] at hx; rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · exact Or.inl (cycleFinset_eq_iff.mpr (mem_cycleFinset.mp hx₁).symm)
      · exact Or.inr (Or.inl (cycleFinset_eq_iff.mpr (mem_cycleFinset.mp hx₂).symm))
    · right; right
      let E := cycleFinset π x
      have hE_mem : E ∈ (permCycles π).erase C := Finset.mem_erase.mpr
        ⟨fun h ↦ hx (h ▸ self_mem_cycleFinset π x), cycleFinset_mem_permCycles π x⟩
      rw [cycleFinset_swap_mul_disjoint_cycle (cycleFinset_mem_permCycles π x)
        (hrest_not E hE_mem).1 (hrest_not E hE_mem).2 (self_mem_cycleFinset π x)]
      exact hE_mem
  · rintro (rfl | rfl | hD)
    · exact ⟨a, rfl⟩
    · exact ⟨b, rfl⟩
    · have hD' := (Finset.mem_erase.mp hD).2
      obtain ⟨y, hy⟩ := permCycles_nonempty hD'
      exact ⟨y, cycleFinset_swap_mul_disjoint_cycle hD' (hrest_not D hD).1 (hrest_not D hD).2 hy⟩

/-- Merging two distinct cycles under right multiplication by a transposition `Equiv.swap a b`.
-/
theorem permCycles_mul_swap_merge {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) {a b : α} (hab : a ≠ b) (hnot : ¬ π.SameCycle a b) :
    let C₁ := cycleFinset π a
    let C₂ := cycleFinset π b
    C₁ ∈ permCycles π ∧ C₂ ∈ permCycles π ∧ C₁ ≠ C₂ ∧
      C₁ ∪ C₂ ∉ ((permCycles π).erase C₁).erase C₂ ∧
      permCycles (π * Equiv.swap a b) = insert (C₁ ∪ C₂) (((permCycles π).erase C₁).erase C₂) ∧
      (∀ D ∈ ((permCycles π).erase C₁).erase C₂, a ∉ D ∧ b ∉ D) := by
  have h := permCycles_swap_mul_merge π⁻¹ hab (by rwa [Equiv.Perm.sameCycle_inv])
  have hpi : (π * Equiv.swap a b)⁻¹ = Equiv.swap a b * π⁻¹ := by rw [mul_inv_rev, Equiv.swap_inv]
  simpa only [cycleFinset_inv, permCycles_inv, ← hpi] using h

/-- Splitting one cycle into two under right multiplication by a transposition `Equiv.swap a b`.
-/
theorem permCycles_mul_swap_split {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) {a b : α} (hab : a ≠ b) (hcyc : π.SameCycle a b) :
    let C := cycleFinset π a
    C ∈ permCycles π ∧ ∃ K₁ K₂ : Finset α,
      K₁ ≠ K₂ ∧ K₁ ∉ (permCycles π).erase C ∧ K₂ ∉ (permCycles π).erase C ∧
      Disjoint K₁ K₂ ∧ K₁ ∪ K₂ = C ∧ a ∈ K₁ ∧ b ∈ K₂ ∧
      permCycles (π * Equiv.swap a b) = insert K₁ (insert K₂ ((permCycles π).erase C)) ∧
      (∀ D ∈ (permCycles π).erase C, a ∉ D ∧ b ∉ D) := by
  have h := permCycles_swap_mul_split π⁻¹ hab (Equiv.Perm.sameCycle_inv.mpr hcyc)
  have hpi : (π * Equiv.swap a b)⁻¹ = Equiv.swap a b * π⁻¹ := by rw [mul_inv_rev, Equiv.swap_inv]
  simpa only [cycleFinset_inv, permCycles_inv, ← hpi] using h

/-- Exact cycle decomposition formula for the sign of a permutation on a finite type. -/
theorem perm_sign_eq_prod_permCycles {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    (π.sign : ℤ) = ∏ C ∈ permCycles π, (-1 : ℤ) ^ (C.card + 1) := by
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    rw [Equiv.Perm.sign_one, Units.val_one, eq_comm]
    refine Finset.prod_eq_one fun C hC ↦ ?_
    obtain ⟨x, rfl⟩ := mem_permCycles.mp hC
    have hsing : cycleFinset (1 : Equiv.Perm α) x = {x} := by
      ext y; simp [Equiv.Perm.sameCycle_one, eq_comm]
    rw [hsing, Finset.card_singleton]; decide
  | swap_mul f x y hxy ih =>
    have hsign : ((Equiv.swap x y * f).sign : ℤ) = -(f.sign : ℤ) := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, Units.val_mul]; simp
    rw [hsign, ih]
    by_cases hcyc : f.SameCycle x y
    · obtain ⟨hC, K₁, K₂, hK₁₂, hK₁_not, hK₂_not, hdisj, hunion, _, _, hperm, _⟩ :=
        permCycles_swap_mul_split f hxy hcyc
      have hK₁_ins : K₁ ∉ insert K₂ ((permCycles f).erase (cycleFinset f x)) := by
        simp only [Finset.mem_insert, not_or]; exact ⟨hK₁₂, hK₁_not⟩
      have hcard : (cycleFinset f x).card = K₁.card + K₂.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      rw [hperm, Finset.prod_insert hK₁_ins, Finset.prod_insert hK₂_not,
        ← Finset.mul_prod_erase (permCycles f) (fun D ↦ (-1 : ℤ) ^ (D.card + 1)) hC, hcard]
      have hpow : (-1 : ℤ) ^ (K₁.card + 1) * (-1 : ℤ) ^ (K₂.card + 1) =
          -((-1 : ℤ) ^ (K₁.card + K₂.card + 1)) := by
        rw [pow_add, pow_add, pow_add, pow_one]; ring
      rw [← mul_assoc, hpow, neg_mul]
    · obtain ⟨hC₁, hC₂, hne, hnotmem, hperm, _⟩ := permCycles_swap_mul_merge f hxy hcyc
      let C₁ := cycleFinset f x; let C₂ := cycleFinset f y
      have hC₂_er : C₂ ∈ (permCycles f).erase C₁ := Finset.mem_erase.mpr ⟨hne.symm, hC₂⟩
      have hdisj := permCycles_pairwiseDisjoint f
        (Finset.mem_coe.mpr hC₁) (Finset.mem_coe.mpr hC₂) hne
      have hcard : (C₁ ∪ C₂).card = C₁.card + C₂.card := Finset.card_union_of_disjoint hdisj
      rw [hperm, Finset.prod_insert hnotmem, hcard]
      have hpow : (-1 : ℤ) ^ (C₁.card + C₂.card + 1) =
          -((-1 : ℤ) ^ (C₁.card + 1) * (-1 : ℤ) ^ (C₂.card + 1)) := by
        rw [pow_add, pow_add, pow_add, pow_one]; ring
      rw [hpow, neg_mul, mul_assoc,
        Finset.mul_prod_erase ((permCycles f).erase C₁)
          (fun D ↦ (-1 : ℤ) ^ (D.card + 1)) hC₂_er,
        Finset.mul_prod_erase (permCycles f) (fun D ↦ (-1 : ℤ) ^ (D.card + 1)) hC₁]

end PermCycles

/-! ### 2. Adjacent Inversions -/

section AdjacentInversions

/-- Number of inverted pairs `(i, j)` with `i < j` and `slot j < slot i`. -/
def invCount {m d : ℕ} (slot : Fin m → Fin d) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
    p.1 < p.2 ∧ slot p.2 < slot p.1).card

/-- Definitional unfolding of `invCount`. -/
theorem invCount_def {m d : ℕ} (slot : Fin m → Fin d) :
    invCount slot = ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
      p.1 < p.2 ∧ slot p.2 < slot p.1).card := by rfl

/-- Any function `Fin m → Fin d` with positive inversion count admits an adjacent inversion. -/
theorem exists_adj_inversion {m d : ℕ} (slot : Fin m → Fin d) (h : 0 < invCount slot) :
    ∃ k : Fin m, ∃ hk : k.1 + 1 < m, slot ⟨k.1 + 1, hk⟩ < slot k := by
  by_contra hno; push Not at hno
  have hmono : ∀ j : ℕ, (hj : j < m) → ∀ i : Fin m, i.1 ≤ j → slot i ≤ slot ⟨j, hj⟩ := by
    intro j; induction j with
    | zero => intro hj i hi; exact (Fin.ext (by dsimp; omega) : i = ⟨0, hj⟩) ▸ le_rfl
    | succ j ih =>
      intro hj i hi; by_cases hij : i.1 = j + 1
      · exact (Fin.ext hij : i = ⟨j + 1, hj⟩) ▸ le_rfl
      · exact le_trans (ih (by omega) i (by omega)) (hno ⟨j, by omega⟩ hj)
  have hempty : ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
      p.1 < p.2 ∧ slot p.2 < slot p.1) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun ⟨i, j⟩ _ ⟨hlt, hs⟩ ↦
      (not_lt.mpr (hmono j.1 j.isLt i (Nat.le_of_lt hlt))) hs
  rw [invCount_def, hempty, Finset.card_empty] at h; omega

/-- Swapping `k` and `k + 1` preserves strict order on all pairs `(u, v) ≠ (k, k + 1)`. -/
theorem swap_adj_lt_of_ne {m : ℕ} (k : Fin m) (hk : k.1 + 1 < m) {u v : Fin m}
    (huv : u < v) (hne : (u, v) ≠ (k, ⟨k.1 + 1, hk⟩)) :
    Equiv.swap k ⟨k.1 + 1, hk⟩ u < Equiv.swap k ⟨k.1 + 1, hk⟩ v := by
  let k' : Fin m := ⟨k.1 + 1, hk⟩
  have hk_lt : k < k' := Fin.lt_def.mpr (by dsimp [k']; omega)
  by_cases hu : u = k
  · have hvk' : v ≠ k' := fun hv ↦ hne (Prod.ext hu hv)
    have hlt : k' < v := Fin.lt_def.mpr (by
      have h1 : k.1 < v.1 := Fin.lt_def.mp (lt_of_eq_of_lt hu.symm huv)
      have h2 : v.1 ≠ k.1 + 1 := fun h ↦ hvk' (Fin.ext h); dsimp [k']; omega)
    rw [hu, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (hu ▸ huv)) hvk']
    exact hlt
  · by_cases hu' : u = k'
    · have hlt := lt_trans hk_lt (lt_of_eq_of_lt hu'.symm huv)
      rw [hu', Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (ne_of_gt hlt) (ne_of_gt (lt_of_eq_of_lt hu'.symm huv))]
      exact hlt
    · by_cases hv : v = k
      · have hlt := lt_trans (lt_of_lt_of_eq huv hv) hk_lt
        rw [Equiv.swap_apply_of_ne_of_ne hu hu', hv, Equiv.swap_apply_left]; exact hlt
      · by_cases hv' : v = k'
        · have huk : u < k := Fin.lt_def.mpr (by
            have h1 : u.1 < k.1 + 1 := Fin.lt_def.mp (lt_of_lt_of_eq huv hv')
            have h2 : u.1 ≠ k.1 := fun h ↦ hu (Fin.ext h); omega)
          rw [Equiv.swap_apply_of_ne_of_ne hu hu', hv', Equiv.swap_apply_right]; exact huk
        · rw [Equiv.swap_apply_of_ne_of_ne hu hu', Equiv.swap_apply_of_ne_of_ne hv hv']; exact huv

/-- Swapping an adjacent inversion reduces `invCount` by exactly `1`. -/
theorem invCount_swap_adj {m d : ℕ} (slot : Fin m → Fin d) (k : Fin m)
    (hk : k.1 + 1 < m) (hinv : slot ⟨k.1 + 1, hk⟩ < slot k) :
    invCount (slot ∘ Equiv.swap k ⟨k.1 + 1, hk⟩) + 1 = invCount slot := by
  let k' : Fin m := ⟨k.1 + 1, hk⟩; let τ := Equiv.swap k k'
  let S := (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
    p.1 < p.2 ∧ slot p.2 < slot p.1
  let S' := (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter fun p ↦
    p.1 < p.2 ∧ (slot ∘ τ) p.2 < (slot ∘ τ) p.1
  have hk_lt : k < k' := Fin.lt_def.mpr (by dsimp [k']; omega)
  have hmem : (k, k') ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      hk_lt, hinv⟩
  have hbij : S'.card = (S.erase (k, k')).card := by
    refine Finset.card_bij (fun p _ ↦ (τ p.1, τ p.2)) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.ext (τ.injective (Prod.ext_iff.mp h).1)
        (τ.injective (Prod.ext_iff.mp h).2)) (fun q hq ↦ ?_)
    · obtain ⟨_, hlt, hslot⟩ := Finset.mem_filter.mp hp
      have hne : p ≠ (k, k') := fun heq ↦ by
        rw [heq] at hslot
        simp only [Function.comp_apply, τ, Equiv.swap_apply_left, Equiv.swap_apply_right] at hslot
        exact lt_asymm hinv hslot
      have hτ_ne : (τ p.1, τ p.2) ≠ (k, k') := fun heq ↦ by
        have h1 : p.1 = k' := τ.injective (by simpa [τ] using (Prod.ext_iff.mp heq).1)
        have h2 : p.2 = k := τ.injective (by simpa [τ] using (Prod.ext_iff.mp heq).2)
        rw [h1, h2] at hlt; exact lt_asymm hk_lt hlt
      exact Finset.mem_erase.mpr ⟨hτ_ne, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          swap_adj_lt_of_ne k hk hlt hne, hslot⟩⟩
    · obtain ⟨hne, hqS⟩ := Finset.mem_erase.mp hq
      obtain ⟨_, hlt, hslot⟩ := Finset.mem_filter.mp hqS
      refine ⟨(τ q.1, τ q.2), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          swap_adj_lt_of_ne k hk hlt hne, ?_⟩,
        Prod.ext (Equiv.swap_apply_self _ _ _) (Equiv.swap_apply_self _ _ _)⟩
      simpa [Function.comp_apply, τ] using hslot
  rw [invCount_def, invCount_def]; change S'.card + 1 = S.card
  rw [hbij, Finset.card_erase_of_mem hmem]
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨(k, k'), hmem⟩; omega

end AdjacentInversions

end Papers.arxiv_2408_12066
