module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Chen, Jiawei He, Zhiman Wu, "Schur
   rings over free Abelian group of rank two", arXiv:2402.00383,
   https://arxiv.org/abs/2402.00383, DOI: https://doi.org/10.1016/j.jalgebra.2024.07.042.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.SchurRing.Defs
public import PaperLib.Algebra.SchurRing.BasicExt
public import PaperLib.Algebra.SchurRing.Abelian
public import PaperLib.Algebra.SchurRing.Traditional

/-!
# Schur Rings over `ℤ × ℤ`: Group Carrier and Classification Families

This module defines the free abelian group of rank two `Z2 = Multiplicative ℤ × Multiplicative ℤ`
with generators `genA` and `genB`, coordinate constructor `elem i j = genA ^ i * genB ^ j`, the
seven realized Schur ring families (types `(i)`--`(vii)`) of Theorem 1.1 of Chen--He--Wu, and the
claimed eighth partition `typeVIIIPartition n` of Theorem 1.1 `(viii)`.
-/

public section

namespace Papers.arxiv_2402_00383

open Algebra (SchurRing)
open Algebra.SchurRing

/-- The infinite cyclic group written multiplicatively (`ℤ` under multiplication). -/
abbrev Z := Multiplicative ℤ

/-- The free abelian group of rank two `𝒵 × 𝒵 = ⟨a⟩ × ⟨b⟩`. -/
abbrev Z2 := Z × Z

/-- The coordinate element `a^i b^j` in `Z2`. -/
def elem (i j : ℤ) : Z2 := (Multiplicative.ofAdd i, Multiplicative.ofAdd j)

/-- The first basis generator `a = (z, 1)` of `Z2`. -/
def genA : Z2 := elem 1 0

/-- The second basis generator `b = (1, z)` of `Z2`. -/
def genB : Z2 := elem 0 1

theorem elem_def (i j : ℤ) :
    elem i j = (Multiplicative.ofAdd i, Multiplicative.ofAdd j) := by rfl

theorem genA_def : genA = elem 1 0 := by rfl

theorem genB_def : genB = elem 0 1 := by rfl

@[simp]
theorem elem_fst (i j : ℤ) : (elem i j).1 = Multiplicative.ofAdd i := by rfl

@[simp]
theorem elem_snd (i j : ℤ) : (elem i j).2 = Multiplicative.ofAdd j := by rfl

@[simp]
theorem elem_zero_zero : elem 0 0 = (1 : Z2) := by rfl

@[simp]
theorem elem_mul (i₁ j₁ i₂ j₂ : ℤ) :
    elem i₁ j₁ * elem i₂ j₂ = elem (i₁ + i₂) (j₁ + j₂) := by
  ext <;> simp [elem_def]

@[simp]
theorem elem_inv (i j : ℤ) : (elem i j)⁻¹ = elem (-i) (-j) := by
  ext <;> simp [elem_def]

@[simp]
theorem elem_zpow (i j k : ℤ) : elem i j ^ k = elem (k * i) (k * j) := by
  ext <;> simp [elem_def]

@[simp]
theorem genA_zpow (i : ℤ) : genA ^ i = elem i 0 := by
  rw [genA_def, elem_zpow, mul_one, mul_zero]

@[simp]
theorem genB_zpow (j : ℤ) : genB ^ j = elem 0 j := by
  rw [genB_def, elem_zpow, mul_zero, mul_one]

theorem elem_eq_zpow (i j : ℤ) : genA ^ i * genB ^ j = elem i j := by
  simp

@[simp]
theorem elem_eq_iff (i₁ j₁ i₂ j₂ : ℤ) :
    elem i₁ j₁ = elem i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  simp [elem_def, Prod.ext_iff]

theorem elem_eq_one_iff (i j : ℤ) : elem i j = 1 ↔ i = 0 ∧ j = 0 := by
  simpa using elem_eq_iff i j 0 0

theorem elem_injective : Function.Injective (Function.uncurry elem) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  simp only [Function.uncurry, elem_eq_iff] at h
  exact Prod.ext h.1 h.2

theorem elem_surjective (g : Z2) : ∃ i j : ℤ, elem i j = g :=
  ⟨Multiplicative.toAdd g.1, Multiplicative.toAdd g.2, by ext <;> simp [elem_def]⟩

theorem z2_eta (g : Z2) :
    g = elem (Multiplicative.toAdd g.1) (Multiplicative.toAdd g.2) := by
  ext <;> simp [elem_def]

/-- `Z2` is torsion-free. -/
theorem z2_torsionFree (g : Z2) (hg : g ≠ 1) : ¬ IsOfFinOrder g := by
  intro hfin
  rcases isOfFinOrder_iff_pow_eq_one.mp hfin with ⟨n, hn, hpow⟩
  rcases elem_surjective g with ⟨i, j, rfl⟩
  have hz : elem i j ^ (n : ℤ) = 1 := by simpa [zpow_natCast] using hpow
  rw [elem_zpow, elem_eq_one_iff] at hz
  have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hi : i = 0 := (mul_eq_zero.mp hz.1).resolve_left hn'
  have hj : j = 0 := (mul_eq_zero.mp hz.2).resolve_left hn'
  exact hg (by simp [hi, hj])

/-- Elements of `Z2` lie in `⟨a⟩` iff their second coordinate is `0`. -/
theorem mem_zpowers_genA_iff (i j : ℤ) :
    elem i j ∈ Subgroup.zpowers genA ↔ j = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    dsimp only at hk
    rw [genA_zpow, elem_eq_iff] at hk
    exact hk.2.symm
  · rintro rfl
    exact ⟨i, genA_zpow i⟩

/-- Elements of `Z2` lie in `⟨b⟩` iff their first coordinate is `0`. -/
theorem mem_zpowers_genB_iff (i j : ℤ) :
    elem i j ∈ Subgroup.zpowers genB ↔ i = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    dsimp only at hk
    rw [genB_zpow, elem_eq_iff] at hk
    exact hk.1.symm
  · rintro rfl
    exact ⟨j, genB_zpow j⟩

/-- `⟨a^k⟩` consists of all `elem i 0` with `k ∣ i`. -/
theorem mem_zpowers_genA_zpow_iff (k i j : ℤ) :
    elem i j ∈ Subgroup.zpowers (genA ^ k) ↔ k ∣ i ∧ j = 0 := by
  constructor
  · rintro ⟨m, hm⟩
    dsimp only at hm
    rw [← zpow_mul, genA_zpow, elem_eq_iff] at hm
    exact ⟨⟨m, hm.1.symm⟩, hm.2.symm⟩
  · rintro ⟨⟨m, rfl⟩, rfl⟩
    exact ⟨m, by dsimp only; rw [← zpow_mul, genA_zpow]⟩

/-- Two Schur rings over `Z2` coincide iff they have the same basic set at every `elem i j`. -/
theorem schurRing_eq_of_forall_basicSet {F : Type*} [Field F] {A B : SchurRing F Z2}
    (h : ∀ i j : ℤ, A.basicSet (elem i j) = B.basicSet (elem i j)) : A = B := by
  apply SchurRing.ext
  ext D
  constructor
  · intro hD
    obtain ⟨g, hg⟩ := A.nonempty_of_mem D hD
    rcases elem_surjective g with ⟨i, j, rfl⟩
    have hEq : A.basicSet (elem i j) = D := A.basicSet_eq_of_mem hD hg
    rw [← hEq, h i j]
    exact B.basicSet_mem (elem i j)
  · intro hD
    obtain ⟨g, hg⟩ := B.nonempty_of_mem D hD
    rcases elem_surjective g with ⟨i, j, rfl⟩
    have hEq : B.basicSet (elem i j) = D := B.basicSet_eq_of_mem hD hg
    rw [← hEq, ← h i j]
    exact A.basicSet_mem (elem i j)

/-- The symmetric group-algebra element `a^i + a^{-i}` in `F[Z2]` (equals `2·1` when `i = 0`). -/
noncomputable def symA (F : Type*) [Semiring F] (i : ℤ) : MonoidAlgebra F Z2 :=
  MonoidAlgebra.single (elem i 0) 1 + MonoidAlgebra.single (elem (-i) 0) 1

/-- The symmetric group-algebra element `b^j + b^{-j}` in `F[Z2]` (equals `2·1` when `j = 0`). -/
noncomputable def symB (F : Type*) [Semiring F] (j : ℤ) : MonoidAlgebra F Z2 :=
  MonoidAlgebra.single (elem 0 j) 1 + MonoidAlgebra.single (elem 0 (-j)) 1

theorem symA_def (F : Type*) [Semiring F] (i : ℤ) :
    symA F i = MonoidAlgebra.single (elem i 0) 1 + MonoidAlgebra.single (elem (-i) 0) 1 := by
  rfl

theorem symB_def (F : Type*) [Semiring F] (j : ℤ) :
    symB F j = MonoidAlgebra.single (elem 0 j) 1 + MonoidAlgebra.single (elem 0 (-j)) 1 := by
  rfl

/-- If `{a^i, a^{-i}}` is an `A`-set, then `a^i + a^{-i} ∈ A` (including at `i = 0`). -/
theorem symA_mem {F : Type*} [Field F] (A : SchurRing F Z2) {i : ℤ}
    (h : A.IsASet ({elem i 0, elem (-i) 0} : Set Z2)) : symA F i ∈ A := by
  by_cases hi : i = 0
  · subst hi
    simpa [symA_def, MonoidAlgebra.one_def] using A.add_mem A.one_mem A.one_mem
  · have hne : elem i 0 ≠ elem (-i) 0 := by
      intro heq
      rw [elem_eq_iff] at heq
      omega
    have hmem : simpleQuantity F ({elem i 0, elem (-i) 0} : Finset Z2) ∈ A :=
      (A.isASet_finset_iff_simpleQuantity_mem _).mp (by simpa using h)
    have hsq : simpleQuantity F ({elem i 0, elem (-i) 0} : Finset Z2) = symA F i := by
      rw [simpleQuantity_def, Finset.sum_pair hne, symA_def]
    rwa [hsq] at hmem

/-- If `{b^j, b^{-j}}` is an `A`-set, then `b^j + b^{-j} ∈ A` (including at `j = 0`). -/
theorem symB_mem {F : Type*} [Field F] (A : SchurRing F Z2) {j : ℤ}
    (h : A.IsASet ({elem 0 j, elem 0 (-j)} : Set Z2)) : symB F j ∈ A := by
  by_cases hj : j = 0
  · subst hj
    simpa [symB_def, MonoidAlgebra.one_def] using A.add_mem A.one_mem A.one_mem
  · have hne : elem 0 j ≠ elem 0 (-j) := by
      intro heq
      rw [elem_eq_iff] at heq
      omega
    have hmem : simpleQuantity F ({elem 0 j, elem 0 (-j)} : Finset Z2) ∈ A :=
      (A.isASet_finset_iff_simpleQuantity_mem _).mp (by simpa using h)
    have hsq : simpleQuantity F ({elem 0 j, elem 0 (-j)} : Finset Z2) = symB F j := by
      rw [simpleQuantity_def, Finset.sum_pair hne, symB_def]
    rwa [hsq] at hmem

/-- In a Schur ring over `Z2` in char `0`, raising a finite `A`-set to a nonzero integer power
produces a finite `A`-set of the same cardinality. -/
theorem isASet_image_zpow_Z2 {F : Type*} [Field F] [CharZero F] (A : SchurRing F Z2)
    {m : ℤ} (hm : m ≠ 0) {S : Finset Z2} (hS : A.IsASet (S : Set Z2)) :
    A.IsASet ((S.image (fun g : Z2 ↦ g ^ m) : Finset Z2) : Set Z2) ∧
      (S.image (fun g : Z2 ↦ g ^ m)).card = S.card :=
  A.isASet_image_zpow_of_torsionFree z2_torsionFree hm hS

/-! ### Automorphisms and the Seven Realized Schur Ring Families -/

/-- The involution `φ₁ ∈ Aut(Z2)` sending `a ↦ a` and `b ↦ a^n b^{-1}` (Theorem 1.1 `(v)`). -/
def autPhi1 (n : ℤ) : MulAut Z2 where
  toFun g :=
    elem (Multiplicative.toAdd g.1 + n * Multiplicative.toAdd g.2) (-Multiplicative.toAdd g.2)
  invFun g :=
    elem (Multiplicative.toAdd g.1 + n * Multiplicative.toAdd g.2) (-Multiplicative.toAdd g.2)
  left_inv g := by
    rcases elem_surjective g with ⟨i, j, rfl⟩
    simp [elem_def]
  right_inv g := by
    rcases elem_surjective g with ⟨i, j, rfl⟩
    simp [elem_def]
  map_mul' g h := by
    rcases elem_surjective g with ⟨i₁, j₁, rfl⟩
    rcases elem_surjective h with ⟨i₂, j₂, rfl⟩
    simp only [elem_mul, elem_fst, elem_snd, toAdd_ofAdd, elem_eq_iff]
    constructor <;> ring

@[simp]
theorem autPhi1_apply (n i j : ℤ) : autPhi1 n (elem i j) = elem (n * j + i) (-j) := by
  change elem (i + n * j) (-j) = elem (n * j + i) (-j)
  rw [add_comm]

theorem autPhi1_sq (n : ℤ) : autPhi1 n * autPhi1 n = 1 := by
  apply MulEquiv.ext
  intro g
  rcases elem_surjective g with ⟨i, j, rfl⟩
  change autPhi1 n (autPhi1 n (elem i j)) = elem i j
  rw [autPhi1_apply, autPhi1_apply, elem_eq_iff]
  constructor <;> ring

/-- The subgroup `⟨φ₁⟩ ≤ Aut(Z2)` of order dividing `2`. -/
def subgroupPhi1 (n : ℤ) : Subgroup (MulAut Z2) where
  carrier := {1, autPhi1 n}
  mul_mem' := by
    rintro σ τ (rfl | rfl) (rfl | rfl)
    · left; exact mul_one 1
    · right; exact one_mul _
    · right; exact mul_one _
    · left; exact autPhi1_sq n
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro σ (rfl | rfl)
    · left; exact inv_one
    · right
      exact inv_eq_of_mul_eq_one_right (autPhi1_sq n)

theorem mem_subgroupPhi1_iff (n : ℤ) (σ : MulAut Z2) :
    σ ∈ subgroupPhi1 n ↔ σ = 1 ∨ σ = autPhi1 n := by rfl

instance instFiniteSubgroupPhi1 (n : ℤ) : Finite (subgroupPhi1 n) := by
  change Finite ({1, autPhi1 n} : Set (MulAut Z2))
  exact Set.Finite.to_subtype (Set.toFinite _)

/-- The involution `φ₂ ∈ Aut(Z2)` sending `a ↦ a^{-1}` and `b ↦ a^n b` (Theorem 1.1 `(vi)`). -/
def autPhi2 (n : ℤ) : MulAut Z2 where
  toFun g :=
    elem (n * Multiplicative.toAdd g.2 - Multiplicative.toAdd g.1) (Multiplicative.toAdd g.2)
  invFun g :=
    elem (n * Multiplicative.toAdd g.2 - Multiplicative.toAdd g.1) (Multiplicative.toAdd g.2)
  left_inv g := by
    rcases elem_surjective g with ⟨i, j, rfl⟩
    simp [elem_def]
  right_inv g := by
    rcases elem_surjective g with ⟨i, j, rfl⟩
    simp [elem_def]
  map_mul' g h := by
    rcases elem_surjective g with ⟨i₁, j₁, rfl⟩
    rcases elem_surjective h with ⟨i₂, j₂, rfl⟩
    simp only [elem_mul, elem_fst, elem_snd, toAdd_ofAdd, elem_eq_iff, and_true]
    ring

@[simp]
theorem autPhi2_apply (n i j : ℤ) : autPhi2 n (elem i j) = elem (n * j - i) j := by rfl

theorem autPhi2_sq (n : ℤ) : autPhi2 n * autPhi2 n = 1 := by
  apply MulEquiv.ext
  intro g
  rcases elem_surjective g with ⟨i, j, rfl⟩
  change autPhi2 n (autPhi2 n (elem i j)) = elem i j
  rw [autPhi2_apply, autPhi2_apply, elem_eq_iff]
  constructor
  · ring
  · rfl

/-- The subgroup `⟨φ₂⟩ ≤ Aut(Z2)` of order dividing `2`. -/
def subgroupPhi2 (n : ℤ) : Subgroup (MulAut Z2) where
  carrier := {1, autPhi2 n}
  mul_mem' := by
    rintro σ τ (rfl | rfl) (rfl | rfl)
    · left; exact mul_one 1
    · right; exact one_mul _
    · right; exact mul_one _
    · left; exact autPhi2_sq n
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro σ (rfl | rfl)
    · left; exact inv_one
    · right
      exact inv_eq_of_mul_eq_one_right (autPhi2_sq n)

theorem mem_subgroupPhi2_iff (n : ℤ) (σ : MulAut Z2) :
    σ ∈ subgroupPhi2 n ↔ σ = 1 ∨ σ = autPhi2 n := by rfl

instance instFiniteSubgroupPhi2 (n : ℤ) : Finite (subgroupPhi2 n) := by
  change Finite ({1, autPhi2 n} : Set (MulAut Z2))
  exact Set.Finite.to_subtype (Set.toFinite _)

/-- The product `φ₂ ∘ ι ∈ Aut(Z2)` sending `a^i b^j ↦ a^{i - nj} b^{-j}`. -/
private theorem autPhi2_mul_invAut_comm (n : ℤ) :
    autPhi2 n * invAut Z2 = invAut Z2 * autPhi2 n := by
  apply MulEquiv.ext
  intro g
  rcases elem_surjective g with ⟨i, j, rfl⟩
  change autPhi2 n (invAut Z2 (elem i j)) = invAut Z2 (autPhi2 n (elem i j))
  rw [invAut_apply, elem_inv, autPhi2_apply, autPhi2_apply, invAut_apply, elem_inv, elem_eq_iff]
  constructor <;> ring

theorem autPhi2_mul_invAut_apply (n i j : ℤ) :
    (autPhi2 n * invAut Z2) (elem i j) = elem (i - n * j) (-j) := by
  change autPhi2 n (invAut Z2 (elem i j)) = elem (i - n * j) (-j)
  rw [invAut_apply, elem_inv, autPhi2_apply, elem_eq_iff]
  constructor <;> ring

private theorem autPhi2_mul_invAut_sq (n : ℤ) :
    (autPhi2 n * invAut Z2) * (autPhi2 n * invAut Z2) = 1 := by
  calc (autPhi2 n * invAut Z2) * (autPhi2 n * invAut Z2)
      = autPhi2 n * (invAut Z2 * autPhi2 n) * invAut Z2 := by group
    _ = autPhi2 n * (autPhi2 n * invAut Z2) * invAut Z2 := by rw [← autPhi2_mul_invAut_comm]
    _ = (autPhi2 n * autPhi2 n) * (invAut Z2 * invAut Z2) := by group
    _ = 1 := by rw [autPhi2_sq, invAut_sq, mul_one]

/-- The Klein four-group `⟨φ₂, ι⟩ ≤ Aut(Z2)` (Theorem 1.1 `(vii)`). -/
def subgroupPhi2Inv (n : ℤ) : Subgroup (MulAut Z2) where
  carrier := {1, autPhi2 n, invAut Z2, autPhi2 n * invAut Z2}
  mul_mem' := by
    rintro σ τ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl)
    · exact Or.inl (mul_one _)
    · exact Or.inr (Or.inl (one_mul _))
    · exact Or.inr (Or.inr (Or.inl (one_mul _)))
    · exact Or.inr (Or.inr (Or.inr (one_mul _)))
    · exact Or.inr (Or.inl (mul_one _))
    · exact Or.inl (autPhi2_sq n)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · right; right; left
      rw [← mul_assoc, autPhi2_sq, one_mul]
    · exact Or.inr (Or.inr (Or.inl (mul_one _)))
    · right; right; right
      exact (autPhi2_mul_invAut_comm n).symm
    · exact Or.inl (invAut_sq Z2)
    · right; left
      rw [← mul_assoc, ← autPhi2_mul_invAut_comm, mul_assoc, invAut_sq, mul_one]
    · exact Or.inr (Or.inr (Or.inr (mul_one _)))
    · right; right; left
      rw [mul_assoc, ← autPhi2_mul_invAut_comm, ← mul_assoc, autPhi2_sq, one_mul]
    · right; left
      rw [mul_assoc, invAut_sq, mul_one]
    · exact Or.inl (autPhi2_mul_invAut_sq n)
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro σ (rfl | rfl | rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (Or.inl (inv_eq_of_mul_eq_one_right (autPhi2_sq n)))
    · exact Or.inr (Or.inr (Or.inl (inv_eq_of_mul_eq_one_right (invAut_sq Z2))))
    · exact Or.inr (Or.inr (Or.inr (inv_eq_of_mul_eq_one_right (autPhi2_mul_invAut_sq n))))

theorem mem_subgroupPhi2Inv_iff (n : ℤ) (σ : MulAut Z2) :
    σ ∈ subgroupPhi2Inv n ↔
      σ = 1 ∨ σ = autPhi2 n ∨ σ = invAut Z2 ∨ σ = autPhi2 n * invAut Z2 := by rfl

instance instFiniteSubgroupPhi2Inv (n : ℤ) : Finite (subgroupPhi2Inv n) := by
  change Finite ({1, autPhi2 n, invAut Z2, autPhi2 n * invAut Z2} : Set (MulAut Z2))
  exact Set.Finite.to_subtype (Set.toFinite _)

/-- Type `(i)` of Theorem 1.1: the discrete Schur ring `𝔽[𝒵 × 𝒵]`. -/
noncomputable def typeI (F : Type*) [Field F] : SchurRing F Z2 := SchurRing.discrete F Z2

/-- Type `(ii)` of Theorem 1.1: the symmetric Schur ring `𝔽[𝒵 × 𝒵]^±`. -/
noncomputable def typeII (F : Type*) [Field F] : SchurRing F Z2 := SchurRing.symmetric F Z2

/-- Type `(iii)` (first factor discrete): `𝔽[⟨a⟩] ⊗ 𝔽[⟨b⟩]^±`. -/
noncomputable def typeIIIa (F : Type*) [Field F] : SchurRing F Z2 :=
  (SchurRing.discrete F Z).tensorProd (SchurRing.symmetric F Z)

/-- Type `(iii)` (second factor discrete): `𝔽[⟨a⟩]^± ⊗ 𝔽[⟨b⟩]`. -/
noncomputable def typeIIIb (F : Type*) [Field F] : SchurRing F Z2 :=
  (SchurRing.symmetric F Z).tensorProd (SchurRing.discrete F Z)

/-- Type `(iv)` of Theorem 1.1: `𝔽[𝒵]^± ⊗ 𝔽[𝒵]^±`. -/
noncomputable def typeIV (F : Type*) [Field F] : SchurRing F Z2 :=
  (SchurRing.symmetric F Z).tensorProd (SchurRing.symmetric F Z)

/-- Type `(v)` of Theorem 1.1: orbit Schur ring `𝔽[Z2]^{⟨φ₁⟩}` for `n : ℤ`. -/
noncomputable def typeV (F : Type*) [Field F] (n : ℤ) : SchurRing F Z2 :=
  SchurRing.orbit F (subgroupPhi1 n)

/-- Type `(vi)` of Theorem 1.1: orbit Schur ring `𝔽[Z2]^{⟨φ₂⟩}` for `n : ℤ`. -/
noncomputable def typeVI (F : Type*) [Field F] (n : ℤ) : SchurRing F Z2 :=
  SchurRing.orbit F (subgroupPhi2 n)

/-- Type `(vii)` of Theorem 1.1: orbit Schur ring `𝔽[Z2]^{⟨φ₂, ι⟩}` for `n : ℤ`. -/
noncomputable def typeVII (F : Type*) [Field F] (n : ℤ) : SchurRing F Z2 :=
  SchurRing.orbit F (subgroupPhi2Inv n)

/-- The claimed basic set of `a^i b^j` in Theorem 1.1 `(viii)` for parameter `n : ℤ`. -/
def typeVIIIBasicSet (n i j : ℤ) : Finset Z2 :=
  if j = 0 then {elem i 0, elem (-i) 0} else {elem (n * j + i) (-j), elem i j}

/-- The claimed partition `𝒟(𝒜)` of Theorem 1.1 `(viii)` for parameter `n : ℤ`. -/
def typeVIIIPartition (n : ℤ) : Set (Finset Z2) :=
  {D | ∃ i : ℤ, D = {elem i 0, elem (-i) 0}} ∪
    {D | ∃ i j : ℤ, j ≠ 0 ∧ D = {elem (n * j + i) (-j), elem i j}}

theorem typeI_def (F : Type*) [Field F] : typeI F = SchurRing.discrete F Z2 := by rfl
theorem typeII_def (F : Type*) [Field F] : typeII F = SchurRing.symmetric F Z2 := by rfl
theorem typeIIIa_def (F : Type*) [Field F] :
    typeIIIa F = (SchurRing.discrete F Z).tensorProd (SchurRing.symmetric F Z) := by rfl
theorem typeIIIb_def (F : Type*) [Field F] :
    typeIIIb F = (SchurRing.symmetric F Z).tensorProd (SchurRing.discrete F Z) := by rfl
theorem typeIV_def (F : Type*) [Field F] :
    typeIV F = (SchurRing.symmetric F Z).tensorProd (SchurRing.symmetric F Z) := by rfl
theorem typeV_def (F : Type*) [Field F] (n : ℤ) :
    typeV F n = SchurRing.orbit F (subgroupPhi1 n) := by rfl
theorem typeVI_def (F : Type*) [Field F] (n : ℤ) :
    typeVI F n = SchurRing.orbit F (subgroupPhi2 n) := by rfl
theorem typeVII_def (F : Type*) [Field F] (n : ℤ) :
    typeVII F n = SchurRing.orbit F (subgroupPhi2Inv n) := by rfl

theorem typeVIIIPartition_def (n : ℤ) :
    typeVIIIPartition n =
      {D | ∃ i : ℤ, D = {elem i 0, elem (-i) 0}} ∪
        {D | ∃ i j : ℤ, j ≠ 0 ∧ D = {elem (n * j + i) (-j), elem i j}} := by rfl

/-! ### Explicit Basic-Set Formulas for Types `(i)`--`(vii)` -/

@[simp]
theorem typeI_basicSet (F : Type*) [Field F] (i j : ℤ) :
    (typeI F).basicSet (elem i j) = {elem i j} :=
  SchurRing.discrete_basicSet F (elem i j)

@[simp]
theorem typeII_basicSet (F : Type*) [Field F] (i j : ℤ) :
    (typeII F).basicSet (elem i j) = {elem i j, elem (-i) (-j)} := by
  rw [typeII_def, SchurRing.symmetric_basicSet, elem_inv]

@[simp]
theorem typeIIIa_basicSet (F : Type*) [Field F] (i j : ℤ) :
    (typeIIIa F).basicSet (elem i j) = {elem i j, elem i (-j)} := by
  ext x
  rcases elem_surjective x with ⟨i', j', rfl⟩
  rw [typeIIIa_def, SchurRing.tensorProd_basicSet, Finset.mem_product,
    SchurRing.discrete_basicSet, SchurRing.symmetric_basicSet]
  simp only [elem_fst, elem_snd, Finset.mem_insert, Finset.mem_singleton, elem_eq_iff,
    ← ofAdd_neg, EmbeddingLike.apply_eq_iff_eq]
  tauto

@[simp]
theorem typeIIIb_basicSet (F : Type*) [Field F] (i j : ℤ) :
    (typeIIIb F).basicSet (elem i j) = {elem i j, elem (-i) j} := by
  ext x
  rcases elem_surjective x with ⟨i', j', rfl⟩
  rw [typeIIIb_def, SchurRing.tensorProd_basicSet, Finset.mem_product,
    SchurRing.symmetric_basicSet, SchurRing.discrete_basicSet]
  simp only [elem_fst, elem_snd, Finset.mem_insert, Finset.mem_singleton, elem_eq_iff,
    ← ofAdd_neg, EmbeddingLike.apply_eq_iff_eq]
  tauto

@[simp]
theorem typeIV_basicSet (F : Type*) [Field F] (i j : ℤ) :
    (typeIV F).basicSet (elem i j) =
      {elem i j, elem i (-j), elem (-i) j, elem (-i) (-j)} := by
  ext x
  rcases elem_surjective x with ⟨i', j', rfl⟩
  rw [typeIV_def, SchurRing.tensorProd_basicSet, Finset.mem_product,
    SchurRing.symmetric_basicSet, SchurRing.symmetric_basicSet]
  simp only [elem_fst, elem_snd, Finset.mem_insert, Finset.mem_singleton, elem_eq_iff,
    ← ofAdd_neg, EmbeddingLike.apply_eq_iff_eq]
  tauto

@[simp]
theorem typeV_basicSet (F : Type*) [Field F] (n i j : ℤ) :
    (typeV F n).basicSet (elem i j) = {elem (n * j + i) (-j), elem i j} := by
  ext x
  rw [typeV_def, SchurRing.mem_orbit_basicSet_iff]
  simp only [mem_subgroupPhi1_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨σ, rfl | rfl, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl (autPhi1_apply n i j)
  · rintro (rfl | rfl)
    · exact ⟨autPhi1 n, Or.inr rfl, autPhi1_apply n i j⟩
    · exact ⟨1, Or.inl rfl, rfl⟩

@[simp]
theorem typeVI_basicSet (F : Type*) [Field F] (n i j : ℤ) :
    (typeVI F n).basicSet (elem i j) = {elem (n * j - i) j, elem i j} := by
  ext x
  rw [typeVI_def, SchurRing.mem_orbit_basicSet_iff]
  simp only [mem_subgroupPhi2_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨σ, rfl | rfl, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl (autPhi2_apply n i j)
  · rintro (rfl | rfl)
    · exact ⟨autPhi2 n, Or.inr rfl, autPhi2_apply n i j⟩
    · exact ⟨1, Or.inl rfl, rfl⟩

@[simp]
theorem typeVII_basicSet (F : Type*) [Field F] (n i j : ℤ) :
    (typeVII F n).basicSet (elem i j) =
      {elem i j, elem (n * j - i) j, elem (-i) (-j), elem (i - n * j) (-j)} := by
  ext x
  rw [typeVII_def, SchurRing.mem_orbit_basicSet_iff]
  simp only [mem_subgroupPhi2Inv_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨σ, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (autPhi2_apply n i j))
    · exact Or.inr (Or.inr (Or.inl (by simp [invAut_apply])))
    · exact Or.inr (Or.inr (Or.inr (autPhi2_mul_invAut_apply n i j)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, Or.inl rfl, rfl⟩
    · exact ⟨autPhi2 n, Or.inr (Or.inl rfl), autPhi2_apply n i j⟩
    · exact ⟨invAut Z2, Or.inr (Or.inr (Or.inl rfl)), by simp [invAut_apply]⟩
    · exact ⟨autPhi2 n * invAut Z2, Or.inr (Or.inr (Or.inr rfl)),
        autPhi2_mul_invAut_apply n i j⟩

/-! ### Traditionality and `⟨a⟩`-Subgroup Property for Types `(i)`--`(vii)` -/

theorem typeI_isTraditional (F : Type*) [Field F] : (typeI F).IsTraditional :=
  SchurRing.isTraditional_discrete F Z2

theorem typeII_isTraditional (F : Type*) [Field F] : (typeII F).IsTraditional :=
  SchurRing.isTraditional_symmetric F Z2

theorem typeIIIa_isTraditional (F : Type*) [Field F] : (typeIIIa F).IsTraditional :=
  SchurRing.isTraditional_tensorProd _ _

theorem typeIIIb_isTraditional (F : Type*) [Field F] : (typeIIIb F).IsTraditional :=
  SchurRing.isTraditional_tensorProd _ _

theorem typeIV_isTraditional (F : Type*) [Field F] : (typeIV F).IsTraditional :=
  SchurRing.isTraditional_tensorProd _ _

theorem typeV_isTraditional (F : Type*) [Field F] (n : ℤ) : (typeV F n).IsTraditional :=
  SchurRing.isTraditional_orbit F (subgroupPhi1 n)

theorem typeVI_isTraditional (F : Type*) [Field F] (n : ℤ) : (typeVI F n).IsTraditional :=
  SchurRing.isTraditional_orbit F (subgroupPhi2 n)

theorem typeVII_isTraditional (F : Type*) [Field F] (n : ℤ) : (typeVII F n).IsTraditional :=
  SchurRing.isTraditional_orbit F (subgroupPhi2Inv n)

theorem typeI_isASubgroup_genA (F : Type*) [Field F] :
    (typeI F).IsASubgroup (Subgroup.zpowers genA) := by
  rw [isASubgroup_def, isASet_def]
  intro g hg x hx
  rcases elem_surjective g with ⟨i, j, rfl⟩
  rw [SetLike.mem_coe, mem_zpowers_genA_iff] at hg
  subst hg
  rw [Finset.mem_coe, typeI_basicSet, Finset.mem_singleton] at hx
  subst hx
  exact (mem_zpowers_genA_iff i 0).mpr rfl

theorem typeII_isASubgroup_genA (F : Type*) [Field F] :
    (typeII F).IsASubgroup (Subgroup.zpowers genA) := by
  rw [isASubgroup_def, isASet_def]
  intro g hg x hx
  rcases elem_surjective g with ⟨i, j, rfl⟩
  rw [SetLike.mem_coe, mem_zpowers_genA_iff] at hg
  subst hg
  rw [Finset.mem_coe, typeII_basicSet, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact (mem_zpowers_genA_iff i 0).mpr rfl
  · exact (mem_zpowers_genA_iff (-i) (-0)).mpr (by simp)

theorem typeIIIa_isASubgroup_genA (F : Type*) [Field F] :
    (typeIIIa F).IsASubgroup (Subgroup.zpowers genA) := by
  rw [isASubgroup_def, isASet_def]
  intro g hg x hx
  rcases elem_surjective g with ⟨i, j, rfl⟩
  rw [SetLike.mem_coe, mem_zpowers_genA_iff] at hg
  subst hg
  rw [Finset.mem_coe, typeIIIa_basicSet, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact (mem_zpowers_genA_iff i 0).mpr rfl
  · exact (mem_zpowers_genA_iff i (-0)).mpr (by simp)

theorem typeIIIb_isASubgroup_genA (F : Type*) [Field F] :
    (typeIIIb F).IsASubgroup (Subgroup.zpowers genA) := by
  rw [isASubgroup_def, isASet_def]
  intro g hg x hx
  rcases elem_surjective g with ⟨i, j, rfl⟩
  rw [SetLike.mem_coe, mem_zpowers_genA_iff] at hg
  subst hg
  rw [Finset.mem_coe, typeIIIb_basicSet, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact (mem_zpowers_genA_iff i 0).mpr rfl
  · exact (mem_zpowers_genA_iff (-i) 0).mpr rfl

theorem typeIV_isASubgroup_genA (F : Type*) [Field F] :
    (typeIV F).IsASubgroup (Subgroup.zpowers genA) := by
  rw [isASubgroup_def, isASet_def]
  intro g hg x hx
  rcases elem_surjective g with ⟨i, j, rfl⟩
  rw [SetLike.mem_coe, mem_zpowers_genA_iff] at hg
  subst hg
  rw [Finset.mem_coe, typeIV_basicSet] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton, neg_zero] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact (mem_zpowers_genA_iff _ 0).mpr rfl

theorem typeV_isASubgroup_genA (F : Type*) [Field F] (n : ℤ) :
    (typeV F n).IsASubgroup (Subgroup.zpowers genA) := by
  rw [isASubgroup_def, isASet_def]
  intro g hg x hx
  rcases elem_surjective g with ⟨i, j, rfl⟩
  rw [SetLike.mem_coe, mem_zpowers_genA_iff] at hg
  subst hg
  rw [Finset.mem_coe, typeV_basicSet] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton, mul_zero, zero_add, neg_zero] at hx
  rcases hx with rfl | rfl <;> exact (mem_zpowers_genA_iff _ 0).mpr rfl

theorem typeVI_isASubgroup_genA (F : Type*) [Field F] (n : ℤ) :
    (typeVI F n).IsASubgroup (Subgroup.zpowers genA) := by
  rw [isASubgroup_def, isASet_def]
  intro g hg x hx
  rcases elem_surjective g with ⟨i, j, rfl⟩
  rw [SetLike.mem_coe, mem_zpowers_genA_iff] at hg
  subst hg
  rw [Finset.mem_coe, typeVI_basicSet] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton, mul_zero, zero_sub] at hx
  rcases hx with rfl | rfl <;> exact (mem_zpowers_genA_iff _ 0).mpr rfl

theorem typeVII_isASubgroup_genA (F : Type*) [Field F] (n : ℤ) :
    (typeVII F n).IsASubgroup (Subgroup.zpowers genA) := by
  rw [isASubgroup_def, isASet_def]
  intro g hg x hx
  rcases elem_surjective g with ⟨i, j, rfl⟩
  rw [SetLike.mem_coe, mem_zpowers_genA_iff] at hg
  subst hg
  rw [Finset.mem_coe, typeVII_basicSet] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton, mul_zero, zero_sub, sub_zero, neg_zero] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact (mem_zpowers_genA_iff _ 0).mpr rfl

end Papers.arxiv_2402_00383
