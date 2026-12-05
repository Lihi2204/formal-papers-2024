module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abror Khudoyberdiyev, Doston Jumaniyozov,
   "Local derivations and automorphisms of nilpotent Lie algebras", arXiv:2405.04209,
   https://arxiv.org/abs/2405.04209. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.LocalMaps
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Nonassociative Algebra Local-Rigidity Examples

Formalization of the nonassociative nilpotent algebra rigidity examples from Sections 3 and 4 of
Khudoyberdiyev and Jumaniyozov (`arXiv:2405.04209`), showing that local derivations and local
automorphisms coincide with global derivations and global automorphisms on concrete one-generated
and two-generated nilpotent nonassociative algebras:

1. **One-generated `n`-dimensional nilpotent algebra (`OneGenNilpotentAlg K n`, `n ≥ 3`)**:
   - Carrier `OneGenNilpotentAlg K n` wrapping `Fin n → K` with multiplication `eᵢ * eᵢ = e_{i+1}`
     for `0 ≤ i < n - 1` and all other basis products zero, carrying `NonUnitalNonAssocRing`,
     `Module K`, `SMulCommClass K`, and `IsScalarTower K`.
   - Complete classification of derivations (`oneGenDeriv`,
     `eq_oneGenDeriv_of_mem_derivationLieAlgebra`) and absence of proper local derivations
     (`not_isProperLocalDerivation_oneGenNilpotentAlg`, specialized to `ℂ`).
   - Complete classification of automorphisms (`oneGenAut`,
     `eq_oneGenAut_of_nonUnitalAlgEquiv`) and absence of proper local automorphisms
     (`not_isProperLocalAutomorphism_oneGenNilpotentAlg`, specialized to `ℂ`).
2. **Two-generated `6`-dimensional commutative nilpotent algebra (`TwoGenCommSixAlg K`)**:
   - Carrier `TwoGenCommSixAlg K` wrapping `Fin 6 → K` with commutative multiplication
     `e₀ * e₁ = e₂`, `e₀ * e₂ = e₃`, `e₀ * e₃ = e₄`, `e₁ * e₂ = e₄`, `e₁ * e₃ = e₅`
     (in zero-based indices corresponding to `e₁, ..., e₆`), carrying
     `NonUnitalNonAssocCommRing`, `Module K`, `SMulCommClass K`, and `IsScalarTower K`.
   - Complete classification of derivations (`twoGenCommSixDeriv`,
     `eq_twoGenCommSixDeriv_of_mem_derivationLieAlgebra`) and absence of proper local derivations
     (`not_isProperLocalDerivation_twoGenCommSixAlg`, specialized to `ℂ`).

## Main declarations

- `Papers.arxiv_2405_04209.OneGenNilpotentAlg`, `Papers.arxiv_2405_04209.oneGenBasis`
- `Papers.arxiv_2405_04209.oneGenDeriv`,
  `Papers.arxiv_2405_04209.eq_oneGenDeriv_of_mem_derivationLieAlgebra`,
  `Papers.arxiv_2405_04209.not_isProperLocalDerivation_oneGenNilpotentAlg`,
  `Papers.arxiv_2405_04209.not_isProperLocalDerivation_oneGenNilpotentAlg_complex`
- `Papers.arxiv_2405_04209.oneGenAut`,
  `Papers.arxiv_2405_04209.eq_oneGenAut_of_nonUnitalAlgEquiv`,
  `Papers.arxiv_2405_04209.not_isProperLocalAutomorphism_oneGenNilpotentAlg`,
  `Papers.arxiv_2405_04209.not_isProperLocalAutomorphism_oneGenNilpotentAlg_complex`
- `Papers.arxiv_2405_04209.TwoGenCommSixAlg`, `Papers.arxiv_2405_04209.twoGenBasis`
- `Papers.arxiv_2405_04209.twoGenCommSixDeriv`,
  `Papers.arxiv_2405_04209.eq_twoGenCommSixDeriv_of_mem_derivationLieAlgebra`,
  `Papers.arxiv_2405_04209.not_isProperLocalDerivation_twoGenCommSixAlg`,
  `Papers.arxiv_2405_04209.not_isProperLocalDerivation_twoGenCommSixAlg_complex`

## Source correspondence

- `On_Local_Derivations_of_Nilpotent_Li_2024.tex`:
  - Section 3, Example 3.10 (multiplication table eq. (3.4), TeX label `1gen`, lines 828–866) —
    `OneGenNilpotentAlg`, `oneGenDeriv`, `eq_oneGenDeriv_of_mem_derivationLieAlgebra`,
    `not_isProperLocalDerivation_oneGenNilpotentAlg`,
    `not_isProperLocalDerivation_oneGenNilpotentAlg_complex`
  - Section 3, Example 3.11 (lines 869–919) — `TwoGenCommSixAlg`, `twoGenCommSixDeriv`,
    `eq_twoGenCommSixDeriv_of_mem_derivationLieAlgebra`,
    `not_isProperLocalDerivation_twoGenCommSixAlg`,
    `not_isProperLocalDerivation_twoGenCommSixAlg_complex`
  - Section 4, Example 4.7 (lines 1131–1156) — `oneGenAut`,
    `eq_oneGenAut_of_nonUnitalAlgEquiv`,
    `not_isProperLocalAutomorphism_oneGenNilpotentAlg`,
    `not_isProperLocalAutomorphism_oneGenNilpotentAlg_complex`
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2405_04209

/-! ### 1. One-generated `n`-dimensional nilpotent algebra -/

section OneGenAlgebra

/-- Carrier of the `n`-dimensional one-generated nilpotent nonassociative `K`-algebra with basis
`e₀, ..., e_{n-1}` and multiplication `eᵢ * eᵢ = e_{i+1}` for `0 ≤ i < n - 1`. -/
@[ext]
structure OneGenNilpotentAlg (K : Type*) (n : ℕ) where
  /-- Coordinate vector in the standard basis `e₀, ..., e_{n-1}`. -/
  toFun : Fin n → K

namespace OneGenNilpotentAlg

instance instZero {K : Type*} [Zero K] {n : ℕ} : Zero (OneGenNilpotentAlg K n) where
  zero := ⟨0⟩

instance instAdd {K : Type*} [Add K] {n : ℕ} : Add (OneGenNilpotentAlg K n) where
  add x y := ⟨fun k ↦ x.toFun k + y.toFun k⟩

instance instNeg {K : Type*} [Neg K] {n : ℕ} : Neg (OneGenNilpotentAlg K n) where
  neg x := ⟨fun k ↦ -x.toFun k⟩

instance instSub {K : Type*} [Sub K] {n : ℕ} : Sub (OneGenNilpotentAlg K n) where
  sub x y := ⟨fun k ↦ x.toFun k - y.toFun k⟩

instance instSMul {R K : Type*} [SMul R K] {n : ℕ} : SMul R (OneGenNilpotentAlg K n) where
  smul r x := ⟨fun k ↦ r • x.toFun k⟩

instance instMul {K : Type*} [Mul K] [Zero K] {n : ℕ} : Mul (OneGenNilpotentAlg K n) where
  mul x y :=
    ⟨fun k ↦ if h : ∃ i : Fin n, i.1 + 1 = k.1 then
      x.toFun ⟨k.1 - 1, by omega⟩ * y.toFun ⟨k.1 - 1, by omega⟩ else 0⟩

@[simp]
theorem toFun_zero {K : Type*} [Zero K] {n : ℕ} (k : Fin n) :
    (0 : OneGenNilpotentAlg K n).toFun k = 0 := rfl

@[simp]
theorem toFun_add {K : Type*} [Add K] {n : ℕ} (x y : OneGenNilpotentAlg K n) (k : Fin n) :
    (x + y).toFun k = x.toFun k + y.toFun k := rfl

@[simp]
theorem toFun_neg {K : Type*} [Neg K] {n : ℕ} (x : OneGenNilpotentAlg K n) (k : Fin n) :
    (-x).toFun k = -x.toFun k := rfl

@[simp]
theorem toFun_sub {K : Type*} [Sub K] {n : ℕ} (x y : OneGenNilpotentAlg K n) (k : Fin n) :
    (x - y).toFun k = x.toFun k - y.toFun k := rfl

@[simp]
theorem toFun_smul {R K : Type*} [SMul R K] {n : ℕ} (r : R) (x : OneGenNilpotentAlg K n)
    (k : Fin n) : (r • x).toFun k = r • x.toFun k := rfl

theorem toFun_mul {K : Type*} [Mul K] [Zero K] {n : ℕ} (x y : OneGenNilpotentAlg K n)
    (k : Fin n) :
    (x * y).toFun k = if h : ∃ i : Fin n, i.1 + 1 = k.1 then
      x.toFun ⟨k.1 - 1, by omega⟩ * y.toFun ⟨k.1 - 1, by omega⟩ else 0 := rfl

@[simp]
theorem toFun_mul_zero {K : Type*} [Mul K] [Zero K] {n : ℕ} (hn : 0 < n)
    (x y : OneGenNilpotentAlg K n) : (x * y).toFun ⟨0, hn⟩ = 0 := by
  simp [toFun_mul]

@[simp]
theorem toFun_mul_succ {K : Type*} [Mul K] [Zero K] {n : ℕ} (x y : OneGenNilpotentAlg K n)
    (i : Fin n) (hi : i.1 + 1 < n) :
    (x * y).toFun ⟨i.1 + 1, hi⟩ = x.toFun i * y.toFun i := by
  rw [toFun_mul, dite_eq_left ⟨i, rfl⟩]
  congr 1

instance instAddCommMonoid {K : Type*} [AddCommMonoid K] {n : ℕ} :
    AddCommMonoid (OneGenNilpotentAlg K n) where
  add_assoc x y z := by ext k; exact add_assoc _ _ _
  zero_add x := by ext k; exact zero_add _
  add_zero x := by ext k; exact add_zero _
  nsmul := nsmulRec
  add_comm x y := by ext k; exact add_comm _ _

instance instAddCommGroup {K : Type*} [AddCommGroup K] {n : ℕ} :
    AddCommGroup (OneGenNilpotentAlg K n) where
  zsmul := zsmulRec
  neg_add_cancel x := by ext k; exact neg_add_cancel _
  sub_eq_add_neg x y := by ext k; exact sub_eq_add_neg _ _

instance instModule {R K : Type*} [Semiring R] [AddCommMonoid K] [Module R K] {n : ℕ} :
    Module R (OneGenNilpotentAlg K n) where
  one_smul x := by ext k; exact one_smul _ _
  mul_smul r s x := by ext k; exact mul_smul _ _ _
  smul_zero r := by ext k; exact smul_zero r
  smul_add r x y := by ext k; exact smul_add _ _ _
  add_smul r s x := by ext k; exact add_smul _ _ _
  zero_smul x := by ext k; exact zero_smul R _

instance instNonUnitalNonAssocRing {K : Type*} [NonUnitalNonAssocRing K] {n : ℕ} :
    NonUnitalNonAssocRing (OneGenNilpotentAlg K n) where
  left_distrib x y z := by
    ext k; simp only [toFun_mul, toFun_add]; split_ifs
    · exact mul_add _ _ _
    · exact (add_zero 0).symm
  right_distrib x y z := by
    ext k; simp only [toFun_mul, toFun_add]; split_ifs
    · exact add_mul _ _ _
    · exact (add_zero 0).symm
  zero_mul x := by ext k; simp [toFun_mul]
  mul_zero x := by ext k; simp [toFun_mul]

instance instSMulCommClass {R K : Type*} [Mul K] [Zero K] [SMulZeroClass R K]
    [SMulCommClass R K K] {n : ℕ} :
    SMulCommClass R (OneGenNilpotentAlg K n) (OneGenNilpotentAlg K n) where
  smul_comm r x y := by
    ext k
    change r • (x * y).toFun k = (x * (r • y)).toFun k
    simp only [toFun_smul, toFun_mul]
    split_ifs
    · exact (mul_smul_comm r (x.toFun _) (y.toFun _)).symm
    · exact smul_zero r

instance instIsScalarTower {R K : Type*} [Mul K] [Zero K] [SMulZeroClass R K]
    [IsScalarTower R K K] {n : ℕ} :
    IsScalarTower R (OneGenNilpotentAlg K n) (OneGenNilpotentAlg K n) where
  smul_assoc r x y := by
    ext k
    change ((r • x) * y).toFun k = r • (x * y).toFun k
    simp only [toFun_smul, toFun_mul]
    split_ifs
    · exact smul_mul_assoc r (x.toFun _) (y.toFun _)
    · exact (smul_zero r).symm

end OneGenNilpotentAlg

/-- Standard basis vector `eᵢ` of `OneGenNilpotentAlg K n`. -/
def oneGenBasis (K : Type*) [Zero K] [One K] {n : ℕ} (i : Fin n) : OneGenNilpotentAlg K n :=
  ⟨Pi.single i 1⟩

/-- Function-level unfolding of `oneGenBasis`. -/
theorem oneGenBasis_def (K : Type*) [Zero K] [One K] {n : ℕ} :
    (oneGenBasis K : Fin n → OneGenNilpotentAlg K n) = fun i ↦ ⟨Pi.single i 1⟩ := (rfl)

@[simp]
theorem oneGenBasis_toFun (K : Type*) [Zero K] [One K] {n : ℕ} (i k : Fin n) :
    (oneGenBasis K i).toFun k = if k = i then 1 else 0 := by
  simp [oneGenBasis, Pi.single_apply]

theorem oneGenBasis_mul_self (K : Type*) [Semiring K] {n : ℕ} (i : Fin n) (hi : i.1 + 1 < n) :
    oneGenBasis K i * oneGenBasis K i = oneGenBasis K ⟨i.1 + 1, hi⟩ := by
  ext k
  rw [OneGenNilpotentAlg.toFun_mul]
  simp only [oneGenBasis_toFun, Fin.ext_iff]
  split_ifs <;> simp_all; omega

theorem oneGenBasis_mul_eq_zero_of_ne (K : Type*) [Semiring K] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    oneGenBasis K i * oneGenBasis K j = 0 := by
  ext k
  rw [OneGenNilpotentAlg.toFun_mul, OneGenNilpotentAlg.toFun_zero]
  split_ifs with h
  · simp only [oneGenBasis_toFun, mul_ite, mul_one, mul_zero]
    split_ifs with h₁ h₂
    · exact absurd (h₁.symm.trans h₂) hij.symm
    · rfl
    · rfl
  · rfl

private lemma oneGen_toFun_sum {K : Type*} [AddCommMonoid K] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → OneGenNilpotentAlg K n) (k : Fin n) :
    (∑ i ∈ s, f i).toFun k = ∑ i ∈ s, (f i).toFun k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, OneGenNilpotentAlg.toFun_add, ih]

theorem eq_sum_oneGenBasis {K : Type*} [Semiring K] {n : ℕ} (x : OneGenNilpotentAlg K n) :
    x = ∑ i : Fin n, x.toFun i • oneGenBasis K i := by
  ext k
  rw [oneGen_toFun_sum]
  simp [smul_eq_mul]

/-! ### 2. Derivations and local derivation rigidity of `OneGenNilpotentAlg K n` -/

section OneGenDerivations

/-- Underlying `K`-linear endomorphism of the 2-parameter derivation family on
`OneGenNilpotentAlg K n`, acting on basis vectors by `e₀ ↦ α • e₀ + β • e_{n-1}` and
`eᵢ ↦ (2 ^ i * α) • eᵢ` for `1 ≤ i < n`. -/
def oneGenDerivMap {K : Type*} [CommRing K] {n : ℕ} (α β : K) :
    OneGenNilpotentAlg K n →ₗ[K] OneGenNilpotentAlg K n where
  toFun x :=
    ⟨fun k ↦ if k.1 = 0 then α * x.toFun k
      else if k.1 = n - 1 then
        (2 : K) ^ (n - 1) * α * x.toFun k + β * x.toFun ⟨0, Nat.zero_lt_of_lt k.2⟩
      else (2 : K) ^ k.1 * α * x.toFun k⟩
  map_add' x y := by ext k; simp only [OneGenNilpotentAlg.toFun_add]; split_ifs <;> ring
  map_smul' c x := by
    ext k; simp only [OneGenNilpotentAlg.toFun_smul, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

@[simp]
theorem oneGenDerivMap_toFun {K : Type*} [CommRing K] {n : ℕ} (α β : K)
    (x : OneGenNilpotentAlg K n) (k : Fin n) :
    (oneGenDerivMap α β x).toFun k =
      if k.1 = 0 then α * x.toFun k
      else if k.1 = n - 1 then
        (2 : K) ^ (n - 1) * α * x.toFun k + β * x.toFun ⟨0, Nat.zero_lt_of_lt k.2⟩
      else (2 : K) ^ k.1 * α * x.toFun k := (rfl)

theorem oneGenDerivMap_basis_zero {K : Type*} [CommRing K] {n : ℕ} (hn : 3 ≤ n) (α β : K) :
    oneGenDerivMap α β (oneGenBasis K (⟨0, by omega⟩ : Fin n)) =
      α • oneGenBasis K (⟨0, by omega⟩ : Fin n) +
        β • oneGenBasis K (⟨n - 1, by omega⟩ : Fin n) := by
  ext k
  simp only [oneGenDerivMap_toFun, oneGenBasis_toFun, OneGenNilpotentAlg.toFun_add,
    OneGenNilpotentAlg.toFun_smul, smul_eq_mul, Fin.ext_iff]
  split_ifs <;> simp_all; omega

theorem oneGenDerivMap_basis_pos {K : Type*} [CommRing K] {n : ℕ} (α β : K)
    (i : Fin n) (hi : 1 ≤ i.1) :
    oneGenDerivMap α β (oneGenBasis K i) = ((2 : K) ^ i.1 * α) • oneGenBasis K i := by
  ext k
  simp only [oneGenDerivMap_toFun, oneGenBasis_toFun, OneGenNilpotentAlg.toFun_smul,
    smul_eq_mul, Fin.ext_iff]
  split_ifs <;> simp_all; omega

private theorem oneGenDerivMap_leibniz {K : Type*} [CommRing K] {n : ℕ} (hn : 3 ≤ n) (α β : K)
    (x y : OneGenNilpotentAlg K n) :
    oneGenDerivMap α β (x * y) = oneGenDerivMap α β x * y + x * oneGenDerivMap α β y := by
  ext k
  simp only [oneGenDerivMap_toFun, OneGenNilpotentAlg.toFun_add, OneGenNilpotentAlg.toFun_mul]
  by_cases hk0 : k.1 = 0
  · have hnot : ¬ ∃ i : Fin n, i.1 + 1 = k.1 := by rintro ⟨i, hi⟩; omega
    rw [ite_eq_left hk0, dite_eq_right hnot, dite_eq_right hnot, dite_eq_right hnot]
    ring
  · rw [ite_eq_right hk0]
    have hkpos : 0 < k.1 := Nat.pos_of_ne_zero hk0
    have hklt : k.1 < n := k.2
    have hex : ∃ i : Fin n, i.1 + 1 = k.1 :=
      ⟨⟨k.1 - 1, Nat.lt_trans (Nat.sub_lt hkpos Nat.one_pos) hklt⟩, Nat.sub_add_cancel hkpos⟩
    rw [dite_eq_left hex, dite_eq_left hex, dite_eq_left hex]
    have hprevn : k.1 - 1 ≠ n - 1 := by omega
    have hpow : (2 : K) ^ k.1 = 2 * (2 : K) ^ (k.1 - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hkpos]
      rw [pow_succ']
    by_cases hkn : k.1 = n - 1
    · have hprev0 : k.1 - 1 ≠ 0 := by omega
      have hpow' : (2 : K) ^ (n - 1) = 2 * (2 : K) ^ (k.1 - 1) := by rw [← hkn, hpow]
      have hnot0 : ¬ ∃ i : Fin n, i.1 + 1 = 0 := by rintro ⟨i, hi⟩; omega
      rw [ite_eq_left hkn, dite_eq_right hnot0, ite_eq_right hprev0, ite_eq_right hprevn,
        ite_eq_right hprev0, ite_eq_right hprevn, hpow']
      ring
    · rw [ite_eq_right hkn]
      by_cases hprev0 : k.1 - 1 = 0
      · have h2 : (2 : K) ^ (k.1 - 1) = 1 := by rw [hprev0, pow_zero]
        rw [ite_eq_left hprev0, ite_eq_left hprev0, hpow, h2]
        ring
      · rw [ite_eq_right hprev0, ite_eq_right hprevn,
          ite_eq_right hprev0, ite_eq_right hprevn, hpow]
        ring

/-- The explicit 2-parameter family of derivations of `OneGenNilpotentAlg K n` (`3 ≤ n`),
sending `e₀ ↦ α • e₀ + β • e_{n-1}` and `eᵢ ↦ ((2 : K) ^ i.1 * α) • eᵢ` for `1 ≤ i.1 < n`. -/
def oneGenDeriv {K : Type*} [CommRing K] {n : ℕ} (hn : 3 ≤ n) (α β : K) :
    TauCeti.derivationLieAlgebra K (OneGenNilpotentAlg K n) :=
  ⟨oneGenDerivMap α β, TauCeti.mem_derivationLieAlgebra.mpr (oneGenDerivMap_leibniz hn α β)⟩

@[simp]
theorem oneGenDeriv_apply {K : Type*} [CommRing K] {n : ℕ} (hn : 3 ≤ n) (α β : K)
    (x : OneGenNilpotentAlg K n) :
    (oneGenDeriv hn α β : OneGenNilpotentAlg K n →ₗ[K] OneGenNilpotentAlg K n) x =
      oneGenDerivMap α β x := (rfl)

private theorem derivation_basis_succ {K : Type*} [CommRing K] {n : ℕ}
    (D : TauCeti.derivationLieAlgebra K (OneGenNilpotentAlg K n)) (i : Fin n) (hi : i.1 + 1 < n) :
    (D : Module.End K (OneGenNilpotentAlg K n)) (oneGenBasis K ⟨i.1 + 1, hi⟩) =
      (2 * ((D : Module.End K (OneGenNilpotentAlg K n)) (oneGenBasis K i)).toFun i) •
        oneGenBasis K ⟨i.1 + 1, hi⟩ := by
  have hsq : oneGenBasis K ⟨i.1 + 1, hi⟩ = oneGenBasis K i * oneGenBasis K i :=
    (oneGenBasis_mul_self K i hi).symm
  conv_lhs => rw [hsq, TauCeti.derivationLieAlgebra.leibniz]
  ext k
  rw [OneGenNilpotentAlg.toFun_add, OneGenNilpotentAlg.toFun_mul, OneGenNilpotentAlg.toFun_mul,
    OneGenNilpotentAlg.toFun_smul]
  simp only [oneGenBasis_toFun, smul_eq_mul, Fin.ext_iff]
  by_cases hk : k.1 = i.1 + 1
  · have hex : ∃ r : Fin n, r.1 + 1 = k.1 := ⟨i, hk.symm⟩
    rw [dite_eq_left hex, dite_eq_left hex, ite_eq_left hk]
    have hprev : k.1 - 1 = i.1 := by omega
    have hfin : (⟨k.1 - 1, by omega⟩ : Fin n) = i := Fin.ext hprev
    rw [ite_eq_left hprev, hfin]
    ring
  · rw [ite_eq_right hk, mul_zero]
    by_cases hex : ∃ r : Fin n, r.1 + 1 = k.1
    · obtain ⟨r, hr⟩ := hex
      have hne : k.1 - 1 ≠ i.1 := by omega
      rw [dite_eq_left ⟨r, hr⟩, dite_eq_left ⟨r, hr⟩, ite_eq_right hne]
      ring
    · rw [dite_eq_right hex, dite_eq_right hex, add_zero]

private theorem derivation_basis_pos_eq {K : Type*} [CommRing K] {n : ℕ} (hn : 3 ≤ n)
    (D : TauCeti.derivationLieAlgebra K (OneGenNilpotentAlg K n)) :
    ∀ (m : ℕ) (hm : m < n), 1 ≤ m →
      (D : Module.End K (OneGenNilpotentAlg K n)) (oneGenBasis K ⟨m, hm⟩) =
        ((2 : K) ^ m *
          ((D : Module.End K (OneGenNilpotentAlg K n)) (oneGenBasis K ⟨0, by omega⟩)).toFun
            ⟨0, by omega⟩) •
          oneGenBasis K ⟨m, hm⟩
  | 0, _, h0 => by omega
  | 1, hm, _ => by
    simpa [pow_one] using derivation_basis_succ D ⟨0, by omega⟩ hm
  | m + 2, hm, _ => by
    have hm1 : m + 1 < n := by omega
    have ih := derivation_basis_pos_eq hn D (m + 1) hm1 (by omega)
    have hstep := derivation_basis_succ D ⟨m + 1, hm1⟩ hm
    rw [ih] at hstep
    simp only [OneGenNilpotentAlg.toFun_smul, oneGenBasis_toFun, ↓reduceIte, smul_eq_mul, mul_one]
      at hstep
    rw [hstep, pow_succ']; congr 1; ring

/-- Every derivation of `OneGenNilpotentAlg K n` (`3 ≤ n`) belongs to the 2-parameter family
`oneGenDeriv hn α β`. -/
theorem eq_oneGenDeriv_of_mem_derivationLieAlgebra {K : Type*} [CommRing K] {n : ℕ}
    (hn : 3 ≤ n) (D : TauCeti.derivationLieAlgebra K (OneGenNilpotentAlg K n)) :
    ∃ α β : K, D = oneGenDeriv hn α β := by
  have hn3 : 3 ≤ n := hn
  let d : Module.End K (OneGenNilpotentAlg K n) := D
  let e0 : OneGenNilpotentAlg K n := oneGenBasis K ⟨0, by omega⟩
  let α : K := (d e0).toFun ⟨0, by omega⟩
  let β : K := (d e0).toFun ⟨n - 1, by omega⟩
  refine ⟨α, β, ?_⟩
  have hpos : ∀ (i : Fin n), 1 ≤ i.1 →
      d (oneGenBasis K i) = ((2 : K) ^ i.1 * α) • oneGenBasis K i :=
    fun i hi ↦ derivation_basis_pos_eq hn D i.1 i.2 hi
  have h0_mid : ∀ (j : Fin n), 1 ≤ j.1 → j.1 < n - 1 → (d e0).toFun j = 0 := by
    intro j hj1 hjn
    have hmul0 : e0 * oneGenBasis K j = 0 :=
      oneGenBasis_mul_eq_zero_of_ne K (by intro h; have := congrArg Fin.val h; simp at this; omega)
    have hleib := TauCeti.derivationLieAlgebra.leibniz D e0 (oneGenBasis K j)
    change d (e0 * oneGenBasis K j) = d e0 * oneGenBasis K j + e0 * d (oneGenBasis K j) at hleib
    rw [hmul0, map_zero, hpos j hj1, mul_smul_comm, hmul0, smul_zero, add_zero] at hleib
    have hcoord := congrArg (fun z : OneGenNilpotentAlg K n ↦ z.toFun ⟨j.1 + 1, by omega⟩) hleib
    rw [OneGenNilpotentAlg.toFun_zero, OneGenNilpotentAlg.toFun_mul_succ] at hcoord
    simpa [oneGenBasis_toFun] using hcoord.symm
  have h0 : d e0 = α • e0 + β • oneGenBasis K ⟨n - 1, by omega⟩ := by
    ext k
    simp only [e0, OneGenNilpotentAlg.toFun_add, OneGenNilpotentAlg.toFun_smul,
      oneGenBasis_toFun, smul_eq_mul, Fin.ext_iff]
    by_cases hk0 : k.1 = 0
    · have hkfin : k = ⟨0, by omega⟩ := Fin.ext hk0
      have h0n : (0 : ℕ) ≠ n - 1 := by omega
      simp [α, hkfin, h0n]
      rfl
    · by_cases hkn : k.1 = n - 1
      · have hkfin : k = ⟨n - 1, by omega⟩ := Fin.ext hkn
        have h0n : n - 1 ≠ 0 := by omega
        simp [β, hkfin, h0n]
        rfl
      · simp only [hk0, hkn, ↓reduceIte, mul_zero, add_zero]
        exact h0_mid k (by omega) (by omega)
  apply TauCeti.derivationLieAlgebra.ext
  intro x
  rw [eq_sum_oneGenBasis x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  by_cases hi0 : i.1 = 0
  · have hifin : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hifin]
    change d e0 = oneGenDerivMap α β e0
    rw [h0, oneGenDerivMap_basis_zero hn α β]
  · change d (oneGenBasis K i) = oneGenDerivMap α β (oneGenBasis K i)
    rw [hpos i (by omega), oneGenDerivMap_basis_pos α β i (by omega)]

/-- `OneGenNilpotentAlg K n` (`3 ≤ n`) over a field of characteristic zero admits no proper local
derivations. -/
theorem not_isProperLocalDerivation_oneGenNilpotentAlg {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 3 ≤ n) (Δ : OneGenNilpotentAlg K n →ₗ[K] OneGenNilpotentAlg K n) :
    ¬ NonAssocAlg.IsProperLocalDerivation Δ := by
  intro hΔ
  have hn3 : 3 ≤ n := hn
  let e0 : OneGenNilpotentAlg K n := oneGenBasis K ⟨0, by omega⟩
  let en1 : OneGenNilpotentAlg K n := oneGenBasis K ⟨n - 1, by omega⟩
  obtain ⟨D0, hD0⟩ := hΔ.1 e0
  obtain ⟨α0, β0, rfl⟩ := eq_oneGenDeriv_of_mem_derivationLieAlgebra hn D0
  let δ : K := α0
  let ζ : K := β0
  have hΔ0 : Δ e0 = δ • e0 + ζ • en1 := by
    rw [hD0, oneGenDeriv_apply, oneGenDerivMap_basis_zero hn α0 β0]
  have hΔ_diag : ∀ (i : Fin n), 1 ≤ i.1 →
      ∃ ξ : K, Δ (oneGenBasis K i) = ξ • oneGenBasis K i := by
    intro i hi
    obtain ⟨Di, hDi⟩ := hΔ.1 (oneGenBasis K i)
    obtain ⟨αi, βi, rfl⟩ := eq_oneGenDeriv_of_mem_derivationLieAlgebra hn Di
    exact ⟨(2 : K) ^ i.1 * αi,
      by rw [hDi, oneGenDeriv_apply, oneGenDerivMap_basis_pos αi βi i hi]⟩
  have hΔ_mid : ∀ (i : Fin n), 1 ≤ i.1 → i.1 < n - 1 →
      Δ (oneGenBasis K i) = ((2 : K) ^ i.1 * δ) • oneGenBasis K i := by
    intro i hi1 hin
    obtain ⟨ξ, hξ⟩ := hΔ_diag i hi1
    obtain ⟨Dx, hDx⟩ := hΔ.1 (e0 + oneGenBasis K i)
    obtain ⟨αx, βx, rfl⟩ := eq_oneGenDeriv_of_mem_derivationLieAlgebra hn Dx
    rw [map_add, map_add, hΔ0, hξ, oneGenDeriv_apply, oneGenDerivMap_basis_zero hn αx βx,
      oneGenDeriv_apply, oneGenDerivMap_basis_pos αx βx i hi1] at hDx
    have hc0 := congrArg (fun z : OneGenNilpotentAlg K n ↦ z.toFun ⟨0, by omega⟩) hDx
    simp only [e0, en1, OneGenNilpotentAlg.toFun_add, OneGenNilpotentAlg.toFun_smul,
      oneGenBasis_toFun, smul_eq_mul, Fin.ext_iff] at hc0
    have hαx : δ = αx := by
      have h0i : (0 : ℕ) ≠ i.1 := by omega
      have h0n : (0 : ℕ) ≠ n - 1 := by omega
      simp_all
    have hci := congrArg (fun z : OneGenNilpotentAlg K n ↦ z.toFun i) hDx
    simp only [e0, en1, OneGenNilpotentAlg.toFun_add, OneGenNilpotentAlg.toFun_smul,
      oneGenBasis_toFun, smul_eq_mul, Fin.ext_iff] at hci
    have hξ_eq : ξ = (2 : K) ^ i.1 * δ := by
      have hi0 : i.1 ≠ 0 := by omega
      have hin' : i.1 ≠ n - 1 := by omega
      simp_all
    rw [hξ, hξ_eq]
  have hΔ_last : Δ en1 = ((2 : K) ^ (n - 1) * δ) • en1 := by
    let en2 : OneGenNilpotentAlg K n := oneGenBasis K ⟨n - 2, by omega⟩
    obtain ⟨ξn1, hξn1⟩ := hΔ_diag ⟨n - 1, by omega⟩ (show 1 ≤ n - 1 by omega)
    obtain ⟨Dy, hDy⟩ := hΔ.1 (en2 + en1)
    obtain ⟨αy, βy, rfl⟩ := eq_oneGenDeriv_of_mem_derivationLieAlgebra hn Dy
    have hΔn2 : Δ en2 = ((2 : K) ^ (n - 2) * δ) • en2 :=
      hΔ_mid ⟨n - 2, by omega⟩ (show 1 ≤ n - 2 by omega) (show n - 2 < n - 1 by omega)
    rw [map_add, map_add, hΔn2, hξn1, oneGenDeriv_apply,
      oneGenDerivMap_basis_pos αy βy ⟨n - 2, by omega⟩ (show 1 ≤ n - 2 by omega),
      oneGenDeriv_apply,
      oneGenDerivMap_basis_pos αy βy ⟨n - 1, by omega⟩ (show 1 ≤ n - 1 by omega)] at hDy
    have hcn2 := congrArg (fun z : OneGenNilpotentAlg K n ↦ z.toFun ⟨n - 2, by omega⟩) hDy
    simp only [en2, OneGenNilpotentAlg.toFun_add, OneGenNilpotentAlg.toFun_smul,
      oneGenBasis_toFun, smul_eq_mul, Fin.ext_iff] at hcn2
    have h2ne : (2 : K) ^ (n - 2) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hαy : αy = δ := by
      have hne : n - 2 ≠ n - 1 := by omega
      simp only [hne, ↓reduceIte, mul_one, mul_zero, add_zero] at hcn2
      exact mul_left_cancel₀ h2ne hcn2.symm
    have hcn1 := congrArg (fun z : OneGenNilpotentAlg K n ↦ z.toFun ⟨n - 1, by omega⟩) hDy
    simp only [en2, OneGenNilpotentAlg.toFun_add, OneGenNilpotentAlg.toFun_smul,
      oneGenBasis_toFun, smul_eq_mul, Fin.ext_iff] at hcn1
    have hξn1_eq : ξn1 = (2 : K) ^ (n - 1) * δ := by
      have hne : n - 1 ≠ n - 2 := by omega
      simp only [hne, ↓reduceIte, mul_zero, mul_one, zero_add] at hcn1
      rw [hcn1, hαy]
    change Δ en1 = ξn1 • en1 at hξn1
    rw [hξn1, hξn1_eq]
  refine hΔ.2 ⟨oneGenDeriv hn δ ζ, LinearMap.ext fun x ↦ ?_⟩
  rw [eq_sum_oneGenBasis x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  by_cases hi0 : i.1 = 0
  · have hifin : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hifin, oneGenDeriv_apply, oneGenDerivMap_basis_zero hn δ ζ]
    exact hΔ0.symm
  · by_cases hin : i.1 = n - 1
    · have hifin : i = ⟨n - 1, by omega⟩ := Fin.ext hin
      rw [hifin, oneGenDeriv_apply,
        oneGenDerivMap_basis_pos δ ζ ⟨n - 1, by omega⟩ (show 1 ≤ n - 1 by omega)]
      exact hΔ_last.symm
    · rw [oneGenDeriv_apply, oneGenDerivMap_basis_pos δ ζ i (by omega)]
      exact (hΔ_mid i (by omega) (by omega)).symm

/-- `OneGenNilpotentAlg ℂ n` (`3 ≤ n`) admits no proper local derivations. -/
theorem not_isProperLocalDerivation_oneGenNilpotentAlg_complex {n : ℕ} (hn : 3 ≤ n)
    (Δ : OneGenNilpotentAlg ℂ n →ₗ[ℂ] OneGenNilpotentAlg ℂ n) :
    ¬ NonAssocAlg.IsProperLocalDerivation Δ :=
  not_isProperLocalDerivation_oneGenNilpotentAlg hn Δ

end OneGenDerivations

/-! ### 3. Automorphisms and local automorphism rigidity of `OneGenNilpotentAlg K n` -/

section OneGenAutomorphisms

/-- Underlying `K`-linear endomorphism of the 2-parameter automorphism family on
`OneGenNilpotentAlg K n`, sending `e₀ ↦ a • e₀ + b • e_{n-1}` and `eᵢ ↦ (a ^ (2 ^ i)) • eᵢ`
for `1 ≤ i < n`. -/
def oneGenAutMap {K : Type*} [CommRing K] {n : ℕ} (a b : K) :
    OneGenNilpotentAlg K n →ₗ[K] OneGenNilpotentAlg K n where
  toFun x :=
    ⟨fun k ↦ if k.1 = 0 then a * x.toFun k
      else if k.1 = n - 1 then
        a ^ (2 ^ (n - 1)) * x.toFun k + b * x.toFun ⟨0, Nat.zero_lt_of_lt k.2⟩
      else a ^ (2 ^ k.1) * x.toFun k⟩
  map_add' x y := by ext k; simp only [OneGenNilpotentAlg.toFun_add]; split_ifs <;> ring
  map_smul' c x := by
    ext k; simp only [OneGenNilpotentAlg.toFun_smul, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

@[simp]
theorem oneGenAutMap_toFun {K : Type*} [CommRing K] {n : ℕ} (a b : K)
    (x : OneGenNilpotentAlg K n) (k : Fin n) :
    (oneGenAutMap a b x).toFun k =
      if k.1 = 0 then a * x.toFun k
      else if k.1 = n - 1 then
        a ^ (2 ^ (n - 1)) * x.toFun k + b * x.toFun ⟨0, Nat.zero_lt_of_lt k.2⟩
      else a ^ (2 ^ k.1) * x.toFun k := (rfl)

theorem oneGenAutMap_basis_zero {K : Type*} [CommRing K] {n : ℕ} (hn : 3 ≤ n) (a b : K) :
    oneGenAutMap a b (oneGenBasis K (⟨0, by omega⟩ : Fin n)) =
      a • oneGenBasis K (⟨0, by omega⟩ : Fin n) +
        b • oneGenBasis K (⟨n - 1, by omega⟩ : Fin n) := by
  ext k
  simp only [oneGenAutMap_toFun, oneGenBasis_toFun, OneGenNilpotentAlg.toFun_add,
    OneGenNilpotentAlg.toFun_smul, smul_eq_mul, Fin.ext_iff]
  split_ifs <;> simp_all; omega

theorem oneGenAutMap_basis_pos {K : Type*} [CommRing K] {n : ℕ} (a b : K)
    (i : Fin n) (hi : 1 ≤ i.1) :
    oneGenAutMap a b (oneGenBasis K i) = (a ^ (2 ^ i.1)) • oneGenBasis K i := by
  ext k
  simp only [oneGenAutMap_toFun, oneGenBasis_toFun, OneGenNilpotentAlg.toFun_smul,
    smul_eq_mul, Fin.ext_iff]
  split_ifs <;> simp_all; omega

private theorem oneGenAutMap_mul {K : Type*} [CommRing K] {n : ℕ} (hn : 3 ≤ n) (a b : K)
    (x y : OneGenNilpotentAlg K n) :
    oneGenAutMap a b (x * y) = oneGenAutMap a b x * oneGenAutMap a b y := by
  ext k
  simp only [oneGenAutMap_toFun, OneGenNilpotentAlg.toFun_mul]
  by_cases hk0 : k.1 = 0
  · have hnot : ¬ ∃ i : Fin n, i.1 + 1 = k.1 := by rintro ⟨i, hi⟩; omega
    rw [ite_eq_left hk0, dite_eq_right hnot, dite_eq_right hnot, mul_zero]
  · rw [ite_eq_right hk0]
    have hkpos : 0 < k.1 := Nat.pos_of_ne_zero hk0
    have hklt : k.1 < n := k.2
    have hex : ∃ i : Fin n, i.1 + 1 = k.1 :=
      ⟨⟨k.1 - 1, Nat.lt_trans (Nat.sub_lt hkpos Nat.one_pos) hklt⟩, Nat.sub_add_cancel hkpos⟩
    rw [dite_eq_left hex, dite_eq_left hex]
    have hprevn : k.1 - 1 ≠ n - 1 := by omega
    have hpow : a ^ (2 ^ k.1) = a ^ (2 ^ (k.1 - 1)) * a ^ (2 ^ (k.1 - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hkpos]
      rw [Nat.pow_succ, Nat.mul_two, pow_add]
    by_cases hkn : k.1 = n - 1
    · have hprev0 : k.1 - 1 ≠ 0 := by omega
      have hpow' : a ^ (2 ^ (n - 1)) = a ^ (2 ^ (k.1 - 1)) * a ^ (2 ^ (k.1 - 1)) := by
        rw [← hkn, hpow]
      have hnot0 : ¬ ∃ i : Fin n, i.1 + 1 = 0 := by rintro ⟨i, hi⟩; omega
      rw [ite_eq_left hkn, dite_eq_right hnot0, ite_eq_right hprev0, ite_eq_right hprevn,
        ite_eq_right hprev0, ite_eq_right hprevn, hpow']
      ring
    · rw [ite_eq_right hkn]
      by_cases hprev0 : k.1 - 1 = 0
      · have ha : a ^ (2 ^ (k.1 - 1)) = a := by rw [hprev0, pow_zero, pow_one]
        rw [ite_eq_left hprev0, ite_eq_left hprev0, hpow, ha]
        ring
      · rw [ite_eq_right hprev0, ite_eq_right hprevn,
          ite_eq_right hprev0, ite_eq_right hprevn, hpow]
        ring

private theorem oneGenAutMap_inv_id {K : Type*} [CommRing K] {n : ℕ} (hn : 3 ≤ n) (u v : Kˣ)
    (huv : u * v = 1) (β : K) (x : OneGenNilpotentAlg K n) :
    oneGenAutMap (u : K) (-((u : K) ^ (2 ^ (n - 1))) * (u : K) * β)
      (oneGenAutMap (v : K) β x) = x := by
  ext k
  simp only [oneGenAutMap_toFun]
  have huv' : (u : K) * (v : K) = 1 := congrArg Units.val huv
  split_ifs with hk0 hkn
  · rw [← mul_assoc, huv', one_mul]
  · have hcancel : (u : K) ^ (2 ^ (n - 1)) * (v : K) ^ (2 ^ (n - 1)) = 1 := by
      rw [← mul_pow, huv', one_pow]
    calc
      (u : K) ^ (2 ^ (n - 1)) * ((v : K) ^ (2 ^ (n - 1)) * x.toFun k + β * x.toFun ⟨0, by omega⟩) +
          (-((u : K) ^ (2 ^ (n - 1))) * (u : K) * β) * ((v : K) * x.toFun ⟨0, by omega⟩)
        = ((u : K) ^ (2 ^ (n - 1)) * (v : K) ^ (2 ^ (n - 1))) * x.toFun k +
          (u : K) ^ (2 ^ (n - 1)) * β * x.toFun ⟨0, by omega⟩ -
          (u : K) ^ (2 ^ (n - 1)) * ((u : K) * (v : K)) * β * x.toFun ⟨0, by omega⟩ := by ring
      _ = x.toFun k := by
        rw [hcancel, huv']; ring
  · rw [← mul_assoc, ← mul_pow, huv', one_pow, one_mul]

/-- The explicit 2-parameter family of non-unital `K`-algebra automorphisms of
`OneGenNilpotentAlg K n` (`3 ≤ n`), sending `e₀ ↦ (α : K) • e₀ + β • e_{n-1}` and
`eᵢ ↦ ((α : K) ^ (2 ^ i.1)) • eᵢ` for `1 ≤ i.1 < n`. -/
def oneGenAut {K : Type*} [CommRing K] {n : ℕ} (hn : 3 ≤ n) (α : Kˣ) (β : K) :
    OneGenNilpotentAlg K n ≃ₙₐ[K] OneGenNilpotentAlg K n where
  toFun := oneGenAutMap (α : K) β
  invFun := oneGenAutMap ((α⁻¹ : Kˣ) : K)
    ((-(((α⁻¹ : Kˣ) : K) ^ (2 ^ (n - 1)))) * ((α⁻¹ : Kˣ) : K) * β)
  left_inv := oneGenAutMap_inv_id hn α⁻¹ α (inv_mul_cancel α) β
  right_inv x := by
    have hβ : -((α : K) ^ (2 ^ (n - 1))) * (α : K) *
        ((-(((α⁻¹ : Kˣ) : K) ^ (2 ^ (n - 1)))) * ((α⁻¹ : Kˣ) : K) * β) = β := by
      have hcancel : (α : K) ^ (2 ^ (n - 1)) * ((α⁻¹ : Kˣ) : K) ^ (2 ^ (n - 1)) = 1 := by
        rw [← mul_pow, Units.mul_inv, one_pow]
      calc
        -((α : K) ^ (2 ^ (n - 1))) * (α : K) *
            ((-(((α⁻¹ : Kˣ) : K) ^ (2 ^ (n - 1)))) * ((α⁻¹ : Kˣ) : K) * β)
          = ((α : K) ^ (2 ^ (n - 1)) * ((α⁻¹ : Kˣ) : K) ^ (2 ^ (n - 1))) *
              ((α : K) * ((α⁻¹ : Kˣ) : K)) * β := by ring
        _ = β := by rw [hcancel, Units.mul_inv, one_mul, one_mul]
    have h := oneGenAutMap_inv_id hn α α⁻¹ (mul_inv_cancel α)
      ((-(((α⁻¹ : Kˣ) : K) ^ (2 ^ (n - 1)))) * ((α⁻¹ : Kˣ) : K) * β) x
    rwa [hβ] at h
  map_mul' := oneGenAutMap_mul hn (α : K) β
  map_add' := (oneGenAutMap (α : K) β).map_add
  map_smul' := (oneGenAutMap (α : K) β).map_smul

@[simp]
theorem oneGenAut_apply {K : Type*} [CommRing K] {n : ℕ} (hn : 3 ≤ n) (α : Kˣ) (β : K)
    (x : OneGenNilpotentAlg K n) :
    oneGenAut hn α β x = oneGenAutMap (α : K) β x := (rfl)

private theorem aut_basis_lower_and_diag {K : Type*} [CommRing K] {n : ℕ} (hn : 3 ≤ n)
    (φ : OneGenNilpotentAlg K n ≃ₙₐ[K] OneGenNilpotentAlg K n) :
    ∀ (m : ℕ) (hm : m < n),
      (∀ (j : Fin n), j.1 < m → (φ (oneGenBasis K ⟨m, hm⟩)).toFun j = 0) ∧
        (φ (oneGenBasis K ⟨m, hm⟩)).toFun ⟨m, hm⟩ =
          ((φ (oneGenBasis K ⟨0, by omega⟩)).toFun ⟨0, by omega⟩) ^ (2 ^ m)
  | 0, hm => ⟨fun j hj ↦ by omega, by simp⟩
  | m + 1, hm => by
    have hn3 : 3 ≤ n := hn
    have hm' : m < n := by omega
    obtain ⟨ih_lt, ih_eq⟩ := aut_basis_lower_and_diag hn φ m hm'
    have hsq : φ (oneGenBasis K ⟨m + 1, hm⟩) =
        φ (oneGenBasis K ⟨m, hm'⟩) * φ (oneGenBasis K ⟨m, hm'⟩) := by
      rw [← map_mul, oneGenBasis_mul_self K ⟨m, hm'⟩ hm]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [hsq, OneGenNilpotentAlg.toFun_mul]
      split_ifs with h
      · obtain ⟨r, hr⟩ := h
        have hjlt : j.1 < n := j.2
        rw [ih_lt ⟨j.1 - 1, by omega⟩ (show j.1 - 1 < m by omega), zero_mul]
      · rfl
    · have hidx : (⟨m + 1, hm⟩ : Fin n) = ⟨(⟨m, hm'⟩ : Fin n).1 + 1, hm⟩ := rfl
      rw [hsq, hidx, OneGenNilpotentAlg.toFun_mul_succ, ih_eq, ← pow_add, ← Nat.mul_two,
        ← Nat.pow_succ]

/-- Every non-unital `K`-algebra automorphism of `OneGenNilpotentAlg K n` (`3 ≤ n`) belongs to the
2-parameter family `oneGenAut hn α β`. -/
theorem eq_oneGenAut_of_nonUnitalAlgEquiv {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 3 ≤ n) (φ : OneGenNilpotentAlg K n ≃ₙₐ[K] OneGenNilpotentAlg K n) :
    ∃ (α : Kˣ) (β : K), φ = oneGenAut hn α β := by
  have hn3 : 3 ≤ n := hn
  let e0 : OneGenNilpotentAlg K n := oneGenBasis K ⟨0, by omega⟩
  let en1 : OneGenNilpotentAlg K n := oneGenBasis K ⟨n - 1, by omega⟩
  let a : K := (φ e0).toFun ⟨0, by omega⟩
  have ha : a ≠ 0 := by
    intro ha0
    have hall0 : ∀ (i : Fin n), (φ (oneGenBasis K i)).toFun ⟨0, by omega⟩ = 0 := by
      intro i
      by_cases hi0 : i.1 = 0
      · have hifin : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hifin]; exact ha0
      · exact (aut_basis_lower_and_diag hn φ i.1 i.2).1 ⟨0, by omega⟩ (Nat.pos_of_ne_zero hi0)
    have hcontra : (φ (φ.symm e0)).toFun ⟨0, by omega⟩ = 0 := by
      rw [eq_sum_oneGenBasis (φ.symm e0), map_sum, oneGen_toFun_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, OneGenNilpotentAlg.toFun_smul, hall0 i, smul_zero]
    rw [φ.apply_symm_apply] at hcontra
    simp [e0, oneGenBasis_toFun] at hcontra
  let α : Kˣ := Units.mk0 a ha
  let β : K := (φ e0).toFun ⟨n - 1, by omega⟩
  refine ⟨α, β, ?_⟩
  have h0_mid : ∀ (j : Fin n), 1 ≤ j.1 → j.1 < n - 1 → (φ e0).toFun j = 0 := by
    intro j hj1 hjn
    have hmul0 : e0 * oneGenBasis K j = 0 :=
      oneGenBasis_mul_eq_zero_of_ne K (by intro h; have := congrArg Fin.val h; simp at this; omega)
    have hmap : φ (e0 * oneGenBasis K j) = φ e0 * φ (oneGenBasis K j) := φ.map_mul _ _
    rw [hmul0, map_zero] at hmap
    have hcoord := congrArg (fun z : OneGenNilpotentAlg K n ↦ z.toFun ⟨j.1 + 1, by omega⟩) hmap
    rw [OneGenNilpotentAlg.toFun_zero, OneGenNilpotentAlg.toFun_mul_succ,
      (aut_basis_lower_and_diag hn φ j.1 j.2).2] at hcoord
    exact (mul_eq_zero.mp hcoord.symm).resolve_right (pow_ne_zero _ ha)
  have h0 : φ e0 = (α : K) • e0 + β • en1 := by
    ext k
    dsimp only [α, Units.val_mk0, a, β]
    simp only [e0, en1, OneGenNilpotentAlg.toFun_add,
      OneGenNilpotentAlg.toFun_smul, oneGenBasis_toFun, smul_eq_mul, Fin.ext_iff]
    by_cases hk0 : k.1 = 0
    · have hkfin : k = ⟨0, by omega⟩ := Fin.ext hk0
      have h0n : (0 : ℕ) ≠ n - 1 := by omega
      simp [hkfin, h0n]
    · by_cases hkn : k.1 = n - 1
      · have hkfin : k = ⟨n - 1, by omega⟩ := Fin.ext hkn
        have h0n : n - 1 ≠ 0 := by omega
        simp [hkfin, h0n]
      · simp only [hk0, hkn, ↓reduceIte, mul_zero, add_zero]
        exact h0_mid k (by omega) (by omega)
  have hpos : ∀ (m : ℕ) (hm : m < n), 1 ≤ m →
      φ (oneGenBasis K ⟨m, hm⟩) = ((α : K) ^ (2 ^ m)) • oneGenBasis K ⟨m, hm⟩ := by
    intro m hm hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      have hsq : φ (oneGenBasis K ⟨1, hm⟩) = φ e0 * φ e0 := by
        rw [← map_mul φ, oneGenBasis_mul_self K ⟨0, by omega⟩ hm]
      rw [hsq, h0]
      ext k
      simp only [e0, en1, OneGenNilpotentAlg.toFun_mul, OneGenNilpotentAlg.toFun_add,
        OneGenNilpotentAlg.toFun_smul, oneGenBasis_toFun, smul_eq_mul]
      by_cases hk1 : k.1 = 1
      · have hex : ∃ i : Fin n, i.1 + 1 = k.1 := ⟨⟨0, by omega⟩, by simp [hk1]⟩
        rw [dite_eq_left hex]
        have hkfin : k = ⟨1, hm⟩ := Fin.ext hk1
        have h0n : (0 : ℕ) ≠ n - 1 := by omega
        simp [h0n, hkfin, pow_two]
      · by_cases hk0 : k.1 = 0
        · have hnot : ¬ ∃ i : Fin n, i.1 + 1 = k.1 := by rintro ⟨i, hi⟩; omega
          have hkfin : k ≠ ⟨1, hm⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          rw [dite_eq_right hnot, ite_eq_right (fun h ↦ absurd h hkfin)]
          ring
        · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero hk0
          have hklt : k.1 < n := k.2
          have hex : ∃ i : Fin n, i.1 + 1 = k.1 :=
            ⟨⟨k.1 - 1, Nat.lt_trans (Nat.sub_lt hkpos Nat.one_pos) hklt⟩, Nat.sub_add_cancel hkpos⟩
          rw [dite_eq_left hex]
          have hp0 : k.1 - 1 ≠ 0 := by omega
          have hpn : k.1 - 1 ≠ n - 1 := by omega
          have hkfin : k ≠ ⟨1, hm⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hp0, hpn, hkfin]
    | succ m hm1 ih =>
      have hm' : m < n := by omega
      have hsq : φ (oneGenBasis K ⟨m + 1, hm⟩) =
          φ (oneGenBasis K ⟨m, hm'⟩) * φ (oneGenBasis K ⟨m, hm'⟩) := by
        rw [← map_mul φ, oneGenBasis_mul_self K ⟨m, hm'⟩ hm]
      rw [hsq, ih hm', smul_mul_assoc, mul_smul_comm, smul_smul,
        oneGenBasis_mul_self K ⟨m, hm'⟩ hm, ← pow_add, ← Nat.mul_two, ← Nat.pow_succ]
  apply NonUnitalAlgEquiv.ext
  intro x
  rw [eq_sum_oneGenBasis x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  by_cases hi0 : i.1 = 0
  · have hifin : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hifin, oneGenAut_apply]
    change φ e0 = oneGenAutMap (α : K) β e0
    rw [h0, oneGenAutMap_basis_zero hn (α : K) β]
  · rw [oneGenAut_apply, hpos i.1 i.2 (by omega), oneGenAutMap_basis_pos (α : K) β i (by omega)]

/-- `OneGenNilpotentAlg K n` (`3 ≤ n`) over a field of characteristic zero admits no proper local
automorphisms. -/
theorem not_isProperLocalAutomorphism_oneGenNilpotentAlg {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 3 ≤ n) (Φ : OneGenNilpotentAlg K n →ₗ[K] OneGenNilpotentAlg K n) :
    ¬ NonAssocAlg.IsProperLocalAutomorphism Φ := by
  intro hΦ
  have hn3 : 3 ≤ n := hn
  let e0 : OneGenNilpotentAlg K n := oneGenBasis K ⟨0, by omega⟩
  let en1 : OneGenNilpotentAlg K n := oneGenBasis K ⟨n - 1, by omega⟩
  obtain ⟨φ0, hφ0⟩ := hΦ.1 e0
  obtain ⟨α0, β0, rfl⟩ := eq_oneGenAut_of_nonUnitalAlgEquiv hn φ0
  let δ : K := (α0 : K)
  let ζ : K := β0
  have hΦ0 : Φ e0 = δ • e0 + ζ • en1 := by
    rw [hφ0, oneGenAut_apply, oneGenAutMap_basis_zero hn (α0 : K) β0]
  have hΦ_diag : ∀ (i : Fin n), 1 ≤ i.1 →
      ∃ ξ : K, Φ (oneGenBasis K i) = ξ • oneGenBasis K i := by
    intro i hi
    obtain ⟨φi, hφi⟩ := hΦ.1 (oneGenBasis K i)
    obtain ⟨αi, βi, rfl⟩ := eq_oneGenAut_of_nonUnitalAlgEquiv hn φi
    exact ⟨(αi : K) ^ (2 ^ i.1),
      by rw [hφi, oneGenAut_apply, oneGenAutMap_basis_pos (αi : K) βi i hi]⟩
  have hΦ_mid : ∀ (i : Fin n), 1 ≤ i.1 → i.1 < n - 1 →
      Φ (oneGenBasis K i) = (δ ^ (2 ^ i.1)) • oneGenBasis K i := by
    intro i hi1 hin
    obtain ⟨ξ, hξ⟩ := hΦ_diag i hi1
    obtain ⟨φx, hφx⟩ := hΦ.1 (e0 + oneGenBasis K i)
    obtain ⟨αx, βx, rfl⟩ := eq_oneGenAut_of_nonUnitalAlgEquiv hn φx
    rw [map_add, map_add, hΦ0, hξ, oneGenAut_apply, oneGenAutMap_basis_zero hn (αx : K) βx,
      oneGenAut_apply, oneGenAutMap_basis_pos (αx : K) βx i hi1] at hφx
    have hc0 := congrArg (fun z : OneGenNilpotentAlg K n ↦ z.toFun ⟨0, by omega⟩) hφx
    simp only [e0, en1, OneGenNilpotentAlg.toFun_add, OneGenNilpotentAlg.toFun_smul,
      oneGenBasis_toFun, smul_eq_mul, Fin.ext_iff] at hc0
    have hαx : δ = (αx : K) := by
      have h0i : (0 : ℕ) ≠ i.1 := by omega
      have h0n : (0 : ℕ) ≠ n - 1 := by omega
      simp_all
    have hci := congrArg (fun z : OneGenNilpotentAlg K n ↦ z.toFun i) hφx
    simp only [e0, en1, OneGenNilpotentAlg.toFun_add, OneGenNilpotentAlg.toFun_smul,
      oneGenBasis_toFun, smul_eq_mul, Fin.ext_iff] at hci
    have hξ_eq : ξ = δ ^ (2 ^ i.1) := by
      have hi0 : i.1 ≠ 0 := by omega
      have hin' : i.1 ≠ n - 1 := by omega
      simp_all
    rw [hξ, hξ_eq]
  have hΦ_last : Φ en1 = (δ ^ (2 ^ (n - 1))) • en1 := by
    let en2 : OneGenNilpotentAlg K n := oneGenBasis K ⟨n - 2, by omega⟩
    obtain ⟨ξn1, hξn1⟩ := hΦ_diag ⟨n - 1, by omega⟩ (show 1 ≤ n - 1 by omega)
    obtain ⟨φy, hφy⟩ := hΦ.1 (en2 + en1)
    obtain ⟨αy, βy, rfl⟩ := eq_oneGenAut_of_nonUnitalAlgEquiv hn φy
    have hΦn2 : Φ en2 = (δ ^ (2 ^ (n - 2))) • en2 :=
      hΦ_mid ⟨n - 2, by omega⟩ (show 1 ≤ n - 2 by omega) (show n - 2 < n - 1 by omega)
    rw [map_add, map_add, hΦn2, hξn1, oneGenAut_apply,
      oneGenAutMap_basis_pos (αy : K) βy ⟨n - 2, by omega⟩ (show 1 ≤ n - 2 by omega),
      oneGenAut_apply,
      oneGenAutMap_basis_pos (αy : K) βy ⟨n - 1, by omega⟩ (show 1 ≤ n - 1 by omega)] at hφy
    have hcn2 := congrArg (fun z : OneGenNilpotentAlg K n ↦ z.toFun ⟨n - 2, by omega⟩) hφy
    simp only [en2, OneGenNilpotentAlg.toFun_add, OneGenNilpotentAlg.toFun_smul,
      oneGenBasis_toFun, smul_eq_mul, Fin.ext_iff] at hcn2
    have hpow2 : (αy : K) ^ (2 ^ (n - 2)) = δ ^ (2 ^ (n - 2)) := by
      have hne : n - 2 ≠ n - 1 := by omega
      simp only [hne, ↓reduceIte, mul_one, mul_zero, add_zero] at hcn2
      exact hcn2.symm
    have hcn1 := congrArg (fun z : OneGenNilpotentAlg K n ↦ z.toFun ⟨n - 1, by omega⟩) hφy
    simp only [en2, OneGenNilpotentAlg.toFun_add, OneGenNilpotentAlg.toFun_smul,
      oneGenBasis_toFun, smul_eq_mul, Fin.ext_iff] at hcn1
    have hξn1_eq : ξn1 = δ ^ (2 ^ (n - 1)) := by
      have hne : n - 1 ≠ n - 2 := by omega
      simp only [hne, ↓reduceIte, mul_zero, mul_one, zero_add] at hcn1
      have hk : n - 1 = (n - 2) + 1 := by omega
      rw [hcn1, hk, Nat.pow_succ, Nat.mul_two, pow_add, pow_add, hpow2]
    change Φ en1 = ξn1 • en1 at hξn1
    rw [hξn1, hξn1_eq]
  refine hΦ.2 ⟨oneGenAut hn α0 ζ, fun x ↦ ?_⟩
  rw [eq_sum_oneGenBasis x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  by_cases hi0 : i.1 = 0
  · have hifin : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hifin, oneGenAut_apply, oneGenAutMap_basis_zero hn (α0 : K) ζ]
    exact hΦ0.symm
  · by_cases hin : i.1 = n - 1
    · have hifin : i = ⟨n - 1, by omega⟩ := Fin.ext hin
      rw [hifin, oneGenAut_apply,
        oneGenAutMap_basis_pos (α0 : K) ζ ⟨n - 1, by omega⟩ (show 1 ≤ n - 1 by omega)]
      exact hΦ_last.symm
    · rw [oneGenAut_apply, oneGenAutMap_basis_pos (α0 : K) ζ i (by omega)]
      exact (hΦ_mid i (by omega) (by omega)).symm

/-- `OneGenNilpotentAlg ℂ n` (`3 ≤ n`) admits no proper local automorphisms. -/
theorem not_isProperLocalAutomorphism_oneGenNilpotentAlg_complex {n : ℕ} (hn : 3 ≤ n)
    (Φ : OneGenNilpotentAlg ℂ n →ₗ[ℂ] OneGenNilpotentAlg ℂ n) :
    ¬ NonAssocAlg.IsProperLocalAutomorphism Φ :=
  not_isProperLocalAutomorphism_oneGenNilpotentAlg hn Φ

end OneGenAutomorphisms

end OneGenAlgebra

/-! ### 4. Two-generated `6`-dimensional commutative nilpotent algebra -/

section TwoGenCommSixAlgebra

/-- Carrier of the `6`-dimensional two-generated commutative nilpotent `K`-algebra with basis
`e₀, ..., e₅` and commutative multiplication `e₀ * e₁ = e₂`, `e₀ * e₂ = e₃`, `e₀ * e₃ = e₄`,
`e₁ * e₂ = e₄`, `e₁ * e₃ = e₅`. -/
@[ext]
structure TwoGenCommSixAlg (K : Type*) where
  /-- Coordinate vector in the standard basis `e₀, ..., e₅`. -/
  toFun : Fin 6 → K

namespace TwoGenCommSixAlg

instance instZero {K : Type*} [Zero K] : Zero (TwoGenCommSixAlg K) where
  zero := ⟨0⟩

instance instAdd {K : Type*} [Add K] : Add (TwoGenCommSixAlg K) where
  add x y := ⟨fun k ↦ x.toFun k + y.toFun k⟩

instance instNeg {K : Type*} [Neg K] : Neg (TwoGenCommSixAlg K) where
  neg x := ⟨fun k ↦ -x.toFun k⟩

instance instSub {K : Type*} [Sub K] : Sub (TwoGenCommSixAlg K) where
  sub x y := ⟨fun k ↦ x.toFun k - y.toFun k⟩

instance instSMul {R K : Type*} [SMul R K] : SMul R (TwoGenCommSixAlg K) where
  smul r x := ⟨fun k ↦ r • x.toFun k⟩

instance instMul {K : Type*} [Mul K] [Add K] [Zero K] : Mul (TwoGenCommSixAlg K) where
  mul x y :=
    ⟨fun k ↦ match k with
      | 0 => 0
      | 1 => 0
      | 2 => x.toFun 0 * y.toFun 1 + x.toFun 1 * y.toFun 0
      | 3 => x.toFun 0 * y.toFun 2 + x.toFun 2 * y.toFun 0
      | 4 => x.toFun 0 * y.toFun 3 + x.toFun 3 * y.toFun 0 +
          x.toFun 1 * y.toFun 2 + x.toFun 2 * y.toFun 1
      | 5 => x.toFun 1 * y.toFun 3 + x.toFun 3 * y.toFun 1⟩

@[simp]
theorem toFun_zero {K : Type*} [Zero K] (k : Fin 6) :
    (0 : TwoGenCommSixAlg K).toFun k = 0 := rfl

@[simp]
theorem toFun_add {K : Type*} [Add K] (x y : TwoGenCommSixAlg K) (k : Fin 6) :
    (x + y).toFun k = x.toFun k + y.toFun k := rfl

@[simp]
theorem toFun_neg {K : Type*} [Neg K] (x : TwoGenCommSixAlg K) (k : Fin 6) :
    (-x).toFun k = -x.toFun k := rfl

@[simp]
theorem toFun_sub {K : Type*} [Sub K] (x y : TwoGenCommSixAlg K) (k : Fin 6) :
    (x - y).toFun k = x.toFun k - y.toFun k := rfl

@[simp]
theorem toFun_smul {R K : Type*} [SMul R K] (r : R) (x : TwoGenCommSixAlg K) (k : Fin 6) :
    (r • x).toFun k = r • x.toFun k := rfl

@[simp]
theorem toFun_mul {K : Type*} [Mul K] [Add K] [Zero K] (x y : TwoGenCommSixAlg K) (k : Fin 6) :
    (x * y).toFun k = match k with
      | 0 => 0
      | 1 => 0
      | 2 => x.toFun 0 * y.toFun 1 + x.toFun 1 * y.toFun 0
      | 3 => x.toFun 0 * y.toFun 2 + x.toFun 2 * y.toFun 0
      | 4 => x.toFun 0 * y.toFun 3 + x.toFun 3 * y.toFun 0 +
          x.toFun 1 * y.toFun 2 + x.toFun 2 * y.toFun 1
      | 5 => x.toFun 1 * y.toFun 3 + x.toFun 3 * y.toFun 1 := rfl

instance instAddCommMonoid {K : Type*} [AddCommMonoid K] :
    AddCommMonoid (TwoGenCommSixAlg K) where
  add_assoc x y z := by ext k; exact add_assoc _ _ _
  zero_add x := by ext k; exact zero_add _
  add_zero x := by ext k; exact add_zero _
  nsmul := nsmulRec
  add_comm x y := by ext k; exact add_comm _ _

instance instAddCommGroup {K : Type*} [AddCommGroup K] :
    AddCommGroup (TwoGenCommSixAlg K) where
  zsmul := zsmulRec
  neg_add_cancel x := by ext k; exact neg_add_cancel _
  sub_eq_add_neg x y := by ext k; exact sub_eq_add_neg _ _

instance instModule {R K : Type*} [Semiring R] [AddCommMonoid K] [Module R K] :
    Module R (TwoGenCommSixAlg K) where
  one_smul x := by ext k; exact one_smul _ _
  mul_smul r s x := by ext k; exact mul_smul _ _ _
  smul_zero r := by ext k; exact smul_zero r
  smul_add r x y := by ext k; exact smul_add _ _ _
  add_smul r s x := by ext k; exact add_smul _ _ _
  zero_smul x := by ext k; exact zero_smul R _

instance instNonUnitalNonAssocCommRing {K : Type*} [CommRing K] :
    NonUnitalNonAssocCommRing (TwoGenCommSixAlg K) where
  left_distrib x y z := by ext k; fin_cases k <;> simp <;> ring
  right_distrib x y z := by ext k; fin_cases k <;> simp <;> ring
  zero_mul x := by ext k; fin_cases k <;> simp
  mul_zero x := by ext k; fin_cases k <;> simp
  mul_comm x y := by ext k; fin_cases k <;> simp <;> ring

instance instSMulCommClass {K : Type*} [CommRing K] :
    SMulCommClass K (TwoGenCommSixAlg K) (TwoGenCommSixAlg K) where
  smul_comm r x y := by
    ext k; fin_cases k <;> simp [smul_eq_mul] <;> ring

instance instIsScalarTower {K : Type*} [CommRing K] :
    IsScalarTower K (TwoGenCommSixAlg K) (TwoGenCommSixAlg K) where
  smul_assoc r x y := by
    ext k; fin_cases k <;> simp [smul_eq_mul] <;> ring

end TwoGenCommSixAlg

/-- Standard basis vector `eᵢ` (`i : Fin 6`) of `TwoGenCommSixAlg K`. -/
def twoGenBasis (K : Type*) [Zero K] [One K] (i : Fin 6) : TwoGenCommSixAlg K :=
  ⟨Pi.single i 1⟩

/-- Function-level unfolding of `twoGenBasis`. -/
theorem twoGenBasis_def (K : Type*) [Zero K] [One K] :
    (twoGenBasis K : Fin 6 → TwoGenCommSixAlg K) = fun i ↦ ⟨Pi.single i 1⟩ := (rfl)

@[simp]
theorem twoGenBasis_toFun (K : Type*) [Zero K] [One K] (i k : Fin 6) :
    (twoGenBasis K i).toFun k = if k = i then 1 else 0 := by
  simp [twoGenBasis, Pi.single_apply]

private lemma twoGen_toFun_sum {K : Type*} [AddCommMonoid K] {ι : Type*}
    (s : Finset ι) (f : ι → TwoGenCommSixAlg K) (k : Fin 6) :
    (∑ i ∈ s, f i).toFun k = ∑ i ∈ s, (f i).toFun k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, TwoGenCommSixAlg.toFun_add, ih]

theorem eq_sum_twoGenBasis {K : Type*} [CommRing K] (x : TwoGenCommSixAlg K) :
    x = ∑ i : Fin 6, x.toFun i • twoGenBasis K i := by
  ext k
  rw [twoGen_toFun_sum]
  simp [smul_eq_mul]

/-! ### 5. Derivations and local derivation rigidity of `TwoGenCommSixAlg K` -/

section TwoGenCommSixDerivations

/-- Underlying `K`-linear endomorphism of the 5-parameter derivation family on
`TwoGenCommSixAlg K`. -/
def twoGenCommSixDerivMap {K : Type*} [CommRing K] (α a₅₁ a₅₂ a₆₁ a₆₂ : K) :
    TwoGenCommSixAlg K →ₗ[K] TwoGenCommSixAlg K where
  toFun x :=
    ⟨fun k ↦ match k with
      | 0 => α * x.toFun 0
      | 1 => 2 * α * x.toFun 1
      | 2 => 3 * α * x.toFun 2
      | 3 => 4 * α * x.toFun 3
      | 4 => a₅₁ * x.toFun 0 + a₅₂ * x.toFun 1 + 5 * α * x.toFun 4
      | 5 => a₆₁ * x.toFun 0 + a₆₂ * x.toFun 1 + 6 * α * x.toFun 5⟩
  map_add' x y := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c x := by ext k; fin_cases k <;> simp <;> ring

@[simp]
theorem twoGenCommSixDerivMap_toFun {K : Type*} [CommRing K] (α a₅₁ a₅₂ a₆₁ a₆₂ : K)
    (x : TwoGenCommSixAlg K) (k : Fin 6) :
    (twoGenCommSixDerivMap α a₅₁ a₅₂ a₆₁ a₆₂ x).toFun k = match k with
      | 0 => α * x.toFun 0
      | 1 => 2 * α * x.toFun 1
      | 2 => 3 * α * x.toFun 2
      | 3 => 4 * α * x.toFun 3
      | 4 => a₅₁ * x.toFun 0 + a₅₂ * x.toFun 1 + 5 * α * x.toFun 4
      | 5 => a₆₁ * x.toFun 0 + a₆₂ * x.toFun 1 + 6 * α * x.toFun 5 := (rfl)

private theorem twoGenCommSixDerivMap_leibniz {K : Type*} [CommRing K] (α a₅₁ a₅₂ a₆₁ a₆₂ : K)
    (x y : TwoGenCommSixAlg K) :
    twoGenCommSixDerivMap α a₅₁ a₅₂ a₆₁ a₆₂ (x * y) =
      twoGenCommSixDerivMap α a₅₁ a₅₂ a₆₁ a₆₂ x * y +
        x * twoGenCommSixDerivMap α a₅₁ a₅₂ a₆₁ a₆₂ y := by
  ext k
  fin_cases k <;> simp <;> ring

/-- The explicit 5-parameter family of derivations of `TwoGenCommSixAlg K`. -/
def twoGenCommSixDeriv {K : Type*} [CommRing K] (α a₅₁ a₅₂ a₆₁ a₆₂ : K) :
    TauCeti.derivationLieAlgebra K (TwoGenCommSixAlg K) :=
  ⟨twoGenCommSixDerivMap α a₅₁ a₅₂ a₆₁ a₆₂,
    TauCeti.mem_derivationLieAlgebra.mpr (twoGenCommSixDerivMap_leibniz α a₅₁ a₅₂ a₆₁ a₆₂)⟩

@[simp]
theorem twoGenCommSixDeriv_apply {K : Type*} [CommRing K] (α a₅₁ a₅₂ a₆₁ a₆₂ : K)
    (x : TwoGenCommSixAlg K) :
    (twoGenCommSixDeriv α a₅₁ a₅₂ a₆₁ a₆₂ : TwoGenCommSixAlg K →ₗ[K] TwoGenCommSixAlg K) x =
      twoGenCommSixDerivMap α a₅₁ a₅₂ a₆₁ a₆₂ x := (rfl)

private lemma cancel_two_eq_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {x : K}
    (hx : x + x = 0) : x = 0 := by
  have h : (2 : K) * x = 0 := by linear_combination hx
  exact (mul_eq_zero.mp h).resolve_left h2

/-- Every derivation of `TwoGenCommSixAlg K` over a field with `(2 : K) ≠ 0` belongs to the
5-parameter family `twoGenCommSixDeriv α a₅₁ a₅₂ a₆₁ a₆₂`. -/
theorem eq_twoGenCommSixDeriv_of_mem_derivationLieAlgebra {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0)
    (D : TauCeti.derivationLieAlgebra K (TwoGenCommSixAlg K)) :
    ∃ α a₅₁ a₅₂ a₆₁ a₆₂ : K, D = twoGenCommSixDeriv α a₅₁ a₅₂ a₆₁ a₆₂ := by
  let d : Module.End K (TwoGenCommSixAlg K) := D
  let α : K := (d (twoGenBasis K 0)).toFun 0
  let a₅₁ : K := (d (twoGenBasis K 0)).toFun 4
  let a₅₂ : K := (d (twoGenBasis K 1)).toFun 4
  let a₆₁ : K := (d (twoGenBasis K 0)).toFun 5
  let a₆₂ : K := (d (twoGenBasis K 1)).toFun 5
  refine ⟨α, a₅₁, a₅₂, a₆₁, a₆₂, ?_⟩
  have hmul00 : twoGenBasis K 0 * twoGenBasis K 0 = 0 := by ext k; fin_cases k <;> simp
  have hmul11 : twoGenBasis K 1 * twoGenBasis K 1 = 0 := by ext k; fin_cases k <;> simp
  have hmul01 : twoGenBasis K 0 * twoGenBasis K 1 = twoGenBasis K 2 := by
    ext k; fin_cases k <;> simp
  have hmul02 : twoGenBasis K 0 * twoGenBasis K 2 = twoGenBasis K 3 := by
    ext k; fin_cases k <;> simp
  have hmul03 : twoGenBasis K 0 * twoGenBasis K 3 = twoGenBasis K 4 := by
    ext k; fin_cases k <;> simp
  have hmul12 : twoGenBasis K 1 * twoGenBasis K 2 = twoGenBasis K 4 := by
    ext k; fin_cases k <;> simp
  have hmul13 : twoGenBasis K 1 * twoGenBasis K 3 = twoGenBasis K 5 := by
    ext k; fin_cases k <;> simp
  have h00 := TauCeti.derivationLieAlgebra.leibniz D (twoGenBasis K 0) (twoGenBasis K 0)
  change d (twoGenBasis K 0 * twoGenBasis K 0) =
    d (twoGenBasis K 0) * twoGenBasis K 0 + twoGenBasis K 0 * d (twoGenBasis K 0) at h00
  rw [hmul00, map_zero] at h00
  have hd10 : (d (twoGenBasis K 0)).toFun 1 = 0 := by
    have hc : 0 = (d (twoGenBasis K 0)).toFun 1 + (d (twoGenBasis K 0)).toFun 1 := by
      simpa using congrArg (fun z : TwoGenCommSixAlg K ↦ z.toFun 2) h00
    exact cancel_two_eq_zero h2 hc.symm
  have hd20 : (d (twoGenBasis K 0)).toFun 2 = 0 := by
    have hc : 0 = (d (twoGenBasis K 0)).toFun 2 + (d (twoGenBasis K 0)).toFun 2 := by
      simpa using congrArg (fun z : TwoGenCommSixAlg K ↦ z.toFun 3) h00
    exact cancel_two_eq_zero h2 hc.symm
  have hd30 : (d (twoGenBasis K 0)).toFun 3 = 0 := by
    have hc : 0 = (d (twoGenBasis K 0)).toFun 3 + (d (twoGenBasis K 0)).toFun 3 := by
      simpa using congrArg (fun z : TwoGenCommSixAlg K ↦ z.toFun 4) h00
    exact cancel_two_eq_zero h2 hc.symm
  have h11 := TauCeti.derivationLieAlgebra.leibniz D (twoGenBasis K 1) (twoGenBasis K 1)
  change d (twoGenBasis K 1 * twoGenBasis K 1) =
    d (twoGenBasis K 1) * twoGenBasis K 1 + twoGenBasis K 1 * d (twoGenBasis K 1) at h11
  rw [hmul11, map_zero] at h11
  have hd01 : (d (twoGenBasis K 1)).toFun 0 = 0 := by
    have hc : 0 = (d (twoGenBasis K 1)).toFun 0 + (d (twoGenBasis K 1)).toFun 0 := by
      simpa using congrArg (fun z : TwoGenCommSixAlg K ↦ z.toFun 2) h11
    exact cancel_two_eq_zero h2 hc.symm
  have hd21 : (d (twoGenBasis K 1)).toFun 2 = 0 := by
    have hc : 0 = (d (twoGenBasis K 1)).toFun 2 + (d (twoGenBasis K 1)).toFun 2 := by
      simpa using congrArg (fun z : TwoGenCommSixAlg K ↦ z.toFun 4) h11
    exact cancel_two_eq_zero h2 hc.symm
  have hd31 : (d (twoGenBasis K 1)).toFun 3 = 0 := by
    have hc : 0 = (d (twoGenBasis K 1)).toFun 3 + (d (twoGenBasis K 1)).toFun 3 := by
      simpa using congrArg (fun z : TwoGenCommSixAlg K ↦ z.toFun 5) h11
    exact cancel_two_eq_zero h2 hc.symm
  let β : K := (d (twoGenBasis K 1)).toFun 1
  have he2 : d (twoGenBasis K 2) = (α + β) • twoGenBasis K 2 := by
    have h01 := TauCeti.derivationLieAlgebra.leibniz D (twoGenBasis K 0) (twoGenBasis K 1)
    change d (twoGenBasis K 0 * twoGenBasis K 1) =
      d (twoGenBasis K 0) * twoGenBasis K 1 + twoGenBasis K 0 * d (twoGenBasis K 1) at h01
    rw [hmul01] at h01
    ext k; fin_cases k <;> simp [h01, α, β, hd10, hd20, hd30, hd01, hd21, hd31]
  have he3 : d (twoGenBasis K 3) = (2 * α + β) • twoGenBasis K 3 := by
    have h02 := TauCeti.derivationLieAlgebra.leibniz D (twoGenBasis K 0) (twoGenBasis K 2)
    change d (twoGenBasis K 0 * twoGenBasis K 2) =
      d (twoGenBasis K 0) * twoGenBasis K 2 + twoGenBasis K 0 * d (twoGenBasis K 2) at h02
    rw [hmul02, he2] at h02
    ext k; fin_cases k <;> simp [h02, α, hd10, hd20, hd30]; ring
  have he4a : d (twoGenBasis K 4) = (3 * α + β) • twoGenBasis K 4 := by
    have h03 := TauCeti.derivationLieAlgebra.leibniz D (twoGenBasis K 0) (twoGenBasis K 3)
    change d (twoGenBasis K 0 * twoGenBasis K 3) =
      d (twoGenBasis K 0) * twoGenBasis K 3 + twoGenBasis K 0 * d (twoGenBasis K 3) at h03
    rw [hmul03, he3] at h03
    ext k; fin_cases k <;> simp [h03, α, hd10, hd20, hd30]; ring
  have he4b : d (twoGenBasis K 4) = (α + 2 * β) • twoGenBasis K 4 := by
    have h12 := TauCeti.derivationLieAlgebra.leibniz D (twoGenBasis K 1) (twoGenBasis K 2)
    change d (twoGenBasis K 1 * twoGenBasis K 2) =
      d (twoGenBasis K 1) * twoGenBasis K 2 + twoGenBasis K 1 * d (twoGenBasis K 2) at h12
    rw [hmul12, he2] at h12
    ext k; fin_cases k <;> simp [h12, β, hd01, hd21, hd31]; ring
  have hβ : β = 2 * α := by
    have hc := congrArg (fun z : TwoGenCommSixAlg K ↦ z.toFun 4) (he4a.symm.trans he4b)
    simp only [TwoGenCommSixAlg.toFun_smul, twoGenBasis_toFun, ↓reduceIte, smul_eq_mul,
      mul_one] at hc
    linear_combination -hc
  have he5 : d (twoGenBasis K 5) = (6 * α) • twoGenBasis K 5 := by
    have h13 := TauCeti.derivationLieAlgebra.leibniz D (twoGenBasis K 1) (twoGenBasis K 3)
    change d (twoGenBasis K 1 * twoGenBasis K 3) =
      d (twoGenBasis K 1) * twoGenBasis K 3 + twoGenBasis K 1 * d (twoGenBasis K 3) at h13
    rw [hmul13, he3, hβ] at h13
    ext k; fin_cases k <;> simp [h13, β, hβ, hd01, hd21, hd31]; ring
  apply TauCeti.derivationLieAlgebra.ext
  intro x
  rw [eq_sum_twoGenBasis x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  change d (twoGenBasis K i) = twoGenCommSixDerivMap α a₅₁ a₅₂ a₆₁ a₆₂ (twoGenBasis K i)
  fin_cases i
  · ext k; fin_cases k <;> simp [α, a₅₁, a₆₁, hd10, hd20, hd30]
  · ext k; fin_cases k <;> simp [β, hβ, a₅₂, a₆₂, hd01, hd21, hd31]
  · ext k; fin_cases k <;> simp [he2, hβ]; ring
  · ext k; fin_cases k <;> simp [he3, hβ]; ring
  · ext k; fin_cases k <;> simp [he4a, hβ]; ring
  · ext k; fin_cases k <;> simp [he5]

/-- `TwoGenCommSixAlg K` over a field with `(2 : K) ≠ 0` admits no proper local derivations. -/
theorem not_isProperLocalDerivation_twoGenCommSixAlg {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0)
    (Δ : TwoGenCommSixAlg K →ₗ[K] TwoGenCommSixAlg K) :
    ¬ NonAssocAlg.IsProperLocalDerivation Δ := by
  intro hΔ
  obtain ⟨D0, hD0⟩ := hΔ.1 (twoGenBasis K 0)
  obtain ⟨α0, a₅₁0, a₅₂0, a₆₁0, a₆₂0, rfl⟩ :=
    eq_twoGenCommSixDeriv_of_mem_derivationLieAlgebra h2 D0
  let μ₁ : K := α0
  let b₅₁ : K := a₅₁0
  let b₆₁ : K := a₆₁0
  have hΔ0 : Δ (twoGenBasis K 0) = twoGenCommSixDerivMap μ₁ b₅₁ 0 b₆₁ 0 (twoGenBasis K 0) := by
    rw [hD0]; ext k; fin_cases k <;> simp [μ₁, b₅₁, b₆₁]
  obtain ⟨D1, hD1⟩ := hΔ.1 (twoGenBasis K 1)
  obtain ⟨α1, a₅₁1, a₅₂1, a₆₁1, a₆₂1, rfl⟩ :=
    eq_twoGenCommSixDeriv_of_mem_derivationLieAlgebra h2 D1
  let μ₂ : K := 2 * α1
  let b₅₂ : K := a₅₂1
  let b₆₂ : K := a₆₂1
  have hΔ1 : Δ (twoGenBasis K 1) =
      μ₂ • twoGenBasis K 1 + b₅₂ • twoGenBasis K 4 + b₆₂ • twoGenBasis K 5 := by
    rw [hD1]; ext k; fin_cases k <;> simp [μ₂, b₅₂, b₆₂]
  obtain ⟨D2, hD2⟩ := hΔ.1 (twoGenBasis K 2)
  obtain ⟨α2, a₅₁2, a₅₂2, a₆₁2, a₆₂2, rfl⟩ :=
    eq_twoGenCommSixDeriv_of_mem_derivationLieAlgebra h2 D2
  let μ₃ : K := 3 * α2
  have hΔ2 : Δ (twoGenBasis K 2) = μ₃ • twoGenBasis K 2 := by
    rw [hD2]; ext k; fin_cases k <;> simp [μ₃]
  obtain ⟨D3, hD3⟩ := hΔ.1 (twoGenBasis K 3)
  obtain ⟨α3, a₅₁3, a₅₂3, a₆₁3, a₆₂3, rfl⟩ :=
    eq_twoGenCommSixDeriv_of_mem_derivationLieAlgebra h2 D3
  let μ₄ : K := 4 * α3
  have hΔ3 : Δ (twoGenBasis K 3) = μ₄ • twoGenBasis K 3 := by
    rw [hD3]; ext k; fin_cases k <;> simp [μ₄]
  obtain ⟨D4, hD4⟩ := hΔ.1 (twoGenBasis K 4)
  obtain ⟨α4, a₅₁4, a₅₂4, a₆₁4, a₆₂4, rfl⟩ :=
    eq_twoGenCommSixDeriv_of_mem_derivationLieAlgebra h2 D4
  let μ₅ : K := 5 * α4
  have hΔ4 : Δ (twoGenBasis K 4) = μ₅ • twoGenBasis K 4 := by
    rw [hD4]; ext k; fin_cases k <;> simp [μ₅]
  obtain ⟨D5, hD5⟩ := hΔ.1 (twoGenBasis K 5)
  obtain ⟨α5, a₅₁5, a₅₂5, a₆₁5, a₆₂5, rfl⟩ :=
    eq_twoGenCommSixDeriv_of_mem_derivationLieAlgebra h2 D5
  let μ₆ : K := 6 * α5
  have hΔ5 : Δ (twoGenBasis K 5) = μ₆ • twoGenBasis K 5 := by
    rw [hD5]; ext k; fin_cases k <;> simp [μ₆]
  obtain ⟨Dx, hDx⟩ :=
    hΔ.1 (twoGenBasis K 0 + twoGenBasis K 1 + twoGenBasis K 2 + twoGenBasis K 3)
  obtain ⟨αx, a₅₁x, a₅₂x, a₆₁x, a₆₂x, rfl⟩ :=
    eq_twoGenCommSixDeriv_of_mem_derivationLieAlgebra h2 Dx
  simp only [map_add, hΔ0, hΔ1, hΔ2, hΔ3, twoGenCommSixDeriv_apply] at hDx
  have hαx : μ₁ = αx := by
    have hc := congrArg (fun z : TwoGenCommSixAlg K ↦ z.toFun 0) hDx
    simpa [μ₁] using hc
  have hμ₂ : μ₂ = 2 * μ₁ := by
    have hc : μ₂ = 2 * αx := by simpa using congrArg (fun z : TwoGenCommSixAlg K ↦ z.toFun 1) hDx
    rwa [← hαx] at hc
  have hμ₃ : μ₃ = 3 * μ₁ := by
    have hc : μ₃ = 3 * αx := by simpa using congrArg (fun z : TwoGenCommSixAlg K ↦ z.toFun 2) hDx
    rwa [← hαx] at hc
  have hμ₄ : μ₄ = 4 * μ₁ := by
    have hc : μ₄ = 4 * αx := by simpa using congrArg (fun z : TwoGenCommSixAlg K ↦ z.toFun 3) hDx
    rwa [← hαx] at hc
  obtain ⟨Dy, hDy⟩ := hΔ.1 (twoGenBasis K 3 + twoGenBasis K 4 + twoGenBasis K 5)
  obtain ⟨αy, a₅₁y, a₅₂y, a₆₁y, a₆₂y, rfl⟩ :=
    eq_twoGenCommSixDeriv_of_mem_derivationLieAlgebra h2 Dy
  simp only [map_add, hΔ3, hΔ4, hΔ5, twoGenCommSixDeriv_apply] at hDy
  have hαy : αy = μ₁ := by
    have hc : μ₄ = 4 * αy := by simpa using congrArg (fun z : TwoGenCommSixAlg K ↦ z.toFun 3) hDy
    have h4 : (4 : K) * αy = (4 : K) * μ₁ := by rw [hμ₄] at hc; exact hc.symm
    have h4ne : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by ring
      rw [this]
      exact mul_ne_zero h2 h2
    exact mul_left_cancel₀ h4ne h4
  have hμ₅ : μ₅ = 5 * μ₁ := by
    have hc : μ₅ = 5 * αy := by simpa using congrArg (fun z : TwoGenCommSixAlg K ↦ z.toFun 4) hDy
    rwa [hαy] at hc
  have hμ₆ : μ₆ = 6 * μ₁ := by
    have hc : μ₆ = 6 * αy := by simpa using congrArg (fun z : TwoGenCommSixAlg K ↦ z.toFun 5) hDy
    rwa [hαy] at hc
  refine hΔ.2 ⟨twoGenCommSixDeriv μ₁ b₅₁ b₅₂ b₆₁ b₆₂, LinearMap.ext fun x ↦ ?_⟩
  rw [eq_sum_twoGenBasis x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul]
  congr 1
  fin_cases i <;> dsimp
  · rw [twoGenCommSixDeriv_apply, hΔ0]
    ext k; fin_cases k <;> simp [μ₁, b₅₁, b₆₁]
  · rw [twoGenCommSixDeriv_apply, hΔ1]
    ext k; fin_cases k <;> simp [μ₂, hμ₂, b₅₂, b₆₂]
  · rw [twoGenCommSixDeriv_apply, hΔ2]
    ext k; fin_cases k <;> simp [μ₃, hμ₃]
  · rw [twoGenCommSixDeriv_apply, hΔ3]
    ext k; fin_cases k <;> simp [μ₄, hμ₄]
  · rw [twoGenCommSixDeriv_apply, hΔ4]
    ext k; fin_cases k <;> simp [μ₅, hμ₅]
  · rw [twoGenCommSixDeriv_apply, hΔ5]
    ext k; fin_cases k <;> simp [μ₆, hμ₆]

/-- `TwoGenCommSixAlg ℂ` admits no proper local derivations. -/
theorem not_isProperLocalDerivation_twoGenCommSixAlg_complex
    (Δ : TwoGenCommSixAlg ℂ →ₗ[ℂ] TwoGenCommSixAlg ℂ) :
    ¬ NonAssocAlg.IsProperLocalDerivation Δ :=
  not_isProperLocalDerivation_twoGenCommSixAlg two_ne_zero Δ

end TwoGenCommSixDerivations

end TwoGenCommSixAlgebra

end Papers.arxiv_2405_04209

end
