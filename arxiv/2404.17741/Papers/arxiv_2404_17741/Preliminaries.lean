module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: P. Ye. Minaiev, O. O. Pypka, and
I. V. Shyshenko, "On some relationships between the center and the derived subalgebra in
Poisson (2-3)-algebras", arXiv:2404.17741 (v1), https://arxiv.org/abs/2404.17741v1.
Original paper copyright (c) 2024 P. Ye. Minaiev, O. O. Pypka, and I. V. Shyshenko, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Algebra.Lie.NambuPoisson.Basic
public import Mathlib.RingTheory.Ideal.Span

/-!
# Preliminary Results on Poisson $(2\text{-}3)$-Algebras

This module formalizes Section 2 ("Preliminary results.") of P. Ye. Minaiev, O. O. Pypka, and
I. V. Shyshenko, *On some relationships between the center and the derived subalgebra in Poisson
$(2\text{-}3)$-algebras* (`arXiv:2404.17741v1`), over an arbitrary base field `F`:

1. **Alternating polarization chain and middle/right Leibniz identities**: the six-term sign chain
   relating all permutations of `⁅a, b, c⁆` together with the ternary derivation rules in the
   second and third slots on not-necessarily-unital Poisson $(2\text{-}3)$-algebras.
2. **Finite-product and positive-power derivation formulas**: both non-unital formulations (using
   `nonUnitalProd`, `nonUnitalPow`, and the canonical `Unitization F P` action on `P`) and unital
   formulations (using standard `∏` and `^`), plus explicit binary-product and common-left-factor
   ternary bracket expansions.
3. **Unitalization embedding**: existence of a unital Poisson $(2\text{-}3)$-algebra extension and
   an injective homomorphism whose image is an ideal, realized concretely by `Unitization F A`.
4. **Subspace, subalgebra, and ideal calculus**: finite-sum characterizations of product and
   bracket subspaces, closure of `A + B` and `AB` as subalgebras or ideals, existence of proper
   nonzero maximal ideals in nontrivial non-simple unital Poisson $(2\text{-}3)$-algebras, and the
   principal right-multiple subalgebra `aP`.
5. **Center and idempotents**: subalgebra and $3$-Lie ideal structure of the center and
   characteristic-free centrality of every idempotent element (and hence of `1`).

## Main declarations

* `NambuPoissonAlgebra.lie3_cyclic_and_neg_swap_chain`,
  `NambuPoissonAlgebra.lie3_derivation_mid`, `NambuPoissonAlgebra.lie3_derivation_right`:
  six-term permutation sign chain and middle/third-slot Leibniz rules.
* `NambuPoissonAlgebra.lie3_nonUnitalProd_slot_one`,
  `NambuPoissonAlgebra.lie3_nonUnitalProd_slot_two`,
  `NambuPoissonAlgebra.lie3_nonUnitalProd_slot_three`,
  `NambuPoissonAlgebra.lie3_nonUnitalProd_all_slots`,
  `NambuPoissonAlgebra.lie3_nonUnitalPow_all_slots`: non-unital finite-product and positive-power
  derivation rules.
* `NambuPoissonAlgebra.lie3_finProd_slot_one`, `NambuPoissonAlgebra.lie3_finProd_slot_two`,
  `NambuPoissonAlgebra.lie3_finProd_slot_three`, `NambuPoissonAlgebra.lie3_finProd_all_slots`,
  `NambuPoissonAlgebra.lie3_pow_all_slots`: unital finite-product and positive-power derivation
  rules.
* `NambuPoissonAlgebra.exists_unital_extension_carrier`,
  `NambuPoissonAlgebra.exists_unital_extension_monomorphism`,
  `NambuPoissonAlgebra.unitization_inr_injective_and_ideal_range`: unitalization of an arbitrary
  Poisson $(2\text{-}3)$-algebra over a field.
* `NambuPoissonAlgebra.mem_mulSubmodule_iff_sum_fin`,
  `NambuPoissonAlgebra.mem_bracketSubmodule_iff_sum_fin`,
  `NambuPoissonAlgebra.subalgebra_add_ideal_exists`,
  `NambuPoissonAlgebra.subalgebra_mul_ideal_exists`,
  `NambuPoissonAlgebra.ideal_add_ideal_exists`,
  `NambuPoissonAlgebra.ideal_mul_ideal_exists`,
  `NambuPoissonAlgebra.exists_proper_nonzero_maximal_ideal_of_not_simple`,
  `NambuPoissonAlgebra.principalMul_subalgebra_and_assoc_ideal`,
  `NambuPoissonAlgebra.principalMulSubalgebra_coe_eq_ideal_span`: subspace finite-sum
  representations, subalgebra/ideal closure operations, maximal ideals, and principal multiples.
* `NambuPoissonAlgebra.exists_center_lie3Ideal`,
  `NambuPoissonAlgebra.exists_center_nambuPoissonSubalgebra`,
  `NambuPoissonAlgebra.mem_center_of_isIdempotentElem`,
  `NambuPoissonAlgebra.one_mem_center_field`: center structure and centrality of idempotents.

## Source correspondence

From Section 2 (`lines 65–487`) of `main.tex`:
* Lemma 2.1 (`\label{L2.1}`, `lines 68–104`): `lie3_cyclic_and_neg_swap_chain`,
  `lie3_derivation_mid`, `lie3_derivation_right`.
* Lemma 2.2 (`\label{L2.2}`, `lines 106–151`): `lie3_nonUnitalProd_slot_one`,
  `lie3_nonUnitalProd_slot_two`, `lie3_nonUnitalProd_slot_three`,
  `lie3_nonUnitalProd_all_slots`, `lie3_nonUnitalPow_all_slots`, `lie3_finProd_slot_one`,
  `lie3_finProd_slot_two`, `lie3_finProd_slot_three`, `lie3_finProd_all_slots`,
  `lie3_pow_all_slots`, `lie3_mul_pair_all_slots`, `lie3_left_mul_common_factor`.
* Proposition 2.3 (`\label{P2.3}`, `lines 166–344`): `exists_unital_extension_carrier`,
  `exists_unital_extension_monomorphism`, `unitization_inr_injective_and_ideal_range`.
* Subspace spans (`lines 346–360`) and Proposition 2.4 (`\label{P2.4}`, `lines 361–445`):
  `mem_subalgebra_addIdeal_iff`, `mem_mulSubmodule_iff_sum_fin`,
  `mem_bracketSubmodule_iff_sum_fin`, `subalgebra_addIdeal_toSubmodule_eq`,
  `subalgebra_add_ideal_exists`, `subalgebra_mul_ideal_exists`, `ideal_add_ideal_exists`,
  `ideal_mul_ideal_exists`, `exists_proper_nonzero_maximal_ideal_of_not_simple`,
  `principalMul_subalgebra_and_assoc_ideal`, `principalMulSubalgebra_coe_eq_ideal_span`.
* Center remark (`line 449`) and Proposition 2.5 (`\label{P2.5}`, `lines 451–486`):
  `exists_center_lie3Ideal`, `exists_center_nambuPoissonSubalgebra`,
  `mem_center_of_isIdempotentElem`, `one_mem_center_field`, `algebraMap_mem_center_field`.

## Formalization notes

* **Product and power indexing**: Lemma 2.2 is stated prior to Proposition 2.3
  (before adjoining a multiplicative identity), with positive integer indices `k, s, t ≥ 1`
  (`lines 133–136`) and stacked product subscript denoting the product of the three separate
  deleted products (`lines 142–150`, `401–404`). Both non-unital formulations (via
  `Unitization F P` acting on `P`) and unital formulations (with explicit `1 ≤ k`, `1 ≤ s`,
  `1 ≤ t` in item `(v)` guarding truncated natural subtraction) are provided.
* **Standing unitality and nontriviality (`\label{P2.4}` `(v)`)**: The Zorn's-lemma proof
  (`lines 424–426`) uses the standing unitality reduction from `line 344` (`1_P ∉ A` for proper
  ideals `A`) and tacit `P ≠ {0}`; both `[CommRing P] [Algebra F P]` and `[Nontrivial P]` are
  made explicit on `exists_proper_nonzero_maximal_ideal_of_not_simple`.

## Formalization Notes

None.
-/

public section

open PaperLib
open PaperLib.NambuPoissonAlgebra PaperLib.IsNambuPoissonAlgebra
open scoped TernaryBracket IsNambuPoissonAlgebra NambuPoissonAlgebra Unitization

namespace NambuPoissonAlgebra

/-! ### 1. Alternating Permutation Chain and Three-Slot Leibniz Rules -/

section AlternatingAndLeibniz

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
  [TernaryBracket P] [IsNambuPoissonAlgebra F P]
include F

/-- In any Poisson $(2\text{-}3)$-algebra over a field, even cyclic permutations preserve the
ternary bracket and odd permutations negate it along the six-term chain
`⁅a, b, c⁆ = ⁅b, c, a⁆ = ⁅c, a, b⁆ = -⁅a, c, b⁆ = -⁅b, a, c⁆ = -⁅c, b, a⁆`. -/
theorem lie3_cyclic_and_neg_swap_chain (a b c : P) :
    ⁅a, b, c⁆ = ⁅b, c, a⁆ ∧ ⁅b, c, a⁆ = ⁅c, a, b⁆ ∧ ⁅c, a, b⁆ = -⁅a, c, b⁆ ∧
      -⁅a, c, b⁆ = -⁅b, a, c⁆ ∧ -⁅b, a, c⁆ = -⁅c, b, a⁆ := by
  have hswap12 : ⁅b, a, c⁆ = -⁅a, b, c⁆ := lie3_swap_left_mid a b c
  have hswap13 : ⁅c, b, a⁆ = -⁅a, b, c⁆ := lie3_swap_left_right a b c
  have hswap23 : ⁅a, c, b⁆ = -⁅a, b, c⁆ := lie3_swap_mid_right a b c
  have hcyc1 : ⁅b, c, a⁆ = ⁅a, b, c⁆ := lie3_cyclic a b c
  have hcyc2 : ⁅c, a, b⁆ = ⁅a, b, c⁆ := lie3_cyclic_twice a b c
  refine ⟨hcyc1.symm, hcyc1.trans hcyc2.symm, ?_, ?_, ?_⟩
  · rw [hcyc2, hswap23, neg_neg]
  · rw [hswap23, hswap12]
  · rw [hswap12, hswap13]

/-- Middle-slot ternary Leibniz derivation identity
`⁅a, b₁ * b₂, c⁆ = b₂ * ⁅a, b₁, c⁆ + b₁ * ⁅a, b₂, c⁆` in a not-necessarily-unital Poisson
$(2\text{-}3)$-algebra over a field. -/
theorem lie3_derivation_mid (a b₁ b₂ c : P) :
    ⁅a, b₁ * b₂, c⁆ = b₂ * ⁅a, b₁, c⁆ + b₁ * ⁅a, b₂, c⁆ := by
  rw [← lie3_cyclic a (b₁ * b₂) c, leibniz_lie3 (R := F) b₁ b₂ c a,
    lie3_cyclic a b₁ c, lie3_cyclic a b₂ c]

/-- Third-slot ternary Leibniz derivation identity
`⁅a, b, c₁ * c₂⁆ = c₂ * ⁅a, b, c₁⁆ + c₁ * ⁅a, b, c₂⁆` in a not-necessarily-unital Poisson
$(2\text{-}3)$-algebra over a field. -/
theorem lie3_derivation_right (a b c₁ c₂ : P) :
    ⁅a, b, c₁ * c₂⁆ = c₂ * ⁅a, b, c₁⁆ + c₁ * ⁅a, b, c₂⁆ := by
  rw [← lie3_cyclic_twice a b (c₁ * c₂), leibniz_lie3 (R := F) c₁ c₂ a b,
    lie3_cyclic_twice a b c₁, lie3_cyclic_twice a b c₂]

/-- Eight-term expansion of the ternary bracket of three binary products
`⁅a₁ * b₁, c₁ * d₁, h₁ * k₁⁆` in a not-necessarily-unital Poisson $(2\text{-}3)$-algebra over a
field. -/
theorem lie3_mul_pair_all_slots (a₁ b₁ c₁ d₁ h₁ k₁ : P) :
    ⁅a₁ * b₁, c₁ * d₁, h₁ * k₁⁆ =
      b₁ * d₁ * k₁ * ⁅a₁, c₁, h₁⁆ + b₁ * d₁ * h₁ * ⁅a₁, c₁, k₁⁆ +
      b₁ * c₁ * k₁ * ⁅a₁, d₁, h₁⁆ + b₁ * c₁ * h₁ * ⁅a₁, d₁, k₁⁆ +
      a₁ * d₁ * k₁ * ⁅b₁, c₁, h₁⁆ + a₁ * d₁ * h₁ * ⁅b₁, c₁, k₁⁆ +
      a₁ * c₁ * k₁ * ⁅b₁, d₁, h₁⁆ + a₁ * c₁ * h₁ * ⁅b₁, d₁, k₁⁆ := by
  rw [leibniz_lie3 (R := F) a₁ b₁ (c₁ * d₁) (h₁ * k₁),
    lie3_derivation_mid (F := F) a₁ c₁ d₁ (h₁ * k₁),
    lie3_derivation_mid (F := F) b₁ c₁ d₁ (h₁ * k₁),
    lie3_derivation_right (F := F) a₁ c₁ h₁ k₁,
    lie3_derivation_right (F := F) a₁ d₁ h₁ k₁,
    lie3_derivation_right (F := F) b₁ c₁ h₁ k₁,
    lie3_derivation_right (F := F) b₁ d₁ h₁ k₁]
  simp only [mul_add, ← mul_assoc, ← add_assoc]

/-- Common-left-factor ternary bracket identity factoring `a` out of `⁅a * b₁, a * b₂, a * b₃⁆` in
any not-necessarily-unital Poisson $(2\text{-}3)$-algebra over a field. -/
theorem lie3_left_mul_common_factor (a b₁ b₂ b₃ : P) :
    ⁅a * b₁, a * b₂, a * b₃⁆ =
      a * (a * b₁ * ⁅a, b₂, b₃⁆ + a * b₂ * ⁅b₁, a, b₃⁆ +
        a * b₃ * ⁅b₁, b₂, a⁆ + a * a * ⁅b₁, b₂, b₃⁆) := by
  rw [lie3_mul_pair_all_slots (F := F) a b₁ a b₂ a b₃, lie3_self_left_mid, lie3_self_left_mid,
    lie3_self_left_right, lie3_self_mid_right, mul_zero, mul_zero, mul_zero, mul_zero,
    zero_add, zero_add, zero_add, add_zero]
  have h1 : b₁ * a * a * ⁅a, b₂, b₃⁆ = a * (a * b₁ * ⁅a, b₂, b₃⁆) := by
    rw [mul_comm b₁ a, mul_assoc a b₁ a, mul_comm b₁ a, mul_assoc a (a * b₁)]
  have h2 : a * b₂ * a * ⁅b₁, a, b₃⁆ = a * (a * b₂ * ⁅b₁, a, b₃⁆) := by
    rw [mul_assoc a b₂ a, mul_comm b₂ a, mul_assoc a (a * b₂)]
  have h3 : a * a * b₃ * ⁅b₁, b₂, a⁆ = a * (a * b₃ * ⁅b₁, b₂, a⁆) := by
    rw [mul_assoc a a b₃, mul_assoc a (a * b₃)]
  have h4 : a * a * a * ⁅b₁, b₂, b₃⁆ = a * (a * a * ⁅b₁, b₂, b₃⁆) := by
    rw [mul_assoc a a a, mul_assoc a (a * a)]
  rw [h1, h2, h3, h4]
  simp only [← mul_add]

end AlternatingAndLeibniz

/-! ### 2. Finite-Product and Positive-Power Derivation Formulas -/

section NonUnitalProductAndPower

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
  [TernaryBracket P] [IsNambuPoissonAlgebra F P]

/-- Non-unital finite-product derivation rule in the first slot of a Poisson $(2\text{-}3)$-algebra
over a field `F`, expressed via the canonical action of `Unitization F P` on `P`. -/
theorem lie3_nonUnitalProd_slot_one {k : ℕ} (a : Fin (k + 1) → P) (b c : P) :
    ⁅nonUnitalProd a, b, c⁆ =
      ∑ i, (∏ τ ∈ Finset.univ.erase i, (a τ : Unitization F P)) • ⁅a i, b, c⁆ :=
  lie3_nonUnitalProd_left F a b c

/-- Non-unital finite-product derivation rule in the middle slot of a Poisson $(2\text{-}3)$-algebra
over a field `F`, expressed via the canonical action of `Unitization F P` on `P`. -/
theorem lie3_nonUnitalProd_slot_two {s : ℕ} (a : P) (b : Fin (s + 1) → P) (c : P) :
    ⁅a, nonUnitalProd b, c⁆ =
      ∑ j, (∏ μ ∈ Finset.univ.erase j, (b μ : Unitization F P)) • ⁅a, b j, c⁆ :=
  lie3_nonUnitalProd_mid F a b c

/-- Non-unital finite-product derivation rule in the third slot of a Poisson $(2\text{-}3)$-algebra
over a field `F`, expressed via the canonical action of `Unitization F P` on `P`. -/
theorem lie3_nonUnitalProd_slot_three {t : ℕ} (a b : P) (c : Fin (t + 1) → P) :
    ⁅a, b, nonUnitalProd c⁆ =
      ∑ r, (∏ ν ∈ Finset.univ.erase r, (c ν : Unitization F P)) • ⁅a, b, c r⁆ :=
  lie3_nonUnitalProd_right F a b c

/-- Non-unital simultaneous three-slot finite-product derivation formula in a Poisson
$(2\text{-}3)$-algebra over a field `F`, expressed via `Unitization F P`. -/
theorem lie3_nonUnitalProd_all_slots {k s t : ℕ} (a : Fin (k + 1) → P)
    (b : Fin (s + 1) → P) (c : Fin (t + 1) → P) :
    ⁅nonUnitalProd a, nonUnitalProd b, nonUnitalProd c⁆ =
      ∑ i, ∑ j, ∑ r,
        ((∏ τ ∈ Finset.univ.erase i, (a τ : Unitization F P)) *
         (∏ μ ∈ Finset.univ.erase j, (b μ : Unitization F P)) *
         (∏ ν ∈ Finset.univ.erase r, (c ν : Unitization F P))) • ⁅a i, b j, c r⁆ :=
  lie3_nonUnitalProd_prod_prod F a b c

/-- Non-unital positive-power derivation identity for `nonUnitalPow` in all three slots of a
Poisson $(2\text{-}3)$-algebra over a field `F`, expressed via `Unitization F P`. -/
theorem lie3_nonUnitalPow_all_slots (a b c : P) (k s t : ℕ) :
    ⁅nonUnitalPow a k, nonUnitalPow b s, nonUnitalPow c t⁆ =
      ((k + 1) * (s + 1) * (t + 1)) •
        (((a : Unitization F P) ^ k * (b : Unitization F P) ^ s * (c : Unitization F P) ^ t) •
          ⁅a, b, c⁆) :=
  lie3_nonUnitalPow F a b c k s t

end NonUnitalProductAndPower

section UnitalProductAndPower

variable {F P : Type*} [Field F] [CommRing P] [Algebra F P]
  [TernaryBracket P] [IsNambuPoissonAlgebra F P]
include F

/-- Finite-product derivation rule in the first slot of a unital Poisson $(2\text{-}3)$-algebra
over a field. -/
theorem lie3_finProd_slot_one {k : ℕ} (a : Fin k → P) (b c : P) :
    ⁅∏ i, a i, b, c⁆ = ∑ i, (∏ τ ∈ Finset.univ.erase i, a τ) * ⁅a i, b, c⁆ :=
  lie3_prod_left (R := F) a b c

/-- Finite-product derivation rule in the middle slot of a unital Poisson $(2\text{-}3)$-algebra
over a field. -/
theorem lie3_finProd_slot_two {s : ℕ} (a : P) (b : Fin s → P) (c : P) :
    ⁅a, ∏ j, b j, c⁆ = ∑ j, (∏ μ ∈ Finset.univ.erase j, b μ) * ⁅a, b j, c⁆ :=
  lie3_prod_mid (R := F) a b c

/-- Finite-product derivation rule in the third slot of a unital Poisson $(2\text{-}3)$-algebra
over a field. -/
theorem lie3_finProd_slot_three {t : ℕ} (a b : P) (c : Fin t → P) :
    ⁅a, b, ∏ r, c r⁆ = ∑ r, (∏ ν ∈ Finset.univ.erase r, c ν) * ⁅a, b, c r⁆ :=
  lie3_prod_right (R := F) a b c

/-- Simultaneous three-slot finite-product derivation formula in a unital Poisson
$(2\text{-}3)$-algebra over a field. -/
theorem lie3_finProd_all_slots {k s t : ℕ} (a : Fin k → P) (b : Fin s → P) (c : Fin t → P) :
    ⁅∏ i, a i, ∏ j, b j, ∏ r, c r⁆ =
      ∑ i, ∑ j, ∑ r,
        (∏ τ ∈ Finset.univ.erase i, a τ) * (∏ μ ∈ Finset.univ.erase j, b μ) *
        (∏ ν ∈ Finset.univ.erase r, c ν) * ⁅a i, b j, c r⁆ :=
  lie3_prod_prod_prod (R := F) a b c

/-- Positive-power derivation formula
`⁅a ^ k, b ^ s, c ^ t⁆ = (k * s * t) • (a ^ (k - 1) * b ^ (s - 1) * c ^ (t - 1) * ⁅a, b, c⁆)` for
positive exponents `1 ≤ k`, `1 ≤ s`, `1 ≤ t` in a unital Poisson $(2\text{-}3)$-algebra over a
field. -/
theorem lie3_pow_all_slots (a b c : P) {k s t : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ⁅a ^ k, b ^ s, c ^ t⁆ =
      (k * s * t) • (a ^ (k - 1) * b ^ (s - 1) * c ^ (t - 1) * ⁅a, b, c⁆) :=
  lie3_pow_pow_pow (R := F) a b c hk hs ht

end UnitalProductAndPower

/-! ### 3. Unitalization Embedding -/

section Unitalization

universe u v

/-- For any not-necessarily-unital Poisson $(2\text{-}3)$-algebra `A` over a field `F`, there
exists a unital commutative associative `F`-algebra `P` carrying a compatible Poisson
$(2\text{-}3)$-algebra structure. -/
theorem exists_unital_extension_carrier {F : Type u} {A : Type v} [Field F]
    [NonUnitalCommRing A] [Module F A] [TernaryBracket A] [IsNambuPoissonAlgebra F A] :
    ∃ (P : Type (max u v)) (_ : CommRing P) (_ : Algebra F P) (_ : TernaryBracket P),
      IsNambuPoissonAlgebra F P :=
  ⟨Unitization F A, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Any not-necessarily-unital Poisson $(2\text{-}3)$-algebra `A` over a field `F` embeds via an
injective homomorphism into a unital Poisson $(2\text{-}3)$-algebra `P` over `F` such that the
range of the embedding is a Poisson $(2\text{-}3)$-ideal of `P`. -/
theorem exists_unital_extension_monomorphism {F : Type u} {A : Type v} [Field F]
    [NonUnitalCommRing A] [Module F A] [TernaryBracket A] [IsNambuPoissonAlgebra F A] :
    ∃ (P : Type (max u v)) (_ : CommRing P) (_ : Algebra F P) (_ : TernaryBracket P)
      (_ : IsNambuPoissonAlgebra F P) (f : NambuPoissonHom F A P) (I : NambuPoissonIdeal F P),
      Function.Injective f ∧ (I : Set P) = Set.range f :=
  ⟨Unitization F A, inferInstance, inferInstance, inferInstance, inferInstance,
   Unitization.inrNambuPoissonHom F A, Unitization.inrRangeIdeal F A,
   Unitization.inrNambuPoissonHom_injective F A, Unitization.coe_inrRangeIdeal F A⟩

/-- Concrete unitalization theorem: for any Poisson $(2\text{-}3)$-algebra `A` over a field `F`,
the canonical embedding `Unitization.inrNambuPoissonHom F A` into `Unitization F A` is injective
and its range is a Poisson $(2\text{-}3)$-ideal of `Unitization F A`. -/
theorem unitization_inr_injective_and_ideal_range {F : Type u} {A : Type v} [Field F]
    [NonUnitalCommRing A] [Module F A] [TernaryBracket A] [IsNambuPoissonAlgebra F A] :
    Function.Injective (Unitization.inrNambuPoissonHom F A) ∧
      ∃ I : NambuPoissonIdeal F (Unitization F A),
        (I : Set (Unitization F A)) = Set.range (Unitization.inrNambuPoissonHom F A) :=
  ⟨Unitization.inrNambuPoissonHom_injective F A,
   Unitization.inrRangeIdeal F A, Unitization.coe_inrRangeIdeal F A⟩

end Unitalization

/-! ### 4. Subspace Spans, Subalgebra/Ideal Operations, and Maximal Ideals -/

section SubalgebraAndIdealOperations

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
  [TernaryBracket P] [IsNambuPoissonAlgebra F P]

/-- Every element of `mulSubmodule F A B` in a Poisson $(2\text{-}3)$-algebra over a field `F` is
a finite sum `∑ i, a i * b i` of pairwise products with `a i ∈ A` and `b i ∈ B`. -/
theorem mem_mulSubmodule_iff_sum_fin (A B : Submodule F P) {x : P} :
    x ∈ mulSubmodule F A B ↔
      ∃ (n : ℕ) (a b : Fin n → P), (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ ∑ i, a i * b i = x := by
  constructor
  · intro hx
    let S : Submodule F P :=
      { carrier := {y : P | ∃ (n : ℕ) (a b : Fin n → P),
          (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ ∑ i, a i * b i = y}
        zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, Finset.sum_empty⟩
        add_mem' := by
          rintro _ _ ⟨m, a₁, b₁, ha₁, hb₁, rfl⟩ ⟨n, a₂, b₂, ha₂, hb₂, rfl⟩
          refine ⟨m + n, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, ?_, ?_, ?_⟩
          · intro k
            exact Fin.addCases (motive := fun k ↦ Fin.addCases a₁ a₂ k ∈ A)
              (fun i ↦ by rw [Fin.addCases_left]; exact ha₁ i)
              (fun j ↦ by rw [Fin.addCases_right]; exact ha₂ j) k
          · intro k
            exact Fin.addCases (motive := fun k ↦ Fin.addCases b₁ b₂ k ∈ B)
              (fun i ↦ by rw [Fin.addCases_left]; exact hb₁ i)
              (fun j ↦ by rw [Fin.addCases_right]; exact hb₂ j) k
          · rw [Fin.sum_univ_add]
            simp only [Fin.addCases_left, Fin.addCases_right]
        smul_mem' := by
          rintro r _ ⟨n, a, b, ha, hb, rfl⟩
          refine ⟨n, fun i ↦ r • a i, b, fun i ↦ A.smul_mem r (ha i), hb, ?_⟩
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ smul_mul_assoc r (a i) (b i) }
    have hle : mulSubmodule F A B ≤ S := by
      rw [mulSubmodule_le]
      intro a ha b hb
      exact ⟨1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ ha, fun _ ↦ hb, Fin.sum_univ_one _⟩
    exact hle hx
  · rintro ⟨n, a, b, ha, hb, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ mul_mem_mulSubmodule (ha i) (hb i)

/-- Every element of `Lie3Algebra.bracketSubmodule F A B C` in a Poisson $(2\text{-}3)$-algebra
over a field `F` is a finite sum `∑ i, ⁅a i, b i, c i⁆` with `a i ∈ A`, `b i ∈ B`, `c i ∈ C`. -/
theorem mem_bracketSubmodule_iff_sum_fin (A B C : Submodule F P) {x : P} :
    x ∈ Lie3Algebra.bracketSubmodule F A B C ↔
      ∃ (n : ℕ) (a b c : Fin n → P),
        (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, c i ∈ C) ∧ ∑ i, ⁅a i, b i, c i⁆ = x := by
  constructor
  · intro hx
    let S : Submodule F P :=
      { carrier := {y : P | ∃ (n : ℕ) (a b c : Fin n → P),
          (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, c i ∈ C) ∧ ∑ i, ⁅a i, b i, c i⁆ = y}
        zero_mem' :=
          ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
           fun i ↦ i.elim0, Finset.sum_empty⟩
        add_mem' := by
          rintro _ _ ⟨m, a₁, b₁, c₁, ha₁, hb₁, hc₁, rfl⟩ ⟨n, a₂, b₂, c₂, ha₂, hb₂, hc₂, rfl⟩
          refine ⟨m + n, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, Fin.addCases c₁ c₂,
            ?_, ?_, ?_, ?_⟩
          · intro k
            exact Fin.addCases (motive := fun k ↦ Fin.addCases a₁ a₂ k ∈ A)
              (fun i ↦ by rw [Fin.addCases_left]; exact ha₁ i)
              (fun j ↦ by rw [Fin.addCases_right]; exact ha₂ j) k
          · intro k
            exact Fin.addCases (motive := fun k ↦ Fin.addCases b₁ b₂ k ∈ B)
              (fun i ↦ by rw [Fin.addCases_left]; exact hb₁ i)
              (fun j ↦ by rw [Fin.addCases_right]; exact hb₂ j) k
          · intro k
            exact Fin.addCases (motive := fun k ↦ Fin.addCases c₁ c₂ k ∈ C)
              (fun i ↦ by rw [Fin.addCases_left]; exact hc₁ i)
              (fun j ↦ by rw [Fin.addCases_right]; exact hc₂ j) k
          · rw [Fin.sum_univ_add]
            simp only [Fin.addCases_left, Fin.addCases_right]
        smul_mem' := by
          rintro r _ ⟨n, a, b, c, ha, hb, hc, rfl⟩
          refine ⟨n, fun i ↦ r • a i, b, c, fun i ↦ A.smul_mem r (ha i), hb, hc, ?_⟩
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ smul_lie3 r (a i) (b i) (c i) }
    have hle : Lie3Algebra.bracketSubmodule F A B C ≤ S := by
      rw [Lie3Algebra.bracketSubmodule_le]
      intro a ha b hb c hc
      exact ⟨1, fun _ ↦ a, fun _ ↦ b, fun _ ↦ c, fun _ ↦ ha, fun _ ↦ hb, fun _ ↦ hc,
        Fin.sum_univ_one _⟩
    exact hle hx
  · rintro ⟨n, a, b, c, ha, hb, hc, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦
      Lie3Algebra.lie3_mem_bracketSubmodule (ha i) (hb i) (hc i)

/-- The underlying `F`-subspace of `A.addIdeal B` equals `A.toSubmodule + B.toSubmodule`. -/
theorem subalgebra_addIdeal_toSubmodule_eq (A : NambuPoissonSubalgebra F P)
    (B : NambuPoissonIdeal F P) :
    (A.addIdeal B).toSubmodule = A.toSubmodule + B.toSubmodule :=
  A.addIdeal_toSubmodule B

/-- Membership in `A.addIdeal B` holds if and only if the element decomposes as `a + b` with
`a ∈ A` and `b ∈ B`. -/
theorem mem_subalgebra_addIdeal_iff (A : NambuPoissonSubalgebra F P) (B : NambuPoissonIdeal F P)
    {x : P} : x ∈ A.addIdeal B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x := by
  rw [← NambuPoissonSubalgebra.mem_toSubmodule, A.addIdeal_toSubmodule B]
  exact Submodule.mem_sup

/-- If `A` is a subalgebra and `B` is an ideal of a Poisson $(2\text{-}3)$-algebra `P` over a
field `F`, then `A + B` is a Poisson $(2\text{-}3)$-subalgebra of `P`. -/
theorem subalgebra_add_ideal_exists (A : NambuPoissonSubalgebra F P)
    (B : NambuPoissonIdeal F P) :
    ∃ S : NambuPoissonSubalgebra F P, S.toSubmodule = A.toSubmodule + B.toSubmodule :=
  ⟨A.addIdeal B, A.addIdeal_toSubmodule B⟩

/-- If `A` is a subalgebra and `B` is an ideal of a Poisson $(2\text{-}3)$-algebra `P` over a
field `F`, then the product subspace `AB` is a Poisson $(2\text{-}3)$-subalgebra of `P`. -/
theorem subalgebra_mul_ideal_exists (A : NambuPoissonSubalgebra F P)
    (B : NambuPoissonIdeal F P) :
    ∃ S : NambuPoissonSubalgebra F P,
      S.toSubmodule = mulSubmodule F A.toSubmodule B.toSubmodule :=
  ⟨A.mulIdeal B, A.mulIdeal_toSubmodule B⟩

/-- If `A` and `B` are ideals of a Poisson $(2\text{-}3)$-algebra `P` over a field `F`, then
`A + B` is a Poisson $(2\text{-}3)$-ideal of `P`. -/
theorem ideal_add_ideal_exists (A B : NambuPoissonIdeal F P) :
    ∃ I : NambuPoissonIdeal F P, I.toSubmodule = A.toSubmodule + B.toSubmodule :=
  ⟨A + B, NambuPoissonIdeal.add_toSubmodule A B⟩

/-- If `A` and `B` are ideals of a Poisson $(2\text{-}3)$-algebra `P` over a field `F`, then the
product subspace `AB` is a Poisson $(2\text{-}3)$-ideal of `P`. -/
theorem ideal_mul_ideal_exists (A B : NambuPoissonIdeal F P) :
    ∃ I : NambuPoissonIdeal F P,
      I.toSubmodule = mulSubmodule F A.toSubmodule B.toSubmodule :=
  ⟨A * B, NambuPoissonIdeal.mul_toSubmodule A B⟩

/-- For any element `a` of a not-necessarily-unital Poisson $(2\text{-}3)$-algebra `P` over a
field `F`, the subset `aP = {a * b | b ∈ P}` is a Poisson $(2\text{-}3)$-subalgebra of `P` that
absorbs associative multiplication on both sides. -/
theorem principalMul_subalgebra_and_assoc_ideal (a : P) :
    ∃ S : NambuPoissonSubalgebra F P,
      (S : Set P) = {x : P | ∃ b : P, a * b = x} ∧
        (∀ x ∈ S, ∀ c : P, x * c ∈ S) ∧ (∀ x ∈ S, ∀ c : P, c * x ∈ S) :=
  ⟨principalMulSubalgebra F a,
   Set.ext fun _ ↦ mem_principalMulSubalgebra_iff,
   fun _ hx c ↦ mul_mem_principalMulSubalgebra_right hx c,
   fun _ hx c ↦ mul_mem_principalMulSubalgebra_left hx c⟩

end SubalgebraAndIdealOperations

section UnitalMaximalAndPrincipal

/-- Every nontrivial non-simple unital Poisson $(2\text{-}3)$-algebra `P` over a field `F`
possesses a proper nonzero maximal Poisson $(2\text{-}3)$-ideal. -/
theorem exists_proper_nonzero_maximal_ideal_of_not_simple {F P : Type*} [Field F] [CommRing P]
    [Algebra F P] [Nontrivial P] [TernaryBracket P] [IsNambuPoissonAlgebra F P]
    (hns : ¬ IsNambuPoissonSimple F P) :
    ∃ M : NambuPoissonIdeal F P, M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsCoatom M :=
  NambuPoissonIdeal.exists_maximal_proper_nonzero hns

/-- In a unital Poisson $(2\text{-}3)$-algebra `P` over a field `F`, the underlying set of the
principal multiple subalgebra `principalMulSubalgebra F a` coincides with the ring ideal
`Ideal.span {a}`. -/
theorem principalMulSubalgebra_coe_eq_ideal_span {F P : Type*} [Field F] [CommRing P]
    [Algebra F P] [TernaryBracket P] [IsNambuPoissonAlgebra F P] (a : P) :
    (principalMulSubalgebra F a : Set P) = (Ideal.span ({a} : Set P) : Set P) := by
  ext x
  simp only [SetLike.mem_coe, mem_principalMulSubalgebra_iff, Ideal.mem_span_singleton]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩, fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩⟩

end UnitalMaximalAndPrincipal

/-! ### 5. Center and Idempotents -/

section CenterAndIdempotents

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
  [TernaryBracket P] [IsNambuPoissonAlgebra F P]

/-- The center `{a : P | ∀ b c : P, ⁅a, b, c⁆ = 0}` of a Poisson $(2\text{-}3)$-algebra `P` over a
field `F` is an ideal of the underlying $3$-Lie algebra. -/
theorem exists_center_lie3Ideal :
    ∃ Z : Lie3Ideal F P, (Z : Set P) = {a : P | ∀ b c : P, ⁅a, b, c⁆ = 0} :=
  ⟨Lie3Algebra.center F P, Set.ext fun _ ↦ Lie3Algebra.mem_center_iff⟩

/-- The center `{a : P | ∀ b c : P, ⁅a, b, c⁆ = 0}` of a Poisson $(2\text{-}3)$-algebra `P` over a
field `F` is a Poisson $(2\text{-}3)$-subalgebra of `P`. -/
theorem exists_center_nambuPoissonSubalgebra :
    ∃ Z : NambuPoissonSubalgebra F P, (Z : Set P) = {a : P | ∀ b c : P, ⁅a, b, c⁆ = 0} :=
  ⟨center F P, Set.ext fun _ ↦ mem_center_iff⟩

/-- Every idempotent element `e` (`e * e = e`) of a not-necessarily-unital Poisson
$(2\text{-}3)$-algebra `P` over a field `F` of arbitrary characteristic belongs to `center F P`. -/
theorem mem_center_of_isIdempotentElem {e : P} (he : IsIdempotentElem e) : e ∈ center F P := by
  rw [mem_center_iff]
  intro b c
  have h1 : ⁅e, b, c⁆ = e * ⁅e, b, c⁆ + e * ⁅e, b, c⁆ := by
    conv_lhs => rw [← he.eq]
    exact leibniz_lie3 (R := F) e e b c
  have h2 : e * ⁅e, b, c⁆ + 0 = e * ⁅e, b, c⁆ + e * ⁅e, b, c⁆ := by
    rw [add_zero]
    calc
      e * ⁅e, b, c⁆ = e * (e * ⁅e, b, c⁆ + e * ⁅e, b, c⁆) := congrArg (e * ·) h1
      _ = (e * e) * ⁅e, b, c⁆ + (e * e) * ⁅e, b, c⁆ := by rw [mul_add, mul_assoc]
      _ = e * ⁅e, b, c⁆ + e * ⁅e, b, c⁆ := by rw [he.eq]
  rw [h1, (add_left_cancel h2).symm, add_zero]

end CenterAndIdempotents

section UnitalCenterField

variable {F P : Type*} [Field F] [CommRing P] [Algebra F P]
  [TernaryBracket P] [IsNambuPoissonAlgebra F P]

/-- The multiplicative identity `1` of a unital Poisson $(2\text{-}3)$-algebra `P` over a field `F`
belongs to `center F P`. -/
theorem one_mem_center_field : (1 : P) ∈ center F P :=
  mem_center_of_isIdempotentElem IsIdempotentElem.one

/-- Every scalar multiple `algebraMap F P r` of the identity in a unital Poisson
$(2\text{-}3)$-algebra `P` over a field `F` belongs to `center F P`. -/
theorem algebraMap_mem_center_field (r : F) : algebraMap F P r ∈ center F P :=
  algebraMap_mem_center r

end UnitalCenterField

end NambuPoissonAlgebra

end
