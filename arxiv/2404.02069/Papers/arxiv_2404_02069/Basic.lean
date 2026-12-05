module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Levin, "Multivariate
   Bernstein-type Polynomials of Finitely Generated D-Modules", arXiv:2404.02069,
   https://arxiv.org/abs/2404.02069. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_02069/README.md.
-/

public import PaperLib.AlgebraicGeometry.DModules.BernsteinFiltration.Basic
public import PaperLib.Order.WellQuasiOrder.DimensionPolynomial
public import PaperLib.RingTheory.WeylAlgebra.UniversalPBW
public import Mathlib.Order.PiLex

import Mathlib.Algebra.Order.Monoid.Lex
import Mathlib.Data.DFinsupp.WellFounded

/-!
# Weyl Monomials, Partitioned Multi-Filtrations, PBW Normal Ordering, and Monomial Orders

This module formalizes the foundational constructions of `arXiv:2404.02069` (§2–§3 up to
Definition 3.1 and the partitioned PBW normal-ordering and monomial-order properties):

1. **Weyl monomials and partitioned orders**: `WeylMonomial σ`, `monMul`, block orders
   `monBlockOrderX`, `monBlockOrderD`, `monBlockOrder`, total order `monTotalOrder`, bounded
   monomial boxes `blockMonomials` with exact stars-and-bars cardinality via
   `Order.ncard_boundedMultiIndices`, and monomial divisibility `monDivides`, `monQuo`, `monLcm`.
2. **PBW normal-ordering drop**: `pbwBasis_mul_sub_monMul_mem_span` and
   `pbwBasis_monQuo_mul_sub_eq`, showing that multiplying PBW basis elements produces the formal
   product monomial plus a `K`-linear combination of monomials with non-increasing block orders
   and strictly smaller total order.
3. **Partitioned multi-filtration on `WeylAlgebra K σ` and D-modules**: `weylMultiFilt`,
   monotonicity, exhaustivity, multiplicativity `weylMultiFilt_mul_weylMultiFilt`, dimension
   formula `finrank_weylMultiFilt`, univariate bridge `weylMultiFilt_one_eq_bernsteinFiltration`,
   Definition 3.1 (`IsMultiFiltration`, `IsExcellentMultiFiltration`), and standard filtrations
   `stdMultiFilt`.
4. **Partitioned term orders `<_i`**: `monLT`, strict total order, well-foundedness, translation
   invariance under `monMul`, minimality of `0`, and compatibility with block-order domination and
   strict total-order drop.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2404_02069

open WeylAlgebra

section WeylMonomials

/-- A normal-ordered Weyl monomial exponent pair `(α, β)` representing `x^α ∂^β` via
`WeylAlgebra.universalPbwBasis K σ`. -/
abbrev WeylMonomial (σ : Type*) : Type _ := (σ →₀ ℕ) × (σ →₀ ℕ)

/-- Componentwise formal product of two Weyl monomials, adding `x`- and `∂`-exponents. -/
noncomputable def monMul {σ : Type*} (θ₁ θ₂ : WeylMonomial σ) : WeylMonomial σ :=
  (θ₁.1 + θ₂.1, θ₁.2 + θ₂.2)

/-- Definitional formula for `monMul`. -/
theorem monMul_def {σ : Type*} (θ₁ θ₂ : WeylMonomial σ) :
    monMul θ₁ θ₂ = (θ₁.1 + θ₂.1, θ₁.2 + θ₂.2) := by rfl

/-- First (`x`-exponent) coordinate of `monMul θ₁ θ₂`. -/
@[simp, grind =] theorem monMul_fst {σ : Type*} (θ₁ θ₂ : WeylMonomial σ) :
    (monMul θ₁ θ₂).1 = θ₁.1 + θ₂.1 := by rfl

/-- Second (`∂`-exponent) coordinate of `monMul θ₁ θ₂`. -/
@[simp, grind =] theorem monMul_snd {σ : Type*} (θ₁ θ₂ : WeylMonomial σ) :
    (monMul θ₁ θ₂).2 = θ₁.2 + θ₂.2 := by rfl

/-- Associativity of `monMul`. -/
theorem monMul_assoc {σ : Type*} (θ₁ θ₂ θ₃ : WeylMonomial σ) :
    monMul (monMul θ₁ θ₂) θ₃ = monMul θ₁ (monMul θ₂ θ₃) := by ext i <;> simp [add_assoc]

/-- Commutativity of `monMul`. -/
theorem monMul_comm {σ : Type*} (θ₁ θ₂ : WeylMonomial σ) :
    monMul θ₁ θ₂ = monMul θ₂ θ₁ := by ext i <;> simp [add_comm]

/-- Right identity of `0` for `monMul`. -/
@[simp, grind =] theorem monMul_zero {σ : Type*} (θ : WeylMonomial σ) :
    monMul θ 0 = θ := by ext i <;> simp

/-- Left identity of `0` for `monMul`. -/
@[simp, grind =] theorem zero_monMul {σ : Type*} (θ : WeylMonomial σ) :
    monMul 0 θ = θ := by ext i <;> simp

/-- `monMul θ₁ θ₂ = 0` iff both `θ₁ = 0` and `θ₂ = 0`. -/
theorem monMul_eq_zero_iff {σ : Type*} (θ₁ θ₂ : WeylMonomial σ) :
    monMul θ₁ θ₂ = 0 ↔ θ₁ = 0 ∧ θ₂ = 0 := by simp [monMul_def, Prod.ext_iff]; tauto

/-- Left cancellation for `monMul`. -/
@[simp] theorem monMul_left_inj {σ : Type*} (τ θ₁ θ₂ : WeylMonomial σ) :
    monMul τ θ₁ = monMul τ θ₂ ↔ θ₁ = θ₂ := by simp [monMul_def, Prod.ext_iff]

/-- Right cancellation for `monMul`. -/
@[simp] theorem monMul_right_inj {σ : Type*} (θ₁ θ₂ τ : WeylMonomial σ) :
    monMul θ₁ τ = monMul θ₂ τ ↔ θ₁ = θ₂ := by simp [monMul_def, Prod.ext_iff]

/-- The `j`-th `x`-order `|θ|_{xj}` of a Weyl monomial `θ` relative to a partition `part`. -/
def monBlockOrderX {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (j : Fin p)
    (θ : WeylMonomial σ) : ℕ := ∑ i ∈ Finset.univ.filter (fun i ↦ part i = j), θ.1 i

/-- Definitional formula for `monBlockOrderX`. -/
theorem monBlockOrderX_def {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (j : Fin p)
    (θ : WeylMonomial σ) :
    monBlockOrderX part j θ = ∑ i ∈ Finset.univ.filter (fun i ↦ part i = j), θ.1 i := by rfl

/-- The `j`-th `∂`-order `|θ|_{∂j}` of a Weyl monomial `θ` relative to a partition `part`. -/
def monBlockOrderD {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (j : Fin p)
    (θ : WeylMonomial σ) : ℕ := ∑ i ∈ Finset.univ.filter (fun i ↦ part i = j), θ.2 i

/-- Definitional formula for `monBlockOrderD`. -/
theorem monBlockOrderD_def {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (j : Fin p)
    (θ : WeylMonomial σ) :
    monBlockOrderD part j θ = ∑ i ∈ Finset.univ.filter (fun i ↦ part i = j), θ.2 i := by rfl

/-- The `j`-th total order `ord_j θ = |θ|_{xj} + |θ|_{∂j}` relative to `part`. -/
def monBlockOrder {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (j : Fin p)
    (θ : WeylMonomial σ) : ℕ := monBlockOrderX part j θ + monBlockOrderD part j θ

/-- Definitional formula for `monBlockOrder`. -/
theorem monBlockOrder_def {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (j : Fin p)
    (θ : WeylMonomial σ) :
    monBlockOrder part j θ = monBlockOrderX part j θ + monBlockOrderD part j θ := by rfl

/-- Total PBW order `ord θ = |θ|_x + |θ|_∂` of a Weyl monomial `θ`. -/
def monTotalOrder {σ : Type*} (θ : WeylMonomial σ) : ℕ := θ.1.degree + θ.2.degree

/-- Definitional formula for `monTotalOrder`. -/
theorem monTotalOrder_def {σ : Type*} (θ : WeylMonomial σ) :
    monTotalOrder θ = θ.1.degree + θ.2.degree := by rfl

/-- `Finsupp.sum` form of `monTotalOrder`. -/
theorem monTotalOrder_eq_finsupp_sum {σ : Type*} (θ : WeylMonomial σ) :
    monTotalOrder θ = (θ.1.sum fun _ d ↦ d) + (θ.2.sum fun _ d ↦ d) := by rfl

/-- Finite-sum form of `monTotalOrder` when `[Fintype σ]`. -/
theorem monTotalOrder_eq_sum {σ : Type*} [Fintype σ] (θ : WeylMonomial σ) :
    monTotalOrder θ = (∑ i : σ, θ.1 i) + ∑ i : σ, θ.2 i := by
  rw [monTotalOrder_def, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]

/-- `monBlockOrderX` vanishes at the identity monomial `0`. -/
@[simp, grind =] theorem monBlockOrderX_zero {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (j : Fin p) : monBlockOrderX part j (0 : WeylMonomial σ) = 0 := by simp [monBlockOrderX_def]

/-- `monBlockOrderD` vanishes at the identity monomial `0`. -/
@[simp, grind =] theorem monBlockOrderD_zero {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (j : Fin p) : monBlockOrderD part j (0 : WeylMonomial σ) = 0 := by simp [monBlockOrderD_def]

/-- `monBlockOrder` vanishes at the identity monomial `0`. -/
@[simp, grind =] theorem monBlockOrder_zero {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (j : Fin p) : monBlockOrder part j (0 : WeylMonomial σ) = 0 := by simp [monBlockOrder_def]

/-- `monTotalOrder` vanishes at the identity monomial `0`. -/
@[simp, grind =] theorem monTotalOrder_zero {σ : Type*} :
    monTotalOrder (0 : WeylMonomial σ) = 0 := by simp [monTotalOrder_def]

/-- Additivity of `monBlockOrderX` under `monMul`. -/
@[simp, grind =] theorem monBlockOrderX_monMul {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (j : Fin p) (θ₁ θ₂ : WeylMonomial σ) :
    monBlockOrderX part j (monMul θ₁ θ₂) =
      monBlockOrderX part j θ₁ + monBlockOrderX part j θ₂ := by
  simp [monBlockOrderX_def, Finset.sum_add_distrib]

/-- Additivity of `monBlockOrderD` under `monMul`. -/
@[simp, grind =] theorem monBlockOrderD_monMul {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (j : Fin p) (θ₁ θ₂ : WeylMonomial σ) :
    monBlockOrderD part j (monMul θ₁ θ₂) =
      monBlockOrderD part j θ₁ + monBlockOrderD part j θ₂ := by
  simp [monBlockOrderD_def, Finset.sum_add_distrib]

/-- Additivity of `monBlockOrder` under `monMul`. -/
@[simp, grind =] theorem monBlockOrder_monMul {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (j : Fin p) (θ₁ θ₂ : WeylMonomial σ) :
    monBlockOrder part j (monMul θ₁ θ₂) = monBlockOrder part j θ₁ + monBlockOrder part j θ₂ := by
  simp only [monBlockOrder_def, monBlockOrderX_monMul, monBlockOrderD_monMul]; omega

/-- Additivity of `monTotalOrder` under `monMul`. -/
@[simp, grind =] theorem monTotalOrder_monMul {σ : Type*} (θ₁ θ₂ : WeylMonomial σ) :
    monTotalOrder (monMul θ₁ θ₂) = monTotalOrder θ₁ + monTotalOrder θ₂ := by
  simp only [monTotalOrder_def, monMul_fst, monMul_snd, map_add]; omega

/-- `monTotalOrder θ = 0` iff `θ = 0`. -/
@[simp, grind =] theorem monTotalOrder_eq_zero_iff {σ : Type*} (θ : WeylMonomial σ) :
    monTotalOrder θ = 0 ↔ θ = 0 := by
  simp [monTotalOrder_def, Finsupp.degree_eq_zero_iff, Prod.ext_iff]

/-- Summing `monBlockOrderX` over all blocks gives `θ.1.degree`. -/
theorem sum_monBlockOrderX {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (θ : WeylMonomial σ) : ∑ j : Fin p, monBlockOrderX part j θ = θ.1.degree := by
  simp only [monBlockOrderX_def]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), Finsupp.degree_eq_sum]

/-- Summing `monBlockOrderD` over all blocks gives `θ.2.degree`. -/
theorem sum_monBlockOrderD {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (θ : WeylMonomial σ) : ∑ j : Fin p, monBlockOrderD part j θ = θ.2.degree := by
  simp only [monBlockOrderD_def]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), Finsupp.degree_eq_sum]

/-- Summing `monBlockOrder` over all blocks gives `monTotalOrder θ`. -/
theorem sum_monBlockOrder {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (θ : WeylMonomial σ) : ∑ j : Fin p, monBlockOrder part j θ = monTotalOrder θ := by
  simp only [monBlockOrder_def, Finset.sum_add_distrib, sum_monBlockOrderX, sum_monBlockOrderD,
    monTotalOrder_def]

/-- Partitioned monomial box `Θ(r₁, …, r_p)` of Weyl monomials with `ord_j θ ≤ r_j`. -/
def blockMonomials {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (r : Fin p → ℕ) :
    Set (WeylMonomial σ) := {θ | ∀ j, monBlockOrder part j θ ≤ r j}

/-- Definitional formula for `blockMonomials`. -/
theorem blockMonomials_def {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (r : Fin p → ℕ) :
    blockMonomials part r = {θ | ∀ j, monBlockOrder part j θ ≤ r j} := by rfl

/-- Membership characterization for `blockMonomials`. -/
@[simp, grind =] theorem mem_blockMonomials_iff {σ : Type*} {p : ℕ} [Fintype σ] {part : σ → Fin p}
    {r : Fin p → ℕ} {θ : WeylMonomial σ} :
    θ ∈ blockMonomials part r ↔ ∀ j, monBlockOrder part j θ ≤ r j := by rfl

/-- The identity monomial `0` belongs to `blockMonomials part r` for every `r`. -/
theorem zero_mem_blockMonomials {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (r : Fin p → ℕ) : (0 : WeylMonomial σ) ∈ blockMonomials part r := fun j ↦ by simp

/-- Monotonicity of `blockMonomials part r` in the bound `r`. -/
theorem blockMonomials_mono {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    {r₁ r₂ : Fin p → ℕ} (h : r₁ ≤ r₂) : blockMonomials part r₁ ⊆ blockMonomials part r₂ :=
  fun _ hθ j ↦ (hθ j).trans (h j)

/-- Closure of `blockMonomials` under `monMul` with added bounds. -/
theorem monMul_mem_blockMonomials {σ : Type*} {p : ℕ} [Fintype σ] {part : σ → Fin p}
    {r₁ r₂ : Fin p → ℕ} {θ₁ θ₂ : WeylMonomial σ} (h₁ : θ₁ ∈ blockMonomials part r₁)
    (h₂ : θ₂ ∈ blockMonomials part r₂) : monMul θ₁ θ₂ ∈ blockMonomials part (r₁ + r₂) :=
  fun j ↦ by rw [monBlockOrder_monMul]; exact Nat.add_le_add (h₁ j) (h₂ j)

private noncomputable def weylMonomialEquivFun {σ : Type*} [Fintype σ] :
    WeylMonomial σ ≃ (σ ⊕ σ → ℕ) where
  toFun θ := Sum.elim θ.1 θ.2
  invFun f :=
    (Finsupp.equivFunOnFinite.symm (f ∘ Sum.inl), Finsupp.equivFunOnFinite.symm (f ∘ Sum.inr))
  left_inv θ := by ext i <;> rfl
  right_inv f := by ext (i | i) <;> rfl

private lemma blockCard_sumElim {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (j : Fin p) :
    Order.blockCard (Sum.elim part part) j = 2 * Order.blockCard part j := by
  classical
  rw [Order.blockCard_eq_card_subtype, Order.blockCard_eq_card_subtype, two_mul]
  let e : {u : σ ⊕ σ // Sum.elim part part u = j} ≃
      {i : σ // part i = j} ⊕ {i : σ // part i = j} :=
    { toFun := fun ⟨u, hu⟩ ↦ match u with
        | Sum.inl i => Sum.inl ⟨i, hu⟩ | Sum.inr i => Sum.inr ⟨i, hu⟩
      invFun := fun v ↦ match v with
        | Sum.inl ⟨i, hi⟩ => ⟨Sum.inl i, hi⟩ | Sum.inr ⟨i, hi⟩ => ⟨Sum.inr i, hi⟩
      left_inv := fun ⟨u, _⟩ ↦ by cases u <;> rfl
      right_inv := fun v ↦ by cases v <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum]

private lemma monBlockOrder_eq_sum_sumElim {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (j : Fin p) (θ : WeylMonomial σ) :
    monBlockOrder part j θ =
      ∑ u ∈ Finset.univ.filter (fun u : σ ⊕ σ ↦ Sum.elim part part u = j),
        weylMonomialEquivFun θ u := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, weylMonomialEquivFun, Equiv.coe_fn_mk,
    monBlockOrder_def, monBlockOrderX_def, monBlockOrderD_def, Finset.sum_filter]
  congr 1

private lemma mem_blockMonomials_iff_mem_boundedMultiIndices {σ : Type*} {p : ℕ} [Fintype σ]
    (part : σ → Fin p) (r : Fin p → ℕ) (θ : WeylMonomial σ) :
    θ ∈ blockMonomials part r ↔
      weylMonomialEquivFun θ ∈ Order.boundedMultiIndices (Sum.elim part part) r := by
  simp only [mem_blockMonomials_iff, Order.mem_boundedMultiIndices_iff,
    monBlockOrder_eq_sum_sumElim]

/-- Every partitioned monomial box `blockMonomials part r` is finite. -/
theorem finite_blockMonomials {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (r : Fin p → ℕ) : (blockMonomials part r).Finite := by
  have himg : blockMonomials part r =
      weylMonomialEquivFun ⁻¹' Order.boundedMultiIndices (Sum.elim part part) r := by
    ext θ; exact mem_blockMonomials_iff_mem_boundedMultiIndices part r θ
  rw [himg]
  exact (Order.finite_boundedMultiIndices (Sum.elim part part) r).preimage
    weylMonomialEquivFun.injective.injOn

/-- **Stars-and-bars cardinality of `blockMonomials part r`**:
`∏ j : Fin p, (r j + 2 * Order.blockCard part j).choose (2 * Order.blockCard part j)`. -/
theorem ncard_blockMonomials {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (r : Fin p → ℕ) :
    (blockMonomials part r).ncard =
      ∏ j : Fin p, (r j + 2 * Order.blockCard part j).choose (2 * Order.blockCard part j) := by
  have heq : (blockMonomials part r).ncard =
      (Order.boundedMultiIndices (Sum.elim part part) r).ncard :=
    Set.ncard_congr (fun θ _ ↦ weylMonomialEquivFun θ)
      (fun θ hθ ↦ (mem_blockMonomials_iff_mem_boundedMultiIndices part r θ).mp hθ)
      (fun _ _ _ _ h ↦ weylMonomialEquivFun.injective h)
      (fun v hv ↦ ⟨weylMonomialEquivFun.symm v,
        (mem_blockMonomials_iff_mem_boundedMultiIndices part r _).mpr (by simpa using hv),
        weylMonomialEquivFun.apply_symm_apply v⟩)
  rw [heq, Order.ncard_boundedMultiIndices]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [blockCard_sumElim]

/-- Divisibility of Weyl monomials: `θ` divides `θ'` iff `θ.1 ≤ θ'.1 ∧ θ.2 ≤ θ'.2`. -/
def monDivides {σ : Type*} (θ θ' : WeylMonomial σ) : Prop := θ.1 ≤ θ'.1 ∧ θ.2 ≤ θ'.2

/-- Definitional formula for `monDivides`. -/
theorem monDivides_def {σ : Type*} (θ θ' : WeylMonomial σ) :
    monDivides θ θ' = (θ.1 ≤ θ'.1 ∧ θ.2 ≤ θ'.2) := by rfl

/-- Unfolding equivalence for `monDivides`. -/
@[simp, grind =] theorem monDivides_iff {σ : Type*} {θ θ' : WeylMonomial σ} :
    monDivides θ θ' ↔ θ.1 ≤ θ'.1 ∧ θ.2 ≤ θ'.2 := by rfl

/-- Reflexivity of `monDivides`. -/
theorem monDivides_refl {σ : Type*} (θ : WeylMonomial σ) : monDivides θ θ := ⟨le_rfl, le_rfl⟩

/-- Transitivity of `monDivides`. -/
theorem monDivides_trans {σ : Type*} {θ₁ θ₂ θ₃ : WeylMonomial σ}
    (h₁₂ : monDivides θ₁ θ₂) (h₂₃ : monDivides θ₂ θ₃) : monDivides θ₁ θ₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- Antisymmetry of `monDivides`. -/
theorem monDivides_antisymm {σ : Type*} {θ₁ θ₂ : WeylMonomial σ}
    (h₁₂ : monDivides θ₁ θ₂) (h₂₁ : monDivides θ₂ θ₁) : θ₁ = θ₂ :=
  Prod.ext (le_antisymm h₁₂.1 h₂₁.1) (le_antisymm h₁₂.2 h₂₁.2)

/-- `0` divides every Weyl monomial. -/
theorem zero_monDivides {σ : Type*} (θ : WeylMonomial σ) : monDivides 0 θ :=
  ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ Nat.zero_le _⟩

/-- Left factor divides `monMul θ₁ θ₂`. -/
theorem monDivides_monMul_left {σ : Type*} (θ₁ θ₂ : WeylMonomial σ) :
    monDivides θ₁ (monMul θ₁ θ₂) := ⟨le_self_add, le_self_add⟩

/-- Right factor divides `monMul θ₁ θ₂`. -/
theorem monDivides_monMul_right {σ : Type*} (θ₁ θ₂ : WeylMonomial σ) :
    monDivides θ₂ (monMul θ₁ θ₂) := ⟨le_add_self, le_add_self⟩

/-- Monomial divisibility implies block `x`-order inequality. -/
theorem monBlockOrderX_le_of_monDivides {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (j : Fin p) {θ θ' : WeylMonomial σ} (h : monDivides θ θ') :
    monBlockOrderX part j θ ≤ monBlockOrderX part j θ' := by
  simp only [monBlockOrderX_def]; exact Finset.sum_le_sum fun i _ ↦ h.1 i

/-- Monomial divisibility implies block `∂`-order inequality. -/
theorem monBlockOrderD_le_of_monDivides {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (j : Fin p) {θ θ' : WeylMonomial σ} (h : monDivides θ θ') :
    monBlockOrderD part j θ ≤ monBlockOrderD part j θ' := by
  simp only [monBlockOrderD_def]; exact Finset.sum_le_sum fun i _ ↦ h.2 i

/-- Monomial divisibility implies block order inequality for every block `j`. -/
theorem monBlockOrder_le_of_monDivides {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (j : Fin p) {θ θ' : WeylMonomial σ} (h : monDivides θ θ') :
    monBlockOrder part j θ ≤ monBlockOrder part j θ' :=
  Nat.add_le_add (monBlockOrderX_le_of_monDivides part j h)
    (monBlockOrderD_le_of_monDivides part j h)

/-- Monomial divisibility implies total order inequality. -/
theorem monTotalOrder_le_of_monDivides {σ : Type*} {θ θ' : WeylMonomial σ}
    (h : monDivides θ θ') : monTotalOrder θ ≤ monTotalOrder θ' := by
  classical
  have hdeg : ∀ (a b : σ →₀ ℕ), a ≤ b → a.degree ≤ b.degree := fun a b hab ↦ by
    simp only [Finsupp.degree_apply]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finsupp.support_mono hab)
      fun _ _ _ ↦ Nat.zero_le _).trans (Finset.sum_le_sum fun i _ ↦ hab i)
  exact Nat.add_le_add (hdeg _ _ h.1) (hdeg _ _ h.2)

/-- Quotient monomial `θ' / θ` (defined componentwise by truncated subtraction). -/
noncomputable def monQuo {σ : Type*} (θ' θ : WeylMonomial σ) : WeylMonomial σ :=
  (θ'.1 - θ.1, θ'.2 - θ.2)

/-- Definitional formula for `monQuo`. -/
theorem monQuo_def {σ : Type*} (θ' θ : WeylMonomial σ) :
    monQuo θ' θ = (θ'.1 - θ.1, θ'.2 - θ.2) := by rfl

/-- First (`x`-exponent) coordinate of `monQuo θ' θ`. -/
@[simp, grind =] theorem monQuo_fst {σ : Type*} (θ' θ : WeylMonomial σ) :
    (monQuo θ' θ).1 = θ'.1 - θ.1 := by rfl

/-- Second (`∂`-exponent) coordinate of `monQuo θ' θ`. -/
@[simp, grind =] theorem monQuo_snd {σ : Type*} (θ' θ : WeylMonomial σ) :
    (monQuo θ' θ).2 = θ'.2 - θ.2 := by rfl

/-- Dividing by `0` leaves a monomial unchanged. -/
@[simp] theorem monQuo_zero {σ : Type*} (θ : WeylMonomial σ) :
    monQuo θ 0 = θ := by ext i <;> simp

/-- Dividing `0` by any monomial yields `0`. -/
@[simp] theorem zero_monQuo {σ : Type*} (θ : WeylMonomial σ) :
    monQuo 0 θ = 0 := by ext i <;> simp

/-- Dividing a monomial by itself yields `0`. -/
@[simp] theorem monQuo_self {σ : Type*} (θ : WeylMonomial σ) :
    monQuo θ θ = 0 := by ext i <;> simp

/-- When `monDivides θ θ'`, `monMul (monQuo θ' θ) θ = θ'`. -/
theorem monMul_monQuo {σ : Type*} {θ θ' : WeylMonomial σ} (h : monDivides θ θ') :
    monMul (monQuo θ' θ) θ = θ' := by
  ext i <;> [exact Nat.sub_add_cancel (h.1 i); exact Nat.sub_add_cancel (h.2 i)]

/-- When `monDivides θ θ'`, `monMul θ (monQuo θ' θ) = θ'`. -/
theorem monQuo_monMul_cancel {σ : Type*} {θ θ' : WeylMonomial σ} (h : monDivides θ θ') :
    monMul θ (monQuo θ' θ) = θ' := by rw [monMul_comm]; exact monMul_monQuo h

/-- `monDivides θ θ'` iff `θ' = monMul τ θ` for some `τ`. -/
theorem monDivides_iff_exists_monMul {σ : Type*} {θ θ' : WeylMonomial σ} :
    monDivides θ θ' ↔ ∃ τ : WeylMonomial σ, monMul τ θ = θ' :=
  ⟨fun h ↦ ⟨monQuo θ' θ, monMul_monQuo h⟩, fun ⟨_, hτ⟩ ↦ hτ ▸ monDivides_monMul_right _ θ⟩

/-- Dividing `monMul τ θ` by `θ` recovers `τ`. -/
@[simp] theorem monQuo_monMul_right {σ : Type*} (τ θ : WeylMonomial σ) :
    monQuo (monMul τ θ) θ = τ := by ext i <;> simp

/-- Dividing `monMul θ τ` by `θ` recovers `τ`. -/
@[simp] theorem monQuo_monMul_left {σ : Type*} (θ τ : WeylMonomial σ) :
    monQuo (monMul θ τ) θ = τ := by rw [monMul_comm]; exact monQuo_monMul_right τ θ

/-- Block `x`-order additivity for `monQuo` under `monDivides`. -/
theorem monBlockOrderX_monQuo {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (j : Fin p) {θ θ' : WeylMonomial σ} (h : monDivides θ θ') :
    monBlockOrderX part j (monQuo θ' θ) + monBlockOrderX part j θ = monBlockOrderX part j θ' := by
  rw [← monBlockOrderX_monMul, monMul_monQuo h]

/-- Block `∂`-order additivity for `monQuo` under `monDivides`. -/
theorem monBlockOrderD_monQuo {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (j : Fin p) {θ θ' : WeylMonomial σ} (h : monDivides θ θ') :
    monBlockOrderD part j (monQuo θ' θ) + monBlockOrderD part j θ = monBlockOrderD part j θ' := by
  rw [← monBlockOrderD_monMul, monMul_monQuo h]

/-- Block order additivity for `monQuo` under `monDivides`. -/
theorem monBlockOrder_monQuo {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p)
    (j : Fin p) {θ θ' : WeylMonomial σ} (h : monDivides θ θ') :
    monBlockOrder part j (monQuo θ' θ) + monBlockOrder part j θ = monBlockOrder part j θ' := by
  rw [← monBlockOrder_monMul, monMul_monQuo h]

/-- Total order additivity for `monQuo` under `monDivides`. -/
theorem monTotalOrder_monQuo {σ : Type*} {θ θ' : WeylMonomial σ} (h : monDivides θ θ') :
    monTotalOrder (monQuo θ' θ) + monTotalOrder θ = monTotalOrder θ' := by
  rw [← monTotalOrder_monMul, monMul_monQuo h]

/-- Strict divisibility implies strict total-order inequality. -/
theorem monTotalOrder_lt_of_monDivides_ne {σ : Type*} {θ θ' : WeylMonomial σ}
    (h : monDivides θ θ') (hne : θ ≠ θ') : monTotalOrder θ < monTotalOrder θ' := by
  have hq : monQuo θ' θ ≠ 0 := fun h0 ↦ hne (by simpa [h0] using monMul_monQuo h)
  have hpos : 0 < monTotalOrder (monQuo θ' θ) :=
    Nat.pos_of_ne_zero (mt (monTotalOrder_eq_zero_iff _).mp hq)
  have hsum := monTotalOrder_monQuo h; omega

/-- Componentwise least common multiple of two Weyl monomials. -/
noncomputable def monLcm {σ : Type*} (θ₁ θ₂ : WeylMonomial σ) : WeylMonomial σ :=
  (θ₁.1 ⊔ θ₂.1, θ₁.2 ⊔ θ₂.2)

/-- Definitional formula for `monLcm`. -/
theorem monLcm_def {σ : Type*} (θ₁ θ₂ : WeylMonomial σ) :
    monLcm θ₁ θ₂ = (θ₁.1 ⊔ θ₂.1, θ₁.2 ⊔ θ₂.2) := by rfl

/-- First (`x`-exponent) coordinate of `monLcm θ₁ θ₂`. -/
@[simp, grind =] theorem monLcm_fst {σ : Type*} (θ₁ θ₂ : WeylMonomial σ) :
    (monLcm θ₁ θ₂).1 = θ₁.1 ⊔ θ₂.1 := by rfl

/-- Second (`∂`-exponent) coordinate of `monLcm θ₁ θ₂`. -/
@[simp, grind =] theorem monLcm_snd {σ : Type*} (θ₁ θ₂ : WeylMonomial σ) :
    (monLcm θ₁ θ₂).2 = θ₁.2 ⊔ θ₂.2 := by rfl

/-- Left factor divides `monLcm θ₁ θ₂`. -/
theorem monDivides_monLcm_left {σ : Type*} (θ₁ θ₂ : WeylMonomial σ) :
    monDivides θ₁ (monLcm θ₁ θ₂) := ⟨le_sup_left, le_sup_left⟩

/-- Right factor divides `monLcm θ₁ θ₂`. -/
theorem monDivides_monLcm_right {σ : Type*} (θ₁ θ₂ : WeylMonomial σ) :
    monDivides θ₂ (monLcm θ₁ θ₂) := ⟨le_sup_right, le_sup_right⟩

/-- Universal minimality of `monLcm θ₁ θ₂`. -/
theorem monLcm_minimal {σ : Type*} {θ₁ θ₂ τ : WeylMonomial σ}
    (h₁ : monDivides θ₁ τ) (h₂ : monDivides θ₂ τ) : monDivides (monLcm θ₁ θ₂) τ :=
  ⟨sup_le h₁.1 h₂.1, sup_le h₁.2 h₂.2⟩

/-- Commutativity of `monLcm`. -/
theorem monLcm_comm {σ : Type*} (θ₁ θ₂ : WeylMonomial σ) :
    monLcm θ₁ θ₂ = monLcm θ₂ θ₁ := by ext i <;> simp [sup_comm]

/-- Associativity of `monLcm`. -/
theorem monLcm_assoc {σ : Type*} (θ₁ θ₂ θ₃ : WeylMonomial σ) :
    monLcm (monLcm θ₁ θ₂) θ₃ = monLcm θ₁ (monLcm θ₂ θ₃) := by ext i <;> simp [sup_assoc]

/-- Idempotence of `monLcm`. -/
@[simp] theorem monLcm_self {σ : Type*} (θ : WeylMonomial σ) :
    monLcm θ θ = θ := by ext i <;> simp

end WeylMonomials

section PBWDrop

private lemma commute_D_XMonomial_of_zero {K σ : Type*} [CommRing K] (i : σ) (γ : σ →₀ ℕ) :
    γ i = 0 → D K i * XMonomial K γ = XMonomial K γ * D K i := by
  classical
  induction γ using Finsupp.induction with
  | zero => intro _; simp
  | single_add j d γ' _ hd ih =>
    intro h0; simp only [Finsupp.add_apply, Nat.add_eq_zero_iff] at h0
    have hji : j ≠ i := fun h ↦ hd (by simpa [h] using h0.1)
    have hc : D K i * X K j ^ d = X K j ^ d * D K i :=
      ((commute_D_X_of_ne hji.symm).pow_right d).eq
    rw [XMonomial_add, XMonomial_single, ← mul_assoc, hc, mul_assoc, ih h0.2,
      ← mul_assoc, ← XMonomial_single, ← XMonomial_add]

private lemma D_mul_XMonomial {K σ : Type*} [CommRing K] (i : σ) (γ : σ →₀ ℕ) :
    D K i * XMonomial K γ =
      XMonomial K γ * D K i + (γ i) • XMonomial K (γ - Finsupp.single i 1) := by
  classical
  induction γ using Finsupp.induction with
  | zero => simp
  | single_add j d γ' hj _ ih =>
    rcases eq_or_ne j i with rfl | hji
    · have hcomm := commute_D_XMonomial_of_zero (K := K) j γ' (Finsupp.notMem_support_iff.mp hj)
      have hsingle : (Finsupp.single j d + γ') j = d := by
        simp [Finsupp.notMem_support_iff.mp hj]
      have hsub : Finsupp.single j d + γ' - Finsupp.single j 1 =
          Finsupp.single j (d - 1) + γ' := by
        ext x; rcases eq_or_ne x j with rfl | hxj <;> simp [Finsupp.notMem_support_iff.mp hj, *]
      rw [XMonomial_add, XMonomial_single, ← mul_assoc, D_mul_X_pow_self, add_mul, mul_assoc,
        hcomm, ← mul_assoc, ← XMonomial_single, ← XMonomial_add, hsingle, hsub, smul_mul_assoc,
        ← XMonomial_single, ← XMonomial_add]
    · have hγ' : (Finsupp.single j d + γ') i = γ' i := by
        rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hji.symm, zero_add]
      have hsub : Finsupp.single j d + γ' - Finsupp.single i 1 =
          Finsupp.single j d + (γ' - Finsupp.single i 1) := by
        ext x; rcases eq_or_ne x j with rfl | hxj
        · simp [hji, Finsupp.notMem_support_iff.mp hj]
        · simp [hxj]
      have hc : D K i * X K j ^ d = X K j ^ d * D K i :=
        ((commute_D_X_of_ne hji.symm).pow_right d).eq
      rw [XMonomial_add, XMonomial_single, ← mul_assoc, hc, mul_assoc, ih, mul_add,
        ← mul_assoc, ← XMonomial_single, ← XMonomial_add, mul_smul_comm, ← XMonomial_add,
        hγ', hsub]

private lemma degree_sub_single_one {σ : Type*} {γ : σ →₀ ℕ} {i : σ} (hi : γ i ≠ 0) :
    (γ - Finsupp.single i 1).degree + 1 = γ.degree := by
  calc (γ - Finsupp.single i 1).degree + 1
      = (γ - Finsupp.single i 1).degree + (Finsupp.single i (1 : ℕ)).degree := by simp
    _ = γ.degree := by rw [← map_add, Finsupp.sub_add_single_one_cancel hi]

private lemma DMonomial_mul_XMonomial_sub_mem_span {K σ : Type*} [CommRing K]
    (n : ℕ) : ∀ (β γ : σ →₀ ℕ), β.degree = n →
      DMonomial K β * XMonomial K γ - XMonomial K γ * DMonomial K β ∈
        Submodule.span K ((universalPbwBasis K σ) ''
          {τ : WeylMonomial σ |
            monDivides τ (γ, β) ∧ monTotalOrder τ < monTotalOrder (γ, β)}) := by
  classical
  induction n with
  | zero => intro β γ hβ; rw [(Finsupp.degree_eq_zero_iff β).mp hβ]; simp
  | succ m ih =>
    intro β γ hβ
    have hβ_ne : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hβ_ne
    have hβi : β i ≠ 0 := Finsupp.mem_support_iff.mp hi
    let β' := β - Finsupp.single i 1
    have hβ_split : β' + Finsupp.single i 1 = β := Finsupp.sub_add_single_one_cancel hβi
    have hm : β'.degree = m := by have := degree_sub_single_one hβi; dsimp only [β']; omega
    have hβ'_le : β' ≤ β := fun _ ↦ Nat.sub_le _ _
    have hdiff : DMonomial K β * XMonomial K γ - XMonomial K γ * DMonomial K β =
        (DMonomial K β' * XMonomial K γ - XMonomial K γ * DMonomial K β') * D K i +
        (γ i) • (DMonomial K β' * XMonomial K (γ - Finsupp.single i 1)) := by
      have hb : DMonomial K β = DMonomial K β' * D K i := by
        rw [← hβ_split, DMonomial_add, DMonomial_single_one]
      rw [hb, mul_assoc, D_mul_XMonomial, mul_add, ← mul_assoc, mul_smul_comm, add_sub_right_comm]
      congr 1; noncomm_ring
    rw [hdiff]; refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.span_induction (p := fun w _ ↦ w * D K i ∈ Submodule.span K _)
        ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
        (fun r _ _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu) (ih β' γ hm)
      rintro _ ⟨⟨α', δ'⟩, ⟨⟨hα'γ, hδ'β'⟩, htot⟩, rfl⟩
      rw [universalPbwBasis_apply]; dsimp only
      rw [mul_assoc, ← DMonomial_single_one K i, ← DMonomial_add,
        ← universalPbwBasis_apply (k := K) (α', δ' + Finsupp.single i 1)]
      refine Submodule.subset_span ⟨(α', δ' + Finsupp.single i 1), ⟨⟨hα'γ, fun x ↦ ?_⟩, ?_⟩, rfl⟩
      · have h1 := hδ'β' x; dsimp only at h1
        have h2 := congrArg (fun f : σ →₀ ℕ ↦ f x) hβ_split
        simp only [Finsupp.add_apply] at h2 ⊢; omega
      · simp only [monTotalOrder_def, map_add, Finsupp.degree_single] at htot ⊢; omega
    · rcases eq_or_ne (γ i) 0 with hγi0 | hγi
      · simp [hγi0]
      · let γ' := γ - Finsupp.single i 1
        have hγ'_le : γ' ≤ γ := fun _ ↦ Nat.sub_le _ _
        have hγ'_deg : γ'.degree + 1 = γ.degree := degree_sub_single_one hγi
        have hsplit2 : DMonomial K β' * XMonomial K γ' = universalPbwBasis K σ (γ', β') +
            (DMonomial K β' * XMonomial K γ' - XMonomial K γ' * DMonomial K β') := by
          rw [universalPbwBasis_apply]; abel
        refine nsmul_mem ?_ (γ i)
        change DMonomial K β' * XMonomial K γ' ∈ Submodule.span K _; rw [hsplit2]
        refine Submodule.add_mem _ (Submodule.subset_span ⟨(γ', β'), ⟨⟨hγ'_le, hβ'_le⟩, ?_⟩, rfl⟩)
          (Submodule.span_mono ?_ (ih β' γ' hm))
        · simp only [monTotalOrder_def]; omega
        · rintro _ ⟨τ, ⟨⟨hτ1, hτ2⟩, htot⟩, rfl⟩
          refine ⟨τ, ⟨⟨hτ1.trans hγ'_le, hτ2.trans hβ'_le⟩, ?_⟩, rfl⟩
          simp only [monTotalOrder_def] at htot ⊢; omega

/-- **PBW normal-ordering drop (divisibility form)**: `universalPbwBasis K σ θ₁ *
universalPbwBasis K σ θ₂ - universalPbwBasis K σ (monMul θ₁ θ₂)` lies in the `K`-span of
monomials `τ` dividing `monMul θ₁ θ₂` with `monTotalOrder τ < monTotalOrder (monMul θ₁ θ₂)`. -/
theorem pbwBasis_mul_sub_monMul_mem_span_divides {K σ : Type*} [CommRing K]
    (θ₁ θ₂ : WeylMonomial σ) :
    universalPbwBasis K σ θ₁ * universalPbwBasis K σ θ₂ -
      universalPbwBasis K σ (monMul θ₁ θ₂) ∈
      Submodule.span K ((universalPbwBasis K σ) ''
        {τ : WeylMonomial σ |
          monDivides τ (monMul θ₁ θ₂) ∧ monTotalOrder τ < monTotalOrder (monMul θ₁ θ₂)}) := by
  rcases θ₁ with ⟨α, β⟩; rcases θ₂ with ⟨γ, δ⟩
  have hdiff : universalPbwBasis K σ (α, β) * universalPbwBasis K σ (γ, δ) -
      universalPbwBasis K σ (monMul (α, β) (γ, δ)) =
      XMonomial K α * (DMonomial K β * XMonomial K γ - XMonomial K γ * DMonomial K β) *
        DMonomial K δ := by
    simp only [universalPbwBasis_apply, monMul_def, XMonomial_add, DMonomial_add]; noncomm_ring
  rw [hdiff]
  have hleft : XMonomial K α * (DMonomial K β * XMonomial K γ - XMonomial K γ * DMonomial K β) ∈
      Submodule.span K ((universalPbwBasis K σ) ''
        {τ : WeylMonomial σ |
          monDivides τ (α + γ, β) ∧ monTotalOrder τ < monTotalOrder (α + γ, β)}) := by
    refine Submodule.span_induction (p := fun w _ ↦ XMonomial K α * w ∈ Submodule.span K _)
      ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      (fun r _ _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu)
      (DMonomial_mul_XMonomial_sub_mem_span (K := K) β.degree β γ rfl)
    rintro _ ⟨⟨α', δ'⟩, ⟨⟨hα'γ, hδ'β⟩, htot⟩, rfl⟩
    rw [universalPbwBasis_apply]; dsimp only
    rw [← mul_assoc, ← XMonomial_add, ← universalPbwBasis_apply (k := K) (α + α', δ')]
    refine Submodule.subset_span ⟨(α + α', δ'), ⟨⟨fun x ↦ ?_, hδ'β⟩, ?_⟩, rfl⟩
    · simpa using Nat.add_le_add_left (hα'γ x) (α x)
    · simp only [monTotalOrder_def, map_add] at htot ⊢; omega
  refine Submodule.span_induction (p := fun w _ ↦ w * DMonomial K δ ∈ Submodule.span K _)
    ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
    (fun r _ _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu) hleft
  rintro _ ⟨⟨α', δ'⟩, ⟨⟨hα', hδ'⟩, htot⟩, rfl⟩
  rw [universalPbwBasis_apply]; dsimp only
  rw [mul_assoc, ← DMonomial_add, ← universalPbwBasis_apply (k := K) (α', δ' + δ)]
  refine Submodule.subset_span ⟨(α', δ' + δ), ⟨⟨hα', fun x ↦ ?_⟩, ?_⟩, rfl⟩
  · simpa using Nat.add_le_add_right (hδ' x) (δ x)
  · simp only [monTotalOrder_def, monMul_fst, monMul_snd, map_add] at htot ⊢; omega

/-- **PBW normal-ordering drop (`main.tex:284–288`)**: `universalPbwBasis K σ θ₁ *
universalPbwBasis K σ θ₂ - universalPbwBasis K σ (monMul θ₁ θ₂)` lies in the `K`-span of
`universalPbwBasis K σ τ` over `τ` with `∀ j, ord_j τ ≤ ord_j (monMul θ₁ θ₂)` and
`ord τ < ord (monMul θ₁ θ₂)`. -/
theorem pbwBasis_mul_sub_monMul_mem_span {K σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) (θ₁ θ₂ : WeylMonomial σ) :
    universalPbwBasis K σ θ₁ * universalPbwBasis K σ θ₂ -
      universalPbwBasis K σ (monMul θ₁ θ₂) ∈
      Submodule.span K ((universalPbwBasis K σ) ''
        {τ : WeylMonomial σ |
          (∀ j, monBlockOrder part j τ ≤ monBlockOrder part j (monMul θ₁ θ₂)) ∧
            monTotalOrder τ < monTotalOrder (monMul θ₁ θ₂)}) := by
  refine Submodule.span_mono ?_ (pbwBasis_mul_sub_monMul_mem_span_divides θ₁ θ₂)
  rintro _ ⟨τ, ⟨hdiv, htot⟩, rfl⟩
  exact ⟨τ, ⟨fun j ↦ monBlockOrder_le_of_monDivides part j hdiv, htot⟩, rfl⟩

/-- `universalPbwBasis K σ θ₁ * universalPbwBasis K σ θ₂` lies in the `K`-span of
`universalPbwBasis K σ τ` with `∀ j, ord_j τ ≤ ord_j (monMul θ₁ θ₂)`. -/
theorem pbwBasis_mul_mem_span {K σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) (θ₁ θ₂ : WeylMonomial σ) :
    universalPbwBasis K σ θ₁ * universalPbwBasis K σ θ₂ ∈
      Submodule.span K ((universalPbwBasis K σ) ''
        {τ : WeylMonomial σ |
          ∀ j, monBlockOrder part j τ ≤ monBlockOrder part j (monMul θ₁ θ₂)}) := by
  have hsub : universalPbwBasis K σ θ₁ * universalPbwBasis K σ θ₂ -
      universalPbwBasis K σ (monMul θ₁ θ₂) ∈
      Submodule.span K ((universalPbwBasis K σ) ''
        {τ : WeylMonomial σ |
          ∀ j, monBlockOrder part j τ ≤ monBlockOrder part j (monMul θ₁ θ₂)}) :=
    Submodule.span_mono (by rintro _ ⟨τ, ⟨h1, _⟩, rfl⟩; exact ⟨τ, h1, rfl⟩)
      (pbwBasis_mul_sub_monMul_mem_span (K := K) part θ₁ θ₂)
  have hlead : universalPbwBasis K σ (monMul θ₁ θ₂) ∈
      Submodule.span K ((universalPbwBasis K σ) ''
        {τ : WeylMonomial σ |
          ∀ j, monBlockOrder part j τ ≤ monBlockOrder part j (monMul θ₁ θ₂)}) :=
    Submodule.subset_span ⟨monMul θ₁ θ₂, fun _ ↦ le_rfl, rfl⟩
  simpa using Submodule.add_mem _ hsub hlead

/-- If `∀ j, ord_j τ ≤ ord_j θ` and `ord τ < ord θ`, then `ord_{j₀} τ < ord_{j₀} θ` for some
block `j₀`. -/
theorem exists_blockOrder_lt_of_le_of_totalOrder_lt {σ : Type*} {p : ℕ} [Fintype σ]
    {part : σ → Fin p} {τ θ : WeylMonomial σ}
    (hle : ∀ j, monBlockOrder part j τ ≤ monBlockOrder part j θ)
    (hlt : monTotalOrder τ < monTotalOrder θ) :
    ∃ j₀ : Fin p, monBlockOrder part j₀ τ < monBlockOrder part j₀ θ := by
  by_contra hnot; push Not at hnot
  have hsum : monTotalOrder τ = monTotalOrder θ := by
    rw [← sum_monBlockOrder part τ, ← sum_monBlockOrder part θ]
    exact Finset.sum_congr rfl fun j _ ↦ le_antisymm (hle j) (hnot j)
  omega

/-- **Divisibility corollary (`main.tex:284–288`)**: if `monDivides θ θ'`, then
`universalPbwBasis K σ θ' = universalPbwBasis K σ (monQuo θ' θ) * universalPbwBasis K σ θ - rem`
for some `rem` in the `K`-span of `universalPbwBasis K σ τ` with
`(∀ j, monBlockOrder part j τ ≤ monBlockOrder part j θ') ∧ monTotalOrder τ < monTotalOrder θ'`. -/
theorem pbwBasis_monQuo_mul_sub_eq {K σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {θ θ' : WeylMonomial σ} (h : monDivides θ θ') :
    ∃ rem ∈ Submodule.span K ((universalPbwBasis K σ) ''
        {τ : WeylMonomial σ |
          (∀ j, monBlockOrder part j τ ≤ monBlockOrder part j θ') ∧
            monTotalOrder τ < monTotalOrder θ'}),
      universalPbwBasis K σ θ' =
        universalPbwBasis K σ (monQuo θ' θ) * universalPbwBasis K σ θ - rem := by
  refine ⟨universalPbwBasis K σ (monQuo θ' θ) * universalPbwBasis K σ θ -
      universalPbwBasis K σ θ', ?_, by abel⟩
  have hmem := pbwBasis_mul_sub_monMul_mem_span (K := K) part (monQuo θ' θ) θ
  rwa [monMul_monQuo h] at hmem

end PBWDrop

section MultiFiltration

/-- Partitioned multi-filtration `W_{r₁,…,r_p}` on `WeylAlgebra K σ` (`main.tex:243–246`).
It is `⊥` when any `r j < 0`, and otherwise the `K`-span of `universalPbwBasis K σ θ` for
`∀ j, (monBlockOrder part j θ : ℤ) ≤ r j`. -/
noncomputable def weylMultiFilt (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) (r : Fin p → ℤ) : Submodule K (WeylAlgebra K σ) :=
  if ∃ j, r j < 0 then ⊥
  else Submodule.span K ((WeylAlgebra.universalPbwBasis K σ) ''
    {θ : WeylMonomial σ | ∀ j, (monBlockOrder part j θ : ℤ) ≤ r j})

/-- Definitional formula for `weylMultiFilt`. -/
theorem weylMultiFilt_def (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) (r : Fin p → ℤ) :
    weylMultiFilt K part r =
      if ∃ j, r j < 0 then ⊥
      else Submodule.span K ((WeylAlgebra.universalPbwBasis K σ) ''
        {θ : WeylMonomial σ | ∀ j, (monBlockOrder part j θ : ℤ) ≤ r j}) := by rfl

/-- `weylMultiFilt K part r = ⊥` whenever some coordinate `r j < 0`. -/
theorem weylMultiFilt_of_lt_zero (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {r : Fin p → ℤ} (h : ∃ j, r j < 0) : weylMultiFilt K part r = ⊥ := by
  rw [weylMultiFilt_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- Span characterization of `weylMultiFilt K part r` when `0 ≤ r`. -/
theorem weylMultiFilt_of_nonneg (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {r : Fin p → ℤ} (hr : 0 ≤ r) :
    weylMultiFilt K part r =
      Submodule.span K ((WeylAlgebra.universalPbwBasis K σ) ''
        blockMonomials part fun j ↦ (r j).toNat) := by
  have hnot : ¬ ∃ j, r j < 0 := fun ⟨j, hj⟩ ↦ (hr j).not_gt hj
  rw [weylMultiFilt_def, ite_eq_right_iff.mpr fun hex ↦ absurd hex hnot]
  congr 2; ext θ; simp only [mem_blockMonomials_iff]
  exact forall_congr' fun j ↦ by have hj : 0 ≤ r j := hr j; omega

/-- Coordinate support characterization of membership in `weylMultiFilt K part r` when `0 ≤ r`. -/
theorem mem_weylMultiFilt_iff_repr {K : Type*} {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    {part : σ → Fin p} {r : Fin p → ℤ} (hr : 0 ≤ r) {w : WeylAlgebra K σ} :
    w ∈ weylMultiFilt K part r ↔
      ∀ θ ∈ ((universalPbwBasis K σ).repr w).support,
        (monBlockOrder part · θ) ≤ fun j ↦ (r j).toNat := by
  classical
  rw [weylMultiFilt_of_nonneg K part hr]; constructor
  · intro hw
    refine Submodule.span_induction
      (p := fun u _ ↦ ∀ θ ∈ ((universalPbwBasis K σ).repr u).support,
        ∀ j, monBlockOrder part j θ ≤ (r j).toNat)
      ?_ (by simp) (fun x y _ _ hx hy θ hθ ↦ ?_) (fun c x _ hx θ hθ ↦ ?_) hw
    · rintro _ ⟨τ, hτ, rfl⟩ θ hθ; rw [Module.Basis.repr_self] at hθ
      obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hθ); exact hτ
    · rw [map_add] at hθ; rcases Finset.mem_union.mp (Finsupp.support_add hθ) with hxθ | hyθ
      · exact hx θ hxθ
      · exact hy θ hyθ
    · rw [map_smul] at hθ; exact hx θ (Finsupp.support_smul hθ)
  · intro hw; let c := (universalPbwBasis K σ).repr w
    have hsum : w = ∑ θ ∈ c.support, c θ • universalPbwBasis K σ θ := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
        ((universalPbwBasis K σ).linearCombination_repr w).symm
    rw [hsum]; exact Submodule.sum_mem _ fun θ hθ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨θ, hw θ hθ, rfl⟩)

/-- Every PBW basis element with `∀ j, (monBlockOrder part j θ : ℤ) ≤ r j` belongs to
`weylMultiFilt K part r`. -/
theorem universalPbwBasis_mem_weylMultiFilt {K : Type*} {σ : Type*} {p : ℕ} [CommRing K]
    [Fintype σ] (part : σ → Fin p) {r : Fin p → ℤ} (θ : WeylMonomial σ)
    (hθ : ∀ j, (monBlockOrder part j θ : ℤ) ≤ r j) :
    universalPbwBasis K σ θ ∈ weylMultiFilt K part r := by
  have hr : 0 ≤ r := fun j ↦ (Int.natCast_nonneg _).trans (hθ j)
  rw [weylMultiFilt_of_nonneg K part hr]; refine Submodule.subset_span ⟨θ, fun j ↦ ?_, rfl⟩
  dsimp only; exact Int.ofNat_le.mp (by rw [Int.toNat_of_nonneg (hr j)]; exact hθ j)

/-- Monotonicity of `weylMultiFilt K part` with respect to the product order on `Fin p → ℤ`. -/
@[gcongr, mono] theorem weylMultiFilt_mono {K : Type*} {σ : Type*} {p : ℕ} [CommRing K]
    [Fintype σ] {part : σ → Fin p} {r s : Fin p → ℤ} (hrs : r ≤ s) :
    weylMultiFilt K part r ≤ weylMultiFilt K part s := by
  by_cases hr : ∃ j, r j < 0
  · rw [weylMultiFilt_of_lt_zero K part hr]; exact bot_le
  · push Not at hr; have hs : 0 ≤ s := fun j ↦ (hr j).trans (hrs j)
    rw [weylMultiFilt_of_nonneg K part hr, weylMultiFilt_of_nonneg K part hs]
    exact Submodule.span_mono (Set.image_mono (blockMonomials_mono part fun j ↦
      Int.toNat_le_toNat (hrs j)))

/-- `weylMultiFilt K part` is monotone. -/
theorem monotone_weylMultiFilt (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) : Monotone (weylMultiFilt K part) := fun _ _ h ↦ weylMultiFilt_mono h

/-- `weylMultiFilt K part 0` equals the scalar submodule `1`. -/
@[simp, grind =] theorem weylMultiFilt_zero (K : Type*) {σ : Type*} {p : ℕ} [CommRing K]
    [Fintype σ] (part : σ → Fin p) : weylMultiFilt K part 0 = 1 := by
  rw [weylMultiFilt_of_nonneg K part le_rfl]; refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨θ, hθ, rfl⟩
    have h0 : θ = 0 := by
      rw [← monTotalOrder_eq_zero_iff, ← sum_monBlockOrder part θ]
      exact Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (by simpa using hθ j)
    subst h0; simp only [universalPbwBasis_apply, Prod.fst_zero, Prod.snd_zero,
      XMonomial_zero, DMonomial_zero, mul_one]
    exact (Submodule.one_le (P := (1 : Submodule K (WeylAlgebra K σ)))).mp le_rfl
  · rw [Submodule.one_le]
    have h1 : (1 : WeylAlgebra K σ) = universalPbwBasis K σ 0 := by simp
    rw [h1]; exact Submodule.subset_span ⟨0, zero_mem_blockMonomials part _, rfl⟩

/-- `1 ∈ weylMultiFilt K part r` whenever `0 ≤ r`. -/
theorem one_mem_weylMultiFilt {K : Type*} {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {r : Fin p → ℤ} (hr : 0 ≤ r) :
    (1 : WeylAlgebra K σ) ∈ weylMultiFilt K part r := by
  refine weylMultiFilt_mono hr ?_; rw [weylMultiFilt_zero]
  exact (Submodule.one_le (P := (1 : Submodule K (WeylAlgebra K σ)))).mp le_rfl

/-- Exhaustivity of `weylMultiFilt K part` (`⨆ r, W_r = ⊤`). -/
theorem iSup_weylMultiFilt_eq_top (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) : (⨆ r : Fin p → ℤ, weylMultiFilt K part r) = ⊤ := by
  refine eq_top_iff.mpr fun w _ ↦ ?_; let c := (universalPbwBasis K σ).repr w
  have hsum : w = ∑ θ ∈ c.support, c θ • universalPbwBasis K σ θ := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
      ((universalPbwBasis K σ).linearCombination_repr w).symm
  rw [hsum]; exact Submodule.sum_mem _ fun θ _ ↦ Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem (fun j ↦ (monBlockOrder part j θ : ℤ))
      (universalPbwBasis_mem_weylMultiFilt part θ fun _ ↦ le_rfl))

/-- Every element of `WeylAlgebra K σ` belongs to `weylMultiFilt K part r` for some `r`. -/
theorem exists_mem_weylMultiFilt (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) (w : WeylAlgebra K σ) : ∃ r : Fin p → ℤ, w ∈ weylMultiFilt K part r :=
  (Submodule.mem_iSup_of_directed _ (monotone_weylMultiFilt K part).directed_le).mp
    (by rw [iSup_weylMultiFilt_eq_top]; trivial)

/-- Multiplicativity upper bound `W_r * W_s ≤ W_{r + s}` for ALL `r s : Fin p → ℤ`. -/
theorem weylMultiFilt_mul_le (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) (r s : Fin p → ℤ) :
    weylMultiFilt K part r * weylMultiFilt K part s ≤ weylMultiFilt K part (r + s) := by
  by_cases hr : ∃ j, r j < 0
  · rw [weylMultiFilt_of_lt_zero K part hr, Submodule.bot_mul]; exact bot_le
  by_cases hs : ∃ j, s j < 0
  · rw [weylMultiFilt_of_lt_zero K part hs, Submodule.mul_bot]; exact bot_le
  push Not at hr hs; have hrs : 0 ≤ r + s := fun j ↦ add_nonneg (hr j) (hs j)
  rw [weylMultiFilt_of_nonneg K part hr, weylMultiFilt_of_nonneg K part hs, Submodule.mul_le]
  intro a ha b hb
  refine Submodule.span_induction (p := fun u _ ↦ u * b ∈ weylMultiFilt K part (r + s))
    ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact Submodule.add_mem _ h₁ h₂)
    (fun c _ _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) ha
  rintro _ ⟨θ₁, hθ₁, rfl⟩
  refine Submodule.span_induction (p := fun v _ ↦
      universalPbwBasis K σ θ₁ * v ∈ weylMultiFilt K part (r + s))
    ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
    (fun c _ _ hv ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hv) hb
  rintro _ ⟨θ₂, hθ₂, rfl⟩; rw [weylMultiFilt_of_nonneg K part hrs]
  refine Submodule.span_mono ?_ (pbwBasis_mul_mem_span (K := K) part θ₁ θ₂)
  rintro _ ⟨τ, hτ, rfl⟩; refine ⟨τ, fun j ↦ ?_, rfl⟩
  have h1z : (monBlockOrder part j θ₁ : ℤ) ≤ r j := by
    have := Int.ofNat_le.mpr (hθ₁ j); rwa [Int.toNat_of_nonneg (hr j)] at this
  have h2z : (monBlockOrder part j θ₂ : ℤ) ≤ s j := by
    have := Int.ofNat_le.mpr (hθ₂ j); rwa [Int.toNat_of_nonneg (hs j)] at this
  have hsumz : (monBlockOrder part j τ : ℤ) ≤ r j + s j := by
    have h3 : (monBlockOrder part j τ : ℤ) ≤
        (monBlockOrder part j θ₁ : ℤ) + (monBlockOrder part j θ₂ : ℤ) := by
      exact_mod_cast (by simpa [monBlockOrder_monMul] using hτ j)
    omega
  dsimp only; exact Int.ofNat_le.mp (by rw [Int.toNat_of_nonneg (hrs j)]; exact hsumz)

private lemma finset_exists_sub_fun_sum_eq {ι : Type*} (S : Finset ι)
    (f : ι → ℕ) : ∀ k ≤ ∑ i ∈ S, f i, ∃ g : ι → ℕ, (∀ i, g i ≤ f i) ∧
      (∀ i ∉ S, g i = 0) ∧ ∑ i ∈ S, g i = k := by
  classical
  induction S using Finset.induction with
  | empty => intro k hk; simp only [Finset.sum_empty, Nat.le_zero] at hk; subst hk
             exact ⟨0, fun _ ↦ Nat.zero_le _, fun _ _ ↦ rfl, rfl⟩
  | insert x S' hx ih =>
    intro k hk; rw [Finset.sum_insert hx] at hk
    let k' := min k (∑ i ∈ S', f i)
    obtain ⟨g', hg'le, hg'out, hg'sum⟩ := ih k' (min_le_right k _)
    refine ⟨fun i ↦ if i = x then k - k' else g' i, fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · dsimp only; split_ifs with hix
      · subst hix; dsimp only [k']; omega
      · exact hg'le i
    · have hix : i ≠ x := fun h ↦ hi (h ▸ Finset.mem_insert_self x S')
      simp [hix, hg'out i (fun h ↦ hi (Finset.mem_insert_of_mem h))]
    · rw [Finset.sum_insert hx, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h : i = x ↦ absurd (h ▸ hi) hx,
        hg'sum]; dsimp only [k']; omega

private lemma exists_monMul_split_of_mem_blockMonomials {σ : Type*} {p : ℕ} [Fintype σ]
    (part : σ → Fin p) {r s : Fin p → ℕ} {θ : WeylMonomial σ}
    (hθ : θ ∈ blockMonomials part (r + s)) :
    ∃ θ₁ ∈ blockMonomials part r, ∃ θ₂ ∈ blockMonomials part s, monMul θ₁ θ₂ = θ := by
  classical
  let f : σ ⊕ σ → ℕ := weylMonomialEquivFun θ
  let fib : Fin p → Finset (σ ⊕ σ) := fun j ↦
    Finset.univ.filter (fun u : σ ⊕ σ ↦ Sum.elim part part u = j)
  have hfib : ∀ j : Fin p, ∃ g : (σ ⊕ σ) → ℕ, (∀ u, g u ≤ f u) ∧
      (∀ u ∉ fib j, g u = 0) ∧ ∑ u ∈ fib j, g u = min (r j) (monBlockOrder part j θ) := by
    intro j; refine finset_exists_sub_fun_sum_eq (fib j) f (min (r j) (monBlockOrder part j θ)) ?_
    rw [← monBlockOrder_eq_sum_sumElim]; exact min_le_right _ _
  choose g hg_le _ hg_sum using hfib
  let gTotal : (σ ⊕ σ) → ℕ := fun u ↦ g (Sum.elim part part u) u
  have hgTotal_le : ∀ u, gTotal u ≤ f u := fun u ↦ hg_le _ u
  let θ₁ : WeylMonomial σ := weylMonomialEquivFun.symm gTotal
  let θ₂ : WeylMonomial σ := weylMonomialEquivFun.symm (fun u ↦ f u - gTotal u)
  have hcongr : ∀ j, ∑ u ∈ fib j, gTotal u = ∑ u ∈ fib j, g j u := fun j ↦
    Finset.sum_congr rfl fun u hu ↦ by
      have hju : Sum.elim part part u = j := (Finset.mem_filter.mp hu).2
      dsimp only [gTotal]; rw [hju]
  refine ⟨θ₁, ?_, θ₂, ?_, ?_⟩
  · intro j; rw [monBlockOrder_eq_sum_sumElim]; simp only [θ₁, Equiv.apply_symm_apply]
    change ∑ u ∈ fib j, gTotal u ≤ r j; rw [hcongr j, hg_sum j]; exact min_le_left _ _
  · intro j; rw [monBlockOrder_eq_sum_sumElim]; simp only [θ₂, Equiv.apply_symm_apply]
    have hsum1 : ∑ u ∈ fib j, gTotal u = min (r j) (monBlockOrder part j θ) := by
      rw [hcongr j, hg_sum j]
    have hsum2 : ∑ u ∈ fib j, (f u - gTotal u) + ∑ u ∈ fib j, gTotal u = ∑ u ∈ fib j, f u := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Nat.sub_add_cancel (hgTotal_le u)
    have htot : ∑ u ∈ fib j, f u = monBlockOrder part j θ :=
      (monBlockOrder_eq_sum_sumElim part j θ).symm
    have hle := hθ j; simp only [Pi.add_apply] at hle
    change ∑ u ∈ fib j, (f u - gTotal u) ≤ s j; omega
  · ext x
    · have := hgTotal_le (Sum.inl x)
      change gTotal (Sum.inl x) + (f (Sum.inl x) - gTotal (Sum.inl x)) = θ.1 x
      have hf : f (Sum.inl x) = θ.1 x := rfl; omega
    · have := hgTotal_le (Sum.inr x)
      change gTotal (Sum.inr x) + (f (Sum.inr x) - gTotal (Sum.inr x)) = θ.2 x
      have hf : f (Sum.inr x) = θ.2 x := rfl; omega

/-- **Exact multiplicativity (`main.tex:246`)**: `W_r * W_s = W_{r + s}` when `0 ≤ r` and
`0 ≤ s`. -/
theorem weylMultiFilt_mul_weylMultiFilt {K σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {r s : Fin p → ℤ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    weylMultiFilt K part r * weylMultiFilt K part s = weylMultiFilt K part (r + s) := by
  refine le_antisymm (weylMultiFilt_mul_le K part r s) ?_
  have hrs : 0 ≤ r + s := fun j ↦ add_nonneg (hr j) (hs j)
  rw [weylMultiFilt_of_nonneg K part hrs, Submodule.span_le]
  rintro _ ⟨θ, hθ, rfl⟩
  have hstrong : ∀ m : ℕ, ∀ τ : WeylMonomial σ, monTotalOrder τ ≤ m →
      τ ∈ blockMonomials part (fun j ↦ (r j + s j).toNat) →
      universalPbwBasis K σ τ ∈ weylMultiFilt K part r * weylMultiFilt K part s := by
    intro m; induction m with
    | zero =>
      intro τ hτ _
      have h0 : τ = 0 := (monTotalOrder_eq_zero_iff τ).mp (Nat.eq_zero_of_le_zero hτ)
      subst h0; rw [show universalPbwBasis K σ (0 : WeylMonomial σ) = 1 * 1 by simp]
      exact Submodule.mul_mem_mul (one_mem_weylMultiFilt part hr) (one_mem_weylMultiFilt part hs)
    | succ m ih =>
      intro τ hτm hτ_box
      have hbox' : τ ∈ blockMonomials part ((fun j ↦ (r j).toNat) + (fun j ↦ (s j).toNat)) := by
        intro j; have := hτ_box j; simp only [Pi.add_apply]
        rw [← Int.ofNat_le, Int.natCast_add, Int.toNat_of_nonneg (hr j),
          Int.toNat_of_nonneg (hs j)]
        have h' : (monBlockOrder part j τ : ℤ) ≤ ((r j + s j).toNat : ℤ) := Int.ofNat_le.mpr this
        have hrsj : 0 ≤ r j + s j := hrs j; rwa [Int.toNat_of_nonneg hrsj] at h'
      obtain ⟨θ₁, hθ₁, θ₂, hθ₂, hmul⟩ := exists_monMul_split_of_mem_blockMonomials part hbox'
      have hm1 : universalPbwBasis K σ θ₁ ∈ weylMultiFilt K part r :=
        universalPbwBasis_mem_weylMultiFilt part θ₁ fun j ↦ by
          have := Int.ofNat_le.mpr (hθ₁ j); dsimp only at this
          rwa [Int.toNat_of_nonneg (hr j)] at this
      have hm2 : universalPbwBasis K σ θ₂ ∈ weylMultiFilt K part s :=
        universalPbwBasis_mem_weylMultiFilt part θ₂ fun j ↦ by
          have := Int.ofNat_le.mpr (hθ₂ j); dsimp only at this
          rwa [Int.toNat_of_nonneg (hs j)] at this
      have hdrop := pbwBasis_mul_sub_monMul_mem_span (K := K) part θ₁ θ₂
      rw [hmul] at hdrop
      have hrem : universalPbwBasis K σ θ₁ * universalPbwBasis K σ θ₂ -
          universalPbwBasis K σ τ ∈ weylMultiFilt K part r * weylMultiFilt K part s := by
        refine Submodule.span_induction
          (p := fun w _ ↦ w ∈ weylMultiFilt K part r * weylMultiFilt K part s)
          ?_ (zero_mem _) (fun _ _ _ _ ↦ add_mem) (fun c _ _ ↦ Submodule.smul_mem _ c) hdrop
        rintro _ ⟨τ', ⟨hτ'le, hτ'lt⟩, rfl⟩
        exact ih τ' (by omega) fun j ↦ (hτ'le j).trans (hτ_box j)
      simpa using sub_mem (Submodule.mul_mem_mul hm1 hm2) hrem
  exact hstrong (monTotalOrder θ) θ le_rfl hθ

/-- `K`-basis of `weylMultiFilt K part r` indexed by `{θ // θ ∈ blockMonomials part ...}`
whenever `0 ≤ r`. -/
noncomputable def weylMultiFiltBasis (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {r : Fin p → ℤ} (hr : 0 ≤ r) :
    Module.Basis (blockMonomials part fun j ↦ (r j).toNat) K (weylMultiFilt K part r) :=
  let v : blockMonomials part (fun j ↦ (r j).toNat) → weylMultiFilt K part r := fun θ ↦
    ⟨universalPbwBasis K σ θ.1, universalPbwBasis_mem_weylMultiFilt part θ.1 fun j ↦ by
      have := Int.ofNat_le.mpr (θ.2 j); dsimp only at this
      rwa [Int.toNat_of_nonneg (hr j)] at this⟩
  Module.Basis.mk (v := v)
    (LinearIndependent.of_comp (weylMultiFilt K part r).subtype
      ((show (weylMultiFilt K part r).subtype ∘ v = universalPbwBasis K σ ∘ Subtype.val from
        funext fun _ ↦ rfl).symm ▸ (universalPbwBasis K σ).linearIndependent.comp
          Subtype.val Subtype.val_injective))
    (fun ⟨w, hw⟩ _ ↦ by
      rw [weylMultiFilt_of_nonneg K part hr] at hw
      refine Submodule.span_induction
        (p := fun u hu ↦ (⟨u, (weylMultiFilt_of_nonneg K part hr).symm ▸ hu⟩ :
          weylMultiFilt K part r) ∈ Submodule.span K (Set.range v))
        ?_ (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
        (fun c _ _ ↦ Submodule.smul_mem _ c) hw
      rintro _ ⟨θ, hθ, rfl⟩; exact Submodule.subset_span ⟨⟨θ, hθ⟩, rfl⟩)

/-- Every step `weylMultiFilt K part r` is a finitely generated `K`-module. -/
instance instModuleFinite_weylMultiFilt (K : Type*) {σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) (r : Fin p → ℤ) : Module.Finite K (weylMultiFilt K part r) := by
  by_cases hr : ∃ j, r j < 0
  · rw [weylMultiFilt_of_lt_zero K part hr]; infer_instance
  · push Not at hr
    have _ : Finite (blockMonomials part fun j ↦ (r j).toNat) :=
      (finite_blockMonomials part _).to_subtype
    exact Module.Finite.of_basis (weylMultiFiltBasis K part hr)

/-- **Dimension formula (`main.tex:425`)**: over a field `K` and `0 ≤ r`, `finrank K (W_r)` equals
`∏ j, ((r j).toNat + 2 * blockCard part j).choose (2 * blockCard part j)`. -/
theorem finrank_weylMultiFilt (K : Type*) {σ : Type*} {p : ℕ} [Field K] [Fintype σ]
    (part : σ → Fin p) {r : Fin p → ℤ} (hr : 0 ≤ r) :
    Module.finrank K (weylMultiFilt K part r) =
      ∏ j : Fin p,
        ((r j).toNat + 2 * Order.blockCard part j).choose (2 * Order.blockCard part j) := by
  let _ : Fintype (blockMonomials part fun j ↦ (r j).toNat) :=
    (finite_blockMonomials part _).fintype
  rw [Module.finrank_eq_card_basis (weylMultiFiltBasis K part hr), ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, ncard_blockMonomials]

/-- **Univariate bridge**: for `p = 1`, `weylMultiFilt K (fun _ ↦ 0) (fun _ ↦ m)` coincides with
`WeylAlgebra.bernsteinFiltration K σ m`. -/
theorem weylMultiFilt_one_eq_bernsteinFiltration (K : Type*) {σ : Type*} [CommRing K] [Fintype σ]
    (m : ℕ) :
    weylMultiFilt K (fun _ : σ ↦ (0 : Fin 1)) (fun _ ↦ (m : ℤ)) =
      WeylAlgebra.bernsteinFiltration K σ m := by
  rw [weylMultiFilt_of_nonneg K _ (fun _ ↦ Int.natCast_nonneg m), bernsteinFiltration_def]
  congr 1; ext w
  simp only [Set.mem_image, mem_blockMonomials_iff, Int.toNat_natCast, Set.mem_ofPred_eq]
  have hsum : ∀ α β : σ →₀ ℕ, monBlockOrder (fun _ : σ ↦ (0 : Fin 1)) 0 (α, β) =
      (α.sum fun _ d ↦ d) + (β.sum fun _ d ↦ d) := fun α β ↦ by
    calc monBlockOrder (fun _ : σ ↦ (0 : Fin 1)) 0 (α, β)
        = ∑ j : Fin 1, monBlockOrder (fun _ : σ ↦ (0 : Fin 1)) j (α, β) :=
          (Fin.sum_univ_one (fun j ↦ monBlockOrder (fun _ : σ ↦ (0 : Fin 1)) j (α, β))).symm
      _ = monTotalOrder (α, β) := sum_monBlockOrder _ _
      _ = (α.sum fun _ d ↦ d) + (β.sum fun _ d ↦ d) := monTotalOrder_eq_finsupp_sum _
  constructor
  · rintro ⟨⟨α, β⟩, h, rfl⟩
    exact ⟨α, β, (hsum α β) ▸ h 0, universalPbwBasis_apply (k := K) (α, β)⟩
  · rintro ⟨α, β, h, rfl⟩
    exact ⟨(α, β), fun j ↦ by rw [Fin.eq_zero j, hsum α β]; exact h,
      universalPbwBasis_apply (k := K) (α, β)⟩

/-- **Definition 3.1 (`main.tex:248–267`)**: a `ℤ^p`-indexed family `F` of `K`-subspaces of a left
`WeylAlgebra K σ`-module `M` is a `p`-dimensional multi-filtration if it is monotone, exhaustive,
bounded below (`F r = ⊥` when some coordinate falls below `r₀`), and compatible with
`weylMultiFilt`. -/
structure IsMultiFiltration {K σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    (F : (Fin p → ℤ) → Submodule K M) : Prop where
  /-- (i) Monotonicity in the product order on `Fin p → ℤ`. -/
  mono : Monotone F
  /-- (ii) Exhaustivity: `⨆ r, F r = ⊤`. -/
  iSup_eq_top : (⨆ r : Fin p → ℤ, F r) = ⊤
  /-- (iii) Lower boundedness: `F r = ⊥` when some coordinate falls below `r₀`. -/
  exists_bot : ∃ r₀ : Fin p → ℤ, ∀ r : Fin p → ℤ, (∃ j, r j < r₀ j) → F r = ⊥
  /-- (iv) Multi-filtration action compatibility: `W_r • F s ⊆ F (r + s)`. -/
  smul_mem : ∀ r s : Fin p → ℤ, ∀ a ∈ weylMultiFilt K part r, ∀ m ∈ F s, a • m ∈ F (r + s)

/-- Equivalence unfolding `IsMultiFiltration` into its four defining conditions. -/
theorem isMultiFiltration_iff {K σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    (F : (Fin p → ℤ) → Submodule K M) :
    IsMultiFiltration part F ↔
      Monotone F ∧ (⨆ r : Fin p → ℤ, F r) = ⊤ ∧
      (∃ r₀ : Fin p → ℤ, ∀ r : Fin p → ℤ, (∃ j, r j < r₀ j) → F r = ⊥) ∧
      (∀ r s : Fin p → ℤ, ∀ a ∈ weylMultiFilt K part r, ∀ m ∈ F s, a • m ∈ F (r + s)) :=
  ⟨fun h ↦ ⟨h.mono, h.iSup_eq_top, h.exists_bot, h.smul_mem⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- **Definition 3.1 (excellent multi-filtration, `main.tex:268–269`)**: a `p`-dimensional
multi-filtration whose steps are all finite over `K` and which satisfies `W_r • F h = F (r + h)`
for some `h : Fin p → ℤ` and all `r : Fin p → ℕ`. -/
structure IsExcellentMultiFiltration {K σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    (F : (Fin p → ℤ) → Submodule K M) : Prop extends IsMultiFiltration part F where
  /-- Every filtration step is finitely generated over `K`. -/
  finite_step : ∀ r : Fin p → ℤ, Module.Finite K (F r)
  /-- Shift generation: `W_r • F h = F (r + h)` for all `r : Fin p → ℕ`. -/
  exists_shift : ∃ h : Fin p → ℤ, ∀ r : Fin p → ℕ,
    Submodule.span K {x : M | ∃ a ∈ weylMultiFilt K part (Nat.cast ∘ r),
      ∃ m ∈ F h, a • m = x} = F (Nat.cast ∘ r + h)

/-- Equivalence unfolding `IsExcellentMultiFiltration`. -/
theorem isExcellentMultiFiltration_iff {K σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    (F : (Fin p → ℤ) → Submodule K M) :
    IsExcellentMultiFiltration part F ↔
      IsMultiFiltration part F ∧ (∀ r : Fin p → ℤ, Module.Finite K (F r)) ∧
      (∃ h : Fin p → ℤ, ∀ r : Fin p → ℕ,
        Submodule.span K {x : M | ∃ a ∈ weylMultiFilt K part (Nat.cast ∘ r),
          ∃ m ∈ F h, a • m = x} = F (Nat.cast ∘ r + h)) :=
  ⟨fun h ↦ ⟨h.toIsMultiFiltration, h.finite_step, h.exists_shift⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every element of `M` lies in some step `F r` of a multi-filtration `F`. -/
theorem IsMultiFiltration.exists_mem {K σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    {part : σ → Fin p} {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    {F : (Fin p → ℤ) → Submodule K M} (hF : IsMultiFiltration part F) (m : M) :
    ∃ r : Fin p → ℤ, m ∈ F r :=
  (Submodule.mem_iSup_of_directed F hF.mono.directed_le).mp (by rw [hF.iSup_eq_top]; trivial)

/-- Every element of `M` lies in `F (Nat.cast ∘ r)` for some nonnegative `r : Fin p → ℕ`. -/
theorem IsMultiFiltration.exists_mem_nonneg {K σ : Type*} {p : ℕ} [CommRing K] [Fintype σ]
    {part : σ → Fin p} {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    {F : (Fin p → ℤ) → Submodule K M} (hF : IsMultiFiltration part F) (m : M) :
    ∃ r : Fin p → ℕ, m ∈ F (Nat.cast ∘ r) := by
  obtain ⟨r, hr⟩ := hF.exists_mem m
  exact ⟨fun j ↦ (r j).toNat, hF.mono (fun j ↦ by simp) hr⟩

/-- Standard multi-filtration `∑ i : Fin m, W_r • z i` induced by a tuple `z : Fin m → M`
(`main.tex:271`). -/
noncomputable def stdMultiFilt (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    (z : Fin m → M) (r : Fin p → ℤ) : Submodule K M :=
  ∑ i : Fin m, (weylMultiFilt K part r).map
    ((LinearMap.toSpanSingleton (WeylAlgebra K σ) M (z i)).restrictScalars K)

/-- Definitional formula for `stdMultiFilt`. -/
theorem stdMultiFilt_def (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    (z : Fin m → M) (r : Fin p → ℤ) :
    stdMultiFilt K part z r =
      ∑ i : Fin m, (weylMultiFilt K part r).map
        ((LinearMap.toSpanSingleton (WeylAlgebra K σ) M (z i)).restrictScalars K) := by rfl

private lemma stdMultiFilt_eq_iSup (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    (z : Fin m → M) (r : Fin p → ℤ) :
    stdMultiFilt K part z r = ⨆ i : Fin m, (weylMultiFilt K part r).map
      ((LinearMap.toSpanSingleton (WeylAlgebra K σ) M (z i)).restrictScalars K) := by
  let F : Fin m → Submodule K M := fun i ↦ (weylMultiFilt K part r).map
    ((LinearMap.toSpanSingleton (WeylAlgebra K σ) M (z i)).restrictScalars K)
  have hsum : ∀ s : Finset (Fin m), ∑ i ∈ s, F i = s.sup F := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [Submodule.zero_eq_bot]
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sup_insert, ih, Submodule.add_eq_sup]
  rw [stdMultiFilt_def, hsum Finset.univ]
  exact le_antisymm (Finset.sup_le fun i _ ↦ le_iSup F i)
    (iSup_le fun i ↦ Finset.le_sup (f := F) (Finset.mem_univ i))

/-- `stdMultiFilt K part z r` vanishes whenever some coordinate `r j < 0`. -/
theorem stdMultiFilt_of_lt_zero (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    (z : Fin m → M) {r : Fin p → ℤ} (h : ∃ j, r j < 0) : stdMultiFilt K part z r = ⊥ := by
  simp [stdMultiFilt_eq_iSup, weylMultiFilt_of_lt_zero K part h]

/-- Each generator `z i` belongs to `stdMultiFilt K part z r` when `0 ≤ r`. -/
theorem generator_mem_stdMultiFilt {K : Type*} {σ : Type*} {p m : ℕ} [CommRing K] [Fintype σ]
    (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    (z : Fin m → M) {r : Fin p → ℤ} (hr : 0 ≤ r) (i : Fin m) :
    z i ∈ stdMultiFilt K part z r := by
  rw [stdMultiFilt_eq_iSup]
  exact Submodule.mem_iSup_of_mem i ⟨1, one_mem_weylMultiFilt part hr, by simp⟩

/-- **Standard multi-filtration theorem (`main.tex:271`)**: when `z : Fin m → M` generates `M`
over `WeylAlgebra K σ`, `stdMultiFilt K part z` is an excellent `p`-dimensional multi-filtration.
-/
theorem isExcellentMultiFiltration_stdMultiFilt (K : Type*) {σ : Type*} {p m : ℕ} [CommRing K]
    [Fintype σ] (part : σ → Fin p) {M : Type*} [AddCommGroup M] [Module K M]
    [Module (WeylAlgebra K σ) M] [IsScalarTower K (WeylAlgebra K σ) M]
    {z : Fin m → M} (hz : Submodule.span (WeylAlgebra K σ) (Set.range z) = ⊤) :
    IsExcellentMultiFiltration part (stdMultiFilt K part z) := by
  have hmono : Monotone (stdMultiFilt K part z) := fun r s hrs ↦ by
    rw [stdMultiFilt_eq_iSup, stdMultiFilt_eq_iSup]
    exact iSup_mono fun i ↦ Submodule.map_mono (weylMultiFilt_mono hrs)
  have hsmul : ∀ r s : Fin p → ℤ, ∀ a ∈ weylMultiFilt K part r,
      ∀ x ∈ stdMultiFilt K part z s, a • x ∈ stdMultiFilt K part z (r + s) := by
    intro r s a ha x hx
    let la : M →ₗ[K] M :=
      { toFun := (a • ·), map_add' := smul_add a
        map_smul' := fun c y ↦ by
          rw [← algebraMap_smul (WeylAlgebra K σ) c y, ← mul_smul, ← Algebra.commutes, mul_smul,
            algebraMap_smul]; rfl }
    change x ∈ (stdMultiFilt K part z (r + s)).comap la
    refine (?_ : stdMultiFilt K part z s ≤ (stdMultiFilt K part z (r + s)).comap la) hx
    rw [stdMultiFilt_eq_iSup]; refine iSup_le fun i ↦ ?_; rintro _ ⟨b, hb, rfl⟩
    change a • (b • z i) ∈ stdMultiFilt K part z (r + s)
    rw [← mul_smul, stdMultiFilt_eq_iSup]
    exact Submodule.mem_iSup_of_mem i
      ⟨a * b, weylMultiFilt_mul_le K part r s (Submodule.mul_mem_mul ha hb), rfl⟩
  have hiSup : (⨆ r : Fin p → ℤ, stdMultiFilt K part z r) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : x ∈ Submodule.span (WeylAlgebra K σ) (Set.range z) := by rw [hz]; trivial
    refine Submodule.span_induction
      (p := fun y _ ↦ y ∈ ⨆ r : Fin p → ℤ, stdMultiFilt K part z r)
      ?_ (zero_mem _) (fun _ _ _ _ ↦ add_mem) (fun w y _ hy ↦ ?_) hx
    · rintro _ ⟨i, rfl⟩
      exact Submodule.mem_iSup_of_mem 0 (generator_mem_stdMultiFilt part z le_rfl i)
    · obtain ⟨ry, hry⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).mp hy
      obtain ⟨rw, hrw⟩ := exists_mem_weylMultiFilt K part w
      exact Submodule.mem_iSup_of_mem (rw + ry) (hsmul rw ry w hrw y hry)
  have hfin : ∀ r : Fin p → ℤ, Module.Finite K (stdMultiFilt K part z r) := fun r ↦ by
    rw [stdMultiFilt_def]
    refine Finset.sum_induction _ (fun S : Submodule K M ↦ Module.Finite K S)
      (fun _ _ h₁ h₂ ↦ by rw [Submodule.add_eq_sup]; exact Submodule.finite_sup _ _)
      (by rw [Submodule.zero_eq_bot]; infer_instance) fun i _ ↦ Module.Finite.map _ _
  have hshift : ∃ h : Fin p → ℤ, ∀ r : Fin p → ℕ,
      Submodule.span K {x : M | ∃ a ∈ weylMultiFilt K part (Nat.cast ∘ r),
        ∃ m' ∈ stdMultiFilt K part z h, a • m' = x} =
        stdMultiFilt K part z (Nat.cast ∘ r + h) := by
    refine ⟨0, fun r ↦ le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
    · rintro _ ⟨a, ha, y, hy, rfl⟩; exact hsmul (Nat.cast ∘ r) 0 a ha y hy
    · rw [add_zero, stdMultiFilt_eq_iSup]; refine iSup_le fun i ↦ ?_; rintro _ ⟨a, ha, rfl⟩
      exact Submodule.subset_span
        ⟨a, ha, z i, generator_mem_stdMultiFilt part z le_rfl i, by simp⟩
  exact ⟨⟨hmono, hiSup, ⟨0, fun _ h ↦ stdMultiFilt_of_lt_zero K part z h⟩, hsmul⟩, hfin, hshift⟩

/-- The multi-filtration `weylMultiFilt K part` itself is an excellent multi-filtration on
`WeylAlgebra K σ`. -/
theorem isExcellentMultiFiltration_weylMultiFilt (K : Type*) {σ : Type*} {p : ℕ} [CommRing K]
    [Fintype σ] (part : σ → Fin p) :
    IsExcellentMultiFiltration part (weylMultiFilt K part) where
  mono := monotone_weylMultiFilt K part
  iSup_eq_top := iSup_weylMultiFilt_eq_top K part
  exists_bot := ⟨0, fun _ h ↦ weylMultiFilt_of_lt_zero K part h⟩
  smul_mem r s a ha b hb := weylMultiFilt_mul_le K part r s (Submodule.mul_mem_mul ha hb)
  finite_step r := instModuleFinite_weylMultiFilt K part r
  exists_shift := by
    refine ⟨0, fun r ↦ le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact weylMultiFilt_mul_le K part (Nat.cast ∘ r) 0 (Submodule.mul_mem_mul ha hb)
    · intro a ha; rw [add_zero] at ha
      exact Submodule.subset_span ⟨a, ha, 1, one_mem_weylMultiFilt part le_rfl, by simp⟩

end MultiFiltration

section MonomialOrders

private def monKey {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (i : Fin p)
    (θ : WeylMonomial σ) :
    ℕ ×ₗ Lex (Fin p → ℕ) ×ₗ Lex (σ → ℕ) ×ₗ Lex (σ → ℕ) ×ₗ Lex (σ → ℕ ×ₗ ℕ) :=
  toLex (monBlockOrder part i θ,
    toLex (toLex (fun j : Fin p ↦ monBlockOrder part j θ),
      toLex (toLex (fun s : σ ↦ if part s = i then θ.1 s else 0),
        toLex (toLex (fun s : σ ↦ if part s = i then θ.2 s else 0),
          toLex (fun s : σ ↦ toLex (θ.1 s, θ.2 s))))))

private lemma monKey_injective {σ : Type*} {p : ℕ} [Fintype σ] (part : σ → Fin p) (i : Fin p) :
    Function.Injective (monKey part i) := by
  intro θ₁ θ₂ h
  have h5 : (fun s : σ ↦ toLex (θ₁.1 s, θ₁.2 s)) = fun s : σ ↦ toLex (θ₂.1 s, θ₂.2 s) :=
    congrArg (fun k : ℕ ×ₗ Lex (Fin p → ℕ) ×ₗ Lex (σ → ℕ) ×ₗ Lex (σ → ℕ) ×ₗ Lex (σ → ℕ ×ₗ ℕ) ↦
      ofLex (ofLex (ofLex (ofLex (ofLex k).2).2).2).2) h
  ext s
  · exact congrArg (fun f : σ → ℕ ×ₗ ℕ ↦ (ofLex (f s)).1) h5
  · exact congrArg (fun f : σ → ℕ ×ₗ ℕ ↦ (ofLex (f s)).2) h5

/-- The `i`-th partitioned term order `<_i` on Weyl monomials (`main.tex:275–280`):
orders first by `ord_i θ`, then by `(ord_1 θ, …, ord_{i-1} θ, ord_{i+1} θ, …, ord_p θ)`,
then by `x`-exponents on block `i`, then `∂`-exponents on block `i`, and finally by
the remaining `(α_s, β_s)` pairs. -/
def monLT {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (i : Fin p)
    (θ₁ θ₂ : WeylMonomial σ) : Prop :=
  monKey part i θ₁ < monKey part i θ₂

private lemma monLT_iff_monKey {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (i : Fin p) (θ₁ θ₂ : WeylMonomial σ) :
    monLT part i θ₁ θ₂ ↔ monKey part i θ₁ < monKey part i θ₂ := Iff.rfl

/-- Unfolding characterization of `monLT part i θ₁ θ₂` in terms of `monBlockOrder` and
`Pi.Lex`. -/
theorem monLT_iff {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ] (part : σ → Fin p) (i : Fin p)
    (θ₁ θ₂ : WeylMonomial σ) :
    monLT part i θ₁ θ₂ ↔
      monBlockOrder part i θ₁ < monBlockOrder part i θ₂ ∨
      (monBlockOrder part i θ₁ = monBlockOrder part i θ₂ ∧
        (Pi.Lex (· < ·) (· < ·)
          (fun j : Fin p ↦ monBlockOrder part j θ₁) (fun j ↦ monBlockOrder part j θ₂) ∨
        ((∀ j : Fin p, monBlockOrder part j θ₁ = monBlockOrder part j θ₂) ∧
          (Pi.Lex (· < ·) (· < ·) (fun s : σ ↦ if part s = i then θ₁.1 s else 0)
            (fun s ↦ if part s = i then θ₂.1 s else 0) ∨
          ((∀ s : σ, part s = i → θ₁.1 s = θ₂.1 s) ∧
            (Pi.Lex (· < ·) (· < ·) (fun s : σ ↦ if part s = i then θ₁.2 s else 0)
              (fun s ↦ if part s = i then θ₂.2 s else 0) ∨
            ((∀ s : σ, part s = i → θ₁.2 s = θ₂.2 s) ∧
              Pi.Lex (· < ·) (fun a b : ℕ × ℕ ↦ a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2)
                (fun s : σ ↦ (θ₁.1 s, θ₁.2 s)) (fun s ↦ (θ₂.1 s, θ₂.2 s))))))))) := by
  rw [monLT_iff_monKey, monKey, monKey]; simp only [Prod.Lex.toLex_lt_toLex, toLex_inj]
  have hpi3 : ∀ (f g : σ → ℕ ×ₗ ℕ), (toLex f < toLex g) ↔
      Pi.Lex (· < ·) (fun a b : ℕ × ℕ ↦ a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2)
        (fun s ↦ ofLex (f s)) (fun s ↦ ofLex (g s)) := fun f g ↦ by
    change Pi.Lex (· < ·) (· < ·) f g ↔ _; simp only [Pi.Lex, Prod.Lex.lt_iff]; rfl
  have hfn : ∀ (f g : σ → ℕ), (fun s : σ ↦ if part s = i then f s else 0) =
      (fun s : σ ↦ if part s = i then g s else 0) ↔ (∀ s : σ, part s = i → f s = g s) :=
    fun f g ↦ ⟨fun h s hs ↦ by have := congrFun h s; simpa [hs] using this,
      fun h ↦ funext fun s ↦ by split_ifs with hs <;> [exact h s hs; rfl]⟩
  have hfn0 : (fun j : Fin p ↦ monBlockOrder part j θ₁) =
      (fun j : Fin p ↦ monBlockOrder part j θ₂) ↔
      ∀ j : Fin p, monBlockOrder part j θ₁ = monBlockOrder part j θ₂ := funext_iff
  change _ ↔ _; simp only [hpi3, hfn0, hfn, ofLex_toLex]; rfl

/-- Each term order `monLT part i` is a strict total order on `WeylMonomial σ`. -/
theorem isStrictTotalOrder_monLT {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (i : Fin p) : IsStrictTotalOrder (WeylMonomial σ) (monLT part i) where
  irrefl θ h := lt_irrefl (monKey part i θ) h
  trans _ _ _ h₁₂ h₂₃ := lt_trans h₁₂ h₂₃
  trichotomous θ₁ θ₂ h₁₂ h₂₁ := by
    rcases lt_trichotomy (monKey part i θ₁) (monKey part i θ₂) with h | h | h
    · exact absurd h h₁₂
    · exact monKey_injective part i h
    · exact absurd h h₂₁

/-- Each term order `monLT part i` is well-founded (`main.tex:280`). -/
theorem wellFoundedLT_monLT {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (i : Fin p) : WellFounded (monLT part i) :=
  InvImage.wf (monKey part i) wellFounded_lt

/-- Irreflexivity of `monLT`. -/
theorem monLT_irrefl {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (i : Fin p) (θ : WeylMonomial σ) : ¬ monLT part i θ θ :=
  (isStrictTotalOrder_monLT part i).irrefl θ

/-- Transitivity of `monLT`. -/
theorem monLT_trans {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    {part : σ → Fin p} {i : Fin p} {θ₁ θ₂ θ₃ : WeylMonomial σ}
    (h₁₂ : monLT part i θ₁ θ₂) (h₂₃ : monLT part i θ₂ θ₃) : monLT part i θ₁ θ₃ :=
  (isStrictTotalOrder_monLT part i).trans θ₁ θ₂ θ₃ h₁₂ h₂₃

/-- Asymmetry of `monLT`. -/
theorem monLT_asymm {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    {part : σ → Fin p} {i : Fin p} {θ₁ θ₂ : WeylMonomial σ}
    (h : monLT part i θ₁ θ₂) : ¬ monLT part i θ₂ θ₁ :=
  fun h' ↦ monLT_irrefl part i θ₁ (monLT_trans h h')

/-- Trichotomy of `monLT`. -/
theorem monLT_trichotomous {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (i : Fin p) (θ₁ θ₂ : WeylMonomial σ) :
    monLT part i θ₁ θ₂ ∨ θ₁ = θ₂ ∨ monLT part i θ₂ θ₁ := by
  rcases lt_trichotomy (monKey part i θ₁) (monKey part i θ₂) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (monKey_injective part i h))
  · exact Or.inr (Or.inr h)

private lemma piLex_if_add_left {σ : Type*} {p : ℕ} [LinearOrder σ] (part : σ → Fin p)
    (i : Fin p) (f g h : σ → ℕ)
    (hl : Pi.Lex (· < ·) (· < ·) (fun s ↦ if part s = i then g s else 0)
      (fun s ↦ if part s = i then h s else 0)) :
    Pi.Lex (· < ·) (· < ·) (fun s ↦ if part s = i then f s + g s else 0)
      (fun s ↦ if part s = i then f s + h s else 0) := by
  rcases hl with ⟨s, hs1, hs2⟩; refine ⟨s, fun t ht ↦ ?_, ?_⟩
  · have h1 := hs1 t ht; dsimp only at h1 ⊢
    split_ifs with hp <;> [simp [by simpa [hp] using h1]; rfl]
  · dsimp only at hs2 ⊢; split_ifs with hp
    · simpa using (by simpa [hp] using hs2 : g s < h s)
    · simp [hp] at hs2

/-- Left translation compatibility of `monLT` with `monMul`. -/
theorem monLT_add_left {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (i : Fin p) (τ : WeylMonomial σ) {θ₁ θ₂ : WeylMonomial σ}
    (h : monLT part i θ₁ θ₂) : monLT part i (monMul τ θ₁) (monMul τ θ₂) := by
  rw [monLT_iff] at h ⊢
  rcases h with hord | ⟨hord, hrest⟩
  · left; simp [hord]
  · refine Or.inr ⟨by simp [hord], ?_⟩
    rcases hrest with ⟨j, hj1, hj2⟩ | ⟨hordall, hrest⟩
    · left; exact ⟨j, fun k hk ↦ by simp [hj1 k hk], by simp [hj2]⟩
    · refine Or.inr ⟨fun j ↦ by simp [hordall j], ?_⟩
      rcases hrest with hX | ⟨hX, hrest⟩
      · left; exact piLex_if_add_left part i τ.1 θ₁.1 θ₂.1 hX
      · refine Or.inr ⟨fun s hs ↦ by simp [hX s hs], ?_⟩
        rcases hrest with hD | ⟨hD, ⟨s, hs1, hs2⟩⟩
        · left; exact piLex_if_add_left part i τ.2 θ₁.2 θ₂.2 hD
        · refine Or.inr ⟨fun s hs ↦ by simp [hD s hs], s, fun t ht ↦ ?_, ?_⟩
          · have h1 := hs1 t ht; simp only [Prod.ext_iff] at h1 ⊢
            exact ⟨by simp [h1.1], by simp [h1.2]⟩
          · dsimp only at hs2 ⊢; rcases hs2 with hs2 | ⟨h1, hs2⟩
            · left; simpa using hs2
            · right; exact ⟨by simp [h1], by simpa using hs2⟩

/-- Right translation compatibility of `monLT` with `monMul`. -/
theorem monLT_add_right {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (i : Fin p) (τ : WeylMonomial σ) {θ₁ θ₂ : WeylMonomial σ}
    (h : monLT part i θ₁ θ₂) : monLT part i (monMul θ₁ τ) (monMul θ₂ τ) := by
  rw [monMul_comm θ₁ τ, monMul_comm θ₂ τ]; exact monLT_add_left part i τ h

/-- No Weyl monomial is strictly less than `0` in `monLT part i`. -/
theorem not_monLT_zero {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (i : Fin p) (θ : WeylMonomial σ) : ¬ monLT part i θ 0 := by
  intro h; rw [monLT_iff] at h
  rcases h with hord | ⟨_, ⟨j, _, hj2⟩ | ⟨_, ⟨s, _, hs2⟩ | ⟨_, ⟨s, _, hs2⟩ | ⟨_, ⟨s, _, hs2⟩⟩⟩⟩⟩
  · simp at hord
  · simp at hj2
  · dsimp only at hs2; split_ifs at hs2 <;> simp at hs2
  · dsimp only at hs2; split_ifs at hs2 <;> simp at hs2
  · simp at hs2

/-- `0` is minimal among all Weyl monomials under `monLT part i`. -/
theorem monLT_zero_le {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (i : Fin p) (θ : WeylMonomial σ) : θ = 0 ∨ monLT part i 0 θ := by
  rcases monLT_trichotomous part i 0 θ with h | rfl | h
  · exact Or.inr h
  · exact Or.inl rfl
  · exact absurd h (not_monLT_zero part i θ)

/-- Any nonzero Weyl monomial is strictly greater than `0` in `monLT part i`. -/
theorem monLT_zero_of_ne_zero {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (i : Fin p) {θ : WeylMonomial σ} (h : θ ≠ 0) : monLT part i 0 θ :=
  (monLT_zero_le part i θ).resolve_left fun h0 ↦ h h0

/-- `monLT part i 0 θ ↔ θ ≠ 0`. -/
theorem zero_monLT_iff {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (i : Fin p) (θ : WeylMonomial σ) : monLT part i 0 θ ↔ θ ≠ 0 :=
  ⟨fun h h0 ↦ monLT_irrefl part i 0 (h0 ▸ h), monLT_zero_of_ne_zero part i⟩

/-- Strict `monBlockOrder part i` inequality implies `monLT part i`. -/
theorem monLT_of_blockOrder_lt {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    {part : σ → Fin p} {i : Fin p} {θ₁ θ₂ : WeylMonomial σ}
    (h : monBlockOrder part i θ₁ < monBlockOrder part i θ₂) : monLT part i θ₁ θ₂ :=
  (monLT_iff part i θ₁ θ₂).mpr (Or.inl h)

/-- `monLT part i θ₁ θ₂` implies `monBlockOrder part i θ₁ ≤ monBlockOrder part i θ₂`. -/
theorem monBlockOrder_le_of_monLT {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    {part : σ → Fin p} {i : Fin p} {θ₁ θ₂ : WeylMonomial σ}
    (h : monLT part i θ₁ θ₂) : monBlockOrder part i θ₁ ≤ monBlockOrder part i θ₂ := by
  rw [monLT_iff] at h
  cases h with
  | inl hlt => exact hlt.le
  | inr heq => exact heq.1.le

/-- Tie-breaking in `monLT part i` by an earlier block order `j₀`. -/
theorem monLT_of_blockOrder_eq_of_lt {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    {part : σ → Fin p} {i j₀ : Fin p} {θ₁ θ₂ : WeylMonomial σ}
    (hi : monBlockOrder part i θ₁ = monBlockOrder part i θ₂)
    (hprev : ∀ j < j₀, monBlockOrder part j θ₁ = monBlockOrder part j θ₂)
    (hj₀ : monBlockOrder part j₀ θ₁ < monBlockOrder part j₀ θ₂) : monLT part i θ₁ θ₂ :=
  (monLT_iff part i θ₁ θ₂).mpr (Or.inr ⟨hi, Or.inl ⟨j₀, hprev, hj₀⟩⟩)

/-- **Block-domination drop criterion (`main.tex:287`)**: if `∀ j, ord_j τ ≤ ord_j θ` and
`ord τ < ord θ`, then `monLT part i τ θ` holds for EVERY `i : Fin p`. -/
theorem monLT_of_blockOrder_le_and_totalOrder_lt {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (i : Fin p) {τ θ : WeylMonomial σ}
    (hle : ∀ j, monBlockOrder part j τ ≤ monBlockOrder part j θ)
    (hlt : monTotalOrder τ < monTotalOrder θ) : monLT part i τ θ := by
  by_cases hi : monBlockOrder part i τ < monBlockOrder part i θ
  · exact monLT_of_blockOrder_lt hi
  · have hieq : monBlockOrder part i τ = monBlockOrder part i θ := le_antisymm (hle i) (by omega)
    obtain ⟨j₁, hj₁⟩ := exists_blockOrder_lt_of_le_of_totalOrder_lt hle hlt
    classical
    let S : Finset (Fin p) :=
      Finset.univ.filter fun j ↦ monBlockOrder part j τ < monBlockOrder part j θ
    have hS : S.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁⟩⟩
    let j₀ := S.min' hS
    have hprev : ∀ j < j₀, monBlockOrder part j τ = monBlockOrder part j θ := fun j hj ↦ by
      have hnot : j ∉ S := fun hm ↦ (Finset.min'_le S j hm).not_gt hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm (hle j) hnot
    exact monLT_of_blockOrder_eq_of_lt hieq hprev (Finset.mem_filter.mp (S.min'_mem hS)).2

/-- Strict divisibility implies `monLT part i` for every `i`. -/
theorem monLT_of_divides_ne {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (i : Fin p) {θ₁ θ₂ : WeylMonomial σ}
    (hdiv : monDivides θ₁ θ₂) (hne : θ₁ ≠ θ₂) : monLT part i θ₁ θ₂ :=
  monLT_of_blockOrder_le_and_totalOrder_lt part i
    (fun j ↦ monBlockOrder_le_of_monDivides part j hdiv)
    (monTotalOrder_lt_of_monDivides_ne hdiv hne)

/-- Multiplying by a nonzero monomial strictly increases a monomial in every `monLT part i`. -/
theorem monLT_self_monMul_of_ne_zero {σ : Type*} {p : ℕ} [Fintype σ] [LinearOrder σ]
    (part : σ → Fin p) (i : Fin p) (θ : WeylMonomial σ) {τ : WeylMonomial σ} (hτ : τ ≠ 0) :
    monLT part i θ (monMul θ τ) := by
  simpa using monLT_add_left part i θ (monLT_zero_of_ne_zero part i hτ)

end MonomialOrders

end Papers.arxiv_2404_02069
