module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Multi-indices
   coproducts from ODEs to singular SPDEs", arXiv:2405.11314, https://arxiv.org/abs/2405.11314,
   DOI: https://doi.org/10.1090/tran/9411. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MvPolynomial.WeightedBilin
public import PaperLib.Algebra.NonAssoc.Novikov
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# ODE Multi-Indices, Fertility, Derivation `D`, Elementary Differentials, Forests, and Pairings

This module formalizes Section 2 of Y. Bruned and Y. Hou,
*Multi-indices coproducts from ODEs to singular SPDEs* (`arXiv:2405.11314`,
`Explicit_formulae_coproduct_Main.tex`, lines 2512–2577),
establishing the algebraic, analytic, and combinatorial foundations of ODE multi-indices:

1. **ODE multi-indices and population condition (`\eqref{population_ODE}`)**:
   Abstract variables `(z_k)_{k \in \mathbb{N}}` are modeled canonically in
   `MvPolynomial ℕ R` with monomials `z^\beta = \mathrm{monomial}\,\beta\,1`
   (`monomial_one_eq_prod`), fertility `[\beta] = \sum_{k \in \mathbb{N}} (1 - k) \beta(k)`
   (`fertility`), the population predicate `IsPopulated \beta := (fertility \beta = 1)`,
   the populated subtype `Populated`, and positive/negative population witnesses.
2. **Derivation `D`, Gel'fand–Dorfman Novikov algebra, and elementary differentials
   (`\eqref{derivation_ODE}`, `\eqref{elementary_differential_ODE}`)**:
   The derivation `odeDeriv R := \sum_{k \in \mathbb{N}} z_{k+1} \partial_{z_k}` lowers fertility
   by `1` per application (`fertility_of_mem_support_iterate_odeDeriv`) and equips
   `NovikovAlg R := GelfandDorfman (odeDeriv R) 0` with canonical `LeftNovikovRing` and
   `LeftNovikovAlgebra R` structures (`novikovAlg_mul_val`). For smooth functions `f : ℝ → ℝ`
   (`ContDiff ℝ ∞ f`), elementary differentials `elemDiff f p y` satisfy the differential morphism
   identity `elemDiff f (odeDeriv ℝ q) y = \partial_y (elemDiff f q) y` (`elemDiff_odeDeriv`,
   `elemDiff_mul_odeDeriv`, `elemDiff_novikovMul`).
3. **Norms, forests, symmetry factors, and inner products
   (`\eqref{symmetry_factor_1}`, `\eqref{symmetry_factor_2}`, `\eqref{inner_product}`)**:
   Multi-index norms (`odeNorm`), forest norms (`forestNorm`), forest lengths (`forestLength`),
   unordered forest encodings `ofTuple`, the canonical forest polynomial algebra
   `MvPolynomial Populated R` (`forestBasis`), multi-index and forest symmetry factors
   (`symFactor`, `forestExtSym`, `forestSym`) with tuple-counting bridge
   (`forestExtSym_ofTuple_mul_card_filter`), and the diagonal orthogonal pairings `pair` and
   `forestPair` together with basis expansions over characteristic-zero fields and
   `[Nontrivial R]` witnesses.

## Main declarations

In `Papers.arxiv_2405_11314.Ode`:

- `monomial_one_eq_prod`, `fertility`, `fertility_sub_single_add_succ`, `IsPopulated`,
  `Populated`, `isPopulated_exOne`, `isPopulated_exEC`
- `odeDeriv`, `odeDeriv_eq_sum_elementaryShift`, `fertility_of_mem_support_odeDeriv`,
  `fertility_of_mem_support_iterate_odeDeriv`, `NovikovAlg`, `novikovAlg_mul_val`
- `elemDiff`, `elemDiff_monomial_one`, `elemDiff_odeDeriv`, `elemDiff_mul_odeDeriv`,
  `elemDiff_novikovMul`
- `odeNorm`, `forestNorm`, `forestLength`, `ofTuple`, `forestBasis`
- `symFactor`, `forestExtSym`, `forestSym`, `forestExtSym_ofTuple_mul_card_filter`
- `pair`, `pair_monomial_mul_monomial`, `eq_sum_pair_div_monomial`, `forestPair`,
  `eq_sum_forestPair_div_monomial`

## Source correspondence

- `Explicit_formulae_coproduct_Main.tex`:
  - `\eqref{elementary_differential_ODE}`: `Ode.elemDiff`, `Ode.elemDiff_monomial_one`,
    `Ode.elemDiff_odeDeriv`, `Ode.elemDiff_mul_odeDeriv`, `Ode.elemDiff_novikovMul`.
  - `\eqref{population_ODE}`: `Ode.monomial_one_eq_prod`, `Ode.fertility`, `Ode.IsPopulated`,
    `Ode.Populated`, `Ode.not_isPopulated_zero`, `Ode.isPopulated_single_zero`,
    `Ode.isPopulated_exOne`, `Ode.isPopulated_exEC`, `Ode.not_isPopulated_z0sq_z1`.
  - `\eqref{derivation_ODE}`: `Ode.odeDeriv`, `Ode.odeDeriv_X`, `Ode.odeDeriv_monomial`,
    `Ode.odeDeriv_eq_sum_elementaryShift`, `Ode.NovikovAlg`, `Ode.novikovAlg_mul_val`.
  - `\eqref{symmetry_factor_1}`: `Ode.odeNorm`, `Ode.symFactor`.
  - `\eqref{symmetry_factor_2}`: `Ode.forestNorm`, `Ode.forestLength`, `Ode.ofTuple`,
    `Ode.forestBasis`, `Ode.forestExtSym`, `Ode.forestSym`,
    `Ode.forestExtSym_ofTuple_mul_card_filter`.
  - `\eqref{inner_product}`: `Ode.pair`, `Ode.eq_sum_pair_div_monomial`, `Ode.forestPair`,
    `Ode.eq_sum_forestPair_div_monomial`.

## Formalization Notes

None for Section 2. Note that `elemDiff_odeDeriv` and `elemDiff_mul_odeDeriv` take the smooth
regularity hypothesis `ContDiff ℝ ∞ f` matching $f \in \mathcal{C}^{\infty}$ in the source rather
than analytic `ContDiff ℝ ⊤ f` (`ω` in `ℕ∞ω`).
-/

@[expose] public section

namespace Papers.arxiv_2405_11314.Ode

open scoped ContDiff

/-! ### 1. ODE Multi-Indices and Population Condition -/

section Population

/-- Canonical representation of the ODE multi-index monomial `z^β` as the finite product
`∏ k ∈ β.support, MvPolynomial.X k ^ β k` in `MvPolynomial ℕ R`. -/
theorem monomial_one_eq_prod {R : Type*} [CommSemiring R] (β : ℕ →₀ ℕ) :
    MvPolynomial.monomial β (1 : R) = ∏ k ∈ β.support, MvPolynomial.X k ^ β k :=
  (MvPolynomial.prod_X_pow_eq_monomial (R := R) (s := β)).symm

/-- Fertility `[\beta] = \sum_{k \in \mathbb{N}} (1 - k) \beta(k)` of an ODE multi-index
`β : ℕ →₀ ℕ`. -/
def fertility (β : ℕ →₀ ℕ) : ℤ :=
  β.sum fun k c ↦ (1 - (k : ℤ)) * (c : ℤ)

/-- Definitional expansion of `fertility`. -/
theorem fertility_def (β : ℕ →₀ ℕ) :
    fertility β = β.sum fun k c ↦ (1 - (k : ℤ)) * (c : ℤ) := rfl

@[simp, grind =]
theorem fertility_zero : fertility 0 = 0 :=
  Finsupp.sum_zero_index

@[simp, grind =]
theorem fertility_single (k c : ℕ) :
    fertility (Finsupp.single k c) = (1 - (k : ℤ)) * (c : ℤ) := by
  rw [fertility_def, Finsupp.sum_single_index]
  simp

@[simp, grind =]
theorem fertility_add (α β : ℕ →₀ ℕ) :
    fertility (α + β) = fertility α + fertility β :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

/-- Additivity of `fertility` over finite sums of ODE multi-indices. -/
theorem fertility_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) :
    fertility (∑ i ∈ s, f i) = ∑ i ∈ s, fertility (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, fertility_add, Finset.sum_insert hi, ih]

/-- Substituting one occurrence of `z_k` by `z_{k+1}` decreases `fertility` by `1`. -/
theorem fertility_sub_single_add_succ {β : ℕ →₀ ℕ} {k : ℕ} (hk : 0 < β k) :
    fertility (β - Finsupp.single k 1 + Finsupp.single (k + 1) 1) = fertility β - 1 := by
  have hle : Finsupp.single k 1 ≤ β := Finsupp.single_le_iff.mpr hk
  have hsplit : fertility β = fertility (β - Finsupp.single k 1) + (1 - (k : ℤ)) := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle, fertility_add, fertility_single]
    simp
  rw [fertility_add, fertility_single, hsplit]
  push_cast
  ring

/-- The ODE population condition `[\beta] = 1` selecting multi-indices appearing in Picard
iterations. -/
def IsPopulated (β : ℕ →₀ ℕ) : Prop :=
  fertility β = 1

@[simp, grind =]
theorem isPopulated_iff (β : ℕ →₀ ℕ) : IsPopulated β ↔ fertility β = 1 :=
  Iff.rfl

/-- Subtype of populated ODE multi-indices `\mathcal{M}`. -/
abbrev Populated :=
  {β : ℕ →₀ ℕ // IsPopulated β}

/-- Every populated ODE multi-index has at least one `z_0` variable (`0 < β 0`). -/
theorem IsPopulated.pos_zero {β : ℕ →₀ ℕ} (hβ : IsPopulated β) : 0 < β 0 := by
  have hle : fertility β ≤ (β 0 : ℤ) := by
    rw [fertility_def, Finsupp.sum]
    have hnonpos : ∀ k ∈ β.support, k ≠ 0 → (1 - (k : ℤ)) * (β k : ℤ) ≤ 0 := by
      intro k _ hk0
      have hk1 : (1 : ℤ) ≤ k := Int.ofNat_le.mpr (Nat.one_le_iff_ne_zero.mpr hk0)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk1) (Int.natCast_nonneg _)
    by_cases h0 : 0 ∈ β.support
    · rw [← Finset.add_sum_erase _ _ h0, Nat.cast_zero, sub_zero, one_mul]
      have hsum : ∑ k ∈ β.support.erase 0, (1 - (k : ℤ)) * (β k : ℤ) ≤ 0 :=
        Finset.sum_nonpos fun k hk ↦ hnonpos k (Finset.mem_of_mem_erase hk)
          (Finset.ne_of_mem_erase hk)
      linarith
    · have hβ0 : β 0 = 0 := Finsupp.notMem_support_iff.mp h0
      have hsum : ∑ k ∈ β.support, (1 - (k : ℤ)) * (β k : ℤ) ≤ 0 :=
        Finset.sum_nonpos fun k hk ↦ hnonpos k hk (fun hk0 ↦ h0 (hk0 ▸ hk))
      omega
  rw [isPopulated_iff] at hβ
  omega

/-- No populated ODE multi-index is zero. -/
theorem IsPopulated.ne_zero {β : ℕ →₀ ℕ} (hβ : IsPopulated β) : β ≠ 0 := by
  intro h
  have hpos := hβ.pos_zero
  simp [h] at hpos

/-- The empty multi-index `z^0` is not populated. -/
theorem not_isPopulated_zero : ¬ IsPopulated 0 := by
  simp [isPopulated_iff]

/-- The single root multi-index `z_0` is populated. -/
theorem isPopulated_single_zero : IsPopulated (Finsupp.single 0 1) := by
  simp [isPopulated_iff]

instance : Nonempty Populated :=
  ⟨⟨Finsupp.single 0 1, isPopulated_single_zero⟩⟩

/-- Positive witness from the first example: `z_0^2 z_1 z_2` is populated. -/
theorem isPopulated_exOne :
    IsPopulated (2 • Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) := by
  simp [isPopulated_iff, Finsupp.smul_single]

/-- Positive witness from the extraction-contraction example: `z_0^2 z_2` is populated. -/
theorem isPopulated_exEC :
    IsPopulated (2 • Finsupp.single 0 1 + Finsupp.single 2 1) := by
  simp [isPopulated_iff, Finsupp.smul_single]

/-- Negative population witness: `z_0^2 z_1` has fertility `2 ≠ 1` and is not populated. -/
theorem not_isPopulated_z0sq_z1 :
    ¬ IsPopulated (2 • Finsupp.single 0 1 + Finsupp.single 1 1) := by
  simp [isPopulated_iff, Finsupp.smul_single]

end Population

/-! ### 2. Derivation `D`, Gel'fand–Dorfman Novikov Algebra, and Elementary Differentials -/

section DerivationAndNovikov

/-- The ODE derivation `D = \sum_{k \in \mathbb{N}} z_{k+1} \partial_{z_k}` on
`MvPolynomial ℕ R`. -/
noncomputable def odeDeriv (R : Type*) [CommSemiring R] :
    Derivation R (MvPolynomial ℕ R) (MvPolynomial ℕ R) :=
  MvPolynomial.mkDerivation R fun k ↦ MvPolynomial.X (k + 1)

/-- Definitional expansion of `odeDeriv`. -/
theorem odeDeriv_def (R : Type*) [CommSemiring R] :
    odeDeriv R = MvPolynomial.mkDerivation R fun k ↦ MvPolynomial.X (k + 1) := rfl

@[simp, grind =]
theorem odeDeriv_X (R : Type*) [CommSemiring R] (k : ℕ) :
    odeDeriv R (MvPolynomial.X k) = MvPolynomial.X (k + 1) := by
  rw [odeDeriv_def, MvPolynomial.mkDerivation_X]

/-- Action of `odeDeriv R` on a monomial `MvPolynomial.monomial β a` expressed via
`MvPolynomial.elementaryShift`. -/
theorem odeDeriv_monomial_eq_sum_elementaryShift (R : Type*) [CommSemiring R] (β : ℕ →₀ ℕ)
    (a : R) :
    odeDeriv R (MvPolynomial.monomial β a) =
      ∑ k ∈ β.support, MvPolynomial.elementaryShift k (k + 1) (MvPolynomial.monomial β a) := by
  rw [odeDeriv_def, MvPolynomial.mkDerivation_monomial, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkpos : 0 < β k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
  rw [MvPolynomial.elementaryShift_monomial, ite_eq_left hkpos, MvPolynomial.smul_eq_C_mul,
    smul_eq_mul, ← mul_assoc, MvPolynomial.C_mul_monomial, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_comm a]

/-- Action of `odeDeriv R` on a monomial `MvPolynomial.monomial β a`. -/
theorem odeDeriv_monomial (R : Type*) [CommSemiring R] (β : ℕ →₀ ℕ) (a : R) :
    odeDeriv R (MvPolynomial.monomial β a) =
      β.sum fun k c ↦
        MvPolynomial.monomial (β - Finsupp.single k 1 + Finsupp.single (k + 1) 1)
          ((c : R) * a) := by
  rw [odeDeriv_monomial_eq_sum_elementaryShift, Finsupp.sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkpos : 0 < β k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
  rw [MvPolynomial.elementaryShift_monomial, ite_eq_left hkpos]

/-- Explicit finite-sum expansion of `odeDeriv R p` in terms of `MvPolynomial.elementaryShift`
whenever `p.vars ⊆ s`. -/
theorem odeDeriv_eq_sum_elementaryShift {R : Type*} [CommSemiring R] {p : MvPolynomial ℕ R}
    {s : Finset ℕ} (hs : p.vars ⊆ s) :
    odeDeriv R p = ∑ k ∈ s, MvPolynomial.elementaryShift k (k + 1) p := by
  conv_lhs => rw [p.as_sum, map_sum]
  conv_rhs => rw [p.as_sum, Finset.sum_congr rfl (fun k _ ↦ map_sum _ _ _), Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [odeDeriv_monomial_eq_sum_elementaryShift]
  have hsub : β.support ⊆ s := (MvPolynomial.support_subset_vars_of_mem_support hβ).trans hs
  refine Finset.sum_subset hsub fun k _ hk ↦ ?_
  have h0 : ¬ 0 < β k := by simp [Finsupp.notMem_support_iff.mp hk]
  rw [MvPolynomial.elementaryShift_monomial, ite_eq_right h0]

/-- Every monomial appearing in `odeDeriv R (monomial β a)` has fertility `fertility β - 1`. -/
theorem fertility_of_mem_support_odeDeriv {R : Type*} [CommSemiring R] {β γ : ℕ →₀ ℕ} {a : R}
    (hγ : γ ∈ (odeDeriv R (MvPolynomial.monomial β a)).support) :
    fertility γ = fertility β - 1 := by
  rw [odeDeriv_monomial_eq_sum_elementaryShift] at hγ
  obtain ⟨k, hk, hγk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ)
  have hkpos : 0 < β k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
  rw [MvPolynomial.elementaryShift_monomial, ite_eq_left hkpos] at hγk
  have hEq : γ = β - Finsupp.single k 1 + Finsupp.single (k + 1) 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγk)
  rw [hEq, fertility_sub_single_add_succ hkpos]

/-- Every monomial appearing in `(odeDeriv R)^[n] (monomial β a)` has fertility
`fertility β - n`. -/
theorem fertility_of_mem_support_iterate_odeDeriv {R : Type*} [CommSemiring R] (n : ℕ)
    {β γ : ℕ →₀ ℕ} {a : R}
    (hγ : γ ∈ ((odeDeriv R)^[n] (MvPolynomial.monomial β a)).support) :
    fertility γ = fertility β - (n : ℤ) := by
  induction n generalizing γ with
  | zero =>
    rw [Function.iterate_zero_apply] at hγ
    have hEq : γ = β := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)
    simp [hEq]
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hγ
    set p := (odeDeriv R)^[n] (MvPolynomial.monomial β a)
    have hsum : odeDeriv R p =
        ∑ δ ∈ p.support, odeDeriv R (MvPolynomial.monomial δ (p.coeff δ)) := by
      conv_lhs => rw [p.as_sum, map_sum]
    rw [hsum] at hγ
    obtain ⟨δ, hδ, hγδ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ)
    rw [fertility_of_mem_support_odeDeriv hγδ, ih hδ]
    push_cast
    ring

/-- The Gel'fand–Dorfman left Novikov `R`-algebra on `MvPolynomial ℕ R` induced by `odeDeriv R`,
with product `z^{\beta'} \triangleright z^\beta = z^{\beta'} D(z^\beta)`. -/
abbrev NovikovAlg (R : Type*) [CommRing R] :=
  GelfandDorfman (odeDeriv R) 0

/-- Evaluation of the Novikov product in `NovikovAlg R` on wrapped polynomials:
`(ofGelfandDorfman p * ofGelfandDorfman q).val = p * odeDeriv R q`. -/
theorem novikovAlg_mul_val {R : Type*} [CommRing R] (p q : MvPolynomial ℕ R) :
    ((GelfandDorfman.ofGelfandDorfman p : NovikovAlg R) *
      (GelfandDorfman.ofGelfandDorfman q : NovikovAlg R)).val = p * odeDeriv R q := by
  rw [GelfandDorfman.mul_val, GelfandDorfman.val_ofGelfandDorfman,
    GelfandDorfman.val_ofGelfandDorfman, zero_mul, zero_mul, add_zero]

end DerivationAndNovikov

section ElementaryDifferentials

/-- Elementary differential `F_f[p](y)` evaluating `z_k` at the `k`-th derivative `f^{(k)}(y)`
(`iteratedDeriv k f y`). -/
noncomputable def elemDiff (f : ℝ → ℝ) (p : MvPolynomial ℕ ℝ) (y : ℝ) : ℝ :=
  MvPolynomial.eval (fun k ↦ iteratedDeriv k f y) p

/-- Definitional expansion of `elemDiff`. -/
theorem elemDiff_def (f : ℝ → ℝ) (p : MvPolynomial ℕ ℝ) (y : ℝ) :
    elemDiff f p y = MvPolynomial.eval (fun k ↦ iteratedDeriv k f y) p := rfl

@[simp, grind =]
theorem elemDiff_zero (f : ℝ → ℝ) (y : ℝ) : elemDiff f 0 y = 0 := by
  rw [elemDiff_def, map_zero]

@[simp, grind =]
theorem elemDiff_one (f : ℝ → ℝ) (y : ℝ) : elemDiff f 1 y = 1 := by
  rw [elemDiff_def, map_one]

@[simp, grind =]
theorem elemDiff_C (f : ℝ → ℝ) (a y : ℝ) : elemDiff f (MvPolynomial.C a) y = a := by
  rw [elemDiff_def, MvPolynomial.eval_C]

@[simp, grind =]
theorem elemDiff_X (f : ℝ → ℝ) (k : ℕ) (y : ℝ) :
    elemDiff f (MvPolynomial.X k) y = iteratedDeriv k f y := by
  rw [elemDiff_def, MvPolynomial.eval_X]

@[simp, grind =]
theorem elemDiff_add (f : ℝ → ℝ) (p q : MvPolynomial ℕ ℝ) (y : ℝ) :
    elemDiff f (p + q) y = elemDiff f p y + elemDiff f q y := by
  rw [elemDiff_def, map_add, elemDiff_def, elemDiff_def]

@[simp, grind =]
theorem elemDiff_mul (f : ℝ → ℝ) (p q : MvPolynomial ℕ ℝ) (y : ℝ) :
    elemDiff f (p * q) y = elemDiff f p y * elemDiff f q y := by
  rw [elemDiff_def, map_mul, elemDiff_def, elemDiff_def]

/-- Evaluation of `elemDiff f` on a monic monomial `z^\beta`
(`\eqref{elementary_differential_ODE}`):
`F_f[z^\beta](y) = \prod_{k \in \mathrm{supp}(\beta)} (f^{(k)}(y))^{\beta(k)}`. -/
@[simp, grind =]
theorem elemDiff_monomial_one (f : ℝ → ℝ) (β : ℕ →₀ ℕ) (y : ℝ) :
    elemDiff f (MvPolynomial.monomial β 1) y = ∏ k ∈ β.support, (iteratedDeriv k f y) ^ β k := by
  rw [elemDiff_def, MvPolynomial.eval_monomial, one_mul, Finsupp.prod]

/-- Pointwise derivative characterization for `elemDiff f q` under differentiability of all
iterated derivatives of `f` at `y`. -/
theorem hasDerivAt_elemDiff {f : ℝ → ℝ} (q : MvPolynomial ℕ ℝ) (y : ℝ)
    (hf : ∀ k : ℕ, DifferentiableAt ℝ (iteratedDeriv k f) y) :
    HasDerivAt (fun t ↦ elemDiff f q t) (elemDiff f (odeDeriv ℝ q) y) y := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simpa only [elemDiff_C, MvPolynomial.derivation_C, elemDiff_zero] using hasDerivAt_const y a
  | add p r ihp ihr =>
    simpa only [elemDiff_add, map_add] using ihp.fun_add ihr
  | mul_X p k ihp =>
    have hk : HasDerivAt (fun t ↦ iteratedDeriv k f t) (iteratedDeriv (k + 1) f y) y := by
      simpa only [iteratedDeriv_succ] using (hf k).hasDerivAt
    have hmul : HasDerivAt (fun t ↦ elemDiff f (p * MvPolynomial.X k) t)
        (elemDiff f (odeDeriv ℝ p) y * iteratedDeriv k f y +
          elemDiff f p y * iteratedDeriv (k + 1) f y) y := by
      simpa only [elemDiff_mul, elemDiff_X] using ihp.fun_mul hk
    have hder : elemDiff f (odeDeriv ℝ p) y * iteratedDeriv k f y +
        elemDiff f p y * iteratedDeriv (k + 1) f y =
        elemDiff f (odeDeriv ℝ (p * MvPolynomial.X k)) y := by
      simp only [(odeDeriv ℝ).leibniz p (MvPolynomial.X k), smul_eq_mul, odeDeriv_X,
        elemDiff_add, elemDiff_mul, elemDiff_X, mul_comm (MvPolynomial.X k), add_comm]
    exact hder ▸ hmul

/-- Morphism identity for the derivation `odeDeriv ℝ` on smooth functions `f : ℝ → ℝ`:
`F_f[D(q)](y) = \partial_y F_f[q](y)`. -/
theorem elemDiff_odeDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (q : MvPolynomial ℕ ℝ) (y : ℝ) :
    elemDiff f (odeDeriv ℝ q) y = _root_.deriv (fun t ↦ elemDiff f q t) y := by
  have hdiff : ∀ k : ℕ, DifferentiableAt ℝ (iteratedDeriv k f) y := fun k ↦
    hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) y
  exact (hasDerivAt_elemDiff q y hdiff).deriv.symm

/-- Morphism identity for `p * D(q)` on smooth functions `f : ℝ → ℝ`:
`F_f[p * D(q)](y) = F_f[p](y) * \partial_y F_f[q](y)`. -/
theorem elemDiff_mul_odeDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p q : MvPolynomial ℕ ℝ) (y : ℝ) :
    elemDiff f (p * odeDeriv ℝ q) y =
      elemDiff f p y * _root_.deriv (fun t ↦ elemDiff f q t) y := by
  rw [elemDiff_mul, elemDiff_odeDeriv hf q y]

/-- Novikov morphism property for `NovikovAlg ℝ`
(`F_f[x \triangleright y] = F_f[x] \partial_y F_f[y]`):
evaluating `elemDiff f` on the Novikov product `(x * y).val`. -/
theorem elemDiff_novikovMul {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x y : NovikovAlg ℝ) (y₀ : ℝ) :
    elemDiff f (x * y).val y₀ =
      elemDiff f x.val y₀ * _root_.deriv (fun t ↦ elemDiff f y.val t) y₀ := by
  rw [GelfandDorfman.mul_val, zero_mul, zero_mul, add_zero]
  exact elemDiff_mul_odeDeriv hf x.val y.val y₀

end ElementaryDifferentials

/-! ### 3. Norms, Forests, Symmetry Factors, and Inner Products -/

section NormsAndForests

/-- Total degree norm `|z^\beta| = \sum_{k \in \mathbb{N}} \beta(k)` of an ODE multi-index. -/
def odeNorm (β : ℕ →₀ ℕ) : ℕ :=
  β.degree

/-- Definitional expansion of `odeNorm`. -/
theorem odeNorm_def (β : ℕ →₀ ℕ) : odeNorm β = β.degree := rfl

@[simp, grind =]
theorem odeNorm_zero : odeNorm 0 = 0 := by
  simp [odeNorm_def]

@[simp, grind =]
theorem odeNorm_single (k c : ℕ) : odeNorm (Finsupp.single k c) = c := by
  simp [odeNorm_def]

@[simp, grind =]
theorem odeNorm_add (α β : ℕ →₀ ℕ) : odeNorm (α + β) = odeNorm α + odeNorm β := by
  simp [odeNorm_def]

/-- Additivity of `odeNorm` across finite sums. -/
theorem odeNorm_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) :
    odeNorm (∑ i ∈ s, f i) = ∑ i ∈ s, odeNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, odeNorm_add, Finset.sum_insert hi, ih]

@[simp, grind =]
theorem odeNorm_eq_zero_iff (β : ℕ →₀ ℕ) : odeNorm β = 0 ↔ β = 0 :=
  Finsupp.degree_eq_zero_iff β

/-- Every populated ODE multi-index has strictly positive `odeNorm`. -/
theorem IsPopulated.odeNorm_pos {β : ℕ →₀ ℕ} (hβ : IsPopulated β) : 0 < odeNorm β :=
  lt_of_lt_of_le hβ.pos_zero (Finsupp.le_degree 0 β)

/-- Total norm of a forest of populated ODE multi-indices:
`|\tilde{\prod}_i (z^{\beta_i})^{r_i}| = \sum_i r_i |z^{\beta_i}|`. -/
def forestNorm (f : Populated →₀ ℕ) : ℕ :=
  f.sum fun β r ↦ r * β.1.degree

/-- Definitional expansion of `forestNorm`. -/
theorem forestNorm_def (f : Populated →₀ ℕ) :
    forestNorm f = f.sum fun β r ↦ r * β.1.degree := rfl

@[simp, grind =]
theorem forestNorm_zero : forestNorm 0 = 0 :=
  Finsupp.sum_zero_index

@[simp, grind =]
theorem forestNorm_single (β : Populated) (r : ℕ) :
    forestNorm (Finsupp.single β r) = r * odeNorm β.1 := by
  rw [forestNorm_def, odeNorm_def, Finsupp.sum_single_index (zero_mul _)]

@[simp, grind =]
theorem forestNorm_add (f g : Populated →₀ ℕ) :
    forestNorm (f + g) = forestNorm f + forestNorm g :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Additivity of `forestNorm` across finite sums. -/
theorem forestNorm_sum {ι : Type*} (s : Finset ι) (f : ι → Populated →₀ ℕ) :
    forestNorm (∑ i ∈ s, f i) = ∑ i ∈ s, forestNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, forestNorm_add, Finset.sum_insert hi, ih]

/-- A forest has zero `forestNorm` if and only if it is the empty forest `0`. -/
@[simp, grind =]
theorem forestNorm_eq_zero_iff (f : Populated →₀ ℕ) : forestNorm f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun β ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have hmem : β ∈ f.support := Finsupp.mem_support_iff.mpr hne
  have hpos : 0 < f β * β.1.degree :=
    mul_pos (Nat.pos_of_ne_zero hne) β.2.odeNorm_pos
  have hle : f β * β.1.degree ≤ forestNorm f := by
    rw [forestNorm_def, Finsupp.sum]
    exact Finset.single_le_sum (f := fun a ↦ f a * a.1.degree) (fun _ _ ↦ Nat.zero_le _) hmem
  omega

/-- Number of trees `n` in a forest `\tilde{\prod}_{i=1}^n z^{\beta_i}`. -/
def forestLength (f : Populated →₀ ℕ) : ℕ :=
  f.degree

/-- Definitional expansion of `forestLength`. -/
theorem forestLength_def (f : Populated →₀ ℕ) : forestLength f = f.degree := rfl

@[simp, grind =]
theorem forestLength_zero : forestLength 0 = 0 := by
  simp [forestLength_def]

@[simp, grind =]
theorem forestLength_single (β : Populated) (r : ℕ) :
    forestLength (Finsupp.single β r) = r := by
  simp [forestLength_def]

@[simp, grind =]
theorem forestLength_add (f g : Populated →₀ ℕ) :
    forestLength (f + g) = forestLength f + forestLength g := by
  simp [forestLength_def]

/-- Forest multiset multiplicity vector associated to a finite tuple `g : Fin n → Populated`. -/
def ofTuple {n : ℕ} (g : Fin n → Populated) : Populated →₀ ℕ :=
  (List.ofFn g : Multiset Populated).toFinsupp

/-- Definitional expansion of `ofTuple`. -/
theorem ofTuple_def {n : ℕ} (g : Fin n → Populated) :
    ofTuple g = (List.ofFn g : Multiset Populated).toFinsupp := rfl

@[simp, grind =]
theorem ofTuple_zero (g : Fin 0 → Populated) : ofTuple g = 0 := by
  rw [ofTuple_def, List.ofFn_zero]
  rfl

/-- Splitting `ofTuple` on `Fin (n + 1)` into head single and tail `ofTuple`. -/
theorem ofTuple_succ {n : ℕ} (g : Fin (n + 1) → Populated) :
    ofTuple g = Finsupp.single (g 0) 1 + ofTuple (fun i : Fin n ↦ g i.succ) := by
  rw [ofTuple_def, ofTuple_def, List.ofFn_succ]
  change (g 0 ::ₘ (List.ofFn (fun i : Fin n ↦ g i.succ) : Multiset Populated)).toFinsupp = _
  rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]

@[simp, grind =]
theorem forestLength_ofTuple {n : ℕ} (g : Fin n → Populated) :
    forestLength (ofTuple g) = n := by
  rw [forestLength_def, ofTuple_def]
  have hsum := Multiset.toFinsupp_sum_eq (List.ofFn g : Multiset Populated)
  change (List.ofFn g : Multiset Populated).toFinsupp.degree = _
  simpa [Finsupp.degree_apply, Finsupp.sum, Multiset.coe_card, List.length_ofFn] using hsum

/-- `forestNorm` of `ofTuple g` is the sum of the component multi-index norms. -/
@[simp, grind =]
theorem forestNorm_ofTuple {n : ℕ} (g : Fin n → Populated) :
    forestNorm (ofTuple g) = ∑ i : Fin n, odeNorm (g i).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ofTuple_succ, forestNorm_add, forestNorm_single, one_mul, ih, Fin.sum_univ_succ]

/-- Membership in `(ofTuple g).support` characterizes occurrence in the tuple `g`. -/
theorem mem_support_ofTuple_iff {n : ℕ} (g : Fin n → Populated) (β : Populated) :
    β ∈ (ofTuple g).support ↔ ∃ i : Fin n, g i = β := by
  rw [ofTuple_def, Multiset.toFinsupp_support, Multiset.mem_toFinset, Multiset.mem_coe,
    List.mem_ofFn]

/-- Canonical monic basis element `\tilde{z}^f` in the forest polynomial algebra
`MvPolynomial Populated R`, where `1 = forestBasis 0` is the empty forest and `*` is forest
juxtaposition `\odot`. -/
noncomputable def forestBasis {R : Type*} [CommSemiring R] (f : Populated →₀ ℕ) :
    MvPolynomial Populated R :=
  MvPolynomial.monomial f 1

/-- Definitional expansion of `forestBasis`. -/
theorem forestBasis_def {R : Type*} [CommSemiring R] (f : Populated →₀ ℕ) :
    forestBasis (R := R) f = MvPolynomial.monomial f 1 := rfl

@[simp, grind =]
theorem forestBasis_zero {R : Type*} [CommSemiring R] :
    (forestBasis 0 : MvPolynomial Populated R) = 1 := by
  rw [forestBasis_def, MvPolynomial.monomial_zero']
  rfl

@[simp, grind =]
theorem forestBasis_mul {R : Type*} [CommSemiring R] (f g : Populated →₀ ℕ) :
    (forestBasis f : MvPolynomial Populated R) * forestBasis g = forestBasis (f + g) := by
  rw [forestBasis_def, forestBasis_def, forestBasis_def, MvPolynomial.monomial_mul_monomial,
    one_mul]

/-- The forest basis element of a single tree `Finsupp.single β 1` is `MvPolynomial.X β`. -/
theorem forestBasis_single_one {R : Type*} [CommSemiring R] (β : Populated) :
    (forestBasis (Finsupp.single β 1) : MvPolynomial Populated R) = MvPolynomial.X β := by
  rw [forestBasis_def, MvPolynomial.X]

/-- Expansion of `forestBasis (ofTuple g)` as the finite forest product
`\prod_{i=1}^n X (g i)`. -/
theorem forestBasis_ofTuple {R : Type*} [CommSemiring R] {n : ℕ} (g : Fin n → Populated) :
    (forestBasis (ofTuple g) : MvPolynomial Populated R) = ∏ i : Fin n, MvPolynomial.X (g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ofTuple_succ, ← forestBasis_mul, forestBasis_single_one, ih, Fin.prod_univ_succ]

end NormsAndForests

section SymmetryFactors

/-- Multi-index symmetry factor `S(z^\beta) = \prod_{k \in \mathbb{N}} (k!)^{\beta(k)}`
(`\eqref{symmetry_factor_1}`). -/
def symFactor (β : ℕ →₀ ℕ) : ℕ :=
  MvPolynomial.monomialProdWeight (fun k : ℕ ↦ k.factorial) β

/-- Definitional expansion of `symFactor`. -/
theorem symFactor_def (β : ℕ →₀ ℕ) :
    symFactor β = MvPolynomial.monomialProdWeight (fun k : ℕ ↦ k.factorial) β := rfl

@[simp, grind =]
theorem symFactor_zero : symFactor 0 = 1 :=
  MvPolynomial.monomialProdWeight_zero _

@[simp, grind =]
theorem symFactor_single (k c : ℕ) : symFactor (Finsupp.single k c) = (k.factorial) ^ c :=
  MvPolynomial.monomialProdWeight_single _ k c

@[simp, grind =]
theorem symFactor_add_single (β : ℕ →₀ ℕ) (k : ℕ) :
    symFactor (β + Finsupp.single k 1) = symFactor β * k.factorial :=
  MvPolynomial.monomialProdWeight_add_single _ β k

/-- Multiplicativity of `symFactor` with respect to multi-index addition:
`S(z^\alpha z^\beta) = S(z^\alpha) S(z^\beta)`. -/
theorem symFactor_add (α β : ℕ →₀ ℕ) : symFactor (α + β) = symFactor α * symFactor β :=
  MvPolynomial.monomialProdWeight_add _ α β

/-- Multiplicativity of `symFactor` across finite sums of multi-indices. -/
theorem symFactor_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) :
    symFactor (∑ i ∈ s, f i) = ∏ i ∈ s, symFactor (f i) :=
  MvPolynomial.monomialProdWeight_sum _ s f

/-- Explicit finite-product representation of `symFactor β`. -/
theorem symFactor_eq_prod (β : ℕ →₀ ℕ) :
    symFactor β = β.prod fun k c ↦ (k.factorial) ^ c := by
  rw [symFactor_def, MvPolynomial.monomialProdWeight_def]

/-- Positivity of `symFactor β`. -/
theorem symFactor_pos (β : ℕ →₀ ℕ) : 0 < symFactor β :=
  Nat.pos_of_ne_zero
    (MvPolynomial.monomialProdWeight_ne_zero fun k _ ↦ Nat.factorial_ne_zero k)

/-- Nonvanishing of `symFactor β`. -/
theorem symFactor_ne_zero (β : ℕ →₀ ℕ) : symFactor β ≠ 0 :=
  (symFactor_pos β).ne'

/-- External forest symmetry factor `S_{\mathrm{ext}}(\tilde{z}^f) = \prod_i r_i!` counting
multiplicity factorials of repeated trees. -/
def forestExtSym (f : Populated →₀ ℕ) : ℕ :=
  MvPolynomial.degreeFactorialProd f

/-- Definitional expansion of `forestExtSym`. -/
theorem forestExtSym_def (f : Populated →₀ ℕ) :
    forestExtSym f = MvPolynomial.degreeFactorialProd f := rfl

@[simp, grind =]
theorem forestExtSym_zero : forestExtSym 0 = 1 :=
  MvPolynomial.degreeFactorialProd_zero

/-- External symmetry factor of a multiplicity-`r` single-tree forest. -/
theorem forestExtSym_single (β : Populated) (r : ℕ) :
    forestExtSym (Finsupp.single β r) = r.factorial :=
  MvPolynomial.degreeFactorialProd_single β r

@[simp, grind =]
theorem forestExtSym_single_one (β : Populated) :
    forestExtSym (Finsupp.single β 1) = 1 := by
  rw [forestExtSym_single, Nat.factorial_one]

@[simp, grind =]
theorem forestExtSym_add_single (f : Populated →₀ ℕ) (β : Populated) :
    forestExtSym (f + Finsupp.single β 1) = (f β + 1) * forestExtSym f :=
  MvPolynomial.degreeFactorialProd_add_single f β

/-- Positivity of `forestExtSym f`. -/
theorem forestExtSym_pos (f : Populated →₀ ℕ) : 0 < forestExtSym f :=
  MvPolynomial.degreeFactorialProd_pos f

/-- Nonvanishing of `forestExtSym f`. -/
theorem forestExtSym_ne_zero (f : Populated →₀ ℕ) : forestExtSym f ≠ 0 :=
  MvPolynomial.degreeFactorialProd_ne_zero f

/-- Forest symmetry factor `S(\tilde{z}^f) = \prod_i r_i! (S(z^{\beta_i}))^{r_i}`
(`\eqref{symmetry_factor_2}`). -/
def forestSym (f : Populated →₀ ℕ) : ℕ :=
  forestExtSym f * MvPolynomial.monomialProdWeight (fun β : Populated ↦ symFactor β.1) f

/-- Definitional expansion of `forestSym`. -/
theorem forestSym_def (f : Populated →₀ ℕ) :
    forestSym f =
      forestExtSym f *
        MvPolynomial.monomialProdWeight (fun β : Populated ↦ symFactor β.1) f := rfl

@[simp, grind =]
theorem forestSym_zero : forestSym 0 = 1 := by
  rw [forestSym_def, forestExtSym_zero, MvPolynomial.monomialProdWeight_zero, mul_one]

/-- Symmetry factor of a multiplicity-`r` single-tree forest. -/
theorem forestSym_single (β : Populated) (r : ℕ) :
    forestSym (Finsupp.single β r) = r.factorial * (symFactor β.1) ^ r := by
  rw [forestSym_def, forestExtSym_single, MvPolynomial.monomialProdWeight_single]

@[simp, grind =]
theorem forestSym_single_one (β : Populated) :
    forestSym (Finsupp.single β 1) = symFactor β.1 := by
  rw [forestSym_single, Nat.factorial_one, pow_one, one_mul]

/-- Positivity of `forestSym f`. -/
theorem forestSym_pos (f : Populated →₀ ℕ) : 0 < forestSym f :=
  mul_pos (forestExtSym_pos f) (Nat.pos_of_ne_zero
    (MvPolynomial.monomialProdWeight_ne_zero fun β _ ↦ symFactor_ne_zero β.1))

/-- Nonvanishing of `forestSym f`. -/
theorem forestSym_ne_zero (f : Populated →₀ ℕ) : forestSym f ≠ 0 :=
  (forestSym_pos f).ne'

/-- Explicit product expansion `S(\tilde{z}^f) = S_{\mathrm{ext}}(\tilde{z}^f) \cdot
\prod_\beta S(z^\beta)^{f(\beta)}`. -/
theorem forestSym_eq_forestExtSym_mul_prod (f : Populated →₀ ℕ) :
    forestSym f = forestExtSym f * f.prod fun β r ↦ (symFactor β.1) ^ r := by
  rw [forestSym_def, MvPolynomial.monomialProdWeight_def]

/-- Explicit support-product expansion
`S(\tilde{z}^f) = \prod_{\beta \in \mathrm{supp}(f)} (f(\beta))! S(z^\beta)^{f(\beta)}`. -/
theorem forestSym_eq_prod (f : Populated →₀ ℕ) :
    forestSym f = ∏ β ∈ f.support, (f β).factorial * (symFactor β.1) ^ (f β) := by
  rw [forestSym_eq_forestExtSym_mul_prod, forestExtSym_def, MvPolynomial.degreeFactorialProd_def,
    Finsupp.prod, Finsupp.prod, Finset.prod_mul_distrib]

/-- Division-free form of `S_{\mathrm{ext}}(\tilde{\prod} z^{\beta_i}) =
S(\tilde{\prod} z^{\beta_i}) / S(\prod z^{\beta_i})`. -/
theorem forestSym_eq_forestExtSym_mul_symFactor (f : Populated →₀ ℕ) :
    forestSym f = forestExtSym f * symFactor (f.sum fun β r ↦ r • β.1) := by
  rw [forestSym_eq_forestExtSym_mul_prod, Finsupp.sum, symFactor_sum]
  congr 1
  refine Finset.prod_congr rfl fun β _ ↦ ?_
  generalize f β = r
  induction r with
  | zero => simp
  | succ r ih =>
    dsimp only
    rw [succ_nsmul, symFactor_add, pow_succ, ← ih]

private lemma forestExtSym_ofTuple_eq_countFactorialProd {n : ℕ} (g : Fin n → Populated) :
    forestExtSym (ofTuple g) =
      Multiset.countFactorialProd (List.ofFn g : Multiset Populated) := by
  rw [forestExtSym_def, MvPolynomial.degreeFactorialProd_def, Multiset.countFactorialProd_def,
    ofTuple_def, Finsupp.prod, Multiset.toFinsupp_support]
  exact Finset.prod_congr rfl fun β _ ↦ by rw [Multiset.toFinsupp_apply]

/-- Tuple-counting bridge for `forestExtSym`: for any tuple `g : Fin n → Populated` and finite
set `s` containing its range, the number of tuples `h : Fin n → Populated` valued in `s` with
`ofTuple h = ofTuple g` satisfies `card * forestExtSym (ofTuple g) = n!`. -/
theorem forestExtSym_ofTuple_mul_card_filter {n : ℕ} (g : Fin n → Populated)
    {s : Finset Populated} (hs : ∀ i, g i ∈ s) :
    ((Fintype.piFinset fun _ : Fin n ↦ s).filter fun h ↦ ofTuple h = ofTuple g).card *
      forestExtSym (ofTuple g) = n.factorial := by
  let F : Multiset s := (List.ofFn (fun i : Fin n ↦ (⟨g i, hs i⟩ : s)) : Multiset s)
  have hFcard : F.card = n := by simp [F]
  have hmap : F.map Subtype.val = (List.ofFn g : Multiset Populated) := by
    change (List.map Subtype.val (List.ofFn fun i : Fin n ↦ (⟨g i, hs i⟩ : s)) :
        Multiset Populated) = (List.ofFn g : Multiset Populated)
    rw [List.map_ofFn]
    rfl
  have hcf : F.countFactorialProd = forestExtSym (ofTuple g) := by
    rw [forestExtSym_ofTuple_eq_countFactorialProd, ← hmap, Multiset.countFactorialProd_def,
      Multiset.countFactorialProd_def]
    refine Finset.prod_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_) (fun x _ ↦ ?_)
    · rw [Multiset.mem_toFinset] at hx ⊢
      exact Multiset.mem_map.mpr ⟨x, hx, rfl⟩
    · rw [Multiset.mem_toFinset, Multiset.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, Multiset.mem_toFinset.mpr hx, rfl⟩
    · rw [Multiset.count_map_eq_count' _ _ Subtype.val_injective]
  have hcard :
      ((Fintype.piFinset fun _ : Fin n ↦ s).filter fun h ↦ ofTuple h = ofTuple g).card =
        (Finset.univ.filter fun h : Fin n → s ↦ (List.ofFn h : Multiset s) = F).card := by
    refine Finset.card_bij
        (fun h hh i ↦ ⟨h i, Fintype.mem_piFinset.mp (Finset.mem_filter.mp hh).1 i⟩)
        ?_ ?_ ?_
    · intro h hh
      have heq := (Finset.mem_filter.mp hh).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      apply Multiset.map_injective Subtype.val_injective
      change (List.map Subtype.val
          (List.ofFn fun i ↦ (⟨h i, _⟩ : s)) : Multiset Populated) = F.map Subtype.val
      rw [List.map_ofFn, hmap]
      have htf := congrArg Finsupp.toMultiset heq
      simpa only [ofTuple_def, Multiset.toFinsupp_toMultiset, Function.comp_def] using htf
    · intro h₁ _ h₂ _ heq
      funext i
      exact congrArg Subtype.val (congrFun heq i)
    · intro k hk
      have hkF : (List.ofFn k : Multiset s) = F := (Finset.mem_filter.mp hk).2
      refine ⟨fun i ↦ (k i).1, Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i ↦ (k i).2, ?_⟩, funext fun i ↦ rfl⟩
      rw [ofTuple_def, ofTuple_def]
      congr 1
      have hkmap := congrArg (Multiset.map Subtype.val) hkF
      rw [hmap] at hkmap
      simpa [List.map_ofFn, Function.comp_def] using hkmap
  rw [hcard, ← hcf]
  exact Multiset.card_filter_ofFn_coe_mul_countFactorialProd hFcard

end SymmetryFactors

section InnerProducts

private lemma monomialProdWeight_factorial_eq_symFactor (R : Type*) [CommSemiring R]
    (β : ℕ →₀ ℕ) :
    MvPolynomial.monomialProdWeight (fun k : ℕ ↦ (k.factorial : R)) β = (symFactor β : R) := by
  rw [MvPolynomial.monomialProdWeight_def, symFactor_def, MvPolynomial.monomialProdWeight_def,
    Finsupp.prod, Finsupp.prod, Nat.cast_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  push_cast
  rfl

/-- Diagonal orthogonal pairing on ODE multi-index polynomials `MvPolynomial ℕ R` with weight
`S(z^\beta)` (`\eqref{inner_product}`):
`\langle z^\alpha, z^\beta \rangle = S(z^\alpha) \delta^\alpha_\beta`. -/
noncomputable def pair {R : Type*} [CommSemiring R] :
    MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R →ₗ[R] R :=
  MvPolynomial.weightedBilin fun k : ℕ ↦ (k.factorial : R)

/-- Definitional expansion of `pair`. -/
theorem pair_def {R : Type*} [CommSemiring R] :
    (pair : MvPolynomial ℕ R →ₗ[R] MvPolynomial ℕ R →ₗ[R] R) =
      MvPolynomial.weightedBilin fun k : ℕ ↦ (k.factorial : R) := rfl

/-- Symmetry of the multi-index pairing `pair`. -/
theorem pair_comm {R : Type*} [CommSemiring R] (p q : MvPolynomial ℕ R) :
    pair p q = pair q p :=
  MvPolynomial.weightedBilin_comm _ p q

@[simp, grind =]
theorem pair_monomial_left {R : Type*} [CommSemiring R] (β : ℕ →₀ ℕ) (a : R)
    (q : MvPolynomial ℕ R) :
    pair (MvPolynomial.monomial β a) q = (symFactor β : R) * a * q.coeff β := by
  rw [pair_def, MvPolynomial.weightedBilin_monomial_left,
    monomialProdWeight_factorial_eq_symFactor]

@[simp, grind =]
theorem pair_monomial_right {R : Type*} [CommSemiring R] (p : MvPolynomial ℕ R) (β : ℕ →₀ ℕ)
    (b : R) :
    pair p (MvPolynomial.monomial β b) = (symFactor β : R) * p.coeff β * b := by
  rw [pair_def, MvPolynomial.weightedBilin_monomial_right,
    monomialProdWeight_factorial_eq_symFactor]

@[simp, grind =]
theorem pair_C_left {R : Type*} [CommSemiring R] (a : R) (q : MvPolynomial ℕ R) :
    pair (MvPolynomial.C a) q = a * MvPolynomial.constantCoeff q :=
  MvPolynomial.weightedBilin_C_left _ a q

@[simp, grind =]
theorem pair_C_right {R : Type*} [CommSemiring R] (p : MvPolynomial ℕ R) (b : R) :
    pair p (MvPolynomial.C b) = MvPolynomial.constantCoeff p * b :=
  MvPolynomial.weightedBilin_C_right _ p b

@[simp, grind =]
theorem pair_one_left {R : Type*} [CommSemiring R] (q : MvPolynomial ℕ R) :
    pair 1 q = MvPolynomial.constantCoeff q :=
  MvPolynomial.weightedBilin_one_left _ q

@[simp, grind =]
theorem pair_one_right {R : Type*} [CommSemiring R] (p : MvPolynomial ℕ R) :
    pair p 1 = MvPolynomial.constantCoeff p :=
  MvPolynomial.weightedBilin_one_right _ p

/-- Diagonal evaluation of `pair` on two basis monomials. -/
theorem pair_monomial {R : Type*} [CommSemiring R] (α β : ℕ →₀ ℕ) (a b : R) :
    pair (MvPolynomial.monomial α a) (MvPolynomial.monomial β b) =
      if α = β then (symFactor α : R) * a * b else 0 := by
  rw [pair_def, MvPolynomial.weightedBilin_monomial, monomialProdWeight_factorial_eq_symFactor]

/-- Cut-shift factorization identity for `pair`: pairing `monomial γ a * p` against
`monomial β b` factors out `a * symFactor γ` and shifts `β` to `β - γ` when `γ ≤ β`. -/
theorem pair_monomial_mul_monomial {R : Type*} [CommSemiring R] (γ : ℕ →₀ ℕ) (a : R)
    (p : MvPolynomial ℕ R) (β : ℕ →₀ ℕ) (b : R) :
    pair (MvPolynomial.monomial γ a * p) (MvPolynomial.monomial β b) =
      if γ ≤ β then a * (symFactor γ : R) * pair p (MvPolynomial.monomial (β - γ) b) else 0 := by
  rw [pair_def, MvPolynomial.weightedBilin_monomial_mul_monomial,
    monomialProdWeight_factorial_eq_symFactor]

/-- Orthogonal basis expansion in `MvPolynomial ℕ 𝕜` over a characteristic-zero field `𝕜`. -/
theorem eq_sum_pair_div_monomial {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (p : MvPolynomial ℕ 𝕜) :
    p = ∑ α ∈ p.support,
      (pair p (MvPolynomial.monomial α 1) / (symFactor α : 𝕜)) • MvPolynomial.monomial α 1 := by
  rw [pair_def]
  have hs : ∀ α ∈ p.support,
      MvPolynomial.monomialProdWeight (fun k : ℕ ↦ (k.factorial : 𝕜)) α ≠ 0 := by
    intro α _
    rw [monomialProdWeight_factorial_eq_symFactor]
    exact Nat.cast_ne_zero.mpr (symFactor_ne_zero α)
  have h := MvPolynomial.eq_sum_weightedBilin_div_monomial
    (fun k : ℕ ↦ (k.factorial : 𝕜)) p hs
  refine h.trans (Finset.sum_congr rfl fun α _ ↦ ?_)
  rw [monomialProdWeight_factorial_eq_symFactor]

private lemma sum_forestSym_coeff_eq_of_subset {R : Type*} [CommSemiring R]
    {u : Finset (Populated →₀ ℕ)} (P Q : MvPolynomial Populated R) (hu : P.support ⊆ u) :
    (∑ f ∈ P.support, (forestSym f : R) * P.coeff f * Q.coeff f) =
      ∑ f ∈ u, (forestSym f : R) * P.coeff f * Q.coeff f :=
  Finset.sum_subset hu fun f _ hf ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hf, mul_zero, zero_mul]

/-- Diagonal orthogonal pairing on the forest polynomial algebra `MvPolynomial Populated R`
with weight `S(\tilde{z}^f)` (`\eqref{inner_product}`):
`\langle \tilde{z}^{\tilde{\alpha}}, \tilde{z}^{\tilde{\beta}} \rangle =
S(\tilde{z}^{\tilde{\alpha}}) \delta^{\tilde{\alpha}}_{\tilde{\beta}}`. -/
noncomputable def forestPair {R : Type*} [CommSemiring R] :
    MvPolynomial Populated R →ₗ[R] MvPolynomial Populated R →ₗ[R] R :=
  LinearMap.mk₂ R (fun P Q ↦ ∑ f ∈ P.support, (forestSym f : R) * P.coeff f * Q.coeff f)
    (fun P₁ P₂ Q ↦ by
      classical
      rw [sum_forestSym_coeff_eq_of_subset (P₁ + P₂) Q MvPolynomial.support_add,
        sum_forestSym_coeff_eq_of_subset P₁ Q Finset.subset_union_left,
        sum_forestSym_coeff_eq_of_subset P₂ Q Finset.subset_union_right,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ ↦ by
        change (forestSym f : R) * (P₁.coeff f + P₂.coeff f) * Q.coeff f = _
        ring)
    (fun r P Q ↦ by
      classical
      rw [sum_forestSym_coeff_eq_of_subset (r • P) Q MvPolynomial.support_smul, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring)
    (fun P Q₁ Q₂ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ ↦ by
        change (forestSym f : R) * P.coeff f * (Q₁.coeff f + Q₂.coeff f) = _
        ring)
    (fun r P Q ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring)

/-- Definitional expansion of `forestPair` over `P.support`. -/
theorem forestPair_def {R : Type*} [CommSemiring R] (P Q : MvPolynomial Populated R) :
    forestPair P Q = ∑ f ∈ P.support, (forestSym f : R) * P.coeff f * Q.coeff f := rfl

/-- Symmetry of the forest pairing `forestPair`. -/
theorem forestPair_comm {R : Type*} [CommSemiring R] (P Q : MvPolynomial Populated R) :
    forestPair P Q = forestPair Q P := by
  classical
  rw [forestPair_def, forestPair_def,
    sum_forestSym_coeff_eq_of_subset P Q Finset.subset_union_left,
    sum_forestSym_coeff_eq_of_subset Q P Finset.subset_union_right]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem forestPair_monomial_left {R : Type*} [CommSemiring R] (f : Populated →₀ ℕ) (a : R)
    (Q : MvPolynomial Populated R) :
    forestPair (MvPolynomial.monomial f a) Q = (forestSym f : R) * a * Q.coeff f := by
  classical
  rw [forestPair_def,
    sum_forestSym_coeff_eq_of_subset (MvPolynomial.monomial f a) Q
      MvPolynomial.support_monomial_subset,
    Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl]

@[simp, grind =]
theorem forestPair_monomial_right {R : Type*} [CommSemiring R] (P : MvPolynomial Populated R)
    (g : Populated →₀ ℕ) (b : R) :
    forestPair P (MvPolynomial.monomial g b) = (forestSym g : R) * P.coeff g * b := by
  rw [forestPair_comm, forestPair_monomial_left]
  ring

@[simp, grind =]
theorem forestPair_C_left {R : Type*} [CommSemiring R] (a : R) (Q : MvPolynomial Populated R) :
    forestPair (MvPolynomial.C a) Q = a * MvPolynomial.constantCoeff Q := by
  rw [← MvPolynomial.monomial_zero', forestPair_monomial_left, forestSym_zero, Nat.cast_one,
    one_mul, MvPolynomial.constantCoeff_eq]

@[simp, grind =]
theorem forestPair_C_right {R : Type*} [CommSemiring R] (P : MvPolynomial Populated R) (b : R) :
    forestPair P (MvPolynomial.C b) = MvPolynomial.constantCoeff P * b := by
  rw [forestPair_comm, forestPair_C_left, mul_comm]

@[simp, grind =]
theorem forestPair_one_left {R : Type*} [CommSemiring R] (Q : MvPolynomial Populated R) :
    forestPair 1 Q = MvPolynomial.constantCoeff Q := by
  rw [← MvPolynomial.C_1, forestPair_C_left, one_mul]

@[simp, grind =]
theorem forestPair_one_right {R : Type*} [CommSemiring R] (P : MvPolynomial Populated R) :
    forestPair P 1 = MvPolynomial.constantCoeff P := by
  rw [← MvPolynomial.C_1, forestPair_C_right, mul_one]

/-- Diagonal evaluation of `forestPair` on two forest monomials. -/
theorem forestPair_monomial {R : Type*} [CommSemiring R] (f g : Populated →₀ ℕ) (a b : R) :
    forestPair (MvPolynomial.monomial f a) (MvPolynomial.monomial g b) =
      if f = g then (forestSym f : R) * a * b else 0 := by
  rw [forestPair_monomial_left, MvPolynomial.coeff_monomial]
  by_cases h : f = g <;> simp [h, eq_comm]

/-- Diagonal evaluation of `forestPair` on two canonical forest basis elements. -/
theorem forestPair_forestBasis {R : Type*} [CommSemiring R] (f g : Populated →₀ ℕ) :
    forestPair (forestBasis f : MvPolynomial Populated R) (forestBasis g) =
      if f = g then (forestSym f : R) else 0 := by
  rw [forestBasis_def, forestBasis_def, forestPair_monomial, mul_one, mul_one]

/-- Orthogonal basis expansion in `MvPolynomial Populated 𝕜` over a characteristic-zero
field `𝕜`. -/
theorem eq_sum_forestPair_div_monomial {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (P : MvPolynomial Populated 𝕜) :
    P = ∑ f ∈ P.support,
      (forestPair P (MvPolynomial.monomial f 1) / (forestSym f : 𝕜)) •
        MvPolynomial.monomial f 1 := by
  conv_lhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [forestPair_monomial_right, mul_one, mul_comm (forestSym f : 𝕜),
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (forestSym_ne_zero f)),
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

end InnerProducts

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Positive nonvanishing pairing witness for `pair` over any nontrivial commutative semiring:
`<z_0, z_0> = 1 ≠ 0`. -/
theorem pair_self_single_zero_witness {R : Type*} [CommSemiring R] [Nontrivial R] :
    pair (MvPolynomial.monomial (Finsupp.single 0 1) (1 : R))
        (MvPolynomial.monomial (Finsupp.single 0 1) 1) = 1 ∧
      pair (MvPolynomial.monomial (Finsupp.single 0 1) (1 : R))
        (MvPolynomial.monomial (Finsupp.single 0 1) 1) ≠ 0 := by
  have h : pair (MvPolynomial.monomial (Finsupp.single 0 1) (1 : R))
      (MvPolynomial.monomial (Finsupp.single 0 1) 1) = 1 := by
    rw [pair_monomial, ite_eq_left rfl]
    simp
  exact ⟨h, by rw [h]; exact one_ne_zero⟩

/-- Positive factorial-weight and orthogonality witnesses for `pair` on populated multi-indices:
`<z_0^2 z_2, z_0^2 z_2> = 2` while `<z_0, z_0^2 z_2> = 0`. -/
theorem pair_exEC_orthog_witness {R : Type*} [CommSemiring R] :
    pair (MvPolynomial.monomial (2 • Finsupp.single 0 1 + Finsupp.single 2 1) (1 : R))
        (MvPolynomial.monomial (2 • Finsupp.single 0 1 + Finsupp.single 2 1) 1) = 2 ∧
      pair (MvPolynomial.monomial (Finsupp.single 0 1) (1 : R))
        (MvPolynomial.monomial (2 • Finsupp.single 0 1 + Finsupp.single 2 1) 1) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [pair_monomial, ite_eq_left rfl, symFactor_add]
    simp [Finsupp.smul_single]
  · rw [pair_monomial, ite_eq_right]
    intro h
    have h2 := congrArg (fun β : ℕ →₀ ℕ ↦ β 2) h
    simp at h2

/-- Positive and orthogonal pairing witnesses for `forestPair` over any nontrivial commutative
semiring: `<z_0, z_0> = 1 ≠ 0`, `<z_0 ⊙ z_0, z_0 ⊙ z_0> = 2`, and `<z_0, z_0 ⊙ z_0> = 0`. -/
theorem forestPair_witness {R : Type*} [CommSemiring R] [Nontrivial R] :
    let z0 : Populated := ⟨Finsupp.single 0 1, isPopulated_single_zero⟩
    forestPair (forestBasis (Finsupp.single z0 1) : MvPolynomial Populated R)
        (forestBasis (Finsupp.single z0 1)) = 1 ∧
      forestPair (forestBasis (Finsupp.single z0 1) : MvPolynomial Populated R)
        (forestBasis (Finsupp.single z0 1)) ≠ 0 ∧
      forestPair (forestBasis (2 • Finsupp.single z0 1) : MvPolynomial Populated R)
        (forestBasis (2 • Finsupp.single z0 1)) = 2 ∧
      forestPair (forestBasis (Finsupp.single z0 1) : MvPolynomial Populated R)
        (forestBasis (2 • Finsupp.single z0 1)) = 0 := by
  intro z0
  have h1 : forestPair (forestBasis (Finsupp.single z0 1) : MvPolynomial Populated R)
      (forestBasis (Finsupp.single z0 1)) = 1 := by
    rw [forestBasis_def, forestPair_monomial, ite_eq_left rfl, forestSym_single_one]
    simp [z0]
  have h2 : forestPair (forestBasis (2 • Finsupp.single z0 1) : MvPolynomial Populated R)
      (forestBasis (2 • Finsupp.single z0 1)) = 2 := by
    rw [forestBasis_def, forestPair_monomial, ite_eq_left rfl, Finsupp.smul_single, smul_eq_mul,
      mul_one, forestSym_single]
    simp [z0]
  have h3 : forestPair (forestBasis (Finsupp.single z0 1) : MvPolynomial Populated R)
      (forestBasis (2 • Finsupp.single z0 1)) = 0 := by
    rw [forestBasis_def, forestBasis_def, forestPair_monomial, ite_eq_right]
    intro h
    have hz0 := congrArg (fun f : Populated →₀ ℕ ↦ f z0) h
    simp at hz0
  exact ⟨h1, by rw [h1]; exact one_ne_zero, h2, h3⟩

/-- Noncommutativity witness for `NovikovAlg R` over any nontrivial commutative ring `R`:
`1 ▷ z_0 = z_1 ≠ 0 = z_0 ▷ 1`. -/
theorem novikovAlg_exists_mul_ne_comm {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ x y : NovikovAlg R, x * y ≠ y * x := by
  refine ⟨GelfandDorfman.ofGelfandDorfman 1,
    GelfandDorfman.ofGelfandDorfman (MvPolynomial.X 0), fun h ↦ ?_⟩
  have hval := congrArg GelfandDorfman.val h
  rw [novikovAlg_mul_val, novikovAlg_mul_val, one_mul, odeDeriv_X,
    Derivation.map_one_eq_zero (odeDeriv R), mul_zero] at hval
  exact MvPolynomial.X_ne_zero 1 hval

/-- Non-orthogonality witness for distinct linear combinations under `pair` over any nontrivial
commutative semiring: `z_0 + z_0 z_1 ≠ z_0` yet `<z_0 + z_0 z_1, z_0> = 1 ≠ 0`. -/
theorem pair_distinct_nonorthog_witness {R : Type*} [CommSemiring R] [Nontrivial R] :
    let α : ℕ →₀ ℕ := Finsupp.single 0 1
    let β : ℕ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let p : MvPolynomial ℕ R := MvPolynomial.monomial α 1 + MvPolynomial.monomial β 1
    let q : MvPolynomial ℕ R := MvPolynomial.monomial α 1
    p ≠ q ∧ pair p q = 1 ∧ pair p q ≠ 0 := by
  intro α β p q
  have hne_exp : β ≠ α := by
    intro h
    have h1 := congrArg (fun γ : ℕ →₀ ℕ ↦ γ 1) h
    simp [α, β] at h1
  have hne : p ≠ q := by
    intro h
    have hc := congrArg (fun r : MvPolynomial ℕ R ↦ r.coeff β) h
    dsimp only [p, q] at hc
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, ite_eq_right hne_exp.symm, ite_eq_left rfl, zero_add] at hc
    exact one_ne_zero hc
  have hval : pair p q = 1 := by
    simp [p, q, map_add, α, β, hne_exp]
  exact ⟨hne, hval, by rw [hval]; exact one_ne_zero⟩

end Witnesses

end Papers.arxiv_2405_11314.Ode
