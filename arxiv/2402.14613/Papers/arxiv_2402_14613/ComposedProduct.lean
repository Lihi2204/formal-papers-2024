module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Kölsch, Lucas Krompholz, Gohar M.
   Kyureghyan, "Factorization and irreducibility of composed products", arXiv:2402.14613 (v1),
   https://arxiv.org/abs/2402.14613v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14613.Defs

import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Splits
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.MinpolyOrbit
import TauCeti.FieldTheory.Finite.SepClosedSubfield

/-!
# Diamond Products and Composed Products of Polynomials

This module formalizes diamond products on Frobenius-invariant subsets and the root-based composed
product of polynomials from Sections 1 and 2 of Kölsch, Krompholz, and Kyureghyan
(*Factorization and irreducibility of composed products*, `arXiv:2402.14613v1`).

## Main declarations

- `Papers.arxiv_2402_14613.IsDiamondProduct`, `op_mem_frobeniusPow_lcm`: diamond products
  $\diamond : \mathcal{A} \times \mathcal{B} \to K$ commuting with $|F|$-power Frobenius and
  satisfying $\alpha \diamond \beta \in \mathbb{F}_{q^{\mathrm{lcm}(m, n)}}$.
- `Papers.arxiv_2402_14613.composedProductOver`, `composedProduct`: the root-based composed
  product $f \diamond g \in F[X]$, together with `map_composedProduct`, `monic_composedProduct`,
  `natDegree_composedProduct`, `composedProduct_mul_left`, `composedProduct_mul_right`,
  `roots_minpoly_of_mem_primitiveElements`, and `map_composedProduct_minpoly`.

## Source correspondence

- `conjugate-cancellation.tex` lines 86–102: diamond products
  and composed products.
- `conjugate-cancellation.tex` lines 135–152:
  general diamond products $\diamond : \mathcal{A} \times \mathcal{B} \to K$, degree bound
  $\alpha \diamond \beta \in \mathbb{F}_{q^{\mathrm{lcm}(m, n)}}$, and composed product
  $f \diamond g$.
- `conjugate-cancellation.tex` line 343: multiplicativity of composed products.

## Formalization Notes

None in this module.
-/

public section

open scoped IntermediateField Polynomial
open Polynomial

namespace Papers.arxiv_2402_14613

/-! ### Diamond Products and Composed Products of Polynomials -/

section DiamondAndComposedProduct

/-- A binary operation `op : K → K → K` is a diamond product on `A × B` with respect to `F`
if `(op α β) ^ Nat.card F = op (α ^ Nat.card F) (β ^ Nat.card F)` for all `α ∈ A` and
`β ∈ B`. -/
def IsDiamondProduct (F K : Type*) [Field K] (A B : Set K) (op : K → K → K) : Prop :=
  ∀ ⦃α : K⦄, α ∈ A → ∀ ⦃β : K⦄, β ∈ B →
    (op α β) ^ Nat.card F = op (α ^ Nat.card F) (β ^ Nat.card F)

/-- Definitional unfolding of `IsDiamondProduct`. -/
theorem isDiamondProduct_def (F K : Type*) [Field K] (A B : Set K) (op : K → K → K) :
    IsDiamondProduct F K A B op =
      (∀ ⦃α : K⦄, α ∈ A → ∀ ⦃β : K⦄, β ∈ B →
        (op α β) ^ Nat.card F = op (α ^ Nat.card F) (β ^ Nat.card F)) := by
  rfl

@[simp, grind =]
theorem isDiamondProduct_iff {F K : Type*} [Field K] {A B : Set K} {op : K → K → K} :
    IsDiamondProduct F K A B op ↔
      ∀ ⦃α : K⦄, α ∈ A → ∀ ⦃β : K⦄, β ∈ B →
        (op α β) ^ Nat.card F = op (α ^ Nat.card F) (β ^ Nat.card F) := by
  rfl

/-- Iterated `Nat.card F`-powers commute with a diamond product on Frobenius-invariant sets. -/
theorem IsDiamondProduct.pow_natCard_pow {F K : Type*} [Field K]
    {A B : Set K} (hA : IsFrobeniusInvariant F K A)
    (hB : IsFrobeniusInvariant F K B) {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {α β : K} (hα : α ∈ A) (hβ : β ∈ B) (k : ℕ) :
    (op α β) ^ Nat.card F ^ k = op (α ^ Nat.card F ^ k) (β ^ Nat.card F ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, pow_mul, pow_mul]
    exact hop (hA.pow_natCard_pow hα k) (hB.pow_natCard_pow hβ k)

/-- If `op` is a diamond product on Frobenius-invariant sets `A` and `B`,
`α ∈ subfieldSlice F K A m`, and `β ∈ subfieldSlice F K B n`, then
`op α β ∈ IntermediateField.frobeniusPow F K (Nat.lcm m n)`. -/
theorem op_mem_frobeniusPow_lcm {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} {α β : K}
    (hα : α ∈ subfieldSlice F K A m) (hβ : β ∈ subfieldSlice F K B n) :
    op α β ∈ IntermediateField.frobeniusPow F K (Nat.lcm m n) := by
  rw [mem_subfieldSlice] at hα hβ
  have hα_lcm : α ∈ IntermediateField.frobeniusPow F K (Nat.lcm m n) :=
    IntermediateField.frobeniusPow_le_of_dvd (Nat.dvd_lcm_left m n) hα.2
  have hβ_lcm : β ∈ IntermediateField.frobeniusPow F K (Nat.lcm m n) :=
    IntermediateField.frobeniusPow_le_of_dvd (Nat.dvd_lcm_right m n) hβ.2
  rw [IntermediateField.mem_frobeniusPow] at hα_lcm hβ_lcm ⊢
  rw [hop.pow_natCard_pow hA hB hα.1 hβ.1 (Nat.lcm m n), hα_lcm, hβ_lcm]

/-- The composed product of two polynomials `f, g : F[X]` with respect to `op : K → K → K`,
formed over `K` as the product of `X - C (op α β)` over all roots `α` of `f` and `β` of `g`. -/
noncomputable def composedProductOver (F K : Type*) [Field F] [Field K] [Algebra F K]
    (op : K → K → K) (f g : F[X]) : K[X] :=
  ((((f.map (algebraMap F K)).roots ×ˢ (g.map (algebraMap F K)).roots).map
    fun p ↦ Polynomial.X - Polynomial.C (op p.1 p.2))).prod

/-- Definitional unfolding of `composedProductOver`. -/
theorem composedProductOver_def (F K : Type*) [Field F] [Field K] [Algebra F K]
    (op : K → K → K) (f g : F[X]) :
    composedProductOver F K op f g =
      ((((f.map (algebraMap F K)).roots ×ˢ (g.map (algebraMap F K)).roots).map
        fun p ↦ Polynomial.X - Polynomial.C (op p.1 p.2))).prod := by
  rfl

/-- The composed product of `f, g : F[X]` descended to `F[X]` whenever `composedProductOver`
lies in the image of `Polynomial.map (algebraMap F K)` (and `1` otherwise). -/
noncomputable def composedProduct (F K : Type*) [Field F] [Field K] [Algebra F K]
    (op : K → K → K) (f g : F[X]) : F[X] := by
  classical
  exact if h : composedProductOver F K op f g ∈
      Set.range (Polynomial.map (algebraMap F K)) then
    Classical.choose h
  else
    1

/-- Definitional unfolding of `composedProduct`. -/
theorem composedProduct_def (F K : Type*) [Field F] [Field K] [Algebra F K]
    (op : K → K → K) (f g : F[X]) :
    composedProduct F K op f g =
      by
        classical
        exact if h : composedProductOver F K op f g ∈
            Set.range (Polynomial.map (algebraMap F K)) then
          Classical.choose h
        else
          1 := by
  rfl

private lemma multiset_map_sprod {α β γ δ : Type*} (f : α → γ) (g : β → δ)
    (s : Multiset α) (t : Multiset β) :
    (s.map f) ×ˢ (t.map g) = (s ×ˢ t).map (fun p ↦ (f p.1, g p.2)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.cons_product, ih, Multiset.map_add, Multiset.map_map,
      Function.comp_def]

private lemma roots_map_frobenius_eq {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    {f : F[X]} (hf : (f.map (algebraMap F K)).Splits) :
    (f.map (algebraMap F K)).roots.map (fun x : K ↦ x ^ Fintype.card F) =
      (f.map (algebraMap F K)).roots := by
  classical
  let φ : K →+* K := (FiniteField.frobeniusAlgHom F K).toRingHom
  have hφ_apply : ∀ x : K, φ x = x ^ Fintype.card F := fun _ ↦ rfl
  change (f.map (algebraMap F K)).roots.map φ = (f.map (algebraMap F K)).roots
  have hmap_eq : (f.map (algebraMap F K)).map φ = f.map (algebraMap F K) := by
    rw [Polynomial.map_map]
    congr 1
    ext c
    simp [φ]
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  · have hfk0 : f.map (algebraMap F K) ≠ 0 := Polynomial.map_ne_zero hf0
    have hsplit_eq := hf.eq_prod_roots
    have hroots_map : ((f.map (algebraMap F K)).map φ).roots =
        (f.map (algebraMap F K)).roots.map φ := by
      conv_lhs => rw [hsplit_eq]
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod]
      simp only [Multiset.map_map, Function.comp_def, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C]
      have hlc0 : φ (f.map (algebraMap F K)).leadingCoeff ≠ 0 :=
        map_ne_zero_iff φ φ.injective |>.mpr (Polynomial.leadingCoeff_ne_zero.mpr hfk0)
      have hrew :
          Multiset.map (fun x ↦ Polynomial.X - Polynomial.C (φ x))
            (f.map (algebraMap F K)).roots =
          Multiset.map (fun a ↦ Polynomial.X - Polynomial.C a)
            ((f.map (algebraMap F K)).roots.map φ) := by
        rw [Multiset.map_map]
        rfl
      rw [Polynomial.roots_C_mul _ hlc0, hrew, Polynomial.roots_multiset_prod_X_sub_C]
    rw [← hroots_map, hmap_eq]

/-- When `f` and `g` split over `K` with roots in subsets `A` and `B` on which `op` is a diamond
product, `(composedProduct F K op f g).map (algebraMap F K)` equals
`composedProductOver F K op f g`. -/
theorem map_composedProduct {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {A B : Set K} {op : K → K → K} (hop : IsDiamondProduct F K A B op) {f g : F[X]}
    (hf : (f.map (algebraMap F K)).Splits) (hg : (g.map (algebraMap F K)).Splits)
    (hfA : ∀ α ∈ (f.map (algebraMap F K)).roots, α ∈ A)
    (hgB : ∀ β ∈ (g.map (algebraMap F K)).roots, β ∈ B) :
    (composedProduct F K op f g).map (algebraMap F K) = composedProductOver F K op f g := by
  classical
  let instF : Fintype F := Fintype.ofFinite F
  let φ : K →+* K := (FiniteField.frobeniusAlgHom F K).toRingHom
  set P := composedProductOver F K op f g
  have hPmap : P.map φ = P := by
    dsimp [P]
    rw [composedProductOver_def, Polynomial.map_multiset_prod, Multiset.map_map]
    have hcongr : Multiset.map
        (Polynomial.map φ ∘ fun p : K × K ↦ Polynomial.X - Polynomial.C (op p.1 p.2))
        ((f.map (algebraMap F K)).roots ×ˢ (g.map (algebraMap F K)).roots) =
        Multiset.map
          (fun p : K × K ↦ Polynomial.X - Polynomial.C (op (φ p.1) (φ p.2)))
          ((f.map (algebraMap F K)).roots ×ˢ (g.map (algebraMap F K)).roots) := by
      refine Multiset.map_congr rfl fun p hp ↦ ?_
      rcases Multiset.mem_product.mp hp with ⟨hp1, hp2⟩
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
      have h1 : φ (op p.1 p.2) = (op p.1 p.2) ^ Nat.card F := by
        rw [Nat.card_eq_fintype_card]; rfl
      have h2 : φ p.1 = p.1 ^ Nat.card F := by rw [Nat.card_eq_fintype_card]; rfl
      have h3 : φ p.2 = p.2 ^ Nat.card F := by rw [Nat.card_eq_fintype_card]; rfl
      rw [h1, h2, h3]
      exact hop (hfA p.1 hp1) (hgB p.2 hp2)
    rw [hcongr]
    have hprod_map :
        Multiset.map (fun p : K × K ↦ Polynomial.X - Polynomial.C (op (φ p.1) (φ p.2)))
          ((f.map (algebraMap F K)).roots ×ˢ (g.map (algebraMap F K)).roots) =
        Multiset.map (fun p : K × K ↦ Polynomial.X - Polynomial.C (op p.1 p.2))
          (((f.map (algebraMap F K)).roots.map φ) ×ˢ
            ((g.map (algebraMap F K)).roots.map φ)) := by
      rw [multiset_map_sprod, Multiset.map_map]
      rfl
    have hf_frob : (f.map (algebraMap F K)).roots.map φ = (f.map (algebraMap F K)).roots :=
      roots_map_frobenius_eq hf
    have hg_frob : (g.map (algebraMap F K)).roots.map φ = (g.map (algebraMap F K)).roots :=
      roots_map_frobenius_eq hg
    rw [hprod_map, hf_frob, hg_frob]
  have hmem : P ∈ Set.range (Polynomial.map (algebraMap F K)) := by
    rw [Set.mem_range]
    have hcoeff : ∀ n : ℕ, P.coeff n ∈ Set.range (algebraMap F K) := by
      intro n
      rw [← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap,
        Nat.card_eq_fintype_card]
      have hc := congrArg (fun q : K[X] ↦ q.coeff n) hPmap
      simpa [φ, Polynomial.coeff_map] using hc
    obtain ⟨Q, hQ, -⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      ((Polynomial.lifts_iff_coeff_lifts P).mpr hcoeff)
      (Polynomial.monic_multiset_prod_of_monic _ _ fun p _ ↦ Polynomial.monic_X_sub_C _)
    exact ⟨Q, hQ⟩
  have hdite : composedProduct F K op f g = Classical.choose hmem := by
    rw [composedProduct_def]
    exact dite_eq_left_of_eq_true (eq_true hmem)
  rw [hdite]
  exact Classical.choose_spec hmem

/-- The composed product `composedProduct F K op f g` is always monic. -/
theorem monic_composedProduct (F K : Type*) [Field F] [Field K] [Algebra F K]
    (op : K → K → K) (f g : F[X]) :
    (composedProduct F K op f g).Monic := by
  classical
  by_cases h : composedProductOver F K op f g ∈ Set.range (Polynomial.map (algebraMap F K))
  · have hdite : composedProduct F K op f g = Classical.choose h := by
      rw [composedProduct_def]
      exact dite_eq_left_of_eq_true (eq_true h)
    rw [hdite]
    have hspec : (Classical.choose h).map (algebraMap F K) = composedProductOver F K op f g :=
      Classical.choose_spec h
    have hmon : (composedProductOver F K op f g).Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ fun p _ ↦ Polynomial.monic_X_sub_C _
    rw [← hspec] at hmon
    exact Polynomial.monic_map_iff.mp hmon
  · have hdite : composedProduct F K op f g = 1 := by
      rw [composedProduct_def]
      exact dite_eq_right_of_eq_false (eq_false h)
    rw [hdite]
    exact Polynomial.monic_one

/-- Under the hypotheses of `map_composedProduct`, `(composedProduct F K op f g).natDegree`
equals `f.natDegree * g.natDegree`. -/
theorem natDegree_composedProduct {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {A B : Set K} {op : K → K → K} (hop : IsDiamondProduct F K A B op) {f g : F[X]}
    (hf : (f.map (algebraMap F K)).Splits) (hg : (g.map (algebraMap F K)).Splits)
    (hfA : ∀ α ∈ (f.map (algebraMap F K)).roots, α ∈ A)
    (hgB : ∀ β ∈ (g.map (algebraMap F K)).roots, β ∈ B) :
    (composedProduct F K op f g).natDegree = f.natDegree * g.natDegree := by
  have hmap := map_composedProduct hop hf hg hfA hgB
  have hrew : composedProductOver F K op f g =
      ((((f.map (algebraMap F K)).roots ×ˢ (g.map (algebraMap F K)).roots).map
        fun p ↦ op p.1 p.2).map (fun c ↦ Polynomial.X - Polynomial.C c)).prod := by
    rw [composedProductOver_def, Multiset.map_map]
    rfl
  rw [← Polynomial.natDegree_map (algebraMap F K), hmap, hrew,
    Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, Multiset.card_product]
  have hf_card : (f.map (algebraMap F K)).roots.card = f.natDegree := by
    rw [← Polynomial.natDegree_map (algebraMap F K)]
    exact hf.natDegree_eq_card_roots.symm
  have hg_card : (g.map (algebraMap F K)).roots.card = g.natDegree := by
    rw [← Polynomial.natDegree_map (algebraMap F K)]
    exact hg.natDegree_eq_card_roots.symm
  rw [hf_card, hg_card]

private lemma composedProductOver_mul_left (F K : Type*) [Field F] [Field K] [Algebra F K]
    (op : K → K → K) {f₁ f₂ : F[X]} (hf₁0 : f₁ ≠ 0) (hf₂0 : f₂ ≠ 0) (g : F[X]) :
    composedProductOver F K op (f₁ * f₂) g =
      composedProductOver F K op f₁ g * composedProductOver F K op f₂ g := by
  have hmul0 : (f₁ * f₂).map (algebraMap F K) ≠ 0 :=
    Polynomial.map_ne_zero (mul_ne_zero hf₁0 hf₂0)
  simp only [composedProductOver_def, Polynomial.map_mul]
  rw [Polynomial.roots_mul (by rwa [Polynomial.map_mul] at hmul0),
    Multiset.add_product, Multiset.map_add, Multiset.prod_add]

private lemma composedProductOver_mul_right (F K : Type*) [Field F] [Field K] [Algebra F K]
    (op : K → K → K) (f : F[X]) {g₁ g₂ : F[X]} (hg₁0 : g₁ ≠ 0) (hg₂0 : g₂ ≠ 0) :
    composedProductOver F K op f (g₁ * g₂) =
      composedProductOver F K op f g₁ * composedProductOver F K op f g₂ := by
  have hmul0 : (g₁ * g₂).map (algebraMap F K) ≠ 0 :=
    Polynomial.map_ne_zero (mul_ne_zero hg₁0 hg₂0)
  simp only [composedProductOver_def, Polynomial.map_mul]
  rw [Polynomial.roots_mul (by rwa [Polynomial.map_mul] at hmul0),
    Multiset.product_add, Multiset.map_add, Multiset.prod_add]

/-- Multiplicativity of `composedProduct` in the left polynomial factor for nonzero `f₁, f₂`. -/
theorem composedProduct_mul_left {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {A B : Set K} {op : K → K → K} (hop : IsDiamondProduct F K A B op) {f₁ f₂ g : F[X]}
    (hf₁0 : f₁ ≠ 0) (hf₂0 : f₂ ≠ 0)
    (hf₁ : (f₁.map (algebraMap F K)).Splits) (hf₂ : (f₂.map (algebraMap F K)).Splits)
    (hg : (g.map (algebraMap F K)).Splits)
    (hf₁A : ∀ α ∈ (f₁.map (algebraMap F K)).roots, α ∈ A)
    (hf₂A : ∀ α ∈ (f₂.map (algebraMap F K)).roots, α ∈ A)
    (hgB : ∀ β ∈ (g.map (algebraMap F K)).roots, β ∈ B) :
    composedProduct F K op (f₁ * f₂) g =
      composedProduct F K op f₁ g * composedProduct F K op f₂ g := by
  apply Polynomial.map_injective (algebraMap F K) (algebraMap F K).injective
  have hmul_splits : ((f₁ * f₂).map (algebraMap F K)).Splits := by
    rw [Polynomial.map_mul]
    exact hf₁.mul hf₂
  have hmulA : ∀ α ∈ ((f₁ * f₂).map (algebraMap F K)).roots, α ∈ A := by
    intro α hα
    rw [Polynomial.map_mul, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.map_ne_zero hf₁0) (Polynomial.map_ne_zero hf₂0)),
      Multiset.mem_add] at hα
    exact hα.elim (hf₁A α) (hf₂A α)
  rw [Polynomial.map_mul, map_composedProduct hop hmul_splits hg hmulA hgB,
    map_composedProduct hop hf₁ hg hf₁A hgB,
    map_composedProduct hop hf₂ hg hf₂A hgB,
    composedProductOver_mul_left F K op hf₁0 hf₂0 g]

/-- Multiplicativity of `composedProduct` in the right polynomial factor for nonzero `g₁, g₂`. -/
theorem composedProduct_mul_right {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    {A B : Set K} {op : K → K → K} (hop : IsDiamondProduct F K A B op) {f g₁ g₂ : F[X]}
    (hg₁0 : g₁ ≠ 0) (hg₂0 : g₂ ≠ 0)
    (hf : (f.map (algebraMap F K)).Splits)
    (hg₁ : (g₁.map (algebraMap F K)).Splits) (hg₂ : (g₂.map (algebraMap F K)).Splits)
    (hfA : ∀ α ∈ (f.map (algebraMap F K)).roots, α ∈ A)
    (hg₁B : ∀ β ∈ (g₁.map (algebraMap F K)).roots, β ∈ B)
    (hg₂B : ∀ β ∈ (g₂.map (algebraMap F K)).roots, β ∈ B) :
    composedProduct F K op f (g₁ * g₂) =
      composedProduct F K op f g₁ * composedProduct F K op f g₂ := by
  apply Polynomial.map_injective (algebraMap F K) (algebraMap F K).injective
  have hmul_splits : ((g₁ * g₂).map (algebraMap F K)).Splits := by
    rw [Polynomial.map_mul]
    exact hg₁.mul hg₂
  have hmulB : ∀ β ∈ ((g₁ * g₂).map (algebraMap F K)).roots, β ∈ B := by
    intro β hβ
    rw [Polynomial.map_mul, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.map_ne_zero hg₁0) (Polynomial.map_ne_zero hg₂0)),
      Multiset.mem_add] at hβ
    exact hβ.elim (hg₁B β) (hg₂B β)
  rw [Polynomial.map_mul, map_composedProduct hop hf hmul_splits hfA hmulB,
    map_composedProduct hop hf hg₁ hfA hg₁B,
    map_composedProduct hop hf hg₂ hfA hg₂B,
    composedProductOver_mul_right F K op f hg₁0 hg₂0]

/-- The root multiset over `K` of `minpoly F α` for `α ∈ primitiveElements F K m` (`0 < m`) is
the `m`-element Frobenius conjugate orbit `{α, α^q, ..., α^{q^{m-1}}}`. -/
theorem roots_minpoly_of_mem_primitiveElements
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K] {m : ℕ} (hm : 0 < m)
    {α : K} (hα : α ∈ primitiveElements F K m) :
    ((minpoly F α).map (algebraMap F K)).roots =
      (Finset.range m).val.map (fun i ↦ α ^ Nat.card F ^ i) := by
  classical
  have hint : IsIntegral F α := (Algebra.IsAlgebraic.isAlgebraic (R := F) α).isIntegral
  have hdeg : (minpoly F α).natDegree = m :=
    (mem_primitiveElements_iff_natDegree_minpoly m α).mp hα
  have hfix : α ^ Nat.card F ^ m = α :=
    IntermediateField.mem_frobeniusPow.mp (mem_primitiveElements.mp hα).1
  have hinj : Set.InjOn (fun i : ℕ ↦ α ^ Nat.card F ^ i) (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    wlog hlt : i < j generalizing i j
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt) with rfl | hji
      · rfl
      · exact (this hj hi hij.symm hji).symm
    let d := i + (m - j)
    have hd_pos : 0 < d := by omega
    have hd_lt : d < m := by omega
    have hij' : α ^ Nat.card F ^ i = α ^ Nat.card F ^ j := hij
    have hd_fix : α ^ Nat.card F ^ d = α := by
      calc
        α ^ Nat.card F ^ d
          = (α ^ Nat.card F ^ i) ^ Nat.card F ^ (m - j) := by
            rw [← pow_mul, ← pow_add]
        _ = (α ^ Nat.card F ^ j) ^ Nat.card F ^ (m - j) := by rw [hij']
        _ = α ^ Nat.card F ^ m := by
            rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hj.le]
        _ = α := hfix
    have hmem_d : α ∈ IntermediateField.frobeniusPow F K d :=
      IntermediateField.mem_frobeniusPow.mpr hd_fix
    have hle_m : IntermediateField.frobeniusPow F K m ≤ IntermediateField.frobeniusPow F K d := by
      rw [← (mem_primitiveElements.mp hα).2]
      exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem_d)
    have hfd_d : FiniteDimensional F ↥(IntermediateField.frobeniusPow F K d) :=
      finiteDimensional_frobeniusPow_of_pos F K hd_pos
    have hfin_le := finrank_le_of_intermediateField_le hle_m
    rw [finrank_frobeniusPow_eq hm, finrank_frobeniusPow_eq hd_pos] at hfin_le
    omega
  have hnodup : ((Finset.range m).val.map (fun i ↦ α ^ Nat.card F ^ i)).Nodup :=
    (Finset.range m).nodup.map_on fun i hi j hj hij ↦ hinj hi hj hij
  have hle_roots : (Finset.range m).val.map (fun i ↦ α ^ Nat.card F ^ i) ≤
      ((minpoly F α).map (algebraMap F K)).roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ (Finset.range m).val.map (fun i ↦ α ^ Nat.card F ^ i)
    · rw [Multiset.count_eq_one_of_mem hnodup hx]
      rw [Multiset.mem_map] at hx
      rcases hx with ⟨i, _, rfl⟩
      refine Multiset.one_le_count_iff_mem.mpr ?_
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint)),
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      let instF : Fintype F := Fintype.ofFinite F
      have haev :
          Polynomial.aeval ((FiniteField.frobeniusAlgHom F K ^ i) α) (minpoly F α) = 0 := by
        rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
      simpa [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card] using haev
    · rw [Multiset.count_eq_zero_of_notMem hx]
      exact Nat.zero_le _
  have hcard_le : ((minpoly F α).map (algebraMap F K)).roots.card ≤
      ((Finset.range m).val.map (fun i ↦ α ^ Nat.card F ^ i)).card := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_range, ← hdeg,
      ← Polynomial.natDegree_map (algebraMap F K)]
    exact Polynomial.card_roots' _
  exact (Multiset.eq_of_le_of_card_le hle_roots hcard_le).symm

/-- For `α ∈ primitiveElements F K m` (`0 < m`) and `β ∈ primitiveElements F K n` (`0 < n`),
the base-changed composed product `(composedProduct F K op (minpoly F α) (minpoly F β)).map
(algebraMap F K)` factors explicitly over the `F`-conjugates of `α` and `β`. -/
theorem map_composedProduct_minpoly
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K]
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α β : K}
    (hαA : α ∈ A) (hβB : β ∈ B)
    (hα : α ∈ primitiveElements F K m) (hβ : β ∈ primitiveElements F K n) :
    (composedProduct F K op (minpoly F α) (minpoly F β)).map (algebraMap F K) =
      ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range n,
        (Polynomial.X - Polynomial.C (op (α ^ Nat.card F ^ i) (β ^ Nat.card F ^ j))) := by
  have hroots_α := roots_minpoly_of_mem_primitiveElements hm hα
  have hroots_β := roots_minpoly_of_mem_primitiveElements hn hβ
  have hfA : ∀ x ∈ ((minpoly F α).map (algebraMap F K)).roots, x ∈ A := by
    intro x hx
    rw [hroots_α, Multiset.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    exact hA.pow_natCard_pow hαA i
  have hgB : ∀ y ∈ ((minpoly F β).map (algebraMap F K)).roots, y ∈ B := by
    intro y hy
    rw [hroots_β, Multiset.mem_map] at hy
    rcases hy with ⟨j, _, rfl⟩
    exact hB.pow_natCard_pow hβB j
  rw [map_composedProduct hop (IsAlgClosed.splits _) (IsAlgClosed.splits _) hfA hgB,
    composedProductOver_def, hroots_α, hroots_β, ← Finset.prod_product',
    Finset.prod_eq_multiset_prod, Finset.product_val, multiset_map_sprod, Multiset.map_map]
  rfl

end DiamondAndComposedProduct

end Papers.arxiv_2402_14613
