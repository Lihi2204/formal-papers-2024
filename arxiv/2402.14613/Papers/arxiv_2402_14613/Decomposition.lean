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

public import PaperLib.Data.Int.GeneralizedCRT
public import Papers.arxiv_2402_14613.Factorization

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.MinpolyOrbit
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Decomposition of Composed Products in Non-Coprime Degrees

This module formalizes Subsection 2.3 (`conjugate-cancellation.tex` lines 390–458) of Kölsch,
Krompholz, and Kyureghyan (*Factorization and irreducibility of composed products*,
`arXiv:2402.14613v1`): Equation (2.8), Lemma 2.11,
Theorem 2.12, and Corollary 2.13.

## Main declarations

- `Papers.arxiv_2402_14613.composedProduct_minpoly_eq_prod`,
  `satisfiesConjugateCancellationFor_iff_lcm_natDegree_eq`: Equation (2.8)
  and its conjugate-cancellation degree characterization.
- `Papers.arxiv_2402_14613.valPart_factorization_and_coprime`,
  `lcm_preserving_divisor_iff`, `lcm_preserving_unique_iff_eqValPart_one`: Lemma 2.11 via
  `Nat.eqValPart`, `Nat.gtValPart`, and `Nat.ltValPart`.
- `Papers.arxiv_2402_14613.brawley_carlitz_gcd_tfae`,
  `mem_primitiveElements_lcm_iff_cc_of_valuation_ne`: Theorem 2.12.
- `Papers.arxiv_2402_14613.composedProduct_minpoly_eq_prod_of_cc`,
  `map_composedProduct_minpoly_eq_double_prod_left`,
  `map_composedProduct_minpoly_eq_double_prod_right`,
  `map_minpoly_op_pow_right`, `map_minpoly_op_pow_left`,
  `composedProduct_minpoly_distinct_factors_tfae`, `cor213_factorization`,
  `minpoly_op_irreducible_and_unique_factor`: Corollary 2.13 and
  confirmation of the source typo at `conjugate-cancellation.tex:454`.

## Formalization Notes

- In Corollary 2.13 (`conjugate-cancellation.tex:454`, `arXiv:2402.14613v1`), the printed
  sentence reads "$m_{\alpha\diamond\beta^{q^i}}$ has $\gcd(m,n)$ distinct irreducible factors
  over $\mathbb{F}_q$ if and only if ...". Because $m_{\alpha\diamond\beta^{q^i}}$ is a minimal
  polynomial over $\mathbb{F}_q$, it is itself irreducible and has only $1$ monic irreducible
  factor (`minpoly_op_irreducible_and_unique_factor`). The intended polynomial is
  $m_\alpha \diamond m_\beta$, formalized in `composedProduct_minpoly_distinct_factors_tfae`.
-/

public section

open scoped IntermediateField Polynomial
open Polynomial

namespace Papers.arxiv_2402_14613

/-! ### 1. Equation (2.8): Minimal-Polynomial Orbit Factorization -/

section EqProd

private lemma prod_range_gcd_lcm_bij {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {M : Type*} [CommMonoid M] (f : ℕ → ℕ → M)
    (hf : ∀ i₁ i₂ k₁ k₂ : ℕ,
      (i₁ : ℤ) ≡ i₂ [ZMOD m] → (k₁ : ℤ) ≡ k₂ [ZMOD n] → f i₁ k₁ = f i₂ k₂) :
    (∏ j ∈ Finset.range (Nat.gcd m n), ∏ t ∈ Finset.range (Nat.lcm m n), f t (j + t)) =
      ∏ i ∈ Finset.range m, ∏ k ∈ Finset.range n, f i k := by
  classical
  rw [← Finset.prod_product', ← Finset.prod_product']
  refine Finset.prod_bij (fun p _ ↦ (p.2 % m, (p.1 + p.2) % n))
    (fun p _ ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm),
      Finset.mem_range.mpr (Nat.mod_lt _ hn)⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
  · rcases Finset.mem_product.mp hp₁ with ⟨hj₁, ht₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hj₂, ht₂⟩
    rw [Finset.mem_range] at hj₁ ht₁ hj₂ ht₂
    rcases Prod.mk.inj heq with ⟨hm_eq, hn_eq⟩
    have hm_mod : (p₁.2 : ℤ) ≡ (p₂.2 : ℤ) [ZMOD m] := Int.natCast_modEq_iff.mpr hm_eq
    have hn_mod : (p₁.1 : ℤ) + (p₁.2 : ℤ) ≡ (p₂.1 : ℤ) + (p₂.2 : ℤ) [ZMOD n] := by
      simpa [Nat.cast_add] using Int.natCast_modEq_iff.mpr hn_eq
    have hg_m : (p₁.2 : ℤ) ≡ (p₂.2 : ℤ) [ZMOD Nat.gcd m n] :=
      hm_mod.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m n))
    have hg_n : (p₁.1 : ℤ) + (p₁.2 : ℤ) ≡ (p₂.1 : ℤ) + (p₂.2 : ℤ) [ZMOD Nat.gcd m n] :=
      hn_mod.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m n))
    have hj_mod : (p₁.1 : ℤ) ≡ (p₂.1 : ℤ) [ZMOD Nat.gcd m n] := by
      have h := hg_n.sub hg_m
      simpa [add_sub_cancel_right] using h
    have hj_eq : p₁.1 = p₂.1 :=
      (Int.natCast_modEq_iff.mp hj_mod).eq_of_lt_of_lt hj₁ hj₂
    have ht_n : (p₁.2 : ℤ) ≡ (p₂.2 : ℤ) [ZMOD n] := by
      rw [hj_eq] at hn_mod
      have h := hn_mod.add_left (-(p₂.1 : ℤ))
      simpa [neg_add_cancel_left] using h
    have ht_lcm : (p₁.2 : ℤ) ≡ (p₂.2 : ℤ) [ZMOD Nat.lcm m n] :=
      (Int.modEq_and_modEq_iff_modEq_lcm_nat _ _ m n).mp ⟨hm_mod, ht_n⟩
    have ht_eq : p₁.2 = p₂.2 :=
      (Int.natCast_modEq_iff.mp ht_lcm).eq_of_lt_of_lt ht₁ ht₂
    exact Prod.ext hj_eq ht_eq
  · rcases Finset.mem_product.mp hq with ⟨hi, hk⟩
    rw [Finset.mem_range] at hi hk
    have hgcd_pos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
    obtain ⟨j, ⟨hj_lt, hj_mod⟩, _⟩ := Int.existsUnique_nat_modEq ((q.2 : ℤ) - (q.1 : ℤ)) hgcd_pos
    have hdvd : (Nat.gcd m n : ℤ) ∣ (q.1 : ℤ) - ((q.2 : ℤ) - (j : ℤ)) := by
      have h1 : (Nat.gcd m n : ℤ) ∣ ((q.2 : ℤ) - (q.1 : ℤ)) - (j : ℤ) :=
        Int.modEq_iff_dvd.mp hj_mod
      have h2 : (q.1 : ℤ) - ((q.2 : ℤ) - (j : ℤ)) = -(((q.2 : ℤ) - (q.1 : ℤ)) - (j : ℤ)) := by
        ring
      rw [h2]
      exact Int.dvd_neg.mpr h1
    obtain ⟨t, ⟨ht_lt, htm, htn⟩, _⟩ := Int.existsUnique_modEq_and_modEq hm hn hdvd
    refine ⟨(j, t), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj_lt,
      Finset.mem_range.mpr ht_lt⟩, Prod.ext ?_ ?_⟩
    · exact (Int.natCast_modEq_iff.mp ((Int.mod_modEq _ _).trans htm)).eq_of_lt_of_lt
        (Nat.mod_lt _ hm) hi
    · have hadd : ((j + t : ℕ) : ℤ) ≡ (q.2 : ℤ) [ZMOD n] := by
        push_cast
        have h := htn.add_left (j : ℤ)
        simpa [add_sub_cancel] using h
      exact (Int.natCast_modEq_iff.mp ((Int.mod_modEq _ _).trans hadd)).eq_of_lt_of_lt
        (Nat.mod_lt _ hn) hk
  · exact hf p.2 (p.2 % m) (p.1 + p.2) ((p.1 + p.2) % n)
      (Int.mod_modEq _ _).symm (Int.mod_modEq _ _).symm

private lemma prod_range_lcm_mod_pow {r k : ℕ} (hr : 0 < r) {M : Type*} [CommMonoid M]
    (g : ℕ → M) (hg : ∀ t : ℕ, g t = g (t % r)) :
    (∏ t ∈ Finset.range (r * k), g t) = (∏ b ∈ Finset.range r, g b) ^ k := by
  have hbij : (∏ t ∈ Finset.range (r * k), g t) =
      ∏ p ∈ Finset.range k ×ˢ Finset.range r, g p.2 := by
    refine Finset.prod_bij (fun t _ ↦ (t / r, t % r))
      (fun t ht ↦ Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (Finset.mem_range.mp ht)),
          Finset.mem_range.mpr (Nat.mod_lt _ hr)⟩)
      (fun t₁ _ t₂ _ heq ↦ by
        rcases Prod.mk.inj heq with ⟨hd, hm⟩
        have h1 := Nat.div_add_mod t₁ r
        have h2 := Nat.div_add_mod t₂ r
        rw [hd, hm] at h1
        exact h1.symm.trans h2)
      (fun p hp ↦ by
        rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
        rw [Finset.mem_range] at ha hb
        refine ⟨r * p.1 + p.2, Finset.mem_range.mpr ?_, Prod.ext ?_ ?_⟩
        · calc r * p.1 + p.2 < r * p.1 + r := Nat.add_lt_add_left hb _
            _ = r * (p.1 + 1) := by ring
            _ ≤ r * k := Nat.mul_le_mul_left r ha
        · rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hb, add_zero]
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb])
      (fun t _ ↦ hg t)
  rw [hbij, Finset.prod_product' (f := fun _ b ↦ g b), Finset.prod_const, Finset.card_range]

private lemma minpoly_map_eq_prod_roots_primitive {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K] {r : ℕ} (hr : 0 < r) {γ : K}
    (hγ : γ ∈ primitiveElements F K r) :
    (minpoly F γ).map (algebraMap F K) =
      ∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (γ ^ Nat.card F ^ j)) := by
  have hint := (Algebra.IsAlgebraic.isAlgebraic (R := F) γ).isIntegral
  have hsplit := (IsAlgClosed.splits ((minpoly F γ).map (algebraMap F K))).eq_prod_roots
  rw [Polynomial.leadingCoeff_map_of_injective (algebraMap F K).injective,
    (minpoly.monic hint).leadingCoeff, map_one, map_one, one_mul,
    roots_minpoly_of_mem_primitiveElements hr hγ, Multiset.map_map,
    ← Finset.prod_eq_multiset_prod] at hsplit
  exact hsplit

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra.IsAlgebraic F K] [IsAlgClosed K]

/-- **Equation (2.8)**: for `α ∈ primitiveSlice F K A m` (`0 < m`) and
`β ∈ primitiveSlice F K B n` (`0 < n`), the composed product of `minpoly F α` and `minpoly F β`
factors over `F` as the product over `0 ≤ j < Nat.gcd m n` of powers of
`minpoly F (op α (β ^ Nat.card F ^ j))` with exponent
`Nat.lcm m n / (minpoly F (op α (β ^ Nat.card F ^ j))).natDegree`. -/
theorem composedProduct_minpoly_eq_prod
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α β : K}
    (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n) :
    composedProduct F K op (minpoly F α) (minpoly F β) =
      ∏ j ∈ Finset.range (Nat.gcd m n),
        (minpoly F (op α (β ^ Nat.card F ^ j))) ^
          (Nat.lcm m n / (minpoly F (op α (β ^ Nat.card F ^ j))).natDegree) := by
  have hα_mem := mem_primitiveSlice.mp hα
  have hβ_mem := mem_primitiveSlice.mp hβ
  apply Polynomial.map_injective (algebraMap F K) (algebraMap F K).injective
  rw [map_composedProduct_minpoly hA hB hop hm hn hα_mem.1 hβ_mem.1 hα_mem.2 hβ_mem.2,
    Polynomial.map_prod]
  have hbij := prod_range_gcd_lcm_bij hm hn
    (fun i k ↦ Polynomial.X - Polynomial.C (op (α ^ Nat.card F ^ i) (β ^ Nat.card F ^ k)))
    (fun i₁ i₂ k₁ k₂ hi hk ↦ by
      rw [← frobZPow_natCast F K i₁ α, ← frobZPow_natCast F K i₂ α,
        ← frobZPow_natCast F K k₁ β, ← frobZPow_natCast F K k₂ β,
        frobZPow_eq_of_modEq (mem_primitiveElements.mp hα_mem.2).1 hi,
        frobZPow_eq_of_modEq (mem_primitiveElements.mp hβ_mem.2).1 hk])
  rw [← hbij]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  set γ := op α (β ^ Nat.card F ^ j)
  set r := (minpoly F γ).natDegree
  have hint := (Algebra.IsAlgebraic.isAlgebraic (R := F) γ).isIntegral
  have hr_pos : 0 < r := minpoly.natDegree_pos hint
  have hγ_prim : γ ∈ primitiveElements F K r :=
    (mem_primitiveElements_iff_natDegree_minpoly r γ).mpr rfl
  have hmem_lcm := op_mem_frobeniusPow_lcm hA hB hop
    (primitiveSlice_subset_subfieldSlice F K A m hα)
    (primitiveSlice_subset_subfieldSlice F K B n ((hB.primitiveSlice n).pow_natCard_pow hβ j))
  have hr_dvd : r ∣ Nat.lcm m n :=
    natDegree_minpoly_dvd_of_pow_natCard_pow_eq (Nat.lcm_pos hm hn)
      (IntermediateField.mem_frobeniusPow.mp hmem_lcm)
  have hterm : ∀ t : ℕ, op (α ^ Nat.card F ^ t) (β ^ Nat.card F ^ (j + t)) =
      γ ^ Nat.card F ^ t := fun t ↦ by
    dsimp [γ]
    rw [hop.pow_natCard_pow hA hB hα_mem.1 (hB.pow_natCard_pow hβ_mem.1 j) t,
      ← pow_mul, ← pow_add]
  simp_rw [hterm]
  have hlcm_eq : Nat.lcm m n = r * (Nat.lcm m n / r) := (Nat.mul_div_cancel' hr_dvd).symm
  conv_lhs => rw [hlcm_eq]
  rw [prod_range_lcm_mod_pow hr_pos (fun t ↦ Polynomial.X - Polynomial.C (γ ^ Nat.card F ^ t))
    fun t ↦ by
      rw [← frobZPow_natCast F K t γ, ← frobZPow_natCast F K (t % r) γ,
        frobZPow_eq_of_modEq (mem_primitiveElements.mp hγ_prim).1
          (Int.natCast_modEq_iff.mpr (Nat.mod_modEq t r).symm)],
    Polynomial.map_pow, minpoly_map_eq_prod_roots_primitive hr_pos hγ_prim]

/-- **Companion equivalence for Equation (2.8)**: `SatisfiesConjugateCancellationFor F K op m n α β`
holds iff every minimal-polynomial degree `r_j := (minpoly F (op α (β ^ Nat.card F ^ j))).natDegree`
for `j < Nat.gcd m n` satisfies `Nat.lcm r_j m = Nat.lcm m n ∧ Nat.lcm r_j n = Nat.lcm m n`. -/
theorem satisfiesConjugateCancellationFor_iff_lcm_natDegree_eq
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α β : K}
    (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n) :
    SatisfiesConjugateCancellationFor F K op m n α β ↔
      ∀ j < Nat.gcd m n,
        let rj := (minpoly F (op α (β ^ Nat.card F ^ j))).natDegree
        Nat.lcm rj m = Nat.lcm m n ∧ Nat.lcm rj n = Nat.lcm m n := by
  rw [satisfiesConjugateCancellationFor_iff_exists_primitiveElements_lcm hA hB hop hm hn hα hβ]
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  dsimp only
  let γj := op α (β ^ Nat.card F ^ j)
  let rj := (minpoly F γj).natDegree
  have hγ_prim : γj ∈ primitiveElements F K rj :=
    (mem_primitiveElements_iff_natDegree_minpoly rj γj).mpr rfl
  change _ ↔ Nat.lcm rj m = Nat.lcm m n ∧ Nat.lcm rj n = Nat.lcm m n
  constructor
  · rintro ⟨r, hγr, h1, h2⟩
    have hr_eq : r = rj := ((mem_primitiveElements_iff_natDegree_minpoly r γj).mp hγr).symm
    rw [hr_eq] at h1 h2
    rw [Nat.lcm_comm rj m, Nat.lcm_comm rj n]
    exact ⟨(h1.trans h2).symm, h1.symm⟩
  · rintro ⟨hm_eq, hn_eq⟩
    rw [Nat.lcm_comm rj m] at hm_eq
    rw [Nat.lcm_comm rj n] at hn_eq
    exact ⟨rj, hγ_prim, hn_eq.symm, hn_eq.trans hm_eq.symm⟩

end EqProd

/-! ### 2. Lemma 2.11: Prime-Valuation Characterization of LCM-Preserving Divisors -/

section PrimeValuationLemma

/-- **Lemma 2.11 (, prime-valuation decomposition)**: for positive `m, n : ℕ`,
letting `o := Nat.eqValPart m n`, `n₁ := Nat.gtValPart n m`, `n₂ := Nat.ltValPart n m`,
`m₁ := Nat.gtValPart m n`, and `m₂ := Nat.ltValPart m n`, we obtain pairwise coprime factorizations
`n = o * n₁ * n₂`, `m = o * m₁ * m₂`, and `Nat.lcm n m = o * n₁ * m₁`, with strict valuation
inequalities on prime divisors of `n₁` and `m₁`. -/
theorem valPart_factorization_and_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    let o := Nat.eqValPart m n
    let n₁ := Nat.gtValPart n m
    let n₂ := Nat.ltValPart n m
    let m₁ := Nat.gtValPart m n
    let m₂ := Nat.ltValPart m n
    (n = o * n₁ * n₂ ∧ m = o * m₁ * m₂) ∧
      (Nat.Coprime o n₁ ∧ Nat.Coprime o n₂ ∧ Nat.Coprime n₁ n₂) ∧
      (Nat.Coprime o m₁ ∧ Nat.Coprime o m₂ ∧ Nat.Coprime m₁ m₂) ∧
      (∀ p : ℕ, p.Prime → p ∣ n₁ → m.factorization p < n.factorization p) ∧
      (∀ p : ℕ, p.Prime → p ∣ m₁ → n.factorization p < m.factorization p) ∧
      Nat.lcm n m = o * n₁ * m₁ := by
  dsimp only
  refine ⟨⟨Nat.eq_eqValPart_mul_gtValPart_mul_ltValPart_right m hn,
      Nat.eq_eqValPart_mul_gtValPart_mul_ltValPart hm n⟩,
    ⟨(Nat.eqValPart_comm m n).symm ▸ Nat.coprime_eqValPart_gtValPart n m,
      (Nat.eqValPart_comm m n).symm ▸ Nat.coprime_eqValPart_ltValPart n m,
      Nat.coprime_gtValPart_ltValPart n m⟩,
    ⟨Nat.coprime_eqValPart_gtValPart m n, Nat.coprime_eqValPart_ltValPart m n,
      Nat.coprime_gtValPart_ltValPart m n⟩,
    fun p hp hpn₁ ↦ ?_, fun p hp hpm₁ ↦ ?_, ?_⟩
  · have hpos : 0 < (Nat.gtValPart n m).factorization p :=
      hp.factorization_pos_of_dvd (Nat.gtValPart_pos n m).ne' hpn₁
    rw [Nat.factorization_gtValPart] at hpos
    by_contra hle
    simp [hle] at hpos
  · have hpos : 0 < (Nat.gtValPart m n).factorization p :=
      hp.factorization_pos_of_dvd (Nat.gtValPart_pos m n).ne' hpm₁
    rw [Nat.factorization_gtValPart] at hpos
    by_contra hle
    simp [hle] at hpos
  · rw [Nat.lcm_comm, Nat.lcm_eq_eqValPart_mul_gtValPart_mul_gtValPart hm hn]

/-- **Lemma 2.11 (, divisor parameterization)**: for `0 < m`, `0 < n`, a
divisor `r` of `Nat.lcm m n` satisfies `Nat.lcm r m = Nat.lcm m n ∧ Nat.lcm r n = Nat.lcm m n` iff
`r = o' * Nat.gtValPart n m * Nat.gtValPart m n` for some `o' ∣ Nat.eqValPart m n`. -/
theorem lcm_preserving_divisor_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (r : ℕ) :
    (r ∣ Nat.lcm m n ∧ Nat.lcm r m = Nat.lcm m n ∧ Nat.lcm r n = Nat.lcm m n) ↔
      ∃ o' : ℕ, o' ∣ Nat.eqValPart m n ∧ r = o' * Nat.gtValPart n m * Nat.gtValPart m n := by
  constructor
  · rintro ⟨_, h1, h2⟩
    exact (Nat.lcm_eq_lcm_and_lcm_eq_lcm_iff_exists_dvd hm hn r).mp ⟨h1, h2⟩
  · intro hex
    obtain ⟨h1, h2⟩ := (Nat.lcm_eq_lcm_and_lcm_eq_lcm_iff_exists_dvd hm hn r).mpr hex
    rcases hex with ⟨o', ho', rfl⟩
    refine ⟨?_, h1, h2⟩
    rw [Nat.lcm_eq_eqValPart_mul_gtValPart_mul_gtValPart hm hn, mul_assoc, mul_assoc]
    exact Nat.mul_dvd_mul_right ho' (Nat.gtValPart n m * Nat.gtValPart m n)

/-- **Lemma 2.11 (, uniqueness equivalence)**: for `0 < m`, `0 < n`, every
divisor `r ∣ Nat.lcm m n` satisfying `Nat.lcm r m = Nat.lcm m n = Nat.lcm r n` equals
`Nat.lcm m n` iff `Nat.eqValPart m n = 1`, iff `m.factorization p ≠ n.factorization p` for every
prime `p ∣ m * n`. -/
theorem lcm_preserving_unique_iff_eqValPart_one {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    List.TFAE
      [∀ r : ℕ, r ∣ Nat.lcm m n → Nat.lcm r m = Nat.lcm m n →
        Nat.lcm r n = Nat.lcm m n → r = Nat.lcm m n,
       Nat.eqValPart m n = 1,
       ∀ p : ℕ, p.Prime → p ∣ m * n → m.factorization p ≠ n.factorization p] := by
  tfae_have 1 ↔ 3 := Nat.forall_lcm_eq_imp_eq_lcm_iff hm hn
  tfae_have 2 ↔ 3 := Nat.eqValPart_eq_one_iff hm hn
  tfae_finish

end PrimeValuationLemma

/-! ### 3. Theorem 2.12 and Corollary 2.13 -/

section BrawleyCarlitzGcd

private lemma monic_normalize_degree {F : Type*} [Field F] {p : F[X]} (hp : Irreducible p) :
    (Polynomial.C p.leadingCoeff⁻¹ * p).Monic ∧
      Irreducible (Polynomial.C p.leadingCoeff⁻¹ * p) ∧
      (Polynomial.C p.leadingCoeff⁻¹ * p).natDegree = p.natDegree := by
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero
  refine ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc], ?_, Polynomial.natDegree_C_mul (inv_ne_zero hlc)⟩
  exact (Associated.irreducible_iff
    ⟨(Polynomial.isUnit_C.mpr (Ne.isUnit (inv_ne_zero hlc))).unit, by simp [mul_comm]⟩).mp hp

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra.IsAlgebraic F K] [IsAlgClosed K]

/-- **Theorem 2.12**: when `0 < m`, `0 < n`, and
`m.factorization p ≠ n.factorization p` for every prime `p ∣ m * n`, the following are equivalent:
(1) `op α β ∈ primitiveElements F K (Nat.lcm m n)` for all
`(α, β) ∈ primitiveSlice F K A m × primitiveSlice F K B n`;
(2) every irreducible factor of `composedProduct F K op (minpoly F α) (minpoly F β)` has degree
`Nat.lcm m n`;
(3) `SatisfiesConjugateCancellation F K A B op m n`. -/
theorem brawley_carlitz_gcd_tfae
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hval : ∀ p : ℕ, p.Prime → p ∣ m * n → m.factorization p ≠ n.factorization p) :
    List.TFAE
      [∀ α ∈ primitiveSlice F K A m, ∀ β ∈ primitiveSlice F K B n,
        op α β ∈ primitiveElements F K (Nat.lcm m n),
       ∀ α ∈ primitiveSlice F K A m, ∀ β ∈ primitiveSlice F K B n,
        ∀ p : F[X], Irreducible p →
          p ∣ composedProduct F K op (minpoly F α) (minpoly F β) →
          p.natDegree = Nat.lcm m n,
       SatisfiesConjugateCancellation F K A B op m n] := by
  tfae_have 1 → 2 := by
    intro h1 α hα β hβ p hpirr hpdvd
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpirr.ne_zero
    obtain ⟨hp'_mon, hp'_irr, hp'_deg⟩ := monic_normalize_degree hpirr
    obtain ⟨j, _, hp'_eq⟩ :=
      (irreducible_dvd_composedProduct_minpoly_iff hA hB hop hm hn hα hβ hp'_mon).mp
        ⟨hp'_irr, dvd_trans ⟨Polynomial.C p.leadingCoeff, by
          rw [mul_right_comm, ← map_mul, inv_mul_cancel₀ hlc, map_one, one_mul]⟩ hpdvd⟩
    have hprim := h1 α hα (β ^ Nat.card F ^ j) ((hB.primitiveSlice n).pow_natCard_pow hβ j)
    rw [← hp'_deg, hp'_eq]
    exact (mem_primitiveElements_iff_natDegree_minpoly (Nat.lcm m n) _).mp hprim
  tfae_have 2 → 3 := by
    intro h2
    rw [satisfiesConjugateCancellation_iff_for hA hB op m n]
    intro α hα β hβ
    rw [satisfiesConjugateCancellationFor_iff_lcm_natDegree_eq hA hB hop hm hn hα hβ]
    intro j hj
    have hdvd := ((irreducible_dvd_composedProduct_minpoly_iff hA hB hop hm hn hα hβ
      (minpoly.monic (Algebra.IsAlgebraic.isAlgebraic (R := F) _).isIntegral)).mpr
      ⟨j, hj, rfl⟩)
    have hdeg := h2 α hα β hβ _ hdvd.1 hdvd.2
    dsimp only
    rw [hdeg]
    exact ⟨Nat.dvd_antisymm (Nat.lcm_dvd dvd_rfl (Nat.dvd_lcm_left m n))
        (Nat.dvd_lcm_left (Nat.lcm m n) m),
      Nat.dvd_antisymm (Nat.lcm_dvd dvd_rfl (Nat.dvd_lcm_right m n))
        (Nat.dvd_lcm_left (Nat.lcm m n) n)⟩
  tfae_have 3 → 1 := by
    intro hcc α hα β hβ
    have hfor := (satisfiesConjugateCancellation_iff_for hA hB op m n).mp hcc hα hβ
    have hlcm := (satisfiesConjugateCancellationFor_iff_lcm_natDegree_eq hA hB hop hm hn hα hβ).mp
      hfor 0 (Nat.gcd_pos_of_pos_left n hm)
    simp only [pow_zero, pow_one] at hlcm
    have hint := (Algebra.IsAlgebraic.isAlgebraic (R := F) (op α β)).isIntegral
    have hdvd := ((irreducible_dvd_composedProduct_minpoly_iff hA hB hop hm hn hα hβ
      (minpoly.monic hint)).mpr ⟨0, Nat.gcd_pos_of_pos_left n hm, by simp⟩)
    have hdeg_dvd :=
      (natDegree_irreducible_dvd_composedProduct_dvd_lcm hA hB hop hm hn hα hβ hdvd.1 hdvd.2).1
    have huniq := (Nat.forall_lcm_eq_imp_eq_lcm_iff hm hn).mpr hval
    exact (mem_primitiveElements_iff_natDegree_minpoly (Nat.lcm m n) (op α β)).mpr
      (huniq _ hdeg_dvd hlcm.1 hlcm.2)
  tfae_finish

/-- Pairwise equivalence `(1) ↔ (3)` of Theorem 2.12 (`brawley_carlitz_gcd_tfae`). -/
theorem mem_primitiveElements_lcm_iff_cc_of_valuation_ne
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hval : ∀ p : ℕ, p.Prime → p ∣ m * n → m.factorization p ≠ n.factorization p) :
    (∀ α ∈ primitiveSlice F K A m, ∀ β ∈ primitiveSlice F K B n,
        op α β ∈ primitiveElements F K (Nat.lcm m n)) ↔
      SatisfiesConjugateCancellation F K A B op m n :=
  (brawley_carlitz_gcd_tfae hA hB hop hm hn hval).out 1 3

/-- Under the hypotheses of Theorem 2.12 and conjugate cancellation, Eq. (2.8) simplifies to a
product of `Nat.gcd m n` minimal polynomials over `F`, each of degree `Nat.lcm m n`. -/
theorem composedProduct_minpoly_eq_prod_of_cc
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hval : ∀ p : ℕ, p.Prime → p ∣ m * n → m.factorization p ≠ n.factorization p)
    (hcc : SatisfiesConjugateCancellation F K A B op m n)
    {α β : K} (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n) :
    composedProduct F K op (minpoly F α) (minpoly F β) =
      ∏ i ∈ Finset.range (Nat.gcd m n), minpoly F (op α (β ^ Nat.card F ^ i)) := by
  rw [composedProduct_minpoly_eq_prod hA hB hop hm hn hα hβ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hβi := (hB.primitiveSlice n).pow_natCard_pow hβ i
  have hprim := (mem_primitiveElements_lcm_iff_cc_of_valuation_ne hA hB hop hm hn hval).mpr
    hcc α hα (β ^ Nat.card F ^ i) hβi
  have hdeg : (minpoly F (op α (β ^ Nat.card F ^ i))).natDegree = Nat.lcm m n :=
    (mem_primitiveElements_iff_natDegree_minpoly (Nat.lcm m n) _).mp hprim
  rw [hdeg, Nat.div_self (Nat.lcm_pos hm hn), pow_one]

/-- **Corollary 2.13, minimal-polynomial splitting (right shift)**: under the
hypotheses of Theorem 2.12 and conjugate cancellation,
`(minpoly F (op α (β ^ Nat.card F ^ i))).map (algebraMap F K)` splits as
`∏ j ∈ Finset.range (Nat.lcm m n), (X - C (op (α ^ q ^ j) (β ^ q ^ (i + j))))`. -/
theorem map_minpoly_op_pow_right
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hval : ∀ p : ℕ, p.Prime → p ∣ m * n → m.factorization p ≠ n.factorization p)
    (hcc : SatisfiesConjugateCancellation F K A B op m n)
    {α β : K} (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n) (i : ℕ) :
    (minpoly F (op α (β ^ Nat.card F ^ i))).map (algebraMap F K) =
      ∏ j ∈ Finset.range (Nat.lcm m n),
        (Polynomial.X -
          Polynomial.C (op (α ^ Nat.card F ^ j) (β ^ Nat.card F ^ (i + j)))) := by
  have hβi := (hB.primitiveSlice n).pow_natCard_pow hβ i
  have hprim := (mem_primitiveElements_lcm_iff_cc_of_valuation_ne hA hB hop hm hn hval).mpr
    hcc α hα (β ^ Nat.card F ^ i) hβi
  rw [minpoly_map_eq_prod_roots_primitive (Nat.lcm_pos hm hn) hprim]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hα_mem := (mem_primitiveSlice.mp hα).1
  have hβi_mem := hB.pow_natCard_pow (mem_primitiveSlice.mp hβ).1 i
  rw [hop.pow_natCard_pow hA hB hα_mem hβi_mem j, ← pow_mul, ← pow_add]

/-- **Corollary 2.13, minimal-polynomial splitting (left shift)**: under the
hypotheses of Theorem 2.12 and conjugate cancellation,
`(minpoly F (op (α ^ Nat.card F ^ i) β)).map (algebraMap F K)` splits as
`∏ j ∈ Finset.range (Nat.lcm m n), (X - C (op (α ^ q ^ (i + j)) (β ^ q ^ j)))`. -/
theorem map_minpoly_op_pow_left
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hval : ∀ p : ℕ, p.Prime → p ∣ m * n → m.factorization p ≠ n.factorization p)
    (hcc : SatisfiesConjugateCancellation F K A B op m n)
    {α β : K} (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n) (i : ℕ) :
    (minpoly F (op (α ^ Nat.card F ^ i) β)).map (algebraMap F K) =
      ∏ j ∈ Finset.range (Nat.lcm m n),
        (Polynomial.X -
          Polynomial.C (op (α ^ Nat.card F ^ (i + j)) (β ^ Nat.card F ^ j))) := by
  have hαi := (hA.primitiveSlice m).pow_natCard_pow hα i
  have hprim := (mem_primitiveElements_lcm_iff_cc_of_valuation_ne hA hB hop hm hn hval).mpr
    hcc (α ^ Nat.card F ^ i) hαi β hβ
  rw [minpoly_map_eq_prod_roots_primitive (Nat.lcm_pos hm hn) hprim]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hαi_mem := hA.pow_natCard_pow (mem_primitiveSlice.mp hα).1 i
  have hβ_mem := (mem_primitiveSlice.mp hβ).1
  rw [hop.pow_natCard_pow hA hB hαi_mem hβ_mem j, ← pow_mul, ← pow_add]

/-- **Corollary 2.13, first double-product identity**: under the hypotheses of
Theorem 2.12 and conjugate cancellation, `(composedProduct F K op (minpoly F α) (minpoly F β)).map
(algebraMap F K)` equals
`∏ i ∈ range (gcd m n), ∏ j ∈ range (lcm m n), (X - C (op (α ^ q ^ j) (β ^ q ^ (i + j))))`. -/
theorem map_composedProduct_minpoly_eq_double_prod_left
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hval : ∀ p : ℕ, p.Prime → p ∣ m * n → m.factorization p ≠ n.factorization p)
    (hcc : SatisfiesConjugateCancellation F K A B op m n)
    {α β : K} (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n) :
    (composedProduct F K op (minpoly F α) (minpoly F β)).map (algebraMap F K) =
      ∏ i ∈ Finset.range (Nat.gcd m n), ∏ j ∈ Finset.range (Nat.lcm m n),
        (Polynomial.X -
          Polynomial.C (op (α ^ Nat.card F ^ j) (β ^ Nat.card F ^ (i + j)))) := by
  rw [composedProduct_minpoly_eq_prod_of_cc hA hB hop hm hn hval hcc hα hβ, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ map_minpoly_op_pow_right hA hB hop hm hn hval hcc hα hβ i

private lemma composedProduct_minpoly_swap
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α β : K}
    (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n) :
    composedProduct F K op (minpoly F α) (minpoly F β) =
      composedProduct F K (fun y x ↦ op x y) (minpoly F β) (minpoly F α) := by
  have hα_mem := mem_primitiveSlice.mp hα
  have hβ_mem := mem_primitiveSlice.mp hβ
  have hop' : IsDiamondProduct F K B A (fun y x ↦ op x y) :=
    isDiamondProduct_iff.mpr fun b hb a ha ↦ (isDiamondProduct_iff.mp hop) ha hb
  apply Polynomial.map_injective (algebraMap F K) (algebraMap F K).injective
  rw [map_composedProduct_minpoly hA hB hop hm hn hα_mem.1 hβ_mem.1 hα_mem.2 hβ_mem.2,
    map_composedProduct_minpoly hB hA hop' hn hm hβ_mem.1 hα_mem.1 hβ_mem.2 hα_mem.2,
    Finset.prod_comm]

/-- **Corollary 2.13, symmetric double-product identity**: under the hypotheses
of Theorem 2.12 and conjugate cancellation,
`(composedProduct F K op (minpoly F α) (minpoly F β)).map (algebraMap F K)` equals
`∏ i ∈ range (gcd m n), ∏ j ∈ range (lcm m n), (X - C (op (α ^ q ^ (i + j)) (β ^ q ^ j)))`. -/
theorem map_composedProduct_minpoly_eq_double_prod_right
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hval : ∀ p : ℕ, p.Prime → p ∣ m * n → m.factorization p ≠ n.factorization p)
    (hcc : SatisfiesConjugateCancellation F K A B op m n)
    {α β : K} (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n) :
    (composedProduct F K op (minpoly F α) (minpoly F β)).map (algebraMap F K) =
      ∏ i ∈ Finset.range (Nat.gcd m n), ∏ j ∈ Finset.range (Nat.lcm m n),
        (Polynomial.X -
          Polynomial.C (op (α ^ Nat.card F ^ (i + j)) (β ^ Nat.card F ^ j))) := by
  have hop' : IsDiamondProduct F K B A (fun y x ↦ op x y) :=
    isDiamondProduct_iff.mpr fun b hb a ha ↦ (isDiamondProduct_iff.mp hop) ha hb
  have hval' : ∀ p : ℕ, p.Prime → p ∣ n * m → n.factorization p ≠ m.factorization p := by
    intro p hp hpmn; rw [mul_comm] at hpmn; exact (hval p hp hpmn).symm
  have hcc' : SatisfiesConjugateCancellation F K B A (fun y x ↦ op x y) n m := by
    rw [satisfiesConjugateCancellation_def] at hcc ⊢
    intro k hk b hb a ha
    rw [Nat.gcd_comm] at hk
    have h := hcc k hk ha hb
    exact ⟨fun heq ↦ h.2 heq, fun heq ↦ h.1 heq⟩
  rw [composedProduct_minpoly_swap hA hB hop hm hn hα hβ,
    composedProduct_minpoly_eq_prod_of_cc hB hA hop' hn hm hval' hcc' hβ hα,
    Polynomial.map_prod, Nat.gcd_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsplit := map_minpoly_op_pow_right hB hA hop' hn hm hval' hcc' hβ hα i
  rwa [Nat.lcm_comm] at hsplit

private lemma minpoly_eq_iff_exists_frobZPow {x y : K} :
    minpoly F x = minpoly F y ↔ ∃ k : ℤ, frobZPow F K k x = y := by
  constructor
  · intro heq
    have hint_x := (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral
    have hint_y := (Algebra.IsAlgebraic.isAlgebraic (R := F) y).isIntegral
    set r := (minpoly F x).natDegree
    have hr : 0 < r := minpoly.natDegree_pos hint_x
    have hx_prim : x ∈ primitiveElements F K r :=
      (mem_primitiveElements_iff_natDegree_minpoly r x).mpr rfl
    have hy_root : y ∈ ((minpoly F x).map (algebraMap F K)).roots := by
      rw [heq, Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hint_y)),
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
    rw [roots_minpoly_of_mem_primitiveElements hr hx_prim, Multiset.mem_map] at hy_root
    rcases hy_root with ⟨k, _, hk⟩
    exact ⟨(k : ℤ), by rw [frobZPow_natCast]; exact hk⟩
  · rintro ⟨k, rfl⟩
    exact (minpoly_frobZPow k x).symm

/-- **Corollary 2.13, distinct irreducible factors criterion**:
`composedProduct F K op (minpoly F α) (minpoly F β)` has `Nat.gcd m n` distinct monic irreducible
factors over `F` iff for all `i ≠ i'` below `Nat.gcd m n`, `op α (β ^ Nat.card F ^ i)` and
`op α (β ^ Nat.card F ^ i')` have distinct minimal polynomials (equivalently are not Frobenius
conjugates over `F`). -/
theorem composedProduct_minpoly_distinct_factors_tfae
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {α β : K} (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n) :
    let _ := Classical.decEq F[X]
    let g := fun i : ℕ ↦ minpoly F (op α (β ^ Nat.card F ^ i))
    List.TFAE
      [((Finset.range (Nat.gcd m n)).image g).card = Nat.gcd m n,
       {p : F[X] | p.Monic ∧ Irreducible p ∧
          p ∣ composedProduct F K op (minpoly F α) (minpoly F β)}.ncard = Nat.gcd m n,
       ∀ i < Nat.gcd m n, ∀ i' < Nat.gcd m n, i ≠ i' → g i ≠ g i',
       ∀ i < Nat.gcd m n, ∀ i' < Nat.gcd m n, i ≠ i' →
        ∀ k : ℤ, frobZPow F K k (op α (β ^ Nat.card F ^ i)) ≠ op α (β ^ Nat.card F ^ i')] := by
  dsimp only
  let _ := Classical.decEq F[X]
  let g := fun i : ℕ ↦ minpoly F (op α (β ^ Nat.card F ^ i))
  have hset_eq : {p : F[X] | p.Monic ∧ Irreducible p ∧
        p ∣ composedProduct F K op (minpoly F α) (minpoly F β)} =
      ↑((Finset.range (Nat.gcd m n)).image g) := by
    ext p
    constructor
    · rintro ⟨hpmon, hpirr, hpdvd⟩
      obtain ⟨i, hi, rfl⟩ :=
        (irreducible_dvd_composedProduct_minpoly_iff hA hB hop hm hn hα hβ hpmon).mp
          ⟨hpirr, hpdvd⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
    · intro hp
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨i, hi, rfl⟩
      have hi' := Finset.mem_range.mp hi
      have hint :=
        (Algebra.IsAlgebraic.isAlgebraic (R := F) (op α (β ^ Nat.card F ^ i))).isIntegral
      refine ⟨minpoly.monic hint, ?_⟩
      exact (irreducible_dvd_composedProduct_minpoly_iff hA hB hop hm hn hα hβ
        (minpoly.monic hint)).mpr ⟨i, hi', rfl⟩
  tfae_have 1 ↔ 2 := by
    rw [hset_eq, Set.ncard_coe_finset]
  tfae_have 1 ↔ 3 := by
    have hcard : ((Finset.range (Nat.gcd m n)).image g).card = (Finset.range (Nat.gcd m n)).card ↔
        Set.InjOn g ↑(Finset.range (Nat.gcd m n)) := Finset.card_image_iff
    rw [Finset.card_range] at hcard
    rw [hcard]
    simp only [Set.InjOn, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro hinj i hi i' hi' hne heq
      exact hne (hinj hi hi' heq)
    · intro hne i hi i' hi' heq
      by_contra h
      exact hne i hi i' hi' h heq
  tfae_have 3 ↔ 4 := by
    refine forall_congr' fun i ↦ imp_congr_right fun _ ↦
      forall_congr' fun i' ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    dsimp [g]
    rw [minpoly_eq_iff_exists_frobZPow]
    push Not
    rfl
  tfae_finish

/-- **Corollary 2.13**: combined statement under `m.factorization p ≠
n.factorization p` for `p ∣ m * n` and conjugate cancellation, packaging the irreducible
factorization over `F`, both double-product splittings over `K`, both minimal-polynomial
splittings, and the distinct-irreducible-factors criterion. -/
theorem cor213_factorization
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hval : ∀ p : ℕ, p.Prime → p ∣ m * n → m.factorization p ≠ n.factorization p)
    (hcc : SatisfiesConjugateCancellation F K A B op m n)
    {α β : K} (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n) :
    composedProduct F K op (minpoly F α) (minpoly F β) =
        ∏ i ∈ Finset.range (Nat.gcd m n), minpoly F (op α (β ^ Nat.card F ^ i)) ∧
      (composedProduct F K op (minpoly F α) (minpoly F β)).map (algebraMap F K) =
        ∏ i ∈ Finset.range (Nat.gcd m n), ∏ j ∈ Finset.range (Nat.lcm m n),
          (Polynomial.X -
            Polynomial.C (op (α ^ Nat.card F ^ j) (β ^ Nat.card F ^ (i + j)))) ∧
      (composedProduct F K op (minpoly F α) (minpoly F β)).map (algebraMap F K) =
        ∏ i ∈ Finset.range (Nat.gcd m n), ∏ j ∈ Finset.range (Nat.lcm m n),
          (Polynomial.X -
            Polynomial.C (op (α ^ Nat.card F ^ (i + j)) (β ^ Nat.card F ^ j))) ∧
      (∀ i : ℕ, (minpoly F (op α (β ^ Nat.card F ^ i))).map (algebraMap F K) =
        ∏ j ∈ Finset.range (Nat.lcm m n),
          (Polynomial.X -
            Polynomial.C (op (α ^ Nat.card F ^ j) (β ^ Nat.card F ^ (i + j))))) ∧
      (∀ i : ℕ, (minpoly F (op (α ^ Nat.card F ^ i) β)).map (algebraMap F K) =
        ∏ j ∈ Finset.range (Nat.lcm m n),
          (Polynomial.X -
            Polynomial.C (op (α ^ Nat.card F ^ (i + j)) (β ^ Nat.card F ^ j)))) ∧
      ({p : F[X] | p.Monic ∧ Irreducible p ∧
          p ∣ composedProduct F K op (minpoly F α) (minpoly F β)}.ncard = Nat.gcd m n ↔
        ∀ i < Nat.gcd m n, ∀ i' < Nat.gcd m n, i ≠ i' →
          ∀ k : ℤ, frobZPow F K k (op α (β ^ Nat.card F ^ i)) ≠
            op α (β ^ Nat.card F ^ i')) :=
  ⟨composedProduct_minpoly_eq_prod_of_cc hA hB hop hm hn hval hcc hα hβ,
    map_composedProduct_minpoly_eq_double_prod_left hA hB hop hm hn hval hcc hα hβ,
    map_composedProduct_minpoly_eq_double_prod_right hA hB hop hm hn hval hcc hα hβ,
    map_minpoly_op_pow_right hA hB hop hm hn hval hcc hα hβ,
    map_minpoly_op_pow_left hA hB hop hm hn hval hcc hα hβ,
    (composedProduct_minpoly_distinct_factors_tfae hA hB hop hm hn hα hβ).out 2 4⟩

end BrawleyCarlitzGcd

section ErrataConfirmation

/-- **Source discrepancies confirmation for `conjugate-cancellation.tex:454`**: for every `i : ℕ`,
`minpoly F (op α (β ^ Nat.card F ^ i))` is irreducible over `F`, so it has only `1` monic
irreducible factor over `F` (rather than `Nat.gcd m n` distinct irreducible factors when
`1 < Nat.gcd m n`). -/
theorem minpoly_op_irreducible_and_unique_factor
    {F K : Type*} [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    (op : K → K → K) (α β : K) (i : ℕ) :
    Irreducible (minpoly F (op α (β ^ Nat.card F ^ i))) ∧
      {p : F[X] | p.Monic ∧ Irreducible p ∧
        p ∣ minpoly F (op α (β ^ Nat.card F ^ i))}.ncard = 1 := by
  set f := minpoly F (op α (β ^ Nat.card F ^ i))
  have hint := (Algebra.IsAlgebraic.isAlgebraic (R := F) (op α (β ^ Nat.card F ^ i))).isIntegral
  have hf_mon := minpoly.monic hint
  have hf_irr := minpoly.irreducible hint
  refine ⟨hf_irr, ?_⟩
  have hset : {p : F[X] | p.Monic ∧ Irreducible p ∧ p ∣ f} = {f} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hpmon, hpirr, hpdvd⟩
      exact Polynomial.eq_of_monic_of_associated hpmon hf_mon (hpirr.associated_of_dvd hf_irr hpdvd)
    · rintro rfl
      exact ⟨hf_mon, hf_irr, dvd_rfl⟩
  rw [hset, Set.ncard_singleton]

end ErrataConfirmation

end Papers.arxiv_2402_14613
