module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcolm Hoong Wai Chen, "Elementary
   characterization of the Galois groups of $x^{12}+ax^6+b$", arXiv:2410.00870,
   https://arxiv.org/abs/2410.00870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00870.TransitiveGroups12
public import Papers.arxiv_2410_00870.SexticCavallo
public import Papers.arxiv_2410_00870.DodecicGalois
public import Papers.arxiv_2410_00870.ResolventPolys
public import PaperLib.FieldTheory.GaloisGroups.SimpleResolvent.SoicherTheorem
public import PaperLib.FieldTheory.GaloisGroups.CompositionNorm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Distinguishing `12T12` and `12T13` and Rational Resolvent Preliminaries

This module formalizes the rational-coefficient multivariable resolvent and polynomial-composition
preliminaries over `ℚ[X]`, proves the mutual exclusion of the rational square conditions
`-3b ∈ ℚ²` and `3b(4b - a²) ∈ ℚ²` for an irreducible dodecic trinomial `f(x) = x¹² + a x⁶ + b`,
establishes all four cases (and equivalences) distinguishing the degree-`12` Galois groups `12T12`
and `12T13` when `(G₄, G₆) = (4T3, 6T3)`, and records the `2`-set orbit-size distinction and
explicit resolvent reducibility corollaries.

## Main declarations

- `soicher_simple_resolvent_rat`: rational specialization of Soicher's multiplicity-one linear
  resolvent orbit and Galois group theorem.
- `capelli_composition_rat`: rational specialization of the Schinzel--Capelli composition
  irreducibility criterion and polynomial extension norm prime-power factorization transfer.
- `not_isSquare_neg_three_b_and_three_b_mul`: mutual exclusion of `IsSquare (-3 * b)` and
  `IsSquare (3 * b * (4 * b - a ^ 2))` when `dodecicTrinomial a b` is irreducible.
- `hasPermGaloisGroup_dodecicTrinomial_12T12_of_4T3_6T3_reducible`,
  `hasPermGaloisGroup_dodecicTrinomial_12T12_of_4T3_6T3_reducible_iff`,
  `hasPermGaloisGroup_dodecicTrinomial_12T13_of_4T3_6T3_reducible`,
  `hasPermGaloisGroup_dodecicTrinomial_12T13_of_4T3_6T3_reducible_iff`,
  `hasPermGaloisGroup_dodecicTrinomial_12T12_of_4T3_6T3_isCube`,
  `hasPermGaloisGroup_dodecicTrinomial_12T12_of_4T3_6T3_isCube_iff`,
  `hasPermGaloisGroup_dodecicTrinomial_12T13_of_4T3_6T3_isCube`,
  `hasPermGaloisGroup_dodecicTrinomial_12T13_of_4T3_6T3_isCube_iff`: complete distinction between
  `group12T12` and `group12T13` when `(G₄, G₆) = (4T3, 6T3)`.
- `twoSetOrbitSizes12_group12T12_ne_group12T13`,
  `not_irreducible_resolventDegree24_of_cube_neg_three_sq`,
  `not_irreducible_resolventSexticCubePairProdFactor2_of_param`,
  `exists_rat_param_of_cube_and_isSquare_neg_three_b`,
  `exists_rat_param_of_cube_and_isSquare_three_b_mul`: `2`-set orbit-size non-equality, rational
  parametrizations under `b = β³`, and reducibility of the auxiliary degree-`24` and degree-`6`
  resolvent factors.

## Source correspondence

Corresponds to `dodecics-v2.tex` (`arXiv:2410.00870v3`),
Section `\label{prelim}` (`\label{soicher}`, lines 66–102) and
Subsection `\label{G12b}` (`\label{dodecic2}`, lines 402–464).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_00870

open Polynomial Equiv Equiv.Perm MulAction
open scoped IntermediateField

/-! ### 1. Rational-coefficient specializations of resolvent and composition preliminaries -/

section RationalPreliminaries

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- Local `Splits` fact for `f.SplittingField` over `ℚ`, kept local to avoid global `Gal.galAction`
instance diamonds. -/
local instance instFactSplitsSplittingFieldRat (f : ℚ[X]) :
    Fact ((f.map (algebraMap ℚ f.SplittingField)).Splits) :=
  ⟨SplittingField.splits f⟩

/-- Over `ℚ`, for an irreducible polynomial `f : ℚ[X]` of degree `n`, a root numbering
`e : f.rootSet f.SplittingField ≃ Fin n`, and an invariant `Φ : MvPolynomial (Fin n) ℚ`, the
resolvent `f.galoisResolvent Φ` splits over `f.SplittingField` into linear coset factors across
`Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ`, the orbit map
`Polynomial.galoisResolventSimpleFactorOrbit` from multiplicity-one monic irreducible factors
`q : f.GaloisResolventSimpleFactor Φ` to Galois orbits on cosets is injective (and bijective when
`f.galoisResolvent Φ` is separable), each orbit equals the cosets evaluating to roots of `q` (and
is the unique orbit containing one), each factor has degree equal to its orbit cardinality, and `q`
realizes the permutation action image on its orbit as its permutation Galois group. -/
theorem soicher_simple_resolvent_rat {f : ℚ[X]} {n : ℕ} (hf : Irreducible f)
    (hdeg : f.natDegree = n) (e : f.rootSet f.SplittingField ≃ Fin n)
    (Φ : MvPolynomial (Fin n) ℚ) :
    (f.galoisResolvent Φ).map (algebraMap ℚ f.SplittingField) =
        (∏ c : Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ,
          (X - C (f.galoisResolventCosetVal e Φ c))) ∧
      Function.Injective (f.galoisResolventSimpleFactorOrbit hf.separable hdeg e Φ) ∧
      ((f.galoisResolvent Φ).Separable →
        Function.Bijective (f.galoisResolventSimpleFactorOrbit hf.separable hdeg e Φ)) ∧
      ∀ q : f.GaloisResolventSimpleFactor Φ,
        MulAction.orbitRel.Quotient.orbit
            (f.galoisResolventSimpleFactorOrbit hf.separable hdeg e Φ q) =
          {c | aeval (f.galoisResolventCosetVal e Φ c) (q : ℚ[X]) = 0} ∧
        (∀ ω : MulAction.orbitRel.Quotient
            ((Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom)
            (Perm (Fin n) ⧸ MvPolynomial.renameStabilizer Φ),
          (∃ c ∈ MulAction.orbitRel.Quotient.orbit ω,
              aeval (f.galoisResolventCosetVal e Φ c) (q : ℚ[X]) = 0) ↔
            ω = f.galoisResolventSimpleFactorOrbit hf.separable hdeg e Φ q) ∧
        Nat.card (MulAction.orbitRel.Quotient.orbit
            (f.galoisResolventSimpleFactorOrbit hf.separable hdeg e Φ q)) =
          (q : ℚ[X]).natDegree ∧
        ∀ {m : ℕ} (eqvFin : MulAction.orbitRel.Quotient.orbit
            (f.galoisResolventSimpleFactorOrbit hf.separable hdeg e Φ q) ≃ Fin m),
          (q : ℚ[X]).HasPermGaloisGroup
            ((MulAction.toPermHom
              ((Gal.galActionHom f f.SplittingField).range.map e.permCongrHom.toMonoidHom)
              (MulAction.orbitRel.Quotient.orbit
                (f.galoisResolventSimpleFactorOrbit hf.separable hdeg e Φ q))).range.map
              eqvFin.permCongrHom.toMonoidHom) := by
  have : IsGalois ℚ f.SplittingField := IsGalois.of_separable_splitting_field hf.separable
  exact ⟨Polynomial.map_galoisResolvent_eq_prod hf.separable hdeg e Φ,
    Polynomial.galoisResolventSimpleFactorOrbit_injective hf.separable hdeg e Φ,
    Polynomial.galoisResolventSimpleFactorOrbit_bijective_of_separable hf.separable hdeg e Φ,
    fun q ↦
      ⟨Polynomial.orbit_galoisResolventSimpleFactorOrbit_eq hf.separable hdeg e Φ q,
       Polynomial.eq_galoisResolventSimpleFactorOrbit_iff hf.separable hdeg e Φ q,
       Polynomial.natCard_orbit_galoisResolventSimpleFactor hf.separable hdeg e Φ q,
       fun eqvFin ↦
         Polynomial.hasPermGaloisGroup_galoisResolventSimpleFactor hf.separable hdeg e Φ q eqvFin⟩⟩

/-- Over `ℚ`, for an irreducible polynomial `f : ℚ[X]`, a simple root extension `K = ℚ⟮α⟯` with
`aeval α f = 0`, and any `g : ℚ[X]`, `f.comp g` is irreducible over `ℚ` if and only if
`g.map (algebraMap ℚ K) - C α` is irreducible over `K`; moreover, any prime-power factorization of
`g.map (algebraMap ℚ K) - C α` into distinct monic irreducible factors `u i : K[X]` with positive
exponents `e i` transfers via `Polynomial.algNorm ℚ` to a factorization of `f.comp g` into distinct
monic irreducible factors in `ℚ[X]`. -/
theorem capelli_composition_rat {K : Type*} [Field K] [Algebra ℚ K] {f : ℚ[X]}
    (hf : Irreducible f) {α : K} (hα : aeval α f = 0) (hadj : ℚ⟮α⟯ = ⊤) (g : ℚ[X]) :
    (Irreducible (f.comp g) ↔ Irreducible (g.map (algebraMap ℚ K) - C α)) ∧
      ∀ {k : ℕ} {c₁ : K} {u : Fin k → K[X]} {e : Fin k → ℕ},
        g.map (algebraMap ℚ K) - C α = C c₁ * ∏ i : Fin k, u i ^ e i →
        Function.Injective u →
        (∀ i, (u i).Monic ∧ Irreducible (u i)) →
        (∀ i, 0 < e i) →
        (∀ i, ((u i).algNorm ℚ).Monic ∧ Irreducible ((u i).algNorm ℚ)) ∧
          Function.Injective (fun i ↦ (u i).algNorm ℚ) ∧
          f.comp g = C (f.leadingCoeff * Algebra.norm ℚ c₁) *
            ∏ i : Fin k, (u i).algNorm ℚ ^ e i := by
  have hFact : Fact (Irreducible f) := ⟨hf⟩
  let φ : AdjoinRoot f →ₐ[ℚ] K := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ K) α hα
  have hsurj : Function.Surjective φ := fun y ↦ by
    have hle : ℚ⟮α⟯ ≤ φ.fieldRange := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨AdjoinRoot.root f, AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ K) α hα⟩
    exact hle (hadj ▸ IntermediateField.mem_top)
  have hfd_adj : FiniteDimensional ℚ (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  have : FiniteDimensional ℚ K := Module.Finite.of_surjective φ.toLinearMap hsurj
  exact ⟨Polynomial.irreducible_comp_iff_irreducible_map_sub_C hf hα hadj,
    fun hfac hinj hu he ↦
      Polynomial.comp_eq_C_mul_prod_algNorm_pow hf hα hadj hfac hinj hu he⟩

end RationalPreliminaries

/-! ### 2. Mutual exclusion of `-3b ∈ ℚ²` and `3b(4b - a²) ∈ ℚ²` -/

/-- When `dodecicTrinomial a b` is irreducible over `ℚ`, `-3b` and `3b(4b - a²)` cannot both be
squares in `ℚ`. -/
theorem not_isSquare_neg_three_b_and_three_b_mul {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    ¬ (IsSquare (-3 * b) ∧ IsSquare (3 * b * (4 * b - a ^ 2))) := by
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  obtain ⟨hb, -, -⟩ := ne_zero_of_irreducible_dodecic hirr
  have h3b : 3 * b ≠ 0 := mul_ne_zero (by norm_num) hb
  have hprod : (-3 * b) * (3 * b * (4 * b - a ^ 2)) = (u * v) ^ 2 := by
    rw [hu, hv]
    ring
  apply not_isSquare_disc_quad_of_irreducible_dodecic hirr
  refine ⟨u * v / (3 * b), ?_⟩
  field_simp [h3b]
  linear_combination hprod

/-! ### 3. Distinguishing `12T12` and `12T13` when `(G₄, G₆) = (4T3, 6T3)` -/

private lemma not_conj_group12T12_group12T13 :
    ¬ ∃ τ : Perm (Fin 12), group12T12.map (MulAut.conj τ).toMonoidHom = group12T13 :=
  List.pairwise_iff_getElem.mp pairwise_not_conj_canonicalDegree12Groups
    4 5 (by decide) (by decide) (by decide)

private lemma not_hasPermGaloisGroup_12T12_and_12T13 {f : ℚ[X]}
    (h12 : f.HasPermGaloisGroup group12T12) (h13 : f.HasPermGaloisGroup group12T13) :
    False :=
  not_conj_group12T12_group12T13 (h12.exists_map_conj_eq h13)

private lemma not_P1_and_not_P2_of_4T3_6T3 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3) :
    ¬ (IsSquare (cavalloDiscr a b) ∨ ∃ sb : ℚ, sb ^ 2 = b ∧
        (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) ∧
      ¬ (IsSquare b ∨ IsSquare (b * (a ^ 2 - 4 * b))) ∧
      (IsCube b ∨ ¬ Irreducible (cavalloCubic a b)) := by
  obtain ⟨hnb, hnbd⟩ :=
    (hasPermGaloisGroup_quarticBiquad_4T3_iff (irreducible_quarticBiquad_of_dodecic hirr)).mp h4
  obtain ⟨hncav, hm3_or⟩ :=
    (hasPermGaloisGroup_sexticTrinomial_6T3_iff (irreducible_sexticTrinomial_of_dodecic hirr)).mp h6
  refine ⟨?_, not_or.mpr ⟨hnb, hnbd⟩, hm3_or⟩
  rintro (hc | ⟨sb, hsb, -⟩)
  · exact hncav hc
  · exact hnb ⟨sb, by linear_combination -hsb⟩

private lemma isSquare_disj_of_4T3_6T3_of_natCard_gal_eq_24 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3)
    (hcard24 : Nat.card (dodecicTrinomial a b).Gal = 24) :
    IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2)) := by
  obtain ⟨hnP₁, hnP₂, hm3_or⟩ := not_P1_and_not_P2_of_4T3_6T3 hirr h4 h6
  obtain ⟨H, hH_gal, -, -, -, -, -, -, -, -, -, -, -, m2, m3, -, -, hm2_2, -, -,
    hm3_one, -, hH_card⟩ := dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm3_eq : m3 = 1 := hm3_one hm3_or
  have hH24 : Nat.card H = 24 := hH_gal.natCard_gal.symm.trans hcard24
  rw [hm3_eq, mul_one, hH24] at hH_card
  have hm2_eq : m2 = 2 := by omega
  have hdisj := (hm2_2.mp hm2_eq).2
  exact (hdisj.resolve_left hnP₁).resolve_left hnP₂

private lemma wreath_data_of_4T3_6T3_and_sq_disj {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3)
    (hP₃ : IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2))) :
    ∃ H : Subgroup (Perm (Fin 12)),
      (dodecicTrinomial a b).HasPermGaloisGroup H ∧
      H ≤ wreathGroup12 ∧
      Nat.card H = 24 ∧
      (IsSquare (-3 * b) →
        ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → (u₀ + u₁).val % 2 = k.toNat) ∧
      (IsSquare (3 * b * (4 * b - a ^ 2)) →
        ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → (u₀ + u₁).val % 2 = (xor s k).toNat) ∧
      (IsCube b → ∃ r : ZMod 6, r.val % 2 = 0 ∧ ∀ k s u₀ u₁,
        wreathPerm12 k s u₀ u₁ ∈ H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom →
          (u₀ + u₁).val % 3 = 0) ∧
      (¬ Irreducible (cavalloCubic a b) → ∃ r : ZMod 6, r.val % 2 = 0 ∧ ∀ k s u₀ u₁,
        wreathPerm12 k s u₀ u₁ ∈ H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom →
          (u₀ - u₁).val % 3 = 0) := by
  obtain ⟨hnP₁, -, hm3_or⟩ := not_P1_and_not_P2_of_4T3_6T3 hirr h4 h6
  obtain ⟨H, hH_gal, hH_le, -, -, -, -, hm3b, h3bd, -, -, hcube, hred, m2, m3, -, -, hm2_2,
    -, -, hm3_one, -, hH_card⟩ := dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 hirr
  have hm2_eq : m2 = 2 := hm2_2.mpr ⟨fun ⟨hp1, _⟩ ↦ hnP₁ hp1, Or.inr (Or.inr hP₃)⟩
  have hm3_eq : m3 = 1 := hm3_one hm3_or
  refine ⟨H, hH_gal, hH_le, by rw [hH_card, hm2_eq, hm3_eq], hm3b.mp, h3bd.mp, hcube, hred⟩

/-- When `dodecicTrinomial a b` is irreducible with `(G₄, G₆) = (4T3, 6T3)`, `cavalloCubic a b` is
reducible, and `3b(4b - a²)` is a rational square, `dodecicTrinomial a b` has permutation Galois
group `group12T12`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T12_of_4T3_6T3_reducible {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3)
    (hred : ¬ Irreducible (cavalloCubic a b))
    (hsq : IsSquare (3 * b * (4 * b - a ^ 2))) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T12 := by
  obtain ⟨H, hH_gal, hH_le, hH_card, -, h3bd, -, hred_r⟩ :=
    wreath_data_of_4T3_6T3_and_sq_disj hirr h4 h6 (Or.inr hsq)
  obtain ⟨r, hr_even, hr_mod3⟩ := hred_r hred
  obtain ⟨hH'_le, hH'_card, hH'_sum2, -, -, -⟩ := conj_wreathPerm12_even_left r hr_even hH_le
  set H' := H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom
  have hmod2 : ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H' → (u₀ + u₁).val % 2 = (xor s k).toNat :=
    (hH'_sum2 fun k s ↦ (xor s k).toNat).mpr (h3bd hsq)
  have hle_alt : H' ≤ group12T12Alt := by
    intro σ hσ
    obtain ⟨k, s, u₀, u₁, rfl⟩ := hH'_le hσ
    exact mem_group12T12Alt_iff.mpr ⟨k, s, u₀, u₁, ⟨hr_mod3 k s u₀ u₁ hσ, hmod2 k s u₀ u₁ hσ⟩, rfl⟩
  have hH'_eq : H' = group12T12Alt :=
    Subgroup.eq_of_le_of_card_ge hle_alt (by rw [hH'_card, hH_card, natCard_group12T12Alt])
  have hgal_alt : (dodecicTrinomial a b).HasPermGaloisGroup group12T12Alt := by
    rw [← hH'_eq]
    exact (Polynomial.hasPermGaloisGroup_map_conj_iff _).mpr hH_gal
  obtain ⟨τ, hτ⟩ := exists_map_conj_group12T12_group12T12Alt
  rw [← hτ] at hgal_alt
  exact (Polynomial.hasPermGaloisGroup_map_conj_iff τ).mp hgal_alt

/-- When `dodecicTrinomial a b` is irreducible with `(G₄, G₆) = (4T3, 6T3)`, `cavalloCubic a b` is
reducible, and `-3b` is a rational square, `dodecicTrinomial a b` has permutation Galois group
`group12T13`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T13_of_4T3_6T3_reducible {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3)
    (hred : ¬ Irreducible (cavalloCubic a b))
    (hsq : IsSquare (-3 * b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T13 := by
  obtain ⟨H, hH_gal, hH_le, hH_card, hm3b, -, -, hred_r⟩ :=
    wreath_data_of_4T3_6T3_and_sq_disj hirr h4 h6 (Or.inl hsq)
  obtain ⟨r, hr_even, hr_mod3⟩ := hred_r hred
  obtain ⟨hH'_le, hH'_card, hH'_sum2, -, -, -⟩ := conj_wreathPerm12_even_left r hr_even hH_le
  set H' := H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom
  have hmod2 : ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H' → (u₀ + u₁).val % 2 = k.toNat :=
    (hH'_sum2 fun k _ ↦ k.toNat).mpr (hm3b hsq)
  have hle_alt : H' ≤ group12T13Alt := by
    intro σ hσ
    obtain ⟨k, s, u₀, u₁, rfl⟩ := hH'_le hσ
    exact mem_group12T13Alt_iff.mpr ⟨k, s, u₀, u₁, ⟨hr_mod3 k s u₀ u₁ hσ, hmod2 k s u₀ u₁ hσ⟩, rfl⟩
  have hH'_eq : H' = group12T13Alt :=
    Subgroup.eq_of_le_of_card_ge hle_alt (by rw [hH'_card, hH_card, natCard_group12T13Alt])
  have hgal_alt : (dodecicTrinomial a b).HasPermGaloisGroup group12T13Alt := by
    rw [← hH'_eq]
    exact (Polynomial.hasPermGaloisGroup_map_conj_iff _).mpr hH_gal
  obtain ⟨τ, hτ⟩ := exists_map_conj_group12T13_group12T13Alt
  rw [← hτ] at hgal_alt
  exact (Polynomial.hasPermGaloisGroup_map_conj_iff τ).mp hgal_alt

/-- When `dodecicTrinomial a b` is irreducible with `(G₄, G₆) = (4T3, 6T3)`, `b` is a rational
cube, and `-3b` is a rational square, `dodecicTrinomial a b` has permutation Galois group
`group12T12`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T12_of_4T3_6T3_isCube {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3)
    (hcube : IsCube b)
    (hsq : IsSquare (-3 * b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T12 := by
  obtain ⟨H, hH_gal, hH_le, hH_card, hm3b, -, hcube_r, -⟩ :=
    wreath_data_of_4T3_6T3_and_sq_disj hirr h4 h6 (Or.inl hsq)
  obtain ⟨r, hr_even, hr_mod3⟩ := hcube_r hcube
  obtain ⟨hH'_le, hH'_card, hH'_sum2, -, -, -⟩ := conj_wreathPerm12_even_left r hr_even hH_le
  set H' := H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom
  have hmod2 : ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H' → (u₀ + u₁).val % 2 = k.toNat :=
    (hH'_sum2 fun k _ ↦ k.toNat).mpr (hm3b hsq)
  have hle_t12 : H' ≤ group12T12 := by
    intro σ hσ
    obtain ⟨k, s, u₀, u₁, rfl⟩ := hH'_le hσ
    exact mem_group12T12_iff.mpr ⟨k, s, u₀, u₁, ⟨hr_mod3 k s u₀ u₁ hσ, hmod2 k s u₀ u₁ hσ⟩, rfl⟩
  have hH'_eq : H' = group12T12 :=
    Subgroup.eq_of_le_of_card_ge hle_t12 (by rw [hH'_card, hH_card, natCard_group12T12])
  rw [← hH'_eq]
  exact (Polynomial.hasPermGaloisGroup_map_conj_iff _).mpr hH_gal

/-- When `dodecicTrinomial a b` is irreducible with `(G₄, G₆) = (4T3, 6T3)`, `b` is a rational
cube, and `3b(4b - a²)` is a rational square, `dodecicTrinomial a b` has permutation Galois group
`group12T13`. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T13_of_4T3_6T3_isCube {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3)
    (hcube : IsCube b)
    (hsq : IsSquare (3 * b * (4 * b - a ^ 2))) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T13 := by
  obtain ⟨H, hH_gal, hH_le, hH_card, -, h3bd, hcube_r, -⟩ :=
    wreath_data_of_4T3_6T3_and_sq_disj hirr h4 h6 (Or.inr hsq)
  obtain ⟨r, hr_even, hr_mod3⟩ := hcube_r hcube
  obtain ⟨hH'_le, hH'_card, hH'_sum2, -, -, -⟩ := conj_wreathPerm12_even_left r hr_even hH_le
  set H' := H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom
  have hmod2 : ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H' → (u₀ + u₁).val % 2 = (xor s k).toNat :=
    (hH'_sum2 fun k s ↦ (xor s k).toNat).mpr (h3bd hsq)
  have hle_t13 : H' ≤ group12T13 := by
    intro σ hσ
    obtain ⟨k, s, u₀, u₁, rfl⟩ := hH'_le hσ
    exact mem_group12T13_iff.mpr ⟨k, s, u₀, u₁, ⟨hr_mod3 k s u₀ u₁ hσ, hmod2 k s u₀ u₁ hσ⟩, rfl⟩
  have hH'_eq : H' = group12T13 :=
    Subgroup.eq_of_le_of_card_ge hle_t13 (by rw [hH'_card, hH_card, natCard_group12T13])
  rw [← hH'_eq]
  exact (Polynomial.hasPermGaloisGroup_map_conj_iff _).mpr hH_gal

/-- Equivalence characterization for `group12T12` in the reducible Cavallo-cubic branch of
`(G₄, G₆) = (4T3, 6T3)`: `dodecicTrinomial a b` has permutation Galois group `group12T12` if and
only if `3b(4b - a²)` is a rational square. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T12_of_4T3_6T3_reducible_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3)
    (hred : ¬ Irreducible (cavalloCubic a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T12 ↔
      IsSquare (3 * b * (4 * b - a ^ 2)) := by
  refine ⟨fun h12 ↦ ?_,
    hasPermGaloisGroup_dodecicTrinomial_12T12_of_4T3_6T3_reducible hirr h4 h6 hred⟩
  rcases isSquare_disj_of_4T3_6T3_of_natCard_gal_eq_24 hirr h4 h6
      (h12.natCard_gal.trans natCard_group12T12) with hsq1 | hsq2
  · exact False.elim (not_hasPermGaloisGroup_12T12_and_12T13 h12
      (hasPermGaloisGroup_dodecicTrinomial_12T13_of_4T3_6T3_reducible hirr h4 h6 hred hsq1))
  · exact hsq2

/-- Equivalence characterization for `group12T13` in the reducible Cavallo-cubic branch of
`(G₄, G₆) = (4T3, 6T3)`: `dodecicTrinomial a b` has permutation Galois group `group12T13` if and
only if `-3b` is a rational square. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T13_of_4T3_6T3_reducible_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3)
    (hred : ¬ Irreducible (cavalloCubic a b)) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T13 ↔
      IsSquare (-3 * b) := by
  refine ⟨fun h13 ↦ ?_,
    hasPermGaloisGroup_dodecicTrinomial_12T13_of_4T3_6T3_reducible hirr h4 h6 hred⟩
  rcases isSquare_disj_of_4T3_6T3_of_natCard_gal_eq_24 hirr h4 h6
      (h13.natCard_gal.trans natCard_group12T13) with hsq1 | hsq2
  · exact hsq1
  · exact False.elim (not_hasPermGaloisGroup_12T12_and_12T13
      (hasPermGaloisGroup_dodecicTrinomial_12T12_of_4T3_6T3_reducible hirr h4 h6 hred hsq2) h13)

/-- Equivalence characterization for `group12T12` in the rational-cube branch of
`(G₄, G₆) = (4T3, 6T3)`: `dodecicTrinomial a b` has permutation Galois group `group12T12` if and
only if `-3b` is a rational square. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T12_of_4T3_6T3_isCube_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3)
    (hcube : IsCube b) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T12 ↔
      IsSquare (-3 * b) := by
  refine ⟨fun h12 ↦ ?_,
    hasPermGaloisGroup_dodecicTrinomial_12T12_of_4T3_6T3_isCube hirr h4 h6 hcube⟩
  rcases isSquare_disj_of_4T3_6T3_of_natCard_gal_eq_24 hirr h4 h6
      (h12.natCard_gal.trans natCard_group12T12) with hsq1 | hsq2
  · exact hsq1
  · exact False.elim (not_hasPermGaloisGroup_12T12_and_12T13 h12
      (hasPermGaloisGroup_dodecicTrinomial_12T13_of_4T3_6T3_isCube hirr h4 h6 hcube hsq2))

/-- Equivalence characterization for `group12T13` in the rational-cube branch of
`(G₄, G₆) = (4T3, 6T3)`: `dodecicTrinomial a b` has permutation Galois group `group12T13` if and
only if `3b(4b - a²)` is a rational square. -/
theorem hasPermGaloisGroup_dodecicTrinomial_12T13_of_4T3_6T3_isCube_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b))
    (h4 : (quarticBiquad a b).HasPermGaloisGroup group4T3)
    (h6 : (sexticTrinomial a b).HasPermGaloisGroup group6T3)
    (hcube : IsCube b) :
    (dodecicTrinomial a b).HasPermGaloisGroup group12T13 ↔
      IsSquare (3 * b * (4 * b - a ^ 2)) := by
  refine ⟨fun h13 ↦ ?_,
    hasPermGaloisGroup_dodecicTrinomial_12T13_of_4T3_6T3_isCube hirr h4 h6 hcube⟩
  rcases isSquare_disj_of_4T3_6T3_of_natCard_gal_eq_24 hirr h4 h6
      (h13.natCard_gal.trans natCard_group12T13) with hsq1 | hsq2
  · exact False.elim (not_hasPermGaloisGroup_12T12_and_12T13
      (hasPermGaloisGroup_dodecicTrinomial_12T12_of_4T3_6T3_isCube hirr h4 h6 hcube hsq1) h13)
  · exact hsq2

/-! ### 4. Resolvent reducibility and `2`-set orbit distinction corollaries -/

/-- The `24`-element subgroups `group12T12` and `group12T13` have distinct multisets of orbit sizes
on `2`-element subsets of `Fin 12` (`{6, 12, 12, 12, 12, 12}` vs `{6, 12, 12, 12, 24}`). -/
theorem twoSetOrbitSizes12_group12T12_ne_group12T13 :
    twoSetOrbitSizes12 group12T12 ≠ twoSetOrbitSizes12 group12T13 := by
  rw [twoSetOrbitSizes12_group12T12, twoSetOrbitSizes12_group12T13]
  decide

/-- For every `a q : ℚ`, the degree-`24` pair-sum resolvent factor
`resolventDegree24 a (-27 * q ^ 6) (-3 * q ^ 2)` is reducible over `ℚ`. -/
theorem not_irreducible_resolventDegree24_of_cube_neg_three_sq (a q : ℚ) :
    ¬ Irreducible (resolventDegree24 a (-27 * q ^ 6) (-3 * q ^ 2)) := by
  rw [show (-27 * q ^ 6 : ℚ) = (-3 * q ^ 2) ^ 3 by ring,
    resolventDegree24_eq_mul_of_cube_neg_three_sq]
  intro hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · have hd := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_resolventDegree12Factor] at hd
    omega
  · have hd := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_resolventDegree12Factor] at hd
    omega

/-- For every `u q : ℚ`, the sextic pair-product resolvent factor
`resolventSexticCubePairProdFactor2` under the rational parametrization
`a = u ^ 3 / (4 - 3 * q ^ 2)`, `β = u ^ 2 / (4 - 3 * q ^ 2)`, `b = β ^ 3` is reducible over `ℚ`. -/
theorem not_irreducible_resolventSexticCubePairProdFactor2_of_param (u q : ℚ) :
    ¬ Irreducible (resolventSexticCubePairProdFactor2
        (u ^ 3 / (4 - 3 * q ^ 2)) ((u ^ 2 / (4 - 3 * q ^ 2)) ^ 3)
        (u ^ 2 / (4 - 3 * q ^ 2))) := by
  rw [resolventSexticCubePairProdFactor2_eq_mul u q]
  intro hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · have hd := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_resolventCubicSplitFactor] at hd
    omega
  · have hd := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_resolventCubicSplitFactor] at hd
    omega

/-- If `b ≠ 0`, `β ^ 3 = b`, and `-3b` is a rational square, then `β = -3 * q ^ 2` and
`b = -27 * q ^ 6` for some `q : ℚ`, and consequently `resolventDegree24 a b β` is reducible over
`ℚ`. -/
theorem exists_rat_param_of_cube_and_isSquare_neg_three_b (a : ℚ) {b β : ℚ}
    (hb : b ≠ 0) (hβ : β ^ 3 = b) (hsq : IsSquare (-3 * b)) :
    (∃ q : ℚ, β = -3 * q ^ 2 ∧ b = -27 * q ^ 6) ∧
      ¬ Irreducible (resolventDegree24 a b β) := by
  have hβ_ne : β ≠ 0 := fun h0 ↦ hb (by rw [← hβ, h0]; norm_num)
  obtain ⟨c, hc⟩ := hsq
  let q : ℚ := c / (3 * β)
  have hβ_eq : β = -3 * q ^ 2 := by
    dsimp [q]
    field_simp [hβ_ne]
    linear_combination 3 * hβ - hc
  have hb_eq : b = -27 * q ^ 6 := by
    rw [← hβ, hβ_eq]
    ring
  refine ⟨⟨q, hβ_eq, hb_eq⟩, ?_⟩
  rw [hb_eq, hβ_eq]
  exact not_irreducible_resolventDegree24_of_cube_neg_three_sq a q

/-- If `b ≠ 0`, `β ^ 3 = b`, and `3b(4b - a²)` is a rational square, then there exist `u q : ℚ`
with `a = u ^ 3 / (4 - 3 * q ^ 2)`, `β = u ^ 2 / (4 - 3 * q ^ 2)`, and
`b = (u ^ 2 / (4 - 3 * q ^ 2)) ^ 3`, and consequently `resolventSexticCubePairProdFactor2 a b β` is
reducible over `ℚ`. -/
theorem exists_rat_param_of_cube_and_isSquare_three_b_mul {a b β : ℚ}
    (hb : b ≠ 0) (hβ : β ^ 3 = b) (hsq : IsSquare (3 * b * (4 * b - a ^ 2))) :
    (∃ u q : ℚ, a = u ^ 3 / (4 - 3 * q ^ 2) ∧ β = u ^ 2 / (4 - 3 * q ^ 2) ∧
        b = (u ^ 2 / (4 - 3 * q ^ 2)) ^ 3) ∧
      ¬ Irreducible (resolventSexticCubePairProdFactor2 a b β) := by
  have hβ_ne : β ≠ 0 := fun h0 ↦ hb (by rw [← hβ, h0]; norm_num)
  obtain ⟨c, hc⟩ := hsq
  let q : ℚ := c / (3 * b)
  set d : ℚ := 4 - 3 * q ^ 2 with hd_def
  have hd_ne : d ≠ 0 := four_sub_three_sq_ne_zero q
  have hbd_eq : b * d = a ^ 2 := by
    rw [hd_def]
    dsimp [q]
    field_simp [hb]
    linear_combination hc
  let u : ℚ := a / β
  have hβ_eq : β = u ^ 2 / d := by
    have hmul : β * (β ^ 2 * d) = a ^ 2 := by linear_combination d * hβ + hbd_eq
    dsimp [u]
    field_simp [hβ_ne, hd_ne]
    linear_combination hmul
  have ha_eq : a = u ^ 3 / d := by
    calc a = u * β := by dsimp [u]; field_simp [hβ_ne]
      _ = u * (u ^ 2 / d) := by rw [hβ_eq]
      _ = u ^ 3 / d := by ring
  have hb_eq : b = (u ^ 2 / d) ^ 3 := by rw [← hβ_eq, hβ]
  refine ⟨⟨u, q, ha_eq, hβ_eq, hb_eq⟩, ?_⟩
  rw [ha_eq, hb_eq, hβ_eq, hd_def]
  exact not_irreducible_resolventSexticCubePairProdFactor2_of_param u q

end Papers.arxiv_2410_00870

end
