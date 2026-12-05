module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Jakhar, Ravi Kalwaniya, Prabhakar
   Yadav, "A Study of monogenity of Binomial Composition", arXiv:2402.10131,
   https://arxiv.org/abs/2402.10131v1, DOI: https://doi.org/10.4064/aa250406-17-6. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.NumberTheory.NumberField.Monogenic

import Mathlib.Tactic.NormNum.Prime
import TauCeti.Algebra.Polynomial.MapZMod
import TauCeti.NumberTheory.NumberField.Index.DedekindCriterion
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Preliminaries on Monogenicity, Discriminants, and Dedekind's Criterion

This module formalizes the monogenicity setup and preliminary results from
*A Study of monogenity of Binomial Composition* by Anuj Jakhar, Ravi Kalwaniya,
and Prabhakar Yadav (`arXiv:2402.10131v1`), under standard Lean axioms.

## Main declarations

- **Monogenicity setup and polynomial monogenicity**:
  - `Papers.arxiv_2402_10131.minpoly_int_eq_iff_minpoly_rat_eq`
  - `Papers.arxiv_2402_10131.adjoin_eq_top_iff_index_eq_one`
  - `Papers.arxiv_2402_10131.adjoin_eq_top_iff_discr_eq`
  - `Papers.arxiv_2402_10131.adjoin_eq_top_iff_forall_prime_not_dvd_index`
  - `Papers.arxiv_2402_10131.IsMonogenicPoly`, `Papers.arxiv_2402_10131.adjoinRootNumberField`,
    `Papers.arxiv_2402_10131.adjoinRootPrimitiveElement`,
    `Papers.arxiv_2402_10131.index_eq_of_minpoly_eq`,
    `Papers.arxiv_2402_10131.adjoin_eq_top_iff_of_minpoly_eq`,
    `Papers.arxiv_2402_10131.isMonogenicPoly_iff_adjoinRoot`
  - Quadratic converse example: `X ^ 2 - C 5` and `X ^ 2 - X - 1` generate isomorphic fields,
    with `X ^ 2 - X - 1` monogenic and `X ^ 2 - C 5` not monogenic.
- **Discriminant via the norm of the derivative and norm transitivity**:
  - `Papers.arxiv_2402_10131.discr_minpoly_eq_sign_mul_norm_derivative`
  - `Papers.arxiv_2402_10131.norm_eq_norm_adjoin_pow`
- **Discriminant of binomial compositions and structural consequences**:
  - `Papers.arxiv_2402_10131.discr_binomial_comp`,
    `Papers.arxiv_2402_10131.discr_minpoly_binomial_comp`
  - `Papers.arxiv_2402_10131.irreducible_X_pow_sub_C_of_comp`,
    `Papers.arxiv_2402_10131.a_ne_zero_of_irreducible_binomial_comp`,
    `Papers.arxiv_2402_10131.const_ne_zero_of_irreducible_binomial_comp`
- **Dedekind's index criterion**:
  - `Papers.arxiv_2402_10131.dedekind_criterion_tfae`,
    `Papers.arxiv_2402_10131.not_dvd_index_iff_forall_eq_one_or_not_dvd_map`,
    `Papers.arxiv_2402_10131.not_dvd_index_iff_forall_notMem_span_sq`,
    `Papers.arxiv_2402_10131.forall_eq_one_or_not_dvd_map_iff_forall_notMem_span_sq`,
    `Papers.arxiv_2402_10131.not_dvd_index_iff_forall_monic_notMem_span_sq`

## Source correspondence

- `main.tex`:
  - Section 1: monogenicity of a polynomial vs. a number field, quadratic
    example `X^2 - 5` vs. `X^2 - X - 1`, and Equation `\eqref{eq:1.1}`.
  - Section 2: `\label{2.1lemma}`, `\label{disc lemma}` (`\eqref{discriminant}`),
    and `\label{dedekind}`.

## Formalization Notes

- In Equation `\eqref{eq:1.1}` and `\label{disc lemma}` (`\eqref{discriminant}`), the source states
  the sign `(-1) ^ (n * (n - 1) / 2 + m)` for the discriminant of `(X ^ m - C b) ^ n - C a`.
  The actual sign is `(-1) ^ (m * n * (m * n - 1) / 2 + m * (n - 1))`, because
  `N(θ ^ (m - 1)) = ((-1) ^ (m * n) * ((-b) ^ n - a)) ^ (m - 1) = ((-b) ^ n - a) ^ (m - 1)`
  (since `m * (m - 1)` is even), `N(z ^ (n - 1)) = (-1) ^ (m * (n - 1)) * a ^ (m * (n - 1))`,
  and the degree of the composition is `m * n`. For example, at `m = 1, n = 3, a = 2, b = 0`
  (`X ^ 3 - 2`) the discriminant is `-108` rather than `+108`, and at `m = 2, n = 2, a = 2, b = 2`
  (`(X ^ 2 - 2) ^ 2 - 2`) the discriminant is `+2048` rather than `-2048`. This module proves the
  repaired identity `discr_binomial_comp`.
-/

public section

open Polynomial NumberField Module
open scoped NumberField IntermediateField

namespace Papers.arxiv_2402_10131

/-! ### Section 1: Monogenicity setup and polynomial monogenicity -/

section Setup

/-- An algebraic integer `θ` in a number field has minimal polynomial `f` over `ℤ` if and only if
its image in `K` has minimal polynomial `f.map (algebraMap ℤ ℚ)` over `ℚ`. -/
theorem minpoly_int_eq_iff_minpoly_rat_eq {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (f : ℤ[X]) :
    minpoly ℤ θ = f ↔ minpoly ℚ (θ : K) = f.map (algebraMap ℤ ℚ) := by
  rw [NumberField.RingOfIntegers.minpoly_rat_coe]
  exact (Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int).eq_iff.symm

/-- For an integral primitive element `θ`, `ℤ[θ] = 𝓞 K` if and only if `[𝓞 K : ℤ[θ]] = 1`. -/
theorem adjoin_eq_top_iff_index_eq_one {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) :
    Algebra.adjoin ℤ {θ.1} = ⊤ ↔ θ.index = 1 := by
  rw [θ.index_eq_one_iff, θ.adjoin_def]

/-- For an integral primitive element `θ`, `ℤ[θ] = 𝓞 K` if and only if the discriminant of
`minpoly ℤ θ` equals the field discriminant `NumberField.discr K`. -/
theorem adjoin_eq_top_iff_discr_eq {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) :
    Algebra.adjoin ℤ {θ.1} = ⊤ ↔ (minpoly ℤ θ.1).discr = NumberField.discr K := by
  rw [adjoin_eq_top_iff_index_eq_one, θ.discr_minpoly_eq_index_sq_mul_discr]
  have hd : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
  have hpos : 0 < θ.index := θ.index_pos
  constructor
  · intro h
    simp [h]
  · intro h
    have hsq : (θ.index : ℤ) ^ 2 = 1 := by
      apply mul_right_cancel₀ hd
      simpa using h
    rcases sq_eq_one_iff.mp hsq with h1 | h1 <;> omega

/-- For an integral primitive element `θ`, `ℤ[θ] = 𝓞 K` if and only if no prime factor of the
discriminant of `minpoly ℤ θ` divides the index `[𝓞 K : ℤ[θ]]`. -/
theorem adjoin_eq_top_iff_forall_prime_not_dvd_index {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) :
    Algebra.adjoin ℤ {θ.1} = ⊤ ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (minpoly ℤ θ.1).discr → ¬ p ∣ θ.index := by
  rw [adjoin_eq_top_iff_index_eq_one]
  constructor
  · intro h p hp _ hdvd
    rw [h] at hdvd
    exact hp.not_dvd_one hdvd
  · intro h
    by_contra hne
    have hp : θ.index.minFac.Prime := Nat.minFac_prime hne
    have hdvd : θ.index.minFac ∣ θ.index := Nat.minFac_dvd θ.index
    have hdvd_discr : (θ.index.minFac : ℤ) ∣ (minpoly ℤ θ.1).discr := by
      rw [θ.discr_minpoly_eq_index_sq_mul_discr]
      exact dvd_mul_of_dvd_left (dvd_pow (Int.natCast_dvd_natCast.mpr hdvd) two_ne_zero) _
    exact h _ hp hdvd_discr hdvd

/-- A monic integer polynomial `h` irreducible over `ℚ` is **monogenic** when every integral
primitive element `θ` with minimal polynomial `h` generates the full ring of integers `𝓞 K`. -/
@[expose] def IsMonogenicPoly (h : ℤ[X]) : Prop :=
  h.Monic ∧ Irreducible (h.map (algebraMap ℤ ℚ)) ∧
    ∀ (K : Type) [Field K] [NumberField K]
      (θ : TauCeti.NumberField.IntegralPrimitiveElement K),
      minpoly ℤ θ.1 = h → Algebra.adjoin ℤ {θ.1} = ⊤

/-- When `p : ℚ[X]` is irreducible, `AdjoinRoot p` is a number field. -/
scoped instance instNumberFieldAdjoinRoot (p : ℚ[X]) [Fact (Irreducible p)] :
    NumberField (AdjoinRoot p) where
  to_charZero := inferInstance
  to_finiteDimensional := (AdjoinRoot.powerBasis (Fact.out : Irreducible p).ne_zero).finite

/-- For `h : ℤ[X]` irreducible over `ℚ`, `AdjoinRoot (h.map (algebraMap ℤ ℚ))` is a number
field. -/
theorem adjoinRootNumberField {h : ℤ[X]} (hi : Irreducible (h.map (algebraMap ℤ ℚ))) :
    @NumberField (AdjoinRoot (h.map (algebraMap ℤ ℚ))) (@AdjoinRoot.instField ℚ _ _ ⟨hi⟩) :=
  let _ : Fact (Irreducible (h.map (algebraMap ℤ ℚ))) := ⟨hi⟩
  inferInstance

/-- The canonical root in `AdjoinRoot (h.map (algebraMap ℤ ℚ))` as an integral primitive element,
when `h` is monic and irreducible over `ℚ`. -/
noncomputable def adjoinRootPrimitiveElement {h : ℤ[X]} (hm : h.Monic)
    (hi : Irreducible (h.map (algebraMap ℤ ℚ))) :
    @TauCeti.NumberField.IntegralPrimitiveElement
      (AdjoinRoot (h.map (algebraMap ℤ ℚ)))
      (@AdjoinRoot.instField ℚ _ _ ⟨hi⟩)
      (adjoinRootNumberField hi) :=
  let _ : Fact (Irreducible (h.map (algebraMap ℤ ℚ))) := ⟨hi⟩
  let hq : ℚ[X] := h.map (algebraMap ℤ ℚ)
  let α : AdjoinRoot hq := AdjoinRoot.root hq
  have hα_int : IsIntegral ℤ α := by
    refine ⟨h, hm, ?_⟩
    have hring : algebraMap ℤ (AdjoinRoot hq) = (AdjoinRoot.of hq).comp (algebraMap ℤ ℚ) :=
      RingHom.ext fun n => by simp
    rw [hring, ← eval₂_map]
    exact AdjoinRoot.eval₂_root hq
  ⟨⟨α, hα_int⟩, by
    change Algebra.adjoin ℚ {AdjoinRoot.root hq} = ⊤
    exact AdjoinRoot.adjoinRoot_eq_top⟩

/-- The minimal polynomial over `ℤ` of `adjoinRootPrimitiveElement hm hi` is `h`. -/
@[simp]
theorem minpoly_adjoinRootPrimitiveElement {h : ℤ[X]} (hm : h.Monic)
    (hi : Irreducible (h.map (algebraMap ℤ ℚ))) :
    @minpoly ℤ
      (@NumberField.RingOfIntegers (AdjoinRoot (h.map (algebraMap ℤ ℚ)))
        (@AdjoinRoot.instField ℚ _ _ ⟨hi⟩))
      _ _ _ (adjoinRootPrimitiveElement hm hi).1 = h := by
  let _ : Fact (Irreducible (h.map (algebraMap ℤ ℚ))) := ⟨hi⟩
  rw [minpoly_int_eq_iff_minpoly_rat_eq]
  refine (minpoly.eq_of_irreducible_of_monic hi ?_ (hm.map (algebraMap ℤ ℚ))).symm
  change aeval (AdjoinRoot.root (h.map (algebraMap ℤ ℚ))) (h.map (algebraMap ℤ ℚ)) = 0
  have hring : algebraMap ℚ (AdjoinRoot (h.map (algebraMap ℤ ℚ))) =
      AdjoinRoot.of (h.map (algebraMap ℤ ℚ)) :=
    RingHom.ext fun q => by simp
  rw [aeval_def, hring]
  exact AdjoinRoot.eval₂_root _

/-- Two integral primitive elements (possibly in different number fields and universes) with the
same minimal polynomial over `ℤ` have the same index `[𝓞 K : ℤ[θ]]`. -/
theorem index_eq_of_minpoly_eq {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂]
    (θ₁ : TauCeti.NumberField.IntegralPrimitiveElement K₁)
    (θ₂ : TauCeti.NumberField.IntegralPrimitiveElement K₂)
    (hmin : minpoly ℤ θ₁.1 = minpoly ℤ θ₂.1) :
    θ₁.index = θ₂.index := by
  have hminQ : minpoly ℚ (θ₁.1 : K₁) = minpoly ℚ (θ₂.1 : K₂) := by
    rw [NumberField.RingOfIntegers.minpoly_rat_coe, NumberField.RingOfIntegers.minpoly_rat_coe,
      hmin]
  have hgenQ : minpoly ℚ θ₁.powerBasis.gen = minpoly ℚ θ₂.powerBasis.gen := by
    simpa only [TauCeti.NumberField.IntegralPrimitiveElement.powerBasis_gen] using hminQ
  let e : K₁ ≃ₐ[ℚ] K₂ := θ₁.powerBasis.equivOfMinpoly θ₂.powerBasis hgenQ
  let eO : 𝓞 K₁ ≃+* 𝓞 K₂ := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  have heO_gen : eO θ₁.1 = θ₂.1 := by
    apply NumberField.RingOfIntegers.ext
    change e (θ₁.1 : K₁) = (θ₂.1 : K₂)
    simpa only [TauCeti.NumberField.IntegralPrimitiveElement.powerBasis_gen] using
      θ₁.powerBasis.equivOfMinpoly_gen θ₂.powerBasis hgenQ
  let eZ : 𝓞 K₁ ≃ₐ[ℤ] 𝓞 K₂ :=
    AlgEquiv.ofRingEquiv (f := eO) (fun n => by
      apply NumberField.RingOfIntegers.ext
      simp [eO])
  have hmap : Subalgebra.map eZ.toAlgHom θ₁.adjoin = θ₂.adjoin := by
    rw [θ₁.adjoin_def, θ₂.adjoin_def, AlgHom.map_adjoin_singleton]
    congr 1
    exact Set.singleton_eq_singleton_iff.mpr heO_gen
  let eAdjoin : θ₁.adjoin.toSubmodule ≃ₗ[ℤ] θ₂.adjoin.toSubmodule :=
    { toFun := fun x => ⟨eZ x.1, hmap ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨eZ.symm y.1, by
        have hy : y.1 ∈ Subalgebra.map eZ.toAlgHom θ₁.adjoin := hmap.symm ▸ y.2
        obtain ⟨x, hx, hxy⟩ := hy
        simpa [← hxy] using hx⟩
      left_inv := fun x => Subtype.ext (eZ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (eZ.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (eZ.map_add x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_zsmul eZ r x.1) }
  let qEquiv : θ₁.Quotient ≃ₗ[ℤ] θ₂.Quotient :=
    Submodule.Quotient.equiv θ₁.adjoin.toSubmodule θ₂.adjoin.toSubmodule eZ.toLinearEquiv
      (by
        ext x
        change (∃ y ∈ θ₁.adjoin, eZ y = x) ↔ x ∈ θ₂.adjoin
        rw [← hmap, Subalgebra.mem_map]
        rfl)
  rw [θ₁.index_def, θ₂.index_def]
  exact Nat.card_congr qEquiv.toEquiv

/-- Two integral primitive elements with the same minimal polynomial over `ℤ` simultaneously
generate or fail to generate their respective rings of integers. -/
theorem adjoin_eq_top_iff_of_minpoly_eq {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂]
    (θ₁ : TauCeti.NumberField.IntegralPrimitiveElement K₁)
    (θ₂ : TauCeti.NumberField.IntegralPrimitiveElement K₂)
    (hmin : minpoly ℤ θ₁.1 = minpoly ℤ θ₂.1) :
    Algebra.adjoin ℤ {θ₁.1} = ⊤ ↔ Algebra.adjoin ℤ {θ₂.1} = ⊤ := by
  rw [adjoin_eq_top_iff_index_eq_one, adjoin_eq_top_iff_index_eq_one,
    index_eq_of_minpoly_eq θ₁ θ₂ hmin]

/-- If `h : ℤ[X]` is a monogenic polynomial, then every integral primitive element with minimal
polynomial `h` in any number field generates the ring of integers. -/
theorem IsMonogenicPoly.adjoin_eq_top {h : ℤ[X]} (hp : IsMonogenicPoly h)
    {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K)
    (hmin : minpoly ℤ θ.1 = h) :
    Algebra.adjoin ℤ {θ.1} = ⊤ := by
  let _ : Fact (Irreducible (h.map (algebraMap ℤ ℚ))) := ⟨hp.2.1⟩
  let θ₀ := adjoinRootPrimitiveElement hp.1 hp.2.1
  have htop₀ : Algebra.adjoin ℤ {θ₀.1} = ⊤ :=
    hp.2.2 (AdjoinRoot (h.map (algebraMap ℤ ℚ))) θ₀ (minpoly_adjoinRootPrimitiveElement hp.1 hp.2.1)
  exact (adjoin_eq_top_iff_of_minpoly_eq θ θ₀
    (hmin.trans (minpoly_adjoinRootPrimitiveElement hp.1 hp.2.1).symm)).mpr htop₀

/-- If a single integral primitive element with minimal polynomial `h` generates its ring of
integers, then `h` is a monogenic polynomial. -/
theorem IsMonogenicPoly.of_integralPrimitiveElement {h : ℤ[X]}
    {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K)
    (hmin : minpoly ℤ θ.1 = h) (htop : Algebra.adjoin ℤ {θ.1} = ⊤) :
    IsMonogenicPoly h := by
  refine ⟨hmin ▸ minpoly.monic θ.1.isIntegral, ?_, fun K' _ _ θ' hmin' => ?_⟩
  · rw [← hmin, ← NumberField.RingOfIntegers.minpoly_rat_coe]
    exact minpoly.irreducible (IsIntegral.of_finite ℚ (θ.1 : K))
  · exact (adjoin_eq_top_iff_of_minpoly_eq θ θ' (hmin.trans hmin'.symm)).mp htop

/-- A monic polynomial `h : ℤ[X]` irreducible over `ℚ` is monogenic if and only if its
canonical root in `AdjoinRoot (h.map (algebraMap ℤ ℚ))` generates the ring of integers. -/
theorem isMonogenicPoly_iff_adjoinRoot {h : ℤ[X]} (hm : h.Monic)
    (hi : Irreducible (h.map (algebraMap ℤ ℚ))) :
    IsMonogenicPoly h ↔
      @Eq (Subalgebra ℤ
          (@NumberField.RingOfIntegers (AdjoinRoot (h.map (algebraMap ℤ ℚ)))
            (@AdjoinRoot.instField ℚ _ _ ⟨hi⟩)))
        (Algebra.adjoin ℤ {(adjoinRootPrimitiveElement hm hi).1}) ⊤ :=
  let _ : Fact (Irreducible (h.map (algebraMap ℤ ℚ))) := ⟨hi⟩
  ⟨fun hp => hp.adjoin_eq_top _ (minpoly_adjoinRootPrimitiveElement hm hi),
    fun htop => IsMonogenicPoly.of_integralPrimitiveElement _
      (minpoly_adjoinRootPrimitiveElement hm hi) htop⟩

/-- If `θ` generates a number field `K` and has a monogenic minimal polynomial over `ℤ`, then `K`
is a monogenic number field. -/
theorem IsMonogenicPoly.isMonogenic {h : ℤ[X]} (hp : IsMonogenicPoly h)
    {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K)
    (hmin : minpoly ℤ θ.1 = h) :
    TauCeti.NumberField.IsMonogenic K :=
  TauCeti.NumberField.isMonogenic_def.mpr ⟨θ.1, hp.adjoin_eq_top θ hmin⟩

end Setup

/-! ### Quadratic converse example: `X² - 5` and `X² - X - 1` -/

section QuadraticExample

private theorem rat_sq_ne_five (q : ℚ) : q ^ 2 ≠ 5 := by
  intro hq
  have hnum : (q.num : ℤ) ^ 2 = 5 * (q.den : ℤ) ^ 2 := by
    have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have h1 : (q.num : ℚ) = q * (q.den : ℚ) := (div_eq_iff hden).mp (Rat.num_div_den q)
    have h2 : (q.num : ℚ) ^ 2 = 5 * (q.den : ℚ) ^ 2 := by rw [h1, mul_pow, hq]
    exact_mod_cast h2
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hnat : q.num.natAbs ^ 2 = 5 * q.den ^ 2 := by
    zify
    simpa [sq_abs] using hnum
  have hmod : q.num.natAbs ^ 2 % 3 = (5 * q.den ^ 2) % 3 := congrArg (· % 3) hnat
  have h3_n : ¬ 3 ∣ q.den := by
    intro hd
    have h3_num : 3 ∣ q.num.natAbs ^ 2 := by
      rw [hnat]
      exact dvd_mul_of_dvd_right (dvd_pow hd two_ne_zero) 5
    exact Nat.Prime.not_dvd_one Nat.prime_three
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.prime_three.dvd_of_dvd_pow h3_num) hd)
  have hqden : q.den % 3 = 1 ∨ q.den % 3 = 2 := by omega
  have hqnum : q.num.natAbs % 3 = 0 ∨ q.num.natAbs % 3 = 1 ∨ q.num.natAbs % 3 = 2 := by omega
  rcases hqden with h | h <;> rcases hqnum with h' | h' | h' <;>
    simp [Nat.pow_mod, Nat.mul_mod, h, h'] at hmod

private theorem irreducible_of_monic_deg_two_no_root {f : ℚ[X]} (hm : f.Monic)
    (hdeg : f.natDegree = 2) (hno : ∀ q : ℚ, f.eval q ≠ 0) : Irreducible f := by
  refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega)
    (by omega)).2 ?_
  ext q
  simp [Polynomial.mem_roots hm.ne_zero, Polynomial.IsRoot, hno q]

/-- The polynomial `X ^ 2 - C 5 : ℤ[X]` is monic. -/
theorem monic_X_sq_sub_five : (X ^ 2 - C 5 : ℤ[X]).Monic :=
  monic_X_pow_sub_C 5 two_ne_zero

/-- The polynomial `X ^ 2 - C 5 : ℤ[X]` is irreducible over `ℚ`. -/
theorem irreducible_X_sq_sub_five_rat :
    Irreducible ((X ^ 2 - C 5 : ℤ[X]).map (algebraMap ℤ ℚ)) := by
  have hmap : (X ^ 2 - C 5 : ℤ[X]).map (algebraMap ℤ ℚ) = X ^ 2 - C 5 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    simp
  rw [hmap]
  refine irreducible_of_monic_deg_two_no_root (monic_X_pow_sub_C 5 two_ne_zero)
    (natDegree_X_pow_sub_C (a := (5 : ℚ)) (n := 2)) (fun q hq => ?_)
  simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hq
  exact rat_sq_ne_five q hq

/-- The polynomial `X ^ 2 - X - 1 : ℤ[X]` is monic. -/
theorem monic_X_sq_sub_X_sub_one : (X ^ 2 - X - 1 : ℤ[X]).Monic := by
  rw [sub_sub]
  exact monic_X_pow_sub (by compute_degree!)

/-- The polynomial `X ^ 2 - X - 1 : ℤ[X]` is irreducible over `ℚ`. -/
theorem irreducible_X_sq_sub_X_sub_one_rat :
    Irreducible ((X ^ 2 - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ)) := by
  have hmap : (X ^ 2 - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ) = X ^ 2 - X - 1 := by simp
  rw [hmap]
  have hm : (X ^ 2 - X - 1 : ℚ[X]).Monic := by
    rw [sub_sub]
    exact monic_X_pow_sub (by compute_degree!)
  have hdeg : (X ^ 2 - X - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_monic_deg_two_no_root hm hdeg (fun q hq => ?_)
  simp only [eval_sub, eval_pow, eval_X, eval_one] at hq
  exact rat_sq_ne_five (2 * q - 1) (by linear_combination 4 * hq)

/-- The number fields defined by `X ^ 2 - 5` and `X ^ 2 - X - 1` over `ℚ` are isomorphic. -/
theorem nonempty_algEquiv_X_sq_sub_five_X_sq_sub_X_sub_one :
    Nonempty
      (AdjoinRoot ((X ^ 2 - C 5 : ℤ[X]).map (algebraMap ℤ ℚ)) ≃ₐ[ℚ]
        AdjoinRoot ((X ^ 2 - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ))) := by
  let h₁ : ℚ[X] := (X ^ 2 - C 5 : ℤ[X]).map (algebraMap ℤ ℚ)
  let h₂ : ℚ[X] := (X ^ 2 - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ)
  let _ : Fact (Irreducible h₁) := ⟨irreducible_X_sq_sub_five_rat⟩
  let _ : Fact (Irreducible h₂) := ⟨irreducible_X_sq_sub_X_sub_one_rat⟩
  have hh₁ : h₁ = X ^ 2 - C 5 := by
    dsimp [h₁]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    simp
  have hh₂ : h₂ = X ^ 2 - X - 1 := by simp [h₂]
  let α : AdjoinRoot h₁ := AdjoinRoot.root h₁
  let β : AdjoinRoot h₂ := AdjoinRoot.root h₂
  have hα : α ^ 2 = 5 := by
    have hr := AdjoinRoot.eval₂_root h₁
    have h1 : h₁.eval₂ (AdjoinRoot.of h₁) α = α ^ 2 - 5 := by
      rw [congrArg (fun P => P.eval₂ (AdjoinRoot.of h₁) α) hh₁,
        eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_ofNat]
    exact sub_eq_zero.mp (h1 ▸ hr)
  have hβ : β ^ 2 - β - 1 = 0 := by
    have hr := AdjoinRoot.eval₂_root h₂
    have h1 : h₂.eval₂ (AdjoinRoot.of h₂) β = β ^ 2 - β - 1 := by
      rw [congrArg (fun P => P.eval₂ (AdjoinRoot.of h₂) β) hh₂,
        eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
    exact h1 ▸ hr
  let φ : AdjoinRoot h₁ →ₐ[ℚ] AdjoinRoot h₂ :=
    AdjoinRoot.liftAlgHom h₁ (Algebra.ofId ℚ (AdjoinRoot h₂)) (2 * β - 1) (by
      have h1 : h₁.eval₂ (↑(Algebra.ofId ℚ (AdjoinRoot h₂))) (2 * β - 1) =
          (2 * β - 1) ^ 2 - 5 := by
        rw [congrArg (fun P => P.eval₂ (↑(Algebra.ofId ℚ (AdjoinRoot h₂))) (2 * β - 1)) hh₁,
          eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_ofNat]
      rw [h1]
      linear_combination 4 * hβ)
  let ψ : AdjoinRoot h₂ →ₐ[ℚ] AdjoinRoot h₁ :=
    AdjoinRoot.liftAlgHom h₂ (Algebra.ofId ℚ (AdjoinRoot h₁)) ((1 + α) / 2) (by
      have h1 : h₂.eval₂ (↑(Algebra.ofId ℚ (AdjoinRoot h₁))) ((1 + α) / 2) =
          ((1 + α) / 2) ^ 2 - (1 + α) / 2 - 1 := by
        rw [congrArg (fun P => P.eval₂ (↑(Algebra.ofId ℚ (AdjoinRoot h₁))) ((1 + α) / 2)) hh₂,
          eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
      rw [h1]
      have h2 : (2 : AdjoinRoot h₁) ≠ 0 := two_ne_zero
      field_simp
      linear_combination hα)
  have hφ : φ α = 2 * β - 1 := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hψ : ψ β = (1 + α) / 2 := AdjoinRoot.liftAlgHom_root _ _ _ _
  refine ⟨AlgEquiv.ofAlgHom φ ψ (AdjoinRoot.algHom_ext ?_) (AdjoinRoot.algHom_ext ?_)⟩
  · change φ (ψ β) = β
    rw [hψ, map_div₀, map_add, map_one, map_ofNat, hφ]
    have h2 : (2 : AdjoinRoot h₂) ≠ 0 := two_ne_zero
    field_simp
    ring
  · change ψ (φ α) = α
    rw [hφ, map_sub, map_mul, map_ofNat, map_one, hψ]
    have h2 : (2 : AdjoinRoot h₁) ≠ 0 := two_ne_zero
    field_simp
    ring

/-- The polynomial `X ^ 2 - X - 1 : ℤ[X]` is monogenic. -/
theorem isMonogenicPoly_X_sq_sub_X_sub_one : IsMonogenicPoly (X ^ 2 - X - 1 : ℤ[X]) := by
  refine ⟨monic_X_sq_sub_X_sub_one, irreducible_X_sq_sub_X_sub_one_rat, fun K _ _ θ hmin => ?_⟩
  rw [adjoin_eq_top_iff_index_eq_one]
  refine θ.index_eq_one_of_squarefree_discr ?_
  have hdeg : (X ^ 2 - X - 1 : ℤ[X]).degree = 2 := by compute_degree!
  have hdiscr : (X ^ 2 - X - 1 : ℤ[X]).discr = 5 := by
    rw [discr_of_degree_eq_two hdeg]
    simp [coeff_one, coeff_X]
  rw [hmin, hdiscr]
  exact Int.squarefree_natAbs.mp (by norm_num : Nat.Prime 5).squarefree

/-- The polynomial `X ^ 2 - C 5 : ℤ[X]` is not monogenic. -/
theorem not_isMonogenicPoly_X_sq_sub_five : ¬ IsMonogenicPoly (X ^ 2 - C 5 : ℤ[X]) := by
  intro hp
  let _ : Fact (Irreducible ((X ^ 2 - C 5 : ℤ[X]).map (algebraMap ℤ ℚ))) :=
    ⟨irreducible_X_sq_sub_five_rat⟩
  let _ : Fact (Irreducible ((X ^ 2 - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ))) :=
    ⟨irreducible_X_sq_sub_X_sub_one_rat⟩
  let K₁ := AdjoinRoot ((X ^ 2 - C 5 : ℤ[X]).map (algebraMap ℤ ℚ))
  let K₂ := AdjoinRoot ((X ^ 2 - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ))
  let θ₁ := adjoinRootPrimitiveElement monic_X_sq_sub_five irreducible_X_sq_sub_five_rat
  let θ₂ := adjoinRootPrimitiveElement monic_X_sq_sub_X_sub_one irreducible_X_sq_sub_X_sub_one_rat
  obtain ⟨e⟩ := nonempty_algEquiv_X_sq_sub_five_X_sq_sub_X_sub_one
  have htop₁ : Algebra.adjoin ℤ {θ₁.1} = ⊤ :=
    hp.adjoin_eq_top θ₁ (minpoly_adjoinRootPrimitiveElement _ _)
  have htop₂ : Algebra.adjoin ℤ {θ₂.1} = ⊤ :=
    isMonogenicPoly_X_sq_sub_X_sub_one.adjoin_eq_top θ₂ (minpoly_adjoinRootPrimitiveElement _ _)
  have hd₁ : NumberField.discr K₁ = 20 := by
    have h := (adjoin_eq_top_iff_discr_eq θ₁).mp htop₁
    rw [minpoly_adjoinRootPrimitiveElement] at h
    have hdeg : (X ^ 2 - C 5 : ℤ[X]).degree = 2 := by compute_degree!
    rw [discr_of_degree_eq_two hdeg] at h
    simp only [coeff_sub, coeff_X_pow, coeff_C, Nat.reduceEqDiff, ↓reduceIte, sub_zero,
      zero_sub, mul_neg, mul_one] at h
    norm_num at h
    exact h.symm
  have hd₂ : NumberField.discr K₂ = 5 := by
    have h := (adjoin_eq_top_iff_discr_eq θ₂).mp htop₂
    rw [minpoly_adjoinRootPrimitiveElement] at h
    have hdeg : (X ^ 2 - X - 1 : ℤ[X]).degree = 2 := by compute_degree!
    rw [discr_of_degree_eq_two hdeg] at h
    simp only [coeff_sub, coeff_X_pow, coeff_X, coeff_one] at h
    norm_num at h
    exact h.symm
  have heq : NumberField.discr K₁ = NumberField.discr K₂ :=
    NumberField.discr_eq_discr_of_algEquiv K₁ e
  omega

end QuadraticExample

/-! ### Section 2: Discriminant via norm of derivative and norm transitivity -/

section NormAndDiscr

/-- For a monic irreducible integer polynomial `minpoly ℤ θ` of degree `n` and `K = ℚ(θ)`,
the discriminant of `minpoly ℤ θ` equals `(-1) ^ (n * (n - 1) / 2) * N_{K/ℚ}(f'(θ))`. -/
theorem discr_minpoly_eq_sign_mul_norm_derivative {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) :
    ((minpoly ℤ θ.1).discr : ℚ) =
      (-1) ^ ((minpoly ℤ θ.1).natDegree * ((minpoly ℤ θ.1).natDegree - 1) / 2) *
        Algebra.norm ℚ (Polynomial.aeval (θ.1 : K) (minpoly ℚ (θ.1 : K)).derivative) := by
  have hfin : Module.finrank ℚ K = (minpoly ℤ θ.1).natDegree := by
    rw [θ.powerBasis.finrank, ← θ.powerBasis.natDegree_minpoly, θ.powerBasis_gen,
      NumberField.RingOfIntegers.minpoly_rat_coe, (minpoly.monic θ.1.isIntegral).natDegree_map]
  have h1 := θ.discr_powerBasis_eq_minpoly_discr
  have h2 := Algebra.discr_powerBasis_eq_norm (K := ℚ) (L := K) θ.powerBasis
  rw [θ.powerBasis_gen, hfin] at h2
  rw [← eq_intCast (algebraMap ℤ ℚ), ← h1, h2]

/-- Norm transitivity in the intermediate field generated by a single element:
for a finite extension `K / F` and `α : K`, `N_{K/F}(α) = N_{F(α)/F}(α) ^ ([K : F] / [F(α) : F])`.
-/
theorem norm_eq_norm_adjoin_pow {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (α : K) :
    Algebra.norm F α =
      Algebra.norm F (IntermediateField.AdjoinSimple.gen F α) ^
        (Module.finrank F K / Module.finrank F F⟮α⟯) := by
  rw [Algebra.norm_eq_norm_adjoin F α]
  congr 1
  have hmul := Module.finrank_mul_finrank F F⟮α⟯ K
  exact Nat.eq_div_of_mul_eq_right (Module.finrank_pos (R := F) (M := F⟮α⟯)).ne' hmul

end NormAndDiscr

/-! ### Discriminant of binomial composition `(X ^ m - C b) ^ n - C a` -/

section BinomialCompDiscr

private theorem neg_one_pow_mul_succ_mul_pred_eq {R : Type*} [CommRing R] (m n : ℕ) :
    (-1 : R) ^ (m * (m * n + 1) * (n - 1)) = (-1 : R) ^ (m * (n - 1)) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : m * (m * (k + k) + 1) * (k + k - 1) =
        2 * (m ^ 2 * k * (k + k - 1)) + m * (k + k - 1) := by ring
    rw [hmod, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  · have h1 : m * (m * (2 * k + 1) + 1) * (2 * k + 1 - 1) =
        2 * (m * (m * (2 * k + 1) + 1) * k) := by
      rw [show 2 * k + 1 - 1 = 2 * k by omega]
      ring
    have h2 : m * (2 * k + 1 - 1) = 2 * (m * k) := by
      rw [show 2 * k + 1 - 1 = 2 * k by omega]
      ring
    rw [h1, h2]
    simp [pow_mul]

/-- **Discriminant of a binomial composition over any commutative ring.**
For integers `m ≥ 1` and `n ≥ 1`, the discriminant of `(X ^ m - C b) ^ n - C a` over any
commutative ring `R` is
`(-1) ^ (m * n * (m * n - 1) / 2 + m * (n - 1)) * (m * n) ^ (m * n) * a ^ (m * (n - 1)) *
((-b) ^ n - a) ^ (m - 1)`. -/
theorem discr_binomial_comp {R : Type*} [CommRing R] (a b : R) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((X ^ m - C b) ^ n - C a).discr =
      (-1) ^ (m * n * (m * n - 1) / 2 + m * (n - 1)) * (m * n : R) ^ (m * n) *
        a ^ (m * (n - 1)) * ((-b) ^ n - a) ^ (m - 1) := by
  nontriviality R
  let g : R[X] := X ^ m - C b
  let F : R[X] := g ^ n - C a
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm0 hn0
  have hg_monic : g.Monic := monic_X_pow_sub_C b hm0
  have hg_deg : g.natDegree = m := natDegree_X_pow_sub_C (a := b) (n := m)
  have hgn_monic : (g ^ n).Monic := hg_monic.pow n
  have hgn_deg : (g ^ n).natDegree = m * n := by
    rw [hg_monic.natDegree_pow, hg_deg, mul_comm]
  have hdeg_lt : (C a).degree < (g ^ n).degree := by
    rw [degree_eq_natDegree hgn_monic.ne_zero, hgn_deg]
    exact lt_of_le_of_lt degree_C_le (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmn0))
  have hF_monic : F.Monic := hgn_monic.sub_of_left hdeg_lt
  have hF_deg : F.natDegree = m * n := by
    change (g ^ n - C a).natDegree = m * n
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by simpa using hdeg_lt), hgn_deg]
  have hres_deriv := hF_monic.resultant_deriv
  rw [hF_deg] at hres_deriv
  have hderiv_eq : F.derivative = C ((m * n : ℕ) : R) * (X ^ (m - 1) * g ^ (n - 1)) := by
    simp only [F, g, derivative_sub, derivative_C, sub_zero, derivative_pow, derivative_X, mul_one,
      C_eq_natCast]
    push_cast
    ring
  have hX_deg : (X ^ (m - 1) : R[X]).natDegree = m - 1 := natDegree_X_pow (m - 1)
  have hgn1_monic : (g ^ (n - 1)).Monic := hg_monic.pow (n - 1)
  have hgn1_deg : (g ^ (n - 1)).natDegree = m * (n - 1) := by
    rw [hg_monic.natDegree_pow (n - 1), hg_deg, mul_comm]
  have hmn_sub : (m - 1) + m * (n - 1) = m * n - 1 := by
    have hmn_eq : m * (n - 1) + m = m * n := by rw [← mul_add_one, Nat.sub_add_cancel hn]
    omega
  have hm_sum : (X ^ (m - 1) : R[X]).natDegree + (g ^ (n - 1)).natDegree = m * n - 1 := by
    rw [hX_deg, hgn1_deg]
    exact hmn_sub
  have hF_eval0 : F.coeff 0 = (-b) ^ n - a := by
    rw [coeff_zero_eq_eval_zero]
    simp [F, g, zero_pow hm0]
  have hres_X : F.resultant (X ^ (m - 1)) (m * n) (m - 1) = ((-b) ^ n - a) ^ (m - 1) := by
    rw [resultant_X_pow_right F (m * n) (m - 1) hF_deg.le, hF_eval0]
    have heven : Even (m * n * (m - 1)) := by
      rw [mul_right_comm]
      exact (Nat.even_mul_pred_self m).mul_right n
    rw [heven.neg_one_pow, one_mul]
  have hres_g : F.resultant g (m * n) m = (-1) ^ (m * (m * n + 1)) * a ^ m := by
    have hsplit : F = C (-a) + g * g ^ (n - 1) := by
      have hn1 : n = 1 + (n - 1) := by omega
      calc
        F = g ^ n - C a := rfl
        _ = g ^ (1 + (n - 1)) - C a := by rw [← hn1]
        _ = C (-a) + g * g ^ (n - 1) := by rw [pow_add, pow_one, map_neg]; ring
    have hg_F : (g ^ (n - 1)).natDegree + m ≤ m * n := by
      rw [hgn1_deg]
      have hmn_eq : m * (n - 1) + m = m * n := by rw [← mul_add_one, Nat.sub_add_cancel hn]
      exact hmn_eq.le
    have hg_coeff : g.coeff m = 1 := hg_deg ▸ hg_monic.coeff_natDegree
    rw [resultant_comm F g (m * n) m, hsplit,
      resultant_add_mul_right g (C (-a)) (g ^ (n - 1)) m (m * n) hg_F hg_deg.le,
      resultant_C_right, hg_coeff, one_pow, one_mul]
    rw [neg_eq_neg_one_mul a, mul_pow, ← mul_assoc, ← pow_add,
      show m * n * m + m = m * (m * n + 1) by ring]
  have hres_gn1 : F.resultant (g ^ (n - 1)) (m * n) (m * (n - 1)) =
      (-1) ^ (m * (n - 1)) * a ^ (m * (n - 1)) := by
    rw [← hgn1_deg, resultant_pow_right (f := F) (g := g) (m := m * n) (n := n - 1) hF_deg.le
        (by rw [hg_monic.leadingCoeff, one_pow]; exact one_ne_zero),
      hgn1_deg, hg_deg, hres_g, mul_pow, ← pow_mul, ← pow_mul,
      neg_one_pow_mul_succ_mul_pred_eq m n]
  have hres_eval : F.resultant F.derivative (m * n) (m * n - 1) =
      (-1) ^ (m * (n - 1)) * (m * n : R) ^ (m * n) *
        a ^ (m * (n - 1)) * ((-b) ^ n - a) ^ (m - 1) := by
    rw [hderiv_eq, resultant_C_mul_right, ← hm_sum,
      resultant_mul_right F (X ^ (m - 1)) (g ^ (n - 1)) (m * n) hF_deg.le,
      hX_deg, hgn1_deg, hres_X, hres_gn1]
    push_cast
    ring
  have hsq : ((-1 : R) ^ (m * n * (m * n - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc
    F.discr = ((-1 : R) ^ (m * n * (m * n - 1) / 2)) ^ 2 * F.discr := by rw [hsq, one_mul]
    _ = (-1) ^ (m * n * (m * n - 1) / 2) *
          ((-1) ^ (m * n * (m * n - 1) / 2) * F.discr) := by ring
    _ = (-1) ^ (m * n * (m * n - 1) / 2) * F.resultant F.derivative (m * n) (m * n - 1) := by
          rw [← hres_deriv]
    _ = (-1) ^ (m * n * (m * n - 1) / 2 + m * (n - 1)) * (m * n : R) ^ (m * n) *
          a ^ (m * (n - 1)) * ((-b) ^ n - a) ^ (m - 1) := by
          rw [hres_eval, pow_add]
          ring

/-- Discriminant of the minimal polynomial of an integral primitive element `θ` having minimal
polynomial `(X ^ m - C b) ^ n - C a` (`m, n ≥ 1`). -/
theorem discr_minpoly_binomial_comp {K : Type*} [Field K] [NumberField K]
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K} {a b : ℤ} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmin : minpoly ℤ θ.1 = (X ^ m - C b) ^ n - C a) :
    (minpoly ℤ θ.1).discr =
      (-1) ^ (m * n * (m * n - 1) / 2 + m * (n - 1)) * ((m * n : ℕ) : ℤ) ^ (m * n) *
        a ^ (m * (n - 1)) * ((-b) ^ n - a) ^ (m - 1) := by
  rw [hmin]
  simpa using discr_binomial_comp a b hm hn

/-- If the binomial composition `(X ^ m - C b) ^ n - C a` (`m ≥ 1`) is irreducible over `ℚ`, then
`X ^ n - C a` is also irreducible over `ℚ`. -/
theorem irreducible_X_pow_sub_C_of_comp {a b : ℤ} {m n : ℕ} (hm : 1 ≤ m)
    (hirr : Irreducible (((X ^ m - C b) ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ))) :
    Irreducible ((X ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ)) := by
  have hm0 : m ≠ 0 := by omega
  have hcomp_eq : ((X ^ m - C b) ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ) =
      ((X ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ)).comp (X ^ m - C (b : ℚ)) := by
    simp [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [hcomp_eq] at hirr
  have hg_deg : (X ^ m - C (b : ℚ)).natDegree = m :=
    natDegree_X_pow_sub_C (a := (b : ℚ)) (n := m)
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hC : ((X ^ 0 - C a : ℤ[X]).map (algebraMap ℤ ℚ)).comp (X ^ m - C (b : ℚ)) =
        C (1 - (a : ℚ)) := by
      simp
    rw [hC] at hirr
    exact not_irreducible_C _ hirr
  have hmonic : ((X ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ)).Monic := by
    simpa using monic_X_pow_sub_C (a : ℚ) hn_pos.ne'
  have hnot_unit : ¬ IsUnit ((X ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ)) := by
    intro hu
    have hdeg0 := natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C] at hdeg0
    rw [natDegree_X_pow_sub_C] at hdeg0
    omega
  refine ⟨hnot_unit, fun p q hpq => ?_⟩
  by_contra hnot
  push Not at hnot
  have hp0 : p ≠ 0 := fun hp => by
    rw [hp, zero_mul] at hpq
    exact hmonic.ne_zero hpq
  have hq0 : q ≠ 0 := fun hq => by
    rw [hq, mul_zero] at hpq
    exact hmonic.ne_zero hpq
  have hp_deg : 0 < p.natDegree :=
    Nat.pos_of_ne_zero fun h => hnot.1 (by
      obtain ⟨c, hc⟩ := natDegree_eq_zero.mp h
      rw [← hc] at hp0 ⊢
      exact isUnit_C.mpr (Ne.isUnit (by simpa using hp0)))
  have hq_deg : 0 < q.natDegree :=
    Nat.pos_of_ne_zero fun h => hnot.2 (by
      obtain ⟨c, hc⟩ := natDegree_eq_zero.mp h
      rw [← hc] at hq0 ⊢
      exact isUnit_C.mpr (Ne.isUnit (by simpa using hq0)))
  have hcomp_mul : ((X ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ)).comp (X ^ m - C (b : ℚ)) =
      p.comp (X ^ m - C (b : ℚ)) * q.comp (X ^ m - C (b : ℚ)) := by
    rw [hpq, mul_comp]
  rcases hirr.isUnit_or_isUnit hcomp_mul with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_comp, hg_deg] at this
    nlinarith
  · have := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_comp, hg_deg] at this
    nlinarith

/-- If `(X ^ m - C b) ^ n - C a` (`m ≥ 1`, `n ≥ 2`) is irreducible over `ℚ`, then `a ≠ 0`. -/
theorem a_ne_zero_of_irreducible_binomial_comp {a b : ℤ} {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (hirr : Irreducible (((X ^ m - C b) ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ))) : a ≠ 0 := by
  intro ha
  subst ha
  have hpow : (((X ^ m - C b) ^ n - C (0 : ℤ) : ℤ[X]).map (algebraMap ℤ ℚ)) =
      (X ^ m - C (b : ℚ)) * (X ^ m - C (b : ℚ)) ^ (n - 1) := by
    have hmap : (((X ^ m - C b) ^ n - C (0 : ℤ) : ℤ[X]).map (algebraMap ℤ ℚ)) =
        (X ^ m - C (b : ℚ)) ^ n := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, map_zero, C_0, sub_zero]
      rfl
    rw [hmap]
    have hn1 : n = 1 + (n - 1) := by omega
    conv_lhs => rw [hn1, pow_add, pow_one]
  have hm0 : m ≠ 0 := by omega
  have hg_monic : (X ^ m - C (b : ℚ)).Monic := monic_X_pow_sub_C (b : ℚ) hm0
  have hdeg1 : (X ^ m - C (b : ℚ)).natDegree = m :=
    natDegree_X_pow_sub_C (a := (b : ℚ)) (n := m)
  have hdeg2 : ((X ^ m - C (b : ℚ)) ^ (n - 1)).natDegree = m * (n - 1) := by
    rw [hg_monic.natDegree_pow (n - 1), hdeg1, mul_comm]
  rcases hirr.isUnit_or_isUnit hpow with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  · have hdeg := natDegree_eq_zero_of_isUnit hu
    rw [hdeg2] at hdeg
    have hpos : 0 < m * (n - 1) := Nat.mul_pos hm (by omega)
    omega

/-- If `(X ^ m - C b) ^ n - C a` (`m ≥ 1`, `n ≥ 2`) is irreducible over `ℚ`, then
`(-b) ^ n - a ≠ 0`. -/
theorem const_ne_zero_of_irreducible_binomial_comp {a b : ℤ} {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (hirr : Irreducible (((X ^ m - C b) ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ))) :
    (-b) ^ n - a ≠ 0 := by
  intro h0
  let Fq : ℚ[X] := ((X ^ m - C b) ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ)
  have hm0 : m ≠ 0 := by omega
  have hFq_eq : Fq = (X ^ m - C (b : ℚ)) ^ n - C (a : ℚ) := by
    simp [Fq]
  have heval0 : Fq.eval 0 = 0 := by
    rw [hFq_eq]
    simp only [eval_sub, eval_pow, eval_X, eval_C, zero_pow hm0, zero_sub]
    exact_mod_cast h0
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr heval0
  rw [map_zero, sub_zero] at hq
  have hdegF : Fq.natDegree = m * n := by
    have hg : (X ^ m - C (b : ℚ)).Monic := monic_X_pow_sub_C (b : ℚ) hm0
    have hgn : ((X ^ m - C (b : ℚ)) ^ n).Monic := hg.pow n
    have hgn_deg : ((X ^ m - C (b : ℚ)) ^ n).natDegree = m * n := by
      rw [hg.natDegree_pow n, natDegree_X_pow_sub_C, mul_comm]
    have hlt : (C (a : ℚ)).degree < ((X ^ m - C (b : ℚ)) ^ n).degree := by
      rw [degree_eq_natDegree hgn.ne_zero, hgn_deg]
      exact lt_of_le_of_lt degree_C_le (Nat.cast_pos.mpr (by nlinarith))
    rw [hFq_eq, sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by simpa using hlt), hgn_deg]
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu
    simp at this
  · have hq0 : q ≠ 0 := fun h => by
      rw [h, mul_zero] at hq
      exact hirr.ne_zero hq
    have hdeg_sum : Fq.natDegree = (X : ℚ[X]).natDegree + q.natDegree := by
      rw [hq, natDegree_mul X_ne_zero hq0]
    have hdeg_q0 := natDegree_eq_zero_of_isUnit hu
    simp only [natDegree_X, hdeg_q0, add_zero] at hdeg_sum
    nlinarith

end BinomialCompDiscr

/-! ### Dedekind's index criterion -/

section DedekindCriterion

private theorem mem_span_pair_sq_iff (p : ℤ) (g f : ℤ[X]) :
    f ∈ (Ideal.span ({C p, g} : Set ℤ[X])) ^ 2 ↔
      ∃ A B C' : ℤ[X], f = C p ^ 2 * A + C p * g * B + g ^ 2 * C' := by
  let I : Ideal ℤ[X] := Ideal.span ({C p, g} : Set ℤ[X])
  constructor
  · intro hf
    rw [pow_two] at hf
    refine Submodule.mul_induction_on hf (fun u hu v hv => ?_) ?_
    · rw [Ideal.mem_span_pair] at hu hv
      obtain ⟨a₁, b₁, rfl⟩ := hu
      obtain ⟨a₂, b₂, rfl⟩ := hv
      refine ⟨a₁ * a₂, a₁ * b₂ + b₁ * a₂, b₁ * b₂, ?_⟩
      ring
    · rintro x y ⟨A₁, B₁, C₁, rfl⟩ ⟨A₂, B₂, C₂, rfl⟩
      refine ⟨A₁ + A₂, B₁ + B₂, C₁ + C₂, ?_⟩
      ring
  · rintro ⟨A, B, C', rfl⟩
    have hpI : C p ∈ I := Ideal.subset_span (Set.mem_insert _ _)
    have hgI : g ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [pow_two]
    exact (I * I).add_mem
      ((I * I).add_mem
        ((I * I).mul_mem_right _ (by rw [pow_two]; exact Ideal.mul_mem_mul hpI hpI))
        ((I * I).mul_mem_right _ (Ideal.mul_mem_mul hpI hgI)))
      ((I * I).mul_mem_right _ (by rw [pow_two]; exact Ideal.mul_mem_mul hgI hgI))

private theorem notMem_span_sq_iff_of_factorization {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {f M : ℤ[X]} {g : ι → ℤ[X]} {e : ι → ℕ}
    (hg_monic : ∀ i, (g i).Monic)
    (hg_irred : ∀ i, Irreducible ((g i).map (Int.castRingHom (ZMod p))))
    (hg_inj : Function.Injective (fun i => (g i).map (Int.castRingHom (ZMod p))))
    (he_pos : ∀ i, 0 < e i) (hM : C (p : ℤ) * M = f - ∏ i, g i ^ e i) (i : ι) :
    f ∉ (Ideal.span ({C (p : ℤ), g i} : Set ℤ[X])) ^ 2 ↔
      e i = 1 ∨ ¬ (g i).map (Int.castRingHom (ZMod p)) ∣ M.map (Int.castRingHom (ZMod p)) := by
  classical
  let π : ℤ[X] →+* (ZMod p)[X] := Polynomial.mapRingHom (Int.castRingHom (ZMod p))
  have hπ_p : π (C (p : ℤ)) = 0 := by
    simp [π]
  have hf_map : π f = ∏ j, π (g j) ^ e j := by
    have h0 : π (C (p : ℤ) * M) = 0 := by
      rw [RingHom.map_mul, hπ_p, zero_mul]
    rw [hM, RingHom.map_sub, sub_eq_zero, map_prod] at h0
    simpa only [RingHom.map_pow] using h0
  by_cases hei : e i = 1
  · simp only [hei, true_or, iff_true]
    intro hfmem
    rw [mem_span_pair_sq_iff] at hfmem
    obtain ⟨A, B, C', hABC⟩ := hfmem
    have hsq_dvd : π (g i) ^ 2 ∣ π f := by
      have hmap := congrArg π hABC
      simp only [RingHom.map_add, RingHom.map_mul, RingHom.map_pow, hπ_p, zero_pow two_ne_zero,
        zero_mul, add_zero, zero_add] at hmap
      exact ⟨π C', hmap⟩
    have hprod_split : π f = π (g i) * ∏ j ∈ Finset.univ.erase i, π (g j) ^ e j := by
      rw [hf_map, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hei, pow_one]
    have hdvd_erase : π (g i) ∣ ∏ j ∈ Finset.univ.erase i, π (g j) ^ e j := by
      obtain ⟨q, hq⟩ := hsq_dvd
      rw [hprod_split, pow_two, mul_assoc] at hq
      exact ⟨q, mul_left_cancel₀ (hg_irred i).ne_zero hq⟩
    have hprime : Prime (π (g i)) := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hg_irred i)
    obtain ⟨j, hj_mem, hj_dvd⟩ := (Prime.dvd_finsetProd_iff hprime _).mp hdvd_erase
    have hj_dvd1 : π (g i) ∣ π (g j) := hprime.dvd_of_dvd_pow hj_dvd
    have hassoc : Associated (π (g i)) (π (g j)) :=
      (hg_irred i).associated_of_dvd (hg_irred j) hj_dvd1
    have heq : π (g i) = π (g j) :=
      Polynomial.eq_of_monic_of_associated ((hg_monic i).map _) ((hg_monic j).map _) hassoc
    exact (Finset.mem_erase.mp hj_mem).1 (hg_inj heq).symm
  · simp only [hei, false_or]
    have hei2 : 2 ≤ e i := by have := he_pos i; omega
    have hprod_mem : ∏ j, g j ^ e j ∈ (Ideal.span ({C (p : ℤ), g i} : Set ℤ[X])) ^ 2 := by
      have hg2 : g i ^ 2 ∈ (Ideal.span ({C (p : ℤ), g i} : Set ℤ[X])) ^ 2 := by
        rw [mem_span_pair_sq_iff]
        exact ⟨0, 0, 1, by ring⟩
      have hdvd_g2 : g i ^ 2 ∣ ∏ j, g j ^ e j :=
        dvd_trans (pow_dvd_pow (g i) hei2)
          (Finset.dvd_prod_of_mem (fun j => g j ^ e j) (Finset.mem_univ i))
      obtain ⟨q, hq⟩ := hdvd_g2
      rw [hq]
      exact Ideal.mul_mem_right q _ hg2
    have hf_eq : f = ∏ j, g j ^ e j + C (p : ℤ) * M := by linear_combination -hM
    have hmem_iff : f ∈ (Ideal.span ({C (p : ℤ), g i} : Set ℤ[X])) ^ 2 ↔
        C (p : ℤ) * M ∈ (Ideal.span ({C (p : ℤ), g i} : Set ℤ[X])) ^ 2 := by
      rw [hf_eq]
      exact Ideal.add_mem_iff_right _ hprod_mem
    rw [not_iff_not, hmem_iff, mem_span_pair_sq_iff]
    constructor
    · rintro ⟨A, B, C', hABC⟩
      have hC'_map : π C' = 0 := by
        have hmap := congrArg π hABC
        simp only [RingHom.map_add, RingHom.map_mul, RingHom.map_pow, hπ_p, zero_mul,
          zero_pow two_ne_zero, add_zero, zero_add] at hmap
        exact (mul_eq_zero.mp hmap.symm).resolve_left (pow_ne_zero 2 (hg_irred i).ne_zero)
      have hC'_dvd : (p : ℤ[X]) ∣ C' :=
        (Polynomial.map_intCastRingHom_zmod_eq_zero_iff (n := p) C').mp hC'_map
      obtain ⟨C'', hC''⟩ := hC'_dvd
      have hp0 : C (p : ℤ) ≠ 0 := C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      have hM_eq : M = C (p : ℤ) * A + g i * (B + g i * C'') := by
        apply mul_left_cancel₀ hp0
        calc
          C (p : ℤ) * M = C (p : ℤ) ^ 2 * A + C (p : ℤ) * g i * B + g i ^ 2 * C' := hABC
          _ = C (p : ℤ) ^ 2 * A + C (p : ℤ) * g i * B + g i ^ 2 * (C (p : ℤ) * C'') := by
                rw [hC'', C_eq_natCast]
          _ = C (p : ℤ) * (C (p : ℤ) * A + g i * (B + g i * C'')) := by ring
      refine ⟨π (B + g i * C''), ?_⟩
      have hmap := congrArg π hM_eq
      simp only [RingHom.map_add, RingHom.map_mul, hπ_p, zero_mul, zero_add] at hmap
      simpa [π] using hmap
    · intro hdvd
      obtain ⟨Q, D, hQD⟩ := Polynomial.exists_eq_mul_add_C_mul_of_map_zmod_dvd hdvd
      refine ⟨D, Q, 0, ?_⟩
      calc
        C (p : ℤ) * M = C (p : ℤ) * (g i * Q + C (p : ℤ) * D) := by rw [hQD]
        _ = C (p : ℤ) ^ 2 * D + C (p : ℤ) * g i * Q + g i ^ 2 * 0 := by ring

private noncomputable def liftMonic {p : ℕ} (q : (ZMod p)[X]) : ℤ[X] :=
  (X : ℤ[X]) ^ q.natDegree +
    ∑ k ∈ Finset.range q.natDegree, C ((q.coeff k).val : ℤ) * (X : ℤ[X]) ^ k

private theorem monic_liftMonic {p : ℕ} (q : (ZMod p)[X]) : (liftMonic q).Monic := by
  rw [liftMonic]
  refine monic_X_pow_add ?_
  refine (degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro k hk
  refine (degree_C_mul_X_pow_le k _).trans_lt ?_
  exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk)

private theorem map_liftMonic {p : ℕ} [NeZero p] (q : (ZMod p)[X]) (hq : q.Monic) :
    (liftMonic q).map (Int.castRingHom (ZMod p)) = q := by
  rw [liftMonic, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  conv_rhs => rw [hq.as_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **Dedekind's index criterion (three-way equivalence).** For an integral primitive element `θ`
with minimal polynomial `f = minpoly ℤ θ`, a prime `p`, and a factorization
`f mod p = ∏ i, (g i mod p) ^ e i` into distinct monic irreducibles with `e i > 0` and
`p * M = f - ∏ i, g i ^ e i`, the following are equivalent:
1. `p ∤ [𝓞 K : ℤ[θ]]`;
2. for every `i`, either `e i = 1` or `(g i mod p) ∤ (M mod p)`;
3. for every `i`, `f ∉ ⟨p, g i⟩²`. -/
theorem dedekind_criterion_tfae {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {g : ι → ℤ[X]} {e : ι → ℕ} {M : ℤ[X]}
    (hg_monic : ∀ i, (g i).Monic)
    (hg_irred : ∀ i, Irreducible ((g i).map (Int.castRingHom (ZMod p))))
    (hg_inj : Function.Injective (fun i => (g i).map (Int.castRingHom (ZMod p))))
    (he_pos : ∀ i, 0 < e i)
    (hM : C (p : ℤ) * M = minpoly ℤ θ.1 - ∏ i, g i ^ e i) :
    List.TFAE
      [ ¬ p ∣ θ.index,
        ∀ i, e i = 1 ∨ ¬ (g i).map (Int.castRingHom (ZMod p)) ∣ M.map (Int.castRingHom (ZMod p)),
        ∀ i, minpoly ℤ θ.1 ∉ (Ideal.span ({C (p : ℤ), g i} : Set ℤ[X])) ^ 2 ] := by
  have h12 :
      ¬ p ∣ θ.index ↔
        ∀ i, e i = 1 ∨
          ¬ (g i).map (Int.castRingHom (ZMod p)) ∣ M.map (Int.castRingHom (ZMod p)) :=
    θ.not_dvd_index_iff hg_irred (fun i => (hg_monic i).map _) hg_inj he_pos (fun _ => rfl) hM
  have h23 :
      (∀ i, e i = 1 ∨
          ¬ (g i).map (Int.castRingHom (ZMod p)) ∣ M.map (Int.castRingHom (ZMod p))) ↔
        ∀ i, minpoly ℤ θ.1 ∉ (Ideal.span ({C (p : ℤ), g i} : Set ℤ[X])) ^ 2 := by
    refine forall_congr' fun i => ?_
    exact (notMem_span_sq_iff_of_factorization hg_monic hg_irred hg_inj he_pos hM i).symm
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Equivalence between (i) `p ∤ [𝓞 K : ℤ[θ]]` and (ii) the divisibility condition in Dedekind's
index criterion. -/
theorem not_dvd_index_iff_forall_eq_one_or_not_dvd_map {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {g : ι → ℤ[X]} {e : ι → ℕ} {M : ℤ[X]}
    (hg_monic : ∀ i, (g i).Monic)
    (hg_irred : ∀ i, Irreducible ((g i).map (Int.castRingHom (ZMod p))))
    (hg_inj : Function.Injective (fun i => (g i).map (Int.castRingHom (ZMod p))))
    (he_pos : ∀ i, 0 < e i)
    (hM : C (p : ℤ) * M = minpoly ℤ θ.1 - ∏ i, g i ^ e i) :
    ¬ p ∣ θ.index ↔
      ∀ i, e i = 1 ∨ ¬ (g i).map (Int.castRingHom (ZMod p)) ∣ M.map (Int.castRingHom (ZMod p)) :=
  (dedekind_criterion_tfae θ hg_monic hg_irred hg_inj he_pos hM).out 1 2

/-- Equivalence between (i) `p ∤ [𝓞 K : ℤ[θ]]` and (iii) the squared-ideal condition in
Dedekind's index criterion. -/
theorem not_dvd_index_iff_forall_notMem_span_sq {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {g : ι → ℤ[X]} {e : ι → ℕ} {M : ℤ[X]}
    (hg_monic : ∀ i, (g i).Monic)
    (hg_irred : ∀ i, Irreducible ((g i).map (Int.castRingHom (ZMod p))))
    (hg_inj : Function.Injective (fun i => (g i).map (Int.castRingHom (ZMod p))))
    (he_pos : ∀ i, 0 < e i)
    (hM : C (p : ℤ) * M = minpoly ℤ θ.1 - ∏ i, g i ^ e i) :
    ¬ p ∣ θ.index ↔
      ∀ i, minpoly ℤ θ.1 ∉ (Ideal.span ({C (p : ℤ), g i} : Set ℤ[X])) ^ 2 :=
  (dedekind_criterion_tfae θ hg_monic hg_irred hg_inj he_pos hM).out 1 3

/-- Equivalence between (ii) the divisibility condition and (iii) the squared-ideal condition in
Dedekind's index criterion. -/
theorem forall_eq_one_or_not_dvd_map_iff_forall_notMem_span_sq {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {g : ι → ℤ[X]} {e : ι → ℕ} {M : ℤ[X]}
    (hg_monic : ∀ i, (g i).Monic)
    (hg_irred : ∀ i, Irreducible ((g i).map (Int.castRingHom (ZMod p))))
    (hg_inj : Function.Injective (fun i => (g i).map (Int.castRingHom (ZMod p))))
    (he_pos : ∀ i, 0 < e i)
    (hM : C (p : ℤ) * M = minpoly ℤ θ.1 - ∏ i, g i ^ e i) :
    (∀ i, e i = 1 ∨ ¬ (g i).map (Int.castRingHom (ZMod p)) ∣ M.map (Int.castRingHom (ZMod p))) ↔
      ∀ i, minpoly ℤ θ.1 ∉ (Ideal.span ({C (p : ℤ), g i} : Set ℤ[X])) ^ 2 :=
  (dedekind_criterion_tfae θ hg_monic hg_irred hg_inj he_pos hM).out 2 3

/-- **Factorization-free Dedekind criterion.** A prime `p` does not divide `[𝓞 K : ℤ[θ]]` if and
only if `minpoly ℤ θ ∉ ⟨p, g⟩²` for every monic `g : ℤ[X]` whose reduction modulo `p` is an
irreducible divisor of `(minpoly ℤ θ) mod p`. -/
theorem not_dvd_index_iff_forall_monic_notMem_span_sq
    {K : Type*} [Field K] [NumberField K]
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime] :
    ¬ p ∣ θ.index ↔
      ∀ g : ℤ[X], g.Monic → Irreducible (g.map (Int.castRingHom (ZMod p))) →
        g.map (Int.castRingHom (ZMod p)) ∣ (minpoly ℤ θ.1).map (Int.castRingHom (ZMod p)) →
        minpoly ℤ θ.1 ∉ (Ideal.span ({C (p : ℤ), g} : Set ℤ[X])) ^ 2 := by
  classical
  let f : ℤ[X] := minpoly ℤ θ.1
  let fbar : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
  have hf_monic : f.Monic := minpoly.monic θ.1.isIntegral
  have hfbar_monic : fbar.Monic := hf_monic.map _
  have hfbar_ne : fbar ≠ 0 := hfbar_monic.ne_zero
  let nf := UniqueFactorizationMonoid.normalizedFactors fbar
  let s : Finset (ZMod p)[X] := nf.toFinset
  let ι := { q : (ZMod p)[X] // q ∈ s }
  have hmem_spec : ∀ i : ι, Irreducible i.1 ∧ i.1.Monic ∧ i.1 ∣ fbar := fun i =>
    (Polynomial.mem_normalizedFactors_iff hfbar_ne).mp (Multiset.mem_toFinset.mp i.2)
  let g : ι → ℤ[X] := fun i => liftMonic i.1
  let e : ι → ℕ := fun i => nf.count i.1
  have hg_monic : ∀ i, (g i).Monic := fun i => monic_liftMonic i.1
  have hg_map : ∀ i, (g i).map (Int.castRingHom (ZMod p)) = i.1 := fun i =>
    map_liftMonic i.1 (hmem_spec i).2.1
  have hg_irred : ∀ i, Irreducible ((g i).map (Int.castRingHom (ZMod p))) := fun i => by
    rw [hg_map i]
    exact (hmem_spec i).1
  have hg_inj : Function.Injective (fun i => (g i).map (Int.castRingHom (ZMod p))) := by
    intro i j hij
    change (g i).map (Int.castRingHom (ZMod p)) = (g j).map (Int.castRingHom (ZMod p)) at hij
    rw [hg_map i, hg_map j] at hij
    exact Subtype.ext hij
  have he_pos : ∀ i, 0 < e i := fun i =>
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp i.2)
  have hfact : fbar = ∏ i : ι, ((g i).map (Int.castRingHom (ZMod p))) ^ e i := by
    have hprod_nf : nf.prod = fbar := by
      simpa [hfbar_monic.leadingCoeff] using Polynomial.leadingCoeff_mul_prod_normalizedFactors fbar
    calc
      fbar = nf.prod := hprod_nf.symm
      _ = ∏ q ∈ s, q ^ nf.count q := (Finset.prod_multiset_count nf)
      _ = ∏ i : ι, i.1 ^ e i := (Finset.prod_coe_sort s (fun q => q ^ nf.count q)).symm
      _ = ∏ i : ι, ((g i).map (Int.castRingHom (ZMod p))) ^ e i := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hg_map i]
  obtain ⟨M, hM⟩ := Polynomial.exists_C_mul_eq_sub_of_map_zmod_eq (n := p) (G := f)
    (G' := ∏ i : ι, g i ^ e i) (by
      rw [Polynomial.map_prod]
      simpa only [Polynomial.map_pow] using hfact)
  have htfae := not_dvd_index_iff_forall_notMem_span_sq θ hg_monic hg_irred hg_inj he_pos hM
  rw [htfae]
  constructor
  · intro hall h hm hirr hdvd
    change h.map (Int.castRingHom (ZMod p)) ∣ fbar at hdvd
    have hprime : Prime (h.map (Int.castRingHom (ZMod p))) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    rw [hfact] at hdvd
    obtain ⟨i, -, hi_dvd⟩ := (Prime.dvd_finsetProd_iff hprime _).mp hdvd
    have hi_dvd1 : h.map (Int.castRingHom (ZMod p)) ∣ (g i).map (Int.castRingHom (ZMod p)) :=
      hprime.dvd_of_dvd_pow hi_dvd
    have hassoc : Associated (h.map (Int.castRingHom (ZMod p)))
        ((g i).map (Int.castRingHom (ZMod p))) :=
      hirr.associated_of_dvd (hg_irred i) hi_dvd1
    have heq_map : h.map (Int.castRingHom (ZMod p)) = (g i).map (Int.castRingHom (ZMod p)) :=
      Polynomial.eq_of_monic_of_associated (hm.map _) ((hg_monic i).map _) hassoc
    obtain ⟨D, hD⟩ := Polynomial.exists_C_mul_eq_sub_of_map_zmod_eq (n := p) heq_map
    have hx1 : h = g i + C (p : ℤ) * D := by
      calc
        h = g i + (h - g i) := (add_sub_cancel _ _).symm
        _ = g i + C (p : ℤ) * D := by rw [hD]
    have hx2 : g i = h - C (p : ℤ) * D := by
      calc
        g i = h - (h - g i) := (sub_sub_self _ _).symm
        _ = h - C (p : ℤ) * D := by rw [hD]
    have hspan_eq : Ideal.span ({C (p : ℤ), h} : Set ℤ[X]) =
        Ideal.span ({C (p : ℤ), g i} : Set ℤ[X]) := by
      apply le_antisymm <;> rw [Ideal.span_le]
      · rintro x (rfl | rfl)
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · rw [hx1]
          exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      · rintro x (rfl | rfl)
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · rw [hx2]
          exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    rw [hspan_eq]
    exact hall i
  · intro hall i
    refine hall (g i) (hg_monic i) (hg_irred i) ?_
    change (g i).map (Int.castRingHom (ZMod p)) ∣ fbar
    rw [hfact]
    exact dvd_trans (dvd_pow_self _ (he_pos i).ne')
      (Finset.dvd_prod_of_mem (fun j => ((g j).map (Int.castRingHom (ZMod p))) ^ e j)
        (Finset.mem_univ i))

end DedekindCriterion

end Papers.arxiv_2402_10131
