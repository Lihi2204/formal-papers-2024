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

public import Papers.arxiv_2410_00870.DegreeAndSquares
public import Papers.arxiv_2410_00870.TransitiveGroups

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quartic Galois Group Classification and Sextic Discriminant and Cubic Factorization

This module formalizes the Kappe–Warren Galois group classification for irreducible biquadratic
quartic polynomials `g₄(x) = x⁴ + a x² + b ∈ ℚ[x]`, together with the discriminant formula,
Cavallo discriminant invariant `d = 3(4b - a²)`, rational cube predicate, and Cavallo cubic
splitting factorization for `g₆(x) = x⁶ + a x³ + b ∈ ℚ[x]`.

## Main declarations

- `quarticBiquad_discr_eq`, `isSquare_discr_quarticBiquad_iff`: discriminant formula for `g₄`.
- `hasPermGaloisGroup_quarticBiquad_4T1_iff`, `hasPermGaloisGroup_quarticBiquad_4T2_iff`,
  `hasPermGaloisGroup_quarticBiquad_4T3_iff`: Kappe–Warren classification for `g₄`.
- `cavalloDiscr`, `cavalloDiscr_def`, `IsCube`, `isCube_iff`: Cavallo discriminant parameter and
  rational cube predicate.
- `sexticTrinomial_discr_eq`, `isSquare_discr_sexticTrinomial_iff`: discriminant formula and
  square-discriminant criterion for `g₆`.
- `cavalloCubic_eq_prod`: factorization of `r(x) = x³ - 3bx + ab` in terms of cube roots of the
  quadratic roots of `x² + a x + b`.

## Source correspondence

Corresponds to `dodecics-v2.tex` (`arXiv:2410.00870v3`),
Section `\label{prelim}`, Propositions `\label{g4}` and `\label{g6}`, lines 108–126.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_00870

open Polynomial Equiv Equiv.Perm MulAction
open scoped IntermediateField

/-! ### 1. Kappe–Warren classification for `g₄(x) = x⁴ + a x² + b` -/

/-- Exact discriminant formula for `quarticBiquad a b`:
`disc(x⁴ + a x² + b) = 16 · b · (a² - 4 b)²`. -/
theorem quarticBiquad_discr_eq (a b : ℚ) :
    (quarticBiquad a b).discr = 16 * b * (a ^ 2 - 4 * b) ^ 2 := by
  set g := quarticBiquad a b
  have hdeg : g.natDegree = 4 := natDegree_quarticBiquad a b
  have hm_le : g.natDegree ≤ 4 := hdeg.le
  have hmon : g.Monic := monic_quarticBiquad a b
  have hdeg_pos : 0 < g.degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]
    exact by decide
  have hderiv : g.derivative = C 2 * (X * (C 2 * X ^ 2 + C a)) := by
    dsimp [g]
    rw [quarticBiquad_def]
    simp only [derivative_add, derivative_X_pow, Nat.cast_ofNat, derivative_mul, derivative_C,
      zero_mul, zero_add]
    have h4 : (C 4 : ℚ[X]) = C 2 * C 2 := by rw [← map_mul]; norm_num
    rw [h4]
    ring
  have hres_deriv := resultant_deriv hdeg_pos
  rw [hdeg, hmon.leadingCoeff] at hres_deriv
  have hsign : ((-1 : ℚ) ^ (4 * (4 - 1) / 2)) * 1 * g.discr = g.discr := by norm_num
  rw [hsign] at hres_deriv
  have hlin_deg : (C 2 * X ^ 2 + C a : ℚ[X]).natDegree = 2 := by compute_degree!
  have hprod_deg : (X * (C 2 * X ^ 2 + C a) : ℚ[X]).natDegree = 3 := by
    rw [natDegree_mul X_ne_zero (by intro h0; simp [h0] at hlin_deg), natDegree_X, hlin_deg]
  have hres1 : g.resultant (C 2 * (X * (C 2 * X ^ 2 + C a))) 4 3 =
      2 ^ 4 * g.resultant (X * (C 2 * X ^ 2 + C a)) 4 3 :=
    resultant_C_mul_right g (X * (C 2 * X ^ 2 + C a)) 4 3 2
  have hres2 : g.resultant (X * (C 2 * X ^ 2 + C a)) 4 3 =
      g.resultant X 4 1 * g.resultant (C 2 * X ^ 2 + C a) 4 2 := by
    have h3 : (3 : ℕ) = (X : ℚ[X]).natDegree + (C 2 * X ^ 2 + C a : ℚ[X]).natDegree := by
      rw [natDegree_X, hlin_deg]
    rw [h3]
    have hm := resultant_mul_right g X (C 2 * X ^ 2 + C a) 4 hm_le
    simpa only [natDegree_X, hlin_deg] using hm
  have hres3 : g.resultant X 4 1 = b := by
    have hX1 : (X : ℚ[X]) = X ^ 1 := (pow_one X).symm
    rw [hX1, resultant_X_pow_right g 4 1 hm_le]
    have hc0 : g.coeff 0 = b := by dsimp [g]; rw [quarticBiquad_def]; simp
    rw [hc0, pow_one]; norm_num
  have hdiv : g = C (b - a ^ 2 / 4) +
      (C 2 * X ^ 2 + C a) * (C (1 / 2) * X ^ 2 + C (a / 4)) := by
    dsimp [g]
    rw [quarticBiquad_def]
    have hmul : (C 2 * X ^ 2 + C a) * (C (1 / 2) * X ^ 2 + C (a / 4)) =
        (C 2 * C (1 / 2)) * X ^ 4 + (C 2 * C (a / 4) + C a * C (1 / 2)) * X ^ 2 +
          C a * C (a / 4) := by ring
    rw [hmul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_mul]
    rw [show (2 : ℚ) * (1 / 2) = 1 by norm_num,
      show (2 : ℚ) * (a / 4) + a * (1 / 2) = a by ring, map_one, one_mul]
    have hb_eq : C (b - a ^ 2 / 4) + C (a * (a / 4)) = C b := by rw [← map_add]; congr 1; ring
    linear_combination -hb_eq
  have hp_deg : (C (1 / 2) * X ^ 2 + C (a / 4) : ℚ[X]).natDegree + 2 ≤ 4 := by
    have hq2 : (C (1 / 2) * X ^ 2 + C (a / 4) : ℚ[X]).natDegree ≤ 2 := by compute_degree!
    omega
  have hres4 : g.resultant (C 2 * X ^ 2 + C a) 4 2 = (a ^ 2 - 4 * b) ^ 2 := by
    conv_lhs => rw [hdiv]
    rw [resultant_add_mul_left (C (b - a ^ 2 / 4)) (C 2 * X ^ 2 + C a)
      (C (1 / 2) * X ^ 2 + C (a / 4)) 4 2 hp_deg hlin_deg.le, resultant_C_left]
    have hc2 : (C 2 * X ^ 2 + C a : ℚ[X]).coeff 2 = 2 := by simp
    rw [hc2]
    ring
  rw [← hres_deriv, hderiv, hres1, hres2, hres3, hres4]
  ring

/-- For an irreducible rational biquadratic quartic `g₄(x) = x⁴ + a x² + b`, `disc(g₄)` is a
rational square if and only if `b` is a rational square. -/
theorem isSquare_discr_quarticBiquad_iff {a b : ℚ}
    (hirr : Irreducible (quarticBiquad a b)) :
    IsSquare (quarticBiquad a b).discr ↔ IsSquare b := by
  obtain ⟨-, hd, -⟩ := ne_zero_of_irreducible_quarticBiquad hirr
  rw [quarticBiquad_discr_eq]
  set c : ℚ := 4 * (a ^ 2 - 4 * b)
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) hd
  have hrew : 16 * b * (a ^ 2 - 4 * b) ^ 2 = b * c ^ 2 := by dsimp [c]; ring
  rw [hrew]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u / c, ?_⟩
    field_simp [hc]
    linarith [show u * u = u ^ 2 by ring, show c * c = c ^ 2 by ring]
  · rintro ⟨u, rfl⟩
    exact ⟨u * c, by ring⟩

/-- The `D₄` resolvent cubic of `quarticBiquad a b` has the rational root `a`. -/
private lemma exists_isRoot_resolvent_quarticBiquad (a b : ℚ) :
    ∃ r : ℚ, (TauCeti.quarticD4Spec.specialize ℚ (quarticBiquad a b)).IsRoot r := by
  refine ⟨a, ?_⟩
  have heq : quarticBiquad a b = X ^ 4 + C a * X ^ 2 + C 0 * X + C b := by
    rw [quarticBiquad_def]; simp
  rw [heq, TauCeti.quarticD4Spec_specialize_depressed, TauCeti.resolventCubic_def, IsRoot.def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  ring

/-- Over an extension `E` containing a square root `δ` of `(quarticBiquad a b).discr`,
`quarticBiquad a b` becomes reducible over `TauCeti.discrField (quarticBiquad a b) E` if and only
if `b * (a ^ 2 - 4 * b)` is a rational square. -/
private lemma not_irreducible_map_discrField_quarticBiquad_iff {a b : ℚ}
    (hirr : Irreducible (quarticBiquad a b))
    {E : Type*} [Field E] [Algebra ℚ E] {δ : E}
    (hδ : δ ^ 2 = algebraMap ℚ E (quarticBiquad a b).discr) :
    ¬ Irreducible ((quarticBiquad a b).map
        (algebraMap ℚ (TauCeti.discrField (quarticBiquad a b) E))) ↔
      IsSquare (b * (a ^ 2 - 4 * b)) := by
  let g₄ := quarticBiquad a b
  let K := TauCeti.discrField g₄ E
  obtain ⟨hb_ne, hd_ne, -⟩ := ne_zero_of_irreducible_quarticBiquad hirr
  have hnot_sq_d : ¬ IsSquare (a ^ 2 - 4 * b) := by
    rintro ⟨c, hc⟩
    have hb : b = ((a + c) / 2) * ((a - c) / 2) := by linear_combination -hc / 4
    have hfac : quarticBiquad a b = (X ^ 2 + C ((a + c) / 2)) * (X ^ 2 + C ((a - c) / 2)) := by
      rw [quarticBiquad_def]
      have ha : C a = C ((a + c) / 2) + C ((a - c) / 2) := by rw [← C_add]; congr 1; ring
      have hbc : C b = C ((a + c) / 2) * C ((a - c) / 2) := by rw [← C_mul, hb]
      rw [ha, hbc]; ring
    rw [hfac] at hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · have h0 := natDegree_eq_zero_of_isUnit hu
      have h2 : (X ^ 2 + C ((a + c) / 2) : ℚ[X]).natDegree = 2 := by compute_degree!
      omega
    · have h0 := natDegree_eq_zero_of_isUnit hu
      have h2 : (X ^ 2 + C ((a - c) / 2) : ℚ[X]).natDegree = 2 := by compute_degree!
      omega
  have hK_adj : K = ℚ⟮δ⟯ := TauCeti.discrField_eq_adjoin_simple hδ
  let δK : K := ⟨δ, hK_adj ▸ IntermediateField.mem_adjoin_simple_self ℚ δ⟩
  have hδK : δK ^ 2 = algebraMap ℚ K g₄.discr := by
    apply Subtype.ext
    simpa [δK] using hδ
  have hdiscr_K : algebraMap ℚ K g₄.discr =
      algebraMap ℚ K b * (algebraMap ℚ K (4 * (a ^ 2 - 4 * b))) ^ 2 := by
    rw [quarticBiquad_discr_eq]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have hc_ne : algebraMap ℚ K (4 * (a ^ 2 - 4 * b)) ≠ 0 := by
    rw [map_ne_zero_iff _ (algebraMap ℚ K).injective]
    exact mul_ne_zero (by norm_num) hd_ne
  obtain ⟨β, hβ_sq, hδ_eq⟩ : ∃ β : K,
      β ^ 2 = algebraMap ℚ K b ∧ δK = algebraMap ℚ K (4 * (a ^ 2 - 4 * b)) * β := by
    refine ⟨δK / algebraMap ℚ K (4 * (a ^ 2 - 4 * b)), ?_, ?_⟩
    · rw [div_pow, hδK, hdiscr_K, mul_div_cancel_right₀ _ (pow_ne_zero 2 hc_ne)]
    · rw [mul_div_cancel₀ _ hc_ne]
  have hβ_ne : β ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hβ_sq
    exact hb_ne ((algebraMap ℚ K).injective (hβ_sq.symm.trans (map_zero _).symm))
  constructor
  · intro hred
    by_cases hbsq : IsSquare b
    · rcases hbsq with ⟨u, hu⟩
      have hK_eq_bot : K = ⊥ := (TauCeti.discrField_eq_bot_iff hδ).mpr
        ((isSquare_discr_quarticBiquad_iff hirr).mpr ⟨u, hu⟩)
      exfalso
      change ¬ Irreducible (g₄.map (algebraMap ℚ K)) at hred
      have hirr_bot : Irreducible (g₄.map (algebraMap ℚ (⊥ : IntermediateField ℚ E))) := by
        have hbij : Function.Bijective (algebraMap ℚ (⊥ : IntermediateField ℚ E)) :=
          ⟨(algebraMap ℚ _).injective, fun ⟨_, q, hq⟩ ↦ ⟨q, Subtype.ext (by simpa using hq)⟩⟩
        exact (MulEquiv.irreducible_iff
          (Polynomial.mapEquiv
            (RingEquiv.ofBijective (algebraMap ℚ (⊥ : IntermediateField ℚ E)) hbij)).toMulEquiv).mpr
          hirr
      rw [hK_eq_bot] at hred
      exact hred hirr_bot
    · have hβ_not_rat : ∀ q : ℚ, β ≠ algebraMap ℚ K q := by
        intro q hq
        apply hbsq
        refine ⟨q, (algebraMap ℚ K).injective ?_⟩
        rw [map_mul, ← sq, ← hq, hβ_sq]
      have hK_span : ∀ z : K, ∃ x y : ℚ, z = algebraMap ℚ K x + algebraMap ℚ K y * β := by
        have hnorm_ne : ∀ x y : ℚ, (x, y) ≠ (0, 0) → x ^ 2 - y ^ 2 * b ≠ 0 := by
          intro x y hxy h0
          by_cases hy : y = 0
          · subst hy
            have hx0 : x = 0 := by nlinarith
            exact hxy (Prod.ext hx0 rfl)
          · apply hbsq
            refine ⟨x / y, ?_⟩
            field_simp [hy]
            linarith
        let S : IntermediateField ℚ K :=
          { carrier := {w : K | ∃ x y : ℚ, w = algebraMap ℚ K x + algebraMap ℚ K y * β}
            mul_mem' := by
              rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
              refine ⟨x₁ * x₂ + y₁ * y₂ * b, x₁ * y₂ + y₁ * x₂, ?_⟩
              simp only [map_add, map_mul]
              linear_combination (algebraMap ℚ K y₁ * algebraMap ℚ K y₂) * hβ_sq
            one_mem' := ⟨1, 0, by simp⟩
            add_mem' := by
              rintro _ _ ⟨x₁, y₁, rfl⟩ ⟨x₂, y₂, rfl⟩
              refine ⟨x₁ + x₂, y₁ + y₂, ?_⟩
              simp only [map_add]; ring
            zero_mem' := ⟨0, 0, by simp⟩
            algebraMap_mem' := fun q ↦ ⟨q, 0, by simp⟩
            inv_mem' := by
              rintro _ ⟨x, y, rfl⟩
              by_cases hxy : (x, y) = (0, 0)
              · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
                exact ⟨0, 0, by simp⟩
              · have hn : x ^ 2 - y ^ 2 * b ≠ 0 := hnorm_ne x y hxy
                have hnK : algebraMap ℚ K (x ^ 2 - y ^ 2 * b) ≠ 0 :=
                  (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hn
                have hprod : (algebraMap ℚ K x + algebraMap ℚ K y * β) *
                    (algebraMap ℚ K (x / (x ^ 2 - y ^ 2 * b)) +
                      algebraMap ℚ K (-y / (x ^ 2 - y ^ 2 * b)) * β) = 1 := by
                  rw [map_div₀, map_div₀, map_neg]
                  have hnum : (algebraMap ℚ K x + algebraMap ℚ K y * β) *
                      (algebraMap ℚ K x + -algebraMap ℚ K y * β) =
                      algebraMap ℚ K (x ^ 2 - y ^ 2 * b) := by
                    simp only [map_sub, map_pow, map_mul]
                    linear_combination -(algebraMap ℚ K y ^ 2) * hβ_sq
                  calc (algebraMap ℚ K x + algebraMap ℚ K y * β) *
                        (algebraMap ℚ K x / algebraMap ℚ K (x ^ 2 - y ^ 2 * b) +
                          -algebraMap ℚ K y / algebraMap ℚ K (x ^ 2 - y ^ 2 * b) * β)
                      = ((algebraMap ℚ K x + algebraMap ℚ K y * β) *
                          (algebraMap ℚ K x + -algebraMap ℚ K y * β)) /
                          algebraMap ℚ K (x ^ 2 - y ^ 2 * b) := by ring
                    _ = algebraMap ℚ K (x ^ 2 - y ^ 2 * b) /
                          algebraMap ℚ K (x ^ 2 - y ^ 2 * b) := by rw [hnum]
                    _ = 1 := div_self hnK
                rw [inv_eq_of_mul_eq_one_right hprod]
                exact ⟨x / (x ^ 2 - y ^ 2 * b), -y / (x ^ 2 - y ^ 2 * b), rfl⟩ }
        have hδ_in_S : δK ∈ S := ⟨0, 4 * (a ^ 2 - 4 * b), by rw [hδ_eq]; simp⟩
        let S_E : IntermediateField ℚ E :=
          { carrier := {w : E | ∃ hw : w ∈ K, (⟨w, hw⟩ : K) ∈ S}
            mul_mem' := fun ha hb ↦ ⟨K.mul_mem ha.1 hb.1, S.mul_mem ha.2 hb.2⟩
            one_mem' := ⟨K.one_mem, S.one_mem⟩
            add_mem' := fun ha hb ↦ ⟨K.add_mem ha.1 hb.1, S.add_mem ha.2 hb.2⟩
            zero_mem' := ⟨K.zero_mem, S.zero_mem⟩
            algebraMap_mem' := fun q ↦ ⟨K.algebraMap_mem q, by
              dsimp [S]; exact ⟨q, 0, by simp [Subtype.ext_iff]⟩⟩
            inv_mem' := by
              intro x hx
              rcases hx with ⟨hxK, hxS⟩
              exact ⟨K.inv_mem hxK, S.inv_mem hxS⟩ }
        have hK_le_SE : K ≤ S_E := by
          rw [hK_adj, IntermediateField.adjoin_simple_le_iff]
          exact ⟨δK.2, hδ_in_S⟩
        intro z
        exact (hK_le_SE z.2).2
      have hlin_indep : ∀ x y : ℚ,
          algebraMap ℚ K x + algebraMap ℚ K y * β = 0 → x = 0 ∧ y = 0 := by
        intro x y hxy
        have hy0 : y = 0 := by
          by_contra hy
          apply hβ_not_rat (-x / y)
          have hyK : algebraMap ℚ K y ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hy
          rw [map_div₀, map_neg]
          field_simp [hyK]
          linear_combination hxy
        subst hy0
        simp only [map_zero, zero_mul, add_zero, map_eq_zero_iff _ (algebraMap ℚ K).injective]
          at hxy
        exact ⟨hxy, rfl⟩
      have hno_root : ∀ θ : K, aeval θ g₄ ≠ 0 := by
        intro θ hθ
        have hmin_eq : minpoly ℚ θ = g₄ :=
          (minpoly.eq_of_irreducible_of_monic hirr hθ (monic_quarticBiquad a b)).symm
        obtain ⟨x, y, rfl⟩ := hK_span θ
        let p₂ : ℚ[X] := X ^ 2 - C (2 * x) * X + C (x ^ 2 - y ^ 2 * b)
        have hp₂_eval : aeval (algebraMap ℚ K x + algebraMap ℚ K y * β) p₂ = 0 := by
          dsimp [p₂]
          simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_ofNat]
          linear_combination (algebraMap ℚ K y ^ 2) * hβ_sq
        have hp₂_ne : p₂ ≠ 0 := by
          intro h0
          have hlc : p₂.natDegree = 2 := by dsimp [p₂]; compute_degree!
          simp [h0] at hlc
        have hdvd : g₄ ∣ p₂ := hmin_eq ▸ minpoly.dvd ℚ _ hp₂_eval
        have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hp₂_ne
        have hp₂_deg : p₂.natDegree = 2 := by dsimp [p₂]; compute_degree!
        rw [natDegree_quarticBiquad, hp₂_deg] at hdeg_le
        omega
      -- Factor `g₄.map (algebraMap ℚ K)` into two monic quadratics over `K`.
      have hgK_mon : (g₄.map (algebraMap ℚ K)).Monic := (monic_quarticBiquad a b).map _
      have hgK_deg : (g₄.map (algebraMap ℚ K)).natDegree = 4 := by
        rw [natDegree_map, natDegree_quarticBiquad]
      obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor
        (by intro hu; have h0 := natDegree_eq_zero_of_isUnit hu; omega) hgK_mon.ne_zero
      rcases hp_dvd with ⟨q, hq_eq⟩
      have hp_ne0 : p ≠ 0 := hp_irr.ne_zero
      have hq_ne0 : q ≠ 0 := fun h0 ↦ hgK_mon.ne_zero (by rw [hq_eq, h0, mul_zero])
      have hp_deg_ne1 : p.natDegree ≠ 1 := by
        intro hd1
        obtain ⟨θ, hθ⟩ := Polynomial.exists_root_of_natDegree_eq_one hd1
        have hθ_g : aeval θ g₄ = 0 := by
          rw [aeval_def, ← eval_map, hq_eq, eval_mul, hθ, zero_mul]
        exact hno_root θ hθ_g
      have hq_deg_ne1 : q.natDegree ≠ 1 := by
        intro hd1
        obtain ⟨θ, hθ⟩ := Polynomial.exists_root_of_natDegree_eq_one hd1
        have hθ_g : aeval θ g₄ = 0 := by
          rw [aeval_def, ← eval_map, hq_eq, eval_mul, hθ, mul_zero]
        exact hno_root θ hθ_g
      have hp_deg_pos : 0 < p.natDegree :=
        Nat.pos_of_ne_zero fun h0 ↦ hp_irr.not_isUnit (isUnit_iff_degree_eq_zero.mpr
          (by rw [degree_eq_natDegree hp_ne0, h0]; rfl))
      have hq_deg_pos : 0 < q.natDegree := by
        by_contra h0
        have hq_deg0 : q.natDegree = 0 := by omega
        have hq_unit : IsUnit q := isUnit_iff_degree_eq_zero.mpr
          (by rw [degree_eq_natDegree hq_ne0, hq_deg0]; rfl)
        have hassoc : Associated p (g₄.map (algebraMap ℚ K)) := ⟨hq_unit.unit, hq_eq.symm⟩
        exact hred (hassoc.irreducible_iff.mp hp_irr)
      have hsum_deg : p.natDegree + q.natDegree = 4 := by
        rw [← natDegree_mul hp_ne0 hq_ne0, ← hq_eq, hgK_deg]
      have hp_deg2 : p.natDegree = 2 := by omega
      have hq_deg2 : q.natDegree = 2 := by omega
      let p' : K[X] := C p.leadingCoeff⁻¹ * p
      let q' : K[X] := C q.leadingCoeff⁻¹ * q
      have hp'_mon : p'.Monic := by
        dsimp [p']; rw [Monic, leadingCoeff_mul, leadingCoeff_C,
          inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp_ne0)]
      have hq'_mon : q'.Monic := by
        dsimp [q']; rw [Monic, leadingCoeff_mul, leadingCoeff_C,
          inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hq_ne0)]
      have hp'_deg : p'.natDegree = 2 := by
        dsimp [p']
        rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hp_ne0)), hp_deg2]
      have hq'_deg : q'.natDegree = 2 := by
        dsimp [q']
        rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hq_ne0)), hq_deg2]
      have hprod_lc : p.leadingCoeff * q.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hq_eq, hgK_mon.leadingCoeff]
      have hp'q'_eq : g₄.map (algebraMap ℚ K) = p' * q' := by
        dsimp [p', q']
        have h1 : C p.leadingCoeff⁻¹ * p * (C q.leadingCoeff⁻¹ * q) =
            C ((p.leadingCoeff * q.leadingCoeff)⁻¹) * (p * q) := by
          rw [mul_inv, map_mul]; ring
        rw [h1, hprod_lc, inv_one, map_one, one_mul, hq_eq]
      let u₁ : K := p'.coeff 1
      let c₁ : K := p'.coeff 0
      let u₂ : K := q'.coeff 1
      let c₂ : K := q'.coeff 0
      have hp'_form : p' = X ^ 2 + C u₁ * X + C c₁ := by
        ext n
        rcases lt_or_ge n 3 with hn | hn
        · interval_cases n
          · simp [c₁]
          · simp [u₁]
          · simpa [hp'_deg] using hp'_mon.coeff_natDegree
        · have h0 : p'.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          rw [h0]
          simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_C]
          rw [coeff_X_of_ne_one (by omega)]
          have hne2 : n ≠ 2 := by omega
          have hne0 : n ≠ 0 := by omega
          simp [hne2, hne0]
      have hq'_form : q' = X ^ 2 + C u₂ * X + C c₂ := by
        ext n
        rcases lt_or_ge n 3 with hn | hn
        · interval_cases n
          · simp [c₂]
          · simp [u₂]
          · simpa [hq'_deg] using hq'_mon.coeff_natDegree
        · have h0 : q'.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          rw [h0]
          simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_C]
          rw [coeff_X_of_ne_one (by omega)]
          have hne2 : n ≠ 2 := by omega
          have hne0 : n ≠ 0 := by omega
          simp [hne2, hne0]
      have hprod_poly : (X ^ 2 + C u₁ * X + C c₁) * (X ^ 2 + C u₂ * X + C c₂) =
          X ^ 4 + C (u₁ + u₂) * X ^ 3 + C (c₁ + u₁ * u₂ + c₂) * X ^ 2 +
            C (u₁ * c₂ + c₁ * u₂) * X + C (c₁ * c₂) := by
        simp only [map_add, map_mul]
        ring
      have hcoeff3 : u₁ + u₂ = 0 := by
        have h3 := congrArg (fun f : K[X] ↦ f.coeff 3) hp'q'_eq
        rw [hp'_form, hq'_form, hprod_poly] at h3
        dsimp [g₄] at h3; rw [quarticBiquad_def] at h3
        simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
          Polynomial.map_C, coeff_add, coeff_X_pow, coeff_X, coeff_C_mul, coeff_C,
          ↓reduceIte, Nat.reduceEqDiff, mul_one, mul_zero, add_zero, zero_add] at h3
        linear_combination -h3
      have hcoeff2 : c₁ + u₁ * u₂ + c₂ = algebraMap ℚ K a := by
        have h2 := congrArg (fun f : K[X] ↦ f.coeff 2) hp'q'_eq
        rw [hp'_form, hq'_form, hprod_poly] at h2
        dsimp [g₄] at h2; rw [quarticBiquad_def] at h2
        simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
          Polynomial.map_C, coeff_add, coeff_X_pow, coeff_X, coeff_C_mul, coeff_C,
          ↓reduceIte, Nat.reduceEqDiff, mul_one, mul_zero, add_zero, zero_add] at h2
        linear_combination -h2
      have hcoeff1 : u₁ * c₂ + c₁ * u₂ = 0 := by
        have h1 := congrArg (fun f : K[X] ↦ f.coeff 1) hp'q'_eq
        rw [hp'_form, hq'_form, hprod_poly] at h1
        dsimp [g₄] at h1; rw [quarticBiquad_def] at h1
        simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
          Polynomial.map_C, coeff_add, coeff_X_pow, coeff_X, coeff_C_mul, coeff_C,
          ↓reduceIte, Nat.reduceEqDiff, mul_one, mul_zero, add_zero, zero_add] at h1
        linear_combination -h1
      have hcoeff0 : c₁ * c₂ = algebraMap ℚ K b := by
        have h0 := congrArg (fun f : K[X] ↦ f.coeff 0) hp'q'_eq
        rw [hp'_form, hq'_form, hprod_poly] at h0
        dsimp [g₄] at h0; rw [quarticBiquad_def] at h0
        simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
          Polynomial.map_C, coeff_add, coeff_X_pow, coeff_X, coeff_C_mul, coeff_C,
          ↓reduceIte, Nat.reduceEqDiff, mul_zero, add_zero, zero_add] at h0
        linear_combination -h0
      have hu₂_eq : u₂ = -u₁ := eq_neg_of_add_eq_zero_right hcoeff3
      by_cases hu₁0 : u₁ = 0
      · have hdiff_sq : (c₁ - c₂) ^ 2 = algebraMap ℚ K (a ^ 2 - 4 * b) := by
          have hc_sum : c₁ + c₂ = algebraMap ℚ K a := by
            linear_combination hcoeff2 - u₂ * hu₁0
          rw [map_sub, map_pow, map_mul, map_ofNat]
          linear_combination (c₁ + c₂ + algebraMap ℚ K a) * hc_sum - 4 * hcoeff0
        obtain ⟨x, y, hxy⟩ := hK_span (c₁ - c₂)
        have hsq_exp : algebraMap ℚ K (x ^ 2 + y ^ 2 * b - (a ^ 2 - 4 * b)) +
            algebraMap ℚ K (2 * x * y) * β = 0 := by
          have h1 : (algebraMap ℚ K x + algebraMap ℚ K y * β) ^ 2 =
              algebraMap ℚ K (a ^ 2 - 4 * b) := hxy ▸ hdiff_sq
          rw [add_sq, mul_pow, hβ_sq] at h1
          simp only [map_sub, map_add, map_pow, map_mul, map_ofNat] at h1 ⊢
          linear_combination h1
        obtain ⟨hre, him⟩ := hlin_indep _ _ hsq_exp
        have hy_ne : y ≠ 0 := by
          intro hy0
          apply hnot_sq_d
          refine ⟨x, ?_⟩
          linear_combination -hre + y * b * hy0
        have hx0 : x = 0 := by
          have h2xy : 2 * x * y = 0 := him
          rcases mul_eq_zero.mp h2xy with h2x | hy
          · linarith
          · exact absurd hy hy_ne
        refine ⟨y * b, ?_⟩
        linear_combination -b * hre + b * x * hx0
      · exfalso
        have hc₂_eq : c₂ = c₁ := by
          have hmul0 : u₁ * (c₂ - c₁) = 0 := by linear_combination hcoeff1 - c₁ * hu₂_eq
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hu₁0)
        have hc₁_sq : c₁ ^ 2 = β ^ 2 := by
          rw [hβ_sq]; linear_combination hcoeff0 - c₁ * hc₂_eq
        have hu₁_sq : u₁ ^ 2 = 2 * c₁ - algebraMap ℚ K a := by
          linear_combination -hcoeff2 + hc₂_eq + u₁ * hu₂_eq
        obtain ⟨x, y, hxy⟩ := hK_span u₁
        have hc₁_pm : c₁ = β ∨ c₁ = -β := by
          have hfac : (c₁ - β) * (c₁ + β) = 0 := by linear_combination hc₁_sq
          rcases mul_eq_zero.mp hfac with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (add_eq_zero_iff_eq_neg.mp h2)
        rcases hc₁_pm with hc₁_eq | hc₁_eq
        · have hsq_exp : algebraMap ℚ K (x ^ 2 + y ^ 2 * b + a) +
              algebraMap ℚ K (2 * x * y - 2) * β = 0 := by
            have h1 : (algebraMap ℚ K x + algebraMap ℚ K y * β) ^ 2 = 2 * β - algebraMap ℚ K a :=
              hxy ▸ (hc₁_eq ▸ hu₁_sq)
            rw [add_sq, mul_pow, hβ_sq] at h1
            simp only [map_add, map_sub, map_pow, map_mul, map_ofNat] at h1 ⊢
            linear_combination h1
          obtain ⟨hre, him⟩ := hlin_indep _ _ hsq_exp
          have hxy1 : x * y = 1 := by linarith
          apply hnot_sq_d
          refine ⟨2 * b * y ^ 2 + a, ?_⟩
          linear_combination -4 * b * y ^ 2 * hre + 4 * b * (x * y + 1) * hxy1
        · have hsq_exp : algebraMap ℚ K (x ^ 2 + y ^ 2 * b + a) +
              algebraMap ℚ K (2 * x * y + 2) * β = 0 := by
            have h1 : (algebraMap ℚ K x + algebraMap ℚ K y * β) ^ 2 =
                2 * (-β) - algebraMap ℚ K a := hxy ▸ (hc₁_eq ▸ hu₁_sq)
            rw [add_sq, mul_pow, hβ_sq] at h1
            simp only [map_add, map_pow, map_mul, map_ofNat] at h1 ⊢
            linear_combination h1
          obtain ⟨hre, him⟩ := hlin_indep _ _ hsq_exp
          have hxy1 : x * y = -1 := by linarith
          apply hnot_sq_d
          refine ⟨2 * b * y ^ 2 + a, ?_⟩
          linear_combination -4 * b * y ^ 2 * hre + 4 * b * (x * y - 1) * hxy1
  · rintro ⟨w, hw⟩
    let s : K := algebraMap ℚ K w / β
    have hs_sq : s ^ 2 = algebraMap ℚ K (a ^ 2 - 4 * b) := by
      dsimp [s]
      rw [div_pow, hβ_sq, ← map_pow, sq, ← hw, map_mul, mul_div_cancel_left₀ _
        ((map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hb_ne)]
    let c₁ : K := (algebraMap ℚ K a + s) / 2
    let c₂ : K := (algebraMap ℚ K a - s) / 2
    have hfac : g₄.map (algebraMap ℚ K) = (X ^ 2 + C c₁) * (X ^ 2 + C c₂) := by
      dsimp [g₄]; rw [quarticBiquad_def]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
        Polynomial.map_C]
      have hsum : C c₁ + C c₂ = C (algebraMap ℚ K a) := by
        rw [← C_add]; congr 1; dsimp [c₁, c₂]; ring
      have hprod : C c₁ * C c₂ = C (algebraMap ℚ K b) := by
        rw [← C_mul]; congr 1
        have h1 : c₁ * c₂ = ((algebraMap ℚ K a) ^ 2 - s ^ 2) / 4 := by dsimp [c₁, c₂]; ring
        rw [h1, hs_sq, map_sub, map_pow, map_mul, map_ofNat]
        ring
      calc X ^ 4 + C (algebraMap ℚ K a) * X ^ 2 + C (algebraMap ℚ K b)
          = X ^ 4 + (C c₁ + C c₂) * X ^ 2 + C c₁ * C c₂ := by rw [hsum, hprod]
        _ = (X ^ 2 + C c₁) * (X ^ 2 + C c₂) := by ring
    intro hirrK
    rw [hfac] at hirrK
    rcases hirrK.isUnit_or_isUnit rfl with hu | hu
    · have h0 := natDegree_eq_zero_of_isUnit hu
      have h2 : (X ^ 2 + C c₁ : K[X]).natDegree = 2 := by compute_degree!
      omega
    · have h0 := natDegree_eq_zero_of_isUnit hu
      have h2 : (X ^ 2 + C c₂ : K[X]).natDegree = 2 := by compute_degree!
      omega

/-- Helper obtaining a square root of `d` in the splitting field of `X ^ 2 - C d`. -/
private lemma exists_sq_in_splittingField_X_sq_sub_C (d : ℚ) :
    ∃ δ : (X ^ 2 - C d : ℚ[X]).SplittingField,
      δ ^ 2 = algebraMap ℚ (X ^ 2 - C d : ℚ[X]).SplittingField d := by
  let q : ℚ[X] := X ^ 2 - C d
  have hn : q.natDegree = 2 := by dsimp [q]; compute_degree!
  have hdeg : (q.map (algebraMap ℚ q.SplittingField)).degree ≠ 0 := by
    rw [degree_map, Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at hn), hn]
    decide
  obtain ⟨δ, hδ⟩ := (SplittingField.splits q).exists_eval_eq_zero hdeg
  refine ⟨δ, ?_⟩
  dsimp [q] at hδ
  rw [eval_map, eval₂_sub, eval₂_X_pow, eval₂_C] at hδ
  exact sub_eq_zero.mp hδ

/-- An irreducible rational quartic `g₄(x) = x⁴ + a x² + b` has Galois group `4T1` (`group4T1`)
if and only if `b (a² - 4 b)` is a rational square. -/
theorem hasPermGaloisGroup_quarticBiquad_4T1_iff {a b : ℚ}
    (hirr : Irreducible (quarticBiquad a b)) :
    (quarticBiquad a b).HasPermGaloisGroup group4T1 ↔ IsSquare (b * (a ^ 2 - 4 * b)) := by
  have hdeg : (quarticBiquad a b).natDegree = 4 := natDegree_quarticBiquad a b
  have hchar : ringChar ℚ ≠ 2 := by simp
  obtain ⟨δ, hδ⟩ := exists_sq_in_splittingField_X_sq_sub_C (quarticBiquad a b).discr
  rw [group4T1_def, Polynomial.hasPermGaloisGroup_referenceSubgroup_iff,
    TauCeti.hasGaloisLabel_four_zero_iff hchar hδ,
    not_irreducible_map_discrField_quarticBiquad_iff hirr hδ]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hirr, hdeg, h⟩⟩

/-- An irreducible rational quartic `g₄(x) = x⁴ + a x² + b` has Galois group `4T2` (`group4T2`)
if and only if `b` is a rational square. -/
theorem hasPermGaloisGroup_quarticBiquad_4T2_iff {a b : ℚ}
    (hirr : Irreducible (quarticBiquad a b)) :
    (quarticBiquad a b).HasPermGaloisGroup group4T2 ↔ IsSquare b := by
  have hdeg : (quarticBiquad a b).natDegree = 4 := natDegree_quarticBiquad a b
  have hchar : ringChar ℚ ≠ 2 := by simp
  rw [group4T2_def, Polynomial.hasPermGaloisGroup_referenceSubgroup_iff,
    TauCeti.hasGaloisLabel_four_one_iff hchar (monic_quarticBiquad a b),
    isSquare_discr_quarticBiquad_iff hirr]
  exact ⟨fun h ↦ h.2.2.1, fun h ↦ ⟨hirr, hdeg, h, exists_isRoot_resolvent_quarticBiquad a b⟩⟩

/-- An irreducible rational quartic `g₄(x) = x⁴ + a x² + b` has Galois group `4T3` (`group4T3`)
if and only if neither `b` nor `b (a² - 4 b)` is a rational square. -/
theorem hasPermGaloisGroup_quarticBiquad_4T3_iff {a b : ℚ}
    (hirr : Irreducible (quarticBiquad a b)) :
    (quarticBiquad a b).HasPermGaloisGroup group4T3 ↔
      ¬ IsSquare b ∧ ¬ IsSquare (b * (a ^ 2 - 4 * b)) := by
  have hdeg : (quarticBiquad a b).natDegree = 4 := natDegree_quarticBiquad a b
  have hchar : ringChar ℚ ≠ 2 := by simp
  obtain ⟨δ, hδ⟩ := exists_sq_in_splittingField_X_sq_sub_C (quarticBiquad a b).discr
  rw [group4T3_def, Polynomial.hasPermGaloisGroup_referenceSubgroup_iff,
    TauCeti.hasGaloisLabel_four_two_iff hchar (monic_quarticBiquad a b) hδ,
    isSquare_discr_quarticBiquad_iff hirr,
    ← not_iff_not.mpr (not_irreducible_map_discrField_quarticBiquad_iff hirr hδ), not_not]
  exact ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2.2⟩,
    fun h ↦ ⟨hirr, hdeg, h.1, exists_isRoot_resolvent_quarticBiquad a b, h.2⟩⟩

/-! ### 2. Discriminant and Cavallo cubic factorization for `g₆(x) = x⁶ + a x³ + b` -/

/-- Exact discriminant formula for `sexticTrinomial a b`:
`disc(x⁶ + a x³ + b) = (a² - 4 b) · (27 · b · (a² - 4 b))²`. -/
theorem sexticTrinomial_discr_eq (a b : ℚ) :
    (sexticTrinomial a b).discr = (a ^ 2 - 4 * b) * (27 * b * (a ^ 2 - 4 * b)) ^ 2 := by
  set g := sexticTrinomial a b
  have hdeg : g.natDegree = 6 := natDegree_sexticTrinomial a b
  have hm_le : g.natDegree ≤ 6 := hdeg.le
  have hmon : g.Monic := monic_sexticTrinomial a b
  have hdeg_pos : 0 < g.degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]
    exact by decide
  have hderiv : g.derivative = C 3 * (X ^ 2 * (C 2 * X ^ 3 + C a)) := by
    dsimp [g]
    rw [sexticTrinomial_def]
    simp only [derivative_add, derivative_X_pow, Nat.cast_ofNat, derivative_mul, derivative_C,
      zero_mul, zero_add]
    have h6 : (C 6 : ℚ[X]) = C 3 * C 2 := by rw [← map_mul]; norm_num
    rw [h6]
    ring
  have hres_deriv := resultant_deriv hdeg_pos
  rw [hdeg, hmon.leadingCoeff] at hres_deriv
  have hsign : ((-1 : ℚ) ^ (6 * (6 - 1) / 2)) * 1 * g.discr = -g.discr := by norm_num
  rw [hsign] at hres_deriv
  have hlin_deg : (C 2 * X ^ 3 + C a : ℚ[X]).natDegree = 3 := by compute_degree!
  have hprod_deg : (X ^ 2 * (C 2 * X ^ 3 + C a) : ℚ[X]).natDegree = 5 := by
    rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) (by intro h0; simp [h0] at hlin_deg),
      natDegree_X_pow, hlin_deg]
  have hres1 : g.resultant (C 3 * (X ^ 2 * (C 2 * X ^ 3 + C a))) 6 5 =
      3 ^ 6 * g.resultant (X ^ 2 * (C 2 * X ^ 3 + C a)) 6 5 :=
    resultant_C_mul_right g (X ^ 2 * (C 2 * X ^ 3 + C a)) 6 5 3
  have hres2 : g.resultant (X ^ 2 * (C 2 * X ^ 3 + C a)) 6 5 =
      g.resultant (X ^ 2) 6 2 * g.resultant (C 2 * X ^ 3 + C a) 6 3 := by
    have h5 : (5 : ℕ) = (X ^ 2 : ℚ[X]).natDegree + (C 2 * X ^ 3 + C a : ℚ[X]).natDegree := by
      rw [natDegree_X_pow, hlin_deg]
    rw [h5]
    have hm := resultant_mul_right g (X ^ 2) (C 2 * X ^ 3 + C a) 6 hm_le
    simpa only [natDegree_X_pow, hlin_deg] using hm
  have hres3 : g.resultant (X ^ 2) 6 2 = b ^ 2 := by
    rw [resultant_X_pow_right g 6 2 hm_le]
    have hc0 : g.coeff 0 = b := by dsimp [g]; rw [sexticTrinomial_def]; simp
    rw [hc0]; norm_num
  have hdiv : g = C (b - a ^ 2 / 4) +
      (C 2 * X ^ 3 + C a) * (C (1 / 2) * X ^ 3 + C (a / 4)) := by
    dsimp [g]
    rw [sexticTrinomial_def]
    have hmul : (C 2 * X ^ 3 + C a) * (C (1 / 2) * X ^ 3 + C (a / 4)) =
        (C 2 * C (1 / 2)) * X ^ 6 + (C 2 * C (a / 4) + C a * C (1 / 2)) * X ^ 3 +
          C a * C (a / 4) := by ring
    rw [hmul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_mul]
    rw [show (2 : ℚ) * (1 / 2) = 1 by norm_num,
      show (2 : ℚ) * (a / 4) + a * (1 / 2) = a by ring, map_one, one_mul]
    have hb_eq : C (b - a ^ 2 / 4) + C (a * (a / 4)) = C b := by rw [← map_add]; congr 1; ring
    linear_combination -hb_eq
  have hp_deg : (C (1 / 2) * X ^ 3 + C (a / 4) : ℚ[X]).natDegree + 3 ≤ 6 := by
    have hq2 : (C (1 / 2) * X ^ 3 + C (a / 4) : ℚ[X]).natDegree ≤ 3 := by compute_degree!
    omega
  have hres4 : g.resultant (C 2 * X ^ 3 + C a) 6 3 = -(a ^ 2 - 4 * b) ^ 3 := by
    conv_lhs => rw [hdiv]
    rw [resultant_add_mul_left (C (b - a ^ 2 / 4)) (C 2 * X ^ 3 + C a)
      (C (1 / 2) * X ^ 3 + C (a / 4)) 6 3 hp_deg hlin_deg.le, resultant_C_left]
    have hc3 : (C 2 * X ^ 3 + C a : ℚ[X]).coeff 3 = 2 := by simp
    rw [hc3]
    ring
  have hneg : g.discr = -(-g.discr) := by ring
  rw [hneg, ← hres_deriv, hderiv, hres1, hres2, hres3, hres4]
  ring

/-- Splitting factorization of `cavalloCubic a b` over any field `L` containing `γ, δ, ω` with
`γ^3 + δ^3 = -a`, `γ^3 * δ^3 = b`, `ω^3 = 1`, and `ω ≠ 1`. -/
theorem cavalloCubic_eq_prod {L : Type*} [Field L] [Algebra ℚ L] {a b : ℚ} {γ δ ω : L}
    (hsum : γ ^ 3 + δ ^ 3 = -algebraMap ℚ L a)
    (hprod : γ ^ 3 * δ ^ 3 = algebraMap ℚ L b)
    (hω_cube : ω ^ 3 = 1) (hω_ne : ω ≠ 1) :
    (cavalloCubic a b).map (algebraMap ℚ L) =
      (X - C (γ ^ 2 * δ + γ * δ ^ 2)) *
        (X - C (γ ^ 2 * δ * ω + γ * δ ^ 2 * ω ^ 2)) *
        (X - C (γ ^ 2 * δ * ω ^ 2 + γ * δ ^ 2 * ω)) := by
  have hcyc : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω_cube
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
  rw [cavalloCubic_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  let m₀ : L := γ ^ 2 * δ + γ * δ ^ 2
  let m₁ : L := γ ^ 2 * δ * ω + γ * δ ^ 2 * ω ^ 2
  let m₂ : L := γ ^ 2 * δ * ω ^ 2 + γ * δ ^ 2 * ω
  have he₁ : m₀ + m₁ + m₂ = 0 := by
    dsimp [m₀, m₁, m₂]
    linear_combination (γ ^ 2 * δ + γ * δ ^ 2) * hcyc
  have he₂ : m₀ * m₁ + m₁ * m₂ + m₂ * m₀ = -3 * algebraMap ℚ L b := by
    dsimp [m₀, m₁, m₂]
    linear_combination
      ((γ ^ 4 * δ ^ 2 + γ ^ 2 * δ ^ 4) + γ ^ 3 * δ ^ 3 * (ω ^ 2 + 2)) * hcyc +
      ((γ ^ 4 * δ ^ 2 + γ ^ 2 * δ ^ 4) + γ ^ 3 * δ ^ 3 * (ω - 1) - γ ^ 3 * δ ^ 3 * ω) *
        hω_cube - 3 * hprod
  have he₃ : m₀ * m₁ * m₂ = -algebraMap ℚ L a * algebraMap ℚ L b := by
    dsimp [m₀, m₁, m₂]
    linear_combination
      ((γ ^ 5 * δ ^ 4 + γ ^ 4 * δ ^ 5) * ω ^ 2) * hcyc +
      (γ ^ 6 * δ ^ 3 + γ ^ 3 * δ ^ 6) * hω_cube +
      (γ ^ 3 * δ ^ 3) * hsum - (algebraMap ℚ L a) * hprod
  have hpoly : (X - C m₀) * (X - C m₁) * (X - C m₂) =
      X ^ 3 - C (m₀ + m₁ + m₂) * X ^ 2 + C (m₀ * m₁ + m₁ * m₂ + m₂ * m₀) * X -
        C (m₀ * m₁ * m₂) := by
    simp only [map_add, map_mul]
    ring
  rw [hpoly, he₁, he₂, he₃]
  simp only [map_zero, zero_mul, sub_zero, map_neg, map_mul, map_ofNat]
  ring

/-- Cavallo's discriminant invariant `d = 3(4b - a²)` for `g₆(x) = x⁶ + a x³ + b`. -/
def cavalloDiscr (a b : ℚ) : ℚ := 3 * (4 * b - a ^ 2)

/-- Unfolding lemma for `cavalloDiscr`. -/
theorem cavalloDiscr_def (a b : ℚ) : cavalloDiscr a b = 3 * (4 * b - a ^ 2) := rfl

/-- Predicate asserting that a rational number `q` is a cube in `ℚ` (`q ∈ ℚ³`). -/
def IsCube (q : ℚ) : Prop := ∃ c : ℚ, q = c ^ 3

/-- Unfolding characterization of `IsCube`. -/
theorem isCube_iff (q : ℚ) : IsCube q ↔ ∃ c : ℚ, q = c ^ 3 := Iff.rfl

/-- For an irreducible rational sextic `g₆(x) = x⁶ + a x³ + b`, `disc(g₆)` is a square in `ℚ`
if and only if `a² - 4b` is a square in `ℚ`. -/
theorem isSquare_discr_sexticTrinomial_iff {a b : ℚ}
    (hirr : Irreducible (sexticTrinomial a b)) :
    IsSquare (sexticTrinomial a b).discr ↔ IsSquare (a ^ 2 - 4 * b) := by
  have hq_irr : Irreducible (X ^ 2 + C a * X + C b : ℚ[X]) := by
    rw [sexticTrinomial_eq_quad_comp, Polynomial.irreducible_comp_iff] at hirr
    exact hirr.1
  have hb : b ≠ 0 := by
    intro hb0
    have hfac : (X ^ 2 + C a * X + C b : ℚ[X]) = X * (X + C a) := by rw [hb0, C_0, add_zero]; ring
    rw [hfac] at hq_irr
    rcases hq_irr.isUnit_or_isUnit rfl with hu | hu
    · have h0 := natDegree_eq_zero_of_isUnit hu; rw [natDegree_X] at h0; omega
    · have h0 := natDegree_eq_zero_of_isUnit hu
      have h1 : (X + C a : ℚ[X]).natDegree = 1 := by compute_degree!
      omega
  have hd : a ^ 2 - 4 * b ≠ 0 := by
    intro hd0
    have ha2 : a ^ 2 = 4 * b := sub_eq_zero.mp hd0
    have hfac : (X ^ 2 + C a * X + C b : ℚ[X]) = (X + C (a / 2)) * (X + C (a / 2)) := by
      have ha : C a = C (a / 2) + C (a / 2) := by rw [← C_add]; congr 1; ring
      have hbc : C b = C (a / 2) * C (a / 2) := by rw [← C_mul]; congr 1; linarith
      rw [ha, hbc]; ring
    rw [hfac] at hq_irr
    rcases hq_irr.isUnit_or_isUnit rfl with hu | hu <;>
      · have h0 := natDegree_eq_zero_of_isUnit hu
        have h1 : (X + C (a / 2) : ℚ[X]).natDegree = 1 := by compute_degree!
        omega
  rw [sexticTrinomial_discr_eq]
  set c : ℚ := 27 * b * (a ^ 2 - 4 * b)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hb) hd
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u / c, ?_⟩
    field_simp [hc]
    linarith [show u * u = u ^ 2 by ring, show c * c = c ^ 2 by ring]
  · rintro ⟨u, hu⟩
    exact ⟨u * c, by rw [hu]; ring⟩

end Papers.arxiv_2410_00870

end
