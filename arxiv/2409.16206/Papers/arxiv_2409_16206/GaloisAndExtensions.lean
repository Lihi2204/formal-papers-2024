module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Du, "$2$-superirreducibility of
   univariate polynomials over $\mathbb{Q}$ and $\mathbb{Z}$", arXiv:2409.16206 (v2),
   https://arxiv.org/abs/2409.16206. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16206.Defs
public import Papers.arxiv_2409_16206.OddWeakSuperirred
public import Papers.arxiv_2409_16206.QuarticSuperirred
public import Papers.arxiv_2409_16206.SchinzelCriterion
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Equivalences, Non-Vacuity Witnesses, Higher-Degree Criteria, and Galois Group Examples

This module completes the formalization of Sections 4, 5, and 6 of Lara Du's paper
*$2$-superirreducibility of univariate polynomials over $\mathbb{Q}$ and $\mathbb{Z}$*
(`arXiv:2409.16206v2`), proving biconditional strengthenings, prose claims, concrete non-monic
witnesses, and the concluding Galois group examples. All results in this file are proved under
standard Lean axioms.

## Main declarations

* `irreducible_comp_iff_irreducible_sub`, `not_irreducible_comp_iff_splits_sub`,
  `comp_eq_prod_polyNorm_distinct_witness`: biconditional forms of Corollary 4.3(1) and repaired
  Corollary 4.3(2), together with a concrete `r = 2` distinct-factor witness for Theorem 4.2.
* `not_isKSuperirreducible_two_quartic`: non-monic rational quartic obstruction
  `8 c e^2 - 4 a b e + a^3 ≠ 0` (Section 5, line 502).
* `isKSuperirreducible_two_X_pow_four_add_of_card_point_eq_two`,
  `card_weierstrassCurve_one_point_eq_two`: cardinality form `Nat.card E.toAffine.Point = 2` of
  the referee elliptic-curve criterion (Section 5, line 551) and concrete witness `y^2 = x^3 + x`.
* `isKSuperirreducible_two_X_pow_four_mul_add_coeff_mul_pow_four_iff`: exact equivalence between
  `2$-superirreducibility and irreducibility for `X^{4k} + D a^4` (`D ∈ {1, 2, -3, 6, 7}`,
  Remark 5.8).
* `X_pow_six_add_pow_six_eq`, `X_pow_div_add_pow_dvd_of_odd`,
  `irreducible_X_pow_add_pow_iff_exists_two_pow`: explicit sextic factorization, odd-divisor
  factorization `X^{n/p} + a^{n/p} ∣ X^n + a^n`, and exact characterization that `X^n + a^n`
  (`n ≥ 1`, `a ∈ ℚˣ`) is irreducible over `ℚ` iff `n` is a power of `2` (Section 5, lines 591–592).
* `isKSuperirreducible_two_four_X_pow_four_add_three_rat`,
  `irreducible_four_X_pow_four_add_three_comp_monic_int`: concrete non-monic (`a = 4, b = 3`)
  witness for the repaired Theorem 5.9 criteria over `ℚ` and `ℤ`.
* `irreducible_rat_trinomialInt_comp_monomial`, `irreducible_int_trinomialInt_comp_monomial_iff`,
  `irreducible_int_trinomialInt_comp_three_X_sq_add_one`: unified `1 ≤ j ≤ 2` monomial-substitution
  theorems for `X^{2k+1} + 2X + 1` and non-monic (`a = 3, b = 1`) integer witness.
* `isKSuperirreducible_two_X_pow_four_add_sixteen`, `gal_X_pow_four_add_sixteen_equiv`,
  `irreducible_X_pow_three_add_two_X_add_one_int`, `irreducible_X_pow_three_add_two_X_add_one_rat`,
  `not_isKSuperirreducible_two_X_pow_three_add_two_X_add_one`,
  `gal_X_pow_three_add_two_X_add_one_equiv_perm_fin_three`: the two concluding Galois group
  examples from Section 6 (line 680), proving `Gal(X^4 + 16) ≃* Multiplicative (ZMod 2 × ZMod 2)`
  and `Gal(X^3 + 2X + 1) ≃* Equiv.Perm (Fin 3)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16206

open Polynomial IntermediateField

section SectionFourEquivalences

private lemma isUnit_of_natDegree_zero_field {F : Type*} [Field F] {p : F[X]}
    (hp0 : p ≠ 0) (hp : p.natDegree = 0) : IsUnit p := by
  rw [eq_C_of_natDegree_eq_zero hp]
  exact isUnit_C.mpr (Ne.isUnit fun h => hp0 (by rw [eq_C_of_natDegree_eq_zero hp, h, map_zero]))

private lemma natDegree_map_sub_C_two {K : Type*} [Field K] [Algebra ℚ K]
    {g : ℚ[X]} (hg : g.natDegree = 2) (α₀ : K) :
    (g.map (algebraMap ℚ K) - C α₀).natDegree = 2 := by
  have hmap : (g.map (algebraMap ℚ K)).natDegree = 2 := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, hg]
  have hlt : (C α₀).natDegree < (g.map (algebraMap ℚ K)).natDegree := by
    rw [natDegree_C, hmap]
    omega
  exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hmap

/-- Equivalence strengthening of Corollary 4.3(1): for a monic irreducible `f : ℚ[X]` with root
`α : f.SplittingField` and quadratic `g : ℚ[X]`, `f.comp g` is irreducible over `ℚ` if and only
if `g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀` is irreducible over `ℚ⟮α⟯`. -/
theorem irreducible_comp_iff_irreducible_sub {f : ℚ[X]} (hf_mon : f.Monic)
    (hf_irr : Irreducible f) {α : f.SplittingField} (hα : aeval α f = 0) {g : ℚ[X]}
    (hg : g.natDegree = 2) :
    Irreducible (f.comp g) ↔
      Irreducible (g.map (algebraMap ℚ ℚ⟮α⟯) -
        C (⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩ : ℚ⟮α⟯)) := by
  refine ⟨fun hfg => ?_, irreducible_comp_of_irreducible_sub hf_mon hf_irr hα hg⟩
  set α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩
  set P : ℚ⟮α⟯[X] := g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀
  have hP_deg : P.natDegree = 2 := natDegree_map_sub_C_two hg α₀
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [irreducible_iff]
  refine ⟨not_isUnit_of_natDegree_pos P (by omega), fun p q hpq => ?_⟩
  by_contra hnu
  push Not at hnu
  have hp0 : p ≠ 0 := left_ne_zero_of_mul (hpq ▸ hP0)
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hpq ▸ hP0)
  have hp_pos : 0 < p.natDegree :=
    Nat.pos_of_ne_zero fun h => hnu.1 (isUnit_of_natDegree_zero_field hp0 h)
  have hq_pos : 0 < q.natDegree :=
    Nat.pos_of_ne_zero fun h => hnu.2 (isUnit_of_natDegree_zero_field hq0 h)
  have hsum : p.natDegree + q.natDegree = 2 := by
    rw [← natDegree_mul hp0 hq0, ← hpq, hP_deg]
  obtain ⟨a, ha, b, rfl⟩ := natDegree_eq_one.mp (by omega : p.natDegree = 1)
  let β : ℚ⟮α⟯ := -b / a
  have hP_ev : P.eval β = 0 := by
    rw [hpq, eval_mul, eval_add, eval_mul, eval_C, eval_X, eval_C]
    simp [β, mul_div_cancel₀ _ ha]
  have hβ_eq : aeval (β : f.SplittingField) g = α := by
    have hev' : aeval β g = α₀ := by
      have h1 : eval β (g.map (algebraMap ℚ ℚ⟮α⟯)) - α₀ = 0 := by simpa [P] using hP_ev
      simpa [aeval_def, eval_map] using sub_eq_zero.mp h1
    simpa [α₀, aeval_algHom_apply] using congrArg (ℚ⟮α⟯).val hev'
  exact (not_irreducible_comp_iff_exists_root_quadratic hf_mon hf_irr hα hg).mpr ⟨β, hβ_eq⟩ hfg

/-- Equivalence strengthening of repaired Corollary 4.3(2): for a monic irreducible `f : ℚ[X]`
with root `α : f.SplittingField` and quadratic `g : ℚ[X]`, `f.comp g` is reducible over `ℚ` if
and only if `g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀` splits over `ℚ⟮α⟯`. -/
theorem not_irreducible_comp_iff_splits_sub {f : ℚ[X]} (hf_mon : f.Monic)
    (hf_irr : Irreducible f) {α : f.SplittingField} (hα : aeval α f = 0) {g : ℚ[X]}
    (hg : g.natDegree = 2) :
    ¬ Irreducible (f.comp g) ↔
      (g.map (algebraMap ℚ ℚ⟮α⟯) -
        C (⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩ : ℚ⟮α⟯)).Splits := by
  refine ⟨fun hred => ?_, not_irreducible_comp_of_splits_sub hf_mon hf_irr hα hg⟩
  obtain ⟨β, hβ⟩ := (not_irreducible_comp_iff_exists_root_quadratic hf_mon hf_irr hα hg).mp hred
  set α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩
  set P : ℚ⟮α⟯[X] := g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀
  have hP_deg : P.natDegree = 2 := natDegree_map_sub_C_two hg α₀
  have hP0 : P ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hroot : P.IsRoot β := by
    have hev : aeval β g = α₀ := by
      apply Subtype.ext
      simpa [α₀, aeval_algHom_apply] using hβ
    rw [IsRoot, show P = g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀ from rfl, eval_sub, eval_map,
      ← aeval_def, eval_C, hev, sub_self]
  obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hroot
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ hP0)
  have hdegQ : (X - C β).natDegree + Q.natDegree = 2 := by
    rw [← natDegree_mul (X_sub_C_ne_zero β) hQ0, ← hPQ, hP_deg]
  rw [natDegree_X_sub_C] at hdegQ
  change P.Splits
  rw [hPQ]
  exact Splits.mul (Splits.X_sub_C β) (Splits.of_natDegree_le_one (by omega))

/-- Non-trivial multi-factor (`r = 2`) witness for `comp_eq_prod_polyNorm_distinct`: for
`f = X ^ 2 - C 2` and `g = X ^ 2 - X - C 2`, `g - α` factors over `ℚ⟮α⟯` into two distinct monic
irreducible linear factors whose polynomial norms over `ℚ` are two distinct monic irreducible
quadratics multiplying to `f.comp g`. -/
theorem comp_eq_prod_polyNorm_distinct_witness :
    let f : ℚ[X] := X ^ 2 - C 2
    let g : ℚ[X] := X ^ 2 - X - C 2
    ∀ α : f.SplittingField, aeval α f = 0 →
      ∃ h : Fin 2 → ℚ⟮α⟯[X], Function.Injective h ∧
        (∀ p, (h p).Monic) ∧ (∀ p, Irreducible (h p)) ∧
        g.map (algebraMap ℚ ℚ⟮α⟯) -
          C (⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩ : ℚ⟮α⟯) = ∏ p, h p ^ 1 ∧
        f.comp g = ∏ p, (polyNorm ℚ⟮α⟯ (h p) : ℚ[X]) ^ 1 ∧
        (polyNorm ℚ⟮α⟯ (h 0) : ℚ[X]) ≠ polyNorm ℚ⟮α⟯ (h 1) ∧
        ∀ p, (polyNorm ℚ⟮α⟯ (h p) : ℚ[X]).Monic ∧
          Irreducible (polyNorm ℚ⟮α⟯ (h p) : ℚ[X]) := by
  intro f g α hα
  obtain ⟨hf_mon, hf_irr, _, _⟩ := cor_4_3_2_counterexample
  let α₀ : ℚ⟮α⟯ := ⟨α, IntermediateField.subset_adjoin ℚ {α} rfl⟩
  have hα_sq : α₀ ^ 2 = algebraMap ℚ ℚ⟮α⟯ 2 := by
    apply (algebraMap ℚ⟮α⟯ f.SplittingField).injective
    have hα2 : α ^ 2 = algebraMap ℚ f.SplittingField 2 := by
      have h := hα
      simp only [f, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
      exact h
    rw [map_pow, ← IsScalarTower.algebraMap_apply ℚ ℚ⟮α⟯ f.SplittingField]
    exact hα2
  let h : Fin 2 → ℚ⟮α⟯[X] := fun i => if i = 0 then X - C (1 + α₀) else X - C (-α₀)
  have hinj : Function.Injective h := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have hc0 := congrArg (fun p : ℚ⟮α⟯[X] => p.coeff 0) hij
      dsimp only [h] at hc0
      simp only [Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, one_ne_zero, coeff_sub,
        coeff_X_zero, coeff_C_zero, zero_sub, neg_inj] at hc0
      have h2α : (2 : ℚ⟮α⟯) * α₀ = -1 := by linear_combination hc0
      have h4 : (4 : ℚ⟮α⟯) * α₀ ^ 2 = 1 := by linear_combination (2 * α₀ - 1) * h2α
      rw [hα_sq, map_ofNat] at h4
      norm_num at h4
    · exfalso
      have hc0 := congrArg (fun p : ℚ⟮α⟯[X] => p.coeff 0) hij
      dsimp only [h] at hc0
      simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, Fin.zero_eta, coeff_sub,
        coeff_X_zero, coeff_C_zero, zero_sub, neg_inj] at hc0
      have h2α : (2 : ℚ⟮α⟯) * α₀ = -1 := by linear_combination -hc0
      have h4 : (4 : ℚ⟮α⟯) * α₀ ^ 2 = 1 := by linear_combination (2 * α₀ - 1) * h2α
      rw [hα_sq, map_ofNat] at h4
      norm_num at h4
    · rfl
  have hmon : ∀ p, (h p).Monic := fun p => by
    fin_cases p <;> exact monic_X_sub_C _
  have hirr : ∀ p, Irreducible (h p) := fun p => by
    fin_cases p <;> exact irreducible_X_sub_C _
  have hfac : g.map (algebraMap ℚ ℚ⟮α⟯) - C α₀ = ∏ p, h p ^ 1 := by
    rw [Fin.prod_univ_two]
    dsimp only [h]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, pow_one, g,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [← hα_sq, C_pow]
    simp only [map_add, map_one, map_neg]
    ring
  obtain ⟨hprod, hnorm_inj, hmi⟩ := comp_eq_prod_polyNorm_distinct hf_mon hf_irr hα g h
    (fun _ => 1) hinj hmon hirr (fun _ => le_rfl) hfac
  exact ⟨h, hinj, hmon, hirr, hfac, hprod, fun heq => absurd (hnorm_inj heq) (by decide), hmi⟩

end SectionFourEquivalences

section SectionFiveExtensions

/-- Non-monic generalization of Corollary 5.2 (Section 5, line 502): a rational quartic
`C e * X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d` with `e ≠ 0` and
`8 * c * e ^ 2 - 4 * a * b * e + a ^ 3 ≠ 0` is not `2`-superirreducible over `ℚ`. -/
theorem not_isKSuperirreducible_two_quartic {e a b c d : ℚ} (he : e ≠ 0)
    (hc : 8 * c * e ^ 2 - 4 * a * b * e + a ^ 3 ≠ 0) :
    ¬ IsKSuperirreducible 2
      (C e * X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : ℚ[X]) := by
  let f₀ : ℚ[X] := X ^ 4 + C (a / e) * X ^ 3 + C (b / e) * X ^ 2 + C (c / e) * X + C (d / e)
  have hcond : 8 * (c / e) - 4 * (a / e) * (b / e) + (a / e) ^ 3 ≠ 0 := by
    have he3 : e ^ 3 ≠ 0 := pow_ne_zero 3 he
    have heq : 8 * (c / e) - 4 * (a / e) * (b / e) + (a / e) ^ 3 =
        (8 * c * e ^ 2 - 4 * a * b * e + a ^ 3) / e ^ 3 := by
      field_simp
    rw [heq]
    exact div_ne_zero hc he3
  have hnot₀ : ¬ IsKSuperirreducible 2 f₀ := not_isKSuperirreducible_two_monic_quartic hcond
  have hmul : C e * X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d = C e * f₀ := by
    refine Polynomial.funext fun x => ?_
    dsimp only [f₀]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
    field_simp
  rw [hmul]
  intro hsup
  have hu : IsUnit (C e) := isUnit_C.mpr he.isUnit
  rw [isKSuperirreducible_iff] at hsup
  refine hnot₀ ((isKSuperirreducible_iff 2 f₀).mpr
    ⟨(associated_unit_mul_left f₀ (C e) hu).irreducible_iff.mp hsup.1, fun g hg0 hg2 => ?_⟩)
  have hcg := hsup.2 g hg0 hg2
  rw [C_mul_comp] at hcg
  exact (associated_unit_mul_left (f₀.comp g) (C e) hu).irreducible_iff.mp hcg

/-- Cardinality formulation of the referee's elliptic-curve criterion (Section 5, line 551):
when `c ∈ ℚˣ` and the elliptic curve `y ^ 2 = x ^ 3 + c * x` has only two rational points
(`Nat.card E.toAffine.Point = 2`), `X ^ 4 + C c` is `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_of_card_point_eq_two {c : ℚ} (hc : c ≠ 0)
    (hcard : Nat.card (⟨0, 0, 0, c, 0⟩ : WeierstrassCurve ℚ).toAffine.Point = 2) :
    IsKSuperirreducible 2 (X ^ 4 + C c : ℚ[X]) := by
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, c, 0⟩
  have hfin : Finite E.toAffine.Point := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  let _ : Fintype E.toAffine.Point := Fintype.ofFinite E.toAffine.Point
  have hfintype_card : Fintype.card E.toAffine.Point = 2 := by
    rw [Fintype.card_eq_nat_card, hcard]
  have hns00 : E.toAffine.Nonsingular 0 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    simp [E, hc.symm]
  refine isKSuperirreducible_two_X_pow_four_add_of_elliptic_no_nonzero_rat hc fun x y hy => ?_
  by_contra hx
  have hns_xy : E.toAffine.Nonsingular x y := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    refine ⟨by simp [E, hy], ?_⟩
    by_contra hboth
    push Not at hboth
    have hpx : 0 = 3 * x ^ 2 + c := by simpa [E] using hboth.1
    have hpy : y = -y := by simpa [E] using hboth.2
    have hy0 : y = 0 := by linarith
    have hc_eq : c = -3 * x ^ 2 := by linarith
    have hx3 : x ^ 3 = 0 := by
      rw [hy0, hc_eq] at hy
      linarith
    exact hx (eq_zero_of_pow_eq_zero hx3)
  let P₀ : E.toAffine.Point := .zero
  let P₁ : E.toAffine.Point := .some 0 0 hns00
  let P₂ : E.toAffine.Point := .some x y hns_xy
  have h01 : P₀ ≠ P₁ := by
    dsimp only [P₀, P₁]
    rintro ⟨⟩
  have h02 : P₀ ≠ P₂ := by
    dsimp only [P₀, P₂]
    rintro ⟨⟩
  have h12 : P₁ ≠ P₂ := fun h => hx (WeierstrassCurve.Affine.Point.some.inj h).1.symm
  let S : Finset E.toAffine.Point := {P₀, P₁, P₂}
  have hScard : S.card = 3 := by
    simp [S, Finset.card_insert_of_notMem, h01, h02, h12]
  have hle : S.card ≤ Fintype.card E.toAffine.Point := Finset.card_le_univ S
  omega

/-- Concrete non-vacuity witness for `isKSuperirreducible_two_X_pow_four_add_of_card_point_eq_two`:
the elliptic curve `y ^ 2 = x ^ 3 + x` (`c = 1`) over `ℚ` has `Nat.card E.toAffine.Point = 2`. -/
theorem card_weierstrassCurve_one_point_eq_two :
    Nat.card (⟨0, 0, 0, 1, 0⟩ : WeierstrassCurve ℚ).toAffine.Point = 2 := by
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, 1, 0⟩
  have honly00 : ∀ x y : ℚ, y ^ 2 = x ^ 3 + x → x = 0 ∧ y = 0 := by
    intro x y hy
    by_cases hx : x = 0
    · subst hx
      refine ⟨rfl, sq_eq_zero_iff.mp ?_⟩
      linarith
    · exfalso
      have hy0 : y ≠ 0 := by
        intro h0
        rw [h0] at hy
        have hx2 : x ^ 2 + 1 = 0 := mul_left_cancel₀ hx (by linear_combination -hy)
        nlinarith [sq_nonneg x]
      have hq1_pos : 0 < x.den := x.den_pos
      have hq1_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
      have hq2_ne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_ne_zero
      have hrat : ((y.num : ℚ) / y.den) ^ 2 = ((x.num : ℚ) / x.den) ^ 3 + (x.num : ℚ) / x.den := by
        simpa only [Rat.num_div_den] using hy
      field_simp at hrat
      have hint : y.num ^ 2 * (x.den : ℤ) ^ 3 =
          (x.num ^ 3 + x.num * (x.den : ℤ) ^ 2) * (y.den : ℤ) ^ 2 := by
        have hrat' : (y.num : ℚ) ^ 2 * (x.den : ℚ) ^ 3 =
            ((x.num : ℚ) ^ 3 + (x.num : ℚ) * (x.den : ℚ) ^ 2) * (y.den : ℚ) ^ 2 := by
          linear_combination hrat
        exact_mod_cast hrat'
      have hcop_lhs : Nat.Coprime (y.num.natAbs ^ 2) (y.den ^ 2) :=
        (y.reduced.pow_left 2).pow_right 2
      have hcop_rhs : Nat.Coprime (x.num ^ 3 + x.num * (x.den : ℤ) ^ 2).natAbs (x.den ^ 3) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
        have hpxd : p ∣ x.den := hp.dvd_of_dvd_pow (hpg.trans (Nat.gcd_dvd_right _ _))
        have hpxdZ : (p : ℤ) ∣ (x.den : ℤ) := Int.natCast_dvd_natCast.mpr hpxd
        have hp_sum : (p : ℤ) ∣ x.num ^ 3 + x.num * (x.den : ℤ) ^ 2 :=
          Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (hpg.trans (Nat.gcd_dvd_left _ _)))
        have hp_x3 : (p : ℤ) ∣ x.num ^ 3 := by
          have hterm : (p : ℤ) ∣ x.num * (x.den : ℤ) ^ 2 :=
            dvd_mul_of_dvd_right (dvd_pow hpxdZ (by decide : 2 ≠ 0)) x.num
          simpa using dvd_sub hp_sum hterm
        have hp_x : (p : ℤ) ∣ x.num := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hp_x3
        have hp_xN : p ∣ x.num.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hp_x
        exact hp.not_dvd_one (x.reduced ▸ Nat.dvd_gcd hp_xN hpxd)
      have hnat_eq : y.num.natAbs ^ 2 * x.den ^ 3 =
          (x.num ^ 3 + x.num * (x.den : ℤ) ^ 2).natAbs * y.den ^ 2 := by
        simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hint
      have hden_eq : y.den ^ 2 = x.den ^ 3 := Nat.dvd_antisymm
        (hcop_lhs.symm.dvd_of_dvd_mul_left ⟨_, hnat_eq.trans (mul_comm _ _)⟩)
        (hcop_rhs.symm.dvd_of_dvd_mul_left ⟨_, hnat_eq.symm.trans (mul_comm _ _)⟩)
      have hx_dvd_y : x.den ∣ y.den := by
        rw [← Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0), hden_eq]
        exact ⟨x.den, by ring⟩
      let w : ℕ := y.den / x.den
      have hy_eq : y.den = x.den * w := (Nat.mul_div_cancel' hx_dvd_y).symm
      have hx_eq : x.den = w ^ 2 := by
        have h1 : x.den ^ 2 * w ^ 2 = x.den ^ 2 * x.den := by
          calc x.den ^ 2 * w ^ 2 = (x.den * w) ^ 2 := by ring
            _ = y.den ^ 2 := by rw [← hy_eq]
            _ = x.den ^ 3 := hden_eq
            _ = x.den ^ 2 * x.den := by ring
        exact (Nat.mul_left_cancel (pow_pos hq1_pos 2) h1).symm
      have hw_pos : 0 < w := Nat.pos_of_ne_zero fun hw0 => by
        rw [hw0, zero_pow (by decide : 2 ≠ 0)] at hx_eq
        omega
      have heqZ : y.num ^ 2 = x.num * (x.num ^ 2 + (w : ℤ) ^ 4) := by
        have hdenZ : (y.den : ℤ) ^ 2 = (x.den : ℤ) ^ 3 := by exact_mod_cast hden_eq
        rw [hdenZ] at hint
        have hxd3 : (x.den : ℤ) ^ 3 ≠ 0 := pow_ne_zero 3 (Int.natCast_ne_zero.mpr x.den_ne_zero)
        have h1 : y.num ^ 2 = x.num ^ 3 + x.num * (x.den : ℤ) ^ 2 := mul_right_cancel₀ hxd3 hint
        have hxZ : (x.den : ℤ) = (w : ℤ) ^ 2 := by exact_mod_cast hx_eq
        rw [hxZ] at h1
        linear_combination h1
      have hcop_uw : Nat.Coprime x.num.natAbs w := by
        have hr := x.reduced
        rw [hx_eq] at hr
        exact hr.of_dvd_right ⟨w, by ring⟩
      have hx_pos : 0 < x.num := by
        have hy2_pos : 0 < y.num ^ 2 := sq_pos_of_ne_zero (Rat.num_ne_zero.mpr hy0)
        have hsum_pos : 0 < x.num ^ 2 + (w : ℤ) ^ 4 := by positivity
        nlinarith
      set U : ℕ := x.num.natAbs
      have hU_pos : 0 < U := Int.natAbs_pos.mpr hx_pos.ne'
      have hnat_prod : U * (U ^ 2 + w ^ 4) = y.num.natAbs ^ 2 := by
        have hxU : (U : ℤ) = x.num := Int.natAbs_of_nonneg hx_pos.le
        have hZ : ((U * (U ^ 2 + w ^ 4) : ℕ) : ℤ) = ((y.num.natAbs ^ 2 : ℕ) : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, hxU,
            Int.natAbs_sq]
          exact heqZ.symm
        exact_mod_cast hZ
      have hcop_prod : Nat.Coprime U (U ^ 2 + w ^ 4) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
        have hpU : p ∣ U := hpg.trans (Nat.gcd_dvd_left _ _)
        have hpw4 : p ∣ w ^ 4 :=
          (Nat.dvd_add_right (dvd_pow hpU (by decide : 2 ≠ 0))).mp
            (hpg.trans (Nat.gcd_dvd_right _ _))
        exact hp.not_dvd_one (hcop_uw ▸ Nat.dvd_gcd hpU (hp.dvd_of_dvd_pow hpw4))
      obtain ⟨m, hm⟩ := exists_eq_pow_of_mul_eq_pow (k := 2) (Nat.isUnit_iff.mpr hcop_prod)
        hnat_prod
      obtain ⟨n, hn⟩ := exists_eq_pow_of_mul_eq_pow (k := 2)
        (Nat.isUnit_iff.mpr hcop_prod.symm) (mul_comm U _ ▸ hnat_prod)
      have hm_pos : 0 < m := by
        by_contra hm0
        simp_all
      have hf4 : (m : ℚ) ^ 4 + (w : ℚ) ^ 4 = (n : ℚ) ^ 2 := by
        have hN : m ^ 4 + w ^ 4 = n ^ 2 := by
          calc m ^ 4 + w ^ 4 = (m ^ 2) ^ 2 + w ^ 4 := by ring
            _ = U ^ 2 + w ^ 4 := by rw [← hm]
            _ = n ^ 2 := hn
        exact_mod_cast hN
      rcases no_nontrivial_rat_sol_X4_add_Y4_eq_Z2 m w n hf4 with hm0 | hw0
      · exact hm_pos.ne' (Nat.cast_eq_zero.mp hm0)
      · exact hw_pos.ne' (Nat.cast_eq_zero.mp hw0)
  have hns00 : E.toAffine.Nonsingular 0 0 := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    simp [E]
  let e : Fin 2 ≃ E.toAffine.Point :=
    { toFun := ![.zero, .some 0 0 hns00]
      invFun := fun P => match P with
        | .zero => 0
        | .some _ _ _ => 1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | @some x y hns =>
          have hEq := hns.left
          rw [WeierstrassCurve.Affine.equation_iff] at hEq
          simp only [E, zero_mul, add_zero, one_mul] at hEq
          obtain ⟨rfl, rfl⟩ := honly00 x y hEq
          rfl }
  simpa using (Nat.card_congr e).symm

/-- Exact biconditional form of Remark 5.8: for `D ∈ {1, 2, -3, 6, 7}`,
`1 ≤ k`, and `a ∈ ℚˣ`, `X ^ (4 * k) + C (D * a ^ 4)` is `2`-superirreducible over `ℚ` if and only
if it is irreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_mul_add_coeff_mul_pow_four_iff {D : ℚ}
    (hD : D = 1 ∨ D = 2 ∨ D = -3 ∨ D = 6 ∨ D = 7) {k : ℕ} (hk : 1 ≤ k) {a : ℚ} (ha : a ≠ 0) :
    IsKSuperirreducible 2 (X ^ (4 * k) + C (D * a ^ 4) : ℚ[X]) ↔
      Irreducible (X ^ (4 * k) + C (D * a ^ 4) : ℚ[X]) :=
  ⟨fun h => h.irreducible,
    isKSuperirreducible_two_X_pow_four_mul_add_coeff_mul_pow_four hD hk ha⟩

/-- Explicit sextic factorization `X ^ 6 + a ^ 6 = (X ^ 2 + a ^ 2) * (X ^ 4 - a ^ 2 X ^ 2 + a ^ 4)`
(Section 5, line 592). -/
theorem X_pow_six_add_pow_six_eq {R : Type*} [CommRing R] (a : R) :
    (X ^ 6 + C (a ^ 6) : R[X]) =
      (X ^ 2 + C (a ^ 2)) * (X ^ 4 - C (a ^ 2) * X ^ 2 + C (a ^ 4)) := by
  simp only [map_pow]
  ring

/-- Odd-divisor factorization (Section 5, line 591): whenever `p ∣ n` with `p` odd,
`X ^ (n / p) + a ^ (n / p)` divides `X ^ n + a ^ n` in `R[X]`. -/
theorem X_pow_div_add_pow_dvd_of_odd {R : Type*} [CommRing R] (a : R) {n p : ℕ}
    (hdvd : p ∣ n) (hp : Odd p) :
    (X ^ (n / p) + C (a ^ (n / p)) : R[X]) ∣ X ^ n + C (a ^ n) := by
  set m := n / p
  have hmp : m * p = n := Nat.div_mul_cancel hdvd
  have h1 : (X ^ m + C (a ^ m) : R[X]) = X ^ m - (-C (a ^ m)) := by ring
  have h2 : (X ^ n + C (a ^ n) : R[X]) = (X ^ m) ^ p - (-C (a ^ m)) ^ p := by
    rw [hp.neg_pow, sub_neg_eq_add, ← pow_mul, ← C_pow, ← pow_mul, hmp]
  rw [h1, h2]
  exact sub_dvd_pow_sub_pow (X ^ m) (-C (a ^ m)) p

private lemma exists_two_pow_or_odd_prime_dvd :
    ∀ n : ℕ, 1 ≤ n → (∃ m : ℕ, n = 2 ^ m) ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact Or.inl ⟨0, rfl⟩
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hdvd : p ∣ n := Nat.minFac_dvd n
      by_cases hp2 : p = 2
      · have h2dvd : 2 ∣ n := hp2 ▸ hdvd
        have hhalf_lt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have hhalf_ge : 1 ≤ n / 2 := by omega
        rcases ih (n / 2) hhalf_lt hhalf_ge with ⟨m, hm⟩ | ⟨q, hq, hodd, hqdvd⟩
        · refine Or.inl ⟨m + 1, ?_⟩
          rw [pow_succ']
          omega
        · exact Or.inr ⟨q, hq, hodd, hqdvd.trans ⟨2, (Nat.mul_div_cancel' h2dvd).symm.trans
            (mul_comm 2 _)⟩⟩
      · exact Or.inr ⟨p, hp, hp.odd_of_ne_two hp2, hdvd⟩

/-- Power-of-two irreducibility characterization for `X ^ n + a ^ n` (Section 5, line 591):
for `1 ≤ n` and `a ∈ ℚˣ`, `X ^ n + C (a ^ n)` is irreducible over `ℚ` if and only if `n = 2 ^ m`
for some `m : ℕ`. -/
theorem irreducible_X_pow_add_pow_iff_exists_two_pow {n : ℕ} (hn : 1 ≤ n) {a : ℚ} (ha : a ≠ 0) :
    Irreducible (X ^ n + C (a ^ n) : ℚ[X]) ↔ ∃ m : ℕ, n = 2 ^ m := by
  constructor
  · intro hirr
    rcases exists_two_pow_or_odd_prime_dvd n hn with h2 | ⟨p, hp, hodd, hdvd⟩
    · exact h2
    · exfalso
      have hp3 : 3 ≤ p := by
        have hp2 : 2 ≤ p := hp.two_le
        have hne2 : p ≠ 2 := fun h => by
          rw [h] at hodd
          exact absurd hodd (by decide)
        omega
      let d := n / p
      have hdp : d * p = n := Nat.div_mul_cancel hdvd
      have hd_pos : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with hd0 | hpos
        · rw [hd0, zero_mul] at hdp
          omega
        · exact hpos
      have hd_lt : d < n := by
        rw [← hdp]
        nlinarith
      obtain ⟨Q, hQ⟩ := X_pow_div_add_pow_dvd_of_odd a hdvd hodd
      change X ^ n + C (a ^ n) = (X ^ d + C (a ^ d)) * Q at hQ
      have hfn_deg : (X ^ n + C (a ^ n) : ℚ[X]).natDegree = n := natDegree_X_pow_add_C
      have hfd_deg : (X ^ d + C (a ^ d) : ℚ[X]).natDegree = d := natDegree_X_pow_add_C
      have hfn_ne : (X ^ n + C (a ^ n) : ℚ[X]) ≠ 0 :=
        ne_zero_of_natDegree_gt (n := 0) (by rw [hfn_deg]; omega)
      have hfd_ne : (X ^ d + C (a ^ d) : ℚ[X]) ≠ 0 :=
        ne_zero_of_natDegree_gt (n := 0) (by rw [hfd_deg]; omega)
      have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hfn_ne)
      have hdeg_sum : d + Q.natDegree = n := by
        rw [← hfd_deg, ← natDegree_mul hfd_ne hQ_ne, ← hQ, hfn_deg]
      have hQ_pos : 0 < Q.natDegree := by omega
      have hfd_pos : 0 < (X ^ d + C (a ^ d) : ℚ[X]).natDegree := by rw [hfd_deg]; omega
      rcases hirr.isUnit_or_isUnit hQ with hu | hu
      · exact not_isUnit_of_natDegree_pos (X ^ d + C (a ^ d)) hfd_pos hu
      · exact not_isUnit_of_natDegree_pos Q hQ_pos hu
  · rintro ⟨m, rfl⟩
    have hscale_irr : ∀ k : ℕ, Irreducible (X ^ k + C 1 : ℚ[X]) →
        Irreducible (X ^ k + C (a ^ k) : ℚ[X]) := by
      intro k hk_irr
      have hdeg : (X ^ k + C 1 : ℚ[X]).natDegree = k := natDegree_X_pow_add_C
      have hsc : scalePoly a (X ^ k + C 1 : ℚ[X]) = X ^ k + C (a ^ k) := by
        rw [scalePoly_apply, hdeg, add_comp, pow_comp, C_comp, X_comp, mul_add, mul_pow,
          ← C_pow, ← mul_assoc, ← C_mul, ← C_mul, mul_one, ← mul_pow, mul_inv_cancel₀ ha,
          one_pow, map_one, one_mul]
      rw [← hsc, ← isKSuperirreducible_zero_iff, isKSuperirreducible_scalePoly_iff ha,
        isKSuperirreducible_zero_iff]
      exact hk_irr
    rcases m with _ | _ | m
    · simpa [pow_zero, pow_one, ← sub_neg_eq_add, ← map_neg] using irreducible_X_sub_C (-a)
    · apply hscale_irr 2
      have hmon : (X ^ 2 + C 1 : ℚ[X]).Monic := monic_X_pow_add_C 1 (by decide)
      have hdeg : (X ^ 2 + C 1 : ℚ[X]).natDegree = 2 := natDegree_X_pow_add_C
      refine hmon.irreducible_iff_natDegree.mpr
        ⟨ne_of_apply_ne natDegree (by rw [hdeg]; simp), fun p q hp hq hpq => ?_⟩
      by_contra hne
      push Not at hne
      have hsum : p.natDegree + q.natDegree = 2 := by
        rw [← natDegree_mul hp.ne_zero hq.ne_zero, hpq, hdeg]
      obtain ⟨c₁, hc₁, c₀, rfl⟩ := natDegree_eq_one.mp (by omega : p.natDegree = 1)
      have hev : (X ^ 2 + C 1 : ℚ[X]).eval (-c₀ / c₁) = 0 := by
        rw [← hpq, eval_mul, eval_add, eval_mul, eval_C, eval_X, eval_C]
        simp [mul_div_cancel₀ _ hc₁]
      simp only [eval_add, eval_pow, eval_X, eval_C] at hev
      nlinarith [sq_nonneg (-c₀ / c₁)]
    · apply hscale_irr (2 ^ (m + 2))
      have hpow : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
      rw [hpow]
      have hsup := isKSuperirreducible_two_X_pow_four_mul_two_pow_add_coeff_mul_pow_four
        (D := 1) (Or.inl rfl) m (a := 1) one_ne_zero
      simpa using hsup.irreducible

private lemma descent_four_X4_add_three_Y4 (x y z : ℚ)
    (h : (4 : ℚ) * x ^ 4 + (3 : ℚ) * y ^ 4 = (4 : ℚ) * z ^ 2) : x = 0 ∨ y = 0 := by
  have h4 : (2 * x) ^ 4 + 4 * ((3 : ℕ) : ℚ) * y ^ 4 = (4 * z) ^ 2 := by
    push_cast
    linear_combination 4 * h
  rcases (no_nontrivial_rat_sol_X4_add_4pY4_and_sub_pY4_eq_Z2 (p := 3) (by decide)
      (by decide)).1 (2 * x) y (4 * z) h4 with h2x | hy
  · exact Or.inl (by linarith)
  · exact Or.inr hy

private lemma irreducible_four_X_pow_four_add_three :
    Irreducible (C 4 * X ^ 4 + C 3 : ℤ[X]) ∧ Irreducible (C 4 * X ^ 4 + C 3 : ℚ[X]) := by
  have hirr0 : Irreducible (X ^ (4 * 1) + C ((3 : ℚ) / 4) : ℚ[X]) := by
    rw [irreducible_X_pow_four_mul_add_C_iff le_rfl ((3 : ℚ) / 4)]
    refine ⟨fun b hb => ?_, fun p hp hpk b hb => ?_⟩
    · have hb3 : b ^ 4 = ((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) := by
        push_cast
        linarith
      have hndvd : ¬ ((4 : ℕ) : ℤ) ∣
          ((3 : ℕ).factorization 3 : ℤ) - ((1 : ℕ).factorization 3 : ℤ) := by
        rw [(by decide : Nat.Prime 3).factorization_self, Nat.factorization_one]
        norm_num
      exact not_rat_pow_eq_of_factorization (n := 4) (A := 3) (B := 1) (p := 3)
        (by decide) (by decide) (by decide) hndvd b hb3
    · have hp2 : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (n := 2) hpk)
      subst hp2
      nlinarith [sq_nonneg b]
  have hirrQ : Irreducible (C 4 * X ^ 4 + C 3 : ℚ[X]) := by
    have hmul : (C 4 * X ^ 4 + C 3 : ℚ[X]) = C 4 * (X ^ (4 * 1) + C ((3 : ℚ) / 4)) := by
      refine Polynomial.funext fun x => ?_
      simp only [mul_one, eval_add, eval_mul, eval_pow, eval_C, eval_X]
      ring
    rw [hmul]
    exact (associated_unit_mul_left _ (C (4 : ℚ))
      (isUnit_C.mpr (by norm_num : (4 : ℚ) ≠ 0).isUnit)).irreducible_iff.mpr hirr0
  have hprim : (C 4 * X ^ 4 + C 3 : ℤ[X]).IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r ⟨Q, hQ⟩
    have hc4 := congrArg (fun p : ℤ[X] => p.coeff 4) hQ
    have hc0 := congrArg (fun p : ℤ[X] => p.coeff 0) hQ
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C] at hc4 hc0
    norm_num at hc4 hc0
    have hcop : IsCoprime (4 : ℤ) 3 := by decide
    exact hcop.isUnit_of_dvd' ⟨Q.coeff 4, hc4⟩ ⟨Q.coeff 0, hc0⟩
  have hirrZ : Irreducible (C 4 * X ^ 4 + C 3 : ℤ[X]) := by
    rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
    have hmap : (C 4 * X ^ 4 + C 3 : ℤ[X]).map (Int.castRingHom ℚ) = C 4 * X ^ 4 + C 3 := by
      simp only [map_ofNat, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_ofNat]
    rwa [hmap]
  exact ⟨hirrZ, hirrQ⟩

/-- Non-monic (`a = 4, b = 3`) witness for `isKSuperirreducible_two_C_mul_X_pow_four_mul_add_C_rat`:
`4 X ^ 4 + 3` has coprime coefficients with `3` a non-square mod `4` and is genuinely
`2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_four_X_pow_four_add_three_rat :
    Nat.Coprime 4 3 ∧ (∀ x : ZMod 4, x ^ 2 ≠ 3) ∧
      IsKSuperirreducible 2 (C 4 * X ^ 4 + C 3 : ℚ[X]) := by
  refine ⟨by decide, by decide, ?_⟩
  have h1 : (C 4 * X ^ 4 + C 3 : ℚ[X]) = C 4 * X ^ (4 * 1) + C 3 := by simp
  rw [h1]
  exact isKSuperirreducible_two_C_mul_X_pow_four_mul_add_C_rat (by norm_num) le_rfl
    (h1 ▸ irreducible_four_X_pow_four_add_three.2) descent_four_X4_add_three_Y4

/-- Non-monic (`a = 4, b = 3`) witness over `ℤ` for
`irreducible_C_mul_X_pow_four_mul_add_C_comp_of_monic`: `(4 X ^ 4 + 3).comp g` is irreducible in
`ℤ[X]` for every monic `g : ℤ[X]` of degree `1` or `2`. -/
theorem irreducible_four_X_pow_four_add_three_comp_monic_int {g : ℤ[X]} (hg_mon : g.Monic)
    (hg0 : 0 < g.natDegree) (hg2 : g.natDegree ≤ 2) :
    Irreducible ((C 4 * X ^ 4 + C 3 : ℤ[X]).comp g) := by
  have h1 : (C 4 * X ^ 4 + C 3 : ℤ[X]) = C 4 * X ^ (4 * 1) + C 3 := by simp
  rw [h1]
  exact irreducible_C_mul_X_pow_four_mul_add_C_comp_of_monic (a := 4) (b := 3) (by decide)
    (by decide) le_rfl (h1 ▸ irreducible_four_X_pow_four_add_three.1)
    (fun x y z h => descent_four_X4_add_three_Y4 x y z (by simpa using h)) hg_mon hg0 hg2

end SectionFiveExtensions

section SectionSixAndGaloisExamples

private lemma C_dvd_comp_sub_comp_int {f p q : ℤ[X]} {d : ℤ} (hd : C d ∣ p - q) :
    C d ∣ f.comp p - f.comp q := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_comp, add_comp, show f₁.comp p + f₂.comp p - (f₁.comp q + f₂.comp q) =
      (f₁.comp p - f₁.comp q) + (f₂.comp p - f₂.comp q) by ring]
    exact dvd_add ih₁ ih₂
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, mul_comp, pow_comp, C_comp, X_comp]
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (hd.trans (sub_dvd_pow_sub_pow p q n)) (C a)

/-- Unified rational weak `2`-superirreducibility for `trinomialInt k` (`2 ≤ k`): for all
`a, b : ℤ` with `a ≠ 0` and `1 ≤ j ≤ 2`, `(trinomialInt k).comp (C a * X ^ j + C b)` is
irreducible over `ℚ`. -/
theorem irreducible_rat_trinomialInt_comp_monomial {k : ℕ} (hk : 2 ≤ k) {a b : ℤ} (ha : a ≠ 0)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2) :
    Irreducible (((trinomialInt k).comp (C a * X ^ j + C b)).map (Int.castRingHom ℚ)) := by
  rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
  · have hmap : ((trinomialInt k).comp (C a * X ^ 1 + C b)).map (Int.castRingHom ℚ) =
        (trinomialRat k).comp (C (a : ℚ) * X + C (b : ℚ)) := by
      simp [Polynomial.map_comp]
    rw [hmap]
    exact irreducible_rat_trinomialRat_comp_linear hk (Int.cast_ne_zero.mpr ha)
  · exact irreducible_rat_trinomialInt_comp_quad hk ha

/-- Unified integer characterization for `1 ≤ j ≤ 2` (Theorems 1.5 and 6.2): for `2 ≤ k`,
`a, b : ℤ` with `a ≠ 0`, and `1 ≤ j ≤ 2`, `(trinomialInt k).comp (C a * X ^ j + C b)` is
irreducible in `ℤ[X]` if and only if `IsCoprime a ((trinomialInt k).eval b)`. -/
theorem irreducible_int_trinomialInt_comp_monomial_iff {k : ℕ} (hk : 2 ≤ k) {a b : ℤ}
    (ha : a ≠ 0) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2) :
    Irreducible ((trinomialInt k).comp (C a * X ^ j + C b)) ↔
      IsCoprime a ((trinomialInt k).eval b) := by
  rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
  · set f := trinomialInt k
    set g : ℤ[X] := C a * X ^ 1 + C b
    set h := f.comp g
    have hf_mon : f.Monic := monic_trinomialInt (by omega)
    have hg_deg : g.natDegree = 1 := by
      rw [show g = C a * X + C b by simp [g]]
      exact natDegree_eq_one.mpr ⟨a, ha, b, rfl⟩
    have hh_deg : h.natDegree = 2 * k + 1 := by
      rw [natDegree_comp, natDegree_trinomialInt, hg_deg, mul_one]
    have hirr_iff_prim : Irreducible h ↔ h.IsPrimitive :=
      ⟨fun hirr => hirr.isPrimitive (by omega),
        fun hprim => (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mpr
          (irreducible_rat_trinomialInt_comp_monomial hk ha le_rfl (by decide))⟩
    rw [hirr_iff_prim]
    have hh_c0 : h.coeff 0 = f.eval b := by
      rw [coeff_zero_eq_eval_zero, eval_comp]
      simp [g]
    have hh_lc : h.leadingCoeff = a ^ (2 * k + 1) := by
      have hg_lc : g.leadingCoeff = a := by
        have hlt : (C b).degree < (C a * X ^ 1).degree := by
          rw [degree_C_mul_X_pow 1 ha]
          exact degree_C_le.trans_lt (by decide)
        rw [show g = C b + C a * X ^ 1 from add_comm _ _,
          leadingCoeff_add_of_degree_lt hlt, leadingCoeff_C_mul_X_pow]
      rw [leadingCoeff_comp (by omega), hf_mon.leadingCoeff, one_mul, hg_lc,
        natDegree_trinomialInt]
    constructor
    · intro hprim
      refine isCoprime_of_dvd a (f.eval b) (fun h0 => ha h0.1) fun d hd_nu _ hda hdb => ?_
      have hd_sub : C d ∣ g - C b :=
        (show g - C b = C a * X ^ 1 by simp only [g]; ring) ▸
          dvd_mul_of_dvd_left (map_dvd C hda) (X ^ 1)
      have hd_comp : C d ∣ h - C (f.eval b) :=
        (comp_C (p := f) (a := b)) ▸ C_dvd_comp_sub_comp_int hd_sub
      exact hd_nu (hprim d (by simpa using dvd_add hd_comp (map_dvd C hdb)))
    · intro hcop d ⟨q, hq⟩
      exact hcop.pow_left.isUnit_of_dvd'
        ⟨q.coeff h.natDegree, by rw [← hh_lc, leadingCoeff, hq, coeff_C_mul]⟩
        ⟨q.coeff 0, by rw [← hh_c0, hq, coeff_C_mul]⟩
  · exact irreducible_int_trinomialInt_comp_quad_iff hk ha

/-- Concrete non-monic (`a = 3, b = 1`) witness over `ℤ` for
`irreducible_int_trinomialInt_comp_quad_iff`: for every `2 ≤ k`, `f_k(3 X ^ 2 + 1)` is
irreducible in `ℤ[X]`. -/
theorem irreducible_int_trinomialInt_comp_three_X_sq_add_one {k : ℕ} (hk : 2 ≤ k) :
    Irreducible ((trinomialInt k).comp (C 3 * X ^ 2 + 1)) := by
  rw [show (1 : ℤ[X]) = C 1 from rfl,
    irreducible_int_trinomialInt_comp_quad_iff hk (by decide : (3 : ℤ) ≠ 0)]
  rw [eval_trinomialInt]
  norm_num

/-- Section 6 concluding example (line 680): `X ^ 4 + C 16` is `2`-superirreducible over `ℚ`. -/
theorem isKSuperirreducible_two_X_pow_four_add_sixteen :
    IsKSuperirreducible 2 (X ^ 4 + C 16 : ℚ[X]) := by
  have h16 : (C 16 : ℚ[X]) = C ((2 : ℚ) ^ 4) := by norm_num
  rw [h16]
  exact isKSuperirreducible_two_X_pow_four_add_pow_four (by norm_num)

private lemma cyclotomic_eight_rat : cyclotomic 8 ℚ = X ^ 4 + 1 := by
  have hp8 := prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 8) ℚ
  have hp4 := prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 4) ℚ
  have hdiv : (8 : ℕ).divisors = insert 8 (4 : ℕ).divisors := by decide
  rw [hdiv, Finset.prod_insert (by decide : (8 : ℕ) ∉ (4 : ℕ).divisors), hp4] at hp8
  have hne : (X ^ 4 - 1 : ℚ[X]) ≠ 0 := ne_zero_of_natDegree_gt (n := 0)
    (by rw [show (X ^ 4 - 1 : ℚ[X]) = X ^ 4 - C 1 by simp, natDegree_X_pow_sub_C]; decide)
  apply mul_left_cancel₀ hne
  calc (X ^ 4 - 1 : ℚ[X]) * cyclotomic 8 ℚ
      = cyclotomic 8 ℚ * (X ^ 4 - 1) := mul_comm _ _
    _ = X ^ 8 - 1 := hp8
    _ = (X ^ 4 - 1) * (X ^ 4 + 1) := by ring

private def unitsZModEightEquivKleinFour : (ZMod 8)ˣ ≃* Multiplicative (ZMod 2 × ZMod 2) where
  toFun u := Multiplicative.ofAdd ((u.val.val / 2 : ℕ), (u.val.val / 4 : ℕ))
  invFun p :=
    let ab := Multiplicative.toAdd p
    Units.mkOfMulEqOne (1 + 2 * (ab.1.val : ZMod 8) + 4 * (ab.2.val : ZMod 8))
      (1 + 2 * (ab.1.val : ZMod 8) + 4 * (ab.2.val : ZMod 8))
      (by revert p; decide)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- Section 6 concluding example (line 680): the `2`-superirreducible quartic `X ^ 4 + 16` over `ℚ`
has Galois group isomorphic to `C_2 × C_2` (`Multiplicative (ZMod 2 × ZMod 2)`). -/
theorem gal_X_pow_four_add_sixteen_equiv :
    Nonempty ((X ^ 4 + C 16 : ℚ[X]).Gal ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  let p : ℚ[X] := X ^ 4 + C 16
  let q : ℚ[X] := cyclotomic 8 ℚ
  have hne8 : NeZero ((8 : ℕ) : ℚ) := ⟨by norm_num⟩
  have hcyc : IsCyclotomicExtension {8} ℚ (CyclotomicField 8 ℚ) :=
    CyclotomicField.isCyclotomicExtension 8 ℚ
  have hsplit_q : IsSplittingField ℚ (CyclotomicField 8 ℚ) q :=
    IsCyclotomicExtension.splitting_field_cyclotomic 8 ℚ (CyclotomicField 8 ℚ)
  have hq_eq : q = X ^ 4 + 1 := cyclotomic_eight_rat
  have hq_splits : (q.map (algebraMap ℚ (CyclotomicField 8 ℚ))).Splits :=
    IsSplittingField.splits (CyclotomicField 8 ℚ) q
  have hq_mon : (q.map (algebraMap ℚ (CyclotomicField 8 ℚ))).Monic :=
    (cyclotomic.monic 8 ℚ).map _
  have hp_ne : p ≠ 0 := ne_zero_of_natDegree_gt (n := 0)
    (by dsimp only [p]; rw [natDegree_X_pow_add_C]; decide)
  have hp_splits : (p.map (algebraMap ℚ (CyclotomicField 8 ℚ))).Splits := by
    have hprod_q := hq_splits.eq_prod_roots
    rw [hq_mon.leadingCoeff, C_1, one_mul] at hprod_q
    let s := (q.map (algebraMap ℚ (CyclotomicField 8 ℚ))).roots
    have hs_card : s.card = 4 := by
      rw [← hq_splits.natDegree_eq_card_roots, hq_eq,
        natDegree_map_eq_of_injective (algebraMap ℚ (CyclotomicField 8 ℚ)).injective,
        show (X ^ 4 + 1 : ℚ[X]) = X ^ 4 + C 1 by simp, natDegree_X_pow_add_C]
    have hmap_p : p.map (algebraMap ℚ (CyclotomicField 8 ℚ)) =
        (s.map fun r : CyclotomicField 8 ℚ => X - C (2 * r)).prod := by
      have hqL : q.map (algebraMap ℚ (CyclotomicField 8 ℚ)) = X ^ 4 + 1 := by simp [hq_eq]
      have hprod_s : (s.map fun r : CyclotomicField 8 ℚ => X - C r).prod = X ^ 4 + 1 :=
        hqL ▸ hprod_q.symm
      have hcomp_s : ((s.map fun r : CyclotomicField 8 ℚ => X - C r).prod).comp
          (C (1 / 2 : CyclotomicField 8 ℚ) * X) =
          C ((1 / 2 : CyclotomicField 8 ℚ) ^ 4) *
            (s.map fun r : CyclotomicField 8 ℚ => X - C (2 * r)).prod := by
        have hcard_gen : ∀ m : Multiset (CyclotomicField 8 ℚ),
            ((m.map fun r : CyclotomicField 8 ℚ => X - C r).prod).comp
              (C (1 / 2 : CyclotomicField 8 ℚ) * X) =
              C ((1 / 2 : CyclotomicField 8 ℚ) ^ m.card) *
                (m.map fun r : CyclotomicField 8 ℚ => X - C (2 * r)).prod := by
          intro m
          induction m using Multiset.induction_on with
          | empty => simp
          | cons a m ih =>
            rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
              Multiset.card_cons, mul_comp, ih, sub_comp, X_comp, C_comp, pow_succ', C_mul]
            have hlin : C (1 / 2 : CyclotomicField 8 ℚ) * X - C a =
                C (1 / 2 : CyclotomicField 8 ℚ) * (X - C (2 * a)) := by
              rw [mul_sub, ← C_mul, ← mul_assoc]
              norm_num
            rw [hlin]
            ring
        simpa [hs_card] using hcard_gen s
      have hpL :
          p.map (algebraMap ℚ (CyclotomicField 8 ℚ)) =
            X ^ 4 + C (16 : CyclotomicField 8 ℚ) := by
        simp [p]
      have h16_comp :
          C (16 : CyclotomicField 8 ℚ) *
            (X ^ 4 + 1 : (CyclotomicField 8 ℚ)[X]).comp (C (1 / 2 : CyclotomicField 8 ℚ) * X) =
          X ^ 4 + C (16 : CyclotomicField 8 ℚ) := by
        rw [add_comp, pow_comp, one_comp, X_comp, mul_pow, ← C_pow, mul_add, ← mul_assoc,
          ← C_mul]
        norm_num
      calc p.map (algebraMap ℚ (CyclotomicField 8 ℚ))
          = C (16 : CyclotomicField 8 ℚ) *
              ((s.map fun r : CyclotomicField 8 ℚ => X - C r).prod).comp
                (C (1 / 2 : CyclotomicField 8 ℚ) * X) := by
              rw [hprod_s, h16_comp, hpL]
        _ = C (16 : CyclotomicField 8 ℚ) * (C ((1 / 2 : CyclotomicField 8 ℚ) ^ 4) *
              (s.map fun r : CyclotomicField 8 ℚ => X - C (2 * r)).prod) := by
              rw [hcomp_s]
        _ = (s.map fun r : CyclotomicField 8 ℚ => X - C (2 * r)).prod := by
              rw [← mul_assoc, ← C_mul]
              norm_num
    rw [hmap_p]
    exact Splits.multisetProd fun g hg => by
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hg
      exact Splits.X_sub_C (2 * r)
  have hadj_p : Algebra.adjoin ℚ (p.rootSet (CyclotomicField 8 ℚ)) = ⊤ := by
    have htop_q : Algebra.adjoin ℚ (q.rootSet (CyclotomicField 8 ℚ)) = ⊤ :=
      IsSplittingField.adjoin_rootSet (CyclotomicField 8 ℚ) q
    rw [eq_top_iff, ← htop_q, Algebra.adjoin_le_iff]
    intro r hr
    have hr_ev : aeval r q = 0 := (mem_rootSet.mp hr).2
    have hr4 : r ^ 4 + 1 = 0 := by simpa [hq_eq] using hr_ev
    have h2r_ev : aeval (2 * r) p = 0 := by
      simp only [p, map_add, map_pow, aeval_X, map_ofNat]
      linear_combination 16 * hr4
    have h2r_mem : 2 * r ∈ Algebra.adjoin ℚ (p.rootSet (CyclotomicField 8 ℚ)) :=
      Algebra.subset_adjoin (mem_rootSet.mpr ⟨hp_ne, h2r_ev⟩)
    have hr_half : r = algebraMap ℚ (CyclotomicField 8 ℚ) (1 / 2) * (2 * r) := by
      rw [map_div₀, map_one, map_ofNat]
      ring
    rw [hr_half]
    exact mul_mem (Subalgebra.algebraMap_mem _ (1 / 2 : ℚ)) h2r_mem
  have hsplit_L : IsSplittingField ℚ (CyclotomicField 8 ℚ) p := ⟨hp_splits, hadj_p⟩
  let e_field : CyclotomicField 8 ℚ ≃ₐ[ℚ] p.SplittingField :=
    IsSplittingField.algEquiv (CyclotomicField 8 ℚ) p
  let e_gal1 : p.Gal ≃* (cyclotomic 8 ℚ).Gal := (AlgEquiv.autCongr e_field).symm
  let e_gal2 : (cyclotomic 8 ℚ).Gal ≃* (ZMod 8)ˣ :=
    galCyclotomicEquivUnitsZMod (L := CyclotomicField 8 ℚ)
      (cyclotomic.irreducible_rat (by decide : 0 < 8))
  exact ⟨(e_gal1.trans e_gal2).trans unitsZModEightEquivKleinFour⟩

/-- Section 6 concluding example (line 680): `X ^ 3 + 2 X + 1` is irreducible over `ℤ`. -/
theorem irreducible_X_pow_three_add_two_X_add_one_int :
    Irreducible (X ^ 3 + C 2 * X + 1 : ℤ[X]) := by
  let f : ℤ[X] := X ^ 3 + C 2 * X + 1
  change Irreducible f
  have hf_le : f.natDegree ≤ 3 := by dsimp only [f]; compute_degree!
  have hf_c3 : f.coeff 3 = 1 := by
    simp only [f, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
    norm_num
  have hf_mon : f.Monic := monic_of_natDegree_le_of_coeff_eq_one 3 hf_le hf_c3
  have hf_deg : f.natDegree = 3 :=
    le_antisymm hf_le (le_natDegree_of_ne_zero (by rw [hf_c3]; decide))
  refine hf_mon.irreducible_iff_natDegree.mpr
    ⟨ne_of_apply_ne natDegree (by rw [hf_deg]; simp), fun p q hp hq hpq => ?_⟩
  by_contra hne
  push Not at hne
  have hsum : p.natDegree + q.natDegree = 3 := by
    rw [← natDegree_mul hp.ne_zero hq.ne_zero, hpq, hf_deg]
  let g : ℤ[X] := if p.natDegree = 1 then p else q
  have hg_mon : g.Monic := by
    dsimp only [g]
    split_ifs <;> assumption
  have hg_deg : g.natDegree = 1 := by
    dsimp only [g]
    split_ifs <;> omega
  have hg_dvd : g ∣ f := by
    dsimp only [g]
    split_ifs
    · exact ⟨q, hpq.symm⟩
    · exact ⟨p, hpq.symm.trans (mul_comm p q)⟩
  let r : ℤ := -g.coeff 0
  have hg1 : g.coeff 1 = 1 := hg_deg ▸ hg_mon.coeff_natDegree
  have hg_eq : g = X - C r := by
    ext n
    rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
    · simp [r]
    · rw [coeff_sub, coeff_X, coeff_C]
      simp [hg1]
    · have h0 : g.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp only [h0, coeff_sub, coeff_X, coeff_C, ite_eq_right (by omega : 1 ≠ n),
        ite_eq_right (by omega : n ≠ 0), sub_self]
  have hroot : f.eval r = 0 := dvd_iff_isRoot.mp (hg_eq ▸ hg_dvd)
  simp only [f, eval_add, eval_pow, eval_mul, eval_C, eval_X, eval_one] at hroot
  have hdvd1 : r ∣ 1 := ⟨-(r ^ 2 + 2), by linear_combination hroot⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1) with hr | hr
  · rw [hr] at hroot
    norm_num at hroot
  · rw [hr] at hroot
    norm_num at hroot

/-- Section 6 concluding example (line 680): `X ^ 3 + 2 X + 1` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_three_add_two_X_add_one_rat :
    Irreducible (X ^ 3 + C 2 * X + 1 : ℚ[X]) := by
  let f : ℤ[X] := X ^ 3 + C 2 * X + 1
  have hf_mon : f.Monic := monic_of_natDegree_le_of_coeff_eq_one 3
    (by dsimp only [f]; compute_degree!)
    (by simp only [f, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]; norm_num)
  have hirr := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_mon.isPrimitive).mp
    irreducible_X_pow_three_add_two_X_add_one_int
  have hmap : f.map (Int.castRingHom ℚ) = X ^ 3 + C 2 * X + 1 := by
    simp only [f, map_ofNat, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
  rwa [hmap] at hirr

/-- Section 6 concluding example (line 680): `X ^ 3 + 2 X + 1` is not `2`-superirreducible over
`ℚ` or `ℤ`. -/
theorem not_isKSuperirreducible_two_X_pow_three_add_two_X_add_one :
    ¬ IsKSuperirreducible 2 (X ^ 3 + C 2 * X + 1 : ℚ[X]) ∧
      ¬ IsKSuperirreducible 2 (X ^ 3 + C 2 * X + 1 : ℤ[X]) := by
  have hdegQ : (X ^ 3 + C 2 * X + 1 : ℚ[X]).natDegree = 3 :=
    le_antisymm (by compute_degree!) (le_natDegree_of_ne_zero
      (by simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]; norm_num))
  have hdegZ : (X ^ 3 + C 2 * X + 1 : ℤ[X]).natDegree = 3 :=
    le_antisymm (by compute_degree!) (le_natDegree_of_ne_zero
      (by simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]; norm_num))
  exact ⟨not_isKSuperirreducible_two_cubic_rat _ hdegQ,
    not_isKSuperirreducible_two_cubic_int _ hdegZ⟩

/-- Section 6 concluding example (line 680): the irreducible cubic `X ^ 3 + 2 X + 1` over `ℚ`
(which fails `2`-superirreducibility) has full symmetric Galois group `S_3`
(`Equiv.Perm (Fin 3)`). -/
theorem gal_X_pow_three_add_two_X_add_one_equiv_perm_fin_three :
    Nonempty ((X ^ 3 + C 2 * X + 1 : ℚ[X]).Gal ≃* Equiv.Perm (Fin 3)) := by
  let p : ℚ[X] := X ^ 3 + C 2 * X + 1
  change Nonempty (p.Gal ≃* Equiv.Perm (Fin 3))
  have hp_irr : Irreducible p := irreducible_X_pow_three_add_two_X_add_one_rat
  have hp_deg : p.natDegree = 3 :=
    le_antisymm (by dsimp only [p]; compute_degree!) (le_natDegree_of_ne_zero
      (by simp only [p, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]; norm_num))
  have hp_ne : p ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hsplitsC : Fact (p.map (algebraMap ℚ ℂ)).Splits := ⟨IsAlgClosed.splits _⟩
  have hcardC : Fintype.card (p.rootSet ℂ) = 3 := by
    simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
    rw [Multiset.toFinset_card_of_nodup
        (nodup_roots ((separable_map (algebraMap ℚ ℂ)).mpr hp_irr.separable)),
      ← hsplitsC.1.natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hp_deg]
  let gR : ℝ → ℝ := fun x => (p.map (algebraMap ℚ ℝ)).eval x
  have hgR_cont : Continuous gR := (p.map (algebraMap ℚ ℝ)).continuous
  have hgR_neg : gR (-1) = -2 := by
    simp only [gR, p, map_ofNat, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_one, Polynomial.map_ofNat, eval_add, eval_pow, eval_X,
      eval_mul, eval_ofNat, eval_one]
    norm_num
  have hgR_pos : gR 0 = 1 := by simp [gR, p]
  have hmem_Icc : (0 : ℝ) ∈ Set.Icc (gR (-1)) (gR 0) := by
    rw [hgR_neg, hgR_pos]
    exact ⟨by norm_num, by norm_num⟩
  obtain ⟨r₀, _, hr₀⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
    hgR_cont.continuousOn hmem_Icc
  have hr₀_mem : r₀ ∈ p.rootSet ℝ := by
    refine mem_rootSet.mpr ⟨hp_ne, ?_⟩
    rwa [aeval_def, ← eval_map]
  have huniq : Unique (p.rootSet ℝ) :=
    { default := ⟨r₀, hr₀_mem⟩
      uniq := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        have hx_ev : x ^ 3 + 2 * x + 1 = 0 := by
          have h1 := (mem_rootSet.mp hx).2
          simpa [p] using h1
        have hr_ev : r₀ ^ 3 + 2 * r₀ + 1 = 0 := by
          have h1 := (mem_rootSet.mp hr₀_mem).2
          simpa [p] using h1
        have hdiff : (x - r₀) * (x ^ 2 + x * r₀ + r₀ ^ 2 + 2) = 0 := by
          linear_combination hx_ev - hr_ev
        have hpos : 0 < x ^ 2 + x * r₀ + r₀ ^ 2 + 2 := by
          nlinarith [sq_nonneg (2 * x + r₀), sq_nonneg r₀]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne') }
  have hcardR : Fintype.card (p.rootSet ℝ) = 1 := Fintype.card_unique
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom p ℂ) :=
    Polynomial.Gal.galActionHom_bijective_of_prime_degree' hp_irr
      (hp_deg ▸ (by decide : Nat.Prime 3))
      (by rw [hcardR, hcardC]; decide)
      (by rw [hcardR, hcardC]; decide)
  let e₁ : p.Gal ≃* Equiv.Perm (p.rootSet ℂ) :=
    { Equiv.ofBijective (Polynomial.Gal.galActionHom p ℂ) hbij with
      map_mul' := map_mul (Polynomial.Gal.galActionHom p ℂ) }
  let eFin : p.rootSet ℂ ≃ Fin 3 := Fintype.equivFinOfCardEq hcardC
  let e₂ : Equiv.Perm (p.rootSet ℂ) ≃* Equiv.Perm (Fin 3) :=
    { Equiv.permCongr eFin with
      map_mul' := fun σ τ => (eFin.permCongr_trans τ σ).symm }
  exact ⟨e₁.trans e₂⟩

end SectionSixAndGaloisExamples

end Papers.arxiv_2409_16206
