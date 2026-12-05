module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliusz Brzeziński, Jan Stevens, "On
   unsolvable equations of prime degree", arXiv:2406.14221, https://arxiv.org/abs/2406.14221v3,
   DOI: https://doi.org/10.1080/00029890.2026.2660614. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Relrank
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2406_14221.Defs

import PaperLib.NumberTheory.ArithmeticHyperbolic.MaximalRealCyclotomic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RootsOfUnity.Complex
import Papers.arxiv_2406_14221.ConjInvariantChain
import Papers.arxiv_2406_14221.FieldExtensions
import Papers.arxiv_2406_14221.KroneckerTheorem
import TauCeti.NumberTheory.Cyclotomic.Adjoin

/-!
# Vandermonde's Cubic Polynomial, Sophie Germain Cyclotomic Subfields, and Cubic Radical Repair

This module formalizes Vandermonde's cubic $X^3 + X^2 - 2X - 1$, the cyclotomic and Sophie
Germain maximal real subfield construction for $\beta = \zeta + \overline{\zeta}$, the
reducible-radical phenomenon for $\alpha = \zeta_7 \sqrt[7]{11}$ and $\rho = \sqrt[7]{121}$,
the cyclotomic Galois automorphisms permuting the three real roots, joint non-vacuity for
Kronecker's theorem and the discriminant criterion, and the cubic radical erratum and repair.

## Main declarations

- `vdmondePoly`, `vdmondePolyBot`, `vdmondePoly_discr`, `vdmondePoly_irreducible`,
  `vdmondePolyBot_irreducible`: Vandermonde's irreducible cubic over $\mathbb{Q}$ and $\bot$
  with $\Delta = 49$.
- `vdmonde_zeta_add_conj_root`, `vdmonde_minpoly`, `sophieGermain_maximalRealSubfield`: minimal
  polynomial and maximal real subfield $\mathbb{Q}(\zeta + \overline{\zeta})$ for $7$ and Sophie
  Germain primes $p$.
- `vdmonde_reducible_radical_phenomenon`: $\alpha = \zeta_7 \sqrt[7]{11}$ is irreducible over
  $\mathbb{Q}$, $\overline{\alpha}$ is reducible over $\mathbb{Q}(\alpha)$, `vdmondePoly`
  splits over $\mathbb{Q}(\alpha, \overline{\alpha})$, and $X^7 - 11$ is reducible over
  $\mathbb{Q}(\rho)$ for $\rho = \alpha \overline{\alpha}$.
- `vdmonde_cyclotomic_automorphisms`, `vdmondePoly_solvable_and_kronecker_witness`: Galois orbits
  on the three real roots and joint non-vacuity witness for Kronecker's theorem.
- `repair_vdmonde_minus_third_eq_zero`, `erratum_vdmonde_plus_third_ne_zero`,
  `exists_vdmonde_radical_parameters`, `repair_vdmonde_three_distinct_roots`: disproof of $+1/3$
  and proof that $-1/3$ produces all three roots.

## Source correspondence

- `Kronecker-Weber-final.tex` (`arXiv:2406.14221`):
  - Section 4 (`lines 958–1005`, Example 17, `\label{vdmonde}`): `vdmondePoly`,
    `vdmondePolyBot`, `vdmondePoly_discr`, `vdmondePoly_irreducible`,
    `vdmondePolyBot_irreducible`, `vdmonde_zeta_add_conj_root`, `vdmonde_minpoly`,
    `sophieGermain_maximalRealSubfield`, `vdmonde_reducible_radical_phenomenon`,
    `vdmonde_cyclotomic_automorphisms`, `vdmondePoly_solvable_and_kronecker_witness`,
    `repair_vdmonde_minus_third_eq_zero`, `erratum_vdmonde_plus_third_ne_zero`,
    `exists_vdmonde_radical_parameters`, `repair_vdmonde_three_distinct_roots`.

## Formalization notes

- Example 17 (`lines 996–1002`): prints $+1/3$ instead of $-1/3$ in the cubic radical formula
  for the roots of $X^3 + X^2 - 2X - 1$; see `erratum_vdmonde_plus_third_ne_zero`,
  `repair_vdmonde_minus_third_eq_zero`, and `repair_vdmonde_three_distinct_roots`.
-/

public section

open Polynomial IntermediateField
open scoped ComplexConjugate

namespace Papers.arxiv_2406_14221

/-! ### Private Auxiliary Helpers -/

private noncomputable def ratEquivBot : ℚ ≃+* (⊥ : Subfield ℂ) :=
  RingEquiv.ofBijective (algebraMap ℚ (⊥ : Subfield ℂ))
    ⟨(algebraMap ℚ (⊥ : Subfield ℂ)).injective, fun x ↦ by
      obtain ⟨q, hq⟩ := (bot_le : (⊥ : Subfield ℂ) ≤ (Rat.castHom ℂ).fieldRange) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩

private lemma irreducible_map_ringEquiv {A B : Type*} [Field A] [Field B] (e : A ≃+* B)
    {g : A[X]} : Irreducible (g.map e.toRingHom) ↔ Irreducible g :=
  MulEquiv.irreducible_iff (Polynomial.mapEquiv e)

private lemma aeval_vdmondePoly_iff (r : ℂ) :
    aeval r (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) = 0 ↔ r ^ 3 + r ^ 2 - 2 * r - 1 = 0 := by
  simp only [map_sub, map_add, map_pow, map_mul, aeval_X, map_one, map_ofNat]

private lemma aeval_mk_eq_zero_if {K : Type*} [Field K] [Algebra K ℂ]
    (L : IntermediateField K ℂ) {x : ℂ} (hx : x ∈ L) {f : K[X]} (h : aeval x f = 0) :
    aeval (⟨x, hx⟩ : L) f = 0 :=
  L.val.injective ((Polynomial.aeval_algHom_apply L.val (⟨x, hx⟩ : L) f).symm.trans
    (h.trans (map_zero L.val).symm))

private lemma not_irreducible_of_natDegree_gt_one_of_root {K : Type*} [Field K] {f : K[X]}
    (hdeg : 1 < f.natDegree) {x : K} (hx : aeval x f = 0) : ¬ Irreducible f := fun hirr ↦ by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (by simpa [IsRoot.def, aeval_def] using hx)
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have hd := natDegree_eq_zero_of_isUnit hu; rw [natDegree_X_sub_C] at hd; omega
  · have hmul := natDegree_mul (X_sub_C_ne_zero x) (right_ne_zero_of_mul (hq ▸ hirr.ne_zero))
    rw [← hq, natDegree_X_sub_C, natDegree_eq_zero_of_isUnit hu] at hmul; omega

private lemma mem_intermediateField_rat_of_splits (L : IntermediateField ℚ ℂ) {f : ℚ[X]}
    (hf : f ≠ 0) (hsplits : (f.map (algebraMap ℚ L)).Splits) {z : ℂ} (hz : aeval z f = 0) :
    z ∈ L := by
  have hmap_eq : (f.map (algebraMap ℚ L)).map L.val.toRingHom = f.map (algebraMap ℚ ℂ) := by
    rw [Polynomial.map_map]; rfl
  have heval : eval z (f.map (algebraMap ℚ ℂ)) = 0 := by rwa [aeval_def, eval₂_eq_eval_map] at hz
  rw [← hmap_eq, hsplits.eq_prod_roots, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_multiset_prod, eval_mul, eval_C, eval_multiset_prod, mul_eq_zero] at heval
  rcases heval with hlc | hmem
  · exact absurd (L.val.toRingHom.injective (hlc.trans (map_zero _).symm))
      (leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero hf))
  · simp only [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hmem
    obtain ⟨q, ⟨r, ⟨w, -, rfl⟩, rfl⟩, hqz⟩ := hmem
    simp only [Polynomial.map_sub, map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
      sub_eq_zero] at hqz
    exact hqz ▸ w.2

private noncomputable def realIntermediateField : IntermediateField ℚ ℂ :=
  { carrier := {w : ℂ | star w = w}, one_mem' := by simp, zero_mem' := by simp
    mul_mem' {a b} ha hb := by change star (a * b) = a * b; rw [star_mul, ha, hb, mul_comm]
    add_mem' {a b} ha hb := by change star (a + b) = a + b; rw [star_add, ha, hb]
    inv_mem' {a} ha := by change star a⁻¹ = a⁻¹; rw [star_inv₀, ha]
    algebraMap_mem' r := by change star (r : ℂ) = (r : ℂ); simp }

/-! ### Vandermonde's Cubic Polynomial `X^3 + X^2 - 2X - 1` -/

/-- Vandermonde's cubic polynomial `X^3 + X^2 - 2X - 1` over `ℚ`. -/
noncomputable def vdmondePoly : ℚ[X] := X ^ 3 + X ^ 2 - 2 * X - 1

/-- Propositional unfolding equation for `vdmondePoly`. -/
lemma vdmondePoly_def : vdmondePoly = X ^ 3 + X ^ 2 - 2 * X - 1 := by rfl

/-- Vandermonde's cubic polynomial viewed over the prime subfield `⊥ : Subfield ℂ`. -/
noncomputable def vdmondePolyBot : (⊥ : Subfield ℂ)[X] :=
  vdmondePoly.map (algebraMap ℚ (⊥ : Subfield ℂ))

/-- Propositional unfolding equation for `vdmondePolyBot`. -/
lemma vdmondePolyBot_def :
    vdmondePolyBot = vdmondePoly.map (algebraMap ℚ (⊥ : Subfield ℂ)) := by rfl

/-- `vdmondePoly` has natural degree `3`. -/
lemma vdmondePoly_natDegree : vdmondePoly.natDegree = 3 := by
  rw [vdmondePoly_def]; compute_degree!

/-- `vdmondePoly` is monic. -/
lemma vdmondePoly_monic : vdmondePoly.Monic := by
  rw [vdmondePoly_def, show (X ^ 3 + X ^ 2 - 2 * X - 1 : ℚ[X]) = X ^ 3 + (X ^ 2 - 2 * X - 1)
    from by ring]
  exact monic_X_pow_add (by compute_degree!)

/-- `vdmondePoly` is nonzero. -/
lemma vdmondePoly_ne_zero : vdmondePoly ≠ 0 := vdmondePoly_monic.ne_zero

/-- The discriminant of `vdmondePoly` is `49`. -/
theorem vdmondePoly_discr : vdmondePoly.discr = 49 := by
  have hdeg : vdmondePoly.degree = 3 := by
    rw [degree_eq_natDegree vdmondePoly_ne_zero, vdmondePoly_natDegree]; norm_cast
  have hC : vdmondePoly = X ^ 3 + X ^ 2 - C 2 * X - C 1 := by
    rw [vdmondePoly_def, C_1]; simp [map_ofNat]
  rw [Polynomial.discr_of_degree_eq_three hdeg, hC]
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]; norm_num

/-- `vdmondePoly` is irreducible over `ℚ` since it has degree `3` and no rational roots. -/
theorem vdmondePoly_irreducible : Irreducible vdmondePoly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [vdmondePoly_natDegree]; decide) fun x hx ↦ ?_
  let fZ : ℤ[X] := X ^ 3 + X ^ 2 - 2 * X - 1
  have hfZ_monic : fZ.Monic := by
    rw [show fZ = X ^ 3 + (X ^ 2 - 2 * X - 1) from by dsimp only [fZ]; ring]
    exact monic_X_pow_add (by compute_degree!)
  have hmap : fZ.map (algebraMap ℤ ℚ) = vdmondePoly := by rw [vdmondePoly_def]; simp [fZ]
  have hax : aeval x fZ = 0 := by
    rw [← aeval_map_algebraMap ℚ, hmap]; simpa [IsRoot.def, aeval_def] using hx
  obtain ⟨k, rfl, hk⟩ := exists_integer_of_is_root_of_monic hfZ_monic hax
  have hc0 : fZ.coeff 0 = -1 := by dsimp only [fZ]; simp
  have hx_eval : (k : ℚ) ^ 3 + (k : ℚ) ^ 2 - 2 * (k : ℚ) - 1 = 0 := by
    simpa [vdmondePoly_def, IsRoot.def, aeval_def] using hx
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one (dvd_neg.mp (hc0 ▸ hk))) with rfl | rfl <;>
    norm_num at hx_eval

/-- `vdmondePolyBot` is irreducible over `⊥ : Subfield ℂ`. -/
theorem vdmondePolyBot_irreducible : Irreducible vdmondePolyBot :=
  (irreducible_map_ringEquiv ratEquivBot).mpr vdmondePoly_irreducible

private lemma vdmonde_rootSet_eq_of_three {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : aeval a vdmondePoly = 0) (hb : aeval b vdmondePoly = 0)
    (hc : aeval c vdmondePoly = 0) :
    {z : ℂ | aeval z vdmondePoly = 0} = {a, b, c} := by
  let S : Finset ℂ := {a, b, c}; let fC : ℂ[X] := vdmondePoly.map (algebraMap ℚ ℂ)
  have hfC0 : fC ≠ 0 := Polynomial.map_ne_zero vdmondePoly_ne_zero
  have hS_sub : S ⊆ fC.roots.toFinset := fun z hz ↦ by
    rw [Multiset.mem_toFinset, mem_roots hfC0, IsRoot.def, ← eval₂_eq_eval_map]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ha
    · exact (Finset.mem_insert.mp hz).elim (· ▸ hb) fun hz ↦ (Finset.mem_singleton.mp hz) ▸ hc
  have hS_card : S.card = 3 := Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hroots_le : fC.roots.toFinset.card ≤ 3 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' fC).trans
      (by rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, vdmondePoly_natDegree]))
  have hfin_eq : fC.roots.toFinset = S :=
    (Finset.eq_of_subset_of_card_le hS_sub (hS_card ▸ hroots_le)).symm
  ext z; have hmem : aeval z vdmondePoly = 0 ↔ z ∈ fC.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hfC0, IsRoot.def, ← eval₂_eq_eval_map]; rfl
  simp only [Set.mem_ofPred_eq]; rw [hmem, hfin_eq]; simp [S]

/-! ### Cyclotomic Roots, Sophie Germain Primes, and Maximal Real Subfields -/

/-- For any primitive `7`-th root of unity `ζ : ℂ`, `β = ζ + star ζ` is real, is a root of
`vdmondePoly`, and `ζ` satisfies `X^2 - β X + 1 = 0` over `ℚ⟮β⟯`. -/
theorem vdmonde_zeta_add_conj_root {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) :
    let β : ℂ := ζ + star ζ
    β.im = 0 ∧
    aeval β vdmondePoly = 0 ∧
    aeval ζ (X ^ 2 - C (⟨β, IntermediateField.mem_adjoin_simple_self ℚ β⟩ : ℚ⟮β⟯) * X + 1 :
      ℚ⟮β⟯[X]) = 0 := by
  intro β
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have hβ_eq : β = ζ + ζ⁻¹ := by rw [← hζ.star_eq_inv (by norm_num)]
  have hβ_im : β.im = 0 := by dsimp only [β]; simp [Complex.add_im]
  have hsum : ∑ i ∈ Finset.range 7, ζ ^ i = 0 :=
    (mul_eq_zero.mp (by rw [geom_sum_mul ζ 7, hζ.pow_eq_one, sub_self])).resolve_right
      (sub_ne_zero.mpr (hζ.ne_one (by norm_num)))
  have hpoly : β ^ 3 + β ^ 2 - 2 * β - 1 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hζ0); rw [mul_zero, hβ_eq]
    have hcalc : ζ ^ 3 * ((ζ + ζ⁻¹) ^ 3 + (ζ + ζ⁻¹) ^ 2 - 2 * (ζ + ζ⁻¹) - 1) =
        ∑ i ∈ Finset.range 7, ζ ^ i := by
      have := hζ.pow_eq_one
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; field_simp; ring
    rw [hcalc, hsum]
  have haeval_q : aeval ζ (X ^ 2 - C (⟨β, mem_adjoin_simple_self ℚ β⟩ : ℚ⟮β⟯) * X + 1 :
      ℚ⟮β⟯[X]) = 0 := by
    simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_one]
    change ζ ^ 2 - β * ζ + 1 = 0; rw [hβ_eq]; field_simp; ring
  exact ⟨hβ_im, vdmondePoly_def ▸ (aeval_vdmondePoly_iff β).mpr hpoly, haeval_q⟩

/-- **Sophie Germain maximal real subfield**: for any Sophie Germain prime `p` (`p.Prime` and
`(2 * p + 1).Prime`) and primitive `(2 * p + 1)`-th root of unity `ζ : ℂ`, the element
`β = ζ + star ζ` is real and generates the maximal real subfield `ℚ⟮β⟯ ⊆ ℚ⟮ζ⟯` of degree `p`
and index `2` in `ℚ⟮ζ⟯`, and every complex root of `minpoly ℚ β` is real. -/
theorem sophieGermain_maximalRealSubfield {p : ℕ} (hp : p.Prime) (hq : (2 * p + 1).Prime)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * p + 1)) :
    let β : ℂ := ζ + star ζ
    β.im = 0 ∧
    ℚ⟮β⟯ ≤ ℚ⟮ζ⟯ ∧
    Module.finrank ℚ ℚ⟮ζ⟯ = 2 * p ∧
    Module.finrank ℚ ℚ⟮β⟯ = p ∧
    IntermediateField.relfinrank ℚ⟮β⟯ ℚ⟮ζ⟯ = 2 ∧
    Irreducible (minpoly ℚ β) ∧
    (minpoly ℚ β).natDegree = p ∧
    (∀ z ∈ ℚ⟮ζ⟯, z.im = 0 ↔ z ∈ ℚ⟮β⟯) ∧
    (∀ z : ℂ, aeval z (minpoly ℚ β) = 0 → z.im = 0) := by
  intro β; let q : ℕ := 2 * p + 1
  have hq_odd : Odd q := ⟨p, rfl⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hq.ne_zero
  have hstar : star ζ = ζ⁻¹ := hζ.star_eq_inv hq.ne_zero
  have hβ_eq : β = ζ + ζ⁻¹ := by rw [← hstar]
  have hβ_im : β.im = 0 := by dsimp only [β]; simp [Complex.add_im]
  have hle : ℚ⟮β⟯ ≤ ℚ⟮ζ⟯ := adjoin_simple_le_iff.mpr
    (hβ_eq ▸ add_mem (mem_adjoin_simple_self ℚ ζ) (inv_mem (mem_adjoin_simple_self ℚ ζ)))
  have _ : NeZero q := ⟨hq.ne_zero⟩
  have _ : IsCyclotomicExtension {q} ℚ ℚ⟮ζ⟯ := hζ.isCyclotomicExtension_adjoin_singleton
  have hfin_ζ : Module.finrank ℚ ℚ⟮ζ⟯ = 2 * p := by
    rw [IsCyclotomicExtension.Rat.finrank (k := q) (K := ℚ⟮ζ⟯), Nat.totient_prime hq]; omega
  let β' : ℚ⟮β⟯ := ⟨β, mem_adjoin_simple_self ℚ β⟩; let g : ℚ⟮β⟯[X] := X ^ 2 - C β' * X + 1
  have hg_deg : g.natDegree = 2 := by dsimp only [g]; compute_degree!
  have hg_monic : g.Monic := by
    rw [show g = X ^ 2 + (1 - C β' * X) from by dsimp only [g]; ring]
    exact monic_X_pow_add (by compute_degree!)
  have hg_root : aeval ζ g = 0 := by
    dsimp only [g]; simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_one]
    change ζ ^ 2 - β * ζ + 1 = 0; rw [hβ_eq]; field_simp; ring
  have hζ_int_β : IsIntegral ℚ⟮β⟯ ζ := ⟨g, hg_monic, hg_root⟩
  have hext_eq : extendScalars hle = ℚ⟮β⟯⟮ζ⟯ := le_antisymm
    (fun _ hz ↦ (adjoin_simple_le_iff.mpr (mem_adjoin_simple_self ℚ⟮β⟯ ζ) :
      ℚ⟮ζ⟯ ≤ (ℚ⟮β⟯⟮ζ⟯).restrictScalars ℚ) hz)
    (adjoin_simple_le_iff.mpr (mem_adjoin_simple_self ℚ ζ))
  have _ : FiniteDimensional ℚ ℚ⟮ζ⟯ :=
    IsCyclotomicExtension.finiteDimensional (S := {q}) (K := ℚ) ℚ⟮ζ⟯
  have _ : FiniteDimensional ℚ⟮β⟯ (extendScalars hle) :=
    hext_eq ▸ adjoin.finiteDimensional hζ_int_β
  have hrel_le : relfinrank ℚ⟮β⟯ ℚ⟮ζ⟯ ≤ 2 := by
    rw [relfinrank_eq_finrank_of_le hle, hext_eq, adjoin.finrank hζ_int_β]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ⟮β⟯ ζ hg_root) hg_monic.ne_zero).trans hg_deg.le
  have hrel_pos : 0 < relfinrank ℚ⟮β⟯ ℚ⟮ζ⟯ := relfinrank_eq_finrank_of_le hle ▸ Module.finrank_pos
  have hrel_ne1 : relfinrank ℚ⟮β⟯ ℚ⟮ζ⟯ ≠ 1 := fun h1 ↦ (hβ_eq ▸ hζ.notMem_adjoin_add_inv hq
    hq_odd) ((relfinrank_eq_one_iff.mp h1) (mem_adjoin_simple_self ℚ ζ))
  have hrel : relfinrank ℚ⟮β⟯ ℚ⟮ζ⟯ = 2 := by omega
  have hfin_β : Module.finrank ℚ ℚ⟮β⟯ = p := by
    have hmul := finrank_bot_mul_relfinrank hle; rw [hrel, hfin_ζ] at hmul; omega
  have hβ_int : IsIntegral ℚ β := by
    have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral hq.pos
    have hinv_eq : ζ⁻¹ = ζ ^ (q - 1) := mul_left_cancel₀ hζ0 (by
      rw [mul_inv_cancel₀ hζ0, ← pow_succ', Nat.sub_add_cancel hq.pos, hζ.pow_eq_one])
    rw [hβ_eq, hinv_eq]; exact (hζ_int.add (hζ_int.pow _)).tower_top
  have hmin_irr : Irreducible (minpoly ℚ β) := minpoly.irreducible hβ_int
  have hmin_deg : (minpoly ℚ β).natDegree = p := by rw [← adjoin.finrank hβ_int, hfin_β]
  have hreal_iff : ∀ z ∈ ℚ⟮ζ⟯, z.im = 0 ↔ z ∈ ℚ⟮β⟯ := fun z hz ↦ ⟨fun hz_im ↦ by
    let M : IntermediateField ℚ ℂ := adjoin ℚ ({β, z} : Set ℂ)
    have hKβ_le_M : ℚ⟮β⟯ ≤ M := adjoin_simple_le_iff.mpr (subset_adjoin ℚ _ (by simp))
    have hM_le_Kζ : M ≤ ℚ⟮ζ⟯ := adjoin_le_iff.mpr fun w hw ↦
      hw.elim (· ▸ hle (mem_adjoin_simple_self ℚ β)) fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hz
    have hreal_sub : M ≤ realIntermediateField := adjoin_le_iff.mpr fun w hw ↦
      hw.elim (· ▸ Complex.conj_eq_iff_im.mpr hβ_im)
        fun h ↦ (Set.mem_singleton_iff.mp h) ▸ Complex.conj_eq_iff_im.mpr hz_im
    have hM_ne : relfinrank M ℚ⟮ζ⟯ ≠ 1 := fun h1 ↦ by
      have hstar_ζ : star ζ = ζ :=
        hreal_sub ((relfinrank_eq_one_iff.mp h1) (mem_adjoin_simple_self ℚ ζ))
      have hsq : ζ ^ 2 = 1 :=
        (sq ζ).trans ((congrArg (ζ * ·) (hstar ▸ hstar_ζ.symm)).trans (mul_inv_cancel₀ hζ0))
      have := Nat.le_of_dvd (by norm_num) (hζ.dvd_of_pow_eq_one 2 hsq); have := hp.two_le; omega
    have hmul := relfinrank_mul_relfinrank hKβ_le_M hM_le_Kζ; rw [hrel] at hmul
    have hKβ_eq_M : relfinrank ℚ⟮β⟯ M = 1 := (Nat.dvd_prime Nat.prime_two).mp ⟨_, hmul.symm⟩
      |>.resolve_right fun h2 ↦ by rw [h2] at hmul; omega
    exact (relfinrank_eq_one_iff.mp hKβ_eq_M) (subset_adjoin ℚ ({β, z} : Set ℂ) (by simp)),
    fun hz_mem ↦ Complex.conj_eq_iff_im.mp
      (hζ.star_eq_self_of_mem_adjoin_add_inv hq.ne_zero (hβ_eq ▸ hz_mem))⟩
  have hall_real : ∀ z : ℂ, aeval z (minpoly ℚ β) = 0 → z.im = 0 := by
    have _ : IsGalois ℚ ℚ⟮ζ⟯ := IsCyclotomicExtension.isGalois (S := {q}) (K := ℚ) (L := ℚ⟮ζ⟯)
    have _ : Normal ℚ ℚ⟮ζ⟯ := IsGalois.to_normal
    let β₀ : ℚ⟮ζ⟯ := ⟨β, hle (mem_adjoin_simple_self ℚ β)⟩
    have hβ₀_root : aeval β₀ (minpoly ℚ β) = 0 := aeval_mk_eq_zero_if ℚ⟮ζ⟯ _ (minpoly.aeval ℚ β)
    have hmin_eq : minpoly ℚ β₀ = minpoly ℚ β :=
      (minpoly.eq_of_irreducible_of_monic hmin_irr hβ₀_root (minpoly.monic hβ_int)).symm
    have hsplits : ((minpoly ℚ β).map (algebraMap ℚ ℚ⟮ζ⟯)).Splits := by
      rw [← hmin_eq]; exact Normal.splits (F := ℚ) inferInstance β₀
    let Sconj : IntermediateField ℚ ℂ :=
      { carrier := {w : ℂ | w ∈ ℚ⟮ζ⟯ ∧ star w ∈ ℚ⟮ζ⟯}
        one_mem' := ⟨ℚ⟮ζ⟯.one_mem, by simp⟩, zero_mem' := ⟨ℚ⟮ζ⟯.zero_mem, by simp⟩
        mul_mem' {a b} ha hb := ⟨ℚ⟮ζ⟯.mul_mem ha.1 hb.1,
          by simpa [star_mul] using ℚ⟮ζ⟯.mul_mem hb.2 ha.2⟩
        add_mem' {a b} ha hb := ⟨ℚ⟮ζ⟯.add_mem ha.1 hb.1,
          by simpa [star_add] using ℚ⟮ζ⟯.add_mem ha.2 hb.2⟩
        inv_mem' {a} ha := ⟨ℚ⟮ζ⟯.inv_mem ha.1, by simpa [star_inv₀] using ℚ⟮ζ⟯.inv_mem ha.2⟩
        algebraMap_mem' r := ⟨ℚ⟮ζ⟯.algebraMap_mem r, by simp⟩ }
    have hKζ_conj : ∀ w ∈ ℚ⟮ζ⟯, star w ∈ ℚ⟮ζ⟯ := fun w hw ↦
      ((IntermediateField.adjoin_simple_le_iff.mpr ⟨mem_adjoin_simple_self ℚ ζ,
        hstar ▸ inv_mem (mem_adjoin_simple_self ℚ ζ)⟩ : ℚ⟮ζ⟯ ≤ Sconj) hw).2
    let conjGal : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯ :=
      { toFun := fun w ↦ ⟨star (w : ℂ), hKζ_conj w w.2⟩
        invFun := fun w ↦ ⟨star (w : ℂ), hKζ_conj w w.2⟩
        left_inv := fun w ↦ Subtype.ext (star_star (w : ℂ))
        right_inv := fun w ↦ Subtype.ext (star_star (w : ℂ))
        map_mul' := fun u v ↦ Subtype.ext ((star_mul (u : ℂ) (v : ℂ)).trans (mul_comm _ _))
        map_add' := fun u v ↦ Subtype.ext (star_add (u : ℂ) (v : ℂ))
        commutes' := fun r ↦ Subtype.ext (by change star (r : ℂ) = (r : ℂ); simp) }
    have hgal_comm : ∀ σ τ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯, σ * τ = τ * σ := fun σ τ ↦ by
      let e := IsCyclotomicExtension.autEquivPow ℚ⟮ζ⟯
        (Polynomial.cyclotomic.irreducible_rat hq.pos)
      apply e.injective; rw [map_mul, map_mul]; exact mul_comm (e σ) (e τ)
    intro z hz
    have hz_mem : z ∈ ℚ⟮ζ⟯ := mem_intermediateField_rat_of_splits ℚ⟮ζ⟯ hmin_irr.ne_zero hsplits hz
    obtain ⟨σ, hσ⟩ := normal_exists_algEquiv_of_root hmin_irr hβ₀_root
      (aeval_mk_eq_zero_if ℚ⟮ζ⟯ hz_mem hz)
    have hconj_β : conjGal β₀ = β₀ := Subtype.ext (Complex.conj_eq_iff_im.mpr hβ_im)
    have hconj_z : conjGal ⟨z, hz_mem⟩ = ⟨z, hz_mem⟩ := by
      rw [← hσ, ← AlgEquiv.mul_apply, hgal_comm, AlgEquiv.mul_apply, hconj_β, hσ]
    exact Complex.conj_eq_iff_im.mp (congr_arg Subtype.val hconj_z)
  exact ⟨hβ_im, hle, hfin_ζ, hfin_β, hrel, hmin_irr, hmin_deg, hreal_iff, hall_real⟩

/-- For any primitive `7`-th root of unity `ζ : ℂ`, the minimal polynomial of `β = ζ + star ζ`
over `ℚ` is `vdmondePoly`, `[ℚ⟮ζ⟯ : ℚ] = 6`, `[ℚ⟮β⟯ : ℚ] = 3`, `[ℚ⟮ζ⟯ : ℚ⟮β⟯] = 2`, and
`ℚ⟮β⟯ = ℚ⟮ζ⟯ ∩ ℝ`. -/
theorem vdmonde_minpoly {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) :
    let β : ℂ := ζ + star ζ
    minpoly ℚ β = vdmondePoly ∧
    Module.finrank ℚ ℚ⟮ζ⟯ = 6 ∧
    Module.finrank ℚ ℚ⟮β⟯ = 3 ∧
    IntermediateField.relfinrank ℚ⟮β⟯ ℚ⟮ζ⟯ = 2 ∧
    (∀ z ∈ ℚ⟮ζ⟯, z.im = 0 ↔ z ∈ ℚ⟮β⟯) := by
  intro β
  obtain ⟨-, hroot, -⟩ := vdmonde_zeta_add_conj_root hζ
  obtain ⟨-, -, hfin_ζ, hfin_β, hrel, -, -, hreal_iff, -⟩ :=
    sophieGermain_maximalRealSubfield (p := 3) (by decide) (by decide) hζ
  exact ⟨(minpoly.eq_of_irreducible_of_monic
    vdmondePoly_irreducible hroot vdmondePoly_monic).symm, hfin_ζ, hfin_β, hrel, hreal_iff⟩

/-! ### Reducible-Radical Phenomenon for `α = ζ * 11^(1/7)` -/

/-- For a primitive `7`-th root of unity `ζ : ℂ` and `α = ζ * 11^(1/7)`, `α` is an irreducible
radical of degree `7` over `ℚ`, `vdmondePoly` remains irreducible over `K₁ = ℚ⟮α⟯`, `star α` is a
reducible radical over `K₁`, `K₂ = ℚ⟮α, star α⟯` contains `ζ` and `ζ + star ζ` so `vdmondePoly`
becomes reducible over `K₂`, and `ρ = radNorm 7 11 = α * star α` already makes `X^7 - 11`
reducible over `ℚ⟮ρ⟯` via `11^(1/7) = ρ^4 / 11`. -/
theorem vdmonde_reducible_radical_phenomenon {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) :
    let r₁₁ : ℝ := (11 : ℝ) ^ (1 / 7 : ℝ)
    let α : ℂ := ζ * (r₁₁ : ℂ)
    let K₁ : IntermediateField ℚ ℂ := ℚ⟮α⟯
    let K₂ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α, star α} : Set ℂ)
    let ρ : ℂ := (radNorm 7 (11 : (⊥ : Subfield ℂ)) : ℂ)
    (α ^ 7 = (11 : ℂ) ∧ IsIrreducibleRadical ℚ α 7 ∧ Module.finrank ℚ K₁ = 7) ∧
    Irreducible (vdmondePoly.map (algebraMap ℚ K₁)) ∧
    (IsReducibleRadical K₁ (star α) 7 ∧ (star α) ^ 7 = (11 : ℂ)) ∧
    (ζ ∈ K₂ ∧ ζ + star ζ ∈ K₂ ∧ ¬ Irreducible (vdmondePoly.map (algebraMap ℚ K₂))) ∧
    (ρ = α * star α ∧ (r₁₁ : ℂ) = ρ ^ 4 / 11 ∧ (r₁₁ : ℂ) ∈ ℚ⟮ρ⟯ ∧
      ¬ Irreducible (X ^ 7 - C (11 : ℚ⟮ρ⟯))) := by
  intro r₁₁ α K₁ K₂ ρ
  have hr_pow : r₁₁ ^ 7 = 11 := by
    dsimp only [r₁₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hα7 : α ^ 7 = (11 : ℂ) := by
    dsimp only [α]; rw [mul_pow, hζ.pow_eq_one, one_mul, ← Complex.ofReal_pow, hr_pow]; norm_num
  have hbin_irr : Irreducible (X ^ 7 - C (11 : ℚ) : ℚ[X]) := by
    let fZ : ℤ[X] := X ^ 7 - 11; let P : Ideal ℤ := Ideal.span {(11 : ℤ)}
    have hfZ_monic : fZ.Monic := monic_X_pow_sub_C 11 (by norm_num)
    have hfZ_deg : fZ.natDegree = 7 := by dsimp only [fZ]; compute_degree!
    have hP_prime : P.IsPrime := (Ideal.span_singleton_prime (by norm_num)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide))
    have hmem : ∀ {n : ℕ}, n < fZ.natDegree → fZ.coeff n ∈ P := fun {n} hn ↦ by
      rw [hfZ_deg] at hn; dsimp only [fZ, P]; rw [Ideal.mem_span_singleton]
      interval_cases n <;> simp
    have hnot_mem : fZ.coeff 0 ∉ P ^ 2 := by
      dsimp only [fZ, P]; rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; simp
    have hfZ_irr : Irreducible fZ := (hfZ_monic.isEisensteinAt_of_mem_of_notMem hP_prime.ne_top
      hmem hnot_mem).irreducible hP_prime hfZ_monic.isPrimitive (hfZ_deg ▸ by norm_num)
    have hmap : fZ.map (Int.castRingHom ℚ) = X ^ 7 - C (11 : ℚ) := by
      rw [show fZ = X ^ 7 - C 11 from rfl, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, map_ofNat]
    exact hmap ▸ (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      hfZ_monic.isPrimitive).mp hfZ_irr
  have hα_irr : IsIrreducibleRadical ℚ α 7 :=
    isIrreducibleRadical_iff.mpr ⟨by norm_num, 11, by simpa using hα7, hbin_irr⟩
  have hα_root : aeval α (X ^ 7 - C (11 : ℚ) : ℚ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]; simpa using hα7
  have hα_int : IsIntegral ℚ α :=
    ⟨X ^ 7 - C (11 : ℚ), monic_X_pow_sub_C 11 (by norm_num), hα_root⟩
  have hfin_K₁ : Module.finrank ℚ K₁ = 7 := by
    dsimp only [K₁]; rw [IntermediateField.adjoin.finrank hα_int,
      ← minpoly.eq_of_irreducible_of_monic hbin_irr hα_root (monic_X_pow_sub_C 11 (by norm_num)),
      Polynomial.natDegree_X_pow_sub_C]
  have _ : FiniteDimensional ℚ K₁ := IntermediateField.adjoin.finiteDimensional hα_int
  have hvd_K₁ : Irreducible (vdmondePoly.map (algebraMap ℚ K₁)) :=
    irreducible_of_coprime_finrank vdmondePoly_irreducible
      (by rw [vdmondePoly_natDegree, hfin_K₁]; decide)
  have hstar_α7 : (star α) ^ 7 = (11 : ℂ) := by rw [← star_pow, hα7]; simp
  have hstar_red : IsReducibleRadical K₁ (star α) 7 :=
    isReducibleRadical_iff.mpr ⟨by norm_num, (11 : K₁), hstar_α7,
      (binomial_reducible_iff_exists_pow_eq (q := 7) (by decide) (11 : K₁)).mpr
        ⟨⟨α, mem_adjoin_simple_self ℚ α⟩, Subtype.ext hα7⟩⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have hstar_ζ : star ζ = ζ⁻¹ := hζ.star_eq_inv (by norm_num)
  have hstar_α_eq : star α = (r₁₁ : ℂ) * ζ⁻¹ := by
    dsimp only [α]
    rw [star_mul, show star (r₁₁ : ℂ) = (r₁₁ : ℂ) from Complex.conj_ofReal _, hstar_ζ]
  have hζ2_eq : ζ ^ 2 = α / star α := by
    rw [hstar_α_eq]; dsimp only [α]
    have hrC0 : (r₁₁ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp
  have hζ_mem_K₂ : ζ ∈ K₂ := by
    have hζ_eq : ζ = (α / star α) ^ 4 := by
      rw [← hζ2_eq, ← pow_mul, show 2 * 4 = 7 + 1 by rfl, pow_add,
        hζ.pow_eq_one, one_mul, pow_one]
    exact hζ_eq ▸ K₂.pow_mem (K₂.div_mem (subset_adjoin ℚ _ (by simp))
      (subset_adjoin ℚ _ (by simp))) 4
  have hβ_mem_K₂ : ζ + star ζ ∈ K₂ := hstar_ζ ▸ K₂.add_mem hζ_mem_K₂ (K₂.inv_mem hζ_mem_K₂)
  have hvd_K₂_red : ¬ Irreducible (vdmondePoly.map (algebraMap ℚ K₂)) := by
    refine not_irreducible_of_natDegree_gt_one_of_root (x := ⟨ζ + star ζ, hβ_mem_K₂⟩) ?_ ?_
    · rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K₂).injective,
        vdmondePoly_natDegree]; omega
    · rw [aeval_map_algebraMap]
      exact aeval_mk_eq_zero_if K₂ hβ_mem_K₂ (vdmonde_zeta_add_conj_root hζ).2.1
  have hρ_eq : ρ = α * star α :=
    ofReal_radNorm_eq_mul_star (by norm_num : 7 ≠ 0) (a := (11 : (⊥ : Subfield ℂ))) hα7
  have hρ_r11 : ρ = (r₁₁ : ℂ) ^ 2 := by rw [hρ_eq, hstar_α_eq]; dsimp only [α]; field_simp
  have hr11_eq : (r₁₁ : ℂ) = ρ ^ 4 / 11 := by
    have hrC7 : (r₁₁ : ℂ) ^ 7 = 11 := by rw [← Complex.ofReal_pow, hr_pow]; norm_num
    rw [hρ_r11]; calc (r₁₁ : ℂ) = (r₁₁ : ℂ) ^ 7 * (r₁₁ : ℂ) / 11 := by rw [hrC7]; ring
      _ = ((r₁₁ : ℂ) ^ 2) ^ 4 / 11 := by ring
  have hr11_mem : (r₁₁ : ℂ) ∈ ℚ⟮ρ⟯ := hr11_eq ▸ ℚ⟮ρ⟯.div_mem
    (ℚ⟮ρ⟯.pow_mem (mem_adjoin_simple_self ℚ ρ) 4) (IntermediateField.algebraMap_mem ℚ⟮ρ⟯ 11)
  have hbin_ρ_red : ¬ Irreducible (X ^ 7 - C (11 : ℚ⟮ρ⟯)) :=
    (binomial_reducible_iff_exists_pow_eq (q := 7) (by decide) (11 : ℚ⟮ρ⟯)).mpr
      ⟨⟨(r₁₁ : ℂ), hr11_mem⟩, Subtype.ext
        (by change (r₁₁ : ℂ) ^ 7 = 11; rw [← Complex.ofReal_pow, hr_pow]; norm_num)⟩
  exact ⟨⟨hα7, hα_irr, hfin_K₁⟩, hvd_K₁, ⟨hstar_red, hstar_α7⟩,
    ⟨hζ_mem_K₂, hβ_mem_K₂, hvd_K₂_red⟩, ⟨hρ_eq, hr11_eq, hr11_mem, hbin_ρ_red⟩⟩

/-! ### Cyclotomic Automorphisms and Root Exhaustion -/

/-- For a primitive `7`-th root of unity `ζ : ℂ`, `L = ℚ⟮ζ⟯` has degree `6` over `ℚ`,
`vdmondePoly` becomes reducible over `L`, the six automorphisms `σ_k : ζ ↦ ζ^k` (`1 ≤ k ≤ 6`) map
`β = ζ + star ζ` to `ζ^k + ζ^(7 - k)` hitting each of the three pairwise distinct real roots
`ζ + ζ^6`, `ζ^2 + ζ^5`, `ζ^3 + ζ^4` twice. -/
theorem vdmonde_cyclotomic_automorphisms {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 7) :
    let L : IntermediateField ℚ ℂ := ℚ⟮ζ⟯
    let β : ℂ := ζ + star ζ
    have hβ_mem : β ∈ L :=
      (sophieGermain_maximalRealSubfield (p := 3) (by decide) (by decide) hζ).2.1
        (mem_adjoin_simple_self ℚ β)
    Module.finrank ℚ L = 6 ∧
    ¬ Irreducible (vdmondePoly.map (algebraMap ℚ L)) ∧
    (∀ k ∈ Finset.Icc 1 6, ∃ σ : L ≃ₐ[ℚ] L,
      (σ ⟨ζ, mem_adjoin_simple_self ℚ ζ⟩ : ℂ) = ζ ^ k ∧
      (σ ⟨β, hβ_mem⟩ : ℂ) = ζ ^ k + ζ ^ (7 - k)) ∧
    (∀ k ∈ Finset.Icc 1 6, ζ ^ k + ζ ^ (7 - k) = ζ ^ (7 - k) + ζ ^ (7 - (7 - k))) ∧
    ζ + ζ ^ 6 ≠ ζ ^ 2 + ζ ^ 5 ∧
    ζ + ζ ^ 6 ≠ ζ ^ 3 + ζ ^ 4 ∧
    ζ ^ 2 + ζ ^ 5 ≠ ζ ^ 3 + ζ ^ 4 ∧
    (∀ z : ℂ, aeval z vdmondePoly = 0 → z.im = 0) ∧
    {z : ℂ | aeval z vdmondePoly = 0} = {ζ + ζ ^ 6, ζ ^ 2 + ζ ^ 5, ζ ^ 3 + ζ ^ 4} := by
  intro L β hβ_mem
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have hstar_ζ : star ζ = ζ⁻¹ := hζ.star_eq_inv (by norm_num)
  have hmin := vdmonde_minpoly hζ
  have hvd_red : ¬ Irreducible (vdmondePoly.map (algebraMap ℚ L)) := by
    refine not_irreducible_of_natDegree_gt_one_of_root (x := ⟨β, hβ_mem⟩) ?_ ?_
    · rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ L).injective,
        vdmondePoly_natDegree]; omega
    · rw [aeval_map_algebraMap]
      exact aeval_mk_eq_zero_if L hβ_mem (vdmonde_zeta_add_conj_root hζ).2.1
  have _ : NeZero 7 := ⟨by norm_num⟩
  have _ : IsCyclotomicExtension {7} ℚ L := hζ.isCyclotomicExtension_adjoin_singleton
  have _ : IsGalois ℚ L := IsCyclotomicExtension.isGalois (S := {7}) (K := ℚ) (L := L)
  have _ : Normal ℚ L := IsGalois.to_normal
  have hprim_pow : ∀ k ∈ Finset.Icc 1 6, IsPrimitiveRoot (ζ ^ k) 7 := fun k hk ↦
    hζ.pow_of_coprime k ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr fun hdvd ↦ by
      obtain ⟨hk1, hk6⟩ := Finset.mem_Icc.mp hk
      have := Nat.le_of_dvd hk1 hdvd; omega).symm
  have hinv_eq : ∀ m : ℕ, m ≤ 7 → ζ ^ (7 - m) = (ζ ^ m)⁻¹ := fun m hm ↦
    mul_left_cancel₀ (pow_ne_zero m hζ0) (by
      rw [mul_inv_cancel₀ (pow_ne_zero m hζ0), ← pow_add, Nat.add_sub_cancel' hm, hζ.pow_eq_one])
  have haut : ∀ k ∈ Finset.Icc 1 6, ∃ σ : L ≃ₐ[ℚ] L,
      (σ ⟨ζ, mem_adjoin_simple_self ℚ ζ⟩ : ℂ) = ζ ^ k ∧
      (σ ⟨β, hβ_mem⟩ : ℂ) = ζ ^ k + ζ ^ (7 - k) := fun k hk ↦ by
    let ζ₀ : L := ⟨ζ, mem_adjoin_simple_self ℚ ζ⟩
    have hcyc : ∀ {w : ℂ}, IsPrimitiveRoot w 7 → aeval w (Polynomial.cyclotomic 7 ℚ) = 0 :=
      fun hw ↦ by
        rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_cyclotomic]
        exact (hw.isRoot_cyclotomic (by norm_num)).eq_zero
    obtain ⟨σ, hσ⟩ := normal_exists_algEquiv_of_root (Polynomial.cyclotomic.irreducible_rat
      (by norm_num)) (aeval_mk_eq_zero_if L _ (hcyc hζ))
      (aeval_mk_eq_zero_if L (L.pow_mem (mem_adjoin_simple_self ℚ ζ) k) (hcyc (hprim_pow k hk)))
    refine ⟨σ, congr_arg Subtype.val hσ, ?_⟩
    have hβ_in_L : (⟨β, hβ_mem⟩ : L) = ζ₀ + ζ₀⁻¹ :=
      Subtype.ext (by change ζ + star ζ = ζ + ζ⁻¹; rw [hstar_ζ])
    rw [hβ_in_L, map_add, map_inv₀, hσ]
    change ζ ^ k + (ζ ^ k)⁻¹ = ζ ^ k + ζ ^ (7 - k)
    rw [hinv_eq k ((Finset.mem_Icc.mp hk).2.trans (by omega))]
  have hsymm : ∀ k ∈ Finset.Icc 1 6, ζ ^ k + ζ ^ (7 - k) = ζ ^ (7 - k) + ζ ^ (7 - (7 - k)) :=
    fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [show 7 - (7 - k) = k by omega, add_comm]
  have hdistinct_pair : ∀ {i j : ℕ}, 1 ≤ i ∧ i < j ∧ j ≤ 3 →
      ζ ^ i + ζ ^ (7 - i) ≠ ζ ^ j + ζ ^ (7 - j) := fun {i j} ⟨hi, hij, hj⟩ heq ↦ by
    rw [hinv_eq i (by omega), hinv_eq j (by omega)] at heq
    have hi0 := pow_ne_zero i hζ0; have hj0 := pow_ne_zero j hζ0
    have hprod : (ζ ^ i - ζ ^ j) * (ζ ^ i * ζ ^ j - 1) = 0 := by
      rw [show (ζ ^ i - ζ ^ j) * (ζ ^ i * ζ ^ j - 1) =
          ζ ^ i * ζ ^ j * ((ζ ^ i + (ζ ^ i)⁻¹) - (ζ ^ j + (ζ ^ j)⁻¹)) by field_simp; ring,
        sub_eq_zero.mpr heq, mul_zero]
    rcases mul_eq_zero.mp hprod with h1 | h2
    · have := hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (sub_eq_zero.mp h1); omega
    · have := Nat.le_of_dvd (by omega)
        (hζ.pow_eq_one_iff_dvd (i + j) |>.mp (by rw [pow_add]; exact sub_eq_zero.mp h2)); omega
  have h12 : ζ + ζ ^ 6 ≠ ζ ^ 2 + ζ ^ 5 := by
    simpa only [pow_one] using hdistinct_pair (i := 1) (j := 2) (by decide)
  have h13 : ζ + ζ ^ 6 ≠ ζ ^ 3 + ζ ^ 4 := by
    simpa only [pow_one] using hdistinct_pair (i := 1) (j := 3) (by decide)
  have h23 : ζ ^ 2 + ζ ^ 5 ≠ ζ ^ 3 + ζ ^ 4 := hdistinct_pair (i := 2) (j := 3) (by decide)
  have hroot_k : ∀ k ∈ Finset.Icc 1 6,
      aeval (ζ ^ k + ζ ^ (7 - k)) vdmondePoly = 0 := fun k hk ↦ by
    have hinv_k : star (ζ ^ k) = ζ ^ (7 - k) := by
      rw [(hprim_pow k hk).star_eq_inv (by norm_num),
        hinv_eq k ((Finset.mem_Icc.mp hk).2.trans (by omega))]
    rw [← hinv_k]; exact (vdmonde_zeta_add_conj_root (hprim_pow k hk)).2.1
  have hroot_set := vdmonde_rootSet_eq_of_three h12 h13 h23
    (by simpa only [pow_one] using hroot_k 1 (by decide)) (hroot_k 2 (by decide))
    (hroot_k 3 (by decide))
  have hall_real : ∀ z : ℂ, aeval z vdmondePoly = 0 → z.im = 0 := fun z hz ↦
    (sophieGermain_maximalRealSubfield (p := 3) (by decide) (by decide) hζ).2.2.2.2.2.2.2.2 z
      (hmin.1 ▸ hz)
  exact ⟨hmin.2.1, hvd_red, haut, hsymm, h12, h13, h23, hall_real, hroot_set⟩

/-! ### Joint Non-Vacuity Witness for Kronecker's Theorem and Discriminant Criterion -/

/-- Joint non-vacuity check: `vdmondePoly` is solvable by radicals over `ℚ`, `vdmondePolyBot`
satisfies all hypotheses of `thmOurKronecker` and `kronecker_discr_mod_four` in the
`p % 4 = 3` branch, with all three complex roots real and positive discriminant `49`. -/
theorem vdmondePoly_solvable_and_kronecker_witness :
    IsPolySolvableByRadicals vdmondePoly ∧
    IsConjInvariant (⊥ : Subfield ℂ) ∧
    Irreducible vdmondePolyBot ∧
    vdmondePolyBot.natDegree.Prime ∧
    Odd vdmondePolyBot.natDegree ∧
    HasRealCoeffs vdmondePolyBot ∧
    IsPolySolvableByRadicals vdmondePolyBot ∧
    vdmondePolyBot.natDegree % 4 = 3 ∧
    (realRoots vdmondePolyBot).card = 3 ∧
    (complexRoots vdmondePolyBot).card = 3 ∧
    0 < vdmondePoly.discr ∧
    0 < (vdmondePolyBot.discr : ℂ).re := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (7 : ℕ))
  have hζ : IsPrimitiveRoot ζ 7 := Complex.isPrimitiveRoot_exp 7 (by norm_num)
  have hauto := vdmonde_cyclotomic_automorphisms hζ
  have hdeg_bot : vdmondePolyBot.natDegree = 3 := by
    rw [vdmondePolyBot_def, natDegree_map_eq_of_injective (algebraMap ℚ _).injective,
      vdmondePoly_natDegree]
  have hreal_bot : HasRealCoeffs vdmondePolyBot :=
    hasRealCoeffs_of_forall_im_eq_zero (fun z hz ↦ by
      obtain ⟨r, rfl⟩ := (bot_le : (⊥ : Subfield ℂ) ≤ Complex.ofRealHom.fieldRange) hz
      exact Complex.ofReal_im r) vdmondePolyBot
  have haeval_bot_iff :
      ∀ z : ℂ, aeval z vdmondePolyBot = 0 ↔ aeval z vdmondePoly = 0 := fun z ↦ by
    rw [vdmondePolyBot_def, aeval_def, eval₂_map,
      ← IsScalarTower.algebraMap_eq ℚ (⊥ : Subfield ℂ) ℂ, ← aeval_def]
  have hζ_solv : ζ ∈ solvableByRad (⊥ : Subfield ℂ) ℂ :=
    solvableByRad.rad_mem (by norm_num : 7 ≠ 0) (hζ.pow_eq_one ▸ one_mem _)
  have hsolv_bot : IsPolySolvableByRadicals vdmondePolyBot := by
    rw [isPolySolvableByRadicals_iff_forall_root_mem_solvableByRad
      vdmondePolyBot_irreducible.ne_zero]
    intro z hz; have hz_rat : z ∈ {w : ℂ | aeval w vdmondePoly = 0} := (haeval_bot_iff z).mp hz
    rw [hauto.2.2.2.2.2.2.2.2] at hz_rat
    rcases hz_rat with rfl | hz_rat
    · exact add_mem hζ_solv (pow_mem hζ_solv 6)
    · exact hz_rat.elim (· ▸ add_mem (pow_mem hζ_solv 2) (pow_mem hζ_solv 5))
        (· ▸ add_mem (pow_mem hζ_solv 3) (pow_mem hζ_solv 4))
  have hsolv_rat : IsPolySolvableByRadicals vdmondePoly := by
    have heq : vdmondePoly = vdmondePolyBot.map ratEquivBot.symm.toRingHom := by
      rw [show vdmondePolyBot = vdmondePoly.map ratEquivBot.toRingHom from rfl,
        Polynomial.map_map]
      exact (Polynomial.map_id).symm.trans (by congr 1; ext q; simp)
    exact heq ▸ isPolySolvableByRadicals_map_ringEquiv ratEquivBot.symm
      vdmondePolyBot_irreducible.ne_zero hsolv_bot
  have hcomp_card : (complexRoots vdmondePolyBot).card = 3 :=
    (complexRoots_card_eq_natDegree_of_irreducible vdmondePolyBot_irreducible).trans hdeg_bot
  have hreal_card : (realRoots vdmondePolyBot).card = 3 := by
    rw [(realRoots_card_eq_iff_forall_im_eq_zero vdmondePolyBot_irreducible.ne_zero).mpr
      fun z hz ↦ hauto.2.2.2.2.2.2.2.1 z ((haeval_bot_iff z).mp hz), hcomp_card]
  have hdiscr_bot_pos : 0 < (vdmondePolyBot.discr : ℂ).re :=
    ((kronecker_discr_mod_four isConjInvariant_bot vdmondePolyBot_irreducible
      (hdeg_bot ▸ by decide) (hdeg_bot ▸ by decide) hreal_bot hsolv_bot).1
      (by rw [hdeg_bot])).1.mp (by rw [hreal_card, hcomp_card])
  exact ⟨hsolv_rat, isConjInvariant_bot, vdmondePolyBot_irreducible, hdeg_bot ▸ by decide,
    hdeg_bot ▸ by decide, hreal_bot, hsolv_bot, by rw [hdeg_bot], hreal_card, hcomp_card,
    by rw [vdmondePoly_discr]; norm_num, hdiscr_bot_pos⟩

/-! ### Cubic Radical Formula Erratum and Repair -/

private lemma twentyEight_add_eightyFour_mul_ne_zero {s : ℂ} (hs : s ^ 2 = -3) :
    28 + 84 * s ≠ 0 := fun h0 ↦ by
  have hsq : (84 * s) ^ 2 = (-28 : ℂ) ^ 2 := by rw [eq_neg_of_add_eq_zero_right h0]
  rw [show (84 * s) ^ 2 = 7056 * s ^ 2 by ring, hs] at hsq; norm_num at hsq

/-- **Repair of the cubic radical formula**: for any `s, r : ℂ` with `s ^ 2 = -3` and
`r ^ 3 = 28 + 84 * s`, we have `r ≠ 0` and `r / 6 + 14 / (3 * r) - 1 / 3` is a root of
`vdmondePoly`. -/
theorem repair_vdmonde_minus_third_eq_zero {s r : ℂ} (hs : s ^ 2 = -3)
    (hr : r ^ 3 = 28 + 84 * s) :
    r ≠ 0 ∧ aeval (r / 6 + 14 / (3 * r) - 1 / 3) vdmondePoly = 0 := by
  have hr0 : r ≠ 0 :=
    fun h0 ↦ twentyEight_add_eightyFour_mul_ne_zero hs (by rw [← hr, h0]; norm_num)
  refine ⟨hr0, ?_⟩
  rw [vdmondePoly_def, aeval_vdmondePoly_iff]
  let u : ℂ := r / 6; let v : ℂ := 14 / (3 * r)
  have huv : u * v = 7 / 9 := by dsimp only [u, v]; field_simp; ring
  have hu3 : u ^ 3 = (7 + 21 * s) / 54 := by dsimp only [u]; rw [div_pow, hr]; ring
  have hv3 : v ^ 3 = (7 - 21 * s) / 54 := by
    apply mul_right_cancel₀ (twentyEight_add_eightyFour_mul_ne_zero hs)
    rw [show (7 - 21 * s) / 54 * (28 + 84 * s) = (196 - 1764 * s ^ 2) / 54 by ring, hs, ← hr]
    dsimp only [v]; field_simp; norm_num
  have hid : (u + v - 1 / 3) ^ 3 + (u + v - 1 / 3) ^ 2 - 2 * (u + v - 1 / 3) - 1 =
      (u ^ 3 + v ^ 3 - 7 / 27) + (3 * (u * v) - 7 / 3) * (u + v) := by ring
  change (u + v - 1 / 3) ^ 3 + (u + v - 1 / 3) ^ 2 - 2 * (u + v - 1 / 3) - 1 = 0
  rw [hid, hu3, hv3, huv]; ring

/-- **Erratum witness for the cubic radical formula**: for any `s, r : ℂ` with `s ^ 2 = -3` and
`r ^ 3 = 28 + 84 * s`, we have `r ≠ 0` and `r / 6 + 14 / (3 * r) + 1 / 3` is NOT a root of
`vdmondePoly`. -/
theorem erratum_vdmonde_plus_third_ne_zero {s r : ℂ} (hs : s ^ 2 = -3)
    (hr : r ^ 3 = 28 + 84 * s) :
    r ≠ 0 ∧ aeval (r / 6 + 14 / (3 * r) + 1 / 3) vdmondePoly ≠ 0 := by
  obtain ⟨hr0, hminus⟩ := repair_vdmonde_minus_third_eq_zero hs hr
  refine ⟨hr0, fun hplus ↦ ?_⟩
  let x : ℂ := r / 6 + 14 / (3 * r) - 1 / 3
  rw [show r / 6 + 14 / (3 * r) + 1 / 3 = x + 2 / 3 from by dsimp only [x]; ring,
    vdmondePoly_def, aeval_vdmondePoly_iff] at hplus
  rw [vdmondePoly_def, aeval_vdmondePoly_iff] at hminus
  have hconst : (-196173 : ℂ) = 0 := by
    calc (-196173 : ℂ) = (10404 - (2754 * x + 1269) * (3 * x - 1)) * (27 / 2 *
            (((x + 2 / 3) ^ 3 + (x + 2 / 3) ^ 2 - 2 * (x + 2 / 3) - 1) -
              (x ^ 3 + x ^ 2 - 2 * x - 1))) +
          (2754 * x + 1269) * 81 * (x ^ 3 + x ^ 2 - 2 * x - 1) := by ring
      _ = 0 := by rw [hplus, hminus]; norm_num
  norm_num at hconst

/-- Existence of a square root `s` of `-3` and three pairwise distinct cube roots `r₁, r₂, r₃` of
`28 + 84 * s` in `ℂ`. -/
theorem exists_vdmonde_radical_parameters :
    ∃ s r₁ r₂ r₃ : ℂ,
      s ^ 2 = -3 ∧ r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      r₁ ^ 3 = 28 + 84 * s ∧ r₂ ^ 3 = 28 + 84 * s ∧ r₃ ^ 3 = 28 + 84 * s := by
  let s : ℂ := Complex.I * (Real.sqrt 3 : ℂ)
  have hs : s ^ 2 = -3 := by
    dsimp only [s]; rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (X ^ 3 - C (28 + 84 * s))
    (by rw [degree_X_pow_sub_C (by norm_num)]; decide)
  have hr₁' : r₁ ^ 3 = 28 + 84 * s := by simpa [sub_eq_zero] using hr₁
  have hr₁_ne : r₁ ≠ 0 :=
    fun h0 ↦ twentyEight_add_eightyFour_mul_ne_zero hs (by rw [← hr₁', h0]; norm_num)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hω_inj : ∀ {i j : ℕ}, i < 3 → j < 3 → i ≠ j → ω ^ i * r₁ ≠ ω ^ j * r₁ :=
    fun hi hj hij heq ↦ hij (hω.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) (mul_right_cancel₀ hr₁_ne heq))
  refine ⟨s, r₁, ω * r₁, ω ^ 2 * r₁, hs,
    fun h ↦ hω_inj (by decide) (by decide) (by decide : 0 ≠ 1) (by simpa using h),
    fun h ↦ hω_inj (by decide) (by decide) (by decide : 0 ≠ 2) (by simpa using h),
    fun h ↦ hω_inj (by decide) (by decide) (by decide : 1 ≠ 2) (by simpa using h),
    hr₁', by rw [mul_pow, hω.pow_eq_one, one_mul, hr₁'],
    by rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hω.pow_eq_one, one_pow, one_mul, hr₁']⟩

/-- **Exhaustion of all three roots by the repaired cubic radical formula**: for any
`s, r₁, r₂, r₃` with `s ^ 2 = -3` and pairwise distinct `r_i ^ 3 = 28 + 84 * s`, the three values
`r_i / 6 + 14 / (3 * r_i) - 1 / 3` are pairwise distinct roots of `vdmondePoly` exhausting
`vdmondePoly.rootSet ℂ`. -/
theorem repair_vdmonde_three_distinct_roots {s r₁ r₂ r₃ : ℂ} (hs : s ^ 2 = -3)
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hr₁ : r₁ ^ 3 = 28 + 84 * s) (hr₂ : r₂ ^ 3 = 28 + 84 * s) (hr₃ : r₃ ^ 3 = 28 + 84 * s) :
    let x₁ : ℂ := r₁ / 6 + 14 / (3 * r₁) - 1 / 3
    let x₂ : ℂ := r₂ / 6 + 14 / (3 * r₂) - 1 / 3
    let x₃ : ℂ := r₃ / 6 + 14 / (3 * r₃) - 1 / 3
    r₁ ≠ 0 ∧ r₂ ≠ 0 ∧ r₃ ≠ 0 ∧
    x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
    aeval x₁ vdmondePoly = 0 ∧ aeval x₂ vdmondePoly = 0 ∧ aeval x₃ vdmondePoly = 0 ∧
    {z : ℂ | aeval z vdmondePoly = 0} = {x₁, x₂, x₃} ∧
    vdmondePoly.rootSet ℂ = {x₁, x₂, x₃} := by
  intro x₁ x₂ x₃
  obtain ⟨hr₁0, hx₁⟩ := repair_vdmonde_minus_third_eq_zero hs hr₁
  obtain ⟨hr₂0, hx₂⟩ := repair_vdmonde_minus_third_eq_zero hs hr₂
  obtain ⟨hr₃0, hx₃⟩ := repair_vdmonde_minus_third_eq_zero hs hr₃
  have hpair_ne : ∀ {u v : ℂ}, u ≠ 0 → v ≠ 0 → u ≠ v → u ^ 3 = 28 + 84 * s →
      v ^ 3 = 28 + 84 * s → u / 6 + 14 / (3 * u) - 1 / 3 ≠ v / 6 + 14 / (3 * v) - 1 / 3 :=
      fun {u v} hu0 hv0 huv hu3 hv3 heq ↦ by
    have hprod : (u - v) * (u * v - 28) = 0 := by
      rw [show (u - v) * (u * v - 28) = 6 * u * v * ((u / 6 + 14 / (3 * u) - 1 / 3) -
        (v / 6 + 14 / (3 * v) - 1 / 3)) by field_simp; ring, sub_eq_zero.mpr heq, mul_zero]
    have huv28 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr huv))
    have hsq : 4704 * s = 42336 := by
      calc 4704 * s = (28 + 84 * s) ^ 2 - 784 - 7056 * s ^ 2 := by ring
        _ = (u * v) ^ 3 + 20384 := by
            rw [show (28 + 84 * s) ^ 2 = u ^ 3 * v ^ 3 by rw [hu3, hv3]; ring, hs]; ring
        _ = 42336 := by rw [huv28]; norm_num
    have hs9 : s = 9 := mul_left_cancel₀ (by norm_num) (hsq.trans (by norm_num))
    rw [hs9] at hs; norm_num at hs
  have hx12 := hpair_ne hr₁0 hr₂0 h12 hr₁ hr₂; have hx13 := hpair_ne hr₁0 hr₃0 h13 hr₁ hr₃
  have hx23 := hpair_ne hr₂0 hr₃0 h23 hr₂ hr₃
  have hset := vdmonde_rootSet_eq_of_three hx12 hx13 hx23 hx₁ hx₂ hx₃
  have hrootSet : vdmondePoly.rootSet ℂ = {x₁, x₂, x₃} := by
    rw [← hset]; ext z; rw [mem_rootSet', Set.mem_ofPred_eq,
      and_iff_right (Polynomial.map_ne_zero vdmondePoly_ne_zero)]
  exact ⟨hr₁0, hr₂0, hr₃0, hx12, hx13, hx23, hx₁, hx₂, hx₃, hset, hrootSet⟩

end Papers.arxiv_2406_14221
