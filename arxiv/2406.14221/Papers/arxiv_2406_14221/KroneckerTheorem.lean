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

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2406_14221.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Papers.arxiv_2406_14221.ConjInvariantChain
import Papers.arxiv_2406_14221.FieldExtensions
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Kronecker's Theorem via Elementary Radical Chains, Weber's Argument, and Discriminant Signs

This module formalizes Section 3 (Theorem 14 and Remark 15), Section 1 (Theorem 1), and the
structural parts of Section 4 (Weber's real-radical case, Proposition 18, and the discriminant
sign remark modulo 4) of Juliusz Brzeziński and Jan Stevens, *On unsolvable equations of prime
degree* (`arXiv:2406.14221`), under standard Lean axioms.

## Main declarations

- `complexRoots_card_eq_natDegree_of_separable`, `complexRoots_card_eq_natDegree_of_irreducible`:
  the number of distinct complex roots of a separable (or irreducible) polynomial over `K ⊆ ℂ`
  equals its degree.
- `thmOurKronecker`: Section 3's elementary Case I / Case II proof of Kronecker's Theorem over
  conjugation-invariant subfields of `ℂ` for polynomials with real coefficients.
- `kronecker_theorem`, `kronecker_theorem_subfieldReal`,
  `kronecker_theorem_subfieldReal_all_real`: Section 1's statement of Kronecker's Theorem over
  subfields of `ℝ`.
- `intermediateField_root_eq_of_isCyclic_normal`, `kronecker_case_unified_cyclic`: cyclic-Galois
  subgroup uniqueness lemma and unified deduction of Kronecker's Theorem.
- `weber_step_real_radical`, `weber_radNorm_dichotomy`: Weber's real-radical argument (`α ∈ ℝ`)
  and the dichotomy characterizing one vs. all real roots via `radNorm q a ∈ K`.
- `discr_sign_of_hasRealCoeffs`, `discr_sign_of_subfieldReal`, `kronecker_discr_mod_four`:
  discriminant sign criterion via complex-conjugation involution on roots and its `p % 4`
  consequence for solvable odd-prime-degree equations.

## Source correspondence

- `Kronecker-Weber-final.tex` (`arXiv:2406.14221`):
  - Section 1 (`lines 215–220`, Theorem 1): `kronecker_theorem`,
    `kronecker_theorem_subfieldReal`.
  - Section 3 (`lines 726–837`, Theorem 14, `\label{thmOurKronecker}`): `thmOurKronecker`.
  - Section 3 (`lines 839–859`, Remark 15, `\label{remCyclicUnique}`):
    `intermediateField_root_eq_of_isCyclic_normal`, `kronecker_case_unified_cyclic`.
  - Section 4 (`lines 882–904`): `weber_step_real_radical`.
  - Section 4 (`lines 1050–1070`, Proposition 18, repaired with `hq : q.Prime`):
    `weber_radNorm_dichotomy`.
  - Section 4 (`lines 1072–1077`): `discr_sign_of_hasRealCoeffs`,
    `discr_sign_of_subfieldReal`, `kronecker_discr_mod_four`.

## Formalization notes

- Proposition 18 (`lines 1050–1070`) omits the standing prime hypothesis `q.Prime` on the radical
  exponent `q` from Section 3; `weber_radNorm_dichotomy` includes `hq : q.Prime`.
-/

public section

open Polynomial IntermediateField
open scoped ComplexConjugate

namespace Papers.arxiv_2406_14221

/-! ### Auxiliary Polynomial, Subfield, and Root-Counting Helpers -/

private def subfieldMapEquivReal {K : Subfield ℝ} :
    K ≃+* (K.map Complex.ofRealHom) where
  toFun x := ⟨(x : ℝ), ⟨x, x.2, rfl⟩⟩
  invFun z := ⟨z.1.re, by
    obtain ⟨x, hx, hxz⟩ := z.2
    have hre : z.1.re = x := by rw [← hxz]; exact Complex.ofReal_re x
    rwa [hre]⟩
  left_inv x := Subtype.ext (Complex.ofReal_re (x : ℝ))
  right_inv z := Subtype.ext (by
    obtain ⟨x, _, hxz⟩ := z.2
    have hre : z.1.re = x := by rw [← hxz]; exact Complex.ofReal_re x
    change ((z.1.re : ℝ) : ℂ) = z.1
    rw [hre]; exact hxz)
  map_mul' _ _ := Subtype.ext (Complex.ofReal_mul _ _)
  map_add' _ _ := Subtype.ext (Complex.ofReal_add _ _)

private def subfieldEquivOfEq {A B : Subfield ℂ} (h : A = B) : A ≃+* B where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private def intermediateFieldToSubfieldEquiv {K : Subfield ℂ}
    (L : IntermediateField K ℂ) : L ≃+* L.toSubfield where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private lemma irreducible_map_ringEquiv {A B : Type*} [Field A] [Field B] (e : A ≃+* B)
    {g : A[X]} : Irreducible (g.map e.toRingHom) ↔ Irreducible g :=
  MulEquiv.irreducible_iff (Polynomial.mapEquiv e)

private lemma polynomial_map_congr {A B : Type*} [CommRing A] [CommRing B] {φ₁ φ₂ : A →+* B}
    (h : ∀ x, φ₁ x = φ₂ x) (p : A[X]) : p.map φ₁ = p.map φ₂ := by
  rw [RingHom.ext h]

private lemma polynomial_map_eq_map_map {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* C) (ψ : A →+* B) (χ : B →+* C) (h : ∀ x, φ x = χ (ψ x)) (p : A[X]) :
    p.map φ = (p.map ψ).map χ := by
  rw [Polynomial.map_map, show φ = χ.comp ψ from RingHom.ext h]

private lemma aeval_mk_eq_zero {K : Subfield ℂ} {L : IntermediateField K ℂ} {z : ℂ}
    (hz_mem : z ∈ L) {f : K[X]} (hz : aeval z f = 0) : aeval (⟨z, hz_mem⟩ : L) f = 0 :=
  L.val.injective ((Polynomial.aeval_algHom_apply L.val (⟨z, hz_mem⟩ : L) f).symm.trans
    (hz.trans (map_zero L.val).symm))

private lemma aeval_val_eq_zero {K : Subfield ℂ} {L : IntermediateField K ℂ} {x : L}
    {f : K[X]} (hx : aeval x f = 0) : aeval (x : ℂ) f = 0 :=
  (Polynomial.aeval_algHom_apply L.val x f).trans (by rw [hx, map_zero])

private lemma complexRoots_map_inclusion {K L : Subfield ℂ} (hKL : K ≤ L) (f : K[X]) :
    complexRoots (f.map (Subfield.inclusion hKL)) = complexRoots f := by
  simp only [complexRoots_def, Polynomial.map_map]; rfl

private lemma realRoots_map_inclusion {K L : Subfield ℂ} (hKL : K ≤ L) (f : K[X]) :
    realRoots (f.map (Subfield.inclusion hKL)) = realRoots f := by
  simp only [realRoots_def, complexRoots_map_inclusion]

private lemma hasRealCoeffs_map_inclusion {K L : Subfield ℂ} (hKL : K ≤ L) {f : K[X]}
    (hf : HasRealCoeffs f) : HasRealCoeffs (f.map (Subfield.inclusion hKL)) :=
  hasRealCoeffs_iff.mpr fun n ↦ by
    rw [coeff_map]
    exact hasRealCoeffs_iff.mp hf n

private lemma not_irreducible_map_of_not_irreducible {A B : Type*} [Field A] [Field B]
    (φ : A →+* B) {g : A[X]} (hg : ¬ Irreducible g) (hdeg : 0 < g.natDegree) :
    ¬ Irreducible (g.map φ) := by
  have hg0 : g ≠ 0 := ne_zero_of_natDegree_gt hdeg
  have hnu : ¬ IsUnit g := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  rw [irreducible_iff] at hg; push Not at hg
  obtain ⟨u, v, huv, hu, hv⟩ := hg hnu
  have hpos_of : ∀ {p : A[X]}, p ≠ 0 → ¬ IsUnit p → 0 < p.natDegree := fun {p} hp0 hpu ↦ by
    by_contra h0
    have hdeg0 : p.natDegree = 0 := by omega
    have hc : p.coeff 0 ≠ 0 := by
      have h := leadingCoeff_ne_zero.mpr hp0; rwa [leadingCoeff, hdeg0] at h
    exact hpu (Polynomial.isUnit_iff.mpr
      ⟨p.coeff 0, isUnit_iff_ne_zero.mpr hc, (eq_C_of_natDegree_eq_zero hdeg0).symm⟩)
  have hu_pos := hpos_of (fun h ↦ hg0 (by rw [huv, h, zero_mul])) hu
  have hv_pos := hpos_of (fun h ↦ hg0 (by rw [huv, h, mul_zero])) hv
  intro hmap
  rcases hmap.isUnit_or_isUnit (by rw [huv, Polynomial.map_mul]) with h1 | h2
  · have := Polynomial.natDegree_eq_zero_of_isUnit h1
    rw [natDegree_map_eq_of_injective φ.injective] at this; omega
  · have := Polynomial.natDegree_eq_zero_of_isUnit h2
    rw [natDegree_map_eq_of_injective φ.injective] at this; omega

private lemma mem_intermediateField_of_splits {K : Subfield ℂ} (L : IntermediateField K ℂ)
    {f : K[X]} (hf : f ≠ 0) (hsplits : (f.map (algebraMap K L)).Splits) {z : ℂ}
    (hz : aeval z f = 0) : z ∈ L := by
  let F : L[X] := f.map (algebraMap K L)
  have hF0 : F ≠ 0 := Polynomial.map_ne_zero hf
  have hprod : F = C F.leadingCoeff * (Multiset.map (fun x ↦ X - C x) F.roots).prod :=
    hsplits.eq_prod_roots
  have hmap_eq : F.map (Subfield.subtype L.toSubfield) = f.map (Subfield.subtype K) :=
    (Polynomial.map_map _ _ _).trans (polynomial_map_congr (fun _ ↦ rfl) f)
  have heval : eval z (f.map (Subfield.subtype K)) = 0 := by
    rwa [aeval_def, eval₂_eq_eval_map] at hz
  rw [← hmap_eq, hprod, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
    eval_mul, eval_C, eval_multiset_prod, mul_eq_zero] at heval
  rcases heval with hlc | hmem
  · exact absurd ((Subfield.subtype L.toSubfield).injective (by simpa using hlc))
      (leadingCoeff_ne_zero.mpr hF0)
  · rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hmem
    obtain ⟨q, hq, hqz⟩ := hmem
    rw [Multiset.mem_map] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    rw [Multiset.mem_map] at hr
    obtain ⟨w, -, rfl⟩ := hr
    simp only [Polynomial.map_sub, map_X, Polynomial.map_C, eval_sub, eval_X, eval_C,
      sub_eq_zero] at hqz
    exact hqz ▸ w.2

private lemma isAlgebraic_of_pow_mem {K : Subfield ℂ} {q : ℕ} (hq : q ≠ 0) {α : ℂ}
    (hα : α ^ q ∈ K) : IsAlgebraic K α := by
  refine ⟨X ^ q - C (⟨α ^ q, hα⟩ : K), fun h0 ↦ ?_, ?_⟩
  · have hdeg := congr_arg natDegree h0
    rw [natDegree_X_pow_sub_C, natDegree_zero] at hdeg; exact hq hdeg
  · simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]; rfl

private lemma adjoin_simple_self_top {K : Subfield ℂ} {M : IntermediateField K ℂ} {x : ℂ}
    (hx : x ∈ M) (hM : K⟮x⟯ = M) :
    IntermediateField.adjoin K ({(⟨x, hx⟩ : M)} : Set M) = ⊤ := by
  rw [eq_top_iff]; intro y _
  let S : IntermediateField K ℂ :=
    (IntermediateField.adjoin K ({(⟨x, hx⟩ : M)} : Set M)).map M.val
  have hle : M ≤ S := by
    rw [← hM]; exact adjoin_simple_le_iff.mpr ⟨⟨x, hx⟩, mem_adjoin_simple_self K _, rfl⟩
  obtain ⟨w, hw, hwy⟩ := hle y.2
  exact Subtype.ext hwy ▸ hw

private lemma coeff_im_eq_zero_of_unique_repr_real {K : Subfield ℂ} (hK : IsConjInvariant K)
    {x y : ℂ} (hy : IsAlgebraic K y) (hx_im : x.im = 0) (hy_im : y.im = 0)
    (hx_mem : x ∈ K⟮y⟯) {c : Fin (minpoly K y).natDegree → K}
    (hc : (⟨x, hx_mem⟩ : K⟮y⟯) = ∑ j : Fin (minpoly K y).natDegree,
      c j • (⟨y, mem_adjoin_simple_self K y⟩ : K⟮y⟯) ^ (j : ℕ)) :
    ∀ j, ((c j : K) : ℂ).im = 0 := by
  let cBar : Fin (minpoly K y).natDegree → K := fun j ↦ conjRingEquiv hK (c j)
  have hcoe_sum : ∀ b : Fin (minpoly K y).natDegree → K,
      ((∑ j : Fin (minpoly K y).natDegree,
        b j • (⟨y, mem_adjoin_simple_self K y⟩ : K⟮y⟯) ^ (j : ℕ) : K⟮y⟯) : ℂ) =
      ∑ j : Fin (minpoly K y).natDegree, (b j : ℂ) * y ^ (j : ℕ) := fun b ↦ by
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.smul_def, IntermediateField.coe_mul, IntermediateField.coe_pow]
    rfl
  have hx_eq : x = ∑ j : Fin (minpoly K y).natDegree, (c j : ℂ) * y ^ (j : ℕ) :=
    (congr_arg Subtype.val hc).trans (hcoe_sum c)
  have hx_bar : x = ∑ j : Fin (minpoly K y).natDegree, (cBar j : ℂ) * y ^ (j : ℕ) := by
    have hstar_x : (starRingEnd ℂ) x = x := Complex.conj_eq_iff_im.mpr hx_im
    have hstar_y : (starRingEnd ℂ) y = y := Complex.conj_eq_iff_im.mpr hy_im
    calc x = (starRingEnd ℂ) x := hstar_x.symm
      _ = ∑ j, (starRingEnd ℂ) ((c j : ℂ) * y ^ (j : ℕ)) := by rw [hx_eq, map_sum]
      _ = ∑ j, (cBar j : ℂ) * y ^ (j : ℕ) := Finset.sum_congr rfl fun j _ ↦ by
        rw [map_mul, map_pow, hstar_y, starRingEnd_apply, ← coe_conjRingEquiv_apply hK]
  have hc_bar : (⟨x, hx_mem⟩ : K⟮y⟯) = ∑ j : Fin (minpoly K y).natDegree,
      cBar j • (⟨y, mem_adjoin_simple_self K y⟩ : K⟮y⟯) ^ (j : ℕ) :=
    Subtype.ext (hx_bar.trans (hcoe_sum cBar).symm)
  have huniq := (simple_extension_unique_repr hy ⟨x, hx_mem⟩).unique hc hc_bar
  intro j
  have hstar : star (c j : ℂ) = (c j : ℂ) :=
    (coe_conjRingEquiv_apply hK (c j)).symm.trans (congr_arg Subtype.val (congr_fun huniq j).symm)
  exact Complex.conj_eq_iff_im.mp hstar

/-- Number of complex roots of a separable polynomial over `K : Subfield ℂ` equals its degree. -/
theorem complexRoots_card_eq_natDegree_of_separable {K : Subfield ℂ} {f : K[X]}
    (hsep : f.Separable) :
    (complexRoots f).card = f.natDegree := by
  let fC : ℂ[X] := f.map (Subfield.subtype K)
  have hnodup : fC.roots.Nodup := nodup_roots hsep.map
  have hcard : fC.roots.card = fC.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits fC)
  rw [complexRoots_def, Multiset.toFinset_card_of_nodup hnodup, hcard]
  exact natDegree_map_eq_of_injective (Subfield.subtype K).injective f

/-- Number of complex roots of an irreducible polynomial over `K : Subfield ℂ` equals its
degree. -/
theorem complexRoots_card_eq_natDegree_of_irreducible {K : Subfield ℂ} {f : K[X]}
    (hf : Irreducible f) :
    (complexRoots f).card = f.natDegree :=
  complexRoots_card_eq_natDegree_of_separable hf.separable

/-! ### Shared Cores for Cyclic Prime-Degree Extensions and `radNorm` -/

private lemma all_roots_real_of_normal_prime_finrank {K : Subfield ℂ} (hK : IsConjInvariant K)
    (M : IntermediateField K ℂ) [Normal K M] [FiniteDimensional K M] {f : K[X]}
    (hf : Irreducible f) (hp : f.natDegree.Prime) (hfin : Module.finrank K M = f.natDegree)
    (hsplits : (f.map (algebraMap K M)).Splits) (h2 : 1 < (realRoots f).card) :
    (realRoots f).card = (complexRoots f).card := by
  obtain ⟨β₁, hβ₁, β₂, hβ₂, hβ₁₂⟩ := Finset.one_lt_card.mp h2
  obtain ⟨hβ₁_root, hβ₁_im⟩ := (mem_realRoots_iff hf.ne_zero).mp hβ₁
  obtain ⟨hβ₂_root, hβ₂_im⟩ := (mem_realRoots_iff hf.ne_zero).mp hβ₂
  have hβ₁_mem : β₁ ∈ M := mem_intermediateField_of_splits M hf.ne_zero hsplits hβ₁_root
  have hβ₂_mem : β₂ ∈ M := mem_intermediateField_of_splits M hf.ne_zero hsplits hβ₂_root
  let β₁' : M := ⟨β₁, hβ₁_mem⟩
  let β₂' : M := ⟨β₂, hβ₂_mem⟩
  have hβ₁'_root : aeval β₁' f = 0 := aeval_mk_eq_zero hβ₁_mem hβ₁_root
  have hβ₂'_root : aeval β₂' f = 0 := aeval_mk_eq_zero hβ₂_mem hβ₂_root
  have _ : IsGalois K M := {}
  have _ : Fintype (M ≃ₐ[K] M) := Fintype.ofFinite _
  have hcard_gal : Nat.card (M ≃ₐ[K] M) = f.natDegree := by
    rw [IsGalois.card_aut_eq_finrank K M, hfin]
  obtain ⟨σ, hσ⟩ := normal_exists_algEquiv_of_root hf hβ₁'_root hβ₂'_root
  have hσ_ne1 : σ ≠ 1 := fun h1 ↦ by
    rw [h1, AlgEquiv.one_apply] at hσ; exact hβ₁₂ (congr_arg Subtype.val hσ)
  have hσ_pow : σ ^ f.natDegree = 1 := by
    rw [← hcard_gal, Nat.card_eq_fintype_card]; exact pow_card_eq_one
  have _ : Fact f.natDegree.Prime := ⟨hp⟩
  have hord : orderOf σ = f.natDegree := orderOf_eq_prime hσ_pow hσ_ne1
  have hzpowers_top : Subgroup.zpowers σ = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard_gal])
  have hβ₁_alg : IsAlgebraic K β₁ := ⟨f, hf.ne_zero, hβ₁_root⟩
  have hmin_deg : (minpoly K β₁).natDegree = f.natDegree := by
    rw [← minpoly.eq_of_irreducible hf hβ₁_root, natDegree_mul_C]
    exact inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero)
  have hKβ₁_eq_M : K⟮β₁⟯ = M := by
    refine IntermediateField.eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr hβ₁_mem) ?_
    rw [simple_extension_finrank hβ₁_alg, hmin_deg, hfin]
  have hβ₂_in_Kβ₁ : β₂ ∈ K⟮β₁⟯ := hKβ₁_eq_M ▸ hβ₂_mem
  obtain ⟨c, hc, -⟩ := simple_extension_unique_repr hβ₁_alg ⟨β₂, hβ₂_in_Kβ₁⟩
  have hc_im := coeff_im_eq_zero_of_unique_repr_real hK hβ₁_alg hβ₂_im hβ₁_im hβ₂_in_Kβ₁ hc
  have hσ_eq : σ β₁' = ∑ j : Fin (minpoly K β₁).natDegree, c j • β₁' ^ (j : ℕ) := by
    rw [hσ]; apply Subtype.ext
    have hv := congr_arg Subtype.val hc
    rw [IntermediateField.coe_sum] at hv ⊢
    refine hv.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Algebra.smul_def, Algebra.smul_def, IntermediateField.coe_mul, IntermediateField.coe_mul,
      IntermediateField.coe_pow, IntermediateField.coe_pow]
    rfl
  have hpow_im : ∀ k : ℕ, (((σ ^ k) β₁' : M) : ℂ).im = 0 := by
    intro k; induction k with
    | zero => simpa [β₁'] using hβ₁_im
    | succ k ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hσ_eq, map_sum]
      have hsum : (∑ j : Fin (minpoly K β₁).natDegree, (σ ^ k) (c j • β₁' ^ (j : ℕ))) =
          ∑ j : Fin (minpoly K β₁).natDegree, c j • ((σ ^ k) β₁') ^ (j : ℕ) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes, map_pow]
      rw [hsum]
      refine Complex.conj_eq_iff_im.mp (by
        rw [IntermediateField.coe_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.coe_mul, IntermediateField.coe_pow,
          map_mul, map_pow, show (algebraMap K M (c j) : ℂ) = (c j : ℂ) from rfl,
          Complex.conj_eq_iff_im.mpr (hc_im j), Complex.conj_eq_iff_im.mpr ih])
  rw [realRoots_card_eq_iff_forall_im_eq_zero hf.ne_zero]
  intro z hz
  have hz_mem := mem_intermediateField_of_splits M hf.ne_zero hsplits hz
  obtain ⟨τ, hτ⟩ := normal_exists_algEquiv_of_root hf hβ₁'_root (aeval_mk_eq_zero hz_mem hz)
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hzpowers_top ▸ Subgroup.mem_top τ)
  have hmod : σ ^ m = σ ^ ((m % (f.natDegree : ℤ)).toNat) := by
    have hdiv := Int.mul_ediv_add_emod m (f.natDegree : ℤ)
    have hnn : 0 ≤ m % (f.natDegree : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hp.ne_zero)
    conv_lhs => rw [← hdiv, zpow_add, zpow_mul, zpow_natCast, hσ_pow, one_zpow, one_mul,
      ← Int.toNat_of_nonneg hnn, zpow_natCast]
  have hzm : z = (((σ ^ ((m % (f.natDegree : ℤ)).toNat)) β₁' : M) : ℂ) := by
    have hv := congr_arg Subtype.val hτ; rw [hmod] at hv; exact hv.symm
  exact hzm ▸ hpow_im _

private lemma all_roots_real_of_radNorm_mem {K : Subfield ℂ} (hK : IsConjInvariant K)
    {f : K[X]} (hf : Irreducible f) (hp : f.natDegree.Prime) (hodd : Odd f.natDegree)
    (hreal : HasRealCoeffs f) {q : ℕ} (hq_ne : q ≠ 0) {a : K} (ha : a ≠ 0) {α : ℂ}
    (hα : α ^ q = (a : ℂ)) [Normal K K⟮α⟯]
    (hred : ¬ Irreducible (f.map (algebraMap K K⟮α⟯)))
    (hρ : (radNorm q a : ℂ) ∈ K) :
    (realRoots f).card = (complexRoots f).card := by
  have hsplits := normal_splits_of_irreducible_prime_degree_not_irreducible hp hf hred
  obtain ⟨β₁, hβ₁⟩ := realRoots_nonempty_of_hasRealCoeffs_odd hreal hodd
  obtain ⟨hβ₁_root, hβ₁_im⟩ := (mem_realRoots_iff hf.ne_zero).mp hβ₁
  have hβ₁_mem : β₁ ∈ K⟮α⟯ := mem_intermediateField_of_splits K⟮α⟯ hf.ne_zero hsplits hβ₁_root
  let β₁' : K⟮α⟯ := ⟨β₁, hβ₁_mem⟩
  let α' : K⟮α⟯ := ⟨α, mem_adjoin_simple_self K α⟩
  have hα_alg : IsAlgebraic K α := isAlgebraic_of_pow_mem hq_ne (hα ▸ a.2)
  obtain ⟨c, hc, -⟩ := simple_extension_unique_repr hα_alg β₁'
  let ψ : K[X] := ∑ j : Fin (minpoly K α).natDegree, C (c j) * X ^ (j : ℕ)
  let ψBar : K[X] := ψ.map (conjRingEquiv hK).toRingHom
  let ρ : K := ⟨(radNorm q a : ℂ), hρ⟩
  have hβ₁'_eq : β₁' = aeval α' ψ := by
    rw [hc]; simp only [ψ, map_sum, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]; rfl
  have hstar_eval : ∀ w : ℂ, star (aeval w ψ) = aeval (star w) ψBar := fun w ↦ by
    change (starRingEnd ℂ) (eval₂ (Subfield.subtype K) w ψ) =
      eval₂ (Subfield.subtype K) ((starRingEnd ℂ) w) (ψ.map (conjRingEquiv hK).toRingHom)
    rw [Polynomial.hom_eval₂, eval₂_map]
    congr 1; ext x; simp [coe_conjRingEquiv_apply]
  have hβ₁_eq_bar : aeval α' ψ = aeval (algebraMap K K⟮α⟯ ρ / α') ψBar := by
    apply Subtype.ext
    have hcoe₁ : ((aeval α' ψ : K⟮α⟯) : ℂ) = aeval α ψ :=
      (Polynomial.aeval_algHom_apply K⟮α⟯.val α' ψ).symm
    have hcoe₂ : ((aeval (algebraMap K K⟮α⟯ ρ / α') ψBar : K⟮α⟯) : ℂ) =
        aeval ((ρ : ℂ) / α) ψBar :=
      (Polynomial.aeval_algHom_apply K⟮α⟯.val (algebraMap K K⟮α⟯ ρ / α') ψBar).symm
    have hβ₁_eq : β₁ = aeval α ψ := by rw [← hcoe₁, ← hβ₁'_eq]
    rw [hcoe₁, hcoe₂, ← hβ₁_eq, ← (star_eq_radNorm_div hq_ne ha hα).2, ← hstar_eval α, ← hβ₁_eq]
    exact (Complex.conj_eq_iff_im.mpr hβ₁_im).symm
  have hβ₁'_root : aeval β₁' f = 0 := aeval_mk_eq_zero hβ₁_mem hβ₁_root
  rw [realRoots_card_eq_iff_forall_im_eq_zero hf.ne_zero]
  intro z hz
  have hz_mem := mem_intermediateField_of_splits K⟮α⟯ hf.ne_zero hsplits hz
  let z' : K⟮α⟯ := ⟨z, hz_mem⟩
  obtain ⟨σ, hσ⟩ := normal_exists_algEquiv_of_root hf hβ₁'_root (aeval_mk_eq_zero hz_mem hz)
  have hσ_α_pow : (σ α' : ℂ) ^ q = (a : ℂ) := by
    have h1 : (σ α') ^ q = algebraMap K K⟮α⟯ a := by
      rw [← map_pow, show α' ^ q = algebraMap K K⟮α⟯ a from Subtype.ext hα, AlgEquiv.commutes]
    have hv := congr_arg Subtype.val h1
    rw [SubmonoidClass.coe_pow] at hv
    exact hv
  have hσ' : σ β₁' = z' := hσ
  have hz_eval₁ : z = aeval (σ α' : ℂ) ψ := by
    have h1 : z' = aeval (σ α') ψ := by
      rw [← hσ', hβ₁'_eq]
      exact (Polynomial.aeval_algHom_apply σ α' ψ).symm
    exact (congr_arg Subtype.val h1).trans
      (Polynomial.aeval_algHom_apply K⟮α⟯.val (σ α') ψ).symm
  have hz_eval₂ : z = aeval ((ρ : ℂ) / (σ α' : ℂ)) ψBar := by
    have h1 : z' = aeval (algebraMap K K⟮α⟯ ρ / σ α') ψBar := by
      calc z' = σ (aeval α' ψ) := by rw [← hσ', hβ₁'_eq]
        _ = σ (aeval (algebraMap K K⟮α⟯ ρ / α') ψBar) := by rw [hβ₁_eq_bar]
        _ = aeval (σ (algebraMap K K⟮α⟯ ρ / α')) ψBar :=
          (Polynomial.aeval_algHom_apply σ.toAlgHom _ ψBar).symm
        _ = aeval (algebraMap K K⟮α⟯ ρ / σ α') ψBar := by rw [map_div₀, AlgEquiv.commutes]
    exact (congr_arg Subtype.val h1).trans
      (Polynomial.aeval_algHom_apply K⟮α⟯.val (algebraMap K K⟮α⟯ ρ / σ α') ψBar).symm
  have hstar_z : star z = z := by
    calc star z = star (aeval (σ α' : ℂ) ψ) := by rw [hz_eval₁]
      _ = aeval (star (σ α' : ℂ)) ψBar := hstar_eval _
      _ = aeval ((ρ : ℂ) / (σ α' : ℂ)) ψBar := by rw [(star_eq_radNorm_div hq_ne ha hσ_α_pow).2]
      _ = z := hz_eval₂.symm
  exact Complex.conj_eq_iff_im.mp hstar_z

/-! ### Section 3: Proof of Kronecker's Theorem (Theorem 14) -/

/-- **Kronecker's Theorem over conjugation-invariant subfields of `ℂ`**: if `K : Subfield ℂ` is
conjugation invariant and `f : K[X]` is an irreducible polynomial of odd prime degree with real
coefficients that is solvable by radicals, then either `f` has one real root or all complex roots of
`f` are real. -/
theorem thmOurKronecker {K : Subfield ℂ} (hK : IsConjInvariant K) {f : K[X]}
    (hf : Irreducible f) (hp : f.natDegree.Prime) (hodd : Odd f.natDegree)
    (hreal : HasRealCoeffs f) (hsolv : IsPolySolvableByRadicals f) :
    (realRoots f).card = 1 ∨ (realRoots f).card = (complexRoots f).card := by
  have _ : (realRoots f).Nonempty := realRoots_nonempty_of_hasRealCoeffs_odd hreal hodd
  obtain ⟨t, L, M, hM, hroots⟩ :=
    exists_conjInvariant_prime_radical_chain_of_solvable hK hf.ne_zero hsolv
  obtain ⟨i, hM_irr, hM_red⟩ :=
    exists_first_reducible_step_in_chain hM hf hp.one_lt hroots
  rcases isConjInvariantPrimeRadicalChain_iff.mp hM with ⟨-, -, hM_conj, hM_step⟩
  obtain ⟨α, q, hq, hαq, hsucc⟩ := hM_step i
  let K₀ : Subfield ℂ := M i.castSucc
  let K₁ : Subfield ℂ := M i.succ
  have hK₀_conj : IsConjInvariant K₀ := hM_conj i.castSucc
  let f₀ : K₀[X] := f.map (Subfield.inclusion (hM.base_le i.castSucc))
  have hf₀_deg : f₀.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (Subfield.inclusion (hM.base_le i.castSucc)).injective f
  have hp₀ : f₀.natDegree.Prime := hf₀_deg.symm ▸ hp
  have hodd₀ : Odd f₀.natDegree := hf₀_deg.symm ▸ hodd
  have hreal₀ : HasRealCoeffs f₀ := hasRealCoeffs_map_inclusion (hM.base_le i.castSucc) hreal
  have hK₀_le_K₁ : K₀ ≤ K₁ := hM.le_step i
  have hred_K₁ : ¬ Irreducible (f₀.map (Subfield.inclusion hK₀_le_K₁)) := by
    have hmap_eq : f₀.map (Subfield.inclusion hK₀_le_K₁) =
        f.map (Subfield.inclusion (hM.base_le i.succ)) :=
      (Polynomial.map_map _ _ _).trans (polynomial_map_congr (fun _ ↦ rfl) f)
    rwa [hmap_eq]
  have hα_not : α ∉ K₀ := by
    intro hmem
    have hK₁_eq : K₁ = K₀ := by
      change M i.succ = K₀; rw [hsucc]; refine le_antisymm ?_ (fun x hx ↦
        IntermediateField.algebraMap_mem (IntermediateField.adjoin K₀ ({α} : Set ℂ)) ⟨x, hx⟩)
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro x (⟨c, rfl⟩ | hx)
      · exact c.2
      · rw [Set.mem_singleton_iff.mp hx]; exact hmem
    have hmap_eq : f₀.map (Subfield.inclusion hK₀_le_K₁) =
        f₀.map (subfieldEquivOfEq hK₁_eq.symm).toRingHom :=
      polynomial_map_congr (fun _ ↦ rfl) f₀
    exact hred_K₁ (hmap_eq ▸
      (irreducible_map_ringEquiv (subfieldEquivOfEq hK₁_eq.symm)).mpr hM_irr)
  let a : K₀ := ⟨α ^ q, hαq⟩
  have ha : a ≠ 0 := fun h0 ↦
    hα_not ((pow_eq_zero_iff'.mp (congr_arg Subtype.val h0 : α ^ q = 0)).1 ▸ K₀.zero_mem)
  have hα_alg : IsAlgebraic K₀ α := isAlgebraic_of_pow_mem hq.ne_zero hαq
  have _ : FiniteDimensional K₀ K₀⟮α⟯ :=
    IntermediateField.adjoin.finiteDimensional hα_alg.isIntegral
  have hred_K₀α : ¬ Irreducible (f₀.map (algebraMap K₀ K₀⟮α⟯)) := by
    let e : K₁ ≃+* K₀⟮α⟯ :=
      (subfieldEquivOfEq hsucc).trans (intermediateFieldToSubfieldEquiv K₀⟮α⟯).symm
    have hmap_eq := polynomial_map_eq_map_map (algebraMap K₀ K₀⟮α⟯)
      (Subfield.inclusion hK₀_le_K₁) e.toRingHom (fun _ ↦ rfl) f₀
    exact hmap_eq ▸ fun hirr ↦ hred_K₁ ((irreducible_map_ringEquiv e).mp hirr)
  have hp_dvd : f₀.natDegree ∣ Module.finrank K₀ K₀⟮α⟯ := nagell_lemma hp₀ hM_irr hred_K₀α
  by_cases hbin : Irreducible (X ^ q - C a : K₀[X])
  · -- Case I: `X ^ q - C a` is irreducible over `K₀`, so `q = p`.
    have hα_root : aeval α (X ^ q - C a : K₀[X]) = 0 := by
      simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]; rfl
    have hfin_K₀α : Module.finrank K₀ K₀⟮α⟯ = q := by
      rw [simple_extension_finrank hα_alg,
        ← minpoly.eq_of_irreducible_of_monic hbin hα_root (monic_X_pow_sub_C a hq.ne_zero),
        natDegree_X_pow_sub_C]
    have hp_eq_q : f₀.natDegree = q :=
      (hq.eq_one_or_self_of_dvd f₀.natDegree (hfin_K₀α ▸ hp_dvd)).resolve_left hp₀.ne_one
    let ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / f₀.natDegree)
    have hε : IsPrimitiveRoot ε f₀.natDegree := Complex.isPrimitiveRoot_exp _ hp₀.ne_zero
    let K' : Subfield ℂ := K₀⟮ε⟯.toSubfield
    have hK'_conj : IsConjInvariant K' :=
      isConjInvariant_adjoin_rootOfUnity hK₀_conj hp₀.ne_zero hε.pow_eq_one
    have hK₀_le_K' : K₀ ≤ K' := fun x hx ↦ IntermediateField.algebraMap_mem K₀⟮ε⟯ ⟨x, hx⟩
    have hε_alg : IsAlgebraic K₀ ε :=
      (IsIntegral.of_pow hp₀.pos (hε.pow_eq_one ▸ isIntegral_one)).isAlgebraic
    have _ : FiniteDimensional K₀ K₀⟮ε⟯ :=
      IntermediateField.adjoin.finiteDimensional hε_alg.isIntegral
    have hcop : Nat.Coprime f₀.natDegree (Module.finrank K₀ K₀⟮ε⟯) := by
      by_cases hε_mem : ε ∈ K₀
      · have hle : K₀⟮ε⟯ ≤ (⊥ : IntermediateField K₀ ℂ) :=
          adjoin_simple_le_iff.mpr (IntermediateField.mem_bot.mpr ⟨⟨ε, hε_mem⟩, rfl⟩)
        rw [eq_bot_iff.mpr hle, IntermediateField.finrank_bot]
        exact Nat.coprime_one_right _
      · obtain ⟨-, -, hgt, hlt, -⟩ := primitive_root_splitting_galois_cyclic hp₀ hε hε_mem
        refine hp₀.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
        have hle := Nat.le_of_dvd (lt_trans zero_lt_one hgt) hdvd; omega
    let eK' : K₀⟮ε⟯ ≃+* K' := intermediateFieldToSubfieldEquiv K₀⟮ε⟯
    let f' : K'[X] := f₀.map (Subfield.inclusion hK₀_le_K')
    have hf'_irr : Irreducible f' := by
      have hirr_int := irreducible_of_coprime_finrank_prime hp₀ hM_irr hcop
      have hmap_eq := polynomial_map_eq_map_map (Subfield.inclusion hK₀_le_K')
        (algebraMap K₀ K₀⟮ε⟯) eK'.toRingHom (fun _ ↦ rfl) f₀
      dsimp only [f']
      rw [hmap_eq]
      exact (irreducible_map_ringEquiv eK').mpr hirr_int
    have hf'_deg : f'.natDegree = f₀.natDegree :=
      natDegree_map_eq_of_injective (Subfield.inclusion hK₀_le_K').injective f₀
    have hp' : f'.natDegree.Prime := hf'_deg.symm ▸ hp₀
    let a' : K' := ⟨(a : ℂ), hK₀_le_K' a.2⟩
    have ha' : a' ≠ 0 := fun h0 ↦ ha (Subtype.ext (congr_arg Subtype.val h0 : (a : ℂ) = 0))
    have hbin'_irr : Irreducible (X ^ f'.natDegree - C a' : K'[X]) := by
      have hbin_p : Irreducible (X ^ f₀.natDegree - C a : K₀[X]) := hp_eq_q ▸ hbin
      have hbin_deg : (X ^ f₀.natDegree - C a : K₀[X]).natDegree = f₀.natDegree :=
        natDegree_X_pow_sub_C a
      have hcop_bin : Nat.Coprime (X ^ f₀.natDegree - C a : K₀[X]).natDegree
          (Module.finrank K₀ K₀⟮ε⟯) := by rw [hbin_deg]; exact hcop
      have hirr_int := irreducible_of_coprime_finrank hbin_p hcop_bin
      have hmap_eq : (X ^ f'.natDegree - C a' : K'[X]) =
          ((X ^ f₀.natDegree - C a : K₀[X]).map (algebraMap K₀ K₀⟮ε⟯)).map eK'.toRingHom := by
        rw [Polynomial.map_map, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_C, hf'_deg]; rfl
      exact hmap_eq ▸ (irreducible_map_ringEquiv eK').mpr hirr_int
    let ε' : K' := ⟨ε, mem_adjoin_simple_self K₀ ε⟩
    have hε' : IsPrimitiveRoot (ε' : ℂ) f'.natDegree := hf'_deg.symm ▸ hε
    have hα_pow' : α ^ f'.natDegree = (a' : ℂ) := by rw [hf'_deg, hp_eq_q]
    have hK₁_le_K'α : K₁ ≤ K'⟮α⟯.toSubfield := by
      change M i.succ ≤ K'⟮α⟯.toSubfield
      rw [hsucc, IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro x (⟨c, rfl⟩ | hx)
      · exact IntermediateField.algebraMap_mem K'⟮α⟯ ⟨(c : ℂ), hK₀_le_K' c.2⟩
      · rw [Set.mem_singleton_iff.mp hx]; exact mem_adjoin_simple_self K' α
    have hred_K'α : ¬ Irreducible (f'.map (algebraMap K' K'⟮α⟯)) := by
      let eL : K'⟮α⟯.toSubfield ≃+* K'⟮α⟯ := (intermediateFieldToSubfieldEquiv K'⟮α⟯).symm
      have hmap_eq : f'.map (algebraMap K' K'⟮α⟯) =
          ((f₀.map (Subfield.inclusion hK₀_le_K₁)).map
            (Subfield.inclusion hK₁_le_K'α)).map eL.toRingHom := by
        dsimp only [f']
        rw [Polynomial.map_map]
        conv_rhs => rw [Polynomial.map_map, Polynomial.map_map]
        exact polynomial_map_congr (fun _ ↦ rfl) f₀
      intro hirr
      have hdeg_pos : 0 < (f₀.map (Subfield.inclusion hK₀_le_K₁)).natDegree := by
        rw [natDegree_map_eq_of_injective (Subfield.inclusion hK₀_le_K₁).injective]; exact hp₀.pos
      exact not_irreducible_map_of_not_irreducible (Subfield.inclusion hK₁_le_K'α)
        hred_K₁ hdeg_pos ((irreducible_map_ringEquiv eL).mp (hmap_eq ▸ hirr))
    obtain ⟨hsplit_bin, hfin_K'α, -⟩ :=
      binomial_irreducible_galois_cyclic hp' ha' hε' hbin'_irr hα_pow'
    have _ : (X ^ f'.natDegree - C a' : K'[X]).IsSplittingField K' K'⟮α⟯ := hsplit_bin
    have _ : Normal K' K'⟮α⟯ := Normal.of_isSplittingField (X ^ f'.natDegree - C a' : K'[X])
    have _ : FiniteDimensional K' K'⟮α⟯ :=
      Polynomial.IsSplittingField.finiteDimensional K'⟮α⟯ (X ^ f'.natDegree - C a')
    have hsplits' :=
      normal_splits_of_irreducible_prime_degree_not_irreducible hp' hf'_irr hred_K'α
    have hf'_eq : f' = f.map (Subfield.inclusion (le_trans (hM.base_le i.castSucc) hK₀_le_K')) :=
      (Polynomial.map_map _ _ _).trans (polynomial_map_congr (fun _ ↦ rfl) f)
    have hreal_eq : realRoots f' = realRoots f := hf'_eq ▸ realRoots_map_inclusion _ f
    have hcomp_eq : complexRoots f' = complexRoots f := hf'_eq ▸ complexRoots_map_inclusion _ f
    by_cases h1 : (realRoots f).card = 1
    · exact Or.inl h1
    · right
      have hpos : 0 < (realRoots f).card := Finset.card_pos.mpr
        (realRoots_nonempty_of_hasRealCoeffs_odd hreal hodd)
      have hgt1 : 1 < (realRoots f').card := by rw [hreal_eq]; omega
      rw [← hreal_eq, ← hcomp_eq]
      exact all_roots_real_of_normal_prime_finrank hK'_conj K'⟮α⟯ hf'_irr hp' hfin_K'α
        hsplits' hgt1
  · -- Case II: `X ^ q - C a` is reducible over `K₀`, so `K₀(α) = K₀(ε_q)` and `ρ ∈ K₀`.
    let ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / q)
    have hε : IsPrimitiveRoot ε q := Complex.isPrimitiveRoot_exp q hq.ne_zero
    have hε_not : ε ∉ K₀ := by
      intro hε_mem
      obtain ⟨b, hb⟩ := (binomial_reducible_iff_has_root hq a).mp hbin
      have hb_pow : (b : ℂ) ^ q = (a : ℂ) := by exact_mod_cast hb
      have hb0 : (b : ℂ) ≠ 0 := fun h0 ↦
        ha (Subtype.ext (by rw [← hb_pow, h0, zero_pow hq.ne_zero]; rfl))
      have hdiv : (α / (b : ℂ)) ^ q = 1 := by
        rw [div_pow, show α ^ q = (a : ℂ) from rfl, hb_pow, div_self (by exact_mod_cast ha)]
      have _ : NeZero q := ⟨hq.ne_zero⟩
      obtain ⟨r, -, hr⟩ := hε.eq_pow_of_pow_eq_one hdiv
      exact hα_not ((by rw [hr, div_mul_cancel₀ _ hb0] : α = ε ^ r * (b : ℂ)) ▸
        K₀.mul_mem (K₀.pow_mem hε_mem r) b.2)
    obtain ⟨hadj_eq, -, hsplit1, -⟩ :=
      binomial_reducible_primitive_root_splitting hq ha (rfl : α ^ q = (a : ℂ)) hε hε_not hbin
    have _ : Normal K₀ K₀⟮α⟯ := by
      rw [hadj_eq hα_not]; exact Normal.of_isSplittingField (X ^ q - 1 : K₀[X])
    have hρ_mem : (radNorm q a : ℂ) ∈ K₀ := ofReal_radNorm_mem_of_reducible hK₀_conj hq hbin
    right
    rw [← realRoots_map_inclusion (hM.base_le i.castSucc) f,
      ← complexRoots_map_inclusion (hM.base_le i.castSucc) f]
    exact all_roots_real_of_radNorm_mem hK₀_conj hM_irr hp₀ hodd₀ hreal₀ hq.ne_zero ha
      (rfl : α ^ q = (a : ℂ)) hred_K₀α hρ_mem

/-! ### Kronecker's Theorem over Subfields of `ℝ` -/

/-- **Kronecker's Theorem over subfields of `ℂ` contained in `ℝ`**: if `K : Subfield ℂ` satisfies
`∀ z ∈ K, z.im = 0` and `f : K[X]` is an irreducible polynomial of odd prime degree solvable by
radicals, then either `f` has one real root or all its complex roots are real. -/
theorem kronecker_theorem {K : Subfield ℂ} (hK : ∀ z ∈ K, z.im = 0) {f : K[X]}
    (hf : Irreducible f) (hp : f.natDegree.Prime) (hodd : Odd f.natDegree)
    (hsolv : IsPolySolvableByRadicals f) :
    (realRoots f).card = 1 ∨ (realRoots f).card = (complexRoots f).card :=
  thmOurKronecker (isConjInvariant_of_forall_im_eq_zero hK) hf hp hodd
    (hasRealCoeffs_of_forall_im_eq_zero hK f) hsolv

private lemma card_real_roots_eq_card_realRoots_map {K : Subfield ℝ} (f : K[X]) :
    Nat.card {r : ℝ // aeval r f = 0} =
      (realRoots (f.map subfieldMapEquivReal.toRingHom)).card := by
  let K' := K.map Complex.ofRealHom
  let f' := f.map subfieldMapEquivReal.toRingHom
  have heq : ∀ r : ℝ, aeval (r : ℂ) f' = 0 ↔ aeval r f = 0 := fun r ↦ by
    have hcomp : K'.subtype.comp subfieldMapEquivReal.toRingHom =
        Complex.ofRealHom.comp K.subtype := RingHom.ext fun _ ↦ rfl
    have h1 : eval₂ K'.subtype (r : ℂ) f' = Complex.ofRealHom (eval₂ K.subtype r f) := by
      dsimp only [f']
      rw [eval₂_map, hcomp, ← Complex.ofRealHom_eq_coe]
      exact (Polynomial.hom_eval₂ f K.subtype Complex.ofRealHom r).symm
    rw [aeval_def, aeval_def]
    change eval₂ K'.subtype (r : ℂ) f' = 0 ↔ eval₂ K.subtype r f = 0
    rw [h1, Complex.ofRealHom_eq_coe, Complex.ofReal_eq_zero]
  by_cases hf0 : f = 0
  · subst hf0
    simp only [aeval_zero]
    rw [show (Polynomial.map subfieldMapEquivReal.toRingHom (0 : K[X])) = 0 from
        Polynomial.map_zero _,
      show (realRoots (0 : K'[X])) = ∅ by simp [realRoots_def, complexRoots_def]]
    simp
  · have hf'0 : f' ≠ 0 := Polynomial.map_ne_zero hf0
    let φ : {r : ℝ // aeval r f = 0} ≃ realRoots f' :=
      { toFun := fun r ↦ ⟨(r.1 : ℂ), (mem_realRoots_iff hf'0).mpr
          ⟨(heq r.1).mpr r.2, Complex.ofReal_im r.1⟩⟩
        invFun := fun z ↦ ⟨z.1.re, by
          have hz := (mem_realRoots_iff hf'0).mp z.2
          exact (heq z.1.re).mp ((Complex.ext rfl hz.2.symm : (z.1.re : ℂ) = z.1) ▸ hz.1)⟩
        left_inv := fun r ↦ Subtype.ext (Complex.ofReal_re r.1)
        right_inv := fun z ↦ Subtype.ext (Complex.ext rfl
          ((mem_realRoots_iff hf'0).mp z.2).2.symm) }
    rw [Nat.card_congr φ, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **Kronecker's Theorem for `K : Subfield ℝ`**: an irreducible polynomial `f : K[X]` of odd prime
degree over a subfield `K` of `ℝ` that is solvable by radicals has either one real root or
`f.natDegree` real roots. -/
theorem kronecker_theorem_subfieldReal (K : Subfield ℝ) {f : K[X]}
    (hf : Irreducible f) (hp : f.natDegree.Prime) (hodd : Odd f.natDegree)
    (hsolv : IsPolySolvableByRadicals f) :
    Nat.card {r : ℝ // aeval r f = 0} = 1 ∨
      Nat.card {r : ℝ // aeval r f = 0} = f.natDegree := by
  let K' : Subfield ℂ := K.map Complex.ofRealHom
  let e : K ≃+* K' := subfieldMapEquivReal
  let f' : K'[X] := f.map e.toRingHom
  have hK' : ∀ z ∈ K', z.im = 0 := by rintro z ⟨x, -, rfl⟩; exact Complex.ofReal_im x
  have hf' : Irreducible f' := (irreducible_map_ringEquiv e).mpr hf
  have hf'_deg : f'.natDegree = f.natDegree := natDegree_map_eq_of_injective e.injective f
  have hkron := kronecker_theorem hK' hf' (hf'_deg.symm ▸ hp) (hf'_deg.symm ▸ hodd)
    (isPolySolvableByRadicals_map_ringEquiv e hf.ne_zero hsolv)
  rw [card_real_roots_eq_card_realRoots_map f]
  rwa [complexRoots_card_eq_natDegree_of_irreducible hf', hf'_deg] at hkron

/-- Companion to `kronecker_theorem_subfieldReal` explicitly recording that in the second branch
every complex root of `f` is real (`z.im = 0`). -/
theorem kronecker_theorem_subfieldReal_all_real (K : Subfield ℝ) {f : K[X]}
    (hf : Irreducible f) (hp : f.natDegree.Prime) (hodd : Odd f.natDegree)
    (hsolv : IsPolySolvableByRadicals f) :
    Nat.card {r : ℝ // aeval r f = 0} = 1 ∨
      (Nat.card {r : ℝ // aeval r f = 0} = f.natDegree ∧
        ∀ z : ℂ, eval₂ (Complex.ofRealHom.comp K.subtype) z f = 0 → z.im = 0) := by
  let K' : Subfield ℂ := K.map Complex.ofRealHom
  let e : K ≃+* K' := subfieldMapEquivReal
  let f' : K'[X] := f.map e.toRingHom
  have hK' : ∀ z ∈ K', z.im = 0 := by rintro z ⟨x, -, rfl⟩; exact Complex.ofReal_im x
  have hf' : Irreducible f' := (irreducible_map_ringEquiv e).mpr hf
  have hf'_deg : f'.natDegree = f.natDegree := natDegree_map_eq_of_injective e.injective f
  have hkron := kronecker_theorem hK' hf' (hf'_deg.symm ▸ hp) (hf'_deg.symm ▸ hodd)
    (isPolySolvableByRadicals_map_ringEquiv e hf.ne_zero hsolv)
  rw [card_real_roots_eq_card_realRoots_map f]
  rcases hkron with h1 | hall
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [hall, complexRoots_card_eq_natDegree_of_irreducible hf', hf'_deg], ?_⟩
    intro z hz
    have hz' : aeval z f' = 0 := by rw [aeval_def]; dsimp only [f']; rw [eval₂_map]; exact hz
    exact (realRoots_card_eq_iff_forall_im_eq_zero hf'.ne_zero).mp hall z hz'

/-! ### Cyclic Galois Subgroup Uniqueness and Unified Proof -/

/-- In a finite normal cyclic extension `L / K` of characteristic `0`, any two roots `β₁, β₂ : L`
of an irreducible polynomial `f : K[X]` generate the same intermediate field `K⟮β₁⟯ = K⟮β₂⟯`. -/
theorem intermediateField_root_eq_of_isCyclic_normal {K L : Type*} [Field K] [Field L]
    [Algebra K L] [CharZero K] [Normal K L] [FiniteDimensional K L] [IsCyclic (L ≃ₐ[K] L)]
    {f : K[X]} (hf : Irreducible f) {β₁ β₂ : L}
    (hβ₁ : aeval β₁ f = 0) (hβ₂ : aeval β₂ f = 0) :
    K⟮β₁⟯ = K⟮β₂⟯ := by
  obtain ⟨σ, hσ⟩ := normal_exists_algEquiv_of_root hf hβ₁ hβ₂
  let H₁ := K⟮β₁⟯.fixingSubgroup
  let H₂ := K⟮β₂⟯.fixingSubgroup
  have hmem_iff : ∀ (β : L) (τ : L ≃ₐ[K] L), τ ∈ K⟮β⟯.fixingSubgroup ↔ τ β = β := fun β τ ↦
    ⟨fun hτ ↦ hτ ⟨β, mem_adjoin_simple_self K β⟩, fun hτ ⟨x, hx⟩ ↦
      (adjoin_simple_le_iff.mpr hτ : K⟮β⟯ ≤
        { carrier := {y : L | τ y = y}
          mul_mem' := fun {a b} ha hb ↦ by change τ (a * b) = a * b; rw [map_mul, ha, hb]
          add_mem' := fun {a b} ha hb ↦ by change τ (a + b) = a + b; rw [map_add, ha, hb]
          inv_mem' := fun {a} ha ↦ by change τ a⁻¹ = a⁻¹; rw [map_inv₀, ha]
          algebraMap_mem' := fun c ↦ τ.commutes c }) hx⟩
  let φ : H₁ ≃ H₂ :=
    { toFun := fun τ ↦ ⟨σ * τ.1 * σ⁻¹, (hmem_iff β₂ _).mpr (by
        rw [← hσ]; change σ (τ.1 (σ.symm (σ β₁))) = σ β₁
        rw [AlgEquiv.symm_apply_apply, (hmem_iff β₁ τ.1).mp τ.2])⟩
      invFun := fun τ ↦ ⟨σ⁻¹ * τ.1 * σ, (hmem_iff β₁ _).mpr (by
        change σ.symm (τ.1 (σ β₁)) = β₁
        rw [hσ, (hmem_iff β₂ τ.1).mp τ.2, ← hσ, AlgEquiv.symm_apply_apply])⟩
      left_inv := fun τ ↦ Subtype.ext (by group)
      right_inv := fun τ ↦ Subtype.ext (by group) }
  have hH_eq : H₁ = H₂ := IsCyclic.subgroup_eq_iff_card_eq.mpr (Nat.card_congr φ)
  dsimp only [H₁, H₂] at hH_eq
  rw [← normal_fixedField_fixingSubgroup K⟮β₁⟯, ← normal_fixedField_fixingSubgroup K⟮β₂⟯, hH_eq]

private lemma splits_of_all_roots_mem {K : Subfield ℂ} (M : IntermediateField K ℂ)
    {f : K[X]} (hf : f ≠ 0) (hsep : f.Separable) (hroots : ∀ z : ℂ, aeval z f = 0 → z ∈ M) :
    (f.map (algebraMap K M)).Splits := by
  let F : M[X] := f.map (algebraMap K M)
  have hnodup : F.roots.Nodup := nodup_roots hsep.map
  have hcard_le : F.roots.card ≤ F.natDegree := Polynomial.card_roots' F
  have hsub : complexRoots f ⊆ F.roots.toFinset.image Subtype.val := by
    intro z hz
    have hz_root := (mem_complexRoots_iff hf).mp hz
    refine Finset.mem_image.mpr ⟨⟨z, hroots z hz_root⟩, ?_, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero hf), IsRoot.def,
      eval_map_algebraMap]
    exact aeval_mk_eq_zero (hroots z hz_root) hz_root
  have hle_roots : (complexRoots f).card ≤ F.roots.card := by
    calc (complexRoots f).card ≤ (F.roots.toFinset.image Subtype.val).card :=
          Finset.card_le_card hsub
      _ ≤ F.roots.toFinset.card := Finset.card_image_le
      _ = F.roots.card := Multiset.toFinset_card_of_nodup hnodup
  have hdeg_eq : F.natDegree = (complexRoots f).card := by
    rw [complexRoots_card_eq_natDegree_of_separable hsep]
    exact natDegree_map_eq_of_injective (algebraMap K M).injective f
  exact Polynomial.splits_iff_card_roots.mpr (le_antisymm hcard_le (hdeg_eq ▸ hle_roots))

/-- Unified cyclic deduction: if `L : IntermediateField K ℂ` is a finite normal cyclic extension of
a conjugation-invariant subfield `K`, and an irreducible odd-prime-degree polynomial `f : K[X]` with
real coefficients splits in `L`, then either `f` has one real root or all its complex roots are
real. -/
theorem kronecker_case_unified_cyclic {K : Subfield ℂ} (hK : IsConjInvariant K)
    (L : IntermediateField K ℂ) [Normal K L] [FiniteDimensional K L] [IsCyclic (L ≃ₐ[K] L)]
    {f : K[X]} (hf : Irreducible f) (hp : f.natDegree.Prime) (hodd : Odd f.natDegree)
    (hreal : HasRealCoeffs f) (hsplits : (f.map (algebraMap K L)).Splits) :
    (realRoots f).card = 1 ∨ (realRoots f).card = (complexRoots f).card := by
  by_cases h1 : (realRoots f).card = 1
  · exact Or.inl h1
  · right
    have hpos : 0 < (realRoots f).card := Finset.card_pos.mpr
      (realRoots_nonempty_of_hasRealCoeffs_odd hreal hodd)
    have hgt1 : 1 < (realRoots f).card := by omega
    obtain ⟨β₁, hβ₁⟩ := realRoots_nonempty_of_hasRealCoeffs_odd hreal hodd
    obtain ⟨hβ₁_root, -⟩ := (mem_realRoots_iff hf.ne_zero).mp hβ₁
    have hβ₁_mem : β₁ ∈ L := mem_intermediateField_of_splits L hf.ne_zero hsplits hβ₁_root
    let β₁' : L := ⟨β₁, hβ₁_mem⟩
    have hβ₁'_root : aeval β₁' f = 0 := aeval_mk_eq_zero hβ₁_mem hβ₁_root
    let M : IntermediateField K ℂ := K⟮β₁⟯
    have hβ₁_in_M : β₁ ∈ M := mem_adjoin_simple_self K β₁
    have hβ₁_alg : IsAlgebraic K β₁ := ⟨f, hf.ne_zero, hβ₁_root⟩
    have hfin_M : Module.finrank K M = f.natDegree := by
      rw [simple_extension_finrank hβ₁_alg, ← minpoly.eq_of_irreducible hf hβ₁_root,
        natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero))]
    have _ : FiniteDimensional K M :=
      IntermediateField.adjoin.finiteDimensional hβ₁_alg.isIntegral
    have hroots_in_M : ∀ z : ℂ, aeval z f = 0 → z ∈ M := by
      intro z hz
      have hz_mem := mem_intermediateField_of_splits L hf.ne_zero hsplits hz
      let z' : L := ⟨z, hz_mem⟩
      have hKL_eq := intermediateField_root_eq_of_isCyclic_normal hf
        (aeval_mk_eq_zero hz_mem hz) hβ₁'_root
      have hz'_in : z' ∈ K⟮β₁'⟯ := hKL_eq ▸ mem_adjoin_simple_self K z'
      have hmap_eq : (K⟮β₁'⟯).map L.val = M := by
        rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
      rw [← hmap_eq]; exact ⟨z', hz'_in, rfl⟩
    have hM_splits := splits_of_all_roots_mem M hf.ne_zero hf.separable hroots_in_M
    have hM_splitfield : f.IsSplittingField K M := by
      refine ⟨hM_splits, eq_top_iff.mpr fun x _ ↦ ?_⟩
      let β₁M : M := ⟨β₁, hβ₁_in_M⟩
      have hβ₁M_alg : IsAlgebraic K β₁M := ⟨f, hf.ne_zero, aeval_mk_eq_zero hβ₁_in_M hβ₁_root⟩
      have htop_alg : Algebra.adjoin K ({β₁M} : Set M) = ⊤ := by
        rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hβ₁M_alg,
          adjoin_simple_self_top hβ₁_in_M rfl, top_toSubalgebra]
      have hsub : Algebra.adjoin K ({β₁M} : Set M) ≤ Algebra.adjoin K (f.rootSet M) := by
        rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
        exact Algebra.subset_adjoin (mem_rootSet'.mpr ⟨Polynomial.map_ne_zero hf.ne_zero,
          aeval_mk_eq_zero hβ₁_in_M hβ₁_root⟩)
      exact hsub (htop_alg ▸ trivial)
    have _ : Normal K M := Normal.of_isSplittingField f
    exact all_roots_real_of_normal_prime_finrank hK M hf hp hfin_M hM_splits hgt1

/-! ### Weber's Real-Radical Case and `radNorm` Dichotomy -/

/-- **Weber's real-radical step**: if `K : Subfield ℂ` is conjugation invariant containing a
primitive `p`-th root of unity `ε`, `f : K[X]` is irreducible of odd prime degree `p` with real
coefficients, `X ^ p - C a` is irreducible over `K`, and `f` becomes reducible over `K⟮α⟯` where
`α ^ p = a` and `α.im = 0`, then `f` has a unique real root. -/
theorem weber_step_real_radical {K : Subfield ℂ} (hK : IsConjInvariant K) {f : K[X]}
    (hf : Irreducible f) (hp : f.natDegree.Prime) (hodd : Odd f.natDegree)
    (hreal : HasRealCoeffs f) {ε : K} (hε : IsPrimitiveRoot (ε : ℂ) f.natDegree)
    {a : K} {α : ℂ} (hα : α ^ f.natDegree = (a : ℂ))
    (hirr : Irreducible (X ^ f.natDegree - C a : K[X]))
    (hred : ¬ Irreducible (f.map (algebraMap K K⟮α⟯))) (hα_im : α.im = 0) :
    (realRoots f).card = 1 := by
  have _ : NeZero f.natDegree := ⟨hp.ne_zero⟩
  have ha : a ≠ 0 := by
    intro h0; subst h0
    have hpow_eq : (X ^ f.natDegree - C (0 : K) : K[X]) = X * X ^ (f.natDegree - 1) := by
      rw [map_zero, sub_zero, ← pow_succ', Nat.sub_add_cancel hp.pos]
    rw [hpow_eq] at hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [natDegree_X] at this; omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [natDegree_X_pow] at this
      have := hp.two_le; omega
  obtain ⟨hsplit_bin, hfin, -, hexuniq, -⟩ :=
    binomial_irreducible_galois_cyclic hp ha hε hirr hα
  have _ : (X ^ f.natDegree - C a : K[X]).IsSplittingField K K⟮α⟯ := hsplit_bin
  have _ : Normal K K⟮α⟯ := Normal.of_isSplittingField (X ^ f.natDegree - C a : K[X])
  have hα_alg : IsAlgebraic K α := isAlgebraic_of_pow_mem hp.ne_zero (hα ▸ a.2)
  have _ : FiniteDimensional K K⟮α⟯ :=
    IntermediateField.adjoin.finiteDimensional hα_alg.isIntegral
  have hsplits := normal_splits_of_irreducible_prime_degree_not_irreducible hp hf hred
  obtain ⟨β₁, hβ₁⟩ := realRoots_nonempty_of_hasRealCoeffs_odd hreal hodd
  obtain ⟨hβ₁_root, hβ₁_im⟩ := (mem_realRoots_iff hf.ne_zero).mp hβ₁
  have hβ₁_mem : β₁ ∈ K⟮α⟯ := mem_intermediateField_of_splits K⟮α⟯ hf.ne_zero hsplits hβ₁_root
  let β₁' : K⟮α⟯ := ⟨β₁, hβ₁_mem⟩
  let α' : K⟮α⟯ := ⟨α, mem_adjoin_simple_self K α⟩
  obtain ⟨c, hc, -⟩ := simple_extension_unique_repr hα_alg β₁'
  have hc_im := coeff_im_eq_zero_of_unique_repr_real hK hα_alg hβ₁_im hα_im hβ₁_mem hc
  have hβ₁'_root : aeval β₁' f = 0 := aeval_mk_eq_zero hβ₁_mem hβ₁_root
  have hβ₁_alg : IsAlgebraic K β₁ := ⟨f, hf.ne_zero, hβ₁_root⟩
  have hKβ₁_eq : K⟮β₁⟯ = K⟮α⟯ := by
    refine IntermediateField.eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr hβ₁_mem) ?_
    rw [simple_extension_finrank hβ₁_alg, ← minpoly.eq_of_irreducible hf hβ₁_root,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero)), hfin]
  let σ : Fin f.natDegree → (K⟮α⟯ ≃ₐ[K] K⟮α⟯) := fun r ↦ (hexuniq r).choose
  have hσ_spec : ∀ r : Fin f.natDegree, (σ r α' : ℂ) = (ε : ℂ) ^ (r : ℕ) * α :=
    fun r ↦ (hexuniq r).choose_spec.1
  have hσ_inj : Function.Injective fun r : Fin f.natDegree ↦ (σ r β₁' : ℂ) := by
    intro r s hrs
    have htop_alg : Algebra.adjoin K ({β₁'} : Set K⟮α⟯) = ⊤ := by
      rw [← adjoin_simple_toSubalgebra_of_isAlgebraic ⟨f, hf.ne_zero, hβ₁'_root⟩,
        adjoin_simple_self_top hβ₁_mem hKβ₁_eq, top_toSubalgebra]
    have hστ := AlgEquiv.coe_toAlgHom_injective
      (AlgHom.ext_of_adjoin_eq_top htop_alg (Set.eqOn_singleton.mpr (Subtype.ext hrs)))
    have hval : (ε : ℂ) ^ (r : ℕ) * α = (ε : ℂ) ^ (s : ℕ) * α := by
      rw [← hσ_spec r, ← hσ_spec s, hστ]
    have hα0 : α ≠ 0 := fun h0 ↦ ha (Subtype.ext (by rw [← hα, h0, zero_pow hp.ne_zero]; rfl))
    exact Fin.ext (hε.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr r.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr s.isLt)) (mul_right_cancel₀ hα0 hval))
  have himg_eq :
      Finset.univ.image (fun r : Fin f.natDegree ↦ (σ r β₁' : ℂ)) = complexRoots f := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun r _ ↦
      (mem_complexRoots_iff hf.ne_zero).mpr (aeval_val_eq_zero (by
        change aeval ((σ r).toAlgHom β₁') f = 0
        rw [Polynomial.aeval_algHom_apply, hβ₁'_root, map_zero]))) ?_
    rw [Finset.card_image_of_injective _ hσ_inj, Finset.card_fin,
      complexRoots_card_eq_natDegree_of_irreducible hf]
  have hstar_ε : star (ε : ℂ) = (ε : ℂ)⁻¹ := by
    have hnorm : Complex.normSq (ε : ℂ) = 1 := (pow_eq_one_iff_of_nonneg
      (Complex.normSq_nonneg _) hp.ne_zero).mp (by rw [← map_pow, hε.pow_eq_one, map_one])
    have hmul : (ε : ℂ) * star (ε : ℂ) = 1 := by
      change (ε : ℂ) * (starRingEnd ℂ) (ε : ℂ) = 1
      rw [Complex.mul_conj, hnorm, Complex.ofReal_one]
    exact mul_left_cancel₀ (hε.ne_zero hp.ne_zero)
      (by rw [hmul, mul_inv_cancel₀ (hε.ne_zero hp.ne_zero)])
  have hσ_eval : ∀ r : Fin f.natDegree,
      (σ r β₁' : ℂ) = ∑ j : Fin (minpoly K α).natDegree,
        (c j : ℂ) * ((ε : ℂ) ^ (r : ℕ) * α) ^ (j : ℕ) := fun r ↦ by
    have h1 : σ r β₁' = ∑ j : Fin (minpoly K α).natDegree, c j • (σ r α') ^ (j : ℕ) := by
      conv_lhs => rw [hc]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes, map_pow]
    have hv := (congr_arg Subtype.val h1).trans (IntermediateField.coe_sum K⟮α⟯ _)
    refine hv.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Algebra.smul_def, IntermediateField.coe_mul, IntermediateField.coe_pow, hσ_spec r]; rfl
  have hconj_r : ∀ r : Fin f.natDegree,
      star (σ r β₁' : ℂ) = (σ ⟨(f.natDegree - (r : ℕ)) % f.natDegree,
        Nat.mod_lt _ hp.pos⟩ β₁' : ℂ) := fun r ↦ by
    let r' : Fin f.natDegree := ⟨(f.natDegree - (r : ℕ)) % f.natDegree, Nat.mod_lt _ hp.pos⟩
    have hε_inv_pow : ((starRingEnd ℂ) (ε : ℂ)) ^ (r : ℕ) = (ε : ℂ) ^ (r' : ℕ) := by
      rw [starRingEnd_apply, hstar_ε, inv_pow]
      refine (eq_inv_of_mul_eq_one_right ?_).symm
      have hdvd : f.natDegree ∣ (r : ℕ) + (f.natDegree - (r : ℕ)) % f.natDegree := by
        rcases eq_or_ne (r : ℕ) 0 with hr0 | hr0
        · simp [hr0]
        · rw [Nat.mod_eq_of_lt (Nat.sub_lt hp.pos (Nat.pos_of_ne_zero hr0)),
            Nat.add_sub_cancel' r.isLt.le]
      obtain ⟨m, hm⟩ := hdvd
      rw [← pow_add, hm, pow_mul, hε.pow_eq_one, one_pow]
    rw [hσ_eval r, hσ_eval r']
    change (starRingEnd ℂ) (∑ j, (c j : ℂ) * ((ε : ℂ) ^ (r : ℕ) * α) ^ (j : ℕ)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, map_mul, map_pow, Complex.conj_eq_iff_im.mpr (hc_im j),
      Complex.conj_eq_iff_im.mpr hα_im, hε_inv_pow]
  have hreal_eq_singleton : realRoots f = {β₁} := by
    ext z; rw [Finset.mem_singleton]
    refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ hβ₁⟩
    have hz_comp : z ∈ complexRoots f := realRoots_subset_complexRoots f hz
    rw [← himg_eq, Finset.mem_image] at hz_comp
    obtain ⟨r, -, rfl⟩ := hz_comp
    have hstar_z := Complex.conj_eq_iff_im.mpr ((mem_realRoots_iff hf.ne_zero).mp hz).2
    rw [starRingEnd_apply, hconj_r r] at hstar_z
    have hmod : (f.natDegree - (r : ℕ)) % f.natDegree = (r : ℕ) :=
      congr_arg Fin.val (hσ_inj hstar_z)
    have hr0 : (r : ℕ) = 0 := by
      by_contra hne
      rw [Nat.mod_eq_of_lt (Nat.sub_lt hp.pos (Nat.pos_of_ne_zero hne))] at hmod
      obtain ⟨k, hk⟩ := hodd; omega
    have hr_zero : r = 0 := Fin.ext hr0
    have hσ0 : σ 0 = 1 := (hexuniq 0).unique (by rw [hσ_spec 0]) (by simp)
    rw [hr_zero, hσ0, AlgEquiv.one_apply]
  rw [hreal_eq_singleton, Finset.card_singleton]

/-- **Weber's `radNorm` dichotomy** (repaired with `hq : q.Prime`): let `K : Subfield ℂ` be
conjugation invariant, `f : K[X]` irreducible of odd prime degree `p` with real coefficients, and
`K⟮α⟯ / K` a normal, conjugation-invariant extension with `α ^ q = a ∈ K` (`q` prime, `α ∉ K`) over
which `f` becomes reducible, assuming `K` contains a primitive `p`-th root of unity when `q = p`.
Then `radNorm q a ∈ K` implies all roots of `f` are real, whereas `radNorm q a ∉ K` implies `f`
has a unique real root. -/
theorem weber_radNorm_dichotomy {K : Subfield ℂ} (hK : IsConjInvariant K) {f : K[X]}
    (hf : Irreducible f) (hp : f.natDegree.Prime) (hodd : Odd f.natDegree)
    (hreal : HasRealCoeffs f) {q : ℕ} (hq : q.Prime) {α : ℂ} {a : K}
    (hα : α ^ q = (a : ℂ)) (hα_not : α ∉ K) [Normal K K⟮α⟯]
    (hL_conj : IsConjInvariant K⟮α⟯.toSubfield)
    (hred : ¬ Irreducible (f.map (algebraMap K K⟮α⟯)))
    (hqp : q = f.natDegree → ∃ ε : K, IsPrimitiveRoot (ε : ℂ) f.natDegree) :
    ((radNorm q a : ℂ) ∈ K → (realRoots f).card = (complexRoots f).card) ∧
      ((radNorm q a : ℂ) ∉ K → (realRoots f).card = 1) := by
  have ha : a ≠ 0 := fun h0 ↦
    hα_not ((pow_eq_zero_iff'.mp (by rw [hα, h0]; rfl : α ^ q = 0)).1 ▸ K.zero_mem)
  have hα_alg : IsAlgebraic K α := isAlgebraic_of_pow_mem hq.ne_zero (hα ▸ a.2)
  have _ : FiniteDimensional K K⟮α⟯ :=
    IntermediateField.adjoin.finiteDimensional hα_alg.isIntegral
  refine ⟨fun hρ ↦ all_roots_real_of_radNorm_mem hK hf hp hodd hreal hq.ne_zero ha hα hred hρ,
    fun hρ_not ↦ ?_⟩
  have hbin_irr : Irreducible (X ^ q - C a : K[X]) := by
    by_contra hbin_red; exact hρ_not (ofReal_radNorm_mem_of_reducible hK hq hbin_red)
  have hα_root : aeval α (X ^ q - C a : K[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]; exact hα
  have hfin : Module.finrank K K⟮α⟯ = q := by
    rw [simple_extension_finrank hα_alg,
      ← minpoly.eq_of_irreducible_of_monic hbin_irr hα_root (monic_X_pow_sub_C a hq.ne_zero),
      natDegree_X_pow_sub_C]
  have hqp_eq : q = f.natDegree :=
    ((hq.eq_one_or_self_of_dvd f.natDegree (hfin ▸ nagell_lemma hp hf hred)).resolve_left
      hp.ne_one).symm
  obtain ⟨ε, hε⟩ := hqp hqp_eq
  let ρ : ℂ := (radNorm q a : ℂ)
  have hρ_mem : ρ ∈ K⟮α⟯ := by
    rw [show ρ = α * star α from ofReal_radNorm_eq_mul_star hq.ne_zero hα]
    exact K⟮α⟯.mul_mem (mem_adjoin_simple_self K α)
      ((isConjInvariant_adjoin_singleton_iff hK α).mp hL_conj)
  have hρ_alg : IsAlgebraic K ρ := isAlgebraic_of_pow_mem hq.ne_zero
    (ofReal_radNorm_pow_mem hK hq.ne_zero a)
  have hKρ_le : K⟮ρ⟯ ≤ K⟮α⟯ := adjoin_simple_le_iff.mpr hρ_mem
  have _ : FiniteDimensional K K⟮ρ⟯ :=
    IntermediateField.adjoin.finiteDimensional hρ_alg.isIntegral
  let _ : Algebra K⟮ρ⟯ K⟮α⟯ := (IntermediateField.inclusion hKρ_le).toRingHom.toAlgebra
  have _ : IsScalarTower K K⟮ρ⟯ K⟮α⟯ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hdvd_fin : Module.finrank K K⟮ρ⟯ ∣ q :=
    hfin ▸ ⟨Module.finrank K⟮ρ⟯ K⟮α⟯, (Module.finrank_mul_finrank K K⟮ρ⟯ K⟮α⟯).symm⟩
  have hfin_ρ : Module.finrank K K⟮ρ⟯ = q := by
    rcases hq.eq_one_or_self_of_dvd _ hdvd_fin with h1 | hq'
    · exfalso
      obtain ⟨c, hc⟩ :=
        IntermediateField.mem_bot.mp ((finrank_eq_one_iff.mp h1) ▸ mem_adjoin_simple_self K ρ)
      have hce : (c : ℂ) = (radNorm q a : ℂ) := hc
      exact hρ_not (hce ▸ c.2)
    · exact hq'
  have hKρ_eq : K⟮ρ⟯ = K⟮α⟯ :=
    IntermediateField.eq_of_le_of_finrank_eq hKρ_le (hfin_ρ.trans hfin.symm)
  let b : K := ⟨ρ ^ f.natDegree, hqp_eq ▸ ofReal_radNorm_pow_mem hK hq.ne_zero a⟩
  have hρ_pow : ρ ^ f.natDegree = (b : ℂ) := rfl
  have hmin_ρ : minpoly K ρ = X ^ f.natDegree - C b := by
    have hdeg : (minpoly K ρ).natDegree = f.natDegree := by
      rw [← simple_extension_finrank hρ_alg, hfin_ρ, hqp_eq]
    have hdvd : minpoly K ρ ∣ X ^ f.natDegree - C b :=
      minpoly.dvd K ρ (by simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]; rfl)
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hρ_alg.isIntegral)
      (monic_X_pow_sub_C b hp.ne_zero) hdvd (by rw [hdeg, natDegree_X_pow_sub_C])).symm
  have hbin_ρ : Irreducible (X ^ f.natDegree - C b : K[X]) :=
    hmin_ρ ▸ minpoly.irreducible hρ_alg.isIntegral
  have hred_ρ : ¬ Irreducible (f.map (algebraMap K K⟮ρ⟯)) := by
    let e : K⟮α⟯ ≃+* K⟮ρ⟯ := (intermediateFieldToSubfieldEquiv K⟮α⟯).trans
      ((subfieldEquivOfEq (congr_arg IntermediateField.toSubfield hKρ_eq.symm)).trans
        (intermediateFieldToSubfieldEquiv K⟮ρ⟯).symm)
    have hmap_eq := polynomial_map_eq_map_map (algebraMap K K⟮ρ⟯)
      (algebraMap K K⟮α⟯) e.toRingHom (fun _ ↦ rfl) f
    exact hmap_eq ▸ fun hirr ↦ hred ((irreducible_map_ringEquiv e).mp hirr)
  exact weber_step_real_radical hK hf hp hodd hreal hε hρ_pow hbin_ρ hred_ρ (Complex.ofReal_im _)

/-! ### Discriminant Sign and `p mod 4` Criterion -/

/-- **Discriminant sign for separable polynomials with real coefficients**: for `f : K[X]`
(`K : Subfield ℂ`) with `HasRealCoeffs f`, `f ≠ 0`, and `f.Separable`, writing
`(realRoots f).card + 2 * s = (complexRoots f).card`, the discriminant `(f.discr : ℂ)` is real,
positive iff `Even s`, and negative iff `Odd s`. -/
theorem discr_sign_of_hasRealCoeffs {K : Subfield ℂ} {f : K[X]} (hreal : HasRealCoeffs f)
    (hf0 : f ≠ 0) (hsep : f.Separable) :
    ∃ s : ℕ, (realRoots f).card + 2 * s = (complexRoots f).card ∧
      (0 < (f.discr : ℂ).re ↔ Even s) ∧ ((f.discr : ℂ).re < 0 ↔ Odd s) ∧
      (f.discr : ℂ).im = 0 := by
  have hcomp_card : (complexRoots f).card = f.natDegree :=
    complexRoots_card_eq_natDegree_of_separable hsep
  have hroot_iff : ∀ z : ℂ, z ∈ complexRoots f ↔ z ∈ f.rootSet ℂ := fun z ↦ by
    rw [mem_rootSet', and_iff_right (Polynomial.map_ne_zero hf0), mem_complexRoots_iff hf0]
  have hcard_rootSet : Fintype.card (f.rootSet ℂ) = f.natDegree := by
    rw [← hcomp_card, Fintype.card_of_subtype (complexRoots f) hroot_iff]
  let e : Fin f.natDegree ≃ f.rootSet ℂ := (Fintype.equivFinOfCardEq hcard_rootSet).symm
  have hstar_root : ∀ z : ℂ, z ∈ f.rootSet ℂ → star z ∈ f.rootSet ℂ := by
    intro z hz
    rw [← hroot_iff, mem_complexRoots_iff hf0] at hz ⊢
    rw [aeval_def, eval₂_eq_eval_map] at hz ⊢
    change eval z (f.map K.subtype) = 0 at hz
    change eval ((starRingEnd ℂ) z) (f.map K.subtype) = 0
    rw [← (hasRealCoeffs_iff_map_starRingEnd f).mp hreal, Polynomial.eval_map,
      Polynomial.eval₂_hom, hz, map_zero]
  let conjRoot : Equiv.Perm (f.rootSet ℂ) :=
    { toFun := fun z ↦ ⟨star z.1, hstar_root z.1 z.2⟩
      invFun := fun z ↦ ⟨star z.1, hstar_root z.1 z.2⟩
      left_inv := fun z ↦ Subtype.ext (star_star z.1)
      right_inv := fun z ↦ Subtype.ext (star_star z.1) }
  let π : Equiv.Perm (Fin f.natDegree) := e.trans (conjRoot.trans e.symm)
  have hπ_sq : π ^ 2 = 1 := by ext i; simp [π, sq, conjRoot]
  have hfixed_iff : ∀ i : Fin f.natDegree, i ∈ Function.fixedPoints π ↔ (e i : ℂ) ∈ realRoots f :=
    fun i ↦ by
      rw [Function.mem_fixedPoints_iff, mem_realRoots_iff hf0]
      refine ⟨fun hi ↦ ⟨(mem_complexRoots_iff hf0).mp ((hroot_iff _).mpr (e i).2),
          Complex.conj_eq_iff_im.mp (congr_arg Subtype.val
            (by have := congr_arg e hi; simpa [π] using this))⟩,
        fun ⟨_, him⟩ ↦ by
          change e.symm (conjRoot (e i)) = i
          rw [show conjRoot (e i) = e i from Subtype.ext (Complex.conj_eq_iff_im.mpr him),
            e.symm_apply_apply]⟩
  have hcard_fixed : Fintype.card (Function.fixedPoints π) = (realRoots f).card := by
    let φ : Function.fixedPoints π ≃ realRoots f :=
      { toFun := fun i ↦ ⟨(e i.1 : ℂ), (hfixed_iff i.1).mp i.2⟩
        invFun := fun z ↦ ⟨e.symm ⟨z.1, (hroot_iff _).mp (realRoots_subset_complexRoots f z.2)⟩,
          (hfixed_iff _).mpr (by simp)⟩
        left_inv := fun i ↦ Subtype.ext (by simp)
        right_inv := fun z ↦ Subtype.ext (by simp) }
    rw [Fintype.card_congr φ, Fintype.card_coe]
  have h2_dvd : 2 ∣ f.natDegree - (realRoots f).card := by
    rw [← hcard_fixed, Equiv.Perm.card_fixedPoints, Fintype.card_fin, Equiv.Perm.sum_cycleType,
      Nat.sub_sub_self (by simpa using Finset.card_le_univ π.support)]
    exact Equiv.Perm.two_dvd_card_support hπ_sq
  let s : ℕ := (f.natDegree - (realRoots f).card) / 2
  have hs_sum : (realRoots f).card + 2 * s = (complexRoots f).card := by
    have hle : (realRoots f).card ≤ f.natDegree :=
      hcomp_card ▸ realRoots_card_le_complexRoots_card f
    rw [show 2 * s = f.natDegree - (realRoots f).card from Nat.mul_div_cancel' h2_dvd,
      hcomp_card, Nat.add_sub_cancel' hle]
  have hsign : Equiv.Perm.sign π = (-1 : ℤˣ) ^ s := by
    rw [Equiv.Perm.sign_of_pow_two_eq_one hπ_sq, Fintype.card_fin, hcard_fixed]
  let Δ : ℂ := TauCeti.discrSqrt e
  have hstar_Δ : (starRingEnd ℂ) Δ = ((-1 : ℂ) ^ s) * Δ := by
    have hprod : (starRingEnd ℂ) Δ = TauCeti.discrSqrt (π.trans e) := by
      dsimp only [Δ]; rw [TauCeti.discrSqrt_def, TauCeti.discrSqrt_def, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [map_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [map_sub]
        have hπe : ∀ k : Fin f.natDegree, ((π.trans e) k : ℂ) = (starRingEnd ℂ) (e k : ℂ) :=
          fun k ↦ by
            change (e (e.symm (conjRoot (e k))) : ℂ) = _
            rw [Equiv.apply_symm_apply]; rfl
        rw [hπe i, hπe j]
    rw [hprod, TauCeti.discrSqrt_trans, hsign, Units.smul_def, zsmul_eq_mul]; push_cast; rfl
  let B : ℂ := (f.leadingCoeff : ℂ) ^ (f.natDegree - 1) * Δ
  have hB_ne : B ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (by exact_mod_cast leadingCoeff_ne_zero.mpr hf0))
    (TauCeti.discrSqrt_ne_zero e)
  have hB_sq : B ^ 2 = (f.discr : ℂ) := TauCeti.leadingCoeff_pow_mul_discrSqrt_sq e
  have hstar_A : (starRingEnd ℂ) ((f.leadingCoeff : ℂ) ^ (f.natDegree - 1)) =
      (f.leadingCoeff : ℂ) ^ (f.natDegree - 1) := by
    rw [map_pow, leadingCoeff,
      Complex.conj_eq_iff_im.mpr (hasRealCoeffs_iff.mp hreal f.natDegree)]
  have hstar_B : (starRingEnd ℂ) B = ((-1 : ℂ) ^ s) * B := by
    dsimp only [B]; rw [map_mul, hstar_A, hstar_Δ, mul_left_comm]
  have hdiscr_cases : (Even s → 0 < (f.discr : ℂ).re ∧ (f.discr : ℂ).im = 0) ∧
      (Odd s → (f.discr : ℂ).re < 0 ∧ (f.discr : ℂ).im = 0) := by
    constructor
    · intro hev
      have hstar1 : star B = B := by
        rw [← starRingEnd_apply, hstar_B, hev.neg_one_pow, one_mul]
      have hB_im : B.im = 0 := Complex.conj_eq_iff_im.mp hstar1
      have hd : (f.discr : ℂ) = ((B.re ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [← hB_sq, show B = (B.re : ℂ) from Complex.ext rfl hB_im]
        norm_cast
      rw [hd, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨sq_pos_of_ne_zero fun h0 ↦ hB_ne (Complex.ext h0 hB_im), rfl⟩
    · intro hodd_s
      have hstar_neg : (starRingEnd ℂ) B = -B := by rw [hstar_B, hodd_s.neg_one_pow, neg_one_mul]
      have hB_re : B.re = 0 := by
        have h1 : B.re = -B.re := by simpa using congr_arg Complex.re hstar_neg
        linarith
      have hB_im : B.im ≠ 0 := fun h0 ↦ hB_ne (Complex.ext hB_re h0)
      have hB_eq : B = (B.im : ℂ) * Complex.I :=
        Complex.ext (by simp [hB_re]) (by simp)
      have hd : (f.discr : ℂ) = ((-(B.im ^ 2) : ℝ) : ℂ) := by
        conv_lhs => rw [← hB_sq, hB_eq, mul_pow, Complex.I_sq]
        push_cast; ring
      rw [hd, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨neg_lt_zero.mpr (sq_pos_of_ne_zero hB_im), rfl⟩
  refine ⟨s, hs_sum, ⟨fun hp ↦ (Nat.even_or_odd s).elim id fun ho ↦ by
      linarith [(hdiscr_cases.2 ho).1], fun he ↦ (hdiscr_cases.1 he).1⟩,
    ⟨fun hn ↦ (Nat.even_or_odd s).elim (fun he ↦ by linarith [(hdiscr_cases.1 he).1]) id,
      fun ho ↦ (hdiscr_cases.2 ho).1⟩,
    (Nat.even_or_odd s).elim (fun he ↦ (hdiscr_cases.1 he).2) (fun ho ↦ (hdiscr_cases.2 ho).2)⟩

/-- **Discriminant sign for separable polynomials over `K : Subfield ℝ`**: writing
`Nat.card {r : ℝ // aeval r f = 0} + 2 * s = f.natDegree`, `(f.discr : ℝ) > 0 ↔ Even s` and
`(f.discr : ℝ) < 0 ↔ Odd s`. -/
theorem discr_sign_of_subfieldReal (K : Subfield ℝ) {f : K[X]} (hf0 : f ≠ 0)
    (hsep : f.Separable) :
    ∃ s : ℕ, Nat.card {r : ℝ // aeval r f = 0} + 2 * s = f.natDegree ∧
      (0 < (f.discr : ℝ) ↔ Even s) ∧ ((f.discr : ℝ) < 0 ↔ Odd s) := by
  let K' := K.map Complex.ofRealHom
  let e : K ≃+* K' := subfieldMapEquivReal
  let f' : K'[X] := f.map e.toRingHom
  have hreal' : HasRealCoeffs f' := hasRealCoeffs_of_forall_im_eq_zero
    (by rintro z ⟨x, -, rfl⟩; exact Complex.ofReal_im x) f'
  have hf'_deg : f'.natDegree = f.natDegree := natDegree_map_eq_of_injective e.injective f
  have hdiscr_eq : (f'.discr : ℂ).re = (f.discr : ℝ) := by
    have hmap : f'.discr = e f.discr := Polynomial.discr_map_of_natDegree_eq e.toRingHom hf'_deg
    rw [show (f'.discr : ℂ) = ((f.discr : ℝ) : ℂ) by rw [hmap]; rfl, Complex.ofReal_re]
  obtain ⟨s, hs, hpos, hneg, -⟩ :=
    discr_sign_of_hasRealCoeffs hreal' (Polynomial.map_ne_zero hf0) hsep.map
  dsimp only [f', e] at hs hpos hneg
  rw [← card_real_roots_eq_card_realRoots_map f,
    complexRoots_card_eq_natDegree_of_separable hsep.map, hf'_deg] at hs
  rw [hdiscr_eq] at hpos hneg
  exact ⟨s, hs, hpos, hneg⟩

/-- **Kronecker's discriminant `p mod 4` criterion**: for an irreducible solvable polynomial
`f : K[X]` of odd prime degree `p` with real coefficients over a conjugation-invariant subfield
`K : Subfield ℂ`:
- if `p % 4 = 3`, all roots are real iff `(f.discr : ℂ).re > 0`, and `f` has a unique real root
  iff `(f.discr : ℂ).re < 0`;
- if `p % 4 = 1`, necessarily `(f.discr : ℂ).re > 0`. -/
theorem kronecker_discr_mod_four {K : Subfield ℂ} (hK : IsConjInvariant K) {f : K[X]}
    (hf : Irreducible f) (hp : f.natDegree.Prime) (hodd : Odd f.natDegree)
    (hreal : HasRealCoeffs f) (hsolv : IsPolySolvableByRadicals f) :
    (f.natDegree % 4 = 3 →
      ((realRoots f).card = (complexRoots f).card ↔ 0 < (f.discr : ℂ).re) ∧
      ((realRoots f).card = 1 ↔ (f.discr : ℂ).re < 0)) ∧
    (f.natDegree % 4 = 1 → 0 < (f.discr : ℂ).re) := by
  have hcomp := complexRoots_card_eq_natDegree_of_irreducible hf
  obtain ⟨s, hs, hpos, hneg, -⟩ :=
    discr_sign_of_hasRealCoeffs hreal hf.ne_zero hf.separable
  have hkron := thmOurKronecker hK hf hp hodd hreal hsolv
  rw [hcomp] at hs
  refine ⟨fun hp3 ↦ ⟨⟨fun hall ↦ hpos.mpr (by rw [hall, hcomp] at hs; exact (by
      have : s = 0 := by omega
      rw [this]; exact Even.zero)),
    fun hre_pos ↦ hkron.elim (fun h1 ↦ by
      exfalso; have := hneg.mpr (Nat.odd_iff.mpr (by rw [h1] at hs; omega)); linarith) id⟩,
    ⟨fun h1 ↦ hneg.mpr (Nat.odd_iff.mpr (by rw [h1] at hs; omega)),
      fun hre_neg ↦ hkron.elim id (fun hall ↦ by
        exfalso; have hs0 : s = 0 := by rw [hall, hcomp] at hs; omega
        have := hpos.mpr (by rw [hs0]; exact Even.zero); linarith)⟩⟩,
    fun hp1 ↦ hpos.mpr (hkron.elim (fun h1 ↦ Nat.even_iff.mpr (by rw [h1] at hs; omega))
      (fun hall ↦ by
        have hs0 : s = 0 := by rw [hall, hcomp] at hs; omega
        rw [hs0]; exact Even.zero))⟩

end Papers.arxiv_2406_14221
