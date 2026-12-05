module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Mondal, Dhiren Kumar Basnet,
   "Idempotents of $\mathbb{Z}_n$", arXiv:2410.14576, https://arxiv.org/abs/2410.14576. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14576.ExactDivisorEquiv
public import Papers.arxiv_2410_14576.FamilyCardinality
public import Papers.arxiv_2410_14576.PrimeSplits
public import Papers.arxiv_2410_14576.SibleyUniqueness

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic

/-!
# One-Sided Idempotent Families and Half-Size Split Transversals

This module defines and analyzes the one-sided idempotent families `addOneIdempotentFamily`,
`subMulIdempotentFamily`, and `halfIdempotentFamily` together with `canonicalHalfTransversal`
supporting the Section 5 decompositions of Suman Mondal and Dhiren Kumar Basnet,
*Idempotents of $\mathbb{Z}_n$*, `arXiv:2410.14576` (lines 372–478).

## Main declarations

- `Papers.arxiv_2410_14576.addOneIdempotentFamily`,
  `Papers.arxiv_2410_14576.subMulIdempotentFamily`: the one-sided idempotent families formed by
  `splitIdemAddOne p_ α S` (`r * m + 1`) and `splitIdemMul p_ α S` (`(p - r) * m`) over
  `h`-element subsets `S`, with `_def`, `mem_*`, `mem_*_iff_exists_inj`, `card_*`, `disjoint_*`,
  `subMulIdempotentFamily_eq_addOneIdempotentFamily_sub`, `isNontrivialIdempotent_of_mem_*`,
  and `idempotentFamily_eq_union` APIs.
- `Papers.arxiv_2410_14576.halfIdempotentFamily`,
  `Papers.arxiv_2410_14576.canonicalHalfTransversal`: the half-size family extracted from a
  transversal `𝒜` of `(k / 2)`-element subsets when `k` is even, with `_def`, `mem_*`,
  `splitProd_ne_splitComp_iff_ne_compl`, `halfIdempotentFamily_eq_idempotentFamily`,
  `card_halfIdempotentFamily`, and `canonicalHalfTransversal_spec`.

## Source correspondence

- Section 5, half-transversal and one-sided family infrastructure supporting lines 374–478:
  `addOneIdempotentFamily`, `subMulIdempotentFamily`, `halfIdempotentFamily`,
  `canonicalHalfTransversal`, and their cardinality and disjointness APIs.

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2410_14576

open scoped Papers.arxiv_2410_14576 TauCeti.ExactDivisor

private lemma prod_primePow_pos_oneSided {k : ℕ} (p_ α : Fin k → ℕ)
    (hp_prime : ∀ i, (p_ i).Prime) :
    0 < ∏ i : Fin k, p_ i ^ α i :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp_prime i).ne_zero)

section OneSidedFamilies

variable {k : ℕ} (p_ α : Fin k → ℕ)

/-- The family of `splitIdemAddOne p_ α S` idempotents (`(r * m + 1 : ZMod n)`) over all
`h`-element subsets `S : Finset (Fin k)`. -/
def addOneIdempotentFamily (h : ℕ) : Finset (ZMod (∏ i : Fin k, p_ i ^ α i)) :=
  (Finset.univ.powersetCard h).image (splitIdemAddOne p_ α)

theorem addOneIdempotentFamily_def (h : ℕ) :
    addOneIdempotentFamily p_ α h =
      (Finset.univ.powersetCard h).image (splitIdemAddOne p_ α) := (rfl)

@[simp]
theorem mem_addOneIdempotentFamily_iff {h : ℕ} {e : ZMod (∏ i : Fin k, p_ i ^ α i)} :
    e ∈ addOneIdempotentFamily p_ α h ↔
      ∃ S : Finset (Fin k), S.card = h ∧ e = splitIdemAddOne p_ α S := by
  simp [addOneIdempotentFamily_def, eq_comm]

/-- The family of `splitIdemMul p_ α S` idempotents (`((p - r) * m : ZMod n)`) over all
`h`-element subsets `S : Finset (Fin k)`. -/
def subMulIdempotentFamily (h : ℕ) : Finset (ZMod (∏ i : Fin k, p_ i ^ α i)) :=
  (Finset.univ.powersetCard h).image (splitIdemMul p_ α)

theorem subMulIdempotentFamily_def (h : ℕ) :
    subMulIdempotentFamily p_ α h =
      (Finset.univ.powersetCard h).image (splitIdemMul p_ α) := (rfl)

@[simp]
theorem mem_subMulIdempotentFamily_iff {h : ℕ} {e : ZMod (∏ i : Fin k, p_ i ^ α i)} :
    e ∈ subMulIdempotentFamily p_ α h ↔
      ∃ S : Finset (Fin k), S.card = h ∧ e = splitIdemMul p_ α S := by
  simp [subMulIdempotentFamily_def, eq_comm]

/-- Union of `addOneIdempotentFamily` and `subMulIdempotentFamily` equals `idempotentFamily`. -/
theorem idempotentFamily_eq_union (h : ℕ) :
    idempotentFamily p_ α h =
      addOneIdempotentFamily p_ α h ∪ subMulIdempotentFamily p_ α h := by
  ext e
  simp only [mem_idempotentFamily_iff, Finset.mem_union,
    mem_addOneIdempotentFamily_iff, mem_subMulIdempotentFamily_iff]
  constructor
  · rintro ⟨S, hS, he | he⟩
    · exact Or.inl ⟨S, hS, he⟩
    · exact Or.inr ⟨S, hS, he⟩
  · rintro (⟨S, hS, he⟩ | ⟨S, hS, he⟩)
    · exact ⟨S, hS, Or.inl he⟩
    · exact ⟨S, hS, Or.inr he⟩

private lemma exists_inj_tuple_of_subset
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) {S : Finset (Fin k)} {h : ℕ} (hS_card : S.card = h) (hh1 : 1 ≤ h) :
    ∃ j : Fin h → Fin k, Function.Injective j ∧
      splitProd p_ α S = ∏ a : Fin h, p_ (j a) ^ α (j a) ∧
      splitComp p_ α S = ∏ i ∈ (Finset.univ.image j)ᶜ, p_ i ^ α i ∧
      splitComp p_ α S = splitProd p_ α S * (splitComp p_ α S / splitProd p_ α S) +
        splitComp p_ α S % splitProd p_ α S ∧
      1 ≤ splitComp p_ α S % splitProd p_ α S ∧
      splitComp p_ α S % splitProd p_ α S ≤ splitProd p_ α S - 1 ∧
      1 ≤ idempotentCoeff (splitProd p_ α S) (splitComp p_ α S) ∧
      idempotentCoeff (splitProd p_ α S) (splitComp p_ α S) ≤ splitProd p_ α S - 1 ∧
      splitProd p_ α S ∣
        idempotentCoeff (splitProd p_ α S) (splitComp p_ α S) *
          (splitComp p_ α S % splitProd p_ α S) + 1 := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let e_fin : Fin h ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let jEmb : Fin h ↪ Fin k :=
    ⟨fun a ↦ (e_fin a).1, fun a b hab ↦ e_fin.injective (Subtype.ext hab)⟩
  have hj_eq : Finset.univ.map jEmb = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact (e_fin a).2
    · intro hx; exact ⟨e_fin.symm ⟨x, hx⟩, congrArg Subtype.val (e_fin.apply_symm_apply ⟨x, hx⟩)⟩
  have hj_img : Finset.univ.image jEmb = S := by rw [← Finset.map_eq_image, hj_eq]
  have hp_eq : splitProd p_ α S = ∏ a : Fin h, p_ (jEmb a) ^ α (jEmb a) := by
    rw [splitProd_def, ← hj_eq, Finset.prod_map]
  have hm_eq : splitComp p_ α S = ∏ i ∈ (Finset.univ.image jEmb)ᶜ, p_ i ^ α i := by
    rw [splitComp_def, hj_img]
  have hp2 : 2 ≤ splitProd p_ α S := two_le_splitProd p_ α hp_prime hα hS_ne
  have hcop : (splitProd p_ α S).Coprime (splitComp p_ α S) :=
    coprime_splitProd_splitComp p_ α hp_prime hp_inj S
  have hst : splitComp p_ α S = splitProd p_ α S * (splitComp p_ α S / splitProd p_ α S) +
      splitComp p_ α S % splitProd p_ α S := (Nat.div_add_mod _ _).symm
  have ht_ne : splitComp p_ α S % splitProd p_ α S ≠ 0 := fun ht0 ↦ by
    have hdvd : splitProd p_ α S ∣ splitComp p_ α S := by
      rw [hst, ht0, add_zero]; exact dvd_mul_right _ _
    have hle : splitProd p_ α S ≤ 1 :=
      Nat.le_of_dvd one_pos (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl _) hdvd)
    omega
  have hlt := Nat.mod_lt (splitComp p_ α S) (by omega : 0 < splitProd p_ α S)
  exact ⟨jEmb, jEmb.injective, hp_eq, hm_eq, hst, Nat.pos_of_ne_zero ht_ne, by omega,
    one_le_idempotentCoeff hp2 hcop, idempotentCoeff_le hp2,
    dvd_idempotentCoeff_mul_mod_add_one hp2 hcop⟩

private lemma idempotentCoeff_of_inj_tuple
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    {h : ℕ} {j : Fin h → Fin k} (hj_inj : Function.Injective j) {p m s t r : ℕ}
    (hp_eq : p = ∏ a : Fin h, p_ (j a) ^ α (j a))
    (hm_eq : m = ∏ i ∈ (Finset.univ.image j)ᶜ, p_ i ^ α i)
    (hst : m = p * s + t) (hr1 : 1 ≤ r) (hrp : r ≤ p - 1) (hdvd : p ∣ r * t + 1) :
    p = splitProd p_ α (Finset.univ.image j) ∧
      m = splitComp p_ α (Finset.univ.image j) ∧
      idempotentCoeff (splitProd p_ α (Finset.univ.image j))
        (splitComp p_ α (Finset.univ.image j)) = r := by
  let S := Finset.univ.image j
  have hpS_eq : p = splitProd p_ α S := by
    rw [hp_eq, splitProd_def, ← Finset.prod_image (f := fun i ↦ p_ i ^ α i)
      (fun a _ b _ h ↦ hj_inj h)]
  have hmS_eq : m = splitComp p_ α S := hm_eq.trans (splitComp_def p_ α S).symm
  have hp2 : 2 ≤ p := by omega
  have hcop : p.Coprime m := by
    rw [hpS_eq, hmS_eq]
    exact coprime_splitProd_splitComp p_ α hp_prime hp_inj S
  have hdvd_m : p ∣ r * m + 1 := by
    rw [show r * m + 1 = p * (r * s) + (r * t + 1) by rw [hst]; ring]
    exact dvd_add (dvd_mul_right p _) hdvd
  have hr_eq : idempotentCoeff (splitProd p_ α S) (splitComp p_ α S) = r := by
    rw [← hpS_eq, ← hmS_eq]
    exact (idempotentCoeff_eq_iff hp2 hcop).mpr ⟨hr1, hrp, hdvd_m⟩
  exact ⟨hpS_eq, hmS_eq, hr_eq⟩

/-- Explicit index-tuple characterization of `addOneIdempotentFamily p_ α h` via `1 ≤ r, t ≤ p - 1`
and `p ∣ r * t + 1`. -/
theorem mem_addOneIdempotentFamily_iff_exists_inj
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {h : ℕ} (hh1 : 1 ≤ h) {e : ZMod (∏ i : Fin k, p_ i ^ α i)} :
    e ∈ addOneIdempotentFamily p_ α h ↔
      ∃ (j : Fin h → Fin k) (p m s t r : ℕ),
        Function.Injective j ∧
        p = ∏ a : Fin h, p_ (j a) ^ α (j a) ∧
        m = ∏ i ∈ (Finset.univ.image j)ᶜ, p_ i ^ α i ∧
        m = p * s + t ∧ 1 ≤ t ∧ t ≤ p - 1 ∧
        1 ≤ r ∧ r ≤ p - 1 ∧ p ∣ r * t + 1 ∧
        e = ((r * m + 1 : ℕ) : ZMod (∏ i : Fin k, p_ i ^ α i)) := by
  rw [mem_addOneIdempotentFamily_iff]
  constructor
  · rintro ⟨S, hS_card, rfl⟩
    obtain ⟨j, hj, hp_eq, hm_eq, hst, ht1, htp, hr1, hrp, hdvd⟩ :=
      exists_inj_tuple_of_subset p_ α hp_prime hp_inj hα hS_card hh1
    exact ⟨j, splitProd p_ α S, splitComp p_ α S, splitComp p_ α S / splitProd p_ α S,
      splitComp p_ α S % splitProd p_ α S, idempotentCoeff (splitProd p_ α S) (splitComp p_ α S),
      hj, hp_eq, hm_eq, hst, ht1, htp, hr1, hrp, hdvd, splitIdemAddOne_def p_ α S⟩
  · rintro ⟨j, p, m, s, t, r, hj_inj, hp_eq, hm_eq, hst, _, _, hr1, hrp, hdvd, rfl⟩
    obtain ⟨_, hmS, hr_eq⟩ :=
      idempotentCoeff_of_inj_tuple p_ α hp_prime hp_inj hj_inj hp_eq hm_eq hst hr1 hrp hdvd
    refine ⟨Finset.univ.image j, by rw [Finset.card_image_of_injective _ hj_inj, Finset.card_fin],
      ?_⟩
    rw [splitIdemAddOne_def, hr_eq, ← hmS]

/-- Explicit index-tuple characterization of `subMulIdempotentFamily p_ α h` via `1 ≤ r, t ≤ p - 1`
and `p ∣ r * t + 1`. -/
theorem mem_subMulIdempotentFamily_iff_exists_inj
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {h : ℕ} (hh1 : 1 ≤ h) {e : ZMod (∏ i : Fin k, p_ i ^ α i)} :
    e ∈ subMulIdempotentFamily p_ α h ↔
      ∃ (j : Fin h → Fin k) (p m s t r : ℕ),
        Function.Injective j ∧
        p = ∏ a : Fin h, p_ (j a) ^ α (j a) ∧
        m = ∏ i ∈ (Finset.univ.image j)ᶜ, p_ i ^ α i ∧
        m = p * s + t ∧ 1 ≤ t ∧ t ≤ p - 1 ∧
        1 ≤ r ∧ r ≤ p - 1 ∧ p ∣ r * t + 1 ∧
        e = (((p - r) * m : ℕ) : ZMod (∏ i : Fin k, p_ i ^ α i)) := by
  rw [mem_subMulIdempotentFamily_iff]
  constructor
  · rintro ⟨S, hS_card, rfl⟩
    obtain ⟨j, hj, hp_eq, hm_eq, hst, ht1, htp, hr1, hrp, hdvd⟩ :=
      exists_inj_tuple_of_subset p_ α hp_prime hp_inj hα hS_card hh1
    exact ⟨j, splitProd p_ α S, splitComp p_ α S, splitComp p_ α S / splitProd p_ α S,
      splitComp p_ α S % splitProd p_ α S, idempotentCoeff (splitProd p_ α S) (splitComp p_ α S),
      hj, hp_eq, hm_eq, hst, ht1, htp, hr1, hrp, hdvd, splitIdemMul_def p_ α S⟩
  · rintro ⟨j, p, m, s, t, r, hj_inj, hp_eq, hm_eq, hst, _, _, hr1, hrp, hdvd, rfl⟩
    obtain ⟨hpS, hmS, hr_eq⟩ :=
      idempotentCoeff_of_inj_tuple p_ α hp_prime hp_inj hj_inj hp_eq hm_eq hst hr1 hrp hdvd
    refine ⟨Finset.univ.image j, by rw [Finset.card_image_of_injective _ hj_inj, Finset.card_fin],
      ?_⟩
    rw [splitIdemMul_def, hr_eq, ← hpS, ← hmS]

/-- Complementing subsets identifies `subMulIdempotentFamily p_ α h` with
`addOneIdempotentFamily p_ α (k - h)` for `1 ≤ h ≤ k - 1`. -/
theorem subMulIdempotentFamily_eq_addOneIdempotentFamily_sub
    {p_ α : Fin k → ℕ} (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) {h : ℕ} (hh1 : 1 ≤ h) (hhk : h ≤ k - 1) :
    subMulIdempotentFamily p_ α h = addOneIdempotentFamily p_ α (k - h) := by
  ext e
  simp only [mem_subMulIdempotentFamily_iff, mem_addOneIdempotentFamily_iff]
  constructor
  · rintro ⟨S, hS_card, rfl⟩
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_compl, Fintype.card_fin]; omega)
    refine ⟨Sᶜ, by rw [Finset.card_compl, Fintype.card_fin]; omega, ?_⟩
    exact (splitIdemAddOne_compl p_ α hp_prime hp_inj hα hS_ne hSc_ne).symm
  · rintro ⟨T, hT_card, rfl⟩
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hTc_ne : Tᶜ.Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_compl, Fintype.card_fin]; omega)
    refine ⟨Tᶜ, by rw [Finset.card_compl, Fintype.card_fin]; omega, ?_⟩
    rw [← splitIdemAddOne_compl p_ α hp_prime hp_inj hα hTc_ne (by simpa using hT_ne),
      compl_compl]

private lemma splitIdemMul_injOn
    {p_ α : Fin k → ℕ} (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) :
    Set.InjOn (splitIdemMul p_ α) {S : Finset (Fin k) | S.Nonempty} := by
  intro S hS T hT heq
  let n := ∏ i : Fin k, p_ i ^ α i
  have hn0 : n ≠ 0 := (prod_primePow_pos_oneSided p_ α hp_prime).ne'
  have hsub :
      (⟨splitIdemMul p_ α S, isIdempotentElem_splitIdemMul p_ α hp_prime hp_inj hα hS⟩ :
          {e : ZMod n // IsIdempotentElem e}) =
        ⟨splitIdemMul p_ α T, isIdempotentElem_splitIdemMul p_ α hp_prime hp_inj hα hT⟩ :=
    Subtype.ext heq
  have him := congrArg (fun x ↦ (TauCeti.Nat.ExactDivisor.primeFactorsEquiv n
    (isIdempotentElemEquivExactDivisor hn0 x)).1) hsub
  rw [primeFactorsEquiv_splitIdemMul p_ α hp_prime hp_inj hα hS,
    primeFactorsEquiv_splitIdemMul p_ α hp_prime hp_inj hα hT] at him
  exact Finset.image_injective hp_inj him

private lemma splitIdemAddOne_injOn
    {p_ α : Fin k → ℕ} (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) :
    Set.InjOn (splitIdemAddOne p_ α) {S : Finset (Fin k) | S.Nonempty} := by
  intro S hS T hT heq
  let n := ∏ i : Fin k, p_ i ^ α i
  have hn0 : n ≠ 0 := (prod_primePow_pos_oneSided p_ α hp_prime).ne'
  have hsub :
      (⟨splitIdemAddOne p_ α S, isIdempotentElem_splitIdemAddOne p_ α hp_prime hp_inj hα hS⟩ :
          {e : ZMod n // IsIdempotentElem e}) =
        ⟨splitIdemAddOne p_ α T, isIdempotentElem_splitIdemAddOne p_ α hp_prime hp_inj hα hT⟩ :=
    Subtype.ext heq
  have him := congrArg (fun x ↦ (TauCeti.Nat.ExactDivisor.primeFactorsEquiv n
    (isIdempotentElemEquivExactDivisor hn0 x)).1) hsub
  rw [primeFactorsEquiv_splitIdemAddOne p_ α hp_prime hp_inj hα hS,
    primeFactorsEquiv_splitIdemAddOne p_ α hp_prime hp_inj hα hT] at him
  exact compl_injective (Finset.image_injective hp_inj him)

/-- Exact cardinality `(addOneIdempotentFamily p_ α h).card = Nat.choose k h` whenever `1 ≤ h`,
`p_` is an injective family of primes, and `1 ≤ α i` for all `i`. -/
theorem card_addOneIdempotentFamily
    {p_ α : Fin k → ℕ} (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) {h : ℕ} (hh1 : 1 ≤ h) :
    (addOneIdempotentFamily p_ α h).card = Nat.choose k h := by
  rw [addOneIdempotentFamily_def, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_fin]
  · intro S hS T hT heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hS hT
    exact splitIdemAddOne_injOn hp_prime hp_inj hα
      (Finset.card_pos.mp (hS.2.symm ▸ hh1))
      (Finset.card_pos.mp (hT.2.symm ▸ hh1)) heq

/-- Exact cardinality `(subMulIdempotentFamily p_ α h).card = Nat.choose k h` whenever `1 ≤ h`,
`p_` is an injective family of primes, and `1 ≤ α i` for all `i`. -/
theorem card_subMulIdempotentFamily
    {p_ α : Fin k → ℕ} (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) {h : ℕ} (hh1 : 1 ≤ h) :
    (subMulIdempotentFamily p_ α h).card = Nat.choose k h := by
  rw [subMulIdempotentFamily_def, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_fin]
  · intro S hS T hT heq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hS hT
    exact splitIdemMul_injOn hp_prime hp_inj hα
      (Finset.card_pos.mp (hS.2.symm ▸ hh1))
      (Finset.card_pos.mp (hT.2.symm ▸ hh1)) heq

/-- For `1 ≤ g, h` and `g ≠ h`, `addOneIdempotentFamily p_ α g` and
`addOneIdempotentFamily p_ α h` are disjoint. -/
theorem disjoint_addOneIdempotentFamily
    {p_ α : Fin k → ℕ} (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) {g h : ℕ} (hg1 : 1 ≤ g) (hh1 : 1 ≤ h) (hne : g ≠ h) :
    Disjoint (addOneIdempotentFamily p_ α g) (addOneIdempotentFamily p_ α h) := by
  rw [Finset.disjoint_left]
  intro e heg heh
  rw [mem_addOneIdempotentFamily_iff] at heg heh
  obtain ⟨S, hS, rfl⟩ := heg
  obtain ⟨T, hT, hST⟩ := heh
  have hST_eq : S = T := splitIdemAddOne_injOn hp_prime hp_inj hα
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hST
  subst hST_eq
  omega

/-- For `1 ≤ g, h` and `g ≠ h`, `subMulIdempotentFamily p_ α g` and
`subMulIdempotentFamily p_ α h` are disjoint. -/
theorem disjoint_subMulIdempotentFamily
    {p_ α : Fin k → ℕ} (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) {g h : ℕ} (hg1 : 1 ≤ g) (hh1 : 1 ≤ h) (hne : g ≠ h) :
    Disjoint (subMulIdempotentFamily p_ α g) (subMulIdempotentFamily p_ α h) := by
  rw [Finset.disjoint_left]
  intro e heg heh
  rw [mem_subMulIdempotentFamily_iff] at heg heh
  obtain ⟨S, hS, rfl⟩ := heg
  obtain ⟨T, hT, hST⟩ := heh
  have hST_eq : S = T := splitIdemMul_injOn hp_prime hp_inj hα
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) hST
  subst hST_eq
  omega

/-- Every element of `addOneIdempotentFamily p_ α h` (`1 ≤ h ≤ k - 1`) is a nontrivial idempotent.
-/
theorem isNontrivialIdempotent_of_mem_addOneIdempotentFamily
    {p_ α : Fin k → ℕ} (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) {h : ℕ} (hh1 : 1 ≤ h) (hhk : h ≤ k - 1)
    {e : ZMod (∏ i : Fin k, p_ i ^ α i)} (he : e ∈ addOneIdempotentFamily p_ α h) :
    IsNontrivialIdempotent e := by
  rw [mem_addOneIdempotentFamily_iff] at he
  obtain ⟨S, hS_card, rfl⟩ := he
  exact isNontrivialIdempotent_splitIdemAddOne p_ α hp_prime hp_inj hα
    (Finset.card_pos.mp (by omega))
    (Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega))

/-- Every element of `subMulIdempotentFamily p_ α h` (`1 ≤ h ≤ k - 1`) is a nontrivial idempotent.
-/
theorem isNontrivialIdempotent_of_mem_subMulIdempotentFamily
    {p_ α : Fin k → ℕ} (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) {h : ℕ} (hh1 : 1 ≤ h) (hhk : h ≤ k - 1)
    {e : ZMod (∏ i : Fin k, p_ i ^ α i)} (he : e ∈ subMulIdempotentFamily p_ α h) :
    IsNontrivialIdempotent e := by
  rw [mem_subMulIdempotentFamily_iff] at he
  obtain ⟨S, hS_card, rfl⟩ := he
  exact isNontrivialIdempotent_splitIdemMul p_ α hp_prime hp_inj hα
    (Finset.card_pos.mp (by omega))
    (Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega))

end OneSidedFamilies

section HalfTransversal

variable {k : ℕ} (p_ α : Fin k → ℕ)

/-- The family of idempotents formed from a collection `𝒜` of half-size subsets via
`splitIdemAddOne` and `splitIdemMul`. -/
def halfIdempotentFamily (𝒜 : Finset (Finset (Fin k))) :
    Finset (ZMod (∏ i : Fin k, p_ i ^ α i)) :=
  𝒜.biUnion fun S ↦ {splitIdemAddOne p_ α S, splitIdemMul p_ α S}

theorem halfIdempotentFamily_def (𝒜 : Finset (Finset (Fin k))) :
    halfIdempotentFamily p_ α 𝒜 =
      𝒜.biUnion fun S ↦ {splitIdemAddOne p_ α S, splitIdemMul p_ α S} := (rfl)

@[simp]
theorem mem_halfIdempotentFamily_iff {𝒜 : Finset (Finset (Fin k))}
    {e : ZMod (∏ i : Fin k, p_ i ^ α i)} :
    e ∈ halfIdempotentFamily p_ α 𝒜 ↔
      ∃ S ∈ 𝒜, e = splitIdemAddOne p_ α S ∨ e = splitIdemMul p_ α S := by
  simp [halfIdempotentFamily_def]

/-- Canonical half-size transversal consisting of all `(k / 2)`-element subsets of `Fin k` that
contain index `0`. -/
def canonicalHalfTransversal {k : ℕ} (hk : 1 ≤ k) : Finset (Finset (Fin k)) :=
  (Finset.univ.powersetCard (k / 2)).filter fun S ↦ (⟨0, hk⟩ : Fin k) ∈ S

theorem canonicalHalfTransversal_def {k : ℕ} (hk : 1 ≤ k) :
    canonicalHalfTransversal hk =
      (Finset.univ.powersetCard (k / 2)).filter fun S ↦ (⟨0, hk⟩ : Fin k) ∈ S := (rfl)

@[simp, grind =]
theorem mem_canonicalHalfTransversal_iff {k : ℕ} (hk : 1 ≤ k) {S : Finset (Fin k)} :
    S ∈ canonicalHalfTransversal hk ↔ S.card = k / 2 ∧ (⟨0, hk⟩ : Fin k) ∈ S := by
  simp [canonicalHalfTransversal_def]

/-- For any injective family of primes `p_` with `1 ≤ α i` and any subsets
`S, T : Finset (Fin k)`, `splitProd p_ α S ≠ splitComp p_ α T` and
`splitProd p_ α T ≠ splitComp p_ α S` hold if and only if `T ≠ Sᶜ`. -/
theorem splitProd_ne_splitComp_iff_ne_compl
    {p_ α : Fin k → ℕ} (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) {S T : Finset (Fin k)} :
    (splitProd p_ α S ≠ splitComp p_ α T ∧ splitProd p_ α T ≠ splitComp p_ α S) ↔ T ≠ Sᶜ := by
  constructor
  · intro ⟨hST, _⟩ hcomp
    apply hST
    rw [hcomp, splitComp_compl]
  · intro hne
    refine ⟨fun heq ↦ hne ?_, fun heq ↦ hne ?_⟩
    · have hpf := congrArg Nat.primeFactors heq
      rw [primeFactors_splitProd p_ α hp_prime hα, primeFactors_splitComp p_ α hp_prime hα] at hpf
      have hSTc : S = Tᶜ := Finset.image_injective hp_inj hpf
      exact (compl_compl T).symm.trans (congrArg compl hSTc.symm)
    · have hpf := congrArg Nat.primeFactors heq
      rw [primeFactors_splitProd p_ α hp_prime hα, primeFactors_splitComp p_ α hp_prime hα] at hpf
      have hSTc : T = Sᶜ := Finset.image_injective hp_inj hpf
      exact hSTc

/-- For any half-size transversal `𝒜` covering every `(k / 2)`-element subset modulo complement,
`halfIdempotentFamily p_ α 𝒜 = idempotentFamily p_ α (k / 2)`. -/
theorem halfIdempotentFamily_eq_idempotentFamily
    {p_ α : Fin k → ℕ} (hk : 2 ≤ k) (hk_even : Even k)
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {𝒜 : Finset (Finset (Fin k))}
    (h𝒜_card : ∀ S ∈ 𝒜, S.card = k / 2)
    (h𝒜_cover : ∀ S : Finset (Fin k), S.card = k / 2 → S ∈ 𝒜 ∨ Sᶜ ∈ 𝒜) :
    halfIdempotentFamily p_ α 𝒜 = idempotentFamily p_ α (k / 2) := by
  have hk_half_pos : 1 ≤ k / 2 := by obtain ⟨m, rfl⟩ := hk_even; omega
  ext e
  rw [mem_halfIdempotentFamily_iff, mem_idempotentFamily_iff]
  constructor
  · rintro ⟨S, hS, he⟩
    exact ⟨S, h𝒜_card S hS, he⟩
  · rintro ⟨S, hS_card, he⟩
    rcases h𝒜_cover S hS_card with hS | hSc
    · exact ⟨S, hS, he⟩
    · have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_compl, Fintype.card_fin]; omega)
      refine ⟨Sᶜ, hSc, ?_⟩
      rw [splitIdemAddOne_compl p_ α hp_prime hp_inj hα hS_ne hSc_ne,
        splitIdemMul_compl p_ α hp_prime hp_inj hα hS_ne hSc_ne]
      exact he.symm

/-- Exact cardinality `(halfIdempotentFamily p_ α 𝒜).card = Nat.choose k (k / 2)` and
`2 * 𝒜.card = Nat.choose k (k / 2)` for every complete half-size split transversal `𝒜`. -/
theorem card_halfIdempotentFamily
    {p_ α : Fin k → ℕ} (hk : 2 ≤ k) (hk_even : Even k)
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    {𝒜 : Finset (Finset (Fin k))}
    (h𝒜_card : ∀ S ∈ 𝒜, S.card = k / 2)
    (h𝒜_cover : ∀ S : Finset (Fin k), S.card = k / 2 → S ∈ 𝒜 ∨ Sᶜ ∈ 𝒜)
    (h𝒜_norep : ∀ S ∈ 𝒜, ∀ T ∈ 𝒜, S ≠ T →
      splitProd p_ α S ≠ splitComp p_ α T ∧ splitProd p_ α T ≠ splitComp p_ α S) :
    (halfIdempotentFamily p_ α 𝒜).card = Nat.choose k (k / 2) ∧
      2 * 𝒜.card = Nat.choose k (k / 2) := by
  have hk_half_pos : 1 ≤ k / 2 := by obtain ⟨m, rfl⟩ := hk_even; omega
  have hkh : k / 2 ≤ k - 1 := by omega
  have h2k : 2 * (k / 2) = k := by obtain ⟨m, rfl⟩ := hk_even; omega
  have heq_fam := halfIdempotentFamily_eq_idempotentFamily
    hk hk_even hp_prime hp_inj hα h𝒜_card h𝒜_cover
  have hcard : (halfIdempotentFamily p_ α 𝒜).card = Nat.choose k (k / 2) := by
    rw [heq_fam]
    exact card_idempotentFamily_eq_half hp_prime hp_inj hα hk_half_pos hkh h2k
  have h_nocompl : ∀ S ∈ 𝒜, Sᶜ ∉ 𝒜 := by
    intro S hS hSc
    have hne : S ≠ Sᶜ := by
      intro hss
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by have := h𝒜_card S hS; omega)
      obtain ⟨i, hi⟩ := hS_ne
      have hi' : i ∈ Sᶜ := hss ▸ hi
      exact (Finset.mem_compl.mp hi') hi
    have hsplit := h𝒜_norep S hS Sᶜ hSc hne
    exact hsplit.1 (splitComp_compl p_ α S).symm
  have hdisj : Disjoint 𝒜 (𝒜.image compl) := by
    rw [Finset.disjoint_left]
    intro S hS him
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp him
    exact h_nocompl T hT hS
  have hunion : 𝒜 ∪ 𝒜.image compl = Finset.univ.powersetCard (k / 2) := by
    ext S
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    constructor
    · rintro (hS | ⟨T, hT, rfl⟩)
      · exact h𝒜_card S hS
      · rw [Finset.card_compl, Fintype.card_fin, h𝒜_card T hT]; omega
    · intro hS_card
      rcases h𝒜_cover S hS_card with hS | hSc
      · exact Or.inl hS
      · exact Or.inr ⟨Sᶜ, hSc, compl_compl S⟩
  have hcard_union := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ compl_injective,
    Finset.card_powersetCard, Finset.card_fin, ← two_mul] at hcard_union
  exact ⟨hcard, hcard_union⟩

/-- `canonicalHalfTransversal` satisfies all half-transversal conditions for every even `k ≥ 2`. -/
theorem canonicalHalfTransversal_spec
    {p_ α : Fin k → ℕ} (hk : 2 ≤ k) (hk_even : Even k)
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i) :
    (∀ S ∈ canonicalHalfTransversal (by omega : 1 ≤ k), S.card = k / 2) ∧
    (∀ S : Finset (Fin k), S.card = k / 2 →
      S ∈ canonicalHalfTransversal (by omega : 1 ≤ k) ∨
        Sᶜ ∈ canonicalHalfTransversal (by omega : 1 ≤ k)) ∧
    (∀ S ∈ canonicalHalfTransversal (by omega : 1 ≤ k),
      ∀ T ∈ canonicalHalfTransversal (by omega : 1 ≤ k), S ≠ T →
        splitProd p_ α S ≠ splitComp p_ α T ∧ splitProd p_ α T ≠ splitComp p_ α S) := by
  refine ⟨fun S hS ↦ ?_, fun S hS_card ↦ ?_, fun S hS T hT _ ↦ ?_⟩
  · rw [mem_canonicalHalfTransversal_iff] at hS
    exact hS.1
  · rw [mem_canonicalHalfTransversal_iff, mem_canonicalHalfTransversal_iff, Finset.mem_compl]
    by_cases h0 : (⟨0, by omega⟩ : Fin k) ∈ S
    · exact Or.inl ⟨hS_card, h0⟩
    · refine Or.inr ⟨?_, h0⟩
      rw [Finset.card_compl, Fintype.card_fin, hS_card]
      obtain ⟨m, rfl⟩ := hk_even
      omega
  · rw [mem_canonicalHalfTransversal_iff] at hS hT
    refine (splitProd_ne_splitComp_iff_ne_compl hp_prime hp_inj hα).mpr fun hcompl ↦ ?_
    have h0S := hS.2
    have h0T := hT.2
    rw [hcompl, Finset.mem_compl] at h0T
    exact h0T h0S

end HalfTransversal

end Papers.arxiv_2410_14576
