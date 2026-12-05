module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "On weakly S-primary
   hyyperideals", arXiv:2408.01758v1, https://arxiv.org/abs/2408.01758v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01758.Defs
public import Papers.arxiv_2408_01758.ClosureAndRadical
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Basic
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Functorial
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Hyperideal
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Localization
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Morphisms
public import Mathlib.Data.List.TFAE

import Mathlib.Data.Fin.Tuple.Basic

/-!
# Weakly $n$-ary $S$-Primary Hyperideals: Fractions, Morphisms, and Products

This module formalizes the localization, homomorphism, subhyperring, and Cartesian-product
theorems for weakly $n$-ary $S$-primary hyperideals in commutative Krasner $(m, n)$-hyperrings
(`CommKrasnerMNHyperring A m n`), following Mahdi Anbarloei, *"On weakly $S$-primary
hyperideals"* (`arXiv:2408.01758v1`, Section 3, lines 318–399), under standard Lean axioms:

1. **Saturation in hyperrings of fractions (`Theorem 3.11`)**: unconditional saturation
   equivalences via `LocalizationMN.saturation` and localized `invertiblePreimage` equivalences
   under `[IsLocalizableZeroUnique S]`.
2. **Extension and contraction to $S_2^{-1}A$ (`Theorem 3.13`)**: under
   `[IsLocalizableZeroUnique S₂]` (automatic at `m = 2`, and proved under `[FiniteHyperAdd A m]`
   with `1 ∈ S₂`), `n`-ary multiplicativity of `S₂⁻¹S₁`, extension preservation
   (`map_mkHom_isWeaklyNArySPrimary`, `map_mkHom_isStrictWeaklyNArySPrimary`) for all
   `2 ≤ m, 2 ≤ n`, and the sharp contraction formula `comap_map_mkHom_eq_colon_union_zero` under
   `IsStrictWeaklyNArySPrimary`.
3. **Monomorphisms and subhyperrings (`Theorem 3.14`, `Corollary 3.15`)**: contraction along
   injective `MNHyperringHom` and restriction to `MNSubhyperring`.
4. **Binary and finite Cartesian products (`Theorem 3.16`, `Theorem 3.17`)**: three-way TFAE
   characterizations in the strict case (`2 ≤ m, 2 ≤ n`) and existential `n = 2` case, plus
   unconditional `(ii) → (iii)` sufficient conditions for all `2 ≤ m, 2 ≤ n`.

## Main declarations

- `Papers.arxiv_2408_01758.isWeaklyNArySPrimary_iff_saturation`,
  `Papers.arxiv_2408_01758.isStrictWeaklyNArySPrimary_iff_saturation`,
  `Papers.arxiv_2408_01758.invertiblePreimage`,
  `Papers.arxiv_2408_01758.isWeaklyNArySPrimary_iff_invertiblePreimage`,
  `Papers.arxiv_2408_01758.isStrictWeaklyNArySPrimary_iff_invertiblePreimage`
- `Papers.arxiv_2408_01758.fracMultiplicativeSet`,
  `Papers.arxiv_2408_01758.fracZeroSaturation`,
  `Papers.arxiv_2408_01758.fracMultiplicativeSet_isNAryMultiplicative`,
  `Papers.arxiv_2408_01758.map_mkHom_isWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.map_mkHom_isStrictWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.comap_map_mkHom_eq_colon_union_zero`
- `Papers.arxiv_2408_01758.zero_not_mem_image_of_disjoint`,
  `Papers.arxiv_2408_01758.comap_isWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.comap_isStrictWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.subhyperring_comap_isWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.subhyperring_comap_isStrictWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.subhyperring_preimage_isWeaklyNArySPrimary`,
  `Papers.arxiv_2408_01758.subhyperring_preimage_isStrictWeaklyNArySPrimary`
- `Papers.arxiv_2408_01758.isNArySPrimary_iff_mulTwo_of_eq_two`,
  `Papers.arxiv_2408_01758.prod_isStrictWeaklyNArySPrimary_tfae`,
  `Papers.arxiv_2408_01758.prod_isWeaklyNArySPrimary_tfae_of_eq_two`,
  `Papers.arxiv_2408_01758.prod_isStrictNArySPrimary_of_left`,
  `Papers.arxiv_2408_01758.prod_isStrictNArySPrimary_of_right`,
  `Papers.arxiv_2408_01758.prod_isNArySPrimary_of_left`,
  `Papers.arxiv_2408_01758.prod_isNArySPrimary_of_right`
- `Papers.arxiv_2408_01758.piProdTwoEquiv`, `Papers.arxiv_2408_01758.piSnocEquiv`,
  `Papers.arxiv_2408_01758.pi_isStrictWeaklyNArySPrimary_tfae`,
  `Papers.arxiv_2408_01758.pi_isWeaklyNArySPrimary_tfae_of_eq_two`,
  `Papers.arxiv_2408_01758.pi_isStrictNArySPrimary_of_exists`,
  `Papers.arxiv_2408_01758.pi_isNArySPrimary_of_exists`

## Source correspondence

- `main.tex`: Theorem 3.11 (`\label{24}`, lines 318–327),
  Theorem 3.13 (lines 335–346), Theorem 3.14 (`\label{26}`, lines 355–363), Corollary 3.15
  (lines 364–369), Theorem 3.16 (`\label{cart1}`, lines 379–395), and Theorem 3.17
  (`\label{cart2}`, lines 397–399).

## Formalization Notes

Under `[IsLocalizableZeroUnique S₂]`, Theorem 3.13(i) holds for all `m, n ≥ 2` and
Theorem 3.13(ii) holds for all `m, n ≥ 2` under `IsStrictWeaklyNArySPrimary`
(`comap_map_mkHom_eq_colon_union_zero`), while Theorems 3.16 and 3.17 hold for all `m, n ≥ 2` in
the strict formulation and at `n = 2` in the existential formulation. In `Errata.lean`, the
existential contraction claim in Theorem 3.13(ii) (even for `n = 2`) and the `(i) → (ii)`
existential product direction in Theorems 3.16 and 3.17 for `n ≥ 3` are refuted.
-/

public section

namespace Papers.arxiv_2408_01758

open CanonicalNAryHypergroup CommKrasnerMNHyperring _root_.MNHyperideal

/-! ### Section 1: Saturation Equivalence in Fractions (Theorem 3.11) -/

section SaturationEquivalence

variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {Q : _root_.MNHyperideal A} {S : Set A}

/-- Unconditional saturation equivalence (Theorem 3.11, existential): for an `n`-ary
multiplicative set `S` with `1 ∈ S`, `Q` is weakly `n`-ary `S`-primary if and only if it is
weakly `n`-ary `(LocalizationMN.saturation hS h1)`-primary. -/
theorem isWeaklyNArySPrimary_iff_saturation (hS : IsNAryMultiplicative S) (h1 : (1 : A) ∈ S) :
    IsWeaklyNArySPrimary Q S ↔
      IsWeaklyNArySPrimary Q (LocalizationMN.saturation hS h1) := by
  constructor
  · intro hQ
    rcases isWeaklyNArySPrimary_iff.mp hQ with ⟨hdisj, s, hs, hQ'⟩
    exact isWeaklyNArySPrimary_iff.mpr
      ⟨LocalizationMN.disjoint_saturation_of_disjoint hS h1 hdisj, s,
        LocalizationMN.subset_saturation hS h1 hs, hQ'⟩
  · exact isWeaklyNArySPrimary_of_subset
      (LocalizationMN.subset_saturation hS h1) hS
      (LocalizationMN.saturation_isNAryMultiplicative hS h1)
      (fun _ hs ↦ LocalizationMN.exists_nary_mul_mem_of_mem_saturation hS h1 hs)

/-- Unconditional saturation equivalence (Theorem 3.11, strict): for an `n`-ary multiplicative set
`S` with `1 ∈ S`, `Q` is strictly weakly `n`-ary `S`-primary if and only if it is strictly weakly
`n`-ary `(LocalizationMN.saturation hS h1)`-primary. -/
theorem isStrictWeaklyNArySPrimary_iff_saturation (hS : IsNAryMultiplicative S)
    (h1 : (1 : A) ∈ S) :
    IsStrictWeaklyNArySPrimary Q S ↔
      IsStrictWeaklyNArySPrimary Q (LocalizationMN.saturation hS h1) := by
  constructor
  · intro hQ
    rcases isStrictWeaklyNArySPrimary_iff.mp hQ with ⟨hdisj, s, hs, hQ'⟩
    exact isStrictWeaklyNArySPrimary_iff.mpr
      ⟨LocalizationMN.disjoint_saturation_of_disjoint hS h1 hdisj, s,
        LocalizationMN.subset_saturation hS h1 hs, hQ'⟩
  · exact isStrictWeaklyNArySPrimary_of_subset
      (LocalizationMN.subset_saturation hS h1) hS
      (LocalizationMN.saturation_isNAryMultiplicative hS h1)
      (fun _ hs ↦ LocalizationMN.exists_nary_mul_mem_of_mem_saturation hS h1 hs)

/-- Preimage in `A` of the invertible elements of `LocalizationMN hS h1` under `mkHom hS h1`. -/
def invertiblePreimage (hS : IsNAryMultiplicative S) (h1 : (1 : A) ∈ S)
    [IsLocalizableZeroUnique S] : Set A :=
  {x : A | IsInvertibleElem (LocalizationMN.mkHom hS h1 x)}

/-- Membership characterization for `invertiblePreimage`. -/
@[simp, grind =] theorem mem_invertiblePreimage_iff (hS : IsNAryMultiplicative S)
    (h1 : (1 : A) ∈ S) [IsLocalizableZeroUnique S] (x : A) :
    x ∈ invertiblePreimage hS h1 ↔ IsInvertibleElem (LocalizationMN.mkHom hS h1 x) := Iff.rfl

/-- Definitional unfolding of `invertiblePreimage`. -/
lemma invertiblePreimage_def (hS : IsNAryMultiplicative S) (h1 : (1 : A) ∈ S)
    [IsLocalizableZeroUnique S] :
    invertiblePreimage hS h1 =
      {x : A | IsInvertibleElem (LocalizationMN.mkHom hS h1 x)} :=
  Set.ext fun x ↦ mem_invertiblePreimage_iff hS h1 x

/-- Under `[IsLocalizableZeroUnique S]`, `invertiblePreimage hS h1` coincides with
`LocalizationMN.saturation hS h1`. -/
theorem invertiblePreimage_eq_saturation (hS : IsNAryMultiplicative S) (h1 : (1 : A) ∈ S)
    [IsLocalizableZeroUnique S] :
    invertiblePreimage hS h1 = LocalizationMN.saturation hS h1 := by
  ext x
  rw [mem_invertiblePreimage_iff, isInvertibleElem_iff, LocalizationMN.mkHom_apply,
    LocalizationMN.saturation_def, Set.mem_ofPred_eq, LocalizationMN.isInvertible_iff]
  simp_rw [LocalizationMN.mulTwo_eq_locMulTwo]

/-- `invertiblePreimage hS h1` is an `n`-ary multiplicative subset of `A`. -/
theorem invertiblePreimage_isNAryMultiplicative (hS : IsNAryMultiplicative S) (h1 : (1 : A) ∈ S)
    [IsLocalizableZeroUnique S] :
    IsNAryMultiplicative (invertiblePreimage hS h1) :=
  (invertiblePreimage_eq_saturation hS h1).symm ▸
    LocalizationMN.saturation_isNAryMultiplicative hS h1

/-- Theorem 3.11 (existential, localized-hyperring formulation): under
`[IsLocalizableZeroUnique S]`, `Q` is weakly `n`-ary `S`-primary if and only if `Q` is weakly
`n`-ary `(invertiblePreimage hS h1)`-primary. -/
theorem isWeaklyNArySPrimary_iff_invertiblePreimage (hS : IsNAryMultiplicative S)
    (h1 : (1 : A) ∈ S) [IsLocalizableZeroUnique S] :
    IsWeaklyNArySPrimary Q S ↔ IsWeaklyNArySPrimary Q (invertiblePreimage hS h1) := by
  rw [invertiblePreimage_eq_saturation hS h1]
  exact isWeaklyNArySPrimary_iff_saturation hS h1

/-- Theorem 3.11 (strict, localized-hyperring formulation): under `[IsLocalizableZeroUnique S]`,
`Q` is strictly weakly `n`-ary `S`-primary if and only if `Q` is strictly weakly `n`-ary
`(invertiblePreimage hS h1)`-primary. -/
theorem isStrictWeaklyNArySPrimary_iff_invertiblePreimage (hS : IsNAryMultiplicative S)
    (h1 : (1 : A) ∈ S) [IsLocalizableZeroUnique S] :
    IsStrictWeaklyNArySPrimary Q S ↔
      IsStrictWeaklyNArySPrimary Q (invertiblePreimage hS h1) := by
  rw [invertiblePreimage_eq_saturation hS h1]
  exact isStrictWeaklyNArySPrimary_iff_saturation hS h1

end SaturationEquivalence

/-! ### Section 2: Extension and Contraction to `S₂⁻¹A` (Theorem 3.13) -/

section LocalizationExtensionContraction

variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {Q : _root_.MNHyperideal A} {S₁ S₂ : Set A}

/-- The fraction subset `S₂⁻¹S₁ = {s / t | s ∈ S₁, t ∈ S₂}` inside `LocalizationMN hS₂ h1₂`. -/
def fracMultiplicativeSet (hS₂ : IsNAryMultiplicative S₂) (h1₂ : (1 : A) ∈ S₂) (S₁ : Set A) :
    Set (LocalizationMN hS₂ h1₂) :=
  {z | ∃ s ∈ S₁, ∃ t : S₂, z = LocalizationMN.mk hS₂ h1₂ s t}

/-- Membership characterization for `fracMultiplicativeSet`. -/
@[simp, grind =] theorem mem_fracMultiplicativeSet_iff (hS₂ : IsNAryMultiplicative S₂)
    (h1₂ : (1 : A) ∈ S₂) (S₁ : Set A) (z : LocalizationMN hS₂ h1₂) :
    z ∈ fracMultiplicativeSet hS₂ h1₂ S₁ ↔
      ∃ s ∈ S₁, ∃ t : S₂, z = LocalizationMN.mk hS₂ h1₂ s t := Iff.rfl

/-- Definitional unfolding of `fracMultiplicativeSet`. -/
lemma fracMultiplicativeSet_def (hS₂ : IsNAryMultiplicative S₂) (h1₂ : (1 : A) ∈ S₂)
    (S₁ : Set A) :
    fracMultiplicativeSet hS₂ h1₂ S₁ =
      {z | ∃ s ∈ S₁, ∃ t : S₂, z = LocalizationMN.mk hS₂ h1₂ s t} :=
  Set.ext fun z ↦ mem_fracMultiplicativeSet_iff hS₂ h1₂ S₁ z

/-- The `S₂`-torsion zero saturation `0_{S₂} = {x : A | ∃ t ∈ S₂, mulTwo t x = 0}`. -/
def fracZeroSaturation (S₂ : Set A) : Set A :=
  {x : A | ∃ t ∈ S₂, mulTwo t x = 0}

/-- Membership characterization for `fracZeroSaturation`. -/
@[simp, grind =] theorem mem_fracZeroSaturation_iff (S₂ : Set A) (x : A) :
    x ∈ fracZeroSaturation S₂ ↔ ∃ t ∈ S₂, mulTwo t x = 0 := Iff.rfl

/-- Definitional unfolding of `fracZeroSaturation`. -/
lemma fracZeroSaturation_def (S₂ : Set A) :
    fracZeroSaturation S₂ = {x : A | ∃ t ∈ S₂, mulTwo t x = 0} :=
  Set.ext fun x ↦ mem_fracZeroSaturation_iff S₂ x

/-- Under `[IsLocalizableZeroUnique S₂]`, if `1 ∈ S₁` and `S₁` is `n`-ary multiplicative, then
`S₂⁻¹S₁` is an `n`-ary multiplicative subset of `LocalizationMN hS₂ (hsub h1₁)`. -/
theorem fracMultiplicativeSet_isNAryMultiplicative (hsub : S₁ ⊆ S₂)
    (hS₁ : IsNAryMultiplicative S₁) (hS₂ : IsNAryMultiplicative S₂) (h1₁ : (1 : A) ∈ S₁)
    [IsLocalizableZeroUnique S₂] :
    IsNAryMultiplicative (fracMultiplicativeSet hS₂ (hsub h1₁) S₁) := by
  let h1₂ : (1 : A) ∈ S₂ := hsub h1₁
  refine ⟨⟨1, 1, h1₁, ⟨1, h1₂⟩, rfl⟩, fun v hv ↦ ?_⟩
  choose s hsS₁ t hvt using hv
  refine ⟨hmul s, hS₁.2 s hsS₁, ⟨hmul fun i ↦ (t i).1, hS₂.2 _ fun i ↦ (t i).2⟩, ?_⟩
  change LocalizationMN.hmul hS₂ h1₂ v = _
  rw [show v = fun i ↦ LocalizationMN.mk hS₂ h1₂ (s i) (t i) from funext hvt,
    LocalizationMN.hmul_mk]

private lemma mk_eq_mul_cancel {S : Set A} (hS : IsNAryMultiplicative S) (h1 : (1 : A) ∈ S)
    (a : A) (d : S) {r : A} (hr : r ∈ S) :
    LocalizationMN.mk hS h1 a d =
      LocalizationMN.mk hS h1 (mulTwo r a)
        ⟨mulTwo r d.1, mulTwo_mem_of_one_mem hS h1 hr d.2⟩ := by
  rw [LocalizationMN.mk_eq_mk_iff]
  exact ⟨1, h1, by simp only [one_mulTwo]; rw [← mulTwo_assoc, mulTwo_comm a r, mulTwo_assoc]⟩

private lemma disjoint_map_mkHom_fracMultiplicativeSet (hsub : S₁ ⊆ S₂)
    (hS₂ : IsNAryMultiplicative S₂) (h1₂ : (1 : A) ∈ S₂) [IsLocalizableZeroUnique S₂]
    (hdisj : Disjoint (Q : Set A) S₂) :
    Disjoint ((_root_.MNHyperideal.map (LocalizationMN.mkHom hS₂ h1₂) Q :
        _root_.MNHyperideal (LocalizationMN hS₂ h1₂)) : Set (LocalizationMN hS₂ h1₂))
      (fracMultiplicativeSet hS₂ h1₂ S₁) := by
  rw [Set.disjoint_left]
  rintro z hzQ hzS
  rw [SetLike.mem_coe, LocalizationMN.mem_map_mkHom_iff] at hzQ
  rcases hzQ with ⟨a, haQ, u, rfl⟩
  rcases hzS with ⟨s, hsS₁, t, heq⟩
  obtain ⟨v, hvS₂, hveq⟩ := (LocalizationMN.mk_eq_mk_iff hS₂ h1₂).mp heq
  exact Set.disjoint_left.mp hdisj (Q.mulTwo_mem v (Q.mulTwo_mem_right t.1 haQ))
    (hveq ▸ mulTwo_mem_of_one_mem hS₂ h1₂ hvS₂
      (mulTwo_mem_of_one_mem hS₂ h1₂ (hsub hsS₁) u.2))

private lemma exists_mk_mul_mem (hS₂ : IsNAryMultiplicative S₂) (h1₂ : (1 : A) ∈ S₂)
    [IsLocalizableZeroUnique S₂] {Q : _root_.MNHyperideal A} {a : A} {T : S₂}
    (h0 : LocalizationMN.mk hS₂ h1₂ a T ≠ 0)
    (hQ : LocalizationMN.mk hS₂ h1₂ a T ∈
      _root_.MNHyperideal.map (LocalizationMN.mkHom hS₂ h1₂) Q) :
    ∃ r ∈ S₂, mulTwo r a ∈ Q ∧ mulTwo r a ≠ 0 := by
  rw [LocalizationMN.mem_map_mkHom_iff] at hQ
  rcases hQ with ⟨q, hqQ, u, hqeq⟩
  obtain ⟨v, hvS₂, hv_eq⟩ := (LocalizationMN.mk_eq_mk_iff hS₂ h1₂).mp hqeq
  refine ⟨mulTwo v u.1, mulTwo_mem_of_one_mem hS₂ h1₂ hvS₂ u.2, ?_, fun h0' ↦ h0 ?_⟩
  · rw [mulTwo_assoc, mulTwo_comm u.1 a, hv_eq]
    exact Q.mulTwo_mem v (Q.mulTwo_mem_right T.1 hqQ)
  · rw [LocalizationMN.mk_eq_zero_iff]
    exact ⟨mulTwo v u.1, mulTwo_mem_of_one_mem hS₂ h1₂ hvS₂ u.2, h0'⟩

/-- Theorem 3.13(i) (existential, all `2 ≤ m, 2 ≤ n`): under `[IsLocalizableZeroUnique S₂]`, if
`S₁ ⊆ S₂` with `1 ∈ S₁`, `Q` is disjoint from `S₂`, and `Q` is weakly `n`-ary `S₁`-primary,
then `S₂⁻¹Q` is weakly `n`-ary `S₂⁻¹S₁`-primary in `S₂⁻¹A`. -/
theorem map_mkHom_isWeaklyNArySPrimary (hsub : S₁ ⊆ S₂) (_hS₁ : IsNAryMultiplicative S₁)
    (hS₂ : IsNAryMultiplicative S₂) (h1₁ : (1 : A) ∈ S₁) [IsLocalizableZeroUnique S₂]
    (hdisj : Disjoint (Q : Set A) S₂) (hQ : IsWeaklyNArySPrimary Q S₁) :
    IsWeaklyNArySPrimary (_root_.MNHyperideal.map (LocalizationMN.mkHom hS₂ (hsub h1₁)) Q)
      (fracMultiplicativeSet hS₂ (hsub h1₁) S₁) := by
  let h1₂ : (1 : A) ∈ S₂ := hsub h1₁
  let φ := LocalizationMN.mkHom hS₂ h1₂
  rcases isWeaklyNArySPrimary_iff.mp hQ with ⟨_, s, hsS₁, hQs⟩
  refine isWeaklyNArySPrimary_iff.mpr
    ⟨disjoint_map_mkHom_fracMultiplicativeSet hsub hS₂ h1₂ hdisj,
      φ s, ⟨s, hsS₁, ⟨1, h1₂⟩, rfl⟩, fun z hz0 hzQ ↦ ?_⟩
  have hex_rep : ∀ i : Fin n, ∃ (a : A) (u : S₂), z i = LocalizationMN.mk hS₂ h1₂ a u :=
    fun i ↦ LocalizationMN.ind hS₂ h1₂ (fun a u ↦ ⟨a, u, rfl⟩) (z i)
  choose x t hz_rep using hex_rep
  let T : S₂ := ⟨hmul fun i ↦ (t i).1, hS₂.2 _ fun i ↦ (t i).2⟩
  have hzm : hmul z = LocalizationMN.mk hS₂ h1₂ (hmul x) T := by
    change LocalizationMN.hmul hS₂ h1₂ z = _
    rw [show z = fun i ↦ LocalizationMN.mk hS₂ h1₂ (x i) (t i) from funext hz_rep,
      LocalizationMN.hmul_mk]
  obtain ⟨r, hrS₂, hr_mem, hr_ne0⟩ := exists_mk_mul_mem hS₂ h1₂ (hzm ▸ hz0) (hzm ▸ hzQ)
  have hn : 2 ≤ n := two_le_mul A
  let i₀ : Fin n := ⟨0, by omega⟩
  let x' : Fin n → A := Function.update x i₀ (mulTwo r (x i₀))
  have hx'_mul : hmul x' = mulTwo r (hmul x) := by
    dsimp only [x']
    rw [hmul_update, mulTwo_assoc, ← hmul_update, Function.update_eq_self]
  obtain ⟨j, hjQ | hjR⟩ := hQs x' (hx'_mul ▸ hr_ne0) (hx'_mul ▸ hr_mem)
  · refine ⟨j, Or.inl ?_⟩
    rw [hz_rep j, LocalizationMN.mkHom_apply, LocalizationMN.mulTwo_eq_locMulTwo,
      LocalizationMN.mulTwo_mk]
    rcases eq_or_ne j i₀ with rfl | hji₀
    · have hjQ' : mulTwo r (mulTwo s (x i₀)) ∈ Q := by
        have hx'j : x' i₀ = mulTwo r (x i₀) := Function.update_self i₀ _ x
        rwa [hx'j, ← mulTwo_assoc, mulTwo_comm s r, mulTwo_assoc] at hjQ
      rw [mk_eq_mul_cancel hS₂ h1₂ _ _ hrS₂, LocalizationMN.mem_map_mkHom_iff]
      exact ⟨mulTwo r (mulTwo s (x i₀)), hjQ', _, rfl⟩
    · dsimp only [x'] at hjQ
      rw [Function.update_of_ne hji₀] at hjQ
      exact (LocalizationMN.mem_map_mkHom_iff hS₂ h1₂ Q _).mpr ⟨mulTwo s (x j), hjQ, _, rfl⟩
  · refine ⟨j, Or.inr ?_⟩
    rw [LocalizationMN.rad_map_mkHom]
    let t' : Fin n → S₂ := Function.update t j ⟨1, h1₂⟩
    let T' : S₂ := ⟨hmul fun i ↦ (t' i).1, hS₂.2 _ fun i ↦ (t' i).2⟩
    have hupd_z : Function.update z j (φ s) =
        fun i ↦ LocalizationMN.mk hS₂ h1₂ (Function.update x j s i) (t' i) := funext fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp [t', φ, LocalizationMN.mkHom_apply]
      · simp [t', hz_rep, hij]
    have hhmul_upd : hmul (Function.update z j (φ s)) =
        LocalizationMN.mk hS₂ h1₂ (hmul (Function.update x j s)) T' := by
      change LocalizationMN.hmul hS₂ h1₂ (Function.update z j (φ s)) = _
      rw [hupd_z, LocalizationMN.hmul_mk]
    rw [hhmul_upd]
    rcases eq_or_ne j i₀ with rfl | hji₀
    · dsimp only [x'] at hjR
      rw [Function.update_idem] at hjR
      exact (LocalizationMN.mem_map_mkHom_iff hS₂ h1₂ Q.rad _).mpr
        ⟨hmul (Function.update x i₀ s), hjR, T', rfl⟩
    · have hupd_eq : Function.update x' j s =
          Function.update (Function.update x j s) i₀
            (mulTwo r (Function.update x j s i₀)) := funext fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simp [hji₀]
        · by_cases hki₀ : k = i₀
          · subst hki₀; simp [x', hkj]
          · simp [x', hkj, hki₀]
      have hjR' : mulTwo r (hmul (Function.update x j s)) ∈ Q.rad := by
        rwa [hupd_eq, hmul_update, mulTwo_assoc, ← hmul_update, Function.update_eq_self] at hjR
      rw [mk_eq_mul_cancel hS₂ h1₂ _ T' hrS₂, LocalizationMN.mem_map_mkHom_iff]
      exact ⟨mulTwo r (hmul (Function.update x j s)), hjR', _, rfl⟩

/-- Theorem 3.13(i) (strict, all `2 ≤ m, 2 ≤ n`): under `[IsLocalizableZeroUnique S₂]`, if
`S₁ ⊆ S₂` with `1 ∈ S₁`, `Q` is disjoint from `S₂`, and `Q` is strictly weakly `n`-ary
`S₁`-primary, then `S₂⁻¹Q` is strictly weakly `n`-ary `S₂⁻¹S₁`-primary in `S₂⁻¹A`. -/
theorem map_mkHom_isStrictWeaklyNArySPrimary (hsub : S₁ ⊆ S₂) (_hS₁ : IsNAryMultiplicative S₁)
    (hS₂ : IsNAryMultiplicative S₂) (h1₁ : (1 : A) ∈ S₁) [IsLocalizableZeroUnique S₂]
    (hdisj : Disjoint (Q : Set A) S₂) (hQ : IsStrictWeaklyNArySPrimary Q S₁) :
    IsStrictWeaklyNArySPrimary
      (_root_.MNHyperideal.map (LocalizationMN.mkHom hS₂ (hsub h1₁)) Q)
      (fracMultiplicativeSet hS₂ (hsub h1₁) S₁) := by
  let h1₂ : (1 : A) ∈ S₂ := hsub h1₁
  rcases isStrictWeaklyNArySPrimary_iff_mulTwo.mp hQ with ⟨_, s, hsS₁, hQs⟩
  refine isStrictWeaklyNArySPrimary_iff_mulTwo.mpr
    ⟨disjoint_map_mkHom_fracMultiplicativeSet hsub hS₂ h1₂ hdisj,
      LocalizationMN.mkHom hS₂ h1₂ s, ⟨s, hsS₁, ⟨1, h1₂⟩, rfl⟩, fun z₁ z₂ hz0 hzQ ↦ ?_⟩
  refine LocalizationMN.ind hS₂ h1₂ (fun x₁ t₁ ↦ ?_) z₁ hz0 hzQ
  intro hz0 hzQ
  refine LocalizationMN.ind hS₂ h1₂ (fun x₂ t₂ ↦ ?_) z₂ hz0 hzQ
  intro hz0 hzQ
  rw [LocalizationMN.mulTwo_eq_locMulTwo, LocalizationMN.mulTwo_mk] at hz0 hzQ
  obtain ⟨r, hrS₂, hr_mem, hr_ne0⟩ := exists_mk_mul_mem hS₂ h1₂ hz0 hzQ
  rw [← mulTwo_assoc] at hr_mem hr_ne0
  rcases hQs (mulTwo r x₁) x₂ hr_ne0 hr_mem with h1 | h2
  · refine Or.inl ?_
    rw [LocalizationMN.mkHom_apply, LocalizationMN.mulTwo_eq_locMulTwo, LocalizationMN.mulTwo_mk,
      mk_eq_mul_cancel hS₂ h1₂ _ _ hrS₂, LocalizationMN.mem_map_mkHom_iff]
    exact ⟨mulTwo r (mulTwo s x₁), by rwa [← mulTwo_assoc, mulTwo_comm r s, mulTwo_assoc], _, rfl⟩
  · refine Or.inr ?_
    rw [LocalizationMN.rad_map_mkHom, LocalizationMN.mkHom_apply,
      LocalizationMN.mulTwo_eq_locMulTwo, LocalizationMN.mulTwo_mk,
      LocalizationMN.mem_map_mkHom_iff]
    exact ⟨mulTwo s x₂, h2, _, rfl⟩

/-- Theorem 3.13(ii) (sharp repair under `IsStrictWeaklyNArySPrimary`, all `2 ≤ m, 2 ≤ n`):
under `[IsLocalizableZeroUnique S₂]`, if `S₁ ⊆ S₂` with `1 ∈ S₁`, `Q` is disjoint from `S₂`,
and `Q` is strictly weakly `n`-ary `S₁`-primary, then `(S₂⁻¹Q) ∩ A = (Q : s) ∪ 0_{S₂}` for
some `s ∈ S₁`. -/
theorem comap_map_mkHom_eq_colon_union_zero (hsub : S₁ ⊆ S₂) (_hS₁ : IsNAryMultiplicative S₁)
    (hS₂ : IsNAryMultiplicative S₂) (h1₁ : (1 : A) ∈ S₁) [IsLocalizableZeroUnique S₂]
    (hdisj : Disjoint (Q : Set A) S₂) (hQ : IsStrictWeaklyNArySPrimary Q S₁) :
    ∃ s ∈ S₁,
      (((_root_.MNHyperideal.map (LocalizationMN.mkHom hS₂ (hsub h1₁)) Q).comap
        (LocalizationMN.mkHom hS₂ (hsub h1₁)) : _root_.MNHyperideal A) : Set A) =
        (Q.colon s : Set A) ∪ fracZeroSaturation S₂ := by
  let h1₂ : (1 : A) ∈ S₂ := hsub h1₁
  rcases isStrictWeaklyNArySPrimary_iff_mulTwo.mp hQ with ⟨_, s, hsS₁, hQs⟩
  refine ⟨s, hsS₁, Set.ext fun x ↦ ?_⟩
  rw [SetLike.mem_coe, LocalizationMN.mem_comap_map_mkHom_iff, Set.mem_union, SetLike.mem_coe,
    mem_colon_iff, mem_fracZeroSaturation_iff]
  constructor
  · rintro ⟨t, htS₂, htxQ⟩
    by_cases htx0 : mulTwo t x = 0
    · exact Or.inr ⟨t, htS₂, htx0⟩
    · rcases hQs x t (fun h0 ↦ htx0 (mulTwo_comm t x ▸ h0)) (mulTwo_comm t x ▸ htxQ) with
        hsxQ | hstR
      · exact Or.inl (mulTwo_comm s x ▸ hsxQ)
      · exact absurd (mulTwo_mem_of_one_mem hS₂ h1₂ (hsub hsS₁) htS₂)
          (Set.disjoint_left.mp (disjoint_rad_of_disjoint hS₂ hdisj) hstR)
  · rintro (hcol | ⟨t, htS₂, htx0⟩)
    · exact ⟨s, hsub hsS₁, mulTwo_comm x s ▸ hcol⟩
    · exact ⟨t, htS₂, htx0 ▸ Q.zero_mem⟩

end LocalizationExtensionContraction

/-! ### Section 3: Monomorphisms and Subhyperrings (Theorem 3.14 & Corollary 3.15) -/

section MonomorphismAndSubhyperring

variable {A A₁ A₂ : Type*} {m n : ℕ}
  [CommKrasnerMNHyperring A m n] [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]

/-- Disjointness of a hyperideal `Q₂` from `ψ '' S` entails `0 ∉ ψ '' S`. -/
theorem zero_not_mem_image_of_disjoint (ψ : MNHyperringHom A₁ A₂) {Q₂ : _root_.MNHyperideal A₂}
    {S : Set A₁} (hdisj : Disjoint (Q₂ : Set A₂) (ψ '' S)) : (0 : A₂) ∉ ψ '' S :=
  fun h0 ↦ Set.disjoint_left.mp hdisj Q₂.zero_mem h0

private lemma comap_disjoint (ψ : MNHyperringHom A₁ A₂) {Q₂ : _root_.MNHyperideal A₂}
    {S : Set A₁} (hdisj : Disjoint (Q₂ : Set A₂) (ψ '' S)) :
    Disjoint ((Q₂.comap ψ : _root_.MNHyperideal A₁) : Set A₁) S :=
  Set.disjoint_left.mpr fun x hxQ hxS ↦
    Set.disjoint_left.mp hdisj ((mem_comap ψ Q₂ x).mp hxQ) ⟨x, hxS, rfl⟩

private lemma comap_branch (ψ : MNHyperringHom A₁ A₂) {Q₂ : _root_.MNHyperideal A₂}
    {s : A₁} {a : Fin n → A₁} {i : Fin n}
    (h : mulTwo (ψ s) ((ψ ∘ a) i) ∈ Q₂ ∨
      hmul (Function.update (ψ ∘ a) i (ψ s)) ∈ Q₂.rad) :
    mulTwo s (a i) ∈ Q₂.comap ψ ∨ hmul (Function.update a i s) ∈ (Q₂.comap ψ).rad := by
  rcases h with hQ | hR
  · refine Or.inl ((mem_comap ψ Q₂ _).mpr ?_)
    rw [ψ.map_mulTwo]
    exact hQ
  · refine Or.inr ?_
    rw [comap_rad, mem_comap, ψ.map_hmul]
    have hcomp : ψ ∘ Function.update a i s = Function.update (ψ ∘ a) i (ψ s) :=
      funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
    rwa [hcomp]

/-- Theorem 3.14 (existential): contraction of a weakly `n`-ary `(ψ '' S)`-primary hyperideal
along an injective strong homomorphism `ψ` is weakly `n`-ary `S`-primary. -/
theorem comap_isWeaklyNArySPrimary (ψ : MNHyperringHom A₁ A₂) (hψ : Function.Injective ψ)
    {Q₂ : _root_.MNHyperideal A₂} {S : Set A₁} (hQ₂ : IsWeaklyNArySPrimary Q₂ (ψ '' S)) :
    IsWeaklyNArySPrimary (Q₂.comap ψ) S := by
  rcases isWeaklyNArySPrimary_iff.mp hQ₂ with ⟨hdisj, _, ⟨s, hsS, rfl⟩, hQ₂'⟩
  refine isWeaklyNArySPrimary_iff.mpr ⟨comap_disjoint ψ hdisj, s, hsS, fun a ha0 haQ ↦ ?_⟩
  obtain ⟨i, hi⟩ := hQ₂' (ψ ∘ a)
    (by rw [← ψ.map_hmul]; exact fun h0 ↦ ha0 (hψ (h0.trans ψ.map_zero.symm)))
    (by rw [← ψ.map_hmul]; exact (mem_comap ψ Q₂ _).mp haQ)
  exact ⟨i, comap_branch ψ hi⟩

/-- Theorem 3.14 (strict): contraction of a strictly weakly `n`-ary `(ψ '' S)`-primary hyperideal
along an injective strong homomorphism `ψ` is strictly weakly `n`-ary `S`-primary. -/
theorem comap_isStrictWeaklyNArySPrimary (ψ : MNHyperringHom A₁ A₂) (hψ : Function.Injective ψ)
    {Q₂ : _root_.MNHyperideal A₂} {S : Set A₁}
    (hQ₂ : IsStrictWeaklyNArySPrimary Q₂ (ψ '' S)) :
    IsStrictWeaklyNArySPrimary (Q₂.comap ψ) S := by
  rcases isStrictWeaklyNArySPrimary_iff.mp hQ₂ with ⟨hdisj, _, ⟨s, hsS, rfl⟩, hQ₂'⟩
  refine isStrictWeaklyNArySPrimary_iff.mpr ⟨comap_disjoint ψ hdisj, s, hsS, fun a ha0 haQ i ↦ ?_⟩
  exact comap_branch ψ (hQ₂' (ψ ∘ a)
    (by rw [← ψ.map_hmul]; exact fun h0 ↦ ha0 (hψ (h0.trans ψ.map_zero.symm)))
    (by rw [← ψ.map_hmul]; exact (mem_comap ψ Q₂ _).mp haQ) i)

/-- Corollary 3.15 (existential, subset of `B`): if `Q₂` is weakly `n`-ary
`(B.subtype '' S)`-primary in `A`, then `Q₂.comap B.subtype` is weakly `n`-ary `S`-primary in
`B`. -/
theorem subhyperring_comap_isWeaklyNArySPrimary (B : MNSubhyperring A)
    {Q₂ : _root_.MNHyperideal A} {S : Set B}
    (hQ₂ : IsWeaklyNArySPrimary Q₂ (B.subtype '' S)) :
    IsWeaklyNArySPrimary (Q₂.comap B.subtype) S :=
  comap_isWeaklyNArySPrimary B.subtype B.subtype_injective hQ₂

/-- Corollary 3.15 (strict, subset of `B`): if `Q₂` is strictly weakly `n`-ary
`(B.subtype '' S)`-primary in `A`, then `Q₂.comap B.subtype` is strictly weakly `n`-ary
`S`-primary in `B`. -/
theorem subhyperring_comap_isStrictWeaklyNArySPrimary (B : MNSubhyperring A)
    {Q₂ : _root_.MNHyperideal A} {S : Set B}
    (hQ₂ : IsStrictWeaklyNArySPrimary Q₂ (B.subtype '' S)) :
    IsStrictWeaklyNArySPrimary (Q₂.comap B.subtype) S :=
  comap_isStrictWeaklyNArySPrimary B.subtype B.subtype_injective hQ₂

private lemma subtype_image_preimage_eq (B : MNSubhyperring A) {S : Set A}
    (hSB : S ⊆ (B : Set A)) :
    B.subtype '' (B.subtype ⁻¹' S) = S := by
  ext x
  simp only [Set.mem_image, Set.mem_preimage, MNSubhyperring.subtype_apply, Subtype.exists]
  exact ⟨fun ⟨_, _, haS, rfl⟩ ↦ haS, fun hxS ↦ ⟨x, hSB hxS, hxS, rfl⟩⟩

/-- Corollary 3.15 (existential, `S ⊆ B`): if `S ⊆ (B : Set A)` and `Q₂` is weakly `n`-ary
`S`-primary in `A`, then `Q₂.comap B.subtype` is weakly `n`-ary `(B.subtype ⁻¹' S)`-primary in
`B`. -/
theorem subhyperring_preimage_isWeaklyNArySPrimary (B : MNSubhyperring A)
    {Q₂ : _root_.MNHyperideal A} {S : Set A} (hSB : S ⊆ (B : Set A))
    (hQ₂ : IsWeaklyNArySPrimary Q₂ S) :
    IsWeaklyNArySPrimary (Q₂.comap B.subtype) (B.subtype ⁻¹' S) := by
  have hQ₂' : IsWeaklyNArySPrimary Q₂ (B.subtype '' (B.subtype ⁻¹' S)) := by
    rwa [subtype_image_preimage_eq B hSB]
  exact subhyperring_comap_isWeaklyNArySPrimary B hQ₂'

/-- Corollary 3.15 (strict, `S ⊆ B`): if `S ⊆ (B : Set A)` and `Q₂` is strictly weakly `n`-ary
`S`-primary in `A`, then `Q₂.comap B.subtype` is strictly weakly `n`-ary `(B.subtype ⁻¹' S)`-primary
in `B`. -/
theorem subhyperring_preimage_isStrictWeaklyNArySPrimary (B : MNSubhyperring A)
    {Q₂ : _root_.MNHyperideal A} {S : Set A} (hSB : S ⊆ (B : Set A))
    (hQ₂ : IsStrictWeaklyNArySPrimary Q₂ S) :
    IsStrictWeaklyNArySPrimary (Q₂.comap B.subtype) (B.subtype ⁻¹' S) := by
  have hQ₂' : IsStrictWeaklyNArySPrimary Q₂ (B.subtype '' (B.subtype ⁻¹' S)) := by
    rwa [subtype_image_preimage_eq B hSB]
  exact subhyperring_comap_isStrictWeaklyNArySPrimary B hQ₂'

end MonomorphismAndSubhyperring

/-! ### Section 4: Binary Cartesian Products (Theorem 3.16) -/

section BinaryProducts

private lemma mulTwo_prod {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] (p q : A₁ × A₂) :
    mulTwo p q = (mulTwo p.1 q.1, mulTwo p.2 q.2) := by
  rw [mulTwo_def, hmul_prod, mulTwo_def, mulTwo_def]
  refine Prod.ext (congrArg hmul (funext fun i ↦ ?_)) (congrArg hmul (funext fun i ↦ ?_)) <;>
    · simp only [NAry.twoSlot_apply]; split_ifs <;> rfl

private lemma update_twoSlot_zero {A : Type*} [One A] (k : ℕ) (hk : 0 < k) (a b s : A) :
    Function.update (NAry.twoSlot k a b 1) ⟨0, hk⟩ s = NAry.twoSlot k s b 1 := by
  ext j; rw [NAry.twoSlot_apply]
  rcases eq_or_ne j ⟨0, hk⟩ with rfl | hj
  · simp
  · have hj' : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    rw [Function.update_of_ne hj, NAry.twoSlot_apply]; simp [hj']

private lemma update_twoSlot2_one {A : Type*} [One A] (a b s : A) :
    Function.update (NAry.twoSlot 2 a b 1) ⟨1, by omega⟩ s = NAry.twoSlot 2 a s 1 := by
  ext j; rw [NAry.twoSlot_apply]
  rcases eq_or_ne j ⟨1, by omega⟩ with rfl | hj
  · simp
  · have hjlt := j.isLt
    have hjne : j.val ≠ 1 := fun h ↦ hj (Fin.ext h)
    have hj0 : j.val = 0 := by omega
    rw [Function.update_of_ne hj, NAry.twoSlot_apply]; simp [hj0]

private lemma fin2_eq_twoSlot {A : Type*} [One A] (v : Fin 2 → A) :
    v = NAry.twoSlot 2 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) 1 := by
  ext j; rw [NAry.twoSlot_apply]
  rcases eq_or_ne j.val 0 with hj0 | hj0
  · simp [(Fin.ext hj0 : j = ⟨0, by omega⟩)]
  · have hj1 : j.val = 1 := by omega
    simp [(Fin.ext hj1 : j = ⟨1, by omega⟩)]

/-- For binary multiplication (`n = 2`), a hyperideal `Q` is `2`-ary `S`-primary if and only if
`Disjoint (Q : Set A) S` and there exists `s ∈ S` such that `mulTwo a b ∈ Q` implies
`mulTwo s a ∈ Q.rad ∨ mulTwo s b ∈ Q.rad`. -/
theorem isNArySPrimary_iff_mulTwo_of_eq_two {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
    {Q : _root_.MNHyperideal A} {S : Set A} (hn : n = 2) :
    Q.IsNArySPrimary S ↔
      Disjoint (Q : Set A) S ∧
        ∃ s ∈ S, ∀ a b : A, mulTwo a b ∈ Q → mulTwo s a ∈ Q.rad ∨ mulTwo s b ∈ Q.rad := by
  subst hn
  refine ⟨fun ⟨hdisj, s, hs, h⟩ ↦ ⟨hdisj, s, hs, fun a b habQ ↦ ?_⟩,
    fun ⟨hdisj, s, hs, h2⟩ ↦ ⟨hdisj, s, hs, fun v hvQ ↦ ?_⟩⟩
  · obtain ⟨i, hi⟩ := h (NAry.twoSlot 2 a b 1) (mulTwo_def a b ▸ habQ)
    rcases eq_or_ne i.val 0 with hi0 | hi0
    · rw [(Fin.ext hi0 : i = ⟨0, by omega⟩), NAry.twoSlot_mk_zero, update_twoSlot_zero,
        ← mulTwo_def] at hi
      exact hi.imp (fun ha ↦ le_rad Q ha) id
    · have hi1 : i.val = 1 := by omega
      rw [(Fin.ext hi1 : i = ⟨1, by omega⟩), NAry.twoSlot_mk_one, update_twoSlot2_one,
        ← mulTwo_def, mulTwo_comm a s] at hi
      exact hi.elim (fun hb ↦ Or.inr (le_rad Q hb)) Or.inl
  · have hmulQ : mulTwo (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) ∈ Q := by
      rw [mulTwo_def, ← fin2_eq_twoSlot v]; exact hvQ
    rcases h2 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) hmulQ with h0 | h1
    · refine ⟨⟨1, by omega⟩, Or.inr ?_⟩
      have hupd : Function.update v ⟨1, by omega⟩ s = NAry.twoSlot 2 (v ⟨0, by omega⟩) s 1 := by
        conv_lhs => rw [fin2_eq_twoSlot v]
        exact update_twoSlot2_one _ _ _
      rwa [hupd, ← mulTwo_def, mulTwo_comm _ s]
    · refine ⟨⟨0, by omega⟩, Or.inr ?_⟩
      have hupd : Function.update v ⟨0, by omega⟩ s = NAry.twoSlot 2 s (v ⟨1, by omega⟩) 1 := by
        conv_lhs => rw [fin2_eq_twoSlot v]
        exact update_twoSlot_zero 2 (by omega) _ _ s
      rwa [hupd, ← mulTwo_def]

private lemma tfae_three {P₁ P₂ P₃ : Prop}
    (h12 : P₁ → P₂) (h23 : P₂ → P₃) (h31 : P₃ → P₁) : List.TFAE [P₁, P₂, P₃] := by
  refine List.tfae_of_forall (b := P₁) fun a ha ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h ↦ h31 (h23 h), h12⟩
  · exact ⟨h31, fun h ↦ h23 (h12 h)⟩

private lemma exists_ne_zero_of_ne_bot {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
    {Q : _root_.MNHyperideal A} (hQ : Q ≠ ⊥) : ∃ x : A, x ∈ Q ∧ x ≠ 0 := by
  by_contra hnot; push Not at hnot
  exact hQ (le_antisymm (fun x hx ↦ mem_bot.mpr (hnot x hx)) bot_le)

private lemma mpow_mem_inter_of_mem_rad {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
    {Q : _root_.MNHyperideal A} {S : Set A} (hS : IsNAryMultiplicative S)
    {s : A} (hsR : s ∈ Q.rad) (hsS : s ∈ S) : ((Q : Set A) ∩ S).Nonempty := by
  obtain ⟨u, _, huQ⟩ := mem_rad_iff.mp hsR
  have hn : 2 ≤ n := two_le_mul A
  have hu_le : u ≤ u * (n - 1) + 1 :=
    le_trans (by simpa using Nat.mul_le_mul_left u (by omega : 1 ≤ n - 1)) (Nat.le_succ _)
  exact ⟨mpow s (u * (n - 1) + 1), Q.mpow_mem_of_le hu_le huQ,
    mpow_mem_of_isNAryMultiplicative hS hsS u⟩

section ProdTheorems

variable {A₁ A₂ : Type*} {m n : ℕ}
  [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
variable {Q₁ : _root_.MNHyperideal A₁} {Q₂ : _root_.MNHyperideal A₂}
variable {S₁ : Set A₁} {S₂ : Set A₂}

/-- Sufficient condition `(ii_left) → (iii)` in Theorem 3.16 (strict, all `2 ≤ m, 2 ≤ n`):
if `Q₁` is strictly `n`-ary `S₁`-primary and `Q₂` meets `S₂`, then `Q₁.prod Q₂` is strictly
`n`-ary `(S₁ ×ˢ S₂)`-primary. -/
theorem prod_isStrictNArySPrimary_of_left (hQ₁ : Q₁.IsStrictNArySPrimary S₁)
    (h₂ : ((Q₂ : Set A₂) ∩ S₂).Nonempty) :
    (Q₁.prod Q₂).IsStrictNArySPrimary (S₁ ×ˢ S₂) := by
  rcases isStrictNArySPrimary_iff_mulTwo.mp hQ₁ with ⟨hdisj, s₁, hs₁S, hQ₁'⟩
  rcases h₂ with ⟨s₂, hs₂Q, hs₂S⟩
  refine isStrictNArySPrimary_iff_mulTwo.mpr
    ⟨Set.disjoint_left.mpr fun p hpQ hpS ↦
        Set.disjoint_left.mp hdisj ((mem_prod Q₁ Q₂ p).mp hpQ).1 hpS.1,
      (s₁, s₂), ⟨hs₁S, hs₂S⟩, fun a b hab ↦ ?_⟩
  rw [mulTwo_prod, mem_prod] at hab
  rcases hQ₁' a.1 b.1 hab.1 with ha | hb
  · exact Or.inl (by rw [mulTwo_prod, mem_prod]; exact ⟨ha, Q₂.mulTwo_mem_right a.2 hs₂Q⟩)
  · exact Or.inr (by
      rw [rad_prod, mulTwo_prod, mem_prod]
      exact ⟨hb, le_rad Q₂ (Q₂.mulTwo_mem_right b.2 hs₂Q)⟩)

/-- Sufficient condition `(ii_right) → (iii)` in Theorem 3.16 (strict, all `2 ≤ m, 2 ≤ n`):
if `Q₂` is strictly `n`-ary `S₂`-primary and `Q₁` meets `S₁`, then `Q₁.prod Q₂` is strictly
`n`-ary `(S₁ ×ˢ S₂)`-primary. -/
theorem prod_isStrictNArySPrimary_of_right (hQ₂ : Q₂.IsStrictNArySPrimary S₂)
    (h₁ : ((Q₁ : Set A₁) ∩ S₁).Nonempty) :
    (Q₁.prod Q₂).IsStrictNArySPrimary (S₁ ×ˢ S₂) := by
  rcases isStrictNArySPrimary_iff_mulTwo.mp hQ₂ with ⟨hdisj, s₂, hs₂S, hQ₂'⟩
  rcases h₁ with ⟨s₁, hs₁Q, hs₁S⟩
  refine isStrictNArySPrimary_iff_mulTwo.mpr
    ⟨Set.disjoint_left.mpr fun p hpQ hpS ↦
        Set.disjoint_left.mp hdisj ((mem_prod Q₁ Q₂ p).mp hpQ).2 hpS.2,
      (s₁, s₂), ⟨hs₁S, hs₂S⟩, fun a b hab ↦ ?_⟩
  rw [mulTwo_prod, mem_prod] at hab
  rcases hQ₂' a.2 b.2 hab.2 with ha | hb
  · exact Or.inl (by rw [mulTwo_prod, mem_prod]; exact ⟨Q₁.mulTwo_mem_right a.1 hs₁Q, ha⟩)
  · exact Or.inr (by
      rw [rad_prod, mulTwo_prod, mem_prod]
      exact ⟨le_rad Q₁ (Q₁.mulTwo_mem_right b.1 hs₁Q), hb⟩)

/-- Sufficient condition `(ii_left) → (iii)` in Theorem 3.16 (existential, all `2 ≤ m, 2 ≤ n`):
if `Q₁` is `n`-ary `S₁`-primary and `Q₂` meets `S₂`, then `Q₁.prod Q₂` is `n`-ary
`(S₁ ×ˢ S₂)`-primary. -/
theorem prod_isNArySPrimary_of_left (hQ₁ : Q₁.IsNArySPrimary S₁)
    (h₂ : ((Q₂ : Set A₂) ∩ S₂).Nonempty) :
    (Q₁.prod Q₂).IsNArySPrimary (S₁ ×ˢ S₂) := by
  rcases hQ₁ with ⟨hdisj, s₁, hs₁S, hQ₁'⟩
  rcases h₂ with ⟨s₂, hs₂Q, hs₂S⟩
  refine ⟨Set.disjoint_left.mpr fun p hpQ hpS ↦
      Set.disjoint_left.mp hdisj ((mem_prod Q₁ Q₂ p).mp hpQ).1 hpS.1,
    (s₁, s₂), ⟨hs₁S, hs₂S⟩, fun v hv ↦ ?_⟩
  rw [hmul_prod, mem_prod] at hv
  obtain ⟨i, hQvi | hRad⟩ := hQ₁' (fun j ↦ (v j).1) hv.1
  · exact ⟨i, Or.inl (by rw [mulTwo_prod, mem_prod]; exact ⟨hQvi, Q₂.mulTwo_mem_right _ hs₂Q⟩)⟩
  · refine ⟨i, Or.inr ?_⟩
    rw [rad_prod, hmul_prod, mem_prod]
    have h1 : (fun j ↦ (Function.update v i (s₁, s₂) j).1) =
        Function.update (fun j ↦ (v j).1) i s₁ :=
      funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
    have h2 : (fun j ↦ (Function.update v i (s₁, s₂) j).2) =
        Function.update (fun j ↦ (v j).2) i s₂ :=
      funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
    rw [h1, h2]
    exact ⟨hRad, le_rad Q₂ (Q₂.hmul_mem i _ (by rw [Function.update_self]; exact hs₂Q))⟩

/-- Sufficient condition `(ii_right) → (iii)` in Theorem 3.16 (existential, all `2 ≤ m, 2 ≤ n`):
if `Q₂` is `n`-ary `S₂`-primary and `Q₁` meets `S₁`, then `Q₁.prod Q₂` is `n`-ary
`(S₁ ×ˢ S₂)`-primary. -/
theorem prod_isNArySPrimary_of_right (hQ₂ : Q₂.IsNArySPrimary S₂)
    (h₁ : ((Q₁ : Set A₁) ∩ S₁).Nonempty) :
    (Q₁.prod Q₂).IsNArySPrimary (S₁ ×ˢ S₂) := by
  rcases hQ₂ with ⟨hdisj, s₂, hs₂S, hQ₂'⟩
  rcases h₁ with ⟨s₁, hs₁Q, hs₁S⟩
  refine ⟨Set.disjoint_left.mpr fun p hpQ hpS ↦
      Set.disjoint_left.mp hdisj ((mem_prod Q₁ Q₂ p).mp hpQ).2 hpS.2,
    (s₁, s₂), ⟨hs₁S, hs₂S⟩, fun v hv ↦ ?_⟩
  rw [hmul_prod, mem_prod] at hv
  obtain ⟨i, hQvi | hRad⟩ := hQ₂' (fun j ↦ (v j).2) hv.2
  · exact ⟨i, Or.inl (by rw [mulTwo_prod, mem_prod]; exact ⟨Q₁.mulTwo_mem_right _ hs₁Q, hQvi⟩)⟩
  · refine ⟨i, Or.inr ?_⟩
    rw [rad_prod, hmul_prod, mem_prod]
    have h1 : (fun j ↦ (Function.update v i (s₁, s₂) j).1) =
        Function.update (fun j ↦ (v j).1) i s₁ :=
      funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
    have h2 : (fun j ↦ (Function.update v i (s₁, s₂) j).2) =
        Function.update (fun j ↦ (v j).2) i s₂ :=
      funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
    rw [h1, h2]
    exact ⟨le_rad Q₁ (Q₁.hmul_mem i _ (by rw [Function.update_self]; exact hs₁Q)), hRad⟩

private lemma prod_strict_left_of_inter (hQ₂_ne : Q₂ ≠ ⊥)
    (hdisj : Disjoint ((Q₁.prod Q₂ : _root_.MNHyperideal (A₁ × A₂)) : Set (A₁ × A₂)) (S₁ ×ˢ S₂))
    {s₁ : A₁} {s₂ : A₂} (hs₁S : s₁ ∈ S₁)
    (h2 : ∀ a b : A₁ × A₂, mulTwo a b ≠ 0 → mulTwo a b ∈ Q₁.prod Q₂ →
      mulTwo (s₁, s₂) a ∈ Q₁.prod Q₂ ∨ mulTwo (s₁, s₂) b ∈ (Q₁.prod Q₂).rad)
    (h₂ : ((Q₂ : Set A₂) ∩ S₂).Nonempty) :
    Q₁.IsStrictNArySPrimary S₁ ∧ ((Q₂ : Set A₂) ∩ S₂).Nonempty := by
  obtain ⟨y, hyQ, hy0⟩ := exists_ne_zero_of_ne_bot hQ₂_ne
  obtain ⟨y₀, hy₀Q, hy₀S⟩ := h₂
  refine ⟨isStrictNArySPrimary_iff_mulTwo.mpr ⟨?_, s₁, hs₁S, fun a b habQ ↦ ?_⟩,
    ⟨y₀, hy₀Q, hy₀S⟩⟩
  · exact Set.disjoint_left.mpr fun z hzQ hzS ↦
      Set.disjoint_left.mp hdisj ((mem_prod Q₁ Q₂ (z, y₀)).mpr ⟨hzQ, hy₀Q⟩) ⟨hzS, hy₀S⟩
  · have hne : mulTwo (a, y) (b, (1 : A₂)) ≠ 0 := fun h0 ↦ by
      rw [mulTwo_prod, mulTwo_one, Prod.ext_iff] at h0; exact hy0 h0.2
    have hmem : mulTwo (a, y) (b, (1 : A₂)) ∈ Q₁.prod Q₂ := by
      rw [mulTwo_prod, mulTwo_one, mem_prod]; exact ⟨habQ, hyQ⟩
    rcases h2 (a, y) (b, 1) hne hmem with hL | hR
    · rw [mulTwo_prod, mem_prod] at hL; exact Or.inl hL.1
    · rw [rad_prod, mulTwo_prod, mem_prod] at hR; exact Or.inr hR.1

private lemma prod_strict_right_of_inter (hQ₁_ne : Q₁ ≠ ⊥)
    (hdisj : Disjoint ((Q₁.prod Q₂ : _root_.MNHyperideal (A₁ × A₂)) : Set (A₁ × A₂)) (S₁ ×ˢ S₂))
    {s₁ : A₁} {s₂ : A₂} (hs₂S : s₂ ∈ S₂)
    (h2 : ∀ a b : A₁ × A₂, mulTwo a b ≠ 0 → mulTwo a b ∈ Q₁.prod Q₂ →
      mulTwo (s₁, s₂) a ∈ Q₁.prod Q₂ ∨ mulTwo (s₁, s₂) b ∈ (Q₁.prod Q₂).rad)
    (h₁ : ((Q₁ : Set A₁) ∩ S₁).Nonempty) :
    Q₂.IsStrictNArySPrimary S₂ ∧ ((Q₁ : Set A₁) ∩ S₁).Nonempty := by
  obtain ⟨x, hxQ, hx0⟩ := exists_ne_zero_of_ne_bot hQ₁_ne
  obtain ⟨x₀, hx₀Q, hx₀S⟩ := h₁
  refine ⟨isStrictNArySPrimary_iff_mulTwo.mpr ⟨?_, s₂, hs₂S, fun a b habQ ↦ ?_⟩,
    ⟨x₀, hx₀Q, hx₀S⟩⟩
  · exact Set.disjoint_left.mpr fun z hzQ hzS ↦
      Set.disjoint_left.mp hdisj ((mem_prod Q₁ Q₂ (x₀, z)).mpr ⟨hx₀Q, hzQ⟩) ⟨hx₀S, hzS⟩
  · have hne : mulTwo (x, a) ((1 : A₁), b) ≠ 0 := fun h0 ↦ by
      rw [mulTwo_prod, mulTwo_one, Prod.ext_iff] at h0; exact hx0 h0.1
    have hmem : mulTwo (x, a) ((1 : A₁), b) ∈ Q₁.prod Q₂ := by
      rw [mulTwo_prod, mulTwo_one, mem_prod]; exact ⟨hxQ, habQ⟩
    rcases h2 (x, a) (1, b) hne hmem with hL | hR
    · rw [mulTwo_prod, mem_prod] at hL; exact Or.inl hL.2
    · rw [rad_prod, mulTwo_prod, mem_prod] at hR; exact Or.inr hR.2

/-- Theorem 3.16 (strict, all `2 ≤ m, 2 ≤ n`): for nonzero hyperideals `Q₁ ≠ ⊥`, `Q₂ ≠ ⊥` and
`n`-ary multiplicative sets `S₁`, `S₂`, `(Q₁.prod Q₂)` is strictly weakly `n`-ary
`(S₁ ×ˢ S₂)`-primary iff one factor is strictly `n`-ary `Sᵢ`-primary and the other meets `Sⱼ`,
iff `(Q₁.prod Q₂)` is strictly `n`-ary `(S₁ ×ˢ S₂)`-primary. -/
theorem prod_isStrictWeaklyNArySPrimary_tfae (hQ₁_ne : Q₁ ≠ ⊥) (hQ₂_ne : Q₂ ≠ ⊥)
    (hS₁ : IsNAryMultiplicative S₁) (_hS₂ : IsNAryMultiplicative S₂) :
    List.TFAE
      [IsStrictWeaklyNArySPrimary (Q₁.prod Q₂) (S₁ ×ˢ S₂),
        (Q₁.IsStrictNArySPrimary S₁ ∧ ((Q₂ : Set A₂) ∩ S₂).Nonempty) ∨
          (Q₂.IsStrictNArySPrimary S₂ ∧ ((Q₁ : Set A₁) ∩ S₁).Nonempty),
        (Q₁.prod Q₂).IsStrictNArySPrimary (S₁ ×ˢ S₂)] := by
  refine tfae_three ?_ ?_ (fun h ↦ MNHyperideal.IsStrictNArySPrimary.isStrictWeaklyNArySPrimary h)
  · intro hprod
    rcases isStrictWeaklyNArySPrimary_iff_mulTwo.mp hprod with
      ⟨hdisj, ⟨s₁, s₂⟩, ⟨hs₁S, hs₂S⟩, h2⟩
    obtain ⟨x, hxQ, hx0⟩ := exists_ne_zero_of_ne_bot hQ₁_ne
    obtain ⟨y, hyQ, hy0⟩ := exists_ne_zero_of_ne_bot hQ₂_ne
    have hxy_ne0 : mulTwo (x, (1 : A₂)) ((1 : A₁), y) ≠ 0 := fun h0 ↦ by
      rw [mulTwo_prod, mulTwo_one, one_mulTwo, Prod.ext_iff] at h0; exact hx0 h0.1
    have hxy_mem : mulTwo (x, (1 : A₂)) ((1 : A₁), y) ∈ Q₁.prod Q₂ := by
      rw [mulTwo_prod, mulTwo_one, one_mulTwo, mem_prod]; exact ⟨hxQ, hyQ⟩
    rcases h2 (x, 1) (1, y) hxy_ne0 hxy_mem with hL | hR
    · rw [mulTwo_prod, mulTwo_one, mem_prod] at hL
      exact Or.inl (prod_strict_left_of_inter hQ₂_ne hdisj hs₁S h2 ⟨s₂, hL.2, hs₂S⟩)
    · rw [rad_prod, mulTwo_prod, mulTwo_one, mem_prod] at hR
      exact Or.inr (prod_strict_right_of_inter hQ₁_ne hdisj hs₂S h2
        (mpow_mem_inter_of_mem_rad hS₁ hR.1 hs₁S))
  · rintro (⟨hQ₁, h₂⟩ | ⟨hQ₂, h₁⟩)
    · exact prod_isStrictNArySPrimary_of_left hQ₁ h₂
    · exact prod_isStrictNArySPrimary_of_right hQ₂ h₁

private lemma prod_existential_left_of_inter (hn : n = 2) (hQ₂_ne : Q₂ ≠ ⊥)
    (hdisj : Disjoint ((Q₁.prod Q₂ : _root_.MNHyperideal (A₁ × A₂)) : Set (A₁ × A₂)) (S₁ ×ˢ S₂))
    {s₁ : A₁} {s₂ : A₂} (hs₁S : s₁ ∈ S₁)
    (h2 : ∀ a b : A₁ × A₂, mulTwo a b ≠ 0 → mulTwo a b ∈ Q₁.prod Q₂ →
      mulTwo (s₁, s₂) a ∈ (Q₁.prod Q₂).rad ∨ mulTwo (s₁, s₂) b ∈ (Q₁.prod Q₂).rad)
    (h₂ : ((Q₂ : Set A₂) ∩ S₂).Nonempty) :
    Q₁.IsNArySPrimary S₁ ∧ ((Q₂ : Set A₂) ∩ S₂).Nonempty := by
  obtain ⟨y, hyQ, hy0⟩ := exists_ne_zero_of_ne_bot hQ₂_ne
  obtain ⟨y₀, hy₀Q, hy₀S⟩ := h₂
  refine ⟨(isNArySPrimary_iff_mulTwo_of_eq_two hn).mpr ⟨?_, s₁, hs₁S, fun a b habQ ↦ ?_⟩,
    ⟨y₀, hy₀Q, hy₀S⟩⟩
  · exact Set.disjoint_left.mpr fun z hzQ hzS ↦
      Set.disjoint_left.mp hdisj ((mem_prod Q₁ Q₂ (z, y₀)).mpr ⟨hzQ, hy₀Q⟩) ⟨hzS, hy₀S⟩
  · have hne : mulTwo (a, y) (b, (1 : A₂)) ≠ 0 := fun h0 ↦ by
      rw [mulTwo_prod, mulTwo_one, Prod.ext_iff] at h0; exact hy0 h0.2
    have hmem : mulTwo (a, y) (b, (1 : A₂)) ∈ Q₁.prod Q₂ := by
      rw [mulTwo_prod, mulTwo_one, mem_prod]; exact ⟨habQ, hyQ⟩
    rcases h2 (a, y) (b, 1) hne hmem with hL | hR
    · rw [rad_prod, mulTwo_prod, mem_prod] at hL; exact Or.inl hL.1
    · rw [rad_prod, mulTwo_prod, mem_prod] at hR; exact Or.inr hR.1

private lemma prod_existential_right_of_inter (hn : n = 2) (hQ₁_ne : Q₁ ≠ ⊥)
    (hdisj : Disjoint ((Q₁.prod Q₂ : _root_.MNHyperideal (A₁ × A₂)) : Set (A₁ × A₂)) (S₁ ×ˢ S₂))
    {s₁ : A₁} {s₂ : A₂} (hs₂S : s₂ ∈ S₂)
    (h2 : ∀ a b : A₁ × A₂, mulTwo a b ≠ 0 → mulTwo a b ∈ Q₁.prod Q₂ →
      mulTwo (s₁, s₂) a ∈ (Q₁.prod Q₂).rad ∨ mulTwo (s₁, s₂) b ∈ (Q₁.prod Q₂).rad)
    (h₁ : ((Q₁ : Set A₁) ∩ S₁).Nonempty) :
    Q₂.IsNArySPrimary S₂ ∧ ((Q₁ : Set A₁) ∩ S₁).Nonempty := by
  obtain ⟨x, hxQ, hx0⟩ := exists_ne_zero_of_ne_bot hQ₁_ne
  obtain ⟨x₀, hx₀Q, hx₀S⟩ := h₁
  refine ⟨(isNArySPrimary_iff_mulTwo_of_eq_two hn).mpr ⟨?_, s₂, hs₂S, fun a b habQ ↦ ?_⟩,
    ⟨x₀, hx₀Q, hx₀S⟩⟩
  · exact Set.disjoint_left.mpr fun z hzQ hzS ↦
      Set.disjoint_left.mp hdisj ((mem_prod Q₁ Q₂ (x₀, z)).mpr ⟨hx₀Q, hzQ⟩) ⟨hx₀S, hzS⟩
  · have hne : mulTwo (x, a) ((1 : A₁), b) ≠ 0 := fun h0 ↦ by
      rw [mulTwo_prod, mulTwo_one, Prod.ext_iff] at h0; exact hx0 h0.1
    have hmem : mulTwo (x, a) ((1 : A₁), b) ∈ Q₁.prod Q₂ := by
      rw [mulTwo_prod, mulTwo_one, mem_prod]; exact ⟨hxQ, habQ⟩
    rcases h2 (x, a) (1, b) hne hmem with hL | hR
    · rw [rad_prod, mulTwo_prod, mem_prod] at hL; exact Or.inl hL.2
    · rw [rad_prod, mulTwo_prod, mem_prod] at hR; exact Or.inr hR.2

/-- Theorem 3.16 (existential, `n = 2`): for nonzero hyperideals `Q₁ ≠ ⊥`, `Q₂ ≠ ⊥` and binary
multiplicative sets `S₁`, `S₂`, `(Q₁.prod Q₂)` is weakly `2`-ary `(S₁ ×ˢ S₂)`-primary iff one
factor is `2`-ary `Sᵢ`-primary and the other meets `Sⱼ`, iff `(Q₁.prod Q₂)` is `2`-ary
`(S₁ ×ˢ S₂)`-primary. -/
theorem prod_isWeaklyNArySPrimary_tfae_of_eq_two (hn : n = 2)
    (hQ₁_ne : Q₁ ≠ ⊥) (hQ₂_ne : Q₂ ≠ ⊥)
    (hS₁ : IsNAryMultiplicative S₁) (hS₂ : IsNAryMultiplicative S₂) :
    List.TFAE
      [IsWeaklyNArySPrimary (Q₁.prod Q₂) (S₁ ×ˢ S₂),
        (Q₁.IsNArySPrimary S₁ ∧ ((Q₂ : Set A₂) ∩ S₂).Nonempty) ∨
          (Q₂.IsNArySPrimary S₂ ∧ ((Q₁ : Set A₁) ∩ S₁).Nonempty),
        (Q₁.prod Q₂).IsNArySPrimary (S₁ ×ˢ S₂)] := by
  refine tfae_three ?_ ?_ (fun h ↦ MNHyperideal.IsNArySPrimary.isWeaklyNArySPrimary h)
  · intro hprod
    rcases (isWeaklyNArySPrimary_iff_mulTwo_of_eq_two hn).mp hprod with
      ⟨hdisj, ⟨s₁, s₂⟩, ⟨hs₁S, hs₂S⟩, h2⟩
    obtain ⟨x, hxQ, hx0⟩ := exists_ne_zero_of_ne_bot hQ₁_ne
    obtain ⟨y, hyQ, hy0⟩ := exists_ne_zero_of_ne_bot hQ₂_ne
    have hxy_ne0 : mulTwo (x, (1 : A₂)) ((1 : A₁), y) ≠ 0 := fun h0 ↦ by
      rw [mulTwo_prod, mulTwo_one, one_mulTwo, Prod.ext_iff] at h0; exact hx0 h0.1
    have hxy_mem : mulTwo (x, (1 : A₂)) ((1 : A₁), y) ∈ Q₁.prod Q₂ := by
      rw [mulTwo_prod, mulTwo_one, one_mulTwo, mem_prod]; exact ⟨hxQ, hyQ⟩
    rcases h2 (x, 1) (1, y) hxy_ne0 hxy_mem with hL | hR
    · rw [rad_prod, mulTwo_prod, mulTwo_one, mem_prod] at hL
      exact Or.inl (prod_existential_left_of_inter hn hQ₂_ne hdisj hs₁S h2
        (mpow_mem_inter_of_mem_rad hS₂ hL.2 hs₂S))
    · rw [rad_prod, mulTwo_prod, mulTwo_one, mem_prod] at hR
      exact Or.inr (prod_existential_right_of_inter hn hQ₁_ne hdisj hs₂S h2
        (mpow_mem_inter_of_mem_rad hS₁ hR.1 hs₁S))
  · rintro (⟨hQ₁, h₂⟩ | ⟨hQ₂, h₁⟩)
    · exact prod_isNArySPrimary_of_left hQ₁ h₂
    · exact prod_isNArySPrimary_of_right hQ₂ h₁

end ProdTheorems

end BinaryProducts

/-! ### Section 5: Finite `k`-fold Cartesian Products (Theorem 3.17) -/

section FiniteProducts

section EquivTransport

variable {B₁ B₂ : Type*} {m n : ℕ}
  [CommKrasnerMNHyperring B₁ m n] [CommKrasnerMNHyperring B₂ m n]

/-- Strong isomorphism preserves non-triviality (`≠ ⊥`) under contraction. -/
theorem equiv_comap_ne_bot_iff (e : MNHyperringEquiv B₁ B₂) (Q : _root_.MNHyperideal B₂) :
    Q.comap e.toMNHyperringHom ≠ ⊥ ↔ Q ≠ ⊥ := by
  constructor
  · intro hne hbot; apply hne
    refine le_antisymm (fun x hx ↦ mem_bot.mpr ?_) bot_le
    rw [mem_comap, MNHyperringEquiv.coe_toMNHyperringHom, hbot, mem_bot] at hx
    exact EquivLike.injective e (hx.trans e.map_zero.symm)
  · intro hne hbot; apply hne
    refine le_antisymm (fun y hy ↦ mem_bot.mpr ?_) bot_le
    have hmem : e.symm y ∈ Q.comap e.toMNHyperringHom := by
      rw [mem_comap, MNHyperringEquiv.coe_toMNHyperringHom, e.apply_symm_apply]; exact hy
    rw [hbot, mem_bot] at hmem
    calc y = e (e.symm y) := (e.apply_symm_apply y).symm
      _ = e 0 := congrArg e hmem
      _ = 0 := e.map_zero

/-- Strong isomorphism preserves `n`-ary multiplicativity under preimage. -/
theorem equiv_preimage_isNAryMultiplicative_iff (e : MNHyperringEquiv B₁ B₂) (S : Set B₂) :
    IsNAryMultiplicative (e ⁻¹' S) ↔ IsNAryMultiplicative S := by
  constructor
  · rintro ⟨⟨x, hx⟩, hmul'⟩
    refine ⟨⟨e x, hx⟩, fun v hv ↦ ?_⟩
    have hmem : hmul (fun i ↦ e.symm (v i)) ∈ e ⁻¹' S :=
      hmul' _ fun i ↦ by rw [Set.mem_preimage, e.apply_symm_apply]; exact hv i
    rw [Set.mem_preimage, e.map_hmul] at hmem
    rwa [show ⇑e ∘ (fun i ↦ e.symm (v i)) = v from funext fun i ↦ e.apply_symm_apply (v i)]
      at hmem
  · rintro ⟨⟨y, hy⟩, hmul'⟩
    refine ⟨⟨e.symm y, by simpa using hy⟩, fun v hv ↦ ?_⟩
    rw [Set.mem_preimage, e.map_hmul]
    exact hmul' (e ∘ v) fun i ↦ hv i

private lemma equiv_symm_image_preimage (e : MNHyperringEquiv B₁ B₂) (S : Set B₂) :
    (e.symm.toMNHyperringHom : B₂ → B₁) '' S = (e : B₁ → B₂) ⁻¹' S := by
  ext y
  simp only [Set.mem_image, Set.mem_preimage, MNHyperringEquiv.coe_toMNHyperringHom]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx, fun hy ↦ ⟨e y, hy, e.symm_apply_apply y⟩⟩

private lemma equiv_image_preimage (e : MNHyperringEquiv B₁ B₂) (S : Set B₂) :
    (e.toMNHyperringHom : B₁ → B₂) '' ((e : B₁ → B₂) ⁻¹' S) = S := by
  ext y
  simp only [Set.mem_image, Set.mem_preimage, MNHyperringEquiv.coe_toMNHyperringHom]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩⟩

private lemma equiv_comap_symm (e : MNHyperringEquiv B₁ B₂) (Q : _root_.MNHyperideal B₂) :
    (Q.comap e.toMNHyperringHom).comap e.symm.toMNHyperringHom = Q :=
  SetLike.ext fun x ↦ by
    rw [mem_comap, mem_comap, MNHyperringEquiv.coe_toMNHyperringHom,
      MNHyperringEquiv.coe_toMNHyperringHom, e.apply_symm_apply]

/-- Strong isomorphism preserves `IsWeaklyNArySPrimary` under contraction and preimage. -/
theorem equiv_comap_isWeaklyNArySPrimary_iff (e : MNHyperringEquiv B₁ B₂)
    (Q : _root_.MNHyperideal B₂) (S : Set B₂) :
    IsWeaklyNArySPrimary (Q.comap e.toMNHyperringHom) (e ⁻¹' S) ↔
      IsWeaklyNArySPrimary Q S := by
  constructor
  · intro h
    rw [← equiv_symm_image_preimage e S] at h
    rw [← equiv_comap_symm e Q]
    exact comap_isWeaklyNArySPrimary e.symm.toMNHyperringHom (EquivLike.injective e.symm) h
  · intro h
    rw [← equiv_image_preimage e S] at h
    exact comap_isWeaklyNArySPrimary e.toMNHyperringHom (EquivLike.injective e) h

/-- Strong isomorphism preserves `IsStrictWeaklyNArySPrimary` under contraction and preimage. -/
theorem equiv_comap_isStrictWeaklyNArySPrimary_iff (e : MNHyperringEquiv B₁ B₂)
    (Q : _root_.MNHyperideal B₂) (S : Set B₂) :
    IsStrictWeaklyNArySPrimary (Q.comap e.toMNHyperringHom) (e ⁻¹' S) ↔
      IsStrictWeaklyNArySPrimary Q S := by
  constructor
  · intro h
    rw [← equiv_symm_image_preimage e S] at h
    rw [← equiv_comap_symm e Q]
    exact comap_isStrictWeaklyNArySPrimary e.symm.toMNHyperringHom (EquivLike.injective e.symm) h
  · intro h
    rw [← equiv_image_preimage e S] at h
    exact comap_isStrictWeaklyNArySPrimary e.toMNHyperringHom (EquivLike.injective e) h

private lemma comap_isNArySPrimary (ψ : MNHyperringHom B₁ B₂) {Q₂ : _root_.MNHyperideal B₂}
    {S : Set B₁} (hQ₂ : Q₂.IsNArySPrimary (ψ '' S)) :
    (Q₂.comap ψ).IsNArySPrimary S := by
  rcases hQ₂ with ⟨hdisj, _, ⟨s, hsS, rfl⟩, hQ₂'⟩
  refine ⟨comap_disjoint ψ hdisj, s, hsS, fun a haQ ↦ ?_⟩
  obtain ⟨i, hi⟩ := hQ₂' (ψ ∘ a) (by rw [← ψ.map_hmul]; exact (mem_comap ψ Q₂ _).mp haQ)
  exact ⟨i, comap_branch ψ hi⟩

private lemma comap_isStrictNArySPrimary (ψ : MNHyperringHom B₁ B₂)
    {Q₂ : _root_.MNHyperideal B₂} {S : Set B₁} (hQ₂ : Q₂.IsStrictNArySPrimary (ψ '' S)) :
    (Q₂.comap ψ).IsStrictNArySPrimary S := by
  rcases hQ₂ with ⟨hdisj, _, ⟨s, hsS, rfl⟩, hQ₂'⟩
  refine ⟨comap_disjoint ψ hdisj, s, hsS, fun a haQ i ↦ ?_⟩
  exact comap_branch ψ (hQ₂' (ψ ∘ a) (by rw [← ψ.map_hmul]; exact (mem_comap ψ Q₂ _).mp haQ) i)

/-- Strong isomorphism preserves `MNHyperideal.IsNArySPrimary` under contraction and preimage. -/
theorem equiv_comap_isNArySPrimary_iff (e : MNHyperringEquiv B₁ B₂)
    (Q : _root_.MNHyperideal B₂) (S : Set B₂) :
    (Q.comap e.toMNHyperringHom).IsNArySPrimary (e ⁻¹' S) ↔ Q.IsNArySPrimary S := by
  constructor
  · intro h
    rw [← equiv_symm_image_preimage e S] at h
    rw [← equiv_comap_symm e Q]
    exact comap_isNArySPrimary e.symm.toMNHyperringHom h
  · intro h
    rw [← equiv_image_preimage e S] at h
    exact comap_isNArySPrimary e.toMNHyperringHom h

/-- Strong isomorphism preserves `MNHyperideal.IsStrictNArySPrimary` under contraction and
preimage. -/
theorem equiv_comap_isStrictNArySPrimary_iff (e : MNHyperringEquiv B₁ B₂)
    (Q : _root_.MNHyperideal B₂) (S : Set B₂) :
    (Q.comap e.toMNHyperringHom).IsStrictNArySPrimary (e ⁻¹' S) ↔
      Q.IsStrictNArySPrimary S := by
  constructor
  · intro h
    rw [← equiv_symm_image_preimage e S] at h
    rw [← equiv_comap_symm e Q]
    exact comap_isStrictNArySPrimary e.symm.toMNHyperringHom h
  · intro h
    rw [← equiv_image_preimage e S] at h
    exact comap_isStrictNArySPrimary e.toMNHyperringHom h

end EquivTransport

section PiEquivs

variable {m n : ℕ}

/-- Strong hyperring isomorphism between `(∀ j : Fin 2, A j)` and `A 0 × A 1`. -/
@[expose] def piProdTwoEquiv (A : Fin 2 → Type*) [∀ j, CommKrasnerMNHyperring (A j) m n]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    MNHyperringEquiv (∀ j : Fin 2, A j) (A 0 × A 1) :=
  MNHyperringEquiv.mkOfEquiv
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p j ↦ match j with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
      left_inv := fun f ↦ funext fun ⟨k, hk⟩ ↦ by
        rcases k with _ | _ | k <;> [rfl; rfl; omega]
      right_inv := fun _ ↦ rfl }
    (fun v ↦ by
      ext p
      simp only [Set.mem_image, mem_hadd_pi_iff, mem_hadd_prod_iff]
      refine ⟨by rintro ⟨f, hf, rfl⟩; exact ⟨hf 0, hf 1⟩, ?_⟩
      rintro ⟨hp1, hp2⟩
      refine ⟨fun j ↦ match j with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2, fun ⟨k, hk⟩ ↦ ?_, rfl⟩
      rcases k with _ | _ | k <;> [exact hp1; exact hp2; omega])
    (fun _ ↦ rfl)
    rfl

/-- Evaluation of `piProdTwoEquiv`. -/
@[simp, grind =] theorem piProdTwoEquiv_apply (A : Fin 2 → Type*)
    [∀ j, CommKrasnerMNHyperring (A j) m n] [Fact (2 ≤ m)] [Fact (2 ≤ n)]
    (f : ∀ j : Fin 2, A j) :
    piProdTwoEquiv A f = (f 0, f 1) := rfl

/-- Coordinate `0` of `(piProdTwoEquiv A).symm p`. -/
@[simp, grind =] theorem piProdTwoEquiv_symm_zero (A : Fin 2 → Type*)
    [∀ j, CommKrasnerMNHyperring (A j) m n] [Fact (2 ≤ m)] [Fact (2 ≤ n)] (p : A 0 × A 1) :
    (piProdTwoEquiv A).symm p 0 = p.1 := by
  have h := congrArg Prod.fst ((piProdTwoEquiv A).apply_symm_apply p)
  rwa [piProdTwoEquiv_apply] at h

/-- Coordinate `1` of `(piProdTwoEquiv A).symm p`. -/
@[simp, grind =] theorem piProdTwoEquiv_symm_one (A : Fin 2 → Type*)
    [∀ j, CommKrasnerMNHyperring (A j) m n] [Fact (2 ≤ m)] [Fact (2 ≤ n)] (p : A 0 × A 1) :
    (piProdTwoEquiv A).symm p 1 = p.2 := by
  have h := congrArg Prod.snd ((piProdTwoEquiv A).apply_symm_apply p)
  rwa [piProdTwoEquiv_apply] at h

/-- Strong hyperring isomorphism splitting the last coordinate off `(∀ j : Fin (d + 1), A j)`
into `(∀ j : Fin d, A j.castSucc) × A (Fin.last d)`. -/
@[expose] def piSnocEquiv {d : ℕ} (A : Fin (d + 1) → Type*)
    [∀ j, CommKrasnerMNHyperring (A j) m n] [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    MNHyperringEquiv (∀ j : Fin (d + 1), A j)
      ((∀ j : Fin d, A j.castSucc) × A (Fin.last d)) :=
  MNHyperringEquiv.mkOfEquiv
    { toFun := fun f ↦ (Fin.init f, f (Fin.last d))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun f ↦ Fin.snoc_init_self f
      right_inv := fun p ↦ Prod.ext (Fin.init_snoc p.2 p.1) (Fin.snoc_last p.2 p.1) }
    (fun v ↦ by
      ext p
      simp only [Set.mem_image, mem_hadd_pi_iff, mem_hadd_prod_iff]
      refine ⟨by rintro ⟨f, hf, rfl⟩; exact ⟨fun j ↦ hf j.castSucc, hf (Fin.last d)⟩, ?_⟩
      rintro ⟨hp1, hp2⟩
      refine ⟨Fin.snoc p.1 p.2, fun j ↦ ?_,
        Prod.ext (Fin.init_snoc p.2 p.1) (Fin.snoc_last p.2 p.1)⟩
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa using hp2
      · simpa [Fin.init] using hp1 j')
    (fun _ ↦ rfl)
    rfl

/-- Evaluation of `piSnocEquiv`. -/
@[simp, grind =] theorem piSnocEquiv_apply {d : ℕ} (A : Fin (d + 1) → Type*)
    [∀ j, CommKrasnerMNHyperring (A j) m n] [Fact (2 ≤ m)] [Fact (2 ≤ n)]
    (f : ∀ j : Fin (d + 1), A j) :
    piSnocEquiv A f = (Fin.init f, f (Fin.last d)) := rfl

/-- Evaluation of `(piSnocEquiv A).symm`. -/
@[simp, grind =] theorem piSnocEquiv_symm_apply {d : ℕ} (A : Fin (d + 1) → Type*)
    [∀ j, CommKrasnerMNHyperring (A j) m n] [Fact (2 ≤ m)] [Fact (2 ≤ n)]
    (p : (∀ j : Fin d, A j.castSucc) × A (Fin.last d)) :
    (piSnocEquiv A).symm p = Fin.snoc p.1 p.2 := by
  apply EquivLike.injective (piSnocEquiv A)
  rw [(piSnocEquiv A).apply_symm_apply, piSnocEquiv_apply]
  exact Prod.ext (Fin.init_snoc p.2 p.1).symm (Fin.snoc_last p.2 p.1).symm

/-- Contraction of `(Qs 0).prod (Qs 1)` along `piProdTwoEquiv A` coincides with `MNHyperideal.pi
Qs`. -/
theorem piProdTwo_comap_prod (A : Fin 2 → Type*) [∀ j, CommKrasnerMNHyperring (A j) m n]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] (Qs : ∀ j : Fin 2, _root_.MNHyperideal (A j)) :
    ((Qs 0).prod (Qs 1)).comap (piProdTwoEquiv A).toMNHyperringHom =
      _root_.MNHyperideal.pi Qs := by
  refine SetLike.ext fun f ↦ ?_
  rw [mem_comap, MNHyperringEquiv.coe_toMNHyperringHom, piProdTwoEquiv_apply, mem_prod, mem_pi]
  refine ⟨fun ⟨h0, h1⟩ ⟨k, hk⟩ ↦ ?_, fun hf ↦ ⟨hf 0, hf 1⟩⟩
  rcases k with _ | _ | k <;> [exact h0; exact h1; omega]

/-- Preimage of `Ss 0 ×ˢ Ss 1` under `piProdTwoEquiv A` coincides with `Set.pi Set.univ Ss`. -/
theorem piProdTwo_preimage_prod (A : Fin 2 → Type*) [∀ j, CommKrasnerMNHyperring (A j) m n]
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] (Ss : ∀ j : Fin 2, Set (A j)) :
    piProdTwoEquiv A ⁻¹' (Ss 0 ×ˢ Ss 1) = Set.pi Set.univ Ss := by
  ext f
  simp only [Set.mem_preimage, piProdTwoEquiv_apply, Set.mem_prod, Set.mem_pi, Set.mem_univ,
    true_implies]
  refine ⟨fun ⟨h0, h1⟩ ⟨k, hk⟩ ↦ ?_, fun hf ↦ ⟨hf 0, hf 1⟩⟩
  rcases k with _ | _ | k <;> [exact h0; exact h1; omega]

/-- Contraction of `(MNHyperideal.pi fun j ↦ Qs j.castSucc).prod (Qs (Fin.last d))` along
`piSnocEquiv A` coincides with `MNHyperideal.pi Qs`. -/
theorem piSnoc_comap_prod {d : ℕ} (A : Fin (d + 1) → Type*)
    [∀ j, CommKrasnerMNHyperring (A j) m n] [Fact (2 ≤ m)] [Fact (2 ≤ n)]
    (Qs : ∀ j : Fin (d + 1), _root_.MNHyperideal (A j)) :
    ((_root_.MNHyperideal.pi fun j : Fin d ↦ Qs j.castSucc).prod
        (Qs (Fin.last d))).comap (piSnocEquiv A).toMNHyperringHom =
      _root_.MNHyperideal.pi Qs := by
  refine SetLike.ext fun f ↦ ?_
  rw [mem_comap, MNHyperringEquiv.coe_toMNHyperringHom, piSnocEquiv_apply, mem_prod, mem_pi,
    mem_pi]
  exact ⟨fun ⟨hi, hl⟩ j ↦ Fin.lastCases hl hi j, fun hf ↦ ⟨fun j ↦ hf j.castSucc, hf (Fin.last d)⟩⟩

/-- Preimage of `(Set.pi Set.univ fun j ↦ Ss j.castSucc) ×ˢ Ss (Fin.last d)` under
`piSnocEquiv A` coincides with `Set.pi Set.univ Ss`. -/
theorem piSnoc_preimage_prod {d : ℕ} (A : Fin (d + 1) → Type*)
    [∀ j, CommKrasnerMNHyperring (A j) m n] [Fact (2 ≤ m)] [Fact (2 ≤ n)]
    (Ss : ∀ j : Fin (d + 1), Set (A j)) :
    piSnocEquiv A ⁻¹'
        ((Set.pi Set.univ fun j : Fin d ↦ Ss j.castSucc) ×ˢ Ss (Fin.last d)) =
      Set.pi Set.univ Ss := by
  ext f
  simp only [Set.mem_preimage, piSnocEquiv_apply, Set.mem_prod, Set.mem_pi, Set.mem_univ,
    true_implies]
  exact ⟨fun ⟨hi, hl⟩ j ↦ Fin.lastCases hl hi j, fun hf ↦ ⟨fun j ↦ hf j.castSucc, hf (Fin.last d)⟩⟩

end PiEquivs

section PiBasic

variable {m n : ℕ}

private lemma mulTwo_pi {ι : Type*} {A : ι → Type*}
    [∀ j, CommKrasnerMNHyperring (A j) m n] (x y : ∀ j, A j) (j : ι)
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    mulTwo x y j = mulTwo (x j) (y j) := by
  rw [mulTwo_def, hmul_pi, mulTwo_def]
  exact congrArg hmul (funext fun i ↦ by simp only [NAry.twoSlot_apply]; split_ifs <;> rfl)

/-- The finite product `Set.pi Set.univ Ss` of `n`-ary multiplicative sets is `n`-ary
multiplicative. -/
theorem pi_isNAryMultiplicative {k : ℕ} {A : Fin k → Type*}
    [∀ j, CommKrasnerMNHyperring (A j) m n] {Ss : ∀ j, Set (A j)}
    (hSs : ∀ j, IsNAryMultiplicative (Ss j)) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    IsNAryMultiplicative (Set.pi Set.univ Ss) := by
  refine ⟨?_, fun v hv j _ ↦ ?_⟩
  · choose s hs using fun j ↦ (hSs j).1
    exact ⟨s, fun j _ ↦ hs j⟩
  · rw [hmul_pi]
    exact (hSs j).2 _ fun i ↦ hv i j (Set.mem_univ j)

private lemma pi_ne_bot_of_ne_bot {k : ℕ} {A : Fin k → Type*}
    [∀ j, CommKrasnerMNHyperring (A j) m n] {Qs : ∀ j, _root_.MNHyperideal (A j)}
    {j₀ : Fin k} (hQ : Qs j₀ ≠ ⊥) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    _root_.MNHyperideal.pi Qs ≠ ⊥ := by
  classical
  obtain ⟨x, hxQ, hx0⟩ := exists_ne_zero_of_ne_bot hQ
  let f : ∀ j, A j := fun j ↦ if hj : j = j₀ then hj ▸ x else 0
  intro hbot
  have hfQ : f ∈ _root_.MNHyperideal.pi Qs := by
    rw [mem_pi]; intro j
    by_cases hj : j = j₀
    · subst hj; simpa [f] using hxQ
    · simp [f, hj]
  rw [hbot, mem_bot] at hfQ
  have hf0 : (if hj : j₀ = j₀ then hj ▸ x else 0) = 0 := congrFun hfQ j₀
  split_ifs at hf0 with h
  · exact hx0 hf0
  · exact absurd rfl h

/-- Sufficient condition `(ii) → (iii)` in Theorem 3.17 (strict, all `k : ℕ` and `2 ≤ m, 2 ≤ n`):
if `Qs j₀` is strictly `n`-ary `(Ss j₀)`-primary and `Qs h ∩ Ss h` is nonempty for all `h ≠ j₀`,
then `MNHyperideal.pi Qs` is strictly `n`-ary `(Set.pi Set.univ Ss)`-primary. -/
theorem pi_isStrictNArySPrimary_of_exists {k : ℕ} {A : Fin k → Type*}
    [∀ j, CommKrasnerMNHyperring (A j) m n]
    {Qs : ∀ j, _root_.MNHyperideal (A j)} {Ss : ∀ j, Set (A j)}
    (hex : ∃ j₀ : Fin k, (Qs j₀).IsStrictNArySPrimary (Ss j₀) ∧
      ∀ h : Fin k, h ≠ j₀ → ((Qs h : Set (A h)) ∩ Ss h).Nonempty)
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    (_root_.MNHyperideal.pi Qs).IsStrictNArySPrimary (Set.pi Set.univ Ss) := by
  classical
  rcases hex with ⟨j₀, hQj₀, hother⟩
  rcases isStrictNArySPrimary_iff_mulTwo.mp hQj₀ with ⟨hdisj, s₀, hs₀S, hQj₀'⟩
  let s : ∀ j, A j := fun j ↦ if hj : j = j₀ then hj ▸ s₀ else (hother j hj).choose
  have hsS : s ∈ Set.pi Set.univ Ss := fun j _ ↦ by
    by_cases hj : j = j₀
    · subst hj; simpa [s] using hs₀S
    · simpa [s, hj] using (hother j hj).choose_spec.2
  have hsQ : ∀ j, j ≠ j₀ → s j ∈ Qs j := fun j hj ↦ by
    simpa [s, hj] using (hother j hj).choose_spec.1
  refine isStrictNArySPrimary_iff_mulTwo.mpr ⟨?_, s, hsS, fun a b hab ↦ ?_⟩
  · exact Set.disjoint_left.mpr fun f hfQ hfS ↦
      Set.disjoint_left.mp hdisj ((mem_pi Qs f).mp hfQ j₀) (hfS j₀ (Set.mem_univ j₀))
  · rw [mem_pi] at hab
    rcases hQj₀' (a j₀) (b j₀) (mulTwo_pi a b j₀ ▸ hab j₀) with ha | hb
    · refine Or.inl ((mem_pi Qs _).mpr fun j ↦ ?_)
      rw [mulTwo_pi]
      by_cases hj : j = j₀
      · subst hj; simpa [s] using ha
      · exact (Qs j).mulTwo_mem_right (a j) (hsQ j hj)
    · refine Or.inr ?_
      rw [rad_pi, mem_pi]
      intro j; rw [mulTwo_pi]
      by_cases hj : j = j₀
      · subst hj; simpa [s] using hb
      · exact le_rad (Qs j) ((Qs j).mulTwo_mem_right (b j) (hsQ j hj))

/-- Sufficient condition `(ii) → (iii)` in Theorem 3.17 (existential, all `k : ℕ` and
`2 ≤ m, 2 ≤ n`): if `Qs j₀` is `n`-ary `(Ss j₀)`-primary and `Qs h ∩ Ss h` is nonempty for all
`h ≠ j₀`, then `MNHyperideal.pi Qs` is `n`-ary `(Set.pi Set.univ Ss)`-primary. -/
theorem pi_isNArySPrimary_of_exists {k : ℕ} {A : Fin k → Type*}
    [∀ j, CommKrasnerMNHyperring (A j) m n]
    {Qs : ∀ j, _root_.MNHyperideal (A j)} {Ss : ∀ j, Set (A j)}
    (hex : ∃ j₀ : Fin k, (Qs j₀).IsNArySPrimary (Ss j₀) ∧
      ∀ h : Fin k, h ≠ j₀ → ((Qs h : Set (A h)) ∩ Ss h).Nonempty)
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    (_root_.MNHyperideal.pi Qs).IsNArySPrimary (Set.pi Set.univ Ss) := by
  classical
  rcases hex with ⟨j₀, hQj₀, hother⟩
  rcases hQj₀ with ⟨hdisj, s₀, hs₀S, hQj₀'⟩
  let s : ∀ j, A j := fun j ↦ if hj : j = j₀ then hj ▸ s₀ else (hother j hj).choose
  have hsS : s ∈ Set.pi Set.univ Ss := fun j _ ↦ by
    by_cases hj : j = j₀
    · subst hj; simpa [s] using hs₀S
    · simpa [s, hj] using (hother j hj).choose_spec.2
  have hsQ : ∀ j, j ≠ j₀ → s j ∈ Qs j := fun j hj ↦ by
    simpa [s, hj] using (hother j hj).choose_spec.1
  refine ⟨?_, s, hsS, fun v hv ↦ ?_⟩
  · exact Set.disjoint_left.mpr fun f hfQ hfS ↦
      Set.disjoint_left.mp hdisj ((mem_pi Qs f).mp hfQ j₀) (hfS j₀ (Set.mem_univ j₀))
  · rw [mem_pi] at hv
    obtain ⟨i, hQvi | hRad⟩ := hQj₀' (fun r ↦ v r j₀) (by simpa [hmul_pi] using hv j₀)
    · refine ⟨i, Or.inl ((mem_pi Qs _).mpr fun j ↦ ?_)⟩
      rw [mulTwo_pi]
      by_cases hj : j = j₀
      · subst hj; simpa [s] using hQvi
      · exact (Qs j).mulTwo_mem_right (v i j) (hsQ j hj)
    · refine ⟨i, Or.inr ?_⟩
      rw [rad_pi, mem_pi]
      intro j; rw [hmul_pi]
      have hupd : (fun r : Fin n ↦ Function.update v i s r j) =
          Function.update (fun r ↦ v r j) i (s j) :=
        funext fun r ↦ by by_cases hr : r = i <;> simp [hr]
      rw [hupd]
      by_cases hj : j = j₀
      · subst hj; simpa [s] using hRad
      · exact le_rad (Qs j) ((Qs j).hmul_mem i _ (by rw [Function.update_self]; exact hsQ j hj))

end PiBasic

private lemma pi_strict_imp_exists (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    ∀ (k : ℕ), 2 ≤ k →
      ∀ (A : Fin k → Type*) [∀ j, CommKrasnerMNHyperring (A j) m n]
        (Qs : ∀ j, _root_.MNHyperideal (A j)) (Ss : ∀ j, Set (A j)),
        (∀ j, Qs j ≠ ⊥) → (∀ j, IsNAryMultiplicative (Ss j)) →
        IsStrictWeaklyNArySPrimary (_root_.MNHyperideal.pi Qs) (Set.pi Set.univ Ss) →
        ∃ j : Fin k, (Qs j).IsStrictNArySPrimary (Ss j) ∧
          ∀ h : Fin k, h ≠ j → ((Qs h : Set (A h)) ∩ Ss h).Nonempty := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      intro A _ Qs Ss hQs_ne hSs hpi
      rw [← piProdTwo_comap_prod A Qs, ← piProdTwo_preimage_prod A Ss,
        equiv_comap_isStrictWeaklyNArySPrimary_iff] at hpi
      rcases ((prod_isStrictWeaklyNArySPrimary_tfae (hQs_ne 0) (hQs_ne 1)
        (hSs 0) (hSs 1)).out 1 2).mp hpi with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · exact ⟨0, h0, fun ⟨j, hj⟩ hh ↦ by
          have hj1 : (⟨j, hj⟩ : Fin 2) = 1 :=
            Fin.ext (by have := Fin.ext_iff.not.mp hh; omega)
          exact hj1 ▸ h1⟩
      · exact ⟨1, h1, fun ⟨j, hj⟩ hh ↦ by
          have hj0 : (⟨j, hj⟩ : Fin 2) = 0 :=
            Fin.ext (by have := Fin.ext_iff.not.mp hh; omega)
          exact hj0 ▸ h0⟩
  | succ d hd ih =>
      intro A _ Qs Ss hQs_ne hSs hpi
      rw [← piSnoc_comap_prod A Qs, ← piSnoc_preimage_prod A Ss,
        equiv_comap_isStrictWeaklyNArySPrimary_iff] at hpi
      let A' : Fin d → Type _ := fun j ↦ A j.castSucc
      let Qs' : ∀ j : Fin d, _root_.MNHyperideal (A' j) := fun j ↦ Qs j.castSucc
      let Ss' : ∀ j : Fin d, Set (A' j) := fun j ↦ Ss j.castSucc
      have hQs'_ne : ∀ j, Qs' j ≠ ⊥ := fun j ↦ hQs_ne j.castSucc
      have hSs' : ∀ j, IsNAryMultiplicative (Ss' j) := fun j ↦ hSs j.castSucc
      have htfae := (prod_isStrictWeaklyNArySPrimary_tfae
        (pi_ne_bot_of_ne_bot (hQs'_ne ⟨0, by omega⟩)) (hQs_ne (Fin.last d))
        (pi_isNAryMultiplicative hSs') (hSs (Fin.last d))).out 1 2
      rcases htfae.mp hpi with ⟨hinit, hlast⟩ | ⟨hlast, hinit⟩
      · obtain ⟨j, hj, hother⟩ := ih A' Qs' Ss' hQs'_ne hSs'
          (MNHyperideal.IsStrictNArySPrimary.isStrictWeaklyNArySPrimary hinit)
        refine ⟨j.castSucc, hj, fun h hh ↦ ?_⟩
        exact Fin.lastCases (fun _ ↦ hlast)
          (fun h' hh' ↦ hother h' fun heq ↦ hh' (congrArg Fin.castSucc heq)) h hh
      · refine ⟨Fin.last d, hlast, fun h hh ↦ ?_⟩
        refine Fin.lastCases (fun h' ↦ absurd rfl h') (fun h' _ ↦ ?_) h hh
        rcases hinit with ⟨f, hfQ, hfS⟩
        exact ⟨f h', (mem_pi Qs' f).mp hfQ h', hfS h' (Set.mem_univ h')⟩

private lemma pi_existential_imp_exists_of_eq_two (m n : ℕ) (hn : n = 2)
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    ∀ (k : ℕ), 2 ≤ k →
      ∀ (A : Fin k → Type*) [∀ j, CommKrasnerMNHyperring (A j) m n]
        (Qs : ∀ j, _root_.MNHyperideal (A j)) (Ss : ∀ j, Set (A j)),
        (∀ j, Qs j ≠ ⊥) → (∀ j, IsNAryMultiplicative (Ss j)) →
        IsWeaklyNArySPrimary (_root_.MNHyperideal.pi Qs) (Set.pi Set.univ Ss) →
        ∃ j : Fin k, (Qs j).IsNArySPrimary (Ss j) ∧
          ∀ h : Fin k, h ≠ j → ((Qs h : Set (A h)) ∩ Ss h).Nonempty := by
  subst hn
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      intro A _ Qs Ss hQs_ne hSs hpi
      rw [← piProdTwo_comap_prod A Qs, ← piProdTwo_preimage_prod A Ss,
        equiv_comap_isWeaklyNArySPrimary_iff] at hpi
      rcases ((prod_isWeaklyNArySPrimary_tfae_of_eq_two rfl (hQs_ne 0) (hQs_ne 1)
        (hSs 0) (hSs 1)).out 1 2).mp hpi with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · exact ⟨0, h0, fun ⟨j, hj⟩ hh ↦ by
          have hj1 : (⟨j, hj⟩ : Fin 2) = 1 :=
            Fin.ext (by have := Fin.ext_iff.not.mp hh; omega)
          exact hj1 ▸ h1⟩
      · exact ⟨1, h1, fun ⟨j, hj⟩ hh ↦ by
          have hj0 : (⟨j, hj⟩ : Fin 2) = 0 :=
            Fin.ext (by have := Fin.ext_iff.not.mp hh; omega)
          exact hj0 ▸ h0⟩
  | succ d hd ih =>
      intro A _ Qs Ss hQs_ne hSs hpi
      rw [← piSnoc_comap_prod A Qs, ← piSnoc_preimage_prod A Ss,
        equiv_comap_isWeaklyNArySPrimary_iff] at hpi
      let A' : Fin d → Type _ := fun j ↦ A j.castSucc
      let Qs' : ∀ j : Fin d, _root_.MNHyperideal (A' j) := fun j ↦ Qs j.castSucc
      let Ss' : ∀ j : Fin d, Set (A' j) := fun j ↦ Ss j.castSucc
      have hQs'_ne : ∀ j, Qs' j ≠ ⊥ := fun j ↦ hQs_ne j.castSucc
      have hSs' : ∀ j, IsNAryMultiplicative (Ss' j) := fun j ↦ hSs j.castSucc
      have htfae := (prod_isWeaklyNArySPrimary_tfae_of_eq_two rfl
        (pi_ne_bot_of_ne_bot (hQs'_ne ⟨0, by omega⟩)) (hQs_ne (Fin.last d))
        (pi_isNAryMultiplicative hSs') (hSs (Fin.last d))).out 1 2
      rcases htfae.mp hpi with ⟨hinit, hlast⟩ | ⟨hlast, hinit⟩
      · obtain ⟨j, hj, hother⟩ := ih A' Qs' Ss' hQs'_ne hSs'
          (MNHyperideal.IsNArySPrimary.isWeaklyNArySPrimary hinit)
        refine ⟨j.castSucc, hj, fun h hh ↦ ?_⟩
        exact Fin.lastCases (fun _ ↦ hlast)
          (fun h' hh' ↦ hother h' fun heq ↦ hh' (congrArg Fin.castSucc heq)) h hh
      · refine ⟨Fin.last d, hlast, fun h hh ↦ ?_⟩
        refine Fin.lastCases (fun h' ↦ absurd rfl h') (fun h' _ ↦ ?_) h hh
        rcases hinit with ⟨f, hfQ, hfS⟩
        exact ⟨f h', (mem_pi Qs' f).mp hfQ h', hfS h' (Set.mem_univ h')⟩

section PiTheorems

variable {m n : ℕ}

/-- Theorem 3.17 (strict, all `2 ≤ k, 2 ≤ m, 2 ≤ n`): for nonzero hyperideals `Qs j ≠ ⊥` and
`n`-ary multiplicative sets `Ss j`, `MNHyperideal.pi Qs` is strictly weakly `n`-ary
`(Set.pi Set.univ Ss)`-primary iff some `Qs j` is strictly `n`-ary `(Ss j)`-primary while every
other `Qs h ∩ Ss h` is nonempty, iff `MNHyperideal.pi Qs` is strictly `n`-ary
`(Set.pi Set.univ Ss)`-primary. -/
theorem pi_isStrictWeaklyNArySPrimary_tfae {k : ℕ} (hk : 2 ≤ k) {A : Fin k → Type*}
    [∀ j, CommKrasnerMNHyperring (A j) m n] [Fact (2 ≤ m)] [Fact (2 ≤ n)]
    {Qs : ∀ j, _root_.MNHyperideal (A j)} {Ss : ∀ j, Set (A j)}
    (hQs_ne : ∀ j, Qs j ≠ ⊥) (hSs : ∀ j, IsNAryMultiplicative (Ss j)) :
    List.TFAE
      [IsStrictWeaklyNArySPrimary (_root_.MNHyperideal.pi Qs) (Set.pi Set.univ Ss),
        ∃ j : Fin k, (Qs j).IsStrictNArySPrimary (Ss j) ∧
          ∀ h : Fin k, h ≠ j → ((Qs h : Set (A h)) ∩ Ss h).Nonempty,
        (_root_.MNHyperideal.pi Qs).IsStrictNArySPrimary (Set.pi Set.univ Ss)] :=
  tfae_three
    (pi_strict_imp_exists m n k hk A Qs Ss hQs_ne hSs)
    (fun h ↦ pi_isStrictNArySPrimary_of_exists h)
    (fun h ↦ MNHyperideal.IsStrictNArySPrimary.isStrictWeaklyNArySPrimary h)

/-- Theorem 3.17 (existential, `n = 2`, all `2 ≤ k, 2 ≤ m`): for nonzero hyperideals `Qs j ≠ ⊥`
and binary multiplicative sets `Ss j`, `MNHyperideal.pi Qs` is weakly `2`-ary
`(Set.pi Set.univ Ss)`-primary iff some `Qs j` is `2`-ary `(Ss j)`-primary while every other
`Qs h ∩ Ss h` is nonempty, iff `MNHyperideal.pi Qs` is `2`-ary
`(Set.pi Set.univ Ss)`-primary. -/
theorem pi_isWeaklyNArySPrimary_tfae_of_eq_two {k : ℕ} (hk : 2 ≤ k) (hn : n = 2)
    {A : Fin k → Type*} [∀ j, CommKrasnerMNHyperring (A j) m n] [Fact (2 ≤ m)] [Fact (2 ≤ n)]
    {Qs : ∀ j, _root_.MNHyperideal (A j)} {Ss : ∀ j, Set (A j)}
    (hQs_ne : ∀ j, Qs j ≠ ⊥) (hSs : ∀ j, IsNAryMultiplicative (Ss j)) :
    List.TFAE
      [IsWeaklyNArySPrimary (_root_.MNHyperideal.pi Qs) (Set.pi Set.univ Ss),
        ∃ j : Fin k, (Qs j).IsNArySPrimary (Ss j) ∧
          ∀ h : Fin k, h ≠ j → ((Qs h : Set (A h)) ∩ Ss h).Nonempty,
        (_root_.MNHyperideal.pi Qs).IsNArySPrimary (Set.pi Set.univ Ss)] :=
  tfae_three
    (pi_existential_imp_exists_of_eq_two m n hn k hk A Qs Ss hQs_ne hSs)
    (fun h ↦ pi_isNArySPrimary_of_exists h)
    (fun h ↦ MNHyperideal.IsNArySPrimary.isWeaklyNArySPrimary h)

end PiTheorems

end FiniteProducts

end Papers.arxiv_2408_01758
