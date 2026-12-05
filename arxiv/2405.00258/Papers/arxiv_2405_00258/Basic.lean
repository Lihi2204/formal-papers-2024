module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Tuvi Etzion, Ron M.
   Roth, "On Nearly Perfect Covering Codes", arXiv:2405.00258, https://arxiv.org/abs/2405.00258,
   DOI: https://doi.org/10.1109/tit.2025.3528303. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.NonlinearPerfect

/-!
# Nearly Perfect 1-Covering Codes: Definitions, Classification, and Linear Examples

This module formalizes Section I and Example 1 of Boruchovsky, Etzion, and Roth,
*On Nearly Perfect Covering Codes* (`main.tex`), on canonical
`TauCeti` and `PaperLib` carriers:

1. **Binary sphere-packing, sphere-covering, and van Wee bounds; NP1CC definition**:
   `sphere_packing_bound_binary`, `sphere_covering_bound_binary`,
   `vanWee_one_covering_bound`, `vanWee_one_covering_bound_rat`,
   `IsNP1CC`, core parameter and cardinality characterizations
   (`isNP1CC_iff_even_card_mul_eq`), and invariance under coset translation and
   coordinate bijection (`isNP1CC_translateCode_iff`, `isNP1CC_equiv`).
2. **Partners, Type I/II pairs, and Type A / B / C classification**:
   `IsPartner`, `IsTypeIPair`, `IsTypeIIPair`,
   `IsTypeA`, `IsTypeB`, `IsTypeC`, translation
   invariance, partition into the three types (`isTypeA_or_isTypeB_or_isTypeC`),
   and unconditional disjointness (`IsNP1CC.exists_isPartner`,
   `isTypeA_not_isTypeB_of_exists_partner`,
   `isTypeC_iff_exists_typeI_and_typeII`).
3. **Linear NP1CC characterization and explicit Type A / Type B families**:
   `ex_linearNP1CC_iff`, `ex_linearNP1CC_cases`, the explicit linear
   constructions `linearTypeACode` and `linearTypeBCode`, and their
   classification `isTypeA_linearTypeACode` and
   `isTypeB_linearTypeBCode` for all `1 ≤ r`.

## Main declarations

* `IsNP1CC`, `isNP1CC_def`, `isNP1CC_iff`,
  `IsNP1CC.nonempty`, `IsNP1CC.coveringRadius_le_one`,
  `IsNP1CC.exists_params`, `IsNP1CC.card_pos`,
  `IsNP1CC.even_card`, `IsNP1CC.card_mul_eq_two_pow`,
  `isNP1CC_iff_even_card_mul_eq`, `coveringRadius_comp_equiv`,
  `isNP1CC_translateCode_iff`, `isNP1CC_equiv`,
  `vanWee_one_covering_bound`, `vanWee_one_covering_bound_rat`,
  `sphere_packing_bound_binary`, `sphere_covering_bound_binary`.
* `IsPartner`, `IsTypeIPair`, `IsTypeIIPair`,
  `IsTypeA`, `IsTypeB`, `IsTypeC`,
  `isPartner_equiv`, `isTypeA_equiv`, `isTypeB_equiv`,
  `isTypeC_equiv`, `isTypeA_or_isTypeB_or_isTypeC`,
  `IsNP1CC.exists_isPartner`,
  `isTypeA_not_isTypeB_of_exists_partner`,
  `isTypeC_iff_exists_typeI_and_typeII`.
* `ex_linearNP1CC_iff`, `ex_linearNP1CC_cases`,
  `linearTypeAParityCheckMatrix`, `linearTypeACode`,
  `isTypeA_linearTypeACode`, `linearTypeBParityCheckMatrix`,
  `linearTypeBCode`, `isTypeB_linearTypeBCode`,
  `exists_isTypeA`, `exists_isTypeB`.

## Source correspondence

* `main.tex`:
  * `\label{sec:intro}` (`\label{eq:sphere-packing}`, lines 278–385): `sphere_packing_bound_binary`,
    `sphere_covering_bound_binary`, `vanWee_one_covering_bound`, `vanWee_one_covering_bound_rat`,
    `IsNP1CC`, `IsTypeA`, `IsTypeB`, `IsTypeC`.
  * `\label{ex:linearNP1CC}` (lines 351–363): `ex_linearNP1CC_iff`, `ex_linearNP1CC_cases`,
    `linearTypeACode`, `linearTypeBCode`, `isTypeA_linearTypeACode`, `isTypeB_linearTypeBCode`.
  * `\label{sec:struct}` (lines 645–652): `IsPartner`, `IsTypeIPair`, `IsTypeIIPair`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_00258

open InformationTheory TauCeti Finset Function Matrix Set

/-! ### Elementary binary arithmetic and coordinate-transport helpers -/

section Helpers

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by revert a; decide

private lemma zmod2_pi_add_cancel_left {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y :=
  funext fun i ↦ by rw [Pi.add_apply, Pi.add_apply, ← add_assoc, zmod2_add_self, zero_add]

private lemma zmod2_pi_add_eq_zero_iff {ι : Type*} (x y : ι → ZMod 2) : x + y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ funext fun i ↦ zmod2_add_self (x i)⟩
  have h' := congrArg (· + y) h
  have hyy : y + y = 0 := funext fun i ↦ zmod2_add_self (y i)
  rwa [add_assoc, hyy, add_zero, zero_add] at h'

private lemma hammingDist_add_left_zmod2 {ι : Type*} [Fintype ι] (e x y : ι → ZMod 2) :
    hammingDist (e + x) (e + y) = hammingDist x y := by
  rw [hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm]; congr 1; abel

private lemma hammingDist_zmod2_eq_hammingNorm_add {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingDist x y = hammingNorm (x + y) := by
  rw [hammingDist_eq_hammingNorm]; congr 1; ext i
  rw [Pi.add_apply, Pi.add_apply, Pi.neg_apply, zmod2_neg_eq]

private lemma hammingBallVolume_two (n R : ℕ) :
    hammingBallVolume 2 n R = ∑ i ∈ Finset.range (R + 1), n.choose i := by
  rw [hammingBallVolume_def]; simp

private lemma comp_equiv_injective {ι κ α : Type*} (e : κ ≃ ι) :
    Function.Injective (fun x : ι → α ↦ x ∘ e) :=
  fun _ _ h ↦ funext fun i ↦ by simpa using congrFun h (e.symm i)

private lemma mem_image_comp_equiv_iff {ι κ α : Type*} (e : κ ≃ ι) (C : Set (ι → α))
    (y : κ → α) : y ∈ (fun x : ι → α ↦ x ∘ e) '' C ↔ y ∘ e.symm ∈ C := by
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨y ∘ e.symm, hy, ?_⟩⟩
  · have hxe : x = y ∘ e.symm := funext fun i ↦ by
      simpa using congrFun hxy (e.symm i)
    rwa [← hxe]
  · ext k; simp

private lemma hammingDist_comp_equiv_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (x y : κ → ZMod 2) :
    hammingDist (x ∘ e.symm) (y ∘ e.symm) = hammingDist x y :=
  Equiv.hammingDist_comp e.symm x y

private lemma hammingDistInf_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (y : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    hammingDistInf (y ∘ e) ((fun x : ι → ZMod 2 ↦ x ∘ e) '' C) = hammingDistInf y C := by
  rw [hammingDistInf_def, hammingDistInf_def]
  congr 1
  ext d
  simp only [Set.mem_image]
  exact ⟨fun ⟨z, ⟨x, hx, hzx⟩, hdz⟩ ↦ ⟨x, hx, hdz ▸ hzx ▸ (Equiv.hammingDist_comp e y x).symm⟩,
    fun ⟨x, hx, hdx⟩ ↦ ⟨x ∘ e, ⟨x, hx, rfl⟩, hdx ▸ Equiv.hammingDist_comp e y x⟩⟩

/-- Transporting a binary code along a coordinate bijection preserves covering radius. -/
theorem coveringRadius_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (C : Set (ι → ZMod 2)) :
    coveringRadius ((fun x : ι → ZMod 2 ↦ x ∘ e) '' C) = coveringRadius C := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  · have hD : ((fun x : ι → ZMod 2 ↦ x ∘ e) '' C).Nonempty := hC.image _
    rw [coveringRadius_def, coveringRadius_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hD h, ite_eq_left_iff.mpr fun h ↦ absurd hC h]
    congr 1
    ext d
    simp only [Set.mem_range]
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨z ∘ e.symm, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y ∘ e, ?_⟩⟩
    · rw [← hz, ← hammingDistInf_comp_equiv e (z ∘ e.symm) C]
      congr 1
      ext k
      simp
    · rwa [hammingDistInf_comp_equiv]

end Helpers

/-! ### 1. NP1CC definition, core properties, and covering bounds -/

section NP1CC

variable {ι : Type*} [Fintype ι]

/-- A binary code `C ⊆ ι → ZMod 2` is a *nearly perfect 1-covering code* (`NP1CC`) if it is
nonempty, has covering radius at most `1`, and has length `2 ^ r` and cardinality `2 ^ (2 ^ r - r)`
for some `r ≥ 1`. -/
def IsNP1CC (C : Set (ι → ZMod 2)) : Prop :=
  C.Nonempty ∧ coveringRadius C ≤ 1 ∧
    ∃ r : ℕ, 1 ≤ r ∧ Fintype.card ι = 2 ^ r ∧ Nat.card C = 2 ^ (2 ^ r - r)

/-- Definitional expansion of `IsNP1CC`. -/
theorem isNP1CC_def (C : Set (ι → ZMod 2)) :
    IsNP1CC C = (C.Nonempty ∧ coveringRadius C ≤ 1 ∧
      ∃ r : ℕ, 1 ≤ r ∧ Fintype.card ι = 2 ^ r ∧ Nat.card C = 2 ^ (2 ^ r - r)) := rfl

/-- Equivalence characterization of `IsNP1CC`. -/
@[simp, grind =]
theorem isNP1CC_iff {C : Set (ι → ZMod 2)} :
    IsNP1CC C ↔ C.Nonempty ∧ coveringRadius C ≤ 1 ∧
      ∃ r : ℕ, 1 ≤ r ∧ Fintype.card ι = 2 ^ r ∧ Nat.card C = 2 ^ (2 ^ r - r) := Iff.rfl

/-- Every NP1CC is nonempty. -/
theorem IsNP1CC.nonempty {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) : C.Nonempty := hC.1

/-- Every NP1CC has covering radius at most `1`. -/
theorem IsNP1CC.coveringRadius_le_one {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) :
    coveringRadius C ≤ 1 := hC.2.1

/-- Every NP1CC admits parameter `r ≥ 1` with `|ι| = 2 ^ r` and `|C| = 2 ^ (2 ^ r - r)`. -/
theorem IsNP1CC.exists_params {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) :
    ∃ r : ℕ, 1 ≤ r ∧ Fintype.card ι = 2 ^ r ∧ Nat.card C = 2 ^ (2 ^ r - r) := hC.2.2

/-- Every NP1CC has positive coordinate length `0 < Fintype.card ι`. -/
theorem IsNP1CC.card_pos {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) : 0 < Fintype.card ι := by
  obtain ⟨r, -, hn, -⟩ := hC.exists_params
  rw [hn]
  positivity

/-- Every NP1CC has even coordinate length `Even (Fintype.card ι)`. -/
theorem IsNP1CC.even_card {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) : Even (Fintype.card ι) := by
  obtain ⟨r, hr, hn, -⟩ := hC.exists_params
  rw [hn, ← Nat.succ_pred_eq_of_pos hr, pow_succ', Nat.pred_eq_sub_one]
  exact even_two_mul (2 ^ (r - 1))

/-- Every NP1CC has coordinate length at least `2`. -/
theorem IsNP1CC.two_le_card {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) : 2 ≤ Fintype.card ι := by
  obtain ⟨r, hr, hn, -⟩ := hC.exists_params
  rw [hn]
  exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hr)

/-- Every NP1CC has positive cardinality `0 < Nat.card C`. -/
theorem IsNP1CC.natCard_pos {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) : 0 < Nat.card C := by
  obtain ⟨r, -, -, hcard⟩ := hC.exists_params
  rw [hcard]
  positivity

/-- Every NP1CC has even cardinality `Even (Nat.card C)`. -/
theorem IsNP1CC.even_natCard {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) : Even (Nat.card C) := by
  obtain ⟨r, -, -, hcard⟩ := hC.exists_params
  have hlt : r < 2 ^ r := Nat.lt_two_pow_self
  have hpos : 0 < 2 ^ r - r := by omega
  rw [hcard, ← Nat.succ_pred_eq_of_pos hpos, pow_succ', Nat.pred_eq_sub_one]
  exact even_two_mul (2 ^ (2 ^ r - r - 1))

/-- Every NP1CC attains equality in the van Wee bound: `Nat.card C * Fintype.card ι = 2 ^ |ι|`. -/
theorem IsNP1CC.card_mul_eq_two_pow {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) :
    Nat.card C * Fintype.card ι = 2 ^ Fintype.card ι := by
  obtain ⟨r, -, hn, hcard⟩ := hC.exists_params
  have hlt : r < 2 ^ r := Nat.lt_two_pow_self
  rw [hcard, hn, ← pow_add, Nat.sub_add_cancel hlt.le]

/-- Characterization of NP1CCs via even positive length and attainment of the van Wee bound. -/
theorem isNP1CC_iff_even_card_mul_eq {C : Set (ι → ZMod 2)} :
    IsNP1CC C ↔ C.Nonempty ∧ coveringRadius C ≤ 1 ∧ Even (Fintype.card ι) ∧
      0 < Fintype.card ι ∧ Nat.card C * Fintype.card ι = 2 ^ Fintype.card ι := by
  constructor
  · intro hC
    exact ⟨hC.nonempty, hC.coveringRadius_le_one, hC.even_card, hC.card_pos,
      hC.card_mul_eq_two_pow⟩
  · rintro ⟨hC, hcov, heven, -, hmul⟩
    refine ⟨hC, hcov, ?_⟩
    obtain ⟨r, -, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      ⟨Nat.card C, by rw [mul_comm] at hmul; exact hmul.symm⟩
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hr_zero : r = 0 := by omega
      rw [hr_zero, pow_zero] at hr_eq
      rw [hr_eq] at heven
      exact Nat.not_even_one heven
    refine ⟨r, hr1, hr_eq, ?_⟩
    rw [hr_eq] at hmul
    have hlt : r < 2 ^ r := Nat.lt_two_pow_self
    have hpow : 2 ^ (2 ^ r - r) * 2 ^ r = 2 ^ (2 ^ r) := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (hmul.trans hpow.symm)

/-- A coset translate `translateCode e C` is an NP1CC if and only if `C` is an NP1CC. -/
theorem isNP1CC_translateCode_iff (e : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    IsNP1CC (translateCode e C) ↔ IsNP1CC C := by
  simp only [isNP1CC_iff, translateCode_nonempty, coveringRadius_translateCode,
    natCard_translateCode]

/-- Transporting a binary code along a coordinate bijection preserves the NP1CC property. -/
theorem isNP1CC_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (C : Set (ι → ZMod 2)) :
    IsNP1CC ((fun x : ι → ZMod 2 ↦ x ∘ e) '' C) ↔ IsNP1CC C := by
  simp only [isNP1CC_iff, Set.image_nonempty, coveringRadius_comp_equiv, Fintype.card_congr e,
    Nat.card_image_of_injective (comp_equiv_injective e) C]

/-- **Van Wee `R = 1` covering bound** (integer form): for any nonempty `1`-covering binary code of
positive even length `n`, `2 ^ n ≤ Nat.card C * n`. -/
theorem vanWee_one_covering_bound (heven : Even (Fintype.card ι)) (hpos : 0 < Fintype.card ι)
    {C : Set (ι → ZMod 2)} (hC : C.Nonempty) (hcov : coveringRadius C ≤ 1) :
    2 ^ Fintype.card ι ≤ Nat.card C * Fintype.card ι :=
  vanWee_binary_one_covering_bound heven hpos hC hcov

/-- **Van Wee `R = 1` covering bound** (rational form): for any nonempty `1`-covering binary code of
positive even length `n`, `(2 ^ n : ℚ) / n ≤ Nat.card C`. -/
theorem vanWee_one_covering_bound_rat (heven : Even (Fintype.card ι)) (hpos : 0 < Fintype.card ι)
    {C : Set (ι → ZMod 2)} (hC : C.Nonempty) (hcov : coveringRadius C ≤ 1) :
    (2 ^ Fintype.card ι : ℚ) / Fintype.card ι ≤ Nat.card C := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hpos)]
  exact_mod_cast vanWee_one_covering_bound heven hpos hC hcov

/-- **Binary sphere-packing bound**: if a binary code `C` has at most one word or minimum Hamming
distance at least `2 * R + 1`, then `Nat.card C * ∑ i ∈ range (R + 1), choose n i ≤ 2 ^ n`. -/
theorem sphere_packing_bound_binary {C : Set (ι → ZMod 2)} {R : ℕ}
    (h : C.Subsingleton ∨ 2 * R + 1 ≤ C.hammingMinDist) :
    Nat.card C * ∑ i ∈ Finset.range (R + 1), (Fintype.card ι).choose i ≤ 2 ^ Fintype.card ι := by
  have hsp := sphere_packing_bound (C := C) (t := R) h
  rwa [ZMod.card, hammingBallVolume_two] at hsp

/-- **Binary sphere-covering bound**: for any nonempty binary code `C` of covering radius at most
`R`, `2 ^ n ≤ Nat.card C * ∑ i ∈ range (R + 1), choose n i`. -/
theorem sphere_covering_bound_binary {C : Set (ι → ZMod 2)} (hC : C.Nonempty) {R : ℕ}
    (hcov : coveringRadius C ≤ R) :
    2 ^ Fintype.card ι ≤ Nat.card C * ∑ i ∈ Finset.range (R + 1), (Fintype.card ι).choose i := by
  have hsc := pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le hC hcov
  rwa [ZMod.card, hammingBallVolume_two] at hsc

end NP1CC

/-! ### 2. Partners, Type I/II pairs, and Type A / B / C classification -/

section PartnersAndTypes

variable {ι : Type*} [Fintype ι]

/-- Two codewords `c, c' ∈ C` are *partners* if they are distinct and lie at Hamming distance at
most `2`. -/
def IsPartner (C : Set (ι → ZMod 2)) (c c' : ι → ZMod 2) : Prop :=
  c ∈ C ∧ c' ∈ C ∧ c ≠ c' ∧ hammingDist c c' ≤ 2

/-- Definitional expansion of `IsPartner`. -/
theorem isPartner_def (C : Set (ι → ZMod 2)) (c c' : ι → ZMod 2) :
    IsPartner C c c' = (c ∈ C ∧ c' ∈ C ∧ c ≠ c' ∧ hammingDist c c' ≤ 2) := rfl

/-- Equivalence characterization of `IsPartner`. -/
@[simp, grind =]
theorem isPartner_iff {C : Set (ι → ZMod 2)} {c c' : ι → ZMod 2} :
    IsPartner C c c' ↔ c ∈ C ∧ c' ∈ C ∧ c ≠ c' ∧ hammingDist c c' ≤ 2 := Iff.rfl

/-- Being partners is symmetric. -/
theorem IsPartner.symm {C : Set (ι → ZMod 2)} {c c' : ι → ZMod 2}
    (h : IsPartner C c c') : IsPartner C c' c :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [hammingDist_comm]; exact h.2.2.2⟩

/-- Commutativity equivalence for `IsPartner`. -/
theorem isPartner_comm {C : Set (ι → ZMod 2)} {c c' : ι → ZMod 2} :
    IsPartner C c c' ↔ IsPartner C c' c :=
  ⟨IsPartner.symm, IsPartner.symm⟩

/-- Partners have Hamming distance at least `1`. -/
theorem IsPartner.one_le_hammingDist {C : Set (ι → ZMod 2)} {c c' : ι → ZMod 2}
    (h : IsPartner C c c') : 1 ≤ hammingDist c c' :=
  hammingDist_pos.mpr h.2.2.1

/-- Partners lie at Hamming distance either `1` or `2`. -/
theorem IsPartner.hammingDist_eq_one_or_two {C : Set (ι → ZMod 2)} {c c' : ι → ZMod 2}
    (h : IsPartner C c c') : hammingDist c c' = 1 ∨ hammingDist c c' = 2 := by
  have h1 := h.one_le_hammingDist
  have h2 := h.2.2.2
  omega

/-- Coset translation preserves and reflects partner pairs. -/
theorem isPartner_translateCode_iff (e : ι → ZMod 2) (C : Set (ι → ZMod 2))
    (c c' : ι → ZMod 2) :
    IsPartner (translateCode e C) c c' ↔ IsPartner C (e + c) (e + c') := by
  simp only [isPartner_iff, mem_translateCode]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · exact ⟨fun h h' ↦ h (add_left_cancel h'), fun h h' ↦ h (congrArg (e + ·) h')⟩
  · rw [← hammingDist_add_left_zmod2 e c c']

/-- Translation carries partners `c, c'` of `C` to partners `e + c, e + c'` of `e + C`. -/
theorem IsPartner.translateCode {C : Set (ι → ZMod 2)} {c c' : ι → ZMod 2}
    (h : IsPartner C c c') (e : ι → ZMod 2) :
    IsPartner (translateCode e C) (e + c) (e + c') := by
  rwa [isPartner_translateCode_iff, zmod2_pi_add_cancel_left, zmod2_pi_add_cancel_left]

/-- A pair of partners `(c, c')` is a *Type I pair* if `hammingDist c c' = 1`. -/
def IsTypeIPair (C : Set (ι → ZMod 2)) (c c' : ι → ZMod 2) : Prop :=
  IsPartner C c c' ∧ hammingDist c c' = 1

/-- Definitional expansion of `IsTypeIPair`. -/
theorem isTypeIPair_def (C : Set (ι → ZMod 2)) (c c' : ι → ZMod 2) :
    IsTypeIPair C c c' = (IsPartner C c c' ∧ hammingDist c c' = 1) := rfl

/-- Equivalence characterization of `IsTypeIPair`. -/
@[simp, grind =]
theorem isTypeIPair_iff {C : Set (ι → ZMod 2)} {c c' : ι → ZMod 2} :
    IsTypeIPair C c c' ↔ IsPartner C c c' ∧ hammingDist c c' = 1 := Iff.rfl

/-- A Type I pair is in particular a partner pair. -/
theorem IsTypeIPair.isPartner {C : Set (ι → ZMod 2)} {c c' : ι → ZMod 2}
    (h : IsTypeIPair C c c') : IsPartner C c c' := h.1

/-- Being a Type I pair is symmetric. -/
theorem IsTypeIPair.symm {C : Set (ι → ZMod 2)} {c c' : ι → ZMod 2}
    (h : IsTypeIPair C c c') : IsTypeIPair C c' c :=
  ⟨h.1.symm, by rw [hammingDist_comm]; exact h.2⟩

/-- Coset translation preserves and reflects Type I pairs. -/
theorem isTypeIPair_translateCode_iff (e : ι → ZMod 2) (C : Set (ι → ZMod 2))
    (c c' : ι → ZMod 2) :
    IsTypeIPair (translateCode e C) c c' ↔ IsTypeIPair C (e + c) (e + c') := by
  simp only [isTypeIPair_iff, isPartner_translateCode_iff, hammingDist_add_left_zmod2]

/-- Translation carries a Type I pair `(c, c')` of `C` to `(e + c, e + c')` in `e + C`. -/
theorem IsTypeIPair.translateCode {C : Set (ι → ZMod 2)} {c c' : ι → ZMod 2}
    (h : IsTypeIPair C c c') (e : ι → ZMod 2) :
    IsTypeIPair (translateCode e C) (e + c) (e + c') := by
  rwa [isTypeIPair_translateCode_iff, zmod2_pi_add_cancel_left, zmod2_pi_add_cancel_left]

/-- A pair of partners `(c, c')` is a *Type II pair* if `hammingDist c c' = 2`. -/
def IsTypeIIPair (C : Set (ι → ZMod 2)) (c c' : ι → ZMod 2) : Prop :=
  IsPartner C c c' ∧ hammingDist c c' = 2

/-- Definitional expansion of `IsTypeIIPair`. -/
theorem isTypeIIPair_def (C : Set (ι → ZMod 2)) (c c' : ι → ZMod 2) :
    IsTypeIIPair C c c' = (IsPartner C c c' ∧ hammingDist c c' = 2) := rfl

/-- Equivalence characterization of `IsTypeIIPair`. -/
@[simp, grind =]
theorem isTypeIIPair_iff {C : Set (ι → ZMod 2)} {c c' : ι → ZMod 2} :
    IsTypeIIPair C c c' ↔ IsPartner C c c' ∧ hammingDist c c' = 2 := Iff.rfl

/-- A Type II pair is in particular a partner pair. -/
theorem IsTypeIIPair.isPartner {C : Set (ι → ZMod 2)} {c c' : ι → ZMod 2}
    (h : IsTypeIIPair C c c') : IsPartner C c c' := h.1

/-- Being a Type II pair is symmetric. -/
theorem IsTypeIIPair.symm {C : Set (ι → ZMod 2)} {c c' : ι → ZMod 2}
    (h : IsTypeIIPair C c c') : IsTypeIIPair C c' c :=
  ⟨h.1.symm, by rw [hammingDist_comm]; exact h.2⟩

/-- Coset translation preserves and reflects Type II pairs. -/
theorem isTypeIIPair_translateCode_iff (e : ι → ZMod 2) (C : Set (ι → ZMod 2))
    (c c' : ι → ZMod 2) :
    IsTypeIIPair (translateCode e C) c c' ↔ IsTypeIIPair C (e + c) (e + c') := by
  simp only [isTypeIIPair_iff, isPartner_translateCode_iff, hammingDist_add_left_zmod2]

/-- Translation carries a Type II pair `(c, c')` of `C` to `(e + c, e + c')` in `e + C`. -/
theorem IsTypeIIPair.translateCode {C : Set (ι → ZMod 2)} {c c' : ι → ZMod 2}
    (h : IsTypeIIPair C c c') (e : ι → ZMod 2) :
    IsTypeIIPair (translateCode e C) (e + c) (e + c') := by
  rwa [isTypeIIPair_translateCode_iff, zmod2_pi_add_cancel_left, zmod2_pi_add_cancel_left]

/-- Every partner pair is either a Type I pair or a Type II pair. -/
theorem IsPartner.isTypeIPair_or_isTypeIIPair {C : Set (ι → ZMod 2)} {c c' : ι → ZMod 2}
    (h : IsPartner C c c') : IsTypeIPair C c c' ∨ IsTypeIIPair C c c' := by
  rcases h.hammingDist_eq_one_or_two with h1 | h2
  · exact Or.inl ⟨h, h1⟩
  · exact Or.inr ⟨h, h2⟩

/-- An NP1CC `C` is of *Type A* if every partner pair in `C` is at Hamming distance `1`. -/
def IsTypeA (C : Set (ι → ZMod 2)) : Prop :=
  IsNP1CC C ∧ ∀ c ∈ C, ∀ c' ∈ C, IsPartner C c c' → hammingDist c c' = 1

/-- Definitional expansion of `IsTypeA`. -/
theorem isTypeA_def (C : Set (ι → ZMod 2)) :
    IsTypeA C = (IsNP1CC C ∧ ∀ c ∈ C, ∀ c' ∈ C, IsPartner C c c' → hammingDist c c' = 1) := rfl

/-- Equivalence characterization of `IsTypeA`. -/
@[simp, grind =]
theorem isTypeA_iff {C : Set (ι → ZMod 2)} :
    IsTypeA C ↔ IsNP1CC C ∧ ∀ c ∈ C, ∀ c' ∈ C, IsPartner C c c' → hammingDist c c' = 1 :=
  Iff.rfl

/-- Every Type A code is an NP1CC. -/
theorem IsTypeA.isNP1CC {C : Set (ι → ZMod 2)} (hC : IsTypeA C) : IsNP1CC C := hC.1

/-- Every partner pair in a Type A code has Hamming distance `1`. -/
theorem IsTypeA.hammingDist_eq_one {C : Set (ι → ZMod 2)} (hC : IsTypeA C)
    {c c' : ι → ZMod 2} (hp : IsPartner C c c') : hammingDist c c' = 1 :=
  hC.2 c hp.1 c' hp.2.1 hp

/-- Coset translation preserves and reflects the Type A property. -/
theorem isTypeA_translateCode_iff (e : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    IsTypeA (translateCode e C) ↔ IsTypeA C := by
  rw [isTypeA_iff, isTypeA_iff, isNP1CC_translateCode_iff]
  refine and_congr_right fun _ ↦ ⟨fun h c hc c' hc' hp ↦ ?_, fun h c hc c' hc' hp ↦ ?_⟩
  · simpa [hammingDist_add_left_zmod2] using
      h (e + c) ⟨c, hc, rfl⟩ (e + c') ⟨c', hc', rfl⟩ (hp.translateCode e)
  · simpa [hammingDist_add_left_zmod2] using
      h (e + c) (mem_translateCode.mp hc) (e + c') (mem_translateCode.mp hc')
        ((isPartner_translateCode_iff e C c c').mp hp)

/-- An NP1CC `C` is of *Type B* if every partner pair in `C` is at Hamming distance `2`. -/
def IsTypeB (C : Set (ι → ZMod 2)) : Prop :=
  IsNP1CC C ∧ ∀ c ∈ C, ∀ c' ∈ C, IsPartner C c c' → hammingDist c c' = 2

/-- Definitional expansion of `IsTypeB`. -/
theorem isTypeB_def (C : Set (ι → ZMod 2)) :
    IsTypeB C = (IsNP1CC C ∧ ∀ c ∈ C, ∀ c' ∈ C, IsPartner C c c' → hammingDist c c' = 2) := rfl

/-- Equivalence characterization of `IsTypeB`. -/
@[simp, grind =]
theorem isTypeB_iff {C : Set (ι → ZMod 2)} :
    IsTypeB C ↔ IsNP1CC C ∧ ∀ c ∈ C, ∀ c' ∈ C, IsPartner C c c' → hammingDist c c' = 2 :=
  Iff.rfl

/-- Every Type B code is an NP1CC. -/
theorem IsTypeB.isNP1CC {C : Set (ι → ZMod 2)} (hC : IsTypeB C) : IsNP1CC C := hC.1

/-- Every partner pair in a Type B code has Hamming distance `2`. -/
theorem IsTypeB.hammingDist_eq_two {C : Set (ι → ZMod 2)} (hC : IsTypeB C)
    {c c' : ι → ZMod 2} (hp : IsPartner C c c') : hammingDist c c' = 2 :=
  hC.2 c hp.1 c' hp.2.1 hp

/-- Coset translation preserves and reflects the Type B property. -/
theorem isTypeB_translateCode_iff (e : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    IsTypeB (translateCode e C) ↔ IsTypeB C := by
  rw [isTypeB_iff, isTypeB_iff, isNP1CC_translateCode_iff]
  refine and_congr_right fun _ ↦ ⟨fun h c hc c' hc' hp ↦ ?_, fun h c hc c' hc' hp ↦ ?_⟩
  · simpa [hammingDist_add_left_zmod2] using
      h (e + c) ⟨c, hc, rfl⟩ (e + c') ⟨c', hc', rfl⟩ (hp.translateCode e)
  · simpa [hammingDist_add_left_zmod2] using
      h (e + c) (mem_translateCode.mp hc) (e + c') (mem_translateCode.mp hc')
        ((isPartner_translateCode_iff e C c c').mp hp)

/-- An NP1CC `C` is of *Type C* if it is neither of Type A nor of Type B. -/
def IsTypeC (C : Set (ι → ZMod 2)) : Prop :=
  IsNP1CC C ∧ ¬ IsTypeA C ∧ ¬ IsTypeB C

/-- Definitional expansion of `IsTypeC`. -/
theorem isTypeC_def (C : Set (ι → ZMod 2)) :
    IsTypeC C = (IsNP1CC C ∧ ¬ IsTypeA C ∧ ¬ IsTypeB C) := rfl

/-- Equivalence characterization of `IsTypeC`. -/
@[simp, grind =]
theorem isTypeC_iff {C : Set (ι → ZMod 2)} :
    IsTypeC C ↔ IsNP1CC C ∧ ¬ IsTypeA C ∧ ¬ IsTypeB C := Iff.rfl

/-- Every Type C code is an NP1CC. -/
theorem IsTypeC.isNP1CC {C : Set (ι → ZMod 2)} (hC : IsTypeC C) : IsNP1CC C := hC.1

/-- Coset translation preserves and reflects the Type C property. -/
theorem isTypeC_translateCode_iff (e : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    IsTypeC (translateCode e C) ↔ IsTypeC C := by
  simp only [isTypeC_iff, isNP1CC_translateCode_iff, isTypeA_translateCode_iff,
    isTypeB_translateCode_iff]

/-- Every NP1CC belongs to Type A, Type B, or Type C. -/
theorem isTypeA_or_isTypeB_or_isTypeC {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) :
    IsTypeA C ∨ IsTypeB C ∨ IsTypeC C := by
  by_cases hA : IsTypeA C
  · exact Or.inl hA
  · by_cases hB : IsTypeB C
    · exact Or.inr (Or.inl hB)
    · exact Or.inr (Or.inr ⟨hC, hA, hB⟩)

/-- Every NP1CC contains at least one partner pair (by the binary sphere-packing bound). -/
theorem IsNP1CC.exists_isPartner {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) :
    ∃ c c' : ι → ZMod 2, IsPartner C c c' := by
  classical
  obtain ⟨r, -, -, hcard⟩ := hC.exists_params
  have hlt : r < 2 ^ r := Nat.lt_two_pow_self
  have htwo_le : 2 ≤ Nat.card C := by
    rw [hcard]
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hCnontriv : C.Nontrivial := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by
      rw [Set.toFinset_card C]; rw [Nat.card_eq_fintype_card] at htwo_le; omega)
    exact ⟨a, Set.mem_toFinset.mp ha, b, Set.mem_toFinset.mp hb, hab⟩
  by_contra hno
  push Not at hno
  have h3 : 2 * 1 + 1 ≤ C.hammingMinDist := by
    refine (Set.le_hammingMinDist_iff hCnontriv).mpr fun c hc c' hc' hne ↦ ?_
    by_contra hlt3
    exact hno c c' ⟨hc, hc', hne, by omega⟩
  have hsp := sphere_packing_bound_binary (Or.inr h3)
  have hsum : ∑ i ∈ Finset.range (1 + 1), (Fintype.card ι).choose i = 1 + Fintype.card ι := by
    simp [Finset.sum_range_succ]
  rw [hsum, mul_add, mul_one, hC.card_mul_eq_two_pow] at hsp
  omega

/-- If a code has at least one partner pair, it cannot simultaneously be Type A and Type B. -/
theorem isTypeA_not_isTypeB_of_exists_partner {C : Set (ι → ZMod 2)}
    (hA : IsTypeA C) (hp : ∃ c c' : ι → ZMod 2, IsPartner C c c') : ¬ IsTypeB C := by
  intro hB
  obtain ⟨c, c', hcc'⟩ := hp
  have h1 := hA.hammingDist_eq_one hcc'
  have h2 := hB.hammingDist_eq_two hcc'
  omega

/-- Type A and Type B are disjoint. -/
theorem IsTypeA.not_isTypeB {C : Set (ι → ZMod 2)} (hA : IsTypeA C) : ¬ IsTypeB C :=
  isTypeA_not_isTypeB_of_exists_partner hA hA.isNP1CC.exists_isPartner

/-- Type B and Type A are disjoint. -/
theorem IsTypeB.not_isTypeA {C : Set (ι → ZMod 2)} (hB : IsTypeB C) : ¬ IsTypeA C :=
  fun hA ↦ hA.not_isTypeB hB

/-- Type A and Type C are disjoint. -/
theorem IsTypeA.not_isTypeC {C : Set (ι → ZMod 2)} (hA : IsTypeA C) : ¬ IsTypeC C :=
  fun hC ↦ hC.2.1 hA

/-- Type B and Type C are disjoint. -/
theorem IsTypeB.not_isTypeC {C : Set (ι → ZMod 2)} (hB : IsTypeB C) : ¬ IsTypeC C :=
  fun hC ↦ hC.2.2 hB

/-- Type C and Type A are disjoint. -/
theorem IsTypeC.not_isTypeA {C : Set (ι → ZMod 2)} (hC : IsTypeC C) : ¬ IsTypeA C :=
  hC.2.1

/-- Type C and Type B are disjoint. -/
theorem IsTypeC.not_isTypeB {C : Set (ι → ZMod 2)} (hC : IsTypeC C) : ¬ IsTypeB C :=
  hC.2.2

/-- An NP1CC is of Type C if and only if it contains both a Type I pair and a Type II pair. -/
theorem isTypeC_iff_exists_typeI_and_typeII {C : Set (ι → ZMod 2)} :
    IsTypeC C ↔ IsNP1CC C ∧
      (∃ c₁ c₁' : ι → ZMod 2, IsTypeIPair C c₁ c₁') ∧
      (∃ c₂ c₂' : ι → ZMod 2, IsTypeIIPair C c₂ c₂') := by
  constructor
  · rintro ⟨hNP, hnA, hnB⟩
    refine ⟨hNP, ?_, ?_⟩
    · by_contra hno
      push Not at hno
      refine hnB ⟨hNP, fun c _ c' _ hp ↦ ?_⟩
      rcases hp.isTypeIPair_or_isTypeIIPair with hI | hII
      · exact False.elim (hno c c' hI)
      · exact hII.2
    · by_contra hno
      push Not at hno
      refine hnA ⟨hNP, fun c _ c' _ hp ↦ ?_⟩
      rcases hp.isTypeIPair_or_isTypeIIPair with hI | hII
      · exact hI.2
      · exact False.elim (hno c c' hII)
  · rintro ⟨hNP, ⟨c₁, c₁', hI⟩, ⟨c₂, c₂', hII⟩⟩
    refine ⟨hNP, fun hA ↦ ?_, fun hB ↦ ?_⟩
    · have h1 := hA.hammingDist_eq_one hII.isPartner
      have h2 := hII.2
      omega
    · have h1 := hI.2
      have h2 := hB.hammingDist_eq_two hI.isPartner
      omega

/-- Coordinate bijection preserves and reflects partner pairs. -/
theorem isPartner_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (C : Set (ι → ZMod 2))
    (x y : κ → ZMod 2) :
    IsPartner ((fun z : ι → ZMod 2 ↦ z ∘ e) '' C) x y ↔ IsPartner C (x ∘ e.symm) (y ∘ e.symm) := by
  simp only [isPartner_iff, mem_image_comp_equiv_iff, hammingDist_comp_equiv_symm]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun h h' ↦ h (funext fun k ↦ by simpa using congrFun h' (e k)),
    fun h h' ↦ h (congrArg (· ∘ e.symm) h')⟩

/-- Coordinate bijection preserves and reflects Type I pairs. -/
theorem isTypeIPair_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (C : Set (ι → ZMod 2))
    (x y : κ → ZMod 2) :
    IsTypeIPair ((fun z : ι → ZMod 2 ↦ z ∘ e) '' C) x y ↔
      IsTypeIPair C (x ∘ e.symm) (y ∘ e.symm) := by
  simp only [isTypeIPair_iff, isPartner_equiv, hammingDist_comp_equiv_symm]

/-- Coordinate bijection preserves and reflects Type II pairs. -/
theorem isTypeIIPair_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (C : Set (ι → ZMod 2))
    (x y : κ → ZMod 2) :
    IsTypeIIPair ((fun z : ι → ZMod 2 ↦ z ∘ e) '' C) x y ↔
      IsTypeIIPair C (x ∘ e.symm) (y ∘ e.symm) := by
  simp only [isTypeIIPair_iff, isPartner_equiv, hammingDist_comp_equiv_symm]

private lemma forall_partner_hammingDist_eq_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (C : Set (ι → ZMod 2)) (d : ℕ) :
    (∀ x ∈ (fun z : ι → ZMod 2 ↦ z ∘ e) '' C, ∀ y ∈ (fun z : ι → ZMod 2 ↦ z ∘ e) '' C,
      IsPartner ((fun z : ι → ZMod 2 ↦ z ∘ e) '' C) x y → hammingDist x y = d) ↔
      (∀ c ∈ C, ∀ c' ∈ C, IsPartner C c c' → hammingDist c c' = d) := by
  refine ⟨fun h c hc c' hc' hp ↦ ?_, fun h x hx y hy hp ↦ ?_⟩
  · have hcc' := h (c ∘ e) ⟨c, hc, rfl⟩ (c' ∘ e) ⟨c', hc', rfl⟩
      ((isPartner_equiv e C (c ∘ e) (c' ∘ e)).mpr (by simpa [Function.comp_assoc] using hp))
    rwa [Equiv.hammingDist_comp] at hcc'
  · have hxy := h (x ∘ e.symm) ((mem_image_comp_equiv_iff e C x).mp hx)
      (y ∘ e.symm) ((mem_image_comp_equiv_iff e C y).mp hy) ((isPartner_equiv e C x y).mp hp)
    rwa [hammingDist_comp_equiv_symm] at hxy

/-- Coordinate bijection preserves and reflects Type A NP1CCs. -/
theorem isTypeA_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (C : Set (ι → ZMod 2)) :
    IsTypeA ((fun z : ι → ZMod 2 ↦ z ∘ e) '' C) ↔ IsTypeA C := by
  rw [isTypeA_iff, isTypeA_iff, isNP1CC_equiv, forall_partner_hammingDist_eq_equiv]

/-- Coordinate bijection preserves and reflects Type B NP1CCs. -/
theorem isTypeB_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (C : Set (ι → ZMod 2)) :
    IsTypeB ((fun z : ι → ZMod 2 ↦ z ∘ e) '' C) ↔ IsTypeB C := by
  rw [isTypeB_iff, isTypeB_iff, isNP1CC_equiv, forall_partner_hammingDist_eq_equiv]

/-- Coordinate bijection preserves and reflects Type C NP1CCs. -/
theorem isTypeC_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (C : Set (ι → ZMod 2)) :
    IsTypeC ((fun z : ι → ZMod 2 ↦ z ∘ e) '' C) ↔ IsTypeC C := by
  simp only [isTypeC_iff, isNP1CC_equiv, isTypeA_equiv, isTypeB_equiv]

end PartnersAndTypes

/-! ### 3. Linear NP1CC characterization (Example 1) and explicit Type A / B families -/

section LinearExample

private lemma mulVec_single_one {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix (Fin r) ι (ZMod 2)) (i : ι) :
    H *ᵥ Pi.single i (1 : ZMod 2) = fun j ↦ H j i := by
  ext j
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single i (fun k hk ↦ by simp [hk])]
  simp

/-- **Characterization of linear NP1CCs**: a binary linear code `C` of length `2 ^ r` (`1 ≤ r`)
and cardinality `2 ^ (2 ^ r - r)` checked by a full-rank `r × 2^r` parity-check matrix `H` is an
NP1CC if and only if every nonzero vector in `Fin r → ZMod 2` appears as a column of `H`. -/
theorem ex_linearNP1CC_iff {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : 1 ≤ r) (hn : Fintype.card ι = 2 ^ r) {C : LinearCode (ZMod 2) ι}
    (hcard : Nat.card C = 2 ^ (2 ^ r - r)) {H : Matrix (Fin r) ι (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (hrank : H.rank = r) :
    IsNP1CC (C : Set (ι → ZMod 2)) ↔
      ∀ v : Fin r → ZMod 2, v ≠ 0 → ∃ i : ι, (fun j ↦ H j i) = v := by
  rw [isNP1CC_iff, coveringRadius_le_iff_exists_subset_sum hH hrank]
  constructor
  · rintro ⟨-, hcov, -⟩ v hv
    obtain ⟨S, hScard, hSsum⟩ := hcov v
    have hSne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp only [Finset.sum_empty] at hSsum
      exact hv hSsum.symm
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hScard hSne.card_pos)
    exact ⟨i, by simpa using hSsum⟩
  · intro hcols
    refine ⟨⟨0, C.zero_mem⟩, fun s ↦ ?_, r, hr, hn, by simpa using hcard⟩
    by_cases hs : s = 0
    · exact ⟨∅, by simp, by simp [hs]⟩
    · obtain ⟨i, hi⟩ := hcols s hs
      exact ⟨{i}, by simp, by simpa using hi⟩

/-- **Dichotomy for linear NP1CCs**: any linear NP1CC `C` of length `2 ^ r` (`1 ≤ r`) and
cardinality `2 ^ (2 ^ r - r)` with full-rank parity-check matrix `H` has a unique distinguished
coordinate `i₀` off which the columns of `H` biject onto the nonzero vectors of `Fin r → ZMod 2`;
moreover, `C` is of Type A if the `i₀`-th column is `0`, and of Type B otherwise. -/
theorem ex_linearNP1CC_cases {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : 1 ≤ r) (hn : Fintype.card ι = 2 ^ r) {C : LinearCode (ZMod 2) ι}
    (hcard : Nat.card C = 2 ^ (2 ^ r - r)) {H : Matrix (Fin r) ι (ZMod 2)}
    (hH : C.IsParityCheckMatrix H) (hrank : H.rank = r)
    (hNP : IsNP1CC (C : Set (ι → ZMod 2))) :
    ∃ i₀ : ι,
      Set.BijOn (fun i j ↦ H j i) ({i₀}ᶜ : Set ι) {v : Fin r → ZMod 2 | v ≠ 0} ∧
      (((fun j ↦ H j i₀) = 0 ∧ IsTypeA (C : Set (ι → ZMod 2))) ∨
       ((fun j ↦ H j i₀) ≠ 0 ∧ IsTypeB (C : Set (ι → ZMod 2)))) := by
  classical
  let col : ι → (Fin r → ZMod 2) := fun i j ↦ H j i
  have hcols : ∀ v : Fin r → ZMod 2, v ≠ 0 → ∃ i : ι, col i = v :=
    (ex_linearNP1CC_iff hr hn hcard hH hrank).mp hNP
  choose f hf using fun v : NonzeroBitVec r ↦ hcols v.1 v.2
  have hf_inj : Function.Injective f := fun u v heq ↦ by
    apply NonzeroBitVec.ext
    rw [← hf u, ← hf v, heq]
  let S : Finset ι := Finset.univ.image f
  have hScard : S.card = 2 ^ r - 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, card_nonzeroBitVec]
  have hsdiff_card : (Finset.univ \ S).card = 1 := by
    have hpow1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hn, hScard]
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hsdiff_card
  have hi₀_mem : ∀ i : ι, i ∈ ({i₀}ᶜ : Set ι) ↔ i ∈ S := fun i ↦ by
    have hmem : i ∈ Finset.univ \ S ↔ i = i₀ := by
      rw [hi₀, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ← hmem, not_not]
  have hbij : Set.BijOn col ({i₀}ᶜ : Set ι) {v : Fin r → ZMod 2 | v ≠ 0} := by
    refine ⟨fun i hi ↦ ?_, fun i₁ hi₁ i₂ hi₂ heq ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ((hi₀_mem i).mp hi)
      rw [Set.mem_ofPred_eq, hf u]
      exact u.2
    · obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp ((hi₀_mem i₁).mp hi₁)
      obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp ((hi₀_mem i₂).mp hi₂)
      have hu : u₁ = u₂ := NonzeroBitVec.ext (by rwa [← hf u₁, ← hf u₂])
      rw [hu]
    · let u : NonzeroBitVec r := ⟨v, hv⟩
      refine ⟨f u, (hi₀_mem (f u)).mpr (Finset.mem_image_of_mem f (Finset.mem_univ u)), ?_⟩
      exact hf u
  have hcol_sum : ∀ c ∈ C, ∀ c' ∈ C, ∀ x : ι → ZMod 2,
      c + c' = x → H *ᵥ x = 0 := fun c hc c' hc' x hx ↦ by
    have hx_mem : x ∈ C := hx ▸ C.add_mem hc hc'
    exact Matrix.mem_checkedBy_iff.mp ((LinearCode.isParityCheckMatrix_def C H).mp hH ▸ hx_mem)
  refine ⟨i₀, hbij, ?_⟩
  by_cases hzero : col i₀ = 0
  · refine Or.inl ⟨hzero, hNP, fun c hc c' hc' hp ↦ ?_⟩
    rcases hp.hammingDist_eq_one_or_two with h1 | h2
    · exact h1
    · exfalso
      rw [hammingDist_zmod2_eq_hammingNorm_add] at h2
      obtain ⟨i₁, i₂, hi₁₂, hsum⟩ := eq_single_add_single_of_hammingNorm_eq_two h2
      have hmul0 := hcol_sum c hc c' hc' (Pi.single i₁ 1 + Pi.single i₂ 1) hsum
      rw [Matrix.mulVec_add, mulVec_single_one, mulVec_single_one] at hmul0
      have hcol_eq : col i₁ = col i₂ := (zmod2_pi_add_eq_zero_iff (col i₁) (col i₂)).mp hmul0
      have hi₁_ne : i₁ ≠ i₀ := fun heq ↦ by
        have hmem2 : i₂ ∈ ({i₀}ᶜ : Set ι) := by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact heq ▸ hi₁₂.symm
        have hnz : col i₂ ≠ 0 := hbij.mapsTo hmem2
        apply hnz
        rw [← hcol_eq, heq, hzero]
      have hi₂_ne : i₂ ≠ i₀ := fun heq ↦ by
        have hmem1 : i₁ ∈ ({i₀}ᶜ : Set ι) := by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact heq ▸ hi₁₂
        have hnz : col i₁ ≠ 0 := hbij.mapsTo hmem1
        apply hnz
        rw [hcol_eq, heq, hzero]
      exact hi₁₂ (hbij.injOn hi₁_ne hi₂_ne hcol_eq)
  · refine Or.inr ⟨hzero, hNP, fun c hc c' hc' hp ↦ ?_⟩
    rcases hp.hammingDist_eq_one_or_two with h1 | h2
    · exfalso
      rw [hammingDist_zmod2_eq_hammingNorm_add] at h1
      obtain ⟨i, hsum⟩ := eq_single_of_hammingNorm_eq_one h1
      have hmul0 := hcol_sum c hc c' hc' (Pi.single i 1) hsum
      rw [mulVec_single_one] at hmul0
      by_cases hii₀ : i = i₀
      · exact hzero (hii₀ ▸ hmul0)
      · exact hbij.mapsTo hii₀ hmul0
    · exact h2

private lemma card_option_nonzeroBitVec (r : ℕ) :
    Fintype.card (Option (NonzeroBitVec r)) = 2 ^ r := by
  have hpow1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  rw [Fintype.card_option, card_nonzeroBitVec]
  omega

private lemma rank_eq_of_columns_nonzeroBitVec {r : ℕ}
    {H : Matrix (Fin r) (Option (NonzeroBitVec r)) (ZMod 2)}
    (hsome : ∀ (j : Fin r) (v : NonzeroBitVec r), H j (some v) = v.1 j) :
    H.rank = r := by
  have hsurj : Function.Surjective H.mulVecLin := fun y ↦ by
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy]⟩
    · refine ⟨Pi.single (some ⟨y, hy⟩) 1, ?_⟩
      ext j
      rw [Matrix.mulVecLin_apply, mulVec_single_one]
      exact hsome j ⟨y, hy⟩
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma natCard_checkedBy_eq_pow {r : ℕ}
    {H : Matrix (Fin r) (Option (NonzeroBitVec r)) (ZMod 2)} (hrank : H.rank = r) :
    Nat.card H.checkedBy = 2 ^ (2 ^ r - r) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Matrix.finrank_checkedBy,
    card_option_nonzeroBitVec, hrank, Nat.card_eq_fintype_card, ZMod.card]

/-- Parity-check matrix of the explicit linear Type A code of length `2 ^ r`, having `0` at `none`
and `v.1` at `some v` for each `v : NonzeroBitVec r`. -/
def linearTypeAParityCheckMatrix (r : ℕ) :
    Matrix (Fin r) (Option (NonzeroBitVec r)) (ZMod 2) :=
  Matrix.of fun j o ↦ o.elim 0 (fun v ↦ v.1 j)

/-- Definitional expansion of `linearTypeAParityCheckMatrix`. -/
theorem linearTypeAParityCheckMatrix_def (r : ℕ) :
    linearTypeAParityCheckMatrix r = Matrix.of fun j o ↦ o.elim 0 (fun v ↦ v.1 j) := rfl

@[simp]
theorem linearTypeAParityCheckMatrix_apply_none (r : ℕ) (j : Fin r) :
    linearTypeAParityCheckMatrix r j none = 0 := rfl

@[simp]
theorem linearTypeAParityCheckMatrix_apply_some (r : ℕ) (j : Fin r) (v : NonzeroBitVec r) :
    linearTypeAParityCheckMatrix r j (some v) = v.1 j := rfl

/-- Explicit linear Type A NP1CC of length `2 ^ r`, checked by `linearTypeAParityCheckMatrix r`. -/
def linearTypeACode (r : ℕ) : LinearCode (ZMod 2) (Option (NonzeroBitVec r)) :=
  (linearTypeAParityCheckMatrix r).checkedBy

/-- Definitional expansion of `linearTypeACode`. -/
theorem linearTypeACode_def (r : ℕ) :
    linearTypeACode r = (linearTypeAParityCheckMatrix r).checkedBy := rfl

/-- `linearTypeAParityCheckMatrix r` is a parity-check matrix of `linearTypeACode r`. -/
theorem isParityCheckMatrix_linearTypeACode (r : ℕ) :
    (linearTypeACode r).IsParityCheckMatrix (linearTypeAParityCheckMatrix r) := by
  rw [linearTypeACode_def]
  exact Matrix.isParityCheckMatrix_checkedBy _

/-- Membership characterization for `linearTypeACode r`. -/
@[simp, grind =]
theorem mem_linearTypeACode_iff {r : ℕ} {x : Option (NonzeroBitVec r) → ZMod 2} :
    x ∈ linearTypeACode r ↔ ∑ v : NonzeroBitVec r, x (some v) • v.1 = 0 := by
  rw [linearTypeACode_def, Matrix.mem_checkedBy_iff]
  simp only [funext_iff, Matrix.mulVec, dotProduct, Fintype.sum_option,
    linearTypeAParityCheckMatrix_apply_none, linearTypeAParityCheckMatrix_apply_some,
    zero_mul, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  refine forall_congr' fun j ↦ ?_
  simp only [mul_comm]

/-- `linearTypeAParityCheckMatrix r` has full row rank `r`. -/
theorem rank_linearTypeAParityCheckMatrix (r : ℕ) :
    (linearTypeAParityCheckMatrix r).rank = r :=
  rank_eq_of_columns_nonzeroBitVec fun j v ↦ linearTypeAParityCheckMatrix_apply_some r j v

/-- `linearTypeACode r` has cardinality `2 ^ (2 ^ r - r)`. -/
theorem natCard_linearTypeACode (r : ℕ) :
    Nat.card (linearTypeACode r) = 2 ^ (2 ^ r - r) :=
  natCard_checkedBy_eq_pow (rank_linearTypeAParityCheckMatrix r)

/-- For every `r ≥ 1`, `linearTypeACode r` is a Type A NP1CC. -/
theorem isTypeA_linearTypeACode {r : ℕ} (hr : 1 ≤ r) :
    IsTypeA (linearTypeACode r : Set (Option (NonzeroBitVec r) → ZMod 2)) := by
  have hNP : IsNP1CC (linearTypeACode r : Set (Option (NonzeroBitVec r) → ZMod 2)) := by
    rw [ex_linearNP1CC_iff hr (card_option_nonzeroBitVec r) (natCard_linearTypeACode r)
      (isParityCheckMatrix_linearTypeACode r) (rank_linearTypeAParityCheckMatrix r)]
    intro v hv
    exact ⟨some ⟨v, hv⟩, funext fun j ↦ linearTypeAParityCheckMatrix_apply_some r j ⟨v, hv⟩⟩
  obtain ⟨i₀, hbij, hcases⟩ := ex_linearNP1CC_cases hr (card_option_nonzeroBitVec r)
    (natCard_linearTypeACode r) (isParityCheckMatrix_linearTypeACode r)
    (rank_linearTypeAParityCheckMatrix r) hNP
  have hi₀_eq : i₀ = none := by
    by_contra hne
    have hnone : (none : Option (NonzeroBitVec r)) ∈ ({i₀}ᶜ : Set (Option (NonzeroBitVec r))) := by
      simp [Ne.symm hne]
    have hnz : (fun j ↦ linearTypeAParityCheckMatrix r j none) ≠ 0 := hbij.mapsTo hnone
    exact hnz (funext fun j ↦ linearTypeAParityCheckMatrix_apply_none r j)
  rcases hcases with ⟨_, hA⟩ | ⟨hne, _⟩
  · exact hA
  · exfalso
    apply hne
    rw [hi₀_eq]
    exact funext fun j ↦ linearTypeAParityCheckMatrix_apply_none r j

/-- Parity-check matrix of the explicit linear Type B code of length `2 ^ r`, having `v₀.1` at
`none` and `v.1` at `some v` for each `v : NonzeroBitVec r`. -/
def linearTypeBParityCheckMatrix (r : ℕ) (v₀ : NonzeroBitVec r) :
    Matrix (Fin r) (Option (NonzeroBitVec r)) (ZMod 2) :=
  Matrix.of fun j o ↦ o.elim (v₀.1 j) (fun v ↦ v.1 j)

/-- Definitional expansion of `linearTypeBParityCheckMatrix`. -/
theorem linearTypeBParityCheckMatrix_def (r : ℕ) (v₀ : NonzeroBitVec r) :
    linearTypeBParityCheckMatrix r v₀ = Matrix.of fun j o ↦ o.elim (v₀.1 j) (fun v ↦ v.1 j) :=
  rfl

@[simp]
theorem linearTypeBParityCheckMatrix_apply_none (r : ℕ) (v₀ : NonzeroBitVec r) (j : Fin r) :
    linearTypeBParityCheckMatrix r v₀ j none = v₀.1 j := rfl

@[simp]
theorem linearTypeBParityCheckMatrix_apply_some (r : ℕ) (v₀ : NonzeroBitVec r) (j : Fin r)
    (v : NonzeroBitVec r) :
    linearTypeBParityCheckMatrix r v₀ j (some v) = v.1 j := rfl

/-- Explicit linear Type B NP1CC of length `2 ^ r`, checked by
`linearTypeBParityCheckMatrix r v₀`. -/
def linearTypeBCode (r : ℕ) (v₀ : NonzeroBitVec r) :
    LinearCode (ZMod 2) (Option (NonzeroBitVec r)) :=
  (linearTypeBParityCheckMatrix r v₀).checkedBy

/-- Definitional expansion of `linearTypeBCode`. -/
theorem linearTypeBCode_def (r : ℕ) (v₀ : NonzeroBitVec r) :
    linearTypeBCode r v₀ = (linearTypeBParityCheckMatrix r v₀).checkedBy := rfl

/-- `linearTypeBParityCheckMatrix r v₀` is a parity-check matrix of `linearTypeBCode r v₀`. -/
theorem isParityCheckMatrix_linearTypeBCode (r : ℕ) (v₀ : NonzeroBitVec r) :
    (linearTypeBCode r v₀).IsParityCheckMatrix (linearTypeBParityCheckMatrix r v₀) := by
  rw [linearTypeBCode_def]
  exact Matrix.isParityCheckMatrix_checkedBy _

/-- Membership characterization for `linearTypeBCode r v₀`. -/
@[simp, grind =]
theorem mem_linearTypeBCode_iff {r : ℕ} {v₀ : NonzeroBitVec r}
    {x : Option (NonzeroBitVec r) → ZMod 2} :
    x ∈ linearTypeBCode r v₀ ↔ x none • v₀.1 + ∑ v : NonzeroBitVec r, x (some v) • v.1 = 0 := by
  rw [linearTypeBCode_def, Matrix.mem_checkedBy_iff]
  simp only [funext_iff, Matrix.mulVec, dotProduct, Fintype.sum_option,
    linearTypeBParityCheckMatrix_apply_none, linearTypeBParityCheckMatrix_apply_some,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  refine forall_congr' fun j ↦ ?_
  simp only [mul_comm]

/-- `linearTypeBParityCheckMatrix r v₀` has full row rank `r`. -/
theorem rank_linearTypeBParityCheckMatrix (r : ℕ) (v₀ : NonzeroBitVec r) :
    (linearTypeBParityCheckMatrix r v₀).rank = r :=
  rank_eq_of_columns_nonzeroBitVec fun j v ↦ linearTypeBParityCheckMatrix_apply_some r v₀ j v

/-- `linearTypeBCode r v₀` has cardinality `2 ^ (2 ^ r - r)`. -/
theorem natCard_linearTypeBCode (r : ℕ) (v₀ : NonzeroBitVec r) :
    Nat.card (linearTypeBCode r v₀) = 2 ^ (2 ^ r - r) :=
  natCard_checkedBy_eq_pow (rank_linearTypeBParityCheckMatrix r v₀)

/-- For every `r ≥ 1` and `v₀ : NonzeroBitVec r`, `linearTypeBCode r v₀` is a Type B NP1CC. -/
theorem isTypeB_linearTypeBCode {r : ℕ} (hr : 1 ≤ r) (v₀ : NonzeroBitVec r) :
    IsTypeB (linearTypeBCode r v₀ : Set (Option (NonzeroBitVec r) → ZMod 2)) := by
  have hNP : IsNP1CC (linearTypeBCode r v₀ : Set (Option (NonzeroBitVec r) → ZMod 2)) := by
    rw [ex_linearNP1CC_iff hr (card_option_nonzeroBitVec r) (natCard_linearTypeBCode r v₀)
      (isParityCheckMatrix_linearTypeBCode r v₀) (rank_linearTypeBParityCheckMatrix r v₀)]
    intro v hv
    exact ⟨some ⟨v, hv⟩, funext fun j ↦ linearTypeBParityCheckMatrix_apply_some r v₀ j ⟨v, hv⟩⟩
  obtain ⟨i₀, _, hcases⟩ := ex_linearNP1CC_cases hr (card_option_nonzeroBitVec r)
    (natCard_linearTypeBCode r v₀) (isParityCheckMatrix_linearTypeBCode r v₀)
    (rank_linearTypeBParityCheckMatrix r v₀) hNP
  have hi₀_nz : (fun j ↦ linearTypeBParityCheckMatrix r v₀ j i₀) ≠ 0 := by
    cases i₀ with
    | none => exact v₀.2
    | some v => exact v.2
  rcases hcases with ⟨h0, _⟩ | ⟨_, hB⟩
  · exact False.elim (hi₀_nz h0)
  · exact hB

/-- Non-vacuity witness: for every `r ≥ 1`, there exists a linear Type A NP1CC of length
`2 ^ r`. -/
theorem exists_isTypeA {r : ℕ} (hr : 1 ≤ r) :
    ∃ C : Set (Option (NonzeroBitVec r) → ZMod 2), IsTypeA C :=
  ⟨linearTypeACode r, isTypeA_linearTypeACode hr⟩

/-- Non-vacuity witness: for every `r ≥ 1`, there exists a linear Type B NP1CC of length
`2 ^ r`. -/
theorem exists_isTypeB {r : ℕ} (hr : 1 ≤ r) :
    ∃ C : Set (Option (NonzeroBitVec r) → ZMod 2), IsTypeB C :=
  let v₀ : NonzeroBitVec r :=
    ⟨Pi.single ⟨0, hr⟩ (1 : ZMod 2), fun h ↦ by simpa using congrFun h ⟨0, hr⟩⟩
  ⟨linearTypeBCode r v₀, isTypeB_linearTypeBCode hr v₀⟩

end LinearExample

end Papers.arxiv_2405_00258
