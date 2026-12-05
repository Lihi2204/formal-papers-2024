module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namrata Arvind, Saikat Panja, "Character
   covering number of $\mathrm{PSL}_2 (q)$", arXiv:2402.10467v1, https://arxiv.org/abs/2402.10467v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2402_10467.EvenCase
public import Papers.arxiv_2402_10467.OddCaseOneModFour
public import Papers.arxiv_2402_10467.OddCaseThreeModFour
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.Tactic
import TauCeti.RepresentationTheory.CharacterTable.Table
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Main Theorem: Character Covering Number of $\mathrm{PSL}_2(q)$

Assembles the main theorem of Arvind–Panja (`arXiv:2402.10467`, Theorem 1.1) across arbitrary
finite fields `F : Type*` of cardinality `8 ≤ Fintype.card F`, proved under standard Lean axioms.

## Main declarations

* Group-isomorphism invariance and ring-isomorphism functoriality:
  `characterCoveringNumber_eq_of_mulEquiv`, `slMulEquivOfRingEquiv`, `pslMulEquivOfRingEquiv`.
* Repaired main theorems: `isPowerCovering_psl_three`, `isPowerCovering_psl_four`,
  `isPowerCovering_psl_three_of_ne_one`, `isPowerCovering_psl_four_of_ne_one`,
  `exists_nontrivial_not_isPowerCovering_three_of_three_mod_four`, `characterCoveringNumber_psl`,
  `main_theorem_psl`, and `characterCoveringNumber_psl_galoisField`.
* Counterexamples and regime witnesses: `main_theorem_literal_counterexample`,
  `even_middle_display_counterexample`, and concrete evaluations on `F₈`, `F₁₆`, `F₉`, `F₁₁`.

## Source correspondence

* `arXiv:2402.10467`, `main.tex` (abstract, lines 104–109), `intro.tex` (`\label{thm:main}`,
  Theorem 1.1, lines 30–32), and `even.tex` (line 88).
-/

public section

open scoped MatrixGroups

namespace Papers.arxiv_2402_10467

universe u v

/-! ### Section 1: Group Isomorphism Invariance -/

section MulEquivInvariance

private lemma charPairing_comp_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    [Fintype G] [Fintype H] (e : G ≃* H) (χ ψ : H → ℂ) (n : ℕ) :
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, (χ ∘ e) g ^ n * (ψ ∘ e) g⁻¹ =
      (Nat.card H : ℂ)⁻¹ * ∑ h : H, χ h ^ n * ψ h⁻¹ := by
  rw [Nat.card_congr e.toEquiv]; congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun g ↦ by simp [Function.comp_apply, map_inv]

private lemma mem_irreducibleCharacters_comp_mulEquiv {A : Type*} {B : Type*}
    [Group A] [Group B] (f : A ≃* B) {φ : B → ℂ}
    (hφ : φ ∈ TauCeti.irreducibleCharacters ℂ B) :
    φ ∘ f ∈ TauCeti.irreducibleCharacters ℂ A := by
  obtain ⟨n, ρ, hρ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hφ
  exact TauCeti.mem_irreducibleCharacters_iff.mpr
    ⟨n, ρ.comp (f : A →* B), (MulEquiv.isIrreducible_comp_equiv_iff f ρ).mpr hρ, rfl⟩

/-- Pulling back along a group isomorphism `e : G ≃* H` preserves membership in
`TauCeti.irreducibleCharacters ℂ`. -/
theorem mem_irreducibleCharacters_comp_mulEquiv_iff {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) {ψ : H → ℂ} :
    ψ ∘ e ∈ TauCeti.irreducibleCharacters ℂ G ↔ ψ ∈ TauCeti.irreducibleCharacters ℂ H := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_irreducibleCharacters_comp_mulEquiv e h⟩
  have hback : (ψ ∘ e) ∘ e.symm = ψ := funext fun y ↦ by simp
  exact hback ▸ mem_irreducibleCharacters_comp_mulEquiv e.symm h

/-- Pulling back along a group isomorphism `e : G ≃* H` preserves `IsFaithfulCharacter`. -/
theorem isFaithfulCharacter_comp_mulEquiv_iff {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) {χ : H → ℂ} :
    IsFaithfulCharacter (χ ∘ e) ↔ IsFaithfulCharacter χ := by
  rw [isFaithfulCharacter_iff, isFaithfulCharacter_iff]
  refine ⟨fun h y hy ↦ ?_, fun h g hg ↦ ?_⟩
  · have hg : e.symm y = 1 := h (e.symm y) (by simpa [Function.comp_apply] using hy)
    simpa using congrArg e hg
  · exact e.injective (h (e g) (by simpa [Function.comp_apply] using hg) |>.trans (map_one e).symm)

/-- Pulling back along a group isomorphism `e : G ≃* H` preserves `IsPowerCovering`. -/
theorem isPowerCovering_comp_mulEquiv_iff {G : Type u} {H : Type v} [Group G] [Group H]
    [Fintype G] [Fintype H] (e : G ≃* H) {χ : H → ℂ} {n : ℕ} :
    IsPowerCovering (χ ∘ e) n ↔ IsPowerCovering χ n := by
  rw [isPowerCovering_iff, isPowerCovering_iff]
  refine ⟨fun h ψ hψ ↦ ?_, fun h φ hφ ↦ ?_⟩
  · rw [← charPairing_comp_mulEquiv e χ ψ n]
    exact h (ψ ∘ e) ((mem_irreducibleCharacters_comp_mulEquiv_iff e).mpr hψ)
  · have hφ' : φ ∘ e.symm ∈ TauCeti.irreducibleCharacters ℂ H :=
      (mem_irreducibleCharacters_comp_mulEquiv_iff e.symm).mpr hφ
    have hcomp : (φ ∘ e.symm) ∘ e = φ := funext fun g ↦ by simp
    have hpair := h (φ ∘ e.symm) hφ'
    rw [← charPairing_comp_mulEquiv e χ (φ ∘ e.symm) n, hcomp] at hpair
    exact hpair

/-- Pulling back along a group isomorphism `e : G ≃* H` preserves `coveringExponent`. -/
@[simp]
theorem coveringExponent_comp_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    [Fintype G] [Fintype H] (e : G ≃* H) (χ : H → ℂ) :
    coveringExponent (χ ∘ e) = coveringExponent χ := by
  simp only [coveringExponent_def, isPowerCovering_comp_mulEquiv_iff]

/-- Group-isomorphism invariance of `characterCoveringNumber`. -/
theorem characterCoveringNumber_eq_of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    [Fintype G] [Fintype H] (e : G ≃* H) :
    characterCoveringNumber G = characterCoveringNumber H := by
  rw [characterCoveringNumber_def, characterCoveringNumber_def]
  congr 1; ext m; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨φ, ⟨hφ, hf⟩, rfl⟩
    refine ⟨φ ∘ e.symm, ⟨(mem_irreducibleCharacters_comp_mulEquiv_iff e.symm).mpr hφ,
      (isFaithfulCharacter_comp_mulEquiv_iff e.symm).mpr hf⟩, ?_⟩
    exact coveringExponent_comp_mulEquiv e.symm φ
  · rintro ⟨χ, ⟨hχ, hf⟩, rfl⟩
    exact ⟨χ ∘ e, ⟨(mem_irreducibleCharacters_comp_mulEquiv_iff e).mpr hχ,
      (isFaithfulCharacter_comp_mulEquiv_iff e).mpr hf⟩, coveringExponent_comp_mulEquiv e χ⟩

end MulEquivInvariance

/-! ### Section 2: Functoriality on `PSL(2, F)` and Descent to `GaloisField` -/

section RingEquivPSL

/-- A ring isomorphism `e : F ≃+* K` induces a group isomorphism `SL(2, F) ≃* SL(2, K)`. -/
def slMulEquivOfRingEquiv {F : Type u} {K : Type v} [CommRing F] [CommRing K] (e : F ≃+* K) :
    SL(2, F) ≃* SL(2, K) where
  toFun := Matrix.SpecialLinearGroup.map (e : F →+* K)
  invFun := Matrix.SpecialLinearGroup.map (e.symm : K →+* F)
  left_inv A := by ext i j; simp
  right_inv B := by ext i j; simp
  map_mul' := map_mul (Matrix.SpecialLinearGroup.map (e : F →+* K))

private def pslMapOfRingEquiv {F : Type u} {K : Type v} [CommRing F] [CommRing K] (e : F ≃+* K) :
    PSL(2, F) →* PSL(2, K) :=
  QuotientGroup.lift (Subgroup.center SL(2, F))
    ((QuotientGroup.mk' (Subgroup.center SL(2, K))).comp (slMulEquivOfRingEquiv e))
    fun z hz ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      rw [Subgroup.mem_center_iff] at hz ⊢
      intro B
      obtain ⟨A, rfl⟩ := (slMulEquivOfRingEquiv e).surjective B
      change (slMulEquivOfRingEquiv e) A * (slMulEquivOfRingEquiv e) z =
        (slMulEquivOfRingEquiv e) z * (slMulEquivOfRingEquiv e) A
      rw [← map_mul, ← map_mul, hz A]

/-- A ring isomorphism `e : F ≃+* K` induces a group isomorphism `PSL(2, F) ≃* PSL(2, K)`. -/
def pslMulEquivOfRingEquiv {F : Type u} {K : Type v} [CommRing F] [CommRing K] (e : F ≃+* K) :
    PSL(2, F) ≃* PSL(2, K) where
  toFun := pslMapOfRingEquiv e
  invFun := pslMapOfRingEquiv e.symm
  left_inv x := QuotientGroup.induction_on x fun A ↦
    congrArg (QuotientGroup.mk' _) ((slMulEquivOfRingEquiv e).left_inv A)
  right_inv y := QuotientGroup.induction_on y fun B ↦
    congrArg (QuotientGroup.mk' _) ((slMulEquivOfRingEquiv e).right_inv B)
  map_mul' := map_mul (pslMapOfRingEquiv e)

private lemma exists_galoisField_psl_mulEquiv (F : Type*) [Field F] [Fintype F] :
    ∃ (p r : ℕ) (_ : Fact p.Prime) (_ : Fintype (GaloisField p r))
      (_ : Fintype PSL(2, GaloisField p r)), 1 ≤ r ∧
        Fintype.card (GaloisField p r) = Fintype.card F ∧
        Nonempty (PSL(2, F) ≃* PSL(2, GaloisField p r)) := by
  let p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : CharP F p := ringChar.charP F
  let : Algebra (ZMod p) F := ZMod.algebra F p
  obtain ⟨n, _, hcard⟩ := FiniteField.card F p
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite _
  let _ : Fintype PSL(2, GaloisField p n) := Fintype.ofFinite _
  let eF : F ≃+* GaloisField p n :=
    (GaloisField.algEquivGaloisFieldOfFintype p n hcard).toRingEquiv
  exact ⟨p, n, inferInstance, inferInstance, inferInstance, n.pos,
    (Fintype.card_congr eF.toEquiv).symm, ⟨pslMulEquivOfRingEquiv eF⟩⟩

end RingEquivPSL

/-! ### Section 3: Repaired Main Theorem for $\mathrm{PSL}_2(q)$ ($q \ge 8$) -/

section MainTheorem

private lemma isSimpleGroup_psl_of_eight_le (F : Type*) [Field F] [Fintype F]
    (hq8 : 8 ≤ Fintype.card F) : IsSimpleGroup PSL(2, F) :=
  Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [Nat.card_eq_fintype_card]; omega)

/-- For `#F ≥ 8`, an irreducible character `χ ∈ Irr(PSL(2, F))` is faithful iff `χ ≠ 1`. -/
theorem isFaithfulCharacter_psl_iff_ne_one_of_eight_le (F : Type*) [Field F] [Fintype F]
    (hq8 : 8 ≤ Fintype.card F) {χ : PSL(2, F) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) :
    IsFaithfulCharacter χ ↔ χ ≠ 1 :=
  @isFaithfulCharacter_iff_ne_one_of_isSimpleGroup _ _ _
    (isSimpleGroup_psl_of_eight_le F hq8) _ hχ

/-- If `8 ≤ #F` and neither `#F ≡ 3 (mod 4)` nor `#F = 2 ^ (2 * m + 1)`, every faithful
irreducible complex character `χ` of `PSL(2, F)` satisfies `IsPowerCovering χ 3`. -/
theorem isPowerCovering_psl_three (F : Type*) [Field F] [Fintype F] [Fintype PSL(2, F)]
    (hq8 : 8 ≤ Fintype.card F)
    (hne : ¬ (Fintype.card F % 4 = 3 ∨ ∃ m : ℕ, Fintype.card F = 2 ^ (2 * m + 1)))
    {χ : PSL(2, F) → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F))
    (hfaith : IsFaithfulCharacter χ) :
    IsPowerCovering χ 3 := by
  obtain ⟨p, r, _, _, _, _, hcard_eq, ⟨eG⟩⟩ := exists_galoisField_psl_mulEquiv F
  rw [← isPowerCovering_comp_mulEquiv_iff eG.symm]
  have hχ' := (mem_irreducibleCharacters_comp_mulEquiv_iff eG.symm).mpr hχ
  have hf' := (isFaithfulCharacter_comp_mulEquiv_iff eG.symm).mpr hfaith
  by_cases heven : Fintype.card (GaloisField p r) % 2 = 0
  · have hchar : ringChar (GaloisField p r) = 2 :=
      ringChar_eq_two_iff_even_card.mpr (Nat.even_iff.mpr heven)
    have hndvd : ¬ (3 ∣ Fintype.card (GaloisField p r) + 1) := by
      rw [three_dvd_card_add_one_iff_exists_odd_pow (GaloisField p r) hchar, hcard_eq]
      exact fun h ↦ hne (Or.inr h)
    exact isPowerCovering_psl_of_char_two_three_of_not_dvd (GaloisField p r) hchar
      (by omega) hndvd hχ' hf'
  · have hq1 : Fintype.card (GaloisField p r) % 4 = 1 := by
      have hnot3 : Fintype.card (GaloisField p r) % 4 ≠ 3 := fun h ↦ hne (Or.inl (hcard_eq ▸ h))
      omega
    exact isPowerCovering_psl_of_one_mod_four_three (GaloisField p r) hq1 hχ' hf'

/-- For any finite field `F : Type*` with `8 ≤ #F`, every faithful irreducible complex character
`χ` of `PSL(2, F)` satisfies `IsPowerCovering χ 4`. -/
theorem isPowerCovering_psl_four (F : Type*) [Field F] [Fintype F] [Fintype PSL(2, F)]
    (hq8 : 8 ≤ Fintype.card F) {χ : PSL(2, F) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F))
    (hfaith : IsFaithfulCharacter χ) :
    IsPowerCovering χ 4 := by
  obtain ⟨p, r, _, _, _, _, hcard_eq, ⟨eG⟩⟩ := exists_galoisField_psl_mulEquiv F
  rw [← isPowerCovering_comp_mulEquiv_iff eG.symm]
  have hχ' := (mem_irreducibleCharacters_comp_mulEquiv_iff eG.symm).mpr hχ
  have hf' := (isFaithfulCharacter_comp_mulEquiv_iff eG.symm).mpr hfaith
  by_cases heven : Fintype.card (GaloisField p r) % 2 = 0
  · exact isPowerCovering_psl_of_char_two_four (GaloisField p r)
      (ringChar_eq_two_iff_even_card.mpr (Nat.even_iff.mpr heven)) (by omega) hχ' hf'
  · rcases (show Fintype.card (GaloisField p r) % 4 = 1 ∨
        Fintype.card (GaloisField p r) % 4 = 3 by omega) with hq1 | hq3
    · exact (isPowerCovering_psl_of_one_mod_four_three (GaloisField p r) hq1 hχ'
        hf').mono_of_mem_irreducibleCharacters hχ' (by omega)
    · exact isPowerCovering_psl_of_three_mod_four_four (GaloisField p r) hq3
        (by omega) hχ' hf'

/-- If `8 ≤ #F` and neither `#F ≡ 3 (mod 4)` nor `#F = 2 ^ (2 * m + 1)`, every nontrivial
irreducible complex character `χ` of `PSL(2, F)` satisfies `IsPowerCovering χ 3`. -/
theorem isPowerCovering_psl_three_of_ne_one (F : Type*) [Field F] [Fintype F]
    [Fintype PSL(2, F)] (hq8 : 8 ≤ Fintype.card F)
    (hne : ¬ (Fintype.card F % 4 = 3 ∨ ∃ m : ℕ, Fintype.card F = 2 ^ (2 * m + 1)))
    {χ : PSL(2, F) → ℂ} (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) (hne1 : χ ≠ 1) :
    IsPowerCovering χ 3 :=
  isPowerCovering_psl_three F hq8 hne hχ
    ((isFaithfulCharacter_psl_iff_ne_one_of_eight_le F hq8 hχ).mpr hne1)

/-- Nontrivial-character form of `isPowerCovering_psl_four` for any `#F ≥ 8`. -/
theorem isPowerCovering_psl_four_of_ne_one (F : Type*) [Field F] [Fintype F]
    [Fintype PSL(2, F)] (hq8 : 8 ≤ Fintype.card F) {χ : PSL(2, F) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F)) (hne1 : χ ≠ 1) :
    IsPowerCovering χ 4 :=
  isPowerCovering_psl_four F hq8 hχ
    ((isFaithfulCharacter_psl_iff_ne_one_of_eight_le F hq8 hχ).mpr hne1)

/-- Whenever `8 ≤ #F` and `#F ≡ 3 (mod 4)`, there exists a nontrivial faithful irreducible
character `χ ∈ Irr(PSL(2, F))` whose cube does not cover `Irr(PSL(2, F))` (the split cuspidal
characters `η₁, η₂`), demonstrating why exponent `4` is also required for `#F ≡ 3 (mod 4)`. -/
theorem exists_nontrivial_not_isPowerCovering_three_of_three_mod_four (F : Type*) [Field F]
    [Fintype F] [Fintype PSL(2, F)] (hq8 : 8 ≤ Fintype.card F)
    (hq3 : Fintype.card F % 4 = 3) :
    ∃ χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F),
      χ ≠ 1 ∧ IsFaithfulCharacter χ ∧ ¬ IsPowerCovering χ 3 ∧ IsPowerCovering χ 4 := by
  obtain ⟨p, r, _, _, _, _, hcard_eq, ⟨eG⟩⟩ := exists_galoisField_psl_mulEquiv F
  let K := GaloisField p r
  have hq8K : 8 ≤ Fintype.card K := hcard_eq.symm ▸ hq8
  have hq3K : Fintype.card K % 4 = 3 := hcard_eq.symm ▸ hq3
  have hη₀ := Complex.isPrimitiveRoot_exp (Fintype.card K + 1) (Nat.succ_ne_zero _)
  let η₁ := pslOddEta1 K (QuadraticExt K) hq3K hη₀
  have hmemK : η₁.character ∈ TauCeti.irreducibleCharacters ℂ PSL(2, K) :=
    character_pslOddEta1_mem_irreducibleCharacters K (QuadraticExt K) hq3K hη₀
  have hne1K : η₁.character ≠ 1 := fun h ↦ by
    have hv := congrFun h pslRepI
    rw [Pi.one_apply, character_pslOddEta1_pslRepI] at hv
    have h3 : (Fintype.card K : ℂ) = ((3 : ℕ) : ℂ) := by linear_combination 2 * hv
    have := Nat.cast_injective h3; omega
  have hmemF : η₁.character ∘ eG ∈ TauCeti.irreducibleCharacters ℂ PSL(2, F) :=
    (mem_irreducibleCharacters_comp_mulEquiv_iff eG).mpr hmemK
  have hne1F : η₁.character ∘ eG ≠ 1 := fun h ↦ hne1K (funext fun y ↦ by
    obtain ⟨g, rfl⟩ := eG.surjective y
    exact (congrFun h g).trans (Pi.one_apply _))
  refine ⟨η₁.character ∘ eG, hmemF, hne1F,
    (isFaithfulCharacter_psl_iff_ne_one_of_eight_le F hq8 hmemF).mpr hne1F, ?_, ?_⟩
  · rw [isPowerCovering_comp_mulEquiv_iff eG]
    exact not_isPowerCovering_pslOddEta1_three K (QuadraticExt K) hq3K hη₀
  · rw [isPowerCovering_comp_mulEquiv_iff eG]
    exact isPowerCovering_pslOddEta1_four K (QuadraticExt K) hq3K hη₀ (by omega)

/-- For any finite field `F : Type*` of cardinality `#F ≥ 8`, `characterCoveringNumber PSL(2, F)`
equals `4` if and only if `#F ≡ 3 (mod 4)` or `#F = 2 ^ (2 * m + 1)` for some `m : ℕ`, and equals
`3` otherwise. -/
theorem characterCoveringNumber_psl (F : Type*) [Field F] [Fintype F] [Fintype PSL(2, F)]
    (hq8 : 8 ≤ Fintype.card F) :
    (characterCoveringNumber PSL(2, F) = 4 ↔
      Fintype.card F % 4 = 3 ∨ ∃ m : ℕ, Fintype.card F = 2 ^ (2 * m + 1)) ∧
    (characterCoveringNumber PSL(2, F) = 3 ↔
      ¬ (Fintype.card F % 4 = 3 ∨ ∃ m : ℕ, Fintype.card F = 2 ^ (2 * m + 1))) := by
  obtain ⟨p, r, _, _, _, _, hcard_eq, ⟨eG⟩⟩ := exists_galoisField_psl_mulEquiv F
  let K := GaloisField p r
  have hq8K : 8 ≤ Fintype.card K := hcard_eq.symm ▸ hq8
  have hcov : characterCoveringNumber PSL(2, F) = characterCoveringNumber PSL(2, K) :=
    characterCoveringNumber_eq_of_mulEquiv eG
  have hcond : (Fintype.card F % 4 = 3 ∨ ∃ m : ℕ, Fintype.card F = 2 ^ (2 * m + 1)) ↔
      (Fintype.card K % 4 = 3 ∨ ∃ m : ℕ, Fintype.card K = 2 ^ (2 * m + 1)) := by
    rw [hcard_eq]
  have hbranches :
      ((Fintype.card K % 4 = 3 ∨ ∃ m : ℕ, Fintype.card K = 2 ^ (2 * m + 1)) →
        characterCoveringNumber PSL(2, K) = 4) ∧
      (¬ (Fintype.card K % 4 = 3 ∨ ∃ m : ℕ, Fintype.card K = 2 ^ (2 * m + 1)) →
        characterCoveringNumber PSL(2, K) = 3) := by
    by_cases heven : Fintype.card K % 2 = 0
    · have hchar : ringChar K = 2 := ringChar_eq_two_iff_even_card.mpr (Nat.even_iff.mpr heven)
      have hnot3 : Fintype.card K % 4 ≠ 3 := by omega
      have hchar2 := characterCoveringNumber_psl_of_char_two K hchar hq8K
      have heqv := three_dvd_card_add_one_iff_exists_odd_pow K hchar
      constructor
      · rintro (h3 | ⟨m, hm⟩)
        · exact absurd h3 hnot3
        · rw [hchar2, ite_eq_left (heqv.mpr ⟨m, hm⟩)]
      · intro hne
        rw [hchar2, ite_eq_right (fun hd ↦ hne (Or.inr (heqv.mp hd)))]
    · rcases (show Fintype.card K % 4 = 1 ∨ Fintype.card K % 4 = 3 by omega) with hq1 | hq3
      · have hne : ¬ (Fintype.card K % 4 = 3 ∨ ∃ m : ℕ, Fintype.card K = 2 ^ (2 * m + 1)) := by
          rintro (h3 | ⟨m, hm⟩)
          · omega
          · have h2 : 2 ^ (2 * m + 1) % 2 = 0 := by rw [pow_succ]; omega
            omega
        exact ⟨fun h ↦ (hne h).elim, fun _ ↦ characterCoveringNumber_psl_of_one_mod_four K hq1⟩
      · exact ⟨fun _ ↦ characterCoveringNumber_psl_of_three_mod_four K hq3 hq8K,
          fun hne ↦ (hne (Or.inl hq3)).elim⟩
  rw [hcov, hcond]
  classical
  by_cases h : Fintype.card K % 4 = 3 ∨ ∃ m : ℕ, Fintype.card K = 2 ^ (2 * m + 1)
  · have hv := hbranches.1 h
    exact ⟨⟨fun _ ↦ h, fun _ ↦ hv⟩, ⟨fun h3 ↦ by omega, fun hn ↦ (hn h).elim⟩⟩
  · have hv := hbranches.2 h
    exact ⟨⟨fun h4 ↦ by omega, fun hc ↦ (h hc).elim⟩, ⟨fun _ ↦ h, fun _ ↦ hv⟩⟩

/-- Combined simplicity and character covering number classification of `PSL(2, F)` for any finite
field `F : Type*` with `8 ≤ #F`. -/
theorem main_theorem_psl (F : Type*) [Field F] [Fintype F] [Fintype PSL(2, F)]
    (hq8 : 8 ≤ Fintype.card F) :
    IsSimpleGroup PSL(2, F) ∧
      (characterCoveringNumber PSL(2, F) = 4 ↔
        Fintype.card F % 4 = 3 ∨ ∃ m : ℕ, Fintype.card F = 2 ^ (2 * m + 1)) ∧
      (characterCoveringNumber PSL(2, F) = 3 ↔
        ¬ (Fintype.card F % 4 = 3 ∨ ∃ m : ℕ, Fintype.card F = 2 ^ (2 * m + 1))) :=
  ⟨isSimpleGroup_psl_of_eight_le F hq8, characterCoveringNumber_psl F hq8⟩

/-- Specialization of the character covering number classification to `GaloisField p r`
(`8 ≤ p ^ r`): `characterCoveringNumber PSL(2, GaloisField p r)` equals `4` iff
`p ^ r % 4 = 3 ∨ (p = 2 ∧ Odd r)` and `3` otherwise. -/
theorem characterCoveringNumber_psl_galoisField (p r : ℕ) [Fact p.Prime]
    [Fintype PSL(2, GaloisField p r)] (hq8 : 8 ≤ p ^ r) :
    characterCoveringNumber PSL(2, GaloisField p r) =
      if p ^ r % 4 = 3 ∨ (p = 2 ∧ Odd r) then 4 else 3 := by
  let _ : Fintype (GaloisField p r) := Fintype.ofFinite _
  have hr0 : r ≠ 0 := by rintro rfl; norm_num at hq8
  have hcard : Fintype.card (GaloisField p r) = p ^ r :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card p (n := r) hr0)
  have hex_iff : (∃ m : ℕ, p ^ r = 2 ^ (2 * m + 1)) ↔ (p = 2 ∧ Odd r) := by
    constructor
    · rintro ⟨m, hm⟩
      have hd : p ∣ 2 ^ (2 * m + 1) := hm ▸ dvd_pow_self p hr0
      have hp2 : p = 2 :=
        ((Nat.dvd_prime Nat.prime_two).mp ((Fact.out : Nat.Prime p).dvd_of_dvd_pow hd)).resolve_left
          (Fact.out : Nat.Prime p).ne_one
      have hr : r = 2 * m + 1 := Nat.pow_right_injective (by omega) (hp2 ▸ hm)
      exact ⟨hp2, ⟨m, hr⟩⟩
    · rintro ⟨rfl, ⟨m, rfl⟩⟩; exact ⟨m, rfl⟩
  have hmain := characterCoveringNumber_psl (GaloisField p r) (hcard ▸ hq8)
  rw [hcard] at hmain
  split_ifs with h
  · exact hmain.1.mpr (Or.imp_right hex_iff.mpr h)
  · exact hmain.2.mpr fun hc ↦ h (Or.imp_right hex_iff.mp hc)

end MainTheorem

/-! ### Section 4: Errata Counterexamples and Concrete Regime Witnesses -/

section CounterexamplesAndWitnesses

/-- Counterexample on `PSL(2, ZMod 11)`: `11 ≥ 8` is a prime not of the form `2 ^ (2m + 1)`,
`PSL(2, ZMod 11)` is simple, yet its character covering number is `4 ≠ 3` and a nontrivial faithful
irreducible character fails to cover `Irr(PSL(2, ZMod 11))` at power `3` while covering at `4`. -/
theorem main_theorem_literal_counterexample :
    Fintype.card (ZMod 11) = 11 ∧ 8 ≤ Fintype.card (ZMod 11) ∧ IsSimpleGroup PSL(2, ZMod 11) ∧
      ¬ (∃ m : ℕ, Fintype.card (ZMod 11) = 2 ^ (2 * m + 1)) ∧
      characterCoveringNumber PSL(2, ZMod 11) = 4 ∧
      characterCoveringNumber PSL(2, ZMod 11) ≠ 3 ∧
      ∃ χ ∈ TauCeti.irreducibleCharacters ℂ PSL(2, ZMod 11),
        χ ≠ 1 ∧ IsFaithfulCharacter χ ∧ ¬ IsPowerCovering χ 3 ∧ IsPowerCovering χ 4 := by
  have hcov := characterCoveringNumber_psl_zmod_eleven_counterexample
  have hex := exists_nontrivial_not_isPowerCovering_three_of_three_mod_four (ZMod 11)
    (by rw [hcov.1]; omega) (by rw [hcov.1])
  exact ⟨hcov.1, hcov.2.1, isSimpleGroup_psl_of_eight_le (ZMod 11) hcov.2.1, hcov.2.2.1,
    hcov.2.2.2.1, hcov.2.2.2.2, hex⟩

/-- Polynomial identity showing `q(q + 1)^2 - q(q^2 - q) + q(q - 1) = 4q^2 ≠ 0` for all `q ≥ 1`. -/
theorem even_middle_display_counterexample {q : ℕ} (hq : 1 ≤ q) :
    (q : ℂ) * ((q : ℂ) + 1) ^ 2 - (q : ℂ) * ((q : ℂ) ^ 2 - q) + (q : ℂ) * ((q : ℂ) - 1) =
      4 * (q : ℂ) ^ 2 ∧
      (q : ℂ) * ((q : ℂ) + 1) ^ 2 - (q : ℂ) * ((q : ℂ) ^ 2 - q) + (q : ℂ) * ((q : ℂ) - 1) ≠ 0 := by
  have hid : (q : ℂ) * ((q : ℂ) + 1) ^ 2 - (q : ℂ) * ((q : ℂ) ^ 2 - q) +
      (q : ℂ) * ((q : ℂ) - 1) = 4 * (q : ℂ) ^ 2 := by ring
  refine ⟨hid, hid ▸ mul_ne_zero (by norm_num) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))⟩

/-- Scoped `Fintype` instance on `PSL(2, GaloisField 2 4)` for concrete even-power witness. -/
noncomputable scoped instance instFintypePSLGaloisFieldTwoFour :
    Fintype PSL(2, GaloisField 2 4) := Fintype.ofFinite _

/-- Concrete witness in the even odd-power regime (`q = 8 = 2 ^ 3`): covering number `4`. -/
theorem characterCoveringNumber_psl_galoisField_two_three :
    characterCoveringNumber PSL(2, GaloisField 2 3) = 4 := by
  rw [characterCoveringNumber_psl_galoisField 2 3 (by decide)]
  decide

/-- Concrete witness in the even even-power regime (`q = 16 = 2 ^ 4`): covering number `3`. -/
theorem characterCoveringNumber_psl_galoisField_two_four :
    characterCoveringNumber PSL(2, GaloisField 2 4) = 3 := by
  rw [characterCoveringNumber_psl_galoisField 2 4 (by decide)]
  decide

/-- Concrete witness in the odd `q ≡ 1 (mod 4)` regime (`q = 9 = 3 ^ 2`): covering number `3`. -/
theorem characterCoveringNumber_psl_galoisField_three_two :
    characterCoveringNumber PSL(2, GaloisField 3 2) = 3 := by
  rw [characterCoveringNumber_psl_galoisField 3 2 (by decide)]
  decide

/-- Concrete witness in the odd `q ≡ 3 (mod 4)` regime (`q = 11`): covering number `4`. -/
theorem characterCoveringNumber_psl_zmod_eleven :
    characterCoveringNumber PSL(2, ZMod 11) = 4 :=
  characterCoveringNumber_psl_zmod_eleven_counterexample.2.2.2.1

end CounterexamplesAndWitnesses

end Papers.arxiv_2402_10467
