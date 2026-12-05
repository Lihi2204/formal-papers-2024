module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Farzad Padashnick, Pedro
   M. Crespo, Markus Grassl, Javad Sharafi, "Equivalence of constacyclic codes with shift
   constants of different orders", arXiv:2403.04600 (v1), https://arxiv.org/abs/2403.04600, DOI:
   https://doi.org/10.1007/s10623-024-01512-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.NumberTheory.Cyclotomic.Coset
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

import Mathlib.Data.Nat.Squarefree

/-!
# Core Definitions for Equivalence of Constacyclic Codes

Standing definitions and structural characterizations from Sections 1–2 of
Dastbasteh, Padashnick, Crespo, Grassl, and Sharafi (`arXiv:2403.04600v1`):

1. Isometric equivalence `IsIsometricEquivalent` of linear codes (Definition 2.2), its
   equivalence-relation and code-invariant properties, and implication from
   `TauCeti.IsMonomialEquivalent`.
2. Monomial equivalence of families of `a`-constacyclic and `b`-constacyclic codes of length `n`
   over a field `F` (`AreConstacyclicFamiliesMonomiallyEquivalent F n a b`), equivalence-relation
   properties, induced bijection on constacyclic code subtypes, and invariance of family size.
3. Exact one-to-one correspondence between `a`-constacyclic codes of length `n` over a field `F`
   (`n ≠ 0`) and monic divisors of `X ^ n - C (a : F)` in `F[X]`, together with the `2 ^ m`
   code-count formula when `X ^ n - C (a : F)` factors into `m` pairwise non-associated monic
   irreducible polynomials.
4. Root index sets `constacyclicRootSet t n` ($\Omega_a = \{kt + 1 : 0 \le k < n\}$),
   $q$-cyclotomic cosets `cyclotomicCosetMod q N s` modulo `N`, and defining-set constacyclic
   codes `constacyclicCodeOfDefiningSet`.

## Main declarations

* `Papers.arxiv_2403_04600.IsIsometricEquivalent`,
  `Papers.arxiv_2403_04600.isIsometricEquivalent_of_isMonomialEquivalent`.
* `Papers.arxiv_2403_04600.AreConstacyclicFamiliesMonomiallyEquivalent`,
  `Papers.arxiv_2403_04600.AreConstacyclicFamiliesMonomiallyEquivalent.codeEquiv`,
  `Papers.arxiv_2403_04600.AreConstacyclicFamiliesMonomiallyEquivalent.card_codes_eq`.
* `Papers.arxiv_2403_04600.isConstacyclicCode_iff_exists_monic_dvd`,
  `Papers.arxiv_2403_04600.constacyclicCodeEquivMonicDvd`,
  `Papers.arxiv_2403_04600.card_constacyclicCodes_eq_two_pow_of_nodup_irreducible`.
* `Papers.arxiv_2403_04600.constacyclicRootSet`,
  `Papers.arxiv_2403_04600.cyclotomicCosetMod`,
  `Papers.arxiv_2403_04600.constacyclicCodeOfDefiningSet`.

## Source correspondence

* `arXiv:2403.04600`
  `Equivalence_of_constacyclic_codes_with_shift_constants_of_different_orders.tex`:
  Section 1 (lines 121–135), Section 2 (lines 183–275), Definition 2.2 (lines 248–253).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_04600

open Finset Polynomial TauCeti

/-! ### Isometric equivalence of linear codes -/

section IsometricEquivalence

variable {F ι κ μ : Type*} [Field F] [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq F]

/-- Two linear codes `C₁ : LinearCode F ι` and `C₂ : LinearCode F κ` are **isometrically
equivalent** if there exists an `F`-linear isomorphism `φ : C₁ ≃ₗ[F] C₂` preserving Hamming
distance between all pairs of codewords. -/
def IsIsometricEquivalent (C₁ : LinearCode F ι) (C₂ : LinearCode F κ) : Prop :=
  ∃ φ : C₁ ≃ₗ[F] C₂,
    ∀ u v : C₁, hammingDist (φ u : κ → F) (φ v : κ → F) = hammingDist (u : ι → F) (v : ι → F)

/-- Defining equation for `IsIsometricEquivalent`. -/
theorem isIsometricEquivalent_def (C₁ : LinearCode F ι) (C₂ : LinearCode F κ) :
    IsIsometricEquivalent C₁ C₂ ↔
      ∃ φ : C₁ ≃ₗ[F] C₂,
        ∀ u v : C₁,
          hammingDist (φ u : κ → F) (φ v : κ → F) = hammingDist (u : ι → F) (v : ι → F) := by
  rfl

/-- Isometric equivalence is reflexive. -/
theorem IsIsometricEquivalent.refl (C : LinearCode F ι) : IsIsometricEquivalent C C :=
  ⟨LinearEquiv.refl F C, fun _ _ ↦ rfl⟩

/-- Isometric equivalence is symmetric. -/
theorem IsIsometricEquivalent.symm {C₁ : LinearCode F ι} {C₂ : LinearCode F κ}
    (h : IsIsometricEquivalent C₁ C₂) : IsIsometricEquivalent C₂ C₁ := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, fun u v ↦ ?_⟩
  have h1 := hφ (φ.symm u) (φ.symm v)
  simp only [LinearEquiv.apply_symm_apply] at h1
  exact h1.symm

/-- Isometric equivalence is transitive. -/
theorem IsIsometricEquivalent.trans {C₁ : LinearCode F ι} {C₂ : LinearCode F κ}
    {C₃ : LinearCode F μ} (h₁ : IsIsometricEquivalent C₁ C₂)
    (h₂ : IsIsometricEquivalent C₂ C₃) : IsIsometricEquivalent C₁ C₃ := by
  obtain ⟨φ₁, hφ₁⟩ := h₁
  obtain ⟨φ₂, hφ₂⟩ := h₂
  exact ⟨φ₁.trans φ₂, fun u v ↦ (hφ₂ (φ₁ u) (φ₁ v)).trans (hφ₁ u v)⟩

/-- Monomial equivalence implies isometric equivalence. -/
theorem isIsometricEquivalent_of_isMonomialEquivalent {C₁ : LinearCode F ι} {C₂ : LinearCode F κ}
    (h : IsMonomialEquivalent C₁ C₂) : IsIsometricEquivalent C₁ C₂ := by
  obtain ⟨u, e, rfl⟩ := isMonomialEquivalent_iff.mp h
  refine ⟨(monomialEquiv u e).submoduleMap C₁, fun x y ↦ ?_⟩
  exact hammingDist_monomialEquiv u e (x : ι → F) (y : ι → F)

/-- Isometrically equivalent codes have the same dimension. -/
theorem IsIsometricEquivalent.finrank_eq {C₁ : LinearCode F ι} {C₂ : LinearCode F κ}
    (h : IsIsometricEquivalent C₁ C₂) : Module.finrank F C₁ = Module.finrank F C₂ := by
  obtain ⟨φ, _⟩ := h
  exact φ.finrank_eq

/-- Isometrically equivalent codes have the same number of codewords. -/
theorem IsIsometricEquivalent.card_eq {C₁ : LinearCode F ι} {C₂ : LinearCode F κ}
    (h : IsIsometricEquivalent C₁ C₂) : Nat.card C₁ = Nat.card C₂ := by
  obtain ⟨φ, _⟩ := h
  exact Nat.card_congr φ.toEquiv

/-- Isometrically equivalent codes have the same minimum Hamming distance. -/
theorem IsIsometricEquivalent.hammingMinDist_eq {C₁ : LinearCode F ι} {C₂ : LinearCode F κ}
    (h : IsIsometricEquivalent C₁ C₂) :
    (C₁ : Set (ι → F)).hammingMinDist = (C₂ : Set (κ → F)).hammingMinDist := by
  classical
  obtain ⟨φ, hφ⟩ := h
  let f : (ι → F) → (κ → F) := fun x ↦
    if hx : x ∈ C₁ then (φ ⟨x, hx⟩ : κ → F) else 0
  have hf_apply : ∀ {x : ι → F} (hx : x ∈ C₁), f x = (φ ⟨x, hx⟩ : κ → F) := fun hx ↦ by
    simp [f, hx]
  have himg : f '' (C₁ : Set (ι → F)) = (C₂ : Set (κ → F)) := by
    ext y
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hf_apply hx]
      exact (φ ⟨x, hx⟩).2
    · intro hy
      refine ⟨(φ.symm ⟨y, hy⟩ : ι → F), (φ.symm ⟨y, hy⟩).2, ?_⟩
      rw [hf_apply (φ.symm ⟨y, hy⟩).2]
      simp
  rw [← himg]
  exact (Set.hammingMinDist_image f fun x hx y hy _ ↦ by
    rw [hf_apply hx, hf_apply hy]
    exact hφ ⟨x, hx⟩ ⟨y, hy⟩).symm

end IsometricEquivalence

/-! ### Monomial equivalence of families of constacyclic codes -/

section FamilyEquivalence

variable {F : Type*} [Field F]

/-- The families of `a`-constacyclic and `b`-constacyclic codes of length `n` over `F` are
**monomially equivalent** if there exists a monomial transformation `Φ ∈ monomialGroup F (Fin n)`
whose induced action `C ↦ C.map Φ` maps `a`-constacyclic codes bijectively onto `b`-constacyclic
codes. -/
def AreConstacyclicFamiliesMonomiallyEquivalent (n : ℕ) (a b : Fˣ) : Prop :=
  ∃ Φ ∈ monomialGroup F (Fin n),
    ∀ C : LinearCode F (Fin n),
      IsConstacyclicCode a C ↔ IsConstacyclicCode b (C.map (Φ : (Fin n → F) →ₗ[F] (Fin n → F)))

/-- Defining equation for `AreConstacyclicFamiliesMonomiallyEquivalent`. -/
theorem areConstacyclicFamiliesMonomiallyEquivalent_def (n : ℕ) (a b : Fˣ) :
    AreConstacyclicFamiliesMonomiallyEquivalent n a b ↔
      ∃ Φ ∈ monomialGroup F (Fin n),
        ∀ C : LinearCode F (Fin n),
          IsConstacyclicCode a C ↔
            IsConstacyclicCode b (C.map (Φ : (Fin n → F) →ₗ[F] (Fin n → F))) := by
  rfl

/-- Family monomial equivalence is reflexive. -/
theorem AreConstacyclicFamiliesMonomiallyEquivalent.refl (n : ℕ) (a : Fˣ) :
    AreConstacyclicFamiliesMonomiallyEquivalent n a a :=
  ⟨1, one_mem _, fun C ↦ by simp⟩

/-- Family monomial equivalence is symmetric. -/
theorem AreConstacyclicFamiliesMonomiallyEquivalent.symm {n : ℕ} {a b : Fˣ}
    (h : AreConstacyclicFamiliesMonomiallyEquivalent n a b) :
    AreConstacyclicFamiliesMonomiallyEquivalent n b a := by
  obtain ⟨Φ, hΦ, hmap⟩ := h
  refine ⟨Φ⁻¹, inv_mem hΦ, fun C ↦ ?_⟩
  have hinv : (Φ⁻¹ : (Fin n → F) ≃ₗ[F] (Fin n → F)) = Φ.symm := rfl
  rw [hinv]
  have hC : (C.map (Φ.symm : (Fin n → F) →ₗ[F] (Fin n → F))).map
      (Φ : (Fin n → F) →ₗ[F] (Fin n → F)) = C := by
    rw [← Submodule.map_comp]
    ext x
    simp
  have hiff := hmap (C.map (Φ.symm : (Fin n → F) →ₗ[F] (Fin n → F)))
  rw [hC] at hiff
  exact hiff.symm

/-- Family monomial equivalence is transitive. -/
theorem AreConstacyclicFamiliesMonomiallyEquivalent.trans {n : ℕ} {a b c : Fˣ}
    (h₁ : AreConstacyclicFamiliesMonomiallyEquivalent n a b)
    (h₂ : AreConstacyclicFamiliesMonomiallyEquivalent n b c) :
    AreConstacyclicFamiliesMonomiallyEquivalent n a c := by
  obtain ⟨Φ₁, hΦ₁, hmap₁⟩ := h₁
  obtain ⟨Φ₂, hΦ₂, hmap₂⟩ := h₂
  refine ⟨Φ₂ * Φ₁, mul_mem hΦ₂ hΦ₁, fun C ↦ ?_⟩
  rw [LinearEquiv.mul_eq_trans, LinearEquiv.coe_trans, Submodule.map_comp]
  exact (hmap₁ C).trans (hmap₂ _)

/-- A family monomial equivalence induces an explicit bijection between `a`-constacyclic codes
and `b`-constacyclic codes of length `n` over `F` where corresponding codes are monomially
(and hence isometrically) equivalent. -/
noncomputable def AreConstacyclicFamiliesMonomiallyEquivalent.codeEquiv {n : ℕ} {a b : Fˣ}
    (h : AreConstacyclicFamiliesMonomiallyEquivalent n a b) :
    {C : LinearCode F (Fin n) // IsConstacyclicCode a C} ≃
      {C : LinearCode F (Fin n) // IsConstacyclicCode b C} :=
  let hex : ∃ Φ ∈ monomialGroup F (Fin n),
      ∀ C : LinearCode F (Fin n),
        IsConstacyclicCode a C ↔ IsConstacyclicCode b (C.map (Φ : (Fin n → F) →ₗ[F] (Fin n → F))) :=
    h
  let Φ := Classical.choose hex
  have hspec := Classical.choose_spec hex
  { toFun := fun C ↦
      ⟨C.1.map (Φ : (Fin n → F) →ₗ[F] (Fin n → F)), (hspec.2 C.1).mp C.2⟩
    invFun := fun D ↦
      ⟨D.1.map (Φ.symm : (Fin n → F) →ₗ[F] (Fin n → F)), by
        refine (hspec.2 _).mpr ?_
        have hcomp :
            (D.1.map (Φ.symm : (Fin n → F) →ₗ[F] (Fin n → F))).map
              (Φ : (Fin n → F) →ₗ[F] (Fin n → F)) = D.1 := by
          rw [← Submodule.map_comp]
          ext x
          simp
        rw [hcomp]
        exact D.2⟩
    left_inv := fun C ↦ Subtype.ext (by
      dsimp only
      rw [← Submodule.map_comp]
      ext x
      simp)
    right_inv := fun D ↦ Subtype.ext (by
      dsimp only
      rw [← Submodule.map_comp]
      ext x
      simp) }

/-- Each `a`-constacyclic code is monomially equivalent to its image under `h.codeEquiv`. -/
theorem AreConstacyclicFamiliesMonomiallyEquivalent.isMonomialEquivalent_codeEquiv {n : ℕ}
    {a b : Fˣ} (h : AreConstacyclicFamiliesMonomiallyEquivalent n a b)
    (C : {C : LinearCode F (Fin n) // IsConstacyclicCode a C}) :
    IsMonomialEquivalent C.1 (h.codeEquiv C).1 := by
  let hex : ∃ Φ ∈ monomialGroup F (Fin n),
      ∀ C : LinearCode F (Fin n),
        IsConstacyclicCode a C ↔ IsConstacyclicCode b (C.map (Φ : (Fin n → F) →ₗ[F] (Fin n → F))) :=
    h
  have hΦ : Classical.choose hex ∈ monomialGroup F (Fin n) := (Classical.choose_spec hex).1
  obtain ⟨u, e, heq⟩ := mem_monomialGroup.mp hΦ
  refine isMonomialEquivalent_iff.mpr ⟨u, e, ?_⟩
  change C.1.map (monomialEquiv u e : (Fin n → F) →ₗ[F] (Fin n → F)) =
    C.1.map ((Classical.choose hex : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
      (Fin n → F) →ₗ[F] (Fin n → F))
  rw [← heq]

/-- Monomially equivalent families of constacyclic codes have the same number of codes. -/
theorem AreConstacyclicFamiliesMonomiallyEquivalent.card_codes_eq {n : ℕ} {a b : Fˣ}
    (h : AreConstacyclicFamiliesMonomiallyEquivalent n a b) :
    Nat.card {C : LinearCode F (Fin n) // IsConstacyclicCode a C} =
      Nat.card {C : LinearCode F (Fin n) // IsConstacyclicCode b C} :=
  Nat.card_congr h.codeEquiv

end FamilyEquivalence

/-! ### Generator-polynomial bijection for constacyclic codes over a field -/

noncomputable section GeneratorPolynomialBijection

variable {F : Type*} [Field F]

private lemma add_mul_modByMonic_self {p q r : F[X]} (hq : q.Monic) :
    (p + q * r) %ₘ q = p %ₘ q := by
  rw [Polynomial.add_modByMonic, Polynomial.mul_modByMonic,
    Polynomial.modByMonic_self hq, zero_mul, Polynomial.zero_modByMonic, add_zero]

private lemma polyToCodeword_modByMonic_X_mul_mem {n : ℕ} [NeZero n] {a : Fˣ}
    {C : LinearCode F (Fin n)} (hC : IsConstacyclicCode a C) {f : F[X]}
    (hf : polyToCodeword n (f %ₘ (X ^ n - Polynomial.C (a : F))) ∈ C) :
    polyToCodeword n ((X * f) %ₘ (X ^ n - Polynomial.C (a : F))) ∈ C := by
  have hmon : (X ^ n - Polynomial.C (a : F) : F[X]).Monic :=
    monic_X_pow_sub_C (a : F) (NeZero.ne n)
  have hP_deg : (X ^ n - Polynomial.C (a : F) : F[X]).degree = (n : WithBot ℕ) :=
    degree_X_pow_sub_C (NeZero.pos n) (a : F)
  set r : F[X] := f %ₘ (X ^ n - Polynomial.C (a : F))
  have hr_deg : r.degree < (n : WithBot ℕ) :=
    hP_deg ▸ Polynomial.degree_modByMonic_lt f hmon
  have hr_eq : codewordToPoly (polyToCodeword n r) = r :=
    codewordToPoly_polyToCodeword_of_degree_lt hr_deg
  have hXf_mod :
      (X * f) %ₘ (X ^ n - Polynomial.C (a : F)) = (X * r) %ₘ (X ^ n - Polynomial.C (a : F)) := by
    have hdiv : r + (X ^ n - Polynomial.C (a : F)) * (f /ₘ (X ^ n - Polynomial.C (a : F))) = f :=
      Polynomial.modByMonic_add_div f (X ^ n - Polynomial.C (a : F))
    conv_lhs => rw [← hdiv]
    rw [mul_add, mul_left_comm, add_mul_modByMonic_self hmon]
  have hshift := codewordToPoly_constacyclicShift a (polyToCodeword n r)
  have hXr :
      X * r =
        codewordToPoly (constacyclicShift F n a (polyToCodeword n r)) +
          Polynomial.C (polyToCodeword n r ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) *
            (X ^ n - Polynomial.C (a : F)) := by
    calc
      X * r = X * codewordToPoly (polyToCodeword n r) := by rw [hr_eq]
      _ = codewordToPoly (constacyclicShift F n a (polyToCodeword n r)) +
            Polynomial.C (polyToCodeword n r ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) *
              (X ^ n - Polynomial.C (a : F)) := by
          rw [hshift, sub_add_cancel]
  have hdeg_s :
      (codewordToPoly (constacyclicShift F n a (polyToCodeword n r))).degree <
        (n : WithBot ℕ) :=
    degree_codewordToPoly_lt _
  have hXr_mod :
      (X * r) %ₘ (X ^ n - Polynomial.C (a : F)) =
        codewordToPoly (constacyclicShift F n a (polyToCodeword n r)) := by
    rw [hXr, mul_comm (Polynomial.C _), add_mul_modByMonic_self hmon,
      (Polynomial.modByMonic_eq_self_iff hmon).mpr (hP_deg ▸ hdeg_s)]
  rw [hXf_mod, hXr_mod, polyToCodeword_codewordToPoly]
  exact hC _ hf

private lemma polyToCodeword_modByMonic_mul_mem {n : ℕ} [NeZero n] {a : Fˣ}
    {C : LinearCode F (Fin n)} (hC : IsConstacyclicCode a C) {g : F[X]}
    (hg : polyToCodeword n (g %ₘ (X ^ n - Polynomial.C (a : F))) ∈ C) (q : F[X]) :
    polyToCodeword n ((q * g) %ₘ (X ^ n - Polynomial.C (a : F))) ∈ C := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [add_mul, Polynomial.add_modByMonic, map_add]
    exact C.add_mem ih₁ ih₂
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul,
      Polynomial.smul_modByMonic, map_smul]
    refine C.smul_mem c ?_
    induction k with
    | zero => simpa using hg
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact polyToCodeword_modByMonic_X_mul_mem hC ih

private lemma exists_monic_dvd_of_isConstacyclicCode {n : ℕ} [NeZero n] {a : Fˣ}
    {C : LinearCode F (Fin n)} (hC : IsConstacyclicCode a C) :
    ∃ g : F[X], g.Monic ∧ g ∣ X ^ n - Polynomial.C (a : F) ∧ C = cyclicCodeOfGenPoly n g := by
  classical
  have hmonP : (X ^ n - Polynomial.C (a : F) : F[X]).Monic :=
    monic_X_pow_sub_C (a : F) (NeZero.ne n)
  have hdegP : (X ^ n - Polynomial.C (a : F) : F[X]).degree = (n : WithBot ℕ) :=
    degree_X_pow_sub_C (NeZero.pos n) (a : F)
  by_cases hbot : C = ⊥
  · refine ⟨X ^ n - Polynomial.C (a : F), hmonP, dvd_rfl, ?_⟩
    subst hbot
    ext v
    rw [Submodule.mem_bot, mem_cyclicCodeOfGenPoly]
    refine ⟨fun hv ↦ by simp [hv], fun hdvd ↦ ?_⟩
    apply codewordToPoly_injective
    rw [map_zero]
    by_contra hv0
    have hle : (X ^ n - Polynomial.C (a : F) : F[X]).degree ≤ (codewordToPoly v).degree :=
      Polynomial.degree_le_of_dvd hdvd hv0
    rw [hdegP] at hle
    exact not_lt_of_ge hle (degree_codewordToPoly_lt v)
  · have hex : ∃ d : ℕ, ∃ f : F[X],
        f ≠ 0 ∧ f.degree < (n : WithBot ℕ) ∧ polyToCodeword n f ∈ C ∧ f.natDegree = d := by
      obtain ⟨v, hvC, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      refine ⟨(codewordToPoly v).natDegree, codewordToPoly v, ?_, degree_codewordToPoly_lt v,
        ?_, rfl⟩
      · intro h0
        exact hv0 (codewordToPoly_injective (h0.trans (map_zero _).symm))
      · rwa [polyToCodeword_codewordToPoly]
    obtain ⟨f₀, hf₀_ne, hf₀_deg, hf₀_mem, hf₀_nat⟩ := Nat.find_spec hex
    have hf₀_inv : f₀.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hf₀_ne)
    let g : F[X] := Polynomial.C f₀.leadingCoeff⁻¹ * f₀
    have hg_mon : g.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one g.natDegree
      le_rfl (by simp [g, hf₀_ne])
    have hg_deg : g.degree < (n : WithBot ℕ) := by
      rw [show g = Polynomial.C f₀.leadingCoeff⁻¹ * f₀ from rfl, Polynomial.degree_C_mul hf₀_inv]
      exact hf₀_deg
    have hg_mem : polyToCodeword n g ∈ C := by
      rw [show g = f₀.leadingCoeff⁻¹ • f₀ by rw [smul_eq_C_mul], map_smul]
      exact C.smul_mem _ hf₀_mem
    have hg_mod : g %ₘ (X ^ n - Polynomial.C (a : F)) = g :=
      (Polynomial.modByMonic_eq_self_iff hmonP).mpr (hdegP ▸ hg_deg)
    have hmul_mem : ∀ q : F[X], polyToCodeword n ((q * g) %ₘ (X ^ n - Polynomial.C (a : F))) ∈ C :=
      polyToCodeword_modByMonic_mul_mem hC (by rw [hg_mod]; exact hg_mem)
    have hg_deg_eq : g.degree = (Nat.find hex : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hg_mon.ne_zero,
        show g = Polynomial.C f₀.leadingCoeff⁻¹ * f₀ from rfl,
        Polynomial.natDegree_C_mul hf₀_inv, hf₀_nat]
    have hrem_zero : ∀ f : F[X], f.degree < (n : WithBot ℕ) → polyToCodeword n f ∈ C →
        f %ₘ g = 0 := by
      intro f hf_deg hf_mem
      set r : F[X] := f %ₘ g
      by_contra hr0
      have hr_lt_g : r.degree < g.degree := Polynomial.degree_modByMonic_lt f hg_mon
      have hr_lt_n : r.degree < (n : WithBot ℕ) := hr_lt_g.trans hg_deg
      have hdecomp : f = r + (f /ₘ g) * g := by
        rw [mul_comm]
        exact (Polynomial.modByMonic_add_div f g).symm
      have hqg_deg : ((f /ₘ g) * g).degree < (n : WithBot ℕ) := by
        by_contra hge
        have h1 : (n : WithBot ℕ) ≤ ((f /ₘ g) * g).degree := le_of_not_gt hge
        have h2 : r.degree < ((f /ₘ g) * g).degree := hr_lt_n.trans_le h1
        have h3 : f.degree = ((f /ₘ g) * g).degree := by
          conv_lhs => rw [hdecomp]
          exact Polynomial.degree_add_eq_right_of_degree_lt h2
        exact not_lt_of_ge (h3 ▸ h1) hf_deg
      have hqg_mod : ((f /ₘ g) * g) %ₘ (X ^ n - Polynomial.C (a : F)) = (f /ₘ g) * g :=
        (Polynomial.modByMonic_eq_self_iff hmonP).mpr (hdegP ▸ hqg_deg)
      have hqg_mem : polyToCodeword n ((f /ₘ g) * g) ∈ C := by
        simpa only [hqg_mod] using hmul_mem (f /ₘ g)
      have hr_eq : r = f - (f /ₘ g) * g := by
        rw [eq_sub_iff_add_eq, mul_comm]
        exact Polynomial.modByMonic_add_div f g
      have hr_mem : polyToCodeword n r ∈ C := by
        rw [hr_eq, map_sub]
        exact C.sub_mem hf_mem hqg_mem
      have hr_nat_lt : r.natDegree < Nat.find hex := by
        rw [hg_deg_eq] at hr_lt_g
        exact (Polynomial.natDegree_lt_iff_degree_lt hr0).mpr hr_lt_g
      exact Nat.find_min hex hr_nat_lt ⟨r, hr0, hr_lt_n, hr_mem, rfl⟩
    have hg_dvd_P : g ∣ X ^ n - Polynomial.C (a : F) := by
      refine (Polynomial.modByMonic_eq_zero_iff_dvd hg_mon).mp ?_
      set rP : F[X] := (X ^ n - Polynomial.C (a : F)) %ₘ g
      by_contra hrP0
      have hrP_lt_g : rP.degree < g.degree :=
        Polynomial.degree_modByMonic_lt (X ^ n - Polynomial.C (a : F)) hg_mon
      have hrP_lt_n : rP.degree < (n : WithBot ℕ) := hrP_lt_g.trans hg_deg
      have hP_eq :
          X ^ n - Polynomial.C (a : F) =
            rP + ((X ^ n - Polynomial.C (a : F)) /ₘ g) * g := by
        rw [mul_comm]
        exact (Polynomial.modByMonic_add_div (X ^ n - Polynomial.C (a : F)) g).symm
      have hqg_mod :
          (((X ^ n - Polynomial.C (a : F)) /ₘ g) * g) %ₘ (X ^ n - Polynomial.C (a : F)) =
            -rP := by
        have h1 :
            ((X ^ n - Polynomial.C (a : F)) /ₘ g) * g =
              (X ^ n - Polynomial.C (a : F)) - rP :=
          eq_sub_of_add_eq' hP_eq.symm
        rw [h1, Polynomial.sub_modByMonic, Polynomial.modByMonic_self hmonP, zero_sub,
          (Polynomial.modByMonic_eq_self_iff hmonP).mpr (hdegP ▸ hrP_lt_n)]
      have hrP_mem : polyToCodeword n rP ∈ C := by
        have hneg := hmul_mem ((X ^ n - Polynomial.C (a : F)) /ₘ g)
        rw [hqg_mod, map_neg] at hneg
        simpa using C.neg_mem hneg
      have hrP_nat_lt : rP.natDegree < Nat.find hex := by
        rw [hg_deg_eq] at hrP_lt_g
        exact (Polynomial.natDegree_lt_iff_degree_lt hrP0).mpr hrP_lt_g
      exact Nat.find_min hex hrP_nat_lt ⟨rP, hrP0, hrP_lt_n, hrP_mem, rfl⟩
    refine ⟨g, hg_mon, hg_dvd_P, ?_⟩
    ext v
    rw [mem_cyclicCodeOfGenPoly, ← Polynomial.modByMonic_eq_zero_iff_dvd hg_mon]
    refine ⟨fun hv ↦ hrem_zero _ (degree_codewordToPoly_lt v)
      (by rwa [polyToCodeword_codewordToPoly]), fun hdvd ↦ ?_⟩
    obtain ⟨q, hq⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hg_mon).mp hdvd
    have hdeg_qg : (q * g).degree < (n : WithBot ℕ) := by
      rw [← mul_comm g q, ← hq]
      exact degree_codewordToPoly_lt v
    have hmod_qg : (q * g) %ₘ (X ^ n - Polynomial.C (a : F)) = q * g :=
      (Polynomial.modByMonic_eq_self_iff hmonP).mpr (hdegP ▸ hdeg_qg)
    have hmem := hmul_mem q
    rw [hmod_qg, mul_comm, ← hq, polyToCodeword_codewordToPoly] at hmem
    exact hmem

private lemma monic_eq_of_cyclicCodeOfGenPoly_eq {n : ℕ} [NeZero n] {a : Fˣ}
    {g₁ g₂ : F[X]} (hm₁ : g₁.Monic) (hd₁ : g₁ ∣ X ^ n - Polynomial.C (a : F))
    (hm₂ : g₂.Monic) (hd₂ : g₂ ∣ X ^ n - Polynomial.C (a : F))
    (heq : cyclicCodeOfGenPoly n g₁ = cyclicCodeOfGenPoly n g₂) : g₁ = g₂ := by
  have hdeg_le : ∀ {p q : F[X]}, p ∣ X ^ n - Polynomial.C (a : F) →
      q ∣ X ^ n - Polynomial.C (a : F) →
      cyclicCodeOfGenPoly n p = cyclicCodeOfGenPoly n q → q ∣ p := by
    intro p q hp hq hpq
    by_cases hpn : p.natDegree = n
    · have hp_deg : p.degree = (X ^ n - Polynomial.C (a : F) : F[X]).degree := by
        rw [Polynomial.degree_eq_natDegree (ne_zero_of_dvd_X_pow_sub_C hp),
          degree_X_pow_sub_C (NeZero.pos n) (a : F), hpn]
      have hassoc : Associated p (X ^ n - Polynomial.C (a : F)) :=
        Polynomial.associated_of_dvd_of_degree_eq hp hp_deg
      exact hq.trans hassoc.dvd'
    · have hp_lt : p.degree < (n : WithBot ℕ) := by
        have hle : p.natDegree ≤ n := natDegree_le_of_dvd_X_pow_sub_C hp
        have hlt_nat : p.natDegree < n := Nat.lt_of_le_of_ne hle hpn
        rw [Polynomial.degree_eq_natDegree (ne_zero_of_dvd_X_pow_sub_C hp)]
        exact WithBot.coe_lt_coe.mpr hlt_nat
      have hv : polyToCodeword n p ∈ cyclicCodeOfGenPoly n q := by
        rw [← hpq]
        exact polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hp_lt dvd_rfl
      rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_degree_lt hp_lt] at hv
      exact hv
  exact Polynomial.eq_of_monic_of_associated hm₁ hm₂
    (associated_of_dvd_dvd (hdeg_le hd₂ hd₁ heq.symm) (hdeg_le hd₁ hd₂ heq))

/-- Over a field `F` (`n ≠ 0`), a linear code `C : LinearCode F (Fin n)` is `a`-constacyclic
if and only if `C = cyclicCodeOfGenPoly n g` for a unique monic divisor `g ∣ X ^ n - C (a : F)`. -/
theorem isConstacyclicCode_iff_exists_monic_dvd {n : ℕ} [NeZero n] {a : Fˣ}
    {C : LinearCode F (Fin n)} :
    IsConstacyclicCode a C ↔
      ∃! g : F[X], g.Monic ∧ g ∣ X ^ n - Polynomial.C (a : F) ∧ C = cyclicCodeOfGenPoly n g := by
  constructor
  · intro hC
    obtain ⟨g, hm, hd, rfl⟩ := exists_monic_dvd_of_isConstacyclicCode hC
    exact ⟨g, ⟨hm, hd, rfl⟩, fun g' ⟨hm', hd', heq'⟩ ↦
      monic_eq_of_cyclicCodeOfGenPoly_eq hm' hd' hm hd heq'.symm⟩
  · rintro ⟨g, ⟨_, hd, rfl⟩, _⟩
    exact isConstacyclicCode_cyclicCodeOfGenPoly hd

/-- Explicit bijection between `a`-constacyclic codes of length `n` over a field `F` (`n ≠ 0`)
and monic divisors of `X ^ n - C (a : F)`. -/
def constacyclicCodeEquivMonicDvd (n : ℕ) [NeZero n] (a : Fˣ) :
    {C : LinearCode F (Fin n) // IsConstacyclicCode a C} ≃
      {g : F[X] // g.Monic ∧ g ∣ X ^ n - Polynomial.C (a : F)} where
  toFun C :=
    let h := (isConstacyclicCode_iff_exists_monic_dvd.mp C.2).exists
    ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩
  invFun g := ⟨cyclicCodeOfGenPoly n g.1, isConstacyclicCode_cyclicCodeOfGenPoly g.2.2⟩
  left_inv C := Subtype.ext (Classical.choose_spec
    (isConstacyclicCode_iff_exists_monic_dvd.mp C.2).exists).2.2.symm
  right_inv g := Subtype.ext (monic_eq_of_cyclicCodeOfGenPoly_eq
    (Classical.choose_spec (isConstacyclicCode_iff_exists_monic_dvd.mp
      (isConstacyclicCode_cyclicCodeOfGenPoly g.2.2)).exists).1
    (Classical.choose_spec (isConstacyclicCode_iff_exists_monic_dvd.mp
      (isConstacyclicCode_cyclicCodeOfGenPoly g.2.2)).exists).2.1
    g.2.1 g.2.2
    (Classical.choose_spec (isConstacyclicCode_iff_exists_monic_dvd.mp
      (isConstacyclicCode_cyclicCodeOfGenPoly g.2.2)).exists).2.2.symm)

private lemma prod_toFinset_eq_prod [DecidableEq F] :
    ∀ {l : List F[X]}, l.Nodup → ∏ f ∈ l.toFinset, f = l.prod
  | [], _ => by simp
  | f :: l, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.prod_insert (by simp [hnd.1]), prod_toFinset_eq_prod hnd.2,
      List.prod_cons]

/-- When `X ^ n - C (a : F)` factors as the product of a list `fs` of pairwise distinct monic
irreducible polynomials over `F`, there are exactly `2 ^ fs.length` `a`-constacyclic codes of
length `n` over `F`. -/
theorem card_constacyclicCodes_eq_two_pow_of_nodup_irreducible {n : ℕ} [NeZero n] {a : Fˣ}
    {fs : List F[X]} (hprod : fs.prod = X ^ n - Polynomial.C (a : F))
    (hm : ∀ f ∈ fs, f.Monic) (hirr : ∀ f ∈ fs, Irreducible f) (hnodup : fs.Nodup) :
    Nat.card {C : LinearCode F (Fin n) // IsConstacyclicCode a C} = 2 ^ fs.length := by
  classical
  rw [Nat.card_congr (constacyclicCodeEquivMonicDvd n a)]
  let S : Finset F[X] := fs.toFinset
  have hS_card : S.card = fs.length := List.toFinset_card_of_nodup hnodup
  have hS_prod : ∏ f ∈ S, f = X ^ n - Polynomial.C (a : F) :=
    (prod_toFinset_eq_prod hnodup).trans hprod
  let φ : S.powerset → {g : F[X] // g.Monic ∧ g ∣ X ^ n - Polynomial.C (a : F)} := fun T ↦
    ⟨∏ f ∈ T.1, f, Polynomial.monic_prod_of_monic T.1 _ fun f hf ↦
        hm f (List.mem_toFinset.mp (Finset.mem_powerset.mp T.2 hf)),
      by
        rw [← hS_prod]
        exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp T.2)⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro T₁ T₂ heq
      have hprod_eq : ∏ f ∈ T₁.1, f = ∏ f ∈ T₂.1, f := congrArg Subtype.val heq
      suffices hsub : ∀ A B : Finset F[X], A ⊆ S → B ⊆ S →
          (∏ f ∈ A, f) ∣ (∏ f ∈ B, f) → A ⊆ B by
        exact Subtype.ext (le_antisymm
          (hsub T₁.1 T₂.1 (Finset.mem_powerset.mp T₁.2) (Finset.mem_powerset.mp T₂.2)
            (hprod_eq ▸ dvd_rfl))
          (hsub T₂.1 T₁.1 (Finset.mem_powerset.mp T₂.2) (Finset.mem_powerset.mp T₁.2)
            (hprod_eq ▸ dvd_rfl)))
      intro A B hAS hBS hdvd p hpA
      have hp_irr : Irreducible p := hirr p (List.mem_toFinset.mp (hAS hpA))
      have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
      have hp_dvd_B : p ∣ ∏ f ∈ B, f := (Finset.dvd_prod_of_mem _ hpA).trans hdvd
      obtain ⟨q, hqB, hpq⟩ := hp_prime.exists_mem_finset_dvd hp_dvd_B
      have hq_irr : Irreducible q := hirr q (List.mem_toFinset.mp (hBS hqB))
      have hassoc : Associated p q := hp_irr.associated_of_dvd hq_irr hpq
      have hpq_eq : p = q := Polynomial.eq_of_monic_of_associated
        (hm p (List.mem_toFinset.mp (hAS hpA))) (hm q (List.mem_toFinset.mp (hBS hqB))) hassoc
      exact hpq_eq ▸ hqB
    · rintro ⟨g, hgm, hgd⟩
      let T : Finset F[X] := S.filter (fun f ↦ f ∣ g)
      have hT_sub : T ⊆ S := Finset.filter_subset _ S
      refine ⟨⟨T, Finset.mem_powerset.mpr hT_sub⟩, Subtype.ext ?_⟩
      change ∏ f ∈ T, f = g
      have hT_mon : (∏ f ∈ T, f).Monic := Polynomial.monic_prod_of_monic T _ fun f hf ↦
        hm f (List.mem_toFinset.mp (hT_sub hf))
      have hdvd₁ : (∏ f ∈ T, f) ∣ g := by
        refine Finset.prod_dvd_of_coprime ?_ fun f hf ↦ (Finset.mem_filter.mp hf).2
        intro f₁ hf₁ f₂ hf₂ hne
        have hf₁_irr : Irreducible f₁ := hirr f₁ (List.mem_toFinset.mp (hT_sub hf₁))
        have hf₂_irr : Irreducible f₂ := hirr f₂ (List.mem_toFinset.mp (hT_sub hf₂))
        refine hf₁_irr.coprime_iff_not_dvd.mpr fun hd ↦ hne ?_
        exact Polynomial.eq_of_monic_of_associated
          (hm f₁ (List.mem_toFinset.mp (hT_sub hf₁)))
          (hm f₂ (List.mem_toFinset.mp (hT_sub hf₂))) (hf₁_irr.associated_of_dvd hf₂_irr hd)
      have hdvd₂ : g ∣ ∏ f ∈ T, f := by
        obtain ⟨h, hh⟩ := hgd
        have hprod_S : (∏ f ∈ S \ T, f) * (∏ f ∈ T, f) = g * h := by
          rw [Finset.prod_sdiff hT_sub, hS_prod, hh]
        have hcop : IsCoprime g (∏ f ∈ S \ T, f) := by
          refine IsCoprime.prod_right fun f hf ↦ ?_
          have hfS : f ∈ S := (Finset.mem_sdiff.mp hf).1
          have hf_not_dvd : ¬ f ∣ g := fun hd ↦
            (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr ⟨hfS, hd⟩)
          have hf_irr : Irreducible f := hirr f (List.mem_toFinset.mp hfS)
          exact (hf_irr.coprime_iff_not_dvd.mpr hf_not_dvd).symm
        exact hcop.dvd_of_dvd_mul_left ⟨h, by rw [← hprod_S, mul_comm]⟩
      exact Polynomial.eq_of_monic_of_associated hT_mon hgm (associated_of_dvd_dvd hdvd₁ hdvd₂)
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powerset, hS_card]

end GeneratorPolynomialBijection

/-! ### Root index sets, cyclotomic cosets, and defining-set codes -/

section CyclotomicCosetsAndDefiningSets

/-- The root exponent index set $\Omega_a = \{kt + 1 \mid 0 \le k < n\}$ associated to shift
constant order `t` and block length `n`. -/
def constacyclicRootSet (t n : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun k ↦ k * t + 1)

/-- Definitional unfolding of `constacyclicRootSet`. -/
theorem constacyclicRootSet_def (t n : ℕ) :
    constacyclicRootSet t n = (Finset.range n).image (fun k ↦ k * t + 1) := by
  rfl

/-- Membership characterization for `constacyclicRootSet`. -/
@[simp, grind =]
theorem mem_constacyclicRootSet {t n s : ℕ} :
    s ∈ constacyclicRootSet t n ↔ ∃ k < n, k * t + 1 = s := by
  simp [constacyclicRootSet_def]

/-- When `t ≥ 1`, `constacyclicRootSet t n` has cardinality `n`. -/
theorem card_constacyclicRootSet {t n : ℕ} (ht : 0 < t) :
    (constacyclicRootSet t n).card = n := by
  rw [constacyclicRootSet_def, Finset.card_image_of_injective]
  · exact Finset.card_range n
  · intro k₁ k₂ h
    have hmul : k₁ * t = k₂ * t := Nat.add_right_cancel h
    exact Nat.eq_of_mul_eq_mul_right ht hmul

/-- The `q`-cyclotomic coset of `s` modulo `N`, lifted to canonical residues in `Finset ℕ`. -/
def cyclotomicCosetMod (q N s : ℕ) : Finset ℕ :=
  (ZMod.cyclotomicCoset N q (s : ZMod N)).image ZMod.val

/-- Definitional unfolding of `cyclotomicCosetMod`. -/
theorem cyclotomicCosetMod_def (q N s : ℕ) :
    cyclotomicCosetMod q N s = (ZMod.cyclotomicCoset N q (s : ZMod N)).image ZMod.val := by
  rfl

/-- Membership characterization for `cyclotomicCosetMod`. -/
theorem mem_cyclotomicCosetMod {q N s x : ℕ} [NeZero N] :
    x ∈ cyclotomicCosetMod q N s ↔ x < N ∧ ∃ k : ℕ, x ≡ s * q ^ k [MOD N] := by
  rw [cyclotomicCosetMod_def, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨ZMod.val_lt z, ?_⟩
    obtain ⟨k, rfl⟩ := ZMod.mem_cyclotomicCoset.mp hz
    refine ⟨k, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact ZMod.natCast_zmod_val _
  · rintro ⟨hx, k, hk⟩
    refine ⟨(x : ZMod N), ZMod.mem_cyclotomicCoset.mpr ⟨k, ?_⟩, ZMod.val_natCast_of_lt hx⟩
    rw [← ZMod.natCast_eq_natCast_iff] at hk
    push_cast at hk
    exact hk

/-- The `a`-constacyclic code of length `n` over `F` associated to a defining set `A : Finset ℕ`
and a root `α : K` in an extension field `K` of `F`: words `v : Fin n → F` whose codeword
polynomial vanishes at `α ^ s` for every `s ∈ A`. -/
noncomputable def constacyclicCodeOfDefiningSet {F K : Type*} [Field F] [Field K] [Algebra F K]
    (n : ℕ) (α : K) (A : Finset ℕ) : LinearCode F (Fin n) where
  carrier := {v : Fin n → F | ∀ s ∈ A, Polynomial.aeval (α ^ s) (codewordToPoly v) = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    intro s hs
    rw [map_add, map_add, hu s hs, hv s hs, add_zero]
  smul_mem' c {v} hv := by
    rw [Set.mem_ofPred_eq] at hv ⊢
    intro s hs
    rw [map_smul, map_smul, hv s hs, smul_zero]

/-- Membership characterization for `constacyclicCodeOfDefiningSet`. -/
@[simp, grind =]
theorem mem_constacyclicCodeOfDefiningSet {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} {α : K} {A : Finset ℕ} {v : Fin n → F} :
    v ∈ constacyclicCodeOfDefiningSet n α A ↔
      ∀ s ∈ A, Polynomial.aeval (α ^ s) (codewordToPoly v) = 0 :=
  Iff.rfl

/-- `constacyclicCodeOfDefiningSet` is antitone in the defining set `A`. -/
theorem constacyclicCodeOfDefiningSet_antitone {F K : Type*} [Field F] [Field K] [Algebra F K]
    (n : ℕ) (α : K) {A B : Finset ℕ} (hAB : A ⊆ B) :
    constacyclicCodeOfDefiningSet (F := F) n α B ≤ constacyclicCodeOfDefiningSet n α A :=
  fun _ hv s hs ↦ hv s (hAB hs)

/-- If `(α ^ s) ^ n = (a : F)` for every `s ∈ A`, then `constacyclicCodeOfDefiningSet n α A` is
`a`-constacyclic (`n ≠ 0`). -/
theorem isConstacyclicCode_constacyclicCodeOfDefiningSet {F K : Type*} [Field F] [Field K]
    [Algebra F K] {n : ℕ} [NeZero n] {a : Fˣ} {α : K} {A : Finset ℕ}
    (hroot : ∀ s ∈ A, (α ^ s) ^ n = algebraMap F K (a : F)) :
    IsConstacyclicCode a (constacyclicCodeOfDefiningSet (F := F) n α A) := by
  intro v hv
  rw [mem_constacyclicCodeOfDefiningSet] at hv ⊢
  intro s hs
  rw [codewordToPoly_constacyclicShift, map_sub, map_mul, map_mul, aeval_X, aeval_C,
    map_sub, map_pow, aeval_X, aeval_C, hv s hs, mul_zero, hroot s hs, sub_self, mul_zero,
    sub_zero]

end CyclotomicCosetsAndDefiningSets

end Papers.arxiv_2403_04600
